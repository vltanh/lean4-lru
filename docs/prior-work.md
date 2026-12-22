# Prior work on demand paging

[Results and proof scope](results.md) · [Manuscript, Section 2](paper/main.pdf) · [References in the manuscript](paper/main.tex)

The distinction between a prediction and a resident set matters even under independent requests. Suppose a page rises into the top $m$ as a result of a request. The cache may load that page. If the request instead forces out a highly ranked resident, the cache cannot fetch the victim again until it is requested. The relevant comparison depends on what the other policy knows and what it may load.

| Comparison | Information available | Quantity compared here |
| --- | --- | --- |
| Ranked prediction | Seen labels and their retained timestamps, including records of evicted pages | Expected hit fractions at the same finite horizon |
| Conditional prediction | Visible requests and positions of erasures, with a prior on assignments of probabilities | Next-request miss probability at a specified observation |
| Known-law online policy | Popularities and the past, with mandatory admission | Excess misses and long-run rates |
| Offline optimum | Entire realized word, with the same admission constraint | Expected cost of the minimum over legal runs on each word |

## Subset entropy and the cost of foresight

[Kumar, Levin, Naor and Panigrahi, *Stochastic Caching via Subset Entropy* (2026)](https://drops.dagstuhl.de/storage/00lipics/lipics-vol392-approx-random2026/html/LIPIcs.APPROX-RANDOM.2026.2/LIPIcs.APPROX-RANDOM.2026.2.html) define the parameter by restricting the request law to a group of at most $m$ pages, renormalizing, and maximizing the resulting Shannon entropy. They relate this to the size of a group of comparable probabilities. Their results give linear dependence for their known-law strategy and for LFU. The LRU estimate in Section 4 is cubic. Section 6 asks whether LRU admits linear dependence.

The distinction from the entropy of the entire law is substantial. Give one page probability $1-\varepsilon$ and divide the remaining mass equally among $m$ pages. The whole-law entropy tends to zero at fixed $m$ as $\varepsilon$ tends to zero. The rare pages alone have subset entropy $\log_2 m$. [Pandurangan and Upfal (2001), Section 5](https://cs.brown.edu/people/eupfal/papers/SODA01.pdf) study the information supplied by source entropy about the performance of online paging. Here the parameter and the denominator both change.

[Appendix F of Kumar et al.](https://arxiv.org/abs/2607.03947) shows why a proof through static tail mass can lose a factor. LRU can already pay a logarithmic multiple of that mass. A further worst-case comparison of tail mass to the offline cost can multiply losses that occur on different laws. The [finite proof of Theorem 1.4](entropy.md) uses a common time scale for both costs. It charges repeat misses to individual tail pages and obtains an offline lower bound from the expected number of distinct requests in a block. The resulting factor $6(1+h)$ includes the baseline at zero entropy, where even the first request costs one. It applies to every finite horizon without an additive term. Theorem 1.1 transfers the order to full-history LRU-$K$.

Other comparisons use different restrictions on the law or the algorithm.

* [Mari, Mukherjee, Ren and Sankowski (2024), *Modeling Online Paging in Multi-Core Systems*](https://arxiv.org/abs/2401.05834v2) bound the limiting ratio of expected LRU and offline costs using probability mass in rank intervals. For power laws on at least $2m$ pages their bound depends only on the exponent. [Their examples](https://arxiv.org/pdf/2401.05834v2#page=17) include a harmonic gap for uniform requests and a logarithmic loss when a page is rare. A distribution-specific bound can be much smaller than the worst bound at a given subset entropy.
* [Christou (2026)](https://arxiv.org/abs/2612.11992) and [Kumar, Levin, Naor and Panigrahi (2026)](https://arxiv.org/abs/2612.20155) give logarithmic guarantees for stochastic $k$-server on general metrics. Their policies use the known law to choose centers and serve requests by round trips. Here a fixed recency policy uses only past requests and must leave the requested page resident.
* [Appendix A of the latter paper](https://arxiv.org/pdf/2612.20155#page=9) derives a harmonic gap for uniform requests on $m+1$ points by a coupon collector argument. [The finite uniform example](../Lru/Transfer.lean) starts empty and gives $(1+h)O_N\le12L_K$ for $m\ge2$ and $N\ge(m+1)m^2$. It bounds the growth rate without identifying the optimal leading constant.

## What the timestamps reveal

[O'Neil, O'Neil and Weikum (1993)](https://doi.org/10.1145/170035.170081) introduced LRU-$K$ in database buffering. The [COMFORT project](https://people.mpi-inf.mpg.de/~weikum/COMFORT/comfort-infosys-1994-1-s2.0-0306437994900043-main.pdf) places replacement in the wider setting of database tuning. Full-history LRU-$K$ in the [Lean model](../Lru/Defs.lean) retains information about pages even after eviction. Each request counts. Among incomplete records the victim has fewest observations and then earliest first occurrence.

The [1999 JACM analysis](https://doi.org/10.1145/300515.300518) randomizes the assignment of a known multiset of popularities to labels. The observation keeps the last $K$ occurrences of each label at their original positions. An erased request still leaves a gap. The following distinctions locate the scope of the counterexample.

| Passage | Mathematical issue | Relation to the manuscript |
| --- | --- | --- |
| Definition 3.6 | A competitor's resident set must be determined by the visible history and time. | Proposition 5.3 characterizes when the entire LRU-$K$ cache can be reconstructed. With more pages than slots, this holds exactly for $K=1$ or $m\le2$. |
| Theorem 3.4 and the following sentence on p. 104 | The cost formula conditions on the observation. The following assertion attributes pointwise minimization of that cost to LRU-$K$. | In Proposition 5.1 the cost is $8/25$ for LRU-2 and $7/25$ for a legal visible competitor. The observation has positive probability. This comparison alone leaves the ordering of average costs undecided. |
| Theorem 3.5 | Posterior ranking identifies the pages with largest conditional contributions. | Lemma 5.2 concerns the freely chosen prediction set. Its members need not all be resident. The Lean posterior argument takes visible counts and gap inclusions as inputs. |
| Lemma 3.8 and Theorem 3.9 | The protected ranks support a comparison against a smaller cache under restricted information. | Section 5 derives this comparison using the first $m-1$ ranks. A controller that remembers its actual cache may distinguish histories with the same observation. |

The [fixed-law ordering](../Lru/Dominance.lean) has a different quantifier. For each probability vector it averages over words, pairing them by a suffix exchange. An increasing reward improves in expectation with a longer history. The statement concerns prediction sets. Whether the expected miss count of the demand cache is always at most ordinary LRU's remains open in the manuscript.

[Boyar, Ehmsen, Kohrt and Larsen (2010), Theorem 1](https://imada.sdu.dk/u/kslarsen/Papers/Resources/BEKL10j/paper.pdf) give worst-case competitive ratio $Km$ for LRU-$K$ in their convention. They favor LRU-2 over LRU under relative worst order analysis, which compares worst permutations of a multiset. Both comparisons differ from expectations under independent draws. Their LRU tie rule among incomplete histories can also differ when $K>2$. [Chawla and Christou (2026)](https://arxiv.org/abs/2610.16045v2) study a further meaning of prediction in weighted caching, where a forecast of the next arrival time accompanies a request. The predictor here uses only past timestamps.

## Online optimality, memory and learning

[Bélády (1966)](https://doi.org/10.1147/sj.52.0078) studies replacement with future knowledge. [Aho, Denning and Ullman (1971)](https://doi.org/10.1145/321623.321632) study replacement with probabilistic information. Under independent requests with a known law, one can evict a least probable resident on a full miss. The resulting long-run rate protects the $m-1$ most popular pages and uses the remaining slot to serve outside requests. Keeping a fixed top $m$ and rejecting other requests would change that rate. Section 3 derives the rate from the demand rule.

[Cover's finite-memory bandit](https://doi.org/10.1016/S0019-9958(68)90382-3) and [finite-statistics tests](https://isl.stanford.edu/~cover/papers/paper014.pdf) illustrate how a clock lets the transition rule depend on time. [Cover and Hellman (1970)](https://doi.org/10.1109/TIT.1970.1054427) examine the time-invariant setting. For the Bernoulli testing problem, [Koplowitz (1975)](https://doi.org/10.1109/TIT.1975.1055332) gives a threshold of $q+1$ message values for $q$ hypotheses and vanishing error, as summarized by [Tay, Tsitsiklis and Win, p. 4771](https://web.mit.edu/jnt/www/Papers/J113-08-tandem.pdf#page=5).

In paging the hidden choice is a set of $m-1$ popular pages. Even for one such set, admission must accommodate any of $n-m+1$ outside labels. This forces probability to spread over full states. The [finite lower bound](../Lru/Filling.lean) caps the number of full configurations at $m\binom{n}{m}$ and permits any finite supply of partial configurations. The manuscript's $m+1$ threshold refers to auxiliary settings **per unordered resident set**, with the request number supplied separately. Physical order can encode information too. [Phelps and Thomas, Theorem 2](https://cyber.bibl.u-szeged.hu/index.php/actcybern/article/download/3207/3192#page=5) analyze CLIMB within a class of position-based policies for a law with one distinguished popularity.

[Bura et al.](https://arxiv.org/abs/2004.00472) analyze regret for learning popular objects, including LFU-Lite and partial observations. [Zhang, Alouf and Neglia (2025)](https://networking.ifip.org/2025/images/Net25_papers/1571127664.pdf) compress a perturbed-leader policy by dimension reduction. These results address finite regret or the space cost of an estimator. The learner here targets the known-law demand rate. Its convergence exponent can depend on the popularity gaps.

[Markov paging](https://doi.org/10.1137/S0097539794268042) allows the request law to depend on the preceding page. [Pabbaraju and Vakilian (2025)](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICALP.2025.123) analyze the dominating-distribution strategy for Markov paging against the optimal online policy. [Vakilian (2026)](https://arxiv.org/abs/2610.40824) gives matching lower bounds for that strategy and for a median rule under independent inter-arrival times. The logarithmic history threshold in Theorem 1.3 compares LRU-$K$ to a smaller online cache on independent page draws.

## Stationary ranks, timeouts and implementations

[Fagin (1977)](https://s3.us.cloud-object-storage.appdomain.cloud/res-files/500-jcss77.pdf) connects LRU miss ratios and working sets in a large-system limit. [Jelenković (1999)](https://www.ee.columbia.edu/~predrag/mypub/LRU_AAP99.pdf) analyzes move-to-front search cost and LRU faults under heavy tails. [Fricker, Robert and Roberts](https://arxiv.org/abs/1202.3974) explain a characteristic-time approximation, and [Jiang, Nain and Towsley](https://arxiv.org/abs/1707.06204) study its convergence under independent stationary request processes. In the finite proof, the equation for expected occupancy selects a block length. No eviction time is replaced by a deterministic approximation.

[Montazeri, Beaton and Makaroff (2018)](https://www.nicholasbeaton.com/papers/MBM2018.pdf) use an Erlang waiting-time model and Che's approximation to compare LRU-2 with 2-LRU. The latter is a cascade with an admission filter. [Garetto, Leonardi and Martina](https://doi.org/10.1145/2896380) analyze multistage policies and probabilistic insertion. [Johnson and Shasha's 2Q](https://www.vldb.org/conf/1994/P439.PDF) uses queues to separate patterns of reuse. None of those mechanisms is specified by a second timestamp alone.

[Denning's working set](https://denninginstitute.com/pjd/PUBS/WSModel_1968.pdf) uses a moving reference window. The timeout policy in Section 9 checks the age of a core page when a request arrives outside the core. A spare serves the request if no replacement is due. The [trace replay](../experiments/production/) charges for the payload and policy metadata. It includes [ARC](https://www.usenix.org/conference/fast-03/arc-self-tuning-low-overhead-replacement-cache), [S3-FIFO](https://www.cs.cmu.edu/~rvinayak/papers/s3-fifo-sosp-2023-fifo-queues-are-all-you-need-for-cache-eviction.pdf) and [TinyLFU](https://arxiv.org/abs/1512.00727) variants. Admission filters and bounded history are legitimate implementation choices that change the mathematical model.

## Formal precedents

[Sleator and Tarjan (1985), Theorem 6](https://doi.org/10.1145/2786.2793) give a pathwise bound for LRU. [Fiat et al. (1991)](https://arxiv.org/abs/cs/0205038) analyze randomized marking and the harmonic lower bound. CSLib Frontier formalizes related results in Lean.

| Formalization | Overlap and boundary |
| --- | --- |
| [LRU](https://www.cslib.io/cslib-frontier/CslibFrontier/DataStructure/Paging/LRU.html) | A recency list and an amortized potential prove the factor $m$ from a common initial cache. Here [det_path](../Lru/Deterministic.lean) counts distinct pages between offline misses from empty. |
| [Resource augmentation](https://www.cslib.io/cslib-frontier/CslibFrontier/DataStructure/Paging/ResourceAugmentation.html) | A stack property and unequal-capacity bound compare ordinary LRU with offline paging. The smaller opponent in Section 7 is online. |
| [Randomized marking](https://www.cslib.io/cslib-frontier/CslibFrontier/DataStructure/Paging/Marking.html) | The expectation is over the algorithm's random choices on a fixed word. The entropy and square comparisons average deterministic policies over a product law on words. |

The search on 21 December 2026 covered published proceedings, arXiv, author manuscripts, GitHub, search-indexed Palomar pages, the registry's [recent records](https://data.palomar-registry.org/recent.json) and Lean library documentation. Searches combined LRU-$K$, conditional optimality, stochastic paging, subset entropy, finite memory, characteristic time and formal verification. The registry-wide search API was inaccessible. The closest formal overlap located was the pathwise LRU comparison above. No matching proof of the finite stochastic square guarantee or its sharp frontier surfaced.
