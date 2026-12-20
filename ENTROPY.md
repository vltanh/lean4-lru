# Ordinary LRU against an offline optimum

Imagine giving the competing cache a copy of the entire future request sequence. How many extra misses can ordinary least recently used replacement incur? For independent requests, the worst possible factor grows linearly with one plus the largest entropy of any group of at most $k$ pages, after renormalizing the probabilities in the group. The proof works even for a short run starting with two empty caches.

## Checked statements

See the [Lean signatures and axiom report](checks/axioms.txt). All names here are in the namespace `Lru.Price`. Fix a finite catalogue $I$, probabilities $p_i>0$ summing to one, capacity $k\ge1$ and any horizon $N\ge0$. Use the support as the catalogue. Define

$$
h=\max_{S\subseteq I,\ 1\le |S|\le k}
  \sum_{i\in S}\frac{p_i}{p(S)}\log_2\frac{p(S)}{p_i}.
$$

- [ordinary_lru](Lru/Ordinary.lean) proves $\mathbb E\,\mathrm{LRU}\le 2641(1+h)\mathbb E\,\mathrm{OPT}$. The coefficient is a conservative proof bound.
- [by_bands](Lru/Ordinary.lean) can be much stronger. For $k<|I|$ let $H$ consist of $k$ most probable pages. Suppose each interval $[a,2a)$, $a>0$, contains the probabilities of at most $b$ members of $H$, with $b\ge1$. Set $L=4(5+\ln b)$ and $A=16(L+2)+L$. Then the factor is at most $1+6A$. The proof constructs $H$ and derives an admissible $b=2\exp(h)$ from entropy. If the catalogue fits, LRU pays only compulsory misses.
- [ordinary_chain](Lru/Width.lean) proves the exact chain in Theorem 1.4 with $B$ the largest number of head probabilities in one such band. The coefficients are $2233(1+\ln B)$ and $4466(1+h)$, respectively. The direct entropy bound above saves a factor in the conversion.
- [uniform_entropy, log_lower and ordinary_sharp](Lru/Sharp.lean) take the uniform law on $k+1$ pages. For $k\ge2$ and every $N\ge(k+1)k^2$, $h=\log_2 k$ and $(1+h)\mathbb E\,\mathrm{OPT}\le 12\mathbb E\,\mathrm{LRU}$. The same example has band size $k$. It proves sharp order for both measures. The proof makes no claim about optimal numerical constants.

## Model and proof strategy

[Stream](Lru/Stream.lean) averages over words by the finite product law, with the latest request on the left. Ordinary LRU uses the distinct reuse distance definition. The first occurrence of each page misses. Every repeat misses exactly when at least $k$ distinct other pages have appeared since its previous use. Those pages occupy the $k$ most recent distinct positions before the request. [Offline](Lru/Offline.lean) defines legal demand-paging runs by induction from empty. Hits preserve the set. Misses insert the page and evict exactly one old resident if full. OPT is the least miss count among all such runs on each realized word, with eviction choices allowed to depend on the future.

This proof takes a different route from the stationary argument in Section 9 of the [paper](paper/main.pdf). It starts with the exact finite request process. In particular, the moment and cost hypotheses in the earlier [comparison lemma](Lru/Entropy.lean) are absent from the final statements.

### 1. Charge the offline cache for distinct pages

[Horizon](Lru/Horizon.lean) finds $\theta\ge1$ by continuity so that

$$
\sum_{i\in H}e^{-p_i\theta} = F = \sum_{j\notin H}(1-e^{-p_j\theta}).
$$

In a block of $d=\lceil 2\theta\rceil$ requests the expected number of distinct pages is at least $k+F$. Indeed, each absence probability is at most $e^{-2p_i\theta}$. Squaring the absence factors at $\theta$ and using the ordering across the head and tail gives the claim by [block](Lru/Entropy.lean). At most $k$ distinct pages can already be present at the start of a block, even with foresight. If $N\ge d$, charge complete blocks. For $0<N<d$, subadditivity bounds the distinct count in $d$ requests by the sum over $\lfloor d/N\rfloor+1$ blocks of length $N$, each charged to compulsory misses from empty. Since $d\le3\theta$, altogether

$$
NF\le 6\theta\,\mathbb E\,\mathrm{OPT}.
$$

### 2. Express LRU repeats as a finite sum

Let $Pf(S)=\sum_i p_i f(S\cup\{i\})$ and $V_m f=\sum_{r=0}^{m-1}P^r f$. For $H\subseteq U$ define

$$
f_U(S)=\sum_{i\in H}p_i^2\,\mathbf 1\{i\notin S,\ |S\cap U|\ge k\}.
$$

With $m$ past requests, the probability of a repeat miss on a head page is $V_m f_I(\varnothing)$ by [head_step](Lru/Stream.lean). The two factors of $p_i$ select the present and previous copies. The $r$ intervening requests form $S$ and cannot contain $i$. Since $f_H=0$, insert tail labels into $U$ in decreasing probability order. Charge each increment $g=f_{U\cup\{j\}}-f_U$ to the new page of probability $q=p_j$.

### 3. Bound the effect of a single insertion

[Smooth](Lru/Smooth.lean) uses a finite independent random subset in which $i$ is present with probability $1-e^{-p_it}$. Write $E_t$ for its expectation. Differentiating the finite product gives

$$
v(t)=E_t V_m g,\qquad v'(t)=E_t(P^m g-g)\ge-E_t g.
$$

Here $v(0)=V_m g(\varnothing)$ and $v(t)\to0$ as $t\to\infty$, since $g(I)=0$. Write $D(t)$ for the probability that $|S\cap U|\ge k$ and $w_i(t)$ for the probability that adding $i$ changes this event from false to true. Then

$$
D'=\sum_i p_i w_i,\qquad G=\sum_{i\in H}p_i^2w_i,\qquad E_t g=(1-e^{-qt})G(t).
$$

The last identity follows by separating the independent presence of $j$. In [Gate](Lru/Gate.lean), changing just one inclusion probability from time $t/2$ to $t$ shows that $(e^{p_it/2}-1)w_i\le D(t)-D(t/2)$. [Bands](Lru/Bands.lean) splits the sum at $x=p_it=L$. For $x\le L$, charge $t p_i^2w_i$ to $Lp_iw_i$. For $x>L$ use $x^2\le(e^{x/2}-1)/(bx)$ and the geometric band sum $\sum_{i\in H:\ p_it\ge1}1/(p_it)\le2b$. Thus

$$
tG(t)\le L D'(t)+2\frac{D(t)-D(t/2)}t .
$$

[Telescope](Lru/Telescope.lean) applies the mean value theorem on $[a,2a]$. If $E_tg\le rtG(t)$ there, then $v(a)-v(2a)\le r(L+2)(D(2a)-D(a/2))$. Sum on successive powers of two, splitting at $T=\theta/2$. Below $T$ use $r=q$. Above $T$ use either $q$ or $2/\theta$. This gives

$$
V_m g(\varnothing)\le 2(L+2)(qD(T)+r).
$$

For $q\theta\le1$ take $r=q$ and use $q\theta\le2(1-e^{-q\theta})$. Otherwise [Crossing](Lru/Crossing.lean) bounds $D(T)\sum_{i\in H}e^{-p_iT}$ by $|U\setminus H|+1$. Removing one label from a successful set leaves at least $k-1$ seen labels in $U$, so at most $|U\setminus H|+1$ head labels can be absent. Each previously inserted tail page and $j$ contributes at least $1/2$ to $F$. Also $\sum_{i\in H}e^{-p_iT}\ge q\theta F$ since $e^{p_i\theta/2}\ge q\theta$. Hence $qD(T)\le2/\theta$. Taking $r=2/\theta$ now gives the same bound in both cases in [InsertPrice](Lru/InsertPrice.lean),

$$
\theta V_m g(\varnothing)\le16(L+2)(1-e^{-q\theta}).
$$

### 4. Sum the charges

Summing over inserted pages bounds the probability of a repeat miss on the head by $16(L+2)F/\theta$. Each tail page can miss only when requested and satisfies $q\theta\le4(1+\ln b)(1-e^{-q\theta})$ by [tail_bound](Lru/Bands.lean). Summing over requests gives expected repeat cost at most $NAF/\theta$. The first occurrence of every page is compulsory for both policies. Combining with Step 1 gives the band bound. A group of $s$ head probabilities within a factor two has normalized maximum at most $2/s$, hence entropy at least $\log_2(s/2)$. This implies the claimed entropy bound.

### 5. Show sharpness without a steady state

[Phases](Lru/Phases.lean) starts a new phase whenever the next request would introduce a $(k+1)$st distinct page. The new phase starts with that request. For every page $e$ outside the current phase, there exists a legal run with misses plus the indicator that $e$ is resident bounded by the number of residents plus the number of resets. Thus OPT pays at most $k$ plus the reset count.

[Uniform](Lru/Uniform.lean) uses the potential $\ln((k+1)/(k+1-r))$ for $r$ distinct pages in the phase, plus $\ln k$ for every reset. Its conditional expected increase is at most $2/(k+1)$, while LRU misses with probability at least $1/(k+1)$ on each request. Therefore $(\ln k)\mathbb E\,\mathrm{OPT}\le k\ln k+2N/(k+1)$. The stated horizon absorbs the first term. [Sharp](Lru/Sharp.lean) then converts natural logarithms into bits.

Run `make formal` at the repository root to rebuild the proofs and audit the transitive axiom dependencies.
