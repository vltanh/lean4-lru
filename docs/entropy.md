# Ordinary LRU against an offline optimum

Imagine giving the competing cache a copy of the entire future request sequence. How many extra misses can ordinary least recently used replacement incur? For independent requests, the worst possible factor grows in proportion to one plus the largest entropy of any group of at most $k$ pages, after renormalizing the probabilities in the group. The proof works even for a short run starting with two empty caches.

This guide uses the Lean capacity variable $k$, written $m$ in the [paper](paper/main.pdf). The capital $K$ in LRU-K is the history length. See the [verification map](verification.md) for the separate comparison with full-history LRU-K.

## Checked statements

See the [Lean signatures and axiom report](../scripts/axioms.txt). All names here are in the namespace `Lru.Price`. Fix a finite catalogue $I$, probabilities $p_i>0$ summing to one, capacity $k\ge1$ and any horizon $N\ge0$. Use the support as the catalogue. Define

$$
h=\max_{S\subseteq I,\ 1\le |S|\le k}
  \sum_{i\in S}\frac{p_i}{p(S)}\log_2\frac{p(S)}{p_i}.
$$

Write $L$ and $O$ for the expected miss counts of LRU and the optimal offline policy on the same number of independent requests. Both start empty with $k$ slots. The **unconditional** bounds are

$$
L\le \min\{k,\ 6(1+h),\ 16+\tfrac72 h\ln 2\}\,O.
$$

The coefficient of $1+h$ can be reduced to one in two overlapping cases.

$$
(k\le 2\ \text{or}\ h\le\tfrac23)\ \Longrightarrow\ L\le(1+h)O.
$$

The last term improves on $6(1+h)$ above $10/(6-\tfrac72\ln 2)$ bits. At ten bits the last term is $16+35\ln 2\approx40.26$. These are guarantees on expected counts. They require no division by a possibly zero miss count.

| Statement | Lean entry point |
| --- | --- |
| Theorem 1.4 including all cases | [ordinary_entropy](../Lru/OrdinaryLRU.lean) |
| Uniform example, optimality and violation tests | [uniform_comparison, entropy_coefficients, necessary_conditions](../Lru/OrdinaryLRU.lean) |
| Minimum of the general factors | [ordinary_best](../Lru/Constant.lean) |
| Capacity bound $k$ | [det_path, det_bound](../Lru/Deterministic.lean) |
| General factor $6(1+h)$ | [ordinary_six](../Lru/Six.lean) |
| General factor $16+\tfrac72 h\ln 2$ | [ordinary_leading](../Lru/Leading.lean) |
| A comparison using the actual popularities | [Split.compare](../Lru/Comparison.lean) |
| Factor $2-Q^2$ for $k=2$ | [two_collision, ordinary_two](../Lru/TwoSlots.lean) |
| Factor $1+h$ for $k\le2$ or $h\le2/3$ | [ordinary_cases](../Lru/TwoThirds.lean) |
| Necessary conditions for a counterexample | [counterexample_region](../Lru/Constant.lean) |
| Exact optimum on the low-entropy class and bounds on the unrestricted optimum | [two_thirds_optimal, constant_bounds, optimal_valid](../Lru/Constant.lean) |

**What is optimal?** For any set of allowed entropy values, `valid` is the set of real $C$ for which $L\le C(1+h)O$ holds throughout that class. The infimum for all entropies is attained and lies in **$[1,6]$**. Deciding whether it is 1 remains open. For $h\le2/3$ the least such coefficient is **1**. A single request on two equally likely pages with one slot already forces this lower bound. This example says nothing about the best coefficient at a fixed positive entropy. The dependence on entropy for large $k$ is sharp in order by the uniform example below.

## Model and proof strategy

[The model](../Lru/Defs.lean) averages over words by the finite product law, with the latest request on the left. Ordinary LRU uses the distinct reuse distance definition. The first occurrence of each page misses. Every repeat misses exactly when at least $k$ distinct other pages have appeared since its previous use. Those pages occupy the $k$ most recent distinct positions before the request. The inductive relation `Run` describes legal demand-paging paths from empty. Hits preserve the set. Misses insert the page and evict exactly one old resident if full. [OPT](../Lru/Offline.lean) is the least miss count among all such runs on each realized word, with eviction choices allowed to depend on the future.

The [paper](paper/main.pdf) gives full proofs in Section 10 and Appendix A. The formalization uses finite product expectations. There are no stationary, moment or cost-comparison premises.

## Two slots at every entropy

Let $Q=\sum_i p_i^2$ be the probability that two independent requests match. With two slots,

$$
L\le(2-Q^2)O\le(1+h)O.
$$

[Returns](../Lru/Returns.lean) identifies patterns that force the deterministic bound $L\le 2O$ to have slack. In chronological order, a pattern $b,a,b,c,b$ on three different labels earns a point at the miss on $c$, even if the middle $b$ repeats. Section 10.4 spells out the boundary cases. For every word, LRU misses plus points are at most twice the cost of every legal offline run. The proof keeps track of one pending point and accounts for overlaps.

[ReturnRate](../Lru/ReturnRate.lean) conditions on the request just before a miss candidate and bounds the point probability on a finite history. [TwoSlots](../Lru/TwoSlots.lean) proves that the expected number of points is at least $Q^2 L/(2-Q^2)$. [Collision](../Lru/Collision.lean) shows that $1-Q^2\le h$ for all $k\ge2$ by a binary entropy inequality and a geometric sum. The [independent replay](../scripts/returns.py) checks both the pathwise inequality and the expected cost comparison on small catalogues.

## Why coefficient one works for low entropy

Choose any $k-1$ fast pages $A$ and let $S$ be the nonempty set of remaining pages. Define

$$
M=\sum_{y\in S}p_y,\quad R=\frac{\sum_{y\in S}p_y(M-p_y)}{M},\qquad
s=M\sum_{i\in A}1/p_i.
$$

The useful quantity is the number $B_N$ of distinct fast pages requested plus the number of runs after deleting fast requests. For example, the remaining sequence $a,a,b,b,a$ contributes three runs. The key estimate is

$$
L\le(1+s)\mathbb E B_N,\qquad O\ge(1-s)\mathbb E B_N.
$$

- [Slow](../Lru/Slow.lean) bounds LRU on each word. Every slow repeat in the same run hits. A repeated fast miss on $i$ needs at least two **different** slow pages between requests to $i$. Reading backwards until the next $i$, the probability of first seeing $y$ and then a different slow page is at most $p_y(M-p_y)/p_i^2$. After weighting by $p_i$ and summing, the extra misses cost at most $Rs$ per step.
- [Projected](../Lru/Projected.lean) handles every legal offline path. At a change $x\to y$ that hits, both slow pages were resident just after $x$. Some fast page was absent. If all fast pages occurred before $x$ and all occurred between $x$ and $y$, a repeated fast miss pays for the saved slow miss. The gaps are disjoint. A one-bit potential records when the payment is available.
- [Races](../Lru/Races.lean) and [Wait](../Lru/Wait.lean) control the exceptions. A fast page missing in the gap costs at most $Rs$ per step after summing over pages. For a fast page $i$ unseen before the last slow request, write $b_m$ for that event's probability, with $b_0=0$. Then $b_{m+1}=(1-M)b_m+M(1-p_i)^m$. Summing gives $M\sum_{m<N}b_m\le s\sum_{m<N}p_i(1-p_i)^m$. This charges the second exception to the expected **first** fast misses.
- [Comparison](../Lru/Comparison.lean) combines these bounds with the expected slow run increment of at least $R$. For any $r\ge0$ with $(2+r)s\le r$ it proves $L\le(1+r)O$. This test is usable even at high entropy.

[Tight](../Lru/Tight.lean) retains the denominator $p_i+M$ in the first race. For $0\le h\le1$ a sufficient condition is

$$
(2+h)t\le h,\qquad t=\sum_{i\in A}\frac{M}{p_i+M}.
$$

The two types of repeated miss charges each cost at most $Rt$ per step. The condition implies $(1+h)M\le hp_i$ for every fast page, which pays for the remaining exceptions using the first fast misses.

For $k\ge3$ and $h\le2/3$, choose the most popular $k-1$ pages for $A$. Let $x$ be their smallest probability and $y,z$ the two largest remaining probabilities. [Grouped](../Lru/Grouped.lean) proves that the smaller-to-larger ratio in every pair is at most $d=9h/28$. This implies $y+z\le x$. Combine the two smaller labels into one and apply the binary estimate again to obtain $y+z\le dx$. Summing geometrically gives $(1-d^2)M\le dx$. [TwoThirds](../Lru/TwoThirds.lean) derives $t\le 7d/6=3h/8$, which is sufficient.

Any counterexample to coefficient one must have **$k\ge3$, more than $k$ pages and $2/3<h<k-1$**. It must violate the test for $s$ for every split, and, for $h\le1$, also the test for $t$. The first remaining capacity is three.

## General bound

### 1. Charge the offline cache for distinct pages

For $k<|I|$ let $H$ be the $k$ most probable pages. [Horizon](../Lru/Horizon.lean) finds $\theta\ge1$ by continuity so that

$$
\sum_{i\in H}e^{-p_i\theta} = F = \sum_{j\notin H}(1-e^{-p_j\theta}).
$$

Let $Q=\min(k,O)$, and let $J_d$ be the expected number of distinct pages in $d$ draws. [Credit](../Lru/Credit.lean) reserves part of the compulsory cost of starting empty. For every integer $d\ge0$ and $b\le\min(J_d-k,2k)$ it proves

$$
Nb\le d(O-Q/3).
$$

For $N\le d$ use concavity of $J_d$ and $3b\le2J_d$. For $N>d$, remove a final block of $d$ requests. It costs at least $J_d-k$ in expectation. Apply induction to the prefix. If its expected optimum is below $k$, use the additional fact that $O\ge J_d$.

Linearly interpolating the distinct counts gives $Nw\le t(O-Q/3)$ whenever $w\le k$ and $k+w\le\sum_i(1-e^{-p_i t})$. At $t=2\theta$ the [ordering of the head and tail](../Lru/Entropy.lean) gives **$NF\le2\theta(O-Q/3)$**. The reserved amount will pay for the first misses on head pages.

### 2. Express LRU repeats as a finite sum

Let $Pf(S)=\sum_i p_i f(S\cup\{i\})$ and $V_m f=\sum_{r=0}^{m-1}P^r f$. For $H\subseteq U$ define

$$
f_U(S)=\sum_{i\in H}p_i^2\,\mathbf 1\{i\notin S,\ |S\cap U|\ge k\}.
$$

With $m$ past requests, the probability of a repeat miss on a head page is $V_m f_I(\varnothing)$ by [head_step](../Lru/Stream.lean). The two factors of $p_i$ select the present and previous copies. The $r$ intervening requests form $S$ and cannot contain $i$. Since $f_H=0$, insert tail labels into $U$ in decreasing probability order. Charge each increment $g=f_{U\cup\{j\}}-f_U$ to the new page of probability $q=p_j$.

### 3. Bound the effect of a single insertion

[Smooth](../Lru/Smooth.lean) uses a finite independent random subset in which $i$ is present with probability $1-e^{-p_it}$. Write $E_t$ for its expectation. Differentiating the finite product gives

$$
v(t)=E_t V_m g,\qquad v'(t)=E_t(P^m g-g)\ge-E_t g.
$$

Here $v(0)=V_m g(\varnothing)$ and $v(t)\to0$ as $t\to\infty$, since $g(I)=0$. Write $D(t)$ for the probability that $|S\cap U|\ge k$ and $w_i(t)$ for the probability that adding $i$ changes this event from false to true. Then

$$
D'=\sum_i p_i w_i,\qquad G=\sum_{i\in H}p_i^2w_i,\qquad E_t g=(1-e^{-qt})G(t).
$$

The last identity follows by separating the independent presence of $j$.

[Flux](../Lru/Flux.lean) bounds the derivative of the pivotal probability itself. Switching $i$ from absent to present changes the weight by its presence odds, giving

$$
(e^{p_i t}-1)(w_i'+p_iw_i)\le D'.
$$

Let $a=h\ln 2$, $z_i=(p_i t-a)_+$, and $C=a+123/50$. By [Envelope](../Lru/Envelope.lean) a subset of at most $k$ probabilities each at most $u$ has mass at most $e^a u$. Shifting the cutoff and applying summation by parts gives $\sum_{i\in H}z_i e^{-z_i}\le e^a$. [Boundary](../Lru/Boundary.lean) combines this estimate with the derivative bound. For

$$
K(t)=CD(t)-\sum_{i\in H} z_i(1-e^{-z_i})w_i(t)
$$

we have $K(0)=0$, $K\le CD$, $K'\ge tG$. In particular $v'\ge-(1-e^{-qt})K'/t$. [Chord](../Lru/Chord.lean) proves $D(t)\le e^{qt}/(e^{q\theta}-1)$ for $0\le t\le\theta$. Bounding the multiplier by $q$, or by its chord until $\theta$ and its value at $\theta$ thereafter, gives [Insertion](../Lru/Insertion.lean). With $\rho(x)=1-e^{-x}$ and $x=q\theta$,

$$
\theta V_mg(\varnothing)\le C\min\{x,\rho(x)+(x-\rho(x))/x\}.
$$

### 4. Combine costs and bound each tail page

Add $x$ to the right-hand side of the insertion bound to pay for every request to that tail page. Call the result $A(x)$. The expected number of distinct head pages is at most $Q$, so $L\le Q+(N/\theta)\sum_{j\notin H}A(p_j\theta)$. For a target factor $T\ge3$, it suffices to prove two inequalities with the same $m>0$.

$$
NF\le m\theta(O-Q/3),\qquad mA(x)\le T\rho(x).
$$

Indeed, the sum of $\rho(x)$ over tail pages equals $F$. This yields $L\le Q+T(O-Q/3)\le TO$.

**Universal coefficient 6.** Take $m=2$. [Price](../Lru/Price.lean) and [Affine](../Lru/Affine.lean) give $x\le a+27/25$ and, with $P(x)=1+x/2+x^2/12$,

$$
A(x)/\rho(x)\le\min\{x+2C,\ P(x)+C\min(P(x),3/2+x/12)\}.
$$

For $k\ge4$, [Crowding](../Lru/Crowding.lean) limits how many pages can have similar probabilities. If $r\le k$ probabilities are in $[q,bq]$, where $b>1$, then $r\gamma\le e^{a+\gamma-1}$ for every $\gamma>0$ with $b\le e^{\gamma(1-1/b)}$. Applying this to a tail page with one, two or three of the least probable head pages bounds the missing head count, hence $x$. [Window](../Lru/Window.lean) and [Ranges](../Lru/Ranges.lean) verify $A(x)\le3(1+h)\rho(x)$ over intervals covering $1/2\le h\le1.9$. For $h\ge1.9$, [Six](../Lru/Six.lean) uses $x\le0.7(1+h)$ followed by a quadratic bound up to $10/3$ bits and a linear one thereafter. The low-entropy proof covers the remaining range.

[Deterministic](../Lru/Deterministic.lean) also proves $L\le kO$ for every capacity, which handles $k\le3$. Between consecutive offline misses, the interval including the first miss uses at most $k$ distinct pages. Each can miss at most once in LRU.

**Smaller slope at high entropy.** Let $v=\min_{i\in H}p_i\theta$. For $0<u\le v$, [Elastic](../Lru/Elastic.lean) uses a block of length $(1+d)\theta$ with $d>0$. The missing head count falls to at most $e^{-ud}F$ while the distinct tail count is at least $F$. Thus one can use any $m\ge(1+d)/(1-e^{-ud})$. [Leading](../Lru/Leading.lean) bounds $mA(x)$ on intervals of $v$, starting with $m=2$ for $v\le3$ and ending with $m=7/6$ for $v\ge34.2$. This gives $T=16+7a/2$. Both tables in the paper use exact rational inequalities proved for whole intervals in Lean.

### 5. Sharp order and the band bound

[Phases](../Lru/Phases.lean) starts a new phase whenever the next request would introduce a $(k+1)$st distinct page. The new phase starts with that request. For every page $e$ outside the current phase, there exists a legal run with misses plus the indicator that $e$ is resident bounded by the number of residents plus the number of resets. Thus OPT pays at most $k$ plus the reset count.

[Uniform](../Lru/Uniform.lean) uses the potential $\ln((k+1)/(k+1-r))$ for $r$ distinct pages in the phase, plus $\ln k$ for every reset. Its conditional expected increase is at most $2/(k+1)$, while LRU misses with probability at least $1/(k+1)$ on each request. Therefore $(\ln k)\mathbb E\,\mathrm{OPT}\le k\ln k+2N/(k+1)$. For $k\ge2$ and $N\ge(k+1)k^2$ this gives $(1+h)O\le12L$ with $h=\log_2 k$. [Sharp](../Lru/Sharp.lean) then converts natural logarithms into bits.

[Width](../Lru/Width.lean) also proves $L\le2233(1+\ln B)O\le4466(1+h)O$, where $B$ is the largest number of head probabilities in a factor-two band $[u,2u)$.
