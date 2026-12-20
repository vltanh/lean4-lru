# Timeout paging on production storage traces

**The fixed timeout had the highest mean miss rate among the main policies.** It beat bounded-history LRU-2 on 18 of 45 cases. The size of a loss matters. On Financial1 at 128 MiB the timeout saved 1,252,213 misses against LRU-2, yet ordinary LRU saved another 12,205. At 16 MiB on the same trace, timeout lost 3,712,524 misses to S3-FIFO. The largest improvement over ordinary LRU anywhere was under 0.014 percentage points. These traces give little reason to replace LRU with this fixed timeout.

[All 399 rows](results.csv) · [Trace counts](traces.csv) · [Input checksums](SHA256SUMS) · [Replay](replay.cpp) · [Runner](run.py) · [Tests](test.cpp)

## Results

Each cell below is the arithmetic mean of the page miss percentages for the indicated trace and budget pairs. Smaller is better. Each pair has equal weight. A win means the fixed timeout had strictly fewer misses, using unrounded counts. The read column counts read misses divided by reads during the same mixed replay. The final 90% column discards the first floor of 10% of references from the counts while preserving cache state.

| Policy | All 45 | OLTP (18) | Search (27) | Reads | Final 90% | Timeout wins / ties / losses |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Timeout, 102,560 | 58.432% | 20.177% | 83.935% | 57.028% | 57.355% | — |
| LRU-2, bounded history | 56.335% | 21.410% | 79.619% | 54.825% | 55.092% | 18 / 6 / 21 |
| ARC | 55.497% | 16.169% | 81.715% | 54.327% | 54.255% | 19 / 7 / 19 |
| S3-FIFO | 54.522% | **15.554%** | 80.500% | 53.326% | 53.194% | 15 / 6 / 24 |
| TinyLFU with LRU | 56.838% | 25.740% | 77.570% | 55.053% | 55.558% | 15 / 6 / 24 |
| W-TinyLFU | **53.256%** | 17.371% | 77.179% | **52.225%** | **51.852%** | 15 / 6 / 24 |
| LRU | 56.749% | 15.965% | 83.938% | 55.614% | 55.640% | 19 / 12 / 14 |
| Timeout scaled with core size | 59.650% | 33.654% | **76.981%** | 57.895% | 58.549% | 14 / 6 / 25 |

**Full-history LRU-2** fits in 39 cases. On these same 39 pairs it averaged **52.683%** versus **52.808%** for fixed timeout, with 12 timeout wins, 6 ties and 21 losses. Full-history LRU-2 requires a directory entry for every distinct page. Its directory alone exceeds 16 MiB on Financial1 and 16 and 64 MiB on WebSearch2 and WebSearch3. On WebSearch1 it exceeds 16 MiB. We omit these six cases and charge for the whole directory in every other case.

**Sensitivity to budget.** We first ran 16, 64, 128, 256 and 512 MiB. On these 25 pairs, fixed timeout averaged 71.224%, bounded LRU-2 71.644% and S3-FIFO 67.888%. Many search results were near 100% misses. We therefore added 1, 2, 4 and 8 GiB for every trace and kept all original rows. At 2 GiB on WebSearch3, fixed timeout missed 88.46% and W-TinyLFU 58.51%. Six pairs fit the whole working set for all policies. All have only compulsory misses. The budget range and relative weights affect the ranking. These are paired, deterministic replays of five logs from two workload families. They do not establish a ranking for other systems or a speedup in elapsed time.

## Trace model

We use all five [UMass storage traces](https://traces.cs.umass.edu/docs/traces/storage/) provided by Ken Bates (HP), Bruce McNutt (IBM) and the Storage Performance Council. Financial1 and Financial2 come from transaction processing at two financial institutions. WebSearch1, WebSearch2 and WebSearch3 come from one search engine. See the [SPC format](https://skulddata.cs.umass.edu/traces/storage/SPC-Traces.pdf). The repository distributes the input hashes and derived counts. The original logs stay at the source.

[parse.cpp](parse.cpp) reads each entire file in recorded order, without sampling, merging traces, or shuffling. We assume 512-byte logical sectors and interpret lengths in bytes. The cache key is the address space plus the aligned 4 KiB page number. Expand the half-open interval from 512 times the starting LBA through that offset plus the byte count into all touched pages in increasing order. Reads and writes both look up each page and follow the same admission rules. A write miss counts as a page miss even for a full overwrite. No physical read, dirty writeback, prefetch, I/O latency or concurrency model is implied. Every policy starts empty for each case.

| Trace | Source records | 4 KiB references | Reads | Distinct pages |
| --- | ---: | ---: | ---: | ---: |
| Financial1 | 5,334,987 | 9,163,441 | 1,779,045 | 978,117 |
| Financial2 | 3,699,195 | 5,436,254 | 4,406,274 | 375,426 |
| WebSearch1 | 1,055,448 | 3,996,352 | 3,995,896 | 1,593,753 |
| WebSearch2 | 4,579,809 | 17,255,078 | 17,253,074 | 2,223,762 |
| WebSearch3 | 4,261,709 | 16,410,264 | 16,407,702 | 2,214,332 |

The five files give 52,261,389 page references before replay across budgets. The parser skips 371 zero-length records, one incomplete final Financial2 record and one negative WebSearch3 address. Per-file exclusions appear in [traces.csv](traces.csv).

## Equal memory accounting

Each run chooses the largest whole number of frames $C$ that fits the same total byte budget. A frame costs 4,096 bytes. We reserve another 4,096 bytes for cache control state and array sentinels. Each directory slot has a 32-byte node and two 4-byte hash bucket heads. Node fields cover the key, hash link, queue links, history, queue identifier and counter. Ghosts use the same layout. All tables are preallocated. The simulator stores the metadata and charges for the payload without allocating unused data buffers. The input stream, test harness, allocator overhead and executable are outside the cache budget. This compares cache storage in these implementations. It does not measure process RSS or the most compact possible implementation of each algorithm.

| Policy | Directory slots | Extra storage |
| --- | ---: | ---: |
| Timeout, scaled timeout, LRU | $C$ | 0 |
| LRU-2 bounded | $2C$ | $4C$ bytes for the resident heap |
| LRU-2 full | number of distinct keys | $4C$ bytes for the resident heap |
| ARC | $2C$ | 0 |
| S3-FIFO | $2C-\lfloor C/10\rfloor$ | 0 |
| TinyLFU and W-TinyLFU | $C$ | $3C$ bytes for the sketch and doorkeeper |

Every row records the capacity, metadata, unused bytes and actual timeout. For example, at 16 MiB, timeout holds 4,055 pages, bounded LRU-2 holds 4,012, ARC holds 4,016, S3-FIFO holds 4,020 and each TinyLFU variant holds 4,052. The C++ replay and Python checker independently verify the byte sum and that an additional frame would exceed the budget.

## Policy choices

These are C++17 implementations for this experiment. Their parameters are fixed across workloads. The trace benchmark is separate from the independent-request theorems.

- **Timeout** uses the [paper's rule](../simulate.cpp) with $C-1$ core pages and one spare. A core hit refreshes the page. After filling, an outside request replaces the spare unless the oldest core page has missed the previous 102,560 references. In that case it enters the core, evicting the oldest core page on a miss or swapping on a spare hit. The scaled diagnostic rounds $102560(C-1)/4096$ to the nearest integer.
- **LRU-2** evicts by the second most recent timestamp. Pages with one touch are evicted first, oldest touch first. The bounded variant keeps the last reference for up to $C$ evicted keys, dropping the earliest evicted history when full. Full history retains every key. Only the allocation for this variant uses the final distinct count. Both versions update on every access with no correlated-reference filter.
- **[ARC](https://www.usenix.org/conference/fast-03/arc-self-tuning-low-overhead-replacement-cache)** uses two resident and two ghost lists, recency target initially zero and integer division in ghost-hit adjustments.
- **[S3-FIFO](https://www.pdl.cmu.edu/PDL-FTP/Storage/FIFOqueues-SOSP23_abs.shtml)** uses a 10% small target, a main queue and a main-sized ghost queue. New keys enter the small queue even during initial fill. Ghost hits enter the main queue. Counters saturate at three. Promotion needs two hits and resets the counter. Main reinsertion decrements it.
- **[TinyLFU](https://arxiv.org/abs/1512.00727)** uses LRU victim selection. A candidate must strictly beat the victim's estimated frequency, so misses can bypass admission. **W-TinyLFU** instead passes candidates out of a 1% LRU window into a segmented LRU main cache with an 80% protected target. Both use four rows of $C$ packed four-bit counters with conservative updates, plus an $8C$-bit Bloom doorkeeper with three probes. At sample size $10C$, halve the counters and sample count and clear the doorkeeper before processing the next request. This is a fixed-window implementation.
- **LRU** is the ordinary move-to-front baseline. The independently simulated LRU and timeout rules have equal capacity at each budget.

## Reproduction

From the repository root with C++17, Python 3.10 or later and bzip2 installed, run

```sh
make production-test
make production
```

The first target runs deterministic edge cases, randomized cache invariants and hit-by-hit comparisons with slow reference versions of timeout, both LRU-2 variants and LRU. It also checks coverage, counts and memory accounting in the committed CSVs. The second target downloads and verifies each compressed file, rebuilds both programs, reruns all cases and checks both CSVs byte for byte. The default work directory is `build/production`. To reuse local copies of the five original compressed files, run

```sh
python3 experiments/production/run.py --work-dir /path/to/trace-directory --jobs 2
```

Use `--summary-only` for a local validation of the stored results without downloads. No development tools beyond Python are needed for that check.
