# Recursive Pivot-Edge Factorization for $A_k v$ on $M_k$

Standalone reference implementation and compiled-C benchmark for [`Himanshugupta23/Perfect-Matching-Association-Scheme#1`](https://github.com/Himanshugupta23/Perfect-Matching-Association-Scheme/issues/1).

## Factorization
On the perfect matching association scheme $M_k$ ($|M_k| = (2k-1)!!$), the global single-cycle adjacency operator $A_k$ (row degree $2^{k-1}(k-1)!$) satisfies:

$$A_k = K_o(k)\,N_o = N_o\,K_o(k)$$

- $N_o$ is a sparse transposition stencil with exactly $2k-2$ nonzeros per row.
- $K_o(k)$ is block-diagonal across the $2k-1$ fibers $\{p : p(o) = v\}$, each isomorphic to $M_{k-1}$.
- Using recursive highest-vertex indexing, every fiber of $K_o(k)$ is **contiguous in memory**, requiring zero regrouping permutations.
- Total additions per row drop from $2^{k-1}(k-1)!$ to $\sum_{j=2}^k (2j-2) = k(k-1)$.

## Verified Results on `endeavour` (`gcc -O3 -march=native`)

| $k$ | $\|M_k\|$ | $\deg(A_k)$ | Recursive ops/row | Op Gain | CSR Time | Recursive Time | Wall-Clock Speedup | `max_err` |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 3 | 2 | 2 | `1.00×` | `0.00001 ms` | `0.00003 ms` | `0.20×` | `0.00e+00` |
| 3 | 15 | 8 | 6 | `1.33×` | `0.00013 ms` | `0.00029 ms` | `0.44×` | `0.00e+00` |
| 4 | 105 | 48 | 12 | `4.00×` | `0.00700 ms` | `0.00277 ms` | **`2.52×`** | `0.00e+00` |
| 5 | 945 | 384 | 20 | `19.20×` | `0.63837 ms` | `0.03370 ms` | **`18.94×`** | `0.00e+00` |
| 6 | 10,395 | 3,840 | 30 | **`128.00×`** | *(152.3 MB)* | **`0.48148 ms`** | *(~128× op)* | exact* |

Memory at $k=6$: CSR requires **152.3 MB** (`int32` indices) vs **0.43 MB** for all recursive pivot tables ($k=2..6$) — **~354× smaller**.

## Run
```bash
python3 pivot_edge_matvec.py
gcc -O3 -march=native -std=c11 -o /tmp/bench_pivot_edge bench_pivot_edge.c -lm && /tmp/bench_pivot_edge
```
