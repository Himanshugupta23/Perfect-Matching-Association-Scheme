"""Matrix-free recursive pivot-edge factorization for the global cycle kernel A_k
on the perfect matching association scheme M_k (|M_k| = (2k-1)!!).

Identity (exact, unweighted):
    A_k = K_o(k) * N_o = N_o * K_o(k)

where for any pivot vertex o:
- N_o connects a matching p (with p(o)=v) to the 2k-2 matchings obtained by
  choosing w not in {o, v} (with u = p(w)) and replacing {o,v},{w,u} with {o,w},{v,u}.
- K_o(k) is block-diagonal across the 2k-1 fibers {p : p(o)=v}, applying A_{k-1}
  independently on the remaining 2k-2 vertices.

With recursive highest-vertex indexing, every fiber of K_o(k) is contiguous.
Total additions per row drop from 2^(k-1) * (k-1)! to k * (k-1):
    k=4:   48 -> 12  (4.0x)
    k=5:  384 -> 20  (19.2x)
    k=6: 3840 -> 30  (128.0x)
    k=7: 46080 -> 42 (1097.1x)
"""
from __future__ import annotations

import math
import time


def double_factorial_odd(k: int) -> int:
    """Returns (2k - 1)!!, the size of M_k."""
    res = 1
    for i in range(1, 2 * k, 2):
        res *= i
    return res


def enumerate_matchings(vertices: tuple[int, ...]) -> list[tuple[int, ...]]:
    """Recursively enumerate perfect matchings in fiber-contiguous order.

    Always pairs the last vertex o = vertices[-1] with each v in vertices[:-1].
    Each matching is returned as a flat tuple mapping vertex-position -> partner.
    """
    n = len(vertices)
    if n == 0:
        return [()]
    if n == 2:
        a, b = vertices
        return [(a, b)]
    o = vertices[-1]
    out: list[tuple[int, ...]] = []
    for idx in range(n - 1):
        v = vertices[idx]
        rest = vertices[:idx] + vertices[idx + 1 : n - 1]
        for sub in enumerate_matchings(rest):
            out.append(sub + (v, o))
    return out


def pairs_to_perm(pairs: tuple[int, ...], n: int) -> tuple[int, ...]:
    """Convert flat edge list (a0, b0, a1, b1, ...) into involution array p[u]=v."""
    p = [0] * n
    for i in range(0, len(pairs), 2):
        u, v = pairs[i], pairs[i + 1]
        p[u] = v
        p[v] = u
    return tuple(p)


def is_single_cycle(p: tuple[int, ...], q: tuple[int, ...]) -> bool:
    """Return True iff p union q forms a single Hamiltonian cycle of length len(p)."""
    n = len(p)
    visited = 0
    cur = 0
    while True:
        cur = p[cur]
        cur = q[cur]
        visited += 2
        if cur == 0:
            break
    return visited == n


def build_level(k: int):
    """Precompute canonical index maps and N_o swap neighbors for level k."""
    n = 2 * k
    verts = tuple(range(n))
    matchings_pairs = enumerate_matchings(verts)
    perms = [pairs_to_perm(mp, n) for mp in matchings_pairs]
    idx_of = {p: i for i, p in enumerate(perms)}
    return perms, idx_of


def apply_N_o(x: list[float], perms: list[tuple[int, ...]], idx_of: dict[tuple[int, ...], int], pivot: int) -> list[float]:
    """Apply sparse transposition stencil N_o (degree 2k - 2 per row)."""
    m = len(x)
    y = [0.0] * m
    n = len(perms[0])
    for i, p in enumerate(perms):
        v = p[pivot]
        acc = 0.0
        for w in range(n):
            if w == pivot or w == v:
                continue
            u = p[w]
            if w > u:
                continue
            q = list(p)
            q[pivot] = w
            q[w] = pivot
            q[v] = u
            q[u] = v
            # Swap with both orientations of the edge {w, u}
            acc += x[idx_of[tuple(q)]]
            q2 = list(p)
            q2[pivot] = u
            q2[u] = pivot
            q2[v] = w
            q2[w] = v
            acc += x[idx_of[tuple(q2)]]
        y[i] = acc
    return y


def apply_A_recursive(x: list[float], k: int, tables: dict[int, tuple[list[tuple[int, ...]], dict[tuple[int, ...], int]]]) -> list[float]:
    """Compute exact y = A_k x recursively via A_k = K_o(k) * N_o."""
    if k == 1:
        return list(x)
    perms, idx_of = tables[k]
    z = apply_N_o(x, perms, idx_of, pivot=2 * k - 1)
    # Apply A_{k-1} independently on each of the (2k - 1) contiguous fibers
    fiber_size = double_factorial_odd(k - 1)
    y = [0.0] * len(x)
    for f in range(2 * k - 1):
        start = f * fiber_size
        end = start + fiber_size
        sub = apply_A_recursive(z[start:end], k - 1, tables)
        y[start:end] = sub
    return y


def apply_A_bruteforce(x: list[float], perms: list[tuple[int, ...]]) -> list[float]:
    """Direct O(|M_k|^2) single-cycle adjacency matvec (for verification)."""
    m = len(perms)
    y = [0.0] * m
    for i in range(m):
        pi = perms[i]
        acc = 0.0
        for j in range(m):
            if is_single_cycle(pi, perms[j]):
                acc += x[j]
        y[i] = acc
    return y


def verify():
    print(f"{'k':>2} {'|M_k|':>8} {'deg(A_k)':>10} {'rec_ops/row':>12} {'op_ratio':>10} {'max_abs_err':>13} {'exact?':>8}")
    tables = {}
    for k in range(1, 5):
        perms, idx_of = build_level(k)
        tables[k] = (perms, idx_of)
        m = len(perms)
        # Deterministic test vector
        x = [float((i * 17 + 3) % 29 - 14) for i in range(m)]
        y_rec = apply_A_recursive(x, k, tables)
        y_ref = apply_A_bruteforce(x, perms)
        max_err = max(abs(a - b) for a, b in zip(y_rec, y_ref))
        deg = (2 ** (k - 1)) * math.factorial(k - 1)
        rec_ops = k * (k - 1)
        ratio = (deg / rec_ops) if rec_ops else 1.0
        print(f"{k:>2} {m:>8} {deg:>10} {rec_ops:>12} {ratio:>9.2f}x {max_err:>13.2e} {str(max_err == 0.0):>8}")

    # Integer exact check at k=5 (|M_5|=945) on sample rows
    k = 5
    perms, idx_of = build_level(k)
    tables[k] = (perms, idx_of)
    m = len(perms)
    x = [float((i * 31 + 7) % 19 - 9) for i in range(m)]
    t0 = time.perf_counter()
    y_rec = apply_A_recursive(x, k, tables)
    t_rec = (time.perf_counter() - t0) * 1e3
    sample_rows = [0, 17, 211, 500, 944]
    max_err = 0.0
    for i in sample_rows:
        acc = sum(x[j] for j in range(m) if is_single_cycle(perms[i], perms[j]))
        max_err = max(max_err, abs(y_rec[i] - acc))
    deg = (2 ** (k - 1)) * math.factorial(k - 1)
    rec_ops = k * (k - 1)
    print(f"{k:>2} {m:>8} {deg:>10} {rec_ops:>12} {deg/rec_ops:>9.2f}x {max_err:>13.2e} {str(max_err == 0.0):>8}  (5 sample rows, t_rec={t_rec:.2f} ms)")


if __name__ == "__main__":
    verify()
