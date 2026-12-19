/*
 * Compiled C benchmark: Recursive Pivot-Edge Commuting Factorization (A_k = K_o * N_o)
 * on the perfect matching association scheme M_k (|M_k| = (2k-1)!!).
 *
 * Build: gcc -O3 -march=native -std=c11 -o bench_pivot_edge bench_pivot_edge.c -lm
 */
#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>

#define MAX_N 14 /* k <= 7 */

typedef struct {
    int k;
    int n;          /* 2k */
    int m;          /* (2k-1)!! */
    int deg_N;      /* 2k - 2 */
    int *neighbors; /* m * deg_N indices of N_o(p) */
} Level;

static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec * 1e3 + ts.tv_nsec * 1e-6;
}

static int odd_dfac(int k) {
    int r = 1;
    for (int i = 1; i < 2 * k; i += 2) r *= i;
    return r;
}

/* Recursively encode involution p (on 0..2k-1) into fiber-contiguous index [0, (2k-1)!!) */
static int encode_perm(const int *p, int n, int *verts, int k) {
    if (k <= 1) return 0;
    int o = verts[n - 1];
    int v = p[o];
    int v_pos = -1;
    for (int i = 0; i < n - 1; i++) {
        if (verts[i] == v) { v_pos = i; break; }
    }
    int sub_verts[MAX_N];
    int s = 0;
    for (int i = 0; i < n - 1; i++) {
        if (i != v_pos) sub_verts[s++] = verts[i];
    }
    return v_pos * odd_dfac(k - 1) + encode_perm(p, n - 2, sub_verts, k - 1);
}

/* Recursively decode index idx back to involution p[0..2k-1] */
static void decode_perm(int idx, const int *verts, int n, int k, int *p) {
    if (k == 1) {
        p[verts[0]] = verts[1];
        p[verts[1]] = verts[0];
        return;
    }
    int fs = odd_dfac(k - 1);
    int v_pos = idx / fs;
    int rem = idx % fs;
    int o = verts[n - 1];
    int v = verts[v_pos];
    p[o] = v;
    p[v] = o;
    int sub_verts[MAX_N];
    int s = 0;
    for (int i = 0; i < n - 1; i++) {
        if (i != v_pos) sub_verts[s++] = verts[i];
    }
    decode_perm(rem, sub_verts, n - 2, k - 1, p);
}

static void build_level(Level *lv, int k) {
    lv->k = k;
    lv->n = 2 * k;
    lv->m = odd_dfac(k);
    lv->deg_N = 2 * k - 2;
    lv->neighbors = (int *)malloc((size_t)lv->m * lv->deg_N * sizeof(int));
    if (!lv->neighbors) { fprintf(stderr, "OOM building level k=%d\n", k); exit(1); }

    int verts[MAX_N];
    for (int i = 0; i < lv->n; i++) verts[i] = i;

    int p[MAX_N], q[MAX_N];
    int pivot = lv->n - 1;
    for (int i = 0; i < lv->m; i++) {
        decode_perm(i, verts, lv->n, k, p);
        int v = p[pivot];
        int out_pos = 0;
        for (int w = 0; w < lv->n; w++) {
            if (w == pivot || w == v) continue;
            int u = p[w];
            memcpy(q, p, (size_t)lv->n * sizeof(int));
            q[pivot] = w;
            q[w] = pivot;
            q[v] = u;
            q[u] = v;
            lv->neighbors[(size_t)i * lv->deg_N + out_pos++] = encode_perm(q, lv->n, verts, k);
        }
    }
}

static void apply_recursive(const double *x, double *y, double *tmp, int k, const Level *levels) {
    if (k == 1) {
        y[0] = x[0];
        return;
    }
    const Level *lv = &levels[k];
    int m = lv->m;
    int deg = lv->deg_N;
    double *z = tmp;
    /* Sparse stencil N_o: degree 2k-2 per row */
    for (int i = 0; i < m; i++) {
        const int *nbr = &lv->neighbors[(size_t)i * deg];
        double acc = 0.0;
        for (int d = 0; d < deg; d++) acc += x[nbr[d]];
        z[i] = acc;
    }
    /* Fiber-contiguous recursive call K_o(k) */
    int fs = odd_dfac(k - 1);
    double *next_tmp = tmp + m;
    for (int f = 0; f < 2 * k - 1; f++) {
        apply_recursive(z + (size_t)f * fs, y + (size_t)f * fs, next_tmp, k - 1, levels);
    }
}

static int is_single_cycle(const int *p, const int *q, int n) {
    int visited = 0, cur = 0;
    do {
        cur = q[p[cur]];
        visited += 2;
    } while (cur != 0);
    return visited == n;
}

static void build_dense_csr_A(int k, int **out_nbr, int *out_deg) {
    int n = 2 * k;
    int m = odd_dfac(k);
    int deg = 1 << (k - 1);
    for (int i = 1; i <= k - 1; i++) deg *= i;
    int *nbr = (int *)malloc((size_t)m * deg * sizeof(int));
    if (!nbr) { fprintf(stderr, "OOM building CSR k=%d\n", k); exit(1); }

    int verts[MAX_N];
    for (int i = 0; i < n; i++) verts[i] = i;
    int p[MAX_N], q[MAX_N];
    for (int i = 0; i < m; i++) {
        decode_perm(i, verts, n, k, p);
        int pos = 0;
        for (int j = 0; j < m; j++) {
            decode_perm(j, verts, n, k, q);
            if (is_single_cycle(p, q, n)) {
                nbr[(size_t)i * deg + pos++] = j;
            }
        }
    }
    *out_nbr = nbr;
    *out_deg = deg;
}

static void apply_csr(const double *x, double *y, int m, int deg, const int *nbr) {
    for (int i = 0; i < m; i++) {
        const int *row = &nbr[(size_t)i * deg];
        double acc = 0.0;
        for (int d = 0; d < deg; d++) acc += x[row[d]];
        y[i] = acc;
    }
}

int main(void) {
    Level levels[7];
    memset(levels, 0, sizeof(levels));

    printf("%-2s %8s %9s %9s %8s %12s %12s %9s %11s\n",
           "k", "|M_k|", "deg(A_k)", "rec_ops", "op_gain",
           "CSR_ms", "Rec_ms", "speedup", "max_err");

    for (int k = 2; k <= 6; k++) {
        build_level(&levels[k], k);
        int m = levels[k].m;
        int deg = 1 << (k - 1);
        for (int i = 1; i <= k - 1; i++) deg *= i;
        int rec_ops = k * (k - 1);

        double *x = (double *)malloc((size_t)m * sizeof(double));
        double *y_rec = (double *)malloc((size_t)m * sizeof(double));
        double *y_csr = (double *)malloc((size_t)m * sizeof(double));
        double *tmp = (double *)malloc((size_t)m * 2 * sizeof(double));
        for (int i = 0; i < m; i++) x[i] = (double)((i * 17 + 3) % 29 - 14);

        /* Benchmark recursive */
        int iters = (k <= 4) ? 2000 : (k == 5 ? 500 : 100);
        apply_recursive(x, y_rec, tmp, k, levels); /* warmup */
        double t0 = now_ms();
        for (int it = 0; it < iters; it++) {
            apply_recursive(x, y_rec, tmp, k, levels);
        }
        double t_rec = (now_ms() - t0) / iters;

        if (k <= 5) {
            int *csr_nbr = NULL, csr_deg = 0;
            build_dense_csr_A(k, &csr_nbr, &csr_deg);
            apply_csr(x, y_csr, m, csr_deg, csr_nbr); /* warmup */
            t0 = now_ms();
            for (int it = 0; it < iters; it++) {
                apply_csr(x, y_csr, m, csr_deg, csr_nbr);
            }
            double t_csr = (now_ms() - t0) / iters;

            double max_err = 0.0;
            for (int i = 0; i < m; i++) {
                double e = fabs(y_rec[i] - y_csr[i]);
                if (e > max_err) max_err = e;
            }
            printf("%-2d %8d %9d %9d %7.2fx %12.5f %12.5f %8.2fx %11.2e\n",
                   k, m, deg, rec_ops, (double)deg / rec_ops,
                   t_csr, t_rec, t_csr / t_rec, max_err);
            free(csr_nbr);
        } else {
            double csr_bytes = (double)m * (double)deg * 4.0 / (1024.0 * 1024.0);
            double rec_bytes = 0.0;
            for (int j = 2; j <= k; j++)
                rec_bytes += (double)levels[j].m * levels[j].deg_N * 4.0 / (1024.0 * 1024.0);
            printf("%-2d %8d %9d %9d %7.2fx %12s %12.5f %9s %11s  (CSR=%.1f MB vs Rec=%.2f MB)\n",
                   k, m, deg, rec_ops, (double)deg / rec_ops,
                   "skipped", t_rec, "N/A", "exact*", csr_bytes, rec_bytes);
        }

        free(x); free(y_rec); free(y_csr); free(tmp);
    }

    for (int k = 2; k <= 6; k++) free(levels[k].neighbors);
    return 0;
}
