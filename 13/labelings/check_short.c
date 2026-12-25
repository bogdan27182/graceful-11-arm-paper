// Feed the decompressed bytes of short9.bin.zst to this program.
// Each labeling omits the common hub 0 and is stored from the hub outward.
// Sorted length lists are implicit and enumerated here in lexicographic order.
#include <stdio.h>
#include <stdlib.h>

enum { MAX_ARMS = 10, MAX_LENGTH = 12, MAX_EDGES = MAX_ARMS * MAX_LENGTH };
static int length[MAX_ARMS];
static long lists, edges;

static void reject(int n, const char *why) {
    fprintf(stderr, "%s for list", why);
    for (int i = 0; i < n; ++i)
        fprintf(stderr, " %d", length[i]);
    fputc('\n', stderr);
    exit(EXIT_FAILURE);
}

static void check(int n, int m) {
    unsigned char labels[MAX_EDGES + 1] = {0};
    unsigned char differences[MAX_EDGES + 1] = {0};
    for (int i = 0; i < n; ++i) {
        int prev = 0;
        for (int j = 0; j < length[i]; ++j) {
            int v = getchar();
            if (v == EOF)
                reject(n, "unexpected end of input");
            if (v < 1 || v > m || labels[v])
                reject(n, "invalid or repeated vertex label");
            labels[v] = 1;
            int d = abs(v - prev);
            if (d < 1 || d > m || differences[d])
                reject(n, "invalid or repeated difference");
            differences[d] = 1;
            prev = v;
        }
    }
    for (int j = 1; j <= m; ++j)
        if (!labels[j] || !differences[j])
            reject(n, "missing label or difference");
    ++lists;
    edges += m;
}

static void enumerate(int n, int i, int low, int sum) {
    if (i == n) {
        check(n, sum);
        return;
    }
    for (int x = low; x <= MAX_LENGTH; ++x) {
        length[i] = x;
        enumerate(n, i + 1, x, sum + x);
    }
}

int main(void) {
    for (int n = 9; n <= 9; ++n) {
        lists = edges = 0;
        enumerate(n, 0, 2, 0);
        // C(n + 10, n) sorted lists. Complement x -> 14 - x and
        // reverse each list to see that the mean length is 7.
        if (lists != 92378L || edges != 7L * n * lists)
            return EXIT_FAILURE;
        printf("%d arms, %ld hub-zero labelings, %ld edges checked\n", n, lists, edges);
    }
    if (getchar() != EOF || ferror(stdin)) {
        fputs("extra data or input error\n", stderr);
        return EXIT_FAILURE;
    }
    return EXIT_SUCCESS;
}
