// Input shared by the independent certificate reader and the search program.
#include "input.h"
#include <inttypes.h>
#include <limits.h>
#include <stdbool.h>
#include <time.h>
#ifdef NDEBUG
#error "Build with assertions enabled"
#endif

enum { MAX_PATH = 144, MAX_USE = 60, MAX_ROWS = 1536, MAX_LEVEL = 192, COEFF = 200000 };
_Static_assert(MAX_USE < 64, "uint64_t rule mask");
typedef enum { OPEN, COVER, WITNESS } Result;
static Form rows[MAX_ROWS];
static int use_ids[MAX_USE], num_use;
static int row_ok(Form f) {
    for (int i = 0; i <= N; i++)
        if (f.a[i] < -COEFF || f.a[i] > COEFF)
            return 0;
    return 1;
}
static int read_case(void) {
    int depth = integer();
    num_use = integer();
    assert(depth >= 0 && depth <= MAX_PATH && num_use >= 0 && num_use <= MAX_USE);
    getlist(use_ids, num_use);
    for (int i = 0; i < num_use; i++)
        assert(use_ids[i] >= 0 && use_ids[i] < nrules);
    memcpy(rows, domain, sizeof domain);
    for (int i = N + 2; i < N + 2 + depth; i++) {
        getlist(rows[i].a, N + 1);
        assert(row_ok(rows[i]));
    }
    return N + 2 + depth;
}
static double clock_seconds(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec + 1.e-9 * t.tv_nsec;
}
static int is_witness(Point h, int n) {
    for (int j = 0; j < n; j++)
        if (eval(rows[j], h) < 0)
            return 0;
    for (int j = 0; j < num_use; j++)
        if (holds(root[use_ids[j]], h))
            return 0;
    return 1;
}
