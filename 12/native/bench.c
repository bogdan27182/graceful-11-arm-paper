#include "exact.h"
int main(int argc, char **argv) {
    if (argc < 3 || argc > 4) {
        fprintf(stderr, "usage: bench ms_per_leaf proof_file_or_dash [cuts] < word.in+tasks\n");
        return 2;
    }
    double timeout = atof(argv[1]) / 1000;
    if (argc == 4)
        cut_budget = atoi(argv[3]);
    if (strcmp(argv[2], "-")) {
        stream = fopen(argv[2], "wb");
        if (!stream)
            return 2;
    }
    load_input();
    int total = integer(), closed = 0, witnesses = 0;
    double start = clock_seconds();
    for (int a = 0; a < total; a++) {
        int n = read_case();
        double begin = clock_seconds();
        uint64_t v = visits, p = pivots;
        Result result = decide(n, timeout, 10000000);
        if (result == COVER)
            closed++;
        if (result == WITNESS)
            witnesses++;
        printf("%d %s %d %d %" PRIu64 " %" PRIu64 " %.6f %zu\n", a,
               result == COVER  ? "PROVED"
               : result == OPEN ? "OPEN"
                                : "WITNESS",
               n - N - 2, num_use, visits - v, pivots - p, clock_seconds() - begin,
               result == COVER ? size : 0);
        if (stream) {
            fputc(result, stream);
            if (result == WITNESS)
                fwrite(solution.v, sizeof(int), N, stream);
            if (result == COVER)
                fwrite(proof, 1, size, stream);
            if (ferror(stream))
                return 2;
        }
    }
    if (stream && fclose(stream))
        return 2;
    fprintf(stderr,
            "%s %d/%d proofs %d witnesses %.4fs %" PRIu64 " nodes %" PRIu64 " pivots %" PRIu64
            " cuts %" PRIu64 " bisect %d range\n",
            word, closed, total, witnesses, clock_seconds() - start, visits, pivots, cuts,
            bisections, too_large);
    free(proof);
    return closed == total ? 0 : 1;
}
