// Emit each region as a postfix formula. This program never runs the solver.
#include "problem.h"
static void dump(int id) {
    if (id == YES || id == NO) {
        printf(" %c", id == YES ? 'T' : 'F');
        return;
    }
    const Node *e = &nodes[id];
    if (e->op == GE) {
        printf(" G");
        for (int i = 0; i <= N; i++)
            printf(" %d", e->f.a[i]);
    } else {
        dump(e->left);
        dump(e->right);
        printf(" %c", e->op == AND ? '&' : '|');
    }
}
int main(void) {
    load_input();
    printf("%s %d", word, nrules);
    for (int i = 0; i < N + 2; i++)
        for (int j = 0; j <= N; j++)
            printf(" %d", domain[i].a[j]);
    puts("");
    for (int i = 0; i < nrules; i++) {
        dump(root[i]);
        puts("");
    }
    return 0;
}
