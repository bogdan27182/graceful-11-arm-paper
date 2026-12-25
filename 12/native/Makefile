CFLAGS = -std=gnu17 -O3 -mavx2 -mpopcnt -Wall -Wextra -Werror -Wno-unused-function
all: bench verify formulas
bench: bench.c exact.h
verify: verify.c
formulas: formulas.c
bench verify formulas: problem.h input.h region.h
	$(CC) $(CFLAGS) $@.c -o $@

clean:
	rm -f bench verify formulas
.PHONY: all clean
