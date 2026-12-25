CFLAGS = -std=gnu17 -O3 -DARMS=13 -mavx2 -mpopcnt -Wall -Wextra -Werror -Wno-unused-function
PROGRAMS = bench verify formulas
HEADERS = problem.h input.h region.h projected.h bank.h
all: $(PROGRAMS) $(PROGRAMS:%=%5)
bank.h: ../labelings/supply.py ../../12/labelings/alpha4.txt ../../12/labelings/short.py
	python3 -IBS $< > $@.tmp && mv $@.tmp $@
bench bench5: exact.h
$(PROGRAMS): %: %.c $(HEADERS)
	$(CC) $(CFLAGS) -DGENERAL_FIVE=0 $< -o $@
$(PROGRAMS:%=%5): %5: %.c $(HEADERS)
	$(CC) $(CFLAGS) -DGENERAL_FIVE=1 $< -o $@
clean:
	rm -f $(PROGRAMS) $(PROGRAMS:%=%5) bank.h bank.h.tmp
.PHONY: all clean
