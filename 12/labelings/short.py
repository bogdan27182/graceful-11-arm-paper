"""Finite four-arm supply table, checked before use."""
from itertools import combinations, combinations_with_replacement
from pathlib import Path


def check():
    bank = set()
    for line in Path(__file__).with_name('alpha4.txt').read_text().splitlines():
        flag,n,*data = line.split()
        assert flag=='D' and n=='4'
        a = tuple(map(int,data[:4]))
        k = int(data[4])
        y = list(map(int,data[5:]))
        assert 2<=a[0]<=a[1]<=a[2]<=a[3]<=12
        assert k==sum(i//2 for i in a)
        assert sorted(y)==list(range(1,sum(a)+1))
        edges=[]
        for i in a:
            last=0
            for v in y[:i]:
                assert (v<=k)!=(last<=k)
                edges.append(abs(v-last))
                last=v
            y=y[i:]
        assert sorted(edges)==list(range(1,sum(a)+1))
        assert a not in bank
        bank.add(a)
    return bank


BANK=check()
MISSING={}
for a in combinations_with_replacement(range(2,13),4):
    if a not in BANK:
        MISSING.setdefault(tuple(i%2 for i in a),[]).append(a)

if __name__=='__main__':
    print(len(BANK),'verified four-arm supply labelings')
    for n in range(4,8):
        total=bad=0
        for a in combinations_with_replacement(range(2,13),n):
            total+=1
            if not any(t in BANK for t in combinations(a,4)):
                bad+=1
        print(n,'arms,',bad,'of',total,'without a supplied four')
