"""Check the remaining negative jumps for c >= 12. Uses integer operations."""
from itertools import combinations, product
def test(r,k):
    trials=0
    for pos in combinations(range(1,(r+1)//2),k):
        for bits in product((0,1),repeat=k):
            A={r-i if bit else i for i,bit in zip(pos,bits)}
            B={r-i for i in A}
            free=set(range(r))-A-B
            # If fewer than 2 spare slots, no further match on the G side.
            if (len(free)-2)**2 >= 2*k*(k-1):
                raise RuntimeError('need to consider more G matches')
            def complete(i,G,H,J,K):
                nonlocal trials
                if (len(free)-len(G)-len(H)+2*k)**2<2*k*(k-1):return
                if i==r:
                    trials+=1
                    if not any(r-x in K for x in J):
                        raise RuntimeError(('possible jump',r,G,H,J,K))
                    return
                need=sum(i-x in H for x in G)-sum(i-x in K for x in J)
                if i not in free:
                    if need==0:complete(i+1,G,H,J,K)
                elif need==1:complete(i+1,G,H,J|{i},K)
                elif need==0:
                    complete(i+1,G,H,J,K|{i})
                    complete(i+1,G,H,J,K)
                    complete(i+1,G|{i},H,J,K)
                    complete(i+1,G,H|{i},J,K)
            complete(1,A,B,set(),{0})
    print('r',r,'k',k,'completed prefixes before last test',trials)
for r,k in [(13,4),(14,4),(17,5),(20,6)]:test(r,k)
# Derive the list tested above from (4) and (5).
possible=set()
for c in range(12,21):
    if c%3==0:continue  # c = 3n - p, p prime and p >= 5
    for k in range(1,7):
        if (-3*k)%c not in (1,2):continue
        for r in range(2*k,c+1):
            if (r-2*k)**2>=2*k*(k-1):possible.add((r,k))
if possible!={(13,4),(14,4),(17,5),(20,6)}:raise RuntimeError(possible)
