"""Test signatures retained by audit.cpp using exact integer arithmetic."""
import re
from functools import lru_cache
import sys

def compatible(x, y, t, p):
    # Fill the leftmost uncovered position. New summands must start there
    # because profiles have strictly positive endpoints.
    @lru_cache(None)
    def fill(left, i, j):
        if min(i, j) < 0:
            return False
        if not left:
            return i == j == 0
        if left[0] == 0:
            return fill(left[1:], i, j)
        for a, m, n in [(x, i-1, j), (y, i, j-1)]:
            if min(m,n)<0 or len(a)>len(left):
                continue
            for u in (a, a[::-1]):
                if all(b>=d for b,d in zip(left,u)):
                    rest=tuple(b-d for b,d in zip(left,u))+left[len(u):]
                    if fill(rest, m, n):
                        return True
        return False
    return fill((p,)*p, t, p-t)

for file in sys.argv[1:]:
    with open(file) as stream:
        for line in stream:
            if line.startswith('side'):
                p=int(line.split()[1])
            elif 'records' in line:
                t=int(line.split()[0])
            elif line.startswith('reciprocal'):
                x,y=(tuple(map(int,s.split())) for s in re.findall(r'\[([^\]]+)\]',line))
                assert sum(x)==sum(y)==p
                ok=compatible(x,y,t,p) and compatible(y,x,t,p)
                print(p,t,'confirmed' if ok else 'collision',x,y)
