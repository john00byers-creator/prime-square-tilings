"""Verify Section 6 by counting moments, with no two-dimensional tiling search."""
from seven import N, X, Y, candidate_tiles

def shift(v, offset):
    return [0]*offset + v + [0]*(N-len(v)-offset)

# Exhibit a single relation with signed count (3, -2).
terms = [shift(X,0), shift(X,0), shift(X,1), shift(Y,0),
         shift(Y[::-1],1), shift(Y[::-1],3), shift(Y[::-1],3)]
assert list(map(sum, zip(*terms))) == [N]*N
tiles = list(candidate_tiles())
print("initial", len(tiles))
for tile in tiles:
    assert sum(x for x,y in tile) % N == sum(y for x,y in tile) % N == 0
    assert sum(x*x for x,y in tile) % N == sum(y*y for x,y in tile) % N == 1

def cubic(tile):
    a = sum(x**3 - 3*x*y**2 for x,y in tile) % N
    b = sum(y**3 - 3*y*x**2 for x,y in tile) % N
    return a,b

def imbalance(tile):
    return sum((-1)**(x+y) for x,y in tile)

tiles = [t for t in tiles if sum(x*y for x,y in t) % N == 0]
print("after second moments", len(tiles))
for tile in tiles:
    a,b = cubic(tile)
    print("cubic", a,b, "residual", (3*a-2*b)%N, "imbalance", imbalance(tile))
tiles = [t for t in tiles for a,b in [cubic(t)] if (3*a - 2*b)%N == 0]
print("after cubic test", len(tiles), tiles)
tiles = [t for t in tiles if abs(imbalance(t)) == 1]
print("after checkerboard", len(tiles))
assert not tiles
