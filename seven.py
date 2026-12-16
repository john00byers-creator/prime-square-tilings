"""Check the one nonuniform reciprocal pair for board side 7, including reflections."""
from itertools import combinations, product

N = 7
X = [2, 1, 2, 0, 1, 1]
Y = [3, 2, 1, 1]


def candidate_tiles():
    for cols in product(*(combinations(range(len(Y)), c) for c in X)):
        if [sum(j in col for col in cols) for j in range(len(Y))] == Y:
            yield [(i, j) for i, col in enumerate(cols) for j in col]


def all_placements(tile):
    for swap, a, b in product((False, True), (-1, 1), (-1, 1)):
        oriented = [(a*y, b*x) if swap else (a*x, b*y) for x, y in tile]
        xs, ys = zip(*oriented)
        for dx in range(-min(xs), N - max(xs)):
            for dy in range(-min(ys), N - max(ys)):
                yield sum(1 << ((x+dx) + N*(y+dy)) for x, y in oriented)


def can_tile(tile):
    by_cell = [[] for _ in range(N*N)]
    for mask in set(all_placements(tile)):
        for j, row in enumerate(by_cell):
            if (mask >> j) & 1:
                row.append(mask)

    def cover(left):
        if not left:
            return True
        first = (left & -left).bit_length() - 1
        return any(cover(left ^ m) for m in by_cell[first] if m & left == m)

    return cover((1 << (N*N)) - 1)


if __name__ == '__main__':
    count = solved = 0
    for tile in candidate_tiles():
        count += 1
        solved += can_tile(tile)
    print(f"Candidates {count}, tiling candidates {solved}")
