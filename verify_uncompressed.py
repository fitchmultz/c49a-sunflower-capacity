"""Standalone exact check; Python 3.10+, standard library only.

The four lists below are the input masks, not finite certificates. The search
uses only the actual 26-bit integers after expansion, never host/pendant types.
"""
from collections import Counter
from itertools import permutations, product

X = [3, 30, 46, 53, 57, 77, 85, 90, 102, 105, 114, 124, 141, 150, 153,
     165, 170, 178, 188, 198, 202, 209, 220, 225, 236, 244, 248]
E1 = [94, 110, 214, 234, 242, 252]
E2 = [109, 117, 173, 185, 241, 252]
H = [127, 223, 233, 254, 285, 375, 379, 431, 443, 446, 463, 466, 487, 501,
     508, 570, 583, 637, 671, 687, 701, 731, 750, 755, 757, 758, 815, 823,
     859, 862, 875, 877, 886, 892, 919, 926, 932, 947, 953, 973, 974, 981,
     985, 995, 1002, 1016, 1087, 1135, 1140, 1166, 1211, 1213, 1239, 1245, 1255, 1267,
     1274, 1315, 1342, 1359, 1367, 1374, 1389, 1401, 1402, 1431, 1435, 1453, 1461, 1462,
     1483, 1497, 1500, 1510, 1514, 1516, 1521, 1567, 1591, 1629, 1630, 1643, 1646, 1651,
     1657, 1681, 1703, 1707, 1718, 1724, 1739, 1741, 1750, 1754, 1765, 1772, 1784, 1807,
     1819, 1838, 1845, 1849, 1852, 1864, 1875, 1877, 1893, 1894, 1906, 1927, 1933, 1946,
     1948, 1961, 1962, 1970, 1987, 1990, 2004, 2017, 2032]


def expand():
    def pack(c, h1, h2):
        return c | (h1 << 6) | (h2 << 16)

    # The root on H must be opposite to the pendant port on the host.
    slots = [[m >> 1 for m in H if (m & 1) != b] for b in (0, 1)]
    for x in X:
        for a, b in product(slots[x & 1], slots[(x >> 1) & 1]):
            yield pack(x >> 2, a, b)
    for x in E1:
        for b in slots[(x >> 1) & 1]:
            yield pack(x >> 2, 0, b)
    for x in E2:
        for a in slots[x & 1]:
            yield pack(x >> 2, a, 0)
    for c in (5, 6, 18, 33, 48):
        yield pack(c, 1023, 0)
    for c in (6, 9, 12, 33, 34):
        yield pack(c, 0, 1023)


def triple_counts(masks):
    """Enumerate ordered triples with equal intersections off the two ports.

    Each leaf stores original integers, including their ports. A bit has
    equal pairwise intersections exactly for 000, 001, 010, 100, 111.
    Visit precisely those five branches, including repeated sets.
    """
    root = {}
    for m in masks:
        node = root
        for i in range(25, 1, -1):
            node = node.setdefault((m >> i) & 1, {})
        node[m] = None

    counts = Counter()

    def visit(a, b, c, i):
        if i == 1:
            for x, y, z in product(a, b, c):
                left = ((x & 1) << 2) | ((y & 1) << 1) | (z & 1)
                right = (x & 2) << 1 | (y & 2) | ((z & 2) >> 1)
                counts[left, right] += 1
            return
        a0, a1 = a.get(0), a.get(1)
        b0, b1 = b.get(0), b.get(1)
        c0, c1 = c.get(0), c.get(1)
        if a0 and b0 and c0:
            visit(a0, b0, c0, i - 1)
        if a1 and b0 and c0:
            visit(a1, b0, c0, i - 1)
        if a0 and b1 and c0:
            visit(a0, b1, c0, i - 1)
        if a0 and b0 and c1:
            visit(a0, b0, c1, i - 1)
        if a1 and b1 and c1:
            visit(a1, b1, c1, i - 1)

    visit(root, root, root, 25)
    return counts


def check(label, value, expected):
    if value != expected:
        raise ValueError(f"{label}: {value} != {expected}")
    print(f"{label}: {value}")


def check_ports(masks, matrix):
    """Check the two generators (1,0) and (1,1) of the decreasing cone."""
    size = len(masks)
    missing = [sum(not (m & (1 << i)) for m in masks) for i in range(26)]
    checked = 0
    for i, j in permutations(range(26), 2):
        bits = (1 << i) | (1 << j)
        a = sum(not (m & bits) for m in masks)
        # For N = [[a,b],[c,d]], N(1,0) and N(1,1) must be increasing.
        if a > missing[j] - a or missing[i] > size - missing[i]:
            raise ValueError(f"Monotonicity fails at {(i, j)}")
        # The four bilinear tests compare a, the two margins and the total.
        # The total is always the size of the family.
        if (a > matrix[0][0] or missing[i] > sum(matrix[0])
                or missing[j] > sum(row[0] for row in matrix)):
            raise ValueError(f"Port comparison fails at {(i, j)}")
        checked += 1
    check("Ordered port pairs", checked, 650)


def check_chain(matrix, p, d):
    """Bound the sum of the entries of (M/q^24)^(2^45) from below, q=p/d."""
    scale = 10**80
    # Reversing each row of the port matrix gives M.
    a, b, c, e = (x * scale * d**24 // p**24
                  for row in matrix for x in reversed(row))
    squarings = 45
    for _ in range(squarings):
        a, b, c, e = (x // scale for x in
                      (a*a + b*c, b*(a+e), c*(a+e), b*c + e*e))
    check("Chain dimension", 24 * 2**squarings + 2, 844424930131970)
    check("Chain size > (109/100) q^n",
          100 * (a + b + c + e) * d**2 > 109 * scale * p**2, True)


def main():
    masks = list(expand())
    check("Generated masks", len(masks), 105486)
    check("Distinct 26-bit masks", len({m for m in masks if 0 <= m < 2**26}), 105486)
    ports = Counter(m & 3 for m in masks)
    matrix = [[ports[l | (r << 1)] for r in (0, 1)] for l in (0, 1)]
    check("Port matrix (left, right)", matrix, [[16010, 26421], [26421, 36634]])

    counts = triple_counts(masks)
    valid = {0, 1, 2, 4, 7}
    strong = sum(n for (l, r), n in counts.items() if l in valid and r in valid)
    # Every mask contributes one constant triple. A strict inclusion
    # A ⊂ B would give the nonconstant triple (A,A,B), so this checks Sperner too.
    check("Nonconstant equal-intersection triples", strong - len(masks), 0)

    # For two blocks, join triples on complementary inner port patterns.
    # This counts ordered triples of actual compatible pairs, including
    # repetitions, without materializing all ~5 billion glued sets.
    ends, starts = Counter(), Counter()
    for (l, r), n in counts.items():
        if l in valid:
            ends[r] += n
        if r in valid:
            starts[l] += n
    joined = sum(ends[t] * starts[7 ^ t] for t in range(8))
    pairs = sum(sum(row[r] for row in matrix) * sum(matrix[1-r]) for r in (0, 1))
    check("Compatible pairs", pairs, 5350973410)
    check("Nonconstant glued equal-intersection triples", joined - pairs, 0)

    p, d = 1570435863839853, 10**15
    a, b = matrix[0]
    c, e = matrix[1]
    check("Radicand", a * e, 586510340)
    check("Du's decimal < q < radical rate",
          1570428740017865 < p and b == c and
          (p**24 - b * d**24)**2 < a * e * d**48, True)
    check_chain(matrix, p, d)
    check_ports(masks, matrix)


if __name__ == "__main__":
    main()
