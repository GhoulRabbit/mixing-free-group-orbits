"""Independent exact finite checks complementing the analytic arguments.

No random seed or external package is needed. The finite permutations below
are not free actions of an infinite group. They test identities of bounded
kernels, inverse labels, tree evaluations and the failure of unspaced blocks.
"""
from fractions import Fraction as Q
from itertools import permutations, product
from math import prod

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

X = tuple(range(4))
N = len(X)
ALL = frozenset(X)
P = [Q(0), Q(1, 5), Q(1, 2), Q(1)]


def avg(xs):
    xs = tuple(xs)
    return sum(xs, Q(0)) / len(xs)


def inv(t):
    return tuple(t.index(i) for i in X)


def mv(k, f):
    return tuple(sum(row[j] * f[j] for j in X) for row in k)


def kernel(t, B, p):
    """Refresh on target set B, using the original map elsewhere."""
    return tuple(tuple((1-p)*int(t[x] == y)+p*int(y in B)/len(B)
                       if t[x] in B else Q(int(t[x] == y)) for y in X)
                 for x in X)


def point_tests():
    n = 0
    gram = 0
    f = (Q(-1), Q(1, 2), Q(0), Q(1))
    u = (Q(1, 3), Q(-1), Q(-1, 2), Q(2, 3))
    for t in permutations(X):
        for mask in range(1, 2**N):
            B = frozenset(j for j in X if mask >> j & 1)
            A = frozenset(x for x in X if t[x] in B)
            c = avg(f[y] for y in B)
            loss = sum((f[y]-c)**2 for y in B) / N
            for p in P:
                k = kernel(t, B, p)
                back = kernel(inv(t), A, p)
                assert all(sum(row) == 1 and min(row) >= 0 for row in k)
                assert back == tuple(zip(*k))
                v = mv(k, f)
                assert avg(v) == avg(f)
                assert avg(z*z for z in f)-avg(z*z for z in v) == p*(2-p)*loss
                value = avg(u[x]*v[x] for x in X)
                fixed = sum((u[x]*f[t[x]] for x in X if x not in A), Q(0)) / N
                partial = sum(u[x]*f[t[x]] for x in A) / N
                split = Q(len(A), N)*avg(u[x] for x in A)*c
                assert value == fixed + (1-p)*partial + p*split
                if p == 1:
                    assert abs(value-avg(f)*avg(u)) <= 4*Q(N-len(B), N)
                n += 1
            # Four centered indicators at distinct cyclic positions,
            # with signs and labels varying with the position.
            rows = []
            for j in X:
                row = tuple(Q(int(t[(i+j) % N] in B))-Q(len(B), N) for i in X)
                rows.append(tuple((-1)**j*z for z in row))
            def inner(a, b):
                return avg(x*y for x,y in zip(a,b))
            obs = sum(abs(inner(u,r)) for r in rows)
            assert obs**2 <= sum(abs(inner(r,s)) for r in rows for s in rows)
            gram += 1
    print(f"Kernel, reversal, energy and cut identities: {n} cases.")
    print(f"Absolute Gram bound: {gram} families.")


maps = {1: (1, 3, 0, 2), 2: (2, 0, 3, 1), 3: (0, 3, 1, 2)}
target = {1: frozenset([1,2,3]), 2: frozenset([0,2]), 3: ALL}
for s in [1,2,3]:
    maps[-s] = inv(maps[s])
    target[-s] = frozenset(x for x in X if maps[s][x] in target[s])


def evaluate(edges, obs, p, root):
    """Root and prune a tree, using independent finite Markov transitions."""
    g = [[] for _ in obs]
    for a,b,s in edges:
        g[a].append((b,s))
        g[b].append((a,-s))
    def conditional(i, parent):
        z = list(obs[i])
        for j,s in g[i]:
            if j != parent:
                ys = mv(kernel(maps[s], target[s], p), conditional(j, i))
                z = [x*y for x,y in zip(z,ys)]
        return z
    return avg(conditional(root, -1))


def independent_cut_expansion(edges, obs, p):
    """After cutting, evaluate each component from one uniform root.
    Uncut trials multiply a source indicator and follow the fixed map.
    This method never forms, or multiplies by, any transition matrix.
    """
    n = len(obs)
    total = Q(0)
    count = 0
    for pattern in product('UPC', repeat=len(edges)):
        marks = [list(v) for v in obs]
        g = [[] for _ in range(n)]
        weight = Q(1)
        for (a,b,s),mode in zip(edges, pattern):
            T,B,A = maps[s],target[s],target[-s]
            if mode == 'C':
                weight *= p*Q(N,len(B))
                for x in X:
                    marks[a][x] *= int(x in A)
                    marks[b][x] *= int(x in B)
            else:
                g[a].append((b,T))
                g[b].append((a,maps[-s]))
                if mode == 'P':
                    weight *= p
                    for x in X:
                        marks[a][x] *= int(x not in A)
                else:
                    weight *= 1-p
        seen = set()
        def walk(i, parent, x):
            seen.add(i)
            return marks[i][x]*prod(walk(j,i,t[x]) for j,t in g[i] if j != parent)
        for i in reversed(range(n)):
            if i not in seen:
                weight *= avg(walk(i,-1,x) for x in X)
        total += weight
        count += 1
    return total, count


def tree_tests():
    cases = [
        [(0,1,1),(1,2,2),(2,3,-1),(3,4,-2)],
        [(0,1,1),(2,0,1),(0,3,2),(4,0,2)],
        [(1,0,-1),(2,1,-2),(1,3,1),(3,4,2),(5,3,-1)],
        [(0,1,-2),(1,2,3),(1,3,-2),(3,4,-1),(5,4,2)],
        [(0,1,1),(2,1,2),(1,3,3),(0,4,-2),(5,4,2),(6,4,1)]
    ]
    trials = checks = 0
    for edges in cases:
        labels = [set() for _ in range(len(edges)+1)]
        for a,b,s in edges:
            assert s not in labels[a] and -s not in labels[b]
            labels[a].add(s)
            labels[b].add(-s)
        for j in range(3):
            obs = [tuple(Q(((i+1)*(x+2)+2*i+j) % 9 - 4,4) for x in X)
                   for i in range(len(labels))]
            for p in P[1:]:
                exact, count = independent_cut_expansion(edges,obs,p)
                trials += count
                for root in range(len(labels)):
                    assert evaluate(edges,obs,p,root) == exact
                    checks += 1
    print(f"Trials on paths and branching trees: {trials} terms, {checks} rooted comparisons.")

def obstructions():
    # If the two positive maps carry the same first color class to the
    # same arrival color class, the alternating word preserves it.
    points = tuple(range(6))
    A = {0,2,4}
    B = {1,2,3}
    choices = [t for t in permutations(points) if {t[x] for x in A} == B]
    for a,b in product(choices,repeat=2):
        assert {b.index(a[x]) for x in A} == A
    print(f"Two-color obstruction: {len(choices)**2} ordered pairs of maps.")

    # Two points in a common target block with a pinned b-edge 0 -> 1.
    # Test the fixed reduced word a, b, inverse a. Condition on seeing
    # target 0 after the first letter. This avoids choosing the second
    # direction as a function of the revealed permutation.
    group = list(permutations((0,1)))
    old = [int(t.index(1) == 0) for t in group if t[0] == 0]
    fresh = [int(u.index(1) == 0) for t,u in product(group,repeat=2) if t[0] == 0]
    assert avg(old) == 0 and avg(fresh) == Q(1,2)
    assert avg(int(t[0] == 0 and u.index(1) == 0)
               for t,u in product(group,repeat=2)) == Q(1,4)
    # With two disjoint blocks at the two queried positions, the
    # permutation tables are independent even with a common label.
    joint = [(t[0],u.index(t[0])) for t,u in product(group,repeat=2)]
    assert sorted(joint) == list(product(range(2),repeat=2))
    print("Unspaced two-point block: conditional return 0 with one table, 1/2 with fresh choices.")
    print("Separated blocks: all four ordered answers occur exactly once.")


if __name__ == '__main__':
    point_tests()
    tree_tests()
    obstructions()
