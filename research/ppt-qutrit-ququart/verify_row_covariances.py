"""Exact two-row covariance obstruction and positive certificate. Run with Python and SymPy."""

from math import comb, lcm

from sympy import I, Matrix, Poly, eye, expand, symbols, zeros
from sympy.polys.matrices import DomainMatrix

T = 54599446926
DEN = 10000
KR = [[53627638, 6432033, 20025374, 5104512, 1793754, 1436581],
      [6432033, 17314807, -198902, 6103445, -1568782, 2186410],
      [20025374, -198902, 14106428, 2005628, 5125749, 2636931],
      [5104512, 6103445, 2005628, 5037744, -55822, 1597023],
      [1793754, -1568782, 5125749, -55822, 6471597, 92342],
      [1436581, 2186410, 2636931, 1597023, 92342, 3441785]]
KI = [[0, -24815810, 9376295, -7108751, 5426245, -96904],
      [24815810, 0, 13681791, 897624, 4546559, 569554],
      [-9376295, -13681791, 0, -5957409, 2088403, -2954858],
      [7108751, -897624, 5957409, 0, 2737742, 811730],
      [-5426245, -4546559, -2088403, -2737742, 0, -2026885],
      [96904, -569554, 2954858, -811730, 2026885, 0]]
ER = [[-7425, -1598, 123098, -35595, -775, -13299],
      [10022, -28003, -178710, 52488, 14602, 26380],
      [-39747, -19027, 235312, -90869, -47158, -97174],
      [15737, 3370, -82736, 38838, 26867, 64647]]
EI = [[40950, 51010, -72090, 23932, 44059, 106177],
      [-54541, -64303, 130455, -52723, -57169, -159932],
      [49832, 74228, -22113, 12156, 59724, 138268],
      [-4632, -36218, -27649, 17412, -11570, -22375]]
HR = [[4027, 430, -1648, 3083, 0, 0],
      [430, 7298, -995, 3814, 0, 0],
      [-1648, -995, -960, -4148, 1066, -4261],
      [3083, 3814, -4148, -13913, -262, -4433],
      [0, 0, 1066, -262, 3659, 3767],
      [0, 0, -4261, -4433, 3767, 9920]]
HI = [[0, 4182, -3449, -843, 0, 0],
      [-4182, 0, -5431, 1503, 0, 0],
      [3449, 5431, 0, -8376, 4363, 2341],
      [843, -1503, 8376, 0, 4657, -1543],
      [0, 0, -4363, -4657, 0, 3491],
      [0, 0, -2341, 1543, -3491, 0]]

RAYS = [
    [-1, -4, -1, -4, 5, -1, 4, 0, 32887, 48278],
    [-1, 5, -1, 5, 2, -1, 2, 1, -43422, -66183],
    [4, -3, 4, -3, 5, -1, 1, 0, 17914, 97758],
    [0, 0, 0, 0, 1, 2, 1, 0, -511, 39763],
    [-2, 1, -2, 1, 1, 4, 1, 3, 93436, -20353],
    [-3, 4, -3, 4, 1, 1, 3, 4, -40364, 56994],
    [-3, -4, -3, -4, 1, -2, 4, 5, -87434, -25800],
    [1, -5, 1, -5, 3, -2, 2, 4, 34832, -55874],
    [4, 4, 4, 4, 1, 3, 5, 3, -91832, -12953],
    [-2, -4, -2, -4, 1, 0, 0, 1, -36144, 64107],
    [-5, -1, -5, -1, 1, 0, 2, 1, -38118, -49895],
    [-5, -2, -5, -2, 1, 2, 1, 4, -56253, 68319],
    [4, -3, 4, -3, 1, 0, 1, 5, 80706, -36840],
    [3, -5, 3, -5, 1, 3, 0, 5, -22130, -91850],
    [1, -5, 1, -5, 1, -1, 3, 4, -14648, -77219],
    [2, 3, -2, -3, 1, -4, 1, 0, -4156, 96381],
    [-2, -1, 2, 1, 1, -5, 2, 0, 18798, -31609],
    [1, -5, -1, 5, 1, 0, 2, 0, 71672, 13313],
    [-5, -5, 5, 5, 2, 3, 1, 0, -3086, 87431],
    [2, -5, -2, 5, 1, -5, 1, 0, -10535, 64501],
    [0, -5, 0, 5, 4, -2, 1, 0, 2807, 71303],
    [0, 2, 0, -2, 3, 5, 1, 0, 9210, 40409],
    [-2, 5, 2, -5, 1, -4, 2, 0, 45762, -31608],
    [1, -4, -1, 4, 1, 1, 1, 4, 45895, 46872],
    [3, -4, -3, 4, 1, 3, 3, 0, 48567, 60543],
    [-3, -3, 3, 3, 1, 0, 1, 0, -49943, 22518],
    [1, 5, -1, -5, 1, 0, 2, 1, -5216, -95416],
    [-1, -3, 1, 3, 1, 2, 1, 4, 11520, 95156],
    [2, -2, -2, 2, 1, 1, 2, 0, 64131, 19798],
    [3, 4, -3, -4, 5, 0, 1, 0, 21456, 56636],
    [1, -1, -1, 1, 1, -1, 1, 0, 26062, 62990],
    [1, 0, -1, 0, 1, -5, 2, 0, 38008, -39777],
    [-3, 1, 3, -1, 5, -4, 2, 0, 6164, -89979],
    [-3, 5, 3, -5, 5, 2, 4, 2, 61582, 58075],
    [4, 5, -4, -5, 4, -4, 1, 0, 26315, 93928],
    [1, 3, -1, -3, 4, 3, 2, 1, 30711, -69171],
]

H = Matrix(HR) + I * Matrix(HI)
K = Matrix(KR) + I * Matrix(KI)
E = Matrix(ER) + I * Matrix(EI)
N = (DEN * eye(6)[[0, 1, 2, 3, 2, 3, 4, 5], :]).col_join(E)


def positive(A):
    assert A == A.H
    for j in range(1, A.rows + 1):
        assert A[:j, :j].det(method="domain-ge") > 0


def check_state():
    # A correction to the first covariance block enforces exact normalization.
    A, S = H[:2, :2], H[:2, :]
    positive(A)
    assert H == H.H and H[:2, 4:] == zeros(2)
    inverse = A.inv()
    K[:2, :2] += (inverse * (T * A - S * K * S.H) * inverse).expand()
    assert (S * K * S.H).expand() == T * A
    positive(K)
    assert N.rank() == 6
    R = (N * K * N.H).expand()
    Y = Matrix(12, 12, lambda i, j: R[4 * (j // 4) + i % 4,
                                       4 * (i // 4) + j % 4])
    positive(Y)
    penalty = (S.H * inverse * S).expand()
    assert (penalty * K * penalty - T * penalty).expand().is_zero_matrix
    assert (penalty * K).trace().expand() == 2 * T
    assert (penalty - H)[:2, :].is_zero_matrix
    value = (H * K).trace().expand()
    assert 200 * value < -T
    print("ranks (6,12), tr(H K) =", value, "restricted cost > 2 + 1/200")


def halve(row):
    # Both halves of a Bernstein coefficient vector, times 2**degree.
    left, right = [], []
    for shift in range(len(row) - 1, -1, -1):
        left.append(row[0] << shift)
        right.append(row[-1] << shift)
        row = [a + b for a, b in zip(row, row[1:])]
    return left, right[::-1]


def split_transpose(grid):
    pairs = [halve(row) for row in grid]
    return [list(zip(*(pair[i] for pair in pairs))) for i in (0, 1)]


def certify(grid, depth=0):
    if min(map(min, grid)) > 0:
        return 1, depth
    assert depth < 20
    children = [certify(box, depth + 1) for half in split_transpose(grid)
                for box in split_transpose(half)]
    return sum(n for n, _ in children), max(d for _, d in children)


def bernstein(f, x, y):
    poly = Poly(expand(f.subs({x: 2*x - 1, y: 2*y - 1})), x, y, domain="ZZ")
    n = max(poly.degree(x), poly.degree(y))
    scale = lcm(*(comb(n, i) for i in range(n + 1)))
    weights = [[comb(i, j) * (scale // comb(n, j)) for j in range(n + 1)]
               for i in range(n + 1)]
    terms = [(a, b, int(c)) for (a, b), c in poly.terms()]
    return [[sum(c * u[a] * v[b] for a, b, c in terms) for v in weights]
            for u in weights]


def check_line():
    x, y = symbols("x y", real=True)
    z = x + I*y
    for a, b in [(1, z), (z, 1)]:
        D = Matrix.vstack(a*a*eye(2), a*b*eye(2), b*b*eye(2))
        P = (D.H * H * D).expand()
        print("positive Bernstein boxes and depth",
              [certify(bernstein(f, x, y)) for f in (P[0, 0], P.det())])


def hermitian_coordinates(A):
    pairs = [expand(A[i, j]).as_real_imag() for i in range(6) for j in range(i)]
    return Matrix([expand(A[i, i]) for i in range(6)]
                  + [x for pair in pairs for x in pair])


def generator(data):
    x, y, z = (data[i] + I*data[i+1] for i in (0, 2, 4))
    assert z and x in (y, -y)
    a, b, re, im = data[6:]
    M = x*N[:4, :] + y*N[4:8, :] + z*N[8:, :]
    J = [j for j in range(6) if j not in (a, b)]
    A = M[:, J]
    det = A.det(method="domain-ge")
    assert det
    h = zeros(6, 1)
    h[a], h[b] = re + I*im, 100000
    rhs = -M*h
    h = det*h
    for j in J:
        B = A.copy()
        B[:, J.index(j)] = rhs
        h[j] = B.det(method="domain-ge")
    assert (M*h).expand().is_zero_matrix
    assert (N*h).reshape(3, 4).rank() == 2
    return hermitian_coordinates(h*h.H)


def check_ensemble():
    M = Matrix.hstack(*(generator(data) for data in RAYS))
    target = hermitian_coordinates(K)
    assert M.shape == (36, 36)
    d = lcm(*(int(c.q) for c in target))
    A = DomainMatrix.from_Matrix(M)
    b = DomainMatrix.from_Matrix(d*target)
    numer, denom = A.solve_den(b)
    assert denom and all(x*int(denom) > 0 for x in numer.to_Matrix())
    assert M*numer.to_Matrix() == int(denom)*d*target
    print("36 independent rank-two generators with strictly positive weights")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_state()
    check_line()
    check_ensemble()
