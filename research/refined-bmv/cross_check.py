"""Compare the sparse numerators to direct expansions, without the divided differences."""
from uniform_three import numerators


def compare(polys, n, a, b):
    x, y = a**3, b**3
    p, q, r = x-y, x-1, y-1
    d = n*3
    c = (n+1)*(n+2)

    def repeated(v, j):
        return 2 * sum((n+1-i)*(3*i)**j * a**(3*i) * v**(3*(n-i))
                       for i in range(n+1)) - c*n**j*(a*v*v)**n

    U, L, LL = (repeated(b, j) for j in range(3))
    V, T = (repeated(1, j) for j in range(2))
    A = 2 * sum((6*i-d)*(6*j-d)*x**i*y**j for i in range(n+1)
                for j in range(n+1-i)) - n*n*c*(a*b)**n
    S = -2*LL*U*V - L*(U*T-L*V-d*U*V)
    D = A*A*U**3*V-S*S
    args = (x, y, a**n, b**n, n)
    if polys[0](*args) != -A*p**3*q**2*r**2:
        raise ValueError(("A", n, a, b))
    if polys[1](*args) != D*p**12*q**6*r**4:
        raise ValueError(("D", n, a, b))


if __name__ == "__main__":
    polys = numerators()
    for degree in (1, 2, 3, 7, 10, 11, 24, 31, 57):
        for a, b in ((3, 2), (9, 4), (10, 9)):
            compare(polys, degree, a, b)
    print("27 direct exact cross-checks passed")
