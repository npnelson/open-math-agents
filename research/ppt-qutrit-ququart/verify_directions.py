"""Exact sharpness check for the fixed two-row pencil in Directions.md."""

from flint import fmpz_mat


def multiply(x, y):
    a, b = x
    c, d = y
    return a * c - b * d, a * d + b * c


def projector(vector):
    products = [
        multiply(x, (y[0], -y[1]))
        for j, x in enumerate(vector)
        for y in vector[j + 1 :]
    ]
    return (
        [a * a + b * b for a, b in vector]
        + [a for a, _ in products]
        + [b for _, b in products]
    )


def check(n):
    rows, bottom = [], []
    for j in range(n + 1):
        for ell in range(2 * j + 1):
            # -t = numerator / den, clearing a common denominator.
            numerator = ((j + 1) * (ell * ell - 1), -2 * ell * (j + 1))
            den = 1 + ell * ell
            powers = [(1, 0)]
            for _ in range(n):
                powers.append(multiply(powers[-1], numerator))
            h = [
                (a * den**k, b * den**k)
                for k, (a, b) in enumerate(reversed(powers))
            ]
            for x, y in zip(h, h[1:]):
                assert (x[0] * den, x[1] * den) == multiply(numerator, y)
            bottom.append(projector(h))
            for first in [(0, 0), (1, 0), (0, 1), (-1, 0)]:
                rows.append(projector([first] + h))

    m = (n + 1) ** 2
    assert len(bottom) == m and fmpz_mat(bottom).det() != 0
    assert fmpz_mat(rows).rank() == (n + 2) ** 2
    assert fmpz_mat(rows[:-4]).rank() == (n + 2) ** 2 - 1
    print(n, "columns,", m, "slopes, full rank", (n + 2) ** 2)


if __name__ == "__main__":
    for n in range(2, 7):
        check(n)
