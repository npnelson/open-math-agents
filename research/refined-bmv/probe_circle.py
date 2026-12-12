"""Compare the line and moment formulas in CircleProof.md using NumPy only."""
import numpy as np


def line_integral(z, v, nodes, weights):
    # Integrate in y. Split at the imaginary parts of the eigenvalues,
    # where the restricted logarithm can have narrow peaks.
    y = (z - z.conj().T) / (2j)
    edges = np.linalg.eigvalsh(y)
    points = np.sort(np.r_[edges[[0, -1]], np.linalg.eigvals(z).imag])
    points = np.clip(points, edges[0], edges[-1])
    eye = np.eye(z.shape[0])
    value = 0.0
    for a, b in zip(points, points[1:]):
        if b - a < 1e-12:
            continue
        # Endpoint clustering reduces the error at logarithmic singularities.
        t = (a + b + (b - a) * np.sin(nodes * np.pi / 2)) / 2
        w = weights * (b - a) * np.cos(nodes * np.pi / 2) * np.pi / 4
        m = z - (v + 1j * t[:, None, None]) * eye
        vals = np.linalg.eigvals(np.linalg.solve(m, m.conj().transpose(0, 2, 1)))
        value += w @ np.log(np.maximum(1, np.abs(vals))).sum(axis=1)
    return value / np.pi


def projected_moment(h, p, length, k):
    # Integrate the projected density by Gauss quadrature on every
    # interval of linearity. This checks orientation and the u factors.
    a = np.sort(np.r_[h, p])
    q, w = np.polynomial.legendre.leggauss(5)
    dx = np.diff(a)[:, None] / 2
    v = (a[:-1, None] + a[1:, None]) / 2 + dx * q
    loss = (np.abs(h - v[..., None]) - np.abs(p - v[..., None])).sum(axis=2) / 2
    return (w * dx * loss * (length * v) ** (k - 2)).sum()


def run():
    rng = np.random.default_rng(401)
    nodes, weights = np.polynomial.legendre.leggauss(320)
    lines, moments = [], []
    for diag in ([1., 1.], [1., 2.], [1., 1., 3.], [1., 1., 2., 2.]):
        d = len(diag)
        a = np.diag(diag)
        r = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
        b = np.eye(d) + r @ r.conj().T / d
        for u in (0.25, 1., 2.):
            z = a + 1j * u * b
            eig = np.linalg.eigvals(z)
            for s, t in ((1., 0.), (0., 1.), (0.6, -0.8), (-1., 0.4)):
                length = np.hypot(s, t / u)
                rotated = (s - 1j * t / u) * z / length
                h = np.linalg.eigvalsh(s * a + t * b) / length
                p = (s * eig.real + t * eig.imag / u) / length
                for frac in (0.23, 0.51, 0.76):
                    v = (1 - frac) * h[0] + frac * h[-1]
                    direct = line_integral(rotated, v, nodes, weights)
                    rhs = np.abs(h - v).sum() - np.abs(p - v).sum()
                    lines.append(abs(direct - rhs))
                for k in range(2, 10):
                    moment = projected_moment(h, p, length, k) / u**2
                    defect = (s*s*u*u + t*t) * k * (k-1) * moment
                    atoms = np.sum((length * p) ** k)
                    trace = np.trace(np.linalg.matrix_power(s * a + t * b, k)).real
                    moments.append(abs(trace - atoms - defect) / max(1., abs(trace), abs(atoms)))
    print(f"{len(lines)} line checks, largest absolute error {max(lines):.3g}")
    print(f"{len(moments)} moment checks, largest scaled error {max(moments):.3g}")
    assert max(lines) < 0.005 and max(moments) < 1e-9


if __name__ == "__main__":
    run()
