"""Diagnostics for (3) and (4) of LogProjection.md. Requires NumPy."""
import numpy as np


def mass(eigenvalues):
    return np.sum(np.abs(eigenvalues.imag), axis=-1)


def compare(a, s):
    # A is diagonal. Keep entire blocks, including their off-diagonals.
    d = s * (a[:, None] == a[None, :])
    # Integrate only over the spectral intervals. The cosine substitution
    # makes the quadrature insensitive to inverse square root endpoints.
    x, w = np.polynomial.legendre.leggauss(12)
    panels = 768
    theta = (np.arange(panels)[:, None]+(1+x)/2).ravel() * np.pi/panels
    weights = np.tile(w, panels)*np.pi/(2*panels)
    radii = np.array([0.25, 1., 4., 16.])
    sums = np.zeros(len(radii)+1)
    distinct = np.unique(a)
    for lo, hi in zip(distinct, distinct[1:]):
        z = lo+(hi-lo)*(1-np.cos(theta))/2
        f = mass(np.linalg.eigvals(s/(a-z[:, None])[:, None, :]))
        scaled = weights*f*np.sin(theta)*(hi-lo)/2/np.pi
        sums[:-1] += (scaled[:, None]/(1+(z[:, None]/radii)**2)).sum(axis=0)
        sums[-1] += scaled.sum()
    # Compare the direct real-axis integral to complex evaluation at iR.
    def value(matrix):
        return mass(np.linalg.eigvals(matrix/(a-1j*radii[:, None])[:, None, :]))
    exact = np.empty_like(sums)
    exact[:-1] = radii*(value(s)-value(d))
    exact[-1] = abs(np.linalg.eigvalsh(s)).sum()-abs(np.linalg.eigvalsh(d)).sum()
    return np.max(abs(sums-exact)/(1+abs(exact)))


def main():
    rng = np.random.default_rng(1212)
    worst, count = 0., 0
    for spectrum in ([1, 2], [1, 1, 3, 4], [1, 2, 2, 4, 4], [2, 2, 2]):
        a = np.asarray(spectrum, dtype=float)
        z = rng.normal(size=(len(a), len(a)))+1j*rng.normal(size=(len(a), len(a)))
        s = (z+z.conj().T)/2
        for shift in (-5., -0.5, 0., 0.5, 5.):
            worst = max(worst, compare(a, s-shift*np.eye(len(a))))
            count += 5
    print(count, "weighted and limiting comparisons, max scaled error", worst)
    if not np.isfinite(worst) or worst >= 5.e-5:
        raise ArithmeticError("Inspect quadrature and identity")


if __name__ == "__main__":
    main()
