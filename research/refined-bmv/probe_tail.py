"""Exploratory real-symmetric r=1 quadrature for RealPencil.md, not a sign proof.

Requires NumPy. A missed root, cancellation or quadrature error can change
the sign. The seed and refinement rules below are part of the experiment.
"""

from functools import lru_cache

import numpy as np

nodes = lru_cache(None)(np.polynomial.legendre.leggauss)


def gap(a, b, u, order):
    """Return the computed gap, commutator term, lower tail and integral."""
    d = len(a)
    eig, q = np.linalg.eigh(a)
    root_a = (q * np.sqrt(eig)) @ q.T
    products = np.linalg.eigvalsh(root_a @ b @ root_a)
    comm = np.sum((a @ b - b @ a)**2) / 3
    # Solve det(y^2 A - 2 sqrt(u) y I + B) = 0 for positive y = exp(v).
    companion = np.block([[2*np.sqrt(u)*np.linalg.inv(a), -np.linalg.solve(a, b)],
                          [np.eye(d), np.zeros((d, d))]])
    roots = np.linalg.eigvals(companion)
    cuts = np.log(np.sort(roots[(np.abs(roots.imag) < 1e-9) & (roots.real > 0)].real))
    integral = 0.0
    if len(cuts) > 1:
        t, weights = nodes(order)
        angle = (t + 1) * (np.pi / 2)
        half = np.diff(cuts)[:, None] / 2
        y = np.exp(cuts[:-1, None] + half * (1 - np.cos(angle)))[:, :, None, None]
        lam = np.linalg.eigvalsh(y*a + b/y)
        values = (lam * np.maximum(4*u - lam*lam, 0)**1.5).sum(axis=2)
        # dv = half * sin(angle) * pi/2 dt, with prefactor 1/(6 pi).
        integral = np.sum(values * half * np.sin(angle) * weights) / 12
    lower = np.sum(np.maximum(u - products, 0)**2)
    return comm + lower - integral, comm, lower, integral


def sanity_checks():
    a = np.diag([1., 3., 5.])
    b = np.diag([4., 1., 2.])
    for u in (1., 3.5, 6., 15.):
        assert abs(gap(a, b, u, 80)[0]) < 1e-10
    b[0, 2] = b[2, 0] = 0.5
    # Below the entire rectangle only the commutator term remains.
    assert abs(gap(a, b, 0.5, 80)[0] - 8/3) < 1e-12
    # Above the entire rectangle the planar tail and trace both vanish.
    assert abs(gap(a, b, 25., 80)[0]) < 1e-9


def planar_pair(a, b, r, u, t, weights):
    """Direct 2 by 2 density via the area of a circular segment."""
    x = a[0, 0]*(1-t) + a[1, 1]*t
    y = b[0, 0].real*(1-t) + b[1, 1].real*t
    width = 2*abs(b[0, 1])*np.sqrt(t*(1-t))
    z = np.clip((u/x**r - y)/width, -1, 1)
    area = (np.arccos(z) - z*np.sqrt(1-z*z))/np.pi
    atom = np.maximum(a.diagonal()**r * b.diagonal().real - u, 0)
    return atom @ atom + 2*abs(b[0, 1])**2 * np.sum(weights*x**(2*r)*area)


def pencil_lower(a, b, r, u, t, weights):
    """RealPencil.md sections 1-2, including general fractional powers."""
    k = (1+r) * (u/r**r)**(1/(1+r))
    lo = (1+r)/r * np.log(np.linalg.eigvalsh(b)[0]/k)
    hi = (1+r) * np.log(k / np.linalg.eigvalsh(a)[0])
    if hi <= lo:
        return 0.
    s = np.exp(lo + (hi-lo)*t)
    w = np.linalg.eigvalsh(s[:, None, None]*a + b)
    row, col = np.where(w < k*s[:, None]**(r/(1+r)))
    w = w[row, col]
    s = s[row]
    left = np.zeros_like(w)
    right = np.full_like(w, np.pi/(1+r))
    for _ in range(48):
        theta = (left + right)/2
        rho = (u*np.sin(r*theta)/(s*np.sin(theta)))**(1/(1+r))
        above = s*rho*np.sin((1+r)*theta)/np.sin(r*theta) > w
        left = np.where(above, theta, left)
        right = np.where(above, right, theta)
    root = rho * np.exp(1j*theta)
    val = (r*w*root**(2*r+1)/(2*r+1) - s*root**(2*r+2)/2).imag
    return 2*(hi-lo)*np.sum(weights[row]*s*val)/(np.pi*(1+r))


def cross_check():
    # Compare W of the upper tail in two ways, before subtracting the trace.
    a = np.diag([.7, 2.3])
    b = np.array([[2.1, .3+.4j], [.3-.4j, 1.2]])
    panels = 512
    grid, quadrature = nodes(24)
    t = ((np.arange(panels)[:, None] + (1+grid)/2)/panels).ravel()
    weights = np.tile(quadrature/(2*panels), panels)
    worst = 0.
    for r in (.25, .5, .8, 1.):
        mean = (a.diagonal()**r) @ b.diagonal().real
        second = ((a.diagonal()**r * b.diagonal().real)**2).sum()
        second += 2*abs(b[0, 1])**2 * np.sum(weights*(.7+1.6*t)**(2*r))
        for u in (.7, 1.45, 1.9, 2.2, 2.9, 3.5):
            direct = planar_pair(a, b, r, u, t, weights)
            indirect = second - 2*u*mean + 2*u*u - pencil_lower(a, b, r, u, t, weights)
            worst = max(worst, abs(direct-indirect))
    print("24 density vs real pencil comparisons, max absolute difference", worst)
    assert worst < 2e-6


def probe():
    rng = np.random.default_rng(2764)
    first = second = final = 0
    for d in (3, 4, 5):
        for j in range(3600):
            a = np.diag(np.exp(rng.uniform(-6, 1, d)))
            q = np.linalg.qr(rng.normal(size=(d, d)))[0]
            b = (q * np.exp(rng.uniform(-6, 1, d))[None, :]) @ q.T
            if j % 2:
                f = np.diag(rng.random(d)**4 + .005)
                b = f @ b @ f + np.diag(np.exp(rng.uniform(-6, 1, d)))
            root_a = np.sqrt(a)
            top = np.linalg.eigvalsh(root_a @ b @ root_a)[-1]
            u = top * np.exp(rng.uniform(-1, .02))
            x, comm, _, _ = gap(a, b, u, 18)
            if x < -1e-8 * comm:
                first += 1
                x, comm, _, _ = gap(a, b, u, 52)
                if x < -1e-8 * comm:
                    second += 1
                    x, comm, lower, _ = gap(a, b, u, 160)
                    if x < -1e-8 * comm and x < -1e-11 * lower:
                        final += 1
                        print("Investigate", d, j, u, x, comm, lower, a, b)
        print("Through dimension", d, "cumulative flags", first, second, final)


if __name__ == "__main__":
    sanity_checks()
    cross_check()
    probe()
