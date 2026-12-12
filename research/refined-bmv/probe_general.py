"""Independent numerical checks of intermediate bounds in General.md.

Run with NumPy. The inequalities and integrals below are diagnostic only.
"""

from functools import lru_cache
import numpy as np


def hermitian_power(matrix, exponent):
    eig, q = np.linalg.eigh(matrix)
    assert min(eig) > 0
    return (q * eig**exponent) @ q.conj().T


def word_table(a, b, limit):
    # First-letter recurrence with the two exact combinatorial probabilities.
    table = {(0, 0): np.eye(len(a))}
    for n in range(limit+1):
        for m in range(limit+1):
            if n+m == 0:
                continue
            u = a @ table[n-1, m] * n if n else 0
            v = b @ table[n, m-1] * m if m else 0
            table[n, m] = (u+v)/(n+m)
    return table


def form_coefficients(a, r):
    # Compute L directly by scalar quadrature instead of divided differences.
    t, w = nodes(48)
    segment = a[:, None, None] * ((1-t)/2) + a[None, :, None] * ((1+t)/2)
    return (segment**r @ (w/2)) / np.outer(a, a)**r


def compare(a, b, n, m, mean):
    r = n/(m-1)
    t = a**(-r)
    c = np.outer(a**(r/2), a**(r/2))*b
    lam, q = np.linalg.eigh(c)
    # Express Q on the eigenprojections of C and integrate (6) pairwise.
    proj = np.einsum('ik,jk->kij', q, q.conj())
    coeff = np.einsum('kij,lij,ij->kl', proj, proj.conj(),
                      form_coefficients(a, r)).real
    larger = np.maximum.outer(lam, lam)
    smaller = np.minimum.outer(lam, lam)
    multiplier = larger**(m-1) * (m*smaller-(m-2)*larger)/2
    integrated = np.sum(coeff * multiplier)
    moment = np.sum(t * np.diag(hermitian_power(c, m)).real)
    mid = np.sum(np.outer(np.sqrt(t), np.sqrt(t))*abs(hermitian_power(c, m/2))**2)
    root = a**(n/(2*m))
    product = np.sum(np.linalg.eigvalsh(np.outer(root, root)*b)**m)
    eig_b, rot_b = np.linalg.eigh(b)
    log_sum = n*np.diag(np.log(a)) + m*(rot_b*np.log(eig_b)) @ rot_b.conj().T
    target = np.exp(np.linalg.eigvalsh(log_sum)).sum()
    half = hermitian_power(c, m/2)
    comm = (np.sqrt(t)[:, None]-np.sqrt(t)[None, :])*half
    energy = np.sum(abs(comm)**2)
    bound = moment if n < m else moment-energy/(3*r)
    coeff_gap = 0.5 if n < m else (m+2)/(6*m)
    assert abs(bound-mid-coeff_gap*energy) <= 2e-10*mean
    assert mean-product >= coeff_gap*energy-2e-10*mean
    if n == m == 2:
        assert abs(mean-product-energy/3) <= 2e-10*mean
    chain = np.array([mean, integrated, bound, mid, product, target])
    assert np.isfinite(chain).all()
    assert max(np.diff(chain)) <= 2e-10 * mean, (n, m, chain)


nodes = lru_cache(None)(np.polynomial.legendre.leggauss)


def check_moments():
    rng = np.random.default_rng(119912)
    count = 0
    for d in (2, 3, 5, 8):
        for i in range(16):
            a = np.exp(rng.uniform(-1.1, 1.1, d))
            b = np.exp(rng.uniform(-1.1, 1.1, d))
            if i % 3 == 0:
                a[0] = a[1]
            if i % 4 == 0:
                b[-1] = b[-2]
            q = np.linalg.qr(rng.normal(size=(d, d))+1j*rng.normal(size=(d, d)))[0]
            b = (q*b) @ q.conj().T
            table = word_table(np.diag(a), b, 10)
            for m in range(2, 11):
                for n in range(1, m+1):
                    compare(a, b, n, m, table[n, m].trace().real)
                    count += 1
    print(count, "word and intermediate comparisons, including multiplicities")


def shift_lower(a, b, r, u):
    """Compute F_- by the integral of J from section 4 using its explicit primitive."""
    # h_u(s) = k s^(r/(1+r)).
    k = (1+r)*(u/r**r)**(1/(1+r))
    lo = (1+r)/r*np.log(np.linalg.eigvalsh(b)[0]/k)
    hi = (1+r)*np.log(k/min(a))
    if hi <= lo:
        return 0.
    x, weights = nodes(24)
    panels = 384
    grid = ((np.arange(panels)[:, None] + (1+x)/2)/panels).ravel()
    weights = np.tile(weights/(2*panels), panels)
    s = np.exp(lo+(hi-lo)*grid)
    w = np.linalg.eigvalsh(s[:, None, None]*np.diag(a)+b)
    row, col = np.where(w < k*s[:, None]**(r/(1+r)))
    w = w[row, col]
    s = s[row]
    left = np.zeros_like(w)
    right = np.full_like(w, np.pi/(1+r))
    for _ in range(48):
        theta = (left+right)/2
        rho = (u*np.sin(r*theta)/(s*np.sin(theta)))**(1/(1+r))
        above = s*rho*np.sin((1+r)*theta)/np.sin(r*theta) > w
        left = np.where(above, theta, left)
        right = np.where(above, right, theta)
    root = rho*np.exp(1j*theta)
    j = 2*(r*u*root - s*root**(r+2)/(r+2)).imag/(np.pi*(1+r))
    return (hi-lo)*np.sum(weights[row]*s*j)


def check_roots():
    a = np.array([.65, 2.1])
    b = np.array([[2.3, .4+.3j], [.4-.3j, 1.2]])
    grid, weights = nodes(28)
    panels = 2048
    t = ((np.arange(panels)[:, None] + (1+grid)/2)/panels).ravel()
    weights = np.tile(weights/(2*panels), panels)
    x = (1-t)*a[0]+t*a[1]
    y = (1-t)*b[0, 0].real+t*b[1, 1].real
    width = 2*abs(b[0, 1])*np.sqrt(t*(1-t))
    worst = 0.
    count = 0
    for r in (1/3, .75, 1., 10/9, 1.25, 1.5, 2.):
        c = np.outer(a**(r/2), a**(r/2))*b
        eig, q = np.linalg.eigh(c)
        for u in (1., 1.45, 1.9, 2.3, 2.8, 3.7, 5.1):
            # Independent integration of the conditional semicircle for d=2.
            z = np.clip((u/x**r - y)/width, -1, 1)
            area = 1-(np.arccos(z) - z*np.sqrt(1-z*z))/np.pi
            atom = np.maximum(u-a**r*b.diagonal().real, 0)**2 / a**r
            direct = atom.sum() + 2*abs(b[0, 1])**2*np.sum(weights*x**r*area)
            real = shift_lower(a, b, r, u)
            cut = (q*np.minimum(eig, u)) @ q.conj().T
            b0 = cut * np.outer(a**(-r/2), a**(-r/2))
            clipped = shift_lower(a, b0, r, u)
            full = np.sum(form_coefficients(a, r)*abs(cut-u*np.eye(2))**2)
            worst = max(worst, abs(real-direct))
            assert real <= clipped+2e-6 and clipped <= full+2e-6
            count += 1
    print(count, "complex 2 by 2 shifted tail checks, max absolute error", worst)
    assert worst < 2e-6


if __name__ == "__main__":
    check_moments()
    check_roots()
