"""Diagnostic for the two complex spectral calculations in CutMoments.md.

Run python -B probe_cut.py with NumPy. Real-axis eigenvalues near a collision
can be ill-conditioned. The reported errors are observations, not enclosures.
"""
from fractions import Fraction

import numpy as np

from check_cut_moments import K, cases, cut


def boundary_moments(b, d, lo, hi, n):
    """Midpoint integration of equation (3) through degree K."""
    eye = np.eye(len(d))
    area = np.zeros(K+1)
    for start in range(0, n, 4096):
        cells = np.arange(start, min(start+4096, n))
        y = lo+(hi-lo)*(cells+0.5)/n
        roots = np.linalg.eigvals((y[:, None, None]*eye-b)/d[:, None])
        density = np.abs(roots.imag).sum(axis=1)/(2*np.pi)
        area += np.array([np.sum(y**k*density) for k in range(K+1)])
    return area*(hi-lo)/n


def upper_error(b, d, moments, z=600j):
    """Compare the upper cluster with the truncation of equation (2)."""
    roots = np.linalg.eigvals((z*np.eye(len(d))-b)/d[:, None])
    actual = roots[roots.imag > 0].sum()
    leading = ((z-b.diagonal()[d > 0])/d[d > 0]).sum()
    series = leading-sum(q/z**(k+1) for k, q in enumerate(moments))
    return abs(actual-series)/max(1, abs(actual))


def main():
    errors = {8192: 0., 65536: 0.}
    upper = 0.
    pairs = 0
    for seq, mat in cases():
        levels = sorted(set(seq))
        b = np.array(mat, dtype=float)
        lo, hi = np.linalg.eigvalsh(b)[[0, -1]]
        for left, right in zip(levels, levels[1:]):
            pairs += 1
            t = Fraction(left+right, 2)
            ref = np.array(cut(seq, mat, t), dtype=float)
            d = np.array(seq, dtype=float)-float(t)
            upper = max(upper, upper_error(b, d, ref))
            for n in errors:
                area = boundary_moments(b, d, lo, hi, n)
                delta = np.abs(area-ref)/np.maximum(1., np.abs(ref))
                errors[n] = max(errors[n], float(delta.max()))
    print(f"NumPy {np.__version__}, {pairs} gap midpoints, {pairs*(K+1)} moments")
    print("Largest scaled boundary errors by number of cells", errors)
    print("Largest scaled upper-cluster error", float(upper))


if __name__ == "__main__":
    main()
