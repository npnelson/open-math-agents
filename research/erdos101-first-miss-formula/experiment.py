"""Check the harmonic first-failure formula against exact geometric maximization."""
from math import isqrt, lcm
from pathlib import Path
from runpy import run_path


previous = run_path(str(Path(__file__).resolve().parents[1] / "erdos101-prime-multiple-envelope/experiment.py"))


def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def switches(last):
    old = 1
    for b in range(2, last + 1):
        new = lcm(old, b)
        if old != new:
            threshold = new // b + sum((new - old) // d for d in range(1, b))
            yield b, old, threshold
        old = new


def check_first(p, transitions):
    b, old, threshold = next(row for row in transitions if p <= row[2])
    for a in range(1, b + 1):
        _, winners = previous["reduced_endpoint"](p, a)
        target = old if a == b else lcm(*range(1, a + 1))
        assert winners == {target}, (p, a, winners, target)
    # Test which old divisors a new winner can afford to abandon one endpoint later.
    _, following = previous["reduced_endpoint"](p, b + 1)
    for h in following - {old}:
        missing = [d for d in range(1, b + 1) if h % d]
        assert not missing or (len(missing) == 1 and h % (b + 1) == 0), (p, b, h, missing)
    return b, old, threshold


def linear_profile(h):
    divisors = [d for d in range(1, 9) if h % d == 0]
    return sum(9 - d for d in divisors), sum(h // d for d in divisors)


def main():
    transitions = list(switches(40))
    assert all(threshold % 2 == 0 for _, _, threshold in transitions)
    primes = [p for p in range(5, 5000) if prime(p)]
    for p in primes:
        check_first(p, transitions)
    print(f"Checked the first failure and all preceding endpoints for {len(primes)} primes from 5 to 4999.")
    for p in [211, 1009, 2017, 1_000_003, 1_000_000_007, 1_000_000_000_039]:
        assert prime(p)
        print(f"p={p}, first failure, winner and threshold: {check_first(p, transitions)}")

    for p, expected in [(2, [(1, {1}), (3, {1})]), (3, [(2, {1}), (6, {2}), (12, {2})])]:
        for b, row in enumerate(expected, 1):
            assert previous["reference_band"](p, b + 1)[0] == row

    # At n=9p every summand is affine in p when 8p >= 840.
    # Compare with every divisor of L_8 at the ends of the interval.
    divisors = previous["lcm_divisors"](8)
    profiles = {h: linear_profile(h) for h in divisors}
    for p in [162, 163, 211, 779, 780]:
        values = {h: p * slope - cost for h, (slope, cost) in profiles.items()}
        best = max(values.values())
        actual = {h for h, value in values.items() if value == best}
        expected = {60, 120} if p == 162 else {120, 420} if p == 780 else {120}
        assert actual == expected
        if p == 211:
            assert (best, actual) == previous["reference_band"](p, 9)[0] == (6865, {120})
    print("At n=9p, cofactor 120 wins throughout 162<p<780. The boundary lines meet 60 and 420.")


if __name__ == "__main__":
    main()
