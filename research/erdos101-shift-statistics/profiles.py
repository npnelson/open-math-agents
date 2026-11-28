"""Test single-record domination, and distinguish two different matching criteria."""

from bisect import bisect_left
from itertools import accumulate
from runpy import run_path

from challengers import band_envelopes, candidates, gaps, previous, value


def audit_band():
    all_shifts = run_path(str(previous / "experiment.py"))["all_shifts"]
    limit = 45360
    tau = [0]*(limit+1)
    for a in range(1, limit+1):
        for k in range(a, limit+1, a):
            tau[k] += 1
    records = []
    largest = 0
    for k, count in enumerate(tau):
        if count > largest:
            records.append(k)
            largest = count
    assert tau[27720] == tau[30240] == 96
    assert [k for k in records if 25200 <= k <= 45360] == [25200, 27720, 45360]
    assert tau[25200] == 90
    for lo, hi in ((4, 16), (17, 91), (92, 181), (181, 181)):
        full, record, _, _ = band_envelopes(lo, hi)
        starts = [x[0] for x in full]
        record_starts = [x[0] for x in record]
        for n in range(lo, hi+1):
            scores = all_shifts(n)
            assert value(full, starts, n)[0] == max(scores)
            assert value(record, record_starts, n)[0] == max(
                (scores[k] for k in records if k<len(scores)), default=0)


def main():
    audit_band()
    print("Band values agree with direct enumeration for 4 <= n <= 181.")
    records, divisor_counts = [], []
    first_failure = None
    checked = 0
    for k, exponents, tau, record in candidates(10**12):
        g = gaps(k, exponents, k+1)
        if record:
            records.append((k, g, list(accumulate(g))))
            divisor_counts.append(tau)
            continue
        h, r, record_prefix = records[bisect_left(divisor_counts, tau)]
        assert len(r) >= len(g)
        for j, (x, y) in enumerate(zip(r, g), 1):
            if x > y and first_failure is None:
                first_failure = (k, h, j, x, y)
        assert all(x <= y for x, y in zip(record_prefix, accumulate(g))), (k, h)
        checked += 1
    assert first_failure == (30240, 27720, 10, 398, 393)
    print("First individual-gap failure (shift, record, rank, record gap, shift gap):", first_failure)
    print(f"All {checked} compressed nonrecords through 10^12 pass cumulative domination by the first record with at least as many divisors.")
    # Stress the conjecture where neither the asymptotic slope nor the product
    # gives the record a large advantage. Only these selected pairs need sorting.
    records, divisor_counts = [], []
    tested = 0
    for k, es, tau, record in candidates(10**22):
        if record:
            records.append((k, es))
            divisor_counts.append(tau)
            continue
        idx = bisect_left(divisor_counts, tau)
        h, he = records[idx]
        if k <= 10**12 or 5*k >= 6*h or divisor_counts[idx]//2 != tau//2:
            continue
        r = accumulate(gaps(h, he, h+1))
        p = accumulate(gaps(k, es, k+1))
        for j, (a, b) in enumerate(zip(r, p, strict=True), 1):
            if a > b:
                raise AssertionError((k, h, j, a, b))
        tested += 1
    print(f"All {tested} additional equal-slope pairs with 10^12 < k <= 10^22 and k/record < 6/5 pass.")


if __name__ == "__main__":
    main()
