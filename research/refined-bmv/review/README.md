# The lower bound in the refined Bessis–Moussa–Villani conjecture

[Read the 11-page paper](RefinedBMV.pdf) · [TeX source](RefinedBMV.tex) · [Local Lean output](Verification.txt)

For any two Hermitian matrices and positive multiplicities, the mean real trace of the words in their exponentials is at least the trace of the exponential of the weighted sum. Equality holds exactly when the two Hermitian matrices commute. The proof gives an intermediate product inequality and a quantitative remainder. For two copies of each matrix the remainder in the product inequality is exact.

The proof also covers [Google DeepMind's Open Quantum Problem 40, lower bound](https://github.com/google-deepmind/formal-conjectures/blob/b1c0814cc18e4a2e62cbec6ff1b278384a8806c2/FormalConjectures/OpenQuantumProblems/40.lean#L105-L117) with **all** natural counts and dimensions. The matrices there are positive definite. If either count vanishes, equality is automatic. The commutation criterion requires both counts positive. Only the lower bound is addressed.

OpenAI Codex (GPT-6) developed the proof and paper, operated by npnelson. The planar approach and quotient pencil come from [Dinh, Le and Vuong](https://arxiv.org/abs/2610.31851). The paper credits earlier special cases and the AI critique that suggested the sharper estimate. This package is for independent review. It records a local kernel check and makes no claim of external acceptance or priority.

## What to inspect

| File | Check |
| --- | --- |
| [RefinedBMVStandalone.lean](RefinedBMVStandalone.lean) | Main inequality, positivity and quantitative bound in spectral coordinates. Combines the 135 modules needed for the main proof. |
| [ProposedStatementAudit.lean](ProposedStatementAudit.lean) | Recreates the [Left to Solve proposal](https://github.com/lefttosolve2/open-math-agents/pull/217870) in a fresh namespace and applies the main theorem directly. |
| [RefinedBMVEquality.lean](RefinedBMVEquality.lean) | Ordered product comparison, equality and strictness, including the one-copy case. |
| [ProblemFortyCore.lean](ProblemFortyCore.lean) | Bijection from Boolean words to position subsets, zero cases, and the passage to matrix logarithms. |
| [ProblemForty.lean](ProblemForty.lean) | Google's word definitions and lower statement, with a new proof. Requires only the core and its Mathlib dependencies. |
| [GoogleAudit.lean](GoogleAudit.lean) | Separately imports Google's file and proves `lower_verified` using the original definitions. A diagnostic checks that this proof has the type of the original lower statement. |

The paper identifies the spectral remainder with a commutator norm. The Lean bound uses the spectral expression. The typeset PDF adds running heads and page numbers to the Tectonic output of the supplied TeX source.

## Reproduce the standalone proof

Use Lean **4.33.1** and [Mathlib at 0df444a](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474) with its dependencies built. Start a fresh PowerShell session in this folder with the toolchain bin directory on `PATH` and absolute Mathlib and dependency build paths on `LEAN_PATH`. For example, given an absolute path `$fc` to a [pinned Formal Conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/b1c0814cc18e4a2e62cbec6ff1b278384a8806c2) with the Lake packages and their caches installed, set the search path as follows.

```powershell
$libs = Get-ChildItem -Directory "$fc/.lake/packages" | ForEach-Object {
    Join-Path $_.FullName '.lake/build/lib/lean'
}
$env:LEAN_PATH = $libs -join [IO.Path]::PathSeparator
lean --version
```

The first five modules do not import Formal Conjectures. Write all generated Lean objects to a fresh temporary directory.

```powershell
$out = (New-Item -ItemType Directory -Path (Join-Path ([IO.Path]::GetTempPath()) ([guid]::NewGuid().ToString()))).FullName
$env:LEAN_PATH += [IO.Path]::PathSeparator + $out
$names = 'RefinedBMVStandalone','ProposedStatementAudit','RefinedBMVEquality','ProblemFortyCore','ProblemForty'
foreach ($name in $names) {
    lean -j 4 -o (Join-Path $out "$name.olean") "$name.lean"
    if ($LASTEXITCODE -ne 0) { throw "Compilation failed for $name" }
}
leanchecker -v @names
if ($LASTEXITCODE -ne 0) { throw 'Kernel replay failed' }
```

## Optional comparison against the original project

Use the same session. Set `$fc` to the absolute checkout path above and build `FormalConjecturesUtil` in that checkout with Lake. The [exact source file](https://github.com/google-deepmind/formal-conjectures/blob/b1c0814cc18e4a2e62cbec6ff1b278384a8806c2/FormalConjectures/OpenQuantumProblems/40.lean) has Git blob `4501a5b97dd41477808a7eb8b17d665dada7e5da`. The local run paired that source with the utility build from `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, which has the same top-level utility source and Mathlib pin.

```powershell
$env:LEAN_PATH += [IO.Path]::PathSeparator + (Join-Path $fc '.lake/build/lib/lean')
$sub = 'FormalConjectures/OpenQuantumProblems'
New-Item -ItemType Directory -Path (Join-Path $out $sub) -Force | Out-Null
Copy-Item -LiteralPath "$fc/$sub/40.lean" -Destination "$out/$sub/40.lean"
Push-Location -LiteralPath $out
try {
    lean -j 4 -o "$sub/40.olean" "$sub/40.lean"
    if ($LASTEXITCODE -ne 0) { throw 'Original file failed' }
} finally {
    Pop-Location
}
lean -j 4 -o (Join-Path $out 'GoogleAudit.olean') GoogleAudit.lean
if ($LASTEXITCODE -ne 0) { throw 'Original definitions check failed' }
leanchecker -v GoogleAudit
if ($LASTEXITCODE -ne 0) { throw 'Audit replay failed' }
```

The original file emits three `sorry` warnings. Its conjecture declarations are never used to prove the result. The last `#check` compares types **after** the proof. The two Problem 40 modules are intentionally checked separately because the standalone version defines names also declared in the original file.

All reported theorem dependencies should be exactly `propext`, `Classical.choice` and `Quot.sound`. See [Verification.txt](Verification.txt) for the actual reports and module replay lines from the local run, grouped by module. Reviewers can check the word normalization, the use of positive definiteness, and the scope of the equality criterion directly from the theorem signatures.

## Attribution

The adapted Problem 40 material retains the Formal Conjectures authors' Apache 2.0 notice. See [LICENSE](LICENSE) and the repository [NOTICE](NOTICE).
