# `qc-code-lp`: Lean 4 Pure-Kernel Delsarte-Krawtchouk LP & Orbit-Divisibility Certificates for Binary 2-Quasi-Cyclic Codes

[[https://zenodo.org/badge/DOI/10.5281/zenodo.24876310.svg]](https://doi.org/10.5281/zenodo.24876310)

Lean 4.37.0-rc1 pure-kernel formalization of binary Krawtchouk polynomials, the binary MacWilliams transform, and exact integer Farkas refutation certificates for binary 2-quasi-cyclic codes (the underlying code family of NIST's code-based post-quantum backup standard HQC).

Every theorem in this repository is verified directly inside the Lean 4 kernel with **zero `sorry`**, **zero `native_decide`**, **zero custom `axiom`**, and dependencies strictly limited to the standard axioms `[propext, Classical.choice, Quot.sound]`.

## Key Contributions

1. **Pure-Kernel Binary Delsarte-Krawtchouk Core (`QcCodeLp/BinaryLpCore.lean`)**:
   - Defines exact integer binary Krawtchouk polynomials `krawtchouk2Int`, their fast structural-recursion evaluator `krawtchouk2Fast` (with equivalence proof `krawtchouk2Fast_eq`), and proves the three-term integer recurrence `krawtchouk2Int_recurrence` via `Polynomial ℤ` ODEs.
   - Formalizes `QuasiCyclic2System n K d`, encoding standard Delsarte-MacWilliams nonnegativity together with the 2-quasi-cyclic orbit divisibility constraint $n \mid A_w$ for all non-trivial weights $w \notin \{0, n, 2n\}$ (applicable when $n$ is an odd prime with $\mathrm{ord}_n(2) = n - 1$).
   - Proves the pure-kernel orbit-elimination lemma `qc_weight_eq_zero_of_farkas` (certifying $A_u < n \implies A_u = 0$) and the universal Farkas refutation theorem `false_of_qc_farkas_cert` using a pure-`Bool` range checker `checkZeroRange`.

2. **Isolated Pure-Kernel Distance Certificates (up to Block Length $N = 118$)**:
   Each high-dimensional certificate lives in an isolated Lean module so verification stays modular and memory-safe. On all five non-baseline instances below, the standard binary Delsarte LP allows a code of size $2^K$, whereas iterative quasi-cyclic orbit elimination strictly crosses $2^K$ and refutes existence inside the Lean 4 kernel:

| Module | Theorem | $(n, N, K, d)$ | Standard LP $\max M$ | QC Orbit Eliminations | Certified Result |
| :--- | :--- | :---: | :---: | :---: | :--- |
| `QcDistanceCert` | `qc_n13_K11_d10_false` | $(13, 26, 11, 10)$ | $1040.21 < 2^{11}$ | 0 | Baseline refutation |
| `QcDistanceCert` | `qc_n29_K11_d25_false` | $(29, 58, 11, 25)$ | $2053.45 > 2^{11}$ | 1 ($A_{57}=0$) | **Crosses $2^{11}$**, excludes $K=11$ |
| `QcDistanceCert` | `qc_n29_K8_d27_false` | $(29, 58, 8, 27)$ | $329.50 > 2^8$ | 22 | **Crosses $2^8$**, excludes $K=8$ |
| `QcCertN37` | `qc_n37_K8_d35_false` | $(37, 74, 8, 35)$ | $409.21 > 2^8$ | 31 | **Crosses $2^8$**, excludes $K=8$ |
| `QcCertN53` | `qc_n53_K9_d51_false` | $(53, 106, 9, 51)$ | $568.86 > 2^9$ | 39 | **Crosses $2^9$**, excludes $K=9$ |
| `QcCertN59` | `qc_n59_K9_d57_false` | $(59, 118, 9, 57)$ | $628.80 > 2^9$ | 45 | **Crosses $2^9$** ($0.98$-bit tightening) |

3. **Why Exact Kernel Certification Matters**:
   At block length $N = 118$, binomial coefficients reach $\binom{118}{59} \approx 2.6 \times 10^{34}$, causing standard IEEE-754 floating-point LP solvers to drift into spurious dual solutions (for example, at $n = 59, d = 48$, float64 Simplex reports an apparent dual crossing that actually violates dual feasibility at $w = 85$). Exact integer Farkas certificates checked by the Lean 4 kernel eliminate floating-point artifacts completely.

## Quick Pure-Kernel Audit (Lean 4.37.0-rc1)

```bash
bash scripts/audit.sh
```

This runs the static forbidden-keyword scan (`sorry`, `native_decide`, `axiom`, `admit`), builds `QcCodeLp` (all modules), and executes `QcCodeLp/CheckAxioms.lean` to confirm every theorem depends strictly on `[propext, Classical.choice, Quot.sound]`.
