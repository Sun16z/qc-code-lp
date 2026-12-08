# Parity-resolved weight enumerators of prime double-circulant graph codes

**Research note, 2026-12-09.** Exact written derivation and exhaustive synthetic checks. Not Lean-certified or independently reviewed; novelty is not established. This is a coding-theoretic parameter audit, not a cryptographic attack or a claim about deployed HQC security.

## 1. Motivation and scope

The existing `qc-code-lp` project adds cyclic orbit divisibility to Delsarte/MacWilliams bounds. Its `QcCertN23.lean` gives a nontrivial separation for a length-46, dimension-11 QC system. Here we investigate a different, specifically HQC-related **graph-code ensemble** of dimension p and length 2p. The goals are to derive stronger split-weight constraints, obtain a closed-form ensemble first moment and establish an exact small-instance calibration for future LP certificates.

Let p be an odd prime with ord_p(2) = p-1. Let R = F_2[X]/(X^p-1), J = 1+X+...+X^(p-1), and let wt denote coefficient Hamming weight. For eps in {0,1}, put

    H_eps = {h in R : h(1)=eps, h not in {0,J}},
    C_h = {(x,hx) : x in R},
    A_h(a,b) = #{x : wt(x)=a, wt(hx)=b}.

Each graph code is binary linear, dimension p, length 2p, and invariant under simultaneous cyclic shifts. H_eps has M = 2^(p-1)-1 elements. Excluding 0 and J makes the nontrivial CRT component of h nonzero; the eps=0 case is NOT a unit in R. These ensembles are conditional mathematical models, not a statement that HQC samples its public data in exactly this way.

## 2. Theorem 1: per-code split-weight constraints

Define F_eps(a,b) = 1_(a,b)=(0,0) + 1_(a,b)=(p,eps*p).

For every h in H_eps and 0 <= a,b <= p,

1. A_h(a,b) >= F_eps(a,b), and A_h(a,b) - F_eps(a,b) is divisible by p.
2. A_h(a,b) = 0 unless b = eps*a (mod 2).
3. A_h(a,b) = A_h(p-a,b) if eps=0; A_h(a,b) = A_h(p-a,p-b) if eps=1.
4. The only boundary positions (a or b in {0,p}) with positive mass are the two fixed positions.

Proof. Simultaneous multiplication by X has order p and preserves both weights. Since p is prime, each orbit has size 1 or p. Its fixed x are exactly 0 and J; hJ=h(1)J. This proves (1). Evaluation at 1 is a ring homomorphism and gives (2). Translation by (J,eps J) is an involution of the linear graph code and complements the indicated blocks, proving (3).

For (4), factor X^p-1=(X-1)J. Since 2 has multiplicative order p-1 modulo p, the p-th cyclotomic polynomial J is irreducible over F_2: Frobenius acts transitively on its primitive p-th roots. The factors are coprime because J(1)=1. Thus R is isomorphic to F_2 x F_(2^(p-1)), where the second component of x is zero exactly when x is 0 or J. The second component of h is nonzero. If hx is constant in coefficient representation (0 or J), its second component is zero, hence so is that of x. The converse follows from hJ=eps J. QED.

Consequently A_h(a,b) has a split orbit quotient B_h(a,b)=(A_h(a,b)-F_eps(a,b))/p in the nonnegative integers. Row sums of A_h are binomial(p,a). The sum of all B_h is (2^p-2)/p. These constraints are strictly more informative than retaining only the total weight a+b, in the sense that they retain the individual block weights; a strict LP-optimum improvement must be demonstrated separately.

## 3. Theorem 2: exact parity-conditioned ensemble first moment

Let T_eps(a,b) = sum_(h in H_eps) A_h(a,b). Then

    T_eps(a,b) = M F_eps(a,b)
        + 1_(1<=a,b<=p-1 and b=eps*a mod 2) binom(p,a) binom(p,b).

In particular, the expected number of codewords in a specified weight pair is exactly T_eps(a,b)/M. This uses integer counts, with no independence approximation between words of the same code.

Proof. The constant inputs contribute the first term. For each nonconstant x, write its CRT coordinates as (alpha,u), where alpha=x(1) and u!=0. Every h in H_eps has coordinates (eps,v) with v!=0, and

    hx = (eps*alpha, v*u).

Multiplication by u permutes the nonzero elements of the second field. Hence as h ranges over H_eps, hx runs once through all nonconstant y of parity eps*alpha. Equivalently each pair (x,y) of nonconstant words with the required parity occurs for exactly one h. Count x and y of the prescribed weights to obtain the second term. QED.

If p is prime but 2 is not primitive modulo p, J can factor into multiple irreducibles. Then nonconstant x may have a zero component and the unique-h argument can fail. The formula must not be extrapolated to that case.

## 4. Corollary: orbit-refined first-moment distance bound

Let d(h) be the minimum nonzero total weight in C_h. For integer 1<=t<p define

    L_eps(t) = sum_(1<=a+b<=t) T_eps(a,b).

Every nonzero codeword of total weight <=t belongs to a full p-orbit, because the nonzero fixed word has weight p or 2p. Therefore

    #{h in H_eps : d(h)<=t} <= min(M, L_eps(t)/p).

This is a counting bound on a finite synthetic ensemble, not a decoder complexity bound. It is potentially a factor p sharper than using raw word counts without orbit grouping. It gives a rigorous calibration target for future Delsarte LP experiments.

The bound is exact at the first possible nonzero thresholds:

* eps=1: d(h)<=2 exactly for the p monomials h=X^j, since the only allowed nonconstant weight pair is (1,1). Thus the probability is p/M.
* eps=0, p>=5: d(h)<=3 exactly for the binom(p,2) polynomials of weight 2; the only allowed nonconstant pair of total weight <=3 is (1,2). Thus the probability is binom(p,2)/M.

Both conclusions are independent of simulation.

## 5. Exhaustive verification (synthetic sizes only)

Run:

    node research/qc_weight_enumerator_verify.js

The dependency-free verifier enumerates all nonconstant h and all x for p=3,5,11. It checks every split-weight coefficient for orbit divisibility, parity, and translation symmetry; checks the exact ensemble formula and total mass; and checks the distance counting bound against the observed histogram for every t<p.

Recorded results: [qc_weight_enumerator_results.txt](qc_weight_enumerator_results.txt).

Across both parity classes: 2,082 graph codes and 4,191,216 codewords (counted with multiplicity across codes). All assertions passed in a JavaScript execution of the committed function on 2026-12-09.

At p=11:

| eps | t | Exact number with d<=t | Orbit-refined upper bound | Ensemble size |
|---|---:|---:|---:|---:|
| 0 | 3 | 55 | 55 | 1023 |
| 0 | 4 | 231 | 330 | 1023 |
| 1 | 2 | 11 | 11 | 1023 |
| 1 | 4 | 451 | 616 | 1023 |

The finite checks supplement the proofs. They do not establish a general theorem by extrapolation.

## 6. Next formal research milestone

Extend the existing exact integer Farkas checker with a bivariate weight enumerator, split orbit divisibility, fixed-word constraints, row sums and a bivariate MacWilliams transform. Compare otherwise identical relaxations on small synthetic codes. A meaningful positive result would be a non-vacuous separation with a rational primal witness for the baseline and an exact dual certificate for the refined model. A negative result would be a formal redundancy or obstruction theorem. No such LP separation or Lean kernel verification is claimed in this note.

The ensemble first moment can serve as a test oracle for future formalization. The required bridge to HQC would additionally have to account for its exact sampled distributions, parity conditions, truncation and decisional QCSD assumptions. Minimum distance alone does not determine the computational difficulty of decoding or indistinguishability. No production keys, ciphertexts, or deployed systems were used.

## 7. Literature and provenance

- Existing project: [QcCertN23.lean](../QcCodeLp/QcCertN23.lean), [BinaryLpCore.lean](../QcCodeLp/BinaryLpCore.lean).
- NIST, [HQC selected for standardization, March 2025](https://www.nist.gov/news-events/news/2025/03/nist-selects-hqc-fifth-algorithm-post-quantum-encryption).
- IETF, [Hamming Quasi-Cyclic (HQC) Security Considerations](https://datatracker.ietf.org/doc/html/draft-na-cfrg-hqc-pqc-00), December 2026, Internet-Draft (work in progress), based primarily on HQC specification 5.1.
- [Algebraic Quasi Cyclic Codes](https://doi.org/10.1007/978-3-319-51103-0_9), existing literature on automorphism groups and weight enumerator congruences.

Orbit counting, CRT, and first-moment bounds are classical tools. The exact formulation here is a research-stage synthesis and calibration baseline; no claim of priority, novelty, or cryptographic vulnerability is made. A comprehensive review of double-circulant code ensemble enumerators is still required before publication.
