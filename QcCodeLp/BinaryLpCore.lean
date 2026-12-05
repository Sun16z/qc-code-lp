import Mathlib.Data.Rat.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Binary Quasi-Cyclic Code Delsarte-Krawtchouk LP & Farkas Core (`q = 2`)

Defines the exact binary Krawtchouk polynomials `krawtchouk2Int`, proves their three-term
integer recurrence via `Polynomial ℤ`, defines the binary MacWilliams transform and the
2-quasi-cyclic orbit divisibility structure `QuasiCyclic2System`, and proves pure-kernel
Farkas refutation and orbit-elimination theorems in the pure Lean 4 kernel.
-/

namespace QcCodeLp

open scoped BigOperators
open Polynomial

/-- Linear-time binomial coefficient for fast pure-kernel reduction. -/
def fastChoose (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => fastChoose n k * (n - k) / (k + 1)

theorem fastChoose_eq_choose (n k : ℕ) : fastChoose n k = Nat.choose n k := by
  induction k with
  | zero => simp [fastChoose]
  | succ k ih =>
    rw [fastChoose, ih, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos k)]

/-- Exact integer binary Krawtchouk polynomial `K_m(j; N, 2) = [w^m] (1 - w)^j (1 + w)^{N-j}`. -/
def krawtchouk2Int (N m j : ℕ) : ℤ :=
  ∑ u ∈ Finset.range (m + 1),
    ((-1 : ℤ) ^ u) * ((fastChoose j u : ℤ) * (fastChoose (N - j) (m - u) : ℤ))

/-- Generating polynomial `(1 - X)^j * (1 + X)^{N-j}` over `ℤ[X]`. -/
noncomputable def krawtchouk2Poly (N j : ℕ) : ℤ[X] :=
  (1 - X) ^ j * (1 + X) ^ (N - j)

private lemma coeff_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha]

theorem krawtchouk2Poly_coeff (N m j : ℕ) :
    (krawtchouk2Poly N j).coeff m = krawtchouk2Int N m j := by
  unfold krawtchouk2Poly krawtchouk2Int
  rw [coeff_mul]
  have h1 : ∀ a : ℕ, ((1 + X : ℤ[X]) ^ (N - j)).coeff a = (fastChoose (N - j) a : ℤ) := by
    intro a
    rw [add_comm (1 : ℤ[X]) X, add_pow, coeff_finset_sum']
    rw [Finset.sum_eq_single a]
    · simp [fastChoose_eq_choose]
    · intro b _ hb
      have hne : a ≠ b := hb.symm
      simp [hne]
    · intro ha
      have hlt : N - j < a := by
        by_contra hle
        push Not at hle
        exact ha (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
      simp [Nat.choose_eq_zero_of_lt hlt]
  have h2 : ∀ b : ℕ, ((1 - X : ℤ[X]) ^ j).coeff b = ((-1 : ℤ) ^ b) * (fastChoose j b : ℤ) := by
    intro b
    have hsub : (1 - X : ℤ[X]) = (-X) + 1 := by ring
    have hnegx : ∀ c : ℕ, ((-X : ℤ[X]) ^ c).coeff b = if c = b then (-1 : ℤ) ^ b else 0 := by
      intro c
      rw [show (-X : ℤ[X]) = C (-1) * X by simp, mul_pow, ← C_pow, coeff_C_mul_X_pow]
      by_cases h : c = b
      · subst h; simp
      · simp [Ne.symm h, h]
    rw [hsub, add_pow, coeff_finset_sum']
    rw [Finset.sum_eq_single b]
    · simp [hnegx, fastChoose_eq_choose, mul_comm]
    · intro c _ hc
      have hne : c ≠ b := hc
      simp [hnegx, hne]
    · intro hb
      have hlt : j < b := by
        by_contra hle
        push Not at hle
        exact hb (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
      simp [Nat.choose_eq_zero_of_lt hlt]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y =>
    ((1 - X : ℤ[X]) ^ j).coeff x * ((1 + X : ℤ[X]) ^ (N - j)).coeff y) m]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [h2 u, h1 (m - u)]
  ring

theorem krawtchouk2Poly_ode (N j : ℕ) (hj : j ≤ N) :
    (1 - X ^ 2) * derivative (krawtchouk2Poly N j) =
      (C ((N : ℤ) - 2 * (j : ℤ)) - C (N : ℤ) * X) * krawtchouk2Poly N j := by
  unfold krawtchouk2Poly
  have hd1 : derivative ((1 + X : ℤ[X]) ^ (N - j)) =
      C ((N - j : ℕ) : ℤ) * (1 + X) ^ (N - j - 1) := by
    rw [derivative_pow, derivative_add, derivative_one, derivative_X, zero_add, mul_one]
  have hd2 : derivative ((1 - X : ℤ[X]) ^ j) =
      -C (j : ℤ) * (1 - X) ^ (j - 1) := by
    rw [derivative_pow, derivative_sub, derivative_one, derivative_X, zero_sub]
    ring
  rw [derivative_mul, hd1, hd2]
  have h1x2 : (1 - X ^ 2 : ℤ[X]) = (1 + X) * (1 - X) := by ring
  rw [h1x2]
  cases hN : N - j with
  | zero =>
    have hjN : j = N := by omega
    subst hjN
    simp only [pow_zero, Nat.cast_zero, C_0, zero_mul, mul_zero, add_zero]
    cases j with
    | zero => simp
    | succ j' =>
      simp only [Nat.add_sub_cancel, pow_succ]
      simp only [map_sub, map_mul, map_natCast, map_ofNat]
      ring
  | succ a =>
    cases j with
    | zero =>
      simp only [pow_zero, one_mul, Nat.cast_zero, C_0, zero_mul, neg_zero, zero_add]
      have hNa : N = a + 1 := by omega
      subst hNa
      simp only [Nat.add_sub_cancel, pow_succ]
      simp only [map_sub, map_mul, map_natCast, map_ofNat, C_0]
      ring
    | succ j' =>
      have hNval : (N : ℤ) = (a + 1 : ℤ) + (j' + 1 : ℤ) := by omega
      simp only [Nat.add_sub_cancel, pow_succ]
      rw [hNval]
      simp only [map_add, map_sub, map_mul, map_natCast, map_ofNat, C_1, Nat.cast_add, Nat.cast_one]
      ring

/-- Three-term integer recurrence for binary Krawtchouk polynomials (`1 ≤ m`, `j ≤ N`):
`(m + 1) * K_{m+1}(j; N) = (N - 2j) * K_m(j; N) - (N - m + 1) * K_{m-1}(j; N)`. -/
theorem krawtchouk2Int_recurrence (N m j : ℕ) (hm : 1 ≤ m) (hj : j ≤ N) :
    ((m : ℤ) + 1) * krawtchouk2Int N (m + 1) j =
      ((N : ℤ) - 2 * (j : ℤ)) * krawtchouk2Int N m j -
        ((N : ℤ) - (m : ℤ) + 1) * krawtchouk2Int N (m - 1) j := by
  have hode := congr_arg (fun p : ℤ[X] => p.coeff m) (krawtchouk2Poly_ode N j hj)
  have hlhs : ((1 - X ^ 2) * derivative (krawtchouk2Poly N j)).coeff m =
      ((m : ℤ) + 1) * krawtchouk2Int N (m + 1) j -
        ((m : ℤ) - 1) * krawtchouk2Int N (m - 1) j := by
    rw [sub_mul, one_mul, coeff_sub, coeff_derivative]
    have hx2 : (X ^ 2 * derivative (krawtchouk2Poly N j)).coeff m =
        ((m : ℤ) - 1) * krawtchouk2Int N (m - 1) j := by
      rcases m with _ | _ | m'
      · omega
      · simp [coeff_X_pow_mul']
      · rw [mul_comm, coeff_mul_X_pow, coeff_derivative]
        simp only [Nat.add_sub_cancel]
        rw [krawtchouk2Poly_coeff]
        push_cast
        ring
    rw [hx2, krawtchouk2Poly_coeff]
    ring
  have hrhs : ((C ((N : ℤ) - 2 * (j : ℤ)) - C (N : ℤ) * X) * krawtchouk2Poly N j).coeff m =
      ((N : ℤ) - 2 * (j : ℤ)) * krawtchouk2Int N m j -
        (N : ℤ) * krawtchouk2Int N (m - 1) j := by
    rw [sub_mul, coeff_sub, coeff_C_mul, mul_assoc, coeff_C_mul]
    rcases m with _ | m'
    · omega
    · rw [coeff_X_mul, krawtchouk2Poly_coeff, krawtchouk2Poly_coeff]
      simp
  rw [hlhs, hrhs] at hode
  linarith

-- ---------------------------------------------------------------------------
-- Binary MacWilliams Transform & 2-Quasi-Cyclic Code System
-- ---------------------------------------------------------------------------

/-- Binary MacWilliams dual enumerator `B_m = M⁻¹ ∑_w K_m(w; N, 2) A_w`. -/
def macWilliams2 (N M : ℕ) (a : Fin (N + 1) → ℚ) (m : ℕ) : ℚ :=
  (M : ℚ)⁻¹ * ∑ w : Fin (N + 1), (krawtchouk2Int N m w.val : ℚ) * a w

/-- Necessary conditions for a binary 2-quasi-cyclic code of length `2*n`, size `2^K`,
and minimum distance at least `d` (assuming `n` is odd prime with `ord_n(2) = n-1`,
so all non-trivial weight orbits have size `n`). -/
structure QuasiCyclic2System (n K d : ℕ) where
  /-- Weight distribution `A_w` for `0 ≤ w ≤ 2*n`. -/
  a : Fin (2 * n + 1) → ℚ
  /-- Zero codeword normalization `A_0 = 1`. -/
  ha0 : a ⟨0, Nat.zero_lt_succ (2 * n)⟩ = 1
  /-- Minimum distance `d`: `A_w = 0` for `1 ≤ w < d`. -/
  ha_dist : ∀ w : Fin (2 * n + 1), 1 ≤ w.val → w.val < d → a w = 0
  /-- Nonnegativity `A_w ≥ 0`. -/
  ha_nonneg : ∀ w : Fin (2 * n + 1), 0 ≤ a w
  /-- Total codeword count `∑_w A_w = 2^K`. -/
  ha_sum : (∑ w : Fin (2 * n + 1), a w) = (2 : ℚ) ^ K
  /-- Nonnegativity of binary MacWilliams dual enumerator `B_m ≥ 0`. -/
  hb_nonneg : ∀ m : ℕ, m ≤ 2 * n → 0 ≤ macWilliams2 (2 * n) (2 ^ K) a m
  /-- Quasi-cyclic orbit divisibility: for `w ∉ {0, n, 2*n}`, `n ∣ A_w`. -/
  horbit : ∀ w : Fin (2 * n + 1), w.val ≠ 0 → w.val ≠ n → w.val ≠ 2 * n →
    ∃ q : ℕ, a w = (n * q : ℚ)

/-- Orbit elimination lemma: if `n ∣ A_w` (`A_w = n * q` for `q : ℕ`) and `A_w < n`,
then `A_w = 0`. -/
theorem eq_zero_of_lt_orbit (n : ℕ) (a_w : ℚ)
    (hq : ∃ q : ℕ, a_w = (n * q : ℚ)) (hlt : a_w < (n : ℚ)) : a_w = 0 := by
  rcases hq with ⟨q, rfl⟩
  cases q with
  | zero => simp
  | succ q' =>
    exfalso
    have hge : (n : ℚ) ≤ ((n * (q' + 1) : ℕ) : ℚ) := by
      exact_mod_cast Nat.le_mul_of_pos_right n (Nat.succ_pos q')
    push_cast at hge hlt
    linarith

-- ---------------------------------------------------------------------------
-- Integer-scaled Farkas certificate verifier (scaled by M = 2^K)
-- ---------------------------------------------------------------------------

/-- Fast structural-recursion evaluator for `krawtchouk2Int`, avoiding `Finset`/`Quotient` overhead in kernel reduction. -/
def krawtchouk2Sum (N m j : ℕ) : ℕ → ℤ
  | 0 => (fastChoose (N - j) m : ℤ)
  | u + 1 =>
    krawtchouk2Sum N m j u +
      (if (u + 1) % 2 = 0 then (1 : ℤ) else -1) *
        ((fastChoose j (u + 1) : ℤ) * (fastChoose (N - j) (m - (u + 1)) : ℤ))

def krawtchouk2Fast (N m j : ℕ) : ℤ :=
  krawtchouk2Sum N m j m

private lemma neg_one_pow_eq_ite (u : ℕ) :
    ((-1 : ℤ) ^ u) = if u % 2 = 0 then 1 else -1 := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [pow_succ, ih]
    by_cases h : u % 2 = 0
    · have h' : (u + 1) % 2 ≠ 0 := by omega
      simp [h, h']
    · have h' : (u + 1) % 2 = 0 := by omega
      simp [h, h']

private lemma krawtchouk2Sum_eq (N m j k : ℕ) :
    krawtchouk2Sum N m j k =
      ∑ u ∈ Finset.range (k + 1),
        ((-1 : ℤ) ^ u) * ((fastChoose j u : ℤ) * (fastChoose (N - j) (m - u) : ℤ)) := by
  induction k with
  | zero => simp [krawtchouk2Sum, fastChoose]
  | succ k ih =>
    rw [krawtchouk2Sum, ih, ← neg_one_pow_eq_ite, ← Finset.sum_range_succ]

theorem krawtchouk2Fast_eq (N m j : ℕ) : krawtchouk2Fast N m j = krawtchouk2Int N m j :=
  krawtchouk2Sum_eq N m j m

/-- Helper lemmas for O(1) chaining of excluded-weight hypotheses. -/
theorem excl_nil {N : ℕ} {a : Fin (N + 1) → ℚ} :
    ∀ v ∈ ([] : List ℕ), ∀ w : Fin (N + 1), w.val = v → a w = 0 := by
  intro _ h; cases h

theorem excl_cons {N : ℕ} {a : Fin (N + 1) → ℚ} {u : ℕ} {l : List ℕ}
    (hu : ∀ w : Fin (N + 1), w.val = u → a w = 0)
    (hl : ∀ v ∈ l, ∀ w : Fin (N + 1), w.val = v → a w = 0) :
    ∀ v ∈ u :: l, ∀ w : Fin (N + 1), w.val = v → a w = 0 := by
  intro v hv w hw
  rcases List.mem_cons.mp hv with rfl | hmem
  · exact hu w hw
  · exact hl v hmem w hw

/-- Pure `Bool` checker that `f w = 0` for all `d ≤ w < d + len` with `w ∉ skip`. -/
def checkZeroRange (f : ℕ → ℤ) (skip : List ℕ) (d : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 =>
    let w := d + len
    (if w ∈ skip then true else f w == 0) && checkZeroRange f skip d len

theorem eq_zero_of_checkZeroRange {f : ℕ → ℤ} {skip : List ℕ} {d len : ℕ}
    (h : checkZeroRange f skip d len = true) :
    ∀ w : ℕ, d ≤ w → w < d + len → w ∉ skip → f w = 0 := by
  induction len with
  | zero => intro w h1 h2 _; omega
  | succ len ih =>
    simp only [checkZeroRange, Bool.and_eq_true] at h
    intro w hge hlt hnskip
    by_cases heq : w = d + len
    · subst heq
      have h1 := h.1
      simp [hnskip] at h1
      exact h1
    · exact ih h.2 w hge (by omega) hnskip

/-- Integer coefficient of `A_w` in `M * B_m`. -/
def coeffBInt (N m w : ℕ) : ℤ :=
  krawtchouk2Fast N m w

/-- Integer coefficient of `A_w` in `M * A_u`. -/
def coeffAInt (M u w : ℕ) : ℤ :=
  if w = u then (M : ℤ) else 0

/-- Total integer coefficient of `A_w` in `M * (Farkas linear combination) + c_sum * (∑ A_w)`. -/
def qcFarkasCoeffInt (N M c_sum : ℕ) (wb wa : List (ℕ × ℕ)) (w : ℕ) : ℤ :=
  (wb.map (fun p => (p.2 : ℤ) * coeffBInt N p.1 w)).sum +
  (wa.map (fun p => (p.2 : ℤ) * coeffAInt M p.1 w)).sum +
  (c_sum : ℤ)

private lemma list_sum_linear_qc {N M : ℕ} (_hM : (M : ℚ) ≠ 0) (a : Fin (N + 1) → ℚ)
    (l : List (ℕ × ℕ)) (term : ℕ → ℚ) (coeff : ℕ → ℕ → ℤ)
    (hvalid : ∀ p ∈ l, (M : ℚ) * term p.1 = ∑ w : Fin (N + 1), (coeff p.1 w.val : ℚ) * a w) :
    (M : ℚ) * (l.map (fun p => (p.2 : ℚ) * term p.1)).sum =
      ∑ w : Fin (N + 1), ((l.map (fun p => (p.2 : ℤ) * coeff p.1 w.val)).sum : ℚ) * a w := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, mul_add]
    have hhd := hvalid hd (List.mem_cons_self ..)
    have htl := ih (fun p hp => hvalid p (List.mem_cons_of_mem hd hp))
    have hstep : (M : ℚ) * ((hd.2 : ℚ) * term hd.1) =
        (hd.2 : ℚ) * ((M : ℚ) * term hd.1) := by ring
    rw [hstep, hhd, Finset.mul_sum, htl, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    push_cast; ring

private lemma list_sum_nonneg_qc (l : List (ℕ × ℕ)) (term : ℕ → ℚ)
    (hnonneg : ∀ p ∈ l, 0 ≤ term p.1) :
    0 ≤ (l.map (fun p => (p.2 : ℚ) * term p.1)).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 : 0 ≤ (hd.2 : ℚ) * term hd.1 :=
      mul_nonneg (Nat.cast_nonneg hd.2) (hnonneg hd (List.mem_cons_self ..))
    have h2 : 0 ≤ (tl.map (fun p => (p.2 : ℚ) * term p.1)).sum :=
      ih (fun p hp => hnonneg p (List.mem_cons_of_mem hd hp))
    linarith

private lemma qc_farkas_expand {n K d : ℕ} (sys : QuasiCyclic2System n K d)
    (c_sum : ℕ) (wb wa : List (ℕ × ℕ))
    (hwb_bd : ∀ p ∈ wb, p.1 ≤ 2 * n)
    (hwa_bd : ∀ p ∈ wa, p.1 ≤ 2 * n) :
    0 ≤ (∑ w : Fin (2 * n + 1),
      (qcFarkasCoeffInt (2 * n) (2 ^ K) c_sum wb wa w.val : ℚ) * sys.a w) -
      (c_sum : ℚ) * (2 : ℚ) ^ K := by
  let N := 2 * n
  let M := 2 ^ K
  have hM : (M : ℚ) ≠ 0 := by positivity
  let termB : ℕ → ℚ := fun m => macWilliams2 N M sys.a m
  let termA : ℕ → ℚ := fun u => if hu : u ≤ N then sys.a ⟨u, Nat.lt_succ_of_le hu⟩ else 0
  let lhs : ℚ :=
    (wb.map (fun p => (p.2 : ℚ) * termB p.1)).sum +
    (wa.map (fun p => (p.2 : ℚ) * termA p.1)).sum
  have hlhs_nonneg : 0 ≤ lhs := by
    have h1 := list_sum_nonneg_qc wb termB (fun p hp => sys.hb_nonneg p.1 (hwb_bd p hp))
    have h2 := list_sum_nonneg_qc wa termA (fun p hp => by
      dsimp [termA]; rw [dite_eq_left (hwa_bd p hp)]; exact sys.ha_nonneg _)
    linarith
  have hscaled_nonneg : 0 ≤ (M : ℚ) * lhs := mul_nonneg (by positivity) hlhs_nonneg
  have hlinB := list_sum_linear_qc hM sys.a wb termB (coeffBInt N) (fun p _ => by
    dsimp [termB, macWilliams2, coeffBInt]
    simp_rw [krawtchouk2Fast_eq]
    rw [mul_inv_cancel_left₀ hM])
  have hlinA := list_sum_linear_qc hM sys.a wa termA (coeffAInt M) (fun p hp => by
    dsimp [termA, coeffAInt]
    rw [dite_eq_left (hwa_bd p hp)]
    rw [Finset.sum_eq_single ⟨p.1, Nat.lt_succ_of_le (hwa_bd p hp)⟩]
    · simp
    · intro w _ hw
      have hne : w.val ≠ p.1 := fun h => hw (Fin.ext h)
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem)
  have hsum_c : (∑ w : Fin (N + 1), (c_sum : ℚ) * sys.a w) = (c_sum : ℚ) * (2 : ℚ) ^ K := by
    rw [← Finset.mul_sum, sys.ha_sum]
  have hexpand : (M : ℚ) * lhs + (c_sum : ℚ) * (2 : ℚ) ^ K =
      ∑ w : Fin (N + 1), (qcFarkasCoeffInt N M c_sum wb wa w.val : ℚ) * sys.a w := by
    dsimp [lhs]
    rw [mul_add, hlinB, hlinA, ← hsum_c, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    unfold qcFarkasCoeffInt
    push_cast; ring
  linarith

/-- Pure-kernel orbit-elimination theorem: proves `sys.a w = 0` for a target weight `u ∉ {0, n, 2*n}`
by certifying via Farkas dual multipliers that `sys.a w < n`. -/
theorem qc_weight_eq_zero_of_farkas {n K d : ℕ} (sys : QuasiCyclic2System n K d)
    (u : ℕ) (hu_le : u ≤ 2 * n) (hu0 : u ≠ 0) (hun : u ≠ n) (hu2n : u ≠ 2 * n)
    (excluded : List ℕ)
    (hexcl : ∀ v ∈ excluded, ∀ w : Fin (2 * n + 1), w.val = v → sys.a w = 0)
    (c_sum : ℕ) (wb wa : List (ℕ × ℕ))
    (hwb_bd : ∀ p ∈ wb, p.1 ≤ 2 * n)
    (hwa_bd : ∀ p ∈ wa, p.1 ≤ 2 * n)
    (hzero : checkZeroRange (qcFarkasCoeffInt (2 * n) (2 ^ K) c_sum wb wa) (u :: excluded) d (2 * n + 1 - d) = true)
    (hneg_u : qcFarkasCoeffInt (2 * n) (2 ^ K) c_sum wb wa u < 0)
    (hlt : qcFarkasCoeffInt (2 * n) (2 ^ K) c_sum wb wa 0 - (c_sum : ℤ) * ((2 ^ K : ℕ) : ℤ) <
      (-qcFarkasCoeffInt (2 * n) (2 ^ K) c_sum wb wa u) * (n : ℤ)) :
    ∀ w : Fin (2 * n + 1), w.val = u → sys.a w = 0 := by
  intro w_u hw_u
  have hge := qc_farkas_expand sys c_sum wb wa hwb_bd hwa_bd
  let uFin : Fin (2 * n + 1) := ⟨u, Nat.lt_succ_of_le hu_le⟩
  have hwu_eq : w_u = uFin := Fin.ext hw_u
  rw [hwu_eq]
  have hcollapse : (∑ w : Fin (2 * n + 1),
      (qcFarkasCoeffInt (2 * n) (2 ^ K) c_sum wb wa w.val : ℚ) * sys.a w) =
      (qcFarkasCoeffInt (2 * n) (2 ^ K) c_sum wb wa 0 : ℚ) +
      (qcFarkasCoeffInt (2 * n) (2 ^ K) c_sum wb wa u : ℚ) * sys.a uFin := by
    let s : Finset (Fin (2 * n + 1)) := {⟨0, Nat.zero_lt_succ (2 * n)⟩, uFin}
    have h0ne : (⟨0, Nat.zero_lt_succ (2 * n)⟩ : Fin (2 * n + 1)) ≠ uFin := by
      intro h; apply hu0; exact (congr_arg Fin.val h).symm
    have hsub : ∀ w ∈ Finset.univ, w ∉ s →
        (qcFarkasCoeffInt (2 * n) (2 ^ K) c_sum wb wa w.val : ℚ) * sys.a w = 0 := by
      intro w _ hw
      dsimp [s] at hw
      have hw_pos : 1 ≤ w.val := Nat.pos_of_ne_zero (fun h => hw (by
        simp only [Finset.mem_insert, Finset.mem_singleton]; left; exact Fin.ext h))
      have hwu_val : w.val ≠ u := fun h => hw (by
        simp only [Finset.mem_insert, Finset.mem_singleton]; right; exact Fin.ext h)
      by_cases hlt_d : w.val < d
      · rw [sys.ha_dist w hw_pos hlt_d, mul_zero]
      · have hge_d : d ≤ w.val := Nat.le_of_not_lt hlt_d
        by_cases hex : w.val ∈ excluded
        · rw [hexcl w.val hex w rfl, mul_zero]
        · have hnot : w.val ∉ u :: excluded := by
            simp [hwu_val, hex]
          have hlt_top : w.val < d + (2 * n + 1 - d) := by omega
          rw [eq_zero_of_checkZeroRange hzero w.val hge_d hlt_top hnot]; simp
    rw [← Finset.sum_subset (Finset.subset_univ s) hsub]
    rw [Finset.sum_pair h0ne, sys.ha0, mul_one]
  rw [hcollapse] at hge
  have hcu_pos : (0 : ℚ) < (-qcFarkasCoeffInt (2 * n) (2 ^ K) c_sum wb wa u : ℚ) := by
    exact_mod_cast Int.neg_pos_of_neg hneg_u
  have hlt_q : (qcFarkasCoeffInt (2 * n) (2 ^ K) c_sum wb wa 0 : ℚ) - (c_sum : ℚ) * (2 : ℚ) ^ K <
      (-qcFarkasCoeffInt (2 * n) (2 ^ K) c_sum wb wa u : ℚ) * (n : ℚ) := by
    exact_mod_cast hlt
  have hbound : (-qcFarkasCoeffInt (2 * n) (2 ^ K) c_sum wb wa u : ℚ) * sys.a uFin ≤
      (qcFarkasCoeffInt (2 * n) (2 ^ K) c_sum wb wa 0 : ℚ) - (c_sum : ℚ) * (2 : ℚ) ^ K := by
    linarith
  have haw_lt_n : sys.a uFin < (n : ℚ) := by nlinarith
  exact eq_zero_of_lt_orbit n (sys.a uFin) (sys.horbit uFin hu0 hun hu2n) haw_lt_n

/-- Pure-kernel Farkas refutation theorem for `QuasiCyclic2System n K d`
allowing an explicit list `excluded` of weights already proved to vanish
(e.g. via `qc_weight_eq_zero_of_farkas`). -/
theorem false_of_qc_farkas_cert {n K d : ℕ} (sys : QuasiCyclic2System n K d)
    (excluded : List ℕ)
    (hexcl : ∀ u ∈ excluded, ∀ w : Fin (2 * n + 1), w.val = u → sys.a w = 0)
    (c_sum : ℕ) (wb wa : List (ℕ × ℕ))
    (hwb_bd : ∀ p ∈ wb, p.1 ≤ 2 * n)
    (hwa_bd : ∀ p ∈ wa, p.1 ≤ 2 * n)
    (hzero : checkZeroRange (qcFarkasCoeffInt (2 * n) (2 ^ K) c_sum wb wa) excluded d (2 * n + 1 - d) = true)
    (hneg : qcFarkasCoeffInt (2 * n) (2 ^ K) c_sum wb wa 0 -
      (c_sum : ℤ) * ((2 ^ K : ℕ) : ℤ) < 0) : False := by
  have hge := qc_farkas_expand sys c_sum wb wa hwb_bd hwa_bd
  have hcollapse : (∑ w : Fin (2 * n + 1),
      (qcFarkasCoeffInt (2 * n) (2 ^ K) c_sum wb wa w.val : ℚ) * sys.a w) =
      (qcFarkasCoeffInt (2 * n) (2 ^ K) c_sum wb wa 0 : ℚ) := by
    rw [Finset.sum_eq_single ⟨0, Nat.zero_lt_succ (2 * n)⟩]
    · rw [sys.ha0, mul_one]
    · intro w _ hw
      have hw_pos : 1 ≤ w.val := Nat.pos_of_ne_zero (fun h => hw (Fin.ext h))
      by_cases hlt : w.val < d
      · rw [sys.ha_dist w hw_pos hlt, mul_zero]
      · have hge_d : d ≤ w.val := Nat.le_of_not_lt hlt
        by_cases hex : w.val ∈ excluded
        · rw [hexcl w.val hex w rfl, mul_zero]
        · have hlt_top : w.val < d + (2 * n + 1 - d) := by omega
          rw [eq_zero_of_checkZeroRange hzero w.val hge_d hlt_top hex]; simp
    · intro h0; exact absurd (Finset.mem_univ _) h0
  rw [hcollapse] at hge
  have hneg_q : (qcFarkasCoeffInt (2 * n) (2 ^ K) c_sum wb wa 0 : ℚ) -
      (c_sum : ℚ) * (2 : ℚ) ^ K < 0 := by
    exact_mod_cast hneg
  linarith

end QcCodeLp
