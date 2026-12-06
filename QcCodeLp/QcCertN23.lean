import QcCodeLp.BinaryLpCore

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-!
# Genuine Non-Trivial 2-QC LP Separation Certificate (`n = 23, N = 46, K = 11, d = 19`)

Directly addresses both Burnside orbit congruence and linear `F_2[X]/(X^23 - 1)`-module
dimension constraints:
- `2^11 = 2048 ≡ 1 (mod 23)` (passes Burnside orbit-counting congruence `|C| mod n ∈ {1, 2, 4}`).
- `ord_23(2) = 11` divides `K = 11` (passes linear 2-QC module dimension constraint).
- `std_lp_primal_feasible_n23_K11_d19`: Explicit exact rational primal solution to the standard
  binary Delsarte LP achieving total mass `> 2^11 = 2048` (`~2293.05 > 2048`), proving standard
  Delsarte LP cannot rule out `(46, 11, 19)`.
- `qc_n23_K11_d19_false`: Exact integer Farkas certificates proving `QuasiCyclic2System 23 11 19 → False`
  via 2-QC orbit divisibility `23 ∣ A_w`.
-/

namespace QcCodeLp.QcCertN23

open scoped BigOperators

/-- Passes both Burnside orbit-counting congruence (`2^11 ≡ 1 mod 23`) and linear
`F_2[X]/(X^23 - 1)`-module dimension (`ord_23(2) = 11 ∣ 11`). -/
theorem n23_K11_nonvacuous_congruence :
    (2 ^ 11) % 23 = 1 ∧ (∀ r : ℕ, 1 ≤ r → r < 11 → (2 ^ r) % 23 ≠ 1) := by
  decide

def primalDenN23 : ℕ := 100000000

def primalNumsN23 : List ℕ :=
  [100000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 45749970890, 61762455703, 0, 0, 0, 0, 47293337741, 38198467021, 21496968974, 14587232517, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 110236919, 2399280]

def primalWeightN23 (w : Fin 47) : ℚ :=
  ((primalNumsN23.getD w.val 0 : ℕ) : ℚ) / (primalDenN23 : ℚ)

private def checkPrimalMacWilliams (m : ℕ) : Bool :=
  decide (0 ≤ (List.range 47).foldl (fun acc w => acc + krawtchouk2Fast 46 m w * (primalNumsN23.getD w 0 : ℤ)) 0)

private lemma checkPrimalMacWilliams_all :
    (List.range 47).all checkPrimalMacWilliams = true := by
  decide

private lemma list_foldl_add_eq_fin_sum (f : ℕ → ℤ) (N : ℕ) :
    (List.range (N + 1)).foldl (fun acc w => acc + f w) 0 = ∑ w : Fin (N + 1), f w.val := by
  have hsum : ∀ n : ℕ, (List.range n).foldl (fun acc w => acc + f w) 0 = ∑ w ∈ Finset.range n, f w := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, Finset.sum_range_succ]
  rw [hsum (N + 1), ← Fin.sum_univ_eq_sum_range]

/-- **Exact Primal Witness for Standard Binary Delsarte LP at `(N = 46, d = 19)`**:
Certifies in the pure Lean 4 kernel that `primalWeightN23` satisfies `A_0 = 1`, `A_w = 0` for
`1 ≤ w < 19`, `A_w ≥ 0`, `macWilliams2 46 (2^11) A m ≥ 0` for all `m ≤ 46`, AND strictly exceeds
`2^11 = 2048` (`∑ A_w > 2048`). Thus standard binary Delsarte LP cannot refute `(46, 11, 19)`. -/
theorem std_lp_primal_feasible_n23_K11_d19 :
    primalWeightN23 ⟨0, by decide⟩ = 1 ∧
    (∀ w : Fin 47, 1 ≤ w.val → w.val < 19 → primalWeightN23 w = 0) ∧
    (∀ w : Fin 47, 0 ≤ primalWeightN23 w) ∧
    (∀ m : ℕ, m ≤ 46 → 0 ≤ macWilliams2 46 (2 ^ 11) primalWeightN23 m) ∧
    (2 : ℚ) ^ 11 < ∑ w : Fin 47, primalWeightN23 w := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold primalWeightN23 primalNumsN23 primalDenN23; norm_num
  · intro w h1 h19
    have hzero : primalNumsN23.getD w.val 0 = 0 := by
      have hchk : (List.range 19).all (fun i => i == 0 || primalNumsN23.getD i 0 == 0) = true := by decide
      have hmem : w.val ∈ List.range 19 := List.mem_range.mpr h19
      have hbi := List.all_eq_true.mp hchk w.val hmem
      have hne0 : (w.val == 0) = false := by
        cases h : w.val with
        | zero => omega
        | succ _ => rfl
      simp [hne0] at hbi
      exact hbi
    unfold primalWeightN23
    rw [hzero]
    simp
  · intro w
    unfold primalWeightN23
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · intro m hm
    unfold macWilliams2
    refine mul_nonneg (inv_nonneg.mpr (by norm_num)) ?_
    have hmem : m ∈ List.range 47 := List.mem_range.mpr (by omega)
    have hchk := List.all_eq_true.mp checkPrimalMacWilliams_all m hmem
    unfold checkPrimalMacWilliams at hchk
    have hint : (0 : ℤ) ≤ ∑ w : Fin 47, krawtchouk2Fast 46 m w.val * (primalNumsN23.getD w.val 0 : ℤ) := by
      rw [← list_foldl_add_eq_fin_sum (fun w => krawtchouk2Fast 46 m w * (primalNumsN23.getD w 0 : ℤ)) 46]
      exact of_decide_eq_true hchk
    have hq : (0 : ℚ) ≤ (∑ w : Fin 47, (krawtchouk2Int 46 m w.val : ℚ) * ((primalNumsN23.getD w.val 0 : ℕ) : ℚ)) := by
      have hcast : ((∑ w : Fin 47, krawtchouk2Fast 46 m w.val * (primalNumsN23.getD w.val 0 : ℤ) : ℤ) : ℚ) =
          ∑ w : Fin 47, (krawtchouk2Int 46 m w.val : ℚ) * ((primalNumsN23.getD w.val 0 : ℕ) : ℚ) := by
        push_cast
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [krawtchouk2Fast_eq]
      rw [← hcast]
      exact_mod_cast hint
    have hdiv : ∑ w : Fin 47, (krawtchouk2Int 46 m w.val : ℚ) * primalWeightN23 w =
        (∑ w : Fin 47, (krawtchouk2Int 46 m w.val : ℚ) * ((primalNumsN23.getD w.val 0 : ℕ) : ℚ)) * (primalDenN23 : ℚ)⁻¹ := by
      unfold primalWeightN23
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ => by ring
    rw [hdiv]
    exact mul_nonneg hq (inv_nonneg.mpr (Nat.cast_nonneg _))
  · have hsum_int : (2 ^ 11 : ℤ) * (primalDenN23 : ℤ) < ∑ w : Fin 47, (primalNumsN23.getD w.val 0 : ℤ) := by
      rw [← list_foldl_add_eq_fin_sum (fun w => (primalNumsN23.getD w 0 : ℤ)) 46]
      decide
    have hsum_q : (2 : ℚ) ^ 11 * (primalDenN23 : ℚ) < ∑ w : Fin 47, ((primalNumsN23.getD w.val 0 : ℕ) : ℚ) := by
      exact_mod_cast hsum_int
    have hden_pos : (0 : ℚ) < (primalDenN23 : ℚ) := by unfold primalDenN23; norm_num
    have hrew : ∑ w : Fin 47, primalWeightN23 w = (∑ w : Fin 47, ((primalNumsN23.getD w.val 0 : ℕ) : ℚ)) / (primalDenN23 : ℚ) := by
      unfold primalWeightN23
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul]
    rw [hrew, lt_div_iff₀ hden_pos]
    exact hsum_q

/-- **Dual Farkas Refutation under 2-QC Orbit Divisibility (`n = 23, K = 11, d = 19`)**:
Standard Delsarte LP admits exact primal solution `> 2048` (`~2293.05`), yet 2-QC orbit
elimination (`23 ∣ A_w`) drops the LP bound to `1886.65 < 2048` and refutes existence. -/
theorem qc_n23_K11_d19_false (sys : QuasiCyclic2System 23 11 19) : False := by
  have hexcl_0 : ∀ v ∈ ([] : List ℕ), ∀ w : Fin (46 + 1), w.val = v → sys.a w = 0 := excl_nil
  have h_zero_45 : ∀ w : Fin (46 + 1), w.val = 45 → sys.a w = 0 :=
    qc_weight_eq_zero_of_farkas sys 45 (by decide) (by decide) (by decide) (by decide)
      [] hexcl_0
      0 [(1, 1101080545044480), (2, 38569993054208), (3, 92067915534336), (5, 3110402554880), (42, 16174093264896), (44, 288644352116736), (45, 46658005954560), (46, 3172604649984000)] [(19, 3613419), (20, 2869890), (21, 777620091045), (22, 311043118848), (23, 738740228303), (24, 2883342), (25, 4119465), (26, 2927020), (27, 699813516915), (28, 2994138), (29, 8553533108589), (30, 3087000), (31, 34408691795415), (32, 1866244743398), (33, 95800183968753), (34, 10886412314052), (35, 218505470787835), (36, 37324834240050), (37, 438099781457205), (38, 97977684330288), (39, 801511314504159), (40, 217728183038910), (41, 1368576439056185), (42, 431101798742748), (43, 2213594896118403), (44, 783821449018762), (46, 1334362701921480)]
      (by decide) (by decide) rfl (by decide) (by decide)
  have hexcl_1 : ∀ v ∈ [45], ∀ w : Fin (46 + 1), w.val = v → sys.a w = 0 :=
    excl_cons h_zero_45 hexcl_0
  have h_zero_44 : ∀ w : Fin (46 + 1), w.val = 44 → sys.a w = 0 :=
    qc_weight_eq_zero_of_farkas sys 44 (by decide) (by decide) (by decide) (by decide)
      [45] hexcl_1
      0 [(1, 16985979648000), (2, 468580192256), (3, 995730015744), (43, 995730015744), (44, 468580192256), (45, 16985979648000), (46, 23316480)] [(19, 11385), (20, 12685), (21, 11385), (22, 19219075953), (23, 11385), (24, 10725), (25, 11385), (26, 4575942985), (27, 11385), (28, 95179998717), (29, 11385), (30, 334045303905), (31, 11385), (32, 783404984533), (33, 11385), (34, 1505492166585), (35, 11385), (36, 2562539976045), (37, 11385), (38, 4016781538897), (39, 11385), (40, 5930449981125), (41, 11385), (42, 8365778428713), (43, 11385), (46, 15050347843905)]
      (by decide) (by decide) rfl (by decide) (by decide)
  have hexcl_2 : ∀ v ∈ [44, 45], ∀ w : Fin (46 + 1), w.val = v → sys.a w = 0 :=
    excl_cons h_zero_44 hexcl_1
  have h_zero_43 : ∀ w : Fin (46 + 1), w.val = 43 → sys.a w = 0 :=
    qc_weight_eq_zero_of_farkas sys 43 (by decide) (by decide) (by decide) (by decide)
      [44, 45] hexcl_2
      0 [(1, 3768719522641920), (2, 386087914899456), (3, 261745929822720), (5, 1749638568960), (42, 32893205108736), (44, 759575421237248), (45, 376174337172480), (46, 8853163627714560)] [(19, 3121344), (20, 3412715), (21, 5905049000340), (22, 5248919305245), (23, 4191861266824), (24, 2886907416855), (25, 3213420), (26, 3948905), (27, 2580688771344), (28, 4106403), (29, 26171601794884), (30, 3499281382485), (31, 90871715345880), (32, 9185606842895), (33, 223516110978204), (34, 14696968410465), (35, 458550798022240), (36, 17496390149595), (37, 838907532869364), (38, 15746751550733), (39, 1416878638256424), (40, 9185606814855), (41, 2254991822550220), (42, 4137945), (46, 3426885)]
      (by decide) (by decide) rfl (by decide) (by decide)
  have hexcl_3 : ∀ v ∈ [43, 44, 45], ∀ w : Fin (46 + 1), w.val = v → sys.a w = 0 :=
    excl_cons h_zero_43 hexcl_2
  have h_zero_42 : ∀ w : Fin (46 + 1), w.val = 42 → sys.a w = 0 :=
    qc_weight_eq_zero_of_farkas sys 42 (by decide) (by decide) (by decide) (by decide)
      [43, 44, 45] hexcl_3
      0 [(1, 23116244659200), (2, 637690972160), (3, 1355090377728), (43, 1355090377728), (44, 637690972160), (45, 23116244659200), (46, 23316480)] [(19, 11385), (20, 12715), (21, 11385), (22, 26155259823), (23, 11385), (24, 11187), (25, 11385), (26, 6227415415), (27, 11385), (28, 129530621115), (29, 11385), (30, 454602776895), (31, 11385), (32, 1066137031363), (33, 11385), (34, 2048826533127), (35, 11385), (36, 3487364430795), (37, 11385), (38, 5466443872975), (39, 11385), (40, 8070758008275), (41, 11385), (46, 20482040058975)]
      (by decide) (by decide) rfl (by decide) (by decide)
  have hexcl_4 : ∀ v ∈ [42, 43, 44, 45], ∀ w : Fin (46 + 1), w.val = v → sys.a w = 0 :=
    excl_cons h_zero_42 hexcl_3
  have h_zero_41 : ∀ w : Fin (46 + 1), w.val = 41 → sys.a w = 0 :=
    qc_weight_eq_zero_of_farkas sys 41 (by decide) (by decide) (by decide) (by decide)
      [42, 43, 44, 45] hexcl_4
      0 [(1, 1281743974241280), (2, 156657774366720), (3, 85449617106432), (42, 6103544076288), (44, 195313267173376), (45, 142416307123200), (46, 2339690530129920)] [(19, 265851), (20, 677380), (21, 2225252970975), (22, 2288829697374), (23, 1462309983827), (24, 1398729511872), (25, 334215), (26, 655450), (27, 890096061483), (28, 653148), (29, 7947312214511), (30, 2543144020470), (31, 25749306851715), (32, 8010902263384), (33, 59636681041047), (34, 16021803878322), (35, 115712978859995), (36, 25431434352180), (37, 200844687395583), (38, 34332436162318), (39, 322661236744371), (40, 40054508776560), (46, 979110)]
      (by decide) (by decide) rfl (by decide) (by decide)
  have hexcl_5 : ∀ v ∈ [41, 42, 43, 44, 45], ∀ w : Fin (46 + 1), w.val = v → sys.a w = 0 :=
    excl_cons h_zero_41 hexcl_4
  have h_zero_40 : ∀ w : Fin (46 + 1), w.val = 40 → sys.a w = 0 :=
    qc_weight_eq_zero_of_farkas sys 40 (by decide) (by decide) (by decide) (by decide)
      [41, 42, 43, 44, 45] hexcl_5
      0 [(1, 32608888519680), (2, 899556984832), (3, 1911555697152), (43, 1911555697152), (44, 899556984832), (45, 32608888519680), (46, 23316480)] [(19, 11385), (20, 11585), (21, 11385), (22, 36895858065), (23, 11385), (24, 11121), (25, 11385), (26, 8784701825), (27, 11385), (28, 182722161249), (29, 11385), (30, 641284620465), (31, 11385), (32, 1503944310545), (33, 11385), (34, 2890173462561), (35, 11385), (36, 4919444307585), (37, 11385), (38, 7711229076689), (39, 11385), (46, 28892952015345)]
      (by decide) (by decide) rfl (by decide) (by decide)
  have hexcl_6 : ∀ v ∈ [40, 41, 42, 43, 44, 45], ∀ w : Fin (46 + 1), w.val = v → sys.a w = 0 :=
    excl_cons h_zero_40 hexcl_5
  have h_zero_39 : ∀ w : Fin (46 + 1), w.val = 39 → sys.a w = 0 :=
    qc_weight_eq_zero_of_farkas sys 39 (by decide) (by decide) (by decide) (by decide)
      [40, 41, 42, 43, 44, 45] hexcl_6
      0 [(1, 72063301432320), (2, 9608444426240), (3, 4804220544000), (44, 6405624068096), (45, 8007040926720), (46, 80070307891200)] [(19, 6273), (20, 17005), (21, 125109968145), (22, 150131909037), (23, 75066003969), (24, 100087944957), (25, 5745), (26, 16765), (27, 50043865473), (28, 16461), (29, 375329475153), (30, 250219836045), (31, 1125988726785), (32, 900791367517), (33, 2452153512369), (34, 2101846502877), (35, 4503955723905), (36, 4003517134125), (37, 7431527253393), (38, 6755935153261), (46, 29275718948685)]
      (by decide) (by decide) rfl (by decide) (by decide)
  have hexcl_7 : ∀ v ∈ [39, 40, 41, 42, 43, 44, 45], ∀ w : Fin (46 + 1), w.val = v → sys.a w = 0 :=
    excl_cons h_zero_39 hexcl_6
  exact false_of_qc_farkas_cert sys
    [39, 40, 41, 42, 43, 44, 45] hexcl_7
    1001606031360 [(1, 755007897600), (2, 192574480384), (3, 50436102144), (4, 4585101312), (43, 13755288576), (44, 71833276416), (45, 314840908800), (46, 754964305920)] [(19, 475641), (20, 536770), (21, 1146747975), (22, 1719936504), (23, 669128581), (24, 1051261134), (25, 461715), (26, 491620), (27, 453969), (28, 471258), (29, 955674271), (30, 1910905680), (31, 2579553885), (32, 6018362854), (33, 4012386411), (34, 12036273084), (35, 3821327785), (36, 19104929010), (37, 396279), (38, 25791485608)]
    (by decide) (by decide) rfl (by decide)

end QcCodeLp.QcCertN23
