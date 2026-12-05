module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Fox, Sammy Luo, Huy Tuan Pham, Yunkun
   Zhou, "Small subsets with large sumset: Beyond the Cauchy–Davenport bound", arXiv:2210.07196,
   https://arxiv.org/abs/2210.07196, DOI: https://doi.org/10.1017/s0963548324000014. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_07196.Defs
public import PaperLib.Combinatorics.Additive.HarperIsoperimetry
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Saturating Sumset Construction over `𝔽_2^n`

This module formalizes the Boolean hypercube part of Section 6 (,
lines 608–673) of Jacob Fox, Sammy Luo, Huy Tuan Pham, and Yunkun Zhou, *Small subsets with large
sumset: Beyond the Cauchy–Davenport bound* (`arXiv:2210.07196`):

1. `card_hammingAnnulus_hadamard_ge_le` (Claim 6.2, line 623): for `x : Fin m → ZMod 2` (`1 ≤ m`)
   with `|x|_1 ≤ θ * √m` and `θ / 4 < δ < θ / 3`, at most `2 ^ (m - c * θ * √m)` vectors
   `y : Fin m → ZMod 2` in the Hamming annulus `m / 2 - δ * √m ≤ |y|_1 ≤ m / 2` satisfy
   `|x ⊗ y|_1 ≥ (θ - δ) * √m`.
2. `exists_non_saturating_zmod_two_vec` (Theorem 1.8 / Theorem 6.1 over `𝔽_2^n`, lines 616–673):
   for every `ν > 0`, there exist `lam > 1`, `ε > 0`, and `c₀ > 0` such that for every `s : ℕ` and
   sufficiently large `n`, there exists a dense subset `A ⊆ (Fin n → ZMod 2)` (`#A ≥ c₀ * 2 ^ n`)
   with bounded doubling `#(A + A) ≤ lam * #A` such that every `A' ⊆ A` with
   `#A' ≥ (1 - ε) * #A` and every `A_s ⊆ A` with `#A_s ≤ s` satisfy
   `#(A' + A_s) ≤ ν * #(A' + A)`.

## Main declarations

* `Papers.arxiv_2210_07196.card_hammingAnnulus_hadamard_ge_le`
* `Papers.arxiv_2210_07196.exists_non_saturating_zmod_two_vec`

## Source correspondence

From `main.tex` (`arXiv:2210.07196`, Section 6, lines 608–673):
* Claim 6.2 (line 623): `card_hammingAnnulus_hadamard_ge_le`.
* Theorem 1.8 / Theorem 6.1 over `𝔽_2^n` (lines 134, 610, 616–673):
  `exists_non_saturating_zmod_two_vec`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Finset Pointwise

namespace Papers.arxiv_2210_07196

/-! ### Private Real, Binomial, and Hypercube Helpers -/

section Helpers

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  rw [Real.log_le_iff_le_exp (by positivity)]
  linarith [Real.add_one_le_exp (1 : ℝ)]

/-- Upper bound `exp (-x) ≤ 2 ^ (-x)` for `x ≥ 0`. -/
lemma exp_neg_le_two_rpow_neg {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ (2 : ℝ) ^ (-x) := by
  rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 2)]
  refine Real.exp_le_exp.mpr ?_
  have hlog : Real.log 2 * x ≤ 1 * x := mul_le_mul_of_nonneg_right log_two_le_one hx
  linarith

private lemma two_pow_mul_two_rpow_eq {m : ℕ} {x : ℝ} :
    (2 : ℝ) ^ m * (2 : ℝ) ^ x = (2 : ℝ) ^ ((m : ℝ) + x) := by
  rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_add (by positivity : (0 : ℝ) < 2)]

private lemma hammingWeight_hadamardProd_eq {m : ℕ} (x y : Fin m → ZMod 2) :
    ZMod.hammingWeight (hadamardProd x y) =
      #(ZMod.supportEquivFinset m x ∩ ZMod.supportEquivFinset m y) := by
  rw [ZMod.hammingWeight_def]
  congr 1
  ext i
  simp only [hadamardProd_apply, Finset.mem_inter, ZMod.mem_supportEquivFinset_iff]
  rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) (x i) with hx | hx <;>
    rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) (y i) with hy | hy <;>
    simp [hx, hy]

private lemma card_finset_inter_ge_of_lt {m : ℕ} (S : Finset (Fin m)) {r : ℕ} (hr : #S < r) :
    #(Finset.univ.filter fun T : Finset (Fin m) ↦ r ≤ #(S ∩ T)) = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro T _ hle
  have hsub : #(S ∩ T) ≤ #S := Finset.card_le_card Finset.inter_subset_left
  omega

private lemma card_finset_inter_ge_of_le {m : ℕ} (S : Finset (Fin m)) {r : ℕ} (hr : r ≤ #S) :
    #(Finset.univ.filter fun T : Finset (Fin m) ↦ r ≤ #(S ∩ T)) =
      2 ^ (m - #S) * ∑ k ∈ Finset.range (#S - r + 1), (#S).choose k := by
  have hbij : #(Finset.univ.filter fun T : Finset (Fin m) ↦ r ≤ #(S ∩ T)) =
      #((S.powerset.filter fun U ↦ r ≤ #U) ×ˢ (Finset.univ \ S).powerset) := by
    refine Finset.card_nbij' (fun T ↦ (S ∩ T, T \ S)) (fun p ↦ p.1 ∪ p.2) ?_ ?_ ?_ ?_
    · intro T hT
      rw [Finset.mem_coe, Finset.mem_filter] at hT
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_powerset,
        Finset.mem_powerset]
      refine ⟨⟨Finset.inter_subset_left, hT.2⟩, fun i hi ↦ ?_⟩
      rw [Finset.mem_sdiff] at hi ⊢
      exact ⟨Finset.mem_univ i, hi.2⟩
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_powerset,
        Finset.mem_powerset] at hp
      rw [Finset.mem_coe, Finset.mem_filter]
      have hinter : S ∩ (p.1 ∪ p.2) = p.1 := by
        ext i
        simp only [Finset.mem_inter, Finset.mem_union]
        refine ⟨fun ⟨hiS, hip⟩ ↦ hip.elim id fun hi2 ↦ ?_, fun hi1 ↦ ⟨hp.1.1 hi1, Or.inl hi1⟩⟩
        exact ((Finset.mem_sdiff.mp (hp.2 hi2)).2 hiS).elim
      exact ⟨Finset.mem_univ _, hinter ▸ hp.1.2⟩
    · intro T _
      ext i
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      by_cases hi : i ∈ S <;> simp [hi]
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_powerset,
        Finset.mem_powerset] at hp
      ext i <;> simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
      · refine ⟨fun ⟨hiS, hip⟩ ↦ hip.elim id fun hi2 ↦ ?_, fun hi1 ↦ ⟨hp.1.1 hi1, Or.inl hi1⟩⟩
        exact ((Finset.mem_sdiff.mp (hp.2 hi2)).2 hiS).elim
      · refine ⟨fun ⟨hip, hiS⟩ ↦ hip.elim (fun hi1 ↦ (hiS (hp.1.1 hi1)).elim) id,
          fun hi2 ↦ ⟨Or.inr hi2, (Finset.mem_sdiff.mp (hp.2 hi2)).2⟩⟩
  rw [hbij, Finset.card_product, Finset.card_powerset,
    Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin,
    mul_comm]
  congr 1
  have hbiUnion : S.powerset.filter (fun U ↦ r ≤ #U) =
      (Finset.Icc r #S).biUnion fun j ↦ S.powersetCard j := by
    ext U
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_Icc,
      Finset.mem_powersetCard]
    exact ⟨fun ⟨hUS, hUr⟩ ↦ ⟨#U, ⟨hUr, Finset.card_le_card hUS⟩, hUS, rfl⟩,
      fun ⟨j, ⟨hjr, _⟩, hUS, hUj⟩ ↦ ⟨hUS, hUj ▸ hjr⟩⟩
  rw [hbiUnion, Finset.card_biUnion]
  · calc ∑ j ∈ Finset.Icc r #S, #(S.powersetCard j)
        = ∑ j ∈ Finset.Icc r #S, (#S).choose (#S - j) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [Finset.card_powersetCard, Nat.choose_symm (Finset.mem_Icc.mp hj).2]
      _ = ∑ k ∈ Finset.range (#S - r + 1), (#S).choose k := by
            refine Finset.sum_nbij' (fun j ↦ #S - j) (fun k ↦ #S - k) ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
            · intro j hj
              rw [Finset.mem_Icc] at hj
              rw [Finset.mem_range]; omega
            · intro k hk
              rw [Finset.mem_range] at hk
              rw [Finset.mem_Icc]; omega
            · intro j hj
              rw [Finset.mem_Icc] at hj; omega
            · intro k hk
              rw [Finset.mem_range] at hk; omega
  · intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun U hUi hUj ↦
      hij ((Finset.mem_powersetCard.mp hUi).2.symm.trans (Finset.mem_powersetCard.mp hUj).2)

private lemma two_pow_le_twentyfour_sqrt_choose_half {m : ℕ} (hm : 36 ≤ m) :
    (2 : ℝ) ^ m ≤ 24 * Real.sqrt m * (m.choose (m / 2) : ℝ) := by
  have hm_pos : 0 < m := by omega
  have hm_real : (36 : ℝ) ≤ m := by exact_mod_cast hm
  have hsq : (Real.sqrt m) ^ 2 = m := Real.sq_sqrt (Nat.cast_nonneg m)
  have hnn : 0 ≤ Real.sqrt m := Real.sqrt_nonneg m
  have hsqrt_ge : 6 ≤ Real.sqrt m := by nlinarith
  have harg_nn : 0 ≤ (m : ℝ) / 2 - 2 * Real.sqrt m := by nlinarith
  let a := ⌊(m : ℝ) / 2 - 2 * Real.sqrt m⌋₊
  let b := m / 2
  have ha_le : (a : ℝ) ≤ (m : ℝ) / 2 - 2 * Real.sqrt m := Nat.floor_le harg_nn
  have ha_gt : (m : ℝ) / 2 - 2 * Real.sqrt m - 1 < a := Nat.sub_one_lt_floor _
  have hb_bounds : 2 * b ≤ m ∧ m ≤ 2 * b + 1 := ⟨Nat.mul_div_le m 2, by omega⟩
  have hb_le : (b : ℝ) ≤ (m : ℝ) / 2 := by
    have h : (2 : ℝ) * b ≤ m := by exact_mod_cast hb_bounds.1
    linarith
  have hb_gt : (m : ℝ) / 2 - 1 < b := by
    have h : (m : ℝ) ≤ 2 * b + 1 := by exact_mod_cast hb_bounds.2
    linarith
  have hab : a < b := Nat.cast_lt.mp (by linarith : (a : ℝ) < b)
  have hhalf : (2 : ℝ) ^ m / 2 ≤ ∑ j ∈ Finset.range (b + 1), (m.choose j : ℝ) := by
    have hsum_symm : 2 ^ m ≤ 2 * ∑ j ∈ Finset.range (b + 1), m.choose j := by
      rw [← Nat.sum_range_choose m,
        ← Finset.sum_range_add_sum_Ico _ (by omega : b + 1 ≤ m + 1), two_mul]
      refine Nat.add_le_add_left ?_ _
      have hinj : Set.InjOn (fun j : ℕ ↦ m - j) ↑(Finset.Ico (b + 1) (m + 1)) := by
        intro j₁ hj₁ j₂ hj₂ h
        rw [Finset.mem_coe, Finset.mem_Ico] at hj₁ hj₂
        dsimp at h; omega
      have hsub :
          (Finset.Ico (b + 1) (m + 1)).image (fun j ↦ m - j) ⊆ Finset.range (b + 1) := by
        intro i hi
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
        rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
      calc ∑ j ∈ Finset.Ico (b + 1) (m + 1), m.choose j
          = ∑ j ∈ Finset.Ico (b + 1) (m + 1), m.choose (m - j) :=
              Finset.sum_congr rfl fun j hj ↦
                (Nat.choose_symm (by rw [Finset.mem_Ico] at hj; omega)).symm
        _ = ∑ i ∈ (Finset.Ico (b + 1) (m + 1)).image (fun j ↦ m - j), m.choose i :=
              (Finset.sum_image hinj).symm
        _ ≤ ∑ i ∈ Finset.range (b + 1), m.choose i := Finset.sum_le_sum_of_subset hsub
    have hnat : (2 ^ m : ℝ) ≤ (2 * ∑ j ∈ Finset.range (b + 1), m.choose j : ℕ) := by
      exact_mod_cast hsum_symm
    push_cast at hnat; linarith
  have htail : ∑ j ∈ Finset.range (a + 1), (m.choose j : ℝ) ≤ (2 : ℝ) ^ m / 3 := by
    have hch := Nat.sum_choose_le_two_pow_mul_exp hm_pos (by positivity : 0 ≤ 2 * Real.sqrt m) ha_le
    have hexp_eq : -(2 * Real.sqrt m) ^ 2 / (2 * (m : ℝ)) = -2 := by
      rw [mul_pow, hsq]; have : (m : ℝ) ≠ 0 := by positivity
      field_simp
    rw [hexp_eq] at hch
    have hexp2 : Real.exp (-2) ≤ 1 / 3 := by
      rw [Real.exp_neg]
      have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      exact ((inv_le_inv₀ (Real.exp_pos 2) (by positivity)).mpr h3).trans_eq (by ring)
    exact (hch.trans (mul_le_mul_of_nonneg_left hexp2 (by positivity))).trans_eq (by ring)
  have hmid : (2 : ℝ) ^ m / 6 ≤ ∑ j ∈ Finset.Ico (a + 1) (b + 1), (m.choose j : ℝ) := by
    have hsplit := Finset.sum_range_add_sum_Ico (fun j ↦ (m.choose j : ℝ))
      (by omega : a + 1 ≤ b + 1)
    linarith
  have hmid_ub : ∑ j ∈ Finset.Ico (a + 1) (b + 1), (m.choose j : ℝ) ≤
      4 * Real.sqrt m * (m.choose b : ℝ) := by
    calc ∑ j ∈ Finset.Ico (a + 1) (b + 1), (m.choose j : ℝ)
        ≤ ∑ _j ∈ Finset.Ico (a + 1) (b + 1), (m.choose b : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ by exact_mod_cast Nat.choose_le_middle j m
      _ = ((b - a : ℕ) : ℝ) * (m.choose b : ℝ) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; congr 2; omega
      _ ≤ 4 * Real.sqrt m * (m.choose b : ℝ) := by
          gcongr; rw [Nat.cast_sub hab.le]; linarith
  linarith

private lemma choose_mono_half {m j₁ j₂ : ℕ} (hj₁₂ : j₁ ≤ j₂) (hj₂ : j₂ ≤ m / 2) :
    m.choose j₁ ≤ m.choose j₂ := by
  refine Nat.le_induction (fun _ ↦ le_rfl) (fun r hr ih ↦ ?_) j₂ hj₁₂ hj₂
  intro hr1
  have hr_half : r ≤ m / 2 := Nat.le_trans (Nat.le_succ r) hr1
  have hle : m.choose r * (r + 1) ≤ m.choose (r + 1) * (r + 1) := by
    rw [Nat.choose_succ_right_eq m r]
    exact Nat.mul_le_mul_left _ (by omega : r + 1 ≤ m - r)
  exact (ih hr_half).trans (Nat.le_of_mul_le_mul_right hle (Nat.succ_pos r))

/-- Constant-fraction lower bound on the central binomial slice
`⌊m/2 - (θ + 1)√m⌋ < j ≤ ⌊m/2 - θ√m⌋` for sufficiently large `m`. -/
lemma exists_gap_sum_choose {θ : ℝ} (hθ : 0 ≤ θ) :
    ∃ c > (0 : ℝ), ∃ M₀ : ℕ, ∀ m ≥ M₀,
      c * (2 : ℝ) ^ m ≤
        ∑ j ∈ Finset.Ioc ⌊(m : ℝ) / 2 - (θ + 1) * Real.sqrt m⌋₊
          ⌊(m : ℝ) / 2 - θ * Real.sqrt m⌋₊, (m.choose j : ℝ) := by
  refine ⟨Real.exp (-12 * (θ + 2) * (θ + 3)) / 48, by positivity,
    ⌈(4 * (θ + 2)) ^ 2⌉₊ + 36, fun m hm ↦ ?_⟩
  have hm36 : 36 ≤ m := by omega
  have hm36_real : (36 : ℝ) ≤ m := by exact_mod_cast hm36
  have hm_pos : (0 : ℝ) < m := by positivity
  have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have hsqrt_sq : (Real.sqrt m) ^ 2 = m := Real.sq_sqrt (Nat.cast_nonneg m)
  have hsqrt_ge6 : 6 ≤ Real.sqrt m := by nlinarith
  have hB_sq : (4 * (θ + 2)) ^ 2 ≤ (m : ℝ) := by
    have h1 : (⌈(4 * (θ + 2)) ^ 2⌉₊ : ℝ) ≤ m := by
      exact_mod_cast (by omega : ⌈(4 * (θ + 2)) ^ 2⌉₊ ≤ m)
    exact (Nat.le_ceil _).trans h1
  have hB_le : 4 * (θ + 2) * Real.sqrt m ≤ m := by
    have hprod : ((m : ℝ) + 4 * (θ + 2) * Real.sqrt m) *
        ((m : ℝ) - 4 * (θ + 2) * Real.sqrt m) = (m : ℝ) * ((m : ℝ) - (4 * (θ + 2)) ^ 2) :=
      calc ((m : ℝ) + 4 * (θ + 2) * Real.sqrt m) * ((m : ℝ) - 4 * (θ + 2) * Real.sqrt m)
          = (m : ℝ) ^ 2 - (4 * (θ + 2)) ^ 2 * (Real.sqrt m) ^ 2 := by ring
        _ = (m : ℝ) * ((m : ℝ) - (4 * (θ + 2)) ^ 2) := by rw [hsqrt_sq]; ring
    have hsum_pos : 0 < (m : ℝ) + 4 * (θ + 2) * Real.sqrt m := by positivity
    nlinarith
  let k₀ := ⌊(m : ℝ) / 2 - θ * Real.sqrt m⌋₊
  let k₁ := ⌊(m : ℝ) / 2 - (θ + 1) * Real.sqrt m⌋₊
  let b := m / 2
  have hk₁_arg_nn : 0 ≤ (m : ℝ) / 2 - (θ + 1) * Real.sqrt m := by linarith
  have hk₀_arg_nn : 0 ≤ (m : ℝ) / 2 - θ * Real.sqrt m := by nlinarith
  have hk₁_le : (k₁ : ℝ) ≤ (m : ℝ) / 2 - (θ + 1) * Real.sqrt m := Nat.floor_le hk₁_arg_nn
  have hk₁_gt : (m : ℝ) / 2 - (θ + 1) * Real.sqrt m - 1 < k₁ := Nat.sub_one_lt_floor _
  have hk₀_gt : (m : ℝ) / 2 - θ * Real.sqrt m - 1 < k₀ := Nat.sub_one_lt_floor _
  have hk₀_le : (k₀ : ℝ) ≤ (m : ℝ) / 2 - θ * Real.sqrt m := Nat.floor_le hk₀_arg_nn
  have hb_le : (b : ℝ) ≤ (m : ℝ) / 2 := by
    have h : (2 : ℝ) * b ≤ m := by exact_mod_cast Nat.mul_div_le m 2
    linarith
  have hk₁_le_k₀ : k₁ ≤ k₀ := Nat.cast_le.mp (by nlinarith : (k₁ : ℝ) ≤ k₀)
  have hk₀_le_b : k₀ ≤ b := by
    have h2nat : 2 * k₀ ≤ m := by exact_mod_cast (by nlinarith : (2 * k₀ : ℝ) ≤ m)
    omega
  have hk₁_le_b : k₁ ≤ b := hk₁_le_k₀.trans hk₀_le_b
  let α : ℝ := 12 * (θ + 2) / Real.sqrt m
  have hstep : ∀ d : ℕ, k₁ + d ≤ b →
      (m.choose (k₁ + d) : ℝ) ≤ (m.choose k₁ : ℝ) * Real.exp ((d : ℝ) * α) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      set r := k₁ + d
      have hr_lt_m : r ≤ m := by omega
      have hrat_eq : (m.choose (r + 1) : ℝ) * ((r : ℝ) + 1) =
          (m.choose r : ℝ) * ((m : ℝ) - r) := by
        have hcast : ((m.choose (r + 1) * (r + 1) : ℕ) : ℝ) = ((m.choose r * (m - r) : ℕ) : ℝ) :=
          congrArg Nat.cast (Nat.choose_succ_right_eq m r)
        simpa [Nat.cast_sub hr_lt_m] using hcast
      have hr_ge : (k₁ : ℝ) ≤ r := by exact_mod_cast Nat.le_add_right k₁ d
      have hr1_gt : (m : ℝ) / 4 < (r : ℝ) + 1 := by linarith
      have hr1_pos : 0 < (r : ℝ) + 1 := by linarith
      have hnum_le : (m : ℝ) - 2 * r - 1 ≤ 3 * (θ + 2) * Real.sqrt m := by nlinarith
      have hdiv_le : ((m : ℝ) - r) / ((r : ℝ) + 1) ≤ Real.exp α := by
        have hdecomp : ((m : ℝ) - r) / ((r : ℝ) + 1) =
            1 + ((m : ℝ) - 2 * r - 1) / ((r : ℝ) + 1) := by field_simp; ring
        have hfrac : ((m : ℝ) - 2 * r - 1) / ((r : ℝ) + 1) ≤ α :=
          calc ((m : ℝ) - 2 * r - 1) / ((r : ℝ) + 1)
              ≤ (3 * (θ + 2) * Real.sqrt m) / ((r : ℝ) + 1) := by gcongr
            _ ≤ (3 * (θ + 2) * Real.sqrt m) / ((m : ℝ) / 4) := by gcongr
            _ = α := by
                dsimp [α]
                rw [div_eq_div_iff (by positivity) hsqrt_pos.ne']
                nlinarith [hsqrt_sq]
        rw [hdecomp]
        exact (add_le_add_right hfrac 1).trans ((add_comm _ _).trans_le (Real.add_one_le_exp α))
      have hchoose_step : (m.choose (r + 1) : ℝ) ≤ (m.choose r : ℝ) * Real.exp α := by
        rw [show (m.choose (r + 1) : ℝ) = (m.choose r : ℝ) * (((m : ℝ) - r) / ((r : ℝ) + 1)) by
          rw [← mul_div_assoc, ← hrat_eq, mul_div_cancel_right₀ _ hr1_pos.ne']]
        gcongr
      calc (m.choose (k₁ + (d + 1)) : ℝ)
          ≤ (m.choose r : ℝ) * Real.exp α := hchoose_step
        _ ≤ ((m.choose k₁ : ℝ) * Real.exp ((d : ℝ) * α)) * Real.exp α := by
              gcongr; exact ih (by omega)
        _ = (m.choose k₁ : ℝ) * Real.exp (((d + 1 : ℕ) : ℝ) * α) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
  have hb_le_k₁ : (m.choose b : ℝ) ≤
      (m.choose k₁ : ℝ) * Real.exp (12 * (θ + 2) * (θ + 3)) := by
    have hd := hstep (b - k₁) (by omega)
    rw [Nat.add_sub_of_le hk₁_le_b] at hd
    refine hd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _))
    have hdiff_le : ((b - k₁ : ℕ) : ℝ) ≤ (θ + 3) * Real.sqrt m := by
      rw [Nat.cast_sub hk₁_le_b]; nlinarith
    calc ((b - k₁ : ℕ) : ℝ) * α
        ≤ ((θ + 3) * Real.sqrt m) * α :=
          mul_le_mul_of_nonneg_right hdiff_le (by positivity : 0 ≤ α)
      _ = 12 * (θ + 2) * (θ + 3) := by dsimp [α]; field_simp
  have hk₁_lb : Real.exp (-12 * (θ + 2) * (θ + 3)) * (m.choose b : ℝ) ≤ (m.choose k₁ : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hb_le_k₁
      (Real.exp_pos (-12 * (θ + 2) * (θ + 3))).le
    rwa [mul_left_comm, ← Real.exp_add,
      show -12 * (θ + 2) * (θ + 3) + 12 * (θ + 2) * (θ + 3) = 0 by ring,
      Real.exp_zero, mul_one] at hmul
  have hcard_Ioc : Real.sqrt m / 2 ≤ ((#(Finset.Ioc k₁ k₀) : ℕ) : ℝ) := by
    rw [Nat.card_Ioc, Nat.cast_sub hk₁_le_k₀]; linarith
  calc (Real.exp (-12 * (θ + 2) * (θ + 3)) / 48) * (2 : ℝ) ^ m
      ≤ (Real.exp (-12 * (θ + 2) * (θ + 3)) / 48) * (24 * Real.sqrt m * (m.choose b : ℝ)) := by
          gcongr; exact two_pow_le_twentyfour_sqrt_choose_half hm36
    _ = (Real.sqrt m / 2) * (Real.exp (-12 * (θ + 2) * (θ + 3)) * (m.choose b : ℝ)) := by ring
    _ ≤ ((#(Finset.Ioc k₁ k₀) : ℕ) : ℝ) * (m.choose k₁ : ℝ) := by gcongr
    _ = ∑ _j ∈ Finset.Ioc k₁ k₀, (m.choose k₁ : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ Finset.Ioc k₁ k₀, (m.choose j : ℝ) :=
          Finset.sum_le_sum fun j hj ↦ by
            rw [Finset.mem_Ioc] at hj
            exact_mod_cast choose_mono_half hj.1.le (hj.2.trans hk₀_le_b)

/-- Canonical additive coordinate splitting
`(Fin (q + m) → ZMod 2) ≃+ (Fin q → ZMod 2) × (Fin m → ZMod 2)`. -/
private def splitZModTwoEquiv (q m : ℕ) :
    (Fin (q + m) → ZMod 2) ≃+ (Fin q → ZMod 2) × (Fin m → ZMod 2) where
  toFun x := (fun i ↦ x (finSumFinEquiv (Sum.inl i)), fun j ↦ x (finSumFinEquiv (Sum.inr j)))
  invFun p k := Sum.elim p.1 p.2 (finSumFinEquiv.symm k)
  left_inv x := by
    ext k
    obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k <;> simp
  right_inv p := by
    ext i <;> simp
  map_add' x y := by
    ext i <;> simp

end Helpers

/-! ### Claim 6.2: Chernoff Hadamard-Product Bound on the Boolean Hypercube -/

/-- **Chernoff Hadamard-Product Upper Bound** (Claim 6.2 in `arXiv:2210.07196`): for `1 ≤ m`,
`0 < θ`, `θ / 4 < δ < θ / 3`, and any `x : Fin m → ZMod 2` with `|x|_1 ≤ θ * √m`, the number of
`y : Fin m → ZMod 2` in the Hamming annulus `m / 2 - δ * √m ≤ |y|_1 ≤ m / 2` satisfying
`|x ⊗ y|_1 ≥ (θ - δ) * √m` is at most `2 ^ (m - c * θ * √m)` for an absolute constant
`c > 0`. -/
theorem card_hammingAnnulus_hadamard_ge_le :
    ∃ c > (0 : ℝ), ∀ {m : ℕ}, 1 ≤ m → ∀ {θ δ : ℝ}, 0 < θ → θ / 4 < δ → δ < θ / 3 →
      ∀ (x : Fin m → ZMod 2), (ZMod.hammingWeight x : ℝ) ≤ θ * Real.sqrt m →
        (#(Finset.univ.filter fun y : Fin m → ZMod 2 ↦
            (m : ℝ) / 2 - δ * Real.sqrt m ≤ (ZMod.hammingWeight y : ℝ) ∧
            (ZMod.hammingWeight y : ℝ) ≤ (m : ℝ) / 2 ∧
            (θ - δ) * Real.sqrt m ≤ (ZMod.hammingWeight (hadamardProd x y) : ℝ)) : ℝ) ≤
          (2 : ℝ) ^ ((m : ℝ) - c * θ * Real.sqrt m) := by
  refine ⟨1 / 72, by positivity, fun {m} hm {θ δ} hθ hδ_lo hδ_hi x hx ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have hsqrt_sq : (Real.sqrt m) ^ 2 = m := Real.sq_sqrt (Nat.cast_nonneg m)
  let r : ℕ := ⌈(θ - δ) * Real.sqrt m⌉₊
  have hr_pos : 1 ≤ r := Nat.one_le_ceil_iff.mpr (by nlinarith)
  let S : Finset (Fin m) := ZMod.supportEquivFinset m x
  have hSw : #S = ZMod.hammingWeight x := ZMod.card_supportEquivFinset x
  have hcard_le :
      #(Finset.univ.filter fun y : Fin m → ZMod 2 ↦
          (m : ℝ) / 2 - δ * Real.sqrt m ≤ (ZMod.hammingWeight y : ℝ) ∧
          (ZMod.hammingWeight y : ℝ) ≤ (m : ℝ) / 2 ∧
          (θ - δ) * Real.sqrt m ≤ (ZMod.hammingWeight (hadamardProd x y) : ℝ)) ≤
        #(Finset.univ.filter fun T : Finset (Fin m) ↦ r ≤ #(S ∩ T)) := by
    calc #(Finset.univ.filter fun y : Fin m → ZMod 2 ↦
            (m : ℝ) / 2 - δ * Real.sqrt m ≤ (ZMod.hammingWeight y : ℝ) ∧
            (ZMod.hammingWeight y : ℝ) ≤ (m : ℝ) / 2 ∧
            (θ - δ) * Real.sqrt m ≤ (ZMod.hammingWeight (hadamardProd x y) : ℝ))
        ≤ #(Finset.univ.filter fun y : Fin m → ZMod 2 ↦
            r ≤ ZMod.hammingWeight (hadamardProd x y)) := by
              refine Finset.card_le_card fun y hy ↦ ?_
              rw [Finset.mem_filter] at hy ⊢
              exact ⟨Finset.mem_univ _, Nat.ceil_le.mpr hy.2.2.2⟩
      _ = #(Finset.univ.filter fun T : Finset (Fin m) ↦ r ≤ #(S ∩ T)) := by
              refine Finset.card_nbij' (ZMod.supportEquivFinset m) (ZMod.supportEquivFinset m).symm
                ?_ ?_ (fun y _ ↦ (ZMod.supportEquivFinset m).symm_apply_apply y)
                (fun T _ ↦ (ZMod.supportEquivFinset m).apply_symm_apply T)
              · intro y hy
                rw [Finset.mem_coe, Finset.mem_filter] at hy ⊢
                refine ⟨Finset.mem_univ _, ?_⟩
                rw [← hammingWeight_hadamardProd_eq]
                exact hy.2
              · intro T hT
                rw [Finset.mem_coe, Finset.mem_filter] at hT ⊢
                refine ⟨Finset.mem_univ _, ?_⟩
                rw [hammingWeight_hadamardProd_eq, Equiv.apply_symm_apply]
                exact hT.2
  by_cases hwr : #S < r
  · rw [card_finset_inter_ge_of_lt S hwr] at hcard_le
    have hzero : #(Finset.univ.filter fun y : Fin m → ZMod 2 ↦
        (m : ℝ) / 2 - δ * Real.sqrt m ≤ (ZMod.hammingWeight y : ℝ) ∧
        (ZMod.hammingWeight y : ℝ) ≤ (m : ℝ) / 2 ∧
        (θ - δ) * Real.sqrt m ≤ (ZMod.hammingWeight (hadamardProd x y) : ℝ)) = 0 :=
      Nat.eq_zero_of_le_zero hcard_le
    rw [hzero, Nat.cast_zero]
    positivity
  · push Not at hwr
    rw [card_finset_inter_ge_of_le S hwr] at hcard_le
    have hw_pos : 0 < #S := by omega
    have hw_le_m : #S ≤ m := by rw [hSw]; exact ZMod.hammingWeight_le x
    have hw_real_le : (#S : ℝ) ≤ θ * Real.sqrt m := by rwa [hSw]
    have hr_le_real : (θ - δ) * Real.sqrt m ≤ (r : ℝ) := Nat.le_ceil _
    let t : ℝ := (θ / 6) * Real.sqrt m
    have ht_nn : 0 ≤ t := by positivity
    have hk_le : ((#S - r : ℕ) : ℝ) ≤ (#S : ℝ) / 2 - t := by
      rw [Nat.cast_sub hwr]
      dsimp [t]
      nlinarith
    have htail := Nat.sum_choose_le_two_pow_mul_exp hw_pos ht_nn hk_le
    have hexp_le : -t ^ 2 / (2 * (#S : ℝ)) ≤ -((1 / 72 : ℝ) * θ * Real.sqrt m) := by
      have hw_real_pos : (0 : ℝ) < #S := Nat.cast_pos.mpr hw_pos
      have hnum : ((1 / 72 : ℝ) * θ * Real.sqrt m) * (2 * (#S : ℝ)) ≤ t ^ 2 := by
        dsimp [t]
        calc ((1 / 72 : ℝ) * θ * Real.sqrt m) * (2 * (#S : ℝ))
            ≤ ((1 / 72 : ℝ) * θ * Real.sqrt m) * (2 * (θ * Real.sqrt m)) := by gcongr
          _ = ((θ / 6) * Real.sqrt m) ^ 2 := by ring
      rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
      exact hnum
    have hnat_real : ((2 ^ (m - #S) * ∑ k ∈ Finset.range (#S - r + 1), (#S).choose k : ℕ) : ℝ) ≤
        (2 : ℝ) ^ ((m : ℝ) - (1 / 72 : ℝ) * θ * Real.sqrt m) := by
      push_cast
      calc (2 : ℝ) ^ (m - #S) * ∑ k ∈ Finset.range (#S - r + 1), ((#S).choose k : ℝ)
          ≤ (2 : ℝ) ^ (m - #S) * ((2 : ℝ) ^ #S * Real.exp (-t ^ 2 / (2 * (#S : ℝ)))) := by
              gcongr
        _ = ((2 : ℝ) ^ (m - #S) * (2 : ℝ) ^ #S) * Real.exp (-t ^ 2 / (2 * (#S : ℝ))) := by ring
        _ = (2 : ℝ) ^ m * Real.exp (-t ^ 2 / (2 * (#S : ℝ))) := by
              rw [← pow_add, Nat.sub_add_cancel hw_le_m]
        _ ≤ (2 : ℝ) ^ m * Real.exp (-((1 / 72 : ℝ) * θ * Real.sqrt m)) := by
              gcongr
        _ ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ (-((1 / 72 : ℝ) * θ * Real.sqrt m)) := by
              gcongr
              exact exp_neg_le_two_rpow_neg (by positivity)
        _ = (2 : ℝ) ^ ((m : ℝ) - (1 / 72 : ℝ) * θ * Real.sqrt m) := by
              rw [two_pow_mul_two_rpow_eq, sub_eq_add_neg]
    exact (Nat.cast_le.mpr hcard_le).trans hnat_real

/-! ### Private Product-Cube Construction and Sumset Analysis -/

section ProductCube

private noncomputable def boolProductSet (q m : ℕ) (θ : ℝ) :
    Finset ((Fin q → ZMod 2) × (Fin m → ZMod 2)) :=
  ({(0 : Fin q → ZMod 2)} ×ˢ ZMod.hammingBall m ⌊(m : ℝ) / 2 - θ * Real.sqrt m⌋₊) ∪
    ((Finset.univ.erase (0 : Fin q → ZMod 2)) ×ˢ ZMod.hammingBall m ⌊θ * Real.sqrt m⌋₊)

private lemma boolProductSet_nonempty (q m : ℕ) (θ : ℝ) :
    (boolProductSet q m θ).Nonempty := by
  refine ⟨(0, 0), Finset.mem_union_left _ (Finset.mem_product.mpr ?_)⟩
  exact ⟨Finset.mem_singleton_self _, ZMod.zero_mem_hammingBall _ _⟩

private lemma boolProductSet_card_lb {q m : ℕ} {θ c_A : ℝ}
    (hA : c_A * (2 : ℝ) ^ m ≤
      ∑ j ∈ Finset.range (⌊(m : ℝ) / 2 - θ * Real.sqrt m⌋₊ + 1), (m.choose j : ℝ)) :
    (c_A / (2 : ℝ) ^ q) * (2 : ℝ) ^ (q + m) ≤ (#(boolProductSet q m θ) : ℝ) := by
  have hsub : ZMod.hammingBall m ⌊(m : ℝ) / 2 - θ * Real.sqrt m⌋₊ ⊆
      (boolProductSet q m θ).image Prod.snd := by
    intro x₂ hx₂
    exact Finset.mem_image.mpr ⟨(0, x₂), Finset.mem_union_left _
      (Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, hx₂⟩), rfl⟩
  have hcard1 : #(ZMod.hammingBall m ⌊(m : ℝ) / 2 - θ * Real.sqrt m⌋₊) ≤
      #(boolProductSet q m θ) :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  have hcard_real : (#(ZMod.hammingBall m ⌊(m : ℝ) / 2 - θ * Real.sqrt m⌋₊) : ℝ) ≤
      (#(boolProductSet q m θ) : ℝ) := by exact_mod_cast hcard1
  rw [ZMod.card_hammingBall, Nat.cast_sum] at hcard_real
  calc (c_A / (2 : ℝ) ^ q) * (2 : ℝ) ^ (q + m)
      = c_A * (2 : ℝ) ^ m := by
          rw [pow_add]; field_simp
    _ ≤ ∑ j ∈ Finset.range (⌊(m : ℝ) / 2 - θ * Real.sqrt m⌋₊ + 1), (m.choose j : ℝ) := hA
    _ ≤ (#(boolProductSet q m θ) : ℝ) := hcard_real

private lemma boolProductSet_doubling {q m : ℕ} {θ c₀ lam : ℝ} (hc₀ : 0 < c₀)
    (hlam : 1 / c₀ + 1 ≤ lam)
    (hlb : c₀ * (2 : ℝ) ^ (q + m) ≤ (#(boolProductSet q m θ) : ℝ)) :
    (#(boolProductSet q m θ + boolProductSet q m θ) : ℝ) ≤
      lam * (#(boolProductSet q m θ) : ℝ) := by
  have hsum_le : (#(boolProductSet q m θ + boolProductSet q m θ) : ℝ) ≤ (2 : ℝ) ^ (q + m) := by
    have hcard_le : #(boolProductSet q m θ + boolProductSet q m θ) ≤
        Fintype.card ((Fin q → ZMod 2) × (Fin m → ZMod 2)) := Finset.card_le_univ _
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, ZMod.card, ← pow_add] at hcard_le
    exact_mod_cast hcard_le
  have h1 : (2 : ℝ) ^ (q + m) ≤ (1 / c₀) * (#(boolProductSet q m θ) : ℝ) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hc₀, mul_comm]
    exact hlb
  have hpos : 0 ≤ (#(boolProductSet q m θ) : ℝ) := Nat.cast_nonneg _
  nlinarith

private lemma hammingWeight_add_hadamard_eq {m : ℕ} (a b : Fin m → ZMod 2) :
    ZMod.hammingWeight a + 2 * ZMod.hammingWeight (hadamardProd b (a + b)) =
      ZMod.hammingWeight (a + b) + ZMod.hammingWeight b := by
  have hcoord : ∀ i : Fin m,
      (if a i = 1 then 1 else 0) + 2 * (if hadamardProd b (a + b) i = 1 then 1 else 0) =
      (if (a + b) i = 1 then 1 else 0) + (if b i = 1 then 1 else 0) := by
    intro i
    simp only [Pi.add_apply, hadamardProd_apply]
    rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) (a i) with ha | ha <;>
      rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) (b i) with hb | hb <;>
      simp [ha, hb]
  simp only [ZMod.hammingWeight_def, Finset.card_filter]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ hcoord i

private lemma boolProductSet_non_saturating {q m s : ℕ} {ν θ δ c_H c_gap c_chern : ℝ}
    (hν : 0 < ν) (hm : 36 ≤ m) (hθ : 1 ≤ θ) (hδ_lo : θ / 4 < δ) (hδ_hi : δ < θ / 3)
    (h16θ : 16 * θ * Real.sqrt m ≤ m)
    (_hc_H : 0 < c_H) (hc_gap : 0 < c_gap) (hc_chern : 0 < c_chern)
    (hc_chern_le : c_chern * θ * Real.sqrt m ≤ (1 / 32 : ℝ) * (m : ℝ))
    (hHarper : c_H * (2 : ℝ) ^ m ≤
      ∑ j ∈ Finset.range (⌊(m : ℝ) / 2 - 2 * Real.sqrt m⌋₊ + 1), (m.choose j : ℝ))
    (hGap : c_gap * (2 : ℝ) ^ m ≤
      ∑ j ∈ Finset.Ioc ⌊(m : ℝ) / 2 - (θ + 1) * Real.sqrt m⌋₊
        ⌊(m : ℝ) / 2 - θ * Real.sqrt m⌋₊, (m.choose j : ℝ))
    (hChern : ∀ (x : Fin m → ZMod 2), (ZMod.hammingWeight x : ℝ) ≤ θ * Real.sqrt m →
      (#(Finset.univ.filter fun y : Fin m → ZMod 2 ↦
          (m : ℝ) / 2 - δ * Real.sqrt m ≤ (ZMod.hammingWeight y : ℝ) ∧
          (ZMod.hammingWeight y : ℝ) ≤ (m : ℝ) / 2 ∧
          (θ - δ) * Real.sqrt m ≤ (ZMod.hammingWeight (hadamardProd x y) : ℝ)) : ℝ) ≤
        (2 : ℝ) ^ ((m : ℝ) - c_chern * θ * Real.sqrt m))
    (hSmall : (1 : ℝ) / (2 : ℝ) ^ q + Real.exp (-δ ^ 2 / 2) +
        2 * (s : ℝ) * (2 : ℝ) ^ (-(c_chern * θ * Real.sqrt m)) ≤ ν * c_H) :
    ∀ A' ⊆ boolProductSet q m θ,
      (1 - c_gap / (2 * (2 : ℝ) ^ q)) * (#(boolProductSet q m θ) : ℝ) ≤ (#A' : ℝ) →
      ∀ A_s ⊆ boolProductSet q m θ, #A_s ≤ s →
        (#(A' + A_s) : ℝ) ≤ ν * (#(A' + boolProductSet q m θ) : ℝ) := by
  intro A' hA'_sub hA'_size A_s hAs_sub hAs_size
  have hm_nat : 0 < m := by omega
  have hm_pos : (0 : ℝ) < m := by positivity
  have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have hsqrt_sq : (Real.sqrt m) ^ 2 = m := Real.sq_sqrt (Nat.cast_nonneg m)
  have hsqrt_ge6 : 6 ≤ Real.sqrt m := by nlinarith
  let rA : ℕ := ⌊(m : ℝ) / 2 - θ * Real.sqrt m⌋₊
  let rA1 : ℕ := ⌊(m : ℝ) / 2 - (θ + 1) * Real.sqrt m⌋₊
  let rB : ℕ := ⌊θ * Real.sqrt m⌋₊
  let rAnn : ℕ := ⌊(m : ℝ) / 2 - δ * Real.sqrt m⌋₊
  let A₀ : Finset (Fin m → ZMod 2) := ZMod.hammingBall m rA
  let B₀ : Finset (Fin m → ZMod 2) := ZMod.hammingBall m rB
  have hB₀_sub_A₀ : B₀ ⊆ A₀ :=
    ZMod.hammingBall_mono (Nat.floor_mono (by nlinarith))
  have hA_ub : (#(boolProductSet q m θ) : ℝ) ≤ (2 : ℝ) ^ (q + m) := by
    have hcard_le : #(boolProductSet q m θ) ≤
        Fintype.card ((Fin q → ZMod 2) × (Fin m → ZMod 2)) := Finset.card_le_univ _
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, ZMod.card, ← pow_add] at hcard_le
    exact_mod_cast hcard_le
  let A'₀ : Finset (Fin m → ZMod 2) := A₀.filter fun x₂ ↦ ((0 : Fin q → ZMod 2), x₂) ∈ A'
  have hA'₀_lb_sum : ∑ j ∈ Finset.range (rA1 + 1), m.choose j ≤ #A'₀ := by
    have hA₀_sdiff : #(A₀ \ A'₀) ≤ #(boolProductSet q m θ \ A') := by
      refine Finset.card_le_card_of_injOn (fun x₂ ↦ ((0 : Fin q → ZMod 2), x₂))
        (fun x₂ hx₂ ↦ ?_) (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)
      rw [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_filter] at hx₂
      rw [Finset.mem_coe, Finset.mem_sdiff]
      exact ⟨Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, hx₂.1⟩),
        fun hmem ↦ hx₂.2 ⟨hx₂.1, hmem⟩⟩
    have hsub_A' : (#(boolProductSet q m θ \ A') : ℝ) ≤
        (c_gap / (2 * (2 : ℝ) ^ q)) * (#(boolProductSet q m θ) : ℝ) := by
      rw [Finset.card_sdiff_of_subset hA'_sub, Nat.cast_sub (Finset.card_le_card hA'_sub)]
      linarith
    have hdiff_le : (#(A₀ \ A'₀) : ℝ) ≤ ∑ j ∈ Finset.Ioc rA1 rA, (m.choose j : ℝ) := by
      calc (#(A₀ \ A'₀) : ℝ)
          ≤ (#(boolProductSet q m θ \ A') : ℝ) := Nat.cast_le.mpr hA₀_sdiff
        _ ≤ (c_gap / (2 * (2 : ℝ) ^ q)) * (#(boolProductSet q m θ) : ℝ) := hsub_A'
        _ ≤ (c_gap / (2 * (2 : ℝ) ^ q)) * (2 : ℝ) ^ (q + m) := by gcongr
        _ = (c_gap / 2) * (2 : ℝ) ^ m := by rw [pow_add]; field_simp
        _ ≤ c_gap * (2 : ℝ) ^ m := by linarith [show (0 : ℝ) < c_gap * (2 : ℝ) ^ m by positivity]
        _ ≤ ∑ j ∈ Finset.Ioc rA1 rA, (m.choose j : ℝ) := hGap
    have hrA1_le_rA : rA1 ≤ rA := Nat.floor_mono (by nlinarith)
    have hsplit_sum : (∑ j ∈ Finset.range (rA1 + 1), (m.choose j : ℝ)) +
        (∑ j ∈ Finset.Ioc rA1 rA, (m.choose j : ℝ)) = (#A₀ : ℝ) := by
      rw [ZMod.card_hammingBall, Nat.cast_sum]
      have hIoc : Finset.Ioc rA1 rA = Finset.Ico (rA1 + 1) (rA + 1) := by
        ext j; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
      rw [hIoc, Finset.sum_range_add_sum_Ico _ (by omega : rA1 + 1 ≤ rA + 1)]
    have hsub_A'₀ : (#A₀ : ℝ) - (#(A₀ \ A'₀) : ℝ) ≤ (#A'₀ : ℝ) := by
      have h1 : A'₀ ⊆ A₀ := Finset.filter_subset _ _
      rw [Finset.card_sdiff_of_subset h1, Nat.cast_sub (Finset.card_le_card h1)]
      linarith
    have hreal_bound : (∑ j ∈ Finset.range (rA1 + 1), (m.choose j : ℝ)) ≤ (#A'₀ : ℝ) := by
      linarith
    exact_mod_cast hreal_bound
  have hA'_add_A_lb : c_H * (2 : ℝ) ^ (q + m) ≤ (#(A' + boolProductSet q m θ) : ℝ) := by
    have h1 := ZMod.sum_choose_add_le_card_add_hammingBall (k := rB) A'₀ hA'₀_lb_sum
    have hrad : ⌊(m : ℝ) / 2 - 2 * Real.sqrt m⌋₊ ≤ rA1 + rB := by
      refine Nat.floor_le_of_le ?_
      have hrA1_gt : (m : ℝ) / 2 - (θ + 1) * Real.sqrt m - 1 < rA1 := Nat.sub_one_lt_floor _
      have hrB_gt : θ * Real.sqrt m - 1 < rB := Nat.sub_one_lt_floor _
      push_cast; linarith
    have h2 : ∑ j ∈ Finset.range (⌊(m : ℝ) / 2 - 2 * Real.sqrt m⌋₊ + 1), m.choose j ≤
        ∑ j ∈ Finset.range (rA1 + rB + 1), m.choose j :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hrad))
    have h2_real : (∑ j ∈ Finset.range (⌊(m : ℝ) / 2 - 2 * Real.sqrt m⌋₊ + 1), (m.choose j : ℝ)) ≤
        (#(A'₀ + B₀) : ℝ) := by exact_mod_cast h2.trans h1
    have hHarper_A'₀ : c_H * (2 : ℝ) ^ m ≤ (#(A'₀ + B₀) : ℝ) := hHarper.trans h2_real
    have hprod_in_sum : (Finset.univ : Finset (Fin q → ZMod 2)) ×ˢ (A'₀ + B₀) ⊆
        A' + boolProductSet q m θ := by
      intro p hp
      rw [Finset.mem_product] at hp
      obtain ⟨x₂, hx₂, b₂, hb₂, hp2⟩ := Finset.mem_add.mp hp.2
      have hx_mem : ((0 : Fin q → ZMod 2), x₂) ∈ A' := (Finset.mem_filter.mp hx₂).2
      by_cases hp1 : p.1 = 0
      · refine Finset.mem_add.mpr ⟨((0 : Fin q → ZMod 2), x₂), hx_mem,
          ((0 : Fin q → ZMod 2), b₂), Finset.mem_union_left _
            (Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, hB₀_sub_A₀ hb₂⟩), ?_⟩
        ext <;> simp [hp1, hp2]
      · refine Finset.mem_add.mpr ⟨((0 : Fin q → ZMod 2), x₂), hx_mem,
          (p.1, b₂), Finset.mem_union_right _
            (Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hp1, Finset.mem_univ _⟩, hb₂⟩), ?_⟩
        ext <;> simp [hp2]
    have hcard_prod : 2 ^ q * #(A'₀ + B₀) ≤ #(A' + boolProductSet q m θ) := by
      calc 2 ^ q * #(A'₀ + B₀)
          = #((Finset.univ : Finset (Fin q → ZMod 2)) ×ˢ (A'₀ + B₀)) := by
              rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                ZMod.card]
        _ ≤ #(A' + boolProductSet q m θ) := Finset.card_le_card hprod_in_sum
    have hcast : (2 : ℝ) ^ q * (#(A'₀ + B₀) : ℝ) ≤ (#(A' + boolProductSet q m θ) : ℝ) := by
      exact_mod_cast hcard_prod
    calc c_H * (2 : ℝ) ^ (q + m)
        = (2 : ℝ) ^ q * (c_H * (2 : ℝ) ^ m) := by rw [pow_add]; ring
      _ ≤ (2 : ℝ) ^ q * (#(A'₀ + B₀) : ℝ) := by gcongr
      _ ≤ (#(A' + boolProductSet q m θ) : ℝ) := hcast
  let B'₀ : Finset (Fin m → ZMod 2) :=
    B₀.filter fun y₂ ↦ ∃ y₁ : Fin q → ZMod 2, y₁ ≠ 0 ∧ (y₁, y₂) ∈ A_s
  let A_s0 : Finset (Fin m → ZMod 2) :=
    A₀.filter fun y₂ ↦ ((0 : Fin q → ZMod 2), y₂) ∈ A_s
  have hB'₀_card : #B'₀ ≤ s := by
    have hle : #B'₀ ≤ #A_s := by
      refine Finset.card_le_card_of_injOn (fun y₂ ↦
        if h : ∃ y₁ : Fin q → ZMod 2, y₁ ≠ 0 ∧ (y₁, y₂) ∈ A_s then (h.choose, y₂)
        else (0, y₂)) (fun y₂ hy₂ ↦ ?_)
        (fun _ _ _ _ h ↦ by dsimp only at h; split_ifs at h <;> exact congrArg Prod.snd h)
      dsimp only
      obtain ⟨_, h⟩ := Finset.mem_filter.mp hy₂
      split_ifs
      exact h.choose_spec.2
    exact hle.trans hAs_size
  have hAs0_card : #A_s0 ≤ s := by
    have hle : #A_s0 ≤ #A_s := by
      refine Finset.card_le_card_of_injOn (fun y₂ ↦ ((0 : Fin q → ZMod 2), y₂))
        (fun y₂ hy₂ ↦ (Finset.mem_filter.mp hy₂).2) (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)
    exact hle.trans hAs_size
  let Ann : Finset (Fin m → ZMod 2) := Finset.univ.filter fun y ↦
    (m : ℝ) / 2 - δ * Real.sqrt m ≤ (ZMod.hammingWeight y : ℝ) ∧
    (ZMod.hammingWeight y : ℝ) ≤ (m : ℝ) / 2
  have hB₀_add_B₀ : B₀ + B₀ ⊆ ZMod.hammingBall m rAnn := by
    intro z hz
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Finset.mem_add.mp hz
    rw [ZMod.mem_hammingBall_iff] at hy₁ hy₂ ⊢
    refine Nat.le_floor ?_
    have hw1 : (ZMod.hammingWeight y₁ : ℝ) ≤ θ * Real.sqrt m :=
      (Nat.cast_le.mpr hy₁).trans (Nat.floor_le (by positivity))
    have hw2 : (ZMod.hammingWeight y₂ : ℝ) ≤ θ * Real.sqrt m :=
      (Nat.cast_le.mpr hy₂).trans (Nat.floor_le (by positivity))
    have hw_sum : (ZMod.hammingWeight (y₁ + y₂) : ℝ) ≤
        (ZMod.hammingWeight y₁ : ℝ) + (ZMod.hammingWeight y₂ : ℝ) := by
      exact_mod_cast ZMod.hammingWeight_add_le y₁ y₂
    have hδ_mul : δ * Real.sqrt m ≤ (θ / 3) * Real.sqrt m :=
      mul_le_mul_of_nonneg_right hδ_hi.le hsqrt_pos.le
    linarith
  have hA₀_add_B'₀_sub : A₀ + B'₀ ⊆ ZMod.hammingBall m rAnn ∪
      B'₀.biUnion fun b ↦ Ann.filter fun y ↦
        (θ - δ) * Real.sqrt m ≤ (ZMod.hammingWeight (hadamardProd b y) : ℝ) := by
    intro y hy
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hy
    rw [ZMod.mem_hammingBall_iff] at ha
    by_cases hy_ann : (ZMod.hammingWeight (a + b) : ℝ) < (m : ℝ) / 2 - δ * Real.sqrt m
    · exact Finset.mem_union_left _ (ZMod.mem_hammingBall_iff.mpr (Nat.le_floor hy_ann.le))
    · push Not at hy_ann
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b, hb, ?_⟩)
      rw [Finset.mem_filter]
      have ha_real : (ZMod.hammingWeight a : ℝ) ≤ (m : ℝ) / 2 - θ * Real.sqrt m :=
        (Nat.cast_le.mpr ha).trans (Nat.floor_le (by nlinarith))
      have hb_real : (ZMod.hammingWeight b : ℝ) ≤ θ * Real.sqrt m := by
        have hb_ball := (Finset.mem_filter.mp hb).1
        rw [ZMod.mem_hammingBall_iff] at hb_ball
        exact (Nat.cast_le.mpr hb_ball).trans (Nat.floor_le (by positivity))
      have hab_le : (ZMod.hammingWeight (a + b) : ℝ) ≤ (m : ℝ) / 2 := by
        have hw_sum : (ZMod.hammingWeight (a + b) : ℝ) ≤
            (ZMod.hammingWeight a : ℝ) + (ZMod.hammingWeight b : ℝ) := by
          exact_mod_cast ZMod.hammingWeight_add_le a b
        linarith
      have hcast : (ZMod.hammingWeight a : ℝ) +
          2 * (ZMod.hammingWeight (hadamardProd b (a + b)) : ℝ) =
          (ZMod.hammingWeight (a + b) : ℝ) + (ZMod.hammingWeight b : ℝ) := by
        exact_mod_cast hammingWeight_add_hadamard_eq a b
      have hhad_le_b : (ZMod.hammingWeight (hadamardProd b (a + b)) : ℝ) ≤
          (ZMod.hammingWeight b : ℝ) := by
        refine Nat.cast_le.mpr ?_
        rw [ZMod.hammingWeight_def, ZMod.hammingWeight_def]
        refine Finset.card_le_card fun i hi ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hadamardProd_apply] at hi ⊢
        by_cases hbi : b i = 0
        · simp [hbi] at hi
        · rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) (b i) with h0 | h1
          · exact absurd h0 hbi
          · exact h1
      have hsub_mul : (θ - δ) * Real.sqrt m = θ * Real.sqrt m - δ * Real.sqrt m :=
        sub_mul θ δ (Real.sqrt m)
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_ann, hab_le⟩, ?_⟩
      linarith
  have hδ_pos : 0 < δ := by linarith
  have hball_ann_ub : (#(ZMod.hammingBall m rAnn) : ℝ) ≤ (2 : ℝ) ^ m * Real.exp (-δ ^ 2 / 2) := by
    rw [ZMod.card_hammingBall, Nat.cast_sum]
    have hrAnn_le : (rAnn : ℝ) ≤ (m : ℝ) / 2 - δ * Real.sqrt m :=
      Nat.floor_le (by nlinarith)
    calc ∑ j ∈ Finset.range (rAnn + 1), (m.choose j : ℝ)
        ≤ (2 : ℝ) ^ m * Real.exp (-(δ * Real.sqrt m) ^ 2 / (2 * (m : ℝ))) :=
            Nat.sum_choose_le_two_pow_mul_exp hm_nat (by positivity) hrAnn_le
      _ = (2 : ℝ) ^ m * Real.exp (-δ ^ 2 / 2) := by
            congr 2; rw [mul_pow, hsqrt_sq]; field_simp
  have hB₀_ub : (#B₀ : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) - c_chern * θ * Real.sqrt m) := by
    rw [ZMod.card_hammingBall, Nat.cast_sum]
    have hrB_le : (rB : ℝ) ≤ (m : ℝ) / 2 - ((m : ℝ) / 4) := by
      have h1 : (rB : ℝ) ≤ θ * Real.sqrt m := Nat.floor_le (by positivity)
      linarith
    calc ∑ j ∈ Finset.range (rB + 1), (m.choose j : ℝ)
        ≤ (2 : ℝ) ^ m * Real.exp (-((m : ℝ) / 4) ^ 2 / (2 * (m : ℝ))) :=
            Nat.sum_choose_le_two_pow_mul_exp hm_nat (by positivity) hrB_le
      _ ≤ (2 : ℝ) ^ m * Real.exp (-(c_chern * θ * Real.sqrt m)) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
            have hnum : (c_chern * θ * Real.sqrt m) * (2 * (m : ℝ)) ≤ ((m : ℝ) / 4) ^ 2 := by
              nlinarith
            rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
            exact hnum
      _ ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ (-(c_chern * θ * Real.sqrt m)) := by
            refine mul_le_mul_of_nonneg_left
              (exp_neg_le_two_rpow_neg (by positivity)) (by positivity)
      _ = (2 : ℝ) ^ ((m : ℝ) - c_chern * θ * Real.sqrt m) := by
            rw [two_pow_mul_two_rpow_eq, sub_eq_add_neg]
  have hA₀_B'₀_ub : (#(A₀ + B'₀) : ℝ) ≤
      (2 : ℝ) ^ m * (Real.exp (-δ ^ 2 / 2) +
        (s : ℝ) * (2 : ℝ) ^ (-(c_chern * θ * Real.sqrt m))) := by
    have hcard1 : #(A₀ + B'₀) ≤ #(ZMod.hammingBall m rAnn) +
        ∑ b ∈ B'₀, #(Ann.filter fun y ↦
          (θ - δ) * Real.sqrt m ≤ (ZMod.hammingWeight (hadamardProd b y) : ℝ)) :=
      (Finset.card_le_card hA₀_add_B'₀_sub).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
    have hsum_b : (∑ b ∈ B'₀, (#(Ann.filter fun y ↦
        (θ - δ) * Real.sqrt m ≤ (ZMod.hammingWeight (hadamardProd b y) : ℝ)) : ℝ)) ≤
        (s : ℝ) * (2 : ℝ) ^ ((m : ℝ) - c_chern * θ * Real.sqrt m) := by
      calc ∑ b ∈ B'₀, (#(Ann.filter fun y ↦
            (θ - δ) * Real.sqrt m ≤ (ZMod.hammingWeight (hadamardProd b y) : ℝ)) : ℝ)
          ≤ ∑ _b ∈ B'₀, (2 : ℝ) ^ ((m : ℝ) - c_chern * θ * Real.sqrt m) := by
              refine Finset.sum_le_sum fun b hb ↦ ?_
              have hb_ball := (Finset.mem_filter.mp hb).1
              rw [ZMod.mem_hammingBall_iff] at hb_ball
              have hb_real : (ZMod.hammingWeight b : ℝ) ≤ θ * Real.sqrt m :=
                (Nat.cast_le.mpr hb_ball).trans (Nat.floor_le (by positivity))
              have hcard_eq : #(Ann.filter fun y ↦
                  (θ - δ) * Real.sqrt m ≤ (ZMod.hammingWeight (hadamardProd b y) : ℝ)) =
                  #{y : Fin m → ZMod 2 |
                    (m : ℝ) / 2 - δ * Real.sqrt m ≤ (ZMod.hammingWeight y : ℝ) ∧
                    (ZMod.hammingWeight y : ℝ) ≤ (m : ℝ) / 2 ∧
                    (θ - δ) * Real.sqrt m ≤ (ZMod.hammingWeight (hadamardProd b y) : ℝ)} := by
                congr 1; ext y
                simp only [Ann, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
              rw [hcard_eq]
              exact hChern b hb_real
        _ = (#B'₀ : ℝ) * (2 : ℝ) ^ ((m : ℝ) - c_chern * θ * Real.sqrt m) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (s : ℝ) * (2 : ℝ) ^ ((m : ℝ) - c_chern * θ * Real.sqrt m) := by gcongr
    have hcast1 : (#(A₀ + B'₀) : ℝ) ≤ (#(ZMod.hammingBall m rAnn) : ℝ) +
        ∑ b ∈ B'₀, (#(Ann.filter fun y ↦
          (θ - δ) * Real.sqrt m ≤ (ZMod.hammingWeight (hadamardProd b y) : ℝ)) : ℝ) := by
      exact_mod_cast hcard1
    calc (#(A₀ + B'₀) : ℝ)
        ≤ (2 : ℝ) ^ m * Real.exp (-δ ^ 2 / 2) +
            (s : ℝ) * (2 : ℝ) ^ ((m : ℝ) - c_chern * θ * Real.sqrt m) := by linarith
      _ = (2 : ℝ) ^ m * (Real.exp (-δ ^ 2 / 2) +
            (s : ℝ) * (2 : ℝ) ^ (-(c_chern * θ * Real.sqrt m))) := by
            rw [sub_eq_add_neg, ← two_pow_mul_two_rpow_eq]; ring
  have hAs0_B₀_ub : (#(A_s0 + B₀) : ℝ) ≤
      (s : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(c_chern * θ * Real.sqrt m)) := by
    have hcard : #(A_s0 + B₀) ≤ #A_s0 * #B₀ := Finset.card_add_le
    have hcast : (#(A_s0 + B₀) : ℝ) ≤ (#A_s0 : ℝ) * (#B₀ : ℝ) := by exact_mod_cast hcard
    calc (#(A_s0 + B₀) : ℝ)
        ≤ (s : ℝ) * (2 : ℝ) ^ ((m : ℝ) - c_chern * θ * Real.sqrt m) :=
            hcast.trans (mul_le_mul (Nat.cast_le.mpr hAs0_card) hB₀_ub
              (by positivity) (by positivity))
      _ = (s : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(c_chern * θ * Real.sqrt m)) := by
            rw [sub_eq_add_neg, ← two_pow_mul_two_rpow_eq]; ring
  have hsum_cover : A' + A_s ⊆
      ({(0 : Fin q → ZMod 2)} ×ˢ (Finset.univ : Finset (Fin m → ZMod 2))) ∪
      ((Finset.univ : Finset (Fin q → ZMod 2)) ×ˢ ((A₀ + B'₀) ∪ (A_s0 + B₀))) := by
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
    have hxA := hA'_sub hx
    have hyA := hAs_sub hy
    rcases Finset.mem_union.mp hxA with hx0 | hx1 <;>
      rcases Finset.mem_union.mp hyA with hy0 | hy1
    · rw [Finset.mem_product, Finset.mem_singleton] at hx0 hy0
      refine Finset.mem_union_left _ (Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩)
      rw [Finset.mem_singleton, Prod.fst_add, hx0.1, hy0.1, add_zero]
    · rw [Finset.mem_product, Finset.mem_singleton] at hx0
      rw [Finset.mem_product, Finset.mem_erase] at hy1
      refine Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_union_left _ (Finset.add_mem_add hx0.2 ?_)⟩)
      exact Finset.mem_filter.mpr ⟨hy1.2, y.1, hy1.1.1, hy⟩
    · rw [Finset.mem_product, Finset.mem_erase] at hx1
      rw [Finset.mem_product, Finset.mem_singleton] at hy0
      have hy_eq : ((0 : Fin q → ZMod 2), y.2) = y := Prod.ext hy0.1.symm rfl
      have hy_As0 : y.2 ∈ A_s0 := Finset.mem_filter.mpr ⟨hy0.2, hy_eq ▸ hy⟩
      refine Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_union_right _ ?_⟩)
      rw [show (x + y).2 = y.2 + x.2 from add_comm x.2 y.2]
      exact Finset.add_mem_add hy_As0 hx1.2
    · rw [Finset.mem_product, Finset.mem_erase] at hx1 hy1
      have hyB : y.2 ∈ B'₀ := Finset.mem_filter.mpr ⟨hy1.2, y.1, hy1.1.1, hy⟩
      exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_union_left _ (Finset.add_mem_add (hB₀_sub_A₀ hx1.2) hyB)⟩)
  have hcard_le : #(A' + A_s) ≤ 2 ^ m + 2 ^ q * (#(A₀ + B'₀) + #(A_s0 + B₀)) := by
    calc #(A' + A_s)
        ≤ #({(0 : Fin q → ZMod 2)} ×ˢ (Finset.univ : Finset (Fin m → ZMod 2))) +
            #((Finset.univ : Finset (Fin q → ZMod 2)) ×ˢ ((A₀ + B'₀) ∪ (A_s0 + B₀))) :=
            (Finset.card_le_card hsum_cover).trans (Finset.card_union_le _ _)
      _ = 2 ^ m + 2 ^ q * #((A₀ + B'₀) ∪ (A_s0 + B₀)) := by
            rw [Finset.card_product, Finset.card_product, Finset.card_singleton, one_mul,
              Finset.card_univ, Finset.card_univ, Fintype.card_fun, Fintype.card_fun,
              Fintype.card_fin, Fintype.card_fin, ZMod.card]
      _ ≤ 2 ^ m + 2 ^ q * (#(A₀ + B'₀) + #(A_s0 + B₀)) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left _ (Finset.card_union_le _ _)) _
  have hcast : (#(A' + A_s) : ℝ) ≤
      (2 : ℝ) ^ m + (2 : ℝ) ^ q * ((#(A₀ + B'₀) : ℝ) + (#(A_s0 + B₀) : ℝ)) := by
    exact_mod_cast hcard_le
  have hprod_ub : (2 : ℝ) ^ q * ((#(A₀ + B'₀) : ℝ) + (#(A_s0 + B₀) : ℝ)) ≤
      (2 : ℝ) ^ q *
        ((2 : ℝ) ^ m * (Real.exp (-δ ^ 2 / 2) +
          (s : ℝ) * (2 : ℝ) ^ (-(c_chern * θ * Real.sqrt m))) +
        (s : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(c_chern * θ * Real.sqrt m))) :=
    mul_le_mul_of_nonneg_left (add_le_add hA₀_B'₀_ub hAs0_B₀_ub) (by positivity)
  calc (#(A' + A_s) : ℝ)
      ≤ (2 : ℝ) ^ m + (2 : ℝ) ^ q *
          ((2 : ℝ) ^ m * (Real.exp (-δ ^ 2 / 2) +
            (s : ℝ) * (2 : ℝ) ^ (-(c_chern * θ * Real.sqrt m))) +
          (s : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(c_chern * θ * Real.sqrt m))) := by linarith
    _ = (2 : ℝ) ^ (q + m) * ((1 : ℝ) / (2 : ℝ) ^ q + Real.exp (-δ ^ 2 / 2) +
          2 * (s : ℝ) * (2 : ℝ) ^ (-(c_chern * θ * Real.sqrt m))) := by
          rw [pow_add]; field_simp; ring
    _ ≤ (2 : ℝ) ^ (q + m) * (ν * c_H) := by gcongr
    _ = ν * (c_H * (2 : ℝ) ^ (q + m)) := by ring
    _ ≤ ν * (#(A' + boolProductSet q m θ) : ℝ) :=
          mul_le_mul_of_nonneg_left hA'_add_A_lb hν.le

end ProductCube

/-! ### Theorem 1.8 / Theorem 6.1 over `𝔽_2^n` -/

/-- **Non-Saturating Sumset Construction in `𝔽_2^n`** (Theorem 1.8 / Theorem 6.1 in
`arXiv:2210.07196`, lines 616–673): for every `ν > 0`, there exist `lam > 1`, `ε > 0`, and
`c₀ > 0` such that for every `s : ℕ`, there exists `N₀ : ℕ` such that for every `n ≥ N₀`, there
exists a nonempty subset `A ⊆ (Fin n → ZMod 2)` of density `#A ≥ c₀ * 2 ^ n` and doubling
`#(A + A) ≤ lam * #A` such that for every `A' ⊆ A` with `#A' ≥ (1 - ε) * #A` and every
`A_s ⊆ A` with `#A_s ≤ s`, `#(A' + A_s) ≤ ν * #(A' + A)`. -/
theorem exists_non_saturating_zmod_two_vec {ν : ℝ} (hν : 0 < ν) :
    ∃ (lam ε c₀ : ℝ), 1 < lam ∧ 0 < ε ∧ 0 < c₀ ∧
      ∀ (s : ℕ), ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n →
        ∃ A : Finset (Fin n → ZMod 2),
          A.Nonempty ∧
          c₀ * (2 : ℝ) ^ n ≤ (#A : ℝ) ∧
          (#(A + A) : ℝ) ≤ lam * (#A : ℝ) ∧
          ∀ A' ⊆ A, (1 - ε) * (#A : ℝ) ≤ (#A' : ℝ) →
            ∀ A_s ⊆ A, #A_s ≤ s →
              (#(A' + A_s) : ℝ) ≤ ν * (#(A' + A) : ℝ) := by
  obtain ⟨c_chern₀, hc_chern₀, hChern₀⟩ := card_hammingAnnulus_hadamard_ge_le
  let c_chern : ℝ := min c_chern₀ (1 / 32)
  have hc_chern : 0 < c_chern := lt_min hc_chern₀ (by norm_num)
  obtain ⟨c_H, hc_H, M_H, hHarperH⟩ := Nat.exists_two_pow_mul_le_sum_choose (θ := 2) (by norm_num)
  let q : ℕ := ⌈4 / (ν * c_H)⌉₊ + 4
  have hq_bound : (1 : ℝ) / (2 : ℝ) ^ q < (ν * c_H) / 4 := by
    have hceil : 4 / (ν * c_H) ≤ (q : ℝ) := by
      have h1 : (⌈4 / (ν * c_H)⌉₊ : ℝ) ≤ q := by exact_mod_cast (by omega : ⌈4 / (ν * c_H)⌉₊ ≤ q)
      exact (Nat.le_ceil _).trans h1
    have hlt_pow : (q : ℝ) < (2 : ℝ) ^ q := by
      exact_mod_cast Nat.lt_two_pow_self (n := q)
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hmul : 4 ≤ (q : ℝ) * (ν * c_H) := (div_le_iff₀ (by positivity)).mp hceil
    nlinarith [hmul, hlt_pow, hν, hc_H]
  let θ : ℝ := max 1 (4 * (Real.sqrt (8 / (ν * c_H)) + 1))
  have hθ_ge1 : 1 ≤ θ := le_max_left _ _
  have hθ_pos : 0 < θ := by linarith
  let δ : ℝ := (7 / 24 : ℝ) * θ
  have hδ_lo : θ / 4 < δ := by dsimp [δ]; linarith
  have hδ_hi : δ < θ / 3 := by dsimp [δ]; linarith
  have hδ_exp : Real.exp (-δ ^ 2 / 2) < (ν * c_H) / 4 := by
    have hsqrt_le : Real.sqrt (8 / (ν * c_H)) + 1 ≤ θ / 4 := by
      have : 4 * (Real.sqrt (8 / (ν * c_H)) + 1) ≤ θ := le_max_right _ _
      linarith
    have hδ_gt : Real.sqrt (8 / (ν * c_H)) < δ := by dsimp [δ]; linarith
    have hsq_gt : 8 < δ ^ 2 * (ν * c_H) := by
      have hsq0 := Real.sq_sqrt (by positivity : 0 ≤ 8 / (ν * c_H))
      have h1 : 8 / (ν * c_H) < δ ^ 2 := by nlinarith [Real.sqrt_nonneg (8 / (ν * c_H))]
      exact (div_lt_iff₀ (by positivity)).mp h1
    have hexp_ge : 1 + δ ^ 2 / 2 ≤ Real.exp (δ ^ 2 / 2) := by
      linarith [Real.add_one_le_exp (δ ^ 2 / 2)]
    rw [show -δ ^ 2 / 2 = -(δ ^ 2 / 2) by ring, Real.exp_neg]
    calc (Real.exp (δ ^ 2 / 2))⁻¹
        ≤ (1 + δ ^ 2 / 2)⁻¹ := (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr hexp_ge
      _ < (ν * c_H) / 4 := by
          rw [inv_eq_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
          nlinarith [hsq_gt, hexp_ge, hν, hc_H]
  obtain ⟨c_A, hc_A, M_A, hBinA⟩ := Nat.exists_two_pow_mul_le_sum_choose hθ_pos.le
  obtain ⟨c_gap, hc_gap, M_gap, hGap⟩ := exists_gap_sum_choose hθ_pos.le
  let c₀ : ℝ := c_A / (2 : ℝ) ^ q
  let lam : ℝ := 1 / c₀ + 1
  let ε : ℝ := c_gap / (2 * (2 : ℝ) ^ q)
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  refine ⟨lam, ε, c₀, by dsimp [lam]; linarith [show 0 < 1 / c₀ by positivity],
    by dsimp [ε]; positivity, hc₀_pos, fun s ↦ ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let M_tail : ℕ := ⌈((8 * (s : ℝ) + 4) / (ν * c_H * c_chern * θ * Real.log 2)) ^ 2⌉₊ + 1
  let M_quad : ℕ := ⌈(16 * θ) ^ 2⌉₊ + 36
  let M₀ : ℕ := M_A + M_gap + M_H + M_tail + M_quad
  refine ⟨q + M₀, fun n hn ↦ ?_⟩
  let m : ℕ := n - q
  have hnm : q + m = n := Nat.add_sub_of_le (by omega)
  have hm_ge : M₀ ≤ m := by omega
  have hm_pos : 0 < m := by omega
  have hm_real_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_real_pos
  have hsqrt_sq : (Real.sqrt m) ^ 2 = m := Real.sq_sqrt (Nat.cast_nonneg m)
  have h16θ_sq : (16 * θ) ^ 2 ≤ (m : ℝ) := by
    have h1 : (⌈(16 * θ) ^ 2⌉₊ : ℝ) ≤ m := by exact_mod_cast (by omega : ⌈(16 * θ) ^ 2⌉₊ ≤ m)
    exact (Nat.le_ceil _).trans h1
  have h16θ_le : 16 * θ * Real.sqrt m ≤ m := by
    have hprod : ((m : ℝ) + 16 * θ * Real.sqrt m) * ((m : ℝ) - 16 * θ * Real.sqrt m) =
        (m : ℝ) * ((m : ℝ) - (16 * θ) ^ 2) := by
      calc ((m : ℝ) + 16 * θ * Real.sqrt m) * ((m : ℝ) - 16 * θ * Real.sqrt m)
          = (m : ℝ) ^ 2 - (16 * θ) ^ 2 * (Real.sqrt m) ^ 2 := by ring
        _ = (m : ℝ) * ((m : ℝ) - (16 * θ) ^ 2) := by rw [hsqrt_sq]; ring
    have hsum_pos : 0 < (m : ℝ) + 16 * θ * Real.sqrt m := by positivity
    nlinarith
  have htail_small : 2 * (s : ℝ) * (2 : ℝ) ^ (-(c_chern * θ * Real.sqrt m)) ≤ (ν * c_H) / 4 := by
    have hceil_le : (((8 * (s : ℝ) + 4) /
        (ν * c_H * c_chern * θ * Real.log 2)) ^ 2) ≤ (m : ℝ) := by
      have h1 : (⌈((8 * (s : ℝ) + 4) /
          (ν * c_H * c_chern * θ * Real.log 2)) ^ 2⌉₊ : ℝ) ≤ m := by
        exact_mod_cast (by omega : ⌈((8 * (s : ℝ) + 4) /
          (ν * c_H * c_chern * θ * Real.log 2)) ^ 2⌉₊ ≤ m)
      exact (Nat.le_ceil _).trans h1
    have hsqrt_ge : (8 * (s : ℝ) + 4) / (ν * c_H * c_chern * θ * Real.log 2) ≤ Real.sqrt m := by
      have hmon := Real.sqrt_le_sqrt hceil_le
      rwa [Real.sqrt_sq (by positivity)] at hmon
    have hprod_ge : 8 * (s : ℝ) + 4 ≤
        (ν * c_H) * (Real.log 2 * (c_chern * θ * Real.sqrt m)) := by
      rw [div_le_iff₀ (by positivity)] at hsqrt_ge
      linarith
    have hexp_ge : 1 + Real.log 2 * (c_chern * θ * Real.sqrt m) ≤
        (2 : ℝ) ^ (c_chern * θ * Real.sqrt m) := by
      rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 2)]
      linarith [Real.add_one_le_exp (Real.log 2 * (c_chern * θ * Real.sqrt m))]
    have hmul_exp : ν * c_H + ν * c_H * (Real.log 2 * (c_chern * θ * Real.sqrt m)) ≤
        ν * c_H * (2 : ℝ) ^ (c_chern * θ * Real.sqrt m) := by
      have h1 := mul_le_mul_of_nonneg_left hexp_ge (by positivity : (0 : ℝ) ≤ ν * c_H)
      linarith
    have hpow_neg : (2 : ℝ) ^ (-(c_chern * θ * Real.sqrt m)) =
        ((2 : ℝ) ^ (c_chern * θ * Real.sqrt m))⁻¹ :=
      Real.rpow_neg (by positivity) _
    rw [hpow_neg, inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [show (0 : ℝ) < ν * c_H by positivity]
  have hSmall : (1 : ℝ) / (2 : ℝ) ^ q + Real.exp (-δ ^ 2 / 2) +
      2 * (s : ℝ) * (2 : ℝ) ^ (-(c_chern * θ * Real.sqrt m)) ≤ ν * c_H := by
    linarith [show (0 : ℝ) < ν * c_H by positivity]
  have hc_chern_le : c_chern * θ * Real.sqrt m ≤ (1 / 32 : ℝ) * m := by
    have h1 : c_chern ≤ 1 / 32 := min_le_right _ _
    nlinarith [show θ * Real.sqrt m ≤ m by linarith]
  have hChern_m : ∀ x : Fin m → ZMod 2, (ZMod.hammingWeight x : ℝ) ≤ θ * Real.sqrt m →
      (#{y : Fin m → ZMod 2 |
        (m : ℝ) / 2 - δ * Real.sqrt m ≤ (ZMod.hammingWeight y : ℝ) ∧
        (ZMod.hammingWeight y : ℝ) ≤ (m : ℝ) / 2 ∧
        (θ - δ) * Real.sqrt m ≤ (ZMod.hammingWeight (hadamardProd x y) : ℝ)} : ℝ) ≤
        (2 : ℝ) ^ ((m : ℝ) - c_chern * θ * Real.sqrt m) := by
    intro x hx
    refine (hChern₀ (by omega) hθ_pos hδ_lo hδ_hi x hx).trans ?_
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have h1 : c_chern ≤ c_chern₀ := min_le_left _ _
    nlinarith
  have hA_prod_lb : c₀ * (2 : ℝ) ^ (q + m) ≤ (#(boolProductSet q m θ) : ℝ) :=
    boolProductSet_card_lb (hBinA m (by omega))
  have hA_prod_doub : (#(boolProductSet q m θ + boolProductSet q m θ) : ℝ) ≤
      lam * (#(boolProductSet q m θ) : ℝ) :=
    boolProductSet_doubling (by positivity) le_rfl hA_prod_lb
  have hA_prod_nonsat := boolProductSet_non_saturating hν (by omega : 36 ≤ m) hθ_ge1 hδ_lo hδ_hi
    h16θ_le hc_H hc_gap hc_chern hc_chern_le (hHarperH m (by omega))
    (hGap m (by omega)) hChern_m hSmall
  rw [← hnm]
  let emb : ((Fin q → ZMod 2) × (Fin m → ZMod 2)) ↪ (Fin (q + m) → ZMod 2) :=
    ⟨⇑(splitZModTwoEquiv q m).symm, (splitZModTwoEquiv q m).symm.injective⟩
  let projEmb : (Fin (q + m) → ZMod 2) ↪ ((Fin q → ZMod 2) × (Fin m → ZMod 2)) :=
    ⟨⇑(splitZModTwoEquiv q m), (splitZModTwoEquiv q m).injective⟩
  have hmap_add_emb : ∀ (U V : Finset ((Fin q → ZMod 2) × (Fin m → ZMod 2))),
      (U + V).map emb = U.map emb + V.map emb := by
    intro U V; ext z
    simp only [Finset.mem_map, Finset.mem_add, emb, Function.Embedding.coeFn_mk]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
      exact ⟨(splitZModTwoEquiv q m).symm u, ⟨u, hu, rfl⟩,
        (splitZModTwoEquiv q m).symm v, ⟨v, hv, rfl⟩, (map_add _ u v).symm⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨u + v, ⟨u, hu, v, hv, rfl⟩, map_add _ u v⟩
  have hmap_proj : ∀ (S : Finset (Fin (q + m) → ZMod 2)), (S.map projEmb).map emb = S := by
    intro S; ext z
    simp only [Finset.mem_map, projEmb, emb, Function.Embedding.coeFn_mk]
    exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; simpa using hx,
      fun hz ↦ ⟨splitZModTwoEquiv q m z, ⟨z, hz, rfl⟩, AddEquiv.symm_apply_apply _ z⟩⟩
  refine ⟨(boolProductSet q m θ).map emb, (boolProductSet_nonempty q m θ).map,
    by rw [Finset.card_map]; exact hA_prod_lb, ?_, ?_⟩
  · rw [← hmap_add_emb, Finset.card_map, Finset.card_map]
    exact hA_prod_doub
  · intro A' hA' hA'_sz A_s hAs hAs_sz
    let B' := A'.map projEmb
    let B_s := A_s.map projEmb
    have hB'_sub : B' ⊆ boolProductSet q m θ := by
      intro p hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hp
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp (hA' hx)
      simpa [projEmb, emb] using hy
    have hBs_sub : B_s ⊆ boolProductSet q m θ := by
      intro p hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hp
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp (hAs hx)
      simpa [projEmb, emb] using hy
    have hB'_sz : (1 - ε) * (#(boolProductSet q m θ) : ℝ) ≤ (#B' : ℝ) := by
      rw [Finset.card_map]
      simpa [Finset.card_map] using hA'_sz
    have hBs_sz : #B_s ≤ s := by
      rw [Finset.card_map]; exact hAs_sz
    have hmap_sum1 : A' + A_s = (B' + B_s).map emb := by
      rw [hmap_add_emb, hmap_proj, hmap_proj]
    have hmap_sum2 : A' + (boolProductSet q m θ).map emb = (B' + boolProductSet q m θ).map emb := by
      rw [hmap_add_emb, hmap_proj]
    rw [hmap_sum1, hmap_sum2, Finset.card_map, Finset.card_map]
    exact hA_prod_nonsat B' hB'_sub hB'_sz B_s hBs_sub hBs_sz

end Papers.arxiv_2210_07196
