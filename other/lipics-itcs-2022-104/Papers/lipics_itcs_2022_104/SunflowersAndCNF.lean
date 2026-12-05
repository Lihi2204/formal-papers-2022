module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shachar Lovett, Raghu Meka, Ian Mertz,
   Toniann Pitassi, Jiapeng Zhang, "Lifting with Sunflowers", lipics-itcs-2022-104, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2022.104. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.Sunflower
public import PaperLib.Combinatorics.SetFamily.RobustSunflower
public import PaperLib.Combinatorics.SetFamily.SpreadLemma
public import Papers.lipics_itcs_2022_104.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sunflowers, Monotonization of CNFs, and Full-Range Lemmas

This module formalizes the sunflower lemmas, CNF monotonization, and full-range index-gadget
lemmas from Lovett–Meka–Mertz–Pitassi–Zhang, *Lifting with Sunflowers* (ITCS 2022), under
standard Lean axioms:

* **Lemma 5** (Sunflower Lemma): counterexample to the non-strict boundary `s! (k - 1)^s ≤ |ℱ|`
  (`lemma5_sunflower_counterexample`) and sharp strict-inequality theorem
  (`lemma5_sunflower_sharp`).
* **Lemma 6** (Robust Sunflower Lemma): `lemma6_robust_sunflower` and
  `lemma6_robust_sunflower_logb`.
* **Lemma 7** (Blockwise Robust Sunflower Lemma): spreadness of blockwise min-entropy set systems
  (`isSpread_of_systemHasBlockwiseMinEntropy`), `lemma7_blockwise_robust_sunflower_explicit`,
  `lemma7_blockwise_robust_sunflower`, and `lemma7_blockwise_robust_sunflower_logb`.
* **Claim 8** (Monotonization of CNFs): `claim8_monotonize_cnf` and the avoidance counting bridge
  `card_avoid_assignments_le_allTrue`.
* **Full-Range Master Lemma, Lemma 12, and Lemma 21**: `fullRange_master`, `lemma12_full_range`,
  `lemma12_full_range_n11`, `lemma21_d_full_range`, and `lemma21_d_full_range_of_pow`.
-/

public section

namespace Papers.lipics_itcs_2022_104

open Finset

/-! ### Section 1: Lemma 5 (Sunflower Lemma) -/

/-- Counterexample showing that the non-strict inequality `s! (k - 1)^s ≤ |ℱ|` in Lemma 5 does
not guarantee a `k`-petal sunflower: for `s = 1`, `k = 2`, and `ℱ = {{0}}` over `Fin 1`, we have
`s! (k - 1)^s = 1 ≤ |ℱ|`, yet `ℱ` contains no `2`-petal sunflower. -/
theorem lemma5_sunflower_counterexample :
    ∃ (s k : ℕ) (ℱ : Finset (Finset (Fin 1))),
      1 ≤ s ∧ 2 ≤ k ∧
      (∀ γ ∈ ℱ, #γ ≤ s) ∧
      s.factorial * (k - 1) ^ s ≤ #ℱ ∧
      ¬ Cslib.ContainsSunflower k ℱ := by
  refine ⟨1, 2, {{(0 : Fin 1)}}, le_rfl, le_rfl, ?_, ?_, ?_⟩
  · intro γ hγ
    simp only [mem_singleton] at hγ
    simp [hγ]
  · simp
  · rintro ⟨S, hSsub, hScard, _⟩
    have hle : #S ≤ #({{(0 : Fin 1)}} : Finset (Finset (Fin 1))) := card_le_card hSsub
    simp [hScard] at hle

/-- **Lemma 5** (Sunflower Lemma, sharp strict-inequality form): if every `γ ∈ ℱ` has size at most
`s` and `s! (k - 1)^s < |ℱ|`, then `ℱ` contains a sunflower with `k` petals. -/
theorem lemma5_sunflower_sharp {U : Type*} [DecidableEq U] {s k : ℕ}
    {ℱ : Finset (Finset U)} (hcard : ∀ γ ∈ ℱ, #γ ≤ s)
    (hsize : s.factorial * (k - 1) ^ s < #ℱ) :
    Cslib.ContainsSunflower k ℱ := by
  refine Cslib.containsSunflower_of_forall_card_le k s ℱ hcard ?_
  have hcomm : Cslib.sunflowerBound k s = s.factorial * (k - 1) ^ s := by
    simp [Cslib.sunflowerBound, Nat.mul_comm]
  omega

/-! ### Section 2: Lemma 6 (Robust Sunflower Lemma) -/

/-- **Lemma 6** (Robust Sunflower Lemma, natural-log form): there exists an absolute constant
`K > 0` such that any family `ℱ` of sets of size at most `s ≥ 1` with
`|ℱ| ≥ (K log(s / κ))^s` (for `0 < κ ≤ 1/2`) contains a `κ`-robust sunflower. -/
theorem lemma6_robust_sunflower.{u} :
    ∃ K : ℝ, 0 < K ∧ ∀ {U : Type u} [Fintype U] [DecidableEq U] {s : ℕ} {κ : ℝ}
      {ℱ : Finset (Finset U)}, 1 ≤ s → 0 < κ → κ ≤ 1 / 2 →
        (∀ γ ∈ ℱ, #γ ≤ s) →
        (K * Real.log ((s : ℝ) / κ)) ^ s ≤ (#ℱ : ℝ) →
        ∃ 𝒮 ⊆ ℱ, PaperLib.SetFamily.IsRobustSunflower κ 𝒮 :=
  PaperLib.SetFamily.exists_robustSunflower_of_card_le.{u}

/-- **Lemma 6** (Robust Sunflower Lemma, base-2 log corollary). -/
theorem lemma6_robust_sunflower_logb.{u} :
    ∃ K : ℝ, 0 < K ∧ ∀ {U : Type u} [Fintype U] [DecidableEq U] {s : ℕ} {κ : ℝ}
      {ℱ : Finset (Finset U)}, 1 ≤ s → 0 < κ → κ ≤ 1 / 2 →
        (∀ γ ∈ ℱ, #γ ≤ s) →
        (K * Real.logb 2 ((s : ℝ) / κ)) ^ s ≤ (#ℱ : ℝ) →
        ∃ 𝒮 ⊆ ℱ, PaperLib.SetFamily.IsRobustSunflower κ 𝒮 := by
  obtain ⟨K₀, hK₀, hRS⟩ := lemma6_robust_sunflower.{u}
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨K₀ * Real.log 2, mul_pos hK₀ hlog2,
    fun {U} _ _ {s} {κ} {ℱ} h1 hκ0 hκ1 hcard hsize => ?_⟩
  refine hRS h1 hκ0 hκ1 hcard ?_
  have heq : K₀ * Real.log 2 * Real.logb 2 ((s : ℝ) / κ) = K₀ * Real.log ((s : ℝ) / κ) := by
    rw [Real.logb]
    field_simp
  rwa [heq] at hsize

/-! ### Section 3: Lemma 7 (Blockwise Robust Sunflower Lemma) -/

/-- Universal constant `K_sun` for the blockwise robust sunflower lemma and full-range lemmas,
defined from `PaperLib.SetFamily.spread_lemma` with a factor of `4` to absorb `p = 1/2`,
`s ↦ s + 1`, and `κ ∈ (1/2, 1]`. -/
noncomputable def K_sun : ℝ := max 4 (4 * PaperLib.SetFamily.spread_lemma.{0}.choose)

/-- Base-2 logarithm constant `K_sun_logb = K_sun * log 2`. -/
noncomputable def K_sun_logb : ℝ := K_sun * Real.log 2

/-- Positivity of `K_sun`. -/
theorem K_sun_pos : 0 < K_sun := by
  unfold K_sun
  exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)

/-- Lower bound `4 ≤ K_sun`. -/
theorem four_le_K_sun : 4 ≤ K_sun := by
  unfold K_sun
  exact le_max_left _ _

/-- Positivity of `K_sun_logb`. -/
theorem K_sun_logb_pos : 0 < K_sun_logb := by
  unfold K_sun_logb
  exact mul_pos K_sun_pos (Real.log_pos one_lt_two)

/-- Conversion between `K_sun * Real.log x` and `K_sun_logb * Real.logb 2 x`. -/
theorem K_sun_mul_log (x : ℝ) : K_sun * Real.log x = K_sun_logb * Real.logb 2 x := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [K_sun_logb, Real.logb]
  field_simp

/-- Monotonicity of `IsSatisfying` in the error parameter `κ`. -/
theorem isSatisfying_mono_kappa {U : Type*} [Fintype U] {p κ₁ κ₂ : ℝ}
    {ℱ : Finset (Finset U)} (hκ : κ₁ ≤ κ₂) (h : IsSatisfying p κ₁ ℱ) :
    IsSatisfying p κ₂ ℱ :=
  h.trans hκ

private theorem bernoulliWeight_half_eq {U : Type*} [Fintype U] (W : Finset U) :
    PaperLib.SetFamily.bernoulliWeight Finset.univ (1 / 2) W = ((2 : ℝ) ^ Fintype.card U)⁻¹ := by
  have h := PaperLib.SetFamily.mul_bernoulliWeight_one_div (Finset.univ : Finset U)
    (k := (2 : ℝ)) (by norm_num) (Finset.subset_univ W)
  rw [Finset.card_univ, show (2 : ℝ) - 1 = 1 by norm_num, one_pow] at h
  exact eq_inv_of_mul_eq_one_right h

private theorem bernoulliMissProb_half_eq {U : Type*} [Fintype U] [DecidableEq U]
    (ℱ : Finset (Finset U)) :
    PaperLib.SetFamily.bernoulliMissProb Finset.univ (1 / 2) ℱ =
      ∑ W : Finset U, if ∀ S ∈ ℱ, ¬ S ⊆ W then
        PaperLib.SetFamily.bernoulliWeight Finset.univ (1 / 2) W else 0 := by
  have h := PaperLib.SetFamily.mul_bernoulliMissProb (Finset.univ : Finset U) (1 / 2) 1 ℱ
  simpa [Finset.powerset_univ] using h

private theorem isSatisfying_iff_le {U : Type*} [Fintype U] {p κ : ℝ}
    {ℱ : Finset (Finset U)} :
    IsSatisfying p κ ℱ ↔
      1 - BooleanFunction.pBiasedMeasure p (BooleanFunction.upperClosureFamily ℱ) ≤ κ :=
  Iff.rfl

private theorem mem_marginalFilter_iff {N m : ℕ} {ℱ : Finset (Finset (Pointer N m))}
    {I : Finset (Fin N)} {γ : Finset (Pointer N m)} :
    γ ∈ marginalFilter ℱ I ↔ γ ∈ ℱ ∧ ∀ i ∈ I, ∃ a : Fin m, (i, a) ∈ γ :=
  Finset.mem_filter

/-- Exact identification between `1 - BooleanFunction.pBiasedMeasure (1/2) (upperClosureFamily ℱ)`
and `PaperLib.SetFamily.bernoulliMissProb Finset.univ (1/2) ℱ`. -/
private theorem one_sub_pBiasedMeasure_half_eq_bernoulliMissProb {U : Type*} [Fintype U]
    [DecidableEq U] (ℱ : Finset (Finset U)) :
    1 - BooleanFunction.pBiasedMeasure (1 / 2) (BooleanFunction.upperClosureFamily ℱ) =
      PaperLib.SetFamily.bernoulliMissProb Finset.univ (1 / 2) ℱ := by
  classical
  rw [BooleanFunction.pBiasedMeasure_def, bernoulliMissProb_half_eq]
  have hSum : ∑ W : Finset U, PaperLib.SetFamily.bernoulliWeight Finset.univ (1 / 2) W = 1 := by
    simpa [Finset.powerset_univ] using
      PaperLib.SetFamily.sum_bernoulliWeight (Finset.univ : Finset U) (1 / 2)
  rw [sub_eq_iff_eq_add, ← Finset.sum_add_distrib]
  refine hSum.symm.trans (Finset.sum_congr rfl fun W _ => ?_)
  have hW : BooleanFunction.pBiasedWeight (1 / 2) W =
      PaperLib.SetFamily.bernoulliWeight Finset.univ (1 / 2) W := by
    rw [BooleanFunction.pBiasedWeight_def, bernoulliWeight_half_eq,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, ← pow_add,
      Nat.add_sub_of_le (Finset.card_le_univ W), one_div, inv_pow]
  have hMem : W ∈ BooleanFunction.upperClosureFamily ℱ ↔ ¬ ∀ S ∈ ℱ, ¬ S ⊆ W := by
    simp [BooleanFunction.mem_upperClosureFamily_iff]
  split_ifs with h1 h2 h2
  · exact absurd h1 (hMem.mp h2)
  · rw [add_zero]
  · rw [zero_add, hW]
  · exact absurd (hMem.mpr h1) h2

/-- Every nonempty block-respecting set system with blockwise min-entropy `h` is `2^h`-spread. -/
theorem isSpread_of_systemHasBlockwiseMinEntropy {N m : ℕ} {h : ℝ}
    {ℱ : Finset (Finset (Pointer N m))}
    (hBR : IsBlockRespectingSystem ℱ)
    (hEnt : SystemHasBlockwiseMinEntropy h ℱ) :
    PaperLib.SetFamily.IsSpread ((2 : ℝ) ^ h) ℱ := by
  classical
  intro Z
  by_cases hZ : Z = ∅
  · subst hZ
    simp
  · by_cases hFilt : (ℱ.filter fun S => Z ⊆ S).Nonempty
    · obtain ⟨γ₀, hγ₀⟩ := hFilt
      obtain ⟨hγ₀ℱ, hZsub⟩ := Finset.mem_filter.mp hγ₀
      have hZbr : IsBlockRespecting Z := fun p hp q hq h1 =>
        hBR γ₀ hγ₀ℱ p (hZsub hp) q (hZsub hq) h1
      have hZne : Z.Nonempty := Finset.nonempty_iff_ne_empty.mpr hZ
      obtain ⟨p₀, hp₀⟩ := hZne
      let I : Finset (Fin N) := Z.image Prod.fst
      have hIne : I.Nonempty := ⟨p₀.1, Finset.mem_image_of_mem Prod.fst hp₀⟩
      have hIcard : #I = #Z := by
        refine Finset.card_image_of_injOn fun p hp q hq h1 => ?_
        exact Prod.ext h1 (hZbr p hp q hq h1)
      let α : Fin N → Fin m := fun i =>
        if hi : ∃ a : Fin m, (i, a) ∈ Z then hi.choose else p₀.2
      have hZeq : Z = pointerSet I α := by
        ext p
        rw [mem_pointerSet]
        constructor
        · intro hp
          have hex : ∃ a : Fin m, (p.1, a) ∈ Z := ⟨p.2, hp⟩
          refine ⟨Finset.mem_image_of_mem Prod.fst hp, ?_⟩
          simp only [α, hex, ↓reduceDIte]
          exact hZbr (p.1, hex.choose) hex.choose_spec p hp rfl
        · rintro ⟨hpI, hαp⟩
          obtain ⟨q, hqZ, hq1⟩ := Finset.mem_image.mp hpI
          have hex : ∃ a : Fin m, (p.1, a) ∈ Z := ⟨q.2, by rwa [← hq1]⟩
          have hspec : (p.1, α p.1) ∈ Z := by
            simp only [α, hex, ↓reduceDIte]
            exact hex.choose_spec
          cases p
          simpa [hαp] using hspec
      have hFiltEq : ℱ.filter (fun S => Z ⊆ S) =
          (marginalFilter ℱ I).filter fun γ => pointerSet I α ⊆ γ := by
        ext γ
        simp only [Finset.mem_filter, mem_marginalFilter_iff, hZeq]
        constructor
        · rintro ⟨hγℱ, hsub⟩
          refine ⟨⟨hγℱ, fun i hi => ⟨α i, hsub (mem_pointerSet.mpr ⟨hi, rfl⟩)⟩⟩, hsub⟩
        · rintro ⟨⟨hγℱ, _⟩, hsub⟩
          exact ⟨hγℱ, hsub⟩
      have hBound := hEnt I hIne α
      have hMargLe : (#(marginalFilter ℱ I) : ℝ) ≤ (#ℱ : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ ℱ)
      rw [hFiltEq, ← hIcard]
      exact hBound.trans hMargLe
    · have hEmpty : ℱ.filter (fun S => Z ⊆ S) = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hFilt
      rw [hEmpty, Finset.card_empty, Nat.cast_zero, zero_mul]
      exact Nat.cast_nonneg _

/-- When `ℱ` is nonempty and every set has size at most `1`, `ℱ` is `(1 / 2, 1 / 2)`-satisfying. -/
private theorem isSatisfying_half_of_card_le_one {U : Type*} [Fintype U]
    {ℱ : Finset (Finset U)} (hNe : ℱ.Nonempty) (hCard : ∀ γ ∈ ℱ, #γ ≤ 1) :
    IsSatisfying (1 / 2) (1 / 2) ℱ := by
  classical
  obtain ⟨γ₀, hγ₀⟩ := hNe
  have hγ₀le : #γ₀ ≤ 1 := hCard γ₀ hγ₀
  have hSub : BooleanFunction.principalUpper γ₀ ⊆ BooleanFunction.upperClosureFamily ℱ :=
    fun W hW => ⟨γ₀, hγ₀, hW⟩
  have hHalfIcc : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hMono : BooleanFunction.pBiasedMeasure (1 / 2) (BooleanFunction.principalUpper γ₀) ≤
      BooleanFunction.pBiasedMeasure (1 / 2) (BooleanFunction.upperClosureFamily ℱ) :=
    BooleanFunction.pBiasedMeasure_mono hHalfIcc hSub
  rw [BooleanFunction.pBiasedMeasure_principalUpper] at hMono
  have hPow : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ #γ₀ := by
    interval_cases #γ₀ <;> norm_num
  rw [isSatisfying_iff_le]
  linarith

/-- Helper: for `1 ≤ s` and `0 < κ ≤ 1/2`, `log((s + 1) / κ) ≤ 2 * log(s / κ)`. -/
private theorem log_succ_div_le_two_mul_log {s : ℕ} {κ : ℝ}
    (hs : 1 ≤ s) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 2) :
    Real.log (((s + 1 : ℕ) : ℝ) / κ) ≤ 2 * Real.log ((s : ℝ) / κ) := by
  have hsReal : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hLeSq : ((s + 1 : ℕ) : ℝ) / κ ≤ ((s : ℝ) / κ) ^ 2 := by
    calc ((s + 1 : ℕ) : ℝ) / κ ≤ (2 * (s : ℝ)) / κ :=
          div_le_div_of_nonneg_right (by push_cast; linarith) hκ0.le
      _ = (2 * κ) * (s : ℝ) / (κ * κ) := by field_simp
      _ ≤ (s : ℝ) * (s : ℝ) / (κ * κ) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
      _ = ((s : ℝ) / κ) ^ 2 := by rw [sq, div_mul_div_comm]
  simpa [Real.log_pow] using Real.log_le_log (by positivity) hLeSq

/-- **Lemma 7** (Blockwise Robust Sunflower Lemma, explicit constant `K_sun` form): if `ℱ` is a
nonempty block-respecting set system of sets of size at most `s ≥ 1` with blockwise min-entropy
`h` satisfying `K_sun * log(s / κ) ≤ 2^h` (for `0 < κ ≤ 1`), then `ℱ` is `(1/2, κ)`-satisfying. -/
theorem lemma7_blockwise_robust_sunflower_explicit {N m s : ℕ} {h κ : ℝ}
    {ℱ : Finset (Finset (Pointer N m))}
    (hs : 1 ≤ s) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hBR : IsBlockRespectingSystem ℱ) (hNe : ℱ.Nonempty)
    (hCard : ∀ γ ∈ ℱ, #γ ≤ s)
    (hEnt : SystemHasBlockwiseMinEntropy h ℱ)
    (hH : K_sun * Real.log ((s : ℝ) / κ) ≤ (2 : ℝ) ^ h) :
    IsSatisfying (1 / 2) κ ℱ := by
  have hSpread : PaperLib.SetFamily.IsSpread ((2 : ℝ) ^ h) ℱ :=
    isSpread_of_systemHasBlockwiseMinEntropy hBR hEnt
  set K₀ := PaperLib.SetFamily.spread_lemma.{0}.choose
  obtain ⟨hK₀pos, hSpreadLemma⟩ := PaperLib.SetFamily.spread_lemma.{0}.choose_spec
  have h4K₀ : 4 * K₀ ≤ K_sun := by
    unfold K_sun
    exact le_max_right _ _
  by_cases hκHalf : κ ≤ 1 / 2
  · have hLogNonneg : 0 ≤ Real.log ((s : ℝ) / κ) := by
      apply Real.log_nonneg
      rw [one_le_div hκ0]
      have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      linarith
    have hr : K₀ * (1 / (1 / 2 : ℝ)) * Real.log (((s + 1 : ℕ) : ℝ) / κ) ≤ (2 : ℝ) ^ h := by
      calc K₀ * (1 / (1 / 2 : ℝ)) * Real.log (((s + 1 : ℕ) : ℝ) / κ)
          ≤ (2 * K₀) * (2 * Real.log ((s : ℝ) / κ)) := by
            rw [show K₀ * (1 / (1 / 2 : ℝ)) = 2 * K₀ by ring]
            exact mul_le_mul_of_nonneg_left (log_succ_div_le_two_mul_log hs hκ0 hκHalf)
              (by positivity)
        _ = (4 * K₀) * Real.log ((s : ℝ) / κ) := by ring
        _ ≤ K_sun * Real.log ((s : ℝ) / κ) :=
            mul_le_mul_of_nonneg_right h4K₀ hLogNonneg
        _ ≤ (2 : ℝ) ^ h := hH
    have hMiss := hSpreadLemma (Finset.univ : Finset (Pointer N m)) ℱ (s + 1)
      (p := 1 / 2) (ε := κ) (r := (2 : ℝ) ^ h)
      hNe (fun _ _ => Finset.subset_univ _) (fun γ hγ => (hCard γ hγ).trans (Nat.le_succ s))
      (by omega) (by norm_num) le_rfl hκ0 hκHalf hr hSpread
    rw [isSatisfying_iff_le]
    rwa [one_sub_pBiasedMeasure_half_eq_bernoulliMissProb]
  · push Not at hκHalf
    by_cases hs1 : s = 1
    · subst hs1
      exact isSatisfying_mono_kappa hκHalf.le (isSatisfying_half_of_card_le_one hNe hCard)
    · have hs2 : 2 ≤ s := by omega
      have hsReal : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
      have hRatioSq : (s : ℝ) / (1 / 2) ≤ ((s : ℝ) / κ) ^ 2 := by
        have hsLe : (s : ℝ) ≤ (s : ℝ) / κ := by
          rw [le_div_iff₀ hκ0]
          nlinarith
        calc (s : ℝ) / (1 / 2) = 2 * (s : ℝ) := by ring
          _ ≤ (s : ℝ) * (s : ℝ) := by nlinarith
          _ ≤ ((s : ℝ) / κ) * ((s : ℝ) / κ) :=
              mul_le_mul hsLe hsLe (by positivity) (by positivity)
          _ = ((s : ℝ) / κ) ^ 2 := (sq _).symm
      have hLogBound : Real.log ((s : ℝ) / (1 / 2)) ≤ 2 * Real.log ((s : ℝ) / κ) := by
        simpa [Real.log_pow] using Real.log_le_log (by positivity) hRatioSq
      have hLogNonneg : 0 ≤ Real.log ((s : ℝ) / κ) := by
        apply Real.log_nonneg
        rw [one_le_div hκ0]
        linarith
      have hr : K₀ * (1 / (1 / 2 : ℝ)) * Real.log ((s : ℝ) / (1 / 2)) ≤ (2 : ℝ) ^ h := by
        calc K₀ * (1 / (1 / 2 : ℝ)) * Real.log ((s : ℝ) / (1 / 2))
            ≤ (2 * K₀) * (2 * Real.log ((s : ℝ) / κ)) := by
              rw [show K₀ * (1 / (1 / 2 : ℝ)) = 2 * K₀ by ring]
              exact mul_le_mul_of_nonneg_left hLogBound (by positivity)
          _ = (4 * K₀) * Real.log ((s : ℝ) / κ) := by ring
          _ ≤ K_sun * Real.log ((s : ℝ) / κ) := mul_le_mul_of_nonneg_right h4K₀ hLogNonneg
          _ ≤ (2 : ℝ) ^ h := hH
      have hMiss := hSpreadLemma (Finset.univ : Finset (Pointer N m)) ℱ s
        (p := 1 / 2) (ε := 1 / 2) (r := (2 : ℝ) ^ h)
        hNe (fun _ _ => Finset.subset_univ _) hCard hs2
        (by norm_num) le_rfl (by norm_num) le_rfl hr hSpread
      have hHalfSat : IsSatisfying (1 / 2) (1 / 2) ℱ := by
        rw [isSatisfying_iff_le]
        rwa [one_sub_pBiasedMeasure_half_eq_bernoulliMissProb]
      exact isSatisfying_mono_kappa hκHalf.le hHalfSat

/-- **Lemma 7** (Blockwise Robust Sunflower Lemma, natural-log existential form). -/
theorem lemma7_blockwise_robust_sunflower :
    ∃ K : ℝ, 0 < K ∧ ∀ {N m s : ℕ} {h κ : ℝ} {ℱ : Finset (Finset (Pointer N m))},
      1 ≤ s → 0 < κ → κ ≤ 1 →
      IsBlockRespectingSystem ℱ → ℱ.Nonempty →
      (∀ γ ∈ ℱ, #γ ≤ s) →
      SystemHasBlockwiseMinEntropy h ℱ →
      K * Real.log ((s : ℝ) / κ) ≤ (2 : ℝ) ^ h →
      IsSatisfying (1 / 2) κ ℱ :=
  ⟨K_sun, K_sun_pos, fun hs hκ0 hκ1 hBR hNe hCard hEnt hH =>
    lemma7_blockwise_robust_sunflower_explicit hs hκ0 hκ1 hBR hNe hCard hEnt hH⟩

/-- **Lemma 7** (Blockwise Robust Sunflower Lemma, base-2 log form matching the paper statement):
there exists `K > 0` such that if `ℱ` is a nonempty block-respecting set system of sets of size at
most `s ≥ 1` with blockwise min-entropy `h ≥ log₂(K log₂(s / κ))`, then `ℱ` is
`(1/2, κ)`-satisfying. -/
theorem lemma7_blockwise_robust_sunflower_logb :
    ∃ K : ℝ, 0 < K ∧ ∀ {N m s : ℕ} {h κ : ℝ} {ℱ : Finset (Finset (Pointer N m))},
      1 ≤ s → 0 < κ → κ ≤ 1 →
      IsBlockRespectingSystem ℱ → ℱ.Nonempty →
      (∀ γ ∈ ℱ, #γ ≤ s) →
      SystemHasBlockwiseMinEntropy h ℱ →
      Real.logb 2 (K * Real.logb 2 ((s : ℝ) / κ)) ≤ h →
      IsSatisfying (1 / 2) κ ℱ := by
  refine ⟨K_sun_logb, K_sun_logb_pos, fun {N m s h κ ℱ} hs hκ0 hκ1 hBR hNe hCard hEnt hH => ?_⟩
  by_cases hEq : (s : ℝ) / κ = 1
  · have hs1 : s = 1 := by
      have hs1' : (s : ℝ) = κ := (div_eq_one_iff_eq hκ0.ne').mp hEq
      have hsLe1 : (s : ℝ) ≤ 1 := hs1' ▸ hκ1
      have hsGe1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      exact_mod_cast le_antisymm hsLe1 hsGe1
    have hκEq1 : κ = 1 := by
      have hs1' : (s : ℝ) = κ := (div_eq_one_iff_eq hκ0.ne').mp hEq
      simpa [hs1] using hs1'.symm
    subst hs1 hκEq1
    exact isSatisfying_mono_kappa (by norm_num : (1 / 2 : ℝ) ≤ 1)
      (isSatisfying_half_of_card_le_one hNe hCard)
  · have hGt1 : 1 < (s : ℝ) / κ := by
      have hGe1 : 1 ≤ (s : ℝ) / κ := by
        rw [one_le_div hκ0]
        have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
        exact hκ1.trans hs1
      exact lt_of_le_of_ne hGe1 (Ne.symm hEq)
    have hLogPos : 0 < Real.logb 2 ((s : ℝ) / κ) := Real.logb_pos one_lt_two hGt1
    have hArgPos : 0 < K_sun_logb * Real.logb 2 ((s : ℝ) / κ) :=
      mul_pos K_sun_logb_pos hLogPos
    have hPowLe : K_sun_logb * Real.logb 2 ((s : ℝ) / κ) ≤ (2 : ℝ) ^ h := by
      calc K_sun_logb * Real.logb 2 ((s : ℝ) / κ)
          = (2 : ℝ) ^ Real.logb 2 (K_sun_logb * Real.logb 2 ((s : ℝ) / κ)) :=
            (Real.rpow_logb zero_lt_two (by norm_num) hArgPos).symm
        _ ≤ (2 : ℝ) ^ h := Real.rpow_le_rpow_of_exponent_le one_le_two hH
    rw [← K_sun_mul_log] at hPowLe
    exact lemma7_blockwise_robust_sunflower_explicit hs hκ0 hκ1 hBR hNe hCard hEnt hPowLe

/-! ### Section 4: Claim 8 (Monotonization of CNFs) -/

private theorem nonTautClause_eval_eq {n : ℕ} (C : NonTautClause n) (x : Fin n → Bool) :
    C.eval x = decide ((∃ i ∈ C.pos, x i = true) ∨ (∃ i ∈ C.neg, x i = false)) := rfl

private theorem nonTautClause_monotonize_pos {n : ℕ} (C : NonTautClause n) :
    C.monotonize.pos = ∅ := rfl

private theorem nonTautClause_monotonize_neg {n : ℕ} (C : NonTautClause n) :
    C.monotonize.neg = C.pos ∪ C.neg := rfl

private theorem evalCNF_eq_all {n : ℕ} (Φ : CNF n) (x : Fin n → Bool) :
    evalCNF Φ x = Φ.all fun C => C.eval x := rfl

private theorem monotonizeCNF_eq_map {n : ℕ} (Φ : CNF n) :
    monotonizeCNF Φ = Φ.map NonTautClause.monotonize := rfl

/-- Replace any positive occurrence of variable `k` in clause `C` with the negative literal
`¬x_k`. -/
private def NonTautClause.monotonizeAt {n : ℕ} (k : Fin n) (C : NonTautClause n) :
    NonTautClause n where
  pos := C.pos.erase k
  neg := if k ∈ C.pos then insert k C.neg else C.neg
  disjoint_pos_neg := by
    split_ifs
    · rw [Finset.disjoint_insert_right]
      exact ⟨Finset.notMem_erase k C.pos, C.disjoint_pos_neg.mono_left (Finset.erase_subset k _)⟩
    · exact C.disjoint_pos_neg.mono_left (Finset.erase_subset k _)

/-- Replace positive occurrences of variable `k` in every clause of a CNF. -/
private def monotonizeCNFAt {n : ℕ} (k : Fin n) (Φ : CNF n) : CNF n :=
  Φ.map (NonTautClause.monotonizeAt k)

/-- Replace positive occurrences of every variable in `S` with negative literals in clause `C`. -/
private def NonTautClause.monotonizeOn {n : ℕ} (S : Finset (Fin n)) (C : NonTautClause n) :
    NonTautClause n where
  pos := C.pos \ S
  neg := C.neg ∪ (C.pos ∩ S)
  disjoint_pos_neg := by
    rw [Finset.disjoint_union_right]
    refine ⟨C.disjoint_pos_neg.mono_left Finset.sdiff_subset, ?_⟩
    exact Finset.disjoint_left.mpr fun i hi1 hi2 =>
      (Finset.mem_sdiff.mp hi1).2 (Finset.mem_inter.mp hi2).2

private theorem NonTautClause.monotonizeOn_empty {n : ℕ} (C : NonTautClause n) :
    C.monotonizeOn ∅ = C := by
  ext i <;> simp [NonTautClause.monotonizeOn]

private theorem NonTautClause.monotonizeOn_univ {n : ℕ} (C : NonTautClause n) :
    C.monotonizeOn Finset.univ = C.monotonize := by
  ext i <;>
    simp [NonTautClause.monotonizeOn, nonTautClause_monotonize_pos,
      nonTautClause_monotonize_neg, or_comm]

private theorem NonTautClause.monotonizeOn_insert {n : ℕ} (k : Fin n) (S : Finset (Fin n))
    (C : NonTautClause n) :
    C.monotonizeOn (insert k S) = (C.monotonizeOn S).monotonizeAt k := by
  ext i
  · simp [NonTautClause.monotonizeOn, NonTautClause.monotonizeAt, and_assoc, and_comm]
  · simp only [NonTautClause.monotonizeOn, NonTautClause.monotonizeAt]
    by_cases hk : k ∈ C.pos \ S
    · simp only [hk, ↓reduceIte, Finset.mem_insert, Finset.mem_union, Finset.mem_inter]
      have hkPos : k ∈ C.pos := (Finset.mem_sdiff.mp hk).1
      constructor
      · rintro (hiNeg | ⟨hiPos, hiEq | hiS⟩)
        · exact Or.inr (Or.inl hiNeg)
        · exact Or.inl hiEq
        · exact Or.inr (Or.inr ⟨hiPos, hiS⟩)
      · rintro (hiEq | hiNeg | ⟨hiPos, hiS⟩)
        · exact Or.inr ⟨hiEq ▸ hkPos, Or.inl hiEq⟩
        · exact Or.inl hiNeg
        · exact Or.inr ⟨hiPos, Or.inr hiS⟩
    · simp only [hk, ↓reduceIte, Finset.mem_union, Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro (hiNeg | ⟨hiPos, hiEq | hiS⟩)
        · exact Or.inl hiNeg
        · have hkS : k ∈ S := by
            by_contra hkNotS
            exact hk (Finset.mem_sdiff.mpr ⟨hiEq ▸ hiPos, hkNotS⟩)
          exact Or.inr ⟨hiPos, hiEq ▸ hkS⟩
        · exact Or.inr ⟨hiPos, hiS⟩
      · rintro (hiNeg | ⟨hiPos, hiS⟩)
        · exact Or.inl hiNeg
        · exact Or.inr ⟨hiPos, Or.inr hiS⟩

private theorem eval_monotonizeAt_false_of_true {n : ℕ} (k : Fin n) (C : NonTautClause n)
    (x : Fin n → Bool) :
    (C.monotonizeAt k).eval (Function.update x k true) = true →
      (C.monotonizeAt k).eval (Function.update x k false) = true := by
  rw [nonTautClause_eval_eq, decide_eq_true_eq, nonTautClause_eval_eq, decide_eq_true_eq]
  simp only [NonTautClause.monotonizeAt]
  rintro (⟨i, hiPos, hxi⟩ | ⟨i, hiNeg, hxi⟩)
  · have hik : i ≠ k := Finset.ne_of_mem_erase hiPos
    refine Or.inl ⟨i, hiPos, ?_⟩
    simpa [Function.update, hik] using hxi
  · by_cases hik : i = k
    · subst hik
      exact Or.inr ⟨i, hiNeg, by simp⟩
    · refine Or.inr ⟨i, hiNeg, ?_⟩
      simpa [Function.update, hik] using hxi

private theorem eval_orig_of_monotonizeAt_false {n : ℕ} (k : Fin n) (C : NonTautClause n)
    (x : Fin n → Bool)
    (h0 : (C.monotonizeAt k).eval (Function.update x k false) = false) :
    C.eval (Function.update x k false) = false ∧ C.eval (Function.update x k true) = false := by
  rw [nonTautClause_eval_eq, decide_eq_false_iff_not] at h0
  rw [nonTautClause_eval_eq, decide_eq_false_iff_not, nonTautClause_eval_eq,
    decide_eq_false_iff_not]
  simp only [not_or, not_exists, not_and, NonTautClause.monotonizeAt] at h0 ⊢
  obtain ⟨hPos0, hNeg0⟩ := h0
  have hkNotPos : k ∉ C.pos := by
    intro hkPos
    have hkIn : k ∈ if k ∈ C.pos then insert k C.neg else C.neg := by simp [hkPos]
    exact hNeg0 k hkIn (by simp)
  have hkNotNeg : k ∉ C.neg := by
    intro hkNeg
    have hkIn : k ∈ if k ∈ C.pos then insert k C.neg else C.neg := by simp [hkNotPos, hkNeg]
    exact hNeg0 k hkIn (by simp)
  constructor
  · refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have hik : i ≠ k := fun h => hkNotPos (h ▸ hi)
      exact hPos0 i (Finset.mem_erase.mpr ⟨hik, hi⟩)
    · exact hNeg0 i (by simp [hkNotPos, hi])
  · refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have hik : i ≠ k := fun h => hkNotPos (h ▸ hi)
      simpa [Function.update, hik] using hPos0 i (Finset.mem_erase.mpr ⟨hik, hi⟩)
    · have hik : i ≠ k := fun h => hkNotNeg (h ▸ hi)
      simpa [Function.update, hik] using hNeg0 i (by simp [hkNotPos, hi])

private theorem eval_orig_not_both_true_of_monotonizeAt_true_false {n : ℕ} (k : Fin n)
    (C : NonTautClause n) (x : Fin n → Bool)
    (h1 : (C.monotonizeAt k).eval (Function.update x k true) = false) :
    C.eval (Function.update x k false) = false ∨ C.eval (Function.update x k true) = false := by
  rw [nonTautClause_eval_eq, decide_eq_false_iff_not] at h1
  rw [nonTautClause_eval_eq, decide_eq_false_iff_not, nonTautClause_eval_eq,
    decide_eq_false_iff_not]
  simp only [not_or, not_exists, not_and, NonTautClause.monotonizeAt] at h1 ⊢
  obtain ⟨hPos1, hNeg1⟩ := h1
  by_cases hkPos : k ∈ C.pos
  · left
    have hkNotNeg : k ∉ C.neg := Finset.disjoint_left.mp C.disjoint_pos_neg hkPos
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · by_cases hik : i = k
      · subst hik
        simp
      · simpa [Function.update, hik] using hPos1 i (Finset.mem_erase.mpr ⟨hik, hi⟩)
    · have hik : i ≠ k := fun h => hkNotNeg (h ▸ hi)
      simpa [Function.update, hik] using hNeg1 i (by simp [hkPos, hi])
  · right
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have hik : i ≠ k := fun h => hkPos (h ▸ hi)
      exact hPos1 i (Finset.mem_erase.mpr ⟨hik, hi⟩)
    · exact hNeg1 i (by simp [hkPos, hi])

private theorem pointwise_monotonizeCNFAt {n : ℕ} (k : Fin n) (Φ : CNF n) (x : Fin n → Bool) :
    (if evalCNF Φ (Function.update x k false) = true then 1 else 0) +
      (if evalCNF Φ (Function.update x k true) = true then 1 else 0) ≤
    (if evalCNF (monotonizeCNFAt k Φ) (Function.update x k false) = true then 1 else 0) +
      (if evalCNF (monotonizeCNFAt k Φ) (Function.update x k true) = true then 1 else 0) := by
  cases hM1 : evalCNF (monotonizeCNFAt k Φ) (Function.update x k true)
  · cases hM0 : evalCNF (monotonizeCNFAt k Φ) (Function.update x k false)
    · simp only [evalCNF_eq_all, monotonizeCNFAt, List.all_eq_false, List.mem_map] at hM0
      obtain ⟨_, ⟨C, hC, rfl⟩, hCfalse⟩ := hM0
      have hBoth := eval_orig_of_monotonizeAt_false k C x (by simpa using hCfalse)
      have hΦ0 : evalCNF Φ (Function.update x k false) = false := by
        simp only [evalCNF_eq_all, List.all_eq_false]
        exact ⟨C, hC, by simp [hBoth.1]⟩
      have hΦ1 : evalCNF Φ (Function.update x k true) = false := by
        simp only [evalCNF_eq_all, List.all_eq_false]
        exact ⟨C, hC, by simp [hBoth.2]⟩
      simp [hΦ0, hΦ1]
    · simp only [evalCNF_eq_all, monotonizeCNFAt, List.all_eq_false, List.mem_map] at hM1
      obtain ⟨_, ⟨C, hC, rfl⟩, hCfalse⟩ := hM1
      rcases eval_orig_not_both_true_of_monotonizeAt_true_false k C x (by simpa using hCfalse)
          with h0 | h1
      · have hΦ0 : evalCNF Φ (Function.update x k false) = false := by
          simp only [evalCNF_eq_all, List.all_eq_false]
          exact ⟨C, hC, by simp [h0]⟩
        simp only [hΦ0, Bool.false_eq_true, ↓reduceIte, zero_add, add_zero]
        split_ifs <;> omega
      · have hΦ1 : evalCNF Φ (Function.update x k true) = false := by
          simp only [evalCNF_eq_all, List.all_eq_false]
          exact ⟨C, hC, by simp [h1]⟩
        simp only [hΦ1, Bool.false_eq_true, ↓reduceIte, add_zero]
        split_ifs <;> omega
  · have hM0 : evalCNF (monotonizeCNFAt k Φ) (Function.update x k false) = true := by
      simp only [evalCNF_eq_all, monotonizeCNFAt, List.all_eq_true, List.mem_map] at hM1 ⊢
      rintro _ ⟨C, hC, rfl⟩
      exact eval_monotonizeAt_false_of_true k C x (hM1 _ ⟨C, hC, rfl⟩)
    simp only [hM0, ↓reduceIte]
    split_ifs <;> omega

private theorem two_mul_card_filter_eq_sum_pair {n : ℕ} (k : Fin n)
    (P : (Fin n → Bool) → Prop) [DecidablePred P] :
    2 * #(Finset.univ.filter P) =
      ∑ x : Fin n → Bool,
        ((if P (Function.update x k false) then 1 else 0) +
          (if P (Function.update x k true) then 1 else 0)) := by
  let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun x => Function.update x k (!x k)
      invFun := fun x => Function.update x k (!x k)
      left_inv := fun x => by
        funext i
        by_cases hi : i = k
        · subst hi
          simp
        · simp [Function.update, hi]
      right_inv := fun x => by
        funext i
        by_cases hi : i = k
        · subst hi
          simp
        · simp [Function.update, hi] }
  have hCard : #(Finset.univ.filter P) = ∑ x : Fin n → Bool, if P x then 1 else 0 := by
    rw [Finset.card_filter]
  have hFlip : (∑ x : Fin n → Bool, if P x then 1 else 0) =
      ∑ x : Fin n → Bool, if P (flip x) then 1 else 0 :=
    (Equiv.sum_comp flip (fun x => if P x then 1 else 0)).symm
  calc 2 * #(Finset.univ.filter P)
      = (∑ x : Fin n → Bool, if P x then 1 else 0) +
          ∑ x : Fin n → Bool, if P (flip x) then 1 else 0 := by
        rw [hCard, two_mul, ← hFlip]
    _ = ∑ x : Fin n → Bool, ((if P x then 1 else 0) + (if P (flip x) then 1 else 0)) := by
        rw [Finset.sum_add_distrib]
    _ = ∑ x : Fin n → Bool,
          ((if P (Function.update x k false) then 1 else 0) +
            (if P (Function.update x k true) then 1 else 0)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        cases hx : x k
        · have h1 : Function.update x k false = x := by
            funext i
            by_cases hi : i = k
            · subst hi; simp [hx]
            · simp [Function.update, hi]
          have h2 : flip x = Function.update x k true := by
            simp [flip, hx]
          rw [h1, h2]
        · have h1 : Function.update x k true = x := by
            funext i
            by_cases hi : i = k
            · subst hi; simp [hx]
            · simp [Function.update, hi]
          have h2 : flip x = Function.update x k false := by
            simp [flip, hx]
          rw [h1, h2, add_comm]

private theorem card_evalCNF_le_monotonizeCNFAt {n : ℕ} (k : Fin n) (Φ : CNF n) :
    #{x : Fin n → Bool | evalCNF Φ x = true} ≤
      #{x : Fin n → Bool | evalCNF (monotonizeCNFAt k Φ) x = true} := by
  have h2 : 2 * #{x : Fin n → Bool | evalCNF Φ x = true} ≤
      2 * #{x : Fin n → Bool | evalCNF (monotonizeCNFAt k Φ) x = true} := by
    rw [two_mul_card_filter_eq_sum_pair k, two_mul_card_filter_eq_sum_pair k]
    exact Finset.sum_le_sum fun x _ => pointwise_monotonizeCNFAt k Φ x
  omega

/-- **Claim 8** (Monotonization of CNFs): replacing every positive literal `x_i` in a
non-tautological CNF `Φ` with `¬x_i` never decreases the number of satisfying assignments. -/
theorem claim8_monotonize_cnf {n : ℕ} (Φ : CNF n) :
    #{x : Fin n → Bool | evalCNF Φ x = true} ≤
      #{x : Fin n → Bool | evalCNF (monotonizeCNF Φ) x = true} := by
  have hStep : ∀ S : Finset (Fin n),
      #{x : Fin n → Bool | evalCNF Φ x = true} ≤
        #{x : Fin n → Bool | evalCNF (Φ.map (NonTautClause.monotonizeOn S)) x = true} := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have hMap : Φ.map (NonTautClause.monotonizeOn ∅) = Φ := by
        rw [show NonTautClause.monotonizeOn ∅ = id from funext NonTautClause.monotonizeOn_empty,
          List.map_id]
      rw [hMap]
    | @insert k S _ ih =>
      have hMap : Φ.map (NonTautClause.monotonizeOn (insert k S)) =
          monotonizeCNFAt k (Φ.map (NonTautClause.monotonizeOn S)) := by
        simp only [monotonizeCNFAt, List.map_map]
        refine List.map_congr_left fun C _ => ?_
        exact NonTautClause.monotonizeOn_insert k S C
      rw [hMap]
      exact ih.trans (card_evalCNF_le_monotonizeCNFAt k _)
  have hUniv : Φ.map (NonTautClause.monotonizeOn Finset.univ) = monotonizeCNF Φ := by
    rw [monotonizeCNF_eq_map]
    refine List.map_congr_left fun C _ => ?_
    exact NonTautClause.monotonizeOn_univ C
  simpa [hUniv] using hStep Finset.univ

/-- Avoidance-counting bridge from Claim 8: the number of `y : Fin n → Fin m → Bool` avoiding
target patterns `(I_x x, p_x x, β_x x)` for every `x ∈ X` is maximized when all targets are the
all-`true` pattern. -/
theorem card_avoid_assignments_le_allTrue {α : Type*} {n m : ℕ}
    (X : Finset α) (I_x : α → Finset (Fin n)) (p_x : α → Fin n → Fin m)
    (β_x : α → Fin n → Bool) :
    #{y : Fin n → Fin m → Bool | ∀ x ∈ X, ∃ i ∈ I_x x, y i (p_x x i) = !(β_x x i)} ≤
      #{y : Fin n → Fin m → Bool | ∀ x ∈ X, ∃ i ∈ I_x x, y i (p_x x i) = false} := by
  classical
  let e : Fin n × Fin m ≃ Fin (n * m) := finProdFinEquiv
  let mkClause : α → NonTautClause (n * m) := fun x =>
    { pos := ((I_x x).filter fun i => β_x x i = false).image fun i => e (i, p_x x i)
      neg := ((I_x x).filter fun i => β_x x i = true).image fun i => e (i, p_x x i)
      disjoint_pos_neg := by
        rw [Finset.disjoint_left]
        intro k hkPos hkNeg
        obtain ⟨i₁, hi₁, h1⟩ := Finset.mem_image.mp hkPos
        obtain ⟨i₂, hi₂, h2⟩ := Finset.mem_image.mp hkNeg
        have hEq : (i₁, p_x x i₁) = (i₂, p_x x i₂) := e.injective (h1.trans h2.symm)
        have hiEq : i₁ = i₂ := (Prod.mk.inj hEq).1
        have hFalse : β_x x i₁ = false := (Finset.mem_filter.mp hi₁).2
        have hTrue : β_x x i₂ = true := (Finset.mem_filter.mp hi₂).2
        rw [hiEq] at hFalse
        exact Bool.false_ne_true (hFalse.symm.trans hTrue) }
  let Φ : CNF (n * m) := X.toList.map mkClause
  let toVec : (Fin n → Fin m → Bool) ≃ (Fin (n * m) → Bool) :=
    { toFun := fun y k => y (e.symm k).1 (e.symm k).2
      invFun := fun z i a => z (e (i, a))
      left_inv := fun y => by funext i a; simp
      right_inv := fun z => by funext k; simp }
  have hEvalOrig : ∀ y : Fin n → Fin m → Bool,
      evalCNF Φ (toVec y) = true ↔ ∀ x ∈ X, ∃ i ∈ I_x x, y i (p_x x i) = !(β_x x i) := by
    intro y
    simp only [evalCNF_eq_all, Φ, List.all_eq_true, List.mem_map, Finset.mem_toList]
    constructor
    · intro h x hx
      have hC := h (mkClause x) ⟨x, hx, rfl⟩
      rw [nonTautClause_eval_eq, decide_eq_true_eq] at hC
      simp only [mkClause, Finset.mem_image, Finset.mem_filter] at hC
      rcases hC with ⟨k, ⟨i, ⟨hiI, hβ⟩, rfl⟩, hyk⟩ | ⟨k, ⟨i, ⟨hiI, hβ⟩, rfl⟩, hyk⟩
      · refine ⟨i, hiI, ?_⟩
        simp only [toVec, Equiv.coe_fn_mk, Equiv.symm_apply_apply] at hyk
        simp [hβ, hyk]
      · refine ⟨i, hiI, ?_⟩
        simp only [toVec, Equiv.coe_fn_mk, Equiv.symm_apply_apply] at hyk
        simp [hβ, hyk]
    · rintro h _ ⟨x, hx, rfl⟩
      obtain ⟨i, hiI, hyi⟩ := h x hx
      rw [nonTautClause_eval_eq, decide_eq_true_eq]
      simp only [mkClause, Finset.mem_image, Finset.mem_filter]
      cases hβ : β_x x i
      · left
        refine ⟨e (i, p_x x i), ⟨i, ⟨hiI, hβ⟩, rfl⟩, ?_⟩
        simpa [toVec, hβ] using hyi
      · right
        refine ⟨e (i, p_x x i), ⟨i, ⟨hiI, hβ⟩, rfl⟩, ?_⟩
        simpa [toVec, hβ] using hyi
  have hEvalMon : ∀ y : Fin n → Fin m → Bool,
      evalCNF (monotonizeCNF Φ) (toVec y) = true ↔
        ∀ x ∈ X, ∃ i ∈ I_x x, y i (p_x x i) = false := by
    intro y
    simp only [evalCNF_eq_all, monotonizeCNF_eq_map, Φ, List.map_map, List.all_eq_true,
      List.mem_map, Finset.mem_toList]
    constructor
    · intro h x hx
      have hC := h ((mkClause x).monotonize) ⟨x, hx, rfl⟩
      rw [nonTautClause_eval_eq, decide_eq_true_eq] at hC
      simp only [nonTautClause_monotonize_pos, nonTautClause_monotonize_neg,
        Finset.notMem_empty, false_and, exists_false, false_or, Finset.mem_union,
        mkClause, Finset.mem_image, Finset.mem_filter] at hC
      rcases hC with ⟨k, ⟨i, ⟨hiI, _⟩, rfl⟩ | ⟨i, ⟨hiI, _⟩, rfl⟩, hyk⟩
      · refine ⟨i, hiI, ?_⟩
        simpa [toVec] using hyk
      · refine ⟨i, hiI, ?_⟩
        simpa [toVec] using hyk
    · rintro h _ ⟨x, hx, rfl⟩
      obtain ⟨i, hiI, hyi⟩ := h x hx
      dsimp only [Function.comp_apply]
      rw [nonTautClause_eval_eq, decide_eq_true_eq]
      simp only [nonTautClause_monotonize_pos, nonTautClause_monotonize_neg,
        Finset.notMem_empty, false_and, exists_false, false_or, Finset.mem_union,
        mkClause, Finset.mem_image, Finset.mem_filter]
      refine ⟨e (i, p_x x i), ?_, by simpa [toVec] using hyi⟩
      cases hβ : β_x x i
      · exact Or.inl ⟨i, ⟨hiI, hβ⟩, rfl⟩
      · exact Or.inr ⟨i, ⟨hiI, hβ⟩, rfl⟩
  have hCardOrig :
      #{y : Fin n → Fin m → Bool | ∀ x ∈ X, ∃ i ∈ I_x x, y i (p_x x i) = !(β_x x i)} =
      #{z : Fin (n * m) → Bool | evalCNF Φ z = true} := by
    refine Finset.card_bij (fun y _ => toVec y)
      (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hEvalOrig y).mpr (Finset.mem_filter.mp hy).2⟩)
      (fun _ _ _ _ h => toVec.injective h)
      (fun z hz => ⟨toVec.symm z, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hEvalOrig (toVec.symm z)).mp (by simpa using (Finset.mem_filter.mp hz).2)⟩,
        toVec.apply_symm_apply z⟩)
  have hCardMon :
      #{y : Fin n → Fin m → Bool | ∀ x ∈ X, ∃ i ∈ I_x x, y i (p_x x i) = false} =
      #{z : Fin (n * m) → Bool | evalCNF (monotonizeCNF Φ) z = true} := by
    refine Finset.card_bij (fun y _ => toVec y)
      (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hEvalMon y).mpr (Finset.mem_filter.mp hy).2⟩)
      (fun _ _ _ _ h => toVec.injective h)
      (fun z hz => ⟨toVec.symm z, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hEvalMon (toVec.symm z)).mp (by simpa using (Finset.mem_filter.mp hz).2)⟩,
        toVec.apply_symm_apply z⟩)
  rw [hCardOrig, hCardMon]
  exact claim8_monotonize_cnf Φ

/-! ### Section 5: Full-Range Master Lemma, Lemma 12, and Lemma 21 -/

/-- Weighted/multiset spreadness miss-probability bound: lifts an indexed family `(X, S)`
satisfying weighted `r`-spreadness to a simple `r`-spread family on `U ⊕ ({x // x ∈ X} × Fin M)`
and applies `PaperLib.SetFamily.spread_lemma`. -/
private theorem weighted_isSpread_miss_le {α U : Type} [Fintype U] [DecidableEq U]
    {X : Finset α} {S : α → Finset U} {s : ℕ} {κ r : ℝ}
    (hXne : X.Nonempty) (hs : 1 ≤ s) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 2)
    (hCard : ∀ x ∈ X, #(S x) ≤ s)
    (hSpread : ∀ T : Finset U, (#(X.filter fun x => T ⊆ S x) : ℝ) * r ^ #T ≤ (#X : ℝ))
    (hr : K_sun * Real.log ((s : ℝ) / κ) ≤ r) :
    (#(Finset.univ.filter fun y : U → Bool => ∀ x ∈ X, ∃ u ∈ S x, y u = false) : ℝ) ≤
      κ * (2 : ℝ) ^ Fintype.card U := by
  classical
  set K₀ := PaperLib.SetFamily.spread_lemma.{0}.choose
  obtain ⟨hK₀pos, hSpreadLemma⟩ := PaperLib.SetFamily.spread_lemma.{0}.choose_spec
  have h4K₀ : 4 * K₀ ≤ K_sun := by
    unfold K_sun
    exact le_max_right _ _
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2GeHalf : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [one_div, Real.log_inv] at h
    linarith
  have hsReal : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hRatioGe2 : (2 : ℝ) ≤ (s : ℝ) / κ := by
    rw [le_div_iff₀ hκ0]
    linarith
  have hLogGe : Real.log 2 ≤ Real.log ((s : ℝ) / κ) := Real.log_le_log zero_lt_two hRatioGe2
  have hLogNonneg : 0 ≤ Real.log ((s : ℝ) / κ) := hlog2.le.trans hLogGe
  have hrGe1 : (1 : ℝ) ≤ r := by
    have h2 : (2 : ℝ) ≤ r := by
      calc (2 : ℝ) = 4 * (1 / 2 : ℝ) := by norm_num
        _ ≤ K_sun * Real.log 2 := mul_le_mul four_le_K_sun hlog2GeHalf (by norm_num) K_sun_pos.le
        _ ≤ K_sun * Real.log ((s : ℝ) / κ) :=
            mul_le_mul_of_nonneg_left hLogGe K_sun_pos.le
        _ ≤ r := hr
    linarith
  have hrPos : 0 < r := by linarith
  have hrSucc : K₀ * (1 / (1 / 2 : ℝ)) * Real.log (((s + 1 : ℕ) : ℝ) / κ) ≤ r := by
    calc K₀ * (1 / (1 / 2 : ℝ)) * Real.log (((s + 1 : ℕ) : ℝ) / κ)
        ≤ (2 * K₀) * (2 * Real.log ((s : ℝ) / κ)) := by
          rw [show K₀ * (1 / (1 / 2 : ℝ)) = 2 * K₀ by ring]
          exact mul_le_mul_of_nonneg_left (log_succ_div_le_two_mul_log hs hκ0 hκ1) (by positivity)
      _ = (4 * K₀) * Real.log ((s : ℝ) / κ) := by ring
      _ ≤ K_sun * Real.log ((s : ℝ) / κ) := mul_le_mul_of_nonneg_right h4K₀ hLogNonneg
      _ ≤ r := hr
  let M : ℕ := max 1 (Nat.ceil r ^ (s + 1))
  have hMpos : 0 < M := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hMge : r ^ (s + 1) ≤ (M : ℝ) := by
    have h1 : r ≤ (Nat.ceil r : ℝ) := Nat.le_ceil r
    have h2 : r ^ (s + 1) ≤ ((Nat.ceil r ^ (s + 1) : ℕ) : ℝ) := by
      push_cast
      exact pow_le_pow_left₀ hrPos.le h1 (s + 1)
    exact h2.trans (by exact_mod_cast le_max_right 1 (Nat.ceil r ^ (s + 1)))
  let V := {x // x ∈ X} × Fin M
  let liftSet : V → Finset (U ⊕ V) := fun v =>
    (S v.1.1).map ⟨Sum.inl, Sum.inl_injective⟩ ∪ {Sum.inr v}
  have hLiftInj : Function.Injective liftSet := by
    intro v₁ v₂ hEq
    have hMem : Sum.inr v₁ ∈ liftSet v₂ := by
      rw [← hEq]
      exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
    simp only [liftSet, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
      Finset.mem_singleton] at hMem
    rcases hMem with ⟨_, _, hAbs⟩ | hEqInr
    · cases hAbs
    · exact Sum.inr.inj hEqInr
  let ℒ : Finset (Finset (U ⊕ V)) := Finset.univ.image liftSet
  have hℒcard : #ℒ = #X * M := by
    rw [Finset.card_image_of_injective _ hLiftInj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_coe, Fintype.card_fin]
  have hℒne : ℒ.Nonempty := by
    rw [← Finset.card_pos, hℒcard]
    exact Nat.mul_pos hXne.card_pos hMpos
  have hℒsize : ∀ A ∈ ℒ, #A ≤ s + 1 := by
    intro A hA
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hA
    have hDisj : Disjoint ((S v.1.1).map ⟨Sum.inl, Sum.inl_injective⟩) {Sum.inr v} := by
      rw [Finset.disjoint_singleton_right, Finset.mem_map]
      rintro ⟨_, _, hAbs⟩
      cases hAbs
    rw [Finset.card_union_of_disjoint hDisj, Finset.card_map, Finset.card_singleton]
    exact Nat.add_le_add_right (hCard v.1.1 v.1.2) 1
  have hℒspread : PaperLib.SetFamily.IsSpread r ℒ := by
    intro T'
    by_cases hFiltNe : (ℒ.filter fun A => T' ⊆ A).Nonempty
    · obtain ⟨A₀, hA₀⟩ := hFiltNe
      obtain ⟨hA₀ℒ, hT'A₀⟩ := Finset.mem_filter.mp hA₀
      obtain ⟨v₀, _, rfl⟩ := Finset.mem_image.mp hA₀ℒ
      have hT'le : #T' ≤ s + 1 :=
        (Finset.card_le_card hT'A₀).trans (hℒsize _ hA₀ℒ)
      by_cases hHasInr : ∃ v : V, Sum.inr v ∈ T'
      · obtain ⟨v₁, hv₁⟩ := hHasInr
        have hv1eq : v₁ = v₀ := by
          have hMem := hT'A₀ hv₁
          simp only [liftSet, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
            Finset.mem_singleton] at hMem
          rcases hMem with ⟨_, _, hAbs⟩ | hEq
          · cases hAbs
          · exact Sum.inr.inj hEq
        subst hv1eq
        have hFiltSub : ℒ.filter (fun A => T' ⊆ A) ⊆ {liftSet v₁} := by
          intro A hA
          obtain ⟨hAℒ, hT'A⟩ := Finset.mem_filter.mp hA
          obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hAℒ
          have hMem := hT'A hv₁
          simp only [liftSet, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
            Finset.mem_singleton] at hMem
          rcases hMem with ⟨_, _, hAbs⟩ | hEq
          · cases hAbs
          · rw [Finset.mem_singleton, Sum.inr.inj hEq]
        have hFiltCardLe : ((ℒ.filter fun A => T' ⊆ A).card : ℝ) ≤ 1 := by
          exact_mod_cast (Finset.card_le_card hFiltSub).trans_eq (Finset.card_singleton _)
        have hPowLe : r ^ #T' ≤ r ^ (s + 1) := pow_le_pow_right₀ hrGe1 hT'le
        have hXge1 : (1 : ℝ) ≤ (#X : ℝ) := by exact_mod_cast hXne.card_pos
        have hMleℒ : (M : ℝ) ≤ (#ℒ : ℝ) := by
          rw [hℒcard, Nat.cast_mul]
          nlinarith [show (0 : ℝ) ≤ (M : ℝ) by positivity]
        calc ((ℒ.filter fun A => T' ⊆ A).card : ℝ) * r ^ #T'
            ≤ 1 * r ^ (s + 1) :=
              mul_le_mul hFiltCardLe hPowLe (pow_nonneg hrPos.le _) zero_le_one
          _ = r ^ (s + 1) := one_mul _
          _ ≤ (#ℒ : ℝ) := hMge.trans hMleℒ
      · push Not at hHasInr
        let T : Finset U := Finset.univ.filter fun u => Sum.inl u ∈ T'
        have hT'eq : T' = T.map ⟨Sum.inl, Sum.inl_injective⟩ := by
          ext z
          cases z with
          | inl u => simp [T]
          | inr v => simp [hHasInr v]
        have hT'card : #T' = #T := by rw [hT'eq, Finset.card_map]
        have hFiltCard : #(ℒ.filter fun A => T' ⊆ A) = #(X.filter fun x => T ⊆ S x) * M := by
          have h1 : #(ℒ.filter fun A => T' ⊆ A) =
              #(Finset.univ.filter fun v : V => T ⊆ S v.1.1) := by
            refine Finset.card_bij' (fun A _ =>
                if h : ∃ v : V, liftSet v = A then h.choose else v₀)
              (fun v _ => liftSet v)
              (fun A hA => ?_) (fun v hv => ?_) (fun A hA => ?_) (fun v _ => ?_)
            · obtain ⟨hAℒ, hT'A⟩ := Finset.mem_filter.mp hA
              obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hAℒ
              have hex : ∃ w : V, liftSet w = liftSet v := ⟨v, rfl⟩
              have hch : hex.choose = v := hLiftInj hex.choose_spec
              simp only [hex, ↓reduceDIte, hch, Finset.mem_filter, Finset.mem_univ, true_and]
              intro u hu
              have hIn : Sum.inl u ∈ liftSet v := hT'A (by rw [hT'eq]; simp [hu])
              simp only [liftSet, Finset.mem_union, Finset.mem_map,
                Function.Embedding.coeFn_mk, Finset.mem_singleton] at hIn
              rcases hIn with ⟨u', hu', hEq⟩ | hAbs
              · exact Sum.inl.inj hEq ▸ hu'
              · cases hAbs
            · have hvSub : T ⊆ S v.1.1 := (Finset.mem_filter.mp hv).2
              refine Finset.mem_filter.mpr
                ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
              rw [hT'eq]
              intro z hz
              obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hz
              exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨u, hvSub hu, rfl⟩)
            · obtain ⟨hAℒ, _⟩ := Finset.mem_filter.mp hA
              obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hAℒ
              have hex : ∃ w : V, liftSet w = liftSet v := ⟨v, rfl⟩
              simp only [hex, ↓reduceDIte]
              exact hex.choose_spec
            · have hex : ∃ w : V, liftSet w = liftSet v := ⟨v, rfl⟩
              simp only [hex, ↓reduceDIte]
              exact hLiftInj hex.choose_spec
          rw [h1]
          have h2 : (Finset.univ.filter fun v : V => T ⊆ S v.1.1) =
              (Finset.univ.filter fun x : {x // x ∈ X} => T ⊆ S x.1) ×ˢ
                (Finset.univ : Finset (Fin M)) := by
            dsimp only [V]
            ext ⟨x, j⟩
            simp
          rw [h2, Finset.card_product, Finset.card_univ, Fintype.card_fin]
          congr 1
          refine Finset.card_bij (fun x _ => x.1)
            (fun x hx => Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, rfl⟩)
        rw [hFiltCard, hℒcard, hT'card, Nat.cast_mul, Nat.cast_mul]
        calc (#(X.filter fun x => T ⊆ S x) : ℝ) * (M : ℝ) * r ^ #T
            = ((#(X.filter fun x => T ⊆ S x) : ℝ) * r ^ #T) * (M : ℝ) := by ring
          _ ≤ (#X : ℝ) * (M : ℝ) :=
              mul_le_mul_of_nonneg_right (hSpread T) (Nat.cast_nonneg M)
    · have hEmpty : ℒ.filter (fun A => T' ⊆ A) = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hFiltNe
      rw [hEmpty, Finset.card_empty, Nat.cast_zero, zero_mul]
      exact Nat.cast_nonneg _
  have hMiss := hSpreadLemma (Finset.univ : Finset (U ⊕ V)) ℒ (s + 1)
    (p := 1 / 2) (ε := κ) (r := r)
    hℒne (fun _ _ => Finset.subset_univ _) hℒsize (by omega)
    (by norm_num) le_rfl hκ0 hκ1 hrSucc hℒspread
  have hMissEq : PaperLib.SetFamily.bernoulliMissProb (Finset.univ : Finset (U ⊕ V)) (1 / 2) ℒ =
      (#(Finset.univ.filter fun W' : Finset (U ⊕ V) => ∀ A ∈ ℒ, ¬ A ⊆ W') : ℝ) /
        (2 : ℝ) ^ Fintype.card (U ⊕ V) := by
    rw [bernoulliMissProb_half_eq]
    simp_rw [bernoulliWeight_half_eq]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [hMissEq] at hMiss
  have hSubMiss :
      #(Finset.univ.filter fun z : U ⊕ V → Bool =>
          ∀ x ∈ X, ∃ u ∈ S x, z (Sum.inl u) = false) ≤
      #(Finset.univ.filter fun W' : Finset (U ⊕ V) => ∀ A ∈ ℒ, ¬ A ⊆ W') := by
    have hEq1 :
        #(Finset.univ.filter fun z : U ⊕ V → Bool =>
            ∀ x ∈ X, ∃ u ∈ S x, z (Sum.inl u) = false) =
        #(Finset.univ.filter fun W' : Finset (U ⊕ V) =>
            ∀ x ∈ X, ∃ u ∈ S x, Sum.inl u ∉ W') := by
      refine Finset.card_bij' (fun z _ => Finset.univ.filter fun w => z w = true)
        (fun W' _ w => decide (w ∈ W'))
        (fun z hz => ?_) (fun W' hW' => ?_)
        (fun z _ => by funext w; simp) (fun W' _ => by ext w; simp)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        intro x hx
        obtain ⟨u, hu, hzu⟩ := hz x hx
        exact ⟨u, hu, by simp [hzu]⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hW' ⊢
        intro x hx
        obtain ⟨u, hu, huW⟩ := hW' x hx
        exact ⟨u, hu, by simp [huW]⟩
    rw [hEq1]
    refine Finset.card_le_card fun W' hW' => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hW' ⊢
    intro A hA hAW'
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨u, hu, huNot⟩ := hW' v.1.1 v.1.2
    exact huNot (hAW' (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨u, hu, rfl⟩)))
  have hCardFactor :
      #(Finset.univ.filter fun z : U ⊕ V → Bool =>
          ∀ x ∈ X, ∃ u ∈ S x, z (Sum.inl u) = false) =
      #(Finset.univ.filter fun y : U → Bool => ∀ x ∈ X, ∃ u ∈ S x, y u = false) *
        2 ^ Fintype.card V := by
    let eSum : (U ⊕ V → Bool) ≃ (U → Bool) × (V → Bool) :=
      { toFun := fun z => (fun u => z (Sum.inl u), fun v => z (Sum.inr v))
        invFun := fun p => Sum.elim p.1 p.2
        left_inv := fun z => by funext w; cases w <;> rfl
        right_inv := fun p => by cases p; rfl }
    have h1 :
        #(Finset.univ.filter fun z : U ⊕ V → Bool =>
            ∀ x ∈ X, ∃ u ∈ S x, z (Sum.inl u) = false) =
        #((Finset.univ.filter fun y : U → Bool => ∀ x ∈ X, ∃ u ∈ S x, y u = false) ×ˢ
            (Finset.univ : Finset (V → Bool))) := by
      refine Finset.card_bij (fun z _ => eSum z) (fun z hz => ?_)
        (fun _ _ _ _ h => eSum.injective h) (fun p hp => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hz ⊢
        exact ⟨hz, trivial⟩
      · refine ⟨eSum.symm p, ?_, eSum.apply_symm_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hp ⊢
        exact hp.1
    rw [h1, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
  have hPowUV : (0 : ℝ) < (2 : ℝ) ^ Fintype.card (U ⊕ V) := by positivity
  have hBoundUV :
      (#(Finset.univ.filter fun y : U → Bool => ∀ x ∈ X, ∃ u ∈ S x, y u = false) : ℝ) *
        (2 : ℝ) ^ Fintype.card V ≤ κ * ((2 : ℝ) ^ Fintype.card U * (2 : ℝ) ^ Fintype.card V) := by
    rw [div_le_iff₀ hPowUV] at hMiss
    have hCast :
        (#(Finset.univ.filter fun y : U → Bool => ∀ x ∈ X, ∃ u ∈ S x, y u = false) : ℝ) *
          (2 : ℝ) ^ Fintype.card V ≤
        (#(Finset.univ.filter fun W' : Finset (U ⊕ V) => ∀ A ∈ ℒ, ¬ A ⊆ W') : ℝ) := by
      have hNat := hCardFactor ▸ hSubMiss
      exact_mod_cast hNat
    rw [Fintype.card_sum, pow_add] at hMiss
    exact hCast.trans hMiss
  have hPowV : (0 : ℝ) < (2 : ℝ) ^ Fintype.card V := by positivity
  exact le_of_mul_le_mul_right (by linarith) hPowV

/-- **Full-Range Master Lemma** (unifying Lemma 12 and Lemma 21): if `X ⊆ [m]^n` is nonempty with
blockwise min-entropy `h` on `F ⊆ [n]`, `K_sun * log(s / κ) ≤ 2^h` (for `1 ≤ s`, `0 < κ ≤ 1/2`),
and `|Y| > κ * 2^{m n}`, then there exists `x* ∈ X` attaining every Boolean pattern `β` on every
subset `J' ⊆ F` of size at most `s`. -/
theorem fullRange_master {n m s : ℕ} {h κ : ℝ} {F : Finset (Fin n)}
    {X : Finset (Fin n → Fin m)} {Y : Finset (Fin n → Fin m → Bool)}
    (hXne : X.Nonempty) (hEnt : HasBlockwiseMinEntropy h F X)
    (hs : 1 ≤ s) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 2)
    (hH : K_sun * Real.log ((s : ℝ) / κ) ≤ (2 : ℝ) ^ h)
    (hY : κ * (2 : ℝ) ^ (m * n) < (#Y : ℝ)) :
    ∃ x ∈ X, ∀ (J' : Finset (Fin n)), J' ⊆ F → #J' ≤ s →
      ∀ β : Fin n → Bool, ∃ y ∈ Y, ∀ i ∈ J', y i (x i) = β i := by
  classical
  by_contra hNo
  push Not at hNo
  let I_x : (Fin n → Fin m) → Finset (Fin n) := fun x =>
    if hx : x ∈ X then (hNo x hx).choose else ∅
  let β_x : (Fin n → Fin m) → Fin n → Bool := fun x =>
    if hx : x ∈ X then (hNo x hx).choose_spec.2.2.choose else fun _ => false
  have hIsub : ∀ x ∈ X, I_x x ⊆ F := fun x hx => by
    simp only [I_x, hx, ↓reduceDIte]
    exact (hNo x hx).choose_spec.1
  have hIcard : ∀ x ∈ X, #(I_x x) ≤ s := fun x hx => by
    simp only [I_x, hx, ↓reduceDIte]
    exact (hNo x hx).choose_spec.2.1
  have hAvoid : ∀ x ∈ X, ∀ y ∈ Y, ∃ i ∈ I_x x, y i (x i) = !(β_x x i) := fun x hx y hy => by
    have hSpec := (hNo x hx).choose_spec.2.2.choose_spec y hy
    obtain ⟨i, hi, hne⟩ := hSpec
    refine ⟨i, by simpa [I_x, hx] using hi, ?_⟩
    have hβeq : β_x x i = (hNo x hx).choose_spec.2.2.choose i := by simp [β_x, hx]
    rw [hβeq]
    cases h1 : y i (x i) <;> cases h2 : (hNo x hx).choose_spec.2.2.choose i <;> simp_all
  have hYsub : Y ⊆ Finset.univ.filter fun y : Fin n → Fin m → Bool =>
      ∀ x ∈ X, ∃ i ∈ I_x x, y i (x i) = !(β_x x i) :=
    fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => hAvoid x hx y hy⟩
  have hYleMon : #Y ≤
      #{y : Fin n → Fin m → Bool | ∀ x ∈ X, ∃ i ∈ I_x x, y i (x i) = false} := by
    have h1 := Finset.card_le_card hYsub
    have h2 : #(Finset.univ.filter fun y : Fin n → Fin m → Bool =>
          ∀ x ∈ X, ∃ i ∈ I_x x, y i (x i) = !(β_x x i)) ≤
        #{y : Fin n → Fin m → Bool | ∀ x ∈ X, ∃ i ∈ I_x x, y i (x i) = false} := by
      convert card_avoid_assignments_le_allTrue X I_x (fun x i => x i) β_x
    exact h1.trans h2
  let S : (Fin n → Fin m) → Finset (Pointer n m) := fun x => pointerSet (I_x x) x
  have hScard : ∀ x ∈ X, #(S x) ≤ s := fun x hx => by
    rw [card_pointerSet]
    exact hIcard x hx
  have hrPos : 0 < (2 : ℝ) ^ h := Real.rpow_pos_of_pos zero_lt_two h
  have hSpread : ∀ T : Finset (Pointer n m),
      (#(X.filter fun x => T ⊆ S x) : ℝ) * ((2 : ℝ) ^ h) ^ #T ≤ (#X : ℝ) := by
    intro T
    by_cases hT : T = ∅
    · subst hT
      simp
    · by_cases hHit : ∃ x ∈ X, T ⊆ S x
      · obtain ⟨x₀, hx₀, hTx₀⟩ := hHit
        have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hT
        let I : Finset (Fin n) := T.image Prod.fst
        have hIne : I.Nonempty := hTne.image Prod.fst
        have hIF : I ⊆ F := by
          intro i hi
          obtain ⟨p, hpT, rfl⟩ := Finset.mem_image.mp hi
          exact hIsub x₀ hx₀ (mem_pointerSet.mp (hTx₀ hpT)).1
        have hIcardEq : #I = #T := by
          refine Finset.card_image_of_injOn fun p hp q hq h1 => ?_
          exact Prod.ext h1 (isBlockRespecting_pointerSet (I_x x₀) x₀ p (hTx₀ hp) q (hTx₀ hq) h1)
        have hFiltSub : X.filter (fun x => T ⊆ S x) ⊆ X.filter (fun x => ∀ i ∈ I, x i = x₀ i) := by
          intro x hx
          obtain ⟨hxX, hTx⟩ := Finset.mem_filter.mp hx
          refine Finset.mem_filter.mpr ⟨hxX, fun i hi => ?_⟩
          obtain ⟨p, hpT, rfl⟩ := Finset.mem_image.mp hi
          have h1 : x p.1 = p.2 := (mem_pointerSet.mp (hTx hpT)).2
          have h2 : x₀ p.1 = p.2 := (mem_pointerSet.mp (hTx₀ hpT)).2
          exact h1.trans h2.symm
        have hEntBound := hEnt I hIF hIne x₀
        rw [← hIcardEq]
        exact (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hFiltSub)
          (pow_nonneg hrPos.le _)).trans hEntBound
      · have hEmpty : X.filter (fun x => T ⊆ S x) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro x hx
          exact fun hSub => hHit ⟨x, hx, hSub⟩
        rw [hEmpty, Finset.card_empty, Nat.cast_zero, zero_mul]
        exact Nat.cast_nonneg _
  have hMiss := weighted_isSpread_miss_le hXne hs hκ0 hκ1 hScard hSpread hH
  have hCardPtr : Fintype.card (Pointer n m) = m * n :=
    (Fintype.card_prod (Fin n) (Fin m)).trans (by simp [Nat.mul_comm])
  rw [hCardPtr] at hMiss
  let toPtr : (Fin n → Fin m → Bool) ≃ (Pointer n m → Bool) :=
    { toFun := fun y p => y p.1 p.2
      invFun := fun z i a => z (i, a)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hCardEq :
      #{y : Fin n → Fin m → Bool | ∀ x ∈ X, ∃ i ∈ I_x x, y i (x i) = false} =
      #(Finset.univ.filter fun z : Pointer n m → Bool => ∀ x ∈ X, ∃ p ∈ S x, z p = false) := by
    refine Finset.card_bij (fun y _ => toPtr y) (fun y hy => ?_)
      (fun _ _ _ _ h => toPtr.injective h) (fun z hz => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      intro x hx
      obtain ⟨i, hi, hyi⟩ := hy x hx
      exact ⟨(i, x i), mem_pointerSet.mpr ⟨hi, rfl⟩, hyi⟩
    · refine ⟨toPtr.symm z, ?_, toPtr.apply_symm_apply z⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      intro x hx
      obtain ⟨p, hpS, hzp⟩ := hz x hx
      obtain ⟨hp1, hp2⟩ := mem_pointerSet.mp hpS
      refine ⟨p.1, hp1, ?_⟩
      simpa [toPtr, hp2] using hzp
  have hYreal : (#Y : ℝ) ≤ κ * (2 : ℝ) ^ (m * n) := by
    have h1 : (#Y : ℝ) ≤
        (#(Finset.univ.filter fun z : Pointer n m → Bool =>
            ∀ x ∈ X, ∃ p ∈ S x, z p = false) : ℝ) := by
      exact_mod_cast hYleMon.trans_eq hCardEq
    exact h1.trans (by convert hMiss)
  linarith

/-- **Lemma 12** (Full Range Lemma, general `(m, δ, c₀, d_Y)` quantitative form): if `2 ≤ m`,
`1 ≤ d_Y`, `X` has blockwise min-entropy `(1 - δ) log₂ m - c₀` on `F`,
`|Y| > 2^{m n - d_Y log₂ m}`, and
`K_sun_logb * 2^{c₀} * (log₂(max n 1) + d_Y log₂ m) ≤ m^{1 - δ}`, then some `x* ∈ X` achieves
every Boolean pattern on `F` across `Y`. -/
theorem lemma12_full_range {n m : ℕ} {δ c₀ d_Y : ℝ} {F : Finset (Fin n)}
    {X : Finset (Fin n → Fin m)} {Y : Finset (Fin n → Fin m → Bool)}
    (hm : 2 ≤ m) (hdY : 1 ≤ d_Y)
    (hXne : X.Nonempty)
    (hEnt : HasBlockwiseMinEntropy ((1 - δ) * Real.logb 2 (m : ℝ) - c₀) F X)
    (hY : (2 : ℝ) ^ ((m * n : ℝ) - d_Y * Real.logb 2 (m : ℝ)) < (#Y : ℝ))
    (hParam : K_sun_logb * (2 : ℝ) ^ c₀ *
      (Real.logb 2 ((max n 1 : ℕ) : ℝ) + d_Y * Real.logb 2 (m : ℝ)) ≤ (m : ℝ) ^ (1 - δ)) :
    ∃ x ∈ X, ∀ β : Fin n → Bool, ∃ y ∈ Y, ∀ i ∈ F, y i (x i) = β i := by
  let s : ℕ := max n 1
  let κ : ℝ := (2 : ℝ) ^ (-(d_Y * Real.logb 2 (m : ℝ)))
  have hs : 1 ≤ s := le_max_right n 1
  have hmReal : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmPos : (0 : ℝ) < (m : ℝ) := by linarith
  have hLogmGe1 : (1 : ℝ) ≤ Real.logb 2 (m : ℝ) := by
    rw [show (1 : ℝ) = Real.logb 2 2 from (Real.logb_self_eq_one one_lt_two).symm]
    exact Real.logb_le_logb_of_le one_lt_two zero_lt_two hmReal
  have hκ0 : 0 < κ := Real.rpow_pos_of_pos zero_lt_two _
  have hκ1 : κ ≤ 1 / 2 := by
    have hExp : -(d_Y * Real.logb 2 (m : ℝ)) ≤ -1 := by nlinarith
    calc κ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hExp
      _ = 1 / 2 := by norm_num
  have hH : K_sun * Real.log ((s : ℝ) / κ) ≤
      (2 : ℝ) ^ ((1 - δ) * Real.logb 2 (m : ℝ) - c₀) := by
    have hsPos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
    rw [K_sun_mul_log, Real.logb_div hsPos.ne' hκ0.ne']
    have hLogκ : Real.logb 2 κ = -(d_Y * Real.logb 2 (m : ℝ)) :=
      Real.logb_rpow zero_lt_two (by norm_num)
    rw [hLogκ, sub_neg_eq_add]
    have hPowM : (2 : ℝ) ^ ((1 - δ) * Real.logb 2 (m : ℝ) - c₀) =
        (m : ℝ) ^ (1 - δ) / (2 : ℝ) ^ c₀ := by
      rw [Real.rpow_sub zero_lt_two, mul_comm (1 - δ), Real.rpow_mul zero_le_two,
        Real.rpow_logb zero_lt_two (by norm_num) hmPos]
    rw [hPowM, le_div_iff₀ (Real.rpow_pos_of_pos zero_lt_two c₀)]
    calc K_sun_logb * (Real.logb 2 (s : ℝ) + d_Y * Real.logb 2 (m : ℝ)) * (2 : ℝ) ^ c₀
        = K_sun_logb * (2 : ℝ) ^ c₀ *
            (Real.logb 2 ((max n 1 : ℕ) : ℝ) + d_Y * Real.logb 2 (m : ℝ)) := by ring
      _ ≤ (m : ℝ) ^ (1 - δ) := hParam
  have hYκ : κ * (2 : ℝ) ^ (m * n) < (#Y : ℝ) := by
    have hEq : κ * (2 : ℝ) ^ (m * n) =
        (2 : ℝ) ^ ((m * n : ℝ) - d_Y * Real.logb 2 (m : ℝ)) := by
      dsimp only [κ]
      rw [← Real.rpow_natCast (2 : ℝ) (m * n), ← Real.rpow_add zero_lt_two]
      push_cast
      ring_nf
    rwa [hEq]
  obtain ⟨x, hxX, hxFull⟩ := fullRange_master hXne hEnt hs hκ0 hκ1 hH hYκ
  have hFcard : #F ≤ s := (Finset.card_le_univ F).trans (by
    rw [Fintype.card_fin]
    exact le_max_left n 1)
  exact ⟨x, hxX, fun β => hxFull F Subset.rfl hFcard β⟩

/-- Elementary polynomial-beats-logarithm threshold: for any `B : ℝ` and `α > 0`, there exists
`M₀ : ℕ` such that `B * log₂ x ≤ x^α` for all `x ≥ M₀`. -/
private theorem exists_mul_logb_le_rpow (B : ℝ) {α : ℝ} (hα : 0 < α) :
    ∃ M₀ : ℕ, 2 ≤ M₀ ∧ ∀ x : ℝ, (M₀ : ℝ) ≤ x → B * Real.logb 2 x ≤ x ^ α := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set a : ℝ := α / 2
  have ha : 0 < a := by positivity
  set C : ℝ := max 1 (B / (a * Real.log 2))
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let M₀ : ℕ := max 2 (Nat.ceil (C ^ (1 / a)))
  refine ⟨M₀, le_max_left _ _, fun x hx => ?_⟩
  have hx2 : (2 : ℝ) ≤ x := le_trans (by exact_mod_cast le_max_left 2 _) hx
  have hxPos : 0 < x := by linarith
  have hxCeil : C ^ (1 / a) ≤ x :=
    (Nat.le_ceil _).trans ((by exact_mod_cast le_max_right 2 _ : _ ≤ (M₀ : ℝ)).trans hx)
  have hClexa : C ≤ x ^ a := by
    have h1 : (C ^ (1 / a)) ^ a ≤ x ^ a := Real.rpow_le_rpow (by positivity) hxCeil ha.le
    rw [← Real.rpow_mul hCpos.le, one_div_mul_cancel ha.ne', Real.rpow_one] at h1
    exact h1
  have hLogLe : a * Real.log x ≤ x ^ a := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxPos a)
    rw [Real.log_rpow hxPos] at h
    linarith
  have hLogNonneg : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hB : B ≤ C * (a * Real.log 2) := by
    have h1 : B / (a * Real.log 2) ≤ C := le_max_right _ _
    exact (div_le_iff₀ (mul_pos ha hlog2)).mp h1
  calc B * Real.logb 2 x
      = B * (Real.log x / Real.log 2) := rfl
    _ ≤ (C * (a * Real.log 2)) * (Real.log x / Real.log 2) :=
        mul_le_mul_of_nonneg_right hB (div_nonneg hLogNonneg hlog2.le)
    _ = C * (a * Real.log x) := by field_simp
    _ ≤ x ^ a * x ^ a :=
        mul_le_mul hClexa hLogLe (mul_nonneg ha.le hLogNonneg) (Real.rpow_pos_of_pos hxPos a).le
    _ = x ^ (a + a) := (Real.rpow_add hxPos a a).symm
    _ = x ^ α := by rw [show a + a = α by dsimp only [a]; ring]

/-- **Lemma 12** (Full Range Lemma, `m ≥ n^{1.1}` threshold corollary matching `paper.md:266`). -/
theorem lemma12_full_range_n11 (c₀ : ℝ) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {n m : ℕ}, N₀ ≤ n → (n : ℝ) ^ (11 / 10 : ℝ) ≤ (m : ℝ) →
      ∀ {F : Finset (Fin n)} {X : Finset (Fin n → Fin m)} {Y : Finset (Fin n → Fin m → Bool)},
        X.Nonempty →
        HasBlockwiseMinEntropy ((1 - 1 / 20) * Real.logb 2 (m : ℝ) - c₀) F X →
        (2 : ℝ) ^ ((m * n : ℝ) - 2 * (n : ℝ) * Real.logb 2 (m : ℝ)) < (#Y : ℝ) →
        ∃ x ∈ X, ∀ β : Fin n → Bool, ∃ y ∈ Y, ∀ i ∈ F, y i (x i) = β i := by
  obtain ⟨M₀, hM₀ge2, hM₀⟩ :=
    exists_mul_logb_le_rpow (3 * K_sun_logb * (2 : ℝ) ^ c₀) (α := (9 / 220 : ℝ)) (by norm_num)
  refine ⟨M₀, hM₀ge2, fun {n m} hn hmn {F X Y} hXne hEnt hY => ?_⟩
  have hn2 : 2 ≤ n := hM₀ge2.trans hn
  have hnReal : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  have hnm : (n : ℝ) ≤ (m : ℝ) := by
    calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ (11 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ ≤ (m : ℝ) := hmn
  have hm2 : 2 ≤ m := by
    have : (2 : ℝ) ≤ (m : ℝ) := hnReal.trans hnm
    exact_mod_cast this
  have hmPos : (0 : ℝ) < (m : ℝ) := by linarith
  have hmGeM₀ : (M₀ : ℝ) ≤ (m : ℝ) := le_trans (by exact_mod_cast hn) hnm
  have hdY : (1 : ℝ) ≤ 2 * (n : ℝ) := by linarith
  have hMaxEq : max n 1 = n := max_eq_left (by omega)
  have hLogLe : Real.logb 2 (n : ℝ) ≤ Real.logb 2 (m : ℝ) :=
    Real.logb_le_logb_of_le one_lt_two hnPos hnm
  have hLogmPos : 0 ≤ Real.logb 2 (m : ℝ) :=
    Real.logb_nonneg one_lt_two (by linarith)
  have hnPow : (n : ℝ) ≤ (m : ℝ) ^ (10 / 11 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hmn (show (0 : ℝ) ≤ 10 / 11 by norm_num)
    rw [← Real.rpow_mul hnPos.le, show (11 / 10 : ℝ) * (10 / 11) = 1 by norm_num,
      Real.rpow_one] at h1
    exact h1
  have hParam : K_sun_logb * (2 : ℝ) ^ c₀ *
      (Real.logb 2 ((max n 1 : ℕ) : ℝ) + 2 * (n : ℝ) * Real.logb 2 (m : ℝ)) ≤
      (m : ℝ) ^ (1 - 1 / 20 : ℝ) := by
    rw [hMaxEq]
    have hSum : Real.logb 2 (n : ℝ) + 2 * (n : ℝ) * Real.logb 2 (m : ℝ) ≤
        3 * (n : ℝ) * Real.logb 2 (m : ℝ) := by
      have h1 : Real.logb 2 (m : ℝ) ≤ (n : ℝ) * Real.logb 2 (m : ℝ) := by nlinarith
      linarith
    have hCoeffPos : 0 ≤ K_sun_logb * (2 : ℝ) ^ c₀ :=
      mul_nonneg K_sun_logb_pos.le (Real.rpow_pos_of_pos zero_lt_two c₀).le
    have hNonnegRhs : 0 ≤ 3 * K_sun_logb * (2 : ℝ) ^ c₀ * Real.logb 2 (m : ℝ) := by
      have h1 : 0 ≤ 3 * K_sun_logb * (2 : ℝ) ^ c₀ := by linarith
      exact mul_nonneg h1 hLogmPos
    calc K_sun_logb * (2 : ℝ) ^ c₀ * (Real.logb 2 (n : ℝ) + 2 * (n : ℝ) * Real.logb 2 (m : ℝ))
        ≤ K_sun_logb * (2 : ℝ) ^ c₀ * (3 * (n : ℝ) * Real.logb 2 (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hSum hCoeffPos
      _ = (n : ℝ) * (3 * K_sun_logb * (2 : ℝ) ^ c₀ * Real.logb 2 (m : ℝ)) := by ring
      _ ≤ (m : ℝ) ^ (10 / 11 : ℝ) * (m : ℝ) ^ (9 / 220 : ℝ) :=
          mul_le_mul hnPow (hM₀ (m : ℝ) hmGeM₀) hNonnegRhs (by positivity)
      _ = (m : ℝ) ^ ((10 / 11 : ℝ) + 9 / 220) := (Real.rpow_add hmPos _ _).symm
      _ = (m : ℝ) ^ (1 - 1 / 20 : ℝ) := by norm_num
  exact lemma12_full_range hm2 hdY hXne hEnt hY hParam

/-- **Lemma 21** (`d`-Full Range Lemma, exact quantitative form): if `2 ≤ m`, `0 ≤ C`, `1 ≤ d`,
`X` has blockwise min-entropy `(1 - δ) log₂ m - c₀` on `F`, `|Y| > 2^{m n - 2 d log₂ m}`, and
`K_sun_logb * 2^{c₀} * ((C + 2) * d * log₂ m) ≤ m^{1 - δ}`, then some `x* ∈ X` achieves every
Boolean pattern on every `J' ⊆ F` of size at most `2^{C d log₂ m}`. -/
theorem lemma21_d_full_range {n m : ℕ} {C d δ c₀ : ℝ} {F : Finset (Fin n)}
    {X : Finset (Fin n → Fin m)} {Y : Finset (Fin n → Fin m → Bool)}
    (hm : 2 ≤ m) (hC : 0 ≤ C) (hd : 1 ≤ d)
    (hXne : X.Nonempty)
    (hEnt : HasBlockwiseMinEntropy ((1 - δ) * Real.logb 2 (m : ℝ) - c₀) F X)
    (hY : (2 : ℝ) ^ ((m * n : ℝ) - 2 * d * Real.logb 2 (m : ℝ)) < (#Y : ℝ))
    (hParam : K_sun_logb * (2 : ℝ) ^ c₀ * ((C + 2) * d * Real.logb 2 (m : ℝ)) ≤
      (m : ℝ) ^ (1 - δ)) :
    ∃ x ∈ X, ∀ (J' : Finset (Fin n)), J' ⊆ F →
      (#J' : ℝ) ≤ (2 : ℝ) ^ (C * d * Real.logb 2 (m : ℝ)) →
      ∀ β : Fin n → Bool, ∃ y ∈ Y, ∀ i ∈ J', y i (x i) = β i := by
  have hmReal : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmPos : (0 : ℝ) < (m : ℝ) := by linarith
  have hLogmGe1 : (1 : ℝ) ≤ Real.logb 2 (m : ℝ) := by
    rw [show (1 : ℝ) = Real.logb 2 2 from (Real.logb_self_eq_one one_lt_two).symm]
    exact Real.logb_le_logb_of_le one_lt_two zero_lt_two hmReal
  let s : ℕ := Nat.floor ((2 : ℝ) ^ (C * d * Real.logb 2 (m : ℝ)))
  let κ : ℝ := (2 : ℝ) ^ (-(2 * d * Real.logb 2 (m : ℝ)))
  have hExpNonneg : 0 ≤ C * d * Real.logb 2 (m : ℝ) := by positivity
  have hPowGe1 : (1 : ℝ) ≤ (2 : ℝ) ^ (C * d * Real.logb 2 (m : ℝ)) :=
    Real.one_le_rpow one_le_two hExpNonneg
  have hs : 1 ≤ s := Nat.le_floor (by simpa using hPowGe1)
  have hsPos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hsLe : (s : ℝ) ≤ (2 : ℝ) ^ (C * d * Real.logb 2 (m : ℝ)) :=
    Nat.floor_le (by positivity)
  have hκ0 : 0 < κ := Real.rpow_pos_of_pos zero_lt_two _
  have hκ1 : κ ≤ 1 / 2 := by
    have hExp : -(2 * d * Real.logb 2 (m : ℝ)) ≤ -1 := by nlinarith
    calc κ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hExp
      _ = 1 / 2 := by norm_num
  have hH : K_sun * Real.log ((s : ℝ) / κ) ≤
      (2 : ℝ) ^ ((1 - δ) * Real.logb 2 (m : ℝ) - c₀) := by
    rw [K_sun_mul_log, Real.logb_div hsPos.ne' hκ0.ne']
    have hLogκ : Real.logb 2 κ = -(2 * d * Real.logb 2 (m : ℝ)) :=
      Real.logb_rpow zero_lt_two (by norm_num)
    have hLogs : Real.logb 2 (s : ℝ) ≤ C * d * Real.logb 2 (m : ℝ) := by
      calc Real.logb 2 (s : ℝ)
          ≤ Real.logb 2 ((2 : ℝ) ^ (C * d * Real.logb 2 (m : ℝ))) :=
            Real.logb_le_logb_of_le one_lt_two hsPos hsLe
        _ = C * d * Real.logb 2 (m : ℝ) := Real.logb_rpow zero_lt_two (by norm_num)
    rw [hLogκ, sub_neg_eq_add]
    have hPowM : (2 : ℝ) ^ ((1 - δ) * Real.logb 2 (m : ℝ) - c₀) =
        (m : ℝ) ^ (1 - δ) / (2 : ℝ) ^ c₀ := by
      rw [Real.rpow_sub zero_lt_two, mul_comm (1 - δ), Real.rpow_mul zero_le_two,
        Real.rpow_logb zero_lt_two (by norm_num) hmPos]
    rw [hPowM, le_div_iff₀ (Real.rpow_pos_of_pos zero_lt_two c₀)]
    have hKnonneg : 0 ≤ K_sun_logb := K_sun_logb_pos.le
    calc K_sun_logb * (Real.logb 2 (s : ℝ) + 2 * d * Real.logb 2 (m : ℝ)) * (2 : ℝ) ^ c₀
        ≤ K_sun_logb * (C * d * Real.logb 2 (m : ℝ) + 2 * d * Real.logb 2 (m : ℝ)) *
            (2 : ℝ) ^ c₀ := by
          gcongr
      _ = K_sun_logb * (2 : ℝ) ^ c₀ * ((C + 2) * d * Real.logb 2 (m : ℝ)) := by ring
      _ ≤ (m : ℝ) ^ (1 - δ) := hParam
  have hYκ : κ * (2 : ℝ) ^ (m * n) < (#Y : ℝ) := by
    have hEq : κ * (2 : ℝ) ^ (m * n) =
        (2 : ℝ) ^ ((m * n : ℝ) - 2 * d * Real.logb 2 (m : ℝ)) := by
      dsimp only [κ]
      rw [← Real.rpow_natCast (2 : ℝ) (m * n), ← Real.rpow_add zero_lt_two]
      push_cast
      ring_nf
    rwa [hEq]
  obtain ⟨x, hxX, hxFull⟩ := fullRange_master hXne hEnt hs hκ0 hκ1 hH hYκ
  exact ⟨x, hxX, fun J' hJ'F hJ'card β => hxFull J' hJ'F (Nat.le_floor hJ'card) β⟩

/-- **Lemma 21** (`d`-Full Range Lemma, asymptotic `m ≥ d^{1 + ε}` corollary matching
`paper.md:512` for any `(1 - δ)(1 + ε) > 1`). -/
theorem lemma21_d_full_range_of_pow {ε δ C c₀ : ℝ}
    (hε : 0 < ε) (hC : 0 ≤ C) (hεδ : 1 < (1 - δ) * (1 + ε)) :
    ∃ M₀ : ℕ, 2 ≤ M₀ ∧ ∀ {n m : ℕ} {d : ℝ}, M₀ ≤ m → 1 ≤ d → d ^ (1 + ε) ≤ (m : ℝ) →
      ∀ {F : Finset (Fin n)} {X : Finset (Fin n → Fin m)} {Y : Finset (Fin n → Fin m → Bool)},
        X.Nonempty →
        HasBlockwiseMinEntropy ((1 - δ) * Real.logb 2 (m : ℝ) - c₀) F X →
        (2 : ℝ) ^ ((m * n : ℝ) - 2 * d * Real.logb 2 (m : ℝ)) < (#Y : ℝ) →
        ∃ x ∈ X, ∀ (J' : Finset (Fin n)), J' ⊆ F →
          (#J' : ℝ) ≤ (2 : ℝ) ^ (C * d * Real.logb 2 (m : ℝ)) →
          ∀ β : Fin n → Bool, ∃ y ∈ Y, ∀ i ∈ J', y i (x i) = β i := by
  have h1ε : 0 < 1 + ε := by linarith
  have hα : 0 < (1 - δ) - 1 / (1 + ε) := by
    rw [sub_pos, div_lt_iff₀ h1ε]
    linarith
  obtain ⟨M₀, hM₀ge2, hM₀⟩ :=
    exists_mul_logb_le_rpow (K_sun_logb * (2 : ℝ) ^ c₀ * (C + 2)) hα
  refine ⟨M₀, hM₀ge2, fun {n m d} hm hd hdm {F X Y} hXne hEnt hY => ?_⟩
  have hm2 : 2 ≤ m := hM₀ge2.trans hm
  have hmPos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hdPos : 0 < d := by linarith
  have hdLe : d ≤ (m : ℝ) ^ (1 / (1 + ε)) := by
    have h1 := Real.rpow_le_rpow (by positivity) hdm (by positivity : (0 : ℝ) ≤ 1 / (1 + ε))
    rw [← Real.rpow_mul hdPos.le, mul_one_div_cancel h1ε.ne', Real.rpow_one] at h1
    exact h1
  have hLogmNonneg : 0 ≤ Real.logb 2 (m : ℝ) :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ m))
  have hNonnegRhs : 0 ≤ K_sun_logb * (2 : ℝ) ^ c₀ * (C + 2) * Real.logb 2 (m : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg K_sun_logb_pos.le (Real.rpow_pos_of_pos zero_lt_two c₀).le)
      (by linarith)) hLogmNonneg
  have hParam : K_sun_logb * (2 : ℝ) ^ c₀ * ((C + 2) * d * Real.logb 2 (m : ℝ)) ≤
      (m : ℝ) ^ (1 - δ) := by
    calc K_sun_logb * (2 : ℝ) ^ c₀ * ((C + 2) * d * Real.logb 2 (m : ℝ))
        = d * (K_sun_logb * (2 : ℝ) ^ c₀ * (C + 2) * Real.logb 2 (m : ℝ)) := by ring
      _ ≤ (m : ℝ) ^ (1 / (1 + ε)) * (m : ℝ) ^ ((1 - δ) - 1 / (1 + ε)) :=
          mul_le_mul hdLe (hM₀ (m : ℝ) (by exact_mod_cast hm)) hNonnegRhs (by positivity)
      _ = (m : ℝ) ^ (1 / (1 + ε) + ((1 - δ) - 1 / (1 + ε))) := (Real.rpow_add hmPos _ _).symm
      _ = (m : ℝ) ^ (1 - δ) := by ring_nf
  exact lemma21_d_full_range hm2 hC hd hXne hEnt hY hParam

end Papers.lipics_itcs_2022_104
