module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rony Bou Rouphael, Maël Le Treust,
   "Strategic Communication via Cascade Multiple-Description Network", arXiv:2210.00533 (v1),
   https://arxiv.org/abs/2210.00533. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00533.Defs

/-!
# Binary Persuasion Counterexample and Single-Letter Lower Bound

This module defines the binary persuasion instance (`persuasionPU`, `persuasionC1`,
`persuasionC2`, `persuasionC3`) for Bou Rouphael and Le Treust (`arXiv:2210.00533v1`) and proves
that for arbitrary finite auxiliary alphabets `W₁, W₂` with `2 ≤ Fintype.card W₂`, the
unconstrained single-letter optimal cost is at least `1 / 3`
(`one_third_le_unconstrainedSingleLetterCostOn` and `one_third_le_unconstrainedSingleLetterCost`).
-/

public section

namespace Papers.arxiv_2210_00533

open scoped BigOperators ENNReal
open InformationTheory

/-! ## Binary Persuasion Counterexample -/

/-- Uniform binary source distribution `P_U = Unif(Fin 2)`. -/
@[expose] noncomputable def persuasionPU : PMF (Fin 2) :=
  PMF.uniformFintype (Fin 2)

/-- Encoder cost `c₁(u, v) = 1_{u ≠ v}` (Hamming distortion). -/
@[expose] def persuasionC1 (u v : Fin 2) : ℝ :=
  if u = v then 0 else 1

/-- Relay cost `c₂(u, v) = 1 - 1_{u = 1, v = 1}` (relay gets cost `0` iff `u = 1` and `v = 1`). -/
@[expose] def persuasionC2 (u v : Fin 2) : ℝ :=
  if u = 1 ∧ v = 1 then 0 else 1

/-- Decoder cost `c₃(u, v)` with threshold `q = 3 / 5`: `c₃(0, 0) = 0`, `c₃(0, 1) = 3`,
`c₃(1, 0) = 2`, `c₃(1, 1) = 0`. -/
@[expose] def persuasionC3 (u v : Fin 2) : ℝ :=
  if u = 0 then (if v = 0 then 0 else 3) else (if v = 0 then 2 else 0)

/-- Real probability mass `(persuasionPU u).toReal = 1 / 2` for every binary symbol `u`. -/
@[simp]
lemma persuasionPU_toReal (u : Fin 2) : (persuasionPU u).toReal = 1 / 2 := by
  simp [persuasionPU, PMF.uniformFintype_apply]

/-- Full support of `persuasionPU` on `Fin 2`. -/
lemma persuasionPU_ne_zero (u : Fin 2) : persuasionPU u ≠ 0 := by
  simp [persuasionPU, PMF.uniformFintype_apply]

/-! ## Single-Letter Lower Bound (`≥ 1 / 3`) for Arbitrary Finite Alphabets -/

/-- Alphabet-parameterized unconstrained single-letter cost `Γ_e(W₁, W₂)`. -/
@[expose] noncomputable def unconstrainedSingleLetterCostOn (W₁ W₂ : Type*)
    [Fintype W₁] [Fintype W₂] {U V : Type*} [Fintype U] [Fintype V]
    (P_U : PMF U) (c₁ c₂ c₃ : U → V → ℝ) : ℝ :=
  sInf (Set.range fun Q_W1 : DiscreteChannel U W₁ ↦
    sSup ((fun p : DiscreteChannel W₁ W₂ × DiscreteChannel W₂ V ↦
      threeStepExpectedCost P_U c₁ Q_W1 p.1 p.2) ''
        unconstrainedRelayBR P_U c₂ c₃ Q_W1))

private lemma sum_pmf_toReal {X : Type*} [Fintype X] (p : PMF X) :
    ∑ x : X, (p x).toReal = 1 := by
  have hne : ∀ x ∈ (Finset.univ : Finset X), p x ≠ ⊤ := fun x _ ↦ PMF.apply_ne_top p x
  have hsum : ∑ x : X, p x = 1 := by
    have ht : ∑' x : X, p x = 1 := PMF.tsum_coe p
    rwa [tsum_fintype] at ht
  rw [← ENNReal.toReal_sum hne, hsum, ENNReal.toReal_one]

private noncomputable def inducedAlpha {W₁ W₂ : Type*} [Fintype W₂]
    (Q_W2 : DiscreteChannel W₁ W₂) (Q_V : DiscreteChannel W₂ (Fin 2)) (w₁ : W₁) : ℝ :=
  ∑ w₂ : W₂, (Q_W2 w₁ w₂).toReal * (Q_V w₂ 1).toReal

private lemma inducedAlpha_mem_Icc {W₁ W₂ : Type*} [Fintype W₂]
    (Q_W2 : DiscreteChannel W₁ W₂) (Q_V : DiscreteChannel W₂ (Fin 2)) (w₁ : W₁) :
    inducedAlpha Q_W2 Q_V w₁ ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨Finset.sum_nonneg fun w₂ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ?_⟩
  calc
    inducedAlpha Q_W2 Q_V w₁
      ≤ ∑ w₂ : W₂, (Q_W2 w₁ w₂).toReal * 1 := by
        refine Finset.sum_le_sum fun w₂ _ ↦
          mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have hsum := sum_pmf_toReal (Q_V w₂)
        rw [Fin.sum_univ_two] at hsum
        linarith [show (0 : ℝ) ≤ (Q_V w₂ 0).toReal from ENNReal.toReal_nonneg]
    _ = 1 := by simp [sum_pmf_toReal]

private lemma threeStepExpectedCost_persuasion_eq {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (c : Fin 2 → Fin 2 → ℝ) (Q_W1 : DiscreteChannel (Fin 2) W₁)
    (Q_W2 : DiscreteChannel W₁ W₂) (Q_V : DiscreteChannel W₂ (Fin 2)) :
    threeStepExpectedCost persuasionPU c Q_W1 Q_W2 Q_V =
      ∑ w₁ : W₁,
        ((1 / 2 : ℝ) * (Q_W1 0 w₁).toReal *
          ((1 - inducedAlpha Q_W2 Q_V w₁) * c 0 0 + inducedAlpha Q_W2 Q_V w₁ * c 0 1) +
        (1 / 2 : ℝ) * (Q_W1 1 w₁).toReal *
          ((1 - inducedAlpha Q_W2 Q_V w₁) * c 1 0 + inducedAlpha Q_W2 Q_V w₁ * c 1 1)) := by
  rw [threeStepExpectedCost_def, Fin.sum_univ_two]
  simp only [persuasionPU_toReal]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w₁ _ ↦ ?_
  have h01 : ∀ w₂ : W₂, (Q_V w₂ 0).toReal = 1 - (Q_V w₂ 1).toReal := fun w₂ ↦ by
    have h := sum_pmf_toReal (Q_V w₂)
    rw [Fin.sum_univ_two] at h
    linarith
  have hsumW2 : ∑ w₂ : W₂, (Q_W2 w₁ w₂).toReal = 1 := sum_pmf_toReal (Q_W2 w₁)
  simp only [Fin.sum_univ_two, h01, inducedAlpha, Finset.sum_add_distrib]
  have hS0 : ∑ x : W₂,
      (1 / 2 : ℝ) * (Q_W1 0 w₁).toReal * (Q_W2 w₁ x).toReal * (1 - (Q_V x 1).toReal) * c 0 0 =
      (1 / 2 : ℝ) * (Q_W1 0 w₁).toReal *
        (1 - ∑ x : W₂, (Q_W2 w₁ x).toReal * (Q_V x 1).toReal) * c 0 0 := by
    have hsub : ∀ x : W₂,
        (1 / 2 : ℝ) * (Q_W1 0 w₁).toReal * (Q_W2 w₁ x).toReal * (1 - (Q_V x 1).toReal) * c 0 0 =
        ((1 / 2 : ℝ) * (Q_W1 0 w₁).toReal * c 0 0) * (Q_W2 w₁ x).toReal -
        ((1 / 2 : ℝ) * (Q_W1 0 w₁).toReal * c 0 0) * ((Q_W2 w₁ x).toReal * (Q_V x 1).toReal) := by
      intro x
      ring
    simp_rw [hsub, Finset.sum_sub_distrib, ← Finset.mul_sum, hsumW2]
    ring
  have hS1 : ∑ x : W₂,
      (1 / 2 : ℝ) * (Q_W1 0 w₁).toReal * (Q_W2 w₁ x).toReal * (Q_V x 1).toReal * c 0 1 =
      (1 / 2 : ℝ) * (Q_W1 0 w₁).toReal *
        (∑ x : W₂, (Q_W2 w₁ x).toReal * (Q_V x 1).toReal) * c 0 1 := by
    have hmul : ∀ x : W₂,
        (1 / 2 : ℝ) * (Q_W1 0 w₁).toReal * (Q_W2 w₁ x).toReal * (Q_V x 1).toReal * c 0 1 =
        ((1 / 2 : ℝ) * (Q_W1 0 w₁).toReal * c 0 1) * ((Q_W2 w₁ x).toReal * (Q_V x 1).toReal) := by
      intro x
      ring
    simp_rw [hmul, ← Finset.mul_sum]
    ring
  have hS2 : ∑ x : W₂,
      (1 / 2 : ℝ) * (Q_W1 1 w₁).toReal * (Q_W2 w₁ x).toReal * (1 - (Q_V x 1).toReal) * c 1 0 =
      (1 / 2 : ℝ) * (Q_W1 1 w₁).toReal *
        (1 - ∑ x : W₂, (Q_W2 w₁ x).toReal * (Q_V x 1).toReal) * c 1 0 := by
    have hsub : ∀ x : W₂,
        (1 / 2 : ℝ) * (Q_W1 1 w₁).toReal * (Q_W2 w₁ x).toReal * (1 - (Q_V x 1).toReal) * c 1 0 =
        ((1 / 2 : ℝ) * (Q_W1 1 w₁).toReal * c 1 0) * (Q_W2 w₁ x).toReal -
        ((1 / 2 : ℝ) * (Q_W1 1 w₁).toReal * c 1 0) * ((Q_W2 w₁ x).toReal * (Q_V x 1).toReal) := by
      intro x
      ring
    simp_rw [hsub, Finset.sum_sub_distrib, ← Finset.mul_sum, hsumW2]
    ring
  have hS3 : ∑ x : W₂,
      (1 / 2 : ℝ) * (Q_W1 1 w₁).toReal * (Q_W2 w₁ x).toReal * (Q_V x 1).toReal * c 1 1 =
      (1 / 2 : ℝ) * (Q_W1 1 w₁).toReal *
        (∑ x : W₂, (Q_W2 w₁ x).toReal * (Q_V x 1).toReal) * c 1 1 := by
    have hmul : ∀ x : W₂,
        (1 / 2 : ℝ) * (Q_W1 1 w₁).toReal * (Q_W2 w₁ x).toReal * (Q_V x 1).toReal * c 1 1 =
        ((1 / 2 : ℝ) * (Q_W1 1 w₁).toReal * c 1 1) * ((Q_W2 w₁ x).toReal * (Q_V x 1).toReal) := by
      intro x
      ring
    simp_rw [hmul, ← Finset.mul_sum]
    ring
  rw [hS0, hS1, hS2, hS3]
  ring

private lemma threeStepExpectedCost_c3_eq {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (Q_W1 : DiscreteChannel (Fin 2) W₁)
    (Q_W2 : DiscreteChannel W₁ W₂) (Q_V : DiscreteChannel W₂ (Fin 2)) :
    threeStepExpectedCost persuasionPU persuasionC3 Q_W1 Q_W2 Q_V =
      1 + (3 * ∑ w₁ : W₁, (1 / 2 : ℝ) * (Q_W1 0 w₁).toReal * inducedAlpha Q_W2 Q_V w₁ -
        2 * ∑ w₁ : W₁, (1 / 2 : ℝ) * (Q_W1 1 w₁).toReal * inducedAlpha Q_W2 Q_V w₁) := by
  rw [threeStepExpectedCost_persuasion_eq]
  have hterm : ∀ w₁ : W₁,
      (1 / 2 : ℝ) * (Q_W1 0 w₁).toReal *
        ((1 - inducedAlpha Q_W2 Q_V w₁) * persuasionC3 0 0 +
          inducedAlpha Q_W2 Q_V w₁ * persuasionC3 0 1) +
      (1 / 2 : ℝ) * (Q_W1 1 w₁).toReal *
        ((1 - inducedAlpha Q_W2 Q_V w₁) * persuasionC3 1 0 +
          inducedAlpha Q_W2 Q_V w₁ * persuasionC3 1 1) =
      3 * ((1 / 2 : ℝ) * (Q_W1 0 w₁).toReal * inducedAlpha Q_W2 Q_V w₁) +
      (Q_W1 1 w₁).toReal -
      2 * ((1 / 2 : ℝ) * (Q_W1 1 w₁).toReal * inducedAlpha Q_W2 Q_V w₁) := by
    intro w₁
    simp only [persuasionC3]
    norm_num
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_pmf_toReal]
  ring

private lemma threeStepExpectedCost_c2_eq {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (Q_W1 : DiscreteChannel (Fin 2) W₁)
    (Q_W2 : DiscreteChannel W₁ W₂) (Q_V : DiscreteChannel W₂ (Fin 2)) :
    threeStepExpectedCost persuasionPU persuasionC2 Q_W1 Q_W2 Q_V =
      1 - ∑ w₁ : W₁, (1 / 2 : ℝ) * (Q_W1 1 w₁).toReal * inducedAlpha Q_W2 Q_V w₁ := by
  rw [threeStepExpectedCost_persuasion_eq]
  have hsum0 : ∑ w₁ : W₁, (1 / 2 : ℝ) * (Q_W1 0 w₁).toReal = 1 / 2 := by
    rw [← Finset.mul_sum, sum_pmf_toReal, mul_one]
  have hsum1 : ∑ w₁ : W₁, (1 / 2 : ℝ) * (Q_W1 1 w₁).toReal = 1 / 2 := by
    rw [← Finset.mul_sum, sum_pmf_toReal, mul_one]
  have hterm : ∀ w₁ : W₁,
      (1 / 2 : ℝ) * (Q_W1 0 w₁).toReal *
        ((1 - inducedAlpha Q_W2 Q_V w₁) * persuasionC2 0 0 +
          inducedAlpha Q_W2 Q_V w₁ * persuasionC2 0 1) +
      (1 / 2 : ℝ) * (Q_W1 1 w₁).toReal *
        ((1 - inducedAlpha Q_W2 Q_V w₁) * persuasionC2 1 0 +
          inducedAlpha Q_W2 Q_V w₁ * persuasionC2 1 1) =
      (1 / 2 : ℝ) * (Q_W1 0 w₁).toReal + (1 / 2 : ℝ) * (Q_W1 1 w₁).toReal -
      (1 / 2 : ℝ) * (Q_W1 1 w₁).toReal * inducedAlpha Q_W2 Q_V w₁ := by
    intro w₁
    simp only [persuasionC2]
    norm_num
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum0, hsum1]
  ring

private lemma threeStepExpectedCost_c1_eq {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (Q_W1 : DiscreteChannel (Fin 2) W₁)
    (Q_W2 : DiscreteChannel W₁ W₂) (Q_V : DiscreteChannel W₂ (Fin 2)) :
    threeStepExpectedCost persuasionPU persuasionC1 Q_W1 Q_W2 Q_V =
      1 / 2 + ∑ w₁ : W₁, (1 / 2 : ℝ) * (Q_W1 0 w₁).toReal * inducedAlpha Q_W2 Q_V w₁ -
        ∑ w₁ : W₁, (1 / 2 : ℝ) * (Q_W1 1 w₁).toReal * inducedAlpha Q_W2 Q_V w₁ := by
  rw [threeStepExpectedCost_persuasion_eq]
  have hsum1 : ∑ w₁ : W₁, (1 / 2 : ℝ) * (Q_W1 1 w₁).toReal = 1 / 2 := by
    rw [← Finset.mul_sum, sum_pmf_toReal, mul_one]
  have hterm : ∀ w₁ : W₁,
      (1 / 2 : ℝ) * (Q_W1 0 w₁).toReal *
        ((1 - inducedAlpha Q_W2 Q_V w₁) * persuasionC1 0 0 +
          inducedAlpha Q_W2 Q_V w₁ * persuasionC1 0 1) +
      (1 / 2 : ℝ) * (Q_W1 1 w₁).toReal *
        ((1 - inducedAlpha Q_W2 Q_V w₁) * persuasionC1 1 0 +
          inducedAlpha Q_W2 Q_V w₁ * persuasionC1 1 1) =
      (1 / 2 : ℝ) * (Q_W1 1 w₁).toReal +
      (1 / 2 : ℝ) * (Q_W1 0 w₁).toReal * inducedAlpha Q_W2 Q_V w₁ -
      (1 / 2 : ℝ) * (Q_W1 1 w₁).toReal * inducedAlpha Q_W2 Q_V w₁ := by
    intro w₁
    simp only [persuasionC1]
    norm_num
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum1]

private noncomputable def binaryPairChannel {W₁ W₂ : Type*} [Fintype W₂]
    [DecidableEq W₂] (w₂₀ w₂₁ : W₂) (hne : w₂₀ ≠ w₂₁) (β : W₁ → ℝ)
    (hβ : ∀ w₁, β w₁ ∈ Set.Icc (0 : ℝ) 1) : DiscreteChannel W₁ W₂ :=
  fun w₁ ↦
    PMF.ofFintype
      (fun w₂ ↦ if w₂ = w₂₁ then ENNReal.ofReal (β w₁)
        else if w₂ = w₂₀ then ENNReal.ofReal (1 - β w₁) else 0)
      (by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w₂₁),
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        have hmem : w₂₀ ∈ Finset.univ.erase w₂₁ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ w₂₀⟩
        rw [← Finset.add_sum_erase _ _ hmem]
        have h1 : (if w₂₀ = w₂₁ then ENNReal.ofReal (β w₁)
            else if w₂₀ = w₂₀ then ENNReal.ofReal (1 - β w₁) else 0) =
            ENNReal.ofReal (1 - β w₁) := by
          split_ifs with h1 h2
          · exact absurd h1 hne
          · rfl
          · exact absurd rfl h2
        have hzero : ∑ x ∈ (Finset.univ.erase w₂₁).erase w₂₀,
            (if x = w₂₁ then ENNReal.ofReal (β w₁)
              else if x = w₂₀ then ENNReal.ofReal (1 - β w₁) else 0) = 0 := by
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          rw [Finset.mem_erase] at hx
          rw [Finset.mem_erase] at hx
          simp [hx.1, hx.2.1]
        rw [h1, hzero, add_zero, ← ENNReal.ofReal_add (hβ w₁).1 (sub_nonneg.mpr (hβ w₁).2)]
        simp)

private lemma inducedAlpha_binaryPairChannel {W₁ W₂ : Type*} [Fintype W₂]
    [DecidableEq W₂] (w₂₀ w₂₁ : W₂) (hne : w₂₀ ≠ w₂₁) (β : W₁ → ℝ)
    (hβ : ∀ w₁, β w₁ ∈ Set.Icc (0 : ℝ) 1) (w₁ : W₁) :
    inducedAlpha (binaryPairChannel w₂₀ w₂₁ hne β hβ)
      (fun w₂ ↦ if w₂ = w₂₁ then PMF.pure 1 else PMF.pure 0) w₁ = β w₁ := by
  rw [inducedAlpha, ← Finset.add_sum_erase _ _ (Finset.mem_univ w₂₁)]
  have hzero : ∑ x ∈ Finset.univ.erase w₂₁,
      (binaryPairChannel w₂₀ w₂₁ hne β hβ w₁ x).toReal *
        ((if x = w₂₁ then PMF.pure (1 : Fin 2) else PMF.pure 0) 1).toReal = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hx1 : x ≠ w₂₁ := (Finset.mem_erase.mp hx).1
    simp [hx1]
  rw [hzero, add_zero, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  simp [binaryPairChannel, ENNReal.toReal_ofReal (hβ w₁).1]

private lemma continuous_linearSum {W₁ : Type*} (s : Finset W₁) (p : W₁ → ℝ) :
    Continuous fun α : W₁ → ℝ ↦ ∑ w₁ ∈ s, p w₁ * α w₁ := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (continuous_const.mul (continuous_apply a)).add ih

private lemma exists_saturated_maximizer {W₁ : Type*} [Fintype W₁]
    (p₀ p₁ : W₁ → ℝ) (_hp₀ : ∀ w₁, 0 ≤ p₀ w₁) (hp₁ : ∀ w₁, 0 ≤ p₁ w₁)
    (hsum₀ : ∑ w₁, p₀ w₁ = 1 / 2) (hsum₁ : ∑ w₁, p₁ w₁ = 1 / 2) :
    ∃ β : W₁ → ℝ,
      (∀ w₁, β w₁ ∈ Set.Icc (0 : ℝ) 1) ∧
      3 * ∑ w₁, p₀ w₁ * β w₁ = 2 * ∑ w₁, p₁ w₁ * β w₁ ∧
      (∑ w₁, p₁ w₁ * β w₁ ≤ 1 / 2) ∧
      ∀ α : W₁ → ℝ,
        (∀ w₁, α w₁ ∈ Set.Icc (0 : ℝ) 1) →
        3 * ∑ w₁, p₀ w₁ * α w₁ ≤ 2 * ∑ w₁, p₁ w₁ * α w₁ →
        ∑ w₁, p₁ w₁ * α w₁ ≤ ∑ w₁, p₁ w₁ * β w₁ := by
  let K : Set (W₁ → ℝ) :=
    (Set.pi Set.univ fun _ : W₁ ↦ Set.Icc (0 : ℝ) 1) ∩
      { α : W₁ → ℝ | 3 * ∑ w₁, p₀ w₁ * α w₁ ≤ 2 * ∑ w₁, p₁ w₁ * α w₁ }
  have hK_compact : IsCompact K := by
    refine (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right ?_
    exact isClosed_le (continuous_const.mul (continuous_linearSum Finset.univ p₀))
      (continuous_const.mul (continuous_linearSum Finset.univ p₁))
  have hK_nonempty : K.Nonempty := ⟨fun _ ↦ 0, by
    refine ⟨fun w₁ _ ↦ ⟨le_rfl, zero_le_one⟩, ?_⟩
    simp⟩
  let M : (W₁ → ℝ) → ℝ := fun α ↦ ∑ w₁, p₁ w₁ * α w₁
  have hM_cont : Continuous M := continuous_linearSum Finset.univ p₁
  obtain ⟨αs, hαs_mem, hαs_max⟩ := hK_compact.exists_isMaxOn hK_nonempty hM_cont.continuousOn
  have hαs_box : ∀ w₁, αs w₁ ∈ Set.Icc (0 : ℝ) 1 := fun w₁ ↦ hαs_mem.1 w₁ (Set.mem_univ w₁)
  have hαs_ic : 3 * ∑ w₁, p₀ w₁ * αs w₁ ≤ 2 * ∑ w₁, p₁ w₁ * αs w₁ := hαs_mem.2
  have hM_le : M αs ≤ 1 / 2 := by
    calc
      M αs ≤ ∑ w₁, p₁ w₁ * 1 :=
        Finset.sum_le_sum fun w₁ _ ↦ mul_le_mul_of_nonneg_left (hαs_box w₁).2 (hp₁ w₁)
      _ = 1 / 2 := by simp [hsum₁]
  let gap : ℝ := 2 * ∑ w₁, p₁ w₁ * αs w₁ - 3 * ∑ w₁, p₀ w₁ * αs w₁
  have hgap_nonneg : 0 ≤ gap := sub_nonneg.mpr hαs_ic
  let t : ℝ := gap / (gap + 1 / 2)
  have hden_pos : 0 < gap + 1 / 2 := by linarith
  have ht_nonneg : 0 ≤ t := div_nonneg hgap_nonneg hden_pos.le
  have ht_le_one : t ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
  let β : W₁ → ℝ := fun w₁ ↦ (1 - t) * αs w₁ + t
  have hβ_box : ∀ w₁, β w₁ ∈ Set.Icc (0 : ℝ) 1 := fun w₁ ↦ by
    refine ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr ht_le_one) (hαs_box w₁).1) ht_nonneg, ?_⟩
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht_le_one
    have hle : (1 - t) * αs w₁ ≤ (1 - t) * 1 := mul_le_mul_of_nonneg_left (hαs_box w₁).2 h1t
    linarith
  have hsum_p0_β : ∑ w₁, p₀ w₁ * β w₁ = (1 - t) * (∑ w₁, p₀ w₁ * αs w₁) + t * (1 / 2) := by
    have hterm : ∀ w₁, p₀ w₁ * β w₁ = (1 - t) * (p₀ w₁ * αs w₁) + t * p₀ w₁ := fun w₁ ↦ by
      dsimp [β]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsum₀]
  have hsum_p1_β : ∑ w₁, p₁ w₁ * β w₁ = (1 - t) * (∑ w₁, p₁ w₁ * αs w₁) + t * (1 / 2) := by
    have hterm : ∀ w₁, p₁ w₁ * β w₁ = (1 - t) * (p₁ w₁ * αs w₁) + t * p₁ w₁ := fun w₁ ↦ by
      dsimp [β]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsum₁]
  have hsat : 3 * ∑ w₁, p₀ w₁ * β w₁ = 2 * ∑ w₁, p₁ w₁ * β w₁ := by
    rw [hsum_p0_β, hsum_p1_β]
    have hkey : (1 - t) * gap - t * (1 / 2) = 0 := by
      dsimp [t]
      field_simp
      ring
    dsimp [gap] at hkey
    linarith
  have hM_β_ge : M αs ≤ M β := by
    change ∑ w₁, p₁ w₁ * αs w₁ ≤ ∑ w₁, p₁ w₁ * β w₁
    rw [hsum_p1_β]
    have : t * M αs ≤ t * (1 / 2) := mul_le_mul_of_nonneg_left hM_le ht_nonneg
    change M αs ≤ (1 - t) * M αs + t * (1 / 2)
    linarith
  have hβ_mem : β ∈ K := ⟨fun w₁ _ ↦ hβ_box w₁, hsat.le⟩
  have hM_β_le : M β ≤ M αs := hαs_max hβ_mem
  refine ⟨β, hβ_box, hsat, hM_β_le.trans hM_le, fun α hα_box hα_ic ↦ ?_⟩
  have hα_mem : α ∈ K := ⟨fun w₁ _ ↦ hα_box w₁, hα_ic⟩
  exact (hαs_max hα_mem).trans hM_β_ge

/-- For arbitrary finite auxiliary alphabets `W₁, W₂` with `|W₂| ≥ 2`, the unconstrained
single-letter cost of the binary persuasion counterexample is at least `1 / 3`. -/
theorem one_third_le_unconstrainedSingleLetterCostOn (W₁ W₂ : Type*)
    [Fintype W₁] [Fintype W₂] [Nonempty W₁] (hw2 : 2 ≤ Fintype.card W₂) :
    1 / 3 ≤ unconstrainedSingleLetterCostOn W₁ W₂
      persuasionPU persuasionC1 persuasionC2 persuasionC3 := by
  classical
  obtain ⟨w₂₀, w₂₁, hne⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card W₂)
  rw [unconstrainedSingleLetterCostOn]
  obtain ⟨w₁₀⟩ := ‹Nonempty W₁›
  refine le_csInf ⟨_, ⟨fun _ ↦ PMF.pure w₁₀, rfl⟩⟩ ?_
  rintro _ ⟨Q_W1, rfl⟩
  let p₀ : W₁ → ℝ := fun w₁ ↦ (1 / 2 : ℝ) * (Q_W1 0 w₁).toReal
  let p₁ : W₁ → ℝ := fun w₁ ↦ (1 / 2 : ℝ) * (Q_W1 1 w₁).toReal
  have hp₀ : ∀ w₁, 0 ≤ p₀ w₁ := fun w₁ ↦ mul_nonneg (by norm_num) ENNReal.toReal_nonneg
  have hp₁ : ∀ w₁, 0 ≤ p₁ w₁ := fun w₁ ↦ mul_nonneg (by norm_num) ENNReal.toReal_nonneg
  have hsum₀ : ∑ w₁, p₀ w₁ = 1 / 2 := by
    simp only [p₀, ← Finset.mul_sum, sum_pmf_toReal, mul_one]
  have hsum₁ : ∑ w₁, p₁ w₁ = 1 / 2 := by
    simp only [p₁, ← Finset.mul_sum, sum_pmf_toReal, mul_one]
  obtain ⟨β, hβ_box, hβ_sat, hβ_le, hβ_max⟩ :=
    exists_saturated_maximizer p₀ p₁ hp₀ hp₁ hsum₀ hsum₁
  let Q_W2 : DiscreteChannel W₁ W₂ := binaryPairChannel w₂₀ w₂₁ hne β hβ_box
  let Q_V : DiscreteChannel W₂ (Fin 2) := fun w₂ ↦ if w₂ = w₂₁ then PMF.pure 1 else PMF.pure 0
  have hα_eq : ∀ w₁, inducedAlpha Q_W2 Q_V w₁ = β w₁ :=
    inducedAlpha_binaryPairChannel w₂₀ w₂₁ hne β hβ_box
  have hQV_br : Q_V ∈ unconstrainedDecoderBR persuasionPU persuasionC3 Q_W1 Q_W2 := by
    rw [mem_unconstrainedDecoderBR_iff]
    intro Q_V'
    rw [threeStepExpectedCost_c3_eq, threeStepExpectedCost_c3_eq]
    have hR : 0 ≤ 3 * ∑ w₁, p₀ w₁ * inducedAlpha Q_W2 Q_V' w₁ -
        2 * ∑ w₁, p₁ w₁ * inducedAlpha Q_W2 Q_V' w₁ := by
      let q₀ : ℝ := (Q_V' w₂₀ 1).toReal
      let q₁ : ℝ := (Q_V' w₂₁ 1).toReal
      have hq₀ : 0 ≤ q₀ := ENNReal.toReal_nonneg
      have hα' : ∀ w₁, inducedAlpha Q_W2 Q_V' w₁ = (1 - β w₁) * q₀ + β w₁ * q₁ := by
        intro w₁
        rw [inducedAlpha, ← Finset.add_sum_erase _ _ (Finset.mem_univ w₂₁)]
        have hmem : w₂₀ ∈ Finset.univ.erase w₂₁ :=
          Finset.mem_erase.mpr ⟨hne, Finset.mem_univ w₂₀⟩
        rw [← Finset.add_sum_erase _ _ hmem]
        have hzero : ∑ x ∈ (Finset.univ.erase w₂₁).erase w₂₀,
            (Q_W2 w₁ x).toReal * (Q_V' x 1).toReal = 0 := by
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          rw [Finset.mem_erase] at hx
          rw [Finset.mem_erase] at hx
          simp [Q_W2, binaryPairChannel, hx.1, hx.2.1]
        rw [hzero, add_zero]
        have h1 : (Q_W2 w₁ w₂₁).toReal = β w₁ := by
          simp [Q_W2, binaryPairChannel, ENNReal.toReal_ofReal (hβ_box w₁).1]
        have h0 : (Q_W2 w₁ w₂₀).toReal = 1 - β w₁ := by
          simp [Q_W2, binaryPairChannel, hne, ENNReal.toReal_ofReal (sub_nonneg.mpr (hβ_box w₁).2)]
        rw [h1, h0]
        dsimp [q₀, q₁]
        ring
      have hs₀ : ∑ w₁, p₀ w₁ * ((1 - β w₁) * q₀ + β w₁ * q₁) =
          q₀ * (1 / 2 - ∑ w₁, p₀ w₁ * β w₁) + q₁ * ∑ w₁, p₀ w₁ * β w₁ := by
        have ht : ∀ w₁, p₀ w₁ * ((1 - β w₁) * q₀ + β w₁ * q₁) =
            q₀ * p₀ w₁ - q₀ * (p₀ w₁ * β w₁) + q₁ * (p₀ w₁ * β w₁) := fun w₁ ↦ by ring
        simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum₀]
        ring
      have hs₁ : ∑ w₁, p₁ w₁ * ((1 - β w₁) * q₀ + β w₁ * q₁) =
          q₀ * (1 / 2 - ∑ w₁, p₁ w₁ * β w₁) + q₁ * ∑ w₁, p₁ w₁ * β w₁ := by
        have ht : ∀ w₁, p₁ w₁ * ((1 - β w₁) * q₀ + β w₁ * q₁) =
            q₀ * p₁ w₁ - q₀ * (p₁ w₁ * β w₁) + q₁ * (p₁ w₁ * β w₁) := fun w₁ ↦ by ring
        simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum₁]
        ring
      have hsub : 3 * ∑ w₁, p₀ w₁ * inducedAlpha Q_W2 Q_V' w₁ -
          2 * ∑ w₁, p₁ w₁ * inducedAlpha Q_W2 Q_V' w₁ = (1 / 2 : ℝ) * q₀ := by
        calc
          3 * ∑ w₁, p₀ w₁ * inducedAlpha Q_W2 Q_V' w₁ -
              2 * ∑ w₁, p₁ w₁ * inducedAlpha Q_W2 Q_V' w₁
            = 3 * (q₀ * (1 / 2 - ∑ w₁, p₀ w₁ * β w₁) + q₁ * ∑ w₁, p₀ w₁ * β w₁) -
              2 * (q₀ * (1 / 2 - ∑ w₁, p₁ w₁ * β w₁) + q₁ * ∑ w₁, p₁ w₁ * β w₁) := by
                simp_rw [hα', hs₀, hs₁]
          _ = (1 / 2 : ℝ) * q₀ -
              (q₀ - q₁) * (3 * ∑ w₁, p₀ w₁ * β w₁ - 2 * ∑ w₁, p₁ w₁ * β w₁) := by ring
          _ = (1 / 2 : ℝ) * q₀ := by
                rw [hβ_sat]
                ring
      rw [hsub]
      positivity
    have hL : 3 * ∑ w₁, p₀ w₁ * inducedAlpha Q_W2 Q_V w₁ -
        2 * ∑ w₁, p₁ w₁ * inducedAlpha Q_W2 Q_V w₁ = 0 := by
      simp_rw [hα_eq]
      linarith
    change 1 + (3 * ∑ w₁, p₀ w₁ * inducedAlpha Q_W2 Q_V w₁ -
        2 * ∑ w₁, p₁ w₁ * inducedAlpha Q_W2 Q_V w₁) ≤
      1 + (3 * ∑ w₁, p₀ w₁ * inducedAlpha Q_W2 Q_V' w₁ -
        2 * ∑ w₁, p₁ w₁ * inducedAlpha Q_W2 Q_V' w₁)
    linarith
  have hpair_br : (Q_W2,
    Q_V) ∈ unconstrainedRelayBR persuasionPU persuasionC2 persuasionC3 Q_W1 := by
    rw [mem_unconstrainedRelayBR_iff]
    refine ⟨hQV_br, ?_⟩
    rintro ⟨Q_W2', Q_V'⟩ hQV'_br
    rw [mem_unconstrainedDecoderBR_iff] at hQV'_br
    have htest := hQV'_br (fun _ ↦ PMF.pure 0)
    rw [threeStepExpectedCost_c3_eq, threeStepExpectedCost_c3_eq] at htest
    have hα0 : ∀ w₁, inducedAlpha Q_W2' (fun _ : W₂ ↦ PMF.pure (0 : Fin 2)) w₁ = 0 := fun w₁ ↦ by
      simp [inducedAlpha]
    simp only [hα0, mul_zero, Finset.sum_const_zero, sub_zero, add_zero] at htest
    have hic' : 3 * ∑ w₁, p₀ w₁ * inducedAlpha Q_W2' Q_V' w₁ ≤
        2 * ∑ w₁, p₁ w₁ * inducedAlpha Q_W2' Q_V' w₁ := by
      change 1 + (3 * ∑ w₁, p₀ w₁ * inducedAlpha Q_W2' Q_V' w₁ -
        2 * ∑ w₁, p₁ w₁ * inducedAlpha Q_W2' Q_V' w₁) ≤ 1 at htest
      linarith
    have hmax' := hβ_max (inducedAlpha Q_W2' Q_V') (inducedAlpha_mem_Icc Q_W2' Q_V') hic'
    rw [threeStepExpectedCost_c2_eq, threeStepExpectedCost_c2_eq]
    change 1 - ∑ w₁, p₁ w₁ * inducedAlpha Q_W2 Q_V w₁ ≤
      1 - ∑ w₁, p₁ w₁ * inducedAlpha Q_W2' Q_V' w₁
    simp_rw [hα_eq]
    linarith
  have hcost1 : 1 / 3 ≤ threeStepExpectedCost persuasionPU persuasionC1 Q_W1 Q_W2 Q_V := by
    rw [threeStepExpectedCost_c1_eq]
    change 1 / 3 ≤ 1 / 2 + ∑ w₁, p₀ w₁ * inducedAlpha Q_W2 Q_V w₁ -
      ∑ w₁, p₁ w₁ * inducedAlpha Q_W2 Q_V w₁
    simp_rw [hα_eq]
    linarith
  have hbdd : BddAbove ((fun p : DiscreteChannel W₁ W₂ × DiscreteChannel W₂ (Fin 2) ↦
      threeStepExpectedCost persuasionPU persuasionC1 Q_W1 p.1 p.2) ''
        unconstrainedRelayBR persuasionPU persuasionC2 persuasionC3 Q_W1) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨⟨Q_W2', Q_V'⟩, _, rfl⟩
    dsimp only
    rw [threeStepExpectedCost_c1_eq]
    have h0 : ∑ w₁, (1 / 2 : ℝ) * (Q_W1 0 w₁).toReal * inducedAlpha Q_W2' Q_V' w₁ ≤ 1 / 2 := by
      calc
        ∑ w₁, (1 / 2 : ℝ) * (Q_W1 0 w₁).toReal * inducedAlpha Q_W2' Q_V' w₁
          ≤ ∑ w₁, (1 / 2 : ℝ) * (Q_W1 0 w₁).toReal * 1 :=
            Finset.sum_le_sum fun w₁ _ ↦
              mul_le_mul_of_nonneg_left (inducedAlpha_mem_Icc Q_W2' Q_V' w₁).2 (hp₀ w₁)
        _ = 1 / 2 := by
          simp_rw [mul_one]
          exact hsum₀
    have h1 : 0 ≤ ∑ w₁, (1 / 2 : ℝ) * (Q_W1 1 w₁).toReal * inducedAlpha Q_W2' Q_V' w₁ :=
      Finset.sum_nonneg fun w₁ _ ↦ mul_nonneg (hp₁ w₁) (inducedAlpha_mem_Icc Q_W2' Q_V' w₁).1
    linarith
  exact hcost1.trans (le_csSup hbdd ⟨(Q_W2, Q_V), hpair_br, rfl⟩)

/-- Specialized `1 / 3` lower bound for `unconstrainedSingleLetterCost` on `Fin 2`. -/
theorem one_third_le_unconstrainedSingleLetterCost :
    1 / 3 ≤ unconstrainedSingleLetterCost
      persuasionPU persuasionC1 persuasionC2 persuasionC3 :=
  one_third_le_unconstrainedSingleLetterCostOn (Fin 2) (Fin 2) (by decide)

end Papers.arxiv_2210_00533

end
