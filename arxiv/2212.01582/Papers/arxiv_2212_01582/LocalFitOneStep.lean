module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Tiskin, "The Chv\'atal-Sankoff
   problem: Understanding random string comparison through stochastic processes",
   arXiv:2212.01582, https://arxiv.org/abs/2212.01582. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01582.ModelB
public import Papers.arxiv_2212_01582.LocalFitAlgebra

import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 8 One-Half-Step Model B Distributions and Reverse Cell Probabilities

Formalizes the single-half-step probabilistic derivations for Section 8 of Alexander Tiskin's
*The Chvátal–Sankoff problem: Understanding random string comparison through stochastic processes*
(`arXiv:2212.01582`, lines 1147–1232) under standard Lean axioms: 8-atom projection, single-entry
cell probabilities `q₀, q₁`, entry-exit and forward/reverse site-pair transitions, Eq. (4) reverse
cell probabilities `r₀..r₃`, and Eq. (5) total probability.

## Source correspondence

- `arXiv:2212.01582` (`cs-problem_jms.tex`, Section 8,
  lines 1147–1232).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_01582

open MeasureTheory ProbabilityTheory

/-! ### One-half-step joint measure and single-cell 8-atom projection -/

/-- Joint probability measure over entry `SiteConfig` (hole parameter `u`) and even-half-step cell
types in generalized Model $B$ with duality $p_3 = p_0$. -/
noncomputable def modelBOneHalfStepMeasure (u p₀ p₁ p₂ : ℝ) (hu : u ∈ Set.Icc 0 1)
    (h₀ : p₀ ∈ Set.Icc 0 1) (h₁ : p₁ ∈ Set.Icc 0 1) (h₂ : p₂ ∈ Set.Icc 0 1) :
    Measure (SiteConfig × (ℤ → Bool)) :=
  abMeasure u hu ⊗ₘ modelBCellsKernel p₀ p₁ p₂ p₀ h₀ h₁ h₂ h₀

/-- Definitional unfolding of `modelBOneHalfStepMeasure`. -/
lemma modelBOneHalfStepMeasure_def (u p₀ p₁ p₂ : ℝ) (hu : u ∈ Set.Icc 0 1)
    (h₀ : p₀ ∈ Set.Icc 0 1) (h₁ : p₁ ∈ Set.Icc 0 1) (h₂ : p₂ ∈ Set.Icc 0 1) :
    modelBOneHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂ =
      abMeasure u hu ⊗ₘ modelBCellsKernel p₀ p₁ p₂ p₀ h₀ h₁ h₂ h₀ := by rfl

instance instIsProbabilityMeasure_modelBOneHalfStepMeasure (u p₀ p₁ p₂ : ℝ)
    (hu : u ∈ Set.Icc 0 1) (h₀ : p₀ ∈ Set.Icc 0 1) (h₁ : p₁ ∈ Set.Icc 0 1)
    (h₂ : p₂ ∈ Set.Icc 0 1) :
    IsProbabilityMeasure (modelBOneHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂) := by
  rw [modelBOneHalfStepMeasure_def]; infer_instance

private lemma abMeasure_real_evenPair (u : ℝ) (hu : u ∈ Set.Icc 0 1) (m : ℤ) (L T : Bool) :
    (abMeasure u hu).real {ξ : SiteConfig | ξ (2 * m - 1) = L ∧ ξ (2 * m) = T} =
      (if L then probCompl u else u) * (if T then u else probCompl u) := by
  let S : Finset ℤ := {2 * m - 1, 2 * m}
  let t : ℤ → Set Bool := fun k ↦ if k = 2 * m - 1 then {L} else {T}
  have hne : (2 * m - 1 : ℤ) ≠ 2 * m := by omega
  have hset : {ξ : SiteConfig | ξ (2 * m - 1) = L ∧ ξ (2 * m) = T} = (S : Set ℤ).pi t := by
    ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, S, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun ⟨hL, hT⟩ k hk ↦ ?_, fun h ↦ ⟨?_, ?_⟩⟩
    · rcases hk with rfl | rfl <;> simp [t, hne.symm, hL, hT]
    · simpa [t] using h (2 * m - 1) (Or.inl rfl)
    · simpa [t, hne.symm] using h (2 * m) (Or.inr rfl)
  have ht : ∀ k ∈ S, MeasurableSet (t k) := fun k _ ↦ by
    dsimp only [t]; split_ifs <;> exact measurableSet_singleton _
  have hnev : ¬ Even (2 * m - 1) := by rintro ⟨k, hk⟩; omega
  have hev : Even (2 * m) := ⟨m, by ring⟩
  rw [Measure.real_def, hset, abMeasure_def, Measure.infinitePi_pi _ ht, Finset.prod_pair hne,
    ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def]
  simp only [hnev, hev, ↓reduceIte, t, hne.symm]; cases L <;> cases T <;> simp

/-- Exact 8-atom joint probability mass of cell `m`'s entry pair `(L, T)` and cell type `c`. -/
theorem modelBOneHalfStepMeasure_entry_cell (u p₀ p₁ p₂ : ℝ) (hu : u ∈ Set.Icc 0 1)
    (h₀ : p₀ ∈ Set.Icc 0 1) (h₁ : p₁ ∈ Set.Icc 0 1) (h₂ : p₂ ∈ Set.Icc 0 1) (m : ℤ)
    (L T c : Bool) :
    (modelBOneHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂).real
        {ω | ω.1 (2 * m - 1) = L ∧ ω.1 (2 * m) = T ∧ ω.2 m = c} =
      (if L then probCompl u else u) * (if T then u else probCompl u) *
        (if c then modelBCellRate p₀ p₁ p₂ p₀ L T
          else probCompl (modelBCellRate p₀ p₁ p₂ p₀ L T)) := by
  let S₁ : Set SiteConfig := {ξ : SiteConfig | ξ (2 * m - 1) = L ∧ ξ (2 * m) = T}
  let S₂ : Set (ℤ → Bool) := {c_fn : ℤ → Bool | c_fn m = c}
  have hS₁ : MeasurableSet S₁ :=
    ((measurableSet_singleton L).preimage (measurable_pi_apply (2 * m - 1))).inter
      ((measurableSet_singleton T).preimage (measurable_pi_apply (2 * m)))
  have hS₂ : MeasurableSet S₂ := (measurableSet_singleton c).preimage (measurable_pi_apply m)
  have hprod : {ω : SiteConfig × (ℤ → Bool) |
      ω.1 (2 * m - 1) = L ∧ ω.1 (2 * m) = T ∧ ω.2 m = c} = S₁ ×ˢ S₂ := by
    ext ω; simp [S₁, S₂, and_assoc]
  have hker : ∀ ξ ∈ S₁, modelBCellsKernel p₀ p₁ p₂ p₀ h₀ h₁ h₂ h₀ ξ S₂ =
      modelBCellMeasure p₀ p₁ p₂ p₀ h₀ h₁ h₂ h₀ L T {c} := fun ξ ⟨hL, hT⟩ ↦ by
    rw [modelBCellsKernel_apply,
      show S₂ = (Function.eval m : (ℤ → Bool) → Bool) ⁻¹' {c} from rfl,
      ← Measure.map_apply (measurable_pi_apply m) (measurableSet_singleton c),
      Measure.infinitePi_map_eval, hL, hT]
  rw [hprod, modelBOneHalfStepMeasure_def, Measure.real_def,
    Measure.compProd_apply_prod hS₁ hS₂, setLIntegral_congr_fun hS₁ hker, setLIntegral_const,
    ENNReal.toReal_mul, mul_comm, ← Measure.real_def, ← Measure.real_def,
    abMeasure_real_evenPair, modelBCellMeasure_def]
  cases c <;> simp

/-- Finite 8-atom decomposition for any event depending only on cell `m`'s entry pair `(L, T)` and
cell type `c`. -/
theorem modelBOneHalfStepMeasure_cell_event_sum (u p₀ p₁ p₂ : ℝ) (hu : u ∈ Set.Icc 0 1)
    (h₀ : p₀ ∈ Set.Icc 0 1) (h₁ : p₁ ∈ Set.Icc 0 1) (h₂ : p₂ ∈ Set.Icc 0 1) (m : ℤ)
    (P : Bool → Bool → Bool → Prop) [∀ L T c, Decidable (P L T c)] :
    (modelBOneHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂).real
        {ω | P (ω.1 (2 * m - 1)) (ω.1 (2 * m)) (ω.2 m)} =
      ∑ L : Bool, ∑ T : Bool, ∑ c : Bool, if P L T c then
        (modelBOneHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂).real
          {ω | ω.1 (2 * m - 1) = L ∧ ω.1 (2 * m) = T ∧ ω.2 m = c} else 0 := by
  let μ := modelBOneHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂
  let atom : Bool × Bool × Bool → Set (SiteConfig × (ℤ → Bool)) := fun x ↦
    {ω | ω.1 (2 * m - 1) = x.1 ∧ ω.1 (2 * m) = x.2.1 ∧ ω.2 m = x.2.2}
  let S : Finset (Bool × Bool × Bool) := Finset.univ.filter (fun x ↦ P x.1 x.2.1 x.2.2)
  have hunion : {ω : SiteConfig × (ℤ → Bool) | P (ω.1 (2 * m - 1)) (ω.1 (2 * m)) (ω.2 m)} =
      ⋃ x ∈ S, atom x := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, S, atom, exists_prop]
    refine ⟨fun h ↦ ⟨(ω.1 (2 * m - 1), ω.1 (2 * m), ω.2 m), h, rfl, rfl, rfl⟩, ?_⟩
    rintro ⟨⟨L, T, c⟩, hP, rfl, rfl, rfl⟩; exact hP
  have hdisj : Set.PairwiseDisjoint (S : Set (Bool × Bool × Bool)) atom := fun x _ y _ hxy ↦ by
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨hx1, hx2, hx3⟩ ⟨hy1, hy2, hy3⟩; apply hxy; ext <;> simp_all [atom]
  have hmeas : ∀ x ∈ S, MeasurableSet (atom x) := fun x _ ↦
    ((measurableSet_singleton x.1).preimage
      ((measurable_pi_apply (2 * m - 1)).comp measurable_fst)).inter
      (((measurableSet_singleton x.2.1).preimage
        ((measurable_pi_apply (2 * m)).comp measurable_fst)).inter
        ((measurableSet_singleton x.2.2).preimage ((measurable_pi_apply m).comp measurable_snd)))
  change μ.real {ω | P (ω.1 (2 * m - 1)) (ω.1 (2 * m)) (ω.2 m)} = _
  rw [hunion, measureReal_biUnion_finset hdisj hmeas, Finset.sum_filter, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Fintype.sum_prod_type]

private lemma cell_event_eval {u p₀ p₁ p₂ : ℝ} (hu : u ∈ Set.Icc 0 1) (h₀ : p₀ ∈ Set.Icc 0 1)
    (h₁ : p₁ ∈ Set.Icc 0 1) (h₂ : p₂ ∈ Set.Icc 0 1) (m : ℤ)
    (P : Bool → Bool → Bool → Prop) [∀ L T c, Decidable (P L T c)] :
    (modelBOneHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂).real
        {ω | P (ω.1 (2 * m - 1)) (ω.1 (2 * m)) (ω.2 m)} =
      ∑ L : Bool, ∑ T : Bool, ∑ c : Bool, if P L T c then
        (if L then probCompl u else u) * (if T then u else probCompl u) *
          (if c then modelBCellRate p₀ p₁ p₂ p₀ L T
            else probCompl (modelBCellRate p₀ p₁ p₂ p₀ L T)) else 0 := by
  rw [modelBOneHalfStepMeasure_cell_event_sum u p₀ p₁ p₂ hu h₀ h₁ h₂ m P]
  simp_rw [modelBOneHalfStepMeasure_entry_cell]

/-! ### Marginal entry probabilities and single-entry cell probabilities `q₀, q₁` -/

/-- Exact entry-pair marginal probability under `modelBOneHalfStepMeasure`. -/
theorem modelBOneHalfStepMeasure_entry (u p₀ p₁ p₂ : ℝ) (hu : u ∈ Set.Icc 0 1)
    (h₀ : p₀ ∈ Set.Icc 0 1) (h₁ : p₁ ∈ Set.Icc 0 1) (h₂ : p₂ ∈ Set.Icc 0 1) (m : ℤ)
    (L T : Bool) :
    (modelBOneHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂).real
        {ω | ω.1 (2 * m - 1) = L ∧ ω.1 (2 * m) = T} =
      (if L then probCompl u else u) * (if T then u else probCompl u) := by
  rw [cell_event_eval hu h₀ h₁ h₂ m (fun a b _ ↦ a = L ∧ b = T)]
  cases L <;> cases T <;>
    (simp only [↓reduceIte, Bool.false_eq_true, probCompl_def]; conv_lhs => simp) <;> ring

private lemma entry_single_real (u p₀ p₁ p₂ : ℝ) (hu : u ∈ Set.Icc 0 1) (h₀ : p₀ ∈ Set.Icc 0 1)
    (h₁ : p₁ ∈ Set.Icc 0 1) (h₂ : p₂ ∈ Set.Icc 0 1) (m : ℤ) :
    let μ := modelBOneHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂
    (μ.real {ω | ω.1 (2 * m - 1) = false} = u) ∧
    (μ.real {ω | ω.1 (2 * m - 1) = true} = probCompl u) ∧
    (μ.real {ω | ω.1 (2 * m) = true} = u) ∧
    (μ.real {ω | ω.1 (2 * m) = false} = probCompl u) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cell_event_eval hu h₀ h₁ h₂ m (fun a _ _ ↦ a = false)]
    (conv_lhs => simp [probCompl_def]); ring
  · rw [cell_event_eval hu h₀ h₁ h₂ m (fun a _ _ ↦ a = true)]
    simp only [probCompl_def]; (conv_lhs => simp); ring
  · rw [cell_event_eval hu h₀ h₁ h₂ m (fun _ b _ ↦ b = true)]
    (conv_lhs => simp [probCompl_def]); ring
  · rw [cell_event_eval hu h₀ h₁ h₂ m (fun _ b _ ↦ b = false)]
    simp only [probCompl_def]; (conv_lhs => simp); ring

/-- Joint probability of a mismatch cell (`true`) with a left-entry hole (`false`): `u * q₀`. -/
theorem modelBOneHalfStepMeasure_cell_left_false (u p₀ p₁ p₂ : ℝ) (hu : u ∈ Set.Icc 0 1)
    (h₀ : p₀ ∈ Set.Icc 0 1) (h₁ : p₁ ∈ Set.Icc 0 1) (h₂ : p₂ ∈ Set.Icc 0 1) (m : ℤ) :
    (modelBOneHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂).real
        {ω | ω.2 m = true ∧ ω.1 (2 * m - 1) = false} = u * auxQ0 u p₀ p₁ := by
  rw [cell_event_eval hu h₀ h₁ h₂ m (fun a _ c ↦ c = true ∧ a = false), auxQ0_def]
  (conv_lhs => simp); ring

/-- Conditional mismatch probability given a left-entry hole (`false`): `auxQ0 u p₀ p₁`. -/
theorem modelBOneHalfStepMeasure_cell_given_left_false (u p₀ p₁ p₂ : ℝ) (hu : u ∈ Set.Icc 0 1)
    (hu0 : u ≠ 0) (h₀ : p₀ ∈ Set.Icc 0 1) (h₁ : p₁ ∈ Set.Icc 0 1) (h₂ : p₂ ∈ Set.Icc 0 1)
    (m : ℤ) :
    (modelBOneHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂).real
          {ω | ω.2 m = true ∧ ω.1 (2 * m - 1) = false} /
        (modelBOneHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂).real
          {ω | ω.1 (2 * m - 1) = false} = auxQ0 u p₀ p₁ := by
  rw [modelBOneHalfStepMeasure_cell_left_false,
    (entry_single_real u p₀ p₁ p₂ hu h₀ h₁ h₂ m).1, mul_div_cancel_left₀ _ hu0]

/-- Joint probability of a mismatch cell (`true`) with a top-entry particle (`true`): `u * q₀`. -/
theorem modelBOneHalfStepMeasure_cell_top_true (u p₀ p₁ p₂ : ℝ) (hu : u ∈ Set.Icc 0 1)
    (h₀ : p₀ ∈ Set.Icc 0 1) (h₁ : p₁ ∈ Set.Icc 0 1) (h₂ : p₂ ∈ Set.Icc 0 1) (m : ℤ) :
    (modelBOneHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂).real
        {ω | ω.2 m = true ∧ ω.1 (2 * m) = true} = u * auxQ0 u p₀ p₁ := by
  rw [cell_event_eval hu h₀ h₁ h₂ m (fun _ b c ↦ c = true ∧ b = true), auxQ0_def]
  (conv_lhs => simp); ring

/-- Conditional mismatch probability given a top-entry particle (`true`): `auxQ0 u p₀ p₁`. -/
theorem modelBOneHalfStepMeasure_cell_given_top_true (u p₀ p₁ p₂ : ℝ) (hu : u ∈ Set.Icc 0 1)
    (hu0 : u ≠ 0) (h₀ : p₀ ∈ Set.Icc 0 1) (h₁ : p₁ ∈ Set.Icc 0 1) (h₂ : p₂ ∈ Set.Icc 0 1)
    (m : ℤ) :
    (modelBOneHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂).real
          {ω | ω.2 m = true ∧ ω.1 (2 * m) = true} /
        (modelBOneHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂).real
          {ω | ω.1 (2 * m) = true} = auxQ0 u p₀ p₁ := by
  rw [modelBOneHalfStepMeasure_cell_top_true,
    (entry_single_real u p₀ p₁ p₂ hu h₀ h₁ h₂ m).2.2.1, mul_div_cancel_left₀ _ hu0]

/-- Joint mismatch probability with a left-entry particle (`true`): `probCompl u * q₁`. -/
theorem modelBOneHalfStepMeasure_cell_left_true (u p₀ p₁ p₂ : ℝ) (hu : u ∈ Set.Icc 0 1)
    (h₀ : p₀ ∈ Set.Icc 0 1) (h₁ : p₁ ∈ Set.Icc 0 1) (h₂ : p₂ ∈ Set.Icc 0 1) (m : ℤ) :
    (modelBOneHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂).real
        {ω | ω.2 m = true ∧ ω.1 (2 * m - 1) = true} = probCompl u * auxQ1 u p₀ p₂ := by
  rw [cell_event_eval hu h₀ h₁ h₂ m (fun a _ c ↦ c = true ∧ a = true), auxQ1_def]
  (conv_lhs => simp); ring

/-- Conditional mismatch probability given a left-entry particle (`true`): `auxQ1 u p₀ p₂`. -/
theorem modelBOneHalfStepMeasure_cell_given_left_true (u p₀ p₁ p₂ : ℝ) (hu : u ∈ Set.Icc 0 1)
    (hu1 : u ≠ 1) (h₀ : p₀ ∈ Set.Icc 0 1) (h₁ : p₁ ∈ Set.Icc 0 1) (h₂ : p₂ ∈ Set.Icc 0 1)
    (m : ℤ) :
    (modelBOneHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂).real
          {ω | ω.2 m = true ∧ ω.1 (2 * m - 1) = true} /
        (modelBOneHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂).real
          {ω | ω.1 (2 * m - 1) = true} = auxQ1 u p₀ p₂ := by
  have hU : probCompl u ≠ 0 := by rw [probCompl_def]; exact sub_ne_zero.mpr hu1.symm
  rw [modelBOneHalfStepMeasure_cell_left_true,
    (entry_single_real u p₀ p₁ p₂ hu h₀ h₁ h₂ m).2.1, mul_div_cancel_left₀ _ hU]

/-- Joint mismatch probability with a top-entry hole (`false`): `probCompl u * q₁`. -/
theorem modelBOneHalfStepMeasure_cell_top_false (u p₀ p₁ p₂ : ℝ) (hu : u ∈ Set.Icc 0 1)
    (h₀ : p₀ ∈ Set.Icc 0 1) (h₁ : p₁ ∈ Set.Icc 0 1) (h₂ : p₂ ∈ Set.Icc 0 1) (m : ℤ) :
    (modelBOneHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂).real
        {ω | ω.2 m = true ∧ ω.1 (2 * m) = false} = probCompl u * auxQ1 u p₀ p₂ := by
  rw [cell_event_eval hu h₀ h₁ h₂ m (fun _ b c ↦ c = true ∧ b = false), auxQ1_def]
  (conv_lhs => simp); ring

/-- Conditional mismatch probability given a top-entry hole (`false`): `auxQ1 u p₀ p₂`. -/
theorem modelBOneHalfStepMeasure_cell_given_top_false (u p₀ p₁ p₂ : ℝ) (hu : u ∈ Set.Icc 0 1)
    (hu1 : u ≠ 1) (h₀ : p₀ ∈ Set.Icc 0 1) (h₁ : p₁ ∈ Set.Icc 0 1) (h₂ : p₂ ∈ Set.Icc 0 1)
    (m : ℤ) :
    (modelBOneHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂).real
          {ω | ω.2 m = true ∧ ω.1 (2 * m) = false} /
        (modelBOneHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂).real
          {ω | ω.1 (2 * m) = false} = auxQ1 u p₀ p₂ := by
  have hU : probCompl u ≠ 0 := by rw [probCompl_def]; exact sub_ne_zero.mpr hu1.symm
  rw [modelBOneHalfStepMeasure_cell_top_false,
    (entry_single_real u p₀ p₁ p₂ hu h₀ h₁ h₂ m).2.2.2, mul_div_cancel_left₀ _ hU]

/-! ### Forward-reverse site transitions and reverse cell probabilities -/

/-- Exact 16-entry joint probability mass table on entry `(L, T)` and exit `(B, R)` at `m`. -/
theorem modelBOneHalfStepMeasure_entry_exit (u p₀ p₁ p₂ : ℝ) (hu : u ∈ Set.Icc 0 1)
    (h₀ : p₀ ∈ Set.Icc 0 1) (h₁ : p₁ ∈ Set.Icc 0 1) (h₂ : p₂ ∈ Set.Icc 0 1) (m : ℤ)
    (L T B R : Bool) :
    (modelBOneHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂).real
        {ω | ω.1 (2 * m - 1) = L ∧ ω.1 (2 * m) = T ∧
          halfStepEven ω.2 ω.1 (2 * m - 1) = B ∧ halfStepEven ω.2 ω.1 (2 * m) = R} =
      match L, T, B, R with
      | false, false, false, false => u * probCompl u
      | false, true, false, true => u ^ 2
      | true, true, true, true => u * probCompl u
      | true, false, false, true => (probCompl u) ^ 2 * p₂
      | true, false, true, false => (probCompl u) ^ 2 * probCompl p₂
      | _, _, _, _ => 0 := by
  simp_rw [halfStepEven_odd, halfStepEven_even]
  rw [cell_event_eval hu h₀ h₁ h₂ m
    (fun a b c ↦ a = L ∧ b = T ∧ (cellStep c a b).1 = B ∧ (cellStep c a b).2 = R)]
  fin_cases L <;> fin_cases T <;> fin_cases B <;> fin_cases R <;>
    (simp only [probCompl_def]; conv_lhs => simp) <;> ring

/-- Exact marginal exit-pair probability table on `(B, R)` at cell `m`. -/
theorem modelBOneHalfStepMeasure_exit (u p₀ p₁ p₂ : ℝ) (hu : u ∈ Set.Icc 0 1)
    (h₀ : p₀ ∈ Set.Icc 0 1) (h₁ : p₁ ∈ Set.Icc 0 1) (h₂ : p₂ ∈ Set.Icc 0 1) (m : ℤ)
    (B R : Bool) :
    (modelBOneHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂).real
        {ω | halfStepEven ω.2 ω.1 (2 * m - 1) = B ∧ halfStepEven ω.2 ω.1 (2 * m) = R} =
      match B, R with
      | false, false => u * probCompl u
      | false, true => u ^ 2 + (probCompl u) ^ 2 * p₂
      | true, false => (probCompl u) ^ 2 * probCompl p₂
      | true, true => u * probCompl u := by
  simp_rw [halfStepEven_odd, halfStepEven_even]
  rw [cell_event_eval hu h₀ h₁ h₂ m (fun a b c ↦ (cellStep c a b).1 = B ∧ (cellStep c a b).2 = R)]
  fin_cases B <;> fin_cases R <;> (simp only [probCompl_def]; conv_lhs => simp) <;> ring

/-- Under `SatisfiesTimeInv u p₂`, the exit pair `(B, R)` has stationary AB weights. -/
theorem modelBOneHalfStepMeasure_exit_of_timeInv (u p₀ p₁ p₂ : ℝ) (hu : u ∈ Set.Icc 0 1)
    (h₀ : p₀ ∈ Set.Icc 0 1) (h₁ : p₁ ∈ Set.Icc 0 1) (h₂ : p₂ ∈ Set.Icc 0 1)
    (hBI : SatisfiesTimeInv u p₂) (m : ℤ) (B R : Bool) :
    (modelBOneHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂).real
        {ω | halfStepEven ω.2 ω.1 (2 * m - 1) = B ∧ halfStepEven ω.2 ω.1 (2 * m) = R} =
      match B, R with
      | false, false => u * probCompl u
      | false, true => (probCompl u) ^ 2
      | true, false => u ^ 2
      | true, true => u * probCompl u := by
  rw [modelBOneHalfStepMeasure_exit, satisfiesTimeInv_def, probCompl_def p₂] at *
  fin_cases B <;> fin_cases R <;> dsimp only <;> linarith

/-- Under `SatisfiesTimeInv u p₂` on `[0, 1]`, we always have `0 < probCompl u`. -/
lemma probCompl_pos_of_satisfiesTimeInv {u p₂ : ℝ} (hu : u ∈ Set.Icc 0 1)
    (h₂ : p₂ ∈ Set.Icc 0 1) (hBI : SatisfiesTimeInv u p₂) : 0 < probCompl u := by
  have hadm : IsAdmissibleParams u 0 0 p₂ :=
    (isAdmissibleParams_def u 0 0 p₂).mpr ⟨hu, ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩, h₂⟩
  have hle : u ≤ 1 / 2 := hBI.le_half hadm
  rw [probCompl_def]; linarith

/-- Forward site-pair transition probabilities in joint form across the five transitions. -/
theorem modelBOneHalfStepMeasure_forward_site_trans (u p₀ p₁ p₂ : ℝ) (hu : u ∈ Set.Icc 0 1)
    (h₀ : p₀ ∈ Set.Icc 0 1) (h₁ : p₁ ∈ Set.Icc 0 1) (h₂ : p₂ ∈ Set.Icc 0 1) (m : ℤ) :
    let μ := modelBOneHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂
    (μ.real {ω | ω.1 (2 * m - 1) = false ∧ ω.1 (2 * m) = false ∧
        halfStepEven ω.2 ω.1 (2 * m - 1) = false ∧ halfStepEven ω.2 ω.1 (2 * m) = false} =
      μ.real {ω | ω.1 (2 * m - 1) = false ∧ ω.1 (2 * m) = false}) ∧
    (μ.real {ω | ω.1 (2 * m - 1) = true ∧ ω.1 (2 * m) = true ∧
        halfStepEven ω.2 ω.1 (2 * m - 1) = true ∧ halfStepEven ω.2 ω.1 (2 * m) = true} =
      μ.real {ω | ω.1 (2 * m - 1) = true ∧ ω.1 (2 * m) = true}) ∧
    (μ.real {ω | ω.1 (2 * m - 1) = false ∧ ω.1 (2 * m) = true ∧
        halfStepEven ω.2 ω.1 (2 * m - 1) = false ∧ halfStepEven ω.2 ω.1 (2 * m) = true} =
      μ.real {ω | ω.1 (2 * m - 1) = false ∧ ω.1 (2 * m) = true}) ∧
    (μ.real {ω | ω.1 (2 * m - 1) = true ∧ ω.1 (2 * m) = false ∧
        halfStepEven ω.2 ω.1 (2 * m - 1) = false ∧ halfStepEven ω.2 ω.1 (2 * m) = true} =
      p₂ * μ.real {ω | ω.1 (2 * m - 1) = true ∧ ω.1 (2 * m) = false}) ∧
    (μ.real {ω | ω.1 (2 * m - 1) = true ∧ ω.1 (2 * m) = false ∧
        halfStepEven ω.2 ω.1 (2 * m - 1) = true ∧ halfStepEven ω.2 ω.1 (2 * m) = false} =
      probCompl p₂ * μ.real {ω | ω.1 (2 * m - 1) = true ∧ ω.1 (2 * m) = false}) := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [modelBOneHalfStepMeasure_entry_exit, modelBOneHalfStepMeasure_entry] <;>
    simp only [↓reduceIte, Bool.false_eq_true] <;> ring

/-- Conditional quotient form of the forward site-pair transitions for `u ∈ (0, 1)`. -/
theorem modelBOneHalfStepMeasure_forward_site_cond (u p₀ p₁ p₂ : ℝ) (hu : u ∈ Set.Ioo 0 1)
    (h₀ : p₀ ∈ Set.Icc 0 1) (h₁ : p₁ ∈ Set.Icc 0 1) (h₂ : p₂ ∈ Set.Icc 0 1) (m : ℤ) :
    let μ := modelBOneHalfStepMeasure u p₀ p₁ p₂ ⟨hu.1.le, hu.2.le⟩ h₀ h₁ h₂
    (μ.real {ω | ω.1 (2 * m - 1) = false ∧ ω.1 (2 * m) = false ∧
        halfStepEven ω.2 ω.1 (2 * m - 1) = false ∧ halfStepEven ω.2 ω.1 (2 * m) = false} /
      μ.real {ω | ω.1 (2 * m - 1) = false ∧ ω.1 (2 * m) = false} = 1) ∧
    (μ.real {ω | ω.1 (2 * m - 1) = true ∧ ω.1 (2 * m) = true ∧
        halfStepEven ω.2 ω.1 (2 * m - 1) = true ∧ halfStepEven ω.2 ω.1 (2 * m) = true} /
      μ.real {ω | ω.1 (2 * m - 1) = true ∧ ω.1 (2 * m) = true} = 1) ∧
    (μ.real {ω | ω.1 (2 * m - 1) = false ∧ ω.1 (2 * m) = true ∧
        halfStepEven ω.2 ω.1 (2 * m - 1) = false ∧ halfStepEven ω.2 ω.1 (2 * m) = true} /
      μ.real {ω | ω.1 (2 * m - 1) = false ∧ ω.1 (2 * m) = true} = 1) ∧
    (μ.real {ω | ω.1 (2 * m - 1) = true ∧ ω.1 (2 * m) = false ∧
        halfStepEven ω.2 ω.1 (2 * m - 1) = false ∧ halfStepEven ω.2 ω.1 (2 * m) = true} /
      μ.real {ω | ω.1 (2 * m - 1) = true ∧ ω.1 (2 * m) = false} = p₂) ∧
    (μ.real {ω | ω.1 (2 * m - 1) = true ∧ ω.1 (2 * m) = false ∧
        halfStepEven ω.2 ω.1 (2 * m - 1) = true ∧ halfStepEven ω.2 ω.1 (2 * m) = false} /
      μ.real {ω | ω.1 (2 * m - 1) = true ∧ ω.1 (2 * m) = false} = probCompl p₂) := by
  have huIcc : u ∈ Set.Icc 0 1 := ⟨hu.1.le, hu.2.le⟩
  have hfwd := modelBOneHalfStepMeasure_forward_site_trans u p₀ p₁ p₂ huIcc h₀ h₁ h₂ m
  have hU0 : probCompl u ≠ 0 := by rw [probCompl_def]; linarith [hu.2]
  have hn : ∀ L T : Bool, (modelBOneHalfStepMeasure u p₀ p₁ p₂ huIcc h₀ h₁ h₂).real
      {ω | ω.1 (2 * m - 1) = L ∧ ω.1 (2 * m) = T} ≠ 0 := fun L T ↦ by
    rw [modelBOneHalfStepMeasure_entry]; cases L <;> cases T <;> simp [hu.1.ne', hU0]
  dsimp only; rw [hfwd.1, hfwd.2.1, hfwd.2.2.1, hfwd.2.2.2.1, hfwd.2.2.2.2]
  exact ⟨div_self (hn false false), div_self (hn true true), div_self (hn false true),
    mul_div_cancel_right₀ _ (hn true false), mul_div_cancel_right₀ _ (hn true false)⟩

/-- Reverse site-pair transitions in joint form under `SatisfiesTimeInv u p₂`. -/
theorem modelBOneHalfStepMeasure_reverse_site_trans (u p₀ p₁ p₂ : ℝ) (hu : u ∈ Set.Icc 0 1)
    (h₀ : p₀ ∈ Set.Icc 0 1) (h₁ : p₁ ∈ Set.Icc 0 1) (h₂ : p₂ ∈ Set.Icc 0 1)
    (hBI : SatisfiesTimeInv u p₂) (m : ℤ) :
    let μ := modelBOneHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂
    (μ.real {ω | ω.1 (2 * m - 1) = false ∧ ω.1 (2 * m) = false ∧
        halfStepEven ω.2 ω.1 (2 * m - 1) = false ∧ halfStepEven ω.2 ω.1 (2 * m) = false} =
      μ.real {ω |
        halfStepEven ω.2 ω.1 (2 * m - 1) = false ∧ halfStepEven ω.2 ω.1 (2 * m) = false}) ∧
    (μ.real {ω | ω.1 (2 * m - 1) = true ∧ ω.1 (2 * m) = true ∧
        halfStepEven ω.2 ω.1 (2 * m - 1) = true ∧ halfStepEven ω.2 ω.1 (2 * m) = true} =
      μ.real {ω |
        halfStepEven ω.2 ω.1 (2 * m - 1) = true ∧ halfStepEven ω.2 ω.1 (2 * m) = true}) ∧
    (μ.real {ω | ω.1 (2 * m - 1) = true ∧ ω.1 (2 * m) = false ∧
        halfStepEven ω.2 ω.1 (2 * m - 1) = true ∧ halfStepEven ω.2 ω.1 (2 * m) = false} =
      μ.real {ω |
        halfStepEven ω.2 ω.1 (2 * m - 1) = true ∧ halfStepEven ω.2 ω.1 (2 * m) = false}) ∧
    (μ.real {ω | ω.1 (2 * m - 1) = true ∧ ω.1 (2 * m) = false ∧
        halfStepEven ω.2 ω.1 (2 * m - 1) = false ∧ halfStepEven ω.2 ω.1 (2 * m) = true} =
      p₂ * μ.real {ω |
        halfStepEven ω.2 ω.1 (2 * m - 1) = false ∧ halfStepEven ω.2 ω.1 (2 * m) = true}) ∧
    (μ.real {ω | ω.1 (2 * m - 1) = false ∧ ω.1 (2 * m) = true ∧
        halfStepEven ω.2 ω.1 (2 * m - 1) = false ∧ halfStepEven ω.2 ω.1 (2 * m) = true} =
      probCompl p₂ * μ.real {ω |
        halfStepEven ω.2 ω.1 (2 * m - 1) = false ∧ halfStepEven ω.2 ω.1 (2 * m) = true}) := by
  have hBI' := hBI; rw [satisfiesTimeInv_def] at hBI'; dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [modelBOneHalfStepMeasure_entry_exit, modelBOneHalfStepMeasure_exit]
  · rw [modelBOneHalfStepMeasure_entry_exit, modelBOneHalfStepMeasure_exit]
  · rw [modelBOneHalfStepMeasure_entry_exit, modelBOneHalfStepMeasure_exit]
  · rw [modelBOneHalfStepMeasure_entry_exit,
      modelBOneHalfStepMeasure_exit_of_timeInv _ _ _ _ _ _ _ _ hBI]; dsimp only; ring
  · rw [modelBOneHalfStepMeasure_entry_exit,
      modelBOneHalfStepMeasure_exit_of_timeInv _ _ _ _ _ _ _ _ hBI]
    dsimp only; rw [hBI', mul_comm]

/-- Conditional quotient reverse site-pair transitions given exit `(false, true)` on `[0, 1]`. -/
theorem modelBOneHalfStepMeasure_reverse_site_cond_false_true (u p₀ p₁ p₂ : ℝ)
    (hu : u ∈ Set.Icc 0 1) (h₀ : p₀ ∈ Set.Icc 0 1) (h₁ : p₁ ∈ Set.Icc 0 1)
    (h₂ : p₂ ∈ Set.Icc 0 1) (hBI : SatisfiesTimeInv u p₂) (m : ℤ) :
    let μ := modelBOneHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂
    (μ.real {ω | ω.1 (2 * m - 1) = true ∧ ω.1 (2 * m) = false ∧
        halfStepEven ω.2 ω.1 (2 * m - 1) = false ∧ halfStepEven ω.2 ω.1 (2 * m) = true} /
      μ.real {ω |
        halfStepEven ω.2 ω.1 (2 * m - 1) = false ∧ halfStepEven ω.2 ω.1 (2 * m) = true} = p₂) ∧
    (μ.real {ω | ω.1 (2 * m - 1) = false ∧ ω.1 (2 * m) = true ∧
        halfStepEven ω.2 ω.1 (2 * m - 1) = false ∧ halfStepEven ω.2 ω.1 (2 * m) = true} /
      μ.real {ω | halfStepEven ω.2 ω.1 (2 * m - 1) = false ∧
        halfStepEven ω.2 ω.1 (2 * m) = true} = probCompl p₂) := by
  have hrev := modelBOneHalfStepMeasure_reverse_site_trans u p₀ p₁ p₂ hu h₀ h₁ h₂ hBI m
  have hU : probCompl u ≠ 0 := (probCompl_pos_of_satisfiesTimeInv hu h₂ hBI).ne'
  have hden : (modelBOneHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂).real
      {ω | halfStepEven ω.2 ω.1 (2 * m - 1) = false ∧ halfStepEven ω.2 ω.1 (2 * m) = true} ≠ 0 :=
    by rw [modelBOneHalfStepMeasure_exit_of_timeInv _ _ _ _ _ _ _ _ hBI]; exact pow_ne_zero 2 hU
  dsimp only; rw [hrev.2.2.2.1, hrev.2.2.2.2]
  exact ⟨mul_div_cancel_right₀ _ hden, mul_div_cancel_right₀ _ hden⟩

/-- Conditional quotient reverse site-pair transitions for the three deterministic exit pairs
when `u ≠ 0` and `SatisfiesTimeInv u p₂` holds. -/
theorem modelBOneHalfStepMeasure_reverse_site_cond_det (u p₀ p₁ p₂ : ℝ) (hu : u ∈ Set.Icc 0 1)
    (hu0 : u ≠ 0) (h₀ : p₀ ∈ Set.Icc 0 1) (h₁ : p₁ ∈ Set.Icc 0 1) (h₂ : p₂ ∈ Set.Icc 0 1)
    (hBI : SatisfiesTimeInv u p₂) (m : ℤ) :
    let μ := modelBOneHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂
    (μ.real {ω | ω.1 (2 * m - 1) = false ∧ ω.1 (2 * m) = false ∧
        halfStepEven ω.2 ω.1 (2 * m - 1) = false ∧ halfStepEven ω.2 ω.1 (2 * m) = false} /
      μ.real {ω |
        halfStepEven ω.2 ω.1 (2 * m - 1) = false ∧ halfStepEven ω.2 ω.1 (2 * m) = false} = 1) ∧
    (μ.real {ω | ω.1 (2 * m - 1) = true ∧ ω.1 (2 * m) = true ∧
        halfStepEven ω.2 ω.1 (2 * m - 1) = true ∧ halfStepEven ω.2 ω.1 (2 * m) = true} /
      μ.real {ω |
        halfStepEven ω.2 ω.1 (2 * m - 1) = true ∧ halfStepEven ω.2 ω.1 (2 * m) = true} = 1) ∧
    (μ.real {ω | ω.1 (2 * m - 1) = true ∧ ω.1 (2 * m) = false ∧
        halfStepEven ω.2 ω.1 (2 * m - 1) = true ∧ halfStepEven ω.2 ω.1 (2 * m) = false} /
      μ.real {ω |
        halfStepEven ω.2 ω.1 (2 * m - 1) = true ∧ halfStepEven ω.2 ω.1 (2 * m) = false} = 1) := by
  have hrev := modelBOneHalfStepMeasure_reverse_site_trans u p₀ p₁ p₂ hu h₀ h₁ h₂ hBI m
  have hU : probCompl u ≠ 0 := (probCompl_pos_of_satisfiesTimeInv hu h₂ hBI).ne'
  have hn : ∀ B R : Bool, B = true ∧ R = false ∨ B = R →
      (modelBOneHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂).real
        {ω | halfStepEven ω.2 ω.1 (2 * m - 1) = B ∧ halfStepEven ω.2 ω.1 (2 * m) = R} ≠ 0 := by
    intro B R hBR; rw [modelBOneHalfStepMeasure_exit_of_timeInv _ _ _ _ _ _ _ _ hBI]
    rcases hBR with ⟨rfl, rfl⟩ | hEq
    · exact pow_ne_zero 2 hu0
    · cases B <;> cases R <;> simp_all [mul_ne_zero hu0 hU]
  dsimp only
  exact ⟨by rw [hrev.1, div_self (hn false false (Or.inr rfl))],
    by rw [hrev.2.1, div_self (hn true true (Or.inr rfl))],
    by rw [hrev.2.2.1, div_self (hn true false (Or.inl ⟨rfl, rfl⟩))]⟩

private lemma reverse_cell_joint_values (u p₀ p₁ p₂ : ℝ) (hu : u ∈ Set.Icc 0 1)
    (h₀ : p₀ ∈ Set.Icc 0 1) (h₁ : p₁ ∈ Set.Icc 0 1) (h₂ : p₂ ∈ Set.Icc 0 1) (m : ℤ)
    (c B R : Bool) :
    (modelBOneHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂).real
        {ω | ω.2 m = c ∧
          halfStepEven ω.2 ω.1 (2 * m - 1) = B ∧ halfStepEven ω.2 ω.1 (2 * m) = R} =
      match c, B, R with
      | true, false, false => u * probCompl u * p₀
      | false, false, false => u * probCompl u * probCompl p₀
      | true, true, true => u * probCompl u * p₀
      | false, true, true => u * probCompl u * probCompl p₀
      | false, false, true => u ^ 2 * probCompl p₁
      | true, false, true => u ^ 2 * p₁ + (probCompl u) ^ 2 * p₂
      | false, true, false => (probCompl u) ^ 2 * probCompl p₂
      | true, true, false => 0 := by
  simp_rw [halfStepEven_odd, halfStepEven_even]
  rw [cell_event_eval hu h₀ h₁ h₂ m
    (fun a b c' ↦ c' = c ∧ (cellStep c' a b).1 = B ∧ (cellStep c' a b).2 = R)]
  fin_cases c <;> fin_cases B <;> fin_cases R <;>
    (simp only [probCompl_def]; conv_lhs => simp) <;> ring

/-- Reverse cell-type Eq. (4) relating joint exit-and-cell probabilities to `auxR0..auxR3`. -/
theorem modelBOneHalfStepMeasure_reverse_cell_eq (u p₀ p₁ p₂ : ℝ) (hu : u ∈ Set.Icc 0 1)
    (h₀ : p₀ ∈ Set.Icc 0 1) (h₁ : p₁ ∈ Set.Icc 0 1) (h₂ : p₂ ∈ Set.Icc 0 1)
    (hBI : SatisfiesTimeInv u p₂) (m : ℤ) :
    let μ := modelBOneHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂
    (μ.real {ω | ω.2 m = true ∧ halfStepEven ω.2 ω.1 (2 * m - 1) = false ∧
        halfStepEven ω.2 ω.1 (2 * m) = false} = auxR0 p₀ * μ.real {ω |
      halfStepEven ω.2 ω.1 (2 * m - 1) = false ∧ halfStepEven ω.2 ω.1 (2 * m) = false}) ∧
    (μ.real {ω | ω.2 m = true ∧ halfStepEven ω.2 ω.1 (2 * m - 1) = true ∧
        halfStepEven ω.2 ω.1 (2 * m) = true} = auxR3 p₀ * μ.real {ω |
      halfStepEven ω.2 ω.1 (2 * m - 1) = true ∧ halfStepEven ω.2 ω.1 (2 * m) = true}) ∧
    (μ.real {ω | ω.2 m = false ∧ halfStepEven ω.2 ω.1 (2 * m - 1) = false ∧
        halfStepEven ω.2 ω.1 (2 * m) = true} = probCompl (auxR1 u p₁) * μ.real {ω |
      halfStepEven ω.2 ω.1 (2 * m - 1) = false ∧ halfStepEven ω.2 ω.1 (2 * m) = true}) ∧
    (μ.real {ω | ω.2 m = true ∧ halfStepEven ω.2 ω.1 (2 * m - 1) = false ∧
        halfStepEven ω.2 ω.1 (2 * m) = true} = auxR1 u p₁ * μ.real {ω |
      halfStepEven ω.2 ω.1 (2 * m - 1) = false ∧ halfStepEven ω.2 ω.1 (2 * m) = true}) ∧
    (μ.real {ω | ω.2 m = false ∧ halfStepEven ω.2 ω.1 (2 * m - 1) = true ∧
        halfStepEven ω.2 ω.1 (2 * m) = false} = μ.real {ω |
      halfStepEven ω.2 ω.1 (2 * m - 1) = true ∧ halfStepEven ω.2 ω.1 (2 * m) = false}) ∧
    (μ.real {ω | ω.2 m = true ∧ halfStepEven ω.2 ω.1 (2 * m - 1) = true ∧
        halfStepEven ω.2 ω.1 (2 * m) = false} = auxR2 * μ.real {ω |
      halfStepEven ω.2 ω.1 (2 * m - 1) = true ∧ halfStepEven ω.2 ω.1 (2 * m) = false}) := by
  have hU_pos : 0 < probCompl u := probCompl_pos_of_satisfiesTimeInv hu h₂ hBI
  have hu1 : u ≠ 1 := by intro h; rw [h, probCompl_one] at hU_pos; exact lt_irrefl 0 hU_pos
  have hr1 := probCompl_sq_mul_auxR1 (p₁ := p₁) hu1
  have hR1 := probCompl_sq_mul_probCompl_auxR1 (p₁ := p₁) hu1
  have hBI' := hBI; rw [satisfiesTimeInv_def, probCompl_def p₂] at hBI'; dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [reverse_cell_joint_values, modelBOneHalfStepMeasure_exit, auxR0_def]; dsimp only; ring
  · rw [reverse_cell_joint_values, modelBOneHalfStepMeasure_exit, auxR3_def]; dsimp only; ring
  · rw [reverse_cell_joint_values, modelBOneHalfStepMeasure_exit_of_timeInv _ _ _ _ _ _ _ _ hBI]
    dsimp only; rw [mul_comm (probCompl (auxR1 u p₁)), hR1, mul_comm]
  · rw [reverse_cell_joint_values, modelBOneHalfStepMeasure_exit_of_timeInv _ _ _ _ _ _ _ _ hBI]
    dsimp only; rw [mul_comm (auxR1 u p₁), hr1, probCompl_def p₁]; linarith
  · rw [reverse_cell_joint_values, modelBOneHalfStepMeasure_exit]
  · rw [reverse_cell_joint_values, modelBOneHalfStepMeasure_exit, auxR2_def, zero_mul]

/-- Conditional quotient reverse cell probabilities for `(B = false, R = true)` on `[0, 1]`. -/
theorem modelBOneHalfStepMeasure_reverse_cell_cond_false_true (u p₀ p₁ p₂ : ℝ)
    (hu : u ∈ Set.Icc 0 1) (h₀ : p₀ ∈ Set.Icc 0 1) (h₁ : p₁ ∈ Set.Icc 0 1)
    (h₂ : p₂ ∈ Set.Icc 0 1) (hBI : SatisfiesTimeInv u p₂) (m : ℤ) :
    let μ := modelBOneHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂
    (μ.real {ω | ω.2 m = true ∧ halfStepEven ω.2 ω.1 (2 * m - 1) = false ∧
        halfStepEven ω.2 ω.1 (2 * m) = true} / μ.real {ω |
      halfStepEven ω.2 ω.1 (2 * m - 1) = false ∧ halfStepEven ω.2 ω.1 (2 * m) = true} =
      auxR1 u p₁) ∧
    (μ.real {ω | ω.2 m = false ∧ halfStepEven ω.2 ω.1 (2 * m - 1) = false ∧
        halfStepEven ω.2 ω.1 (2 * m) = true} / μ.real {ω |
      halfStepEven ω.2 ω.1 (2 * m - 1) = false ∧ halfStepEven ω.2 ω.1 (2 * m) = true} =
      probCompl (auxR1 u p₁)) := by
  have hrev := modelBOneHalfStepMeasure_reverse_cell_eq u p₀ p₁ p₂ hu h₀ h₁ h₂ hBI m
  have hU : probCompl u ≠ 0 := (probCompl_pos_of_satisfiesTimeInv hu h₂ hBI).ne'
  have hden : (modelBOneHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂).real
      {ω | halfStepEven ω.2 ω.1 (2 * m - 1) = false ∧ halfStepEven ω.2 ω.1 (2 * m) = true} ≠ 0 :=
    by rw [modelBOneHalfStepMeasure_exit_of_timeInv _ _ _ _ _ _ _ _ hBI]; exact pow_ne_zero 2 hU
  dsimp only; rw [hrev.2.2.2.1, hrev.2.2.1]
  exact ⟨mul_div_cancel_right₀ _ hden, mul_div_cancel_right₀ _ hden⟩

/-- Conditional quotient diagonal reverse cell probabilities (`r₀` and `r₃`) for `u ∈ (0, 1)`. -/
theorem modelBOneHalfStepMeasure_reverse_cell_cond_diag (u p₀ p₁ p₂ : ℝ) (hu : u ∈ Set.Ioo 0 1)
    (h₀ : p₀ ∈ Set.Icc 0 1) (h₁ : p₁ ∈ Set.Icc 0 1) (h₂ : p₂ ∈ Set.Icc 0 1) (m : ℤ) :
    let μ := modelBOneHalfStepMeasure u p₀ p₁ p₂ ⟨hu.1.le, hu.2.le⟩ h₀ h₁ h₂
    (μ.real {ω | ω.2 m = true ∧ halfStepEven ω.2 ω.1 (2 * m - 1) = false ∧
        halfStepEven ω.2 ω.1 (2 * m) = false} / μ.real {ω |
      halfStepEven ω.2 ω.1 (2 * m - 1) = false ∧ halfStepEven ω.2 ω.1 (2 * m) = false} =
      auxR0 p₀) ∧
    (μ.real {ω | ω.2 m = true ∧ halfStepEven ω.2 ω.1 (2 * m - 1) = true ∧
        halfStepEven ω.2 ω.1 (2 * m) = true} / μ.real {ω |
      halfStepEven ω.2 ω.1 (2 * m - 1) = true ∧ halfStepEven ω.2 ω.1 (2 * m) = true} =
      auxR3 p₀) := by
  have huIcc : u ∈ Set.Icc 0 1 := ⟨hu.1.le, hu.2.le⟩
  have hden : u * probCompl u ≠ 0 :=
    mul_ne_zero hu.1.ne' (by rw [probCompl_def]; linarith [hu.2])
  dsimp only; refine ⟨?_, ?_⟩
  · rw [reverse_cell_joint_values u p₀ p₁ p₂ huIcc h₀ h₁ h₂ m true false false,
      modelBOneHalfStepMeasure_exit u p₀ p₁ p₂ huIcc h₀ h₁ h₂ m false false, auxR0_def]
    dsimp only; exact mul_div_cancel_left₀ _ hden
  · rw [reverse_cell_joint_values u p₀ p₁ p₂ huIcc h₀ h₁ h₂ m true true true,
      modelBOneHalfStepMeasure_exit u p₀ p₁ p₂ huIcc h₀ h₁ h₂ m true true, auxR3_def]
    dsimp only; exact mul_div_cancel_left₀ _ hden

/-- Conditional quotient reverse cell probabilities for `(B = true, R = false)` (`r₂ = 0`) when
`u ≠ 0` and `SatisfiesTimeInv u p₂` holds. -/
theorem modelBOneHalfStepMeasure_reverse_cell_cond_true_false (u p₀ p₁ p₂ : ℝ)
    (hu : u ∈ Set.Icc 0 1) (hu0 : u ≠ 0) (h₀ : p₀ ∈ Set.Icc 0 1) (h₁ : p₁ ∈ Set.Icc 0 1)
    (h₂ : p₂ ∈ Set.Icc 0 1) (hBI : SatisfiesTimeInv u p₂) (m : ℤ) :
    let μ := modelBOneHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂
    (μ.real {ω | ω.2 m = false ∧ halfStepEven ω.2 ω.1 (2 * m - 1) = true ∧
        halfStepEven ω.2 ω.1 (2 * m) = false} / μ.real {ω |
      halfStepEven ω.2 ω.1 (2 * m - 1) = true ∧ halfStepEven ω.2 ω.1 (2 * m) = false} = 1) ∧
    (μ.real {ω | ω.2 m = true ∧ halfStepEven ω.2 ω.1 (2 * m - 1) = true ∧
        halfStepEven ω.2 ω.1 (2 * m) = false} / μ.real {ω |
      halfStepEven ω.2 ω.1 (2 * m - 1) = true ∧ halfStepEven ω.2 ω.1 (2 * m) = false} =
      auxR2) := by
  have hrev := modelBOneHalfStepMeasure_reverse_cell_eq u p₀ p₁ p₂ hu h₀ h₁ h₂ hBI m
  have hden : (modelBOneHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂).real
      {ω | halfStepEven ω.2 ω.1 (2 * m - 1) = true ∧ halfStepEven ω.2 ω.1 (2 * m) = false} ≠ 0 :=
    by rw [modelBOneHalfStepMeasure_exit_of_timeInv _ _ _ _ _ _ _ _ hBI]; exact pow_ne_zero 2 hu0
  dsimp only
  exact ⟨by rw [hrev.2.2.2.2.1, div_self hden],
    by rw [hrev.2.2.2.2.2, mul_div_cancel_right₀ _ hden]⟩

/-! ### Total probability equation -/

/-- Exact total probability Eq. (5) of a mismatch cell (`true`) at cell `m`. -/
theorem modelBOneHalfStepMeasure_cell_true (u p₀ p₁ p₂ : ℝ) (hu : u ∈ Set.Icc 0 1)
    (h₀ : p₀ ∈ Set.Icc 0 1) (h₁ : p₁ ∈ Set.Icc 0 1) (h₂ : p₂ ∈ Set.Icc 0 1) (m : ℤ) :
    (modelBOneHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂).real {ω | ω.2 m = true} =
      (probCompl u) ^ 2 * p₂ + 2 * u * probCompl u * p₀ + u ^ 2 * p₁ := by
  rw [cell_event_eval hu h₀ h₁ h₂ m (fun _ _ c ↦ c = true)]; (conv_lhs => simp); ring

/-- The total mismatch cell probability equals `1 / 2` iff `SatisfiesTotalProb u p₀ p₁ p₂`. -/
theorem modelBOneHalfStepMeasure_cell_true_eq_half_iff (u p₀ p₁ p₂ : ℝ) (hu : u ∈ Set.Icc 0 1)
    (h₀ : p₀ ∈ Set.Icc 0 1) (h₁ : p₁ ∈ Set.Icc 0 1) (h₂ : p₂ ∈ Set.Icc 0 1) (m : ℤ) :
    (modelBOneHalfStepMeasure u p₀ p₁ p₂ hu h₀ h₁ h₂).real {ω | ω.2 m = true} = 1 / 2 ↔
      SatisfiesTotalProb u p₀ p₁ p₂ := by
  rw [modelBOneHalfStepMeasure_cell_true, satisfiesTotalProb_def]

end Papers.arxiv_2212_01582
