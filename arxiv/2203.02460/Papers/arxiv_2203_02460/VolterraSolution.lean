module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Nualart, Bhargobjyoti Saikia, "Error
   Distribution Of The Euler Approximation Scheme For Stochastic Volterra Integral Equations",
   arXiv:2203.02460, https://arxiv.org/abs/2203.02460. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02460.VolterraSVE

import Mathlib.Analysis.Normed.Group.Real
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Target Stochastic Volterra Equation: Existence, Uniqueness, and Regularity

Specializes the general Lipschitz Picard solver (`VolterraSVE.lean`) to Nualart–Saikia's target
stochastic Volterra integral equation `\eqref{volterra}`:
$$X_t = X_0 + \int_0^t (t - s)^\alpha \sigma(X_s)\,dW_s, \qquad t \in [0, T],$$
for $X_0 \in \mathbb{R}$, $\alpha \in (-1/2, 1/2)$, and Lipschitz $\sigma : \mathbb{R} \to
\mathbb{R}$, establishing existence with a.s. continuous paths, $L^2$-uniqueness, uniform $L^p$
moment boundedness `\eqref{sup}`, and $L^p$ regularity `\eqref{rgla}` for every $p \ge 2$.

## Main declarations

* `Papers.«arxiv-2203.02460».IsVolterraSolution`: solution predicate for `\eqref{volterra}`.
* `Papers.«arxiv-2203.02460».isVolterraSolution_ae_eq`: $L^2$-uniqueness on $[0, T]$.
* `Papers.«arxiv-2203.02460».exists_isVolterraSolution`: existence on $[0, T]$ with a.s.
  continuous paths and uniform $L^{2k}$ moment bounds.
* `Papers.«arxiv-2203.02460».volterraSolution_sup_moment_lt`,
  `Papers.«arxiv-2203.02460».volterraSolution_increment_moment_le`: estimates `\eqref{sup}` and
  `\eqref{rgla}` for any solution and any $p \ge 2$.

## Source correspondence

* `main.tex` (`arXiv:2203.02460v1`):
  - `\eqref{volterra}` (`L107–111`): `IsVolterraSolution`.
  - Section 3 (`L213–221`): existence, uniqueness, `\eqref{sup}`, and `\eqref{rgla}`.
-/

namespace Papers.arxiv_2203_02460

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

/-- Composing a strongly predictable real-valued process with a continuous function yields a
strongly predictable process. -/
theorem isStronglyPredictable_comp_of_continuous {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {σ : ℝ → ℝ} (hσ : Continuous σ)
    {Z : ℝ≥0 → Ω → ℝ} (hZ : IsStronglyPredictable ℱ Z) :
    IsStronglyPredictable ℱ (fun s ω ↦ σ (Z s ω)) :=
  hσ.comp_stronglyMeasurable hZ

/-- Solution predicate for the target stochastic Volterra equation `\eqref{volterra}` on
`[0, T]`: $X_t = X_0 + \int_0^t (t - s)^\alpha \sigma(X_s)\,dW_s$. -/
def IsVolterraSolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (α : ℝ) (T : ℝ≥0)
    (X₀ : ℝ) (σ : ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) : Prop :=
  IsGeneralVolterraSolution ℱ P hW α T (fun _ _ ↦ X₀) (fun _ _ ↦ σ) X

theorem isVolterraSolution_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (α : ℝ) (T : ℝ≥0)
    (X₀ : ℝ) (σ : ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) :
    IsVolterraSolution ℱ P hW α T X₀ σ X ↔
      IsGeneralVolterraSolution ℱ P hW α T (fun _ _ ↦ X₀) (fun _ _ ↦ σ) X := by rfl

theorem IsVolterraSolution.toGeneral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredPreBrownianReal ℱ W P} {α : ℝ} {T : ℝ≥0}
    {X₀ : ℝ} {σ : ℝ → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsVolterraSolution ℱ P hW α T X₀ σ X) :
    IsGeneralVolterraSolution ℱ P hW α T (fun _ _ ↦ X₀) (fun _ _ ↦ σ) X :=
  hX

theorem IsVolterraSolution.stronglyPredictable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredPreBrownianReal ℱ W P} {α : ℝ} {T : ℝ≥0}
    {X₀ : ℝ} {σ : ℝ → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsVolterraSolution ℱ P hW α T X₀ σ X) :
    IsStronglyPredictable ℱ X :=
  hX.1

theorem IsVolterraSolution.memLp_two {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredPreBrownianReal ℱ W P} {α : ℝ} {T : ℝ≥0}
    {X₀ : ℝ} {σ : ℝ → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsVolterraSolution ℱ P hW α T X₀ σ X) :
    ∀ t ≤ T, MemLp (X t) 2 P :=
  hX.2

theorem IsVolterraSolution.eLpNorm_two_bdd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredPreBrownianReal ℱ W P} {α : ℝ} {T : ℝ≥0}
    {X₀ : ℝ} {σ : ℝ → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsVolterraSolution ℱ P hW α T X₀ σ X) :
    ∃ M : ℝ, ∀ t ≤ T, (eLpNorm (X t) 2 P).toReal ≤ M :=
  hX.3

theorem IsVolterraSolution.eq_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredPreBrownianReal ℱ W P} {α : ℝ} {T : ℝ≥0}
    {X₀ : ℝ} {σ : ℝ → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsVolterraSolution ℱ P hW α T X₀ σ X) :
    ∀ t ≤ T, X t =ᵐ[P] fun ω ↦ X₀ +
      hW.itoIntegral (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * σ (X s ω')) t ω :=
  hX.4

private lemma eLpNorm_const_toReal_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (c : ℝ) (q : ℝ≥0∞) :
    (eLpNorm (fun _ : Ω ↦ c) q P).toReal ≤ |c| := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [eLpNorm_exponent_zero aestronglyMeasurable_const]
    simp
  · rw [eLpNorm_const c hq0 (IsProbabilityMeasure.ne_zero P), measure_univ, ENNReal.one_rpow,
      mul_one, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)]

/-- Pathwise `P`-a.e. uniqueness for solutions of `\eqref{volterra}` on `[0, T]`. -/
theorem isVolterraSolution_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) {T : ℝ≥0} {X₀ : ℝ}
    {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
    {X₁ X₂ : ℝ≥0 → Ω → ℝ}
    (hX₁ : IsVolterraSolution ℱ P hW α T X₀ σ X₁)
    (hX₂ : IsVolterraSolution ℱ P hW α T X₀ σ X₂) :
    ∀ t ≤ T, X₁ t =ᵐ[P] X₂ t :=
  isGeneralVolterraSolution_ae_eq hW hc hα_lo
    (fun _ hZ ↦ isStronglyPredictable_comp_of_continuous hσ.continuous hZ)
    (fun _ _ x y ↦ by simpa only [Real.dist_eq] using hσ.dist_le_mul x y)
    (fun _ _ ↦ memLp_const (σ 0)) (M₀ := |σ 0|)
    (fun _ _ ↦ eLpNorm_const_toReal_le (σ 0) 2) hX₁.toGeneral hX₂.toGeneral

/-- Existence of a solution to `\eqref{volterra}` on `[0, T]` with a.s. continuous sample paths
and uniform `L^{2k}` bounds for any `k ≥ 1` with `2k(α + 1/2) > 1`. -/
theorem exists_isVolterraSolution_of_memLp_two_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {k : ℕ} (hk : 1 ≤ k) (hq : 1 < 2 * (k : ℝ) * (α + 1 / 2))
    (X₀ : ℝ) {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ) :
    ∃ X : ℝ≥0 → Ω → ℝ,
      IsVolterraSolution ℱ P hW α T X₀ σ X ∧
      (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ∧
      (∀ t ≤ T, MemLp (X t) (2 * k : ℕ) P) ∧
      (∃ M : ℝ, 0 ≤ M ∧ ∀ t ≤ T, (eLpNorm (X t) (2 * k : ℕ) P).toReal ≤ M) := by
  obtain ⟨X, hX_sol, hX_cont, hX_lp, hX_bdd⟩ := exists_generalVolterraSVE_of_memLp hW hc
    hα_lo hα_hi hk hq (F := fun _ _ ↦ X₀) stronglyMeasurable_const
    (fun _ _ ↦ memLp_const X₀) (M_F := |X₀|) (fun _ _ ↦ eLpNorm_const_toReal_le X₀ _)
    (fun _ hZ ↦ isStronglyPredictable_comp_of_continuous hσ.continuous hZ)
    (fun _ _ x y ↦ by simpa only [Real.dist_eq] using hσ.dist_le_mul x y)
    (fun _ _ ↦ memLp_const (σ 0)) (M₀ := |σ 0|)
    (fun _ _ ↦ eLpNorm_const_toReal_le (σ 0) _)
  refine ⟨X, hX_sol, ?_, hX_lp, hX_bdd⟩
  filter_upwards [hX_cont] with ω hω
  have hsum : (fun t ↦ X t ω) = fun t ↦ (X t ω - X₀) + X₀ := by ext t; ring
  rw [hsum]
  exact hω.add continuous_const

private lemma exists_nat_ge_and_mul_gt {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (k : ℕ) :
    ∃ k₀ : ℕ, max k 1 ≤ k₀ ∧ 1 < 2 * (k₀ : ℝ) * (α + 1 / 2) := by
  have hpos : 0 < 2 * (α + 1 / 2) := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (2 * (α + 1 / 2)))
  refine ⟨max m (max k 1), le_max_right _ _, ?_⟩
  have hm_lt : 1 / (2 * (α + 1 / 2)) < ((max m (max k 1) : ℕ) : ℝ) :=
    lt_of_lt_of_le hm (by exact_mod_cast le_max_left m (max k 1))
  have hmul := (div_lt_iff₀ hpos).mp hm_lt
  linarith

/-- Unconditional existence of an a.s.-continuous solution to `\eqref{volterra}` on `[0, T]`. -/
theorem exists_isVolterraSolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    (T : ℝ≥0) (X₀ : ℝ) {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ) :
    ∃ X : ℝ≥0 → Ω → ℝ,
      IsVolterraSolution ℱ P hW α T X₀ σ X ∧
      (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) := by
  obtain ⟨k₀, hk₀_ge, hq⟩ := exists_nat_ge_and_mul_gt hα_lo 1
  obtain ⟨X, hX_sol, hX_cont, _, _⟩ := exists_isVolterraSolution_of_memLp_two_mul hW hc
    hα_lo hα_hi (le_trans (le_max_right 1 1) hk₀_ge) hq X₀ hσ
  exact ⟨X, hX_sol, hX_cont⟩

/-- Every solution of `\eqref{volterra}` on `[0, T]` belongs uniformly to `L^{2k}(P)` for every
`k : ℕ`. -/
theorem memLp_two_mul_of_isVolterraSolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
    {X : ℝ≥0 → Ω → ℝ} (hX : IsVolterraSolution ℱ P hW α T X₀ σ X)
    (k : ℕ) :
    (∀ t ≤ T, MemLp (X t) (2 * k : ℕ) P) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≤ T, (eLpNorm (X t) (2 * k : ℕ) P).toReal ≤ M := by
  obtain ⟨k₀, hk₀_ge, hq⟩ := exists_nat_ge_and_mul_gt hα_lo k
  have hk₀_1 : 1 ≤ k₀ := le_trans (le_max_right k 1) hk₀_ge
  have hk_le_k₀ : k ≤ k₀ := le_trans (le_max_left k 1) hk₀_ge
  have h2k_le : ((2 * k : ℕ) : ℝ≥0∞) ≤ (2 * k₀ : ℕ) := by
    exact_mod_cast (by omega : 2 * k ≤ 2 * k₀)
  obtain ⟨X₀_sol, hX₀_sol, _, hX₀_lp, ⟨M, hM_nn, hX₀_le⟩⟩ :=
    exists_isVolterraSolution_of_memLp_two_mul hW hc hα_lo hα_hi hk₀_1 hq X₀ hσ
  have hae : ∀ t ≤ T, X t =ᵐ[P] X₀_sol t :=
    isVolterraSolution_ae_eq hW hc hα_lo hσ hX hX₀_sol
  refine ⟨fun t ht ↦ ((hX₀_lp t ht).mono_exponent h2k_le).ae_eq (hae t ht).symm,
    M, hM_nn, fun t ht ↦ ?_⟩
  rw [eLpNorm_congr_ae (hae t ht)]
  exact (ENNReal.toReal_mono (hX₀_lp t ht).eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le h2k_le)).trans (hX₀_le t ht)

/-- Uniform `L^{2k}(P)` increment estimate for any solution of `\eqref{volterra}` on `[0, T]`,
for every `k ≥ 1`. -/
theorem eLpNorm_sub_two_mul_le_of_isVolterraSolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
    {X : ℝ≥0 → Ω → ℝ} (hX : IsVolterraSolution ℱ P hW α T X₀ σ X)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ≤ T, ∀ t ≤ T,
      (eLpNorm (fun ω ↦ X t ω - X s ω) (2 * k : ℕ) P).toReal ≤
        C * |(t : ℝ) - (s : ℝ)| ^ (α + 1 / 2) := by
  obtain ⟨hX_lp, ⟨M, hM_nn, hX_le⟩⟩ :=
    memLp_two_mul_of_isVolterraSolution hW hc hα_lo hα_hi hσ hX k
  obtain ⟨C₀, hC₀_pos, hker⟩ := eLpNorm_volterraItoIntegral_sub_two_mul_le hW hc hα_lo hα_hi
  have hb_pred : ∀ Z : ℝ≥0 → Ω → ℝ, IsStronglyPredictable ℱ Z →
      IsStronglyPredictable ℱ (fun s ω ↦ σ (Z s ω)) :=
    fun _ hZ ↦ isStronglyPredictable_comp_of_continuous hσ.continuous hZ
  have hb_lip : ∀ s : ℝ≥0, ∀ (_ : Ω) x y, |σ x - σ y| ≤ (L : ℝ) * |x - y| :=
    fun _ _ x y ↦ by simpa only [Real.dist_eq] using hσ.dist_le_mul x y
  let M_σ : ℝ := |σ 0| + (L : ℝ) * M
  have hM_σ_nn : 0 ≤ M_σ := by positivity
  have hσX_pred : IsStronglyPredictable ℱ (fun s ω ↦ σ (X s ω)) :=
    hb_pred X hX.stronglyPredictable
  have hσX_lp : ∀ u ≤ T, MemLp (fun ω ↦ σ (X u ω)) (2 * k : ℕ) P := fun u hu ↦
    (memLp_b_of_memLp hb_pred hb_lip hk hX.stronglyPredictable
      (memLp_const (σ 0)) (hX_lp u hu)).1
  have hσX_le : ∀ u ≤ T, (eLpNorm (fun ω ↦ σ (X u ω)) (2 * k : ℕ) P).toReal ≤ M_σ :=
    fun u hu ↦ by
    have hbd := (memLp_b_of_memLp hb_pred hb_lip hk hX.stronglyPredictable
      (memLp_const (σ 0)) (hX_lp u hu)).2
    exact hbd.trans (add_le_add (eLpNorm_const_toReal_le (σ 0) _)
      (mul_le_mul_of_nonneg_left (hX_le u hu) L.coe_nonneg))
  let C : ℝ := Real.sqrt (k * (2 * k - 1)) * M_σ * Real.sqrt C₀
  have hC_nn : 0 ≤ C := by positivity
  refine ⟨C, hC_nn, fun s hs t ht ↦ ?_⟩
  have hord : ∀ u v : ℝ≥0, u ≤ v → v ≤ T →
      (eLpNorm (fun ω ↦ X v ω - X u ω) (2 * k : ℕ) P).toReal ≤
        C * ((v : ℝ) - (u : ℝ)) ^ (α + 1 / 2) := by
    intro u v huv hvT
    have huT : u ≤ T := huv.trans hvT
    have hae : (fun ω ↦ X v ω - X u ω) =ᵐ[P] fun ω ↦
        hW.itoIntegral (fun r ω' ↦ volterraKernel α (v : ℝ) (r : ℝ) * σ (X r ω')) v ω -
        hW.itoIntegral (fun r ω' ↦ volterraKernel α (u : ℝ) (r : ℝ) * σ (X r ω')) u ω := by
      filter_upwards [hX.eq_ae v hvT, hX.eq_ae u huT] with ω hv hu
      rw [hv, hu]
      ring
    rw [eLpNorm_congr_ae hae]
    exact hker hk huv hσX_pred (fun r hr ↦ hσX_lp r (hr.2.trans hvT)) hM_σ_nn
      (fun r hr ↦ hσX_le r (hr.2.trans hvT))
  rcases le_total s t with hst | hts
  · have hdt : 0 ≤ (t : ℝ) - (s : ℝ) := sub_nonneg.mpr (by exact_mod_cast hst)
    simpa only [abs_of_nonneg hdt] using hord s t hst ht
  · have hds : 0 ≤ (s : ℝ) - (t : ℝ) := sub_nonneg.mpr (by exact_mod_cast hts)
    have hneg : (fun ω ↦ X t ω - X s ω) = -(fun ω ↦ X s ω - X t ω) := by
      ext ω; simp [Pi.neg_apply]
    rw [hneg, eLpNorm_neg, abs_sub_comm, abs_of_nonneg hds]
    exact hord t s hts hs

private lemma exists_two_mul_ge (p : ℝ) :
    ∃ k : ℕ, 1 ≤ k ∧ p ≤ ((2 * k : ℕ) : ℝ) := by
  obtain ⟨m, hm⟩ := exists_nat_ge p
  refine ⟨max m 1, le_max_right _ _, ?_⟩
  have h1 : p ≤ (max m 1 : ℕ) := hm.trans (by exact_mod_cast le_max_left m 1)
  have h2 : ((max m 1 : ℕ) : ℝ) ≤ ((2 * max m 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_left (max m 1) zero_lt_two
  exact h1.trans h2

/-- Uniform `L^p(P)` moment bound `\eqref{sup}` (`main.tex:215–217`): for any solution of
`\eqref{volterra}` and any `p ≥ 2`, $\sup_{0 \le t \le T} \mathbb{E}[|X_t|^p] < C_p$. -/
theorem volterraSolution_moment_lt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
    {X : ℝ≥0 → Ω → ℝ} (hX : IsVolterraSolution ℱ P hW α T X₀ σ X)
    {p : ℝ} (hp : 2 ≤ p) :
    ∃ C_p : ℝ, 0 < C_p ∧ ∀ t ≤ T, ∫ ω, |X t ω| ^ p ∂P < C_p := by
  obtain ⟨k, _, hpk⟩ := exists_two_mul_ge p
  obtain ⟨hX_lp, ⟨M, hM_nn, hX_le⟩⟩ :=
    memLp_two_mul_of_isVolterraSolution hW hc hα_lo hα_hi hσ hX k
  have hp_pos : 0 < p := lt_of_lt_of_le (by norm_num) hp
  refine ⟨M ^ p + 1, by positivity, fun t ht ↦ ?_⟩
  exact lt_of_le_of_lt
    (integral_rpow_abs_le_of_eLpNorm_le (hX_lp t ht) hp_pos hpk hM_nn (hX_le t ht))
    (lt_add_one _)

/-- Exact supremum version of `\eqref{sup}` (`main.tex:216`). -/
theorem volterraSolution_sup_moment_lt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
    {X : ℝ≥0 → Ω → ℝ} (hX : IsVolterraSolution ℱ P hW α T X₀ σ X)
    {p : ℝ} (hp : 2 ≤ p) :
    ∃ C_p : ℝ, 0 < C_p ∧ (⨆ t : Set.Iic T, ∫ ω, |X t.1 ω| ^ p ∂P) < C_p := by
  obtain ⟨C₀, hC₀_pos, hbd⟩ := volterraSolution_moment_lt hW hc hα_lo hα_hi hσ hX hp
  refine ⟨C₀ + 1, by positivity, ?_⟩
  have hsup_le : (⨆ t : Set.Iic T, ∫ ω, |X t.1 ω| ^ p ∂P) ≤ C₀ :=
    ciSup_le fun t ↦ (hbd t.1 t.2).le
  exact lt_of_le_of_lt hsup_le (lt_add_one C₀)

/-- `L^p(P)` time-increment bound `\eqref{rgla}` (`main.tex:219–221`): for any solution of
`\eqref{volterra}` and any `p ≥ 2`, $\mathbb{E}[|X_t - X_s|^p] \le C_p |t - s|^{p(\alpha + 1/2)}$
for all $s, t \in [0, T]$. -/
theorem volterraSolution_increment_moment_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
    {X : ℝ≥0 → Ω → ℝ} (hX : IsVolterraSolution ℱ P hW α T X₀ σ X)
    {p : ℝ} (hp : 2 ≤ p) :
    ∃ C_p : ℝ, 0 < C_p ∧ ∀ s ≤ T, ∀ t ≤ T,
      ∫ ω, |X t ω - X s ω| ^ p ∂P ≤ C_p * |(t : ℝ) - (s : ℝ)| ^ (p * (α + 1 / 2)) := by
  obtain ⟨k, hk, hpk⟩ := exists_two_mul_ge p
  obtain ⟨hX_lp, _⟩ := memLp_two_mul_of_isVolterraSolution hW hc hα_lo hα_hi hσ hX k
  obtain ⟨C, hC_nn, hinc⟩ :=
    eLpNorm_sub_two_mul_le_of_isVolterraSolution hW hc hα_lo hα_hi hσ hX hk
  have hp_pos : 0 < p := lt_of_lt_of_le (by norm_num) hp
  refine ⟨C ^ p + 1, by positivity, fun s hs t ht ↦ ?_⟩
  have hdiff_lp : MemLp (fun ω ↦ X t ω - X s ω) (2 * k : ℕ) P :=
    (hX_lp t ht).sub (hX_lp s hs)
  have hR_nn : 0 ≤ C * |(t : ℝ) - (s : ℝ)| ^ (α + 1 / 2) :=
    mul_nonneg hC_nn (Real.rpow_nonneg (abs_nonneg _) _)
  have hint := integral_rpow_abs_le_of_eLpNorm_le hdiff_lp hp_pos hpk hR_nn (hinc s hs t ht)
  have hrpow : (C * |(t : ℝ) - (s : ℝ)| ^ (α + 1 / 2)) ^ p =
      C ^ p * |(t : ℝ) - (s : ℝ)| ^ (p * (α + 1 / 2)) := by
    rw [Real.mul_rpow hC_nn (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (abs_nonneg _), mul_comm (α + 1 / 2) p]
  rw [hrpow] at hint
  exact hint.trans (mul_le_mul_of_nonneg_right (le_of_lt (lt_add_one _))
    (Real.rpow_nonneg (abs_nonneg _) _))

end

end

end Papers.arxiv_2203_02460
