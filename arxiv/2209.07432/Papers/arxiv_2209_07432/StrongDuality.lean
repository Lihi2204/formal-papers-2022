module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Covella, Giovanni Fantuzzi,
   "Uncertainty propagation for nonlinear dynamics: A polynomial optimization approach",
   arXiv:2209.07432, https://arxiv.org/abs/2209.07432, DOI:
   https://doi.org/10.23919/ACC55779.2023.10156169. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Order.Positivstellensatz
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.Order.Real
public import Papers.arxiv_2209_07432.Defs

import PaperLib.Data.EReal.Lattice
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Quasiconvex
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sion
import Papers.arxiv_2209_07432.Liouville
import Papers.arxiv_2209_07432.LiouvilleSetup
import Papers.arxiv_2209_07432.Method
import Papers.arxiv_2209_07432.SOS
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Strong Duality via Sion's Minimax Theorem and Compact SOS Convergence

This module proves strong duality `p⋆ = d⋆` and compact SOS convergence `p⋆ = d⋆ = lim d_ω⋆`
from Covella and Fantuzzi (`arXiv:2209.07432`) under standard Lean axioms:

- Definition of the measure-multiplier Lagrangian `lagrangian` (`Sections/05-proofs.tex:172–181`)
  and verification of `\label{e:strong-duality:step1}` (`strong_duality_step1`).
- Weak-* embedding of `Prob(X₀) × T Prob(Ω) × Prob(X)` into `WeakDual ℝ C(X₀, ℝ) × ...` and
  application of Sion's minimax theorem (`Sion.minimax'`) to prove `\label{e:strong-duality:step2}`
  (`strong_duality_step2`).
- Dirac maximizer reduction and affine-in-time shift `v'(t, x) = v(t, x) + M_T + M_L(T - t)`
  proving `\label{e:strong-duality:step3}` (`strong_duality_step3`) and strong duality
  `\label{th:strong-duality}` (`strong_duality`).
- Archimedean compact convergence `p⋆ = d⋆ = lim_{ω → ∞} d_ω⋆`
  (`\label{th:sos-convergence-compact}`, `sos_convergence_compact`).

## Main declarations

- `Papers.arxiv_2209_07432.lagrangian`, `Papers.arxiv_2209_07432.lagrangian_def`: Lagrangian
  for the measure-theoretic primal linear program.
- `Papers.arxiv_2209_07432.strong_duality_step1`,
  `Papers.arxiv_2209_07432.strong_duality_step2`,
  `Papers.arxiv_2209_07432.strong_duality_step3`: the three minimax duality steps
  (`\label{e:strong-duality:step1}`–`\label{e:strong-duality:step3}`).
- `Papers.arxiv_2209_07432.strong_duality`: strong duality `p⋆ = d⋆`.
- `Papers.arxiv_2209_07432.sos_convergence_compact`: compact Archimedean convergence
  `\label{th:sos-convergence-compact}`.

## Source correspondence

- `\label{th:strong-duality}` (`Sections/02-method.tex:125–127`): `strong_duality`.
- `\label{th:sos-convergence-compact}` (`Sections/03-sos.tex:78–80`): `sos_convergence_compact`.
- `Sections/05-proofs.tex:172–183`: `lagrangian`.
- `\label{e:strong-duality:step1}`,
  `\label{e:strong-duality:step3}` (`Sections/05-proofs.tex:190–260`): `strong_duality_step1`,
  `strong_duality_step2`, `strong_duality_step3`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2209_07432

section LagrangianAndStep1

variable {n m : ℕ}

/-- Measure-multiplier Lagrangian `Λ(μ₀, μ, ν; v, β)` (`Sections/05-proofs.tex:172–181`) for the
occupation-measure relaxation `primalMeasureMaxExpectation`. -/
@[expose] noncomputable def lagrangian
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (c : Fin m → ℝ) (T : ℝ)
    (μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))
    (μ : FiniteMeasure (ℝ × EuclideanSpace ℝ (Fin n)))
    (ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))
    (v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (β : Fin m → ℝ) : ℝ :=
  ∑ j : Fin m, β j * c j +
    ∫ x, (v (0, x) - ∑ j : Fin m, β j * h x j) ∂(μ₀ : Measure _) +
    ∫ x, (g x - v (T, x)) ∂(ν : Measure _) +
    ∫ p : ℝ × EuclideanSpace ℝ (Fin n), lieDerivative f v p.1 p.2 ∂(μ : Measure _)

/-- Definitional unfolding of `lagrangian`. -/
theorem lagrangian_def
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (c : Fin m → ℝ) (T : ℝ)
    (μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))
    (μ : FiniteMeasure (ℝ × EuclideanSpace ℝ (Fin n)))
    (ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))
    (v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (β : Fin m → ℝ) :
    lagrangian f g h c T μ₀ μ ν v β =
      ∑ j : Fin m, β j * c j +
        ∫ x, (v (0, x) - ∑ j : Fin m, β j * h x j) ∂(μ₀ : Measure _) +
        ∫ x, (g x - v (T, x)) ∂(ν : Measure _) +
        ∫ p : ℝ × EuclideanSpace ℝ (Fin n), lieDerivative f v p.1 p.2 ∂(μ : Measure _) :=
  rfl

private lemma lieDerivative_continuous
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 1 (Function.uncurry f))
    {v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContDiff ℝ 1 v) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ lieDerivative f v p.1 p.2) := by
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ lieDerivative f v p.1 p.2) =
      fun p ↦ fderiv ℝ v p (1, f p.1 p.2) := funext fun p ↦
    lieDerivative_eq_fderiv ((hv.differentiable one_ne_zero).differentiableAt)
  rw [heq]
  exact (hv.continuous_fderiv one_ne_zero).clm_apply (continuous_const.prodMk hf.continuous)

private lemma integrable_of_continuousOn_massMeasuresOn
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))} (hΩ : IsCompact Ω) {T : ℝ}
    {μ : FiniteMeasure (ℝ × EuclideanSpace ℝ (Fin n))} (hμ : μ ∈ massMeasuresOn T Ω)
    {φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContinuousOn φ Ω) :
    Integrable φ (μ : Measure _) := by
  have hsupp : (μ : Measure _) Ωᶜ = 0 := (mem_massMeasuresOn_iff.mp hμ).2
  have hmem : ∀ᵐ p ∂(μ : Measure _), p ∈ Ω := mem_ae_iff.mpr hsupp
  have hmeas : AEStronglyMeasurable φ (μ : Measure _) := by
    have hrest : AEStronglyMeasurable φ ((μ : Measure _).restrict Ω) :=
      hφ.aestronglyMeasurable hΩ.measurableSet
    rwa [Measure.restrict_eq_self_of_ae_mem hmem] at hrest
  rcases Ω.eq_empty_or_nonempty with h_empty | hne
  · rw [h_empty, compl_empty] at hsupp
    have hzero : (μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))) = 0 :=
      Measure.measure_univ_eq_zero.mp hsupp
    rw [hzero]
    exact integrable_zero_measure
  · obtain ⟨C, hC⟩ := hΩ.exists_bound_of_continuousOn hφ
    refine (integrable_const C).mono' hmeas ?_
    filter_upwards [hmem] with p hp
    exact hC p hp

private lemma lagrangian_eq
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X₀ X : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    (hX₀ : IsCompact X₀) (hX : IsCompact X)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContinuousOn g X)
    {h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hh : ∀ j : Fin m, ContinuousOn (fun x ↦ h x j) X₀)
    (c : Fin m → ℝ)
    {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))} (hμ₀ : μ₀ ∈ probMeasuresOn X₀)
    (μ : FiniteMeasure (ℝ × EuclideanSpace ℝ (Fin n)))
    {ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))} (hν : ν ∈ probMeasuresOn X)
    {v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContDiff ℝ 1 v) (β : Fin m → ℝ) :
    lagrangian f g h c T μ₀ μ ν v β =
      ∑ j : Fin m, β j * c j +
        (∫ x, v (0, x) ∂(μ₀ : Measure _) - ∑ j : Fin m, β j * ∫ x, h x j ∂(μ₀ : Measure _)) +
        (∫ x, g x ∂(ν : Measure _) - ∫ x, v (T, x) ∂(ν : Measure _)) +
        ∫ p : ℝ × EuclideanSpace ℝ (Fin n), lieDerivative f v p.1 p.2 ∂(μ : Measure _) := by
  have hv0_int : Integrable (fun x ↦ v (0, x)) (μ₀ : Measure _) :=
    integrable_of_continuousOn_isCompact hX₀
      (hv.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn hμ₀
  have hh_int : ∀ j : Fin m, Integrable (fun x ↦ β j * h x j) (μ₀ : Measure _) := fun j ↦
    (integrable_of_continuousOn_isCompact hX₀ (hh j) hμ₀).const_mul (β j)
  have hsum_int : Integrable (fun x ↦ ∑ j : Fin m, β j * h x j) (μ₀ : Measure _) :=
    integrable_finsetSum Finset.univ fun j _ ↦ hh_int j
  have hg_int : Integrable g (ν : Measure _) := integrable_of_continuousOn_isCompact hX hg hν
  have hvT_int : Integrable (fun x ↦ v (T, x)) (ν : Measure _) :=
    integrable_of_continuousOn_isCompact hX
      (hv.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn hν
  rw [lagrangian_def, integral_sub hv0_int hsum_int, integral_sub hg_int hvT_int,
    integral_finsetSum Finset.univ fun j _ ↦ hh_int j]
  simp_rw [integral_const_mul]

private lemma iInf_lagrangian_of_admissible
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X₀ X : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    (hX₀ : IsCompact X₀) (hX : IsCompact X)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContinuousOn g X)
    {h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hh : ∀ j : Fin m, ContinuousOn (fun x ↦ h x j) X₀)
    (c : Fin m → ℝ)
    {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))} (hμ₀ : μ₀ ∈ probMeasuresOn X₀)
    (μ : FiniteMeasure (ℝ × EuclideanSpace ℝ (Fin n)))
    {ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))} (hν : ν ∈ probMeasuresOn X)
    (hid : IsRelaxedMeasuresIdentity f T μ₀ μ ν) (hmom : InitialMomentsLe μ₀ h c) :
    (⨅ (β : Fin m → ℝ) (_ : ∀ j : Fin m, 0 ≤ β j)
        (v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (_ : ContDiff ℝ 1 v),
        (lagrangian f g h c T μ₀ μ ν v β : EReal)) =
      ((∫ x, g x ∂(ν : Measure _) : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · refine (iInf_le _ (0 : Fin m → ℝ)).trans <| (iInf_le _ fun _ ↦ le_rfl).trans <|
      (iInf_le _ (0 : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)).trans <|
        (iInf_le _ contDiff_const).trans ?_
    have h0 : lagrangian f g h c T μ₀ μ ν (0 : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
        (0 : Fin m → ℝ) = ∫ x, g x ∂(ν : Measure _) := by
      have hzero : (0 : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) = fun _ ↦ (0 : ℝ) := rfl
      have hl := lagrangian_eq (f := f) (T := T) hX₀ hX hg hh c hμ₀ μ hν
        (v := fun _ : ℝ × EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) contDiff_const (0 : Fin m → ℝ)
      rw [hzero, hl]
      simp
    rw [h0]
  · refine le_iInf fun β ↦ le_iInf fun hβ ↦ le_iInf fun v ↦ le_iInf fun hv ↦ ?_
    rw [EReal.coe_le_coe_iff, lagrangian_eq hX₀ hX hg hh c hμ₀ μ hν hv β]
    have hinv := hid v hv
    have hβ_nonneg : 0 ≤ ∑ j : Fin m, β j * (c j - ∫ x, h x j ∂(μ₀ : Measure _)) :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hβ j) (sub_nonneg.mpr (hmom.2 j))
    have hsum_eq : ∑ j : Fin m, β j * c j - ∑ j : Fin m, β j * ∫ x, h x j ∂(μ₀ : Measure _) =
        ∑ j : Fin m, β j * (c j - ∫ x, h x j ∂(μ₀ : Measure _)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    linarith

private lemma iInf_lagrangian_eq_bot
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X₀ X : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    (hX₀ : IsCompact X₀) (hX : IsCompact X)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContinuousOn g X)
    {h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hh : ∀ j : Fin m, ContinuousOn (fun x ↦ h x j) X₀)
    (c : Fin m → ℝ)
    {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))} (hμ₀ : μ₀ ∈ probMeasuresOn X₀)
    (μ : FiniteMeasure (ℝ × EuclideanSpace ℝ (Fin n)))
    {ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))} (hν : ν ∈ probMeasuresOn X)
    (hcond : ¬(IsRelaxedMeasuresIdentity f T μ₀ μ ν ∧ InitialMomentsLe μ₀ h c)) :
    (⨅ (β : Fin m → ℝ) (_ : ∀ j : Fin m, 0 ≤ β j)
        (v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (_ : ContDiff ℝ 1 v),
        (lagrangian f g h c T μ₀ μ ν v β : EReal)) = ⊥ := by
  classical
  rw [EReal.eq_bot_iff_forall_lt]
  intro r
  by_cases hid : IsRelaxedMeasuresIdentity f T μ₀ μ ν
  · have hmom_not : ¬ InitialMomentsLe μ₀ h c := fun hm ↦ hcond ⟨hid, hm⟩
    have hh_int : ∀ j : Fin m, Integrable (fun x ↦ h x j) (μ₀ : Measure _) := fun j ↦
      integrable_of_continuousOn_isCompact hX₀ (hh j) hμ₀
    have hnot_le : ¬ ∀ j : Fin m, ∫ x, h x j ∂(μ₀ : Measure _) ≤ c j := fun hm ↦
      hmom_not ⟨hh_int, hm⟩
    push Not at hnot_le
    obtain ⟨j₀, hj₀⟩ := hnot_le
    let δ : ℝ := c j₀ - ∫ x, h x j₀ ∂(μ₀ : Measure _)
    have hδ : δ < 0 := sub_neg.mpr hj₀
    let G : ℝ := ∫ x, g x ∂(ν : Measure _)
    let R : ℝ := max 0 ((r - 1 - G) / δ) + 1
    let β : Fin m → ℝ := fun j ↦ if j = j₀ then R else 0
    have hβ : ∀ j : Fin m, 0 ≤ β j := fun j ↦ by
      dsimp [β]
      split_ifs <;> positivity
    have hval : lagrangian f g h c T μ₀ μ ν (0 : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) β =
        G + R * δ := by
      have hzero : (0 : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) = fun _ ↦ (0 : ℝ) := rfl
      have hl := lagrangian_eq (f := f) (T := T) hX₀ hX hg hh c hμ₀ μ hν
        (v := fun _ : ℝ × EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) contDiff_const β
      rw [hzero, hl]
      simp [β, G, δ]
      ring
    have hlt_real : G + R * δ < r := by
      have h1 : (r - 1 - G) / δ < R := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
      have h2 : R * δ < ((r - 1 - G) / δ) * δ := mul_lt_mul_of_neg_right h1 hδ
      rw [div_mul_cancel₀ _ hδ.ne] at h2
      linarith
    refine (iInf_le _ β).trans_lt <| (iInf_le _ hβ).trans_lt <|
      (iInf_le _ (0 : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)).trans_lt <|
        (iInf_le _ contDiff_const).trans_lt ?_
    rw [hval]
    exact EReal.coe_lt_coe_iff.mpr hlt_real
  · rw [isRelaxedMeasuresIdentity_iff] at hid
    push Not at hid
    obtain ⟨v₀, hv₀, hv₀_ne⟩ := hid
    let Δ : ℝ :=
      ∫ p : ℝ × EuclideanSpace ℝ (Fin n), lieDerivative f v₀ p.1 p.2 ∂(μ : Measure _) -
        (∫ x, v₀ (T, x) ∂(ν : Measure _) - ∫ x, v₀ (0, x) ∂(μ₀ : Measure _))
    have hΔ : Δ ≠ 0 := sub_ne_zero.mpr hv₀_ne
    let G : ℝ := ∫ x, g x ∂(ν : Measure _)
    let s : ℝ := (r - 1 - G) / Δ
    let v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦ s * v₀ p
    have hv_cd : ContDiff ℝ 1 v := contDiff_const.mul hv₀
    have hval : lagrangian f g h c T μ₀ μ ν v (0 : Fin m → ℝ) = G + s * Δ := by
      rw [lagrangian_eq hX₀ hX hg hh c hμ₀ μ hν hv_cd (0 : Fin m → ℝ)]
      have hL_s : ∫ p : ℝ × EuclideanSpace ℝ (Fin n), lieDerivative f v p.1 p.2
          ∂(μ : Measure _) = s * ∫ p : ℝ × EuclideanSpace ℝ (Fin n),
          lieDerivative f v₀ p.1 p.2 ∂(μ : Measure _) := by
        have hcongr : (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ lieDerivative f v p.1 p.2) =
            fun p ↦ s * lieDerivative f v₀ p.1 p.2 := funext fun p ↦
          lieDerivative_smul s hv₀ p.1 p.2
        rw [hcongr, integral_const_mul]
      have h0_s : ∫ x, v (0, x) ∂(μ₀ : Measure _) = s * ∫ x, v₀ (0, x) ∂(μ₀ : Measure _) :=
        integral_const_mul s (fun x ↦ v₀ (0, x))
      have hT_s : ∫ x, v (T, x) ∂(ν : Measure _) = s * ∫ x, v₀ (T, x) ∂(ν : Measure _) :=
        integral_const_mul s (fun x ↦ v₀ (T, x))
      rw [hL_s, h0_s, hT_s]
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
      dsimp [G, Δ]
      ring
    have hlt_real : G + s * Δ < r := by
      dsimp [s]
      rw [div_mul_cancel₀ _ hΔ]
      linarith
    refine (iInf_le _ (0 : Fin m → ℝ)).trans_lt <| (iInf_le _ fun _ ↦ le_rfl).trans_lt <|
      (iInf_le _ v).trans_lt <| (iInf_le _ hv_cd).trans_lt ?_
    rw [hval]
    exact EReal.coe_lt_coe_iff.mpr hlt_real

/-- **Strong duality step 1**: for compact `X₀ ⊆ X` with `X`
trajectory-invariant, `p⋆ = sup_{(μ₀, μ, ν) ∈ 𝕏} inf_{(β, v) ∈ 𝕐} Λ(μ₀, μ, ν; v, β)`. -/
theorem strong_duality_step1
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X₀ X : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 ≤ T)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (huniq : IsUniqueForwardODE f)
    (hX₀ : IsCompact X₀) (hX : IsCompact X)
    (hinv : ∀ x₀ ∈ X₀, ∀ t ∈ Icc 0 T, odeFlow f x₀ t ∈ X)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContinuousOn g X)
    {h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hh : ∀ j : Fin m, ContinuousOn (fun x ↦ h x j) X₀)
    (c : Fin m → ℝ) :
    primalMaxExpectation f X₀ T g h c =
      ⨆ μ₀ ∈ probMeasuresOn X₀, ⨆ μ ∈ massMeasuresOn T (Icc 0 T ×ˢ X),
        ⨆ ν ∈ probMeasuresOn X,
          ⨅ (β : Fin m → ℝ) (_ : ∀ j : Fin m, 0 ≤ β j)
            (v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (_ : ContDiff ℝ 1 v),
            (lagrangian f g h c T μ₀ μ ν v β : EReal) := by
  classical
  rw [max_expectation_measures hT hf huniq hX hinv hg]
  refine le_antisymm ?_ ?_
  · rw [primalMeasureMaxExpectation_le_iff]
    intro μ₀ μ ν hadm
    rcases hadm with ⟨hμ₀, hν, hμ, hid, hmom⟩
    rw [← iInf_lagrangian_of_admissible hX₀ hX hg hh c hμ₀ μ hν hid hmom]
    exact le_iSup₂_of_le μ₀ hμ₀ <| le_iSup₂_of_le μ hμ <| le_iSup₂_of_le ν hν le_rfl
  · refine iSup₂_le fun μ₀ hμ₀ ↦ iSup₂_le fun μ hμ ↦ iSup₂_le fun ν hν ↦ ?_
    by_cases hcond : IsRelaxedMeasuresIdentity f T μ₀ μ ν ∧ InitialMomentsLe μ₀ h c
    · rw [iInf_lagrangian_of_admissible hX₀ hX hg hh c hμ₀ μ hν hcond.1 hcond.2]
      exact le_primalMeasureMaxExpectation_of_admissible ⟨hμ₀, hν, hμ, hcond.1, hcond.2⟩
    · rw [iInf_lagrangian_eq_bot hX₀ hX hg hh c hμ₀ μ hν hcond]
      exact bot_le

end LagrangianAndStep1

section MinimaxStep2

variable {n m : ℕ}

private lemma comap_map_subtypeVal {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [BorelSpace α] {K : Set α} (hK : IsClosed K) (ν : FiniteMeasure α)
    (hsupp : (ν : Measure α) Kᶜ = 0) :
    (ν.comap (Subtype.val : ↥K → α)).map Subtype.val = ν := by
  let f : ↥K → α := Subtype.val
  have hf : IsClosedEmbedding f := IsClosedEmbedding.subtypeVal hK
  ext s hs
  rw [FiniteMeasure.toMeasure_map, Measure.map_apply hf.continuous.measurable hs,
    FiniteMeasure.toMeasure_comap, Measure.comap_apply f Subtype.val_injective
      (fun t ht ↦ hf.measurableEmbedding.measurableSet_image' ht) (ν : Measure α)
      (hf.continuous.measurable hs), image_preimage_eq_inter_range, Subtype.range_val,
    ← Measure.restrict_apply hs]
  congr 1
  exact Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hsupp)

private noncomputable def finMeasureToWeakDual {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [OpensMeasurableSpace K] (ν : FiniteMeasure K) :
    WeakDual ℝ C(K, ℝ) :=
  StrongDual.toWeakDual <| LinearMap.mkContinuous
    { toFun := fun φ : C(K, ℝ) ↦ ∫ x, φ x ∂(ν : Measure K)
      map_add' := fun φ ψ ↦ integral_add
        (Continuous.integrable_of_compactSpace φ.continuous)
        (Continuous.integrable_of_compactSpace ψ.continuous)
      map_smul' := fun r φ ↦ by
        simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        exact integral_const_mul r φ }
    (ν.mass : ℝ) fun φ ↦ by
      have hbd := norm_integral_le_of_norm_le_const (μ := (ν : Measure K)) (C := ‖φ‖)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]
          exact ContinuousMap.norm_coe_le_norm φ x)
      have hm : (ν : Measure K).real Set.univ = (ν.mass : ℝ) := by
        rw [Measure.real_def, ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]
      rw [hm] at hbd
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, mul_comm] using hbd

private lemma finMeasureToWeakDual_apply {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [OpensMeasurableSpace K] (ν : FiniteMeasure K) (φ : C(K, ℝ)) :
    finMeasureToWeakDual ν φ = ∫ x, φ x ∂(ν : Measure K) :=
  rfl

private lemma continuous_finMeasureToWeakDual {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [OpensMeasurableSpace K] :
    Continuous (finMeasureToWeakDual (K := K)) :=
  WeakDual.continuous_of_continuous_eval fun φ ↦
    FiniteMeasure.continuous_integral_continuousMap φ

private lemma isCompact_finMeasureToWeakDual_image {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [MeasurableSpace K] [BorelSpace K] (C : ℝ≥0) :
    IsCompact (finMeasureToWeakDual (K := K) '' {ν : FiniteMeasure K | ν.mass = C}) :=
  (isCompact_setOfPred_finiteMeasure_eq_of_compactSpace K C).image continuous_finMeasureToWeakDual

private lemma convex_finMeasureToWeakDual_image {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [OpensMeasurableSpace K] (C : ℝ≥0) :
    Convex ℝ (finMeasureToWeakDual (K := K) '' {ν : FiniteMeasure K | ν.mass = C}) := by
  rintro _ ⟨ν₁, hν₁, rfl⟩ _ ⟨ν₂, hν₂, rfl⟩ a b ha hb hab
  let a' : ℝ≥0 := ⟨a, ha⟩
  let b' : ℝ≥0 := ⟨b, hb⟩
  have hab' : a' + b' = 1 := Subtype.ext hab
  let ν : FiniteMeasure K := a' • ν₁ + b' • ν₂
  have hν_mass : ν.mass = C := by
    have h1 : (ν.mass : ℝ≥0∞) = (C : ℝ≥0∞) := by
      rw [FiniteMeasure.ennreal_mass]
      change ((a' • ν₁ + b' • ν₂ : FiniteMeasure K) : Measure K) Set.univ = C
      rw [FiniteMeasure.toMeasure_add, FiniteMeasure.toMeasure_smul,
        FiniteMeasure.toMeasure_smul, add_apply, Measure.coe_nnreal_smul_apply,
        Measure.coe_nnreal_smul_apply, ← FiniteMeasure.ennreal_mass,
        ← FiniteMeasure.ennreal_mass, hν₁, hν₂, ← add_mul, ← ENNReal.coe_add, hab',
        ENNReal.coe_one, one_mul]
    exact ENNReal.coe_inj.mp h1
  refine ⟨ν, hν_mass, WeakDual.toStrongDual.injective ?_⟩
  ext φ
  simp only [map_add, map_smul, add_apply, smul_apply, WeakDual.toStrongDual_apply,
    finMeasureToWeakDual_apply, smul_eq_mul]
  change ∫ x, φ x ∂((a' • ν₁ + b' • ν₂ : FiniteMeasure K) : Measure K) =
    a * ∫ x, φ x ∂(ν₁ : Measure K) + b * ∫ x, φ x ∂(ν₂ : Measure K)
  rw [FiniteMeasure.toMeasure_add, FiniteMeasure.toMeasure_smul, FiniteMeasure.toMeasure_smul]
  have hint₁ : Integrable (fun x ↦ φ x) (a' • (ν₁ : Measure K)) :=
    (Continuous.integrable_of_compactSpace φ.continuous).smul_measure ENNReal.coe_ne_top
  have hint₂ : Integrable (fun x ↦ φ x) (b' • (ν₂ : Measure K)) :=
    (Continuous.integrable_of_compactSpace φ.continuous).smul_measure ENNReal.coe_ne_top
  rw [integral_add_measure hint₁ hint₂, integral_smul_nnreal_measure,
    integral_smul_nnreal_measure]
  rfl

private lemma nonempty_finMeasureToWeakDual_image {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [OpensMeasurableSpace K] [Nonempty K] (C : ℝ≥0) :
    (finMeasureToWeakDual (K := K) '' {ν : FiniteMeasure K | ν.mass = C}).Nonempty := by
  let k₀ : K := Classical.arbitrary K
  let d₀ : FiniteMeasure K := ⟨Measure.dirac k₀, inferInstance⟩
  let ν : FiniteMeasure K := C • d₀
  refine ⟨finMeasureToWeakDual ν, ν, ?_, rfl⟩
  have h1 : (ν.mass : ℝ≥0∞) = (C : ℝ≥0∞) := by
    rw [FiniteMeasure.ennreal_mass]
    change ((C • d₀ : FiniteMeasure K) : Measure K) Set.univ = C
    rw [FiniteMeasure.toMeasure_smul, Measure.coe_nnreal_smul_apply]
    have hd0 : (d₀ : Measure K) Set.univ = 1 := by
      change Measure.dirac k₀ Set.univ = 1
      exact measure_univ
    rw [hd0, mul_one]
  exact ENNReal.coe_inj.mp h1

private lemma integral_subtype_comap_eq {α : Type*} [TopologicalSpace α] [T2Space α]
    [MeasurableSpace α] [BorelSpace α] {K : Set α} (hK : IsCompact K) [CompactSpace ↥K]
    {μ : FiniteMeasure α} (hsupp : (μ : Measure α) Kᶜ = 0)
    {φ : α → ℝ} (hφ : ContinuousOn φ K) :
    finMeasureToWeakDual (μ.comap (Subtype.val : ↥K → α))
        ⟨fun y : ↥K ↦ φ y.1, continuousOn_iff_continuous_domRestrict.mp hφ⟩ =
      ∫ x, φ x ∂(μ : Measure α) := by
  rw [finMeasureToWeakDual_apply]
  have hmap : (μ : Measure α) = ((μ.comap (Subtype.val : ↥K → α) : FiniteMeasure ↥K) :
      Measure ↥K).map Subtype.val := by
    rw [← FiniteMeasure.toMeasure_map, comap_map_subtypeVal hK.isClosed μ hsupp]
  have hae : AEStronglyMeasurable φ (((μ.comap (Subtype.val : ↥K → α) : FiniteMeasure ↥K) :
      Measure ↥K).map Subtype.val) := by
    rw [← hmap]
    have hrest : AEStronglyMeasurable φ ((μ : Measure α).restrict K) :=
      hφ.aestronglyMeasurable hK.measurableSet
    rwa [Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hsupp)] at hrest
  rw [hmap, integral_map measurable_subtype_coe.aemeasurable hae]
  rfl

private lemma integral_subtype_map_eq {α : Type*} [TopologicalSpace α] [T2Space α]
    [MeasurableSpace α] [BorelSpace α] {K : Set α} (hK : IsCompact K) [CompactSpace ↥K]
    (σ : FiniteMeasure ↥K) {φ : α → ℝ} (hφ : ContinuousOn φ K) :
    ∫ x, φ x ∂((σ.map (Subtype.val : ↥K → α) : FiniteMeasure α) : Measure α) =
      finMeasureToWeakDual σ
        ⟨fun y : ↥K ↦ φ y.1, continuousOn_iff_continuous_domRestrict.mp hφ⟩ := by
  rw [finMeasureToWeakDual_apply, FiniteMeasure.toMeasure_map]
  have hsupp : ((σ : Measure ↥K).map Subtype.val) Kᶜ = 0 := by
    rw [Measure.map_apply measurable_subtype_coe hK.isClosed.measurableSet.compl]
    have hpre : (Subtype.val : ↥K → α) ⁻¹' Kᶜ = ∅ := by
      ext y
      simp
    rw [hpre, measure_empty]
  have hae : AEStronglyMeasurable φ ((σ : Measure ↥K).map Subtype.val) := by
    have hrest : AEStronglyMeasurable φ (((σ : Measure ↥K).map Subtype.val).restrict K) :=
      hφ.aestronglyMeasurable hK.measurableSet
    rwa [Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hsupp)] at hrest
  rw [integral_map measurable_subtype_coe.aemeasurable hae]
  rfl

private lemma iSup_prod_three {α₁ α₂ α₃ β : Type*} [CompleteLattice β]
    (s₁ : Set α₁) (s₂ : Set α₂) (s₃ : Set α₃) (F : α₁ → α₂ → α₃ → β) :
    (⨆ p ∈ s₁ ×ˢ (s₂ ×ˢ s₃), F p.1 p.2.1 p.2.2) =
      ⨆ a₁ ∈ s₁, ⨆ a₂ ∈ s₂, ⨆ a₃ ∈ s₃, F a₁ a₂ a₃ := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun p hp ↦ ?_
    exact le_iSup₂_of_le p.1 hp.1 <| le_iSup₂_of_le p.2.1 hp.2.1 <|
      le_iSup₂_of_le p.2.2 hp.2.2 le_rfl
  · refine iSup₂_le fun a₁ ha₁ ↦ iSup₂_le fun a₂ ha₂ ↦ iSup₂_le fun a₃ ha₃ ↦ ?_
    exact le_iSup₂_of_le (a₁, a₂, a₃) ⟨ha₁, ha₂, ha₃⟩ le_rfl

/-- **Strong duality step 2**: for compact `X₀` and `X` and
`0 ≤ T`, Sion's minimax theorem exchanges the supremum over `(μ₀, μ, ν) ∈ 𝕏` and infimum over
`(β, v) ∈ 𝕐` in `lagrangian`. -/
theorem strong_duality_step2
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X₀ X : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 ≤ T)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hX₀ : IsCompact X₀) (hX : IsCompact X)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContinuousOn g X)
    {h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hh : ∀ j : Fin m, ContinuousOn (fun x ↦ h x j) X₀)
    (c : Fin m → ℝ) :
    (⨆ μ₀ ∈ probMeasuresOn X₀, ⨆ μ ∈ massMeasuresOn T (Icc 0 T ×ˢ X),
        ⨆ ν ∈ probMeasuresOn X,
          ⨅ (β : Fin m → ℝ) (_ : ∀ j : Fin m, 0 ≤ β j)
            (v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (_ : ContDiff ℝ 1 v),
            (lagrangian f g h c T μ₀ μ ν v β : EReal)) =
      ⨅ (β : Fin m → ℝ) (_ : ∀ j : Fin m, 0 ≤ β j)
        (v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (_ : ContDiff ℝ 1 v),
        ⨆ μ₀ ∈ probMeasuresOn X₀, ⨆ μ ∈ massMeasuresOn T (Icc 0 T ×ˢ X),
          ⨆ ν ∈ probMeasuresOn X,
            (lagrangian f g h c T μ₀ μ ν v β : EReal) := by
  by_cases hX₀_ne : X₀.Nonempty
  · by_cases hX_ne : X.Nonempty
    · let Ω : Set (ℝ × EuclideanSpace ℝ (Fin n)) := Icc 0 T ×ˢ X
      have hΩ : IsCompact Ω := isCompact_Icc.prod hX
      have hΩ_ne : Ω.Nonempty := ⟨(0, hX_ne.some), ⟨le_rfl, hT⟩, hX_ne.some_mem⟩
      have hcs₀ : CompactSpace ↥X₀ := isCompact_iff_compactSpace.mp hX₀
      have hcsX : CompactSpace ↥X := isCompact_iff_compactSpace.mp hX
      have hcsΩ : CompactSpace ↥Ω := isCompact_iff_compactSpace.mp hΩ
      have hne₀ : Nonempty ↥X₀ := hX₀_ne.to_subtype
      have hneX : Nonempty ↥X := hX_ne.to_subtype
      have hneΩ : Nonempty ↥Ω := hΩ_ne.to_subtype
      let E := WeakDual ℝ C(↥X₀, ℝ) × WeakDual ℝ C(↥Ω, ℝ) × WeakDual ℝ C(↥X, ℝ)
      let F := (Fin m → ℝ) × C(↥X₀, ℝ) × C(↥X, ℝ) × C(↥Ω, ℝ)
      let S₀ : Set (WeakDual ℝ C(↥X₀, ℝ)) :=
        finMeasureToWeakDual '' {σ : FiniteMeasure ↥X₀ | σ.mass = 1}
      let S_Ω : Set (WeakDual ℝ C(↥Ω, ℝ)) :=
        finMeasureToWeakDual '' {σ : FiniteMeasure ↥Ω | σ.mass = T.toNNReal}
      let S_X : Set (WeakDual ℝ C(↥X, ℝ)) :=
        finMeasureToWeakDual '' {σ : FiniteMeasure ↥X | σ.mass = 1}
      let X_E : Set E := S₀ ×ˢ (S_Ω ×ˢ S_X)
      have hXE_ne : X_E.Nonempty :=
        (nonempty_finMeasureToWeakDual_image 1).prod
          ((nonempty_finMeasureToWeakDual_image T.toNNReal).prod
            (nonempty_finMeasureToWeakDual_image 1))
      have hXE_comp : IsCompact X_E :=
        (isCompact_finMeasureToWeakDual_image 1).prod
          ((isCompact_finMeasureToWeakDual_image T.toNNReal).prod
            (isCompact_finMeasureToWeakDual_image 1))
      have hXE_conv : Convex ℝ X_E :=
        (convex_finMeasureToWeakDual_image 1).prod
          ((convex_finMeasureToWeakDual_image T.toNNReal).prod
            (convex_finMeasureToWeakDual_image 1))
      let yOf : (β : Fin m → ℝ) → (v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) → ContDiff ℝ 1 v → F :=
        fun β v hv ↦
          (β,
            ⟨fun x : ↥X₀ ↦ v (0, x.1),
              (hv.continuous.comp (continuous_const.prodMk continuous_id)).comp
                continuous_subtype_val⟩,
            ⟨fun x : ↥X ↦ v (T, x.1),
              (hv.continuous.comp (continuous_const.prodMk continuous_id)).comp
                continuous_subtype_val⟩,
            ⟨fun p : ↥Ω ↦ lieDerivative f v p.1.1 p.1.2,
              (lieDerivative_continuous hf hv).comp continuous_subtype_val⟩)
      let Y_F : Set F := {y | ∃ β v hv, (∀ j : Fin m, 0 ≤ β j) ∧ y = yOf β v hv}
      have hYF_conv : Convex ℝ Y_F := by
        rintro _ ⟨β₁, v₁, hv₁, hβ₁, rfl⟩ _ ⟨β₂, v₂, hv₂, hβ₂, rfl⟩ a b ha hb hab
        let β : Fin m → ℝ := fun j ↦ a * β₁ j + b * β₂ j
        let v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦ a * v₁ p + b * v₂ p
        have hv₁_m : ContDiff ℝ 1 fun q ↦ a * v₁ q := contDiff_const.mul hv₁
        have hv₂_m : ContDiff ℝ 1 fun q ↦ b * v₂ q := contDiff_const.mul hv₂
        have hv : ContDiff ℝ 1 v := hv₁_m.add hv₂_m
        have hβ : ∀ j, 0 ≤ β j := fun j ↦ add_nonneg (mul_nonneg ha (hβ₁ j)) (mul_nonneg hb (hβ₂ j))
        refine ⟨β, v, hv, hβ, ?_⟩
        refine Prod.ext (funext fun _ ↦ rfl) (Prod.ext ?_ (Prod.ext ?_ ?_))
        · ext x; rfl
        · ext x; rfl
        · ext p
          change a * lieDerivative f v₁ p.1.1 p.1.2 + b * lieDerivative f v₂ p.1.1 p.1.2 =
            lieDerivative f v p.1.1 p.1.2
          have hsum : v = (fun q ↦ a * v₁ q) + (fun q ↦ b * v₂ q) := rfl
          rw [hsum, lieDerivative_add hv₁_m hv₂_m, lieDerivative_smul a hv₁,
            lieDerivative_smul b hv₂]
      let h₀C : Fin m → C(↥X₀, ℝ) := fun j ↦
        ⟨fun x : ↥X₀ ↦ h x.1 j, continuousOn_iff_continuous_domRestrict.mp (hh j)⟩
      let gXC : C(↥X, ℝ) :=
        ⟨fun x : ↥X ↦ g x.1, continuousOn_iff_continuous_domRestrict.mp hg⟩
      let L_real : E → F → ℝ := fun e y ↦
        ∑ j : Fin m, y.1 j * c j + (e.1 y.2.1 - ∑ j : Fin m, y.1 j * e.1 (h₀C j)) +
          (e.2.2 gXC - e.2.2 y.2.2.1) + e.2.1 y.2.2.2
      have hL_cont_left : ∀ y : F, Continuous (fun e : E ↦ L_real e y) := fun y ↦ by
        have h1 : Continuous fun e : E ↦ e.1 y.2.1 :=
          (WeakDual.eval_continuous y.2.1).comp continuous_fst
        have h2 : Continuous fun e : E ↦ ∑ j : Fin m, y.1 j * e.1 (h₀C j) :=
          continuous_finsetSum Finset.univ fun j _ ↦
            continuous_const.mul ((WeakDual.eval_continuous (h₀C j)).comp continuous_fst)
        have h3 : Continuous fun e : E ↦ e.2.2 gXC - e.2.2 y.2.2.1 :=
          ((WeakDual.eval_continuous gXC).comp (continuous_snd.comp continuous_snd)).sub
            ((WeakDual.eval_continuous y.2.2.1).comp (continuous_snd.comp continuous_snd))
        have h4 : Continuous fun e : E ↦ e.2.1 y.2.2.2 :=
          (WeakDual.eval_continuous y.2.2.2).comp (continuous_fst.comp continuous_snd)
        exact ((continuous_const.add (h1.sub h2)).add h3).add h4
      have hL_aff_left : ∀ y : F, ∀ {e₁ e₂ : E} {a b : ℝ}, a + b = 1 →
          L_real (a • e₁ + b • e₂) y = a * L_real e₁ y + b * L_real e₂ y := by
        intro y e₁ e₂ a b hab
        dsimp [L_real]
        change ∑ j : Fin m, y.1 j * c j +
            ((a • e₁.1 + b • e₂.1) y.2.1 - ∑ j : Fin m, y.1 j * (a • e₁.1 + b • e₂.1) (h₀C j)) +
            ((a • e₁.2.2 + b • e₂.2.2) gXC - (a • e₁.2.2 + b • e₂.2.2) y.2.2.1) +
            (a • e₁.2.1 + b • e₂.2.1) y.2.2.2 =
          a * (∑ j : Fin m, y.1 j * c j +
            (e₁.1 y.2.1 - ∑ j : Fin m, y.1 j * e₁.1 (h₀C j)) +
            (e₁.2.2 gXC - e₁.2.2 y.2.2.1) + e₁.2.1 y.2.2.2) +
          b * (∑ j : Fin m, y.1 j * c j +
            (e₂.1 y.2.1 - ∑ j : Fin m, y.1 j * e₂.1 (h₀C j)) +
            (e₂.2.2 gXC - e₂.2.2 y.2.2.1) + e₂.2.1 y.2.2.2)
        have h_add_apply : ∀ (u₁ u₂ : WeakDual ℝ C(↥X₀, ℝ)) (c₁ c₂ : ℝ) (φ : C(↥X₀, ℝ)),
            (c₁ • u₁ + c₂ • u₂) φ = c₁ * u₁ φ + c₂ * u₂ φ := fun _ _ _ _ _ ↦ rfl
        have h_add_apply_X : ∀ (u₁ u₂ : WeakDual ℝ C(↥X, ℝ)) (c₁ c₂ : ℝ) (φ : C(↥X, ℝ)),
            (c₁ • u₁ + c₂ • u₂) φ = c₁ * u₁ φ + c₂ * u₂ φ := fun _ _ _ _ _ ↦ rfl
        have h_add_apply_Ω : ∀ (u₁ u₂ : WeakDual ℝ C(↥Ω, ℝ)) (c₁ c₂ : ℝ) (φ : C(↥Ω, ℝ)),
            (c₁ • u₁ + c₂ • u₂) φ = c₁ * u₁ φ + c₂ * u₂ φ := fun _ _ _ _ _ ↦ rfl
        rw [h_add_apply, h_add_apply_X, h_add_apply_X, h_add_apply_Ω]
        have hc : ∑ j : Fin m, y.1 j * c j =
            a * ∑ j : Fin m, y.1 j * c j + b * ∑ j : Fin m, y.1 j * c j := by
          rw [← add_mul, hab, one_mul]
        have hsum : ∑ j : Fin m, y.1 j * (a * e₁.1 (h₀C j) + b * e₂.1 (h₀C j)) =
            a * ∑ j : Fin m, y.1 j * e₁.1 (h₀C j) +
              b * ∑ j : Fin m, y.1 j * e₂.1 (h₀C j) := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        have hsum_h0 : ∑ j : Fin m, y.1 j * (a * e₁.1 (h₀C j) + b * e₂.1 (h₀C j)) =
            a * ∑ j : Fin m, y.1 j * e₁.1 (h₀C j) +
              b * ∑ j : Fin m, y.1 j * e₂.1 (h₀C j) := hsum
        rw [show ∑ j : Fin m, y.1 j * (a • e₁.1 + b • e₂.1) (h₀C j) =
            ∑ j : Fin m, y.1 j * (a * e₁.1 (h₀C j) + b * e₂.1 (h₀C j)) from rfl, hsum_h0]
        conv_lhs => rw [hc]
        ring
      have hL_cont_right : ∀ e : E, Continuous (fun y : F ↦ L_real e y) := fun e ↦ by
        have h1 : Continuous fun y : F ↦ ∑ j : Fin m, y.1 j * c j :=
          continuous_finsetSum Finset.univ fun j _ ↦
            ((continuous_apply j).comp continuous_fst).mul continuous_const
        have h2 : Continuous fun y : F ↦ e.1.toStrongDual y.2.1 :=
          e.1.toStrongDual.continuous.comp (continuous_fst.comp continuous_snd)
        have h3 : Continuous fun y : F ↦ ∑ j : Fin m, y.1 j * e.1 (h₀C j) :=
          continuous_finsetSum Finset.univ fun j _ ↦
            ((continuous_apply j).comp continuous_fst).mul continuous_const
        have h4 : Continuous fun y : F ↦ e.2.2 gXC - e.2.2.toStrongDual y.2.2.1 :=
          continuous_const.sub (e.2.2.toStrongDual.continuous.comp
            (continuous_fst.comp (continuous_snd.comp continuous_snd)))
        have h5 : Continuous fun y : F ↦ e.2.1.toStrongDual y.2.2.2 :=
          e.2.1.toStrongDual.continuous.comp
            (continuous_snd.comp (continuous_snd.comp continuous_snd))
        exact ((h1.add (h2.sub h3)).add h4).add h5
      have hL_aff_right : ∀ e : E, ∀ {y₁ y₂ : F} {a b : ℝ}, a + b = 1 →
          L_real e (a • y₁ + b • y₂) = a * L_real e y₁ + b * L_real e y₂ := by
        intro e y₁ y₂ a b hab
        dsimp [L_real]
        change ∑ j : Fin m, (a * y₁.1 j + b * y₂.1 j) * c j +
            (e.1 (a • y₁.2.1 + b • y₂.2.1) -
              ∑ j : Fin m, (a * y₁.1 j + b * y₂.1 j) * e.1 (h₀C j)) +
            (e.2.2 gXC - e.2.2 (a • y₁.2.2.1 + b • y₂.2.2.1)) +
            e.2.1 (a • y₁.2.2.2 + b • y₂.2.2.2) =
          a * (∑ j : Fin m, y₁.1 j * c j +
            (e.1 y₁.2.1 - ∑ j : Fin m, y₁.1 j * e.1 (h₀C j)) +
            (e.2.2 gXC - e.2.2 y₁.2.2.1) + e.2.1 y₁.2.2.2) +
          b * (∑ j : Fin m, y₂.1 j * c j +
            (e.1 y₂.2.1 - ∑ j : Fin m, y₂.1 j * e.1 (h₀C j)) +
            (e.2.2 gXC - e.2.2 y₂.2.2.1) + e.2.1 y₂.2.2.2)
        simp only [map_add, map_smul, smul_eq_mul]
        have hsum1 : ∑ j : Fin m, (a * y₁.1 j + b * y₂.1 j) * c j =
            a * ∑ j : Fin m, y₁.1 j * c j + b * ∑ j : Fin m, y₂.1 j * c j := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        have hsum2 : ∑ j : Fin m, (a * y₁.1 j + b * y₂.1 j) * e.1 (h₀C j) =
            a * ∑ j : Fin m, y₁.1 j * e.1 (h₀C j) +
              b * ∑ j : Fin m, y₂.1 j * e.1 (h₀C j) := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        have hg_split : e.2.2 gXC = a * e.2.2 gXC + b * e.2.2 gXC := by
          rw [← add_mul, hab, one_mul]
        rw [hsum1, hsum2]
        conv_lhs => rw [hg_split]
        ring
      let f_mx : E → F → EReal := fun e y ↦ -(L_real e y : EReal)
      have hfy_lsc : ∀ y ∈ Y_F, LowerSemicontinuousOn (fun e : E ↦ f_mx e y) X_E :=
        fun y _ ↦
          (continuous_neg.comp (continuous_coe_real_ereal.comp
            (hL_cont_left y))).continuousOn.lowerSemicontinuousOn
      have hfy_qcx : ∀ y ∈ Y_F, QuasiconvexOn ℝ X_E (fun e : E ↦ f_mx e y) := fun y _ ↦ by
        refine quasiconvexOn_iff_le_max.mpr ⟨hXE_conv, fun e₁ _ e₂ _ a b ha hb hab ↦ ?_⟩
        dsimp [f_mx]
        rw [hL_aff_left y hab]
        by_cases hle : L_real e₁ y ≤ L_real e₂ y
        · have hmin : L_real e₁ y ≤ a * L_real e₁ y + b * L_real e₂ y := by
            have hmul : b * L_real e₁ y ≤ b * L_real e₂ y := mul_le_mul_of_nonneg_left hle hb
            nlinarith [show L_real e₁ y = a * L_real e₁ y + b * L_real e₁ y by
              rw [← add_mul, hab, one_mul]]
          exact le_trans (EReal.neg_le_neg_iff.mpr (EReal.coe_le_coe_iff.mpr hmin))
            (le_max_left _ _)
        · have hge : L_real e₂ y ≤ L_real e₁ y := le_of_not_ge hle
          have hmin : L_real e₂ y ≤ a * L_real e₁ y + b * L_real e₂ y := by
            have hmul : a * L_real e₂ y ≤ a * L_real e₁ y := mul_le_mul_of_nonneg_left hge ha
            nlinarith [show L_real e₂ y = a * L_real e₂ y + b * L_real e₂ y by
              rw [← add_mul, hab, one_mul]]
          exact le_trans (EReal.neg_le_neg_iff.mpr (EReal.coe_le_coe_iff.mpr hmin))
            (le_max_right _ _)
      have hfx_usc : ∀ e ∈ X_E, UpperSemicontinuousOn (fun y : F ↦ f_mx e y) Y_F :=
        fun e _ ↦
          (continuous_neg.comp (continuous_coe_real_ereal.comp
            (hL_cont_right e))).continuousOn.upperSemicontinuousOn
      have hfx_qcc : ∀ e ∈ X_E, QuasiconcaveOn ℝ Y_F (fun y : F ↦ f_mx e y) := fun e _ ↦ by
        refine quasiconcaveOn_iff_min_le.mpr ⟨hYF_conv, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
        dsimp [f_mx]
        rw [hL_aff_right e hab]
        by_cases hle : L_real e y₁ ≤ L_real e y₂
        · have hmax : a * L_real e y₁ + b * L_real e y₂ ≤ L_real e y₂ := by
            have hmul : a * L_real e y₁ ≤ a * L_real e y₂ := mul_le_mul_of_nonneg_left hle ha
            nlinarith [show L_real e y₂ = a * L_real e y₂ + b * L_real e y₂ by
              rw [← add_mul, hab, one_mul]]
          exact le_trans (min_le_right _ _)
            (EReal.neg_le_neg_iff.mpr (EReal.coe_le_coe_iff.mpr hmax))
        · have hge : L_real e y₂ ≤ L_real e y₁ := le_of_not_ge hle
          have hmax : a * L_real e y₁ + b * L_real e y₂ ≤ L_real e y₁ := by
            have hmul : b * L_real e y₂ ≤ b * L_real e y₁ := mul_le_mul_of_nonneg_left hge hb
            nlinarith [show L_real e y₁ = a * L_real e y₁ + b * L_real e y₁ by
              rw [← add_mul, hab, one_mul]]
          exact le_trans (min_le_left _ _)
            (EReal.neg_le_neg_iff.mpr (EReal.coe_le_coe_iff.mpr hmax))
      have hmx := Sion.minimax' hXE_ne hXE_conv hXE_comp hfy_lsc hfy_qcx hYF_conv hfx_usc hfx_qcc
      have hneg := congrArg Neg.neg hmx
      simp only [EReal.neg_iInf, EReal.neg_iSup, f_mx, neg_neg] at hneg
      have hbridge : ∀ (μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))
          (hμ₀ : μ₀ ∈ probMeasuresOn X₀)
          (μ : FiniteMeasure (ℝ × EuclideanSpace ℝ (Fin n))) (hμ : μ ∈ massMeasuresOn T Ω)
          (ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) (hν : ν ∈ probMeasuresOn X),
          ∃ e ∈ X_E, ∀ (β : Fin m → ℝ) (v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (hv : ContDiff ℝ 1 v),
            lagrangian f g h c T μ₀ μ ν v β = L_real e (yOf β v hv) := by
        intro μ₀ hμ₀ μ hμ ν hν
        let σ₀ : FiniteMeasure ↥X₀ := μ₀.toFiniteMeasure.comap Subtype.val
        let σΩ : FiniteMeasure ↥Ω := μ.comap Subtype.val
        let σX : FiniteMeasure ↥X := ν.toFiniteMeasure.comap Subtype.val
        have hσ₀_mass : σ₀.mass = 1 := by
          have hmap := comap_map_subtypeVal hX₀.isClosed μ₀.toFiniteMeasure
            (by rw [ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure]
                exact mem_probMeasuresOn_iff.mp hμ₀)
          have h1 : (σ₀.mass : ℝ≥0∞) = 1 := by
            rw [FiniteMeasure.ennreal_mass]
            have h2 : (((σ₀.map (Subtype.val : ↥X₀ → _) :
                FiniteMeasure (EuclideanSpace ℝ (Fin n))).toMeasure) Set.univ) = 1 := by
              rw [hmap, ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure]
              exact measure_univ
            rw [FiniteMeasure.toMeasure_map] at h2
            rwa [Measure.map_apply measurable_subtype_coe .univ, preimage_univ] at h2
          exact ENNReal.coe_inj.mp h1
        have hσΩ_mass : σΩ.mass = T.toNNReal := by
          have hmap := comap_map_subtypeVal hΩ.isClosed μ (mem_massMeasuresOn_iff.mp hμ).2
          have h1 : (σΩ.mass : ℝ≥0∞) = (T.toNNReal : ℝ≥0∞) := by
            rw [FiniteMeasure.ennreal_mass]
            have h2 : (((σΩ.map (Subtype.val : ↥Ω → _) :
                FiniteMeasure (ℝ × EuclideanSpace ℝ (Fin n))).toMeasure) Set.univ) =
                ENNReal.ofReal T := by
              rw [hmap]
              exact (mem_massMeasuresOn_iff.mp hμ).1
            rw [FiniteMeasure.toMeasure_map] at h2
            rw [Measure.map_apply measurable_subtype_coe .univ,
              preimage_univ, ← ENNReal.ofNNReal_toNNReal T] at h2
            exact h2
          exact ENNReal.coe_inj.mp h1
        have hσX_mass : σX.mass = 1 := by
          have hmap := comap_map_subtypeVal hX.isClosed ν.toFiniteMeasure
            (by rw [ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure]
                exact mem_probMeasuresOn_iff.mp hν)
          have h1 : (σX.mass : ℝ≥0∞) = 1 := by
            rw [FiniteMeasure.ennreal_mass]
            have h2 : (((σX.map (Subtype.val : ↥X → _) :
                FiniteMeasure (EuclideanSpace ℝ (Fin n))).toMeasure) Set.univ) = 1 := by
              rw [hmap, ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure]
              exact measure_univ
            rw [FiniteMeasure.toMeasure_map] at h2
            rwa [Measure.map_apply measurable_subtype_coe .univ, preimage_univ] at h2
          exact ENNReal.coe_inj.mp h1
        let e : E :=
          (finMeasureToWeakDual σ₀, finMeasureToWeakDual σΩ, finMeasureToWeakDual σX)
        refine ⟨e, ⟨⟨σ₀, hσ₀_mass, rfl⟩, ⟨σΩ, hσΩ_mass, rfl⟩, ⟨σX, hσX_mass, rfl⟩⟩,
          fun β v hv ↦ ?_⟩
        rw [lagrangian_eq hX₀ hX hg hh c hμ₀ μ hν hv β]
        have hv0_eq : finMeasureToWeakDual σ₀ (yOf β v hv).2.1 =
            ∫ x, v (0, x) ∂(μ₀ : Measure _) := by
          rw [← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure]
          exact integral_subtype_comap_eq hX₀
            (by rw [ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure]
                exact mem_probMeasuresOn_iff.mp hμ₀)
            (hv.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
        have hh_eq : ∀ j : Fin m,
            finMeasureToWeakDual σ₀ (h₀C j) = ∫ x, h x j ∂(μ₀ : Measure _) := fun j ↦ by
          rw [← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure]
          exact integral_subtype_comap_eq hX₀
            (by rw [ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure]
                exact mem_probMeasuresOn_iff.mp hμ₀) (hh j)
        have hg_eq : finMeasureToWeakDual σX gXC = ∫ x, g x ∂(ν : Measure _) := by
          rw [← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure]
          exact integral_subtype_comap_eq hX
            (by rw [ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure]
                exact mem_probMeasuresOn_iff.mp hν) hg
        have hvT_eq : finMeasureToWeakDual σX (yOf β v hv).2.2.1 =
            ∫ x, v (T, x) ∂(ν : Measure _) := by
          rw [← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure]
          exact integral_subtype_comap_eq hX
            (by rw [ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure]
                exact mem_probMeasuresOn_iff.mp hν)
            (hv.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
        have hL_eq : finMeasureToWeakDual σΩ (yOf β v hv).2.2.2 =
            ∫ p : ℝ × EuclideanSpace ℝ (Fin n), lieDerivative f v p.1 p.2 ∂(μ : Measure _) :=
          integral_subtype_comap_eq hΩ (mem_massMeasuresOn_iff.mp hμ).2
            (lieDerivative_continuous hf hv).continuousOn
        dsimp [L_real, e, yOf]
        rw [hv0_eq, hg_eq, hvT_eq, hL_eq]
        simp_rw [hh_eq]
      have hbridge_rev : ∀ e ∈ X_E,
          ∃ (μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) (hμ₀ : μ₀ ∈ probMeasuresOn X₀)
            (μ : FiniteMeasure (ℝ × EuclideanSpace ℝ (Fin n))) (hμ : μ ∈ massMeasuresOn T Ω)
            (ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) (hν : ν ∈ probMeasuresOn X),
            ∀ (β : Fin m → ℝ) (v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (hv : ContDiff ℝ 1 v),
              lagrangian f g h c T μ₀ μ ν v β = L_real e (yOf β v hv) := by
        rintro ⟨e₀, eΩ, eX⟩ ⟨⟨σ₀, hσ₀, rfl⟩, ⟨σΩ, hσΩ, rfl⟩, ⟨σX, hσX, rfl⟩⟩
        let μ₀_fin : FiniteMeasure (EuclideanSpace ℝ (Fin n)) := σ₀.map Subtype.val
        have hμ₀_prob : IsProbabilityMeasure μ₀_fin.toMeasure := ⟨by
          change ((σ₀.map (Subtype.val : ↥X₀ → _)).toMeasure) Set.univ = 1
          rw [FiniteMeasure.toMeasure_map, Measure.map_apply measurable_subtype_coe .univ,
            preimage_univ, ← FiniteMeasure.ennreal_mass, hσ₀, ENNReal.coe_one]⟩
        let μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)) := ⟨μ₀_fin.toMeasure, hμ₀_prob⟩
        have hμ₀_mem : μ₀ ∈ probMeasuresOn X₀ := by
          rw [mem_probMeasuresOn_iff]
          change (((σ₀.map Subtype.val : FiniteMeasure _).toMeasure)) X₀ᶜ = 0
          rw [FiniteMeasure.toMeasure_map,
            Measure.map_apply measurable_subtype_coe hX₀.isClosed.measurableSet.compl]
          have hpre : (Subtype.val : ↥X₀ → EuclideanSpace ℝ (Fin n)) ⁻¹' X₀ᶜ = ∅ := by
            ext x; simp
          rw [hpre, measure_empty]
        let μ : FiniteMeasure (ℝ × EuclideanSpace ℝ (Fin n)) := σΩ.map Subtype.val
        have hμ_mem : μ ∈ massMeasuresOn T Ω := by
          rw [mem_massMeasuresOn_iff]
          refine ⟨?_, ?_⟩
          · rw [FiniteMeasure.toMeasure_map, Measure.map_apply measurable_subtype_coe .univ,
              preimage_univ, ← FiniteMeasure.ennreal_mass, hσΩ, ENNReal.ofNNReal_toNNReal]
          · rw [FiniteMeasure.toMeasure_map,
              Measure.map_apply measurable_subtype_coe hΩ.isClosed.measurableSet.compl]
            have hpre : (Subtype.val : ↥Ω → ℝ × EuclideanSpace ℝ (Fin n)) ⁻¹' Ωᶜ = ∅ := by
              ext p; simp
            rw [hpre, measure_empty]
        let ν_fin : FiniteMeasure (EuclideanSpace ℝ (Fin n)) := σX.map Subtype.val
        have hν_prob : IsProbabilityMeasure ν_fin.toMeasure := ⟨by
          change ((σX.map (Subtype.val : ↥X → _)).toMeasure) Set.univ = 1
          rw [FiniteMeasure.toMeasure_map, Measure.map_apply measurable_subtype_coe .univ,
            preimage_univ, ← FiniteMeasure.ennreal_mass, hσX, ENNReal.coe_one]⟩
        let ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)) := ⟨ν_fin.toMeasure, hν_prob⟩
        have hν_mem : ν ∈ probMeasuresOn X := by
          rw [mem_probMeasuresOn_iff]
          change (((σX.map Subtype.val : FiniteMeasure _).toMeasure)) Xᶜ = 0
          rw [FiniteMeasure.toMeasure_map,
            Measure.map_apply measurable_subtype_coe hX.isClosed.measurableSet.compl]
          have hpre : (Subtype.val : ↥X → EuclideanSpace ℝ (Fin n)) ⁻¹' Xᶜ = ∅ := by
            ext x; simp
          rw [hpre, measure_empty]
        refine ⟨μ₀, hμ₀_mem, μ, hμ_mem, ν, hν_mem, fun β v hv ↦ ?_⟩
        rw [lagrangian_eq hX₀ hX hg hh c hμ₀_mem μ hν_mem hv β]
        have hv0_eq : ∫ x, v (0, x) ∂(μ₀ : Measure _) =
            finMeasureToWeakDual σ₀ (yOf β v hv).2.1 :=
          integral_subtype_map_eq hX₀ σ₀
            (hv.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
        have hh_eq : ∀ j : Fin m,
            ∫ x, h x j ∂(μ₀ : Measure _) = finMeasureToWeakDual σ₀ (h₀C j) := fun j ↦
          integral_subtype_map_eq hX₀ σ₀ (hh j)
        have hg_eq : ∫ x, g x ∂(ν : Measure _) = finMeasureToWeakDual σX gXC :=
          integral_subtype_map_eq hX σX hg
        have hvT_eq : ∫ x, v (T, x) ∂(ν : Measure _) =
            finMeasureToWeakDual σX (yOf β v hv).2.2.1 :=
          integral_subtype_map_eq hX σX
            (hv.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
        have hL_eq : ∫ p : ℝ × EuclideanSpace ℝ (Fin n), lieDerivative f v p.1 p.2
            ∂(μ : Measure _) = finMeasureToWeakDual σΩ (yOf β v hv).2.2.2 :=
          integral_subtype_map_eq hΩ σΩ (lieDerivative_continuous hf hv).continuousOn
        dsimp [L_real]
        rw [hv0_eq, hg_eq, hvT_eq, hL_eq]
        simp_rw [hh_eq]
        rfl
      have h_lhs : (⨆ μ₀ ∈ probMeasuresOn X₀, ⨆ μ ∈ massMeasuresOn T Ω,
          ⨆ ν ∈ probMeasuresOn X,
            ⨅ (β : Fin m → ℝ) (_ : ∀ j : Fin m, 0 ≤ β j)
              (v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (_ : ContDiff ℝ 1 v),
              (lagrangian f g h c T μ₀ μ ν v β : EReal)) =
          ⨆ e ∈ X_E, ⨅ y ∈ Y_F, (L_real e y : EReal) := by
        refine le_antisymm ?_ ?_
        · refine iSup₂_le fun μ₀ hμ₀ ↦ iSup₂_le fun μ hμ ↦ iSup₂_le fun ν hν ↦ ?_
          obtain ⟨e, he, heq⟩ := hbridge μ₀ hμ₀ μ hμ ν hν
          refine le_iSup₂_of_le e he (le_iInf₂ fun y hy ↦ ?_)
          rcases hy with ⟨β, v, hv, hβ, rfl⟩
          refine (iInf_le _ β).trans <| (iInf_le _ hβ).trans <|
            (iInf_le _ v).trans <| (iInf_le _ hv).trans ?_
          rw [heq β v hv]
        · refine iSup₂_le fun e he ↦ ?_
          obtain ⟨μ₀, hμ₀, μ, hμ, ν, hν, heq⟩ := hbridge_rev e he
          refine le_iSup₂_of_le μ₀ hμ₀ <| le_iSup₂_of_le μ hμ <| le_iSup₂_of_le ν hν ?_
          refine le_iInf fun β ↦ le_iInf fun hβ ↦ le_iInf fun v ↦ le_iInf fun hv ↦ ?_
          rw [heq β v hv]
          exact iInf₂_le (yOf β v hv) ⟨β, v, hv, hβ, rfl⟩
      have h_rhs : (⨅ y ∈ Y_F, ⨆ e ∈ X_E, (L_real e y : EReal)) =
          ⨅ (β : Fin m → ℝ) (_ : ∀ j : Fin m, 0 ≤ β j)
            (v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (_ : ContDiff ℝ 1 v),
            ⨆ μ₀ ∈ probMeasuresOn X₀, ⨆ μ ∈ massMeasuresOn T Ω, ⨆ ν ∈ probMeasuresOn X,
              (lagrangian f g h c T μ₀ μ ν v β : EReal) := by
        refine le_antisymm ?_ ?_
        · refine le_iInf fun β ↦ le_iInf fun hβ ↦ le_iInf fun v ↦ le_iInf fun hv ↦ ?_
          refine iInf₂_le_of_le (yOf β v hv) ⟨β, v, hv, hβ, rfl⟩ (iSup₂_le fun e he ↦ ?_)
          obtain ⟨μ₀, hμ₀, μ, hμ, ν, hν, heq⟩ := hbridge_rev e he
          refine le_iSup₂_of_le μ₀ hμ₀ <| le_iSup₂_of_le μ hμ <| le_iSup₂_of_le ν hν ?_
          rw [heq β v hv]
        · refine le_iInf₂ fun y hy ↦ ?_
          rcases hy with ⟨β, v, hv, hβ, rfl⟩
          refine (iInf_le _ β).trans <| (iInf_le _ hβ).trans <|
            (iInf_le _ v).trans <| (iInf_le _ hv).trans (iSup₂_le fun μ₀ hμ₀ ↦
              iSup₂_le fun μ hμ ↦ iSup₂_le fun ν hν ↦ ?_)
          obtain ⟨e, he, heq⟩ := hbridge μ₀ hμ₀ μ hμ ν hν
          rw [heq β v hv]
          exact le_iSup₂_of_le e he le_rfl
      exact h_lhs.trans (hneg.trans h_rhs)
    · have hempty : probMeasuresOn X = ∅ := by
        ext ν
        simp only [mem_probMeasuresOn_iff, mem_empty_iff_false, iff_false]
        intro hnull
        have hX_eq : X = ∅ := Set.not_nonempty_iff_eq_empty.mp hX_ne
        rw [hX_eq, compl_empty] at hnull
        exact one_ne_zero (measure_univ.symm.trans hnull)
      simp only [hempty, mem_empty_iff_false, iSup_false, iSup_bot]
      have h_bot : (⨅ (β : Fin m → ℝ) (_ : ∀ j : Fin m, 0 ≤ β j)
          (v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (_ : ContDiff ℝ 1 v), (⊥ : EReal)) = ⊥ :=
        le_bot_iff.mp <| (iInf_le _ (0 : Fin m → ℝ)).trans <| (iInf_le _ fun _ ↦ le_rfl).trans <|
          (iInf_le _ (0 : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)).trans <|
            (iInf_le _ contDiff_const).trans le_rfl
      exact h_bot.symm
  · have hempty : probMeasuresOn X₀ = ∅ := by
      ext μ₀
      simp only [mem_probMeasuresOn_iff, mem_empty_iff_false, iff_false]
      intro hnull
      have hX₀_eq : X₀ = ∅ := Set.not_nonempty_iff_eq_empty.mp hX₀_ne
      rw [hX₀_eq, compl_empty] at hnull
      exact one_ne_zero (measure_univ.symm.trans hnull)
    simp only [hempty, mem_empty_iff_false, iSup_false, iSup_bot]
    have h_bot : (⨅ (β : Fin m → ℝ) (_ : ∀ j : Fin m, 0 ≤ β j)
        (v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (_ : ContDiff ℝ 1 v), (⊥ : EReal)) = ⊥ :=
      le_bot_iff.mp <| (iInf_le _ (0 : Fin m → ℝ)).trans <| (iInf_le _ fun _ ↦ le_rfl).trans <|
        (iInf_le _ (0 : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)).trans <|
          (iInf_le _ contDiff_const).trans le_rfl
    exact h_bot.symm

end MinimaxStep2

section DualStep3AndStrongDuality

variable {n m : ℕ}

private lemma iSup_lagrangian_eq_max
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X₀ X : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 ≤ T)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hX₀ : IsCompact X₀) (hX : IsCompact X)
    (hX₀_ne : X₀.Nonempty) (hX_ne : X.Nonempty)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContinuousOn g X)
    {h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hh : ∀ j : Fin m, ContinuousOn (fun x ↦ h x j) X₀)
    (c : Fin m → ℝ) {β : Fin m → ℝ} {v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ContDiff ℝ 1 v) :
    ∃ (M₀ MT ML : ℝ),
      (∀ x ∈ X₀, v (0, x) - ∑ j : Fin m, β j * h x j ≤ M₀) ∧
        (∃ x ∈ X₀, M₀ = v (0, x) - ∑ j : Fin m, β j * h x j) ∧
      (∀ x ∈ X, g x - v (T, x) ≤ MT) ∧ (∃ x ∈ X, MT = g x - v (T, x)) ∧
      (∀ t ∈ Icc 0 T, ∀ x ∈ X, lieDerivative f v t x ≤ ML) ∧
        (∃ p ∈ Icc 0 T ×ˢ X, ML = lieDerivative f v p.1 p.2) ∧
      (⨆ μ₀ ∈ probMeasuresOn X₀, ⨆ μ ∈ massMeasuresOn T (Icc 0 T ×ˢ X),
          ⨆ ν ∈ probMeasuresOn X, (lagrangian f g h c T μ₀ μ ν v β : EReal)) =
        ((∑ j : Fin m, β j * c j + M₀ + MT + T * ML : ℝ) : EReal) := by
  let Ω : Set (ℝ × EuclideanSpace ℝ (Fin n)) := Icc 0 T ×ˢ X
  have hΩ : IsCompact Ω := isCompact_Icc.prod hX
  have hΩ_ne : Ω.Nonempty := ⟨(0, hX_ne.some), ⟨le_rfl, hT⟩, hX_ne.some_mem⟩
  let φ₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ v (0, x) - ∑ j : Fin m, β j * h x j
  let φT : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ g x - v (T, x)
  let φL : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦ lieDerivative f v p.1 p.2
  have hφ₀_cont : ContinuousOn φ₀ X₀ :=
    (hv.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.sub
      (continuousOn_finsetSum Finset.univ fun j _ ↦ continuousOn_const.mul (hh j))
  have hφT_cont : ContinuousOn φT X :=
    hg.sub (hv.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hφL_cont : ContinuousOn φL Ω := (lieDerivative_continuous hf hv).continuousOn
  obtain ⟨x₀', hx₀', hmax₀⟩ := hX₀.exists_isMaxOn hX₀_ne hφ₀_cont
  obtain ⟨xT', hxT', hmaxT⟩ := hX.exists_isMaxOn hX_ne hφT_cont
  obtain ⟨pL', hpL', hmaxL⟩ := hΩ.exists_isMaxOn hΩ_ne hφL_cont
  refine ⟨φ₀ x₀', φT xT', φL pL', fun x hx ↦ hmax₀ hx, ⟨x₀', hx₀', rfl⟩,
    fun x hx ↦ hmaxT hx, ⟨xT', hxT', rfl⟩, fun t ht x hx ↦ hmaxL (show (t, x) ∈ Ω from ⟨ht, hx⟩),
    ⟨pL', hpL', rfl⟩, le_antisymm ?_ ?_⟩
  · refine iSup₂_le fun μ₀ hμ₀ ↦ iSup₂_le fun μ hμ ↦ iSup₂_le fun ν hν ↦ ?_
    rw [EReal.coe_le_coe_iff, lagrangian_def]
    have h0_le : ∫ x, φ₀ x ∂(μ₀ : Measure _) ≤ φ₀ x₀' := by
      have hint₀ : Integrable φ₀ (μ₀ : Measure _) :=
        integrable_of_continuousOn_isCompact hX₀ hφ₀_cont hμ₀
      have hnull₀ : (μ₀ : Measure _) X₀ᶜ = 0 := mem_probMeasuresOn_iff.mp hμ₀
      have hmem₀ : ∀ᵐ x ∂(μ₀ : Measure _), x ∈ X₀ := mem_ae_iff.mpr hnull₀
      have hae₀ : ∀ᵐ x ∂(μ₀ : Measure _), φ₀ x ≤ φ₀ x₀' :=
        hmem₀.mono fun x hx ↦ hmax₀ hx
      have hle := integral_mono_ae hint₀ (integrable_const (φ₀ x₀')) hae₀
      simpa [integral_const] using hle
    have hT_le : ∫ x, φT x ∂(ν : Measure _) ≤ φT xT' := by
      have hintT : Integrable φT (ν : Measure _) :=
        integrable_of_continuousOn_isCompact hX hφT_cont hν
      have hnullT : (ν : Measure _) Xᶜ = 0 := mem_probMeasuresOn_iff.mp hν
      have hmemT : ∀ᵐ x ∂(ν : Measure _), x ∈ X := mem_ae_iff.mpr hnullT
      have haeT : ∀ᵐ x ∂(ν : Measure _), φT x ≤ φT xT' :=
        hmemT.mono fun x hx ↦ hmaxT hx
      have hle := integral_mono_ae hintT (integrable_const (φT xT')) haeT
      simpa [integral_const] using hle
    have hL_le : ∫ p, φL p ∂(μ : Measure _) ≤ T * φL pL' := by
      have hintL : Integrable φL (μ : Measure _) :=
        integrable_of_continuousOn_massMeasuresOn hΩ hμ hφL_cont
      have hnullL : (μ : Measure _) Ωᶜ = 0 := (mem_massMeasuresOn_iff.mp hμ).2
      have hmemL : ∀ᵐ p ∂(μ : Measure _), p ∈ Ω := mem_ae_iff.mpr hnullL
      have haeL : ∀ᵐ p ∂(μ : Measure _), φL p ≤ φL pL' :=
        hmemL.mono fun p hp ↦ hmaxL hp
      have hle := integral_mono_ae hintL (integrable_const (φL pL')) haeL
      have hm_real : (μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))).real Set.univ = T := by
        rw [Measure.real_def, (mem_massMeasuresOn_iff.mp hμ).1, ENNReal.toReal_ofReal hT]
      rw [integral_const, smul_eq_mul, hm_real] at hle
      exact hle
    linarith
  · let μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)) := ⟨Measure.dirac x₀', inferInstance⟩
    let ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)) := ⟨Measure.dirac xT', inferInstance⟩
    let μ : FiniteMeasure (ℝ × EuclideanSpace ℝ (Fin n)) :=
      ⟨T.toNNReal • Measure.dirac pL', inferInstance⟩
    have hμ₀ : μ₀ ∈ probMeasuresOn X₀ := by
      rw [mem_probMeasuresOn_iff]
      change Measure.dirac x₀' X₀ᶜ = 0
      rw [Measure.dirac_apply' _ hX₀.isClosed.measurableSet.compl]
      simp [hx₀']
    have hν : ν ∈ probMeasuresOn X := by
      rw [mem_probMeasuresOn_iff]
      change Measure.dirac xT' Xᶜ = 0
      rw [Measure.dirac_apply' _ hX.isClosed.measurableSet.compl]
      simp [hxT']
    have hμ : μ ∈ massMeasuresOn T Ω := by
      rw [mem_massMeasuresOn_iff]
      refine ⟨?_, ?_⟩
      · change (T.toNNReal • Measure.dirac pL') Set.univ = ENNReal.ofReal T
        rw [Measure.coe_nnreal_smul_apply, measure_univ, mul_one,
          ENNReal.ofNNReal_toNNReal]
      · change (T.toNNReal • Measure.dirac pL') Ωᶜ = 0
        rw [Measure.coe_nnreal_smul_apply,
          Measure.dirac_apply' _ hΩ.isClosed.measurableSet.compl]
        simp [hpL']
    refine le_iSup₂_of_le μ₀ hμ₀ <| le_iSup₂_of_le μ hμ <| le_iSup₂_of_le ν hν ?_
    have hval : lagrangian f g h c T μ₀ μ ν v β =
        ∑ j : Fin m, β j * c j + φ₀ x₀' + φT xT' + T * φL pL' := by
      rw [lagrangian_def]
      have h1 : ∫ x, φ₀ x ∂(μ₀ : Measure _) = φ₀ x₀' := by
        change ∫ x, φ₀ x ∂Measure.dirac x₀' = φ₀ x₀'
        exact integral_dirac φ₀ x₀'
      have h2 : ∫ x, φT x ∂(ν : Measure _) = φT xT' := by
        change ∫ x, φT x ∂Measure.dirac xT' = φT xT'
        exact integral_dirac φT xT'
      have h3 : ∫ p, φL p ∂(μ : Measure _) = T * φL pL' := by
        change ∫ p, φL p ∂(T.toNNReal • Measure.dirac pL') = T * φL pL'
        rw [integral_smul_nnreal_measure, integral_dirac φL pL', NNReal.smul_def,
          smul_eq_mul, Real.coe_toNNReal T hT]
      dsimp [φ₀, φT, φL] at h1 h2 h3 ⊢
      rw [h1, h2, h3]
    rw [hval]

/-- **Strong duality step 3**: reducing the outer infimum via
Dirac maximizers and affine time shift `v'(t, x) = v(t, x) + M_T + M_L (T - t)` gives
`d⋆`. -/
theorem strong_duality_step3
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X₀ X : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 ≤ T)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hX₀ : IsCompact X₀) (hX : IsCompact X)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContinuousOn g X)
    {h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hh : ∀ j : Fin m, ContinuousOn (fun x ↦ h x j) X₀)
    (c : Fin m → ℝ) :
    (⨅ (β : Fin m → ℝ) (_ : ∀ j : Fin m, 0 ≤ β j)
        (v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (_ : ContDiff ℝ 1 v),
        ⨆ μ₀ ∈ probMeasuresOn X₀, ⨆ μ ∈ massMeasuresOn T (Icc 0 T ×ˢ X),
          ⨆ ν ∈ probMeasuresOn X,
            (lagrangian f g h c T μ₀ μ ν v β : EReal)) =
      dualOptimalValue f X₀ X T g h c := by
  by_cases hX₀_ne : X₀.Nonempty
  · by_cases hX_ne : X.Nonempty
    · refine le_antisymm ?_ ?_
      · rw [le_dualOptimalValue_iff]
        intro α β v ⟨hβ, hv, hL, hgv, hvh⟩
        obtain ⟨M₀, MT, ML, _, ⟨x₀', hx₀', rfl⟩, _, ⟨xT', hxT', rfl⟩, _, ⟨pL', hpL', rfl⟩,
          hsup⟩ := iSup_lagrangian_eq_max hT hf hX₀ hX hX₀_ne hX_ne hg hh c hv
        refine (iInf_le _ β).trans <| (iInf_le _ hβ).trans <|
          (iInf_le _ v).trans <| (iInf_le _ hv).trans ?_
        rw [hsup, EReal.coe_le_coe_iff]
        have h1 : v (0, x₀') - ∑ j : Fin m, β j * h x₀' j ≤ α := by linarith [hvh x₀' hx₀']
        have h2 : g xT' - v (T, xT') ≤ 0 := by linarith [hgv xT' hxT']
        have h3 : lieDerivative f v pL'.1 pL'.2 ≤ 0 := hL pL'.1 hpL'.1 pL'.2 hpL'.2
        have h4 : T * lieDerivative f v pL'.1 pL'.2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hT h3
        linarith
      · refine le_iInf fun β ↦ le_iInf fun hβ ↦ le_iInf fun v ↦ le_iInf fun hv ↦ ?_
        obtain ⟨M₀, MT, ML, hM₀, _, hMT, _, hML, _, hsup⟩ :=
          iSup_lagrangian_eq_max hT hf hX₀ hX hX₀_ne hX_ne hg hh c hv
        rw [hsup]
        let v' : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦ v p + MT + ML * (T - p.1)
        let α' : ℝ := M₀ + MT + T * ML
        have hv' : ContDiff ℝ 1 v' :=
          (hv.add contDiff_const).add (contDiff_const.mul (contDiff_const.sub contDiff_fst))
        have hadm : IsDualAdmissible f X₀ X T g h α' β v' := by
          refine ⟨hβ, hv', fun t ht x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
          · dsimp [v']
            rw [lieDerivative_add_affine_time hv MT ML T t x]
            linarith [hML t ht x hx]
          · dsimp [v']
            linarith [hMT x hx]
          · dsimp [v', α']
            linarith [hM₀ x hx]
        have hle := dualOptimalValue_le_of_admissible (c := c) hadm
        have hobj : α' + ∑ j : Fin m, β j * c j = ∑ j : Fin m, β j * c j + M₀ + MT + T * ML := by
          dsimp [α']
          ring
        rwa [hobj] at hle
    · have hX_eq : X = ∅ := Set.not_nonempty_iff_eq_empty.mp hX_ne
      have hempty : probMeasuresOn X = ∅ := by
        ext ν
        simp only [mem_probMeasuresOn_iff, hX_eq, compl_empty, mem_empty_iff_false, iff_false]
        intro hnull
        exact one_ne_zero (measure_univ.symm.trans hnull)
      simp only [hempty, mem_empty_iff_false, iSup_false, iSup_bot]
      have h_lhs : (⨅ (β : Fin m → ℝ) (_ : ∀ j : Fin m, 0 ≤ β j)
          (v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (_ : ContDiff ℝ 1 v), (⊥ : EReal)) = ⊥ :=
        le_bot_iff.mp <| (iInf_le _ (0 : Fin m → ℝ)).trans <| (iInf_le _ fun _ ↦ le_rfl).trans <|
          (iInf_le _ (0 : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)).trans <|
            (iInf_le _ contDiff_const).trans le_rfl
      have h_rhs : dualOptimalValue f X₀ X T g h c = ⊥ := by
        rw [EReal.eq_bot_iff_forall_lt]
        intro r
        let α : ℝ := r - 1
        let v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun _ ↦ α
        have hadm : IsDualAdmissible f X₀ X T g h α 0 v :=
          ⟨fun _ ↦ le_rfl, contDiff_const, fun _ _ _ hx ↦ False.elim (hX_ne ⟨_, hx⟩),
            fun _ hx ↦ False.elim (hX_ne ⟨_, hx⟩), fun _ _ ↦ by simp [v]⟩
        have hle := dualOptimalValue_le_of_admissible (c := c) hadm
        simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at hle
        exact hle.trans_lt (EReal.coe_lt_coe_iff.mpr (by dsimp [α]; linarith))
      rw [h_lhs, h_rhs]
  · have hX₀_eq : X₀ = ∅ := Set.not_nonempty_iff_eq_empty.mp hX₀_ne
    have hempty : probMeasuresOn X₀ = ∅ := by
      ext μ₀
      simp only [mem_probMeasuresOn_iff, hX₀_eq, compl_empty, mem_empty_iff_false, iff_false]
      intro hnull
      exact one_ne_zero (measure_univ.symm.trans hnull)
    simp only [hempty, mem_empty_iff_false, iSup_false, iSup_bot]
    have h_lhs : (⨅ (β : Fin m → ℝ) (_ : ∀ j : Fin m, 0 ≤ β j)
        (v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (_ : ContDiff ℝ 1 v), (⊥ : EReal)) = ⊥ :=
      le_bot_iff.mp <| (iInf_le _ (0 : Fin m → ℝ)).trans <| (iInf_le _ fun _ ↦ le_rfl).trans <|
        (iInf_le _ (0 : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)).trans <|
          (iInf_le _ contDiff_const).trans le_rfl
    have h_rhs : dualOptimalValue f X₀ X T g h c = ⊥ := by
      obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x ∈ X, g x ≤ M := by
        rcases X.eq_empty_or_nonempty with rfl | hne
        · exact ⟨0, fun _ hx ↦ False.elim hx⟩
        · obtain ⟨x', _, hx'⟩ := hX.exists_isMaxOn hne hg
          exact ⟨g x', fun x hx ↦ hx' hx⟩
      rw [EReal.eq_bot_iff_forall_lt]
      intro r
      let α : ℝ := r - 1
      have hadm : IsDualAdmissible f X₀ X T g h α 0 (fun _ ↦ M) :=
        ⟨fun _ ↦ le_rfl, contDiff_const, fun t _ x _ ↦ by simp, fun x hx ↦ hM x hx,
          fun _ hx₀ ↦ False.elim (hX₀_ne ⟨_, hx₀⟩)⟩
      have hle := dualOptimalValue_le_of_admissible (c := c) hadm
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at hle
      exact hle.trans_lt (EReal.coe_lt_coe_iff.mpr (by dsimp [α]; linarith))
    rw [h_lhs, h_rhs]

/-- **Theorem**: when `X₀` and `X` are compact, `X` is
trajectory-invariant for `odeFlow f` on `[0, T]`, `f ∈ C¹` with `IsUniqueForwardODE f`, `g` is
continuous on `X`, and `h` is continuous on `X₀`, strong duality holds: `p⋆ = d⋆`. -/
theorem strong_duality
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X₀ X : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 ≤ T)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (huniq : IsUniqueForwardODE f)
    (hX₀ : IsCompact X₀) (hX : IsCompact X)
    (hinv : ∀ x₀ ∈ X₀, ∀ t ∈ Icc 0 T, odeFlow f x₀ t ∈ X)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContinuousOn g X)
    {h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hh : ∀ j : Fin m, ContinuousOn (fun x ↦ h x j) X₀)
    (c : Fin m → ℝ) :
    primalMaxExpectation f X₀ T g h c = dualOptimalValue f X₀ X T g h c :=
  (strong_duality_step1 hT hf huniq hX₀ hX hinv hg hh c).trans
    ((strong_duality_step2 hT hf hX₀ hX hg hh c).trans
      (strong_duality_step3 hT hf hX₀ hX hg hh c))

private lemma contDiff_evalVecPoly (fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ) :
    ContDiff ℝ 1 (Function.uncurry (evalVecPoly fPoly)) := by
  let e := (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearEquiv
  have heq : Function.uncurry (evalVecPoly fPoly) =
      e.symm ∘ fun (p : ℝ × EuclideanSpace ℝ (Fin n)) (i : Fin n) ↦
        evalSpaceTimePoly (fPoly i) p.1 p.2 :=
    funext fun _ ↦ rfl
  rw [heq]
  exact e.symm.contDiff.comp (contDiff_pi.mpr fun i ↦ (contDiff_evalSpaceTimePoly (fPoly i)).of_le
    (by simp))

/-- **Theorem**: when the basic closed semialgebraic sets
`X₀ = semialgebraicSet φ` and `X = semialgebraicSet ψ` satisfy the Archimedean quadratic module
condition, `X` is trajectory-invariant for the polynomial vector field `evalVecPoly fPoly` on
`[0, T]`, and `IsUniqueForwardODE (evalVecPoly fPoly)` holds, strong duality holds and the SOS
bounds converge to the primal and dual optima: `p⋆ = d⋆ = lim_{ω → ∞} d_ω⋆`. -/
theorem sos_convergence_compact {p q : ℕ}
    (fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ) (gPoly : MvPolynomial (Fin n) ℝ)
    (hPoly : Fin m → MvPolynomial (Fin n) ℝ) (φ : Fin p → MvPolynomial (Fin n) ℝ)
    (ψ : Fin q → MvPolynomial (Fin n) ℝ) (c : Fin m → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (huniq : IsUniqueForwardODE (evalVecPoly fPoly))
    (hinv : ∀ x₀ ∈ semialgebraicSet φ, ∀ t ∈ Icc 0 T,
      odeFlow (evalVecPoly fPoly) x₀ t ∈ semialgebraicSet ψ)
    (hArch0 : (AddSubmonoid.quadraticModuleClosure (Set.range φ)).IsArchimedeanQuadraticModule)
    (hArch : (AddSubmonoid.quadraticModuleClosure (Set.range ψ)).IsArchimedeanQuadraticModule) :
    primalMaxExpectation (evalVecPoly fPoly) (semialgebraicSet φ) T (evalStatePoly gPoly)
        (fun x j ↦ evalStatePoly (hPoly j) x) c =
      dualOptimalValue (evalVecPoly fPoly) (semialgebraicSet φ) (semialgebraicSet ψ) T
        (evalStatePoly gPoly) (fun x j ↦ evalStatePoly (hPoly j) x) c ∧
      Filter.Tendsto
        (fun ω ↦ sosOptimalValue fPoly gPoly hPoly φ ψ c T ω) Filter.atTop
        (𝓝 (primalMaxExpectation (evalVecPoly fPoly) (semialgebraicSet φ) T
          (evalStatePoly gPoly) (fun x j ↦ evalStatePoly (hPoly j) x) c)) := by
  have hX₀ : IsCompact (semialgebraicSet φ) :=
    isCompact_semialgebraicSet_of_isArchimedeanQuadraticModule hArch0
  have hX : IsCompact (semialgebraicSet ψ) :=
    isCompact_semialgebraicSet_of_isArchimedeanQuadraticModule hArch
  have hstrong : primalMaxExpectation (evalVecPoly fPoly) (semialgebraicSet φ) T
        (evalStatePoly gPoly) (fun x j ↦ evalStatePoly (hPoly j) x) c =
      dualOptimalValue (evalVecPoly fPoly) (semialgebraicSet φ) (semialgebraicSet ψ) T
        (evalStatePoly gPoly) (fun x j ↦ evalStatePoly (hPoly j) x) c :=
    strong_duality hT (contDiff_evalVecPoly fPoly) huniq hX₀ hX hinv
      (contDiff_evalStatePoly gPoly).continuous.continuousOn
      (fun j ↦ (contDiff_evalStatePoly (hPoly j)).continuous.continuousOn) c
  refine ⟨hstrong, ?_⟩
  rw [hstrong]
  exact tendsto_sosOptimalValue_dualOptimalValue fPoly gPoly hPoly φ ψ c hT hArch0 hArch

end DualStep3AndStrongDuality

end Papers.arxiv_2209_07432
