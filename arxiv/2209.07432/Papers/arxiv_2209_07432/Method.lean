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

public import Papers.arxiv_2209_07432.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Lyapunov-Like Bounds, Weak Duality, and Dynamical Examples

This module formalizes the Lyapunov-like expectation upper and lower bounds, weak duality for both
inequality- and equality-constrained moment problems, a global forward ODE existence and uniqueness
criterion under one-sided inner-product growth bounds, and the van der Pol and Lorenz examples from
Covella and Fantuzzi (`arXiv:2209.07432`), working under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_07432.lyapunov_upper_bound`,
  `Papers.arxiv_2209_07432.lyapunov_upper_bound_eq`,
  `Papers.arxiv_2209_07432.lyapunov_upper_bound_of_continuous`: Proposition
  `prop:lyapunov-conditions` and its equality-constraint and compact-continuous forms.
- `Papers.arxiv_2209_07432.weak_duality`, `Papers.arxiv_2209_07432.weak_duality_eq`:
  weak duality `p⋆ ≤ d⋆` and equality-constraint analog.
- `Papers.arxiv_2209_07432.primalMinExpectation`,
  `Papers.arxiv_2209_07432.neg_dualOptimalValue_neg_le_primalMinExpectation`,
  `Papers.arxiv_2209_07432.lower_bound_of_dual_neg` (and `Eq` forms): lower bounds via
  negating the observable (`Sections/02-method.tex:34`, `Sections/04-examples.tex:115`).
- `Papers.arxiv_2209_07432.isUniqueForwardODE_of_contDiff_inner_le`: global forward existence and
  uniqueness on `[0, ∞)` for `C¹` vector fields satisfying a one-sided quadratic inner-product
  growth bound.
- `Papers.arxiv_2209_07432.vdpLiteralField`, `Papers.arxiv_2209_07432.vdpRescaledField`,
  `Papers.arxiv_2209_07432.vdpMoments`, `Papers.arxiv_2209_07432.vdpTargetMoments`,
  `Papers.arxiv_2209_07432.vdpTestMeasure`,
  `Papers.arxiv_2209_07432.vdpLiteralField_escapes_unit_box`,
  `Papers.arxiv_2209_07432.vdpLiteralField_table_T1_lb_refuted`,
  `Papers.arxiv_2209_07432.vdpLiteralField_table_T2_ub_refuted`: the literal equation
  `\label{e:vdp}`, its disproof against `tab:vdp-res` and the unit-box limit-cycle claim, and the
  repaired rescaled van der Pol system.
- `Papers.arxiv_2209_07432.lorenzField`, `Papers.arxiv_2209_07432.lorenzMoments`,
  `Papers.arxiv_2209_07432.lorenzTargetMoments`, `Papers.arxiv_2209_07432.lorenzTestMeasure`:
  the chaotic Lorenz system with verified global
  forward ODE well-posedness and admissible moment witness.

## Source correspondence

- `Sections/02-method.tex:34`: `primalMinExpectation`, `lower_bound_of_dual_neg`.
- `\label{prop:lyapunov-conditions}` (`Sections/02-method.tex:51–70`): `lyapunov_upper_bound`.
- `\label{e:weak-duality}` (`Sections/02-method.tex:106–119`): `weak_duality`.
- `\label{e:vdp}`, `tab:vdp-res`, equality variant
  (`Sections/04-examples.tex:93–118`, `28–41`): `lyapunov_upper_bound_eq`, `weak_duality_eq`,
  `vdpLiteralField`, `vdpRescaledField`, `vdpMoments`, `vdpTargetMoments`, `vdpTestMeasure`.
- `\label{e:lorenz}`, `\label{e:lorenz-data}` (`Sections/04-examples.tex:123–149`):
  `lorenzField`, `isUniqueForwardODE_lorenzField`, `lorenzMoments`, `lorenzTargetMoments`,
  `lorenzTestMeasure`.

## Formalization Notes

See `README.md#formalization-notes` for details of `\label{e:vdp}` and `tab:vdp-res`
formalized by `vdpLiteralField_escapes_unit_box`, `vdpLiteralField_table_T1_lb_refuted`,
`vdpLiteralField_table_T2_ub_refuted`, and repaired by `vdpRescaledField`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2209_07432

section IntegrabilityHelpers

variable {n : ℕ}

/-- A function continuous on a compact set `X₀` is integrable against any probability measure
concentrated on `X₀`. -/
theorem integrable_of_continuousOn_isCompact {X₀ : Set (EuclideanSpace ℝ (Fin n))}
    (hX₀ : IsCompact X₀) {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContinuousOn φ X₀)
    {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))} (hμ₀ : μ₀ ∈ probMeasuresOn X₀) :
    Integrable φ (μ₀ : Measure _) := by
  have hmem : ∀ᵐ x ∂(μ₀ : Measure _), x ∈ X₀ := mem_ae_iff.mpr hμ₀
  have hmeas : AEStronglyMeasurable φ (μ₀ : Measure _) := by
    have hrest : AEStronglyMeasurable φ ((μ₀ : Measure _).restrict X₀) :=
      hφ.aestronglyMeasurable hX₀.measurableSet
    rwa [Measure.restrict_eq_self_of_ae_mem hmem] at hrest
  rcases X₀.eq_empty_or_nonempty with rfl | hne
  · exfalso
    have h1 : (μ₀ : Measure (EuclideanSpace ℝ (Fin n))) Set.univ = 1 := measure_univ
    rw [mem_probMeasuresOn_iff, compl_empty] at hμ₀
    exact zero_ne_one (hμ₀.symm.trans h1)
  · obtain ⟨C, hC⟩ := hX₀.exists_bound_of_continuousOn hφ
    refine (integrable_const C).mono' hmeas ?_
    filter_upwards [hmem] with x hx
    exact hC x hx

end IntegrabilityHelpers

section BoundsAndWeakDuality

variable {n m : ℕ}

private lemma dual_pointwise_le_of_admissible
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X₀ X : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 ≤ T)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {α : ℝ} {β : Fin m → ℝ} {v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (huniq : IsUniqueForwardODE f)
    (hinv : ∀ x₀ ∈ X₀, ∀ t ∈ Icc 0 T, odeFlow f x₀ t ∈ X)
    (hv_cd : ContDiff ℝ 1 v)
    (hL : ∀ t ∈ Icc 0 T, ∀ x ∈ X, lieDerivative f v t x ≤ 0)
    (hgv : ∀ x ∈ X, g x ≤ v (T, x))
    (hvh : ∀ x ∈ X₀, v (0, x) ≤ α + ∑ j : Fin m, β j * h x j)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ X₀) :
    g (odeFlow f x₀ T) ≤ α + ∑ j : Fin m, β j * h x₀ j := by
  obtain ⟨γ₀, hγ₀, _⟩ := huniq x₀
  have hsol : IsODESolution f x₀ (odeFlow f x₀) := isODESolution_odeFlow ⟨γ₀, hγ₀⟩
  have hdec : v (T, odeFlow f x₀ T) ≤ v (0, odeFlow f x₀ 0) :=
    comp_end_le_comp_zero_of_lieDerivative_nonpos hv_cd hT
      (hsol.continuousOn.mono Icc_subset_Ici_self)
      (fun t ht ↦ hsol.hasDerivWithinAt_Icc T ht)
      (fun t ht ↦ hL t ht _ (hinv x₀ hx₀ t ht))
  rw [odeFlow_zero] at hdec
  exact (hgv _ (hinv x₀ hx₀ T ⟨hT, le_rfl⟩)).trans (hdec.trans (hvh x₀ hx₀))

/-- **Proposition**: any dual-admissible `(α, β, v)` bounds
`E_{μ₀}[g(x(T; x₀))]` from above by `α + ⟨β, c⟩` for every primal-admissible distribution `μ₀`. -/
theorem lyapunov_upper_bound {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X₀ X : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 ≤ T)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {c : Fin m → ℝ} {α : ℝ} {β : Fin m → ℝ} {v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))}
    (huniq : IsUniqueForwardODE f)
    (hinv : ∀ x₀ ∈ X₀, ∀ t ∈ Icc 0 T, odeFlow f x₀ t ∈ X)
    (hd : IsDualAdmissible f X₀ X T g h α β v)
    (hp : IsPrimalAdmissible f X₀ T g h c μ₀) :
    ∫ x₀, g (odeFlow f x₀ T) ∂(μ₀ : Measure _) ≤ α + ∑ j : Fin m, β j * c j := by
  rcases hd with ⟨hβ, hv_cd, hL, hgv, hvh⟩
  rcases hp with ⟨hμ₀, ⟨hh_int, hh_le⟩, hg_int⟩
  have hmem : ∀ᵐ x₀ ∂(μ₀ : Measure _), x₀ ∈ X₀ := mem_ae_iff.mpr hμ₀
  have hae : ∀ᵐ x₀ ∂(μ₀ : Measure _),
      g (odeFlow f x₀ T) ≤ α + ∑ j : Fin m, β j * h x₀ j :=
    hmem.mono fun x₀ hx₀ ↦
      dual_pointwise_le_of_admissible hT huniq hinv hv_cd hL hgv hvh hx₀
  have hrhs_sum_int : Integrable (fun x₀ ↦ ∑ j : Fin m, β j * h x₀ j) (μ₀ : Measure _) :=
    integrable_finsetSum Finset.univ fun j _ ↦ (hh_int j).const_mul (β j)
  have hrhs_int : Integrable (fun x₀ ↦ α + ∑ j : Fin m, β j * h x₀ j) (μ₀ : Measure _) :=
    (integrable_const α).add hrhs_sum_int
  have hint_le : ∫ x₀, g (odeFlow f x₀ T) ∂(μ₀ : Measure _) ≤
      ∫ x₀, (α + ∑ j : Fin m, β j * h x₀ j) ∂(μ₀ : Measure _) :=
    integral_mono_ae hg_int hrhs_int hae
  have hrhs_eq : ∫ x₀, (α + ∑ j : Fin m, β j * h x₀ j) ∂(μ₀ : Measure _) =
      α + ∑ j : Fin m, β j * ∫ x₀, h x₀ j ∂(μ₀ : Measure _) := by
    rw [integral_add (integrable_const α) hrhs_sum_int, integral_const, smul_eq_mul,
      integral_finsetSum Finset.univ fun j _ ↦ (hh_int j).const_mul (β j)]
    simp only [MeasureTheory.probReal_univ, one_mul]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul (β j) (fun x₀ ↦ h x₀ j)
  rw [hrhs_eq] at hint_le
  refine hint_le.trans (add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ ?_))
  exact mul_le_mul_of_nonneg_left (hh_le j) (hβ j)

/-- Equality-constraint variant (`Sections/04-examples.tex:115`) dropping sign restrictions on
`β` when `∫ h dμ₀ = c`. -/
theorem lyapunov_upper_bound_eq {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X₀ X : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 ≤ T)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {c : Fin m → ℝ} {α : ℝ} {β : Fin m → ℝ} {v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))}
    (huniq : IsUniqueForwardODE f)
    (hinv : ∀ x₀ ∈ X₀, ∀ t ∈ Icc 0 T, odeFlow f x₀ t ∈ X)
    (hd : IsDualEqAdmissible f X₀ X T g h α β v)
    (hp : IsPrimalEqAdmissible f X₀ T g h c μ₀) :
    ∫ x₀, g (odeFlow f x₀ T) ∂(μ₀ : Measure _) ≤ α + ∑ j : Fin m, β j * c j := by
  rcases hd with ⟨hv_cd, hL, hgv, hvh⟩
  rcases hp with ⟨hμ₀, ⟨hh_int, hh_eq⟩, hg_int⟩
  have hmem : ∀ᵐ x₀ ∂(μ₀ : Measure _), x₀ ∈ X₀ := mem_ae_iff.mpr hμ₀
  have hae : ∀ᵐ x₀ ∂(μ₀ : Measure _),
      g (odeFlow f x₀ T) ≤ α + ∑ j : Fin m, β j * h x₀ j :=
    hmem.mono fun x₀ hx₀ ↦
      dual_pointwise_le_of_admissible hT huniq hinv hv_cd hL hgv hvh hx₀
  have hrhs_sum_int : Integrable (fun x₀ ↦ ∑ j : Fin m, β j * h x₀ j) (μ₀ : Measure _) :=
    integrable_finsetSum Finset.univ fun j _ ↦ (hh_int j).const_mul (β j)
  have hrhs_int : Integrable (fun x₀ ↦ α + ∑ j : Fin m, β j * h x₀ j) (μ₀ : Measure _) :=
    (integrable_const α).add hrhs_sum_int
  have hint_le : ∫ x₀, g (odeFlow f x₀ T) ∂(μ₀ : Measure _) ≤
      ∫ x₀, (α + ∑ j : Fin m, β j * h x₀ j) ∂(μ₀ : Measure _) :=
    integral_mono_ae hg_int hrhs_int hae
  have hrhs_eq : ∫ x₀, (α + ∑ j : Fin m, β j * h x₀ j) ∂(μ₀ : Measure _) =
      α + ∑ j : Fin m, β j * c j := by
    rw [integral_add (integrable_const α) hrhs_sum_int, integral_const, smul_eq_mul,
      integral_finsetSum Finset.univ fun j _ ↦ (hh_int j).const_mul (β j)]
    simp only [MeasureTheory.probReal_univ, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, hh_eq j]
  rwa [hrhs_eq] at hint_le

/-- Compact-domain continuous specialization of `lyapunov_upper_bound`: integrability of `h` and
`g ∘ odeFlow` holds automatically when `X₀` is compact and `g, h, odeFlow` are continuous. -/
theorem lyapunov_upper_bound_of_continuous
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X₀ X : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 ≤ T)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {c : Fin m → ℝ} {α : ℝ} {β : Fin m → ℝ} {v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))}
    (huniq : IsUniqueForwardODE f)
    (hinv : ∀ x₀ ∈ X₀, ∀ t ∈ Icc 0 T, odeFlow f x₀ t ∈ X)
    (hX₀ : IsCompact X₀)
    (hflow_cont : ContinuousOn (fun x₀ ↦ odeFlow f x₀ T) X₀)
    (hg_cont : ContinuousOn g X)
    (hh_cont : ∀ j : Fin m, ContinuousOn (fun x₀ ↦ h x₀ j) X₀)
    (hd : IsDualAdmissible f X₀ X T g h α β v)
    (hμ₀ : μ₀ ∈ probMeasuresOn X₀)
    (hmom : ∀ j : Fin m, ∫ x₀, h x₀ j ∂(μ₀ : Measure _) ≤ c j) :
    ∫ x₀, g (odeFlow f x₀ T) ∂(μ₀ : Measure _) ≤ α + ∑ j : Fin m, β j * c j := by
  refine lyapunov_upper_bound hT huniq hinv hd ⟨hμ₀, ⟨?_, hmom⟩, ?_⟩
  · intro j
    exact integrable_of_continuousOn_isCompact hX₀ (hh_cont j) hμ₀
  · refine integrable_of_continuousOn_isCompact hX₀ ?_ hμ₀
    exact hg_cont.comp hflow_cont fun x₀ hx₀ ↦ hinv x₀ hx₀ T ⟨hT, le_rfl⟩

/-- **Weak Duality**: `p⋆ ≤ d⋆`. -/
theorem weak_duality {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X₀ X : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 ≤ T)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {c : Fin m → ℝ}
    (huniq : IsUniqueForwardODE f)
    (hinv : ∀ x₀ ∈ X₀, ∀ t ∈ Icc 0 T, odeFlow f x₀ t ∈ X) :
    primalMaxExpectation f X₀ T g h c ≤ dualOptimalValue f X₀ X T g h c := by
  rw [primalMaxExpectation_le_iff]
  intro μ₀ hμ₀
  rw [le_dualOptimalValue_iff]
  intro α β v hv
  exact_mod_cast lyapunov_upper_bound hT huniq hinv hv hμ₀

/-- Equality-constraint weak duality (`Sections/04-examples.tex:115`). -/
theorem weak_duality_eq {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X₀ X : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 ≤ T)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {c : Fin m → ℝ}
    (huniq : IsUniqueForwardODE f)
    (hinv : ∀ x₀ ∈ X₀, ∀ t ∈ Icc 0 T, odeFlow f x₀ t ∈ X) :
    primalEqMaxExpectation f X₀ T g h c ≤ dualEqOptimalValue f X₀ X T g h c := by
  rw [primalEqMaxExpectation_le_iff]
  intro μ₀ hμ₀
  rw [le_dualEqOptimalValue_iff]
  intro α β v hv
  exact_mod_cast lyapunov_upper_bound_eq hT huniq hinv hv hμ₀

/-- Minimal expected value of `g(x(T; x₀))` over primal-admissible distributions (`EReal`). -/
noncomputable def primalMinExpectation
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (X₀ : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (c : Fin m → ℝ) : EReal :=
  sInf {val : EReal | ∃ μ₀, IsPrimalAdmissible f X₀ T g h c μ₀ ∧
    val = ((∫ x₀, g (odeFlow f x₀ T) ∂(μ₀ : Measure _) : ℝ) : EReal)}

/-- Definitional unfolding of `primalMinExpectation`. -/
theorem primalMinExpectation_def
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (X₀ : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (c : Fin m → ℝ) :
    primalMinExpectation f X₀ T g h c =
      sInf {val : EReal | ∃ μ₀, IsPrimalAdmissible f X₀ T g h c μ₀ ∧
        val = ((∫ x₀, g (odeFlow f x₀ T) ∂(μ₀ : Measure _) : ℝ) : EReal)} :=
  rfl

/-- Equality-constrained minimal expected value of `g(x(T; x₀))` (`EReal`). -/
noncomputable def primalEqMinExpectation
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (X₀ : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (c : Fin m → ℝ) : EReal :=
  sInf {val : EReal | ∃ μ₀, IsPrimalEqAdmissible f X₀ T g h c μ₀ ∧
    val = ((∫ x₀, g (odeFlow f x₀ T) ∂(μ₀ : Measure _) : ℝ) : EReal)}

/-- Definitional unfolding of `primalEqMinExpectation`. -/
theorem primalEqMinExpectation_def
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (X₀ : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (c : Fin m → ℝ) :
    primalEqMinExpectation f X₀ T g h c =
      sInf {val : EReal | ∃ μ₀, IsPrimalEqAdmissible f X₀ T g h c μ₀ ∧
        val = ((∫ x₀, g (odeFlow f x₀ T) ∂(μ₀ : Measure _) : ℝ) : EReal)} :=
  rfl

/-- Negating the maximal expectation of `-g` equals the minimal expectation of `g`
(`Sections/02-method.tex:34`). -/
theorem neg_primalMaxExpectation_neg_eq_primalMinExpectation
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (X₀ : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (c : Fin m → ℝ) :
    -primalMaxExpectation f X₀ T (-g) h c = primalMinExpectation f X₀ T g h c := by
  rw [primalMaxExpectation_def, primalMinExpectation_def]
  refine le_antisymm ?_ ?_
  · rw [le_sInf_iff]
    rintro _ ⟨μ₀, hμ₀, rfl⟩
    rw [EReal.neg_le]
    refine le_sSup ⟨μ₀, ⟨hμ₀.1, hμ₀.2.1, hμ₀.2.2.neg⟩, ?_⟩
    rw [← EReal.coe_neg, ← integral_neg]
    rfl
  · rw [EReal.le_neg, sSup_le_iff]
    rintro _ ⟨μ₀, hμ₀, rfl⟩
    rw [EReal.le_neg]
    refine sInf_le ⟨μ₀, ⟨hμ₀.1, hμ₀.2.1, ?_⟩, ?_⟩
    · simpa using hμ₀.2.2.neg
    · simp only [Pi.neg_apply, integral_neg, EReal.coe_neg, neg_neg]

/-- Equality-constrained negation identity `Sections/02-method.tex:34`,
`Sections/04-examples.tex:115`. -/
theorem neg_primalEqMaxExpectation_neg_eq_primalEqMinExpectation
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (X₀ : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (c : Fin m → ℝ) :
    -primalEqMaxExpectation f X₀ T (-g) h c = primalEqMinExpectation f X₀ T g h c := by
  rw [primalEqMaxExpectation_def, primalEqMinExpectation_def]
  refine le_antisymm ?_ ?_
  · rw [le_sInf_iff]
    rintro _ ⟨μ₀, hμ₀, rfl⟩
    rw [EReal.neg_le]
    refine le_sSup ⟨μ₀, ⟨hμ₀.1, hμ₀.2.1, hμ₀.2.2.neg⟩, ?_⟩
    rw [← EReal.coe_neg, ← integral_neg]
    rfl
  · rw [EReal.le_neg, sSup_le_iff]
    rintro _ ⟨μ₀, hμ₀, rfl⟩
    rw [EReal.le_neg]
    refine sInf_le ⟨μ₀, ⟨hμ₀.1, hμ₀.2.1, ?_⟩, ?_⟩
    · simpa using hμ₀.2.2.neg
    · simp only [Pi.neg_apply, integral_neg, EReal.coe_neg, neg_neg]

/-- Dual lower bound on `primalMinExpectation` via negating `g`. -/
theorem neg_dualOptimalValue_neg_le_primalMinExpectation
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X₀ X : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 ≤ T)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {c : Fin m → ℝ}
    (huniq : IsUniqueForwardODE f)
    (hinv : ∀ x₀ ∈ X₀, ∀ t ∈ Icc 0 T, odeFlow f x₀ t ∈ X) :
    -dualOptimalValue f X₀ X T (-g) h c ≤ primalMinExpectation f X₀ T g h c := by
  rw [← neg_primalMaxExpectation_neg_eq_primalMinExpectation]
  exact EReal.neg_le_neg_iff.mpr (weak_duality hT huniq hinv)

/-- Equality-constrained dual lower bound on `primalEqMinExpectation` via negating `g`. -/
theorem neg_dualEqOptimalValue_neg_le_primalEqMinExpectation
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X₀ X : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 ≤ T)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {c : Fin m → ℝ}
    (huniq : IsUniqueForwardODE f)
    (hinv : ∀ x₀ ∈ X₀, ∀ t ∈ Icc 0 T, odeFlow f x₀ t ∈ X) :
    -dualEqOptimalValue f X₀ X T (-g) h c ≤ primalEqMinExpectation f X₀ T g h c := by
  rw [← neg_primalEqMaxExpectation_neg_eq_primalEqMinExpectation]
  exact EReal.neg_le_neg_iff.mpr (weak_duality_eq hT huniq hinv)

/-- Pointwise dual witness lower bound on `E_{μ₀}[g(x(T; x₀))]`. -/
theorem lower_bound_of_dual_neg
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X₀ X : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 ≤ T)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {c : Fin m → ℝ} {α : ℝ} {β : Fin m → ℝ} {v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))}
    (huniq : IsUniqueForwardODE f)
    (hinv : ∀ x₀ ∈ X₀, ∀ t ∈ Icc 0 T, odeFlow f x₀ t ∈ X)
    (hd : IsDualAdmissible f X₀ X T (-g) h α β v)
    (hp : IsPrimalAdmissible f X₀ T g h c μ₀) :
    -(α + ∑ j : Fin m, β j * c j) ≤ ∫ x₀, g (odeFlow f x₀ T) ∂(μ₀ : Measure _) := by
  have hub := lyapunov_upper_bound hT huniq hinv hd ⟨hp.1, hp.2.1, hp.2.2.neg⟩
  change ∫ x₀, -g (odeFlow f x₀ T) ∂(μ₀ : Measure _) ≤ _ at hub
  rw [integral_neg] at hub
  linarith

/-- Equality-constrained dual witness lower bound on `E_{μ₀}[g(x(T; x₀))]`. -/
theorem lower_bound_of_dualEq_neg
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X₀ X : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 ≤ T)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {c : Fin m → ℝ} {α : ℝ} {β : Fin m → ℝ} {v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))}
    (huniq : IsUniqueForwardODE f)
    (hinv : ∀ x₀ ∈ X₀, ∀ t ∈ Icc 0 T, odeFlow f x₀ t ∈ X)
    (hd : IsDualEqAdmissible f X₀ X T (-g) h α β v)
    (hp : IsPrimalEqAdmissible f X₀ T g h c μ₀) :
    -(α + ∑ j : Fin m, β j * c j) ≤ ∫ x₀, g (odeFlow f x₀ T) ∂(μ₀ : Measure _) := by
  have hub := lyapunov_upper_bound_eq hT huniq hinv hd ⟨hp.1, hp.2.1, hp.2.2.neg⟩
  change ∫ x₀, -g (odeFlow f x₀ T) ∂(μ₀ : Measure _) ≤ _ at hub
  rw [integral_neg] at hub
  linarith

end BoundsAndWeakDuality

section GlobalODEWellPosedness

variable {n : ℕ}

private noncomputable def radialCutoff {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.smoothTransition (R + 1 - ‖x - c‖)

private lemma radialCutoff_nonneg (c : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ radialCutoff c R x :=
  Real.smoothTransition.nonneg _

private lemma radialCutoff_le_one (c : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : radialCutoff c R x ≤ 1 :=
  Real.smoothTransition.le_one _

private lemma radialCutoff_eq_one {c : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x - c‖ ≤ R) : radialCutoff c R x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private lemma radialCutoff_eq_zero {c : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : R + 1 ≤ ‖x - c‖) : radialCutoff c R x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private lemma continuous_radialCutoff (c : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    Continuous (radialCutoff c R) :=
  Real.smoothTransition.continuous.comp
    (continuous_const.sub (continuous_id.sub continuous_const).norm)

private lemma lipschitz_radialCutoff (c : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y, |radialCutoff c R x - radialCutoff c R y| ≤ L * ‖x - y‖ := by
  obtain ⟨L₀, hL₀⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  let L : ℝ := max L₀ 0
  have hL : 0 ≤ L := le_max_right L₀ 0
  refine ⟨L, hL, fun x y ↦ ?_⟩
  have hdiff : Differentiable ℝ Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
  have hmv : ‖Real.smoothTransition (R + 1 - ‖x - c‖) -
      Real.smoothTransition (R + 1 - ‖y - c‖)‖ ≤
      L * ‖(R + 1 - ‖x - c‖) - (R + 1 - ‖y - c‖)‖ :=
    convex_univ.norm_image_sub_le_of_norm_deriv_le (fun τ _ ↦ hdiff τ)
      (fun τ _ ↦ (hL₀ τ).trans (le_max_left L₀ 0)) (mem_univ _) (mem_univ _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, show (R + 1 - ‖x - c‖) - (R + 1 - ‖y - c‖) =
      ‖y - c‖ - ‖x - c‖ by ring] at hmv
  refine hmv.trans (mul_le_mul_of_nonneg_left ?_ hL)
  rw [abs_sub_comm]
  calc |‖x - c‖ - ‖y - c‖| ≤ ‖(x - c) - (y - c)‖ := abs_norm_sub_norm_le (x - c) (y - c)
    _ = ‖x - y‖ := by simp

private lemma inner_norm_sq_bound_on_Icc {n : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n)} {A B T : ℝ} (hT : 0 ≤ T) (hA1 : 1 ≤ A) (hBpos : 0 < B)
    (hgrow : ∀ t ∈ Icc 0 T, ∀ x, ⟪x - c, f t x⟫_ℝ ≤ A * ‖x - c‖ ^ 2 + B)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ_cont : ContinuousOn γ (Icc 0 T))
    (hγ_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt γ (f t (γ t)) (Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖γ t - c‖ ^ 2 ≤ Real.exp (2 * A * T) * (‖γ 0 - c‖ ^ 2 + B) := by
  have hA_pos : 0 < A := zero_lt_one.trans_le hA1
  have hB_mul : B ≤ A * B := le_mul_of_one_le_left hBpos.le hA1
  let w : ℝ → ℝ := fun τ ↦ Real.exp (-2 * A * τ) * (‖γ τ - c‖ ^ 2 + B)
  have hnorm_sq_cont : ContinuousOn (fun τ ↦ ‖γ τ - c‖ ^ 2 + B) (Icc 0 T) := by
    have h1 : ContinuousOn (fun τ ↦ γ τ - c) (Icc 0 T) := hγ_cont.sub continuousOn_const
    exact (h1.norm.pow 2).add continuousOn_const
  have hw_cont : ContinuousOn w (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      hnorm_sq_cont
  have hw_deriv : ∀ τ ∈ interior (Icc 0 T),
      HasDerivWithinAt w
        (Real.exp (-2 * A * τ) * (-2 * A * (‖γ τ - c‖ ^ 2 + B) +
          2 * ⟪γ τ - c, f τ (γ τ)⟫_ℝ)) (interior (Icc 0 T)) τ := by
    intro τ hτ
    have hτ' : τ ∈ Icc 0 T := interior_subset hτ
    have hsub : HasDerivWithinAt (fun s ↦ γ s - c) (f τ (γ τ)) (interior (Icc 0 T)) τ :=
      ((hγ_deriv τ hτ').sub_const c).mono interior_subset
    have hsq : HasDerivWithinAt (fun s ↦ ‖γ s - c‖ ^ 2 + B)
        (2 * ⟪γ τ - c, f τ (γ τ)⟫_ℝ) (interior (Icc 0 T)) τ := by
      have hin := (HasDerivWithinAt.inner ℝ hsub hsub).const_add B
      have heq : (fun s ↦ B + ⟪γ s - c, γ s - c⟫_ℝ) = fun s ↦ ‖γ s - c‖ ^ 2 + B :=
        funext fun s ↦ by rw [real_inner_self_eq_norm_sq, add_comm]
      rw [heq] at hin
      refine hin.congr_deriv ?_
      rw [real_inner_comm]
      ring
    have hexp : HasDerivAt (fun s ↦ Real.exp (-2 * A * s))
        ((-2 * A) * Real.exp (-2 * A * τ)) τ := by
      simpa [mul_comm] using ((hasDerivAt_id τ).const_mul (-2 * A)).exp
    refine (hexp.hasDerivWithinAt.mul hsq).congr_deriv ?_
    ring
  have hw_anti : AntitoneOn w (Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hw_cont hw_deriv fun τ hτ ↦ by
      have hτ' : τ ∈ Icc 0 T := interior_subset hτ
      have hgr := hgrow τ hτ' (γ τ)
      have hle : A * ‖γ τ - c‖ ^ 2 + B ≤ A * (‖γ τ - c‖ ^ 2 + B) := by nlinarith
      refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
      linarith
  have hle0 : w t ≤ w 0 := hw_anti ⟨le_rfl, hT⟩ ht ht.1
  have hre : ‖γ t - c‖ ^ 2 + B ≤ Real.exp (2 * A * t) * (‖γ 0 - c‖ ^ 2 + B) := by
    have h1 := mul_le_mul_of_nonneg_left hle0 (Real.exp_pos (2 * A * t)).le
    have hexp1 : Real.exp (2 * A * t) * Real.exp (-2 * A * t) = 1 := by
      rw [← Real.exp_add, show 2 * A * t + -2 * A * t = 0 by ring, Real.exp_zero]
    have hwt : Real.exp (2 * A * t) * w t = ‖γ t - c‖ ^ 2 + B := by
      dsimp [w]
      rw [← mul_assoc, hexp1, one_mul]
    have hw0 : Real.exp (2 * A * t) * w 0 = Real.exp (2 * A * t) * (‖γ 0 - c‖ ^ 2 + B) := by
      simp [w]
    linarith
  have hmono : Real.exp (2 * A * t) ≤ Real.exp (2 * A * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by positivity))
  have hprod : Real.exp (2 * A * t) * (‖γ 0 - c‖ ^ 2 + B) ≤
      Real.exp (2 * A * T) * (‖γ 0 - c‖ ^ 2 + B) :=
    mul_le_mul_of_nonneg_right hmono (by positivity)
  linarith

private noncomputable def cutField {n : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n)) (R : ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  radialCutoff c R x • f t x

private lemma cutField_properties {n : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (c : EuclideanSpace ℝ (Fin n))
    {T R : ℝ} (_hT : 0 ≤ T) (_hR : 0 ≤ R) :
    ContinuousOn (Function.uncurry (cutField f c R)) (Icc 0 T ×ˢ univ) ∧
      ∃ K : ℝ, ∀ t ∈ Icc 0 T, ∀ x y,
        ‖cutField f c R t x - cutField f c R t y‖ ≤ K * ‖x - y‖ := by
  have hcont : ContinuousOn (Function.uncurry (cutField f c R)) (Icc 0 T ×ˢ univ) := by
    have heq : Function.uncurry (cutField f c R) =
        fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ radialCutoff c R p.2 • Function.uncurry f p := rfl
    rw [heq]
    exact (((continuous_radialCutoff c R).comp continuous_snd).smul hf.continuous).continuousOn
  refine ⟨hcont, ?_⟩
  let S : Set (ℝ × EuclideanSpace ℝ (Fin n)) := Icc 0 T ×ˢ Metric.closedBall c (R + 1)
  have hS : IsCompact S := isCompact_Icc.prod (isCompact_closedBall c (R + 1))
  obtain ⟨M₀, hM₀⟩ := hS.exists_bound_of_continuousOn hf.continuous.norm.continuousOn
  let M : ℝ := max M₀ 0
  have hM : ∀ t ∈ Icc 0 T, ∀ x ∈ Metric.closedBall c (R + 1), ‖f t x‖ ≤ M := fun t ht x hx ↦ by
    have hb : ‖‖Function.uncurry f (t, x)‖‖ ≤ M₀ := hM₀ (t, x) ⟨ht, hx⟩
    rw [Real.norm_of_nonneg (norm_nonneg _)] at hb
    exact hb.trans (le_max_left M₀ 0)
  have hdf : Continuous (fderiv ℝ (Function.uncurry f)) := hf.continuous_fderiv one_ne_zero
  obtain ⟨Lf₀, hLf₀⟩ := hS.exists_bound_of_continuousOn hdf.norm.continuousOn
  let Lf : ℝ := max Lf₀ 0
  have hLf_nn : 0 ≤ Lf := le_max_right Lf₀ 0
  have hflip : ∀ t ∈ Icc 0 T, ∀ x ∈ Metric.closedBall c (R + 1),
      ∀ y ∈ Metric.closedBall c (R + 1), ‖f t x - f t y‖ ≤ Lf * ‖x - y‖ := by
    intro t ht x hx y hy
    have hdf_t : ∀ z, HasFDerivAt (f t)
        ((fderiv ℝ (Function.uncurry f) (t, z)).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))) z := fun z ↦ by
      have h1 : HasFDerivAt (Function.uncurry f) (fderiv ℝ (Function.uncurry f) (t, z)) (t, z) :=
        ((hf.differentiable one_ne_zero) (t, z)).hasFDerivAt
      have h2 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ (t, w))
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n))) z :=
        (hasFDerivAt_const t z).prodMk (hasFDerivAt_id z)
      exact h1.comp z h2
    exact (convex_closedBall c (R + 1)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hdf_t z).differentiableAt)
      (fun z hz ↦ by
        rw [(hdf_t z).fderiv]
        have hb : ‖‖fderiv ℝ (Function.uncurry f) (t, z)‖‖ ≤ Lf₀ := hLf₀ (t, z) ⟨ht, hz⟩
        rw [Real.norm_of_nonneg (norm_nonneg _)] at hb
        calc ‖(fderiv ℝ (Function.uncurry f) (t, z)).comp
                (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖
            ≤ ‖fderiv ℝ (Function.uncurry f) (t, z)‖ *
                ‖ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n))‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ Lf * 1 := mul_le_mul (hb.trans (le_max_left Lf₀ 0))
              (ContinuousLinearMap.norm_inr_le_one ℝ ℝ (EuclideanSpace ℝ (Fin n)))
              (norm_nonneg _) hLf_nn
          _ = Lf := mul_one _)
      hy hx
  obtain ⟨Lχ, hLχ_nn, hLχ⟩ := lipschitz_radialCutoff c R
  refine ⟨Lχ * M + Lf, fun t ht x y ↦ ?_⟩
  by_cases hx : x ∈ Metric.closedBall c (R + 1)
  · by_cases hy : y ∈ Metric.closedBall c (R + 1)
    · have hsplit : cutField f c R t x - cutField f c R t y =
          (radialCutoff c R x - radialCutoff c R y) • f t x +
            radialCutoff c R y • (f t x - f t y) := by
        simp only [cutField, sub_smul, smul_sub]
        abel
      rw [hsplit]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (radialCutoff_nonneg c R y)]
      have h1 : |radialCutoff c R x - radialCutoff c R y| * ‖f t x‖ ≤ (Lχ * M) * ‖x - y‖ := by
        calc |radialCutoff c R x - radialCutoff c R y| * ‖f t x‖
            ≤ (Lχ * ‖x - y‖) * M :=
              mul_le_mul (hLχ x y) (hM t ht x hx) (norm_nonneg _) (by positivity)
          _ = (Lχ * M) * ‖x - y‖ := by ring
      have h2 : radialCutoff c R y * ‖f t x - f t y‖ ≤ Lf * ‖x - y‖ := by
        calc radialCutoff c R y * ‖f t x - f t y‖
            ≤ 1 * (Lf * ‖x - y‖) := mul_le_mul (radialCutoff_le_one c R y) (hflip t ht x hx y hy)
              (norm_nonneg _) zero_le_one
          _ = Lf * ‖x - y‖ := one_mul _
      linarith
    · have hy_out : R + 1 ≤ ‖y - c‖ := by
        rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hy
        exact hy.le
      rw [show cutField f c R t y = 0 by rw [cutField, radialCutoff_eq_zero hy_out, zero_smul],
        sub_zero, cutField, norm_smul, Real.norm_eq_abs]
      have hcut : |radialCutoff c R x| = |radialCutoff c R x - radialCutoff c R y| := by
        rw [radialCutoff_eq_zero hy_out, sub_zero]
      rw [hcut]
      calc |radialCutoff c R x - radialCutoff c R y| * ‖f t x‖
          ≤ (Lχ * ‖x - y‖) * M :=
            mul_le_mul (hLχ x y) (hM t ht x hx) (norm_nonneg _) (by positivity)
        _ = (Lχ * M) * ‖x - y‖ := by ring
        _ ≤ (Lχ * M + Lf) * ‖x - y‖ := by
          gcongr
          linarith
  · have hx_out : R + 1 ≤ ‖x - c‖ := by
      rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx
      exact hx.le
    by_cases hy : y ∈ Metric.closedBall c (R + 1)
    · rw [show cutField f c R t x = 0 by rw [cutField, radialCutoff_eq_zero hx_out, zero_smul],
        zero_sub, norm_neg, cutField, norm_smul, Real.norm_eq_abs]
      have hcut : |radialCutoff c R y| = |radialCutoff c R x - radialCutoff c R y| := by
        rw [radialCutoff_eq_zero hx_out, zero_sub, abs_neg]
      rw [hcut]
      calc |radialCutoff c R x - radialCutoff c R y| * ‖f t y‖
          ≤ (Lχ * ‖x - y‖) * M :=
            mul_le_mul (hLχ x y) (hM t ht y hy) (norm_nonneg _) (by positivity)
        _ = (Lχ * M) * ‖x - y‖ := by ring
        _ ≤ (Lχ * M + Lf) * ‖x - y‖ := by
          gcongr
          linarith
    · have hy_out : R + 1 ≤ ‖y - c‖ := by
        rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hy
        exact hy.le
      rw [cutField, radialCutoff_eq_zero hx_out, zero_smul, cutField, radialCutoff_eq_zero hy_out,
        zero_smul, sub_self, norm_zero]
      positivity

private noncomputable def apriorRadius {n : ℕ}
    (c x₀ : EuclideanSpace ℝ (Fin n)) (A B T : ℝ) : ℝ :=
  Real.sqrt (Real.exp (2 * (max A 0 + 1) * T) * (‖x₀ - c‖ ^ 2 + (max B 0 + 1))) + 1

private lemma apriorRadius_nonneg {n : ℕ} (c x₀ : EuclideanSpace ℝ (Fin n)) (A B T : ℝ) :
    0 ≤ apriorRadius c x₀ A B T := by
  dsimp [apriorRadius]
  positivity

private lemma cutField_inner_bound {n : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n)} {A B T R : ℝ}
    (hgrow : ∀ t ≥ 0, ∀ x, ⟪x - c, f t x⟫_ℝ ≤ A * ‖x - c‖ ^ 2 + B)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪x - c, cutField f c R t x⟫_ℝ ≤ (max A 0 + 1) * ‖x - c‖ ^ 2 + (max B 0 + 1) := by
  rw [cutField, real_inner_smul_right]
  have h1 := hgrow t ht.1 x
  have h2 : A * ‖x - c‖ ^ 2 + B ≤ (max A 0 + 1) * ‖x - c‖ ^ 2 + (max B 0 + 1) := by
    have hsq : 0 ≤ ‖x - c‖ ^ 2 := sq_nonneg _
    nlinarith [le_max_left A 0, le_max_left B 0]
  have h3 : 0 ≤ (max A 0 + 1) * ‖x - c‖ ^ 2 + (max B 0 + 1) := by
    have hA : 0 ≤ max A 0 + 1 := by positivity
    have hB : 0 ≤ max B 0 + 1 := by positivity
    positivity
  calc radialCutoff c R x * ⟪x - c, f t x⟫_ℝ
      ≤ radialCutoff c R x * ((max A 0 + 1) * ‖x - c‖ ^ 2 + (max B 0 + 1)) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (radialCutoff_nonneg c R x)
    _ ≤ 1 * ((max A 0 + 1) * ‖x - c‖ ^ 2 + (max B 0 + 1)) :=
        mul_le_mul_of_nonneg_right (radialCutoff_le_one c R x) h3
    _ = _ := one_mul _

private noncomputable def horizonSol {n : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c x₀ : EuclideanSpace ℝ (Fin n)) (A B : ℝ) (k : ℕ) :
    ℝ → EuclideanSpace ℝ (Fin n) :=
  ODE.nonautFlow (cutField f c (apriorRadius c x₀ A B k)) 0 k 0 x₀

private lemma horizonSol_norm_le {n : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) {c : EuclideanSpace ℝ (Fin n)} {A B : ℝ}
    (hgrow : ∀ t ≥ 0, ∀ x, ⟪x - c, f t x⟫_ℝ ≤ A * ‖x - c‖ ^ 2 + B)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) k) :
    ‖horizonSol f c x₀ A B k t - c‖ ≤ apriorRadius c x₀ A B k := by
  let R := apriorRadius c x₀ A B k
  obtain ⟨hcont, K, hK⟩ :=
    cutField_properties hf c (Nat.cast_nonneg k) (apriorRadius_nonneg c x₀ A B k)
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) (k : ℝ) := ⟨le_rfl, Nat.cast_nonneg k⟩
  have hsol_cont : ContinuousOn (horizonSol f c x₀ A B k) (Icc 0 k) :=
    ODE.continuousOn_nonautFlow h0mem hcont hK x₀
  have hsol_0 : horizonSol f c x₀ A B k 0 = x₀ := ODE.nonautFlow_init _ h0mem x₀
  have hsol_deriv : ∀ τ ∈ Icc (0 : ℝ) (k : ℝ),
      HasDerivWithinAt (horizonSol f c x₀ A B k)
        (cutField f c R τ (horizonSol f c x₀ A B k τ)) (Icc 0 k) τ := fun τ hτ ↦
    ODE.hasDerivWithinAt_nonautFlow h0mem hcont hK x₀ hτ
  have hA1 : 1 ≤ max A 0 + 1 := le_add_of_nonneg_left (le_max_right A 0)
  have hBpos : 0 < max B 0 + 1 := by positivity
  have hsq := inner_norm_sq_bound_on_Icc (Nat.cast_nonneg k) hA1 hBpos
    (fun τ hτ x ↦ cutField_inner_bound hgrow hτ x) hsol_cont hsol_deriv ht
  rw [hsol_0] at hsq
  set M : ℝ := Real.exp (2 * (max A 0 + 1) * k) * (‖x₀ - c‖ ^ 2 + (max B 0 + 1))
  have hM_nn : 0 ≤ M := by positivity
  have hle : ‖horizonSol f c x₀ A B k t - c‖ ≤ Real.sqrt M :=
    (Real.le_sqrt_of_sq_le hsq)
  exact hle.trans (by dsimp [apriorRadius, M]; linarith)

private lemma horizonSol_isODESolOn {n : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) {c : EuclideanSpace ℝ (Fin n)} {A B : ℝ}
    (hgrow : ∀ t ≥ 0, ∀ x, ⟪x - c, f t x⟫_ℝ ≤ A * ‖x - c‖ ^ 2 + B)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ContinuousOn (horizonSol f c x₀ A B k) (Icc 0 k) ∧
      horizonSol f c x₀ A B k 0 = x₀ ∧
      ∀ t ∈ Icc (0 : ℝ) k,
        HasDerivWithinAt (horizonSol f c x₀ A B k)
          (f t (horizonSol f c x₀ A B k t)) (Icc 0 k) t := by
  let R := apriorRadius c x₀ A B k
  obtain ⟨hcont, K, hK⟩ :=
    cutField_properties hf c (Nat.cast_nonneg k) (apriorRadius_nonneg c x₀ A B k)
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) (k : ℝ) := ⟨le_rfl, Nat.cast_nonneg k⟩
  refine ⟨ODE.continuousOn_nonautFlow h0mem hcont hK x₀, ODE.nonautFlow_init _ h0mem x₀,
    fun t ht ↦ ?_⟩
  have hcut := ODE.hasDerivWithinAt_nonautFlow h0mem hcont hK x₀ ht
  change HasDerivWithinAt (horizonSol f c x₀ A B k)
    (cutField f c R t (horizonSol f c x₀ A B k t)) (Icc 0 k) t at hcut
  have hnorm := horizonSol_norm_le hf hgrow x₀ k ht
  rwa [cutField, radialCutoff_eq_one hnorm, one_smul] at hcut

private lemma eqOn_horizonSol_of_isODESolution {n : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) {c : EuclideanSpace ℝ (Fin n)} {A B : ℝ}
    (hgrow : ∀ t ≥ 0, ∀ x, ⟪x - c, f t x⟫_ℝ ≤ A * ‖x - c‖ ^ 2 + B)
    {x₀ : EuclideanSpace ℝ (Fin n)} {η : ℝ → EuclideanSpace ℝ (Fin n)}
    (hη : IsODESolution f x₀ η) (k : ℕ) :
    EqOn η (horizonSol f c x₀ A B k) (Icc 0 k) := by
  let R := apriorRadius c x₀ A B k
  obtain ⟨hcont, K, hK⟩ :=
    cutField_properties hf c (Nat.cast_nonneg k) (apriorRadius_nonneg c x₀ A B k)
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) (k : ℝ) := ⟨le_rfl, Nat.cast_nonneg k⟩
  have hA1 : 1 ≤ max A 0 + 1 := le_add_of_nonneg_left (le_max_right A 0)
  have hBpos : 0 < max B 0 + 1 := by positivity
  have hη_cont : ContinuousOn η (Icc 0 k) := hη.continuousOn.mono Icc_subset_Ici_self
  have hη_deriv : ∀ t ∈ Icc (0 : ℝ) k, HasDerivWithinAt η (f t (η t)) (Icc 0 k) t :=
    fun t ht ↦ hη.hasDerivWithinAt_Icc k ht
  have hη_bound : ∀ t ∈ Icc (0 : ℝ) k, ‖η t - c‖ ≤ R := fun t ht ↦ by
    have hsq := inner_norm_sq_bound_on_Icc (Nat.cast_nonneg k) hA1 hBpos
      (fun τ hτ x ↦ (hgrow τ hτ.1 x).trans (by
        have hsq' : 0 ≤ ‖x - c‖ ^ 2 := sq_nonneg _
        nlinarith [le_max_left A 0, le_max_left B 0]))
      hη_cont hη_deriv ht
    rw [hη.apply_zero] at hsq
    exact (Real.le_sqrt_of_sq_le hsq).trans (by dsimp [R, apriorRadius]; linarith)
  refine ODE.eq_nonautFlow_of_hasDerivWithinAt h0mem hcont hK hη_cont hη.apply_zero
    fun t ht ↦ ?_
  have hd := hη_deriv t ht
  rwa [show f t (η t) = cutField f c R t (η t) from by
    rw [cutField, radialCutoff_eq_one (hη_bound t ht), one_smul]] at hd

private lemma horizonSol_agree {n : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) {c : EuclideanSpace ℝ (Fin n)} {A B : ℝ}
    (hgrow : ∀ t ≥ 0, ∀ x, ⟪x - c, f t x⟫_ℝ ≤ A * ‖x - c‖ ^ 2 + B)
    (x₀ : EuclideanSpace ℝ (Fin n)) {j k : ℕ} (hjk : j ≤ k) :
    EqOn (horizonSol f c x₀ A B k) (horizonSol f c x₀ A B j) (Icc 0 j) := by
  obtain ⟨hk_cont, hk_0, hk_deriv⟩ := horizonSol_isODESolOn hf hgrow x₀ k
  let Rj := apriorRadius c x₀ A B j
  obtain ⟨hcontj, Kj, hKj⟩ :=
    cutField_properties hf c (Nat.cast_nonneg j) (apriorRadius_nonneg c x₀ A B j)
  have h0memj : (0 : ℝ) ∈ Icc (0 : ℝ) (j : ℝ) := ⟨le_rfl, Nat.cast_nonneg j⟩
  have hsub : Icc (0 : ℝ) j ⊆ Icc (0 : ℝ) k := Icc_subset_Icc_right (Nat.cast_le.mpr hjk)
  have hA1 : 1 ≤ max A 0 + 1 := le_add_of_nonneg_left (le_max_right A 0)
  have hBpos : 0 < max B 0 + 1 := by positivity
  have hk_bound : ∀ t ∈ Icc (0 : ℝ) j, ‖horizonSol f c x₀ A B k t - c‖ ≤ Rj := fun t ht ↦ by
    have hsq := inner_norm_sq_bound_on_Icc (Nat.cast_nonneg j) hA1 hBpos
      (fun τ hτ x ↦ (hgrow τ hτ.1 x).trans (by
        have hsq' : 0 ≤ ‖x - c‖ ^ 2 := sq_nonneg _
        nlinarith [le_max_left A 0, le_max_left B 0]))
      (hk_cont.mono hsub) (fun τ hτ ↦ (hk_deriv τ (hsub hτ)).mono hsub) ht
    rw [hk_0] at hsq
    exact (Real.le_sqrt_of_sq_le hsq).trans (by dsimp [Rj, apriorRadius]; linarith)
  refine ODE.eq_nonautFlow_of_hasDerivWithinAt h0memj hcontj hKj (hk_cont.mono hsub) hk_0
    fun t ht ↦ ?_
  have hd := (hk_deriv t (hsub ht)).mono hsub
  rwa [show f t (horizonSol f c x₀ A B k t) = cutField f c Rj t (horizonSol f c x₀ A B k t) from by
    rw [cutField, radialCutoff_eq_one (hk_bound t ht), one_smul]] at hd

/-- **Global forward ODE existence and uniqueness criterion**: every `C¹` vector field `f`
satisfying a one-sided quadratic inner-product growth bound `⟪x - c, f t x⟫_ℝ ≤ A ‖x - c‖² + B`
for all `t ≥ 0` and `x ∈ ℝ^n` admits unique global forward ODE solutions on `[0, ∞)`. -/
theorem isUniqueForwardODE_of_contDiff_inner_le
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (c : EuclideanSpace ℝ (Fin n)) (A B : ℝ)
    (hgrow : ∀ t ≥ 0, ∀ x, ⟪x - c, f t x⟫_ℝ ≤ A * ‖x - c‖ ^ 2 + B) :
    IsUniqueForwardODE f := by
  intro x₀
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ horizonSol f c x₀ A B (Nat.floor t + 1) t
  have hagree : ∀ (k : ℕ) {t : ℝ}, 0 ≤ t → t < k →
      γ t = horizonSol f c x₀ A B k t := by
    intro k t ht0 htk
    have hlt : Nat.floor t + 1 ≤ k := Nat.succ_le_of_lt ((Nat.floor_lt ht0).mpr htk)
    have ht_mem : t ∈ Icc (0 : ℝ) (Nat.floor t + 1 : ℕ) :=
      ⟨ht0, by push_cast; exact (Nat.lt_floor_add_one t).le⟩
    exact (horizonSol_agree hf hgrow x₀ hlt ht_mem).symm
  have hev : ∀ {t : ℝ}, 0 ≤ t →
      γ =ᶠ[𝓝[Ici 0] t] horizonSol f c x₀ A B (Nat.floor t + 1) := by
    intro t ht
    let k : ℕ := Nat.floor t + 1
    have hkt : t < (k : ℝ) := by push_cast [k]; exact Nat.lt_floor_add_one t
    have hmem : Ico (0 : ℝ) k ∈ 𝓝[Ici 0] t := by
      have hsub : Ici (0 : ℝ) ∩ Iio (k : ℝ) ⊆ Ico (0 : ℝ) k := fun s hs ↦ ⟨hs.1, hs.2⟩
      exact mem_of_superset
        (inter_mem_nhdsWithin (Ici 0) (isOpen_Iio.mem_nhds (mem_Iio.mpr hkt))) hsub
    exact eventually_of_mem hmem fun s hs ↦ hagree k hs.1 hs.2
  have hγ_sol : IsODESolution f x₀ γ := by
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      let k : ℕ := Nat.floor t + 1
      have hkt : t < (k : ℝ) := by push_cast [k]; exact Nat.lt_floor_add_one t
      have hnhds_eq : 𝓝[Ico (0 : ℝ) k] t = 𝓝[Ici 0] t := by
        rw [show Ico (0 : ℝ) k = Ici 0 ∩ Iio (k : ℝ) from rfl]
        exact nhdsWithin_inter_of_mem'
          (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (mem_Iio.mpr hkt)))
      have hcont_k := (horizonSol_isODESolOn hf hgrow x₀ k).1 t ⟨ht, hkt.le⟩
      have hcont_ico : ContinuousWithinAt (horizonSol f c x₀ A B k) (Ici 0) t := by
        have h1 := hcont_k.mono (Ico_subset_Icc_self : Ico (0 : ℝ) k ⊆ Icc 0 k)
        change ContinuousWithinAt (horizonSol f c x₀ A B k) (Ico (0 : ℝ) k) t at h1
        rwa [ContinuousWithinAt, hnhds_eq] at h1
      exact hcont_ico.congr_of_eventuallyEq (hev ht) (hagree k ht hkt)
    · have h0 := (horizonSol_isODESolOn hf hgrow x₀ 1).2.1
      simpa [γ] using h0
    · intro t ht
      let k : ℕ := Nat.floor t + 1
      have hkt : t < (k : ℝ) := by push_cast [k]; exact Nat.lt_floor_add_one t
      have hnhds_eq : 𝓝[Ico (0 : ℝ) k] t = 𝓝[Ici 0] t := by
        rw [show Ico (0 : ℝ) k = Ici 0 ∩ Iio (k : ℝ) from rfl]
        exact nhdsWithin_inter_of_mem'
          (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (mem_Iio.mpr hkt)))
      have hderiv_k := (horizonSol_isODESolOn hf hgrow x₀ k).2.2 t ⟨ht, hkt.le⟩
      have hderiv_ici : HasDerivWithinAt (horizonSol f c x₀ A B k)
          (f t (horizonSol f c x₀ A B k t)) (Ici 0) t := by
        change HasFDerivWithinAt _ _ (Ici 0) t
        rw [HasFDerivWithinAt, ← hnhds_eq]
        exact hderiv_k.mono Ico_subset_Icc_self
      rw [hagree k ht hkt]
      exact hderiv_ici.congr_of_eventuallyEq (hev ht) (hagree k ht hkt)
  refine ⟨γ, hγ_sol, fun η hη t ht ↦ ?_⟩
  let k : ℕ := Nat.floor t + 1
  have hkt : t < (k : ℝ) := by push_cast [k]; exact Nat.lt_floor_add_one t
  exact (eqOn_horizonSol_of_isODESolution hf hgrow hη k ⟨ht, hkt.le⟩).trans
    (hagree k ht hkt).symm

end GlobalODEWellPosedness

section Examples

private lemma integrable_dirac_sum {n k : ℕ} (w : Fin k → ℝ≥0)
    (pts : Fin k → EuclideanSpace ℝ (Fin n)) (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    Integrable φ (∑ i : Fin k, w i • Measure.dirac (pts i)) := by
  refine integrable_finsetSum_measure.mpr fun i _ ↦ ?_
  exact (integrable_dirac (by simp)).smul_measure_nnreal

private lemma integral_dirac_sum {n k : ℕ} (w : Fin k → ℝ≥0)
    (pts : Fin k → EuclideanSpace ℝ (Fin n)) (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ x, φ x ∂(∑ i : Fin k, w i • Measure.dirac (pts i)) =
      ∑ i : Fin k, (w i : ℝ) * φ (pts i) := by
  rw [integral_finsetSum_measure fun i _ ↦
    (integrable_dirac (by simp)).smul_measure_nnreal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def, smul_eq_mul]

/-- Literal vector field written in `\label{e:vdp}` (`Sections/04-examples.tex:94-102`),
with first component `x₁` rather than `x₂`. -/
noncomputable def vdpLiteralField (_t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x.ofLp 0, (1 - 9 * x.ofLp 0 ^ 2) * x.ofLp 1 - x.ofLp 0]

/-- Definitional unfolding of `vdpLiteralField`. -/
theorem vdpLiteralField_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    vdpLiteralField t x =
      WithLp.toLp 2 ![x.ofLp 0, (1 - 9 * x.ofLp 0 ^ 2) * x.ofLp 1 - x.ofLp 0] :=
  rfl

/-- Repaired rescaled van der Pol vector field with first component `x₂` so the limit cycle
lies in `[-1, 1]²`. -/
noncomputable def vdpRescaledField (_t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x.ofLp 1, (1 - 9 * x.ofLp 0 ^ 2) * x.ofLp 1 - x.ofLp 0]

/-- Definitional unfolding of `vdpRescaledField`. -/
theorem vdpRescaledField_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    vdpRescaledField t x =
      WithLp.toLp 2 ![x.ofLp 1, (1 - 9 * x.ofLp 0 ^ 2) * x.ofLp 1 - x.ofLp 0] :=
  rfl

private lemma contDiff_euclidean_pi {n : ℕ} {g : ℝ × EuclideanSpace ℝ (Fin n) → Fin n → ℝ}
    (hg : ∀ i : Fin n, ContDiff ℝ 1 (fun p ↦ g p i)) :
    ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (g p)) := by
  let e := (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearEquiv
  change ContDiff ℝ 1 (e.symm ∘ g)
  exact e.symm.contDiff.comp (contDiff_pi.mpr hg)

/-- Global forward ODE well-posedness for the literal ODE `vdpLiteralField`. -/
theorem isUniqueForwardODE_vdpLiteralField : IsUniqueForwardODE vdpLiteralField := by
  refine isUniqueForwardODE_of_contDiff_inner_le ?_ 0 (3 / 2) 0 fun _ _ x ↦ ?_
  · refine contDiff_euclidean_pi fun i ↦ ?_
    have hc0 : ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2.ofLp 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd
    have hc1 : ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2.ofLp 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd
    fin_cases i
    · exact hc0
    · exact ((contDiff_const.sub (contDiff_const.mul (hc0.pow 2))).mul hc1).sub hc0
  · rw [sub_zero]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [vdpLiteralField, Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial,
      Real.norm_eq_abs, sq_abs, add_zero]
    have h1 : 0 ≤ (x.ofLp 0 + x.ofLp 1) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (x.ofLp 0 * x.ofLp 1) ^ 2 := sq_nonneg _
    nlinarith

/-- Global forward ODE well-posedness for the repaired rescaled van der Pol field. -/
theorem isUniqueForwardODE_vdpRescaledField : IsUniqueForwardODE vdpRescaledField := by
  refine isUniqueForwardODE_of_contDiff_inner_le ?_ 0 1 0 fun _ _ x ↦ ?_
  · refine contDiff_euclidean_pi fun i ↦ ?_
    have hc0 : ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2.ofLp 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd
    have hc1 : ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2.ofLp 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd
    fin_cases i
    · exact hc1
    · exact ((contDiff_const.sub (contDiff_const.mul (hc0.pow 2))).mul hc1).sub hc0
  · rw [sub_zero, one_mul, add_zero]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [vdpRescaledField, Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial,
      Real.norm_eq_abs, sq_abs]
    have h1 : 0 ≤ (x.ofLp 0 * x.ofLp 1) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ x.ofLp 0 ^ 2 := sq_nonneg _
    nlinarith

private lemma exp_neg_eq_const_of_deriv_eq_self {γ₁ : ℝ → ℝ}
    (hcont : ContinuousOn γ₁ (Ici 0))
    (hderiv : ∀ t ∈ Ici 0, HasDerivWithinAt γ₁ (γ₁ t) (Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    γ₁ t = γ₁ 0 * Real.exp t := by
  let w : ℝ → ℝ := fun τ ↦ Real.exp (-τ) * γ₁ τ
  have hw_cont : ContinuousOn w (Ici 0) :=
    (Real.continuous_exp.comp continuous_neg).continuousOn.mul hcont
  have hw_deriv : ∀ τ ∈ interior (Ici 0), HasDerivWithinAt w 0 (interior (Ici 0)) τ := by
    intro τ hτ
    have hexp : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-τ)) τ := by
      simpa using (hasDerivAt_neg τ).exp
    have hmul := hexp.hasDerivWithinAt.mono interior_subset |>.mul
      ((hderiv τ (interior_subset hτ)).mono interior_subset)
    refine hmul.congr_deriv ?_
    ring
  have hanti : AntitoneOn w (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hw_cont hw_deriv fun _ _ ↦ le_rfl
  have hmono : MonotoneOn w (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hw_cont hw_deriv fun _ _ ↦ le_rfl
  have hw_eq : w t = w 0 := le_antisymm (hanti (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht)
    (hmono (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht)
  have hpos : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hcalc : Real.exp t * w t = γ₁ t := by
    dsimp [w]
    rw [← mul_assoc, hpos, one_mul]
  rw [← hcalc, hw_eq]
  simp [w, mul_comm]

/-- Closed-form first coordinate of trajectories of `vdpLiteralField`:
`x₁(t; x₀) = x₀₁ eᵗ` for all `t ≥ 0`. -/
theorem vdpLiteralField_first_coord (x₀ : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : 0 ≤ t) :
    (odeFlow vdpLiteralField x₀ t).ofLp 0 = x₀.ofLp 0 * Real.exp t := by
  obtain ⟨γ, hγ, _⟩ := isUniqueForwardODE_vdpLiteralField x₀
  have hsol := isODESolution_odeFlow ⟨γ, hγ⟩
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  have hcont : ContinuousOn (fun s ↦ (odeFlow vdpLiteralField x₀ s).ofLp 0) (Ici 0) :=
    p0.continuous.comp_continuousOn hsol.continuousOn
  have hderiv : ∀ s ∈ Ici 0, HasDerivWithinAt (fun τ ↦ (odeFlow vdpLiteralField x₀ τ).ofLp 0)
      ((odeFlow vdpLiteralField x₀ s).ofLp 0) (Ici 0) s := fun s hs ↦ by
    have hd := p0.hasFDerivAt.comp_hasDerivWithinAt s (hsol.hasDerivWithinAt hs)
    convert hd using 1
    · rfl
    · simp [p0, vdpLiteralField]
  have heq := exp_neg_eq_const_of_deriv_eq_self hcont hderiv ht
  simpa [odeFlow_zero] using heq

/-- Disproof of the `[-1, 1]²` limit-cycle / invariance claim for `\label{e:vdp}`
(`Sections/04-examples.tex:94-104`): the initial point `(1, 0) ∈ [-1, 1]²` exits `[-1, 1]²` at
`t = 1`. -/
theorem vdpLiteralField_escapes_unit_box :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    (∀ i : Fin 2, x₀.ofLp i ∈ Icc (-1 : ℝ) 1) ∧
      1 < (odeFlow vdpLiteralField x₀ 1).ofLp 0 := by
  intro x₀
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> norm_num [x₀]
  · rw [vdpLiteralField_first_coord x₀ zero_le_one]
    have hx : x₀.ofLp 0 = 1 := rfl
    rw [hx, one_mul]
    linarith [Real.add_one_lt_exp (one_ne_zero)]

/-- Disproof of any nontrivial periodic orbit for `\label{e:vdp}`: every forward periodic state
`x₀` with period `T > 0` must be `0`. -/
theorem vdpLiteralField_no_nontrivial_periodic {x₀ : EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    (hT : 0 < T) (hper : odeFlow vdpLiteralField x₀ T = x₀) : x₀ = 0 := by
  have h1 : (odeFlow vdpLiteralField x₀ T).ofLp 0 = x₀.ofLp 0 := congrArg (fun z ↦ z.ofLp 0) hper
  rw [vdpLiteralField_first_coord x₀ hT.le] at h1
  have hexp : 1 < Real.exp T := Real.one_lt_exp_iff.mpr hT
  have hx0 : x₀.ofLp 0 = 0 := by nlinarith
  obtain ⟨γ, hγ, _⟩ := isUniqueForwardODE_vdpLiteralField x₀
  have hsol := isODESolution_odeFlow ⟨γ, hγ⟩
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 1
  have hcont1 : ContinuousOn (fun s ↦ (odeFlow vdpLiteralField x₀ s).ofLp 1) (Ici 0) :=
    p1.continuous.comp_continuousOn hsol.continuousOn
  have hderiv1 : ∀ s ∈ Ici 0, HasDerivWithinAt (fun τ ↦ (odeFlow vdpLiteralField x₀ τ).ofLp 1)
      ((odeFlow vdpLiteralField x₀ s).ofLp 1) (Ici 0) s := fun s hs ↦ by
    have hd := p1.hasFDerivAt.comp_hasDerivWithinAt s (hsol.hasDerivWithinAt hs)
    have h0s : (odeFlow vdpLiteralField x₀ s).ofLp 0 = 0 := by
      rw [vdpLiteralField_first_coord x₀ hs, hx0, zero_mul]
    convert hd using 1
    · rfl
    · simp [p1, vdpLiteralField, h0s]
  have h2 : (odeFlow vdpLiteralField x₀ T).ofLp 1 = x₀.ofLp 1 * Real.exp T := by
    simpa [odeFlow_zero] using exp_neg_eq_const_of_deriv_eq_self hcont1 hderiv1 hT.le
  have h2' : (odeFlow vdpLiteralField x₀ T).ofLp 1 = x₀.ofLp 1 := congrArg (fun z ↦ z.ofLp 1) hper
  have hx1 : x₀.ofLp 1 = 0 := by nlinarith
  ext i
  fin_cases i <;> assumption

/-- Moment vector `h(x) = (x₁, x₂, x₁², x₁ x₂, x₂²)` for `\label{e:vdp-data}`
(`Sections/04-examples.tex:115`). -/
noncomputable def vdpMoments (x : EuclideanSpace ℝ (Fin 2)) : Fin 5 → ℝ :=
  ![x.ofLp 0, x.ofLp 1, x.ofLp 0 ^ 2, x.ofLp 0 * x.ofLp 1, x.ofLp 1 ^ 2]

/-- Definitional unfolding of `vdpMoments`. -/
theorem vdpMoments_def (x : EuclideanSpace ℝ (Fin 2)) :
    vdpMoments x = ![x.ofLp 0, x.ofLp 1, x.ofLp 0 ^ 2, x.ofLp 0 * x.ofLp 1, x.ofLp 1 ^ 2] :=
  rfl

/-- Target moment vector `c` matching `\label{e:vdp-data}` (`Sections/04-examples.tex:105-115`). -/
noncomputable def vdpTargetMoments : Fin 5 → ℝ :=
  ![0.1, 0.2, 0.1 ^ 2 + 0.03 ^ 2, 0.1 * 0.2, 0.2 ^ 2 + 0.05 ^ 2]

/-- Definitional unfolding of `vdpTargetMoments`. -/
theorem vdpTargetMoments_def :
    vdpTargetMoments = ![0.1, 0.2, 0.1 ^ 2 + 0.03 ^ 2, 0.1 * 0.2, 0.2 ^ 2 + 0.05 ^ 2] :=
  rfl

private noncomputable def vdpPts : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0.07, 0.15], WithLp.toLp 2 ![0.07, 0.25],
    WithLp.toLp 2 ![0.13, 0.15], WithLp.toLp 2 ![0.13, 0.25]]

private noncomputable def vdpWeights : Fin 4 → ℝ≥0 := fun _ ↦ (1 / 4 : ℝ≥0)

/-- Concrete 4-point probability measure with mean `(0.1, 0.2)` and covariance
`diag(0.03², 0.05²)` from `\label{e:vdp-data}`. -/
noncomputable def vdpTestMeasure : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) :=
  ⟨∑ i : Fin 4, (1 / 4 : ℝ≥0) • Measure.dirac
      (![WithLp.toLp 2 ![0.07, 0.15], WithLp.toLp 2 ![0.07, 0.25],
        WithLp.toLp 2 ![0.13, 0.15], WithLp.toLp 2 ![0.13, 0.25]] i),
    ⟨by
      simp only [Fin.sum_univ_four, add_apply, Measure.coe_nnreal_smul_apply,
        measure_univ, mul_one]
      have h4 : (1 / 4 : ℝ≥0) + 1 / 4 + 1 / 4 + 1 / 4 = 1 := by ext; norm_num
      exact_mod_cast h4⟩⟩

/-- `vdpTestMeasure` satisfies the exact moment equalities `\label{e:vdp-data}`. -/
theorem initialMomentsEq_vdpTestMeasure :
    InitialMomentsEq vdpTestMeasure vdpMoments vdpTargetMoments := by
  refine ⟨fun j ↦ integrable_dirac_sum vdpWeights vdpPts _, fun j ↦ ?_⟩
  change ∫ x, vdpMoments x j ∂(∑ i : Fin 4, vdpWeights i • Measure.dirac (vdpPts i)) =
    vdpTargetMoments j
  rw [integral_dirac_sum]
  fin_cases j <;>
    simp only [Fin.sum_univ_four, vdpWeights, vdpPts, vdpMoments, vdpTargetMoments,
      NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue] <;> norm_num

/-- `vdpTestMeasure` is equality-primal admissible for `vdpLiteralField` and `x₁(T)`. -/
theorem isPrimalEqAdmissible_vdpLiteralField (T : ℝ) :
    IsPrimalEqAdmissible vdpLiteralField Set.univ T (fun x ↦ x.ofLp 0)
      vdpMoments vdpTargetMoments vdpTestMeasure := by
  refine ⟨by simp, initialMomentsEq_vdpTestMeasure, ?_⟩
  exact integrable_dirac_sum vdpWeights vdpPts _

/-- `vdpTestMeasure` is equality-primal admissible for `vdpRescaledField` and `x₁(T)`. -/
theorem isPrimalEqAdmissible_vdpRescaledField (T : ℝ) :
    IsPrimalEqAdmissible vdpRescaledField Set.univ T (fun x ↦ x.ofLp 0)
      vdpMoments vdpTargetMoments vdpTestMeasure := by
  refine ⟨by simp, initialMomentsEq_vdpTestMeasure, ?_⟩
  exact integrable_dirac_sum vdpWeights vdpPts _

/-- Under the literal ODE `\label{e:vdp}`, `E_{vdpTestMeasure}[x₁(T)] = 0.1 eᵀ` for `T ≥ 0`. -/
theorem vdpLiteralField_expectation_first_coord {T : ℝ} (hT : 0 ≤ T) :
    ∫ x₀, (odeFlow vdpLiteralField x₀ T).ofLp 0 ∂(vdpTestMeasure : Measure _) =
      (0.1 : ℝ) * Real.exp T := by
  change ∫ x₀, (odeFlow vdpLiteralField x₀ T).ofLp 0 ∂
      (∑ i : Fin 4, vdpWeights i • Measure.dirac (vdpPts i)) = (0.1 : ℝ) * Real.exp T
  rw [integral_dirac_sum]
  simp_rw [vdpLiteralField_first_coord _ hT]
  simp only [Fin.sum_univ_four, vdpWeights, vdpPts, NNReal.coe_div, NNReal.coe_one,
    NNReal.coe_ofNat, Matrix.cons_val_zero]
  norm_num
  ring

/-- Counterexample refuting the `T = 1` lower bound in `tab:vdp-res` (`0.2857 ≤ E[x₁(1)]`,
`Sections/04-examples.tex:28-32`) under the literal ODE `\label{e:vdp}`. -/
theorem vdpLiteralField_table_T1_lb_refuted :
    ∫ x₀, (odeFlow vdpLiteralField x₀ 1).ofLp 0 ∂(vdpTestMeasure : Measure _) < 0.2857 := by
  rw [vdpLiteralField_expectation_first_coord zero_le_one]
  linarith [Real.exp_one_lt_d9]

/-- Counterexample refuting the `T = 2` upper bound in `tab:vdp-res` (`E[x₁(2)] ≤ 0.2621`,
`Sections/04-examples.tex:37-41`) under the literal ODE `\label{e:vdp}`. -/
theorem vdpLiteralField_table_T2_ub_refuted :
    (0.2621 : ℝ) < ∫ x₀, (odeFlow vdpLiteralField x₀ 2).ofLp 0 ∂(vdpTestMeasure : Measure _) := by
  rw [vdpLiteralField_expectation_first_coord (by norm_num)]
  have hexp1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp2 : (2.7 : ℝ) ^ 2 < Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, ← sq]
    nlinarith
  nlinarith

/-- Lorenz vector field (`\label{e:lorenz}`, `Sections/04-examples.tex:123-135`). -/
noncomputable def lorenzField (_t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![10 * (x.ofLp 1 - x.ofLp 0),
    x.ofLp 0 * (28 - x.ofLp 2) - x.ofLp 1,
    x.ofLp 0 * x.ofLp 1 - (8 / 3 : ℝ) * x.ofLp 2]

/-- Definitional unfolding of `lorenzField`. -/
theorem lorenzField_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    lorenzField t x =
      WithLp.toLp 2 ![10 * (x.ofLp 1 - x.ofLp 0),
        x.ofLp 0 * (28 - x.ofLp 2) - x.ofLp 1,
        x.ofLp 0 * x.ofLp 1 - (8 / 3 : ℝ) * x.ofLp 2] :=
  rfl

/-- Global forward ODE well-posedness for the chaotic Lorenz system via a one-sided quadratic
inner-product bound. -/
theorem isUniqueForwardODE_lorenzField : IsUniqueForwardODE lorenzField := by
  refine isUniqueForwardODE_of_contDiff_inner_le ?_ 0 19 0 fun t _ x ↦ ?_
  · refine contDiff_euclidean_pi fun i ↦ ?_
    have hc0 : ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ p.2.ofLp 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp contDiff_snd
    have hc1 : ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ p.2.ofLp 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp contDiff_snd
    have hc2 : ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ p.2.ofLp 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp contDiff_snd
    fin_cases i
    · exact contDiff_const.mul (hc1.sub hc0)
    · exact (hc0.mul (contDiff_const.sub hc2)).sub hc1
    · exact (hc0.mul hc1).sub (contDiff_const.mul hc2)
  · have hinner : ⟪x - 0, lorenzField t x⟫_ℝ =
        -10 * x.ofLp 0 ^ 2 + 38 * (x.ofLp 0 * x.ofLp 1) - x.ofLp 1 ^ 2 -
          (8 / 3 : ℝ) * x.ofLp 2 ^ 2 := by
      rw [sub_zero, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      simp [lorenzField]
      ring
    have hnorm : ‖x - 0‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 := by
      rw [sub_zero, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hinner, hnorm, add_zero]
    have hx0 : 0 ≤ x.ofLp 0 ^ 2 := sq_nonneg _
    have hx1 : 0 ≤ x.ofLp 1 ^ 2 := sq_nonneg _
    have h01 : 0 ≤ (x.ofLp 0 - x.ofLp 1) ^ 2 := sq_nonneg _
    have hx2 : 0 ≤ x.ofLp 2 ^ 2 := sq_nonneg _
    nlinarith

/-- Moment vector `h(x) = (x₁, x₂, x₃, x₁², x₁x₂, x₁x₃, x₂², x₂x₃, x₃²)` for
`\label{e:lorenz-data}` (`Sections/04-examples.tex:137-149`). -/
noncomputable def lorenzMoments (x : EuclideanSpace ℝ (Fin 3)) : Fin 9 → ℝ :=
  ![x.ofLp 0, x.ofLp 1, x.ofLp 2,
    x.ofLp 0 ^ 2, x.ofLp 0 * x.ofLp 1, x.ofLp 0 * x.ofLp 2,
    x.ofLp 1 ^ 2, x.ofLp 1 * x.ofLp 2, x.ofLp 2 ^ 2]

/-- Definitional unfolding of `lorenzMoments`. -/
theorem lorenzMoments_def (x : EuclideanSpace ℝ (Fin 3)) :
    lorenzMoments x =
      ![x.ofLp 0, x.ofLp 1, x.ofLp 2,
        x.ofLp 0 ^ 2, x.ofLp 0 * x.ofLp 1, x.ofLp 0 * x.ofLp 2,
        x.ofLp 1 ^ 2, x.ofLp 1 * x.ofLp 2, x.ofLp 2 ^ 2] :=
  rfl

/-- Target moment vector matching `\label{e:lorenz-data}`. -/
noncomputable def lorenzTargetMoments : Fin 9 → ℝ :=
  ![2.254, 4.029, 10.646,
    2.254 ^ 2 + 0.314, 2.254 * 4.029, 2.254 * 10.646,
    4.029 ^ 2 + 0.706, 4.029 * 10.646, 10.646 ^ 2 + 0.314]

/-- Definitional unfolding of `lorenzTargetMoments`. -/
theorem lorenzTargetMoments_def :
    lorenzTargetMoments =
      ![2.254, 4.029, 10.646,
        2.254 ^ 2 + 0.314, 2.254 * 4.029, 2.254 * 10.646,
        4.029 ^ 2 + 0.706, 4.029 * 10.646, 10.646 ^ 2 + 0.314] :=
  rfl

private noncomputable def lorenzPts : Fin 8 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![2.254 - Real.sqrt 0.314, 4.029 - Real.sqrt 0.706, 10.646 - Real.sqrt 0.314],
    WithLp.toLp 2 ![2.254 + Real.sqrt 0.314, 4.029 - Real.sqrt 0.706, 10.646 - Real.sqrt 0.314],
    WithLp.toLp 2 ![2.254 - Real.sqrt 0.314, 4.029 + Real.sqrt 0.706, 10.646 - Real.sqrt 0.314],
    WithLp.toLp 2 ![2.254 + Real.sqrt 0.314, 4.029 + Real.sqrt 0.706, 10.646 - Real.sqrt 0.314],
    WithLp.toLp 2 ![2.254 - Real.sqrt 0.314, 4.029 - Real.sqrt 0.706, 10.646 + Real.sqrt 0.314],
    WithLp.toLp 2 ![2.254 + Real.sqrt 0.314, 4.029 - Real.sqrt 0.706, 10.646 + Real.sqrt 0.314],
    WithLp.toLp 2 ![2.254 - Real.sqrt 0.314, 4.029 + Real.sqrt 0.706, 10.646 + Real.sqrt 0.314],
    WithLp.toLp 2 ![2.254 + Real.sqrt 0.314, 4.029 + Real.sqrt 0.706, 10.646 + Real.sqrt 0.314]]

private noncomputable def lorenzWeights : Fin 8 → ℝ≥0 := fun _ ↦ (1 / 8 : ℝ≥0)

/-- Concrete 8-point symmetric probability measure with the mean and covariance matrix of
`\label{e:lorenz-data}`. -/
noncomputable def lorenzTestMeasure : ProbabilityMeasure (EuclideanSpace ℝ (Fin 3)) :=
  ⟨∑ k : Fin 8, (1 / 8 : ℝ≥0) • Measure.dirac
      ((![WithLp.toLp 2 ![2.254 - Real.sqrt 0.314,
            4.029 - Real.sqrt 0.706, 10.646 - Real.sqrt 0.314],
          WithLp.toLp 2 ![2.254 + Real.sqrt 0.314,
            4.029 - Real.sqrt 0.706, 10.646 - Real.sqrt 0.314],
          WithLp.toLp 2 ![2.254 - Real.sqrt 0.314,
            4.029 + Real.sqrt 0.706, 10.646 - Real.sqrt 0.314],
          WithLp.toLp 2 ![2.254 + Real.sqrt 0.314,
            4.029 + Real.sqrt 0.706, 10.646 - Real.sqrt 0.314],
          WithLp.toLp 2 ![2.254 - Real.sqrt 0.314,
            4.029 - Real.sqrt 0.706, 10.646 + Real.sqrt 0.314],
          WithLp.toLp 2 ![2.254 + Real.sqrt 0.314,
            4.029 - Real.sqrt 0.706, 10.646 + Real.sqrt 0.314],
          WithLp.toLp 2 ![2.254 - Real.sqrt 0.314,
            4.029 + Real.sqrt 0.706, 10.646 + Real.sqrt 0.314],
          WithLp.toLp 2 ![2.254 + Real.sqrt 0.314,
            4.029 + Real.sqrt 0.706, 10.646 + Real.sqrt 0.314]] :
          Fin 8 → EuclideanSpace ℝ (Fin 3)) k),
    ⟨by
      simp only [Fin.sum_univ_eight, add_apply, Measure.coe_nnreal_smul_apply,
        measure_univ, mul_one]
      have h8 : (1 / 8 : ℝ≥0) + 1 / 8 + 1 / 8 + 1 / 8 + 1 / 8 + 1 / 8 + 1 / 8 + 1 / 8 = 1 := by
        ext; norm_num
      exact_mod_cast h8⟩⟩

private noncomputable def lorenzPtsAlt (x₀ y₀ z₀ a b : ℝ) :
    Fin 8 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![x₀ - a, y₀ - b, z₀ - a]
  | 1 => WithLp.toLp 2 ![x₀ + a, y₀ - b, z₀ - a]
  | 2 => WithLp.toLp 2 ![x₀ - a, y₀ + b, z₀ - a]
  | 3 => WithLp.toLp 2 ![x₀ + a, y₀ + b, z₀ - a]
  | 4 => WithLp.toLp 2 ![x₀ - a, y₀ - b, z₀ + a]
  | 5 => WithLp.toLp 2 ![x₀ + a, y₀ - b, z₀ + a]
  | 6 => WithLp.toLp 2 ![x₀ - a, y₀ + b, z₀ + a]
  | 7 => WithLp.toLp 2 ![x₀ + a, y₀ + b, z₀ + a]

private noncomputable def lorenzTargetAlt (x₀ y₀ z₀ a b : ℝ) : Fin 9 → ℝ
  | 0 => x₀
  | 1 => y₀
  | 2 => z₀
  | 3 => x₀ ^ 2 + a ^ 2
  | 4 => x₀ * y₀
  | 5 => x₀ * z₀
  | 6 => y₀ ^ 2 + b ^ 2
  | 7 => y₀ * z₀
  | 8 => z₀ ^ 2 + a ^ 2

private lemma lorenz_eight_corner_sum (x₀ y₀ z₀ a b : ℝ) (j : Fin 9) :
    (∑ k : Fin 8, (1 / 8 : ℝ) * lorenzMoments (lorenzPtsAlt x₀ y₀ z₀ a b k) j) =
      lorenzTargetAlt x₀ y₀ z₀ a b j := by
  rw [Fin.sum_univ_eight]
  fin_cases j <;>
    · dsimp [lorenzMoments, lorenzPtsAlt, lorenzTargetAlt]
      ring

/-- `lorenzTestMeasure` satisfies the exact moment equalities `\label{e:lorenz-data}`. -/
theorem initialMomentsEq_lorenzTestMeasure :
    InitialMomentsEq lorenzTestMeasure lorenzMoments lorenzTargetMoments := by
  refine ⟨fun j ↦ integrable_dirac_sum lorenzWeights lorenzPts _, fun j ↦ ?_⟩
  change ∫ x, lorenzMoments x j ∂(∑ k : Fin 8, lorenzWeights k • Measure.dirac (lorenzPts k)) =
    lorenzTargetMoments j
  rw [integral_dirac_sum]
  have hpts : lorenzPts =
      lorenzPtsAlt 2.254 4.029 10.646 (Real.sqrt 0.314) (Real.sqrt 0.706) := by
    ext k i
    fin_cases k <;> fin_cases i <;> rfl
  have hwt : ∀ k : Fin 8, (lorenzWeights k : ℝ) = 1 / 8 := fun _ ↦ by
    simp [lorenzWeights]
  simp_rw [hpts, hwt]
  rw [lorenz_eight_corner_sum]
  have hsq1 : Real.sqrt 0.314 ^ 2 = 0.314 := Real.sq_sqrt (by norm_num)
  have hsq2 : Real.sqrt 0.706 ^ 2 = 0.706 := Real.sq_sqrt (by norm_num)
  fin_cases j <;> simp [lorenzTargetMoments, lorenzTargetAlt, hsq1, hsq2]

/-- `lorenzTestMeasure` is equality-primal admissible for `lorenzField` and observable
`x ↦ x.ofLp i`. -/
theorem isPrimalEqAdmissible_lorenzField (T : ℝ) (i : Fin 3) :
    IsPrimalEqAdmissible lorenzField Set.univ T (fun x ↦ x.ofLp i)
      lorenzMoments lorenzTargetMoments lorenzTestMeasure := by
  refine ⟨by simp, initialMomentsEq_lorenzTestMeasure, ?_⟩
  exact integrable_dirac_sum lorenzWeights lorenzPts _

end Examples

end Papers.arxiv_2209_07432
