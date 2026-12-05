module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Discrete and Continuous
   Welch Bounds for Banach Spaces with Applications", Journal of Classical Analysis, Vol. 22,
   No. 2 (2023), 81-111, arXiv:2201.00980 (https://arxiv.org/abs/2201.00980),
   DOI: https://doi.org/10.7153/jca-2023-22-07. Original paper copyright (c) 2022 the author(s),
   licensed under CC-BY-4.0 (http://creativecommons.org/licenses/by/4.0/), provided without
   warranties (https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs formalized in Lean 4; no endorsement by the original author is implied.
   See README.md.
-/

public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2201_00980.Defs
public import Papers.arxiv_2201_00980.SymmetricTensor

import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Continuous Welch Bounds for Banach and Hilbert Spaces

Formalization of continuous approximate Schauder frames, trace identities, first- and higher-order
continuous Banach Welch bounds, Hilbert and projective continuous Welch corollaries, continuous
`r`-power trace bounds, and continuous `p`-Welch bounds for K. Mahesh Krishna, *Discrete and
Continuous Welch Bounds for Banach Spaces with Applications* (`arXiv:2201.00980`), proved under
standard Lean axioms.

## Main declarations

- `continuousOffDiagSup`, `IsContinuousBesselFamily`, `continuousFrameOp`, `IsContinuousASF`,
  `IsTightContinuousASF`, `IsLinContinuousBesselFamily`, `linContinuousFrameOp`,
  `IsTightLinContinuousASF`, `not_exists_continuousASF_fin_two_dirac`,
  `exists_continuousASF_of_measurablePartition`, `trace_continuousFrameOp`,
  `trace_continuousFrameOp_sq`.
- `firstOrderContinuous_integral_bound`, `firstOrderContinuous_offDiag_bound`,
  `firstOrderContinuous_equality_counterexample`, `firstOrderContinuous_normalized_bound`,
  `continuousWelch_integral_bound`, `continuousWelch_offDiag_bound`,
  `continuousWelch_normalized_bound`, `discreteWelch_of_continuousWelch`.
- `hilbert_continuousFrameOp_isDiagNonnegSpec`,
  `hilbert_symPow_linContinuousFrameOp_isDiagNonnegSpec`, `continuous_hilbert_welch_integral_bound`,
  `continuous_hilbert_welch_bound`, `datta_welch_bound`,
  `datta_theorem_counterexample_unnormalized`.
- `continuous_rpow_trace_ge_one`, `continuous_rpow_trace_lt_one`,
  `continuous_rpow_trace_normalized_ge_one`, `continuous_rpow_trace_normalized_lt_one`,
  `pwelch_counterexample_p_four`, `continuous_p_welch_bound`.

## Source correspondence

- `WELCH.tex` Section 1, Theorem 1.2, and Section 4, Definition 4.1,
  Theorem 4.2, Remark 4.3, Theorems 4.4
  and 4.5, Corollary 4.6, and
  Theorems 4.9 and 4.10.

## Formalization Notes

Missing hypotheses in Theorems 1.2, 4.2, 4.4, 4.5, and 4.10 are witnessed by
`datta_theorem_counterexample_unnormalized`, `not_exists_continuousASF_fin_two_dirac`,
`firstOrderContinuous_equality_counterexample`, and `pwelch_counterexample_p_four`, and documented
in `README.md#formalization-notes`.
-/

public section

open MeasureTheory
open scoped InnerProductSpace BigOperators ENNReal

namespace Papers.arxiv_2201_00980

private lemma integrable_finset_sum_fun {ι α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} (s : Finset ι) {g : ι → α → E} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun α ↦ ∑ i ∈ s, g i α) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_fun {ι α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} (s : Finset ι) {g : ι → α → E}
    (hg : ∀ i ∈ s, Integrable (g i) μ) : ∫ α, (∑ i ∈ s, g i α) ∂μ = ∑ i ∈ s, ∫ α, g i α ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    have ht : ∀ j ∈ t, Integrable (g j) μ := fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [integral_add (hg i (Finset.mem_insert_self i t)) (integrable_finset_sum_fun t ht), ih ht]

private lemma aestronglyMeasurable_finset_sum_fun {ι α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} (s : Finset ι) {g : ι → α → E}
    (hg : ∀ i ∈ s, AEStronglyMeasurable (g i) μ) :
    AEStronglyMeasurable (fun α ↦ ∑ i ∈ s, g i α) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aestronglyMeasurable_const
  | insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma sum_basis_coord_eval {𝕜 V ι : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [Fintype ι] (b : Module.Basis ι 𝕜 V) (φ : V →ₗ[𝕜] 𝕜) (v : V) :
    ∑ i : ι, b.coord i v * φ (b i) = φ v := by
  have h := congrArg φ (b.sum_repr v).symm; rw [map_sum] at h
  exact (Finset.sum_congr rfl fun i _ ↦ by
    rw [map_smul, smul_eq_mul, Module.Basis.coord_apply]).symm.trans h.symm

private lemma sqrt_le_of_sq_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ≤ b ^ 2) :
    Real.sqrt a ≤ b := by
  have h1 : Real.sqrt a ^ 2 ≤ b ^ 2 := (Real.sq_sqrt ha).trans_le h
  nlinarith [Real.sqrt_nonneg a]

/-- Off-diagonal supremum `sup_{α ≠ β} g α β` over distinct pairs in `Ω`. -/
noncomputable def continuousOffDiagSup {Ω : Type*} (g : Ω → Ω → ℝ) : ℝ :=
  sSup (Function.uncurry g '' {p : Ω × Ω | p.1 ≠ p.2})

theorem continuousOffDiagSup_def {Ω : Type*} (g : Ω → Ω → ℝ) :
    continuousOffDiagSup g = sSup (Function.uncurry g '' {p : Ω × Ω | p.1 ≠ p.2}) := by
  rw [continuousOffDiagSup]

/-- Upper bound `g α β ≤ continuousOffDiagSup g` (`α ≠ β`) when bounded above. -/
theorem le_continuousOffDiagSup {Ω : Type*} {g : Ω → Ω → ℝ}
    (hbdd : BddAbove (Function.uncurry g '' {p : Ω × Ω | p.1 ≠ p.2})) {α β : Ω} (hαβ : α ≠ β) :
    g α β ≤ continuousOffDiagSup g :=
  le_csSup hbdd ⟨(α, β), hαβ, rfl⟩

/-- Least-upper-bound property `continuousOffDiagSup g ≤ c` when `Ω` has distinct points. -/
theorem continuousOffDiagSup_le {Ω : Type*} {g : Ω → Ω → ℝ} {c : ℝ}
    (hne : ∃ α β : Ω, α ≠ β) (hc : ∀ α β : Ω, α ≠ β → g α β ≤ c) :
    continuousOffDiagSup g ≤ c := by
  obtain ⟨α₀, β₀, h₀⟩ := hne
  refine csSup_le ⟨g α₀ β₀, ⟨(α₀, β₀), h₀, rfl⟩⟩ ?_; rintro _ ⟨⟨α, β⟩, hp, rfl⟩; exact hc α β hp

/-- Symmetry of `continuousOffDiagSup` under swapping arguments. -/
theorem continuousOffDiagSup_swap {Ω : Type*} (g : Ω → Ω → ℝ) :
    continuousOffDiagSup (fun α β ↦ g β α) = continuousOffDiagSup g := by
  rw [continuousOffDiagSup_def, continuousOffDiagSup_def]; congr 1; ext r
  exact ⟨fun ⟨⟨α, β⟩, hne, hr⟩ ↦ ⟨(β, α), hne.symm, hr⟩,
    fun ⟨⟨α, β⟩, hne, hr⟩ ↦ ⟨(β, α), hne.symm, hr⟩⟩

private lemma exists_ne_of_compl_diagonal_pos {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure (Ω × Ω)} (hpos : 0 < ν (Set.diagonal Ω)ᶜ) : ∃ α β : Ω, α ≠ β := by
  by_contra h; push Not at h
  have hemp : (Set.diagonal Ω)ᶜ = ∅ := by ext ⟨α, β⟩; simp [Set.diagonal, h α β]
  simp [hemp] at hpos

private lemma bddAbove_mul_swap_of_bddAbove {Ω : Type*} {g : Ω → Ω → ℝ}
    (h0 : ∀ α β, α ≠ β → 0 ≤ g α β)
    (hbdd : BddAbove (Function.uncurry g '' {p : Ω × Ω | p.1 ≠ p.2})) :
    BddAbove (Function.uncurry (fun α β ↦ g α β * g β α) '' {p : Ω × Ω | p.1 ≠ p.2}) := by
  obtain ⟨M, hM⟩ := hbdd; refine ⟨max M 0 * max M 0, ?_⟩; rintro _ ⟨⟨α, β⟩, hne, rfl⟩
  exact mul_le_mul ((hM ⟨(α, β), hne, rfl⟩).trans (le_max_left M 0))
    ((hM ⟨(β, α), hne.symm, rfl⟩).trans (le_max_left M 0)) (h0 β α hne.symm) (le_max_right M 0)

private lemma continuousOffDiagSup_mul_swap_le_sq {Ω : Type*} {g : Ω → Ω → ℝ}
    (hne : ∃ α β : Ω, α ≠ β) (h0 : ∀ α β, α ≠ β → 0 ≤ g α β)
    (hbdd : BddAbove (Function.uncurry g '' {p : Ω × Ω | p.1 ≠ p.2})) :
    continuousOffDiagSup (fun α β ↦ g α β * g β α) ≤ (continuousOffDiagSup g) ^ 2 := by
  obtain ⟨α₀, β₀, h₀⟩ := hne
  have hsup0 : 0 ≤ continuousOffDiagSup g := (h0 α₀ β₀ h₀).trans (le_continuousOffDiagSup hbdd h₀)
  refine continuousOffDiagSup_le ⟨α₀, β₀, h₀⟩ fun α β hαβ ↦ ?_
  rw [sq]; exact mul_le_mul (le_continuousOffDiagSup hbdd hαβ)
    (le_continuousOffDiagSup hbdd hαβ.symm) (h0 β α hαβ.symm) hsup0

section ContinuousFrameDefs

variable {𝕜 X Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [MeasurableSpace Ω]

/-- Continuous approximate Bessel family on `(Ω, μ)` for a normed space `X`. -/
def IsContinuousBesselFamily (μ : Measure Ω) (f : Ω → StrongDual 𝕜 X) (τ : Ω → X) : Prop :=
  (∀ (x : X) (φ : StrongDual 𝕜 X), Integrable (fun α ↦ f α x * φ (τ α)) μ) ∧
    ∃ S : X →L[𝕜] X, ∀ (x : X) (φ : StrongDual 𝕜 X), φ (S x) = ∫ α, f α x * φ (τ α) ∂μ

theorem isContinuousBesselFamily_def (μ : Measure Ω) (f : Ω → StrongDual 𝕜 X) (τ : Ω → X) :
    IsContinuousBesselFamily μ f τ =
      ((∀ (x : X) (φ : StrongDual 𝕜 X), Integrable (fun α ↦ f α x * φ (τ α)) μ) ∧
        ∃ S : X →L[𝕜] X, ∀ (x : X) (φ : StrongDual 𝕜 X), φ (S x) = ∫ α, f α x * φ (τ α) ∂μ) := by
  rfl

@[simp, grind =]
theorem isContinuousBesselFamily_iff {μ : Measure Ω} {f : Ω → StrongDual 𝕜 X} {τ : Ω → X} :
    IsContinuousBesselFamily μ f τ ↔
      (∀ (x : X) (φ : StrongDual 𝕜 X), Integrable (fun α ↦ f α x * φ (τ α)) μ) ∧
        ∃ S : X →L[𝕜] X, ∀ (x : X) (φ : StrongDual 𝕜 X), φ (S x) = ∫ α, f α x * φ (τ α) ∂μ := by
  rfl

/-- Uniqueness of the Pettis weak-integral continuous frame operator via Hahn–Banach separation. -/
theorem continuousFrameOp_unique {μ : Measure Ω} {f : Ω → StrongDual 𝕜 X} {τ : Ω → X}
    {S₁ S₂ : X →L[𝕜] X}
    (h₁ : ∀ (x : X) (φ : StrongDual 𝕜 X), φ (S₁ x) = ∫ α, f α x * φ (τ α) ∂μ)
    (h₂ : ∀ (x : X) (φ : StrongDual 𝕜 X), φ (S₂ x) = ∫ α, f α x * φ (τ α) ∂μ) : S₁ = S₂ := by
  ext x
  exact (SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)).mpr fun φ ↦ (h₁ x φ).trans (h₂ x φ).symm

/-- Continuous frame operator `S_{f,τ} : X →L[𝕜] X` (`0` when not a Bessel family). -/
noncomputable def continuousFrameOp (μ : Measure Ω) (f : Ω → StrongDual 𝕜 X) (τ : Ω → X) :
    X →L[𝕜] X := by
  classical exact if h : IsContinuousBesselFamily μ f τ then h.2.choose else 0

/-- Weak-integral characterization `φ (S_{f,τ} x) = ∫ α, f α x * φ (τ α) ∂μ`. -/
theorem apply_continuousFrameOp {μ : Measure Ω} {f : Ω → StrongDual 𝕜 X} {τ : Ω → X}
    (h : IsContinuousBesselFamily μ f τ) (x : X) (φ : StrongDual 𝕜 X) :
    φ (continuousFrameOp μ f τ x) = ∫ α, f α x * φ (τ α) ∂μ := by
  classical
  have hdef : continuousFrameOp μ f τ = h.2.choose := by rw [continuousFrameOp]; split_ifs; rfl
  rw [hdef]; exact h.2.choose_spec x φ

/-- Identification of `continuousFrameOp μ f τ` from its action against all dual functionals. -/
theorem continuousFrameOp_eq_of_forall_dual_eq {μ : Measure Ω} {f : Ω → StrongDual 𝕜 X}
    {τ : Ω → X} {S : X →L[𝕜] X}
    (hint : ∀ (x : X) (φ : StrongDual 𝕜 X), Integrable (fun α ↦ f α x * φ (τ α)) μ)
    (hS : ∀ (x : X) (φ : StrongDual 𝕜 X), φ (S x) = ∫ α, f α x * φ (τ α) ∂μ) :
    IsContinuousBesselFamily μ f τ ∧ continuousFrameOp μ f τ = S :=
  ⟨⟨hint, S, hS⟩, continuousFrameOp_unique (apply_continuousFrameOp ⟨hint, S, hS⟩) hS⟩

/-- Continuous approximate Schauder frame: Bessel family with bijective frame operator. -/
def IsContinuousASF (μ : Measure Ω) (f : Ω → StrongDual 𝕜 X) (τ : Ω → X) : Prop :=
  IsContinuousBesselFamily μ f τ ∧ Function.Bijective (continuousFrameOp μ f τ)

theorem isContinuousASF_def (μ : Measure Ω) (f : Ω → StrongDual 𝕜 X) (τ : Ω → X) :
    IsContinuousASF μ f τ =
      (IsContinuousBesselFamily μ f τ ∧ Function.Bijective (continuousFrameOp μ f τ)) := by rfl

@[simp, grind =]
theorem isContinuousASF_iff {μ : Measure Ω} {f : Ω → StrongDual 𝕜 X} {τ : Ω → X} :
    IsContinuousASF μ f τ ↔
      IsContinuousBesselFamily μ f τ ∧ Function.Bijective (continuousFrameOp μ f τ) := by rfl

/-- Tight continuous approximate Schauder frame: `continuousFrameOp μ f τ = λ • id` (`λ ≠ 0`). -/
def IsTightContinuousASF (μ : Measure Ω) (f : Ω → StrongDual 𝕜 X) (τ : Ω → X) : Prop :=
  IsContinuousBesselFamily μ f τ ∧
    ∃ lam : 𝕜, lam ≠ 0 ∧ continuousFrameOp μ f τ = lam • ContinuousLinearMap.id 𝕜 X

theorem isTightContinuousASF_def (μ : Measure Ω) (f : Ω → StrongDual 𝕜 X) (τ : Ω → X) :
    IsTightContinuousASF μ f τ =
      (IsContinuousBesselFamily μ f τ ∧
        ∃ lam : 𝕜, lam ≠ 0 ∧ continuousFrameOp μ f τ = lam • ContinuousLinearMap.id 𝕜 X) := by rfl

@[simp, grind =]
theorem isTightContinuousASF_iff {μ : Measure Ω} {f : Ω → StrongDual 𝕜 X} {τ : Ω → X} :
    IsTightContinuousASF μ f τ ↔
      IsContinuousBesselFamily μ f τ ∧
        ∃ lam : 𝕜, lam ≠ 0 ∧ continuousFrameOp μ f τ = lam • ContinuousLinearMap.id 𝕜 X := by rfl

/-- Every tight continuous approximate Schauder frame is a continuous approximate Schauder frame. -/
theorem IsTightContinuousASF.isContinuousASF {μ : Measure Ω} {f : Ω → StrongDual 𝕜 X}
    {τ : Ω → X} (h : IsTightContinuousASF μ f τ) : IsContinuousASF μ f τ := by
  obtain ⟨hB, lam, hlam, heq⟩ := h
  refine ⟨hB, heq ▸ ⟨fun _ _ hxy ↦ smul_right_injective X hlam hxy, fun y ↦ ⟨lam⁻¹ • y, ?_⟩⟩⟩
  rw [smul_apply, ContinuousLinearMap.id_apply, smul_smul, mul_inv_cancel₀ hlam, one_smul]

end ContinuousFrameDefs

section LinContinuousFrame

variable {𝕜 V Ω : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V] [MeasurableSpace Ω]

/-- Norm-independent weak-integrability predicate for `ψ : Ω → (V →ₗ[𝕜] 𝕜)` and `v : Ω → V`. -/
def IsLinContinuousBesselFamily (μ : Measure Ω) (ψ : Ω → (V →ₗ[𝕜] 𝕜)) (v : Ω → V) : Prop :=
  ∀ (x : V) (φ : V →ₗ[𝕜] 𝕜), Integrable (fun α ↦ ψ α x * φ (v α)) μ

@[simp, grind =]
theorem isLinContinuousBesselFamily_iff {μ : Measure Ω} {ψ : Ω → (V →ₗ[𝕜] 𝕜)} {v : Ω → V} :
    IsLinContinuousBesselFamily μ ψ v ↔
      ∀ (x : V) (φ : V →ₗ[𝕜] 𝕜), Integrable (fun α ↦ ψ α x * φ (v α)) μ := by rfl

variable [FiniteDimensional 𝕜 V]

/-- Weak-integral linear frame operator `S_{ψ,v} : V →ₗ[𝕜] V` on a finite-dimensional space. -/
noncomputable def linContinuousFrameOp (μ : Measure Ω) (ψ : Ω → (V →ₗ[𝕜] 𝕜)) (v : Ω → V) :
    V →ₗ[𝕜] V := by
  classical
  exact if h : IsLinContinuousBesselFamily μ ψ v then
    let b := Module.finBasis 𝕜 V
    { toFun := fun x ↦ ∑ i, (∫ α, ψ α x * b.coord i (v α) ∂μ) • b i
      map_add' := fun x y ↦ by
        simp_rw [map_add, add_mul]
        exact (Finset.sum_congr rfl fun i _ ↦ by
          rw [integral_add (h x (b.coord i)) (h y (b.coord i)), add_smul]).trans
            Finset.sum_add_distrib
      map_smul' := fun c x ↦ by
        simp_rw [map_smul, smul_eq_mul, mul_assoc, integral_const_mul, RingHom.id_apply,
          Finset.smul_sum, smul_smul] }
  else 0

/-- Weak-integral characterization of `linContinuousFrameOp`. -/
theorem apply_linContinuousFrameOp {μ : Measure Ω} {ψ : Ω → (V →ₗ[𝕜] 𝕜)} {v : Ω → V}
    (h : IsLinContinuousBesselFamily μ ψ v) (x : V) (φ : V →ₗ[𝕜] 𝕜) :
    φ (linContinuousFrameOp μ ψ v x) = ∫ α, ψ α x * φ (v α) ∂μ := by
  classical
  let b := Module.finBasis 𝕜 V
  have hdef : linContinuousFrameOp μ ψ v x = ∑ i, (∫ α, ψ α x * b.coord i (v α) ∂μ) • b i := by
    rw [linContinuousFrameOp]; split_ifs; rfl
  rw [hdef, map_sum]; simp_rw [map_smul, smul_eq_mul, ← integral_mul_const]
  rw [← integral_finset_sum_fun Finset.univ fun i _ ↦ (h x (b.coord i)).mul_const (φ (b i))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun α ↦ ?_)
  simp_rw [mul_assoc, ← Finset.mul_sum, sum_basis_coord_eval b φ (v α)]

/-- Tight continuous linear approximate Schauder frame predicate on a finite-dimensional space. -/
def IsTightLinContinuousASF (μ : Measure Ω) (ψ : Ω → (V →ₗ[𝕜] 𝕜)) (v : Ω → V) : Prop :=
  IsLinContinuousBesselFamily μ ψ v ∧
    ∃ lam : 𝕜, lam ≠ 0 ∧ linContinuousFrameOp μ ψ v = lam • LinearMap.id

@[simp, grind =]
theorem isTightLinContinuousASF_iff {μ : Measure Ω} {ψ : Ω → (V →ₗ[𝕜] 𝕜)} {v : Ω → V} :
    IsTightLinContinuousASF μ ψ v ↔
      IsLinContinuousBesselFamily μ ψ v ∧
        ∃ lam : 𝕜, lam ≠ 0 ∧ linContinuousFrameOp μ ψ v = lam • LinearMap.id := by rfl

/-- Diagonal evaluation `α ↦ ψ α (v α)` is integrable for any `IsLinContinuousBesselFamily`. -/
theorem integrable_eval_of_isLinContinuousBesselFamily {μ : Measure Ω} {ψ : Ω → (V →ₗ[𝕜] 𝕜)}
    {v : Ω → V} (h : IsLinContinuousBesselFamily μ ψ v) : Integrable (fun α ↦ ψ α (v α)) μ := by
  let b := Module.finBasis 𝕜 V
  have heq : (fun α ↦ ψ α (v α)) = fun α ↦ ∑ i, ψ α (b i) * b.coord i (v α) := by
    ext α; exact (sum_basis_coord_eval b (ψ α) (v α)).symm.trans
      (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
  rw [heq]; exact integrable_finset_sum_fun Finset.univ fun i _ ↦ h (b i) (b.coord i)

/-- Trace identity `Tra(S_{ψ,v}) = ∫ α, ψ α (v α) ∂μ` on a finite-dimensional space. -/
theorem trace_linContinuousFrameOp {μ : Measure Ω} {ψ : Ω → (V →ₗ[𝕜] 𝕜)} {v : Ω → V}
    (h : IsLinContinuousBesselFamily μ ψ v) :
    LinearMap.trace 𝕜 V (linContinuousFrameOp μ ψ v) = ∫ α, ψ α (v α) ∂μ := by
  let b := Module.finBasis 𝕜 V
  rw [LinearMap.trace_eq_matrix_trace 𝕜 b, Matrix.trace]
  have hdiag : ∀ i, (LinearMap.toMatrix b b (linContinuousFrameOp μ ψ v)).diag i =
      ∫ α, ψ α (b i) * b.coord i (v α) ∂μ := fun i ↦ by
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, ← Module.Basis.coord_apply,
      apply_linContinuousFrameOp h (b i) (b.coord i)]
  simp_rw [hdiag]; rw [← integral_finset_sum_fun Finset.univ fun i _ ↦ h (b i) (b.coord i)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun α ↦
    (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _).trans (sum_basis_coord_eval b (ψ α) (v α)))

/-- Squared-operator trace identity `Tra(S_{ψ,v}^2) = ∫ α, (∫ β, ψ β (v α) * ψ α (v β) ∂μ) ∂μ`. -/
theorem trace_linContinuousFrameOp_sq {μ : Measure Ω} {ψ : Ω → (V →ₗ[𝕜] 𝕜)} {v : Ω → V}
    (h : IsLinContinuousBesselFamily μ ψ v) :
    LinearMap.trace 𝕜 V (linContinuousFrameOp μ ψ v ^ 2) =
      ∫ α, (∫ β, ψ β (v α) * ψ α (v β) ∂μ) ∂μ := by
  let b := Module.finBasis 𝕜 V
  rw [LinearMap.trace_eq_matrix_trace 𝕜 b, Matrix.trace]
  have hdiag : ∀ i, (LinearMap.toMatrix b b (linContinuousFrameOp μ ψ v ^ 2)).diag i =
      ∫ α, ψ α (linContinuousFrameOp μ ψ v (b i)) * b.coord i (v α) ∂μ := fun i ↦ by
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, ← Module.Basis.coord_apply,
      sq, mul_apply_eq_comp, apply_linContinuousFrameOp h _ (b.coord i)]
  simp_rw [hdiag]
  rw [← integral_finset_sum_fun Finset.univ fun i _ ↦ h (linContinuousFrameOp μ ψ v (b i)) _]
  refine integral_congr_ae (Filter.Eventually.of_forall fun α ↦ ?_)
  have hsum : ∑ i, ψ α (linContinuousFrameOp μ ψ v (b i)) * b.coord i (v α) =
      ψ α (linContinuousFrameOp μ ψ v (v α)) :=
    (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _).trans
      (sum_basis_coord_eval b ((ψ α).comp (linContinuousFrameOp μ ψ v)) (v α))
  dsimp only; rw [hsum, apply_linContinuousFrameOp h (v α) (ψ α)]

end LinContinuousFrame

section FiniteDimBanachBridge

variable {𝕜 X Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [FiniteDimensional 𝕜 X] [MeasurableSpace Ω]

/-- On finite-dimensional `X`, weak integrability alone yields `IsContinuousBesselFamily`. -/
theorem isContinuousBesselFamily_of_integrable {μ : Measure Ω} {f : Ω → StrongDual 𝕜 X} {τ : Ω → X}
    (hint : ∀ (x : X) (φ : StrongDual 𝕜 X), Integrable (fun α ↦ f α x * φ (τ α)) μ) :
    IsContinuousBesselFamily μ f τ :=
  ⟨hint, (linContinuousFrameOp μ (fun α ↦ (f α).toLinearMap) τ).toContinuousLinearMap,
    fun x φ ↦ apply_linContinuousFrameOp (fun y ψ ↦ hint y ψ.toContinuousLinearMap) x φ.toLinearMap⟩

/-- Agreement of `(continuousFrameOp μ f τ).toLinearMap` with `linContinuousFrameOp`. -/
theorem toLinearMap_continuousFrameOp {μ : Measure Ω} {f : Ω → StrongDual 𝕜 X} {τ : Ω → X}
    (hB : IsContinuousBesselFamily μ f τ) :
    (continuousFrameOp μ f τ).toLinearMap =
      linContinuousFrameOp μ (fun α ↦ (f α).toLinearMap) τ := by
  have heq : continuousFrameOp μ f τ =
      (linContinuousFrameOp μ (fun α ↦ (f α).toLinearMap) τ).toContinuousLinearMap :=
    continuousFrameOp_unique (apply_continuousFrameOp hB) fun x φ ↦
      apply_linContinuousFrameOp (fun y ψ ↦ hB.1 y ψ.toContinuousLinearMap) x φ.toLinearMap
  rw [heq]; rfl

/-- Explicit basis expansion of `continuousFrameOp μ f τ x` on a finite-dimensional space. -/
theorem continuousFrameOp_apply_eq_sum_basis {ι : Type*} [Fintype ι] (b : Module.Basis ι 𝕜 X)
    {μ : Measure Ω} {f : Ω → StrongDual 𝕜 X} {τ : Ω → X} (hB : IsContinuousBesselFamily μ f τ)
    (x : X) : continuousFrameOp μ f τ x = ∑ j : ι, (∫ α, f α x * b.coord j (τ α) ∂μ) • b j := by
  classical
  apply b.ext_elem; intro i
  have hL : b.repr (continuousFrameOp μ f τ x) i = ∫ α, f α x * b.coord i (τ α) ∂μ :=
    apply_continuousFrameOp hB x (b.coord i).toContinuousLinearMap
  rw [hL, map_sum]; simp [b.repr_self, Finsupp.single_apply]

/-- Trace identity `Tra(S_{f,τ}) = ∫ α, f α (τ α) ∂μ` on a finite-dimensional normed space. -/
theorem trace_continuousFrameOp {μ : Measure Ω} {f : Ω → StrongDual 𝕜 X} {τ : Ω → X}
    (hB : IsContinuousBesselFamily μ f τ) :
    LinearMap.trace 𝕜 X (continuousFrameOp μ f τ).toLinearMap = ∫ α, f α (τ α) ∂μ := by
  rw [toLinearMap_continuousFrameOp hB]
  exact trace_linContinuousFrameOp fun x φ ↦ hB.1 x φ.toContinuousLinearMap

/-- Squared-operator trace identity `Tra(S_{f,τ}^2) = ∫ α, (∫ β, f β (τ α) * f α (τ β) ∂μ) ∂μ`. -/
theorem trace_continuousFrameOp_sq {μ : Measure Ω} {f : Ω → StrongDual 𝕜 X} {τ : Ω → X}
    (hB : IsContinuousBesselFamily μ f τ) :
    LinearMap.trace 𝕜 X ((continuousFrameOp μ f τ).toLinearMap ^ 2) =
      ∫ α, (∫ β, f β (τ α) * f α (τ β) ∂μ) ∂μ := by
  rw [toLinearMap_continuousFrameOp hB]
  exact trace_linContinuousFrameOp_sq fun x φ ↦ hB.1 x φ.toContinuousLinearMap

end FiniteDimBanachBridge

section PartitionASF

private lemma sum_indicator_partition_apply {Ω E : Type*} [AddCommMonoid E] {n : ℕ}
    {Ω_set : Fin n → Set Ω} (hdisj : Pairwise fun j k ↦ Disjoint (Ω_set j) (Ω_set k))
    (u : Fin n → E) {j₀ : Fin n} {α : Ω} (hj₀ : α ∈ Ω_set j₀) :
    (∑ j : Fin n, Set.indicator (Ω_set j) (fun _ ↦ u j) α) = u j₀ :=
  (Finset.sum_eq_single j₀
    (fun _ _ hj ↦ Set.indicator_of_notMem (fun hm ↦ Set.disjoint_left.mp (hdisj hj) hm hj₀) _)
    fun h ↦ absurd (Finset.mem_univ j₀) h).trans (Set.indicator_of_mem hj₀ _)

/-- Dirac-measure counterexample on `EuclideanSpace ℝ (Fin 2)` and `Ω = Fin 2` without positive
cell measures. -/
theorem not_exists_continuousASF_fin_two_dirac :
    (∀ j : Fin 2, MeasurableSet ({j} : Set (Fin 2))) ∧
      Pairwise (fun j k : Fin 2 ↦ Disjoint ({j} : Set (Fin 2)) {k}) ∧
      (⋃ j : Fin 2, ({j} : Set (Fin 2))) = Set.univ ∧
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) ≤ 2 ∧
      ¬ ∃ (f : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
          (τ : Fin 2 → EuclideanSpace ℝ (Fin 2)),
          IsContinuousASF (Measure.dirac (0 : Fin 2)) f τ := by
  refine ⟨fun _ ↦ trivial, fun _ _ hjk ↦ Set.disjoint_singleton.mpr hjk, by ext; simp,
    by simp [finrank_euclideanSpace], fun ⟨f, τ, hB, hinj, _⟩ ↦ ?_⟩
  have hS : ∀ x, continuousFrameOp (Measure.dirac (0 : Fin 2)) f τ x = f 0 x • τ 0 := fun x ↦
    (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr fun φ ↦ by
      rw [apply_continuousFrameOp hB, integral_dirac, map_smul, smul_eq_mul]
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  by_cases hf0 : f 0 e₀ = 0
  · have he0 : e₀ = 0 := hinj (by rw [hS e₀, hf0, zero_smul, map_zero])
    have h10 : (1 : ℝ) = 0 := by simpa [e₀] using congrArg (fun v ↦ v 0) he0
    norm_num at h10
  · let v : EuclideanSpace ℝ (Fin 2) := f 0 e₁ • e₀ - f 0 e₀ • e₁
    have hfv : f 0 v = 0 := by simp only [v, map_sub, map_smul, smul_eq_mul]; ring
    have hv0 : v = 0 := hinj (by rw [hS v, hfv, zero_smul, map_zero])
    have hv1 : v 1 = 0 := by rw [hv0]; simp
    simp [v, e₀, e₁, hf0] at hv1

/-- Existence of a Parseval-type continuous approximate Schauder frame (`continuousFrameOp = id`)
on a finite measure space partitioned into `n ≥ dim(X)` measurable cells of positive measure. -/
theorem exists_continuousASF_of_measurablePartition
    {𝕜 X Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] {n : ℕ} (Ω_set : Fin n → Set Ω)
    (hmeas : ∀ j, MeasurableSet (Ω_set j)) (hdisj : Pairwise fun j k ↦ Disjoint (Ω_set j) (Ω_set k))
    (hcov : (⋃ j, Ω_set j) = Set.univ) (hn : Module.finrank 𝕜 X ≤ n)
    (hpos : ∀ j, 0 < μ (Ω_set j)) :
    ∃ (f : Ω → StrongDual 𝕜 X) (τ : Ω → X),
      IsContinuousASF μ f τ ∧ continuousFrameOp μ f τ = ContinuousLinearMap.id 𝕜 X := by
  classical
  let b := Module.finBasis 𝕜 X
  let g : Fin n → StrongDual 𝕜 X := fun j ↦
    if hj : (j : ℕ) < Module.finrank 𝕜 X then (b.coord ⟨j, hj⟩).toContinuousLinearMap else 0
  let ω : Fin n → X := fun j ↦ if hj : (j : ℕ) < Module.finrank 𝕜 X then b ⟨j, hj⟩ else 0
  let c : Fin n → 𝕜 := fun j ↦ ((1 / Real.sqrt (μ.real (Ω_set j)) : ℝ) : 𝕜)
  let f : Ω → StrongDual 𝕜 X := fun α ↦ ∑ j, Set.indicator (Ω_set j) (fun _ ↦ c j • g j) α
  let τ : Ω → X := fun α ↦ ∑ j, Set.indicator (Ω_set j) (fun _ ↦ c j • ω j) α
  have hind_mul : ∀ (x : X) (φ : StrongDual 𝕜 X) (α : Ω), f α x * φ (τ α) =
      ∑ j : Fin n, Set.indicator (Ω_set j) (fun _ ↦ c j * c j * (g j x * φ (ω j))) α := by
    intro x φ α; obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ α)
    dsimp only [f, τ]
    rw [sum_indicator_partition_apply hdisj (fun j ↦ c j • g j) hj₀,
      sum_indicator_partition_apply hdisj (fun j ↦ c j • ω j) hj₀,
      sum_indicator_partition_apply hdisj (fun j ↦ c j * c j * (g j x * φ (ω j))) hj₀]
    simp only [smul_apply, map_smul, smul_eq_mul]; ring
  have hint : ∀ (x : X) (φ : StrongDual 𝕜 X), Integrable (fun α ↦ f α x * φ (τ α)) μ := fun x φ ↦ by
    simp_rw [hind_mul x φ]
    exact integrable_finset_sum_fun Finset.univ fun j _ ↦ (integrable_const _).indicator (hmeas j)
  have hdual : ∀ (x : X) (φ : StrongDual 𝕜 X),
      φ (ContinuousLinearMap.id 𝕜 X x) = ∫ α, f α x * φ (τ α) ∂μ := by
    intro x φ; simp_rw [hind_mul x φ,
      integral_finset_sum_fun Finset.univ fun j _ ↦ (integrable_const _).indicator (hmeas j)]
    have hcell : ∀ j : Fin n, ∫ α, Set.indicator (Ω_set j)
        (fun _ ↦ c j * c j * (g j x * φ (ω j))) α ∂μ = g j x * φ (ω j) := fun j ↦ by
      rw [integral_indicator (hmeas j), setIntegral_const, RCLike.real_smul_eq_coe_mul]
      have hμ_pos : 0 < μ.real (Ω_set j) := ENNReal.toReal_pos (hpos j).ne' (measure_ne_top _ _)
      have hcancel : (μ.real (Ω_set j) : 𝕜) * (c j * c j) = 1 := by
        simp only [c, ← RCLike.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt hμ_pos.le,
          mul_one_div_cancel hμ_pos.ne', RCLike.ofReal_one]
      rw [← mul_assoc, hcancel, one_mul]
    simp_rw [hcell]; let emb : Fin (Module.finrank 𝕜 X) ↪ Fin n := Fin.castLEEmb hn
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
    · rw [Finset.sum_image fun _ _ _ _ h ↦ emb.injective h]
      exact (sum_basis_coord_eval b φ.toLinearMap x).symm.trans
        (Finset.sum_congr rfl fun i _ ↦ by simp [emb, g, ω, i.isLt])
    · intro j _ hj; simp only [Finset.mem_image, Finset.mem_univ, true_and] at hj; push Not at hj
      simp [g, ω, show ¬ ((j : ℕ) < Module.finrank 𝕜 X) from fun hlt ↦ hj ⟨j, hlt⟩ (Fin.ext rfl)]
  obtain ⟨hB, hS⟩ := continuousFrameOp_eq_of_forall_dual_eq hint hdual
  exact ⟨f, τ, ⟨hB, hS ▸ Function.bijective_id⟩, hS⟩

end PartitionASF

section ContinuousBanachWelch

private lemma linWelch_core {𝕜 V Ω : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [FiniteDimensional 𝕜 V] [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ]
    {ψ : Ω → (V →ₗ[𝕜] 𝕜)} {v : Ω → V} (hd : 0 < Module.finrank 𝕜 V)
    (hB : IsLinContinuousBesselFamily μ ψ v)
    (hint : Integrable (fun p : Ω × Ω ↦ ψ p.1 (v p.2) * ψ p.2 (v p.1)) (μ.prod μ))
    (hspec : IsDiagNonnegSpec (linContinuousFrameOp μ ψ v)) :
    (∫ p : Ω × Ω, ψ p.1 (v p.2) * ψ p.2 (v p.1) ∂(μ.prod μ) =
        ∫ β, (∫ α, ψ α (v β) * ψ β (v α) ∂μ) ∂μ) ∧
      ((RCLike.re (∫ α, ψ α (v α) ∂μ)) ^ 2 / (Module.finrank 𝕜 V : ℝ) ≤
        RCLike.re (∫ p : Ω × Ω, ψ p.1 (v p.2) * ψ p.2 (v p.1) ∂(μ.prod μ))) ∧
      ((RCLike.re (∫ α, ψ α (v α) ∂μ)) ^ 2 / (Module.finrank 𝕜 V : ℝ) =
          RCLike.re (∫ p : Ω × Ω, ψ p.1 (v p.2) * ψ p.2 (v p.1) ∂(μ.prod μ)) ↔
        ∃ a : ℝ, 0 ≤ a ∧ linContinuousFrameOp μ ψ v = (a : 𝕜) • LinearMap.id) ∧
      (∫ α, ψ α (v α) ∂μ ≠ 0 →
        ((RCLike.re (∫ α, ψ α (v α) ∂μ)) ^ 2 / (Module.finrank 𝕜 V : ℝ) =
            RCLike.re (∫ p : Ω × Ω, ψ p.1 (v p.2) * ψ p.2 (v p.1) ∂(μ.prod μ)) ↔
          IsTightLinContinuousASF μ ψ v)) := by
  have hd_pos : (0 : ℝ) < Module.finrank 𝕜 V := Nat.cast_pos.mpr hd
  have hfub := MeasureTheory.integral_prod (fun p : Ω × Ω ↦ ψ p.1 (v p.2) * ψ p.2 (v p.1)) hint
  dsimp only at hfub
  have hcomm : (∫ x, (∫ y, ψ x (v y) * ψ y (v x) ∂μ) ∂μ) =
      ∫ β, (∫ α, ψ α (v β) * ψ β (v α) ∂μ) ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦
      integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _))
  have htr2 := (trace_linContinuousFrameOp_sq hB).trans (hfub.trans hcomm).symm
  have hcs := trace_sq_le_finrank_mul_trace_sq hspec
  rw [trace_linContinuousFrameOp hB, htr2] at hcs
  have heq_sc : (RCLike.re (∫ α, ψ α (v α) ∂μ)) ^ 2 / (Module.finrank 𝕜 V : ℝ) =
      RCLike.re (∫ p : Ω × Ω, ψ p.1 (v p.2) * ψ p.2 (v p.1) ∂(μ.prod μ)) ↔
      ∃ a : ℝ, 0 ≤ a ∧ linContinuousFrameOp μ ψ v = (a : 𝕜) • LinearMap.id := by
    rw [div_eq_iff hd_pos.ne', mul_comm, ← trace_linContinuousFrameOp hB, ← htr2]
    exact trace_sq_eq_iff_scalar hspec
  refine ⟨hfub.trans hcomm, (div_le_iff₀ hd_pos).mpr (by linarith), heq_sc, fun htr ↦ ?_⟩
  rw [heq_sc]
  refine ⟨fun ⟨a, _, ha⟩ ↦ ⟨hB, (a : 𝕜), fun h0 ↦ htr ?_, ha⟩, fun ⟨_, lam, _, hlam⟩ ↦ ?_⟩
  · rw [← trace_linContinuousFrameOp hB, ha, h0, zero_smul, map_zero]
  · obtain ⟨b, ev, hev0, hevb⟩ := isDiagNonnegSpec_iff.mp hspec
    let i₀ : Fin (Module.finrank 𝕜 V) := ⟨0, hd⟩
    exact ⟨ev i₀, hev0 i₀,
      (smul_left_injective 𝕜 (b.ne_zero i₀) (by simpa [hlam] using (hevb i₀).symm)) ▸ hlam⟩

private lemma linWelch_offDiag {𝕜 V Ω : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [FiniteDimensional 𝕜 V] [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ]
    {ψ : Ω → (V →ₗ[𝕜] 𝕜)} {v : Ω → V} (hd : 0 < Module.finrank 𝕜 V)
    (hΔ : MeasurableSet (Set.diagonal Ω)) (hcompl : 0 < (μ.prod μ) (Set.diagonal Ω)ᶜ)
    (hfin : (μ.prod μ) (Set.diagonal Ω)ᶜ ≠ ⊤) (hB : IsLinContinuousBesselFamily μ ψ v)
    (hint : Integrable (fun p : Ω × Ω ↦ ψ p.1 (v p.2) * ψ p.2 (v p.1)) (μ.prod μ))
    (hspec : IsDiagNonnegSpec (linContinuousFrameOp μ ψ v))
    (hbdd : BddAbove (Function.uncurry (fun α β ↦ ‖ψ α (v β)‖) '' {p : Ω × Ω | p.1 ≠ p.2})) :
    (((RCLike.re (∫ α, ψ α (v α) ∂μ)) ^ 2 / (Module.finrank 𝕜 V : ℝ) -
          ∫ p in Set.diagonal Ω, ‖ψ p.1 (v p.1)‖ ^ 2 ∂(μ.prod μ)) /
        (μ.prod μ).real (Set.diagonal Ω)ᶜ ≤
      continuousOffDiagSup (fun α β ↦ ‖ψ α (v β) * ψ β (v α)‖)) ∧
    (∫ p in Set.diagonal Ω, ‖ψ p.1 (v p.1)‖ ^ 2 ∂(μ.prod μ) ≤
        (RCLike.re (∫ α, ψ α (v α) ∂μ)) ^ 2 / (Module.finrank 𝕜 V : ℝ) →
      Real.sqrt (((RCLike.re (∫ α, ψ α (v α) ∂μ)) ^ 2 / (Module.finrank 𝕜 V : ℝ) -
          ∫ p in Set.diagonal Ω, ‖ψ p.1 (v p.1)‖ ^ 2 ∂(μ.prod μ)) /
        (μ.prod μ).real (Set.diagonal Ω)ᶜ) ≤ continuousOffDiagSup (fun α β ↦ ‖ψ α (v β)‖)) := by
  have hc_pos : 0 < (μ.prod μ).real (Set.diagonal Ω)ᶜ := ENNReal.toReal_pos hcompl.ne' hfin
  have hfun : (fun α β ↦ ‖ψ α (v β) * ψ β (v α)‖) = fun α β ↦ ‖ψ α (v β)‖ * ‖ψ β (v α)‖ := by
    ext; exact norm_mul _ _
  have hbdd_mul := hfun ▸ bddAbove_mul_swap_of_bddAbove (fun _ _ _ ↦ norm_nonneg _) hbdd
  have h1 := (linWelch_core hd hB hint hspec).2.1.trans
    ((RCLike.re_le_norm _).trans (norm_integral_le_integral_norm _))
  rw [← integral_add_compl hΔ hint.norm] at h1
  have hdiag : (∫ p in Set.diagonal Ω, ‖ψ p.1 (v p.2) * ψ p.2 (v p.1)‖ ∂(μ.prod μ)) =
      ∫ p in Set.diagonal Ω, ‖ψ p.1 (v p.1)‖ ^ 2 ∂(μ.prod μ) :=
    setIntegral_congr_fun hΔ fun p hp ↦ by rw [Set.mem_diagonal_iff.mp hp, norm_mul, sq]
  have hoff : (∫ p in (Set.diagonal Ω)ᶜ, ‖ψ p.1 (v p.2) * ψ p.2 (v p.1)‖ ∂(μ.prod μ)) ≤
      (μ.prod μ).real (Set.diagonal Ω)ᶜ *
        continuousOffDiagSup (fun α β ↦ ‖ψ α (v β) * ψ β (v α)‖) := by
    simpa [setIntegral_const, smul_eq_mul] using setIntegral_mono_on hint.norm.integrableOn
      (integrableOn_const hfin) hΔ.compl fun _ hp ↦ le_continuousOffDiagSup hbdd_mul hp
  have hmul : ((RCLike.re (∫ α, ψ α (v α) ∂μ)) ^ 2 / (Module.finrank 𝕜 V : ℝ) -
      ∫ p in Set.diagonal Ω, ‖ψ p.1 (v p.1)‖ ^ 2 ∂(μ.prod μ)) /
      (μ.prod μ).real (Set.diagonal Ω)ᶜ ≤
      continuousOffDiagSup (fun α β ↦ ‖ψ α (v β) * ψ β (v α)‖) := by
    rw [div_le_iff₀ hc_pos]; linarith [hdiag, hoff]
  obtain ⟨α₀, β₀, h₀⟩ := exists_ne_of_compl_diagonal_pos hcompl
  exact ⟨hmul, fun hgap ↦ sqrt_le_of_sq_le (div_nonneg (sub_nonneg.mpr hgap) hc_pos.le)
    ((norm_nonneg _).trans (le_continuousOffDiagSup hbdd h₀))
    (hmul.trans (hfun ▸ continuousOffDiagSup_mul_swap_le_sq ⟨α₀, β₀, h₀⟩
      (fun _ _ _ ↦ norm_nonneg _) hbdd))⟩

private lemma isFiniteMeasure_of_eval_eq_one {𝕜 V Ω : Type*} [RCLike 𝕜] [AddCommGroup V]
    [Module 𝕜 V] [FiniteDimensional 𝕜 V] [MeasurableSpace Ω] {μ : Measure Ω}
    {ψ : Ω → (V →ₗ[𝕜] 𝕜)} {v : Ω → V} (hB : IsLinContinuousBesselFamily μ ψ v)
    (h1 : ∀ α, ψ α (v α) = 1) :
    IsFiniteMeasure μ ∧ RCLike.re (∫ α, ψ α (v α) ∂μ) = μ.real Set.univ := by
  have hfin : IsFiniteMeasure μ := (integrable_const_iff_isFiniteMeasure one_ne_zero).mp
    (by simpa [h1] using integrable_eval_of_isLinContinuousBesselFamily hB)
  have : IsFiniteMeasure μ := hfin
  exact ⟨hfin, by simp [h1, integral_const, RCLike.real_smul_eq_coe_mul]⟩

section BanachWelchTheorems

variable {𝕜 X Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [FiniteDimensional 𝕜 X] [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ]

/-- First-order continuous Banach Welch integral lower bound and equality characterizations. -/
theorem firstOrderContinuous_integral_bound {f : Ω → StrongDual 𝕜 X} {τ : Ω → X}
    (hd : 0 < Module.finrank 𝕜 X) (hB : IsContinuousBesselFamily μ f τ)
    (hint : Integrable (fun p : Ω × Ω ↦ f p.1 (τ p.2) * f p.2 (τ p.1)) (μ.prod μ))
    (hspec : IsDiagNonnegSpec (continuousFrameOp μ f τ).toLinearMap) :
    (∫ p : Ω × Ω, f p.1 (τ p.2) * f p.2 (τ p.1) ∂(μ.prod μ) =
        ∫ β, (∫ α, f α (τ β) * f β (τ α) ∂μ) ∂μ) ∧
      ((RCLike.re (∫ α, f α (τ α) ∂μ)) ^ 2 / (Module.finrank 𝕜 X : ℝ) ≤
        RCLike.re (∫ p : Ω × Ω, f p.1 (τ p.2) * f p.2 (τ p.1) ∂(μ.prod μ))) ∧
      ((RCLike.re (∫ α, f α (τ α) ∂μ)) ^ 2 / (Module.finrank 𝕜 X : ℝ) =
          RCLike.re (∫ p : Ω × Ω, f p.1 (τ p.2) * f p.2 (τ p.1) ∂(μ.prod μ)) ↔
        ∃ a : ℝ, 0 ≤ a ∧ continuousFrameOp μ f τ = (a : 𝕜) • ContinuousLinearMap.id 𝕜 X) ∧
      (∫ α, f α (τ α) ∂μ ≠ 0 → ((RCLike.re (∫ α, f α (τ α) ∂μ)) ^ 2 / (Module.finrank 𝕜 X : ℝ) =
          RCLike.re (∫ p : Ω × Ω, f p.1 (τ p.2) * f p.2 (τ p.1) ∂(μ.prod μ)) ↔
        IsTightContinuousASF μ f τ)) := by
  have hlin : IsLinContinuousBesselFamily μ (fun α ↦ (f α).toLinearMap) τ :=
    fun x φ ↦ hB.1 x φ.toContinuousLinearMap
  obtain ⟨hfub, hle, hsc, hti⟩ :=
    linWelch_core hd hlin hint (toLinearMap_continuousFrameOp hB ▸ hspec)
  refine ⟨hfub, hle, hsc.trans ⟨fun ⟨a, ha0, ha⟩ ↦ ⟨a, ha0, ContinuousLinearMap.ext fun x ↦
      congrArg (fun L : X →ₗ[𝕜] X ↦ L x) ((toLinearMap_continuousFrameOp hB).trans ha)⟩,
    fun ⟨a, ha0, ha⟩ ↦ ⟨a, ha0, (toLinearMap_continuousFrameOp hB).symm.trans
      (congrArg ContinuousLinearMap.toLinearMap ha)⟩⟩, fun htr ↦ (hti htr).trans
    ⟨fun ⟨_, lam, hlam, heq⟩ ↦ ⟨hB, lam, hlam, ContinuousLinearMap.ext fun x ↦
        congrArg (fun L : X →ₗ[𝕜] X ↦ L x) ((toLinearMap_continuousFrameOp hB).trans heq)⟩,
      fun ⟨_, lam, hlam, heq⟩ ↦ ⟨hlin, lam, hlam, (toLinearMap_continuousFrameOp hB).symm.trans
        (congrArg ContinuousLinearMap.toLinearMap heq)⟩⟩⟩

/-- First-order continuous Banach Welch off-diagonal product and correlation bounds. -/
theorem firstOrderContinuous_offDiag_bound {f : Ω → StrongDual 𝕜 X} {τ : Ω → X}
    (hd : 0 < Module.finrank 𝕜 X) (hΔ : MeasurableSet (Set.diagonal Ω))
    (hcompl : 0 < (μ.prod μ) (Set.diagonal Ω)ᶜ) (hfin : (μ.prod μ) (Set.diagonal Ω)ᶜ ≠ ⊤)
    (hB : IsContinuousBesselFamily μ f τ)
    (hint : Integrable (fun p : Ω × Ω ↦ f p.1 (τ p.2) * f p.2 (τ p.1)) (μ.prod μ))
    (hspec : IsDiagNonnegSpec (continuousFrameOp μ f τ).toLinearMap)
    (hbdd : BddAbove (Function.uncurry (fun α β ↦ ‖f α (τ β)‖) '' {p : Ω × Ω | p.1 ≠ p.2})) :
    (((RCLike.re (∫ α, f α (τ α) ∂μ)) ^ 2 / (Module.finrank 𝕜 X : ℝ) -
          ∫ p in Set.diagonal Ω, ‖f p.1 (τ p.1)‖ ^ 2 ∂(μ.prod μ)) /
        (μ.prod μ).real (Set.diagonal Ω)ᶜ ≤
      continuousOffDiagSup (fun α β ↦ ‖f α (τ β) * f β (τ α)‖)) ∧
    (∫ p in Set.diagonal Ω, ‖f p.1 (τ p.1)‖ ^ 2 ∂(μ.prod μ) ≤
        (RCLike.re (∫ α, f α (τ α) ∂μ)) ^ 2 / (Module.finrank 𝕜 X : ℝ) →
      Real.sqrt (((RCLike.re (∫ α, f α (τ α) ∂μ)) ^ 2 / (Module.finrank 𝕜 X : ℝ) -
          ∫ p in Set.diagonal Ω, ‖f p.1 (τ p.1)‖ ^ 2 ∂(μ.prod μ)) /
        (μ.prod μ).real (Set.diagonal Ω)ᶜ) ≤ continuousOffDiagSup (fun α β ↦ ‖f α (τ β)‖)) :=
  linWelch_offDiag hd hΔ hcompl hfin (fun x φ ↦ hB.1 x φ.toContinuousLinearMap) hint
    (toLinearMap_continuousFrameOp hB ▸ hspec) hbdd

/-- Unit-norm zero-trace counterexample on `EuclideanSpace ℝ (Fin 2)` showing equality in
Theorem 4.4 without `IsTightContinuousASF`. -/
theorem firstOrderContinuous_equality_counterexample :
    ∃ (f : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
      (τ : Fin 2 → EuclideanSpace ℝ (Fin 2)), (∀ α, ‖f α‖ = 1 ∧ ‖τ α‖ = 1) ∧
      IsContinuousBesselFamily (Measure.count : Measure (Fin 2)) f τ ∧
      IsDiagNonnegSpec (continuousFrameOp (Measure.count : Measure (Fin 2)) f τ).toLinearMap ∧
      (∫ α : Fin 2, f α (τ α) ∂Measure.count) ^ 2 /
          (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) =
        (∫ p : Fin 2 × Fin 2, f p.1 (τ p.2) * f p.2 (τ p.1)
          ∂((Measure.count : Measure (Fin 2)).prod Measure.count)) ∧
      ¬ IsTightContinuousASF (Measure.count : Measure (Fin 2)) f τ := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let τ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e₀
  let f : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
    fun i ↦ if i = 0 then innerSL ℝ e₀ else -innerSL ℝ e₀
  have hS0 : ∀ x (φ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))),
      φ ((0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) x) =
        ∫ α : Fin 2, f α x * φ (τ α) ∂Measure.count := fun x φ ↦ by
    rw [integral_fintype Integrable.of_finite, Fin.sum_univ_two]; simp [f, τ]
  obtain ⟨hB, hS⟩ := continuousFrameOp_eq_of_forall_dual_eq (fun _ _ ↦ Integrable.of_finite) hS0
  refine ⟨f, τ, fun α ↦ by fin_cases α <;> simp [f, τ, e₀, innerSL_apply_norm], hB,
    hS ▸ isDiagNonnegSpec_zero, ?_, fun ⟨_, lam, hlam, heq⟩ ↦ ?_⟩
  · have h1 : ∫ α : Fin 2, f α (τ α) ∂Measure.count = 0 := by
      rw [integral_fintype Integrable.of_finite, Fin.sum_univ_two]; simp [f, τ]
    have hin : ∀ x : Fin 2, ∫ y : Fin 2, f x (τ y) * f y (τ x) ∂Measure.count = 0 := fun x ↦ by
      rw [integral_fintype Integrable.of_finite, Fin.sum_univ_two]; fin_cases x <;> simp [f, τ]
    rw [h1, MeasureTheory.integral_prod _ Integrable.of_finite]; simp [hin]
  · have happ := congrArg (fun T ↦ T e₀ 0) (hS.symm.trans heq)
    simp [e₀] at happ; exact hlam happ.symm

/-- Normalized first-order continuous Banach Welch bounds under `∀ α, f α (τ α) = 1`. -/
theorem firstOrderContinuous_normalized_bound {f : Ω → StrongDual 𝕜 X} {τ : Ω → X}
    (hd : 0 < Module.finrank 𝕜 X) (hΔ : MeasurableSet (Set.diagonal Ω))
    (hcompl : 0 < (μ.prod μ) (Set.diagonal Ω)ᶜ) (hB : IsContinuousBesselFamily μ f τ)
    (hnorm : ∀ α, f α (τ α) = 1)
    (hint : Integrable (fun p : Ω × Ω ↦ f p.1 (τ p.2) * f p.2 (τ p.1)) (μ.prod μ))
    (hspec : IsDiagNonnegSpec (continuousFrameOp μ f τ).toLinearMap)
    (hbdd : BddAbove (Function.uncurry (fun α β ↦ ‖f α (τ β)‖) '' {p : Ω × Ω | p.1 ≠ p.2})) :
    (((μ.real Set.univ) ^ 2 / (Module.finrank 𝕜 X : ℝ) - (μ.prod μ).real (Set.diagonal Ω)) /
        (μ.prod μ).real (Set.diagonal Ω)ᶜ ≤
      continuousOffDiagSup (fun α β ↦ ‖f α (τ β) * f β (τ α)‖)) ∧
    ((μ.prod μ).real (Set.diagonal Ω) ≤ (μ.real Set.univ) ^ 2 / (Module.finrank 𝕜 X : ℝ) →
      Real.sqrt (((μ.real Set.univ) ^ 2 / (Module.finrank 𝕜 X : ℝ) -
          (μ.prod μ).real (Set.diagonal Ω)) / (μ.prod μ).real (Set.diagonal Ω)ᶜ) ≤
        continuousOffDiagSup (fun α β ↦ ‖f α (τ β)‖)) := by
  obtain ⟨hfin, htr⟩ :=
    isFiniteMeasure_of_eval_eq_one (fun x φ ↦ hB.1 x φ.toContinuousLinearMap) hnorm
  have : IsFiniteMeasure μ := hfin
  have htr' : RCLike.re (∫ α, f α (τ α) ∂μ) = μ.real Set.univ := htr
  have hdiag : (∫ p in Set.diagonal Ω, ‖f p.1 (τ p.1)‖ ^ 2 ∂(μ.prod μ)) =
      (μ.prod μ).real (Set.diagonal Ω) := by simp [hnorm]
  simpa [htr', hdiag] using
    firstOrderContinuous_offDiag_bound hd hΔ hcompl (measure_ne_top _ _) hB hint hspec hbdd

/-- Higher-order continuous Banach Welch integral lower bound and equality characterizations. -/
theorem continuousWelch_integral_bound {f : Ω → StrongDual 𝕜 X} {τ : Ω → X} (m : ℕ)
    (hd : 0 < Module.finrank 𝕜 X)
    (hBm : IsLinContinuousBesselFamily μ
      (fun α ↦ symDualPow (f α) m) (fun α ↦ symTensorPow (τ α) m))
    (hint : Integrable (fun p : Ω × Ω ↦ f p.1 (τ p.2) ^ m * f p.2 (τ p.1) ^ m) (μ.prod μ))
    (hspec : IsDiagNonnegSpec
      (linContinuousFrameOp μ (fun α ↦ symDualPow (f α) m) (fun α ↦ symTensorPow (τ α) m))) :
    (∫ p : Ω × Ω, f p.1 (τ p.2) ^ m * f p.2 (τ p.1) ^ m ∂(μ.prod μ) =
        ∫ β, (∫ α, f α (τ β) ^ m * f β (τ α) ^ m ∂μ) ∂μ) ∧
      ((RCLike.re (∫ α, f α (τ α) ^ m ∂μ)) ^ 2 /
          (Nat.choose (Module.finrank 𝕜 X + m - 1) m : ℝ) ≤
        RCLike.re (∫ p : Ω × Ω, f p.1 (τ p.2) ^ m * f p.2 (τ p.1) ^ m ∂(μ.prod μ))) ∧
      ((RCLike.re (∫ α, f α (τ α) ^ m ∂μ)) ^ 2 /
            (Nat.choose (Module.finrank 𝕜 X + m - 1) m : ℝ) =
          RCLike.re (∫ p : Ω × Ω, f p.1 (τ p.2) ^ m * f p.2 (τ p.1) ^ m ∂(μ.prod μ)) ↔
        ∃ a : ℝ, 0 ≤ a ∧
          linContinuousFrameOp μ (fun α ↦ symDualPow (f α) m) (fun α ↦ symTensorPow (τ α) m) =
            (a : 𝕜) • LinearMap.id) ∧
      (∫ α, f α (τ α) ^ m ∂μ ≠ 0 →
        ((RCLike.re (∫ α, f α (τ α) ^ m ∂μ)) ^ 2 /
              (Nat.choose (Module.finrank 𝕜 X + m - 1) m : ℝ) =
            RCLike.re (∫ p : Ω × Ω, f p.1 (τ p.2) ^ m * f p.2 (τ p.1) ^ m ∂(μ.prod μ)) ↔
          IsTightLinContinuousASF μ (fun α ↦ symDualPow (f α) m)
            (fun α ↦ symTensorPow (τ α) m))) := by
  have hdm : 0 < Module.finrank 𝕜 (SymPow 𝕜 X m) := by
    rw [finrank_symPow]; exact Nat.choose_pos (by omega)
  simpa only [symDualPow_apply_symTensorPow, finrank_symPow] using
    linWelch_core hdm hBm (by simpa using hint) hspec

/-- Higher-order continuous Banach Welch off-diagonal product and correlation bounds. -/
theorem continuousWelch_offDiag_bound {f : Ω → StrongDual 𝕜 X} {τ : Ω → X} (m : ℕ)
    (hd : 0 < Module.finrank 𝕜 X) (hΔ : MeasurableSet (Set.diagonal Ω))
    (hcompl : 0 < (μ.prod μ) (Set.diagonal Ω)ᶜ) (hfin : (μ.prod μ) (Set.diagonal Ω)ᶜ ≠ ⊤)
    (hBm : IsLinContinuousBesselFamily μ
      (fun α ↦ symDualPow (f α) m) (fun α ↦ symTensorPow (τ α) m))
    (hint : Integrable (fun p : Ω × Ω ↦ f p.1 (τ p.2) ^ m * f p.2 (τ p.1) ^ m) (μ.prod μ))
    (hspec : IsDiagNonnegSpec
      (linContinuousFrameOp μ (fun α ↦ symDualPow (f α) m) (fun α ↦ symTensorPow (τ α) m)))
    (hbdd : BddAbove (Function.uncurry (fun α β ↦ ‖f α (τ β)‖ ^ m) '' {p : Ω × Ω | p.1 ≠ p.2})) :
    (((RCLike.re (∫ α, f α (τ α) ^ m ∂μ)) ^ 2 /
            (Nat.choose (Module.finrank 𝕜 X + m - 1) m : ℝ) -
          ∫ p in Set.diagonal Ω, ‖f p.1 (τ p.1)‖ ^ (2 * m) ∂(μ.prod μ)) /
        (μ.prod μ).real (Set.diagonal Ω)ᶜ ≤
      continuousOffDiagSup (fun α β ↦ ‖f α (τ β) * f β (τ α)‖ ^ m)) ∧
    (∫ p in Set.diagonal Ω, ‖f p.1 (τ p.1)‖ ^ (2 * m) ∂(μ.prod μ) ≤
        (RCLike.re (∫ α, f α (τ α) ^ m ∂μ)) ^ 2 /
          (Nat.choose (Module.finrank 𝕜 X + m - 1) m : ℝ) →
      Real.sqrt (((RCLike.re (∫ α, f α (τ α) ^ m ∂μ)) ^ 2 /
            (Nat.choose (Module.finrank 𝕜 X + m - 1) m : ℝ) -
          ∫ p in Set.diagonal Ω, ‖f p.1 (τ p.1)‖ ^ (2 * m) ∂(μ.prod μ)) /
        (μ.prod μ).real (Set.diagonal Ω)ᶜ) ≤ continuousOffDiagSup (fun α β ↦ ‖f α (τ β)‖ ^ m)) := by
  have hdm : 0 < Module.finrank 𝕜 (SymPow 𝕜 X m) := by
    rw [finrank_symPow]; exact Nat.choose_pos (by omega)
  have h := linWelch_offDiag hdm hΔ hcompl hfin hBm
    (by simpa using hint) hspec (by simpa using hbdd)
  have hdiag : (∫ p in Set.diagonal Ω,
      ‖symDualPow (f p.1) m (symTensorPow (τ p.1) m)‖ ^ 2 ∂(μ.prod μ)) =
      ∫ p in Set.diagonal Ω, ‖f p.1 (τ p.1)‖ ^ (2 * m) ∂(μ.prod μ) :=
    setIntegral_congr_fun hΔ fun _ _ ↦ by simp [← pow_mul, mul_comm m 2]
  have hmul_fn : (fun α β ↦ ‖symDualPow (f α) m (symTensorPow (τ β) m) *
      symDualPow (f β) m (symTensorPow (τ α) m)‖) = fun α β ↦ ‖f α (τ β) * f β (τ α)‖ ^ m := by
    ext; simp [norm_mul, mul_pow]
  have hsingle_fn : (fun α β ↦ ‖symDualPow (f α) m (symTensorPow (τ β) m)‖) =
      fun α β ↦ ‖f α (τ β)‖ ^ m := by ext; simp
  rw [hdiag, finrank_symPow, hmul_fn, hsingle_fn] at h
  simpa only [symDualPow_apply_symTensorPow] using h

/-- Normalized higher-order continuous Banach Welch bounds under `∀ α, f α (τ α) = 1`. -/
theorem continuousWelch_normalized_bound {f : Ω → StrongDual 𝕜 X} {τ : Ω → X} (m : ℕ)
    (hd : 0 < Module.finrank 𝕜 X) (hΔ : MeasurableSet (Set.diagonal Ω))
    (hcompl : 0 < (μ.prod μ) (Set.diagonal Ω)ᶜ)
    (hBm : IsLinContinuousBesselFamily μ
      (fun α ↦ symDualPow (f α) m) (fun α ↦ symTensorPow (τ α) m)) (hnorm : ∀ α, f α (τ α) = 1)
    (hint : Integrable (fun p : Ω × Ω ↦ f p.1 (τ p.2) ^ m * f p.2 (τ p.1) ^ m) (μ.prod μ))
    (hspec : IsDiagNonnegSpec
      (linContinuousFrameOp μ (fun α ↦ symDualPow (f α) m) (fun α ↦ symTensorPow (τ α) m)))
    (hbdd : BddAbove (Function.uncurry (fun α β ↦ ‖f α (τ β)‖ ^ m) '' {p : Ω × Ω | p.1 ≠ p.2})) :
    (((μ.real Set.univ) ^ 2 / (Nat.choose (Module.finrank 𝕜 X + m - 1) m : ℝ) -
          (μ.prod μ).real (Set.diagonal Ω)) / (μ.prod μ).real (Set.diagonal Ω)ᶜ ≤
      continuousOffDiagSup (fun α β ↦ ‖f α (τ β) * f β (τ α)‖ ^ m)) ∧
    ((μ.prod μ).real (Set.diagonal Ω) ≤
        (μ.real Set.univ) ^ 2 / (Nat.choose (Module.finrank 𝕜 X + m - 1) m : ℝ) →
      Real.sqrt (((μ.real Set.univ) ^ 2 / (Nat.choose (Module.finrank 𝕜 X + m - 1) m : ℝ) -
          (μ.prod μ).real (Set.diagonal Ω)) / (μ.prod μ).real (Set.diagonal Ω)ᶜ) ≤
        continuousOffDiagSup (fun α β ↦ ‖f α (τ β)‖ ^ m)) := by
  obtain ⟨hfin, htr⟩ := isFiniteMeasure_of_eval_eq_one hBm fun α ↦ by simp [hnorm α]
  have : IsFiniteMeasure μ := hfin
  simp only [symDualPow_apply_symTensorPow] at htr
  have hdiag : (∫ p in Set.diagonal Ω, ‖f p.1 (τ p.1)‖ ^ (2 * m) ∂(μ.prod μ)) =
      (μ.prod μ).real (Set.diagonal Ω) := by simp [hnorm]
  simpa [htr, hdiag] using
    continuousWelch_offDiag_bound m hd hΔ hcompl (measure_ne_top _ _) hBm hint hspec hbdd

/-- Discrete higher-order Banach Welch sum inequality deduced on `(Fin n, Measure.count)`. -/
theorem discreteWelch_of_continuousWelch {n : ℕ} (f : Fin n → StrongDual 𝕜 X) (τ : Fin n → X)
    (m : ℕ) (hd : 0 < Module.finrank 𝕜 X)
    (hspec : IsDiagNonnegSpec
      (linFrameOp (fun j ↦ symDualPow (f j) m) (fun j ↦ symTensorPow (τ j) m))) :
    (RCLike.re (∑ j : Fin n, f j (τ j) ^ m)) ^ 2 /
        (Nat.choose (Module.finrank 𝕜 X + m - 1) m : ℝ) ≤
      RCLike.re (∑ j : Fin n, ∑ k : Fin n, f j (τ k) ^ m * f k (τ j) ^ m) := by
  let μc : Measure (Fin n) := Measure.count
  have hBm : IsLinContinuousBesselFamily μc
      (fun j ↦ symDualPow (f j) m) (fun j ↦ symTensorPow (τ j) m) := fun _ _ ↦ Integrable.of_finite
  have heqOp : linContinuousFrameOp μc
      (fun j ↦ symDualPow (f j) m) (fun j ↦ symTensorPow (τ j) m) =
      linFrameOp (fun j ↦ symDualPow (f j) m) (fun j ↦ symTensorPow (τ j) m) := by
    let b := Module.finBasis 𝕜 (SymPow 𝕜 X m)
    apply b.ext; intro i; apply b.ext_elem; intro k
    have h1 := apply_linContinuousFrameOp hBm (b i) (b.coord k)
    rw [integral_fintype Integrable.of_finite] at h1
    simp only [μc, Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul] at h1
    simpa [Module.Basis.coord_apply, linFrameOp_apply, map_sum, map_smul, smul_eq_mul] using h1
  obtain ⟨hfub, hbound, -, -⟩ :=
    continuousWelch_integral_bound (μ := μc) m hd hBm Integrable.of_finite (heqOp.symm ▸ hspec)
  rw [hfub] at hbound
  have htr : ∫ j : Fin n, f j (τ j) ^ m ∂μc = ∑ j : Fin n, f j (τ j) ^ m := by
    rw [integral_fintype Integrable.of_finite]; simp [μc]
  have hin : ∀ k : Fin n, (∫ j : Fin n, f j (τ k) ^ m * f k (τ j) ^ m ∂μc) =
      ∑ j : Fin n, f j (τ k) ^ m * f k (τ j) ^ m := fun _ ↦ by
    rw [integral_fintype Integrable.of_finite]; simp [μc]
  have hsq : (∫ k : Fin n, (∫ j : Fin n, f j (τ k) ^ m * f k (τ j) ^ m ∂μc) ∂μc) =
      ∑ j : Fin n, ∑ k : Fin n, f j (τ k) ^ m * f k (τ j) ^ m := by
    rw [integral_fintype Integrable.of_finite]; simp_rw [hin]
    simp only [μc, Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
    exact Finset.sum_comm
  simpa [htr, hsq] using hbound

end BanachWelchTheorems

end ContinuousBanachWelch

section ContinuousHilbertWelch

private def finDiff {A : Type*} [CommRing A] : List A → (A → A) → A → A
  | [], F, a => F a
  | b :: bs, F, a => finDiff bs (fun y ↦ F (y + b) - F y) a

private lemma finDiff_add {A : Type*} [CommRing A] (bs : List A) (F G : A → A) (a : A) :
    finDiff bs (fun y ↦ F y + G y) a = finDiff bs F a + finDiff bs G a := by
  induction bs generalizing F G a with
  | nil => rfl
  | cons b bs ih =>
    simpa only [finDiff, show ∀ y, (F (y + b) + G (y + b)) - (F y + G y) =
      (F (y + b) - F y) + (G (y + b) - G y) from fun _ ↦ by ring] using ih _ _ a

private lemma finDiff_const_mul {A : Type*} [CommRing A] (bs : List A) (c : A) (F : A → A)
    (a : A) : finDiff bs (fun y ↦ c * F y) a = c * finDiff bs F a := by
  induction bs generalizing F a with
  | nil => rfl
  | cons _ bs ih => simpa only [finDiff, ← mul_sub] using ih _ a

private lemma finDiff_sum {A ι : Type*} [CommRing A] (bs : List A) (s : Finset ι)
    (F : ι → A → A) (a : A) :
    finDiff bs (fun y ↦ ∑ i ∈ s, F i y) a = ∑ i ∈ s, finDiff bs (F i) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using finDiff_const_mul bs 0 (fun _ ↦ 0) a
  | insert i t hi ih => simp_rw [Finset.sum_insert hi]; rw [finDiff_add, ih]

private lemma finDiff_pow {A : Type*} [CommRing A] :
    ∀ (bs : List A) {k : ℕ}, k ≤ bs.length → ∀ a : A,
      finDiff bs (fun y ↦ y ^ k) a = if k = bs.length then (k.factorial : A) * bs.prod else 0
  | [], k, hk, _ => by obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk; simp [finDiff]
  | b :: bs, k, hk, a => by
      have hexp : (fun y : A ↦ (y + b) ^ k - y ^ k) =
          fun y ↦ ∑ j ∈ Finset.range k, ((k.choose j : A) * b ^ (k - j)) * y ^ j := by
        ext y; rw [add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero,
          mul_one, Nat.cast_one, mul_one, add_sub_cancel_right]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [finDiff, hexp, finDiff_sum]
      rcases lt_or_eq_of_le hk with hlt | rfl
      · simp only [hlt.ne, ↓reduceIte]; exact Finset.sum_eq_zero fun j hj ↦ by
          have hjlt := lt_of_lt_of_le (Finset.mem_range.mp hj) (Nat.lt_succ_iff.mp hlt)
          rw [finDiff_const_mul, finDiff_pow bs hjlt.le a]; simp [hjlt.ne]
      · simp only [List.length_cons, ↓reduceIte, List.prod_cons, Finset.sum_range_succ]
        have h0 : ∑ j ∈ Finset.range bs.length, finDiff bs
            (fun y ↦ (((bs.length + 1).choose j : A) * b ^ (bs.length + 1 - j)) * y ^ j) a = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            rw [finDiff_const_mul, finDiff_pow bs (Finset.mem_range.mp hj).le a]
            simp [(Finset.mem_range.mp hj).ne]
        rw [h0, zero_add, finDiff_const_mul, finDiff_pow bs le_rfl a]
        simp only [↓reduceIte, Nat.choose_succ_self_right, Nat.add_sub_cancel_left, pow_one,
          Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; ring

private lemma span_symTensorPow_eq_top {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (m : ℕ) :
    Submodule.span 𝕜 (Set.range fun x : X ↦ symTensorPow (𝕜 := 𝕜) x m) = ⊤ := by
  let S := Submodule.span 𝕜 (Set.range fun x : X ↦ symTensorPow (𝕜 := 𝕜) x m)
  let S' : Submodule 𝕜 (SymmetricAlgebra 𝕜 X) :=
    S.map (TauCeti.SymmetricAlgebra.homogeneousSubmodule 𝕜 X m).subtype
  have hmem : ∀ (xs : List X) (F : SymmetricAlgebra 𝕜 X → SymmetricAlgebra 𝕜 X),
      (∀ y : X, F (SymmetricAlgebra.ι 𝕜 X y) ∈ S') →
      ∀ y : X, finDiff (xs.map (SymmetricAlgebra.ι 𝕜 X)) F (SymmetricAlgebra.ι 𝕜 X y) ∈ S' := by
    intro xs; induction xs with
    | nil => exact fun _ hF y ↦ hF y
    | cons x xs ih =>
      exact fun F hF y ↦ ih _ (fun z ↦ by simpa [map_add] using S'.sub_mem (hF (z + x)) (hF z)) y
  have htop : TauCeti.SymmetricAlgebra.homogeneousSubmodule 𝕜 X m ≤ S' := by
    rw [TauCeti.SymmetricAlgebra.homogeneousSubmodule_eq_span]; refine Submodule.span_le.mpr ?_
    rintro _ ⟨xs, rfl, rfl⟩
    have h0 := hmem xs (fun z ↦ z ^ xs.length) (fun y ↦ ⟨symTensorPow y xs.length,
      Submodule.subset_span ⟨y, rfl⟩, coe_symTensorPow y xs.length⟩) 0
    let k := (xs.map (SymmetricAlgebra.ι 𝕜 X)).length
    rw [show xs.length = k from (List.length_map _).symm, finDiff_pow _ le_rfl] at h0
    simp only [↓reduceIte] at h0
    have hfac : (k.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hsmul := S'.smul_mem (k.factorial : 𝕜)⁻¹ h0
    have hcast : (k.factorial : SymmetricAlgebra 𝕜 X) =
        algebraMap 𝕜 (SymmetricAlgebra 𝕜 X) (k.factorial : 𝕜) := by simp
    rwa [hcast, ← Algebra.smul_def, smul_smul, inv_mul_cancel₀ hfac, one_smul] at hsmul
  rw [eq_top_iff]; intro u _; obtain ⟨w, hw, hwu⟩ := htop u.2; exact Subtype.ext hwu ▸ hw

private lemma isDiagNonnegSpec_of_weak_integral {𝕜 E Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] [MeasurableSpace Ω] {μ : Measure Ω}
    {T : E →ₗ[𝕜] E} {w : Ω → E}
    (hint : ∀ y : E, Integrable (fun α ↦ ⟪w α, y⟫_𝕜 * ⟪y, w α⟫_𝕜) μ)
    (hinner : ∀ y z : E, ⟪z, T y⟫_𝕜 = ∫ α, ⟪w α, y⟫_𝕜 * ⟪z, w α⟫_𝕜 ∂μ) :
    IsDiagNonnegSpec T := by
  refine isDiagNonnegSpec_of_isPositive ⟨fun y z ↦ ?_, fun y ↦ ?_⟩
  · rw [← inner_conj_symm (T y) z, hinner y z, ← integral_conj]
    exact (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      rw [map_mul, inner_conj_symm, inner_conj_symm, mul_comm])).trans (hinner z y).symm
  · have hre : RCLike.re (∫ α, ⟪w α, y⟫_𝕜 * ⟪y, w α⟫_𝕜 ∂μ) =
        ∫ α, RCLike.re (⟪w α, y⟫_𝕜 * ⟪y, w α⟫_𝕜) ∂μ :=
      (RCLike.reCLM.integral_comp_comm (hint y)).symm
    rw [← inner_conj_symm (T y) y, RCLike.conj_re, hinner y y, hre]
    refine integral_nonneg fun α ↦ ?_; dsimp only
    rw [← inner_conj_symm (w α) y, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    exact pow_nonneg (norm_nonneg _) 2

section Positivity

variable {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [FiniteDimensional 𝕜 H] [MeasurableSpace Ω]

/-- Nonnegative spectral diagonalizability of `continuousFrameOp` on a finite-dimensional Hilbert
space. -/
theorem hilbert_continuousFrameOp_isDiagNonnegSpec {μ : Measure Ω} {τ : Ω → H}
    (hB : IsContinuousBesselFamily μ (fun α ↦ innerSL 𝕜 (τ α)) τ) :
    IsDiagNonnegSpec (continuousFrameOp μ (fun α ↦ innerSL 𝕜 (τ α)) τ).toLinearMap :=
  isDiagNonnegSpec_of_weak_integral (w := τ) (fun y ↦ hB.1 y (innerSL 𝕜 y)) fun y z ↦ by
    simpa only [innerSL_apply_apply, ContinuousLinearMap.coe_coe] using
      apply_continuousFrameOp hB y (innerSL 𝕜 z)

/-- Positivity and nonnegative spectral diagonalizability of the lifted continuous symmetric-power
frame operator on `Sym^m(H)`. -/
theorem hilbert_symPow_linContinuousFrameOp_isDiagNonnegSpec {μ : Measure Ω} {τ : Ω → H} (m : ℕ)
    (hBm : IsLinContinuousBesselFamily μ
      (fun α ↦ symDualPow (innerSL 𝕜 (τ α)) m) (fun α ↦ symTensorPow (τ α) m)) :
    IsDiagNonnegSpec (linContinuousFrameOp μ
      (fun α ↦ symDualPow (innerSL 𝕜 (τ α)) m) (fun α ↦ symTensorPow (τ α) m)) := by
  let e := symPowEuclideanEquiv 𝕜 H m
  let S := linContinuousFrameOp μ
    (fun α ↦ symDualPow (innerSL 𝕜 (τ α)) m) (fun α ↦ symTensorPow (τ α) m)
  have hw : ∀ α y, symDualPow (innerSL 𝕜 (τ α)) m (e.symm y) = ⟪e (symTensorPow (τ α) m), y⟫_𝕜 :=
    fun α y ↦ by
      have h0 := (inner_symPowEuclideanEquiv_symTensorPow m (τ α) (e.symm y)).symm
      rwa [e.apply_symm_apply] at h0
  have hspec := isDiagNonnegSpec_of_weak_integral (T := e.conj S)
    (w := fun α ↦ e (symTensorPow (τ α) m))
    (fun y ↦ (hBm (e.symm y) ((innerSL 𝕜 y).toLinearMap.comp e.toLinearMap)).congr
      (Filter.Eventually.of_forall fun α ↦ by dsimp only; rw [hw α y]; rfl))
    fun y z ↦ by
      have h1 := apply_linContinuousFrameOp hBm (e.symm y)
        ((innerSL 𝕜 z).toLinearMap.comp e.toLinearMap)
      simpa only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        ContinuousLinearMap.coe_coe, innerSL_apply_apply, hw _ y] using h1
  simpa using hspec.conj e.symm

private lemma hilbert_unit_symPow_bessel_and_prod {μ : Measure Ω} {τ : Ω → H}
    (hB : IsContinuousBesselFamily μ (fun α ↦ innerSL 𝕜 (τ α)) τ)
    (hnorm : ∀ α, ‖τ α‖ = 1) (m : ℕ) :
    IsFiniteMeasure μ ∧
      IsLinContinuousBesselFamily μ
        (fun α ↦ symDualPow (innerSL 𝕜 (τ α)) m) (fun α ↦ symTensorPow (τ α) m) ∧
      Integrable (fun p : Ω × Ω ↦
        (innerSL 𝕜 (τ p.1) (τ p.2)) ^ m * (innerSL 𝕜 (τ p.2) (τ p.1)) ^ m) (μ.prod μ) := by
  obtain ⟨hfin, -⟩ := isFiniteMeasure_of_eval_eq_one (fun x φ ↦ hB.1 x φ.toContinuousLinearMap)
    fun α ↦ by simp [inner_self_eq_norm_sq_to_K, hnorm α]
  have : IsFiniteMeasure μ := hfin
  let e := symPowEuclideanEquiv 𝕜 H m
  have hspan_meas : ∀ (c : Ω → 𝕜), (∀ x : H, AEStronglyMeasurable
      (fun α ↦ symDualPow (innerSL 𝕜 (τ α)) m (symTensorPow x m) * c α) μ) →
      ∀ u : SymPow 𝕜 H m, AEStronglyMeasurable
        (fun α ↦ symDualPow (innerSL 𝕜 (τ α)) m u * c α) μ := fun c hc u ↦ by
    have hu : u ∈ Submodule.span 𝕜 (Set.range fun x : H ↦ symTensorPow x m) := by
      rw [span_symTensorPow_eq_top]; trivial
    refine Submodule.span_induction (p := fun u _ ↦ AEStronglyMeasurable
      (fun α ↦ symDualPow (innerSL 𝕜 (τ α)) m u * c α) μ)
      (by rintro _ ⟨x, rfl⟩; exact hc x) (by simpa using aestronglyMeasurable_const)
      (fun _ _ _ _ h₁ h₂ ↦ (h₁.add h₂).congr (Filter.Eventually.of_forall fun _ ↦ by
        dsimp only [Pi.add_apply]; rw [map_add, add_mul]))
      (fun a _ _ h₁ ↦ by simpa only [map_smul, smul_eq_mul, mul_assoc] using h₁.const_mul a) hu
  have hmeas_uv : ∀ u v : SymPow 𝕜 H m, AEStronglyMeasurable
      (fun α ↦ symDualPow (innerSL 𝕜 (τ α)) m u *
        starRingEnd 𝕜 (symDualPow (innerSL 𝕜 (τ α)) m v)) μ := fun u v ↦ by
    have h1 : ∀ y : H, AEStronglyMeasurable (fun α ↦ symDualPow (innerSL 𝕜 (τ α)) m u *
        starRingEnd 𝕜 (symDualPow (innerSL 𝕜 (τ α)) m (symTensorPow y m))) μ := fun y ↦
      hspan_meas _ (fun x ↦ by
        have heq : (fun α ↦ symDualPow (innerSL 𝕜 (τ α)) m (symTensorPow x m) *
            starRingEnd 𝕜 (symDualPow (innerSL 𝕜 (τ α)) m (symTensorPow y m))) =
            (fun α ↦ innerSL 𝕜 (τ α) x * innerSL 𝕜 y (τ α)) ^ m := by
          ext α; simp only [symDualPow_apply_symTensorPow, innerSL_apply_apply, Pi.pow_apply]
          rw [map_pow, inner_conj_symm, ← mul_pow]
        rw [heq]; exact (hB.1 x (innerSL 𝕜 y)).aestronglyMeasurable.pow m) u
    have hswap := hspan_meas (fun α ↦ starRingEnd 𝕜 (symDualPow (innerSL 𝕜 (τ α)) m u))
      (fun y ↦ (RCLike.conjCLE.continuous.comp_aestronglyMeasurable (h1 y)).congr
        (Filter.Eventually.of_forall fun _ ↦ by
          dsimp only [Function.comp_def, RCLike.conjCLE_apply]
          rw [map_mul, RCLike.conj_conj, mul_comm])) v
    exact (RCLike.conjCLE.continuous.comp_aestronglyMeasurable hswap).congr
      (Filter.Eventually.of_forall fun _ ↦ by
        dsimp only [Function.comp_def, RCLike.conjCLE_apply]
        rw [map_mul, RCLike.conj_conj, mul_comm])
  have hBm : IsLinContinuousBesselFamily μ
      (fun α ↦ symDualPow (innerSL 𝕜 (τ α)) m) (fun α ↦ symTensorPow (τ α) m) := fun u φ ↦ by
    let z := (InnerProductSpace.toDual 𝕜 (EuclideanSpace 𝕜 (Sym (Fin (Module.finrank 𝕜 H)) m))).symm
      (φ.comp e.symm.toLinearMap).toContinuousLinearMap
    let v₀ := e.symm z
    have hφ_eq : ∀ α, φ (symTensorPow (τ α) m) =
        starRingEnd 𝕜 (symDualPow (innerSL 𝕜 (τ α)) m v₀) := fun α ↦ by
      have hz : ⟪z, e (symTensorPow (τ α) m)⟫_𝕜 = φ (symTensorPow (τ α) m) := by simp [z]
      rw [← hz, ← inner_conj_symm, show z = e v₀ from (e.apply_symm_apply z).symm,
        inner_symPowEuclideanEquiv_symTensorPow m (τ α) v₀]
    have hw_norm : ∀ α, ‖e (symTensorPow (τ α) m)‖ = 1 := fun α ↦ by
      have h1 := congrArg RCLike.re
        (inner_symPowEuclideanEquiv_symTensorPow (𝕜 := 𝕜) m (τ α) (symTensorPow (𝕜 := 𝕜) (τ α) m))
      have hsq : ‖e (symTensorPow (τ α) m)‖ ^ 2 = 1 := by
        simpa [inner_self_eq_norm_sq_to_K, hnorm α] using h1
      nlinarith [norm_nonneg (e (symTensorPow (τ α) m))]
    refine (integrable_const (‖e u‖ * ‖z‖)).mono'
      (by simpa only [← hφ_eq] using hmeas_uv u v₀) (Filter.Eventually.of_forall fun α ↦ ?_)
    rw [hφ_eq α, ← inner_symPowEuclideanEquiv_symTensorPow m (τ α) u,
      ← inner_symPowEuclideanEquiv_symTensorPow m (τ α) v₀, show e v₀ = z from e.apply_symm_apply z,
      norm_mul, RCLike.norm_conj]
    exact mul_le_mul ((norm_inner_le_norm _ _).trans_eq (by rw [hw_norm α, one_mul]))
      ((norm_inner_le_norm _ _).trans_eq (by rw [hw_norm α, one_mul]))
      (norm_nonneg _) (norm_nonneg _)
  let eH := stdOrthonormalBasis 𝕜 H
  have hexp : ∀ u v : H, ⟪u, v⟫_𝕜 = ∑ i, ⟪u, eH i⟫_𝕜 * ⟪eH i, v⟫_𝕜 := fun u v ↦ by
    conv_lhs => rw [← eH.sum_repr v]
    simp_rw [inner_sum, inner_smul_right, eH.repr_apply_apply, mul_comm]
  have hbase_eq : (fun p : Ω × Ω ↦ ⟪τ p.1, τ p.2⟫_𝕜 * ⟪τ p.2, τ p.1⟫_𝕜) = fun p ↦ ∑ i, ∑ j,
      (innerSL 𝕜 (τ p.1) (eH i) * innerSL 𝕜 (eH j) (τ p.1)) *
        (innerSL 𝕜 (τ p.2) (eH j) * innerSL 𝕜 (eH i) (τ p.2)) := by
    ext ⟨α, β⟩; rw [hexp (τ α) (τ β), hexp (τ β) (τ α), Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [innerSL_apply_apply]; ring
  have hbase_meas : AEStronglyMeasurable
      (fun p : Ω × Ω ↦ ⟪τ p.1, τ p.2⟫_𝕜 * ⟪τ p.2, τ p.1⟫_𝕜) (μ.prod μ) := by
    rw [hbase_eq]
    exact aestronglyMeasurable_finset_sum_fun Finset.univ fun i _ ↦
      aestronglyMeasurable_finset_sum_fun Finset.univ fun j _ ↦
        ((hB.1 (eH i) (innerSL 𝕜 (eH j))).aestronglyMeasurable.comp_fst).mul
          ((hB.1 (eH j) (innerSL 𝕜 (eH i))).aestronglyMeasurable.comp_snd)
  have hpow_meas : AEStronglyMeasurable
      (fun p : Ω × Ω ↦ (innerSL 𝕜 (τ p.1) (τ p.2)) ^ m * (innerSL 𝕜 (τ p.2) (τ p.1)) ^ m)
      (μ.prod μ) := by
    rw [show (fun p : Ω × Ω ↦ (innerSL 𝕜 (τ p.1) (τ p.2)) ^ m * (innerSL 𝕜 (τ p.2) (τ p.1)) ^ m) =
      (fun p : Ω × Ω ↦ ⟪τ p.1, τ p.2⟫_𝕜 * ⟪τ p.2, τ p.1⟫_𝕜) ^ m by ext; simp [← mul_pow]]
    exact hbase_meas.pow m
  refine ⟨hfin, hBm, (integrable_const (1 : ℝ)).mono' hpow_meas
    (Filter.Eventually.of_forall fun p ↦ ?_)⟩
  simp only [innerSL_apply_apply, norm_mul, norm_pow, ← mul_pow]
  refine pow_le_one₀ (by positivity) ?_
  have h1 : ‖⟪τ p.1, τ p.2⟫_𝕜‖ ≤ 1 := (norm_inner_le_norm _ _).trans_eq (by simp [hnorm])
  have h2 : ‖⟪τ p.2, τ p.1⟫_𝕜‖ ≤ 1 := (norm_inner_le_norm _ _).trans_eq (by simp [hnorm])
  simpa using mul_le_mul h1 h2 (norm_nonneg _) zero_le_one

/-- Fubini identity and `2m`-power integral lower bound for a unit-norm continuous Bessel family. -/
theorem continuous_hilbert_welch_integral_bound {μ : Measure Ω} {τ : Ω → H} (m : ℕ)
    (hd : 0 < Module.finrank 𝕜 H)
    (hB : IsContinuousBesselFamily μ (fun α ↦ innerSL 𝕜 (τ α)) τ) (hnorm : ∀ α, ‖τ α‖ = 1) :
    (∫ p : Ω × Ω, ‖⟪τ p.1, τ p.2⟫_𝕜‖ ^ (2 * m) ∂(μ.prod μ) =
        ∫ β, (∫ α, ‖⟪τ α, τ β⟫_𝕜‖ ^ (2 * m) ∂μ) ∂μ) ∧
      (μ.real Set.univ) ^ 2 / (Nat.choose (Module.finrank 𝕜 H + m - 1) m : ℝ) ≤
        ∫ p : Ω × Ω, ‖⟪τ p.1, τ p.2⟫_𝕜‖ ^ (2 * m) ∂(μ.prod μ) := by
  obtain ⟨hfin, hBm, hint⟩ := hilbert_unit_symPow_bessel_and_prod hB hnorm m
  have : IsFiniteMeasure μ := hfin
  obtain ⟨-, hbound, -, -⟩ := continuousWelch_integral_bound m hd hBm hint
    (hilbert_symPow_linContinuousFrameOp_isDiagNonnegSpec m hBm)
  have hterm : ∀ α β : Ω, innerSL 𝕜 (τ α) (τ β) ^ m * innerSL 𝕜 (τ β) (τ α) ^ m =
      ((‖⟪τ α, τ β⟫_𝕜‖ ^ (2 * m) : ℝ) : 𝕜) := fun α β ↦ by
    simp only [innerSL_apply_apply, ← mul_pow]
    rw [← inner_conj_symm (τ β) (τ α), RCLike.mul_conj, ← RCLike.ofReal_pow,
      ← RCLike.ofReal_pow, ← pow_mul]
  have hintR : Integrable (fun p : Ω × Ω ↦ ‖⟪τ p.1, τ p.2⟫_𝕜‖ ^ (2 * m)) (μ.prod μ) :=
    (RCLike.reCLM.integrable_comp hint).congr (Filter.Eventually.of_forall fun p ↦ by
      change RCLike.re (innerSL 𝕜 (τ p.1) (τ p.2) ^ m * innerSL 𝕜 (τ p.2) (τ p.1) ^ m) = _
      rw [hterm, RCLike.ofReal_re])
  have h1 : ∀ α, innerSL 𝕜 (τ α) (τ α) ^ m = (1 : 𝕜) := fun α ↦ by
    simp [inner_self_eq_norm_sq_to_K, hnorm α]
  have htr : RCLike.re (∫ α, innerSL 𝕜 (τ α) (τ α) ^ m ∂μ) = μ.real Set.univ := by
    simp_rw [h1]; simp [integral_const, RCLike.real_smul_eq_coe_mul]
  simp_rw [hterm, integral_ofReal, RCLike.ofReal_re] at hbound; rw [htr] at hbound
  have hfub := MeasureTheory.integral_prod (fun p : Ω × Ω ↦ ‖⟪τ p.1, τ p.2⟫_𝕜‖ ^ (2 * m)) hintR
  dsimp only at hfub
  exact ⟨hfub.trans (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp only; rw [norm_inner_symm]))),
    hbound⟩

/-- Integral, higher-order, and first-order continuous Hilbert Welch bounds. -/
theorem continuous_hilbert_welch_bound {μ : Measure Ω} {τ : Ω → H} (m : ℕ)
    (hd : 0 < Module.finrank 𝕜 H) (hΔ : MeasurableSet (Set.diagonal Ω))
    (hcompl : 0 < (μ.prod μ) (Set.diagonal Ω)ᶜ)
    (hB : IsContinuousBesselFamily μ (fun α ↦ innerSL 𝕜 (τ α)) τ) (hnorm : ∀ α, ‖τ α‖ = 1) :
    ((μ.real Set.univ) ^ 2 / (Nat.choose (Module.finrank 𝕜 H + m - 1) m : ℝ) ≤
        ∫ p : Ω × Ω, ‖⟪τ p.1, τ p.2⟫_𝕜‖ ^ (2 * m) ∂(μ.prod μ)) ∧
      (((μ.real Set.univ) ^ 2 / (Nat.choose (Module.finrank 𝕜 H + m - 1) m : ℝ) -
            (μ.prod μ).real (Set.diagonal Ω)) / (μ.prod μ).real (Set.diagonal Ω)ᶜ ≤
        continuousOffDiagSup (fun α β ↦ ‖⟪τ α, τ β⟫_𝕜‖ ^ (2 * m))) ∧
      (((μ.real Set.univ) ^ 2 / (Module.finrank 𝕜 H : ℝ) -
            (μ.prod μ).real (Set.diagonal Ω)) / (μ.prod μ).real (Set.diagonal Ω)ᶜ ≤
        continuousOffDiagSup (fun α β ↦ ‖⟪τ α, τ β⟫_𝕜‖ ^ 2)) := by
  have hpart : ∀ k : ℕ, ((μ.real Set.univ) ^ 2 / (Nat.choose (Module.finrank 𝕜 H + k - 1) k : ℝ) -
        (μ.prod μ).real (Set.diagonal Ω)) / (μ.prod μ).real (Set.diagonal Ω)ᶜ ≤
      continuousOffDiagSup (fun α β ↦ ‖⟪τ α, τ β⟫_𝕜‖ ^ (2 * k)) := fun k ↦ by
    obtain ⟨hfin, hBk, hintk⟩ := hilbert_unit_symPow_bessel_and_prod hB hnorm k
    have : IsFiniteMeasure μ := hfin
    have hbddk : BddAbove (Function.uncurry (fun α β ↦ ‖innerSL 𝕜 (τ α) (τ β)‖ ^ k) ''
        {p : Ω × Ω | p.1 ≠ p.2}) := ⟨1, fun _ ⟨⟨_, _⟩, _, hr⟩ ↦ hr ▸
      pow_le_one₀ (norm_nonneg _) ((norm_inner_le_norm _ _).trans_eq (by simp [hnorm]))⟩
    have hn := (continuousWelch_normalized_bound k hd hΔ hcompl hBk
      (fun α ↦ by simp [inner_self_eq_norm_sq_to_K, hnorm α]) hintk
      (hilbert_symPow_linContinuousFrameOp_isDiagNonnegSpec k hBk) hbddk).1
    have hfun : (fun α β ↦ ‖innerSL 𝕜 (τ α) (τ β) * innerSL 𝕜 (τ β) (τ α)‖ ^ k) =
        fun α β ↦ ‖⟪τ α, τ β⟫_𝕜‖ ^ (2 * k) := by
      ext α β; simp [norm_inner_symm (τ β) (τ α), ← sq, ← pow_mul]
    exact hfun ▸ hn
  have h1 := hpart 1; rw [Nat.add_sub_cancel, Nat.choose_one_right] at h1
  exact ⟨(continuous_hilbert_welch_integral_bound m hd hB hnorm).2, hpart m, by simpa using h1⟩

end Positivity

/-- Datta–Howard continuous Welch bound on `Projectivization ℂ V` for a unit-norm Bessel family. -/
theorem datta_welch_bound {V H₀ : Type*} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] (H : Submodule ℂ H₀) [FiniteDimensional ℂ H]
    [MeasurableSpace (Projectivization ℂ V)] (μ : Measure (Projectivization ℂ V))
    [IsProbabilityMeasure μ] (τ : Projectivization ℂ V → H)
    (hB : IsContinuousBesselFamily μ (fun α ↦ innerSL ℂ (τ α)) τ)
    (hnorm : ∀ α, ‖(τ α : H₀)‖ = 1) (m : ℕ) :
    (∫ p, ‖⟪(τ p.1 : H₀), (τ p.2 : H₀)⟫_ℂ‖ ^ (2 * m) ∂(μ.prod μ) =
        ∫ β, (∫ α, ‖⟪(τ α : H₀), (τ β : H₀)⟫_ℂ‖ ^ (2 * m) ∂μ) ∂μ) ∧
      1 / (Nat.choose (Module.finrank ℂ H + m - 1) m : ℝ) ≤
        ∫ p, ‖⟪(τ p.1 : H₀), (τ p.2 : H₀)⟫_ℂ‖ ^ (2 * m) ∂(μ.prod μ) := by
  have hne : Nonempty (Projectivization ℂ V) := by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    exact one_ne_zero ((IsProbabilityMeasure.measure_univ (μ := μ)).symm.trans
      (by simp [Set.univ_eq_empty_iff.mpr hemp]))
  obtain ⟨α₀⟩ := hne
  have : Nontrivial H := ⟨⟨τ α₀, 0, fun h0 ↦ by simpa [h0] using hnorm α₀⟩⟩
  simpa [Submodule.coe_inner, probReal_univ] using
    continuous_hilbert_welch_integral_bound m Module.finrank_pos hB fun α ↦ by simpa using hnorm α

/-- Unnormalized counterexample on `Projectivization ℂ V` (`[Nontrivial V]`) with `1/16 < 1`. -/
theorem datta_theorem_counterexample_unnormalized (V : Type*) [AddCommGroup V] [Module ℂ V]
    [Nontrivial V] [MeasurableSpace (Projectivization ℂ V)] :
    ∃ (μ : Measure (Projectivization ℂ V)) (τ : Projectivization ℂ V → (⊤ : Submodule ℂ ℂ)),
      IsProbabilityMeasure μ ∧ IsContinuousASF μ (fun α ↦ innerSL ℂ (τ α)) τ ∧
      ∫ p, ‖⟪(τ p.1 : ℂ), (τ p.2 : ℂ)⟫_ℂ‖ ^ (2 * 1) ∂(μ.prod μ) <
        1 / (Nat.choose (Module.finrank ℂ (⊤ : Submodule ℂ ℂ) + 1 - 1) 1 : ℝ) := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  let μ : Measure (Projectivization ℂ V) := Measure.dirac (Projectivization.mk ℂ v₀ hv₀)
  let e₁ : (⊤ : Submodule ℂ ℂ) := ⟨1, Submodule.mem_top⟩
  let τ : Projectivization ℂ V → (⊤ : Submodule ℂ ℂ) := fun _ ↦ (1 / 2 : ℂ) • e₁
  have hdual : ∀ x (φ : StrongDual ℂ (⊤ : Submodule ℂ ℂ)),
      φ (((1 / 4 : ℂ) • ContinuousLinearMap.id ℂ (⊤ : Submodule ℂ ℂ)) x) =
        ∫ α, innerSL ℂ (τ α) x * φ (τ α) ∂μ := fun x φ ↦ by
    dsimp only [τ]
    rw [integral_const, probReal_univ, one_smul, smul_apply, ContinuousLinearMap.id_apply, map_smul,
      smul_eq_mul]
    have hx : x = (x : ℂ) • e₁ := by ext; simp [e₁]
    conv_lhs => rw [hx]
    rw [innerSL_apply_apply, Submodule.coe_inner, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp only [Submodule.coe_smul, e₁, RCLike.inner_apply, smul_eq_mul, mul_one, map_div₀, map_one,
      map_ofNat]; ring
  obtain ⟨hB, hS⟩ := continuousFrameOp_eq_of_forall_dual_eq
    (fun x φ ↦ integrable_const (innerSL ℂ ((1 / 2 : ℂ) • e₁) x * φ ((1 / 2 : ℂ) • e₁))) hdual
  have htight : IsTightContinuousASF μ (fun α ↦ innerSL ℂ (τ α)) τ := ⟨hB, 1 / 4, by norm_num, hS⟩
  refine ⟨μ, τ, inferInstance, htight.isContinuousASF, ?_⟩
  have hval : ∫ p, ‖⟪(τ p.1 : ℂ), (τ p.2 : ℂ)⟫_ℂ‖ ^ (2 * 1) ∂(μ.prod μ) = 1 / 16 := by
    simp only [τ, e₁, Submodule.coe_smul, smul_eq_mul, mul_one, integral_const, probReal_univ]
    norm_num
  rw [hval, finrank_top, Module.finrank_self]; norm_num

end ContinuousHilbertWelch

section PowerBounds

variable {𝕜 X Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [FiniteDimensional 𝕜 X] [MeasurableSpace Ω]

private lemma rpow_split_sub_one {x : ℝ} (hx : 0 < x) (r : ℝ) : x ^ r = x ^ (r - 1) * x := by
  conv_lhs => rw [show r = (r - 1) + 1 by ring, Real.rpow_add hx, Real.rpow_one]

/-- Continuous `r`-power trace lower bound (`1 ≤ r`). -/
theorem continuous_rpow_trace_ge_one {μ : Measure Ω} {f : Ω → StrongDual 𝕜 X} {τ : Ω → X}
    (hd : 0 < Module.finrank 𝕜 X) (hB : IsContinuousBesselFamily μ f τ)
    (hspec : IsDiagNonnegSpec (continuousFrameOp μ f τ).toLinearMap) {r : ℝ} (hr : 1 ≤ r) :
    (RCLike.re (∫ α, f α (τ α) ∂μ) / (Module.finrank 𝕜 X : ℝ)) ^ r ≤
      rpowTrace (continuousFrameOp μ f τ).toLinearMap hspec r / (Module.finrank 𝕜 X : ℝ) := by
  have hd_pos : (0 : ℝ) < Module.finrank 𝕜 X := Nat.cast_pos.mpr hd
  have h0 : 0 ≤ RCLike.re (∫ α, f α (τ α) ∂μ) :=
    trace_continuousFrameOp hB ▸ re_trace_nonneg_of_isDiagNonnegSpec hspec
  have hj := trace_rpow_le_mul_rpowTrace hspec hd hr; rw [trace_continuousFrameOp hB] at hj
  rw [Real.div_rpow h0 hd_pos.le, div_le_div_iff₀ (Real.rpow_pos_of_pos hd_pos r) hd_pos,
    rpow_split_sub_one hd_pos r]
  linarith [mul_le_mul_of_nonneg_right hj hd_pos.le, show (Module.finrank 𝕜 X : ℝ) ^ (r - 1) *
    rpowTrace (continuousFrameOp μ f τ).toLinearMap hspec r * (Module.finrank 𝕜 X : ℝ) =
    rpowTrace (continuousFrameOp μ f τ).toLinearMap hspec r *
      ((Module.finrank 𝕜 X : ℝ) ^ (r - 1) * (Module.finrank 𝕜 X : ℝ)) by ring]

/-- Continuous `r`-power trace upper bound (`0 < r < 1`). -/
theorem continuous_rpow_trace_lt_one {μ : Measure Ω} {f : Ω → StrongDual 𝕜 X} {τ : Ω → X}
    (hd : 0 < Module.finrank 𝕜 X) (hB : IsContinuousBesselFamily μ f τ)
    (hspec : IsDiagNonnegSpec (continuousFrameOp μ f τ).toLinearMap)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    rpowTrace (continuousFrameOp μ f τ).toLinearMap hspec r / (Module.finrank 𝕜 X : ℝ) ≤
      (RCLike.re (∫ α, f α (τ α) ∂μ) / (Module.finrank 𝕜 X : ℝ)) ^ r := by
  have hd_pos : (0 : ℝ) < Module.finrank 𝕜 X := Nat.cast_pos.mpr hd
  have h0 : 0 ≤ RCLike.re (∫ α, f α (τ α) ∂μ) :=
    trace_continuousFrameOp hB ▸ re_trace_nonneg_of_isDiagNonnegSpec hspec
  have hj := mul_rpowTrace_le_trace_rpow hspec hd hr0 hr1; rw [trace_continuousFrameOp hB] at hj
  rw [Real.div_rpow h0 hd_pos.le, div_le_div_iff₀ hd_pos (Real.rpow_pos_of_pos hd_pos r),
    rpow_split_sub_one hd_pos r]
  linarith [mul_le_mul_of_nonneg_right hj hd_pos.le, show (Module.finrank 𝕜 X : ℝ) ^ (r - 1) *
    rpowTrace (continuousFrameOp μ f τ).toLinearMap hspec r * (Module.finrank 𝕜 X : ℝ) =
    rpowTrace (continuousFrameOp μ f τ).toLinearMap hspec r *
      ((Module.finrank 𝕜 X : ℝ) ^ (r - 1) * (Module.finrank 𝕜 X : ℝ)) by ring]

/-- Normalized continuous `r`-power trace lower bound (`1 ≤ r`, `∀ α, f α (τ α) = 1`). -/
theorem continuous_rpow_trace_normalized_ge_one {μ : Measure Ω} {f : Ω → StrongDual 𝕜 X}
    {τ : Ω → X} (hd : 0 < Module.finrank 𝕜 X) (hμ : 0 < μ Set.univ)
    (hB : IsContinuousBesselFamily μ f τ) (hnorm : ∀ α, f α (τ α) = 1)
    (hspec : IsDiagNonnegSpec (continuousFrameOp μ f τ).toLinearMap) {r : ℝ} (hr : 1 ≤ r) :
    (μ.real Set.univ / (Module.finrank 𝕜 X : ℝ)) ^ (r - 1) ≤
      rpowTrace (continuousFrameOp μ f τ).toLinearMap hspec r / μ.real Set.univ := by
  obtain ⟨hfin, htr⟩ :=
    isFiniteMeasure_of_eval_eq_one (fun x φ ↦ hB.1 x φ.toContinuousLinearMap) hnorm
  have : IsFiniteMeasure μ := hfin
  have htr' : RCLike.re (∫ α, f α (τ α) ∂μ) = μ.real Set.univ := htr
  have hd_pos : (0 : ℝ) < Module.finrank 𝕜 X := Nat.cast_pos.mpr hd
  have hμ_pos : 0 < μ.real Set.univ := ENNReal.toReal_pos hμ.ne' (measure_ne_top μ Set.univ)
  have h := continuous_rpow_trace_ge_one hd hB hspec hr
  rw [htr', rpow_split_sub_one (div_pos hμ_pos hd_pos) r, le_div_iff₀ hd_pos] at h
  rw [le_div_iff₀ hμ_pos]
  linarith [show (μ.real Set.univ / (Module.finrank 𝕜 X : ℝ)) ^ (r - 1) *
      (μ.real Set.univ / (Module.finrank 𝕜 X : ℝ)) * (Module.finrank 𝕜 X : ℝ) =
    (μ.real Set.univ / (Module.finrank 𝕜 X : ℝ)) ^ (r - 1) * μ.real Set.univ by
      field_simp [hd_pos.ne']]

/-- Normalized continuous `r`-power trace upper bound (`0 < r < 1`, `∀ α, f α (τ α) = 1`). -/
theorem continuous_rpow_trace_normalized_lt_one {μ : Measure Ω} {f : Ω → StrongDual 𝕜 X}
    {τ : Ω → X} (hd : 0 < Module.finrank 𝕜 X) (hμ : 0 < μ Set.univ)
    (hB : IsContinuousBesselFamily μ f τ) (hnorm : ∀ α, f α (τ α) = 1)
    (hspec : IsDiagNonnegSpec (continuousFrameOp μ f τ).toLinearMap)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    rpowTrace (continuousFrameOp μ f τ).toLinearMap hspec r / μ.real Set.univ ≤
      (μ.real Set.univ / (Module.finrank 𝕜 X : ℝ)) ^ (r - 1) := by
  obtain ⟨hfin, htr⟩ :=
    isFiniteMeasure_of_eval_eq_one (fun x φ ↦ hB.1 x φ.toContinuousLinearMap) hnorm
  have : IsFiniteMeasure μ := hfin
  have htr' : RCLike.re (∫ α, f α (τ α) ∂μ) = μ.real Set.univ := htr
  have hd_pos : (0 : ℝ) < Module.finrank 𝕜 X := Nat.cast_pos.mpr hd
  have hμ_pos : 0 < μ.real Set.univ := ENNReal.toReal_pos hμ.ne' (measure_ne_top μ Set.univ)
  have h := continuous_rpow_trace_lt_one hd hB hspec hr0 hr1
  rw [htr', rpow_split_sub_one (div_pos hμ_pos hd_pos) r, div_le_iff₀ hd_pos] at h
  rw [div_le_iff₀ hμ_pos]
  linarith [show (μ.real Set.univ / (Module.finrank 𝕜 X : ℝ)) ^ (r - 1) *
      (μ.real Set.univ / (Module.finrank 𝕜 X : ℝ)) * (Module.finrank 𝕜 X : ℝ) =
    (μ.real Set.univ / (Module.finrank 𝕜 X : ℝ)) ^ (r - 1) * μ.real Set.univ by
      field_simp [hd_pos.ne']]

/-- Totalization-free counterexample at `p = 4` without `μ(Ω)^2 / d ≥ (μ × μ)(Δ)`. -/
theorem pwelch_counterexample_p_four :
    ∃ (μ : Measure (Fin 2)) (f : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
      (τ : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      IsFiniteMeasure μ ∧ IsContinuousBesselFamily μ f τ ∧ (∀ α, f α (τ α) = 1) ∧
      0 < (μ.prod μ) (Set.diagonal (Fin 2))ᶜ ∧
      IsDiagNonnegSpec (continuousFrameOp μ f τ).toLinearMap ∧
      (∫ q : Fin 2 × Fin 2, ‖f q.1 (τ q.2) * f q.2 (τ q.1)‖ ^ ((4 : ℝ) / 2) ∂(μ.prod μ)) <
        1 / ((μ.prod μ).real (Set.diagonal (Fin 2))ᶜ) ^ ((4 : ℝ) / 2 - 1) *
          ((μ.real Set.univ) ^ 2 / (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) -
            (μ.prod μ).real (Set.diagonal (Fin 2))) ^ ((4 : ℝ) / 2) +
          (μ.prod μ).real (Set.diagonal (Fin 2)) := by
  let μ : Measure (Fin 2) := (4 : ℝ≥0∞) • Measure.dirac 0 + Measure.dirac 1
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  let τ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i 1
  let f : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := fun i ↦ innerSL ℝ (τ i)
  have hB : IsContinuousBesselFamily μ f τ :=
    isContinuousBesselFamily_of_integrable fun _ _ ↦ Integrable.of_finite
  have hnorm : ∀ α : Fin 2, f α (τ α) = 1 := fun α ↦ by fin_cases α <;> simp [f, τ]
  have hμ : μ {0} = 4 ∧ μ {1} = 1 := ⟨by simp [μ], by simp [μ]⟩
  have hprod : ∀ a b : Fin 2, (μ.prod μ) {(a, b)} = μ {a} * μ {b} := fun a b ↦ by
    rw [show ({(a, b)} : Set (Fin 2 × Fin 2)) = {a} ×ˢ {b} by ext ⟨_, _⟩; simp, Measure.prod_prod]
  have hdiag_enn : (μ.prod μ) (Set.diagonal (Fin 2)) = 17 := by
    rw [show Set.diagonal (Fin 2) = {(0, 0)} ∪ {(1, 1)} by
        ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [Set.diagonal],
      measure_union (Set.disjoint_singleton.mpr (by decide)) (MeasurableSet.singleton _),
      hprod 0 0, hprod 1 1, hμ.1, hμ.2]; norm_num
  have hcompl_enn : (μ.prod μ) (Set.diagonal (Fin 2))ᶜ = 8 := by
    rw [show (Set.diagonal (Fin 2))ᶜ = {(0, 1)} ∪ {(1, 0)} by
        ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [Set.diagonal],
      measure_union (Set.disjoint_singleton.mpr (by decide)) (MeasurableSet.singleton _),
      hprod 0 1, hprod 1 0, hμ.1, hμ.2]; norm_num
  have hint_lhs : (∫ q : Fin 2 × Fin 2, ‖f q.1 (τ q.2) * f q.2 (τ q.1)‖ ^ ((4 : ℝ) / 2)
      ∂(μ.prod μ)) = 17 := by
    rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, show (4 : ℝ) / 2 = (2 : ℝ) by norm_num, Real.rpow_two,
      Measure.real_def, hprod, hμ.1, hμ.2]
    have hf01 : f 0 (τ 1) = 0 := by simp [f, τ, PiLp.inner_apply]
    have hf10 : f 1 (τ 0) = 0 := by simp [f, τ, PiLp.inner_apply]
    simp [hnorm, hf01, hf10]; norm_num
  refine ⟨μ, f, τ, inferInstance, hB, hnorm, by simp [hcompl_enn],
    hilbert_continuousFrameOp_isDiagNonnegSpec hB, ?_⟩
  have hμ_univ : μ.real Set.univ = 5 := by simp [Measure.real_def, μ]; norm_num
  rw [hint_lhs, hμ_univ, Measure.real_def, Measure.real_def, hdiag_enn, hcompl_enn,
    finrank_euclideanSpace, Fintype.card_fin]; norm_num

/-- Continuous `p`-Welch lower bound (`2 < p`) under `(μ × μ).real Δ ≤ μ.real(Ω)^2 / dim(X)`. -/
theorem continuous_p_welch_bound {μ : Measure Ω} [SigmaFinite μ] {f : Ω → StrongDual 𝕜 X}
    {τ : Ω → X} {p : ℝ} (hp : 2 < p) (hd : 0 < Module.finrank 𝕜 X)
    (hΔ : MeasurableSet (Set.diagonal Ω)) (hcompl : 0 < (μ.prod μ) (Set.diagonal Ω)ᶜ)
    (hB : IsContinuousBesselFamily μ f τ) (hnorm : ∀ α, f α (τ α) = 1)
    (hint : Integrable (fun q : Ω × Ω ↦ f q.1 (τ q.2) * f q.2 (τ q.1)) (μ.prod μ))
    (hint_p : Integrable (fun q : Ω × Ω ↦ ‖f q.1 (τ q.2) * f q.2 (τ q.1)‖ ^ (p / 2)) (μ.prod μ))
    (hspec : IsDiagNonnegSpec (continuousFrameOp μ f τ).toLinearMap)
    (hgap : (μ.prod μ).real (Set.diagonal Ω) ≤
      (μ.real Set.univ) ^ 2 / (Module.finrank 𝕜 X : ℝ)) :
    (∫ q : Ω × Ω, ‖f q.1 (τ q.2) * f q.2 (τ q.1)‖ ^ (p / 2) ∂(μ.prod μ) =
        ∫ β, (∫ α, ‖f α (τ β) * f β (τ α)‖ ^ (p / 2) ∂μ) ∂μ) ∧
      1 / ((μ.prod μ).real (Set.diagonal Ω)ᶜ) ^ (p / 2 - 1) *
          ((μ.real Set.univ) ^ 2 / (Module.finrank 𝕜 X : ℝ) -
            (μ.prod μ).real (Set.diagonal Ω)) ^ (p / 2) +
        (μ.prod μ).real (Set.diagonal Ω) ≤
        ∫ q : Ω × Ω, ‖f q.1 (τ q.2) * f q.2 (τ q.1)‖ ^ (p / 2) ∂(μ.prod μ) := by
  obtain ⟨hfin, htr⟩ :=
    isFiniteMeasure_of_eval_eq_one (fun x φ ↦ hB.1 x φ.toContinuousLinearMap) hnorm
  have : IsFiniteMeasure μ := hfin
  let G : Ω × Ω → ℝ := fun q ↦ ‖f q.1 (τ q.2) * f q.2 (τ q.1)‖
  have hfub0 := MeasureTheory.integral_prod (fun q : Ω × Ω ↦ G q ^ (p / 2)) hint_p
  dsimp only [G] at hfub0
  have hfub : (∫ q : Ω × Ω, ‖f q.1 (τ q.2) * f q.2 (τ q.1)‖ ^ (p / 2) ∂(μ.prod μ)) =
      ∫ β, (∫ α, ‖f α (τ β) * f β (τ α)‖ ^ (p / 2) ∂μ) ∂μ :=
    hfub0.trans (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦
      integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp only; rw [mul_comm])))
  have hle := ((htr ▸ (firstOrderContinuous_integral_bound hd hB hint hspec).2.1).trans
    (RCLike.re_le_norm _)).trans (norm_integral_le_integral_norm _)
  rw [← integral_add_compl hΔ hint.norm] at hle
  have hd_val : ∀ r : ℝ, (∫ q in Set.diagonal Ω, G q ^ r ∂(μ.prod μ)) =
      (μ.prod μ).real (Set.diagonal Ω) := fun r ↦ by
    rw [setIntegral_congr_fun hΔ (g := fun _ ↦ (1 : ℝ)) fun q hq ↦ by
      simp [G, Set.mem_diagonal_iff.mp hq, hnorm], setIntegral_const, smul_eq_mul, mul_one]
  have hsplit1 : (μ.real Set.univ) ^ 2 / (Module.finrank 𝕜 X : ℝ) -
      (μ.prod μ).real (Set.diagonal Ω) ≤ ∫ q in (Set.diagonal Ω)ᶜ, G q ∂(μ.prod μ) := by
    have hd1 := hd_val 1; simp only [Real.rpow_one] at hd1; linarith
  have hp_pos : 0 < p := by linarith
  let q' : ℝ := p / (p - 2)
  have hpq : (p / 2).HolderConjugate q' := by
    rw [Real.holderConjugate_iff]; refine ⟨by linarith, ?_⟩
    simp only [q']; field_simp [hp_pos.ne', (sub_pos.mpr hp).ne']; ring
  have hG_memLp : MemLp G (ENNReal.ofReal (p / 2)) ((μ.prod μ).restrict (Set.diagonal Ω)ᶜ) := by
    have hp0 : ENNReal.ofReal (p / 2) ≠ 0 := by simp; linarith
    have hm := hint.norm.aestronglyMeasurable.restrict (s := (Set.diagonal Ω)ᶜ)
    rw [← integrable_norm_rpow_iff hm hp0 ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity)]
    exact hint_p.integrableOn.congr_fun_ae (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only; rw [Real.norm_of_nonneg (norm_nonneg _)])
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Filter.Eventually.of_forall fun _ ↦ zero_le_one) hG_memLp (memLp_const 1)
  simp only [mul_one, Real.one_rpow, setIntegral_const, smul_eq_mul] at hholder
  have hc_pos : 0 < (μ.prod μ).real (Set.diagonal Ω)ᶜ :=
    ENNReal.toReal_pos hcompl.ne' (measure_ne_top _ _)
  have hpow := Real.rpow_le_rpow (z := p / 2) (sub_nonneg.mpr hgap)
    (hsplit1.trans hholder) (by positivity)
  have hexp1 : (1 / (p / 2)) * (p / 2) = 1 := one_div_mul_cancel (by positivity)
  have hexp2 : (1 / q') * (p / 2) = p / 2 - 1 := by
    simp only [q']; field_simp [hp_pos.ne', (sub_pos.mpr hp).ne']
  have hint0 : 0 ≤ ∫ q in (Set.diagonal Ω)ᶜ, G q ^ (p / 2) ∂(μ.prod μ) :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [Real.mul_rpow (Real.rpow_nonneg hint0 _) (Real.rpow_nonneg hc_pos.le _),
    ← Real.rpow_mul hint0, ← Real.rpow_mul hc_pos.le, hexp1, hexp2, Real.rpow_one] at hpow
  have hdiv : 1 / ((μ.prod μ).real (Set.diagonal Ω)ᶜ) ^ (p / 2 - 1) *
      ((μ.real Set.univ) ^ 2 / (Module.finrank 𝕜 X : ℝ) -
        (μ.prod μ).real (Set.diagonal Ω)) ^ (p / 2) ≤
      ∫ q in (Set.diagonal Ω)ᶜ, G q ^ (p / 2) ∂(μ.prod μ) := by
    rw [one_div_mul_eq_div, div_le_iff₀ (Real.rpow_pos_of_pos hc_pos _)]; exact hpow
  refine ⟨hfub, ?_⟩
  rw [← integral_add_compl hΔ hint_p]; linarith [hdiv, hd_val (p / 2)]

end PowerBounds

end Papers.arxiv_2201_00980
