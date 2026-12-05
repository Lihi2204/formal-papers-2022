module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonios Mitsopoulos, Michael Tsamparlis,
   "Quadratic first integrals of constrained autonomous conservative dynamical systems with
   fixed energy", arXiv:2209.04700 (v1), https://arxiv.org/abs/2209.04700, DOI:
   https://doi.org/10.3390/sym14091870. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04700.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Quadratic First Integrals of Constrained Geodesic Equations

Specialization of constrained autonomous conservative dynamical systems to fixed-energy geodesics
(`V = 0`) on smooth finite-dimensional pseudo-Riemannian manifolds `(M, g)`, covering the three
independent QFI families (`Theorem 2`), arbitrary-energy Killing-tensor reductions, null geodesic
collapse (`E₀ = 0`) with a 4D Minkowski proper-CKT witness (`Proposition 3`), and non-null
geodesic characterization (`E₀ ≠ 0`, `Proposition 4`), under standard Lean axioms.

## Main declarations
- `isConstrainedTrajectoryOn_zero_iff`, `isConstrainedQFI_zero_iff`,
  `forall_isConstrainedQFI_zero_iff_geodesic`: geodesic trajectory and QFI characterizations
  (`V = 0`).
- `geodesicQfiTypeOne`, `IsGeodesicTypeOneCondition`, `geodesicQfiTypeTwo`,
  `IsGeodesicTypeTwoCondition`, `geodesicQfiExponential`, `IsGeodesicExponentialCondition`:
  the three constrained geodesic QFI families, equivalence with `Defs`, `IsConstrainedQFI` proofs,
  and arbitrary-`E₀` KT reductions.
- `nullGeodesicQfiOne`, `nullGeodesicQfiTwo`, `nullGeodesicQfiThree`,
  `isConstrainedQFI_nullGeodesicQfiOne`, `isConstrainedQFI_nullGeodesicQfiTwo`,
  `isConstrainedQFI_nullGeodesicQfiThree`, `IsGeodesicTypeOneCondition.collapse_zero`,
  `IsGeodesicTypeTwoCondition.collapse_zero`, `IsGeodesicExponentialCondition.collapse_zero`,
  `properCKTMinkowski4`: null geodesic QFIs (`E₀ = 0`), family collapse, and 4D Minkowski witness.
- `IsNonNullTypeOneCondition`, `IsNonNullTypeTwoCondition`, `IsNonNullExponentialCondition`:
  non-null (`E₀ ≠ 0`) constrained geodesic QFI equivalence and conservation.

## Source correspondence
`main.tex` (`arXiv:2209.04700v1`, Section 5
, lines 496--610): --,
 (-- and
line 546),  (--, line 568), and
 (--).
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Set TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2209_04700

/-! ### 1. Geodesic Specialization (`V = 0`) -/

section GeodesicSpecialization

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

/-- A constrained trajectory at `V = 0` and fixed energy `E₀` is a pseudo-Riemannian geodesic of
`g` satisfying `g(γ', γ') = 2 E₀` along `s`. -/
theorem isConstrainedTrajectoryOn_zero_iff {E₀ : ℝ} {γ : ℝ → M} {s : Set ℝ} :
    IsConstrainedTrajectoryOn g (0 : M → ℝ) E₀ γ s ↔
      g.IsPseudoGeodesicCurveOn γ s ∧
        ∀ t ∈ s,
          g (γ t) (curveVelocityWithin I γ s t) (curveVelocityWithin I γ s t) = 2 * E₀ := by
  rw [isConstrainedTrajectoryOn_iff, isConservativeTrajectoryOn_zero_iff_isPseudoGeodesicCurveOn]
  simp only [totalEnergyAt_apply, Pi.zero_apply, add_zero]
  exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- On an open set `s`, a zero-potential constrained trajectory is a `C²` curve with vanishing
Levi-Civita acceleration and `g(γ', γ') = 2 E₀`. -/
theorem isConstrainedTrajectoryOn_zero_iff_of_isOpen {E₀ : ℝ} {γ : ℝ → M} {s : Set ℝ}
    (hs : IsOpen s) :
    IsConstrainedTrajectoryOn g (0 : M → ℝ) E₀ γ s ↔
      ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s ∧
        (∀ t ∈ s, acceleration g.leviCivitaConnection γ t = 0) ∧
        ∀ t ∈ s, g (γ t) (curveVelocity I γ t) (curveVelocity I γ t) = 2 * E₀ := by
  rw [isConstrainedTrajectoryOn_zero_iff, g.isPseudoGeodesicCurveOn_iff_of_isOpen hs, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun t ht ↦ ?_
  rw [curveVelocityWithin_of_mem_nhds (hs.mem_nhds ht)]

/-- An all-time zero-potential constrained trajectory at energy `E₀` is an all-time geodesic of `g`
with `g(γ', γ') = 2 E₀`. -/
theorem isConstrainedTrajectory_zero_iff {E₀ : ℝ} {γ : ℝ → M} :
    IsConstrainedTrajectory g (0 : M → ℝ) E₀ γ ↔
      g.IsPseudoGeodesicCurve γ ∧
        ∀ t : ℝ, g (γ t) (curveVelocity I γ t) (curveVelocity I γ t) = 2 * E₀ := by
  rw [← isConstrainedTrajectoryOn_univ, isConstrainedTrajectoryOn_zero_iff,
    g.isPseudoGeodesicCurveOn_univ]
  simp only [mem_univ, curveVelocityWithin_univ, forall_true_left]

/-- On a preconnected set `s` containing `t₀`, a pseudo-geodesic satisfies `g(γ', γ') = 2 E₀`
everywhere on `s` iff it does at `t₀`. -/
theorem isConstrainedTrajectoryOn_zero_iff_of_isPreconnected {E₀ : ℝ} {γ : ℝ → M} {s : Set ℝ}
    (hconn : IsPreconnected s) {t₀ : ℝ} (ht₀ : t₀ ∈ s) :
    IsConstrainedTrajectoryOn g (0 : M → ℝ) E₀ γ s ↔
      g.IsPseudoGeodesicCurveOn γ s ∧
        g (γ t₀) (curveVelocityWithin I γ s t₀) (curveVelocityWithin I γ s t₀) = 2 * E₀ := by
  rw [isConstrainedTrajectoryOn_zero_iff]
  refine ⟨fun ⟨hγ, he⟩ ↦ ⟨hγ, he t₀ ht₀⟩, fun ⟨hγ, he₀⟩ ↦ ⟨hγ, fun t ht ↦ ?_⟩⟩
  rw [hγ.apply_curveVelocityWithin_eq_of_isPreconnected hconn ht ht₀, he₀]

/-- A function `I_fn` is a constrained QFI at `V = 0` and energy `E₀` iff it is constant along every
preconnected pseudo-Riemannian geodesic satisfying `g(γ', γ') = 2 E₀`. -/
theorem isConstrainedQFI_zero_iff {E₀ : ℝ} (I_fn : ℝ → Π x : M, TangentSpace I x → ℝ) :
    IsConstrainedQFI g (0 : M → ℝ) E₀ I_fn ↔
      ∀ ⦃γ : ℝ → M⦄ ⦃s : Set ℝ⦄, IsPreconnected s → g.IsPseudoGeodesicCurveOn γ s →
        (∀ t ∈ s,
          g (γ t) (curveVelocityWithin I γ s t) (curveVelocityWithin I γ s t) = 2 * E₀) →
        ∀ ⦃t₁ t₂ : ℝ⦄, t₁ ∈ s → t₂ ∈ s →
          I_fn t₁ (γ t₁) (curveVelocityWithin I γ s t₁) =
            I_fn t₂ (γ t₂) (curveVelocityWithin I γ s t₂) := by
  rw [isConstrainedQFI_iff]
  refine ⟨fun h γ s hconn hγ he t₁ t₂ ht₁ ht₂ ↦
      h hconn (isConstrainedTrajectoryOn_zero_iff.2 ⟨hγ, he⟩) ht₁ ht₂,
    fun h γ s hconn hγ t₁ t₂ ht₁ ht₂ ↦ ?_⟩
  obtain ⟨hg, he⟩ := isConstrainedTrajectoryOn_zero_iff.1 hγ
  exact h hconn hg he ht₁ ht₂

/-- Holding `I_fn` as a constrained geodesic QFI for arbitrary `E₀` is equivalent to `I_fn` being
a first integral of the unconstrained geodesic equations of `g`. -/
theorem forall_isConstrainedQFI_zero_iff_geodesic
    (I_fn : ℝ → Π x : M, TangentSpace I x → ℝ) :
    (∀ E₀ : ℝ, IsConstrainedQFI g (0 : M → ℝ) E₀ I_fn) ↔
      ∀ ⦃γ : ℝ → M⦄ ⦃s : Set ℝ⦄, IsPreconnected s → g.IsPseudoGeodesicCurveOn γ s →
        ∀ ⦃t₁ t₂ : ℝ⦄, t₁ ∈ s → t₂ ∈ s →
          I_fn t₁ (γ t₁) (curveVelocityWithin I γ s t₁) =
            I_fn t₂ (γ t₂) (curveVelocityWithin I γ s t₂) := by
  refine ⟨fun h γ s hconn hγ t₁ t₂ ht₁ ht₂ ↦ ?_,
    fun h E₀ ↦ (isConstrainedQFI_zero_iff I_fn).2 fun γ s hconn hγ _ ↦ h hconn hγ⟩
  let E₀ : ℝ :=
    (1 / 2 : ℝ) * g (γ t₁) (curveVelocityWithin I γ s t₁) (curveVelocityWithin I γ s t₁)
  refine (isConstrainedQFI_zero_iff I_fn).1 (h E₀) hconn hγ (fun t ht ↦ ?_) ht₁ ht₂
  rw [hγ.apply_curveVelocityWithin_eq_of_isPreconnected hconn ht ht₁]; simp only [E₀]; ring

end GeodesicSpecialization

/-! ### 2. Constrained Geodesic QFI Families and Arbitrary-`E₀` Reduction -/

section ConstrainedGeodesicFamilies

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

private theorem symmCovDerivOneForm_finset_sum {ι : Type*} (s : Finset ι)
    {α : ι → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hα : ∀ i ∈ s, ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (α i x))) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (∑ i ∈ s, α i x)) ∧
      ∀ x : M, g.symmCovDerivOneForm (fun y ↦ ∑ i ∈ s, α i y) x =
        ∑ i ∈ s, g.symmCovDerivOneForm (α i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨(Bundle.contMDiff_zeroSection ℝ
        (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)).congr (fun _ ↦ by simp; rfl),
      fun x ↦ by simp only [Finset.sum_empty]; exact g.symmCovDerivOneForm_zero x⟩
  | @insert a s ha ih =>
    have h₁ := hα a (Finset.mem_insert_self a s)
    have h₂ := ih fun i hi ↦ hα i (Finset.mem_insert_of_mem hi)
    refine ⟨(h₁.add_section h₂.1).congr fun x ↦ by simp [Finset.sum_insert ha], fun x ↦ ?_⟩
    have heq : (fun y ↦ ∑ i ∈ insert a s, α i y) = α a + fun y ↦ ∑ i ∈ s, α i y :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [heq, g.symmCovDerivOneForm_add ((h₁ x).mdifferentiableAt (by simp))
      ((h₂.1 x).mdifferentiableAt (by simp)), h₂.2 x, Finset.sum_insert ha]

private theorem symmCovDerivOneForm_finset_sum_smul {n : ℕ} (φ : Fin n → ℝ)
    {L : Fin n → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hL : ∀ k, ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (L k x))) (x : M) (u v : TangentSpace I x) :
    g.symmCovDerivOneForm (fun y ↦ ∑ k : Fin n, φ k • L k y) x u v =
      ∑ k : Fin n, φ k * g.symmCovDerivOneForm (L k) x u v := by
  have hs := (symmCovDerivOneForm_finset_sum g Finset.univ (α := fun k y ↦ φ k • L k y)
    fun k _ ↦ (contMDiff_const (c := φ k)).smul_section (hL k)).2 x
  rw [hs, _root_.sum_apply, _root_.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change g.symmCovDerivOneForm (φ k • L k) x u v = _
  rw [g.symmCovDerivOneForm_const_smul, _root_.smul_apply, _root_.smul_apply, smul_eq_mul]

omit [FiniteDimensional ℝ E] in
private theorem isSmoothTimeDepOneForm_pow_sum {n : ℕ} (q : Fin n → ℕ)
    {L : Fin n → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hL : ∀ k, ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (L k x))) :
    IsSmoothTimeDepOneForm (I := I) (fun t x ↦ ∑ k : Fin n, t ^ q k • L k x) :=
  IsSmoothTimeDepOneForm.finset_sum Finset.univ fun k _ ↦
    IsSmoothTimeDepOneForm.smul_time (by fun_prop) (hL k)

private theorem hasDerivAt_sum_pow_div {n : ℕ} (p : Fin n → ℕ) (hp : ∀ k, 0 < p k)
    (c : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun τ ↦ ∑ k : Fin n, (τ ^ p k / (p k : ℝ)) * c k)
      (∑ k : Fin n, t ^ (p k - 1) * c k) t :=
  HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
    (((hasDerivAt_pow (p k) t).div_const (p k : ℝ)).mul_const (c k)).congr_deriv
      (by have hne : (p k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hp k).ne'; field_simp [hne])

private theorem hasDerivAt_sum_pow {n : ℕ} (q : Fin n → ℕ) (b : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun τ ↦ ∑ k : Fin n, τ ^ q k * b k)
      (∑ k : Fin n, ((q k : ℝ) * t ^ (q k - 1)) * b k) t :=
  HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ (hasDerivAt_pow (q k) t).mul_const (b k)

private theorem mvfderiv_apply_lorentzGrad_zero (L : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (x : M) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ L y (lorentzGrad g (0 : M → ℝ) y)) x u = 0 := by
  have hgrad : lorentzGrad g (0 : M → ℝ) = 0 := lorentzGrad_const g 0
  have h : (fun y ↦ L y (lorentzGrad g (0 : M → ℝ) y)) = fun _ ↦ (0 : ℝ) := by
    funext y; rw [hgrad, Pi.zero_apply, map_zero]
  rw [h, mvfderiv_const, _root_.zero_apply]

/-- **Integral 1** (`I_{(ℓ)1}`) of the constrained geodesic QFI family, indexed by `k : Fin ℓ`
representing `k + 1 ∈ {1, …, ℓ}`. -/
def geodesicQfiTypeOne (ℓ : ℕ)
    (C₀ : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (L : Fin ℓ → (x : M) → TangentSpace I x →L[ℝ] ℝ) (G : M → ℝ) (t : ℝ) (x : M)
    (v : TangentSpace I x) : ℝ :=
  (-∑ k : Fin ℓ, (t ^ (2 * (k.1 + 1)) / (2 * (k.1 + 1) : ℝ)) *
      g.symmCovDerivOneForm (L k) x v v + C₀ x v v) +
    (∑ k : Fin ℓ, t ^ (2 * k.1 + 1) * L k x v) + G x

theorem geodesicQfiTypeOne_def (ℓ : ℕ)
    (C₀ : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (L : Fin ℓ → (x : M) → TangentSpace I x →L[ℝ] ℝ) (G : M → ℝ) :
    geodesicQfiTypeOne g ℓ C₀ L G = fun t x v ↦
      (-∑ k : Fin ℓ, (t ^ (2 * (k.1 + 1)) / (2 * (k.1 + 1) : ℝ)) *
          g.symmCovDerivOneForm (L k) x v v + C₀ x v v) +
        (∑ k : Fin ℓ, t ^ (2 * k.1 + 1) * L k x v) + G x := (rfl)

@[simp, grind =] theorem geodesicQfiTypeOne_apply (ℓ : ℕ)
    (C₀ : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (L : Fin ℓ → (x : M) → TangentSpace I x →L[ℝ] ℝ) (G : M → ℝ) (t : ℝ) (x : M)
    (v : TangentSpace I x) :
    geodesicQfiTypeOne g ℓ C₀ L G t x v =
      (-∑ k : Fin ℓ, (t ^ (2 * (k.1 + 1)) / (2 * (k.1 + 1) : ℝ)) *
          g.symmCovDerivOneForm (L k) x v v + C₀ x v v) +
        (∑ k : Fin ℓ, t ^ (2 * k.1 + 1) * L k x v) + G x := (rfl)

/-- Geometric and differential conditions for **Integral 1** (`geodesicQfiTypeOne`) at energy
`E₀`. -/
structure IsGeodesicTypeOneCondition (E₀ : ℝ) (ℓ : ℕ)
    (C₀ : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (X₀ : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (L Y : Fin ℓ → (x : M) → TangentSpace I x →L[ℝ] ℝ) (G : M → ℝ) : Prop where
  /-- Smoothness of the 1-forms `L_{(2k-1)}`. -/
  smoothL : ∀ k : Fin ℓ, ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
    (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (L k x))
  /-- Smoothness of the scalar `G`. -/
  smoothG : ContMDiff I 𝓘(ℝ) ∞ G
  /-- `C_{(0)ab}` is a second-order CKT with associated 1-form `X_{(0)a}`. -/
  ckt₀ : g.IsConformalKillingTensor2With X₀ C₀
  /-- Each `L_{(2k-1)(a;b)}` is a second-order CKT with associated 1-form `Y_{(2k-1)a}`. -/
  ckt_L : ∀ k : Fin ℓ, g.IsConformalKillingTensor2With (Y k) (g.symmCovDerivOneForm (L k))
  /-- Top-degree condition `E₀ Y_{(2ℓ-1)a} = 0` when `ℓ > 0`. -/
  cond_top : ∀ (hℓ : 0 < ℓ) (x : M) (u : TangentSpace I x),
    E₀ * Y ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩ x u = 0
  /-- Recursive condition `E₀ Y_{(2k-1)a} = (k + 1)(2k + 3) L_{(2k+1)a}` for `k + 1 < ℓ`. -/
  cond_rec : ∀ (k : Fin ℓ) (hk : k.1 + 1 < ℓ) (x : M) (u : TangentSpace I x),
    E₀ * Y k x u = ((k.1 : ℝ) + 1) * (2 * ((k.1 : ℝ) + 1) + 1) * L ⟨k.1 + 1, hk⟩ x u
  /-- Scalar gradient condition `G_{,a} = -2 E₀ X_{(0)a} - L_{(1)a}` (`ℓ > 0`). -/
  cond_G : ∀ (x : M) (u : TangentSpace I x),
    mvfderiv I G x u = -2 * E₀ * X₀ x u - (if h : 0 < ℓ then L ⟨0, h⟩ x u else 0)

/-- **Integral 2** (`I_{(ℓ)2}`) of the constrained geodesic QFI family, indexed by
`k : Fin (ℓ + 1)`. -/
def geodesicQfiTypeTwo (ℓ : ℕ) (L : Fin (ℓ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (t : ℝ) (x : M) (v : TangentSpace I x) : ℝ :=
  ∑ k : Fin (ℓ + 1), (-(t ^ (2 * k.1 + 1) / (2 * k.1 + 1 : ℝ)) *
    g.symmCovDerivOneForm (L k) x v v + t ^ (2 * k.1) * L k x v)

theorem geodesicQfiTypeTwo_def (ℓ : ℕ)
    (L : Fin (ℓ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ) :
    geodesicQfiTypeTwo g ℓ L = fun t x v ↦ ∑ k : Fin (ℓ + 1),
      (-(t ^ (2 * k.1 + 1) / (2 * k.1 + 1 : ℝ)) * g.symmCovDerivOneForm (L k) x v v +
        t ^ (2 * k.1) * L k x v) := (rfl)

@[simp, grind =] theorem geodesicQfiTypeTwo_apply (ℓ : ℕ)
    (L : Fin (ℓ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ) (t : ℝ) (x : M)
    (v : TangentSpace I x) :
    geodesicQfiTypeTwo g ℓ L t x v = ∑ k : Fin (ℓ + 1),
      (-(t ^ (2 * k.1 + 1) / (2 * k.1 + 1 : ℝ)) * g.symmCovDerivOneForm (L k) x v v +
        t ^ (2 * k.1) * L k x v) := (rfl)

/-- Geometric and differential conditions for **Integral 2** (`geodesicQfiTypeTwo`) at energy
`E₀`. -/
structure IsGeodesicTypeTwoCondition (E₀ : ℝ) (ℓ : ℕ)
    (L Y : Fin (ℓ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ) : Prop where
  /-- Smoothness of the 1-forms `L_{(2k)}`. -/
  smoothL : ∀ k : Fin (ℓ + 1), ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
    (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (L k x))
  /-- Each `L_{(2k)(a;b)}` is a second-order CKT with associated 1-form `Y_{(2k)a}`. -/
  ckt_L : ∀ k : Fin (ℓ + 1), g.IsConformalKillingTensor2With (Y k) (g.symmCovDerivOneForm (L k))
  /-- Top-degree condition `E₀ Y_{(2ℓ)a} = 0`. -/
  cond_top : ∀ (x : M) (u : TangentSpace I x), E₀ * Y (Fin.last ℓ) x u = 0
  /-- Recursive condition `E₀ Y_{(2k)a} = (k + 1)(2k + 1) L_{(2k+2)a}` for `k < ℓ`. -/
  cond_rec : ∀ (k : Fin (ℓ + 1)) (hk : k.1 < ℓ) (x : M) (u : TangentSpace I x),
    E₀ * Y k x u =
      ((k.1 : ℝ) + 1) * (2 * (k.1 : ℝ) + 1) * L ⟨k.1 + 1, Nat.succ_lt_succ hk⟩ x u

/-- **Integral 3** (`I_{(e)}`) of the constrained geodesic QFI family. -/
def geodesicQfiExponential (lam : ℝ)
    (L : (x : M) → TangentSpace I x →L[ℝ] ℝ) (t : ℝ) (x : M) (v : TangentSpace I x) : ℝ :=
  Real.exp (lam * t) * (-g.symmCovDerivOneForm L x v v + lam * L x v)

theorem geodesicQfiExponential_def (lam : ℝ) (L : (x : M) → TangentSpace I x →L[ℝ] ℝ) :
    geodesicQfiExponential g lam L = fun t x v ↦
      Real.exp (lam * t) * (-g.symmCovDerivOneForm L x v v + lam * L x v) := (rfl)

@[simp, grind =] theorem geodesicQfiExponential_apply (lam : ℝ)
    (L : (x : M) → TangentSpace I x →L[ℝ] ℝ) (t : ℝ) (x : M) (v : TangentSpace I x) :
    geodesicQfiExponential g lam L t x v =
      Real.exp (lam * t) * (-g.symmCovDerivOneForm L x v v + lam * L x v) := (rfl)

/-- Geometric and differential conditions for **Integral 3** (`geodesicQfiExponential`) at
energy `E₀`. -/
structure IsGeodesicExponentialCondition (E₀ lam : ℝ)
    (L Y : (x : M) → TangentSpace I x →L[ℝ] ℝ) : Prop where
  /-- Nonzero exponential rate `λ ≠ 0`. -/
  lam_ne : lam ≠ 0
  /-- Smoothness of the 1-form `L`. -/
  smoothL : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
    (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (L x))
  /-- `L_{(a;b)}` is a second-order CKT with associated 1-form `Y_a`. -/
  ckt_L : g.IsConformalKillingTensor2With Y (g.symmCovDerivOneForm L)
  /-- Proportionality relation `L_a = (2 E₀ / λ²) Y_a`. -/
  cond_exp : ∀ (x : M) (u : TangentSpace I x), L x u = (2 * E₀ / lam ^ 2) * Y x u

variable {g}

@[simp, grind =] theorem isGeodesicTypeOneCondition_iff {E₀ : ℝ} {ℓ : ℕ}
    {C₀ : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {X₀ : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {L Y : Fin ℓ → (x : M) → TangentSpace I x →L[ℝ] ℝ} {G : M → ℝ} :
    IsGeodesicTypeOneCondition g E₀ ℓ C₀ X₀ L Y G ↔
      (∀ k : Fin ℓ, ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (L k x))) ∧
      ContMDiff I 𝓘(ℝ) ∞ G ∧ g.IsConformalKillingTensor2With X₀ C₀ ∧
      (∀ k : Fin ℓ, g.IsConformalKillingTensor2With (Y k) (g.symmCovDerivOneForm (L k))) ∧
      (∀ (hℓ : 0 < ℓ) (x : M) (u : TangentSpace I x),
        E₀ * Y ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩ x u = 0) ∧
      (∀ (k : Fin ℓ) (hk : k.1 + 1 < ℓ) (x : M) (u : TangentSpace I x),
        E₀ * Y k x u =
          ((k.1 : ℝ) + 1) * (2 * ((k.1 : ℝ) + 1) + 1) * L ⟨k.1 + 1, hk⟩ x u) ∧
      (∀ (x : M) (u : TangentSpace I x),
        mvfderiv I G x u = -2 * E₀ * X₀ x u - (if h : 0 < ℓ then L ⟨0, h⟩ x u else 0)) :=
  ⟨fun h ↦ ⟨h.smoothL, h.smoothG, h.ckt₀, h.ckt_L, h.cond_top, h.cond_rec, h.cond_G⟩,
    fun ⟨hl, hg, hc₀, hcl, ht, hr, hG⟩ ↦ ⟨hl, hg, hc₀, hcl, ht, hr, hG⟩⟩

@[simp, grind =] theorem isGeodesicTypeTwoCondition_iff {E₀ : ℝ} {ℓ : ℕ}
    {L Y : Fin (ℓ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ} :
    IsGeodesicTypeTwoCondition g E₀ ℓ L Y ↔
      (∀ k : Fin (ℓ + 1), ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (L k x))) ∧
      (∀ k : Fin (ℓ + 1), g.IsConformalKillingTensor2With (Y k) (g.symmCovDerivOneForm (L k))) ∧
      (∀ (x : M) (u : TangentSpace I x), E₀ * Y (Fin.last ℓ) x u = 0) ∧
      (∀ (k : Fin (ℓ + 1)) (hk : k.1 < ℓ) (x : M) (u : TangentSpace I x), E₀ * Y k x u =
        ((k.1 : ℝ) + 1) * (2 * (k.1 : ℝ) + 1) * L ⟨k.1 + 1, Nat.succ_lt_succ hk⟩ x u) :=
  ⟨fun h ↦ ⟨h.smoothL, h.ckt_L, h.cond_top, h.cond_rec⟩,
    fun ⟨hl, hcl, ht, hr⟩ ↦ ⟨hl, hcl, ht, hr⟩⟩

@[simp, grind =] theorem isGeodesicExponentialCondition_iff {E₀ lam : ℝ}
    {L Y : (x : M) → TangentSpace I x →L[ℝ] ℝ} :
    IsGeodesicExponentialCondition g E₀ lam L Y ↔
      lam ≠ 0 ∧ ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (L x)) ∧
      g.IsConformalKillingTensor2With Y (g.symmCovDerivOneForm L) ∧
      ∀ (x : M) (u : TangentSpace I x), L x u = (2 * E₀ / lam ^ 2) * Y x u :=
  ⟨fun h ↦ ⟨h.lam_ne, h.smoothL, h.ckt_L, h.cond_exp⟩,
    fun ⟨hl, hs, hc, he⟩ ↦ ⟨hl, hs, hc, he⟩⟩

/-- At zero potential `V = 0`, `geodesicQfiTypeOne` coincides with `qfiTypeOne`. -/
theorem geodesicQfiTypeOne_eq_qfiTypeOne (ℓ : ℕ)
    (C₀ : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (L : Fin ℓ → (x : M) → TangentSpace I x →L[ℝ] ℝ) (G : M → ℝ) :
    geodesicQfiTypeOne g ℓ C₀ L G = qfiTypeOne g (0 : M → ℝ) ℓ C₀ L G := by
  have hgrad : lorentzGrad g (0 : M → ℝ) = 0 := lorentzGrad_const g 0
  funext t x v; simp [hgrad]

/-- At zero potential `V = 0`, `geodesicQfiTypeTwo` coincides with `qfiTypeTwo`. -/
theorem geodesicQfiTypeTwo_eq_qfiTypeTwo (ℓ : ℕ)
    (L : Fin (ℓ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ) :
    geodesicQfiTypeTwo g ℓ L = qfiTypeTwo g (0 : M → ℝ) ℓ L := by
  have hgrad : lorentzGrad g (0 : M → ℝ) = 0 := lorentzGrad_const g 0
  funext t x v; simp [hgrad]

/-- At zero potential `V = 0`, `geodesicQfiExponential` coincides with `qfiExponential`. -/
theorem geodesicQfiExponential_eq_qfiExponential (lam : ℝ)
    (L : (x : M) → TangentSpace I x →L[ℝ] ℝ) :
    geodesicQfiExponential g lam L = qfiExponential g (0 : M → ℝ) lam L := by
  have hgrad : lorentzGrad g (0 : M → ℝ) = 0 := lorentzGrad_const g 0
  funext t x v; simp [hgrad]

/-- Equivalence between `IsGeodesicTypeOneCondition` and `IsTypeOneQFICondition` at `V = 0`. -/
theorem isGeodesicTypeOneCondition_iff_isTypeOneQFICondition (E₀ : ℝ) (ℓ : ℕ)
    (C₀ : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (X₀ : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (L Y : Fin ℓ → (x : M) → TangentSpace I x →L[ℝ] ℝ) (G : M → ℝ) :
    IsGeodesicTypeOneCondition g E₀ ℓ C₀ X₀ L Y G ↔
      IsTypeOneQFICondition g (0 : M → ℝ) E₀ ℓ C₀ X₀ L Y G := by
  have h0 := mvfderiv_apply_lorentzGrad_zero g
  have hgrad : lorentzGrad g (0 : M → ℝ) = 0 := lorentzGrad_const g 0
  refine ⟨fun h ↦ ⟨contMDiff_const, h.smoothL, h.smoothG, h.ckt₀, h.ckt_L,
      fun hℓ x u ↦ ?_, fun k hk x u ↦ ?_, fun x u ↦ ?_⟩,
    fun h ↦ ⟨h.smoothL, h.smoothG, h.ckt₀, h.ckt_L,
      fun hℓ x u ↦ ?_, fun k hk x u ↦ ?_, fun x u ↦ ?_⟩⟩
  · dsimp only; rw [h0, hgrad, Pi.zero_apply, map_zero, Pi.zero_apply]
    linear_combination -2 * h.cond_top hℓ x u
  · rw [h0, hgrad, Pi.zero_apply, map_zero, Pi.zero_apply]
    linear_combination -2 * h.cond_rec k hk x u
  · rw [hgrad, Pi.zero_apply, map_zero, Pi.zero_apply]; linear_combination h.cond_G x u
  · have ht := h.cond_top hℓ x u; dsimp only at ht
    rw [h0, hgrad, Pi.zero_apply, map_zero, Pi.zero_apply] at ht
    linear_combination -(1 / 2 : ℝ) * ht
  · have hr := h.cond_rec k hk x u
    rw [h0, hgrad, Pi.zero_apply, map_zero, Pi.zero_apply] at hr
    linear_combination -(1 / 2 : ℝ) * hr
  · have hG := h.cond_G x u; rw [hgrad, Pi.zero_apply, map_zero, Pi.zero_apply] at hG
    linear_combination hG

/-- Equivalence between `IsGeodesicTypeTwoCondition` and `IsTypeTwoQFICondition` at `V = 0`. -/
theorem isGeodesicTypeTwoCondition_iff_isTypeTwoQFICondition (E₀ : ℝ) (ℓ : ℕ)
    (L Y : Fin (ℓ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ) :
    IsGeodesicTypeTwoCondition g E₀ ℓ L Y ↔
      IsTypeTwoQFICondition g (0 : M → ℝ) E₀ ℓ L Y := by
  have h0 := mvfderiv_apply_lorentzGrad_zero g
  have hgrad : lorentzGrad g (0 : M → ℝ) = 0 := lorentzGrad_const g 0
  refine ⟨fun h ↦ ⟨contMDiff_const, h.smoothL, h.ckt_L, fun x u ↦ ?_, fun k hk x u ↦ ?_⟩,
    fun h ↦ ⟨h.smoothL, h.ckt_L, fun x u ↦ ?_, fun k hk x u ↦ ?_⟩⟩
  · rw [h0, hgrad, Pi.zero_apply, map_zero, Pi.zero_apply]; linear_combination -2 * h.cond_top x u
  · rw [h0, hgrad, Pi.zero_apply, map_zero, Pi.zero_apply]
    linear_combination -2 * h.cond_rec k hk x u
  · have ht := h.cond_top x u; rw [h0, hgrad, Pi.zero_apply, map_zero, Pi.zero_apply] at ht
    linear_combination -(1 / 2 : ℝ) * ht
  · have hr := h.cond_rec k hk x u
    rw [h0, hgrad, Pi.zero_apply, map_zero, Pi.zero_apply] at hr
    linear_combination -(1 / 2 : ℝ) * hr

/-- Equivalence between `IsGeodesicExponentialCondition` and `IsExponentialQFICondition` at
`V = 0`. -/
theorem isGeodesicExponentialCondition_iff_isExponentialQFICondition (E₀ lam : ℝ)
    (L Y : (x : M) → TangentSpace I x →L[ℝ] ℝ) :
    IsGeodesicExponentialCondition g E₀ lam L Y ↔
      IsExponentialQFICondition g (0 : M → ℝ) E₀ lam L Y := by
  have h0 := mvfderiv_apply_lorentzGrad_zero g L
  have hgrad : lorentzGrad g (0 : M → ℝ) = 0 := lorentzGrad_const g 0
  refine ⟨fun h ↦ ⟨h.lam_ne, contMDiff_const, h.smoothL, h.ckt_L, fun x u ↦ ?_⟩,
    fun h ↦ ⟨h.lam_ne, h.smoothL, h.ckt_L, fun x u ↦ ?_⟩⟩
  · have hmul : lam ^ 2 * L x u = 2 * E₀ * Y x u := by rw [h.cond_exp x u]; field_simp [h.lam_ne]
    rw [h0, hgrad, Pi.zero_apply, map_zero, Pi.zero_apply]; linear_combination hmul
  · have he := h.cond_exp x u; rw [h0, hgrad, Pi.zero_apply, map_zero, Pi.zero_apply] at he
    have hmul : lam ^ 2 * L x u = 2 * E₀ * Y x u := by linear_combination he
    calc L x u = (lam ^ 2 * L x u) / lam ^ 2 := by field_simp [h.lam_ne]
      _ = (2 * E₀ / lam ^ 2) * Y x u := by rw [hmul]; ring

section FamilyProofs

variable {E₀ lam : ℝ} {ℓ : ℕ}
  {C₀ : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
  {X₀ : (x : M) → TangentSpace I x →L[ℝ] ℝ}
  {L Y : Fin ℓ → (x : M) → TangentSpace I x →L[ℝ] ℝ} {G : M → ℝ}

/-- Every **Integral 1** solution satisfies the direct-method PDE system at `V = 0`. -/
theorem IsGeodesicTypeOneCondition.isDirectQFISolution
    (h : IsGeodesicTypeOneCondition g E₀ ℓ C₀ X₀ L Y G) :
    IsDirectQFISolution g (0 : M → ℝ) E₀
      (fun t x ↦ C₀ x - ∑ k : Fin ℓ, (t ^ (2 * (k.1 + 1)) / (2 * (k.1 + 1) : ℝ)) •
        g.symmCovDerivOneForm (L k) x)
      (fun t x ↦ ∑ k : Fin ℓ, t ^ (2 * k.1 + 1) • L k x) (fun _ x ↦ G x) (fun _ _ ↦ 0)
      (fun t x ↦ X₀ x - ∑ k : Fin ℓ, (t ^ (2 * (k.1 + 1)) / (2 * (k.1 + 1) : ℝ)) • Y k x) := by
  let K₂ : ℝ → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ := fun t x ↦
    C₀ x - ∑ k : Fin ℓ, (t ^ (2 * (k.1 + 1)) / (2 * (k.1 + 1) : ℝ)) •
      g.symmCovDerivOneForm (L k) x
  let K₁ : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ :=
    fun t x ↦ ∑ k : Fin ℓ, t ^ (2 * k.1 + 1) • L k x
  have hK₂ : IsSmoothTimeDepBilin (I := I) K₂ :=
    (IsSmoothTimeDepBilin.const h.ckt₀.contMDiff).sub (IsSmoothTimeDepBilin.finset_sum
      Finset.univ fun k _ ↦ IsSmoothTimeDepBilin.smul_time (by fun_prop) (h.ckt_L k).contMDiff)
  have hK₁ : IsSmoothTimeDepOneForm (I := I) K₁ :=
    isSmoothTimeDepOneForm_pow_sum (fun k : Fin ℓ ↦ 2 * k.1 + 1) h.smoothL
  have hX : IsSmoothTimeDepOneForm (I := I) (fun t x ↦ X₀ x - ∑ k : Fin ℓ,
      (t ^ (2 * (k.1 + 1)) / (2 * (k.1 + 1) : ℝ)) • Y k x) :=
    (IsSmoothTimeDepOneForm.const h.ckt₀.contMDiff_associated).sub
      (IsSmoothTimeDepOneForm.finset_sum Finset.univ fun k _ ↦
        IsSmoothTimeDepOneForm.smul_time (by fun_prop) (h.ckt_L k).contMDiff_associated)
  have hgrad : lorentzGrad g (0 : M → ℝ) = 0 := lorentzGrad_const g 0
  refine ⟨hK₂, hK₁, IsSmoothTimeDepScalar.const h.smoothG, IsSmoothTimeDepScalar.zero, hX,
    fun t x u v ↦ ?_, fun t ↦ ?_, fun t x u v ↦ ?_, fun t x u ↦ ?_, fun _ _ ↦ by simp [hgrad]⟩
  · simp only [_root_.sub_apply, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
      h.ckt₀.isSymm x u v]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [g.symmCovDerivOneForm_comm]
  · exact h.ckt₀.sub (g.isConformalKillingTensor2With_finset_sum Finset.univ fun k _ ↦
      (h.ckt_L k).const_smul (t ^ (2 * (k.1 + 1)) / (2 * (k.1 + 1) : ℝ)))
  · rw [hK₂.timeDeriv_apply t x u v,
      symmCovDerivOneForm_finset_sum_smul g (fun k ↦ t ^ (2 * k.1 + 1)) h.smoothL x u v]
    have hcast : ∀ k : Fin ℓ, (2 * (k.1 + 1) : ℝ) = ((2 * (k.1 + 1) : ℕ) : ℝ) :=
      fun _ ↦ by push_cast; ring
    have hfun : (fun τ ↦ K₂ τ x u v) = fun τ ↦ C₀ x u v - ∑ k : Fin ℓ,
        (τ ^ (2 * (k.1 + 1)) / ((2 * (k.1 + 1) : ℕ) : ℝ)) *
          g.symmCovDerivOneForm (L k) x u v := by
      funext τ; simp only [K₂, _root_.sub_apply, _root_.sum_apply, _root_.smul_apply,
        smul_eq_mul, hcast]
    have hderiv := (hasDerivAt_sum_pow_div (fun k : Fin ℓ ↦ 2 * (k.1 + 1))
      (fun _ ↦ by positivity) (fun k ↦ g.symmCovDerivOneForm (L k) x u v) t).const_sub (C₀ x u v)
    have hpow : ∀ k : Fin ℓ, 2 * (k.1 + 1) - 1 = 2 * k.1 + 1 := fun k ↦ by omega
    rw [hfun, hderiv.deriv]; simp only [hpow, zero_mul, sub_neg_eq_add, zero_add]
  · rw [hK₁.timeDeriv_apply t x u]
    have hfun : (fun τ ↦ K₁ τ x u) = fun τ ↦ ∑ k : Fin ℓ, τ ^ (2 * k.1 + 1) * L k x u := by
      funext τ; simp [K₁, _root_.sum_apply]
    have hderiv := hasDerivAt_sum_pow (fun k : Fin ℓ ↦ 2 * k.1 + 1) (fun k ↦ L k x u) t
    have htele : ∑ k : Fin ℓ, (2 * E₀ * (t ^ (2 * (k.1 + 1)) / (2 * (k.1 + 1) : ℝ))) * Y k x u -
        ∑ k : Fin ℓ, ((2 * k.1 + 1 : ℝ) * t ^ (2 * k.1)) * L k x u =
        -(if h0 : 0 < ℓ then L ⟨0, h0⟩ x u else 0) := by
      cases ℓ with
      | zero => simp
      | succ m =>
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
        have hlast : (2 * E₀ * (t ^ (2 * ((Fin.last m).1 + 1)) /
              (2 * ((Fin.last m).1 + 1) : ℝ))) * Y (Fin.last m) x u = 0 := by
          have htop := h.cond_top (Nat.succ_pos m) x u
          rw [show (⟨m + 1 - 1, Nat.sub_lt (Nat.succ_pos m) Nat.one_pos⟩ : Fin (m + 1)) =
              Fin.last m by ext; simp] at htop
          linear_combination
            (2 * (t ^ (2 * ((Fin.last m).1 + 1)) / (2 * ((Fin.last m).1 + 1) : ℝ))) * htop
        have hpair : ∑ i : Fin m, (2 * E₀ * (t ^ (2 * (i.castSucc.1 + 1)) /
              (2 * (i.castSucc.1 + 1) : ℝ))) * Y i.castSucc x u =
            ∑ i : Fin m, ((2 * (i.succ.1 : ℝ) + 1) * t ^ (2 * i.succ.1)) * L i.succ x u :=
          Finset.sum_congr rfl fun i _ ↦ by
            have hrec := h.cond_rec i.castSucc (Nat.succ_lt_succ i.isLt) x u
            rw [show (⟨i.castSucc.1 + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (m + 1)) = i.succ from rfl,
              Fin.val_castSucc] at hrec
            have hne : (i.1 : ℝ) + 1 ≠ 0 := by positivity
            calc _ = (2 * (t ^ (2 * (i.1 + 1)) / (2 * ((i.1 : ℝ) + 1)))) *
                  (E₀ * Y i.castSucc x u) := by simp only [Fin.val_castSucc]; ring
              _ = _ := by rw [hrec]; simp only [Fin.val_succ]; push_cast; field_simp [hne]
        have h0eq : (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) = 0 := rfl
        rw [hlast, add_zero, hpair]
        simp only [Nat.succ_pos, ↓reduceDIte, h0eq, Fin.val_zero, mul_zero, pow_zero, mul_one]; ring
    have hexp : ∀ k : Fin ℓ, (↑(2 * k.1 + 1) : ℝ) * t ^ (2 * k.1 + 1 - 1) =
        (2 * (k.1 : ℝ) + 1) * t ^ (2 * k.1) := fun k ↦ by
      rw [show 2 * k.1 + 1 - 1 = 2 * k.1 by omega]; push_cast; ring
    rw [hfun, hderiv.deriv, h.cond_G x u, hgrad]
    simp only [hexp, Pi.zero_apply, map_zero, mul_zero, zero_add, zero_sub, _root_.sub_apply,
      _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
    have hsplit : 2 * -E₀ * (X₀ x u - ∑ i : Fin ℓ,
          t ^ (2 * (i.1 + 1)) / (2 * (i.1 + 1) : ℝ) * Y i x u) =
        -2 * E₀ * X₀ x u + ∑ k : Fin ℓ,
          (2 * E₀ * (t ^ (2 * (k.1 + 1)) / (2 * (k.1 + 1) : ℝ))) * Y k x u := by
      rw [mul_sub, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun k _ ↦ by ring)
    rw [hsplit]; linarith

/-- **Integral 1** (`geodesicQfiTypeOne`) is a constrained QFI at `V = 0` and energy `E₀`. -/
theorem IsGeodesicTypeOneCondition.isConstrainedQFI
    (h : IsGeodesicTypeOneCondition g E₀ ℓ C₀ X₀ L Y G) :
    IsConstrainedQFI g (0 : M → ℝ) E₀ (geodesicQfiTypeOne g ℓ C₀ L G) := by
  have heq : evalQuadraticForm (I := I)
      (fun t x ↦ C₀ x - ∑ k : Fin ℓ, (t ^ (2 * (k.1 + 1)) / (2 * (k.1 + 1) : ℝ)) •
        g.symmCovDerivOneForm (L k) x)
      (fun t x ↦ ∑ k : Fin ℓ, t ^ (2 * k.1 + 1) • L k x) (fun _ x ↦ G x) =
      geodesicQfiTypeOne g ℓ C₀ L G := by funext t x v; simp [evalQuadraticForm_apply]; ring
  exact heq ▸ h.isDirectQFISolution.isConstrainedQFI

/-- Specialization of `IsTypeOneQFICondition` at `V = 0` yields a constrained geodesic QFI. -/
theorem isTypeOneQFICondition_zero_isConstrainedQFI
    (h : IsTypeOneQFICondition g (0 : M → ℝ) E₀ ℓ C₀ X₀ L Y G) :
    IsConstrainedQFI g (0 : M → ℝ) E₀ (qfiTypeOne g (0 : M → ℝ) ℓ C₀ L G) := by
  rw [← geodesicQfiTypeOne_eq_qfiTypeOne]
  exact ((isGeodesicTypeOneCondition_iff_isTypeOneQFICondition E₀ ℓ C₀ X₀ L Y G).2
    h).isConstrainedQFI

/-- Every **Integral 2** solution satisfies the direct-method PDE system at `V = 0`. -/
theorem IsGeodesicTypeTwoCondition.isDirectQFISolution
    {L Y : Fin (ℓ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (h : IsGeodesicTypeTwoCondition g E₀ ℓ L Y) :
    IsDirectQFISolution g (0 : M → ℝ) E₀
      (fun t x ↦ -∑ k : Fin (ℓ + 1), (t ^ (2 * k.1 + 1) / (2 * k.1 + 1 : ℝ)) •
        g.symmCovDerivOneForm (L k) x)
      (fun t x ↦ ∑ k : Fin (ℓ + 1), t ^ (2 * k.1) • L k x) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (fun t x ↦ -∑ k : Fin (ℓ + 1), (t ^ (2 * k.1 + 1) / (2 * k.1 + 1 : ℝ)) • Y k x) := by
  let K₂ : ℝ → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ := fun t x ↦
    -∑ k : Fin (ℓ + 1), (t ^ (2 * k.1 + 1) / (2 * k.1 + 1 : ℝ)) • g.symmCovDerivOneForm (L k) x
  let K₁ : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ :=
    fun t x ↦ ∑ k : Fin (ℓ + 1), t ^ (2 * k.1) • L k x
  have hK₂ : IsSmoothTimeDepBilin (I := I) K₂ := (IsSmoothTimeDepBilin.finset_sum Finset.univ
    fun k _ ↦ IsSmoothTimeDepBilin.smul_time (by fun_prop) (h.ckt_L k).contMDiff).neg
  have hK₁ : IsSmoothTimeDepOneForm (I := I) K₁ :=
    isSmoothTimeDepOneForm_pow_sum (fun k : Fin (ℓ + 1) ↦ 2 * k.1) h.smoothL
  have hX : IsSmoothTimeDepOneForm (I := I) (fun t x ↦ -∑ k : Fin (ℓ + 1),
      (t ^ (2 * k.1 + 1) / (2 * k.1 + 1 : ℝ)) • Y k x) :=
    (IsSmoothTimeDepOneForm.finset_sum Finset.univ fun k _ ↦
      IsSmoothTimeDepOneForm.smul_time (by fun_prop) (h.ckt_L k).contMDiff_associated).neg
  have hgrad : lorentzGrad g (0 : M → ℝ) = 0 := lorentzGrad_const g 0
  refine ⟨hK₂, hK₁, IsSmoothTimeDepScalar.zero, IsSmoothTimeDepScalar.zero, hX,
    fun t x u v ↦ ?_, fun t ↦ ?_, fun t x u v ↦ ?_, fun t x u ↦ ?_, fun _ _ ↦ by simp [hgrad]⟩
  · simp only [_root_.neg_apply, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [g.symmCovDerivOneForm_comm]
  · exact (g.isConformalKillingTensor2With_finset_sum Finset.univ fun k _ ↦
      (h.ckt_L k).const_smul (t ^ (2 * k.1 + 1) / (2 * k.1 + 1 : ℝ))).neg
  · rw [hK₂.timeDeriv_apply t x u v,
      symmCovDerivOneForm_finset_sum_smul g (fun k ↦ t ^ (2 * k.1)) h.smoothL x u v]
    have hcast : ∀ k : Fin (ℓ + 1), (2 * k.1 + 1 : ℝ) = ((2 * k.1 + 1 : ℕ) : ℝ) :=
      fun _ ↦ by push_cast; ring
    have hfun : (fun τ ↦ K₂ τ x u v) = -fun τ ↦ ∑ k : Fin (ℓ + 1),
        (τ ^ (2 * k.1 + 1) / ((2 * k.1 + 1 : ℕ) : ℝ)) * g.symmCovDerivOneForm (L k) x u v := by
      funext τ; simp only [K₂, _root_.neg_apply, _root_.sum_apply, _root_.smul_apply,
        smul_eq_mul, hcast]; rfl
    have hderiv := (hasDerivAt_sum_pow_div (fun k : Fin (ℓ + 1) ↦ 2 * k.1 + 1)
      (fun _ ↦ by positivity) (fun k ↦ g.symmCovDerivOneForm (L k) x u v) t).neg
    have hpow : ∀ k : Fin (ℓ + 1), 2 * k.1 + 1 - 1 = 2 * k.1 := fun _ ↦ by omega
    rw [hfun, hderiv.deriv]; simp only [hpow, zero_mul, sub_neg_eq_add, zero_add]
  · rw [hK₁.timeDeriv_apply t x u]
    have hfun : (fun τ ↦ K₁ τ x u) = fun τ ↦ ∑ k : Fin (ℓ + 1), τ ^ (2 * k.1) * L k x u := by
      funext τ; simp [K₁, _root_.sum_apply]
    have hderiv := hasDerivAt_sum_pow (fun k : Fin (ℓ + 1) ↦ 2 * k.1) (fun k ↦ L k x u) t
    have htele : ∑ k : Fin (ℓ + 1), (2 * E₀ * (t ^ (2 * k.1 + 1) / (2 * k.1 + 1 : ℝ))) * Y k x u -
        ∑ k : Fin (ℓ + 1), ((2 * k.1 : ℝ) * t ^ (2 * k.1 - 1)) * L k x u = 0 := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
      simp only [Fin.val_castSucc, Fin.val_last, Fin.val_zero, Fin.val_succ, Nat.cast_zero,
        mul_zero, zero_mul, zero_add]
      have hlast : (2 * E₀ * (t ^ (2 * ℓ + 1) / (2 * (ℓ : ℝ) + 1))) * Y (Fin.last ℓ) x u = 0 := by
        linear_combination (2 * (t ^ (2 * ℓ + 1) / (2 * (ℓ : ℝ) + 1))) * h.cond_top x u
      have hpair : ∑ i : Fin ℓ, (2 * E₀ * (t ^ (2 * i.1 + 1) / (2 * (i.1 : ℝ) + 1))) *
            Y i.castSucc x u =
          ∑ i : Fin ℓ, ((2 * (↑(i.1 + 1) : ℝ)) * t ^ (2 * (i.1 + 1) - 1)) * L i.succ x u :=
        Finset.sum_congr rfl fun i _ ↦ by
          have hrec := h.cond_rec i.castSucc i.isLt x u
          rw [show (⟨i.castSucc.1 + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (ℓ + 1)) = i.succ from rfl,
            Fin.val_castSucc] at hrec
          have hne : 2 * (i.1 : ℝ) + 1 ≠ 0 := by positivity
          have hexp : 2 * (i.1 + 1) - 1 = 2 * i.1 + 1 := by omega
          calc _ = (2 * (t ^ (2 * i.1 + 1) / (2 * (i.1 : ℝ) + 1))) *
                (E₀ * Y i.castSucc x u) := by ring
            _ = _ := by rw [hrec, hexp]; push_cast; field_simp [hne]
      rw [hlast, add_zero, hpair, sub_self]
    have hcast : ∀ k : Fin (ℓ + 1), (↑(2 * k.1) : ℝ) = 2 * (k.1 : ℝ) := fun _ ↦ by push_cast; rfl
    rw [hfun, hderiv.deriv, mvfderiv_const, _root_.zero_apply, hgrad]
    simp only [hcast, Pi.zero_apply, map_zero, mul_zero, zero_sub, _root_.neg_apply,
      _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
    have hsum : 2 * -E₀ * (-∑ k : Fin (ℓ + 1),
          (t ^ (2 * k.1 + 1) / (2 * k.1 + 1 : ℝ)) * Y k x u) =
        ∑ k : Fin (ℓ + 1), (2 * E₀ * (t ^ (2 * k.1 + 1) / (2 * k.1 + 1 : ℝ))) * Y k x u := by
      rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [zero_add, hsum]; linarith

/-- **Integral 2** (`geodesicQfiTypeTwo`) is a constrained QFI at `V = 0` and energy `E₀`. -/
theorem IsGeodesicTypeTwoCondition.isConstrainedQFI
    {L Y : Fin (ℓ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (h : IsGeodesicTypeTwoCondition g E₀ ℓ L Y) :
    IsConstrainedQFI g (0 : M → ℝ) E₀ (geodesicQfiTypeTwo g ℓ L) := by
  have heq : evalQuadraticForm (I := I)
      (fun t x ↦ -∑ k : Fin (ℓ + 1), (t ^ (2 * k.1 + 1) / (2 * k.1 + 1 : ℝ)) •
        g.symmCovDerivOneForm (L k) x)
      (fun t x ↦ ∑ k : Fin (ℓ + 1), t ^ (2 * k.1) • L k x) (fun _ _ ↦ 0) =
      geodesicQfiTypeTwo g ℓ L := by
    funext t x v; simp only [evalQuadraticForm_apply, _root_.neg_apply, _root_.sum_apply,
      _root_.smul_apply, smul_eq_mul, add_zero, geodesicQfiTypeTwo_apply,
      ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  exact heq ▸ h.isDirectQFISolution.isConstrainedQFI

/-- Specialization of `IsTypeTwoQFICondition` at `V = 0` yields a constrained geodesic QFI. -/
theorem isTypeTwoQFICondition_zero_isConstrainedQFI
    {L Y : Fin (ℓ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (h : IsTypeTwoQFICondition g (0 : M → ℝ) E₀ ℓ L Y) :
    IsConstrainedQFI g (0 : M → ℝ) E₀ (qfiTypeTwo g (0 : M → ℝ) ℓ L) := by
  rw [← geodesicQfiTypeTwo_eq_qfiTypeTwo]
  exact ((isGeodesicTypeTwoCondition_iff_isTypeTwoQFICondition E₀ ℓ L Y).2 h).isConstrainedQFI

/-- Every **Integral 3** solution satisfies the direct-method PDE system at `V = 0`. -/
theorem IsGeodesicExponentialCondition.isDirectQFISolution
    {L Y : (x : M) → TangentSpace I x →L[ℝ] ℝ} (h : IsGeodesicExponentialCondition g E₀ lam L Y) :
    IsDirectQFISolution g (0 : M → ℝ) E₀
      (fun t x ↦ (-Real.exp (lam * t)) • g.symmCovDerivOneForm L x)
      (fun t x ↦ (lam * Real.exp (lam * t)) • L x) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (fun t x ↦ (-Real.exp (lam * t)) • Y x) := by
  let K₂ : ℝ → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
    fun t x ↦ (-Real.exp (lam * t)) • g.symmCovDerivOneForm L x
  let K₁ : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ := fun t x ↦ (lam * Real.exp (lam * t)) • L x
  have hK₂ : IsSmoothTimeDepBilin (I := I) K₂ :=
    IsSmoothTimeDepBilin.smul_time (by fun_prop) h.ckt_L.contMDiff
  have hK₁ : IsSmoothTimeDepOneForm (I := I) K₁ :=
    IsSmoothTimeDepOneForm.smul_time (by fun_prop) h.smoothL
  have hgrad : lorentzGrad g (0 : M → ℝ) = 0 := lorentzGrad_const g 0
  refine ⟨hK₂, hK₁, IsSmoothTimeDepScalar.zero, IsSmoothTimeDepScalar.zero,
      IsSmoothTimeDepOneForm.smul_time (by fun_prop) h.ckt_L.contMDiff_associated,
      fun t x u v ↦ by simp [g.symmCovDerivOneForm_comm],
      fun t ↦ h.ckt_L.const_smul (-Real.exp (lam * t)), fun t x u v ↦ ?_, fun t x u ↦ ?_,
      fun _ _ ↦ by simp [hgrad]⟩
  · rw [hK₂.timeDeriv_apply t x u v]
    have hexp : HasDerivAt (fun τ ↦ (-1 : ℝ) * Real.exp (lam * τ))
        (-(lam * Real.exp (lam * t))) t :=
      ((((hasDerivAt_id' t).const_mul lam).exp).const_mul (-1 : ℝ)).congr_deriv (by ring)
    have hfun : (fun τ ↦ K₂ τ x u v) =
        fun τ ↦ ((-1 : ℝ) * Real.exp (lam * τ)) * g.symmCovDerivOneForm L x u v := by
      funext τ; simp [K₂, _root_.smul_apply]
    change g.symmCovDerivOneForm ((lam * Real.exp (lam * t)) • L) x u v = _
    rw [g.symmCovDerivOneForm_const_smul, hfun, (hexp.mul_const _).deriv]
    simp only [_root_.smul_apply, smul_eq_mul, zero_mul]; ring
  · rw [hK₁.timeDeriv_apply t x u]
    have hexp : HasDerivAt (fun τ ↦ lam * Real.exp (lam * τ)) (lam ^ 2 * Real.exp (lam * t)) t :=
      ((((hasDerivAt_id' t).const_mul lam).exp).const_mul lam).congr_deriv (by ring)
    have hfun : (fun τ ↦ K₁ τ x u) = fun τ ↦ (lam * Real.exp (lam * τ)) * L x u := by
      funext τ; simp [K₁, _root_.smul_apply]
    have hprop : lam ^ 2 * L x u = 2 * E₀ * Y x u := by rw [h.cond_exp x u]; field_simp [h.lam_ne]
    rw [hfun, (hexp.mul_const (L x u)).deriv, mvfderiv_const, _root_.zero_apply, hgrad]
    simp only [Pi.zero_apply, map_zero, mul_zero, zero_sub, _root_.smul_apply, smul_eq_mul]
    linear_combination Real.exp (lam * t) * hprop

/-- **Integral 3** (`geodesicQfiExponential`) is a constrained QFI at `V = 0` and energy `E₀`. -/
theorem IsGeodesicExponentialCondition.isConstrainedQFI
    {L Y : (x : M) → TangentSpace I x →L[ℝ] ℝ} (h : IsGeodesicExponentialCondition g E₀ lam L Y) :
    IsConstrainedQFI g (0 : M → ℝ) E₀ (geodesicQfiExponential g lam L) := by
  have heq : evalQuadraticForm (I := I)
      (fun t x ↦ (-Real.exp (lam * t)) • g.symmCovDerivOneForm L x)
      (fun t x ↦ (lam * Real.exp (lam * t)) • L x) (fun _ _ ↦ 0) =
      geodesicQfiExponential g lam L := by funext t x v; simp [evalQuadraticForm_apply]; ring
  exact heq ▸ h.isDirectQFISolution.isConstrainedQFI

/-- Specialization of `IsExponentialQFICondition` at `V = 0` yields a constrained geodesic QFI. -/
theorem isExponentialQFICondition_zero_isConstrainedQFI
    {L Y : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (h : IsExponentialQFICondition g (0 : M → ℝ) E₀ lam L Y) :
    IsConstrainedQFI g (0 : M → ℝ) E₀ (qfiExponential g (0 : M → ℝ) lam L) := by
  rw [← geodesicQfiExponential_eq_qfiExponential]
  exact ((isGeodesicExponentialCondition_iff_isExponentialQFICondition E₀ lam L Y).2
    h).isConstrainedQFI

/-- **Arbitrary-`E₀` remark for Integral 1**: `IsGeodesicTypeOneCondition` holds for all `E₀ : ℝ`
iff `X₀` and `Y k` vanish (so `C₀` and all `L_{(2k-1)(a;b)}` are Killing tensors). -/
theorem forall_isGeodesicTypeOneCondition_iff :
    (∀ E₀ : ℝ, IsGeodesicTypeOneCondition g E₀ ℓ C₀ X₀ L Y G) ↔
      IsGeodesicTypeOneCondition g 0 ℓ C₀ X₀ L Y G ∧ X₀ = 0 ∧ ∀ k : Fin ℓ, Y k = 0 := by
  refine ⟨fun h ↦ ⟨h 0, funext fun x ↦ ContinuousLinearMap.ext fun u ↦ ?_, fun k ↦
      funext fun x ↦ ContinuousLinearMap.ext fun u ↦ ?_⟩, fun ⟨h0, hX, hY⟩ E₀ ↦
      ⟨h0.smoothL, h0.smoothG, h0.ckt₀, h0.ckt_L, fun hℓ x u ↦ by simp [hY _],
        fun k hk x u ↦ by simpa [hY k] using h0.cond_rec k hk x u,
        fun x u ↦ by simpa [hX] using h0.cond_G x u⟩⟩
  · have h0 := (h 0).cond_G x u; have h1 := (h 1).cond_G x u
    simp only [mul_zero, zero_mul, zero_sub, mul_one, neg_mul] at h0 h1
    change X₀ x u = 0; linarith
  · by_cases hk : k.1 + 1 < ℓ
    · have h0 := (h 0).cond_rec k hk x u; have h1 := (h 1).cond_rec k hk x u
      simp only [zero_mul, one_mul] at h0 h1; change Y k x u = 0; linarith
    · have hℓ : 0 < ℓ := Fin.pos k; have h1 := (h 1).cond_top hℓ x u
      rw [show (⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩ : Fin ℓ) = k by
        ext; exact (Nat.eq_sub_of_add_eq (Nat.le_antisymm k.isLt (Nat.not_lt.mp hk))).symm,
        one_mul] at h1
      exact h1

/-- When `IsGeodesicTypeOneCondition` holds for all `E₀`, `C₀` and all `L_{(2k-1)(a;b)}` are
Killing tensors and `geodesicQfiTypeOne` is an unconstrained geodesic QFI. -/
theorem IsGeodesicTypeOneCondition.unconstrained_of_forall
    (h : ∀ E₀ : ℝ, IsGeodesicTypeOneCondition g E₀ ℓ C₀ X₀ L Y G) :
    g.IsKillingTensor2 C₀ ∧
      (∀ k : Fin ℓ, g.IsKillingTensor2 (g.symmCovDerivOneForm (L k))) ∧
      (∀ ⦃γ : ℝ → M⦄ ⦃s : Set ℝ⦄, IsPreconnected s → g.IsPseudoGeodesicCurveOn γ s →
        ∀ ⦃t₁ t₂ : ℝ⦄, t₁ ∈ s → t₂ ∈ s →
          geodesicQfiTypeOne g ℓ C₀ L G t₁ (γ t₁) (curveVelocityWithin I γ s t₁) =
            geodesicQfiTypeOne g ℓ C₀ L G t₂ (γ t₂) (curveVelocityWithin I γ s t₂)) := by
  obtain ⟨h0, hX, hY⟩ := (forall_isGeodesicTypeOneCondition_iff (g := g)).1 h
  exact ⟨(g.isKillingTensor2_iff C₀).2 (hX ▸ h0.ckt₀),
    fun k ↦ (g.isKillingTensor2_iff _).2 (hY k ▸ h0.ckt_L k),
    (forall_isConstrainedQFI_zero_iff_geodesic _).1 fun E₀ ↦ (h E₀).isConstrainedQFI⟩

/-- **Arbitrary-`E₀` remark for Integral 2**: `IsGeodesicTypeTwoCondition` holds for all `E₀ : ℝ`
iff all associated 1-forms `Y k` vanish (so every `L_{(2k)(a;b)}` is a Killing tensor). -/
theorem forall_isGeodesicTypeTwoCondition_iff
    {L Y : Fin (ℓ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ} :
    (∀ E₀ : ℝ, IsGeodesicTypeTwoCondition g E₀ ℓ L Y) ↔
      IsGeodesicTypeTwoCondition g 0 ℓ L Y ∧ ∀ k : Fin (ℓ + 1), Y k = 0 := by
  refine ⟨fun h ↦ ⟨h 0, fun k ↦ funext fun x ↦ ContinuousLinearMap.ext fun u ↦ ?_⟩,
      fun ⟨h0, hY⟩ E₀ ↦ ⟨h0.smoothL, h0.ckt_L, fun x u ↦ by simp [hY _],
        fun k hk x u ↦ by simpa [hY k] using h0.cond_rec k hk x u⟩⟩
  by_cases hk : k.1 < ℓ
  · have h0 := (h 0).cond_rec k hk x u; have h1 := (h 1).cond_rec k hk x u
    simp only [zero_mul, one_mul] at h0 h1; change Y k x u = 0; linarith
  · have h1 := (h 1).cond_top x u
    rw [show Fin.last ℓ = k by
      ext; exact (Nat.le_antisymm (Nat.lt_succ_iff.mp k.isLt) (Nat.not_lt.mp hk)).symm,
      one_mul] at h1
    exact h1

/-- When `IsGeodesicTypeTwoCondition` holds for all `E₀`, every `L_{(2k)(a;b)}` is a Killing
tensor and `geodesicQfiTypeTwo` is an unconstrained geodesic QFI. -/
theorem IsGeodesicTypeTwoCondition.unconstrained_of_forall
    {L Y : Fin (ℓ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (h : ∀ E₀ : ℝ, IsGeodesicTypeTwoCondition g E₀ ℓ L Y) :
    (∀ k : Fin (ℓ + 1), g.IsKillingTensor2 (g.symmCovDerivOneForm (L k))) ∧
      (∀ ⦃γ : ℝ → M⦄ ⦃s : Set ℝ⦄, IsPreconnected s → g.IsPseudoGeodesicCurveOn γ s →
        ∀ ⦃t₁ t₂ : ℝ⦄, t₁ ∈ s → t₂ ∈ s →
          geodesicQfiTypeTwo g ℓ L t₁ (γ t₁) (curveVelocityWithin I γ s t₁) =
            geodesicQfiTypeTwo g ℓ L t₂ (γ t₂) (curveVelocityWithin I γ s t₂)) := by
  obtain ⟨h0, hY⟩ := (forall_isGeodesicTypeTwoCondition_iff (g := g)).1 h
  exact ⟨fun k ↦ (g.isKillingTensor2_iff _).2 (hY k ▸ h0.ckt_L k),
    (forall_isConstrainedQFI_zero_iff_geodesic _).1 fun E₀ ↦ (h E₀).isConstrainedQFI⟩

/-- **Arbitrary-`E₀` remark for Integral 3**: `IsGeodesicExponentialCondition` holds for all
`E₀ : ℝ` iff `lam ≠ 0`, `L = 0`, and `Y = 0`. -/
theorem forall_isGeodesicExponentialCondition_iff {L Y : (x : M) → TangentSpace I x →L[ℝ] ℝ} :
    (∀ E₀ : ℝ, IsGeodesicExponentialCondition g E₀ lam L Y) ↔ lam ≠ 0 ∧ L = 0 ∧ Y = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hlam, hL, hY⟩ E₀ ↦ ?_⟩
  · have hlam : lam ≠ 0 := (h 0).lam_ne
    have hL : L = 0 := by funext x; ext u; simpa using (h 0).cond_exp x u
    refine ⟨hlam, hL, funext fun x ↦ ContinuousLinearMap.ext fun u ↦ ?_⟩
    have h1 := (h (lam ^ 2 / 2)).cond_exp x u
    rw [hL] at h1; change (0 : ℝ) = (2 * (lam ^ 2 / 2) / lam ^ 2) * Y x u at h1
    rw [show 2 * (lam ^ 2 / 2) / lam ^ 2 = 1 by field_simp [pow_ne_zero 2 hlam], one_mul] at h1
    exact h1.symm
  · subst hL; subst hY
    refine ⟨hlam, Bundle.contMDiff_zeroSection ℝ (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ),
      ?_, fun x u ↦ by simp⟩
    rw [show g.symmCovDerivOneForm (0 : (x : M) → TangentSpace I x →L[ℝ] ℝ) = 0 from
      funext g.symmCovDerivOneForm_zero]
    exact g.isConformalKillingTensor2With_zero

end FamilyProofs

end ConstrainedGeodesicFamilies

/-! ### 3. Null Constrained Geodesics (`E₀ = 0`) and Proper-CKT Witness -/

section NullConstrainedQFI

section QfiOneDef

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Proposition 3 (`pro.E.zero`, `eq.congeo9`)**: first null geodesic QFI
`I₁ = C_{ab} \dot{q}^a \dot{q}^b`. -/
def nullGeodesicQfiOne (C : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (x : M) (v : TangentSpace I x) : ℝ := C x v v

theorem nullGeodesicQfiOne_def
    (C : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    nullGeodesicQfiOne (I := I) C = fun x v ↦ C x v v := (rfl)

@[simp, grind =] theorem nullGeodesicQfiOne_apply
    (C : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (x : M) (v : TangentSpace I x) :
    nullGeodesicQfiOne (I := I) C x v = C x v v := (rfl)

end QfiOneDef

section NullTheory

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- **Proposition 3 (`pro.E.zero`, `eq.congeo9`)**: second null geodesic QFI
`I₂ = (t² / 2) G_{;ab} \dot{q}^a \dot{q}^b - t G_{,a} \dot{q}^a + G`. -/
def nullGeodesicQfiTwo (G : M → ℝ) (t : ℝ) (x : M) (v : TangentSpace I x) : ℝ :=
  (t ^ 2 / 2 : ℝ) * g.hessian G x v v - t * mvfderiv I G x v + G x

theorem nullGeodesicQfiTwo_def (G : M → ℝ) :
    nullGeodesicQfiTwo g G = fun t x v ↦
      (t ^ 2 / 2 : ℝ) * g.hessian G x v v - t * mvfderiv I G x v + G x := (rfl)

@[simp, grind =] theorem nullGeodesicQfiTwo_apply (G : M → ℝ) (t : ℝ) (x : M)
    (v : TangentSpace I x) :
    nullGeodesicQfiTwo g G t x v =
      (t ^ 2 / 2 : ℝ) * g.hessian G x v v - t * mvfderiv I G x v + G x := (rfl)

/-- **Proposition 3 (`pro.E.zero`, `eq.congeo9`)**: third null geodesic QFI
`I₃ = -t L_{(a;b)} \dot{q}^a \dot{q}^b + L_a \dot{q}^a`. -/
def nullGeodesicQfiThree (L : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (t : ℝ) (x : M) (v : TangentSpace I x) : ℝ :=
  -t * g.symmCovDerivOneForm L x v v + L x v

theorem nullGeodesicQfiThree_def (L : (x : M) → TangentSpace I x →L[ℝ] ℝ) :
    nullGeodesicQfiThree g L = fun t x v ↦ -t * g.symmCovDerivOneForm L x v v + L x v := (rfl)

@[simp, grind =] theorem nullGeodesicQfiThree_apply (L : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (t : ℝ) (x : M) (v : TangentSpace I x) :
    nullGeodesicQfiThree g L t x v = -t * g.symmCovDerivOneForm L x v v + L x v := (rfl)

variable {g}

/-- Rewrites `nullGeodesicQfiTwo` using `g.symmCovDerivOneForm (fun y ↦ mvfderiv I G y)`. -/
theorem nullGeodesicQfiTwo_eq_symmCovDerivOneForm {G : M → ℝ}
    (hG : ContMDiff I 𝓘(ℝ) ∞ G) (t : ℝ) (x : M) (v : TangentSpace I x) :
    nullGeodesicQfiTwo g G t x v =
      (t ^ 2 / 2 : ℝ) * g.symmCovDerivOneForm (fun y ↦ mvfderiv I G y) x v v -
        t * mvfderiv I G x v + G x := by
  rw [nullGeodesicQfiTwo_apply, g.symmCovDerivOneForm_mvfderiv_apply hG x v v]

/-- **Proposition 3 (`pro.E.zero`, `eq.congeo7`--`eq.congeo8`)**: specialization of constrained
trajectories to null geodesics (`E₀ = 0`). -/
theorem isConstrainedTrajectoryOn_zero_zero_iff {γ : ℝ → M} {s : Set ℝ} :
    IsConstrainedTrajectoryOn g (0 : M → ℝ) 0 γ s ↔
      g.IsPseudoGeodesicCurveOn γ s ∧
        ∀ t ∈ s, g (γ t) (curveVelocityWithin I γ s t) (curveVelocityWithin I γ s t) = 0 := by
  simpa only [mul_zero] using isConstrainedTrajectoryOn_zero_iff (g := g) (E₀ := 0)

/-- **Proposition 3 (`pro.E.zero`, `eq.congeo7`--`eq.congeo8`)**: specialization of constrained
QFIs to null geodesics (`E₀ = 0`). -/
theorem isConstrainedQFI_zero_zero_iff (I_fn : ℝ → Π x : M, TangentSpace I x → ℝ) :
    IsConstrainedQFI g (0 : M → ℝ) 0 I_fn ↔
      ∀ ⦃γ : ℝ → M⦄ ⦃s : Set ℝ⦄, IsPreconnected s → g.IsPseudoGeodesicCurveOn γ s →
        (∀ t ∈ s,
          g (γ t) (curveVelocityWithin I γ s t) (curveVelocityWithin I γ s t) = 0) →
        ∀ ⦃t₁ t₂ : ℝ⦄, t₁ ∈ s → t₂ ∈ s →
          I_fn t₁ (γ t₁) (curveVelocityWithin I γ s t₁) =
            I_fn t₂ (γ t₂) (curveVelocityWithin I γ s t₂) := by
  simpa only [mul_zero] using isConstrainedQFI_zero_iff (g := g) (E₀ := 0) I_fn

/-- **Proposition 3 (`pro.E.zero`, `eq.congeo7`--`eq.congeo9`)**: `nullGeodesicQfiOne C` is a
null geodesic QFI whenever `C` is a second-order CKT of `g`. -/
theorem isConstrainedQFI_nullGeodesicQfiOne
    {C : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hC : g.IsConformalKillingTensor2 C) :
    IsConstrainedQFI g (0 : M → ℝ) 0 (fun _ ↦ nullGeodesicQfiOne (I := I) C) := by
  obtain ⟨u, hu⟩ := (g.isConformalKillingTensor2_iff C).1 hC
  have hcond : IsGeodesicTypeOneCondition g 0 0 C u Fin.elim0 Fin.elim0 0 :=
    ⟨fun k ↦ Fin.elim0 k, contMDiff_const, hu, fun k ↦ Fin.elim0 k,
      fun h ↦ (Nat.not_lt_zero 0 h).elim, fun k ↦ Fin.elim0 k, fun _ _ ↦ by simp⟩
  have heq : geodesicQfiTypeOne g 0 C Fin.elim0 (0 : M → ℝ) =
      fun _ ↦ nullGeodesicQfiOne (I := I) C := by funext t x v; simp
  exact heq ▸ hcond.isConstrainedQFI

/-- **Proposition 3 (`pro.E.zero`, `eq.congeo7`--`eq.congeo9`)**: `nullGeodesicQfiTwo g G` is a
null geodesic QFI whenever `G` is smooth and `G_{;ab}` is a second-order CKT of `g`. -/
theorem isConstrainedQFI_nullGeodesicQfiTwo {G : M → ℝ} (hG : ContMDiff I 𝓘(ℝ) ∞ G)
    (hckt : g.IsConformalKillingTensor2 (g.symmCovDerivOneForm (fun y ↦ mvfderiv I G y))) :
    IsConstrainedQFI g (0 : M → ℝ) 0 (nullGeodesicQfiTwo g G) := by
  obtain ⟨u, hu⟩ := (g.isConformalKillingTensor2_iff _).1 hckt
  let L : Fin 1 → (x : M) → TangentSpace I x →L[ℝ] ℝ := fun _ x ↦ -mvfderiv I G x
  have hL0 : L 0 = -fun y ↦ mvfderiv I G y := rfl
  have hL_smooth : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (L 0 x)) :=
    ((contMDiff_const (c := (-1 : ℝ))).smul_section
      (hG.contMDiff_totalSpaceMk_mvfderiv (n := ∞))).congr fun x ↦ by simp [L]
  have hcktL : g.IsConformalKillingTensor2With (-u) (g.symmCovDerivOneForm (L 0)) := by
    rw [show g.symmCovDerivOneForm (L 0) = -g.symmCovDerivOneForm (fun y ↦ mvfderiv I G y) from
      funext fun x ↦ by rw [hL0, g.symmCovDerivOneForm_neg]; rfl]
    exact hu.neg
  have hcond : IsGeodesicTypeOneCondition g 0 1 0 0 L (fun _ ↦ -u) G :=
    ⟨fun _ ↦ hL_smooth, hG, g.isConformalKillingTensor2With_zero, fun _ ↦ hcktL,
      fun _ _ _ ↦ by simp, fun k hk ↦ (Nat.not_lt.mpr (by omega) hk).elim,
      fun _ _ ↦ by dsimp [L]; simp only [mul_zero, zero_mul, zero_sub, _root_.neg_apply, neg_neg]⟩
  have heq : geodesicQfiTypeOne g 1 0 L G = nullGeodesicQfiTwo g G := funext fun t ↦ funext fun x ↦
    funext fun v ↦ by
      rw [geodesicQfiTypeOne_apply, nullGeodesicQfiTwo_eq_symmCovDerivOneForm hG]
      have hs : g.symmCovDerivOneForm (L 0) x v v =
          -g.symmCovDerivOneForm (fun y ↦ mvfderiv I G y) x v v := by
        rw [hL0, g.symmCovDerivOneForm_neg]; rfl
      simp only [Fin.sum_univ_one, Fin.val_zero, zero_add, mul_one, hs, L, _root_.neg_apply,
        Pi.zero_apply, _root_.zero_apply]; ring
  exact heq ▸ hcond.isConstrainedQFI

/-- **Proposition 3 (`pro.E.zero`, `eq.congeo7`--`eq.congeo9`)**: `nullGeodesicQfiThree g L` is
a null geodesic QFI whenever `L` is smooth and `L_{(a;b)}` is a second-order CKT of `g`. -/
theorem isConstrainedQFI_nullGeodesicQfiThree {L : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hL : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (L x)))
    (hckt : g.IsConformalKillingTensor2 (g.symmCovDerivOneForm L)) :
    IsConstrainedQFI g (0 : M → ℝ) 0 (nullGeodesicQfiThree g L) := by
  obtain ⟨u, hu⟩ := (g.isConformalKillingTensor2_iff _).1 hckt
  have hcond : IsGeodesicTypeTwoCondition g 0 0 (fun _ ↦ L) (fun _ ↦ u) :=
    ⟨fun _ ↦ hL, fun _ ↦ hu, fun _ _ ↦ zero_mul _, fun k hk ↦ (Nat.not_lt_zero k.1 hk).elim⟩
  have heq : geodesicQfiTypeTwo g 0 (fun _ ↦ L) = nullGeodesicQfiThree g L := by funext t x v; simp
  exact heq ▸ hcond.isConstrainedQFI

omit [FiniteDimensional ℝ E] in
private theorem exists_const_of_mvfderiv_eq_zero [PreconnectedSpace M]
    {G : M → ℝ} (hG : ContMDiff I 𝓘(ℝ) ∞ G) (hdG : ∀ x : M, mvfderiv I G x = 0) :
    ∃ c : ℝ, ∀ x : M, G x = c := by
  rcases isEmpty_or_nonempty M with hE | _
  · exact ⟨0, fun x ↦ (hE.false x).elim⟩
  · have hloc : IsLocallyConstant G := by
      rw [IsLocallyConstant.iff_eventually_eq]; intro x₀
      obtain ⟨s, hst, hs_u, hs_conv, hs_nhds, hx₀s, _⟩ :=
        TauCeti.exists_convex_uniqueDiffOn_mem_nhdsWithin_extChartAt (I := I) x₀
      have hhas (w : E) (hw : w ∈ s) :
          HasFDerivWithinAt (G ∘ (extChartAt I x₀).symm) (0 : E →L[ℝ] ℝ) s w := by
        let y := (extChartAt I x₀).symm w
        have hc := ((TauCeti.mvfderiv_eq_zero_iff.1 (hdG y)) ▸
          ((hG y).mdifferentiableAt (by simp)).hasMFDerivAt).comp_hasMFDerivWithinAt w
          ((mdifferentiableWithinAt_extChartAt_symm (hst hw)).mono
            fun _ hz ↦ extChartAt_target_subset_range x₀ (hst hz)).hasMFDerivWithinAt
        rw [ContinuousLinearMap.zero_comp] at hc
        exact hasMFDerivWithinAt_iff_hasFDerivWithinAt.mp hc
      have hconst_s : ∀ w ∈ s, (G ∘ (extChartAt I x₀).symm) w =
          (G ∘ (extChartAt I x₀).symm) (extChartAt I x₀ x₀) := fun w hw ↦
        hs_conv.is_const_of_fderivWithin_eq_zero (fun z hz ↦ (hhas z hz).differentiableWithinAt)
          (fun z hz ↦ (hhas z hz).fderivWithin (hs_u z hz)) hw hx₀s
      have htend : Tendsto (extChartAt I x₀) (𝓝 x₀) (𝓝[Set.range I] extChartAt I x₀ x₀) :=
        tendsto_nhdsWithin_iff.2 ⟨(continuousAt_extChartAt x₀).tendsto,
          Filter.mem_of_superset (extChartAt_source_mem_nhds (I := I) x₀) fun y hy ↦
            extChartAt_target_subset_range x₀ ((extChartAt I x₀).map_source hy)⟩
      filter_upwards [extChartAt_source_mem_nhds (I := I) x₀, htend hs_nhds] with y hy_src hy_s
      have heq := hconst_s (extChartAt I x₀ y) hy_s
      rwa [Function.comp_apply, Function.comp_apply, (extChartAt I x₀).left_inv hy_src,
        (extChartAt I x₀).left_inv (mem_extChartAt_source x₀)] at heq
    obtain ⟨c, hc⟩ := hloc.exists_eq_const; exact ⟨c, fun x ↦ by simp [hc]⟩

/-- **Proposition 3 (`pro.E.zero`, `eq.congeo9`)**: at `E₀ = 0`, **Integral 1** collapses to
`I₁ + I₂`, with `C₀` and `G_{;ab}` CKTs and all `L k` (`k > 0`) vanishing. -/
theorem IsGeodesicTypeOneCondition.collapse_zero {ℓ : ℕ}
    {C₀ : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {X₀ : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {L Y : Fin ℓ → (x : M) → TangentSpace I x →L[ℝ] ℝ} {G : M → ℝ}
    (h : IsGeodesicTypeOneCondition g 0 ℓ C₀ X₀ L Y G) :
    g.IsConformalKillingTensor2 C₀ ∧
      g.IsConformalKillingTensor2 (g.symmCovDerivOneForm (fun y ↦ mvfderiv I G y)) ∧
      (∀ k : Fin ℓ, 0 < k.1 → L k = 0) ∧ geodesicQfiTypeOne g ℓ C₀ L G =
        fun t x v ↦ nullGeodesicQfiOne (I := I) C₀ x v + nullGeodesicQfiTwo g G t x v := by
  have hL_zero : ∀ k : Fin ℓ, 0 < k.1 → L k = 0 := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos k).ne'
    let j : Fin (m + 1) := ⟨k.1 - 1, by omega⟩
    have hj : j.1 + 1 < m + 1 := by simp [j]; omega
    funext x; ext u; have hrec := h.cond_rec j hj x u
    rw [show (⟨j.1 + 1, hj⟩ : Fin (m + 1)) = k by ext; simp [j]; omega, zero_mul] at hrec
    exact (mul_eq_zero.mp hrec.symm).resolve_left (by positivity)
  have hckt_G : g.IsConformalKillingTensor2 (g.symmCovDerivOneForm (fun y ↦ mvfderiv I G y)) := by
    by_cases hℓ : 0 < ℓ
    · have hG_eq : (fun y ↦ mvfderiv I G y) = -L ⟨0, hℓ⟩ := by
        funext y; ext u; simpa [hℓ] using h.cond_G y u
      rw [hG_eq, show g.symmCovDerivOneForm (-L ⟨0, hℓ⟩) = -g.symmCovDerivOneForm (L ⟨0, hℓ⟩) from
        funext fun x ↦ g.symmCovDerivOneForm_neg _ x]
      exact ⟨-Y ⟨0, hℓ⟩, (h.ckt_L ⟨0, hℓ⟩).neg⟩
    · have hG_eq : (fun y ↦ mvfderiv I G y) = 0 := by
        funext y; ext u; simpa [hℓ] using h.cond_G y u
      rw [hG_eq, show g.symmCovDerivOneForm (0 : (y : M) → TangentSpace I y →L[ℝ] ℝ) = 0 from
        funext fun x ↦ g.symmCovDerivOneForm_zero x]
      exact ⟨0, g.isConformalKillingTensor2With_zero⟩
  refine ⟨⟨X₀, h.ckt₀⟩, hckt_G, hL_zero, ?_⟩
  funext t x v; rw [geodesicQfiTypeOne_apply, nullGeodesicQfiOne_apply,
    nullGeodesicQfiTwo_eq_symmCovDerivOneForm h.smoothG]
  by_cases hℓ : 0 < ℓ
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hℓ.ne'
    have hG_eq : (fun y ↦ mvfderiv I G y) = -L 0 := by funext y; ext u; simpa using h.cond_G y u
    have hrest1 : ∑ i : Fin m, (t ^ (2 * (i.succ.1 + 1)) / (2 * (i.succ.1 + 1) : ℝ)) *
        g.symmCovDerivOneForm (L i.succ) x v v = 0 := Finset.sum_eq_zero fun i _ ↦ by
      rw [hL_zero i.succ (Nat.succ_pos _), g.symmCovDerivOneForm_zero,
        _root_.zero_apply, _root_.zero_apply, mul_zero]
    have hrest2 : ∑ i : Fin m, t ^ (2 * i.succ.1 + 1) * L i.succ x v = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [hL_zero i.succ (Nat.succ_pos _), Pi.zero_apply, _root_.zero_apply, mul_zero]
    have hL0 : L 0 x v = -mvfderiv I G x v := by
      have hev := congrArg (fun f ↦ f x v) hG_eq
      change mvfderiv I G x v = -L 0 x v at hev; linarith
    rw [Fin.sum_univ_succ, hrest1, Fin.sum_univ_succ, hrest2, add_zero, add_zero, hG_eq,
      show (-L 0 : (y : M) → TangentSpace I y →L[ℝ] ℝ) = -(L 0) from rfl,
      g.symmCovDerivOneForm_neg, _root_.neg_apply, _root_.neg_apply, hL0]
    simp only [Fin.val_zero, zero_add, mul_one]; ring
  · have hℓ0 : ℓ = 0 := Nat.eq_zero_of_not_pos hℓ; subst hℓ0
    have hG_eq : (fun y ↦ mvfderiv I G y) = 0 := by funext y; ext u; simpa using h.cond_G y u
    rw [hG_eq, g.symmCovDerivOneForm_zero]; simp [hG_eq]

/-- **Proposition 3 (`pro.E.zero`, `eq.congeo9`)**: on preconnected `M`, **Integral 1** (`ℓ = 0`,
`E₀ = 0`) reduces to `I₁ = C₀(v, v)` plus a constant. -/
theorem IsGeodesicTypeOneCondition.collapse_zero_deg_zero [PreconnectedSpace M]
    {C₀ : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {X₀ : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {L Y : Fin 0 → (x : M) → TangentSpace I x →L[ℝ] ℝ} {G : M → ℝ}
    (h : IsGeodesicTypeOneCondition g 0 0 C₀ X₀ L Y G) :
    g.IsConformalKillingTensor2 C₀ ∧ ∃ c : ℝ, (∀ x : M, G x = c) ∧
      ∀ t x v, geodesicQfiTypeOne g 0 C₀ L G t x v = nullGeodesicQfiOne (I := I) C₀ x v + c := by
  obtain ⟨c, hc⟩ := exists_const_of_mvfderiv_eq_zero h.smoothG
    fun x ↦ by ext u; simpa using h.cond_G x u
  exact ⟨⟨X₀, h.ckt₀⟩, c, hc, fun t x v ↦ by simp [hc x]⟩

/-- **Proposition 3 (`pro.E.zero`, `eq.congeo9`)**: at `E₀ = 0`, **Integral 2** collapses to
`I₃ = nullGeodesicQfiThree g (L 0)` with `L_{(0)(a;b)}` a CKT and `L k = 0` (`k > 0`). -/
theorem IsGeodesicTypeTwoCondition.collapse_zero {ℓ : ℕ}
    {L Y : Fin (ℓ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (h : IsGeodesicTypeTwoCondition g 0 ℓ L Y) :
    g.IsConformalKillingTensor2 (g.symmCovDerivOneForm (L 0)) ∧
      (∀ k : Fin (ℓ + 1), 0 < k.1 → L k = 0) ∧
      geodesicQfiTypeTwo g ℓ L = nullGeodesicQfiThree g (L 0) := by
  have hL_zero : ∀ k : Fin (ℓ + 1), 0 < k.1 → L k = 0 := fun k hk ↦ by
    let j : Fin (ℓ + 1) := ⟨k.1 - 1, by omega⟩; have hj : j.1 < ℓ := by simp [j]; omega
    funext x; ext u; have hrec := h.cond_rec j hj x u
    rw [show (⟨j.1 + 1, Nat.succ_lt_succ hj⟩ : Fin (ℓ + 1)) = k by ext; simp [j]; omega,
      zero_mul] at hrec
    exact (mul_eq_zero.mp hrec.symm).resolve_left (by positivity)
  refine ⟨⟨Y 0, h.ckt_L 0⟩, hL_zero, funext fun t ↦ funext fun x ↦ funext fun v ↦ ?_⟩
  rw [geodesicQfiTypeTwo_apply, Fin.sum_univ_succ,
    Finset.sum_eq_zero fun i _ ↦ by
      rw [hL_zero i.succ (Nat.succ_pos _), g.symmCovDerivOneForm_zero,
        _root_.zero_apply, _root_.zero_apply, Pi.zero_apply, _root_.zero_apply]; ring,
    add_zero, nullGeodesicQfiThree_apply]
  simp

/-- **Proposition 3 (`pro.E.zero`, `eq.congeo9`)**: at `E₀ = 0`, **Integral 3** collapses to
`0`. -/
theorem IsGeodesicExponentialCondition.collapse_zero {lam : ℝ}
    {L Y : (x : M) → TangentSpace I x →L[ℝ] ℝ} (h : IsGeodesicExponentialCondition g 0 lam L Y) :
    L = 0 ∧ geodesicQfiExponential g lam L = 0 := by
  have hL : L = 0 := by funext x; ext u; simpa using h.cond_exp x u
  refine ⟨hL, ?_⟩; funext t x v; simp [hL, g.symmCovDerivOneForm_zero]

end NullTheory

section ProperCKTWitness

/-- **Proposition 3 (`pro.E.zero`, line 568)**: proper 2nd-order CKT on 4D Minkowski spacetime
from the symmetrized tensor product of position and timelike basis covectors. -/
def properCKTMinkowski4 :
    (x : EuclideanSpace ℝ (Fin 4)) →
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x →L[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x →L[ℝ] ℝ :=
  let e0 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.basisFun (Fin 4) ℝ 0
  ContMDiffNondegenerateMetric.symmProductOneForm
    (fun y ↦ minkowskiMetric4 y (y : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y))
    (fun y ↦ minkowskiMetric4 y (e0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y))

theorem properCKTMinkowski4_def :
    properCKTMinkowski4 =
      let e0 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.basisFun (Fin 4) ℝ 0
      ContMDiffNondegenerateMetric.symmProductOneForm
        (fun y ↦ minkowskiMetric4 y (y : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y))
        (fun y ↦ minkowskiMetric4 y (e0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y)) := (rfl)

@[simp, grind =] theorem properCKTMinkowski4_apply (x : EuclideanSpace ℝ (Fin 4))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    properCKTMinkowski4 x u v =
      let e0 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.basisFun (Fin 4) ℝ 0
      (1 / 2 : ℝ) * (minkowskiMetric4 x (x : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) u *
          minkowskiMetric4 x (e0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) v +
        minkowskiMetric4 x (x : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) v *
          minkowskiMetric4 x (e0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) u) := by
  simp only [properCKTMinkowski4_def, ContMDiffNondegenerateMetric.symmProductOneForm_apply]

/-- `properCKTMinkowski4` is a proper second-order CKT (in particular, not a Killing tensor) of
4D Minkowski spacetime. -/
theorem isProperConformalKillingTensor2_properCKTMinkowski4 :
    minkowskiMetric4.IsProperConformalKillingTensor2 properCKTMinkowski4 :=
  ContMDiffNondegenerateMetric.isProperConformalKillingTensor2_minkowskiMetric4_symmProduct

/-- **Proposition 3 (`pro.E.zero`, `eq.congeo8`--`eq.congeo9`, line 568)**: proper-CKT null
geodesic QFI on 4D Minkowski spacetime (`properCKTMinkowski4` is not a Killing tensor). -/
theorem isConstrainedQFI_nullGeodesicQfiOne_properCKTMinkowski4 :
    IsConstrainedQFI minkowskiMetric4 (0 : EuclideanSpace ℝ (Fin 4) → ℝ) 0
      (fun _ ↦ nullGeodesicQfiOne (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) properCKTMinkowski4) :=
  isConstrainedQFI_nullGeodesicQfiOne
    (minkowskiMetric4.isProperConformalKillingTensor2_iff_not_isKillingTensor2 _ |>.1
      isProperConformalKillingTensor2_properCKTMinkowski4).1

/-- **Proposition 3 (`pro.E.zero`, `eq.congeo8`--`eq.congeo9`, line 568)**: witness on 4D
Minkowski spacetime where `nullGeodesicQfiOne properCKTMinkowski4` is `-1` along a null
geodesic but non-constant along a timelike geodesic. -/
theorem properCKTMinkowski4_null_vs_unconstrained_witness :
    let e0 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.basisFun (Fin 4) ℝ 0
    let e1 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.basisFun (Fin 4) ℝ 1
    let γ_null : ℝ → EuclideanSpace ℝ (Fin 4) := fun t ↦ e1 + t • (e0 + e1)
    let γ_time : ℝ → EuclideanSpace ℝ (Fin 4) := fun t ↦ t • e0
    IsConstrainedTrajectory minkowskiMetric4 (0 : EuclideanSpace ℝ (Fin 4) → ℝ) 0 γ_null ∧
      (∀ t : ℝ, nullGeodesicQfiOne (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) properCKTMinkowski4
        (γ_null t) (curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) γ_null t) = -1) ∧
      IsConstrainedTrajectory minkowskiMetric4 (0 : EuclideanSpace ℝ (Fin 4) → ℝ) (-1 / 2) γ_time ∧
      ¬ IsConstrainedQFI minkowskiMetric4 (0 : EuclideanSpace ℝ (Fin 4) → ℝ) (-1 / 2)
        (fun _ ↦ nullGeodesicQfiOne (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) properCKTMinkowski4) := by
  intro e0 e1 γ_null γ_time
  have hgeo_null : minkowskiMetric4.IsPseudoGeodesicCurve γ_null :=
    (minkowskiMetric4_def ▸ constNondegenerateMetric_isPseudoGeodesicCurveFrom_affine
      minkowskiBilin4CLM minkowskiBilin4CLM_isSymm minkowskiBilin4CLM_nondegenerate e1 (e0 + e1)
      ).isPseudoGeodesicCurveOn
  have hgeo_time : minkowskiMetric4.IsPseudoGeodesicCurve γ_time := by
    have haff := constNondegenerateMetric_isPseudoGeodesicCurveFrom_affine
      minkowskiBilin4CLM minkowskiBilin4CLM_isSymm minkowskiBilin4CLM_nondegenerate 0 e0
    rw [← minkowskiMetric4_def] at haff; simpa [γ_time] using haff.isPseudoGeodesicCurveOn
  have hvel (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (v₀ : EuclideanSpace ℝ (Fin 4)) (t : ℝ)
      (hd : HasDerivAt γ v₀ t) :
      curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) γ t =
        (NormedSpace.fromTangentSpace (γ t)).symm v₀ := by
    rw [curveVelocity_apply, mfderiv_eq_fderiv]; exact hd.deriv
  have hv_null (t : ℝ) : curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) γ_null t =
      (NormedSpace.fromTangentSpace (γ_null t)).symm (e0 + e1) :=
    hvel γ_null (e0 + e1) t
      (by simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const (e0 + e1)).const_add e1)
  have hv_time (t : ℝ) : curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) γ_time t =
      (NormedSpace.fromTangentSpace (γ_time t)).symm e0 :=
    hvel γ_time e0 t (by simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const e0)
  have hckt_eval (x b : EuclideanSpace ℝ (Fin 4)) :
      properCKTMinkowski4 x ((NormedSpace.fromTangentSpace x).symm b)
        ((NormedSpace.fromTangentSpace x).symm b) =
        minkowskiBilin4CLM x b * minkowskiBilin4CLM e0 b := by
    let u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x := x
    let w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x := e0
    rw [properCKTMinkowski4_apply]
    change (1 / 2 : ℝ) *
        (minkowskiMetric4 x u ((NormedSpace.fromTangentSpace x).symm b) *
          minkowskiMetric4 x w ((NormedSpace.fromTangentSpace x).symm b) +
        minkowskiMetric4 x u ((NormedSpace.fromTangentSpace x).symm b) *
          minkowskiMetric4 x w ((NormedSpace.fromTangentSpace x).symm b)) = _
    simp only [minkowskiMetric4_apply, ContinuousLinearEquiv.apply_symm_apply]
    have hu : NormedSpace.fromTangentSpace x u = x := rfl
    have hw : NormedSpace.fromTangentSpace x w = e0 := rfl
    rw [hu, hw]; ring
  have hcon_null : IsConstrainedTrajectory minkowskiMetric4 (0 : EuclideanSpace ℝ (Fin 4) → ℝ) 0
      γ_null := (isConstrainedTrajectory_zero_iff).2 ⟨hgeo_null, fun t ↦ by
    rw [hv_null t, minkowskiMetric4_apply, ContinuousLinearEquiv.apply_symm_apply,
      minkowskiBilin4CLM_apply]; simp [e0, e1]⟩
  have hcon_time : IsConstrainedTrajectory minkowskiMetric4 (0 : EuclideanSpace ℝ (Fin 4) → ℝ)
      (-1 / 2) γ_time := (isConstrainedTrajectory_zero_iff).2 ⟨hgeo_time, fun t ↦ by
    rw [hv_time t, minkowskiMetric4_apply, ContinuousLinearEquiv.apply_symm_apply,
      minkowskiBilin4CLM_apply]; simp [e0]; ring⟩
  have hval_null (t : ℝ) : nullGeodesicQfiOne (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
      properCKTMinkowski4 (γ_null t) (curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) γ_null t) =
      -1 := by
    rw [nullGeodesicQfiOne_apply, hv_null t, hckt_eval, minkowskiBilin4CLM_apply,
      minkowskiBilin4CLM_apply]
    simp [γ_null, e0, e1]
  have hnot_qfi : ¬ IsConstrainedQFI minkowskiMetric4 (0 : EuclideanSpace ℝ (Fin 4) → ℝ) (-1 / 2)
      (fun _ ↦ nullGeodesicQfiOne (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) properCKTMinkowski4) := by
    intro hq; rw [isConstrainedQFI_iff] at hq
    have heq := hq isPreconnected_univ (isConstrainedTrajectoryOn_univ.2 hcon_time)
      (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
    simp only [curveVelocityWithin_univ, hv_time, nullGeodesicQfiOne_apply, hckt_eval,
      minkowskiBilin4CLM_apply] at heq
    simp [γ_time, e0] at heq
  exact ⟨hcon_null, hval_null, hcon_time, hnot_qfi⟩

end ProperCKTWitness

end NullConstrainedQFI

/-! ### 4. Non-Null Constrained Geodesics (`E₀ ≠ 0`) -/

section NonNullConstrainedGeodesics

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- **Proposition 4 (`pro.E.nonzero`, `eq.congeo11.1`--`eq.congeo11.2`)**: non-null (`E₀ ≠ 0`)
geometric and differential conditions for **Integral 1** (`geodesicQfiTypeOne`). -/
structure IsNonNullTypeOneCondition (E₀ : ℝ) (ℓ : ℕ)
    (C₀ : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (X₀ : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (L : Fin ℓ → (x : M) → TangentSpace I x →L[ℝ] ℝ) (G : M → ℝ) : Prop where
  /-- Nonzero energy level `E₀ ≠ 0`. -/
  E₀_ne : E₀ ≠ 0
  /-- Smoothness of the 1-forms `L_{(2k-1)}`. -/
  smoothL : ∀ k : Fin ℓ, ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
    (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (L k x))
  /-- Smoothness of the scalar `G`. -/
  smoothG : ContMDiff I 𝓘(ℝ) ∞ G
  /-- `C_{(0)ab}` is a second-order CKT with associated 1-form `X_{(0)a}`. -/
  ckt₀ : g.IsConformalKillingTensor2With X₀ C₀
  /-- When `ℓ > 0`, the top tensor `L_{(2ℓ-1)(a;b)}` is a second-order Killing tensor. -/
  kt_top : ∀ hℓ : 0 < ℓ,
    g.IsKillingTensor2 (g.symmCovDerivOneForm (L ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩))
  /-- For `k + 1 < ℓ`, `L_{(2k-1)(a;b)}` is a CKT with associated 1-form
  `((k + 1)(2k + 3) / E₀) • L_{(2k+1)a}`. -/
  ckt_rec : ∀ (k : Fin ℓ) (hk : k.1 + 1 < ℓ),
    g.IsConformalKillingTensor2With
      ((((k.1 : ℝ) + 1) * (2 * ((k.1 : ℝ) + 1) + 1) / E₀) • L ⟨k.1 + 1, hk⟩)
      (g.symmCovDerivOneForm (L k))
  /-- Scalar gradient condition `G_{,a} = -2 E₀ X_{(0)a} - L_{(1)a}` (`ℓ > 0`). -/
  cond_G : ∀ (x : M) (u : TangentSpace I x),
    mvfderiv I G x u = -2 * E₀ * X₀ x u - (if h : 0 < ℓ then L ⟨0, h⟩ x u else 0)

/-- **Proposition 4 (`pro.E.nonzero`, `eq.congeo12`)**: non-null (`E₀ ≠ 0`) geometric and
differential conditions for **Integral 2** (`geodesicQfiTypeTwo`). -/
structure IsNonNullTypeTwoCondition (E₀ : ℝ) (ℓ : ℕ)
    (L : Fin (ℓ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ) : Prop where
  /-- Nonzero energy level `E₀ ≠ 0`. -/
  E₀_ne : E₀ ≠ 0
  /-- Smoothness of the 1-forms `L_{(2k)}`. -/
  smoothL : ∀ k : Fin (ℓ + 1), ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
    (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (L k x))
  /-- Top tensor `L_{(2ℓ)(a;b)}` is a second-order Killing tensor. -/
  kt_top : g.IsKillingTensor2 (g.symmCovDerivOneForm (L (Fin.last ℓ)))
  /-- For `k < ℓ`, `L_{(2k)(a;b)}` is a CKT with associated 1-form
  `((k + 1)(2k + 1) / E₀) • L_{(2k+2)a}`. -/
  ckt_rec : ∀ (k : Fin (ℓ + 1)) (hk : k.1 < ℓ),
    g.IsConformalKillingTensor2With
      ((((k.1 : ℝ) + 1) * (2 * (k.1 : ℝ) + 1) / E₀) • L ⟨k.1 + 1, Nat.succ_lt_succ hk⟩)
      (g.symmCovDerivOneForm (L k))

/-- **Proposition 4 (`pro.E.nonzero`, `eq.congeo13`)**: non-null (`E₀ ≠ 0`) geometric and
differential conditions for **Integral 3** (`geodesicQfiExponential`). -/
structure IsNonNullExponentialCondition (E₀ lam : ℝ)
    (L : (x : M) → TangentSpace I x →L[ℝ] ℝ) : Prop where
  /-- Nonzero energy level `E₀ ≠ 0`. -/
  E₀_ne : E₀ ≠ 0
  /-- Nonzero exponential rate `λ ≠ 0`. -/
  lam_ne : lam ≠ 0
  /-- Smoothness of the 1-form `L`. -/
  smoothL : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
    (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (L x))
  /-- `L_{(a;b)}` is a second-order CKT with associated 1-form `(λ² / (2 E₀)) • L_a`. -/
  ckt_L : g.IsConformalKillingTensor2With ((lam ^ 2 / (2 * E₀)) • L)
    (g.symmCovDerivOneForm L)

variable {g} {E₀ lam : ℝ} {ℓ : ℕ}
  {C₀ : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
  {X₀ : (x : M) → TangentSpace I x →L[ℝ] ℝ}
  {L Y : Fin ℓ → (x : M) → TangentSpace I x →L[ℝ] ℝ} {G : M → ℝ}

@[simp, grind =] theorem isNonNullTypeOneCondition_iff :
    IsNonNullTypeOneCondition g E₀ ℓ C₀ X₀ L G ↔
      E₀ ≠ 0 ∧ (∀ k : Fin ℓ, ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (L k x))) ∧
      ContMDiff I 𝓘(ℝ) ∞ G ∧ g.IsConformalKillingTensor2With X₀ C₀ ∧
      (∀ hℓ : 0 < ℓ,
        g.IsKillingTensor2 (g.symmCovDerivOneForm (L ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩))) ∧
      (∀ (k : Fin ℓ) (hk : k.1 + 1 < ℓ), g.IsConformalKillingTensor2With
        ((((k.1 : ℝ) + 1) * (2 * ((k.1 : ℝ) + 1) + 1) / E₀) • L ⟨k.1 + 1, hk⟩)
        (g.symmCovDerivOneForm (L k))) ∧
      (∀ (x : M) (u : TangentSpace I x),
        mvfderiv I G x u = -2 * E₀ * X₀ x u - (if h : 0 < ℓ then L ⟨0, h⟩ x u else 0)) :=
  ⟨fun h ↦ ⟨h.E₀_ne, h.smoothL, h.smoothG, h.ckt₀, h.kt_top, h.ckt_rec, h.cond_G⟩,
    fun ⟨he, hl, hg, hc₀, hkt, hcr, hG⟩ ↦ ⟨he, hl, hg, hc₀, hkt, hcr, hG⟩⟩

@[simp, grind =] theorem isNonNullTypeTwoCondition_iff
    {L : Fin (ℓ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ} :
    IsNonNullTypeTwoCondition g E₀ ℓ L ↔
      E₀ ≠ 0 ∧ (∀ k : Fin (ℓ + 1), ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (L k x))) ∧
      g.IsKillingTensor2 (g.symmCovDerivOneForm (L (Fin.last ℓ))) ∧
      (∀ (k : Fin (ℓ + 1)) (hk : k.1 < ℓ), g.IsConformalKillingTensor2With
        ((((k.1 : ℝ) + 1) * (2 * (k.1 : ℝ) + 1) / E₀) • L ⟨k.1 + 1, Nat.succ_lt_succ hk⟩)
        (g.symmCovDerivOneForm (L k))) :=
  ⟨fun h ↦ ⟨h.E₀_ne, h.smoothL, h.kt_top, h.ckt_rec⟩,
    fun ⟨he, hl, hkt, hcr⟩ ↦ ⟨he, hl, hkt, hcr⟩⟩

@[simp, grind =] theorem isNonNullExponentialCondition_iff
    {L : (x : M) → TangentSpace I x →L[ℝ] ℝ} :
    IsNonNullExponentialCondition g E₀ lam L ↔
      E₀ ≠ 0 ∧ lam ≠ 0 ∧ ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (L x)) ∧
      g.IsConformalKillingTensor2With ((lam ^ 2 / (2 * E₀)) • L) (g.symmCovDerivOneForm L) :=
  ⟨fun h ↦ ⟨h.E₀_ne, h.lam_ne, h.smoothL, h.ckt_L⟩, fun ⟨he, hl, hs, hc⟩ ↦ ⟨he, hl, hs, hc⟩⟩

/-- **Proposition 4 (`pro.E.nonzero`, `eq.congeo11.1`--`eq.congeo11.2`)**: when `E₀ ≠ 0`,
`IsGeodesicTypeOneCondition` holds iff `IsNonNullTypeOneCondition` holds with unique `Y`. -/
theorem isGeodesicTypeOneCondition_iff_isNonNullTypeOneCondition (hE₀ : E₀ ≠ 0) :
    IsGeodesicTypeOneCondition g E₀ ℓ C₀ X₀ L Y G ↔
      IsNonNullTypeOneCondition g E₀ ℓ C₀ X₀ L G ∧
      (∀ hℓ : 0 < ℓ, Y ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩ = 0) ∧
      (∀ (k : Fin ℓ) (hk : k.1 + 1 < ℓ),
        Y k = (((k.1 : ℝ) + 1) * (2 * ((k.1 : ℝ) + 1) + 1) / E₀) • L ⟨k.1 + 1, hk⟩) := by
  refine ⟨fun h ↦ ?_, fun ⟨h, htopY, hrecY⟩ ↦ ?_⟩
  · have htopY : ∀ hℓ : 0 < ℓ, Y ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩ = 0 := fun hℓ ↦ by
      funext x; ext u; exact (mul_eq_zero.mp (h.cond_top hℓ x u)).resolve_left hE₀
    have hrecY : ∀ (k : Fin ℓ) (hk : k.1 + 1 < ℓ),
        Y k = (((k.1 : ℝ) + 1) * (2 * ((k.1 : ℝ) + 1) + 1) / E₀) • L ⟨k.1 + 1, hk⟩ :=
      fun k hk ↦ by
        funext x; ext u; simp only [Pi.smul_apply, _root_.smul_apply, smul_eq_mul,
          div_mul_eq_mul_div]; rw [eq_div_iff hE₀]; linarith [h.cond_rec k hk x u]
    exact ⟨⟨hE₀, h.smoothL, h.smoothG, h.ckt₀, fun hℓ ↦ (g.isKillingTensor2_iff _).2
      (htopY hℓ ▸ h.ckt_L ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩),
      fun k hk ↦ hrecY k hk ▸ h.ckt_L k, h.cond_G⟩, htopY, hrecY⟩
  · refine ⟨h.smoothL, h.smoothG, h.ckt₀, fun k ↦ ?_, fun hℓ x u ↦ ?_, fun k hk x u ↦ ?_, h.cond_G⟩
    · by_cases hk : k.1 + 1 < ℓ
      · rw [hrecY k hk]; exact h.ckt_rec k hk
      · have hℓ : 0 < ℓ := Fin.pos k
        have hlast : k = ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩ := by
          ext; exact Nat.eq_sub_of_add_eq (Nat.le_antisymm k.isLt (Nat.not_lt.mp hk))
        rw [hlast, htopY hℓ]; exact (g.isKillingTensor2_iff _).1 (h.kt_top hℓ)
    · simp [htopY hℓ]
    · rw [hrecY k hk, Pi.smul_apply, _root_.smul_apply, smul_eq_mul]; field_simp [hE₀]

/-- **Proposition 4 (`pro.E.nonzero`, `eq.congeo11.1`--`eq.congeo11.2`)**: existential equivalence
between `IsGeodesicTypeOneCondition` and `IsNonNullTypeOneCondition` for `E₀ ≠ 0`. -/
theorem exists_isGeodesicTypeOneCondition_iff_isNonNullTypeOneCondition (hE₀ : E₀ ≠ 0) :
    (∃ Y, IsGeodesicTypeOneCondition g E₀ ℓ C₀ X₀ L Y G) ↔
      IsNonNullTypeOneCondition g E₀ ℓ C₀ X₀ L G := by
  refine ⟨fun ⟨_, hY⟩ ↦ ((isGeodesicTypeOneCondition_iff_isNonNullTypeOneCondition hE₀).1 hY).1,
    fun h ↦ ⟨fun k ↦ if hk : k.1 + 1 < ℓ then
        (((k.1 : ℝ) + 1) * (2 * ((k.1 : ℝ) + 1) + 1) / E₀) • L ⟨k.1 + 1, hk⟩ else 0,
      (isGeodesicTypeOneCondition_iff_isNonNullTypeOneCondition hE₀).2 ⟨h, fun hℓ ↦ by
        simp [show ¬ (⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩ : Fin ℓ).1 + 1 < ℓ by simp; omega],
        fun k hk ↦ by simp [hk]⟩⟩⟩

/-- **Proposition 4 (`pro.E.nonzero`, `eq.congeo10.1`--`eq.congeo11.2`)**: every **Integral 1**
solution under `IsNonNullTypeOneCondition` is a constrained geodesic QFI at energy `E₀`. -/
theorem IsNonNullTypeOneCondition.isConstrainedQFI
    (h : IsNonNullTypeOneCondition g E₀ ℓ C₀ X₀ L G) :
    IsConstrainedQFI g (0 : M → ℝ) E₀ (geodesicQfiTypeOne g ℓ C₀ L G) :=
  ((exists_isGeodesicTypeOneCondition_iff_isNonNullTypeOneCondition
    h.E₀_ne).2 h).choose_spec.isConstrainedQFI

/-- **Proposition 4 (`pro.E.nonzero`, `eq.congeo12`)**: when `E₀ ≠ 0`,
`IsGeodesicTypeTwoCondition` holds iff `IsNonNullTypeTwoCondition` holds with unique `Y`. -/
theorem isGeodesicTypeTwoCondition_iff_isNonNullTypeTwoCondition (hE₀ : E₀ ≠ 0)
    {L Y : Fin (ℓ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ} :
    IsGeodesicTypeTwoCondition g E₀ ℓ L Y ↔
      IsNonNullTypeTwoCondition g E₀ ℓ L ∧ Y (Fin.last ℓ) = 0 ∧
      (∀ (k : Fin (ℓ + 1)) (hk : k.1 < ℓ), Y k =
        (((k.1 : ℝ) + 1) * (2 * (k.1 : ℝ) + 1) / E₀) • L ⟨k.1 + 1, Nat.succ_lt_succ hk⟩) := by
  refine ⟨fun h ↦ ?_, fun ⟨h, htopY, hrecY⟩ ↦ ?_⟩
  · have htopY : Y (Fin.last ℓ) = 0 := by
      funext x; ext u; exact (mul_eq_zero.mp (h.cond_top x u)).resolve_left hE₀
    have hrecY : ∀ (k : Fin (ℓ + 1)) (hk : k.1 < ℓ), Y k =
        (((k.1 : ℝ) + 1) * (2 * (k.1 : ℝ) + 1) / E₀) • L ⟨k.1 + 1, Nat.succ_lt_succ hk⟩ :=
      fun k hk ↦ by
        funext x; ext u; simp only [Pi.smul_apply, _root_.smul_apply, smul_eq_mul,
          div_mul_eq_mul_div]; rw [eq_div_iff hE₀]; linarith [h.cond_rec k hk x u]
    exact ⟨⟨hE₀, h.smoothL, (g.isKillingTensor2_iff _).2 (htopY ▸ h.ckt_L (Fin.last ℓ)),
      fun k hk ↦ hrecY k hk ▸ h.ckt_L k⟩, htopY, hrecY⟩
  · refine ⟨h.smoothL, fun k ↦ ?_, fun x u ↦ by simp [htopY], fun k hk x u ↦ ?_⟩
    · by_cases hk : k.1 < ℓ
      · rw [hrecY k hk]; exact h.ckt_rec k hk
      · have hlast : k = Fin.last ℓ := by
          ext; exact Nat.le_antisymm (Nat.lt_succ_iff.mp k.isLt) (Nat.not_lt.mp hk)
        rw [hlast, htopY]; exact (g.isKillingTensor2_iff _).1 h.kt_top
    · rw [hrecY k hk, Pi.smul_apply, _root_.smul_apply, smul_eq_mul]; field_simp [hE₀]

/-- **Proposition 4 (`pro.E.nonzero`, `eq.congeo12`)**: existential equivalence between
`IsGeodesicTypeTwoCondition` and `IsNonNullTypeTwoCondition` for `E₀ ≠ 0`. -/
theorem exists_isGeodesicTypeTwoCondition_iff_isNonNullTypeTwoCondition (hE₀ : E₀ ≠ 0)
    {L : Fin (ℓ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ} :
    (∃ Y, IsGeodesicTypeTwoCondition g E₀ ℓ L Y) ↔ IsNonNullTypeTwoCondition g E₀ ℓ L :=
  ⟨fun ⟨_, hY⟩ ↦ ((isGeodesicTypeTwoCondition_iff_isNonNullTypeTwoCondition hE₀).1 hY).1,
    fun h ↦ ⟨fun k ↦ if hk : k.1 < ℓ then
        (((k.1 : ℝ) + 1) * (2 * (k.1 : ℝ) + 1) / E₀) • L ⟨k.1 + 1, Nat.succ_lt_succ hk⟩ else 0,
      (isGeodesicTypeTwoCondition_iff_isNonNullTypeTwoCondition hE₀).2
        ⟨h, by simp, fun k hk ↦ by simp [hk]⟩⟩⟩

/-- **Proposition 4 (`pro.E.nonzero`, `eq.congeo10.1`--`eq.congeo10.2`, `eq.congeo12`)**: every
**Integral 2** solution under `IsNonNullTypeTwoCondition` is a constrained geodesic QFI. -/
theorem IsNonNullTypeTwoCondition.isConstrainedQFI
    {L : Fin (ℓ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (h : IsNonNullTypeTwoCondition g E₀ ℓ L) :
    IsConstrainedQFI g (0 : M → ℝ) E₀ (geodesicQfiTypeTwo g ℓ L) :=
  ((exists_isGeodesicTypeTwoCondition_iff_isNonNullTypeTwoCondition
    h.E₀_ne).2 h).choose_spec.isConstrainedQFI

/-- **Proposition 4 (`pro.E.nonzero`, `eq.congeo13`)**: when `E₀ ≠ 0`,
`IsGeodesicExponentialCondition` holds iff `IsNonNullExponentialCondition` holds and
`Y = (λ² / (2 E₀)) • L`. -/
theorem isGeodesicExponentialCondition_iff_isNonNullExponentialCondition (hE₀ : E₀ ≠ 0)
    {L Y : (x : M) → TangentSpace I x →L[ℝ] ℝ} :
    IsGeodesicExponentialCondition g E₀ lam L Y ↔
      IsNonNullExponentialCondition g E₀ lam L ∧ Y = (lam ^ 2 / (2 * E₀)) • L := by
  refine ⟨fun h ↦ ?_, fun ⟨h, hY⟩ ↦ ?_⟩
  · have hY : Y = (lam ^ 2 / (2 * E₀)) • L := by
      funext x; ext u; have he := h.cond_exp x u; change Y x u = (lam ^ 2 / (2 * E₀)) * L x u
      rw [he]; field_simp [hE₀, h.lam_ne]
    exact ⟨⟨hE₀, h.lam_ne, h.smoothL, hY ▸ h.ckt_L⟩, hY⟩
  · refine ⟨h.lam_ne, h.smoothL, hY ▸ h.ckt_L, fun x u ↦ ?_⟩
    rw [hY, Pi.smul_apply, _root_.smul_apply, smul_eq_mul]; field_simp [hE₀, h.lam_ne]

/-- **Proposition 4 (`pro.E.nonzero`, `eq.congeo13`)**: existential equivalence between
`IsGeodesicExponentialCondition` and `IsNonNullExponentialCondition` for `E₀ ≠ 0`. -/
theorem exists_isGeodesicExponentialCondition_iff_isNonNullExponentialCondition (hE₀ : E₀ ≠ 0)
    {L : (x : M) → TangentSpace I x →L[ℝ] ℝ} :
    (∃ Y, IsGeodesicExponentialCondition g E₀ lam L Y) ↔
      IsNonNullExponentialCondition g E₀ lam L :=
  ⟨fun ⟨_, hY⟩ ↦ ((isGeodesicExponentialCondition_iff_isNonNullExponentialCondition hE₀).1 hY).1,
    fun h ↦ ⟨_, (isGeodesicExponentialCondition_iff_isNonNullExponentialCondition hE₀).2 ⟨h, rfl⟩⟩⟩

/-- **Proposition 4 (`pro.E.nonzero`, `eq.congeo10.1`--`eq.congeo10.2`, `eq.congeo13`)**: every
**Integral 3** solution under `IsNonNullExponentialCondition` is a constrained geodesic QFI. -/
theorem IsNonNullExponentialCondition.isConstrainedQFI
    {L : (x : M) → TangentSpace I x →L[ℝ] ℝ} (h : IsNonNullExponentialCondition g E₀ lam L) :
    IsConstrainedQFI g (0 : M → ℝ) E₀ (geodesicQfiExponential g lam L) :=
  ((exists_isGeodesicExponentialCondition_iff_isNonNullExponentialCondition
    h.E₀_ne).2 h).choose_spec.isConstrainedQFI

end NonNullConstrainedGeodesics

end Papers.arxiv_2209_04700
