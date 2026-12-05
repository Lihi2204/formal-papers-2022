module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordi Gaset, Manuel Lainz, Arnau Mas,
   Xavier Rivas, "The Herglotz variational principle for dissipative field theories",
   arXiv:2211.17058, https://arxiv.org/abs/2211.17058, DOI:
   https://doi.org/10.1142/S2972458924500060. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.FirstJet.Connection
public import TauCeti.Topology.Algebra.Module.FiniteDimension

import Mathlib.GroupTheory.Perm.Fin

/-!
# Differential Forms and First-Order Variational Definitions for Herglotz Field Theories

Shared geometric carriers and variational definitions for Section 3 of *The Herglotz variational
principle for dissipative field theories* (`arXiv:2211.17058`), proved under standard Lean axioms:

1. **Differential forms and canonical action form (`§3.1`)**: spacetime volume form
   `spacetimeVolumeForm` (`d^m x`), interior-product basis `(m - 1)`-forms `contractedVolumeForm`
   (`d^{m-1} x_μ = ι_{∂_μ} d^m x`), action-density `(m - 1)`-form `actionDensityForm`, canonical
   differential action form `canonicalDiffActionForm` (`DS̄(j¹α) = dα` via `extDeriv`), coordinate
   divergence identity `canonicalDiffActionForm_actionDensityForm`, and `TauCeti.FirstJetBundle`
   bridge `firstJetTrivial_snd_single`.
2. **First-order Herglotz field theory (`§3.1–3.4`)**: adapted first-jet space `FirstOrderJet`,
   prolongation `firstJetProlong`, constraint `constraintPhi1` (`ϕ = z^μ_μ - L`), constrained
   sections `ConstrainedFieldSections1`, vertical-lift contraction `constraintForce1` (`φ(ξ¹)`),
   non-holonomic variational principle `IsNonholonomicHerglotzField`, first-order Herglotz field
   equations `IsFirstOrderHerglotzFieldSolution`, augmented Lagrangian `augmentedLagrangian1`
   (`L_λ = L + λ(z^μ_μ - L)`), literal and normal vakonomic principles `IsUnguardedVakonomicField`
   and `IsVakonomicHerglotzField`, closed action dependence `HasClosedActionDependenceAlong1`, and
   dissipation 1-form pullback `dissipationFormPullback1` (`(j¹ρ)^* θ_L`).

## Main declarations

* `Papers.arxiv_2211_17058.spacetimeVolumeForm`,
  `Papers.arxiv_2211_17058.contractedVolumeForm`,
  `Papers.arxiv_2211_17058.actionDensityForm`,
  `Papers.arxiv_2211_17058.canonicalDiffActionForm`,
  `Papers.arxiv_2211_17058.canonicalDiffActionForm_actionDensityForm`.
* `Papers.arxiv_2211_17058.FirstOrderJet`, `Papers.arxiv_2211_17058.constraintPhi1`,
  `Papers.arxiv_2211_17058.ConstrainedFieldSections1`,
  `Papers.arxiv_2211_17058.constraintForce1`,
  `Papers.arxiv_2211_17058.IsNonholonomicHerglotzField`,
  `Papers.arxiv_2211_17058.IsFirstOrderHerglotzFieldSolution`,
  `Papers.arxiv_2211_17058.IsVakonomicHerglotzField`,
  `Papers.arxiv_2211_17058.HasClosedActionDependenceAlong1`,
  `Papers.arxiv_2211_17058.dissipationFormPullback1`.

## Source correspondence

* Section 3.1 (`main.tex:567-630`): `spacetimeVolumeForm`, `contractedVolumeForm`,
  `canonicalDiffActionForm`, `canonicalDiffActionForm_actionDensityForm`, `FirstOrderJet`,
  `constraintPhi1`, `ConstrainedFieldSections1`.
* Section 3.2 (`\label{dfn:noholonomicfield}`, `\eqref{eq:nonholonomic}`, `\eqref{eq:herFilEq}`):
  `constraintForce1`, `IsNonholonomicHerglotzField`, `IsFirstOrderHerglotzFieldSolution`.
* Section 3.3–3.4 (`\label{dfn:LagMultfield}`, `\eqref{condcerrada}`):
  `augmentedLagrangian1`, `IsUnguardedVakonomicField`, `IsVakonomicHerglotzField`,
  `HasClosedActionDependenceAlong1`, `dissipationFormPullback1`.

## Formalization Notes

* Section 3.3: when variations vanish on the entire boundary `∂D`, the
  literal constrained integral vanishes identically via Stokes' theorem and the abnormal multiplier
  `λ ≡ 1` makes `L_λ = z^μ_μ` a null Lagrangian; the repaired normal vakonomic principle
  (`IsVakonomicHerglotzField`) requires a normal multiplier `∃ x ∈ D, λ x ≠ 1` (matching
  `main.tex:801`).
-/

public section

namespace Papers.arxiv_2211_17058

open ContinuousLinearMap Filter Function MeasureTheory Set Topology
open scoped ContDiff Manifold Topology

/-! ### 1. Directional Derivatives, Differential Forms, and `FirstJetBundle` Bridge -/

/-- Directional partial derivative `∂_μ f(x) := Df(x)(e_μ)` on `Fin m → ℝ`. -/
noncomputable def dirDeriv {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Fin m) (f : (Fin m → ℝ) → F) (x : Fin m → ℝ) : F :=
  fderiv ℝ f x (Pi.single μ 1)

theorem dirDeriv_def {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Fin m) (f : (Fin m → ℝ) → F) :
    dirDeriv μ f = fun x ↦ fderiv ℝ f x (Pi.single μ 1) := by rfl

@[simp, grind =]
theorem dirDeriv_apply {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Fin m) (f : (Fin m → ℝ) → F) (x : Fin m → ℝ) :
    dirDeriv μ f x = fderiv ℝ f x (Pi.single μ 1) := by rfl

/-- Divergence `z^μ_μ(x) := ∑_μ ∂_μ(ζ^μ)(x)` of an action-density coefficient field. -/
noncomputable def actionDiv {m : ℕ} (ζ : (Fin m → ℝ) → Fin m → ℝ) (x : Fin m → ℝ) : ℝ :=
  ∑ μ : Fin m, dirDeriv μ (fun y ↦ ζ y μ) x

theorem actionDiv_def {m : ℕ} (ζ : (Fin m → ℝ) → Fin m → ℝ) :
    actionDiv ζ = fun x ↦ ∑ μ : Fin m, dirDeriv μ (fun y ↦ ζ y μ) x := by rfl

@[simp, grind =]
theorem actionDiv_apply {m : ℕ} (ζ : (Fin m → ℝ) → Fin m → ℝ) (x : Fin m → ℝ) :
    actionDiv ζ x = ∑ μ : Fin m, dirDeriv μ (fun y ↦ ζ y μ) x := by rfl

/-- Bridge to `TauCeti.FirstJetBundle`: on the trivial vector bundle over `Fin m → ℝ`, the
derivative component of `FirstJetBundle.jet` on `Pi.single μ 1` equals `dirDeriv μ σ x`. -/
theorem firstJetTrivial_snd_single {m : ℕ} {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (σ : (x : Fin m → ℝ) → Bundle.Trivial (Fin m → ℝ) U x) (x : Fin m → ℝ) (μ : Fin m) :
    (TauCeti.FirstJetBundle.jet 𝓘(ℝ, Fin m → ℝ) U σ x).2 (Pi.single μ 1) = dirDeriv μ σ x := by
  rw [TauCeti.FirstJetBundle.jet_trivial_snd, dirDeriv_apply]

/-- Standard volume `m`-form `d^m x = dx^1 ∧ ⋯ ∧ dx^m` on `Fin m → ℝ`. -/
noncomputable def spacetimeVolumeForm (m : ℕ) : (Fin m → ℝ) [⋀^Fin m]→L[ℝ] ℝ :=
  AlternatingMap.toContinuousAlternatingMap Matrix.detRowAlternating

theorem spacetimeVolumeForm_def (m : ℕ) :
    spacetimeVolumeForm m =
      AlternatingMap.toContinuousAlternatingMap Matrix.detRowAlternating := by rfl

/-- Interior-product basis `(m - 1)`-forms `d^{m-1} x_μ = ι_{∂/∂x^μ} d^m x` for `m = d + 1`. -/
noncomputable def contractedVolumeForm (d : ℕ) (μ : Fin (d + 1)) :
    (Fin (d + 1) → ℝ) [⋀^Fin d]→L[ℝ] ℝ :=
  (spacetimeVolumeForm (d + 1)).curryLeft (Pi.single μ 1)

theorem contractedVolumeForm_def (d : ℕ) (μ : Fin (d + 1)) :
    contractedVolumeForm d μ = (spacetimeVolumeForm (d + 1)).curryLeft (Pi.single μ 1) := by rfl

@[simp, grind =]
theorem contractedVolumeForm_apply (d : ℕ) (μ : Fin (d + 1)) (v : Fin d → Fin (d + 1) → ℝ) :
    contractedVolumeForm d μ v =
      spacetimeVolumeForm (d + 1) (Matrix.vecCons (Pi.single μ 1) v) := by
  rw [contractedVolumeForm_def, ContinuousAlternatingMap.curryLeft_apply_apply]

/-- Differential `(m - 1)`-form `ζ^μ d^{m-1} x_μ` associated to `ζ : ℝ^{d+1} → ℝ^{d+1}`. -/
noncomputable def actionDensityForm {d : ℕ}
    (ζ : (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ) (x : Fin (d + 1) → ℝ) :
    (Fin (d + 1) → ℝ) [⋀^Fin d]→L[ℝ] ℝ :=
  ∑ μ : Fin (d + 1), ζ x μ • contractedVolumeForm d μ

@[simp, grind =]
theorem actionDensityForm_apply {d : ℕ}
    (ζ : (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ) (x : Fin (d + 1) → ℝ) :
    actionDensityForm ζ x = ∑ μ : Fin (d + 1), ζ x μ • contractedVolumeForm d μ := by rfl

/-- **Canonical differential action form** `DS̄(j¹α) = dα` via Mathlib's `extDeriv`. -/
noncomputable def canonicalDiffActionForm {d : ℕ}
    (α : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) [⋀^Fin d]→L[ℝ] ℝ)
    (x : Fin (d + 1) → ℝ) : (Fin (d + 1) → ℝ) [⋀^Fin (d + 1)]→L[ℝ] ℝ :=
  extDeriv α x

@[simp, grind =]
theorem canonicalDiffActionForm_apply {d : ℕ}
    (α : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) [⋀^Fin d]→L[ℝ] ℝ)
    (x : Fin (d + 1) → ℝ) :
    canonicalDiffActionForm α x = extDeriv α x := by rfl

private lemma spacetimeVolumeForm_stdBasis (m : ℕ) :
    spacetimeVolumeForm m (fun i : Fin m ↦ (Pi.single i (1 : ℝ) : Fin m → ℝ)) = 1 := by
  rw [spacetimeVolumeForm_def, AlternatingMap.coe_toContinuousAlternatingMap]
  have hmat :
      (Matrix.of fun i : Fin m ↦ (Pi.single i (1 : ℝ) : Fin m → ℝ)) =
        (1 : Matrix (Fin m) (Fin m) ℝ) := by
    ext i j
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  change Matrix.det (Matrix.of fun i : Fin m ↦ (Pi.single i (1 : ℝ) : Fin m → ℝ)) = 1
  rw [hmat, Matrix.det_one]

private lemma contractedVolumeForm_removeNth_stdBasis (d : ℕ) (μ i : Fin (d + 1)) :
    contractedVolumeForm d μ
        (Fin.removeNth i (fun j : Fin (d + 1) ↦ (Pi.single j (1 : ℝ) : Fin (d + 1) → ℝ))) =
      if μ = i then (-1 : ℝ) ^ (i : ℕ) else 0 := by
  let b : Fin (d + 1) → Fin (d + 1) → ℝ := fun j ↦ Pi.single j (1 : ℝ)
  rw [contractedVolumeForm_apply]
  change spacetimeVolumeForm (d + 1) (Matrix.vecCons (b μ) (Fin.removeNth i b)) = _
  split_ifs with hμi
  · subst hμi
    have hcycle_succAbove (j : Fin d) : μ.cycleRange (μ.succAbove j) = j.succ := by
      by_cases hlt : j.castSucc < μ
      · rw [Fin.succAbove_of_castSucc_lt _ _ hlt, Fin.cycleRange_of_lt hlt]
        exact Fin.ext (by simp)
      · have hgt : μ < j.succ := Nat.lt_succ_of_le (not_lt.mp hlt)
        rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hlt), Fin.cycleRange_of_gt hgt]
    have hinsert : Matrix.vecCons (b μ) (Fin.removeNth μ b) =
        b ∘ ⇑(Fin.cycleRange μ).symm := by
      ext k
      refine Fin.cases ?_ (fun j ↦ ?_) k
      · have h0 : (Fin.cycleRange μ).symm 0 = μ :=
          (Fin.cycleRange μ).symm_apply_eq.mpr (Fin.cycleRange_self μ).symm
        simp [Matrix.vecCons, h0]
      · have hj : (Fin.cycleRange μ).symm j.succ = μ.succAbove j :=
          (Fin.cycleRange μ).symm_apply_eq.mpr (hcycle_succAbove j).symm
        simp [Matrix.vecCons, Fin.removeNth, hj]
    have hmap :=
      (spacetimeVolumeForm (d + 1)).toAlternatingMap.map_perm b (Fin.cycleRange μ).symm
    rw [hinsert]
    calc
      (spacetimeVolumeForm (d + 1)).toAlternatingMap (b ∘ ⇑(Fin.cycleRange μ).symm)
          = (Equiv.Perm.sign (Fin.cycleRange μ).symm : ℤ) • spacetimeVolumeForm (d + 1) b := hmap
      _ = (-1 : ℝ) ^ (μ : ℕ) * 1 := by
            rw [zsmul_eq_mul, spacetimeVolumeForm_stdBasis, Equiv.Perm.sign_symm,
              Fin.sign_cycleRange, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
              Int.cast_pow, Int.cast_neg, Int.cast_one]
      _ = (-1 : ℝ) ^ (μ : ℕ) := mul_one _
  · have hex : ∃ k : Fin d, Fin.removeNth i b k = b μ := by
      by_cases hlt : μ < i
      · refine ⟨⟨μ.1, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ i.2)⟩, ?_⟩
        simp [Fin.removeNth, Fin.succAbove, hlt]
      · have hgt : i < μ := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hμi)
        obtain ⟨k, hk⟩ := Fin.eq_succ_of_ne_zero (ne_of_gt (Nat.zero_lt_of_lt hgt))
        refine ⟨k, ?_⟩
        have hik : ¬ k.castSucc < i := by
          rw [hk] at hgt
          exact not_lt.mpr (Nat.le_of_lt_succ hgt)
        simp [Fin.removeNth, Fin.succAbove, hik, hk]
    obtain ⟨k, hk⟩ := hex
    exact (spacetimeVolumeForm (d + 1)).map_eq_zero_of_eq _
      (by simp [Matrix.vecCons, hk]) (Fin.succ_ne_zero k).symm

/-- **Coordinate formula for the canonical differential action form** (`main.tex:599-600`):
`DS̄(j¹(ζ^μ d^{m-1} x_μ))(e_0, …, e_d) = ∑_μ ∂_μ ζ^μ`. -/
theorem canonicalDiffActionForm_actionDensityForm_stdBasis {d : ℕ}
    {ζ : (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ} {x : Fin (d + 1) → ℝ}
    (hζ : DifferentiableAt ℝ ζ x) :
    canonicalDiffActionForm (actionDensityForm ζ) x
        (fun j : Fin (d + 1) ↦ (Pi.single j (1 : ℝ) : Fin (d + 1) → ℝ)) =
      actionDiv ζ x := by
  let b : Fin (d + 1) → Fin (d + 1) → ℝ := fun j ↦ Pi.single j (1 : ℝ)
  have hdiff_μ (μ : Fin (d + 1)) : DifferentiableAt ℝ (fun y ↦ ζ y μ) x :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) ↦ ℝ) μ).differentiableAt).comp
      x hζ
  have hω : DifferentiableAt ℝ (actionDensityForm ζ) x := by
    change DifferentiableAt ℝ (fun y ↦ ∑ μ : Fin (d + 1), ζ y μ • contractedVolumeForm d μ) x
    exact DifferentiableAt.fun_sum fun μ _ ↦
      (hdiff_μ μ).smul_const (contractedVolumeForm d μ)
  rw [canonicalDiffActionForm_apply, extDeriv_apply hω b, actionDiv_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heval : (fun y ↦ actionDensityForm ζ y (i.removeNth b)) =
      fun y ↦ ((-1 : ℝ) ^ i.val) * ζ y i := by
    ext y
    simp only [actionDensityForm_apply, ContinuousAlternatingMap.sum_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, b,
      contractedVolumeForm_removeNth_stdBasis, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, mul_comm]
  rw [heval, ((hdiff_μ i).hasFDerivAt.const_mul ((-1 : ℝ) ^ i.val)).fderiv,
    smul_apply, smul_eq_mul, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  have hpow : ((-1 : ℝ) ^ i.val) * ((-1 : ℝ) ^ i.val) = 1 := by
    rw [← pow_add, ← two_mul]
    exact Even.neg_one_pow ⟨i.val, two_mul _⟩
  calc
    (-1 : ℝ) ^ i.val * ((-1 : ℝ) ^ i.val * fderiv ℝ (fun y ↦ ζ y i) x (b i))
        = ((-1 : ℝ) ^ i.val * (-1 : ℝ) ^ i.val) * dirDeriv i (fun y ↦ ζ y i) x := by
          rw [dirDeriv_apply]
          ring
    _ = dirDeriv i (fun y ↦ ζ y i) x := by rw [hpow, one_mul]

/-- **Intrinsic identity `DS̄(j¹(ζ^μ d^{m-1} x_μ)) = (z^μ_μ) d^m x`** as `ContinuousAlternatingMap`s
on `Fin (d + 1) → ℝ`. -/
theorem canonicalDiffActionForm_actionDensityForm {d : ℕ}
    {ζ : (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ} {x : Fin (d + 1) → ℝ}
    (hζ : DifferentiableAt ℝ ζ x) :
    canonicalDiffActionForm (actionDensityForm ζ) x =
      actionDiv ζ x • spacetimeVolumeForm (d + 1) := by
  let hbasis := Pi.basisFun ℝ (Fin (d + 1))
  let b : Fin (d + 1) → Fin (d + 1) → ℝ := fun i ↦ Pi.single i (1 : ℝ)
  suffices h_alt :
      (canonicalDiffActionForm (actionDensityForm ζ) x).toAlternatingMap =
        (actionDiv ζ x • spacetimeVolumeForm (d + 1)).toAlternatingMap by
    ext v
    exact DFunLike.congr_fun h_alt v
  refine hbasis.ext_alternating fun v hv ↦ ?_
  classical
  let σ : Equiv.Perm (Fin (d + 1)) := Equiv.ofBijective v
    ((Fintype.bijective_iff_injective_and_card v).mpr ⟨hv, rfl⟩)
  have hv_eq : (fun i ↦ hbasis (v i)) = b ∘ ⇑σ := by
    ext i j
    simp [hbasis, Pi.basisFun_apply, b, σ]
  rw [hv_eq, (canonicalDiffActionForm (actionDensityForm ζ) x).toAlternatingMap.map_perm b σ,
    ContinuousAlternatingMap.toAlternatingMap_smul, smul_apply,
    (spacetimeVolumeForm (d + 1)).toAlternatingMap.map_perm b σ]
  change (Equiv.Perm.sign σ : ℤ) • canonicalDiffActionForm (actionDensityForm ζ) x b =
    actionDiv ζ x • ((Equiv.Perm.sign σ : ℤ) • spacetimeVolumeForm (d + 1) b)
  rw [canonicalDiffActionForm_actionDensityForm_stdBasis hζ, spacetimeVolumeForm_stdBasis,
    zsmul_eq_mul, zsmul_eq_mul, smul_eq_mul, mul_one, mul_comm]

/-! ### 2. First-Order Herglotz Field Theory Definitions (`§3.1–3.4`) -/

/-- Adapted coordinates `(x^μ, u, u_μ, z^ν, z^ν_μ)` of `J¹(E ×_M Λ^{m-1} M)`. -/
@[ext]
structure FirstOrderJet (m : ℕ) (U : Type*) where
  /-- Spacetime point `x^μ`. -/
  x : Fin m → ℝ
  /-- Field value `u`. -/
  u : U
  /-- First partial derivatives `u_μ` of the field. -/
  du : Fin m → U
  /-- Action-density values `z^ν`. -/
  z : Fin m → ℝ
  /-- First partial derivatives `z^ν_μ = ∂_μ z^ν` of the action density. -/
  dz : Fin m → Fin m → ℝ

/-- First-order Herglotz Lagrangian `L(x, u, u_μ, z)`. -/
abbrev FirstOrderLagrangian (m : ℕ) (U : Type*) : Type _ :=
  (Fin m → ℝ) × U × (Fin m → U) × (Fin m → ℝ) → ℝ

/-- Section `ρ = (σ, ζ)` of `E ×_M Λ^{m-1} M` over `Fin m → ℝ`. -/
abbrev FieldSection (m : ℕ) (U : Type*) : Type _ :=
  ((Fin m → ℝ) → U) × ((Fin m → ℝ) → Fin m → ℝ)

section PureFirstOrderDefs

variable {m : ℕ} {U : Type*}

/-- Partial derivative `∂L / ∂z^ν : ℝ` of a first-order Lagrangian. -/
noncomputable def partialZ1 (L : FirstOrderLagrangian m U) (x : Fin m → ℝ) (u : U)
    (du : Fin m → U) (z : Fin m → ℝ) (ν : Fin m) : ℝ :=
  deriv (fun r ↦ L (x, u, du, Function.update z ν r)) (z ν)

@[simp, grind =]
theorem partialZ1_apply (L : FirstOrderLagrangian m U) (x : Fin m → ℝ) (u : U)
    (du : Fin m → U) (z : Fin m → ℝ) (ν : Fin m) :
    partialZ1 L x u du z ν =
      deriv (fun r ↦ L (x, u, du, Function.update z ν r)) (z ν) := by rfl

/-- First-order Herglotz constraint function `ϕ = z^μ_μ - L(x, u, u_μ, z)`. -/
def constraintPhi1 (L : FirstOrderLagrangian m U) (j : FirstOrderJet m U) : ℝ :=
  (∑ μ : Fin m, j.dz μ μ) - L (j.x, j.u, j.du, j.z)

@[simp, grind =]
theorem constraintPhi1_apply (L : FirstOrderLagrangian m U) (j : FirstOrderJet m U) :
    constraintPhi1 L j = (∑ μ : Fin m, j.dz μ μ) - L (j.x, j.u, j.du, j.z) := by rfl

/-- Augmented vakonomic Lagrangian `L_λ = L + λ(z^μ_μ - L)` (`main.tex:747`). -/
def augmentedLagrangian1 (L : FirstOrderLagrangian m U) (lam : (Fin m → ℝ) → ℝ)
    (j : FirstOrderJet m U) : ℝ :=
  L (j.x, j.u, j.du, j.z) + lam j.x * constraintPhi1 L j

@[simp, grind =]
theorem augmentedLagrangian1_apply (L : FirstOrderLagrangian m U) (lam : (Fin m → ℝ) → ℝ)
    (j : FirstOrderJet m U) :
    augmentedLagrangian1 L lam j = L (j.x, j.u, j.du, j.z) + lam j.x * constraintPhi1 L j := by rfl

end PureFirstOrderDefs

section NormedFirstOrderDefs

variable {m : ℕ} {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- First-jet prolongation `j¹ρ(x)` of a field-action section `ρ = (σ, ζ)`. -/
noncomputable def firstJetProlong (ρ : FieldSection m U) (x : Fin m → ℝ) : FirstOrderJet m U where
  x := x
  u := ρ.1 x
  du := fun μ ↦ dirDeriv μ ρ.1 x
  z := ρ.2 x
  dz := fun ν μ ↦ dirDeriv μ (fun y ↦ ρ.2 y ν) x

@[simp, grind =]
theorem firstJetProlong_x (ρ : FieldSection m U) (x : Fin m → ℝ) :
    (firstJetProlong ρ x).x = x := by rfl

@[simp, grind =]
theorem firstJetProlong_u (ρ : FieldSection m U) (x : Fin m → ℝ) :
    (firstJetProlong ρ x).u = ρ.1 x := by rfl

@[simp, grind =]
theorem firstJetProlong_du (ρ : FieldSection m U) (x : Fin m → ℝ) (μ : Fin m) :
    (firstJetProlong ρ x).du μ = dirDeriv μ ρ.1 x := by rfl

@[simp, grind =]
theorem firstJetProlong_z (ρ : FieldSection m U) (x : Fin m → ℝ) :
    (firstJetProlong ρ x).z = ρ.2 x := by rfl

@[simp, grind =]
theorem firstJetProlong_dz (ρ : FieldSection m U) (x : Fin m → ℝ) (ν μ : Fin m) :
    (firstJetProlong ρ x).dz ν μ = dirDeriv μ (fun y ↦ ρ.2 y ν) x := by rfl

/-- Partial derivative `∂L / ∂u : U →L[ℝ] ℝ` of a first-order Lagrangian. -/
noncomputable def partialU1 (L : FirstOrderLagrangian m U) (x : Fin m → ℝ) (u : U)
    (du : Fin m → U) (z : Fin m → ℝ) : U →L[ℝ] ℝ :=
  fderiv ℝ (fun u' ↦ L (x, u', du, z)) u

@[simp, grind =]
theorem partialU1_apply (L : FirstOrderLagrangian m U) (x : Fin m → ℝ) (u : U)
    (du : Fin m → U) (z : Fin m → ℝ) :
    partialU1 L x u du z = fderiv ℝ (fun u' ↦ L (x, u', du, z)) u := by rfl

/-- Partial derivative `∂L / ∂u_μ : U →L[ℝ] ℝ` of a first-order Lagrangian. -/
noncomputable def partialUJet1 (L : FirstOrderLagrangian m U) (x : Fin m → ℝ) (u : U)
    (du : Fin m → U) (z : Fin m → ℝ) (μ : Fin m) : U →L[ℝ] ℝ :=
  fderiv ℝ (fun w ↦ L (x, u, Function.update du μ w, z)) (du μ)

@[simp, grind =]
theorem partialUJet1_apply (L : FirstOrderLagrangian m U) (x : Fin m → ℝ) (u : U)
    (du : Fin m → U) (z : Fin m → ℝ) (μ : Fin m) :
    partialUJet1 L x u du z μ =
      fderiv ℝ (fun w ↦ L (x, u, Function.update du μ w, z)) (du μ) := by rfl

/-- Constrained smooth sections `Ω` on `D` satisfying `(j¹ρ)^* Φ = 0`, i.e., `z^μ_μ = L`. -/
def ConstrainedFieldSections1 (D : Set (Fin m → ℝ)) (L : FirstOrderLagrangian m U)
    (ρ : FieldSection m U) : Prop :=
  ContDiffOn ℝ ∞ ρ.1 D ∧ ContDiffOn ℝ ∞ ρ.2 D ∧
    ∀ x ∈ D, constraintPhi1 L (firstJetProlong ρ x) = 0

@[simp, grind =]
theorem constrainedFieldSections1_iff (D : Set (Fin m → ℝ)) (L : FirstOrderLagrangian m U)
    (ρ : FieldSection m U) :
    ConstrainedFieldSections1 D L ρ ↔
      ContDiffOn ℝ ∞ ρ.1 D ∧ ContDiffOn ℝ ∞ ρ.2 D ∧
        ∀ x ∈ D, constraintPhi1 L (firstJetProlong ρ x) = 0 := by rfl

/-- Action functional `𝒜(ρ) := ∫_{x ∈ D} L(j¹ρ(x)) dx` (`main.tex:624`). -/
noncomputable def fieldAction1 (D : Set (Fin m → ℝ)) (L : FirstOrderLagrangian m U)
    (ρ : FieldSection m U) : ℝ :=
  ∫ x in D, L (x, ρ.1 x, (fun μ ↦ dirDeriv μ ρ.1 x), ρ.2 x)

@[simp, grind =]
theorem fieldAction1_apply (D : Set (Fin m → ℝ)) (L : FirstOrderLagrangian m U)
    (ρ : FieldSection m U) :
    fieldAction1 D L ρ = ∫ x in D, L (x, ρ.1 x, (fun μ ↦ dirDeriv μ ρ.1 x), ρ.2 x) := by rfl

/-- Smooth compactly supported interior field variation `ξ = (ξ_u, ξ_z)` supported inside `D`. -/
def IsInteriorFieldVariation (D : Set (Fin m → ℝ)) (ξ : FieldSection m U) : Prop :=
  ContDiff ℝ ∞ ξ.1 ∧ HasCompactSupport ξ.1 ∧ tsupport ξ.1 ⊆ D ∧
    ContDiff ℝ ∞ ξ.2 ∧ HasCompactSupport ξ.2 ∧ tsupport ξ.2 ⊆ D

@[simp, grind =]
theorem isInteriorFieldVariation_iff (D : Set (Fin m → ℝ)) (ξ : FieldSection m U) :
    IsInteriorFieldVariation D ξ ↔
      ContDiff ℝ ∞ ξ.1 ∧ HasCompactSupport ξ.1 ∧ tsupport ξ.1 ⊆ D ∧
        ContDiff ℝ ∞ ξ.2 ∧ HasCompactSupport ξ.2 ∧ tsupport ξ.2 ⊆ D := by rfl

/-- Contraction `φ(ξ¹)` of `ι_𝒮 dΦ` with the prolonged variation `ξ¹` (`main.tex:650, 694`):
in local coordinates, `(∂ϕ/∂u_μ)(ξ_u) + (∂ϕ/∂z^ν_μ) ξ_z^ν = ξ_z^μ - (∂L/∂u_μ)(ξ_u)`. -/
noncomputable def constraintForce1 (L : FirstOrderLagrangian m U) (j : FirstOrderJet m U)
    (ξu : U) (ξz : Fin m → ℝ) (μ : Fin m) : ℝ :=
  fderiv ℝ (fun w ↦ constraintPhi1 L { j with du := Function.update j.du μ w }) (j.du μ) ξu +
    ∑ ν : Fin m,
      deriv (fun r ↦ constraintPhi1 L
        { j with dz := Function.update j.dz ν (Function.update (j.dz ν) μ r) })
        (j.dz ν μ) * ξz ν

@[simp, grind =]
theorem constraintForce1_apply (L : FirstOrderLagrangian m U) (j : FirstOrderJet m U)
    (ξu : U) (ξz : Fin m → ℝ) (μ : Fin m) :
    constraintForce1 L j ξu ξz μ =
      fderiv ℝ (fun w ↦ constraintPhi1 L { j with du := Function.update j.du μ w }) (j.du μ) ξu +
        ∑ ν : Fin m,
          deriv (fun r ↦ constraintPhi1 L
            { j with dz := Function.update j.dz ν (Function.update (j.dz ν) μ r) })
            (j.dz ν μ) * ξz ν := by rfl

/-- Pointwise Lie derivative `(j¹ρ)^*(ℒ_{ξ¹} L)(x)` of `L` along the 1-jet prolongation `ξ¹`. -/
noncomputable def lieDerivLagrangian1 (L : FirstOrderLagrangian m U) (ρ ξ : FieldSection m U)
    (x : Fin m → ℝ) : ℝ :=
  deriv (fun s : ℝ ↦ L (x, ρ.1 x + s • ξ.1 x,
    (fun μ ↦ dirDeriv μ ρ.1 x + s • dirDeriv μ ξ.1 x), ρ.2 x + s • ξ.2 x)) 0

@[simp, grind =]
theorem lieDerivLagrangian1_apply (L : FirstOrderLagrangian m U) (ρ ξ : FieldSection m U)
    (x : Fin m → ℝ) :
    lieDerivLagrangian1 L ρ ξ x =
      deriv (fun s : ℝ ↦ L (x, ρ.1 x + s • ξ.1 x,
        (fun μ ↦ dirDeriv μ ρ.1 x + s • dirDeriv μ ξ.1 x), ρ.2 x + s • ξ.2 x)) 0 := by rfl

/-- **Non-holonomic Herglotz variational principle for fields**. -/
def IsNonholonomicHerglotzField (D : Set (Fin m → ℝ)) (L : FirstOrderLagrangian m U)
    (ρ : FieldSection m U) : Prop :=
  ∀ ξ : FieldSection m U, IsInteriorFieldVariation D ξ →
    (∀ x ∈ D, ∀ μ : Fin m, constraintForce1 L (firstJetProlong ρ x) (ξ.1 x) (ξ.2 x) μ = 0) →
    ∫ x in D, lieDerivLagrangian1 L ρ ξ x = 0

@[simp, grind =]
theorem isNonholonomicHerglotzField_iff (D : Set (Fin m → ℝ)) (L : FirstOrderLagrangian m U)
    (ρ : FieldSection m U) :
    IsNonholonomicHerglotzField D L ρ ↔
      ∀ ξ : FieldSection m U, IsInteriorFieldVariation D ξ →
        (∀ x ∈ D, ∀ μ : Fin m, constraintForce1 L (firstJetProlong ρ x) (ξ.1 x) (ξ.2 x) μ = 0) →
        ∫ x in D, lieDerivLagrangian1 L ρ ξ x = 0 := by rfl

/-- **First-order Herglotz field equations** (`\eqref{eq:herFilEq}`, `\eqref{eq:LagMulHer}`):
`∑_μ D_μ(∂L / ∂u_μ) - ∂L / ∂u = ∑_μ (∂L / ∂z^μ) (∂L / ∂u_μ)` on `D`. -/
def IsFirstOrderHerglotzFieldSolution (D : Set (Fin m → ℝ)) (L : FirstOrderLagrangian m U)
    (ρ : FieldSection m U) : Prop :=
  ∀ x ∈ D,
    (∑ μ : Fin m,
      dirDeriv μ (fun y ↦ partialUJet1 L y (ρ.1 y) (fun τ ↦ dirDeriv τ ρ.1 y) (ρ.2 y) μ) x) -
      partialU1 L x (ρ.1 x) (fun τ ↦ dirDeriv τ ρ.1 x) (ρ.2 x) =
    ∑ μ : Fin m,
      partialZ1 L x (ρ.1 x) (fun τ ↦ dirDeriv τ ρ.1 x) (ρ.2 x) μ •
        partialUJet1 L x (ρ.1 x) (fun τ ↦ dirDeriv τ ρ.1 x) (ρ.2 x) μ

@[simp, grind =]
theorem isFirstOrderHerglotzFieldSolution_iff (D : Set (Fin m → ℝ)) (L : FirstOrderLagrangian m U)
    (ρ : FieldSection m U) :
    IsFirstOrderHerglotzFieldSolution D L ρ ↔
      ∀ x ∈ D,
        (∑ μ : Fin m,
          dirDeriv μ (fun y ↦ partialUJet1 L y (ρ.1 y) (fun τ ↦ dirDeriv τ ρ.1 y) (ρ.2 y) μ) x) -
          partialU1 L x (ρ.1 x) (fun τ ↦ dirDeriv τ ρ.1 x) (ρ.2 x) =
        ∑ μ : Fin m,
          partialZ1 L x (ρ.1 x) (fun τ ↦ dirDeriv τ ρ.1 x) (ρ.2 x) μ •
            partialUJet1 L x (ρ.1 x) (fun τ ↦ dirDeriv τ ρ.1 x) (ρ.2 x) μ := by rfl

/-- Pointwise Lie derivative `(j¹ρ)^*(ℒ_{ξ¹} L_λ)(x)` of `L_λ` along `ξ¹`. -/
noncomputable def lieDerivAugmented1 (L : FirstOrderLagrangian m U) (lam : (Fin m → ℝ) → ℝ)
    (ρ ξ : FieldSection m U) (x : Fin m → ℝ) : ℝ :=
  deriv (fun s : ℝ ↦ augmentedLagrangian1 L lam
    (firstJetProlong (ρ.1 + s • ξ.1, ρ.2 + s • ξ.2) x)) 0

@[simp, grind =]
theorem lieDerivAugmented1_apply (L : FirstOrderLagrangian m U) (lam : (Fin m → ℝ) → ℝ)
    (ρ ξ : FieldSection m U) (x : Fin m → ℝ) :
    lieDerivAugmented1 L lam ρ ξ x =
      deriv (fun s : ℝ ↦ augmentedLagrangian1 L lam
        (firstJetProlong (ρ.1 + s • ξ.1, ρ.2 + s • ξ.2) x)) 0 := by rfl

/-- Unconstrained stationarity of `𝒜_λ` for all interior variations `ξ` (`main.tex:759`). -/
def IsMultiplierStationary1 (D : Set (Fin m → ℝ)) (L : FirstOrderLagrangian m U)
    (ρ : FieldSection m U) (lam : (Fin m → ℝ) → ℝ) : Prop :=
  ∀ ξ : FieldSection m U, IsInteriorFieldVariation D ξ →
    ∫ x in D, lieDerivAugmented1 L lam ρ ξ x = 0

@[simp, grind =]
theorem isMultiplierStationary1_iff (D : Set (Fin m → ℝ)) (L : FirstOrderLagrangian m U)
    (ρ : FieldSection m U) (lam : (Fin m → ℝ) → ℝ) :
    IsMultiplierStationary1 D L ρ lam ↔
      ∀ ξ : FieldSection m U, IsInteriorFieldVariation D ξ →
        ∫ x in D, lieDerivAugmented1 L lam ρ ξ x = 0 := by rfl

/-- Literal unguarded Definition 3.3 (`\label{dfn:LagMultfield}` with `ξ|_{∂D} = 0`), which holds
vacuously for every `ρ ∈ Ω` by the divergence theorem. -/
def IsUnguardedVakonomicField (D : Set (Fin m → ℝ)) (L : FirstOrderLagrangian m U)
    (ρ : FieldSection m U) : Prop :=
  ∀ ξ : FieldSection m U, IsInteriorFieldVariation D ξ →
    (∀ x ∈ D, deriv (fun s : ℝ ↦
      constraintPhi1 L (firstJetProlong (ρ.1 + s • ξ.1, ρ.2 + s • ξ.2) x)) 0 = 0) →
    ∫ x in D, lieDerivLagrangian1 L ρ ξ x = 0

@[simp, grind =]
theorem isUnguardedVakonomicField_iff (D : Set (Fin m → ℝ)) (L : FirstOrderLagrangian m U)
    (ρ : FieldSection m U) :
    IsUnguardedVakonomicField D L ρ ↔
      ∀ ξ : FieldSection m U, IsInteriorFieldVariation D ξ →
        (∀ x ∈ D, deriv (fun s : ℝ ↦
          constraintPhi1 L (firstJetProlong (ρ.1 + s • ξ.1, ρ.2 + s • ξ.2) x)) 0 = 0) →
        ∫ x in D, lieDerivLagrangian1 L ρ ξ x = 0 := by rfl

/-- **Vakonomic Herglotz variational principle for first-order fields** (`\label{dfn:LagMultfield}`,
repaired to require a normal smooth Lagrange multiplier `∃ x ∈ D, λ x ≠ 1`, matching
`main.tex:801`). -/
def IsVakonomicHerglotzField (D : Set (Fin m → ℝ)) (L : FirstOrderLagrangian m U)
    (ρ : FieldSection m U) : Prop :=
  ∃ lam : (Fin m → ℝ) → ℝ, ContDiffOn ℝ ∞ lam D ∧ (∃ x ∈ D, lam x ≠ 1) ∧
    IsMultiplierStationary1 D L ρ lam

@[simp, grind =]
theorem isVakonomicHerglotzField_iff (D : Set (Fin m → ℝ)) (L : FirstOrderLagrangian m U)
    (ρ : FieldSection m U) :
    IsVakonomicHerglotzField D L ρ ↔
      ∃ lam : (Fin m → ℝ) → ℝ, ContDiffOn ℝ ∞ lam D ∧ (∃ x ∈ D, lam x ≠ 1) ∧
        IsMultiplierStationary1 D L ρ lam := by rfl

/-- Closed action dependence along a section `ρ` on `D` (`\eqref{condcerrada}`):
`D_ν(∂L / ∂z^μ) = D_μ(∂L / ∂z^ν)` along `j¹ρ`. -/
def HasClosedActionDependenceAlong1 (D : Set (Fin m → ℝ)) (L : FirstOrderLagrangian m U)
    (ρ : FieldSection m U) : Prop :=
  ∀ x ∈ D, ∀ μ ν : Fin m,
    dirDeriv ν (fun y ↦ partialZ1 L y (ρ.1 y) (fun τ ↦ dirDeriv τ ρ.1 y) (ρ.2 y) μ) x =
      dirDeriv μ (fun y ↦ partialZ1 L y (ρ.1 y) (fun τ ↦ dirDeriv τ ρ.1 y) (ρ.2 y) ν) x

@[simp, grind =]
theorem hasClosedActionDependenceAlong1_iff (D : Set (Fin m → ℝ)) (L : FirstOrderLagrangian m U)
    (ρ : FieldSection m U) :
    HasClosedActionDependenceAlong1 D L ρ ↔
      ∀ x ∈ D, ∀ μ ν : Fin m,
        dirDeriv ν (fun y ↦ partialZ1 L y (ρ.1 y) (fun τ ↦ dirDeriv τ ρ.1 y) (ρ.2 y) μ) x =
          dirDeriv μ (fun y ↦ partialZ1 L y (ρ.1 y) (fun τ ↦ dirDeriv τ ρ.1 y) (ρ.2 y) ν) x := by
  rfl

/-- Pullback `(j¹ρ)^* θ_L = (∂L / ∂z^μ ∘ j¹ρ) dx^μ` of the `M`-semibasic dissipation 1-form
(`main.tex:836`) as a genuine differential 1-form on `Fin m → ℝ`. -/
noncomputable def dissipationFormPullback1 (L : FirstOrderLagrangian m U) (ρ : FieldSection m U)
    (x : Fin m → ℝ) : (Fin m → ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
  ∑ μ : Fin m,
    partialZ1 L x (ρ.1 x) (fun τ ↦ dirDeriv τ ρ.1 x) (ρ.2 x) μ •
      ContinuousAlternatingMap.ofSubsingleton ℝ (Fin m → ℝ) ℝ (0 : Fin 1)
        (ContinuousLinearMap.proj μ)

@[simp, grind =]
theorem dissipationFormPullback1_apply_single (L : FirstOrderLagrangian m U) (ρ : FieldSection m U)
    (x : Fin m → ℝ) (v : Fin m → ℝ) :
    dissipationFormPullback1 L ρ x ![v] =
      ∑ μ : Fin m, partialZ1 L x (ρ.1 x) (fun τ ↦ dirDeriv τ ρ.1 x) (ρ.2 x) μ * v μ := by
  simp [dissipationFormPullback1, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply]

end NormedFirstOrderDefs

end Papers.arxiv_2211_17058
