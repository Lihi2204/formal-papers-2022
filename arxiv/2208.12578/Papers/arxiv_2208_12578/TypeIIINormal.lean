module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Al-Zoubi, Alev Kelleci, Tareq
   Hamadneh, "Surfaces of coordinate finite type in the Lorentz-Minkowski 3-space",
   arXiv:2208.12578 (v1), https://arxiv.org/abs/2208.12578. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12578.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# General Type III Normal Field and Reparametrization Theory

First fundamental form, canonical unit normal `typeIIIGenNormal`, uniqueness and local sign
constancy of continuous unit normals, non-parabolicity consequences, and the `C^3` reparametrization
`(u, v, k)` reducing `typeIIIGenParam` and `typeIIIGenNormal` to `typeIIIParam` and
`typeIIINormal` under `swapCoordEquiv` for `arXiv:2208.12578v1` (Sections 2--3), proved under
standard Lean axioms.

## Source correspondence

- `main.tex` (`arXiv:2208.12578v1`):
  Section 2 (eq. 2.3): `typeIIIGenParam_firstFundForm`, `typeIIIGenNormal`.
  Section 3 (lines 1889--1915): `typeIIIGenReparamU`, `typeIIIGenReparamV`, `typeIIIGenReparamK`,
  `swapCoordEquiv_typeIIIGenParam_eq_typeIIIParam`,
  `swapCoordEquiv_typeIIIGenNormal_eq_typeIIINormal`.

## Formalization notes

See `Papers/arxiv_2208_12578/README.md` (`## Formalization Notes`) and `Defs.lean` regarding
`swapCoordEquiv`.
-/

public section

namespace Papers.arxiv_2208_12578

open scoped Matrix
open PseudoEuclidean

private lemma fin2_update_zero (s θ t : ℝ) : Function.update ![s, θ] 0 t = ![t, θ] := by
  ext i; fin_cases i <;> rfl

private lemma fin2_update_one (s θ u : ℝ) : Function.update ![s, θ] 1 u = ![s, u] := by
  ext i; fin_cases i <;> rfl

private lemma fin2_eq_cons (y : Fin 2 → ℝ) : y = ![y 0, y 1] := by ext i; fin_cases i <;> rfl
private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp

private lemma differentiableAt_slice_of_contDiffAt {Ψ : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {y : Fin 2 → ℝ} {n : WithTop ℕ∞} (hn : n ≠ 0) (hcd : ContDiffAt ℝ n Ψ y) (i : Fin 2) :
    DifferentiableAt ℝ (fun t ↦ Ψ (Function.update y i t)) (y i) :=
  ((by rw [Function.update_eq_self]; exact hcd.differentiableAt hn :
      DifferentiableAt ℝ Ψ (Function.update y i (y i)))).comp (y i)
    (differentiableAt_pi.mpr fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji, differentiableAt_const])

private lemma hasDerivAt_quad (c a θ : ℝ) :
    HasDerivAt (fun u ↦ c + (1 / 2) * u ^ 2 * a) (θ * a) θ :=
  ((hasDerivAt_const θ c).add (((hasDerivAt_pow 2 θ).const_mul (1 / 2 : ℝ)).mul_const
    a)).congr_deriv (by simp)

private lemma const_sign_of_continuousOn_ne_zero {a b : ℝ} {φ : ℝ → ℝ}
    (hcont : ContinuousOn φ (Set.Ioo a b)) (hne : ∀ s ∈ Set.Ioo a b, φ s ≠ 0) :
    (∀ s ∈ Set.Ioo a b, 0 < φ s) ∨ (∀ s ∈ Set.Ioo a b, φ s < 0) := by
  rcases Set.eq_empty_or_nonempty (Set.Ioo a b) with hem | ⟨s₀, hs₀⟩
  · left; simp [hem]
  · have hord := (isPreconnected_Ioo.image φ hcont).ordConnected
    rcases lt_or_gt_of_ne (hne s₀ hs₀) with hneg | hpos
    · right; intro s hs; by_contra! hge
      obtain ⟨u, hu, hu0⟩ := hord.out ⟨s₀, hs₀, rfl⟩ ⟨s, hs, rfl⟩ ⟨le_of_lt hneg, hge⟩
      exact hne u hu hu0
    · left; intro s hs; by_contra! hle
      obtain ⟨u, hu, hu0⟩ := hord.out ⟨s, hs, rfl⟩ ⟨s₀, hs₀, rfl⟩ ⟨hle, le_of_lt hpos⟩
      exact hne u hu hu0

/-! ### 1. Coordinate Partials, First Fundamental Form, and Canonical Unit Normal -/

/-- Smoothness (`C^3`) of `typeIIIGenParam f g` on `paramRect (Set.Ioo a b) J`. -/
theorem contDiffOn_typeIIIGenParam {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b)) (J : Set ℝ) :
    ContDiffOn ℝ 3 (typeIIIGenParam f g) (paramRect (Set.Ioo a b) J) := by
  let U := paramRect (Set.Ioo a b) J
  have h0 : ContDiffOn ℝ 3 (fun y : Fin 2 → ℝ ↦ y 0) U := (contDiff_apply ℝ _ 0).contDiffOn
  have h1 : ContDiffOn ℝ 3 (fun y : Fin 2 → ℝ ↦ y 1) U := (contDiff_apply ℝ _ 1).contDiffOn
  have hm : Set.MapsTo (fun y : Fin 2 → ℝ ↦ y 0) U (Set.Ioo a b) := fun _ h ↦
    (mem_paramRect_iff.mp h).1
  have hfU := hf.comp h0 hm; have hgU := hg.comp h0 hm
  rw [show typeIIIGenParam f g = fun y ↦ ![y 1 * (f (y 0) - g (y 0)),
      g (y 0) + (1 / 2) * y 1 ^ 2 * (f (y 0) - g (y 0)),
      f (y 0) + (1 / 2) * y 1 ^ 2 * (f (y 0) - g (y 0))] from
    funext fun y ↦ typeIIIGenParam_def f g y]
  refine contDiffOn_pi.mpr fun i ↦ ?_; rcases fin3_cases i with rfl | rfl | rfl
  · exact h1.mul (hfU.sub hgU)
  · exact hgU.add ((contDiffOn_const.mul (h1.pow 2)).mul (hfU.sub hgU))
  · exact hfU.add ((contDiffOn_const.mul (h1.pow 2)).mul (hfU.sub hgU))

/-- Slice differentiability of `typeIIIGenParam f g` at any `y` with `y 0 ∈ (a, b)`. -/
theorem typeIIIGenParam_differentiableAt_slice {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    {y : Fin 2 → ℝ} (hy : y 0 ∈ Set.Ioo a b) (i : Fin 2) :
    DifferentiableAt ℝ (fun t ↦ typeIIIGenParam f g (Function.update y i t)) (y i) :=
  differentiableAt_slice_of_contDiffAt (by norm_num)
    ((contDiffOn_typeIIIGenParam hf hg Set.univ).contDiffAt
      ((isOpen_paramRect isOpen_Ioo isOpen_univ).mem_nhds (mem_paramRect_iff.mpr ⟨hy, trivial⟩))) i

/-- First coordinate partial derivative `∂_s x` of `typeIIIGenParam f g` at `![s, θ]`. -/
theorem coordPartial_zero_typeIIIGenParam {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    {s : ℝ} (hs : s ∈ Set.Ioo a b) (θ : ℝ) :
    coordPartial 0 (typeIIIGenParam f g) ![s, θ] =
      ![θ * (deriv f s - deriv g s), deriv g s + (1 / 2) * θ ^ 2 * (deriv f s - deriv g s),
        deriv f s + (1 / 2) * θ ^ 2 * (deriv f s - deriv g s)] := by
  have hfd := ((hf.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by norm_num)).hasDerivAt
  have hgd := ((hg.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by norm_num)).hasDerivAt
  refine HasDerivAt.coordPartial_eq (hasDerivAt_pi.mpr fun k ↦ ?_)
  rw [show (fun t ↦ typeIIIGenParam f g (Function.update ![s, θ] 0 t) k) =
      fun t ↦ (![θ * (f t - g t), g t + (1 / 2) * θ ^ 2 * (f t - g t),
        f t + (1 / 2) * θ ^ 2 * (f t - g t)] : Fin 3 → ℝ) k by
    ext t; simp [fin2_update_zero, typeIIIGenParam_def]]
  change HasDerivAt _ _ s; rcases fin3_cases k with rfl | rfl | rfl
  · exact (hfd.sub hgd).const_mul θ
  · exact hgd.add ((hfd.sub hgd).const_mul ((1 / 2) * θ ^ 2))
  · exact hfd.add ((hfd.sub hgd).const_mul ((1 / 2) * θ ^ 2))

/-- Second coordinate partial derivative `∂_θ x` of `typeIIIGenParam f g` at `![s, θ]`. -/
theorem coordPartial_one_typeIIIGenParam (f g : ℝ → ℝ) (s θ : ℝ) :
    coordPartial 1 (typeIIIGenParam f g) ![s, θ] =
      ![f s - g s, θ * (f s - g s), θ * (f s - g s)] := by
  refine HasDerivAt.coordPartial_eq (hasDerivAt_pi.mpr fun k ↦ ?_)
  rw [show (fun u ↦ typeIIIGenParam f g (Function.update ![s, θ] 1 u) k) =
      fun u ↦ (![u * (f s - g s), g s + (1 / 2) * u ^ 2 * (f s - g s),
        f s + (1 / 2) * u ^ 2 * (f s - g s)] : Fin 3 → ℝ) k by
    ext u; simp [fin2_update_one, typeIIIGenParam_def]]
  change HasDerivAt _ _ θ; rcases fin3_cases k with rfl | rfl | rfl
  · simpa using (hasDerivAt_id θ).mul_const (f s - g s)
  · simpa using hasDerivAt_quad (g s) (f s - g s) θ
  · simpa using hasDerivAt_quad (f s) (f s - g s) θ

/-- First fundamental form of `typeIIIGenParam f g` under `lorentzPPMSign`. -/
theorem typeIIIGenParam_firstFundForm {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    {s : ℝ} (hs : s ∈ Set.Ioo a b) (θ : ℝ) :
    firstFundForm lorentzPPMSign (typeIIIGenParam f g) ![s, θ] =
      Matrix.diagonal ![deriv g s ^ 2 - deriv f s ^ 2, (f s - g s) ^ 2] := by
  have h0 := coordPartial_zero_typeIIIGenParam hf hg hs θ
  have h1 := coordPartial_one_typeIIIGenParam f g s θ
  ext i j; rw [firstFundForm_apply, signedInner_lorentzPPMSign]
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    (try rw [h0]) <;> (try rw [h1]) <;> simp <;> ring

/-- Determinant of the first fundamental form of `typeIIIGenParam f g` at `![s, θ]`. -/
theorem typeIIIGenParam_det_firstFundForm {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    {s : ℝ} (hs : s ∈ Set.Ioo a b) (θ : ℝ) :
    (firstFundForm lorentzPPMSign (typeIIIGenParam f g) ![s, θ]).det =
      (deriv g s ^ 2 - deriv f s ^ 2) * (f s - g s) ^ 2 := by
  rw [typeIIIGenParam_firstFundForm hf hg hs θ, Matrix.det_diagonal, Fin.prod_univ_two]; rfl

/-- Canonical split-free unit normal for `typeIIIGenParam f g` under `lorentzPPMSign`. -/
noncomputable def typeIIIGenNormal (f g : ℝ → ℝ) (y : Fin 2 → ℝ) : Fin 3 → ℝ :=
  let d := Real.sqrt |deriv f (y 0) ^ 2 - deriv g (y 0) ^ 2|
  let p := deriv g (y 0) - deriv f (y 0); let q := deriv f (y 0) + deriv g (y 0)
  ![y 1 * p / d, ((y 1 ^ 2 - 1) * p + q) / (2 * d), ((y 1 ^ 2 + 1) * p + q) / (2 * d)]

theorem typeIIIGenNormal_def (f g : ℝ → ℝ) (y : Fin 2 → ℝ) :
    typeIIIGenNormal f g y =
      let d := Real.sqrt |deriv f (y 0) ^ 2 - deriv g (y 0) ^ 2|
      let p := deriv g (y 0) - deriv f (y 0); let q := deriv f (y 0) + deriv g (y 0)
      ![y 1 * p / d, ((y 1 ^ 2 - 1) * p + q) / (2 * d),
        ((y 1 ^ 2 + 1) * p + q) / (2 * d)] := by rfl

/-- Signed self-inner product of `typeIIIGenNormal f g ![s, θ]` under `lorentzPPMSign`. -/
theorem typeIIIGenNormal_signedInner_self {f g : ℝ → ℝ} {s : ℝ}
    (hdet : deriv g s ^ 2 - deriv f s ^ 2 ≠ 0) (θ : ℝ) :
    signedInner lorentzPPMSign (typeIIIGenNormal f g ![s, θ]) (typeIIIGenNormal f g ![s, θ]) =
      -(deriv g s ^ 2 - deriv f s ^ 2) / |deriv f s ^ 2 - deriv g s ^ 2| := by
  have habs : 0 < |deriv f s ^ 2 - deriv g s ^ 2| := abs_pos.mpr fun h0 ↦ hdet (by linarith)
  have hd_ne : Real.sqrt |deriv f s ^ 2 - deriv g s ^ 2| ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr habs)
  rw [signedInner_lorentzPPMSign, typeIIIGenNormal_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  trans -(deriv g s ^ 2 - deriv f s ^ 2) / Real.sqrt |deriv f s ^ 2 - deriv g s ^ 2| ^ 2
  · field_simp [hd_ne]; ring
  · rw [Real.sq_sqrt (le_of_lt habs)]

/-- Squared causal norm of `typeIIIGenNormal f g ![s, θ]` equals `1`. -/
theorem typeIIIGenNormal_signedInner_self_sq {f g : ℝ → ℝ} {s : ℝ}
    (hdet : deriv g s ^ 2 - deriv f s ^ 2 ≠ 0) (θ : ℝ) :
    signedInner lorentzPPMSign (typeIIIGenNormal f g ![s, θ])
      (typeIIIGenNormal f g ![s, θ]) ^ 2 = 1 := by
  rw [typeIIIGenNormal_signedInner_self hdet θ, div_pow, neg_sq, sq_abs,
    show (deriv g s ^ 2 - deriv f s ^ 2) ^ 2 = (deriv f s ^ 2 - deriv g s ^ 2) ^ 2 by ring,
    div_self (pow_ne_zero 2 fun h0 ↦ hdet (by linarith))]

/-- `typeIIIGenNormal f g` is a unit normal to `typeIIIGenParam f g` at `![s, θ]`. -/
theorem typeIIIGenParam_isUnitNormalAt {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    {s : ℝ} (hs : s ∈ Set.Ioo a b) (hdet : deriv g s ^ 2 - deriv f s ^ 2 ≠ 0) (θ : ℝ) :
    IsUnitNormalAt lorentzPPMSign (typeIIIGenParam f g) (typeIIIGenNormal f g) ![s, θ] := by
  refine ⟨typeIIIGenNormal_signedInner_self_sq hdet θ, fun i ↦ ?_⟩
  have hd_ne : Real.sqrt |deriv f s ^ 2 - deriv g s ^ 2| ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (abs_pos.mpr fun h0 ↦ hdet (by linarith)))
  rw [signedInner_lorentzPPMSign, typeIIIGenNormal_def]
  rcases fin2_cases i with rfl | rfl
  · rw [coordPartial_zero_typeIIIGenParam hf hg hs θ]; simp; field_simp [hd_ne]; ring
  · rw [coordPartial_one_typeIIIGenParam f g s θ]; simp; field_simp [hd_ne]; ring

/-- Non-parabolicity of `typeIIIGenParam f g` on `paramRect (Ioo a b) J` (`J.Nonempty`) forces
`f - g`, `g' - f'`, and `f' + g'` to vanish nowhere on `(a, b)`. -/
theorem typeIIIGenParam_nonparabolic_ne_zero {a b : ℝ} {f g : ℝ → ℝ} {J : Set ℝ}
    (hJne : J.Nonempty) (hf : ContDiffOn ℝ 3 f (Set.Ioo a b))
    (hg : ContDiffOn ℝ 3 g (Set.Ioo a b)) {N : (Fin 2 → ℝ) → Fin 3 → ℝ}
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIIIGenParam f g) N
      (paramRect (Set.Ioo a b) J)) :
    ∀ s ∈ Set.Ioo a b, f s - g s ≠ 0 ∧ deriv g s - deriv f s ≠ 0 ∧ deriv f s + deriv g s ≠ 0 := by
  obtain ⟨θ, hθ⟩ := hJne; intro s hs
  have hnd := isNonDegenerateAt_iff.mp ((isNonParabolicOn_iff.mp hnp) ![s, θ]
    (mem_paramRect_iff.mpr ⟨hs, hθ⟩)).1
  rw [typeIIIGenParam_det_firstFundForm hf hg hs θ] at hnd
  have hp : (deriv g s - deriv f s) * (deriv f s + deriv g s) * (f s - g s) ^ 2 ≠ 0 := by
    convert hnd using 1; ring
  exact ⟨fun h ↦ hp (by simp [h]), fun h ↦ hp (by simp [h]), fun h ↦ hp (by simp [h])⟩

/-! ### 2. Uniqueness, Smoothness, and Local Sign Constancy of Unit Normals -/

/-- Any unit normal vector to `typeIIIGenParam f g` at `![s, θ]` equals `±typeIIIGenNormal`. -/
theorem typeIIIGenNormal_eq_or_neg {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    {s : ℝ} (hs : s ∈ Set.Ioo a b) (hh0 : f s - g s ≠ 0)
    (hdet : deriv g s ^ 2 - deriv f s ^ 2 ≠ 0) {N : (Fin 2 → ℝ) → Fin 3 → ℝ} (θ : ℝ)
    (hunit : IsUnitNormalAt lorentzPPMSign (typeIIIGenParam f g) N ![s, θ]) :
    N ![s, θ] = typeIIIGenNormal f g ![s, θ] ∨ N ![s, θ] = -typeIIIGenNormal f g ![s, θ] := by
  set v := N ![s, θ]; set p := deriv g s - deriv f s; set q := deriv f s + deriv g s
  set d := Real.sqrt |deriv f s ^ 2 - deriv g s ^ 2|
  have hpq : p * q = deriv g s ^ 2 - deriv f s ^ 2 := by dsimp [p, q]; ring
  have hp_ne : p ≠ 0 := fun h0 ↦ hdet (by rw [← hpq, h0, zero_mul])
  have hd_ne : d ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (abs_pos.mpr fun h0 ↦ hdet (by linarith)))
  have ho1 := hunit.orthogonal 1
  rw [signedInner_lorentzPPMSign, coordPartial_one_typeIIIGenParam f g s θ] at ho1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at ho1
  have hv0 : v 0 = θ * (v 2 - v 1) :=
    sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination ho1)).resolve_left hh0)
  set A := v 2 - v 1; set B := v 2 + v 1
  have hv1 : v 1 = (B - A) / 2 := by dsimp [A, B]; ring
  have hv2 : v 2 = (B + A) / 2 := by dsimp [A, B]; ring
  have ho0 := hunit.orthogonal 0
  rw [signedInner_lorentzPPMSign, coordPartial_zero_typeIIIGenParam hf hg hs θ] at ho0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at ho0
  change θ * (deriv f s - deriv g s) * v 0 + _ * v 1 - _ * v 2 = 0 at ho0; rw [hv0] at ho0
  have hpB : p * B = (q + θ ^ 2 * p) * A := by dsimp [p, q, A, B]; linear_combination 2 * ho0
  have hpin : p * signedInner lorentzPPMSign v v = -q * A ^ 2 := by
    rw [show signedInner lorentzPPMSign v v = θ ^ 2 * A ^ 2 - A * B by
      rw [signedInner_lorentzPPMSign, hv0, hv1, hv2]; dsimp [A]; ring]
    linear_combination -A * hpB
  have hsq4 : (d * A) ^ 2 = p ^ 2 := by
    have hd4 : d ^ 4 = (p * q) ^ 2 := by
      rw [show d ^ 4 = (d ^ 2) ^ 2 by ring, Real.sq_sqrt (abs_nonneg _), sq_abs,
        show (deriv f s ^ 2 - deriv g s ^ 2) ^ 2 = (deriv g s ^ 2 - deriv f s ^ 2) ^ 2 by ring,
        ← hpq]
    have h4 : (p ^ 2 - (d * A) ^ 2) * (p ^ 2 + (d * A) ^ 2) = 0 := by
      rw [show (p ^ 2 - (d * A) ^ 2) * (p ^ 2 + (d * A) ^ 2) =
          p ^ 4 * signedInner lorentzPPMSign v v ^ 2 - d ^ 4 * A ^ 4 by
            rw [hunit.signedInner_sq_eq_one]; ring, hd4,
        show p ^ 4 * signedInner lorentzPPMSign v v ^ 2 - (p * q) ^ 2 * A ^ 4 =
          (p * (p * signedInner lorentzPPMSign v v) + (p * q) * A ^ 2) *
            (p * (p * signedInner lorentzPPMSign v v) - (p * q) * A ^ 2) by ring, hpin]; ring
    have hpos : (0 : ℝ) < p ^ 2 + (d * A) ^ 2 := by positivity
    linarith [(mul_eq_zero.mp h4).resolve_right (ne_of_gt hpos)]
  have hres : ∀ σ : ℝ, d * A = σ * p → v = σ • typeIIIGenNormal f g ![s, θ] := fun σ hA ↦ by
    have hA' : A = σ * p / d := eq_div_of_mul_eq hd_ne (by linarith)
    have hB' : B = σ * (q + θ ^ 2 * p) / d :=
      mul_left_cancel₀ hp_ne (by rw [hpB, hA']; field_simp [hd_ne])
    ext i; rcases fin3_cases i with rfl | rfl | rfl <;>
      simp only [Pi.smul_apply, smul_eq_mul, typeIIIGenNormal_def, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    · rw [hv0, hA']; ring
    · rw [hv1, hA', hB']; ring
    · rw [hv2, hA', hB']; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq4 with hA | hA
  · left; simpa using hres 1 (by linarith)
  · right; simpa using hres (-1) (by linarith)

/-- Smoothness (`C^2`) of `typeIIIGenNormal f g` on `paramRect (Set.Ioo a b) J`. -/
theorem contDiffOn_typeIIIGenNormal {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hdet : ∀ s ∈ Set.Ioo a b, deriv g s ^ 2 - deriv f s ^ 2 ≠ 0) (J : Set ℝ) :
    ContDiffOn ℝ 2 (typeIIIGenNormal f g) (paramRect (Set.Ioo a b) J) := by
  have hf1 : ContDiffOn ℝ 2 (deriv f) (Set.Ioo a b) := hf.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hg1 : ContDiffOn ℝ 2 (deriv g) (Set.Ioo a b) := hg.deriv_of_isOpen isOpen_Ioo (by norm_num)
  let φ : ℝ → ℝ := fun s ↦ deriv f s ^ 2 - deriv g s ^ 2
  have hφ_cd : ContDiffOn ℝ 2 φ (Set.Ioo a b) := (hf1.pow 2).sub (hg1.pow 2)
  have hφ_ne : ∀ s ∈ Set.Ioo a b, φ s ≠ 0 := fun s hs h0 ↦ hdet s hs (by dsimp [φ] at h0; linarith)
  let δ : ℝ → ℝ := fun s ↦ Real.sqrt |φ s|
  have hδ_cd : ContDiffOn ℝ 2 δ (Set.Ioo a b) := fun s hs ↦ by
    have hφs := hφ_cd.contDiffAt (isOpen_Ioo.mem_nhds hs)
    rcases lt_or_gt_of_ne (hφ_ne s hs) with hneg | hpos
    · exact ((hφs.neg.sqrt (ne_of_gt (neg_pos.mpr hneg))).congr_of_eventuallyEq
        (by filter_upwards [hφs.continuousAt.preimage_mem_nhds (Iio_mem_nhds hneg)] with t ht
            simp [δ, abs_of_neg ht])).contDiffWithinAt
    · exact ((hφs.sqrt (ne_of_gt hpos)).congr_of_eventuallyEq
        (by filter_upwards [hφs.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hpos)] with t ht
            simp [δ, abs_of_pos ht])).contDiffWithinAt
  have hδ_ne : ∀ s ∈ Set.Ioo a b, δ s ≠ 0 :=
    fun s hs ↦ ne_of_gt (Real.sqrt_pos.mpr (abs_pos.mpr (hφ_ne s hs)))
  let U := paramRect (Set.Ioo a b) J
  have h0 : ContDiffOn ℝ 2 (fun y : Fin 2 → ℝ ↦ y 0) U := (contDiff_apply ℝ _ 0).contDiffOn
  have h1 : ContDiffOn ℝ 2 (fun y : Fin 2 → ℝ ↦ y 1) U := (contDiff_apply ℝ _ 1).contDiffOn
  have hm : Set.MapsTo (fun y : Fin 2 → ℝ ↦ y 0) U (Set.Ioo a b) := fun _ h ↦
    (mem_paramRect_iff.mp h).1
  have hpU := (hg1.sub hf1).comp h0 hm; have hqU := (hf1.add hg1).comp h0 hm
  have hdU := hδ_cd.comp h0 hm
  have hdU_ne : ∀ y ∈ U, δ (y 0) ≠ 0 := fun y hy ↦ hδ_ne (y 0) (mem_paramRect_iff.mp hy).1
  rw [show typeIIIGenNormal f g = fun y ↦ ![y 1 * (deriv g (y 0) - deriv f (y 0)) / δ (y 0),
      ((y 1 ^ 2 - 1) * (deriv g (y 0) - deriv f (y 0)) +
        (deriv f (y 0) + deriv g (y 0))) / (2 * δ (y 0)),
      ((y 1 ^ 2 + 1) * (deriv g (y 0) - deriv f (y 0)) +
        (deriv f (y 0) + deriv g (y 0))) / (2 * δ (y 0))] from rfl]
  refine contDiffOn_pi.mpr fun i ↦ ?_; rcases fin3_cases i with rfl | rfl | rfl
  · exact (h1.mul hpU).div hdU hdU_ne
  · exact ((((h1.pow 2).sub contDiffOn_const).mul hpU).add hqU).div
      (contDiffOn_const.mul hdU) fun y hy ↦ mul_ne_zero two_ne_zero (hdU_ne y hy)
  · exact ((((h1.pow 2).add contDiffOn_const).mul hpU).add hqU).div
      (contDiffOn_const.mul hdU) fun y hy ↦ mul_ne_zero two_ne_zero (hdU_ne y hy)

/-- Slice differentiability of `typeIIIGenNormal f g` at any `y` with `y 0 ∈ (a, b)`. -/
theorem typeIIIGenNormal_differentiableAt_slice {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hdet : ∀ s ∈ Set.Ioo a b, deriv g s ^ 2 - deriv f s ^ 2 ≠ 0)
    {y : Fin 2 → ℝ} (hy : y 0 ∈ Set.Ioo a b) (i : Fin 2) :
    DifferentiableAt ℝ (fun t ↦ typeIIIGenNormal f g (Function.update y i t)) (y i) :=
  differentiableAt_slice_of_contDiffAt (by norm_num)
    ((contDiffOn_typeIIIGenNormal hf hg hdet Set.univ).contDiffAt
      ((isOpen_paramRect isOpen_Ioo isOpen_univ).mem_nhds (mem_paramRect_iff.mpr ⟨hy, trivial⟩))) i

/-- Continuity of `typeIIIGenNormal f g` on `paramRect (Set.Ioo a b) J`. -/
theorem continuousOn_typeIIIGenNormal {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hdet : ∀ s ∈ Set.Ioo a b, deriv g s ^ 2 - deriv f s ^ 2 ≠ 0) (J : Set ℝ) :
    ContinuousOn (typeIIIGenNormal f g) (paramRect (Set.Ioo a b) J) :=
  (contDiffOn_typeIIIGenNormal hf hg hdet J).continuousOn

/-- Any continuous unit normal field `N` on `paramRect (Ioo a b) J` locally agrees up to sign
with `typeIIIGenNormal f g`. -/
theorem typeIIIGenNormal_eventually_eq_or_neg {a b : ℝ} {f g : ℝ → ℝ} {J : Set ℝ}
    (hJ : IsOpen J) (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hh0 : ∀ s ∈ Set.Ioo a b, f s - g s ≠ 0)
    (hdet : ∀ s ∈ Set.Ioo a b, deriv g s ^ 2 - deriv f s ^ 2 ≠ 0)
    {N : (Fin 2 → ℝ) → Fin 3 → ℝ} (hNcont : ContinuousOn N (paramRect (Set.Ioo a b) J))
    (hNunit : ∀ y ∈ paramRect (Set.Ioo a b) J,
      IsUnitNormalAt lorentzPPMSign (typeIIIGenParam f g) N y)
    {y : Fin 2 → ℝ} (hy : y ∈ paramRect (Set.Ioo a b) J) :
    N =ᶠ[nhds y] typeIIIGenNormal f g ∨ N =ᶠ[nhds y] -typeIIIGenNormal f g := by
  have hy' := mem_paramRect_iff.mp hy
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hJ (y 1) hy'.2
  let J₀ := Set.Ioo (y 1 - δ) (y 1 + δ); let B := paramRect (Set.Ioo a b) J₀
  have hB_sub : B ⊆ paramRect (Set.Ioo a b) J := fun z hz ↦ mem_paramRect_iff.mpr
    ⟨(mem_paramRect_iff.mp hz).1,
      hball (by simpa [J₀, Real.ball_eq_Ioo] using (mem_paramRect_iff.mp hz).2)⟩
  have hconv : Convex ℝ B := fun u hu v hv r t hr ht hrt ↦ by
    rw [mem_paramRect_iff] at hu hv ⊢
    exact ⟨(convex_Ioo a b) hu.1 hv.1 hr ht hrt, (convex_Ioo _ _) hu.2 hv.2 hr ht hrt⟩
  have hNg := (continuousOn_typeIIIGenNormal hf hg hdet J).mono hB_sub
  have hor : ∀ z ∈ B, (N - typeIIIGenNormal f g) z = 0 ∨ (N + typeIIIGenNormal f g) z = 0 := by
    intro z hz; have hz' := mem_paramRect_iff.mp hz
    have hzeq := typeIIIGenNormal_eq_or_neg hf hg hz'.1 (hh0 (z 0) hz'.1) (hdet (z 0) hz'.1)
      (z 1) (by rw [← fin2_eq_cons z]; exact hNunit z (hB_sub hz))
    rw [← fin2_eq_cons z] at hzeq; rcases hzeq with h1 | h1 <;> [left; right] <;> simp [h1]
  have hdisj : ∀ z ∈ B, (N - typeIIIGenNormal f g) z = 0 → (N + typeIIIGenNormal f g) z ≠ 0 := by
    intro z hz hsub hadd; have hz' := mem_paramRect_iff.mp hz
    have hNg0 : typeIIIGenNormal f g z = 0 := by
      have hNz : N z = typeIIIGenNormal f g z := sub_eq_zero.mp hsub
      ext k; have hk := congrFun hadd k
      simp only [Pi.add_apply, Pi.zero_apply, hNz] at hk ⊢; linarith
    have hsq1 := typeIIIGenNormal_signedInner_self_sq (hdet (z 0) hz'.1) (z 1)
    rw [← fin2_eq_cons z, hNg0, signedInner_zero_left] at hsq1; norm_num at hsq1
  have hnh := (isOpen_paramRect isOpen_Ioo isOpen_Ioo).mem_nhds
    (mem_paramRect_iff.mpr ⟨hy'.1, by simp [J₀, hδ]⟩ : y ∈ B)
  rcases or_forall_eq_zero_of_isPreconnected hconv.isPreconnected ((hNcont.mono hB_sub).sub hNg)
      ((hNcont.mono hB_sub).add hNg) hor hdisj with h0 | h0
  · left; filter_upwards [hnh] with z hz; exact sub_eq_zero.mp (h0 z hz)
  · right; filter_upwards [hnh] with z hz; exact eq_neg_of_add_eq_zero_left (h0 z hz)

/-- On `paramRect (Ioo a b) J`, any continuous unit normal `N` has the same `thirdFundForm` as
`typeIIIGenNormal f g` in a neighborhood of each point `y`. -/
theorem thirdFundForm_typeIIIGen_nhds {a b : ℝ} {f g : ℝ → ℝ} {J : Set ℝ}
    (hJ : IsOpen J) (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hh0 : ∀ s ∈ Set.Ioo a b, f s - g s ≠ 0)
    (hdet : ∀ s ∈ Set.Ioo a b, deriv g s ^ 2 - deriv f s ^ 2 ≠ 0)
    {N : (Fin 2 → ℝ) → Fin 3 → ℝ} (hNcont : ContinuousOn N (paramRect (Set.Ioo a b) J))
    (hNunit : ∀ y ∈ paramRect (Set.Ioo a b) J,
      IsUnitNormalAt lorentzPPMSign (typeIIIGenParam f g) N y)
    {y : Fin 2 → ℝ} (hy : y ∈ paramRect (Set.Ioo a b) J) :
    thirdFundForm lorentzPPMSign N =ᶠ[nhds y]
      thirdFundForm lorentzPPMSign (typeIIIGenNormal f g) := by
  rcases typeIIIGenNormal_eventually_eq_or_neg hJ hf hg hh0 hdet hNcont hNunit hy with h | h
  · filter_upwards [h.eventually_nhds] with z hz; exact thirdFundForm_congr_of_nhds hz
  · filter_upwards [h.eventually_nhds] with z hz
    rw [thirdFundForm_congr_of_nhds hz, thirdFundForm_neg]

/-- Equivalence of `IsNonParabolicOn` for an arbitrary unit normal `N` and for
`typeIIIGenNormal f g`. -/
theorem isNonParabolicOn_typeIIIGenNormal_iff {a b : ℝ} {f g : ℝ → ℝ} {J : Set ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hh0 : ∀ s ∈ Set.Ioo a b, f s - g s ≠ 0)
    (hdet : ∀ s ∈ Set.Ioo a b, deriv g s ^ 2 - deriv f s ^ 2 ≠ 0)
    {N : (Fin 2 → ℝ) → Fin 3 → ℝ}
    (hNunit : ∀ y ∈ paramRect (Set.Ioo a b) J,
      IsUnitNormalAt lorentzPPMSign (typeIIIGenParam f g) N y) :
    IsNonParabolicOn lorentzPPMSign (typeIIIGenParam f g) N (paramRect (Set.Ioo a b) J) ↔
      IsNonParabolicOn lorentzPPMSign (typeIIIGenParam f g) (typeIIIGenNormal f g)
        (paramRect (Set.Ioo a b) J) := by
  have hK : ∀ y ∈ paramRect (Set.Ioo a b) J,
      gaussCurv lorentzPPMSign (typeIIIGenParam f g) N y =
        gaussCurv lorentzPPMSign (typeIIIGenParam f g) (typeIIIGenNormal f g) y := fun y hy ↦ by
    have hy' := mem_paramRect_iff.mp hy
    have hpt := typeIIIGenNormal_eq_or_neg hf hg hy'.1 (hh0 (y 0) hy'.1) (hdet (y 0) hy'.1) (y 1)
      (by rw [← fin2_eq_cons y]; exact hNunit y hy)
    rw [← fin2_eq_cons y] at hpt; rcases hpt with hpos | hneg
    · simp only [gaussCurv_def, secondFundForm_def, hpos]
    · have h2 : secondFundForm lorentzPPMSign (typeIIIGenParam f g) N y =
          -secondFundForm lorentzPPMSign (typeIIIGenParam f g) (typeIIIGenNormal f g) y := by
        ext i j; simp [secondFundForm_apply, hneg]
      simp only [gaussCurv_def, hneg, h2, Matrix.det_neg, Fintype.card_fin,
        signedInner_neg_left, signedInner_neg_right, neg_neg]; norm_num
  simp only [isNonParabolicOn_iff]
  refine ⟨fun hnp y hy ↦ ⟨(hnp y hy).1, ?_, by rw [← hK y hy]; exact (hnp y hy).2.2⟩,
    fun hnp y hy ↦ ⟨(hnp y hy).1, hNunit y hy, by rw [hK y hy]; exact (hnp y hy).2.2⟩⟩
  rw [fin2_eq_cons y]
  exact typeIIIGenParam_isUnitNormalAt hf hg (mem_paramRect_iff.mp hy).1
    (hdet (y 0) (mem_paramRect_iff.mp hy).1) (y 1)

/-! ### 3. Global Reparametrization `(u, v, k)` and Normal Transfer -/

/-- Reparametrization coordinate `u(s) = (g(s) - f(s)) / 2`. -/
noncomputable def typeIIIGenReparamU (f g : ℝ → ℝ) (s : ℝ) : ℝ := (g s - f s) / 2

theorem typeIIIGenReparamU_def (f g : ℝ → ℝ) (s : ℝ) :
    typeIIIGenReparamU f g s = (g s - f s) / 2 := by rfl

/-- Local/global inverse `v = u⁻¹` on `(a, b)`. -/
noncomputable def typeIIIGenReparamV (f g : ℝ → ℝ) (a b : ℝ) : ℝ → ℝ :=
  Function.invFunOn (typeIIIGenReparamU f g) (Set.Ioo a b)

theorem typeIIIGenReparamV_def (f g : ℝ → ℝ) (a b : ℝ) :
    typeIIIGenReparamV f g a b = Function.invFunOn (typeIIIGenReparamU f g) (Set.Ioo a b) := by rfl

/-- Reduced profile function `k(r) = (f(v(r)) + g(v(r))) / 2`. -/
noncomputable def typeIIIGenReparamK (f g : ℝ → ℝ) (a b : ℝ) (r : ℝ) : ℝ :=
  let v := typeIIIGenReparamV f g a b r; (f v + g v) / 2

theorem typeIIIGenReparamK_def (f g : ℝ → ℝ) (a b : ℝ) (r : ℝ) :
    typeIIIGenReparamK f g a b r =
      let v := typeIIIGenReparamV f g a b r; (f v + g v) / 2 := by rfl

/-- `C^3` regularity of `typeIIIGenReparamU f g` on `(a, b)`. -/
theorem typeIIIGenReparamU_contDiffOn {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b)) :
    ContDiffOn ℝ 3 (typeIIIGenReparamU f g) (Set.Ioo a b) := (hg.sub hf).div_const 2

/-- Derivative of `typeIIIGenReparamU f g` at `s ∈ (a, b)`. -/
theorem typeIIIGenReparamU_hasDerivAt {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    {s : ℝ} (hs : s ∈ Set.Ioo a b) :
    HasDerivAt (typeIIIGenReparamU f g) ((deriv g s - deriv f s) / 2) s :=
  (((hg.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by norm_num)).hasDerivAt.sub
    ((hf.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by norm_num)).hasDerivAt).div_const
      2

/-- Value of `deriv (typeIIIGenReparamU f g) s` for `s ∈ (a, b)`. -/
theorem typeIIIGenReparamU_deriv {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    {s : ℝ} (hs : s ∈ Set.Ioo a b) :
    deriv (typeIIIGenReparamU f g) s = (deriv g s - deriv f s) / 2 :=
  (typeIIIGenReparamU_hasDerivAt hf hg hs).deriv

/-- `C^2` regularity of `deriv (typeIIIGenReparamU f g)` on `(a, b)`. -/
theorem typeIIIGenReparamU_deriv_contDiffOn {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b)) :
    ContDiffOn ℝ 2 (deriv (typeIIIGenReparamU f g)) (Set.Ioo a b) :=
  (typeIIIGenReparamU_contDiffOn hf hg).deriv_of_isOpen isOpen_Ioo (by norm_num)

/-- Monotonicity sign and global injectivity of `typeIIIGenReparamU f g` on `(a, b)`. -/
theorem typeIIIGenReparamU_injOn {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hp : ∀ s ∈ Set.Ioo a b, deriv g s - deriv f s ≠ 0) :
    ((∀ s ∈ Set.Ioo a b, 0 < deriv (typeIIIGenReparamU f g) s) ∨
      (∀ s ∈ Set.Ioo a b, deriv (typeIIIGenReparamU f g) s < 0)) ∧
      Set.InjOn (typeIIIGenReparamU f g) (Set.Ioo a b) := by
  have hu_cont := (typeIIIGenReparamU_contDiffOn hf hg).continuousOn
  have hsign := const_sign_of_continuousOn_ne_zero (typeIIIGenReparamU_deriv_contDiffOn hf
    hg).continuousOn fun s hs ↦ by
      rw [typeIIIGenReparamU_deriv hf hg hs]; exact div_ne_zero (hp s hs) two_ne_zero
  refine ⟨hsign, ?_⟩; rcases hsign with hpos | hneg
  · exact (strictMonoOn_of_deriv_pos (convex_Ioo a b) hu_cont
      fun x hx ↦ hpos x (interior_subset hx)).injOn
  · exact (strictAntiOn_of_deriv_neg (convex_Ioo a b) hu_cont
      fun x hx ↦ hneg x (interior_subset hx)).injOn

/-- Left-inverse identity `v (u s) = s` on `(a, b)`. -/
theorem typeIIIGenReparamV_comp_U {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hp : ∀ s ∈ Set.Ioo a b, deriv g s - deriv f s ≠ 0) {s : ℝ} (hs : s ∈ Set.Ioo a b) :
    typeIIIGenReparamV f g a b (typeIIIGenReparamU f g s) = s :=
  (typeIIIGenReparamU_injOn hf hg hp).2.leftInvOn_invFunOn hs

/-- Profile identity `k (u s) = (f s + g s) / 2` on `(a, b)`. -/
theorem typeIIIGenReparamK_comp_U {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hp : ∀ s ∈ Set.Ioo a b, deriv g s - deriv f s ≠ 0) {s : ℝ} (hs : s ∈ Set.Ioo a b) :
    typeIIIGenReparamK f g a b (typeIIIGenReparamU f g s) = (f s + g s) / 2 := by
  rw [typeIIIGenReparamK_def, typeIIIGenReparamV_comp_U hf hg hp hs]

/-- Pointwise parametrization reduction `swapCoordEquiv (typeIIIGenParam f g ![s, θ]) =
typeIIIParam k ![u s, θ]`. -/
theorem swapCoordEquiv_typeIIIGenParam_eq_typeIIIParam {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hp : ∀ s ∈ Set.Ioo a b, deriv g s - deriv f s ≠ 0) {s : ℝ} (hs : s ∈ Set.Ioo a b) (θ : ℝ) :
    swapCoordEquiv (typeIIIGenParam f g ![s, θ]) =
      typeIIIParam (typeIIIGenReparamK f g a b) ![typeIIIGenReparamU f g s, θ] := by
  ext i; rw [swapCoordEquiv_typeIIIGenParam, typeIIIGenPermParam_def, typeIIIParam_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [typeIIIGenReparamK_comp_U hf hg hp hs, typeIIIGenReparamU_def]
  rcases fin3_cases i with rfl | rfl | rfl <;> simp <;> ring

/-- Local `C^3` regularity and derivative formulas for `v` and `k` at `u s`. -/
theorem typeIIIGenReparam_contDiffAt {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hp : ∀ t ∈ Set.Ioo a b, deriv g t - deriv f t ≠ 0) {s : ℝ} (hs : s ∈ Set.Ioo a b) :
    ContDiffAt ℝ 3 (typeIIIGenReparamV f g a b) (typeIIIGenReparamU f g s) ∧
      HasDerivAt (typeIIIGenReparamV f g a b) (1 / deriv (typeIIIGenReparamU f g) s)
        (typeIIIGenReparamU f g s) ∧
      ContDiffAt ℝ 3 (typeIIIGenReparamK f g a b) (typeIIIGenReparamU f g s) ∧
      HasDerivAt (typeIIIGenReparamK f g a b)
        ((deriv f s + deriv g s) / (deriv g s - deriv f s)) (typeIIIGenReparamU f g s) := by
  let u := typeIIIGenReparamU f g; let v := typeIIIGenReparamV f g a b
  have hu_cd := (typeIIIGenReparamU_contDiffOn hf hg).contDiffAt (isOpen_Ioo.mem_nhds hs)
  have hdu : deriv u s = (deriv g s - deriv f s) / 2 := typeIIIGenReparamU_deriv hf hg hs
  have hu_d : HasDerivAt u (deriv u s) s := by
    rw [hdu]; exact typeIIIGenReparamU_hasDerivAt hf hg hs
  have hu'0 : deriv u s ≠ 0 := by rw [hdu]; exact div_ne_zero (hp s hs) two_ne_zero
  have hn : (3 : WithTop ℕ∞) ≠ 0 := by norm_num
  have hfd : HasFDerivAt u
      (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv u s) hu'0) : ℝ →L[ℝ] ℝ) s :=
    hu_d.hasFDerivAt_equiv hu'0
  have hv_left : ∀ᶠ t in nhds s, v (u t) = t := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht; exact typeIIIGenReparamV_comp_U hf hg hp ht
  have hv_cd : ContDiffAt ℝ 3 v (u s) := (hu_cd.to_localInverse hfd hn).congr_of_eventuallyEq
    ((hu_cd.hasStrictFDerivAt hfd hn).localInverse_unique hv_left)
  have hv_d : HasDerivAt v (1 / deriv u s) (u s) := by
    have hsd : HasStrictDerivAt u (deriv u s) s := by
      simpa using (hu_cd.hasStrictFDerivAt hu_d.hasFDerivAt hn).hasStrictDerivAt
    simpa [one_div] using (hsd.to_local_left_inverse hu'0 hv_left).hasDerivAt
  have hvs : v (u s) = s := typeIIIGenReparamV_comp_U hf hg hp hs
  have hk_eq : typeIIIGenReparamK f g a b = fun r ↦ (f (v r) + g (v r)) / 2 :=
    funext fun r ↦ typeIIIGenReparamK_def f g a b r
  have hk_cd : ContDiffAt ℝ 3 (typeIIIGenReparamK f g a b) (u s) := by
    rw [hk_eq]
    exact (((hf.contDiffAt (isOpen_Ioo.mem_nhds (hvs.symm ▸ hs))).comp _ hv_cd).add
      ((hg.contDiffAt (isOpen_Ioo.mem_nhds (hvs.symm ▸ hs))).comp _ hv_cd)).div_const 2
  have hk_d : HasDerivAt (typeIIIGenReparamK f g a b)
      ((deriv f s + deriv g s) / (deriv g s - deriv f s)) (u s) := by
    have hf_d : HasDerivAt f (deriv f s) (v (u s)) := by
      rw [hvs]; exact ((hf.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt hn).hasDerivAt
    have hg_d : HasDerivAt g (deriv g s) (v (u s)) := by
      rw [hvs]; exact ((hg.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt hn).hasDerivAt
    rw [hk_eq]
    convert ((hf_d.comp (u s) hv_d).fun_add (hg_d.comp (u s) hv_d)).div_const 2 using 1
    · rfl
    · rw [hdu]; have hp0 := hp s hs; field_simp [hp0]
  exact ⟨hv_cd, hv_d, hk_cd, hk_d⟩

/-- Local `C^3` regularity of `typeIIIGenReparamK f g a b` at `u s`. -/
theorem typeIIIGenReparamK_contDiffAt {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hp : ∀ t ∈ Set.Ioo a b, deriv g t - deriv f t ≠ 0) {s : ℝ} (hs : s ∈ Set.Ioo a b) :
    ContDiffAt ℝ 3 (typeIIIGenReparamK f g a b) (typeIIIGenReparamU f g s) :=
  (typeIIIGenReparam_contDiffAt hf hg hp hs).2.2.1

/-- First derivative of `typeIIIGenReparamK f g a b` at `u s`. -/
theorem typeIIIGenReparamK_hasDerivAt {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hp : ∀ t ∈ Set.Ioo a b, deriv g t - deriv f t ≠ 0) {s : ℝ} (hs : s ∈ Set.Ioo a b) :
    HasDerivAt (typeIIIGenReparamK f g a b)
      ((deriv f s + deriv g s) / (deriv g s - deriv f s)) (typeIIIGenReparamU f g s) :=
  (typeIIIGenReparam_contDiffAt hf hg hp hs).2.2.2

/-- Image of a compactly contained open subinterval `(a', b') ⊆ (a, b)` under `u`, `C^3`
regularity of `k`, and inverse identities on `(c', d')`. -/
theorem typeIIIGenReparam_image_Ioo {a b a' b' : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hp : ∀ t ∈ Set.Ioo a b, deriv g t - deriv f t ≠ 0)
    (haa' : a < a') (ha'b' : a' < b') (hb'b : b' < b) :
    let u := typeIIIGenReparamU f g
    let c' := min (u a') (u b'); let d' := max (u a') (u b')
    c' < d' ∧ u '' Set.Ioo a' b' = Set.Ioo c' d' ∧
      ContDiffOn ℝ 3 (typeIIIGenReparamK f g a b) (Set.Ioo c' d') ∧
      ∀ r ∈ Set.Ioo c' d', typeIIIGenReparamV f g a b r ∈ Set.Ioo a' b' ∧
        u (typeIIIGenReparamV f g a b r) = r := by
  intro u c' d'
  have ha' : a' ∈ Set.Ioo a b := ⟨haa', lt_trans ha'b' hb'b⟩
  have hb' : b' ∈ Set.Ioo a b := ⟨lt_trans haa' ha'b', hb'b⟩
  have hsub : Set.Icc a' b' ⊆ Set.Ioo a b :=
    fun t ht ↦ ⟨lt_of_lt_of_le haa' ht.1, lt_of_le_of_lt ht.2 hb'b⟩
  have hsubo : Set.Ioo a' b' ⊆ Set.Ioo a b := Set.Ioo_subset_Icc_self.trans hsub
  have hu_cd := typeIIIGenReparamU_contDiffOn hf hg
  have hu_cont : ContinuousOn u (Set.Icc a' b') := hu_cd.continuousOn.mono hsub
  obtain ⟨hsign, _⟩ := typeIIIGenReparamU_injOn hf hg hp
  have him : c' < d' ∧ u '' Set.Ioo a' b' = Set.Ioo c' d' := by
    rcases hsign with hpos | hneg
    · have hm := strictMonoOn_of_deriv_pos (convex_Ioo a b) hu_cd.continuousOn
        fun x hx ↦ hpos x (interior_subset hx)
      have hlt := hm ha' hb' ha'b'
      rw [show c' = u a' from min_eq_left (le_of_lt hlt),
        show d' = u b' from max_eq_right (le_of_lt hlt)]
      exact ⟨hlt, Set.Subset.antisymm (fun _ ⟨_, ht, h⟩ ↦ h ▸ ⟨hm ha' (hsubo ht) ht.1,
        hm (hsubo ht) hb' ht.2⟩) (intermediate_value_Ioo (le_of_lt ha'b') hu_cont)⟩
    · have ha := strictAntiOn_of_deriv_neg (convex_Ioo a b) hu_cd.continuousOn
        fun x hx ↦ hneg x (interior_subset hx)
      have hlt := ha ha' hb' ha'b'
      rw [show c' = u b' from min_eq_right (le_of_lt hlt),
        show d' = u a' from max_eq_left (le_of_lt hlt)]
      exact ⟨hlt, Set.Subset.antisymm (fun _ ⟨_, ht, h⟩ ↦ h ▸ ⟨ha (hsubo ht) hb' ht.2,
        ha ha' (hsubo ht) ht.1⟩) (intermediate_value_Ioo' (le_of_lt ha'b') hu_cont)⟩
  refine ⟨him.1, him.2, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · rw [← him.2] at hr; rcases hr with ⟨s, hs, rfl⟩
    exact (typeIIIGenReparamK_contDiffAt hf hg hp (hsubo hs)).contDiffWithinAt
  · rw [← him.2] at hr; rcases hr with ⟨s, hs, rfl⟩
    rw [typeIIIGenReparamV_comp_U hf hg hp (hsubo hs)]; exact ⟨hs, rfl⟩

/-- `C^3` regularity of `typeIIIGenReparamV f g a b` on the image interval `(c', d')`. -/
theorem typeIIIGenReparamV_contDiffOn {a b a' b' : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hp : ∀ t ∈ Set.Ioo a b, deriv g t - deriv f t ≠ 0)
    (haa' : a < a') (ha'b' : a' < b') (hb'b : b' < b) :
    let u := typeIIIGenReparamU f g
    ContDiffOn ℝ 3 (typeIIIGenReparamV f g a b)
      (Set.Ioo (min (u a') (u b')) (max (u a') (u b'))) := fun r hr ↦ by
  have him := typeIIIGenReparam_image_Ioo hf hg hp haa' ha'b' hb'b
  rcases (by rw [him.2.1]; exact hr : r ∈ typeIIIGenReparamU f g '' Set.Ioo a' b') with
    ⟨s, hs, rfl⟩
  exact (typeIIIGenReparam_contDiffAt hf hg hp
    ⟨lt_trans haa' hs.1, lt_trans hs.2 hb'b⟩).1.contDiffWithinAt

/-- Derivative of `typeIIIGenReparamV f g a b` at any `r` in the image interval `(c', d')`. -/
theorem typeIIIGenReparamV_hasDerivAt {a b a' b' : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hp : ∀ t ∈ Set.Ioo a b, deriv g t - deriv f t ≠ 0)
    (haa' : a < a') (ha'b' : a' < b') (hb'b : b' < b)
    {r : ℝ} (hr : r ∈ Set.Ioo (min (typeIIIGenReparamU f g a') (typeIIIGenReparamU f g b'))
      (max (typeIIIGenReparamU f g a') (typeIIIGenReparamU f g b'))) :
    HasDerivAt (typeIIIGenReparamV f g a b)
      (1 / deriv (typeIIIGenReparamU f g) (typeIIIGenReparamV f g a b r)) r := by
  have him := typeIIIGenReparam_image_Ioo hf hg hp haa' ha'b' hb'b
  rcases (by rw [him.2.1]; exact hr : r ∈ typeIIIGenReparamU f g '' Set.Ioo a' b') with
    ⟨s, hs, rfl⟩
  have hs_ab : s ∈ Set.Ioo a b := ⟨lt_trans haa' hs.1, lt_trans hs.2 hb'b⟩
  rw [typeIIIGenReparamV_comp_U hf hg hp hs_ab]
  exact (typeIIIGenReparam_contDiffAt hf hg hp hs_ab).2.1

/-- Under `f - g ≠ 0` and `f' + g' ≠ 0`, both `r` and `deriv k r` are nonzero on `(c', d')`. -/
theorem typeIIIGenReparam_image_Ioo_ne_zero {a b a' b' : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hh0 : ∀ t ∈ Set.Ioo a b, f t - g t ≠ 0)
    (hp : ∀ t ∈ Set.Ioo a b, deriv g t - deriv f t ≠ 0)
    (hq : ∀ t ∈ Set.Ioo a b, deriv f t + deriv g t ≠ 0)
    (haa' : a < a') (ha'b' : a' < b') (hb'b : b' < b) :
    let u := typeIIIGenReparamU f g
    ∀ r ∈ Set.Ioo (min (u a') (u b')) (max (u a') (u b')),
      r ≠ 0 ∧ deriv (typeIIIGenReparamK f g a b) r ≠ 0 := by
  intro u r hr; have him := typeIIIGenReparam_image_Ioo hf hg hp haa' ha'b' hb'b
  rcases (by rw [him.2.1]; exact hr : r ∈ u '' Set.Ioo a' b') with ⟨s, hs, rfl⟩
  have hs_ab : s ∈ Set.Ioo a b := ⟨lt_trans haa' hs.1, lt_trans hs.2 hb'b⟩
  refine ⟨?_, ?_⟩
  · rw [show u s = -(f s - g s) / 2 by dsimp [u]; rw [typeIIIGenReparamU_def]; ring]
    exact div_ne_zero (neg_ne_zero.mpr (hh0 s hs_ab)) two_ne_zero
  · rw [(typeIIIGenReparamK_hasDerivAt hf hg hp hs_ab).deriv]
    exact div_ne_zero (hq s hs_ab) (hp s hs_ab)

/-- Pointwise transfer of the canonical unit normal under `swapCoordEquiv` with a globally
constant sign `σN ∈ {1, -1}` on `(a, b)`. -/
theorem swapCoordEquiv_typeIIIGenNormal_eq_typeIIINormal {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hp : ∀ t ∈ Set.Ioo a b, deriv g t - deriv f t ≠ 0)
    {s : ℝ} (hs : s ∈ Set.Ioo a b) (θ : ℝ) :
    let σN : ℝ := if 0 < deriv g ((a + b) / 2) - deriv f ((a + b) / 2) then 1 else -1
    swapCoordEquiv (typeIIIGenNormal f g ![s, θ]) =
      σN • typeIIINormal (typeIIIGenReparamK f g a b) ![typeIIIGenReparamU f g s, θ] := by
  intro σN
  have hf1 : ContDiffOn ℝ 2 (deriv f) (Set.Ioo a b) := hf.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hg1 : ContDiffOn ℝ 2 (deriv g) (Set.Ioo a b) := hg.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hmid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩
  have hsign := const_sign_of_continuousOn_ne_zero (hg1.sub hf1).continuousOn hp
  let p := deriv g s - deriv f s; let q := deriv f s + deriv g s
  let d := Real.sqrt |deriv f s ^ 2 - deriv g s ^ 2|
  have hσ_cases : σN = 1 ∨ σN = -1 := by dsimp [σN]; split_ifs <;> simp
  have hσp : σN * p = |p| := by
    dsimp only [σN]; rcases hsign with hpos | hneg
    · rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn (hpos _ hmid)), one_mul,
        abs_of_pos (hpos s hs)]
    · rw [ite_eq_right_iff.mpr fun hp' ↦ False.elim (lt_asymm (hneg _ hmid) hp'), neg_one_mul,
        abs_of_neg (hneg s hs)]
  have hdk : deriv (typeIIIGenReparamK f g a b) (typeIIIGenReparamU f g s) = q / p :=
    (typeIIIGenReparamK_hasDerivAt hf hg hp hs).deriv
  have hLHS : swapCoordEquiv (typeIIIGenNormal f g ![s, θ]) =
      ![((θ ^ 2 + 1) * p + q) / (2 * d), ((θ ^ 2 - 1) * p + q) / (2 * d), θ * p / d] := by
    rw [swapCoordEquiv_apply, typeIIIGenNormal_def]
    ext i; rcases fin3_cases i with rfl | rfl | rfl <;> simp <;> ring
  by_cases hq0 : q = 0
  · have hd0 : d = 0 := by
      dsimp [d]; rw [show deriv f s ^ 2 - deriv g s ^ 2 = -(p * q) by dsimp [p, q]; ring,
        hq0, mul_zero, neg_zero, abs_zero, Real.sqrt_zero]
    have hnot : ¬ 0 < deriv (typeIIIGenReparamK f g a b)
        ((![typeIIIGenReparamU f g s, θ] : Fin 2 → ℝ) 0) := by
      simp only [Matrix.cons_val_zero]; rw [hdk, hq0, zero_div]; exact lt_irrefl 0
    rw [hLHS, typeIIINormal_def, ite_eq_right_iff.mpr fun hp' ↦ False.elim (hnot hp'),
      typeIIITimelikeNormal_def]
    simp only [Matrix.cons_val_zero]; rw [hdk, hq0, zero_div, neg_zero, Real.sqrt_zero, hd0]
    ext i; rcases fin3_cases i with rfl | rfl | rfl <;> simp
  · have hd_eq : d = Real.sqrt |p| * Real.sqrt |q| := by
      dsimp [d]; rw [show deriv f s ^ 2 - deriv g s ^ 2 = -(p * q) by dsimp [p, q]; ring,
        abs_neg, abs_mul, Real.sqrt_mul (abs_nonneg p)]
    have hsp_ne : Real.sqrt |p| ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (abs_pos.mpr (hp s hs)))
    have hsq_ne : Real.sqrt |q| ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (abs_pos.mpr hq0))
    have halg : ∀ τ : ℝ, (τ = 1 ∨ τ = -1) → |q| / |p| = τ * (q / p) →
        typeIIINormal (typeIIIGenReparamK f g a b) ![typeIIIGenReparamU f g s, θ] =
          ![(θ ^ 2 + 1) / (2 * (Real.sqrt |q| / Real.sqrt |p|)) +
              τ * (Real.sqrt |q| / Real.sqrt |p|) / 2,
            (θ ^ 2 - 1) / (2 * (Real.sqrt |q| / Real.sqrt |p|)) +
              τ * (Real.sqrt |q| / Real.sqrt |p|) / 2,
            θ / (Real.sqrt |q| / Real.sqrt |p|)] →
        swapCoordEquiv (typeIIIGenNormal f g ![s, θ]) =
          σN • typeIIINormal (typeIIIGenReparamK f g a b) ![typeIIIGenReparamU f g s, θ] := by
      intro τ hτ hqp hRHS
      have hσq : |q| = τ * σN * q := mul_right_cancel₀ (hp s hs) (by
        calc |q| * p = (|q| / |p|) * |p| * p := by
              rw [div_mul_cancel₀ _ (abs_ne_zero.mpr (hp s hs))]
          _ = τ * (q / p) * (σN * p) * p := by rw [hqp, hσp]
          _ = (τ * σN * q) * p := by field_simp [hp s hs])
      rw [hLHS, hRHS, hd_eq]; ext i; rcases fin3_cases i with rfl | rfl | rfl <;>
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
        · field_simp [hsp_ne, hsq_ne]
          rw [Real.sq_sqrt (abs_nonneg p)]; try rw [Real.sq_sqrt (abs_nonneg q)]
          rw [← hσp]; try rw [hσq]
          rcases hσ_cases with h1 | h1 <;> rcases hτ with h2 | h2 <;> simp [h1, h2] <;> ring
    rcases lt_or_gt_of_ne (div_ne_zero hq0 (hp s hs)) with hn | hp'
    · refine halg (-1) (Or.inr rfl) (by rw [← abs_div, abs_of_neg hn, neg_one_mul]) ?_
      have hklt : deriv (typeIIIGenReparamK f g a b)
          ((![typeIIIGenReparamU f g s, θ] : Fin 2 → ℝ) 0) < 0 := by
        simp only [Matrix.cons_val_zero]; rwa [hdk]
      rw [typeIIINormal_eq_timelike hklt, typeIIITimelikeNormal_def]
      simp only [Matrix.cons_val_zero]
      rw [hdk, ← abs_of_neg hn, abs_div, Real.sqrt_div (abs_nonneg q)]
      ext i; rcases fin3_cases i with rfl | rfl | rfl <;> simp [p, q] <;> ring
    · refine halg 1 (Or.inl rfl) (by rw [← abs_div, abs_of_pos hp', one_mul]) ?_
      have hkgt : 0 < deriv (typeIIIGenReparamK f g a b)
          ((![typeIIIGenReparamU f g s, θ] : Fin 2 → ℝ) 0) := by
        simp only [Matrix.cons_val_zero]; rwa [hdk]
      rw [typeIIINormal_eq_spacelike hkgt, typeIIISpacelikeNormal_def]
      simp only [Matrix.cons_val_zero]
      rw [hdk, ← abs_of_pos hp', abs_div, Real.sqrt_div (abs_nonneg q)]
      ext i; rcases fin3_cases i with rfl | rfl | rfl <;> simp [p, q]

end Papers.arxiv_2208_12578
