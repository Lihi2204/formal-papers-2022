module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Blas, M. Cerna Maguiña, L. F. dos
   Santos, "Modified AKNS model, Riccati-type pseudo-potential approach and infinite towers of
   quasi-conservation laws", arXiv:2203.14745 (v1), https://arxiv.org/abs/2203.14745, DOI:
   https://doi.org/10.1142/S0217979222500709. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.ConservationLaw
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Core Definitions and Spacetime Calculus for the Modified AKNS System

This module establishes the foundational definitions, partial-derivative calculus, Riccati-type
pseudo-potential systems, dual Riccati systems, shifted parity / delayed time-reversal symmetries,
and modified nonlinear Schrödinger (MNLS) reductions for `arXiv:2203.14745v1`
(*Modified AKNS model, Riccati-type pseudo-potential approach and infinite towers of
quasi-conservation laws* by H. Blas, M. Cerna Maguiña, and L. F. dos Santos).

## Main declarations

* `Papers.arxiv_2203_14745.partialX`, `Papers.arxiv_2203_14745.partialT`: spatial and temporal
  partial derivatives on `ℝ × ℝ → ℂ` with Schwarz commutativity and `ContDiff` preservation.
* `Papers.arxiv_2203_14745.IsMaknsSolution`, `Papers.arxiv_2203_14745.IsMnlsSolution`:
  classical PDE predicates for the modified `sl(2)` AKNS system and modified NLS model.
* `Papers.arxiv_2203_14745.IsRiccatiSystem`, `Papers.arxiv_2203_14745.IsAuxiliaryRS`,
  `Papers.arxiv_2203_14745.IsDualRiccatiSystem`: Riccati pseudo-potential and dual systems.
* `Papers.arxiv_2203_14745.shiftedParity`, `Papers.arxiv_2203_14745.IsParityEven`,
  `Papers.arxiv_2203_14745.IsParityOdd`, `Papers.arxiv_2203_14745.IsParityConjugatePair`:
  shifted parity and delayed time-reversal transformations.

## Source correspondence

* Section 1 (`sec:riccati`): Riccati system (`ricc1`–`A33`), auxiliary equations (`ricc1r`–`Xanom`),
  MAKNS equations (`mnls11`–`mnls22`), MNLS reduction (`nlspsi`–`potder`), and shifted parity
  (`par1`–`Xtr`).
* Section 2 (`sec:dual1`): Dual Riccati system (`ricc1d`–`A33d`).

## Formalization Notes

None in the core definitions; downstream modules document and repair minor coefficient and sign
discrepancies in higher-order identities and linear-system compatibility formulas.
-/

public section

namespace Papers.arxiv_2203_14745

open Complex

/-! ### Spacetime Partial Derivatives on `ℝ × ℝ → ℂ` -/

/-- Spatial partial derivative `∂ₓ f (x, t)` of a complex-valued field `f : ℝ × ℝ → ℂ`. -/
noncomputable def partialX (f : ℝ × ℝ → ℂ) : ℝ × ℝ → ℂ :=
  fun p ↦ deriv (fun y ↦ f (y, p.2)) p.1

/-- Temporal partial derivative `∂ₜ f (x, t)` of a complex-valued field `f : ℝ × ℝ → ℂ`. -/
noncomputable def partialT (f : ℝ × ℝ → ℂ) : ℝ × ℝ → ℂ :=
  fun p ↦ deriv (fun s ↦ f (p.1, s)) p.2

/-- Definition unfolding lemma for `partialX`. -/
theorem partialX_def (f : ℝ × ℝ → ℂ) :
    partialX f = fun p ↦ deriv (fun y ↦ f (y, p.2)) p.1 :=
  (rfl)

/-- Pointwise evaluation of `partialX`. -/
@[simp]
theorem partialX_apply (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    partialX f p = deriv (fun y ↦ f (y, p.2)) p.1 :=
  (rfl)

/-- Definition unfolding lemma for `partialT`. -/
theorem partialT_def (f : ℝ × ℝ → ℂ) :
    partialT f = fun p ↦ deriv (fun s ↦ f (p.1, s)) p.2 :=
  (rfl)

/-- Pointwise evaluation of `partialT`. -/
@[simp]
theorem partialT_apply (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    partialT f p = deriv (fun s ↦ f (p.1, s)) p.2 :=
  (rfl)

/-- Spatial derivative of a constant field vanishes. -/
theorem partialX_const (c : ℂ) (p : ℝ × ℝ) : partialX (fun _ ↦ c) p = 0 := by
  simp [partialX_apply]

/-- Temporal derivative of a constant field vanishes. -/
theorem partialT_const (c : ℂ) (p : ℝ × ℝ) : partialT (fun _ ↦ c) p = 0 := by
  simp [partialT_apply]

/-- Expresses `partialX f p` as the Fréchet derivative along `(1, 0)` when `f` is
ℝ-differentiable at `p`. -/
theorem partialX_eq_fderiv {f : ℝ × ℝ → ℂ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    partialX f p = fderiv ℝ f p (1, 0) := by
  have hline : HasFDerivAt (fun y : ℝ ↦ (y, p.2))
      ((ContinuousLinearMap.id ℝ ℝ).prod 0) p.1 :=
    (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
  have hc : HasFDerivAt (fun y : ℝ ↦ f (y, p.2))
      ((fderiv ℝ f p).comp ((ContinuousLinearMap.id ℝ ℝ).prod 0)) p.1 :=
    hf.hasFDerivAt.comp p.1 hline
  have h1 : (((fderiv ℝ f p).comp ((ContinuousLinearMap.id ℝ ℝ).prod 0)) 1) =
      fderiv ℝ f p ((1 : ℝ), (0 : ℝ)) := rfl
  rw [partialX_apply, hc.hasDerivAt.deriv, h1]

/-- Expresses `partialT f p` as the Fréchet derivative along `(0, 1)` when `f` is
ℝ-differentiable at `p`. -/
theorem partialT_eq_fderiv {f : ℝ × ℝ → ℂ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    partialT f p = fderiv ℝ f p (0, 1) := by
  have hline : HasFDerivAt (fun s : ℝ ↦ (p.1, s))
      ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  have hc : HasFDerivAt (fun s : ℝ ↦ f (p.1, s))
      ((fderiv ℝ f p).comp ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ))) p.2 :=
    hf.hasFDerivAt.comp p.2 hline
  have h1 : (((fderiv ℝ f p).comp
      ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ))) 1) =
      fderiv ℝ f p ((0 : ℝ), (1 : ℝ)) := rfl
  rw [partialT_apply, hc.hasDerivAt.deriv, h1]

/-- Spatial partial derivative preserves `ContDiff ℝ` regularity one order lower. -/
theorem contDiff_partialX {f : ℝ × ℝ → ℂ} {m n : WithTop ℕ∞}
    (hf : ContDiff ℝ n f) (hmn : m + 1 ≤ n) : ContDiff ℝ m (partialX f) := by
  have hfd : ContDiff ℝ m (fun p ↦ fderiv ℝ f p ((1 : ℝ), (0 : ℝ))) :=
    (hf.fderiv_right hmn).clm_apply contDiff_const
  have hn0 : n ≠ 0 := by
    intro h0
    subst h0
    simp at hmn
  have hdiff : Differentiable ℝ f := hf.differentiable hn0
  have heq : (fun p ↦ fderiv ℝ f p ((1 : ℝ), (0 : ℝ))) = partialX f :=
    funext fun p ↦ (partialX_eq_fderiv (hdiff p)).symm
  rwa [← heq]

/-- Temporal partial derivative preserves `ContDiff ℝ` regularity one order lower. -/
theorem contDiff_partialT {f : ℝ × ℝ → ℂ} {m n : WithTop ℕ∞}
    (hf : ContDiff ℝ n f) (hmn : m + 1 ≤ n) : ContDiff ℝ m (partialT f) := by
  have hfd : ContDiff ℝ m (fun p ↦ fderiv ℝ f p ((0 : ℝ), (1 : ℝ))) :=
    (hf.fderiv_right hmn).clm_apply contDiff_const
  have hn0 : n ≠ 0 := by
    intro h0
    subst h0
    simp at hmn
  have hdiff : Differentiable ℝ f := hf.differentiable hn0
  have heq : (fun p ↦ fderiv ℝ f p ((0 : ℝ), (1 : ℝ))) = partialT f :=
    funext fun p ↦ (partialT_eq_fderiv (hdiff p)).symm
  rwa [← heq]

/-- Smoothness (`ContDiff ℝ (⊤ : ℕ∞)`) is preserved by `partialX`. -/
theorem contDiff_partialX_infty {f : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (partialX f) :=
  contDiff_partialX hf le_rfl

/-- Smoothness (`ContDiff ℝ (⊤ : ℕ∞)`) is preserved by `partialT`. -/
theorem contDiff_partialT_infty {f : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (partialT f) :=
  contDiff_partialT hf le_rfl

/-- Spatial slice differentiability for `ContDiff ℝ (⊤ : ℕ∞)` fields. -/
theorem differentiableAt_x_of_contDiff {f : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (p : ℝ × ℝ) :
    DifferentiableAt ℝ (fun y ↦ f (y, p.2)) p.1 := by
  have h1 : Differentiable ℝ f := hf.differentiable (by simp)
  exact (h1 p).comp p.1 ((differentiableAt_id).prodMk (differentiableAt_const p.2))

/-- Temporal slice differentiability for `ContDiff ℝ (⊤ : ℕ∞)` fields. -/
theorem differentiableAt_t_of_contDiff {f : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (p : ℝ × ℝ) :
    DifferentiableAt ℝ (fun s ↦ f (p.1, s)) p.2 := by
  have h1 : Differentiable ℝ f := hf.differentiable (by simp)
  exact (h1 p).comp p.2 ((differentiableAt_const p.1).prodMk differentiableAt_id)

/-- Schwarz's theorem (`∂ₜ ∂ₓ f = ∂ₓ ∂ₜ f`) for `C²` fields `f : ℝ × ℝ → ℂ`. -/
theorem partialT_partialX_eq {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ 2 f) (p : ℝ × ℝ) :
    partialT (partialX f) p = partialX (partialT f) p := by
  have hdiff1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
  have hdiff2 : Differentiable ℝ (fderiv ℝ f) := hf1.differentiable (by norm_num)
  have hsym : fderiv ℝ (fderiv ℝ f) p (0, 1) (1, 0) =
      fderiv ℝ (fderiv ℝ f) p (1, 0) (0, 1) :=
    second_derivative_symmetric (fun y ↦ (hdiff1 y).hasFDerivAt)
      (hdiff2 p).hasFDerivAt (0, 1) (1, 0)
  have hfx : partialX f = fun q ↦ fderiv ℝ f q (1, 0) :=
    funext fun q ↦ partialX_eq_fderiv (hdiff1 q)
  have hft : partialT f = fun q ↦ fderiv ℝ f q (0, 1) :=
    funext fun q ↦ partialT_eq_fderiv (hdiff1 q)
  have hdx_diff : Differentiable ℝ (partialX f) :=
    (contDiff_partialX hf (m := 1) (by norm_num)).differentiable (by norm_num)
  have hdt_diff : Differentiable ℝ (partialT f) :=
    (contDiff_partialT hf (m := 1) (by norm_num)).differentiable (by norm_num)
  rw [partialT_eq_fderiv (hdx_diff p), partialX_eq_fderiv (hdt_diff p)]
  have hlhs : fderiv ℝ (partialX f) p ((0 : ℝ), (1 : ℝ)) =
      fderiv ℝ (fderiv ℝ f) p ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ)) := by
    rw [hfx]
    let ev10 : (ℝ × ℝ →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : ℝ))
    have hc := (ev10.hasFDerivAt.comp p (hdiff2 p).hasFDerivAt).fderiv
    change (fderiv ℝ (⇑ev10 ∘ fderiv ℝ f) p) ((0 : ℝ), (1 : ℝ)) =
      fderiv ℝ (fderiv ℝ f) p ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ))
    rw [hc]
    rfl
  have hrhs : fderiv ℝ (partialT f) p ((1 : ℝ), (0 : ℝ)) =
      fderiv ℝ (fderiv ℝ f) p ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) := by
    rw [hft]
    let ev01 : (ℝ × ℝ →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), (1 : ℝ))
    have hc := (ev01.hasFDerivAt.comp p (hdiff2 p).hasFDerivAt).fderiv
    change (fderiv ℝ (⇑ev01 ∘ fderiv ℝ f) p) ((1 : ℝ), (0 : ℝ)) =
      fderiv ℝ (fderiv ℝ f) p ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))
    rw [hc]
    rfl
  rw [hlhs, hrhs, hsym]

/-- Commutativity of `partialT` with iterated spatial derivatives `partialX^[k]` for smooth
fields. -/
theorem partialT_iter_partialX {f : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (k : ℕ) (p : ℝ × ℝ) :
    partialT (partialX^[k] f) p = partialX^[k] (partialT f) p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hfk : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (partialX^[k] f) := by
      clear ih p
      induction k with
      | zero => exact hf
      | succ k ihk =>
        rw [Function.iterate_succ_apply']
        exact contDiff_partialX_infty ihk
    rw [partialT_partialX_eq (hfk.of_le (by simp)) p]
    have hcomm : partialT (partialX^[k] f) = partialX^[k] (partialT f) :=
      funext fun q ↦ ih q
    rw [hcomm]

/-- Spatial derivative of a sum. -/
theorem partialX_add {f g : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun y ↦ f (y, p.2)) p.1)
    (hg : DifferentiableAt ℝ (fun y ↦ g (y, p.2)) p.1) :
    partialX (fun q ↦ f q + g q) p = partialX f p + partialX g p :=
  deriv_add hf hg

/-- Spatial derivative of a difference. -/
theorem partialX_sub {f g : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun y ↦ f (y, p.2)) p.1)
    (hg : DifferentiableAt ℝ (fun y ↦ g (y, p.2)) p.1) :
    partialX (fun q ↦ f q - g q) p = partialX f p - partialX g p :=
  deriv_sub hf hg

/-- Spatial derivative of a negation. -/
theorem partialX_neg (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    partialX (fun q ↦ -f q) p = -partialX f p :=
  deriv.fun_neg

/-- Spatial derivative of a product. -/
theorem partialX_mul {f g : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun y ↦ f (y, p.2)) p.1)
    (hg : DifferentiableAt ℝ (fun y ↦ g (y, p.2)) p.1) :
    partialX (fun q ↦ f q * g q) p = partialX f p * g p + f p * partialX g p :=
  deriv_mul hf hg

/-- Spatial derivative of a constant multiple. -/
theorem partialX_const_mul (c : ℂ) (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    partialX (fun q ↦ c * f q) p = c * partialX f p :=
  deriv_const_mul_field c

/-- Spatial derivative of a right constant multiple. -/
theorem partialX_mul_const (f : ℝ × ℝ → ℂ) (c : ℂ) (p : ℝ × ℝ) :
    partialX (fun q ↦ f q * c) p = partialX f p * c :=
  deriv_mul_const_field c

/-- Spatial derivative of a natural power. -/
theorem partialX_pow {f : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun y ↦ f (y, p.2)) p.1) (n : ℕ) :
    partialX (fun q ↦ f q ^ n) p = (n : ℂ) * f p ^ (n - 1) * partialX f p := by
  simpa [Pi.pow_def, mul_comm, mul_left_comm, mul_assoc] using (hf.hasDerivAt.pow n).deriv

/-- Spatial derivative of a composition with a ℂ-differentiable scalar function `F : ℂ → ℂ`. -/
theorem partialX_comp_complex {F : ℂ → ℂ} {f : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hF : DifferentiableAt ℂ F (f p))
    (hf : DifferentiableAt ℝ (fun y ↦ f (y, p.2)) p.1) :
    partialX (fun q ↦ F (f q)) p = deriv F (f p) * partialX f p := by
  have h1 : HasDerivAt F (deriv F (f p)) (f p) := hF.hasDerivAt
  have h2 : HasDerivAt (fun y ↦ f (y, p.2)) (partialX f p) p.1 := hf.hasDerivAt
  have hd : deriv (fun y ↦ F (f (y, p.2))) p.1 = partialX f p • deriv F (f p) :=
    (h1.scomp p.1 h2).deriv
  rw [partialX_apply, hd, smul_eq_mul, mul_comm]

/-- Temporal derivative of a sum. -/
theorem partialT_add {f g : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun s ↦ f (p.1, s)) p.2)
    (hg : DifferentiableAt ℝ (fun s ↦ g (p.1, s)) p.2) :
    partialT (fun q ↦ f q + g q) p = partialT f p + partialT g p :=
  deriv_add hf hg

/-- Temporal derivative of a difference. -/
theorem partialT_sub {f g : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun s ↦ f (p.1, s)) p.2)
    (hg : DifferentiableAt ℝ (fun s ↦ g (p.1, s)) p.2) :
    partialT (fun q ↦ f q - g q) p = partialT f p - partialT g p :=
  deriv_sub hf hg

/-- Temporal derivative of a negation. -/
theorem partialT_neg (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    partialT (fun q ↦ -f q) p = -partialT f p :=
  deriv.fun_neg

/-- Temporal derivative of a product. -/
theorem partialT_mul {f g : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun s ↦ f (p.1, s)) p.2)
    (hg : DifferentiableAt ℝ (fun s ↦ g (p.1, s)) p.2) :
    partialT (fun q ↦ f q * g q) p = partialT f p * g p + f p * partialT g p :=
  deriv_mul hf hg

/-- Temporal derivative of a constant multiple. -/
theorem partialT_const_mul (c : ℂ) (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    partialT (fun q ↦ c * f q) p = c * partialT f p :=
  deriv_const_mul_field c

/-- Temporal derivative of a right constant multiple. -/
theorem partialT_mul_const (f : ℝ × ℝ → ℂ) (c : ℂ) (p : ℝ × ℝ) :
    partialT (fun q ↦ f q * c) p = partialT f p * c :=
  deriv_mul_const_field c

/-- Temporal derivative of a natural power. -/
theorem partialT_pow {f : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun s ↦ f (p.1, s)) p.2) (n : ℕ) :
    partialT (fun q ↦ f q ^ n) p = (n : ℂ) * f p ^ (n - 1) * partialT f p := by
  simpa [Pi.pow_def, mul_comm, mul_left_comm, mul_assoc] using (hf.hasDerivAt.pow n).deriv

/-- Temporal derivative of a composition with a ℂ-differentiable scalar function `F : ℂ → ℂ`. -/
theorem partialT_comp_complex {F : ℂ → ℂ} {f : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hF : DifferentiableAt ℂ F (f p))
    (hf : DifferentiableAt ℝ (fun s ↦ f (p.1, s)) p.2) :
    partialT (fun q ↦ F (f q)) p = deriv F (f p) * partialT f p := by
  have h1 : HasDerivAt F (deriv F (f p)) (f p) := hF.hasDerivAt
  have h2 : HasDerivAt (fun s ↦ f (p.1, s)) (partialT f p) p.2 := hf.hasDerivAt
  have hd : deriv (fun s ↦ F (f (p.1, s))) p.2 = partialT f p • deriv F (f p) :=
    (h1.scomp p.2 h2).deriv
  rw [partialT_apply, hd, smul_eq_mul, mul_comm]

/-- Smoothness (`ContDiff ℝ (⊤ : ℕ∞)`) of composition of a holomorphic function `F : ℂ → ℂ` with
a smooth spacetime field `f : ℝ × ℝ → ℂ`. -/
theorem contDiff_comp_complex {F : ℂ → ℂ} {f : ℝ × ℝ → ℂ}
    (hF : ContDiff ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p ↦ F (f p)) :=
  (ContDiff.restrict_scalars ℝ hF).comp hf

/-- Bridge to `TauCeti.PDE.IsClassicalConservationSolution`: when a real-valued density `ρ`
and flux `f ∘ ρ` satisfy `∂ₜ ρ + ∂ₓ (f ∘ ρ) = 0` on `ℝ × ℝ`, the real part of `ρ` (in
`(t, x)` coordinates) is a classical conservation-law solution in the sense of `TauCeti.PDE`. -/
theorem isClassicalConservationSolution_of_flux_comp
    {ρ : ℝ × ℝ → ℝ} {f : ℝ → ℝ} (hρ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p ↦ (ρ p : ℂ)))
    (hf : Differentiable ℝ f)
    (hcons : ∀ p : ℝ × ℝ,
      partialT (fun q ↦ (ρ q : ℂ)) p + partialX (fun q ↦ (f (ρ q) : ℂ)) p = 0) :
    TauCeti.PDE.IsClassicalConservationSolution f Set.univ Set.univ (fun q ↦ ρ (q.2, q.1)) := by
  rw [TauCeti.PDE.isClassicalConservationSolution_iff]
  intro t _ x _
  have hρt : DifferentiableAt ℝ (fun s ↦ (ρ (x, s) : ℂ)) t :=
    differentiableAt_t_of_contDiff hρ (x, t)
  have hρx : DifferentiableAt ℝ (fun y ↦ (ρ (y, t) : ℂ)) x :=
    differentiableAt_x_of_contDiff hρ (x, t)
  have hρtR : DifferentiableAt ℝ (fun s ↦ ρ (x, s)) t := Complex.reCLM.differentiableAt.comp t hρt
  have hρxR : DifferentiableAt ℝ (fun y ↦ ρ (y, t)) x := Complex.reCLM.differentiableAt.comp x hρx
  have hfxR : DifferentiableAt ℝ (fun y ↦ f (ρ (y, t))) x := (hf (ρ (x, t))).comp x hρxR
  refine ⟨hρtR, hfxR, ?_⟩
  have h1 : partialT (fun q ↦ (ρ q : ℂ)) (x, t) =
      ((deriv (fun s ↦ ρ (x, s)) t : ℝ) : ℂ) :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hρtR.hasDerivAt).deriv
  have h2 : partialX (fun q ↦ (f (ρ q) : ℂ)) (x, t) =
      ((deriv (fun y ↦ f (ρ (y, t))) x : ℝ) : ℂ) :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hfxR.hasDerivAt).deriv
  have hc := congrArg Complex.re (hcons (x, t))
  rw [h1, h2, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re, Complex.zero_re] at hc
  exact hc

/-! ### Modified AKNS (MAKNS) and Modified NLS (MNLS) Definitions -/

/-- Standard integrable AKNS potential `V_NLS(ρ) = -ρ²` (equation `nlspot`). -/
def aknsPotential (ρ : ℂ) : ℂ := -(ρ ^ 2)

/-- Unfolding lemma for `aknsPotential`. -/
theorem aknsPotential_def (ρ : ℂ) : aknsPotential ρ = -(ρ ^ 2) := (rfl)

/-- Evaluation lemma for `aknsPotential`. -/
@[simp]
theorem aknsPotential_apply (ρ : ℂ) : aknsPotential ρ = -(ρ ^ 2) := (rfl)

/-- Derivative of `aknsPotential`: `V'_NLS(ρ) = -2ρ`. -/
@[simp]
theorem deriv_aknsPotential (ρ : ℂ) : deriv aknsPotential ρ = -2 * ρ := by
  have hfn : aknsPotential = fun z : ℂ ↦ -(z ^ 2) := funext aknsPotential_def
  have h : deriv (fun z : ℂ ↦ -(z ^ 2)) ρ = -(((2 : ℕ) : ℂ) * ρ ^ (2 - 1) * 1) :=
    ((hasDerivAt_id ρ).pow 2).neg.deriv
  rw [hfn]
  convert h using 1
  norm_num

/-- Coefficient `A(x, t) = -2 i ζ² - (i / 2) V'(q̄ q)` in the Riccati system (`A11`). -/
noncomputable def maknsA (V' : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) (ζ : ℂ) (p : ℝ × ℝ) : ℂ :=
  -2 * I * ζ ^ 2 - (1 / 2 : ℂ) * I * V' (qb p * q p)

/-- Unfolding lemma for `maknsA`. -/
theorem maknsA_def (V' : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) (ζ : ℂ) :
    maknsA V' q qb ζ = fun p ↦ -2 * I * ζ ^ 2 - (1 / 2 : ℂ) * I * V' (qb p * q p) := (rfl)

/-- Evaluation lemma for `maknsA`. -/
@[simp]
theorem maknsA_apply (V' : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) (ζ : ℂ) (p : ℝ × ℝ) :
    maknsA V' q qb ζ p = -2 * I * ζ ^ 2 - (1 / 2 : ℂ) * I * V' (qb p * q p) := (rfl)

/-- Coefficient `B(x, t) = 2 ζ q + i ∂ₓ q` in the Riccati system (`A22`). -/
noncomputable def maknsB (q : ℝ × ℝ → ℂ) (ζ : ℂ) (p : ℝ × ℝ) : ℂ :=
  2 * ζ * q p + I * partialX q p

/-- Unfolding lemma for `maknsB`. -/
theorem maknsB_def (q : ℝ × ℝ → ℂ) (ζ : ℂ) :
    maknsB q ζ = fun p ↦ 2 * ζ * q p + I * partialX q p := (rfl)

/-- Evaluation lemma for `maknsB`. -/
@[simp]
theorem maknsB_apply (q : ℝ × ℝ → ℂ) (ζ : ℂ) (p : ℝ × ℝ) :
    maknsB q ζ p = 2 * ζ * q p + I * partialX q p := (rfl)

/-- Coefficient `C(x, t) = -2 ζ q̄ + i ∂ₓ q̄` in the Riccati system (`A33`). -/
noncomputable def maknsC (qb : ℝ × ℝ → ℂ) (ζ : ℂ) (p : ℝ × ℝ) : ℂ :=
  -2 * ζ * qb p + I * partialX qb p

/-- Unfolding lemma for `maknsC`. -/
theorem maknsC_def (qb : ℝ × ℝ → ℂ) (ζ : ℂ) :
    maknsC qb ζ = fun p ↦ -2 * ζ * qb p + I * partialX qb p := (rfl)

/-- Evaluation lemma for `maknsC`. -/
@[simp]
theorem maknsC_apply (qb : ℝ × ℝ → ℂ) (ζ : ℂ) (p : ℝ × ℝ) :
    maknsC qb ζ p = -2 * ζ * qb p + I * partialX qb p := (rfl)

/-- Deformation function `X(x, t) = -∂ₓ (½ V'(q̄ q) + q̄ q)` (`Xanom`). -/
noncomputable def deformationAnomalyX (V' : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) : ℝ × ℝ → ℂ :=
  fun p ↦ -partialX (fun z ↦ (1 / 2 : ℂ) * V' (qb z * q z) + qb z * q z) p

/-- Unfolding lemma for `deformationAnomalyX`. -/
theorem deformationAnomalyX_def (V' : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) :
    deformationAnomalyX V' q qb =
      fun p ↦ -partialX (fun z ↦ (1 / 2 : ℂ) * V' (qb z * q z) + qb z * q z) p := (rfl)

/-- Evaluation lemma for `deformationAnomalyX`. -/
@[simp]
theorem deformationAnomalyX_apply (V' : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    deformationAnomalyX V' q qb p =
      -partialX (fun z ↦ (1 / 2 : ℂ) * V' (qb z * q z) + qb z * q z) p := (rfl)

/-- Riccati-type pseudo-potential system (`ricc1`–`ricc2`) for `u` with auxiliary fields `r, s`:
`∂ₓ u = -2 i ζ u + q + q̄ u²` and `∂ₜ u = 2 A u - C u² + B + r - u s`. -/
def IsRiccatiSystem (V' : ℂ → ℂ) (q qb u r s : ℝ × ℝ → ℂ) (ζ : ℂ) : Prop :=
  ∀ p : ℝ × ℝ,
    partialX u p = -2 * I * ζ * u p + q p + qb p * u p ^ 2 ∧
      partialT u p =
        2 * maknsA V' q qb ζ p * u p - maknsC qb ζ p * u p ^ 2 +
          maknsB q ζ p + r p - u p * s p

/-- Unfolding lemma for `IsRiccatiSystem`. -/
theorem isRiccatiSystem_iff (V' : ℂ → ℂ) (q qb u r s : ℝ × ℝ → ℂ) (ζ : ℂ) :
    IsRiccatiSystem V' q qb u r s ζ ↔
      ∀ p : ℝ × ℝ,
        partialX u p = -2 * I * ζ * u p + q p + qb p * u p ^ 2 ∧
          partialT u p =
            2 * maknsA V' q qb ζ p * u p - maknsC qb ζ p * u p ^ 2 +
              maknsB q ζ p + r p - u p * s p :=
  (Iff.rfl)

/-- Auxiliary differential system (`ricc1r`–`ricc2s`) for `(r, s)` with arbitrary field `Q`:
`∂ₓ r = q s + (-2 i ζ + Q u) r` and `∂ₓ s = Q r - 2 q̄ r + u q̄ s + 2 i X`. -/
def IsAuxiliaryRS (V' : ℂ → ℂ) (q qb u r s Q : ℝ × ℝ → ℂ) (ζ : ℂ) : Prop :=
  ∀ p : ℝ × ℝ,
    partialX r p = q p * s p + (-2 * I * ζ + Q p * u p) * r p ∧
      partialX s p =
        Q p * r p - 2 * qb p * r p + u p * qb p * s p + 2 * I * deformationAnomalyX V' q qb p

/-- Unfolding lemma for `IsAuxiliaryRS`. -/
theorem isAuxiliaryRS_iff (V' : ℂ → ℂ) (q qb u r s Q : ℝ × ℝ → ℂ) (ζ : ℂ) :
    IsAuxiliaryRS V' q qb u r s Q ζ ↔
      ∀ p : ℝ × ℝ,
        partialX r p = q p * s p + (-2 * I * ζ + Q p * u p) * r p ∧
          partialX s p =
            Q p * r p - 2 * qb p * r p + u p * qb p * s p +
              2 * I * deformationAnomalyX V' q qb p :=
  (Iff.rfl)

/-- Modified `sl(2)` AKNS (MAKNS) equations of motion (`mnls11`–`mnls22`):
`i ∂ₜ q + ∂ₓ² q - V'(q̄ q) q = 0` and `-i ∂ₜ q̄ + ∂ₓ² q̄ - V'(q̄ q) q̄ = 0`. -/
def IsMaknsSolution (V' : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) : Prop :=
  ∀ p : ℝ × ℝ,
    I * partialT q p + partialX (partialX q) p - V' (qb p * q p) * q p = 0 ∧
      -I * partialT qb p + partialX (partialX qb) p - V' (qb p * q p) * qb p = 0

/-- Unfolding lemma for `IsMaknsSolution`. -/
theorem isMaknsSolution_iff (V' : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) :
    IsMaknsSolution V' q qb ↔
      ∀ p : ℝ × ℝ,
        I * partialT q p + partialX (partialX q) p - V' (qb p * q p) * q p = 0 ∧
          -I * partialT qb p + partialX (partialX qb) p - V' (qb p * q p) * qb p = 0 :=
  (Iff.rfl)

/-- Modified nonlinear Schrödinger (MNLS) equation (`nlsd`):
`i ∂ₜ ψ + ∂ₓ² ψ - V'(|ψ|²) ψ = 0`. -/
def IsMnlsSolution (V' : ℂ → ℂ) (ψ : ℝ × ℝ → ℂ) : Prop :=
  ∀ p : ℝ × ℝ,
    I * partialT ψ p + partialX (partialX ψ) p -
      V' ((Complex.normSq (ψ p) : ℝ) : ℂ) * ψ p = 0

/-- Unfolding lemma for `IsMnlsSolution`. -/
theorem isMnlsSolution_iff (V' : ℂ → ℂ) (ψ : ℝ × ℝ → ℂ) :
    IsMnlsSolution V' ψ ↔
      ∀ p : ℝ × ℝ,
        I * partialT ψ p + partialX (partialX ψ) p -
          V' ((Complex.normSq (ψ p) : ℝ) : ℂ) * ψ p = 0 :=
  (Iff.rfl)

/-! ### Dual Riccati Coefficients and System (`sec:dual1`) -/

/-- Dual coefficient `Ā(x, t) = 2 i ζ² + (i / 2) V'(q̄ q)` (`A11d`). -/
noncomputable def dualMaknsA (V' : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) (ζ : ℂ) (p : ℝ × ℝ) : ℂ :=
  2 * I * ζ ^ 2 + (1 / 2 : ℂ) * I * V' (qb p * q p)

/-- Unfolding lemma for `dualMaknsA`. -/
theorem dualMaknsA_def (V' : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) (ζ : ℂ) :
    dualMaknsA V' q qb ζ = fun p ↦ 2 * I * ζ ^ 2 + (1 / 2 : ℂ) * I * V' (qb p * q p) := (rfl)

/-- Evaluation lemma for `dualMaknsA`. -/
@[simp]
theorem dualMaknsA_apply (V' : ℂ → ℂ) (q qb : ℝ × ℝ → ℂ) (ζ : ℂ) (p : ℝ × ℝ) :
    dualMaknsA V' q qb ζ p = 2 * I * ζ ^ 2 + (1 / 2 : ℂ) * I * V' (qb p * q p) := (rfl)

/-- Dual coefficient `B̄(x, t) = 2 ζ q̄ - i ∂ₓ q̄` (`A22d`). -/
noncomputable def dualMaknsB (qb : ℝ × ℝ → ℂ) (ζ : ℂ) (p : ℝ × ℝ) : ℂ :=
  2 * ζ * qb p - I * partialX qb p

/-- Unfolding lemma for `dualMaknsB`. -/
theorem dualMaknsB_def (qb : ℝ × ℝ → ℂ) (ζ : ℂ) :
    dualMaknsB qb ζ = fun p ↦ 2 * ζ * qb p - I * partialX qb p := (rfl)

/-- Evaluation lemma for `dualMaknsB`. -/
@[simp]
theorem dualMaknsB_apply (qb : ℝ × ℝ → ℂ) (ζ : ℂ) (p : ℝ × ℝ) :
    dualMaknsB qb ζ p = 2 * ζ * qb p - I * partialX qb p := (rfl)

/-- Dual coefficient `C̄(x, t) = -2 ζ q - i ∂ₓ q` (`A33d`). -/
noncomputable def dualMaknsC (q : ℝ × ℝ → ℂ) (ζ : ℂ) (p : ℝ × ℝ) : ℂ :=
  -2 * ζ * q p - I * partialX q p

/-- Unfolding lemma for `dualMaknsC`. -/
theorem dualMaknsC_def (q : ℝ × ℝ → ℂ) (ζ : ℂ) :
    dualMaknsC q ζ = fun p ↦ -2 * ζ * q p - I * partialX q p := (rfl)

/-- Evaluation lemma for `dualMaknsC`. -/
@[simp]
theorem dualMaknsC_apply (q : ℝ × ℝ → ℂ) (ζ : ℂ) (p : ℝ × ℝ) :
    dualMaknsC q ζ p = -2 * ζ * q p - I * partialX q p := (rfl)

/-- Dual Riccati-type pseudo-potential system (`ricc1d`–`chi0d`) for `(ū, χ̄)`. -/
def IsDualRiccatiSystem (V' : ℂ → ℂ) (q qb ub chib : ℝ × ℝ → ℂ) (ζ : ℂ) : Prop :=
  ∀ p : ℝ × ℝ,
    partialX ub p = 2 * I * ζ * ub p + qb p + q p * ub p ^ 2 ∧
      q p * partialT ub p =
        q p * (2 * dualMaknsA V' q qb ζ p * ub p -
          dualMaknsC q ζ p * ub p ^ 2 + dualMaknsB qb ζ p) + I * chib p ∧
      q p * partialX chib p =
        ((2 * I * ζ + 2 * ub p * q p) * q p + partialX q p) * chib p +
          2 * q p ^ 2 * ub p * deformationAnomalyX V' q qb p

/-- Unfolding lemma for `IsDualRiccatiSystem`. -/
theorem isDualRiccatiSystem_iff (V' : ℂ → ℂ) (q qb ub chib : ℝ × ℝ → ℂ) (ζ : ℂ) :
    IsDualRiccatiSystem V' q qb ub chib ζ ↔
      ∀ p : ℝ × ℝ,
        partialX ub p = 2 * I * ζ * ub p + qb p + q p * ub p ^ 2 ∧
          q p * partialT ub p =
            q p * (2 * dualMaknsA V' q qb ζ p * ub p -
              dualMaknsC q ζ p * ub p ^ 2 + dualMaknsB qb ζ p) + I * chib p ∧
          q p * partialX chib p =
            ((2 * I * ζ + 2 * ub p * q p) * q p + partialX q p) * chib p +
              2 * q p ^ 2 * ub p * deformationAnomalyX V' q qb p :=
  (Iff.rfl)

/-! ### Shifted Parity and Delayed Time-Reversal Symmetry (`par1`–`Xtr`) -/

/-- Shifted parity and delayed time-reversal involution
`P̃(x, t) = (2 x_Δ - x, 2 t_Δ - t)` (`par1`). -/
def shiftedParity (x₀ t₀ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (2 * x₀ - p.1, 2 * t₀ - p.2)

/-- Unfolding lemma for `shiftedParity`. -/
theorem shiftedParity_def (x₀ t₀ : ℝ) :
    shiftedParity x₀ t₀ = fun p ↦ (2 * x₀ - p.1, 2 * t₀ - p.2) := (rfl)

/-- Evaluation lemma for `shiftedParity`. -/
@[simp]
theorem shiftedParity_apply (x₀ t₀ : ℝ) (p : ℝ × ℝ) :
    shiftedParity x₀ t₀ p = (2 * x₀ - p.1, 2 * t₀ - p.2) := (rfl)

/-- `shiftedParity x₀ t₀` is an involution on `ℝ × ℝ`. -/
theorem shiftedParity_involutive (x₀ t₀ : ℝ) (p : ℝ × ℝ) :
    shiftedParity x₀ t₀ (shiftedParity x₀ t₀ p) = p := by
  ext <;> simp only [shiftedParity_apply] <;> ring

/-- Predicate for a field `f : ℝ × ℝ → ℂ` being even under `shiftedParity x₀ t₀`:
`f(P̃(p)) = f(p)`. -/
def IsParityEven (x₀ t₀ : ℝ) (f : ℝ × ℝ → ℂ) : Prop :=
  ∀ p : ℝ × ℝ, f (shiftedParity x₀ t₀ p) = f p

/-- Unfolding lemma for `IsParityEven`. -/
theorem isParityEven_iff (x₀ t₀ : ℝ) (f : ℝ × ℝ → ℂ) :
    IsParityEven x₀ t₀ f ↔ ∀ p : ℝ × ℝ, f (shiftedParity x₀ t₀ p) = f p :=
  (Iff.rfl)

/-- Predicate for a field `f : ℝ × ℝ → ℂ` being odd under `shiftedParity x₀ t₀`:
`f(P̃(p)) = -f(p)`. -/
def IsParityOdd (x₀ t₀ : ℝ) (f : ℝ × ℝ → ℂ) : Prop :=
  ∀ p : ℝ × ℝ, f (shiftedParity x₀ t₀ p) = -f p

/-- Unfolding lemma for `IsParityOdd`. -/
theorem isParityOdd_iff (x₀ t₀ : ℝ) (f : ℝ × ℝ → ℂ) :
    IsParityOdd x₀ t₀ f ↔ ∀ p : ℝ × ℝ, f (shiftedParity x₀ t₀ p) = -f p :=
  (Iff.rfl)

/-- Shifted-parity conjugate pair condition `P̃(q) = q̄` and `P̃(q̄) = q` (`aknsparity`). -/
def IsParityConjugatePair (x₀ t₀ : ℝ) (q qb : ℝ × ℝ → ℂ) : Prop :=
  ∀ p : ℝ × ℝ, q (shiftedParity x₀ t₀ p) = qb p

/-- Unfolding lemma for `IsParityConjugatePair`. -/
theorem isParityConjugatePair_iff (x₀ t₀ : ℝ) (q qb : ℝ × ℝ → ℂ) :
    IsParityConjugatePair x₀ t₀ q qb ↔ ∀ p : ℝ × ℝ, q (shiftedParity x₀ t₀ p) = qb p :=
  (Iff.rfl)

/-- For a parity-conjugate pair, `q̄(P̃(p)) = q(p)` automatically holds. -/
theorem IsParityConjugatePair.qb_apply {x₀ t₀ : ℝ} {q qb : ℝ × ℝ → ℂ}
    (h : IsParityConjugatePair x₀ t₀ q qb) (p : ℝ × ℝ) :
    qb (shiftedParity x₀ t₀ p) = q p := by
  have h1 := h (shiftedParity x₀ t₀ p)
  rw [shiftedParity_involutive] at h1
  exact h1.symm

/-- Spatial differentiation reverses parity under `shiftedParity`: `∂ₓ (f ∘ P̃) = -(∂ₓ f) ∘ P̃`. -/
theorem partialX_comp_shiftedParity {x₀ t₀ : ℝ} {f : ℝ × ℝ → ℂ}
    (hf : Differentiable ℝ f) (p : ℝ × ℝ) :
    partialX (fun z ↦ f (shiftedParity x₀ t₀ z)) p =
      -partialX f (shiftedParity x₀ t₀ p) := by
  have h1 : HasDerivAt (fun y : ℝ ↦ 2 * x₀ - y) (-1) p.1 :=
    (hasDerivAt_id p.1).const_sub (2 * x₀)
  have hline : HasDerivAt (fun y : ℝ ↦ (2 * x₀ - y, 2 * t₀ - p.2)) (-1, 0) p.1 :=
    h1.prodMk (hasDerivAt_const p.1 (2 * t₀ - p.2))
  have hc : HasDerivAt (fun y : ℝ ↦ f (shiftedParity x₀ t₀ (y, p.2)))
      (fderiv ℝ f (shiftedParity x₀ t₀ p) (-1, 0)) p.1 :=
    (hf (shiftedParity x₀ t₀ p)).hasFDerivAt.comp_hasDerivAt p.1 hline
  have hneg : ((-1 : ℝ), (0 : ℝ)) = -((1 : ℝ), (0 : ℝ)) := by ext <;> simp
  rw [partialX_apply, hc.deriv]
  change fderiv ℝ f (shiftedParity x₀ t₀ p) (-1, 0) = -partialX f (shiftedParity x₀ t₀ p)
  rw [hneg, map_neg, partialX_eq_fderiv (hf (shiftedParity x₀ t₀ p))]

/-- Temporal differentiation reverses parity under `shiftedParity`: `∂ₜ (f ∘ P̃) = -(∂ₜ f) ∘ P̃`. -/
theorem partialT_comp_shiftedParity {x₀ t₀ : ℝ} {f : ℝ × ℝ → ℂ}
    (hf : Differentiable ℝ f) (p : ℝ × ℝ) :
    partialT (fun z ↦ f (shiftedParity x₀ t₀ z)) p =
      -partialT f (shiftedParity x₀ t₀ p) := by
  have h2 : HasDerivAt (fun s : ℝ ↦ 2 * t₀ - s) (-1) p.2 :=
    (hasDerivAt_id p.2).const_sub (2 * t₀)
  have hline : HasDerivAt (fun s : ℝ ↦ (2 * x₀ - p.1, 2 * t₀ - s)) (0, -1) p.2 :=
    (hasDerivAt_const p.2 (2 * x₀ - p.1)).prodMk h2
  have hc : HasDerivAt (fun s : ℝ ↦ f (shiftedParity x₀ t₀ (p.1, s)))
      (fderiv ℝ f (shiftedParity x₀ t₀ p) (0, -1)) p.2 :=
    (hf (shiftedParity x₀ t₀ p)).hasFDerivAt.comp_hasDerivAt p.2 hline
  have hneg : ((0 : ℝ), (-1 : ℝ)) = -((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [partialT_apply, hc.deriv]
  change fderiv ℝ f (shiftedParity x₀ t₀ p) (0, -1) = -partialT f (shiftedParity x₀ t₀ p)
  rw [hneg, map_neg, partialT_eq_fderiv (hf (shiftedParity x₀ t₀ p))]

/-- `partialX` maps parity-even smooth fields to parity-odd fields. -/
theorem IsParityEven.partialX {x₀ t₀ : ℝ} {f : ℝ × ℝ → ℂ}
    (hf : Differentiable ℝ f) (he : IsParityEven x₀ t₀ f) :
    IsParityOdd x₀ t₀ (partialX f) := by
  intro p
  have h1 := partialX_comp_shiftedParity (x₀ := x₀) (t₀ := t₀) hf p
  have hfun : (fun z ↦ f (shiftedParity x₀ t₀ z)) = f := funext he
  rw [hfun] at h1
  rw [h1, neg_neg]

/-- `partialX` maps parity-odd smooth fields to parity-even fields. -/
theorem IsParityOdd.partialX {x₀ t₀ : ℝ} {f : ℝ × ℝ → ℂ}
    (hf : Differentiable ℝ f) (ho : IsParityOdd x₀ t₀ f) :
    IsParityEven x₀ t₀ (partialX f) := by
  intro p
  have h1 := partialX_comp_shiftedParity (x₀ := x₀) (t₀ := t₀) hf p
  have hfun : (fun z ↦ f (shiftedParity x₀ t₀ z)) = fun z ↦ -f z := funext ho
  rw [hfun, funext (fun z ↦ partialX_neg f z)] at h1
  exact neg_inj.mp h1.symm

/-- `partialT` maps parity-even smooth fields to parity-odd fields. -/
theorem IsParityEven.partialT {x₀ t₀ : ℝ} {f : ℝ × ℝ → ℂ}
    (hf : Differentiable ℝ f) (he : IsParityEven x₀ t₀ f) :
    IsParityOdd x₀ t₀ (partialT f) := by
  intro p
  have h1 := partialT_comp_shiftedParity (x₀ := x₀) (t₀ := t₀) hf p
  have hfun : (fun z ↦ f (shiftedParity x₀ t₀ z)) = f := funext he
  rw [hfun] at h1
  rw [h1, neg_neg]

/-- `partialT` maps parity-odd smooth fields to parity-even fields. -/
theorem IsParityOdd.partialT {x₀ t₀ : ℝ} {f : ℝ × ℝ → ℂ}
    (hf : Differentiable ℝ f) (ho : IsParityOdd x₀ t₀ f) :
    IsParityEven x₀ t₀ (partialT f) := by
  intro p
  have h1 := partialT_comp_shiftedParity (x₀ := x₀) (t₀ := t₀) hf p
  have hfun : (fun z ↦ f (shiftedParity x₀ t₀ z)) = fun z ↦ -f z := funext ho
  rw [hfun, funext (fun z ↦ partialT_neg f z)] at h1
  exact neg_inj.mp h1.symm

/-- Product of two parity-even fields is parity-even. -/
theorem IsParityEven.mul {x₀ t₀ : ℝ} {f g : ℝ × ℝ → ℂ}
    (hf : IsParityEven x₀ t₀ f) (hg : IsParityEven x₀ t₀ g) :
    IsParityEven x₀ t₀ (fun p ↦ f p * g p) := fun p ↦ by
  dsimp only
  rw [hf p, hg p]

/-- Product of a parity-even and a parity-odd field is parity-odd. -/
theorem IsParityEven.mul_odd {x₀ t₀ : ℝ} {f g : ℝ × ℝ → ℂ}
    (hf : IsParityEven x₀ t₀ f) (hg : IsParityOdd x₀ t₀ g) :
    IsParityOdd x₀ t₀ (fun p ↦ f p * g p) := fun p ↦ by
  dsimp only
  rw [hf p, hg p, mul_neg]

/-- Product of two parity-odd fields is parity-even. -/
theorem IsParityOdd.mul {x₀ t₀ : ℝ} {f g : ℝ × ℝ → ℂ}
    (hf : IsParityOdd x₀ t₀ f) (hg : IsParityOdd x₀ t₀ g) :
    IsParityEven x₀ t₀ (fun p ↦ f p * g p) := fun p ↦ by
  dsimp only
  rw [hf p, hg p, neg_mul_neg]

/-- Sum of two parity-odd fields is parity-odd. -/
theorem IsParityOdd.add {x₀ t₀ : ℝ} {f g : ℝ × ℝ → ℂ}
    (hf : IsParityOdd x₀ t₀ f) (hg : IsParityOdd x₀ t₀ g) :
    IsParityOdd x₀ t₀ (fun p ↦ f p + g p) := fun p ↦ by
  dsimp only
  rw [hf p, hg p]
  ring

/-- Difference of two parity-odd fields is parity-odd. -/
theorem IsParityOdd.sub {x₀ t₀ : ℝ} {f g : ℝ × ℝ → ℂ}
    (hf : IsParityOdd x₀ t₀ f) (hg : IsParityOdd x₀ t₀ g) :
    IsParityOdd x₀ t₀ (fun p ↦ f p - g p) := fun p ↦ by
  dsimp only
  rw [hf p, hg p]
  ring

/-- Constant scalar multiple of a parity-odd field is parity-odd. -/
theorem IsParityOdd.const_mul {x₀ t₀ : ℝ} (c : ℂ) {f : ℝ × ℝ → ℂ}
    (hf : IsParityOdd x₀ t₀ f) :
    IsParityOdd x₀ t₀ (fun p ↦ c * f p) := fun p ↦ by
  dsimp only
  rw [hf p, mul_neg]

/-- Swapped bilinear combination `q̄ f - q g` when `P̃(q) = q̄` and `P̃(f) = g` is parity-odd. -/
theorem isParityOdd_conjugate_antisymm {x₀ t₀ : ℝ} {q qb f g : ℝ × ℝ → ℂ}
    (hq : IsParityConjugatePair x₀ t₀ q qb)
    (hfg : ∀ p : ℝ × ℝ, f (shiftedParity x₀ t₀ p) = g p) :
    IsParityOdd x₀ t₀ (fun p ↦ qb p * f p - q p * g p) := by
  intro p
  dsimp only
  have hg : g (shiftedParity x₀ t₀ p) = f p := by
    have h1 := hfg (shiftedParity x₀ t₀ p)
    rw [shiftedParity_involutive] at h1
    exact h1.symm
  rw [hq.qb_apply p, hq p, hfg p, hg]
  ring

/-- Symmetric combination `q̄ f + q g` when `P̃(q) = q̄` and `P̃(f) = g` is parity-even. -/
theorem isParityEven_conjugate_symm {x₀ t₀ : ℝ} {q qb f g : ℝ × ℝ → ℂ}
    (hq : IsParityConjugatePair x₀ t₀ q qb)
    (hfg : ∀ p : ℝ × ℝ, f (shiftedParity x₀ t₀ p) = g p) :
    IsParityEven x₀ t₀ (fun p ↦ qb p * f p + q p * g p) := by
  intro p
  dsimp only
  have hg : g (shiftedParity x₀ t₀ p) = f p := by
    have h1 := hfg (shiftedParity x₀ t₀ p)
    rw [shiftedParity_involutive] at h1
    exact h1.symm
  rw [hq.qb_apply p, hq p, hfg p, hg]
  ring

/-! ### Joint Non-Vacuity / Intended-Domain Inhabitation -/

/-- Non-vacuity witness: for any deformed potential derivative `V' : ℂ → ℂ` and wavenumber
`k : ℝ`, the plane-wave pair `q(x, t) = exp(i(kx - ωt))`, `q̄(x, t) = exp(-i(kx - ωt))`
with dispersion `ω = k² + V'(1)` is smooth, non-vanishing, parity-conjugate around `(0, 0)`,
and solves the MAKNS system (`IsMaknsSolution V' q qb`). -/
theorem exists_nontrivial_makns_solution (V' : ℂ → ℂ) (k : ℝ) :
    ∃ (q qb : ℝ × ℝ → ℂ),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb ∧
      (∀ p : ℝ × ℝ, q p ≠ 0 ∧ qb p ≠ 0) ∧
      IsParityConjugatePair 0 0 q qb ∧
      IsMaknsSolution V' q qb := by
  let ω : ℂ := (k : ℂ) ^ 2 + V' 1
  let q : ℝ × ℝ → ℂ := fun p ↦ Complex.exp (I * ((k : ℂ) * p.1 - ω * p.2))
  let qb : ℝ × ℝ → ℂ := fun p ↦ Complex.exp (-I * ((k : ℂ) * p.1 - ω * p.2))
  have hofReal1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ (p.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  have hofReal2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ (p.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_snd
  have hlin1 :
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ I * ((k : ℂ) * p.1 - ω * p.2)) :=
    contDiff_const.mul ((contDiff_const.mul hofReal1).sub (contDiff_const.mul hofReal2))
  have hlin2 :
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ -I * ((k : ℂ) * p.1 - ω * p.2)) :=
    contDiff_const.mul ((contDiff_const.mul hofReal1).sub (contDiff_const.mul hofReal2))
  have hexp : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Complex.exp :=
    Complex.contDiff_exp (𝕜 := ℝ) (n := ((⊤ : ℕ∞) : WithTop ℕ∞))
  have hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q := hexp.comp hlin1
  have hqb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) qb := hexp.comp hlin2
  refine ⟨q, qb, hq, hqb, fun p ↦ ⟨Complex.exp_ne_zero _, Complex.exp_ne_zero _⟩, ?_, ?_⟩
  · intro p
    simp only [q, qb, shiftedParity_apply]
    congr 1
    push_cast
    ring
  · intro p
    have hqbq : qb p * q p = 1 := by
      simp only [q, qb, ← Complex.exp_add]
      convert Complex.exp_zero using 2
      ring
    have hqx_at : ∀ z : ℝ × ℝ, partialX q z = I * (k : ℂ) * q z := fun z ↦ by
      have hid : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 z.1 :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z.1 (hasDerivAt_id z.1)
      have h1 : HasDerivAt (fun y : ℝ ↦ I * ((k : ℂ) * y - ω * z.2)) (I * (k : ℂ)) z.1 := by
        simpa using ((hid.const_mul (k : ℂ)).sub_const (ω * z.2)).const_mul I
      have he := (Complex.hasDerivAt_exp _).scomp z.1 h1
      simpa [q, partialX, Function.comp_def, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc]
        using he.deriv
    have hqx : partialX q p = I * (k : ℂ) * q p := hqx_at p
    have hqxx : partialX (partialX q) p = -((k : ℂ) ^ 2) * q p := by
      have hfn : partialX q = fun z ↦ I * (k : ℂ) * q z := funext hqx_at
      rw [hfn, partialX_const_mul, hqx]
      calc
        I * (k : ℂ) * (I * (k : ℂ) * q p) = (I * I) * ((k : ℂ) ^ 2) * q p := by ring
        _ = -((k : ℂ) ^ 2) * q p := by rw [Complex.I_mul_I]; ring
    have hqt : partialT q p = -I * ω * q p := by
      have hid : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 p.2 :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt p.2 (hasDerivAt_id p.2)
      have h1 : HasDerivAt (fun s : ℝ ↦ I * ((k : ℂ) * p.1 - ω * s)) (-I * ω) p.2 := by
        simpa using (((hid.const_mul ω).const_sub ((k : ℂ) * p.1))).const_mul I
      have he := (Complex.hasDerivAt_exp _).scomp p.2 h1
      simpa [q, partialT, Function.comp_def, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc]
        using he.deriv
    have hqbx_at : ∀ z : ℝ × ℝ, partialX qb z = -I * (k : ℂ) * qb z := fun z ↦ by
      have hid : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 z.1 :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z.1 (hasDerivAt_id z.1)
      have h1 : HasDerivAt (fun y : ℝ ↦ -I * ((k : ℂ) * y - ω * z.2)) (-I * (k : ℂ)) z.1 := by
        simpa using ((hid.const_mul (k : ℂ)).sub_const (ω * z.2)).const_mul (-I)
      have he := (Complex.hasDerivAt_exp _).scomp z.1 h1
      simpa [qb, partialX, Function.comp_def, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc]
        using he.deriv
    have hqbx : partialX qb p = -I * (k : ℂ) * qb p := hqbx_at p
    have hqbxx : partialX (partialX qb) p = -((k : ℂ) ^ 2) * qb p := by
      have hfn : partialX qb = fun z ↦ -I * (k : ℂ) * qb z := funext hqbx_at
      rw [hfn, partialX_const_mul, hqbx]
      calc
        -I * (k : ℂ) * (-I * (k : ℂ) * qb p) = (I * I) * ((k : ℂ) ^ 2) * qb p := by ring
        _ = -((k : ℂ) ^ 2) * qb p := by rw [Complex.I_mul_I]; ring
    have hqbt : partialT qb p = I * ω * qb p := by
      have hid : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 p.2 :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt p.2 (hasDerivAt_id p.2)
      have h1 : HasDerivAt (fun s : ℝ ↦ -I * ((k : ℂ) * p.1 - ω * s)) (I * ω) p.2 := by
        simpa using (((hid.const_mul ω).const_sub ((k : ℂ) * p.1))).const_mul (-I)
      have he := (Complex.hasDerivAt_exp _).scomp p.2 h1
      simpa [qb, partialT, Function.comp_def, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc]
        using he.deriv
    rw [hqbq, hqt, hqxx, hqbt, hqbxx]
    refine ⟨?_, ?_⟩
    · calc
        I * (-I * ω * q p) + -((k : ℂ) ^ 2) * q p - V' 1 * q p
          = -(I * I) * ω * q p - ((k : ℂ) ^ 2 + V' 1) * q p := by ring
        _ = 0 := by rw [Complex.I_mul_I]; simp [ω]
    · calc
        -I * (I * ω * qb p) + -((k : ℂ) ^ 2) * qb p - V' 1 * qb p
          = -(I * I) * ω * qb p - ((k : ℂ) ^ 2 + V' 1) * qb p := by ring
        _ = 0 := by rw [Complex.I_mul_I]; simp [ω]

end Papers.arxiv_2203_14745
