module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Šindelka, Pavel Stránský, Pavel
   Cejnar, "Equations of motion governing the dynamics of the exceptional points of
   parameterically dependent nonhermitian Hamiltonians", arXiv:2212.14804 (v1),
   https://arxiv.org/abs/2212.14804, DOI: https://doi.org/10.1088/1751-8121/acc0ea. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_14804.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Equations of Motion for Exceptional Points

Formalization of Section 2.2 ("Equations of motion for the exceptional points") of Šindelka,
Stránský, and Cejnar (2022), `arXiv:2212.14804v1`, deriving the seven coupled equations of motion
for the binary exceptional-point eigensolution trajectory under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_14804.DifferentiableEPFamily`: a differentiable curve of complex symmetric
  Hamiltonians and `BinaryEPBasis` eigensolutions at `δ : ℝ`.
* `Papers.arxiv_2212_14804.DifferentiableEPFamily.dot_lambda_eom`:
  EOM for $\dot{\lambda}(\delta)$.
* `Papers.arxiv_2212_14804.DifferentiableEPFamily.dot_eigsEP_eom`: EOM for $\dot{\tilde{E}}_m$.
* `Papers.arxiv_2212_14804.DifferentiableEPFamily.dot_eigsOrd_eom`: EOM for $\dot{E}_j$.
* `Papers.arxiv_2212_14804.DifferentiableEPFamily.dot_fEP_eom`: gauge-fixed EOM for $\dot{f}_m$.
* `Papers.arxiv_2212_14804.DifferentiableEPFamily.dot_cEP_eom`, `dot_cOrd_eom`, `dot_bEP_eom`:
  vector EOMs for $|\dot{\tilde{c}}_m)$, $|\dot{c}_j)$, and $|\dot{\tilde{b}}_m)$.
* `Papers.arxiv_2212_14804.DifferentiableEPFamily.exists_gauge_fixing_at` and
  `exists_global_gauge_fixing`: pointwise and global gauge fixing via `BinaryEPBasis.rescale`.
* `Papers.arxiv_2212_14804.DifferentiableEPFamily.ep_equations_of_motion`:
  all seven coupled EOMs.

## Source correspondence

* `jpa-paper.tex:146-156`
* `jpa-paper.tex:258-534` (`\label{H-delta-EVP-M-EPs-dot}`–`\label{dot-b-m-EOM}`)
-/

public section

namespace Papers.arxiv_2212_14804

open scoped Matrix

private lemma hasDerivAt_smul_vec {N : ℕ} {f : ℝ → ℂ} {v : ℝ → Fin N → ℂ}
    {f' : ℂ} {v' : Fin N → ℂ} {δ : ℝ}
    (hf : HasDerivAt f f' δ) (hv : HasDerivAt v v' δ) :
    HasDerivAt (fun t ↦ f t • v t) (f' • v δ + f δ • v') δ := by
  rw [hasDerivAt_pi_iff]
  intro i
  have hvi := (hasDerivAt_pi_iff.mp hv) i
  convert hf.mul hvi using 1

private lemma hasDerivAt_const_dotProduct_zero {N : ℕ} {u v : ℝ → Fin N → ℂ}
    {u' v' : Fin N → ℂ} {δ : ℝ} {c : ℂ}
    (hu : HasDerivAt u u' δ) (hv : HasDerivAt v v' δ) (hconst : ∀ t, u t ⬝ᵥ v t = c) :
    u δ ⬝ᵥ v' + u' ⬝ᵥ v δ = 0 := by
  have h1 : HasDerivAt (fun t ↦ u t ⬝ᵥ v t) (u δ ⬝ᵥ v' + u' ⬝ᵥ v δ) δ :=
    HasDerivAt.dotProduct hu hv
  have h2 : HasDerivAt (fun t ↦ u t ⬝ᵥ v t) 0 δ := by
    have hfun : (fun t ↦ u t ⬝ᵥ v t) = fun _ ↦ c := funext hconst
    rw [hfun]
    exact hasDerivAt_const δ c
  exact h1.unique h2

private lemma hasDerivAt_self_dotProduct_zero {N : ℕ} {u : ℝ → Fin N → ℂ}
    {u' : Fin N → ℂ} {δ : ℝ} {c : ℂ}
    (hu : HasDerivAt u u' δ) (hconst : ∀ t, u t ⬝ᵥ u t = c) :
    u δ ⬝ᵥ u' = 0 := by
  have h := hasDerivAt_const_dotProduct_zero hu hu hconst
  rw [dotProduct_comm u' (u δ)] at h
  have h2 : (2 : ℂ) * (u δ ⬝ᵥ u') = 0 := by
    linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma hasDerivAt_inv_smul_vec {N : ℕ} {g : ℝ → ℂ} {v : ℝ → Fin N → ℂ}
    {g' : ℂ} {v' : Fin N → ℂ} {δ : ℝ} (hg0 : g δ ≠ 0)
    (hg : HasDerivAt g g' δ) (hv : HasDerivAt v v' δ) :
    HasDerivAt (fun t ↦ (g t)⁻¹ • v t)
      ((-g' / g δ ^ 2) • v δ + (g δ)⁻¹ • v') δ :=
  hasDerivAt_smul_vec (hg.inv hg0) hv

private lemma hasDerivAt_cexp_real {u : ℝ → ℂ} {u' : ℂ} {t₀ : ℝ}
    (hu : HasDerivAt u u' t₀) :
    HasDerivAt (fun t ↦ Complex.exp (u t)) (u' * Complex.exp (u t₀)) t₀ := by
  have hexp := ((Complex.hasDerivAt_exp (u t₀)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
    t₀ hu
  simpa [Function.comp_def, smul_eq_mul] using hexp

/-- A differentiable trajectory of complex symmetric Hamiltonians `H (lam t) t` and associated
binary exceptional-point spectral bases `B t` at `t = δ`. -/
structure DifferentiableEPFamily {N M : ℕ} (H : ℂ → ℝ → Matrix (Fin N) (Fin N) ℂ)
    (lam : ℝ → ℂ) (B : ∀ t : ℝ, BinaryEPBasis (N := N) (M := M) (H (lam t) t)) (δ : ℝ) where
  /-- Complex symmetry of `H (lam t) t` along the trajectory. -/
  hSymm : ∀ t, (H (lam t) t).IsSymm
  /-- Partial derivative $\partial_\lambda \hat{H}(\lambda(\delta), \delta)$. -/
  dH_lam : Matrix (Fin N) (Fin N) ℂ
  /-- Partial derivative $\partial_\delta \hat{H}(\lambda(\delta), \delta)$. -/
  dH_delta : Matrix (Fin N) (Fin N) ℂ
  /-- Joint differentiability of `H` at `(lam δ, δ)`. -/
  hPartials : HasPartialsAt H dH_lam dH_delta (lam δ) δ
  /-- Velocity $\dot{\lambda}(\delta)$. -/
  lamDot : ℂ
  /-- Differentiability of `lam` at `δ`. -/
  hLam : HasDerivAt lam lamDot δ
  /-- Derivatives $\dot{\tilde{E}}_m^\delta$ of the EP eigenvalues. -/
  eigsEPDot : Fin M → ℂ
  /-- Differentiability of the EP eigenvalues at `δ`. -/
  hEigsEP : ∀ m, HasDerivAt (fun t ↦ (B t).eigsEP m) (eigsEPDot m) δ
  /-- Derivatives $|\dot{\tilde{c}}_m^\delta)$ of the EP eigenvectors. -/
  cEPDot : Fin M → Fin N → ℂ
  /-- Differentiability of the EP eigenvectors at `δ`. -/
  hCEP : ∀ m, HasDerivAt (fun t ↦ (B t).cEP m) (cEPDot m) δ
  /-- Derivatives $|\dot{\tilde{b}}_m^\delta)$ of the complementary vectors. -/
  bEPDot : Fin M → Fin N → ℂ
  /-- Differentiability of the complementary vectors at `δ`. -/
  hBEP : ∀ m, HasDerivAt (fun t ↦ (B t).bEP m) (bEPDot m) δ
  /-- Derivatives $\dot{f}_m^\delta$ of the complementary coupling scalars. -/
  fEPDot : Fin M → ℂ
  /-- Differentiability of the complementary coupling scalars at `δ`. -/
  hFEP : ∀ m, HasDerivAt (fun t ↦ (B t).fEP m) (fEPDot m) δ
  /-- Derivatives $\dot{E}_j^\delta$ of the ordinary eigenvalues. -/
  eigsOrdDot : Fin (N - 2 * M) → ℂ
  /-- Differentiability of the ordinary eigenvalues at `δ`. -/
  hEigsOrd : ∀ j, HasDerivAt (fun t ↦ (B t).eigsOrd j) (eigsOrdDot j) δ
  /-- Derivatives $|\dot{c}_j^\delta)$ of the ordinary eigenvectors. -/
  cOrdDot : Fin (N - 2 * M) → Fin N → ℂ
  /-- Differentiability of the ordinary eigenvectors at `δ`. -/
  hCOrd : ∀ j, HasDerivAt (fun t ↦ (B t).cOrd j) (cOrdDot j) δ

namespace DifferentiableEPFamily

variable {N M : ℕ} {H : ℂ → ℝ → Matrix (Fin N) (Fin N) ℂ} {lam : ℝ → ℂ}
  {B : ∀ t : ℝ, BinaryEPBasis (N := N) (M := M) (H (lam t) t)} {δ : ℝ}
  (F : DifferentiableEPFamily H lam B δ)

/-- The total Hamiltonian velocity $\hat{V}(\delta) = \dot{\lambda}(\delta)\,\partial_\lambda
\hat{H} + \partial_\delta \hat{H}$ (Eq. `V-delta-def`). -/
def V : Matrix (Fin N) (Fin N) ℂ :=
  F.lamDot • F.dH_lam + F.dH_delta

@[simp]
theorem V_def : F.V = F.lamDot • F.dH_lam + F.dH_delta := by
  rw [V]

/-- Total derivative of $\delta \mapsto \hat{H}(\lambda(\delta), \delta)$ (Eq. `V-delta-def`). -/
theorem hasDerivAt_H : HasDerivAt (fun t ↦ H (lam t) t) F.V δ := by
  rw [V_def]
  exact F.hPartials.comp_hasDerivAt F.hLam

/-- Complex symmetry of $\hat{V}(\delta)$. -/
theorem isSymm_V : F.V.IsSymm :=
  HasDerivAt.isSymm F.hasDerivAt_H F.hSymm

/-- Differentiated EP eigenvalue equation (Eq. `H-delta-EVP-M-EPs-dot`). -/
theorem H_cEP_dot (m : Fin M) :
    F.V *ᵥ (B δ).cEP m + H (lam δ) δ *ᵥ F.cEPDot m =
      F.eigsEPDot m • (B δ).cEP m + (B δ).eigsEP m • F.cEPDot m := by
  have hlhs : HasDerivAt (fun t ↦ H (lam t) t *ᵥ (B t).cEP m)
      (H (lam δ) δ *ᵥ F.cEPDot m + F.V *ᵥ (B δ).cEP m) δ :=
    HasDerivAt.mulVec F.hasDerivAt_H (F.hCEP m)
  have hrhs : HasDerivAt (fun t ↦ H (lam t) t *ᵥ (B t).cEP m)
      (F.eigsEPDot m • (B δ).cEP m + (B δ).eigsEP m • F.cEPDot m) δ := by
    have hfun : (fun t ↦ H (lam t) t *ᵥ (B t).cEP m) =
        fun t ↦ (B t).eigsEP m • (B t).cEP m := funext fun t ↦ (B t).mulVec_cEP m
    rw [hfun]
    exact hasDerivAt_smul_vec (F.hEigsEP m) (F.hCEP m)
  rw [add_comm]
  exact hlhs.unique hrhs

/-- Differentiated ordinary eigenvalue equation (Eq. `H-delta-EVP-ordinary-dot`). -/
theorem H_cOrd_dot (j : Fin (N - 2 * M)) :
    F.V *ᵥ (B δ).cOrd j + H (lam δ) δ *ᵥ F.cOrdDot j =
      F.eigsOrdDot j • (B δ).cOrd j + (B δ).eigsOrd j • F.cOrdDot j := by
  have hlhs : HasDerivAt (fun t ↦ H (lam t) t *ᵥ (B t).cOrd j)
      (H (lam δ) δ *ᵥ F.cOrdDot j + F.V *ᵥ (B δ).cOrd j) δ :=
    HasDerivAt.mulVec F.hasDerivAt_H (F.hCOrd j)
  have hrhs : HasDerivAt (fun t ↦ H (lam t) t *ᵥ (B t).cOrd j)
      (F.eigsOrdDot j • (B δ).cOrd j + (B δ).eigsOrd j • F.cOrdDot j) δ := by
    have hfun : (fun t ↦ H (lam t) t *ᵥ (B t).cOrd j) =
        fun t ↦ (B t).eigsOrd j • (B t).cOrd j := funext fun t ↦ (B t).mulVec_cOrd j
    rw [hfun]
    exact hasDerivAt_smul_vec (F.hEigsOrd j) (F.hCOrd j)
  rw [add_comm]
  exact hlhs.unique hrhs

/-- Differentiated complementary Jordan-chain equation (Eq. `H-delta-EVP-complementary-dot`). -/
theorem H_bEP_dot (m : Fin M) :
    F.V *ᵥ (B δ).bEP m + H (lam δ) δ *ᵥ F.bEPDot m -
      F.eigsEPDot m • (B δ).bEP m - (B δ).eigsEP m • F.bEPDot m =
      F.fEPDot m • (B δ).cEP m + (B δ).fEP m • F.cEPDot m := by
  have hlhs : HasDerivAt (fun t ↦ H (lam t) t *ᵥ (B t).bEP m)
      (H (lam δ) δ *ᵥ F.bEPDot m + F.V *ᵥ (B δ).bEP m) δ :=
    HasDerivAt.mulVec F.hasDerivAt_H (F.hBEP m)
  have hrhs : HasDerivAt (fun t ↦ H (lam t) t *ᵥ (B t).bEP m)
      ((F.eigsEPDot m • (B δ).bEP m + (B δ).eigsEP m • F.bEPDot m) +
        (F.fEPDot m • (B δ).cEP m + (B δ).fEP m • F.cEPDot m)) δ := by
    have hfun : (fun t ↦ H (lam t) t *ᵥ (B t).bEP m) =
        fun t ↦ (B t).eigsEP m • (B t).bEP m + (B t).fEP m • (B t).cEP m :=
      funext fun t ↦ (B t).mulVec_bEP m
    rw [hfun]
    exact (hasDerivAt_smul_vec (F.hEigsEP m) (F.hBEP m)).add
      (hasDerivAt_smul_vec (F.hFEP m) (F.hCEP m))
  have heq := hlhs.unique hrhs
  ext i
  have hi := congrFun heq i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
  linear_combination hi

/-- Self-overlap $(\tilde{c}_m^\delta | \dot{\tilde{c}}_m^\delta) = 0$ (Eq. `overlap-1`). -/
theorem overlap_cEP_self (m : Fin M) : (B δ).cEP m ⬝ᵥ F.cEPDot m = 0 :=
  hasDerivAt_self_dotProduct_zero (F.hCEP m) fun t ↦ (B t).dot_cEP_cEP m m

/-- Vanishing diagonal EP matrix element $(\tilde{c}_m^\delta | \hat{V}(\delta) |
\tilde{c}_m^\delta) = 0$. -/
theorem cEP_V_cEP_eq_zero (m : Fin M) :
    (B δ).cEP m ⬝ᵥ (F.V *ᵥ (B δ).cEP m) = 0 := by
  have h := congrArg (fun v ↦ (B δ).cEP m ⬝ᵥ v) (F.H_cEP_dot m)
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul,
    (B δ).dotProduct_H_cEP (F.hSymm δ), (B δ).dot_cEP_cEP, mul_zero, zero_add] at h
  linear_combination h

/-- Equation of motion for $\dot{\lambda}(\delta)$ (Eq. `dot-lambda-EOM`). -/
theorem dot_lambda_eom (m : Fin M)
    (hden : (B δ).cEP m ⬝ᵥ (F.dH_lam *ᵥ (B δ).cEP m) ≠ 0) :
    F.lamDot =
      -((B δ).cEP m ⬝ᵥ (F.dH_delta *ᵥ (B δ).cEP m)) /
        ((B δ).cEP m ⬝ᵥ (F.dH_lam *ᵥ (B δ).cEP m)) := by
  have h := F.cEP_V_cEP_eq_zero m
  rw [V_def, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul] at h
  rw [eq_div_iff hden]
  linear_combination h

/-- Mode independence of the formula for $\dot{\lambda}(\delta)$. -/
theorem dot_lambda_eom_indep {m m' : Fin M}
    (hden : (B δ).cEP m ⬝ᵥ (F.dH_lam *ᵥ (B δ).cEP m) ≠ 0)
    (hden' : (B δ).cEP m' ⬝ᵥ (F.dH_lam *ᵥ (B δ).cEP m') ≠ 0) :
    -((B δ).cEP m ⬝ᵥ (F.dH_delta *ᵥ (B δ).cEP m)) /
        ((B δ).cEP m ⬝ᵥ (F.dH_lam *ᵥ (B δ).cEP m)) =
      -((B δ).cEP m' ⬝ᵥ (F.dH_delta *ᵥ (B δ).cEP m')) /
        ((B δ).cEP m' ⬝ᵥ (F.dH_lam *ᵥ (B δ).cEP m')) :=
  (F.dot_lambda_eom m hden).symm.trans (F.dot_lambda_eom m' hden')

/-- Overlap $(\tilde{c}_{m'}^\delta | \dot{\tilde{c}}_m^\delta)$ for distinct EP eigenvalues
(Eq. `overlap-2`). -/
theorem overlap_cEP_cEP_ne {m m' : Fin M} (hne : (B δ).eigsEP m ≠ (B δ).eigsEP m') :
    (B δ).cEP m' ⬝ᵥ F.cEPDot m =
      ((B δ).cEP m' ⬝ᵥ (F.V *ᵥ (B δ).cEP m)) / ((B δ).eigsEP m - (B δ).eigsEP m') := by
  have h := congrArg (fun v ↦ (B δ).cEP m' ⬝ᵥ v) (F.H_cEP_dot m)
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul,
    (B δ).dotProduct_H_cEP (F.hSymm δ), (B δ).dot_cEP_cEP, mul_zero, zero_add] at h
  rw [eq_div_iff (sub_ne_zero.mpr hne)]
  linear_combination -h

/-- Equation of motion for $\dot{\tilde{E}}_m^\delta$ (Eq. `dot-E-m-final`). -/
theorem dot_eigsEP_eom (m : Fin M) :
    F.eigsEPDot m = (B δ).bEP m ⬝ᵥ (F.V *ᵥ (B δ).cEP m) := by
  have h := congrArg (fun v ↦ (B δ).bEP m ⬝ᵥ v) (F.H_cEP_dot m)
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul,
    (B δ).dotProduct_H_bEP (F.hSymm δ), F.overlap_cEP_self m, mul_zero, add_zero,
    (B δ).dot_bEP_cEP_self, mul_one] at h
  linear_combination -h

/-- Overlap $(\tilde{b}_{m'}^\delta | \dot{\tilde{c}}_m^\delta)$ for distinct EP eigenvalues
(Eq. `overlap-3`). -/
theorem overlap_bEP_cEP_ne {m m' : Fin M} (hne : (B δ).eigsEP m ≠ (B δ).eigsEP m') :
    (B δ).bEP m' ⬝ᵥ F.cEPDot m =
      ((B δ).bEP m' ⬝ᵥ (F.V *ᵥ (B δ).cEP m)) / ((B δ).eigsEP m - (B δ).eigsEP m') +
        (B δ).fEP m' * (((B δ).cEP m' ⬝ᵥ (F.V *ᵥ (B δ).cEP m)) /
          ((B δ).eigsEP m - (B δ).eigsEP m') ^ 2) := by
  have hm : m' ≠ m := fun heq ↦ hne (congrArg (B δ).eigsEP heq.symm)
  have h := congrArg (fun v ↦ (B δ).bEP m' ⬝ᵥ v) (F.H_cEP_dot m)
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul,
    (B δ).dotProduct_H_bEP (F.hSymm δ), (B δ).dot_bEP_cEP_ne hm, mul_zero, zero_add] at h
  rw [F.overlap_cEP_cEP_ne hne] at h
  have hsub : (B δ).eigsEP m - (B δ).eigsEP m' ≠ 0 := sub_ne_zero.mpr hne
  field_simp [hsub] at h ⊢
  linear_combination -h

/-- Antisymmetry $(\tilde{c}_m^\delta | \dot{\tilde{b}}_{m'}^\delta) =
-(\tilde{b}_{m'}^\delta | \dot{\tilde{c}}_m^\delta)$ (Eqs. `overlap-3b` and `overlap-11`). -/
theorem overlap_cEP_bEP_antisymm (m m' : Fin M) :
    (B δ).cEP m ⬝ᵥ F.bEPDot m' = -((B δ).bEP m' ⬝ᵥ F.cEPDot m) := by
  have h := hasDerivAt_const_dotProduct_zero (F.hCEP m) (F.hBEP m')
    fun t ↦ (B t).dot_cEP_bEP m m'
  rw [dotProduct_comm (F.cEPDot m) ((B δ).bEP m')] at h
  linear_combination h

/-- Overlap $(c_j^\delta | \dot{\tilde{c}}_m^\delta)$ (Eq. `overlap-4`). -/
theorem overlap_cOrd_cEP (j : Fin (N - 2 * M)) (m : Fin M)
    (hne : (B δ).eigsEP m ≠ (B δ).eigsOrd j) :
    (B δ).cOrd j ⬝ᵥ F.cEPDot m =
      ((B δ).cOrd j ⬝ᵥ (F.V *ᵥ (B δ).cEP m)) / ((B δ).eigsEP m - (B δ).eigsOrd j) := by
  have h := congrArg (fun v ↦ (B δ).cOrd j ⬝ᵥ v) (F.H_cEP_dot m)
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul,
    (B δ).dotProduct_H_cOrd (F.hSymm δ), (B δ).dot_cOrd_cEP, mul_zero, zero_add] at h
  rw [eq_div_iff (sub_ne_zero.mpr hne)]
  linear_combination -h

/-- Equation of motion for $\dot{E}_j^\delta$ (Eq. `dot-E-j-final`). -/
theorem dot_eigsOrd_eom (j : Fin (N - 2 * M)) :
    F.eigsOrdDot j = (B δ).cOrd j ⬝ᵥ (F.V *ᵥ (B δ).cOrd j) := by
  have h := congrArg (fun v ↦ (B δ).cOrd j ⬝ᵥ v) (F.H_cOrd_dot j)
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul,
    (B δ).dotProduct_H_cOrd (F.hSymm δ), (B δ).dot_cOrd_cOrd_self, mul_one] at h
  linear_combination -h

/-- Overlap $(c_{j'}^\delta | \dot{c}_j^\delta)$ for distinct ordinary eigenvalues
(Eq. `overlap-5`). -/
theorem overlap_cOrd_cOrd_ne {j j' : Fin (N - 2 * M)}
    (hne : (B δ).eigsOrd j ≠ (B δ).eigsOrd j') :
    (B δ).cOrd j' ⬝ᵥ F.cOrdDot j =
      ((B δ).cOrd j' ⬝ᵥ (F.V *ᵥ (B δ).cOrd j)) / ((B δ).eigsOrd j - (B δ).eigsOrd j') := by
  have hj : j' ≠ j := fun heq ↦ hne (congrArg (B δ).eigsOrd heq.symm)
  have h := congrArg (fun v ↦ (B δ).cOrd j' ⬝ᵥ v) (F.H_cOrd_dot j)
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul,
    (B δ).dotProduct_H_cOrd (F.hSymm δ), (B δ).dot_cOrd_cOrd_ne hj, mul_zero, zero_add] at h
  rw [eq_div_iff (sub_ne_zero.mpr hne)]
  linear_combination -h

/-- Overlap $(\tilde{c}_m^\delta | \dot{c}_j^\delta)$ (Eq. `overlap-6`). -/
theorem overlap_cEP_cOrd (m : Fin M) (j : Fin (N - 2 * M))
    (hne : (B δ).eigsOrd j ≠ (B δ).eigsEP m) :
    (B δ).cEP m ⬝ᵥ F.cOrdDot j =
      ((B δ).cEP m ⬝ᵥ (F.V *ᵥ (B δ).cOrd j)) / ((B δ).eigsOrd j - (B δ).eigsEP m) := by
  have h := congrArg (fun v ↦ (B δ).cEP m ⬝ᵥ v) (F.H_cOrd_dot j)
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul,
    (B δ).dotProduct_H_cEP (F.hSymm δ), (B δ).dot_cEP_cOrd, mul_zero, zero_add] at h
  rw [eq_div_iff (sub_ne_zero.mpr hne)]
  linear_combination -h

/-- Overlap $(\tilde{b}_m^\delta | \dot{c}_j^\delta)$ (Eq. `overlap-7`). -/
theorem overlap_bEP_cOrd (m : Fin M) (j : Fin (N - 2 * M))
    (hne : (B δ).eigsOrd j ≠ (B δ).eigsEP m) :
    (B δ).bEP m ⬝ᵥ F.cOrdDot j =
      ((B δ).bEP m ⬝ᵥ (F.V *ᵥ (B δ).cOrd j)) / ((B δ).eigsOrd j - (B δ).eigsEP m) +
        (B δ).fEP m * (((B δ).cEP m ⬝ᵥ (F.V *ᵥ (B δ).cOrd j)) /
          ((B δ).eigsOrd j - (B δ).eigsEP m) ^ 2) := by
  have h := congrArg (fun v ↦ (B δ).bEP m ⬝ᵥ v) (F.H_cOrd_dot j)
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul,
    (B δ).dotProduct_H_bEP (F.hSymm δ), (B δ).dot_bEP_cOrd, mul_zero, zero_add] at h
  rw [F.overlap_cEP_cOrd m j hne] at h
  have hsub : (B δ).eigsOrd j - (B δ).eigsEP m ≠ 0 := sub_ne_zero.mpr hne
  field_simp [hsub] at h ⊢
  linear_combination -h

/-- Antisymmetry $(c_j^\delta | \dot{\tilde{b}}_m^\delta) =
-(\tilde{b}_m^\delta | \dot{c}_j^\delta)$ (Eq. `overlap-7b`). -/
theorem overlap_cOrd_bEP_antisymm (j : Fin (N - 2 * M)) (m : Fin M) :
    (B δ).cOrd j ⬝ᵥ F.bEPDot m = -((B δ).bEP m ⬝ᵥ F.cOrdDot j) := by
  have h := hasDerivAt_const_dotProduct_zero (F.hCOrd j) (F.hBEP m)
    fun t ↦ (B t).dot_cOrd_bEP j m
  rw [dotProduct_comm (F.cOrdDot j) ((B δ).bEP m)] at h
  linear_combination h

/-- Intermediate identity for $\dot{f}_m^\delta$ prior to gauge fixing
(Eq. `dot-f-m-intermediate`). -/
theorem dot_fEP_intermediate (m : Fin M) :
    (B δ).bEP m ⬝ᵥ (F.V *ᵥ (B δ).bEP m) =
      F.fEPDot m + (B δ).fEP m * ((B δ).bEP m ⬝ᵥ F.cEPDot m) -
        (B δ).fEP m * ((B δ).cEP m ⬝ᵥ F.bEPDot m) := by
  have h := congrArg (fun v ↦ (B δ).bEP m ⬝ᵥ v) (F.H_bEP_dot m)
  simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    (B δ).dotProduct_H_bEP (F.hSymm δ), (B δ).dot_bEP_bEP, (B δ).dot_bEP_cEP_self,
    mul_zero, mul_one, sub_zero] at h
  linear_combination h

/-- Consistency check: alternative expression for $\dot{\tilde{E}}_m^\delta$ obtained by
projecting Eq. `H-delta-EVP-complementary-dot` onto $(\tilde{c}_m^\delta|$. -/
theorem dot_eigsEP_eom_alt (m : Fin M) :
    F.eigsEPDot m = (B δ).cEP m ⬝ᵥ (F.V *ᵥ (B δ).bEP m) := by
  have h := congrArg (fun v ↦ (B δ).cEP m ⬝ᵥ v) (F.H_bEP_dot m)
  simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    (B δ).dotProduct_H_cEP (F.hSymm δ), (B δ).dot_cEP_cEP, (B δ).dot_cEP_bEP_self,
    F.overlap_cEP_self m, mul_zero, mul_one, add_zero] at h
  linear_combination -h

/-- Consistency check: explicit formula for $(\tilde{c}_{m'}^\delta | \dot{\tilde{b}}_m^\delta)$
matching Eqs. `overlap-3` and `overlap-3b`. -/
theorem overlap_cEP_bEP_ne {m m' : Fin M} (hne : (B δ).eigsEP m ≠ (B δ).eigsEP m') :
    (B δ).cEP m' ⬝ᵥ F.bEPDot m =
      ((B δ).cEP m' ⬝ᵥ (F.V *ᵥ (B δ).bEP m)) / ((B δ).eigsEP m - (B δ).eigsEP m') -
        (B δ).fEP m * (((B δ).cEP m' ⬝ᵥ (F.V *ᵥ (B δ).cEP m)) /
          ((B δ).eigsEP m - (B δ).eigsEP m') ^ 2) := by
  rw [F.overlap_cEP_bEP_antisymm m' m, F.overlap_bEP_cEP_ne hne.symm]
  have hV1 : (B δ).bEP m ⬝ᵥ (F.V *ᵥ (B δ).cEP m') = (B δ).cEP m' ⬝ᵥ (F.V *ᵥ (B δ).bEP m) :=
    F.isSymm_V.dotProduct_mulVec_comm
  have hV2 : (B δ).cEP m ⬝ᵥ (F.V *ᵥ (B δ).cEP m') = (B δ).cEP m' ⬝ᵥ (F.V *ᵥ (B δ).cEP m) :=
    F.isSymm_V.dotProduct_mulVec_comm
  rw [hV1, hV2]
  have hsub : (B δ).eigsEP m - (B δ).eigsEP m' ≠ 0 := sub_ne_zero.mpr hne
  have hsub' : (B δ).eigsEP m' - (B δ).eigsEP m ≠ 0 := sub_ne_zero.mpr hne.symm
  field_simp [hsub, hsub']
  ring

/-- Consistency check: explicit formula for $(c_j^\delta | \dot{\tilde{b}}_m^\delta)$ matching
Eqs. `overlap-7` and `overlap-7b`. -/
theorem overlap_cOrd_bEP (j : Fin (N - 2 * M)) (m : Fin M)
    (hne : (B δ).eigsEP m ≠ (B δ).eigsOrd j) :
    (B δ).cOrd j ⬝ᵥ F.bEPDot m =
      ((B δ).cOrd j ⬝ᵥ (F.V *ᵥ (B δ).bEP m)) / ((B δ).eigsEP m - (B δ).eigsOrd j) -
        (B δ).fEP m * (((B δ).cOrd j ⬝ᵥ (F.V *ᵥ (B δ).cEP m)) /
          ((B δ).eigsEP m - (B δ).eigsOrd j) ^ 2) := by
  rw [F.overlap_cOrd_bEP_antisymm j m, F.overlap_bEP_cOrd m j hne.symm]
  have hV1 : (B δ).bEP m ⬝ᵥ (F.V *ᵥ (B δ).cOrd j) = (B δ).cOrd j ⬝ᵥ (F.V *ᵥ (B δ).bEP m) :=
    F.isSymm_V.dotProduct_mulVec_comm
  have hV2 : (B δ).cEP m ⬝ᵥ (F.V *ᵥ (B δ).cOrd j) = (B δ).cOrd j ⬝ᵥ (F.V *ᵥ (B δ).cEP m) :=
    F.isSymm_V.dotProduct_mulVec_comm
  rw [hV1, hV2]
  have hsub : (B δ).eigsEP m - (B δ).eigsOrd j ≠ 0 := sub_ne_zero.mpr hne
  have hsub' : (B δ).eigsOrd j - (B δ).eigsEP m ≠ 0 := sub_ne_zero.mpr hne.symm
  field_simp [hsub, hsub']
  ring

/-- Overlap $(\tilde{b}_{m'}^\delta | \dot{\tilde{b}}_m^\delta)$ for distinct EP eigenvalues
(Eq. `overlap-8`). -/
theorem overlap_bEP_bEP_ne {m m' : Fin M} (hne : (B δ).eigsEP m ≠ (B δ).eigsEP m') :
    (B δ).bEP m' ⬝ᵥ F.bEPDot m =
      ((B δ).bEP m' ⬝ᵥ (F.V *ᵥ (B δ).bEP m)) / ((B δ).eigsEP m - (B δ).eigsEP m') +
        (B δ).fEP m' * (((B δ).cEP m' ⬝ᵥ (F.V *ᵥ (B δ).bEP m)) /
          ((B δ).eigsEP m - (B δ).eigsEP m') ^ 2) -
        (B δ).fEP m * (((B δ).bEP m' ⬝ᵥ (F.V *ᵥ (B δ).cEP m)) /
          ((B δ).eigsEP m - (B δ).eigsEP m') ^ 2) -
        2 * (B δ).fEP m * (B δ).fEP m' * (((B δ).cEP m' ⬝ᵥ (F.V *ᵥ (B δ).cEP m)) /
          ((B δ).eigsEP m - (B δ).eigsEP m') ^ 3) := by
  have hm : m' ≠ m := fun heq ↦ hne (congrArg (B δ).eigsEP heq.symm)
  have h := congrArg (fun v ↦ (B δ).bEP m' ⬝ᵥ v) (F.H_bEP_dot m)
  simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    (B δ).dotProduct_H_bEP (F.hSymm δ), (B δ).dot_bEP_bEP, (B δ).dot_bEP_cEP_ne hm,
    mul_zero, sub_zero, zero_add] at h
  rw [F.overlap_cEP_bEP_ne hne, F.overlap_bEP_cEP_ne hne] at h
  have hsub : (B δ).eigsEP m - (B δ).eigsEP m' ≠ 0 := sub_ne_zero.mpr hne
  field_simp [hsub] at h ⊢
  linear_combination -h

/-- Self-overlap $(c_j^\delta | \dot{c}_j^\delta) = 0$ (Eq. `overlap-9`). -/
theorem overlap_cOrd_self (j : Fin (N - 2 * M)) : (B δ).cOrd j ⬝ᵥ F.cOrdDot j = 0 :=
  hasDerivAt_self_dotProduct_zero (F.hCOrd j) fun t ↦ (B t).dot_cOrd_cOrd_self j

/-- Self-overlap $(\tilde{b}_m^\delta | \dot{\tilde{b}}_m^\delta) = 0$ (Eq. `overlap-10`). -/
theorem overlap_bEP_self (m : Fin M) : (B δ).bEP m ⬝ᵥ F.bEPDot m = 0 :=
  hasDerivAt_self_dotProduct_zero (F.hBEP m) fun t ↦ (B t).dot_bEP_bEP m m

/-- Diagonal antisymmetry $(\tilde{b}_m^\delta | \dot{\tilde{c}}_m^\delta) =
-(\tilde{c}_m^\delta | \dot{\tilde{b}}_m^\delta)$ (Eq. `overlap-11`). -/
theorem overlap_bEP_cEP_self_antisymm (m : Fin M) :
    (B δ).bEP m ⬝ᵥ F.cEPDot m = -((B δ).cEP m ⬝ᵥ F.bEPDot m) := by
  rw [F.overlap_cEP_bEP_antisymm m m, neg_neg]

/-- Transformation of $(\tilde{b}_m^\delta | \dot{\tilde{c}}_m^\delta)$ under differentiable
nonvanishing rescaling `g : ℝ → ℂ` (Eqs. `rescalings` and `overlap-12`). -/
theorem rescale_bEP_dot_cEP (m : Fin M) {g : ℝ → ℂ} {g' : ℂ}
    (hg0 : g δ ≠ 0) (hg : HasDerivAt g g' δ) :
    HasDerivAt (fun t ↦ g t • (B t).cEP m) (g' • (B δ).cEP m + g δ • F.cEPDot m) δ ∧
      ((g δ)⁻¹ • (B δ).bEP m) ⬝ᵥ (g' • (B δ).cEP m + g δ • F.cEPDot m) =
        g' / g δ + (B δ).bEP m ⬝ᵥ F.cEPDot m := by
  refine ⟨hasDerivAt_smul_vec hg (F.hCEP m), ?_⟩
  rw [dotProduct_add, smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
    (B δ).dot_bEP_cEP_self, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one,
    ← mul_assoc, inv_mul_cancel₀ hg0, one_mul, div_eq_inv_mul]

/-- Pointwise gauge fixing (Eq. `overlap-12`): there exists a smooth nonvanishing rescaling
`g : ℝ → ℂ` making both diagonal biorthogonal overlaps vanish at `δ`. -/
theorem exists_gauge_fixing_at (m : Fin M) :
    ∃ (g : ℝ → ℂ) (hg : ∀ t, g t ≠ 0) (g' : ℂ),
      HasDerivAt g g' δ ∧
      HasDerivAt (fun t ↦ ((B t).rescale (fun _ ↦ g t) (fun _ ↦ hg t)).cEP m)
        (g' • (B δ).cEP m + g δ • F.cEPDot m) δ ∧
      HasDerivAt (fun t ↦ ((B t).rescale (fun _ ↦ g t) (fun _ ↦ hg t)).bEP m)
        ((-g' / g δ ^ 2) • (B δ).bEP m + (g δ)⁻¹ • F.bEPDot m) δ ∧
      ((B δ).rescale (fun _ ↦ g δ) (fun _ ↦ hg δ)).bEP m ⬝ᵥ
        (g' • (B δ).cEP m + g δ • F.cEPDot m) = 0 ∧
      ((B δ).rescale (fun _ ↦ g δ) (fun _ ↦ hg δ)).cEP m ⬝ᵥ
        ((-g' / g δ ^ 2) • (B δ).bEP m + (g δ)⁻¹ • F.bEPDot m) = 0 := by
  set α : ℂ := (B δ).bEP m ⬝ᵥ F.cEPDot m
  let g : ℝ → ℂ := fun t ↦ Complex.exp (-(((t - δ : ℝ) : ℂ) * α))
  have hg : ∀ t, g t ≠ 0 := fun t ↦ Complex.exp_ne_zero _
  have hinner : HasDerivAt (fun t : ℝ ↦ -(((t - δ : ℝ) : ℂ) * α)) (-α) δ := by
    have hreal : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 δ := by
      convert Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt δ (hasDerivAt_id δ) using 1
      · ext; rfl
      · simp
    have hmul : HasDerivAt (fun t : ℝ ↦ ((t : ℂ) - (δ : ℂ)) * α) (1 * α) δ :=
      (hreal.sub_const (δ : ℂ)).mul_const α
    have hfun : (fun t : ℝ ↦ -(((t - δ : ℝ) : ℂ) * α)) =
        fun t : ℝ ↦ -(((t : ℂ) - (δ : ℂ)) * α) := by
      ext t
      rw [Complex.ofReal_sub]
    rw [hfun]
    convert hmul.neg using 1
    ring
  have hg' : HasDerivAt g (-α * g δ) δ := hasDerivAt_cexp_real hinner
  refine ⟨g, hg, -α * g δ, hg', ?_, ?_, ?_, ?_⟩
  · simpa [BinaryEPBasis.rescale_cEP] using hasDerivAt_smul_vec hg' (F.hCEP m)
  · simpa [BinaryEPBasis.rescale_bEP] using hasDerivAt_inv_smul_vec (hg δ) hg' (F.hBEP m)
  · rw [BinaryEPBasis.rescale_bEP]
    have h := (F.rescale_bEP_dot_cEP m (hg δ) hg').2
    rw [h, mul_div_cancel_right₀ (-α) (hg δ), neg_add_cancel]
  · rw [BinaryEPBasis.rescale_cEP, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_dotProduct, dotProduct_smul, (B δ).dot_cEP_bEP_self, F.overlap_cEP_bEP_antisymm m m]
    have hg0 : g δ ≠ 0 := hg δ
    simp only [smul_eq_mul, mul_one]
    field_simp [hg0]
    ring

/-- Global gauge fixing (Eq. `overlap-12`): when `t ↦ (B t).bEP m ⬝ᵥ cEPDot t` is continuous,
`g t = Complex.exp (-∫ s in 0..t, (B s).bEP m ⬝ᵥ cEPDot s)` defines a global nonvanishing
rescaling satisfying both diagonal gauge conditions for all `t : ℝ` simultaneously. -/
theorem exists_global_gauge_fixing {N M : ℕ} {H : ℂ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    {lam : ℝ → ℂ} {B : ∀ t : ℝ, BinaryEPBasis (N := N) (M := M) (H (lam t) t)}
    (m : Fin M) {cEPDot bEPDot : ℝ → Fin N → ℂ}
    (hCEP : ∀ t, HasDerivAt (fun s ↦ (B s).cEP m) (cEPDot t) t)
    (hBEP : ∀ t, HasDerivAt (fun s ↦ (B s).bEP m) (bEPDot t) t)
    (hCont : Continuous (fun t ↦ (B t).bEP m ⬝ᵥ cEPDot t)) :
    ∃ (g : ℝ → ℂ) (hg : ∀ t, g t ≠ 0),
      ∀ t,
        let α := (B t).bEP m ⬝ᵥ cEPDot t
        let g' := -α * g t
        HasDerivAt g g' t ∧
        HasDerivAt (fun s ↦ ((B s).rescale (fun _ ↦ g s) (fun _ ↦ hg s)).cEP m)
          (g' • (B t).cEP m + g t • cEPDot t) t ∧
        HasDerivAt (fun s ↦ ((B s).rescale (fun _ ↦ g s) (fun _ ↦ hg s)).bEP m)
          ((-g' / g t ^ 2) • (B t).bEP m + (g t)⁻¹ • bEPDot t) t ∧
        ((B t).rescale (fun _ ↦ g t) (fun _ ↦ hg t)).bEP m ⬝ᵥ
          (g' • (B t).cEP m + g t • cEPDot t) = 0 ∧
        ((B t).rescale (fun _ ↦ g t) (fun _ ↦ hg t)).cEP m ⬝ᵥ
          ((-g' / g t ^ 2) • (B t).bEP m + (g t)⁻¹ • bEPDot t) = 0 := by
  let α : ℝ → ℂ := fun t ↦ (B t).bEP m ⬝ᵥ cEPDot t
  let g : ℝ → ℂ := fun t ↦ Complex.exp (-∫ s in (0 : ℝ)..t, α s)
  have hg : ∀ t, g t ≠ 0 := fun t ↦ Complex.exp_ne_zero _
  refine ⟨g, hg, fun t ↦ ?_⟩
  have hint : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, α s) (α t) t :=
    intervalIntegral.integral_hasDerivAt_right
      (hCont.intervalIntegrable 0 t)
      (hCont.stronglyMeasurable.stronglyMeasurableAtFilter)
      hCont.continuousAt
  have hg' : HasDerivAt g (-α t * g t) t := hasDerivAt_cexp_real hint.neg
  have hanti : (B t).cEP m ⬝ᵥ bEPDot t = -α t := by
    have h := hasDerivAt_const_dotProduct_zero (hCEP t) (hBEP t)
      fun s ↦ (B s).dot_cEP_bEP m m
    rw [dotProduct_comm (cEPDot t) ((B t).bEP m)] at h
    linear_combination h
  refine ⟨hg', ?_, ?_, ?_, ?_⟩
  · simpa [BinaryEPBasis.rescale_cEP] using hasDerivAt_smul_vec hg' (hCEP t)
  · simpa [BinaryEPBasis.rescale_bEP] using hasDerivAt_inv_smul_vec (hg t) hg' (hBEP t)
  · rw [BinaryEPBasis.rescale_bEP, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_dotProduct, dotProduct_smul, (B t).dot_bEP_cEP_self]
    have hg0 : g t ≠ 0 := hg t
    simp only [smul_eq_mul, mul_one]
    field_simp [hg0]
    ring
  · rw [BinaryEPBasis.rescale_cEP, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_dotProduct, dotProduct_smul, (B t).dot_cEP_bEP_self, hanti]
    have hg0 : g t ≠ 0 := hg t
    simp only [smul_eq_mul, mul_one]
    field_simp [hg0]
    ring

/-- Gauge-fixed equation of motion for $\dot{f}_m^\delta$ (Eq. `dot-f-m-EOM`). -/
theorem dot_fEP_eom (m : Fin M) (hgauge : (B δ).bEP m ⬝ᵥ F.cEPDot m = 0) :
    F.fEPDot m = (B δ).bEP m ⬝ᵥ (F.V *ᵥ (B δ).bEP m) := by
  have h := F.dot_fEP_intermediate m
  rw [F.overlap_cEP_bEP_antisymm m m, hgauge] at h
  linear_combination -h

/-- Vector equation of motion for $|\dot{\tilde{c}}_m^\delta)$ (Eq. `dot-c-m-EOM`). -/
theorem dot_cEP_eom (m : Fin M)
    (hEP_dist : ∀ m', m' ≠ m → (B δ).eigsEP m ≠ (B δ).eigsEP m')
    (hDisj : ∀ j, (B δ).eigsEP m ≠ (B δ).eigsOrd j)
    (hgauge : (B δ).bEP m ⬝ᵥ F.cEPDot m = 0) :
    F.cEPDot m =
      (∑ j, (((B δ).cOrd j ⬝ᵥ (F.V *ᵥ (B δ).cEP m)) /
          ((B δ).eigsEP m - (B δ).eigsOrd j)) • (B δ).cOrd j) +
      (∑ m' ∈ Finset.univ.erase m,
        (((B δ).bEP m' ⬝ᵥ (F.V *ᵥ (B δ).cEP m)) /
          ((B δ).eigsEP m - (B δ).eigsEP m')) • (B δ).cEP m') +
      (∑ m' ∈ Finset.univ.erase m,
        ((B δ).fEP m' * (((B δ).cEP m' ⬝ᵥ (F.V *ᵥ (B δ).cEP m)) /
          ((B δ).eigsEP m - (B δ).eigsEP m') ^ 2)) • (B δ).cEP m') +
      (∑ m' ∈ Finset.univ.erase m,
        (((B δ).cEP m' ⬝ᵥ (F.V *ᵥ (B δ).cEP m)) /
          ((B δ).eigsEP m - (B δ).eigsEP m')) • (B δ).bEP m') := by
  conv_lhs => rw [(B δ).closure_mulVec (F.cEPDot m)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), hgauge, F.overlap_cEP_self m,
    zero_smul, zero_smul, add_zero, zero_add]
  rw [add_assoc, add_assoc]
  congr 1
  · exact Finset.sum_congr rfl fun j _ ↦ by rw [F.overlap_cOrd_cEP j m (hDisj j)]
  · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m' hm' ↦ ?_
    have hne := hEP_dist m' (Finset.ne_of_mem_erase hm')
    rw [F.overlap_bEP_cEP_ne hne, F.overlap_cEP_cEP_ne hne, add_smul, add_assoc]

/-- Vector equation of motion for $|\dot{c}_j^\delta)$ (Eq. `dot-c-j-EOM`). -/
theorem dot_cOrd_eom (j : Fin (N - 2 * M))
    (hOrd_dist : ∀ j', j' ≠ j → (B δ).eigsOrd j ≠ (B δ).eigsOrd j')
    (hDisj : ∀ m, (B δ).eigsOrd j ≠ (B δ).eigsEP m) :
    F.cOrdDot j =
      (∑ j' ∈ Finset.univ.erase j,
        (((B δ).cOrd j' ⬝ᵥ (F.V *ᵥ (B δ).cOrd j)) /
          ((B δ).eigsOrd j - (B δ).eigsOrd j')) • (B δ).cOrd j') +
      (∑ m, (((B δ).bEP m ⬝ᵥ (F.V *ᵥ (B δ).cOrd j)) /
          ((B δ).eigsOrd j - (B δ).eigsEP m)) • (B δ).cEP m) +
      (∑ m, ((B δ).fEP m * (((B δ).cEP m ⬝ᵥ (F.V *ᵥ (B δ).cOrd j)) /
          ((B δ).eigsOrd j - (B δ).eigsEP m) ^ 2)) • (B δ).cEP m) +
      (∑ m, (((B δ).cEP m ⬝ᵥ (F.V *ᵥ (B δ).cOrd j)) /
          ((B δ).eigsOrd j - (B δ).eigsEP m)) • (B δ).bEP m) := by
  conv_lhs => rw [(B δ).closure_mulVec (F.cOrdDot j)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), F.overlap_cOrd_self j, zero_smul, zero_add]
  rw [add_assoc, add_assoc]
  congr 1
  · refine Finset.sum_congr rfl fun j' hj' ↦ ?_
    rw [F.overlap_cOrd_cOrd_ne (hOrd_dist j' (Finset.ne_of_mem_erase hj'))]
  · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [F.overlap_bEP_cOrd m j (hDisj m), F.overlap_cEP_cOrd m j (hDisj m), add_smul, add_assoc]

/-- Vector equation of motion for $|\dot{\tilde{b}}_m^\delta)$ (Eq. `dot-b-m-EOM`). -/
theorem dot_bEP_eom (m : Fin M)
    (hEP_dist : ∀ m', m' ≠ m → (B δ).eigsEP m ≠ (B δ).eigsEP m')
    (hDisj : ∀ j, (B δ).eigsEP m ≠ (B δ).eigsOrd j)
    (hgauge : (B δ).bEP m ⬝ᵥ F.cEPDot m = 0) :
    F.bEPDot m =
      (∑ j, (((B δ).cOrd j ⬝ᵥ (F.V *ᵥ (B δ).bEP m)) /
          ((B δ).eigsEP m - (B δ).eigsOrd j)) • (B δ).cOrd j) -
      (B δ).fEP m • (∑ j, (((B δ).cOrd j ⬝ᵥ (F.V *ᵥ (B δ).cEP m)) /
          ((B δ).eigsEP m - (B δ).eigsOrd j) ^ 2) • (B δ).cOrd j) +
      (∑ m' ∈ Finset.univ.erase m,
        (((B δ).bEP m' ⬝ᵥ (F.V *ᵥ (B δ).bEP m)) /
          ((B δ).eigsEP m - (B δ).eigsEP m')) • (B δ).cEP m') +
      (∑ m' ∈ Finset.univ.erase m,
        ((B δ).fEP m' * (((B δ).cEP m' ⬝ᵥ (F.V *ᵥ (B δ).bEP m)) /
          ((B δ).eigsEP m - (B δ).eigsEP m') ^ 2)) • (B δ).cEP m') -
      (∑ m' ∈ Finset.univ.erase m,
        ((B δ).fEP m * (((B δ).bEP m' ⬝ᵥ (F.V *ᵥ (B δ).cEP m)) /
          ((B δ).eigsEP m - (B δ).eigsEP m') ^ 2)) • (B δ).cEP m') -
      (∑ m' ∈ Finset.univ.erase m,
        (2 * (B δ).fEP m * (B δ).fEP m' * (((B δ).cEP m' ⬝ᵥ (F.V *ᵥ (B δ).cEP m)) /
          ((B δ).eigsEP m - (B δ).eigsEP m') ^ 3)) • (B δ).cEP m') +
      (∑ m' ∈ Finset.univ.erase m,
        (((B δ).cEP m' ⬝ᵥ (F.V *ᵥ (B δ).bEP m)) /
          ((B δ).eigsEP m - (B δ).eigsEP m')) • (B δ).bEP m') -
      (B δ).fEP m • (∑ m' ∈ Finset.univ.erase m,
        (((B δ).cEP m' ⬝ᵥ (F.V *ᵥ (B δ).cEP m)) /
          ((B δ).eigsEP m - (B δ).eigsEP m') ^ 2) • (B δ).bEP m') := by
  have hcb_self : (B δ).cEP m ⬝ᵥ F.bEPDot m = 0 := by
    rw [F.overlap_cEP_bEP_antisymm m m, hgauge, neg_zero]
  conv_lhs => rw [(B δ).closure_mulVec (F.bEPDot m)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), F.overlap_bEP_self m, hcb_self,
    zero_smul, zero_smul, add_zero, zero_add]
  have hord : ∑ j, ((B δ).cOrd j ⬝ᵥ F.bEPDot m) • (B δ).cOrd j =
      (∑ j, (((B δ).cOrd j ⬝ᵥ (F.V *ᵥ (B δ).bEP m)) /
          ((B δ).eigsEP m - (B δ).eigsOrd j)) • (B δ).cOrd j) -
      (B δ).fEP m • (∑ j, (((B δ).cOrd j ⬝ᵥ (F.V *ᵥ (B δ).cEP m)) /
          ((B δ).eigsEP m - (B δ).eigsOrd j) ^ 2) • (B δ).cOrd j) := by
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [F.overlap_cOrd_bEP j m (hDisj j), sub_smul, smul_smul]
  rw [hord]
  have hstep : ∀ (a b c d e f g : Fin N → ℂ),
      a + (b + c - d - e + f - g) = a + b + c - d - e + f - g := by
    intro a b c d e f g; ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
  rw [← hstep]
  congr 1
  rw [Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m' hm' ↦ ?_
  have hne := hEP_dist m' (Finset.ne_of_mem_erase hm')
  rw [F.overlap_bEP_bEP_ne hne, F.overlap_cEP_bEP_ne hne, smul_smul]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Summary theorem bundling all seven coupled equations of motion for the binary EP eigensolution
entities (Eqs. `dot-lambda-EOM`, `dot-E-m-final`, `dot-E-j-final`, `dot-f-m-EOM`, `dot-c-m-EOM`,
`dot-c-j-EOM`, `dot-b-m-EOM`). -/
theorem ep_equations_of_motion
    (hEP_inj : Function.Injective (B δ).eigsEP)
    (hOrd_inj : Function.Injective (B δ).eigsOrd)
    (hDisj : ∀ m j, (B δ).eigsEP m ≠ (B δ).eigsOrd j)
    (hgauge : ∀ m, (B δ).bEP m ⬝ᵥ F.cEPDot m = 0) :
    (∀ m, (B δ).cEP m ⬝ᵥ (F.dH_lam *ᵥ (B δ).cEP m) ≠ 0 →
      F.lamDot = -((B δ).cEP m ⬝ᵥ (F.dH_delta *ᵥ (B δ).cEP m)) /
        ((B δ).cEP m ⬝ᵥ (F.dH_lam *ᵥ (B δ).cEP m))) ∧
    (∀ m, F.eigsEPDot m = (B δ).bEP m ⬝ᵥ (F.V *ᵥ (B δ).cEP m)) ∧
    (∀ j, F.eigsOrdDot j = (B δ).cOrd j ⬝ᵥ (F.V *ᵥ (B δ).cOrd j)) ∧
    (∀ m, F.fEPDot m = (B δ).bEP m ⬝ᵥ (F.V *ᵥ (B δ).bEP m)) ∧
    (∀ m, F.cEPDot m =
      (∑ j, (((B δ).cOrd j ⬝ᵥ (F.V *ᵥ (B δ).cEP m)) /
          ((B δ).eigsEP m - (B δ).eigsOrd j)) • (B δ).cOrd j) +
      (∑ m' ∈ Finset.univ.erase m,
        (((B δ).bEP m' ⬝ᵥ (F.V *ᵥ (B δ).cEP m)) /
          ((B δ).eigsEP m - (B δ).eigsEP m')) • (B δ).cEP m') +
      (∑ m' ∈ Finset.univ.erase m,
        ((B δ).fEP m' * (((B δ).cEP m' ⬝ᵥ (F.V *ᵥ (B δ).cEP m)) /
          ((B δ).eigsEP m - (B δ).eigsEP m') ^ 2)) • (B δ).cEP m') +
      (∑ m' ∈ Finset.univ.erase m,
        (((B δ).cEP m' ⬝ᵥ (F.V *ᵥ (B δ).cEP m)) /
          ((B δ).eigsEP m - (B δ).eigsEP m')) • (B δ).bEP m')) ∧
    (∀ j, F.cOrdDot j =
      (∑ j' ∈ Finset.univ.erase j,
        (((B δ).cOrd j' ⬝ᵥ (F.V *ᵥ (B δ).cOrd j)) /
          ((B δ).eigsOrd j - (B δ).eigsOrd j')) • (B δ).cOrd j') +
      (∑ m, (((B δ).bEP m ⬝ᵥ (F.V *ᵥ (B δ).cOrd j)) /
          ((B δ).eigsOrd j - (B δ).eigsEP m)) • (B δ).cEP m) +
      (∑ m, ((B δ).fEP m * (((B δ).cEP m ⬝ᵥ (F.V *ᵥ (B δ).cOrd j)) /
          ((B δ).eigsOrd j - (B δ).eigsEP m) ^ 2)) • (B δ).cEP m) +
      (∑ m, (((B δ).cEP m ⬝ᵥ (F.V *ᵥ (B δ).cOrd j)) /
          ((B δ).eigsOrd j - (B δ).eigsEP m)) • (B δ).bEP m)) ∧
    (∀ m, F.bEPDot m =
      (∑ j, (((B δ).cOrd j ⬝ᵥ (F.V *ᵥ (B δ).bEP m)) /
          ((B δ).eigsEP m - (B δ).eigsOrd j)) • (B δ).cOrd j) -
      (B δ).fEP m • (∑ j, (((B δ).cOrd j ⬝ᵥ (F.V *ᵥ (B δ).cEP m)) /
          ((B δ).eigsEP m - (B δ).eigsOrd j) ^ 2) • (B δ).cOrd j) +
      (∑ m' ∈ Finset.univ.erase m,
        (((B δ).bEP m' ⬝ᵥ (F.V *ᵥ (B δ).bEP m)) /
          ((B δ).eigsEP m - (B δ).eigsEP m')) • (B δ).cEP m') +
      (∑ m' ∈ Finset.univ.erase m,
        ((B δ).fEP m' * (((B δ).cEP m' ⬝ᵥ (F.V *ᵥ (B δ).bEP m)) /
          ((B δ).eigsEP m - (B δ).eigsEP m') ^ 2)) • (B δ).cEP m') -
      (∑ m' ∈ Finset.univ.erase m,
        ((B δ).fEP m * (((B δ).bEP m' ⬝ᵥ (F.V *ᵥ (B δ).cEP m)) /
          ((B δ).eigsEP m - (B δ).eigsEP m') ^ 2)) • (B δ).cEP m') -
      (∑ m' ∈ Finset.univ.erase m,
        (2 * (B δ).fEP m * (B δ).fEP m' * (((B δ).cEP m' ⬝ᵥ (F.V *ᵥ (B δ).cEP m)) /
          ((B δ).eigsEP m - (B δ).eigsEP m') ^ 3)) • (B δ).cEP m') +
      (∑ m' ∈ Finset.univ.erase m,
        (((B δ).cEP m' ⬝ᵥ (F.V *ᵥ (B δ).bEP m)) /
          ((B δ).eigsEP m - (B δ).eigsEP m')) • (B δ).bEP m') -
      (B δ).fEP m • (∑ m' ∈ Finset.univ.erase m,
        (((B δ).cEP m' ⬝ᵥ (F.V *ᵥ (B δ).cEP m)) /
          ((B δ).eigsEP m - (B δ).eigsEP m') ^ 2) • (B δ).bEP m')) :=
  ⟨fun m hden ↦ F.dot_lambda_eom m hden, F.dot_eigsEP_eom, F.dot_eigsOrd_eom,
    fun m ↦ F.dot_fEP_eom m (hgauge m),
    fun m ↦ F.dot_cEP_eom m (fun _ hm' ↦ hEP_inj.ne hm'.symm) (hDisj m) (hgauge m),
    fun j ↦ F.dot_cOrd_eom j (fun _ hj' ↦ hOrd_inj.ne hj'.symm) (fun m ↦ (hDisj m j).symm),
    fun m ↦ F.dot_bEP_eom m (fun _ hm' ↦ hEP_inj.ne hm'.symm) (hDisj m) (hgauge m)⟩

end DifferentiableEPFamily

end Papers.arxiv_2212_14804
