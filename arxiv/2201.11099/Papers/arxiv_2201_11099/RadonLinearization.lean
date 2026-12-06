module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, "On the behavior of
   multidimensional axisymmetric solutions of the repulsive Euler-Poisson equations",
   arXiv:2201.11099v2, https://arxiv.org/abs/2201.11099, DOI:
   https://doi.org/10.1016/j.physd.2022.133578. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Floquet
public import PaperLib.Analysis.ODE.MatrixRiccati
public import Papers.arxiv_2201_11099.Characteristics

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Radon Linearization, Hill Equation Reduction, and Secular Blow-Up Mechanism

Sections 4–5 (`Radial_EP_5.tex`, `arXiv:2201.11099v2`): Theorem 2 (Radon lemma, lines 592–620),
vector Riccati/linear/Hill reductions (Eqs. (21)–(24), (40)–(41)), periodic Hill solution `z(t)`
with `z(T) = 1` and discriminant `2`, and finite-time blow-up (`T'(G_+) ≠ 0`).

## Main declarations

* `radonLemma_matrixRiccati`, `radonLemma_matrixRiccati_iff_on_Icc`,
  `radonLemma_matrixRiccati_eqOn_Icc`: Theorem 2 (Radon lemma, `Radial_EP_5.tex:592-620`) recalled
  from `PaperLib.Analysis.ODE.MatrixRiccati`.
* `IsUVSolOn`, `radonSysMat`, `IsRadonCharSolOn`, `IsRadonCharSol`, `charHillCoeff`,
  `hillTransformP`: Riccati/linear/Hill reductions (Eqs. (21), (24), (40)).
* `hillFundamentalZ`, `periodic_hillFundamentalZ`, `hillFundamentalZ_period_eq_one`,
  `not_hillFundamentalZ_period_gt_one`, `hillDiscriminant_radon_eq_two`: proof that `z(T) = 1`
  and Hill discriminant equals `2` identically.
* `exists_pos_radon_q_eq_zero_of_deriv_ampPeriod_ne_zero`,
  `not_exists_isUVSolOn_Ici_of_deriv_ampPeriod_ne_zero`: secular linear growth and finite-time
  zero of `q(t)` whenever `T'(G_+) ≠ 0`.
-/
namespace Papers.arxiv_2201_11099
public noncomputable section
open Filter MeasureTheory Set Topology
open scoped ContDiff Matrix Matrix.Norms.Operator

/-! ### 1. The Radon Lemma (Theorem 2, Eqs. (22)–(23)) -/

section RadonLemma
variable {m n : Type*} [Fintype m] [Fintype n] {M₁₁ : ℝ → Matrix n n ℝ}
  {M₁₂ : ℝ → Matrix n m ℝ} {M₂₁ : ℝ → Matrix m n ℝ} {M₂₂ : ℝ → Matrix m m ℝ}

/-- **The Radon Lemma (Theorem 2, forward)**: `P * Q⁻¹` solves Eq. (22) on `S`. -/
theorem radonLemma_matrixRiccati [DecidableEq n] {Q : ℝ → Matrix n n ℝ} {P : ℝ → Matrix m n ℝ}
    {S : Set ℝ} {t₀ : ℝ} {W₀ : Matrix m n ℝ}
    (hQP : ODE.IsRadonLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P S) (hdet : ∀ t ∈ S, (Q t).det ≠ 0)
    (hQ₀ : Q t₀ = 1) (hP₀ : P t₀ = W₀) :
    ODE.IsMatrixRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ (fun t ↦ P t * (Q t)⁻¹) S ∧ P t₀ * (Q t₀)⁻¹ = W₀ :=
  ODE.isMatrixRiccatiSolOn_mul_inv_and_eq_of_isRadonLinearSolOn hQP hdet hQ₀ hP₀

/-- **The Radon Lemma (Theorem 2, equivalence on `[a, b]`)**. -/
theorem radonLemma_matrixRiccati_iff_on_Icc [DecidableEq n] {a b t₀ : ℝ}
    {W : ℝ → Matrix m n ℝ} {W₀ : Matrix m n ℝ} (hM₁₁ : ContinuousOn M₁₁ (Icc a b))
    (hM₁₂ : ContinuousOn M₁₂ (Icc a b)) (ht₀ : t₀ ∈ Icc a b) :
    (ODE.IsMatrixRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ W (Icc a b) ∧ W t₀ = W₀) ↔
      ∃ (Q : ℝ → Matrix n n ℝ) (P : ℝ → Matrix m n ℝ),
        ODE.IsRadonLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P (Icc a b) ∧ Q t₀ = 1 ∧ P t₀ = W₀ ∧
        (∀ t ∈ Icc a b, (Q t).det ≠ 0) ∧ ∀ t ∈ Icc a b, W t = P t * (Q t)⁻¹ :=
  ODE.isMatrixRiccatiSolOn_Icc_iff_exists_isRadonLinearSolOn hM₁₁ hM₁₂ ht₀

/-- Uniqueness for Eq. (22) on `[a, b]`. -/
theorem radonLemma_matrixRiccati_eqOn_Icc {a b t₀ : ℝ} {W₁ W₂ : ℝ → Matrix m n ℝ}
    (hM₁₁ : ContinuousOn M₁₁ (Icc a b)) (hM₁₂ : ContinuousOn M₁₂ (Icc a b))
    (hM₂₁ : ContinuousOn M₂₁ (Icc a b)) (hM₂₂ : ContinuousOn M₂₂ (Icc a b)) (ht₀ : t₀ ∈ Icc a b)
    (hW₁ : ODE.IsMatrixRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ W₁ (Icc a b))
    (hW₂ : ODE.IsMatrixRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ W₂ (Icc a b)) (h0 : W₁ t₀ = W₂ t₀) :
    EqOn W₁ W₂ (Icc a b) :=
  ODE.eqOn_Icc_of_isMatrixRiccatiSolOn hM₁₁ hM₁₂ hM₂₁ hM₂₂ ht₀ hW₁ hW₂ h0
end RadonLemma

/-! ### 2. Vector Riccati Eq. (21), Linear System Eq. (24), and Hill ODE Eq. (40) -/

section VectorAndLinearSystem

/-- Solution predicate for Eq. (21) along `(G, F)` on `I`. -/
def IsUVSolOn (d : ℕ) (I : Set ℝ) (G F u v : ℝ → ℝ) : Prop :=
  ∀ t ∈ I, HasDerivWithinAt u (-u t ^ 2 - 2 * F t * u t - v t) I t ∧
    HasDerivWithinAt v (-u t * v t + (1 - (d : ℝ) * G t) * u t - (d : ℝ) * F t * v t) I t
theorem isUVSolOn_def (d : ℕ) (I : Set ℝ) (G F u v : ℝ → ℝ) : IsUVSolOn d I G F u v =
    (∀ t ∈ I, HasDerivWithinAt u (-u t ^ 2 - 2 * F t * u t - v t) I t ∧ HasDerivWithinAt v
      (-u t * v t + (1 - (d : ℝ) * G t) * u t - (d : ℝ) * F t * v t) I t) := by rfl
@[simp, grind =] theorem isUVSolOn_iff (d : ℕ) (I : Set ℝ) (G F u v : ℝ → ℝ) :
    IsUVSolOn d I G F u v ↔ ∀ t ∈ I, HasDerivWithinAt u (-u t ^ 2 - 2 * F t * u t - v t) I t ∧
      HasDerivWithinAt v
        (-u t * v t + (1 - (d : ℝ) * G t) * u t - (d : ℝ) * F t * v t) I t := by rfl
theorem IsUVSolOn.mono {d : ℕ} {I J : Set ℝ} {G F u v : ℝ → ℝ} (h : IsUVSolOn d J G F u v)
    (hIJ : I ⊆ J) : IsUVSolOn d I G F u v :=
  fun t ht ↦ ⟨(h t (hIJ ht)).1.mono hIJ, (h t (hIJ ht)).2.mono hIJ⟩

/-- Coefficient matrix `M₂₂` in Eq. (24). -/
def radonSysMat (d : ℕ) (G F : ℝ → ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-2 * F t, -1], ![1 - (d : ℝ) * G t, -(d : ℝ) * F t]]
section
variable (d : ℕ) (G F : ℝ → ℝ) (t : ℝ)
theorem radonSysMat_def : radonSysMat d G F t =
    Matrix.of ![![-2 * F t, -1], ![1 - (d : ℝ) * G t, -(d : ℝ) * F t]] := by rfl
@[simp, grind =] theorem radonSysMat_zero_zero : radonSysMat d G F t 0 0 = -2 * F t := by rfl
@[simp, grind =] theorem radonSysMat_zero_one : radonSysMat d G F t 0 1 = -1 := by rfl
@[simp, grind =] theorem radonSysMat_one_zero :
    radonSysMat d G F t 1 0 = 1 - (d : ℝ) * G t := by rfl
@[simp, grind =] theorem radonSysMat_one_one : radonSysMat d G F t 1 1 = -(d : ℝ) * F t := by rfl
end
theorem continuousOn_radonSysMat {d : ℕ} {I : Set ℝ} {G F : ℝ → ℝ}
    (hG : ContinuousOn G I) (hF : ContinuousOn F I) : ContinuousOn (radonSysMat d G F) I := by
  rw [funext (radonSysMat_def d G F)]
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ by
    fin_cases i <;> fin_cases j <;> dsimp <;> first
      | exact continuousOn_const.mul hF | exact continuousOn_const
      | exact continuousOn_const.sub (continuousOn_const.mul hG)

/-- Solution predicate for Eq. (24) on `I`. -/
def IsRadonCharSolOn (d : ℕ) (I : Set ℝ) (G F q p₁ p₂ : ℝ → ℝ) : Prop :=
  ∀ t ∈ I, HasDerivWithinAt q (p₁ t) I t ∧ HasDerivWithinAt p₁ (-2 * F t * p₁ t - p₂ t) I t ∧
    HasDerivWithinAt p₂ ((1 - (d : ℝ) * G t) * p₁ t - (d : ℝ) * F t * p₂ t) I t
theorem isRadonCharSolOn_def (d : ℕ) (I : Set ℝ) (G F q p₁ p₂ : ℝ → ℝ) :
    IsRadonCharSolOn d I G F q p₁ p₂ = (∀ t ∈ I, HasDerivWithinAt q (p₁ t) I t ∧ HasDerivWithinAt
      p₁ (-2 * F t * p₁ t - p₂ t) I t ∧
      HasDerivWithinAt p₂ ((1 - (d : ℝ) * G t) * p₁ t - (d : ℝ) * F t * p₂ t) I t) := by rfl
@[simp, grind =] theorem isRadonCharSolOn_iff (d : ℕ) (I : Set ℝ) (G F q p₁ p₂ : ℝ → ℝ) :
    IsRadonCharSolOn d I G F q p₁ p₂ ↔ ∀ t ∈ I, HasDerivWithinAt q (p₁ t) I t ∧
      HasDerivWithinAt p₁ (-2 * F t * p₁ t - p₂ t) I t ∧
      HasDerivWithinAt p₂ ((1 - (d : ℝ) * G t) * p₁ t - (d : ℝ) * F t * p₂ t) I t := by rfl
section
variable {d : ℕ} {I J : Set ℝ} {G F q p₁ p₂ : ℝ → ℝ}
theorem IsRadonCharSolOn.mono (h : IsRadonCharSolOn d J G F q p₁ p₂) (hIJ : I ⊆ J) :
    IsRadonCharSolOn d I G F q p₁ p₂ :=
  fun t ht ↦ ⟨(h t (hIJ ht)).1.mono hIJ, (h t (hIJ ht)).2.1.mono hIJ, (h t (hIJ ht)).2.2.mono hIJ⟩
theorem IsRadonCharSolOn.continuousOn_q (h : IsRadonCharSolOn d I G F q p₁ p₂) :
    ContinuousOn q I := fun t ht ↦ (h t ht).1.continuousWithinAt
theorem IsRadonCharSolOn.continuousOn_p₁ (h : IsRadonCharSolOn d I G F q p₁ p₂) :
    ContinuousOn p₁ I := fun t ht ↦ (h t ht).2.1.continuousWithinAt
theorem IsRadonCharSolOn.continuousOn_p₂ (h : IsRadonCharSolOn d I G F q p₁ p₂) :
    ContinuousOn p₂ I := fun t ht ↦ (h t ht).2.2.continuousWithinAt
end

/-- Global solution predicate for Eq. (24) on `ℝ`. -/
def IsRadonCharSol (d : ℕ) (G F q p₁ p₂ : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt q (p₁ t) t ∧ HasDerivAt p₁ (-2 * F t * p₁ t - p₂ t) t ∧
    HasDerivAt p₂ ((1 - (d : ℝ) * G t) * p₁ t - (d : ℝ) * F t * p₂ t) t
theorem isRadonCharSol_def (d : ℕ) (G F q p₁ p₂ : ℝ → ℝ) : IsRadonCharSol d G F q p₁ p₂ =
    (∀ t : ℝ, HasDerivAt q (p₁ t) t ∧ HasDerivAt p₁ (-2 * F t * p₁ t - p₂ t) t ∧ HasDerivAt
      p₂ ((1 - (d : ℝ) * G t) * p₁ t - (d : ℝ) * F t * p₂ t) t) := by rfl
@[simp, grind =] theorem isRadonCharSol_iff (d : ℕ) (G F q p₁ p₂ : ℝ → ℝ) : IsRadonCharSol
    d G F q p₁ p₂ ↔ ∀ t : ℝ, HasDerivAt q (p₁ t) t ∧ HasDerivAt p₁ (-2 * F t * p₁ t - p₂ t) t ∧
    HasDerivAt p₂ ((1 - (d : ℝ) * G t) * p₁ t - (d : ℝ) * F t * p₂ t) t := by rfl
theorem isRadonCharSolOn_univ_iff (d : ℕ) (G F q p₁ p₂ : ℝ → ℝ) : IsRadonCharSolOn d univ G F
    q p₁ p₂ ↔ IsRadonCharSol d G F q p₁ p₂ := by simp [IsRadonCharSolOn, IsRadonCharSol]
section
variable {d : ℕ} {G F q p₁ p₂ : ℝ → ℝ}
theorem IsRadonCharSol.isRadonCharSolOn (h : IsRadonCharSol d G F q p₁ p₂) (I : Set ℝ) :
    IsRadonCharSolOn d I G F q p₁ p₂ :=
  fun t _ ↦ ⟨(h t).1.hasDerivWithinAt, (h t).2.1.hasDerivWithinAt, (h t).2.2.hasDerivWithinAt⟩
theorem IsRadonCharSol.continuous_q (h : IsRadonCharSol d G F q p₁ p₂) : Continuous q :=
  continuous_iff_continuousAt.mpr fun t ↦ (h t).1.continuousAt
theorem IsRadonCharSol.continuous_p₁ (h : IsRadonCharSol d G F q p₁ p₂) : Continuous p₁ :=
  continuous_iff_continuousAt.mpr fun t ↦ (h t).2.1.continuousAt
theorem IsRadonCharSol.continuous_p₂ (h : IsRadonCharSol d G F q p₁ p₂) : Continuous p₂ :=
  continuous_iff_continuousAt.mpr fun t ↦ (h t).2.2.continuousAt
end

/-- Equivalence between `IsUVSolOn` and `ODE.IsVectorRiccatiSolOn`. -/
theorem isUVSolOn_iff_isVectorRiccatiSolOn {d : ℕ} {I : Set ℝ} {G F u v : ℝ → ℝ} : IsUVSolOn d I
    G F u v ↔ ODE.IsVectorRiccatiSolOn (fun _ ↦ 0) (fun _ ↦ ![1, 0])
      (fun _ ↦ (0 : Fin 2 → ℝ)) (radonSysMat d G F) (fun t ↦ ![u t, v t]) I := by
  rw [isUVSolOn_iff, ODE.isVectorRiccatiSolOn_fin_two_iff]; refine forall₂_congr fun t _ ↦ ?_
  simp only [radonSysMat_zero_zero, radonSysMat_zero_one, radonSysMat_one_zero,
    radonSysMat_one_one, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, zero_mul,
    sub_zero, one_mul, add_zero]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1.congr_deriv (by ring), h2.congr_deriv (by ring)⟩

/-- Forward Radon linearization for Eq. (21): `(p₁ / q, p₂ / q)` solves Eq. (21). -/
theorem isUVSolOn_of_isRadonCharSolOn {d : ℕ} {I : Set ℝ} {G F q p₁ p₂ : ℝ → ℝ}
    (hsol : IsRadonCharSolOn d I G F q p₁ p₂) (hq0 : ∀ t ∈ I, q t ≠ 0) :
    IsUVSolOn d I G F (fun t ↦ p₁ t / q t) (fun t ↦ p₂ t / q t) :=
  isUVSolOn_iff_isVectorRiccatiSolOn.mpr <| (ODE.isVectorRiccatiSolOn_smul_inv_of_linear
    (m₁₁ := fun _ ↦ 0) (m₁₂ := fun _ ↦ ![1, 0]) (m₂₁ := fun _ ↦ (0 : Fin 2 → ℝ))
    (m₂₂ := radonSysMat d G F) (p := fun t ↦ ![p₁ t, p₂ t])
    (fun t ht ↦ (hsol t ht).1.congr_deriv (by simp)) (fun t ht i ↦ by
      fin_cases i <;> [exact (hsol t ht).2.1.congr_deriv (by simp; ring);
        exact (hsol t ht).2.2.congr_deriv (by simp; ring)]) hq0).congr (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun t _ ↦
    by ext i; fin_cases i <;> simp [div_eq_inv_mul]

/-- Converse Radon linearization on `[a, b]` (`0 ∈ [a, b]`): lifts `(u, v)` to `(q, p₁, p₂)`. -/
theorem exists_isRadonCharSolOn_of_isUVSolOn {d : ℕ} {a b : ℝ} {G F u v : ℝ → ℝ}
    (h0 : (0 : ℝ) ∈ Icc a b) (huv : IsUVSolOn d (Icc a b) G F u v) : ∃ q p₁ p₂ : ℝ → ℝ,
      IsRadonCharSolOn d (Icc a b) G F q p₁ p₂ ∧ q 0 = 1 ∧ p₁ 0 = u 0 ∧ p₂ 0 = v 0 ∧
      (∀ t ∈ Icc a b, q t ≠ 0) ∧ ∀ t ∈ Icc a b, u t = p₁ t / q t ∧ v t = p₂ t / q t := by
  obtain ⟨q, p, hq, hp, hq0, hp0, hqne, heq⟩ := ODE.exists_linear_of_isVectorRiccatiSolOn
    (m₁₁ := fun _ ↦ 0) (m₁₂ := fun _ ↦ ![1, 0]) (m₂₁ := fun _ ↦ (0 : Fin 2 → ℝ))
    (m₂₂ := radonSysMat d G F) (w := fun t ↦ ![u t, v t]) (w₀ := ![u 0, v 0])
    continuousOn_const continuousOn_const h0 (isUVSolOn_iff_isVectorRiccatiSolOn.mp huv) rfl
  exact ⟨q, fun t ↦ p t 0, fun t ↦ p t 1, fun t ht ↦ ⟨(hq t ht).congr_deriv (by simp),
    (hp t ht 0).congr_deriv (by simp [Fin.sum_univ_two]; ring), (hp t ht 1).congr_deriv
      (by simp [Fin.sum_univ_two]; ring)⟩, hq0, congrFun hp0 0, congrFun hp0 1, hqne,
    fun t ht ↦ ⟨by simpa [div_eq_inv_mul] using congrFun (heq t ht) 0,
      by simpa [div_eq_inv_mul] using congrFun (heq t ht) 1⟩⟩

private lemma intervalIntegral_eq_sub_of_hasDerivWithinAt {I : Set ℝ} (hI : Convex ℝ I)
    {f f' : ℝ → ℝ} (hf : ContinuousOn f I) (hf' : ContinuousOn f' I)
    (hd : ∀ s ∈ I, HasDerivWithinAt f (f' s) I s) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    ∫ τ in a..b, f' τ = f b - f a := have hs := hI.ordConnected.uIcc_subset ha hb
  intervalIntegral.integral_eq_sub_of_hasDeriv_right (hf.mono hs) (fun s h ↦ ((hd s (hs
    (Ioo_subset_Icc_self h))).hasDerivAt (mem_of_superset (Icc_mem_nhds h.1 h.2)
      hs)).hasDerivWithinAt) ((hf'.mono hs).intervalIntegrable (μ := volume))

/-- Integral formula Eq. (41): `q(t) = 1 + ∫ τ in 0..t, p₁ τ` when `q 0 = 1`. -/
theorem radon_q_eq_one_add_integral {d : ℕ} {I : Set ℝ} (hI : Convex ℝ I)
    {G F q p₁ p₂ : ℝ → ℝ} (hsol : IsRadonCharSolOn d I G F q p₁ p₂)
    (h0 : (0 : ℝ) ∈ I) (hq0 : q 0 = 1) {t : ℝ} (ht : t ∈ I) :
    q t = 1 + ∫ τ in (0 : ℝ)..t, p₁ τ := by
  linarith [intervalIntegral_eq_sub_of_hasDerivWithinAt hI hsol.continuousOn_q
    hsol.continuousOn_p₁ (fun s hs ↦ (hsol s hs).1) h0 ht]

/-- Linear ODE uniqueness for the `(p₁, p₂)` subsystem of Eq. (24) on a convex interval. -/
theorem radon_p_eq_zero_of_eq_zero {d : ℕ} {I : Set ℝ} (hI : Convex ℝ I) {G F : ℝ → ℝ}
    (hG : ContinuousOn G I) (hF : ContinuousOn F I) {p₁ p₂ : ℝ → ℝ}
    (hp : ∀ t ∈ I, HasDerivWithinAt p₁ (-2 * F t * p₁ t - p₂ t) I t ∧
      HasDerivWithinAt p₂ ((1 - (d : ℝ) * G t) * p₁ t - (d : ℝ) * F t * p₂ t) I t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (h1 : p₁ t₀ = 0) (h2 : p₂ t₀ = 0) :
    ∀ t ∈ I, p₁ t = 0 ∧ p₂ t = 0 := fun t ht ↦ by
  have hs := hI.ordConnected.uIcc_subset ht₀ ht
  let P₁ : ℝ → Matrix (Fin 2) (Fin 1) ℝ := fun s ↦ ![![p₁ s], ![p₂ s]]
  have hP : ODE.IsRadonLinearSolOn (fun _ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ 0)
      (fun _ ↦ 0) (radonSysMat d G F) 0 P₁ (Icc (min t₀ t) (max t₀ t)) :=
    ⟨fun s _ ↦ (hasDerivWithinAt_const s _ _).congr_deriv (by simp), fun s h ↦
      hasDerivWithinAt_pi.mpr fun i ↦ hasDerivWithinAt_pi.mpr fun j ↦ by
      fin_cases j; fin_cases i <;> [refine ((hp s (hs h)).1.mono hs).congr_deriv ?_;
        refine ((hp s (hs h)).2.mono hs).congr_deriv ?_] <;> (dsimp only; rw [Pi.zero_apply,
          Matrix.zero_mul, zero_add, Matrix.mul_apply, Fin.sum_univ_two]; simp [P₁]; ring)⟩
  have hEq := (ODE.eqOn_Icc_of_isRadonLinearSolOn continuousOn_const continuousOn_const
    continuousOn_const (continuousOn_radonSysMat (hG.mono hs) (hF.mono hs))
    ⟨min_le_left t₀ t, le_max_left t₀ t⟩ hP (ODE.isRadonLinearSolOn_zero _ _ _ _ _) rfl
    (by ext i j; fin_cases j; fin_cases i <;> simp [P₁, h1, h2])).2
    ⟨min_le_right _ _, le_max_right _ _⟩
  exact ⟨by simpa [P₁] using congrFun (congrFun hEq 0) 0,
    by simpa [P₁] using congrFun (congrFun hEq 1) 0⟩

/-- Uniqueness for the full linear system Eq. (24) on a convex interval `I`. -/
theorem isRadonCharSolOn_eqOn_of_eq_at {d : ℕ} {I : Set ℝ} (hI : Convex ℝ I) {G F : ℝ → ℝ}
    (hG : ContinuousOn G I) (hF : ContinuousOn F I) {q₁ q₂ p₁₁ p₁₂ p₂₁ p₂₂ : ℝ → ℝ}
    (h1 : IsRadonCharSolOn d I G F q₁ p₁₁ p₂₁) (h2 : IsRadonCharSolOn d I G F q₂ p₁₂ p₂₂)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hq0 : q₁ t₀ = q₂ t₀) (hp₁0 : p₁₁ t₀ = p₁₂ t₀)
    (hp₂0 : p₂₁ t₀ = p₂₂ t₀) : ∀ t ∈ I, q₁ t = q₂ t ∧ p₁₁ t = p₁₂ t ∧ p₂₁ t = p₂₂ t := by
  have hp_eq := radon_p_eq_zero_of_eq_zero hI hG hF (p₁ := p₁₁ - p₁₂) (p₂ := p₂₁ - p₂₂)
    (fun s hs ↦ ⟨((h1 s hs).2.1.sub (h2 s hs).2.1).congr_deriv (by dsimp; ring),
      ((h1 s hs).2.2.sub (h2 s hs).2.2).congr_deriv (by dsimp; ring)⟩)
    ht₀ (sub_eq_zero.mpr hp₁0) (sub_eq_zero.mpr hp₂0)
  intro t ht; refine ⟨?_, sub_eq_zero.mp (hp_eq t ht).1, sub_eq_zero.mp (hp_eq t ht).2⟩
  have h := intervalIntegral_eq_sub_of_hasDerivWithinAt (f := fun x ↦ q₁ x - q₂ x)
    (f' := fun _ ↦ 0) hI (h1.continuousOn_q.sub h2.continuousOn_q) continuousOn_const
    (fun s hs ↦ ((h1 s hs).1.sub (h2 s hs).1).congr_deriv (hp_eq s hs).1) ht₀ ht
  rw [intervalIntegral.integral_zero] at h; linarith

/-- Hill coefficient `Q(t) = 1 - ((d + 2) / 2) G(t) - ((d - 2)(d - 4) / 4) F(t)^2`. -/
def charHillCoeff (d : ℕ) (G F : ℝ → ℝ) (t : ℝ) : ℝ :=
  1 - ((d : ℝ) + 2) / 2 * G t - ((d : ℝ) - 2) * ((d : ℝ) - 4) / 4 * F t ^ 2
theorem charHillCoeff_def (d : ℕ) (G F : ℝ → ℝ) (t : ℝ) : charHillCoeff d G F t =
    1 - ((d : ℝ) + 2) / 2 * G t - ((d : ℝ) - 2) * ((d : ℝ) - 4) / 4 * F t ^ 2 := by rfl

/-- Liouville integrating-factor transform `P(t) = p₁(t) exp(((d + 2) / 2) ∫_0^t F(τ) dτ)`. -/
def hillTransformP (d : ℕ) (F p₁ : ℝ → ℝ) (t : ℝ) : ℝ :=
  p₁ t * Real.exp (((d : ℝ) + 2) / 2 * ∫ τ in (0 : ℝ)..t, F τ)
theorem hillTransformP_def (d : ℕ) (F p₁ : ℝ → ℝ) (t : ℝ) : hillTransformP d F p₁ t =
    p₁ t * Real.exp (((d : ℝ) + 2) / 2 * ∫ τ in (0 : ℝ)..t, F τ) := by rfl
@[simp, grind =] theorem hillTransformP_zero (d : ℕ) (F p₁ : ℝ → ℝ) :
    hillTransformP d F p₁ 0 = p₁ 0 := by simp [hillTransformP_def]
private lemma hasDerivAt_exp_integral {F : ℝ → ℝ} (hF : Continuous F) (c t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (c * ∫ τ in (0 : ℝ)..s, F τ)) (c * F t * Real.exp (c *
      ∫ τ in (0 : ℝ)..t, F τ)) t := ((intervalIntegral.integral_hasDerivAt_right
  (hF.intervalIntegrable 0 t) (hF.stronglyMeasurableAtFilter volume (𝓝 t))
  hF.continuousAt).const_mul c).exp.congr_deriv (by ring)

/-- First derivative of `hillTransformP d F p₁` along `IsCharSol` and `IsRadonCharSol`. -/
theorem hasDerivAt_hillTransformP {d : ℕ} {G F q p₁ p₂ : ℝ → ℝ} (hGF : IsCharSol d G F)
    (hsol : IsRadonCharSol d G F q p₁ p₂) (t : ℝ) : HasDerivAt (hillTransformP d F p₁)
      ((((d : ℝ) - 2) / 2 * F t * p₁ t - p₂ t) * Real.exp (((d : ℝ) + 2) / 2 *
        ∫ τ in (0 : ℝ)..t, F τ)) t :=
  ((hsol t).2.1.mul (hasDerivAt_exp_integral hGF.continuous_F (((d : ℝ) + 2) / 2) t)).congr_deriv
    (by ring)

/-- **Hill ODE reduction Eq. (40)**: `P'' + Q P = 0` along `IsCharSol` and `IsRadonCharSol`. -/
theorem hasDerivAt_hillTransformP_snd {d : ℕ} {G F q p₁ p₂ : ℝ → ℝ}
    (hGF : IsCharSol d G F) (hsol : IsRadonCharSol d G F q p₁ p₂) (t : ℝ) :
    HasDerivAt (deriv (hillTransformP d F p₁))
      (-charHillCoeff d G F t * hillTransformP d F p₁ t) t := by
  have hd : deriv (hillTransformP d F p₁) = _ :=
    funext fun s ↦ (hasDerivAt_hillTransformP hGF hsol s).deriv
  rw [hd]; refine ((((((isCharSol_iff d G F).mp hGF t).2.const_mul (((d : ℝ) - 2) / 2)).fun_mul
    (hsol t).2.1).fun_sub (hsol t).2.2).mul (hasDerivAt_exp_integral hGF.continuous_F
      (((d : ℝ) + 2) / 2) t)).congr_deriv (by rw [charHillCoeff_def, hillTransformP_def]; ring)
end VectorAndLinearSystem

/-! ### 3. Exact Closed-Form Hill Solution `z(t)` and Refutation of `z(T) > 1` -/

section TangentAndHillSolution

/-- First component `-F(t)^2 - G(t) = F'(t)` of the tangent solution to Eq. (24). -/
def tangentLinSol1 (G F : ℝ → ℝ) (t : ℝ) : ℝ := -F t ^ 2 - G t
theorem tangentLinSol1_def (G F : ℝ → ℝ) (t : ℝ) : tangentLinSol1 G F t = -F t ^ 2 - G t := by rfl

/-- Second component `F(t) (1 - d G(t)) = G'(t)` of the tangent solution to Eq. (24). -/
def tangentLinSol2 (d : ℕ) (G F : ℝ → ℝ) (t : ℝ) : ℝ := F t * (1 - (d : ℝ) * G t)
theorem tangentLinSol2_def (d : ℕ) (G F : ℝ → ℝ) (t : ℝ) :
    tangentLinSol2 d G F t = F t * (1 - (d : ℝ) * G t) := by rfl

/-- Along `IsCharSol d G F`, `(1 + F - F(0), -F^2 - G, F(1 - d G))` solves Eq. (24). -/
theorem isRadonCharSol_tangentLinSol {d : ℕ} {G F : ℝ → ℝ} (hGF : IsCharSol d G F) :
    IsRadonCharSol d G F (fun t ↦ 1 + F t - F 0) (tangentLinSol1 G F)
      (tangentLinSol2 d G F) := fun t ↦ by
  have h := (isCharSol_iff d G F).mp hGF t
  refine ⟨(((hasDerivAt_const t (1 : ℝ)).add h.2).sub_const _).congr_deriv ?_,
    ((h.2.pow 2).neg.sub h.1).congr_deriv ?_, (h.2.mul ((hasDerivAt_const t (1 : ℝ)).fun_sub
      (h.1.const_mul _))).congr_deriv ?_⟩ <;> simp [tangentLinSol1_def, tangentLinSol2_def] <;> ring

/-- Normalized fundamental solution `z(t)` of Eq. (40) with `z(0) = 1`, `z'(0) = 0`. -/
def hillFundamentalZ (d : ℕ) (Gp t : ℝ) : ℝ :=
  let c := charTraj d Gp 0 t
  (c.2 ^ 2 + c.1) / Gp * Real.exp (((d : ℝ) + 2) / 2 * ∫ τ in (0 : ℝ)..t, (charTraj d Gp 0 τ).2)
theorem hillFundamentalZ_def (d : ℕ) (Gp t : ℝ) :
    hillFundamentalZ d Gp t = ((charTraj d Gp 0 t).2 ^ 2 + (charTraj d Gp 0 t).1) / Gp *
      Real.exp (((d : ℝ) + 2) / 2 * ∫ τ in (0 : ℝ)..t, (charTraj d Gp 0 τ).2) := by rfl
private lemma hillFundamentalZ_eq_mul_hillTransformP (d : ℕ) (Gp : ℝ) : hillFundamentalZ d Gp =
    fun t ↦ (-1 / Gp) * hillTransformP d (fun s ↦ (charTraj d Gp 0 s).2)
      (tangentLinSol1 (fun s ↦ (charTraj d Gp 0 s).1) (fun s ↦ (charTraj d Gp 0 s).2)) t := by
  ext t; rw [hillFundamentalZ_def, hillTransformP_def, tangentLinSol1_def]; ring

/-- Initial value problem for `hillFundamentalZ`: `z(0) = 1`, `z'(0) = 0`, `z'' + Q z = 0`. -/
theorem hillFundamentalZ_ivp {d : ℕ} (hd : 2 ≤ d) {Gp : ℝ} (hGp : Gp ∈ Ioo 0 (1 / (d : ℝ))) :
    let G := fun t ↦ (charTraj d Gp 0 t).1; let F := fun t ↦ (charTraj d Gp 0 t).2
    hillFundamentalZ d Gp 0 = 1 ∧ deriv (hillFundamentalZ d Gp) 0 = 0 ∧
      ∀ t : ℝ, HasDerivAt (deriv (hillFundamentalZ d Gp))
        (-charHillCoeff d G F t * hillFundamentalZ d Gp t) t := by
  intro G F; have hGF := isCharSol_charTraj hd (F₀ := 0) hGp.2
  have hP1 := hasDerivAt_hillTransformP hGF (isRadonCharSol_tangentLinSol hGF)
  have hd_fn : deriv (hillFundamentalZ d Gp) = fun t ↦
      (-1 / Gp) * deriv (hillTransformP d F (tangentLinSol1 G F)) t := funext fun t ↦ by
    rw [hillFundamentalZ_eq_mul_hillTransformP, ((hP1 t).const_mul _).deriv, (hP1 t).deriv]
  refine ⟨by simp [hillFundamentalZ_def, charTraj_zero, hGp.1.ne'], by
      rw [hd_fn]; dsimp only; rw [(hP1 0).deriv]; simp [tangentLinSol2_def, charTraj_zero],
    fun t ↦ by
      rw [hd_fn, hillFundamentalZ_eq_mul_hillTransformP]
      exact ((hasDerivAt_hillTransformP_snd hGF (isRadonCharSol_tangentLinSol hGF) t).const_mul
        (-1 / Gp)).congr_deriv (by ring)⟩

/-- Exact `ampPeriod d Gp`-periodicity of `hillFundamentalZ d Gp`. -/
theorem periodic_hillFundamentalZ {d : ℕ} (hd : 2 ≤ d) {Gp : ℝ}
    (hGp : Gp ∈ Ioo 0 (1 / (d : ℝ))) :
    Function.Periodic (hillFundamentalZ d Gp) (ampPeriod d Gp) := fun t ↦ by
  have htr : Function.Periodic (charTraj d Gp 0) (ampPeriod d Gp) :=
    ampPeriod_def d Gp ▸ periodic_charTraj hd hGp.2
  have hFc := (isCharSol_charTraj hd (F₀ := 0) hGp.2).continuous_F
  rw [hillFundamentalZ_def, hillFundamentalZ_def, htr t,
    ← intervalIntegral.integral_add_adjacent_intervals (hFc.intervalIntegrable 0 t)
      (hFc.intervalIntegrable t _), Function.Periodic.intervalIntegral_add_eq
      (fun τ ↦ congrArg Prod.snd (htr τ)) t 0, zero_add, ampPeriod_def,
    integral_charTraj_snd_eq_zero hd (F₀ := 0) hGp.2, add_zero]

/-- Exact Hill period boundary value (refuting `z(T) > 1`): `z(T) = 1`, `z'(T) = 0`. -/
theorem hillFundamentalZ_period_eq_one {d : ℕ} (hd : 2 ≤ d) {Gp : ℝ}
    (hGp : Gp ∈ Ioo 0 (1 / (d : ℝ))) : hillFundamentalZ d Gp (ampPeriod d Gp) = 1 ∧
      deriv (hillFundamentalZ d Gp) (ampPeriod d Gp) = 0 := by
  have hper := periodic_hillFundamentalZ hd hGp; have hivp := hillFundamentalZ_ivp hd hGp
  exact ⟨by simpa only [zero_add] using (hper 0).trans hivp.1,
    by simpa only [zero_add] using (Function.Periodic.deriv hper 0).trans hivp.2.1⟩

/-- Direct refutation of Section 5's claim `z(T) > 1`: `¬ 1 < z(T)`. -/
theorem not_hillFundamentalZ_period_gt_one {d : ℕ} (hd : 2 ≤ d) {Gp : ℝ}
    (hGp : Gp ∈ Ioo 0 (1 / (d : ℝ))) : ¬ 1 < hillFundamentalZ d Gp (ampPeriod d Gp) := by
  rw [(hillFundamentalZ_period_eq_one hd hGp).1]; exact lt_irrefl 1

/-- **Hill discriminant equals `2` identically** over `ampPeriod d Gp`. -/
theorem hillDiscriminant_radon_eq_two {d : ℕ} (hd : 2 ≤ d) {Gp : ℝ}
    (hGp : Gp ∈ Ioo 0 (1 / (d : ℝ))) :
    let G := fun t ↦ (charTraj d Gp 0 t).1; let F := fun t ↦ (charTraj d Gp 0 t).2
    TauCeti.hillDiscriminant (Matrix.hillCompanionMatrix (charHillCoeff d G F))
      (ampPeriod d Gp) = 2 := by
  intro G F; set q := charHillCoeff d G F; have hGF := isCharSol_charTraj hd (F₀ := 0) hGp.2
  have hqc : Continuous q := by
    simp only [q]
    exact (continuous_const.sub (continuous_const.mul hGF.continuous_G)).sub
      (continuous_const.mul (hGF.continuous_F.pow 2))
  rw [TauCeti.hillDiscriminant_eq_two_iff (Matrix.continuous_hillCompanionMatrix hqc)
    (Matrix.periodic_hillCompanionMatrix fun t ↦ by
      have hp := periodic_charTraj hd (F₀ := 0) hGp.2 t
      rw [← ampPeriod_def] at hp; simp only [q, charHillCoeff_def, G, F, hp])
    (by simp [Matrix.trace_hillCompanionMatrix])]
  have hivp := hillFundamentalZ_ivp hd hGp; have hper := periodic_hillFundamentalZ hd hGp
  refine ⟨fun t ↦ ![hillFundamentalZ d Gp t, deriv (hillFundamentalZ d Gp) t], fun h0 ↦
    one_ne_zero (α := ℝ) (by simpa [hivp.1] using congrFun (congrFun h0 0) 0), fun t ↦ ?_,
    fun t ↦ by ext i; fin_cases i <;> [exact hper t; exact hper.deriv t]⟩
  have hz := (hasDerivAt_hillTransformP hGF (isRadonCharSol_tangentLinSol hGF) t).const_mul
    (-1 / Gp)
  rw [← hillFundamentalZ_eq_mul_hillTransformP] at hz
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  fin_cases i
  · exact hz.congr_deriv (by simp [Matrix.mulVec, dotProduct, hz.deriv])
  · exact (hivp.2.2 t).congr_deriv (by simp [q, G, F, Matrix.mulVec, dotProduct])
end TangentAndHillSolution

/-! ### 4. Turning-Point Variation, Secular Growth, and Finite-Time Zero of `q(t)` -/

section TurningPointBlowup
private lemma periodic_eval_Icc {α : Type*} {f : ℝ → α} {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic f T) (t : ℝ) : ∃ r ∈ Icc 0 T, f t = f r :=
  ⟨t - ⌊t / T⌋ * T, ⟨sub_nonneg.mpr ((le_div_iff₀ hT).mp (Int.floor_le _)),
    by linarith [(div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T))]⟩,
    by simpa [add_sub_cancel] using (hper.int_mul ⌊t / T⌋) (t - ⌊t / T⌋ * T)⟩
private lemma exists_bound_of_periodic_continuous {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hcont : Continuous f) (hper : Function.Periodic f T) : ∃ M : ℝ, ∀ t, |f t| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont.continuousOn (s := Icc 0 T))
  exact ⟨max M 0, fun t ↦ let ⟨r, hr, hft⟩ := periodic_eval_Icc hT hper t
    hft ▸ Real.norm_eq_abs (f r) ▸ (hM r hr).trans (le_max_left M 0)⟩
private lemma hasDerivAt_one_add_integral {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun u ↦ 1 + ∫ τ in (0 : ℝ)..u, f τ) (f t) t :=
  ((hasDerivAt_const t 1).add (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable
    0 t) (hf.stronglyMeasurableAtFilter volume (𝓝 t)) hf.continuousAt)).congr_deriv (by ring)

/-- **Shift lemma**: `Gp := charRootPos d G₀ F₀ ∈ (0, 1 / d)`, period & time shift. -/
theorem charTraj_shift_charRootPos {d : ℕ} (hd : 2 ≤ d) {G₀ F₀ : ℝ}
    (hG₀ : G₀ < 1 / (d : ℝ)) (hne : (G₀, F₀) ≠ (0, 0)) :
    let Gp := charRootPos d G₀ F₀
    Gp ∈ Ioo 0 (1 / (d : ℝ)) ∧ charTrajectoryPeriod d G₀ F₀ = ampPeriod d Gp ∧
      ∃ t₀ : ℝ, ∀ t : ℝ, charTraj d G₀ F₀ t = charTraj d Gp 0 (t + t₀) := by
  intro Gp; have hGp := charRootPos_spec hd hG₀ hne; set T := charTrajectoryPeriod d G₀ F₀
  set G := fun t ↦ (charTraj d G₀ F₀ t).1; set F := fun t ↦ (charTraj d G₀ F₀ t).2
  have hT : 0 < T := charTrajectoryPeriod_pos hd hG₀
  have hGF := isCharSol_charTraj hd (F₀ := F₀) hG₀
  have hper := periodic_charTraj hd hG₀ (F₀ := F₀)
  obtain ⟨t₁, _, ht₁⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hT.le⟩
    hGF.continuous_G.continuousOn
  have hG_max : IsMaxOn G univ t₁ := fun t _ ↦ by
    obtain ⟨r, hr, hGt⟩ := periodic_eval_Icc (f := G) hT (fun s ↦ congrArg Prod.fst (hper s)) t
    change G t ≤ G t₁; rw [hGt]; exact ht₁ hr
  have hGFt₁ := (isCharSol_iff d G F).mp hGF t₁
  have h1dG : ∀ s, 0 < 1 - (d : ℝ) * G s := fun s ↦ by
    linarith [(lt_div_iff₀ (Nat.cast_pos.mpr (by omega))).mp
      (charTraj_fst_lt hd (F₀ := F₀) hG₀ s)]
  have hFt₁ : F t₁ = 0 := (mul_eq_zero.mp (by
    linear_combination (hG_max.isLocalMax univ_mem).hasDerivAt_eq_zero hGFt₁.1 :
      F t₁ * (1 - (d : ℝ) * G t₁) = 0)).resolve_right (h1dG t₁).ne'
  have hGt₁ : G t₁ = Gp := ((charEnergy_zero_snd_eq_iff hd hG₀ hne (charTraj_fst_lt hd hG₀ t₁)).mp
    (by simpa [G, F, hFt₁] using charEnergy_charTraj hd (F₀ := F₀) hG₀ t₁)).resolve_left
    fun hGm ↦ by
      have hneg : 0 < -G t₁ := by dsimp [G]; rw [hGm]; linarith [(charRootNeg_spec hd hG₀ hne).1]
      obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
        ((hasDerivAt_iff_tendsto_slope.mp (by simpa [hFt₁] using hGFt₁.2 :
          HasDerivAt F (-G t₁) t₁)) (Ioi_mem_nhds hneg)))
      obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope G _ (by linarith : t₁ < t₁ + δ / 2)
        hGF.continuous_G.continuousOn fun s _ ↦ ((isCharSol_iff d G F).mp hGF s).1
      have hs := (div_pos_iff_of_pos_right (sub_pos.mpr hξ.1)).mp (by
        simpa [slope_def_field, hFt₁] using hδs
          (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hξ.1)]; linarith [hξ.2]) hξ.1.ne')
      have hle : G (t₁ + δ / 2) ≤ G t₁ := hG_max (mem_univ _)
      linarith [(div_pos_iff_of_pos_right (by linarith : 0 < t₁ + δ / 2 - t₁)).mp
        (by rw [← hsl]; nlinarith [mul_pos hs (h1dG ξ)])]
  have hshift : ∀ t, charTraj d G₀ F₀ t = charTraj d Gp 0 (t - t₁) := fun t ↦ by
    have ha := charTraj_add hd hG₀ (F₀ := F₀) t₁ (t - t₁)
    rwa [show charTraj d G₀ F₀ t₁ = (Gp, 0) from Prod.ext hGt₁ hFt₁, add_sub_cancel] at ha
  refine ⟨⟨hGp.1, hGp.2.1⟩, le_antisymm (least_period_charTraj hd hG₀ hne (ampPeriod_def d Gp ▸
    charTrajectoryPeriod_pos hd hGp.2.1) fun t ↦ by
      rw [hshift (t + ampPeriod d Gp), hshift t, add_sub_right_comm, ampPeriod_def]
      exact periodic_charTraj hd hGp.2.1 _).1
    (ampPeriod_def d Gp ▸ (least_period_charTraj hd hGp.2.1 (fun h ↦ hGp.1.ne'
      (congrArg Prod.fst h)) hT fun t ↦ by
        rw [← add_sub_cancel_right t t₁, ← add_sub_right_comm (t + t₁) T t₁, ← hshift,
          ← hshift, hper]).1), -t₁, hshift⟩

private lemma exists_pos_neg_charTraj_snd {d : ℕ} (hd : 2 ≤ d) {Gp : ℝ}
    (hGp : Gp ∈ Ioo 0 (1 / (d : ℝ))) :
    ∃ t_pos t_neg : ℝ, 0 < (charTraj d Gp 0 t_pos).2 ∧ (charTraj d Gp 0 t_neg).2 < 0 := by
  obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    ((hasDerivAt_iff_tendsto_slope.mp (by simpa [charTraj_zero] using
      ((isCharSol_iff d _ _).mp (isCharSol_charTraj hd (F₀ := 0) hGp.2) 0).2 : HasDerivAt
      (fun t ↦ (charTraj d Gp 0 t).2) (-Gp) 0)) (Iio_mem_nhds (neg_lt_zero.mpr hGp.1))))
  have hdiv : ∀ {t : ℝ}, |t| = δ / 2 → (charTraj d Gp 0 t).2 / t < 0 := fun ht ↦ by
    simpa [slope_def_field, charTraj_zero] using
      hδs (by simpa [Real.dist_eq, ht] using half_lt_self hδ) (abs_pos.mp (by linarith))
  exact ⟨-(δ / 2), δ / 2,
    by rcases div_neg_iff.mp (hdiv (by rw [abs_neg, abs_of_pos (half_pos hδ)])) with
      ⟨h, _⟩ | ⟨h, _⟩ <;> linarith,
    by rcases div_neg_iff.mp (hdiv (abs_of_pos (half_pos hδ))) with
      ⟨h, _⟩ | ⟨h, _⟩ <;> linarith⟩

/-- Turning-point variation `∂_{G_+} charTraj d G_+ 0 u` evaluated at unit perturbation `1`. -/
def turnVariation (d : ℕ) (Gp u : ℝ) : ℝ × ℝ := fderiv ℝ (fun a ↦ charTraj d a 0 u) Gp 1
theorem turnVariation_def (d : ℕ) (Gp u : ℝ) :
    turnVariation d Gp u = fderiv ℝ (fun a ↦ charTraj d a 0 u) Gp 1 := by rfl
@[simp, grind =] theorem turnVariation_zero (d : ℕ) (Gp : ℝ) : turnVariation d Gp 0 = (1, 0) := by
  rw [turnVariation_def, show (fun a ↦ charTraj d a 0 0) = fun a ↦ (a, (0 : ℝ)) from
    funext fun a ↦ charTraj_zero d a 0,
    ((hasDerivAt_id' Gp).prodMk (hasDerivAt_const Gp 0)).hasFDerivAt.fderiv]; simp
private lemma contDiffOn_charTraj_turn {d : ℕ} (hd : 2 ≤ d) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ charTraj d p.1 0 p.2) (Iio (1 / (d : ℝ)) ×ˢ univ) :=
  (contDiffOn_charTraj hd).comp ((contDiff_fst.prodMk contDiff_const).prodMk
    contDiff_snd).contDiffOn fun _ h ↦ ⟨h.1, mem_univ _⟩
private lemma contDiffAt_charTraj_turn {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : a < 1 / (d : ℝ))
    (u : ℝ) : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ charTraj d p.1 0 p.2) (a, u) :=
  (contDiffOn_charTraj_turn hd).contDiffAt
    ((isOpen_Iio.prod isOpen_univ).mem_nhds ⟨ha, mem_univ u⟩)
private lemma hasDerivAt_charTraj_turn {d : ℕ} (hd : 2 ≤ d) {Gp : ℝ} (hGp : Gp < 1 / (d : ℝ))
    (u : ℝ) : HasDerivAt (fun a ↦ charTraj d a 0 u) (turnVariation d Gp u) Gp :=
  (show DifferentiableAt ℝ ((fun p : ℝ × ℝ ↦ charTraj d p.1 0 p.2) ∘ fun a ↦ (a, u)) Gp from
    ((contDiffAt_charTraj_turn hd hGp u).differentiableAt (by simp)).comp Gp
      (differentiableAt_id.prodMk (differentiableAt_const u))).hasDerivAt

/-- Variational ODE along `charTraj d Gp 0`: `turnVariation` solves Eq. (24). -/
theorem isRadonCharSol_turnVariation {d : ℕ} (hd : 2 ≤ d) {Gp : ℝ} (hGp : Gp < 1 / (d : ℝ)) :
    let G := fun t ↦ (charTraj d Gp 0 t).1; let F := fun t ↦ (charTraj d Gp 0 t).2
    IsRadonCharSol d G F (fun u ↦ 1 + ∫ τ in (0 : ℝ)..u, (turnVariation d Gp τ).2)
      (fun u ↦ (turnVariation d Gp u).2) (fun u ↦ (turnVariation d Gp u).1) := by
  intro G F; let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ charTraj d p.1 0 p.2
  have hturn : ∀ u, turnVariation d Gp u = fderiv ℝ Φ (Gp, u) (1, 0) := fun u ↦
    (hasDerivAt_charTraj_turn hd hGp u).unique (by
      simpa only [Function.comp_def] using ((contDiffAt_charTraj_turn hd hGp u).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt Gp ((hasDerivAt_id' Gp).prodMk
        (hasDerivAt_const Gp u)))
  have hvar : ∀ u, HasDerivAt (turnVariation d Gp) ((1 - (d : ℝ) * G u) * (turnVariation d Gp u).2
      - (d : ℝ) * F u * (turnVariation d Gp u).1,
      -2 * F u * (turnVariation d Gp u).2 - (turnVariation d Gp u).1) u := fun u ↦ by
    have hΦ := contDiffAt_charTraj_turn hd hGp u
    have hf := (hΦ.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
    have h_lhs : HasDerivAt (turnVariation d Gp)
        (fderiv ℝ (fderiv ℝ Φ) (Gp, u) (0, 1) (1, 0)) u := by
      rw [show turnVariation d Gp = fun s ↦ fderiv ℝ Φ (Gp, s) (1, 0) from funext hturn]
      exact ((ContinuousLinearMap.apply ℝ (ℝ × ℝ) ((1 : ℝ), 0)).hasFDerivAt.comp (Gp, u)
        hf.hasFDerivAt).comp_hasDerivAt u ((hasDerivAt_const u Gp).prodMk (hasDerivAt_id u))
    let A₂ := ContinuousLinearMap.apply ℝ (ℝ × ℝ) ((0 : ℝ), (1 : ℝ))
    have h_rhs1 : HasDerivAt ((A₂ ∘ fderiv ℝ Φ) ∘ fun x ↦ (x, u)) (fderiv ℝ (fderiv ℝ Φ) (Gp, u)
        (1, 0) (0, 1)) Gp := ((A₂.hasFDerivAt.comp (Gp, u) hf.hasFDerivAt).comp_hasDerivAt Gp
      ((hasDerivAt_id' Gp).prodMk (hasDerivAt_const Gp u))).congr_deriv rfl
    have hda := hasDerivAt_charTraj_turn hd hGp u
    have hda1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt Gp hda
    have hda2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt Gp hda
    have h_rhs2 := (hda2.fun_sub ((hda2.const_mul (d : ℝ)).fun_mul hda1)).prodMk
      (((hda2.pow 2).neg).fun_sub hda1)
    have hev : ((A₂ ∘ fderiv ℝ Φ) ∘ fun x ↦ (x, u)) =ᶠ[𝓝 Gp] fun a ↦
        ((Φ (a, u)).2 - (d : ℝ) * (Φ (a, u)).2 * (Φ (a, u)).1,
          -(Φ (a, u)).2 ^ 2 - (Φ (a, u)).1) := by
      filter_upwards [Iio_mem_nhds hGp] with a ha
      have h2 := (isCharSol_iff d _ _).mp (isCharSol_charTraj hd (F₀ := 0) ha) u
      exact (((contDiffAt_charTraj_turn hd ha u).differentiableAt (by simp)).hasFDerivAt
        |>.comp_hasDerivAt u ((hasDerivAt_const u a).prodMk (hasDerivAt_id u))).unique
        (h2.1.prodMk h2.2)
    rw [(hΦ.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0),
      (h_rhs1.congr_of_eventuallyEq hev.symm).unique h_rhs2] at h_lhs
    exact h_lhs.congr_deriv (Prod.ext (by dsimp [G, F]; ring) (by simp [F]))
  exact fun u ↦ ⟨hasDerivAt_one_add_integral (continuous_iff_continuousAt.mpr fun s ↦
    (hvar s).continuousAt.snd) u, (hvar u).snd, (hvar u).fst⟩

/-- Exact Liouville–Wronskian identity between `tangentLinSol` and `turnVariation`. -/
theorem turnVariation_wronskian_eq {d : ℕ} (hd : 2 ≤ d) {Gp : ℝ}
    (hGp : Gp ∈ Ioo 0 (1 / (d : ℝ))) (u : ℝ) :
    let G := fun t ↦ (charTraj d Gp 0 t).1; let F := fun t ↦ (charTraj d Gp 0 t).2
    tangentLinSol1 G F u * (turnVariation d Gp u).1 -
        tangentLinSol2 d G F u * (turnVariation d Gp u).2 =
      -Gp * Real.exp (-((d : ℝ) + 2) * ∫ τ in (0 : ℝ)..u, F τ) := by
  intro G F; have hGF := isCharSol_charTraj hd (F₀ := 0) hGp.2
  have ht := isRadonCharSol_tangentLinSol hGF; have hv := isRadonCharSol_turnVariation hd hGp.2
  let W : ℝ → ℝ := fun t ↦ tangentLinSol1 G F t * (turnVariation d Gp t).1 -
    tangentLinSol2 d G F t * (turnVariation d Gp t).2
  let Φ : ℝ → ℝ := fun t ↦ W t * Real.exp (((d : ℝ) + 2) * ∫ τ in (0 : ℝ)..t, F τ)
  have hΦ : ∀ t, HasDerivAt Φ 0 t := fun t ↦ by
    have hW : HasDerivAt W (((-(d : ℝ) - 2) * F t) * W t) t := (((ht t).2.1.fun_mul
      (hv t).2.2).fun_sub ((ht t).2.2.fun_mul (hv t).2.1)).congr_deriv (by dsimp [W]; ring)
    exact (hW.mul (hasDerivAt_exp_integral hGF.continuous_F ((d : ℝ) + 2) t)).congr_deriv
      (by ring)
  change W u = _
  rw [show W u = Φ u * Real.exp (-((d : ℝ) + 2) * ∫ τ in (0 : ℝ)..u, F τ) by
    dsimp [Φ]; rw [mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one],
    is_const_of_deriv_eq_zero (fun x ↦ (hΦ x).differentiableAt) (fun x ↦ (hΦ x).deriv) u 0]
  simp [Φ, W, G, F, tangentLinSol1_def, tangentLinSol2_def, charTraj_zero]

private lemma abs_sub_le_of_uIoc {x y τ : ℝ} (hτ : τ ∈ uIoc x y) : |τ - x| ≤ |y - x| := by
  rcases le_total x y with h | h <;> have hm := uIoc_subset_uIcc hτ <;>
    [rw [uIcc_of_le h, mem_Icc] at hm; rw [uIcc_of_ge h, mem_Icc] at hm] <;> exact abs_le.mpr
    ⟨by linarith [hm.1, hm.2, neg_abs_le (y - x), abs_nonneg (y - x)],
     by linarith [hm.1, hm.2, le_abs_self (y - x), abs_nonneg (y - x)]⟩

/-- Differentiating `∫_0^{u + T(a)} F(a, τ) dτ = ∫_0^u F(a, τ) dτ` wrt `a` at `a = Gp`. -/
theorem integral_turnVariation_snd_add_period {d : ℕ} (hd : 2 ≤ d) {Gp T' : ℝ}
    (hGp : Gp < 1 / (d : ℝ)) (hT' : HasDerivAt (ampPeriod d) T' Gp) (u : ℝ) :
    (∫ τ in (0 : ℝ)..(u + ampPeriod d Gp), (turnVariation d Gp τ).2) -
        (∫ τ in (0 : ℝ)..u, (turnVariation d Gp τ).2) = -T' * (charTraj d Gp 0 u).2 := by
  let F : ℝ → ℝ → ℝ := fun a τ ↦ (charTraj d a 0 τ).2
  have hFc : ∀ b, ContDiffOn ℝ 1 (Function.uncurry F) (Iio (1 / (d : ℝ)) ×ˢ uIcc 0 b) := fun _ ↦
    ((contDiff_snd.comp_contDiffOn (contDiffOn_charTraj_turn hd)).mono
      (Set.prod_mono Subset.rfl (subset_univ _))).of_le (WithTop.coe_le_coe.mpr le_top)
  have hdf : ∀ b, HasDerivAt (fun a ↦ ∫ τ in (0 : ℝ)..b, F a τ)
      (∫ τ in (0 : ℝ)..b, (turnVariation d Gp τ).2) Gp := fun b ↦ by
    let L := ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1
    have hf := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
      (Iio_mem_nhds hGp) (hFc b)).hasDerivAt
    simp_rw [show ∀ τ, fderiv ℝ (fun a ↦ F a τ) Gp = L (turnVariation d Gp τ).2 from fun τ ↦
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt Gp
        (hasDerivAt_charTraj_turn hd hGp τ)).hasFDerivAt.fderiv, L.intervalIntegral_comp_comm
      ((isRadonCharSol_turnVariation hd hGp).continuous_p₁.intervalIntegrable 0 b)] at hf
    simpa [L] using hf
  set T := ampPeriod d Gp; let g₁ : ℝ → ℝ := fun a ↦ ∫ τ in (0 : ℝ)..(u + T), F a τ
  let g₂ : ℝ → ℝ := fun a ↦ (ampPeriod d a - T) * F Gp (u + T)
  let g₃ : ℝ → ℝ := fun a ↦ ∫ τ in (u + T)..(u + ampPeriod d a), (F a τ - F Gp (u + T))
  have hg₃ : HasDerivAt g₃ 0 Gp := by
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro c hc
    set C : ℝ := |T'| + 1; have hC : 0 < C := by positivity
    have hTb : ∀ᶠ a in 𝓝 Gp, |ampPeriod d a - T| ≤ C * |a - Gp| := by
      filter_upwards [Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hT')
        zero_lt_one] with a ha
      rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, smul_eq_mul] at ha
      have hle := abs_add_le (ampPeriod d a - T - (a - Gp) * T') ((a - Gp) * T')
      rw [sub_add_cancel, abs_mul] at hle; dsimp [C]; linarith [show |ampPeriod d a - T -
        (a - Gp) * T'| ≤ |a - Gp| from by simpa [T] using ha]
    obtain ⟨δ, hδ, hδs⟩ := Metric.continuousAt_iff.mp
      (contDiffAt_charTraj_turn hd hGp (u + T)).continuousAt.snd (c / C) (div_pos hc hC)
    filter_upwards [hTb, Metric.ball_mem_nhds Gp hδ,
      hT'.continuousAt (Metric.ball_mem_nhds T hδ)] with a hbd ha1 ha2
    have hni := intervalIntegral.norm_integral_le_of_norm_le_const (a := u + T)
      (b := u + ampPeriod d a) (C := c / C) (f := fun τ ↦ F a τ - F Gp (u + T)) fun τ hτ ↦
      (hδs (x := (a, τ)) (max_lt ha1 (by
        have hTδ : |ampPeriod d a - T| < δ := by simpa [Real.dist_eq] using Metric.mem_ball.mp ha2
        simpa [Real.dist_eq] using (abs_sub_le_of_uIoc hτ).trans_lt
          (by simpa [add_sub_add_left_eq_sub] using hTδ)))).le
    simp only [Real.norm_eq_abs, add_sub_add_left_eq_sub] at hni
    simp only [show g₃ Gp = 0 by simp [g₃, T], sub_zero, smul_zero, Real.norm_eq_abs]
    linarith [mul_le_mul_of_nonneg_left hbd (div_pos hc hC).le,
      show (c / C) * (C * |a - Gp|) = c * |a - Gp| by field_simp [hC.ne']]
  have hev : (fun a ↦ g₁ a + g₂ a + g₃ a) =ᶠ[𝓝 Gp] fun a ↦ ∫ τ in (0 : ℝ)..u, F a τ := by
    filter_upwards [Iio_mem_nhds hGp] with a ha
    have haF := (isCharSol_charTraj hd (F₀ := 0) ha).continuous_F
    have h23 : g₂ a + g₃ a = ∫ τ in (u + T)..(u + ampPeriod d a), F a τ := by
      dsimp only [g₂, g₃]; rw [intervalIntegral.integral_sub (haF.intervalIntegrable _ _)
        (intervalIntegrable_const (μ := volume)), intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [add_assoc, h23, show g₁ a = ∫ τ in (0 : ℝ)..(u + T), F a τ from rfl,
      intervalIntegral.integral_add_adjacent_intervals (haF.intervalIntegrable _ _)
        (haF.intervalIntegrable _ _), ← intervalIntegral.integral_add_adjacent_intervals
        (haF.intervalIntegrable 0 u) (haF.intervalIntegrable u _),
      (show Function.Periodic (F a) (ampPeriod d a) from fun s ↦ ampPeriod_def d a ▸
        congrArg Prod.snd (periodic_charTraj hd (F₀ := 0) ha s)).intervalIntegral_add_eq u 0,
      zero_add, ampPeriod_def, integral_charTraj_snd_eq_zero hd ha, add_zero]
  have heq := (((hdf (u + T)).fun_add ((hT'.sub_const T).mul_const (F Gp (u + T)))).fun_add
    hg₃ |>.congr_of_eventuallyEq hev.symm).unique (hdf u)
  have hFp : F Gp (u + T) = F Gp u := by
    dsimp only [T]; rw [ampPeriod_def]
    exact congrArg Prod.snd (periodic_charTraj hd (F₀ := 0) hGp u)
  rw [hFp] at heq; linarith

/-- Secular decomposition of `∫_0^u (turnVariation d Gp ·).2` into linear + periodic parts. -/
theorem integral_turnVariation_snd_eq_linear_add_periodic {d : ℕ} (hd : 2 ≤ d) {Gp T' : ℝ}
    (hGp : Gp < 1 / (d : ℝ)) (hT' : HasDerivAt (ampPeriod d) T' Gp) :
    ∃ B : ℝ → ℝ, Continuous B ∧ Function.Periodic B (ampPeriod d Gp) ∧
      ∀ u : ℝ, (∫ τ in (0 : ℝ)..u, (turnVariation d Gp τ).2) =
        -(T' / ampPeriod d Gp) * u * (charTraj d Gp 0 u).2 + B u := by
  set T := ampPeriod d Gp
  have hT : 0 < T := by dsimp [T]; rw [ampPeriod_def]; exact charTrajectoryPeriod_pos hd hGp
  let B : ℝ → ℝ := fun u ↦ (∫ τ in (0 : ℝ)..u, (turnVariation d Gp τ).2) +
    (T' / T) * u * (charTraj d Gp 0 u).2
  have hIc : Continuous fun u ↦ ∫ τ in (0 : ℝ)..u, (turnVariation d Gp τ).2 :=
    intervalIntegral.continuous_primitive (fun a b ↦
      (isRadonCharSol_turnVariation hd hGp).continuous_p₁.intervalIntegrable a b) 0
  refine ⟨B, hIc.add ((continuous_const.mul continuous_id).mul
    (isCharSol_charTraj hd (F₀ := 0) hGp).continuous_F), fun u ↦ ?_, fun u ↦ by dsimp [B]; ring⟩
  have hadd := integral_turnVariation_snd_add_period hd hGp hT' u
  have hFp : (charTraj d Gp 0 (u + T)).2 = (charTraj d Gp 0 u).2 := by
    dsimp only [T]; rw [ampPeriod_def]
    exact congrArg Prod.snd (periodic_charTraj hd (F₀ := 0) hGp u)
  dsimp [B]; rw [hFp, sub_eq_iff_eq_add'.mp hadd]; field_simp [hT.ne']; ring

private lemma radon_decomp_coeffs {d : ℕ} (hd : 2 ≤ d) {G₀ F₀ u₀ v₀ : ℝ}
    (hG₀ : G₀ < 1 / (d : ℝ)) (hne : (G₀, F₀) ≠ (0, 0)) :
    let Gp := charRootPos d G₀ F₀
    ∃ t₀ c₁ c₂ : ℝ, (∀ t, charTraj d G₀ F₀ t = charTraj d Gp 0 (t + t₀)) ∧
      (c₂ ≠ 0 ↔ u₀ * (F₀ * (1 - (d : ℝ) * G₀)) + v₀ * (F₀ ^ 2 + G₀) ≠ 0) ∧
      let G := fun u ↦ (charTraj d Gp 0 u).1; let F := fun u ↦ (charTraj d Gp 0 u).2
      let p₁ := fun t ↦ c₁ * tangentLinSol1 G F (t + t₀) + c₂ * (turnVariation d Gp (t + t₀)).2
      let p₂ := fun t ↦ c₁ * tangentLinSol2 d G F (t + t₀) + c₂ * (turnVariation d Gp (t + t₀)).1
      IsRadonCharSol d (fun t ↦ (charTraj d G₀ F₀ t).1) (fun t ↦ (charTraj d G₀ F₀ t).2)
        (fun t ↦ 1 + ∫ τ in (0 : ℝ)..t, p₁ τ) p₁ p₂ ∧ p₁ 0 = u₀ ∧ p₂ 0 = v₀ := by
  intro Gp; obtain ⟨hGp, _, t₀, hsh⟩ := charTraj_shift_charRootPos hd hG₀ hne
  let G := fun u ↦ (charTraj d Gp 0 u).1; let F := fun u ↦ (charTraj d Gp 0 u).2
  have hGt₀ : G t₀ = G₀ := by simpa [G, charTraj_zero] using (congrArg Prod.fst (hsh 0)).symm
  have hFt₀ : F t₀ = F₀ := by simpa [F, charTraj_zero] using (congrArg Prod.snd (hsh 0)).symm
  let a₁ := tangentLinSol1 G F t₀; let a₂ := tangentLinSol2 d G F t₀
  let b₁ := (turnVariation d Gp t₀).2; let b₂ := (turnVariation d Gp t₀).1
  let W₀ := a₁ * b₂ - a₂ * b₁
  have hW : W₀ ≠ 0 := by
    dsimp [W₀, a₁, a₂, b₁, b₂]; rw [turnVariation_wronskian_eq hd hGp t₀]
    exact mul_ne_zero (neg_ne_zero.mpr hGp.1.ne') (Real.exp_pos _).ne'
  let c₁ := (u₀ * b₂ - v₀ * b₁) / W₀; let c₂ := (a₁ * v₀ - a₂ * u₀) / W₀
  have hc2 : a₁ * v₀ - a₂ * u₀ = -(u₀ * (F₀ * (1 - (d : ℝ) * G₀)) + v₀ * (F₀ ^ 2 + G₀)) := by
    dsimp [a₁, a₂]; rw [tangentLinSol1_def, tangentLinSol2_def, hGt₀, hFt₀]; ring
  have ht := isRadonCharSol_tangentLinSol (isCharSol_charTraj hd (F₀ := 0) hGp.2)
  have hv := isRadonCharSol_turnVariation hd hGp.2
  let p₁ := fun t ↦ c₁ * tangentLinSol1 G F (t + t₀) + c₂ * (turnVariation d Gp (t + t₀)).2
  have hpc : Continuous p₁ := (continuous_const.mul (ht.continuous_p₁.comp
    (continuous_id.add continuous_const))).add (continuous_const.mul (hv.continuous_p₁.comp
      (continuous_id.add continuous_const)))
  refine ⟨t₀, c₁, c₂, hsh, by rw [show c₂ ≠ 0 ↔ a₁ * v₀ - a₂ * u₀ ≠ 0 from
      div_ne_zero_iff.trans (and_iff_left hW), hc2, neg_ne_zero], fun t ↦ ?_,
    by simp only [zero_add]; change c₁ * a₁ + c₂ * b₁ = u₀
       dsimp [c₁, c₂]; field_simp [hW]; dsimp [W₀]; ring,
    by simp only [zero_add]; change c₁ * a₂ + c₂ * b₂ = v₀
       dsimp [c₁, c₂]; field_simp [hW]; dsimp [W₀]; ring⟩
  have hadd : HasDerivAt (fun s ↦ s + t₀) 1 t := (hasDerivAt_id t).add_const t₀
  have h1 := ((ht (t + t₀)).2.1.comp t hadd).const_mul c₁ |>.add
    (((hv (t + t₀)).2.1.comp t hadd).const_mul c₂)
  have h2 := ((ht (t + t₀)).2.2.comp t hadd).const_mul c₁ |>.add
    (((hv (t + t₀)).2.2.comp t hadd).const_mul c₂)
  exact ⟨hasDerivAt_one_add_integral hpc t,
    h1.congr_deriv (by dsimp [p₁]; rw [congrArg Prod.snd (hsh t)]; ring),
    h2.congr_deriv (by
      dsimp [p₁]; rw [congrArg Prod.fst (hsh t), congrArg Prod.snd (hsh t)]; ring)⟩

private lemma exists_pos_zero_of_linear_periodic {q γ₂ B₁ : ℝ → ℝ} {T α s₁ s₂ M : ℝ}
    (hq_cont : Continuous q) (hq_eq : ∀ t, q t = α * t * γ₂ t + B₁ t) (hT : 0 < T)
    (hγ : Function.Periodic γ₂ T) (hB : ∀ t, |B₁ t| ≤ M) (hs₁ : 0 < γ₂ s₁) (hs₂ : γ₂ s₂ < 0)
    (hα : α ≠ 0) : ∃ t_star > 0, q t_star = 0 := by
  have hex : ∀ {β s : ℝ}, 0 < β * γ₂ s → ∃ x > 0, M < β * x * γ₂ x := fun {β s} hβ ↦ by
    set c := β * γ₂ s; obtain ⟨k, hk⟩ := exists_nat_gt (max (-s / T) ((M - s * c) / (T * c)))
    have h1 := (div_lt_iff₀ hT).mp ((le_max_left _ _).trans_lt hk)
    have h2 := (div_lt_iff₀ (mul_pos hT hβ)).mp ((le_max_right _ _).trans_lt hk)
    refine ⟨s + k * T, by linarith, ?_⟩
    rw [show β * (s + k * T) * γ₂ (s + k * T) = (s + k * T) * c by rw [(hγ.nat_mul k) s]; ring]
    linarith
  obtain ⟨u₁, u₂, hu₁, hu₂⟩ : ∃ u₁ u₂ : ℝ, 0 < α * γ₂ u₁ ∧ α * γ₂ u₂ < 0 := by
    rcases lt_or_gt_of_ne hα with h | h <;> [exact ⟨s₂, s₁, mul_pos_of_neg_of_neg h hs₂,
      mul_neg_of_neg_of_pos h hs₁⟩; exact ⟨s₁, s₂, mul_pos h hs₁, mul_neg_of_pos_of_neg h hs₂⟩]
  obtain ⟨x₁, hx₁, hgt⟩ := hex hu₁
  obtain ⟨x₂, hx₂, hlt⟩ := hex (β := -α) (s := u₂) (by linarith)
  have hqx₁ : 0 < q x₁ := by rw [hq_eq]; linarith [(abs_le.mp (hB x₁)).1]
  have hqx₂ : q x₂ < 0 := by rw [hq_eq]; linarith [(abs_le.mp (hB x₂)).2]
  obtain ⟨t_star, htm, hqt⟩ := intermediate_value_uIcc (a := x₂) (b := x₁) hq_cont.continuousOn
    (⟨min_le_iff.mpr (Or.inl hqx₂.le), le_max_iff.mpr (Or.inr hqx₁.le)⟩ :
      (0 : ℝ) ∈ uIcc (q x₂) (q x₁))
  exact ⟨t_star, lt_of_lt_of_le (lt_min hx₂ hx₁) htm.1, hqt⟩

/-- **Finite-time zero of `q(t)` via turning-point secular growth** when `T'(G_+) ≠ 0`. -/
theorem exists_pos_radon_q_eq_zero_of_deriv_ampPeriod_ne_zero
    {d : ℕ} (hd : 2 ≤ d) {G₀ F₀ T' u₀ v₀ : ℝ} (hG₀ : G₀ < 1 / (d : ℝ)) (hne : (G₀, F₀) ≠ (0, 0))
    (hT' : HasDerivAt (ampPeriod d) T' (charRootPos d G₀ F₀)) (hT'_ne : T' ≠ 0)
    (hnoncol : u₀ * (F₀ * (1 - (d : ℝ) * G₀)) + v₀ * (F₀ ^ 2 + G₀) ≠ 0)
    {q p₁ p₂ : ℝ → ℝ} (hsol : IsRadonCharSol d (fun t ↦ (charTraj d G₀ F₀ t).1)
      (fun t ↦ (charTraj d G₀ F₀ t).2) q p₁ p₂) (hq0 : q 0 = 1) (hp₁0 : p₁ 0 = u₀)
    (hp₂0 : p₂ 0 = v₀) : ∃ t_star > 0, q t_star = 0 := by
  set Gp := charRootPos d G₀ F₀; set T := ampPeriod d Gp
  obtain ⟨hGp, hTeq, -⟩ := charTraj_shift_charRootPos hd hG₀ hne
  have hTp : 0 < T := by dsimp [T]; rw [ampPeriod_def]; exact charTrajectoryPeriod_pos hd hGp.2
  obtain ⟨t₀, c₁, c₂, hsh, hc2, hcomb, hp10, hp20⟩ :=
    radon_decomp_coeffs hd hG₀ hne (u₀ := u₀) (v₀ := v₀)
  let γ₁ := fun t ↦ (charTraj d G₀ F₀ t).1; let γ₂ := fun t ↦ (charTraj d G₀ F₀ t).2
  let G := fun u ↦ (charTraj d Gp 0 u).1; let F := fun u ↦ (charTraj d Gp 0 u).2
  have hGF0 := isCharSol_charTraj hd (F₀ := F₀) hG₀
  have hp_eq := isRadonCharSolOn_eqOn_of_eq_at convex_univ hGF0.continuous_G.continuousOn
    hGF0.continuous_F.continuousOn (hsol.isRadonCharSolOn univ) (hcomb.isRadonCharSolOn univ)
    (mem_univ 0) (by simp [hq0]) (hp₁0.trans hp10.symm) (hp₂0.trans hp20.symm)
  obtain ⟨B, hBc, hBp, hBeq⟩ := integral_turnVariation_snd_eq_linear_add_periodic hd hGp.2 hT'
  have hv := isRadonCharSol_turnVariation hd hGp.2
  have ht := isRadonCharSol_tangentLinSol (isCharSol_charTraj hd (F₀ := 0) hGp.2)
  have hcτ : Continuous fun τ ↦ τ + t₀ := continuous_id.add continuous_const
  let B₁ : ℝ → ℝ := fun t ↦ 1 + c₁ * (γ₂ t - F₀) +
    c₂ * (-(T' / T) * t₀ * γ₂ t + B (t + t₀) - ∫ u in (0 : ℝ)..t₀, (turnVariation d Gp u).2)
  have hq_eq : ∀ t, q t = -(c₂ * T' / T) * t * γ₂ t + B₁ t := fun t ↦ by
    have hi1 : IntervalIntegrable (fun τ ↦ tangentLinSol1 G F (τ + t₀)) volume 0 t :=
      (ht.continuous_p₁.comp hcτ).intervalIntegrable 0 t
    have hi2 : IntervalIntegrable (fun τ ↦ (turnVariation d Gp (τ + t₀)).2) volume 0 t :=
      (hv.continuous_p₁.comp hcτ).intervalIntegrable 0 t
    have hc1 : (∫ τ in (0 : ℝ)..t, tangentLinSol1 G F (τ + t₀)) = γ₂ t - F₀ := by
      simpa [γ₂, charTraj_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦
        ((isCharSol_iff d γ₁ γ₂).mp hGF0 τ).2.congr_deriv
          (by rw [tangentLinSol1_def]; dsimp [G, F, γ₁, γ₂]; rw [hsh τ])) hi1
    have hc2' : (∫ τ in (0 : ℝ)..t, (turnVariation d Gp (τ + t₀)).2) = -(T' / T) * (t + t₀) *
        γ₂ t + B (t + t₀) - ∫ u in (0 : ℝ)..t₀, (turnVariation d Gp u).2 := by
      rw [intervalIntegral.integral_comp_add_right (fun u ↦ (turnVariation d Gp u).2) t₀,
        zero_add, show γ₂ t = (charTraj d Gp 0 (t + t₀)).2 from congrArg Prod.snd (hsh t),
        ← hBeq (t + t₀), ← intervalIntegral.integral_add_adjacent_intervals (hv.continuous_p₁
          |>.intervalIntegrable (μ := volume) 0 t₀) (hv.continuous_p₁.intervalIntegrable
          (μ := volume) t₀ (t + t₀))]; ring
    have hqt := (hp_eq t (mem_univ t)).1; dsimp only at hqt
    rw [hqt, intervalIntegral.integral_add (hi1.const_mul c₁) (hi2.const_mul c₂),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hc1, hc2']
    dsimp [B₁]; ring
  have hγ₂p : Function.Periodic γ₂ T := fun t ↦ by
    dsimp [T]; rw [← hTeq]; exact congrArg Prod.snd (periodic_charTraj hd (F₀ := F₀) hG₀ t)
  have hB₁c : Continuous B₁ := ((continuous_const.add (continuous_const.mul (hGF0.continuous_F.sub
    continuous_const))).add (continuous_const.mul (((continuous_const.mul hGF0.continuous_F).add
    (hBc.comp hcτ)).sub continuous_const)))
  obtain ⟨M, hM⟩ := exists_bound_of_periodic_continuous hTp hB₁c fun t ↦ by
    dsimp [B₁]; rw [hγ₂p t, add_right_comm t T t₀, hBp (t + t₀)]
  obtain ⟨u_pos, u_neg, hu_pos, hu_neg⟩ := exists_pos_neg_charTraj_snd hd hGp
  exact exists_pos_zero_of_linear_periodic (s₁ := u_pos - t₀) (s₂ := u_neg - t₀)
    hsol.continuous_q hq_eq hTp hγ₂p hM
    (by have h := congrArg Prod.snd (hsh (u_pos - t₀)); rw [sub_add_cancel] at h
        dsimp [γ₂]; rwa [h])
    (by have h := congrArg Prod.snd (hsh (u_neg - t₀)); rw [sub_add_cancel] at h
        dsimp [γ₂]; rwa [h])
    (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (hc2.mpr hnoncol) hT'_ne) hTp.ne'))

/-- **Finite-time blow-up of Eq. (21) whenever `T'(G_+) ≠ 0`** (non-collinear data). -/
theorem not_exists_isUVSolOn_Ici_of_deriv_ampPeriod_ne_zero
    {d : ℕ} (hd : 2 ≤ d) {G₀ F₀ T' : ℝ} (hG₀ : G₀ < 1 / (d : ℝ)) (hne : (G₀, F₀) ≠ (0, 0))
    (hT' : HasDerivAt (ampPeriod d) T' (charRootPos d G₀ F₀)) (hT'_ne : T' ≠ 0) :
    ¬ ∃ u v : ℝ → ℝ,
      IsUVSolOn d (Ici 0) (fun t ↦ (charTraj d G₀ F₀ t).1)
        (fun t ↦ (charTraj d G₀ F₀ t).2) u v ∧
      u 0 * (F₀ * (1 - (d : ℝ) * G₀)) + v 0 * (F₀ ^ 2 + G₀) ≠ 0 := by
  rintro ⟨u, v, huv, hnoncol⟩
  obtain ⟨_, _, _, _, _, hcomb, hp10, hp20⟩ :=
    radon_decomp_coeffs hd hG₀ hne (u₀ := u 0) (v₀ := v 0)
  obtain ⟨t_star, ht_pos, hqt⟩ := exists_pos_radon_q_eq_zero_of_deriv_ampPeriod_ne_zero hd hG₀ hne
    hT' hT'_ne hnoncol hcomb (by simp) hp10 hp20
  obtain ⟨q1, _, _, hsol_tilde, hq10, hp110, hp210, hq1_ne, _⟩ :=
    exists_isRadonCharSolOn_of_isUVSolOn (⟨le_rfl, ht_pos.le⟩ : (0 : ℝ) ∈ Icc 0 t_star)
      (huv.mono Icc_subset_Ici_self)
  have hGF0 := isCharSol_charTraj hd (F₀ := F₀) hG₀
  have heq := isRadonCharSolOn_eqOn_of_eq_at (convex_Icc 0 t_star) hGF0.continuous_G.continuousOn
    hGF0.continuous_F.continuousOn hsol_tilde (hcomb.isRadonCharSolOn (Icc 0 t_star))
    ⟨le_rfl, ht_pos.le⟩ (by simp [hq10]) (hp110.trans hp10.symm) (hp210.trans hp20.symm)
  exact hq1_ne t_star ⟨ht_pos.le, le_rfl⟩ ((heq t_star ⟨ht_pos.le, le_rfl⟩).1.trans hqt)

end TurningPointBlowup
end
end Papers.arxiv_2201_11099
