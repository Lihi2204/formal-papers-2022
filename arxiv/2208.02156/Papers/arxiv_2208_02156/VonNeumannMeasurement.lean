module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Ariel Caticha, "Entropic Dynamics and Quantum \"Measurement\"", arXiv:2208.02156 (v1),
   https://arxiv.org/abs/2208.02156. Original paper copyright (c) 2022 Ariel Caticha, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Indirect (von Neumann) Pointer Measurements (`arXiv:2208.02156`, Section 4)

This module formalizes the von Neumann indirect pointer measurement model from Section 4 of Ariel
Caticha, *Entropic Dynamics and Quantum "Measurement"* (`arXiv:2208.02156v1`):

1. **Pointer Hilbert space and $d$-dimensional Gaussian ready state (`Eq. (20)`)**:
   `PointerSpace d` ($\mathbb{R}^d$), `PointerL2 d` ($L^2(\mathbb{R}^d, \mathbb{C})$),
   `gaussianNormConst d σ` ($(2\pi\sigma^2)^{-d/4}$), `gaussianReadyWavefn`, `gaussianReadyState`,
   and unit $L^2(\mathbb{R}^d)$ normalization `isNormalizedState_gaussianReadyState`.
2. **Unitary pointer translation operator and joint system–pointer evolution (`Eqs. (18)–(22)`)**:
   `pointerShiftUnitary v` ($\hat{T}_v = e^{-i\hat{P}\cdot v/\hbar}$, shifting
   $|X\rangle \mapsto |X + v\rangle$, i.e. $\pi(X) \mapsto \pi(X - v)$), `jointVonNeumannUnitary`
   ($\hat{U}_M = \exp(-\frac{i}{\hbar}\hat{P}\hat{M})$ acting on
   $L^2(\kappa \times \mathbb{R}^d, \mathbb{C})$), and `jointVonNeumannUnitary_gaussianReadyState`
   showing that an initial product state $\sum_k c_k |s_k\rangle \otimes |\pi\rangle$ evolves into
   the entangled superposition $\sum_k c_k |s_k\rangle \otimes |\pi_{\alpha_k \hat{u}}\rangle$.
3. **Final pointer probability density (`Eq. (23)`)**:
   `vonNeumannPointerDensity`, `integrable_vonNeumannPointerDensity`, and
   `integral_vonNeumannPointerDensity_eq_tsum` ($\int \Pr(X_f)\,d^d X_f = \sum_k |c_k|^2 = 1$).
4. **Source formalization notes and sharp repairs (`Eqs. (18)–(23)`)**:
   - `vonNeumann_sign_discrepancy`: formal disproof showing that the interaction Hamiltonian
     $\hat{H}_M = -g(t)\hat{P}\hat{M}$ (`Eq. (18)`) with $\int g = 1$ gives
     $\exp(+\frac{i}{\hbar}\hat{P}\hat{M})$ (`Eq. (21)`), which shifts the Gaussian pointer in the
     opposite direction to $X_f = -\alpha_k$ rather than $+\alpha_k$ (`Eq. (22)`).
   - `vonNeumann_norm_discrepancy_1d` and `vonNeumann_norm_discrepancy_3d`: formal disproofs of
     the dimensional normalization mismatch between 1D scalar shifts $(X_f - \alpha_k)^2$ and the
     3D prefactor $N_X = (2\pi\sigma_\pi^2)^{-3/4}$ (`Eqs. (20), (22), (23)`).

## Source correspondence

Corresponds to `main.tex`, Section 4 (*"An illustration: von
Neumann measurements"*, lines 448–520):
- Equations (18)–(19) (lines 464–472): `pointerShiftUnitary`,
  `pointerShiftUnitary_apply_ae`, `pointerShiftUnitary_add`, `vonNeumann_sign_discrepancy`,
  `jointVonNeumannUnitary_sign_discrepancy`.
- Equation (20) (lines 481–485): `gaussianNormConst`, `gaussianReadyWavefn`, `gaussianReadyState`,
  `isNormalizedState_gaussianReadyState`, `vonNeumann_norm_discrepancy_1d`.
- Equations (21)–(22) (lines 489–499): `jointVonNeumannUnitary`,
  `jointProductState`, `jointVonNeumannUnitary_gaussianReadyState`.
- Equation (23) (lines 503–507): `vonNeumannPointerDensity`,
  `integrable_vonNeumannPointerDensity`, `integral_vonNeumannPointerDensity_eq_tsum`,
  `vonNeumann_norm_discrepancy_3d`.

## Formalization notes

Two discrepancies in `main.tex` (`arXiv:2208.02156v1`, lines
464–507) are formally disproved and repaired:
1. **Interaction sign (`Eqs. (18), (21)–(22)`)**: with generator convention
   $e^{-i\hat{P}\alpha/\hbar}|X\rangle = |X+\alpha\rangle$ (`Eq. (19)`),
   $\hat{H}_M = -g(t)\hat{P}\hat{M}$ produces $\exp(+\frac{i}{\hbar}\hat{P}\hat{M})$ (`Eq. (21)`),
   shifting $|X\rangle$ to $|X - \alpha_k\rangle$ (`vonNeumann_sign_discrepancy`). Repair:
   $\hat{H}_M = +g(t)\hat{P}\hat{M}$ gives
   $\exp(-\frac{i}{\hbar}\hat{P}\hat{M})|X\rangle = |X + \alpha_k\rangle$ (`Eq. (22)`).
2. **Pointer dimension and normalization (`Eqs. (20), (22)–(23)`)**: `Eq. (20)` uses $1$-dimensional
   integration $dX_i$ and `Eqs. (22)–(23)` subtract scalar eigenvalues $\alpha_k$ directly from
   $X_f$, which requires $1$-dimensional normalization $(2\pi\sigma_\pi^2)^{-1/4}$ rather than
   $(2\pi\sigma_\pi^2)^{-3/4}$ (`vonNeumann_norm_discrepancy_1d`), whereas in $d = 3$ dimensions a
   unit pointer vector $\hat{u} \in S^2$ (`‖u‖ = 1`) is required in $\|X_f - \alpha_k \hat{u}\|^2$
   (`vonNeumann_norm_discrepancy_3d`).
-/

public section

open MeasureTheory Complex Filter Topology
open scoped InnerProductSpace Real ENNReal

namespace Papers.arxiv_2208_02156

section PointerGaussianSpace

/-- $d$-dimensional Euclidean pointer position space $\mathbb{R}^d$. -/
abbrev PointerSpace (d : ℕ) : Type :=
  EuclideanSpace ℝ (Fin d)

/-- Complex Hilbert space $L^2(\mathbb{R}^d, \mathbb{C})$ of square-integrable pointer wave
functions. -/
abbrev PointerL2 (d : ℕ) : Type :=
  MeasureTheory.Lp ℂ 2 (volume : Measure (PointerSpace d))

/-- Composite system–pointer Hilbert space $L^2(\kappa \times \mathbb{R}^d, \mathbb{C})$ equipped
with counting measure on eigenstate labels $\kappa$ and Lebesgue volume on $\mathbb{R}^d$. -/
noncomputable abbrev JointVonNeumannL2 (κ : Type*) [MeasurableSpace κ] (d : ℕ) :=
  MeasureTheory.Lp ℂ 2 ((Measure.count : Measure κ).prod (volume : Measure (PointerSpace d)))

/-- Normalization constant $N_X = (2\pi\sigma^2)^{-d/4}$ for a $d$-dimensional Gaussian pointer
wave packet (`Eq. (20)`, `main.tex:485`, generalized to dimension $d$). -/
@[expose]
noncomputable def gaussianNormConst (d : ℕ) (σ : ℝ) : ℝ :=
  (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 4)

/-- Definitional expansion of `gaussianNormConst`. -/
lemma gaussianNormConst_def (d : ℕ) (σ : ℝ) :
    gaussianNormConst d σ = (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 4) :=
  rfl

/-- Positivity of `gaussianNormConst d σ` whenever $\sigma > 0$. -/
lemma gaussianNormConst_pos (d : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    0 < gaussianNormConst d σ := by
  rw [gaussianNormConst_def]
  exact Real.rpow_pos_of_pos (by positivity) _

/-- Squared normalization constant $N_X^2 = (2\pi\sigma^2)^{-d/2}$ (`Eq. (23)`, `main.tex:504`). -/
lemma gaussianNormConst_sq (d : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    gaussianNormConst d σ ^ 2 = (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) := by
  rw [gaussianNormConst_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 1
  push_cast
  ring

/-- Initial "ready" Gaussian pointer wave function
$\pi(X) = N_X \exp\bigl(-\|X\|^2 / (4\sigma^2)\bigr)$ centered at $X = 0$
(`Eq. (20)`, `main.tex:482–485`). -/
@[expose]
noncomputable def gaussianReadyWavefn (d : ℕ) (σ : ℝ) (X : PointerSpace d) : ℂ :=
  (gaussianNormConst d σ : ℂ) * Complex.exp (-((‖X‖ ^ 2 / (4 * σ ^ 2) : ℝ) : ℂ))

/-- Definitional expansion of `gaussianReadyWavefn`. -/
lemma gaussianReadyWavefn_def (d : ℕ) (σ : ℝ) (X : PointerSpace d) :
    gaussianReadyWavefn d σ X =
      (gaussianNormConst d σ : ℂ) * Complex.exp (-((‖X‖ ^ 2 / (4 * σ ^ 2) : ℝ) : ℂ)) :=
  rfl

/-- Pointwise squared modulus $|\pi(X)|^2 = N_X^2 \exp\bigl(-\|X\|^2 / (2\sigma^2)\bigr)$. -/
@[simp]
lemma norm_sq_gaussianReadyWavefn (d : ℕ) {σ : ℝ} (hσ : 0 < σ) (X : PointerSpace d) :
    ‖gaussianReadyWavefn d σ X‖ ^ 2 =
      (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-(‖X‖ ^ 2 / (2 * σ ^ 2))) := by
  rw [gaussianReadyWavefn_def, norm_mul, Complex.norm_real, ← Complex.ofReal_neg,
    Complex.norm_exp_ofReal, Real.norm_of_nonneg (gaussianNormConst_pos d hσ).le, mul_pow,
    gaussianNormConst_sq d hσ, ← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

/-- Measurability of `gaussianReadyWavefn d σ`. -/
lemma measurable_gaussianReadyWavefn (d : ℕ) (σ : ℝ) :
    Measurable (gaussianReadyWavefn d σ) := by
  unfold gaussianReadyWavefn
  fun_prop

/-- Integrability of $X \mapsto \exp(-b \|X\|^2)$ on $\mathbb{R}^d$ for $b > 0$. -/
lemma integrable_exp_neg_mul_norm_sq (d : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun X : PointerSpace d ↦ Real.exp (-b * ‖X‖ ^ 2)) volume := by
  refine ((PiLp.volume_preserving_toLp (Fin d)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
    (g := fun X : PointerSpace d ↦ Real.exp (-b * ‖X‖ ^ 2))).mp ?_
  have heq : ((fun X : PointerSpace d ↦ Real.exp (-b * ‖X‖ ^ 2)) ∘ WithLp.toLp 2) =
      fun x : Fin d → ℝ ↦ ∏ i : Fin d, Real.exp (-b * x i ^ 2) := by
    ext x
    simp only [Function.comp_apply, PiLp.norm_sq_eq_of_L2,
      Real.norm_eq_abs, sq_abs, Finset.mul_sum, Real.exp_sum]
  rw [heq]
  exact Integrable.fintype_prod (fun _ : Fin d ↦ integrable_exp_neg_mul_sq hb)

/-- Exact $d$-dimensional Gaussian integral:
$$\int_{\mathbb{R}^d} e^{-b \|X\|^2}\, d^d X = \left(\sqrt{\frac{\pi}{b}}\right)^d.$$ -/
theorem integral_exp_neg_mul_norm_sq (d : ℕ) (b : ℝ) :
    ∫ X : PointerSpace d, Real.exp (-b * ‖X‖ ^ 2) = (Real.sqrt (Real.pi / b)) ^ d := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  have heq : (fun x : Fin d → ℝ ↦ Real.exp (-b * ‖WithLp.toLp 2 x‖ ^ 2)) =
      fun x : Fin d → ℝ ↦ ∏ i : Fin d, Real.exp (-b * x i ^ 2) := by
    ext x
    simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, Finset.mul_sum, Real.exp_sum]
  rw [heq, integral_fintype_prod_volume_eq_pow (fun t : ℝ ↦ Real.exp (-b * t ^ 2)),
    integral_gaussian b, Fintype.card_fin]

/-- Exact $d$-dimensional translated Gaussian integral:
$$\int_{\mathbb{R}^d} e^{-b \|X - v\|^2}\, d^d X = \left(\sqrt{\frac{\pi}{b}}\right)^d.$$ -/
theorem integral_exp_neg_mul_norm_sub_sq (d : ℕ) (b : ℝ) (v : PointerSpace d) :
    ∫ X : PointerSpace d, Real.exp (-b * ‖X - v‖ ^ 2) = (Real.sqrt (Real.pi / b)) ^ d := by
  have hmp : MeasurePreserving (fun X : PointerSpace d ↦ X - v) volume volume :=
    measurePreserving_sub_right volume v
  exact (hmp.integral_comp (Homeomorph.subRight v).measurableEmbedding
    (g := fun Y : PointerSpace d ↦ Real.exp (-b * ‖Y‖ ^ 2))).trans
    (integral_exp_neg_mul_norm_sq d b)

/-- Integrability of $X \mapsto \exp(-b \|X - v\|^2)$ on $\mathbb{R}^d$ for $b > 0$. -/
lemma integrable_exp_neg_mul_norm_sub_sq (d : ℕ) {b : ℝ} (hb : 0 < b) (v : PointerSpace d) :
    Integrable (fun X : PointerSpace d ↦ Real.exp (-b * ‖X - v‖ ^ 2)) volume := by
  have hmp : MeasurePreserving (fun X : PointerSpace d ↦ X - v) volume volume :=
    measurePreserving_sub_right volume v
  exact (hmp.integrable_comp_emb (Homeomorph.subRight v).measurableEmbedding).mpr
    (integrable_exp_neg_mul_norm_sq d hb)

/-- Membership of `gaussianReadyWavefn d σ` in $L^2(\mathbb{R}^d, \mathbb{C})$ for $\sigma > 0$. -/
lemma gaussianReadyWavefn_memLp (d : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    MemLp (gaussianReadyWavefn d σ) 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm
    (measurable_gaussianReadyWavefn d σ).aestronglyMeasurable).mpr ?_
  have heq : (fun X : PointerSpace d ↦ ‖gaussianReadyWavefn d σ X‖ ^ 2) =
      fun X : PointerSpace d ↦
        (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-(2 * σ ^ 2)⁻¹ * ‖X‖ ^ 2) := by
    ext X
    rw [norm_sq_gaussianReadyWavefn d hσ X]
    ring_nf
  rw [heq]
  exact (integrable_exp_neg_mul_norm_sq d (by positivity)).const_mul _

/-- The normalized initial "ready" pointer state $|\pi\rangle \in L^2(\mathbb{R}^d, \mathbb{C})$
(`Eq. (20)`, `main.tex:482–485`). -/
noncomputable def gaussianReadyState (d : ℕ) (σ : ℝ) (hσ : 0 < σ) : PointerL2 d :=
  MemLp.toLp (gaussianReadyWavefn d σ) (gaussianReadyWavefn_memLp d hσ)

/-- Pointwise a.e. identification of `gaussianReadyState d σ hσ` with `gaussianReadyWavefn d σ`. -/
lemma gaussianReadyState_coeFn_ae (d : ℕ) (σ : ℝ) (hσ : 0 < σ) :
    (gaussianReadyState d σ hσ : PointerSpace d → ℂ) =ᵐ[volume] gaussianReadyWavefn d σ :=
  MemLp.coeFn_toLp _

/-- Squared $L^2(\mathbb{R}^d)$ norm identity for `PointerL2 d`. -/
lemma norm_sq_pointerL2_eq_integral {d : ℕ} (phi : PointerL2 d) :
    ‖phi‖ ^ 2 = ∫ X, ‖phi X‖ ^ 2 := by
  have h1 : (‖phi‖ ^ 2 : ℂ) = ⟪phi, phi⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K]; simp
  rw [L2.inner_def] at h1
  have hae : (fun X ↦ ⟪phi X, phi X⟫_ℂ) = fun X ↦ ((‖phi X‖ ^ 2 : ℝ) : ℂ) := by
    ext X; rw [inner_self_eq_norm_sq_to_K]; simp
  have hint_c : ∫ X, ((‖phi X‖ ^ 2 : ℝ) : ℂ) = ((∫ X, ‖phi X‖ ^ 2 : ℝ) : ℂ) := integral_ofReal
  rw [hae, hint_c, ← Complex.ofReal_pow] at h1
  exact Complex.ofReal_injective h1

/-- Helper identity canceling $(2\pi\sigma^2)^{-d/2} \cdot (\sqrt{2\pi\sigma^2})^d = 1$. -/
private lemma gaussianNormConst_sq_mul_sqrt_pow (d : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) * (Real.sqrt (Real.pi / (2 * σ ^ 2)⁻¹)) ^ d = 1 := by
  have hpi : Real.pi / (2 * σ ^ 2)⁻¹ = 2 * Real.pi * σ ^ 2 := by rw [div_inv_eq_mul]; ring
  rw [hpi, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast ((2 * Real.pi * σ ^ 2) ^ (1 / 2 : ℝ)) d,
    ← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity)]
  have hexp : -(d : ℝ) / 2 + (1 / 2 : ℝ) * (d : ℝ) = 0 := by ring
  rw [hexp, Real.rpow_zero]

/-- Normalization of the $d$-dimensional Gaussian pointer ready state (`Eq. (20)`, repaired to
dimension $d$): $\langle \pi \mid \pi \rangle = \int_{\mathbb{R}^d} |\pi(X)|^2\,d^dX = 1$. -/
theorem isNormalizedState_gaussianReadyState (d : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    QuantumInformation.IsNormalizedState (gaussianReadyState d σ hσ) := by
  rw [QuantumInformation.isNormalizedState_iff, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
    norm_sq_pointerL2_eq_integral]
  have hint : ∫ X : PointerSpace d, ‖gaussianReadyState d σ hσ X‖ ^ 2 =
      ∫ X : PointerSpace d, ‖gaussianReadyWavefn d σ X‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [gaussianReadyState_coeFn_ae d σ hσ] with X hX
    rw [hX]
  rw [hint]
  have heq : (fun X : PointerSpace d ↦ ‖gaussianReadyWavefn d σ X‖ ^ 2) =
      fun X : PointerSpace d ↦
        (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-(2 * σ ^ 2)⁻¹ * ‖X‖ ^ 2) := by
    ext X; rw [norm_sq_gaussianReadyWavefn d hσ X]; ring_nf
  rw [heq, integral_const_mul, integral_exp_neg_mul_norm_sq d (2 * σ ^ 2)⁻¹]
  exact gaussianNormConst_sq_mul_sqrt_pow d hσ

end PointerGaussianSpace

section UnitaryPointerTranslation

/-- Helper lemma canceling inverse measure-preserving `Lp` compositions. -/
lemma compMeasurePreserving_cancel {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {e₁ e₂ : α ≃ᵐ α} (he₁ : MeasurePreserving e₁ μ μ) (he₂ : MeasurePreserving e₂ μ μ)
    (hinv : ∀ x, e₂ (e₁ x) = x) (f : MeasureTheory.Lp ℂ 2 μ) :
    Lp.compMeasurePreserving e₁ he₁ (Lp.compMeasurePreserving e₂ he₂ f) = f := by
  ext1
  have h1 := Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving e₂ he₂ f) he₁
  have h2 := he₁.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f he₂)
  filter_upwards [h1, h2] with x hx1 hx2
  rw [hx1, Function.comp_apply, hx2, Function.comp_apply, hinv]

/-- Spatial translation measurable equivalence $X \mapsto X - v$ on $\mathbb{R}^d$. -/
@[expose]
def subRightMeasurableEquiv (d : ℕ) (v : PointerSpace d) :
    PointerSpace d ≃ᵐ PointerSpace d :=
  (Homeomorph.subRight v).toMeasurableEquiv

@[simp]
lemma subRightMeasurableEquiv_apply (d : ℕ) (v X : PointerSpace d) :
    subRightMeasurableEquiv d v X = X - v :=
  rfl

@[simp]
lemma subRightMeasurableEquiv_symm_apply (d : ℕ) (v X : PointerSpace d) :
    (subRightMeasurableEquiv d v).symm X = X + v :=
  rfl

lemma measurePreserving_subRightMeasurableEquiv (d : ℕ) (v : PointerSpace d) :
    MeasurePreserving (subRightMeasurableEquiv d v) volume volume :=
  measurePreserving_sub_right volume v

/-- Unitary spatial translation operator $\hat{T}_v = \exp(-i \hat{P} \cdot v / \hbar)$ on
$L^2(\mathbb{R}^d, \mathbb{C})$ (`Eq. (19)`, `main.tex:471`), acting on position kets as
$|X\rangle \mapsto |X + v\rangle$, i.e. $(\hat{T}_v \pi)(X) = \pi(X - v)$. -/
noncomputable def pointerShiftUnitary {d : ℕ} (v : PointerSpace d) :
    PointerL2 d ≃ₗᵢ[ℂ] PointerL2 d where
  toLinearMap :=
    Lp.compMeasurePreservingₗ ℂ (subRightMeasurableEquiv d v)
      (measurePreserving_subRightMeasurableEquiv d v)
  invFun :=
    Lp.compMeasurePreserving (subRightMeasurableEquiv d v).symm
      (measurePreserving_subRightMeasurableEquiv d v).symm
  left_inv phi := compMeasurePreserving_cancel
    (measurePreserving_subRightMeasurableEquiv d v).symm
    (measurePreserving_subRightMeasurableEquiv d v)
    (subRightMeasurableEquiv d v).apply_symm_apply phi
  right_inv phi := compMeasurePreserving_cancel
    (measurePreserving_subRightMeasurableEquiv d v)
    (measurePreserving_subRightMeasurableEquiv d v).symm
    (subRightMeasurableEquiv d v).symm_apply_apply phi
  norm_map' phi :=
    Lp.norm_compMeasurePreserving phi (measurePreserving_subRightMeasurableEquiv d v)

/-- Pointwise a.e. action of `pointerShiftUnitary`: $(\hat{T}_v \pi)(X) = \pi(X - v)$ a.e.
(`Eq. (19)`, `main.tex:471`). -/
lemma pointerShiftUnitary_apply_ae {d : ℕ} (v : PointerSpace d) (phi : PointerL2 d) :
    (pointerShiftUnitary v phi : PointerSpace d → ℂ) =ᵐ[volume] fun X ↦ phi (X - v) :=
  (Lp.coeFn_compMeasurePreserving phi (measurePreserving_subRightMeasurableEquiv d v)).trans
    (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- Group homomorphism law for `pointerShiftUnitary`: $\hat{T}_u \hat{T}_v = \hat{T}_{u + v}$
(`Eq. (19)`). -/
theorem pointerShiftUnitary_add {d : ℕ} (u v : PointerSpace d) (phi : PointerL2 d) :
    pointerShiftUnitary u (pointerShiftUnitary v phi) = pointerShiftUnitary (u + v) phi := by
  ext1
  filter_upwards [pointerShiftUnitary_apply_ae u (pointerShiftUnitary v phi),
    (measurePreserving_subRightMeasurableEquiv d u).quasiMeasurePreserving.ae
      (pointerShiftUnitary_apply_ae v phi),
    pointerShiftUnitary_apply_ae (u + v) phi] with X h1 h2 h3
  dsimp only [Function.comp_apply, subRightMeasurableEquiv_apply] at h2
  rw [h1, h2, h3, sub_sub, add_comm u v]

/-- Action of `pointerShiftUnitary v` on the Gaussian ready state $|\pi\rangle$:
$(\hat{T}_v \pi)(X) = N_X \exp\bigl(-\|X - v\|^2 / (4\sigma^2)\bigr)$ a.e.
(`Eqs. (19)–(20), (22)`). -/
theorem pointerShiftUnitary_gaussianReadyState (d : ℕ) {σ : ℝ} (hσ : 0 < σ)
    (v : PointerSpace d) :
    (pointerShiftUnitary v (gaussianReadyState d σ hσ) : PointerSpace d → ℂ) =ᵐ[volume]
      fun X ↦ gaussianReadyWavefn d σ (X - v) := by
  filter_upwards [pointerShiftUnitary_apply_ae v (gaussianReadyState d σ hσ),
    (measurePreserving_subRightMeasurableEquiv d v).quasiMeasurePreserving.ae
      (gaussianReadyState_coeFn_ae d σ hσ)] with X h1 h2
  rw [h1]
  exact h2

/-- Controlled shift measurable equivalence $(k, X) \mapsto (k, X - \alpha_k \hat{u})$ on
$\kappa \times \mathbb{R}^d$. -/
@[expose]
def jointShiftMeasurableEquiv {κ : Type*} [MeasurableSpace κ] [MeasurableSingletonClass κ]
    [Countable κ] (d : ℕ) (α : κ → ℝ) (u : PointerSpace d) :
    (κ × PointerSpace d) ≃ᵐ (κ × PointerSpace d) where
  toFun p := (p.1, p.2 - α p.1 • u)
  invFun p := (p.1, p.2 + α p.1 • u)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  measurable_toFun :=
    measurable_fst.prodMk
      (measurable_snd.sub ((measurable_of_countable α).comp measurable_fst |>.smul_const u))
  measurable_invFun :=
    measurable_fst.prodMk
      (measurable_snd.add ((measurable_of_countable α).comp measurable_fst |>.smul_const u))

@[simp]
lemma jointShiftMeasurableEquiv_apply {κ : Type*} [MeasurableSpace κ] [MeasurableSingletonClass κ]
    [Countable κ] (d : ℕ) (α : κ → ℝ) (u : PointerSpace d) (p : κ × PointerSpace d) :
    jointShiftMeasurableEquiv d α u p = (p.1, p.2 - α p.1 • u) :=
  rfl

lemma measurePreserving_jointShiftMeasurableEquiv {κ : Type*} [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [Countable κ] (d : ℕ) (α : κ → ℝ) (u : PointerSpace d) :
    MeasurePreserving (jointShiftMeasurableEquiv d α u)
      ((Measure.count : Measure κ).prod (volume : Measure (PointerSpace d)))
      ((Measure.count : Measure κ).prod (volume : Measure (PointerSpace d))) := by
  refine ⟨(jointShiftMeasurableEquiv d α u).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (jointShiftMeasurableEquiv d α u).measurable hs,
    Measure.prod_apply ((jointShiftMeasurableEquiv d α u).measurable hs),
    Measure.prod_apply hs]
  refine lintegral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
  dsimp only
  have hpre : Prod.mk k ⁻¹' (⇑(jointShiftMeasurableEquiv d α u) ⁻¹' s) =
      (fun X : PointerSpace d ↦ X - α k • u) ⁻¹' (Prod.mk k ⁻¹' s) := by
    ext X; simp
  have hsk : MeasurableSet (Prod.mk k ⁻¹' s) := hs.preimage measurable_prodMk_left
  rw [hpre]
  exact (measurePreserving_sub_right (volume : Measure (PointerSpace d))
    (α k • u)).measure_preimage hsk.nullMeasurableSet

/-- Unitary von Neumann measurement evolution operator
$\hat{U}_M = \exp(-\frac{i}{\hbar}\hat{P}\hat{M})$ acting on the composite system–pointer
Hilbert space $L^2(\kappa \times \mathbb{R}^d, \mathbb{C})$ (`Eqs. (18), (21)–(22)`,
repaired so $\hat{H}_M = +g(t)\hat{P}\hat{M}$
shifts $|s_k\rangle|X\rangle \mapsto |s_k\rangle|X + \alpha_k \hat{u}\rangle$). -/
noncomputable def jointVonNeumannUnitary {κ : Type*} [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [Countable κ] (d : ℕ) (α : κ → ℝ) (u : PointerSpace d) :
    JointVonNeumannL2 κ d ≃ₗᵢ[ℂ] JointVonNeumannL2 κ d where
  toLinearMap :=
    Lp.compMeasurePreservingₗ ℂ (jointShiftMeasurableEquiv d α u)
      (measurePreserving_jointShiftMeasurableEquiv d α u)
  invFun :=
    Lp.compMeasurePreserving (jointShiftMeasurableEquiv d α u).symm
      (measurePreserving_jointShiftMeasurableEquiv d α u).symm
  left_inv Ψ := compMeasurePreserving_cancel
    (measurePreserving_jointShiftMeasurableEquiv d α u).symm
    (measurePreserving_jointShiftMeasurableEquiv d α u)
    (jointShiftMeasurableEquiv d α u).apply_symm_apply Ψ
  right_inv Ψ := compMeasurePreserving_cancel
    (measurePreserving_jointShiftMeasurableEquiv d α u)
    (measurePreserving_jointShiftMeasurableEquiv d α u).symm
    (jointShiftMeasurableEquiv d α u).symm_apply_apply Ψ
  norm_map' Ψ :=
    Lp.norm_compMeasurePreserving Ψ (measurePreserving_jointShiftMeasurableEquiv d α u)

/-- Pointwise a.e. action of `jointVonNeumannUnitary` (`Eq. (22)`). -/
lemma jointVonNeumannUnitary_apply_ae {κ : Type*} [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [Countable κ] (d : ℕ) (α : κ → ℝ) (u : PointerSpace d)
    (Ψ : JointVonNeumannL2 κ d) :
    (jointVonNeumannUnitary d α u Ψ : κ × PointerSpace d → ℂ) =ᵐ[
      (Measure.count : Measure κ).prod (volume : Measure (PointerSpace d))]
      fun p ↦ Ψ (p.1, p.2 - α p.1 • u) :=
  (Lp.coeFn_compMeasurePreserving Ψ (measurePreserving_jointShiftMeasurableEquiv d α u)).trans
    (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- Product wave function $(k, X) \mapsto c_k \pi(X)$ on $\kappa \times \mathbb{R}^d$. -/
def jointProductWavefn {κ : Type*} {d : ℕ} (c : κ → ℂ) (phi : PointerSpace d → ℂ)
    (p : κ × PointerSpace d) : ℂ :=
  c p.1 * phi p.2

/-- Membership of `jointProductWavefn c phi` in $L^2(\kappa \times \mathbb{R}^d, \mathbb{C})$
when $\sum_k |c_k|^2 < \infty$ and $\phi \in L^2(\mathbb{R}^d)$. -/
lemma jointProductWavefn_memLp {κ : Type*} [MeasurableSpace κ] [MeasurableSingletonClass κ]
    [Countable κ] (d : ℕ) (c : κ → ℂ) (hc : Summable (fun k ↦ ‖c k‖ ^ 2))
    (phi : PointerL2 d) :
    MemLp (jointProductWavefn c phi) 2
      ((Measure.count : Measure κ).prod (volume : Measure (PointerSpace d))) := by
  have hc_meas : AEStronglyMeasurable (fun p : κ × PointerSpace d ↦ c p.1)
      ((Measure.count : Measure κ).prod volume) :=
    (measurable_of_countable c).comp measurable_fst |>.aestronglyMeasurable
  have hphi_meas : AEStronglyMeasurable (fun p : κ × PointerSpace d ↦ phi p.2)
      ((Measure.count : Measure κ).prod volume) :=
    (Lp.aestronglyMeasurable phi).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hprod_meas : AEStronglyMeasurable (jointProductWavefn c phi)
      ((Measure.count : Measure κ).prod volume) :=
    hc_meas.mul hphi_meas
  refine (memLp_two_iff_integrable_sq_norm hprod_meas).mpr ?_
  have hphi_int : Integrable (fun X : PointerSpace d ↦ ‖phi X‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable phi)).mp (Lp.memLp phi)
  have hc_int : Integrable (fun k : κ ↦ ‖c k‖ ^ 2) Measure.count :=
    integrable_count_iff.mpr (by simpa [Real.norm_of_nonneg (sq_nonneg _)] using hc)
  have hprod : Integrable (fun p : κ × PointerSpace d ↦ ‖c p.1‖ ^ 2 * ‖phi p.2‖ ^ 2)
      ((Measure.count : Measure κ).prod volume) :=
    hc_int.mul_prod hphi_int
  refine hprod.congr (Filter.Eventually.of_forall fun p ↦ ?_)
  simp only [jointProductWavefn, norm_mul, mul_pow]

/-- Initial separable system–pointer product state
$|\psi\rangle \otimes |\pi\rangle = \sum_k c_k |s_k\rangle \otimes |\pi\rangle$ in
$L^2(\kappa \times \mathbb{R}^d, \mathbb{C})$ (`Eq. (21)`, `main.tex:489`). -/
noncomputable def jointProductState {κ : Type*} [MeasurableSpace κ] [MeasurableSingletonClass κ]
    [Countable κ] (d : ℕ) (c : κ → ℂ) (hc : Summable (fun k ↦ ‖c k‖ ^ 2))
    (phi : PointerL2 d) : JointVonNeumannL2 κ d :=
  MemLp.toLp (jointProductWavefn c phi) (jointProductWavefn_memLp d c hc phi)

/-- Entangled post-measurement system–pointer state (`Eq. (22)`,
`main.tex:496–498`, repaired to dimension $d$ and unit pointer vector $\hat{u}$):
$$\hat{U}_M |\psi\pi\rangle = N_X \sum_k c_k \int d^d X_f\,
e^{-\|X_f - \alpha_k \hat{u}\|^2 / (4\sigma_\pi^2)} |s_k\rangle |X_f\rangle.$$ -/
theorem jointVonNeumannUnitary_gaussianReadyState {κ : Type*} [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [Countable κ] (d : ℕ) (c : κ → ℂ)
    (hc : Summable (fun k ↦ ‖c k‖ ^ 2)) (α : κ → ℝ) (u : PointerSpace d)
    {σ : ℝ} (hσ : 0 < σ) :
    (jointVonNeumannUnitary d α u
      (jointProductState d c hc (gaussianReadyState d σ hσ)) : κ × PointerSpace d → ℂ) =ᵐ[
        (Measure.count : Measure κ).prod (volume : Measure (PointerSpace d))]
      fun p ↦ c p.1 * gaussianReadyWavefn d σ (p.2 - α p.1 • u) := by
  have hae1 := jointVonNeumannUnitary_apply_ae d α u
    (jointProductState d c hc (gaussianReadyState d σ hσ))
  have hae2 := (measurePreserving_jointShiftMeasurableEquiv d α u).quasiMeasurePreserving.ae
    (MemLp.coeFn_toLp (jointProductWavefn_memLp d c hc (gaussianReadyState d σ hσ)))
  have hshift_meas : Measurable (fun p : κ × PointerSpace d ↦ p.2 - α p.1 • u) :=
    measurable_snd.sub ((measurable_of_countable α).comp measurable_fst |>.smul_const u)
  have hae_ready : (fun p : κ × PointerSpace d ↦ gaussianReadyState d σ hσ (p.2 - α p.1 • u)) =ᵐ[
      (Measure.count : Measure κ).prod (volume : Measure (PointerSpace d))]
      fun p ↦ gaussianReadyWavefn d σ (p.2 - α p.1 • u) := by
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      ((Lp.stronglyMeasurable _).measurable.comp hshift_meas)
      ((measurable_gaussianReadyWavefn d σ).comp hshift_meas))).mpr ?_
    refine Filter.Eventually.of_forall fun k ↦ ?_
    exact (measurePreserving_sub_right (volume : Measure (PointerSpace d))
      (α k • u)).quasiMeasurePreserving.ae (gaussianReadyState_coeFn_ae d σ hσ)
  filter_upwards [hae1, hae2, hae_ready] with p h1 h2 h3
  change (jointProductState d c hc (gaussianReadyState d σ hσ)) (p.1, p.2 - α p.1 • u) =
    c p.1 * gaussianReadyState d σ hσ (p.2 - α p.1 • u) at h2
  rw [h1, h2, h3]

end UnitaryPointerTranslation

section PointerMixtureAndNotes

/-- Final pointer probability density (`Eq. (23)`, `main.tex:504–505`,
repaired to dimension $d$ and unit pointer vector $\hat{u}$):
$$\Pr(X_f) = \sum_k |c_k|^2 \frac{1}{(2\pi\sigma_\pi^2)^{d/2}}
e^{-\|X_f - \alpha_k \hat{u}\|^2 / (2\sigma_\pi^2)}.$$ -/
@[expose]
noncomputable def vonNeumannPointerDensity {κ : Type*} (c : κ → ℂ) (α : κ → ℝ)
    {d : ℕ} (u : PointerSpace d) (σ : ℝ) (X_f : PointerSpace d) : ℝ :=
  ∑' k, ‖c k‖ ^ 2 *
    ((2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-(‖X_f - α k • u‖ ^ 2 / (2 * σ ^ 2))))

/-- Definitional expansion of `vonNeumannPointerDensity`. -/
lemma vonNeumannPointerDensity_def {κ : Type*} (c : κ → ℂ) (α : κ → ℝ)
    {d : ℕ} (u : PointerSpace d) (σ : ℝ) (X_f : PointerSpace d) :
    vonNeumannPointerDensity c α u σ X_f = ∑' k, ‖c k‖ ^ 2 *
      ((2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) *
        Real.exp (-(‖X_f - α k • u‖ ^ 2 / (2 * σ ^ 2)))) :=
  rfl

/-- Nonnegativity of `vonNeumannPointerDensity`. -/
lemma vonNeumannPointerDensity_nonneg {κ : Type*} (c : κ → ℂ) (α : κ → ℝ)
    {d : ℕ} (u : PointerSpace d) (σ : ℝ) (X_f : PointerSpace d) :
    0 ≤ vonNeumannPointerDensity c α u σ X_f := by
  rw [vonNeumannPointerDensity_def]
  exact tsum_nonneg fun k ↦ by positivity

/-- Single-branch pointer integral normalization (`Eq. (23)` / `Eq. (35)`):
$$\int_{\mathbb{R}^d} (2\pi\sigma^2)^{-d/2} e^{-\|X_f - v\|^2 / (2\sigma^2)}\, d^d X_f = 1.$$ -/
theorem integral_shiftedGaussianDensity_eq_one (d : ℕ) {σ : ℝ} (hσ : 0 < σ)
    (v : PointerSpace d) :
    ∫ X_f : PointerSpace d,
      (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-(‖X_f - v‖ ^ 2 / (2 * σ ^ 2))) = 1 := by
  have heq : (fun X_f : PointerSpace d ↦
      (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-(‖X_f - v‖ ^ 2 / (2 * σ ^ 2)))) =
      fun X_f : PointerSpace d ↦
        (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-(2 * σ ^ 2)⁻¹ * ‖X_f - v‖ ^ 2) := by
    ext X_f; ring_nf
  rw [heq, integral_const_mul, integral_exp_neg_mul_norm_sub_sq d (2 * σ ^ 2)⁻¹ v]
  exact gaussianNormConst_sq_mul_sqrt_pow d hσ

/-- Branch-wise integrability and norm summability helper for `vonNeumannPointerDensity`. -/
private lemma vonNeumannPointerBranch_integrable_and_summable {κ : Type*} (c : κ → ℂ)
    (hc : Summable (fun k ↦ ‖c k‖ ^ 2)) (α : κ → ℝ) {d : ℕ} (u : PointerSpace d)
    {σ : ℝ} (hσ : 0 < σ) :
    let g : κ → PointerSpace d → ℝ := fun k X_f ↦ ‖c k‖ ^ 2 *
      ((2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) *
        Real.exp (-(‖X_f - α k • u‖ ^ 2 / (2 * σ ^ 2))))
    (∀ k, Integrable (g k) volume) ∧ Summable (fun k ↦ ∫ X_f, ‖g k X_f‖) := by
  intro g
  dsimp only [g]
  refine ⟨fun k ↦ ?_, ?_⟩
  · have heq : (fun X_f ↦ ‖c k‖ ^ 2 *
        ((2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) *
          Real.exp (-(‖X_f - α k • u‖ ^ 2 / (2 * σ ^ 2))))) =
        fun X_f ↦ (‖c k‖ ^ 2 * (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2)) *
          Real.exp (-(2 * σ ^ 2)⁻¹ * ‖X_f - α k • u‖ ^ 2) := by
      ext X_f; ring_nf
    rw [heq]
    exact (integrable_exp_neg_mul_norm_sub_sq d (by positivity) (α k • u)).const_mul _
  · have hnorm_eq : (fun k ↦ ∫ X_f, ‖‖c k‖ ^ 2 *
        ((2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) *
          Real.exp (-(‖X_f - α k • u‖ ^ 2 / (2 * σ ^ 2))))‖) = fun k ↦ ‖c k‖ ^ 2 := by
      ext k
      have hpos : ∀ X_f, ‖‖c k‖ ^ 2 *
          ((2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) *
            Real.exp (-(‖X_f - α k • u‖ ^ 2 / (2 * σ ^ 2))))‖ =
          ‖c k‖ ^ 2 * ((2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) *
            Real.exp (-(‖X_f - α k • u‖ ^ 2 / (2 * σ ^ 2)))) := fun _ ↦
        Real.norm_of_nonneg (by positivity)
      simp_rw [hpos]
      rw [integral_const_mul, integral_shiftedGaussianDensity_eq_one d hσ (α k • u), mul_one]
    rw [hnorm_eq]
    exact hc

/-- Integrability of `vonNeumannPointerDensity c α u σ` over $\mathbb{R}^d$ whenever
$\sum_k |c_k|^2 < \infty$ (`Eq. (23)`). -/
theorem integrable_vonNeumannPointerDensity {κ : Type*} [Countable κ]
    (c : κ → ℂ) (hc : Summable (fun k ↦ ‖c k‖ ^ 2)) (α : κ → ℝ)
    {d : ℕ} (u : PointerSpace d) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (vonNeumannPointerDensity c α u σ) volume := by
  let g : κ → PointerSpace d → ℝ := fun k X_f ↦ ‖c k‖ ^ 2 *
    ((2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-(‖X_f - α k • u‖ ^ 2 / (2 * σ ^ 2))))
  obtain ⟨hg_int, hg_norm⟩ := vonNeumannPointerBranch_integrable_and_summable c hc α u hσ
  change Integrable (fun X_f ↦ ∑' k, g k X_f) volume
  refine ⟨AEStronglyMeasurable.tsum fun k ↦ (hg_int k).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have h_enorm : ∀ k : κ, ∫⁻ X_f, ‖g k X_f‖ₑ = ENNReal.ofReal (∫ X_f, ‖g k X_f‖) := fun k ↦ by
    simp_rw [← ofReal_norm]
    exact (ofReal_integral_eq_lintegral_ofReal (hg_int k).norm
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)).symm
  have h_ne_top : (∑' k, ∫⁻ X_f, ‖g k X_f‖ₑ) ≠ ⊤ := by
    simp_rw [h_enorm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) hg_norm]
    exact ENNReal.ofReal_ne_top
  calc ∫⁻ X_f, ‖∑' k, g k X_f‖ₑ
      ≤ ∫⁻ X_f, ∑' k, ‖g k X_f‖ₑ :=
        lintegral_mono fun _ ↦ eNorm_tsum_le_tsum_eNorm
    _ = ∑' k, ∫⁻ X_f, ‖g k X_f‖ₑ :=
        lintegral_tsum fun k ↦ (hg_int k).aestronglyMeasurable.eNorm
    _ < ⊤ := lt_top_iff_ne_top.mpr h_ne_top

/-- Total probability conservation for the final von Neumann pointer density (`Eq. (23)`):
$\int_{\mathbb{R}^d} \Pr(X_f)\, d^d X_f = \sum_k |c_k|^2$ (which equals $1$ for any normalized
initial state). -/
theorem integral_vonNeumannPointerDensity_eq_tsum {κ : Type*} [Countable κ]
    (c : κ → ℂ) (hc : Summable (fun k ↦ ‖c k‖ ^ 2)) (α : κ → ℝ)
    {d : ℕ} (u : PointerSpace d) {σ : ℝ} (hσ : 0 < σ) :
    ∫ X_f, vonNeumannPointerDensity c α u σ X_f = ∑' k, ‖c k‖ ^ 2 := by
  let g : κ → PointerSpace d → ℝ := fun k X_f ↦ ‖c k‖ ^ 2 *
    ((2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-(‖X_f - α k • u‖ ^ 2 / (2 * σ ^ 2))))
  obtain ⟨hg_int, hg_norm⟩ := vonNeumannPointerBranch_integrable_and_summable c hc α u hσ
  change ∫ X_f, (∑' k, g k X_f) = ∑' k, ‖c k‖ ^ 2
  rw [← integral_tsum_of_summable_integral_norm hg_int hg_norm]
  refine tsum_congr fun k ↦ ?_
  rw [integral_const_mul, integral_shiftedGaussianDensity_eq_one d hσ (α k • u), mul_one]

/-- **Discrepancy 1 counterexample (`Eqs. (18)–(22)`, `main.tex:465, 471, 491, 497`)**:
Under the generator convention $e^{-i\hat{P}\alpha/\hbar}|X\rangle = |X+\alpha\rangle$ (`Eq. (19)`,
represented by `pointerShiftUnitary`), the interaction Hamiltonian $\hat{H}_M = -g(t)\hat{P}\hat{M}$
(`Eq. (18)`) with $\int g(t)\,dt = 1$ yields $\hat{U}_M = \exp(+\frac{i}{\hbar}\hat{P}\hat{M})$
(`Eq. (21)`), whose action on the $k$-th eigenstate is `pointerShiftUnitary (-α_k • u)` rather than
`pointerShiftUnitary (+α_k • u)`. At $\alpha_k = 1$, $\sigma_\pi = 1$, $X_f = 1$, this shifts
the Gaussian center to $-1$ instead of $+1$. -/
theorem vonNeumann_sign_discrepancy :
    let u : PointerSpace 1 := WithLp.toLp 2 (fun _ ↦ 1)
    let X_f : PointerSpace 1 := WithLp.toLp 2 (fun _ ↦ 1)
    gaussianReadyWavefn 1 1 (X_f - (-1 : ℝ) • u) ≠
      gaussianReadyWavefn 1 1 (X_f - (1 : ℝ) • u) := by
  intro u X_f h
  have h1 : X_f - (-1 : ℝ) • u = WithLp.toLp 2 (fun _ ↦ (2 : ℝ)) := by
    ext i; simp [X_f, u]; ring
  have h2 : X_f - (1 : ℝ) • u = 0 := by
    ext i; simp [X_f, u]
  rw [h1, h2, gaussianReadyWavefn_def, gaussianReadyWavefn_def] at h
  have hc_ne : (gaussianNormConst 1 1 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (gaussianNormConst_pos 1 zero_lt_one).ne'
  have hexp := mul_left_cancel₀ hc_ne h
  have hre := congrArg (fun z : ℂ ↦ Real.log (‖z‖)) hexp
  simp only [← Complex.ofReal_neg, Complex.norm_exp_ofReal, Real.log_exp] at hre
  have hn1 : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ))‖ ^ 2 = 4 := by
    rw [PiLp.norm_sq_eq_of_L2]; norm_num
  rw [hn1, norm_zero, zero_pow two_ne_zero] at hre
  linarith

/-- **Discrepancy 1 operator-level counterexample (`Eqs. (18)–(22)`)**:
acting with the literal `Eq. (21)` sign convention $\exp(+\frac{i}{\hbar}\hat{P}\hat{M})$ (`α = -1`)
on `jointProductState` in $L^2(\mathrm{Fin}\,1 \times \mathbb{R}, \mathbb{C})$ yields a strictly
different quantum state from the `Eq. (22)` target evolution $\exp(-\frac{i}{\hbar}\hat{P}\hat{M})$
(`α = +1`). -/
theorem jointVonNeumannUnitary_sign_discrepancy :
    let c : Fin 1 → ℂ := fun _ ↦ 1
    let hc : Summable (fun k : Fin 1 ↦ ‖c k‖ ^ 2) := (hasSum_fintype _).summable
    let u : PointerSpace 1 := WithLp.toLp 2 (fun _ ↦ 1)
    let ψ₀ := jointProductState 1 c hc (gaussianReadyState 1 1 zero_lt_one)
    jointVonNeumannUnitary 1 (fun _ : Fin 1 ↦ (-1 : ℝ)) u ψ₀ ≠
      jointVonNeumannUnitary 1 (fun _ : Fin 1 ↦ (1 : ℝ)) u ψ₀ := by
  intro c hc u ψ₀ h
  have hae1 := jointVonNeumannUnitary_gaussianReadyState 1 c hc
    (fun _ : Fin 1 ↦ (-1 : ℝ)) u zero_lt_one
  have hae2 := jointVonNeumannUnitary_gaussianReadyState 1 c hc
    (fun _ : Fin 1 ↦ (1 : ℝ)) u zero_lt_one
  have hae_eq : (fun p : Fin 1 × PointerSpace 1 ↦
      c p.1 * gaussianReadyWavefn 1 1 (p.2 - (-1 : ℝ) • u)) =ᵐ[
        (Measure.count : Measure (Fin 1)).prod (volume : Measure (PointerSpace 1))]
      fun p ↦ c p.1 * gaussianReadyWavefn 1 1 (p.2 - (1 : ℝ) • u) := by
    have hcoe : (jointVonNeumannUnitary 1 (fun _ : Fin 1 ↦ (-1 : ℝ)) u ψ₀ :
        Fin 1 × PointerSpace 1 → ℂ) =ᵐ[
          (Measure.count : Measure (Fin 1)).prod (volume : Measure (PointerSpace 1))]
        (jointVonNeumannUnitary 1 (fun _ : Fin 1 ↦ (1 : ℝ)) u ψ₀ :
          Fin 1 × PointerSpace 1 → ℂ) := by
      rw [h]
    exact hae1.symm.trans (hcoe.trans hae2)
  have hae_vol : (fun X : PointerSpace 1 ↦ gaussianReadyWavefn 1 1 (X - (-1 : ℝ) • u)) =ᵐ[
      volume] fun X : PointerSpace 1 ↦ gaussianReadyWavefn 1 1 (X - (1 : ℝ) • u) := by
    have hprod_ae := Measure.ae_ae_of_ae_prod hae_eq
    have h0 : (∀ᵐ X : PointerSpace 1 ∂volume,
        c 0 * gaussianReadyWavefn 1 1 (X - (-1 : ℝ) • u) =
          c 0 * gaussianReadyWavefn 1 1 (X - (1 : ℝ) • u)) :=
      (Measure.ae_count_iff.mp hprod_ae) 0
    filter_upwards [h0] with X hX
    simpa [c] using hX
  have hcont1 :
      Continuous (fun X : PointerSpace 1 ↦ gaussianReadyWavefn 1 1 (X - (-1 : ℝ) • u)) := by
    unfold gaussianReadyWavefn
    fun_prop
  have hcont2 :
      Continuous (fun X : PointerSpace 1 ↦ gaussianReadyWavefn 1 1 (X - (1 : ℝ) • u)) := by
    unfold gaussianReadyWavefn
    fun_prop
  have hpt := Continuous.ae_eq_iff_eq volume hcont1 hcont2 |>.mp hae_vol
  exact vonNeumann_sign_discrepancy (congrFun hpt (WithLp.toLp 2 (fun _ ↦ 1)))

/-- **Discrepancy 2a counterexample (`Eq. (20)`, `main.tex:482–485`)**:
On $1$-dimensional pointer space $L^2(\mathbb{R}, \mathbb{C})$ ($\sigma_\pi = 1$), using the
$3$-dimensional normalization prefactor $N_X = (2\pi\sigma_\pi^2)^{-3/4}$ stated in `Eq. (20)`
gives $L^2(\mathbb{R})$ squared norm $(2\pi)^{-1} \ne 1$, whereas `gaussianNormConst 1 1`
gives squared norm $1$. -/
theorem vonNeumann_norm_discrepancy_1d :
    ∫ X : PointerSpace 1,
      ‖(((2 * Real.pi * (1 : ℝ) ^ 2) ^ (-(3 : ℝ) / 4) : ℝ) : ℂ) *
        Complex.exp (-((‖X‖ ^ 2 / (4 * (1 : ℝ) ^ 2) : ℝ) : ℂ))‖ ^ 2 ≠ 1 := by
  have heq : (fun X : PointerSpace 1 ↦
      ‖(((2 * Real.pi * (1 : ℝ) ^ 2) ^ (-(3 : ℝ) / 4) : ℝ) : ℂ) *
        Complex.exp (-((‖X‖ ^ 2 / (4 * (1 : ℝ) ^ 2) : ℝ) : ℂ))‖ ^ 2) =
      fun X : PointerSpace 1 ↦
        (2 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * ‖X‖ ^ 2) := by
    ext X
    rw [norm_mul, Complex.norm_real, ← Complex.ofReal_neg, Complex.norm_exp_ofReal,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), mul_pow,
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.exp_nat_mul]
    have hp : (2 * Real.pi * (1 : ℝ) ^ 2) = 2 * Real.pi := by ring
    rw [hp]
    congr 2
    · push_cast; ring
    · push_cast; ring
  rw [heq, integral_const_mul, integral_exp_neg_mul_norm_sq 1 (1 / 2 : ℝ), pow_one]
  have hpi : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [hpi, Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity)]
  have hexp : (-(3 : ℝ) / 2 + 1 / 2 : ℝ) = -1 := by ring
  rw [hexp, Real.rpow_neg_one]
  intro hinv
  have htwo : 2 * Real.pi = 1 := inv_eq_one.mp hinv
  linarith [Real.two_le_pi]

/-- **Discrepancy 2b counterexample (`Eqs. (22)–(23)`, `main.tex:497, 505`)**:
In $d = 3$ dimensions, subtracting a scalar $\alpha_k$ uniformly from all three coordinates
$\vec{X}_f - \alpha_k (1, 1, 1)$ shifts the pointer mean by Euclidean distance
$\sqrt{3}\,|\alpha_k|$ rather than $|\alpha_k|$; a unit pointer direction $\hat{u}$ (`‖u‖ = 1`)
is required so that $\|(X_f + \alpha_k \hat{u}) - X_f\| = |\alpha_k|$. -/
theorem vonNeumann_norm_discrepancy_3d :
    let diagOnes : PointerSpace 3 := WithLp.toLp 2 (fun _ ↦ 1)
    ‖(1 : ℝ) • diagOnes‖ ^ 2 = 3 ∧
      ∀ u : PointerSpace 3, ‖u‖ = 1 → ‖(1 : ℝ) • u‖ ^ 2 = 1 := by
  refine ⟨?_, fun u hu ↦ by simp [hu]⟩
  rw [PiLp.norm_sq_eq_of_L2]
  norm_num

end PointerMixtureAndNotes

end Papers.arxiv_2208_02156
