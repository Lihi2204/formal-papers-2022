module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guofeng Zhang, Zhiyuan Dong, "Linear
   quantum systems: a tutorial", arXiv:2205.04080 (v1), https://arxiv.org/abs/2205.04080.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2205_04080.ControlConcepts

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Quantum Gaussian States, Characteristic Functions, and Wigner Functions

Formalizes Subsection 4.1 of Guofeng Zhang and Zhiyuan Dong, *"Linear quantum systems: a
tutorial"*, `arXiv:2205.04080v1`, under standard Lean axioms.

## Main declarations & source correspondence
- Subsection 4.1 (`eq:displacement_2`–`eq:apr20_temp1`, `eq:wigner function`–`eq:Sigma`,
  lines 1250–1440): `modeDisplacement`, `realPhaseVec`, `displacement_exponent_eq_realPhaseVec`,
  `operator_displacement_generator_eq`, `quantumChar`, `fockPureChar`, `complexMean`, `complexCov`,
  `gaussianCharPhase`, `gaussianChar`, `gaussianCharComplexCorrected`, `IsGaussianCov`,
  `isGaussianCov_iff_complexCov`, `altBosonicCov`, `altGaussianChar`,
  `altGaussianChar_eq_gaussianChar`, `vacuumCov`, `gaussianWigner`, `wignerIntegralRep`,
  `wignerIntegralRep_gaussianChar_eq_gaussianWigner`, `coherentState_pos_mom_variance_saturation`,
  `vacuum_quadrature_moments`, `inner_modeNumberState_coherentState_fin1`,
  `fockPureChar_coherentState_eq_gaussianChar`, `inner_vacuum_modeDisplacement`.
- Source discrepancies (`arXiv:2205.04080v1`):
  - `eq:gaussian_chara`/`eq:gaussian_chara2` (lines 1274, 1295): linear sign $-\imath\mu^\top
    \mathbb{J}_n\beta$ vs $+\imath\mu^\top\mathbb{J}_n\beta$ and non-conjugated $\beta^\top
    \mathbb{V}\beta$ vs $(\mathbb{J}_n\beta)^\top\mathbb{V}(\mathbb{J}_n\beta)$
    (`fockPureChar_coherentState_ne_gaussianCharPaper_fin1`,
    `squeezedCovFin1_quadForm_ne_symplecticConj`,
    `gaussianChar_squeezedCovFin1_ne_gaussianCharPaper`).
  - `eq:wigner function` (line 1309): normalization factor $1/\sqrt{(2\pi)^{2n}} = (2\pi)^{-n}$
    vs $(2\pi)^{-2n}$ (`wignerIntegralRepPaper_vacuum_ne_gaussianWigner`).
  - Example 4.1 (line 1354): vacuum Wigner exponent (`gaussianWigner_vacuum_fin1_ne_half_exp`).
  - Lines 1432, 1436: skew-Hermitian $\pm\frac{\imath}{2} J_n$ ordering on $\Sigma$
    (`not_isHermitian_half_I_jDiag_fin1`, `not_posSemidef_half_altBosonicCov_vacuum_add_fin1`).
-/

@[expose] public section

namespace Papers.arxiv_2205_04080

open Matrix SymmetricFock MeasureTheory
open scoped InnerProductSpace Matrix ComplexOrder MatrixOrder

variable {ι m : Type*}

/-! ### Subsection 4.1: Displacement Operator and Real Phase-Space Correspondence -/

private noncomputable abbrev invSqrt2C : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)

private lemma inv_sqrt_two_mul_self_real : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) = 1 / 2 := by
  rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]

private lemma inv_sqrt_two_mul_self_complex : invSqrt2C * invSqrt2C = (1 / 2 : ℂ) := by
  simpa [invSqrt2C] using congrArg ((↑) : ℝ → ℂ) inv_sqrt_two_mul_self_real

private lemma inv_sqrt_two_mul_two : (1 / Real.sqrt 2 : ℝ) * 2 = Real.sqrt 2 := by
  have hsq : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp [hsq]
  rw [Real.sq_sqrt (by norm_num)]

private lemma norm_sq_invSqrt2C : ‖invSqrt2C‖ ^ 2 = 1 / 2 := by
  rw [invSqrt2C, Complex.norm_real, Real.norm_of_nonneg (by positivity), sq,
    inv_sqrt_two_mul_self_real]

private lemma star_dotProduct_conjTranspose_mulVec_gs {p q : Type*} [Fintype p] [Fintype q]
    (M : Matrix p q ℂ) (u : p → ℂ) (v : q → ℂ) :
    star u ⬝ᵥ (M *ᵥ v) = star (Mᴴ *ᵥ u) ⬝ᵥ v := by
  simp only [Matrix.mulVec, dotProduct, Pi.star_apply, conjTranspose_apply, star_sum, star_mul',
    star_star, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma dotProduct_transpose_mulVec_real {p q : Type*} [Fintype p] [Fintype q]
    (M : Matrix p q ℝ) (u : p → ℝ) (v : q → ℝ) : u ⬝ᵥ (M *ᵥ v) = (Mᵀ *ᵥ u) ⬝ᵥ v := by
  rw [dotProduct_mulVec, ← vecMul_transpose, transpose_transpose]

section DisplacementAndPhaseSpace

variable [Fintype ι]

omit [Fintype ι] in
private lemma modeBasis_unfold_gs [DecidableEq ι] (j : ι) :
    modeBasis j = EuclideanSpace.single j (1 : ℂ) := rfl

private lemma modeNumberState_unfold_gs [DecidableEq ι] (j : ι) (k : ℕ) :
    modeNumberState j k = sectorIncl k (symPow k (modeBasis j)) := rfl

/-- Multi-mode bosonic Weyl displacement operator $\mathbf{D}(\alpha)$ on `ModeFock ι`. -/
noncomputable def modeDisplacement (α : EuclideanSpace ℂ ι) : ModeFock ι ≃ₗᵢ[ℂ] ModeFock ι :=
  SymmetricFock.weylOp α

theorem modeDisplacement_def (α : EuclideanSpace ℂ ι) :
    modeDisplacement α = SymmetricFock.weylOp α := rfl

/-- Displacing the Fock vacuum by $\alpha$ produces the coherent state $|\alpha\rangle$. -/
theorem modeDisplacement_vacuum_eq_coherentState (α : EuclideanSpace ℂ ι) :
    modeDisplacement α vacuum = coherentState α := weylOp_vacuum_eq_coherentState α

variable [DecidableEq ι]

/-- Real quadrature phase-space vector $\beta = \mathrm{Re}(V_\iota \breve{\alpha})$. -/
noncomputable def realPhaseVec (α : ι → ℂ) : ι ⊕ ι → ℝ :=
  fun k ↦ ((quadratureUnitary ι *ᵥ doubledVec α) k).re

private lemma quadratureUnitary_mulVec_doubledVec (α : ι → ℂ) :
    (∀ j, (quadratureUnitary ι *ᵥ doubledVec α) (Sum.inl j) =
      ((Real.sqrt 2 * (α j).re : ℝ) : ℂ)) ∧
    (∀ j, (quadratureUnitary ι *ᵥ doubledVec α) (Sum.inr j) =
      ((Real.sqrt 2 * (α j).im : ℝ) : ℂ)) := by
  have hsq : (Real.sqrt 2 : ℂ)⁻¹ * 2 = (Real.sqrt 2 : ℂ) := by
    simpa using congrArg ((↑) : ℝ → ℂ) inv_sqrt_two_mul_two
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [quadratureUnitary_def, doubledVec_def, smul_mulVec, fromBlocks_mulVec]
    simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr, smul_mulVec, one_mulVec,
      Pi.add_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul,
      show α j + star (α j) = 2 * ((α j).re : ℂ) by apply Complex.ext <;> simp; ring]
    push_cast
    linear_combination ((α j).re : ℂ) * hsq
  · rw [quadratureUnitary_def, doubledVec_def, smul_mulVec, fromBlocks_mulVec]
    simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr, smul_mulVec, one_mulVec,
      Pi.add_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul,
      show -Complex.I * α j + Complex.I * star (α j) = 2 * ((α j).im : ℂ) by
        apply Complex.ext <;> simp; ring]
    push_cast
    linear_combination ((α j).im : ℂ) * hsq

@[simp, grind =] theorem realPhaseVec_inl (α : ι → ℂ) (j : ι) :
    realPhaseVec α (Sum.inl j) = Real.sqrt 2 * (α j).re := by
  rw [realPhaseVec, (quadratureUnitary_mulVec_doubledVec α).1 j, Complex.ofReal_re]

@[simp, grind =] theorem realPhaseVec_inr (α : ι → ℂ) (j : ι) :
    realPhaseVec α (Sum.inr j) = Real.sqrt 2 * (α j).im := by
  rw [realPhaseVec, (quadratureUnitary_mulVec_doubledVec α).2 j, Complex.ofReal_re]

/-- Coercing `realPhaseVec α` to $\mathbb{C}$ recovers $V_\iota \breve{\alpha}$ identically. -/
theorem map_ofReal_realPhaseVec (α : ι → ℂ) :
    (fun k ↦ (realPhaseVec α k : ℂ)) = quadratureUnitary ι *ᵥ doubledVec α := by
  ext (j | j) <;>
    simp [(quadratureUnitary_mulVec_doubledVec α).1, (quadratureUnitary_mulVec_doubledVec α).2]

/-- Identity $\breve{a}^\dagger J_\iota \breve{\alpha} = \imath (V_\iota \breve{a})^\top
\mathbb{J}_\iota (V_\iota \breve{\alpha})$. -/
theorem displacement_exponent_eq (a α : ι → ℂ) :
    star (doubledVec a) ⬝ᵥ (jDiag ι *ᵥ doubledVec α) =
      Complex.I * ((quadratureUnitary ι *ᵥ doubledVec a) ⬝ᵥ
        (jSymp ι *ᵥ (quadratureUnitary ι *ᵥ doubledVec α))) := by
  have hreal : star (quadratureUnitary ι *ᵥ doubledVec a) =
      quadratureUnitary ι *ᵥ doubledVec a := by
    ext k
    rw [Pi.star_apply, ← congrFun (map_ofReal_realPhaseVec a) k]
    simp
  rw [← conjTranspose_jSymp_quadratureUnitary, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
    star_dotProduct_conjTranspose_mulVec_gs, conjTranspose_conjTranspose, hreal, smul_mulVec,
    dotProduct_smul, smul_eq_mul]

/-- Real phase-space form of `displacement_exponent_eq`. -/
theorem displacement_exponent_eq_realPhaseVec (a α : ι → ℂ) :
    star (doubledVec a) ⬝ᵥ (jDiag ι *ᵥ doubledVec α) =
      Complex.I * (((realPhaseVec a ⬝ᵥ (realJSymp ι *ᵥ realPhaseVec α)) : ℝ) : ℂ) := by
  rw [displacement_exponent_eq, ← map_ofReal_realPhaseVec a, ← map_ofReal_realPhaseVec α]
  congr 1
  simp [dotProduct, Matrix.mulVec, ← map_ofReal_realJSymp]

/-- Operator-algebra identity $\sum_j (\alpha_j a_j^\ast - \alpha_j^\ast a_j) = \imath
\mathbf{x}^\top \mathbb{J}_\iota \beta$ in any complex $\ast$-algebra `A`. -/
theorem operator_displacement_generator_eq {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    (aOp : ι → A) (α : ι → ℂ) :
    (∑ j : ι, (α j • star (aOp j) - star (α j) • aOp j)) =
      Complex.I • ∑ k : ι ⊕ ι, (((realJSymp ι *ᵥ realPhaseVec α) k : ℝ) : ℂ) •
        Sum.elim
          (fun j ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ) • (aOp j + star (aOp j)))
          (fun j ↦ (((1 / Real.sqrt 2 : ℝ) : ℂ) * (-Complex.I)) • (aOp j - star (aOp j))) k := by
  rw [Fintype.sum_sum_type, smul_add, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  let r2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
  have hsq : r2 * invSqrt2C = 1 := by
    dsimp [r2]
    exact_mod_cast mul_one_div_cancel (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let xr : ℂ := ((α j).re : ℂ)
  let xi : ℂ := ((α j).im : ℂ)
  rw [Sum.elim_inl, Sum.elim_inr,
    show (realJSymp ι *ᵥ realPhaseVec α) (Sum.inl j) = Real.sqrt 2 * (α j).im by
      simp [realJSymp_def, fromBlocks_mulVec, one_mulVec],
    show (realJSymp ι *ᵥ realPhaseVec α) (Sum.inr j) = -(Real.sqrt 2 * (α j).re) by
      simp [realJSymp_def, fromBlocks_mulVec, neg_mulVec, one_mulVec]]
  simp only [Complex.ofReal_mul, Complex.ofReal_neg, smul_smul]
  change _ = (Complex.I * ((r2 * xi) * invSqrt2C)) • _ +
    (Complex.I * (-(r2 * xr) * (invSqrt2C * (-Complex.I)))) • _
  rw [show Complex.I * ((r2 * xi) * invSqrt2C) = Complex.I * xi by
      linear_combination Complex.I * xi * hsq,
    show Complex.I * (-(r2 * xr) * (invSqrt2C * (-Complex.I))) = -xr by
      linear_combination -xr * hsq + xr * (r2 * invSqrt2C) * Complex.I_sq]
  have hα : α j = xr + Complex.I * xi := by
    dsimp [xr, xi]
    rw [mul_comm Complex.I, Complex.re_add_im]
  rw [show star (α j) = xr - Complex.I * xi by
    nth_rw 1 [hα]
    simp [xr, xi, sub_eq_add_neg]]
  nth_rw 1 [hα]
  module

end DisplacementAndPhaseSpace

/-! ### Gaussian Characteristic Functions, Uncertainty Positivity, and Alternative Covariance -/

section CharacteristicAndCovariance

/-- Finite-dimensional quantum characteristic function $\chi_\rho(D) = \mathrm{Tr}[\rho D]$
(`eq:chara`). -/
def quantumChar [Fintype m] (ρ D : Matrix m m ℂ) : ℂ := (ρ * D).trace

theorem quantumChar_def [Fintype m] (ρ D : Matrix m m ℂ) :
    quantumChar ρ D = (ρ * D).trace := rfl

/-- Fock-space pure-state characteristic function $\chi_\psi(\alpha) =
\langle \psi, \mathbf{D}(\alpha)\psi \rangle$ (`eq:chara`). -/
noncomputable def fockPureChar [Fintype ι] (ψ : ModeFock ι) (α : EuclideanSpace ℂ ι) : ℂ :=
  ⟪ψ, modeDisplacement α ψ⟫_ℂ

theorem fockPureChar_def [Fintype ι] (ψ : ModeFock ι) (α : EuclideanSpace ℂ ι) :
    fockPureChar ψ α = ⟪ψ, modeDisplacement α ψ⟫_ℂ := rfl

variable [Fintype ι] [DecidableEq ι]

/-- Complex-domain mean vector $\breve{\gamma} = V_\iota^\dagger \mu$. -/
noncomputable def complexMean (μ : ι ⊕ ι → ℝ) : ι ⊕ ι → ℂ :=
  (quadratureUnitary ι)ᴴ *ᵥ (Complex.ofReal ∘ μ)

/-- Complex-domain covariance matrix $\Pi = V_\iota^\dagger \mathbb{V} V_\iota$. -/
noncomputable def complexCov (V : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  (quadratureUnitary ι)ᴴ * V.map Complex.ofReal * quadratureUnitary ι

/-- Repaired phase-space Gaussian characteristic function
$\chi_\rho(\beta) = \exp(\imath \mu^\top \mathbb{J}_\iota \beta -
\frac{1}{2} (\mathbb{J}_\iota \beta)^\top \mathbb{V} (\mathbb{J}_\iota \beta))$. -/
noncomputable def gaussianCharPhase (μ : ι ⊕ ι → ℝ) (V : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
    (β : ι ⊕ ι → ℝ) : ℂ :=
  Complex.exp (Complex.I * (((μ ⬝ᵥ (realJSymp ι *ᵥ β)) : ℝ) : ℂ) -
    (1 / 2 : ℂ) * ((((realJSymp ι *ᵥ β) ⬝ᵥ (V *ᵥ (realJSymp ι *ᵥ β))) : ℝ) : ℂ))

/-- Repaired Gaussian characteristic function in complex amplitude coordinates
$\alpha \in \mathbb{C}^\iota$. -/
noncomputable def gaussianChar (μ : ι ⊕ ι → ℝ) (V : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
    (α : ι → ℂ) : ℂ :=
  gaussianCharPhase μ V (realPhaseVec α)

/-- Repaired complex-domain Gaussian characteristic function
$\exp(\breve{\gamma}^\dagger J_\iota \breve{\alpha} -
\frac{1}{2} (J_\iota \breve{\alpha})^\dagger \Pi (J_\iota \breve{\alpha}))$. -/
noncomputable def gaussianCharComplexCorrected (γ : ι ⊕ ι → ℂ)
    (PiCov : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (α : ι → ℂ) : ℂ :=
  Complex.exp (star γ ⬝ᵥ (jDiag ι *ᵥ doubledVec α) -
    (1 / 2 : ℂ) * (star (jDiag ι *ᵥ doubledVec α) ⬝ᵥ
      (PiCov *ᵥ (jDiag ι *ᵥ doubledVec α))))

/-- Equivalence between the repaired real-domain and complex-domain Gaussian characteristic
functions. -/
theorem gaussianChar_eq_gaussianCharComplexCorrected (μ : ι ⊕ ι → ℝ)
    (V : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (α : ι → ℂ) :
    gaussianChar μ V α = gaussianCharComplexCorrected (complexMean μ) (complexCov V) α := by
  dsimp [gaussianChar, gaussianCharPhase, gaussianCharComplexCorrected, complexMean, complexCov]
  congr 1
  have hst : star (Complex.ofReal ∘ μ) = Complex.ofReal ∘ μ := by ext k; simp
  have hlin : star ((quadratureUnitary ι)ᴴ *ᵥ (Complex.ofReal ∘ μ)) ⬝ᵥ
      (jDiag ι *ᵥ doubledVec α) =
      Complex.I * (((μ ⬝ᵥ (realJSymp ι *ᵥ realPhaseVec α)) : ℝ) : ℂ) := by
    rw [← star_dotProduct_conjTranspose_mulVec_gs (quadratureUnitary ι) (Complex.ofReal ∘ μ)
        (jDiag ι *ᵥ doubledVec α),
      hst, ← conjTranspose_jSymp_quadratureUnitary, Matrix.mul_assoc, mulVec_mulVec,
      ← Matrix.mul_assoc (quadratureUnitary ι), quadratureUnitary_mul_conjTranspose, Matrix.one_mul,
      ← mulVec_mulVec (doubledVec α), ← map_ofReal_realPhaseVec α, smul_mulVec, dotProduct_smul,
      smul_eq_mul]
    congr 1
    rw [← map_ofReal_realJSymp]
    simp [dotProduct, Matrix.mulVec]
  have hquad_vec : quadratureUnitary ι *ᵥ (jDiag ι *ᵥ doubledVec α) =
      Complex.I • (fun k ↦ (((realJSymp ι *ᵥ realPhaseVec α) k : ℝ) : ℂ)) := by
    have hJ : quadratureUnitary ι * jDiag ι = (Complex.I • jSymp ι) * quadratureUnitary ι := by
      rw [← quadratureUnitary_jDiag_conjTranspose]
      simp [Matrix.mul_assoc]
    rw [mulVec_mulVec, hJ, ← mulVec_mulVec, smul_mulVec, ← map_ofReal_realPhaseVec α]
    congr 1
    rw [← map_ofReal_realJSymp]
    ext k
    simp [Matrix.mulVec, dotProduct]
  have hquad : star (jDiag ι *ᵥ doubledVec α) ⬝ᵥ
      (((quadratureUnitary ι)ᴴ * V.map Complex.ofReal * quadratureUnitary ι) *ᵥ
        (jDiag ι *ᵥ doubledVec α)) =
      ((((realJSymp ι *ᵥ realPhaseVec α) ⬝ᵥ
        (V *ᵥ (realJSymp ι *ᵥ realPhaseVec α))) : ℝ) : ℂ) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, star_dotProduct_conjTranspose_mulVec_gs,
      conjTranspose_conjTranspose, ← mulVec_mulVec, hquad_vec, star_smul, smul_dotProduct,
      mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, Complex.star_def,
      Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    simp [dotProduct, Matrix.mulVec]
  rw [hlin, hquad]

/-- Un-repaired real-phase-space characteristic expression from Eq. `(eq:gaussian_chara)`. -/
noncomputable def gaussianCharPhasePaper (μ : ι ⊕ ι → ℝ) (V : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
    (β : ι ⊕ ι → ℝ) : ℂ :=
  Complex.exp (-Complex.I * (((μ ⬝ᵥ (realJSymp ι *ᵥ β)) : ℝ) : ℂ) -
    (1 / 2 : ℂ) * (((β ⬝ᵥ (V *ᵥ β)) : ℝ) : ℂ))

/-- Un-repaired Gaussian characteristic expression from Eq. `(eq:gaussian_chara)` in complex
coordinates. -/
noncomputable def gaussianCharPaper (μ : ι ⊕ ι → ℝ) (V : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
    (α : ι → ℂ) : ℂ :=
  gaussianCharPhasePaper μ V (realPhaseVec α)

/-- Un-repaired complex-domain characteristic expression from Eq. `(eq:gaussian_chara2)`. -/
noncomputable def gaussianCharComplex (γ : ι ⊕ ι → ℂ) (PiCov : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ)
    (α : ι → ℂ) : ℂ :=
  Complex.exp (-(star γ ⬝ᵥ (jDiag ι *ᵥ doubledVec α)) -
    (1 / 2 : ℂ) * (star (doubledVec α) ⬝ᵥ (PiCov *ᵥ doubledVec α)))

/-- Equivalence between the un-repaired paper formulas `gaussianCharPaper` and
`gaussianCharComplex`. -/
theorem gaussianCharPaper_eq_gaussianCharComplex (μ : ι ⊕ ι → ℝ) (V : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
    (α : ι → ℂ) :
    gaussianCharPaper μ V α = gaussianCharComplex (complexMean μ) (complexCov V) α := by
  dsimp [gaussianCharPaper, gaussianCharPhasePaper, gaussianCharComplex, complexMean, complexCov]
  congr 1
  have hst : star (Complex.ofReal ∘ μ) = Complex.ofReal ∘ μ := by ext k; simp
  have hlin : star ((quadratureUnitary ι)ᴴ *ᵥ (Complex.ofReal ∘ μ)) ⬝ᵥ
      (jDiag ι *ᵥ doubledVec α) =
      Complex.I * (((μ ⬝ᵥ (realJSymp ι *ᵥ realPhaseVec α)) : ℝ) : ℂ) := by
    rw [← star_dotProduct_conjTranspose_mulVec_gs (quadratureUnitary ι) (Complex.ofReal ∘ μ)
        (jDiag ι *ᵥ doubledVec α),
      hst, ← conjTranspose_jSymp_quadratureUnitary, Matrix.mul_assoc, mulVec_mulVec,
      ← Matrix.mul_assoc (quadratureUnitary ι), quadratureUnitary_mul_conjTranspose, Matrix.one_mul,
      ← mulVec_mulVec (doubledVec α), ← map_ofReal_realPhaseVec α, smul_mulVec, dotProduct_smul,
      smul_eq_mul]
    congr 1
    rw [← map_ofReal_realJSymp]
    simp [dotProduct, Matrix.mulVec]
  have hquad : star (doubledVec α) ⬝ᵥ
      (((quadratureUnitary ι)ᴴ * V.map Complex.ofReal * quadratureUnitary ι) *ᵥ doubledVec α) =
      (((realPhaseVec α ⬝ᵥ (V *ᵥ realPhaseVec α)) : ℝ) : ℂ) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, star_dotProduct_conjTranspose_mulVec_gs,
      conjTranspose_conjTranspose, ← mulVec_mulVec, ← map_ofReal_realPhaseVec α]
    simp [dotProduct, Matrix.mulVec]
  rw [hlin, hquad]
  ring

/-- Physical Gaussian covariance condition $\mathbb{V}^\top = \mathbb{V}$, $\mathbb{V} \pm
\frac{\imath}{2}\mathbb{J}_\iota \succeq 0$ (`eq:V_J_n`). -/
def IsGaussianCov (V : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) : Prop :=
  V.IsSymm ∧
    (V.map Complex.ofReal + (Complex.I / 2) • jSymp ι).PosSemidef ∧
    (V.map Complex.ofReal - (Complex.I / 2) • jSymp ι).PosSemidef

/-- Equivalence $\mathbb{V} \ge \pm \frac{\imath}{2}\mathbb{J}_\iota \iff \Pi \ge \pm
\frac{1}{2}J_\iota$ (`eq:apr20_temp1`). -/
theorem isGaussianCov_iff_complexCov (V : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :
    IsGaussianCov V ↔
      V.IsSymm ∧
      (complexCov V + (1 / 2 : ℂ) • jDiag ι).PosSemidef ∧
      (complexCov V - (1 / 2 : ℂ) • jDiag ι).PosSemidef := by
  let U := quadratureUnitary ι
  have hJ : Uᴴ * ((Complex.I / 2 : ℂ) • jSymp ι) * U = (1 / 2 : ℂ) • jDiag ι := by
    simpa [U, Matrix.mul_smul, Matrix.smul_mul, smul_smul, div_eq_mul_inv, mul_comm] using
      congrArg ((1 / 2 : ℂ) • ·) (conjTranspose_jSymp_quadratureUnitary (ι := ι))
  have hiff : ∀ M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ, (Uᴴ * M * U).PosSemidef ↔ M.PosSemidef :=
    fun M ↦ ⟨fun hM ↦ by simpa [U, Matrix.mul_assoc] using hM.mul_mul_conjTranspose_same U,
      fun hM ↦ by simpa [U, Matrix.mul_assoc] using hM.mul_mul_conjTranspose_same Uᴴ⟩
  rw [IsGaussianCov,
    show complexCov V + (1 / 2 : ℂ) • jDiag ι =
        Uᴴ * (V.map Complex.ofReal + (Complex.I / 2) • jSymp ι) * U by
      rw [complexCov, ← hJ, Matrix.mul_add, Matrix.add_mul],
    show complexCov V - (1 / 2 : ℂ) • jDiag ι =
        Uᴴ * (V.map Complex.ofReal - (Complex.I / 2) • jSymp ι) * U by
      rw [complexCov, ← hJ, Matrix.mul_sub, Matrix.sub_mul],
    hiff, hiff]

/-- Every symplectic covariance $\frac{1}{2} S S^\top$ satisfies `IsGaussianCov`. -/
theorem isGaussianCov_half_smul_mul_transpose_of_isRealSymplecticMat
    {S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ} (hS : IsRealSymplecticMat S) :
    IsGaussianCov ((1 / 2 : ℝ) • (S * Sᵀ)) := by
  let V₀ : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := (1 / 2 : ℝ) • 1
  have h1map : V₀.map Complex.ofReal = (1 / 2 : ℂ) • 1 := by
    ext i j; by_cases h : i = j <;> simp [V₀, h]
  have hvac : IsGaussianCov V₀ := by
    rw [isGaussianCov_iff_complexCov]
    have hc : complexCov V₀ = (1 / 2 : ℂ) • 1 := by
      rw [complexCov, h1map]; simp
    refine ⟨by simp [V₀, Matrix.IsSymm, transpose_smul], ?_, ?_⟩
    · rw [hc, show ((1 / 2 : ℂ) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) + (1 / 2 : ℂ) • jDiag ι) =
          diagonal (Sum.elim (fun _ ↦ (1 : ℂ)) (fun _ ↦ 0)) by
        ext (i | i) (j | j) <;> by_cases h : i = j <;> simp [jDiag_def, h]; ring]
      exact PosSemidef.diagonal fun x ↦ by cases x <;> simp
    · rw [hc, show ((1 / 2 : ℂ) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) - (1 / 2 : ℂ) • jDiag ι) =
          diagonal (Sum.elim (fun _ ↦ (0 : ℂ)) (fun _ ↦ 1)) by
        ext (i | i) (j | j) <;> by_cases h : i = j <;> simp [jDiag_def, h]; ring]
      exact PosSemidef.diagonal fun x ↦ by cases x <;> simp
  let Sc : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := S.map Complex.ofReal
  have hSc_conj : (Sᵀ).map Complex.ofReal = Scᴴ := by
    ext i j; simp [Sc, conjTranspose_apply]
  have hSJ : Sc * ((Complex.I / 2 : ℂ) • jSymp ι) * Scᴴ = (Complex.I / 2 : ℂ) • jSymp ι := by
    rw [Matrix.mul_smul, Matrix.smul_mul,
      show Sc * jSymp ι * Scᴴ = jSymp ι by
        simpa [Sc, map_ofReal_mul, hSc_conj] using
          congrArg (·.map Complex.ofReal) (((isRealSymplecticMat_iff_mul_realJSymp S).mp hS).1)]
  have hVmap : ((1 / 2 : ℝ) • (S * Sᵀ)).map Complex.ofReal = Sc * V₀.map Complex.ofReal * Scᴴ := by
    rw [h1map, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    ext i j; simp [Sc, Matrix.mul_apply]
  refine ⟨by simp [Matrix.IsSymm, transpose_smul, transpose_mul], ?_, ?_⟩
  · rw [hVmap, ← hSJ, ← Matrix.add_mul, ← Matrix.mul_add]
    exact hvac.2.1.mul_mul_conjTranspose_same Sc
  · rw [hVmap, ← hSJ, ← Matrix.sub_mul, ← Matrix.mul_sub]
    exact hvac.2.2.mul_mul_conjTranspose_same Sc

/-- Single-mode squeezed Gaussian covariance $\mathbb{V} = \mathrm{diag}(2, 1/8)$ on `Fin 1`. -/
noncomputable def squeezedCovFin1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  fromBlocks ((2 : ℝ) • 1) 0 0 ((1 / 8 : ℝ) • 1)

theorem squeezedCovFin1_posDef : squeezedCovFin1.PosDef := by
  rw [show squeezedCovFin1 = diagonal (Sum.elim (fun _ ↦ (2 : ℝ)) (fun _ ↦ (1 / 8 : ℝ))) by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [squeezedCovFin1]]
  exact PosDef.diagonal fun x ↦ by cases x <;> norm_num

/-- `squeezedCovFin1` satisfies `IsGaussianCov` with $\det = 1/4$, yet $\beta^\top \mathbb{V}\beta
\neq (\mathbb{J}_1\beta)^\top \mathbb{V}(\mathbb{J}_1\beta)$ at $\beta = [0, 1]^\top$. -/
theorem squeezedCovFin1_quadForm_ne_symplecticConj :
    IsGaussianCov squeezedCovFin1 ∧ squeezedCovFin1.det = 1 / 4 ∧
      ∃ β : Fin 1 ⊕ Fin 1 → ℝ,
        β ⬝ᵥ (squeezedCovFin1 *ᵥ β) ≠
          (realJSymp (Fin 1) *ᵥ β) ⬝ᵥ (squeezedCovFin1 *ᵥ (realJSymp (Fin 1) *ᵥ β)) := by
  let S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    fromBlocks ((2 : ℝ) • 1) 0 0 ((1 / 2 : ℝ) • 1)
  have hS : IsRealSymplecticMat S := (isRealSymplecticMat_iff_mul_realJSymp S).mpr ⟨by
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
        simp [S, realJSymp_def, fromBlocks_multiply, fromBlocks_transpose], by
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
        simp [S, realJSymp_def, fromBlocks_multiply, fromBlocks_transpose]⟩
  have hV_eq : squeezedCovFin1 = (1 / 2 : ℝ) • (S * Sᵀ) := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [squeezedCovFin1, S, fromBlocks_multiply, fromBlocks_transpose]
    norm_num
  let β₀ : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim 0 1
  refine ⟨hV_eq ▸ isGaussianCov_half_smul_mul_transpose_of_isRealSymplecticMat hS,
    by rw [squeezedCovFin1, det_fromBlocks_zero₁₂]; simp; norm_num, β₀, fun heq ↦ ?_⟩
  have hL : β₀ ⬝ᵥ (squeezedCovFin1 *ᵥ β₀) = 1 / 8 := by
    simp [β₀, squeezedCovFin1, fromBlocks_mulVec, smul_mulVec, one_mulVec, Fintype.sum_sum_type,
      dotProduct]
  have hR : (realJSymp (Fin 1) *ᵥ β₀) ⬝ᵥ (squeezedCovFin1 *ᵥ (realJSymp (Fin 1) *ᵥ β₀)) = 2 := by
    simp [β₀, squeezedCovFin1, realJSymp_def, fromBlocks_mulVec, smul_mulVec, one_mulVec,
      Fintype.sum_sum_type, dotProduct]
  linarith

/-- On `Fin 1`, the repaired squeezed Gaussian characteristic function disagrees with the
un-repaired Eq. `(eq:gaussian_chara)` expression at $\alpha = \imath$. -/
theorem gaussianChar_squeezedCovFin1_ne_gaussianCharPaper :
    let α₀ : Fin 1 → ℂ := fun _ ↦ Complex.I
    gaussianChar 0 squeezedCovFin1 α₀ ≠ gaussianCharPaper 0 squeezedCovFin1 α₀ := by
  intro α₀ heq
  have hL : gaussianChar 0 squeezedCovFin1 α₀ = ((Real.exp (-2 : ℝ) : ℝ) : ℂ) := by
    rw [gaussianChar, gaussianCharPhase, zero_dotProduct, Complex.ofReal_zero, mul_zero, zero_sub]
    have hq : (realJSymp (Fin 1) *ᵥ realPhaseVec α₀) ⬝ᵥ
        (squeezedCovFin1 *ᵥ (realJSymp (Fin 1) *ᵥ realPhaseVec α₀)) = 4 := by
      simp [α₀, squeezedCovFin1, realJSymp_def, fromBlocks_mulVec, smul_mulVec, one_mulVec,
        neg_mulVec, zero_mulVec, Fintype.sum_sum_type, dotProduct]
      linear_combination 2 * Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [hq, show -((1 / 2 : ℂ) * ((4 : ℝ) : ℂ)) = ((-2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_exp]
  have hR : gaussianCharPaper 0 squeezedCovFin1 α₀ = ((Real.exp (-(1 / 8 : ℝ)) : ℝ) : ℂ) := by
    rw [gaussianCharPaper, gaussianCharPhasePaper, zero_dotProduct, Complex.ofReal_zero, mul_zero,
      zero_sub]
    have hq : realPhaseVec α₀ ⬝ᵥ (squeezedCovFin1 *ᵥ realPhaseVec α₀) = 1 / 4 := by
      simp [α₀, squeezedCovFin1, fromBlocks_mulVec, smul_mulVec, one_mulVec, zero_mulVec,
        Fintype.sum_sum_type, dotProduct]
      linear_combination (1 / 8 : ℝ) * Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [hq, show -((1 / 2 : ℂ) * ((1 / 4 : ℝ) : ℂ)) = ((-(1 / 8 : ℝ) : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_exp]
  rw [hL, hR] at heq
  have hinj := Complex.ofReal_injective heq
  linarith [Real.exp_strictMono (by norm_num : (-2 : ℝ) < -(1 / 8 : ℝ))]

/-- Alternative bosonic covariance block matrix $\Sigma$ on `ι ⊕ ι` (`eq:Sigma`). -/
def altBosonicCov (N M : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  fromBlocks (1 + Nᵀ) M Mᴴ N

/-- Alternative Gaussian characteristic function $\exp(\imath \breve{z}^\dagger \breve{\gamma} -
\frac{1}{2} \breve{z}^\dagger \Sigma \breve{z})$ (`eq:system-gaussian_multi`, with typo
$\breve{\beta}$ replaced by the mean $\breve{\gamma}$ defined in the paper). -/
noncomputable def altGaussianChar (z : ι → ℂ) (γ : ι ⊕ ι → ℂ)
    (Sigma : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) : ℂ :=
  Complex.exp (Complex.I * (star (doubledVec z) ⬝ᵥ γ) -
    (1 / 2 : ℂ) * (star (doubledVec z) ⬝ᵥ (Sigma *ᵥ doubledVec z)))

/-- Gaussian covariance condition restated in terms of $\Sigma = \Pi + \frac{1}{2} J_\iota$:
$\Sigma \succeq 0$ and $\Sigma - J_\iota \succeq 0$. -/
theorem isGaussianCov_iff_altBosonicCov (V : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :
    IsGaussianCov V ↔
      V.IsSymm ∧
      (complexCov V + (1 / 2 : ℂ) • jDiag ι).PosSemidef ∧
      (complexCov V + (1 / 2 : ℂ) • jDiag ι - jDiag ι).PosSemidef := by
  rw [isGaussianCov_iff_complexCov,
    show complexCov V + (1 / 2 : ℂ) • jDiag ι - jDiag ι =
        complexCov V - (1 / 2 : ℂ) • jDiag ι by
      ext i j; simp; ring]

/-- For every symmetric real covariance $\mathbb{V}$, $\Sigma = \Pi + \frac{1}{2}J_\iota$ has the
block form `altBosonicCov N M` of Eq. `(eq:Sigma)` with $N^\dagger = N$ and $M^\top = M$. -/
theorem complexCov_add_half_jDiag_eq_altBosonicCov {V : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ}
    (hV : V.IsSymm) :
    ∃ N M : Matrix ι ι ℂ, N.IsHermitian ∧ Mᵀ = M ∧
      complexCov V + (1 / 2 : ℂ) • jDiag ι = altBosonicCov N M := by
  let PiMat := complexCov V
  have hPi_herm : PiMat.IsHermitian := by
    change PiMatᴴ = PiMat
    have hV_herm : (V.map Complex.ofReal)ᴴ = V.map Complex.ofReal := by
      ext i j; simp [conjTranspose_apply, hV.apply j i]
    dsimp [PiMat, complexCov]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hV_herm, Matrix.mul_assoc]
  have hPi_dbl : IsDoubledUp PiMat := by
    rw [isDoubledUp_iff_conjMat_quadrature]
    have hconj_eq :
        quadratureUnitary ι * PiMat * (quadratureUnitary ι)ᴴ = V.map Complex.ofReal := by
      dsimp [PiMat, complexCov]
      simp [Matrix.mul_assoc]
    rw [hconj_eq]
    ext i j; simp
  have hblocks : PiMat = doubledUp PiMat.toBlocks₁₁ PiMat.toBlocks₁₂ :=
    hPi_dbl.eq_doubledUp_toBlocks
  let A : Matrix ι ι ℂ := PiMat.toBlocks₁₁
  let M : Matrix ι ι ℂ := PiMat.toBlocks₁₂
  let N : Matrix ι ι ℂ := Aᵀ - (1 / 2 : ℂ) • 1
  have hherm_blocks :
      fromBlocks Aᴴ (conjMat M)ᴴ Mᴴ (conjMat A)ᴴ =
        fromBlocks A M (conjMat M) (conjMat A) := by
    have h1 : (doubledUp A M)ᴴ = doubledUp A M := by
      rw [← hblocks]
      exact hPi_herm.eq
    simpa only [doubledUp_def, fromBlocks_conjTranspose] using h1
  have hA_herm : A.IsHermitian := congrArg Matrix.toBlocks₁₁ hherm_blocks
  have hM_conj : conjMat M = Mᴴ := (congrArg Matrix.toBlocks₂₁ hherm_blocks).symm
  have hN_herm : N.IsHermitian := by
    ext i j
    have hij : star (A i j) = A j i := by
      simpa [conjTranspose_apply] using congr_fun (congr_fun hA_herm.eq j) i
    by_cases h : i = j
    · subst h; simp [N, conjTranspose_apply, transpose_apply, hij]
    · simp [N, conjTranspose_apply, transpose_apply, h, Ne.symm h, hij]
  have hM_symm : Mᵀ = M := by
    ext i j
    have hij := congr_fun (congr_fun hM_conj j) i
    exact star_injective (by simpa [conjMat_apply, conjTranspose_apply] using hij)
  have hA_conj : conjMat A = Aᵀ := by
    ext i j
    have hij := congr_fun (congr_fun hA_herm.eq j) i
    simpa [conjMat_apply, conjTranspose_apply] using hij
  refine ⟨N, M, hN_herm, hM_symm, ?_⟩
  change PiMat + (1 / 2 : ℂ) • jDiag ι = altBosonicCov N M
  nth_rw 1 [hblocks]
  rw [doubledUp_def, jDiag_def, fromBlocks_smul, fromBlocks_add, altBosonicCov, hM_conj, hA_conj]
  congr 1
  · ext i j
    simp [N, transpose_sub, transpose_smul]
    ring
  · simp [M]
  · simp
  · simp [N, sub_eq_add_neg]

/-- Equivalence between `altGaussianChar` (`eq:system-gaussian_multi`) on
$\Sigma = \Pi + \frac{1}{2}J_\iota$ and `gaussianChar` at $\alpha = \imath z$. -/
theorem altGaussianChar_eq_gaussianChar (μ : ι ⊕ ι → ℝ) (V : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
    (z : ι → ℂ) :
    altGaussianChar z (complexMean μ) (complexCov V + (1 / 2 : ℂ) • jDiag ι) =
      gaussianChar μ V (Complex.I • z) := by
  rw [gaussianChar_eq_gaussianCharComplexCorrected]
  dsimp [altGaussianChar, gaussianCharComplexCorrected]
  congr 1
  have hdbl : jDiag ι *ᵥ doubledVec (Complex.I • z) = Complex.I • doubledVec z := by
    ext (j | j)
    · simp [jDiag_def, fromBlocks_mulVec, doubledVec_def, smul_eq_mul]
    · simp [jDiag_def, fromBlocks_mulVec, doubledVec_def, smul_eq_mul, neg_mulVec]
  have hmean_dbl : ∀ j : ι,
      star (complexMean μ (Sum.inl j)) = complexMean μ (Sum.inr j) := fun j ↦ by
    dsimp [complexMean]
    rw [quadratureUnitary_conjTranspose, smul_mulVec, fromBlocks_mulVec]
    simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr, smul_mulVec, one_mulVec,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
  have hlin : Complex.I * (star (doubledVec z) ⬝ᵥ complexMean μ) =
      star (complexMean μ) ⬝ᵥ (jDiag ι *ᵥ doubledVec (Complex.I • z)) := by
    rw [hdbl, dotProduct_smul, smul_eq_mul]
    congr 1
    simp only [dotProduct, Fintype.sum_sum_type, Pi.star_apply, doubledVec_inl, doubledVec_inr,
      star_star]
    rw [add_comm]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
    · rw [← hmean_dbl j, mul_comm]
    · rw [← hmean_dbl j, star_star, mul_comm]
  have hj_zero : star (doubledVec z) ⬝ᵥ (jDiag ι *ᵥ doubledVec z) = 0 := by
    simp only [dotProduct, Fintype.sum_sum_type, jDiag_def, fromBlocks_mulVec, one_mulVec,
      neg_mulVec, Sum.elim_inl, Sum.elim_inr, Pi.star_apply, doubledVec_inl, doubledVec_inr,
      star_star]
    simp [mul_comm]
  have hquad : star (doubledVec z) ⬝ᵥ ((complexCov V + (1 / 2 : ℂ) • jDiag ι) *ᵥ doubledVec z) =
      star (jDiag ι *ᵥ doubledVec (Complex.I • z)) ⬝ᵥ
        (complexCov V *ᵥ (jDiag ι *ᵥ doubledVec (Complex.I • z))) := by
    rw [hdbl, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, hj_zero,
      smul_zero, add_zero, Matrix.mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct,
      smul_eq_mul, smul_eq_mul, ← mul_assoc]
    simp [Complex.conj_I]
  rw [hlin, hquad]

omit [Fintype ι] in
/-- Vacuum positivity $\frac{1}{2}\Sigma_{\mathrm{vac}} - \frac{1}{2}J_\iota \succeq 0$. -/
theorem posSemidef_half_altBosonicCov_vacuum_sub :
    ((1 / 2 : ℂ) • altBosonicCov (0 : Matrix ι ι ℂ) 0 - (1 / 2 : ℂ) • jDiag ι).PosSemidef := by
  rw [show (1 / 2 : ℂ) • altBosonicCov (0 : Matrix ι ι ℂ) 0 - (1 / 2 : ℂ) • jDiag ι =
      diagonal (Sum.elim (fun _ : ι ↦ (0 : ℂ)) (fun _ ↦ (1 / 2 : ℂ))) by
    ext (i | i) (j | j) <;> by_cases h : i = j <;> simp [altBosonicCov, jDiag_def, h]]
  exact PosSemidef.diagonal (Sum.rec (fun _ ↦ by simp)
    (fun _ ↦ by simp only [Pi.zero_apply, Sum.elim_inr]; norm_num [Complex.nonneg_iff]))

/-- On `Fin 1`, $\frac{1}{2}\Sigma_{\mathrm{vac}} + \frac{1}{2}J_1$ is not positive semidefinite. -/
theorem not_posSemidef_half_altBosonicCov_vacuum_add_fin1 :
    ¬((1 / 2 : ℂ) • altBosonicCov (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 +
      (1 / 2 : ℂ) • jDiag (Fin 1)).PosSemidef := fun hpsd ↦ by
  let v : Fin 1 ⊕ Fin 1 → ℂ := Sum.elim 0 1
  have hnn := hpsd.dotProduct_mulVec_nonneg v
  rw [show star v ⬝ᵥ (((1 / 2 : ℂ) • altBosonicCov (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 +
      (1 / 2 : ℂ) • jDiag (Fin 1)) *ᵥ v) = -(1 / 2 : ℂ) by
    simp [v, altBosonicCov, jDiag_def, fromBlocks_add, fromBlocks_smul, fromBlocks_mulVec,
      smul_mulVec, one_mulVec, neg_mulVec, Fintype.sum_sum_type, dotProduct],
    Complex.nonneg_iff] at hnn
  norm_num at hnn

/-- On `Fin 1`, $\frac{\imath}{2} J_1$ is skew-Hermitian rather than Hermitian. -/
theorem not_isHermitian_half_I_jDiag_fin1 :
    ¬(((Complex.I / 2 : ℂ) • jDiag (Fin 1)).IsHermitian) := fun hherm ↦ by
  have him := congrArg Complex.im (congr_fun (congr_fun hherm.eq (Sum.inl 0)) (Sum.inl 0))
  simp [jDiag_def] at him
  linarith

end CharacteristicAndCovariance

/-! ### Gaussian Wigner Function, Fourier Inversion, Vacuum & Coherent State Moments -/

/-- Vacuum quadrature covariance matrix $\mathbb{V}_{\mathrm{vac}} = \frac{1}{2} I_{2\iota}$. -/
noncomputable def vacuumCov (ι : Type*) [DecidableEq ι] : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  (1 / 2 : ℝ) • 1

section WignerAndFockMoments

variable [Fintype ι] [DecidableEq ι]

private lemma inner_modeNumberState (j : ι) (a b : ℕ) :
    ⟪modeNumberState j a, modeNumberState j b⟫_ℂ = if a = b then 1 else 0 := by
  rw [lp.inner_eq_tsum]
  have hterm : ∀ n : ℕ, ⟪modeNumberState j a n, modeNumberState j b n⟫_ℂ =
      if n = a then (if a = b then 1 else 0) else 0 := fun n ↦
    if hna : n = a then by
      subst hna
      by_cases hab : n = b
      · subst hab; simp [modeNumberState_unfold_gs, sectorIncl_apply_same]
      · simp [modeNumberState_unfold_gs, sectorIncl_apply_same, sectorIncl_apply_of_ne hab, hab]
    else by simp [modeNumberState_unfold_gs, sectorIncl_apply_of_ne hna, hna]
  simp_rw [hterm, tsum_ite_eq]

private lemma norm_modeNumberState (j : ι) (n : ℕ) : ‖modeNumberState j n‖ = 1 := by
  have h := congrArg Complex.re (inner_modeNumberState j n n)
  rw [inner_self_eq_norm_sq_to_K] at h
  simp only [↓reduceIte, Complex.one_re] at h
  exact (sq_eq_one_iff.mp (by exact_mod_cast h)).resolve_right
    (by linarith [norm_nonneg (modeNumberState j n)])

/-- Phase-space Gaussian Wigner function with mean $\mu$ and covariance $\mathbb{V}$
(`eq:wigner function_Gauss`). -/
noncomputable def gaussianWigner (μ : ι ⊕ ι → ℝ) (V : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
    (w : ι ⊕ ι → ℝ) : ℝ :=
  (1 / Real.sqrt ((2 * Real.pi) ^ (2 * Fintype.card ι) * V.det)) *
    Real.exp (-(1 / 2 : ℝ) * ((w - μ) ⬝ᵥ (V⁻¹ *ᵥ (w - μ))))

/-- Symplectic Fourier-transform Wigner representation with exact normalization $(2\pi)^{-2n}$
reconciling Eq. `(eq:wigner function)` with Eq. `(eq:wigner function_Gauss)`. -/
noncomputable def wignerIntegralRep (χ : (ι ⊕ ι → ℝ) → ℂ) (w : ι ⊕ ι → ℝ) : ℝ :=
  ((2 * Real.pi) ^ (2 * Fintype.card ι))⁻¹ *
    (∫ β : ι ⊕ ι → ℝ,
      Complex.exp (-Complex.I * (((w ⬝ᵥ (realJSymp ι *ᵥ β)) : ℝ) : ℂ)) * χ β).re

/-- Un-repaired symplectic Fourier Wigner expression from Eq. `(eq:wigner function)` with
normalization $1/\sqrt{(2\pi)^{2n}} = (2\pi)^{-n}$. -/
noncomputable def wignerIntegralRepPaper (χ : (ι ⊕ ι → ℝ) → ℂ) (w : ι ⊕ ι → ℝ) : ℝ :=
  (Real.sqrt ((2 * Real.pi) ^ (2 * Fintype.card ι)))⁻¹ *
    (∫ β : ι ⊕ ι → ℝ,
      Complex.exp (-Complex.I * (((w ⬝ᵥ (realJSymp ι *ᵥ β)) : ℝ) : ℂ)) * χ β).re

/-- Positivity, `IsGaussianCov`, complex covariance, and determinant of `vacuumCov ι`. -/
theorem vacuumCov_properties :
    (vacuumCov ι).PosDef ∧ IsGaussianCov (vacuumCov ι) ∧
      complexCov (vacuumCov ι) = (1 / 2 : ℂ) • 1 ∧
      (vacuumCov ι).det = (1 / 2 : ℝ) ^ (2 * Fintype.card ι) := by
  have hpos : (vacuumCov ι).PosDef := by
    rw [vacuumCov, show (1 / 2 : ℝ) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) =
        diagonal (fun _ ↦ (1 / 2 : ℝ)) by
      ext i j; by_cases h : i = j <;> simp [h]]
    exact PosDef.diagonal fun _ ↦ by norm_num
  have hgauss : IsGaussianCov (vacuumCov ι) := by
    simpa [vacuumCov] using isGaussianCov_half_smul_mul_transpose_of_isRealSymplecticMat
      (isRealSymplecticMat_one (ι := ι))
  refine ⟨hpos, hgauss, ?_, ?_⟩
  · rw [complexCov, show (vacuumCov ι).map Complex.ofReal = (1 / 2 : ℂ) • 1 by
      ext i j; by_cases h : i = j <;> simp [vacuumCov, h]]
    simp
  · rw [vacuumCov, det_smul, det_one, mul_one, Fintype.card_sum, two_mul]

/-- On `Fin 1`, the vacuum Wigner function equals $\frac{1}{\pi}\exp(-w^\top w)$. -/
theorem gaussianWigner_vacuum_fin1 (w : Fin 1 ⊕ Fin 1 → ℝ) :
    gaussianWigner 0 (vacuumCov (Fin 1)) w = (1 / Real.pi) * Real.exp (-(w ⬝ᵥ w)) := by
  have hdet : (vacuumCov (Fin 1)).det = 1 / 4 := by
    rw [vacuumCov_properties.2.2.2]; norm_num
  have hinv : (vacuumCov (Fin 1))⁻¹ = (2 : ℝ) • 1 := inv_eq_right_inv <| by
    rw [vacuumCov, Matrix.mul_smul, Matrix.mul_one, smul_smul]; norm_num
  rw [gaussianWigner, hdet, hinv,
    show Real.sqrt ((2 * Real.pi) ^ (2 * Fintype.card (Fin 1)) * (1 / 4 : ℝ)) = Real.pi by
      rw [show (2 * Real.pi) ^ (2 * Fintype.card (Fin 1)) * (1 / 4 : ℝ) = Real.pi ^ 2 by
        simp; ring, Real.sqrt_sq Real.pi_pos.le],
    sub_zero, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  congr 2; ring

/-- On `Fin 1`, the vacuum Wigner value at $[1, 0]^\top$ differs from
$\frac{1}{\pi}\exp(-\frac{1}{2}w^\top w)$ (Example 4.1). -/
theorem gaussianWigner_vacuum_fin1_ne_half_exp :
    let w₀ : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim 1 0
    gaussianWigner 0 (vacuumCov (Fin 1)) w₀ ≠
      (1 / Real.pi) * Real.exp (-(1 / 2 : ℝ) * (w₀ ⬝ᵥ w₀)) := by
  intro w₀
  rw [gaussianWigner_vacuum_fin1, show w₀ ⬝ᵥ w₀ = 1 by
    simp [w₀, Fintype.sum_sum_type, dotProduct], mul_one]
  intro heq
  linarith [Real.exp_injective (mul_left_cancel₀ (one_div_ne_zero Real.pi_pos.ne') heq)]

private lemma integral_comp_orthoMatrix {p : Type*} [Fintype p] [DecidableEq p]
    {M : Matrix p p ℝ} (hMM : Mᵀ * M = 1) (f : (p → ℝ) → ℂ) (hf : Continuous f) :
    ∫ x : p → ℝ, f (M *ᵥ x) = ∫ x : p → ℝ, f x := by
  have hdet_sq : M.det ^ 2 = 1 := by
    calc M.det ^ 2 = M.det * M.det := sq M.det
      _ = (Mᵀ * M).det := by rw [det_mul, det_transpose]
      _ = 1 := by rw [hMM, det_one]
  have hdet_abs : |M.det| = 1 := by
    nlinarith [sq_abs M.det, abs_nonneg M.det]
  have hdet_ne : M.det ≠ 0 := fun h0 ↦ by simp [h0] at hdet_abs
  have hmap : Measure.map (Matrix.toLin' M) volume = (volume : Measure (p → ℝ)) := by
    rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hdet_ne, abs_inv, hdet_abs, inv_one,
      ENNReal.ofReal_one, one_smul]
  have hint := MeasureTheory.integral_map (μ := (volume : Measure (p → ℝ)))
    (φ := Matrix.toLin' M) (LinearMap.continuous_on_pi (Matrix.toLin' M)).aemeasurable
    hf.aestronglyMeasurable
  rw [hmap] at hint
  simpa [Matrix.toLin'_apply] using hint.symm

/-- Exact Gaussian Fourier inversion: for every mean $\mu$ and symmetric positive definite
covariance $\mathbb{V}$, the symplectic Fourier representation `wignerIntegralRep` of
`gaussianCharPhase μ V` equals `gaussianWigner μ V`. -/
theorem wignerIntegralRep_gaussianChar_eq_gaussianWigner (μ : ι ⊕ ι → ℝ)
    {V : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ} (hV : V.PosDef) (w : ι ⊕ ι → ℝ) :
    wignerIntegralRep (gaussianCharPhase μ V) w = gaussianWigner μ V w := by
  let y : ι ⊕ ι → ℝ := w - μ
  let integrand₁ : (ι ⊕ ι → ℝ) → ℂ := fun u ↦
    Complex.exp (-Complex.I * (((y ⬝ᵥ u) : ℝ) : ℂ) - (1 / 2 : ℂ) * (((u ⬝ᵥ (V *ᵥ u)) : ℝ) : ℂ))
  have hcont₁ : Continuous integrand₁ := by fun_prop
  have h_rearrange : (fun β : ι ⊕ ι → ℝ ↦
      Complex.exp (-Complex.I * (((w ⬝ᵥ (realJSymp ι *ᵥ β)) : ℝ) : ℂ)) *
        gaussianCharPhase μ V β) =
      fun β ↦ integrand₁ (realJSymp ι *ᵥ β) := by
    ext β
    dsimp [integrand₁, gaussianCharPhase]
    rw [← Complex.exp_add]
    congr 1
    simp only [y, sub_dotProduct, Complex.ofReal_sub]
    ring
  have hJ_orth : (realJSymp ι)ᵀ * realJSymp ι = 1 := by
    rw [realJSymp_transpose, neg_mul, realJSymp_mul_self, neg_neg]
  have hstep1 : (∫ β : ι ⊕ ι → ℝ, integrand₁ (realJSymp ι *ᵥ β)) = ∫ u : ι ⊕ ι → ℝ, integrand₁ u :=
    integral_comp_orthoMatrix hJ_orth integrand₁ hcont₁
  let U : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := (hV.isHermitian.eigenvectorUnitary : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
  let d : ι ⊕ ι → ℝ := hV.isHermitian.eigenvalues
  have hd_pos : ∀ i, 0 < d i := hV.eigenvalues_pos
  have hUU' : Uᵀ * U = 1 := by
    have h1 := Unitary.coe_star_mul_self hV.isHermitian.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using h1
  have hUU : U * Uᵀ = 1 := by
    have h1 := Unitary.coe_mul_star_self hV.isHermitian.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using h1
  have hV_spec : V = U * diagonal d * Uᵀ := by
    have h0 := hV.isHermitian.spectral_theorem
    rwa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] at h0
  have hV_inv : V⁻¹ = U * diagonal (fun i ↦ (d i)⁻¹) * Uᵀ := inv_eq_right_inv <| by
    have hdiag1 : diagonal (fun i ↦ d i * (d i)⁻¹) = (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) := by
      rw [← diagonal_one]
      congr 1
      ext i
      exact mul_inv_cancel₀ (hd_pos i).ne'
    calc V * (U * diagonal (fun i ↦ (d i)⁻¹) * Uᵀ)
        = U * (diagonal d * ((Uᵀ * U) * diagonal (fun i ↦ (d i)⁻¹))) * Uᵀ := by
          rw [hV_spec]; simp only [Matrix.mul_assoc]
      _ = U * diagonal (fun i ↦ d i * (d i)⁻¹) * Uᵀ := by
          rw [hUU', Matrix.one_mul, diagonal_mul_diagonal]
      _ = 1 := by rw [hdiag1, Matrix.mul_one, hUU]
  have hstep2 : (∫ u : ι ⊕ ι → ℝ, integrand₁ u) = ∫ v : ι ⊕ ι → ℝ, integrand₁ (U *ᵥ v) :=
    (integral_comp_orthoMatrix hUU' integrand₁ hcont₁).symm
  let y' : ι ⊕ ι → ℝ := Uᵀ *ᵥ y
  have hUv : ∀ v : ι ⊕ ι → ℝ, Uᵀ *ᵥ (U *ᵥ v) = v := fun v ↦ by
    rw [mulVec_mulVec, hUU', one_mulVec]
  have hquad_v : ∀ v : ι ⊕ ι → ℝ,
      (U *ᵥ v) ⬝ᵥ (V *ᵥ (U *ᵥ v)) = ∑ i : ι ⊕ ι, d i * (v i) ^ 2 := fun v ↦ by
    calc (U *ᵥ v) ⬝ᵥ (V *ᵥ (U *ᵥ v))
        = (U *ᵥ v) ⬝ᵥ (U *ᵥ (diagonal d *ᵥ (Uᵀ *ᵥ (U *ᵥ v)))) := by
          rw [hV_spec, ← mulVec_mulVec, ← mulVec_mulVec]
      _ = (Uᵀ *ᵥ (U *ᵥ v)) ⬝ᵥ (diagonal d *ᵥ (Uᵀ *ᵥ (U *ᵥ v))) :=
          dotProduct_transpose_mulVec_real U (U *ᵥ v) (diagonal d *ᵥ (Uᵀ *ᵥ (U *ᵥ v)))
      _ = v ⬝ᵥ (diagonal d *ᵥ v) := by rw [hUv v]
      _ = ∑ i : ι ⊕ ι, d i * (v i) ^ 2 := by
          simp [dotProduct, mulVec_diagonal, sq, mul_left_comm]
  have hlin_v : ∀ v : ι ⊕ ι → ℝ, y ⬝ᵥ (U *ᵥ v) = ∑ i : ι ⊕ ι, y' i * v i := fun v ↦ by
    rw [dotProduct_transpose_mulVec_real]
    rfl
  have hint_exp : (fun v : ι ⊕ ι → ℝ ↦ integrand₁ (U *ᵥ v)) =
      fun v ↦ Complex.exp (-∑ i : ι ⊕ ι, ((d i / 2 : ℝ) : ℂ) * (v i : ℂ) ^ 2 +
        ∑ i : ι ⊕ ι, (-Complex.I * (y' i : ℂ)) * (v i : ℂ)) := by
    ext v
    dsimp [integrand₁]
    rw [hquad_v v, hlin_v v]
    congr 1
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, Finset.mul_sum]
    rw [sub_eq_add_neg, add_comm]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      push_cast; ring
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
  have hcexp := GaussianFourier.integral_cexp_neg_sum_mul_add (ι := ι ⊕ ι)
    (b := fun i ↦ ((d i / 2 : ℝ) : ℂ)) (c := fun i ↦ (-Complex.I * (y' i : ℂ)))
    (fun i ↦ by simpa using half_pos (hd_pos i))
  have hprod_eval : (∏ i : ι ⊕ ι, ((Real.pi : ℂ) / ((d i / 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) *
      Complex.exp ((-Complex.I * (y' i : ℂ)) ^ 2 / (4 * ((d i / 2 : ℝ) : ℂ)))) =
      (((∏ i : ι ⊕ ι, Real.sqrt (2 * Real.pi / d i)) *
        Real.exp (-(1 / 2 : ℝ) * (y ⬝ᵥ (V⁻¹ *ᵥ y))) : ℝ) : ℂ) := by
    have hfac : ∀ i : ι ⊕ ι,
        ((Real.pi : ℂ) / ((d i / 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
          ((Real.sqrt (2 * Real.pi / d i) : ℝ) : ℂ) := fun i ↦ by
      have hdiv : ((Real.pi : ℂ) / ((d i / 2 : ℝ) : ℂ)) =
          ((2 * Real.pi / d i : ℝ) : ℂ) := by
        push_cast; ring
      rw [hdiv, Real.sqrt_eq_rpow, Complex.ofReal_cpow (div_nonneg (by positivity) (hd_pos i).le)]
      norm_num
    have hexp_term : ∀ i : ι ⊕ ι,
        ((-Complex.I * (y' i : ℂ)) ^ 2 / (4 * ((d i / 2 : ℝ) : ℂ))) =
          ((-(1 / 2 : ℝ) * (y' i * (d i)⁻¹ * y' i) : ℝ) : ℂ) := fun i ↦ by
      rw [mul_pow, neg_sq, Complex.I_sq]
      push_cast; ring
    simp_rw [hfac, hexp_term, Finset.prod_mul_distrib, ← Complex.exp_sum, ← Complex.ofReal_prod]
    have hsum_y : (∑ i : ι ⊕ ι, -(1 / 2 : ℝ) * (y' i * (d i)⁻¹ * y' i)) =
        -(1 / 2 : ℝ) * (y ⬝ᵥ (V⁻¹ *ᵥ y)) := by
      rw [← Finset.mul_sum, hV_inv, Matrix.mul_assoc, ← mulVec_mulVec y,
        dotProduct_transpose_mulVec_real]
      congr 1
      simp only [y', dotProduct, ← mulVec_mulVec, mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [← Complex.ofReal_sum, hsum_y, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  have hdetV : V.det = ∏ i : ι ⊕ ι, d i := by
    simpa using hV.isHermitian.det_eq_prod_eigenvalues
  have hsqrt_prod : (∏ i : ι ⊕ ι, Real.sqrt (2 * Real.pi / d i)) =
      (2 * Real.pi) ^ Fintype.card ι / Real.sqrt V.det := by
    rw [← Real.sqrt_prod _ (fun i _ ↦ div_nonneg (by positivity) (hd_pos i).le),
      Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_sum, ← two_mul,
      ← hdetV, Real.sqrt_div (by positivity), mul_comm 2 (Fintype.card ι), pow_mul,
      Real.sqrt_sq (by positivity)]
  have h_re_int : (∫ β : ι ⊕ ι → ℝ,
      Complex.exp (-Complex.I * (((w ⬝ᵥ (realJSymp ι *ᵥ β)) : ℝ) : ℂ)) *
        gaussianCharPhase μ V β).re =
      ((2 * Real.pi) ^ Fintype.card ι / Real.sqrt V.det) *
        Real.exp (-(1 / 2 : ℝ) * (y ⬝ᵥ (V⁻¹ *ᵥ y))) := by
    rw [h_rearrange, hstep1, hstep2, hint_exp, hcexp, hprod_eval, Complex.ofReal_re, hsqrt_prod]
  rw [wignerIntegralRep, h_re_int, gaussianWigner]
  have hdet_pos : 0 < V.det := hV.det_pos
  have h2pi_pos : 0 < (2 * Real.pi) ^ Fintype.card ι := by positivity
  rw [one_div, Real.sqrt_mul (by positivity),
    show (2 * Real.pi) ^ (2 * Fintype.card ι) = ((2 * Real.pi) ^ Fintype.card ι) ^ 2 by ring,
    Real.sqrt_sq h2pi_pos.le]
  dsimp [y]
  field_simp [h2pi_pos.ne', (Real.sqrt_pos.mpr hdet_pos).ne']

/-- On `Fin 1`, the paper's Eq. `(eq:wigner function)` normalization $1/\sqrt{(2\pi)^{2n}} =
(2\pi)^{-n}$ yields $2 \neq 1/\pi$ for the vacuum state. -/
theorem wignerIntegralRepPaper_vacuum_ne_gaussianWigner :
    wignerIntegralRepPaper (gaussianCharPhase 0 (vacuumCov (Fin 1))) 0 ≠
      gaussianWigner 0 (vacuumCov (Fin 1)) 0 := by
  have h1 : wignerIntegralRep (gaussianCharPhase 0 (vacuumCov (Fin 1))) 0 = 1 / Real.pi := by
    rw [wignerIntegralRep_gaussianChar_eq_gaussianWigner 0 vacuumCov_properties.1 0,
      gaussianWigner_vacuum_fin1, dotProduct_zero, neg_zero, Real.exp_zero, mul_one]
  have h2 : wignerIntegralRepPaper (gaussianCharPhase 0 (vacuumCov (Fin 1))) 0 =
      (2 * Real.pi) * wignerIntegralRep (gaussianCharPhase 0 (vacuumCov (Fin 1))) 0 := by
    dsimp [wignerIntegralRepPaper, wignerIntegralRep]
    rw [Fintype.card_fin, mul_one, Real.sqrt_sq (by positivity), ← mul_assoc]
    congr 1
    field_simp [Real.pi_pos.ne']
  rw [h2, h1, gaussianWigner_vacuum_fin1, dotProduct_zero, neg_zero, Real.exp_zero, mul_one]
  have hpi : 2 * Real.pi * (1 / Real.pi) = 2 := by
    field_simp [Real.pi_pos.ne']
  rw [hpi]
  intro heq
  have hpi_eq : Real.pi = 1 / 2 := by
    have := congrArg (fun x ↦ x * Real.pi) heq
    field_simp [Real.pi_pos.ne'] at this
    linarith
  linarith [Real.pi_gt_three]

/-- On `Fin 1`, using the un-repaired Eq. `(eq:gaussian_chara)` sign $-\imath\mu^\top\mathbb{J}_1
\beta$ shifts the Wigner peak from $+\mu$ to $-\mu$, giving $\frac{1}{\pi} e^{-4} \neq
\frac{1}{\pi}$ at $w = \mu = [1, 0]^\top$. -/
theorem wignerIntegralRep_gaussianCharPhasePaper_ne_gaussianWigner :
    let μ : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim 1 0
    wignerIntegralRep (gaussianCharPhasePaper μ (vacuumCov (Fin 1))) μ ≠
      gaussianWigner μ (vacuumCov (Fin 1)) μ := by
  intro μ
  have hpaper_eq : gaussianCharPhasePaper μ (vacuumCov (Fin 1)) =
      gaussianCharPhase (-μ) (vacuumCov (Fin 1)) := by
    ext β
    dsimp [gaussianCharPhasePaper, gaussianCharPhase]
    have hV_beta : (realJSymp (Fin 1) *ᵥ β) ⬝ᵥ
        (vacuumCov (Fin 1) *ᵥ (realJSymp (Fin 1) *ᵥ β)) = β ⬝ᵥ (vacuumCov (Fin 1) *ᵥ β) := by
      have hJ : (realJSymp (Fin 1))ᵀ * realJSymp (Fin 1) = 1 := by
        rw [realJSymp_transpose, neg_mul, realJSymp_mul_self, neg_neg]
      rw [vacuumCov, smul_mulVec, one_mulVec, dotProduct_smul, smul_mulVec, one_mulVec,
        dotProduct_smul, dotProduct_transpose_mulVec_real, mulVec_mulVec, hJ, one_mulVec]
    rw [hV_beta, neg_dotProduct]
    congr 1; push_cast; ring
  rw [hpaper_eq, wignerIntegralRep_gaussianChar_eq_gaussianWigner (-μ) vacuumCov_properties.1 μ,
    gaussianWigner, gaussianWigner]
  have hdet : (vacuumCov (Fin 1)).det = 1 / 4 := by
    rw [vacuumCov_properties.2.2.2]; norm_num
  have hinv : (vacuumCov (Fin 1))⁻¹ = (2 : ℝ) • 1 := inv_eq_right_inv <| by
    rw [vacuumCov, Matrix.mul_smul, Matrix.mul_one, smul_smul]; norm_num
  have hsqrt : Real.sqrt ((2 * Real.pi) ^ (2 * Fintype.card (Fin 1)) * (1 / 4 : ℝ)) = Real.pi := by
    rw [show (2 * Real.pi) ^ (2 * Fintype.card (Fin 1)) * (1 / 4 : ℝ) = Real.pi ^ 2 by
      simp; ring, Real.sqrt_sq Real.pi_pos.le]
  rw [hdet, hinv, hsqrt, sub_neg_eq_add, sub_self, mulVec_zero, dotProduct_zero, mul_zero,
    Real.exp_zero, show μ + μ = (2 : ℝ) • μ by ext x; simp; ring,
    show (2 : ℝ) • μ ⬝ᵥ ((2 : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)) *ᵥ
        ((2 : ℝ) • μ) = 8 * (μ ⬝ᵥ μ) by
      simp only [mulVec_smul, smul_mulVec, one_mulVec, dotProduct_smul, smul_dotProduct,
        smul_eq_mul]
      ring,
    show μ ⬝ᵥ μ = 1 by simp [μ, Fintype.sum_sum_type, dotProduct]]
  intro heq
  have hexp := Real.exp_injective
    ((mul_left_cancel₀ (one_div_ne_zero Real.pi_pos.ne') heq).trans Real.exp_zero.symm)
  norm_num at hexp

private lemma coherentState_annihil_mode (α : EuclideanSpace ℂ ι) (j : ι)
    (Ψ : (numberOpSqrt (H := EuclideanSpace ℂ ι)).domain)
    (hΨ : (Ψ : ModeFock ι) = coherentState α) :
    annihilOpLinear (modeBasis j) Ψ = α.ofLp j • coherentState α := by
  rw [show Ψ = Complex.exp (-((‖α‖ ^ 2 : ℝ) : ℂ) / 2) •
      ⟨expVec α, expVec_mem_numberOpSqrt_domain α⟩ from
        Subtype.ext (hΨ.trans (coherentState_def α)),
    map_smul,
    show annihilOpLinear (modeBasis j) ⟨expVec α, _⟩ = annihilOp (modeBasis j) ⟨expVec α, _⟩
      from rfl,
    annihilOp_expVec,
    show ⟪modeBasis j, α⟫_ℂ = α.ofLp j by
      rw [modeBasis_unfold_gs, EuclideanSpace.inner_single_left, map_one, one_mul],
    smul_comm, ← coherentState_def]

private lemma coherentState_shifted_create_norm_sq (α : EuclideanSpace ℂ ι) (j : ι)
    (ψs : (numberOpSqrt (H := EuclideanSpace ℂ ι)).domain)
    (hψs : (ψs : ModeFock ι) = coherentState α) :
    let ψ := coherentState α
    let v := createOpLinear (modeBasis j) ψs - star (α.ofLp j) • ψ
    ⟪ψ, v⟫_ℂ = 0 ∧ ‖v‖ ^ 2 = 1 := by
  intro ψ v
  have hψ_norm : ‖ψ‖ = 1 := norm_coherentState α
  have hψ_inner : ⟪ψ, ψ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hψ_norm]; simp
  have han : annihilOp (modeBasis j) ψs = α.ofLp j • ψ := coherentState_annihil_mode α j ψs hψs
  have hv_orth : ⟪ψ, v⟫_ℂ = 0 := by
    have h1 := (inner_annihilOp_eq_inner_createOp (modeBasis j) ψs ψs).symm
    rw [hψs, han, inner_smul_left, hψ_inner, mul_one] at h1
    change ⟪ψ, createOpLinear (modeBasis j) ψs⟫_ℂ = _ at h1
    dsimp [v]
    rw [inner_sub_right, h1, inner_smul_right, hψ_inner, mul_one]
    simp
  have hcr_norm : ‖createOpLinear (modeBasis j) ψs‖ ^ 2 = ‖α.ofLp j‖ ^ 2 + 1 := by
    have h2 := norm_sq_createOp (modeBasis j) ψs
    rw [hψs, han, norm_smul, hψ_norm, norm_modeBasis] at h2
    change ‖createOpLinear (modeBasis j) ψs‖ ^ 2 = _ at h2
    linear_combination h2
  have hpyth : ‖v + star (α.ofLp j) • ψ‖ ^ 2 = ‖v‖ ^ 2 + ‖star (α.ofLp j) • ψ‖ ^ 2 := by
    rw [@norm_add_sq ℂ,
      show ⟪v, star (α.ofLp j) • ψ⟫_ℂ = 0 by
        rw [inner_smul_right, ← inner_conj_symm v ψ, hv_orth, map_zero, mul_zero]]
    simp
  rw [show v + star (α.ofLp j) • ψ = createOpLinear (modeBasis j) ψs by dsimp [v]; abel,
    hcr_norm, norm_smul, norm_star, hψ_norm, mul_one] at hpyth
  exact ⟨hv_orth, by linarith⟩

/-- Quadrature means, variances $\frac{1}{2}$, and Heisenberg saturation on Fock coherent states
(Example 4.1). -/
theorem coherentState_pos_mom_variance_saturation (α : EuclideanSpace ℂ ι) (j : ι) :
    let ψ := coherentState α
    let hψ : ψ ∈ (numberOp (H := EuclideanSpace ℂ ι)).domain := by
      dsimp [ψ]
      rw [coherentState_def]
      exact Submodule.smul_mem _ _ (expVec_mem_numberOp_domain α)
    let ψs : (numberOpSqrt (H := EuclideanSpace ℂ ι)).domain :=
      ⟨ψ, numberOp_domain_le_numberOpSqrt_domain hψ⟩
    ⟪ψ, modePosOp j ψs⟫_ℂ = ((Real.sqrt 2 * (α.ofLp j).re : ℝ) : ℂ) ∧
    ⟪ψ, modeMomOp j ψs⟫_ℂ = ((Real.sqrt 2 * (α.ofLp j).im : ℝ) : ℂ) ∧
    ‖modePosOp j ψs - ⟪ψ, modePosOp j ψs⟫_ℂ • ψ‖ ^ 2 = 1 / 2 ∧
    ‖modeMomOp j ψs - ⟪ψ, modeMomOp j ψs⟫_ℂ • ψ‖ ^ 2 = 1 / 2 ∧
    ‖modePosOp j ψs - ⟪ψ, modePosOp j ψs⟫_ℂ • ψ‖ *
      ‖modeMomOp j ψs - ⟪ψ, modeMomOp j ψs⟫_ℂ • ψ‖ =
      (1 / 2 : ℝ) * ‖⟪ψ, modePosOp j ⟨modeMomOp j ψs, modeMomOp_mem_domain j hψ⟩ -
        modeMomOp j ⟨modePosOp j ψs, modePosOp_mem_domain j hψ⟩⟫_ℂ‖ := by
  intro ψ hψ ψs
  obtain ⟨hv_orth, hv_norm⟩ := coherentState_shifted_create_norm_sq α j ψs rfl
  let z := α.ofLp j
  let cr := createOpLinear (modeBasis j) ψs
  let an := annihilOpLinear (modeBasis j) ψs
  let v := cr - star z • ψ
  have han : an = z • ψ := coherentState_annihil_mode α j ψs rfl
  have hψ_inner : ⟪ψ, ψ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, norm_coherentState]; simp
  have hpos_vec : modePosOp j ψs = invSqrt2C • v + ((Real.sqrt 2 * z.re : ℝ) : ℂ) • ψ := by
    change invSqrt2C • (cr + an) = _
    rw [show cr + an = v + ((2 * z.re : ℝ) : ℂ) • ψ by
        rw [show v = cr - star z • ψ from rfl, han,
          ← show star z + z = ((2 * z.re : ℝ) : ℂ) by
            rw [Complex.star_def, add_comm, Complex.add_conj],
          add_smul]
        abel,
      smul_add, smul_smul, invSqrt2C, ← Complex.ofReal_mul, ← mul_assoc, inv_sqrt_two_mul_two]
  have hmom_vec : modeMomOp j ψs =
      (invSqrt2C * Complex.I) • v + ((Real.sqrt 2 * z.im : ℝ) : ℂ) • ψ := by
    change (invSqrt2C * Complex.I) • (cr - an) = _
    have hsc : (invSqrt2C * Complex.I) * (-((2 * z.im : ℝ) : ℂ) * Complex.I) =
        ((Real.sqrt 2 * z.im : ℝ) : ℂ) := by
      have h1 : (invSqrt2C * Complex.I) * (-((2 * z.im : ℝ) : ℂ) * Complex.I) =
          -(Complex.I * Complex.I) * (((1 / Real.sqrt 2 : ℝ) * 2 * z.im : ℝ) : ℂ) := by
        dsimp [invSqrt2C]; push_cast; ring
      rw [h1, Complex.I_mul_I, inv_sqrt_two_mul_two]; ring
    rw [show cr - an = v + (-((2 * z.im : ℝ) : ℂ) * Complex.I) • ψ by
        rw [show v = cr - star z • ψ from rfl, han,
          ← show star z - z = -((2 * z.im : ℝ) : ℂ) * Complex.I by
            apply Complex.ext <;> simp [sub_eq_add_neg]; ring,
          sub_smul]
        abel,
      smul_add, smul_smul, hsc]
  have hexp_var : ∀ (w : ModeFock ι) (c μ : ℂ), ‖c‖ ^ 2 = 1 / 2 → w = c • v + μ • ψ →
      ⟪ψ, w⟫_ℂ = μ ∧ ‖w - ⟪ψ, w⟫_ℂ • ψ‖ ^ 2 = 1 / 2 := fun w c μ hc hw ↦ by
    have hexp : ⟪ψ, w⟫_ℂ = μ := by
      rw [hw, inner_add_right, inner_smul_right, inner_smul_right, hv_orth, hψ_inner]; ring
    exact ⟨hexp, by rw [hexp, hw, add_sub_cancel_right, norm_smul, mul_pow, hc, hv_norm, mul_one]⟩
  obtain ⟨hpos_exp, hpos_var⟩ := hexp_var _ _ _ norm_sq_invSqrt2C hpos_vec
  obtain ⟨hmom_exp, hmom_var⟩ := hexp_var _ _ _
    (by rw [norm_mul, Complex.norm_I, mul_one]; exact norm_sq_invSqrt2C) hmom_vec
  have hcomm : ⟪ψ, modePosOp j ⟨modeMomOp j ψs, modeMomOp_mem_domain j hψ⟩ -
      modeMomOp j ⟨modePosOp j ψs, modePosOp_mem_domain j hψ⟩⟫_ℂ = Complex.I :=
    (congrArg (⟪ψ, ·⟫_ℂ) (modePosOp_modeMomOp_comm j j hψ)).trans
      (by simp only [↓reduceIte, inner_smul_right, hψ_inner, mul_one])
  refine ⟨hpos_exp, hmom_exp, hpos_var, hmom_var, ?_⟩
  have hsq : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by rw [sq, inv_sqrt_two_mul_self_real]
  rw [hcomm, Complex.norm_I, mul_one,
    (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (hpos_var.trans hsq.symm),
    (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (hmom_var.trans hsq.symm),
    inv_sqrt_two_mul_self_real]

/-- Single-mode Fock vacuum quadrature moments and minimum-uncertainty saturation (Example 4.1). -/
theorem vacuum_quadrature_moments :
    let vac : ModeFock (Fin 1) := vacuum
    let vac_s : (numberOpSqrt (H := EuclideanSpace ℂ (Fin 1))).domain :=
      ⟨vac, vacuum_mem_numberOpSqrt_domain⟩
    ⟪vac, modePosOp 0 vac_s⟫_ℂ = 0 ∧ ⟪vac, modeMomOp 0 vac_s⟫_ℂ = 0 ∧
    ‖modePosOp 0 vac_s‖ ^ 2 = 1 / 2 ∧ ‖modeMomOp 0 vac_s‖ ^ 2 = 1 / 2 ∧
    ⟪modeMomOp 0 vac_s, modePosOp 0 vac_s⟫_ℂ = -Complex.I / 2 ∧
    ‖modePosOp 0 vac_s‖ * ‖modeMomOp 0 vac_s‖ = 1 / 2 := by
  intro vac vac_s
  let ket1 := modeNumberState (0 : Fin 1) 1
  have han0 : annihilOpLinear (modeBasis (0 : Fin 1)) vac_s = 0 := annihilOp_vacuum (modeBasis 0)
  have hcr0 : createOpLinear (modeBasis (0 : Fin 1)) vac_s = ket1 := by
    rw [show vac_s = ⟨modeNumberState 0 0, modeNumberState_mem_numberOpSqrt_domain 0 0⟩ from
      Subtype.ext (modeNumberState_zero 0).symm]
    exact (modeCreateOp_numberState (0 : Fin 1) 0).trans (by simp [ket1])
  have hq : modePosOp 0 vac_s = invSqrt2C • ket1 := by
    change invSqrt2C • (createOpLinear _ _ + annihilOpLinear _ _) = _
    rw [hcr0, han0, add_zero]
  have hp : modeMomOp 0 vac_s = (invSqrt2C * Complex.I) • ket1 := by
    change (invSqrt2C * Complex.I) • (createOpLinear _ _ - annihilOpLinear _ _) = _
    rw [hcr0, han0, sub_zero]
  have hv01 : ⟪vac, ket1⟫_ℂ = 0 := by
    rw [show vac = modeNumberState 0 0 from (modeNumberState_zero 0).symm, inner_modeNumberState]
    simp
  have hq_n : ‖modePosOp 0 vac_s‖ = 1 / Real.sqrt 2 := by
    rw [hq, norm_smul, invSqrt2C, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      norm_modeNumberState, mul_one]
  have hp_n : ‖modeMomOp 0 vac_s‖ = 1 / Real.sqrt 2 := by
    rw [hp, norm_smul, norm_mul, invSqrt2C, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Complex.norm_I, mul_one, norm_modeNumberState, mul_one]
  refine ⟨by rw [hq, inner_smul_right, hv01, mul_zero],
    by rw [hp, inner_smul_right, hv01, mul_zero],
    by rw [hq_n, sq, inv_sqrt_two_mul_self_real],
    by rw [hp_n, sq, inv_sqrt_two_mul_self_real], ?_,
    by rw [hq_n, hp_n, inv_sqrt_two_mul_self_real]⟩
  rw [hp, hq, inner_smul_left, inner_smul_right, inner_modeNumberState]
  simp only [↓reduceIte, mul_one, map_mul, invSqrt2C, Complex.conj_ofReal, Complex.conj_I]
  linear_combination -Complex.I * inv_sqrt_two_mul_self_complex

/-- Number-basis overlap $\langle k | \alpha \rangle = e^{-|\alpha|^2 / 2} \alpha^k / \sqrt{k!}$.
-/
theorem inner_modeNumberState_coherentState_fin1 (z : ℂ) (k : ℕ) :
    ⟪modeNumberState (0 : Fin 1) k, coherentState (z • modeBasis (0 : Fin 1))⟫_ℂ =
      Complex.exp (-((‖z‖ ^ 2 : ℝ) : ℂ) / 2) *
        (z ^ k / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)) := by
  rw [coherentState_def,
    show ‖z • modeBasis (0 : Fin 1)‖ = ‖z‖ by rw [norm_smul, norm_modeBasis, mul_one],
    inner_smul_right, modeNumberState_unfold_gs, lp.inner_eq_tsum]
  have hterm : ∀ n : ℕ,
      ⟪(sectorIncl k (symPow k (modeBasis (0 : Fin 1))) : ModeFock (Fin 1)) n,
        expVec (z • modeBasis (0 : Fin 1)) n⟫_ℂ =
        if n = k then ⟪symPow k (modeBasis (0 : Fin 1)),
          expVec (z • modeBasis (0 : Fin 1)) k⟫_ℂ else 0 := fun n ↦
    if hn : n = k then by subst hn; simp [sectorIncl_apply_same]
    else by simp [sectorIncl_apply_of_ne hn, hn]
  simp_rw [hterm, tsum_ite_eq, expVec_apply, inner_smul_right, inner_symPow, inner_smul_right,
    inner_modeBasis]
  simp [div_eq_inv_mul, mul_comm]

omit [DecidableEq ι] in
/-- Coherent-state characteristic function on `ModeFock ι`:
$\langle z | \mathbf{D}(\alpha) | z \rangle =
\exp(-2\imath\,\mathrm{Im}\langle\alpha, z\rangle - \|\alpha\|^2/2)$. -/
theorem fockPureChar_coherentState (z α : EuclideanSpace ℂ ι) :
    fockPureChar (coherentState z) α =
      Complex.exp (-2 * Complex.I * ((⟪α, z⟫_ℂ).im : ℂ) - (((‖α‖ ^ 2 : ℝ) : ℂ) / 2)) := by
  rw [fockPureChar, modeDisplacement_def, ← weylOp_vacuum_eq_coherentState z]
  have hadj : ⟪weylOp z vacuum, weylOp α (weylOp z vacuum)⟫_ℂ =
      ⟪vacuum, weylOp (-z) (weylOp α (weylOp z vacuum))⟫_ℂ := by
    calc ⟪weylOp z vacuum, weylOp α (weylOp z vacuum)⟫_ℂ
        = ⟪weylOp z vacuum, weylOp z ((weylOp z).symm (weylOp α (weylOp z vacuum)))⟫_ℂ := by
          rw [(weylOp z).apply_symm_apply]
      _ = ⟪vacuum, (weylOp z).symm (weylOp α (weylOp z vacuum))⟫_ℂ :=
          (weylOp z).inner_map_map _ _
      _ = ⟪vacuum, weylOp (-z) (weylOp α (weylOp z vacuum))⟫_ℂ := by rw [weylOp_symm]
  have him_neg : (⟪-z, α + z⟫_ℂ).im = (⟪α, z⟫_ℂ).im := by
    have hzz : ⟪z, z⟫_ℂ = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [inner_neg_left, inner_add_right, hzz, Complex.neg_im, Complex.add_im,
      ← inner_conj_symm α z, Complex.conj_im, Complex.ofReal_im]
    ring
  have hv0 : ⟪(vacuum : ModeFock ι), weylOp α vacuum⟫_ℂ =
      Complex.exp (-(((‖α‖ ^ 2 : ℝ) : ℂ) / 2)) := by
    rw [weylOp_vacuum, ← expVec_zero_vec, inner_smul_right, inner_expVec, inner_zero_left,
      Complex.exp_zero, mul_one]
  have hcomp1 : weylOp α (weylOp z vacuum) =
      Complex.exp (-Complex.I * ((⟪α, z⟫_ℂ).im : ℂ)) • weylOp (α + z) vacuum :=
    weylOp_comp_apply α z vacuum
  rw [hadj, hcomp1, map_smul, weylOp_comp_apply, smul_smul, him_neg,
    show -z + (α + z) = α by abel, inner_smul_right, hv0, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; ring

/-- Exact match between the coherent-state Weyl expectation and the repaired Gaussian
characteristic function `gaussianChar (realPhaseVec z.ofLp) (vacuumCov ι) α.ofLp`. -/
theorem fockPureChar_coherentState_eq_gaussianChar (z α : EuclideanSpace ℂ ι) :
    fockPureChar (coherentState z) α =
      gaussianChar (realPhaseVec z.ofLp) (vacuumCov ι) α.ofLp := by
  rw [fockPureChar_coherentState, gaussianChar, gaussianCharPhase]
  have hlin : realPhaseVec z.ofLp ⬝ᵥ (realJSymp ι *ᵥ realPhaseVec α.ofLp) =
      -2 * (⟪α, z⟫_ℂ).im := by
    rw [dotProduct, Fintype.sum_sum_type, realJSymp_def, fromBlocks_mulVec]
    simp only [Pi.neg_apply, zero_mulVec, one_mulVec, neg_mulVec, zero_add, add_zero, Sum.elim_inl,
      Sum.elim_inr, Function.comp_apply, realPhaseVec_inl, realPhaseVec_inr,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Complex.im_sum, Complex.mul_im,
      Pi.star_apply, Complex.star_def, Complex.conj_re, Complex.conj_im]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    linear_combination ((z.ofLp j).re * (α.ofLp j).im - (z.ofLp j).im * (α.ofLp j).re) * hsq
  have hquad : (realJSymp ι *ᵥ realPhaseVec α.ofLp) ⬝ᵥ
      (vacuumCov ι *ᵥ (realJSymp ι *ᵥ realPhaseVec α.ofLp)) = ‖α‖ ^ 2 := by
    have hJ : (realJSymp ι)ᵀ * realJSymp ι = 1 := by
      rw [realJSymp_transpose, neg_mul, realJSymp_mul_self, neg_neg]
    rw [vacuumCov, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul,
      dotProduct_transpose_mulVec_real, mulVec_mulVec, hJ, one_mulVec, EuclideanSpace.norm_sq_eq,
      dotProduct, Fintype.sum_sum_type, mul_add, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [realPhaseVec_inl, realPhaseVec_inr, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    linear_combination ((1 / 2 : ℝ) * ((α.ofLp j).re ^ 2 + (α.ofLp j).im ^ 2)) *
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [hlin, hquad]
  congr 1; push_cast; ring

/-- Exact match between the coherent-state generator expectation and `altGaussianChar`
(`eq:system-gaussian_multi`) on `altBosonicCov 0 0`. -/
theorem fockPureChar_coherentState_eq_altGaussianChar (z w : EuclideanSpace ℂ ι) :
    fockPureChar (coherentState z) (Complex.I • w) =
      altGaussianChar w.ofLp (doubledVec z.ofLp) (altBosonicCov 0 0) := by
  rw [fockPureChar_coherentState_eq_gaussianChar]
  have hmean : complexMean (realPhaseVec z.ofLp) = doubledVec z.ofLp := by
    rw [complexMean, show (Complex.ofReal ∘ realPhaseVec z.ofLp) =
        quadratureUnitary ι *ᵥ doubledVec z.ofLp from map_ofReal_realPhaseVec z.ofLp,
      mulVec_mulVec, conjTranspose_mul_quadratureUnitary, one_mulVec]
  have hcov : complexCov (vacuumCov ι) + (1 / 2 : ℂ) • jDiag ι = altBosonicCov 0 0 := by
    rw [vacuumCov_properties.2.2.1]
    ext (i | i) (j | j)
    · by_cases h : i = j
      · simp [altBosonicCov, jDiag_def, h]; norm_num
      · simp [altBosonicCov, jDiag_def, h]
    · by_cases h : i = j <;> simp [altBosonicCov, jDiag_def, h]
    · by_cases h : i = j <;> simp [altBosonicCov, jDiag_def, h]
    · by_cases h : i = j <;> simp [altBosonicCov, jDiag_def, h]
  rw [← hmean, ← hcov, altGaussianChar_eq_gaussianChar]
  rfl

/-- Fock-space coherent-state counterexample to the sign $-\imath\mu^\top\mathbb{J}_n\beta$ in Eq.
`(eq:gaussian_chara)`: for $|z\rangle = |1\rangle$ and $\alpha = \imath$, `fockPureChar` has
positive imaginary part $e^{-1/2}\sin 2 > 0$, opposite to `gaussianCharPaper`. -/
theorem fockPureChar_coherentState_ne_gaussianCharPaper_fin1 :
    let z : EuclideanSpace ℂ (Fin 1) := modeBasis 0
    let α : EuclideanSpace ℂ (Fin 1) := Complex.I • modeBasis 0
    fockPureChar (coherentState z) α ≠
      gaussianCharPaper (realPhaseVec z.ofLp) (vacuumCov (Fin 1)) α.ofLp := by
  intro z α heq
  have him : (⟪α, z⟫_ℂ).im = -1 := by simp [z, α]
  have hnorm : ‖α‖ ^ 2 = 1 := by simp [α, norm_smul, norm_modeBasis]
  have hz0 : z.ofLp 0 = 1 := by simp [z, modeBasis_def]
  have hα0 : α.ofLp 0 = Complex.I := by simp [α, modeBasis_def]
  have hL : fockPureChar (coherentState z) α =
      Complex.exp (((-(1 / 2 : ℝ) : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * Complex.I) := by
    rw [fockPureChar_coherentState, him, hnorm]
    congr 1; push_cast; ring
  have hlin : realPhaseVec z.ofLp ⬝ᵥ (realJSymp (Fin 1) *ᵥ realPhaseVec α.ofLp) = 2 := by
    rw [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one, realJSymp_def,
      fromBlocks_mulVec]
    simp [hz0, hα0, zero_mulVec, one_mulVec, neg_mulVec]
  have hquad : realPhaseVec α.ofLp ⬝ᵥ (vacuumCov (Fin 1) *ᵥ realPhaseVec α.ofLp) = 1 := by
    rw [vacuumCov, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, dotProduct,
      Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one]
    simp [hα0]
  have hR : gaussianCharPaper (realPhaseVec z.ofLp) (vacuumCov (Fin 1)) α.ofLp =
      Complex.exp (((-(1 / 2 : ℝ) : ℝ) : ℂ) + ((-2 : ℝ) : ℂ) * Complex.I) := by
    rw [gaussianCharPaper, gaussianCharPhasePaper, hlin, hquad]
    congr 1; push_cast; ring
  rw [hL, hR] at heq
  have him_eq := congrArg Complex.im heq
  rw [Complex.exp_add, Complex.exp_add, Complex.exp_mul_I, Complex.exp_mul_I,
    ← Complex.ofReal_exp] at him_eq
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
    Complex.cos_ofReal_im, Complex.sin_ofReal_im, Complex.sin_ofReal_re, Complex.I_im,
    Complex.I_re, zero_mul, add_zero, mul_one, mul_zero, Real.sin_neg] at him_eq
  have hsin : 0 < Real.sin 2 :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have hexp_pos : 0 < Real.exp (-(1 / 2 : ℝ)) := Real.exp_pos _
  nlinarith

/-- Vacuum characteristic overlap $\langle 0 | \mathbf{D}(\alpha) | 0 \rangle =
\exp(-\|\alpha\|^2 / 2)$ (Example 4.2), matching `gaussianChar` and
`gaussianCharComplexCorrected`. -/
theorem inner_vacuum_modeDisplacement (α : EuclideanSpace ℂ ι) :
    ⟪(vacuum : ModeFock ι), modeDisplacement α vacuum⟫_ℂ =
      Complex.exp (-(((‖α‖ ^ 2 : ℝ) : ℂ) / 2)) ∧
    Complex.exp (-(((‖α‖ ^ 2 : ℝ) : ℂ) / 2)) = gaussianChar 0 (vacuumCov ι) α.ofLp ∧
    Complex.exp (-(((‖α‖ ^ 2 : ℝ) : ℂ) / 2)) =
      gaussianCharComplexCorrected 0 (complexCov (vacuumCov ι)) α.ofLp := by
  have h1 : ⟪(vacuum : ModeFock ι), modeDisplacement α vacuum⟫_ℂ =
      Complex.exp (-(((‖α‖ ^ 2 : ℝ) : ℂ) / 2)) := by
    rw [modeDisplacement_def, weylOp_vacuum, ← expVec_zero_vec, inner_smul_right, inner_expVec,
      inner_zero_left, Complex.exp_zero, mul_one]
  have h2 : Complex.exp (-(((‖α‖ ^ 2 : ℝ) : ℂ) / 2)) = gaussianChar 0 (vacuumCov ι) α.ofLp := by
    have hz : realPhaseVec (0 : EuclideanSpace ℂ ι).ofLp = 0 := by
      ext (j | j) <;> simp
    have hcoh := fockPureChar_coherentState_eq_gaussianChar (0 : EuclideanSpace ℂ ι) α
    rw [fockPureChar, coherentState_zero, hz] at hcoh
    exact h1.symm.trans hcoh
  refine ⟨h1, h2, ?_⟩
  rw [h2, gaussianChar_eq_gaussianCharComplexCorrected,
    show complexMean (0 : ι ⊕ ι → ℝ) = 0 by
      rw [complexMean, show (Complex.ofReal ∘ (0 : ι ⊕ ι → ℝ)) = 0 by ext; simp, mulVec_zero]]

end WignerAndFockMoments

end Papers.arxiv_2205_04080
