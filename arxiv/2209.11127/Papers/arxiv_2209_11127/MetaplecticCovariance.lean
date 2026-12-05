module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Grohs, Lukas Liehr, "Phaseless
   sampling on square-root lattices", arXiv:2209.11127, https://arxiv.org/abs/2209.11127, DOI:
   https://doi.org/10.1007/s10208-024-09640-3. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Gabor.Ambiguity
public import Papers.arxiv_2209_11127.SquareRootLattice
public import TauCeti.LinearAlgebra.SymplecticGroup
public import TauCeti.MeasureTheory.Function.Lp.Dilation
public import TauCeti.MeasureTheory.Function.Lp.Multiplication

import TauCeti.LinearAlgebra.Matrix.Pivot

/-!
# Metaplectic Representation and Symplectic STFT Covariance

This module formalizes the multidimensional metaplectic representation on
$L^2(\mathbb{R}^d, \mathbb{C})$, its projective uniqueness via Schur irreducibility of the
Schrödinger–Weyl time-frequency representation, exact symplectic covariance of the symmetric
cross-ambiguity function and short-time Fourier transform (STFT), orthogonal-symplectic phase
invariance of the canonical Gaussian window, and the planar isomorphism
$\mathrm{SL}_2(\mathbb{R}) \cong \mathrm{Sp}_2(\mathbb{R})$ connecting deformed planar square-root
lattices $\alpha S(\sqrt{\mathbb{Z}})^2$ to separable ones, following Section 4 of Philipp Grohs
and Lukas Liehr, *Phaseless sampling on square-root lattices* (`arXiv:2209.11127`).

## Main declarations

* **Global phase equivalence invariance**:
  `Papers.«arxiv-2209.11127».lpPhaseEquiv_map_iff`,
  `Papers.«arxiv-2209.11127».lpPhaseEquiv_linearIsometryEquiv_iff`.
* **Symplectic phase-space geometry and
  $\mathrm{SL}_2(\mathbb{R}) \cong \mathrm{Sp}_2(\mathbb{R})$**:
  `Papers.«arxiv-2209.11127».symplecticAction`,
  `Papers.«arxiv-2209.11127».symplecticAction_fromBlocks`,
  `Papers.«arxiv-2209.11127».symplecticAction_one`,
  `Papers.«arxiv-2209.11127».symplecticAction_mul`,
  `Papers.«arxiv-2209.11127».symplecticAction_inv`,
  `Papers.«arxiv-2209.11127».symplecticForm`,
  `Papers.«arxiv-2209.11127».symplecticForm_symplecticAction`,
  `Papers.«arxiv-2209.11127».norm_sq_symplecticAction_of_mem_orthogonalGroup`,
  `Papers.«arxiv-2209.11127».sl2MulEquivSymplecticGroupOne`,
  `Papers.«arxiv-2209.11127».sl2PhaseAction`,
  `Papers.«arxiv-2209.11127».sl2PhaseAction_one`,
  `Papers.«arxiv-2209.11127».sl2PhaseAction_mul`,
  `Papers.«arxiv-2209.11127».image_sl2PhaseAction_sl2SquareRootLattice_one`.
* **Weyl displacement operators, elementary generators, and $\mathrm{Sp}(2d, \mathbb{R})$
  existence**:
  `Papers.«arxiv-2209.11127».phaseSmulLIE`, `Papers.«arxiv-2209.11127».weylOperator`,
  `Papers.«arxiv-2209.11127».weylOperator_comp`,
  `Papers.«arxiv-2209.11127».inner_weylOperator_eq_ambiguity`,
  `Papers.«arxiv-2209.11127».IsMetaplecticLift`,
  `Papers.«arxiv-2209.11127».IsMetaplecticLift.one`,
  `Papers.«arxiv-2209.11127».IsMetaplecticLift.mul`,
  `Papers.«arxiv-2209.11127».IsMetaplecticLift.symm_of_mul_eq_one`,
  `Papers.«arxiv-2209.11127».IsMetaplecticLift.smul_phase`,
  `Papers.«arxiv-2209.11127».isMetaplecticLift_fourierTransform`,
  `Papers.«arxiv-2209.11127».isMetaplecticLift_fourierTransform_symm`,
  `Papers.«arxiv-2209.11127».chirpSymmLp`, `Papers.«arxiv-2209.11127».coeFn_chirpSymmLp`,
  `Papers.«arxiv-2209.11127».isMetaplecticLift_chirpSymmLp`,
  `Papers.«arxiv-2209.11127».glScaleLp`, `Papers.«arxiv-2209.11127».coeFn_glScaleLp`,
  `Papers.«arxiv-2209.11127».isMetaplecticLift_glScaleLp`,
  `Papers.«arxiv-2209.11127».exists_isMetaplecticLift`.
* **Schur irreducibility, projective uniqueness, `metaplecticLift`, STFT covariance, and orthogonal
  Gaussian invariance**:
  `Papers.«arxiv-2209.11127».exists_phase_of_commute_timeFreqShiftLp`,
  `Papers.«arxiv-2209.11127».exists_phase_of_isMetaplecticLift`,
  `Papers.«arxiv-2209.11127».metaplecticLift`,
  `Papers.«arxiv-2209.11127».isMetaplecticLift_metaplecticLift`,
  `Papers.«arxiv-2209.11127».exists_phase_metaplecticLift_mul`,
  `Papers.«arxiv-2209.11127».IsMetaplecticLift.ambiguity_symplecticAction`,
  `Papers.«arxiv-2209.11127».IsMetaplecticLift.stft_symplecticAction`,
  `Papers.«arxiv-2209.11127».IsMetaplecticLift.norm_stft_symplecticAction`,
  `Papers.«arxiv-2209.11127».IsMetaplecticLift.norm_stft_symm`,
  `Papers.«arxiv-2209.11127».norm_stft_metaplecticLift_inv`,
  `Papers.«arxiv-2209.11127».lpPhaseEquiv_gaussianWindowLp_of_orthogonal`.
* **Non-vacuity and sharpness witnesses**:
  `Papers.«arxiv-2209.11127».not_exists_isMetaplecticLift_two_smul_one`,
  `Papers.«arxiv-2209.11127».exists_ne_isMetaplecticLift`.

## Source correspondence

In `main.tex` (Section 4, `\label{sec4}`, lines 713–815):
* Standard symplectic matrix $\mathcal{J}$, symplectic group $\mathrm{Sp}(2d, \mathbb{R})$, and
  planar identification $\mathrm{Sp}(2, \mathbb{R}) = \mathrm{SL}(2, \mathbb{R})$ (lines 715–720):
  `symplecticAction`, `symplecticForm`, `symplecticForm_symplecticAction`,
  `sl2MulEquivSymplecticGroupOne`, `sl2PhaseAction`,
  `image_sl2PhaseAction_sl2SquareRootLattice_one`.
* Metaplectic representation on $L^2(\mathbb{R}^d)$ and STFT modulus covariance
  $|V_g f(S(x, \omega))| = |V_{\hat S g}(\hat S f)(x, \omega)|$ (lines 719–723, citing Gröchenig
  Lemma 9.4.3 and Folland): `weylOperator`, `IsMetaplecticLift`, `exists_isMetaplecticLift`,
  `exists_phase_of_isMetaplecticLift`, `metaplecticLift`,
  `IsMetaplecticLift.ambiguity_symplecticAction`, `IsMetaplecticLift.stft_symplecticAction`,
  `IsMetaplecticLift.norm_stft_symplecticAction`, `IsMetaplecticLift.norm_stft_symm`,
  `norm_stft_metaplecticLift_inv`, `exists_ne_isMetaplecticLift`.
* Invariance of global phase equivalence under invertible linear / metaplectic operators
  (line 770): `lpPhaseEquiv_map_iff`, `lpPhaseEquiv_linearIsometryEquiv_iff`.
* Orthogonal symplectic invariance of the standard Gaussian window up to a unimodular phase factor
  (lines 801–811): `norm_sq_symplecticAction_of_mem_orthogonalGroup`,
  `lpPhaseEquiv_gaussianWindowLp_of_orthogonal`.

## Formalization notes

In `main.tex`, Section 4, line 721 writes
$|V_g f(S(x, \omega))| = |V_{\hat S g}(\hat S f)(x, \omega)|$ (citing Gröchenig, Lemma 9.4.3).
Under the standard covariant metaplectic intertwining law $U \rho(z) = \rho(S z) U$
(`IsMetaplecticLift S U`), unitarity gives forward covariance
$|V_{U g}(U f)(S(x, \omega))| = |V_g f(x, \omega)|$ (`IsMetaplecticLift.norm_stft_symplecticAction`)
and therefore pullback covariance
$|V_g f(S(x, \omega))| = |V_{U^{-1} g}(U^{-1} f)(x, \omega)|$
(`IsMetaplecticLift.norm_stft_symm`, `norm_stft_metaplecticLift_inv`), so the operator denoted
$\hat S$ in line 721 and `\eqref{ididid}` (line 752) is the inverse metaplectic lift $U^{-1}$
(i.e. `metaplecticLift S⁻¹`) rather than the forward lift $U$.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2209_11127

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate Real Matrix

/-! ### 1. Global Phase Equivalence Invariance -/

section GlobalPhaseInvariance

/-- Invariance of `Gabor.LpPhaseEquiv` under any injective `ℂ`-linear map. -/
theorem lpPhaseEquiv_map_iff {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {p : ℝ≥0∞}
    (T : Lp ℂ p μ →ₗ[ℂ] Lp ℂ p ν) (hT : Function.Injective T) {f h : Lp ℂ p μ} :
    Gabor.LpPhaseEquiv (T f) (T h) ↔ Gabor.LpPhaseEquiv f h := by
  simp only [Gabor.lpPhaseEquiv_iff]
  exact ⟨fun ⟨θ, hθ⟩ ↦ ⟨θ, hT (by rwa [T.map_smul])⟩,
    fun ⟨θ, hθ⟩ ↦ ⟨θ, by rw [hθ, T.map_smul]⟩⟩

/-- Invariance of `Gabor.LpPhaseEquiv` under any `ℂ`-linear isometric equivalence. -/
@[grind =]
theorem lpPhaseEquiv_linearIsometryEquiv_iff {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (U : Lp ℂ p μ ≃ₗᵢ[ℂ] Lp ℂ p ν) {f h : Lp ℂ p μ} :
    Gabor.LpPhaseEquiv (U f) (U h) ↔ Gabor.LpPhaseEquiv f h :=
  lpPhaseEquiv_map_iff U.toLinearEquiv.toLinearMap U.injective

end GlobalPhaseInvariance

/-! ### 2. Symplectic Phase-Space Geometry and `Sp(2, ℝ) ≅ SL(2, ℝ)` -/

section SymplecticGeometry

/-- Block-matrix linear action on phase space
`EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)`. -/
def symplecticAction {d : ℕ} (M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  (WithLp.toLp 2 ((M *ᵥ Sum.elim z.1.ofLp z.2.ofLp) ∘ Sum.inl),
   WithLp.toLp 2 ((M *ᵥ Sum.elim z.1.ofLp z.2.ofLp) ∘ Sum.inr))

/-- Definitional expansion of `Papers.«arxiv-2209.11127».symplecticAction`. -/
theorem symplecticAction_def {d : ℕ} (M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    symplecticAction M z =
      (WithLp.toLp 2 ((M *ᵥ Sum.elim z.1.ofLp z.2.ofLp) ∘ Sum.inl),
       WithLp.toLp 2 ((M *ᵥ Sum.elim z.1.ofLp z.2.ofLp) ∘ Sum.inr)) := rfl

/-- First (position) component of `symplecticAction M z`. -/
@[simp, grind =]
theorem symplecticAction_fst {d : ℕ} (M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    (symplecticAction M z).1 = WithLp.toLp 2 ((M *ᵥ Sum.elim z.1.ofLp z.2.ofLp) ∘ Sum.inl) := rfl

/-- Second (frequency) component of `symplecticAction M z`. -/
@[simp, grind =]
theorem symplecticAction_snd {d : ℕ} (M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    (symplecticAction M z).2 = WithLp.toLp 2 ((M *ᵥ Sum.elim z.1.ofLp z.2.ofLp) ∘ Sum.inr) := rfl

/-- Explicit formula for `symplecticAction` on a `2 × 2` block matrix
`Matrix.fromBlocks A B C D`. -/
@[simp, grind =]
theorem symplecticAction_fromBlocks {d : ℕ} (A B C D : Matrix (Fin d) (Fin d) ℝ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    symplecticAction (Matrix.fromBlocks A B C D) z =
      (WithLp.toLp 2 (A *ᵥ z.1.ofLp + B *ᵥ z.2.ofLp),
       WithLp.toLp 2 (C *ᵥ z.1.ofLp + D *ᵥ z.2.ofLp)) := by
  ext j <;> simp [symplecticAction, Matrix.fromBlocks_mulVec]

/-- The identity matrix acts trivially under `symplecticAction`. -/
@[simp, grind =]
theorem symplecticAction_one {d : ℕ} (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    symplecticAction 1 z = z := by
  ext j <;> simp [symplecticAction]

/-- Matrix multiplication corresponds to composition under `symplecticAction`. -/
theorem symplecticAction_mul {d : ℕ} (M N : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    symplecticAction (M * N) z = symplecticAction M (symplecticAction N z) := by
  have hsumN : Sum.elim ((N *ᵥ Sum.elim z.1.ofLp z.2.ofLp) ∘ Sum.inl)
      ((N *ᵥ Sum.elim z.1.ofLp z.2.ofLp) ∘ Sum.inr) = N *ᵥ Sum.elim z.1.ofLp z.2.ofLp := by
    ext i; cases i <;> rfl
  ext j <;> simp [symplecticAction, Matrix.mulVec_mulVec, hsumN]

/-- Left-inverse cancellation for `symplecticAction` on `Matrix.symplecticGroup (Fin d) ℝ`. -/
@[simp, grind =]
theorem symplecticAction_inv {d : ℕ} (S : Matrix.symplecticGroup (Fin d) ℝ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    symplecticAction
        ((S⁻¹ : Matrix.symplecticGroup (Fin d) ℝ) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
        (symplecticAction (S : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) z) = z := by
  have hinv : ((S⁻¹ : Matrix.symplecticGroup (Fin d) ℝ) :
      Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) *
      (S : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) = 1 :=
    congrArg Subtype.val (inv_mul_cancel S)
  rw [← symplecticAction_mul, hinv, symplecticAction_one]

/-- Right-inverse cancellation for `symplecticAction` on `Matrix.symplecticGroup (Fin d) ℝ`. -/
@[simp, grind =]
theorem symplecticAction_self_inv {d : ℕ} (S : Matrix.symplecticGroup (Fin d) ℝ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    symplecticAction (S : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
        (symplecticAction
          ((S⁻¹ : Matrix.symplecticGroup (Fin d) ℝ) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
          z) = z := by
  simpa using symplecticAction_inv S⁻¹ z

/-- Standard symplectic form `σ((x, ω), (x', ω')) = ⟪x', ω⟫_ℝ - ⟪x, ω'⟫_ℝ`. -/
def symplecticForm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z w : E × E) : ℝ :=
  ⟪w.1, z.2⟫_ℝ - ⟪z.1, w.2⟫_ℝ

/-- Definitional expansion of `Papers.«arxiv-2209.11127».symplecticForm`. -/
theorem symplecticForm_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z w : E × E) :
    symplecticForm z w = ⟪w.1, z.2⟫_ℝ - ⟪z.1, w.2⟫_ℝ := rfl

/-- Evaluation of `Papers.«arxiv-2209.11127».symplecticForm`. -/
@[simp, grind =]
theorem symplecticForm_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z w : E × E) :
    symplecticForm z w = ⟪w.1, z.2⟫_ℝ - ⟪z.1, w.2⟫_ℝ := rfl

private lemma inner_euclideanSpace_eq_dotProduct {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, y⟫_ℝ = x.ofLp ⬝ᵥ y.ofLp := by
  rw [PiLp.inner_apply]; simp [dotProduct, mul_comm]

private lemma sumElim_dotProduct_sumElim {d : ℕ} (u₁ u₂ v₁ v₂ : Fin d → ℝ) :
    Sum.elim u₁ u₂ ⬝ᵥ Sum.elim v₁ v₂ = u₁ ⬝ᵥ v₁ + u₂ ⬝ᵥ v₂ := by
  simp [dotProduct, Fintype.sum_sum_type]

private lemma symplecticForm_eq_dotProduct_J {d : ℕ}
    (z w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    symplecticForm z w =
      Sum.elim z.1.ofLp z.2.ofLp ⬝ᵥ (Matrix.J (Fin d) ℝ *ᵥ Sum.elim w.1.ofLp w.2.ofLp) := by
  rw [symplecticForm_apply, inner_euclideanSpace_eq_dotProduct, inner_euclideanSpace_eq_dotProduct,
    Matrix.J, Matrix.fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec, zero_add, add_zero,
    sumElim_dotProduct_sumElim, dotProduct_neg, Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [dotProduct_comm w.1.ofLp z.2.ofLp]; ring

/-- Symplectic matrices preserve the canonical symplectic form `symplecticForm`. -/
theorem symplecticForm_symplecticAction {d : ℕ} {S : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}
    (hS : S ∈ Matrix.symplecticGroup (Fin d) ℝ)
    (z w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    symplecticForm (symplecticAction S z) (symplecticAction S w) = symplecticForm z w := by
  let uz := Sum.elim z.1.ofLp z.2.ofLp; let uw := Sum.elim w.1.ofLp w.2.ofLp
  have hsum_z : Sum.elim (symplecticAction S z).1.ofLp (symplecticAction S z).2.ofLp = S *ᵥ uz := by
    ext i; cases i <;> rfl
  have hsum_w : Sum.elim (symplecticAction S w).1.ofLp (symplecticAction S w).2.ofLp = S *ᵥ uw := by
    ext i; cases i <;> rfl
  have hSu : S *ᵥ uz = uz ᵥ* Sᵀ := by simpa using (Matrix.mulVec_transpose Sᵀ uz)
  rw [symplecticForm_eq_dotProduct_J, symplecticForm_eq_dotProduct_J, hsum_z, hsum_w, hSu,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    SymplecticGroup.mem_iff'.mp hS]

/-- Orthogonal `2d × 2d` matrices preserve the Euclidean phase-space norm squared `‖x‖² + ‖ω‖²`. -/
theorem norm_sq_symplecticAction_of_mem_orthogonalGroup {d : ℕ}
    {S : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}
    (hO : S ∈ Matrix.orthogonalGroup (Fin d ⊕ Fin d) ℝ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    ‖(symplecticAction S z).1‖ ^ 2 + ‖(symplecticAction S z).2‖ ^ 2 =
      ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by
  have hnorm_eq : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = Sum.elim p.1.ofLp p.2.ofLp ⬝ᵥ Sum.elim p.1.ofLp p.2.ofLp := fun p ↦ by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_euclideanSpace_eq_dotProduct, inner_euclideanSpace_eq_dotProduct,
      sumElim_dotProduct_sumElim]
  let uz := Sum.elim z.1.ofLp z.2.ofLp
  have hsum : Sum.elim (symplecticAction S z).1.ofLp (symplecticAction S z).2.ofLp = S *ᵥ uz := by
    ext i; cases i <;> rfl
  have hSu : (S *ᵥ uz) ⬝ᵥ (S *ᵥ uz) = (uz ᵥ* Sᵀ) ⬝ᵥ (S *ᵥ uz) := by
    rw [show S *ᵥ uz = uz ᵥ* Sᵀ by simpa using (Matrix.mulVec_transpose Sᵀ uz)]
  have hSTS : Sᵀ * S = 1 := by
    have hu := Matrix.mem_unitaryGroup_iff'.mp hO
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hu
  rw [hnorm_eq, hnorm_eq, hsum, hSu, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hSTS,
    Matrix.one_mulVec]

/-- Every `SL(2, ℝ)` matrix reindexed along `finSumFinEquiv` belongs to
`Matrix.symplecticGroup (Fin 1) ℝ`. -/
theorem sl2_submatrix_mem_symplecticGroup (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    (A : Matrix (Fin 2) (Fin 2) ℝ).submatrix finSumFinEquiv finSumFinEquiv ∈
      Matrix.symplecticGroup (Fin 1) ℝ := by
  have hc0 : Fin.castAdd 1 (0 : Fin 1) = 0 := rfl
  have hn0 : Fin.natAdd 1 (0 : Fin 1) = 1 := rfl
  have hz : (⟨0, Nat.zero_lt_one⟩ : Fin 1) = 0 := rfl
  rw [SymplecticGroup.mem_iff']
  ext i j
  rcases i with i | i <;> fin_cases i <;> rcases j with j | j <;> fin_cases j <;>
    simp only [hz, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one, Matrix.transpose_apply,
      Matrix.submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, hc0, hn0,
      Matrix.J, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply_eq]
  · ring
  · linarith [Matrix.det_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ), A.prop]
  · linarith [Matrix.det_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ), A.prop]
  · ring

/-- Canonical multiplicative isomorphism `SL(2, ℝ) ≃* Sp(2, ℝ)`. -/
def sl2MulEquivSymplecticGroupOne :
    Matrix.SpecialLinearGroup (Fin 2) ℝ ≃* Matrix.symplecticGroup (Fin 1) ℝ where
  toFun A := ⟨(A : Matrix (Fin 2) (Fin 2) ℝ).submatrix finSumFinEquiv finSumFinEquiv,
    sl2_submatrix_mem_symplecticGroup A⟩
  invFun S :=
    let e : Fin 1 ⊕ Fin 1 ≃ Fin 2 := finSumFinEquiv
    ⟨(S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ).submatrix e.symm e.symm, by
      rw [Matrix.det_submatrix_equiv_self, SymplecticGroup.det_eq_one S.prop]⟩
  left_inv A := Subtype.ext (by ext i j; simp)
  right_inv S := Subtype.ext (by ext i j; simp)
  map_mul' A B := Subtype.ext (by
    let e : Fin 1 ⊕ Fin 1 ≃ Fin 2 := finSumFinEquiv
    change ((A * B : Matrix.SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).submatrix
        e e =
      (A : Matrix (Fin 2) (Fin 2) ℝ).submatrix e e *
        (B : Matrix (Fin 2) (Fin 2) ℝ).submatrix e e
    rw [Matrix.SpecialLinearGroup.coe_mul]
    exact Matrix.submatrix_mul _ _ e e e e.bijective)

/-- Coerced matrix form of `sl2MulEquivSymplecticGroupOne`. -/
theorem coe_sl2MulEquivSymplecticGroupOne (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    (sl2MulEquivSymplecticGroupOne A : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) =
      (A : Matrix (Fin 2) (Fin 2) ℝ).submatrix
        (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2) (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2) := rfl

/-- Block-matrix expansion of `sl2MulEquivSymplecticGroupOne A`. -/
theorem coe_sl2MulEquivSymplecticGroupOne_eq_fromBlocks (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    (sl2MulEquivSymplecticGroupOne A : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) =
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ A 0 0) (Matrix.of fun _ _ ↦ A 0 1)
        (Matrix.of fun _ _ ↦ A 1 0) (Matrix.of fun _ _ ↦ A 1 1) := by
  ext i j
  rcases i with i | i <;> fin_cases i <;> rcases j with j | j <;> fin_cases j <;>
    (simp [coe_sl2MulEquivSymplecticGroupOne]; rfl)

/-- Planar `SL(2, ℝ)` phase-space action `(x, ω) ↦ (a x + b ω, c x + d ω)`. -/
def sl2PhaseAction (S : Matrix.SpecialLinearGroup (Fin 2) ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (S 0 0 * z.1 + S 0 1 * z.2, S 1 0 * z.1 + S 1 1 * z.2)

/-- Definitional expansion of `Papers.«arxiv-2209.11127».sl2PhaseAction`. -/
theorem sl2PhaseAction_def (S : Matrix.SpecialLinearGroup (Fin 2) ℝ) (z : ℝ × ℝ) :
    sl2PhaseAction S z = (S 0 0 * z.1 + S 0 1 * z.2, S 1 0 * z.1 + S 1 1 * z.2) := rfl

/-- First coordinate of `sl2PhaseAction S z`. -/
@[simp, grind =]
theorem sl2PhaseAction_fst (S : Matrix.SpecialLinearGroup (Fin 2) ℝ) (z : ℝ × ℝ) :
    (sl2PhaseAction S z).1 = S 0 0 * z.1 + S 0 1 * z.2 := rfl

/-- Second coordinate of `sl2PhaseAction S z`. -/
@[simp, grind =]
theorem sl2PhaseAction_snd (S : Matrix.SpecialLinearGroup (Fin 2) ℝ) (z : ℝ × ℝ) :
    (sl2PhaseAction S z).2 = S 1 0 * z.1 + S 1 1 * z.2 := rfl

/-- The identity in `SL(2, ℝ)` acts trivially under `sl2PhaseAction`. -/
@[simp, grind =]
theorem sl2PhaseAction_one (z : ℝ × ℝ) : sl2PhaseAction 1 z = z := by
  have h00 : (1 : Matrix.SpecialLinearGroup (Fin 2) ℝ) 0 0 = 1 := rfl
  have h01 : (1 : Matrix.SpecialLinearGroup (Fin 2) ℝ) 0 1 = 0 := rfl
  have h10 : (1 : Matrix.SpecialLinearGroup (Fin 2) ℝ) 1 0 = 0 := rfl
  have h11 : (1 : Matrix.SpecialLinearGroup (Fin 2) ℝ) 1 1 = 1 := rfl
  ext <;> simp [sl2PhaseAction_def, h00, h01, h10, h11]

/-- Multiplicativity of `sl2PhaseAction` under `SL(2, ℝ)` matrix multiplication. -/
theorem sl2PhaseAction_mul (S T : Matrix.SpecialLinearGroup (Fin 2) ℝ) (z : ℝ × ℝ) :
    sl2PhaseAction (S * T) z = sl2PhaseAction S (sl2PhaseAction T z) := by
  have hm (i j : Fin 2) : (S * T) i j = S i 0 * T 0 j + S i 1 * T 1 j := by
    change ((S : Matrix (Fin 2) (Fin 2) ℝ) * (T : Matrix (Fin 2) (Fin 2) ℝ)) i j = _
    rw [Matrix.mul_apply, Fin.sum_univ_two]
  ext <;> simp only [sl2PhaseAction_fst, sl2PhaseAction_snd, hm] <;> ring

/-- Left-inverse cancellation for `sl2PhaseAction`. -/
@[simp, grind =]
theorem sl2PhaseAction_inv (S : Matrix.SpecialLinearGroup (Fin 2) ℝ) (z : ℝ × ℝ) :
    sl2PhaseAction S⁻¹ (sl2PhaseAction S z) = z := by
  rw [← sl2PhaseAction_mul, inv_mul_cancel, sl2PhaseAction_one]

/-- Right-inverse cancellation for `sl2PhaseAction`. -/
@[simp, grind =]
theorem sl2PhaseAction_self_inv (S : Matrix.SpecialLinearGroup (Fin 2) ℝ) (z : ℝ × ℝ) :
    sl2PhaseAction S (sl2PhaseAction S⁻¹ z) = z := by
  rw [← sl2PhaseAction_mul, mul_inv_cancel, sl2PhaseAction_one]

/-- Compatibility between `symplecticAction` of `sl2MulEquivSymplecticGroupOne S` on
`EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)` and `sl2PhaseAction S` on `ℝ × ℝ`. -/
theorem symplecticAction_sl2MulEquivSymplecticGroupOne
    (S : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    symplecticAction
        (sl2MulEquivSymplecticGroupOne S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) z =
      (WithLp.toLp 2 (fun _ ↦ (sl2PhaseAction S (z.1.ofLp 0, z.2.ofLp 0)).1),
       WithLp.toLp 2 (fun _ ↦ (sl2PhaseAction S (z.1.ofLp 0, z.2.ofLp 0)).2)) := by
  rw [coe_sl2MulEquivSymplecticGroupOne_eq_fromBlocks, symplecticAction_fromBlocks]
  ext j <;> fin_cases j <;>
    simp [Matrix.mulVec, dotProduct, sl2PhaseAction_def]

/-- `sl2PhaseAction S` maps the separable planar square-root lattice `sl2SquareRootLattice α 1`
onto the deformed square-root lattice `sl2SquareRootLattice α S`. -/
theorem image_sl2PhaseAction_sl2SquareRootLattice_one (α : ℝ)
    (S : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    sl2PhaseAction S '' sl2SquareRootLattice α 1 = sl2SquareRootLattice α S := by
  ext ⟨x, ω⟩
  simp only [Set.mem_image, sl2SquareRootLattice_one, Set.mem_prod,
    mem_sl2SquareRootLattice_iff, Prod.exists, sl2PhaseAction_def, Prod.mk.injEq]
  constructor
  · rintro ⟨_, _, ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩, rfl, rfl⟩
    exact ⟨u, hu, v, hv, by ring, by ring⟩
  · rintro ⟨u, hu, v, hv, rfl, rfl⟩
    exact ⟨α * u, α * v, ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩, by ring, by ring⟩

end SymplecticGeometry

/-! ### 3. Weyl Displacement Operators, Elementary Generators, and `Sp(2d, ℝ)` Existence -/

section WeylAndMetaplectic

/-- Unitary scalar multiplication by a unimodular complex phase `c` (`‖c‖ = 1`). -/
def phaseSmulLIE {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (c : ℂ) (hc : ‖c‖ = 1) :
    V ≃ₗᵢ[ℂ] V :=
  { LinearEquiv.smulOfNeZero ℂ V c (by intro h0; rw [h0, norm_zero] at hc; norm_num at hc) with
    norm_map' v := by rw [LinearEquiv.smulOfNeZero_apply, norm_smul, hc, one_mul] }

/-- Definitional expansion of `Papers.«arxiv-2209.11127».phaseSmulLIE`. -/
theorem phaseSmulLIE_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (c : ℂ)
    (hc : ‖c‖ = 1) (v : V) :
    phaseSmulLIE c hc v = c • v := rfl

/-- Evaluation of `Papers.«arxiv-2209.11127».phaseSmulLIE`. -/
@[simp, grind =]
theorem phaseSmulLIE_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (c : ℂ)
    (hc : ‖c‖ = 1) (v : V) :
    phaseSmulLIE c hc v = c • v := rfl

/-- Symmetric Weyl time-frequency displacement operator
`ρ(x, ω) = exp (-π i ⟪x, ω⟫_ℝ) • Gabor.Euclidean.timeFreqShiftLp x ω` on `L²(E, ℂ)`. -/
def weylOperator {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (x ω : E) :
    Lp ℂ 2 (volume : Measure E) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure E) :=
  (Gabor.Euclidean.timeFreqShiftLp x ω).trans
    (phaseSmulLIE (Complex.exp (-Real.pi * Complex.I * (⟪x, ω⟫_ℝ : ℂ))) (by
      rw [show -Real.pi * Complex.I * (⟪x, ω⟫_ℝ : ℂ) =
        ((-Real.pi * ⟪x, ω⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _))

/-- Definitional characterization of `Papers.«arxiv-2209.11127».weylOperator`. -/
theorem weylOperator_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (x ω : E)
    (f : Lp ℂ 2 (volume : Measure E)) :
    weylOperator x ω f =
      Complex.exp (-Real.pi * Complex.I * (⟪x, ω⟫_ℝ : ℂ)) •
        Gabor.Euclidean.timeFreqShiftLp x ω f := rfl

/-- Evaluation of `Papers.«arxiv-2209.11127».weylOperator`. -/
@[simp, grind =]
theorem weylOperator_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (x ω : E)
    (f : Lp ℂ 2 (volume : Measure E)) :
    weylOperator x ω f =
      Complex.exp (-Real.pi * Complex.I * (⟪x, ω⟫_ℝ : ℂ)) •
        Gabor.Euclidean.timeFreqShiftLp x ω f := rfl

/-- The Weyl displacement operator at `(0, 0)` is the identity isometric equivalence on
`L²(E, ℂ)`. -/
@[simp, grind =]
theorem weylOperator_zero_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    weylOperator (0 : E) 0 = LinearIsometryEquiv.refl ℂ (Lp ℂ 2 (volume : Measure E)) := by
  ext f : 1
  simp [weylOperator_apply]

/-- Symplectic projective Weyl composition law
`ρ(x₁, ω₁) (ρ(x₂, ω₂) f) = exp (π i σ((x₁, ω₁), (x₂, ω₂))) • ρ(x₁ + x₂, ω₁ + ω₂) f`. -/
theorem weylOperator_comp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (x₁ ω₁ x₂ ω₂ : E)
    (f : Lp ℂ 2 (volume : Measure E)) :
    weylOperator x₁ ω₁ (weylOperator x₂ ω₂ f) =
      Complex.exp (Real.pi * Complex.I * ((symplecticForm (x₁, ω₁) (x₂, ω₂) : ℝ) : ℂ)) •
        weylOperator (x₁ + x₂) (ω₁ + ω₂) f := by
  rw [weylOperator_apply, weylOperator_apply, (Gabor.Euclidean.timeFreqShiftLp x₁ ω₁).map_smul,
    Gabor.Euclidean.timeFreqShiftLp_comp, weylOperator_apply, smul_smul, smul_smul, smul_smul,
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  rw [symplecticForm_apply, inner_add_left, inner_add_right, inner_add_right]
  push_cast; ring

/-- The `L²` inner product against `weylOperator x ω g` is the symmetric cross-ambiguity function
`Gabor.Euclidean.ambiguity g f x ω` with zero extra phase factor. -/
theorem inner_weylOperator_eq_ambiguity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (g f : Lp ℂ 2 (volume : Measure E)) (x ω : E) :
    ⟪weylOperator x ω g, f⟫_ℂ = Gabor.Euclidean.ambiguity g f x ω := by
  rw [weylOperator_apply, inner_smul_left, ← Gabor.Euclidean.stft_apply,
    Gabor.Euclidean.ambiguity_apply]
  congr 1
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]; ring

/-- Metaplectic intertwining predicate: a unitary operator `U` on
`L²(EuclideanSpace ℝ (Fin d), ℂ)` lifts `S` when
`U (weylOperator z.1 z.2 f) = weylOperator (S z).1 (S z).2 (U f)` for all `z` and `f`. -/
def IsMetaplecticLift {d : ℕ} (S : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (U : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) : Prop :=
  ∀ (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
    U (weylOperator z.1 z.2 f) =
      weylOperator (symplecticAction S z).1 (symplecticAction S z).2 (U f)

/-- Definitional expansion of `Papers.«arxiv-2209.11127».IsMetaplecticLift`. -/
theorem isMetaplecticLift_def {d : ℕ} (S : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (U : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    IsMetaplecticLift S U ↔
      ∀ (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
        (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
        U (weylOperator z.1 z.2 f) =
          weylOperator (symplecticAction S z).1 (symplecticAction S z).2 (U f) := Iff.rfl

/-- Characterization of `Papers.«arxiv-2209.11127».IsMetaplecticLift`. -/
@[simp, grind =]
theorem isMetaplecticLift_iff {d : ℕ} {S : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}
    {U : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} :
    IsMetaplecticLift S U ↔
      ∀ (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
        (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
        U (weylOperator z.1 z.2 f) =
          weylOperator (symplecticAction S z).1 (symplecticAction S z).2 (U f) := Iff.rfl

/-- `LinearIsometryEquiv.refl` is a metaplectic lift of the identity matrix `1`. -/
theorem IsMetaplecticLift.one (d : ℕ) :
    IsMetaplecticLift (1 : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
      (LinearIsometryEquiv.refl ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))) := by
  intro z f; simp

/-- Composition of metaplectic lifts corresponds to matrix multiplication. -/
theorem IsMetaplecticLift.mul {d : ℕ} {S₁ S₂ : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}
    {U₁ U₂ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (h₁ : IsMetaplecticLift S₁ U₁) (h₂ : IsMetaplecticLift S₂ U₂) :
    IsMetaplecticLift (S₁ * S₂) (U₂.trans U₁) := fun z f ↦ by
  simp only [LinearIsometryEquiv.trans_apply]
  rw [h₂ z f, h₁ (symplecticAction S₂ z) (U₂ f), ← symplecticAction_mul]

/-- If `S * S' = 1`, the inverse operator `U.symm` lifts `S'`. -/
theorem IsMetaplecticLift.symm_of_mul_eq_one {d : ℕ}
    {S S' : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ} (hSS' : S * S' = 1)
    {U : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hU : IsMetaplecticLift S U) :
    IsMetaplecticLift S' U.symm := fun z f ↦ U.injective (by
  rw [LinearIsometryEquiv.apply_symm_apply, hU (symplecticAction S' z) (U.symm f),
    ← symplecticAction_mul, hSS', symplecticAction_one, LinearIsometryEquiv.apply_symm_apply])

/-- Scaling a metaplectic lift by a unimodular complex phase yields another lift of `S`. -/
theorem IsMetaplecticLift.smul_phase {d : ℕ} {S : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}
    {U : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hU : IsMetaplecticLift S U) (c : ℂ) (hc : ‖c‖ = 1) :
    IsMetaplecticLift S (U.trans (phaseSmulLIE c hc)) := fun z f ↦ by
  simp only [LinearIsometryEquiv.trans_apply, phaseSmulLIE_apply]
  rw [hU z f, (weylOperator _ _).map_smul]

private lemma neg_J_eq_fromBlocks (d : ℕ) :
    -Matrix.J (Fin d) ℝ = Matrix.fromBlocks 0 1 (-1) 0 := by
  ext i j; cases i <;> cases j <;> simp [Matrix.J]

/-- The unitary Plancherel Fourier transform `Lp.fourierTransformₗᵢ` is a metaplectic lift of
`-Matrix.J (Fin d) ℝ` sending `(x, ω) ↦ (ω, -x)`. -/
theorem isMetaplecticLift_fourierTransform (d : ℕ) :
    IsMetaplecticLift (-Matrix.J (Fin d) ℝ)
      (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ) := fun z f ↦ by
  have hact : symplecticAction (-Matrix.J (Fin d) ℝ) z = (z.2, -z.1) := by
    rw [neg_J_eq_fromBlocks, symplecticAction_fromBlocks]
    ext j <;> simp [Matrix.neg_mulVec]
  rw [hact, weylOperator_apply, (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).map_smul,
    Gabor.Euclidean.fourierTransform_timeFreqShiftLp, weylOperator_apply, smul_smul,
    ← Complex.exp_add]
  congr 2
  rw [inner_neg_right, real_inner_comm z.2 z.1]
  push_cast; ring

/-- The inverse Plancherel Fourier transform lifts `Matrix.J (Fin d) ℝ`. -/
theorem isMetaplecticLift_fourierTransform_symm (d : ℕ) :
    IsMetaplecticLift (Matrix.J (Fin d) ℝ)
      (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).symm :=
  (isMetaplecticLift_fourierTransform d).symm_of_mul_eq_one
    (by rw [Matrix.neg_mul, Matrix.J_squared, neg_neg])

private lemma continuous_chirpSymmSymbol {d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ) :
    Continuous fun t : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (Real.pi * Complex.I * ((t.ofLp ⬝ᵥ (C *ᵥ t.ofLp) : ℝ) : ℂ)) := by
  let Llin : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap.comp
      ((Matrix.toLin' C).comp (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap)
  have hquad : ∀ t : EuclideanSpace ℝ (Fin d), t.ofLp ⬝ᵥ (C *ᵥ t.ofLp) = ⟪t, Llin t⟫_ℝ :=
    fun t ↦ (inner_euclideanSpace_eq_dotProduct t (Llin t)).symm
  simp_rw [hquad]
  exact Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp (continuous_id.inner Llin.continuous_of_finiteDimensional)))

private lemma norm_chirpSymmSymbol {d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ)
    (t : EuclideanSpace ℝ (Fin d)) :
    ‖Complex.exp (Real.pi * Complex.I * ((t.ofLp ⬝ᵥ (C *ᵥ t.ofLp) : ℝ) : ℂ))‖ = 1 := by
  rw [show (Real.pi : ℂ) * Complex.I * ((t.ofLp ⬝ᵥ (C *ᵥ t.ofLp) : ℝ) : ℂ) =
    ((Real.pi * (t.ofLp ⬝ᵥ (C *ᵥ t.ofLp)) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Unimodular `L^∞` quadratic chirp symbol `t ↦ exp (π i (t ⬝ᵥ C *ᵥ t))`. -/
def chirpSymmSymbolLp {d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ) :
    Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (show MemLp (fun t : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (Real.pi * Complex.I * ((t.ofLp ⬝ᵥ (C *ᵥ t.ofLp) : ℝ) : ℂ))) ∞ volume by
    exact memLp_top_of_bound (continuous_chirpSymmSymbol C).aestronglyMeasurable 1
      (.of_forall fun t ↦ (norm_chirpSymmSymbol C t).le)).toLp _

/-- Almost-everywhere evaluation of `chirpSymmSymbolLp`. -/
theorem coeFn_chirpSymmSymbolLp {d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ) :
    (⇑(chirpSymmSymbolLp C) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun t ↦ Complex.exp (Real.pi * Complex.I * ((t.ofLp ⬝ᵥ (C *ᵥ t.ofLp) : ℝ) : ℂ)) :=
  MemLp.coeFn_toLp _

/-- Opposite quadratic chirp multiplication operators cancel to the identity on `L²`. -/
theorem chirpSymmSymbol_comp_cancel {d : ℕ} (C₁ C₂ : Matrix (Fin d) (Fin d) ℝ)
    (h : C₁ + C₂ = 0) :
    Lp.multiplicationOperator (E := ℂ) (chirpSymmSymbolLp C₁) ∘L
      Lp.multiplicationOperator (E := ℂ) (chirpSymmSymbolLp C₂) =
      ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
  rw [Lp.multiplicationOperator_comp_multiplicationOperator]
  have hm : (⇑(chirpSymmSymbolLp C₁ * chirpSymmSymbolLp C₂) :
      EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] fun _ ↦ (1 : ℂ) := by
    filter_upwards [Lp.coeFn_mul (chirpSymmSymbolLp C₁) (chirpSymmSymbolLp C₂),
      coeFn_chirpSymmSymbolLp C₁, coeFn_chirpSymmSymbolLp C₂] with t hmul h1 h2
    rw [hmul, Pi.mul_apply, h1, h2, ← Complex.exp_add]
    have hdot : t.ofLp ⬝ᵥ (C₁ *ᵥ t.ofLp) + t.ofLp ⬝ᵥ (C₂ *ᵥ t.ofLp) = 0 := by
      rw [← dotProduct_add, ← Matrix.add_mulVec, h, Matrix.zero_mulVec, dotProduct_zero]
    rw [← mul_add, ← Complex.ofReal_add, hdot, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [Lp.multiplicationOperator_of_ae_eq_const hm, one_smul]

/-- Unitary multidimensional quadratic chirp operator `f(t) ↦ exp (π i (t ⬝ᵥ C *ᵥ t)) * f(t)`. -/
def chirpSymmLp {d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  LinearIsometryEquiv.ofLinearIsometry
    { toLinearMap := (Lp.multiplicationOperator (E := ℂ) (chirpSymmSymbolLp C)).toLinearMap
      norm_map' := Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one
        ((coeFn_chirpSymmSymbolLp C).mono fun t ht ↦ by rw [ht, norm_chirpSymmSymbol]) }
    (Lp.multiplicationOperator (E := ℂ) (chirpSymmSymbolLp (-C))).toLinearMap
    (LinearMap.ext fun f ↦ by simpa using congrFun (congrArg DFunLike.coe
      (chirpSymmSymbol_comp_cancel C (-C) (add_neg_cancel C))) f)
    (LinearMap.ext fun f ↦ by simpa using congrFun (congrArg DFunLike.coe
      (chirpSymmSymbol_comp_cancel (-C) C (neg_add_cancel C))) f)

/-- Definitional action of `Papers.«arxiv-2209.11127».chirpSymmLp` via
`Lp.multiplicationOperator`. -/
theorem chirpSymmLp_def {d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    chirpSymmLp C f = Lp.multiplicationOperator (chirpSymmSymbolLp C) f := rfl

/-- Almost-everywhere evaluation of `Papers.«arxiv-2209.11127».chirpSymmLp`. -/
theorem coeFn_chirpSymmLp {d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (⇑(chirpSymmLp C f) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun t ↦ Complex.exp (Real.pi * Complex.I * ((t.ofLp ⬝ᵥ (C *ᵥ t.ofLp) : ℝ) : ℂ)) *
        (f : EuclideanSpace ℝ (Fin d) → ℂ) t := by
  rw [chirpSymmLp_def]
  filter_upwards [Lp.multiplicationOperator_ae (chirpSymmSymbolLp C) f,
    coeFn_chirpSymmSymbolLp C] with t ht hu
  simpa only [smul_eq_mul, hu] using ht

/-- Symmetric `C` makes `chirpSymmLp C` a metaplectic lift of `Matrix.fromBlocks 1 0 C 1`. -/
theorem isMetaplecticLift_chirpSymmLp {d : ℕ} {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.IsSymm) :
    IsMetaplecticLift (Matrix.fromBlocks 1 0 C 1) (chirpSymmLp C) := fun z f ↦ by
  have hact : symplecticAction (Matrix.fromBlocks 1 0 C 1) z =
      (z.1, WithLp.toLp 2 (C *ᵥ z.1.ofLp) + z.2) := by
    rw [symplecticAction_fromBlocks]; ext j <;> simp
  rw [hact]; apply Lp.ext
  have hqmp := (measurePreserving_sub_right
    (volume : Measure (EuclideanSpace ℝ (Fin d))) z.1).quasiMeasurePreserving
  filter_upwards [coeFn_chirpSymmLp C (weylOperator z.1 z.2 f),
    Lp.coeFn_smul (Complex.exp (-Real.pi * Complex.I * (⟪z.1, z.2⟫_ℝ : ℂ)))
      (Gabor.Euclidean.timeFreqShiftLp z.1 z.2 f),
    Gabor.Euclidean.coeFn_timeFreqShiftLp z.1 z.2 f,
    Lp.coeFn_smul (Complex.exp (-Real.pi * Complex.I *
        (⟪z.1, WithLp.toLp 2 (C *ᵥ z.1.ofLp) + z.2⟫_ℝ : ℂ)))
      (Gabor.Euclidean.timeFreqShiftLp z.1 (WithLp.toLp 2 (C *ᵥ z.1.ofLp) + z.2) (chirpSymmLp C f)),
    Gabor.Euclidean.coeFn_timeFreqShiftLp z.1 (WithLp.toLp 2 (C *ᵥ z.1.ofLp) + z.2)
      (chirpSymmLp C f),
    hqmp.ae_eq_comp (coeFn_chirpSymmLp C f)] with t h1 h2 h3 h4 h5 h6
  simp only [weylOperator_apply, Pi.smul_apply, smul_eq_mul,
    Gabor.Euclidean.timeFreqShiftFun_apply, Function.comp_apply] at h1 h2 h3 h4 h5 h6 ⊢
  rw [h1, h2, h3, h4, h5, h6]
  have hsym : z.1.ofLp ⬝ᵥ (C *ᵥ t.ofLp) = t.ofLp ⬝ᵥ (C *ᵥ z.1.ofLp) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hC.eq, dotProduct_comm]
  have hquad : (t - z.1).ofLp ⬝ᵥ (C *ᵥ (t - z.1).ofLp) =
      t.ofLp ⬝ᵥ (C *ᵥ t.ofLp) - 2 * (t.ofLp ⬝ᵥ (C *ᵥ z.1.ofLp)) + z.1.ofLp ⬝ᵥ (C *ᵥ z.1.ofLp) := by
    simp only [WithLp.ofLp_sub, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, hsym]; ring
  simp only [inner_euclideanSpace_eq_dotProduct, WithLp.ofLp_add, dotProduct_add]
  rw [hquad]; simp only [← mul_assoc, ← Complex.exp_add]
  congr 1; congr 1; push_cast; ring

/-- Continuous linear automorphism of `EuclideanSpace ℝ (Fin d)` induced by
`L : Matrix.GeneralLinearGroup (Fin d) ℝ`. -/
def glEuclideanCLE {d : ℕ} (L : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ WithLp.toLp 2 ((L : Matrix (Fin d) (Fin d) ℝ) *ᵥ x.ofLp)
      invFun := fun y ↦ WithLp.toLp 2 (((L⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ) :
        Matrix (Fin d) (Fin d) ℝ) *ᵥ y.ofLp)
      map_add' := fun x y ↦ by ext j; simp [Matrix.mulVec_add]
      map_smul' := fun r x ↦ by ext j; simp [Matrix.mulVec_smul]
      left_inv := fun x ↦ by
        have hmul : ((L⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) *
            (L : Matrix (Fin d) (Fin d) ℝ) = 1 := by exact_mod_cast L.inv_mul
        ext j
        exact congrFun (by dsimp only; rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]) j
      right_inv := fun y ↦ by
        have hmul : (L : Matrix (Fin d) (Fin d) ℝ) *
            ((L⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) = 1 := by
          exact_mod_cast L.mul_inv
        ext j
        exact congrFun (by dsimp only; rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]) j }

/-- Definitional action of `Papers.«arxiv-2209.11127».glEuclideanCLE`. -/
theorem glEuclideanCLE_def {d : ℕ} (L : Matrix.GeneralLinearGroup (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    glEuclideanCLE L x = WithLp.toLp 2 ((L : Matrix (Fin d) (Fin d) ℝ) *ᵥ x.ofLp) := rfl

/-- Evaluation of `Papers.«arxiv-2209.11127».glEuclideanCLE`. -/
@[simp, grind =]
theorem glEuclideanCLE_apply {d : ℕ} (L : Matrix.GeneralLinearGroup (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    glEuclideanCLE L x = WithLp.toLp 2 ((L : Matrix (Fin d) (Fin d) ℝ) *ᵥ x.ofLp) := rfl

/-- Linear-map determinant of `glEuclideanCLE L` equals `(L : Matrix (Fin d) (Fin d) ℝ).det`. -/
theorem det_glEuclideanCLE {d : ℕ} (L : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    LinearMap.det (glEuclideanCLE L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      (L : Matrix (Fin d) (Fin d) ℝ).det := by
  let e : (Fin d → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) := (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm
  have hconj : (glEuclideanCLE L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      e.conj (Matrix.toLin' (L : Matrix (Fin d) (Fin d) ℝ)) := by ext x j; simp [e, glEuclideanCLE]
  rw [hconj, LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj, LinearMap.det_toLin']

/-- Unitary `GL(d, ℝ)` scaling operator `D_L` sending `f(t)` to `|det L|^{1/2} * f(L t)`. -/
def glScaleLp {d : ℕ} (L : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  let e := glEuclideanCLE L
  have hdet : LinearMap.det (e : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ≠ 0 :=
    (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero
  have hdet_symm : LinearMap.det (e.symm :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ≠ 0 :=
    (LinearEquiv.isUnit_det' e.symm.toLinearEquiv).ne_zero
  let P : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    Lp.compEquivOfMapLeSmul ℂ e.continuous.measurable ENNReal.ofReal_ne_top
      (Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet).le
      e.symm.continuous.measurable ENNReal.ofReal_ne_top
      (Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet_symm).le
      e.symm_apply_apply e.apply_symm_apply
  have hpos : 0 < |(L : Matrix (Fin d) (Fin d) ℝ).det| := abs_pos.mpr (det_glEuclideanCLE L ▸ hdet)
  have hc_ne : (((Real.sqrt |(L : Matrix (Fin d) (Fin d) ℝ).det|) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
  { P.toLinearEquiv.trans (LinearEquiv.smulOfNeZero ℂ _ _ hc_ne) with
    norm_map' f := by
      have hae : (⇑(P f) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
          ((f : EuclideanSpace ℝ (Fin d) → ℂ) ∘ e) := by
        dsimp only [P]; rw [Lp.compEquivOfMapLeSmul_apply]; exact Lp.coeFn_compOfMapLeSmul _ _ _ f
      have hPf : ‖P f‖ = (Real.sqrt |(L : Matrix (Fin d) (Fin d) ℝ).det|)⁻¹ * ‖f‖ := by
        rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hae,
          Measure.eLpNorm_comp_continuousLinearEquiv volume (f : EuclideanSpace ℝ (Fin d) → ℂ) e 2,
          det_glEuclideanCLE L, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
          ENNReal.toReal_ofReal (abs_nonneg _)]
        congr 1; simp only [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat, abs_inv]
        rw [Real.inv_rpow (abs_nonneg _), Real.sqrt_eq_rpow, one_div]
      simp only [LinearEquiv.trans_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
        LinearEquiv.smulOfNeZero_apply, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), hPf, ← mul_assoc,
        mul_inv_cancel₀ (Real.sqrt_pos.mpr hpos).ne', one_mul] }

/-- Definitional action of `Papers.«arxiv-2209.11127».glScaleLp` via `Lp.compOfMapLeSmul`. -/
theorem glScaleLp_def {d : ℕ} (L : Matrix.GeneralLinearGroup (Fin d) ℝ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    glScaleLp L f =
      (((Real.sqrt |(L : Matrix (Fin d) (Fin d) ℝ).det|) : ℝ) : ℂ) •
        Lp.compOfMapLeSmul ℂ (glEuclideanCLE L).continuous.measurable ENNReal.ofReal_ne_top
          (Measure.map_linearMap_addHaar_eq_smul_addHaar volume
            (LinearEquiv.isUnit_det' (glEuclideanCLE L).toLinearEquiv).ne_zero).le f := by
  dsimp only [glScaleLp, LinearIsometryEquiv.coe_mk, LinearEquiv.trans_apply,
    ContinuousLinearEquiv.coe_toLinearEquiv]
  rw [Lp.compEquivOfMapLeSmul_apply, LinearEquiv.smulOfNeZero_apply]

/-- Almost-everywhere evaluation of `Papers.«arxiv-2209.11127».glScaleLp`. -/
theorem coeFn_glScaleLp {d : ℕ} (L : Matrix.GeneralLinearGroup (Fin d) ℝ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (⇑(glScaleLp L f) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun t ↦ ((Real.sqrt |(L : Matrix (Fin d) (Fin d) ℝ).det| : ℝ) : ℂ) *
        (f : EuclideanSpace ℝ (Fin d) → ℂ)
          (WithLp.toLp 2 ((L : Matrix (Fin d) (Fin d) ℝ) *ᵥ t.ofLp)) := by
  let e := glEuclideanCLE L
  have hdet : LinearMap.det (e : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ≠ 0 :=
    (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero
  let Pf := Lp.compOfMapLeSmul ℂ e.continuous.measurable ENNReal.ofReal_ne_top
    (Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet).le f
  rw [glScaleLp_def]
  filter_upwards [Lp.coeFn_smul (((Real.sqrt |(L : Matrix (Fin d) (Fin d) ℝ).det|) : ℝ) : ℂ) Pf,
    Lp.coeFn_compOfMapLeSmul (𝕜 := ℂ) e.continuous.measurable ENNReal.ofReal_ne_top
      (Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet).le f] with t h1 h2
  rw [h1, Pi.smul_apply, smul_eq_mul, h2]; rfl

/-- `glScaleLp L` lifts the Levi block matrix `Matrix.fromBlocks L⁻¹ 0 0 Lᵀ`. -/
theorem isMetaplecticLift_glScaleLp {d : ℕ} (L : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    IsMetaplecticLift
      (Matrix.fromBlocks (((L⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ))
        0 0 (L : Matrix (Fin d) (Fin d) ℝ)ᵀ)
      (glScaleLp L) := fun z f ↦ by
  let x' : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (((L⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) *ᵥ
      z.1.ofLp)
  let ω' : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 ((L : Matrix (Fin d) (Fin d) ℝ)ᵀ *ᵥ z.2.ofLp)
  have hact : symplecticAction (Matrix.fromBlocks
      (((L⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ))
      0 0 (L : Matrix (Fin d) (Fin d) ℝ)ᵀ) z = (x', ω') := by
    rw [symplecticAction_fromBlocks]; ext j <;> simp [x', ω']
  rw [hact, weylOperator_apply, weylOperator_apply]; apply Lp.ext
  let e := glEuclideanCLE L
  have hdet : LinearMap.det (e : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ≠ 0 :=
    (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero
  have hqmp_e : QuasiMeasurePreserving e volume volume :=
    QuasiMeasurePreserving.of_map_le_smul e.continuous.measurable
      (Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet).le
  have hqmp_sub := (measurePreserving_sub_right
    (volume : Measure (EuclideanSpace ℝ (Fin d))) x').quasiMeasurePreserving
  filter_upwards [coeFn_glScaleLp L (Complex.exp (-Real.pi * Complex.I * (⟪z.1, z.2⟫_ℝ : ℂ)) •
        Gabor.Euclidean.timeFreqShiftLp z.1 z.2 f),
    hqmp_e.ae_eq_comp (Lp.coeFn_smul (Complex.exp (-Real.pi * Complex.I * (⟪z.1, z.2⟫_ℝ : ℂ)))
      (Gabor.Euclidean.timeFreqShiftLp z.1 z.2 f)),
    hqmp_e.ae_eq_comp (Gabor.Euclidean.coeFn_timeFreqShiftLp z.1 z.2 f),
    Lp.coeFn_smul (Complex.exp (-Real.pi * Complex.I * (⟪x', ω'⟫_ℝ : ℂ)))
      (Gabor.Euclidean.timeFreqShiftLp x' ω' (glScaleLp L f)),
    Gabor.Euclidean.coeFn_timeFreqShiftLp x' ω' (glScaleLp L f),
    hqmp_sub.ae_eq_comp (coeFn_glScaleLp L f)] with t h1 h2 h3 h4 h5 h6
  simp only [Pi.smul_apply, smul_eq_mul, Gabor.Euclidean.timeFreqShiftFun_apply,
    Function.comp_apply] at h1 h2 h3 h4 h5 h6
  have he_def : WithLp.toLp 2 ((L : Matrix (Fin d) (Fin d) ℝ) *ᵥ t.ofLp) = e t := rfl
  rw [he_def] at h1
  change _ = ⇑(Complex.exp (-Real.pi * Complex.I * (⟪x', ω'⟫_ℝ : ℂ)) •
    Gabor.Euclidean.timeFreqShiftLp x' ω' (glScaleLp L f)) t
  rw [h1, h2, h3, h4, h5, h6]
  have hmul : (L : Matrix (Fin d) (Fin d) ℝ) *
      ((L⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) = 1 := by
    exact_mod_cast L.mul_inv
  have harg : e t - z.1 = WithLp.toLp 2 ((L : Matrix (Fin d) (Fin d) ℝ) *ᵥ (t - x').ofLp) := by
    have hv : (L : Matrix (Fin d) (Fin d) ℝ) *ᵥ t.ofLp - z.1.ofLp =
        (L : Matrix (Fin d) (Fin d) ℝ) *ᵥ (t.ofLp - x'.ofLp) := by
      rw [Matrix.mulVec_sub, sub_right_inj]
      change z.1.ofLp = (L : Matrix (Fin d) (Fin d) ℝ) *ᵥ
        (((L⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) *ᵥ z.1.ofLp)
      rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
    ext j; exact congrFun hv j
  have hinner_xz : ⟪x', ω'⟫_ℝ = ⟪z.1, z.2⟫_ℝ := by
    simp only [inner_euclideanSpace_eq_dotProduct, x', ω']
    change (((L⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) *ᵥ z.1.ofLp)
        ⬝ᵥ ((L : Matrix (Fin d) (Fin d) ℝ)ᵀ *ᵥ z.2.ofLp) = z.1.ofLp ⬝ᵥ z.2.ofLp
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
      Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  have hinner_tz : ⟪e t, z.2⟫_ℝ = ⟪t, ω'⟫_ℝ := by
    simp only [inner_euclideanSpace_eq_dotProduct]
    change ((L : Matrix (Fin d) (Fin d) ℝ) *ᵥ t.ofLp) ⬝ᵥ z.2.ofLp =
      t.ofLp ⬝ᵥ ((L : Matrix (Fin d) (Fin d) ℝ)ᵀ *ᵥ z.2.ofLp)
    rw [show (L : Matrix (Fin d) (Fin d) ℝ) *ᵥ t.ofLp =
      t.ofLp ᵥ* (L : Matrix (Fin d) (Fin d) ℝ)ᵀ by
        simpa using (Matrix.mulVec_transpose (L : Matrix (Fin d) (Fin d) ℝ)ᵀ t.ofLp),
      ← Matrix.dotProduct_mulVec]
  rw [harg, hinner_xz, hinner_tz]; ring

private lemma exists_isMetaplecticLift_upper {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.IsSymm) : ∃ U, IsMetaplecticLift (Matrix.fromBlocks 1 B 0 1) U := by
  have hconj : Matrix.fromBlocks 1 B 0 1 =
      ((-Matrix.J (Fin d) ℝ) * Matrix.fromBlocks 1 0 (-B) 1) * Matrix.J (Fin d) ℝ := by
    rw [neg_J_eq_fromBlocks, Matrix.J, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]; simp
  rw [hconj]
  exact ⟨_, ((isMetaplecticLift_fourierTransform d).mul
    (isMetaplecticLift_chirpSymmLp hB.neg)).mul (isMetaplecticLift_fourierTransform_symm d)⟩

private lemma exists_isMetaplecticLift_of_isUnit_toBlocks₁₁ {d : ℕ}
    {M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}
    (hM : M ∈ Matrix.symplecticGroup (Fin d) ℝ) (hunit : IsUnit M.toBlocks₁₁) :
    ∃ U, IsMetaplecticLift M U := by
  let A := M.toBlocks₁₁; let B := M.toBlocks₁₂; let C := M.toBlocks₂₁; let D := M.toBlocks₂₂
  let P : Matrix.GeneralLinearGroup (Fin d) ℝ :=
    Matrix.GeneralLinearGroup.mk'' A ((Matrix.isUnit_iff_isUnit_det A).mp hunit)
  let Ainv : Matrix (Fin d) (Fin d) ℝ :=
    ((P⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)
  have hP : (P : Matrix (Fin d) (Fin d) ℝ) = A := by simp [P]
  have hleft : Ainv * A = 1 := by rw [← hP]; exact_mod_cast P.inv_mul
  have hright : A * Ainv = 1 := by rw [← hP]; exact_mod_cast P.mul_inv
  obtain ⟨hS, hT, hD⟩ := SymplecticGroup.symm_and_toBlocks₂₂_of_mem_symplecticGroup hM hright
  set S₀ := C * Ainv; set T₀ := Ainv * B
  have hAT : A * T₀ = B := by rw [← mul_assoc, hright, Matrix.one_mul]
  have hSA : S₀ * A = C := by rw [mul_assoc, hleft, Matrix.mul_one]
  have hfact : M = (Matrix.fromBlocks 1 0 S₀ 1 * Matrix.fromBlocks
      (((P⁻¹⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ))
      0 0 (P⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ)ᵀ) * Matrix.fromBlocks 1 T₀ 0 1 := by
    have hPP : ((P⁻¹⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) = A := by
      rw [inv_inv, hP]
    rw [hPP, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul,
      add_zero, zero_add]
    conv_lhs => rw [← M.fromBlocks_toBlocks]
    ext i j; cases i <;> cases j <;> simp [A, B, C, hAT, hSA, hD, Ainv]
  obtain ⟨UT, hUT⟩ := exists_isMetaplecticLift_upper hT
  rw [hfact]
  exact ⟨_, ((isMetaplecticLift_chirpSymmLp hS).mul (isMetaplecticLift_glScaleLp P⁻¹)).mul hUT⟩

/-- **Existence of metaplectic lifts on `Sp(2d, ℝ)`** in arbitrary dimension `d : ℕ`. -/
theorem exists_isMetaplecticLift {d : ℕ} {S : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}
    (hS : S ∈ Matrix.symplecticGroup (Fin d) ℝ) : ∃ U, IsMetaplecticLift S U := by
  let A := S.toBlocks₁₁; let B := S.toBlocks₁₂; let C := S.toBlocks₂₁; let D := S.toBlocks₂₂
  have hS_unit : IsUnit S :=
    (Matrix.isUnit_iff_isUnit_det S).mpr (by rw [SymplecticGroup.det_eq_one hS]; exact isUnit_one)
  have hker (x : Fin d → ℝ) (hAx : A *ᵥ x = 0) (hCx : C *ᵥ x = 0) : x = 0 := by
    have hv : S *ᵥ Sum.elim x 0 = S *ᵥ Sum.elim 0 0 := by
      conv_lhs => rw [← S.fromBlocks_toBlocks]
      conv_rhs => rw [← S.fromBlocks_toBlocks]
      simp [Matrix.fromBlocks_mulVec, A, C, hAx, hCx]
    exact (Sum.elim_eq_iff.mp (Matrix.mulVec_injective_iff_isUnit.mpr hS_unit hv)).1
  have hcomm : Aᵀ * C = Cᵀ * A :=
    (SymplecticGroup.fromBlocks_mem_iff.mp (S.fromBlocks_toBlocks ▸ hS)).1
  obtain ⟨X, hX, hunit⟩ :=
    TauCeti.exists_isSymm_isUnit_add_mul_of_ker_inter_eq_bot_of_transpose_mul_comm hker hcomm
  let M' := Matrix.fromBlocks 1 X 0 1 * S
  have hM'_mem : M' ∈ Matrix.symplecticGroup (Fin d) ℝ :=
    (Matrix.symplecticGroup (Fin d) ℝ).mul_mem (SymplecticGroup.fromBlocks_upper_mem hX.eq) hS
  have hM'_blocks : M' = Matrix.fromBlocks (A + X * C) (B + X * D) C D := by
    change Matrix.fromBlocks 1 X 0 1 * S = _
    conv_lhs => rw [← S.fromBlocks_toBlocks]
    rw [Matrix.fromBlocks_multiply]; simp [A, B, C, D]
  obtain ⟨UM', hUM'⟩ := exists_isMetaplecticLift_of_isUnit_toBlocks₁₁ hM'_mem
    (by rw [hM'_blocks]; exact hunit)
  obtain ⟨UX, hUX⟩ := exists_isMetaplecticLift_upper hX.neg
  have hcancel : Matrix.fromBlocks 1 (-X) 0 1 * M' = S := by
    change Matrix.fromBlocks 1 (-X) 0 1 * (Matrix.fromBlocks 1 X 0 1 * S) = S
    rw [← Matrix.mul_assoc, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.one_mul, Matrix.zero_mul,
      add_zero, zero_add, add_neg_cancel]
    rw [Matrix.fromBlocks_one, Matrix.one_mul]
  rw [← hcancel]; exact ⟨_, hUX.mul hUM'⟩

end WeylAndMetaplectic

/-! ### 4. Schur Irreducibility, Projective Uniqueness, `metaplecticLift`, and STFT Covariance -/

section CovarianceAndUniqueness

/-- **Schur irreducibility for the Weyl representation**: any unitary operator `V` on `L²(E, ℂ)`
commuting with all `Gabor.Euclidean.timeFreqShiftLp x ω` is multiplication by `exp (I * θ)`. -/
theorem exists_phase_of_commute_timeFreqShiftLp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (V : Lp ℂ 2 (volume : Measure E) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure E))
    (hcomm : ∀ (x ω : E) (f : Lp ℂ 2 (volume : Measure E)),
      V (Gabor.Euclidean.timeFreqShiftLp x ω f) = Gabor.Euclidean.timeFreqShiftLp x ω (V f)) :
    ∃ θ : ℝ, ∀ f : Lp ℂ 2 (volume : Measure E), V f = Complex.exp (Complex.I * (θ : ℂ)) • f := by
  let g₀ := Gabor.Euclidean.gaussianWindowLp E
  have hstft_self : Gabor.Euclidean.stft (V g₀) (V g₀) = Gabor.Euclidean.stft g₀ g₀ := by
    funext x ω
    rw [Gabor.Euclidean.stft_apply, Gabor.Euclidean.stft_apply, ← hcomm, V.inner_map_map]
  obtain ⟨θ, hVg₀⟩ := Gabor.lpPhaseEquiv_iff.mp
    (Gabor.Euclidean.lpPhaseEquiv_of_stft_self_eq hstft_self)
  refine ⟨θ, fun f ↦ ?_⟩
  let c : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hVsymm_comm : ∀ x ω u, V.symm (Gabor.Euclidean.timeFreqShiftLp x ω u) =
      Gabor.Euclidean.timeFreqShiftLp x ω (V.symm u) := fun x ω u ↦
    V.injective (by rw [LinearIsometryEquiv.apply_symm_apply, hcomm,
      LinearIsometryEquiv.apply_symm_apply])
  have hVg₀' : V g₀ = c • g₀ := hVg₀
  have hsc : star c * c = 1 := by
    have hc1 : ‖c‖ = 1 := by simp [c]
    rw [Complex.star_def, Complex.conj_mul', hc1]; simp
  have hVsymm_g₀ : V.symm g₀ = star c • g₀ := V.injective (by
    rw [LinearIsometryEquiv.apply_symm_apply, V.map_smul, hVg₀', smul_smul, hsc, one_smul])
  have hzero : ∀ x ω : E, Gabor.Euclidean.stft g₀ (V f - c • f) x ω = 0 := fun x ω ↦ by
    have hVf : Gabor.Euclidean.stft g₀ (V f) x ω = c * Gabor.Euclidean.stft g₀ f x ω := by
      have hstar_c : (starRingEnd ℂ) (star c) = c := star_star c
      calc Gabor.Euclidean.stft g₀ (V f) x ω
          = ⟪V (V.symm (Gabor.Euclidean.timeFreqShiftLp x ω g₀)), V f⟫_ℂ := by
              rw [Gabor.Euclidean.stft_apply, LinearIsometryEquiv.apply_symm_apply]
        _ = ⟪V.symm (Gabor.Euclidean.timeFreqShiftLp x ω g₀), f⟫_ℂ := V.inner_map_map _ _
        _ = c * Gabor.Euclidean.stft g₀ f x ω := by
              rw [hVsymm_comm, hVsymm_g₀, (Gabor.Euclidean.timeFreqShiftLp x ω).map_smul,
                inner_smul_left, hstar_c, ← Gabor.Euclidean.stft_apply]
    rw [Gabor.Euclidean.stft_sub_right, Gabor.Euclidean.stft_smul_right, hVf, sub_self]
  have hmoyal := Gabor.Euclidean.integral_norm_stft_sq g₀ (V f - c • f)
  simp only [g₀, hzero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    integral_zero, Gabor.Euclidean.norm_gaussianWindowLp, one_pow, mul_one] at hmoyal
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hmoyal.symm))

/-- **Projective uniqueness of metaplectic lifts**: any two metaplectic lifts `U₁, U₂` of an
invertible phase-space matrix `S` (`S * S' = 1` and `S' * S = 1`) agree up to a unimodular phase. -/
theorem exists_phase_of_isMetaplecticLift {d : ℕ}
    {S S' : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ} (hSS' : S * S' = 1) (hS'S : S' * S = 1)
    {U₁ U₂ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (h₁ : IsMetaplecticLift S U₁) (h₂ : IsMetaplecticLift S U₂) :
    ∃ θ : ℝ, ∀ f, U₁ f = Complex.exp (Complex.I * (θ : ℂ)) • U₂ f := by
  have hid : IsMetaplecticLift 1 (U₁.trans U₂.symm) := by
    rw [← hS'S]; exact (h₂.symm_of_mul_eq_one hSS').mul h₁
  have hcomm : ∀ x ω f, (U₁.trans U₂.symm) (Gabor.Euclidean.timeFreqShiftLp x ω f) =
      Gabor.Euclidean.timeFreqShiftLp x ω ((U₁.trans U₂.symm) f) := fun x ω f ↦ by
    have hw := hid (x, ω) f
    simp only [symplecticAction_one, weylOperator_apply, (U₁.trans U₂.symm).map_smul] at hw
    exact smul_right_injective _ (Complex.exp_ne_zero _) hw
  obtain ⟨θ, hθ⟩ := exists_phase_of_commute_timeFreqShiftLp (U₁.trans U₂.symm) hcomm
  refine ⟨θ, fun f ↦ U₂.symm.injective ?_⟩
  rw [U₂.symm.map_smul, LinearIsometryEquiv.symm_apply_apply]; exact hθ f

/-- Canonical unitary metaplectic operator `metaplecticLift S` for
`S : Matrix.symplecticGroup (Fin d) ℝ`. -/
def metaplecticLift {d : ℕ} (S : Matrix.symplecticGroup (Fin d) ℝ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (exists_isMetaplecticLift S.prop).choose

/-- Definitional expansion of `Papers.«arxiv-2209.11127».metaplecticLift`. -/
theorem metaplecticLift_def {d : ℕ} (S : Matrix.symplecticGroup (Fin d) ℝ) :
    metaplecticLift S = (exists_isMetaplecticLift S.prop).choose := rfl

/-- `metaplecticLift S` satisfies the metaplectic intertwining relation for `S`. -/
theorem isMetaplecticLift_metaplecticLift {d : ℕ} (S : Matrix.symplecticGroup (Fin d) ℝ) :
    IsMetaplecticLift (S : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) (metaplecticLift S) :=
  (exists_isMetaplecticLift S.prop).choose_spec

/-- Projective multiplicativity of `metaplecticLift` up to a global unimodular phase. -/
theorem exists_phase_metaplecticLift_mul {d : ℕ} (S T : Matrix.symplecticGroup (Fin d) ℝ) :
    ∃ θ : ℝ, ∀ f, metaplecticLift (S * T) f =
      Complex.exp (Complex.I * (θ : ℂ)) • metaplecticLift S (metaplecticLift T f) :=
  exists_phase_of_isMetaplecticLift
    (S' := (((S * T)⁻¹ : Matrix.symplecticGroup (Fin d) ℝ) :
      Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ))
    (congrArg Subtype.val (mul_inv_cancel (S * T)))
    (congrArg Subtype.val (inv_mul_cancel (S * T)))
    (isMetaplecticLift_metaplecticLift (S * T))
    ((isMetaplecticLift_metaplecticLift S).mul (isMetaplecticLift_metaplecticLift T))

/-- Phase-free symplectic covariance of the cross-ambiguity function:
`A(U g, U f)(S z) = A(g, f)(z)`. -/
theorem IsMetaplecticLift.ambiguity_symplecticAction {d : ℕ}
    {S : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}
    {U : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hU : IsMetaplecticLift S U)
    (g f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    Gabor.Euclidean.ambiguity (U g) (U f) (symplecticAction S z).1 (symplecticAction S z).2 =
      Gabor.Euclidean.ambiguity g f z.1 z.2 := by
  rw [← inner_weylOperator_eq_ambiguity, ← inner_weylOperator_eq_ambiguity,
    ← hU z g, U.inner_map_map]

/-- Exact symplectic STFT covariance with explicit geometric phase factor. -/
theorem IsMetaplecticLift.stft_symplecticAction {d : ℕ}
    {S : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}
    {U : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hU : IsMetaplecticLift S U)
    (g f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    Gabor.Euclidean.stft (U g) (U f) (symplecticAction S z).1 (symplecticAction S z).2 =
      Complex.exp (Real.pi * Complex.I *
        ((⟪z.1, z.2⟫_ℝ - ⟪(symplecticAction S z).1, (symplecticAction S z).2⟫_ℝ : ℝ) : ℂ)) *
        Gabor.Euclidean.stft g f z.1 z.2 := by
  have hamb := hU.ambiguity_symplecticAction g f z
  rw [Gabor.Euclidean.ambiguity_apply, Gabor.Euclidean.ambiguity_apply] at hamb
  set zS := symplecticAction S z
  calc Gabor.Euclidean.stft (U g) (U f) zS.1 zS.2
      = Complex.exp (-Real.pi * Complex.I * (⟪zS.1, zS.2⟫_ℝ : ℂ)) *
          (Complex.exp (Real.pi * Complex.I * (⟪zS.1, zS.2⟫_ℝ : ℂ)) *
            Gabor.Euclidean.stft (U g) (U f) zS.1 zS.2) := by
          rw [← mul_assoc, ← Complex.exp_add, show -Real.pi * Complex.I * (⟪zS.1, zS.2⟫_ℝ : ℂ) +
            Real.pi * Complex.I * (⟪zS.1, zS.2⟫_ℝ : ℂ) = 0 by ring, Complex.exp_zero, one_mul]
    _ = _ := by rw [hamb, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

/-- Symplectic STFT modulus covariance `‖V_{U g}(U f)(S z)‖ = ‖V_g f(z)‖`. -/
theorem IsMetaplecticLift.norm_stft_symplecticAction {d : ℕ}
    {S : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}
    {U : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hU : IsMetaplecticLift S U)
    (g f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    ‖Gabor.Euclidean.stft (U g) (U f) (symplecticAction S z).1 (symplecticAction S z).2‖ =
      ‖Gabor.Euclidean.stft g f z.1 z.2‖ := by
  rw [← Gabor.Euclidean.norm_ambiguity, ← Gabor.Euclidean.norm_ambiguity,
    hU.ambiguity_symplecticAction]

/-- Pullback STFT modulus covariance `‖V_g f(S z)‖ = ‖V_{U⁻¹ g}(U⁻¹ f)(z)‖` under a unitary
metaplectic lift `U` of `S`. -/
theorem IsMetaplecticLift.norm_stft_symm {d : ℕ}
    {S : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}
    {U : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hU : IsMetaplecticLift S U)
    (g f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    ‖Gabor.Euclidean.stft g f (symplecticAction S z).1 (symplecticAction S z).2‖ =
      ‖Gabor.Euclidean.stft (U.symm g) (U.symm f) z.1 z.2‖ := by
  simpa using hU.norm_stft_symplecticAction (U.symm g) (U.symm f) z

/-- Pullback STFT modulus covariance via `metaplecticLift S⁻¹`. -/
theorem norm_stft_metaplecticLift_inv {d : ℕ} (S : Matrix.symplecticGroup (Fin d) ℝ)
    (g f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    ‖Gabor.Euclidean.stft g f
        (symplecticAction (S : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) z).1
        (symplecticAction (S : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) z).2‖ =
      ‖Gabor.Euclidean.stft (metaplecticLift S⁻¹ g) (metaplecticLift S⁻¹ f) z.1 z.2‖ := by
  have h := (isMetaplecticLift_metaplecticLift S⁻¹).norm_stft_symplecticAction g f
    (symplecticAction (S : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) z)
  rwa [symplecticAction_inv, eq_comm] at h

/-- **Orthogonal symplectic Gaussian invariance**: every orthogonal symplectic matrix
`S ∈ Sp(2d, ℝ) ∩ O(2d, ℝ)` maps `gaussianWindowLp` to itself up to a unimodular phase. -/
theorem lpPhaseEquiv_gaussianWindowLp_of_orthogonal {d : ℕ}
    (S : Matrix.symplecticGroup (Fin d) ℝ)
    (hO : (S : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) ∈
      Matrix.orthogonalGroup (Fin d ⊕ Fin d) ℝ)
    {U : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hU : IsMetaplecticLift (S : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) U) :
    Gabor.LpPhaseEquiv
      (U (Gabor.Euclidean.gaussianWindowLp (EuclideanSpace ℝ (Fin d))))
      (Gabor.Euclidean.gaussianWindowLp (EuclideanSpace ℝ (Fin d))) := by
  let g₀ := Gabor.Euclidean.gaussianWindowLp (EuclideanSpace ℝ (Fin d))
  rw [← Gabor.Euclidean.ambiguity_self_eq_iff_lpPhaseEquiv]
  funext x ω
  let w := symplecticAction (((S⁻¹ : Matrix.symplecticGroup (Fin d) ℝ) :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)) (x, ω)
  have hSw : symplecticAction (S : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) w = (x, ω) :=
    symplecticAction_self_inv S (x, ω)
  have hnorm : ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 = ‖x‖ ^ 2 + ‖ω‖ ^ 2 := by
    have h := norm_sq_symplecticAction_of_mem_orthogonalGroup hO w
    rwa [hSw, eq_comm] at h
  calc Gabor.Euclidean.ambiguity (U g₀) (U g₀) x ω
      = Gabor.Euclidean.ambiguity (U g₀) (U g₀)
          (symplecticAction (S : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) w).1
          (symplecticAction (S : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) w).2 := by rw [hSw]
    _ = Gabor.Euclidean.ambiguity g₀ g₀ w.1 w.2 := hU.ambiguity_symplecticAction g₀ g₀ w
    _ = Gabor.Euclidean.ambiguity g₀ g₀ x ω := by
        rw [Gabor.Euclidean.ambiguity_gaussianWindowLp, Gabor.Euclidean.ambiguity_gaussianWindowLp,
          hnorm]

end CovarianceAndUniqueness

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Non-symplectic obstruction**: for `d ≥ 1`, the non-symplectic scaling `2 • 1` admits no
unitary metaplectic lift on `L²(EuclideanSpace ℝ (Fin d), ℂ)`. -/
theorem not_exists_isMetaplecticLift_two_smul_one (d : ℕ) [NeZero d] :
    ¬ ∃ U, IsMetaplecticLift ((2 : ℝ) • (1 : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)) U := by
  rintro ⟨U, hU⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let g₀ := Gabor.Euclidean.gaussianWindowLp (EuclideanSpace ℝ (Fin d))
  have hact1 : symplecticAction ((2 : ℝ) • (1 : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ))
      (e₀, 0) = ((2 : ℝ) • e₀, 0) := by
    ext j <;> simp [symplecticAction, Matrix.smul_mulVec]
  have hact2 : symplecticAction ((2 : ℝ) • (1 : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ))
      (0, (1 / 4 : ℝ) • e₀) = (0, (1 / 2 : ℝ) • e₀) := by
    ext j
    · simp [symplecticAction, Matrix.smul_mulVec]
    · simp [symplecticAction, Matrix.smul_mulVec]; ring
  have hact3 : symplecticAction ((2 : ℝ) • (1 : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ))
      (e₀, (1 / 4 : ℝ) • e₀) = ((2 : ℝ) • e₀, (1 / 2 : ℝ) • e₀) := by
    ext j
    · simp [symplecticAction, Matrix.smul_mulVec]
    · simp [symplecticAction, Matrix.smul_mulVec]; ring
  have hlhs : U (weylOperator e₀ 0 (weylOperator 0 ((1 / 4 : ℝ) • e₀) g₀)) =
      Complex.exp (((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I) •
        weylOperator ((2 : ℝ) • e₀) ((1 / 2 : ℝ) • e₀) (U g₀) := by
    rw [weylOperator_comp, U.map_smul, zero_add, add_zero,
      hU (e₀, (1 / 4 : ℝ) • e₀) g₀, hact3]
    congr 1; congr 1
    simp only [symplecticForm_apply, inner_zero_left, inner_smul_right,
      real_inner_self_eq_norm_sq, he₀, one_pow, mul_one, zero_sub]
    push_cast; ring
  have hrhs : U (weylOperator e₀ 0 (weylOperator 0 ((1 / 4 : ℝ) • e₀) g₀)) =
      Complex.exp (((-Real.pi : ℝ) : ℂ) * Complex.I) •
        weylOperator ((2 : ℝ) • e₀) ((1 / 2 : ℝ) • e₀) (U g₀) := by
    rw [hU (e₀, 0), hU (0, (1 / 4 : ℝ) • e₀), hact1, hact2, weylOperator_comp, zero_add, add_zero]
    congr 1; congr 1
    simp only [symplecticForm_apply, inner_zero_left, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, he₀, one_pow, mul_one, zero_sub, RCLike.conj_to_real]
    push_cast; ring
  have hw_ne : weylOperator ((2 : ℝ) • e₀) ((1 / 2 : ℝ) • e₀) (U g₀) ≠ 0 := fun h0 ↦ by
    have hn : ‖weylOperator ((2 : ℝ) • e₀) ((1 / 2 : ℝ) • e₀) (U g₀)‖ = 1 := by
      rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
        Gabor.Euclidean.norm_gaussianWindowLp]
    rw [h0, norm_zero] at hn; norm_num at hn
  have him := congrArg Complex.im (smul_left_injective ℂ hw_ne (hlhs.symm.trans hrhs))
  rw [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_neg,
    Real.sin_pi, neg_zero, Real.sin_pi_div_four] at him
  nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]

/-- **Sign-ambiguity witness (`Mp(2d, ℝ) → Sp(2d, ℝ)`)**: every symplectic matrix admits at least
two distinct metaplectic lifts `metaplecticLift S ≠ -metaplecticLift S`. -/
theorem exists_ne_isMetaplecticLift {d : ℕ} (S : Matrix.symplecticGroup (Fin d) ℝ) :
    ∃ U, IsMetaplecticLift (S : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) U ∧
      U ≠ metaplecticLift S := by
  let U := (metaplecticLift S).trans (phaseSmulLIE (-1) (by simp))
  refine ⟨U, (isMetaplecticLift_metaplecticLift S).smul_phase (-1) (by simp), fun h ↦ ?_⟩
  let g₀ := Gabor.Euclidean.gaussianWindowLp (EuclideanSpace ℝ (Fin d))
  have hg := congrArg (fun V ↦ V g₀) h
  simp only [U, LinearIsometryEquiv.trans_apply, phaseSmulLIE_apply, neg_one_smul] at hg
  have hn : ‖metaplecticLift S g₀‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, Gabor.Euclidean.norm_gaussianWindowLp]
  have hn0 := congrArg norm (show (2 : ℝ) • metaplecticLift S g₀ = 0 by
    rw [two_smul]; exact add_eq_zero_iff_neg_eq.mpr hg)
  rw [norm_smul, Real.norm_ofNat, hn, mul_one, norm_zero] at hn0; norm_num at hn0

end Witnesses

end Papers.arxiv_2209_11127
