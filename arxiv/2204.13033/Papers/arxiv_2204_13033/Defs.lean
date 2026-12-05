module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franz Achleitner, Anton Arnold, Volker
   Mehrmann, "Hypocoercivity and hypocontractivity concepts for linear dynamical systems",
   arXiv:2204.13033 (v2), https://arxiv.org/abs/2204.13033, DOI:
   https://doi.org/10.13001/ela.2023.7531. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.NumericalRange
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Continuous-Time Stability, Semi-Dissipativity, Logarithmic Norm, and Hypocoercivity Definitions

Core continuous-time definitions and foundational identities for `arXiv:2204.13033v2`
(`AAM-2022-HCIndex_rev.tex`) proved under standard Lean axioms: Hermitian and skew-Hermitian
decompositions, (semi-)dissipativity and accretivity bridges, linear ODE trajectories and
Lyapunov/asymptotic stability characterizations, spectral abscissa and Euclidean logarithmic
norm bounds, and (shifted) hypocoercivity Gramians, indices, and trajectory rescaling on
`Matrix n n ℂ`.

## Main declarations

- Hermitian/skew-Hermitian and dissipativity bridges:
  `selfAdjointPart_eq_half_smul_add_conjTranspose`,
  `skewAdjointPart_eq_half_smul_sub_conjTranspose`, `isHermitian_selfAdjointPart`,
  `conjTranspose_selfAdjointPart`, `conjTranspose_skewAdjointPart`, `re_inner_selfAdjointPart`,
  `IsStrictlyDissipative`, `IsSemiDissipative`, `isAccretive_iff_posSemidef_selfAdjointPart`,
  `isStrictlyAccretive_iff_posDef_selfAdjointPart`, `isSemiDissipative_iff_neg_isAccretive`,
  `isStrictlyDissipative_iff_neg_isStrictlyAccretive`.
- Continuous-time linear ODEs, stability, and energy decay:
  `exists_l2_opNorm_le_iff_forall_isBounded`,
  `tendsto_zero_iff_forall_tendsto_toEuclideanCLM_zero`, `IsLinearODESolution`,
  `hasDerivAt_exp_smul_toEuclideanCLM`, `isLinearODESolution_exp_smul`,
  `eq_exp_smul_of_isLinearODESolution`, `IsLyapunovStableODE`, `IsAsymptoticallyStableODE`,
  `isLyapunovStableODE_iff_exists_norm_exp_le`, `isAsymptoticallyStableODE_iff_tendsto_exp_zero`,
  `hasDerivWithinAt_norm_sq_of_isLinearODESolution`,
  `IsSemiDissipative.antitoneOn_norm_of_isLinearODESolution`,
  `IsSemiDissipative.norm_exp_smul_le_one`, `IsSemiDissipative.isLyapunovStableODE`.
- Spectral abscissa and Euclidean logarithmic norm:
  `spectralAbscissa`, `logarithmicNorm`, `isGreatest_image_re_spectrum_spectralAbscissa`,
  `isGreatest_image_re_numericalRange_logarithmicNorm`,
  `re_inner_le_logarithmicNorm_mul_norm_sq`, `logarithmicNorm_eq_maxEigenvalue_selfAdjointPart`,
  `logarithmicNorm_neg`, `norm_exp_smul_le_exp_logarithmicNorm_mul`,
  `norm_le_exp_logarithmicNorm_mul_of_isLinearODESolution`,
  `isSemiDissipative_iff_logarithmicNorm_nonpos`, `spectralAbscissa_le_logarithmicNorm`,
  `logarithmicNorm_eq_spectralAbscissa_of_isHermitian`.
- Hypocoercivity and shifted hypocoercivity:
  `IsHypocoercive`, `IsNegHypocoercive`, `isNegHypocoercive_iff_neg_isHypocoercive`,
  `isHypocoercive_of_isStrictlyAccretive`, `IsStrictlyDissipative.isNegHypocoercive`,
  `isNegHypocoercive_iff_spectralAbscissa_neg`, `hypocoercivityGram`, `hypocoercivityIndex`,
  `shiftedMatrix`, `selfAdjointPart_shiftedMatrix`, `skewAdjointPart_shiftedMatrix`,
  `isAccretive_shiftedMatrix`, `shiftedHypocoercivityIndex`,
  `isLinearODESolution_neg_shiftedMatrix_iff`.

## Source correspondence

- `arXiv:2204.13033v2`, `\eqref{ODE:B}`,
  `\eqref{energy:estimate}`: `IsLinearODESolution`, `IsLyapunovStableODE`,
  `IsAsymptoticallyStableODE`, `IsStrictlyDissipative`, `IsSemiDissipative`,
  `hasDerivWithinAt_norm_sq_of_isLinearODESolution`,
  `IsSemiDissipative.antitoneOn_norm_of_isLinearODESolution`,
  `IsSemiDissipative.isLyapunovStableODE`.
- `\label{remark.logarithmic.norm}`, `\eqref{1.spectral.abscissa}`, `\eqref{1.logarithmic.norm}`,
  `\eqref{ODE:short-t}`: `spectralAbscissa`, `logarithmicNorm`,
  `logarithmicNorm_eq_maxEigenvalue_selfAdjointPart`,
  `norm_le_exp_logarithmicNorm_mul_of_isLinearODESolution`,
  `isSemiDissipative_iff_logarithmicNorm_nonpos`, `spectralAbscissa_le_logarithmicNorm`,
  `logarithmicNorm_eq_spectralAbscissa_of_isHermitian`.
- `\label{def:matrix:hypocoercive}`, `\eqref{shift}`, `\eqref{mB:decomp}`,
  `\label{def-SHC-index}`: `IsHypocoercive`, `IsNegHypocoercive`, `hypocoercivityGram`,
  `hypocoercivityIndex`, `shiftedMatrix`, `isAccretive_shiftedMatrix`,
  `shiftedHypocoercivityIndex`, `isLinearODESolution_neg_shiftedMatrix_iff`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2204_13033

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder Topology MatrixOrder

private lemma sInf_nat_eq_iff {P : ℕ → Prop} (h : ∃ k, P k) {m : ℕ} :
    sInf {k | P k} = m ↔ P m ∧ ∀ j < m, ¬ P j := by
  let ⟨k, hk⟩ := h
  have hmem : P (sInf {k | P k}) := Nat.sInf_mem (s := {k | P k}) ⟨k, hk⟩
  exact ⟨fun hm ↦ ⟨hm ▸ hmem, fun _ hj hjm ↦ hj.not_ge (hm ▸ Nat.sInf_le hjm)⟩,
    fun ⟨hm, hlt⟩ ↦ le_antisymm (Nat.sInf_le hm) (not_lt.mp fun hc ↦ hlt _ hc hmem)⟩

/-! ### 1. Hermitian, Skew-Hermitian, and Dissipativity Bridges -/

section AdjointPartsBasic
variable {n : Type*}

private lemma real_smul_vec_eq_ofReal_smul (r : ℝ) (v : n → ℂ) : r • v = (r : ℂ) • v := by
  ext i; simp [Complex.real_smul]

/-- Expansion of `(selfAdjointPart ℝ A : Matrix n n ℂ)` as `(2⁻¹ : ℝ) • (A + Aᴴ)`. -/
theorem selfAdjointPart_eq_half_smul_add_conjTranspose (A : Matrix n n ℂ) :
    (selfAdjointPart ℝ A : Matrix n n ℂ) = (2⁻¹ : ℝ) • (A + Aᴴ) := by
  change (⅟(2 : ℝ)) • (A + star A) = (2⁻¹ : ℝ) • (A + Aᴴ)
  rw [invOf_eq_inv, star_eq_conjTranspose]

/-- Expansion of `(skewAdjointPart ℝ A : Matrix n n ℂ)` as `(2⁻¹ : ℝ) • (A - Aᴴ)`. -/
theorem skewAdjointPart_eq_half_smul_sub_conjTranspose (A : Matrix n n ℂ) :
    (skewAdjointPart ℝ A : Matrix n n ℂ) = (2⁻¹ : ℝ) • (A - Aᴴ) := by
  change (⅟(2 : ℝ)) • (A - star A) = (2⁻¹ : ℝ) • (A - Aᴴ)
  rw [invOf_eq_inv, star_eq_conjTranspose]

/-- The Hermitian part `(selfAdjointPart ℝ A : Matrix n n ℂ)` is Hermitian. -/
theorem isHermitian_selfAdjointPart (A : Matrix n n ℂ) :
    (selfAdjointPart ℝ A : Matrix n n ℂ).IsHermitian := (selfAdjointPart ℝ A).prop

/-- Conjugate transpose of `(selfAdjointPart ℝ A : Matrix n n ℂ)` leaves it unchanged. -/
theorem conjTranspose_selfAdjointPart (A : Matrix n n ℂ) :
    (selfAdjointPart ℝ A : Matrix n n ℂ)ᴴ = (selfAdjointPart ℝ A : Matrix n n ℂ) :=
  (isHermitian_selfAdjointPart A).eq

/-- Conjugate transpose of `(skewAdjointPart ℝ A : Matrix n n ℂ)` negates it. -/
theorem conjTranspose_skewAdjointPart (A : Matrix n n ℂ) :
    (skewAdjointPart ℝ A : Matrix n n ℂ)ᴴ = -(skewAdjointPart ℝ A : Matrix n n ℂ) :=
  (skewAdjointPart ℝ A).prop

/-- `Ac` is strictly dissipative if `-(selfAdjointPart ℝ Ac : Matrix n n ℂ)` is positive
definite. -/
def IsStrictlyDissipative (Ac : Matrix n n ℂ) : Prop :=
  (-(selfAdjointPart ℝ Ac : Matrix n n ℂ)).PosDef

theorem isStrictlyDissipative_def (Ac : Matrix n n ℂ) :
    IsStrictlyDissipative Ac = (-(selfAdjointPart ℝ Ac : Matrix n n ℂ)).PosDef := rfl

@[simp, grind =] theorem isStrictlyDissipative_iff {Ac : Matrix n n ℂ} :
    IsStrictlyDissipative Ac ↔ (-(selfAdjointPart ℝ Ac : Matrix n n ℂ)).PosDef := Iff.rfl

/-- `Ac` is semi-dissipative if `-(selfAdjointPart ℝ Ac : Matrix n n ℂ)` is positive
semidefinite. -/
def IsSemiDissipative (Ac : Matrix n n ℂ) : Prop :=
  (-(selfAdjointPart ℝ Ac : Matrix n n ℂ)).PosSemidef

theorem isSemiDissipative_def (Ac : Matrix n n ℂ) :
    IsSemiDissipative Ac = (-(selfAdjointPart ℝ Ac : Matrix n n ℂ)).PosSemidef := rfl

@[simp, grind =] theorem isSemiDissipative_iff {Ac : Matrix n n ℂ} :
    IsSemiDissipative Ac ↔ (-(selfAdjointPart ℝ Ac : Matrix n n ℂ)).PosSemidef := Iff.rfl

/-- Every strictly dissipative matrix is semi-dissipative. -/
theorem IsStrictlyDissipative.isSemiDissipative {Ac : Matrix n n ℂ}
    (hAc : IsStrictlyDissipative Ac) : IsSemiDissipative Ac := hAc.posSemidef

end AdjointPartsBasic

section AdjointPartsAccretive
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Real part of `⟪x, A x⟫_ℂ` agrees with the quadratic form of its Hermitian part. -/
theorem re_inner_selfAdjointPart (A : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
    Complex.re ⟪x, (selfAdjointPart ℝ A : Matrix n n ℂ).toEuclideanLin x⟫_ℂ =
      Complex.re ⟪x, A.toEuclideanLin x⟫_ℂ := by
  have h1 : (selfAdjointPart ℝ A : Matrix n n ℂ) = (1 / 2 : ℂ) • (A + Aᴴ) := by
    rw [selfAdjointPart_eq_half_smul_add_conjTranspose, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    norm_num
  rw [h1]; exact (A.re_inner_hermitianPart x).symm

/-- `B` is accretive iff `(selfAdjointPart ℝ B : Matrix n n ℂ)` is positive semidefinite. -/
theorem isAccretive_iff_posSemidef_selfAdjointPart {B : Matrix n n ℂ} :
    B.IsAccretive ↔ (selfAdjointPart ℝ B : Matrix n n ℂ).PosSemidef := by
  rw [isAccretive_iff_posSemidef_add_conjTranspose, selfAdjointPart_eq_half_smul_add_conjTranspose]
  exact ⟨fun h ↦ h.smul (by positivity : (0 : ℝ) ≤ 2⁻¹),
    fun h ↦ by simpa [smul_smul] using h.smul (zero_le_two : (0 : ℝ) ≤ 2)⟩

/-- `C` is strictly accretive (coercive) iff `(selfAdjointPart ℝ C : Matrix n n ℂ)` is positive
definite. -/
theorem isStrictlyAccretive_iff_posDef_selfAdjointPart {C : Matrix n n ℂ} :
    C.IsStrictlyAccretive ↔ (selfAdjointPart ℝ C : Matrix n n ℂ).PosDef := by
  rw [isStrictlyAccretive_iff_posDef_add_conjTranspose,
    selfAdjointPart_eq_half_smul_add_conjTranspose]
  exact ⟨fun h ↦ h.smul (by positivity : (0 : ℝ) < 2⁻¹),
    fun h ↦ by simpa [smul_smul] using h.smul (zero_lt_two : (0 : ℝ) < 2)⟩

/-- `Ac` is semi-dissipative if and only if `-Ac` is accretive. -/
theorem isSemiDissipative_iff_neg_isAccretive {Ac : Matrix n n ℂ} :
    IsSemiDissipative Ac ↔ (-Ac).IsAccretive := by
  rw [isAccretive_iff_posSemidef_selfAdjointPart, map_neg, AddSubgroup.coe_neg,
    isSemiDissipative_iff]

/-- `Ac` is strictly dissipative if and only if `-Ac` is strictly accretive. -/
theorem isStrictlyDissipative_iff_neg_isStrictlyAccretive {Ac : Matrix n n ℂ} :
    IsStrictlyDissipative Ac ↔ (-Ac).IsStrictlyAccretive := by
  rw [isStrictlyAccretive_iff_posDef_selfAdjointPart, map_neg, AddSubgroup.coe_neg,
    isStrictlyDissipative_iff]

end AdjointPartsAccretive

/-! ### 2. Continuous-Time Linear ODEs, Stability, Semi-Dissipativity & Logarithmic Norm -/

section ContinuousTimeODE
variable {n : Type*} [Fintype n] [DecidableEq n]

private def matrixActCLM : Matrix n n ℂ →L[ℝ] EuclideanSpace ℂ n →L[ℝ] EuclideanSpace ℂ n :=
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  LinearMap.mkContinuous₂
    { toFun := fun M ↦
        { toFun := fun v ↦ toEuclideanCLM (𝕜 := ℂ) M v
          map_add' := fun u v ↦ map_add (toEuclideanCLM (𝕜 := ℂ) M) u v
          map_smul' := fun r v ↦ by ext i; simp [Complex.real_smul] }
      map_add' := fun M N ↦ by ext v i; simp
      map_smul' := fun r M ↦ by ext v i; simp [smul_mulVec, Complex.real_smul] }
    1 fun M v ↦ by
      simpa [one_mul, l2_opNorm_toEuclideanCLM] using (toEuclideanCLM (𝕜 := ℂ) M).le_opNorm v

private lemma inner_toEuclideanCLM_conjTranspose (A : Matrix n n ℂ) (u v : EuclideanSpace ℂ n) :
    ⟪u, toEuclideanCLM (𝕜 := ℂ) Aᴴ v⟫_ℂ = ⟪toEuclideanCLM (𝕜 := ℂ) A u, v⟫_ℂ := by
  have hstar : toEuclideanCLM (𝕜 := ℂ) Aᴴ =
      ContinuousLinearMap.adjoint (toEuclideanCLM (𝕜 := ℂ) A) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star]; rfl
  rw [hstar, ContinuousLinearMap.adjoint_inner_right]

private lemma opNorm_le_sum_single (M : Matrix n n ℂ) :
    ‖M‖ ≤ ∑ i : n, ‖toEuclideanCLM (𝕜 := ℂ) M (EuclideanSpace.single i (1 : ℂ))‖ := by
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun v ↦ ?_
  have hv : ∑ i : n, v i • EuclideanSpace.single i (1 : ℂ) = v := by
    ext j; simp [EuclideanSpace.single, Pi.single_apply]
  calc ‖toEuclideanCLM (𝕜 := ℂ) M v‖
      = ‖∑ i : n, v i • toEuclideanCLM (𝕜 := ℂ) M (EuclideanSpace.single i 1)‖ := by
        conv_lhs => rw [← hv]
        rw [map_sum]; simp only [map_smul]
    _ ≤ ∑ i : n, ‖v i‖ * ‖toEuclideanCLM (𝕜 := ℂ) M (EuclideanSpace.single i 1)‖ :=
        (norm_sum_le _ _).trans <| Finset.sum_le_sum fun _ _ ↦ by rw [norm_smul]
    _ ≤ ∑ i : n, ‖v‖ * ‖toEuclideanCLM (𝕜 := ℂ) M (EuclideanSpace.single i 1)‖ :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (PiLp.norm_apply_le v i) (norm_nonneg _)
    _ = (∑ i : n, ‖toEuclideanCLM (𝕜 := ℂ) M (EuclideanSpace.single i 1)‖) * ‖v‖ := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Uniform Euclidean operator-norm boundedness of a matrix family `F` is equivalent to boundedness
of every pointwise trajectory `i ↦ toEuclideanCLM (F i) x₀`. -/
theorem exists_l2_opNorm_le_iff_forall_isBounded {ι : Type*} (F : ι → Matrix n n ℂ) :
    (∃ C : ℝ, ∀ i : ι, ‖F i‖ ≤ C) ↔ ∀ x₀ : EuclideanSpace ℂ n,
      Bornology.IsBounded (Set.range fun i : ι ↦ toEuclideanCLM (𝕜 := ℂ) (F i) x₀) := by
  refine ⟨fun ⟨C, hC⟩ x₀ ↦ isBounded_iff_forall_norm_le.mpr ⟨max 0 C * ‖x₀‖, ?_⟩, fun hS ↦ ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact ((toEuclideanCLM (𝕜 := ℂ) (F i)).le_opNorm x₀).trans (mul_le_mul_of_nonneg_right
      ((l2_opNorm_toEuclideanCLM _).trans_le ((hC i).trans (le_max_right 0 C))) (norm_nonneg _))
  · have hcol (j : n) : ∃ C : ℝ, ∀ i : ι,
        ‖toEuclideanCLM (𝕜 := ℂ) (F i) (EuclideanSpace.single j 1)‖ ≤ C := by
      obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (hS (EuclideanSpace.single j 1))
      exact ⟨C, fun i ↦ hC _ ⟨i, rfl⟩⟩
    choose C hC using hcol
    exact ⟨∑ j : n, C j, fun i ↦
      (opNorm_le_sum_single (F i)).trans (Finset.sum_le_sum fun j _ ↦ hC j i)⟩

/-- Convergence of a matrix family `F` to `0` is equivalent to convergence to `0` of every
pointwise trajectory `a ↦ toEuclideanCLM (F a) x₀`. -/
theorem tendsto_zero_iff_forall_tendsto_toEuclideanCLM_zero {α : Type*} {l : Filter α}
    (F : α → Matrix n n ℂ) :
    Filter.Tendsto F l (nhds 0) ↔ ∀ x₀ : EuclideanSpace ℂ n,
      Filter.Tendsto (fun a ↦ toEuclideanCLM (𝕜 := ℂ) (F a) x₀) l (nhds 0) := by
  refine ⟨fun hlim x₀ ↦ ?_, fun hlim ↦ ?_⟩
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (g := fun a ↦ ‖F a‖ * ‖x₀‖) (fun _ ↦ norm_nonneg _)
      (fun a ↦ by
        have hle := (toEuclideanCLM (𝕜 := ℂ) (F a)).le_opNorm x₀
        rw [l2_opNorm_toEuclideanCLM] at hle; exact hle)
      (by simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hlim).mul_const ‖x₀‖)
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsum (s : Finset n) : Filter.Tendsto (fun a ↦ ∑ i ∈ s,
        ‖toEuclideanCLM (𝕜 := ℂ) (F a) (EuclideanSpace.single i 1)‖) l (nhds 0) := by
      induction s using Finset.induction_on with
      | empty => simp [tendsto_const_nhds]
      | insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        simpa using (tendsto_zero_iff_norm_tendsto_zero.mp (hlim (EuclideanSpace.single i 1))).add
          ih
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun a ↦ opNorm_le_sum_single (F a))
      (hsum Finset.univ)

/-- Right-hand differentiability solution predicate for $x'(t) = A_c x(t)$ on $[0, \infty)$. -/
def IsLinearODESolution (Ac : Matrix n n ℂ) (x : ℝ → EuclideanSpace ℂ n) : Prop :=
  ∀ t ≥ 0, HasDerivWithinAt x (toEuclideanCLM (𝕜 := ℂ) Ac (x t)) (Set.Ici 0) t

theorem isLinearODESolution_def (Ac : Matrix n n ℂ) (x : ℝ → EuclideanSpace ℂ n) :
    IsLinearODESolution Ac x =
      ∀ t ≥ 0, HasDerivWithinAt x (toEuclideanCLM (𝕜 := ℂ) Ac (x t)) (Set.Ici 0) t := rfl

@[simp, grind =] theorem isLinearODESolution_iff {Ac : Matrix n n ℂ} {x : ℝ → EuclideanSpace ℂ n} :
    IsLinearODESolution Ac x ↔
      ∀ t ≥ 0, HasDerivWithinAt x (toEuclideanCLM (𝕜 := ℂ) Ac (x t)) (Set.Ici 0) t := Iff.rfl

/-- Time derivative of the matrix-exponential flow `s ↦ toEuclideanCLM (exp (s • Ac)) x₀`. -/
theorem hasDerivAt_exp_smul_toEuclideanCLM (Ac : Matrix n n ℂ) (x₀ : EuclideanSpace ℂ n) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (s • Ac)) x₀)
      (toEuclideanCLM (𝕜 := ℂ) Ac (toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (t • Ac)) x₀)) t := by
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  let : NormedAlgebra ℚ (Matrix n n ℂ) := TauCeti.normedAlgebraRatOfReal
  have hM :=
    (matrixActCLM (n := n)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' Ac t)
  simpa [matrixActCLM, map_mul] using hM.clm_apply (hasDerivAt_const t x₀)

/-- Every matrix-exponential trajectory `t ↦ toEuclideanCLM (exp (t • Ac)) x₀` solves the ODE. -/
theorem isLinearODESolution_exp_smul (Ac : Matrix n n ℂ) (x₀ : EuclideanSpace ℂ n) :
    IsLinearODESolution Ac (fun t ↦ toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (t • Ac)) x₀) :=
  fun t _ ↦ (hasDerivAt_exp_smul_toEuclideanCLM Ac x₀ t).hasDerivWithinAt

/-- Uniqueness of ODE solutions on $[0, \infty)$: `x t = toEuclideanCLM (exp (t • Ac)) (x 0)`. -/
theorem eq_exp_smul_of_isLinearODESolution {Ac : Matrix n n ℂ} {x : ℝ → EuclideanSpace ℂ n}
    (hx : IsLinearODESolution Ac x) {t : ℝ} (ht : 0 ≤ t) :
    x t = toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (t • Ac)) (x 0) := by
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  let : NormedAlgebra ℚ (Matrix n n ℂ) := TauCeti.normedAlgebraRatOfReal
  let g : ℝ → EuclideanSpace ℂ n := fun s ↦ matrixActCLM (NormedSpace.exp (s • (-Ac))) (x s)
  have hg : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt g 0 (Set.Ici 0) s := fun s hs ↦ by
    have hexp := ((matrixActCLM (n := n)).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_exp_smul_const (-Ac) s)).hasDerivWithinAt (s := Set.Ici 0)
    refine (hexp.clm_apply (hx s hs)).congr_deriv ?_
    apply WithLp.ofLp_injective 2; simp [matrixActCLM]
  have hconst : g t = g 0 := (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero
    (fun s hs ↦ (hg s hs).differentiableWithinAt)
    (fun s hs ↦ by rw [(hg s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 s hs)]; simp)
    ht (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
  have hmul : toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (t • Ac)) (g t) = x t := by
    apply WithLp.ofLp_injective 2; simp [g, matrixActCLM, mulVec_mulVec, smul_neg]
  have hg0 : g 0 = x 0 := by apply WithLp.ofLp_injective 2; simp [g, matrixActCLM]
  rw [← hmul, hconst, hg0]

/-- The ODE system $x'(t) = A_c x(t)$ is (Lyapunov) stable if all solutions are bounded on
$[0, \infty)$. -/
def IsLyapunovStableODE (Ac : Matrix n n ℂ) : Prop :=
  ∀ x : ℝ → EuclideanSpace ℂ n, IsLinearODESolution Ac x → Bornology.IsBounded (x '' Set.Ici 0)

theorem isLyapunovStableODE_def (Ac : Matrix n n ℂ) : IsLyapunovStableODE Ac =
    ∀ x : ℝ → EuclideanSpace ℂ n, IsLinearODESolution Ac x →
      Bornology.IsBounded (x '' Set.Ici 0) := rfl

@[simp, grind =] theorem isLyapunovStableODE_iff {Ac : Matrix n n ℂ} : IsLyapunovStableODE Ac ↔
    ∀ x : ℝ → EuclideanSpace ℂ n, IsLinearODESolution Ac x →
      Bornology.IsBounded (x '' Set.Ici 0) := Iff.rfl

/-- The ODE system $x'(t) = A_c x(t)$ is asymptotically stable if it is Lyapunov stable and all
solutions converge to `0` as `t → ∞`. -/
def IsAsymptoticallyStableODE (Ac : Matrix n n ℂ) : Prop :=
  IsLyapunovStableODE Ac ∧ ∀ x : ℝ → EuclideanSpace ℂ n, IsLinearODESolution Ac x →
    Filter.Tendsto x Filter.atTop (nhds 0)

theorem isAsymptoticallyStableODE_def (Ac : Matrix n n ℂ) :
    IsAsymptoticallyStableODE Ac = (IsLyapunovStableODE Ac ∧
      ∀ x : ℝ → EuclideanSpace ℂ n, IsLinearODESolution Ac x →
        Filter.Tendsto x Filter.atTop (nhds 0)) := rfl

@[simp, grind =] theorem isAsymptoticallyStableODE_iff {Ac : Matrix n n ℂ} :
    IsAsymptoticallyStableODE Ac ↔ IsLyapunovStableODE Ac ∧
      ∀ x : ℝ → EuclideanSpace ℂ n, IsLinearODESolution Ac x →
        Filter.Tendsto x Filter.atTop (nhds 0) := Iff.rfl

/-- `Ac` is Lyapunov stable in continuous time iff
`∃ C : ℝ, ∀ t : ℝ, t ≥ 0 → ‖exp (t • Ac)‖ ≤ C`. -/
theorem isLyapunovStableODE_iff_exists_norm_exp_le {Ac : Matrix n n ℂ} :
    IsLyapunovStableODE Ac ↔ ∃ C : ℝ, ∀ t : ℝ, t ≥ 0 → ‖NormedSpace.exp (t • Ac)‖ ≤ C := by
  have hex :=
    exists_l2_opNorm_le_iff_forall_isBounded (fun t : Set.Ici (0 : ℝ) ↦ NormedSpace.exp (t.1 • Ac))
  simp only [Subtype.forall, Set.mem_Ici] at hex
  refine ⟨fun h ↦ hex.mpr fun x₀ ↦ ?_, fun h x hx ↦ ((hex.mp h) (x 0)).subset ?_⟩
  · convert h _ (isLinearODESolution_exp_smul Ac x₀) using 1; ext y; simp
  · rintro _ ⟨t, ht, rfl⟩; exact ⟨⟨t, ht⟩, (eq_exp_smul_of_isLinearODESolution hx ht).symm⟩

/-- `Ac` is asymptotically stable in continuous time iff `exp (t • Ac) → 0` as `t → ∞`. -/
theorem isAsymptoticallyStableODE_iff_tendsto_exp_zero {Ac : Matrix n n ℂ} :
    IsAsymptoticallyStableODE Ac ↔
      Filter.Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • Ac)) Filter.atTop (nhds 0) := by
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  let : NormedAlgebra ℚ (Matrix n n ℂ) := TauCeti.normedAlgebraRatOfReal
  refine ⟨fun ⟨_, hlim⟩ ↦ (tendsto_zero_iff_forall_tendsto_toEuclideanCLM_zero _).mpr fun x₀ ↦
    hlim _ (isLinearODESolution_exp_smul Ac x₀), fun hlim ↦ ?_⟩
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp
    (tendsto_zero_iff_norm_tendsto_zero.mp hlim) 1 zero_lt_one
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun t : ℝ ↦ ‖NormedSpace.exp (t • Ac)‖) (s := Set.Icc (0 : ℝ) (max 0 T))
    (differentiable_exp_smul_const ℝ Ac).continuous.norm.continuousOn
  refine ⟨isLyapunovStableODE_iff_exists_norm_exp_le.mpr ⟨max K 1, fun t ht ↦ ?_⟩,
    fun x hx ↦ ((tendsto_zero_iff_forall_tendsto_toEuclideanCLM_zero _).mp hlim (x 0)).congr' <|
      (Filter.eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
        (eq_exp_smul_of_isLinearODESolution hx ht).symm⟩
  by_cases htM : t ≤ max 0 T
  · have hk := hK t ⟨ht, htM⟩
    rw [Real.norm_of_nonneg (norm_nonneg _)] at hk; exact hk.trans (le_max_left K 1)
  · have hdist := hT t ((le_max_right 0 T).trans (le_of_not_ge htM))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdist
    exact hdist.le.trans (le_max_right K 1)

/-- Energy derivative along any linear ODE solution on $[0, \infty)$. -/
theorem hasDerivWithinAt_norm_sq_of_isLinearODESolution {Ac : Matrix n n ℂ}
    {x : ℝ → EuclideanSpace ℂ n} (hx : IsLinearODESolution Ac x) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ ‖x s‖ ^ 2)
      (Complex.re ⟪x t, toEuclideanCLM (𝕜 := ℂ) (Acᴴ + Ac) (x t)⟫_ℂ) (Set.Ici 0) t := by
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t ((hx t ht).inner ℂ (hx t ht))
  have hfun : (Complex.reCLM ∘ fun s ↦ ⟪x s, x s⟫_ℂ) = fun s ↦ ‖x s‖ ^ 2 := by
    ext s; simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (x s)
  rw [hfun] at hre; refine hre.congr_deriv ?_
  rw [Complex.reCLM_apply, ← inner_toEuclideanCLM_conjTranspose, map_add,
    add_apply, inner_add_right, add_comm]

/-- For semi-dissipative `Ac`, the Euclidean norm of every linear ODE solution is non-increasing on
`[0, ∞)`. -/
theorem IsSemiDissipative.antitoneOn_norm_of_isLinearODESolution {Ac : Matrix n n ℂ}
    (hAc : IsSemiDissipative Ac) {x : ℝ → EuclideanSpace ℂ n} (hx : IsLinearODESolution Ac x) :
    AntitoneOn (fun t ↦ ‖x t‖) (Set.Ici 0) := by
  have hneg : (-Ac).IsAccretive := isSemiDissipative_iff_neg_isAccretive.mp hAc
  have hderiv_nonpos : ∀ t ∈ interior (Set.Ici (0 : ℝ)),
      Complex.re ⟪x t, toEuclideanCLM (𝕜 := ℂ) (Acᴴ + Ac) (x t)⟫_ℂ ≤ 0 := fun t _ ↦ by
    have hacc : 0 ≤ (⟪x t, toEuclideanCLM (𝕜 := ℂ) (-Ac) (x t)⟫_ℂ).re := by
      have heq : toEuclideanCLM (𝕜 := ℂ) (-Ac) (x t) = (-Ac).toEuclideanLin (x t) := by
        rw [← coe_toEuclideanCLM_eq_toEuclideanLin]; rfl
      rw [heq]; exact isAccretive_iff.mp hneg (x t)
    have hre : Complex.re ⟪x t, toEuclideanCLM (𝕜 := ℂ) (Acᴴ + Ac) (x t)⟫_ℂ =
        -2 * (⟪x t, toEuclideanCLM (𝕜 := ℂ) (-Ac) (x t)⟫_ℂ).re := by
      rw [map_add, add_apply, inner_add_right, inner_toEuclideanCLM_conjTranspose,
        ← inner_conj_symm, map_neg, neg_apply, inner_neg_right, Complex.add_re,
        Complex.conj_re, Complex.neg_re]; ring
    linarith
  have hsq : AntitoneOn (fun s ↦ ‖x s‖ ^ 2) (Set.Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t ht ↦ ((hx t ht).continuousWithinAt.norm).pow 2)
      (fun t ht ↦ (hasDerivWithinAt_norm_sq_of_isLinearODESolution hx
        (interior_subset ht)).mono interior_subset) hderiv_nonpos
  intro a ha b hb hab; nlinarith [hsq ha hb hab, norm_nonneg (x a), norm_nonneg (x b)]

/-- For semi-dissipative `Ac` and `t ≥ 0`, `‖exp (t • Ac)‖ ≤ 1`. -/
theorem IsSemiDissipative.norm_exp_smul_le_one {Ac : Matrix n n ℂ} (hAc : IsSemiDissipative Ac)
    {t : ℝ} (ht : 0 ≤ t) : ‖NormedSpace.exp (t • Ac)‖ ≤ 1 := by
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  have hanti := hAc.antitoneOn_norm_of_isLinearODESolution (isLinearODESolution_exp_smul Ac v)
    (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
  simpa only [zero_smul, NormedSpace.exp_zero, map_one, one_apply_eq_self,
    one_mul] using hanti

/-- Every semi-dissipative continuous-time system is Lyapunov stable. -/
theorem IsSemiDissipative.isLyapunovStableODE {Ac : Matrix n n ℂ} (hAc : IsSemiDissipative Ac) :
    IsLyapunovStableODE Ac :=
  isLyapunovStableODE_iff_exists_norm_exp_le.mpr ⟨1, fun _ ht ↦ hAc.norm_exp_smul_le_one ht⟩

end ContinuousTimeODE

section SpectralAbscissaAndLogarithmicNorm
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The spectral abscissa `α(Ac) = sup {Re(λ) | λ ∈ spectrum ℂ Ac}` of a square complex matrix. -/
def spectralAbscissa (Ac : Matrix n n ℂ) : ℝ := sSup (Complex.re '' spectrum ℂ Ac)

theorem spectralAbscissa_def (Ac : Matrix n n ℂ) :
    spectralAbscissa Ac = sSup (Complex.re '' spectrum ℂ Ac) := rfl

/-- The Euclidean logarithmic norm `μ(Ac) = sup {Re(z) | z ∈ W(Ac)}` of a square complex matrix. -/
def logarithmicNorm (Ac : Matrix n n ℂ) : ℝ := sSup (Complex.re '' Ac.numericalRange)

theorem logarithmicNorm_def (Ac : Matrix n n ℂ) :
    logarithmicNorm Ac = sSup (Complex.re '' Ac.numericalRange) := rfl

variable [Nonempty n]

private lemma maxEigenvalue_congr {A B : Matrix n n ℂ} (h : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) : hA.maxEigenvalue = hB.maxEigenvalue := by
  subst h; rfl

/-- On a nonempty index type, `spectralAbscissa Ac` is the greatest real part of
`spectrum ℂ Ac`. -/
theorem isGreatest_image_re_spectrum_spectralAbscissa (Ac : Matrix n n ℂ) :
    IsGreatest (Complex.re '' spectrum ℂ Ac) (spectralAbscissa Ac) := by
  let : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  have hK : IsCompact (Complex.re '' spectrum ℂ Ac) :=
    (spectrum.isCompact Ac).image Complex.continuous_re
  have hne : (Complex.re '' spectrum ℂ Ac).Nonempty :=
    (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ Ac).image Complex.re
  exact ⟨hK.sSup_mem hne, fun _ hx ↦ le_csSup hK.bddAbove hx⟩

private lemma re_le_spectralAbscissa {Ac : Matrix n n ℂ} {μ : ℂ} (hμ : μ ∈ spectrum ℂ Ac) :
    μ.re ≤ spectralAbscissa Ac :=
  (isGreatest_image_re_spectrum_spectralAbscissa Ac).2 ⟨μ, hμ, rfl⟩

/-- On a nonempty index type, `logarithmicNorm Ac` is attained on `Ac.numericalRange`. -/
theorem isGreatest_image_re_numericalRange_logarithmicNorm (Ac : Matrix n n ℂ) :
    IsGreatest (Complex.re '' Ac.numericalRange) (logarithmicNorm Ac) := by
  have hK : IsCompact (Complex.re '' Ac.numericalRange) :=
    Ac.isCompact_numericalRange.image Complex.continuous_re
  have hne : (Complex.re '' Ac.numericalRange).Nonempty :=
    (numericalRange_nonempty_iff (A := Ac).mpr inferInstance).image Complex.re
  exact ⟨hK.sSup_mem hne, fun _ hx ↦ le_csSup hK.bddAbove hx⟩

/-- Upper quadratic-form bound `Complex.re ⟪x, Ac x⟫_ℂ ≤ logarithmicNorm Ac * ‖x‖ ^ 2`. -/
theorem re_inner_le_logarithmicNorm_mul_norm_sq (Ac : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
    Complex.re ⟪x, Ac.toEuclideanLin x⟫_ℂ ≤ logarithmicNorm Ac * ‖x‖ ^ 2 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u : EuclideanSpace ℂ n := (‖x‖ : ℂ)⁻¹ • x
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
        inv_mul_cancel₀ hpos.ne']
    have hx_eq : x = (‖x‖ : ℂ) • u :=
      (smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hpos.ne') x).symm
    have hmem : Complex.re ⟪u, Ac.toEuclideanLin u⟫_ℂ ≤ logarithmicNorm Ac :=
      (isGreatest_image_re_numericalRange_logarithmicNorm Ac).2
        ⟨_, mem_numericalRange_iff.mpr ⟨u, hu, rfl⟩, rfl⟩
    conv_lhs => rw [hx_eq]
    rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
      ← Complex.ofReal_mul, ← sq, Complex.re_ofReal_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hmem (sq_nonneg _)

/-- `logarithmicNorm Ac` equals the largest eigenvalue of its Hermitian part. -/
theorem logarithmicNorm_eq_maxEigenvalue_selfAdjointPart (Ac : Matrix n n ℂ) :
    logarithmicNorm Ac = (isHermitian_selfAdjointPart Ac).maxEigenvalue := by
  let hH := isHermitian_selfAdjointPart Ac
  refine le_antisymm ?_ ?_
  · obtain ⟨z, hz, hmax⟩ := (isGreatest_image_re_numericalRange_logarithmicNorm Ac).1
    obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff.mp hz
    rw [← hmax, ← re_inner_selfAdjointPart]
    simpa [hx] using hH.re_inner_le_maxEigenvalue_mul_norm_sq x
  · obtain ⟨i, hi⟩ := hH.isGreatest_range_eigenvalues_maxEigenvalue.1
    let u := hH.eigenvectorBasis i
    have hu : ‖u‖ = 1 := hH.eigenvectorBasis.norm_eq_one i
    have hu_ne : u.ofLp ≠ 0 := fun h0 ↦ by simp [WithLp.ofLp_injective 2 h0] at hu
    have heig : (selfAdjointPart ℝ Ac : Matrix n n ℂ) *ᵥ u.ofLp =
        (hH.maxEigenvalue : ℂ) • u.ofLp := by
      rw [← hi, ← real_smul_vec_eq_ofReal_smul]; exact hH.mulVec_eigenvectorBasis i
    obtain ⟨w, hw, hw_eq⟩ :=
      mem_numericalRange_iff.mp (mem_numericalRange_of_mulVec_eq_smul heig hu_ne)
    exact (isGreatest_image_re_numericalRange_logarithmicNorm Ac).2
      ⟨_, mem_numericalRange_iff.mpr ⟨w, hw, rfl⟩,
        by rw [← re_inner_selfAdjointPart, hw_eq, Complex.ofReal_re]⟩

/-- `logarithmicNorm (-B)` equals `-(isHermitian_selfAdjointPart B).minEigenvalue`. -/
theorem logarithmicNorm_neg (B : Matrix n n ℂ) :
    logarithmicNorm (-B) = -(isHermitian_selfAdjointPart B).minEigenvalue := by
  rw [logarithmicNorm_eq_maxEigenvalue_selfAdjointPart]
  have hneg : (selfAdjointPart ℝ (-B) : Matrix n n ℂ) = -(selfAdjointPart ℝ B : Matrix n n ℂ) := by
    rw [map_neg, AddSubgroup.coe_neg]
  rw [maxEigenvalue_congr hneg (isHermitian_selfAdjointPart (-B))
    (isHermitian_selfAdjointPart B).neg, (isHermitian_selfAdjointPart B).maxEigenvalue_neg]

/-- Propagator growth bound: for `t ≥ 0`, `‖exp (t • Ac)‖ ≤ Real.exp (logarithmicNorm Ac * t)`. -/
theorem norm_exp_smul_le_exp_logarithmicNorm_mul (Ac : Matrix n n ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp (t • Ac)‖ ≤ Real.exp (logarithmicNorm Ac * t) := by
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  let : NormedAlgebra ℚ (Matrix n n ℂ) := TauCeti.normedAlgebraRatOfReal
  let μ : ℝ := logarithmicNorm Ac
  let M : Matrix n n ℂ := Ac - (μ : ℂ) • (1 : Matrix n n ℂ)
  have hM : IsSemiDissipative M := by
    rw [isSemiDissipative_iff_neg_isAccretive, isAccretive_iff]; intro x
    have hquad : ⟪x, (-M).toEuclideanLin x⟫_ℂ =
        (μ : ℂ) * ⟪x, x⟫_ℂ - ⟪x, Ac.toEuclideanLin x⟫_ℂ := by
      rw [show -M = (μ : ℂ) • (1 : Matrix n n ℂ) - Ac from neg_sub _ _, map_sub, map_smul,
        toEuclideanLin, toLpLin_one, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        inner_sub_right, inner_smul_right, ← toEuclideanLin]
    rw [hquad, inner_self_eq_norm_sq_to_K]
    change 0 ≤ ((μ : ℂ) * ((‖x‖ : ℂ) ^ 2) - ⟪x, Ac.toEuclideanLin x⟫_ℂ).re
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.sub_re, Complex.ofReal_re]
    linarith [re_inner_le_logarithmicNorm_mul_norm_sq Ac x]
  have hsmul : (μ : ℂ) • (1 : Matrix n n ℂ) = μ • (1 : Matrix n n ℂ) :=
    (RCLike.real_smul_eq_coe_smul (K := ℂ) μ (1 : Matrix n n ℂ)).symm
  have hsplit : t • Ac = (μ * t) • (1 : Matrix n n ℂ) + t • M := by
    simp only [M, hsmul, smul_sub, mul_comm μ t, mul_smul, add_sub_cancel]
  rw [hsplit, Matrix.exp_add_of_commute _ _ ((Commute.one_left (t • M)).smul_left (μ * t)),
    NormedSpace.exp_real_smul_one, Matrix.smul_mul, Matrix.one_mul, norm_smul,
    Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_of_le_one_right (Real.exp_nonneg _) (hM.norm_exp_smul_le_one ht)

/-- Short-time Grönwall bound: `‖x t‖ ≤ Real.exp (logarithmicNorm Ac * t) * ‖x 0‖` for `t ≥ 0`. -/
theorem norm_le_exp_logarithmicNorm_mul_of_isLinearODESolution {Ac : Matrix n n ℂ}
    {x : ℝ → EuclideanSpace ℂ n} (hx : IsLinearODESolution Ac x) {t : ℝ} (ht : 0 ≤ t) :
    ‖x t‖ ≤ Real.exp (logarithmicNorm Ac * t) * ‖x 0‖ := by
  rw [eq_exp_smul_of_isLinearODESolution hx ht]
  exact ((toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (t • Ac))).le_opNorm (x 0)).trans
    (mul_le_mul_of_nonneg_right
      ((l2_opNorm_toEuclideanCLM _).trans_le (norm_exp_smul_le_exp_logarithmicNorm_mul Ac ht))
      (norm_nonneg _))

/-- On a nonempty index type, `Ac` is semi-dissipative iff `logarithmicNorm Ac ≤ 0`. -/
theorem isSemiDissipative_iff_logarithmicNorm_nonpos {Ac : Matrix n n ℂ} :
    IsSemiDissipative Ac ↔ logarithmicNorm Ac ≤ 0 := by
  have hH := isHermitian_selfAdjointPart Ac
  rw [isSemiDissipative_iff, hH.neg.posSemidef_iff_minEigenvalue_nonneg, hH.minEigenvalue_neg,
    logarithmicNorm_eq_maxEigenvalue_selfAdjointPart]
  exact ⟨by intro h; linarith, by intro h; linarith⟩

/-- The spectral abscissa is bounded above by the Euclidean logarithmic norm. -/
theorem spectralAbscissa_le_logarithmicNorm (Ac : Matrix n n ℂ) :
    spectralAbscissa Ac ≤ logarithmicNorm Ac := by
  obtain ⟨μ, hμ, hmax⟩ := (isGreatest_image_re_spectrum_spectralAbscissa Ac).1
  obtain ⟨v, hv, hAv⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  rw [← hmax]
  exact (isGreatest_image_re_numericalRange_logarithmicNorm Ac).2
    ⟨μ, mem_numericalRange_of_mulVec_eq_smul hAv hv, rfl⟩

/-- For a Hermitian matrix `Ac`, its Euclidean logarithmic norm equals its spectral abscissa. -/
theorem logarithmicNorm_eq_spectralAbscissa_of_isHermitian {Ac : Matrix n n ℂ}
    (hAc : Ac.IsHermitian) : logarithmicNorm Ac = spectralAbscissa Ac := by
  refine le_antisymm ?_ (spectralAbscissa_le_logarithmicNorm Ac)
  have hsa : (selfAdjointPart ℝ Ac : Matrix n n ℂ) = Ac :=
    (isSelfAdjoint_iff.mpr hAc).coe_selfAdjointPart_apply ℝ
  obtain ⟨i, hi⟩ := hAc.isGreatest_range_eigenvalues_maxEigenvalue.1
  have hv_norm : ‖hAc.eigenvectorBasis i‖ = 1 := hAc.eigenvectorBasis.norm_eq_one i
  have hv_ne : (hAc.eigenvectorBasis i).ofLp ≠ 0 := fun h0 ↦ by
    simp [WithLp.ofLp_injective 2 h0] at hv_norm
  have hspec : (hAc.maxEigenvalue : ℂ) ∈ spectrum ℂ Ac :=
    mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨(hAc.eigenvectorBasis i).ofLp, hv_ne,
      by rw [← hi, ← real_smul_vec_eq_ofReal_smul]; exact hAc.mulVec_eigenvectorBasis i⟩
  rw [logarithmicNorm_eq_maxEigenvalue_selfAdjointPart,
    maxEigenvalue_congr hsa (isHermitian_selfAdjointPart Ac) hAc]
  simpa using re_le_spectralAbscissa hspec

end SpectralAbscissaAndLogarithmicNorm

/-! ### 3. Hypocoercivity and Shifted Hypocoercivity Definitions -/

section HypocoercivityDefs
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `C` is hypocoercive (positively stable) if every `μ ∈ spectrum ℂ C` satisfies `0 < μ.re`. -/
def IsHypocoercive (C : Matrix n n ℂ) : Prop := ∀ μ ∈ spectrum ℂ C, 0 < μ.re

theorem isHypocoercive_def (C : Matrix n n ℂ) :
    IsHypocoercive C = ∀ μ ∈ spectrum ℂ C, 0 < μ.re := rfl

@[simp, grind =] theorem isHypocoercive_iff {C : Matrix n n ℂ} :
    IsHypocoercive C ↔ ∀ μ ∈ spectrum ℂ C, 0 < μ.re := Iff.rfl

/-- `Ac` is negative hypocoercive if every `μ ∈ spectrum ℂ Ac` satisfies `μ.re < 0`. -/
def IsNegHypocoercive (Ac : Matrix n n ℂ) : Prop := ∀ μ ∈ spectrum ℂ Ac, μ.re < 0

theorem isNegHypocoercive_def (Ac : Matrix n n ℂ) :
    IsNegHypocoercive Ac = ∀ μ ∈ spectrum ℂ Ac, μ.re < 0 := rfl

@[simp, grind =] theorem isNegHypocoercive_iff {Ac : Matrix n n ℂ} :
    IsNegHypocoercive Ac ↔ ∀ μ ∈ spectrum ℂ Ac, μ.re < 0 := Iff.rfl

/-- `Ac` is negative hypocoercive if and only if `-Ac` is hypocoercive. -/
theorem isNegHypocoercive_iff_neg_isHypocoercive {Ac : Matrix n n ℂ} :
    IsNegHypocoercive Ac ↔ IsHypocoercive (-Ac) := by
  rw [isNegHypocoercive_iff, isHypocoercive_iff, ← spectrum.neg_eq]
  exact ⟨fun h μ hμ ↦ by have := h (-μ) (Set.mem_neg.mp hμ); simpa using this,
    fun h μ hμ ↦ by have := h (-μ) (Set.mem_neg.mpr (by simpa using hμ)); simpa using this⟩

/-- Every strictly accretive (coercive) matrix is hypocoercive. -/
theorem isHypocoercive_of_isStrictlyAccretive {C : Matrix n n ℂ} (hC : C.IsStrictlyAccretive) :
    IsHypocoercive C := fun μ hμ ↦ by
  obtain ⟨v, hv, hCv⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff.mp (mem_numericalRange_of_mulVec_eq_smul hCv hv)
  exact isStrictlyAccretive_iff.mp hC x fun h0 ↦ by simp [h0] at hx

/-- Every strictly dissipative matrix is negative hypocoercive. -/
theorem IsStrictlyDissipative.isNegHypocoercive {Ac : Matrix n n ℂ}
    (hAc : IsStrictlyDissipative Ac) : IsNegHypocoercive Ac :=
  isNegHypocoercive_iff_neg_isHypocoercive.mpr
    (isHypocoercive_of_isStrictlyAccretive
      (isStrictlyDissipative_iff_neg_isStrictlyAccretive.mp hAc))

variable [Nonempty n] in
/-- On a nonempty index type, `Ac` is negative hypocoercive iff `spectralAbscissa Ac < 0`. -/
theorem isNegHypocoercive_iff_spectralAbscissa_neg {Ac : Matrix n n ℂ} :
    IsNegHypocoercive Ac ↔ spectralAbscissa Ac < 0 := by
  refine ⟨fun h ↦ ?_, fun h μ hμ ↦ (re_le_spectralAbscissa hμ).trans_lt h⟩
  obtain ⟨μ, hμ, hmax⟩ := (isGreatest_image_re_spectrum_spectralAbscissa Ac).1
  rw [← hmax]; exact h μ hμ

/-- The $m$-th hypocoercivity Gramian sum $T_m(B) = \sum_{j=0}^m B_S^j B_H (B_S^{\mathsf{H}})^j$. -/
def hypocoercivityGram (B : Matrix n n ℂ) (m : ℕ) : Matrix n n ℂ :=
  ∑ j ∈ Finset.range (m + 1), (skewAdjointPart ℝ B : Matrix n n ℂ) ^ j *
    (selfAdjointPart ℝ B : Matrix n n ℂ) * ((skewAdjointPart ℝ B : Matrix n n ℂ)ᴴ) ^ j

theorem hypocoercivityGram_def (B : Matrix n n ℂ) (m : ℕ) : hypocoercivityGram B m =
    ∑ j ∈ Finset.range (m + 1), (skewAdjointPart ℝ B : Matrix n n ℂ) ^ j *
      (selfAdjointPart ℝ B : Matrix n n ℂ) * ((skewAdjointPart ℝ B : Matrix n n ℂ)ᴴ) ^ j := rfl

@[simp, grind =] theorem hypocoercivityGram_zero (B : Matrix n n ℂ) :
    hypocoercivityGram B 0 = (selfAdjointPart ℝ B : Matrix n n ℂ) := by simp [hypocoercivityGram]

/-- The hypocoercivity index `sInf {m : ℕ | (hypocoercivityGram B m).PosDef}` (returning the least
positive-definite horizon when one exists, and `0` otherwise). -/
def hypocoercivityIndex (B : Matrix n n ℂ) : ℕ := sInf {m : ℕ | (hypocoercivityGram B m).PosDef}

theorem hypocoercivityIndex_def (B : Matrix n n ℂ) :
    hypocoercivityIndex B = sInf {m : ℕ | (hypocoercivityGram B m).PosDef} := rfl

/-- When `B` has a positive-definite hypocoercivity Gramian at some horizon, the Gramian at
`hypocoercivityIndex B` is positive definite. -/
theorem hypocoercivityGram_hypocoercivityIndex_posDef {B : Matrix n n ℂ}
    (h : ∃ m : ℕ, (hypocoercivityGram B m).PosDef) :
    (hypocoercivityGram B (hypocoercivityIndex B)).PosDef := ((sInf_nat_eq_iff h).mp rfl).1

/-- Minimality of `hypocoercivityIndex B` below any positive-definite horizon `m`. -/
theorem hypocoercivityIndex_le {B : Matrix n n ℂ} {m : ℕ}
    (hm : (hypocoercivityGram B m).PosDef) : hypocoercivityIndex B ≤ m := Nat.sInf_le hm

/-- Characterization of `hypocoercivityIndex B = m` when a positive-definite horizon exists. -/
theorem hypocoercivityIndex_eq_iff {B : Matrix n n ℂ}
    (h : ∃ k : ℕ, (hypocoercivityGram B k).PosDef) {m : ℕ} : hypocoercivityIndex B = m ↔
      (hypocoercivityGram B m).PosDef ∧ ∀ j < m, ¬ (hypocoercivityGram B j).PosDef :=
  sInf_nat_eq_iff h

end HypocoercivityDefs

section ShiftedHypocoercivity
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

omit [Fintype n] [Nonempty n] in
private lemma isSelfAdjoint_ofReal_smul_one (r : ℝ) :
    IsSelfAdjoint ((r : ℂ) • (1 : Matrix n n ℂ)) := by
  rw [isSelfAdjoint_iff, Matrix.star_eq_conjTranspose, conjTranspose_smul, conjTranspose_one,
    Complex.star_def, Complex.conj_ofReal]

/-- The shifted matrix $\widetilde{B} = B - \lambda_{\min}(B_H) I$ on a nonempty index type. -/
def shiftedMatrix (B : Matrix n n ℂ) : Matrix n n ℂ :=
  B - ((isHermitian_selfAdjointPart B).minEigenvalue : ℂ) • (1 : Matrix n n ℂ)

theorem shiftedMatrix_def (B : Matrix n n ℂ) : shiftedMatrix B =
    B - ((isHermitian_selfAdjointPart B).minEigenvalue : ℂ) • (1 : Matrix n n ℂ) := rfl

/-- Hermitian part of `shiftedMatrix B`. -/
theorem selfAdjointPart_shiftedMatrix (B : Matrix n n ℂ) :
    (selfAdjointPart ℝ (shiftedMatrix B) : Matrix n n ℂ) = (selfAdjointPart ℝ B : Matrix n n ℂ) -
      ((isHermitian_selfAdjointPart B).minEigenvalue : ℂ) • (1 : Matrix n n ℂ) := by
  rw [shiftedMatrix_def, map_sub, AddSubgroup.coe_sub,
    (isSelfAdjoint_ofReal_smul_one _).coe_selfAdjointPart_apply ℝ]

/-- Shifting by a real multiple of the identity leaves `skewAdjointPart ℝ` unchanged. -/
@[simp, grind =] theorem skewAdjointPart_shiftedMatrix_eq (B : Matrix n n ℂ) :
    skewAdjointPart ℝ (shiftedMatrix B) = skewAdjointPart ℝ B := by
  rw [shiftedMatrix_def, map_sub, (isSelfAdjoint_ofReal_smul_one _).skewAdjointPart_apply ℝ,
    sub_zero]

/-- Shifting by a real multiple of the identity leaves the skew-Hermitian matrix part unchanged. -/
@[grind =] theorem skewAdjointPart_shiftedMatrix (B : Matrix n n ℂ) :
    (skewAdjointPart ℝ (shiftedMatrix B) : Matrix n n ℂ) =
      (skewAdjointPart ℝ B : Matrix n n ℂ) :=
  congrArg Subtype.val (skewAdjointPart_shiftedMatrix_eq B)

/-- For every matrix `B` on a nonempty index type, `shiftedMatrix B` is accretive. -/
theorem isAccretive_shiftedMatrix (B : Matrix n n ℂ) : (shiftedMatrix B).IsAccretive := by
  rw [isAccretive_iff]; intro x
  have hle : (isHermitian_selfAdjointPart B).minEigenvalue * ‖x‖ ^ 2 ≤
      (⟪x, (selfAdjointPart ℝ B : Matrix n n ℂ).toEuclideanLin x⟫_ℂ).re :=
    (isHermitian_selfAdjointPart B).minEigenvalue_mul_norm_sq_le_re_inner x
  change 0 ≤ Complex.re ⟪x, (shiftedMatrix B).toEuclideanLin x⟫_ℂ
  rw [← re_inner_selfAdjointPart, selfAdjointPart_shiftedMatrix, map_sub, map_smul,
    toEuclideanLin, toLpLin_one, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    inner_sub_right, inner_smul_right, ← toEuclideanLin, inner_self_eq_norm_sq_to_K]
  change 0 ≤ (⟪x, (selfAdjointPart ℝ B : Matrix n n ℂ).toEuclideanLin x⟫_ℂ -
    ((isHermitian_selfAdjointPart B).minEigenvalue : ℂ) * (‖x‖ : ℂ) ^ 2).re
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.sub_re, Complex.ofReal_re]; linarith

/-- The shifted hypocoercivity index `hypocoercivityIndex (shiftedMatrix B)` of `B` (defaulting to
`0` when `shiftedMatrix B` is not hypocoercive). -/
def shiftedHypocoercivityIndex (B : Matrix n n ℂ) : ℕ := hypocoercivityIndex (shiftedMatrix B)

theorem shiftedHypocoercivityIndex_def (B : Matrix n n ℂ) :
    shiftedHypocoercivityIndex B = hypocoercivityIndex (shiftedMatrix B) := rfl

/-- Trajectory rescaling equivalence (`\eqref{shift}`): `x` solves `x'(t) = -B x(t)` on `[0, ∞)`
if and only if `v(t) = exp(λ_min(B_H) * t) • x(t)` solves `v'(t) = -(shiftedMatrix B) v(t)`. -/
theorem isLinearODESolution_neg_shiftedMatrix_iff (B : Matrix n n ℂ)
    (x : ℝ → EuclideanSpace ℂ n) :
    IsLinearODESolution (-B) x ↔
      IsLinearODESolution (-shiftedMatrix B)
        (fun t ↦ Real.exp ((isHermitian_selfAdjointPart B).minEigenvalue * t) • x t) := by
  let lam : ℝ := (isHermitian_selfAdjointPart B).minEigenvalue
  have hshift_eq : -shiftedMatrix B = -B + ((lam : ℂ) • (1 : Matrix n n ℂ)) := by
    rw [shiftedMatrix_def]; ext i j; simp [lam]; ring
  have hclm_shift (u : EuclideanSpace ℂ n) :
      toEuclideanCLM (𝕜 := ℂ) (-shiftedMatrix B) u =
        toEuclideanCLM (𝕜 := ℂ) (-B) u + lam • u := by
    apply WithLp.ofLp_injective 2
    rw [hshift_eq]
    ext i; simp [Complex.real_smul, smul_mulVec, mul_comm (lam : ℂ)]
  have hclm_rsmul (c : ℝ) (M : Matrix n n ℂ) (u : EuclideanSpace ℂ n) :
      toEuclideanCLM (𝕜 := ℂ) M (c • u) = c • toEuclideanCLM (𝕜 := ℂ) M u := by
    rw [← Complex.coe_smul, map_smul, Complex.coe_smul]
  have hderiv_e (t : ℝ) :
      HasDerivAt (fun s : ℝ ↦ Real.exp (lam * s)) (lam * Real.exp (lam * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul lam).exp
  have hderiv_inv (t : ℝ) :
      HasDerivAt (fun s : ℝ ↦ Real.exp (-(lam * s))) (-lam * Real.exp (-(lam * t))) t := by
    simpa [mul_comm] using (((hasDerivAt_id t).const_mul lam).neg).exp
  refine ⟨fun hx t ht ↦ ?_, fun hv t ht ↦ ?_⟩
  · have hprod := (hderiv_e t).hasDerivWithinAt.smul (hx t ht)
    refine hprod.congr_deriv ?_
    rw [hclm_shift, hclm_rsmul,
      show (lam * Real.exp (lam * t)) • x t = lam • (Real.exp (lam * t) • x t) by
        rw [smul_smul, mul_comm],
      add_comm]
  · have hx_eq :
        (fun s ↦ Real.exp (-(lam * s)) • (Real.exp (lam * s) • x s)) = x := by
      ext s i
      simp only [PiLp.smul_apply, Complex.real_smul]
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
        Complex.ofReal_one, one_mul]
    have hinv_smul (s : ℝ) : Real.exp (-(lam * s)) • (Real.exp (lam * s) • x s) = x s :=
      congr_fun hx_eq s
    have hprod := ((hderiv_inv t).hasDerivWithinAt.smul (hv t ht)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ (hinv_smul s).symm) (hinv_smul t).symm
    refine hprod.congr_deriv ?_
    have hneg_smul :
        (-lam * Real.exp (-(lam * t))) • (Real.exp (lam * t) • x t) = (-lam) • x t := by
      rw [smul_smul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [hclm_shift, smul_add, hclm_rsmul]
    dsimp only
    rw [smul_comm (Real.exp (-(lam * t))) lam, hinv_smul t, hneg_smul, smul_smul,
      show Real.exp (-(lam * t)) * Real.exp (lam * t) = 1 by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero],
      one_smul, add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]

end ShiftedHypocoercivity

end Papers.arxiv_2204_13033

end
