module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph E. Avron, Ari M. Turner, "Homotopy
   of periodic two by two matrices", arXiv:2212.07529 (v1), https://arxiv.org/abs/2212.07529.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07529.Defs

import Mathlib.Tactic.LinearCombination

/-!
# Symmetry Coordinate Translations, Rank-1 Projections, and SSH Example

This module establishes the coordinate-space dictionary and geometric identifications of Avron and
Turner's *Homotopy of periodic two by two matrices* (`arXiv:2212.07529v1`):

- Unitary and complex-conjugation invariance of `traceHalf`, `IsHermitian`, and
  `IsGappedHermitian`, together with explicit Pauli-coordinate transformations under `σ_x`, `σ_y`,
  `σ_z`, and `G_k`.
- Homeomorphisms `{A // IsGappedHermitian A} ≃ₜ {x : ℝ³ // x ≠ 0} × ℝ` and
  `RankOneProj2 ≃ₜ S²` for `2 × 2` rank-1 projections `P = (1 - x̂ · σ) / 2`.
- Equivalence between each of the nontrivial `SymmetryClass` matrix constraints and its explicit
  Bloch-vector `(x, y, z, t)` coordinate form.
- Real-space and momentum-space realization of the site-reflection symmetric SSH model (`ex:srs`).

## Main declarations

- `RankOneProj2`, `rankOneProj2HomeomorphSphere`, `gappedHermitianHomeomorph`: geometric
  identifications with `(ℝ³ \ {0}) × ℝ` and `S²`.
- `satisfiesSymmetry_*_iff`: explicit Bloch-vector characterizations for the symmetry classes.
- `sshSiteReflLattice`, `sshSiteReflLoop`, `sshSiteReflGappedLoop`: the SSH model of Example
  `ex:srs`.

## Source correspondence

- `main.tex`:
  - Section 1 & Section 2.2 (`main.tex:87, 231–254`, `\ref{e:projection}`):
    `RankOneProj2`, `rankOneProj2HomeomorphSphere`, `gappedHermitianHomeomorph`.
  - Section 3 (`\label{s:prelim}`, `\ref{e:trs1}`, `\ref{e:c1}`, `\ref{e:phn}`, `\ref{e:brs}`,
    `\ref{e:com}`, `\ref{ex:srs}`): `satisfiesSymmetry_*_iff`, `sshSiteReflLoop`,
    `sshSiteReflGappedLoop`.
  - Appendix A: composite symmetry coordinate equivalences.

## Formalization Notes

None in this module (the `C_- ∧ Θ_+` coordinate characterization proved here already reveals
`y_k = t_k = 0` and `(x_k, z_k) = (x_{-k}, z_{-k})`, preparing the `HomotopySimple` erratum proof).
-/

public section

namespace Papers.arxiv_2212_07529

open Matrix Complex
open scoped ComplexConjugate

/-! ### Unitary and conjugation invariance of Bloch decompositions -/

theorem traceHalf_neg (A : Matrix (Fin 2) (Fin 2) ℂ) : traceHalf (-A) = -traceHalf A := by
  simp [traceHalf_def, neg_div]

theorem traceHalf_smul_real (c : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    traceHalf (c • A) = c * traceHalf A := by
  simp [traceHalf_def, mul_div_assoc]

theorem traceHalf_conj (A : Matrix (Fin 2) (Fin 2) ℂ) : traceHalf (A.map star) = traceHalf A := by
  simp [traceHalf_def, trace_fin_two]

theorem traceHalf_conj_unitary {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    traceHalf (U * A * star U) = traceHalf A := by
  have hinv : star U * U = 1 := (Matrix.mem_unitaryGroup_iff'.mp hU)
  have htr : (U * A * star U).trace = A.trace := by
    rw [Matrix.trace_mul_cycle U A (star U), hinv, one_mul]
  simp [traceHalf_def, htr]

private lemma isHermitian_smul_real (r : ℝ) {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.IsHermitian) : ((r : ℂ) • A).IsHermitian := by
  ext i j
  have hji : star (A j i) = A i j := by
    simpa [conjTranspose_apply] using congrFun₂ hA i j
  simp [hji]

theorem traceHalf_sigmaX_conj (A : Matrix (Fin 2) (Fin 2) ℂ) :
    traceHalf (sigmaX * A * sigmaX) = traceHalf A := by
  simpa [star_sigmaX] using traceHalf_conj_unitary sigmaX_mem_unitaryGroup A

theorem traceHalf_sigmaY_conj (A : Matrix (Fin 2) (Fin 2) ℂ) :
    traceHalf (sigmaY * A * sigmaY) = traceHalf A := by
  simpa [star_sigmaY] using traceHalf_conj_unitary sigmaY_mem_unitaryGroup A

theorem traceHalf_sigmaZ_conj (A : Matrix (Fin 2) (Fin 2) ℂ) :
    traceHalf (sigmaZ * A * sigmaZ) = traceHalf A := by
  simpa [star_sigmaZ] using traceHalf_conj_unitary sigmaZ_mem_unitaryGroup A

theorem isHermitian_conj_unitary {U : Matrix (Fin 2) (Fin 2) ℂ} {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.IsHermitian) : (U * A * star U).IsHermitian := by
  change (U * A * star U)ᴴ = U * A * star U
  calc
    (U * A * star U)ᴴ = (star U)ᴴ * Aᴴ * Uᴴ := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = U * A * star U := by
      rw [show (star U)ᴴ = U from conjTranspose_conjTranspose U, hA.eq]; rfl

theorem isHermitian_conj_unitary_iff {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) {A : Matrix (Fin 2) (Fin 2) ℂ} :
    (U * A * star U).IsHermitian ↔ A.IsHermitian := by
  refine ⟨fun h ↦ ?_, fun h ↦ isHermitian_conj_unitary h⟩
  have hL : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hconj := isHermitian_conj_unitary (U := star U) h
  have hstar : star (star U) = U := star_star U
  rw [hstar, Matrix.mul_assoc, Matrix.mul_assoc, hL, mul_one, ← Matrix.mul_assoc, hL,
    one_mul] at hconj
  exact hconj

theorem isHermitian_conj_iff {A : Matrix (Fin 2) (Fin 2) ℂ} :
    (A.map star).IsHermitian ↔ A.IsHermitian := by
  constructor
  · intro h
    ext i j
    have hij := congrFun₂ h i j
    simpa [conjTranspose_apply] using congrArg star hij
  · intro h
    ext i j
    have hij := congrFun₂ h i j
    simpa [conjTranspose_apply] using congrArg star hij

theorem isGappedHermitian_unitary_conj_iff {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) {A : Matrix (Fin 2) (Fin 2) ℂ} :
    IsGappedHermitian (U * A * star U) ↔ IsGappedHermitian A := by
  rw [isGappedHermitian_iff_not_scalar, isGappedHermitian_iff_not_scalar,
    isHermitian_conj_unitary_iff hU]
  refine and_congr Iff.rfl ⟨fun h c hc ↦ h c ?_, fun h c hc ↦ h c ?_⟩
  · have hR : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
    rw [hc, Matrix.mul_smul, Matrix.smul_mul, mul_one, hR]
  · have hL : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
    have heq : star U * (U * A * star U) * U = star U * (c • 1) * U := by rw [hc]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hL, mul_one, ← Matrix.mul_assoc, hL, one_mul,
      Matrix.mul_smul, Matrix.smul_mul, mul_one, hL] at heq
    exact heq

theorem isGappedHermitian_conj_iff {A : Matrix (Fin 2) (Fin 2) ℂ} :
    IsGappedHermitian (A.map star) ↔ IsGappedHermitian A := by
  rw [isGappedHermitian_iff, isGappedHermitian_iff, isHermitian_conj_iff, blochVec_conj]
  refine and_congr Iff.rfl ⟨fun h hz ↦ h ?_, fun h hz ↦ h ?_⟩ <;> ext i <;> fin_cases i
  · exact congrFun hz 0
  · simpa using congrArg Neg.neg (congrFun hz 1)
  · exact congrFun hz 2
  · exact congrFun hz 0
  · simpa using congrArg Neg.neg (congrFun hz 1)
  · exact congrFun hz 2

@[simp]
theorem blochVec_sigmaX_conj {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian) :
    blochVec (sigmaX * A * sigmaX) = ![blochVec A 0, -blochVec A 1, -blochVec A 2] := by
  conv_lhs => rw [← pauliDecomp_eq hA]
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one,
    sigmaX_mul_sigmaX, Complex.coe_smul, sigmaX_mul_pauli_mul_sigmaX]
  exact blochVec_pauli_add_smul _ _

@[simp]
theorem blochVec_sigmaY_conj {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian) :
    blochVec (sigmaY * A * sigmaY) = ![-blochVec A 0, blochVec A 1, -blochVec A 2] := by
  conv_lhs => rw [← pauliDecomp_eq hA]
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one,
    sigmaY_mul_sigmaY, Complex.coe_smul, sigmaY_mul_pauli_mul_sigmaY]
  exact blochVec_pauli_add_smul _ _

@[simp]
theorem blochVec_sigmaZ_conj {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian) :
    blochVec (sigmaZ * A * sigmaZ) = ![-blochVec A 0, -blochVec A 1, blochVec A 2] := by
  conv_lhs => rw [← pauliDecomp_eq hA]
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one,
    sigmaZ_mul_sigmaZ, Complex.coe_smul, sigmaZ_mul_pauli_mul_sigmaZ]
  exact blochVec_pauli_add_smul _ _

theorem blochVec_gaugeMatrix_conj (z : Circle) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    blochVec (gaugeMatrix z * A * star (gaugeMatrix z)) =
      ![((z : ℂ) * (A 1 0)).re, ((z : ℂ) * (A 1 0)).im, blochVec A 2] := by
  rw [star_gaugeMatrix]
  have htr : (gaugeMatrix z * A * gaugeMatrix z⁻¹).trace = A.trace := by
    rw [← star_gaugeMatrix]
    have hinv : star (gaugeMatrix z) * gaugeMatrix z = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (gaugeMatrix_mem_unitaryGroup z)
    rw [Matrix.trace_mul_cycle (gaugeMatrix z) A (star (gaugeMatrix z)), hinv, one_mul]
  have h10 : (gaugeMatrix z * A * gaugeMatrix z⁻¹) 1 0 = (z : ℂ) * A 1 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp [gaugeMatrix_apply]
  have h00 : (gaugeMatrix z * A * gaugeMatrix z⁻¹) 0 0 = A 0 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp [gaugeMatrix_apply]
  ext i
  fin_cases i <;> simp [blochVec_apply, h10, h00, htr]

theorem complex_blochXY_gaugeMatrix_conj (z : Circle) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (blochVec (gaugeMatrix z * A * star (gaugeMatrix z)) 0 : ℂ) +
        (blochVec (gaugeMatrix z * A * star (gaugeMatrix z)) 1 : ℂ) * I =
      (z : ℂ) * ((blochVec A 0 : ℂ) + (blochVec A 1 : ℂ) * I) := by
  rw [blochVec_gaugeMatrix_conj]
  have hxy : ((blochVec A 0 : ℂ) + (blochVec A 1 : ℂ) * I) = A 1 0 := by
    simp [blochVec_apply, Complex.re_add_im]
  rw [hxy]
  exact Complex.re_add_im ((z : ℂ) * A 1 0)

/-! ### Homeomorphisms with `(ℝ³ \ {0}) × ℝ` and `S²` -/

/-- A `2 × 2` Hermitian rank-1 orthogonal projection (`Pᴴ = P`, `P^2 = P`, `Tr P = 1`). -/
@[ext]
structure RankOneProj2 : Type where
  /-- The underlying `2 × 2` matrix. -/
  mat : Matrix (Fin 2) (Fin 2) ℂ
  /-- Hermiticity `Pᴴ = P`. -/
  isHermitian : mat.IsHermitian
  /-- Idempotence `P^2 = P`. -/
  mul_self : mat * mat = mat
  /-- Unit trace `Tr P = 1`. -/
  trace_eq_one : mat.trace = 1

noncomputable instance : TopologicalSpace RankOneProj2 :=
  TopologicalSpace.induced RankOneProj2.mat inferInstance

lemma isEmbedding_rankOneProj2_mat :
    Topology.IsEmbedding RankOneProj2.mat :=
  ⟨⟨rfl⟩, fun _ _ h ↦ RankOneProj2.ext h⟩

private lemma dotProduct_blochVec_eq_normSq (A : Matrix (Fin 2) (Fin 2) ℂ) :
    blochVec A ⬝ᵥ blochVec A = ‖blochVecL2 A‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, Fin.sum_univ_three, ← sq, sq_abs]

private lemma pauli_half_proj_mul_self {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    let P : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • (1 - TauCeti.pauli (WithLp.ofLp x))
    P * P = P := by
  intro P
  have hnorm : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
  have hdot : WithLp.ofLp x ⬝ᵥ WithLp.ofLp x = 1 := by
    have hsq : ‖x‖ ^ 2 = WithLp.ofLp x ⬝ᵥ WithLp.ofLp x := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [dotProduct, Fin.sum_univ_three, ← sq, sq_abs]
    rw [hnorm, one_pow] at hsq
    exact hsq.symm
  have hxx : TauCeti.pauli (WithLp.ofLp x) * TauCeti.pauli (WithLp.ofLp x) = 1 := by
    rw [TauCeti.pauli_mul_self, hdot, Complex.ofReal_one, one_smul]
  rw [show P = (1 / 2 : ℂ) • (1 - TauCeti.pauli (WithLp.ofLp x)) from rfl,
    smul_mul_smul_comm, mul_sub, sub_mul, sub_mul, one_mul, mul_one, hxx]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Homeomorphism between `2 × 2` rank-1 Hermitian projections and `S²` (`\ref{e:projection}`). -/
noncomputable def rankOneProj2HomeomorphSphere :
    RankOneProj2 ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 where
  toFun P := ⟨(-2 : ℝ) • blochVecL2 P.mat, by
    have hdec := pauliDecomp_eq P.isHermitian
    have hth : traceHalf P.mat = 1 / 2 := by
      simp [traceHalf_def, P.trace_eq_one]
    have hsq : TauCeti.pauli (blochVec P.mat) +
        (((1 / 4 : ℝ) + blochVec P.mat ⬝ᵥ blochVec P.mat : ℝ) : ℂ) • 1 = P.mat := by
      calc
        TauCeti.pauli (blochVec P.mat) +
            (((1 / 4 : ℝ) + blochVec P.mat ⬝ᵥ blochVec P.mat : ℝ) : ℂ) • 1
          = (TauCeti.pauli (blochVec P.mat) + (traceHalf P.mat : ℂ) • 1) *
              (TauCeti.pauli (blochVec P.mat) + (traceHalf P.mat : ℂ) • 1) := by
            rw [hth, add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
              TauCeti.pauli_mul_self, one_mul, mul_one]
            ext i j
            fin_cases i <;> fin_cases j <;>
              simp [TauCeti.pauli_apply, Complex.ofReal_add] <;> ring
        _ = P.mat * P.mat := by rw [hdec]
        _ = P.mat := P.mul_self
    have htr_eq := (pauliDecomp_unique hsq).2
    rw [hth] at htr_eq
    have hdot : blochVec P.mat ⬝ᵥ blochVec P.mat = 1 / 4 := by linarith
    have hn : ‖blochVecL2 P.mat‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [← dotProduct_blochVec_eq_normSq, hdot]; norm_num
    have hnorm : ‖blochVecL2 P.mat‖ = 1 / 2 := by
      nlinarith [norm_nonneg (blochVecL2 P.mat)]
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, hnorm]
    norm_num⟩
  invFun x :=
    { mat := (1 / 2 : ℂ) • (1 - TauCeti.pauli (WithLp.ofLp (x : EuclideanSpace ℝ (Fin 3))))
      isHermitian := by
        have hhalf : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
        rw [← hhalf]
        exact isHermitian_smul_real (1 / 2) (isHermitian_one.sub (TauCeti.isHermitian_pauli _))
      mul_self := pauli_half_proj_mul_self x.2
      trace_eq_one := by
        rw [trace_smul, trace_sub, trace_one, TauCeti.trace_pauli, sub_zero, smul_eq_mul]
        norm_num }
  left_inv P := by
    apply RankOneProj2.ext
    have hdec := pauliDecomp_eq P.isHermitian
    have hth : traceHalf P.mat = 1 / 2 := by simp [traceHalf_def, P.trace_eq_one]
    have hx : WithLp.ofLp ((-2 : ℝ) • blochVecL2 P.mat) = (-2 : ℝ) • blochVec P.mat := by
      ext i; simp
    dsimp only [Subtype.coe_mk]
    rw [hx]
    conv_rhs => rw [← hdec, hth]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply] <;> ring
  right_inv x := by
    ext i
    have hpi : (1 / 2 : ℂ) • (1 - TauCeti.pauli (WithLp.ofLp (x : EuclideanSpace ℝ (Fin 3)))) =
        TauCeti.pauli ((-1 / 2 : ℝ) • WithLp.ofLp (x : EuclideanSpace ℝ (Fin 3))) +
          ((1 / 2 : ℝ) : ℂ) • 1 := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [TauCeti.pauli_apply] <;> ring
    have hb : blochVec ((1 / 2 : ℂ) • (1 - TauCeti.pauli (WithLp.ofLp
        (x : EuclideanSpace ℝ (Fin 3))))) =
        (-1 / 2 : ℝ) • WithLp.ofLp (x : EuclideanSpace ℝ (Fin 3)) := by
      rw [hpi, Complex.coe_smul, blochVec_pauli_add_smul]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, blochVecL2_apply, hb]
    ring
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact Continuous.const_smul
      (continuous_blochVecL2.comp isEmbedding_rankOneProj2_mat.continuous) (-2 : ℝ)
  continuous_invFun := by
    rw [isEmbedding_rankOneProj2_mat.continuous_iff]
    refine Continuous.const_smul ?_ (1 / 2 : ℂ)
    exact continuous_const.sub ((LinearMap.continuous_of_finiteDimensional TauCeti.pauli).comp
      ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val))

/-- Homeomorphism `{A // IsGappedHermitian A} ≃ₜ {x : ℝ³ // x ≠ 0} × ℝ` (`\ref{s:loops}`). -/
noncomputable def gappedHermitianHomeomorph :
    {A : Matrix (Fin 2) (Fin 2) ℂ // IsGappedHermitian A} ≃ₜ
      {x : EuclideanSpace ℝ (Fin 3) // x ≠ 0} × ℝ where
  toFun A := (⟨blochVecL2 A.1, A.2.blochVecL2_ne_zero⟩, traceHalf A.1)
  invFun xt := ⟨TauCeti.pauli (WithLp.ofLp xt.1.1) + (xt.2 : ℂ) • 1,
    isGappedHermitian_pauli_add_smul.mpr fun h ↦
      xt.1.2 (WithLp.ofLp_injective 2 (by simpa using h))⟩
  left_inv A := Subtype.ext (by
    dsimp only
    rw [show WithLp.ofLp (blochVecL2 A.1) = blochVec A.1 by ext i; simp]
    exact pauliDecomp_eq A.2.isHermitian)
  right_inv xt := by
    ext i
    · simp [Complex.coe_smul]
    · simp [Complex.coe_smul]
  continuous_toFun :=
    (Continuous.subtype_mk (continuous_blochVecL2.comp continuous_subtype_val) _).prodMk
      (continuous_traceHalf.comp continuous_subtype_val)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous fun xt : {x : EuclideanSpace ℝ (Fin 3) // x ≠ 0} × ℝ ↦
        TauCeti.pauli (WithLp.ofLp xt.1.1) :=
      (LinearMap.continuous_of_finiteDimensional TauCeti.pauli).comp
        ((PiLp.continuous_ofLp 2 _).comp (continuous_subtype_val.comp continuous_fst))
    have h2 : Continuous fun xt : {x : EuclideanSpace ℝ (Fin 3) // x ≠ 0} × ℝ ↦
        (xt.2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
      (Complex.continuous_ofReal.comp continuous_snd).smul continuous_const
    exact h1.add h2

/-! ### Bloch-vector coordinate characterizations for all symmetry classes -/

private lemma complex_xy_eq_iff {a b c d : ℝ} :
    (a : ℂ) + (b : ℂ) * I = (c : ℂ) + (d : ℂ) * I ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, add_zero,
      Complex.add_im, Complex.mul_im, mul_one, zero_add] at hre him
    exact ⟨hre, him⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private lemma gapped_hermitian_eq_iff_blochVec_traceHalf {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    A = B ↔ blochVec A = blochVec B ∧ traceHalf A = traceHalf B := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨hx, ht⟩
    rw [← pauliDecomp_eq hA, ← pauliDecomp_eq hB, hx, ht]

theorem satisfiesSymmetry_thetaPlus_iff {H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)}
    (hH : ∀ z, (H z).IsHermitian) :
    SatisfiesSymmetry .thetaPlus H ↔
      ∀ z, blochVec (H z) 0 = blochVec (H z⁻¹) 0 ∧
           blochVec (H z) 1 = -blochVec (H z⁻¹) 1 ∧
           blochVec (H z) 2 = blochVec (H z⁻¹) 2 ∧
           traceHalf (H z) = traceHalf (H z⁻¹) := by
  rw [satisfiesSymmetry_thetaPlus]
  refine forall_congr' fun z ↦ ?_
  rw [gapped_hermitian_eq_iff_blochVec_traceHalf (hH z) (isHermitian_conj_iff.mpr (hH z⁻¹)),
    blochVec_conj, traceHalf_conj]
  constructor
  · intro ⟨hx, ht⟩
    exact ⟨congrFun hx 0, congrFun hx 1, congrFun hx 2, ht⟩
  · rintro ⟨h0, h1, h2, ht⟩
    refine ⟨?_, ht⟩
    ext i; fin_cases i <;> assumption

theorem satisfiesSymmetry_thetaMinus_iff {H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)}
    (hH : ∀ z, (H z).IsHermitian) :
    SatisfiesSymmetry .thetaMinus H ↔
      ∀ z, blochVec (H z) = -blochVec (H z⁻¹) ∧ traceHalf (H z) = traceHalf (H z⁻¹) := by
  rw [satisfiesSymmetry_thetaMinus]
  refine forall_congr' fun z ↦ ?_
  have hconj : ((H z⁻¹).map star).IsHermitian := isHermitian_conj_iff.mpr (hH z⁻¹)
  rw [gapped_hermitian_eq_iff_blochVec_traceHalf (hH z)
    (by simpa [star_sigmaY] using isHermitian_conj_unitary (U := sigmaY) hconj),
    blochVec_sigmaY_conj hconj, blochVec_conj, traceHalf_sigmaY_conj, traceHalf_conj]
  constructor
  · rintro ⟨hx, ht⟩
    refine ⟨?_, ht⟩
    ext i; fin_cases i
    · simpa using congrFun hx 0
    · simpa using congrFun hx 1
    · simpa using congrFun hx 2
  · rintro ⟨hx, ht⟩
    refine ⟨?_, ht⟩
    ext i; fin_cases i
    · simpa using congrFun hx 0
    · simpa using congrFun hx 1
    · simpa using congrFun hx 2

theorem satisfiesSymmetry_cPlus_iff {H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)}
    (hH : ∀ z, (H z).IsHermitian) :
    SatisfiesSymmetry .cPlus H ↔
      ∀ z, blochVec (H z) 0 = blochVec (H z⁻¹) 0 ∧
           blochVec (H z) 1 = -blochVec (H z⁻¹) 1 ∧
           blochVec (H z) 2 = -blochVec (H z⁻¹) 2 ∧
           traceHalf (H z) = -traceHalf (H z⁻¹) := by
  rw [satisfiesSymmetry_cPlus]
  refine forall_congr' fun z ↦ ?_
  have hconj : ((H z⁻¹).map star).IsHermitian := isHermitian_conj_iff.mpr (hH z⁻¹)
  have hr : (-(sigmaZ * (H z⁻¹).map star * sigmaZ)).IsHermitian := by
    refine IsHermitian.neg ?_
    simpa [star_sigmaZ] using isHermitian_conj_unitary (U := sigmaZ) hconj
  rw [gapped_hermitian_eq_iff_blochVec_traceHalf (hH z) hr, blochVec_neg,
    blochVec_sigmaZ_conj hconj, blochVec_conj, traceHalf_neg,
    traceHalf_sigmaZ_conj, traceHalf_conj]
  constructor
  · rintro ⟨hx, ht⟩
    exact ⟨by simpa using congrFun hx 0, by simpa using congrFun hx 1,
      by simpa using congrFun hx 2, ht⟩
  · rintro ⟨h0, h1, h2, ht⟩
    refine ⟨?_, ht⟩
    ext i; fin_cases i <;> simp [h0, h1, h2]

theorem satisfiesSymmetry_cMinus_iff {H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)}
    (hH : ∀ z, (H z).IsHermitian) :
    SatisfiesSymmetry .cMinus H ↔
      ∀ z, blochVec (H z) = blochVec (H z⁻¹) ∧ traceHalf (H z) = -traceHalf (H z⁻¹) := by
  rw [satisfiesSymmetry_cMinus]
  refine forall_congr' fun z ↦ ?_
  have hconj : ((H z⁻¹).map star).IsHermitian := isHermitian_conj_iff.mpr (hH z⁻¹)
  have hr : (-(sigmaY * (H z⁻¹).map star * sigmaY)).IsHermitian := by
    refine IsHermitian.neg ?_
    simpa [star_sigmaY] using isHermitian_conj_unitary (U := sigmaY) hconj
  rw [gapped_hermitian_eq_iff_blochVec_traceHalf (hH z) hr, blochVec_neg,
    blochVec_sigmaY_conj hconj, blochVec_conj, traceHalf_neg,
    traceHalf_sigmaY_conj, traceHalf_conj]
  constructor
  · rintro ⟨hx, ht⟩
    refine ⟨?_, ht⟩
    ext i; fin_cases i
    · simpa using congrFun hx 0
    · simpa using congrFun hx 1
    · simpa using congrFun hx 2
  · rintro ⟨hx, ht⟩
    refine ⟨?_, ht⟩
    ext i; fin_cases i
    · simpa using congrFun hx 0
    · simpa using congrFun hx 1
    · simpa using congrFun hx 2

theorem satisfiesSymmetry_bondRefl_iff {H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)}
    (hH : ∀ z, (H z).IsHermitian) :
    SatisfiesSymmetry .bondRefl H ↔
      ∀ z, blochVec (H z) 0 = blochVec (H z⁻¹) 0 ∧
           blochVec (H z) 1 = -blochVec (H z⁻¹) 1 ∧
           blochVec (H z) 2 = -blochVec (H z⁻¹) 2 ∧
           traceHalf (H z) = traceHalf (H z⁻¹) := by
  rw [satisfiesSymmetry_bondRefl]
  refine forall_congr' fun z ↦ ?_
  have hr : (sigmaX * H z⁻¹ * sigmaX).IsHermitian := by
    simpa [star_sigmaX] using isHermitian_conj_unitary (U := sigmaX) (hH z⁻¹)
  rw [gapped_hermitian_eq_iff_blochVec_traceHalf (hH z) hr,
    blochVec_sigmaX_conj (hH z⁻¹), traceHalf_sigmaX_conj]
  constructor
  · rintro ⟨hx, ht⟩
    exact ⟨congrFun hx 0, congrFun hx 1, congrFun hx 2, ht⟩
  · rintro ⟨h0, h1, h2, ht⟩
    refine ⟨?_, ht⟩
    ext i; fin_cases i <;> simp [h0, h1, h2]

theorem satisfiesSymmetry_siteRefl_iff {H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)}
    (hH : ∀ z, (H z).IsHermitian) :
    SatisfiesSymmetry .siteRefl H ↔
      ∀ z, (blochVec (H z) 0 : ℂ) + (blochVec (H z) 1 : ℂ) * I =
             (z : ℂ) * ((blochVec (H z⁻¹) 0 : ℂ) + (blochVec (H z⁻¹) 1 : ℂ) * I) ∧
           blochVec (H z) 2 = blochVec (H z⁻¹) 2 ∧
           traceHalf (H z) = traceHalf (H z⁻¹) := by
  rw [satisfiesSymmetry_siteRefl]
  refine forall_congr' fun z ↦ ?_
  have hr : (gaugeMatrix z * H z⁻¹ * star (gaugeMatrix z)).IsHermitian :=
    isHermitian_conj_unitary (hH z⁻¹)
  rw [gapped_hermitian_eq_iff_blochVec_traceHalf (hH z) hr,
    traceHalf_conj_unitary (gaugeMatrix_mem_unitaryGroup z)]
  constructor
  · intro ⟨hx, ht⟩
    have hxy := complex_blochXY_gaugeMatrix_conj z (H z⁻¹)
    rw [← hx] at hxy
    have h2 : blochVec (H z) 2 = blochVec (H z⁻¹) 2 := by
      have := congrFun hx 2
      rwa [blochVec_gaugeMatrix_conj] at this
    exact ⟨hxy, h2, ht⟩
  · rintro ⟨hxy, h2, ht⟩
    refine ⟨?_, ht⟩
    have hxy' := complex_blochXY_gaugeMatrix_conj z (H z⁻¹)
    rw [← hxy'] at hxy
    obtain ⟨h0, h1⟩ := complex_xy_eq_iff.mp hxy
    ext i; fin_cases i
    · exact h0
    · exact h1
    · dsimp; rwa [blochVec_gaugeMatrix_conj]

theorem satisfiesSymmetry_chiral_iff {H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)}
    (hH : ∀ z, (H z).IsHermitian) :
    SatisfiesSymmetry .chiral H ↔
      ∀ z, blochVec (H z) 2 = 0 ∧ traceHalf (H z) = 0 := by
  rw [satisfiesSymmetry_chiral]
  refine forall_congr' fun z ↦ ?_
  have hr : (-(sigmaZ * H z * sigmaZ)).IsHermitian := by
    refine IsHermitian.neg ?_
    simpa [star_sigmaZ] using isHermitian_conj_unitary (U := sigmaZ) (hH z)
  rw [gapped_hermitian_eq_iff_blochVec_traceHalf (hH z) hr, blochVec_neg,
    blochVec_sigmaZ_conj (hH z), traceHalf_neg, traceHalf_sigmaZ_conj]
  constructor
  · rintro ⟨hx, ht⟩
    have h2 : blochVec (H z) 2 = -blochVec (H z) 2 := by simpa using congrFun hx 2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h2, ht⟩
    refine ⟨?_, by linarith⟩
    ext i; fin_cases i <;> simp [h2]

theorem satisfiesSymmetry_bondThetaPlus_iff {H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)}
    (hH : ∀ z, (H z).IsHermitian) :
    SatisfiesSymmetry .bondThetaPlus H ↔ ∀ z, blochVec (H z) 2 = 0 := by
  rw [satisfiesSymmetry_bondThetaPlus]
  refine forall_congr' fun z ↦ ?_
  have hconj : ((H z).map star).IsHermitian := isHermitian_conj_iff.mpr (hH z)
  have hr : (sigmaX * (H z).map star * sigmaX).IsHermitian := by
    simpa [star_sigmaX] using isHermitian_conj_unitary (U := sigmaX) hconj
  rw [gapped_hermitian_eq_iff_blochVec_traceHalf (hH z) hr,
    blochVec_sigmaX_conj hconj, blochVec_conj, traceHalf_sigmaX_conj, traceHalf_conj]
  constructor
  · rintro ⟨hx, _⟩
    have h2 : blochVec (H z) 2 = -blochVec (H z) 2 := by simpa using congrFun hx 2
    linarith
  · intro h2
    refine ⟨?_, rfl⟩
    ext i; fin_cases i <;> simp [h2]

theorem satisfiesSymmetry_siteThetaPlus_iff {H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)}
    (hH : ∀ z, (H z).IsHermitian) :
    SatisfiesSymmetry .siteThetaPlus H ↔
      ∀ z, (blochVec (H z) 0 : ℂ) + (blochVec (H z) 1 : ℂ) * I =
        (z : ℂ) * ((blochVec (H z) 0 : ℂ) - (blochVec (H z) 1 : ℂ) * I) := by
  rw [satisfiesSymmetry_siteThetaPlus]
  refine forall_congr' fun z ↦ ?_
  have hconj : ((H z).map star).IsHermitian := isHermitian_conj_iff.mpr (hH z)
  have hr : (gaugeMatrix z * (H z).map star * star (gaugeMatrix z)).IsHermitian :=
    isHermitian_conj_unitary hconj
  rw [gapped_hermitian_eq_iff_blochVec_traceHalf (hH z) hr,
    traceHalf_conj_unitary (gaugeMatrix_mem_unitaryGroup z), traceHalf_conj]
  constructor
  · intro ⟨hx, _⟩
    have hxy := complex_blochXY_gaugeMatrix_conj z ((H z).map star)
    rw [← hx, blochVec_conj] at hxy
    simpa [sub_eq_add_neg, mul_neg] using hxy
  · intro hxy
    refine ⟨?_, rfl⟩
    have hxy' := complex_blochXY_gaugeMatrix_conj z ((H z).map star)
    rw [blochVec_conj] at hxy'
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_neg,
      neg_mul, ← sub_eq_add_neg] at hxy'
    rw [← hxy'] at hxy
    obtain ⟨h0, h1⟩ := complex_xy_eq_iff.mp hxy
    ext i; fin_cases i
    · exact h0
    · exact h1
    · change blochVec (H z) 2 = blochVec (gaugeMatrix z * (H z).map star * star (gaugeMatrix z)) 2
      rw [blochVec_gaugeMatrix_conj]
      exact (congrFun (blochVec_conj (H z)) 2).symm

theorem satisfiesSymmetry_siteAndThetaPlus_iff {H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)}
    (hH : ∀ z, (H z).IsHermitian) :
    SatisfiesSymmetry .siteAndThetaPlus H ↔
      ∀ z, blochVec (H z) 2 = blochVec (H z⁻¹) 2 ∧
           traceHalf (H z) = traceHalf (H z⁻¹) ∧
           blochVec (H z) 0 = blochVec (H z⁻¹) 0 ∧
           blochVec (H z) 1 = -blochVec (H z⁻¹) 1 ∧
           (blochVec (H z) 0 : ℂ) + (blochVec (H z) 1 : ℂ) * I =
             (z : ℂ) * ((blochVec (H z) 0 : ℂ) - (blochVec (H z) 1 : ℂ) * I) := by
  rw [satisfiesSymmetry_siteAndThetaPlus, satisfiesSymmetry_siteRefl_iff hH,
    satisfiesSymmetry_thetaPlus_iff hH]
  constructor
  · rintro ⟨hS, hT⟩ z
    obtain ⟨hxy, h2, ht⟩ := hS z
    obtain ⟨hx0, hx1, _, _⟩ := hT z
    have hx1' : blochVec (H z⁻¹) 1 = -blochVec (H z) 1 := by linarith
    rw [← hx0, hx1'] at hxy
    refine ⟨h2, ht, hx0, hx1, ?_⟩
    simpa [sub_eq_add_neg] using hxy
  · intro h
    refine ⟨fun z ↦ ?_, fun z ↦ ?_⟩
    · obtain ⟨h2, ht, hx0, hx1, hxy⟩ := h z
      refine ⟨?_, h2, ht⟩
      rw [hxy, ← hx0, hx1]
      push_cast
      ring
    · obtain ⟨h2, ht, hx0, hx1, _⟩ := h z
      exact ⟨hx0, hx1, h2, ht⟩

theorem satisfiesSymmetry_bondAndThetaPlus_iff {H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)}
    (hH : ∀ z, (H z).IsHermitian) :
    SatisfiesSymmetry .bondAndThetaPlus H ↔
      ∀ z, blochVec (H z) 2 = 0 ∧
           blochVec (H z) 0 = blochVec (H z⁻¹) 0 ∧
           blochVec (H z) 1 = -blochVec (H z⁻¹) 1 ∧
           traceHalf (H z) = traceHalf (H z⁻¹) := by
  rw [satisfiesSymmetry_bondAndThetaPlus, satisfiesSymmetry_bondRefl_iff hH,
    satisfiesSymmetry_thetaPlus_iff hH]
  constructor
  · rintro ⟨hB, hT⟩ z
    obtain ⟨hx0, hx1, hz2, ht⟩ := hB z
    obtain ⟨_, _, hz2', _⟩ := hT z
    exact ⟨by linarith, hx0, hx1, ht⟩
  · intro h
    refine ⟨fun z ↦ ?_, fun z ↦ ?_⟩ <;> obtain ⟨hz2, hx0, hx1, ht⟩ := h z <;>
      have hz2' := (h z⁻¹).1
    · exact ⟨hx0, hx1, by linarith, ht⟩
    · exact ⟨hx0, hx1, by linarith, ht⟩

theorem satisfiesSymmetry_cPlusAndThetaPlus_iff {H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)}
    (hH : ∀ z, (H z).IsHermitian) :
    SatisfiesSymmetry .cPlusAndThetaPlus H ↔
      ∀ z, blochVec (H z) 2 = 0 ∧
           traceHalf (H z) = 0 ∧
           blochVec (H z) 0 = blochVec (H z⁻¹) 0 ∧
           blochVec (H z) 1 = -blochVec (H z⁻¹) 1 := by
  rw [satisfiesSymmetry_cPlusAndThetaPlus, satisfiesSymmetry_cPlus_iff hH,
    satisfiesSymmetry_thetaPlus_iff hH]
  constructor
  · rintro ⟨hC, hT⟩ z
    obtain ⟨hx0, hx1, hz2, ht⟩ := hC z
    obtain ⟨_, _, hz2', ht'⟩ := hT z
    exact ⟨by linarith, by linarith, hx0, hx1⟩
  · intro h
    refine ⟨fun z ↦ ?_, fun z ↦ ?_⟩ <;> obtain ⟨hz2, ht, hx0, hx1⟩ := h z <;>
      have hinv := h z⁻¹
    · exact ⟨hx0, hx1, by linarith, by linarith⟩
    · exact ⟨hx0, hx1, by linarith, by linarith⟩

theorem satisfiesSymmetry_cMinusAndThetaPlus_iff {H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)}
    (hH : ∀ z, (H z).IsHermitian) :
    SatisfiesSymmetry .cMinusAndThetaPlus H ↔
      ∀ z, blochVec (H z) 1 = 0 ∧
           traceHalf (H z) = 0 ∧
           blochVec (H z) 0 = blochVec (H z⁻¹) 0 ∧
           blochVec (H z) 2 = blochVec (H z⁻¹) 2 := by
  rw [satisfiesSymmetry_cMinusAndThetaPlus, satisfiesSymmetry_cMinus_iff hH,
    satisfiesSymmetry_thetaPlus_iff hH]
  constructor
  · rintro ⟨hC, hT⟩ z
    obtain ⟨hx, ht⟩ := hC z
    obtain ⟨hx0, hx1, hz2, ht'⟩ := hT z
    have hy : blochVec (H z) 1 = blochVec (H z⁻¹) 1 := congrFun hx 1
    exact ⟨by linarith, by linarith, hx0, hz2⟩
  · intro h
    refine ⟨fun z ↦ ?_, fun z ↦ ?_⟩ <;> obtain ⟨hy, ht, hx0, hz2⟩ := h z <;>
      have hinv := h z⁻¹
    · refine ⟨?_, by linarith⟩
      ext i; fin_cases i <;> dsimp
      · exact hx0
      · linarith
      · exact hz2
    · exact ⟨hx0, by linarith, hz2, by linarith⟩

/-! ### Example `ex:srs`: site-reflection symmetric SSH model -/

/-- Real-space lattice Hamiltonian for the SSH model with alternating hopping `1` and staggered
on-site potential `v` (`\ref{ex:srs}`). -/
noncomputable def sshSiteReflLattice (v : ℝ) : LatticeHamiltonian where
  coeff b a j :=
    if b = 0 ∧ a = 0 ∧ j = 0 then (v : ℂ)
    else if b = 1 ∧ a = 1 ∧ j = 0 then -(v : ℂ)
    else if b = 0 ∧ a = 1 ∧ (j = 0 ∨ j = 1) then 1
    else if b = 1 ∧ a = 0 ∧ (j = 0 ∨ j = -1) then 1
    else 0
  selfAdj b a j := by
    (fin_cases b <;> fin_cases a <;>
      by_cases hj0 : j = 0 <;> by_cases hj1 : j = 1 <;> by_cases hjm : j = -1 <;>
        simp [hj0, hj1, hjm])
    omega
  summable b a := by
    refine summable_of_ne_finset_zero (s := ({-1, 0, 1} : Finset ℤ)) fun j hj ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    fin_cases b <;> fin_cases a <;> simp [hj.1, hj.2.1, hj.2.2]

/-- The momentum-space Bloch Hamiltonian `!![v, 1 + e^{-ik}; 1 + e^{ik}, -v]` of the SSH model
(`\ref{ex:srs}`). -/
noncomputable def sshSiteReflLoop (v : ℝ) : C(Circle, Matrix (Fin 2) (Fin 2) ℂ) where
  toFun z := !![(v : ℂ), 1 + (z : ℂ)⁻¹; 1 + (z : ℂ), -(v : ℂ)]
  continuous_toFun := by
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · exact continuous_const
    · exact continuous_const.add (continuous_subtype_val.inv₀ Circle.coe_ne_zero)
    · exact continuous_const.add continuous_subtype_val
    · exact continuous_const

@[simp]
theorem sshSiteReflLoop_apply (v : ℝ) (z : Circle) :
    sshSiteReflLoop v z = !![(v : ℂ), 1 + (z : ℂ)⁻¹; 1 + (z : ℂ), -(v : ℂ)] := by
  unfold sshSiteReflLoop; rfl

theorem blochMatrix_sshSiteReflLattice (v : ℝ) :
    blochMatrix (sshSiteReflLattice v) = sshSiteReflLoop v := by
  ext z b a
  rw [blochMatrix_apply, sshSiteReflLoop_apply]
  have hts : (∑' j : ℤ, (sshSiteReflLattice v).coeff b a j * ((z ^ (-j) : Circle) : ℂ)) =
      ∑ j ∈ ({-1, 0, 1} : Finset ℤ),
        (sshSiteReflLattice v).coeff b a j * ((z ^ (-j) : Circle) : ℂ) := by
    refine tsum_eq_sum fun j hj ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    fin_cases b <;> fin_cases a <;>
      simp [sshSiteReflLattice, hj.1, hj.2.1, hj.2.2]
  rw [hts]
  fin_cases b <;> fin_cases a <;>
    simp [sshSiteReflLattice, Finset.sum_insert, Finset.sum_singleton, add_comm]

theorem isHermitian_sshSiteReflLoop (v : ℝ) (z : Circle) :
    (sshSiteReflLoop v z).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sshSiteReflLoop_apply, ← starRingEnd_apply, ← Circle.coe_inv_eq_conj, Circle.coe_inv]

theorem isGappedBlochLoop_sshSiteReflLoop {v : ℝ} (hv : v ≠ 0) :
    IsGappedBlochLoop (sshSiteReflLoop v) := by
  rw [isGappedBlochLoop_def]
  intro z
  refine (isGappedHermitian_iff _).mpr ⟨isHermitian_sshSiteReflLoop v z, fun h ↦ hv ?_⟩
  have h2 := congrFun h 2
  simpa [blochVec_apply, sshSiteReflLoop_apply, trace_fin_two] using h2

theorem satisfiesSymmetry_sshSiteReflLoop (v : ℝ) :
    SatisfiesSymmetry .siteRefl (sshSiteReflLoop v) := by
  rw [satisfiesSymmetry_siteRefl]
  intro z
  have hz : (z : ℂ) * (z : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (Circle.coe_ne_zero z)
  rw [star_gaugeMatrix]
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, gaugeMatrix_apply, sshSiteReflLoop_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Circle.coe_inv, inv_inv]
  fin_cases i <;> fin_cases j
  · simp
  · simp [add_mul, add_comm]
  · simp [mul_add, add_comm]
  · simp only [Fin.mk_one, Fin.isValue]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one]
    have : (0 * (v : ℂ) + (z : ℂ) * (1 + (z : ℂ)⁻¹)) * 0 +
        (0 * (1 + (z : ℂ)) + (z : ℂ) * -(v : ℂ)) * (z : ℂ)⁻¹ = -(v : ℂ) := by
      calc (0 * (v : ℂ) + (z : ℂ) * (1 + (z : ℂ)⁻¹)) * 0 +
            (0 * (1 + (z : ℂ)) + (z : ℂ) * -(v : ℂ)) * (z : ℂ)⁻¹
          = -(v : ℂ) * ((z : ℂ) * (z : ℂ)⁻¹) := by ring
        _ = -(v : ℂ) := by rw [hz, mul_one]
    exact this.symm

/-- The SSH model with staggered potential `0 < v` as a `GappedSymmLoop .siteRefl`
(`\ref{ex:srs}`). -/
noncomputable def sshSiteReflGappedLoop {v : ℝ} (hv : 0 < v) : GappedSymmLoop .siteRefl where
  toContinuousMap := sshSiteReflLoop v
  isGapped := isGappedBlochLoop_sshSiteReflLoop hv.ne'
  satisfies := satisfiesSymmetry_sshSiteReflLoop v

@[simp]
theorem sshSiteReflGappedLoop_toContinuousMap {v : ℝ} (hv : 0 < v) :
    (sshSiteReflGappedLoop hv).toContinuousMap = sshSiteReflLoop v := by
  unfold sshSiteReflGappedLoop; rfl

end Papers.arxiv_2212_07529
