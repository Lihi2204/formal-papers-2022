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

public import Papers.arxiv_2204_13033.FiltrationGramian

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Short-Time Propagator Asymptotics for Hypocoercive and Shifted-Hypocoercive Systems

Coordinate-free Schur-complement spectral asymptotics and short-time Euclidean operator-norm
expansions of `NormedSpace.exp ((-t) • B)` for `arXiv:2204.13033v2` (`AAM-2022-HCIndex_rev.tex`),
proved under standard Lean axioms.

## Main declarations

- Variational Schur-complement asymptotics and short-time decay coefficient:
  `exists_rescaledLimitGram_variational_and_defect_asymptotic`, `shortTimeDecayCoeff`,
  `shortTimeDecayCoeff_pos`, `hasShortTimeDecay_norm_exp_neg_smul`,
  `eq_shortTimeDecayCoeff`, `two_mul_shortTimeDecayCoeff_le_re_inner_rescaledLimitGram`,
  `exists_re_inner_rescaledLimitGram_eq_two_mul_shortTimeDecayCoeff`.
- Short-time propagator asymptotics, `ε`-scaling disproof & sharp repair, and shifted decay:
  `prop_ode_short_a`, `counterexample_prop_ode_short_b_unrestricted`, `prop_ode_short_b`,
  `cor_mB_shc_decay`.

## Source correspondence

- `arXiv:2204.13033v2`, `\eqref{short-t-decay}`, `\eqref{th:HC-decay:epsilon}`,
  `\eqref{mB:short-t-decay}`:
  `prop_ode_short_a`, `counterexample_prop_ode_short_b_unrestricted`, `prop_ode_short_b`,
  `cor_mB_shc_decay`.

## Formalization Notes

- Proposition 2.12(b) (`\label{th:HC-decay:b}`, lines 725–734 of `arXiv:2204.13033v2`) states for
  `B = ε A + C` (`ε ∈ ℝ`) without restricting `A` to be skew-Hermitian and `C` to be Hermitian
  positive semidefinite that if `ε A + C` is hypocoercive for `ε ≠ 0`, then its short-time decay
  coefficient satisfies `0 < c₂ ε^(2 m_HC) ≤ c_ε ≤ c₁ ε^(2 m_HC)`. When `A = i I₂` and
  `C = ![![0, -1], ![1, 1]]`, `ε A + C` is accretive and hypocoercive of index `1` for every `ε`,
  yet `‖exp (-t (ε A + C))‖ = ‖exp (-t C)‖` is independent of `ε`
  (`counterexample_prop_ode_short_b_unrestricted`). Imposing the paper's intended Hamiltonian
  splitting `Aᴴ = -A` and `C.PosSemidef` yields the sharp identity and two-sided bound in
  `prop_ode_short_b`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2204_13033

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder Topology MatrixOrder

/-! ### 1. Coordinate-Free Schur Complement and Variational Defect Asymptotics -/

section SchurAsymptotics
variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
private lemma starProjection_orthogonal_eq_zero_of_mem (U : Submodule ℂ (EuclideanSpace ℂ n))
    {x : EuclideanSpace ℂ n} (hx : x ∈ U) : Uᗮ.starProjection x = 0 := by
  rw [starProjection_eq_zero_iff_mem_orthogonal, Submodule.orthogonal_orthogonal]; exact hx

private lemma toEuclideanLin_mul_apply (A B : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  rw [← toEuclideanCLM_apply, ← toEuclideanCLM_apply, ← toEuclideanCLM_apply, map_mul]; rfl

private lemma toEuclideanLin_smul_apply (c : ℂ) (A : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
    (c • A).toEuclideanLin x = c • A.toEuclideanLin x := by
  apply WithLp.ofLp_injective 2
  change (c • A) *ᵥ x.ofLp = c • (A *ᵥ x.ofLp)
  exact smul_mulVec c A x.ofLp

private lemma posDef_schurBlockA [Nonempty n] (U : Submodule ℂ (EuclideanSpace ℂ n))
    {Q : Matrix n n ℂ} (hQ : Q.PosDef) : (schurBlockA U Q).PosDef := by
  refine posDef_of_re_inner_pos (isHermitian_schurBlockA U hQ.isHermitian) fun y hy ↦ ?_
  let u := Uᗮ.starProjection y
  let v := U.starProjection y
  have huv : v + u = y := U.starProjection_add_starProjection_orthogonal y
  rw [schurBlockA_def, map_add, LinearMap.add_apply, inner_add_right, Complex.add_re,
    inner_projMat_mul_left_right, inner_projMat_self]
  have hQ_u : hQ.isHermitian.minEigenvalue * ‖u‖ ^ 2 ≤
      Complex.re ⟪u, Q.toEuclideanLin u⟫_ℂ :=
    hQ.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner u
  change 0 < Complex.re ⟪u, Q.toEuclideanLin u⟫_ℂ + ‖v‖ ^ 2
  rcases eq_or_ne u 0 with hu0 | hu_ne
  · have hv_ne : v ≠ 0 := fun hv0 ↦ hy (by rw [← huv, hu0, hv0, add_zero])
    have hQu0 : Complex.re ⟪u, Q.toEuclideanLin u⟫_ℂ = 0 := by simp [hu0]
    nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hv_ne)]
  · nlinarith [mul_pos hQ.minEigenvalue_pos (sq_pos_of_pos (norm_pos_iff.mpr hu_ne)),
      sq_nonneg ‖v‖]

private lemma eigvec_mem_of_schurExt [Nonempty n] (U : Submodule ℂ (EuclideanSpace ℂ n))
    (hU_ne : U ≠ ⊥) {S : Matrix n n ℂ} (hS : S.IsHermitian)
    (hMS : projMat Uᗮ * S = 0) {μ : ℝ} (hlt : ‖S‖ < μ) :
    let hExt : (S + (μ : ℂ) • projMat Uᗮ).IsHermitian :=
      hS.add (by
        rw [IsHermitian, conjTranspose_smul, (isHermitian_projMat Uᗮ).eq,
          Complex.star_def, Complex.conj_ofReal])
    hExt.minEigenvalue < μ ∧
      ∃ v ∈ U, ‖v‖ = 1 ∧ S.toEuclideanLin v = (hExt.minEigenvalue : ℂ) • v ∧
        Complex.re ⟪v, S.toEuclideanLin v⟫_ℂ = hExt.minEigenvalue := by
  intro hExt
  obtain ⟨w₀, hw₀U, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU_ne
  have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_ne
  let u₀ : EuclideanSpace ℂ n := (‖w₀‖ : ℂ)⁻¹ • w₀
  have hu₀U : u₀ ∈ U := U.smul_mem _ hw₀U
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hw₀_pos.le,
      inv_mul_cancel₀ hw₀_pos.ne']
  have hu₀_orth : Uᗮ.starProjection u₀ = 0 := starProjection_orthogonal_eq_zero_of_mem U hu₀U
  have hmin_le_S : hExt.minEigenvalue ≤ ‖S‖ := by
    have hq := hExt.minEigenvalue_mul_norm_sq_le_re_inner u₀
    have hact : (S + (μ : ℂ) • projMat Uᗮ).toEuclideanLin u₀ = S.toEuclideanLin u₀ := by
      rw [map_add, LinearMap.add_apply, toEuclideanLin_smul_apply, projMat_toEuclideanLin,
        hu₀_orth, smul_zero, add_zero]
    rw [hu₀_norm, one_pow, mul_one, hact] at hq
    refine hq.trans ((le_abs_self _).trans ((Complex.abs_re_le_norm _).trans ?_))
    exact (norm_inner_le_norm _ _).trans (by
      rw [hu₀_norm, one_mul]
      simpa [l2_opNorm_toEuclideanCLM, hu₀_norm] using (toEuclideanCLM (𝕜 := ℂ) S).le_opNorm u₀)
  have hmin_lt : hExt.minEigenvalue < μ := hmin_le_S.trans_lt hlt
  obtain ⟨i, hi⟩ := hExt.isLeast_range_eigenvalues_minEigenvalue.1
  let v := hExt.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hExt.eigenvectorBasis.norm_eq_one i
  have hv_eig : (S + (μ : ℂ) • projMat Uᗮ).toEuclideanLin v = (hExt.minEigenvalue : ℂ) • v := by
    rw [← hi]; exact hExt.toEuclideanLin_eigenvectorBasis i
  have hv_orth : Uᗮ.starProjection v = 0 := by
    have hact := congrArg (projMat Uᗮ).toEuclideanLin hv_eig
    have hmul : projMat Uᗮ * (S + (μ : ℂ) • projMat Uᗮ) = (μ : ℂ) • projMat Uᗮ := by
      rw [Matrix.mul_add, hMS, zero_add, Matrix.mul_smul, projMat_mul_self]
    rw [← toEuclideanLin_mul_apply, hmul, toEuclideanLin_smul_apply, LinearMap.map_smul,
      projMat_toEuclideanLin] at hact
    have hsub : ((μ - hExt.minEigenvalue : ℝ) : ℂ) • Uᗮ.starProjection v = 0 := by
      rw [Complex.ofReal_sub, sub_smul, hact, sub_self]
    exact (smul_eq_zero.mp hsub).resolve_left
      (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hmin_lt.ne'))
  have hvU : v ∈ U := by
    have hsum := U.starProjection_add_starProjection_orthogonal v
    rw [hv_orth, add_zero] at hsum
    exact hsum ▸ Submodule.starProjection_apply_mem U v
  have hvS : S.toEuclideanLin v = (hExt.minEigenvalue : ℂ) • v := by
    have hv_eig' := hv_eig
    rw [map_add, LinearMap.add_apply, toEuclideanLin_smul_apply, projMat_toEuclideanLin,
      hv_orth, smul_zero, add_zero] at hv_eig'
    exact hv_eig'
  have hv_re : Complex.re ⟪v, S.toEuclideanLin v⟫_ℂ = hExt.minEigenvalue := by
    rw [hvS, inner_smul_right, inner_self_eq_norm_sq_to_K, hv_norm]; simp
  exact ⟨hmin_lt, v, hvU, hv_norm, hvS, hv_re⟩

private lemma schurCoupling_mem_orthogonal (U : Submodule ℂ (EuclideanSpace ℂ n))
    (Q : Matrix n n ℂ) (v : EuclideanSpace ℂ n) :
    (schurCoupling U Q).toEuclideanLin v ∈ Uᗮ := by
  have hM : projMat Uᗮ * schurCoupling U Q = schurCoupling U Q := by
    simp only [schurCoupling_def, schurInvA_def, ← Matrix.mul_assoc, projMat_mul_self]
  have heq : Uᗮ.starProjection ((schurCoupling U Q).toEuclideanLin v) =
      (schurCoupling U Q).toEuclideanLin v := by
    rw [← projMat_toEuclideanLin, ← toEuclideanLin_mul_apply, hM]
  exact heq ▸ Submodule.starProjection_apply_mem Uᗮ _

private lemma schurCoupling_kill (U : Submodule ℂ (EuclideanSpace ℂ n)) (Q : Matrix n n ℂ)
    {v : EuclideanSpace ℂ n} (hv : v ∈ U) :
    (projMat Uᗮ + schurCoupling U Q).toEuclideanLin
        (v - (schurCoupling U Q).toEuclideanLin v) = 0 ∧
      U.starProjection (v - (schurCoupling U Q).toEuclideanLin v) = v := by
  let g := (schurCoupling U Q).toEuclideanLin v
  have hg_orth : g ∈ Uᗮ := schurCoupling_mem_orthogonal U Q v
  have hv_p : U.starProjection v = v := Submodule.starProjection_eq_self_iff.mpr hv
  have hv_o : Uᗮ.starProjection v = 0 := starProjection_orthogonal_eq_zero_of_mem U hv
  have hg_p : U.starProjection g = 0 :=
    (starProjection_eq_zero_iff_mem_orthogonal U).mpr hg_orth
  have hg_o : Uᗮ.starProjection g = g := Submodule.starProjection_eq_self_iff.mpr hg_orth
  have hcg : (schurCoupling U Q).toEuclideanLin g = 0 := by
    rw [schurCoupling_def, toEuclideanLin_mul_apply, projMat_toEuclideanLin, hg_p, map_zero]
  refine ⟨?_, by rw [map_sub, hv_p, hg_p, sub_zero]⟩
  rw [map_add, LinearMap.add_apply, map_sub, map_sub, projMat_toEuclideanLin,
    projMat_toEuclideanLin, hv_o, hg_o, hcg]
  change (0 - g) + (g - 0) = 0; abel

private lemma l2_opNorm_schurComp_sub_le [Nonempty n] (U : Submodule ℂ (EuclideanSpace ℂ n))
    {Q₀ Q : Matrix n n ℂ} (hA₀ : (schurBlockA U Q₀).PosDef) (hQ : Q.IsHermitian)
    {C_Q t : ℝ} (hCQ : 0 ≤ C_Q) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hQ_diff : ‖Q - Q₀‖ ≤ C_Q * t)
    (hsmall : C_Q * t ≤ (1 / 2) * hA₀.isHermitian.minEigenvalue) :
    let α₀ := hA₀.isHermitian.minEigenvalue
    let M_Q := ‖Q₀‖ + C_Q
    (schurBlockA U Q).PosDef ∧
    ‖schurCoupling U Q‖ ≤ 2 * α₀⁻¹ * M_Q ∧
    ‖schurComp U Q - schurComp U Q₀‖ ≤
      (C_Q + C_Q * (2 * α₀⁻¹) * M_Q + ‖Q₀‖ * (2 / α₀ ^ 2 * C_Q) * M_Q +
        ‖Q₀‖ * ‖schurInvA U Q₀‖ * C_Q) * t := by
  intro α₀ M_Q
  have hα₀ : 0 < α₀ := hA₀.minEigenvalue_pos
  have hQ_rev : ‖Q₀ - Q‖ ≤ C_Q * t := by rwa [norm_sub_rev]
  have hproj_wrap (V : Submodule ℂ (EuclideanSpace ℂ n)) (X : Matrix n n ℂ) :
      ‖projMat V * X * projMat V‖ ≤ ‖X‖ := by
    refine ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
      (norm_nonneg _))).trans ?_
    calc ‖projMat V‖ * ‖X‖ * ‖projMat V‖
        ≤ 1 * ‖X‖ * 1 := mul_le_mul (mul_le_mul (l2_opNorm_projMat_le_one _) le_rfl
            (norm_nonneg _) zero_le_one) (l2_opNorm_projMat_le_one _) (norm_nonneg _)
            (by positivity)
      _ = ‖X‖ := by ring
  have h3 (X Y Z : Matrix n n ℂ) : ‖X * Y * Z‖ ≤ ‖X‖ * ‖Y‖ * ‖Z‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
  have hQt_norm : ‖Q‖ ≤ M_Q := by
    have htri := norm_add_le Q₀ (Q - Q₀); rw [add_sub_cancel] at htri
    exact htri.trans (by nlinarith)
  have hA_diff : ‖schurBlockA U Q₀ - schurBlockA U Q‖ ≤ C_Q * t := by
    have heq : schurBlockA U Q₀ - schurBlockA U Q = projMat Uᗮ * (Q₀ - Q) * projMat Uᗮ := by
      simp only [schurBlockA_def, add_sub_add_right_eq_sub, Matrix.mul_sub, Matrix.sub_mul]
    rw [heq]; exact (hproj_wrap Uᗮ _).trans hQ_rev
  have hA_sub : ‖schurBlockA U Q₀ - schurBlockA U Q‖ ≤ (1 / 2) * α₀ := hA_diff.trans hsmall
  have hA_pos : (schurBlockA U Q).PosDef :=
    hA₀.posDef_of_l2_opNorm_sub_le (isHermitian_schurBlockA U hQ) (by norm_num) hA_sub
  have hR_norm : ‖schurInvA U Q‖ ≤ 2 * α₀⁻¹ :=
    (hproj_wrap Uᗮ _).trans ((hA₀.l2_opNorm_inv_le_of_l2_opNorm_sub_le
      (isHermitian_schurBlockA U hQ) (by norm_num) hA_sub).trans_eq (by
        change (((1 - 1 / 2) * α₀)⁻¹) = 2 * α₀⁻¹; field_simp; ring))
  have hR_diff : ‖schurInvA U Q - schurInvA U Q₀‖ ≤ (2 / α₀ ^ 2 * C_Q) * t := by
    have heq : schurInvA U Q - schurInvA U Q₀ =
        projMat Uᗮ * ((schurBlockA U Q)⁻¹ - (schurBlockA U Q₀)⁻¹) * projMat Uᗮ := by
      simp only [schurInvA_def, Matrix.mul_sub, Matrix.sub_mul]
    rw [heq]
    refine (hproj_wrap Uᗮ _).trans ((hA₀.l2_opNorm_inv_sub_inv_le
      (isHermitian_schurBlockA U hQ) (by norm_num) hA_sub).trans ?_)
    have hden : (1 - (1 / 2 : ℝ)) * α₀ ^ 2 = α₀ ^ 2 / 2 := by ring
    change ‖schurBlockA U Q₀ - schurBlockA U Q‖ / ((1 - 1 / 2) * α₀ ^ 2) ≤ _
    rw [hden]
    exact (div_le_div_of_nonneg_right hA_diff (by positivity)).trans_eq (by field_simp)
  have hG_norm : ‖schurCoupling U Q‖ ≤ 2 * α₀⁻¹ * M_Q := by
    rw [schurCoupling_def]
    exact (h3 _ _ _).trans ((mul_le_mul (mul_le_mul hR_norm hQt_norm (norm_nonneg _)
      (by positivity)) (l2_opNorm_projMat_le_one _) (norm_nonneg _) (by positivity)).trans_eq
      (mul_one _))
  refine ⟨hA_pos, hG_norm, ?_⟩
  let R_t := schurInvA U Q
  let R₀ := schurInvA U Q₀
  have htel : Q * R_t * Q - Q₀ * R₀ * Q₀ =
      (Q - Q₀) * R_t * Q + Q₀ * (R_t - R₀) * Q + Q₀ * R₀ * (Q - Q₀) := by noncomm_ring
  have heq : schurComp U Q - schurComp U Q₀ = projMat U * (Q - Q₀) * projMat U -
      projMat U * (Q * R_t * Q - Q₀ * R₀ * Q₀) * projMat U := by
    simp only [schurComp_def, R_t, R₀, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
  rw [heq]; refine (norm_sub_le _ _).trans ?_
  have hb0 : ‖projMat U * (Q - Q₀) * projMat U‖ ≤ C_Q * t := (hproj_wrap U _).trans hQ_diff
  have hb1 : ‖(Q - Q₀) * R_t * Q‖ ≤ C_Q * (2 * α₀⁻¹) * M_Q * t :=
    (h3 _ _ _).trans ((mul_le_mul (mul_le_mul hQ_diff hR_norm (norm_nonneg _) (by positivity))
      hQt_norm (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have hb2 : ‖Q₀ * (R_t - R₀) * Q‖ ≤ ‖Q₀‖ * (2 / α₀ ^ 2 * C_Q) * M_Q * t :=
    (h3 _ _ _).trans ((mul_le_mul (mul_le_mul le_rfl hR_diff (norm_nonneg _) (norm_nonneg _))
      hQt_norm (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have hb3 : ‖Q₀ * R₀ * (Q - Q₀)‖ ≤ ‖Q₀‖ * ‖R₀‖ * C_Q * t :=
    (h3 _ _ _).trans ((mul_le_mul_of_nonneg_left hQ_diff (by positivity)).trans_eq (by ring))
  have hbtel : ‖projMat U * (Q * R_t * Q - Q₀ * R₀ * Q₀) * projMat U‖ ≤
      (C_Q * (2 * α₀⁻¹) * M_Q + ‖Q₀‖ * (2 / α₀ ^ 2 * C_Q) * M_Q + ‖Q₀‖ * ‖R₀‖ * C_Q) * t := by
    refine (hproj_wrap U _).trans ?_
    rw [htel]
    have htri1 := norm_add_le ((Q - Q₀) * R_t * Q + Q₀ * (R_t - R₀) * Q) (Q₀ * R₀ * (Q - Q₀))
    have htri2 := norm_add_le ((Q - Q₀) * R_t * Q) (Q₀ * (R_t - R₀) * Q)
    linarith
  linarith

private lemma minEigenvalue_dissipationDefect_bounds_of_pos [Nonempty n]
    {B : Matrix n n ℂ} (hB : B.IsAccretive) {m : ℕ} (hm : (hypocoercivityGram B m).PosDef)
    {t μ γ₀ lam_t C_G : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hlam_t_nonneg : 0 ≤ lam_t) (hCG : 0 ≤ C_G)
    (hQt_pos : (rescaledPosGram B m t).PosDef)
    (hQt_min : (1 / 2) * γ₀ ≤ hQt_pos.isHermitian.minEigenvalue)
    (hAt_pos : (schurBlockA (filtrationLayer B m) (rescaledPosGram B m t)).PosDef)
    (hGt_norm : ‖schurCoupling (filtrationLayer B m) (rescaledPosGram B m t)‖ ≤ C_G)
    (hExt_t_herm : (schurComp (filtrationLayer B m) (rescaledPosGram B m t) +
      (μ : ℂ) • projMat (filtrationLayer B m)ᗮ).IsHermitian)
    (hlam_eq : hExt_t_herm.minEigenvalue = lam_t)
    (hv_ex : ∃ v_t ∈ filtrationLayer B m, ‖v_t‖ = 1 ∧
      Complex.re ⟪v_t, (schurComp (filtrationLayer B m)
        (rescaledPosGram B m t)).toEuclideanLin v_t⟫_ℂ = lam_t)
    (ht_sq : 2 * lam_t * t ^ 2 ≤ γ₀ / 2) :
    lam_t * t ^ (2 * m + 1) * (1 - 2 * C_G ^ 2 * t ^ 2) ≤
      (isHermitian_dissipationDefect B t).minEigenvalue ∧
    (isHermitian_dissipationDefect B t).minEigenvalue ≤ lam_t * t ^ (2 * m + 1) := by
  let W := filtrationLayer B m
  let Q_t := rescaledPosGram B m t
  let S_t := schurComp W Q_t
  let D_t := filtrationScaleCLM B m (fun j ↦ ((t ^ j : ℝ) : ℂ))
  let H_t := filtrationScaleCLM B m (fun j ↦ if j < m then ((t ^ (m - j) : ℝ) : ℂ) else 0)
  have hD_on_W {w : EuclideanSpace ℂ n} (hw : w ∈ W) : D_t w = ((t ^ m : ℝ) : ℂ) • w := by
    dsimp only [D_t]
    rw [filtrationScaleCLM_apply, Finset.sum_eq_single ⟨m, Nat.lt_succ_self m⟩]
    · rw [Submodule.starProjection_eq_self_iff.mpr hw]
    · intro j _ hjm
      have h0 : (filtrationLayer B j).starProjection w = 0 :=
        (starProjection_eq_zero_iff_mem_orthogonal _).mpr
          ((filtrationLayer_pairwise_ortho B (Fin.val_ne_of_ne hjm)).symm hw)
      rw [h0, smul_zero]
    · intro hm_mem; exact absurd (Finset.mem_univ _) hm_mem
  have hH_mem_orth (y : EuclideanSpace ℂ n) : H_t y ∈ Wᗮ := by
    rw [← starProjection_eq_zero_iff_mem_orthogonal]
    have h := starProjection_filtrationScaleCLM_apply B m
      (fun j ↦ if j < m then ((t ^ (m - j) : ℝ) : ℂ) else 0) ⟨m, Nat.lt_succ_self m⟩ y
    change W.starProjection (H_t y) = (if m < m then ((t ^ (m - m) : ℝ) : ℂ) else 0) •
      W.starProjection y at h
    simpa using h
  have hDH_on_orth {u : EuclideanSpace ℂ n} (hu : u ∈ Wᗮ) :
      D_t (H_t u) = ((t ^ m : ℝ) : ℂ) • u := by
    dsimp only [D_t, H_t]
    rw [filtrationScaleCLM_apply_filtrationScaleCLM, filtrationScaleCLM_apply]
    conv_rhs => rw [← eq_sum_starProjection_filtrationLayer_of_posDef hB hm u]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ j.2) with hjm | hjeq
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hjm h, ← Complex.ofReal_mul, ← pow_add,
        Nat.add_sub_of_le hjm.le]
    · obtain rfl : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hjeq
      have h0 : W.starProjection u = 0 := (starProjection_eq_zero_iff_mem_orthogonal W).mpr hu
      simp [show (filtrationLayer B m).starProjection u = 0 from h0]
  have hD_mem_orth {u : EuclideanSpace ℂ n} (hu : u ∈ Wᗮ) : D_t u ∈ Wᗮ := by
    rw [← starProjection_eq_zero_iff_mem_orthogonal]
    have h := starProjection_filtrationScaleCLM_apply B m
      (fun j ↦ ((t ^ j : ℝ) : ℂ)) ⟨m, Nat.lt_succ_self m⟩ u
    have hu0 : W.starProjection u = 0 := (starProjection_eq_zero_iff_mem_orthogonal W).mpr hu
    change W.starProjection (D_t u) = ((t ^ m : ℝ) : ℂ) • W.starProjection u at h
    rw [h, hu0, smul_zero]
  have hH_norm (y : EuclideanSpace ℂ n) : ‖H_t y‖ ≤ t * ‖y‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [norm_sq_filtrationScaleCLM, mul_pow,
      norm_sq_eq_sum_starProjection_filtrationLayer_of_posDef hB hm y, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    by_cases hjm : (j : ℕ) < m
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hjm h, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg ht0.le _)]
      have hp : t ^ (m - (j : ℕ)) ≤ t ^ 1 :=
        pow_le_pow_of_le_one ht0.le ht1 (Nat.succ_le_of_lt (Nat.sub_pos_of_lt hjm))
      rw [pow_one] at hp
      exact (sq_le_sq₀ (pow_nonneg ht0.le _) ht0.le).mpr hp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjm, norm_zero, zero_pow two_ne_zero]; positivity
  have hD_lower_orth {z : EuclideanSpace ℂ n} (hz : z ∈ Wᗮ) :
      t ^ (2 * m) * ‖z‖ ^ 2 ≤ t ^ 2 * ‖D_t z‖ ^ 2 := by
    rw [norm_sq_filtrationScaleCLM,
      norm_sq_eq_sum_starProjection_filtrationLayer_of_posDef hB hm z,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ j.2) with hjm | hjeq
    · rw [← mul_assoc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ht0.le _)]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hsq : (t ^ m) ^ 2 ≤ (t ^ ((j : ℕ) + 1)) ^ 2 :=
        (sq_le_sq₀ (pow_nonneg ht0.le _) (pow_nonneg ht0.le _)).mpr
          (pow_le_pow_of_le_one ht0.le ht1 hjm)
      calc t ^ (2 * m) = (t ^ m) ^ 2 := by rw [← pow_mul, mul_comm]
        _ ≤ (t ^ ((j : ℕ) + 1)) ^ 2 := hsq
        _ = t ^ 2 * (t ^ (j : ℕ)) ^ 2 := by rw [pow_succ t (j : ℕ), mul_pow]; ring
    · obtain rfl : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hjeq
      have hz0 : W.starProjection z = 0 := (starProjection_eq_zero_iff_mem_orthogonal W).mpr hz
      simp [show (filtrationLayer B m).starProjection z = 0 from hz0]
  let u_min := (isHermitian_dissipationDefect B t).minEigenvalue
  have hu_min_nonneg : 0 ≤ u_min :=
    (isHermitian_dissipationDefect B t).posSemidef_iff_minEigenvalue_nonneg.mp
      (posSemidef_dissipationDefect hB ht0.le)
  refine ⟨?_, ?_⟩
  · obtain ⟨i, hi⟩ := (isHermitian_dissipationDefect B t).isLeast_range_eigenvalues_minEigenvalue.1
    let x := (isHermitian_dissipationDefect B t).eigenvectorBasis i
    have hx_norm : ‖x‖ = 1 := (isHermitian_dissipationDefect B t).eigenvectorBasis.norm_eq_one i
    have hu_eq_re : u_min = Complex.re ⟪x, (dissipationDefect B t).toEuclideanLin x⟫_ℂ := by
      have h1 : (dissipationDefect B t).toEuclideanLin x = (u_min : ℂ) • x := by
        dsimp only [u_min]
        rw [← hi]; exact (isHermitian_dissipationDefect B t).toEuclideanLin_eigenvectorBasis i
      rw [h1, inner_smul_right, inner_self_eq_norm_sq_to_K, hx_norm]
      simp
    let u := Wᗮ.starProjection x
    let v := W.starProjection x
    have hu_orth : u ∈ Wᗮ := Submodule.starProjection_apply_mem Wᗮ x
    have hvW : v ∈ W := Submodule.starProjection_apply_mem W x
    have huv : v + u = x := W.starProjection_add_starProjection_orthogonal x
    have huv_sq : ‖v‖ ^ 2 + ‖u‖ ^ 2 = 1 := by
      have hadd := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero v u (hu_orth v hvW)
      rw [huv, hx_norm] at hadd; simpa only [← sq, one_pow] using hadd.symm
    let c_v := (schurCoupling W Q_t).toEuclideanLin v
    have hcv_orth : c_v ∈ Wᗮ := schurCoupling_mem_orthogonal W Q_t v
    let z := u + H_t c_v
    have hDx : D_t x = ((t ^ m : ℝ) : ℂ) • v + D_t u := by rw [← huv, map_add, hD_on_W hvW]
    have hDu_p : W.starProjection (D_t u) = 0 :=
      (starProjection_eq_zero_iff_mem_orthogonal W).mpr (hD_mem_orth hu_orth)
    have hproj_Dx : W.starProjection (D_t x) = ((t ^ m : ℝ) : ℂ) • v := by
      rw [hDx, map_add, map_smul, Submodule.starProjection_eq_self_iff.mpr hvW, hDu_p, add_zero]
    have hL_Dx : (projMat Wᗮ + schurCoupling W Q_t).toEuclideanLin (D_t x) = D_t z := by
      have hv_o : Wᗮ.starProjection v = 0 := starProjection_orthogonal_eq_zero_of_mem W hvW
      have hc_Du : (schurCoupling W Q_t).toEuclideanLin (D_t u) = 0 := by
        rw [schurCoupling_def, toEuclideanLin_mul_apply, projMat_toEuclideanLin, hDu_p, map_zero]
      rw [map_add, LinearMap.add_apply, projMat_toEuclideanLin, hDx, map_add, map_add,
        map_smul, map_smul, hv_o, smul_zero, zero_add,
        Submodule.starProjection_eq_self_iff.mpr (hD_mem_orth hu_orth), hc_Du, add_zero]
      change D_t u + ((t ^ m : ℝ) : ℂ) • c_v = D_t (u + H_t c_v)
      rw [map_add, hDH_on_orth hcv_orth]
    have hS_v : lam_t * t ^ (2 * m) * ‖v‖ ^ 2 ≤
        Complex.re ⟪W.starProjection (D_t x), S_t.toEuclideanLin (W.starProjection (D_t x))⟫_ℂ := by
      have hv_o : Wᗮ.starProjection (W.starProjection (D_t x)) = 0 :=
        starProjection_orthogonal_eq_zero_of_mem W (Submodule.starProjection_apply_mem W _)
      have hext : Complex.re ⟪W.starProjection (D_t x),
            S_t.toEuclideanLin (W.starProjection (D_t x))⟫_ℂ =
          Complex.re ⟪W.starProjection (D_t x),
            (S_t + (μ : ℂ) • projMat Wᗮ).toEuclideanLin (W.starProjection (D_t x))⟫_ℂ := by
        rw [map_add, LinearMap.add_apply, toEuclideanLin_smul_apply,
          projMat_toEuclideanLin, hv_o, smul_zero, add_zero]
      rw [hext]
      have hge := hExt_t_herm.minEigenvalue_mul_norm_sq_le_re_inner (W.starProjection (D_t x))
      rw [hlam_eq] at hge
      refine (le_of_eq ?_).trans hge
      rw [hproj_Dx, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg ht0.le _)]; ring
    have hDz_ge : 2 * lam_t * t ^ (2 * m) * ‖z‖ ^ 2 ≤
        Complex.re ⟪D_t z, Q_t.toEuclideanLin (D_t z)⟫_ℂ := by
      have h1 := mul_le_mul_of_nonneg_left (hD_lower_orth (Wᗮ.add_mem hu_orth (hH_mem_orth c_v)))
        (by positivity : 0 ≤ 2 * lam_t)
      have h2 : (2 * lam_t * t ^ 2) * ‖D_t z‖ ^ 2 ≤
          hQt_pos.isHermitian.minEigenvalue * ‖D_t z‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      exact (by linarith : 2 * lam_t * t ^ (2 * m) * ‖z‖ ^ 2 ≤
        hQt_pos.isHermitian.minEigenvalue * ‖D_t z‖ ^ 2).trans
        (hQt_pos.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner (D_t z))
    have hzv_ge : 1 - 2 * C_G ^ 2 * t ^ 2 ≤ 2 * ‖z‖ ^ 2 + ‖v‖ ^ 2 := by
      have hcv_norm : ‖c_v‖ ≤ C_G := by
        have hv1 : ‖v‖ ≤ 1 := by nlinarith [sq_nonneg ‖u‖, norm_nonneg v]
        have hop : ‖c_v‖ ≤ ‖schurCoupling W Q_t‖ * ‖v‖ := by
          simpa [c_v, l2_opNorm_toEuclideanCLM] using
            (toEuclideanCLM (𝕜 := ℂ) (schurCoupling W Q_t)).le_opNorm v
        exact hop.trans ((mul_le_mul hGt_norm hv1 (norm_nonneg _) hCG).trans_eq (mul_one C_G))
      have hu_le : ‖u‖ ≤ ‖z‖ + C_G * t := by
        rw [show u = z - H_t c_v by simp [z]]
        exact (norm_sub_le _ _).trans (add_le_add le_rfl ((hH_norm c_v).trans (by nlinarith)))
      have hu_sq : ‖u‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * C_G ^ 2 * t ^ 2 := by
        have hsq := (sq_le_sq₀ (norm_nonneg u) (by positivity)).mpr hu_le
        nlinarith [sq_nonneg (‖z‖ - C_G * t)]
      linarith
    change lam_t * t ^ (2 * m + 1) * (1 - 2 * C_G ^ 2 * t ^ 2) ≤ u_min
    rw [hu_eq_re, re_inner_dissipationDefect_eq_rescaledPosGram hB hm ht0 x,
      re_inner_schur_decomp W hQt_pos.isHermitian hAt_pos (D_t x), hL_Dx]
    exact (mul_le_mul_of_nonneg_left hzv_ge (by positivity)).trans
      ((le_of_eq (by rw [pow_succ]; ring)).trans (mul_le_mul_of_nonneg_left
        (add_le_add hDz_ge hS_v) ht0.le))
  · obtain ⟨v_t, hv_tW, hv_t_norm, hv_t_re⟩ := hv_ex
    let g_t := (schurCoupling W Q_t).toEuclideanLin v_t
    have hg_orth : g_t ∈ Wᗮ := schurCoupling_mem_orthogonal W Q_t v_t
    let x_t := -H_t g_t + v_t
    have hx_norm : 1 ≤ ‖x_t‖ ^ 2 := by
      have h0 : ⟪-H_t g_t, v_t⟫_ℂ = 0 := by
        rw [inner_neg_left, ← inner_conj_symm, (hH_mem_orth g_t) v_t hv_tW, map_zero, neg_zero]
      have hadd := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (-H_t g_t) v_t h0
      simp only [← sq, hv_t_norm, one_pow] at hadd; nlinarith [sq_nonneg ‖-H_t g_t‖]
    have hDx : D_t x_t = ((t ^ m : ℝ) : ℂ) • (v_t - g_t) := by
      rw [map_add, map_neg, hDH_on_orth hg_orth, hD_on_W hv_tW, smul_sub, neg_add_eq_sub]
    obtain ⟨hkill, hproj_vg⟩ := schurCoupling_kill W Q_t hv_tW
    have hquad_vg : Complex.re ⟪v_t - g_t, Q_t.toEuclideanLin (v_t - g_t)⟫_ℂ = lam_t := by
      rw [re_inner_schur_decomp W hQt_pos.isHermitian hAt_pos, hkill, map_zero, inner_zero_left,
        Complex.zero_re, zero_add, hproj_vg, hv_t_re]
    have hquad_xt : Complex.re ⟪x_t, (dissipationDefect B t).toEuclideanLin x_t⟫_ℂ =
        lam_t * t ^ (2 * m + 1) := by
      rw [re_inner_dissipationDefect_eq_rescaledPosGram hB hm ht0 x_t, hDx, map_smul,
        inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
        ← Complex.ofReal_mul, Complex.re_ofReal_mul, hquad_vg]; ring
    exact (le_mul_of_one_le_right hu_min_nonneg hx_norm).trans
      (((isHermitian_dissipationDefect B t).minEigenvalue_mul_norm_sq_le_re_inner x_t).trans_eq
        hquad_xt)

omit [Fintype n] [DecidableEq n] in
private lemma defect_asymptotic_combine {u_min lam_t lam₀ C_G C_S : ℝ} {m : ℕ} {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hlam₀ : 0 < lam₀) (hlam_le : lam_t ≤ lam₀ + 1)
    (hlam_diff : |lam_t - lam₀| ≤ C_S * t)
    (hu_lower : lam_t * t ^ (2 * m + 1) * (1 - 2 * C_G ^ 2 * t ^ 2) ≤ u_min)
    (hu_upper : u_min ≤ lam_t * t ^ (2 * m + 1)) :
    |u_min - lam₀ * t ^ (2 * m + 1)| ≤ (C_S + 2 * (lam₀ + 1) * C_G ^ 2) * t ^ (2 * m + 2) := by
  have hsub_u : |u_min - lam_t * t ^ (2 * m + 1)| ≤
      2 * (lam₀ + 1) * C_G ^ 2 * t ^ (2 * m + 2) := by
    have hring : lam_t * t ^ (2 * m + 1) * (1 - 2 * C_G ^ 2 * t ^ 2) =
        lam_t * t ^ (2 * m + 1) - 2 * lam_t * C_G ^ 2 * t ^ (2 * m + 3) := by
      rw [show 2 * m + 3 = (2 * m + 1) + 2 by omega, pow_add]; ring
    have hpow_le : t ^ (2 * m + 3) ≤ t ^ (2 * m + 2) :=
      pow_le_pow_of_le_one ht0.le ht1 (by omega)
    have hgap : lam_t * t ^ (2 * m + 1) - u_min ≤ 2 * (lam₀ + 1) * C_G ^ 2 * t ^ (2 * m + 2) := by
      calc lam_t * t ^ (2 * m + 1) - u_min
          ≤ 2 * lam_t * C_G ^ 2 * t ^ (2 * m + 3) := by linarith
        _ ≤ 2 * (lam₀ + 1) * C_G ^ 2 * t ^ (2 * m + 3) :=
            mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg C_G]) (by positivity)
        _ ≤ 2 * (lam₀ + 1) * C_G ^ 2 * t ^ (2 * m + 2) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsub_lam : |lam_t * t ^ (2 * m + 1) - lam₀ * t ^ (2 * m + 1)| ≤ C_S * t ^ (2 * m + 2) := by
    rw [← sub_mul, abs_mul, abs_of_nonneg (pow_nonneg ht0.le _)]
    exact (mul_le_mul_of_nonneg_right hlam_diff (pow_nonneg ht0.le _)).trans_eq
      (by rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, pow_succ]; ring)
  have hsplit : u_min - lam₀ * t ^ (2 * m + 1) =
      (u_min - lam_t * t ^ (2 * m + 1)) + (lam_t * t ^ (2 * m + 1) - lam₀ * t ^ (2 * m + 1)) := by
    ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith)

private lemma posDef_schurExt_zero [Nonempty n] (U : Submodule ℂ (EuclideanSpace ℂ n))
    {Q₀ : Matrix n n ℂ} (hQ₀ : Q₀.PosDef) (hA₀ : (schurBlockA U Q₀).PosDef) :
    (schurComp U Q₀ + ((‖schurComp U Q₀‖ + 1 : ℝ) : ℂ) • projMat Uᗮ).PosDef := by
  let S₀ := schurComp U Q₀
  let μ : ℝ := ‖S₀‖ + 1
  have hμ_pos : 0 < μ := by positivity
  have hγ₀ : 0 < hQ₀.isHermitian.minEigenvalue := hQ₀.minEigenvalue_pos
  have hS₀_herm : S₀.IsHermitian := isHermitian_schurComp U hQ₀.isHermitian hA₀
  have hExt₀_herm : (S₀ + (μ : ℂ) • projMat Uᗮ).IsHermitian :=
    hS₀_herm.add (by
      rw [IsHermitian, conjTranspose_smul, (isHermitian_projMat Uᗮ).eq,
        Complex.star_def, Complex.conj_ofReal])
  refine posDef_of_re_inner_pos hExt₀_herm fun x hx ↦ ?_
  let u := Uᗮ.starProjection x
  let v := U.starProjection x
  have huv : v + u = x := U.starProjection_add_starProjection_orthogonal x
  have hSM : projMat U * S₀ * projMat U = S₀ := by
    simp only [S₀, schurComp_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (projMat U) (projMat U), projMat_mul_self]
  have h1 : ⟪x, S₀.toEuclideanLin x⟫_ℂ = ⟪v, S₀.toEuclideanLin v⟫_ℂ := by
    conv_lhs => rw [← hSM]
    exact inner_projMat_mul_left_right U S₀ x
  have hSv_ge : hQ₀.isHermitian.minEigenvalue * ‖v‖ ^ 2 ≤
      Complex.re ⟪v, S₀.toEuclideanLin v⟫_ℂ := by
    obtain ⟨hkill, hproj_y⟩ := schurCoupling_kill U Q₀ (Submodule.starProjection_apply_mem U x)
    let y := v - (schurCoupling U Q₀).toEuclideanLin v
    have hdec := re_inner_schur_decomp U hQ₀.isHermitian hA₀ y
    rw [hkill, map_zero, inner_zero_left, Complex.zero_re, zero_add, hproj_y] at hdec
    have hnorm_ge : ‖v‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      have hle := U.norm_starProjection_apply_le y
      rw [show U.starProjection y = v from hproj_y] at hle
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle
    exact (mul_le_mul_of_nonneg_left hnorm_ge hγ₀.le).trans
      ((hQ₀.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner y).trans_eq hdec)
  rw [map_add, LinearMap.add_apply, toEuclideanLin_smul_apply, inner_add_right, inner_smul_right,
    Complex.add_re, h1, Complex.re_ofReal_mul, inner_projMat_self]
  change 0 < Complex.re ⟪v, S₀.toEuclideanLin v⟫_ℂ + μ * ‖u‖ ^ 2
  rcases eq_or_ne u 0 with hu0 | hu_ne
  · have hv_ne : v ≠ 0 := fun hv0 ↦ hx (by rw [← huv, hu0, hv0, add_zero])
    have hu_sq : ‖u‖ ^ 2 = 0 := by simp [hu0]
    nlinarith [mul_pos hγ₀ (sq_pos_of_pos (norm_pos_iff.mpr hv_ne))]
  · nlinarith [mul_pos hμ_pos (sq_pos_of_pos (norm_pos_iff.mpr hu_ne)), sq_nonneg ‖v‖]

/-- Variational characterization of the leading rescaled Schur eigenvalue `lam₀ > 0` of
`rescaledLimitGram B (hypocoercivityIndex B)` together with the `O(t ^ (2 * m + 2))` short-time
asymptotic for `(isHermitian_dissipationDefect B t).minEigenvalue`. -/
theorem exists_rescaledLimitGram_variational_and_defect_asymptotic [Nonempty n]
    {B : Matrix n n ℂ} (hB : B.IsAccretive) (hHC : IsHypocoercive B) :
    let m := hypocoercivityIndex B
    let W := filtrationLayer B m
    let Q₀ := rescaledLimitGram B m
    ∃ lam₀ > 0,
      (∀ y : EuclideanSpace ℂ n,
        lam₀ * ‖W.starProjection y‖ ^ 2 ≤ Complex.re ⟪y, Q₀.toEuclideanLin y⟫_ℂ) ∧
      (∃ y₀ : EuclideanSpace ℂ n,
        ‖W.starProjection y₀‖ = 1 ∧ Complex.re ⟪y₀, Q₀.toEuclideanLin y₀⟫_ℂ = lam₀) ∧
      (∃ δ > 0, ∃ K : ℝ, ∀ t ∈ Set.Ico (0 : ℝ) δ,
        |(isHermitian_dissipationDefect B t).minEigenvalue - lam₀ * t ^ (2 * m + 1)| ≤
          K * t ^ (2 * m + 2)) := by
  intro m W Q₀
  have hex : ∃ k : ℕ, (hypocoercivityGram B k).PosDef :=
    (isHypocoercive_iff_exists_posDef_hypocoercivityGram hB).mp hHC
  have hm : (hypocoercivityGram B m).PosDef := hypocoercivityGram_hypocoercivityIndex_posDef hex
  have hW_ne : W ≠ ⊥ := filtrationLayer_hypocoercivityIndex_ne_bot hB hHC
  have hQ₀ : Q₀.PosDef := posDef_rescaledLimitGram hB hm
  have hγ₀ : 0 < hQ₀.isHermitian.minEigenvalue := hQ₀.minEigenvalue_pos
  have hA₀ : (schurBlockA W Q₀).PosDef := posDef_schurBlockA W hQ₀
  have hα₀ : 0 < hA₀.isHermitian.minEigenvalue := hA₀.minEigenvalue_pos
  have hS₀_herm : (schurComp W Q₀).IsHermitian := isHermitian_schurComp W hQ₀.isHermitian hA₀
  have hMS_zero (Q : Matrix n n ℂ) : projMat Wᗮ * schurComp W Q = 0 := by
    simp only [schurComp_def, Matrix.mul_sub, ← Matrix.mul_assoc, projMat_orthogonal_mul, zero_mul,
      sub_self]
  have hExt₀_pos : (schurComp W Q₀ + ((‖schurComp W Q₀‖ + 1 : ℝ) : ℂ) • projMat Wᗮ).PosDef :=
    posDef_schurExt_zero W hQ₀ hA₀
  let lam₀ : ℝ := hExt₀_pos.isHermitian.minEigenvalue
  have hlam₀_pos : 0 < lam₀ := hExt₀_pos.minEigenvalue_pos
  have hvar_lower : ∀ y : EuclideanSpace ℂ n,
      lam₀ * ‖W.starProjection y‖ ^ 2 ≤ Complex.re ⟪y, Q₀.toEuclideanLin y⟫_ℂ := fun y ↦ by
    rw [re_inner_schur_decomp W hQ₀.isHermitian hA₀ y]
    let w := (projMat Wᗮ + schurCoupling W Q₀).toEuclideanLin y
    have hw_nonneg : 0 ≤ Complex.re ⟪w, Q₀.toEuclideanLin w⟫_ℂ :=
      (mul_nonneg hγ₀.le (sq_nonneg ‖w‖)).trans
        (hQ₀.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner w)
    let v := W.starProjection y
    have hv_orth : Wᗮ.starProjection v = 0 :=
      starProjection_orthogonal_eq_zero_of_mem W (Submodule.starProjection_apply_mem W y)
    have hv_ext : Complex.re ⟪v, (schurComp W Q₀).toEuclideanLin v⟫_ℂ =
        Complex.re ⟪v, (schurComp W Q₀ +
          ((‖schurComp W Q₀‖ + 1 : ℝ) : ℂ) • projMat Wᗮ).toEuclideanLin v⟫_ℂ := by
      rw [map_add, LinearMap.add_apply, toEuclideanLin_smul_apply, projMat_toEuclideanLin, hv_orth,
        smul_zero, add_zero]
    have hv_ge : lam₀ * ‖v‖ ^ 2 ≤ Complex.re ⟪v, (schurComp W Q₀).toEuclideanLin v⟫_ℂ := by
      rw [hv_ext]; exact hExt₀_pos.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner v
    exact (le_add_of_nonneg_left hw_nonneg).trans (add_le_add_right hv_ge _)
  have hvar_attain : ∃ y₀ : EuclideanSpace ℂ n,
      ‖W.starProjection y₀‖ = 1 ∧ Complex.re ⟪y₀, Q₀.toEuclideanLin y₀⟫_ℂ = lam₀ := by
    obtain ⟨_, v₀, hv₀W, hv₀_norm, _, hv₀_re⟩ :=
      eigvec_mem_of_schurExt W hW_ne hS₀_herm (hMS_zero Q₀)
        (lt_add_one ‖schurComp W Q₀‖)
    obtain ⟨hkill, hproj_y₀⟩ := schurCoupling_kill W Q₀ hv₀W
    refine ⟨v₀ - (schurCoupling W Q₀).toEuclideanLin v₀, by rw [hproj_y₀, hv₀_norm], ?_⟩
    rw [re_inner_schur_decomp W hQ₀.isHermitian hA₀, hkill, map_zero, inner_zero_left,
      Complex.zero_re, zero_add, hproj_y₀, hv₀_re]
  obtain ⟨C_Q, hCQ_nonneg, hCQ⟩ := exists_l2_opNorm_rescaledPosGram_sub_le B m
  set α₀ := hA₀.isHermitian.minEigenvalue
  set γ₀ := hQ₀.isHermitian.minEigenvalue
  set M_Q : ℝ := ‖Q₀‖ + C_Q
  set C_G : ℝ := 2 * α₀⁻¹ * M_Q
  set C_S : ℝ := C_Q + C_Q * (2 * α₀⁻¹) * M_Q +
    ‖Q₀‖ * (2 / α₀ ^ 2 * C_Q) * M_Q + ‖Q₀‖ * ‖schurInvA W Q₀‖ * C_Q
  have hCG_nonneg : 0 ≤ C_G := by positivity
  have hCS_nonneg : 0 ≤ C_S := by positivity
  set δ₁ : ℝ := min 1 ((min α₀ γ₀) / (4 * (C_Q + 1)))
  set δ₂ : ℝ := min δ₁ (1 / (2 * (C_S + 1)))
  set δ : ℝ := min δ₂ (Real.sqrt (γ₀ / (4 * (lam₀ + 1))))
  have hδ₁_pos : 0 < δ₁ := lt_min zero_lt_one (div_pos (lt_min hα₀ hγ₀) (by positivity))
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₁_pos (by positivity)) (Real.sqrt_pos.mpr (by positivity))
  refine ⟨lam₀, hlam₀_pos, hvar_lower, hvar_attain, δ, hδ_pos,
    C_S + 2 * (lam₀ + 1) * C_G ^ 2, fun t htIco ↦ ?_⟩
  rcases eq_or_lt_of_le htIco.1 with rfl | ht0
  · rw [IsHermitian.minEigenvalue_congr (dissipationDefect_zero B) _ isHermitian_zero,
      IsHermitian.minEigenvalue_zero]; simp
  have ht_lt_δ : t < δ := htIco.2
  have ht_le_δ₁ : t ≤ δ₁ := (ht_lt_δ.le.trans (min_le_left _ _)).trans (min_le_left _ _)
  have ht1 : t ≤ 1 := ht_le_δ₁.trans (min_le_left _ _)
  have hQt_herm : (rescaledPosGram B m t).IsHermitian := isHermitian_rescaledPosGram B m t
  have hQ_diff : ‖rescaledPosGram B m t - Q₀‖ ≤ C_Q * t := hCQ t ⟨ht0, ht1⟩
  have hQ_rev : ‖Q₀ - rescaledPosGram B m t‖ ≤ C_Q * t := by rwa [norm_sub_rev]
  have hCQ_small : C_Q * t ≤ (1 / 2) * min α₀ γ₀ := by
    have hCQ1 : C_Q + 1 ≠ 0 := by positivity
    have h1 : t ≤ (min α₀ γ₀) / (4 * (C_Q + 1)) := ht_le_δ₁.trans (min_le_right _ _)
    have h2 : (C_Q + 1) * t ≤ (min α₀ γ₀) / 4 :=
      (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by field_simp [hCQ1])
    linarith [lt_min hα₀ hγ₀]
  have hCQ_γ : C_Q * t ≤ (1 / 2) * γ₀ :=
    hCQ_small.trans (mul_le_mul_of_nonneg_left (min_le_right α₀ γ₀) (by norm_num))
  have hCQ_α : C_Q * t ≤ (1 / 2) * α₀ :=
    hCQ_small.trans (mul_le_mul_of_nonneg_left (min_le_left α₀ γ₀) (by norm_num))
  have hQt_pos : (rescaledPosGram B m t).PosDef :=
    hQ₀.posDef_of_l2_opNorm_sub_le hQt_herm (b := 1 / 2) (by norm_num) (hQ_rev.trans hCQ_γ)
  have hQt_min : (1 / 2) * γ₀ ≤ hQt_pos.isHermitian.minEigenvalue := by
    have h1 := hQ₀.one_sub_mul_minEigenvalue_le hQt_herm (b := 1 / 2) (hQ_rev.trans hCQ_γ)
    linarith
  obtain ⟨hAt_pos, hGt_norm, hS_diff⟩ := l2_opNorm_schurComp_sub_le W hA₀ hQt_herm
    hCQ_nonneg ht0 ht1 hQ_diff hCQ_α
  have hSt_herm : (schurComp W (rescaledPosGram B m t)).IsHermitian :=
    isHermitian_schurComp W hQt_herm hAt_pos
  have hCS_half : C_S * t ≤ 1 / 2 := by
    have hCS1 : C_S + 1 ≠ 0 := by positivity
    have h1 : t ≤ 1 / (2 * (C_S + 1)) :=
      (ht_lt_δ.le.trans (min_le_left _ _)).trans (min_le_right _ _)
    have h2 : (C_S + 1) * t ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by field_simp [hCS1])
    linarith
  have hSt_lt_μ : ‖schurComp W (rescaledPosGram B m t)‖ < ‖schurComp W Q₀‖ + 1 := by
    have htri := norm_add_le (schurComp W Q₀)
      (schurComp W (rescaledPosGram B m t) - schurComp W Q₀)
    rw [add_sub_cancel] at htri
    linarith
  have hExt_t_herm : (schurComp W (rescaledPosGram B m t) +
      ((‖schurComp W Q₀‖ + 1 : ℝ) : ℂ) • projMat Wᗮ).IsHermitian :=
    hSt_herm.add (by
      rw [IsHermitian, conjTranspose_smul, (isHermitian_projMat Wᗮ).eq,
        Complex.star_def, Complex.conj_ofReal])
  have hlam_diff : |hExt_t_herm.minEigenvalue - lam₀| ≤ C_S * t := by
    have hw := hExt_t_herm.abs_minEigenvalue_sub_le_l2_opNorm hExt₀_pos.isHermitian
    rw [add_sub_add_right_eq_sub] at hw
    exact hw.trans hS_diff
  have hlam_t_le : hExt_t_herm.minEigenvalue ≤ lam₀ + 1 := by
    linarith [(abs_le.mp hlam_diff).2]
  obtain ⟨_, v_t, hv_tW, hv_t_norm, _, hv_t_re⟩ :=
    eigvec_mem_of_schurExt W hW_ne hSt_herm (hMS_zero (rescaledPosGram B m t)) hSt_lt_μ
  have hlam_t_nonneg : 0 ≤ hExt_t_herm.minEigenvalue := by
    obtain ⟨hkill, hproj_y⟩ := schurCoupling_kill W (rescaledPosGram B m t) hv_tW
    let y := v_t - (schurCoupling W (rescaledPosGram B m t)).toEuclideanLin v_t
    have hdec := re_inner_schur_decomp W hQt_herm hAt_pos y
    rw [hkill, map_zero, inner_zero_left, Complex.zero_re, zero_add, hproj_y, hv_t_re] at hdec
    exact (mul_nonneg hQt_pos.minEigenvalue_pos.le (sq_nonneg ‖y‖)).trans
      ((hQt_pos.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner y).trans_eq hdec)
  have ht_sq : 2 * hExt_t_herm.minEigenvalue * t ^ 2 ≤ γ₀ / 2 := by
    have hlam1 : lam₀ + 1 ≠ 0 := by positivity
    have h2 : t ^ 2 ≤ γ₀ / (4 * (lam₀ + 1)) :=
      ((sq_le_sq₀ ht0.le (Real.sqrt_nonneg _)).mpr (ht_lt_δ.le.trans (min_le_right _ _))).trans_eq
        (Real.sq_sqrt (by positivity))
    have h3 : 2 * (lam₀ + 1) * t ^ 2 ≤ γ₀ / 2 :=
      (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by field_simp [hlam1]; ring)
    exact (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg t)).trans h3
  obtain ⟨hlow_def, hupp_def⟩ := minEigenvalue_dissipationDefect_bounds_of_pos hB hm ht0 ht1
    hlam_t_nonneg hCG_nonneg hQt_pos hQt_min hAt_pos hGt_norm hExt_t_herm rfl
    ⟨v_t, hv_tW, hv_t_norm, hv_t_re⟩ ht_sq
  exact defect_asymptotic_combine ht0 ht1 hlam₀_pos hlam_t_le hlam_diff hlow_def hupp_def

end SchurAsymptotics

/-! ### 2. Short-Time Decay Coefficient and Hypocoercive Propagator Asymptotics -/

section ShortTimeAsymptotics
variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
private lemma abs_one_sub_half_sub_sqrt_one_sub_le {u : ℝ} (hu1 : u ≤ 1) :
    |Real.sqrt (1 - u) - (1 - u / 2)| ≤ u ^ 2 / 2 := by
  have h1u : 0 ≤ 1 - u := by linarith
  have hsum_ge : (1 : ℝ) / 2 ≤ (1 - u / 2) + Real.sqrt (1 - u) := by
    linarith [Real.sqrt_nonneg (1 - u)]
  have hdiff : (1 - u / 2) ^ 2 - (Real.sqrt (1 - u)) ^ 2 = u ^ 2 / 4 := by
    rw [Real.sq_sqrt h1u]; ring
  have hle : Real.sqrt (1 - u) ≤ 1 - u / 2 := by
    have hsq : (Real.sqrt (1 - u)) ^ 2 ≤ (1 - u / 2) ^ 2 := by linarith [sq_nonneg u]
    exact (sq_le_sq₀ (Real.sqrt_nonneg _) (by linarith)).mp hsq
  have hsub : 1 - u / 2 - Real.sqrt (1 - u) ≤ u ^ 2 / 2 := by
    have hprod : (1 - u / 2 - Real.sqrt (1 - u)) * ((1 - u / 2) + Real.sqrt (1 - u)) =
        u ^ 2 / 4 := by linear_combination hdiff
    have hlow : (1 - u / 2 - Real.sqrt (1 - u)) * (1 / 2) ≤ u ^ 2 / 4 :=
      (mul_le_mul_of_nonneg_left hsum_ge (by linarith)).trans_eq hprod
    linarith
  rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  exact hsub

private lemma hasShortTimeDecay_norm_exp_of_defect_asymptotic [Nonempty n]
    {B : Matrix n n ℂ} (hB : B.IsAccretive) {m : ℕ} {lam₀ δ K : ℝ} (hδ : 0 < δ)
    (hdef : ∀ t ∈ Set.Ico (0 : ℝ) δ,
      |(isHermitian_dissipationDefect B t).minEigenvalue - lam₀ * t ^ (2 * m + 1)| ≤
        K * t ^ (2 * m + 2)) :
    HasShortTimeDecay (fun t ↦ ‖NormedSpace.exp ((-t) • B)‖)
      ((2 * m + 1 : ℕ) : ℝ) (lam₀ / 2) := by
  rw [hasShortTimeDecay_natCast_iff]
  let ε := min 1 δ
  have hε : 0 < ε := lt_min zero_lt_one hδ
  let M : ℝ := |lam₀| + max 0 K
  refine ⟨ε, hε, max 0 K / 2 + M ^ 2 / 2, fun t ⟨ht0, htε⟩ ↦ ?_⟩
  have ht1 : t ≤ 1 := htε.le.trans (min_le_left 1 δ)
  have htδ : t < δ := htε.trans_le (min_le_right 1 δ)
  let u := (isHermitian_dissipationDefect B t).minEigenvalue
  have hu0 : 0 ≤ u :=
    (isHermitian_dissipationDefect B t).posSemidef_iff_minEigenvalue_nonneg.mp
      (posSemidef_dissipationDefect hB ht0)
  have hsq_eq := norm_sq_exp_neg_smul_eq_one_sub_minEigenvalue B t
  have hu1 : u ≤ 1 := by linarith [sq_nonneg ‖NormedSpace.exp ((-t) • B)‖]
  have hnorm_eq : ‖NormedSpace.exp ((-t) • B)‖ = Real.sqrt (1 - u) := by
    rw [← hsq_eq, Real.sqrt_sq (norm_nonneg _)]
  have hsqrt_err := abs_one_sub_half_sub_sqrt_one_sub_le hu1
  have hu_diff : |u - lam₀ * t ^ (2 * m + 1)| ≤ max 0 K * t ^ (2 * m + 2) :=
    (hdef t ⟨ht0, htδ⟩).trans (mul_le_mul_of_nonneg_right (le_max_right 0 K) (by positivity))
  have hu_bound : u ≤ M * t ^ (2 * m + 1) := by
    have h1 : u ≤ |lam₀| * t ^ (2 * m + 1) + max 0 K * t ^ (2 * m + 2) := by
      linarith [(abs_le.mp hu_diff).2,
        mul_le_mul_of_nonneg_right (le_abs_self lam₀) (pow_nonneg ht0 (2 * m + 1))]
    have h2 : t ^ (2 * m + 2) ≤ t ^ (2 * m + 1) :=
      pow_le_pow_of_le_one ht0 ht1 (by omega)
    have h3 : max 0 K * t ^ (2 * m + 2) ≤ max 0 K * t ^ (2 * m + 1) :=
      mul_le_mul_of_nonneg_left h2 (le_max_left 0 K)
    dsimp only [M]; linarith
  have hu_sq : u ^ 2 / 2 ≤ (M ^ 2 / 2) * t ^ (2 * m + 2) := by
    have hM0 : 0 ≤ M := by dsimp only [M]; positivity
    have hsq1 : u ^ 2 ≤ (M * t ^ (2 * m + 1)) ^ 2 :=
      (sq_le_sq₀ hu0 (by positivity)).mpr hu_bound
    have hpow : (t ^ (2 * m + 1)) ^ 2 ≤ t ^ (2 * m + 2) := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one ht0 ht1 (by omega)
    have hsq2 : (M * t ^ (2 * m + 1)) ^ 2 ≤ M ^ 2 * t ^ (2 * m + 2) := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left hpow (sq_nonneg M)
    linarith
  have hlin_err : |(1 - u / 2) - (1 - lam₀ / 2 * t ^ (2 * m + 1))| ≤
      (max 0 K / 2) * t ^ (2 * m + 2) := by
    rw [show (1 - u / 2) - (1 - lam₀ / 2 * t ^ (2 * m + 1)) =
      -(u - lam₀ * t ^ (2 * m + 1)) / 2 by ring, abs_div, abs_neg,
      abs_of_pos (two_pos : (0 : ℝ) < 2)]
    linarith
  rw [hnorm_eq]
  have hsplit : Real.sqrt (1 - u) - (1 - lam₀ / 2 * t ^ (2 * m + 1)) =
      (Real.sqrt (1 - u) - (1 - u / 2)) + ((1 - u / 2) - (1 - lam₀ / 2 * t ^ (2 * m + 1))) := by
    ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith)

/-- Leading short-time decay coefficient `c > 0` in
`‖exp (-t • B)‖ = 1 - c * t ^ (2 * hypocoercivityIndex B + 1) + O(t ^ (2 * m + 2))`
(defined as `sSup` of positive decay coefficients, defaulting to `0` when none exists). -/
def shortTimeDecayCoeff (B : Matrix n n ℂ) : ℝ :=
  sSup {c : ℝ | 0 < c ∧ HasShortTimeDecay (fun t ↦ ‖NormedSpace.exp ((-t) • B)‖)
    ((2 * hypocoercivityIndex B + 1 : ℕ) : ℝ) c}

private lemma eq_singleton_of_hasShortTimeDecay_norm_exp {B : Matrix n n ℂ} {c₀ : ℝ}
    (hc₀ : 0 < c₀)
    (hdec₀ : HasShortTimeDecay (fun t ↦ ‖NormedSpace.exp ((-t) • B)‖)
      ((2 * hypocoercivityIndex B + 1 : ℕ) : ℝ) c₀) :
    shortTimeDecayCoeff B = c₀ := by
  have hset : {c : ℝ | 0 < c ∧ HasShortTimeDecay (fun t ↦ ‖NormedSpace.exp ((-t) • B)‖)
      ((2 * hypocoercivityIndex B + 1 : ℕ) : ℝ) c} = {c₀} := by
    ext c; rw [Set.mem_ofPred, Set.mem_singleton_iff]
    exact ⟨fun ⟨hc, hdec⟩ ↦ (hdec.unique hc hc₀ hdec₀).2, fun h ↦ h ▸ ⟨hc₀, hdec₀⟩⟩
  rw [shortTimeDecayCoeff, hset, csSup_singleton]

/-- For accretive hypocoercive `B` on `[Nonempty n]`, `shortTimeDecayCoeff B > 0`. -/
theorem shortTimeDecayCoeff_pos [Nonempty n] {B : Matrix n n ℂ}
    (hB : B.IsAccretive) (hHC : IsHypocoercive B) :
    0 < shortTimeDecayCoeff B := by
  obtain ⟨lam₀, hlam₀, _, _, δ, hδ, K, hdef⟩ :=
    exists_rescaledLimitGram_variational_and_defect_asymptotic hB hHC
  rw [eq_singleton_of_hasShortTimeDecay_norm_exp (half_pos hlam₀)
    (hasShortTimeDecay_norm_exp_of_defect_asymptotic hB hδ hdef)]
  exact half_pos hlam₀

/-- For accretive hypocoercive `B` on `[Nonempty n]`, `‖NormedSpace.exp ((-t) • B)‖` has
short-time power-law decay with exponent `2 * hypocoercivityIndex B + 1` and leading coefficient
`shortTimeDecayCoeff B`. -/
theorem hasShortTimeDecay_norm_exp_neg_smul [Nonempty n] {B : Matrix n n ℂ}
    (hB : B.IsAccretive) (hHC : IsHypocoercive B) :
    HasShortTimeDecay (fun t ↦ ‖NormedSpace.exp ((-t) • B)‖)
      ((2 * hypocoercivityIndex B + 1 : ℕ) : ℝ) (shortTimeDecayCoeff B) := by
  obtain ⟨lam₀, hlam₀, _, _, δ, hδ, K, hdef⟩ :=
    exists_rescaledLimitGram_variational_and_defect_asymptotic hB hHC
  have hdec := hasShortTimeDecay_norm_exp_of_defect_asymptotic hB hδ hdef
  rwa [eq_singleton_of_hasShortTimeDecay_norm_exp (half_pos hlam₀) hdec]

/-- Uniqueness of the short-time decay exponent and coefficient for accretive hypocoercive `B`. -/
theorem eq_shortTimeDecayCoeff [Nonempty n] {B : Matrix n n ℂ}
    (hB : B.IsAccretive) (hHC : IsHypocoercive B) {a c : ℝ} (hc : 0 < c)
    (hdec : HasShortTimeDecay (fun t ↦ ‖NormedSpace.exp ((-t) • B)‖) a c) :
    a = ((2 * hypocoercivityIndex B + 1 : ℕ) : ℝ) ∧ c = shortTimeDecayCoeff B :=
  hdec.unique hc (shortTimeDecayCoeff_pos hB hHC) (hasShortTimeDecay_norm_exp_neg_smul hB hHC)

/-- Variational lower bound `2 * shortTimeDecayCoeff B * ‖W_m.starProjection y‖ ^ 2 ≤ ⟪y, Q₀ y⟫`
for accretive hypocoercive `B`. -/
theorem two_mul_shortTimeDecayCoeff_le_re_inner_rescaledLimitGram [Nonempty n]
    {B : Matrix n n ℂ} (hB : B.IsAccretive) (hHC : IsHypocoercive B)
    (y : EuclideanSpace ℂ n) :
    2 * shortTimeDecayCoeff B *
        ‖(filtrationLayer B (hypocoercivityIndex B)).starProjection y‖ ^ 2 ≤
      Complex.re ⟪y,
        (rescaledLimitGram B (hypocoercivityIndex B)).toEuclideanLin y⟫_ℂ := by
  obtain ⟨lam₀, hlam₀, hlow, _, δ, hδ, K, hdef⟩ :=
    exists_rescaledLimitGram_variational_and_defect_asymptotic hB hHC
  have hdec := hasShortTimeDecay_norm_exp_of_defect_asymptotic hB hδ hdef
  have heq : lam₀ / 2 = shortTimeDecayCoeff B :=
    (eq_shortTimeDecayCoeff hB hHC (half_pos hlam₀) hdec).2
  have hlam_eq : lam₀ = 2 * shortTimeDecayCoeff B := by linarith
  simpa [hlam_eq] using hlow y

/-- Variational attainment of `2 * shortTimeDecayCoeff B` on `rescaledLimitGram B m` at a vector
whose top-layer projection has unit norm. -/
theorem exists_re_inner_rescaledLimitGram_eq_two_mul_shortTimeDecayCoeff [Nonempty n]
    {B : Matrix n n ℂ} (hB : B.IsAccretive) (hHC : IsHypocoercive B) :
    ∃ y₀ : EuclideanSpace ℂ n,
      ‖(filtrationLayer B (hypocoercivityIndex B)).starProjection y₀‖ = 1 ∧
        Complex.re ⟪y₀,
          (rescaledLimitGram B (hypocoercivityIndex B)).toEuclideanLin y₀⟫_ℂ =
            2 * shortTimeDecayCoeff B := by
  obtain ⟨lam₀, hlam₀, _, ⟨y₀, hy₀_norm, hy₀_re⟩, δ, hδ, K, hdef⟩ :=
    exists_rescaledLimitGram_variational_and_defect_asymptotic hB hHC
  have hdec := hasShortTimeDecay_norm_exp_of_defect_asymptotic hB hδ hdef
  have heq : lam₀ / 2 = shortTimeDecayCoeff B :=
    (eq_shortTimeDecayCoeff hB hHC (half_pos hlam₀) hdec).2
  exact ⟨y₀, hy₀_norm, by linarith⟩

/-- Short-time spectral-norm characterization of hypocoercivity for accretive matrices: an
accretive matrix `B` on `[Nonempty n]` is hypocoercive if and only if `‖exp (-t • B)‖` exhibits
short-time power-law decay `1 - c * t ^ a + O(t ^ (a + 1))` with `a > 0` and `c > 0`; moreover,
the exponent and leading coefficient are uniquely `a = 2 * hypocoercivityIndex B + 1` and
`c = shortTimeDecayCoeff B`. -/
theorem prop_ode_short_a [Nonempty n] {B : Matrix n n ℂ} (hB : B.IsAccretive) :
    (IsHypocoercive B ↔ ∃ a > 0, ∃ c > 0,
      HasShortTimeDecay (fun t ↦ ‖NormedSpace.exp ((-t) • B)‖) a c) ∧
    (∀ a > 0, ∀ c > 0,
      HasShortTimeDecay (fun t ↦ ‖NormedSpace.exp ((-t) • B)‖) a c →
        a = ((2 * hypocoercivityIndex B + 1 : ℕ) : ℝ) ∧ c = shortTimeDecayCoeff B) := by
  have hrev : (∃ a > 0, ∃ c > 0,
      HasShortTimeDecay (fun t ↦ ‖NormedSpace.exp ((-t) • B)‖) a c) → IsHypocoercive B := by
    rintro ⟨a, ha, c, hc, δ, hδ, K, hK⟩
    by_contra hnot
    have hlim : Filter.Tendsto (fun k : ℕ ↦ max 0 K * (((k : ℝ) + 1)⁻¹) ^ (1 : ℝ))
        Filter.atTop (nhds 0) := by
      have hinv : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) Filter.atTop (nhds (0 : ℝ)) := by
        simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa [Real.rpow_one] using hinv.const_mul (max 0 K)
    obtain ⟨N, hN⟩ := exists_nat_gt δ⁻¹
    have hle_zero : c ≤ 0 := ge_of_tendsto hlim (by
      filter_upwards [Filter.eventually_ge_atTop N] with k hk
      have hkpos : 0 < (k : ℝ) + 1 := by positivity
      let t := ((k : ℝ) + 1)⁻¹
      have ht0 : 0 < t := inv_pos.mpr hkpos
      have htδ : t < δ := by
        rw [inv_lt_comm₀ hkpos hδ]
        exact hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hk)
      have hb := hK t ⟨ht0.le, htδ⟩
      dsimp only at hb
      rw [norm_exp_neg_smul_eq_one_of_not_isHypocoercive hB hnot ht0.le] at hb
      have h1 : |c * Real.rpow t a| ≤ max 0 K * Real.rpow t (a + 1) := by
        rw [show 1 - (1 - c * Real.rpow t a) = c * Real.rpow t a by ring] at hb
        exact hb.trans (mul_le_mul_of_nonneg_right (le_max_right 0 K)
          (Real.rpow_nonneg ht0.le (a + 1)))
      have hta : 0 < Real.rpow t a := Real.rpow_pos_of_pos ht0 a
      have hrpow_add : Real.rpow t (a + 1) = Real.rpow t a * t := by
        change t ^ (a + 1) = t ^ a * t
        rw [Real.rpow_add ht0, Real.rpow_one]
      rw [abs_mul, abs_of_pos hc, abs_of_pos hta, hrpow_add,
        mul_comm (Real.rpow t a), ← mul_assoc] at h1
      simpa [t, Real.rpow_one] using le_of_mul_le_mul_right h1 hta)
    linarith
  refine ⟨⟨fun hHC ↦ ⟨((2 * hypocoercivityIndex B + 1 : ℕ) : ℝ), by positivity,
    shortTimeDecayCoeff B, shortTimeDecayCoeff_pos hB hHC,
    hasShortTimeDecay_norm_exp_neg_smul hB hHC⟩, hrev⟩, ?_⟩
  intro a ha c hc hdec
  have hHC : IsHypocoercive B := hrev ⟨a, ha, c, hc, hdec⟩
  exact eq_shortTimeDecayCoeff hB hHC hc hdec

end ShortTimeAsymptotics

/-! ### 3. Counterexample to Unrestricted `ε`-Scaling and Sharp Repaired Theorem -/

section EpsilonScaling
variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma l2_opNorm_exp_im_smul_one_mul_eq (r : ℝ) (M : Matrix n n ℂ) :
    ‖NormedSpace.exp (((r : ℂ) * Complex.I) • (1 : Matrix n n ℂ)) * M‖ = ‖M‖ := by
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  let : NormedAlgebra ℚ (Matrix n n ℂ) := TauCeti.normedAlgebraRatOfReal
  let z : ℂ := (r : ℂ) * Complex.I
  let U : Matrix n n ℂ := NormedSpace.exp (z • (1 : Matrix n n ℂ))
  have hcomm : Commute ((-z) • (1 : Matrix n n ℂ)) (z • (1 : Matrix n n ℂ)) :=
    ((Commute.one_left _).smul_left (-z)).smul_right z
  have hstar : Uᴴ = NormedSpace.exp ((-z) • (1 : Matrix n n ℂ)) := by
    dsimp only [U]
    rw [← Matrix.exp_conjTranspose, conjTranspose_smul, conjTranspose_one]
    have hz : star z = -z := by simp [z]
    rw [hz]
  have hUU : Uᴴ * U = 1 := by
    rw [hstar, ← NormedSpace.exp_add_of_commute hcomm, ← add_smul, neg_add_cancel, zero_smul,
      NormedSpace.exp_zero]
  have hsq : ‖U * M‖ ^ 2 = ‖M‖ ^ 2 := by
    rw [sq, sq, ← l2_opNorm_conjTranspose_mul_self, ← l2_opNorm_conjTranspose_mul_self M,
      conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Uᴴ) U M, hUU, Matrix.one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Explicit `2 × 2` counterexample showing that without restricting `A` to be skew-Hermitian and
`C` to be Hermitian positive semidefinite, `B ε = ε • A + C` can be accretive and hypocoercive of
constant positive index `hypocoercivityIndex (B ε) = 1` for every `ε : ℝ` while
`‖exp (-t • B ε)‖ = ‖exp (-t • C)‖` and `shortTimeDecayCoeff (B ε) = shortTimeDecayCoeff C`
are completely independent of `ε`, refuting the two-sided `ε ^ (2 * m_HC)` scaling bound. -/
theorem counterexample_prop_ode_short_b_unrestricted :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    let C : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, -1], ![1, 1]]
    let B : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun ε ↦ (ε : ℂ) • A + C
    (∀ ε : ℝ, (B ε).IsAccretive ∧ IsHypocoercive (B ε) ∧ hypocoercivityIndex (B ε) = 1) ∧
    (∀ ε : ℝ, ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp ((-t) • B ε)‖ = ‖NormedSpace.exp ((-t) • C)‖) ∧
    (∀ ε : ℝ, shortTimeDecayCoeff (B ε) = shortTimeDecayCoeff C) ∧
    ¬ (∃ c₁ > 0, ∃ c₂ > 0, ∀ ε : ℝ, ε ≠ 0 →
        c₂ * ε ^ (2 * hypocoercivityIndex (B ε)) ≤ shortTimeDecayCoeff (B ε) ∧
        shortTimeDecayCoeff (B ε) ≤ c₁ * ε ^ (2 * hypocoercivityIndex (B ε))) := by
  intro A C B
  have hA_skew : Aᴴ = -A := by
    simp [A, conjTranspose_smul]
  have hBH_C : (selfAdjointPart ℝ C : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of ![![0, 0], ![0, 1]] := by
    ext i j
    rw [selfAdjointPart_eq_half_smul_add_conjTranspose]
    fin_cases i <;> fin_cases j <;> simp [C, Complex.real_smul]
    norm_num
  have hBS_C : (skewAdjointPart ℝ C : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of ![![0, -1], ![1, 0]] := by
    ext i j
    rw [skewAdjointPart_eq_half_smul_sub_conjTranspose]
    fin_cases i <;> fin_cases j <;> simp [C, Complex.real_smul] <;> norm_num
  have hBH_B (ε : ℝ) : (selfAdjointPart ℝ (B ε) : Matrix (Fin 2) (Fin 2) ℂ) =
      (selfAdjointPart ℝ C : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hεA_skew : (((ε : ℂ) • A)ᴴ) = -((ε : ℂ) • A) := by
      rw [conjTranspose_smul, hA_skew, Complex.star_def, Complex.conj_ofReal, smul_neg]
    have hεA_self0 : (selfAdjointPart ℝ ((ε : ℂ) • A) : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
      rw [selfAdjointPart_eq_half_smul_add_conjTranspose, hεA_skew, add_neg_cancel, smul_zero]
    simp only [B, map_add, AddSubgroup.coe_add, hεA_self0, zero_add]
  have hBS_B (ε : ℝ) : (skewAdjointPart ℝ (B ε) : Matrix (Fin 2) (Fin 2) ℂ) =
      (ε : ℂ) • A + (skewAdjointPart ℝ C : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hεA_skew : (((ε : ℂ) • A)ᴴ) = -((ε : ℂ) • A) := by
      rw [conjTranspose_smul, hA_skew, Complex.star_def, Complex.conj_ofReal, smul_neg]
    have hεA_skew_part : (skewAdjointPart ℝ ((ε : ℂ) • A) : Matrix (Fin 2) (Fin 2) ℂ) =
        (ε : ℂ) • A := by
      rw [skewAdjointPart_eq_half_smul_sub_conjTranspose, hεA_skew, sub_neg_eq_add,
        ← two_smul ℂ ((ε : ℂ) • A), RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
      norm_num
    simp only [B, map_add, AddSubgroup.coe_add, hεA_skew_part]
  have hAcc (ε : ℝ) : (B ε).IsAccretive := by
    rw [isAccretive_iff_posSemidef_selfAdjointPart, hBH_B, hBH_C]
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · simp only [Fin.sum_univ_two, dotProduct, mulVec, of_apply, cons_val_zero, cons_val_one,
        Pi.star_apply, mul_zero, zero_mul, add_zero, zero_add, one_mul, Complex.star_def]
      rw [mul_comm, Complex.mul_conj]
      exact RCLike.ofReal_nonneg.mpr (Complex.normSq_nonneg _)
  have hGram0_not (ε : ℝ) : ¬ (hypocoercivityGram (B ε) 0).PosDef := by
    rw [posDef_hypocoercivityGram_iff_forall_skewAdjointPart (hAcc ε) 0]
    intro hall
    have hv0 : (![(1 : ℂ), 0] : Fin 2 → ℂ) = 0 := hall ![1, 0] fun j hj ↦ by
      obtain rfl : j = 0 := Nat.le_zero.mp hj
      ext i; fin_cases i <;> simp [hBH_B, hBH_C, mulVec, dotProduct, Fin.sum_univ_two]
    have h10 := congrFun hv0 0
    norm_num at h10
  have hGram1_pos (ε : ℝ) : (hypocoercivityGram (B ε) 1).PosDef := by
    rw [posDef_hypocoercivityGram_iff_forall_skewAdjointPart (hAcc ε) 1]
    intro v hv
    have hv0 := hv 0 (Nat.zero_le 1)
    have hv1 := hv 1 le_rfl
    rw [pow_zero, one_mulVec, hBH_B, hBH_C] at hv0
    rw [pow_one, hBH_B, hBH_C, hBS_B, hBS_C] at hv1
    have h_v1 : v 1 = 0 := by
      have h := congrFun hv0 1
      simpa [mulVec, dotProduct, Fin.sum_univ_two] using h
    have h_v0 : v 0 = 0 := by
      have h := congrFun hv1 1
      simpa [A, h_v1, mulVec, dotProduct, Fin.sum_univ_two] using h
    ext i; fin_cases i
    · exact h_v0
    · exact h_v1
  have hHC (ε : ℝ) : IsHypocoercive (B ε) :=
    (isHypocoercive_iff_exists_posDef_hypocoercivityGram (hAcc ε)).mpr ⟨1, hGram1_pos ε⟩
  have hIdx (ε : ℝ) : hypocoercivityIndex (B ε) = 1 := by
    rw [hypocoercivityIndex_eq_iff ⟨1, hGram1_pos ε⟩]
    refine ⟨hGram1_pos ε, fun j hj ↦ ?_⟩
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    exact hGram0_not ε
  have hNorm (ε t : ℝ) (_ : 0 ≤ t) :
      ‖NormedSpace.exp ((-t) • B ε)‖ = ‖NormedSpace.exp ((-t) • C)‖ := by
    let : NormedAlgebra ℝ (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.l2OpNormedAlgebraReal
    let : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℂ) := TauCeti.normedAlgebraRatOfReal
    have hsplit : (-t) • B ε =
        (((-t * ε : ℝ) : ℂ) * Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (-t) • C := by
      ext i j
      simp [B, A, Complex.real_smul]
      ring
    have hcomm : Commute ((((-t * ε : ℝ) : ℂ) * Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
        ((-t) • C) :=
      (Commute.one_left ((-t) • C)).smul_left _
    rw [hsplit, NormedSpace.exp_add_of_commute hcomm]
    exact l2_opNorm_exp_im_smul_one_mul_eq (-t * ε) _
  have hB0 : B 0 = C := by simp [B]
  have hCoeff (ε : ℝ) : shortTimeDecayCoeff (B ε) = shortTimeDecayCoeff C := by
    have hdecC : HasShortTimeDecay (fun t ↦ ‖NormedSpace.exp ((-t) • B ε)‖)
        ((2 * hypocoercivityIndex C + 1 : ℕ) : ℝ) (shortTimeDecayCoeff C) := by
      obtain ⟨δ, hδ, K, hK⟩ := hB0 ▸ hasShortTimeDecay_norm_exp_neg_smul (hAcc 0) (hHC 0)
      refine ⟨δ, hδ, K, fun t ht ↦ ?_⟩
      dsimp only
      rw [hNorm ε t ht.1]
      exact hK t ht
    have hcC_pos : 0 < shortTimeDecayCoeff C := hB0 ▸ shortTimeDecayCoeff_pos (hAcc 0) (hHC 0)
    exact (eq_shortTimeDecayCoeff (hAcc ε) (hHC ε) hcC_pos hdecC).2.symm
  refine ⟨fun ε ↦ ⟨hAcc ε, hHC ε, hIdx ε⟩, hNorm, hCoeff, ?_⟩
  rintro ⟨c₁, hc₁, _, _, hscale⟩
  have hcC_pos : 0 < shortTimeDecayCoeff C := hB0 ▸ shortTimeDecayCoeff_pos (hAcc 0) (hHC 0)
  let ε₀ : ℝ := Real.sqrt (shortTimeDecayCoeff C / (2 * c₁))
  have hε₀_pos : 0 < ε₀ := Real.sqrt_pos.mpr (by positivity)
  have hup := (hscale ε₀ hε₀_pos.ne').2
  rw [hIdx ε₀, hCoeff ε₀] at hup
  have hsq : ε₀ ^ 2 = shortTimeDecayCoeff C / (2 * c₁) := Real.sq_sqrt (by positivity)
  have hc₁_mul : c₁ * ε₀ ^ (2 * 1) = shortTimeDecayCoeff C / 2 := by
    change c₁ * ε₀ ^ 2 = _; rw [hsq]; field_simp [hc₁.ne']
  rw [hc₁_mul] at hup
  linarith

omit [Fintype n] [DecidableEq n] in
private lemma selfAdjointPart_real_smul_skew_add_psd {A C : Matrix n n ℂ}
    (hA : Aᴴ = -A) (hC : C.PosSemidef) (ε : ℝ) :
    (selfAdjointPart ℝ ((ε : ℂ) • A + C) : Matrix n n ℂ) = C ∧
    (skewAdjointPart ℝ ((ε : ℂ) • A + C) : Matrix n n ℂ) = (ε : ℂ) • A := by
  have hεA : (((ε : ℂ) • A)ᴴ) = -((ε : ℂ) • A) := by
    rw [conjTranspose_smul, hA, Complex.star_def, Complex.conj_ofReal, smul_neg]
  have hA_sa : (selfAdjointPart ℝ ((ε : ℂ) • A) : Matrix n n ℂ) = 0 := by
    rw [selfAdjointPart_eq_half_smul_add_conjTranspose, hεA, add_neg_cancel, smul_zero]
  have hA_sk : (skewAdjointPart ℝ ((ε : ℂ) • A) : Matrix n n ℂ) = (ε : ℂ) • A := by
    rw [skewAdjointPart_eq_half_smul_sub_conjTranspose, hεA, sub_neg_eq_add,
      ← two_smul ℂ ((ε : ℂ) • A), RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
    norm_num
  have hC_sa : (selfAdjointPart ℝ C : Matrix n n ℂ) = C :=
    (isSelfAdjoint_iff.mpr hC.isHermitian).coe_selfAdjointPart_apply ℝ
  have hC_sk : (skewAdjointPart ℝ C : Matrix n n ℂ) = 0 := by
    rw [skewAdjointPart_eq_half_smul_sub_conjTranspose, hC.isHermitian.eq, sub_self, smul_zero]
  exact ⟨by rw [map_add, AddSubgroup.coe_add, hA_sa, hC_sa, zero_add],
    by rw [map_add, AddSubgroup.coe_add, hA_sk, hC_sk, add_zero]⟩

private lemma posDef_hypocoercivityGram_smul_iff {A C : Matrix n n ℂ}
    (hA : Aᴴ = -A) (hC : C.PosSemidef) {ε : ℝ} (hε : ε ≠ 0) (k : ℕ) :
    (hypocoercivityGram ((ε : ℂ) • A + C) k).PosDef ↔
      (hypocoercivityGram (A + C) k).PosDef := by
  obtain ⟨hBH_ε, hBS_ε⟩ := selfAdjointPart_real_smul_skew_add_psd hA hC ε
  have h1 := selfAdjointPart_real_smul_skew_add_psd hA hC 1
  simp only [Complex.ofReal_one, one_smul] at h1
  have hAcc_ε : ((ε : ℂ) • A + C).IsAccretive := by
    rwa [isAccretive_iff_posSemidef_selfAdjointPart, hBH_ε]
  have hAcc_1 : (A + C).IsAccretive := by
    rwa [isAccretive_iff_posSemidef_selfAdjointPart, h1.1]
  rw [posDef_hypocoercivityGram_iff_forall_skewAdjointPart hAcc_ε k,
    posDef_hypocoercivityGram_iff_forall_skewAdjointPart hAcc_1 k, hBH_ε, hBS_ε, h1.1, h1.2]
  have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
  refine ⟨fun h v hv ↦ h v fun j hj ↦ ?_, fun h v hv ↦ h v fun j hj ↦ ?_⟩
  · rw [smul_pow, smul_mulVec, mulVec_smul, hv j hj, smul_zero]
  · have h0 := hv j hj
    rwa [smul_pow, smul_mulVec, mulVec_smul, smul_eq_zero_iff_right (pow_ne_zero j hεc)] at h0

private lemma filtrationKer_smul_eq {A C : Matrix n n ℂ}
    (hA : Aᴴ = -A) (hC : C.PosSemidef) {ε : ℝ} (hε : ε ≠ 0) (j : ℕ) :
    filtrationKer ((ε : ℂ) • A + C) j = filtrationKer (A + C) j := by
  obtain ⟨hBH_ε, hBS_ε⟩ := selfAdjointPart_real_smul_skew_add_psd hA hC ε
  have h1 := selfAdjointPart_real_smul_skew_add_psd hA hC 1
  simp only [Complex.ofReal_one, one_smul] at h1
  have hAcc_ε : ((ε : ℂ) • A + C).IsAccretive := by
    rwa [isAccretive_iff_posSemidef_selfAdjointPart, hBH_ε]
  have hAcc_1 : (A + C).IsAccretive := by
    rwa [isAccretive_iff_posSemidef_selfAdjointPart, h1.1]
  have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
  ext x
  rw [mem_filtrationKer_iff, mem_filtrationKer_iff]
  have hconv (B : Matrix n n ℂ) (hB : B.IsAccretive) :
      (∀ k ≤ j, toEuclideanCLM (𝕜 := ℂ) (CFC.sqrt (selfAdjointPart ℝ B : Matrix n n ℂ))
          (toEuclideanCLM (𝕜 := ℂ) (B ^ k) x) = 0) ↔
        (∀ k ≤ j, (selfAdjointPart ℝ B : Matrix n n ℂ) *ᵥ
          (((skewAdjointPart ℝ B : Matrix n n ℂ) ^ k) *ᵥ x.ofLp) = 0) := by
    rw [forall_le_selfAdjointPart_mulVec_skewAdjointPart_pow_eq_zero_iff]
    refine forall₂_congr fun k _ ↦ ?_
    rw [← sqrt_selfAdjointPart_mulVec_eq_zero_iff hB]
    exact ⟨fun h ↦ congrArg WithLp.ofLp h, fun h ↦ WithLp.ofLp_injective 2 h⟩
  rw [hconv _ hAcc_ε, hconv _ hAcc_1, hBH_ε, hBS_ε, h1.1, h1.2]
  refine forall₂_congr fun k _ ↦ ?_
  rw [smul_pow, smul_mulVec, mulVec_smul, smul_eq_zero_iff_right (pow_ne_zero k hεc)]

private lemma filtrationLayer_smul_eq {A C : Matrix n n ℂ}
    (hA : Aᴴ = -A) (hC : C.PosSemidef) {ε : ℝ} (hε : ε ≠ 0) (j : ℕ) :
    filtrationLayer ((ε : ℂ) • A + C) j = filtrationLayer (A + C) j := by
  cases j with
  | zero => rw [filtrationLayer_zero, filtrationLayer_zero, filtrationKer_smul_eq hA hC hε 0]
  | succ k =>
    rw [filtrationLayer_succ, filtrationLayer_succ, filtrationKer_smul_eq hA hC hε k,
      filtrationKer_smul_eq hA hC hε (k + 1)]

omit [DecidableEq n] in
private lemma starProjection_eq_of_submodule_eq {U₁ U₂ : Submodule ℂ (EuclideanSpace ℂ n)}
    (h : U₁ = U₂) (y : EuclideanSpace ℂ n) :
    U₁.starProjection y = U₂.starProjection y := by
  subst h; rfl

private lemma pow_smul_skew_add_psd_on_filtrationKer {A C : Matrix n n ℂ}
    (hA : Aᴴ = -A) (hC : C.PosSemidef) (ε : ℝ) :
    ∀ j : ℕ, ∀ w : EuclideanSpace ℂ n, (∀ k < j, w ∈ filtrationKer (A + C) k) →
      toEuclideanCLM (𝕜 := ℂ) (((ε : ℂ) • A + C) ^ j) w =
        ((ε : ℂ) ^ j) • toEuclideanCLM (𝕜 := ℂ) ((A + C) ^ j) w := by
  have h1 := selfAdjointPart_real_smul_skew_add_psd hA hC 1
  simp only [Complex.ofReal_one, one_smul] at h1
  have hAcc_1 : (A + C).IsAccretive := by
    rwa [isAccretive_iff_posSemidef_selfAdjointPart, h1.1]
  intro j
  induction j with
  | zero => intro w _; simp
  | succ j ih =>
    intro w hw
    have hw_prev : ∀ k < j, w ∈ filtrationKer (A + C) k :=
      fun k hk ↦ hw k (Nat.lt_succ_of_lt hk)
    have hj_mem : w ∈ filtrationKer (A + C) j := hw j (Nat.lt_succ_self j)
    have hCw_zero : C *ᵥ (((A + C) ^ j) *ᵥ w.ofLp) = 0 := by
      have h0 := congrArg WithLp.ofLp (mem_filtrationKer_iff.mp hj_mem j le_rfl)
      have hsq := (sqrt_selfAdjointPart_mulVec_eq_zero_iff hAcc_1 _).mp h0
      rwa [h1.1] at hsq
    apply WithLp.ofLp_injective 2
    have hih := congrArg WithLp.ofLp (ih w hw_prev)
    change ((((ε : ℂ) • A + C) ^ (j + 1)) *ᵥ w.ofLp) =
      ((ε : ℂ) ^ (j + 1)) • (((A + C) ^ (j + 1)) *ᵥ w.ofLp)
    change (((ε : ℂ) • A + C) ^ j) *ᵥ w.ofLp =
      ((ε : ℂ) ^ j) • (((A + C) ^ j) *ᵥ w.ofLp) at hih
    have hlhs : (((ε : ℂ) • A + C) ^ (j + 1)) *ᵥ w.ofLp =
        ((ε : ℂ) ^ (j + 1)) • (A *ᵥ (((A + C) ^ j) *ᵥ w.ofLp)) := by
      rw [pow_succ', ← mulVec_mulVec, hih, mulVec_smul, add_mulVec, smul_mulVec, hCw_zero,
        add_zero, smul_smul, mul_comm ((ε : ℂ) ^ j), ← pow_succ']
    have hrhs : (((A + C) ^ (j + 1)) *ᵥ w.ofLp) = A *ᵥ (((A + C) ^ j) *ᵥ w.ofLp) := by
      rw [pow_succ', ← mulVec_mulVec, add_mulVec, hCw_zero, add_zero]
    rw [hlhs, hrhs]

/-- Sharp repaired short-time `ε`-scaling theorem for Hamiltonian-dissipative splittings
`B ε = ε • A + C` with `Aᴴ = -A` and `C.PosSemidef`: if `(ε : ℂ) • A + C` is hypocoercive for all
`ε ≠ 0`, then for every `ε ≠ 0` it is accretive with constant hypocoercivity index
`hypocoercivityIndex ((ε : ℂ) • A + C) = hypocoercivityIndex (A + C)` and exact short-time decay
coefficient `shortTimeDecayCoeff ((ε : ℂ) • A + C) = shortTimeDecayCoeff (A + C) * ε ^ (2 * m)`,
yielding uniform positive two-sided `ε ^ (2 * m)` bounds. -/
theorem prop_ode_short_b [Nonempty n] {A C : Matrix n n ℂ}
    (hA : Aᴴ = -A) (hC : C.PosSemidef)
    (hHC : ∀ ε : ℝ, ε ≠ 0 → IsHypocoercive ((ε : ℂ) • A + C)) :
    (∀ ε : ℝ, ε ≠ 0 → ((ε : ℂ) • A + C).IsAccretive ∧
      hypocoercivityIndex ((ε : ℂ) • A + C) = hypocoercivityIndex (A + C) ∧
      shortTimeDecayCoeff ((ε : ℂ) • A + C) =
        shortTimeDecayCoeff (A + C) * ε ^ (2 * hypocoercivityIndex (A + C))) ∧
    (∃ c₁ > 0, ∃ c₂ > 0, ∀ ε : ℝ, ε ≠ 0 →
      0 < c₂ * ε ^ (2 * hypocoercivityIndex ((ε : ℂ) • A + C)) ∧
      c₂ * ε ^ (2 * hypocoercivityIndex ((ε : ℂ) • A + C)) ≤
        shortTimeDecayCoeff ((ε : ℂ) • A + C) ∧
      shortTimeDecayCoeff ((ε : ℂ) • A + C) ≤
        c₁ * ε ^ (2 * hypocoercivityIndex ((ε : ℂ) • A + C))) := by
  have h1_parts := selfAdjointPart_real_smul_skew_add_psd hA hC 1
  simp only [Complex.ofReal_one, one_smul] at h1_parts
  have hAcc1 : (A + C).IsAccretive := by
    rwa [isAccretive_iff_posSemidef_selfAdjointPart, h1_parts.1]
  have hHC1 : IsHypocoercive (A + C) := by
    simpa using hHC 1 one_ne_zero
  let m := hypocoercivityIndex (A + C)
  have hex1 : ∃ k : ℕ, (hypocoercivityGram (A + C) k).PosDef :=
    (isHypocoercive_iff_exists_posDef_hypocoercivityGram hAcc1).mp hHC1
  have hmain : ∀ ε : ℝ, ε ≠ 0 → ((ε : ℂ) • A + C).IsAccretive ∧
      hypocoercivityIndex ((ε : ℂ) • A + C) = m ∧
      shortTimeDecayCoeff ((ε : ℂ) • A + C) = shortTimeDecayCoeff (A + C) * ε ^ (2 * m) := by
    intro ε hε
    obtain ⟨hBH_ε, _⟩ := selfAdjointPart_real_smul_skew_add_psd hA hC ε
    have hAcc_ε : ((ε : ℂ) • A + C).IsAccretive := by
      rwa [isAccretive_iff_posSemidef_selfAdjointPart, hBH_ε]
    have hHC_ε : IsHypocoercive ((ε : ℂ) • A + C) := hHC ε hε
    have hex_ε : ∃ k : ℕ, (hypocoercivityGram ((ε : ℂ) • A + C) k).PosDef :=
      (isHypocoercive_iff_exists_posDef_hypocoercivityGram hAcc_ε).mp hHC_ε
    have hm_eq : hypocoercivityIndex ((ε : ℂ) • A + C) = m := by
      rw [hypocoercivityIndex_eq_iff hex_ε]
      obtain ⟨hm_pos, hm_min⟩ :=
        (hypocoercivityIndex_eq_iff hex1).mp (rfl : hypocoercivityIndex (A + C) = m)
      exact ⟨(posDef_hypocoercivityGram_smul_iff hA hC hε m).mpr hm_pos,
        fun j hj ↦ mt (posDef_hypocoercivityGram_smul_iff hA hC hε j).mp (hm_min j hj)⟩
    let Δ_ε := filtrationScaleCLM (A + C) m (fun j ↦ (ε : ℂ) ^ j)
    let Δ_inv := filtrationScaleCLM (A + C) m (fun j ↦ ((ε : ℂ)⁻¹) ^ j)
    have hF_eq (u : ℝ) (y : EuclideanSpace ℂ n) :
        filtrationMapZero ((ε : ℂ) • A + C) m u y = filtrationMapZero (A + C) m u (Δ_ε y) := by
      rw [filtrationMapZero_apply, filtrationMapZero_apply, hBH_ε, h1_parts.1]
      refine Finset.sum_congr rfl fun j _ ↦ congrArg _ ?_
      rw [starProjection_eq_of_submodule_eq (filtrationLayer_smul_eq hA hC hε (j : ℕ)) y,
        starProjection_filtrationScaleCLM_apply (A + C) m _ j y, map_smul]
      refine congrArg _ (pow_smul_skew_add_psd_on_filtrationKer hA hC ε (j : ℕ) _ fun k hk ↦ ?_)
      rcases j with ⟨j_val, hj_lt⟩
      cases j_val with
      | zero => exact absurd hk (Nat.not_lt_zero k)
      | succ j' =>
        have hw_mem := Submodule.starProjection_apply_mem (filtrationLayer (A + C) (j' + 1)) y
        rw [filtrationLayer_succ] at hw_mem
        exact mem_filtrationKer_iff.mpr fun i hi ↦
          mem_filtrationKer_iff.mp hw_mem.1 i (hi.trans (Nat.le_of_lt_succ hk))
    have hQ_eq (y : EuclideanSpace ℂ n) :
        Complex.re ⟪y, (rescaledLimitGram ((ε : ℂ) • A + C) m).toEuclideanLin y⟫_ℂ =
          Complex.re ⟪Δ_ε y, (rescaledLimitGram (A + C) m).toEuclideanLin (Δ_ε y)⟫_ℂ := by
      rw [re_inner_rescaledLimitGram, re_inner_rescaledLimitGram]
      simp_rw [hF_eq]
    have hproj_Δ (y : EuclideanSpace ℂ n) :
        ‖(filtrationLayer (A + C) m).starProjection (Δ_ε y)‖ ^ 2 =
          ε ^ (2 * m) * ‖(filtrationLayer (A + C) m).starProjection y‖ ^ 2 := by
      have h := starProjection_filtrationScaleCLM_apply (A + C) m
        (fun j ↦ (ε : ℂ) ^ j) ⟨m, Nat.lt_succ_self m⟩ y
      change (filtrationLayer (A + C) m).starProjection (Δ_ε y) =
        ((ε : ℂ) ^ m) • (filtrationLayer (A + C) m).starProjection y at h
      rw [h, norm_smul, mul_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, ← pow_mul,
        mul_comm m 2, pow_mul, sq_abs, ← pow_mul]
    have hc_le : shortTimeDecayCoeff ((ε : ℂ) • A + C) ≤
        shortTimeDecayCoeff (A + C) * ε ^ (2 * m) := by
      obtain ⟨y₁, hy₁_norm, hy₁_re⟩ :=
        exists_re_inner_rescaledLimitGram_eq_two_mul_shortTimeDecayCoeff hAcc1 hHC1
      let y := Δ_inv y₁
      have hΔy : Δ_ε y = y₁ := by
        dsimp only [y, Δ_ε, Δ_inv]
        rw [filtrationScaleCLM_apply_filtrationScaleCLM]
        have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
        have h1_fn : (fun j : ℕ ↦ (ε : ℂ) ^ j * ((ε : ℂ)⁻¹) ^ j) = fun _ ↦ 1 := by
          ext j; rw [← mul_pow, mul_inv_cancel₀ hεc, one_pow]
        rw [h1_fn, filtrationScaleCLM_apply]
        simp only [one_smul]
        exact eq_sum_starProjection_filtrationLayer_of_posDef hAcc1
          (hypocoercivityGram_hypocoercivityIndex_posDef hex1) y₁
      have hlow_ε := two_mul_shortTimeDecayCoeff_le_re_inner_rescaledLimitGram hAcc_ε hHC_ε y
      rw [hm_eq, starProjection_eq_of_submodule_eq (filtrationLayer_smul_eq hA hC hε m) y,
        hQ_eq y, hΔy, hy₁_re] at hlow_ε
      have hpy : ‖(filtrationLayer (A + C) m).starProjection y‖ ^ 2 = (ε ^ (2 * m))⁻¹ := by
        have hp := hproj_Δ y
        rw [hΔy, hy₁_norm, one_pow] at hp
        exact eq_inv_of_mul_eq_one_right hp.symm
      rw [hpy] at hlow_ε
      have hε_pos : 0 < ε ^ (2 * m) := by
        rw [pow_mul]; exact pow_pos (sq_pos_of_ne_zero hε) m
      have hmul := mul_le_mul_of_nonneg_right hlow_ε hε_pos.le
      rw [mul_assoc, inv_mul_cancel₀ hε_pos.ne', mul_one] at hmul
      linarith
    have hc_ge : shortTimeDecayCoeff (A + C) * ε ^ (2 * m) ≤
        shortTimeDecayCoeff ((ε : ℂ) • A + C) := by
      obtain ⟨y_ε, hy_ε_norm, hy_ε_re⟩ :=
        exists_re_inner_rescaledLimitGram_eq_two_mul_shortTimeDecayCoeff hAcc_ε hHC_ε
      rw [hm_eq, starProjection_eq_of_submodule_eq (filtrationLayer_smul_eq hA hC hε m) y_ε]
        at hy_ε_norm
      rw [hm_eq, hQ_eq y_ε] at hy_ε_re
      have hlow_1 := two_mul_shortTimeDecayCoeff_le_re_inner_rescaledLimitGram hAcc1 hHC1 (Δ_ε y_ε)
      change 2 * shortTimeDecayCoeff (A + C) *
          ‖(filtrationLayer (A + C) m).starProjection (Δ_ε y_ε)‖ ^ 2 ≤
        Complex.re ⟪Δ_ε y_ε, (rescaledLimitGram (A + C) m).toEuclideanLin (Δ_ε y_ε)⟫_ℂ at hlow_1
      rw [hproj_Δ y_ε, hy_ε_norm, one_pow, mul_one, hy_ε_re] at hlow_1
      linarith
    exact ⟨hAcc_ε, hm_eq, le_antisymm hc_le hc_ge⟩
  refine ⟨hmain, shortTimeDecayCoeff (A + C), shortTimeDecayCoeff_pos hAcc1 hHC1,
    shortTimeDecayCoeff (A + C), shortTimeDecayCoeff_pos hAcc1 hHC1, fun ε hε ↦ ?_⟩
  obtain ⟨_, hm_eq, hc_eq⟩ := hmain ε hε
  rw [hm_eq, hc_eq]
  have hε_pos : 0 < ε ^ (2 * m) := by
    rw [pow_mul]; exact pow_pos (sq_pos_of_ne_zero hε) m
  have hc1_pos := shortTimeDecayCoeff_pos hAcc1 hHC1
  refine ⟨mul_pos hc1_pos hε_pos, ?_, ?_⟩ <;> linarith

end EpsilonScaling

/-! ### 4. Short-Time Propagator Asymptotics for Shifted-Hypocoercive Matrices -/

section ShiftedPropagator
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- Short-time propagator decay for shifted-hypocoercive matrices: if `shiftedMatrix B` is
hypocoercive on `[Nonempty n]`, then `3 ≤ 2 * shiftedHypocoercivityIndex B + 1` and
`‖NormedSpace.exp ((-t) • B)‖ = Real.exp (-λ_min(B_H) * t) * (1 - c * t ^ (2 * m_SHC + 1)) +
O(t ^ (2 * m_SHC + 2))` with `c = shortTimeDecayCoeff (shiftedMatrix B) > 0`. -/
theorem cor_mB_shc_decay {B : Matrix n n ℂ} (hSHC : IsHypocoercive (shiftedMatrix B)) :
    let mSHC := shiftedHypocoercivityIndex B
    let lamMin := (isHermitian_selfAdjointPart B).minEigenvalue
    3 ≤ 2 * mSHC + 1 ∧
      ∃ c > 0, ∃ ε > 0, ∃ K : ℝ,
        (∀ t ∈ Set.Ico (0 : ℝ) ε,
          |‖NormedSpace.exp ((-t) • B)‖ -
              Real.exp (-lamMin * t) * (1 - c * t ^ (2 * mSHC + 1))| ≤
            K * Real.exp (-lamMin * t) * t ^ (2 * mSHC + 2)) ∧
        (∀ t ∈ Set.Ico (0 : ℝ) ε,
          |‖NormedSpace.exp ((-t) • B)‖ -
              Real.exp (-lamMin * t) * (1 - c * t ^ (2 * mSHC + 1))| ≤
            (K * Real.exp (|lamMin| * ε)) * t ^ (2 * mSHC + 2)) := by
  intro mSHC lamMin
  let B_sh := shiftedMatrix B
  have hAcc : B_sh.IsAccretive := isAccretive_shiftedMatrix B
  have hex : ∃ k : ℕ, (hypocoercivityGram B_sh k).PosDef :=
    (isHypocoercive_iff_exists_posDef_hypocoercivityGram hAcc).mp hSHC
  have hm_ge_one : 1 ≤ mSHC := by
    by_contra hlt
    have hm0 : hypocoercivityIndex B_sh = 0 := Nat.lt_one_iff.mp (not_le.mp hlt)
    have hpos0 : (hypocoercivityGram B_sh 0).PosDef :=
      hm0 ▸ hypocoercivityGram_hypocoercivityIndex_posDef hex
    let hH := isHermitian_selfAdjointPart B
    obtain ⟨i, hi⟩ := hH.isLeast_range_eigenvalues_minEigenvalue.1
    let u := hH.eigenvectorBasis i
    have hu_norm : ‖u‖ = 1 := hH.eigenvectorBasis.norm_eq_one i
    have hu_ne : u.ofLp ≠ 0 := fun h0 ↦ by
      have : u = 0 := WithLp.ofLp_injective 2 h0
      simp [this] at hu_norm
    have hu_eig : (selfAdjointPart ℝ B : Matrix n n ℂ) *ᵥ u.ofLp = (lamMin : ℂ) • u.ofLp := by
      have h1 := congrArg WithLp.ofLp (hH.toEuclideanLin_eigenvectorBasis i)
      rw [hi] at h1; exact h1
    have hu_zero : (selfAdjointPart ℝ B_sh : Matrix n n ℂ) *ᵥ u.ofLp = 0 := by
      rw [selfAdjointPart_shiftedMatrix, sub_mulVec, hu_eig, smul_mulVec, one_mulVec, sub_self]
    have hall := (posDef_hypocoercivityGram_iff_forall_pow hAcc 0).mp hpos0
    exact hu_ne (hall u.ofLp fun k hk ↦ by
      obtain rfl : k = 0 := Nat.le_zero.mp hk
      rwa [pow_zero, one_mulVec])
  have hdeg : 3 ≤ 2 * mSHC + 1 := by omega
  have hc_pos : 0 < shortTimeDecayCoeff B_sh := shortTimeDecayCoeff_pos hAcc hSHC
  have hdec := hasShortTimeDecay_natCast_iff.mp (hasShortTimeDecay_norm_exp_neg_smul hAcc hSHC)
  obtain ⟨ε, hε, K, hK⟩ := hdec
  have hnorm_fac (t : ℝ) : ‖NormedSpace.exp ((-t) • B)‖ =
      Real.exp (-lamMin * t) * ‖NormedSpace.exp ((-t) • B_sh)‖ := by
    let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
    let : NormedAlgebra ℚ (Matrix n n ℂ) := TauCeti.normedAlgebraRatOfReal
    have hsmul_one : (lamMin : ℂ) • (1 : Matrix n n ℂ) = lamMin • (1 : Matrix n n ℂ) :=
      (RCLike.real_smul_eq_coe_smul (K := ℂ) lamMin (1 : Matrix n n ℂ)).symm
    have hsmul : (-t) • B = (-lamMin * t) • (1 : Matrix n n ℂ) + (-t) • B_sh := by
      dsimp only [B_sh]
      rw [shiftedMatrix_def]
      change (-t) • B = (-lamMin * t) • (1 : Matrix n n ℂ) +
        (-t) • (B - (lamMin : ℂ) • (1 : Matrix n n ℂ))
      rw [hsmul_one, smul_sub, smul_smul, show -t * lamMin = -lamMin * t by ring, add_sub_cancel]
    rw [hsmul, Matrix.exp_add_of_commute _ _
      ((Commute.one_left ((-t) • B_sh)).smul_left (-lamMin * t)),
      NormedSpace.exp_real_smul_one, Matrix.smul_mul, Matrix.one_mul, norm_smul,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
  refine ⟨hdeg, shortTimeDecayCoeff B_sh, hc_pos, ε, hε, max 0 K, ⟨?_, ?_⟩⟩
  · intro t ht
    rw [hnorm_fac t, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hb : |‖NormedSpace.exp ((-t) • B_sh)‖ -
        (1 - shortTimeDecayCoeff B_sh * t ^ (2 * mSHC + 1))| ≤
        max 0 K * t ^ (2 * mSHC + 2) :=
      (hK t ht).trans (mul_le_mul_of_nonneg_right (le_max_right 0 K) (pow_nonneg ht.1 _))
    exact (mul_le_mul_of_nonneg_left hb (Real.exp_nonneg _)).trans_eq (by ring)
  · intro t ht
    rw [hnorm_fac t, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hb : |‖NormedSpace.exp ((-t) • B_sh)‖ -
        (1 - shortTimeDecayCoeff B_sh * t ^ (2 * mSHC + 1))| ≤
        max 0 K * t ^ (2 * mSHC + 2) :=
      (hK t ht).trans (mul_le_mul_of_nonneg_right (le_max_right 0 K) (pow_nonneg ht.1 _))
    have hexp_le : Real.exp (-lamMin * t) ≤ Real.exp (|lamMin| * ε) := by
      refine Real.exp_le_exp.mpr ?_
      calc -lamMin * t ≤ |-lamMin| * t := mul_le_mul_of_nonneg_right (le_abs_self _) ht.1
        _ = |lamMin| * t := by rw [abs_neg]
        _ ≤ |lamMin| * ε := mul_le_mul_of_nonneg_left ht.2.le (abs_nonneg _)
    calc Real.exp (-lamMin * t) *
          |‖NormedSpace.exp ((-t) • B_sh)‖ -
            (1 - shortTimeDecayCoeff B_sh * t ^ (2 * mSHC + 1))|
        ≤ Real.exp (|lamMin| * ε) * (max 0 K * t ^ (2 * mSHC + 2)) :=
          mul_le_mul hexp_le hb (abs_nonneg _) (Real.exp_nonneg _)
      _ = (max 0 K * Real.exp (|lamMin| * ε)) * t ^ (2 * mSHC + 2) := by ring

end ShiftedPropagator

end Papers.arxiv_2204_13033

end
