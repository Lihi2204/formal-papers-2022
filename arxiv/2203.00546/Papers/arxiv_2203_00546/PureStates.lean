module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhan Yu, Xuanqiang Zhao, Benchi Zhao, Xin
   Wang, "Optimal quantum dataset for learning a unitary transformation", arXiv:2203.00546,
   https://arxiv.org/abs/2203.00546, DOI: https://doi.org/10.1103/PhysRevApplied.19.034017.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00546.QuantumRisk
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Trace

/-!
# Minimum size of training datasets with pure states

This module formalizes Section II.B and the corresponding Appendix proofs of Yu, Zhao, Zhao, and
Wang (`arXiv:2203.00546`):

* `lemma_worst_case_orthonormal_basis` (Appendix Lemma S1, `main.tex:739-748`): training on an
  orthonormal basis of `2^n` pure states (`n ≥ 1`) has worst-case quantum risk
  `1 - 1 / (2^n + 1)`.
* `prop_upper_bound_quantum_risk` (Proposition 1, `main.tex:418-420`, `750-791`): for
  `N / 2 ≤ t ≤ N` nonorthogonal linearly independent pure states,
  `R_U(V) ≤ 1 - (N + (2t - N)²) / (N (N + 1))`.
* `corollary_pure_states_sufficient` (Appendix Corollary S1, `main.tex:793-798`): `2^n`
  nonorthogonal linearly independent pure states achieve `R_U(V) = 0`.
* `exists_nonorthogonal_linearIndependent_pureStates`: explicit non-degenerate construction of `t`
  mutually nonorthogonal linearly independent unit vectors for any `t ≤ N` (establishing both
  existence of a sufficient `2^n`-state pure dataset and joint non-vacuity of Proposition 1 and
  Corollary S1).
* `pure_states_lt_two_pow_insufficient`: fewer than `2^n` pure states (`n ≥ 1`) are never
  sufficient for learning a unitary, yielding `t_min = 2^n` for pure-state datasets
  (`main.tex:424`).
-/

public section

noncomputable section

open Matrix Cslib.Quantum
open scoped InnerProductSpace

namespace Papers.arxiv_2203_00546

section LinearAlgebraHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Trace of a matrix `W` expressed via any orthonormal basis `b` of `EuclideanSpace ℂ ι`:
`Tr(W) = ∑ a, ⟪b a, W (b a)⟫`. -/
private lemma trace_eq_sum_inner_orthonormalBasis {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℂ (EuclideanSpace ℂ ι)) (W : Matrix ι ι ℂ) :
    W.trace = ∑ a : κ, inner ℂ (b a) (W.toEuclideanLin (b a)) := by
  classical
  have htr_lin : W.trace = LinearMap.trace ℂ (EuclideanSpace ℂ ι) W.toEuclideanLin := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (EuclideanSpace.basisFun ι ℂ).toBasis W.toEuclideanLin]
    congr 1
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, toEuclideanLin_ofLp]
    simp [EuclideanSpace.basisFun_apply, mulVec, dotProduct, EuclideanSpace.single]
  rw [htr_lin, LinearMap.trace_eq_matrix_trace ℂ b.toBasis]
  simp only [trace, diag_apply, LinearMap.toMatrix_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simpa [OrthonormalBasis.coe_toBasis_repr_apply] using
    (b.repr_apply_apply (W.toEuclideanLin (b a)) a)

/-- Matrix whose columns are the vectors of an orthonormal basis `b` is unitary. -/
private lemma matrix_of_orthonormalBasis_mem_unitaryGroup
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) :
    (Matrix.of fun i j ↦ (b j).ofLp i) ∈ unitaryGroup ι ℂ := by
  rw [mem_unitaryGroup_iff']
  ext j k
  rw [Matrix.mul_apply, Matrix.one_apply]
  have horth : inner ℂ (b j) (b k) = if j = k then 1 else 0 :=
    orthonormal_iff_ite.mp b.orthonormal j k
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at horth
  rw [← horth]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

/-- A reflection `2 P_S - I` across a subspace `S ⊆ EuclideanSpace ℂ ι` represented as a unitary
matrix fixing `S` and negating `Sᗮ`. -/
private lemma exists_unitary_reflection (S : Submodule ℂ (EuclideanSpace ℂ ι)) :
    ∃ W : unitaryGroup ι ℂ,
      (∀ v ∈ S, applyUnitary W v = v) ∧
      (∀ v ∈ Sᗮ, applyUnitary W v = -v) := by
  let P : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι := S.starProjection
  let R : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι :=
    (2 : ℂ) • P.toLinearMap - LinearMap.id
  let Wmat : Matrix ι ι ℂ := Matrix.toEuclideanLin.symm R
  have hWlin : Wmat.toEuclideanLin = R := Matrix.toEuclideanLin.apply_symm_apply R
  have hR_S : ∀ v ∈ S, R v = v := fun v hv ↦ by
    simp only [R, LinearMap.sub_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
      LinearMap.id_apply, P, Submodule.starProjection_eq_self_iff.mpr hv]
    module
  have hP_orth : ∀ v ∈ Sᗮ, P v = 0 := by
    intro v hv
    have hmemS : P v ∈ S := Submodule.starProjection_apply_mem S v
    have hmemP : P v ∈ Sᗮ := by
      have hsub : v - P v ∈ Sᗮ := Submodule.sub_starProjection_mem_orthogonal v
      have hEq : P v = v - (v - P v) := (sub_sub_cancel v (P v)).symm
      rw [hEq]
      exact Sᗮ.sub_mem hv hsub
    have hbot : P v ∈ (⊥ : Submodule ℂ (EuclideanSpace ℂ ι)) := by
      rw [← Submodule.inf_orthogonal_eq_bot S]
      exact ⟨hmemS, hmemP⟩
    exact hbot
  have hR_orth : ∀ v ∈ Sᗮ, R v = -v := fun v hv ↦ by
    simp only [R, LinearMap.sub_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
      LinearMap.id_apply, hP_orth v hv, smul_zero, zero_sub]
  have hR_norm : ∀ v : EuclideanSpace ℂ ι, ‖R v‖ = ‖v‖ := by
    intro v
    set u := P v
    set w := v - P v
    have hsplit : v = u + w := (add_sub_cancel u v).symm
    have hv1 : u ∈ S := Submodule.starProjection_apply_mem S v
    have hv2 : w ∈ Sᗮ := Submodule.sub_starProjection_mem_orthogonal v
    have horth : inner ℂ u w = 0 := (S.mem_orthogonal _).mp hv2 _ hv1
    have horth' : inner ℂ w u = 0 := by
      rw [← inner_conj_symm, horth, map_zero]
    have hRv : R v = u - w := by
      conv_lhs => rw [hsplit]
      rw [map_add, hR_S _ hv1, hR_orth _ hv2]
      abel
    have hsq : ‖R v‖ ^ 2 = ‖v‖ ^ 2 := by
      have hin : inner ℂ (R v) (R v) = inner ℂ v v := by
        rw [hRv]
        conv_rhs => rw [hsplit]
        rw [inner_sub_left, inner_sub_right u u w, inner_sub_right w u w,
          inner_add_left, inner_add_right u u w, inner_add_right w u w, horth, horth']
        ring
      have hre := congrArg Complex.re hin
      simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
        ← Complex.ofReal_pow, Complex.ofReal_re] using hre
    nlinarith [norm_nonneg (R v), norm_nonneg v]
  have hW_mem : Wmat ∈ unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    have hinner : ∀ u v : EuclideanSpace ℂ ι,
        inner ℂ (Wmat.toEuclideanLin u) (Wmat.toEuclideanLin v) = inner ℂ u v := by
      intro u v
      rw [hWlin]
      have hpol := inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) (R u) (R v)
      have hpol' := inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) u v
      rw [hpol, hpol']
      simp only [← map_add, ← map_sub, ← map_smul, hR_norm]
    ext j k
    have hj := hinner (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      toEuclideanLin_ofLp, toEuclideanLin_ofLp] at hj
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsingle : ∀ (a x : ι), (EuclideanSpace.single a (1 : ℂ)).ofLp x =
        if x = a then 1 else 0 := fun a x ↦ by
      simp [EuclideanSpace.single]
    have hleft :
        (star (Wmat *ᵥ (EuclideanSpace.single j (1 : ℂ)).ofLp) ⬝ᵥ
          (Wmat *ᵥ (EuclideanSpace.single k (1 : ℂ)).ofLp)) =
        ∑ x : ι, star (Wmat x j) * Wmat x k := by
      simp only [dotProduct, Pi.star_apply, mulVec, hsingle]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have h1 : (∑ y : ι, Wmat x y * if y = j then (1 : ℂ) else 0) = Wmat x j := by simp
      have h2 : (∑ y : ι, Wmat x y * if y = k then (1 : ℂ) else 0) = Wmat x k := by simp
      rw [h1, h2]
    have hright :
        (star (EuclideanSpace.single j (1 : ℂ)).ofLp ⬝ᵥ
          (EuclideanSpace.single k (1 : ℂ)).ofLp) = if j = k then (1 : ℂ) else 0 := by
      simp only [dotProduct, Pi.star_apply, hsingle]
      rw [Finset.sum_eq_single j]
      · by_cases hjk : j = k <;> simp [hjk]
      · intro b _ hbj; simp [hbj]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hsum_eq : ∑ x : ι, star (Wmat x j) * Wmat x k = if j = k then 1 else 0 := by
      rw [← hleft, ← hright]
      simpa [dotProduct_comm] using hj
    rw [← hsum_eq]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp
  refine ⟨⟨Wmat, hW_mem⟩, ?_, ?_⟩
  · intro v hv
    rw [applyUnitary_eq_toEuclideanLin, hWlin]
    exact hR_S v hv
  · intro v hv
    rw [applyUnitary_eq_toEuclideanLin, hWlin]
    exact hR_orth v hv

end LinearAlgebraHelpers

section PureStateResults

/-- **Appendix Lemma S1** (`lemma: worst case for an orthogonal basis`, `main.tex:739-748`, cited at
`main.tex:413`): when learning an `n`-qubit unitary (`n ≥ 1`) with an orthonormal basis of `2^n`
pure states under perfect training, the quantum risk is bounded above by `1 - 1 / (2^n + 1)` and
this worst-case risk is attained. -/
theorem lemma_worst_case_orthonormal_basis {n : ℕ} (hn : 0 < n)
    (x : OrthonormalBasis (QubitBasis n) ℂ (EuclideanSpace ℂ (QubitBasis n)))
    (U : unitaryGroup (QubitBasis n) ℂ) :
    (∀ V : unitaryGroup (QubitBasis n) ℂ,
      (∀ j : QubitBasis n, conjUnitary U (pureState (x j)) = conjUnitary V (pureState (x j))) →
        quantumRisk U V ≤ 1 - 1 / ((2 : ℝ) ^ n + 1)) ∧
    (∃ V : unitaryGroup (QubitBasis n) ℂ,
      (∀ j : QubitBasis n, conjUnitary U (pureState (x j)) = conjUnitary V (pureState (x j))) ∧
        quantumRisk U V = 1 - 1 / ((2 : ℝ) ^ n + 1)) := by
  constructor
  · intro V _
    simpa [card_qubitBasis] using quantumRisk_le_worst_case U V
  · -- Construct `W = B * D * B⁻¹` diagonal in basis `x` with half `+1` and half `-1` phases.
    let Bmat : Matrix (QubitBasis n) (QubitBasis n) ℂ := Matrix.of fun i j ↦ (x j).ofLp i
    let B : unitaryGroup (QubitBasis n) ℂ := ⟨Bmat, matrix_of_orthonormalBasis_mem_unitaryGroup x⟩
    let Dmat : Matrix (QubitBasis n) (QubitBasis n) ℂ :=
      diagonal fun j ↦ if j ⟨0, hn⟩ then (-1 : ℂ) else 1
    have hD_mem : Dmat ∈ unitaryGroup (QubitBasis n) ℂ := by
      rw [Matrix.diagonal_mem_unitary, Unitary.mem_iff]
      constructor <;>
      · ext j
        by_cases hj : j ⟨0, hn⟩ <;> simp [hj]
    let D : unitaryGroup (QubitBasis n) ℂ := ⟨Dmat, hD_mem⟩
    let W : unitaryGroup (QubitBasis n) ℂ := B * D * B⁻¹
    let V : unitaryGroup (QubitBasis n) ℂ := U * W
    refine ⟨V, ?_, ?_⟩
    · intro j
      have hsingle : ∀ (a k : QubitBasis n), (EuclideanSpace.single a (1 : ℂ)).ofLp k =
          if k = a then 1 else 0 := fun a k ↦ by
        simp [EuclideanSpace.single]
      have hB_single : applyUnitary B (EuclideanSpace.single j 1) = x j := by
        ext i
        rw [applyUnitary_ofLp]
        simp [B, Bmat, mulVec, dotProduct, EuclideanSpace.single]
      have hBinv : applyUnitary B⁻¹ (x j) = EuclideanSpace.single j 1 := by
        rw [← hB_single, ← applyUnitary_mul, inv_mul_cancel, applyUnitary_one]
      have hD_single : applyUnitary D (EuclideanSpace.single j 1) =
          (if j ⟨0, hn⟩ then (-1 : ℂ) else 1) • EuclideanSpace.single j 1 := by
        ext i
        rw [applyUnitary_ofLp]
        simp only [D, Dmat, mulVec_diagonal, PiLp.smul_apply, smul_eq_mul, hsingle]
        by_cases hij : i = j <;> simp [hij]
      have hW_x : applyUnitary W (x j) = (if j ⟨0, hn⟩ then (-1 : ℂ) else 1) • x j := by
        calc applyUnitary W (x j)
            = applyUnitary B (applyUnitary D (applyUnitary B⁻¹ (x j))) := by
                simp only [W, applyUnitary_mul]
          _ = applyUnitary B (applyUnitary D (EuclideanSpace.single j 1)) := by rw [hBinv]
          _ = applyUnitary B ((if j ⟨0, hn⟩ then (-1 : ℂ) else 1) •
                EuclideanSpace.single j 1) := by rw [hD_single]
          _ = (if j ⟨0, hn⟩ then (-1 : ℂ) else 1) •
                applyUnitary B (EuclideanSpace.single j 1) := by
                simp only [applyUnitary_eq_toEuclideanLin, map_smul]
          _ = (if j ⟨0, hn⟩ then (-1 : ℂ) else 1) • x j := by rw [hB_single]
      have hW_fix : conjUnitary W (pureState (x j)) = pureState (x j) := by
        rw [conjUnitary_pureState, hW_x, pureState_smul_of_norm_eq_one]
        by_cases hj : j ⟨0, hn⟩ <;> simp [hj]
      exact (conjUnitary_eq_iff_inv_mul U V (pureState (x j))).mpr (by simpa [V] using hW_fix)
    · rw [quantumRisk_qubits_eq]
      have hUV : U⁻¹ * V = W := by simp [V]
      rw [hUV]
      have htrW : (W : Matrix (QubitBasis n) (QubitBasis n) ℂ).trace = 0 := by
        have hBB : B.1ᴴ * B.1 = 1 :=
          (Matrix.star_eq_conjTranspose B.1) ▸ mem_unitaryGroup_iff'.mp B.2
        have hconj : (W : Matrix (QubitBasis n) (QubitBasis n) ℂ).trace = Dmat.trace := by
          change (B.1 * Dmat * B.1ᴴ).trace = Dmat.trace
          rw [trace_mul_cycle, hBB, Matrix.one_mul]
        rw [hconj, trace_diagonal]
        let boolNotEquiv : Bool ≃ Bool :=
          { toFun := (!·)
            invFun := (!·)
            left_inv := Bool.not_not
            right_inv := Bool.not_not }
        let flip : QubitBasis n ≃ QubitBasis n :=
          Equiv.piCongrRight fun k ↦
            if k = ⟨0, hn⟩ then boolNotEquiv else Equiv.refl Bool
        have hneg : ∀ j : QubitBasis n,
            (if flip j ⟨0, hn⟩ then (-1 : ℂ) else 1) =
              -(if j ⟨0, hn⟩ then (-1 : ℂ) else 1) := fun j ↦ by
          have hf : flip j ⟨0, hn⟩ = !j ⟨0, hn⟩ := by simp [flip, boolNotEquiv]
          rw [hf]
          cases j ⟨0, hn⟩ <;> simp
        have hsum_eq :
            ∑ j : QubitBasis n, (if j ⟨0, hn⟩ then (-1 : ℂ) else 1) =
            -(∑ j : QubitBasis n, (if j ⟨0, hn⟩ then (-1 : ℂ) else 1)) := by
          calc ∑ j : QubitBasis n, (if j ⟨0, hn⟩ then (-1 : ℂ) else 1)
              = ∑ j : QubitBasis n, (if flip j ⟨0, hn⟩ then (-1 : ℂ) else 1) :=
                  (Equiv.sum_comp flip _).symm
            _ = ∑ j : QubitBasis n, -(if j ⟨0, hn⟩ then (-1 : ℂ) else 1) :=
                  Finset.sum_congr rfl fun j _ ↦ hneg j
            _ = -(∑ j : QubitBasis n, (if j ⟨0, hn⟩ then (-1 : ℂ) else 1)) := by
                  rw [Finset.sum_neg_distrib]
        have h2 : (2 : ℂ) * ∑ j : QubitBasis n, (if j ⟨0, hn⟩ then (-1 : ℂ) else 1) = 0 := by
          linear_combination hsum_eq
        exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
      rw [htrW, norm_zero, zero_pow two_ne_zero, add_zero]
      have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
      have h2n1 : (2 : ℝ) ^ n + 1 ≠ 0 := by positivity
      field_simp [h2n, h2n1]

/-- **Proposition 1 (general finite dimension)** (`prop:Upper bound of quantum risk`,
`main.tex:418-420`, `750-791`): if a model `V` achieves perfect training on `t` mutually
nonorthogonal linearly independent pure states with `N / 2 ≤ t ≤ N`, then
`R_U(V) ≤ 1 - (N + (2t - N)²) / (N (N + 1))`. -/
theorem prop_upper_bound_quantum_risk_general {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {t : ℕ} (U V : unitaryGroup ι ℂ) (x : Fin t → EuclideanSpace ℂ ι)
    (hnorm : ∀ j : Fin t, ‖x j‖ = 1)
    (hli : LinearIndependent ℂ x)
    (hnonorth : ∀ j k : Fin t, inner ℂ (x j) (x k) ≠ 0)
    (hlo : Fintype.card ι ≤ 2 * t)
    (hpt : PerfectTraining U V (fun j ↦ pureState (x j))) :
    quantumRisk U V ≤
      1 - ((Fintype.card ι : ℝ) + (2 * (t : ℝ) - (Fintype.card ι : ℝ)) ^ 2) /
        ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1)) := by
  set W : unitaryGroup ι ℂ := U⁻¹ * V
  have hW_fix : ∀ j : Fin t, conjUnitary W (pureState (x j)) = pureState (x j) := fun j ↦
    (conjUnitary_eq_iff_inv_mul U V (pureState (x j))).mp ((perfectTraining_iff U V _).mp hpt j)
  -- Step 1: Each `x j` is an eigenvector of `W` with unit-modulus eigenvalue `e^{i θ_j}`.
  have heig : ∀ j : Fin t, ∃ c : ℂ, ‖c‖ = 1 ∧ applyUnitary W (x j) = c • x j := by
    intro j
    have hpure : pureState (x j) = pureState (applyUnitary W (x j)) := by
      rw [← conjUnitary_pureState, hW_fix j]
    obtain ⟨θ, hθ⟩ := (pureState_eq_iff_exists_phase (hnorm j) (by simp [hnorm j])).mp hpure
    exact ⟨Complex.exp (θ * Complex.I), Complex.norm_exp_ofReal_mul_I θ, hθ⟩
  -- Step 2: Mutual nonorthogonality forces all phases `c_j` to be equal to a common phase `c`.
  have ht_pos : 0 < t := by
    have hcard : 0 < Fintype.card ι := Fintype.card_pos
    omega
  let j₀ : Fin t := ⟨0, ht_pos⟩
  obtain ⟨c, hc_norm, hc0⟩ := heig j₀
  have hW_x : ∀ j : Fin t, applyUnitary W (x j) = c • x j := by
    intro j
    obtain ⟨cj, _, hcj⟩ := heig j
    have hinner : inner ℂ (x j₀) (x j) = (star c * cj) * inner ℂ (x j₀) (x j) := by
      calc inner ℂ (x j₀) (x j)
          = inner ℂ (applyUnitary W (x j₀)) (applyUnitary W (x j)) :=
              (inner_applyUnitary W _ _).symm
        _ = inner ℂ (c • x j₀) (cj • x j) := by rw [hc0, hcj]
        _ = (star c * cj) * inner ℂ (x j₀) (x j) := by
              rw [inner_smul_left, inner_smul_right]
              change star c * (cj * inner ℂ (x j₀) (x j)) = _
              ring
    have hmul1 : star c * cj = 1 := by
      have h0 : (1 - star c * cj) * inner ℂ (x j₀) (x j) = 0 := by linear_combination hinner
      have h1 := (mul_eq_zero.mp h0).resolve_right (hnonorth j₀ j)
      exact (sub_eq_zero.mp h1).symm
    have hcc : c * star c = 1 := by
      change c * starRingEnd ℂ c = 1
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc_norm]
      norm_num
    have hcj_eq : cj = c := by
      calc cj = (c * star c) * cj := by rw [hcc, one_mul]
        _ = c * (star c * cj) := mul_assoc _ _ _
        _ = c := by rw [hmul1, mul_one]
    rw [hcj, hcj_eq]
  -- Step 3: `W` acts as `c • id` on `S = span(range x)` of dimension `t`.
  let S : Submodule ℂ (EuclideanSpace ℂ ι) := Submodule.span ℂ (Set.range x)
  have hW_S : ∀ v ∈ S, (W : Matrix ι ι ℂ).toEuclideanLin v = c • v := by
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨j, rfl⟩
      rw [← applyUnitary_eq_toEuclideanLin]
      exact hW_x j
    · simp
    · intro u w _ _ hu hw
      rw [map_add, hu, hw, smul_add]
    · intro a u _ hu
      rw [map_smul, hu, smul_comm]
  have hdimS : Module.finrank ℂ S = t := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hdimE : Module.finrank ℂ (EuclideanSpace ℂ ι) = Fintype.card ι :=
    finrank_euclideanSpace
  have hdimP : Module.finrank ℂ Sᗮ = Fintype.card ι - t := by
    have hadd := S.finrank_add_finrank_orthogonal
    omega
  -- Step 4: Evaluate `Tr(W)` in an orthonormal basis adapted to `S ⊕ Sᗮ`.
  let bS : OrthonormalBasis (Fin (Module.finrank ℂ S)) ℂ S := stdOrthonormalBasis ℂ S
  let bP : OrthonormalBasis (Fin (Module.finrank ℂ Sᗮ)) ℂ Sᗮ := stdOrthonormalBasis ℂ Sᗮ
  let vSum : Fin (Module.finrank ℂ S) ⊕ Fin (Module.finrank ℂ Sᗮ) → EuclideanSpace ℂ ι :=
    Sum.elim (fun a ↦ (bS a : EuclideanSpace ℂ ι)) (fun r ↦ (bP r : EuclideanSpace ℂ ι))
  have horth : Orthonormal ℂ vSum := by
    rw [orthonormal_iff_ite]
    intro p q
    rcases p with a | r <;> rcases q with a' | r'
    · simpa [vSum] using orthonormal_iff_ite.mp bS.orthonormal a a'
    · have h0 : inner ℂ (bS a : EuclideanSpace ℂ ι) (bP r' : EuclideanSpace ℂ ι) = 0 :=
        (S.mem_orthogonal _).mp (bP r').2 _ (bS a).2
      simp [vSum, h0]
    · have h0 : inner ℂ (bP r : EuclideanSpace ℂ ι) (bS a' : EuclideanSpace ℂ ι) = 0 :=
        (S.mem_orthogonal' _).mp (bP r).2 _ (bS a').2
      simp [vSum, h0]
    · simpa [vSum] using orthonormal_iff_ite.mp bP.orthonormal r r'
  have hcard_sum :
      Fintype.card (Fin (Module.finrank ℂ S) ⊕ Fin (Module.finrank ℂ Sᗮ)) =
        Module.finrank ℂ (EuclideanSpace ℂ ι) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, S.finrank_add_finrank_orthogonal]
  let b : OrthonormalBasis (Fin (Module.finrank ℂ S) ⊕ Fin (Module.finrank ℂ Sᗮ)) ℂ
      (EuclideanSpace ℂ ι) :=
    OrthonormalBasis.mkOfOrthogonalEqBot horth (by
      rw [Submodule.orthogonal_eq_bot_iff]
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card horth.linearIndependent, hcard_sum])
  have hb_apply : ∀ p, b p = vSum p := fun p ↦ by
    simp [b]
  have htr : (W : Matrix ι ι ℂ).trace =
      (t : ℂ) * c +
      ∑ r : Fin (Module.finrank ℂ Sᗮ),
        inner ℂ (bP r : EuclideanSpace ℂ ι) ((W : Matrix ι ι ℂ).toEuclideanLin (bP r)) := by
    rw [trace_eq_sum_inner_orthonormalBasis b, Fintype.sum_sum_type]
    congr 1
    · have h1 : ∀ a : Fin (Module.finrank ℂ S),
          inner ℂ (b (Sum.inl a)) ((W : Matrix ι ι ℂ).toEuclideanLin (b (Sum.inl a))) = c := by
        intro a
        rw [hb_apply, show vSum (Sum.inl a) = (bS a : EuclideanSpace ℂ ι) from rfl,
          hW_S _ (bS a).2, inner_smul_right]
        have hnorm1 : inner ℂ (bS a : EuclideanSpace ℂ ι) (bS a : EuclideanSpace ℂ ι) = 1 := by
          have hb1 : ‖(bS a : EuclideanSpace ℂ ι)‖ = 1 := bS.orthonormal.1 a
          rw [inner_self_eq_norm_sq_to_K, hb1]
          simp
        rw [hnorm1, mul_one]
      simp [h1, hdimS]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hb_apply]
      rfl
  -- Step 5: Bound `|Tr(W)| ≥ 2t - N` via the reverse triangle inequality and Cauchy–Schwarz.
  set Ytr : ℂ := ∑ r : Fin (Module.finrank ℂ Sᗮ),
    inner ℂ (bP r : EuclideanSpace ℂ ι) ((W : Matrix ι ι ℂ).toEuclideanLin (bP r))
  have hY_le : ‖Ytr‖ ≤ (Fintype.card ι : ℝ) - (t : ℝ) := by
    have ht_le_N : t ≤ Fintype.card ι := by
      have hle := Submodule.finrank_le S
      omega
    calc ‖Ytr‖
        ≤ ∑ r : Fin (Module.finrank ℂ Sᗮ),
            ‖inner ℂ (bP r : EuclideanSpace ℂ ι)
              ((W : Matrix ι ι ℂ).toEuclideanLin (bP r))‖ := norm_sum_le _ _
      _ ≤ ∑ _r : Fin (Module.finrank ℂ Sᗮ), (1 : ℝ) := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          have h1 : ‖(bP r : EuclideanSpace ℂ ι)‖ = 1 := bP.orthonormal.1 r
          have h2 : ‖(W : Matrix ι ι ℂ).toEuclideanLin (bP r : EuclideanSpace ℂ ι)‖ = 1 := by
            rw [← applyUnitary_eq_toEuclideanLin, norm_applyUnitary, h1]
          calc ‖inner ℂ (bP r : EuclideanSpace ℂ ι)
                ((W : Matrix ι ι ℂ).toEuclideanLin (bP r))‖
              ≤ ‖(bP r : EuclideanSpace ℂ ι)‖ *
                  ‖(W : Matrix ι ι ℂ).toEuclideanLin (bP r)‖ := norm_inner_le_norm _ _
            _ = 1 := by rw [h1, h2, mul_one]
      _ = ((Fintype.card ι - t : ℕ) : ℝ) := by simp [hdimP]
      _ = (Fintype.card ι : ℝ) - (t : ℝ) := by rw [Nat.cast_sub ht_le_N]
  have htr_ge : 2 * (t : ℝ) - (Fintype.card ι : ℝ) ≤ ‖(W : Matrix ι ι ℂ).trace‖ := by
    have hrev : ‖(t : ℂ) * c‖ - ‖Ytr‖ ≤ ‖(t : ℂ) * c + Ytr‖ := by
      have := norm_sub_norm_le ((t : ℂ) * c) (-Ytr)
      simpa [sub_neg_eq_add, norm_neg] using this
    rw [norm_mul, Complex.norm_natCast, hc_norm, mul_one] at hrev
    rw [htr]
    linarith
  have hnonneg : 0 ≤ 2 * (t : ℝ) - (Fintype.card ι : ℝ) := by
    have hlo' : (Fintype.card ι : ℝ) ≤ 2 * (t : ℝ) := by exact_mod_cast hlo
    linarith
  have hsq_ge : (2 * (t : ℝ) - (Fintype.card ι : ℝ)) ^ 2 ≤ ‖(W : Matrix ι ι ℂ).trace‖ ^ 2 := by
    nlinarith [norm_nonneg (W : Matrix ι ι ℂ).trace]
  -- Step 6: Substitute into the exact quantum risk formula (Eq. (6)).
  rw [quantumRisk_eq_one_sub_trace_sq]
  have hden : (0 : ℝ) < (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1) := by
    have : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    positivity
  have hdiv :
      ((Fintype.card ι : ℝ) + (2 * (t : ℝ) - (Fintype.card ι : ℝ)) ^ 2) /
        ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1)) ≤
      ((Fintype.card ι : ℝ) + ‖(W : Matrix ι ι ℂ).trace‖ ^ 2) /
        ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1)) :=
    div_le_div_of_nonneg_right (by linarith) hden.le
  linarith

/-- **Proposition 1 (`n`-qubit statement)** (`prop:Upper bound of quantum risk`, `main.tex:418-420`,
`750-791`): for an `n`-qubit unitary `U` and QML model `V` with perfect training on `t`
nonorthogonal linearly independent pure states (`2^n / 2 ≤ t ≤ 2^n`),
`R_U(V) ≤ 1 - (2^n + (2t - 2^n)²) / (2^n (2^n + 1))`. -/
theorem prop_upper_bound_quantum_risk {n t : ℕ}
    (U V : unitaryGroup (QubitBasis n) ℂ)
    (x : Fin t → EuclideanSpace ℂ (QubitBasis n))
    (hnorm : ∀ j : Fin t, ‖x j‖ = 1)
    (hli : LinearIndependent ℂ x)
    (hnonorth : ∀ j k : Fin t, inner ℂ (x j) (x k) ≠ 0)
    (hlo : 2 ^ n ≤ 2 * t)
    (hpt : PerfectTraining U V (fun j ↦ pureState (x j))) :
    quantumRisk U V ≤
      1 - (((2 : ℝ) ^ n) + (2 * (t : ℝ) - ((2 : ℝ) ^ n)) ^ 2) /
        (((2 : ℝ) ^ n) * (((2 : ℝ) ^ n) + 1)) := by
  have h := prop_upper_bound_quantum_risk_general U V x hnorm hli hnonorth
    (by simpa [card_qubitBasis] using hlo) hpt
  simpa [card_qubitBasis] using h

/-- **Appendix Corollary S1** (`main.tex:793-798`): training on `2^n` nonorthogonal linearly
independent pure states achieves zero quantum risk (`R_U(V) = 0`). -/
theorem corollary_pure_states_sufficient {n : ℕ}
    (U V : unitaryGroup (QubitBasis n) ℂ)
    (x : Fin (2 ^ n) → EuclideanSpace ℂ (QubitBasis n))
    (hnorm : ∀ j : Fin (2 ^ n), ‖x j‖ = 1)
    (hli : LinearIndependent ℂ x)
    (hnonorth : ∀ j k : Fin (2 ^ n), inner ℂ (x j) (x k) ≠ 0)
    (hpt : PerfectTraining U V (fun j ↦ pureState (x j))) :
    quantumRisk U V = 0 := by
  have hle := prop_upper_bound_quantum_risk U V x hnorm hli hnonorth (by omega) hpt
  have hrhs :
      1 - (((2 : ℝ) ^ n) + (2 * ((2 ^ n : ℕ) : ℝ) - ((2 : ℝ) ^ n)) ^ 2) /
        (((2 : ℝ) ^ n) * (((2 : ℝ) ^ n) + 1)) = 0 := by
    have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
    have h2n1 : (2 : ℝ) ^ n + 1 ≠ 0 := by positivity
    push_cast
    field_simp [h2n, h2n1]
    ring
  rw [hrhs] at hle
  exact le_antisymm hle (quantumRisk_nonneg U V)

/-- Explicit construction of `t` mutually nonorthogonal linearly independent unit vectors in
`EuclideanSpace ℂ ι` for any `t ≤ Fintype.card ι` (via normalized columns of `I + J`). This
establishes joint non-vacuity of Proposition 1 and Corollary S1 and the upper bound `t_min ≤ 2^n`
for pure-state datasets. -/
theorem exists_nonorthogonal_linearIndependent_pureStates {ι : Type*} [Fintype ι] [Nonempty ι]
    {t : ℕ} (ht : t ≤ Fintype.card ι) :
    ∃ x : Fin t → EuclideanSpace ℂ ι,
      (∀ j : Fin t, ‖x j‖ = 1) ∧
      LinearIndependent ℂ x ∧
      (∀ j k : Fin t, inner ℂ (x j) (x k) ≠ 0) := by
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let idx : Fin t → ι := fun j ↦ e ⟨j.1, lt_of_lt_of_le j.2 ht⟩
  have hidx_inj : Function.Injective idx := by
    intro a b h
    have h1 : (⟨a.1, lt_of_lt_of_le a.2 ht⟩ : Fin (Fintype.card ι)) =
        ⟨b.1, lt_of_lt_of_le b.2 ht⟩ := e.injective h
    exact Fin.ext (by simpa using congrArg Fin.val h1)
  let v : Fin t → EuclideanSpace ℂ ι := fun j ↦
    WithLp.toLp 2 (fun k ↦ (1 : ℂ) + if k = idx j then 1 else 0)
  have hv_inner_pos : ∀ j k : Fin t, 0 < (inner ℂ (v j) (v k)).re := by
    intro j k
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [Complex.re_sum, Pi.star_apply, v]
    refine Finset.sum_pos (fun m _ ↦ ?_) Finset.univ_nonempty
    change 0 < ((((1 : ℂ) + if m = idx k then 1 else 0) *
      starRingEnd ℂ ((1 : ℂ) + if m = idx j then 1 else 0))).re
    split_ifs <;> norm_num
  have hv_ne : ∀ j : Fin t, v j ≠ 0 := by
    intro j h0
    have hpos := hv_inner_pos j j
    rw [h0, inner_zero_left, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  have hv_li : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    set S : ℂ := ∑ j : Fin t, c j
    have hcoord : ∀ m : ι, S + (∑ j : Fin t, if m = idx j then c j else 0) = 0 := by
      intro m
      have hm := congrArg (fun u : EuclideanSpace ℂ ι ↦
        (WithLp.linearEquiv 2 ℂ (ι → ℂ) u) m) hc
      simp only [map_sum, map_smul, map_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at hm
      have hterm : ∀ j : Fin t,
          c j * ((WithLp.linearEquiv 2 ℂ (ι → ℂ) (v j)) m) =
            c j + (if m = idx j then c j else 0) := by
        intro j
        change c j * ((1 : ℂ) + if m = idx j then 1 else 0) = _
        split_ifs <;> ring
      simp_rw [hterm, Finset.sum_add_distrib] at hm
      exact hm
    have hc_eq : ∀ j : Fin t, c j = -S := by
      intro j
      have hm := hcoord (idx j)
      have hsum : (∑ k : Fin t, if idx j = idx k then c k else 0) = c j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj
          simp [show idx j ≠ idx k from fun h ↦ hkj (hidx_inj h).symm]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hsum] at hm
      linear_combination hm
    have hS0 : S = 0 := by
      have hsum : S = -(t : ℂ) * S := by
        calc S = ∑ j : Fin t, c j := rfl
          _ = ∑ _j : Fin t, (-S) := Finset.sum_congr rfl fun j _ ↦ hc_eq j
          _ = -(t : ℂ) * S := by simp
      have hfac : ((t : ℂ) + 1) * S = 0 := by linear_combination hsum
      have hne : (t : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero t
      exact (mul_eq_zero.mp hfac).resolve_left hne
    intro j
    rw [hc_eq j, hS0, neg_zero]
  let x : Fin t → EuclideanSpace ℂ ι := fun j ↦ ((‖v j‖⁻¹ : ℝ) : ℂ) • v j
  refine ⟨x, ?_, ?_, ?_⟩
  · intro j
    have hpos : 0 < ‖v j‖ := norm_pos_iff.mpr (hv_ne j)
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne']
  · rw [Fintype.linearIndependent_iff] at hv_li ⊢
    intro c hc j
    have hc' : ∑ k : Fin t, (c k * ((‖v k‖⁻¹ : ℝ) : ℂ)) • v k = 0 := by
      simpa [x, smul_smul] using hc
    have h0 := hv_li (fun k ↦ c k * ((‖v k‖⁻¹ : ℝ) : ℂ)) hc' j
    have hinv : ((‖v j‖⁻¹ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr (hv_ne j)))
    exact (mul_eq_zero.mp h0).resolve_right hinv
  · intro j k h0
    have hpos := hv_inner_pos j k
    have h1 : inner ℂ (x j) (x k) =
        ((‖v j‖⁻¹ * ‖v k‖⁻¹ : ℝ) : ℂ) * inner ℂ (v j) (v k) := by
      simp only [x, inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.ofReal_mul]
      ring
    rw [h1] at h0
    have hinv_ne : ((‖v j‖⁻¹ * ‖v k‖⁻¹ : ℝ) : ℂ) ≠ 0 := by
      exact Complex.ofReal_ne_zero.mpr (mul_ne_zero
        (inv_ne_zero (norm_ne_zero_iff.mpr (hv_ne j)))
        (inv_ne_zero (norm_ne_zero_iff.mpr (hv_ne k))))
    have hv0 := (mul_eq_zero.mp h0).resolve_left hinv_ne
    rw [hv0, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos

/-- Any training dataset of fewer than `2^n` pure states (`n ≥ 1`) is insufficient for learning an
`n`-qubit unitary (`main.tex:424`, establishing `t_min = 2^n` for pure states). -/
theorem pure_states_lt_two_pow_insufficient {n t : ℕ} (hn : 0 < n) (ht : t < 2 ^ n)
    (x : Fin t → EuclideanSpace ℂ (QubitBasis n)) :
    ¬ IsSufficientDataset (fun j : Fin t ↦ pureState (x j)) := by
  intro hsuff
  let S : Submodule ℂ (EuclideanSpace ℂ (QubitBasis n)) := Submodule.span ℂ (Set.range x)
  have hdimE : Module.finrank ℂ (EuclideanSpace ℂ (QubitBasis n)) = 2 ^ n := by
    simp [finrank_euclideanSpace]
  have hdimS_le : Module.finrank ℂ S ≤ t := by
    calc Module.finrank ℂ S
        ≤ (Set.range x).toFinset.card := finrank_span_le_card (Set.range x)
      _ = (Finset.univ.image x).card := by simp [Set.toFinset_range]
      _ ≤ Finset.univ.card := Finset.card_image_le
      _ = t := by simp
  by_cases hS0 : Module.finrank ℂ S = 0
  · -- Every `x j = 0`, so any non-scalar unitary `V` achieves perfect training with positive risk.
    have hx0 : ∀ j : Fin t, x j = 0 := by
      intro j
      have hbot : S = ⊥ := Submodule.finrank_eq_zero.mp hS0
      have hmem : x j ∈ S := Submodule.subset_span ⟨j, rfl⟩
      rw [hbot] at hmem
      exact hmem
    let zMat : Matrix (QubitBasis n) (QubitBasis n) ℂ :=
      diagonal fun b ↦ if b ⟨0, hn⟩ then (-1 : ℂ) else 1
    have hz_mem : zMat ∈ unitaryGroup (QubitBasis n) ℂ := by
      rw [Matrix.diagonal_mem_unitary, Unitary.mem_iff]
      constructor <;>
      · ext b
        by_cases hb : b ⟨0, hn⟩ <;> simp [hb]
    let Z : unitaryGroup (QubitBasis n) ℂ := ⟨zMat, hz_mem⟩
    have hpt : PerfectTraining (1 : unitaryGroup (QubitBasis n) ℂ) Z
        (fun j ↦ pureState (x j)) :=
      (perfectTraining_iff 1 Z _).mpr fun j ↦ by
        rw [hx0 j, conjUnitary_pureState, conjUnitary_pureState,
          applyUnitary_eq_toEuclideanLin, applyUnitary_eq_toEuclideanLin, map_zero, map_zero]
    have hrisk0 := (isSufficientDataset_iff _).mp hsuff 1 Z hpt
    obtain ⟨θ, hθ⟩ := (eqUpToPhase_iff 1 Z).mp ((quantumRisk_eq_zero_iff_eqUpToPhase 1 Z).mp hrisk0)
    rw [Submonoid.coe_one] at hθ
    have h0 := congrFun (congrFun hθ (fun _ ↦ false)) (fun _ ↦ false)
    have h1 := congrFun (congrFun hθ (fun _ ↦ true)) (fun _ ↦ true)
    simp only [Z, zMat, diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, Bool.false_eq_true, ↓reduceIte] at h0 h1
    have hneg : (1 : ℂ) = -1 := h0.trans h1.symm
    norm_num at hneg
  · -- `1 ≤ dim S < 2^n`: reflect across `S` (`+1` on `S`, `-1` on `Sᗮ`), giving non-scalar `W`.
    obtain ⟨W, hW_S, hW_orth⟩ := exists_unitary_reflection S
    have hpt : PerfectTraining (1 : unitaryGroup (QubitBasis n) ℂ) W
        (fun j ↦ pureState (x j)) :=
      (perfectTraining_iff 1 W _).mpr fun j ↦ by
        rw [conjUnitary_one, conjUnitary_pureState, hW_S (x j) (Submodule.subset_span ⟨j, rfl⟩)]
    have hrisk0 := (isSufficientDataset_iff _).mp hsuff 1 W hpt
    obtain ⟨θ, hθ⟩ := (eqUpToPhase_iff 1 W).mp ((quantumRisk_eq_zero_iff_eqUpToPhase 1 W).mp hrisk0)
    have hS_pos : 0 < Module.finrank ℂ S := Nat.pos_of_ne_zero hS0
    have hP_pos : 0 < Module.finrank ℂ Sᗮ := by
      have hadd := S.finrank_add_finrank_orthogonal
      omega
    have : Nontrivial S := Module.nontrivial_of_finrank_pos hS_pos
    have : Nontrivial Sᗮ := Module.nontrivial_of_finrank_pos hP_pos
    obtain ⟨⟨u, huS⟩, hu_ne⟩ := exists_ne (0 : S)
    obtain ⟨⟨w, hwP⟩, hw_ne⟩ := exists_ne (0 : Sᗮ)
    have hu0 : u ≠ 0 := fun h ↦ hu_ne (Subtype.ext h)
    have hw0 : w ≠ 0 := fun h ↦ hw_ne (Subtype.ext h)
    have hW_smul : ∀ v : EuclideanSpace ℂ (QubitBasis n),
        applyUnitary W v = Complex.exp (θ * Complex.I) • v := fun v ↦ by
      rw [applyUnitary_eq_toEuclideanLin, hθ]
      ext i
      rw [toEuclideanLin_ofLp]
      simp [Matrix.smul_mulVec, one_mulVec]
    have h1 : Complex.exp (θ * Complex.I) • u = u := by
      rw [← hW_smul u, hW_S u huS]
    have h2 : Complex.exp (θ * Complex.I) • w = -w := by
      rw [← hW_smul w, hW_orth w hwP]
    have hc1 : Complex.exp (θ * Complex.I) = 1 :=
      smul_left_injective ℂ hu0 (by simpa using h1)
    have hc2 : Complex.exp (θ * Complex.I) = -1 :=
      smul_left_injective ℂ hw0 (by simpa using h2)
    have hneg : (1 : ℂ) = -1 := hc1.symm.trans hc2
    norm_num at hneg

end PureStateResults

end Papers.arxiv_2203_00546
