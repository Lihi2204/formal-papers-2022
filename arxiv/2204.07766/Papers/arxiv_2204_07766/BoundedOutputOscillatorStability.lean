module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Venus Pasandi, Hamid Sadeghian, Mehdi Keshmiri, and Daniele Pucci, "An Integrated Programmable
CPG with Bounded Output", arXiv:2204.07766 (v1), https://arxiv.org/abs/2204.07766 (DOI:
10.1109/TAC.2022.3166715). Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2204_07766.BoundedOutputOscillatorDynamics

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Bounded Output Oscillator Lyapunov & Dissipation (`arXiv:2204.07766v1`, Sec. 6 & App. C)

This module formalizes the block Lyapunov matrix $P$, Lyapunov function $V_3$ and its dissipation
identity, and the chain-rule time derivatives along forward trajectories of `bmdvoVectorField`.

## Main declarations

* `bmdvoBlockP`, `bmdvoBlockP_isSymm`, `inner_mkShape_bmdvoBlockP`, `bmdvoBlockP_posDef`: block
  Lyapunov matrix $P = \begin{bmatrix} D & B \\ B^\top & K \end{bmatrix}$ and Schur-complement
  positive definiteness.
* `lyapunovV3`, `lyapunovV3Deriv`, `bmdvoDist`, `bmdvoDistPhi`: Lyapunov function $V_3$, its
  dissipation rate $\dot{V}_3$, and weighted point-to-point distance.
* `lyapunovV3_nonneg`, `lyapunovV3_quadratic_bounds`, `lyapunovV3_eq_zero_iff`,
  `lyapunovV3Deriv_nonpos`: coercivity, quadratic equivalence, and dissipation nonpositivity.
* `hasDerivWithinAt_bmdvoPsi`, `hasDerivWithinAt_bmdvo_errors`, `hasDerivWithinAt_lyapunovV3`,
  `lyapunovV3_antitone_of_forward`: chain-rule and Lyapunov monotonicity along forward solutions.

## Source correspondence

* Section 6, Theorem 3,
  and Appendix C.1.

## Formalization Notes

See `README.md#formalization-notes` for Errata 1–3; regularity, global well-posedness, the
counterexamples, and the main stability theorems reside in the sibling BMDVO modules.
-/

public section

namespace Papers.arxiv_2204_07766

open Filter MeasureTheory Set Topology
open scoped Matrix NNReal RealInnerProductSpace

private lemma one_sub_tanh_sq_pos_stab (x : ℝ) : 0 < 1 - Real.tanh x ^ 2 := by
  have h1 := Real.neg_one_lt_tanh x
  have h2 := Real.tanh_lt_one x
  nlinarith

private lemma shapeFst_sub_stab {n : ℕ} (x y : EuclideanSpace ℝ (Fin (2 * n))) :
    shapeFst (x - y) = shapeFst x - shapeFst y :=
  shapeFstCLM.map_sub x y

private lemma shapeSnd_sub_stab {n : ℕ} (x y : EuclideanSpace ℝ (Fin (2 * n))) :
    shapeSnd (x - y) = shapeSnd x - shapeSnd y :=
  shapeSndCLM.map_sub x y

private lemma stateShape_sub_stab {n : ℕ} (z₁ z₂ : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    stateShape (z₁ - z₂) = stateShape z₁ - stateShape z₂ :=
  stateShapeCLM.map_sub z₁ z₂

private lemma statePhase_sub_stab {n : ℕ} (z₁ z₂ : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    statePhase (z₁ - z₂) = statePhase z₁ - statePhase z₂ :=
  statePhaseCLM.map_sub z₁ z₂

private lemma norm_matMulVec_le_stab {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖matMulVec A x‖ ≤ ‖matMulVecCLM A‖ * ‖x‖ :=
  (matMulVecCLM A).le_opNorm x

section BlockMatrixAndLyapunovDefs

/-- Block Lyapunov matrix $P = \begin{bmatrix} D & B \\ B^\top & K \end{bmatrix} \in
\mathbb{R}^{2n \times 2n}$. -/
def bmdvoBlockP {n : ℕ} (B K D : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  Matrix.reindex (finSumFinEquiv.trans (finCongr (two_mul n)).symm)
    (finSumFinEquiv.trans (finCongr (two_mul n)).symm) (Matrix.fromBlocks D B Bᵀ K)

/-- Definitional equation for `bmdvoBlockP`. -/
lemma bmdvoBlockP_def {n : ℕ} (B K D : Matrix (Fin n) (Fin n) ℝ) :
    bmdvoBlockP B K D =
      Matrix.reindex (finSumFinEquiv.trans (finCongr (two_mul n)).symm)
        (finSumFinEquiv.trans (finCongr (two_mul n)).symm)
        (Matrix.fromBlocks D B Bᵀ K) := by rfl

private lemma blockEquiv_symm_lt {n : ℕ} (i : Fin (2 * n)) (hi : i.1 < n) :
    (finSumFinEquiv.trans (finCongr (two_mul n)).symm).symm i = Sum.inl ⟨i.1, hi⟩ :=
  (Equiv.symm_apply_eq _).mpr (Fin.ext rfl)

private lemma blockEquiv_symm_ge {n : ℕ} (i : Fin (2 * n)) (hi : ¬ i.1 < n) :
    (finSumFinEquiv.trans (finCongr (two_mul n)).symm).symm i =
      Sum.inr ⟨i.1 - n, by omega⟩ :=
  (Equiv.symm_apply_eq _).mpr (Fin.ext (by simp [finSumFinEquiv]; omega))

@[simp]
lemma bmdvoBlockP_apply {n : ℕ} (B K D : Matrix (Fin n) (Fin n) ℝ) (i j : Fin (2 * n)) :
    bmdvoBlockP B K D i j =
      if hi : i.1 < n then
        if hj : j.1 < n then D ⟨i.1, hi⟩ ⟨j.1, hj⟩
        else B ⟨i.1, hi⟩ ⟨j.1 - n, by omega⟩
      else
        if hj : j.1 < n then Bᵀ ⟨i.1 - n, by omega⟩ ⟨j.1, hj⟩
        else K ⟨i.1 - n, by omega⟩ ⟨j.1 - n, by omega⟩ := by
  rw [bmdvoBlockP_def, Matrix.reindex_apply, Matrix.submatrix_apply]
  split_ifs with hi hj1 hj2
  · rw [blockEquiv_symm_lt i hi, blockEquiv_symm_lt j hj1, Matrix.fromBlocks_apply₁₁]
  · rw [blockEquiv_symm_lt i hi, blockEquiv_symm_ge j hj1, Matrix.fromBlocks_apply₁₂]
  · rw [blockEquiv_symm_ge i hi, blockEquiv_symm_lt j hj2, Matrix.fromBlocks_apply₂₁]
  · rw [blockEquiv_symm_ge i hi, blockEquiv_symm_ge j hj2, Matrix.fromBlocks_apply₂₂]

/-- Symmetry of `bmdvoBlockP B K D` when `D` and `K` are symmetric. -/
theorem bmdvoBlockP_isSymm {n : ℕ} {B K D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D.IsSymm) (hK : K.IsSymm) :
    (bmdvoBlockP B K D).IsSymm := by
  rw [bmdvoBlockP_def]
  exact (hD.fromBlocks rfl hK).reindex _

private lemma sum_fin_two_mul_stab {n : ℕ} (g : Fin (2 * n) → ℝ) :
    (∑ i : Fin (2 * n), g i) =
      (∑ i : Fin n, g ⟨i.1, by omega⟩) + ∑ i : Fin n, g ⟨n + i.1, by omega⟩ := by
  let e : Fin (n + n) ≃ Fin (2 * n) := finCongr (two_mul n).symm
  rw [← Equiv.sum_comp e, Fin.sum_univ_add]
  congr 1

lemma matMulVec_bmdvoBlockP {n : ℕ} (B K D : Matrix (Fin n) (Fin n) ℝ)
    (v₁ v₂ : EuclideanSpace ℝ (Fin n)) :
    matMulVec (bmdvoBlockP B K D) (mkShape v₁ v₂) =
      mkShape (matMulVec D v₁ + matMulVec B v₂) (matMulVec Bᵀ v₁ + matMulVec K v₂) := by
  apply WithLp.ofLp_injective 2
  ext ⟨i, hi⟩
  rw [matMulVec_apply, Matrix.mulVec, dotProduct, sum_fin_two_mul_stab]
  by_cases hin : i < n
  · have h1 : (∑ j : Fin n, bmdvoBlockP B K D ⟨i, hi⟩ ⟨j.1, by omega⟩ *
        mkShape v₁ v₂ ⟨j.1, by omega⟩) = matMulVec D v₁ ⟨i, hin⟩ := by
      rw [matMulVec_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : (⟨j.1, by omega⟩ : Fin (2 * n)).1 < n := j.2
      rw [bmdvoBlockP_apply]
      simp only [hin, ↓reduceDIte, hj1, mkShape_def]
    have h2 : (∑ j : Fin n, bmdvoBlockP B K D ⟨i, hi⟩ ⟨n + j.1, by omega⟩ *
        mkShape v₁ v₂ ⟨n + j.1, by omega⟩) = matMulVec B v₂ ⟨i, hin⟩ := by
      rw [matMulVec_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj2 : ¬ (⟨n + j.1, by omega⟩ : Fin (2 * n)).1 < n := by dsimp; omega
      rw [bmdvoBlockP_apply]
      simp only [hin, ↓reduceDIte, hj2, mkShape_def]
      have hsub : (⟨n + j.1 - n, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
      rw [hsub]
    rw [h1, h2]
    simp only [mkShape_def, hin, ↓reduceDIte, PiLp.add_apply]
  · have h1 : (∑ j : Fin n, bmdvoBlockP B K D ⟨i, hi⟩ ⟨j.1, by omega⟩ *
        mkShape v₁ v₂ ⟨j.1, by omega⟩) = matMulVec Bᵀ v₁ ⟨i - n, by omega⟩ := by
      rw [matMulVec_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : (⟨j.1, by omega⟩ : Fin (2 * n)).1 < n := j.2
      rw [bmdvoBlockP_apply]
      simp only [hin, ↓reduceDIte, hj1, mkShape_def]
    have h2 : (∑ j : Fin n, bmdvoBlockP B K D ⟨i, hi⟩ ⟨n + j.1, by omega⟩ *
        mkShape v₁ v₂ ⟨n + j.1, by omega⟩) = matMulVec K v₂ ⟨i - n, by omega⟩ := by
      rw [matMulVec_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj2 : ¬ (⟨n + j.1, by omega⟩ : Fin (2 * n)).1 < n := by dsimp; omega
      rw [bmdvoBlockP_apply]
      simp only [hin, ↓reduceDIte, hj2, mkShape_def]
      have hsub : (⟨n + j.1 - n, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
      rw [hsub]
    rw [h1, h2]
    simp only [mkShape_def, hin, ↓reduceDIte, PiLp.add_apply]

/-- Quadratic form identity for `bmdvoBlockP B K D` in `mkShape` coordinates. -/
theorem inner_mkShape_bmdvoBlockP {n : ℕ} (B K D : Matrix (Fin n) (Fin n) ℝ)
    (u₁ u₂ v₁ v₂ : EuclideanSpace ℝ (Fin n)) :
    ⟪mkShape u₁ u₂, matMulVec (bmdvoBlockP B K D) (mkShape v₁ v₂)⟫ =
      ⟪u₁, matMulVec D v₁⟫ + ⟪u₁, matMulVec B v₂⟫ +
        ⟪u₂, matMulVec Bᵀ v₁⟫ + ⟪u₂, matMulVec K v₂⟫ := by
  rw [matMulVec_bmdvoBlockP, inner_mkShape, inner_add_right, inner_add_right]
  ring

private lemma diag_pos_of_posDef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (i : Fin n) : 0 < A i i := by
  let e : Fin n → ℝ := Pi.single i 1
  have he : e ≠ 0 := by
    intro h0
    have h1 : e i = 0 := congrFun h0 i
    simp [e] at h1
  have hpos := hA.dotProduct_mulVec_pos he
  have hval : star e ⬝ᵥ A.mulVec e = A i i := by
    simp [e, Matrix.mulVec, dotProduct, Pi.single_apply]
  rwa [hval] at hpos

private lemma inv_eq_diagonal_of_isDiag {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosDef) (hB_diag : B.IsDiag) :
    B⁻¹ = Matrix.diagonal (fun i ↦ (B i i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  have hB_eq : B = Matrix.diagonal (fun i ↦ B i i) := hB_diag.diagonal_diag.symm
  conv_lhs => rw [hB_eq]
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [(diag_pos_of_posDef hB i).ne']
  · simp [hij]

/-- Schur-complement positive definiteness of `bmdvoBlockP B K D`. -/
theorem bmdvoBlockP_posDef {n : ℕ} {B K D : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosDef) (hK : K.PosDef) (hD : D.PosDef)
    (hB_diag : B.IsDiag) (hK_diag : K.IsDiag) (hD_diag : D.IsDiag)
    (hSchur : (K * B⁻¹ * D - B).PosDef) :
    (bmdvoBlockP B K D).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (bmdvoBlockP_isSymm hD.1.isSymm hK.1.isSymm) fun x hx ↦ ?_
  let u : EuclideanSpace ℝ (Fin n) := shapeFst (WithLp.toLp 2 x)
  let v : EuclideanSpace ℝ (Fin n) := shapeSnd (WithLp.toLp 2 x)
  have huv : WithLp.toLp 2 x = mkShape u v := (mkShape_shapeFst_shapeSnd _).symm
  have hdot : star x ⬝ᵥ (bmdvoBlockP B K D).mulVec x =
      ⟪mkShape u v, matMulVec (bmdvoBlockP B K D) (mkShape u v)⟫ := by
    rw [← huv, inner_matMulVec_eq_dotProduct]
    simp
  rw [hdot, inner_mkShape_bmdvoBlockP, hB_diag.isSymm.eq]
  have hD_eq : D = Matrix.diagonal (fun i ↦ D i i) := hD_diag.diagonal_diag.symm
  have hB_eq : B = Matrix.diagonal (fun i ↦ B i i) := hB_diag.diagonal_diag.symm
  have hK_eq : K = Matrix.diagonal (fun i ↦ K i i) := hK_diag.diagonal_diag.symm
  have hBinv : B⁻¹ = Matrix.diagonal (fun i ↦ (B i i)⁻¹) :=
    inv_eq_diagonal_of_isDiag hB hB_diag
  have hquad_eq : ⟪u, matMulVec D u⟫ + ⟪u, matMulVec B v⟫ +
      ⟪v, matMulVec B u⟫ + ⟪v, matMulVec K v⟫ =
      ∑ i : Fin n, (D i i * u i ^ 2 + 2 * B i i * u i * v i + K i i * v i ^ 2) := by
    simp only [inner_matMulVec_eq_dotProduct, dotProduct]
    conv_lhs =>
      rw [hD_eq, hB_eq, hK_eq]
    simp only [Matrix.mulVec_diagonal]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    ring
  rw [hquad_eq]
  have hSchur_diag : ∀ i : Fin n, B i i ^ 2 < K i i * D i i := fun i ↦ by
    have hpos := diag_pos_of_posDef hSchur i
    have hBi := diag_pos_of_posDef hB i
    have hent : (K * B⁻¹ * D - B) i i = K i i * (B i i)⁻¹ * D i i - B i i := by
      conv_lhs => rw [hK_eq, hBinv, hD_eq, hB_eq]
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      simp
    rw [hent] at hpos
    have hmul : 0 < B i i * (K i i * (B i i)⁻¹ * D i i - B i i) := mul_pos hBi hpos
    have hid : B i i * (K i i * (B i i)⁻¹ * D i i - B i i) = K i i * D i i - B i i ^ 2 := by
      field_simp [hBi.ne']
    linarith
  have hterm_nn : ∀ i : Fin n,
      0 ≤ D i i * u i ^ 2 + 2 * B i i * u i * v i + K i i * v i ^ 2 := fun i ↦ by
    have hDi := diag_pos_of_posDef hD i
    have hSi := hSchur_diag i
    have hid : D i i * (D i i * u i ^ 2 + 2 * B i i * u i * v i + K i i * v i ^ 2) =
        (D i i * u i + B i i * v i) ^ 2 + (K i i * D i i - B i i ^ 2) * v i ^ 2 := by ring
    have hprod_nn : 0 ≤ D i i * (D i i * u i ^ 2 + 2 * B i i * u i * v i + K i i * v i ^ 2) := by
      rw [hid]
      positivity
    exact nonneg_of_mul_nonneg_right hprod_nn hDi
  have hex_nz : ∃ i₀ : Fin n, u i₀ ≠ 0 ∨ v i₀ ≠ 0 := by
    by_contra h
    push Not at h
    have huv0 : mkShape u v = 0 := by
      apply shape_ext
      · rw [shapeFst_mkShape]; ext i; exact (h i).1
      · rw [shapeSnd_mkShape]; ext i; exact (h i).2
    rw [← huv] at huv0
    exact hx (funext fun i ↦ congrArg (fun z : EuclideanSpace ℝ (Fin (2 * n)) ↦ z i) huv0)
  obtain ⟨i₀, hi₀⟩ := hex_nz
  refine Finset.sum_pos' (fun i hi ↦ hterm_nn i) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  have hDi := diag_pos_of_posDef hD i₀
  have hSi := hSchur_diag i₀
  have hid : D i₀ i₀ * (D i₀ i₀ * u i₀ ^ 2 + 2 * B i₀ i₀ * u i₀ * v i₀ + K i₀ i₀ * v i₀ ^ 2) =
      (D i₀ i₀ * u i₀ + B i₀ i₀ * v i₀) ^ 2 + (K i₀ i₀ * D i₀ i₀ - B i₀ i₀ ^ 2) * v i₀ ^ 2 := by
    ring
  have hprod_pos :
      0 < D i₀ i₀ * (D i₀ i₀ * u i₀ ^ 2 + 2 * B i₀ i₀ * u i₀ * v i₀ + K i₀ i₀ * v i₀ ^ 2) := by
    rw [hid]
    rcases hi₀ with hu0 | hv0
    · by_cases hv : v i₀ = 0
      · rw [hv]
        nlinarith [sq_pos_of_ne_zero (mul_ne_zero hDi.ne' hu0)]
      · have h1 : 0 ≤ (D i₀ i₀ * u i₀ + B i₀ i₀ * v i₀) ^ 2 := sq_nonneg _
        have h2 : 0 < (K i₀ i₀ * D i₀ i₀ - B i₀ i₀ ^ 2) * v i₀ ^ 2 :=
          mul_pos (by linarith) (sq_pos_of_ne_zero hv)
        linarith
    · have h1 : 0 ≤ (D i₀ i₀ * u i₀ + B i₀ i₀ * v i₀) ^ 2 := sq_nonneg _
      have h2 : 0 < (K i₀ i₀ * D i₀ i₀ - B i₀ i₀ ^ 2) * v i₀ ^ 2 :=
        mul_pos (by linarith) (sq_pos_of_ne_zero hv0)
      linarith
  exact pos_of_mul_pos_right hprod_pos hDi.le

/-- Lyapunov function $V_3(\boldsymbol{x}, \varphi) = \frac{1}{2}
\begin{bmatrix} \boldsymbol{e}_1^\top & \boldsymbol{e}_2^\top \end{bmatrix}
P \begin{bmatrix} \boldsymbol{e}_1 \\ \boldsymbol{e}_2 \end{bmatrix}$. -/
noncomputable def lyapunovV3 {n : ℕ} (B K D : Matrix (Fin n) (Fin n) ℝ)
    (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (2 * n + 1))) : ℝ :=
  let err := mkShape (bmdvoErr1 yMin yMax f z) (bmdvoErr2 yMin yMax dyMax f z)
  (1 / 2 : ℝ) * ⟪err, matMulVec (bmdvoBlockP B K D) err⟫

/-- Definitional equation for `lyapunovV3`. -/
theorem lyapunovV3_def {n : ℕ} (B K D : Matrix (Fin n) (Fin n) ℝ)
    (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    lyapunovV3 B K D yMin yMax dyMax f z =
      let err := mkShape (bmdvoErr1 yMin yMax f z) (bmdvoErr2 yMin yMax dyMax f z)
      (1 / 2 : ℝ) * ⟪err, matMulVec (bmdvoBlockP B K D) err⟫ := by rfl

/-- Vanishing of `lyapunovV3` on the target graph manifold
$(\boldsymbol{x}^*(\varphi), \varphi)$. -/
theorem lyapunovV3_target {n : ℕ} (B K D : Matrix (Fin n) (Fin n) ℝ)
    {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, yMin i < yMax i) (hdy : ∀ i, 0 < dyMax i)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 2 f)
    {T : ℝ} (hT : 0 < T) (hf_per : Function.Periodic f T)
    (hf_pos_bd : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i, yMin i < f φ i ∧ f φ i < yMax i)
    (hstrict : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i,
      bmdvoDeltaY yMin yMax i ^ 2 * |deriv f φ i| <
        |bmdvoDeltaY yMin yMax i ^ 2 - (f φ i - bmdvoYAvg yMin yMax i) ^ 2| * dyMax i)
    (φ : ℝ) :
    lyapunovV3 B K D yMin yMax dyMax f (mkState (bmdvoTarget yMin yMax dyMax f φ) φ) = 0 := by
  obtain ⟨_, _, _, _, _, _, h_target, _⟩ :=
    psiDefinable_strict hy hdy hf hT hf_per hf_pos_bd hstrict
  rw [lyapunovV3_def]
  dsimp only
  have he1 : bmdvoErr1 yMin yMax f (mkState (bmdvoTarget yMin yMax dyMax f φ) φ) = 0 := by
    simp
  have he2 : bmdvoErr2 yMin yMax dyMax f (mkState (bmdvoTarget yMin yMax dyMax f φ) φ) = 0 := by
    simp [h_target φ]
  rw [he1, he2]
  have hz0 : mkShape (0 : EuclideanSpace ℝ (Fin n)) 0 = 0 := by
    apply WithLp.ofLp_injective 2
    ext i
    dsimp [mkShape_def]
    split_ifs <;> rfl
  rw [hz0, inner_zero_left, mul_zero]

/-- Lyapunov time derivative expression $\dot{V}_3$ along `bmdvoVectorField`. -/
noncomputable def lyapunovV3Deriv {n : ℕ} (B K D : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (2 * n + 1))) : ℝ :=
  let s₁ := shapeFst (stateShape z)
  let s₂ := shapeSnd (stateShape z)
  let φ := statePhase z
  let e₁ := bmdvoErr1 yMin yMax f z
  let e₂ := bmdvoErr2 yMin yMax dyMax f z
  let ψ := bmdvoPsi yMin yMax dyMax f s₁ φ
  let jS1Inv := bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) s₁
  ⟪e₂, matMulVec ((B - K * B⁻¹ * D) * jS1Inv * diagVec dyMax) (vecTanh s₂ - vecTanh ψ)⟫ -
    ‖matMulVec B e₁ + matMulVec K e₂‖ ^ 2 -
    γ * bmdvoPhaseFeedback B K D yMin yMax dyMax f z ^ 2

/-- Definitional equation for `lyapunovV3Deriv`. -/
theorem lyapunovV3Deriv_def {n : ℕ} (B K D : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    lyapunovV3Deriv B K D γ yMin yMax dyMax f z =
      let s₁ := shapeFst (stateShape z)
      let s₂ := shapeSnd (stateShape z)
      let φ := statePhase z
      let e₁ := bmdvoErr1 yMin yMax f z
      let e₂ := bmdvoErr2 yMin yMax dyMax f z
      let ψ := bmdvoPsi yMin yMax dyMax f s₁ φ
      let jS1Inv := bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) s₁
      ⟪e₂, matMulVec ((B - K * B⁻¹ * D) * jS1Inv * diagVec dyMax) (vecTanh s₂ - vecTanh ψ)⟫ -
        ‖matMulVec B e₁ + matMulVec K e₂‖ ^ 2 -
        γ * bmdvoPhaseFeedback B K D yMin yMax dyMax f z ^ 2 := by rfl

/-- Weighted point-to-point distance $\mathrm{d}(\boldsymbol{x}, \boldsymbol{x}^*(\tau)) =
V_3(\boldsymbol{x}, \tau)$. -/
noncomputable def bmdvoDist {n : ℕ} (B K D : Matrix (Fin n) (Fin n) ℝ)
    (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin (2 * n))) (τ : ℝ) : ℝ :=
  lyapunovV3 B K D yMin yMax dyMax f (mkState x τ)

/-- Definitional equation for `bmdvoDist`. -/
theorem bmdvoDist_def {n : ℕ} (B K D : Matrix (Fin n) (Fin n) ℝ)
    (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin (2 * n))) (τ : ℝ) :
    bmdvoDist B K D yMin yMax dyMax f x τ =
      lyapunovV3 B K D yMin yMax dyMax f (mkState x τ) := by rfl

/-- First phase derivative $\mathrm{d}_\varphi = -W(\boldsymbol{x}, \varphi)$. -/
noncomputable def bmdvoDistPhi {n : ℕ} (B K D : Matrix (Fin n) (Fin n) ℝ)
    (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (2 * n + 1))) : ℝ :=
  -bmdvoPhaseFeedback B K D yMin yMax dyMax f z

/-- Definitional equation for `bmdvoDistPhi`. -/
theorem bmdvoDistPhi_def {n : ℕ} (B K D : Matrix (Fin n) (Fin n) ℝ)
    (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    bmdvoDistPhi B K D yMin yMax dyMax f z =
      -bmdvoPhaseFeedback B K D yMin yMax dyMax f z := by rfl

/-- Nonnegativity of `lyapunovV3`. -/
theorem lyapunovV3_nonneg {n : ℕ} {B K D : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosDef) (hK : K.PosDef) (hD : D.PosDef)
    (hB_diag : B.IsDiag) (hK_diag : K.IsDiag) (hD_diag : D.IsDiag)
    (hSchur : (K * B⁻¹ * D - B).PosDef)
    (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    0 ≤ lyapunovV3 B K D yMin yMax dyMax f z := by
  rw [lyapunovV3_def]
  have hP := bmdvoBlockP_posDef hB hK hD hB_diag hK_diag hD_diag hSchur
  exact mul_nonneg (by norm_num) (inner_matMulVec_nonneg hP _)

/-- Quadratic bounds on `lyapunovV3` in terms of the error vector $(\boldsymbol{e}_1,
\boldsymbol{e}_2)$. -/
theorem lyapunovV3_err_quadratic_bounds {n : ℕ} {B K D : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosDef) (hK : K.PosDef) (hD : D.PosDef)
    (hB_diag : B.IsDiag) (hK_diag : K.IsDiag) (hD_diag : D.IsDiag)
    (hSchur : (K * B⁻¹ * D - B).PosDef)
    (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ z : EuclideanSpace ℝ (Fin (2 * n + 1)),
      c₁ * (‖bmdvoErr1 yMin yMax f z‖ ^ 2 + ‖bmdvoErr2 yMin yMax dyMax f z‖ ^ 2) ≤
        lyapunovV3 B K D yMin yMax dyMax f z ∧
      lyapunovV3 B K D yMin yMax dyMax f z ≤
        c₂ * (‖bmdvoErr1 yMin yMax f z‖ ^ 2 + ‖bmdvoErr2 yMin yMax dyMax f z‖ ^ 2) := by
  have hP := bmdvoBlockP_posDef hB hK hD hB_diag hK_diag hD_diag hSchur
  obtain ⟨a₁, a₂, ha₁, ha₂, hbd⟩ := exists_pos_quadratic_bounds hP
  refine ⟨a₁ / 2, a₂ / 2, half_pos ha₁, half_pos ha₂, fun z ↦ ?_⟩
  rw [lyapunovV3_def]
  dsimp only
  obtain ⟨hlo, hhi⟩ := hbd (mkShape (bmdvoErr1 yMin yMax f z) (bmdvoErr2 yMin yMax dyMax f z))
  rw [norm_sq_mkShape] at hlo hhi
  constructor <;> linarith

/-- Quadratic equivalence between `lyapunovV3` and
`‖stateShape z - bmdvoTarget yMin yMax dyMax f (statePhase z)‖ ^ 2`. -/
theorem lyapunovV3_quadratic_bounds {n : ℕ} {B K D : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosDef) (hK : K.PosDef) (hD : D.PosDef)
    (hB_diag : B.IsDiag) (hK_diag : K.IsDiag) (hD_diag : D.IsDiag)
    (hSchur : (K * B⁻¹ * D - B).PosDef)
    {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, yMin i < yMax i) (hdy : ∀ i, 0 < dyMax i)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 2 f)
    {T : ℝ} (hT : 0 < T) (hf_per : Function.Periodic f T)
    (hf_pos_bd : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i, yMin i < f φ i ∧ f φ i < yMax i)
    (hstrict : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i,
      bmdvoDeltaY yMin yMax i ^ 2 * |deriv f φ i| <
        |bmdvoDeltaY yMin yMax i ^ 2 - (f φ i - bmdvoYAvg yMin yMax i) ^ 2| * dyMax i) :
    ∃ m₁ m₂ : ℝ, 0 < m₁ ∧ 0 < m₂ ∧ ∀ z : EuclideanSpace ℝ (Fin (2 * n + 1)),
      m₁ * ‖stateShape z - bmdvoTarget yMin yMax dyMax f (statePhase z)‖ ^ 2 ≤
        lyapunovV3 B K D yMin yMax dyMax f z ∧
      lyapunovV3 B K D yMin yMax dyMax f z ≤
        m₂ * ‖stateShape z - bmdvoTarget yMin yMax dyMax f (statePhase z)‖ ^ 2 := by
  obtain ⟨_, _, _, _, _, _, h_target, _⟩ :=
    psiDefinable_strict hy hdy hf hT hf_per hf_pos_bd hstrict
  obtain ⟨L_ψ, hL_ψ_nn, hL_ψ⟩ :=
    bmdvoPsi_lipschitz_in_s1 hy hdy hf hT hf_per hf_pos_bd hstrict
  obtain ⟨c₁, c₂, hc₁, hc₂, hbd⟩ :=
    lyapunovV3_err_quadratic_bounds hB hK hD hB_diag hK_diag hD_diag hSchur yMin yMax dyMax f
  let M : ℝ := 2 + 2 * L_ψ ^ 2
  have hM_pos : 0 < M := by positivity
  refine ⟨c₁ / M, c₂ * M, div_pos hc₁ hM_pos, mul_pos hc₂ hM_pos, fun z ↦ ?_⟩
  let s₁ := shapeFst (stateShape z)
  let s₂ := shapeSnd (stateShape z)
  let φ := statePhase z
  let gp := bmdvoDesiredPos yMin yMax f φ
  let gv := bmdvoDesiredVel dyMax f φ
  let e₁ := bmdvoErr1 yMin yMax f z
  let e₂ := bmdvoErr2 yMin yMax dyMax f z
  let δψ := bmdvoPsi yMin yMax dyMax f s₁ φ - bmdvoPsi yMin yMax dyMax f gp φ
  have hδψ_norm : ‖δψ‖ ≤ L_ψ * ‖e₁‖ := by
    have he1_eq : s₁ - gp = e₁ := rfl
    simpa [δψ, he1_eq] using hL_ψ s₁ gp φ
  have hs2_gv : s₂ - gv = e₂ + δψ := by
    have he2_eq : e₂ = s₂ - bmdvoPsi yMin yMax dyMax f s₁ φ := rfl
    dsimp [gv, δψ]
    rw [he2_eq, ← h_target φ]
    abel
  have he2_eq' : e₂ = (s₂ - gv) - δψ := by rw [hs2_gv]; abel
  have hdiff_sq : ‖stateShape z - bmdvoTarget yMin yMax dyMax f φ‖ ^ 2 =
      ‖e₁‖ ^ 2 + ‖s₂ - gv‖ ^ 2 := by
    have hsh : stateShape z - bmdvoTarget yMin yMax dyMax f φ = mkShape e₁ (s₂ - gv) := by
      apply shape_ext
      · rw [shapeFst_sub_stab, shapeFst_bmdvoTarget, shapeFst_mkShape]
        rfl
      · rw [shapeSnd_sub_stab, shapeSnd_bmdvoTarget, shapeSnd_mkShape]
    rw [hsh, norm_sq_mkShape]
  have hnorm_s2 : ‖s₂ - gv‖ ^ 2 ≤ 2 * ‖e₂‖ ^ 2 + 2 * L_ψ ^ 2 * ‖e₁‖ ^ 2 := by
    have htri : ‖s₂ - gv‖ ≤ ‖e₂‖ + L_ψ * ‖e₁‖ := by
      rw [hs2_gv]
      exact (norm_add_le _ _).trans (add_le_add le_rfl hδψ_norm)
    have hsq : ‖s₂ - gv‖ ^ 2 ≤ (‖e₂‖ + L_ψ * ‖e₁‖) ^ 2 := by
      nlinarith [norm_nonneg (s₂ - gv), norm_nonneg e₂, norm_nonneg e₁]
    nlinarith [sq_nonneg (‖e₂‖ - L_ψ * ‖e₁‖)]
  have hnorm_e2 : ‖e₂‖ ^ 2 ≤ 2 * ‖s₂ - gv‖ ^ 2 + 2 * L_ψ ^ 2 * ‖e₁‖ ^ 2 := by
    have htri : ‖e₂‖ ≤ ‖s₂ - gv‖ + L_ψ * ‖e₁‖ := by
      rw [he2_eq']
      exact (norm_sub_le _ _).trans (add_le_add le_rfl hδψ_norm)
    have hsq : ‖e₂‖ ^ 2 ≤ (‖s₂ - gv‖ + L_ψ * ‖e₁‖) ^ 2 := by
      nlinarith [norm_nonneg (s₂ - gv), norm_nonneg e₂, norm_nonneg e₁]
    nlinarith [sq_nonneg (‖s₂ - gv‖ - L_ψ * ‖e₁‖)]
  have hup_diff : ‖stateShape z - bmdvoTarget yMin yMax dyMax f φ‖ ^ 2 ≤
      M * (‖e₁‖ ^ 2 + ‖e₂‖ ^ 2) := by
    rw [hdiff_sq]
    dsimp [M]
    nlinarith [sq_nonneg ‖e₁‖, sq_nonneg ‖e₂‖]
  have hup_err : ‖e₁‖ ^ 2 + ‖e₂‖ ^ 2 ≤
      M * ‖stateShape z - bmdvoTarget yMin yMax dyMax f φ‖ ^ 2 := by
    rw [hdiff_sq]
    dsimp [M]
    nlinarith [sq_nonneg ‖e₁‖, sq_nonneg ‖s₂ - gv‖]
  obtain ⟨hlo, hhi⟩ := hbd z
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ hM_pos]
    calc c₁ * ‖stateShape z - bmdvoTarget yMin yMax dyMax f φ‖ ^ 2
        ≤ c₁ * (M * (‖e₁‖ ^ 2 + ‖e₂‖ ^ 2)) := mul_le_mul_of_nonneg_left hup_diff hc₁.le
      _ = (c₁ * (‖e₁‖ ^ 2 + ‖e₂‖ ^ 2)) * M := by ring
      _ ≤ lyapunovV3 B K D yMin yMax dyMax f z * M := mul_le_mul_of_nonneg_right hlo hM_pos.le
  · calc lyapunovV3 B K D yMin yMax dyMax f z
        ≤ c₂ * (‖e₁‖ ^ 2 + ‖e₂‖ ^ 2) := hhi
      _ ≤ c₂ * (M * ‖stateShape z - bmdvoTarget yMin yMax dyMax f φ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hup_err hc₂.le
      _ = c₂ * M * ‖stateShape z - bmdvoTarget yMin yMax dyMax f φ‖ ^ 2 := by ring

/-- `lyapunovV3 B K D yMin yMax dyMax f z = 0` iff
`stateShape z = bmdvoTarget yMin yMax dyMax f (statePhase z)`. -/
theorem lyapunovV3_eq_zero_iff {n : ℕ} {B K D : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosDef) (hK : K.PosDef) (hD : D.PosDef)
    (hB_diag : B.IsDiag) (hK_diag : K.IsDiag) (hD_diag : D.IsDiag)
    (hSchur : (K * B⁻¹ * D - B).PosDef)
    {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, yMin i < yMax i) (hdy : ∀ i, 0 < dyMax i)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 2 f)
    {T : ℝ} (hT : 0 < T) (hf_per : Function.Periodic f T)
    (hf_pos_bd : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i, yMin i < f φ i ∧ f φ i < yMax i)
    (hstrict : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i,
      bmdvoDeltaY yMin yMax i ^ 2 * |deriv f φ i| <
        |bmdvoDeltaY yMin yMax i ^ 2 - (f φ i - bmdvoYAvg yMin yMax i) ^ 2| * dyMax i)
    (z : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    lyapunovV3 B K D yMin yMax dyMax f z = 0 ↔
      stateShape z = bmdvoTarget yMin yMax dyMax f (statePhase z) := by
  obtain ⟨m₁, m₂, hm₁, _, hbd⟩ := lyapunovV3_quadratic_bounds hB hK hD hB_diag hK_diag hD_diag
    hSchur hy hdy hf hT hf_per hf_pos_bd hstrict
  obtain ⟨hlo, hhi⟩ := hbd z
  constructor
  · intro hz
    have hsq : ‖stateShape z - bmdvoTarget yMin yMax dyMax f (statePhase z)‖ ^ 2 ≤ 0 := by nlinarith
    have hnorm : ‖stateShape z - bmdvoTarget yMin yMax dyMax f (statePhase z)‖ = 0 := by
      refine le_antisymm ?_ (norm_nonneg _)
      nlinarith [norm_nonneg (stateShape z - bmdvoTarget yMin yMax dyMax f (statePhase z))]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  · intro heq
    have hzero : ‖stateShape z - bmdvoTarget yMin yMax dyMax f (statePhase z)‖ ^ 2 = 0 := by
      simp [heq]
    rw [hzero, mul_zero] at hhi
    exact le_antisymm hhi (lyapunovV3_nonneg hB hK hD hB_diag hK_diag hD_diag hSchur
      yMin yMax dyMax f z)

private lemma sub_mul_tanh_sub_nonneg (a b : ℝ) :
    0 ≤ (a - b) * (Real.tanh a - Real.tanh b) := by
  rcases le_total a b with hab | hba
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hab)
      (sub_nonpos.mpr (Real.tanh_strictMono.monotone hab))
  · exact mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr (Real.tanh_strictMono.monotone hba))

/-- Nonpositivity `lyapunovV3Deriv B K D γ yMin yMax dyMax f z ≤ 0` under Assumption A3.2–A3.3. -/
theorem lyapunovV3Deriv_nonpos {n : ℕ} {B K D : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosDef)
    (hB_diag : B.IsDiag) (hK_diag : K.IsDiag) (hD_diag : D.IsDiag)
    (hSchur : (K * B⁻¹ * D - B).PosDef)
    {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, yMin i < yMax i) (hdy : ∀ i, 0 < dyMax i)
    {γ : ℝ} (hγ : 0 ≤ γ) (f : ℝ → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    lyapunovV3Deriv B K D γ yMin yMax dyMax f z ≤ 0 := by
  rw [lyapunovV3Deriv_def]
  dsimp only
  let s₁ := shapeFst (stateShape z)
  let s₂ := shapeSnd (stateShape z)
  let φ := statePhase z
  let e₁ := bmdvoErr1 yMin yMax f z
  let e₂ := bmdvoErr2 yMin yMax dyMax f z
  let ψ := bmdvoPsi yMin yMax dyMax f s₁ φ
  let jS1Inv := bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) s₁
  have hK_eq : K = Matrix.diagonal (fun i ↦ K i i) := hK_diag.diagonal_diag.symm
  have hD_eq : D = Matrix.diagonal (fun i ↦ D i i) := hD_diag.diagonal_diag.symm
  have hB_eq : B = Matrix.diagonal (fun i ↦ B i i) := hB_diag.diagonal_diag.symm
  have hBinv : B⁻¹ = Matrix.diagonal (fun i ↦ (B i i)⁻¹) :=
    inv_eq_diagonal_of_isDiag hB hB_diag
  have hKBD_isDiag : (K * B⁻¹ * D).IsDiag := by
    rw [hK_eq, hBinv, hD_eq, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    exact Matrix.isDiag_diagonal _
  have hsub_diag : B - K * B⁻¹ * D = Matrix.diagonal (fun k ↦ (B - K * B⁻¹ * D) k k) :=
    (hB_diag.sub hKBD_isDiag).diagonal_diag.symm
  have hdiag_mat : (B - K * B⁻¹ * D) * jS1Inv * diagVec dyMax =
      Matrix.diagonal (fun k ↦ (B - K * B⁻¹ * D) k k * jS1Inv k k * dyMax k) := by
    have hjS1_diag : jS1Inv = Matrix.diagonal (fun k ↦ jS1Inv k k) :=
      (bmdvoJacInvDiag_isDiag _ _).diagonal_diag.symm
    have hdy_diag : diagVec dyMax = Matrix.diagonal (fun k ↦ dyMax k) := diagVec_def dyMax
    conv_lhs => rw [hsub_diag, hjS1_diag, hdy_diag]
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  have hterm1 : ⟪e₂, matMulVec ((B - K * B⁻¹ * D) * jS1Inv * diagVec dyMax)
      (vecTanh s₂ - vecTanh ψ)⟫ ≤ 0 := by
    rw [inner_matMulVec_eq_dotProduct, dotProduct]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    have hSchur_pos : 0 < (K * B⁻¹ * D - B) i i := diag_pos_of_posDef hSchur i
    have hsub_neg : (B - K * B⁻¹ * D) i i < 0 := by
      have h1 : (B - K * B⁻¹ * D) i i = -((K * B⁻¹ * D - B) i i) := by simp
      linarith
    have hj_pos : 0 < jS1Inv i i := by
      dsimp [jS1Inv]
      rw [bmdvoJacInvDiag_apply, ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne]
      exact inv_pos.mpr (mul_pos (bmdvoDeltaY_pos hy i) (one_sub_tanh_sq_pos_stab (s₁ i)))
    have hdy_pos : 0 < dyMax i := hdy i
    have hmul_val : (((B - K * B⁻¹ * D) * jS1Inv * diagVec dyMax) *ᵥ
        (vecTanh s₂ - vecTanh ψ).ofLp) i =
        ((B - K * B⁻¹ * D) i i * jS1Inv i i * dyMax i) *
          (Real.tanh (s₂ i) - Real.tanh (ψ i)) := by
      rw [hdiag_mat, Matrix.mulVec_diagonal]
      rfl
    rw [hmul_val]
    have he2_eq : e₂ i = s₂ i - ψ i := rfl
    rw [← mul_assoc, he2_eq, mul_comm (s₂ i - ψ i) _, mul_assoc]
    have hcoeff_neg : (B - K * B⁻¹ * D) i i * jS1Inv i i * dyMax i ≤ 0 :=
      (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hsub_neg hj_pos) hdy_pos).le
    exact mul_nonpos_of_nonpos_of_nonneg hcoeff_neg (sub_mul_tanh_sub_nonneg (s₂ i) (ψ i))
  have hterm2 : 0 ≤ ‖matMulVec B e₁ + matMulVec K e₂‖ ^ 2 := sq_nonneg _
  have hterm3 : 0 ≤ γ * bmdvoPhaseFeedback B K D yMin yMax dyMax f z ^ 2 :=
    mul_nonneg hγ (sq_nonneg _)
  linarith

end BlockMatrixAndLyapunovDefs

section ChainRuleAndLyapunovDissipation

private lemma hasDerivWithinAt_artanh {g : ℝ → ℝ} {g' : ℝ} {s : Set ℝ} {t : ℝ}
    (hg : HasDerivWithinAt g g' s t) (ht : g t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivWithinAt (fun u ↦ Real.artanh (g u)) ((1 - g t ^ 2)⁻¹ * g') s t :=
  (Real.hasDerivAt_artanh ht).comp_hasDerivWithinAt t hg

private lemma hasDerivWithinAt_piLp_of_coord_stab {m : ℕ} {g : ℝ → Fin m → ℝ}
    {g' : Fin m → ℝ} {s : Set ℝ} {t : ℝ}
    (hg : ∀ i : Fin m, HasDerivWithinAt (fun u ↦ g u i) (g' i) s t) :
    HasDerivWithinAt (fun u ↦ WithLp.toLp 2 (g u)) (WithLp.toLp 2 g') s t := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm
  have hpi : HasDerivWithinAt g g' s t := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    exact tendsto_pi_nhds.mpr fun i ↦
      (hasDerivWithinAt_iff_tendsto_slope.mp (hg i)).congr fun _ ↦ rfl
  exact e.hasFDerivAt.comp_hasDerivWithinAt t hpi

private noncomputable def mkShapeFstCLM {n : ℕ} :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (2 * n)) :=
  mkShapeCLM.comp (ContinuousLinearMap.inl ℝ _ _)

private noncomputable def mkShapeSndCLM {n : ℕ} :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (2 * n)) :=
  mkShapeCLM.comp (ContinuousLinearMap.inr ℝ _ _)

private lemma mkShape_eq_add_zero {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    mkShape u v = mkShape u 0 + mkShape 0 v := by
  apply shape_ext
  · rw [shapeFst_mkShape, ← shapeFstCLM_apply, shapeFstCLM.map_add,
      shapeFstCLM_apply, shapeFstCLM_apply, shapeFst_mkShape, shapeFst_mkShape, add_zero]
  · rw [shapeSnd_mkShape, ← shapeSndCLM_apply, shapeSndCLM.map_add,
      shapeSndCLM_apply, shapeSndCLM_apply, shapeSnd_mkShape, shapeSnd_mkShape, zero_add]

private lemma hasDerivWithinAt_mkShape {n : ℕ} {f g : ℝ → EuclideanSpace ℝ (Fin n)}
    {f' g' : EuclideanSpace ℝ (Fin n)} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' s t) (hg : HasDerivWithinAt g g' s t) :
    HasDerivWithinAt (fun u ↦ mkShape (f u) (g u)) (mkShape f' g') s t := by
  have h1 := mkShapeFstCLM.hasFDerivAt.comp_hasDerivWithinAt t hf
  have h2 := mkShapeSndCLM.hasFDerivAt.comp_hasDerivWithinAt t hg
  refine ((h1.add h2).congr (fun u _ ↦ ?_) ?_).congr_deriv (mkShape_eq_add_zero f' g').symm
  · dsimp only [Function.comp_def, Pi.add_apply, mkShapeFstCLM, mkShapeSndCLM,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply, mkShapeCLM_apply]
    exact mkShape_eq_add_zero (f u) (g u)
  · dsimp only [Function.comp_def, Pi.add_apply, mkShapeFstCLM, mkShapeSndCLM,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply, mkShapeCLM_apply]
    exact mkShape_eq_add_zero (f t) (g t)

private lemma sub_add_sub_cancel_vec {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a b c d e : E) (k : ℝ) :
    (a + b - c - d - e) - ((1 + k) • a + b) = -c - d - e - k • a := by
  rw [add_smul, one_smul]
  abel

/-- Chain rule within `s` at `t` for $\boldsymbol{\psi}(\boldsymbol{s}_1(u), \varphi(u))$ along
$J_{\boldsymbol{s}_1}\dot{\boldsymbol{s}}_1 = \breve{\delta}_{\dot{\boldsymbol{y}}}
\tanh(\boldsymbol{s}_2)$. -/
theorem hasDerivWithinAt_bmdvoPsi {n : ℕ} {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, yMin i < yMax i) (hdy : ∀ i, 0 < dyMax i)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 2 f)
    {T : ℝ} (hT : 0 < T) (hf_per : Function.Periodic f T)
    (hf_pos_bd : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i, yMin i < f φ i ∧ f φ i < yMax i)
    (hstrict : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i,
      bmdvoDeltaY yMin yMax i ^ 2 * |deriv f φ i| <
        |bmdvoDeltaY yMin yMax i ^ 2 - (f φ i - bmdvoYAvg yMin yMax i) ^ 2| * dyMax i)
    {s₁ s₂ : ℝ → EuclideanSpace ℝ (Fin n)} {φ φ' : ℝ → ℝ} {s : Set ℝ} {t : ℝ}
    (hs₁ : HasDerivWithinAt s₁
      (matMulVec (bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) (s₁ t))
        (matMulVec (diagVec dyMax) (vecTanh (s₂ t)))) s t)
    (hφ : HasDerivWithinAt φ (φ' t) s t) :
    HasDerivWithinAt (fun u ↦ bmdvoPsi yMin yMax dyMax f (s₁ u) (φ u))
      (φ' t • bmdvoPsiPhi yMin yMax dyMax f (s₁ t) (φ t) +
        bmdvoPsiT yMin yMax dyMax f (s₁ t) (s₂ t) (φ t)) s t := by
  obtain ⟨hfQ, θ, _, hθ_lt, hpsi_bd, h_tanh_psi, _⟩ :=
    psiDefinable_strict hy hdy hf hT hf_per hf_pos_bd hstrict
  have hth_s₁ := hasDerivWithinAt_vecTanh hs₁
  have hgp_d : HasDerivWithinAt (fun u ↦ bmdvoDesiredPos yMin yMax f (φ u))
      (φ' t • matMulVec (bmdvoJacInvDiag (bmdvoDeltaY yMin yMax)
        (bmdvoDesiredPos yMin yMax f (φ t)))
        (matMulVec (diagVec dyMax) (vecTanh (bmdvoDesiredVel dyMax f (φ t))))) s t := by
    have h0 := (hasDerivAt_bmdvoDesiredPos (φ' := fun _ ↦ 1) hy hdy hf hfQ
      (hasDerivAt_id (φ t))).scomp_hasDerivWithinAt t hφ
    simpa only [Function.comp_def, id_eq, one_smul] using h0
  have hgv_d : HasDerivWithinAt (fun u ↦ bmdvoDesiredVel dyMax f (φ u))
      (φ' t • bmdvoGa dyMax f (φ t)) s t := by
    have h0 := (hasDerivAt_bmdvoDesiredVel (φ' := fun _ ↦ 1) hdy hf hfQ
      (hasDerivAt_id (φ t))).scomp_hasDerivWithinAt t hφ
    simpa only [Function.comp_def, id_eq, one_smul] using h0
  have hth_gp := hasDerivWithinAt_vecTanh hgp_d
  have hth_gv := hasDerivWithinAt_vecTanh hgv_d
  let g' : Fin n → ℝ := fun i ↦
    φ' t * bmdvoPsiPhi yMin yMax dyMax f (s₁ t) (φ t) i +
      bmdvoPsiT yMin yMax dyMax f (s₁ t) (s₂ t) (φ t) i
  simp_rw [bmdvoPsi_def, vecArtanh_def]
  refine (hasDerivWithinAt_piLp_of_coord_stab (g' := g') fun i ↦ ?_).congr_deriv ?_
  · have hs1_i : HasDerivWithinAt (fun u ↦ Real.tanh (s₁ u i))
        ((1 - Real.tanh (s₁ t i) ^ 2) *
          ((bmdvoDeltaY yMin yMax i * (1 - Real.tanh (s₁ t i) ^ 2))⁻¹ *
            (dyMax i * Real.tanh (s₂ t i)))) s t := by
      refine ((coordCLM i).hasFDerivAt.comp_hasDerivWithinAt t hth_s₁).congr_deriv ?_
      simp [bmdvoJacInvDiag_def]
    have hgp_i : HasDerivWithinAt (fun u ↦ Real.tanh (bmdvoDesiredPos yMin yMax f (φ u) i))
        ((1 - Real.tanh (bmdvoDesiredPos yMin yMax f (φ t) i) ^ 2) *
          (φ' t * ((bmdvoDeltaY yMin yMax i *
            (1 - Real.tanh (bmdvoDesiredPos yMin yMax f (φ t) i) ^ 2))⁻¹ *
            (dyMax i * Real.tanh (bmdvoDesiredVel dyMax f (φ t) i))))) s t := by
      refine ((coordCLM i).hasFDerivAt.comp_hasDerivWithinAt t hth_gp).congr_deriv ?_
      simp [bmdvoJacInvDiag_def, smul_eq_mul]
    have hgv_i : HasDerivWithinAt (fun u ↦ Real.tanh (bmdvoDesiredVel dyMax f (φ u) i))
        ((1 - Real.tanh (bmdvoDesiredVel dyMax f (φ t) i) ^ 2) *
          (φ' t * bmdvoGa dyMax f (φ t) i)) s t := by
      simpa [Function.comp_def, coordCLM_apply] using
        (coordCLM i).hasFDerivAt.comp_hasDerivWithinAt t hth_gv
    let num := fun u ↦ (1 - Real.tanh (s₁ u i) ^ 2) *
      Real.tanh (bmdvoDesiredVel dyMax f (φ u) i)
    let den := fun u ↦ 1 - Real.tanh (bmdvoDesiredPos yMin yMax f (φ u) i) ^ 2
    have hden_ne : den t ≠ 0 := (one_sub_tanh_sq_pos_stab _).ne'
    let num' : ℝ :=
      -(2 * Real.tanh (s₁ t i) * ((1 - Real.tanh (s₁ t i) ^ 2) *
          ((bmdvoDeltaY yMin yMax i * (1 - Real.tanh (s₁ t i) ^ 2))⁻¹ *
            (dyMax i * Real.tanh (s₂ t i))))) *
        Real.tanh (bmdvoDesiredVel dyMax f (φ t) i) +
      (1 - Real.tanh (s₁ t i) ^ 2) *
        ((1 - Real.tanh (bmdvoDesiredVel dyMax f (φ t) i) ^ 2) *
          (φ' t * bmdvoGa dyMax f (φ t) i))
    let den' : ℝ :=
      -(2 * Real.tanh (bmdvoDesiredPos yMin yMax f (φ t) i) *
          ((1 - Real.tanh (bmdvoDesiredPos yMin yMax f (φ t) i) ^ 2) *
            (φ' t * ((bmdvoDeltaY yMin yMax i *
              (1 - Real.tanh (bmdvoDesiredPos yMin yMax f (φ t) i) ^ 2))⁻¹ *
              (dyMax i * Real.tanh (bmdvoDesiredVel dyMax f (φ t) i))))))
    have hnum_d : HasDerivWithinAt num num' s t := by
      refine (((hs1_i.pow 2).const_sub 1).mul hgv_i).congr_deriv ?_
      dsimp only [num', Pi.pow_apply]; ring
    have hden_d : HasDerivWithinAt den den' s t := by
      refine ((hgp_i.pow 2).const_sub 1).congr_deriv ?_
      dsimp only [den', Pi.pow_apply]; ring
    have hquot0 : HasDerivWithinAt (fun u ↦ num u / den u)
        ((num' * den t - num t * den') / den t ^ 2) s t := hnum_d.div hden_d hden_ne
    have hquot_eq : ∀ u : ℝ, bmdvoPsiArg yMin yMax dyMax f (s₁ u) (φ u) i = num u / den u := by
      intro u
      change bmdvoPsiArg yMin yMax dyMax f (s₁ u) (φ u) i =
        (1 - Real.tanh (s₁ u i) ^ 2) * Real.tanh (bmdvoDesiredVel dyMax f (φ u) i) /
          (1 - Real.tanh (bmdvoDesiredPos yMin yMax f (φ u) i) ^ 2)
      rw [bmdvoPsiArg_apply, tanh_bmdvoDesiredPos hy hfQ (φ u) i,
        tanh_bmdvoDesiredVel hdy hfQ (φ u) i]
      ring
    have hquot : HasDerivWithinAt (fun u ↦ bmdvoPsiArg yMin yMax dyMax f (s₁ u) (φ u) i)
        ((num' * den t - num t * den') / den t ^ 2) s t :=
      hquot0.congr (fun u _ ↦ hquot_eq u) (hquot_eq t)
    refine (hasDerivWithinAt_artanh hquot
      (abs_lt.mp ((hpsi_bd (s₁ t) (φ t) i).trans_lt hθ_lt))).congr_deriv ?_
    have hδ : bmdvoDeltaY yMin yMax i ≠ 0 := (bmdvoDeltaY_pos hy i).ne'
    have hdy_ne : dyMax i ≠ 0 := (hdy i).ne'
    have hs1_ne : 1 - Real.tanh (s₁ t i) ^ 2 ≠ 0 := (one_sub_tanh_sq_pos_stab _).ne'
    have hgp_ne : 1 - Real.tanh (bmdvoDesiredPos yMin yMax f (φ t) i) ^ 2 ≠ 0 :=
      (one_sub_tanh_sq_pos_stab _).ne'
    have harg_eq : bmdvoPsiArg yMin yMax dyMax f (s₁ t) (φ t) i =
        ((1 - Real.tanh (s₁ t i) ^ 2) /
          (1 - Real.tanh (bmdvoDesiredPos yMin yMax f (φ t) i) ^ 2)) *
          Real.tanh (bmdvoDesiredVel dyMax f (φ t) i) := by
      rw [bmdvoPsiArg_apply, tanh_bmdvoDesiredPos hy hfQ (φ t) i,
        tanh_bmdvoDesiredVel hdy hfQ (φ t) i]
    have hpsi_eq : Real.tanh (bmdvoPsi yMin yMax dyMax f (s₁ t) (φ t) i) =
        ((1 - Real.tanh (s₁ t i) ^ 2) /
          (1 - Real.tanh (bmdvoDesiredPos yMin yMax f (φ t) i) ^ 2)) *
          Real.tanh (bmdvoDesiredVel dyMax f (φ t) i) :=
      (congr_arg (fun u ↦ u i) (h_tanh_psi (s₁ t) (φ t))).trans harg_eq
    have hpsi_ne : 1 - (((1 - Real.tanh (s₁ t i) ^ 2) /
        (1 - Real.tanh (bmdvoDesiredPos yMin yMax f (φ t) i) ^ 2)) *
        Real.tanh (bmdvoDesiredVel dyMax f (φ t) i)) ^ 2 ≠ 0 := by
      rw [← hpsi_eq]; exact (one_sub_tanh_sq_pos_stab _).ne'
    dsimp only [g', num, den, num', den']
    rw [bmdvoPsiPhi_apply, bmdvoPsiT_apply, harg_eq, hpsi_eq]
    generalize bmdvoDeltaY yMin yMax i = δ at hδ ⊢
    generalize dyMax i = dy at hdy_ne ⊢
    generalize Real.tanh (s₁ t i) = t1 at hs1_ne hpsi_ne ⊢
    generalize Real.tanh (s₂ t i) = t2
    generalize Real.tanh (bmdvoDesiredPos yMin yMax f (φ t) i) = gp at hgp_ne hpsi_ne ⊢
    generalize Real.tanh (bmdvoDesiredVel dyMax f (φ t) i) = gv at hpsi_ne ⊢
    dsimp only
    field_simp [hδ, hdy_ne, hs1_ne, hgp_ne, hpsi_ne]
    ring
  · ext i; rfl

/-- Time derivatives of `bmdvoErr1` and `bmdvoErr2` along `bmdvoVectorField`. -/
theorem hasDerivWithinAt_bmdvo_errors {n : ℕ} (B K D : Matrix (Fin n) (Fin n) ℝ)
    (γ : ℝ) {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, yMin i < yMax i) (hdy : ∀ i, 0 < dyMax i)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 2 f)
    {T : ℝ} (hT : 0 < T) (hf_per : Function.Periodic f T)
    (hf_pos_bd : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i, yMin i < f φ i ∧ f φ i < yMax i)
    (hstrict : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i,
      bmdvoDeltaY yMin yMax i ^ 2 * |deriv f φ i| <
        |bmdvoDeltaY yMin yMax i ^ 2 - (f φ i - bmdvoYAvg yMin yMax i) ^ 2| * dyMax i)
    {z : ℝ → EuclideanSpace ℝ (Fin (2 * n + 1))} {s : Set ℝ} {t : ℝ}
    (hz : HasDerivWithinAt z (bmdvoVectorField B K D γ yMin yMax dyMax f (z t)) s t) :
    HasDerivWithinAt (fun u ↦ bmdvoErr1 yMin yMax f (z u))
      (matMulVec (bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) (shapeFst (stateShape (z t))) *
        diagVec dyMax)
        (vecTanh (shapeSnd (stateShape (z t))) -
          vecTanh (bmdvoPsi yMin yMax dyMax f
            (shapeFst (stateShape (z t))) (statePhase (z t)))) -
        (γ * bmdvoPhaseFeedback B K D yMin yMax dyMax f (z t)) •
          matMulVec (bmdvoJacInvDiag (bmdvoDeltaY yMin yMax)
            (bmdvoDesiredPos yMin yMax f (statePhase (z t))))
            (matMulVec (diagVec dyMax)
              (vecTanh (bmdvoDesiredVel dyMax f (statePhase (z t)))))) s t ∧
    HasDerivWithinAt (fun u ↦ bmdvoErr2 yMin yMax dyMax f (z u))
      (-matMulVec B (bmdvoErr1 yMin yMax f (z t)) -
        matMulVec K (bmdvoErr2 yMin yMax dyMax f (z t)) -
        matMulVec (B⁻¹ * D *
          bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) (shapeFst (stateShape (z t))) *
          diagVec dyMax)
          (vecTanh (shapeSnd (stateShape (z t))) -
            vecTanh (bmdvoPsi yMin yMax dyMax f
              (shapeFst (stateShape (z t))) (statePhase (z t)))) -
        (γ * bmdvoPhaseFeedback B K D yMin yMax dyMax f (z t)) •
          bmdvoPsiPhi yMin yMax dyMax f
            (shapeFst (stateShape (z t))) (statePhase (z t))) s t := by
  obtain ⟨hfQ, _, _, _, _, h_tanh_psi, _⟩ :=
    psiDefinable_strict hy hdy hf hT hf_per hf_pos_bd hstrict
  let s₁ := shapeFst (stateShape (z t))
  let s₂ := shapeSnd (stateShape (z t))
  let φ := statePhase (z t)
  let jS1Inv := bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) s₁
  let gp := bmdvoDesiredPos yMin yMax f φ
  let gv := bmdvoDesiredVel dyMax f φ
  let ψ := bmdvoPsi yMin yMax dyMax f s₁ φ
  let W := bmdvoPhaseFeedback B K D yMin yMax dyMax f (z t)
  let gp' := matMulVec (bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) gp)
    (matMulVec (diagVec dyMax) (vecTanh gv))
  have hs1 : HasDerivWithinAt (fun u ↦ shapeFst (stateShape (z u)))
      (matMulVec jS1Inv (matMulVec (diagVec dyMax) (vecTanh s₂))) s t := by
    have h := shapeFstCLM.hasFDerivAt.comp_hasDerivWithinAt t
      (stateShapeCLM.hasFDerivAt.comp_hasDerivWithinAt t hz)
    simpa only [Function.comp_def, stateShapeCLM_apply, shapeFstCLM_apply,
      stateShape_bmdvoVectorField, shapeFst_mkShape] using h
  have hs2 : HasDerivWithinAt (fun u ↦ shapeSnd (stateShape (z u)))
      (bmdvoPsiPhi yMin yMax dyMax f s₁ φ + bmdvoPsiT yMin yMax dyMax f s₁ s₂ φ -
        matMulVec B (bmdvoErr1 yMin yMax f (z t)) -
        matMulVec K (bmdvoErr2 yMin yMax dyMax f (z t)) -
        matMulVec (B⁻¹ * D * jS1Inv * diagVec dyMax) (vecTanh s₂ - vecTanh ψ)) s t := by
    have h := shapeSndCLM.hasFDerivAt.comp_hasDerivWithinAt t
      (stateShapeCLM.hasFDerivAt.comp_hasDerivWithinAt t hz)
    simpa only [Function.comp_def, stateShapeCLM_apply, shapeSndCLM_apply,
      stateShape_bmdvoVectorField, shapeSnd_mkShape] using h
  have hph : HasDerivWithinAt (fun u ↦ statePhase (z u)) (1 + γ * W) s t := by
    have h := statePhaseCLM.hasFDerivAt.comp_hasDerivWithinAt t hz
    simpa only [Function.comp_def, statePhaseCLM_apply, statePhase_bmdvoVectorField] using h
  have hgp : HasDerivWithinAt (fun u ↦ bmdvoDesiredPos yMin yMax f (statePhase (z u)))
      ((1 + γ * W) • gp') s t := by
    have h0 := (hasDerivAt_bmdvoDesiredPos (φ' := fun _ ↦ 1) hy hdy hf hfQ
      (hasDerivAt_id φ)).scomp_hasDerivWithinAt t hph
    simpa only [Function.comp_def, id_eq, one_smul] using h0
  have hpsi := hasDerivWithinAt_bmdvoPsi hy hdy hf hT hf_per hf_pos_bd hstrict
    (s₂ := fun u ↦ shapeSnd (stateShape (z u))) (φ' := fun _ ↦ 1 + γ * W) hs1 hph
  have hgp'_eq : gp' = matMulVec (jS1Inv * diagVec dyMax) (vecTanh ψ) := by
    ext i
    have hδ := (bmdvoDeltaY_pos hy i).ne'
    have hs1_ne : 1 - Real.tanh (s₁ i) ^ 2 ≠ 0 := (one_sub_tanh_sq_pos_stab _).ne'
    have hgp_ne : 1 - Real.tanh (gp i) ^ 2 ≠ 0 := (one_sub_tanh_sq_pos_stab _).ne'
    have hψ_i : Real.tanh (ψ i) =
        ((1 - Real.tanh (s₁ i) ^ 2) / (1 - Real.tanh (gp i) ^ 2)) * Real.tanh (gv i) := by
      have h1 : Real.tanh (ψ i) = bmdvoPsiArg yMin yMax dyMax f s₁ φ i :=
        congr_arg (fun u ↦ u i) (h_tanh_psi s₁ φ)
      rw [h1, bmdvoPsiArg_apply]
      dsimp only [gp, gv]
      rw [tanh_bmdvoDesiredPos hy hfQ φ i, tanh_bmdvoDesiredVel hdy hfQ φ i]
    dsimp only [gp', jS1Inv]
    simp only [matMulVec_apply, bmdvoJacInvDiag_def, diagVec_def, Matrix.diagonal_mul_diagonal,
      Matrix.mulVec_diagonal]
    rw [vecTanh_apply, vecTanh_apply, hψ_i]
    field_simp [hδ, hs1_ne, hgp_ne]
  refine ⟨?_, ?_⟩
  · refine (hs1.sub hgp).congr_deriv ?_
    rw [← matMulVec_mul, matMulVec_sub, ← hgp'_eq, add_smul, one_smul, sub_add_eq_sub_sub]
  · refine (hs2.sub hpsi).congr_deriv ?_
    exact sub_add_sub_cancel_vec _ _ _ _ _ _

private lemma sub_matMulVec {m n : ℕ} (A C : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    matMulVec (A - C) x = matMulVec A x - matMulVec C x := by
  apply WithLp.ofLp_injective 2
  ext i
  simp [matMulVec_apply, Matrix.sub_mulVec]

private lemma matMulVec_neg_stab {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    matMulVec A (-x) = -matMulVec A x :=
  (matMulVecCLM A).map_neg x

/-- Lyapunov time-derivative identity along forward trajectories of `bmdvoVectorField`. -/
theorem hasDerivWithinAt_lyapunovV3 {n : ℕ} (B K D : Matrix (Fin n) (Fin n) ℝ)
    (hB : B.PosDef) (hB_diag : B.IsDiag) (hK_diag : K.IsDiag) (hD_diag : D.IsDiag)
    (γ : ℝ) {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, yMin i < yMax i) (hdy : ∀ i, 0 < dyMax i)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 2 f)
    {T : ℝ} (hT : 0 < T) (hf_per : Function.Periodic f T)
    (hf_pos_bd : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i, yMin i < f φ i ∧ f φ i < yMax i)
    (hstrict : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i,
      bmdvoDeltaY yMin yMax i ^ 2 * |deriv f φ i| <
        |bmdvoDeltaY yMin yMax i ^ 2 - (f φ i - bmdvoYAvg yMin yMax i) ^ 2| * dyMax i)
    {z : ℝ → EuclideanSpace ℝ (Fin (2 * n + 1))} {s : Set ℝ} {t : ℝ}
    (hz : HasDerivWithinAt z (bmdvoVectorField B K D γ yMin yMax dyMax f (z t)) s t) :
    HasDerivWithinAt (fun u ↦ lyapunovV3 B K D yMin yMax dyMax f (z u))
      (lyapunovV3Deriv B K D γ yMin yMax dyMax f (z t)) s t := by
  obtain ⟨he1, he2⟩ :=
    hasDerivWithinAt_bmdvo_errors B K D γ hy hdy hf hT hf_per hf_pos_bd hstrict hz
  let P := bmdvoBlockP B K D
  have hP_symm : P.IsSymm := bmdvoBlockP_isSymm hD_diag.isSymm hK_diag.isSymm
  let err := fun u ↦ mkShape (bmdvoErr1 yMin yMax f (z u)) (bmdvoErr2 yMin yMax dyMax f (z u))
  have herr := hasDerivWithinAt_mkShape he1 he2
  refine ((herr.inner ℝ ((matMulVecCLM P).hasFDerivAt.comp_hasDerivWithinAt t herr)).const_mul
    (1 / 2 : ℝ)).congr_deriv ?_
  have hsymm_eq : ∀ v : EuclideanSpace ℝ (Fin (2 * n)),
      (1 / 2 : ℝ) * (⟪err t, matMulVec P v⟫ + ⟪v, matMulVec P (err t)⟫) =
        ⟪err t, matMulVec P v⟫ := fun v ↦ by
    rw [← inner_matMulVec_symm hP_symm v (err t), real_inner_comm (matMulVec P v) (err t)]
    ring
  dsimp only [Function.comp_def, matMulVecCLM_apply]
  rw [hsymm_eq]
  let s₁ := shapeFst (stateShape (z t))
  let s₂ := shapeSnd (stateShape (z t))
  let φ := statePhase (z t)
  let e₁ := bmdvoErr1 yMin yMax f (z t)
  let e₂ := bmdvoErr2 yMin yMax dyMax f (z t)
  let ψ := bmdvoPsi yMin yMax dyMax f s₁ φ
  let jS1Inv := bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) s₁
  let gp' := matMulVec (bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) (bmdvoDesiredPos yMin yMax f φ))
    (matMulVec (diagVec dyMax) (vecTanh (bmdvoDesiredVel dyMax f φ)))
  let psiPhi := bmdvoPsiPhi yMin yMax dyMax f s₁ φ
  let W := bmdvoPhaseFeedback B K D yMin yMax dyMax f (z t)
  have hBBinv : B * B⁻¹ = 1 := by
    have hB_eq : B = Matrix.diagonal (fun i ↦ B i i) := hB_diag.diagonal_diag.symm
    rw [inv_eq_diagonal_of_isDiag hB hB_diag]
    conv_lhs => rw [hB_eq]
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [(diag_pos_of_posDef hB i).ne']
    · simp [hij]
  have hD_cancel : ∀ w : EuclideanSpace ℝ (Fin n),
      ⟪e₁, matMulVec D (matMulVec (jS1Inv * diagVec dyMax) w)⟫ =
      ⟪e₁, matMulVec B (matMulVec (B⁻¹ * D * jS1Inv * diagVec dyMax) w)⟫ := fun w ↦ by
    rw [← matMulVec_mul, ← matMulVec_mul]
    congr 2
    simp only [← Matrix.mul_assoc, hBBinv, Matrix.one_mul]
  have hK_term : ∀ w : EuclideanSpace ℝ (Fin n),
      ⟪e₂, matMulVec K (matMulVec (B⁻¹ * D * jS1Inv * diagVec dyMax) w)⟫ =
      ⟪e₂, matMulVec (K * B⁻¹ * D * jS1Inv * diagVec dyMax) w⟫ := fun w ↦ by
    rw [← matMulVec_mul]
    simp only [Matrix.mul_assoc]
  have hB_term : ∀ w : EuclideanSpace ℝ (Fin n),
      ⟪e₂, matMulVec B (matMulVec (jS1Inv * diagVec dyMax) w)⟫ =
      ⟪e₂, matMulVec (B * jS1Inv * diagVec dyMax) w⟫ := fun w ↦ by
    rw [← matMulVec_mul, Matrix.mul_assoc]
  have hSchur_term : ∀ w : EuclideanSpace ℝ (Fin n),
      ⟪e₂, matMulVec (B * jS1Inv * diagVec dyMax) w⟫ -
      ⟪e₂, matMulVec (K * B⁻¹ * D * jS1Inv * diagVec dyMax) w⟫ =
      ⟪e₂, matMulVec ((B - K * B⁻¹ * D) * jS1Inv * diagVec dyMax) w⟫ := fun w ↦ by
    rw [← inner_sub_right, ← sub_matMulVec, ← Matrix.sub_mul, ← Matrix.sub_mul]
  have hnorm_term : ‖matMulVec B e₁ + matMulVec K e₂‖ ^ 2 =
      ⟪matMulVec B e₁, matMulVec B e₁⟫ + ⟪matMulVec B e₁, matMulVec K e₂⟫ +
      ⟪matMulVec K e₂, matMulVec B e₁⟫ + ⟪matMulVec K e₂, matMulVec K e₂⟫ := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
    ring
  have hW_term : W = ⟪matMulVec D e₁ + matMulVec B e₂, gp'⟫ +
      ⟪matMulVec B e₁ + matMulVec K e₂, psiPhi⟫ := by
    dsimp [W]
    rw [bmdvoPhaseFeedback_def, hD_diag.isSymm.eq, hB_diag.isSymm.eq, hK_diag.isSymm.eq]
  have hB_self : ⟪e₁, matMulVec B (matMulVec B e₁)⟫ = ⟪matMulVec B e₁, matMulVec B e₁⟫ :=
    (inner_matMulVec_symm hB_diag.isSymm e₁ (matMulVec B e₁)).symm
  have hBK : ⟪e₁, matMulVec B (matMulVec K e₂)⟫ = ⟪matMulVec B e₁, matMulVec K e₂⟫ :=
    (inner_matMulVec_symm hB_diag.isSymm e₁ (matMulVec K e₂)).symm
  have hKB : ⟪e₂, matMulVec K (matMulVec B e₁)⟫ = ⟪matMulVec K e₂, matMulVec B e₁⟫ :=
    (inner_matMulVec_symm hK_diag.isSymm e₂ (matMulVec B e₁)).symm
  have hK_self : ⟪e₂, matMulVec K (matMulVec K e₂)⟫ = ⟪matMulVec K e₂, matMulVec K e₂⟫ :=
    (inner_matMulVec_symm hK_diag.isSymm e₂ (matMulVec K e₂)).symm
  have hD_gp : ⟪e₁, matMulVec D gp'⟫ = ⟪matMulVec D e₁, gp'⟫ :=
    (inner_matMulVec_symm hD_diag.isSymm e₁ gp').symm
  have hB_gp : ⟪e₂, matMulVec B gp'⟫ = ⟪matMulVec B e₂, gp'⟫ :=
    (inner_matMulVec_symm hB_diag.isSymm e₂ gp').symm
  have hB_psi : ⟪e₁, matMulVec B psiPhi⟫ = ⟪matMulVec B e₁, psiPhi⟫ :=
    (inner_matMulVec_symm hB_diag.isSymm e₁ psiPhi).symm
  have hK_psi : ⟪e₂, matMulVec K psiPhi⟫ = ⟪matMulVec K e₂, psiPhi⟫ :=
    (inner_matMulVec_symm hK_diag.isSymm e₂ psiPhi).symm
  dsimp only [s₁, s₂, φ, e₁, e₂, ψ, jS1Inv, gp', psiPhi, W] at hD_cancel hK_term hB_term hSchur_term
  dsimp only [s₁, s₂, φ, e₁, e₂, ψ, jS1Inv, gp', psiPhi, W] at hnorm_term hW_term hB_self hBK hKB
  dsimp only [s₁, s₂, φ, e₁, e₂, ψ, jS1Inv, gp', psiPhi, W] at hK_self hD_gp hB_gp hB_psi hK_psi
  dsimp only [err, P]
  rw [inner_mkShape_bmdvoBlockP, hB_diag.isSymm.eq, lyapunovV3Deriv_def]
  dsimp only
  simp only [matMulVec_sub, matMulVec_smul, matMulVec_neg_stab,
    inner_sub_right, inner_neg_right, inner_smul_right]
  rw [hD_cancel, hD_cancel, hK_term, hK_term, hB_term, hB_term,
    ← hSchur_term, ← hSchur_term, hB_self, hBK, hKB, hK_self,
    hD_gp, hB_gp, hB_psi, hK_psi, hnorm_term, hW_term, inner_add_left, inner_add_left]
  ring

/-- Monotonic non-increase of `lyapunovV3` along forward solutions of `bmdvoVectorField`. -/
theorem lyapunovV3_antitone_of_forward {n : ℕ} {B K D : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosDef) (hB_diag : B.IsDiag) (hK_diag : K.IsDiag) (hD_diag : D.IsDiag)
    (hSchur : (K * B⁻¹ * D - B).PosDef)
    {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, yMin i < yMax i) (hdy : ∀ i, 0 < dyMax i)
    {γ : ℝ} (hγ : 0 ≤ γ)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 2 f)
    {T : ℝ} (hT : 0 < T) (hf_per : Function.Periodic f T)
    (hf_pos_bd : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i, yMin i < f φ i ∧ f φ i < yMax i)
    (hstrict : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i,
      bmdvoDeltaY yMin yMax i ^ 2 * |deriv f φ i| <
        |bmdvoDeltaY yMin yMax i ^ 2 - (f φ i - bmdvoYAvg yMin yMax i) ^ 2| * dyMax i)
    {z : ℝ → EuclideanSpace ℝ (Fin (2 * n + 1))} {t₀ : ℝ}
    (hz : IsForwardSolutionOn (bmdvoVectorField B K D γ yMin yMax dyMax f) z t₀) :
    AntitoneOn (fun t ↦ lyapunovV3 B K D yMin yMax dyMax f (z t)) (Ici t₀) := by
  have hcont : ContinuousOn (fun t ↦ lyapunovV3 B K D yMin yMax dyMax f (z t)) (Ici t₀) :=
    fun t ht ↦ (hasDerivWithinAt_lyapunovV3 B K D hB hB_diag hK_diag hD_diag γ hy hdy hf hT
      hf_per hf_pos_bd hstrict (hz.2 t ht)).continuousWithinAt
  intro a ha b hb hab
  have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 0)
    (hcont.mono (fun _ hr ↦ (ha : t₀ ≤ a).trans hr))
    (fun s hs ↦ hasDerivWithinAt_lyapunovV3 B K D hB hB_diag hK_diag hD_diag γ hy hdy hf hT
      hf_per hf_pos_bd hstrict
      ((hz.2 s (le_trans ha hs)).mono (Ici_subset_Ici.mpr (le_trans ha hs))))
    (fun s _ ↦ by
      simpa using lyapunovV3Deriv_nonpos hB hB_diag hK_diag hD_diag hSchur hy hdy hγ f (z s))
    hab
  simpa using hle

end ChainRuleAndLyapunovDissipation

end Papers.arxiv_2204_07766

end
