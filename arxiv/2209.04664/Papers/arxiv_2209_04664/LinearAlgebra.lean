module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kramkov, Mihai Sîrbu, "Backward
   martingale transport and Fitzpatrick functions in pseudo-Euclidean spaces", arXiv:2209.04664,
   https://arxiv.org/abs/2209.04664, DOI: https://doi.org/10.1214/23-aap1998. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2209_04664.SubdifferentialProj

import Mathlib.Analysis.Matrix.Order

/-!
# Linear Algebra in Pseudo-Euclidean Spaces (Section 4)

Formalization of Section 4 (`\label{sec:linear}`, Theorems 6–8) of Kramkov and Sîrbu,
*Backward martingale transport and Fitzpatrick functions in pseudo-Euclidean spaces*
(`arXiv:2209.04664v3`), under standard Lean axioms:

1. **Riccati-type positive semidefinite decomposition (`existsUnique_riccati_decomp`,
   `riccati_decomp_properties`, Theorem 6)**: for $S \in \mathcal{S}^d_m$ and $\Sigma > 0$,
   there exist unique symmetric positive semidefinite matrices $Q, R$ with $\Sigma = Q + R$,
   $Q S Q \ge 0$, $R S R \le 0$, and $Q S R = 0$, satisfying $\mathrm{rank}\, Q = m$,
   $\mathrm{rank}\, R = d - m$, $Q S Q - R S R > 0$, $Q \Sigma^{-1} Q = Q$,
   $R \Sigma^{-1} R = R$, and $Q \Sigma^{-1} R = 0$.
2. **Idempotent pseudo-orthogonal projection (`existsUnique_idempotent_proj`,
   `idempotent_proj_properties`, Theorem 7)**: for $S \in \mathcal{S}^d_m$ and $\Sigma > 0$,
   $P = Q \Sigma^{-1}$ is the unique idempotent matrix with $P \Sigma$ and $S P$ symmetric,
   $P \Sigma \ge 0$, $(I - P) \Sigma \ge 0$, $S P \ge 0$, and $S(I - P) \le 0$, and satisfies
   $S P - S(I - P) = S(2P - I) > 0$.
3. **Affine maximal strictly $S$-monotone sets (`affine_maximal_strictly_sMonotone_iff`,
   `sProj_affine_maximal_strictly_sMonotone`, Theorem 8)**: characterization of nonempty affine
   maximal strictly $S$-monotone subsets $G \subseteq \mathbb{R}^d$ via idempotent matrices $P$
   with $S P$ symmetric, $S P \ge 0$, $S(I - P) \le 0$, and $S(2P - I) > 0$, together with the
   explicit projection formula $P_G(y) = \{x_0 + P(y - x_0)\}$.

## Source correspondence

Corresponds to `bmt-plan.tex` (`arXiv:2209.04664`), Section 4
(`\label{sec:linear}`): Theorem 6 (`\label{th:6}`), Theorem 7 (`\label{th:7}`), and
Theorem 8 (`\label{th:8}`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace MatrixOrder NNReal Pointwise

namespace Papers.arxiv_2209_04664

/-! ### 1. Simultaneous congruence diagonalization and Theorem 6 (`\label{th:6}`) -/

section Theorem6

variable {d : ℕ}
private lemma mulVec_dotProduct (M : Matrix (Fin d) (Fin d) ℝ) (u v : Fin d → ℝ) :
    (M *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (Mᵀ *ᵥ v) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
private lemma real_posSemidef_iff {A : Matrix (Fin d) (Fin d) ℝ} :
    A.PosSemidef ↔ A.IsSymm ∧ ∀ x : Fin d → ℝ, 0 ≤ x ⬝ᵥ (A *ᵥ x) := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.isHermitian_iff_isSymm]
  simp only [star_trivial]
private lemma real_posDef_iff {A : Matrix (Fin d) (Fin d) ℝ} :
    A.PosDef ↔ A.IsSymm ∧ ∀ ⦃x : Fin d → ℝ⦄, x ≠ 0 → 0 < x ⬝ᵥ (A *ᵥ x) := by
  rw [Matrix.posDef_iff_dotProduct_mulVec, Matrix.isHermitian_iff_isSymm]
  simp only [star_trivial]
private lemma sigPos_congr_of_isUnit_det {A V : Matrix (Fin d) (Fin d) ℝ}
    (hV : IsUnit V.det) :
    sigPos (Matrix.toQuadraticForm' (Vᵀ * A * V)) = sigPos (Matrix.toQuadraticForm' A) := by
  let e : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun v ↦ V *ᵥ v
      map_add' := Matrix.mulVec_add V
      map_smul' := fun c v ↦ Matrix.mulVec_smul V c v
      invFun := fun v ↦ V⁻¹ *ᵥ v
      left_inv := fun v ↦ by
        dsimp only
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul V hV, Matrix.one_mulVec]
      right_inv := fun v ↦ by
        dsimp only
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv V hV, Matrix.one_mulVec] }
  have heq : QuadraticMap.Equivalent (Matrix.toQuadraticForm' (Vᵀ * A * V))
      (Matrix.toQuadraticForm' A) := by
    refine ⟨⟨e, fun v ↦ ?_⟩⟩
    simp only [e, Matrix.toQuadraticForm'_apply]
    calc V *ᵥ v ⬝ᵥ A *ᵥ V *ᵥ v
        = (v ᵥ* Vᵀ) ⬝ᵥ A *ᵥ (V *ᵥ v) := by rw [Matrix.vecMul_transpose]
      _ = v ⬝ᵥ Vᵀ *ᵥ (A *ᵥ (V *ᵥ v)) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = v ⬝ᵥ (Vᵀ * A * V) *ᵥ v := by
          rw [Matrix.mul_assoc Vᵀ A V, ← Matrix.mulVec_mulVec v Vᵀ (A * V),
            ← Matrix.mulVec_mulVec v A V]
  exact heq.sigPos_eq
private lemma sigPos_diagonal_eq_card_pos {μ : Fin d → ℝ} (hμ : ∀ i, μ i ≠ 0) :
    sigPos (Matrix.toQuadraticForm' (diagonal μ)) =
      (Finset.univ.filter fun i : Fin d ↦ 0 < μ i).card := by
  classical
  let sPos : Finset (Fin d) := Finset.univ.filter fun i ↦ 0 < μ i
  let sNeg : Finset (Fin d) := Finset.univ.filter fun i ↦ ¬ (0 < μ i)
  have hsNeg : sNeg = sPosᶜ := by
    ext i; simp [sPos, sNeg]
  have hcard_add : sPos.card + sNeg.card = d := by
    rw [hsNeg, Finset.card_add_card_compl sPos, Fintype.card_fin]
  let WPos : Submodule ℝ (Fin d → ℝ) :=
    { carrier := {v | ∀ i, ¬ (0 < μ i) → v i = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun ha hb i hi ↦ by simp [ha i hi, hb i hi]
      smul_mem' := fun c _ ha i hi ↦ by simp [ha i hi] }
  let WNeg : Submodule ℝ (Fin d → ℝ) :=
    { carrier := {v | ∀ i, 0 < μ i → v i = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun ha hb i hi ↦ by simp [ha i hi, hb i hi]
      smul_mem' := fun c _ ha i hi ↦ by simp [ha i hi] }
  let ePos : WPos ≃ₗ[ℝ] ({i : Fin d // i ∈ sPos} → ℝ) :=
    { toFun := fun v i ↦ v.1 i.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun f ↦
        ⟨fun i ↦ if hi : 0 < μ i then f ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩ else 0,
          fun i hi ↦ dite_eq_right hi⟩
      left_inv := fun v ↦ by
        ext i
        by_cases hi : 0 < μ i
        · simp [hi]
        · simp [hi, v.2 i hi]
      right_inv := fun f ↦ by
        ext ⟨i, hi⟩
        have hpos : 0 < μ i := (Finset.mem_filter.mp hi).2
        simp [hpos] }
  let eNeg : WNeg ≃ₗ[ℝ] ({i : Fin d // i ∈ sNeg} → ℝ) :=
    { toFun := fun v i ↦ v.1 i.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun f ↦
        ⟨fun i ↦ if hi : ¬ (0 < μ i) then
            f ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩ else 0,
          fun i hi ↦ dite_eq_right (not_not.mpr hi)⟩
      left_inv := fun v ↦ by
        ext i
        by_cases hi : 0 < μ i
        · simp [hi, v.2 i hi]
        · simp [hi]
      right_inv := fun f ↦ by
        ext ⟨i, hi⟩
        have hneg : ¬ (0 < μ i) := (Finset.mem_filter.mp hi).2
        simp [hneg] }
  have hfin_pos : Module.finrank ℝ WPos = sPos.card := by
    rw [ePos.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  have hfin_neg : Module.finrank ℝ WNeg = sNeg.card := by
    rw [eNeg.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  have hpos_def : ((Matrix.toQuadraticForm' (diagonal μ)).restrict WPos).PosDef := by
    rintro ⟨v, hv⟩ hv0
    have hvne : v ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
    rw [QuadraticMap.restrict_apply, Matrix.toQuadraticForm'_apply]
    have hdot : v ⬝ᵥ (diagonal μ *ᵥ v) = ∑ i : Fin d, μ i * (v i * v i) := by
      simp [dotProduct, mulVec_diagonal, mul_left_comm]
    rw [hdot]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hvne
    have hi₀_pos : 0 < μ i₀ := by
      by_contra hnot
      exact hi₀ (hv i₀ hnot)
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · by_cases hi : 0 < μ i
      · exact mul_nonneg hi.le (mul_self_nonneg _)
      · simp [hv i hi]
    · exact mul_pos hi₀_pos (mul_self_pos.mpr hi₀)
  have hle1 : sPos.card ≤ sigPos (Matrix.toQuadraticForm' (diagonal μ)) := by
    rw [← hfin_pos]
    exact _root_.le_sigPos_of_posDef (Matrix.toQuadraticForm' (diagonal μ)) hpos_def
  have hnonpos : ∀ v ∈ WNeg, Matrix.toQuadraticForm' (diagonal μ) v ≤ 0 := by
    intro v hv
    rw [Matrix.toQuadraticForm'_apply]
    have hdot : v ⬝ᵥ (diagonal μ *ᵥ v) = ∑ i : Fin d, μ i * (v i * v i) := by
      simp [dotProduct, mulVec_diagonal, mul_left_comm]
    rw [hdot]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    by_cases hi : 0 < μ i
    · simp [hv i hi]
    · have hneg : μ i < 0 := lt_of_le_of_ne (not_lt.mp hi) (hμ i)
      exact mul_nonpos_of_nonpos_of_nonneg hneg.le (mul_self_nonneg _)
  have hle2 : sigPos (Matrix.toQuadraticForm' (diagonal μ)) + sNeg.card ≤ d := by
    have h := QuadraticForm.sigPos_add_finrank_le_of_nonpos hnonpos
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hfin_neg] at h
    exact h
  change sigPos (Matrix.toQuadraticForm' (diagonal μ)) = sPos.card
  omega
/-- Simultaneous congruence diagonalization (`\cite[Theorem~9, p.~314]{Gant-1:98}`): for
$S \in \mathcal{S}^d_m$ and $\Sigma > 0$, there exists an invertible $d \times d$ matrix $V$ and
$\lambda : \mathrm{Fin}\, d \to \mathbb{R}$ such that $V^T S V = \mathrm{diag}(\lambda)$,
$V^T \Sigma^{-1} V = I$, $\lambda_i > 0$ for $i < m$, and $\lambda_i < 0$ for $i \ge m$. -/
private theorem exists_congr_diagonal_of_isPseudoEuclidean_posDef
    {S Sigma : Matrix (Fin d) (Fin d) ℝ}
    {m : ℕ} (hS : IsPseudoEuclideanMatrix S m) (hSigma : Sigma.PosDef) :
    ∃ (V : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → ℝ),
      IsUnit V.det ∧ Vᵀ * S * V = diagonal lam ∧ Vᵀ * Sigma⁻¹ * V = 1 ∧
      (∀ i : Fin d, i.val < m → 0 < lam i) ∧ (∀ i : Fin d, m ≤ i.val → lam i < 0) := by
  classical
  have hSigma_nonneg : 0 ≤ Sigma := hSigma.posSemidef.nonneg
  let Ssqrt : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt Sigma
  have hsqrt_psd : Ssqrt.PosSemidef := (CFC.sqrt_nonneg Sigma).posSemidef
  have hsqrt_symm : Ssqrt.IsSymm := Matrix.isHermitian_iff_isSymm.mp hsqrt_psd.isHermitian
  have hsqrt_sq : Ssqrt * Ssqrt = Sigma := by
    simpa [Ssqrt, sq] using CFC.sq_sqrt Sigma
  have hSigma_det : IsUnit Sigma.det := IsUnit.mk0 _ hSigma.det_pos.ne'
  have hsqrt_det : IsUnit Ssqrt.det := by
    have hmul : Ssqrt.det * Ssqrt.det = Sigma.det := by rw [← Matrix.det_mul, hsqrt_sq]
    have hne : Ssqrt.det ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hmul
      exact hSigma_det.ne_zero hmul.symm
    exact IsUnit.mk0 _ hne
  let M : Matrix (Fin d) (Fin d) ℝ := Ssqrt * S * Ssqrt
  have hM_symm : M.IsSymm := by
    dsimp [M]
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hsqrt_symm.eq, hS.isSymm.eq,
      Matrix.mul_assoc]
  have hM_herm : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM_symm
  have hM_det : IsUnit M.det := by
    dsimp [M]
    rw [Matrix.det_mul, Matrix.det_mul]
    exact (hsqrt_det.mul hS.isUnit_det).mul hsqrt_det
  have hM_sig : sigPos (Matrix.toQuadraticForm' M) = m := by
    have hM_eq : M = Ssqrtᵀ * S * Ssqrt := by rw [hsqrt_symm.eq]
    rw [hM_eq, sigPos_congr_of_isUnit_det hsqrt_det, hS.sigPos_eq]
  let Q₀ : Matrix (Fin d) (Fin d) ℝ := (hM_herm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  let μ : Fin d → ℝ := hM_herm.eigenvalues
  have hQ₀_orth1 : Q₀ᵀ * Q₀ = 1 := by
    simpa [Q₀, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hM_herm.eigenvectorUnitary
  have hQ₀_orth2 : Q₀ * Q₀ᵀ = 1 := by
    simpa [Q₀, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hM_herm.eigenvectorUnitary
  have hspec : M = Q₀ * diagonal μ * Q₀ᵀ := by
    simpa [Q₀, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hM_herm.spectral_theorem
  have hQ₀_det : IsUnit Q₀.det := by
    have h1 : Q₀.det * Q₀.det = 1 := by
      calc Q₀.det * Q₀.det = Q₀ᵀ.det * Q₀.det := by rw [Matrix.det_transpose]
        _ = (Q₀ᵀ * Q₀).det := (Matrix.det_mul Q₀ᵀ Q₀).symm
        _ = 1 := by rw [hQ₀_orth1, Matrix.det_one]
    exact ⟨⟨Q₀.det, Q₀.det, h1, h1⟩, rfl⟩
  have hμ_ne : ∀ i, μ i ≠ 0 := by
    have hprod : M.det = ∏ i, μ i := by simpa [μ] using hM_herm.det_eq_prod_eigenvalues
    have hne := hM_det.ne_zero
    rw [hprod] at hne
    exact fun i ↦ Finset.prod_ne_zero_iff.mp hne i (Finset.mem_univ i)
  have hcard_pos : (Finset.univ.filter fun i : Fin d ↦ 0 < μ i).card = m := by
    rw [← sigPos_diagonal_eq_card_pos hμ_ne,
      ← sigPos_congr_of_isUnit_det (V := Q₀ᵀ) (by simpa using hQ₀_det),
      transpose_transpose, ← hspec, hM_sig]
  let sPos : Finset (Fin d) := Finset.univ.filter fun i ↦ 0 < μ i
  have hcard_neg : sPosᶜ.card = d - m := by
    rw [Finset.card_compl, Fintype.card_fin, hcard_pos]
  let ePos : {i : Fin d // i ∈ sPos} ≃ Fin m :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hcard_pos)
  let eNeg : {i : Fin d // ¬ (i ∈ sPos)} ≃ Fin (d - m) :=
    Fintype.equivFinOfCardEq (by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hcard_pos])
  let τ : Fin d ≃ Fin d :=
    (Equiv.sumCompl (· ∈ sPos)).symm.trans
      ((ePos.sumCongr eNeg).trans (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hS.le_dim))))
  let Pperm : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ if τ i = j then (1 : ℝ) else 0
  have hPperm_orth1 : Ppermᵀ * Pperm = 1 := by
    ext i j
    simp only [Pperm, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (τ.symm i)]
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · intro k _ hk
      have hne : τ k ≠ i := fun h ↦ hk ((Equiv.symm_apply_eq τ).mpr h.symm).symm
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hPperm_orth2 : Pperm * Ppermᵀ = 1 := by
    ext i j
    simp only [Pperm, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (τ i)]
    · by_cases hij : i = j
      · subst hij; simp
      · have hne : τ j ≠ τ i := fun h ↦ hij (τ.injective h).symm
        simp [hij, hne]
    · intro k _ hk
      simp [Ne.symm hk]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hPperm_det : IsUnit Pperm.det := by
    have h1 : Pperm.det * Pperm.det = 1 := by
      calc Pperm.det * Pperm.det = Ppermᵀ.det * Pperm.det := by rw [Matrix.det_transpose]
        _ = (Ppermᵀ * Pperm).det := (Matrix.det_mul Ppermᵀ Pperm).symm
        _ = 1 := by rw [hPperm_orth1, Matrix.det_one]
    exact ⟨⟨Pperm.det, Pperm.det, h1, h1⟩, rfl⟩
  let lam : Fin d → ℝ := μ ∘ τ.symm
  have hPperm_diag : Ppermᵀ * diagonal μ * Pperm = diagonal lam := by
    ext i j
    simp only [Pperm, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.diagonal_apply, lam, Function.comp_apply]
    rw [Finset.sum_eq_single (τ.symm i)]
    · rw [Finset.sum_eq_single (τ.symm i)]
      · simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul]
        by_cases hij : i = j <;> simp [hij]
      · intro b _ hb
        simp [hb]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro a _ ha
      have ha' : τ a ≠ i := fun h ↦ ha ((Equiv.symm_apply_eq τ).mpr h.symm).symm
      simp [ha']
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  let U : Matrix (Fin d) (Fin d) ℝ := Ppermᵀ * Q₀ᵀ
  have hU_orth1 : Uᵀ * U = 1 := by
    calc Uᵀ * U = (Q₀ * Pperm) * (Ppermᵀ * Q₀ᵀ) := by simp [U, Matrix.transpose_mul]
      _ = Q₀ * (Pperm * Ppermᵀ) * Q₀ᵀ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hPperm_orth2, Matrix.mul_one, hQ₀_orth2]
  have hU_orth2 : U * Uᵀ = 1 := by
    calc U * Uᵀ = (Ppermᵀ * Q₀ᵀ) * (Q₀ * Pperm) := by simp [U, Matrix.transpose_mul]
      _ = Ppermᵀ * (Q₀ᵀ * Q₀) * Pperm := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hQ₀_orth1, Matrix.mul_one, hPperm_orth1]
  have hU_det : IsUnit U.det := by
    dsimp [U]
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_transpose]
    exact hPperm_det.mul hQ₀_det
  let V : Matrix (Fin d) (Fin d) ℝ := Ssqrt * Uᵀ
  have hV_det : IsUnit V.det := by
    dsimp [V]
    rw [Matrix.det_mul, Matrix.det_transpose]
    exact hsqrt_det.mul hU_det
  have hVSV : Vᵀ * S * V = diagonal lam := by
    calc Vᵀ * S * V
        = U * (Ssqrt * S * Ssqrt) * Uᵀ := by
            simp [V, Matrix.transpose_mul, hsqrt_symm.eq, Matrix.mul_assoc]
      _ = (Ppermᵀ * Q₀ᵀ) * (Q₀ * diagonal μ * Q₀ᵀ) * (Q₀ * Pperm) := by
            simp [U, M, hspec, Matrix.transpose_mul]
      _ = Ppermᵀ * ((Q₀ᵀ * Q₀) * diagonal μ * (Q₀ᵀ * Q₀)) * Pperm := by
            simp only [Matrix.mul_assoc]
      _ = diagonal lam := by
            rw [hQ₀_orth1, Matrix.one_mul, Matrix.mul_one, hPperm_diag]
  have hVVT : V * Vᵀ = Sigma := by
    calc V * Vᵀ = Ssqrt * (Uᵀ * U) * Ssqrt := by
          simp [V, Matrix.transpose_mul, hsqrt_symm.eq, Matrix.mul_assoc]
      _ = Sigma := by rw [hU_orth1, Matrix.mul_one, hsqrt_sq]
  have hVSigmaV : Vᵀ * Sigma⁻¹ * V = 1 := by
    have hmul : V * (Vᵀ * Sigma⁻¹ * V) = V * 1 := by
      calc V * (Vᵀ * Sigma⁻¹ * V) = (V * Vᵀ) * Sigma⁻¹ * V := by simp only [Matrix.mul_assoc]
        _ = Sigma * Sigma⁻¹ * V := by rw [hVVT]
        _ = V * 1 := by rw [Matrix.mul_nonsing_inv Sigma hSigma_det, Matrix.one_mul, Matrix.mul_one]
    have hV_unit : IsUnit V := (Matrix.isUnit_iff_isUnit_det V).mpr hV_det
    exact hV_unit.mul_left_cancel hmul
  have hτ_iff : ∀ i : Fin d, i.val < m ↔ τ.symm i ∈ sPos := by
    intro i
    have hi_eq : i = τ (τ.symm i) := (τ.apply_symm_apply i).symm
    rcases hcase : (Equiv.sumCompl (· ∈ sPos)).symm (τ.symm i) with a | b
    · have ha : τ.symm i = a.1 := by
        have := congrArg (Equiv.sumCompl (· ∈ sPos)) hcase
        simpa using this
      have hi_val : i.val = (ePos a).val := by
        rw [hi_eq, ha]
        simp [τ]
      refine ⟨fun _ ↦ ha ▸ a.2, fun _ ↦ ?_⟩
      rw [hi_val]
      exact (ePos a).2
    · have hb : τ.symm i = b.1 := by
        have := congrArg (Equiv.sumCompl (· ∈ sPos)) hcase
        simpa using this
      have hi_val : i.val = m + (eNeg b).val := by
        rw [hi_eq, hb]
        simp [τ]
      have hnot_sPos : τ.symm i ∉ sPos := by
        rw [hb]
        exact b.2
      refine ⟨fun hlt ↦ absurd hlt (by omega), fun hmem ↦ absurd hmem hnot_sPos⟩
  refine ⟨V, lam, hV_det, hVSV, hVSigmaV, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · exact (Finset.mem_filter.mp ((hτ_iff i).mp hi)).2
  · have hnot : τ.symm i ∉ sPos := fun hmem ↦ absurd ((hτ_iff i).mpr hmem) (not_lt.mpr hi)
    have hnot_pos : ¬ (0 < μ (τ.symm i)) := fun hpos ↦
      hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩)
    exact lt_of_le_of_ne (not_lt.mp hnot_pos) (hμ_ne (τ.symm i))
/-- Entrywise uniqueness of the reduced diagonal decomposition
$I = A + B$, $A \Lambda A \ge 0$, $B \Lambda B \le 0$, $A \Lambda B = 0$. -/
private lemma eq_diagonal_indicators_of_reduced_riccati {m : ℕ} {lam : Fin d → ℝ}
    (hlam_pos : ∀ i : Fin d, i.val < m → 0 < lam i)
    (hlam_neg : ∀ i : Fin d, m ≤ i.val → lam i < 0)
    {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hsum : (1 : Matrix (Fin d) (Fin d) ℝ) = A + B)
    (hALA : (A * diagonal lam * A).PosSemidef)
    (hBLB : (-(B * diagonal lam * B)).PosSemidef)
    (hALB : A * diagonal lam * B = 0) :
    A = diagonal (fun i : Fin d ↦ if i.val < m then (1 : ℝ) else 0) ∧
      B = diagonal (fun i : Fin d ↦ if m ≤ i.val then (1 : ℝ) else 0) := by
  have hA_symm : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  have hB_symm : B.IsSymm := Matrix.isHermitian_iff_isSymm.mp hB.isHermitian
  have hB_eq : B = 1 - A := eq_sub_of_add_eq' hsum.symm
  have hA_eq : A = 1 - B := eq_sub_of_add_eq hsum.symm
  have hLA_eq : diagonal lam * A = A * diagonal lam * A := by
    have h1 : A * diagonal lam = A * diagonal lam * A := by
      have h0 : A * diagonal lam * (1 - A) = 0 := by rwa [← hB_eq]
      rw [Matrix.mul_sub, Matrix.mul_one] at h0
      exact sub_eq_zero.mp h0
    have h1t := congrArg Matrix.transpose h1
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, diagonal_transpose,
      hA_symm.eq, ← Matrix.mul_assoc] at h1t
    exact h1t
  have hLB_eq : diagonal lam * B = B * diagonal lam * B := by
    have h0 : (1 - B) * diagonal lam * B = 0 := by rwa [← hA_eq]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul] at h0
    exact sub_eq_zero.mp h0
  have hLA_psd : (diagonal lam * A).PosSemidef := by rwa [hLA_eq]
  have hLB_nsd : (-(diagonal lam * B)).PosSemidef := by rwa [hLB_eq]
  have hA_zero_of_ge : ∀ k l : Fin d, m ≤ k.val → A k l = 0 := by
    intro k l hk
    have hdiag_nonneg : 0 ≤ (diagonal lam * A) k k := hLA_psd.diag_nonneg
    simp only [diagonal_mul] at hdiag_nonneg
    have hAkk_nonneg : 0 ≤ A k k := hA.diag_nonneg
    have hlamk_neg : lam k < 0 := hlam_neg k hk
    have hAkk_zero : A k k = 0 := by nlinarith
    have hdot : star (Pi.single k (1 : ℝ)) ⬝ᵥ (A *ᵥ Pi.single k 1) = 0 := by
      simp [Matrix.mulVec_single, hAkk_zero]
    have hcol : A *ᵥ Pi.single k 1 = 0 := hA.dotProduct_mulVec_zero_iff.mp hdot
    have hlk : A l k = 0 := by
      have := congrFun hcol l
      simpa [Matrix.mulVec_single] using this
    have hAt : Aᵀ = A := hA_symm.eq
    rw [← hAt, Matrix.transpose_apply, hlk]
  have hB_zero_of_lt : ∀ k l : Fin d, k.val < m → B k l = 0 := by
    intro k l hk
    have hdiag_nonneg : 0 ≤ (-(diagonal lam * B)) k k := hLB_nsd.diag_nonneg
    simp only [Matrix.neg_apply, diagonal_mul] at hdiag_nonneg
    have hBkk_nonneg : 0 ≤ B k k := hB.diag_nonneg
    have hlamk_pos : 0 < lam k := hlam_pos k hk
    have hBkk_zero : B k k = 0 := by nlinarith
    have hdot : star (Pi.single k (1 : ℝ)) ⬝ᵥ (B *ᵥ Pi.single k 1) = 0 := by
      simp [Matrix.mulVec_single, hBkk_zero]
    have hcol : B *ᵥ Pi.single k 1 = 0 := hB.dotProduct_mulVec_zero_iff.mp hdot
    have hlk : B l k = 0 := by
      have := congrFun hcol l
      simpa [Matrix.mulVec_single] using this
    have hBt : Bᵀ = B := hB_symm.eq
    rw [← hBt, Matrix.transpose_apply, hlk]
  have hA_final : A = diagonal (fun i : Fin d ↦ if i.val < m then (1 : ℝ) else 0) := by
    ext i j
    by_cases hi : i.val < m
    · have hBij : B i j = 0 := hB_zero_of_lt i j hi
      have h1ij := congrFun (congrFun hsum i) j
      simp only [Matrix.add_apply, hBij, add_zero, Matrix.one_apply] at h1ij
      simp [diagonal_apply, hi, h1ij.symm]
    · have hAij : A i j = 0 := hA_zero_of_ge i j (not_lt.mp hi)
      simp [diagonal_apply, hi, hAij]
  refine ⟨hA_final, ?_⟩
  rw [hB_eq, hA_final]
  ext i j
  by_cases hi : i.val < m
  · have hnot : ¬ (m ≤ i.val) := not_le.mpr hi
    simp [Matrix.sub_apply, Matrix.one_apply, diagonal_apply, hi, hnot]
  · have hge : m ≤ i.val := not_lt.mp hi
    simp [Matrix.sub_apply, Matrix.one_apply, diagonal_apply, hi, hge]
/-- Explicit witness construction and properties for Theorem 6 from `(V, lam)`. -/
private theorem riccati_witness_of_congr_diagonal {m : ℕ} {S Sigma : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsPseudoEuclideanMatrix S m) (hSigma : Sigma.PosDef)
    {V : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (hV_det : IsUnit V.det) (hVSV : Vᵀ * S * V = diagonal lam)
    (hVSigmaV : Vᵀ * Sigma⁻¹ * V = 1)
    (hlam_pos : ∀ i : Fin d, i.val < m → 0 < lam i)
    (hlam_neg : ∀ i : Fin d, m ≤ i.val → lam i < 0) :
    let Q₀ := V * diagonal (fun i : Fin d ↦ if i.val < m then (1 : ℝ) else 0) * Vᵀ
    let R₀ := V * diagonal (fun i : Fin d ↦ if m ≤ i.val then (1 : ℝ) else 0) * Vᵀ
    (Q₀.PosSemidef ∧ R₀.PosSemidef ∧ Sigma = Q₀ + R₀ ∧
      (Q₀ * S * Q₀).PosSemidef ∧ (-(R₀ * S * R₀)).PosSemidef ∧ Q₀ * S * R₀ = 0) ∧
    (Q₀.rank = m ∧ R₀.rank = d - m ∧ (Q₀ * S * Q₀ - R₀ * S * R₀).PosDef ∧
      Q₀ * Sigma⁻¹ * Q₀ = Q₀ ∧ R₀ * Sigma⁻¹ * R₀ = R₀ ∧ Q₀ * Sigma⁻¹ * R₀ = 0) := by
  intro Q₀ R₀
  have hSigma_det : IsUnit Sigma.det := IsUnit.mk0 _ hSigma.det_pos.ne'
  have hSigmainv_det : IsUnit Sigma⁻¹.det := by
    rw [Matrix.det_nonsing_inv]
    exact hSigma_det.ringInverse
  have hVT_det : IsUnit Vᵀ.det := by simpa using hV_det
  have hV_unit : IsUnit V := (Matrix.isUnit_iff_isUnit_det V).mpr hV_det
  have hVVT : V * Vᵀ = Sigma := by
    have h1 : (V * Vᵀ) * (Sigma⁻¹ * V) = Sigma * (Sigma⁻¹ * V) := by
      calc (V * Vᵀ) * (Sigma⁻¹ * V) = V * (Vᵀ * Sigma⁻¹ * V) := by simp only [Matrix.mul_assoc]
        _ = V := by rw [hVSigmaV, Matrix.mul_one]
        _ = (Sigma * Sigma⁻¹) * V := by rw [Matrix.mul_nonsing_inv Sigma hSigma_det, Matrix.one_mul]
        _ = Sigma * (Sigma⁻¹ * V) := Matrix.mul_assoc _ _ _
    have hSV_unit : IsUnit (Sigma⁻¹ * V) :=
      ((Matrix.isUnit_iff_isUnit_det Sigma⁻¹).mpr hSigmainv_det).mul hV_unit
    exact hSV_unit.mul_right_cancel h1
  let a : Fin d → ℝ := fun i ↦ if i.val < m then 1 else 0
  let b : Fin d → ℝ := fun i ↦ if m ≤ i.val then 1 else 0
  let A₀ : Matrix (Fin d) (Fin d) ℝ := diagonal a
  let B₀ : Matrix (Fin d) (Fin d) ℝ := diagonal b
  have hA₀_psd : A₀.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by
    dsimp [a]; split_ifs <;> norm_num
  have hB₀_psd : B₀.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by
    dsimp [b]; split_ifs <;> norm_num
  have hAB₀_sum : (1 : Matrix (Fin d) (Fin d) ℝ) = A₀ + B₀ := by
    ext i j
    by_cases hi : i.val < m
    · have hnot : ¬ (m ≤ i.val) := not_le.mpr hi
      simp [A₀, B₀, a, b, Matrix.one_apply, diagonal_apply, hi, hnot]
    · have hge : m ≤ i.val := not_lt.mp hi
      simp [A₀, B₀, a, b, Matrix.one_apply, diagonal_apply, hi, hge]
  have hA₀LA₀ : (A₀ * diagonal lam * A₀).PosSemidef := by
    have heq : A₀ * diagonal lam * A₀ =
        diagonal (fun i : Fin d ↦ if i.val < m then lam i else 0) := by
      ext i j; simp only [A₀, a, diagonal_mul_diagonal, diagonal_apply]; split_ifs <;> simp_all
    rw [heq]
    exact Matrix.PosSemidef.diagonal fun i ↦ by
      split_ifs with hi
      · exact (hlam_pos i hi).le
      · exact le_rfl
  have hB₀LB₀ : (-(B₀ * diagonal lam * B₀)).PosSemidef := by
    have heq : -(B₀ * diagonal lam * B₀) =
        diagonal (fun i : Fin d ↦ if m ≤ i.val then -lam i else 0) := by
      ext i j
      simp only [B₀, b, Matrix.neg_apply, diagonal_mul_diagonal, diagonal_apply]
      split_ifs <;> simp_all
    rw [heq]
    exact Matrix.PosSemidef.diagonal fun i ↦ by
      simp only [Pi.zero_apply]
      split_ifs with hi
      · linarith [hlam_neg i hi]
      · exact le_rfl
  have hA₀LB₀ : A₀ * diagonal lam * B₀ = 0 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hi : i.val < m
      · have hnot : ¬ (m ≤ i.val) := not_le.mpr hi
        simp [A₀, B₀, a, b, hi, hnot]
      · have hge : m ≤ i.val := not_lt.mp hi
        simp [A₀, B₀, a, b, hi, hge]
    · simp [A₀, B₀, hij]
  have hQ₀_eq : Q₀ = V * A₀ * Vᵀ := rfl
  have hR₀_eq : R₀ = V * B₀ * Vᵀ := rfl
  have hQ₀_psd : Q₀.PosSemidef := by simpa [hQ₀_eq] using hA₀_psd.mul_mul_conjTranspose_same V
  have hR₀_psd : R₀.PosSemidef := by simpa [hR₀_eq] using hB₀_psd.mul_mul_conjTranspose_same V
  have hsum₀ : Sigma = Q₀ + R₀ := by
    calc Sigma = V * (A₀ + B₀) * Vᵀ := by rw [← hAB₀_sum, Matrix.mul_one, hVVT]
      _ = Q₀ + R₀ := by simp [hQ₀_eq, hR₀_eq, Matrix.mul_add, Matrix.add_mul]
  have hQ₀SQ₀ : (Q₀ * S * Q₀).PosSemidef := by
    have heq : Q₀ * S * Q₀ = V * (A₀ * diagonal lam * A₀) * Vᵀ := by
      calc Q₀ * S * Q₀ = V * (A₀ * (Vᵀ * S * V) * A₀) * Vᵀ := by
            simp only [hQ₀_eq, Matrix.mul_assoc]
        _ = V * (A₀ * diagonal lam * A₀) * Vᵀ := by rw [hVSV]
    rw [heq]
    simpa using hA₀LA₀.mul_mul_conjTranspose_same V
  have hR₀SR₀ : (-(R₀ * S * R₀)).PosSemidef := by
    have heq : -(R₀ * S * R₀) = V * (-(B₀ * diagonal lam * B₀)) * Vᵀ := by
      calc -(R₀ * S * R₀) = -(V * (B₀ * (Vᵀ * S * V) * B₀) * Vᵀ) := by
            simp only [hR₀_eq, Matrix.mul_assoc]
        _ = V * (-(B₀ * diagonal lam * B₀)) * Vᵀ := by
            rw [hVSV]; simp
    rw [heq]
    simpa using hB₀LB₀.mul_mul_conjTranspose_same V
  have hQ₀SR₀ : Q₀ * S * R₀ = 0 := by
    calc Q₀ * S * R₀ = V * (A₀ * (Vᵀ * S * V) * B₀) * Vᵀ := by
          simp only [hQ₀_eq, hR₀_eq, Matrix.mul_assoc]
      _ = 0 := by rw [hVSV, hA₀LB₀, Matrix.mul_zero, Matrix.zero_mul]
  have hcard_lt : Fintype.card {i : Fin d // i.val < m} = m := by
    let e : Fin m ≃ {i : Fin d // i.val < m} :=
      { toFun := fun k ↦ ⟨Fin.castLE hS.le_dim k, k.2⟩
        invFun := fun i ↦ ⟨i.1.val, i.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Fintype.card_congr e, Fintype.card_fin]
  have hrankQ : Q₀.rank = m := by
    rw [hQ₀_eq]
    dsimp [A₀]
    rw [Matrix.rank_mul_eq_left_of_isUnit_det Vᵀ (V * diagonal a) hVT_det,
      Matrix.rank_mul_eq_right_of_isUnit_det V (diagonal a) hV_det, Matrix.rank_diagonal]
    have heq : {i : Fin d // a i ≠ 0} ≃ {i : Fin d // i.val < m} :=
      Equiv.subtypeEquivRight fun i ↦ by
        dsimp [a]
        by_cases hi : i.val < m <;> simp [hi]
    rw [Fintype.card_congr heq, hcard_lt]
  have hrankR : R₀.rank = d - m := by
    rw [hR₀_eq]
    dsimp [B₀]
    rw [Matrix.rank_mul_eq_left_of_isUnit_det Vᵀ (V * diagonal b) hVT_det,
      Matrix.rank_mul_eq_right_of_isUnit_det V (diagonal b) hV_det, Matrix.rank_diagonal]
    have heq : {i : Fin d // b i ≠ 0} ≃ {i : Fin d // ¬ (i.val < m)} :=
      Equiv.subtypeEquivRight fun i ↦ by
        dsimp [b]
        by_cases hi : i.val < m
        · have hnot : ¬ (m ≤ i.val) := not_le.mpr hi
          simp [hi, hnot]
        · have hge : m ≤ i.val := not_lt.mp hi
          simp [hi, hge]
    rw [Fintype.card_congr heq, Fintype.card_subtype_compl, Fintype.card_fin, hcard_lt]
  have hposdef : (Q₀ * S * Q₀ - R₀ * S * R₀).PosDef := by
    have heq : Q₀ * S * Q₀ - R₀ * S * R₀ =
        V * diagonal (fun i : Fin d ↦ if i.val < m then lam i else -lam i) * Vᵀ := by
      have h1 : Q₀ * S * Q₀ - R₀ * S * R₀ =
          V * (A₀ * diagonal lam * A₀ - B₀ * diagonal lam * B₀) * Vᵀ := by
        calc Q₀ * S * Q₀ - R₀ * S * R₀
            = V * (A₀ * (Vᵀ * S * V) * A₀) * Vᵀ - V * (B₀ * (Vᵀ * S * V) * B₀) * Vᵀ := by
                simp only [hQ₀_eq, hR₀_eq, Matrix.mul_assoc]
          _ = V * (A₀ * diagonal lam * A₀ - B₀ * diagonal lam * B₀) * Vᵀ := by
                rw [hVSV]; simp [Matrix.mul_sub, Matrix.sub_mul]
      rw [h1]
      congr 2
      ext i j
      by_cases hij : i = j
      · subst hij
        by_cases hi : i.val < m
        · have hnot : ¬ (m ≤ i.val) := not_le.mpr hi
          simp [A₀, B₀, a, b, hi, hnot]
        · have hge : m ≤ i.val := not_lt.mp hi
          simp [A₀, B₀, a, b, hi, hge]
      · simp [A₀, B₀, hij]
    rw [heq]
    have hdiag_pd : (diagonal (fun i : Fin d ↦ if i.val < m then lam i else -lam i)).PosDef :=
      Matrix.PosDef.diagonal fun i ↦ by
        split_ifs with hi
        · exact hlam_pos i hi
        · linarith [hlam_neg i (not_lt.mp hi)]
    simpa [Matrix.star_eq_conjTranspose] using
      (Matrix.IsUnit.posDef_star_right_conjugate_iff hV_unit).mpr hdiag_pd
  have hA₀_idem : A₀ * A₀ = A₀ := by
    ext i j; simp only [A₀, a, diagonal_mul_diagonal, diagonal_apply]; split_ifs <;> ring
  have hB₀_idem : B₀ * B₀ = B₀ := by
    ext i j; simp only [B₀, b, diagonal_mul_diagonal, diagonal_apply]; split_ifs <;> ring
  have hAB₀_zero : A₀ * B₀ = 0 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hi : i.val < m
      · have hnot : ¬ (m ≤ i.val) := not_le.mpr hi
        simp [A₀, B₀, a, b, hi, hnot]
      · have hge : m ≤ i.val := not_lt.mp hi
        simp [A₀, B₀, a, b, hi, hge]
    · simp [A₀, B₀, hij]
  refine ⟨⟨hQ₀_psd, hR₀_psd, hsum₀, hQ₀SQ₀, hR₀SR₀, hQ₀SR₀⟩,
    hrankQ, hrankR, hposdef, ?_, ?_, ?_⟩
  · calc Q₀ * Sigma⁻¹ * Q₀ = V * (A₀ * (Vᵀ * Sigma⁻¹ * V) * A₀) * Vᵀ := by
          simp only [hQ₀_eq, Matrix.mul_assoc]
      _ = Q₀ := by rw [hVSigmaV, Matrix.mul_one, hA₀_idem]
  · calc R₀ * Sigma⁻¹ * R₀ = V * (B₀ * (Vᵀ * Sigma⁻¹ * V) * B₀) * Vᵀ := by
          simp only [hR₀_eq, Matrix.mul_assoc]
      _ = R₀ := by rw [hVSigmaV, Matrix.mul_one, hB₀_idem]
  · calc Q₀ * Sigma⁻¹ * R₀ = V * (A₀ * (Vᵀ * Sigma⁻¹ * V) * B₀) * Vᵀ := by
          simp only [hQ₀_eq, hR₀_eq, Matrix.mul_assoc]
      _ = 0 := by rw [hVSigmaV, Matrix.mul_one, hAB₀_zero, Matrix.mul_zero, Matrix.zero_mul]
/-- **Theorem 6 (`\label{th:6}`, existence and uniqueness)**: For $S \in \mathcal{S}^d_m$ and
symmetric positive definite $\Sigma$, there exist unique symmetric positive semidefinite matrices
$Q$ and $R$ such that $\Sigma = Q + R$, $Q S Q \ge 0$, $R S R \le 0$, and $Q S R = 0$. -/
theorem existsUnique_riccati_decomp {m : ℕ} {S Sigma : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsPseudoEuclideanMatrix S m) (hSigma : Sigma.PosDef) :
    ∃! p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ,
      p.1.PosSemidef ∧ p.2.PosSemidef ∧
      Sigma = p.1 + p.2 ∧ (p.1 * S * p.1).PosSemidef ∧
      (-(p.2 * S * p.2)).PosSemidef ∧ p.1 * S * p.2 = 0 := by
  obtain ⟨V, lam, hV_det, hVSV, hVSigmaV, hlam_pos, hlam_neg⟩ :=
    exists_congr_diagonal_of_isPseudoEuclidean_posDef hS hSigma
  obtain ⟨hsol₀, _⟩ :=
    riccati_witness_of_congr_diagonal hS hSigma hV_det hVSV hVSigmaV hlam_pos hlam_neg
  let Q₀ := V * diagonal (fun i : Fin d ↦ if i.val < m then (1 : ℝ) else 0) * Vᵀ
  let R₀ := V * diagonal (fun i : Fin d ↦ if m ≤ i.val then (1 : ℝ) else 0) * Vᵀ
  have hSigma_det : IsUnit Sigma.det := IsUnit.mk0 _ hSigma.det_pos.ne'
  have hSigmainv_det : IsUnit Sigma⁻¹.det := by
    rw [Matrix.det_nonsing_inv]
    exact hSigma_det.ringInverse
  have hVT_det : IsUnit Vᵀ.det := by simpa using hV_det
  have hV_unit : IsUnit V := (Matrix.isUnit_iff_isUnit_det V).mpr hV_det
  have hVVT : V * Vᵀ = Sigma := by
    have h1 : (V * Vᵀ) * (Sigma⁻¹ * V) = Sigma * (Sigma⁻¹ * V) := by
      calc (V * Vᵀ) * (Sigma⁻¹ * V) = V * (Vᵀ * Sigma⁻¹ * V) := by simp only [Matrix.mul_assoc]
        _ = V := by rw [hVSigmaV, Matrix.mul_one]
        _ = (Sigma * Sigma⁻¹) * V := by rw [Matrix.mul_nonsing_inv Sigma hSigma_det, Matrix.one_mul]
        _ = Sigma * (Sigma⁻¹ * V) := Matrix.mul_assoc _ _ _
    have hSV_unit : IsUnit (Sigma⁻¹ * V) :=
      ((Matrix.isUnit_iff_isUnit_det Sigma⁻¹).mpr hSigmainv_det).mul hV_unit
    exact hSV_unit.mul_right_cancel h1
  refine ⟨(Q₀, R₀), hsol₀, ?_⟩
  rintro ⟨Q, R⟩ ⟨hQ, hR, hsum, hQSQ, hRSR, hQSR⟩
  let A : Matrix (Fin d) (Fin d) ℝ := V⁻¹ * Q * Vᵀ⁻¹
  let B : Matrix (Fin d) (Fin d) ℝ := V⁻¹ * R * Vᵀ⁻¹
  have hQ_eq : Q = V * A * Vᵀ := by
    calc Q = (V * V⁻¹) * Q * (Vᵀ⁻¹ * Vᵀ) := by
          rw [Matrix.mul_nonsing_inv V hV_det, Matrix.nonsing_inv_mul Vᵀ hVT_det,
            Matrix.one_mul, Matrix.mul_one]
      _ = V * A * Vᵀ := by simp only [A, Matrix.mul_assoc]
  have hR_eq : R = V * B * Vᵀ := by
    calc R = (V * V⁻¹) * R * (Vᵀ⁻¹ * Vᵀ) := by
          rw [Matrix.mul_nonsing_inv V hV_det, Matrix.nonsing_inv_mul Vᵀ hVT_det,
            Matrix.one_mul, Matrix.mul_one]
      _ = V * B * Vᵀ := by simp only [B, Matrix.mul_assoc]
  have hA_psd : A.PosSemidef := by
    have h : A = V⁻¹ * Q * (V⁻¹)ᴴ := by simp [A, Matrix.transpose_nonsing_inv]
    rw [h]
    exact hQ.mul_mul_conjTranspose_same V⁻¹
  have hB_psd : B.PosSemidef := by
    have h : B = V⁻¹ * R * (V⁻¹)ᴴ := by simp [B, Matrix.transpose_nonsing_inv]
    rw [h]
    exact hR.mul_mul_conjTranspose_same V⁻¹
  have hAB_sum : (1 : Matrix (Fin d) (Fin d) ℝ) = A + B := by
    calc (1 : Matrix (Fin d) (Fin d) ℝ) = (V⁻¹ * V) * (Vᵀ * Vᵀ⁻¹) := by
            rw [Matrix.nonsing_inv_mul V hV_det, Matrix.mul_nonsing_inv Vᵀ hVT_det,
              Matrix.mul_one]
      _ = V⁻¹ * Sigma * Vᵀ⁻¹ := by rw [← hVVT]; simp only [Matrix.mul_assoc]
      _ = A + B := by rw [hsum]; simp [A, B, Matrix.mul_add, Matrix.add_mul]
  have hALA : (A * diagonal lam * A).PosSemidef := by
    have h1 : A * diagonal lam * A = V⁻¹ * (Q * S * Q) * Vᵀ⁻¹ := by
      calc A * diagonal lam * A
          = (V⁻¹ * Q * Vᵀ⁻¹) * (Vᵀ * S * V) * (V⁻¹ * Q * Vᵀ⁻¹) := by rw [← hVSV]
        _ = V⁻¹ * Q * (Vᵀ⁻¹ * Vᵀ) * S * (V * V⁻¹) * Q * Vᵀ⁻¹ := by simp only [Matrix.mul_assoc]
        _ = V⁻¹ * (Q * S * Q) * Vᵀ⁻¹ := by
              rw [Matrix.nonsing_inv_mul Vᵀ hVT_det, Matrix.mul_nonsing_inv V hV_det]
              simp only [Matrix.mul_one, Matrix.mul_assoc]
    have heq : A * diagonal lam * A = V⁻¹ * (Q * S * Q) * (V⁻¹)ᴴ := by
      simpa [Matrix.star_eq_conjTranspose, Matrix.transpose_nonsing_inv] using h1
    rw [heq]
    exact hQSQ.mul_mul_conjTranspose_same V⁻¹
  have hBLB : (-(B * diagonal lam * B)).PosSemidef := by
    have h1 : B * diagonal lam * B = V⁻¹ * (R * S * R) * Vᵀ⁻¹ := by
      calc B * diagonal lam * B
          = (V⁻¹ * R * Vᵀ⁻¹) * (Vᵀ * S * V) * (V⁻¹ * R * Vᵀ⁻¹) := by rw [← hVSV]
        _ = V⁻¹ * R * (Vᵀ⁻¹ * Vᵀ) * S * (V * V⁻¹) * R * Vᵀ⁻¹ := by simp only [Matrix.mul_assoc]
        _ = V⁻¹ * (R * S * R) * Vᵀ⁻¹ := by
              rw [Matrix.nonsing_inv_mul Vᵀ hVT_det, Matrix.mul_nonsing_inv V hV_det]
              simp only [Matrix.mul_one, Matrix.mul_assoc]
    have heq : -(B * diagonal lam * B) = V⁻¹ * (-(R * S * R)) * (V⁻¹)ᴴ := by
      rw [h1]
      simp [Matrix.transpose_nonsing_inv]
    rw [heq]
    exact hRSR.mul_mul_conjTranspose_same V⁻¹
  have hALB : A * diagonal lam * B = 0 := by
    calc A * diagonal lam * B
        = (V⁻¹ * Q * Vᵀ⁻¹) * (Vᵀ * S * V) * (V⁻¹ * R * Vᵀ⁻¹) := by rw [← hVSV]
      _ = V⁻¹ * Q * (Vᵀ⁻¹ * Vᵀ) * S * (V * V⁻¹) * R * Vᵀ⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 0 := by
            rw [Matrix.nonsing_inv_mul Vᵀ hVT_det, Matrix.mul_nonsing_inv V hV_det]
            simp only [Matrix.mul_one, Matrix.mul_assoc, hQSR, Matrix.mul_zero, Matrix.zero_mul]
  obtain ⟨hA_id, hB_id⟩ := eq_diagonal_indicators_of_reduced_riccati hlam_pos hlam_neg
    hA_psd hB_psd hAB_sum hALA hBLB hALB
  ext1 <;> dsimp only <;> simp [hQ_eq, hR_eq, hA_id, hB_id, Q₀, R₀]
/-- **Theorem 6 (`\label{th:6}`, structural properties)**: For the unique symmetric positive
semidefinite decomposition $\Sigma = Q + R$ with $Q S Q \ge 0$, $R S R \le 0$, and $Q S R = 0$,
we have $\mathrm{rank}\, Q = m$, $\mathrm{rank}\, R = d - m$, $Q S Q - R S R > 0$,
$Q \Sigma^{-1} Q = Q$, $R \Sigma^{-1} R = R$, and $Q \Sigma^{-1} R = 0$. -/
theorem riccati_decomp_properties {m : ℕ} {S Sigma Q R : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsPseudoEuclideanMatrix S m) (hSigma : Sigma.PosDef)
    (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (hsum : Sigma = Q + R) (hQSQ : (Q * S * Q).PosSemidef)
    (hRSR : (-(R * S * R)).PosSemidef) (hQSR : Q * S * R = 0) :
    Q.rank = m ∧ R.rank = d - m ∧ (Q * S * Q - R * S * R).PosDef ∧
    Q * Sigma⁻¹ * Q = Q ∧ R * Sigma⁻¹ * R = R ∧ Q * Sigma⁻¹ * R = 0 := by
  obtain ⟨V, lam, hV_det, hVSV, hVSigmaV, hlam_pos, hlam_neg⟩ :=
    exists_congr_diagonal_of_isPseudoEuclidean_posDef hS hSigma
  obtain ⟨hsol₀, hprops₀⟩ :=
    riccati_witness_of_congr_diagonal hS hSigma hV_det hVSV hVSigmaV hlam_pos hlam_neg
  obtain ⟨_, _, huniq⟩ := existsUnique_riccati_decomp hS hSigma
  have heq : (Q, R) = (_, _) :=
    (huniq (Q, R) ⟨hQ, hR, hsum, hQSQ, hRSR, hQSR⟩).trans (huniq (_, _) hsol₀).symm
  rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
  exact hprops₀

end Theorem6

/-! ### 2. Theorem 7 (`\label{th:7}`): Unique idempotent projection matrix -/

section Theorem7

variable {d : ℕ}

/-- Witness construction for Theorem 7 from a Riccati decomposition `(Q, R)`. -/
private theorem idempotent_proj_witness_of_riccati {m : ℕ} {S Sigma Q R : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsPseudoEuclideanMatrix S m) (hSigma : Sigma.PosDef)
    (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (hsum : Sigma = Q + R) (hQSQ : (Q * S * Q).PosSemidef)
    (hRSR : (-(R * S * R)).PosSemidef) (hQSR : Q * S * R = 0) :
    let P := Q * Sigma⁻¹
    (P * P = P ∧ (P * Sigma).IsSymm ∧ (S * P).IsSymm ∧
      (P * Sigma).PosSemidef ∧ ((1 - P) * Sigma).PosSemidef ∧
      (S * P).PosSemidef ∧ (-(S * (1 - P))).PosSemidef) ∧
    (P * Sigma = Q ∧ (1 - P) * Sigma = R ∧
      S * P - S * (1 - P) = S * (2 • P - 1) ∧ (S * (2 • P - 1)).PosDef) := by
  intro P
  obtain ⟨_, _, hQSQ_RSR_pd, hQSigmaQ, _, _⟩ :=
    riccati_decomp_properties hS hSigma hQ hR hsum hQSQ hRSR hQSR
  have hSigma_det : IsUnit Sigma.det := IsUnit.mk0 _ hSigma.det_pos.ne'
  have hSigma_symm : Sigma.IsSymm := Matrix.isHermitian_iff_isSymm.mp hSigma.isHermitian
  have hSigmainv_symm : Sigma⁻¹.IsSymm := hSigma_symm.inv
  have hQ_symm : Q.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ.isHermitian
  have hR_symm : R.IsSymm := Matrix.isHermitian_iff_isSymm.mp hR.isHermitian
  have hPSigma : P * Sigma = Q := by
    dsimp [P]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul Sigma hSigma_det, Matrix.mul_one]
  have hIPSigma : (1 - P) * Sigma = R := by
    rw [Matrix.sub_mul, Matrix.one_mul, hPSigma, hsum, add_sub_cancel_left]
  have hP_idem : P * P = P := by
    calc P * P = (Q * Sigma⁻¹ * Q) * Sigma⁻¹ := by simp only [P, Matrix.mul_assoc]
      _ = P := by rw [hQSigmaQ]
  have hPT : Pᵀ = Sigma⁻¹ * Q := by
    dsimp [P]
    rw [Matrix.transpose_mul, hSigmainv_symm.eq, hQ_symm.eq]
  have hIPT : (1 - P)ᵀ = Sigma⁻¹ * R := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, hPT]
    calc 1 - Sigma⁻¹ * Q = Sigma⁻¹ * Sigma - Sigma⁻¹ * Q := by
          rw [Matrix.nonsing_inv_mul Sigma hSigma_det]
      _ = Sigma⁻¹ * (Sigma - Q) := (Matrix.mul_sub _ _ _).symm
      _ = Sigma⁻¹ * R := by rw [hsum, add_sub_cancel_left]
  have hRSQ : R * S * Q = 0 := by
    have ht := congrArg Matrix.transpose hQSR
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_zero, hQ_symm.eq,
      hR_symm.eq, hS.isSymm.eq, ← Matrix.mul_assoc] at ht
    exact ht
  have hIPSP : (1 - P)ᵀ * S * P = 0 := by
    calc (1 - P)ᵀ * S * P = Sigma⁻¹ * (R * S * Q) * Sigma⁻¹ := by
          simp only [hIPT, P, Matrix.mul_assoc]
      _ = 0 := by rw [hRSQ, Matrix.mul_zero, Matrix.zero_mul]
  have hSP_eq : S * P = Pᵀ * S * P := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul, Matrix.one_mul,
      Matrix.sub_mul, sub_eq_zero] at hIPSP
    exact hIPSP
  have hSP_symm : (S * P).IsSymm := by
    calc (S * P)ᵀ = (Pᵀ * S * P)ᵀ := by rw [hSP_eq]
      _ = Pᵀ * (Sᵀ * Pᵀᵀ) := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Pᵀ * S * P := by rw [hS.isSymm.eq, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = S * P := hSP_eq.symm
  have hSP_eq' : S * P = Sigma⁻¹ * (Q * S * Q) * Sigma⁻¹ := by
    rw [hSP_eq]; simp only [hPT, P, Matrix.mul_assoc]
  have hSP_psd : (S * P).PosSemidef := by
    have heq : S * P = Sigma⁻¹ * (Q * S * Q) * Sigma⁻¹ᴴ := by
      simpa [Matrix.star_eq_conjTranspose, hSigmainv_symm.eq] using hSP_eq'
    rw [heq]
    exact hQSQ.mul_mul_conjTranspose_same Sigma⁻¹
  have hSIP_eq : S * (1 - P) = Sigma⁻¹ * (R * S * R) * Sigma⁻¹ := by
    have h1 : S * (1 - P) = (1 - P)ᵀ * S * (1 - P) := by
      have hPT_S : Pᵀ * S = S * P := by
        have ht := congrArg Matrix.transpose hSP_symm.eq
        simpa [Matrix.transpose_mul, hS.isSymm.eq] using ht.symm
      have hSPP : S * P * P = S * P := by rw [Matrix.mul_assoc, hP_idem]
      simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul, Matrix.one_mul,
        Matrix.mul_sub, Matrix.mul_one, hPT_S, hSPP]
      abel
    have hIP_eq : 1 - P = R * Sigma⁻¹ := by
      calc 1 - P = (1 - P) * (Sigma * Sigma⁻¹) := by
            rw [Matrix.mul_nonsing_inv Sigma hSigma_det, Matrix.mul_one]
        _ = ((1 - P) * Sigma) * Sigma⁻¹ := (Matrix.mul_assoc _ _ _).symm
        _ = R * Sigma⁻¹ := by rw [hIPSigma]
    rw [h1, hIPT, hIP_eq]
    simp only [Matrix.mul_assoc]
  have hSIP_nsd : (-(S * (1 - P))).PosSemidef := by
    have heq : -(S * (1 - P)) = Sigma⁻¹ * (-(R * S * R)) * Sigma⁻¹ᴴ := by
      rw [hSIP_eq]
      simp [hSigmainv_symm.eq]
    rw [heq]
    exact hRSR.mul_mul_conjTranspose_same Sigma⁻¹
  have hsub_eq : S * P - S * (1 - P) = S * (2 • P - 1) := by
    rw [← Matrix.mul_sub]
    congr 1
    rw [two_smul]
    abel
  have hpd : (S * (2 • P - 1)).PosDef := by
    rw [← hsub_eq]
    have hdiff : S * P - S * (1 - P) = Sigma⁻¹ * (Q * S * Q - R * S * R) * Sigma⁻¹ᴴ := by
      rw [hSP_eq', hSIP_eq]
      simp [hSigmainv_symm.eq, Matrix.mul_sub, Matrix.sub_mul]
    rw [hdiff]
    exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hSigma.inv.isUnit).mpr hQSQ_RSR_pd
  exact ⟨⟨hP_idem, by rwa [hPSigma], hSP_symm, by rwa [hPSigma], by rwa [hIPSigma],
    hSP_psd, hSIP_nsd⟩, hPSigma, hIPSigma, hsub_eq, hpd⟩

/-- **Theorem 7 (`\label{th:7}`, existence and uniqueness)**: For $S \in \mathcal{S}^d_m$ and
symmetric positive definite $\Sigma$, there exists a unique idempotent matrix $P$ ($P^2 = P$)
such that $P \Sigma$ and $S P$ are symmetric, $P \Sigma \ge 0$, $(I - P)\Sigma \ge 0$,
$S P \ge 0$, and $S(I - P) \le 0$. -/
theorem existsUnique_idempotent_proj {m : ℕ} {S Sigma : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsPseudoEuclideanMatrix S m) (hSigma : Sigma.PosDef) :
    ∃! P : Matrix (Fin d) (Fin d) ℝ,
      P * P = P ∧
      (P * Sigma).IsSymm ∧ (S * P).IsSymm ∧
      (P * Sigma).PosSemidef ∧ ((1 - P) * Sigma).PosSemidef ∧
      (S * P).PosSemidef ∧ (-(S * (1 - P))).PosSemidef := by
  obtain ⟨⟨Q, R⟩, ⟨hQ, hR, hsum, hQSQ, hRSR, hQSR⟩, huniq_QR⟩ :=
    existsUnique_riccati_decomp hS hSigma
  obtain ⟨hwit, _⟩ :=
    idempotent_proj_witness_of_riccati hS hSigma hQ hR hsum hQSQ hRSR hQSR
  have hSigma_det : IsUnit Sigma.det := IsUnit.mk0 _ hSigma.det_pos.ne'
  have hSigma_symm : Sigma.IsSymm := Matrix.isHermitian_iff_isSymm.mp hSigma.isHermitian
  refine ⟨Q * Sigma⁻¹, hwit, ?_⟩
  rintro P' ⟨hP'_idem, hP'Sigma_symm, hSP'_symm, hP'Sigma_psd, hIP'Sigma_psd, hSP'_psd, hSIP'_nsd⟩
  let Q' : Matrix (Fin d) (Fin d) ℝ := P' * Sigma
  let R' : Matrix (Fin d) (Fin d) ℝ := (1 - P') * Sigma
  have hQ'T : Q' = Sigma * P'ᵀ := by
    calc Q' = (P' * Sigma)ᵀ := hP'Sigma_symm.eq.symm
      _ = Sigma * P'ᵀ := by rw [Matrix.transpose_mul, hSigma_symm.eq]
  have hR'_symm : R'.IsSymm := by
    have h1 : R' = Sigma - Q' := by dsimp [R', Q']; rw [Matrix.sub_mul, Matrix.one_mul]
    rw [h1]
    exact hSigma_symm.sub hP'Sigma_symm
  have hR'T : R' = Sigma * (1 - P')ᵀ := by
    calc R' = R'ᵀ := hR'_symm.eq.symm
      _ = Sigma * (1 - P')ᵀ := by dsimp [R']; rw [Matrix.transpose_mul, hSigma_symm.eq]
  have hPT'S : P'ᵀ * S = S * P' := by
    have ht := congrArg Matrix.transpose hSP'_symm.eq
    simpa [Matrix.transpose_mul, hS.isSymm.eq] using ht.symm
  have hQ'SQ' : (Q' * S * Q').PosSemidef := by
    have heq : Q' * S * Q' = Sigma * (S * P') * Sigmaᴴ := by
      calc Q' * S * Q' = (Sigma * P'ᵀ) * S * (P' * Sigma) := by nth_rw 1 [hQ'T]
        _ = (Sigma * (P'ᵀ * S)) * (P' * Sigma) := by simp only [Matrix.mul_assoc]
        _ = Sigma * (S * (P' * P')) * Sigma := by rw [hPT'S]; simp only [Matrix.mul_assoc]
        _ = Sigma * (S * P') * Sigmaᴴ := by rw [hP'_idem]; simp [hSigma_symm.eq]
    rw [heq]
    exact hSP'_psd.mul_mul_conjTranspose_same Sigma
  have hR'SR' : (-(R' * S * R')).PosSemidef := by
    have hIP'_idem : (1 - P') * (1 - P') = 1 - P' := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP'_idem]
      abel
    have hIPT'S : (1 - P')ᵀ * S = S * (1 - P') := by
      rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul, Matrix.one_mul, hPT'S,
        Matrix.mul_sub, Matrix.mul_one]
    have heq : -(R' * S * R') = Sigma * (-(S * (1 - P'))) * Sigmaᴴ := by
      calc -(R' * S * R') = -((Sigma * (1 - P')ᵀ) * S * ((1 - P') * Sigma)) := by nth_rw 1 [hR'T]
        _ = -(Sigma * (((1 - P')ᵀ * S) * (1 - P')) * Sigma) := by simp only [Matrix.mul_assoc]
        _ = -(Sigma * (S * ((1 - P') * (1 - P'))) * Sigma) := by
              rw [hIPT'S]; simp only [Matrix.mul_assoc]
        _ = Sigma * (-(S * (1 - P'))) * Sigmaᴴ := by
            rw [hIP'_idem]
            simp [hSigma_symm.eq]
    rw [heq]
    exact hSIP'_nsd.mul_mul_conjTranspose_same Sigma
  have hQ'SR' : Q' * S * R' = 0 := by
    calc Q' * S * R' = (Sigma * P'ᵀ) * S * ((1 - P') * Sigma) := by nth_rw 1 [hQ'T]
      _ = Sigma * ((P'ᵀ * S) * (1 - P')) * Sigma := by simp only [Matrix.mul_assoc]
      _ = Sigma * (S * (P' * (1 - P'))) * Sigma := by rw [hPT'S]; simp only [Matrix.mul_assoc]
      _ = 0 := by
          rw [Matrix.mul_sub, Matrix.mul_one, hP'_idem, sub_self, Matrix.mul_zero,
            Matrix.mul_zero, Matrix.zero_mul]
  have hQ'R'_eq : (Q', R') = (Q, R) :=
    huniq_QR (Q', R') ⟨hP'Sigma_psd, hIP'Sigma_psd,
      by dsimp [Q', R']; rw [← Matrix.add_mul, add_sub_cancel, Matrix.one_mul],
      hQ'SQ', hR'SR', hQ'SR'⟩
  have hP'Sigma_eq_Q : P' * Sigma = Q := congrArg Prod.fst hQ'R'_eq
  calc P' = P' * (Sigma * Sigma⁻¹) := by
        rw [Matrix.mul_nonsing_inv Sigma hSigma_det, Matrix.mul_one]
    _ = (P' * Sigma) * Sigma⁻¹ := (Matrix.mul_assoc _ _ _).symm
    _ = Q * Sigma⁻¹ := by rw [hP'Sigma_eq_Q]

/-- **Theorem 7 (`\label{th:7}`, characterization and positive definiteness)**: In the setting of
`existsUnique_idempotent_proj`, $P = Q \Sigma^{-1}$, $(P \Sigma, (I - P) \Sigma) = (Q, R)$
solves Theorem 6, and $S P - S(I - P) = S(2P - I) > 0$. -/
theorem idempotent_proj_properties {m : ℕ} {S Sigma P Q R : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsPseudoEuclideanMatrix S m) (hSigma : Sigma.PosDef)
    (hP_idem : P * P = P)
    (hPSigma_symm : (P * Sigma).IsSymm) (hSP_symm : (S * P).IsSymm)
    (hPSigma_psd : (P * Sigma).PosSemidef) (hIPSigma_psd : ((1 - P) * Sigma).PosSemidef)
    (hSP_psd : (S * P).PosSemidef) (hSIP_nsd : (-(S * (1 - P))).PosSemidef)
    (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (hsum : Sigma = Q + R) (hQSQ : (Q * S * Q).PosSemidef)
    (hRSR : (-(R * S * R)).PosSemidef) (hQSR : Q * S * R = 0) :
    P = Q * Sigma⁻¹ ∧ P * Sigma = Q ∧ (1 - P) * Sigma = R ∧
    S * P - S * (1 - P) = S * (2 • P - 1) ∧
    (S * (2 • P - 1)).PosDef := by
  obtain ⟨hwit, hprops⟩ :=
    idempotent_proj_witness_of_riccati hS hSigma hQ hR hsum hQSQ hRSR hQSR
  obtain ⟨_, _, huniq_P⟩ := existsUnique_idempotent_proj hS hSigma
  have hP_eq : P = Q * Sigma⁻¹ :=
    (huniq_P P ⟨hP_idem, hPSigma_symm, hSP_symm, hPSigma_psd,
      hIPSigma_psd, hSP_psd, hSIP_nsd⟩).trans
      (huniq_P (Q * Sigma⁻¹) hwit).symm
  refine ⟨hP_eq, ?_⟩
  rw [hP_eq]
  exact hprops

end Theorem7

/-! ### 3. Theorem 8 (`\label{th:8}`): Affine maximal strictly $S$-monotone sets -/

section Theorem8

variable {d : ℕ}

/-- Helper for Theorem 8: linear subspace case ($0 \in G$, $x_0 = 0$). -/
private theorem submodule_maximal_strictly_sMonotone_iff {m : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsPseudoEuclideanMatrix S m) (L : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    (IsMaximalSMonotone S (L : Set (EuclideanSpace ℝ (Fin d))) ∧
      ∀ x ∈ L, ∀ y ∈ L, x ≠ y → 0 < pseudoSq S (x - y)) ↔
    ∃ P : Matrix (Fin d) (Fin d) ℝ,
      P * P = P ∧ (S * P).IsSymm ∧ (S * P).PosSemidef ∧
      (-(S * (1 - P))).PosSemidef ∧ (S * (2 • P - 1)).PosDef ∧
      (L : Set (EuclideanSpace ℝ (Fin d))) =
        {z | ∃ x : EuclideanSpace ℝ (Fin d), z = P.toEuclideanLin x} := by
  constructor
  · rintro ⟨hmax, hstrict⟩
    let Φ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] (L →ₗ[ℝ] ℝ) :=
      { toFun := fun y ↦
          { toFun := fun u ↦ pseudoInner S y u
            map_add' := fun u₁ u₂ ↦ pseudoInner_add_right S y u₁ u₂
            map_smul' := fun c u ↦ by simp [pseudoInner_smul_right] }
        map_add' := fun y₁ y₂ ↦ by ext u; exact pseudoInner_add_left S y₁ y₂ u
        map_smul' := fun c y ↦ by ext u; simp [pseudoInner_smul_left] }
    let Ψ : L →ₗ[ℝ] (L →ₗ[ℝ] ℝ) := Φ.comp L.subtype
    have hΨ_inj : Function.Injective Ψ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro u hu
      rw [LinearMap.mem_ker] at hu
      have h0 : pseudoSq S (u : EuclideanSpace ℝ (Fin d)) = 0 := by
        have := congrFun (congrArg DFunLike.coe hu) u
        simpa [Ψ, Φ, pseudoSq_def] using this
      by_contra hne
      have hu_ne : (u : EuclideanSpace ℝ (Fin d)) ≠ 0 := fun h ↦ hne (Subtype.ext h)
      have hpos := hstrict u u.2 0 L.zero_mem hu_ne
      rw [sub_zero, h0] at hpos
      exact lt_irrefl 0 hpos
    have hΨ_bij : Function.Bijective Ψ :=
      ⟨hΨ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        Subspace.dual_finrank_eq.symm).mp hΨ_inj⟩
    let eΨ : L ≃ₗ[ℝ] (L →ₗ[ℝ] ℝ) := LinearEquiv.ofBijective Ψ hΨ_bij
    let Plin : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      L.subtype.comp (eΨ.symm.toLinearMap.comp Φ)
    have hPlin_mem : ∀ y, Plin y ∈ L := fun y ↦ (eΨ.symm (Φ y)).2
    have hPlin_ortho : ∀ y : EuclideanSpace ℝ (Fin d), ∀ x ∈ L,
        pseudoInner S (y - Plin y) x = 0 := by
      intro y x hx
      have h1 : Ψ (eΨ.symm (Φ y)) = Φ y := eΨ.apply_symm_apply (Φ y)
      have h2 := congrFun (congrArg DFunLike.coe h1) ⟨x, hx⟩
      simp only [Ψ, Φ, LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.coe_mk,
        AddHom.coe_mk] at h2
      rw [pseudoInner_sub_left]
      exact sub_eq_zero.mpr h2.symm
    have hPlin_fix : ∀ x ∈ L, Plin x = x := by
      intro x hx
      have h1 : Ψ ⟨x, hx⟩ = Φ x := rfl
      have h2 : eΨ.symm (Φ x) = ⟨x, hx⟩ := by
        rw [← h1]
        exact eΨ.symm_apply_apply ⟨x, hx⟩
      simp [Plin, h2]
    let eLp : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] (Fin d → ℝ) :=
      WithLp.linearEquiv 2 ℝ (Fin d → ℝ)
    let P : Matrix (Fin d) (Fin d) ℝ :=
      LinearMap.toMatrix' (eLp.toLinearMap.comp (Plin.comp eLp.symm.toLinearMap))
    have hP_toLin : P.toEuclideanLin = Plin := by
      ext y i
      have h1 : (eLp.toLinearMap.comp (Plin.comp eLp.symm.toLinearMap)) (eLp y) =
          eLp (Plin y) := by simp
      have h2 := congrFun (LinearMap.toMatrix'_mulVec
        (eLp.toLinearMap.comp (Plin.comp eLp.symm.toLinearMap)) (eLp y)) i
      rw [h1] at h2
      exact h2
    have hP_idem : P * P = P := by
      ext i j
      have h1 : P.toEuclideanLin (P.toEuclideanLin (WithLp.toLp 2 (Pi.single j 1))) =
          P.toEuclideanLin (WithLp.toLp 2 (Pi.single j 1)) := by
        rw [hP_toLin]
        exact hPlin_fix (Plin _) (hPlin_mem _)
      have h2 := congrFun (congrArg WithLp.ofLp h1) i
      change (P *ᵥ (P *ᵥ Pi.single j 1)) i = (P *ᵥ Pi.single j 1) i at h2
      rw [Matrix.mulVec_mulVec] at h2
      simpa [Matrix.mulVec_single] using h2
    have hL_range : (L : Set (EuclideanSpace ℝ (Fin d))) =
        {z | ∃ x : EuclideanSpace ℝ (Fin d), z = P.toEuclideanLin x} := by
      ext z
      simp only [SetLike.mem_coe, mem_ofPred_eq, hP_toLin]
      exact ⟨fun hz ↦ ⟨z, (hPlin_fix z hz).symm⟩, fun ⟨x, hx⟩ ↦ hx ▸ hPlin_mem x⟩
    have hIPSP : (1 - P)ᵀ * S * P = 0 := by
      ext i j
      let y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single i 1)
      let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single j 1)
      have h0 := hPlin_ortho y (Plin x) (hPlin_mem x)
      rw [← hP_toLin, pseudoInner_eq_dotProduct] at h0
      have hy_sub : (y - P.toEuclideanLin y).ofLp = (1 - P) *ᵥ y.ofLp := by
        ext k; simp [Matrix.sub_mulVec, Matrix.one_mulVec]
      have hPx : S *ᵥ (P.toEuclideanLin x).ofLp = (S * P) *ᵥ x.ofLp := by
        ext k; simp [Matrix.mulVec_mulVec]
      rw [hy_sub, hPx, mulVec_dotProduct, Matrix.mulVec_mulVec, ← Matrix.mul_assoc] at h0
      have hdot : ∀ (M : Matrix (Fin d) (Fin d) ℝ),
          (Pi.single i (1 : ℝ)) ⬝ᵥ (M *ᵥ Pi.single j 1) = M i j := by
        intro M
        simp only [dotProduct, Matrix.mulVec, Pi.single_apply, ite_mul, one_mul, zero_mul,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact (hdot ((1 - P)ᵀ * S * P)).symm.trans h0
    have hSP_eq : S * P = Pᵀ * S * P := by
      rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul, Matrix.one_mul,
        Matrix.sub_mul, sub_eq_zero] at hIPSP
      exact hIPSP
    have hSP_symm : (S * P).IsSymm := by
      rw [hSP_eq, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose P, hS.isSymm.eq, Matrix.mul_assoc]
    have hSP_psd : (S * P).PosSemidef := by
      refine real_posSemidef_iff.mpr ⟨hSP_symm, fun v ↦ ?_⟩
      let w : EuclideanSpace ℝ (Fin d) := P.toEuclideanLin (WithLp.toLp 2 v)
      have hwL : w ∈ L := by
        change P.toEuclideanLin (WithLp.toLp 2 v) ∈ L
        rw [hP_toLin]
        exact hPlin_mem _
      have hsq : v ⬝ᵥ ((S * P) *ᵥ v) = pseudoSq S w := by
        rw [hSP_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← mulVec_dotProduct,
          pseudoSq_def, pseudoInner_eq_dotProduct]
        rfl
      rw [hsq]
      simpa using hmax.isSMonotone w hwL 0 L.zero_mem
    have hSIP_eq : S * (1 - P) = (1 - P)ᵀ * S * (1 - P) := by
      have hPTS : Pᵀ * S = S * P := by
        have ht := congrArg Matrix.transpose hSP_symm.eq
        simpa [Matrix.transpose_mul, hS.isSymm.eq] using ht.symm
      simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul, Matrix.one_mul,
        Matrix.mul_sub, Matrix.mul_one, hPTS, Matrix.mul_assoc, hP_idem]
      abel
    have hSIP_symm : (S * (1 - P)).IsSymm := by
      rw [Matrix.mul_sub, Matrix.mul_one]
      exact hS.isSymm.sub hSP_symm
    have hnonpos_all : ∀ y : EuclideanSpace ℝ (Fin d),
        pseudoSq S (y - P.toEuclideanLin y) ≤ 0 := by
      intro y
      by_cases hyL : y ∈ L
      · have hfix : P.toEuclideanLin y = y := by rw [hP_toLin]; exact hPlin_fix y hyL
        simp [hfix]
      · obtain ⟨x, hxL, hneg⟩ := hmax.notMem_of_forall_pos hyL
        set p : EuclideanSpace ℝ (Fin d) := P.toEuclideanLin y
        have hpL : p ∈ L := by dsimp [p]; rw [hP_toLin]; exact hPlin_mem y
        have hortho : pseudoInner S (y - p) (p - x) = 0 := by
          have ho := hPlin_ortho y (p - x) (L.sub_mem hpL hxL)
          dsimp [p] at ho ⊢
          rw [hP_toLin] at ho ⊢
          exact ho
        have hdecomp : y - x = (y - p) + (p - x) := by abel
        have hsq := pseudoSq_add hS.isSymm (y - p) (p - x)
        rw [← hdecomp, hortho, mul_zero, add_zero] at hsq
        have hpx_nonneg : 0 ≤ pseudoSq S (p - x) := hmax.isSMonotone p hpL x hxL
        linarith
    have hSIP_nsd : (-(S * (1 - P))).PosSemidef := by
      refine real_posSemidef_iff.mpr ⟨hSIP_symm.neg, fun v ↦ ?_⟩
      let y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
      have hy_sub : (y - P.toEuclideanLin y).ofLp = (1 - P) *ᵥ v := by
        ext k; simp [y, Matrix.sub_mulVec, Matrix.one_mulVec]
      have hsq : v ⬝ᵥ ((-(S * (1 - P))) *ᵥ v) = -pseudoSq S (y - P.toEuclideanLin y) := by
        rw [Matrix.neg_mulVec, dotProduct_neg, hSIP_eq, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec, ← mulVec_dotProduct,
          pseudoSq_def, pseudoInner_eq_dotProduct, hy_sub]
      rw [hsq]
      linarith [hnonpos_all y]
    have hU_pd : (S * (2 • P - 1)).PosDef := by
      have hU_eq : S * (2 • P - 1) = S * P - S * (1 - P) := by
        rw [← Matrix.mul_sub]
        congr 1
        rw [two_smul]
        abel
      refine real_posDef_iff.mpr ⟨by rw [hU_eq]; exact hSP_symm.sub hSIP_symm, fun v hv ↦ ?_⟩
      let y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
      have hy_ne : y ≠ 0 := fun h ↦ hv (congrArg WithLp.ofLp h)
      let p : EuclideanSpace ℝ (Fin d) := P.toEuclideanLin y
      let q : EuclideanSpace ℝ (Fin d) := y - p
      have hpL : p ∈ L := by dsimp [p]; rw [hP_toLin]; exact hPlin_mem y
      have hq_lp : q.ofLp = (1 - P) *ᵥ v := by
        ext k; simp [q, p, y, Matrix.sub_mulVec, Matrix.one_mulVec]
      have hval : v ⬝ᵥ ((S * (2 • P - 1)) *ᵥ v) = pseudoSq S p - pseudoSq S q := by
        rw [hU_eq, Matrix.sub_mulVec, dotProduct_sub]
        have h1 : v ⬝ᵥ ((S * P) *ᵥ v) = pseudoSq S p := by
          rw [hSP_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← mulVec_dotProduct,
            pseudoSq_def, pseudoInner_eq_dotProduct]
          rfl
        have h2 : v ⬝ᵥ ((S * (1 - P)) *ᵥ v) = pseudoSq S q := by
          rw [hSIP_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← mulVec_dotProduct,
            pseudoSq_def, pseudoInner_eq_dotProduct, hq_lp]
        rw [h1, h2]
      rw [hval]
      have hq_nonpos : pseudoSq S q ≤ 0 := hnonpos_all y
      by_cases hp0 : p = 0
      · have hy_not_L : y ∉ L := by
          intro hyL
          have hfix : p = y := by dsimp [p]; rw [hP_toLin]; exact hPlin_fix y hyL
          exact hy_ne (hfix.symm.trans hp0)
        obtain ⟨x, hxL, hneg⟩ := hmax.notMem_of_forall_pos hy_not_L
        have hortho : pseudoInner S q (p - x) = 0 := by
          have ho := hPlin_ortho y (p - x) (L.sub_mem hpL hxL)
          dsimp [q, p] at ho ⊢
          rw [hP_toLin] at ho ⊢
          exact ho
        have hdecomp : y - x = q + (p - x) := by dsimp [q]; abel
        have hsq := pseudoSq_add hS.isSymm q (p - x)
        rw [← hdecomp, hortho, mul_zero, add_zero] at hsq
        have hpx_nonneg : 0 ≤ pseudoSq S (p - x) := hmax.isSMonotone p hpL x hxL
        have hq_neg : pseudoSq S q < 0 := by linarith
        simp only [hp0, pseudoSq_zero]
        linarith
      · have hp_pos := hstrict p hpL 0 L.zero_mem hp0
        rw [sub_zero] at hp_pos
        linarith
    exact ⟨P, hP_idem, hSP_symm, hSP_psd, hSIP_nsd, hU_pd, hL_range⟩
  · rintro ⟨P, hP_idem, hSP_symm, _, _, hU_pd, hL_range⟩
    let U : Matrix (Fin d) (Fin d) ℝ := S * (2 • P - 1)
    have h2P_P : (2 • P - 1) * P = P := by
      rw [Matrix.sub_mul, Matrix.smul_mul, hP_idem, Matrix.one_mul, two_smul]
      abel
    have h2P_IP : (2 • P - 1) * (1 - P) = -(1 - P) := by
      calc (2 • P - 1) * (1 - P) = (2 • P - 1) * 1 - (2 • P - 1) * P := Matrix.mul_sub _ _ _
        _ = 2 • P - 1 - P := by rw [Matrix.mul_one, h2P_P]
        _ = -(1 - P) := by rw [two_smul]; abel
    have hstrict : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → 0 < pseudoSq S (x - y) := by
      intro x hx y hy hxy
      have hsubL : x - y ∈ L := L.sub_mem hx hy
      rw [← SetLike.mem_coe, hL_range] at hsubL
      obtain ⟨w, hw⟩ := hsubL
      have hne : (x - y).ofLp ≠ 0 := fun h ↦ hxy (sub_eq_zero.mp (congrArg (WithLp.toLp 2) h))
      have hfix : (2 • P - 1) *ᵥ (x.ofLp - y.ofLp) = x.ofLp - y.ofLp := by
        have h1 : (x - y).ofLp = P *ᵥ w.ofLp := congrArg WithLp.ofLp hw
        change (2 • P - 1) *ᵥ (x - y).ofLp = (x - y).ofLp
        rw [h1, Matrix.mulVec_mulVec, h2P_P]
      have hsq : pseudoSq S (x - y) = (x - y).ofLp ⬝ᵥ (U *ᵥ (x - y).ofLp) := by
        rw [pseudoSq_def, pseudoInner_eq_dotProduct]
        dsimp [U]
        rw [← Matrix.mulVec_mulVec, hfix]
      rw [hsq]
      exact (real_posDef_iff.mp hU_pd).2 hne
    have hmono : IsSMonotone S (L : Set (EuclideanSpace ℝ (Fin d))) := by
      intro x hx y hy
      by_cases hxy : x = y
      · subst hxy; simp
      · exact (hstrict x hx y hy hxy).le
    have hIP_neg : ∀ y : EuclideanSpace ℝ (Fin d), y ∉ L →
        pseudoSq S (y - P.toEuclideanLin y) < 0 := by
      intro y hyL
      let z : EuclideanSpace ℝ (Fin d) := y - P.toEuclideanLin y
      have hz_ne : z.ofLp ≠ 0 := by
        intro hz0
        have hzeq : y = P.toEuclideanLin y := sub_eq_zero.mp (congrArg (WithLp.toLp 2) hz0)
        apply hyL
        rw [← SetLike.mem_coe, hL_range]
        exact ⟨y, hzeq⟩
      have hz_lp : z.ofLp = (1 - P) *ᵥ y.ofLp := by
        ext k; simp [z, Matrix.sub_mulVec, Matrix.one_mulVec]
      have h2Pz : (2 • P - 1) *ᵥ z.ofLp = -z.ofLp := by
        rw [hz_lp, Matrix.mulVec_mulVec, h2P_IP, Matrix.neg_mulVec]
      have hsq : pseudoSq S z = -(z.ofLp ⬝ᵥ (U *ᵥ z.ofLp)) := by
        rw [pseudoSq_def, pseudoInner_eq_dotProduct]
        dsimp [U]
        rw [← Matrix.mulVec_mulVec, h2Pz, Matrix.mulVec_neg, dotProduct_neg, neg_neg]
      rw [hsq]
      have hpos := (real_posDef_iff.mp hU_pd).2 hz_ne
      linarith
    refine ⟨⟨hmono, fun H hH hLH ↦ Subset.antisymm (fun y hyH ↦ ?_) hLH⟩, hstrict⟩
    by_contra hyL
    have hPyL : P.toEuclideanLin y ∈ (L : Set (EuclideanSpace ℝ (Fin d))) := by
      rw [hL_range]
      exact ⟨y, rfl⟩
    have hneg := hIP_neg y hyL
    have hnonneg := hH y hyH (P.toEuclideanLin y) (hLH hPyL)
    linarith

/-- **Theorem 8 (`\label{th:8}`, equivalence `(a) ↔ (b)`)**: Let $S \in \mathcal{S}^d_m$ and
$G \subseteq \mathbb{R}^d$. Then $G$ is a nonempty affine maximal strictly $S$-monotone set if and
only if $G = \{x_0 + P(x - x_0) \mid x \in \mathbb{R}^d\}$ for some $x_0 \in \mathbb{R}^d$ and
idempotent matrix $P$ with $S P$ symmetric, $S P \ge 0$, $S(I - P) \le 0$, and $S(2P - I) > 0$. -/
theorem affine_maximal_strictly_sMonotone_iff {m : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsPseudoEuclideanMatrix S m) (G : Set (EuclideanSpace ℝ (Fin d))) :
    ((∃ A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)), (A : Set _) = G ∧ G.Nonempty) ∧
      IsMaximalSMonotone S G ∧
      ∀ x ∈ G, ∀ y ∈ G, x ≠ y → 0 < pseudoSq S (x - y)) ↔
    ∃ (x₀ : EuclideanSpace ℝ (Fin d)) (P : Matrix (Fin d) (Fin d) ℝ),
      P * P = P ∧ (S * P).IsSymm ∧ (S * P).PosSemidef ∧
      (-(S * (1 - P))).PosSemidef ∧ (S * (2 • P - 1)).PosDef ∧
      G = {z | ∃ x : EuclideanSpace ℝ (Fin d), z = x₀ + P.toEuclideanLin (x - x₀)} := by
  constructor
  · rintro ⟨⟨A, hAG, x₀, hx₀G⟩, hmax, hstrict⟩
    have hx₀A : x₀ ∈ A := by
      rw [← SetLike.mem_coe, hAG]
      exact hx₀G
    let L : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := A.direction
    let T : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
      AffineEquiv.vaddConst ℝ x₀
    have hT_apply : ∀ v, T v = x₀ + v := fun v ↦ by simp [T, vadd_eq_add, add_comm]
    have hG_eq_TL : G = T '' (L : Set (EuclideanSpace ℝ (Fin d))) := by
      rw [← hAG]
      ext z
      simp only [SetLike.mem_coe, mem_image, hT_apply]
      constructor
      · intro hzA
        refine ⟨z -ᵥ x₀, AffineSubspace.vsub_mem_direction hzA hx₀A, ?_⟩
        rw [vsub_eq_sub]
        abel
      · rintro ⟨v, hvL, rfl⟩
        have h := AffineSubspace.vadd_mem_of_mem_direction hvL hx₀A
        simpa [vadd_eq_add, add_comm] using h
    have hsq_T : ∀ u v, pseudoSq S (T u - T v) = pseudoSq S (u - v) := by
      intro u v
      simp only [hT_apply]
      congr 1
      abel
    have hmax_L : IsMaximalSMonotone S (L : Set (EuclideanSpace ℝ (Fin d))) := by
      refine ⟨fun u hu v hv ↦ ?_, fun H hH hLH ↦ ?_⟩
      · rw [← hsq_T]
        exact hmax.isSMonotone (T u) (hG_eq_TL ▸ mem_image_of_mem T hu)
          (T v) (hG_eq_TL ▸ mem_image_of_mem T hv)
      · have hTH_mono : IsSMonotone S (T '' H) := by
          rintro _ ⟨u, huH, rfl⟩ _ ⟨v, hvH, rfl⟩
          rw [hsq_T]
          exact hH u huH v hvH
        have hsub : G ⊆ T '' H := by
          rw [hG_eq_TL]
          exact image_mono hLH
        have heq_img : T '' H = G := hmax.eq_of_subset hTH_mono hsub
        rw [hG_eq_TL] at heq_img
        exact T.injective.image_injective heq_img
    have hstrict_L : ∀ u ∈ L, ∀ v ∈ L, u ≠ v → 0 < pseudoSq S (u - v) := by
      intro u hu v hv huv
      rw [← hsq_T]
      exact hstrict (T u) (hG_eq_TL ▸ mem_image_of_mem T hu)
        (T v) (hG_eq_TL ▸ mem_image_of_mem T hv) (T.injective.ne huv)
    obtain ⟨P, hP_idem, hSP_symm, hSP_psd, hSIP_nsd, hU_pd, hL_range⟩ :=
      (submodule_maximal_strictly_sMonotone_iff hS L).mp ⟨hmax_L, hstrict_L⟩
    refine ⟨x₀, P, hP_idem, hSP_symm, hSP_psd, hSIP_nsd, hU_pd, ?_⟩
    rw [hG_eq_TL, hL_range]
    ext z
    simp only [mem_image, mem_ofPred_eq, hT_apply]
    constructor
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      exact ⟨x₀ + w, by simp⟩
    · rintro ⟨x, rfl⟩
      exact ⟨P.toEuclideanLin (x - x₀), ⟨x - x₀, rfl⟩, rfl⟩
  · rintro ⟨x₀, P, hP_idem, hSP_symm, hSP_psd, hSIP_nsd, hU_pd, hG_eq⟩
    let L : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      LinearMap.range P.toEuclideanLin
    have hL_range : (L : Set (EuclideanSpace ℝ (Fin d))) =
        {z | ∃ x : EuclideanSpace ℝ (Fin d), z = P.toEuclideanLin x} := by
      ext z; simp [L, eq_comm]
    obtain ⟨hmax_L, hstrict_L⟩ :=
      (submodule_maximal_strictly_sMonotone_iff hS L).mpr
        ⟨P, hP_idem, hSP_symm, hSP_psd, hSIP_nsd, hU_pd, hL_range⟩
    let T : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
      AffineEquiv.vaddConst ℝ x₀
    have hT_apply : ∀ v, T v = x₀ + v := fun v ↦ by simp [T, vadd_eq_add, add_comm]
    have hG_eq_TL : G = T '' (L : Set (EuclideanSpace ℝ (Fin d))) := by
      rw [hG_eq, hL_range]
      ext z
      simp only [mem_ofPred_eq, mem_image, hT_apply]
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨P.toEuclideanLin (x - x₀), ⟨x - x₀, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
        exact ⟨x₀ + w, by simp⟩
    have hsq_T : ∀ u v, pseudoSq S (T u - T v) = pseudoSq S (u - v) := by
      intro u v
      simp only [hT_apply]
      congr 1
      abel
    let A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) :=
      (L.toAffineSubspace).map T.toAffineMap
    have hAG : (A : Set (EuclideanSpace ℝ (Fin d))) = G := by
      rw [hG_eq_TL]
      ext z
      simp [A]
    have hG_ne : G.Nonempty := ⟨x₀, by rw [hG_eq]; exact ⟨x₀, by simp⟩⟩
    have hmax_G : IsMaximalSMonotone S G := by
      refine ⟨fun x hx y hy ↦ ?_, fun H hH hGH ↦ ?_⟩
      · rw [hG_eq_TL] at hx hy
        obtain ⟨u, huL, rfl⟩ := hx
        obtain ⟨v, hvL, rfl⟩ := hy
        rw [hsq_T]
        exact hmax_L.isSMonotone u huL v hvL
      · have hH_pre : IsSMonotone S (T.symm '' H) := by
          rintro _ ⟨x, hxH, rfl⟩ _ ⟨y, hyH, rfl⟩
          have h1 : T (T.symm x) - T (T.symm y) = x - y := by
            simp only [AffineEquiv.apply_symm_apply]
          have h2 := hH x hxH y hyH
          rw [← h1, hsq_T] at h2
          exact h2
        have hsub : (L : Set (EuclideanSpace ℝ (Fin d))) ⊆ T.symm '' H := by
          intro u huL
          refine ⟨T u, hGH ?_, T.symm_apply_apply u⟩
          rw [hG_eq_TL]
          exact mem_image_of_mem T huL
        have heq_pre : T.symm '' H = (L : Set (EuclideanSpace ℝ (Fin d))) :=
          hmax_L.eq_of_subset hH_pre hsub
        rw [hG_eq_TL, ← heq_pre, ← Set.image_comp]
        have hcomp : ((T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ∘ T.symm) = id :=
          funext (AffineEquiv.apply_symm_apply T)
        rw [hcomp, Set.image_id]
    have hstrict_G : ∀ x ∈ G, ∀ y ∈ G, x ≠ y → 0 < pseudoSq S (x - y) := by
      intro x hx y hy hxy
      rw [hG_eq_TL] at hx hy
      obtain ⟨u, huL, rfl⟩ := hx
      obtain ⟨v, hvL, rfl⟩ := hy
      rw [hsq_T]
      exact hstrict_L u huL v hvL fun huv ↦ hxy (congrArg T huv)
    exact ⟨⟨A, hAG, hG_ne⟩, hmax_G, hstrict_G⟩

/-- **Theorem 8 (`\label{th:8}`, explicit $S$-projection)**: When
$G = \{x_0 + P(x - x_0) \mid x \in \mathbb{R}^d\}$ satisfies the conditions of Theorem 8, the
$S$-projection of every $y \in \mathbb{R}^d$ onto $G$ is the singleton
$P_G(y) = \{x_0 + P(y - x_0)\}$. -/
theorem sProj_affine_maximal_strictly_sMonotone {m : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsPseudoEuclideanMatrix S m) {G : Set (EuclideanSpace ℝ (Fin d))}
    {x₀ : EuclideanSpace ℝ (Fin d)} {P : Matrix (Fin d) (Fin d) ℝ}
    (hP_idem : P * P = P) (hSP_symm : (S * P).IsSymm)
    (hSP_psd : (S * P).PosSemidef) (hSIP_nsd : (-(S * (1 - P))).PosSemidef)
    (hU_pd : (S * (2 • P - 1)).PosDef)
    (hG : G = {z | ∃ x : EuclideanSpace ℝ (Fin d), z = x₀ + P.toEuclideanLin (x - x₀)})
    (y : EuclideanSpace ℝ (Fin d)) :
    sProj S G y = {x₀ + P.toEuclideanLin (y - x₀)} := by
  let L : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := LinearMap.range P.toEuclideanLin
  have hL_range : (L : Set (EuclideanSpace ℝ (Fin d))) =
      {z | ∃ x : EuclideanSpace ℝ (Fin d), z = P.toEuclideanLin x} := by
    ext z; simp [L, eq_comm]
  obtain ⟨hmax_L, hstrict_L⟩ :=
    (submodule_maximal_strictly_sMonotone_iff hS L).mpr
      ⟨P, hP_idem, hSP_symm, hSP_psd, hSIP_nsd, hU_pd, hL_range⟩
  have hIPSP : (1 - P)ᵀ * S * P = 0 := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul, Matrix.one_mul,
      Matrix.sub_mul]
    have hPTS : Pᵀ * S = S * P := by
      have ht := congrArg Matrix.transpose hSP_symm.eq
      simpa [Matrix.transpose_mul, hS.isSymm.eq] using ht.symm
    have hPTSP : Pᵀ * S * P = S * P := by
      calc Pᵀ * S * P = S * (P * P) := by rw [hPTS, Matrix.mul_assoc]
        _ = S * P := by rw [hP_idem]
    rw [hPTSP, sub_self]
  let y₀ : EuclideanSpace ℝ (Fin d) := y - x₀
  let p₀ : EuclideanSpace ℝ (Fin d) := P.toEuclideanLin y₀
  have hp₀L : p₀ ∈ L := ⟨y₀, rfl⟩
  have hortho : ∀ u ∈ L, pseudoInner S (y₀ - p₀) u = 0 := by
    rintro _ ⟨w, rfl⟩
    rw [pseudoInner_eq_dotProduct]
    have hy_sub : (y₀ - p₀).ofLp = (1 - P) *ᵥ y₀.ofLp := by
      ext k; simp [p₀, Matrix.sub_mulVec, Matrix.one_mulVec]
    have hPw : S *ᵥ (P.toEuclideanLin w).ofLp = (S * P) *ᵥ w.ofLp := by
      ext k; simp [Matrix.mulVec_mulVec]
    rw [hy_sub, hPw, mulVec_dotProduct, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hIPSP,
      Matrix.zero_mulVec, dotProduct_zero]
  have hfitz_val : fitzpatrickS S G y =
      (((1 / 2 : ℝ) * pseudoSq S y - (1 / 2 : ℝ) * pseudoSq S (y₀ - p₀) : ℝ) : EReal) := by
    refine le_antisymm ?_ ?_
    · refine fitzpatrickS_le_iff.mpr fun z hzG ↦ EReal.coe_le_coe_iff.mpr ?_
      rw [hG] at hzG
      obtain ⟨x, rfl⟩ := hzG
      set u : EuclideanSpace ℝ (Fin d) := P.toEuclideanLin (x - x₀)
      have huL : u ∈ L := ⟨x - x₀, rfl⟩
      rw [pseudoInner_sub_half_sq_eq hS.isSymm (x₀ + u) y]
      have hdiff : (x₀ + u) - y = (p₀ - y₀) + (u - p₀) := by dsimp [y₀]; abel
      have hortho' : pseudoInner S (p₀ - y₀) (u - p₀) = 0 := by
        rw [show p₀ - y₀ = (-1 : ℝ) • (y₀ - p₀) by module, pseudoInner_smul_left,
          hortho (u - p₀) (L.sub_mem huL hp₀L), mul_zero]
      have hsq := pseudoSq_add hS.isSymm (p₀ - y₀) (u - p₀)
      rw [← hdiff, hortho', mul_zero, add_zero] at hsq
      have hpy_eq : pseudoSq S (p₀ - y₀) = pseudoSq S (y₀ - p₀) := by
        rw [show p₀ - y₀ = -(y₀ - p₀) by abel, pseudoSq_neg]
      have hup_nonneg : 0 ≤ pseudoSq S (u - p₀) := hmax_L.isSMonotone u huL p₀ hp₀L
      linarith
    · have hp_mem : x₀ + p₀ ∈ G := by
        rw [hG]
        exact ⟨y, rfl⟩
      have hle := le_fitzpatrickS (S := S) hp_mem y
      rw [pseudoInner_sub_half_sq_eq hS.isSymm (x₀ + p₀) y] at hle
      have hdiff : (x₀ + p₀) - y = -(y₀ - p₀) := by dsimp [y₀]; abel
      rw [hdiff, pseudoSq_neg] at hle
      exact hle
  ext z
  rw [mem_sProj_iff, mem_singleton_iff, hfitz_val]
  constructor
  · rintro ⟨hzG, heq⟩
    rw [hG] at hzG
    obtain ⟨x, rfl⟩ := hzG
    set u : EuclideanSpace ℝ (Fin d) := P.toEuclideanLin (x - x₀)
    have huL : u ∈ L := ⟨x - x₀, rfl⟩
    rw [pseudoInner_symm hS.isSymm y (x₀ + u),
      pseudoInner_sub_half_sq_eq hS.isSymm (x₀ + u) y, EReal.coe_eq_coe_iff] at heq
    have hdiff : (x₀ + u) - y = (p₀ - y₀) + (u - p₀) := by dsimp [y₀]; abel
    have hortho' : pseudoInner S (p₀ - y₀) (u - p₀) = 0 := by
      rw [show p₀ - y₀ = (-1 : ℝ) • (y₀ - p₀) by module, pseudoInner_smul_left,
        hortho (u - p₀) (L.sub_mem huL hp₀L), mul_zero]
    have hsq := pseudoSq_add hS.isSymm (p₀ - y₀) (u - p₀)
    rw [← hdiff, hortho', mul_zero, add_zero] at hsq
    have hpy_eq : pseudoSq S (p₀ - y₀) = pseudoSq S (y₀ - p₀) := by
      rw [show p₀ - y₀ = -(y₀ - p₀) by abel, pseudoSq_neg]
    have hup_zero : pseudoSq S (u - p₀) = 0 := by linarith
    have hup_eq : u = p₀ := by
      by_contra hne
      have hpos := hstrict_L u huL p₀ hp₀L hne
      linarith
    rw [hup_eq]
  · rintro rfl
    refine ⟨by rw [hG]; exact ⟨y, rfl⟩, ?_⟩
    rw [pseudoInner_symm hS.isSymm y (x₀ + p₀),
      pseudoInner_sub_half_sq_eq hS.isSymm (x₀ + p₀) y, EReal.coe_eq_coe_iff]
    have hdiff : (x₀ + p₀) - y = -(y₀ - p₀) := by dsimp [y₀]; abel
    rw [hdiff, pseudoSq_neg]

end Theorem8

end Papers.arxiv_2209_04664
