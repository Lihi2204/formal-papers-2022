module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaolin Ren, Yang Zheng, Maryam Fazel, Na
   Li, "On Controller Reduction in Linear Quadratic Gaussian Control with Performance Bounds",
   arXiv:2211.16291 (v1), https://arxiv.org/abs/2211.16291. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16291.BalancedTruncation
public import Papers.arxiv_2211_16291.ComplexTransferAlgebra
public import PaperLib.LinearAlgebra.JordanNormalForm.Decomposition

import PaperLib.Optimization.Control.Controllability.Hautus
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Modal Truncation on Stable Controller Components (`arxiv.tex` Section 5.1)

This module formalizes Section 5.1 of `arxiv.tex`:

1. **Minimality of Jordan blocks and block-diagonal decomposition**
   (`isObservable_sigmaBlockDiag_blocks`, `isControllable_sigmaBlockDiag_blocks`,
   `modal_jordan_decomposition`): decomposing any minimal realization `(A_K, B_K, C_K)` into
   controllable and observable upper Jordan blocks over `ℂ`.
2. **Modal importance index and Algorithm 3** (`modalModeImportance`, `algorithm_modal_truncation`,
   `hurwitz_jordan_eigenvalues_re_neg`, `arxiv.tex` Algorithm 3 and equations (20)–(21)).
3. **Repaired Corollary 2** (`corollary_modal_truncation_stable_unstable_of_mul_lt_one` and
   `corollary_modal_truncation_stable_unstable`, `arxiv.tex` Section 5.1 Corollary 2): internal
   stability and LQG cost bound with the repaired factor `2` multiplying `‖Δ‖_{H_2}` in `S₁`.
-/

@[expose] public section

noncomputable section

open Complex Matrix Polynomial
open scoped Matrix

namespace Papers.arxiv_2211_16291

/-! ### 1. Minimality of Jordan Blocks, Importance Index, and Algorithm 3 -/

section ModalAlgorithm3

private lemma sigmaBlockDiag_transpose {k n : ℕ} {R : Type*} [Zero R]
    (r : Fin k → ℕ) (hsum : ∑ i, r i = n)
    (A : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R) :
    (Matrix.sigmaBlockDiag r hsum A)ᵀ = Matrix.sigmaBlockDiag r hsum (fun i ↦ (A i)ᵀ) := by
  ext a b
  let e := finSigmaFinEquiv.trans (finCongr hsum)
  obtain ⟨⟨i₁, a₁⟩, rfl⟩ := e.surjective a
  obtain ⟨⟨i₂, a₂⟩, rfl⟩ := e.surjective b
  by_cases hi : i₁ = i₂
  · subst hi
    change Matrix.sigmaBlockDiag r hsum A
        (Fin.cast hsum (finSigmaFinEquiv ⟨i₁, a₂⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨i₁, a₁⟩)) =
      Matrix.sigmaBlockDiag r hsum (fun i ↦ (A i)ᵀ)
        (Fin.cast hsum (finSigmaFinEquiv ⟨i₁, a₁⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨i₁, a₂⟩))
    rw [Matrix.sigmaBlockDiag_apply_same, Matrix.sigmaBlockDiag_apply_same]
    rfl
  · have hne : i₂ ≠ i₁ := Ne.symm hi
    change Matrix.sigmaBlockDiag r hsum A
        (Fin.cast hsum (finSigmaFinEquiv ⟨i₂, a₂⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨i₁, a₁⟩)) =
      Matrix.sigmaBlockDiag r hsum (fun i ↦ (A i)ᵀ)
        (Fin.cast hsum (finSigmaFinEquiv ⟨i₁, a₁⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨i₂, a₂⟩))
    rw [Matrix.sigmaBlockDiag_apply_ne r hsum A hne,
      Matrix.sigmaBlockDiag_apply_ne r hsum (fun i ↦ (A i)ᵀ) hi]

/-- Observability of a `sigmaBlockDiag` state-space realization descends to every block. -/
theorem isObservable_sigmaBlockDiag_blocks {K : Type*} [Field K] {k n : ℕ} {m : Type*}
    (r : Fin k → ℕ) (hsum : ∑ i, r i = n)
    {A : ∀ i, Matrix (Fin (r i)) (Fin (r i)) K}
    {C : ∀ i, Matrix m (Fin (r i)) K}
    (hobs : let e := finSigmaFinEquiv.trans (finCongr hsum)
      (Matrix.sigmaBlockDiag r hsum A).IsObservable
        (Matrix.of fun l b ↦ C (e.symm b).1 l (e.symm b).2)) :
    ∀ i : Fin k, (A i).IsObservable (C i) := by
  classical
  dsimp only at hobs
  let e := finSigmaFinEquiv.trans (finCongr hsum)
  let C_tot : Matrix m (Fin n) K := Matrix.of fun l b ↦ C (e.symm b).1 l (e.symm b).2
  rw [Matrix.isObservable_iff_forall_eq_zero] at hobs
  intro i
  rw [Matrix.isObservable_iff_forall_eq_zero]
  intro x hx
  let x_ext : Fin n → K := fun a ↦
    if h : (e.symm a).1 = i then x (Fin.cast (congrArg r h) (e.symm a).2) else 0
  have hx_ext_apply (j : Fin k) (a₂ : Fin (r j)) :
      x_ext (e ⟨j, a₂⟩) = if h : j = i then x (Fin.cast (congrArg r h) a₂) else 0 := by
    let g : (Σ q : Fin k, Fin (r q)) → K :=
      fun p ↦ if h : p.1 = i then x (Fin.cast (congrArg r h) p.2) else 0
    change g (e.symm (e ⟨j, a₂⟩)) = g ⟨j, a₂⟩
    rw [e.symm_apply_apply]
  have hx_mul : ∀ t : ℕ, (C_tot * (Matrix.sigmaBlockDiag r hsum A) ^ t) *ᵥ x_ext = 0 := by
    intro t
    rw [← Matrix.sigmaBlockDiag_pow]
    ext l
    change ∑ a : Fin n, (∑ b : Fin n, C_tot l b *
        Matrix.sigmaBlockDiag r hsum (fun j ↦ A j ^ t) b a) * x_ext a = 0
    have hinner_sigma (ia : Fin k) (a₂ : Fin (r ia)) :
        (∑ b : Fin n, C_tot l b *
            Matrix.sigmaBlockDiag r hsum (fun j ↦ A j ^ t) b (e ⟨ia, a₂⟩)) =
          ∑ b₁ : Fin (r ia), C ia l b₁ * (A ia ^ t) b₁ a₂ := by
      rw [← e.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single ia]
      · refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
        have hCb : C_tot l (e ⟨ia, b₁⟩) = C ia l b₁ :=
          sigma_of_apply hsum (fun q b ↦ C q l b) ia b₁
        have hMa : Matrix.sigmaBlockDiag r hsum (fun j ↦ A j ^ t) (e ⟨ia, b₁⟩)
            (e ⟨ia, a₂⟩) = (A ia ^ t) b₁ a₂ := by
          change Matrix.sigmaBlockDiag r hsum (fun j ↦ A j ^ t)
              (Fin.cast hsum (finSigmaFinEquiv ⟨ia, b₁⟩))
              (Fin.cast hsum (finSigmaFinEquiv ⟨ia, a₂⟩)) = _
          exact Matrix.sigmaBlockDiag_apply_same r hsum (fun j ↦ A j ^ t) ia b₁ a₂
        rw [hCb, hMa]
      · intro j₁ _ hj₁
        refine Finset.sum_eq_zero fun b₁ _ ↦ ?_
        have hMa : Matrix.sigmaBlockDiag r hsum (fun j ↦ A j ^ t) (e ⟨j₁, b₁⟩)
            (e ⟨ia, a₂⟩) = 0 := by
          change Matrix.sigmaBlockDiag r hsum (fun j ↦ A j ^ t)
              (Fin.cast hsum (finSigmaFinEquiv ⟨j₁, b₁⟩))
              (Fin.cast hsum (finSigmaFinEquiv ⟨ia, a₂⟩)) = 0
          exact Matrix.sigmaBlockDiag_apply_ne r hsum (fun j ↦ A j ^ t) hj₁ b₁ a₂
        rw [hMa, mul_zero]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    rw [← e.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single i]
    · have hcongr : ∀ a₂ : Fin (r i),
          (∑ b : Fin n, C_tot l b *
              Matrix.sigmaBlockDiag r hsum (fun j ↦ A j ^ t) b (e ⟨i, a₂⟩)) *
            x_ext (e ⟨i, a₂⟩) =
          (∑ b₁ : Fin (r i), C i l b₁ * (A i ^ t) b₁ a₂) * x a₂ := fun a₂ ↦ by
        rw [hinner_sigma i a₂, hx_ext_apply i a₂, dite_eq_left (rfl : i = i)]
        rfl
      simp_rw [hcongr]
      have hsum_i : (∑ a₂ : Fin (r i), (∑ b₁ : Fin (r i),
            C i l b₁ * (A i ^ t) b₁ a₂) * x a₂) = ((C i * A i ^ t) *ᵥ x) l := by
        simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]
      rw [hsum_i]
      exact congrFun (hx t) l
    · intro j _ hj
      refine Finset.sum_eq_zero fun a₂ _ ↦ ?_
      rw [hx_ext_apply j a₂, dite_eq_right hj, mul_zero]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  have hx_zero := hobs x_ext hx_mul
  ext a
  have ha := congrFun hx_zero (e ⟨i, a⟩)
  rw [Pi.zero_apply, hx_ext_apply i a, dite_eq_left (rfl : i = i)] at ha
  exact ha

/-- Controllability of a `sigmaBlockDiag` state-space realization descends to every block. -/
theorem isControllable_sigmaBlockDiag_blocks {K : Type*} [Field K] {k n : ℕ} {p : Type*}
    [Fintype p] (r : Fin k → ℕ) (hsum : ∑ i, r i = n)
    {A : ∀ i, Matrix (Fin (r i)) (Fin (r i)) K}
    {B : ∀ i, Matrix (Fin (r i)) p K}
    (hctrl : let e := finSigmaFinEquiv.trans (finCongr hsum)
      (Matrix.sigmaBlockDiag r hsum A).IsControllable
        (Matrix.of fun a j ↦ B (e.symm a).1 (e.symm a).2 j)) :
    ∀ i : Fin k, (A i).IsControllable (B i) := by
  intro i
  rw [Matrix.isControllable_iff_isObservable_transpose_field]
  dsimp only at hctrl
  rw [Matrix.isControllable_iff_isObservable_transpose_field, sigmaBlockDiag_transpose] at hctrl
  let e := finSigmaFinEquiv.trans (finCongr hsum)
  have heq : Matrix.of (fun l b ↦ (B (e.symm b).1)ᵀ l (e.symm b).2) =
      (Matrix.of fun a j ↦ B (e.symm a).1 (e.symm a).2 j)ᵀ := by
    ext l b; rfl
  have hBt : (Matrix.sigmaBlockDiag r hsum (fun j ↦ (A j)ᵀ)).IsObservable
      (Matrix.of fun l b ↦ (B (e.symm b).1)ᵀ l (e.symm b).2) := by
    rw [heq]
    exact hctrl
  exact @isObservable_sigmaBlockDiag_blocks K _ k n p r hsum (fun j ↦ (A j)ᵀ) (fun j ↦ (B j)ᵀ)
    hBt i

/-- **Jordan decomposition of a minimal controller (`arxiv.tex` Section 5.1, eq. (19)–(20))**:
any minimal real realization `(A_K, B_K, C_K)` is similar over `ℂ` to a block-diagonal
`Matrix.jordanNormalMatrix r μ hsum` with positive block sizes `0 < r i`, decomposing
`K(s) = ∑ i, C_i (s I - A_i)⁻¹ B_i` where every block `(A_i, B_i, C_i)` is controllable and
observable over `ℂ`. -/
theorem modal_jordan_decomposition {q m p : Type*} [Fintype q] [DecidableEq q]
    [Finite m] [Fintype p]
    {A_K : Matrix q q ℝ} {B_K : Matrix q p ℝ} {C_K : Matrix m q ℝ}
    (hctrl : A_K.IsControllable B_K) (hobs : A_K.IsObservable C_K) :
    let e_q := (Fintype.equivFin q).symm
    ∃ (k : ℕ) (r : Fin k → ℕ) (μ : Fin k → ℂ) (hsum : ∑ i, r i = Fintype.card q)
      (B_blk : ∀ i, Matrix (Fin (r i)) p ℂ) (C_blk : ∀ i, Matrix m (Fin (r i)) ℂ)
      (P : (Matrix (Fin (Fintype.card q)) (Fin (Fintype.card q)) ℂ)ˣ),
      (∀ i, 0 < r i) ∧
      P.val * (A_K.reindex e_q.symm e_q.symm).map Complex.ofRealHom * P.inv =
        Matrix.jordanNormalMatrix r μ hsum ∧
      (∀ i, (Matrix.upperJordanBlock (r i) (μ i)).IsControllable (B_blk i) ∧
        (Matrix.upperJordanBlock (r i) (μ i)).IsObservable (C_blk i)) ∧
      ratFuncRealToComplexMat (transferMatrix A_K B_K C_K) =
        ∑ i : Fin k, complexTransferMatrix (Matrix.upperJordanBlock (r i) (μ i))
          (B_blk i) (C_blk i) := by
  classical
  intro e_q
  let A_c : Matrix (Fin (Fintype.card q)) (Fin (Fintype.card q)) ℂ :=
    (A_K.reindex e_q.symm e_q.symm).map Complex.ofRealHom
  let B_c : Matrix (Fin (Fintype.card q)) p ℂ :=
    (B_K.reindex e_q.symm (Equiv.refl p)).map Complex.ofRealHom
  let C_c : Matrix m (Fin (Fintype.card q)) ℂ :=
    (C_K.reindex (Equiv.refl m) e_q.symm).map Complex.ofRealHom
  have hc_c : A_c.IsControllable B_c :=
    (Matrix.isControllable_map_iff Complex.ofRealHom _ _).mpr
      ((isControllable_reindex_iff e_q A_K B_K).mpr hctrl)
  have ho_c : A_c.IsObservable C_c :=
    (Matrix.isObservable_map_iff Complex.ofRealHom _ _).mpr
      ((isObservable_reindex_iff e_q A_K C_K).mpr hobs)
  obtain ⟨k, r, μ, hsum, hr_pos, P, hP⟩ := Matrix.exists_isSimilar_jordanNormalMatrix A_c
  let e_blk := finSigmaFinEquiv.trans (finCongr hsum)
  let B_J : Matrix (Fin (Fintype.card q)) p ℂ := P.val * B_c
  let C_J : Matrix m (Fin (Fintype.card q)) ℂ := C_c * P.inv
  let B_blk : ∀ i, Matrix (Fin (r i)) p ℂ :=
    fun i ↦ Matrix.of fun a j ↦ B_J (e_blk ⟨i, a⟩) j
  let C_blk : ∀ i, Matrix m (Fin (r i)) ℂ :=
    fun i ↦ Matrix.of fun l b ↦ C_J l (e_blk ⟨i, b⟩)
  have hP_unit : IsUnit P.val := P.isUnit
  have hPinv : P.inv = P.val⁻¹ := by
    have h1 : P.val * P.inv = 1 := P.val_inv
    have h2 : P.val⁻¹ * P.val = 1 :=
      Matrix.nonsing_inv_mul P.val ((Matrix.isUnit_iff_isUnit_det _).mp hP_unit)
    calc P.inv = 1 * P.inv := (Matrix.one_mul _).symm
      _ = (P.val⁻¹ * P.val) * P.inv := by rw [h2]
      _ = P.val⁻¹ * (P.val * P.inv) := Matrix.mul_assoc _ _ _
      _ = P.val⁻¹ := by rw [h1, Matrix.mul_one]
  have hJ_ctrl : (Matrix.jordanNormalMatrix r μ hsum).IsControllable B_J := by
    rw [← hP, Matrix.isControllable_iff_pbh]
    intro lam v hv heig hBv
    rw [Matrix.isControllable_iff_pbh] at hc_c
    let w : Fin (Fintype.card q) → ℂ := P.valᵀ *ᵥ v
    have hw_ne : w ≠ 0 := fun h0 ↦ hv (by
      have hpinv : P.invᵀ *ᵥ w = v := by
        dsimp only [w]
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, P.val_inv, Matrix.transpose_one,
          Matrix.one_mulVec]
      rw [← hpinv, h0, Matrix.mulVec_zero])
    have heig_w : A_cᵀ *ᵥ w = lam • w := by
      have h1 : (P.val * A_c * P.inv)ᵀ = P.invᵀ * A_cᵀ * P.valᵀ := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]
      have heig' : (P.invᵀ * A_cᵀ * P.valᵀ) *ᵥ v = lam • v := by
        rw [← h1]; exact heig
      have h2 := congrArg (fun u ↦ P.valᵀ *ᵥ u) heig'
      rw [Matrix.mulVec_smul] at h2
      have h3 : P.valᵀ *ᵥ ((P.invᵀ * A_cᵀ * P.valᵀ) *ᵥ v) = A_cᵀ *ᵥ w := by
        calc P.valᵀ *ᵥ ((P.invᵀ * A_cᵀ * P.valᵀ) *ᵥ v)
            = ((P.valᵀ * P.invᵀ) * A_cᵀ * P.valᵀ) *ᵥ v := by
              rw [Matrix.mulVec_mulVec]; simp only [Matrix.mul_assoc]
          _ = A_cᵀ *ᵥ w := by
              rw [← Matrix.transpose_mul, P.inv_val, Matrix.transpose_one, Matrix.one_mul,
                ← Matrix.mulVec_mulVec]
      exact h3.symm.trans h2
    have hBw : B_cᵀ *ᵥ w = 0 := by
      change B_cᵀ *ᵥ (P.valᵀ *ᵥ v) = 0
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul]
      exact hBv
    exact hc_c lam w hw_ne heig_w hBw
  have hJ_obs : (Matrix.jordanNormalMatrix r μ hsum).IsObservable C_J := by
    rw [← hP, Matrix.isObservable_iff_pbh]
    intro lam v hv heig hCv
    rw [Matrix.isObservable_iff_pbh] at ho_c
    let w : Fin (Fintype.card q) → ℂ := P.inv *ᵥ v
    have hw_ne : w ≠ 0 := fun h0 ↦ hv (by
      have hp : P.val *ᵥ w = v := by
        dsimp only [w]
        rw [Matrix.mulVec_mulVec, P.val_inv, Matrix.one_mulVec]
      rw [← hp, h0, Matrix.mulVec_zero])
    have heig_w : A_c *ᵥ w = lam • w := by
      have h2 := congrArg (fun u ↦ P.inv *ᵥ u) heig
      rw [Matrix.mulVec_smul] at h2
      have h3 : P.inv *ᵥ ((P.val * A_c * P.inv) *ᵥ v) = A_c *ᵥ w := by
        calc P.inv *ᵥ ((P.val * A_c * P.inv) *ᵥ v)
            = ((P.inv * P.val) * A_c * P.inv) *ᵥ v := by
              rw [Matrix.mulVec_mulVec]; simp only [Matrix.mul_assoc]
          _ = A_c *ᵥ w := by rw [P.inv_val, Matrix.one_mul, ← Matrix.mulVec_mulVec]
      exact h3.symm.trans h2
    have hCw : C_c *ᵥ w = 0 := by
      change C_c *ᵥ (P.inv *ᵥ v) = 0
      rw [Matrix.mulVec_mulVec]
      exact hCv
    exact ho_c lam w hw_ne heig_w hCw
  have hB_tot : B_J = Matrix.of fun a j ↦ B_blk (e_blk.symm a).1 (e_blk.symm a).2 j := by
    ext a j; simp [B_blk]
  have hC_tot : C_J = Matrix.of fun l b ↦ C_blk (e_blk.symm b).1 l (e_blk.symm b).2 := by
    ext l b; simp [C_blk]
  have hc_blk : ∀ i, (Matrix.upperJordanBlock (r i) (μ i)).IsControllable (B_blk i) := by
    refine isControllable_sigmaBlockDiag_blocks r hsum ?_
    change (Matrix.sigmaBlockDiag r hsum _).IsControllable
      (Matrix.of fun a j ↦ B_blk (e_blk.symm a).1 (e_blk.symm a).2 j)
    rw [← hB_tot]
    exact hJ_ctrl
  have ho_blk : ∀ i, (Matrix.upperJordanBlock (r i) (μ i)).IsObservable (C_blk i) := by
    refine isObservable_sigmaBlockDiag_blocks r hsum ?_
    change (Matrix.sigmaBlockDiag r hsum _).IsObservable
      (Matrix.of fun l b ↦ C_blk (e_blk.symm b).1 l (e_blk.symm b).2)
    rw [← hC_tot]
    exact hJ_obs
  refine ⟨k, r, μ, hsum, B_blk, C_blk, P, hr_pos, hP, fun i ↦ ⟨hc_blk i, ho_blk i⟩, ?_⟩
  rw [ratFuncRealToComplex_transferMatrix_matrix,
    ← complexTransferMatrix_reindex_eq e_q (A_K.map Complex.ofRealHom) (B_K.map Complex.ofRealHom)
      (C_K.map Complex.ofRealHom)]
  change complexTransferMatrix A_c B_c C_c = _
  rw [← complexTransferMatrix_conj A_c B_c C_c hP_unit, ← hPinv]
  change complexTransferMatrix (P.val * A_c * P.inv) B_J C_J = _
  rw [hP, Matrix.jordanNormalMatrix_def, hB_tot, hC_tot]
  exact complexTransferMatrix_sigmaBlockDiag r hsum _ B_blk C_blk

/-- **Mode importance index** `d_i` (`arxiv.tex` Section 5.1, eq. (20)):
for a Jordan block `(upperJordanBlock r μ, B_i, C_i)`, equals
`‖C_i (s I - A_i)⁻¹ B_i‖_{H_∞}` when `(μ).re < 0` and `‖C_i A_i⁻¹ B_i‖_2` otherwise. -/
def modalModeImportance {m p : Type*} [Fintype m] [Fintype p] [DecidableEq p]
    (r : ℕ) (μ : ℂ) (B_i : Matrix (Fin r) p ℂ) (C_i : Matrix m (Fin r) ℂ) : ℝ :=
  if μ.re < 0 then
    complexHInfNorm (complexTransferMatrix (Matrix.upperJordanBlock r μ) B_i C_i)
  else
    matrixOpNorm (C_i * (Matrix.upperJordanBlock r μ)⁻¹ * B_i)

theorem modalModeImportance_def {m p : Type*} [Fintype m] [Fintype p] [DecidableEq p]
    (r : ℕ) (μ : ℂ) (B_i : Matrix (Fin r) p ℂ) (C_i : Matrix m (Fin r) ℂ) :
    modalModeImportance r μ B_i C_i =
      if μ.re < 0 then
        complexHInfNorm (complexTransferMatrix (Matrix.upperJordanBlock r μ) B_i C_i)
      else
        matrixOpNorm (C_i * (Matrix.upperJordanBlock r μ)⁻¹ * B_i) :=
  rfl

/-- **`arxiv.tex` Algorithm 3** (`algorithm:modal_truncation`):
given a minimal controller realization `(A_K, B_K, C_K)` and truncation count `r_red`, decomposes
`K` into controllable/observable Jordan blocks `G_i = C_i (s I - A_i)⁻¹ B_i`, ranks the blocks by
`d_i := modalModeImportance ...` via `Tuple.sort`, truncates the `r_red` smallest modes `S_drop`,
and outputs `K_r,ℂ := ∑ i ∉ S_drop, G_i` and `Δ_ℂ := ∑ i ∈ S_drop, G_i` with `K_ℂ = K_r,ℂ + Δ_ℂ`. -/
theorem algorithm_modal_truncation {q m p : Type*} [Fintype q] [DecidableEq q]
    [Fintype m] [Fintype p] [DecidableEq p]
    {A_K : Matrix q q ℝ} {B_K : Matrix q p ℝ} {C_K : Matrix m q ℝ}
    (hctrl : A_K.IsControllable B_K) (hobs : A_K.IsObservable C_K)
    (r_red : ℕ) :
    ∃ (k : ℕ) (r : Fin k → ℕ) (μ : Fin k → ℂ)
      (B_blk : ∀ i, Matrix (Fin (r i)) p ℂ) (C_blk : ∀ i, Matrix m (Fin (r i)) ℂ)
      (τ : Equiv.Perm (Fin k)),
      (∀ i, 0 < r i) ∧ ∑ i, r i = Fintype.card q ∧
      (∀ i, (Matrix.upperJordanBlock (r i) (μ i)).IsControllable (B_blk i) ∧
        (Matrix.upperJordanBlock (r i) (μ i)).IsObservable (C_blk i)) ∧
      let d : Fin k → ℝ := fun i ↦ modalModeImportance (r i) (μ i) (B_blk i) (C_blk i)
      let S_drop : Finset (Fin k) := Finset.univ.filter fun i ↦ (τ.symm i : ℕ) < r_red
      let K_r_c : Matrix m p (RatFunc ℂ) :=
        ∑ i ∈ S_dropᶜ, complexTransferMatrix (Matrix.upperJordanBlock (r i) (μ i))
          (B_blk i) (C_blk i)
      let Δ_c : Matrix m p (RatFunc ℂ) :=
        ∑ i ∈ S_drop, complexTransferMatrix (Matrix.upperJordanBlock (r i) (μ i))
          (B_blk i) (C_blk i)
      Monotone (d ∘ τ) ∧
      (∀ i ∈ S_drop, ∀ j ∉ S_drop, d i ≤ d j) ∧
      (r_red ≤ k → S_drop.card = r_red ∧ S_dropᶜ.card = k - r_red) ∧
      ratFuncRealToComplexMat (transferMatrix A_K B_K C_K) = K_r_c + Δ_c := by
  classical
  obtain ⟨k, r, μ, hsum, B_blk, C_blk, P, hr_pos, _, hmin, hK_sum⟩ :=
    modal_jordan_decomposition hctrl hobs
  let d : Fin k → ℝ := fun i ↦ modalModeImportance (r i) (μ i) (B_blk i) (C_blk i)
  let τ : Equiv.Perm (Fin k) := Tuple.sort d
  have hmono : Monotone (d ∘ τ) := Tuple.monotone_sort d
  let S_drop : Finset (Fin k) := Finset.univ.filter fun i ↦ (τ.symm i : ℕ) < r_red
  refine ⟨k, r, μ, B_blk, C_blk, τ, hr_pos, hsum, hmin, hmono, ?_, ?_, ?_⟩
  · intro i hi j hj
    have hi_lt : (τ.symm i : ℕ) < r_red := (Finset.mem_filter.mp hi).2
    have hj_ge : r_red ≤ (τ.symm j : ℕ) := by
      rw [Finset.mem_filter] at hj
      have : ¬ (τ.symm j : ℕ) < r_red := fun h ↦ hj ⟨Finset.mem_univ j, h⟩
      omega
    have hle : τ.symm i ≤ τ.symm j := Fin.le_def.mpr (le_trans hi_lt.le hj_ge)
    simpa [Function.comp_apply] using hmono hle
  · intro hrk
    have hbij : Finset.image τ (Finset.univ.filter fun a : Fin k ↦ (a : ℕ) < r_red) = S_drop := by
      ext i
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S_drop]
      exact ⟨fun ⟨a, ha, ha_eq⟩ ↦ by rw [← ha_eq, τ.symm_apply_apply]; exact ha,
        fun hi ↦ ⟨τ.symm i, hi, τ.apply_symm_apply i⟩⟩
    have hcard_fin : (Finset.univ.filter fun a : Fin k ↦ (a : ℕ) < r_red).card = r_red := by
      have himg : (Finset.image (fun x : Fin r_red ↦ (⟨x.1, lt_of_lt_of_le x.2 hrk⟩ : Fin k))
          Finset.univ) = Finset.univ.filter fun a : Fin k ↦ (a : ℕ) < r_red := by
        ext a
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
        exact ⟨fun ⟨x, hx⟩ ↦ by rw [← hx]; exact x.2, fun ha ↦ ⟨⟨a.1, ha⟩, Fin.ext rfl⟩⟩
      rw [← himg, Finset.card_image_of_injective _ (fun x y h ↦ Fin.ext (Fin.mk.inj h)),
        Finset.card_fin]
    have hS_card : S_drop.card = r_red := by
      rw [← hbij, Finset.card_image_of_injective _ τ.injective, hcard_fin]
    have hSc_card : S_dropᶜ.card = k - r_red := by
      rw [Finset.card_compl, Fintype.card_fin, hS_card]
    exact ⟨hS_card, hSc_card⟩
  · rw [hK_sum, add_comm]
    exact (Finset.sum_add_sum_compl S_drop _).symm

/-- Every Jordan eigenvalue of a Hurwitz-stable real matrix satisfies `μ.re < 0`, so every mode in
`algorithm_modal_truncation` uses the `H_∞` norm branch of `modalModeImportance`. -/
theorem hurwitz_jordan_eigenvalues_re_neg {q : Type*} [Fintype q] [DecidableEq q]
    {A : Matrix q q ℝ} (hA : A.IsHurwitzStable) {k : ℕ} {r : Fin k → ℕ} {μ : Fin k → ℂ}
    {hsum : ∑ i, r i = Fintype.card q} (hr : ∀ i, 0 < r i)
    {P : (Matrix (Fin (Fintype.card q)) (Fin (Fintype.card q)) ℂ)ˣ}
    (hJ : P.val * (A.reindex (Fintype.equivFin q) (Fintype.equivFin q)).map
        Complex.ofRealHom * P.inv = Matrix.jordanNormalMatrix r μ hsum) :
    ∀ i : Fin k, (μ i).re < 0 := by
  classical
  set e_q := (Fintype.equivFin q).symm
  set A_c := (A.reindex e_q.symm e_q.symm).map Complex.ofRealHom
  have hsim : Matrix.IsSimilar A_c (Matrix.jordanNormalMatrix r μ hsum) := ⟨P, hJ⟩
  intro i
  have heig : Module.End.HasEigenvalue (Matrix.jordanNormalMatrix r μ hsum).mulVecLin (μ i) :=
    (Matrix.hasEigenvalue_jordanNormalMatrix_iff r μ hsum hr (μ i)).mpr ⟨i, rfl⟩
  rw [← hsim.hasEigenvalue_iff (μ i)] at heig
  obtain ⟨v, hv⟩ := heig.exists_hasEigenvector
  have hv_ne : v ≠ 0 := hv.2
  have hv_mul : ((A.reindex e_q.symm e_q.symm).map (algebraMap ℝ ℂ)) *ᵥ v = μ i • v :=
    Module.End.mem_eigenspace_iff.mp hv.1
  have hA_re : (A.reindex e_q.symm e_q.symm).IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_iff, Matrix.charpoly_reindex]
    exact Matrix.isHurwitzStable_iff.mp hA
  exact (Matrix.isHurwitzStable_iff_forall_eigenvector _).mp hA_re (μ i) v hv_ne hv_mul

end ModalAlgorithm3

/-! ### 3. Repaired Corollary 2 (`arxiv.tex` Section 5.1 Corollary 2) -/

section RepairedCorollary2

/-- **Repaired `arxiv.tex` Section 5.1 Corollary 2** (`corollary:modal_truncation_stable_unstable`,
multiplicative threshold `‖(I - G K)⁻¹ G‖_{H_∞} ‖Δ‖_{H_∞} < 1`, handling `X = 0` without
reciprocal division): given a minimal controller `(A_K, B_K, C_K)` internally stabilizing
`(A, B, C)`, a stable/unstable separation `K = K_< + K_≥` into Hurwitz-stable `K_<` and
closed-RHP `K_≥`, and a Hurwitz-stable reduced realization `(A_{<,r}, B_{<,r}, C_{<,r})` of
`K_{<,r}` satisfying `‖(I - G K)⁻¹ G‖_{H_∞} ‖K_< - K_{<,r}‖_{H_∞} < 1`, the controller
`K_r := K_{<,r} + K_≥` internally stabilizes `(A, B, C)` and satisfies
`J(K_r) ≤ (1 - ‖X‖_{H_∞} ‖Δ‖_{H_∞})⁻² (J(K) + S₁ + S₂)` with the repaired factor `2` in front
of `‖Δ‖_{H_2}` in `S₁`. -/
theorem corollary_modal_truncation_stable_unstable_of_mul_lt_one
    {n q n_lt n_ge n_r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q]
    [Fintype n_lt] [DecidableEq n_lt] [Fintype n_ge] [DecidableEq n_ge]
    [Fintype n_r] [DecidableEq n_r] [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {A_K : Matrix q q ℝ} {B_K : Matrix q p ℝ} {C_K : Matrix m q ℝ}
    {A_lt : Matrix n_lt n_lt ℝ} {B_lt : Matrix n_lt p ℝ} {C_lt : Matrix m n_lt ℝ}
    {A_ge : Matrix n_ge n_ge ℝ} {B_ge : Matrix n_ge p ℝ} {C_ge : Matrix m n_ge ℝ}
    {A_lt_r : Matrix n_r n_r ℝ} {B_lt_r : Matrix n_r p ℝ} {C_lt_r : Matrix m n_r ℝ}
    (hstab : IsInternallyStabilizing A B C A_K B_K C_K)
    (hK_split : transferMatrix A_K B_K C_K =
      transferMatrix A_lt B_lt C_lt + transferMatrix A_ge B_ge C_ge)
    (hAlt_hurw : A_lt.IsHurwitzStable)
    (hAge_ctrl : A_ge.IsControllable B_ge) (hAge_obs : A_ge.IsObservable C_ge)
    (hAltr_hurw : A_lt_r.IsHurwitzStable)
    (hmul_lt : hInfNorm ((1 - transferMatrix A B C * transferMatrix A_K B_K C_K)⁻¹ *
        transferMatrix A B C) *
      hInfNorm (transferMatrix A_lt B_lt C_lt - transferMatrix A_lt_r B_lt_r C_lt_r) < 1) :
    let G := transferMatrix A B C
    let K := transferMatrix A_K B_K C_K
    let A_Kr := Matrix.fromBlocks A_lt_r 0 0 A_ge
    let B_Kr := Matrix.fromRows B_lt_r B_ge
    let C_Kr := Matrix.fromCols C_lt_r C_ge
    let K_r := transferMatrix A_Kr B_Kr C_Kr
    let Y := (1 - G * K)⁻¹
    let X := Y * G
    let Δ := K_r - K
    let S₁ := 2 * hInfNorm Δ * h2Norm X * h2Norm (X * K) +
      2 * h2Norm Δ * (h2Norm (K * Y) * hInfNorm Y + h2Norm (K * X) * hInfNorm X) *
        (1 + hInfNorm (K * X))
    let S₂ := hInfNorm Δ ^ 2 * h2Norm X ^ 2 +
      h2Norm Δ ^ 2 * (hInfNorm Y ^ 2 + hInfNorm X ^ 2) * (1 + hInfNorm (K * X)) ^ 2
    IsInternallyStabilizing A B C A_Kr B_Kr C_Kr ∧
      lqgCost G K_r ≤ (1 - hInfNorm X * hInfNorm Δ)⁻¹ ^ 2 * (lqgCost G K + S₁ + S₂) := by
  have hKr_stab : (Matrix.fromBlocks A_lt_r 0 0 A_ge).IsContinuousStabilizable
      (Matrix.fromRows B_lt_r B_ge) :=
    isContinuousStabilizable_fromBlocks_diag_of_hurwitz_left B_lt_r hAltr_hurw
      hAge_ctrl.isContinuousStabilizable
  have hKr_det : (Matrix.fromBlocks A_lt_r 0 0 A_ge).IsContinuousDetectable
      (Matrix.fromCols C_lt_r C_ge) :=
    isContinuousDetectable_fromBlocks_diag_of_hurwitz_left C_lt_r hAltr_hurw
      hAge_obs.isContinuousDetectable
  have hKr_split : transferMatrix (Matrix.fromBlocks A_lt_r 0 0 A_ge)
      (Matrix.fromRows B_lt_r B_ge) (Matrix.fromCols C_lt_r C_ge) =
      transferMatrix A_lt_r B_lt_r C_lt_r + transferMatrix A_ge B_ge C_ge :=
    transferMatrix_fromBlocks_diag A_lt_r A_ge B_lt_r B_ge C_lt_r C_ge
  have hΔ_eq : transferMatrix (Matrix.fromBlocks A_lt_r 0 0 A_ge)
      (Matrix.fromRows B_lt_r B_ge) (Matrix.fromCols C_lt_r C_ge) -
      transferMatrix A_K B_K C_K =
      -(transferMatrix A_lt B_lt C_lt - transferMatrix A_lt_r B_lt_r C_lt_r) := by
    rw [hKr_split, hK_split]
    abel
  have hΔ_rhinf : MemRHInf (transferMatrix (Matrix.fromBlocks A_lt_r 0 0 A_ge)
      (Matrix.fromRows B_lt_r B_ge) (Matrix.fromCols C_lt_r C_ge) -
      transferMatrix A_K B_K C_K) := by
    rw [hΔ_eq]
    exact memRHInf_neg (memRH2_sub (memRH2_transferMatrix_of_isHurwitzStable _ _ _ hAlt_hurw)
      (memRH2_transferMatrix_of_isHurwitzStable _ _ _ hAltr_hurw)).memRHInf
  have hmul_prod_lt : hInfNorm ((1 - transferMatrix A B C * transferMatrix A_K B_K C_K)⁻¹ *
        transferMatrix A B C) *
      hInfNorm (transferMatrix (Matrix.fromBlocks A_lt_r 0 0 A_ge)
        (Matrix.fromRows B_lt_r B_ge) (Matrix.fromCols C_lt_r C_ge) -
        transferMatrix A_K B_K C_K) < 1 := by
    rwa [hΔ_eq, hInfNorm_neg]
  exact theorem_stable_K_truncation_result_of_mul_lt_one hstab hKr_stab hKr_det hΔ_rhinf
    hmul_prod_lt

/-- **Repaired `arxiv.tex` Section 5.1 Corollary 2** (`corollary:modal_truncation_stable_unstable`):
given a minimal controller `(A_K, B_K, C_K)` internally stabilizing `(A, B, C)`, a stable/unstable
separation `K = K_< + K_≥` into Hurwitz-stable `K_<` and closed-RHP `K_≥`, and a
Hurwitz-stable reduced realization `(A_{<,r}, B_{<,r}, C_{<,r})` of `K_{<,r}` (e.g., from modal
truncation of `K_<`) satisfying `‖K_< - K_{<,r}‖_{H_∞} < 1 / ‖(I - G K)⁻¹ G‖_{H_∞}`, the
controller `K_r := K_{<,r} + K_≥` internally stabilizes `(A, B, C)` and satisfies
`J(K_r) ≤ (1 - ‖X‖_{H_∞} ‖Δ‖_{H_∞})⁻² (J(K) + S₁ + S₂)` with the repaired factor `2` in front
of `‖Δ‖_{H_2}` in `S₁`. -/
theorem corollary_modal_truncation_stable_unstable
    {n q n_lt n_ge n_r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q]
    [Fintype n_lt] [DecidableEq n_lt] [Fintype n_ge] [DecidableEq n_ge]
    [Fintype n_r] [DecidableEq n_r] [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {A_K : Matrix q q ℝ} {B_K : Matrix q p ℝ} {C_K : Matrix m q ℝ}
    {A_lt : Matrix n_lt n_lt ℝ} {B_lt : Matrix n_lt p ℝ} {C_lt : Matrix m n_lt ℝ}
    {A_ge : Matrix n_ge n_ge ℝ} {B_ge : Matrix n_ge p ℝ} {C_ge : Matrix m n_ge ℝ}
    {A_lt_r : Matrix n_r n_r ℝ} {B_lt_r : Matrix n_r p ℝ} {C_lt_r : Matrix m n_r ℝ}
    (hstab : IsInternallyStabilizing A B C A_K B_K C_K)
    (hK_split : transferMatrix A_K B_K C_K =
      transferMatrix A_lt B_lt C_lt + transferMatrix A_ge B_ge C_ge)
    (hAlt_hurw : A_lt.IsHurwitzStable)
    (hAge_ctrl : A_ge.IsControllable B_ge) (hAge_obs : A_ge.IsObservable C_ge)
    (hAltr_hurw : A_lt_r.IsHurwitzStable)
    (hdelta_lt : hInfNorm (transferMatrix A_lt B_lt C_lt - transferMatrix A_lt_r B_lt_r C_lt_r) <
      (hInfNorm ((1 - transferMatrix A B C * transferMatrix A_K B_K C_K)⁻¹ *
        transferMatrix A B C))⁻¹) :
    let G := transferMatrix A B C
    let K := transferMatrix A_K B_K C_K
    let A_Kr := Matrix.fromBlocks A_lt_r 0 0 A_ge
    let B_Kr := Matrix.fromRows B_lt_r B_ge
    let C_Kr := Matrix.fromCols C_lt_r C_ge
    let K_r := transferMatrix A_Kr B_Kr C_Kr
    let Y := (1 - G * K)⁻¹
    let X := Y * G
    let Δ := K_r - K
    let S₁ := 2 * hInfNorm Δ * h2Norm X * h2Norm (X * K) +
      2 * h2Norm Δ * (h2Norm (K * Y) * hInfNorm Y + h2Norm (K * X) * hInfNorm X) *
        (1 + hInfNorm (K * X))
    let S₂ := hInfNorm Δ ^ 2 * h2Norm X ^ 2 +
      h2Norm Δ ^ 2 * (hInfNorm Y ^ 2 + hInfNorm X ^ 2) * (1 + hInfNorm (K * X)) ^ 2
    IsInternallyStabilizing A B C A_Kr B_Kr C_Kr ∧
      lqgCost G K_r ≤ (1 - hInfNorm X * hInfNorm Δ)⁻¹ ^ 2 * (lqgCost G K + S₁ + S₂) := by
  have hΔ_rhinf : MemRHInf (transferMatrix A_lt B_lt C_lt - transferMatrix A_lt_r B_lt_r C_lt_r) :=
    (memRH2_sub (memRH2_transferMatrix_of_isHurwitzStable _ _ _ hAlt_hurw)
      (memRH2_transferMatrix_of_isHurwitzStable _ _ _ hAltr_hurw)).memRHInf
  have hΔ_nn : 0 ≤ hInfNorm (transferMatrix A_lt B_lt C_lt -
      transferMatrix A_lt_r B_lt_r C_lt_r) := hInfNorm_nonneg hΔ_rhinf.memRLInf
  have hX_pos : 0 < hInfNorm ((1 - transferMatrix A B C * transferMatrix A_K B_K C_K)⁻¹ *
      transferMatrix A B C) := inv_pos.mp (lt_of_le_of_lt hΔ_nn hdelta_lt)
  have hmul_lt : hInfNorm ((1 - transferMatrix A B C * transferMatrix A_K B_K C_K)⁻¹ *
      transferMatrix A B C) *
      hInfNorm (transferMatrix A_lt B_lt C_lt - transferMatrix A_lt_r B_lt_r C_lt_r) < 1 :=
    (mul_lt_mul_of_pos_left hdelta_lt hX_pos).trans_eq (mul_inv_cancel₀ hX_pos.ne')
  exact corollary_modal_truncation_stable_unstable_of_mul_lt_one hstab hK_split hAlt_hurw
    hAge_ctrl hAge_obs hAltr_hurw hmul_lt

end RepairedCorollary2

end Papers.arxiv_2211_16291
