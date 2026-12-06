module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongdong Liu, Ting Hu, and Xifu Liu,
   "Restarted Nonnegativity Preserving Tensor Splitting Methods via Relaxed Anderson
   Acceleration for Solving Multi-linear Systems", arXiv:2211.10857v2,
   https://arxiv.org/abs/2211.10857v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Papers.arxiv_2211_10857.Algorithm

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Fintype.Perm

/-!
# Semi-Symmetrization, Fréchet Derivatives, and $C^2$ Smoothness of $g_{\mathcal{E}}$

Formalization of the tensor semi-symmetrization and Jacobian calculus from Section 4 of
*Restarted Nonnegativity Preserving Tensor Splitting Methods via Relaxed Anderson Acceleration
for Solving Multilinear Systems* (`arXiv:2211.10857`):

- Semi-symmetrization $\overline{\mathcal{A}}$ in the last $l - 1$ modes (`semiSymmetrize`) and
  invariance $\mathcal{A}\mathbf{x}^{l-1} = \overline{\mathcal{A}}\mathbf{x}^{l-1}$
  (`contract_semiSymmetrize`).
- $(l - 2)$-mode matrix contraction $\mathcal{A}\mathbf{x}^{l-2}$ (`contractMat`) and exact
  Fréchet derivative
  $D(\mathcal{A}\mathbf{x}^{l-1}) = (l - 1)\overline{\mathcal{A}}\mathbf{x}^{l-2}$
  (`hasFDerivAt_contract`).
- Exact Jacobian formulas $\nabla g_{\mathcal{E}}(\mathbf{x}) =
  (\mathcal{E} g_{\mathcal{E}}(\mathbf{x})^{[l-2]})^{-1} \overline{\mathcal{F}} \mathbf{x}^{l-2}$
  and $\nabla f_{\mathcal{E}}(\mathbf{x}) = \nabla g_{\mathcal{E}}(\mathbf{x}) - I$
  (`hasFDerivAt_tsmStep`, `hasFDerivAt_tsmResidual`, Lemma 4.4 (iii)), and
  `ContDiffOn ℝ 2` smoothness of $g_{\mathcal{E}}$ on $\mathbb{R}_{++}^n$
  (`contDiffOn_tsmStep_posOrthant`).

## Source correspondence

- Semi-symmetrization (`anderson.tex`, Section 4):
  `semiSymmetrize`, `contract_semiSymmetrize`, `contractMat`, `hasFDerivAt_contract`.
- Lemma 4.4 (iii)–(iv) (`anderson.tex`, Section 4, lines 359–368):
  `tsmStepJacMat`, `hasFDerivAt_tsmStep`, `hasFDerivAt_tsmResidual`,
  `contDiffOn_tsmStep_posOrthant`.
-/

public section

namespace Papers.arxiv_2211_10857

open scoped BigOperators Matrix Topology
open Filter Hypermatrix

/-! ### 1. Semi-symmetrization and (l - 2)-mode matrix contraction -/

section SemiSymmetrization

/-- Semi-symmetrization $\overline{\mathcal{A}}$ of an order-$(m + 2)$ tensor $\mathcal{A}$ in
its last $m + 1$ indices:
$$\overline{a}_{i i_2 \cdots i_{m+2}} = \frac{1}{(m + 1)!}
\sum_{\sigma \in S_{m+1}} a_{i i_{\sigma(2)} \cdots i_{\sigma(m+2)}}.$$ -/
@[nolint defsWithUnderscore]
noncomputable def semiSymmetrize {m n : ℕ} (A : Hypermatrix (m + 2) (Fin n) ℝ) :
    Hypermatrix (m + 2) (Fin n) ℝ :=
  fun idx ↦
    (((m + 1).factorial : ℝ))⁻¹ *
      ∑ σ : Equiv.Perm (Fin (m + 1)), A (Fin.cons (idx 0) (Fin.tail idx ∘ σ))

/-- Definitional unfolding of `semiSymmetrize`. -/
lemma semiSymmetrize_def {m n : ℕ} (A : Hypermatrix (m + 2) (Fin n) ℝ) :
    semiSymmetrize A = fun idx ↦
      (((m + 1).factorial : ℝ))⁻¹ *
        ∑ σ : Equiv.Perm (Fin (m + 1)), A (Fin.cons (idx 0) (Fin.tail idx ∘ σ)) := by
  rfl

/-- Entrywise evaluation of `semiSymmetrize`. -/
@[simp, grind =]
lemma semiSymmetrize_apply {m n : ℕ} (A : Hypermatrix (m + 2) (Fin n) ℝ)
    (idx : Fin (m + 2) → Fin n) :
    semiSymmetrize A idx =
      (((m + 1).factorial : ℝ))⁻¹ *
        ∑ σ : Equiv.Perm (Fin (m + 1)), A (Fin.cons (idx 0) (Fin.tail idx ∘ σ)) := by
  rfl

/-- Semi-symmetrization leaves $(m + 1)$-fold vector contraction invariant:
$\overline{\mathcal{A}}\mathbf{x}^{m+1} = \mathcal{A}\mathbf{x}^{m+1}$. -/
theorem contract_semiSymmetrize {m n : ℕ} (A : Hypermatrix (m + 2) (Fin n) ℝ) (x : Fin n → ℝ) :
    contract (semiSymmetrize A) x = contract A x := by
  ext i
  simp only [contract_apply_succ, semiSymmetrize, Fin.cons_zero, Fin.tail_cons, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  have hperm : ∀ σ : Equiv.Perm (Fin (m + 1)),
      (∑ t : Fin (m + 1) → Fin n,
        (((m + 1).factorial : ℝ))⁻¹ * A (Fin.cons i (t ∘ σ)) * ∏ s : Fin (m + 1), x (t s)) =
      (((m + 1).factorial : ℝ))⁻¹ *
        ∑ t : Fin (m + 1) → Fin n, A (Fin.cons i t) * ∏ s : Fin (m + 1), x (t s) := by
    intro σ
    rw [Finset.mul_sum]
    let e : (Fin (m + 1) → Fin n) ≃ (Fin (m + 1) → Fin n) :=
      { toFun := fun t ↦ t ∘ σ.symm
        invFun := fun t ↦ t ∘ σ
        left_inv := fun t ↦ funext fun s ↦ by simp
        right_inv := fun t ↦ funext fun s ↦ by simp }
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hprod : (∏ s : Fin (m + 1), x (t (σ.symm s))) = ∏ s : Fin (m + 1), x (t s) :=
      Equiv.prod_comp σ.symm (fun s ↦ x (t s))
    have hcomp : (t ∘ σ.symm) ∘ σ = t := funext fun s ↦ by simp
    dsimp only [e, Equiv.coe_fn_mk]
    rw [hcomp]
    simp only [Function.comp_apply]
    rw [hprod]
    ring
  simp_rw [hperm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  have hfact : (((m + 1).factorial : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hfact]

/-- Semi-symmetrization is invariant under permuting the last $m + 1$ indices. -/
theorem semiSymmetrize_perm_tail {m n : ℕ} (A : Hypermatrix (m + 2) (Fin n) ℝ)
    (i : Fin n) (t : Fin (m + 1) → Fin n) (τ : Equiv.Perm (Fin (m + 1))) :
    semiSymmetrize A (Fin.cons i (t ∘ τ)) = semiSymmetrize A (Fin.cons i t) := by
  simp only [semiSymmetrize, Fin.cons_zero, Fin.tail_cons]
  congr 1
  have hcomp : ∀ σ : Equiv.Perm (Fin (m + 1)), (t ∘ τ) ∘ σ = t ∘ ⇑(τ * σ) := fun σ ↦
    funext fun s ↦ by simp
  simp_rw [hcomp]
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ ↦ A (Fin.cons i (t ∘ σ)))

/-- Entrywise nonnegativity is preserved by `semiSymmetrize`. -/
theorem IsNonneg.semiSymmetrize {m n : ℕ} {A : Hypermatrix (m + 2) (Fin n) ℝ}
    (hA : A.IsNonneg) : (semiSymmetrize A).IsNonneg := fun idx ↦
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ hA _)

/-- Mode-$1$ matrix multiplication commutes with `semiSymmetrize`. -/
theorem mode1Mul_semiSymmetrize {m n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (A : Hypermatrix (m + 2) (Fin n) ℝ) :
    mode1Mul M (semiSymmetrize A) = semiSymmetrize (mode1Mul M A) := by
  ext idx
  simp only [mode1Mul_def, semiSymmetrize, Fin.cons_zero, Fin.tail_cons, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Semi-symmetrization fixes `unitTensor (m + 2) (Fin n)` since it is already symmetric. -/
@[simp]
theorem semiSymmetrize_unitTensor {m n : ℕ} :
    semiSymmetrize (unitTensor (m + 2) (Fin n) : Hypermatrix (m + 2) (Fin n) ℝ) =
      unitTensor (m + 2) (Fin n) := by
  ext idx
  rw [semiSymmetrize_apply]
  have hterm : ∀ σ : Equiv.Perm (Fin (m + 1)),
      (unitTensor (m + 2) (Fin n) (Fin.cons (idx 0) (Fin.tail idx ∘ σ)) : ℝ) =
        unitTensor (m + 2) (Fin n) idx := fun σ ↦ by
    let τ : Equiv.Perm (Fin (m + 2)) :=
      { toFun := Fin.cases 0 (fun s ↦ (σ s).succ)
        invFun := Fin.cases 0 (fun s ↦ (σ.symm s).succ)
        left_inv := fun j ↦ Fin.cases rfl (fun s ↦ by simp) j
        right_inv := fun j ↦ Fin.cases rfl (fun s ↦ by simp) j }
    have hcomp : Fin.cons (idx 0) (Fin.tail idx ∘ σ) = idx ∘ τ := by
      ext j; refine Fin.cases rfl (fun s ↦ rfl) j
    rw [hcomp]
    exact isSymmetric_unitTensor (m + 2) (Fin n) τ idx
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  have hfact : (((m + 1).factorial : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hfact]

/-- The $m$-fold matrix contraction $(\mathcal{A}\mathbf{x}^m)_{i_1, i_2} =
\sum_{t : \mathrm{Fin}\,m \to \mathrm{Fin}\,n} a_{i_1 i_2 t_0 \cdots t_{m-1}} \prod_{s} x(t_s)$
of an order-$(m + 2)$ tensor $\mathcal{A}$. -/
@[nolint defsWithUnderscore]
def contractMat {m n : ℕ} (A : Hypermatrix (m + 2) (Fin n) ℝ) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i₁ i₂ ↦
    ∑ t : Fin m → Fin n, A (Fin.cons i₁ (Fin.cons i₂ t)) * ∏ s : Fin m, x (t s)

/-- Definitional unfolding of `contractMat`. -/
lemma contractMat_def {m n : ℕ} (A : Hypermatrix (m + 2) (Fin n) ℝ) (x : Fin n → ℝ) :
    contractMat A x = Matrix.of fun i₁ i₂ ↦
      ∑ t : Fin m → Fin n, A (Fin.cons i₁ (Fin.cons i₂ t)) * ∏ s : Fin m, x (t s) := by
  rfl

/-- Entrywise evaluation of `contractMat`. -/
@[simp, grind =]
lemma contractMat_apply {m n : ℕ} (A : Hypermatrix (m + 2) (Fin n) ℝ) (x : Fin n → ℝ)
    (i₁ i₂ : Fin n) :
    contractMat A x i₁ i₂ =
      ∑ t : Fin m → Fin n, A (Fin.cons i₁ (Fin.cons i₂ t)) * ∏ s : Fin m, x (t s) := by
  rfl

/-- Multiplying `contractMat A x` by `x` recovers `contract A x`. -/
theorem contractMat_mulVec {m n : ℕ} (A : Hypermatrix (m + 2) (Fin n) ℝ) (x : Fin n → ℝ) :
    contractMat A x *ᵥ x = contract A x := by
  ext i₁
  simp only [Matrix.mulVec, dotProduct, contractMat, Matrix.of_apply, contract_apply_succ,
    Finset.sum_mul]
  let e : (Fin n × (Fin m → Fin n)) ≃ (Fin (m + 1) → Fin n) := equivCons
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [e, equivCons_apply, consIdx_def, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

/-- Mode-$1$ matrix multiplication factors through `contractMat`:
`contractMat (mode1Mul M B) x = M * contractMat B x`. -/
theorem contractMat_mode1Mul {m n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (B : Hypermatrix (m + 2) (Fin n) ℝ) (x : Fin n → ℝ) :
    contractMat (mode1Mul M B) x = M * contractMat B x := by
  ext i₁ i₂
  simp only [contractMat, Matrix.of_apply, mode1Mul_apply_cons, Matrix.mul_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring

/-- Evaluating `contractMat` on `M ℐ_{m+2}` gives `M * Matrix.diagonal (powVec m x)`. -/
theorem contractMat_mode1Mul_unitTensor {m n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    contractMat (mode1Mul M (unitTensor (m + 2) (Fin n))) x =
      M * Matrix.diagonal (powVec m x) := by
  rw [contractMat_mode1Mul]
  congr 1
  ext i₁ i₂
  simp only [contractMat, Matrix.of_apply, unitTensor_apply_of_pos (Nat.succ_pos _),
    Matrix.diagonal_apply, powVec_apply]
  by_cases hij : i₁ = i₂
  · subst hij
    rw [ite_eq_left rfl, Finset.sum_eq_single (fun _ : Fin m ↦ i₁)]
    · have hall : ∀ s : Fin (m + 2),
          (Fin.cons i₁ (Fin.cons i₁ (fun _ : Fin m ↦ i₁)) : Fin (m + 2) → Fin n) s =
            (Fin.cons i₁ (Fin.cons i₁ (fun _ : Fin m ↦ i₁)) : Fin (m + 2) → Fin n)
              ⟨0, Nat.succ_pos _⟩ := fun s ↦ by
        refine Fin.cases rfl (fun s' ↦ Fin.cases rfl (fun _ ↦ rfl) s') s
      simp [hall]
    · intro t _ ht
      have hnot : ¬ ∀ s : Fin (m + 2),
          (Fin.cons i₁ (Fin.cons i₁ t) : Fin (m + 2) → Fin n) s =
            (Fin.cons i₁ (Fin.cons i₁ t) : Fin (m + 2) → Fin n) ⟨0, Nat.succ_pos _⟩ := by
        intro hall
        apply ht
        exact funext fun r ↦ by simpa using hall r.succ.succ
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have hnot : ¬ ∀ s : Fin (m + 2),
        (Fin.cons i₁ (Fin.cons i₂ t) : Fin (m + 2) → Fin n) s =
          (Fin.cons i₁ (Fin.cons i₂ t) : Fin (m + 2) → Fin n) ⟨0, Nat.succ_pos _⟩ := by
      intro hall
      have h1 := hall ⟨1, by omega⟩
      simp at h1
      exact hij h1.symm
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, zero_mul]

/-- Exact Fréchet derivative of $\mathbf{x} \mapsto \mathcal{A}\mathbf{x}^{m+1}$:
$$D(\mathcal{A}\mathbf{x}^{m+1})(\mathbf{h}) =
(m + 1) \left(\overline{\mathcal{A}}\mathbf{x}^m\right) *ᵥ \mathbf{h}.$$ -/
theorem hasFDerivAt_contract {m n : ℕ} (A : Hypermatrix (m + 2) (Fin n) ℝ) (x : Fin n → ℝ) :
    HasFDerivAt (contract A)
      (((m + 1 : ℕ) : ℝ) •
        (contractMat (semiSymmetrize A) x).mulVecLin.toContinuousLinearMap) x := by
  have hcongr : contract A = contract (semiSymmetrize A) :=
    funext fun y ↦ (contract_semiSymmetrize A y).symm
  let L : (Fin n → ℝ) →L[ℝ] Fin n → ℝ :=
    ((m + 1 : ℕ) : ℝ) •
      (contractMat (semiSymmetrize A) x).mulVecLin.toContinuousLinearMap
  have hpi : L = ContinuousLinearMap.pi (fun i ↦ (ContinuousLinearMap.proj i).comp L) := by
    ext h i; rfl
  change HasFDerivAt (contract A) L x
  rw [hcongr, hpi, hasFDerivAt_pi]
  intro i
  have hterm : ∀ t : Fin (m + 1) → Fin n,
      HasFDerivAt (fun y : Fin n → ℝ ↦
        semiSymmetrize A (Fin.cons i t) * ∏ s : Fin (m + 1), y (t s))
        (semiSymmetrize A (Fin.cons i t) •
          ∑ r : Fin (m + 1),
            (∏ s ∈ Finset.univ.erase r, x (t s)) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) (t r)) x := by
    intro t
    have hprod_aux : ∀ s : Finset (Fin (m + 1)),
        HasFDerivAt (fun y : Fin n → ℝ ↦ ∏ r ∈ s, y (t r))
          (∑ r ∈ s, (∏ q ∈ s.erase r, x (t q)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) (t r)) x := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using hasFDerivAt_const (1 : ℝ) x
      | @insert a s ha ih =>
        have hfn : (fun y : Fin n → ℝ ↦ ∏ r ∈ insert a s, y (t r)) =
            fun y ↦ y (t a) * ∏ r ∈ s, y (t r) := funext fun y ↦ Finset.prod_insert ha
        rw [hfn]
        have ha_d : HasFDerivAt (fun y : Fin n → ℝ ↦ y (t a))
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) (t a)) x :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) (t a)).hasFDerivAt
        refine (ha_d.mul ih).congr_fderiv ?_
        rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.smul_sum, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have har : a ≠ r := fun h ↦ ha (h ▸ hr)
        have ha_not : a ∉ s.erase r := fun h ↦ ha (Finset.mem_erase.mp h).2
        rw [Finset.erase_insert_of_ne har, Finset.prod_insert ha_not, smul_smul]
    exact (hprod_aux Finset.univ).const_mul (semiSymmetrize A (Fin.cons i t))
  have hsum := HasFDerivAt.sum (u := Finset.univ) fun t _ ↦ hterm t
  have hfun : (fun z : Fin n → ℝ ↦ contract (semiSymmetrize A) z i) =
      ∑ t : Fin (m + 1) → Fin n, fun y : Fin n → ℝ ↦
        semiSymmetrize A (Fin.cons i t) * ∏ s : Fin (m + 1), y (t s) :=
    funext fun z ↦ by rw [contract_apply_succ, Finset.sum_apply]
  rw [hfun]
  refine hsum.congr_fderiv ?_
  ext h
  simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    smul_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, contractMat, Matrix.of_apply,
    Pi.smul_apply, smul_eq_mul, sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hslice : ∀ r : Fin (m + 1),
      (∑ t : Fin (m + 1) → Fin n,
        semiSymmetrize A (Fin.cons i t) * ((∏ s ∈ Finset.univ.erase r, x (t s)) * h (t r))) =
      ∑ i₂ : Fin n,
        (∑ t' : Fin m → Fin n,
          semiSymmetrize A (Fin.cons i (Fin.cons i₂ t')) * ∏ s : Fin m, x (t' s)) * h i₂ := by
    intro r
    let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 r
    let e : (Fin n × (Fin m → Fin n)) ≃ (Fin (m + 1) → Fin n) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2 ∘ σ
        invFun := fun t ↦ ((t ∘ σ) 0, Fin.tail (t ∘ σ))
        left_inv := fun ⟨i₂, t'⟩ ↦ by
          have hcomp : (Fin.cons i₂ t' ∘ σ) ∘ σ = Fin.cons i₂ t' :=
            funext fun s ↦ by simp [σ]
          exact Prod.ext (by simp [σ]) (by dsimp; rw [hcomp]; rfl)
        right_inv := fun t ↦ funext fun s ↦
          (congrFun (Fin.cons_self_tail (t ∘ σ)) (σ s)).trans (by simp [σ]) }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t' _ ↦ ?_
    dsimp only [e, Equiv.coe_fn_mk]
    have hA_eq : semiSymmetrize A (Fin.cons i (Fin.cons i₂ t' ∘ σ)) =
        semiSymmetrize A (Fin.cons i (Fin.cons i₂ t')) :=
      semiSymmetrize_perm_tail A i (Fin.cons i₂ t') σ
    have htr : (Fin.cons i₂ t' ∘ σ) r = i₂ := by simp [σ]
    have hprod_erase : (∏ s ∈ Finset.univ.erase r, x ((Fin.cons i₂ t' ∘ σ) s)) =
        ∏ s : Fin m, x (t' s) := by
      refine Finset.prod_bij (fun s _ ↦ (σ s).pred (by
        have hs_ne : s ≠ r := (Finset.mem_erase.mp ‹_›).1
        intro h0
        apply hs_ne
        have h2 := congrArg σ h0
        simpa [σ] using h2))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun s₁ _ s₂ _ h ↦ by
          have h2 : σ s₁ = σ s₂ := by
            have := congrArg Fin.succ h
            simpa using this
          exact σ.injective h2)
        (fun k _ ↦ ⟨σ k.succ, Finset.mem_erase.mpr ⟨by
          intro heq
          have := congrArg σ heq
          simp [σ] at this, Finset.mem_univ _⟩, by simp [σ]⟩)
        (fun s _ ↦ by
          simp only [Function.comp_apply]
          congr 1
          have hne0 : σ s ≠ 0 := by
            have hs_ne : s ≠ r := (Finset.mem_erase.mp ‹_›).1
            intro h0
            apply hs_ne
            have h2 := congrArg σ h0
            simpa [σ] using h2
          conv_lhs => rw [← Fin.succ_pred (σ s) hne0, Fin.cons_succ])
    rw [hA_eq, htr, hprod_erase]
    ring
  simp_rw [hslice, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.mul_sum]

end SemiSymmetrization

/-! ### 2. Lemma 4.4 (iii)–(iv): Exact Jacobian and C² smoothness on the positive orthant -/

section JacobianAndSmoothness

/-- Jacobian matrix $\nabla g_{\mathcal{E}}(\mathbf{x}) =
\left(\mathcal{E} g_{\mathcal{E}}(\mathbf{x})^{[m]}\right)^{-1} \overline{\mathcal{F}} \mathbf{x}^m$
appearing in Lemma 4.4 (iii). -/
@[nolint defsWithUnderscore]
noncomputable def tsmStepJacMat {m n : ℕ} (E F : Hypermatrix (m + 2) (Fin n) ℝ)
    (b x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (contractMat E (tsmStep E F b x))⁻¹ * contractMat (semiSymmetrize F) x

/-- Definitional unfolding of `tsmStepJacMat`. -/
lemma tsmStepJacMat_def {m n : ℕ} (E F : Hypermatrix (m + 2) (Fin n) ℝ)
    (b x : Fin n → ℝ) :
    tsmStepJacMat E F b x =
      (contractMat E (tsmStep E F b x))⁻¹ * contractMat (semiSymmetrize F) x := by
  rfl

/-- Identity relating `contractMat E y` and `majorizationMatrix E * Matrix.diagonal (powVec m y)`
for any left-nonsingular tensor $\mathcal{E}$. -/
theorem IsLeftNonsingular.contractMat_eq {m n : ℕ} {E : Hypermatrix (m + 2) (Fin n) ℝ}
    (hE : IsLeftNonsingular E) (y : Fin n → ℝ) :
    contractMat E y = majorizationMatrix E * Matrix.diagonal (powVec m y) := by
  conv_lhs => rw [hE.1]
  exact contractMat_mode1Mul_unitTensor (majorizationMatrix E) y

/-- For a left-nonsingular tensor $\mathcal{E}$ and $\mathbf{y} \in \mathbb{R}_{++}^n$,
`contractMat E y` is nonsingular with inverse
$\mathrm{diag}(\mathbf{y}^{[-m]}) M(\mathcal{E})^{-1}$. -/
theorem IsLeftNonsingular.isUnit_contractMat {m n : ℕ} {E : Hypermatrix (m + 2) (Fin n) ℝ}
    (hE : IsLeftNonsingular E) {y : Fin n → ℝ} (hy : y ∈ posOrthant (Fin n)) :
    IsUnit (contractMat E y) := by
  rw [hE.contractMat_eq y, Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, Matrix.det_diagonal]
  refine IsUnit.mul ((Matrix.isUnit_iff_isUnit_det _).mp hE.2) ?_
  exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hy i).ne')

/-- Explicit formula for `(contractMat E y)⁻¹` when $\mathcal{E}$ is left-nonsingular and
$\mathbf{y} \in \mathbb{R}_{++}^n$. -/
theorem IsLeftNonsingular.inv_contractMat_eq {m n : ℕ} {E : Hypermatrix (m + 2) (Fin n) ℝ}
    (hE : IsLeftNonsingular E) {y : Fin n → ℝ} (hy : y ∈ posOrthant (Fin n)) :
    (contractMat E y)⁻¹ =
      Matrix.diagonal (fun i : Fin n ↦ (y i ^ m)⁻¹) * (majorizationMatrix E)⁻¹ := by
  have hunit := hE.isUnit_contractMat hy
  apply Matrix.inv_eq_right_inv
  rw [hE.contractMat_eq y, Matrix.mul_assoc,
    ← Matrix.mul_assoc (Matrix.diagonal (powVec m y)), Matrix.diagonal_mul_diagonal]
  have hdiag1 : Matrix.diagonal (fun i : Fin n ↦ powVec m y i * (y i ^ m)⁻¹) = 1 := by
    rw [← Matrix.diagonal_one]
    congr 1
    ext i
    simp [powVec_apply, mul_inv_cancel₀ (pow_ne_zero m (hy i).ne')]
  rw [hdiag1, Matrix.one_mul,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hE.2)]

/-- **Lemma 4.4 (iii)**: For every weak regular splitting $\mathcal{A} = \mathcal{E} -
\mathcal{F}$, $\mathbf{b} \in \mathbb{R}_{++}^n$, and $\mathbf{x} \in \mathbb{R}_{++}^n$,
$g_{\mathcal{E}}$ and $f_{\mathcal{E}}$ are Fréchet differentiable at $\mathbf{x}$ with
$$Dg_{\mathcal{E}}(\mathbf{x}) = \left(\mathcal{E} g_{\mathcal{E}}(\mathbf{x})^{[m]}\right)^{-1}
\overline{\mathcal{F}} \mathbf{x}^m, \qquad
Df_{\mathcal{E}}(\mathbf{x}) = Dg_{\mathcal{E}}(\mathbf{x}) - I.$$ -/
theorem hasFDerivAt_tsmStep {m n : ℕ} {A E F : Hypermatrix (m + 2) (Fin n) ℝ}
    (hsplit : IsWeakRegularSplitting A E F) {b : Fin n → ℝ} (hb : b ∈ posOrthant (Fin n))
    {x : Fin n → ℝ} (hx : x ∈ posOrthant (Fin n)) :
    HasFDerivAt (tsmStep E F b)
      (tsmStepJacMat E F b x).mulVecLin.toContinuousLinearMap x := by
  let L : (Fin n → ℝ) →L[ℝ] Fin n → ℝ :=
    (tsmStepJacMat E F b x).mulVecLin.toContinuousLinearMap
  have hpi : L = ContinuousLinearMap.pi (fun i ↦ (ContinuousLinearMap.proj i).comp L) := by
    ext h i; rfl
  change HasFDerivAt (tsmStep E F b) L x
  rw [hpi, hasFDerivAt_pi]
  intro i
  let w : (Fin n → ℝ) → Fin n → ℝ := fun z ↦
    contract (mode1Mul (majorizationMatrix E)⁻¹ F) z + (majorizationMatrix E)⁻¹ *ᵥ b
  let p : ℝ := (1 : ℝ) / ((m + 1 : ℕ) : ℝ)
  have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hw_fderiv : HasFDerivAt w
      (((m + 1 : ℕ) : ℝ) •
        (contractMat (semiSymmetrize (mode1Mul (majorizationMatrix E)⁻¹ F))
          x).mulVecLin.toContinuousLinearMap) x := by
    simpa [w] using (hasFDerivAt_contract (mode1Mul (majorizationMatrix E)⁻¹ F) x).add_const
      ((majorizationMatrix E)⁻¹ *ᵥ b)
  have hwi_fderiv : HasFDerivAt (fun z ↦ w z i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
        (((m + 1 : ℕ) : ℝ) •
          (contractMat (semiSymmetrize (mode1Mul (majorizationMatrix E)⁻¹ F))
            x).mulVecLin.toContinuousLinearMap)) x :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt).comp x
      hw_fderiv
  have hg_pos : tsmStep E F b x ∈ posOrthant (Fin n) :=
    tsmStep_mem_posOrthant hsplit hb (fun j ↦ (hx j).le)
  have hwi_pos : 0 < w x i := by
    have hgi := hg_pos i
    change 0 < w x i ^ p at hgi
    by_contra hle
    push Not at hle
    have hle0 : w x i = 0 := le_antisymm hle
      (tsmStep_inner_nonneg hsplit (fun j ↦ (hb j).le) (fun j ↦ (hx j).le) i)
    rw [hle0, Real.zero_rpow (by positivity)] at hgi
    exact lt_irrefl 0 hgi
  have hrpow := hwi_fderiv.rpow_const (p := p) (Or.inl hwi_pos.ne')
  have hfun : (fun z ↦ tsmStep E F b z i) = (fun z ↦ w z i ^ p) := rfl
  rw [hfun]
  refine hrpow.congr_fderiv ?_
  ext h
  have hgi_eq : w x i ^ (p - 1) = (tsmStep E F b x i ^ m)⁻¹ := by
    have h1 : tsmStep E F b x i = w x i ^ p := rfl
    rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul hwi_pos.le, ← Real.rpow_neg hwi_pos.le]
    congr 1
    dsimp only [p]
    have hm_cast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [hm_cast]
    field_simp [hm1_ne]
    ring
  have hjac_eq : tsmStepJacMat E F b x =
      Matrix.diagonal (fun j : Fin n ↦ (tsmStep E F b x j ^ m)⁻¹) *
        contractMat (semiSymmetrize (mode1Mul (majorizationMatrix E)⁻¹ F)) x := by
    rw [tsmStepJacMat, hsplit.1.2.inv_contractMat_eq hg_pos, Matrix.mul_assoc,
      ← contractMat_mode1Mul, mode1Mul_semiSymmetrize]
  simp only [L, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply, Pi.smul_apply, smul_eq_mul, hjac_eq, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_diagonal, hgi_eq, p]
  field_simp [hm1_ne]

/-- **Lemma 4.4 (iii) (Residual derivative)**:
$Df_{\mathcal{E}}(\mathbf{x}) = Dg_{\mathcal{E}}(\mathbf{x}) - I$ at every
$\mathbf{x} \in \mathbb{R}_{++}^n$. -/
theorem hasFDerivAt_tsmResidual {m n : ℕ} {A E F : Hypermatrix (m + 2) (Fin n) ℝ}
    (hsplit : IsWeakRegularSplitting A E F) {b : Fin n → ℝ} (hb : b ∈ posOrthant (Fin n))
    {x : Fin n → ℝ} (hx : x ∈ posOrthant (Fin n)) :
    HasFDerivAt (tsmResidual E F b)
      ((tsmStepJacMat E F b x).mulVecLin.toContinuousLinearMap -
        ContinuousLinearMap.id ℝ (Fin n → ℝ)) x :=
  (hasFDerivAt_tsmStep hsplit hb hx).sub (hasFDerivAt_id x)

/-- Smoothness (`ContDiffOn ℝ 2`) of $g_{\mathcal{E}}$ on the open positive orthant
$\mathbb{R}_{++}^n$. -/
theorem contDiffOn_tsmStep_posOrthant {m n : ℕ} {A E F : Hypermatrix (m + 2) (Fin n) ℝ}
    (hsplit : IsWeakRegularSplitting A E F) {b : Fin n → ℝ} (hb : b ∈ posOrthant (Fin n)) :
    ContDiffOn ℝ 2 (tsmStep E F b) (posOrthant (Fin n)) := by
  classical
  rw [contDiffOn_pi]
  intro i
  let w : (Fin n → ℝ) → ℝ := fun z ↦
    (contract (mode1Mul (majorizationMatrix E)⁻¹ F) z + (majorizationMatrix E)⁻¹ *ᵥ b) i
  have hprod_smooth : ∀ (idx : Fin (m + 1) → Fin n) (s : Finset (Fin (m + 1))),
      ContDiff ℝ 2 (fun z : Fin n → ℝ ↦ ∏ r ∈ s, z (idx r)) := by
    intro idx s
    induction s using Finset.induction_on with
    | empty => simpa using contDiff_const
    | @insert a s ha ih =>
      have heq : (fun z : Fin n → ℝ ↦ ∏ r ∈ insert a s, z (idx r)) =
          fun z ↦ z (idx a) * ∏ r ∈ s, z (idx r) := funext fun z ↦ Finset.prod_insert ha
      rw [heq]
      exact (ContinuousLinearMap.proj (idx a)).contDiff.mul ih
  have hw_smooth : ContDiff ℝ 2 w := by
    simp only [w, Pi.add_apply, contract_apply_succ, Matrix.mulVec, dotProduct]
    refine ContDiff.add ?_ contDiff_const
    exact ContDiff.sum fun idx _ ↦ ContDiff.mul contDiff_const (hprod_smooth idx Finset.univ)
  intro x hx
  have hwx_ne : w x ≠ 0 := by
    have hgi := tsmStep_mem_posOrthant hsplit hb (fun j ↦ (hx j).le) i
    rw [tsmStep_def, rpowVec_apply] at hgi
    intro h0
    change w x ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) > 0 at hgi
    rw [h0, Real.zero_rpow (by positivity)] at hgi
    exact lt_irrefl 0 hgi
  exact (Real.contDiffAt_rpow_const (n := 2) (Or.inl hwx_ne)).comp_contDiffWithinAt x
    hw_smooth.contDiffAt.contDiffWithinAt

end JacobianAndSmoothness

end Papers.arxiv_2211_10857
