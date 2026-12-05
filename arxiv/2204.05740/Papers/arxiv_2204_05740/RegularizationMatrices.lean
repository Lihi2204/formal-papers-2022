module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Mach, Lothar Reichel, and Marc Van
   Barel, "Adaptive cross approximation for Tikhonov regularization in general form",
   arXiv:2204.05740 (v1), https://arxiv.org/abs/2204.05740 (2022-04-12). Original paper copyright
   (c) 2022 Thomas Mach, Lothar Reichel, and Marc Van Barel, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.GeneralTikhonov
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Finite-Difference and Kronecker Regularization Matrices

Formalization of the one- and two-dimensional finite-difference and Kronecker regularization
matrices (Section 4) from Thomas Mach, Lothar Reichel, and Marc Van Barel, *Adaptive cross
approximation for Tikhonov regularization in general form*, `arXiv:2204.05740v1`. All results
use standard Lean axioms.

## Main declarations

- **1D regularization matrices (`L_0`, `L_1`, `L_2`)**:
  `Papers.arxiv_2204_05740.acaRegZero`, `Papers.arxiv_2204_05740.acaRegZero_mulVec_injective`,
  `Papers.arxiv_2204_05740.hasJointTrivialKernel_acaRegZero`,
  `Papers.arxiv_2204_05740.acaRegFirst`, `Papers.arxiv_2204_05740.acaRegFirst_mulVec_apply`,
  `Papers.arxiv_2204_05740.acaRegFirst_mulVec_eq_zero_iff`,
  `Papers.arxiv_2204_05740.finrank_ker_acaRegFirst`,
  `Papers.arxiv_2204_05740.rank_acaRegFirst`, `Papers.arxiv_2204_05740.acaRegSecond`,
  `Papers.arxiv_2204_05740.acaRegSecond_mulVec_apply`,
  `Papers.arxiv_2204_05740.neg_acaRegFirst_mul_acaRegFirst`,
  `Papers.arxiv_2204_05740.acaRegSecond_mulVec_eq_zero_iff`,
  `Papers.arxiv_2204_05740.finrank_ker_acaRegSecond`,
  `Papers.arxiv_2204_05740.rank_acaRegSecond`.
- **2D Kronecker regularization matrices (`L_{0,⊗}`, `L_{1,⊗}`, `L_{2,⊗}`)**:
  `Papers.arxiv_2204_05740.acaRegKronecker`,
  `Papers.arxiv_2204_05740.acaRegKronecker_mulVec_inl`,
  `Papers.arxiv_2204_05740.acaRegKronecker_mulVec_inr`,
  `Papers.arxiv_2204_05740.transpose_acaRegKronecker_mul_self`,
  `Papers.arxiv_2204_05740.acaRegKronecker_mulVec_eq_zero_iff`,
  `Papers.arxiv_2204_05740.acaRegTensorZero`, `Papers.arxiv_2204_05740.acaRegTensorFirst`,
  `Papers.arxiv_2204_05740.acaRegTensorSecond`,
  `Papers.arxiv_2204_05740.acaRegTensorZero_mulVec_injective`,
  `Papers.arxiv_2204_05740.hasJointTrivialKernel_acaRegTensorZero`,
  `Papers.arxiv_2204_05740.acaRegTensorFirst_mulVec_eq_zero_iff`,
  `Papers.arxiv_2204_05740.acaRegTensorSecond_mulVec_eq_zero_iff`.

## Source correspondence

- `paper15.tex`, Section 4 (, lines 567–605, 709):
  - 1D regularization operators (`lines 569–593`, `L_0 = I`, `\eqref{L1}`, `\eqref{L2}`):
    `Papers.arxiv_2204_05740.acaRegZero`, `Papers.arxiv_2204_05740.acaRegZero_def`,
    `Papers.arxiv_2204_05740.acaRegZero_apply`, `Papers.arxiv_2204_05740.acaRegZero_mulVec`,
    `Papers.arxiv_2204_05740.acaRegZero_mulVec_injective`,
    `Papers.arxiv_2204_05740.hasJointTrivialKernel_acaRegZero`,
    `Papers.arxiv_2204_05740.acaRegFirst`, `Papers.arxiv_2204_05740.acaRegFirst_def`,
    `Papers.arxiv_2204_05740.acaRegFirst_apply`,
    `Papers.arxiv_2204_05740.acaRegFirst_mulVec_apply`,
    `Papers.arxiv_2204_05740.acaRegFirst_mulVec_eq_zero_iff`,
    `Papers.arxiv_2204_05740.finrank_ker_acaRegFirst`,
    `Papers.arxiv_2204_05740.rank_acaRegFirst`, `Papers.arxiv_2204_05740.acaRegSecond`,
    `Papers.arxiv_2204_05740.acaRegSecond_def`, `Papers.arxiv_2204_05740.acaRegSecond_apply`,
    `Papers.arxiv_2204_05740.acaRegSecond_mulVec_apply`,
    `Papers.arxiv_2204_05740.neg_acaRegFirst_mul_acaRegFirst`,
    `Papers.arxiv_2204_05740.acaRegSecond_mulVec_eq_zero_iff`,
    `Papers.arxiv_2204_05740.finrank_ker_acaRegSecond`,
    `Papers.arxiv_2204_05740.rank_acaRegSecond`.
  - 2D Kronecker regularization operators (`lines 594–605`, `\eqref{Ltensor1}`, `\eqref{Ltensor2}`,
    and `line 709`): `Papers.arxiv_2204_05740.acaRegKronecker`,
    `Papers.arxiv_2204_05740.acaRegKronecker_def`,
    `Papers.arxiv_2204_05740.acaRegKronecker_apply_inl`,
    `Papers.arxiv_2204_05740.acaRegKronecker_apply_inr`,
    `Papers.arxiv_2204_05740.acaRegKronecker_mulVec_inl`,
    `Papers.arxiv_2204_05740.acaRegKronecker_mulVec_inr`,
    `Papers.arxiv_2204_05740.transpose_acaRegKronecker_mul_self`,
    `Papers.arxiv_2204_05740.acaRegKronecker_mulVec_eq_zero_iff`,
    `Papers.arxiv_2204_05740.acaRegTensorZero`,
    `Papers.arxiv_2204_05740.acaRegTensorZero_def`,
    `Papers.arxiv_2204_05740.acaRegTensorFirst`,
    `Papers.arxiv_2204_05740.acaRegTensorFirst_def`,
    `Papers.arxiv_2204_05740.acaRegTensorSecond`,
    `Papers.arxiv_2204_05740.acaRegTensorSecond_def`,
    `Papers.arxiv_2204_05740.acaRegTensorZero_mulVec_injective`,
    `Papers.arxiv_2204_05740.hasJointTrivialKernel_acaRegTensorZero`,
    `Papers.arxiv_2204_05740.acaRegTensorFirst_mulVec_eq_zero_iff`,
    `Papers.arxiv_2204_05740.acaRegTensorSecond_mulVec_eq_zero_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_05740
open Matrix

/-! ### 1. Section 4: 1D discrete derivative regularization matrices `L_0`, `L_1`, `L_2` -/

section RegZero

/-- Zeroth-order identity regularization matrix `L_0 = I_n ∈ ℝ^{n × n}`. -/
def acaRegZero (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  1

/-- Definitional expansion of `acaRegZero`. -/
theorem acaRegZero_def (n : ℕ) : acaRegZero n = (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rfl

/-- Entrywise evaluation of `acaRegZero`. -/
@[simp, grind =] theorem acaRegZero_apply (n : ℕ) (i j : Fin n) :
    acaRegZero n i j = if i = j then 1 else 0 := by
  rw [acaRegZero_def, Matrix.one_apply]

/-- Matrix-vector action of `acaRegZero`. -/
@[simp, grind =] theorem acaRegZero_mulVec (n : ℕ) (x : Fin n → ℝ) :
    acaRegZero n *ᵥ x = x := by
  rw [acaRegZero_def, Matrix.one_mulVec]

/-- `acaRegZero n` has injective matrix-vector action. -/
theorem acaRegZero_mulVec_injective (n : ℕ) :
    Function.Injective (acaRegZero n).mulVec := by
  intro x y hxy
  simpa only [acaRegZero_mulVec] using hxy

/-- Every matrix `A : Matrix m (Fin n) ℝ` has trivial joint kernel with `acaRegZero n`. -/
theorem hasJointTrivialKernel_acaRegZero {m : Type*} {n : ℕ} (A : Matrix m (Fin n) ℝ) :
    HasJointTrivialKernel A (acaRegZero n) :=
  HasJointTrivialKernel.of_right_injective A (acaRegZero_mulVec_injective n)

end RegZero

section RegFirst

/-- First-order scaled finite-difference regularization matrix `L_1 ∈ ℝ^{(n - 1) × n}` with entries
`(L_1)_{i, i} = 1 / 2` and `(L_1)_{i, i + 1} = -1 / 2`. -/
noncomputable def acaRegFirst (n : ℕ) : Matrix (Fin (n - 1)) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    (1 / 2 : ℝ) * ((if j.1 = i.1 then 1 else 0) - (if j.1 = i.1 + 1 then 1 else 0))

/-- Definitional expansion of `acaRegFirst`. -/
theorem acaRegFirst_def (n : ℕ) :
    acaRegFirst n = Matrix.of fun i j ↦
      (1 / 2 : ℝ) * ((if j.1 = i.1 then 1 else 0) - (if j.1 = i.1 + 1 then 1 else 0)) := by
  rfl

/-- Entrywise evaluation of `acaRegFirst`. -/
@[simp, grind =] theorem acaRegFirst_apply (n : ℕ) (i : Fin (n - 1)) (j : Fin n) :
    acaRegFirst n i j =
      (1 / 2 : ℝ) * ((if j.1 = i.1 then 1 else 0) - (if j.1 = i.1 + 1 then 1 else 0)) := by
  rfl

/-- Action of `acaRegFirst n` on a vector `x : Fin n → ℝ`:
`(L_1 x)_i = (1 / 2) * (x_i - x_{i + 1})`. -/
theorem acaRegFirst_mulVec_apply (n : ℕ) (x : Fin n → ℝ) (i : Fin (n - 1)) :
    (acaRegFirst n *ᵥ x) i =
      (1 / 2 : ℝ) * (x ⟨i.1, by omega⟩ - x ⟨i.1 + 1, by omega⟩) := by
  let j₀ : Fin n := ⟨i.1, by omega⟩
  let j₁ : Fin n := ⟨i.1 + 1, by omega⟩
  have hterm : ∀ j : Fin n,
      acaRegFirst n i j * x j =
        (1 / 2 : ℝ) * (if j = j₀ then x j else 0) -
          (1 / 2 : ℝ) * (if j = j₁ then x j else 0) := by
    intro j
    have hj0 : (j.1 = i.1) ↔ (j = j₀) := (Fin.ext_iff (a := j) (b := j₀)).symm
    have hj1 : (j.1 = i.1 + 1) ↔ (j = j₁) := (Fin.ext_iff (a := j) (b := j₁)).symm
    rw [acaRegFirst_apply]
    simp only [hj0, hj1]
    split_ifs <;> ring
  rw [Matrix.mulVec, dotProduct, Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, Fintype.sum_ite_eq' j₀ x, Fintype.sum_ite_eq' j₁ x,
    mul_sub]

/-- **Null-space characterization of `L_1`**: `acaRegFirst n *ᵥ x = 0` if and only if `x` is
constant across all indices in `Fin n`. -/
theorem acaRegFirst_mulVec_eq_zero_iff {n : ℕ} {x : Fin n → ℝ} :
    acaRegFirst n *ᵥ x = 0 ↔ ∀ i j : Fin n, x i = x j := by
  refine ⟨fun hx i j ↦ ?_, fun hconst ↦ ?_⟩
  · have hstep : ∀ k : ℕ, ∀ hk : k + 1 < n,
        x ⟨k + 1, hk⟩ = x ⟨k, Nat.lt_of_succ_lt hk⟩ := by
      intro k hk
      have hi := congr_fun hx ⟨k, by omega⟩
      rw [Pi.zero_apply, acaRegFirst_mulVec_apply] at hi
      linarith
    have hzero : ∀ m : ℕ, ∀ hm : m < n, x ⟨m, hm⟩ = x ⟨0, Nat.zero_lt_of_lt i.2⟩ := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        exact (hstep m hm).trans (ih (Nat.lt_of_succ_lt hm))
    exact (hzero i.1 i.2).trans (hzero j.1 j.2).symm
  · ext i
    rw [Pi.zero_apply, acaRegFirst_mulVec_apply, hconst ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩,
      sub_self, mul_zero]

/-- For `1 ≤ n`, the null space of `acaRegFirst n` is `1`-dimensional (spanned by constant
vectors). -/
theorem finrank_ker_acaRegFirst {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℝ (LinearMap.ker (acaRegFirst n).mulVecLin) = 1 := by
  let i₀ : Fin n := ⟨0, hn⟩
  let e : ℝ ≃ₗ[ℝ] LinearMap.ker (acaRegFirst n).mulVecLin :=
    { toFun := fun c ↦ ⟨fun _ ↦ c, by
        rw [LinearMap.mem_ker, mulVecLin_apply, acaRegFirst_mulVec_eq_zero_iff]
        intro _ _
        rfl⟩
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl
      invFun := fun v ↦ v.1 i₀
      left_inv := fun _ ↦ rfl
      right_inv := fun v ↦ by
        ext j
        have hv : acaRegFirst n *ᵥ v.1 = 0 := v.2
        exact (acaRegFirst_mulVec_eq_zero_iff.mp hv) i₀ j }
  rw [← e.finrank_eq, Module.finrank_self]

/-- The matrix rank of `acaRegFirst n` equals `n - 1` for every `n : ℕ`. -/
theorem rank_acaRegFirst (n : ℕ) : (acaRegFirst n).rank = n - 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.eq_zero_of_le_zero
      ((acaRegFirst 0).rank_le_card_width.trans_eq (Fintype.card_fin 0))
  · have hrn := (acaRegFirst n).mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, finrank_ker_acaRegFirst hn] at hrn
    change (acaRegFirst n).rank + 1 = n at hrn
    omega

end RegFirst

section RegSecond

/-- Second-order scaled finite-difference regularization matrix `L_2 ∈ ℝ^{(n - 2) × n}` with
stencil `(1 / 4) * [-1, 2, -1]`. -/
noncomputable def acaRegSecond (n : ℕ) : Matrix (Fin (n - 2)) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    (1 / 4 : ℝ) * (-(if j.1 = i.1 then 1 else 0) +
      2 * (if j.1 = i.1 + 1 then 1 else 0) -
      (if j.1 = i.1 + 2 then 1 else 0))

/-- Definitional expansion of `acaRegSecond`. -/
theorem acaRegSecond_def (n : ℕ) :
    acaRegSecond n = Matrix.of fun i j ↦
      (1 / 4 : ℝ) * (-(if j.1 = i.1 then 1 else 0) +
        2 * (if j.1 = i.1 + 1 then 1 else 0) -
        (if j.1 = i.1 + 2 then 1 else 0)) := by
  rfl

/-- Entrywise evaluation of `acaRegSecond`. -/
@[simp, grind =] theorem acaRegSecond_apply (n : ℕ) (i : Fin (n - 2)) (j : Fin n) :
    acaRegSecond n i j =
      (1 / 4 : ℝ) * (-(if j.1 = i.1 then 1 else 0) +
        2 * (if j.1 = i.1 + 1 then 1 else 0) -
        (if j.1 = i.1 + 2 then 1 else 0)) := by
  rfl

/-- Action of `acaRegSecond n` on `x : Fin n → ℝ`:
`(L_2 x)_i = (1 / 4) * (-x_i + 2 x_{i + 1} - x_{i + 2})`. -/
theorem acaRegSecond_mulVec_apply (n : ℕ) (x : Fin n → ℝ) (i : Fin (n - 2)) :
    (acaRegSecond n *ᵥ x) i =
      (1 / 4 : ℝ) * (-x ⟨i.1, by omega⟩ + 2 * x ⟨i.1 + 1, by omega⟩ - x ⟨i.1 + 2, by omega⟩) := by
  let j₀ : Fin n := ⟨i.1, by omega⟩
  let j₁ : Fin n := ⟨i.1 + 1, by omega⟩
  let j₂ : Fin n := ⟨i.1 + 2, by omega⟩
  have hterm : ∀ j : Fin n,
      acaRegSecond n i j * x j =
        (-(1 / 4 : ℝ) * (if j = j₀ then x j else 0) +
          (1 / 2 : ℝ) * (if j = j₁ then x j else 0)) -
          (1 / 4 : ℝ) * (if j = j₂ then x j else 0) := by
    intro j
    have hj0 : (j.1 = i.1) ↔ (j = j₀) := (Fin.ext_iff (a := j) (b := j₀)).symm
    have hj1 : (j.1 = i.1 + 1) ↔ (j = j₁) := (Fin.ext_iff (a := j) (b := j₁)).symm
    have hj2 : (j.1 = i.1 + 2) ↔ (j = j₂) := (Fin.ext_iff (a := j) (b := j₂)).symm
    rw [acaRegSecond_apply]
    simp only [hj0, hj1, hj2]
    split_ifs <;> ring
  rw [Matrix.mulVec, dotProduct, Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    Fintype.sum_ite_eq' j₀ x, Fintype.sum_ite_eq' j₁ x, Fintype.sum_ite_eq' j₂ x]
  ring

/-- **Exact operator factorization**: the negative composition of two consecutive first-order
difference operators equals the second-order difference operator,
`-(acaRegFirst (n - 1) * acaRegFirst n) = acaRegSecond n`, for all `n : ℕ`. -/
theorem neg_acaRegFirst_mul_acaRegFirst (n : ℕ) :
    -(acaRegFirst (n - 1) * acaRegFirst n) = acaRegSecond n := by
  ext i j
  let e : Fin n → ℝ := Pi.single j 1
  have hL : (-(acaRegFirst (n - 1) * acaRegFirst n) *ᵥ e) i =
      (-(acaRegFirst (n - 1) * acaRegFirst n)) i j := by
    simp [e]
  have hR : (acaRegSecond n *ᵥ e) i = acaRegSecond n i j := by
    simp [e]
  rw [← hL, ← hR, Matrix.neg_mulVec, Pi.neg_apply, ← Matrix.mulVec_mulVec,
    acaRegFirst_mulVec_apply, acaRegFirst_mulVec_apply, acaRegFirst_mulVec_apply,
    acaRegSecond_mulVec_apply]
  ring

/-- **Null-space characterization of `L_2`**: `acaRegSecond n *ᵥ x = 0` if and only if `x` is the
discretization `j ↦ a + b * j` of an affine-linear function on `Fin n`. -/
theorem acaRegSecond_mulVec_eq_zero_iff {n : ℕ} {x : Fin n → ℝ} :
    acaRegSecond n *ᵥ x = 0 ↔ ∃ a b : ℝ, ∀ j : Fin n, x j = a + b * (j.1 : ℝ) := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · rcases lt_or_ge n 2 with hn | hn
    · interval_cases n
      · exact ⟨0, 0, fun j ↦ j.elim0⟩
      · refine ⟨x ⟨0, by omega⟩, 0, fun j ↦ ?_⟩
        have hj : j = ⟨0, by omega⟩ := Subsingleton.elim _ _
        rw [hj]
        simp
    · have hfirst : acaRegFirst (n - 1) *ᵥ (acaRegFirst n *ᵥ x) = 0 := by
        rw [Matrix.mulVec_mulVec, ← neg_eq_zero, ← Matrix.neg_mulVec,
          neg_acaRegFirst_mul_acaRegFirst]
        exact hx
      have hconst := acaRegFirst_mulVec_eq_zero_iff.mp hfirst
      let a : ℝ := x ⟨0, by omega⟩
      let b : ℝ := x ⟨1, by omega⟩ - x ⟨0, by omega⟩
      have hstep : ∀ k : ℕ, ∀ hk : k + 1 < n,
          x ⟨k + 1, hk⟩ - x ⟨k, Nat.lt_of_succ_lt hk⟩ = b := by
        intro k hk
        have hc := hconst ⟨k, by omega⟩ ⟨0, by omega⟩
        rw [acaRegFirst_mulVec_apply, acaRegFirst_mulVec_apply] at hc
        dsimp only [b]
        linarith
      have hind : ∀ m : ℕ, ∀ hm : m < n, x ⟨m, hm⟩ = a + b * (m : ℝ) := by
        intro m
        induction m with
        | zero => intro _; simp [a]
        | succ m ih =>
          intro hm; have hdiff := hstep m hm; have hprev := ih (Nat.lt_of_succ_lt hm)
          push_cast; linarith
      exact ⟨a, b, fun j ↦ hind j.1 j.2⟩
  · rintro ⟨a, b, hlin⟩
    ext i
    rw [Pi.zero_apply, acaRegSecond_mulVec_apply, hlin ⟨i.1, by omega⟩,
      hlin ⟨i.1 + 1, by omega⟩, hlin ⟨i.1 + 2, by omega⟩]
    push_cast; ring

/-- For `2 ≤ n`, the null space of `acaRegSecond n` is `2`-dimensional (spanned by discretizations
of constant and linear functions). -/
theorem finrank_ker_acaRegSecond {n : ℕ} (hn : 2 ≤ n) :
    Module.finrank ℝ (LinearMap.ker (acaRegSecond n).mulVecLin) = 2 := by
  let z : Fin n := ⟨0, by omega⟩
  let o : Fin n := ⟨1, by omega⟩
  let e : (ℝ × ℝ) ≃ₗ[ℝ] LinearMap.ker (acaRegSecond n).mulVecLin :=
    { toFun := fun p ↦ ⟨fun j : Fin n ↦ p.1 + p.2 * (j.1 : ℝ), by
        rw [LinearMap.mem_ker, mulVecLin_apply, acaRegSecond_mulVec_eq_zero_iff]
        exact ⟨p.1, p.2, fun _ ↦ rfl⟩⟩
      map_add' := fun p q ↦ by
        ext j
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, Pi.add_apply]
        ring
      map_smul' := fun c p ↦ by
        ext j
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply,
          Submodule.coe_smul_of_tower, Pi.smul_apply]
        ring
      invFun := fun v ↦ (v.1 z, v.1 o - v.1 z)
      left_inv := fun p ↦ by
        ext <;> simp [z, o]
      right_inv := fun v ↦ by
        ext j
        have hv : acaRegSecond n *ᵥ v.1 = 0 := v.2
        obtain ⟨a, b, hab⟩ := acaRegSecond_mulVec_eq_zero_iff.mp hv
        have hz : v.1 z = a := by simpa [z] using hab z
        have ho : v.1 o = a + b := by simpa [o] using hab o
        change v.1 z + (v.1 o - v.1 z) * (j.1 : ℝ) = v.1 j
        rw [hab j, hz, ho]
        ring }
  rw [← e.finrank_eq, Module.finrank_prod, Module.finrank_self]

/-- The matrix rank of `acaRegSecond n` equals `n - 2` for every `n : ℕ`. -/
theorem rank_acaRegSecond (n : ℕ) : (acaRegSecond n).rank = n - 2 := by
  rcases lt_or_ge n 2 with hn | hn
  · have hcard : Fintype.card (Fin (n - 2)) = 0 := by rw [Fintype.card_fin]; omega
    have hle : (acaRegSecond n).rank ≤ Fintype.card (Fin (n - 2)) := by
      rw [← rank_transpose]; exact (acaRegSecond n)ᵀ.rank_le_card_width
    omega
  · have hrn := (acaRegSecond n).mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, finrank_ker_acaRegSecond hn] at hrn
    change (acaRegSecond n).rank + 2 = n at hrn; omega

end RegSecond

/-! ### 2. Section 4: 2D Kronecker regularization operators `L_{0,⊗}`, `L_{1,⊗}`, `L_{2,⊗}` -/

section RegKronecker

/-- Vertical block stack `[I_n ⊗ L; L ⊗ I_n]` of directional Kronecker regularization operators
acting on 2D `Fin n × Fin n` grids. -/
def acaRegKronecker (n : ℕ) {p : Type*} (L : Matrix p (Fin n) ℝ) :
    Matrix ((Fin n × p) ⊕ (p × Fin n)) (Fin n × Fin n) ℝ :=
  Matrix.of (Sum.elim
    (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℝ) L)
    (Matrix.kroneckerMap (· * ·) L (1 : Matrix (Fin n) (Fin n) ℝ)))

/-- Definitional expansion of `acaRegKronecker`. -/
theorem acaRegKronecker_def (n : ℕ) {p : Type*} (L : Matrix p (Fin n) ℝ) :
    acaRegKronecker n L =
      Matrix.of (Sum.elim
        (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℝ) L)
        (Matrix.kroneckerMap (· * ·) L (1 : Matrix (Fin n) (Fin n) ℝ))) := by
  rfl

/-- Top-block (`I_n ⊗ L`) entrywise evaluation of `acaRegKronecker`. -/
@[simp, grind =] theorem acaRegKronecker_apply_inl (n : ℕ) {p : Type*}
    (L : Matrix p (Fin n) ℝ) (q : Fin n × p) (ij : Fin n × Fin n) :
    acaRegKronecker n L (Sum.inl q) ij =
      if q.1 = ij.1 then L q.2 ij.2 else 0 := by
  change Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℝ) L q ij = _
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- Bottom-block (`L ⊗ I_n`) entrywise evaluation of `acaRegKronecker`. -/
@[simp, grind =] theorem acaRegKronecker_apply_inr (n : ℕ) {p : Type*}
    (L : Matrix p (Fin n) ℝ) (q : p × Fin n) (ij : Fin n × Fin n) :
    acaRegKronecker n L (Sum.inr q) ij =
      if q.2 = ij.2 then L q.1 ij.1 else 0 := by
  change Matrix.kroneckerMap (· * ·) L (1 : Matrix (Fin n) (Fin n) ℝ) q ij = _
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- Action of the top block `I_n ⊗ L` of `acaRegKronecker` on a 2D grid `u`: applying `L`
along the `i`-th row `j ↦ u (i, j)`. -/
theorem acaRegKronecker_mulVec_inl (n : ℕ) {p : Type*} (L : Matrix p (Fin n) ℝ)
    (u : Fin n × Fin n → ℝ) (i : Fin n) (r : p) :
    (acaRegKronecker n L *ᵥ u) (Sum.inl (i, r)) = (L *ᵥ fun j ↦ u (i, j)) r := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hrow : ∀ i' : Fin n,
      (∑ j' : Fin n, acaRegKronecker n L (Sum.inl (i, r)) (i', j') * u (i', j')) =
        if i' = i then ∑ j' : Fin n, L r j' * u (i', j') else 0 := fun i' ↦ by
    by_cases hi : i' = i
    · subst hi; simp [acaRegKronecker_apply_inl]
    · simp [acaRegKronecker_apply_inl, hi, Ne.symm hi]
  rw [Finset.sum_congr rfl fun i' _ ↦ hrow i', Fintype.sum_ite_eq' i]; rfl

/-- Action of the bottom block `L ⊗ I_n` of `acaRegKronecker` on a 2D grid `u`: applying
`L` along the `j`-th column `i ↦ u (i, j)`. -/
theorem acaRegKronecker_mulVec_inr (n : ℕ) {p : Type*} (L : Matrix p (Fin n) ℝ)
    (u : Fin n × Fin n → ℝ) (r : p) (j : Fin n) :
    (acaRegKronecker n L *ᵥ u) (Sum.inr (r, j)) = (L *ᵥ fun i ↦ u (i, j)) r := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type_right]
  have hcol : ∀ j' : Fin n,
      (∑ i' : Fin n, acaRegKronecker n L (Sum.inr (r, j)) (i', j') * u (i', j')) =
        if j' = j then ∑ i' : Fin n, L r i' * u (i', j') else 0 := fun j' ↦ by
    by_cases hj : j' = j
    · subst hj; simp [acaRegKronecker_apply_inr]
    · simp [acaRegKronecker_apply_inr, hj, Ne.symm hj]
  rw [Finset.sum_congr rfl fun j' _ ↦ hcol j', Fintype.sum_ite_eq' j]; rfl

/-- **Kronecker Gram identity**:
`(acaRegKronecker n L)ᵀ * acaRegKronecker n L = I_n ⊗ (Lᵀ * L) + (Lᵀ * L) ⊗ I_n`. -/
theorem transpose_acaRegKronecker_mul_self (n : ℕ) {p : Type*} [Fintype p]
    (L : Matrix p (Fin n) ℝ) :
    (acaRegKronecker n L)ᵀ * acaRegKronecker n L =
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℝ) (Lᵀ * L) +
        Matrix.kroneckerMap (· * ·) (Lᵀ * L) (1 : Matrix (Fin n) (Fin n) ℝ) := by
  open scoped Kronecker in
  let K₁ : Matrix (Fin n × p) (Fin n × Fin n) ℝ := (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ L
  let K₂ : Matrix (p × Fin n) (Fin n × Fin n) ℝ := L ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)
  have hsum : (acaRegKronecker n L)ᵀ * acaRegKronecker n L = K₁ᵀ * K₁ + K₂ᵀ * K₂ := by
    ext ij kl
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.add_apply, Matrix.mul_apply,
      Matrix.mul_apply]
    rfl
  have hK₁ : K₁ᵀ * K₁ = (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ (Lᵀ * L) := by
    have hK₁T : K₁ᵀ = (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Lᵀ := by
      rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_one]
    rw [hK₁T, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hK₂ : K₂ᵀ * K₂ = (Lᵀ * L) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by
    have hK₂T : K₂ᵀ = Lᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by
      rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_one]
    rw [hK₂T, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [hsum, hK₁, hK₂]

/-- **Slice kernel characterization**: `u` lies in the null space of `acaRegKronecker n L` if and
only if every row slice `j ↦ u (i, j)` and every column slice `i ↦ u (i, j)` lies in the null
space of `L`. -/
theorem acaRegKronecker_mulVec_eq_zero_iff (n : ℕ) {p : Type*} (L : Matrix p (Fin n) ℝ)
    {u : Fin n × Fin n → ℝ} :
    acaRegKronecker n L *ᵥ u = 0 ↔
      (∀ i : Fin n, L *ᵥ (fun j ↦ u (i, j)) = 0) ∧
        (∀ j : Fin n, L *ᵥ (fun i ↦ u (i, j)) = 0) := by
  rw [funext_iff, Sum.forall, Prod.forall, Prod.forall]
  simp only [Pi.zero_apply, acaRegKronecker_mulVec_inl, acaRegKronecker_mulVec_inr, funext_iff]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun j r ↦ h₂ r j⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun r j ↦ h₂ j r⟩⟩

/-- Two-dimensional zeroth-order Kronecker regularization operator
`L_{0,⊗} = [I_n ⊗ I_n; I_n ⊗ I_n]`. -/
def acaRegTensorZero (n : ℕ) :
    Matrix ((Fin n × Fin n) ⊕ (Fin n × Fin n)) (Fin n × Fin n) ℝ :=
  acaRegKronecker n (acaRegZero n)

/-- Definitional expansion of `acaRegTensorZero`. -/
theorem acaRegTensorZero_def (n : ℕ) :
    acaRegTensorZero n = acaRegKronecker n (acaRegZero n) := by
  rfl

/-- Two-dimensional first-order Kronecker regularization operator
`L_{1,⊗} = [I_n ⊗ L_1; L_1 ⊗ I_n]`. -/
noncomputable def acaRegTensorFirst (n : ℕ) :
    Matrix ((Fin n × Fin (n - 1)) ⊕ (Fin (n - 1) × Fin n)) (Fin n × Fin n) ℝ :=
  acaRegKronecker n (acaRegFirst n)

/-- Definitional expansion of `acaRegTensorFirst`. -/
theorem acaRegTensorFirst_def (n : ℕ) :
    acaRegTensorFirst n = acaRegKronecker n (acaRegFirst n) := by
  rfl

/-- Two-dimensional second-order Kronecker regularization operator
`L_{2,⊗} = [I_n ⊗ L_2; L_2 ⊗ I_n]`. -/
noncomputable def acaRegTensorSecond (n : ℕ) :
    Matrix ((Fin n × Fin (n - 2)) ⊕ (Fin (n - 2) × Fin n)) (Fin n × Fin n) ℝ :=
  acaRegKronecker n (acaRegSecond n)

/-- Definitional expansion of `acaRegTensorSecond`. -/
theorem acaRegTensorSecond_def (n : ℕ) :
    acaRegTensorSecond n = acaRegKronecker n (acaRegSecond n) := by
  rfl

/-- `acaRegTensorZero n` has injective matrix-vector action on `Fin n × Fin n → ℝ`. -/
theorem acaRegTensorZero_mulVec_injective (n : ℕ) :
    Function.Injective (acaRegTensorZero n).mulVec := by
  intro u v huv
  have hsub : acaRegTensorZero n *ᵥ (u - v) = 0 := by
    rw [Matrix.mulVec_sub, huv, sub_self]
  rw [acaRegTensorZero_def, acaRegKronecker_mulVec_eq_zero_iff] at hsub
  ext ⟨i, j⟩
  have hij := congr_fun (hsub.1 i) j
  rw [acaRegZero_mulVec, Pi.sub_apply, Pi.zero_apply] at hij
  exact sub_eq_zero.mp hij

/-- Every matrix `A : Matrix m (Fin n × Fin n) ℝ` has trivial joint kernel with
`acaRegTensorZero n`. -/
theorem hasJointTrivialKernel_acaRegTensorZero {m : Type*} {n : ℕ}
    (A : Matrix m (Fin n × Fin n) ℝ) :
    HasJointTrivialKernel A (acaRegTensorZero n) :=
  HasJointTrivialKernel.of_right_injective A (acaRegTensorZero_mulVec_injective n)

/-- **Null-space characterization of `L_{1,⊗}`**: `acaRegTensorFirst n *ᵥ u = 0` if and only if
the 2D grid `u : Fin n × Fin n → ℝ` is constant. -/
theorem acaRegTensorFirst_mulVec_eq_zero_iff {n : ℕ} {u : Fin n × Fin n → ℝ} :
    acaRegTensorFirst n *ᵥ u = 0 ↔ ∀ p q : Fin n × Fin n, u p = u q := by
  rw [acaRegTensorFirst_def, acaRegKronecker_mulVec_eq_zero_iff]
  simp only [acaRegFirst_mulVec_eq_zero_iff]
  refine ⟨fun ⟨hrow, hcol⟩ p q ↦ ?_,
    fun hconst ↦ ⟨fun _ _ _ ↦ hconst _ _, fun _ _ _ ↦ hconst _ _⟩⟩
  exact (hrow p.1 p.2 q.2).trans (hcol q.2 p.1 q.1)

/-- **Null-space characterization of `L_{2,⊗}`**: `acaRegTensorSecond n *ᵥ u = 0` if and only if
`u` is the discretization `(i, j) ↦ c₀₀ + c₁₀ * i + c₀₁ * j + c₁₁ * i * j` of a bilinear function
on `Fin n × Fin n`. -/
theorem acaRegTensorSecond_mulVec_eq_zero_iff {n : ℕ} {u : Fin n × Fin n → ℝ} :
    acaRegTensorSecond n *ᵥ u = 0 ↔
      ∃ c₀₀ c₁₀ c₀₁ c₁₁ : ℝ, ∀ i j : Fin n,
        u (i, j) = c₀₀ + c₁₀ * (i.1 : ℝ) + c₀₁ * (j.1 : ℝ) + c₁₁ * (i.1 : ℝ) * (j.1 : ℝ) := by
  rw [acaRegTensorSecond_def, acaRegKronecker_mulVec_eq_zero_iff]
  simp only [acaRegSecond_mulVec_eq_zero_iff]
  refine ⟨fun ⟨hrow, hcol⟩ ↦ ?_, ?_⟩
  · rcases lt_or_ge n 2 with hn | hn
    · interval_cases n
      · exact ⟨0, 0, 0, 0, fun i ↦ i.elim0⟩
      · refine ⟨u (⟨0, by omega⟩, ⟨0, by omega⟩), 0, 0, 0, fun i j ↦ ?_⟩
        have hi : i = ⟨0, by omega⟩ := Subsingleton.elim _ _
        have hj : j = ⟨0, by omega⟩ := Subsingleton.elim _ _
        subst hi hj
        simp
    · let z : Fin n := ⟨0, by omega⟩
      let o : Fin n := ⟨1, by omega⟩
      have haff : ∀ f : Fin n → ℝ, (∃ a b : ℝ, ∀ k : Fin n, f k = a + b * (k.1 : ℝ)) →
          ∀ k : Fin n, f k = f z + (f o - f z) * (k.1 : ℝ) := by
        rintro f ⟨a, b, hf⟩ k
        have hz : f z = a := by simpa [z] using hf z
        have ho : f o = a + b := by simpa [o] using hf o
        rw [hf k, hz, ho]
        ring
      refine ⟨u (z, z), u (o, z) - u (z, z), u (z, o) - u (z, z),
        u (o, o) - u (o, z) - u (z, o) + u (z, z), fun i j ↦ ?_⟩
      have hij := haff (fun k ↦ u (i, k)) (hrow i) j
      have hiz := haff (fun k ↦ u (k, z)) (hcol z) i
      have hio := haff (fun k ↦ u (k, o)) (hcol o) i
      rw [hij, hiz, hio]
      ring
  · rintro ⟨c₀₀, c₁₀, c₀₁, c₁₁, hbilin⟩
    refine ⟨fun i ↦ ⟨c₀₀ + c₁₀ * (i.1 : ℝ), c₀₁ + c₁₁ * (i.1 : ℝ), fun j ↦ ?_⟩,
      fun j ↦ ⟨c₀₀ + c₀₁ * (j.1 : ℝ), c₁₀ + c₁₁ * (j.1 : ℝ), fun i ↦ ?_⟩⟩
    · rw [hbilin i j]
      ring
    · rw [hbilin i j]
      ring

end RegKronecker

end Papers.arxiv_2204_05740
