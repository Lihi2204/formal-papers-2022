module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vance Faber, Jörg Liesen, Petr Tichý, "On
   the Forsythe conjecture", arXiv:2209.14579, https://arxiv.org/abs/2209.14579, DOI:
   https://doi.org/10.1007/s10543-023-00991-x. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_14579.OrthogonalACI.Basic

/-!
# Block-Diagonal Orthogonal Matrices and Block-Wise $\mathrm{ACI}(1)$ Recurrences

Formalization of the $2 \times 2$ rotation blocks $G_j$, the block-diagonal orthogonal matrix
$A = \mathrm{diag}([-1], G_1, \dots, G_m, [1])$, the block-coordinate vector projections, and the
exact block-wise quadratic/norm recurrences from Section 4.3 (,
`\eqref{eqn:Dj}`, `\eqref{eqn:partitioning}`, `\eqref{eqn:blocks}`, `\eqref{eqn:zetaj}`–
`\eqref{eqn:zetam}` of `arXiv:2209.14579v1`).

All proofs run under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_14579.rotBlock2`,
  `Papers.arxiv_2209_14579.rotBlock2_mem_orthogonalGroup`: $2 \times 2$ real rotation block
  $G(c, s)$ (`\eqref{eqn:Dj}`).
- `Papers.arxiv_2209_14579.orthBlockDiag`,
  `Papers.arxiv_2209_14579.orthBlockDiag_mem_orthogonalGroup`: block-diagonal orthogonal
  matrix $\mathrm{diag}([-1], G_1, \dots, G_m, [1])$.
- `Papers.arxiv_2209_14579.orthBlockVec`, `Papers.arxiv_2209_14579.orthBlockNegOne`,
  `Papers.arxiv_2209_14579.orthBlockOne`: block-coordinate projections
  (`\eqref{eqn:partitioning}`).
- `Papers.arxiv_2209_14579.blockMult`,
  `Papers.arxiv_2209_14579.orthBlockVec_aciV_succ_norm_sq`,
  `Papers.arxiv_2209_14579.orthBlockOne_aciV_succ_norm_sq`,
  `Papers.arxiv_2209_14579.orthBlockNegOne_aciV_succ_norm_sq`: exact block-wise squared-norm
  multipliers (`\eqref{eqn:blocks}`, `\eqref{eqn:zetaj}`–`\eqref{eqn:zetam}`).

## Source correspondence

- `FabLieTic22_arXiv.tex` (`arXiv:2209.14579v1`), Section 4.3:
  - `\eqref{eqn:Dj}`: `rotBlock2`, `rotBlock2_mem_orthogonalGroup`, `orthBlockDiag`,
    `orthBlockDiag_mem_orthogonalGroup`.
  - `\eqref{eqn:partitioning}`: `orthBlockVec`, `orthBlockNegOne`, `orthBlockOne`.
  - `\eqref{eqn:blocks}` and `\eqref{eqn:zetaj}`–`\eqref{eqn:zetam}`: `blockMult`,
    `orthBlockVec_aciV_succ_norm_sq`, `orthBlockOne_aciV_succ_norm_sq`,
    `orthBlockNegOne_aciV_succ_norm_sq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_14579

open Polynomial Matrix Filter
open scoped InnerProductSpace Topology

universe u_idx

/-- Scoped `Fintype` instance for conditional `Bool` index types `if b = true then α else β`. -/
scoped instance instFintypeIfBool (b : Bool) (α β : Type u_idx) [Fintype α] [Fintype β] :
    Fintype (if b = true then α else β) :=
  match b with | true => ‹Fintype α› | false => ‹Fintype β›

/-- Scoped `DecidableEq` instance for conditional `Bool` index types `if b = true then α else β`. -/
scoped instance instDecidableEqIfBool (b : Bool) (α β : Type u_idx)
    [DecidableEq α] [DecidableEq β] :
    DecidableEq (if b = true then α else β) :=
  match b with | true => ‹DecidableEq α› | false => ‹DecidableEq β›

/-- Index type for `orthBlockDiag`: optional `[-1]`, `m` blocks of size `2`, and optional `[1]`. -/
abbrev OrthBlockIdx (m : ℕ) (hasNegOne hasOne : Bool) : Type :=
  (if hasNegOne = true then Unit else Empty) ⊕ (Fin m × Fin 2) ⊕
    (if hasOne = true then Unit else Empty)

section RotationBlocks

/-- Real $2 \times 2$ rotation block $G(c, s) = \begin{bmatrix} c & s \\ -s & c \end{bmatrix}$
(`\eqref{eqn:Dj}`). -/
@[expose] def rotBlock2 (c s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with | 0, 0 => c | 0, 1 => s | 1, 0 => -s | 1, 1 => c

/-- Definitional expansion of `rotBlock2`. -/
theorem rotBlock2_def (c s : ℝ) :
    rotBlock2 c s = Matrix.of fun i j ↦
      match i, j with | 0, 0 => c | 0, 1 => s | 1, 0 => -s | 1, 1 => c := rfl

/-- Entry `(0, 0)` of `rotBlock2 c s`. -/
@[simp] theorem rotBlock2_apply_zero_zero (c s : ℝ) : rotBlock2 c s 0 0 = c := rfl

/-- Entry `(0, 1)` of `rotBlock2 c s`. -/
@[simp] theorem rotBlock2_apply_zero_one (c s : ℝ) : rotBlock2 c s 0 1 = s := rfl

/-- Entry `(1, 0)` of `rotBlock2 c s`. -/
@[simp] theorem rotBlock2_apply_one_zero (c s : ℝ) : rotBlock2 c s 1 0 = -s := rfl

/-- Entry `(1, 1)` of `rotBlock2 c s`. -/
@[simp] theorem rotBlock2_apply_one_one (c s : ℝ) : rotBlock2 c s 1 1 = c := rfl

private lemma rotBlock2_mul_transpose (c s : ℝ) :
    rotBlock2 c s * (rotBlock2 c s)ᵀ = (c ^ 2 + s ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- A $2 \times 2$ block `rotBlock2 c s` with $c^2 + s^2 = 1$ lies in `Matrix.orthogonalGroup`. -/
theorem rotBlock2_mem_orthogonalGroup {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    rotBlock2 c s ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, rotBlock2_mul_transpose, hcs, one_smul]

/-- Cayley–Hamilton identity $G(c, s)^2 - 2 c G(c, s) + I = 0$ when $c^2 + s^2 = 1$. -/
theorem rotBlock2_sq_sub_two_mul_add_one {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    rotBlock2 c s ^ 2 - (2 * c) • rotBlock2 c s + (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith only [hcs]

private lemma rotBlock2_inner_self (c s : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    ⟪y, (rotBlock2 c s).toEuclideanLin y⟫_ℝ = c * ‖y‖ ^ 2 := by
  rw [PiLp.inner_apply, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two,
    Real.norm_eq_abs, sq_abs]; ring

/-- Quadratic form $\langle y, (G^T - \beta I)(G - \alpha I) y \rangle =
(1 - c(\alpha + \beta) + \alpha \beta) \|y\|^2$. -/
theorem rotBlock2_step_inner_self {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (α β : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    ⟪y, (((rotBlock2 c s)ᵀ - β • 1) * (rotBlock2 c s - α • 1)).toEuclideanLin y⟫_ℝ =
      (1 - c * (α + β) + α * β) * ‖y‖ ^ 2 := by
  rw [PiLp.inner_apply, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two,
    Real.norm_eq_abs, sq_abs]
  linear_combination (y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2) * hcs

/-- Squared norm $\|(G^T - \beta I)(G - \alpha I) y\|^2 =
(1 + \beta^2 - 2 c \beta)(1 + \alpha^2 - 2 c \alpha) \|y\|^2$. -/
theorem rotBlock2_step_norm_sq {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (α β : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    ‖(((rotBlock2 c s)ᵀ - β • 1) * (rotBlock2 c s - α • 1)).toEuclideanLin y‖ ^ 2 =
      (1 + β ^ 2 - 2 * c * β) * (1 + α ^ 2 - 2 * c * α) * ‖y‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two,
    Real.norm_eq_abs, sq_abs]
  linear_combination
    ((y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2) * (c ^ 2 + s ^ 2 + 1 - 2 * c * (α + β) + α ^ 2 + β ^ 2)) * hcs

/-- Block-diagonal real orthogonal matrix
$A = \mathrm{diag}([-1], G_1, \dots, G_m, [1])$ with optional $[-1]$ and $[1]$ blocks
(`\eqref{eqn:Dj}`). -/
@[expose] def orthBlockDiag {m : ℕ} (c s : Fin m → ℝ) (hasNegOne hasOne : Bool) :
    Matrix (OrthBlockIdx m hasNegOne hasOne) (OrthBlockIdx m hasNegOne hasOne) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | Sum.inl _, Sum.inl _ => -1
    | Sum.inr (Sum.inl (p, r)), Sum.inr (Sum.inl (q, t)) =>
        if p = q then rotBlock2 (c p) (s p) r t else 0
    | Sum.inr (Sum.inr _), Sum.inr (Sum.inr _) => 1
    | _, _ => 0

/-- Definitional expansion of `orthBlockDiag`. -/
theorem orthBlockDiag_def {m : ℕ} (c s : Fin m → ℝ) (hasNegOne hasOne : Bool) :
    orthBlockDiag c s hasNegOne hasOne =
      Matrix.of fun i j ↦
        match i, j with
        | Sum.inl _, Sum.inl _ => -1
        | Sum.inr (Sum.inl (p, r)), Sum.inr (Sum.inl (q, t)) =>
            if p = q then rotBlock2 (c p) (s p) r t else 0
        | Sum.inr (Sum.inr _), Sum.inr (Sum.inr _) => 1
        | _, _ => 0 := rfl

private lemma orthBlockDiag_transpose {m : ℕ} (c s : Fin m → ℝ) (hasNegOne hasOne : Bool) :
    (orthBlockDiag c s hasNegOne hasOne)ᵀ = orthBlockDiag c (-s) hasNegOne hasOne := by
  ext i j; rcases i with i | ⟨⟨p, r⟩ | i⟩ <;> rcases j with j | ⟨⟨q, t⟩ | j⟩ <;>
    simp only [orthBlockDiag, Matrix.transpose_apply, Matrix.of_apply, Pi.neg_apply]
  by_cases hpq : p = q
  · subst hpq; fin_cases r <;> fin_cases t <;> simp [rotBlock2]
  · simp [hpq, eq_comm]

/-- When $c_j^2 + s_j^2 = 1$ for every $j$, `orthBlockDiag c s hasNegOne hasOne` belongs to
`Matrix.orthogonalGroup`. -/
theorem orthBlockDiag_mem_orthogonalGroup {m : ℕ} (c s : Fin m → ℝ)
    (hasNegOne hasOne : Bool) (hcs : ∀ j, c j ^ 2 + s j ^ 2 = 1) :
    orthBlockDiag c s hasNegOne hasOne ∈
      Matrix.orthogonalGroup (OrthBlockIdx m hasNegOne hasOne) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]; ext i j
  rcases i with i | ⟨⟨p, r⟩ | i⟩ <;> rcases j with j | ⟨⟨q, t⟩ | j⟩
  · cases hasNegOne with
    | false => exact Empty.elim i
    | true => cases i; cases j; simp [orthBlockDiag, Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [orthBlockDiag, Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [orthBlockDiag, Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [orthBlockDiag, Matrix.mul_apply, Fintype.sum_sum_type]
  · simp only [orthBlockDiag, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Fintype.sum_sum_type, Fintype.sum_prod_type, mul_zero, Finset.sum_const_zero,
      add_zero, zero_add, Matrix.one_apply, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq]
    by_cases hpq : p = q
    · subst hpq; rw [Finset.sum_comm]
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, true_and]
      have hrt : ∑ x : Fin 2, rotBlock2 (c p) (s p) r x * rotBlock2 (c p) (s p) t x =
          (rotBlock2 (c p) (s p) * (rotBlock2 (c p) (s p))ᵀ) r t := by simp [Matrix.mul_apply]
      rw [hrt, rotBlock2_mul_transpose, hcs p, one_smul, Matrix.one_apply]
    · simp [hpq]
  · simp [orthBlockDiag, Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [orthBlockDiag, Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [orthBlockDiag, Matrix.mul_apply, Fintype.sum_sum_type]
  · cases hasOne with
    | false => exact Empty.elim i
    | true => cases i; cases j; simp [orthBlockDiag, Matrix.mul_apply, Fintype.sum_sum_type]

/-- Projection of a vector onto the $j$-th $2 \times 2$ block (`\eqref{eqn:partitioning}`). -/
@[expose] def orthBlockVec {m : ℕ} {hasNegOne hasOne : Bool}
    (v : EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne)) (j : Fin m) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun r : Fin 2 ↦ v.ofLp (Sum.inr (Sum.inl (j, r))))

/-- Definitional expansion of `orthBlockVec`. -/
theorem orthBlockVec_def {m : ℕ} {hasNegOne hasOne : Bool}
    (v : EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne)) (j : Fin m) :
    orthBlockVec v j =
      WithLp.toLp 2 (fun r : Fin 2 ↦ v.ofLp (Sum.inr (Sum.inl (j, r)))) := rfl

/-- Projection of a vector onto the $[-1]$ scalar block when `hasNegOne = true`. -/
@[expose] def orthBlockNegOne {m : ℕ} {hasNegOne hasOne : Bool}
    (v : EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne)) (h : hasNegOne = true) : ℝ :=
  v.ofLp (Sum.inl (cast (by simp [h]) ()))

/-- Definitional expansion of `orthBlockNegOne`. -/
theorem orthBlockNegOne_def {m : ℕ} {hasNegOne hasOne : Bool}
    (v : EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne)) (h : hasNegOne = true) :
    orthBlockNegOne v h = v.ofLp (Sum.inl (cast (by simp [h]) ())) := rfl

/-- Projection of a vector onto the $[1]$ scalar block when `hasOne = true`
(`\eqref{eqn:partitioning}`). -/
@[expose] def orthBlockOne {m : ℕ} {hasNegOne hasOne : Bool}
    (v : EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne)) (h : hasOne = true) : ℝ :=
  v.ofLp (Sum.inr (Sum.inr (cast (by simp [h]) ())))

/-- Definitional expansion of `orthBlockOne`. -/
theorem orthBlockOne_def {m : ℕ} {hasNegOne hasOne : Bool}
    (v : EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne)) (h : hasOne = true) :
    orthBlockOne v h = v.ofLp (Sum.inr (Sum.inr (cast (by simp [h]) ()))) := rfl

/-- Block projection of a difference of vectors. -/
theorem orthBlockVec_sub {m : ℕ} {hasNegOne hasOne : Bool}
    (u v : EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne)) (j : Fin m) :
    orthBlockVec (u - v) j = orthBlockVec u j - orthBlockVec v j :=
  WithLp.ofLp_injective 2 rfl

/-- Scalar `[1]`-block projection of a difference of vectors. -/
theorem orthBlockOne_sub {m : ℕ} {hasNegOne hasOne : Bool}
    (u v : EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne)) (h : hasOne = true) :
    orthBlockOne (u - v) h = orthBlockOne u h - orthBlockOne v h := rfl

/-- Decomposition of $\|v\|^2$ across the $[-1]$, $2 \times 2$, and $[1]$ blocks. -/
theorem norm_sq_eq_sum_orthBlock {m : ℕ} {hasNegOne hasOne : Bool}
    (v : EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne)) :
    ‖v‖ ^ 2 =
      (if h : hasNegOne = true then orthBlockNegOne v h ^ 2 else 0) +
      (∑ j : Fin m, ‖orthBlockVec v j‖ ^ 2) +
      (if h : hasOne = true then orthBlockOne v h ^ 2 else 0) := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Real.norm_eq_abs, sq_abs, PiLp.norm_sq_eq_of_L2, orthBlockVec_def,
    orthBlockNegOne_def, orthBlockOne_def]
  have h1 : (∑ i : if hasNegOne then Unit else Empty, v.ofLp (Sum.inl i) ^ 2) =
      if h : hasNegOne = true then v.ofLp (Sum.inl (cast (by simp [h]) ())) ^ 2 else 0 := by
    cases hasNegOne <;> simp
  have h2 : (∑ i : if hasOne then Unit else Empty, v.ofLp (Sum.inr (Sum.inr i)) ^ 2) =
      if h : hasOne = true then v.ofLp (Sum.inr (Sum.inr (cast (by simp [h]) ()))) ^ 2 else 0 := by
    cases hasOne <;> simp
  rw [h1, h2, add_assoc]

/-- A vector in block coordinates is zero iff every block component vanishes. -/
theorem orthBlock_eq_zero_iff {m : ℕ} {hasNegOne hasOne : Bool}
    (v : EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne)) :
    v = 0 ↔
      (∀ h : hasNegOne = true, orthBlockNegOne v h = 0) ∧
      (∀ j : Fin m, orthBlockVec v j = 0) ∧
      (∀ h : hasOne = true, orthBlockOne v h = 0) := by
  constructor
  · rintro rfl; exact ⟨fun _ ↦ rfl, fun _ ↦ WithLp.ofLp_injective 2 rfl, fun _ ↦ rfl⟩
  · rintro ⟨h0, hv, h1⟩
    apply WithLp.ofLp_injective 2; ext i
    rcases i with i | ⟨⟨j, r⟩ | i⟩
    · cases hasNegOne with | false => exact Empty.elim i | true => cases i; exact h0 rfl
    · exact congr_arg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp r) (hv j)
    · cases hasOne with | false => exact Empty.elim i | true => cases i; exact h1 rfl

/-- Each block component of a unit vector has squared norm at most $1$. -/
theorem orthBlock_norm_sq_le_of_norm_one {m : ℕ} {hasNegOne hasOne : Bool}
    {v : EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne)} (hv : ‖v‖ = 1) :
    (∀ h0 : hasNegOne = true, orthBlockNegOne v h0 ^ 2 ≤ 1) ∧
    (∀ j : Fin m, ‖orthBlockVec v j‖ ^ 2 ≤ 1) ∧
    (∀ h1 : hasOne = true, orthBlockOne v h1 ^ 2 ≤ 1) := by
  have hn := norm_sq_eq_sum_orthBlock v; rw [hv, one_pow] at hn
  have h0_nn : 0 ≤ (if h : hasNegOne = true then orthBlockNegOne v h ^ 2 else 0) := by
    split_ifs <;> positivity
  have hj_nn : 0 ≤ ∑ j : Fin m, ‖orthBlockVec v j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h1_nn : 0 ≤ (if h : hasOne = true then orthBlockOne v h ^ 2 else 0) := by
    split_ifs <;> positivity
  refine ⟨fun h0 ↦ ?_, fun j ↦ ?_, fun h1 ↦ ?_⟩
  · have : (if h : hasNegOne = true then orthBlockNegOne v h ^ 2 else 0) =
        orthBlockNegOne v h0 ^ 2 := by simp only [h0, ↓reduceDIte]
    linarith only [hn, this, hj_nn, h1_nn]
  · have hle := Finset.single_le_sum (f := fun j : Fin m ↦ ‖orthBlockVec v j‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    linarith only [hn, h0_nn, hle, h1_nn]
  · have : (if h : hasOne = true then orthBlockOne v h ^ 2 else 0) =
        orthBlockOne v h1 ^ 2 := by simp only [h1, ↓reduceDIte]
    linarith only [hn, h0_nn, hj_nn, this]

end RotationBlocks

section BlockActions

variable {m : ℕ} (c s : Fin m → ℝ) {hasNegOne hasOne : Bool}

/-- Action of `orthBlockDiag` on the `[-1]` block. -/
theorem orthBlockNegOne_toEuclideanLin
    (v : EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne)) (h : hasNegOne = true) :
    orthBlockNegOne ((orthBlockDiag c s hasNegOne hasOne).toEuclideanLin v) h =
      -orthBlockNegOne v h := by
  subst h; simp [orthBlockNegOne_def, orthBlockDiag, toEuclideanLin, toLpLin_apply,
    mulVec, dotProduct, Fintype.sum_sum_type]

/-- Action of `orthBlockDiag` on the $j$-th $2 \times 2$ block. -/
theorem orthBlockVec_toEuclideanLin
    (v : EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne)) (j : Fin m) :
    orthBlockVec ((orthBlockDiag c s hasNegOne hasOne).toEuclideanLin v) j =
      (rotBlock2 (c j) (s j)).toEuclideanLin (orthBlockVec v j) := by
  apply WithLp.ofLp_injective 2; ext r
  simp [orthBlockVec_def, orthBlockDiag, toEuclideanLin, toLpLin_apply,
    mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]

/-- Action of `orthBlockDiag` on the `[1]` block. -/
theorem orthBlockOne_toEuclideanLin
    (v : EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne)) (h : hasOne = true) :
    orthBlockOne ((orthBlockDiag c s hasNegOne hasOne).toEuclideanLin v) h =
      orthBlockOne v h := by
  subst h; simp [orthBlockOne_def, orthBlockDiag, toEuclideanLin, toLpLin_apply,
    mulVec, dotProduct, Fintype.sum_sum_type]

/-- Action of $(A^T - \beta I)(A - \alpha I)$ on the `[-1]` block. -/
theorem orthBlockNegOne_step_toEuclideanLin (α β : ℝ)
    (v : EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne)) (h : hasNegOne = true) :
    orthBlockNegOne
      ((((orthBlockDiag c s hasNegOne hasOne)ᵀ - β • 1) *
        (orthBlockDiag c s hasNegOne hasOne - α • 1)).toEuclideanLin v) h =
      (1 + β) * (1 + α) * orthBlockNegOne v h := by
  rw [matrix_step_toEuclideanLin, orthBlockDiag_transpose]
  change orthBlockNegOne ((orthBlockDiag c (-s) hasNegOne hasOne).toEuclideanLin
      ((orthBlockDiag c s hasNegOne hasOne).toEuclideanLin v)) h -
      α * orthBlockNegOne ((orthBlockDiag c (-s) hasNegOne hasOne).toEuclideanLin v) h -
      β * (orthBlockNegOne ((orthBlockDiag c s hasNegOne hasOne).toEuclideanLin v) h -
        α * orthBlockNegOne v h) = _
  simp only [orthBlockNegOne_toEuclideanLin]; ring

/-- Action of $(A^T - \beta I)(A - \alpha I)$ on the $j$-th $2 \times 2$ block. -/
theorem orthBlockVec_step_toEuclideanLin (α β : ℝ)
    (v : EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne)) (j : Fin m) :
    orthBlockVec
      ((((orthBlockDiag c s hasNegOne hasOne)ᵀ - β • 1) *
        (orthBlockDiag c s hasNegOne hasOne - α • 1)).toEuclideanLin v) j =
      (((rotBlock2 (c j) (s j))ᵀ - β • 1) *
        (rotBlock2 (c j) (s j) - α • 1)).toEuclideanLin (orthBlockVec v j) := by
  rw [matrix_step_toEuclideanLin, matrix_step_toEuclideanLin, orthBlockDiag_transpose]
  have hrot : (rotBlock2 (c j) (s j))ᵀ = rotBlock2 (c j) (-s j) := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [rotBlock2]
  have h1 : orthBlockVec ((orthBlockDiag c s hasNegOne hasOne).toEuclideanLin v) j =
      (rotBlock2 (c j) (s j)).toEuclideanLin (orthBlockVec v j) :=
    orthBlockVec_toEuclideanLin c s v j
  have h2 : orthBlockVec ((orthBlockDiag c (-s) hasNegOne hasOne).toEuclideanLin v) j =
      (rotBlock2 (c j) (-s j)).toEuclideanLin (orthBlockVec v j) :=
    orthBlockVec_toEuclideanLin c (-s) v j
  have h3 : orthBlockVec ((orthBlockDiag c (-s) hasNegOne hasOne).toEuclideanLin
      ((orthBlockDiag c s hasNegOne hasOne).toEuclideanLin v)) j =
      (rotBlock2 (c j) (-s j)).toEuclideanLin
        ((rotBlock2 (c j) (s j)).toEuclideanLin (orthBlockVec v j)) := by
    rw [orthBlockVec_toEuclideanLin, h1]; rfl
  apply WithLp.ofLp_injective 2; ext r
  have e1 := congr_arg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp r) h1
  have e2 := congr_arg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp r) h2
  have e3 := congr_arg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp r) h3
  simp only [orthBlockVec_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hrot]
    at e1 e2 e3 ⊢
  rw [e3, e1, e2]

/-- Action of $(A^T - \beta I)(A - \alpha I)$ on the `[1]` block. -/
theorem orthBlockOne_step_toEuclideanLin (α β : ℝ)
    (v : EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne)) (h : hasOne = true) :
    orthBlockOne
      ((((orthBlockDiag c s hasNegOne hasOne)ᵀ - β • 1) *
        (orthBlockDiag c s hasNegOne hasOne - α • 1)).toEuclideanLin v) h =
      (1 - β) * (1 - α) * orthBlockOne v h := by
  rw [matrix_step_toEuclideanLin, orthBlockDiag_transpose]
  change orthBlockOne ((orthBlockDiag c (-s) hasNegOne hasOne).toEuclideanLin
      ((orthBlockDiag c s hasNegOne hasOne).toEuclideanLin v)) h -
      α * orthBlockOne ((orthBlockDiag c (-s) hasNegOne hasOne).toEuclideanLin v) h -
      β * (orthBlockOne ((orthBlockDiag c s hasNegOne hasOne).toEuclideanLin v) h -
        α * orthBlockOne v h) = _
  simp only [orthBlockOne_toEuclideanLin]; ring

/-- Block expansion of the Rayleigh form $\langle v, A v \rangle$
for $A = \mathrm{orthBlockDiag}$. -/
theorem inner_orthBlockDiag_self (v : EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne)) :
    ⟪v, (orthBlockDiag c s hasNegOne hasOne).toEuclideanLin v⟫_ℝ =
      (if h : hasNegOne = true then -(orthBlockNegOne v h ^ 2) else 0) +
      (∑ j : Fin m, c j * ‖orthBlockVec v j‖ ^ 2) +
      (if h : hasOne = true then orthBlockOne v h ^ 2 else 0) := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have h1 : (∑ i : if hasNegOne then Unit else Empty,
      ⟪v.ofLp (Sum.inl i),
        ((orthBlockDiag c s hasNegOne hasOne).toEuclideanLin v).ofLp (Sum.inl i)⟫_ℝ) =
      if h : hasNegOne = true then -(orthBlockNegOne v h ^ 2) else 0 := by
    cases hasNegOne with
    | false => simp
    | true =>
      have hneg := orthBlockNegOne_toEuclideanLin c s v rfl
      simp only [orthBlockNegOne_def, dite_true] at hneg ⊢
      have huniv : (Finset.univ : Finset (if true = true then Unit else Empty)) = {()} := by
        ext u; cases u; simp
      rw [huniv, Finset.sum_singleton]; simp only [cast_eq] at hneg ⊢
      rw [hneg, inner_neg_right, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have h2 : (∑ j : Fin m, ∑ r : Fin 2,
      ⟪v.ofLp (Sum.inr (Sum.inl (j, r))),
        ((orthBlockDiag c s hasNegOne hasOne).toEuclideanLin v).ofLp
          (Sum.inr (Sum.inl (j, r)))⟫_ℝ) =
      ∑ j : Fin m, c j * ‖orthBlockVec v j‖ ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [← rotBlock2_inner_self (c j) (s j) (orthBlockVec v j), PiLp.inner_apply,
        ← orthBlockVec_toEuclideanLin c s v j]; rfl
  have h3 : (∑ i : if hasOne then Unit else Empty,
      ⟪v.ofLp (Sum.inr (Sum.inr i)),
        ((orthBlockDiag c s hasNegOne hasOne).toEuclideanLin v).ofLp
          (Sum.inr (Sum.inr i))⟫_ℝ) =
      if h : hasOne = true then orthBlockOne v h ^ 2 else 0 := by
    cases hasOne with
    | false => simp
    | true =>
      have hone := orthBlockOne_toEuclideanLin c s v rfl
      simp only [orthBlockOne_def, dite_true] at hone ⊢
      have huniv : (Finset.univ : Finset (if true = true then Unit else Empty)) = {()} := by
        ext u; cases u; simp
      rw [huniv, Finset.sum_singleton]; simp only [cast_eq] at hone ⊢
      rw [hone, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [h1, h2, h3, add_assoc]

/-- The block-wise multiplier $\zeta(\alpha, \beta, c) =
\left(\frac{1 + \beta^2 - 2\beta c}{1 - \beta^2}\right)
\left(\frac{1 + \alpha^2 - 2\alpha c}{1 - \alpha^2}\right)$ (`\eqref{eqn:zetaj}`). -/
@[expose] noncomputable def blockMult (α β c : ℝ) : ℝ :=
  ((1 + β ^ 2 - 2 * β * c) / (1 - β ^ 2)) * ((1 + α ^ 2 - 2 * α * c) / (1 - α ^ 2))

/-- Definitional expansion of `blockMult`. -/
theorem blockMult_def (α β c : ℝ) :
    blockMult α β c =
      ((1 + β ^ 2 - 2 * β * c) / (1 - β ^ 2)) * ((1 + α ^ 2 - 2 * α * c) / (1 - α ^ 2)) := rfl

/-- Squared-norm recurrence $\|v_{k+1}^{(j)}\|^2 = \zeta_k^{(j)} \|v_k^{(j)}\|^2$
(`\eqref{eqn:zetaj}`). -/
theorem orthBlockVec_aciV_succ_norm_sq (hc_unit : ∀ j, c j ^ 2 + s j ^ 2 = 1)
    {v₀ : EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne)} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : 2 ≤ Module.End.krylovGrade
      ((orthBlockDiag c s hasNegOne hasOne).toEuclideanLin :
        Module.End ℝ (EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne))) v₀)
    (k : ℕ) (j : Fin m) :
    ‖orthBlockVec (aciV (orthBlockDiag c s hasNegOne hasOne) 1 v₀ (k + 1)) j‖ ^ 2 =
      blockMult (orthAlpha (orthBlockDiag c s hasNegOne hasOne) v₀ k)
        (orthBeta (orthBlockDiag c s hasNegOne hasOne) v₀ k) (c j) *
      ‖orthBlockVec (aciV (orthBlockDiag c s hasNegOne hasOne) 1 v₀ k) j‖ ^ 2 := by
  let A := orthBlockDiag c s hasNegOne hasOne
  have hA := orthBlockDiag_mem_orthogonalGroup c s hasNegOne hasOne hc_unit
  rw [aciV_one_succ_eq_matrix A hv₀_norm hv₀_grade k]
  have hproj : orthBlockVec
      ((‖aciWTilde A 1 v₀ k‖ * ‖aciVTilde A 1 v₀ (k + 1)‖)⁻¹ •
        (((Aᵀ - orthBeta A v₀ k • 1) * (A - orthAlpha A v₀ k • 1)).toEuclideanLin
          (aciV A 1 v₀ k))) j =
      (‖aciWTilde A 1 v₀ k‖ * ‖aciVTilde A 1 v₀ (k + 1)‖)⁻¹ •
        (((rotBlock2 (c j) (s j))ᵀ - orthBeta A v₀ k • 1) *
          (rotBlock2 (c j) (s j) - orthAlpha A v₀ k • 1)).toEuclideanLin
            (orthBlockVec (aciV A 1 v₀ k) j) := by
    rw [← orthBlockVec_step_toEuclideanLin]; exact WithLp.ofLp_injective 2 rfl
  rw [hproj, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, mul_pow,
    norm_aciWTilde_one_sq hA hv₀_norm hv₀_grade k,
    norm_aciVTilde_one_succ_sq hA hv₀_norm hv₀_grade k,
    rotBlock2_step_norm_sq (hc_unit j), mul_inv]
  dsimp only [A, blockMult]; ring

/-- Squared-norm recurrence for the `[1]` block (`\eqref{eqn:zetam}`). -/
theorem orthBlockOne_aciV_succ_norm_sq (hc_unit : ∀ j, c j ^ 2 + s j ^ 2 = 1)
    {v₀ : EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne)} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : 2 ≤ Module.End.krylovGrade
      ((orthBlockDiag c s hasNegOne hasOne).toEuclideanLin :
        Module.End ℝ (EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne))) v₀)
    (k : ℕ) (h1 : hasOne = true) :
    orthBlockOne (aciV (orthBlockDiag c s hasNegOne hasOne) 1 v₀ (k + 1)) h1 ^ 2 =
      (((1 - orthBeta (orthBlockDiag c s hasNegOne hasOne) v₀ k) *
          (1 - orthAlpha (orthBlockDiag c s hasNegOne hasOne) v₀ k)) /
        ((1 + orthBeta (orthBlockDiag c s hasNegOne hasOne) v₀ k) *
          (1 + orthAlpha (orthBlockDiag c s hasNegOne hasOne) v₀ k))) *
      orthBlockOne (aciV (orthBlockDiag c s hasNegOne hasOne) 1 v₀ k) h1 ^ 2 := by
  let A := orthBlockDiag c s hasNegOne hasOne
  have hA := orthBlockDiag_mem_orthogonalGroup c s hasNegOne hasOne hc_unit
  have hα := orthAlpha_mem_Ioo hA hv₀_norm hv₀_grade k
  have hβ := orthBeta_mem_Ioo hA hv₀_norm hv₀_grade k
  rw [aciV_one_succ_eq_matrix A hv₀_norm hv₀_grade k]
  have hproj : orthBlockOne
      ((‖aciWTilde A 1 v₀ k‖ * ‖aciVTilde A 1 v₀ (k + 1)‖)⁻¹ •
        (((Aᵀ - orthBeta A v₀ k • 1) * (A - orthAlpha A v₀ k • 1)).toEuclideanLin
          (aciV A 1 v₀ k))) h1 =
      (‖aciWTilde A 1 v₀ k‖ * ‖aciVTilde A 1 v₀ (k + 1)‖)⁻¹ *
        ((1 - orthBeta A v₀ k) * (1 - orthAlpha A v₀ k) * orthBlockOne (aciV A 1 v₀ k) h1) := by
    rw [← orthBlockOne_step_toEuclideanLin]; rfl
  rw [hproj, mul_pow, inv_pow, mul_pow, norm_aciWTilde_one_sq hA hv₀_norm hv₀_grade k,
    norm_aciVTilde_one_succ_sq hA hv₀_norm hv₀_grade k,
    show 1 - orthAlpha A v₀ k ^ 2 = (1 - orthAlpha A v₀ k) * (1 + orthAlpha A v₀ k) by ring,
    show 1 - orthBeta A v₀ k ^ 2 = (1 - orthBeta A v₀ k) * (1 + orthBeta A v₀ k) by ring]
  have h1mα : 1 - orthAlpha A v₀ k ≠ 0 := by linarith only [hα.2]
  have h1mβ : 1 - orthBeta A v₀ k ≠ 0 := by linarith only [hβ.2]
  have h1pα : 1 + orthAlpha A v₀ k ≠ 0 := by linarith only [hα.1]
  have h1pβ : 1 + orthBeta A v₀ k ≠ 0 := by linarith only [hβ.1]
  dsimp only [A] at h1mα h1mβ h1pα h1pβ ⊢
  field_simp [h1mα, h1mβ, h1pα, h1pβ]

/-- Squared-norm recurrence for the `[-1]` block. -/
theorem orthBlockNegOne_aciV_succ_norm_sq (hc_unit : ∀ j, c j ^ 2 + s j ^ 2 = 1)
    {v₀ : EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne)} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : 2 ≤ Module.End.krylovGrade
      ((orthBlockDiag c s hasNegOne hasOne).toEuclideanLin :
        Module.End ℝ (EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne))) v₀)
    (k : ℕ) (h0 : hasNegOne = true) :
    orthBlockNegOne (aciV (orthBlockDiag c s hasNegOne hasOne) 1 v₀ (k + 1)) h0 ^ 2 =
      (((1 + orthBeta (orthBlockDiag c s hasNegOne hasOne) v₀ k) *
          (1 + orthAlpha (orthBlockDiag c s hasNegOne hasOne) v₀ k)) /
        ((1 - orthBeta (orthBlockDiag c s hasNegOne hasOne) v₀ k) *
          (1 - orthAlpha (orthBlockDiag c s hasNegOne hasOne) v₀ k))) *
      orthBlockNegOne (aciV (orthBlockDiag c s hasNegOne hasOne) 1 v₀ k) h0 ^ 2 := by
  let A := orthBlockDiag c s hasNegOne hasOne
  have hA := orthBlockDiag_mem_orthogonalGroup c s hasNegOne hasOne hc_unit
  have hα := orthAlpha_mem_Ioo hA hv₀_norm hv₀_grade k
  have hβ := orthBeta_mem_Ioo hA hv₀_norm hv₀_grade k
  rw [aciV_one_succ_eq_matrix A hv₀_norm hv₀_grade k]
  have hproj : orthBlockNegOne
      ((‖aciWTilde A 1 v₀ k‖ * ‖aciVTilde A 1 v₀ (k + 1)‖)⁻¹ •
        (((Aᵀ - orthBeta A v₀ k • 1) * (A - orthAlpha A v₀ k • 1)).toEuclideanLin
          (aciV A 1 v₀ k))) h0 =
      (‖aciWTilde A 1 v₀ k‖ * ‖aciVTilde A 1 v₀ (k + 1)‖)⁻¹ *
        ((1 + orthBeta A v₀ k) * (1 + orthAlpha A v₀ k) * orthBlockNegOne (aciV A 1 v₀ k) h0) := by
    rw [← orthBlockNegOne_step_toEuclideanLin]; rfl
  rw [hproj, mul_pow, inv_pow, mul_pow, norm_aciWTilde_one_sq hA hv₀_norm hv₀_grade k,
    norm_aciVTilde_one_succ_sq hA hv₀_norm hv₀_grade k,
    show 1 - orthAlpha A v₀ k ^ 2 = (1 - orthAlpha A v₀ k) * (1 + orthAlpha A v₀ k) by ring,
    show 1 - orthBeta A v₀ k ^ 2 = (1 - orthBeta A v₀ k) * (1 + orthBeta A v₀ k) by ring]
  have h1mα : 1 - orthAlpha A v₀ k ≠ 0 := by linarith only [hα.2]
  have h1mβ : 1 - orthBeta A v₀ k ≠ 0 := by linarith only [hβ.2]
  have h1pα : 1 + orthAlpha A v₀ k ≠ 0 := by linarith only [hα.1]
  have h1pβ : 1 + orthBeta A v₀ k ≠ 0 := by linarith only [hβ.1]
  dsimp only [A] at h1mα h1mβ h1pα h1pβ ⊢
  field_simp [h1mα, h1mβ, h1pα, h1pβ]

/-- Positivity of `blockMult α β c` when $\alpha, \beta \in (-1, 1)$ and $c^2 + s^2 = 1$,
$s \ne 0$. -/
theorem blockMult_pos {α β c s : ℝ} (hα : α ∈ Set.Ioo (-1) 1) (hβ : β ∈ Set.Ioo (-1) 1)
    (hcs : c ^ 2 + s ^ 2 = 1) (hs : s ≠ 0) : 0 < blockMult α β c := by
  have hs2 := sq_pos_of_ne_zero hs
  have h1 : 0 < 1 + β ^ 2 - 2 * β * c := by nlinarith only [sq_nonneg (β - c), hcs, hs2]
  have h2 : 0 < 1 + α ^ 2 - 2 * α * c := by nlinarith only [sq_nonneg (α - c), hcs, hs2]
  have h3 : 0 < 1 - β ^ 2 := by nlinarith only [hβ.1, hβ.2]
  have h4 : 0 < 1 - α ^ 2 := by nlinarith only [hα.1, hα.2]
  exact mul_pos (div_pos h1 h3) (div_pos h2 h4)

/-- Continuity/limit of `blockMult (α k) (β k) c` as $\alpha_k \to a \in (-1, 1)$ and
$\beta_k \to b \in (-1, 1)$. -/
theorem tendsto_blockMult {α β : ℕ → ℝ} {a b c : ℝ}
    (ha : Filter.Tendsto α Filter.atTop (𝓝 a)) (hb : Filter.Tendsto β Filter.atTop (𝓝 b))
    (ha_Ioo : a ∈ Set.Ioo (-1) 1) (hb_Ioo : b ∈ Set.Ioo (-1) 1) :
    Filter.Tendsto (fun k ↦ blockMult (α k) (β k) c) Filter.atTop (𝓝 (blockMult a b c)) := by
  have h1a : 1 - a ^ 2 ≠ 0 := by nlinarith only [ha_Ioo.1, ha_Ioo.2]
  have h1b : 1 - b ^ 2 ≠ 0 := by nlinarith only [hb_Ioo.1, hb_Ioo.2]
  exact (((tendsto_const_nhds.add (hb.pow 2)).sub
    ((tendsto_const_nhds.mul hb).mul tendsto_const_nhds)).div
    (tendsto_const_nhds.sub (hb.pow 2)) h1b).mul
    (((tendsto_const_nhds.add (ha.pow 2)).sub
      ((tendsto_const_nhds.mul ha).mul tendsto_const_nhds)).div
      (tendsto_const_nhds.sub (ha.pow 2)) h1a)

/-- If the $j$-th block of $v_0$ is nonzero, then the asymptotic multiplier `blockMult α β (c j)`
cannot exceed $1$. -/
theorem lim_le_one_of_blockVec_nz {m : ℕ} (c s : Fin m → ℝ) (hasNegOne hasOne : Bool)
    (hc_unit : ∀ j, c j ^ 2 + s j ^ 2 = 1) (hs_ne : ∀ j, s j ≠ 0)
    {v₀ : EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne)} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : 2 ≤ Module.End.krylovGrade
      ((orthBlockDiag c s hasNegOne hasOne).toEuclideanLin :
        Module.End ℝ (EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne))) v₀)
    {α β : ℝ} (hα : α ∈ Set.Ioo (-1) 1) (hβ : β ∈ Set.Ioo (-1) 1)
    (hα_lim : Filter.Tendsto (orthAlpha (orthBlockDiag c s hasNegOne hasOne) v₀) Filter.atTop (𝓝 α))
    (hβ_lim : Filter.Tendsto (orthBeta (orthBlockDiag c s hasNegOne hasOne) v₀) Filter.atTop (𝓝 β))
    (j : Fin m) (hv₀_j : orthBlockVec v₀ j ≠ 0) :
    blockMult α β (c j) ≤ 1 := by
  let A := orthBlockDiag c s hasNegOne hasOne
  have hA := orthBlockDiag_mem_orthogonalGroup c s hasNegOne hasOne hc_unit
  exact lim_le_one_of_sq_mul_bounded
    (by rw [aciV_zero]; exact sq_pos_of_pos (norm_pos_iff.mpr hv₀_j))
    (fun k ↦ blockMult_pos (orthAlpha_mem_Ioo hA hv₀_norm hv₀_grade k)
      (orthBeta_mem_Ioo hA hv₀_norm hv₀_grade k) (hc_unit j) (hs_ne j))
    (fun k ↦ (orthBlock_norm_sq_le_of_norm_one (aciV_one_norm_eq_one A hv₀_norm hv₀_grade k)).2.1 j)
    (fun k ↦ orthBlockVec_aciV_succ_norm_sq c s hc_unit hv₀_norm hv₀_grade k j)
    (tendsto_blockMult hα_lim hβ_lim hα hβ)

end BlockActions

end Papers.arxiv_2209_14579
