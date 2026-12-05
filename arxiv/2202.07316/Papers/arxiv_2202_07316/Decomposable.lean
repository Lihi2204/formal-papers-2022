module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Jiang, R. Shen, Z. Q. Meng, C. Y. Dang,
   "Optimization Conditions and Decomposable Algorithms for Convertible Nonconvex Optimization",
   arXiv:2202.07316, https://arxiv.org/abs/2202.07316. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.FritzJohn
public import Papers.arxiv_2202_07316.BasicProperties
public import Papers.arxiv_2202_07316.Defs
public import Papers.arxiv_2202_07316.OptimalityConditions
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
/-!
# Decomposable Convertible Nonconvex Optimization and Algorithm 1
Formalization of Section 4 (*Decomposable Algorithm of (CNP)*) of
*Optimization Conditions and Decomposable Algorithms for Convertible Nonconvex Optimization*
(`arXiv:2202.07316`): block decomposition operators, Definition 4.1 (`IsDecomposableCNFormOn`),
Propositions 4.1–4.2, Theorems 4.1–4.4, and Algorithm 1 with Theorem 4.5.
## Source correspondence
- `main.tex`, Section 4 (lines 695–1038): Definition 4.1,
  Propositions 4.1–4.2, Theorems 4.1–4.4, Algorithm 1, and Theorem 4.5.
## Formalization Notes
1. In Theorem 4.2, equation (38) writes `(ρ̄ / 2) d_j*` instead of the exact quadratic gradient
   `ρ • d_j*`; `theorem4_2_part2` formalizes the exact stationarity condition `ρ • d_j* + ... = 0`.
2. In Theorem 4.5(ii), `main.tex` asserts KKT multipliers with `η > 0` without a constraint
   qualification and passes to the limit along Gauss–Seidel sweeps without consecutive-step
   convergence; `theorem4_5_part2b` establishes normalized Fritz–John stationarity (`η ≥ 0`)
   under consecutive-step convergence (and unconditionally for block-separable objectives in
   `theorem4_5_part2b_separable`), and `theorem4_5_part2c_licq` recovers `η > 0` under LICQ.
-/

public section
namespace Papers.arxiv_2202_07316
open Filter Matrix Optimization Set
open scoped BigOperators Gradient InnerProductSpace Topology
universe u v w r
local notation "BX(" β ", " ι ")" => EuclideanSpace ℝ (Σ j : β, ι j)
local notation "BY(" β ", " κ ")" => EuclideanSpace ℝ (Σ j : β, κ j)
local notation "BZ(" β ", " ι ", " κ ")" =>
  EuclideanSpace ℝ ((Σ j : β, ι j) ⊕ (Σ j : β, κ j))
local notation "BW(" ι ", " κ ", " j ")" => EuclideanSpace ℝ (ι j ⊕ κ j)
local notation "BProg(" β ", " ι ", " κ ", " c ")" =>
  NonlinearProgram (EuclideanSpace ℝ ((Σ j : β, ι j) ⊕ (Σ j : β, κ j))) (Σ j : β, c j) Empty
local notation "BMat(" β ", " ι ", " κ ")" =>
  Matrix ((Σ j : β, ι j) ⊕ (Σ j : β, κ j)) ((Σ j : β, ι j) ⊕ (Σ j : β, κ j)) ℝ
/-! ### 1. Block Decomposition Coordinates and Calculus -/
section BlockDecomposition
variable {β : Type u} {ιBlock : β → Type v} {κBlock : β → Type w}
/-- Projection of primal block vector `x` onto block `j`. -/
@[expose] def xBlockProj (x : BX(β, ιBlock)) (j : β) : EuclideanSpace ℝ (ιBlock j) :=
  WithLp.toLp 2 (fun i ↦ x ⟨j, i⟩)
/-- Projection of auxiliary block vector `y` onto block `j`. -/
@[expose] def yBlockProj (y : BY(β, κBlock)) (j : β) : EuclideanSpace ℝ (κBlock j) :=
  WithLp.toLp 2 (fun k ↦ y ⟨j, k⟩)
/-- Projection of joint vector `z = (x, y)` onto block `j`'s coordinates `(x_j, y_j)`. -/
@[expose] def blockProj (z : BZ(β, ιBlock, κBlock)) (j : β) : BW(ιBlock, κBlock, j) :=
  WithLp.toLp 2 (Sum.elim (fun i ↦ z (Sum.inl ⟨j, i⟩)) (fun k ↦ z (Sum.inr ⟨j, k⟩)))
theorem xBlockProj_def (x : BX(β, ιBlock)) (j : β) :
    xBlockProj x j = WithLp.toLp 2 (fun i ↦ x ⟨j, i⟩) := rfl
theorem yBlockProj_def (y : BY(β, κBlock)) (j : β) :
    yBlockProj y j = WithLp.toLp 2 (fun k ↦ y ⟨j, k⟩) := rfl
theorem blockProj_def (z : BZ(β, ιBlock, κBlock)) (j : β) : blockProj z j =
    WithLp.toLp 2 (Sum.elim (fun i ↦ z (Sum.inl ⟨j, i⟩)) (fun k ↦ z (Sum.inr ⟨j, k⟩))) := rfl
@[simp] theorem xBlockProj_apply (x : BX(β, ιBlock)) (j : β) (i : ιBlock j) :
    xBlockProj x j i = x ⟨j, i⟩ := rfl
@[simp] theorem yBlockProj_apply (y : BY(β, κBlock)) (j : β) (k : κBlock j) :
    yBlockProj y j k = y ⟨j, k⟩ := rfl
@[simp] theorem blockProj_apply_inl (z : BZ(β, ιBlock, κBlock)) (j : β) (i : ιBlock j) :
    blockProj z j (Sum.inl i) = z (Sum.inl ⟨j, i⟩) := rfl
@[simp] theorem blockProj_apply_inr (z : BZ(β, ιBlock, κBlock)) (j : β) (k : κBlock j) :
    blockProj z j (Sum.inr k) = z (Sum.inr ⟨j, k⟩) := rfl
@[simp] theorem blockProj_pairEmb (x : BX(β, ιBlock)) (y : BY(β, κBlock)) (j : β) :
    blockProj (pairEmb x y) j = pairEmb (xBlockProj x j) (yBlockProj y j) := by
  ext s; cases s <;> simp
@[simp] theorem blockProj_zero (j : β) :
    blockProj (0 : BZ(β, ιBlock, κBlock)) j = 0 := by ext s; cases s <;> simp
@[simp] theorem blockProj_add (z₁ z₂ : BZ(β, ιBlock, κBlock)) (j : β) :
    blockProj (z₁ + z₂) j = blockProj z₁ j + blockProj z₂ j := by ext s; cases s <;> simp
@[simp] theorem blockProj_sub (z₁ z₂ : BZ(β, ιBlock, κBlock)) (j : β) :
    blockProj (z₁ - z₂) j = blockProj z₁ j - blockProj z₂ j := by ext s; cases s <;> simp
@[simp] theorem blockProj_smul (c : ℝ) (z : BZ(β, ιBlock, κBlock)) (j : β) :
    blockProj (c • z) j = c • blockProj z j := by ext s; cases s <;> simp
theorem blockProj_inj {z₁ z₂ : BZ(β, ιBlock, κBlock)}
    (h : ∀ j : β, blockProj z₁ j = blockProj z₂ j) : z₁ = z₂ := by
  ext s; rcases s with ⟨j, i⟩ | ⟨j, k⟩
  · exact congr_arg (fun w : BW(ιBlock, κBlock, j) ↦ w (Sum.inl i)) (h j)
  · exact congr_arg (fun w : BW(ιBlock, κBlock, j) ↦ w (Sum.inr k)) (h j)
/-- Zero-padded embedding of block `j`'s vector `w_j` into the joint space. -/
@[expose] def blockEmb [DecidableEq β] (j : β) (w : BW(ιBlock, κBlock, j)) :
    BZ(β, ιBlock, κBlock) :=
  WithLp.toLp 2 (Sum.elim (γ := ℝ)
    (fun p : Σ j' : β, ιBlock j' ↦ if h : p.1 = j then w (Sum.inl (h ▸ p.2)) else 0)
    (fun p : Σ j' : β, κBlock j' ↦ if h : p.1 = j then w (Sum.inr (h ▸ p.2)) else 0))
theorem blockEmb_def [DecidableEq β] (j : β) (w : BW(ιBlock, κBlock, j)) : blockEmb j w =
    WithLp.toLp 2 (Sum.elim (γ := ℝ)
      (fun p : Σ j' : β, ιBlock j' ↦ if h : p.1 = j then w (Sum.inl (h ▸ p.2)) else 0)
      (fun p : Σ j' : β, κBlock j' ↦ if h : p.1 = j then w (Sum.inr (h ▸ p.2)) else 0)) := rfl
@[simp] theorem blockEmb_apply_inl_self [DecidableEq β] (j : β)
    (w : BW(ιBlock, κBlock, j)) (i : ιBlock j) :
    blockEmb j w (Sum.inl ⟨j, i⟩) = w (Sum.inl i) := by
  simp only [blockEmb_def, WithLp.ofLp_toLp, Sum.elim_inl, ↓reduceDIte]
@[simp] theorem blockEmb_apply_inr_self [DecidableEq β] (j : β)
    (w : BW(ιBlock, κBlock, j)) (k : κBlock j) :
    blockEmb j w (Sum.inr ⟨j, k⟩) = w (Sum.inr k) := by
  simp only [blockEmb_def, WithLp.ofLp_toLp, Sum.elim_inr, ↓reduceDIte]
@[simp] theorem blockEmb_apply_inl_of_ne [DecidableEq β] {j j' : β} (hne : j' ≠ j)
    (w : BW(ιBlock, κBlock, j)) (i : ιBlock j') : blockEmb j w (Sum.inl ⟨j', i⟩) = 0 := by
  simp only [blockEmb_def, WithLp.ofLp_toLp, Sum.elim_inl]
  exact (dite_eq_right_iff (p := j' = j)).mpr fun h ↦ absurd h hne
@[simp] theorem blockEmb_apply_inr_of_ne [DecidableEq β] {j j' : β} (hne : j' ≠ j)
    (w : BW(ιBlock, κBlock, j)) (k : κBlock j') : blockEmb j w (Sum.inr ⟨j', k⟩) = 0 := by
  simp only [blockEmb_def, WithLp.ofLp_toLp, Sum.elim_inr]
  exact (dite_eq_right_iff (p := j' = j)).mpr fun h ↦ absurd h hne
@[simp] theorem blockProj_blockEmb_self [DecidableEq β] (j : β) (w : BW(ιBlock, κBlock, j)) :
    blockProj (blockEmb j w) j = w := by ext s; cases s <;> simp
@[simp] theorem blockProj_blockEmb_of_ne [DecidableEq β] {j j' : β} (hne : j' ≠ j)
    (w : BW(ιBlock, κBlock, j)) : blockProj (blockEmb j w) j' = 0 := by
  ext s; cases s <;> simp [hne]
private lemma blockEmb_ext (j : β) {z₁ z₂ : BZ(β, ιBlock, κBlock)}
    (hself : blockProj z₁ j = blockProj z₂ j)
    (hne : ∀ j' ≠ j, blockProj z₁ j' = blockProj z₂ j') : z₁ = z₂ := by
  classical
  exact blockProj_inj fun j' ↦ if h : j' = j then h ▸ hself else hne j' h
@[simp] theorem blockEmb_zero [DecidableEq β] (j : β) :
    blockEmb j (0 : BW(ιBlock, κBlock, j)) = 0 :=
  blockEmb_ext j (by simp) fun _ h ↦ by simp only [blockProj_blockEmb_of_ne h, blockProj_zero]
@[simp] theorem blockEmb_add [DecidableEq β] (j : β) (w₁ w₂ : BW(ιBlock, κBlock, j)) :
    blockEmb j (w₁ + w₂) = blockEmb j w₁ + blockEmb j w₂ :=
  blockEmb_ext j (by simp) fun _ h ↦ by
    simp only [blockProj_blockEmb_of_ne h, blockProj_add, add_zero]
@[simp] theorem blockEmb_smul [DecidableEq β] (j : β) (c : ℝ) (w : BW(ιBlock, κBlock, j)) :
    blockEmb j (c • w) = c • blockEmb j w :=
  blockEmb_ext j (by simp) fun _ h ↦ by
    simp only [blockProj_blockEmb_of_ne h, blockProj_smul, smul_zero]
private lemma blockProj_sum {α : Type*} (s : Finset α)
    (f : α → BZ(β, ιBlock, κBlock)) (j : β) :
    blockProj (∑ x ∈ s, f x) j = ∑ x ∈ s, blockProj (f x) j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
private lemma blockEmb_sum [DecidableEq β] {α : Type*} (s : Finset α) (j : β)
    (f : α → BW(ιBlock, κBlock, j)) : blockEmb j (∑ x ∈ s, f x) = ∑ x ∈ s, blockEmb j (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
theorem blockProj_sum_blockEmb [Fintype β] [DecidableEq β]
    (d : ∀ j : β, BW(ιBlock, κBlock, j)) (j : β) :
    blockProj (∑ j' : β, blockEmb j' (d j')) j = d j := by
  rw [blockProj_sum, Finset.sum_eq_single j (fun _ _ h ↦ blockProj_blockEmb_of_ne h.symm _)
    (fun h ↦ (h (Finset.mem_univ j)).elim), blockProj_blockEmb_self]
theorem sum_blockEmb_blockProj [Fintype β] [DecidableEq β] (z : BZ(β, ιBlock, κBlock)) :
    ∑ j : β, blockEmb j (blockProj z j) = z :=
  blockProj_inj fun j ↦ blockProj_sum_blockEmb (blockProj z) j
/-- Replace block `j` of `z` with `w`, written `(x_j, y_j | (x, y))` in the source. -/
@[expose] def blockUpdate [DecidableEq β] (z : BZ(β, ιBlock, κBlock))
    (j : β) (w : BW(ιBlock, κBlock, j)) : BZ(β, ιBlock, κBlock) :=
  WithLp.toLp 2 (Sum.elim (γ := ℝ)
    (fun p : Σ j' : β, ιBlock j' ↦ if h : p.1 = j then w (Sum.inl (h ▸ p.2)) else z (Sum.inl p))
    (fun p : Σ j' : β, κBlock j' ↦ if h : p.1 = j then w (Sum.inr (h ▸ p.2)) else z (Sum.inr p)))
theorem blockUpdate_def [DecidableEq β] (z : BZ(β, ιBlock, κBlock))
    (j : β) (w : BW(ιBlock, κBlock, j)) : blockUpdate z j w =
    WithLp.toLp 2 (Sum.elim (γ := ℝ)
      (fun p : Σ j' : β, ιBlock j' ↦ if h : p.1 = j then w (Sum.inl (h ▸ p.2)) else z (Sum.inl p))
      (fun p : Σ j' : β, κBlock j' ↦
        if h : p.1 = j then w (Sum.inr (h ▸ p.2)) else z (Sum.inr p))) := rfl
@[simp] theorem blockProj_blockUpdate_self [DecidableEq β] (z : BZ(β, ιBlock, κBlock))
    (j : β) (w : BW(ιBlock, κBlock, j)) : blockProj (blockUpdate z j w) j = w := by
  ext s; cases s <;> simp only [blockProj_apply_inl, blockProj_apply_inr, blockUpdate_def,
    Sum.elim_inl, Sum.elim_inr, ↓reduceDIte]
@[simp] theorem blockProj_blockUpdate_of_ne [DecidableEq β] (z : BZ(β, ιBlock, κBlock))
    {j j' : β} (hne : j' ≠ j) (w : BW(ιBlock, κBlock, j)) :
    blockProj (blockUpdate z j w) j' = blockProj z j' := by
  ext s; cases s <;>
    (simp only [blockProj_apply_inl, blockProj_apply_inr, blockUpdate_def, Sum.elim_inl,
      Sum.elim_inr]; exact (dite_eq_right_iff (p := j' = j)).mpr fun h ↦ absurd h hne)
@[simp] theorem blockUpdate_blockProj_self [DecidableEq β] (z : BZ(β, ιBlock, κBlock))
    (j : β) : blockUpdate z j (blockProj z j) = z :=
  blockEmb_ext j (by simp) fun _ h ↦ by simp only [blockProj_blockUpdate_of_ne z h]
theorem blockUpdate_add_blockEmb [DecidableEq β] (z : BZ(β, ιBlock, κBlock))
    (j : β) (w d : BW(ιBlock, κBlock, j)) :
    blockUpdate z j (w + d) = blockUpdate z j w + blockEmb j d :=
  blockEmb_ext j (by simp) fun _ h ↦ by
    simp only [blockProj_blockUpdate_of_ne z h, blockProj_add, blockProj_blockEmb_of_ne h]
    rw [add_zero]
theorem blockUpdate_affine [DecidableEq β] (z : BZ(β, ιBlock, κBlock))
    (j : β) (w₁ w₂ : BW(ιBlock, κBlock, j)) {a b : ℝ} (hab : a + b = 1) :
    blockUpdate z j (a • w₁ + b • w₂) = a • blockUpdate z j w₁ + b • blockUpdate z j w₂ :=
  blockEmb_ext j (by simp) fun _ h ↦ by
    simp only [blockProj_blockUpdate_of_ne z h, blockProj_add, blockProj_smul]
    rw [← add_smul, hab, one_smul]
/-- Principal `j`-th diagonal block submatrix `B_j(z)` of a joint matrix `B(z)`. -/
@[expose] def blockSubmatrix (B : BZ(β, ιBlock, κBlock) → BMat(β, ιBlock, κBlock))
    (z : BZ(β, ιBlock, κBlock)) (j : β) :
    Matrix (ιBlock j ⊕ κBlock j) (ιBlock j ⊕ κBlock j) ℝ :=
  (B z).submatrix (Sum.map (Sigma.mk j) (Sigma.mk j)) (Sum.map (Sigma.mk j) (Sigma.mk j))
theorem blockSubmatrix_def (B : BZ(β, ιBlock, κBlock) → BMat(β, ιBlock, κBlock))
    (z : BZ(β, ιBlock, κBlock)) (j : β) : blockSubmatrix B z j = (B z).submatrix
      (Sum.map (Sigma.mk j) (Sigma.mk j)) (Sum.map (Sigma.mk j) (Sigma.mk j)) := rfl
section FiniteBlockInner
variable [Fintype β] [∀ j, Fintype (ιBlock j)] [∀ j, Fintype (κBlock j)]
private lemma sum_sigma_block_zero {α : β → Type*} [∀ j, Fintype (α j)]
    (j : β) (f : ∀ j', α j' → ℝ) (hf : ∀ j' ≠ j, ∀ x, f j' x = 0) :
    (∑ j' : β, ∑ x : α j', f j' x) = ∑ x : α j, f j x :=
  Finset.sum_eq_single j (fun j' _ h ↦ Finset.sum_eq_zero fun x _ ↦ hf j' h x)
    (fun h ↦ (h (Finset.mem_univ j)).elim)
theorem inner_blockEmb_left [DecidableEq β] (j : β)
    (w : BW(ιBlock, κBlock, j)) (z : BZ(β, ιBlock, κBlock)) :
    ⟪blockEmb j w, z⟫_ℝ = ⟪w, blockProj z j⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type,
    Fintype.sum_sigma]
  rw [sum_sigma_block_zero j _ (fun _ h _ ↦ by simp [h]),
    sum_sigma_block_zero j _ (fun _ h _ ↦ by simp [h])]; simp
theorem inner_blockEmb_right [DecidableEq β] (j : β)
    (z : BZ(β, ιBlock, κBlock)) (w : BW(ιBlock, κBlock, j)) :
    ⟪z, blockEmb j w⟫_ℝ = ⟪blockProj z j, w⟫_ℝ := by
  rw [real_inner_comm, inner_blockEmb_left, real_inner_comm]
theorem inner_blockEmb_self [DecidableEq β] (j : β) (w₁ w₂ : BW(ιBlock, κBlock, j)) :
    ⟪blockEmb j w₁, blockEmb j w₂⟫_ℝ = ⟪w₁, w₂⟫_ℝ := by
  rw [inner_blockEmb_left, blockProj_blockEmb_self]
theorem inner_eq_sum_blockProj (z₁ z₂ : BZ(β, ιBlock, κBlock)) :
    ⟪z₁, z₂⟫_ℝ = ∑ j : β, ⟪blockProj z₁ j, blockProj z₂ j⟫_ℝ := by
  classical
  conv_lhs => rw [← sum_blockEmb_blockProj z₁]
  rw [sum_inner]; exact Finset.sum_congr rfl fun j _ ↦ inner_blockEmb_left j _ z₂
theorem norm_sq_blockEmb [DecidableEq β] (j : β) (w : BW(ιBlock, κBlock, j)) :
    ‖blockEmb j w‖ ^ 2 = ‖w‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_blockEmb_self]
theorem norm_sq_eq_sum_blockProj (z : BZ(β, ιBlock, κBlock)) :
    ‖z‖ ^ 2 = ∑ j : β, ‖blockProj z j‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_eq_sum_blockProj]
theorem dotProduct_blockSubmatrix [DecidableEq β]
    (B : BZ(β, ιBlock, κBlock) → BMat(β, ιBlock, κBlock))
    (z : BZ(β, ιBlock, κBlock)) (j : β) (d : BW(ιBlock, κBlock, j)) :
    (blockEmb j d).ofLp ⬝ᵥ (B z *ᵥ (blockEmb j d).ofLp) =
      d.ofLp ⬝ᵥ (blockSubmatrix B z j *ᵥ d.ofLp) := by
  have hrow : ∀ r : (Σ j' : β, ιBlock j') ⊕ (Σ j' : β, κBlock j'),
      (B z *ᵥ (blockEmb j d).ofLp) r =
        ∑ q : ιBlock j ⊕ κBlock j, B z r (Sum.map (Sigma.mk j) (Sigma.mk j) q) * d.ofLp q := by
    intro r; simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sigma]
    rw [sum_sigma_block_zero j _ (fun _ h _ ↦ by simp [h]),
      sum_sigma_block_zero j _ (fun _ h _ ↦ by simp [h])]; simp
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_sigma]
  rw [sum_sigma_block_zero j _ (fun _ h _ ↦ by simp [h]),
    sum_sigma_block_zero j _ (fun _ h _ ↦ by simp [h])]
  simp only [blockEmb_apply_inl_self, blockEmb_apply_inr_self, hrow]
  simp [Matrix.mulVec, dotProduct, blockSubmatrix_def]
omit [Fintype β] [∀ j, Fintype (ιBlock j)] [∀ j, Fintype (κBlock j)] in
theorem posSemidef_blockSubmatrix [Finite β] [∀ j, Finite (ιBlock j)] [∀ j, Finite (κBlock j)]
    {B : BZ(β, ιBlock, κBlock) → BMat(β, ιBlock, κBlock)}
    {z : BZ(β, ιBlock, κBlock)} (hB : (B z).PosSemidef) (j : β) :
    (blockSubmatrix B z j).PosSemidef := by
  classical
  let _ := Fintype.ofFinite β; let _ := fun j ↦ Fintype.ofFinite (ιBlock j)
  let _ := fun j ↦ Fintype.ofFinite (κBlock j)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun d ↦ ?_
  · ext a b; simpa [blockSubmatrix_def] using congr_fun (congr_fun hB.isHermitian.eq
      (Sum.map (Sigma.mk j) (Sigma.mk j) a)) (Sum.map (Sigma.mk j) (Sigma.mk j) b)
  · have hnn := hB.dotProduct_mulVec_nonneg (blockEmb j (WithLp.toLp 2 d)).ofLp
    simp only [star_trivial] at hnn ⊢; rw [dotProduct_blockSubmatrix] at hnn; simpa using hnn
omit [Fintype β] [∀ j, Fintype (ιBlock j)] [∀ j, Fintype (κBlock j)] in
theorem posDef_blockSubmatrix [Finite β] [∀ j, Finite (ιBlock j)] [∀ j, Finite (κBlock j)]
    {B : BZ(β, ιBlock, κBlock) → BMat(β, ιBlock, κBlock)}
    {z : BZ(β, ιBlock, κBlock)} (hB : (B z).PosDef) (j : β) :
    (blockSubmatrix B z j).PosDef := by
  classical
  let _ := Fintype.ofFinite β; let _ := fun j ↦ Fintype.ofFinite (ιBlock j)
  let _ := fun j ↦ Fintype.ofFinite (κBlock j)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (posSemidef_blockSubmatrix hB.posSemidef j).isHermitian fun d hd ↦ ?_
  have hd' : (blockEmb j (WithLp.toLp 2 d)).ofLp ≠ 0 := by
    intro h0; apply hd
    have h1 : blockProj (blockEmb j (WithLp.toLp 2 d)) j = blockProj 0 j := by
      congr 1; exact WithLp.ofLp_injective _ (by simpa using h0)
    rw [blockProj_blockEmb_self, blockProj_zero] at h1
    ext s; simpa using congr_arg (fun w : BW(ιBlock, κBlock, j) ↦ w s) h1
  have hpos := hB.dotProduct_mulVec_pos hd'
  simp only [star_trivial] at hpos ⊢; rw [dotProduct_blockSubmatrix] at hpos; simpa using hpos
private noncomputable def blockProjCLM (j : β) :
    BZ(β, ιBlock, κBlock) →L[ℝ] BW(ιBlock, κBlock, j) :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ blockProj z j, map_add' := fun z₁ z₂ ↦ blockProj_add z₁ z₂ j,
      map_smul' := fun c z ↦ by simp }
    1 fun z ↦ by
      have hsq : ‖blockProj z j‖ ^ 2 ≤ ‖z‖ ^ 2 := norm_sq_eq_sum_blockProj z ▸
        Finset.single_le_sum (fun j' _ ↦ sq_nonneg ‖blockProj z j'‖) (Finset.mem_univ j)
      have hle : ‖blockProj z j‖ ≤ ‖z‖ := by
        nlinarith [norm_nonneg (blockProj z j), norm_nonneg z]
      simpa using hle
private noncomputable def blockEmbCLM [DecidableEq β] (j : β) :
    BW(ιBlock, κBlock, j) →L[ℝ] BZ(β, ιBlock, κBlock) :=
  LinearMap.mkContinuous
    { toFun := blockEmb j, map_add' := blockEmb_add j, map_smul' := fun c w ↦ by simp }
    1 fun w ↦ by
      have hsq := norm_sq_blockEmb j w
      have hle : ‖blockEmb j w‖ ≤ ‖w‖ := by nlinarith [norm_nonneg (blockEmb j w), norm_nonneg w]
      simpa using hle
omit [Fintype β] [∀ j, Fintype (ιBlock j)] [∀ j, Fintype (κBlock j)] in
theorem continuous_blockProj [Finite β] [∀ j, Finite (ιBlock j)] [∀ j, Finite (κBlock j)]
    (j : β) : Continuous (fun z : BZ(β, ιBlock, κBlock) ↦ blockProj z j) := by
  let _ := Fintype.ofFinite β; let _ := fun j ↦ Fintype.ofFinite (ιBlock j)
  let _ := fun j ↦ Fintype.ofFinite (κBlock j); exact (blockProjCLM j).continuous
omit [Fintype β] [∀ j, Fintype (ιBlock j)] [∀ j, Fintype (κBlock j)] in
theorem continuous_blockEmb [Finite β] [∀ j, Finite (ιBlock j)] [∀ j, Finite (κBlock j)]
    [DecidableEq β] (j : β) : Continuous (blockEmb j : BW(ιBlock, κBlock, j) → _) := by
  let _ := Fintype.ofFinite β; let _ := fun j ↦ Fintype.ofFinite (ιBlock j)
  let _ := fun j ↦ Fintype.ofFinite (κBlock j); exact (blockEmbCLM j).continuous
private lemma hasFDerivAt_blockUpdate [DecidableEq β] (z : BZ(β, ιBlock, κBlock))
    (j : β) (w : BW(ιBlock, κBlock, j)) : HasFDerivAt (blockUpdate z j) (blockEmbCLM j) w := by
  have hdecomp : blockUpdate z j = fun u ↦ blockUpdate z j 0 + blockEmbCLM j u := by
    ext u s; simpa [blockEmbCLM] using congr_arg (fun v : BZ(β, ιBlock, κBlock) ↦ v.ofLp s)
      (blockUpdate_add_blockEmb z j 0 u)
  rw [hdecomp]; exact (blockEmbCLM j).hasFDerivAt.const_add (blockUpdate z j 0)
theorem hasGradientAt_comp_blockUpdate [DecidableEq β]
    {φ : BZ(β, ιBlock, κBlock) → ℝ} {z : BZ(β, ιBlock, κBlock)}
    {j : β} {w : BW(ιBlock, κBlock, j)}
    (hdiff : DifferentiableAt ℝ φ (blockUpdate z j w)) :
    HasGradientAt (fun u ↦ φ (blockUpdate z j u)) (blockProj (∇ φ (blockUpdate z j w)) j) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hdiff.hasFDerivAt.comp w (hasFDerivAt_blockUpdate z j w)).congr_fderiv ?_
  ext d; dsimp [blockEmbCLM]; rw [← inner_gradient_left, inner_blockEmb_right]
theorem gradient_comp_blockUpdate [DecidableEq β]
    {φ : BZ(β, ιBlock, κBlock) → ℝ} {z : BZ(β, ιBlock, κBlock)}
    {j : β} {w : BW(ιBlock, κBlock, j)}
    (hdiff : DifferentiableAt ℝ φ (blockUpdate z j w)) :
    ∇ (fun u ↦ φ (blockUpdate z j u)) w = blockProj (∇ φ (blockUpdate z j w)) j :=
  (hasGradientAt_comp_blockUpdate hdiff).gradient
theorem hasGradientAt_comp_blockProj [DecidableEq β] {j : β}
    {ψ : BW(ιBlock, κBlock, j) → ℝ} {z : BZ(β, ιBlock, κBlock)}
    (hdiff : DifferentiableAt ℝ ψ (blockProj z j)) :
    HasGradientAt (fun z' ↦ ψ (blockProj z' j)) (blockEmb j (∇ ψ (blockProj z j))) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hdiff.hasFDerivAt.comp z (blockProjCLM j).hasFDerivAt).congr_fderiv ?_
  ext d; dsimp [blockProjCLM]; rw [← inner_gradient_left, inner_blockEmb_left]
omit [Fintype β] [∀ j, Fintype (ιBlock j)] [∀ j, Fintype (κBlock j)] in
theorem continuous_gradient_of_contDiff_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (∇ φ) := by
  have heq : ∇ φ = fun x ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ φ x) := by ext x; rfl
  rw [heq]
  exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hφ.continuous_fderiv one_ne_zero)
end FiniteBlockInner
end BlockDecomposition

/-! ### 2. Block Subproblems, Descent Sets, and Decomposable CN Forms (Definition 4.1) -/
section DecomposableDefinitions
variable {β : Type u} {ιBlock : β → Type v} {κBlock : β → Type w} {ιConBlock : β → Type r}
  (P : BProg(β, ιBlock, κBlock, ιConBlock))
  (gBlock : ∀ j : β, BW(ιBlock, κBlock, j) → ιConBlock j → ℝ)
/-- Block objective slice `w_j ↦ g(x_j, y_j | (x, y))`. -/
@[expose] def blockSliceObj [DecidableEq β]
    (z : BZ(β, ιBlock, κBlock)) (j : β) (w : BW(ιBlock, κBlock, j)) : ℝ :=
  P.obj (blockUpdate z j w)
theorem blockSliceObj_def [DecidableEq β] (z : BZ(β, ιBlock, κBlock)) (j : β) :
    blockSliceObj P z j = fun w ↦ P.obj (blockUpdate z j w) := rfl
@[simp] theorem blockSliceObj_apply [DecidableEq β] (z : BZ(β, ιBlock, κBlock))
    (j : β) (w : BW(ιBlock, κBlock, j)) :
    blockSliceObj P z j w = P.obj (blockUpdate z j w) := rfl
/-- Block feasible set `X(g_j) = {w_j | ∀ i, g_{ji}(w_j) = 0}`. -/
@[expose] def blockFeasibleSet (j : β) : Set (BW(ιBlock, κBlock, j)) :=
  {w | ∀ i : ιConBlock j, gBlock j w i = 0}
theorem blockFeasibleSet_def (j : β) :
    blockFeasibleSet gBlock j = {w | ∀ i : ιConBlock j, gBlock j w i = 0} := rfl
@[simp] theorem mem_blockFeasibleSet_iff {gBlock} {j : β} {w : BW(ιBlock, κBlock, j)} :
    w ∈ blockFeasibleSet gBlock j ↔ ∀ i : ιConBlock j, gBlock j w i = 0 := Iff.rfl
/-- Block linearized feasible direction cone `T_j(x_j*, y_j*)`. -/
@[expose] noncomputable def blockTangentDirCone
    [∀ j, Fintype (ιBlock j)] [∀ j, Fintype (κBlock j)]
    (j : β) (wStar : BW(ιBlock, κBlock, j)) : Set (BW(ιBlock, κBlock, j)) :=
  {d | ∀ i : ιConBlock j, ⟪∇ (fun w ↦ gBlock j w i) wStar, d⟫_ℝ ≤ 0}
theorem blockTangentDirCone_def [∀ j, Fintype (ιBlock j)] [∀ j, Fintype (κBlock j)]
    (j : β) (wStar : BW(ιBlock, κBlock, j)) : blockTangentDirCone gBlock j wStar =
      {d | ∀ i : ιConBlock j, ⟪∇ (fun w ↦ gBlock j w i) wStar, d⟫_ℝ ≤ 0} := rfl
@[simp] theorem mem_blockTangentDirCone_iff [∀ j, Fintype (ιBlock j)] [∀ j, Fintype (κBlock j)]
    {gBlock} {j : β} {wStar d : BW(ιBlock, κBlock, j)} :
    d ∈ blockTangentDirCone gBlock j wStar ↔
      ∀ i : ιConBlock j, ⟪∇ (fun w ↦ gBlock j w i) wStar, d⟫_ℝ ≤ 0 := Iff.rfl
/-- Block uniform quadratic descent set `K_{uj}(x_j*, y_j*)`. -/
@[expose] noncomputable def blockUniformDescentSet [Fintype β]
    [∀ j, Fintype (ιBlock j)] [∀ j, Fintype (κBlock j)]
    (ρ : ℝ) (zStar : BZ(β, ιBlock, κBlock)) (j : β) : Set (BW(ιBlock, κBlock, j)) :=
  {w | ⟪blockProj (∇ P.obj zStar) j, w - blockProj zStar j⟫_ℝ +
    (ρ / 2 : ℝ) * ‖w - blockProj zStar j‖ ^ 2 < 0}
theorem blockUniformDescentSet_def [Fintype β]
    [∀ j, Fintype (ιBlock j)] [∀ j, Fintype (κBlock j)]
    (ρ : ℝ) (zStar : BZ(β, ιBlock, κBlock)) (j : β) :
    blockUniformDescentSet P ρ zStar j =
      {w | ⟪blockProj (∇ P.obj zStar) j, w - blockProj zStar j⟫_ℝ +
        (ρ / 2 : ℝ) * ‖w - blockProj zStar j‖ ^ 2 < 0} := rfl
@[simp] theorem mem_blockUniformDescentSet_iff [Fintype β]
    [∀ j, Fintype (ιBlock j)] [∀ j, Fintype (κBlock j)]
    (P : BProg(β, ιBlock, κBlock, ιConBlock)) (ρ : ℝ)
    (zStar : BZ(β, ιBlock, κBlock)) (j : β) (w : BW(ιBlock, κBlock, j)) :
    w ∈ blockUniformDescentSet P ρ zStar j ↔
      ⟪blockProj (∇ P.obj zStar) j, w - blockProj zStar j⟫_ℝ +
        (ρ / 2 : ℝ) * ‖w - blockProj zStar j‖ ^ 2 < 0 := Iff.rfl
/-- Block linear descent set `K_{cj}(x_j*, y_j*)`. -/
@[expose] noncomputable def blockLinearDescentSet [Fintype β]
    [∀ j, Fintype (ιBlock j)] [∀ j, Fintype (κBlock j)]
    (zStar : BZ(β, ιBlock, κBlock)) (j : β) : Set (BW(ιBlock, κBlock, j)) :=
  {w | ⟪blockProj (∇ P.obj zStar) j, w - blockProj zStar j⟫_ℝ < 0}
theorem blockLinearDescentSet_def [Fintype β]
    [∀ j, Fintype (ιBlock j)] [∀ j, Fintype (κBlock j)]
    (zStar : BZ(β, ιBlock, κBlock)) (j : β) :
    blockLinearDescentSet P zStar j =
      {w | ⟪blockProj (∇ P.obj zStar) j, w - blockProj zStar j⟫_ℝ < 0} := rfl
@[simp] theorem mem_blockLinearDescentSet_iff [Fintype β]
    [∀ j, Fintype (ιBlock j)] [∀ j, Fintype (κBlock j)]
    (P : BProg(β, ιBlock, κBlock, ιConBlock))
    (zStar : BZ(β, ιBlock, κBlock)) (j : β) (w : BW(ιBlock, κBlock, j)) :
    w ∈ blockLinearDescentSet P zStar j ↔
      ⟪blockProj (∇ P.obj zStar) j, w - blockProj zStar j⟫_ℝ < 0 := Iff.rfl
/-- **Definition 4.1 (Decomposable CN form)**: `P` is a CN form of `f` on `S₁ × S₂` whose
equality constraints partition into block-local constraints `g_{ji}(x_j, y_j) = 0`. -/
@[expose] def IsDecomposableCNFormOn
    (S₁ : Set (BX(β, ιBlock))) (S₂ : Set (BY(β, κBlock))) (f : BX(β, ιBlock) → ℝ) : Prop :=
  IsCNFormOn P S₁ S₂ f ∧
  ∀ (j : β) (i : ιConBlock j) (z : BZ(β, ιBlock, κBlock)),
    P.eqCon ⟨j, i⟩ z = gBlock j (blockProj z j) i
theorem isDecomposableCNFormOn_def
    (S₁ : Set (BX(β, ιBlock))) (S₂ : Set (BY(β, κBlock))) (f : BX(β, ιBlock) → ℝ) :
    IsDecomposableCNFormOn P gBlock S₁ S₂ f = (IsCNFormOn P S₁ S₂ f ∧
      ∀ (j : β) (i : ιConBlock j) (z : BZ(β, ιBlock, κBlock)),
        P.eqCon ⟨j, i⟩ z = gBlock j (blockProj z j) i) := rfl
variable {P gBlock}
  {S₁ : Set (BX(β, ιBlock))} {S₂ : Set (BY(β, κBlock))} {f : BX(β, ιBlock) → ℝ}
/-- Cartesian product decomposition `X(g) = ∏_j X(g_j)` (`main.tex` equation (8)). -/
theorem cnFeasibleSet_iff_forall_block
    (hdeconv : IsDecomposableCNFormOn P gBlock S₁ S₂ f) {z : BZ(β, ιBlock, κBlock)} :
    z ∈ cnFeasibleSet P univ univ ↔ ∀ j : β, blockProj z j ∈ blockFeasibleSet gBlock j := by
  rw [isDecomposableCNFormOn_def] at hdeconv; rw [mem_cnFeasibleSet_iff]
  simp only [mem_univ, true_and, mem_blockFeasibleSet_iff, Sigma.forall, hdeconv.2]
theorem gradient_eqCon_eq_blockEmb [Fintype β] [DecidableEq β]
    [∀ j, Fintype (ιBlock j)] [∀ j, Fintype (κBlock j)]
    (hdeconv : IsDecomposableCNFormOn P gBlock S₁ S₂ f)
    {j : β} {i : ιConBlock j} {z : BZ(β, ιBlock, κBlock)}
    (hdiff : DifferentiableAt ℝ (fun w ↦ gBlock j w i) (blockProj z j)) :
    ∇ (P.eqCon ⟨j, i⟩) z = blockEmb j (∇ (fun w ↦ gBlock j w i) (blockProj z j)) := by
  rw [isDecomposableCNFormOn_def] at hdeconv
  rw [show P.eqCon ⟨j, i⟩ = fun z' ↦ gBlock j (blockProj z' j) i from
    funext fun z' ↦ hdeconv.2 j i z']
  exact (hasGradientAt_comp_blockProj hdiff).gradient
theorem differentiableAt_eqCon_of_decomposable [Finite β]
    [∀ j, Finite (ιBlock j)] [∀ j, Finite (κBlock j)]
    (hdeconv : IsDecomposableCNFormOn P gBlock S₁ S₂ f) {z : BZ(β, ιBlock, κBlock)}
    (hdiff : ∀ (j : β) (i : ιConBlock j),
      DifferentiableAt ℝ (fun w ↦ gBlock j w i) (blockProj z j))
    (p : Σ j : β, ιConBlock j) : DifferentiableAt ℝ (P.eqCon p) z := by
  classical
  let _ := Fintype.ofFinite β; let _ := fun j ↦ Fintype.ofFinite (ιBlock j)
  let _ := fun j ↦ Fintype.ofFinite (κBlock j); rcases p with ⟨j, i⟩
  rw [isDecomposableCNFormOn_def] at hdeconv
  rw [show P.eqCon ⟨j, i⟩ = fun z' ↦ gBlock j (blockProj z' j) i from
    funext fun z' ↦ hdeconv.2 j i z']
  exact (hasGradientAt_comp_blockProj (hdiff j i)).differentiableAt
end DecomposableDefinitions

/-! ### 3. Propositions 4.1 and 4.2 -/
section Propositions41And42
variable {β : Type u} [Fintype β] {ιBlock : β → Type v} {κBlock : β → Type w}
  {ιConBlock : β → Type r} [∀ j, Fintype (ιBlock j)] [∀ j, Fintype (κBlock j)]
  {P : BProg(β, ιBlock, κBlock, ιConBlock)}
  {gBlock : ∀ j : β, BW(ιBlock, κBlock, j) → ιConBlock j → ℝ}
  {S₁ : Set (BX(β, ιBlock))} {S₂ : Set (BY(β, κBlock))} {f : BX(β, ιBlock) → ℝ}
/-- **Proposition 4.1**: for a decomposable CN form, `T(x*, y*) = ∏_j T_j(x_j*, y_j*)`. -/
theorem mem_tangentDirCone_iff_forall_block
    (hdeconv : IsDecomposableCNFormOn P gBlock S₁ S₂ f) {zStar : BZ(β, ιBlock, κBlock)}
    (hdiffEq : ∀ (j : β) (i : ιConBlock j),
      DifferentiableAt ℝ (fun w ↦ gBlock j w i) (blockProj zStar j))
    {d : BZ(β, ιBlock, κBlock)} :
    d ∈ tangentDirCone P zStar ↔
      ∀ j : β, blockProj d j ∈ blockTangentDirCone gBlock j (blockProj zStar j) := by
  classical
  rw [mem_tangentDirCone_iff, Sigma.forall]; refine forall_congr' fun j ↦ ?_
  rw [mem_blockTangentDirCone_iff]; refine forall_congr' fun i ↦ ?_
  rw [gradient_eqCon_eq_blockEmb hdeconv (hdiffEq j i), inner_blockEmb_left]
omit [Fintype β] [∀ j, Fintype (ιBlock j)] [∀ j, Fintype (κBlock j)] in
/-- **Proposition 4.2 (convexity)**: block restriction preserves convexity. -/
theorem convexOn_blockSliceObj [DecidableEq β] (hconv : ConvexOn ℝ univ P.obj)
    (z : BZ(β, ιBlock, κBlock)) (j : β) : ConvexOn ℝ univ (blockSliceObj P z j) := by
  refine ⟨convex_univ, fun w₁ _ w₂ _ a b ha hb hab ↦ ?_⟩
  simp only [blockSliceObj_apply, blockUpdate_affine z j w₁ w₂ hab]
  exact hconv.2 (mem_univ _) (mem_univ _) ha hb hab
/-- **Proposition 4.2 (weak uniform convexity with matrix)**: block restriction preserves weak
uniform convexity with principal submatrix `w_j ↦ B_j(x_j, y_j | (x, y))`. -/
theorem isWeakUniformConvexWithOn_blockSliceObj [DecidableEq β]
    {B : BZ(β, ιBlock, κBlock) → BMat(β, ιBlock, κBlock)}
    (hw : IsWeakUniformConvexWithOn univ P.obj B)
    (z : BZ(β, ιBlock, κBlock)) (j : β) :
    IsWeakUniformConvexWithOn univ (blockSliceObj P z j)
      (fun w ↦ blockSubmatrix B (blockUpdate z j w) j) := by
  rw [isWeakUniformConvexWithOn_def] at hw ⊢; rcases hw with ⟨_, hdiff, hPSD, hbound⟩
  refine ⟨convex_univ,
    fun w _ ↦ (hasGradientAt_comp_blockUpdate (hdiff _ (mem_univ _))).differentiableAt,
    fun w _ ↦ posSemidef_blockSubmatrix (hPSD _ (mem_univ _)) j, fun w _ d _ ↦ ?_⟩
  rw [blockSliceObj_def]; dsimp only
  rw [gradient_comp_blockUpdate (hdiff _ (mem_univ _)), ← inner_blockEmb_right,
    ← dotProduct_blockSubmatrix, blockUpdate_add_blockEmb]
  exact hbound (blockUpdate z j w) (mem_univ _) (blockEmb j d) (mem_univ _)
/-- **Proposition 4.2 (weak uniform convexity)**: block restriction preserves weak uniform
convexity. -/
theorem isWeakUniformConvexOn_blockSliceObj [DecidableEq β]
    (hw : IsWeakUniformConvexOn univ P.obj) (z : BZ(β, ιBlock, κBlock)) (j : β) :
    IsWeakUniformConvexOn univ (blockSliceObj P z j) := by
  rw [isWeakUniformConvexOn_def] at hw ⊢
  rcases hw with ⟨B, hB⟩; exact ⟨_, isWeakUniformConvexWithOn_blockSliceObj hB z j⟩
/-- **Proposition 4.2 (strong uniform convexity with matrix)**: block restriction preserves
strong uniform convexity with principal submatrix `w_j ↦ B_j(x_j, y_j | (x, y))`. -/
theorem isStrongUniformConvexWithOn_blockSliceObj [DecidableEq β]
    {B : BZ(β, ιBlock, κBlock) → BMat(β, ιBlock, κBlock)}
    (hs : IsStrongUniformConvexWithOn univ P.obj B)
    (z : BZ(β, ιBlock, κBlock)) (j : β) :
    IsStrongUniformConvexWithOn univ (blockSliceObj P z j)
      (fun w ↦ blockSubmatrix B (blockUpdate z j w) j) := by
  rw [isStrongUniformConvexWithOn_def] at hs ⊢; rcases hs with ⟨_, hdiff, hPD, hbound⟩
  refine ⟨convex_univ,
    fun w _ ↦ (hasGradientAt_comp_blockUpdate (hdiff _ (mem_univ _))).differentiableAt,
    fun w _ ↦ posDef_blockSubmatrix (hPD _ (mem_univ _)) j, fun w _ d _ ↦ ?_⟩
  rw [blockSliceObj_def]; dsimp only
  rw [gradient_comp_blockUpdate (hdiff _ (mem_univ _)), ← inner_blockEmb_right,
    ← dotProduct_blockSubmatrix, blockUpdate_add_blockEmb]
  exact hbound (blockUpdate z j w) (mem_univ _) (blockEmb j d) (mem_univ _)
/-- **Proposition 4.2 (strong uniform convexity)**: block restriction preserves strong uniform
convexity. -/
theorem isStrongUniformConvexOn_blockSliceObj [DecidableEq β]
    (hs : IsStrongUniformConvexOn univ P.obj) (z : BZ(β, ιBlock, κBlock)) (j : β) :
    IsStrongUniformConvexOn univ (blockSliceObj P z j) := by
  rw [isStrongUniformConvexOn_def] at hs ⊢
  rcases hs with ⟨B, hB⟩; exact ⟨_, isStrongUniformConvexWithOn_blockSliceObj hB z j⟩
/-- **Proposition 4.2 (uniform convexity)**: block restriction preserves uniform convexity with
the same modulus `ρ > 0`. -/
theorem isUniformConvexOn_blockSliceObj [DecidableEq β]
    (hu : IsUniformConvexOn univ P.obj) (z : BZ(β, ιBlock, κBlock)) (j : β) :
    IsUniformConvexOn univ (blockSliceObj P z j) := by
  rw [isUniformConvexOn_def] at hu ⊢; rcases hu with ⟨_, hdiff, ρ, hρ, hbound⟩
  refine ⟨convex_univ,
    fun w _ ↦ (hasGradientAt_comp_blockUpdate (hdiff _ (mem_univ _))).differentiableAt,
    ρ, hρ, fun w _ d _ ↦ ?_⟩
  rw [blockSliceObj_def]; dsimp only
  rw [gradient_comp_blockUpdate (hdiff _ (mem_univ _)), ← inner_blockEmb_right,
    ← norm_sq_blockEmb j d, blockUpdate_add_blockEmb]
  exact hbound (blockUpdate z j w) (mem_univ _) (blockEmb j d) (mem_univ _)
end Propositions41And42

/-! ### 4. Decomposable Optimality Theorems (Theorems 4.1, 4.2, 4.3, 4.4) -/
section Theorems41To44
variable {β : Type u} [Fintype β] {ιBlock : β → Type v} {κBlock : β → Type w}
  {ιConBlock : β → Type r} [∀ j, Fintype (ιBlock j)] [∀ j, Fintype (κBlock j)]
  {P : BProg(β, ιBlock, κBlock, ιConBlock)}
  {gBlock : ∀ j : β, BW(ιBlock, κBlock, j) → ιConBlock j → ℝ} {f : BX(β, ιBlock) → ℝ}
private lemma isMinOn_lcnp_of_block [DecidableEq β]
    (hdeconv : IsDecomposableCNFormOn P gBlock univ univ f) {zStar : BZ(β, ιBlock, κBlock)}
    (hdiffEq : ∀ (j : β) (i : ιConBlock j),
      DifferentiableAt ℝ (fun w ↦ gBlock j w i) (blockProj zStar j))
    {dStarBlock : ∀ j : β, BW(ιBlock, κBlock, j)}
    (hdStar : ∀ j : β, dStarBlock j ∈ blockTangentDirCone gBlock j (blockProj zStar j))
    (hmin : ∀ j : β, IsMinOn (fun d ↦ ⟪blockProj (∇ P.obj zStar) j, d⟫_ℝ)
      (blockTangentDirCone gBlock j (blockProj zStar j)) (dStarBlock j)) :
    (∑ j : β, blockEmb j (dStarBlock j)) ∈ tangentDirCone P zStar ∧
    IsMinOn (lcnpObj P zStar) (tangentDirCone P zStar)
      (∑ j : β, blockEmb j (dStarBlock j)) := by
  have hproj := blockProj_sum_blockEmb dStarBlock
  refine ⟨(mem_tangentDirCone_iff_forall_block hdeconv hdiffEq).mpr fun j ↦ by
    rw [hproj j]; exact hdStar j, fun d hd ↦ ?_⟩
  have hd_block := (mem_tangentDirCone_iff_forall_block hdeconv hdiffEq).mp hd
  change ⟪∇ P.obj zStar, ∑ j : β, blockEmb j (dStarBlock j)⟫_ℝ ≤ ⟪∇ P.obj zStar, d⟫_ℝ
  rw [inner_eq_sum_blockProj _ (∑ j : β, blockEmb j (dStarBlock j)), inner_eq_sum_blockProj _ d]
  exact Finset.sum_le_sum fun j _ ↦ by rw [hproj j]; exact hmin j (hd_block j)
private lemma isMinOn_ucnp_of_block [DecidableEq β]
    (hdeconv : IsDecomposableCNFormOn P gBlock univ univ f) {zStar : BZ(β, ιBlock, κBlock)}
    (hdiffEq : ∀ (j : β) (i : ιConBlock j),
      DifferentiableAt ℝ (fun w ↦ gBlock j w i) (blockProj zStar j))
    {ρ : ℝ} {dStarBlock : ∀ j : β, BW(ιBlock, κBlock, j)}
    (hdStar : ∀ j : β, dStarBlock j ∈ blockTangentDirCone gBlock j (blockProj zStar j))
    (hmin : ∀ j : β,
      IsMinOn (fun d ↦ ⟪blockProj (∇ P.obj zStar) j, d⟫_ℝ + (ρ / 2 : ℝ) * ‖d‖ ^ 2)
        (blockTangentDirCone gBlock j (blockProj zStar j)) (dStarBlock j)) :
    (∑ j : β, blockEmb j (dStarBlock j)) ∈ tangentDirCone P zStar ∧
    IsMinOn (ucnpObj P ρ zStar) (tangentDirCone P zStar)
      (∑ j : β, blockEmb j (dStarBlock j)) := by
  have hproj := blockProj_sum_blockEmb dStarBlock
  have hucnp_sum : ∀ d : BZ(β, ιBlock, κBlock), ucnpObj P ρ zStar d =
      ∑ j : β, (⟪blockProj (∇ P.obj zStar) j, blockProj d j⟫_ℝ +
        (ρ / 2 : ℝ) * ‖blockProj d j‖ ^ 2) := fun d ↦ by
    rw [ucnpObj_apply, inner_eq_sum_blockProj, norm_sq_eq_sum_blockProj, Finset.mul_sum,
      ← Finset.sum_add_distrib]
  refine ⟨(mem_tangentDirCone_iff_forall_block hdeconv hdiffEq).mpr fun j ↦ by
    rw [hproj j]; exact hdStar j, fun d hd ↦ ?_⟩
  have hd_block := (mem_tangentDirCone_iff_forall_block hdeconv hdiffEq).mp hd
  change ucnpObj P ρ zStar (∑ j : β, blockEmb j (dStarBlock j)) ≤ ucnpObj P ρ zStar d
  rw [hucnp_sum _, hucnp_sum d]
  exact Finset.sum_le_sum fun j _ ↦ by rw [hproj j]; exact hmin j (hd_block j)
private lemma block_stationarity_of_joint_eqCon [∀ j, Fintype (ιConBlock j)]
    (hdeconv : IsDecomposableCNFormOn P gBlock univ univ f) {zStar : BZ(β, ιBlock, κBlock)}
    (hdiffEq : ∀ (j : β) (i : ιConBlock j),
      DifferentiableAt ℝ (fun w ↦ gBlock j w i) (blockProj zStar j))
    {v : BZ(β, ιBlock, κBlock)} {α : ∀ j : β, ιConBlock j → ℝ}
    (hstat : v + ∑ j : β, ∑ i : ιConBlock j, α j i • ∇ (P.eqCon ⟨j, i⟩) zStar = 0) (j : β) :
    blockProj v j +
      ∑ i : ιConBlock j, α j i • ∇ (fun w ↦ gBlock j w i) (blockProj zStar j) = 0 := by
  classical
  have hproj := congr_arg (fun u ↦ blockProj u j) hstat
  simp only [blockProj_add, blockProj_zero] at hproj
  rw [blockProj_sum, Finset.sum_eq_single j] at hproj
  · rw [blockProj_sum] at hproj
    have hsum_j : ∑ i : ιConBlock j, blockProj (α j i • ∇ (P.eqCon ⟨j, i⟩) zStar) j =
        ∑ i : ιConBlock j, α j i • ∇ (fun w ↦ gBlock j w i) (blockProj zStar j) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [blockProj_smul, gradient_eqCon_eq_blockEmb hdeconv (hdiffEq j i),
          blockProj_blockEmb_self]
    rwa [hsum_j] at hproj
  · intro j' _ hj'; rw [blockProj_sum]; exact Finset.sum_eq_zero fun i _ ↦ by
      rw [blockProj_smul, gradient_eqCon_eq_blockEmb hdeconv (hdiffEq j' i),
        blockProj_blockEmb_of_ne (Ne.symm hj'), smul_zero]
  · intro h; exact (h (Finset.mem_univ j)).elim
/-- **Theorem 4.1 (Part 1, block `(WCNP)_j` global optimality)**: if `d_j* ∈ T_j` minimizes
`⟪∇_j g(x*, y*), d_j⟫` over `T_j` with nonnegative optimal value for every block `j`, then
`(x*, y*)` is globally optimal for `(CNP)` and `x*` is globally optimal for `(CNO)`. -/
theorem theorem4_1_part1 (hdeconv : IsDecomposableCNFormOn P gBlock univ univ f)
    {xStar : BX(β, ιBlock)} {yStar : BY(β, κBlock)}
    (hzStar : pairEmb xStar yStar ∈ cnPointSet P univ univ f)
    (hdiffObj : DifferentiableAt ℝ P.obj (pairEmb xStar yStar))
    (hdiffEq : ∀ (j : β) (i : ιConBlock j),
      DifferentiableAt ℝ (fun w ↦ gBlock j w i) (blockProj (pairEmb xStar yStar) j))
    {dStarBlock : ∀ j : β, BW(ιBlock, κBlock, j)}
    (hdStar : ∀ j : β,
      dStarBlock j ∈ blockTangentDirCone gBlock j (blockProj (pairEmb xStar yStar) j))
    (hmin : ∀ j : β, IsMinOn (fun d ↦ ⟪blockProj (∇ P.obj (pairEmb xStar yStar)) j, d⟫_ℝ)
      (blockTangentDirCone gBlock j (blockProj (pairEmb xStar yStar) j)) (dStarBlock j))
    (hnonneg : ∀ j : β, 0 ≤ ⟪blockProj (∇ P.obj (pairEmb xStar yStar)) j, dStarBlock j⟫_ℝ) :
    IsGlobalOptCNP P (pairEmb xStar yStar) ∧ IsGlobalOptCNO f xStar := by
  classical
  have ⟨_, hmin_joint⟩ :=
    isMinOn_lcnp_of_block (zStar := pairEmb xStar yStar) hdeconv hdiffEq hdStar hmin
  have hnonneg_joint :
      0 ≤ lcnpObj P (pairEmb xStar yStar) (∑ j : β, blockEmb j (dStarBlock j)) := by
    rw [lcnpObj_apply, inner_eq_sum_blockProj]
    exact Finset.sum_nonneg fun j _ ↦ by rw [blockProj_sum_blockEmb]; exact hnonneg j
  exact corollary3_2_part1 (isDecomposableCNFormOn_def _ _ _ _ _ ▸ hdeconv).1 hzStar hdiffObj
    (differentiableAt_eqCon_of_decomposable hdeconv hdiffEq) hmin_joint hnonneg_joint
/-- **Theorem 4.1 (Part 2, block Slater KKT necessity)**: if `d_j* ∈ T_j` minimizes `(WCNP)_j`
for each `j` and Slater's strict feasibility holds, then there exist multipliers `α_{ji}* ≥ 0`
satisfying KKT stationarity and complementary slackness. -/
theorem theorem4_1_part2 [∀ j, Fintype (ιConBlock j)]
    (hdeconv : IsDecomposableCNFormOn P gBlock univ univ f) {zStar : BZ(β, ιBlock, κBlock)}
    (hdiffEq : ∀ (j : β) (i : ιConBlock j),
      DifferentiableAt ℝ (fun w ↦ gBlock j w i) (blockProj zStar j))
    {dStarBlock : ∀ j : β, BW(ιBlock, κBlock, j)}
    (hdStar : ∀ j : β, dStarBlock j ∈ blockTangentDirCone gBlock j (blockProj zStar j))
    (hmin : ∀ j : β, IsMinOn (fun d ↦ ⟪blockProj (∇ P.obj zStar) j, d⟫_ℝ)
      (blockTangentDirCone gBlock j (blockProj zStar j)) (dStarBlock j))
    (hSlater : ∃ d' : BZ(β, ιBlock, κBlock), ∀ (j : β) (i : ιConBlock j),
      ⟪∇ (fun w ↦ gBlock j w i) (blockProj zStar j), blockProj d' j⟫_ℝ < 0) :
    ∃ αStar : ∀ j : β, ιConBlock j → ℝ,
      (∀ (j : β) (i : ιConBlock j), 0 ≤ αStar j i) ∧
      ∇ P.obj zStar + ∑ j : β, ∑ i : ιConBlock j, αStar j i • ∇ (P.eqCon ⟨j, i⟩) zStar = 0 ∧
      ∀ (j : β) (i : ιConBlock j),
        αStar j i * ⟪∇ (fun w ↦ gBlock j w i) (blockProj zStar j), dStarBlock j⟫_ℝ = 0 := by
  classical
  obtain ⟨hdStar_cone, hmin_joint⟩ := isMinOn_lcnp_of_block hdeconv hdiffEq hdStar hmin
  obtain ⟨d', hd'⟩ := hSlater
  obtain ⟨α, hnn, hstat, hcomp⟩ := corollary3_2_part2 hdStar_cone hmin_joint
    ⟨d', fun ⟨j, i⟩ ↦ by
      rw [gradient_eqCon_eq_blockEmb hdeconv (hdiffEq j i), inner_blockEmb_left]; exact hd' j i⟩
  refine ⟨fun j i ↦ α ⟨j, i⟩, fun j i ↦ hnn ⟨j, i⟩, by simpa [Fintype.sum_sigma] using hstat,
    fun j i ↦ ?_⟩
  have hc := hcomp ⟨j, i⟩
  rwa [gradient_eqCon_eq_blockEmb hdeconv (hdiffEq j i), inner_blockEmb_left,
    blockProj_sum_blockEmb] at hc
/-- **Theorem 4.2 (Part 1, block `(UCNP)_j` global optimality)**: for a decomposable uniform CN
form with modulus `ρ > 0`, if `d_j* ∈ T_j` minimizes `(UCNP)_j` with nonnegative optimal value for
every `j`, then `(x*, y*)` is globally optimal for `(CNP)` and `x*` is globally optimal for
`(CNO)`. -/
theorem theorem4_2_part1 (hdeconv : IsDecomposableCNFormOn P gBlock univ univ f)
    (hdiffObj : ∀ z : BZ(β, ιBlock, κBlock), DifferentiableAt ℝ P.obj z)
    {ρ : ℝ} (hρ : 0 < ρ)
    (huc : ∀ z d : BZ(β, ιBlock, κBlock),
      ⟪∇ P.obj z, d⟫_ℝ + (ρ / 2 : ℝ) * ‖d‖ ^ 2 ≤ P.obj (z + d) - P.obj z)
    {xStar : BX(β, ιBlock)} {yStar : BY(β, κBlock)}
    (hzStar : pairEmb xStar yStar ∈ cnPointSet P univ univ f)
    (hdiffEq : ∀ (j : β) (i : ιConBlock j),
      DifferentiableAt ℝ (fun w ↦ gBlock j w i) (blockProj (pairEmb xStar yStar) j))
    {dStarBlock : ∀ j : β, BW(ιBlock, κBlock, j)}
    (hdStar : ∀ j : β,
      dStarBlock j ∈ blockTangentDirCone gBlock j (blockProj (pairEmb xStar yStar) j))
    (hmin : ∀ j : β,
      IsMinOn
        (fun d ↦ ⟪blockProj (∇ P.obj (pairEmb xStar yStar)) j, d⟫_ℝ + (ρ / 2 : ℝ) * ‖d‖ ^ 2)
        (blockTangentDirCone gBlock j (blockProj (pairEmb xStar yStar) j)) (dStarBlock j))
    (hnonneg : ∀ j : β,
      0 ≤ ⟪blockProj (∇ P.obj (pairEmb xStar yStar)) j, dStarBlock j⟫_ℝ +
        (ρ / 2 : ℝ) * ‖dStarBlock j‖ ^ 2) :
    IsGlobalOptCNP P (pairEmb xStar yStar) ∧ IsGlobalOptCNO f xStar := by
  classical
  have ⟨_, hmin_joint⟩ :=
    isMinOn_ucnp_of_block (zStar := pairEmb xStar yStar) hdeconv hdiffEq hdStar hmin
  have hnonneg_joint :
      0 ≤ ucnpObj P ρ (pairEmb xStar yStar) (∑ j : β, blockEmb j (dStarBlock j)) := by
    rw [ucnpObj_apply, inner_eq_sum_blockProj, norm_sq_eq_sum_blockProj, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_nonneg fun j _ ↦ by rw [blockProj_sum_blockEmb]; exact hnonneg j
  exact corollary3_1_part1 (isDecomposableCNFormOn_def _ _ _ _ _ ▸ hdeconv).1
    hdiffObj hρ huc hzStar (differentiableAt_eqCon_of_decomposable hdeconv hdiffEq)
    hmin_joint hnonneg_joint
/-- **Theorem 4.2 (Part 2, block `(UCNP)_j` Slater KKT necessity)**: under Slater's condition,
minimizers `d_j*` of `(UCNP)_j` satisfy the exact block KKT equation
`ρ • d_j* + ∇_j g(x*, y*) + ∑_i α_{ji}* ∇_j g_{ji}(x*, y*) = 0` (repairing the factor `(ρ̄/2)` in
`main.tex` equation (38)). -/
theorem theorem4_2_part2 [∀ j, Fintype (ιConBlock j)]
    (hdeconv : IsDecomposableCNFormOn P gBlock univ univ f) {zStar : BZ(β, ιBlock, κBlock)}
    (hdiffEq : ∀ (j : β) (i : ιConBlock j),
      DifferentiableAt ℝ (fun w ↦ gBlock j w i) (blockProj zStar j))
    {ρ : ℝ} (hρ : 0 < ρ) {dStarBlock : ∀ j : β, BW(ιBlock, κBlock, j)}
    (hdStar : ∀ j : β, dStarBlock j ∈ blockTangentDirCone gBlock j (blockProj zStar j))
    (hmin : ∀ j : β,
      IsMinOn (fun d ↦ ⟪blockProj (∇ P.obj zStar) j, d⟫_ℝ + (ρ / 2 : ℝ) * ‖d‖ ^ 2)
        (blockTangentDirCone gBlock j (blockProj zStar j)) (dStarBlock j))
    (hSlater : ∃ d' : BZ(β, ιBlock, κBlock), ∀ (j : β) (i : ιConBlock j),
      ⟪∇ (fun w ↦ gBlock j w i) (blockProj zStar j), blockProj d' j⟫_ℝ < 0) :
    ∃ αStar : ∀ j : β, ιConBlock j → ℝ,
      (∀ (j : β) (i : ιConBlock j), 0 ≤ αStar j i) ∧
      (∀ j : β, ρ • dStarBlock j + blockProj (∇ P.obj zStar) j +
        ∑ i : ιConBlock j, αStar j i • ∇ (fun w ↦ gBlock j w i) (blockProj zStar j) = 0) ∧
      ∀ (j : β) (i : ιConBlock j),
        αStar j i * ⟪∇ (fun w ↦ gBlock j w i) (blockProj zStar j), dStarBlock j⟫_ℝ = 0 := by
  classical
  obtain ⟨hdStar_cone, hmin_joint⟩ := isMinOn_ucnp_of_block hdeconv hdiffEq hdStar hmin
  obtain ⟨d', hd'⟩ := hSlater
  obtain ⟨α, hnn, hstat, hcomp⟩ := corollary3_1_part2 hρ hdStar_cone hmin_joint
    ⟨d', fun ⟨j, i⟩ ↦ by
      rw [gradient_eqCon_eq_blockEmb hdeconv (hdiffEq j i), inner_blockEmb_left]; exact hd' j i⟩
  have hstat' : (ρ • ∑ j : β, blockEmb j (dStarBlock j) + ∇ P.obj zStar) +
      ∑ j : β, ∑ i : ιConBlock j, α ⟨j, i⟩ • ∇ (P.eqCon ⟨j, i⟩) zStar = 0 := by
    simpa [Fintype.sum_sigma, add_assoc] using hstat
  refine ⟨fun j i ↦ α ⟨j, i⟩, fun j i ↦ hnn ⟨j, i⟩, fun j ↦ ?_, fun j i ↦ ?_⟩
  · have hb := block_stationarity_of_joint_eqCon hdeconv hdiffEq hstat' j
    rw [blockProj_add, blockProj_smul, blockProj_sum_blockEmb] at hb; exact hb
  · have hc := hcomp ⟨j, i⟩
    rwa [gradient_eqCon_eq_blockEmb hdeconv (hdiffEq j i), inner_blockEmb_left,
      blockProj_sum_blockEmb] at hc
theorem uniformDescentSet_subset_iUnion_blockUniformDescentSet
    (P : BProg(β, ιBlock, κBlock, ιConBlock)) (ρ : ℝ) (zStar : BZ(β, ιBlock, κBlock)) :
    uniformDescentSet P ρ zStar ⊆
      ⋃ j : β, {z | blockProj z j ∈ blockUniformDescentSet P ρ zStar j} := by
  intro z hz; rw [mem_uniformDescentSet_iff] at hz
  have hsum : ⟪∇ P.obj zStar, z - zStar⟫_ℝ + (ρ / 2 : ℝ) * ‖z - zStar‖ ^ 2 =
      ∑ j : β, (⟪blockProj (∇ P.obj zStar) j, blockProj z j - blockProj zStar j⟫_ℝ +
        (ρ / 2 : ℝ) * ‖blockProj z j - blockProj zStar j‖ ^ 2) := by
    rw [inner_eq_sum_blockProj, norm_sq_eq_sum_blockProj, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]; simp only [blockProj_sub]
  rw [hsum] at hz; by_contra hall
  simp only [mem_iUnion, mem_ofPred_eq, mem_blockUniformDescentSet_iff, not_exists, not_lt] at hall
  have hnn : 0 ≤ ∑ j : β, (⟪blockProj (∇ P.obj zStar) j, blockProj z j - blockProj zStar j⟫_ℝ +
      (ρ / 2 : ℝ) * ‖blockProj z j - blockProj zStar j‖ ^ 2) := Finset.sum_nonneg fun j _ ↦ hall j
  linarith
/-- **Theorem 4.3**: for a decomposable uniform CN form, if `X(g_j) ∩ K_{uj}(x_j*, y_j*) = ∅`
for all `j`, then `(x*, y*)` is globally optimal for `(CNP)` and `x*` is globally optimal for
`(CNO)`. -/
theorem theorem4_3 (hdeconv : IsDecomposableCNFormOn P gBlock univ univ f)
    (hdiffObj : ∀ z : BZ(β, ιBlock, κBlock), DifferentiableAt ℝ P.obj z)
    {ρ : ℝ} (hρ : 0 < ρ)
    (huc : ∀ z d : BZ(β, ιBlock, κBlock),
      ⟪∇ P.obj z, d⟫_ℝ + (ρ / 2 : ℝ) * ‖d‖ ^ 2 ≤ P.obj (z + d) - P.obj z)
    {xStar : BX(β, ιBlock)} {yStar : BY(β, κBlock)}
    (hzStar : pairEmb xStar yStar ∈ cnPointSet P univ univ f)
    (hdisj : ∀ j : β,
      Disjoint (blockFeasibleSet gBlock j) (blockUniformDescentSet P ρ (pairEmb xStar yStar) j)) :
    IsGlobalOptCNP P (pairEmb xStar yStar) ∧ IsGlobalOptCNO f xStar := by
  refine corollary3_4 (isDecomposableCNFormOn_def _ _ _ _ _ ▸ hdeconv).1
    hdiffObj hρ huc hzStar (Set.disjoint_left.mpr fun z hz hdesc ↦ ?_)
  obtain ⟨j, hj⟩ := mem_iUnion.mp
    (uniformDescentSet_subset_iUnion_blockUniformDescentSet P ρ (pairEmb xStar yStar) hdesc)
  exact Set.disjoint_left.mp (hdisj j) ((cnFeasibleSet_iff_forall_block hdeconv).mp hz j) hj
theorem linearDescentSet_subset_iUnion_blockLinearDescentSet
    (P : BProg(β, ιBlock, κBlock, ιConBlock)) (zStar : BZ(β, ιBlock, κBlock)) :
    linearDescentSet P zStar ⊆
      ⋃ j : β, {z | blockProj z j ∈ blockLinearDescentSet P zStar j} := by
  intro z hz; rw [mem_linearDescentSet_iff] at hz
  have hsum : ⟪∇ P.obj zStar, z - zStar⟫_ℝ =
      ∑ j : β, ⟪blockProj (∇ P.obj zStar) j, blockProj z j - blockProj zStar j⟫_ℝ := by
    rw [inner_eq_sum_blockProj]; simp only [blockProj_sub]
  rw [hsum] at hz; by_contra hall
  simp only [mem_iUnion, mem_ofPred_eq, mem_blockLinearDescentSet_iff, not_exists, not_lt] at hall
  have hnn : 0 ≤ ∑ j : β, ⟪blockProj (∇ P.obj zStar) j, blockProj z j - blockProj zStar j⟫_ℝ :=
    Finset.sum_nonneg fun j _ ↦ hall j
  linarith
/-- **Theorem 4.4**: for a decomposable CN form, if `X(g_j) ∩ K_{cj}(x_j*, y_j*) = ∅` for all
`j`, then `(x*, y*)` is globally optimal for `(CNP)` and `x*` is globally optimal for `(CNO)`. -/
theorem theorem4_4 (hdeconv : IsDecomposableCNFormOn P gBlock univ univ f)
    {xStar : BX(β, ιBlock)} {yStar : BY(β, κBlock)}
    (hzStar : pairEmb xStar yStar ∈ cnPointSet P univ univ f)
    (hdiffObj : DifferentiableAt ℝ P.obj (pairEmb xStar yStar))
    (hdisj : ∀ j : β,
      Disjoint (blockFeasibleSet gBlock j) (blockLinearDescentSet P (pairEmb xStar yStar) j)) :
    IsGlobalOptCNP P (pairEmb xStar yStar) ∧ IsGlobalOptCNO f xStar := by
  refine corollary3_5 (isDecomposableCNFormOn_def _ _ _ _ _ ▸ hdeconv).1
    hzStar hdiffObj (Set.disjoint_left.mpr fun z hz hdesc ↦ ?_)
  obtain ⟨j, hj⟩ := mem_iUnion.mp
    (linearDescentSet_subset_iUnion_blockLinearDescentSet P (pairEmb xStar yStar) hdesc)
  exact Set.disjoint_left.mp (hdisj j) ((cnFeasibleSet_iff_forall_block hdeconv).mp hz j) hj
end Theorems41To44

/-! ### 5. Algorithm 1 and Theorem 4.5 -/
section Algorithm1AndTheorem45
variable {β : Type u} {ιBlock : β → Type v} {κBlock : β → Type w} {ιConBlock : β → Type r}
  (P : BProg(β, ιBlock, κBlock, ιConBlock))
  (gBlock : ∀ j : β, BW(ιBlock, κBlock, j) → ιConBlock j → ℝ)
/-- Block augmented Lagrangian penalty function (`main.tex` equation (43)). -/
@[expose] noncomputable def augLagrangeBlock [DecidableEq β] [∀ j, Fintype (ιConBlock j)]
    (z : BZ(β, ιBlock, κBlock)) (j : β) (αj : ιConBlock j → ℝ) (σ : ℝ)
    (wj : BW(ιBlock, κBlock, j)) : ℝ :=
  P.obj (blockUpdate z j wj) + ∑ i : ιConBlock j, αj i * gBlock j wj i +
    (σ / 2 : ℝ) * ∑ i : ιConBlock j, (gBlock j wj i) ^ 2
theorem augLagrangeBlock_def [DecidableEq β] [∀ j, Fintype (ιConBlock j)]
    (z : BZ(β, ιBlock, κBlock)) (j : β) (αj : ιConBlock j → ℝ) (σ : ℝ) :
    augLagrangeBlock P gBlock z j αj σ =
      fun wj ↦ P.obj (blockUpdate z j wj) + ∑ i : ιConBlock j, αj i * gBlock j wj i +
        (σ / 2 : ℝ) * ∑ i : ιConBlock j, (gBlock j wj i) ^ 2 := rfl
@[simp] theorem augLagrangeBlock_apply [DecidableEq β] [∀ j, Fintype (ιConBlock j)]
    (z : BZ(β, ιBlock, κBlock)) (j : β) (αj : ιConBlock j → ℝ) (σ : ℝ)
    (wj : BW(ιBlock, κBlock, j)) :
    augLagrangeBlock P gBlock z j αj σ wj =
      P.obj (blockUpdate z j wj) + ∑ i : ιConBlock j, αj i * gBlock j wj i +
        (σ / 2 : ℝ) * ∑ i : ιConBlock j, (gBlock j wj i) ^ 2 := rfl
theorem gradient_augLagrangeBlock [Fintype β] [DecidableEq β]
    [∀ j, Fintype (ιBlock j)] [∀ j, Fintype (κBlock j)] [∀ j, Fintype (ιConBlock j)]
    (z : BZ(β, ιBlock, κBlock)) (j : β) (αj : ιConBlock j → ℝ) (σ : ℝ)
    (wj : BW(ιBlock, κBlock, j))
    (hdiffObj : DifferentiableAt ℝ P.obj (blockUpdate z j wj))
    (hdiffEq : ∀ i : ιConBlock j, DifferentiableAt ℝ (fun w ↦ gBlock j w i) wj) :
    ∇ (augLagrangeBlock P gBlock z j αj σ) wj =
      blockProj (∇ P.obj (blockUpdate z j wj)) j +
        ∑ i : ιConBlock j, (αj i + σ * gBlock j wj i) • ∇ (fun w ↦ gBlock j w i) wj := by
  have h1 := hasGradientAt_comp_blockUpdate (z := z) (j := j) (w := wj) hdiffObj
  have h2 : HasGradientAt (fun u ↦ ∑ i : ιConBlock j, αj i * gBlock j u i)
      (∑ i : ιConBlock j, αj i • ∇ (fun w ↦ gBlock j w i) wj) wj := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      ((hdiffEq i).hasFDerivAt.const_mul (αj i))).congr_fderiv ?_
    ext d; simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, sum_inner, inner_smul_left, RCLike.conj_to_real,
      inner_gradient_left]
  have h3 : HasGradientAt (fun u ↦ (σ / 2 : ℝ) * ∑ i : ιConBlock j, (gBlock j u i) ^ 2)
      (∑ i : ιConBlock j, (σ * gBlock j wj i) • ∇ (fun w ↦ gBlock j w i) wj) wj := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hs : HasFDerivAt (fun u ↦ (σ / 2 : ℝ) * ∑ i : ιConBlock j, (gBlock j u i) ^ 2)
        ((σ / 2 : ℝ) • ∑ i : ιConBlock j,
          (2 * gBlock j wj i) • fderiv ℝ (fun w ↦ gBlock j w i) wj) wj := by
      simpa [Nat.cast_ofNat] using (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
        (hdiffEq i).hasFDerivAt.pow 2).const_mul (σ / 2 : ℝ)
    refine hs.congr_fderiv ?_
    ext d; simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, sum_inner, inner_smul_left, RCLike.conj_to_real,
      inner_gradient_left, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have htot : HasGradientAt (augLagrangeBlock P gBlock z j αj σ)
      (blockProj (∇ P.obj (blockUpdate z j wj)) j +
        ∑ i : ιConBlock j, αj i • ∇ (fun w ↦ gBlock j w i) wj +
        ∑ i : ιConBlock j, (σ * gBlock j wj i) • ∇ (fun w ↦ gBlock j w i) wj) wj := by
    rw [hasGradientAt_iff_hasFDerivAt, augLagrangeBlock_def]
    simpa only [map_add] using (h1.hasFDerivAt.fun_add h2.hasFDerivAt).fun_add h3.hasFDerivAt
  rw [htot.gradient, add_assoc, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ (add_smul _ _ _).symm
/-- Gauss–Seidel intermediate sweep state `(x^{k-1}, y^{k-1})_j` (`main.tex` line 946). -/
@[expose] def gaussSeidelState [LinearOrder β]
    (zPrev zNext : BZ(β, ιBlock, κBlock)) (j : β) : BZ(β, ιBlock, κBlock) :=
  WithLp.toLp 2 (Sum.elim
    (fun p : Σ j' : β, ιBlock j' ↦ if p.1 < j then zNext (Sum.inl p) else zPrev (Sum.inl p))
    (fun p : Σ j' : β, κBlock j' ↦ if p.1 < j then zNext (Sum.inr p) else zPrev (Sum.inr p)))
theorem gaussSeidelState_def [LinearOrder β]
    (zPrev zNext : BZ(β, ιBlock, κBlock)) (j : β) : gaussSeidelState zPrev zNext j =
    WithLp.toLp 2 (Sum.elim
      (fun p : Σ j' : β, ιBlock j' ↦ if p.1 < j then zNext (Sum.inl p) else zPrev (Sum.inl p))
      (fun p : Σ j' : β, κBlock j' ↦
        if p.1 < j then zNext (Sum.inr p) else zPrev (Sum.inr p))) := rfl
@[simp] theorem gaussSeidelState_self [LinearOrder β]
    (z : BZ(β, ιBlock, κBlock)) (j : β) : gaussSeidelState z z j = z := by
  ext s; rcases s with p | p <;> simp [gaussSeidelState_def]
theorem blockUpdate_gaussSeidelState_self [LinearOrder β]
    (z : BZ(β, ιBlock, κBlock)) (j : β) :
    blockUpdate (gaussSeidelState z z j) j (blockProj z j) = z := by
  rw [gaussSeidelState_self, blockUpdate_blockProj_self]
private lemma continuous_sum_univ {α X E : Type*} [TopologicalSpace X] [Fintype α]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    {g : α → X → E} (hg : ∀ a, Continuous (g a)) : Continuous (fun x ↦ ∑ a : α, g a x) := by
  classical
  induction (Finset.univ : Finset α) using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    rw [show (fun x ↦ ∑ b ∈ insert a s, g b x) = fun x ↦ g a x + ∑ b ∈ s, g b x from
      funext fun x ↦ Finset.sum_insert ha]; exact (hg a).add ih
theorem continuous_gaussSeidelState [Finite β] [LinearOrder β]
    [∀ j, Finite (ιBlock j)] [∀ j, Finite (κBlock j)] (j : β) :
    Continuous (fun p : BZ(β, ιBlock, κBlock) × BZ(β, ιBlock, κBlock) ↦
      gaussSeidelState p.1 p.2 j) := by
  classical
  let _ := Fintype.ofFinite β; let _ := fun j ↦ Fintype.ofFinite (ιBlock j)
  let _ := fun j ↦ Fintype.ofFinite (κBlock j)
  have heq : (fun p : BZ(β, ιBlock, κBlock) × BZ(β, ιBlock, κBlock) ↦
      gaussSeidelState p.1 p.2 j) =
      fun p ↦ ∑ j' : β, blockEmb j' (if j' < j then blockProj p.2 j' else blockProj p.1 j') := by
    ext ⟨z₁, z₂⟩ s
    have hvec : gaussSeidelState z₁ z₂ j =
        ∑ j' : β, blockEmb j' (if j' < j then blockProj z₂ j' else blockProj z₁ j') := by
      apply blockProj_inj; intro j'; rw [blockProj_sum_blockEmb]
      ext q; cases q <;> simp only [gaussSeidelState_def, blockProj_def, WithLp.ofLp_toLp,
        Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;> rfl
    exact congr_arg (fun v : BZ(β, ιBlock, κBlock) ↦ v.ofLp s) hvec
  rw [heq]; refine continuous_sum_univ fun j' ↦ ?_
  by_cases hlt : j' < j
  · simp only [hlt, ↓reduceIte]
    exact (continuous_blockEmb j').comp ((continuous_blockProj j').comp continuous_snd)
  · simp only [hlt, ↓reduceIte]
    exact (continuous_blockEmb j').comp ((continuous_blockProj j').comp continuous_fst)
/-- One outer Gauss–Seidel augmented Lagrangian sweep and multiplier update of Algorithm 1. -/
@[expose] def IsAlg1Step [LinearOrder β]
    [∀ j, Fintype (ιBlock j)] [∀ j, Fintype (κBlock j)] [∀ j, Fintype (ιConBlock j)]
    (zPrev zNext : BZ(β, ιBlock, κBlock))
    (αCur αNext : ∀ j : β, ιConBlock j → ℝ) (σ : ℝ) : Prop :=
  (∀ j : β, ∇ (augLagrangeBlock P gBlock (gaussSeidelState zPrev zNext j) j (αCur j) σ)
    (blockProj zNext j) = 0) ∧
  ∀ (j : β) (i : ιConBlock j), αNext j i = αCur j i + σ * gBlock j (blockProj zNext j) i
theorem isAlg1Step_def [LinearOrder β]
    [∀ j, Fintype (ιBlock j)] [∀ j, Fintype (κBlock j)] [∀ j, Fintype (ιConBlock j)]
    (zPrev zNext : BZ(β, ιBlock, κBlock))
    (αCur αNext : ∀ j : β, ιConBlock j → ℝ) (σ : ℝ) :
    IsAlg1Step P gBlock zPrev zNext αCur αNext σ =
      ((∀ j : β, ∇ (augLagrangeBlock P gBlock (gaussSeidelState zPrev zNext j) j (αCur j) σ)
        (blockProj zNext j) = 0) ∧
      ∀ (j : β) (i : ιConBlock j),
        αNext j i = αCur j i + σ * gBlock j (blockProj zNext j) i) := rfl
/-- Infinite Algorithm 1 trajectory (`ε = 0`, `σ_{k+1} = N * σ_k` with `N > 1`, `σ_0 > 0`). -/
@[expose] def IsAlg1Trajectory [LinearOrder β]
    [∀ j, Fintype (ιBlock j)] [∀ j, Fintype (κBlock j)] [∀ j, Fintype (ιConBlock j)]
    (zSeq : ℕ → BZ(β, ιBlock, κBlock)) (αSeq : ℕ → ∀ j : β, ιConBlock j → ℝ)
    (σSeq : ℕ → ℝ) (N : ℝ) : Prop :=
  0 < σSeq 0 ∧ 1 < N ∧ (∀ k : ℕ, σSeq (k + 1) = N * σSeq k) ∧
  ∀ k : ℕ, IsAlg1Step P gBlock (zSeq k) (zSeq (k + 1)) (αSeq k) (αSeq (k + 1)) (σSeq k)
theorem isAlg1Trajectory_def [LinearOrder β]
    [∀ j, Fintype (ιBlock j)] [∀ j, Fintype (κBlock j)] [∀ j, Fintype (ιConBlock j)]
    (zSeq : ℕ → BZ(β, ιBlock, κBlock)) (αSeq : ℕ → ∀ j : β, ιConBlock j → ℝ)
    (σSeq : ℕ → ℝ) (N : ℝ) :
    IsAlg1Trajectory P gBlock zSeq αSeq σSeq N =
      (0 < σSeq 0 ∧ 1 < N ∧ (∀ k : ℕ, σSeq (k + 1) = N * σSeq k) ∧
      ∀ k : ℕ, IsAlg1Step P gBlock (zSeq k) (zSeq (k + 1)) (αSeq k) (αSeq (k + 1)) (σSeq k)) :=
  rfl
/-- Penalty merit function `H_k(z, σ) = g(z) + σ ∑_{j,i} g_{ji}(z_j)^2` (`main.tex` line 972). -/
@[expose] noncomputable def alg1Merit [Fintype β] [∀ j, Fintype (ιConBlock j)]
    (z : BZ(β, ιBlock, κBlock)) (σ : ℝ) : ℝ :=
  P.obj z + σ * ∑ j : β, ∑ i : ιConBlock j, (gBlock j (blockProj z j) i) ^ 2
theorem alg1Merit_def [Fintype β] [∀ j, Fintype (ιConBlock j)]
    (z : BZ(β, ιBlock, κBlock)) (σ : ℝ) :
    alg1Merit P gBlock z σ =
      P.obj z + σ * ∑ j : β, ∑ i : ιConBlock j, (gBlock j (blockProj z j) i) ^ 2 := rfl
@[simp] theorem alg1Merit_apply [Fintype β] [∀ j, Fintype (ιConBlock j)]
    (z : BZ(β, ιBlock, κBlock)) (σ : ℝ) :
    alg1Merit P gBlock z σ =
      P.obj z + σ * ∑ j : β, ∑ i : ιConBlock j, (gBlock j (blockProj z j) i) ^ 2 := rfl
section Theorem45Proofs
variable {P gBlock} [Fintype β] [∀ j, Fintype (ιBlock j)] [∀ j, Fintype (κBlock j)]
  [∀ j, Fintype (ιConBlock j)] {f : BX(β, ιBlock) → ℝ}
private lemma joint_stat_of_block_stat (hdeconv : IsDecomposableCNFormOn P gBlock univ univ f)
    {z : BZ(β, ιBlock, κBlock)}
    (hdiffEq : ∀ (j : β) (i : ιConBlock j),
      DifferentiableAt ℝ (fun w ↦ gBlock j w i) (blockProj z j))
    {η : ℝ} {μ : ∀ j : β, ιConBlock j → ℝ}
    (hstat : ∀ j : β, η • blockProj (∇ P.obj z) j +
      ∑ i : ιConBlock j, μ j i • ∇ (fun w ↦ gBlock j w i) (blockProj z j) = 0) :
    η • ∇ P.obj z + ∑ j : β, ∑ i : ιConBlock j, μ j i • ∇ (P.eqCon ⟨j, i⟩) z = 0 := by
  classical
  rw [← sum_blockEmb_blockProj (∇ P.obj z), Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hemb : ∑ i : ιConBlock j, μ j i • ∇ (P.eqCon ⟨j, i⟩) z =
      blockEmb j (∑ i : ιConBlock j, μ j i • ∇ (fun w ↦ gBlock j w i) (blockProj z j)) := by
    rw [blockEmb_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [blockEmb_smul, gradient_eqCon_eq_blockEmb hdeconv (hdiffEq j i)]
  rw [hemb, ← blockEmb_smul, ← blockEmb_add, hstat j, blockEmb_zero]
/-- **Theorem 4.5 (Part (i), finite termination)**: if Algorithm 1 stops at Step 3 with
`(x^k, y^k) = (x^{k-1}, y^{k-1}) ∈ X(f)` and `L(·, α^k)` convex on `univ`, then
`∇_j g(x^k, y^k) + ∑_i α_{ji}^k ∇_j g_{ji}(x_j^k, y_j^k) = 0` for all `j`, `(x^k, y^k)` is
globally optimal for `(CNP)`, and `x^k` is globally optimal for `(CNO)`. -/
theorem theorem4_5_part1 [LinearOrder β] (hdeconv : IsDecomposableCNFormOn P gBlock univ univ f)
    {xCur : BX(β, ιBlock)} {yCur : BY(β, κBlock)}
    (hzCur : pairEmb xCur yCur ∈ cnPointSet P univ univ f)
    (hdiffObj : DifferentiableAt ℝ P.obj (pairEmb xCur yCur))
    (hdiffEq : ∀ (j : β) (i : ιConBlock j),
      DifferentiableAt ℝ (fun w ↦ gBlock j w i) (blockProj (pairEmb xCur yCur) j))
    {zPrev : BZ(β, ιBlock, κBlock)} {αCur αNext : ∀ j : β, ιConBlock j → ℝ} {σ : ℝ}
    (hstep : IsAlg1Step P gBlock zPrev (pairEmb xCur yCur) αCur αNext σ)
    (hfixed : pairEmb xCur yCur = zPrev)
    (hconvL : ConvexOn ℝ univ
      (fun z ↦ cnLagrangian P z (fun p : Σ j : β, ιConBlock j ↦ αCur p.1 p.2))) :
    (∀ j : β, blockProj (∇ P.obj (pairEmb xCur yCur)) j +
      ∑ i : ιConBlock j,
        αCur j i • ∇ (fun w ↦ gBlock j w i) (blockProj (pairEmb xCur yCur) j) = 0) ∧
    IsGlobalOptCNP P (pairEmb xCur yCur) ∧ IsGlobalOptCNO f xCur := by
  have hfeas_j := (cnFeasibleSet_iff_forall_block hdeconv).mp (mem_cnPointSet_iff.mp hzCur).1
  have hstat_block : ∀ j : β, blockProj (∇ P.obj (pairEmb xCur yCur)) j +
      ∑ i : ιConBlock j,
        αCur j i • ∇ (fun w ↦ gBlock j w i) (blockProj (pairEmb xCur yCur) j) = 0 := by
    intro j; have h0 := hstep; rw [isAlg1Step_def] at h0; replace h0 := h0.1 j
    change ∇ (augLagrangeBlock P gBlock (gaussSeidelState zPrev (pairEmb xCur yCur) j) j
      (αCur j) σ) (blockProj (pairEmb xCur yCur) j) = 0 at h0
    rw [← hfixed, gradient_augLagrangeBlock P gBlock
      (gaussSeidelState (pairEmb xCur yCur) (pairEmb xCur yCur) j) j (αCur j) σ
      (blockProj (pairEmb xCur yCur) j) (by rwa [blockUpdate_gaussSeidelState_self]) (hdiffEq j),
      blockUpdate_gaussSeidelState_self] at h0
    have hg0 : ∀ i : ιConBlock j,
        αCur j i + σ * gBlock j (blockProj (pairEmb xCur yCur) j) i = αCur j i :=
      fun i ↦ by rw [(hfeas_j j) i, mul_zero, add_zero]
    simpa only [hg0] using h0
  refine ⟨hstat_block, ?_⟩
  have hstat_joint : ∇ P.obj (pairEmb xCur yCur) +
      ∑ p : Σ j : β, ιConBlock j, αCur p.1 p.2 • ∇ (P.eqCon p) (pairEmb xCur yCur) = 0 := by
    simpa [Fintype.sum_sigma] using
      joint_stat_of_block_stat (η := (1 : ℝ)) hdeconv hdiffEq
        (fun j ↦ by simpa using hstat_block j)
  exact theorem3_6_global_of_convex_lagrangian (isDecomposableCNFormOn_def _ _ _ _ _ ▸ hdeconv).1
    hzCur hdiffObj (differentiableAt_eqCon_of_decomposable hdeconv hdiffEq) hstat_joint hconvL
omit [Fintype β] [∀ j, Fintype (ιBlock j)] [∀ j, Fintype (κBlock j)]
  [∀ j, Fintype (ιConBlock j)] in
private lemma sigma_pow_eq {σSeq : ℕ → ℝ} {N : ℝ}
    (hstep : ∀ k : ℕ, σSeq (k + 1) = N * σSeq k) (k : ℕ) : σSeq k = σSeq 0 * N ^ k := by
  induction k with | zero => simp | succ k ih => rw [hstep k, ih, pow_succ]; ring
/-- **Theorem 4.5 (Part (ii)(a), boundedness and feasibility of limit points)**: when
`{H_k(z^k, σ_k)}` is bounded above and sublevel sets `{z | g(z) ≤ π}` are bounded, `{z^k}` is
bounded, admits a convergent subsequence, and every subsequential limit point `z*` belongs to
`X(g)`. -/
theorem theorem4_5_part2a [LinearOrder β] (hdeconv : IsDecomposableCNFormOn P gBlock univ univ f)
    {zSeq : ℕ → BZ(β, ιBlock, κBlock)} {αSeq : ℕ → ∀ j : β, ιConBlock j → ℝ}
    {σSeq : ℕ → ℝ} {N : ℝ} (htraj : IsAlg1Trajectory P gBlock zSeq αSeq σSeq N)
    (hcontObj : Continuous P.obj)
    (hcontEq : ∀ (j : β) (i : ιConBlock j), Continuous (fun w ↦ gBlock j w i))
    (hmerit_bdd : ∃ π : ℝ, ∀ k : ℕ, alg1Merit P gBlock (zSeq k) (σSeq k) ≤ π)
    (hlevel_bdd : ∀ π : ℝ, Bornology.IsBounded {z : BZ(β, ιBlock, κBlock) | P.obj z ≤ π}) :
    Bornology.IsBounded (Set.range zSeq) ∧
    (∃ (zStar : BZ(β, ιBlock, κBlock)) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (zSeq ∘ φ) atTop (𝓝 zStar)) ∧
    ∀ (zStar : BZ(β, ιBlock, κBlock)) (φ : ℕ → ℕ),
      StrictMono φ → Tendsto (zSeq ∘ φ) atTop (𝓝 zStar) → zStar ∈ cnFeasibleSet P univ univ := by
  classical
  rcases htraj with ⟨hσ0, hN, hσ_step, _⟩; obtain ⟨π, hπ⟩ := hmerit_bdd
  have hσ_pos : ∀ k, 0 < σSeq k := fun k ↦
    sigma_pow_eq hσ_step k ▸ mul_pos hσ0 (pow_pos (by linarith) k)
  let S : BZ(β, ιBlock, κBlock) → ℝ :=
    fun z ↦ ∑ j : β, ∑ i : ιConBlock j, (gBlock j (blockProj z j) i) ^ 2
  have hS_nn : ∀ z, 0 ≤ S z := fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsub : Set.range zSeq ⊆ {z : BZ(β, ιBlock, κBlock) | P.obj z ≤ π} := by
    rintro _ ⟨k, rfl⟩; have h1 := hπ k; rw [alg1Merit_apply] at h1
    have := mul_nonneg (hσ_pos k).le (hS_nn (zSeq k)); change P.obj (zSeq k) ≤ π; linarith
  have hcomp : IsCompact (closure (Set.range zSeq)) :=
    (hlevel_bdd π).isCompact_closure.of_isClosed_subset isClosed_closure (closure_mono hsub)
  obtain ⟨z₀, _, φ₀, hφ₀_mono, hφ₀_tendsto⟩ :=
    hcomp.tendsto_subseq fun k ↦ subset_closure (Set.mem_range_self k)
  refine ⟨(hlevel_bdd π).subset hsub, ⟨z₀, φ₀, hφ₀_mono, hφ₀_tendsto⟩,
    fun zStar φ hφ_mono hφ_tendsto ↦ ?_⟩
  have hS_cont : Continuous S := continuous_sum_univ fun j ↦
    continuous_sum_univ fun i ↦ ((hcontEq j i).comp (continuous_blockProj j)).pow 2
  have hσ_top : Tendsto σSeq atTop atTop :=
    (funext (sigma_pow_eq hσ_step) : σSeq = fun k ↦ σSeq 0 * N ^ k) ▸
      (tendsto_pow_atTop_atTop_of_one_lt hN).const_mul_atTop hσ0
  have hS_tendsto_zero : Tendsto (fun n ↦ S (zSeq (φ n))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ : ℕ ↦ (0 : ℝ))
      (h := fun n ↦ (π - P.obj (zSeq (φ n))) / σSeq (φ n)) tendsto_const_nhds
      ((tendsto_const_nhds.sub ((hcontObj.tendsto zStar).comp hφ_tendsto)).div_atTop
        (hσ_top.comp hφ_mono.tendsto_atTop)) (fun n ↦ hS_nn _) fun n ↦ ?_
    rw [le_div_iff₀' (hσ_pos (φ n))]; have h1 := hπ (φ n); rw [alg1Merit_apply] at h1
    dsimp [S]; linarith
  have hS_zero : S zStar = 0 :=
    tendsto_nhds_unique ((hS_cont.tendsto zStar).comp hφ_tendsto) hS_tendsto_zero
  rw [cnFeasibleSet_iff_forall_block hdeconv]; intro j i
  have hj0 : ∑ i' : ιConBlock j, (gBlock j (blockProj zStar j) i') ^ 2 = 0 := le_antisymm
    ((Finset.single_le_sum (fun j' _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ j)).trans hS_zero.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact sq_eq_zero_iff.mp (le_antisymm
    ((Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans hj0.le)
    (sq_nonneg _))
omit [Fintype β] [∀ j, Fintype (ιBlock j)] [∀ j, Fintype (κBlock j)]
  [∀ j, Fintype (ιConBlock j)] in
private lemma exists_normalized_subseq {κ : Type*} [Fintype κ] (c : ℕ → κ → ℝ) :
    ∃ (η : ℝ) (lam : κ → ℝ) (ψ : ℕ → ℕ),
      StrictMono ψ ∧ 0 ≤ η ∧ η + ∑ p : κ, |lam p| = 1 ∧
      Tendsto (fun n ↦ 1 / (1 + ∑ p : κ, |c (ψ n) p|)) atTop (𝓝 η) ∧
      ∀ p : κ, Tendsto (fun n ↦ c (ψ n) p / (1 + ∑ q : κ, |c (ψ n) q|)) atTop (𝓝 (lam p)) := by
  let K : Set (ℝ × (κ → ℝ)) := {q | 0 ≤ q.1 ∧ q.1 + ∑ p : κ, |q.2 p| = 1}
  have hK_closed : IsClosed K := (isClosed_le continuous_const continuous_fst).inter
    (isClosed_eq (continuous_fst.add (continuous_sum_univ fun p ↦
      continuous_abs.comp ((continuous_apply p).comp continuous_snd))) continuous_const)
  have hK_bdd : Bornology.IsBounded K :=
    isBounded_iff_forall_norm_le.mpr ⟨1, fun q ⟨hq0, hq1⟩ ↦ by
      have hnn : 0 ≤ ∑ p : κ, |q.2 p| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      refine max_le (by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; linarith) ?_
      rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro p
      have := Finset.single_le_sum (fun r _ ↦ abs_nonneg (q.2 r)) (Finset.mem_univ p)
      rw [Real.norm_eq_abs]; linarith⟩
  let seq : ℕ → ℝ × (κ → ℝ) := fun n ↦
    let γ := 1 + ∑ p : κ, |c n p|; (1 / γ, fun p ↦ c n p / γ)
  have hseq_mem : ∀ n : ℕ, seq n ∈ K := fun n ↦ by
    have hnn : 0 ≤ ∑ p : κ, |c n p| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hγ : 0 < 1 + ∑ p : κ, |c n p| := by linarith
    refine ⟨div_nonneg zero_le_one hγ.le, ?_⟩
    simp only [seq, abs_div, abs_of_pos hγ, ← Finset.sum_div, ← add_div]; exact div_self hγ.ne'
  obtain ⟨⟨η, lam⟩, hmem, ψ, hψ_mono, hψ_tendsto⟩ :=
    (Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd).tendsto_subseq hseq_mem
  exact ⟨η, lam, ψ, hψ_mono, hmem.1, hmem.2, (continuous_fst.tendsto (η, lam)).comp hψ_tendsto,
    fun p ↦ ((continuous_apply p).comp continuous_snd |>.tendsto (η, lam)).comp hψ_tendsto⟩
private lemma normalized_fj_of_block_stationarity_seq
    (hdeconv : IsDecomposableCNFormOn P gBlock univ univ f)
    {zStar : BZ(β, ιBlock, κBlock)} (hfeas : zStar ∈ cnFeasibleSet P univ univ)
    (hC1Obj : ContDiff ℝ 1 P.obj)
    (hC1Eq : ∀ (j : β) (i : ιConBlock j), ContDiff ℝ 1 (fun w ↦ gBlock j w i))
    {zEval : ℕ → β → BZ(β, ιBlock, κBlock)} {wEval : ℕ → BZ(β, ιBlock, κBlock)}
    {αNext : ℕ → ∀ j : β, ιConBlock j → ℝ}
    (hzEval_tendsto : ∀ j : β, Tendsto (fun n ↦ zEval n j) atTop (𝓝 zStar))
    (hwEval_tendsto : Tendsto wEval atTop (𝓝 zStar))
    (hstep_stat : ∀ (n : ℕ) (j : β), blockProj (∇ P.obj (zEval n j)) j +
      ∑ i : ιConBlock j, αNext n j i • ∇ (fun w ↦ gBlock j w i) (blockProj (wEval n) j) = 0) :
    ∃ (η : ℝ) (lam : ∀ j : β, ιConBlock j → ℝ),
      0 ≤ η ∧ η + ∑ j : β, ∑ i : ιConBlock j, |lam j i| = 1 ∧
      (∀ j : β, η • blockProj (∇ P.obj zStar) j +
        ∑ i : ιConBlock j, lam j i • ∇ (fun w ↦ gBlock j w i) (blockProj zStar j) = 0) ∧
      η • ∇ P.obj zStar + ∑ j : β, ∑ i : ιConBlock j, lam j i • ∇ (P.eqCon ⟨j, i⟩) zStar = 0 ∧
      P.IsFritzJohnPoint zStar η (fun p : Σ j : β, ιConBlock j ↦ -lam p.1 p.2) isEmptyElim := by
  classical
  let c : ℕ → (Σ j : β, ιConBlock j) → ℝ := fun n ⟨j, i⟩ ↦ αNext n j i
  obtain ⟨η, lamSigma, ψ, hψ_mono, hη_nonneg, hsum_one, hη_tendsto, hlam_tendsto⟩ :=
    exists_normalized_subseq c
  let lam : ∀ j : β, ιConBlock j → ℝ := fun j i ↦ lamSigma ⟨j, i⟩
  have hstat_block : ∀ j : β, η • blockProj (∇ P.obj zStar) j +
      ∑ i : ιConBlock j, lam j i • ∇ (fun w ↦ gBlock j w i) (blockProj zStar j) = 0 := by
    intro j
    have hv_tendsto : Tendsto (fun r ↦ blockProj (∇ P.obj (zEval (ψ r) j)) j) atTop
        (𝓝 (blockProj (∇ P.obj zStar) j)) :=
      (((continuous_blockProj j).comp (continuous_gradient_of_contDiff_one hC1Obj)).tendsto
        zStar).comp ((hzEval_tendsto j).comp hψ_mono.tendsto_atTop)
    have hw_tendsto : ∀ i : ιConBlock j,
        Tendsto (fun r ↦ ∇ (fun u ↦ gBlock j u i) (blockProj (wEval (ψ r)) j)) atTop
          (𝓝 (∇ (fun u ↦ gBlock j u i) (blockProj zStar j))) := fun i ↦
      (((continuous_gradient_of_contDiff_one (hC1Eq j i)).comp (continuous_blockProj j)).tendsto
        zStar).comp (hwEval_tendsto.comp hψ_mono.tendsto_atTop)
    have hstep_eq : ∀ r : ℕ, (1 / (1 + ∑ p : Σ j' : β, ιConBlock j', |c (ψ r) p|)) •
        blockProj (∇ P.obj (zEval (ψ r) j)) j + ∑ i : ιConBlock j,
          (c (ψ r) ⟨j, i⟩ / (1 + ∑ p : Σ j' : β, ιConBlock j', |c (ψ r) p|)) •
            ∇ (fun u ↦ gBlock j u i) (blockProj (wEval (ψ r)) j) = 0 := fun r ↦ by
      have hsmul := congr_arg ((1 / (1 + ∑ p : Σ j' : β, ιConBlock j', |c (ψ r) p|)) • ·)
        (hstep_stat (ψ r) j)
      simpa only [smul_add, smul_zero, Finset.smul_sum, smul_smul, one_div_mul_eq_div] using hsmul
    have hsum_tendsto : Tendsto (fun r ↦ ∑ i : ιConBlock j,
        (c (ψ r) ⟨j, i⟩ / (1 + ∑ p : Σ j' : β, ιConBlock j', |c (ψ r) p|)) •
          ∇ (fun u ↦ gBlock j u i) (blockProj (wEval (ψ r)) j)) atTop
        (𝓝 (∑ i : ιConBlock j, lam j i • ∇ (fun u ↦ gBlock j u i) (blockProj zStar j))) := by
      induction (Finset.univ : Finset (ιConBlock j)) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]; exact ((hlam_tendsto ⟨j, a⟩).smul (hw_tendsto a)).add ih
    exact tendsto_nhds_unique ((hη_tendsto.smul hv_tendsto).add hsum_tendsto)
      (by simpa only [hstep_eq] using tendsto_const_nhds)
  have hstat_joint := joint_stat_of_block_stat hdeconv
    (fun j i ↦ ((hC1Eq j i).differentiable one_ne_zero) _) hstat_block
  have hsum_lam : η + ∑ j : β, ∑ i : ιConBlock j, |lam j i| = 1 := by
    rw [← Fintype.sum_sigma (f := fun p : Σ j : β, ιConBlock j ↦ |lamSigma p|)]; exact hsum_one
  refine ⟨η, lam, hη_nonneg, hsum_lam, hstat_block, hstat_joint, ?_⟩
  rw [P.isFritzJohnPoint_iff_gradient, NonlinearProgram.isFeasible_iff]
  refine ⟨⟨fun p ↦ by simpa using (mem_cnFeasibleSet_iff.mp hfeas).2.2 p, fun e ↦ e.elim⟩,
    hη_nonneg, fun e ↦ e.elim, ?_, fun e ↦ e.elim, ?_⟩
  · simp only [abs_neg, Fintype.sum_empty, add_zero, Fintype.sum_sigma]; exact hsum_lam
  · simp only [Fintype.sum_empty, sub_zero, neg_smul, Finset.sum_neg_distrib,
      sub_neg_eq_add, Fintype.sum_sigma]; exact hstat_joint
private lemma alg1_subseq_step_stat [LinearOrder β]
    {zSeq : ℕ → BZ(β, ιBlock, κBlock)} {αSeq : ℕ → ∀ j : β, ιConBlock j → ℝ}
    {σSeq : ℕ → ℝ} {N : ℝ} (htraj : IsAlg1Trajectory P gBlock zSeq αSeq σSeq N)
    (hC1Obj : ContDiff ℝ 1 P.obj)
    (hC1Eq : ∀ (j : β) (i : ιConBlock j), ContDiff ℝ 1 (fun w ↦ gBlock j w i))
    {zStar : BZ(β, ιBlock, κBlock)} {φ : ℕ → ℕ}
    (hφ_mono : StrictMono φ) (hφ_tendsto : Tendsto (zSeq ∘ φ) atTop (𝓝 zStar)) :
    let m : ℕ → ℕ := fun n ↦ φ (n + 1) - 1
    Tendsto m atTop atTop ∧ Tendsto (fun n ↦ zSeq (m n + 1)) atTop (𝓝 zStar) ∧
    ∀ (n : ℕ) (j : β),
      blockProj (∇ P.obj (blockUpdate (gaussSeidelState (zSeq (m n)) (zSeq (m n + 1)) j) j
        (blockProj (zSeq (m n + 1)) j))) j +
        ∑ i : ιConBlock j, αSeq (m n + 1) j i •
          ∇ (fun w ↦ gBlock j w i) (blockProj (zSeq (m n + 1)) j) = 0 := by
  dsimp only; let m : ℕ → ℕ := fun n ↦ φ (n + 1) - 1
  have hm_succ : ∀ n : ℕ, m n + 1 = φ (n + 1) := fun n ↦ by
    have hle := hφ_mono.id_le (n + 1); dsimp [m] at *; omega
  refine ⟨tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun n hn ↦ by
      have hle := hφ_mono.id_le (n + 1); dsimp [m] at *; omega⟩, ?_, fun n j ↦ ?_⟩
  · rw [show (fun n ↦ zSeq (m n + 1)) = (zSeq ∘ φ) ∘ Nat.succ from
      funext fun n ↦ by simp [hm_succ n]]; exact hφ_tendsto.comp (tendsto_add_atTop_nat 1)
  · have hst := htraj.2.2.2 (m n); have h0 := hst.1 j
    rw [gradient_augLagrangeBlock P gBlock
      (gaussSeidelState (zSeq (m n)) (zSeq (m n + 1)) j) j
      (αSeq (m n) j) (σSeq (m n)) (blockProj (zSeq (m n + 1)) j)
      ((hC1Obj.differentiable one_ne_zero) _)
      (fun i ↦ ((hC1Eq j i).differentiable one_ne_zero) _)] at h0
    have hα_upd : ∀ i : ιConBlock j,
        αSeq (m n) j i + σSeq (m n) * gBlock j (blockProj (zSeq (m n + 1)) j) i =
          αSeq (m n + 1) j i := fun i ↦ (hst.2 j i).symm
    simpa only [hα_upd] using h0
/-- **Theorem 4.5 (Part (ii)(b), normalized Fritz–John stationarity)**: under consecutive-step
convergence `z^{k+1} - z^k → 0`, any subsequential limit point `z*` of an infinite Algorithm 1
trajectory satisfies normalized Fritz–John stationarity
`η • ∇ g(z*) + ∑_{j,i} λ_{ji} • ∇ g_{ji}(z*) = 0` with `η ≥ 0` and `η + ∑_{j,i} |λ_{ji}| = 1`
(and `P.IsFritzJohnPoint z* η (-λ) isEmptyElim`), repairing `η > 0` in `main.tex` equation (44).
-/
theorem theorem4_5_part2b [LinearOrder β] (hdeconv : IsDecomposableCNFormOn P gBlock univ univ f)
    {zSeq : ℕ → BZ(β, ιBlock, κBlock)} {αSeq : ℕ → ∀ j : β, ιConBlock j → ℝ}
    {σSeq : ℕ → ℝ} {N : ℝ} (htraj : IsAlg1Trajectory P gBlock zSeq αSeq σSeq N)
    (hC1Obj : ContDiff ℝ 1 P.obj)
    (hC1Eq : ∀ (j : β) (i : ιConBlock j), ContDiff ℝ 1 (fun w ↦ gBlock j w i))
    (hmerit_bdd : ∃ π : ℝ, ∀ k : ℕ, alg1Merit P gBlock (zSeq k) (σSeq k) ≤ π)
    (hlevel_bdd : ∀ π : ℝ, Bornology.IsBounded {z : BZ(β, ιBlock, κBlock) | P.obj z ≤ π})
    (hstep_conv : Tendsto (fun k ↦ zSeq (k + 1) - zSeq k) atTop (𝓝 0))
    {zStar : BZ(β, ιBlock, κBlock)} {φ : ℕ → ℕ}
    (hφ_mono : StrictMono φ) (hφ_tendsto : Tendsto (zSeq ∘ φ) atTop (𝓝 zStar)) :
    zStar ∈ cnFeasibleSet P univ univ ∧
    ∃ (η : ℝ) (lam : ∀ j : β, ιConBlock j → ℝ),
      0 ≤ η ∧ η + ∑ j : β, ∑ i : ιConBlock j, |lam j i| = 1 ∧
      (∀ j : β, η • blockProj (∇ P.obj zStar) j +
        ∑ i : ιConBlock j, lam j i • ∇ (fun w ↦ gBlock j w i) (blockProj zStar j) = 0) ∧
      η • ∇ P.obj zStar + ∑ j : β, ∑ i : ιConBlock j, lam j i • ∇ (P.eqCon ⟨j, i⟩) zStar = 0 ∧
      P.IsFritzJohnPoint zStar η (fun p : Σ j : β, ιConBlock j ↦ -lam p.1 p.2) isEmptyElim := by
  have hfeas := (theorem4_5_part2a hdeconv htraj hC1Obj.continuous
    (fun j i ↦ (hC1Eq j i).continuous) hmerit_bdd hlevel_bdd).2.2 zStar φ hφ_mono hφ_tendsto
  obtain ⟨hm_tendsto, hz_next, hstep_stat⟩ :=
    alg1_subseq_step_stat htraj hC1Obj hC1Eq hφ_mono hφ_tendsto
  let m : ℕ → ℕ := fun n ↦ φ (n + 1) - 1
  have hz_prev : Tendsto (fun n ↦ zSeq (m n)) atTop (𝓝 zStar) := by
    rw [show (fun n ↦ zSeq (m n)) = fun n ↦ zSeq (m n + 1) - (zSeq (m n + 1) - zSeq (m n)) from
      funext fun n ↦ by abel]; simpa using hz_next.sub (hstep_conv.comp hm_tendsto)
  have hzEval_tendsto : ∀ j : β, Tendsto (fun n ↦
      blockUpdate (gaussSeidelState (zSeq (m n)) (zSeq (m n + 1)) j) j
        (blockProj (zSeq (m n + 1)) j)) atTop (𝓝 zStar) := by
    intro j
    have h1 : Tendsto (fun n ↦ gaussSeidelState (zSeq (m n)) (zSeq (m n + 1)) j)
        atTop (𝓝 zStar) := by
      simpa only [gaussSeidelState_self, Function.comp_def] using
        ((continuous_gaussSeidelState j).tendsto (zStar, zStar)).comp
          (hz_prev.prodMk_nhds hz_next)
    have h2 := ((continuous_blockProj j).tendsto zStar).comp hz_next
    have hdiff : Tendsto (fun n ↦ blockProj (zSeq (m n + 1)) j -
        blockProj (gaussSeidelState (zSeq (m n)) (zSeq (m n + 1)) j) j) atTop (𝓝 0) := by
      simpa only [sub_self, Function.comp_def] using
        h2.sub (((continuous_blockProj j).tendsto zStar).comp h1)
    have heq : (fun n ↦ blockUpdate (gaussSeidelState (zSeq (m n)) (zSeq (m n + 1)) j) j
        (blockProj (zSeq (m n + 1)) j)) = fun n ↦
        gaussSeidelState (zSeq (m n)) (zSeq (m n + 1)) j +
          blockEmb j (blockProj (zSeq (m n + 1)) j -
            blockProj (gaussSeidelState (zSeq (m n)) (zSeq (m n + 1)) j) j) := funext fun n ↦ by
      simpa only [add_sub_cancel, blockUpdate_blockProj_self] using
        blockUpdate_add_blockEmb (gaussSeidelState (zSeq (m n)) (zSeq (m n + 1)) j) j
          (blockProj (gaussSeidelState (zSeq (m n)) (zSeq (m n + 1)) j) j)
          (blockProj (zSeq (m n + 1)) j -
            blockProj (gaussSeidelState (zSeq (m n)) (zSeq (m n + 1)) j) j)
    rw [heq]; simpa only [blockEmb_zero, add_zero, Function.comp_def] using
      h1.add (((continuous_blockEmb j).tendsto 0).comp hdiff)
  exact ⟨hfeas, normalized_fj_of_block_stationarity_seq hdeconv hfeas hC1Obj hC1Eq
    hzEval_tendsto hz_next hstep_stat⟩
/-- **Theorem 4.5 (Part (ii)(b), block-separable objective)**: when `P.obj` decomposes as a sum
`∑ j, objBlock j (blockProj z j)`, normalized Fritz–John stationarity holds at every
subsequential limit point `z*` without requiring `z^{k+1} - z^k → 0`. -/
theorem theorem4_5_part2b_separable [LinearOrder β]
    (hdeconv : IsDecomposableCNFormOn P gBlock univ univ f)
    {objBlock : ∀ j : β, BW(ιBlock, κBlock, j) → ℝ}
    (hsep : ∀ z : BZ(β, ιBlock, κBlock), P.obj z = ∑ j : β, objBlock j (blockProj z j))
    {zSeq : ℕ → BZ(β, ιBlock, κBlock)} {αSeq : ℕ → ∀ j : β, ιConBlock j → ℝ}
    {σSeq : ℕ → ℝ} {N : ℝ} (htraj : IsAlg1Trajectory P gBlock zSeq αSeq σSeq N)
    (hC1Obj : ContDiff ℝ 1 P.obj)
    (hC1Eq : ∀ (j : β) (i : ιConBlock j), ContDiff ℝ 1 (fun w ↦ gBlock j w i))
    (hmerit_bdd : ∃ π : ℝ, ∀ k : ℕ, alg1Merit P gBlock (zSeq k) (σSeq k) ≤ π)
    (hlevel_bdd : ∀ π : ℝ, Bornology.IsBounded {z : BZ(β, ιBlock, κBlock) | P.obj z ≤ π})
    {zStar : BZ(β, ιBlock, κBlock)} {φ : ℕ → ℕ}
    (hφ_mono : StrictMono φ) (hφ_tendsto : Tendsto (zSeq ∘ φ) atTop (𝓝 zStar)) :
    zStar ∈ cnFeasibleSet P univ univ ∧
    ∃ (η : ℝ) (lam : ∀ j : β, ιConBlock j → ℝ),
      0 ≤ η ∧ η + ∑ j : β, ∑ i : ιConBlock j, |lam j i| = 1 ∧
      (∀ j : β, η • blockProj (∇ P.obj zStar) j +
        ∑ i : ιConBlock j, lam j i • ∇ (fun w ↦ gBlock j w i) (blockProj zStar j) = 0) ∧
      η • ∇ P.obj zStar + ∑ j : β, ∑ i : ιConBlock j, lam j i • ∇ (P.eqCon ⟨j, i⟩) zStar = 0 ∧
      P.IsFritzJohnPoint zStar η (fun p : Σ j : β, ιConBlock j ↦ -lam p.1 p.2) isEmptyElim := by
  have hfeas := (theorem4_5_part2a hdeconv htraj hC1Obj.continuous
    (fun j i ↦ (hC1Eq j i).continuous) hmerit_bdd hlevel_bdd).2.2 zStar φ hφ_mono hφ_tendsto
  obtain ⟨_, hz_next, hstep_raw⟩ := alg1_subseq_step_stat htraj hC1Obj hC1Eq hφ_mono hφ_tendsto
  have hsep_grad : ∀ (z₁ z₂ : BZ(β, ιBlock, κBlock)) (j : β),
      blockProj (∇ P.obj (blockUpdate z₁ j (blockProj z₂ j))) j = blockProj (∇ P.obj z₂) j := by
    intro z₁ z₂ j
    let c₀ := ∑ j' ∈ Finset.univ.erase j,
      (objBlock j' (blockProj z₁ j') - objBlock j' (blockProj z₂ j'))
    have heq_fn : (fun u ↦ P.obj (blockUpdate z₁ j u)) =
        fun u ↦ P.obj (blockUpdate z₂ j u) + c₀ := by
      ext u; rw [hsep (blockUpdate z₁ j u), hsep (blockUpdate z₂ j u),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      simp only [blockProj_blockUpdate_self]
      have hr₁ : ∑ j' ∈ Finset.univ.erase j, objBlock j' (blockProj (blockUpdate z₁ j u) j') =
          ∑ j' ∈ Finset.univ.erase j, objBlock j' (blockProj z₁ j') :=
        Finset.sum_congr rfl fun j' hj' ↦ by
          rw [blockProj_blockUpdate_of_ne z₁ (Finset.ne_of_mem_erase hj')]
      have hr₂ : ∑ j' ∈ Finset.univ.erase j, objBlock j' (blockProj (blockUpdate z₂ j u) j') =
          ∑ j' ∈ Finset.univ.erase j, objBlock j' (blockProj z₂ j') :=
        Finset.sum_congr rfl fun j' hj' ↦ by
          rw [blockProj_blockUpdate_of_ne z₂ (Finset.ne_of_mem_erase hj')]
      rw [hr₁, hr₂]; dsimp [c₀]; rw [Finset.sum_sub_distrib]; ring
    have hg1 := (hasGradientAt_comp_blockUpdate
      ((hC1Obj.differentiable one_ne_zero) (blockUpdate z₁ j (blockProj z₂ j)))).hasFDerivAt
    have hg2 := ((hasGradientAt_comp_blockUpdate
      ((hC1Obj.differentiable one_ne_zero)
        (blockUpdate z₂ j (blockProj z₂ j)))).hasFDerivAt.add_const c₀)
    rw [← heq_fn] at hg2
    have hdual : blockProj (∇ P.obj (blockUpdate z₁ j (blockProj z₂ j))) j =
        blockProj (∇ P.obj (blockUpdate z₂ j (blockProj z₂ j))) j := by
      simpa using congr_arg
        (InnerProductSpace.toDual ℝ (BW(ιBlock, κBlock, j))).symm (hg1.unique hg2)
    rwa [blockUpdate_blockProj_self] at hdual
  exact ⟨hfeas, normalized_fj_of_block_stationarity_seq hdeconv hfeas hC1Obj hC1Eq
    (fun _ ↦ hz_next) hz_next fun n j ↦ by simpa only [hsep_grad] using hstep_raw n j⟩
private lemma kkt_of_positive_fj {zStar : BZ(β, ιBlock, κBlock)}
    {η : ℝ} {lam : ∀ j : β, ιConBlock j → ℝ} (hη : 0 < η)
    (hstat : η • ∇ P.obj zStar +
      ∑ j : β, ∑ i : ιConBlock j, lam j i • ∇ (P.eqCon ⟨j, i⟩) zStar = 0) :
    ∇ P.obj zStar +
      ∑ j : β, ∑ i : ιConBlock j, (lam j i / η) • ∇ (P.eqCon ⟨j, i⟩) zStar = 0 := by
  have hdiv := congr_arg ((1 / η) • ·) hstat
  simpa only [smul_add, smul_zero, smul_smul, one_div_mul_cancel hη.ne', one_smul,
    Finset.smul_sum, one_div_mul_eq_div] using hdiv
/-- **Theorem 4.5 (Part (ii)(c), KKT multipliers under LICQ)**: if a normalized Fritz–John
stationary limit point `z*` satisfies LICQ (`LinearIndependent ℝ (fun p ↦ ∇ (P.eqCon p) z*)`),
then `η > 0` and `α*_{ji} = λ_{ji} / η` are KKT multipliers for `(CNP)`. -/
theorem theorem4_5_part2c_licq (hdeconv : IsDecomposableCNFormOn P gBlock univ univ f)
    {zStar : BZ(β, ιBlock, κBlock)}
    (hdiffEq : ∀ (j : β) (i : ιConBlock j),
      DifferentiableAt ℝ (fun w ↦ gBlock j w i) (blockProj zStar j))
    (hlicq : LinearIndependent ℝ (fun p : Σ j : β, ιConBlock j ↦ ∇ (P.eqCon p) zStar))
    {η : ℝ} {lam : ∀ j : β, ιConBlock j → ℝ} (hη_nonneg : 0 ≤ η)
    (hsum_one : η + ∑ j : β, ∑ i : ιConBlock j, |lam j i| = 1)
    (hstat : η • ∇ P.obj zStar +
      ∑ j : β, ∑ i : ιConBlock j, lam j i • ∇ (P.eqCon ⟨j, i⟩) zStar = 0) :
    0 < η ∧ ∃ αStar : ∀ j : β, ιConBlock j → ℝ,
      (∀ j : β, blockProj (∇ P.obj zStar) j +
        ∑ i : ιConBlock j, αStar j i • ∇ (fun w ↦ gBlock j w i) (blockProj zStar j) = 0) ∧
      ∇ P.obj zStar + ∑ j : β, ∑ i : ιConBlock j, αStar j i • ∇ (P.eqCon ⟨j, i⟩) zStar = 0 := by
  classical
  have hη_pos : 0 < η := lt_of_le_of_ne hη_nonneg fun hη0 ↦ by
    subst hη0
    rw [zero_smul, zero_add, ← Fintype.sum_sigma
      (f := fun p : Σ j : β, ιConBlock j ↦ lam p.1 p.2 • ∇ (P.eqCon p) zStar)] at hstat
    have hlam0 := Fintype.linearIndependent_iff.mp hlicq
      (fun p : Σ j : β, ιConBlock j ↦ lam p.1 p.2) hstat
    simp only [show ∀ j i, lam j i = 0 from fun j i ↦ hlam0 ⟨j, i⟩,
      abs_zero, Finset.sum_const_zero, add_zero] at hsum_one
    exact zero_ne_one hsum_one
  have hstat_joint := kkt_of_positive_fj hη_pos hstat
  refine ⟨hη_pos, fun j i ↦ lam j i / η, fun j ↦ ?_, hstat_joint⟩
  dsimp only; exact block_stationarity_of_joint_eqCon hdeconv hdiffEq hstat_joint j
/-- **Theorem 4.5 (Part (ii)(c), global optimality under convex Lagrangian)**: if a limit point
`(x*, y*) ∈ X(f)` satisfies Fritz–John stationarity with `η > 0` and convex scaled Lagrangian
`z ↦ η g(z) + ∑_{j,i} λ_{ji} g_{ji}(z)`, then `(x*, y*)` is globally optimal for `(CNP)` and
`x*` is globally optimal for `(CNO)`. -/
theorem theorem4_5_part2c_convex_lagrangian
    (hdeconv : IsDecomposableCNFormOn P gBlock univ univ f)
    {xStar : BX(β, ιBlock)} {yStar : BY(β, κBlock)}
    (hzStar : pairEmb xStar yStar ∈ cnPointSet P univ univ f)
    (hdiffObj : DifferentiableAt ℝ P.obj (pairEmb xStar yStar))
    (hdiffEq : ∀ (j : β) (i : ιConBlock j),
      DifferentiableAt ℝ (fun w ↦ gBlock j w i) (blockProj (pairEmb xStar yStar) j))
    {η : ℝ} {lam : ∀ j : β, ιConBlock j → ℝ} (hη : 0 < η)
    (hstat : η • ∇ P.obj (pairEmb xStar yStar) +
      ∑ j : β, ∑ i : ιConBlock j, lam j i • ∇ (P.eqCon ⟨j, i⟩) (pairEmb xStar yStar) = 0)
    (hconv : ConvexOn ℝ univ
      (fun z ↦ η * P.obj z + ∑ j : β, ∑ i : ιConBlock j, lam j i * P.eqCon ⟨j, i⟩ z)) :
    IsGlobalOptCNP P (pairEmb xStar yStar) ∧ IsGlobalOptCNO f xStar := by
  have hstat_joint : ∇ P.obj (pairEmb xStar yStar) +
      ∑ p : Σ j : β, ιConBlock j,
        (lam p.1 p.2 / η) • ∇ (P.eqCon p) (pairEmb xStar yStar) = 0 := by
    rw [Fintype.sum_sigma]; exact kkt_of_positive_fj hη hstat
  have hconvL : ConvexOn ℝ univ
      (fun z ↦ cnLagrangian P z (fun p : Σ j : β, ιConBlock j ↦ lam p.1 p.2 / η)) := by
    have heq : (fun z ↦ cnLagrangian P z (fun p : Σ j : β, ιConBlock j ↦ lam p.1 p.2 / η)) =
        fun z ↦ (1 / η) *
          (η * P.obj z + ∑ j : β, ∑ i : ιConBlock j, lam j i * P.eqCon ⟨j, i⟩ z) := by
      ext z; rw [cnLagrangian_apply, Fintype.sum_sigma, mul_add, ← mul_assoc,
        one_div_mul_cancel hη.ne', one_mul, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    rw [heq]; refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
    have hle := mul_le_mul_of_nonneg_left (hconv.2 (mem_univ z₁) (mem_univ z₂) ha hb hab)
      (one_div_nonneg.mpr hη.le)
    simp only [smul_eq_mul] at hle ⊢; linarith
  exact theorem3_6_global_of_convex_lagrangian
    (αStar := fun p : Σ j : β, ιConBlock j ↦ lam p.1 p.2 / η)
    (isDecomposableCNFormOn_def _ _ _ _ _ ▸ hdeconv).1
    hzStar hdiffObj (differentiableAt_eqCon_of_decomposable hdeconv hdiffEq) hstat_joint hconvL
/-- **Theorem 4.5 (Part (ii)(c), global optimality under nonnegative multipliers)**: if a limit
point `(x*, y*) ∈ X(f)` satisfies Fritz–John stationarity with `η > 0` and `λ_{ji} ≥ 0`, then
`(x*, y*)` is globally optimal for `(CNP)` and `x*` is globally optimal for `(CNO)`. -/
theorem theorem4_5_part2c_nonneg (hdeconv : IsDecomposableCNFormOn P gBlock univ univ f)
    {xStar : BX(β, ιBlock)} {yStar : BY(β, κBlock)}
    (hzStar : pairEmb xStar yStar ∈ cnPointSet P univ univ f)
    (hdiffObj : DifferentiableAt ℝ P.obj (pairEmb xStar yStar))
    (hdiffEq : ∀ (j : β) (i : ιConBlock j),
      DifferentiableAt ℝ (fun w ↦ gBlock j w i) (blockProj (pairEmb xStar yStar) j))
    {η : ℝ} {lam : ∀ j : β, ιConBlock j → ℝ} (hη : 0 < η)
    (hlam_nonneg : ∀ (j : β) (i : ιConBlock j), 0 ≤ lam j i)
    (hstat : η • ∇ P.obj (pairEmb xStar yStar) +
      ∑ j : β, ∑ i : ιConBlock j, lam j i • ∇ (P.eqCon ⟨j, i⟩) (pairEmb xStar yStar) = 0) :
    IsGlobalOptCNP P (pairEmb xStar yStar) ∧ IsGlobalOptCNO f xStar := by
  have hstat_joint : ∇ P.obj (pairEmb xStar yStar) +
      ∑ p : Σ j : β, ιConBlock j,
        (lam p.1 p.2 / η) • ∇ (P.eqCon p) (pairEmb xStar yStar) = 0 := by
    rw [Fintype.sum_sigma]; exact kkt_of_positive_fj hη hstat
  exact theorem3_6_global_of_nonneg (isDecomposableCNFormOn_def _ _ _ _ _ ▸ hdeconv).1
    hzStar hdiffObj (differentiableAt_eqCon_of_decomposable hdeconv hdiffEq)
    (fun ⟨j, i⟩ ↦ div_nonneg (hlam_nonneg j i) hη.le) hstat_joint
end Theorem45Proofs
end Algorithm1AndTheorem45
end Papers.arxiv_2202_07316
