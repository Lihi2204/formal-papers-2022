module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shtoff, "Efficient algorithms for
   implementing incremental proximal-point methods", arXiv:2205.01457 (v2),
   https://arxiv.org/abs/2205.01457. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SparseSphere.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Papers.arxiv_2205_01457.QuadraticSaddle

import PaperLib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Matrix.Order

/-!
# Factorization Machine Model, Quadratic Representation, and Spectral Step-Size Bounds

Formalization of the factorization machine inference model, Rendle's linear-time evaluation
identity, click-through rate (CTR) cross-entropy reductions to `Real.softplus`, full parameter
concatenation and symmetric Kronecker quadratic-form representation, and eigenvalue and step-size
bounds for the interaction matrix and full parameter Hessian, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source erratum

In `arXiv:2205.01457v2` Section 5.5.1 (Lemma 10, eigenvalue lemma for `Ã`), taking the maximum
over coordinates turns `-a_i^2` into `-min_i a_i^2` rather than `-‖a‖_∞^2`; at `a = (28, 17, 17)`
and `y = -1`, `Ã` has eigenvalue `833 > 784 = max(‖a‖_∞^2, ‖a‖_2^2 - ‖a‖_∞^2)`
(`exists_fmTildeMat_eigenvalue_gt_literal_bound`). The sharp coordinatewise maximum
`fmSpectralBound` (`max_i max(a_i^2, ‖a‖_2^2 - a_i^2)`) and the `{0, 1}` feature-indicator bound
are proved here.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_01457

open Filter Set Topology
open scoped Kronecker Matrix NNReal RealInnerProductSpace

/-! ### Factorization machine inference, Rendle's identity, and CTR loss reductions -/

section FMInferenceAndCTR

/-- The `i`-th latent embedding vector (column `i` of `V : Matrix (Fin k) (Fin d) ℝ`). -/
def fmLatentVec {k d : ℕ} (V : Matrix (Fin k) (Fin d) ℝ) (i : Fin d) :
    EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun r ↦ V r i)

/-- Unapplied defining formula for `fmLatentVec`. -/
theorem fmLatentVec_def {k d : ℕ} (V : Matrix (Fin k) (Fin d) ℝ) :
    fmLatentVec V = fun i ↦ WithLp.toLp 2 (fun r ↦ V r i) := (rfl)

/-- Coordinate evaluation formula for `fmLatentVec`. -/
@[simp] theorem fmLatentVec_apply {k d : ℕ} (V : Matrix (Fin k) (Fin d) ℝ)
    (i : Fin d) (r : Fin k) : fmLatentVec V i r = V r i := (rfl)

/-- Inner product of two latent embedding columns of `V`. -/
@[simp] theorem inner_fmLatentVec {k d : ℕ} (V : Matrix (Fin k) (Fin d) ℝ) (i j : Fin d) :
    ⟪fmLatentVec V i, fmLatentVec V j⟫ = ∑ r : Fin k, V r i * V r j := by
  simp [PiLp.inner_apply, fmLatentVec, mul_comm]

/-- Factorization machine prediction `w₀ + ⟪w, a⟫ + ∑_{i < j} a_i a_j ⟪v_i, v_j⟫` for bias `w₀`,
linear weights `w`, input feature vector `a`, and latent column matrix `V`. -/
def fmInference {d k : ℕ} (w₀ : ℝ) (w a : EuclideanSpace ℝ (Fin d))
    (V : Matrix (Fin k) (Fin d) ℝ) : ℝ :=
  w₀ + ⟪w, a⟫ + ∑ i : Fin d, ∑ j ∈ Finset.Ioi i, a i * a j * (∑ r : Fin k, V r i * V r j)

/-- Unapplied defining formula for `fmInference`. -/
theorem fmInference_def {d k : ℕ} (w₀ : ℝ) (w a : EuclideanSpace ℝ (Fin d)) :
    fmInference w₀ w a = fun V : Matrix (Fin k) (Fin d) ℝ ↦
      w₀ + ⟪w, a⟫ + ∑ i : Fin d, ∑ j ∈ Finset.Ioi i, a i * a j * (∑ r : Fin k, V r i * V r j) :=
  (rfl)

/-- Pointwise evaluation formula for `fmInference`. -/
@[simp] theorem fmInference_apply {d k : ℕ} (w₀ : ℝ) (w a : EuclideanSpace ℝ (Fin d))
    (V : Matrix (Fin k) (Fin d) ℝ) :
    fmInference w₀ w a V =
      w₀ + ⟪w, a⟫ + ∑ i : Fin d, ∑ j ∈ Finset.Ioi i, a i * a j * (∑ r : Fin k, V r i * V r j) :=
  (rfl)

/-- Expression of `fmInference` in terms of Euclidean inner products of `fmLatentVec V i`. -/
theorem fmInference_eq_inner_fmLatentVec {d k : ℕ} (w₀ : ℝ) (w a : EuclideanSpace ℝ (Fin d))
    (V : Matrix (Fin k) (Fin d) ℝ) :
    fmInference w₀ w a V = w₀ + ⟪w, a⟫ +
      ∑ i : Fin d, ∑ j ∈ Finset.Ioi i, a i * a j * ⟪fmLatentVec V i, fmLatentVec V j⟫ := by
  simp [fmInference_apply]

private lemma sum_symmetric_offDiag {d : ℕ} (f : Fin d → Fin d → ℝ)
    (hsym : ∀ i j, f i j = f j i) :
    (∑ i : Fin d, ∑ j : Fin d, f i j) - (∑ i : Fin d, f i i) =
      2 * ∑ i : Fin d, ∑ j ∈ Finset.Ioi i, f i j := by
  have hIio (i : Fin d) : Finset.univ.filter (· < i) = Finset.Iio i := by ext j; simp
  have hIoi (i : Fin d) : Finset.univ.filter (i < ·) = Finset.Ioi i := by ext j; simp
  have hsplit (i : Fin d) : (∑ j : Fin d, f i j) =
      f i i + (∑ j ∈ Finset.Iio i, f i j) + (∑ j ∈ Finset.Ioi i, f i j) := by
    have hp (j : Fin d) : f i j = (if j = i then f i j else 0) + (if j < i then f i j else 0) +
        (if i < j then f i j else 0) := by
      rcases lt_trichotomy j i with hlt | rfl | hgt
      · simp [hlt, hlt.ne, not_lt.mpr hlt.le]
      · simp
      · simp [hgt, hgt.ne', not_lt.mpr hgt.le]
    rw [Finset.sum_congr rfl fun j _ ↦ hp j]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      ← Finset.sum_filter, hIio, hIoi]
  have hswap : (∑ i : Fin d, ∑ j ∈ Finset.Iio i, f i j) =
      ∑ i : Fin d, ∑ j ∈ Finset.Ioi i, f i j := by
    simp_rw [← hIio, ← hIoi, Finset.sum_filter]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hsym i j]
  have hall : (∑ i : Fin d, ∑ j : Fin d, f i j) = (∑ i : Fin d, f i i) +
      (∑ i : Fin d, ∑ j ∈ Finset.Iio i, f i j) + (∑ i : Fin d, ∑ j ∈ Finset.Ioi i, f i j) := by
    simp_rw [hsplit, Finset.sum_add_distrib]
  linarith

/-- Rendle's `O(d k)` factorization-machine identity rewriting the strict upper-triangular sum of
pairwise inner products as a difference of row-wise squared sums. -/
theorem fmInference_eq_rendle {d k : ℕ} (w₀ : ℝ) (w a : EuclideanSpace ℝ (Fin d))
    (V : Matrix (Fin k) (Fin d) ℝ) :
    fmInference w₀ w a V = w₀ + ⟪w, a⟫ +
      (1 / 2) * ((∑ r : Fin k, (∑ i : Fin d, V r i * a i) ^ 2) -
        ∑ r : Fin k, ∑ i : Fin d, (V r i * a i) ^ 2) := by
  rw [fmInference_apply]; congr 1
  have hrow (r : Fin k) : (∑ i : Fin d, V r i * a i) ^ 2 - (∑ i : Fin d, (V r i * a i) ^ 2) =
      2 * ∑ i : Fin d, ∑ j ∈ Finset.Ioi i, a i * a j * (V r i * V r j) := by
    rw [sq, Finset.sum_mul_sum, show (∑ i : Fin d, (V r i * a i) ^ 2) =
      ∑ i : Fin d, (V r i * a i) * (V r i * a i) from Finset.sum_congr rfl fun _ _ ↦ sq _,
      sum_symmetric_offDiag (fun i j ↦ (V r i * a i) * (V r j * a j)) (fun _ _ ↦ by ring)]
    exact congrArg (2 * ·) (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring)
  rw [← Finset.sum_sub_distrib]; simp_rw [hrow, ← Finset.mul_sum]
  have hcomm : (∑ r : Fin k, ∑ i : Fin d, ∑ j ∈ Finset.Ioi i, a i * a j * (V r i * V r j)) =
      ∑ i : Fin d, ∑ j ∈ Finset.Ioi i, a i * a j * (∑ r : Fin k, V r i * V r j) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hcomm]; ring

private lemma neg_log_sigmoid (φ : ℝ) : -Real.log (Real.sigmoid φ) = Real.softplus (-φ) := by
  rw [Real.sigmoid_def, Real.log_inv, neg_neg, Real.softplus_def]

private lemma neg_log_one_sub_sigmoid (φ : ℝ) :
    -Real.log (1 - Real.sigmoid φ) = Real.softplus φ := by
  rw [← Real.sigmoid_neg φ, Real.sigmoid_def, neg_neg, Real.log_inv, neg_neg, Real.softplus_def]

/-- Binary cross-entropy reduction for `{0, 1}` click labels: for `y = 0 ∨ y = 1` and
`p = Real.sigmoid φ`, `(-y) * log p - (1 - y) * log(1 - p) = Real.softplus ((1 - 2 * y) * φ)`.
-/
theorem fmCTR_crossEntropy_zero_one (φ : ℝ) {y : ℝ} (hy : y = 0 ∨ y = 1) :
    (-y) * Real.log (Real.sigmoid φ) - (1 - y) * Real.log (1 - Real.sigmoid φ) =
      Real.softplus ((1 - 2 * y) * φ) := by
  rcases hy with rfl | rfl
  · rw [show (-0 : ℝ) * Real.log (Real.sigmoid φ) -
        (1 - 0) * Real.log (1 - Real.sigmoid φ) = -Real.log (1 - Real.sigmoid φ) by ring,
      neg_log_one_sub_sigmoid]
    ring_nf
  · rw [show (-1 : ℝ) * Real.log (Real.sigmoid φ) -
        (1 - 1) * Real.log (1 - Real.sigmoid φ) = -Real.log (Real.sigmoid φ) by ring,
      neg_log_sigmoid]
    ring_nf

/-- Binary cross-entropy reduction for `{-1, 1}` click/skip labels: for `y = -1 ∨ y = 1`, the
negative log-likelihood equals `Real.softplus (-y * φ)`. -/
theorem fmCTR_crossEntropy_pm_one (φ : ℝ) {y : ℝ} (hy : y = -1 ∨ y = 1) :
    (if y = 1 then -Real.log (Real.sigmoid φ)
      else -Real.log (1 - Real.sigmoid φ)) = Real.softplus (-y * φ) := by
  rcases hy with rfl | rfl <;> split_ifs with h
  · norm_num at h
  · rw [neg_log_one_sub_sigmoid]; ring_nf
  · rw [neg_log_sigmoid]; ring_nf
  · exact absurd rfl h

end FMInferenceAndCTR

/-! ### Parameter concatenation equivalence and Kronecker quadratic-form representation -/

section FMParamAndQuadForm

/-- Canonical index equivalence identifying `(Fin 1 ⊕ Fin d) ⊕ (Fin d × Fin k)` with
`Fin (1 + d + d * k)`. -/
def fmIdxEquiv (d k : ℕ) : (Fin 1 ⊕ Fin d) ⊕ (Fin d × Fin k) ≃ Fin (1 + d + d * k) :=
  (Equiv.sumCongr (finSumFinEquiv (m := 1) (n := d))
    (finProdFinEquiv (m := d) (n := k))).trans (finSumFinEquiv (m := 1 + d) (n := d * k))

/-- Unapplied defining formula for `fmIdxEquiv`. -/
theorem fmIdxEquiv_def (d k : ℕ) : fmIdxEquiv d k =
    (Equiv.sumCongr (finSumFinEquiv (m := 1) (n := d))
      (finProdFinEquiv (m := d) (n := k))).trans (finSumFinEquiv (m := 1 + d) (n := d * k)) :=
  (rfl)

/-- Linear equivalence decomposing a concatenated FM parameter vector
`x : EuclideanSpace ℝ (Fin (1 + d + d * k))` into `(w₀, w, V)`. -/
def fmParamEquiv (d k : ℕ) :
    EuclideanSpace ℝ (Fin (1 + d + d * k)) ≃ₗ[ℝ]
      ℝ × EuclideanSpace ℝ (Fin d) × Matrix (Fin k) (Fin d) ℝ where
  toFun x :=
    (x.ofLp (fmIdxEquiv d k (Sum.inl (Sum.inl 0))),
     WithLp.toLp 2 (fun i ↦ x.ofLp (fmIdxEquiv d k (Sum.inl (Sum.inr i)))),
     Matrix.of (fun r i ↦ x.ofLp (fmIdxEquiv d k (Sum.inr (i, r)))))
  invFun p := WithLp.toLp 2 fun idx ↦ match (fmIdxEquiv d k).symm idx with
    | Sum.inl (Sum.inl _) => p.1
    | Sum.inl (Sum.inr i) => p.2.1.ofLp i
    | Sum.inr ir => p.2.2.vec ir
  map_add' _ _ := by ext <;> rfl
  map_smul' _ _ := by ext <;> rfl
  left_inv x := by
    ext idx; change (match (fmIdxEquiv d k).symm idx with
      | Sum.inl (Sum.inl _) => x.ofLp (fmIdxEquiv d k (Sum.inl (Sum.inl 0)))
      | Sum.inl (Sum.inr i) => x.ofLp (fmIdxEquiv d k (Sum.inl (Sum.inr i)))
      | Sum.inr ir => x.ofLp (fmIdxEquiv d k (Sum.inr ir))) = x.ofLp idx
    generalize h : (fmIdxEquiv d k).symm idx = s
    have hidx : idx = fmIdxEquiv d k s := ((fmIdxEquiv d k).symm_apply_eq).mp h
    subst hidx; rcases s with (u | i) | ⟨i, r⟩ <;> [rw [Fin.eq_zero u]; rfl; rfl]
  right_inv p := by rcases p with ⟨w₀, w, V⟩; ext <;> simp [Matrix.vec]

/-- Unapplied defining formula for `fmParamEquiv` on parameter vectors. -/
theorem fmParamEquiv_def (d k : ℕ) : ⇑(fmParamEquiv d k) = fun x ↦
    (x.ofLp (fmIdxEquiv d k (Sum.inl (Sum.inl 0))),
     WithLp.toLp 2 (fun i ↦ x.ofLp (fmIdxEquiv d k (Sum.inl (Sum.inr i)))),
     Matrix.of (fun r i ↦ x.ofLp (fmIdxEquiv d k (Sum.inr (i, r))))) := (rfl)

/-- Pointwise evaluation formula for `fmParamEquiv` on `(fmParamEquiv d k).symm`. -/
theorem fmParamEquiv_apply_symm {d k : ℕ} (w₀ : ℝ) (w : EuclideanSpace ℝ (Fin d))
    (V : Matrix (Fin k) (Fin d) ℝ) :
    fmParamEquiv d k ((fmParamEquiv d k).symm (w₀, w, V)) = (w₀, w, V) :=
  (fmParamEquiv d k).apply_symm_apply (w₀, w, V)

private lemma ofLp_fmParamEquiv_symm_comp {d k : ℕ}
    (p : ℝ × EuclideanSpace ℝ (Fin d) × Matrix (Fin k) (Fin d) ℝ)
    (s : (Fin 1 ⊕ Fin d) ⊕ (Fin d × Fin k)) :
    ((fmParamEquiv d k).symm p).ofLp (fmIdxEquiv d k s) =
      Sum.elim (Sum.elim (fun _ : Fin 1 ↦ p.1) p.2.1.ofLp) p.2.2.vec s := by
  change (match (fmIdxEquiv d k).symm (fmIdxEquiv d k s) with
    | Sum.inl (Sum.inl _) => p.1 | Sum.inl (Sum.inr i) => p.2.1.ofLp i
    | Sum.inr ir => p.2.2.vec ir) = _
  rw [(fmIdxEquiv d k).symm_apply_apply]; rcases s with (u | i) | ir <;> rfl

/-- Euclidean inner product of two parameter vectors in terms of their `(w₀, w, V)` components. -/
theorem inner_eq_of_fmParamEquiv {d k : ℕ} (x x' : EuclideanSpace ℝ (Fin (1 + d + d * k))) :
    let p := fmParamEquiv d k x
    let p' := fmParamEquiv d k x'
    ⟪x, x'⟫ = p.1 * p'.1 + ⟪p.2.1, p'.2.1⟫ +
      ∑ i : Fin d, ∑ r : Fin k, p.2.2 r i * p'.2.2 r i := by
  intro p p'
  have hx : x = (fmParamEquiv d k).symm p := by simp [p]
  have hx' : x' = (fmParamEquiv d k).symm p' := by simp [p']
  rw [hx, hx', PiLp.inner_apply, ← (fmIdxEquiv d k).sum_comp]
  simp only [RCLike.inner_apply, conj_trivial, ofLp_fmParamEquiv_symm_comp]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_one, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Matrix.vec]
  rw [show (∑ i : Fin d, ∑ r : Fin k, p'.2.2 r i * p.2.2 r i) =
    ∑ i : Fin d, ∑ r : Fin k, p.2.2 r i * p'.2.2 r i from
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]; ring

/-- Squared Euclidean norm identity `‖x‖ ^ 2 = w₀ ^ 2 + ‖w‖ ^ 2 + ∑ i, ∑ r, (V r i) ^ 2`. -/
theorem norm_sq_eq_of_fmParamEquiv {d k : ℕ} (x : EuclideanSpace ℝ (Fin (1 + d + d * k))) :
    let p := fmParamEquiv d k x
    ‖x‖ ^ 2 = p.1 ^ 2 + ‖p.2.1‖ ^ 2 + ∑ i : Fin d, ∑ r : Fin k, (p.2.2 r i) ^ 2 := by
  intro p; rw [← real_inner_self_eq_norm_sq, inner_eq_of_fmParamEquiv x x]
  dsimp only [p]; simp only [real_inner_self_eq_norm_sq, sq]

/-- Zero-diagonal feature interaction matrix `Ã = -y • (a aᵀ - diag(a_1^2, ..., a_d^2))`. -/
def fmTildeMat {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (y : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  -y • (Matrix.vecMulVec a.ofLp a.ofLp - Matrix.diagonal (fun i ↦ a i ^ 2))

/-- Unapplied defining formula for `fmTildeMat`. -/
theorem fmTildeMat_def {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) : fmTildeMat a = fun y ↦
    -y • (Matrix.vecMulVec a.ofLp a.ofLp - Matrix.diagonal (fun i ↦ a i ^ 2)) := (rfl)

/-- Entrywise formula for `fmTildeMat`: zero on the diagonal and `-y * a i * a j` off-diagonal. -/
@[simp] theorem fmTildeMat_apply {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (y : ℝ) (i j : Fin d) :
    fmTildeMat a y i j = if i = j then 0 else -y * a i * a j := by
  simp only [fmTildeMat, Matrix.smul_apply, Matrix.sub_apply, Matrix.vecMulVec_apply,
    Matrix.diagonal_apply, smul_eq_mul]
  split_ifs with h <;> [subst h; skip] <;> ring

/-- `fmTildeMat a y` is symmetric. -/
theorem isSymm_fmTildeMat {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    (fmTildeMat a y).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, fmTildeMat_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]; ring

/-- `fmTildeMat a y` is Hermitian over `ℝ`. -/
theorem isHermitian_fmTildeMat {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    (fmTildeMat a y).IsHermitian := isSymm_fmTildeMat a y

/-- Quadratic form of `fmTildeMat a y` on `u : EuclideanSpace ℝ (Fin d)`. -/
theorem inner_fmTildeMat_self {d : ℕ} (a u : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    ⟪u, (fmTildeMat a y).toEuclideanLin u⟫ =
      -y * (⟪a, u⟫ ^ 2 - ∑ j : Fin d, a j ^ 2 * u j ^ 2) := by
  have hexp : ⟪u, (fmTildeMat a y).toEuclideanLin u⟫ =
      ∑ i : Fin d, ∑ j : Fin d, u i * (fmTildeMat a y i j * u j) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm, Finset.mul_sum]
  have hvv : (∑ i : Fin d, ∑ j : Fin d, u i * ((a i * a j - if i = j then a i ^ 2 else 0) * u j)) =
      ⟪a, u⟫ ^ 2 - ∑ j : Fin d, a j ^ 2 * u j ^ 2 := by
    have h1 : ⟪a, u⟫ ^ 2 = ∑ i : Fin d, ∑ j : Fin d, (a i * u i) * (a j * u j) := by
      rw [PiLp.inner_apply, sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        simp [RCLike.inner_apply]; ring
    have h2 : (∑ j : Fin d, a j ^ 2 * u j ^ 2) =
        ∑ i : Fin d, ∑ j : Fin d, u i * ((if i = j then a i ^ 2 else 0) * u j) := by
      symm; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp [sq]; ring
      · intro j _ hji; simp [hji.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [h1, h2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp, ← hvv, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fmTildeMat_apply]; split_ifs with h <;> [subst h; skip] <;> ring

/-- Full `(1 + d + d * k) × (1 + d + d * k)` quadratic matrix `[[0, 0], [0, Ã ⊗ₖ I_k]]`. -/
def fmQuadMat {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (y : ℝ) (k : ℕ) :
    Matrix (Fin (1 + d + d * k)) (Fin (1 + d + d * k)) ℝ :=
  Matrix.reindex (fmIdxEquiv d k) (fmIdxEquiv d k)
    (Matrix.fromBlocks (0 : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ) 0 0
      (fmTildeMat a y ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℝ)))

/-- Unapplied defining formula for `fmQuadMat`. -/
theorem fmQuadMat_def {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (y : ℝ) : fmQuadMat a y = fun k ↦
    Matrix.reindex (fmIdxEquiv d k) (fmIdxEquiv d k)
      (Matrix.fromBlocks (0 : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ) 0 0
        (fmTildeMat a y ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℝ))) := (rfl)

/-- Entrywise evaluation formula for `fmQuadMat` via `fmIdxEquiv`. -/
@[simp] theorem fmQuadMat_apply {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (y : ℝ) (k : ℕ)
    (idx₁ idx₂ : Fin (1 + d + d * k)) :
    fmQuadMat a y k idx₁ idx₂ =
      Matrix.fromBlocks (0 : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ) 0 0
        (fmTildeMat a y ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℝ))
        ((fmIdxEquiv d k).symm idx₁) ((fmIdxEquiv d k).symm idx₂) := (rfl)

/-- Linear coefficient vector `(-y, -y • a, 0)` for the FM CTR quadratic representation. -/
def fmQuadLin {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (y : ℝ) (k : ℕ) :
    EuclideanSpace ℝ (Fin (1 + d + d * k)) := (fmParamEquiv d k).symm (-y, -y • a, 0)

/-- Unapplied defining formula for `fmQuadLin`. -/
theorem fmQuadLin_def {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    fmQuadLin a y = fun k ↦ (fmParamEquiv d k).symm (-y, -y • a, 0) := (rfl)

/-- Decomposition of `fmQuadLin` under `fmParamEquiv`. -/
@[simp] theorem fmParamEquiv_fmQuadLin {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (y : ℝ) (k : ℕ) :
    fmParamEquiv d k (fmQuadLin a y k) = (-y, -y • a, 0) :=
  (fmParamEquiv d k).apply_symm_apply _

/-- `fmQuadMat a y k` is symmetric. -/
theorem isSymm_fmQuadMat {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (y : ℝ) (k : ℕ) :
    (fmQuadMat a y k).IsSymm := by
  have hKT : (fmTildeMat a y ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℝ))ᵀ =
      fmTildeMat a y ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℝ) :=
    (isHermitian_fmTildeMat a y).kronecker Matrix.isHermitian_one
  ext idx₁ idx₂; simp only [Matrix.transpose_apply, fmQuadMat_apply]
  generalize (fmIdxEquiv d k).symm idx₁ = s₁; generalize (fmIdxEquiv d k).symm idx₂ = s₂
  rcases s₁ with b₁ | v₁ <;> rcases s₂ with b₂ | v₂ <;>
    [simp; simp; simp; simpa [Matrix.fromBlocks] using congrFun (congrFun hKT v₁) v₂]

/-- `fmQuadMat a y k` is Hermitian over `ℝ`. -/
theorem isHermitian_fmQuadMat {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (y : ℝ) (k : ℕ) :
    (fmQuadMat a y k).IsHermitian := isSymm_fmQuadMat a y k

/-- Row-wise decomposition of `⟪x, (fmQuadMat a y k) x⟫` across the `k` embedding rows of `V`. -/
theorem inner_fmQuadMat_self {d k : ℕ} (a : EuclideanSpace ℝ (Fin d)) (y : ℝ)
    (x : EuclideanSpace ℝ (Fin (1 + d + d * k))) :
    let V := (fmParamEquiv d k x).2.2
    ⟪x, (fmQuadMat a y k).toEuclideanLin x⟫ =
      ∑ r : Fin k, ⟪WithLp.toLp 2 (fun i ↦ V r i),
        (fmTildeMat a y).toEuclideanLin (WithLp.toLp 2 (fun i ↦ V r i))⟫ := by
  intro V; set p := fmParamEquiv d k x
  have hx : x = (fmParamEquiv d k).symm (p.1, p.2.1, V) := by simp [p, V]
  rw [hx, PiLp.inner_apply, ← (fmIdxEquiv d k).sum_comp]
  have hmul (s : (Fin 1 ⊕ Fin d) ⊕ (Fin d × Fin k)) :
      ((fmQuadMat a y k).toEuclideanLin ((fmParamEquiv d k).symm (p.1, p.2.1, V))).ofLp
          (fmIdxEquiv d k s) =
        match s with
        | Sum.inl _ => 0
        | Sum.inr (i, r) => ∑ j : Fin d, fmTildeMat a y i j * V r j := by
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]; rw [← (fmIdxEquiv d k).sum_comp]
    simp only [fmQuadMat_apply, Equiv.symm_apply_apply, ofLp_fmParamEquiv_symm_comp]
    rcases s with b | ⟨i, r⟩
    · rw [Fintype.sum_sum_type]; simp
    · rw [Fintype.sum_sum_type]
      simp only [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        zero_mul, Finset.sum_const_zero, zero_add, Sum.elim_inr]
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single r]
      · simp [Matrix.kroneckerMap_apply, Matrix.vec]
      · intro r' _ hr'; simp [Matrix.kroneckerMap_apply, hr'.symm]
      · intro hr; exact absurd (Finset.mem_univ r) hr
  simp only [RCLike.inner_apply, conj_trivial, hmul, ofLp_fmParamEquiv_symm_comp]
  rw [Fintype.sum_sum_type]; simp only [zero_mul, Finset.sum_const_zero, zero_add, Sum.elim_inr]
  rw [Fintype.sum_prod_type, Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Matrix.vec, mul_comm]

/-- Quadratic-form representation of the FM CTR inner model:
`quadForm (fmQuadMat a y k) (fmQuadLin a y k) 0 x = -y * fmInference w₀ w a V`. -/
theorem quadForm_fmQuadMat_eq_neg_mul_fmInference {d k : ℕ}
    (a : EuclideanSpace ℝ (Fin d)) (y : ℝ) (x : EuclideanSpace ℝ (Fin (1 + d + d * k))) :
    let p := fmParamEquiv d k x
    quadForm (fmQuadMat a y k) (fmQuadLin a y k) 0 x = -y * fmInference p.1 p.2.1 a p.2.2 := by
  intro p
  rw [quadForm_apply, add_zero, inner_fmQuadMat_self, inner_eq_of_fmParamEquiv (fmQuadLin a y k) x,
    fmParamEquiv_fmQuadLin, fmInference_eq_rendle]; dsimp only
  have hrow (r : Fin k) :
      ⟪WithLp.toLp 2 (fun i ↦ (fmParamEquiv d k x).2.2 r i),
          (fmTildeMat a y).toEuclideanLin (WithLp.toLp 2 (fun i ↦ (fmParamEquiv d k x).2.2 r i))⟫ =
        -y * ((∑ i : Fin d, p.2.2 r i * a i) ^ 2 - ∑ i : Fin d, (p.2.2 r i * a i) ^ 2) := by
    rw [inner_fmTildeMat_self]; congr 1
    have h1 : ⟪a, WithLp.toLp 2 (fun i ↦ (fmParamEquiv d k x).2.2 r i)⟫ =
        ∑ i : Fin d, p.2.2 r i * a i := by simp [PiLp.inner_apply, p]
    have h2 : (∑ j : Fin d, a j ^ 2 * (fmParamEquiv d k x).2.2 r j ^ 2) =
        ∑ j : Fin d, (p.2.2 r j * a j) ^ 2 := Finset.sum_congr rfl fun j _ ↦ by dsimp [p]; ring
    rw [h1, h2]
  rw [Finset.sum_congr rfl fun r _ ↦ hrow r, ← Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hlin : ⟪-y • a, (fmParamEquiv d k x).2.1⟫ = -y * ⟪p.2.1, a⟫ := by
    rw [real_inner_smul_left, real_inner_comm]
  have hz : (∑ i : Fin d, ∑ r : Fin k, (0 : Matrix (Fin k) (Fin d) ℝ) r i *
      (fmParamEquiv d k x).2.2 r i) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ zero_mul _
  rw [hz, add_zero, hlin]; dsimp only [p]; ring

/-- Block-diagonal inversion and linear action of `(s • fmQuadMat a y k + μ • 1)⁻¹` under
`fmParamEquiv`, reducing the solve to `s • (fmTildeMat a y ⊗ₖ 1) + μ • 1`. -/
theorem fmParamEquiv_smul_fmQuadMat_add_smul_one_inv {d k : ℕ}
    (a : EuclideanSpace ℝ (Fin d)) (y s : ℝ) {μ : ℝ} (hμ : μ ≠ 0)
    (hK : IsUnit (s • (fmTildeMat a y ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℝ)) + μ • 1))
    (z : EuclideanSpace ℝ (Fin (1 + d + d * k))) :
    let K := s • (fmTildeMat a y ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℝ)) + μ • 1
    let pz := fmParamEquiv d k z
    IsUnit (s • fmQuadMat a y k + μ • 1) ∧
      fmParamEquiv d k ((s • fmQuadMat a y k + μ • 1)⁻¹.toEuclideanLin z) =
        (μ⁻¹ * pz.1, μ⁻¹ • pz.2.1, Matrix.of (fun r i ↦ (K⁻¹ *ᵥ pz.2.2.vec) (i, r))) := by
  intro K pz
  let B₁ : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ := μ • 1
  let B₁_inv : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ := μ⁻¹ • 1
  have hB₁_mul : B₁ * B₁_inv = 1 := by
    dsimp only [B₁, B₁_inv]; rw [smul_mul_smul_comm, mul_inv_cancel₀ hμ, one_smul, mul_one]
  have hB₁_inv_mul : B₁_inv * B₁ = 1 := by
    dsimp only [B₁, B₁_inv]; rw [smul_mul_smul_comm, inv_mul_cancel₀ hμ, one_smul, mul_one]
  have hK_det : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det K).mp hK
  let M_blk := Matrix.fromBlocks B₁ 0 0 K
  let M_blk_inv := Matrix.fromBlocks B₁_inv 0 0 K⁻¹
  have hM_eq : s • fmQuadMat a y k + μ • 1 =
      Matrix.reindex (fmIdxEquiv d k) (fmIdxEquiv d k) M_blk := by
    ext idx₁ idx₂
    have heq : (idx₁ = idx₂) ↔ ((fmIdxEquiv d k).symm idx₁ = (fmIdxEquiv d k).symm idx₂) :=
      (fmIdxEquiv d k).symm.injective.eq_iff.symm
    simp only [Matrix.add_apply, Matrix.smul_apply, fmQuadMat_apply, Matrix.one_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply, M_blk, B₁, K, heq]
    generalize (fmIdxEquiv d k).symm idx₁ = s₁; generalize (fmIdxEquiv d k).symm idx₂ = s₂
    rcases s₁ with b₁ | v₁ <;> rcases s₂ with b₂ | v₂ <;> simp [Matrix.fromBlocks, Matrix.one_apply]
  have hblk_R : M_blk * M_blk_inv = 1 := by
    simp [M_blk, M_blk_inv, Matrix.fromBlocks_multiply, hB₁_mul, Matrix.mul_nonsing_inv K hK_det,
      Matrix.fromBlocks_one]
  have hblk_L : M_blk_inv * M_blk = 1 := by
    simp [M_blk, M_blk_inv, Matrix.fromBlocks_multiply, hB₁_inv_mul,
      Matrix.nonsing_inv_mul K hK_det, Matrix.fromBlocks_one]
  let Minv := Matrix.reindex (fmIdxEquiv d k) (fmIdxEquiv d k) M_blk_inv
  have hR : (s • fmQuadMat a y k + μ • 1) * Minv = 1 := by
    rw [hM_eq]; dsimp only [Minv]; rw [Matrix.reindex_apply, Matrix.reindex_apply,
      Matrix.submatrix_mul_equiv M_blk M_blk_inv _ (fmIdxEquiv d k).symm _, hblk_R]
    ext idx₁ idx₂; simp [Matrix.one_apply, (fmIdxEquiv d k).symm.injective.eq_iff]
  have hL : Minv * (s • fmQuadMat a y k + μ • 1) = 1 := by
    rw [hM_eq]; dsimp only [Minv]; rw [Matrix.reindex_apply, Matrix.reindex_apply,
      Matrix.submatrix_mul_equiv M_blk_inv M_blk _ (fmIdxEquiv d k).symm _, hblk_L]
    ext idx₁ idx₂; simp [Matrix.one_apply, (fmIdxEquiv d k).symm.injective.eq_iff]
  have hu : IsUnit (s • fmQuadMat a y k + μ • 1) :=
    ⟨⟨s • fmQuadMat a y k + μ • 1, Minv, hR, hL⟩, rfl⟩
  have hinv_eq : (s • fmQuadMat a y k + μ • 1)⁻¹ = Minv := by
    have hdet : IsUnit (s • fmQuadMat a y k + μ • 1).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hu
    calc (s • fmQuadMat a y k + μ • 1)⁻¹
        = (s • fmQuadMat a y k + μ • 1)⁻¹ * ((s • fmQuadMat a y k + μ • 1) * Minv) := by
          rw [hR, mul_one]
      _ = ((s • fmQuadMat a y k + μ • 1)⁻¹ * (s • fmQuadMat a y k + μ • 1)) * Minv :=
          (Matrix.mul_assoc _ _ _).symm
      _ = Minv := by rw [Matrix.nonsing_inv_mul _ hdet, one_mul]
  refine ⟨hu, ?_⟩; rw [hinv_eq]
  have hz : z = (fmParamEquiv d k).symm pz := by simp [pz]
  have hcoord (t : (Fin 1 ⊕ Fin d) ⊕ (Fin d × Fin k)) :
      (Minv.toEuclideanLin z).ofLp (fmIdxEquiv d k t) =
        match t with
        | Sum.inl (Sum.inl _) => μ⁻¹ * pz.1
        | Sum.inl (Sum.inr i) => μ⁻¹ * pz.2.1.ofLp i
        | Sum.inr ir => (K⁻¹ *ᵥ pz.2.2.vec) ir := by
    rw [hz]; simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [← (fmIdxEquiv d k).sum_comp]; dsimp only [Minv]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      ofLp_fmParamEquiv_symm_comp, M_blk_inv, B₁_inv]
    rcases t with (u | i) | ir
    · rw [Fintype.sum_sum_type]; simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
      rw [Fintype.sum_sum_type]; simp [Matrix.one_apply, Fin.eq_zero u]
    · rw [Fintype.sum_sum_type]; simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
      rw [Fintype.sum_sum_type]; simp [Matrix.one_apply]
    · rw [Fintype.sum_sum_type]; simp
  ext
  · exact hcoord (Sum.inl (Sum.inl 0))
  · rename_i i; exact hcoord (Sum.inl (Sum.inr i))
  · rename_i r i; exact hcoord (Sum.inr (i, r))

end FMParamAndQuadForm

/-! ### Spectral analysis, Lemma 10 counterexample, and repaired step-size bounds -/

section FMSpectralBounds

private lemma exists_eigenvalue_eq_of_mulVec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {v : Fin n → ℝ} (hv : v ≠ 0) {μ : ℝ} (hAv : A *ᵥ v = μ • v) :
    ∃ i : Fin n, hA.eigenvalues i = μ := by
  let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  have hw_ne : w ≠ 0 := fun h0 ↦ hv (by simpa [w] using congrArg WithLp.ofLp h0)
  have hex : ∃ i : Fin n, ⟪hA.eigenvectorBasis i, w⟫ ≠ 0 := by
    by_contra! hall; have hnorm := hA.eigenvectorBasis.sum_sq_inner_right w
    have h0 : ∑ i : Fin n, ⟪hA.eigenvectorBasis i, w⟫ ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hall i]; norm_num
    exact hw_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp (hnorm.symm.trans h0)))
  obtain ⟨i, hi⟩ := hex; refine ⟨i, ?_⟩
  let b := hA.eigenvectorBasis i
  have hAw : A.toEuclideanLin w = μ • w := by ext j; exact congrFun hAv j
  have hAb : A.toEuclideanLin b = hA.eigenvalues i • b := by
    ext j; exact congrFun (hA.mulVec_eigenvectorBasis i) j
  have hadj : ⟪b, A.toEuclideanLin w⟫ = ⟪A.toEuclideanLin b, w⟫ := by
    have h1 := congrArg (fun L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) ↦
      ⟪b, L w⟫) (Matrix.toEuclideanLin_conjTranspose_eq_adjoint A)
    simp only [hA.eq] at h1; exact h1.trans (LinearMap.adjoint_inner_right A.toEuclideanLin b w)
  rw [hAw, hAb, real_inner_smul_right, real_inner_smul_left] at hadj
  exact mul_right_cancel₀ hi hadj.symm

/-- Eigenvector identity `fmTildeMat a y *ᵥ ![8, 7, 7] = (-833 * y) • ![8, 7, 7]` for
`a = (28, 17, 17)`. -/
theorem fmTildeMat_counterexample_mulVec (y : ℝ) :
    let a : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![28, 17, 17]
    let v : Fin 3 → ℝ := ![8, 7, 7]
    fmTildeMat a y *ᵥ v = (-833 * y) • v := by
  intro a v; ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, fmTildeMat_apply, a, v] <;> ring

/-- Counterexample showing that `max(‖a‖_∞^2, ‖a‖_2^2 - ‖a‖_∞^2)` does not upper-bound
the spectral radius of `fmTildeMat a y`: for `a = (28, 17, 17)` and `y = -1`,
`max(‖a‖_∞^2, ‖a‖_2^2 - ‖a‖_∞^2) = 784`, whereas `fmTildeMat a (-1)` has eigenvalue
`833 > 784`. -/
theorem exists_fmTildeMat_eigenvalue_gt_literal_bound :
    let a : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![28, 17, 17]
    let linfSq := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 3 ↦ a i ^ 2)
    linfSq = 784 ∧ ‖a‖ ^ 2 = 1362 ∧ max linfSq (‖a‖ ^ 2 - linfSq) = 784 ∧
      ∃ i : Fin 3, (isHermitian_fmTildeMat a (-1)).eigenvalues i = 833 ∧
        |(isHermitian_fmTildeMat a (-1)).eigenvalues i| > 784 := by
  intro a linfSq
  have hlinf : linfSq = 784 := le_antisymm
    (by rw [Finset.sup'_le_iff]; intro i _; fin_cases i <;> simp [a] <;> norm_num)
    (le_trans (by simp [a]; norm_num)
      (Finset.le_sup' (fun i : Fin 3 ↦ a i ^ 2) (Finset.mem_univ 0)))
  have hnorm : ‖a‖ ^ 2 = 1362 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [Fin.sum_univ_three, a]; norm_num
  have hmax : max linfSq (‖a‖ ^ 2 - linfSq) = 784 := by rw [hlinf, hnorm]; norm_num
  have hv_ne : (![8, 7, 7] : Fin 3 → ℝ) ≠ 0 := fun h0 ↦ by
    have h1 := congrFun h0 0; norm_num at h1
  have hmv : fmTildeMat a (-1) *ᵥ ![8, 7, 7] = (833 : ℝ) • ![8, 7, 7] := by
    simpa using fmTildeMat_counterexample_mulVec (-1)
  obtain ⟨i, hi⟩ := exists_eigenvalue_eq_of_mulVec (isHermitian_fmTildeMat a (-1)) hv_ne hmv
  exact ⟨hlinf, hnorm, hmax, i, hi, by rw [hi]; norm_num⟩

/-- Repaired spectral radius upper bound `max_i max(a_i^2, ‖a‖_2^2 - a_i^2)` for `fmTildeMat a y`
and `fmQuadMat a y k` (zero when `d = 0`). -/
def fmSpectralBound {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.fold max 0 (fun i : Fin d ↦ max (a i ^ 2) (‖a‖ ^ 2 - a i ^ 2))

/-- Unapplied defining formula for `fmSpectralBound`. -/
theorem fmSpectralBound_def {d : ℕ} : fmSpectralBound = fun a : EuclideanSpace ℝ (Fin d) ↦
    Finset.univ.fold max 0 (fun i : Fin d ↦ max (a i ^ 2) (‖a‖ ^ 2 - a i ^ 2)) := (rfl)

/-- Pointwise evaluation formula for `fmSpectralBound`. -/
@[simp] theorem fmSpectralBound_apply {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) :
    fmSpectralBound a =
      Finset.univ.fold max 0 (fun i : Fin d ↦ max (a i ^ 2) (‖a‖ ^ 2 - a i ^ 2)) := (rfl)

/-- `fmSpectralBound a` is always nonnegative. -/
theorem fmSpectralBound_nonneg {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) :
    0 ≤ fmSpectralBound a := by
  rw [fmSpectralBound_apply, Finset.le_fold_max]; exact Or.inl le_rfl

/-- Every coordinate square `a i ^ 2` is bounded above by `fmSpectralBound a`. -/
theorem sq_le_fmSpectralBound {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    a i ^ 2 ≤ fmSpectralBound a := by
  rw [fmSpectralBound_apply, Finset.le_fold_max]
  exact Or.inr ⟨i, Finset.mem_univ i, le_max_left _ _⟩

/-- Every complementary norm square `‖a‖ ^ 2 - a i ^ 2` is bounded above by `fmSpectralBound a`. -/
theorem norm_sq_sub_sq_le_fmSpectralBound {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ‖a‖ ^ 2 - a i ^ 2 ≤ fmSpectralBound a := by
  rw [fmSpectralBound_apply, Finset.le_fold_max]
  exact Or.inr ⟨i, Finset.mem_univ i, le_max_right _ _⟩

/-- For `d ≥ 1`, `fmSpectralBound a` equals `max (max_i a_i^2) (‖a‖_2^2 - min_i a_i^2)`. -/
theorem fmSpectralBound_eq_max_sup_sub_inf {d : ℕ} (hne : (Finset.univ : Finset (Fin d)).Nonempty)
    (a : EuclideanSpace ℝ (Fin d)) :
    fmSpectralBound a = max (Finset.univ.sup' hne (fun i : Fin d ↦ a i ^ 2))
      (‖a‖ ^ 2 - Finset.univ.inf' hne (fun i : Fin d ↦ a i ^ 2)) := by
  refine le_antisymm ?_ (max_le ?_ ?_)
  · rw [fmSpectralBound_apply, Finset.fold_max_le]
    refine ⟨?_, fun i _ ↦ max_le_max
      (Finset.le_sup' (fun j : Fin d ↦ a j ^ 2) (Finset.mem_univ i))
      (sub_le_sub_left (Finset.inf'_le (fun j : Fin d ↦ a j ^ 2) (Finset.mem_univ i)) _)⟩
    obtain ⟨i₀, hi₀⟩ := hne
    exact (sq_nonneg (a i₀)).trans
      ((Finset.le_sup' (fun j : Fin d ↦ a j ^ 2) hi₀).trans (le_max_left _ _))
  · rw [Finset.sup'_le_iff]; intro i _; exact sq_le_fmSpectralBound a i
  · obtain ⟨iMin, _, hiMin⟩ := Finset.exists_mem_eq_inf' hne (fun j : Fin d ↦ a j ^ 2)
    rw [hiMin]; exact norm_sq_sub_sq_le_fmSpectralBound a iMin

private lemma abs_eigenvalues_le_of_rayleigh {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {B : ℝ}
    (hray : ∀ u : EuclideanSpace ℝ (Fin n), |⟪u, A.toEuclideanLin u⟫| ≤ B * ‖u‖ ^ 2)
    (i : Fin n) : |hA.eigenvalues i| ≤ B := by
  let u := hA.eigenvectorBasis i
  have hu_norm : ‖u‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
  have hAu : A.toEuclideanLin u = hA.eigenvalues i • u := by
    ext j; exact congrFun (hA.mulVec_eigenvectorBasis i) j
  have heq : ⟪u, A.toEuclideanLin u⟫ = hA.eigenvalues i := by
    rw [hAu, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm]; ring
  simpa [heq, hu_norm] using hray u

private lemma abs_inner_fmQuadMat_le_of_tilde_bound {d k : ℕ}
    {a : EuclideanSpace ℝ (Fin d)} {y B : ℝ} (hB : 0 ≤ B)
    (hray : ∀ u : EuclideanSpace ℝ (Fin d),
      |⟪u, (fmTildeMat a y).toEuclideanLin u⟫| ≤ B * ‖u‖ ^ 2)
    (x : EuclideanSpace ℝ (Fin (1 + d + d * k))) :
    |⟪x, (fmQuadMat a y k).toEuclideanLin x⟫| ≤ B * ‖x‖ ^ 2 := by
  set p := fmParamEquiv d k x
  rw [inner_fmQuadMat_self, norm_sq_eq_of_fmParamEquiv]
  calc |∑ r : Fin k, ⟪WithLp.toLp 2 (fun i ↦ p.2.2 r i),
          (fmTildeMat a y).toEuclideanLin (WithLp.toLp 2 (fun i ↦ p.2.2 r i))⟫|
      ≤ ∑ r : Fin k, |⟪WithLp.toLp 2 (fun i ↦ p.2.2 r i),
          (fmTildeMat a y).toEuclideanLin (WithLp.toLp 2 (fun i ↦ p.2.2 r i))⟫| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r : Fin k, B * ‖(WithLp.toLp 2 (fun i ↦ p.2.2 r i) : EuclideanSpace ℝ (Fin d))‖ ^ 2 :=
        Finset.sum_le_sum fun r _ ↦ hray _
    _ = B * ∑ i : Fin d, ∑ r : Fin k, (p.2.2 r i) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
        exact Finset.sum_congr rfl fun r _ ↦ by simp [PiLp.norm_sq_eq_of_L2]
    _ ≤ B * (p.1 ^ 2 + ‖p.2.1‖ ^ 2 + ∑ i : Fin d, ∑ r : Fin k, (p.2.2 r i) ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith [sq_nonneg p.1, sq_nonneg ‖p.2.1‖]) hB

private lemma abs_inner_fmTildeMat_le_fmSpectralBound {d : ℕ}
    (a u : EuclideanSpace ℝ (Fin d)) {y : ℝ} (hy : y = -1 ∨ y = 1) :
    |⟪u, (fmTildeMat a y).toEuclideanLin u⟫| ≤ fmSpectralBound a * ‖u‖ ^ 2 := by
  have hy_abs : |-y| = 1 := by rcases hy with rfl | rfl <;> norm_num
  rw [inner_fmTildeMat_self, abs_mul, hy_abs, one_mul]
  have hu_sum : (∑ j : Fin d, u j ^ 2) = ‖u‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]; simp
  have hcs : ⟪a, u⟫ ^ 2 ≤ ‖a‖ ^ 2 * ‖u‖ ^ 2 := by
    nlinarith [mul_self_le_mul_self (abs_nonneg _) (abs_real_inner_le_norm a u), sq_abs ⟪a, u⟫]
  have hlow : -(fmSpectralBound a * ‖u‖ ^ 2) ≤ ⟪a, u⟫ ^ 2 - ∑ j : Fin d, a j ^ 2 * u j ^ 2 := by
    have hle : (∑ j : Fin d, a j ^ 2 * u j ^ 2) ≤ fmSpectralBound a * ‖u‖ ^ 2 := by
      rw [← hu_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (sq_le_fmSpectralBound a j) (sq_nonneg _)
    nlinarith [sq_nonneg ⟪a, u⟫]
  have hhigh : ⟪a, u⟫ ^ 2 - ∑ j : Fin d, a j ^ 2 * u j ^ 2 ≤ fmSpectralBound a * ‖u‖ ^ 2 := by
    have hle : ‖a‖ ^ 2 * ‖u‖ ^ 2 - (∑ j : Fin d, a j ^ 2 * u j ^ 2) ≤
        fmSpectralBound a * ‖u‖ ^ 2 := by
      rw [← hu_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_; rw [← sub_mul]
      exact mul_le_mul_of_nonneg_right (norm_sq_sub_sq_le_fmSpectralBound a j) (sq_nonneg _)
    linarith
  exact abs_le.mpr ⟨hlow, hhigh⟩

/-- Repaired eigenvalue bound for `fmTildeMat a y`: for `y ∈ {-1, 1}`, every eigenvalue satisfies
`|λ_i| ≤ fmSpectralBound a`. -/
theorem abs_eigenvalues_fmTildeMat_le_fmSpectralBound {d : ℕ}
    (a : EuclideanSpace ℝ (Fin d)) {y : ℝ} (hy : y = -1 ∨ y = 1) (i : Fin d) :
    |(isHermitian_fmTildeMat a y).eigenvalues i| ≤ fmSpectralBound a :=
  abs_eigenvalues_le_of_rayleigh (isHermitian_fmTildeMat a y)
    (fun u ↦ abs_inner_fmTildeMat_le_fmSpectralBound a u hy) i

/-- Every eigenvalue of `fmQuadMat a y k` satisfies `|λ| ≤ fmSpectralBound a` for `y ∈ {-1, 1}`. -/
theorem abs_eigenvalues_fmQuadMat_le_fmSpectralBound {d k : ℕ}
    (a : EuclideanSpace ℝ (Fin d)) {y : ℝ} (hy : y = -1 ∨ y = 1)
    (idx : Fin (1 + d + d * k)) :
    |(isHermitian_fmQuadMat a y k).eigenvalues idx| ≤ fmSpectralBound a :=
  abs_eigenvalues_le_of_rayleigh (isHermitian_fmQuadMat a y k)
    (abs_inner_fmQuadMat_le_of_tilde_bound (fmSpectralBound_nonneg a)
      (fun u ↦ abs_inner_fmTildeMat_le_fmSpectralBound a u hy)) idx

private lemma dotProduct_smul_fmQuadMat_add_smul_one {d k : ℕ}
    (a : EuclideanSpace ℝ (Fin d)) (y μ s : ℝ) (v : Fin (1 + d + d * k) → ℝ) :
    let e := fmIdxEquiv d k
    let u₁ : Fin 1 ⊕ Fin d → ℝ := fun b ↦ v (e (Sum.inl b))
    let u₂ : Fin d × Fin k → ℝ := fun ir ↦ v (e (Sum.inr ir))
    star v ⬝ᵥ ((s • fmQuadMat a y k + μ • 1) *ᵥ v) =
      μ * (∑ b : Fin 1 ⊕ Fin d, u₁ b ^ 2) +
        star u₂ ⬝ᵥ (((s • fmTildeMat a y + μ • 1) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℝ)) *ᵥ u₂) := by
  intro e u₁ u₂
  have hK_eq : s • (fmTildeMat a y ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℝ)) + μ • 1 =
      (s • fmTildeMat a y + μ • 1) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℝ) := by
    ext ⟨i, r⟩ ⟨j, r'⟩
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Prod.mk.injEq, smul_eq_mul]
    by_cases hij : i = j <;> by_cases hrr : r = r' <;> simp [hij, hrr]
  rw [← hK_eq]; simp only [dotProduct, Matrix.mulVec, star_trivial]; rw [← e.sum_comp]
  have hinner (t : (Fin 1 ⊕ Fin d) ⊕ (Fin d × Fin k)) :
      (∑ j : Fin (1 + d + d * k), (s • fmQuadMat a y k + μ • 1) (e t) j * v j) =
        match t with
        | Sum.inl b => μ * u₁ b
        | Sum.inr ir =>
            ((s • (fmTildeMat a y ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℝ)) + μ • 1) *ᵥ u₂) ir := by
    rw [← e.sum_comp]; rcases t with b | ir
    · rw [Fintype.sum_sum_type]
      have hl : (∑ b' : Fin 1 ⊕ Fin d,
          (s • fmQuadMat a y k + μ • 1) (e (Sum.inl b)) (e (Sum.inl b')) * u₁ b') = μ * u₁ b := by
        rw [Finset.sum_eq_single b]
        · dsimp only [e]; simp [fmQuadMat_apply]
        · intro b' _ hb'
          have hne : e (Sum.inl b) ≠ e (Sum.inl b') :=
            e.injective.ne (Sum.inl_injective.ne hb'.symm)
          dsimp only [e] at hne ⊢; simp [fmQuadMat_apply, hne]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      have hr : (∑ ir : Fin d × Fin k,
          (s • fmQuadMat a y k + μ • 1) (e (Sum.inl b)) (e (Sum.inr ir)) * u₂ ir) = 0 :=
        Finset.sum_eq_zero fun ir _ ↦ by
          have hne : e (Sum.inl b) ≠ e (Sum.inr ir) := e.injective.ne Sum.inl_ne_inr
          dsimp only [e] at hne ⊢; simp [fmQuadMat_apply, hne]
      dsimp only [u₁, u₂] at hl hr ⊢; linarith
    · rw [Fintype.sum_sum_type]
      have hl : (∑ b : Fin 1 ⊕ Fin d,
          (s • fmQuadMat a y k + μ • 1) (e (Sum.inr ir)) (e (Sum.inl b)) * u₁ b) = 0 :=
        Finset.sum_eq_zero fun b _ ↦ by
          have hne : e (Sum.inr ir) ≠ e (Sum.inl b) := e.injective.ne Sum.inr_ne_inl
          dsimp only [e] at hne ⊢; simp [fmQuadMat_apply, hne]
      have hr : (∑ jr : Fin d × Fin k,
          (s • fmQuadMat a y k + μ • 1) (e (Sum.inr ir)) (e (Sum.inr jr)) * u₂ jr) =
            ((s • (fmTildeMat a y ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℝ)) + μ • 1) *ᵥ u₂) ir := by
        simp only [Matrix.mulVec, dotProduct]; refine Finset.sum_congr rfl fun jr _ ↦ ?_
        have heq : (e (Sum.inr ir) = e (Sum.inr jr)) ↔ (ir = jr) := by simp [e.injective.eq_iff]
        dsimp only [e] at heq ⊢
        simp only [Matrix.add_apply, Matrix.smul_apply, fmQuadMat_apply, Equiv.symm_apply_apply,
          Matrix.fromBlocks_apply₂₂, Matrix.one_apply, heq, smul_eq_mul]
      dsimp only [u₁, u₂] at hl hr ⊢; linarith
  simp_rw [hinner]; rw [Fintype.sum_sum_type, Finset.mul_sum]
  exact congrArg (· + _) (Finset.sum_congr rfl fun b _ ↦ by dsimp only [u₁]; ring)

/-- Positive definiteness of `s • fmTildeMat a y + η⁻¹ • 1` with `0 < η` implies positive
definiteness of `s • fmQuadMat a y k + η⁻¹ • 1`. -/
theorem posDef_smul_fmQuadMat_add_inv_one_of_posDef {d k : ℕ}
    {a : EuclideanSpace ℝ (Fin d)} {y η s : ℝ} (hη : 0 < η)
    (hM : (s • fmTildeMat a y + η⁻¹ • 1).PosDef) :
    (s • fmQuadMat a y k + η⁻¹ • 1).PosDef := by
  have hK_pd : ((s • fmTildeMat a y + η⁻¹ • 1) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℝ)).PosDef :=
    hM.kronecker Matrix.PosDef.one
  have hH : (s • fmQuadMat a y k + η⁻¹ • 1).IsHermitian := by
    have hT : (fmQuadMat a y k)ᵀ = fmQuadMat a y k := isSymm_fmQuadMat a y k
    simp [Matrix.IsHermitian, hT]
  rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨hH, fun v hv ↦ ?_⟩
  rw [dotProduct_smul_fmQuadMat_add_smul_one a y η⁻¹ s v]
  let e := fmIdxEquiv d k
  let u₁ : Fin 1 ⊕ Fin d → ℝ := fun b ↦ v (e (Sum.inl b))
  let u₂ : Fin d × Fin k → ℝ := fun ir ↦ v (e (Sum.inr ir))
  have hne_or : u₁ ≠ 0 ∨ u₂ ≠ 0 := by
    by_contra! hall; refine hv (funext fun idx ↦ ?_)
    obtain ⟨t, rfl⟩ := e.surjective idx
    rcases t with b | ir <;> [exact congrFun hall.1 b; exact congrFun hall.2 ir]
  rcases hne_or with hu₁ | hu₂
  · obtain ⟨b₀, hb₀⟩ := Function.ne_iff.mp hu₁
    exact add_pos_of_pos_of_nonneg
      (mul_pos (inv_pos.mpr hη) (Finset.sum_pos' (fun b _ ↦ sq_nonneg _)
        ⟨b₀, Finset.mem_univ b₀, sq_pos_of_ne_zero hb₀⟩))
      (hK_pd.posSemidef.dotProduct_mulVec_nonneg u₂)
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (inv_nonneg.mpr hη.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (hK_pd.dotProduct_mulVec_pos hu₂)

/-- When `0 < k`, `s • fmQuadMat a y k + η⁻¹ • 1` is positive definite iff `0 < η` and
`s • fmTildeMat a y + η⁻¹ • 1` is positive definite. -/
theorem posDef_smul_fmQuadMat_add_inv_one_iff {d k : ℕ} (hk : 0 < k)
    (a : EuclideanSpace ℝ (Fin d)) (y η s : ℝ) :
    (s • fmQuadMat a y k + η⁻¹ • 1).PosDef ↔
      0 < η ∧ (s • fmTildeMat a y + η⁻¹ • 1).PosDef := by
  refine ⟨fun hpd ↦ ?_, fun ⟨hη, hM⟩ ↦ posDef_smul_fmQuadMat_add_inv_one_of_posDef hη hM⟩
  have hη : 0 < η := by
    let v₀ : Fin (1 + d + d * k) → ℝ :=
      fun idx ↦ if idx = fmIdxEquiv d k (Sum.inl (Sum.inl 0)) then 1 else 0
    have hv₀ : v₀ ≠ 0 := fun h0 ↦ by
      have h1 := congrFun h0 (fmIdxEquiv d k (Sum.inl (Sum.inl 0))); simp [v₀] at h1
    have hp := hpd.dotProduct_mulVec_pos hv₀
    rw [dotProduct_smul_fmQuadMat_add_smul_one a y η⁻¹ s v₀] at hp
    have hu₂ : (fun ir : Fin d × Fin k ↦ v₀ (fmIdxEquiv d k (Sum.inr ir))) = 0 := by
      ext ir; simp [v₀, (fmIdxEquiv d k).injective.ne Sum.inr_ne_inl]
    have hu₁ : (∑ b : Fin 1 ⊕ Fin d, v₀ (fmIdxEquiv d k (Sum.inl b)) ^ 2) = 1 := by
      rw [Finset.sum_eq_single (Sum.inl 0)]
      · simp [v₀]
      · intro b _ hb; simp [v₀, (fmIdxEquiv d k).injective.ne (Sum.inl_injective.ne hb)]
      · intro h; exact absurd (Finset.mem_univ _) h
    dsimp only at hp; rw [hu₁, hu₂] at hp; simpa [inv_pos] using hp
  refine ⟨hη, ?_⟩
  have hH : (s • fmTildeMat a y + η⁻¹ • 1).IsHermitian := by
    have hT : (fmTildeMat a y)ᵀ = fmTildeMat a y := isSymm_fmTildeMat a y
    simp [Matrix.IsHermitian, hT]
  rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨hH, fun u hu ↦ ?_⟩
  let r₀ : Fin k := ⟨0, hk⟩
  let g : Fin k → ℝ := fun r ↦ if r = r₀ then 1 else 0
  let w : (Fin 1 ⊕ Fin d) ⊕ (Fin d × Fin k) → ℝ := Sum.elim 0 (fun ir ↦ u ir.1 * g ir.2)
  let v : Fin (1 + d + d * k) → ℝ := w ∘ (fmIdxEquiv d k).symm
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu
  have hv_ne : v ≠ 0 := fun h0 ↦ hi₀ (by
    have h1 := congrFun h0 (fmIdxEquiv d k (Sum.inr (i₀, r₀)))
    simpa [v, w, g] using h1)
  have hp := hpd.dotProduct_mulVec_pos hv_ne
  rw [dotProduct_smul_fmQuadMat_add_smul_one a y η⁻¹ s v] at hp
  have hu₁ (b : Fin 1 ⊕ Fin d) : v (fmIdxEquiv d k (Sum.inl b)) = 0 := by simp [v, w]
  have hu₂ : (fun ir : Fin d × Fin k ↦ v (fmIdxEquiv d k (Sum.inr ir))) =
      fun ir ↦ u ir.1 * g ir.2 := by ext ir; simp [v, w]
  dsimp only at hp; simp_rw [hu₁] at hp
  rw [hu₂, Matrix.kronecker_mulVec_mul, Matrix.one_mulVec] at hp
  have hdot : star (fun ir : Fin d × Fin k ↦ u ir.1 * g ir.2) ⬝ᵥ
      (fun ir : Fin d × Fin k ↦ ((s • fmTildeMat a y + η⁻¹ • 1) *ᵥ u) ir.1 * g ir.2) =
      star u ⬝ᵥ ((s • fmTildeMat a y + η⁻¹ • 1) *ᵥ u) := by
    simp only [dotProduct, star_trivial]; rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_eq_single r₀]
    · simp [g]
    · intro r _ hr; simp [g, hr]
    · intro h; exact absurd (Finset.mem_univ r₀) h
  rw [hdot] at hp; simpa using hp

/-- Repaired step-size theorem: if `0 < η`, `y ∈ {-1, 1}`, and `η * fmSpectralBound a < 1`, then
for every `s ∈ Set.Icc (-1 : ℝ) 1`, `s • fmTildeMat a y + η⁻¹ • 1` and
`s • fmQuadMat a y k + η⁻¹ • 1` are positive definite and `0 < 1 + η * y * s * a i ^ 2`. -/
theorem posDef_fmTildeMat_and_fmQuadMat_of_fmSpectralBound {d : ℕ} (k : ℕ)
    (a : EuclideanSpace ℝ (Fin d)) {y η s : ℝ} (hη : 0 < η) (hy : y = -1 ∨ y = 1)
    (hstep : η * fmSpectralBound a < 1) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    (s • fmTildeMat a y + η⁻¹ • 1).PosDef ∧
      (s • fmQuadMat a y k + η⁻¹ • 1).PosDef ∧
      (∀ i : Fin d, 0 < 1 + η * y * s * a i ^ 2) := by
  have hbound : ∀ i : Fin d, η * 1 * |(isHermitian_fmTildeMat a y).eigenvalues i| < 1 := fun i ↦ by
    rw [mul_one]
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (abs_eigenvalues_fmTildeMat_le_fmSpectralBound a hy i) hη.le) hstep
  have hpT : (s • fmTildeMat a y + η⁻¹ • 1).PosDef :=
    (posDef_and_strictConvexOn_of_mem_Icc (fun _ ↦ (0 : EReal))
      (isHermitian_fmTildeMat a y) 0 0 0 hη hbound hs).1
  have hdiag : ∀ i : Fin d, 0 < 1 + η * y * s * a i ^ 2 := fun i ↦ by
    have hy_abs : |y| = 1 := by rcases hy with rfl | rfl <;> norm_num
    have habs : |η * y * s * a i ^ 2| ≤ η * fmSpectralBound a := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hη, hy_abs, mul_one,
        abs_of_nonneg (sq_nonneg (a i))]
      exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hη.le (abs_le.mpr hs))
        (sq_nonneg _)).trans (mul_le_mul_of_nonneg_left (sq_le_fmSpectralBound a i) hη.le)
    linarith [neg_abs_le (η * y * s * a i ^ 2)]
  exact ⟨hpT, posDef_smul_fmQuadMat_add_inv_one_of_posDef hη hpT, hdiag⟩

/-- Support finset `{i : Fin d | a i ≠ 0}` of active features in `a`. -/
def fmSupport {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) : Finset (Fin d) :=
  Finset.univ.filter (fun i : Fin d ↦ a i ≠ 0)

/-- Unapplied defining formula for `fmSupport`. -/
theorem fmSupport_def {d : ℕ} : fmSupport = fun a : EuclideanSpace ℝ (Fin d) ↦
    Finset.univ.filter (fun i : Fin d ↦ a i ≠ 0) := (rfl)

/-- Membership in `fmSupport a` holds iff `a i ≠ 0`. -/
@[simp] theorem mem_fmSupport_iff {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    i ∈ fmSupport a ↔ a i ≠ 0 := by simp [fmSupport]

/-- Cardinality of `fmSupport a` equals canonical `EuclideanSpace.l0Norm a`. -/
theorem fmSupport_card_eq_l0Norm {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) :
    (fmSupport a).card = EuclideanSpace.l0Norm a := by
  classical
  rw [EuclideanSpace.l0Norm_def, fmSupport_def]

/-- When at most one feature of `a` is nonzero (`EuclideanSpace.l0Norm a ≤ 1`),
`fmTildeMat a y = 0`. -/
theorem fmTildeMat_eq_zero_of_l0Norm_le_one {d : ℕ} {a : EuclideanSpace ℝ (Fin d)}
    (hnnz : EuclideanSpace.l0Norm a ≤ 1) (y : ℝ) : fmTildeMat a y = 0 := by
  ext i j; rw [fmTildeMat_apply, Matrix.zero_apply]; split_ifs with hij
  · rfl
  · by_cases hai : a i = 0
    · simp [hai]
    · have haj : a j = 0 := by
        by_contra haj
        have hsub : ({i, j} : Finset (Fin d)) ⊆ fmSupport a := fun x hx ↦ by
          rw [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp [hai, haj]
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_pair hij, fmSupport_card_eq_l0Norm] at hcard; omega
      simp [haj]

private lemma abs_inner_fmTildeMat_le_of_zero_or_one {d : ℕ}
    {a : EuclideanSpace ℝ (Fin d)} (ha : ∀ i : Fin d, a i = 0 ∨ a i = 1)
    (u : EuclideanSpace ℝ (Fin d)) {y : ℝ} (hy : y = -1 ∨ y = 1) :
    |⟪u, (fmTildeMat a y).toEuclideanLin u⟫| ≤
      max 1 ((EuclideanSpace.l0Norm a : ℝ) - 1) * ‖u‖ ^ 2 := by
  have hy_abs : |-y| = 1 := by rcases hy with rfl | rfl <;> norm_num
  rw [inner_fmTildeMat_self, abs_mul, hy_abs, one_mul]
  let S := fmSupport a
  have ha_one : ∀ i ∈ S, a i = 1 := fun i hi ↦ (ha i).resolve_left ((mem_fmSupport_iff a i).mp hi)
  have hinner : ⟪a, u⟫ = ∑ i ∈ S, u i := by
    rw [PiLp.inner_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ a i ≠ 0)]
    simp only [RCLike.inner_apply, conj_trivial]
    have hz : (∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ ¬ a i ≠ 0), u i * a i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi; simp [hi]
    rw [hz, add_zero]; exact Finset.sum_congr rfl fun i hi ↦ by simp [ha_one i hi]
  have hsq_sum : (∑ i : Fin d, a i ^ 2 * u i ^ 2) = ∑ i ∈ S, u i ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ a i ≠ 0)]
    have hz : (∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ ¬ a i ≠ 0), a i ^ 2 * u i ^ 2) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi; simp [hi]
    rw [hz, add_zero]; exact Finset.sum_congr rfl fun i hi ↦ by simp [ha_one i hi]
  have hS_le_norm : (∑ i ∈ S, u i ^ 2) ≤ ‖u‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact (Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg (u i)).trans_eq (by simp)
  have hcs_S : (∑ i ∈ S, u i) ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, u i ^ 2 := by
    have hnonneg : 0 ≤ ∑ i ∈ S, ∑ j ∈ S, (u i - u j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexp : (∑ i ∈ S, ∑ j ∈ S, (u i - u j) ^ 2) =
        2 * (S.card : ℝ) * (∑ i ∈ S, u i ^ 2) - 2 * (∑ i ∈ S, u i) ^ 2 := by
      have h1 (i : Fin d) : (∑ j ∈ S, (u i - u j) ^ 2) =
          (S.card : ℝ) * u i ^ 2 - 2 * (u i * ∑ j ∈ S, u j) + ∑ j ∈ S, u j ^ 2 := by
        simp_rw [show ∀ j : Fin d, (u i - u j) ^ 2 = u i ^ 2 - 2 * (u i * u j) + u j ^ 2
          from fun _ ↦ by ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        simp
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, ← sq]; ring
    linarith
  rw [hinner, hsq_sum]
  have hM1 : (1 : ℝ) ≤ max 1 ((EuclideanSpace.l0Norm a : ℝ) - 1) := le_max_left _ _
  have hlow : -(max 1 ((EuclideanSpace.l0Norm a : ℝ) - 1) * ‖u‖ ^ 2) ≤
      (∑ i ∈ S, u i) ^ 2 - ∑ i ∈ S, u i ^ 2 := by
    nlinarith [hS_le_norm.trans (le_mul_of_one_le_left (sq_nonneg _) hM1),
      sq_nonneg (∑ i ∈ S, u i)]
  have hhigh : (∑ i ∈ S, u i) ^ 2 - ∑ i ∈ S, u i ^ 2 ≤
      max 1 ((EuclideanSpace.l0Norm a : ℝ) - 1) * ‖u‖ ^ 2 := by
    have hSc : S.card = EuclideanSpace.l0Norm a := fmSupport_card_eq_l0Norm a
    have hle1 : (∑ i ∈ S, u i) ^ 2 - ∑ i ∈ S, u i ^ 2 ≤
        ((EuclideanSpace.l0Norm a : ℝ) - 1) * ∑ i ∈ S, u i ^ 2 := by
      rw [← hSc]; linarith
    have hSn : 0 ≤ ∑ i ∈ S, u i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith [(mul_le_mul_of_nonneg_right (le_max_right 1 _) hSn).trans
      (mul_le_mul_of_nonneg_left hS_le_norm (zero_le_one.trans hM1))]
  exact abs_le.mpr ⟨hlow, hhigh⟩

/-- Exact eigenvalue bound for `{0, 1}` feature-indicator inputs: every eigenvalue of
`fmTildeMat a y` (`y ∈ {-1, 1}`) satisfies `|λ_i| ≤ max 1 (EuclideanSpace.l0Norm a - 1)`. -/
theorem abs_eigenvalues_fmTildeMat_le_of_zero_or_one {d : ℕ}
    {a : EuclideanSpace ℝ (Fin d)} (ha : ∀ i : Fin d, a i = 0 ∨ a i = 1)
    {y : ℝ} (hy : y = -1 ∨ y = 1) (i : Fin d) :
    |(isHermitian_fmTildeMat a y).eigenvalues i| ≤
      max 1 ((EuclideanSpace.l0Norm a : ℝ) - 1) :=
  abs_eigenvalues_le_of_rayleigh (isHermitian_fmTildeMat a y)
    (fun u ↦ abs_inner_fmTildeMat_le_of_zero_or_one ha u hy) i

/-- Every eigenvalue of `fmQuadMat a y k` for `{0, 1}` feature-indicator inputs (`y ∈ {-1, 1}`)
satisfies `|λ| ≤ max 1 (EuclideanSpace.l0Norm a - 1)`. -/
theorem abs_eigenvalues_fmQuadMat_le_of_zero_or_one {d k : ℕ}
    {a : EuclideanSpace ℝ (Fin d)} (ha : ∀ i : Fin d, a i = 0 ∨ a i = 1)
    {y : ℝ} (hy : y = -1 ∨ y = 1) (idx : Fin (1 + d + d * k)) :
    |(isHermitian_fmQuadMat a y k).eigenvalues idx| ≤
      max 1 ((EuclideanSpace.l0Norm a : ℝ) - 1) :=
  abs_eigenvalues_le_of_rayleigh (isHermitian_fmQuadMat a y k)
    (abs_inner_fmQuadMat_le_of_tilde_bound (zero_le_one.trans (le_max_left 1 _))
      (fun u ↦ abs_inner_fmTildeMat_le_of_zero_or_one ha u hy)) idx

/-- Feature-indicator step-size theorem: if `∀ i, a i = 0 ∨ a i = 1`, `y ∈ {-1, 1}`, `0 < η`, and
`η * max 1 (EuclideanSpace.l0Norm a - 1) < 1`, then for every `s ∈ Set.Icc (-1 : ℝ) 1`, both
`s • fmTildeMat a y + η⁻¹ • 1` and `s • fmQuadMat a y k + η⁻¹ • 1` are positive definite and
`0 < 1 + η * y * s * a i ^ 2` holds for all `i`. -/
theorem posDef_fmTildeMat_and_fmQuadMat_of_zero_or_one {d : ℕ} (k : ℕ)
    {a : EuclideanSpace ℝ (Fin d)} (ha : ∀ i : Fin d, a i = 0 ∨ a i = 1)
    {y η s : ℝ} (hη : 0 < η) (hy : y = -1 ∨ y = 1)
    (hstep : η * max 1 ((EuclideanSpace.l0Norm a : ℝ) - 1) < 1) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    (s • fmTildeMat a y + η⁻¹ • 1).PosDef ∧
      (s • fmQuadMat a y k + η⁻¹ • 1).PosDef ∧
      (∀ i : Fin d, 0 < 1 + η * y * s * a i ^ 2) := by
  have hbound : ∀ i : Fin d, η * 1 * |(isHermitian_fmTildeMat a y).eigenvalues i| < 1 := fun i ↦ by
    rw [mul_one]
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (abs_eigenvalues_fmTildeMat_le_of_zero_or_one ha hy i) hη.le) hstep
  have hpT : (s • fmTildeMat a y + η⁻¹ • 1).PosDef :=
    (posDef_and_strictConvexOn_of_mem_Icc (fun _ ↦ (0 : EReal))
      (isHermitian_fmTildeMat a y) 0 0 0 hη hbound hs).1
  have hη_lt_one : η < 1 :=
    lt_of_le_of_lt (le_mul_of_one_le_right hη.le (le_max_left 1 _)) hstep
  have hdiag : ∀ i : Fin d, 0 < 1 + η * y * s * a i ^ 2 := fun i ↦ by
    have hy_abs : |y| = 1 := by rcases hy with rfl | rfl <;> norm_num
    have ha_sq : a i ^ 2 ≤ 1 := by rcases ha i with h0 | h1 <;> [rw [h0]; rw [h1]] <;> norm_num
    have habs : |η * y * s * a i ^ 2| ≤ η := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hη, hy_abs, mul_one,
        abs_of_nonneg (sq_nonneg (a i))]
      exact (mul_le_of_le_one_right (mul_nonneg hη.le (abs_nonneg s)) ha_sq).trans
        (mul_le_of_le_one_right hη.le (abs_le.mpr hs))
    linarith [neg_abs_le (η * y * s * a i ^ 2)]
  exact ⟨hpT, posDef_smul_fmQuadMat_add_inv_one_of_posDef hη hpT, hdiag⟩

/-- Specialization of `posDef_fmTildeMat_and_fmQuadMat_of_zero_or_one` when
`2 ≤ EuclideanSpace.l0Norm a` and `η < 1 / (EuclideanSpace.l0Norm a - 1)` on
`s ∈ Set.Icc (0 : ℝ) 1`. -/
theorem posDef_fmTildeMat_and_fmQuadMat_of_two_le_l0Norm {d : ℕ} (k : ℕ)
    {a : EuclideanSpace ℝ (Fin d)} (ha : ∀ i : Fin d, a i = 0 ∨ a i = 1)
    (h2 : 2 ≤ EuclideanSpace.l0Norm a) {y η s : ℝ} (hη : 0 < η) (hy : y = -1 ∨ y = 1)
    (hstep : η < 1 / ((EuclideanSpace.l0Norm a : ℝ) - 1)) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (s • fmTildeMat a y + η⁻¹ • 1).PosDef ∧
      (s • fmQuadMat a y k + η⁻¹ • 1).PosDef ∧
      (∀ i : Fin d, 0 < 1 + η * y * s * a i ^ 2) := by
  have hge1 : (1 : ℝ) ≤ (EuclideanSpace.l0Norm a : ℝ) - 1 := by
    have h2r : (2 : ℝ) ≤ EuclideanSpace.l0Norm a := Nat.ofNat_le_cast.mpr h2; linarith
  have hstep' : η * max 1 ((EuclideanSpace.l0Norm a : ℝ) - 1) < 1 := by
    rw [max_eq_right hge1]; exact (lt_div_iff₀ (by linarith)).mp hstep
  exact posDef_fmTildeMat_and_fmQuadMat_of_zero_or_one k ha hη hy hstep' ⟨by linarith [hs.1], hs.2⟩

end FMSpectralBounds

end Papers.arxiv_2205_01457

end
