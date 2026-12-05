module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilias Panagiotopoulos, Jens Starke, Jan
   Sieber, Wolfram Just, "Continuation with Non-invasive Control Schemes: Revealing Unstable
   States in a Pedestrian Evacuation Scenario", arXiv:2203.02484,
   https://arxiv.org/abs/2203.02484, DOI: https://doi.org/10.1137/22m1482032. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
public import PaperLib.Optimization.Control.Controllability.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2203_02484.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Inherent Non-invasiveness and Controllability of Non-invasive Control Schemes

This module establishes the inherent non-invasiveness properties, linear controllability
characterizations, Hassouneh et al. washout-filter subsumption, matrix-pair regularity criteria,
and nonlinear linearization bridges for the three feedback control schemes analyzed in
`arXiv:2203.02484`, all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2203_02484.washoutClosedLoopField_eq_zero_iff`,
  `Papers.arxiv_2203_02484.eq_zero_of_washoutClosedLoopField_eq_zero`,
  `Papers.arxiv_2203_02484.paramControlClosedLoopField_eq_zero_iff`,
  `Papers.arxiv_2203_02484.eq_zero_of_paramControlClosedLoopField_eq_zero`,
  `Papers.arxiv_2203_02484.zieClosedLoopField_eq_zero_iff`,
  `Papers.arxiv_2203_02484.eq_zero_of_zieClosedLoopField_eq_zero`:
  inherent non-invasiveness of washout, parameter-control, and zero-in-equilibrium (ZIE) feedback.
- `Papers.arxiv_2203_02484.washoutA_pow_succ`,
  `Papers.arxiv_2203_02484.washoutA_pow_succ_mul_washoutB`,
  `Papers.arxiv_2203_02484.washoutA_pow_mul_washoutB`,
  `Papers.arxiv_2203_02484.mem_reachableSubmodule_washout_iff`,
  `Papers.arxiv_2203_02484.isControllable_washout_iff`,
  `Papers.arxiv_2203_02484.controllabilityRank_washout_eq_card_iff`:
  Kalman controllability characterization for washout filters.
- `Papers.arxiv_2203_02484.hassounehBlockEquiv`,
  `Papers.arxiv_2203_02484.hassounehStack`,
  `Papers.arxiv_2203_02484.hassounehExtB`,
  `Papers.arxiv_2203_02484.exists_rowCompletion_det_ne_zero`,
  `Papers.arxiv_2203_02484.hassouneh_feedback_identity`,
  `Papers.arxiv_2203_02484.hassouneh_embedding_eq_washout`,
  `Papers.arxiv_2203_02484.hassouneh_positive_kwo_counterexample`:
  row-completion embedding of Hassouneh et al.'s washout filter into the augmented washout scheme,
  together with the explicit sign-error counterexample.
- `Papers.arxiv_2203_02484.paramControlA_pow_mulVec_paramControlBVec`,
  `Papers.arxiv_2203_02484.isControllable_paramControl_iff`,
  `Papers.arxiv_2203_02484.controllabilityRank_paramControl_eq`,
  `Papers.arxiv_2203_02484.hasFDerivAt_paramControl_ode`:
  Kalman controllability and nonlinear linearization bridge for parameter control.
- `Papers.arxiv_2203_02484.controllabilitySquareMatrix`,
  `Papers.arxiv_2203_02484.zieA_pow_succ_mulVec_zieBVec`,
  `Papers.arxiv_2203_02484.controllabilityVectorMatrix_smul_mulVec_add`,
  `Papers.arxiv_2203_02484.mem_reachableSubmodule_zie_iff`,
  `Papers.arxiv_2203_02484.controllabilityRank_zie_eq`,
  `Papers.arxiv_2203_02484.isControllable_zie_iff_rank_eq`,
  `Papers.arxiv_2203_02484.isControllable_zie_iff`,
  `Papers.arxiv_2203_02484.isControllable_zie_of_det_ne_zero`,
  `Papers.arxiv_2203_02484.exists_isControllable_zie_iff_isRegularMatrixPair`,
  `Papers.arxiv_2203_02484.hasFDerivAt_zie_ode`:
  Kalman controllability, matrix-pair regularity existence criterion, and nonlinear linearization
  bridge for zero-in-equilibrium feedback control.

## Source correspondence

Compiled source `Pedestrian_flows_revised.tex` (`arXiv:2203.02484`):
- ,  (L626–641):
  `washoutClosedLoopField_eq_zero_iff`, `eq_zero_of_washoutClosedLoopField_eq_zero`.
- ,  (L647–689):
  `washoutA_pow_mul_washoutB`, `mem_reachableSubmodule_washout_iff`,
  `isControllable_washout_iff`, `controllabilityRank_washout_eq_card_iff`.
- ,  (L692–749):
  `exists_rowCompletion_det_ne_zero`, `hassouneh_embedding_eq_washout`,
  `hassouneh_positive_kwo_counterexample`.
- , ,  (L769–788):
  `paramControlClosedLoopField_eq_zero_iff`, `eq_zero_of_paramControlClosedLoopField_eq_zero`.
-  (L806–849):
  `paramControlA_pow_mulVec_paramControlBVec`, `isControllable_paramControl_iff`,
  `controllabilityRank_paramControl_eq`, `hasFDerivAt_paramControl_ode`.
- ,  (L904–914):
  `zieClosedLoopField_eq_zero_iff`, `eq_zero_of_zieClosedLoopField_eq_zero`.
-  (L915–966):
  `zieA_pow_succ_mulVec_zieBVec`, `controllabilityVectorMatrix_smul_mulVec_add`,
  `mem_reachableSubmodule_zie_iff`, `isControllable_zie_iff`,
  `isControllable_zie_of_det_ne_zero`, `exists_isControllable_zie_iff_isRegularMatrixPair`,
  `hasFDerivAt_zie_ode`.

## Formalization Notes

Two source discrepancies in the Hassouneh et al. embedding (L704 and L740–744) are repaired here
and documented in `README.md#formalization-notes`:
1. At L704, the zero block of `B_ext` has column dimension `n_x - n_u` (not `n_u - n_x`).
2. At L740–744, matching `u = K (x - z)` with `w = M P⁻¹ z` requires `k_wo = -(M P M⁻¹)` rather
   than `+ M P M⁻¹` (`hassouneh_positive_kwo_counterexample` exhibits a concrete 1D counterexample
   for the positive sign).
-/

public section

open Matrix

namespace Papers.arxiv_2203_02484

/-! ### 1. Inherent Non-invasiveness -/

section InherentNonInvasiveness

variable {n_x n_u : Type*}

/-- Every equilibrium of the washout-filter closed-loop vector field has vanishing feedback input
and solves the uncontrolled equilibrium equation `f x μ 0 = 0`. -/
theorem washoutClosedLoopField_eq_zero_iff [Fintype n_x] [Fintype n_u]
    (f : (n_x → ℝ) → ℝ → (n_u → ℝ) → (n_x → ℝ)) (μ : ℝ)
    (kSt : Matrix n_u n_x ℝ) (kWo : Matrix n_u n_u ℝ)
    (xRef : n_x → ℝ) (xWoRef : n_u → ℝ) (x : n_x → ℝ) (xWo : n_u → ℝ) :
    washoutClosedLoopField f μ kSt kWo xRef xWoRef (x, xWo) = 0 ↔
      washoutFeedback kSt kWo xRef xWoRef x xWo = 0 ∧ f x μ 0 = 0 := by
  rw [washoutClosedLoopField_apply, Prod.mk_eq_zero]
  exact ⟨fun ⟨hf, hu⟩ ↦ ⟨hu, hu ▸ hf⟩, fun ⟨hu, hf⟩ ↦ ⟨hu.symm ▸ hf, hu⟩⟩

/-- Inherent non-invasiveness of washout-filter feedback: any closed-loop equilibrium yields an
equilibrium of the uncontrolled system `f x μ 0 = 0`. -/
theorem eq_zero_of_washoutClosedLoopField_eq_zero [Fintype n_x] [Fintype n_u]
    {f : (n_x → ℝ) → ℝ → (n_u → ℝ) → (n_x → ℝ)} {μ : ℝ}
    {kSt : Matrix n_u n_x ℝ} {kWo : Matrix n_u n_u ℝ}
    {xRef : n_x → ℝ} {xWoRef : n_u → ℝ} {x : n_x → ℝ} {xWo : n_u → ℝ}
    (h : washoutClosedLoopField f μ kSt kWo xRef xWoRef (x, xWo) = 0) :
    f x μ 0 = 0 :=
  ((washoutClosedLoopField_eq_zero_iff f μ kSt kWo xRef xWoRef x xWo).mp h).2

/-- Every equilibrium of the parameter-control closed-loop vector field has vanishing feedback
input and satisfies `f x μ = 0`. -/
theorem paramControlClosedLoopField_eq_zero_iff [Fintype n_x]
    (f : (n_x → ℝ) → ℝ → (n_x → ℝ))
    (kStX : n_x → ℝ) (kStμ : ℝ) (zRef : (n_x → ℝ) × ℝ) (x : n_x → ℝ) (μ : ℝ) :
    paramControlClosedLoopField f kStX kStμ zRef (x, μ) = 0 ↔
      paramFeedback kStX kStμ zRef.1 zRef.2 x μ = 0 ∧ f x μ = 0 := by
  rw [paramControlClosedLoopField_apply, Prod.mk_eq_zero, and_comm]

/-- Inherent non-invasiveness of parameter-control feedback: any closed-loop equilibrium solves
the uncontrolled equilibrium equation `f x μ = 0`. -/
theorem eq_zero_of_paramControlClosedLoopField_eq_zero [Fintype n_x]
    {f : (n_x → ℝ) → ℝ → (n_x → ℝ)}
    {kStX : n_x → ℝ} {kStμ : ℝ} {zRef : (n_x → ℝ) × ℝ} {x : n_x → ℝ} {μ : ℝ}
    (h : paramControlClosedLoopField f kStX kStμ zRef (x, μ) = 0) :
    f x μ = 0 :=
  ((paramControlClosedLoopField_eq_zero_iff f kStX kStμ zRef x μ).mp h).2

/-- Every equilibrium of the zero-in-equilibrium closed-loop vector field has vanishing feedback
input and satisfies the uncontrolled equilibrium equation `f (x, μ, 0) = 0`. -/
theorem zieClosedLoopField_eq_zero_iff [Fintype n_x]
    (f : (n_x → ℝ) × ℝ × ℝ → (n_x → ℝ)) (a : ℝ)
    (kStX : n_x → ℝ) (kStμ : ℝ) (zRef : (n_x → ℝ) × ℝ) (x : n_x → ℝ) (μ : ℝ) :
    zieClosedLoopField f a kStX kStμ zRef (x, μ) = 0 ↔
      zieFeedback kStX kStμ zRef.1 zRef.2 x μ = 0 ∧ f (x, μ, 0) = 0 := by
  rw [zieClosedLoopField_apply, Prod.mk_eq_zero]
  constructor
  · rintro ⟨hf, hu⟩
    rw [hu, mul_zero] at hf
    exact ⟨hu, hf⟩
  · rintro ⟨hu, hf⟩
    rw [hu, mul_zero]
    exact ⟨hf, rfl⟩

/-- Inherent non-invasiveness of zero-in-equilibrium feedback: any closed-loop equilibrium solves
the uncontrolled equilibrium equation `f (x, μ, 0) = 0`. -/
theorem eq_zero_of_zieClosedLoopField_eq_zero [Fintype n_x]
    {f : (n_x → ℝ) × ℝ × ℝ → (n_x → ℝ)} {a : ℝ}
    {kStX : n_x → ℝ} {kStμ : ℝ} {zRef : (n_x → ℝ) × ℝ} {x : n_x → ℝ} {μ : ℝ}
    (h : zieClosedLoopField f a kStX kStμ zRef (x, μ) = 0) :
    f (x, μ, 0) = 0 :=
  ((zieClosedLoopField_eq_zero_iff f a kStX kStμ zRef x μ).mp h).2

end InherentNonInvasiveness

/-! ### Private Algebraic Helpers -/

section PrivateHelpers

/-- Embedding of the first block `n_x → R` into `n_x ⊕ n_u → R` by zero-padding the second block. -/
private def inlSumLin {R n_x n_u : Type*} [CommRing R] :
    (n_x → R) →ₗ[R] (n_x ⊕ n_u → R) where
  toFun x := Sum.elim x 0
  map_add' x y := by
    ext i
    cases i <;> simp
  map_smul' c x := by
    ext i
    cases i <;> simp

private lemma inlSumLin_apply_inl {R n_x n_u : Type*} [CommRing R] (x : n_x → R) (i : n_x) :
    inlSumLin (n_u := n_u) x (Sum.inl i) = x i :=
  rfl

private lemma inlSumLin_apply_inr {R n_x n_u : Type*} [CommRing R] (x : n_x → R) (j : n_u) :
    inlSumLin (n_u := n_u) x (Sum.inr j) = 0 :=
  rfl

/-- Over a field, `A.mulVecLin` is surjective if and only if `A.det ≠ 0`. -/
private lemma range_mulVecLin_eq_top_iff_det_ne_zero {K n : Type*} [Field K]
    [Fintype n] [DecidableEq n] (A : Matrix n n K) :
    LinearMap.range A.mulVecLin = ⊤ ↔ A.det ≠ 0 := by
  rw [LinearMap.range_eq_top, ← LinearMap.injective_iff_surjective, ← LinearMap.ker_eq_bot,
    Submodule.eq_bot_iff]
  constructor
  · intro hinj hdet
    obtain ⟨v, hv0, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := A)).mpr hdet
    exact hv0 (hinj v hv)
  · intro hdet v hv
    by_contra hv0
    exact hdet ((Matrix.exists_mulVec_eq_zero_iff (M := A)).mp ⟨v, hv0, hv⟩)

/-- Over a field, a square matrix has full rank if and only if its determinant is nonzero. -/
private lemma rank_eq_card_iff_det_ne_zero {K n : Type*} [Field K]
    [Fintype n] [DecidableEq n] (A : Matrix n n K) :
    A.rank = Fintype.card n ↔ A.det ≠ 0 := by
  rw [← range_mulVecLin_eq_top_iff_det_ne_zero]
  constructor
  · intro hrank
    exact Submodule.eq_top_of_finrank_eq (hrank.trans (Module.finrank_pi K).symm)
  · intro htop
    simp only [Matrix.rank]
    rw [htop]
    simp

/-- Reindexing columns by an equivalence preserves matrix rank over any field. -/
private lemma rank_submatrix_id_equiv {K m α β : Type*} [Field K]
    [Fintype α] [Fintype β] (M : Matrix m α K) (e : β ≃ α) :
    (M.submatrix id e).rank = M.rank := by
  have hrange : LinearMap.range (M.submatrix id e).mulVecLin = LinearMap.range M.mulVecLin := by
    ext v
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨u ∘ e.symm, ?_⟩
      ext i
      simp only [Matrix.mulVec, dotProduct]
      rw [← Equiv.sum_comp e]
      simp
    · rintro ⟨w, rfl⟩
      refine ⟨w ∘ e, ?_⟩
      ext i
      simp only [Matrix.mulVec, dotProduct]
      rw [← Equiv.sum_comp e]
      simp
  simp only [Matrix.rank]
  rw [hrange]

/-- Product of a matrix with a single-column replicated vector acts by scalar multiplication. -/
private lemma mul_replicateCol_fin1_mulVec {R m : Type*} [CommRing R] [Fintype m]
    (M : Matrix m m R) (b : m → R) (u : Fin 1 → R) :
    (M * Matrix.replicateCol (Fin 1) b) *ᵥ u = u 0 • (M *ᵥ b) := by
  ext i
  simp [Matrix.mulVec, Matrix.mul_apply, dotProduct, mul_comm]

/-- The column space of `M * replicateCol (Fin 1) b` is the span of `M *ᵥ b`. -/
private lemma range_mul_replicateCol_fin1 {R m : Type*} [CommRing R] [Fintype m]
    (M : Matrix m m R) (b : m → R) :
    LinearMap.range (M * Matrix.replicateCol (Fin 1) b).mulVecLin =
      Submodule.span R {M *ᵥ b} := by
  ext v
  simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, mul_replicateCol_fin1_mulVec,
    Submodule.mem_span_singleton]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨u 0, hu⟩, fun ⟨c, hc⟩ ↦ ⟨fun _ ↦ c, hc⟩⟩

/-- Action of `paramControlA fx fμ` on a block vector `Sum.elim v c`. -/
private lemma paramControlA_mulVec_elim {R n_x : Type*} [CommRing R] [Fintype n_x]
    (fx : Matrix n_x n_x R) (fμ : n_x → R) (v : n_x → R) (c : Fin 1 → R) :
    paramControlA fx fμ *ᵥ Sum.elim v c = Sum.elim (fx *ᵥ v + c 0 • fμ) 0 := by
  ext i
  cases i with
  | inl i => simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, mul_comm]
  | inr j => simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- Powers of `paramControlA fx fμ` preserve the first block `Sum.elim v 0`. -/
private lemma paramControlA_pow_mulVec_inl {R n_x : Type*} [CommRing R]
    [Fintype n_x] [DecidableEq n_x]
    (fx : Matrix n_x n_x R) (fμ : n_x → R) (v : n_x → R) (k : ℕ) :
    (paramControlA fx fμ) ^ k *ᵥ Sum.elim v 0 = Sum.elim (fx ^ k *ᵥ v) 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, paramControlA_mulVec_elim]
    simp [pow_succ', ← Matrix.mulVec_mulVec]

/-- Shear linear equivalence splitting `n_x ⊕ Fin 1 → R` along a shifted last coordinate. -/
private def zieSplitEquiv {R n_x : Type*} [CommRing R] (b : n_x → R) :
    (n_x ⊕ Fin 1 → R) ≃ₗ[R] (n_x → R) × R where
  toFun v := ((fun i ↦ v (Sum.inl i)) - v (Sum.inr 0) • b, v (Sum.inr 0))
  invFun p := Sum.elim (p.1 + p.2 • b) (fun _ ↦ p.2)
  left_inv v := by
    ext i
    cases i with
    | inl j => simp
    | inr j => fin_cases j; simp
  right_inv p := by
    ext i
    · simp
    · simp
  map_add' v w := by
    ext i
    · simp [add_smul]
      abel
    · simp
  map_smul' c v := by
    ext i
    · simp [smul_sub, mul_assoc]
    · simp

/-- Product submodule `S.prod ⊤` is linearly equivalent to `S × K`. -/
private def prodTopEquiv {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (S : Submodule K V) :
    ↥(S.prod (⊤ : Submodule K K)) ≃ₗ[K] ↥S × K where
  toFun x := (⟨x.1.1, x.2.1⟩, x.1.2)
  invFun p := ⟨(p.1.1, p.2), ⟨p.1.2, trivial⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end PrivateHelpers

/-! ### 2. Controllability for Washout Filters -/

section WashoutControllability

/-- Positive powers of `washoutA A n_u` are block-diagonal with top-left block `A ^ (k + 1)`. -/
theorem washoutA_pow_succ {R n_x n_u : Type*} [Semiring R]
    [Fintype n_x] [DecidableEq n_x] [Fintype n_u] [DecidableEq n_u]
    (A : Matrix n_x n_x R) (k : ℕ) :
    (washoutA A n_u) ^ (k + 1) = washoutA (A ^ (k + 1)) n_u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, washoutA_def, washoutA_def, Matrix.fromBlocks_multiply]
    simp [pow_succ, washoutA_def]

/-- Explicit formula for `(washoutA A n_u) ^ (k + 1) * washoutB B`. -/
theorem washoutA_pow_succ_mul_washoutB {R n_x n_u : Type*} [Semiring R]
    [Fintype n_x] [DecidableEq n_x] [Fintype n_u] [DecidableEq n_u]
    (A : Matrix n_x n_x R) (B : Matrix n_x n_u R) (k : ℕ) :
    (washoutA A n_u) ^ (k + 1) * washoutB B =
      Matrix.of (Sum.elim (A ^ (k + 1) * B) 0) := by
  rw [washoutA_pow_succ]
  ext i j
  cases i with
  | inl i =>
    simp [Matrix.mul_apply, Fintype.sum_sum_type]
    rfl
  | inr i =>
    simp [Matrix.mul_apply, Fintype.sum_sum_type]
    rfl

/-- Explicit power formula for the Kalman controllability blocks `(washoutA A n_u) ^ k * washoutB B`
for every `k : ℕ`. -/
theorem washoutA_pow_mul_washoutB {R n_x n_u : Type*} [Semiring R]
    [Fintype n_x] [DecidableEq n_x] [Fintype n_u] [DecidableEq n_u]
    (A : Matrix n_x n_x R) (B : Matrix n_x n_u R) (k : ℕ) :
    (washoutA A n_u) ^ k * washoutB B =
      match k with
      | 0 => washoutB B
      | k + 1 => Matrix.of (Sum.elim (A ^ (k + 1) * B) 0) := by
  cases k with
  | zero => simp
  | succ k => exact washoutA_pow_succ_mul_washoutB A B k

/-- Characterization of the reachable submodule of the augmented washout-filter system over any
commutative ring `R`. -/
theorem mem_reachableSubmodule_washout_iff {R n_x n_u : Type*} [CommRing R]
    [Fintype n_x] [DecidableEq n_x] [Fintype n_u] [DecidableEq n_u]
    (A : Matrix n_x n_x R) (B : Matrix n_x n_u R) (v : n_x ⊕ n_u → R) :
    v ∈ Matrix.reachableSubmodule (washoutA A n_u) (washoutB B) ↔
      (fun i ↦ v (Sum.inl i)) - B *ᵥ (fun j ↦ v (Sum.inr j)) ∈
        Submodule.map A.mulVecLin (Matrix.reachableSubmodule A B) := by
  have hmul_succ : ∀ (k : ℕ) (u : n_u → R),
      ((washoutA A n_u) ^ (k + 1) * washoutB B) *ᵥ u =
        inlSumLin (n_u := n_u) (A *ᵥ ((A ^ k * B) *ᵥ u)) := by
    intro k u
    rw [washoutA_pow_succ_mul_washoutB]
    ext i
    cases i with
    | inl i =>
      have hpow : (A ^ (k + 1) * B) *ᵥ u = A *ᵥ ((A ^ k * B) *ᵥ u) := by
        rw [pow_succ', Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      exact congr_fun hpow i
    | inr j =>
      change (∑ r : n_u, (0 : R) * u r) = 0
      simp
  have hreach : Matrix.reachableSubmodule (washoutA A n_u) (washoutB B) =
      LinearMap.range (washoutB B).mulVecLin ⊔
        Submodule.map ((inlSumLin (R := R) (n_u := n_u)).comp A.mulVecLin)
          (Matrix.reachableSubmodule A B) := by
    rw [Matrix.reachableSubmodule_def, Matrix.reachableSubmodule_def, Submodule.map_iSup]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun k ↦ ?_
      cases k with
      | zero => simp
      | succ k =>
        refine le_trans ?_ (le_sup_of_le_right (le_iSup _ k))
        rintro _ ⟨u, rfl⟩
        exact ⟨(A ^ k * B) *ᵥ u, ⟨u, rfl⟩, (hmul_succ k u).symm⟩
    · refine sup_le ?_ (iSup_le fun k ↦ ?_)
      · simpa using le_iSup
          (fun k : ℕ ↦ LinearMap.range (((washoutA A n_u) ^ k * washoutB B).mulVecLin)) 0
      · refine le_trans ?_ (le_iSup
          (fun k : ℕ ↦ LinearMap.range (((washoutA A n_u) ^ k * washoutB B).mulVecLin)) (k + 1))
        rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
        exact ⟨u, hmul_succ k u⟩
  have hB_mulVec : ∀ (u : n_u → R),
      washoutB B *ᵥ u = Sum.elim (B *ᵥ u) u := by
    intro u
    ext i
    cases i with
    | inl i => simp [Matrix.mulVec, dotProduct]
    | inr j => simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
  rw [hreach, Submodule.mem_sup, Submodule.map_comp]
  constructor
  · rintro ⟨w₁, ⟨u, rfl⟩, w₂, ⟨y, hy, rfl⟩, hv⟩
    have hu : u = fun j ↦ v (Sum.inr j) := by
      ext j
      have h := congr_fun hv (Sum.inr j)
      simpa [Matrix.mulVecLin_apply, hB_mulVec, inlSumLin_apply_inr] using h
    have hy_eq : y = (fun i ↦ v (Sum.inl i)) - B *ᵥ (fun j ↦ v (Sum.inr j)) := by
      ext i
      have h := congr_fun hv (Sum.inl i)
      simp only [Pi.add_apply, Matrix.mulVecLin_apply, hB_mulVec, Sum.elim_inl,
        inlSumLin_apply_inl] at h
      rw [← hu]
      exact eq_sub_of_add_eq' h
    exact hy_eq ▸ hy
  · intro hy
    refine ⟨washoutB B *ᵥ (fun j ↦ v (Sum.inr j)), ⟨_, rfl⟩,
      inlSumLin (n_u := n_u) ((fun i ↦ v (Sum.inl i)) - B *ᵥ (fun j ↦ v (Sum.inr j))),
      ⟨_, hy, rfl⟩, ?_⟩
    ext i
    cases i with
    | inl i => simp [hB_mulVec, inlSumLin_apply_inl]
    | inr j => simp [hB_mulVec, inlSumLin_apply_inr]

/-- Controllability characterization for washout filters over any field `K`: the augmented
washout-filter LTI system is controllable if and only if `(A, B)` is controllable and `A` is
nonsingular. -/
theorem isControllable_washout_iff {K n_x n_u : Type*} [Field K]
    [Fintype n_x] [DecidableEq n_x] [Fintype n_u] [DecidableEq n_u]
    (A : Matrix n_x n_x K) (B : Matrix n_x n_u K) :
    (washoutA A n_u).IsControllable (washoutB B) ↔ A.IsControllable B ∧ A.det ≠ 0 := by
  rw [Matrix.isControllable_iff, Matrix.isControllable_iff]
  have htop_iff : Matrix.reachableSubmodule (washoutA A n_u) (washoutB B) = ⊤ ↔
      Submodule.map A.mulVecLin (Matrix.reachableSubmodule A B) = ⊤ := by
    rw [Submodule.eq_top_iff', Submodule.eq_top_iff']
    constructor
    · intro h x
      have hx := (mem_reachableSubmodule_washout_iff A B (Sum.elim x 0)).mp (h (Sum.elim x 0))
      have heq : (fun i ↦ Sum.elim x (0 : n_u → K) (Sum.inl i)) -
          B *ᵥ (fun j ↦ Sum.elim x (0 : n_u → K) (Sum.inr j)) = x := by
        ext i
        have h0 : (fun j : n_u ↦ Sum.elim x (0 : n_u → K) (Sum.inr j)) = 0 := rfl
        rw [h0, Matrix.mulVec_zero]
        simp
      rwa [heq] at hx
    · intro h v
      exact (mem_reachableSubmodule_washout_iff A B v).mpr (h _)
  rw [htop_iff]
  constructor
  · intro hmap
    have hctrl : Matrix.reachableSubmodule A B = ⊤ :=
      top_unique (hmap ▸ Matrix.map_mulVecLin_reachableSubmodule_le A B)
    have hrange : LinearMap.range A.mulVecLin = ⊤ := by
      calc
        LinearMap.range A.mulVecLin = Submodule.map A.mulVecLin ⊤ := (Submodule.map_top _).symm
        _ = Submodule.map A.mulVecLin (Matrix.reachableSubmodule A B) := by rw [hctrl]
        _ = ⊤ := hmap
    exact ⟨hctrl, (range_mulVecLin_eq_top_iff_det_ne_zero A).mp hrange⟩
  · rintro ⟨hctrl, hdet⟩
    rw [hctrl, Submodule.map_top]
    exact (range_mulVecLin_eq_top_iff_det_ne_zero A).mpr hdet

/-- Rank form of the washout-filter controllability criterion over any field `K`. -/
theorem controllabilityRank_washout_eq_card_iff {K n_x n_u : Type*} [Field K]
    [Fintype n_x] [DecidableEq n_x] [Fintype n_u] [DecidableEq n_u]
    (A : Matrix n_x n_x K) (B : Matrix n_x n_u K) :
    (washoutA A n_u).controllabilityRank (washoutB B) = Fintype.card n_x + Fintype.card n_u ↔
      A.controllabilityRank B = Fintype.card n_x ∧ A.det ≠ 0 := by
  rw [← Fintype.card_sum, Matrix.controllabilityRank_eq_card_iff_isControllable,
    Matrix.controllabilityRank_eq_card_iff_isControllable, isControllable_washout_iff]

end WashoutControllability

/-! ### 3. Hassouneh et al. Washout Filter Subsumption -/

section HassounehSubsumption

/-- Canonical index equivalence identifying `Fin n_u ⊕ Fin (n_x - n_u)` with `Fin n_x` whenever
`n_u ≤ n_x`. -/
def hassounehBlockEquiv {n_u n_x : ℕ} (h : n_u ≤ n_x) :
    Fin n_u ⊕ Fin (n_x - n_u) ≃ Fin n_x :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h))

/-- Definitional unfolding of `hassounehBlockEquiv`. -/
theorem hassounehBlockEquiv_def {n_u n_x : ℕ} (h : n_u ≤ n_x) :
    hassounehBlockEquiv h = finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h)) := by
  rfl

/-- Square row-stacked matrix `[K; Ktilde]` of size `n_x × n_x` indexed via
`hassounehBlockEquiv`. -/
def hassounehStack {R : Type*} {n_u n_x : ℕ} (h : n_u ≤ n_x)
    (K : Matrix (Fin n_u) (Fin n_x) R) (Ktilde : Matrix (Fin (n_x - n_u)) (Fin n_x) R) :
    Matrix (Fin n_x) (Fin n_x) R :=
  (Matrix.of (Sum.elim K Ktilde)).submatrix (hassounehBlockEquiv h).symm id

/-- Definitional unfolding of `hassounehStack`. -/
theorem hassounehStack_def {R : Type*} {n_u n_x : ℕ} (h : n_u ≤ n_x)
    (K : Matrix (Fin n_u) (Fin n_x) R) (Ktilde : Matrix (Fin (n_x - n_u)) (Fin n_x) R) :
    hassounehStack h K Ktilde =
      (Matrix.of (Sum.elim K Ktilde)).submatrix (hassounehBlockEquiv h).symm id := by
  rfl

@[simp]
theorem hassounehStack_apply_inl {R : Type*} {n_u n_x : ℕ} (h : n_u ≤ n_x)
    (K : Matrix (Fin n_u) (Fin n_x) R) (Ktilde : Matrix (Fin (n_x - n_u)) (Fin n_x) R)
    (i : Fin n_u) (j : Fin n_x) :
    hassounehStack h K Ktilde (hassounehBlockEquiv h (Sum.inl i)) j = K i j := by
  simp [hassounehStack_def]
  rfl

@[simp]
theorem hassounehStack_apply_inr {R : Type*} {n_u n_x : ℕ} (h : n_u ≤ n_x)
    (K : Matrix (Fin n_u) (Fin n_x) R) (Ktilde : Matrix (Fin (n_x - n_u)) (Fin n_x) R)
    (i : Fin (n_x - n_u)) (j : Fin n_x) :
    hassounehStack h K Ktilde (hassounehBlockEquiv h (Sum.inr i)) j = Ktilde i j := by
  simp [hassounehStack_def]
  rfl

/-- Extended input matrix `[B, 0]` of size `n_x × n_x` padding `B` with `n_x - n_u` unused zero
columns indexed via `hassounehBlockEquiv`. -/
def hassounehExtB {R : Type*} [Zero R] {n_u n_x : ℕ} (h : n_u ≤ n_x)
    (B : Matrix (Fin n_x) (Fin n_u) R) : Matrix (Fin n_x) (Fin n_x) R :=
  (Matrix.fromCols B (0 : Matrix (Fin n_x) (Fin (n_x - n_u)) R)).submatrix id
    (hassounehBlockEquiv h).symm

/-- Definitional unfolding of `hassounehExtB`. -/
theorem hassounehExtB_def {R : Type*} [Zero R] {n_u n_x : ℕ} (h : n_u ≤ n_x)
    (B : Matrix (Fin n_x) (Fin n_u) R) :
    hassounehExtB h B =
      (Matrix.fromCols B (0 : Matrix (Fin n_x) (Fin (n_x - n_u)) R)).submatrix id
        (hassounehBlockEquiv h).symm := by
  rfl

@[simp]
theorem hassounehExtB_apply_inl {R : Type*} [Zero R] {n_u n_x : ℕ} (h : n_u ≤ n_x)
    (B : Matrix (Fin n_x) (Fin n_u) R) (i : Fin n_x) (j : Fin n_u) :
    hassounehExtB h B i (hassounehBlockEquiv h (Sum.inl j)) = B i j := by
  simp [hassounehExtB_def]

@[simp]
theorem hassounehExtB_apply_inr {R : Type*} [Zero R] {n_u n_x : ℕ} (h : n_u ≤ n_x)
    (B : Matrix (Fin n_x) (Fin n_u) R) (i : Fin n_x) (j : Fin (n_x - n_u)) :
    hassounehExtB h B i (hassounehBlockEquiv h (Sum.inr j)) = 0 := by
  simp [hassounehExtB_def]

/-- Multiplying the padded input matrix `hassounehExtB h B` by the stacked gain vector
`hassounehStack h K Ktilde *ᵥ v` discards the unused components and recovers `B *ᵥ (K *ᵥ v)`. -/
theorem hassounehExtB_mulVec_hassounehStack {R : Type*} [Semiring R] {n_u n_x : ℕ}
    (h : n_u ≤ n_x) (B : Matrix (Fin n_x) (Fin n_u) R)
    (K : Matrix (Fin n_u) (Fin n_x) R) (Ktilde : Matrix (Fin (n_x - n_u)) (Fin n_x) R)
    (v : Fin n_x → R) :
    hassounehExtB h B *ᵥ (hassounehStack h K Ktilde *ᵥ v) = B *ᵥ (K *ᵥ v) := by
  ext i
  simp only [Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp (hassounehBlockEquiv h), Fintype.sum_sum_type]
  simp [hassounehExtB_apply_inl, hassounehExtB_apply_inr, hassounehStack_apply_inl]

/-- Any full-row-rank `n_u × n_x` matrix `K` over a field `F` with `n_u ≤ n_x` can be completed
by `n_x - n_u` rows `Ktilde` to a nonsingular `n_x × n_x` stacked matrix. -/
theorem exists_rowCompletion_det_ne_zero {F : Type*} [Field F] {n_u n_x : ℕ}
    (h : n_u ≤ n_x) (K : Matrix (Fin n_u) (Fin n_x) F) (hK : K.rank = n_u) :
    ∃ Ktilde : Matrix (Fin (n_x - n_u)) (Fin n_x) F,
      (hassounehStack h K Ktilde).det ≠ 0 := by
  let W : Submodule F (Fin n_x → F) := LinearMap.range Kᵀ.mulVecLin
  have hW_rank : Module.finrank F W = n_u := by
    have htr : Kᵀ.rank = n_u := (Matrix.rank_transpose K).trans hK
    simpa [W, Matrix.rank] using htr
  have hKt_inj : Function.Injective Kᵀ.mulVecLin := by
    rw [← LinearMap.ker_eq_bot]
    have hnull := LinearMap.finrank_range_add_finrank_ker Kᵀ.mulVecLin
    have hdom : Module.finrank F (Fin n_u → F) = n_u := by simp
    have hker0 : Module.finrank F (LinearMap.ker Kᵀ.mulVecLin) = 0 := by
      rw [show LinearMap.range Kᵀ.mulVecLin = W from rfl, hW_rank, hdom] at hnull
      omega
    exact Submodule.finrank_eq_zero.mp hker0
  obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl W
  have hW'_rank : Module.finrank F W' = n_x - n_u := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hcompl
    have htot : Module.finrank F (Fin n_x → F) = n_x := by simp
    omega
  let b' : Module.Basis (Fin (n_x - n_u)) F W' := Module.finBasisOfFinrankEq F W' hW'_rank
  let Ktilde : Matrix (Fin (n_x - n_u)) (Fin n_x) F := fun i j ↦ (b' i : Fin n_x → F) j
  refine ⟨Ktilde, ?_⟩
  let M : Matrix (Fin n_x) (Fin n_x) F := hassounehStack h K Ktilde
  have hMt_det : Mᵀ.det ≠ 0 := by
    intro hdet
    obtain ⟨c, hc0, hc⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := Mᵀ)).mpr hdet
    let c₁ : Fin n_u → F := fun i ↦ c (hassounehBlockEquiv h (Sum.inl i))
    let c₂ : Fin (n_x - n_u) → F := fun j ↦ c (hassounehBlockEquiv h (Sum.inr j))
    have hsplit : Kᵀ *ᵥ c₁ + ∑ j : Fin (n_x - n_u), c₂ j • (b' j : Fin n_x → F) = 0 := by
      ext k
      have hck := congr_fun hc k
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at hck
      rw [← Equiv.sum_comp (hassounehBlockEquiv h), Fintype.sum_sum_type] at hck
      simp only [M, hassounehStack_apply_inl, hassounehStack_apply_inr] at hck
      simpa [c₁, c₂, Ktilde, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hck
    have hsub : Kᵀ *ᵥ c₁ = -(∑ j : Fin (n_x - n_u), c₂ j • (b' j : Fin n_x → F)) :=
      eq_neg_of_add_eq_zero_left hsplit
    have hmemW : Kᵀ *ᵥ c₁ ∈ W := ⟨c₁, rfl⟩
    have hmemW' : Kᵀ *ᵥ c₁ ∈ W' := by
      rw [hsub]
      exact W'.neg_mem (W'.sum_mem fun j _ ↦ W'.smul_mem (c₂ j) (b' j).2)
    have hzero1 : Kᵀ *ᵥ c₁ = 0 := by
      have hmem : Kᵀ *ᵥ c₁ ∈ W ⊓ W' := ⟨hmemW, hmemW'⟩
      rwa [hcompl.inf_eq_bot, Submodule.mem_bot] at hmem
    have hc₁ : c₁ = 0 := hKt_inj (by rw [Matrix.mulVecLin_apply, hzero1, map_zero])
    have hzero2 : (∑ j : Fin (n_x - n_u), c₂ j • b' j : W') = 0 := by
      apply Subtype.ext
      have hval : (∑ j : Fin (n_x - n_u), c₂ j • (b' j : Fin n_x → F)) = 0 := by
        simpa [hzero1] using hsplit
      simpa using hval
    have hc₂ : ∀ j : Fin (n_x - n_u), c₂ j = 0 :=
      Fintype.linearIndependent_iff.mp b'.linearIndependent c₂ hzero2
    apply hc0
    ext r
    have hr := Equiv.apply_symm_apply (hassounehBlockEquiv h) r
    rw [← hr]
    cases hsr : (hassounehBlockEquiv h).symm r with
    | inl i => exact congr_fun hc₁ i
    | inr j => exact hc₂ j
  simpa [M, Matrix.det_transpose] using hMt_det

/-- Exact algebraic feedback identity converting Hassouneh et al.'s input `M (x - z)` into the
washout feedback form `kSt x + kWo (M P⁻¹ z)` with `kSt = M` and `kWo = -(M P M⁻¹)`. -/
theorem hassouneh_feedback_identity {F : Type*} [Field F] {n_x : ℕ}
    (P M : Matrix (Fin n_x) (Fin n_x) F) (hP : P.det ≠ 0) (hM : M.det ≠ 0)
    (x z : Fin n_x → F) :
    M *ᵥ (x - z) = M *ᵥ x + (-(M * P * M⁻¹)) *ᵥ (M *ᵥ (P⁻¹ *ᵥ z)) := by
  have hPu : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
  have hMu : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
  rw [Matrix.mulVec_sub, Matrix.neg_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hsimp : (M * P * M⁻¹) * M * P⁻¹ = M := by
    calc
      (M * P * M⁻¹) * M * P⁻¹ = M * P * (M⁻¹ * M) * P⁻¹ := by simp [Matrix.mul_assoc]
      _ = M * (P * P⁻¹) := by rw [Matrix.nonsing_inv_mul M hMu]; simp [Matrix.mul_assoc]
      _ = M := by rw [Matrix.mul_nonsing_inv P hPu, Matrix.mul_one]
  rw [hsimp, sub_eq_add_neg]

/-- Subsumption of Hassouneh et al.'s washout filter (`x' = A x + B K (x - z)`, `z' = P (x - z)`)
into the augmented washout-filter form `x' = A x + Bext u`, `w' = u` via `w = M P⁻¹ z`,
`kSt = M`, and `kWo = -(M P M⁻¹)`. -/
theorem hassouneh_embedding_eq_washout {n_u n_x : ℕ} (h : n_u ≤ n_x)
    (A P : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (K : Matrix (Fin n_u) (Fin n_x) ℝ) (Ktilde : Matrix (Fin (n_x - n_u)) (Fin n_x) ℝ)
    (hP : P.det ≠ 0) (hM : (hassounehStack h K Ktilde).det ≠ 0)
    (x z : ℝ → Fin n_x → ℝ) (t : ℝ)
    (hx : HasDerivAt x (A *ᵥ x t + B *ᵥ (K *ᵥ (x t - z t))) t)
    (hz : HasDerivAt z (P *ᵥ (x t - z t)) t) :
    let M := hassounehStack h K Ktilde
    let kSt := M
    let kWo := -(M * P * M⁻¹)
    let Bext := hassounehExtB h B
    let w := fun s ↦ M *ᵥ (P⁻¹ *ᵥ z s)
    M *ᵥ (x t - z t) = kSt *ᵥ x t + kWo *ᵥ w t ∧
      HasDerivAt w (kSt *ᵥ x t + kWo *ᵥ w t) t ∧
      HasDerivAt x (A *ᵥ x t + Bext *ᵥ (kSt *ᵥ x t + kWo *ᵥ w t)) t := by
  intro M kSt kWo Bext w
  have hfb : M *ᵥ (x t - z t) = kSt *ᵥ x t + kWo *ᵥ w t :=
    hassouneh_feedback_identity P M hP hM (x t) (z t)
  have hPu : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
  refine ⟨hfb, ?_, ?_⟩
  · let L : (Fin n_x → ℝ) →L[ℝ] (Fin n_x → ℝ) := (M * P⁻¹).mulVecLin.toContinuousLinearMap
    have hw_eq : w = L ∘ z := by
      ext s i
      change (M *ᵥ (P⁻¹ *ᵥ z s)) i = ((M * P⁻¹) *ᵥ z s) i
      rw [Matrix.mulVec_mulVec]
    have hLval : L (P *ᵥ (x t - z t)) = kSt *ᵥ x t + kWo *ᵥ w t := by
      rw [← hfb]
      change (M * P⁻¹) *ᵥ (P *ᵥ (x t - z t)) = M *ᵥ (x t - z t)
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul P hPu, Matrix.mul_one]
    rw [← hLval, hw_eq]
    exact L.hasFDerivAt.comp_hasDerivAt t hz
  · rw [← hfb, hassounehExtB_mulVec_hassounehStack]
    exact hx

/-- Concrete scalar counterexample showing that the positive sign `kWo = +(M P M⁻¹)` fails to
reproduce the Hassouneh et al. input `M (x - z)` when `P = 1`, `M = 1`, `x = 0`, `z = 1`. -/
theorem hassouneh_positive_kwo_counterexample :
    let P : Matrix (Fin 1) (Fin 1) ℝ := 1
    let M : Matrix (Fin 1) (Fin 1) ℝ :=
      hassounehStack (le_refl 1) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0
    let x : Fin 1 → ℝ := 0
    let z : Fin 1 → ℝ := fun _ ↦ 1
    P.det ≠ 0 ∧ M.det ≠ 0 ∧
      M *ᵥ x + (M * P * M⁻¹) *ᵥ (M *ᵥ (P⁻¹ *ᵥ z)) ≠ M *ᵥ (x - z) := by
  have hM1 : hassounehStack (le_refl 1) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 = 1 := by
    have hsymm : (hassounehBlockEquiv (le_refl 1)).symm 0 = Sum.inl 0 := by
      rw [Equiv.symm_apply_eq]
      ext
      simp [hassounehBlockEquiv_def]
    ext i j
    fin_cases i
    fin_cases j
    change hassounehStack (le_refl 1) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 0 = 1
    simp [hassounehStack_def, hsymm]
    rfl
  have hinv1 : (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (Matrix.mul_one 1)
  simp only [hM1, Matrix.det_one, ne_eq, one_ne_zero, not_false_eq_true, hinv1,
    Matrix.mul_one, Matrix.one_mulVec, zero_add, zero_sub, true_and]
  intro h
  have h0 := congr_fun h 0
  norm_num at h0

end HassounehSubsumption

/-! ### 4. Controllability for Zero-in-Equilibrium and Parameter Control -/

section ZIEAndParameterControl

/-- Square single-input Kalman controllability matrix `[b, A b, …, A^(n - 1) b]` on `Fin n`,
obtained from `Matrix.controllabilityVectorMatrix A b` by identifying
`Fin (Fintype.card (Fin n))` with `Fin n`. -/
def controllabilitySquareMatrix {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  (Matrix.controllabilityVectorMatrix A b).submatrix id (finCongr (Fintype.card_fin n).symm)

/-- Definitional unfolding of `controllabilitySquareMatrix`. -/
theorem controllabilitySquareMatrix_def {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R) :
    controllabilitySquareMatrix A b =
      (Matrix.controllabilityVectorMatrix A b).submatrix id
        (finCongr (Fintype.card_fin n).symm) := by
  rfl

/-- Entrywise evaluation of `controllabilitySquareMatrix`. -/
@[simp]
theorem controllabilitySquareMatrix_apply {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R) (i j : Fin n) :
    controllabilitySquareMatrix A b i j = (A ^ (j : ℕ) *ᵥ b) i := by
  simp [controllabilitySquareMatrix_def]

/-- Explicit power formula for `(zieA fx fμ) ^ (k + 1) *ᵥ zieBVec fu a`. -/
theorem zieA_pow_succ_mulVec_zieBVec {R n_x : Type*} [CommRing R]
    [Fintype n_x] [DecidableEq n_x]
    (fx : Matrix n_x n_x R) (fμ fu : n_x → R) (a : R) (k : ℕ) :
    (zieA fx fμ) ^ (k + 1) *ᵥ zieBVec fu a =
      Sum.elim (fx ^ k *ᵥ (a • (fx *ᵥ fu) + fμ)) 0 := by
  rw [zieA_def, zieBVec_def, pow_succ, ← Matrix.mulVec_mulVec, paramControlA_mulVec_elim,
    one_smul, Matrix.mulVec_smul, paramControlA_pow_mulVec_inl]

/-- Explicit power formula for `(paramControlA fx fμ) ^ k *ᵥ paramControlBVec n_x`. -/
theorem paramControlA_pow_mulVec_paramControlBVec {R n_x : Type*} [CommRing R]
    [Fintype n_x] [DecidableEq n_x]
    (fx : Matrix n_x n_x R) (fμ : n_x → R) (k : ℕ) :
    (paramControlA fx fμ) ^ k *ᵥ paramControlBVec n_x =
      match k with
      | 0 => paramControlBVec n_x
      | k + 1 => Sum.elim (fx ^ k *ᵥ fμ) 0 := by
  cases k with
  | zero => simp
  | succ k =>
    rw [← zieA_def, ← zieBVec_zero (0 : n_x → R), zieA_pow_succ_mulVec_zieBVec]
    simp

/-- Linear combination identity for the single-input Kalman controllability matrix
`Matrix.controllabilityVectorMatrix` under the ZIE input shift `a • (fx *ᵥ fu) + fμ`. -/
theorem controllabilityVectorMatrix_smul_mulVec_add {R n_x : Type*} [CommRing R]
    [Fintype n_x] [DecidableEq n_x]
    (fx : Matrix n_x n_x R) (fu fμ : n_x → R) (a : R) :
    Matrix.controllabilityVectorMatrix fx (a • (fx *ᵥ fu) + fμ) =
      a • (fx * Matrix.controllabilityVectorMatrix fx fu) +
        Matrix.controllabilityVectorMatrix fx fμ := by
  ext i t
  simp only [Matrix.controllabilityVectorMatrix_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.mul_apply, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
    Pi.smul_apply]
  congr 1
  have hcomm : fx ^ (t : ℕ) *ᵥ (fx *ᵥ fu) = fx *ᵥ (fx ^ (t : ℕ) *ᵥ fu) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← pow_succ, pow_succ']
  rw [congr_fun hcomm i]
  simp [Matrix.mulVec, dotProduct]

/-- Characterization of the reachable submodule of the zero-in-equilibrium augmented system over
any commutative ring `R`. -/
theorem mem_reachableSubmodule_zie_iff {R n_x : Type*} [CommRing R]
    [Fintype n_x] [DecidableEq n_x]
    (fx : Matrix n_x n_x R) (fμ fu : n_x → R) (a : R) (v : n_x ⊕ Fin 1 → R) :
    v ∈ Matrix.reachableSubmodule (zieA fx fμ) (zieB fu a) ↔
      (fun i ↦ v (Sum.inl i)) - v (Sum.inr 0) • (a • fu) ∈
        Matrix.reachableSubmodule fx (Matrix.replicateCol (Fin 1) (a • (fx *ᵥ fu) + fμ)) := by
  have h0 : LinearMap.range ((zieA fx fμ) ^ 0 * zieB fu a).mulVecLin =
      Submodule.span R {zieBVec fu a} := by
    rw [pow_zero, Matrix.one_mul, zieB_def, ← Matrix.one_mul (Matrix.replicateCol _ _),
      range_mul_replicateCol_fin1, Matrix.one_mulVec]
  have hsucc : ∀ k : ℕ,
      LinearMap.range ((zieA fx fμ) ^ (k + 1) * zieB fu a).mulVecLin =
        Submodule.map (inlSumLin (R := R) (n_u := Fin 1))
          (LinearMap.range (fx ^ k * Matrix.replicateCol (Fin 1)
            (a • (fx *ᵥ fu) + fμ)).mulVecLin) :=
    fun k ↦ by
      rw [zieB_def, range_mul_replicateCol_fin1, zieA_pow_succ_mulVec_zieBVec,
        range_mul_replicateCol_fin1, Submodule.map_span, Set.image_singleton]
      rfl
  have hreach : Matrix.reachableSubmodule (zieA fx fμ) (zieB fu a) =
      Submodule.span R {zieBVec fu a} ⊔
        Submodule.map (inlSumLin (R := R) (n_u := Fin 1))
          (Matrix.reachableSubmodule fx (Matrix.replicateCol (Fin 1) (a • (fx *ᵥ fu) + fμ))) := by
    rw [Matrix.reachableSubmodule_def, Matrix.reachableSubmodule_def, Submodule.map_iSup]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun k ↦ ?_
      cases k with
      | zero => rw [h0]; exact le_sup_left
      | succ k =>
        rw [hsucc k]
        exact le_sup_of_le_right (le_iSup
          (fun j : ℕ ↦ Submodule.map (inlSumLin (R := R) (n_u := Fin 1))
            (LinearMap.range (fx ^ j * Matrix.replicateCol (Fin 1)
              (a • (fx *ᵥ fu) + fμ)).mulVecLin)) k)
    · refine sup_le ?_ (iSup_le fun k ↦ ?_)
      · rw [← h0]
        exact le_iSup
          (fun k : ℕ ↦ LinearMap.range (((zieA fx fμ) ^ k * zieB fu a).mulVecLin)) 0
      · rw [← hsucc k]
        exact le_iSup
          (fun k : ℕ ↦ LinearMap.range (((zieA fx fμ) ^ k * zieB fu a).mulVecLin)) (k + 1)
  rw [hreach, Submodule.mem_sup]
  constructor
  · rintro ⟨w₁, hw₁, w₂, ⟨y, hy, rfl⟩, hv⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw₁
    have hc : c = v (Sum.inr 0) := by
      have h := congr_fun hv (Sum.inr 0)
      simpa [inlSumLin_apply_inr] using h
    have hy_eq : y = (fun i ↦ v (Sum.inl i)) - v (Sum.inr 0) • (a • fu) := by
      ext i
      have h := congr_fun hv (Sum.inl i)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zieBVec_inl,
        inlSumLin_apply_inl] at h
      rw [← hc]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      exact eq_sub_of_add_eq' h
    exact hy_eq ▸ hy
  · intro hy
    refine ⟨v (Sum.inr 0) • zieBVec fu a,
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)),
      inlSumLin (n_u := Fin 1) ((fun i ↦ v (Sum.inl i)) - v (Sum.inr 0) • (a • fu)),
      ⟨_, hy, rfl⟩, ?_⟩
    ext i
    cases i with
    | inl i => simp [inlSumLin_apply_inl]
    | inr j => fin_cases j; simp [inlSumLin_apply_inr]

/-- Controllability characterization for parameter control over any commutative ring `R`:
`(paramControlA fx fμ, paramControlB n_x)` is controllable if and only if `(fx, fμ)` is
controllable. -/
theorem isControllable_paramControl_iff {R n_x : Type*} [CommRing R]
    [Fintype n_x] [DecidableEq n_x]
    (fx : Matrix n_x n_x R) (fμ : n_x → R) :
    (paramControlA fx fμ).IsControllable (paramControlB n_x) ↔
      fx.IsControllable (Matrix.replicateCol (Fin 1) fμ) := by
  have hmem : ∀ v : n_x ⊕ Fin 1 → R,
      v ∈ Matrix.reachableSubmodule (paramControlA fx fμ) (paramControlB n_x) ↔
        (fun i ↦ v (Sum.inl i)) ∈
          Matrix.reachableSubmodule fx (Matrix.replicateCol (Fin 1) fμ) := by
    intro v
    rw [← zieA_def, ← zieB_zero (0 : n_x → R), mem_reachableSubmodule_zie_iff]
    simp
  rw [Matrix.isControllable_iff, Matrix.isControllable_iff, Submodule.eq_top_iff',
    Submodule.eq_top_iff']
  constructor
  · intro h x
    exact (hmem (Sum.elim x 0)).mp (h (Sum.elim x 0))
  · intro h v
    exact (hmem v).mpr (h _)

/-- Private rank identity for the ZIE augmented system in terms of `fx.controllabilityRank`. -/
private lemma controllabilityRank_zie_eq_add_one {K n_x : Type*} [Field K]
    [Fintype n_x] [DecidableEq n_x]
    (fx : Matrix n_x n_x K) (fμ fu : n_x → K) (a : K) :
    (zieA fx fμ).controllabilityRank (zieB fu a) =
      fx.controllabilityRank (Matrix.replicateCol (Fin 1) (a • (fx *ᵥ fu) + fμ)) + 1 := by
  let S := Matrix.reachableSubmodule fx (Matrix.replicateCol (Fin 1) (a • (fx *ᵥ fu) + fμ))
  have hmap : Submodule.map (zieSplitEquiv (a • fu)).toLinearMap
      (Matrix.reachableSubmodule (zieA fx fμ) (zieB fu a)) =
      S.prod (⊤ : Submodule K K) := by
    ext ⟨y, c⟩
    simp only [Submodule.mem_map, Submodule.mem_prod, Submodule.mem_top, and_true]
    constructor
    · rintro ⟨v, hv, hvc⟩
      have h1 : (fun i ↦ v (Sum.inl i)) - v (Sum.inr 0) • (a • fu) = y := congr_arg Prod.fst hvc
      have hv' := (mem_reachableSubmodule_zie_iff fx fμ fu a v).mp hv
      rwa [h1] at hv'
    · intro hy
      refine ⟨(zieSplitEquiv (a • fu)).symm (y, c), ?_, by simp⟩
      rw [mem_reachableSubmodule_zie_iff]
      have heq : (fun i ↦ ((zieSplitEquiv (a • fu)).symm (y, c)) (Sum.inl i)) -
          ((zieSplitEquiv (a • fu)).symm (y, c)) (Sum.inr 0) • (a • fu) = y := by
        ext i
        simp [zieSplitEquiv]
      rw [heq]
      exact hy
  rw [Matrix.controllabilityRank_def, Matrix.controllabilitySubspace_eq_reachableSubmodule]
  have hfin1 := LinearEquiv.finrank_map_eq (zieSplitEquiv (a • fu))
    (Matrix.reachableSubmodule (zieA fx fμ) (zieB fu a))
  rw [← hfin1, hmap, (prodTopEquiv S).finrank_eq, Module.finrank_prod, Module.finrank_self,
    Matrix.controllabilityRank_def, Matrix.controllabilitySubspace_eq_reachableSubmodule]

/-- Rank identity for parameter control over any field `K`: the augmented controllability rank
exceeds the controllability rank of `(fx, fμ)` by exactly `1`. -/
theorem controllabilityRank_paramControl_eq {K n_x : Type*} [Field K]
    [Fintype n_x] [DecidableEq n_x]
    (fx : Matrix n_x n_x K) (fμ : n_x → K) :
    (paramControlA fx fμ).controllabilityRank (paramControlB n_x) =
      fx.controllabilityRank (Matrix.replicateCol (Fin 1) fμ) + 1 := by
  rw [← zieA_def, ← zieB_zero (0 : n_x → K), controllabilityRank_zie_eq_add_one]
  simp

/-- Exact controllability rank identity for the zero-in-equilibrium augmented system over any
field `K`. -/
theorem controllabilityRank_zie_eq {K n_x : Type*} [Field K]
    [Fintype n_x] [DecidableEq n_x]
    (fx : Matrix n_x n_x K) (fμ fu : n_x → K) (a : K) :
    (zieA fx fμ).controllabilityRank (zieB fu a) =
      (a • (fx * Matrix.controllabilityVectorMatrix fx fu) +
        Matrix.controllabilityVectorMatrix fx fμ).rank + 1 := by
  rw [controllabilityRank_zie_eq_add_one,
    Matrix.controllabilityRank_replicateCol_eq_rank_controllabilityVectorMatrix,
    controllabilityVectorMatrix_smul_mulVec_add]

/-- Rank-based controllability characterization for zero-in-equilibrium feedback control over any
field `K` and finite state index type `n_x`. -/
theorem isControllable_zie_iff_rank_eq {K n_x : Type*} [Field K]
    [Fintype n_x] [DecidableEq n_x]
    (fx : Matrix n_x n_x K) (fμ fu : n_x → K) (a : K) :
    (zieA fx fμ).IsControllable (zieB fu a) ↔
      (a • (fx * Matrix.controllabilityVectorMatrix fx fu) +
        Matrix.controllabilityVectorMatrix fx fμ).rank = Fintype.card n_x := by
  rw [← Matrix.controllabilityRank_eq_card_iff_isControllable, controllabilityRank_zie_eq,
    Fintype.card_sum, Fintype.card_fin]
  omega

/-- Determinant controllability characterization for zero-in-equilibrium feedback control on
`Fin n` over any field `K`: `(zieA fx fμ, zieB fu a)` is controllable if and only if
`det (a • (fx * R_u) + R_μ) ≠ 0`. -/
theorem isControllable_zie_iff {K : Type*} [Field K] {n : ℕ}
    (fx : Matrix (Fin n) (Fin n) K) (fμ fu : Fin n → K) (a : K) :
    (zieA fx fμ).IsControllable (zieB fu a) ↔
      (a • (fx * controllabilitySquareMatrix fx fu) +
        controllabilitySquareMatrix fx fμ).det ≠ 0 := by
  let e : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
  have hsub :
      (a • (fx * Matrix.controllabilityVectorMatrix fx fu) +
        Matrix.controllabilityVectorMatrix fx fμ).submatrix id e =
      a • (fx * controllabilitySquareMatrix fx fu) + controllabilitySquareMatrix fx fμ := by
    ext i j
    simp [Matrix.mul_apply, controllabilitySquareMatrix_apply, e]
  rw [isControllable_zie_iff_rank_eq, ← rank_submatrix_id_equiv _ e, hsub,
    rank_eq_card_iff_det_ne_zero]

/-- Sufficient condition for controllability of zero-in-equilibrium feedback control: if
`a • (fx * R_u) + R_μ` is nonsingular, then `(zieA fx fμ, zieB fu a)` is controllable. -/
theorem isControllable_zie_of_det_ne_zero {K : Type*} [Field K] {n : ℕ}
    {fx : Matrix (Fin n) (Fin n) K} {fμ fu : Fin n → K} {a : K}
    (hdet : (a • (fx * controllabilitySquareMatrix fx fu) +
      controllabilitySquareMatrix fx fμ).det ≠ 0) :
    (zieA fx fμ).IsControllable (zieB fu a) :=
  (isControllable_zie_iff fx fμ fu a).mpr hdet

/-- Existence of a controllability-yielding weight `a` for zero-in-equilibrium feedback control
is equivalent to regularity of the matrix pair `(R_μ, fx * R_u)` over any infinite field `K`. -/
theorem exists_isControllable_zie_iff_isRegularMatrixPair {K : Type*} [Field K] [Infinite K]
    {n : ℕ} (fx : Matrix (Fin n) (Fin n) K) (fμ fu : Fin n → K) :
    (∃ a : K, (zieA fx fμ).IsControllable (zieB fu a)) ↔
      IsRegularMatrixPair (controllabilitySquareMatrix fx fμ)
        (fx * controllabilitySquareMatrix fx fu) := by
  rw [isRegularMatrixPair_iff_exists_det_ne_zero]
  refine exists_congr fun a ↦ ?_
  rw [isControllable_zie_iff, add_comm]

end ZIEAndParameterControl

/-! ### 5. Nonlinear Linearization Bridges -/

section LinearizationBridges

/-- Nonlinear linearization bridge for parameter control: if `f : (n_x → ℝ) × ℝ → (n_x → ℝ)` has
Fréchet derivative `(dx, dμ) ↦ fx *ᵥ dx + dμ • fμ` at `(xEq, μEq)`, then the augmented open-loop
vector field `(v, u) ↦ stateParamEquiv n_x (f ((stateParamEquiv n_x).symm v), u 0)` has Fréchet
derivative `(paramControlA fx fμ, paramControlB n_x)`. -/
theorem hasFDerivAt_paramControl_ode {n_x : Type*} [Fintype n_x]
    (f : (n_x → ℝ) × ℝ → (n_x → ℝ))
    (Df : ((n_x → ℝ) × ℝ) →L[ℝ] (n_x → ℝ))
    (fx : Matrix n_x n_x ℝ) (fμ : n_x → ℝ)
    (xEq : n_x → ℝ) (μEq : ℝ) (u₀ : Fin 1 → ℝ)
    (hf : HasFDerivAt f Df (xEq, μEq))
    (hDf : ∀ dx dμ, Df (dx, dμ) = fx *ᵥ dx + dμ • fμ) :
    HasFDerivAt
      (fun p : (n_x ⊕ Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
        stateParamEquiv n_x (f ((stateParamEquiv n_x).symm p.1), p.2 0))
      ((paramControlA fx fμ).mulVecLin.toContinuousLinearMap.coprod
        (paramControlB n_x).mulVecLin.toContinuousLinearMap)
      (stateParamEquiv n_x (xEq, μEq), u₀) := by
  let g₁ : ((n_x ⊕ Fin 1 → ℝ) × (Fin 1 → ℝ)) →L[ℝ] ((n_x → ℝ) × ℝ) :=
    (stateParamEquiv n_x).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.fst ℝ (n_x ⊕ Fin 1 → ℝ) (Fin 1 → ℝ))
  let g₂ : ((n_x ⊕ Fin 1 → ℝ) × (Fin 1 → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
      (ContinuousLinearMap.snd ℝ (n_x ⊕ Fin 1 → ℝ) (Fin 1 → ℝ))
  have hg₁ : HasFDerivAt (fun p : (n_x ⊕ Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
      f ((stateParamEquiv n_x).symm p.1))
      (Df.comp g₁) (stateParamEquiv n_x (xEq, μEq), u₀) := by
    have hf' : HasFDerivAt f Df (g₁ (stateParamEquiv n_x (xEq, μEq), u₀)) := by
      simpa [g₁] using hf
    exact hf'.comp (stateParamEquiv n_x (xEq, μEq), u₀) g₁.hasFDerivAt
  have hcomp : HasFDerivAt
      (fun p : (n_x ⊕ Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
        stateParamEquiv n_x (f ((stateParamEquiv n_x).symm p.1), p.2 0))
      ((stateParamEquiv n_x).toContinuousLinearMap.comp ((Df.comp g₁).prod g₂))
      (stateParamEquiv n_x (xEq, μEq), u₀) :=
    (stateParamEquiv n_x).toContinuousLinearMap.hasFDerivAt.comp
      (stateParamEquiv n_x (xEq, μEq), u₀) (hg₁.prodMk g₂.hasFDerivAt)
  have hderiv :
      (paramControlA fx fμ).mulVecLin.toContinuousLinearMap.coprod
        (paramControlB n_x).mulVecLin.toContinuousLinearMap =
      (stateParamEquiv n_x).toContinuousLinearMap.comp ((Df.comp g₁).prod g₂) := by
    refine ContinuousLinearMap.ext fun ⟨dv, du⟩ ↦ ?_
    ext i
    cases i with
    | inl i =>
      have hsymm : (stateParamEquiv n_x).symm dv = (fun j ↦ dv (Sum.inl j), dv (Sum.inr 0)) := by
        ext j <;> simp
      have hval := congr_fun (hDf (fun j ↦ dv (Sum.inl j)) (dv (Sum.inr 0))) i
      simp only [ContinuousLinearMap.coprod_apply, LinearMap.coe_toContinuousLinearMap',
        Matrix.mulVecLin_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearEquiv.coe_coe, stateParamEquiv_apply_inl, g₁, ContinuousLinearMap.coe_fst']
      rw [hsymm, hval]
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, mul_comm]
    | inr j =>
      simp only [ContinuousLinearMap.coprod_apply, LinearMap.coe_toContinuousLinearMap',
        Matrix.mulVecLin_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearEquiv.coe_coe, stateParamEquiv_apply_inr, g₂,
        ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_snd']
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  rw [hderiv]
  exact hcomp

/-- Nonlinear linearization bridge for zero-in-equilibrium feedback control: if
`f : (n_x → ℝ) × ℝ × ℝ → (n_x → ℝ)` has Fréchet derivative
`(dx, dμ, du) ↦ fx *ᵥ dx + dμ • fμ + du • fu` at `(xEq, μEq, 0)`, then the augmented ZIE
open-loop vector field has Fréchet derivative `(zieA fx fμ, zieB fu a)` at
`(stateParamEquiv n_x (xEq, μEq), 0)`. -/
theorem hasFDerivAt_zie_ode {n_x : Type*} [Fintype n_x]
    (f : (n_x → ℝ) × ℝ × ℝ → (n_x → ℝ))
    (Df : ((n_x → ℝ) × ℝ × ℝ) →L[ℝ] (n_x → ℝ))
    (fx : Matrix n_x n_x ℝ) (fμ fu : n_x → ℝ) (a : ℝ)
    (xEq : n_x → ℝ) (μEq : ℝ)
    (hf : HasFDerivAt f Df (xEq, μEq, 0))
    (hDf : ∀ dx dμ du, Df (dx, dμ, du) = fx *ᵥ dx + dμ • fμ + du • fu) :
    HasFDerivAt
      (fun p : (n_x ⊕ Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
        stateParamEquiv n_x
          (f (((stateParamEquiv n_x).symm p.1).1, ((stateParamEquiv n_x).symm p.1).2, a * p.2 0),
            p.2 0))
      ((zieA fx fμ).mulVecLin.toContinuousLinearMap.coprod
        (zieB fu a).mulVecLin.toContinuousLinearMap)
      (stateParamEquiv n_x (xEq, μEq), 0) := by
  let pSt : ((n_x ⊕ Fin 1 → ℝ) × (Fin 1 → ℝ)) →L[ℝ] ((n_x → ℝ) × ℝ) :=
    (stateParamEquiv n_x).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.fst ℝ (n_x ⊕ Fin 1 → ℝ) (Fin 1 → ℝ))
  let pX : ((n_x ⊕ Fin 1 → ℝ) × (Fin 1 → ℝ)) →L[ℝ] (n_x → ℝ) :=
    (ContinuousLinearMap.fst ℝ (n_x → ℝ) ℝ).comp pSt
  let pμ : ((n_x ⊕ Fin 1 → ℝ) × (Fin 1 → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (n_x → ℝ) ℝ).comp pSt
  let pU : ((n_x ⊕ Fin 1 → ℝ) × (Fin 1 → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
      (ContinuousLinearMap.snd ℝ (n_x ⊕ Fin 1 → ℝ) (Fin 1 → ℝ))
  let g₁ : ((n_x ⊕ Fin 1 → ℝ) × (Fin 1 → ℝ)) →L[ℝ] ((n_x → ℝ) × ℝ × ℝ) :=
    pX.prod (pμ.prod (a • pU))
  have hg₁ : HasFDerivAt
      (fun p : (n_x ⊕ Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
        f (((stateParamEquiv n_x).symm p.1).1, ((stateParamEquiv n_x).symm p.1).2, a * p.2 0))
      (Df.comp g₁) (stateParamEquiv n_x (xEq, μEq), 0) := by
    have hf' : HasFDerivAt f Df (g₁ (stateParamEquiv n_x (xEq, μEq), 0)) := by
      simpa [g₁, pX, pμ, pU, pSt] using hf
    exact hf'.comp (stateParamEquiv n_x (xEq, μEq), 0) g₁.hasFDerivAt
  have hcomp : HasFDerivAt
      (fun p : (n_x ⊕ Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
        stateParamEquiv n_x
          (f (((stateParamEquiv n_x).symm p.1).1, ((stateParamEquiv n_x).symm p.1).2, a * p.2 0),
            p.2 0))
      ((stateParamEquiv n_x).toContinuousLinearMap.comp ((Df.comp g₁).prod pU))
      (stateParamEquiv n_x (xEq, μEq), 0) :=
    (stateParamEquiv n_x).toContinuousLinearMap.hasFDerivAt.comp
      (stateParamEquiv n_x (xEq, μEq), 0) (hg₁.prodMk pU.hasFDerivAt)
  have hderiv :
      (zieA fx fμ).mulVecLin.toContinuousLinearMap.coprod
        (zieB fu a).mulVecLin.toContinuousLinearMap =
      (stateParamEquiv n_x).toContinuousLinearMap.comp ((Df.comp g₁).prod pU) := by
    refine ContinuousLinearMap.ext fun ⟨dv, du⟩ ↦ ?_
    ext i
    cases i with
    | inl i =>
      have hval := congr_fun
        (hDf (fun j ↦ dv (Sum.inl j)) (dv (Sum.inr 0)) (a * du 0)) i
      simp only [ContinuousLinearMap.coprod_apply, LinearMap.coe_toContinuousLinearMap',
        Matrix.mulVecLin_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearEquiv.coe_coe, stateParamEquiv_apply_inl, g₁, pX, pμ, pU, pSt,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      have harg : (((stateParamEquiv n_x).symm dv).1, ((stateParamEquiv n_x).symm dv).2,
          a * du 0) = (fun j ↦ dv (Sum.inl j), dv (Sum.inr 0), a * du 0) := by
        ext j
        · simp
        · simp
        · rfl
      rw [harg, hval]
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, zieA_inl_inl, zieA_inl_inr,
        zieB_inl, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_one]
      ring
    | inr j =>
      simp only [ContinuousLinearMap.coprod_apply, LinearMap.coe_toContinuousLinearMap',
        Matrix.mulVecLin_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearEquiv.coe_coe, stateParamEquiv_apply_inr, pU,
        ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_snd']
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  rw [hderiv]
  exact hcomp

end LinearizationBridges

end Papers.arxiv_2203_02484
