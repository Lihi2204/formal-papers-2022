module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liwei Lu, Zhijun Zeng, Yan Jiang, Yi Zhu,
   Pipi Hu, "Weak Collocation Regression method: fast reveal hidden stochastic dynamics from
   high-dimensional aggregate data", arXiv:2209.02628, https://arxiv.org/abs/2209.02628, DOI:
   https://doi.org/10.1016/j.jcp.2024.112799. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02628.LinearMultistepWCR

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# STRidge Algorithm, WCR Algorithm 1, and Case-1 Signed-Threshold Refutation

Formalization of Algorithm 1 (`alg.WCR`, Section 2.4, `main.tex:514–550`) and Algorithm 2
(`alg:STRidge`, Appendix D, `main.tex:1344–1362`) of Lu, Zeng, Jiang, Zhu, and Hu
(`arXiv:2209.02628`), proved under standard Lean axioms:

- **STRidge with magnitude thresholding (`stridge`)**: active-set support selection
  `stridgeNextSupport` ($|x_j| > \eta$), restricted ridge and OLS subproblems
  (`restrictedRidgeSol`, `restrictedOLSSol`) with unique optimality guarantees
  (`restrictedRidgeSol_isUniqueMinimizer`, `restrictedOLSSol_isUniqueMinimizer`), termination in at
  most $n$ iterations (`stridge_terminates_le_card`), termination invariant
  (`stridge_termination_invariant`), final OLS refit optimality (`stridge_final_ols_optimal`), and
  exact sparse recovery (`stridge_exact_recovery`).
- **Case-1 refutation of the literal signed threshold (`stridgeLiteralSigned`)**: `main.tex:1356`
  prints $S^+ = \{x > \eta\}$ whereas `main.tex:486` and standard STRidge threshold magnitudes
  $|x_j| > \eta$; `stridge_literal_signed_threshold_counterexample` exhibits a full-column-rank 1D
  WCR system with negative drift $\zeta^\star_\mu = -1$ where `stridge` recovers $\zeta^\star$
  exactly while `stridgeLiteralSigned` drops the negative component.
- **WCR Algorithm 1 (`wcrAlgorithm`, `wcrAlgorithmGeneral`)**: exact OLS and sparse STRidge
  recovery (`wcr_exact_recovery`, `wcrAlgorithm_exact_recovery`, `wcr_stridge_exact_recovery`) and
  a mixed-sign joint non-vacuity witness (`wcr_stridge_exact_recovery_nonvacuity`).
-/

public section

namespace Papers.arxiv_2209_02628

open LinearMultistep
open scoped BigOperators Matrix

/-! ### 1. Active-Set Thresholding Supports -/

/-- Active support retained after magnitude thresholding at level $\eta$:
$S^+ = \{j \in S \mid |x_j| > \eta\}$. (Note: `main.tex:1356` prints $\{x > \eta\}$ whereas prose
`main.tex:486` and standard STRidge threshold magnitudes $|x_j| > \eta$.) -/
noncomputable def stridgeNextSupport {n : Type*} (S : Finset n) (x : n → ℝ) (η : ℝ) : Finset n :=
  let _ := Classical.decPred (fun j : n ↦ η < |x j|)
  S.filter fun j ↦ η < |x j|

lemma stridgeNextSupport_def {n : Type*} (S : Finset n) (x : n → ℝ) (η : ℝ) :
    stridgeNextSupport S x η =
      let _ := Classical.decPred (fun j : n ↦ η < |x j|)
      S.filter fun j ↦ η < |x j| := by rfl

@[simp]
lemma mem_stridgeNextSupport_iff {n : Type*} {S : Finset n} {x : n → ℝ} {η : ℝ} {j : n} :
    j ∈ stridgeNextSupport S x η ↔ j ∈ S ∧ η < |x j| := by
  classical
  simp [stridgeNextSupport]

lemma stridgeNextSupport_subset {n : Type*} (S : Finset n) (x : n → ℝ) (η : ℝ) :
    stridgeNextSupport S x η ⊆ S :=
  fun _ hj ↦ (mem_stridgeNextSupport_iff.mp hj).1

/-- Literal signed active support from `alg:STRidge` (`main.tex:1356`):
$S^+ = \{j \in S \mid x_j > \eta\}$ (which omits large negative entries $x_j < -\eta$). -/
noncomputable def stridgeNextSupportSigned {n : Type*} (S : Finset n) (x : n → ℝ) (η : ℝ) :
    Finset n :=
  let _ := Classical.decPred (fun j : n ↦ η < x j)
  S.filter fun j ↦ η < x j

lemma stridgeNextSupportSigned_def {n : Type*} (S : Finset n) (x : n → ℝ) (η : ℝ) :
    stridgeNextSupportSigned S x η =
      let _ := Classical.decPred (fun j : n ↦ η < x j)
      S.filter fun j ↦ η < x j := by rfl

@[simp]
lemma mem_stridgeNextSupportSigned_iff {n : Type*} {S : Finset n} {x : n → ℝ} {η : ℝ} {j : n} :
    j ∈ stridgeNextSupportSigned S x η ↔ j ∈ S ∧ η < x j := by
  classical
  simp [stridgeNextSupportSigned]

lemma stridgeNextSupportSigned_subset {n : Type*} (S : Finset n) (x : n → ℝ) (η : ℝ) :
    stridgeNextSupportSigned S x η ⊆ S :=
  fun _ hj ↦ (mem_stridgeNextSupportSigned_iff.mp hj).1

/-! ### 2. Restricted Ridge and OLS Subproblems -/

/-- Ridge solution restricted to active columns $S$ via `Matrix.tikhonovMatrix`, extended by zero
outside $S$. -/
noncomputable def restrictedRidgeSol {m n : Type*} [Fintype m] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (lam : ℝ) (S : Finset n) : n → ℝ :=
  fun j ↦
    if hj : j ∈ S then
      ((A.submatrix id (fun k : S ↦ (k : n))).tikhonovMatrix lam *ᵥ b) ⟨j, hj⟩
    else 0

lemma restrictedRidgeSol_def {m n : Type*} [Fintype m] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (lam : ℝ) (S : Finset n) :
    restrictedRidgeSol A b lam S = fun j ↦
      if hj : j ∈ S then
        ((A.submatrix id (fun k : S ↦ (k : n))).tikhonovMatrix lam *ᵥ b) ⟨j, hj⟩
      else 0 := by rfl

lemma restrictedRidgeSol_eq_zero_of_not_mem {m n : Type*} [Fintype m] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (lam : ℝ) {S : Finset n} {j : n} (hj : j ∉ S) :
    restrictedRidgeSol A b lam S j = 0 := by simp [restrictedRidgeSol, hj]

/-- On `Finset.univ`, `restrictedRidgeSol` coincides with `A.tikhonovMatrix lam *ᵥ b`. -/
theorem restrictedRidgeSol_univ_eq_tikhonovMatrix_mulVec {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ) (lam : ℝ) :
    restrictedRidgeSol A b lam Finset.univ = A.tikhonovMatrix lam *ᵥ b := by
  let e : (Finset.univ : Finset n) ≃ n :=
    ⟨Subtype.val, fun j ↦ ⟨j, Finset.mem_univ j⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let A₀ := A.submatrix id (fun k : (Finset.univ : Finset n) ↦ (k : n))
  have hmat : A₀ᵀ * A₀ + lam • (1 : Matrix (Finset.univ : Finset n) (Finset.univ : Finset n) ℝ) =
      (Aᵀ * A + lam • (1 : Matrix n n ℝ)).submatrix e e := by
    ext i j
    simp only [Matrix.add_apply, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.smul_apply, smul_eq_mul, id_eq, A₀, e]
    congr 1; by_cases hij : i = j
    · subst hij; simp
    · have hne : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
      simp [hij, hne]
  have hrhs : A₀ᵀ *ᵥ b = fun i ↦ (Aᵀ *ᵥ b) (e i) := by
    ext i; simp [Matrix.mulVec, dotProduct, A₀, e]
  have htik0 : A₀.tikhonovMatrix lam *ᵥ b = (A₀ᵀ * A₀ + lam • 1)⁻¹ *ᵥ (A₀ᵀ *ᵥ b) := by
    rw [Matrix.tikhonovMatrix_def]; simp [Matrix.conjTranspose_eq_transpose_of_trivial,
      ← Matrix.mulVec_mulVec]
  have htikA : A.tikhonovMatrix lam *ᵥ b = (Aᵀ * A + lam • 1)⁻¹ *ᵥ (Aᵀ *ᵥ b) := by
    rw [Matrix.tikhonovMatrix_def]; simp [Matrix.conjTranspose_eq_transpose_of_trivial,
      ← Matrix.mulVec_mulVec]
  ext j
  rw [restrictedRidgeSol_def]; simp only [Finset.mem_univ, ↓reduceDIte]
  change (A₀.tikhonovMatrix lam *ᵥ b) ⟨j, Finset.mem_univ j⟩ = (A.tikhonovMatrix lam *ᵥ b) j
  rw [htik0, htikA, hmat, Matrix.inv_submatrix_equiv, hrhs]
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

/-- For $\lambda > 0$ and any active support $S$, the restriction of `restrictedRidgeSol` to $S$
is the unique global minimizer of the restricted `Matrix.tikhonovObjective`. -/
theorem restrictedRidgeSol_isUniqueMinimizer {m n : Type*} [Fintype m] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) {lam : ℝ} (hlam : 0 < lam) (S : Finset n) (w : S → ℝ) :
    IsMinOn (fun v : S → ℝ ↦ (A.submatrix id (fun k : S ↦ (k : n))).tikhonovObjective
        (WithLp.toLp 2 b) lam (WithLp.toLp 2 v)) Set.univ w ↔
      w = fun k : S ↦ restrictedRidgeSol A b lam S k := by
  have hrestr : (fun k : S ↦ restrictedRidgeSol A b lam S k) =
      (A.submatrix id (fun k : S ↦ (k : n))).tikhonovMatrix lam *ᵥ b := by
    ext k; simp [restrictedRidgeSol_def, k.2]
  rw [hrestr]; exact isMinOn_tikhonovObjective_toLp_iff _ b hlam w

/-- Unregularized OLS refit solution restricted to active columns $S$ via `Matrix.pinv`,
extended by zero outside $S$ (`alg:STRidge`, `main.tex:1361`). -/
noncomputable def restrictedOLSSol {m n : Type*} [Fintype m] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (S : Finset n) : n → ℝ :=
  fun j ↦ if hj : j ∈ S then
    ((A.submatrix id (fun k : S ↦ (k : n))).pinv *ᵥ b) ⟨j, hj⟩ else 0

lemma restrictedOLSSol_def {m n : Type*} [Fintype m] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (S : Finset n) :
    restrictedOLSSol A b S = fun j ↦ if hj : j ∈ S then
      ((A.submatrix id (fun k : S ↦ (k : n))).pinv *ᵥ b) ⟨j, hj⟩ else 0 := by rfl

lemma restrictedOLSSol_eq_zero_of_not_mem {m n : Type*} [Fintype m] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) {S : Finset n} {j : n} (hj : j ∉ S) :
    restrictedOLSSol A b S j = 0 := by simp [restrictedOLSSol, hj]

/-- When $A[:, S]$ has full column rank, the restriction of `restrictedOLSSol A b S` to $S$ is
the unique `Matrix.IsLeastSquaresSol` minimizer for $(A[:, S], b)$. -/
theorem restrictedOLSSol_isUniqueMinimizer {m n : Type*} [Fintype m] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) {S : Finset n}
    (hinj : Function.Injective (A.submatrix id (fun k : S ↦ (k : n))).mulVec) (w : S → ℝ) :
    (A.submatrix id (fun k : S ↦ (k : n))).IsLeastSquaresSol
        (WithLp.toLp 2 b) (WithLp.toLp 2 w) ↔
      w = fun k : S ↦ restrictedOLSSol A b S k := by
  have hrestr : (fun k : S ↦ restrictedOLSSol A b S k) =
      (A.submatrix id (fun k : S ↦ (k : n))).pinv *ᵥ b := by
    ext k; simp [restrictedOLSSol, k.2]
  rw [hrestr]; exact isLeastSquaresSol_toLp_iff_eq_pinv_mulVec _ b hinj w

/-! ### 3. STRidge Algorithm and Literal Signed-Threshold Variant -/

/-- Recursive STRidge ridge-thresholding loop (`main.tex:1355–1360`). -/
noncomputable def stridgeLoop {m n : Type*} [Fintype m] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (lam η : ℝ) (S : Finset n) (x : n → ℝ) :
    Finset n × (n → ℝ) × ℕ :=
  if hne : S.Nonempty then
    let Splus := stridgeNextSupport S x η
    if hsame : Splus.card = S.card then (Splus, x, 1)
    else if hzero : Splus.card = 0 then (∅, 0, 1)
    else
      have hlt : Splus.card < S.card :=
        lt_of_le_of_ne (Finset.card_le_card (stridgeNextSupport_subset S x η)) hsame
      let res := stridgeLoop A b lam η Splus (restrictedRidgeSol A b lam Splus)
      (res.1, res.2.1, res.2.2 + 1)
  else (∅, 0, 0)
termination_by S.card

/-- Full STRidge active-set procedure (`Algorithm 2`, `alg:STRidge`, `main.tex:1348–1362`) with
magnitude thresholding `|x_j| > η` (vs. `main.tex:1356`'s `x > η`) and final unregularized OLS
refit `restrictedOLSSol A b S⁺` when $S^+ \neq \emptyset$ (`main.tex:1361`). -/
noncomputable def stridge {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (lam η : ℝ) : Finset n × (n → ℝ) × ℕ :=
  let loopRes := stridgeLoop A b lam η Finset.univ (A.tikhonovMatrix lam *ᵥ b)
  let xFinal := if loopRes.1.Nonempty then restrictedOLSSol A b loopRes.1 else 0
  (loopRes.1, xFinal, loopRes.2.2)

lemma stridge_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (lam η : ℝ) :
    stridge A b lam η =
      let loopRes := stridgeLoop A b lam η Finset.univ (A.tikhonovMatrix lam *ᵥ b)
      (loopRes.1, if loopRes.1.Nonempty then restrictedOLSSol A b loopRes.1 else 0,
        loopRes.2.2) := by rfl

/-- Loop specification for `stridgeLoop`: iteration count $\le |S|$, support containment,
empty or fixed ridge support, and agreement with `restrictedRidgeSol` on the final support. -/
theorem stridgeLoop_spec {m n : Type*} [Fintype m] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (lam η : ℝ) (S : Finset n) (x : n → ℝ) :
    let res := stridgeLoop A b lam η S x
    res.2.2 ≤ S.card ∧ res.1 ⊆ S ∧
      (res.1 = ∅ ∨
        ((stridgeNextSupport res.1 res.2.1 η).card = res.1.card ∧
          ∀ j ∈ res.1, η < |res.2.1 j|)) ∧
      (x = restrictedRidgeSol A b lam S →
        res.1 = ∅ ∨ res.2.1 = restrictedRidgeSol A b lam res.1) := by
  induction hk : S.card using Nat.strong_induction_on generalizing S x with
  | ind k ih =>
    subst hk; dsimp only; rw [stridgeLoop]
    split_ifs with hne
    · dsimp only
      split_ifs with hsame hzero
      · dsimp only
        have heq : stridgeNextSupport S x η = S :=
          Finset.eq_of_subset_of_card_le (stridgeNextSupport_subset S x η) hsame.ge
        refine ⟨Finset.card_pos.mpr hne, stridgeNextSupport_subset S x η,
          Or.inr ⟨by simp [heq], fun j hj ↦ (mem_stridgeNextSupport_iff.mp hj).2⟩,
          fun hx ↦ Or.inr (by rw [heq, hx])⟩
      · exact ⟨Finset.card_pos.mpr hne, Finset.empty_subset S, Or.inl rfl, fun _ ↦ Or.inl rfl⟩
      · have hlt : (stridgeNextSupport S x η).card < S.card :=
          lt_of_le_of_ne (Finset.card_le_card (stridgeNextSupport_subset S x η)) hsame
        have hrec := ih (stridgeNextSupport S x η).card hlt (stridgeNextSupport S x η)
          (restrictedRidgeSol A b lam (stridgeNextSupport S x η)) rfl
        dsimp only at hrec ⊢
        refine ⟨by have := hrec.1; omega,
          hrec.2.1.trans (stridgeNextSupport_subset S x η), hrec.2.2.1, fun _ ↦ hrec.2.2.2 rfl⟩
    · exact ⟨Nat.zero_le _, Finset.empty_subset S, Or.inl rfl, fun _ ↦ Or.inl rfl⟩

/-- STRidge terminates in at most $n = |n|$ iterations. -/
theorem stridge_terminates_le_card {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (lam η : ℝ) :
    (stridge A b lam η).2.2 ≤ Fintype.card n := by
  rw [stridge_def]
  simpa [Finset.card_univ] using
    (stridgeLoop_spec A b lam η Finset.univ (A.tikhonovMatrix lam *ᵥ b)).1

/-- At termination of STRidge (`alg:STRidge`, using magnitude thresholding `|x_j| > η` vs.
`main.tex:1356`'s `x > η`), either `S⁺ = ∅` and `x_final = 0`, or the final pre-OLS ridge iterate
`restrictedRidgeSol A b lam S⁺` fixes the active support (`|(S⁺)'| = |S⁺|`). -/
theorem stridge_termination_invariant {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (lam η : ℝ) :
    let res := stridge A b lam η
    (res.1 = ∅ ∧ res.2.1 = 0) ∨
      ((stridgeNextSupport res.1 (restrictedRidgeSol A b lam res.1) η).card = res.1.card ∧
        ∀ j ∈ res.1, η < |restrictedRidgeSol A b lam res.1 j|) := by
  rw [stridge_def]; dsimp only
  have hspec := stridgeLoop_spec A b lam η Finset.univ (A.tikhonovMatrix lam *ᵥ b)
  dsimp only at hspec
  rcases hspec.2.2.1 with hemp | ⟨hcard, hgt⟩
  · exact Or.inl ⟨hemp, by simp [hemp]⟩
  · rcases hspec.2.2.2 (restrictedRidgeSol_univ_eq_tikhonovMatrix_mulVec A b lam).symm with
        hemp | hvec
    · exact Or.inl ⟨hemp, by simp [hemp]⟩
    · exact Or.inr ⟨hvec ▸ hcard, fun j hj ↦ hvec ▸ hgt j hj⟩

/-- Entries returned by `stridge` always vanish outside the returned support `res.1`. -/
theorem stridge_eq_zero_of_not_mem {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (lam η : ℝ) {j : n}
    (hj : j ∉ (stridge A b lam η).1) :
    (stridge A b lam η).2.1 j = 0 := by
  rw [stridge_def]; dsimp only
  split_ifs <;> [exact restrictedOLSSol_eq_zero_of_not_mem A b hj; rfl]

/-- Final unregularized OLS refit optimality (`alg:STRidge`, `main.tex:1361`): whenever
`S_out = (stridge A b lam η).1` is nonempty and `A[:, S_out]` has full column rank, the returned
vector vanishes outside `S_out` and its restriction is the unique `Matrix.IsLeastSquaresSol`
minimizer for $(A[:, S_{\mathrm{out}}], b)$. -/
theorem stridge_final_ols_optimal {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (lam η : ℝ)
    (hne : (stridge A b lam η).1.Nonempty)
    (hinj : Function.Injective
      (A.submatrix id (fun k : (stridge A b lam η).1 ↦ (k : n))).mulVec) :
    (∀ j, j ∉ (stridge A b lam η).1 → (stridge A b lam η).2.1 j = 0) ∧
      ∀ w : (stridge A b lam η).1 → ℝ,
        (A.submatrix id (fun k : (stridge A b lam η).1 ↦ (k : n))).IsLeastSquaresSol
            (WithLp.toLp 2 b) (WithLp.toLp 2 w) ↔
          w = fun k : (stridge A b lam η).1 ↦ (stridge A b lam η).2.1 k := by
  refine ⟨fun j hj ↦ stridge_eq_zero_of_not_mem A b lam η hj, fun w ↦ ?_⟩
  have hx : (stridge A b lam η).2.1 = restrictedOLSSol A b (stridge A b lam η).1 := by
    rw [stridge_def]; dsimp only; exact ite_eq_left_iff.mpr fun h ↦ absurd hne h
  rw [hx]; exact restrictedOLSSol_isUniqueMinimizer A b hinj w

private lemma submatrix_mulVec_injective_of_mulVec_injective {m n : Type*}
    [Fintype n] {A : Matrix m n ℝ} (hA : Function.Injective A.mulVec)
    (S : Finset n) :
    Function.Injective (A.submatrix id (fun k : S ↦ (k : n))).mulVec := by
  classical
  intro u v huv
  let u' : n → ℝ := fun j ↦ if hj : j ∈ S then u ⟨j, hj⟩ else 0
  let v' : n → ℝ := fun j ↦ if hj : j ∈ S then v ⟨j, hj⟩ else 0
  have hsum_sub : ∀ (w : S → ℝ) (w' : n → ℝ)
      (hw : ∀ j, w' j = if hj : j ∈ S then w ⟨j, hj⟩ else 0) (i : m),
      (A.submatrix id (fun k : S ↦ (k : n)) *ᵥ w) i = (A *ᵥ w') i := fun w w' hw i ↦ by
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
    have hs1 : ∑ x : S, A i x.1 * w x = ∑ x ∈ S, A i x * w' x := by
      rw [← Finset.sum_coe_sort S (fun x ↦ A i x * w' x)]
      exact Finset.sum_congr rfl fun x _ ↦ by simp [hw x.1, x.2]
    exact hs1.trans (Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦ by simp [hw x, hx])
  have hu' : A *ᵥ u' = A.submatrix id (fun k : S ↦ (k : n)) *ᵥ u :=
    funext fun i ↦ (hsum_sub u u' (fun _ ↦ rfl) i).symm
  have hv' : A *ᵥ v' = A.submatrix id (fun k : S ↦ (k : n)) *ᵥ v :=
    funext fun i ↦ (hsum_sub v v' (fun _ ↦ rfl) i).symm
  have heq : u' = v' := hA (hu'.trans (huv.trans hv'.symm))
  ext k; have hk := congrFun heq k.1; simpa [u', v', k.2] using hk

private lemma stridgeLoop_preserves_support {m n : Type*} [Fintype m] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (lam η : ℝ) (Sstar : Finset n)
    (hkeep : ∀ S' : Finset n, Sstar ⊆ S' →
      ∀ j ∈ Sstar, η < |restrictedRidgeSol A b lam S' j|)
    (S : Finset n) (x : n → ℝ) (hsub : Sstar ⊆ S) (hx : x = restrictedRidgeSol A b lam S) :
    Sstar ⊆ (stridgeLoop A b lam η S x).1 := by
  induction hk : S.card using Nat.strong_induction_on generalizing S x with
  | ind k ih =>
    subst hk; rw [stridgeLoop]
    split_ifs with hne
    · have hSplus : Sstar ⊆ stridgeNextSupport S x η := fun j hj ↦ by
        rw [mem_stridgeNextSupport_iff]; exact ⟨hsub hj, hx ▸ hkeep S hsub j hj⟩
      dsimp only; split_ifs with hsame hzero
      · exact hSplus
      · have h0 : stridgeNextSupport S x η = ∅ := Finset.card_eq_zero.mp hzero
        rwa [h0] at hSplus
      · have hlt : (stridgeNextSupport S x η).card < S.card :=
          lt_of_le_of_ne (Finset.card_le_card (stridgeNextSupport_subset S x η)) hsame
        exact ih (stridgeNextSupport S x η).card hlt (stridgeNextSupport S x η)
          (restrictedRidgeSol A b lam (stridgeNextSupport S x η)) hSplus rfl rfl
    · have hemp : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      rwa [hemp] at hsub

/-- Exact sparse recovery for `stridge`: if $A \boldsymbol{\zeta}^\star = \mathbf{b}$, $A$ has
full column rank, and every nonzero entry of $\boldsymbol{\zeta}^\star$ exceeds $\eta$ in
magnitude along ridge steps on supersets of $\mathrm{supp}(\boldsymbol{\zeta}^\star)$, then
`stridge` retains $\mathrm{supp}(\boldsymbol{\zeta}^\star)$ and recovers
$\boldsymbol{\zeta}^\star$ exactly. -/
theorem stridge_exact_recovery {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (lam η : ℝ) (ζstar : n → ℝ)
    (hsol : A *ᵥ ζstar = b) (hinj : Function.Injective A.mulVec)
    (hkeep : ∀ S' : Finset n, (Finset.univ.filter fun j ↦ ζstar j ≠ 0) ⊆ S' →
      ∀ j ∈ Finset.univ.filter (fun j ↦ ζstar j ≠ 0),
        η < |restrictedRidgeSol A b lam S' j|) :
    (Finset.univ.filter fun j ↦ ζstar j ≠ 0) ⊆ (stridge A b lam η).1 ∧
      (stridge A b lam η).2.1 = ζstar := by
  let Sstar := Finset.univ.filter fun j ↦ ζstar j ≠ 0
  have hsub : Sstar ⊆ (stridge A b lam η).1 := by
    rw [stridge_def]
    exact stridgeLoop_preserves_support A b lam η Sstar hkeep Finset.univ
      (A.tikhonovMatrix lam *ᵥ b) (Finset.subset_univ Sstar)
      (restrictedRidgeSol_univ_eq_tikhonovMatrix_mulVec A b lam).symm
  refine ⟨hsub, ?_⟩
  by_cases hne : (stridge A b lam η).1.Nonempty
  · let S_out := (stridge A b lam η).1
    have hsub_inj := submatrix_mulVec_injective_of_mulVec_injective hinj S_out
    have hvan : ∀ j, j ∉ S_out → ζstar j = 0 := fun j hj ↦ by
      by_contra hnz; exact hj (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnz⟩))
    let wstar : S_out → ℝ := fun k ↦ ζstar k.1
    have hwstar_eq : (A.submatrix id (fun k : S_out ↦ (k : n))) *ᵥ wstar = b := by
      rw [← hsol]; ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, wstar]
      calc ∑ k : S_out, A i k.1 * ζstar k.1
          = ∑ x ∈ S_out, A i x * ζstar x := Finset.sum_coe_sort S_out (fun x ↦ A i x * ζstar x)
        _ = ∑ x : n, A i x * ζstar x :=
            Finset.sum_subset (Finset.subset_univ S_out) fun j _ hj ↦ by rw [hvan j hj, mul_zero]
    have hls_w : (A.submatrix id (fun k : S_out ↦ (k : n))).IsLeastSquaresSol
        (WithLp.toLp 2 b) (WithLp.toLp 2 wstar) :=
      Matrix.isLeastSquaresSol_of_toEuclideanLin_eq (by
        ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, hwstar_eq])
    have hw_eq := ((stridge_final_ols_optimal A b lam η hne hsub_inj).2 wstar).mp hls_w
    ext j; by_cases hj : j ∈ S_out
    · exact (congrFun hw_eq ⟨j, hj⟩).symm
    · rw [stridge_eq_zero_of_not_mem A b lam η hj, hvan j hj]
  · have hemp : (stridge A b lam η).1 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hzero : (stridge A b lam η).2.1 = 0 := by
      rw [stridge_def]; dsimp only; exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
    rw [hzero]; ext j; by_contra hnz
    have hj' := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ j, Ne.symm hnz⟩)
    rw [hemp] at hj'; exact Finset.notMem_empty j hj'

/-- Recursive STRidge ridge-thresholding loop using the literal signed threshold
`stridgeNextSupportSigned` ($S^+ = \{x > \eta\}$, `main.tex:1356`). -/
noncomputable def stridgeLoopSigned {m n : Type*} [Fintype m] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (lam η : ℝ) (S : Finset n) (x : n → ℝ) :
    Finset n × (n → ℝ) × ℕ :=
  if hne : S.Nonempty then
    let Splus := stridgeNextSupportSigned S x η
    if hsame : Splus.card = S.card then (Splus, x, 1)
    else if hzero : Splus.card = 0 then (∅, 0, 1)
    else
      have hlt : Splus.card < S.card :=
        lt_of_le_of_ne (Finset.card_le_card (stridgeNextSupportSigned_subset S x η)) hsame
      let res := stridgeLoopSigned A b lam η Splus (restrictedRidgeSol A b lam Splus)
      (res.1, res.2.1, res.2.2 + 1)
  else (∅, 0, 0)
termination_by S.card

/-- Literal signed-threshold STRidge procedure (`alg:STRidge`, `main.tex:1348–1362`) using
$S^+ = \{x > \eta\}$ (`main.tex:1356`) instead of $|x| > \eta$, followed by OLS refit on $S^+$
when $S^+ \neq \emptyset$. -/
noncomputable def stridgeLiteralSigned {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (lam η : ℝ) : Finset n × (n → ℝ) × ℕ :=
  let loopRes := stridgeLoopSigned A b lam η Finset.univ (A.tikhonovMatrix lam *ᵥ b)
  let xFinal := if loopRes.1.Nonempty then restrictedOLSSol A b loopRes.1 else 0
  (loopRes.1, xFinal, loopRes.2.2)

lemma stridgeLiteralSigned_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (lam η : ℝ) :
    stridgeLiteralSigned A b lam η =
      let loopRes := stridgeLoopSigned A b lam η Finset.univ (A.tikhonovMatrix lam *ᵥ b)
      (loopRes.1, if loopRes.1.Nonempty then restrictedOLSSol A b loopRes.1 else 0,
        loopRes.2.2) := by rfl

/-- Loop specification for `stridgeLoopSigned`: iteration count $\le |S|$, support containment,
empty or fixed signed ridge support, and agreement with `restrictedRidgeSol` on the final
support. -/
theorem stridgeLoopSigned_spec {m n : Type*} [Fintype m] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (lam η : ℝ) (S : Finset n) (x : n → ℝ) :
    let res := stridgeLoopSigned A b lam η S x
    res.2.2 ≤ S.card ∧ res.1 ⊆ S ∧
      (res.1 = ∅ ∨
        ((stridgeNextSupportSigned res.1 res.2.1 η).card = res.1.card ∧
          ∀ j ∈ res.1, η < res.2.1 j)) ∧
      (x = restrictedRidgeSol A b lam S →
        res.1 = ∅ ∨ res.2.1 = restrictedRidgeSol A b lam res.1) := by
  induction hk : S.card using Nat.strong_induction_on generalizing S x with
  | ind k ih =>
    subst hk; dsimp only; rw [stridgeLoopSigned]
    split_ifs with hne
    · dsimp only
      split_ifs with hsame hzero
      · dsimp only
        have heq : stridgeNextSupportSigned S x η = S :=
          Finset.eq_of_subset_of_card_le (stridgeNextSupportSigned_subset S x η) hsame.ge
        refine ⟨Finset.card_pos.mpr hne, stridgeNextSupportSigned_subset S x η,
          Or.inr ⟨by simp [heq], fun j hj ↦ (mem_stridgeNextSupportSigned_iff.mp hj).2⟩,
          fun hx ↦ Or.inr (by rw [heq, hx])⟩
      · exact ⟨Finset.card_pos.mpr hne, Finset.empty_subset S, Or.inl rfl, fun _ ↦ Or.inl rfl⟩
      · have hlt : (stridgeNextSupportSigned S x η).card < S.card :=
          lt_of_le_of_ne (Finset.card_le_card (stridgeNextSupportSigned_subset S x η)) hsame
        have hrec := ih (stridgeNextSupportSigned S x η).card hlt
          (stridgeNextSupportSigned S x η)
          (restrictedRidgeSol A b lam (stridgeNextSupportSigned S x η)) rfl
        dsimp only at hrec ⊢
        refine ⟨by have := hrec.1; omega,
          hrec.2.1.trans (stridgeNextSupportSigned_subset S x η), hrec.2.2.1,
          fun _ ↦ hrec.2.2.2 rfl⟩
    · exact ⟨Nat.zero_le _, Finset.empty_subset S, Or.inl rfl, fun _ ↦ Or.inl rfl⟩

/-- Entries returned by `stridgeLiteralSigned` always vanish outside the returned support
`res.1`. -/
theorem stridgeLiteralSigned_eq_zero_of_not_mem {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ) (lam η : ℝ) {j : n}
    (hj : j ∉ (stridgeLiteralSigned A b lam η).1) :
    (stridgeLiteralSigned A b lam η).2.1 j = 0 := by
  rw [stridgeLiteralSigned_def]; dsimp only
  split_ifs <;> [exact restrictedOLSSol_eq_zero_of_not_mem A b hj; rfl]

/-! ### 4. Section 2.4 / Algorithm 1 (`alg.WCR`): Weak Collocation Regression Algorithm -/

/-- Default unit Gaussian bandwidth $\boldsymbol{\gamma}_m = (1, \dots, 1)$ (`main.tex:519`). -/
def wcrDefaultGamma (Mtest d : ℕ) : Fin Mtest → Fin d → ℝ := fun _ _ ↦ 1

/-- Output record of the Weak Collocation Regression (`WCR`) algorithm (`Algorithm 1`,
`alg.WCR`, `main.tex:514–550`), with every field value-coupled to the inputs `(M, Λ, samples,
ψ, Δt, lam, η)`. -/
@[ext] structure WCRResult {d b k L N Mtest : ℕ}
    (M : LinearMultistep k) (Λ : Fin b → (Fin d → ℝ) → ℝ)
    (samples : Fin L → Fin N → Fin d → ℝ) (ψ : Fin Mtest → (Fin d → ℝ) → ℝ)
    (Δt lam η : ℝ) where
  /-- Stacked weak collocation design matrix $\tilde{A} = (A_1^T, \dots, A_M^T)^T$. -/
  stackedA : Matrix (Fin Mtest × Fin (L - k)) (CoeffIdx d b) ℝ
  /-- Stacked weak collocation right-hand side vector $\tilde{\mathbf{y}}$. -/
  stackedB : Fin Mtest × Fin (L - k) → ℝ
  /-- Ordinary least-squares coefficient estimate $\mathbf{A}^\dagger \tilde{\mathbf{y}}$. -/
  zetaOLS : CoeffIdx d b → ℝ
  /-- Active dictionary support selected by `STRidge` hard-thresholding. -/
  activeSupport : Finset (CoeffIdx d b)
  /-- Sparse regression coefficient vector $\boldsymbol{\zeta}$ produced by `STRidge`. -/
  zetaSparse : CoeffIdx d b → ℝ
  /-- Number of `STRidge` thresholding iterations executed. -/
  stridgeSteps : ℕ
  /-- Reconstructed drift vector field $\boldsymbol{\mu}(\mathbf{x})$. -/
  drift : (Fin d → ℝ) → Fin d → ℝ
  /-- Reconstructed diffusion matrix field $D(\mathbf{x})$. -/
  diffusion : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ
  /-- Coupling invariant for `stackedA`. -/
  stackedA_eq : stackedA = stackedMatrix M Λ samples ψ
  /-- Coupling invariant for `stackedB`. -/
  stackedB_eq : stackedB = stackedRhs M samples ψ Δt
  /-- Coupling invariant for `zetaOLS`. -/
  zetaOLS_eq : zetaOLS = stackedA.pinv *ᵥ stackedB
  /-- Coupling invariant for `STRidge` outputs. -/
  stridge_eq : (activeSupport, zetaSparse, stridgeSteps) = stridge stackedA stackedB lam η
  /-- Coupling invariant for reconstructed drift. -/
  drift_eq : drift = evalDrift Λ zetaSparse
  /-- Coupling invariant for reconstructed diffusion. -/
  diffusion_eq : diffusion = evalDiffusion Λ zetaSparse

/-- General Weak Collocation Regression (`WCR`) procedure for a test-function family `ψ`. -/
noncomputable def wcrAlgorithmGeneral {d b k L N Mtest : ℕ} (M : LinearMultistep k)
    (Λ : Fin b → (Fin d → ℝ) → ℝ) (samples : Fin L → Fin N → Fin d → ℝ)
    (ψ : Fin Mtest → (Fin d → ℝ) → ℝ) (Δt lam η : ℝ) :
    WCRResult M Λ samples ψ Δt lam η :=
  let A := stackedMatrix M Λ samples ψ; let rhs := stackedRhs M samples ψ Δt
  let sres := stridge A rhs lam η
  ⟨A, rhs, A.pinv *ᵥ rhs, sres.1, sres.2.1, sres.2.2,
    evalDrift Λ sres.2.1, evalDiffusion Λ sres.2.1, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Algorithm 1 (`alg.WCR`, `main.tex:514–550`) with Gaussian test kernels. -/
noncomputable def wcrAlgorithm {d b k L N Mtest : ℕ} (M : LinearMultistep k)
    (Λ : Fin b → (Fin d → ℝ) → ℝ) (samples : Fin L → Fin N → Fin d → ℝ)
    (ρ γ : Fin Mtest → Fin d → ℝ) (Δt lam η : ℝ) :
    WCRResult M Λ samples (fun m ↦ gaussianKernel (ρ m) (γ m)) Δt lam η :=
  wcrAlgorithmGeneral M Λ samples (fun m ↦ gaussianKernel (ρ m) (γ m)) Δt lam η

lemma wcrAlgorithm_def {d b k L N Mtest : ℕ} (M : LinearMultistep k)
    (Λ : Fin b → (Fin d → ℝ) → ℝ) (samples : Fin L → Fin N → Fin d → ℝ)
    (ρ γ : Fin Mtest → Fin d → ℝ) (Δt lam η : ℝ) :
    wcrAlgorithm M Λ samples ρ γ Δt lam η =
      wcrAlgorithmGeneral M Λ samples (fun m ↦ gaussianKernel (ρ m) (γ m)) Δt lam η := by rfl

@[simp] lemma wcrAlgorithmGeneral_zetaOLS {d b k L N Mtest : ℕ} (M : LinearMultistep k)
    (Λ : Fin b → (Fin d → ℝ) → ℝ) (samples : Fin L → Fin N → Fin d → ℝ)
    (ψ : Fin Mtest → (Fin d → ℝ) → ℝ) (Δt lam η : ℝ) :
    (wcrAlgorithmGeneral M Λ samples ψ Δt lam η).zetaOLS =
      (stackedMatrix M Λ samples ψ).pinv *ᵥ stackedRhs M samples ψ Δt := by rfl

@[simp] lemma wcrAlgorithmGeneral_zetaSparse {d b k L N Mtest : ℕ} (M : LinearMultistep k)
    (Λ : Fin b → (Fin d → ℝ) → ℝ) (samples : Fin L → Fin N → Fin d → ℝ)
    (ψ : Fin Mtest → (Fin d → ℝ) → ℝ) (Δt lam η : ℝ) :
    (wcrAlgorithmGeneral M Λ samples ψ Δt lam η).zetaSparse =
      (stridge (stackedMatrix M Λ samples ψ) (stackedRhs M samples ψ Δt) lam η).2.1 := by rfl

/-- Exact OLS recovery for WCR: when `stackedMatrix M Λ samples ψ *ᵥ ζstar = stackedRhs M samples
ψ Δt` and `stackedMatrix` has full column rank, `A.pinv *ᵥ b = ζstar`. -/
theorem wcr_exact_recovery {d b k L N Mtest : ℕ} (M : LinearMultistep k)
    (Λ : Fin b → (Fin d → ℝ) → ℝ) (samples : Fin L → Fin N → Fin d → ℝ)
    (ψ : Fin Mtest → (Fin d → ℝ) → ℝ) (Δt : ℝ) (ζstar : CoeffIdx d b → ℝ)
    (hres : (stackedMatrix M Λ samples ψ).mulVec ζstar = stackedRhs M samples ψ Δt)
    (hinj : Function.Injective (stackedMatrix M Λ samples ψ).mulVec) :
    (stackedMatrix M Λ samples ψ).pinv *ᵥ stackedRhs M samples ψ Δt = ζstar := by
  rw [← hres, Matrix.mulVec_mulVec, pinv_mul_self_of_mulVec_injective hinj, Matrix.one_mulVec]

/-- Exact OLS recovery for `wcrAlgorithm` under zero discrete residual and full column rank. -/
theorem wcrAlgorithm_exact_recovery {d b k L N Mtest : ℕ} (M : LinearMultistep k)
    (Λ : Fin b → (Fin d → ℝ) → ℝ) (samples : Fin L → Fin N → Fin d → ℝ)
    (ρ γ : Fin Mtest → Fin d → ℝ) (Δt lam η : ℝ) (ζstar : CoeffIdx d b → ℝ)
    (hres : (stackedMatrix M Λ samples (fun m ↦ gaussianKernel (ρ m) (γ m))).mulVec ζstar =
      stackedRhs M samples (fun m ↦ gaussianKernel (ρ m) (γ m)) Δt)
    (hinj : Function.Injective
      (stackedMatrix M Λ samples (fun m ↦ gaussianKernel (ρ m) (γ m))).mulVec) :
    (wcrAlgorithm M Λ samples ρ γ Δt lam η).zetaOLS = ζstar :=
  wcr_exact_recovery M Λ samples (fun m ↦ gaussianKernel (ρ m) (γ m)) Δt ζstar hres hinj

/-- Exact sparse STRidge recovery for WCR (`alg.WCR` + `alg:STRidge`): under zero residual,
full column rank, and preservation of true nonzero entries above `η` along supersets of
`supp(ζstar)`, `wcrAlgorithmGeneral` recovers `ζstar`, `evalDrift Λ ζstar`, and
`evalDiffusion Λ ζstar`. -/
theorem wcr_stridge_exact_recovery {d b k L N Mtest : ℕ} (M : LinearMultistep k)
    (Λ : Fin b → (Fin d → ℝ) → ℝ) (samples : Fin L → Fin N → Fin d → ℝ)
    (ψ : Fin Mtest → (Fin d → ℝ) → ℝ) (Δt lam η : ℝ) (ζstar : CoeffIdx d b → ℝ)
    (hres : (stackedMatrix M Λ samples ψ).mulVec ζstar = stackedRhs M samples ψ Δt)
    (hinj : Function.Injective (stackedMatrix M Λ samples ψ).mulVec)
    (hkeep : ∀ S' : Finset (CoeffIdx d b),
      (Finset.univ.filter fun j ↦ ζstar j ≠ 0) ⊆ S' →
        ∀ j ∈ Finset.univ.filter (fun j ↦ ζstar j ≠ 0),
          η < |restrictedRidgeSol (stackedMatrix M Λ samples ψ)
            (stackedRhs M samples ψ Δt) lam S' j|) :
    let res := wcrAlgorithmGeneral M Λ samples ψ Δt lam η
    res.zetaOLS = ζstar ∧ res.zetaSparse = ζstar ∧
      res.drift = evalDrift Λ ζstar ∧ res.diffusion = evalDiffusion Λ ζstar := by
  have hols := wcr_exact_recovery M Λ samples ψ Δt ζstar hres hinj
  have hstr := (stridge_exact_recovery (stackedMatrix M Λ samples ψ)
    (stackedRhs M samples ψ Δt) lam η ζstar hres hinj hkeep).2
  dsimp only; refine ⟨hols, hstr, ?_, ?_⟩ <;> simp [wcrAlgorithmGeneral, hstr]

/-! ### 5. Case-1 Refutation of Literal Signed Threshold and Mixed-Sign Non-Vacuity Witness -/

/-- Case-1 refutation of the literal signed thresholding $S^+ = \{x > \eta\}$ printed in
`alg:STRidge` (`main.tex:1356`): on a concrete full-column-rank 1D WCR system with exact mixed-sign
solution $\boldsymbol{\zeta}^\star = (-1, 4)$ ($A \boldsymbol{\zeta}^\star = \mathbf{b}$,
$A = I_2$, $\lambda = 1$, $\eta = 1/4$) whose ridge iterates satisfy
$|x_j| \ge 1/2 > \eta$ on all supersets of $\mathrm{supp}(\boldsymbol{\zeta}^\star)$, the
magnitude-thresholded repair `stridge` recovers $\boldsymbol{\zeta}^\star$ exactly whereas
`stridgeLiteralSigned` drops the negative drift component `(Sum.inl (0, 0))` to `0`. -/
theorem stridge_literal_signed_threshold_counterexample :
    let M : LinearMultistep 1 := bdf1; let Λ : Fin 1 → (Fin 1 → ℝ) → ℝ := fun _ _ ↦ 1
    let samples : Fin 2 → Fin 2 → Fin 1 → ℝ :=
      fun l n _ ↦ if l = 0 then 1 else if n = 0 then -3 else 3
    let ψ : Fin 2 → (Fin 1 → ℝ) → ℝ :=
      fun m x ↦ if m = 0 then x 0 else (1 / 2 : ℝ) * (x 0) ^ 2
    let Δt : ℝ := 1; let lam : ℝ := 1; let η : ℝ := 1 / 4
    let ζstar : CoeffIdx 1 1 → ℝ := Sum.elim (fun _ ↦ -1) (fun _ ↦ 4)
    let A := stackedMatrix M Λ samples ψ; let rhs := stackedRhs M samples ψ Δt
    0 < lam ∧ 0 < η ∧ A *ᵥ ζstar = rhs ∧ Function.Injective A.mulVec ∧
      (∀ S' : Finset (CoeffIdx 1 1), (Finset.univ.filter fun j ↦ ζstar j ≠ 0) ⊆ S' →
        ∀ j ∈ Finset.univ.filter (fun j ↦ ζstar j ≠ 0),
          η < |restrictedRidgeSol A rhs lam S' j|) ∧
      (stridge A rhs lam η).2.1 = ζstar ∧
      (stridgeLiteralSigned A rhs lam η).2.1 (Sum.inl (0, 0)) = 0 ∧
      ζstar (Sum.inl (0, 0)) = -1 ∧
      (stridgeLiteralSigned A rhs lam η).2.1 ≠ ζstar := by
  intro M Λ samples ψ Δt lam η ζstar A rhs
  have hM : M = ⟨![-1, 1], ![0, 1]⟩ := rfl
  have hψ0p : ProbabilityTheory.coordPartial (0 : Fin 1) (ψ 0) = fun _ ↦ 1 := funext fun x ↦ by
    change ProbabilityTheory.coordPartial 0 (fun y : Fin 1 → ℝ ↦ y 0) x = 1; simp
  have hψ1p : ProbabilityTheory.coordPartial (0 : Fin 1) (ψ 1) = fun x ↦ x 0 := funext fun x ↦ by
    change ProbabilityTheory.coordPartial 0 (fun y : Fin 1 → ℝ ↦ (1 / 2 : ℝ) * (y 0) ^ 2) x = x 0
    rw [ProbabilityTheory.coordPartial_eq_deriv_update,
      show (fun t : ℝ ↦ (1 / 2 : ℝ) * (Function.update x 0 t 0) ^ 2) =
        fun t ↦ (1 / 2 : ℝ) * (t * t) by ext t; simp [sq]]
    exact (((hasDerivAt_id (x 0)).mul (hasDerivAt_id (x 0))).const_mul (1 / 2 : ℝ)).congr_deriv
      (by simp; ring) |>.deriv
  have hAeq (m : Fin 2) (c : CoeffIdx 1 1) : A (m, 0) c = (2 : ℝ)⁻¹ *
      (basisTestFeature Λ (ψ m) c (samples 1 0) + basisTestFeature Λ (ψ m) c (samples 1 1)) := by
    simp [A, stackedMatrix_apply, lmmBlockMatrix_apply, hM, Fin.sum_univ_two,
      snapshotMatrix_apply, empiricalAvg_apply]
  have hAmv0 (v : CoeffIdx 1 1 → ℝ) : (A *ᵥ v) (0, 0) = v (Sum.inl (0, 0)) := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, hAeq, Λ, hψ0p]
    norm_num
  have hAmv1 (v : CoeffIdx 1 1 → ℝ) : (A *ᵥ v) (1, 0) = v (Sum.inr (0, 0, 0)) := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, hAeq, Λ, hψ1p,
      samples]; norm_num
  have hinj : Function.Injective A.mulVec := fun u v huv ↦ by
    ext c; rcases c with ⟨i, j⟩ | ⟨r, s, q⟩
    · simp only [Fin.eq_zero i, Fin.eq_zero j]; simpa [hAmv0] using congrFun huv (0, 0)
    · simp only [Fin.eq_zero r, Fin.eq_zero s, Fin.eq_zero q]
      simpa [hAmv1] using congrFun huv (1, 0)
  have hrhs0 : rhs (0, 0) = -1 := by
    simp [rhs, stackedRhs_apply, hM, Δt, Fin.sum_univ_two, empiricalAvg_apply, ψ, samples]
  have hrhs1 : rhs (1, 0) = 4 := by
    simp [rhs, stackedRhs_apply, hM, Δt, Fin.sum_univ_two, empiricalAvg_apply, ψ, samples]; norm_num
  have hres : A *ᵥ ζstar = rhs := by
    ext ⟨m, i⟩; rw [Fin.eq_zero i]
    rcases m with ⟨_ | _ | m, hm⟩
    · simpa [hrhs0, ζstar] using hAmv0 ζstar
    · simpa [hrhs1, ζstar] using hAmv1 ζstar
    · omega
  let w : CoeffIdx 1 1 → ℝ := Sum.elim (fun _ ↦ -1 / 2) (fun _ ↦ 2)
  have htik : A.tikhonovMatrix lam *ᵥ rhs = w := by
    symm; rw [← isMinOn_sum_sq_add_mul_sum_sq_iff_eq_tikhonovMatrix_mulVec A rhs
      (by norm_num : (0 : ℝ) < lam) w]; intro v _
    have hsm (f : Fin 2 × Fin (2 - 1) → ℝ) : ∑ r, f r = f (0, 0) + f (1, 0) := by
      simp [Fintype.sum_prod_type, Fin.sum_univ_two]
    have hsc (f : CoeffIdx 1 1 → ℝ) : ∑ c, f c = f (Sum.inl (0, 0)) + f (Sum.inr (0, 0, 0)) := by
      simp [Fintype.sum_sum_type, Fintype.sum_prod_type]
    dsimp only [Set.mem_ofPred_eq]
    simp_rw [hsm, hsc, hAmv0, hAmv1, hrhs0, hrhs1, w, Sum.elim_inl, Sum.elim_inr]
    dsimp only [lam]
    nlinarith [sq_nonneg (v (Sum.inl (0, 0)) + 1 / 2), sq_nonneg (v (Sum.inr (0, 0, 0)) - 2)]
  have hkeep : ∀ S' : Finset (CoeffIdx 1 1), (Finset.univ.filter fun j ↦ ζstar j ≠ 0) ⊆ S' →
      ∀ j ∈ Finset.univ.filter (fun j ↦ ζstar j ≠ 0),
        η < |restrictedRidgeSol A rhs lam S' j| := fun S' hS' j _ ↦ by
    have hSstar : Finset.univ.filter (fun c : CoeffIdx 1 1 ↦ ζstar c ≠ 0) = Finset.univ := by
      ext c; rcases c with _ | _ <;> simp [ζstar]
    rw [hSstar] at hS'; rw [Finset.eq_univ_of_forall fun c ↦ hS' (Finset.mem_univ c),
      restrictedRidgeSol_univ_eq_tikhonovMatrix_mulVec, htik]
    rcases j with _ | _ <;> simp only [w, Sum.elim_inl, Sum.elim_inr, η] <;> norm_num
  have hstr := stridge_exact_recovery A rhs lam η ζstar hres hinj hkeep
  let S₁ : Finset (CoeffIdx 1 1) := {Sum.inr (0, 0, 0)}
  have hS1 : stridgeNextSupportSigned Finset.univ w η = S₁ := by
    ext c; rcases c with ⟨i, j⟩ | ⟨r, s, q⟩
    · simp only [Fin.eq_zero i, Fin.eq_zero j, mem_stridgeNextSupportSigned_iff, Finset.mem_univ,
        true_and, S₁, Finset.mem_singleton]
      constructor
      · intro h; change (1 / 4 : ℝ) < -1 / 2 at h; linarith
      · intro h; cases h
    · simp only [Fin.eq_zero r, Fin.eq_zero s, Fin.eq_zero q, mem_stridgeNextSupportSigned_iff,
        Finset.mem_univ, true_and, S₁, Finset.mem_singleton]
      refine iff_of_true ?_ trivial
      change (1 / 4 : ℝ) < 2; norm_num
  have hcard_univ : (Finset.univ : Finset (CoeffIdx 1 1)).card = 2 := by
    rw [Finset.card_univ, card_coeffIdx]
  have hcard_S1 : S₁.card = 1 := Finset.card_singleton _
  have hsupp_sub : (stridgeLiteralSigned A rhs lam η).1 ⊆ S₁ := by
    rw [stridgeLiteralSigned_def]; dsimp only; rw [htik, stridgeLoopSigned]
    split_ifs with hne
    · dsimp only
      split_ifs with hsame hzero
      · exfalso; rw [hS1, hcard_S1, hcard_univ] at hsame; omega
      · exfalso; rw [hS1, hcard_S1] at hzero; omega
      · dsimp only; rw [hS1]
        exact (stridgeLoopSigned_spec A rhs lam η S₁ (restrictedRidgeSol A rhs lam S₁)).2.1
    · exfalso; exact hne ⟨Sum.inl (0, 0), Finset.mem_univ _⟩
  have hnotmem : Sum.inl (0, 0) ∉ (stridgeLiteralSigned A rhs lam η).1 := fun h ↦ by
    have hmem := hsupp_sub h
    simp only [S₁, Finset.mem_singleton] at hmem
    cases hmem
  have hzero_inl : (stridgeLiteralSigned A rhs lam η).2.1 (Sum.inl (0, 0)) = 0 :=
    stridgeLiteralSigned_eq_zero_of_not_mem A rhs lam η hnotmem
  have hzeta_inl : ζstar (Sum.inl (0, 0)) = -1 := rfl
  have hne_zeta : (stridgeLiteralSigned A rhs lam η).2.1 ≠ ζstar := fun heq ↦ by
    have h0 := congrFun heq (Sum.inl (0, 0))
    rw [hzero_inl, hzeta_inl] at h0
    norm_num at h0
  exact ⟨by norm_num [lam], by norm_num [η], hres, hinj, hkeep, hstr.2, hzero_inl, hzeta_inl,
    hne_zeta⟩

/-- Unconditional mixed-sign joint non-vacuity witness for `wcr_stridge_exact_recovery` and
`stridge_exact_recovery` on a 1D system ($d = 1, b = 1, k = 1, L = 2, N = 2,
M_{\mathrm{test}} = 2$, $\Delta t = 1$, $\lambda = 1$, $\eta = 1/4$) with negative drift
and positive diffusion $\boldsymbol{\zeta}^\star = (-1, 4)$, demonstrating that `stridge`
recovers $\boldsymbol{\zeta}^\star$ while `stridgeLiteralSigned` fails. -/
theorem wcr_stridge_exact_recovery_nonvacuity :
    let M : LinearMultistep 1 := bdf1; let Λ : Fin 1 → (Fin 1 → ℝ) → ℝ := fun _ _ ↦ 1
    let samples : Fin 2 → Fin 2 → Fin 1 → ℝ :=
      fun l n _ ↦ if l = 0 then 1 else if n = 0 then -3 else 3
    let ψ : Fin 2 → (Fin 1 → ℝ) → ℝ :=
      fun m x ↦ if m = 0 then x 0 else (1 / 2 : ℝ) * (x 0) ^ 2
    let Δt : ℝ := 1; let lam : ℝ := 1; let η : ℝ := 1 / 4
    let ζstar : CoeffIdx 1 1 → ℝ := Sum.elim (fun _ ↦ -1) (fun _ ↦ 4)
    let A := stackedMatrix M Λ samples ψ; let rhs := stackedRhs M samples ψ Δt
    let res := wcrAlgorithmGeneral M Λ samples ψ Δt lam η
    0 < Δt ∧ 0 < lam ∧ 0 < η ∧ ζstar (Sum.inl (0, 0)) ≠ 0 ∧ ζstar (Sum.inr (0, 0, 0)) ≠ 0 ∧
      A *ᵥ ζstar = rhs ∧ Function.Injective A.mulVec ∧
      (∀ S' : Finset (CoeffIdx 1 1), (Finset.univ.filter fun j ↦ ζstar j ≠ 0) ⊆ S' →
        ∀ j ∈ Finset.univ.filter (fun j ↦ ζstar j ≠ 0), η < |restrictedRidgeSol A rhs lam S' j|) ∧
      (Finset.univ.filter fun j ↦ ζstar j ≠ 0) ⊆ (stridge A rhs lam η).1 ∧
      (stridge A rhs lam η).2.1 = ζstar ∧ res.zetaOLS = ζstar ∧ res.zetaSparse = ζstar ∧
      res.drift = evalDrift Λ ζstar ∧ res.diffusion = evalDiffusion Λ ζstar ∧
      res.drift (fun _ ↦ 0) 0 = -1 ∧ res.drift (fun _ ↦ 0) 0 < 0 ∧
      res.diffusion (fun _ ↦ 0) 0 0 = 4 ∧ 0 < res.diffusion (fun _ ↦ 0) 0 0 ∧
      (stridgeLiteralSigned A rhs lam η).2.1 ≠ ζstar := by
  intro M Λ samples ψ Δt lam η ζstar A rhs res
  rcases stridge_literal_signed_threshold_counterexample with
    ⟨_, _, hres, hinj, hkeep, _, _, _, hne⟩
  have hstr := stridge_exact_recovery A rhs lam η ζstar hres hinj hkeep
  have hwcr := wcr_stridge_exact_recovery M Λ samples ψ Δt lam η ζstar hres hinj hkeep
  have hdrift : res.drift (fun _ ↦ 0) 0 = -1 := by
    rw [hwcr.2.2.1]; simp [evalDrift_apply, Λ, ζstar]
  have hdiff : res.diffusion (fun _ ↦ 0) 0 0 = 4 := by
    rw [hwcr.2.2.2]; simp [evalDiffusion_apply, Λ, ζstar]
  refine ⟨by norm_num [Δt], by norm_num [lam], by norm_num [η], by norm_num [ζstar],
    by norm_num [ζstar], hres, hinj, hkeep, hstr.1, hstr.2, hwcr.1, hwcr.2.1,
    hwcr.2.2.1, hwcr.2.2.2, hdrift, by linarith, hdiff, by linarith, hne⟩

end Papers.arxiv_2209_02628
