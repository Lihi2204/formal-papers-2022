module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilin Abrahamsen, Lin Lin, "Efficient
   anti-symmetrization of a neural network layer by taming the sign problem", arXiv:2205.12250
   (v1), https://arxiv.org/abs/2205.12250. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2205_12250.Defs

import PaperLib.Analysis.Matrix.HadamardProduct
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Rank-One Taylor Decomposition and Low-Rank Determinant Bound

Formalizes the rank-one Taylor expansion and low-rank determinant bound for entrywise
exponential inner-product matrices `(exp ⟪v_i, w_j⟫)_{i, j}` in Lean with standard axioms.

## Main declarations

* `expInnerMatrix`, `expInnerTerm`, `hasSum_expInnerTerm_apply`, `hasSum_expInnerTerm`,
  `expInnerMatrix_eq_tsum_expInnerTerm`, `rank_expInnerTerm_le`,
  `abs_expInnerTerm_apply_le`, `norm_toEuclideanCLM_expInnerTerm_le`.
* `expInnerMatrix_self_isHermitian`, `expInnerMatrix_self_posSemidef`,
  `singularValues_expInnerMatrix_zero_le`, `singularValues_expInnerMatrix_le`,
  `eigenvalues₀_expInnerMatrix_self_zero_le`, `eigenvalues₀_expInnerMatrix_self_le`,
  `expInnerMatrix_eigenvalue_bound_counterexample`.
* `abs_det_expInnerMatrix_le`, `exists_poly_choose_and_factorial_bound`.

## Source correspondence

Section 6.2 (`prop:detbound`) and Appendix B (`lem:rank_one_terms`, `lem:eigbound`) of
`arXiv:2205.12250v1`.

## Formalization notes

* Lemma `lem:eigbound` (`main_jml.tex:1356-1363`) states an eigenvalue magnitude bound for
  `(exp(v_i · w_j))_{ij}`, which fails in the non-symmetric case `v ≠ w` (disproved in
  `expInnerMatrix_eigenvalue_bound_counterexample`), while holding for singular values in full
  generality (`singularValues_expInnerMatrix_zero_le`, `singularValues_expInnerMatrix_le`) and for
  eigenvalues in the symmetric positive semidefinite case `v = w`
  (`eigenvalues₀_expInnerMatrix_self_zero_le`, `eigenvalues₀_expInnerMatrix_self_le`).
-/

public section

noncomputable section

namespace Papers.arxiv_2205_12250

open Filter
open scoped InnerProductSpace Matrix Topology NNReal ENNReal BigOperators

/-! ### 1. Rank-One Taylor Decomposition (`lem:rank_one_terms`) -/
section RankOneTaylor

/-- Entrywise exponential inner-product matrix `(exp ⟪v_i, w_j⟫)_{i, j}`. -/
@[expose]
noncomputable def expInnerMatrix {n d : ℕ} (v w : Config n d) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ Real.exp ⟪v i, w j⟫_ℝ

theorem expInnerMatrix_def {n d : ℕ} (v w : Config n d) :
    expInnerMatrix v w = Matrix.of fun i j ↦ Real.exp ⟪v i, w j⟫_ℝ := rfl

@[simp]
theorem expInnerMatrix_apply {n d : ℕ} (v w : Config n d) (i j : Fin n) :
    expInnerMatrix v w i j = Real.exp ⟪v i, w j⟫_ℝ := rfl

private noncomputable def multiIndexSet (d k : ℕ) : Finset (Fin d → ℕ) := by
  classical
  exact ((Finset.univ : Finset (Fin d → Fin (k + 1))).image
    (fun f i ↦ (f i : ℕ))).filter (fun α ↦ ∑ i : Fin d, α i = k)

private lemma mem_multiIndexSet_iff {d k : ℕ} (α : Fin d → ℕ) :
    α ∈ multiIndexSet d k ↔ ∑ i : Fin d, α i = k := by
  classical
  simp only [multiIndexSet, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun hsum ↦ ⟨?_, hsum⟩⟩
  have hle : ∀ i : Fin d, α i < k + 1 := fun i ↦ by
    have hi : α i ≤ ∑ j : Fin d, α j :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    omega
  exact ⟨fun i ↦ ⟨α i, hle i⟩, funext fun _ ↦ rfl⟩

private lemma multiIndexSet_zero_eq (k : ℕ) :
    multiIndexSet 0 k = if k = 0 then {0} else ∅ := by
  ext α
  rw [mem_multiIndexSet_iff]
  split_ifs with hk
  · subst hk
    simp [Subsingleton.elim α 0]
  · simp [Ne.symm hk]

private lemma multiIndexSet_one_eq (k : ℕ) :
    multiIndexSet 1 k = {fun _ ↦ k} := by
  ext α
  rw [mem_multiIndexSet_iff]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Finset.mem_singleton]
  exact ⟨fun h ↦ funext fun i ↦ by rw [Subsingleton.elim i 0, h], fun h ↦ congrFun h 0⟩

private lemma sum_range_add_choose (k m : ℕ) :
    ∑ j ∈ Finset.range (k + 1), Nat.choose (j + m) m = Nat.choose (k + m + 1) (m + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih, add_comm (Nat.choose (k + m + 1) (m + 1))]
      have h := Nat.choose_succ_succ (k + 1 + m) m
      simpa only [Nat.succ_eq_add_one, add_assoc, add_left_comm, add_comm] using h.symm

private lemma card_multiIndexSet_succ (d k : ℕ) :
    (multiIndexSet (d + 1) k).card =
      ∑ a ∈ Finset.range (k + 1), (multiIndexSet d (k - a)).card := by
  classical
  let sigmaSet : Finset (Σ a : Fin (k + 1), Fin d → ℕ) :=
    (Finset.univ : Finset (Fin (k + 1))).sigma fun a ↦ multiIndexSet d (k - (a : ℕ))
  let φ : (Σ a : Fin (k + 1), Fin d → ℕ) → (Fin (d + 1) → ℕ) :=
    fun p ↦ Fin.cons (p.1 : ℕ) p.2
  have hinj : Set.InjOn φ ↑sigmaSet := by
    rintro ⟨a₁, β₁⟩ _ ⟨a₂, β₂⟩ _ h
    have ha : a₁ = a₂ := Fin.ext (congrFun h 0)
    subst ha
    have hβ : β₁ = β₂ := funext fun i ↦ by simpa [φ] using congrFun h i.succ
    rw [hβ]
  have himg : sigmaSet.image φ = multiIndexSet (d + 1) k := by
    ext α
    simp only [Finset.mem_image, sigmaSet, Finset.mem_sigma, Finset.mem_univ, true_and,
      mem_multiIndexSet_iff, Fin.sum_univ_succ]
    constructor
    · rintro ⟨⟨a, β⟩, hβ, rfl⟩
      simp only [φ, Fin.cons_zero, Fin.cons_succ]
      have ha : (a : ℕ) ≤ k := Nat.lt_succ_iff.mp a.isLt
      have hβ' : ∑ i : Fin d, β i = k - (a : ℕ) := hβ
      omega
    · intro hsum
      have ha : α 0 < k + 1 := by omega
      refine ⟨⟨⟨α 0, ha⟩, Fin.tail α⟩, ?_, ?_⟩
      · change ∑ i : Fin d, α i.succ = k - α 0
        omega
      · ext i
        refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl
  rw [← himg, Finset.card_image_of_injOn hinj, Finset.card_sigma,
    Fin.sum_univ_eq_sum_range (fun a ↦ (multiIndexSet d (k - a)).card) (k + 1)]

private lemma card_multiIndexSet (d k : ℕ) (hd : 0 < d) :
    (multiIndexSet d k).card = Nat.choose (k + d - 1) (d - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  induction m generalizing k with
  | zero =>
      rw [multiIndexSet_one_eq]
      simp
  | succ m ih =>
      rw [card_multiIndexSet_succ]
      simp_rw [ih _ (Nat.succ_pos m)]
      have hreindex :
          ∑ a ∈ Finset.range (k + 1), Nat.choose (k - a + (m + 1) - 1) (m + 1 - 1) =
            ∑ j ∈ Finset.range (k + 1), Nat.choose (j + m) m := by
        rw [← Finset.sum_range_reflect (fun j ↦ Nat.choose (j + m) m) (k + 1)]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        have ha' : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        simp only [Nat.add_succ_sub_one, Nat.succ_sub_one]
      rw [hreindex, sum_range_add_choose]
      simp only [Nat.add_succ_sub_one, Nat.succ_sub_one, Nat.add_assoc]

private lemma pow_sum_div_factorial_eq_sum_multiIndexSet (d k : ℕ) (x : Fin d → ℝ) :
    (∑ l : Fin d, x l) ^ k / (Nat.factorial k : ℝ) =
      ∑ α ∈ multiIndexSet d k, ∏ l : Fin d, (x l ^ α l / (Nat.factorial (α l) : ℝ)) := by
  induction d generalizing k with
  | zero =>
      rw [multiIndexSet_zero_eq]
      cases k with
      | zero => simp
      | succ k => simp
  | succ d ih =>
      rw [Fin.sum_univ_succ, add_pow]
      have hterm : ∀ a ∈ Finset.range (k + 1),
          x 0 ^ a * (∑ l : Fin d, x l.succ) ^ (k - a) * (Nat.choose k a : ℝ) /
            (Nat.factorial k : ℝ) =
          (x 0 ^ a / (Nat.factorial a : ℝ)) *
            ((∑ l : Fin d, x l.succ) ^ (k - a) / (Nat.factorial (k - a) : ℝ)) := by
        intro a ha
        have ha' : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have hch : (Nat.choose k a * Nat.factorial a * Nat.factorial (k - a) : ℝ) =
            (Nat.factorial k : ℝ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial ha'
        have hfa : (Nat.factorial a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
        have hfb : (Nat.factorial (k - a) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - a))
        have hch_ne : (Nat.choose k a : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.choose_pos ha').ne'
        rw [← hch]
        field_simp [hfa, hfb, hch_ne]
      rw [Finset.sum_div]
      have hterm_ih :
          ∑ a ∈ Finset.range (k + 1),
            x 0 ^ a * (∑ l : Fin d, x l.succ) ^ (k - a) * (Nat.choose k a : ℝ) /
              (Nat.factorial k : ℝ) =
          ∑ a ∈ Finset.range (k + 1),
            (x 0 ^ a / (Nat.factorial a : ℝ)) *
              ∑ β ∈ multiIndexSet d (k - a),
                ∏ l : Fin d, (x l.succ ^ β l / (Nat.factorial (β l) : ℝ)) := by
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [hterm a ha, ih (k - a) (fun l : Fin d ↦ x l.succ)]
      rw [hterm_ih]
      classical
      let sigmaSet : Finset (Σ a : Fin (k + 1), Fin d → ℕ) :=
        (Finset.univ : Finset (Fin (k + 1))).sigma fun a ↦ multiIndexSet d (k - (a : ℕ))
      let φ : (Σ a : Fin (k + 1), Fin d → ℕ) → (Fin (d + 1) → ℕ) :=
        fun p ↦ Fin.cons (p.1 : ℕ) p.2
      have hinj : Set.InjOn φ ↑sigmaSet := by
        rintro ⟨a₁, β₁⟩ _ ⟨a₂, β₂⟩ _ h
        have ha : a₁ = a₂ := Fin.ext (congrFun h 0)
        subst ha
        have hβ : β₁ = β₂ := funext fun i ↦ by simpa [φ] using congrFun h i.succ
        rw [hβ]
      have himg : sigmaSet.image φ = multiIndexSet (d + 1) k := by
        ext α
        simp only [Finset.mem_image, sigmaSet, Finset.mem_sigma, Finset.mem_univ, true_and,
          mem_multiIndexSet_iff, Fin.sum_univ_succ]
        constructor
        · rintro ⟨⟨a, β⟩, hβ, rfl⟩
          simp only [φ, Fin.cons_zero, Fin.cons_succ]
          have ha : (a : ℕ) ≤ k := Nat.lt_succ_iff.mp a.isLt
          have hβ' : ∑ i : Fin d, β i = k - (a : ℕ) := hβ
          omega
        · intro hsum
          have ha : α 0 < k + 1 := by omega
          refine ⟨⟨⟨α 0, ha⟩, Fin.tail α⟩, ?_, ?_⟩
          · change ∑ i : Fin d, α i.succ = k - α 0
            omega
          · ext i
            refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl
      rw [← himg, Finset.sum_image hinj, Finset.sum_sigma,
        ← Fin.sum_univ_eq_sum_range (fun a ↦
          (x 0 ^ a / (Nat.factorial a : ℝ)) *
            ∑ β ∈ multiIndexSet d (k - a),
              ∏ l : Fin d, (x l.succ ^ β l / (Nat.factorial (β l) : ℝ))) (k + 1)]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      simp only [φ, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

/-- Degree-`k` homogeneous Taylor summand `Q_k` of `expInnerMatrix v w` (`lem:rank_one_terms`). -/
noncomputable def expInnerTerm {n d : ℕ} (v w : Config n d) (k : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ α ∈ multiIndexSet d k,
    Matrix.vecMulVec
      (fun i : Fin n ↦ ∏ l : Fin d, ((v i).ofLp l) ^ (α l) / (Nat.factorial (α l) : ℝ))
      (fun j : Fin n ↦ ∏ l : Fin d, ((w j).ofLp l) ^ (α l))

private lemma expInnerTerm_eq_sum {n d : ℕ} (v w : Config n d) (k : ℕ) :
    expInnerTerm v w k = ∑ α ∈ multiIndexSet d k,
      Matrix.vecMulVec
        (fun i : Fin n ↦ ∏ l : Fin d, ((v i).ofLp l) ^ (α l) / (Nat.factorial (α l) : ℝ))
        (fun j : Fin n ↦ ∏ l : Fin d, ((w j).ofLp l) ^ (α l)) := rfl

@[simp]
theorem expInnerTerm_apply {n d : ℕ} (v w : Config n d) (k : ℕ) (i j : Fin n) :
    expInnerTerm v w k i j = ⟪v i, w j⟫_ℝ ^ k / (Nat.factorial k : ℝ) := by
  rw [expInnerTerm_eq_sum, Matrix.sum_apply]
  have hinner : ⟪v i, w j⟫_ℝ = ∑ l : Fin d, (v i).ofLp l * (w j).ofLp l := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun l _ ↦ by simp [mul_comm]
  rw [hinner, pow_sum_div_factorial_eq_sum_multiIndexSet]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [Matrix.vecMulVec_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [mul_pow, div_mul_eq_mul_div]

/-- Entrywise Taylor series convergence `∑_k (Q_k)_{ij} = exp ⟪v_i, w_j⟫`. -/
theorem hasSum_expInnerTerm_apply {n d : ℕ} (v w : Config n d) (i j : Fin n) :
    HasSum (fun k : ℕ ↦ expInnerTerm v w k i j) (expInnerMatrix v w i j) := by
  simpa only [expInnerTerm_apply, expInnerMatrix_apply, Real.exp_eq_exp_ℝ] using
    NormedSpace.expSeries_div_hasSum_exp ⟪v i, w j⟫_ℝ

/-- Matrix Taylor series convergence `∑_k Q_k = expInnerMatrix v w`. -/
theorem hasSum_expInnerTerm {n d : ℕ} (v w : Config n d) :
    HasSum (fun k : ℕ ↦ expInnerTerm v w k) (expInnerMatrix v w) := by
  change HasSum (fun k : ℕ ↦ fun i j : Fin n ↦ expInnerTerm v w k i j)
    (fun i j : Fin n ↦ expInnerMatrix v w i j)
  rw [Pi.hasSum]
  intro i
  rw [Pi.hasSum]
  intro j
  exact hasSum_expInnerTerm_apply v w i j

/-- Series expansion `expInnerMatrix v w = ∑' k, Q_k` (`lem:rank_one_terms`). -/
theorem expInnerMatrix_eq_tsum_expInnerTerm {n d : ℕ} (v w : Config n d) :
    expInnerMatrix v w = ∑' k : ℕ, expInnerTerm v w k :=
  (hasSum_expInnerTerm v w).tsum_eq.symm

/-- Rank bound `rank(Q_k) ≤ choose (k + d - 1) (d - 1)` for `0 < d` (`lem:rank_one_terms`). -/
theorem rank_expInnerTerm_le {n d : ℕ} (hd : 0 < d) (v w : Config n d) (k : ℕ) :
    (expInnerTerm v w k).rank ≤ Nat.choose (k + d - 1) (d - 1) := by
  rw [expInnerTerm_eq_sum]
  have hsum_rank : ∀ s : Finset (Fin d → ℕ),
      (∑ α ∈ s, Matrix.vecMulVec
        (fun i : Fin n ↦ ∏ l : Fin d, ((v i).ofLp l) ^ (α l) / (Nat.factorial (α l) : ℝ))
        (fun j : Fin n ↦ ∏ l : Fin d, ((w j).ofLp l) ^ (α l))).rank ≤ s.card := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
        have hr1 : (Matrix.vecMulVec
            (fun i : Fin n ↦ ∏ l : Fin d, ((v i).ofLp l) ^ (a l) / (Nat.factorial (a l) : ℝ))
            (fun j : Fin n ↦ ∏ l : Fin d, ((w j).ofLp l) ^ (a l))).rank ≤ 1 :=
          Matrix.rank_vecMulVec_le _ _
        exact le_trans (Matrix.rank_add_le _ _)
          ((Nat.add_le_add hr1 ih).trans_eq (Nat.add_comm 1 s.card))
  exact (hsum_rank _).trans_eq (card_multiIndexSet d k hd)

private lemma rank_expInnerTerm_zero_dim_le {n : ℕ} (v w : Config n 0) (k : ℕ) :
    (expInnerTerm v w k).rank ≤ if k = 0 then 1 else 0 := by
  rw [expInnerTerm_eq_sum, multiIndexSet_zero_eq]
  split_ifs with hk
  · simpa using Matrix.rank_vecMulVec_le
      (fun _ : Fin n ↦ (1 : ℝ)) (fun _ : Fin n ↦ (1 : ℝ))
  · simp

/-- Entrywise bound `|(Q_k)_{ij}| ≤ (d ‖v‖_∞ ‖w‖_∞)^k / k!`. -/
theorem abs_expInnerTerm_apply_le {n d : ℕ} (v w : Config n d) (k : ℕ) (i j : Fin n) :
    |expInnerTerm v w k i j| ≤
      ((d : ℝ) * configSupNorm v * configSupNorm w) ^ k / (Nat.factorial k : ℝ) := by
  rw [expInnerTerm_apply, abs_div, abs_pow,
    show |(Nat.factorial k : ℝ)| = (Nat.factorial k : ℝ) from abs_of_nonneg (Nat.cast_nonneg _)]
  have hinner : |⟪v i, w j⟫_ℝ| ≤ (d : ℝ) * configSupNorm v * configSupNorm w := by
    rw [PiLp.inner_apply]
    calc
      |∑ l : Fin d, RCLike.re ((w j).ofLp l * starRingEnd ℝ ((v i).ofLp l))|
        ≤ ∑ l : Fin d, |(w j).ofLp l * starRingEnd ℝ ((v i).ofLp l)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ l : Fin d, |(v i).ofLp l| * |(w j).ofLp l| := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp [abs_mul, mul_comm]
      _ ≤ ∑ _l : Fin d, configSupNorm v * configSupNorm w := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          exact mul_le_mul (abs_coord_le_configSupNorm v i l)
            (abs_coord_le_configSupNorm w j l) (abs_nonneg _) (configSupNorm_nonneg v)
      _ = (d : ℝ) * configSupNorm v * configSupNorm w := by
          simp [mul_assoc]
  gcongr

private lemma norm_toEuclideanCLM_le_mul_sup {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hA : ∀ i j : Fin n, |A i j| ≤ B) :
    ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A‖ ≤ (n : ℝ) * B := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq]
  have hrow : ∀ i : Fin n,
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A x i) ^ 2 ≤ (n : ℝ) * B ^ 2 * ‖x‖ ^ 2 :=
    fun i ↦ by
      rw [Matrix.toEuclideanCLM_apply_apply]
      have habs : |∑ j : Fin n, A i j * x j| ≤ B * ∑ j : Fin n, |x j| := by
        calc |∑ j : Fin n, A i j * x j| ≤ ∑ j : Fin n, |A i j * x j| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j : Fin n, |A i j| * |x j| := by simp [abs_mul]
          _ ≤ ∑ j : Fin n, B * |x j| :=
              Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hA i j) (abs_nonneg _)
          _ = B * ∑ j : Fin n, |x j| := (Finset.mul_sum _ _ _).symm
      have hcs : (∑ j : Fin n, |x j|) ^ 2 ≤ (n : ℝ) * ‖x‖ ^ 2 := by
        simpa [EuclideanSpace.real_norm_sq_eq] using
          _root_.sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
            (f := fun j ↦ |x j|)
      calc (∑ j : Fin n, A i j * x j) ^ 2 = |∑ j : Fin n, A i j * x j| ^ 2 := (sq_abs _).symm
        _ ≤ (B * ∑ j : Fin n, |x j|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = B ^ 2 * (∑ j : Fin n, |x j|) ^ 2 := by ring
        _ ≤ B ^ 2 * ((n : ℝ) * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left hcs (sq_nonneg B)
        _ = (n : ℝ) * B ^ 2 * ‖x‖ ^ 2 := by ring
  calc ∑ i : Fin n, (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A x i) ^ 2
      ≤ ∑ _i : Fin n, (n : ℝ) * B ^ 2 * ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hrow i
    _ = ((n : ℝ) * B * ‖x‖) ^ 2 := by simp; ring

/-- Euclidean operator norm bound `‖Q_k‖ ≤ n (d ‖v‖_∞ ‖w‖_∞)^k / k!` (`lem:rank_one_terms`). -/
theorem norm_toEuclideanCLM_expInnerTerm_le {n d : ℕ} (v w : Config n d) (k : ℕ) :
    ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (expInnerTerm v w k)‖ ≤
      (n : ℝ) * ((d : ℝ) * configSupNorm v * configSupNorm w) ^ k / (Nat.factorial k : ℝ) := by
  have hB : 0 ≤ ((d : ℝ) * configSupNorm v * configSupNorm w) ^ k / (Nat.factorial k : ℝ) := by
    have : 0 ≤ (d : ℝ) * configSupNorm v * configSupNorm w :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg d) (configSupNorm_nonneg v)) (configSupNorm_nonneg w)
    positivity
  exact (norm_toEuclideanCLM_le_mul_sup _ hB (abs_expInnerTerm_apply_le v w k)).trans_eq
    (mul_div_assoc _ _ _).symm

end RankOneTaylor

/-! ### 2. Low-Rank Perturbation Determinant Bound (`lem:eigbound`, `prop:detbound`) -/
section DeterminantBound

private lemma sum_range_choose_add_sub_one (p d : ℕ) (hd : 0 < d) :
    ∑ k ∈ Finset.range p, Nat.choose (k + d - 1) (d - 1) = Nat.choose (p + d - 1) d := by
  cases p with
  | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add]
      exact (Nat.choose_eq_zero_of_lt (by omega)).symm
  | succ p =>
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
      simp only [Nat.add_succ_sub_one, Nat.succ_sub_one]
      rw [sum_range_add_choose]
      congr 1
      omega

private lemma exists_orthonormalBasis_ker_tail {n L : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hrank : A.rank ≤ L) :
    ∃ u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
      ∀ j : Fin n, L ≤ (j : ℕ) → Matrix.toEuclideanLin A (u j) = 0 := by
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.ker (Matrix.toEuclideanLin A)
  let r : ℕ := Module.finrank ℝ K
  have hdim : A.rank + r = n := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.toEuclideanLin A)
    rw [← Matrix.rank_eq_finrank_range_toEuclideanLin] at h1
    simpa [r] using h1
  set eK : OrthonormalBasis (Fin r) ℝ K := stdOrthonormalBasis ℝ K
  have heK := eK.orthonormal
  let s : Set (Fin n) := {j : Fin n | n - r ≤ (j : ℕ)}
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun j ↦
    if h : n - r ≤ (j : ℕ) then (eK ⟨(j : ℕ) - (n - r), by omega⟩ : EuclideanSpace ℝ (Fin n))
    else 0
  have hon : Orthonormal ℝ (s.domRestrict v) := by
    refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ ?_⟩
    · dsimp only [Set.domRestrict_apply, v]
      rw [dite_eq_left (show n - r ≤ (j : ℕ) from hj), Submodule.norm_coe]
      exact heK.1 _
    · have hi' : n - r ≤ (i : ℕ) := hi
      have hj' : n - r ≤ (j : ℕ) := hj
      dsimp only [Set.domRestrict_apply, v]
      rw [dite_eq_left hi', dite_eq_left hj']
      have hinner :
          ⟪(eK ⟨(i : ℕ) - (n - r), by omega⟩ : EuclideanSpace ℝ (Fin n)),
            (eK ⟨(j : ℕ) - (n - r), by omega⟩ : EuclideanSpace ℝ (Fin n))⟫_ℝ =
          ⟪eK ⟨(i : ℕ) - (n - r), by omega⟩, eK ⟨(j : ℕ) - (n - r), by omega⟩⟫_ℝ := rfl
      rw [hinner]
      refine heK.2 ?_
      intro heq
      have hidx : (i : ℕ) - (n - r) = (j : ℕ) - (n - r) := congrArg Fin.val heq
      have hij_val : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Subtype.ext (Fin.ext h))
      omega
  obtain ⟨u, hu⟩ := hon.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨u, fun j hj ↦ ?_⟩
  have hjs : j ∈ s := by
    change n - r ≤ (j : ℕ)
    omega
  rw [hu j hjs]
  dsimp only [v]
  rw [dite_eq_left (show n - r ≤ (j : ℕ) from hjs)]
  exact LinearMap.mem_ker.mp (Submodule.coe_mem _)

private lemma abs_det_le_of_rank_and_tail_bound {n L : ℕ} (hL : L ≤ n / 2)
    (M A E : Matrix (Fin n) (Fin n) ℝ) (hM_eq : M = A + E)
    (hrank : A.rank ≤ L) {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hM_op : ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M‖ ≤ B₁)
    (hE_op : ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) E‖ ≤ B₂) :
    |M.det| ≤ B₁ ^ L * B₂ ^ (n - L) := by
  obtain ⟨u, hu_ker⟩ := exists_orthonormalBasis_ker_tail A hrank
  let U : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ (u j).ofLp i
  have hU_orth : Uᵀ * U = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hinner : ⟪u i, u j⟫_ℝ = ∑ k : Fin n, Uᵀ i k * U k j := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [U, mul_comm]
    rw [← hinner]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, real_inner_self_eq_norm_sq, u.orthonormal.1 i, one_pow]
    · rw [ite_eq_right hij, u.orthonormal.2 hij]
  have hU_det_sq : U.det ^ 2 = 1 := by
    calc U.det ^ 2 = U.det * U.det := sq _
      _ = Uᵀ.det * U.det := by rw [Matrix.det_transpose]
      _ = (Uᵀ * U).det := (Matrix.det_mul Uᵀ U).symm
      _ = 1 := by rw [hU_orth, Matrix.det_one]
  let G : Matrix (Fin n) (Fin n) ℝ := (M * U)ᵀ * (M * U)
  have hG_psd : G.PosSemidef := by
    simpa [G, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (M * U)
  have hG_det : G.det = M.det ^ 2 := by
    calc G.det = (M * U)ᵀ.det * (M * U).det := Matrix.det_mul _ _
      _ = (M.det * U.det) ^ 2 := by rw [Matrix.det_transpose, Matrix.det_mul, sq]
      _ = M.det ^ 2 * U.det ^ 2 := by ring
      _ = M.det ^ 2 := by rw [hU_det_sq, mul_one]
  have hG_diag : ∀ j : Fin n, G j j = ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M (u j)‖ ^ 2 :=
    fun j ↦ by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [G, Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.toEuclideanCLM_apply_apply, ← sq]
      congr 1
  have hcol_le : ∀ j : Fin n,
      ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M (u j)‖ ≤
        if (j : ℕ) < L then B₁ else B₂ := fun j ↦ by
    split_ifs with hj
    · calc ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M (u j)‖
          ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M‖ * ‖u j‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ B₁ * 1 := by rw [u.orthonormal.1 j]; gcongr
        _ = B₁ := mul_one _
    · have hEq : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M (u j) =
          Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) E (u j) := by
        rw [Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply, hM_eq, map_add,
          LinearMap.add_apply, hu_ker j (not_lt.mp hj), zero_add]
      rw [hEq]
      calc ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) E (u j)‖
          ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) E‖ * ‖u j‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ B₂ * 1 := by rw [u.orthonormal.1 j]; gcongr
        _ = B₂ := mul_one _
  have hprod_le : (∏ j : Fin n, ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M (u j)‖) ≤
      B₁ ^ L * B₂ ^ (n - L) := by
    have h1 : (∏ j : Fin n, ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M (u j)‖) ≤
        ∏ j : Fin n, (if (j : ℕ) < L then B₁ else B₂) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ hcol_le j)
    let sL : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < L)
    have hsL_card : sL.card = L := by
      have hsub : sL = (Finset.range L).attachFin (fun m hm ↦ by
          have := Finset.mem_range.mp hm; omega) := by
        ext j
        simp [sL]
      rw [hsub, Finset.card_attachFin, Finset.card_range]
    have hsLc_card : (Finset.univ \ sL).card = n - L := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ sL), Finset.card_univ,
        Fintype.card_fin, hsL_card]
    have hprod_eq : (∏ j : Fin n, (if (j : ℕ) < L then B₁ else B₂)) = B₁ ^ L * B₂ ^ (n - L) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin n ↦ (j : ℕ) < L)]
      have hp1 : (∏ j ∈ sL, (if (j : ℕ) < L then B₁ else B₂)) = B₁ ^ L := by
        calc (∏ j ∈ sL, (if (j : ℕ) < L then B₁ else B₂))
            = ∏ _j ∈ sL, B₁ :=
              Finset.prod_congr rfl fun j hj ↦ ite_eq_left (Finset.mem_filter.mp hj).2
          _ = B₁ ^ L := by rw [Finset.prod_const, hsL_card]
      have hp2 : (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ (j : ℕ) < L),
            (if (j : ℕ) < L then B₁ else B₂)) = B₂ ^ (n - L) := by
        have hfc : (Finset.univ.filter (fun j : Fin n ↦ ¬ (j : ℕ) < L)).card = n - L := by
          rw [Finset.filter_not]
          exact hsLc_card
        calc (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ (j : ℕ) < L),
              (if (j : ℕ) < L then B₁ else B₂))
            = ∏ _j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ (j : ℕ) < L), B₂ :=
              Finset.prod_congr rfl fun j hj ↦ ite_eq_right (Finset.mem_filter.mp hj).2
          _ = B₂ ^ (n - L) := by rw [Finset.prod_const, hfc]
      exact congrArg₂ (· * ·) hp1 hp2
    exact h1.trans_eq hprod_eq
  refine le_of_sq_le_sq ?_ (by positivity)
  calc |M.det| ^ 2 = M.det ^ 2 := sq_abs _
    _ = G.det := hG_det.symm
    _ ≤ ∏ j : Fin n, G j j := Matrix.PosSemidef.det_le_prod_diag hG_psd
    _ = (∏ j : Fin n, ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M (u j)‖) ^ 2 := by
        simp_rw [hG_diag, Finset.prod_pow]
    _ ≤ (B₁ ^ L * B₂ ^ (n - L)) ^ 2 :=
        pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hprod_le 2

private lemma rank_sum_expInnerTerm_le {n d p : ℕ} (v w : Config n d) :
    (∑ k ∈ Finset.range p, expInnerTerm v w k).rank ≤ Nat.choose (p + d - 1) d := by
  classical
  let L : ℕ := Nat.choose (p + d - 1) d
  have hA_rank : (∑ k ∈ Finset.range p, expInnerTerm v w k).rank ≤
      ∑ k ∈ Finset.range p, (expInnerTerm v w k).rank := by
    have hgen : ∀ s : Finset ℕ,
        (∑ k ∈ s, expInnerTerm v w k).rank ≤ ∑ k ∈ s, (expInnerTerm v w k).rank := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert k s hks ih =>
          rw [Finset.sum_insert hks, Finset.sum_insert hks]
          exact (Matrix.rank_add_le _ _).trans (Nat.add_le_add_left ih _)
    exact hgen (Finset.range p)
  cases Nat.eq_zero_or_pos d with
  | inl hd0 =>
      subst hd0
      cases p with
      | zero => simp
      | succ p =>
          have hsum_le : (∑ k ∈ Finset.range (p + 1), (expInnerTerm v w k).rank) ≤ 1 := by
            rw [Finset.sum_range_succ']
            have hrest : ∑ k ∈ Finset.range p, (expInnerTerm v w (k + 1)).rank = 0 :=
              Finset.sum_eq_zero fun k _ ↦
                Nat.eq_zero_of_le_zero (by simpa using rank_expInnerTerm_zero_dim_le v w (k + 1))
            rw [hrest, zero_add]
            simpa using rank_expInnerTerm_zero_dim_le v w 0
          exact hA_rank.trans (hsum_le.trans (by simp))
  | inr hd_pos =>
      exact hA_rank.trans ((Finset.sum_le_sum fun k _ ↦
        rank_expInnerTerm_le hd_pos v w k).trans_eq (sum_range_choose_add_sub_one p d hd_pos))

private lemma norm_toEuclideanCLM_expInnerMatrix_le {n d : ℕ} (v w : Config n d) :
    ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (expInnerMatrix v w)‖ ≤
      (n : ℝ) * Real.exp ((d : ℝ) * configSupNorm v * configSupNorm w) := by
  refine norm_toEuclideanCLM_le_mul_sup _ (Real.exp_pos _).le fun i j ↦ ?_
  rw [expInnerMatrix_apply, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by
    simpa [expInnerTerm_apply] using abs_expInnerTerm_apply_le v w 1 i j))

private lemma abs_expInnerMatrix_sub_sum_le {n d p : ℕ} (v w : Config n d)
    (hμ : (d : ℝ) * configSupNorm v * configSupNorm w ≤ 1 / 2) (i j : Fin n) :
    |(expInnerMatrix v w - ∑ k ∈ Finset.range p, expInnerTerm v w k) i j| ≤
      2 * ((d : ℝ) * configSupNorm v * configSupNorm w) ^ p / (Nat.factorial p : ℝ) := by
  set μ : ℝ := (d : ℝ) * configSupNorm v * configSupNorm w
  have hμ_nn : 0 ≤ μ :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg d) (configSupNorm_nonneg v)) (configSupNorm_nonneg w)
  have hhs : HasSum (fun k : ℕ ↦ expInnerTerm v w (k + p) i j)
      (expInnerMatrix v w i j - ∑ k ∈ Finset.range p, expInnerTerm v w k i j) := by
    have h0 : HasSum (fun k : ℕ ↦ expInnerTerm v w k i j)
        ((expInnerMatrix v w i j - ∑ k ∈ Finset.range p, expInnerTerm v w k i j) +
          ∑ k ∈ Finset.range p, expInnerTerm v w k i j) := by
      simpa only [sub_add_cancel] using hasSum_expInnerTerm_apply v w i j
    exact (hasSum_nat_add_iff p).mpr h0
  have hE_ij : (expInnerMatrix v w - ∑ k ∈ Finset.range p, expInnerTerm v w k) i j =
      ∑' k : ℕ, expInnerTerm v w (p + k) i j := by
    have hsub : (expInnerMatrix v w - ∑ k ∈ Finset.range p, expInnerTerm v w k) i j =
        expInnerMatrix v w i j - ∑ k ∈ Finset.range p, expInnerTerm v w k i j := by
      simp only [Matrix.sub_apply, Matrix.sum_apply]
    rw [hsub, ← hhs.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    rw [add_comm]
  have hterm_le : ∀ k : ℕ,
      |expInnerTerm v w (p + k) i j| ≤ (μ ^ p / (Nat.factorial p : ℝ)) * μ ^ k := fun k ↦ by
    refine (abs_expInnerTerm_apply_le v w (p + k) i j).trans ?_
    have hfact_le : (Nat.factorial p : ℝ) ≤ (Nat.factorial (p + k) : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_add_right p k)
    have hfact_pos : (0 : ℝ) < Nat.factorial p := Nat.cast_pos.mpr (Nat.factorial_pos p)
    rw [pow_add, mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (pow_nonneg hμ_nn k) hfact_pos hfact_le)
      (pow_nonneg hμ_nn p)).trans_eq (by ring)
  have hgeom : HasSum (fun k : ℕ ↦ (μ ^ p / (Nat.factorial p : ℝ)) * μ ^ k)
      ((μ ^ p / (Nat.factorial p : ℝ)) * (1 - μ)⁻¹) :=
    (hasSum_geometric_of_lt_one hμ_nn (by linarith)).mul_left _
  have habs_sum : Summable (fun k : ℕ ↦ |expInnerTerm v w (p + k) i j|) :=
    hgeom.summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hterm_le
  have hnorm_sum : Summable (fun k : ℕ ↦ ‖expInnerTerm v w (p + k) i j‖) := by
    simpa only [Real.norm_eq_abs] using habs_sum
  rw [hE_ij]
  calc |∑' k : ℕ, expInnerTerm v w (p + k) i j|
      = ‖∑' k : ℕ, expInnerTerm v w (p + k) i j‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' k : ℕ, ‖expInnerTerm v w (p + k) i j‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ = ∑' k : ℕ, |expInnerTerm v w (p + k) i j| := by simp only [Real.norm_eq_abs]
    _ ≤ ∑' k : ℕ, (μ ^ p / (Nat.factorial p : ℝ)) * μ ^ k :=
        Summable.tsum_le_tsum hterm_le habs_sum hgeom.summable
    _ = (μ ^ p / (Nat.factorial p : ℝ)) * (1 - μ)⁻¹ := hgeom.tsum_eq
    _ ≤ (μ ^ p / (Nat.factorial p : ℝ)) * 2 := by
        gcongr
        rw [inv_le_comm₀ (by linarith) zero_lt_two]
        linarith
    _ = 2 * μ ^ p / (Nat.factorial p : ℝ) := by ring

private lemma norm_toEuclideanCLM_expInnerMatrix_sub_sum_le {n d p : ℕ} (v w : Config n d)
    (hμ : (d : ℝ) * configSupNorm v * configSupNorm w ≤ 1 / 2) :
    ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (expInnerMatrix v w - ∑ k ∈ Finset.range p, expInnerTerm v w k)‖ ≤
      2 * (n : ℝ) / (Nat.factorial p : ℝ) *
        ((d : ℝ) * configSupNorm v * configSupNorm w) ^ p := by
  have hμ_nn : 0 ≤ (d : ℝ) * configSupNorm v * configSupNorm w :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg d) (configSupNorm_nonneg v)) (configSupNorm_nonneg w)
  have h1 := norm_toEuclideanCLM_le_mul_sup
    (expInnerMatrix v w - ∑ k ∈ Finset.range p, expInnerTerm v w k) (by positivity)
    (abs_expInnerMatrix_sub_sum_le v w hμ)
  exact h1.trans_eq (by ring)

/-- For `v = w`, `expInnerMatrix w w` is real symmetric (Hermitian). -/
theorem expInnerMatrix_self_isHermitian {n d : ℕ} (w : Config n d) :
    (expInnerMatrix w w).IsHermitian := by
  ext i j
  simp [expInnerMatrix_apply, real_inner_comm]

/-- For `v = w`, `expInnerMatrix w w` is positive semidefinite. -/
theorem expInnerMatrix_self_posSemidef {n d : ℕ} (w : Config n d) :
    (expInnerMatrix w w).PosSemidef := by
  refine ⟨expInnerMatrix_self_isHermitian w, fun x ↦ ?_⟩
  simp only [star_trivial]
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  have hinner : (∑ i : Fin n, x.sum fun j xj ↦ x i * expInnerMatrix w w i j * xj) =
      ∑ i : Fin n, ∑ j : Fin n, x i * expInnerMatrix w w i j * x j :=
    Finset.sum_congr rfl fun i _ ↦ Finsupp.sum_fintype _ _ (fun _ ↦ by simp)
  rw [hinner]
  have hquad_eq :
      (∑ i : Fin n, ∑ j : Fin n, x i * expInnerMatrix w w i j * x j) =
        ∑ i : Fin n, x i * ∑ j : Fin n, expInnerMatrix w w i j * x j := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hquad_eq]
  have hterm_quad : ∀ k : ℕ, 0 ≤ ∑ i : Fin n, x i * ∑ j : Fin n, expInnerTerm w w k i j * x j :=
    fun k ↦ by
      have heq :
          (∑ i : Fin n, x i * ∑ j : Fin n, expInnerTerm w w k i j * x j) =
            ∑ α ∈ multiIndexSet d k,
              (∑ i : Fin n, x i * ∏ l : Fin d, ((w i).ofLp l) ^ (α l)) ^ 2 /
                (∏ l : Fin d, (Nat.factorial (α l) : ℝ)) := by
        have hexp_ij : ∀ i j : Fin n,
            x i * (expInnerTerm w w k i j * x j) =
              ∑ α ∈ multiIndexSet d k,
                ((x i * ∏ l : Fin d, ((w i).ofLp l) ^ (α l)) *
                  (x j * ∏ l : Fin d, ((w j).ofLp l) ^ (α l))) /
                  (∏ l : Fin d, (Nat.factorial (α l) : ℝ)) := fun i j ↦ by
          rw [expInnerTerm, Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [Matrix.vecMulVec_apply, Finset.prod_div_distrib]
          ring
        calc (∑ i : Fin n, x i * ∑ j : Fin n, expInnerTerm w w k i j * x j)
            = ∑ i : Fin n, ∑ j : Fin n, x i * (expInnerTerm w w k i j * x j) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
          _ = ∑ i : Fin n, ∑ j : Fin n, ∑ α ∈ multiIndexSet d k,
                ((x i * ∏ l : Fin d, ((w i).ofLp l) ^ (α l)) *
                  (x j * ∏ l : Fin d, ((w j).ofLp l) ^ (α l))) /
                  (∏ l : Fin d, (Nat.factorial (α l) : ℝ)) := by
              simp_rw [hexp_ij]
          _ = ∑ α ∈ multiIndexSet d k, ∑ i : Fin n, ∑ j : Fin n,
                ((x i * ∏ l : Fin d, ((w i).ofLp l) ^ (α l)) *
                  (x j * ∏ l : Fin d, ((w j).ofLp l) ^ (α l))) /
                  (∏ l : Fin d, (Nat.factorial (α l) : ℝ)) := by
              have hswap : (∑ i : Fin n, ∑ j : Fin n, ∑ α ∈ multiIndexSet d k,
                  ((x i * ∏ l : Fin d, ((w i).ofLp l) ^ (α l)) *
                    (x j * ∏ l : Fin d, ((w j).ofLp l) ^ (α l))) /
                    (∏ l : Fin d, (Nat.factorial (α l) : ℝ))) =
                  ∑ i : Fin n, ∑ α ∈ multiIndexSet d k, ∑ j : Fin n,
                    ((x i * ∏ l : Fin d, ((w i).ofLp l) ^ (α l)) *
                      (x j * ∏ l : Fin d, ((w j).ofLp l) ^ (α l))) /
                      (∏ l : Fin d, (Nat.factorial (α l) : ℝ)) :=
                Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
              rw [hswap, Finset.sum_comm]
          _ = ∑ α ∈ multiIndexSet d k,
                (∑ i : Fin n, x i * ∏ l : Fin d, ((w i).ofLp l) ^ (α l)) ^ 2 /
                  (∏ l : Fin d, (Nat.factorial (α l) : ℝ)) := by
              refine Finset.sum_congr rfl fun α _ ↦ ?_
              simp_rw [← Finset.sum_div, ← Finset.sum_mul_sum, ← sq]
      rw [heq]
      exact Finset.sum_nonneg fun α _ ↦
        div_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  have hsum_entry : ∀ i j : Fin n,
      HasSum (fun k : ℕ ↦ x i * (expInnerTerm w w k i j * x j))
        (x i * (expInnerMatrix w w i j * x j)) := fun i j ↦ by
    simpa only [mul_assoc] using
      ((hasSum_expInnerTerm_apply w w i j).mul_right (x j)).mul_left (x i)
  have hsum_j : ∀ i : Fin n,
      HasSum (fun k : ℕ ↦ x i * ∑ j : Fin n, expInnerTerm w w k i j * x j)
        (x i * ∑ j : Fin n, expInnerMatrix w w i j * x j) := fun i ↦ by
    simp_rw [Finset.mul_sum]
    exact hasSum_sum fun j _ ↦ hsum_entry i j
  have hsum_all :
      HasSum (fun k : ℕ ↦ ∑ i : Fin n, x i * ∑ j : Fin n, expInnerTerm w w k i j * x j)
        (∑ i : Fin n, x i * ∑ j : Fin n, expInnerMatrix w w i j * x j) :=
    hasSum_sum (s := Finset.univ) fun i _ ↦ hsum_j i
  rw [← hsum_all.tsum_eq]
  exact tsum_nonneg hterm_quad

/-- Largest singular value bound (`lem:eigbound`, sharp repair for general `v, w`):
`σ_0(expInnerMatrix v w) ≤ n * exp(d ‖v‖_∞ ‖w‖_∞)`. -/
theorem singularValues_expInnerMatrix_zero_le {n d : ℕ} (v w : Config n d) :
    (Matrix.toEuclideanLin (expInnerMatrix v w)).singularValues 0 ≤
      (n : ℝ) * Real.exp ((d : ℝ) * configSupNorm v * configSupNorm w) := by
  let T := Matrix.toEuclideanLin (expInnerMatrix v w)
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)) ≤ 0 := by simp
    rw [T.singularValues_of_finrank_le_right hfr]
    simp
  · let b := T.rightSingularBasis
    have hi : (0 : ℕ) < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
      simpa using hn_pos
    let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨0, hi⟩
    have hnorm : T.singularValues 0 = ‖T (b idx)‖ := (T.norm_apply_rightSingularBasis idx).symm
    have hle :
        ‖T (b idx)‖ ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (expInnerMatrix v w)‖ := by
      simpa [T, Matrix.toEuclideanCLM_apply] using
        (ContinuousLinearMap.le_opNorm
          (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (expInnerMatrix v w)) (b idx)).trans_eq
          (by rw [b.orthonormal.1 idx, mul_one])
    exact hnorm.trans_le (hle.trans (norm_toEuclideanCLM_expInnerMatrix_le v w))

/-- Singular value decay bound (`lem:eigbound`, sharp repair for general `v, w` under `μ ≤ 1/2`):
for `μ = d ‖v‖_∞ ‖w‖_∞ ≤ 1/2` and `L = choose (p + d - 1) d`,
`σ_L(expInnerMatrix v w) ≤ (2n / p!) * μ^p`. -/
theorem singularValues_expInnerMatrix_le {n d p : ℕ} (v w : Config n d)
    (hμ : (d : ℝ) * configSupNorm v * configSupNorm w ≤ 1 / 2) :
    (Matrix.toEuclideanLin (expInnerMatrix v w)).singularValues (Nat.choose (p + d - 1) d) ≤
      2 * (n : ℝ) / (Nat.factorial p : ℝ) *
        ((d : ℝ) * configSupNorm v * configSupNorm w) ^ p := by
  let T := Matrix.toEuclideanLin (expInnerMatrix v w)
  let L : ℕ := Nat.choose (p + d - 1) d
  have hμ_nn : 0 ≤ (d : ℝ) * configSupNorm v * configSupNorm w :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg d) (configSupNorm_nonneg v)) (configSupNorm_nonneg w)
  by_cases hLn : n ≤ L
  · have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) ≤ L := by simpa using hLn
    rw [T.singularValues_of_finrank_le_right hfr]
    positivity
  · push Not at hLn
    let A : Matrix (Fin n) (Fin n) ℝ := ∑ k ∈ Finset.range p, expInnerTerm v w k
    let E : Matrix (Fin n) (Fin n) ℝ := expInnerMatrix v w - A
    have hrank : A.rank ≤ L := rank_sum_expInnerTerm_le v w
    let V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.ker (Matrix.toEuclideanLin A)
    have hdimV : n - L ≤ Module.finrank ℝ V := by
      have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.toEuclideanLin A)
      rw [← Matrix.rank_eq_finrank_range_toEuclideanLin] at h1
      have h2 : A.rank + Module.finrank ℝ V = n := by simpa [V] using h1
      omega
    let b := T.rightSingularBasis
    let s : Finset (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) :=
      Finset.univ.filter fun i ↦ (i : ℕ) ≤ L
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := b.spanIndices (s : Set _)
    have hcard_s : s.card = L + 1 := by
      have hs_eq : s = (Finset.range (L + 1)).attachFin fun m hm ↦ by
          have := Finset.mem_range.mp hm
          have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
          omega := by
        ext i
        simp [s]
      rw [hs_eq, Finset.card_attachFin, Finset.card_range]
    have hdimW : Module.finrank ℝ W = L + 1 := by
      simpa [W] using (b.finrank_spanIndices s).trans hcard_s
    have hinf_ne : V ⊓ W ≠ ⊥ := by
      intro hbot
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq V W
      rw [hbot, finrank_bot, add_zero] at hsup
      have hle_n : Module.finrank ℝ ↥(V ⊔ W) ≤ n := by
        simpa using Submodule.finrank_le (V ⊔ W)
      omega
    obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne
    have hxV : x ∈ V := hx_mem.1
    have hxW : x ∈ W := hx_mem.2
    have hAx : Matrix.toEuclideanLin A x = 0 := LinearMap.mem_ker.mp hxV
    have hsing : T.singularValues L * ‖x‖ ≤ ‖T x‖ := by
      refine T.singularValues_mul_norm_le_norm_apply ?_
      simpa [W, s, b] using hxW
    have hTx : T x = Matrix.toEuclideanLin E x := by
      have hME : expInnerMatrix v w = A + E := (add_sub_cancel A _).symm
      have hT_eq : T = Matrix.toEuclideanLin (A + E) := by
        simpa [T] using congrArg Matrix.toEuclideanLin hME
      rw [hT_eq, map_add, LinearMap.add_apply, hAx, zero_add]
    have hEx : ‖T x‖ ≤
        (2 * (n : ℝ) / (Nat.factorial p : ℝ) *
          ((d : ℝ) * configSupNorm v * configSupNorm w) ^ p) * ‖x‖ := by
      rw [hTx, show Matrix.toEuclideanLin E x =
        Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) E x from rfl]
      exact (ContinuousLinearMap.le_opNorm _ x).trans
        (mul_le_mul_of_nonneg_right (norm_toEuclideanCLM_expInnerMatrix_sub_sum_le v w hμ)
          (norm_nonneg x))
    exact le_of_mul_le_mul_right (hsing.trans hEx) (norm_pos_iff.mpr hx_ne)

/-- Largest eigenvalue bound (`lem:eigbound`, symmetric PSD case `v = w`):
`|(expInnerMatrix w w).eigenvalues₀ k| ≤ n * exp(d ‖w‖_∞^2)`. -/
theorem eigenvalues₀_expInnerMatrix_self_zero_le {n d : ℕ} (w : Config n d) (k : Fin n) :
    |(expInnerMatrix_self_isHermitian w).eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm k)| ≤
      (n : ℝ) * Real.exp ((d : ℝ) * configSupNorm w * configSupNorm w) := by
  refine (expInnerMatrix_self_isHermitian w).abs_eigenvalues₀_le_of_entry_le
    (β := Real.exp ((d : ℝ) * configSupNorm w * configSupNorm w)) (fun i j ↦ ?_)
    (Fin.cast (Fintype.card_fin n).symm k) |>.trans_eq (by simp)
  rw [Real.norm_eq_abs, expInnerMatrix_apply, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by
    simpa [expInnerTerm_apply] using abs_expInnerTerm_apply_le w w 1 i j))

/-- Eigenvalue decay bound (`lem:eigbound`, symmetric PSD case `v = w`):
for `μ = d ‖w‖_∞^2 ≤ 1/2` and `choose (p + d - 1) d ≤ k`,
`|(expInnerMatrix w w).eigenvalues₀ k| ≤ (2n / p!) * μ^p`. -/
theorem eigenvalues₀_expInnerMatrix_self_le {n d p : ℕ} (w : Config n d)
    (hμ : (d : ℝ) * configSupNorm w * configSupNorm w ≤ 1 / 2)
    {k : Fin n} (hk : Nat.choose (p + d - 1) d ≤ (k : ℕ)) :
    |(expInnerMatrix_self_isHermitian w).eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm k)| ≤
      2 * (n : ℝ) / (Nat.factorial p : ℝ) *
        ((d : ℝ) * configSupNorm w * configSupNorm w) ^ p := by
  let A : Matrix (Fin n) (Fin n) ℝ := ∑ r ∈ Finset.range p, expInnerTerm w w r
  let E : Matrix (Fin n) (Fin n) ℝ := expInnerMatrix w w - A
  have hA_herm : A.IsHermitian := by
    ext i j
    simp only [A, Matrix.conjTranspose_apply, Matrix.sum_apply, star_trivial, expInnerTerm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
    simp only [Matrix.vecMulVec_apply, Finset.prod_div_distrib]
    ring
  have hE_herm : E.IsHermitian := (expInnerMatrix_self_isHermitian w).sub hA_herm
  have hrank : (expInnerMatrix w w - E).rank ≤ (k : ℕ) := by
    rw [show expInnerMatrix w w - E = A from sub_sub_cancel _ _]
    exact (rank_sum_expInnerTerm_le w w).trans hk
  have hk_nn : 0 ≤ (expInnerMatrix_self_isHermitian w).eigenvalues₀
      (Fin.cast (Fintype.card_fin n).symm k) :=
    (expInnerMatrix_self_posSemidef w).eigenvalues₀_nonneg _
  rw [abs_of_nonneg hk_nn]
  let idx0 : Fin (Fintype.card (Fin n)) :=
    Fin.cast (Fintype.card_fin n).symm ⟨0, Nat.zero_lt_of_lt k.isLt⟩
  have hle_E := (expInnerMatrix_self_isHermitian w).eigenvalues₀_le_of_rank_sub_le hE_herm
    hrank (i := idx0) (k := Fin.cast (Fintype.card_fin n).symm k) (by simp [idx0])
  have hE_abs : |hE_herm.eigenvalues₀ idx0| ≤
      2 * (n : ℝ) / (Nat.factorial p : ℝ) *
        ((d : ℝ) * configSupNorm w * configSupNorm w) ^ p := by
    refine (hE_herm.abs_eigenvalues₀_le_of_entry_le
      (β := 2 * ((d : ℝ) * configSupNorm w * configSupNorm w) ^ p / (Nat.factorial p : ℝ))
      (fun i j ↦ ?_) idx0).trans_eq (by simp [mul_div_assoc]; ring)
    simpa [E, A, Real.norm_eq_abs] using abs_expInnerMatrix_sub_sum_le w w hμ i j
  exact hle_E.trans ((le_abs_self _).trans hE_abs)

/-- Counterexample to the literal eigenvalue phrasing of `lem:eigbound` (`main_jml.tex:1356-1363`)
in the non-symmetric case `v ≠ w`: for `n = 3`, `d = 1`, `p = 2`, `L = choose 2 1 = 2`, there exist
distinct-coordinate vectors `v, w : Config 3 1` with `0 < μ ≤ 1/2` such that every complex
eigenvalue `z` (root of `charpoly`) of `expInnerMatrix v w` satisfies `(2n / p!) μ^p < ‖z‖`. -/
theorem expInnerMatrix_eigenvalue_bound_counterexample :
    ∃ (v w : Config 3 1),
      let μ : ℝ := (1 : ℝ) * configSupNorm v * configSupNorm w
      0 < μ ∧ μ ≤ 1 / 2 ∧
      (∀ i j : Fin 3, i ≠ j → v i ≠ v j ∧ w i ≠ w j) ∧
      ∀ z : ℂ, Polynomial.IsRoot ((expInnerMatrix v w).map (algebraMap ℝ ℂ)).charpoly z →
        (2 * (3 : ℝ) / (Nat.factorial 2 : ℝ)) * μ ^ 2 < ‖z‖ := by
  let v : Config 3 1 := fun i ↦ WithLp.toLp 2 (fun _ ↦
    match i with | 0 => -1 / 500 | 1 => 1 / 2000 | 2 => 3 / 2000)
  let w : Config 3 1 := fun j ↦ WithLp.toLp 2 (fun _ ↦
    match j with | 0 => 1 / 2 | 1 => -1 | 2 => 1)
  have hv_sup : configSupNorm v = 1 / 500 := by
    rw [configSupNorm_def, dite_eq_left ⟨by omega, by omega⟩]
    refine le_antisymm (Finset.sup'_le _ _ fun q _ ↦ ?_) ?_
    · fin_cases q <;> norm_num [v]
    · exact Finset.le_sup'_of_le _ (Finset.mem_univ ((0 : Fin 3), (0 : Fin 1))) (by norm_num [v])
  have hw_sup : configSupNorm w = 1 := by
    rw [configSupNorm_def, dite_eq_left ⟨by omega, by omega⟩]
    refine le_antisymm (Finset.sup'_le _ _ fun q _ ↦ ?_) ?_
    · fin_cases q <;> norm_num [w]
    · exact Finset.le_sup'_of_le _ (Finset.mem_univ ((1 : Fin 3), (0 : Fin 1))) (by norm_num [w])
  refine ⟨v, w, ?_, ?_, ?_, ?_⟩
  · simp only [hv_sup, hw_sup]; norm_num
  · simp only [hv_sup, hw_sup]; norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | (refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
          have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u.ofLp 0) h <;>
          norm_num [v, w] at h0)
  · intro z hroot
    have hμ_eq : (1 : ℝ) * configSupNorm v * configSupNorm w = 1 / 500 := by
      simp [hv_sup, hw_sup]
    rw [hμ_eq]
    have hbound_val : (2 * (3 : ℝ) / (Nat.factorial 2 : ℝ)) * (1 / 500 : ℝ) ^ 2 = 3 / 250000 := by
      norm_num [Nat.factorial]
    rw [hbound_val]
    by_contra hle
    push Not at hle
    let M : Matrix (Fin 3) (Fin 3) ℝ := expInnerMatrix v w
    let P : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
      ∑ m ∈ Finset.range 4, ⟪v i, w j⟫_ℝ ^ m / (Nat.factorial m : ℝ)
    have hinner_bd : ∀ i j : Fin 3, |⟪v i, w j⟫_ℝ| ≤ 1 / 500 := fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [PiLp.inner_apply, v, w] <;> norm_num
    have hM_P_entry : ∀ i j : Fin 3, |M i j - P i j| ≤ 10 ^ (-12 : ℤ) := fun i j ↦ by
      have h1 := Real.exp_bound ((hinner_bd i j).trans (by norm_num)) (n := 4) (by norm_num)
      have hpow : |⟪v i, w j⟫_ℝ| ^ 4 ≤ (1 / 500 : ℝ) ^ 4 :=
        pow_le_pow_left₀ (abs_nonneg _) (hinner_bd i j) 4
      have hnum : (1 / 500 : ℝ) ^ 4 * (((4 : ℕ).succ : ℝ) / ((Nat.factorial 4 : ℝ) * 4)) ≤
          10 ^ (-12 : ℤ) := by
        norm_num [Nat.factorial]
      exact h1.trans ((mul_le_mul_of_nonneg_right hpow (by positivity)).trans hnum)
    have hM_abs_half : ∀ i j : Fin 3, |M i j| ≤ 3 / 2 := fun i j ↦ by
      have hb := Real.exp_bound ((hinner_bd i j).trans (by norm_num)) (n := 1) (by norm_num)
      have hsum1 : (∑ m ∈ Finset.range 1, ⟪v i, w j⟫_ℝ ^ m / (Nat.factorial m : ℝ)) = 1 := by
        simp
      have hfac1 : (((1 : ℕ).succ : ℝ) / ((Nat.factorial 1 : ℝ) * ((1 : ℕ) : ℝ))) = 2 := by
        norm_num
      rw [hsum1, pow_one, hfac1] at hb
      have habs : |M i j| ≤ 1 + |M i j - 1| := by
        simpa using abs_add_le (1 : ℝ) (M i j - 1)
      have h1 : |M i j - 1| ≤ 2 / 500 := by
        dsimp [M]
        linarith [hinner_bd i j]
      linarith
    have hM_abs : ∀ i j : Fin 3, |M i j| ≤ 2 := fun i j ↦
      (hM_abs_half i j).trans (by norm_num)
    have hP_abs : ∀ i j : Fin 3, |P i j| ≤ 2 := fun i j ↦ by
      have habs : |P i j| ≤ |M i j| + |M i j - P i j| := by
        have := abs_add_le (M i j) (P i j - M i j)
        simpa [abs_sub_comm] using this
      have h12 : (10 : ℝ) ^ (-12 : ℤ) ≤ 1 / 4 := by norm_num
      exact habs.trans
        ((add_le_add (hM_abs_half i j) ((hM_P_entry i j).trans h12)).trans (by norm_num))
    have hprod3_diff : ∀ a b c a' b' c' : ℝ,
        |a| ≤ 2 → |b| ≤ 2 → |c| ≤ 2 → |a'| ≤ 2 → |b'| ≤ 2 → |c'| ≤ 2 →
        |a - a'| ≤ 10 ^ (-12 : ℤ) → |b - b'| ≤ 10 ^ (-12 : ℤ) →
        |c - c'| ≤ 10 ^ (-12 : ℤ) →
        |a * b * c - a' * b' * c'| ≤ 12 * 10 ^ (-12 : ℤ) :=
      fun a b c a' b' c' ha hb hc ha' hb' hc' da db dc ↦ by
        have hid : a * b * c - a' * b' * c' =
            (a - a') * (b * c) + a' * ((b - b') * c) + a' * (b' * (c - c')) := by ring
        rw [hid]
        calc |(a - a') * (b * c) + a' * ((b - b') * c) + a' * (b' * (c - c'))|
            ≤ |(a - a') * (b * c) + a' * ((b - b') * c)| + |a' * (b' * (c - c'))| :=
              abs_add_le _ _
          _ ≤ (|(a - a') * (b * c)| + |a' * ((b - b') * c)|) + |a' * (b' * (c - c'))| :=
              add_le_add (abs_add_le _ _) le_rfl
          _ = |a - a'| * (|b| * |c|) + |a'| * (|b - b'| * |c|) + |a'| * (|b'| * |c - c'|) := by
              simp only [abs_mul]
          _ ≤ 10 ^ (-12 : ℤ) * (2 * 2) + 2 * (10 ^ (-12 : ℤ) * 2) + 2 * (2 * 10 ^ (-12 : ℤ)) := by
              gcongr
          _ = 12 * 10 ^ (-12 : ℤ) := by ring
    have hprod2_diff : ∀ a b a' b' : ℝ,
        |a| ≤ 2 → |b| ≤ 2 → |a'| ≤ 2 → |b'| ≤ 2 →
        |a - a'| ≤ 10 ^ (-12 : ℤ) → |b - b'| ≤ 10 ^ (-12 : ℤ) →
        |a * b - a' * b'| ≤ 4 * 10 ^ (-12 : ℤ) := fun a b a' b' ha hb ha' hb' da db ↦ by
      have hid : a * b - a' * b' = (a - a') * b + a' * (b - b') := by ring
      rw [hid]
      calc |(a - a') * b + a' * (b - b')|
          ≤ |(a - a') * b| + |a' * (b - b')| := abs_add_le _ _
        _ = |a - a'| * |b| + |a'| * |b - b'| := by simp only [abs_mul]
        _ ≤ 10 ^ (-12 : ℤ) * 2 + 2 * 10 ^ (-12 : ℤ) := by gcongr
        _ = 4 * 10 ^ (-12 : ℤ) := by ring
    have habs_sub : ∀ a b : ℝ, |a - b| ≤ |a| + |b| := fun a b ↦ by
      simpa [sub_eq_add_neg] using abs_add_le a (-b)
    have hdet_diff : |M.det - P.det| ≤ 72 * 10 ^ (-12 : ℤ) := by
      rw [Matrix.det_fin_three M, Matrix.det_fin_three P]
      have hterm := fun i₁ j₁ i₂ j₂ i₃ j₃ ↦
        hprod3_diff (M i₁ j₁) (M i₂ j₂) (M i₃ j₃) (P i₁ j₁) (P i₂ j₂) (P i₃ j₃)
          (hM_abs i₁ j₁) (hM_abs i₂ j₂) (hM_abs i₃ j₃)
          (hP_abs i₁ j₁) (hP_abs i₂ j₂) (hP_abs i₃ j₃)
          (hM_P_entry i₁ j₁) (hM_P_entry i₂ j₂) (hM_P_entry i₃ j₃)
      have hid : (M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1 - M 0 1 * M 1 0 * M 2 2 +
            M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 - M 0 2 * M 1 1 * M 2 0) -
          (P 0 0 * P 1 1 * P 2 2 - P 0 0 * P 1 2 * P 2 1 - P 0 1 * P 1 0 * P 2 2 +
            P 0 1 * P 1 2 * P 2 0 + P 0 2 * P 1 0 * P 2 1 - P 0 2 * P 1 1 * P 2 0) =
          (M 0 0 * M 1 1 * M 2 2 - P 0 0 * P 1 1 * P 2 2) -
          (M 0 0 * M 1 2 * M 2 1 - P 0 0 * P 1 2 * P 2 1) -
          (M 0 1 * M 1 0 * M 2 2 - P 0 1 * P 1 0 * P 2 2) +
          (M 0 1 * M 1 2 * M 2 0 - P 0 1 * P 1 2 * P 2 0) +
          (M 0 2 * M 1 0 * M 2 1 - P 0 2 * P 1 0 * P 2 1) -
          (M 0 2 * M 1 1 * M 2 0 - P 0 2 * P 1 1 * P 2 0) := by ring
      have htri6 : ∀ x₁ x₂ x₃ x₄ x₅ x₆ : ℝ,
          |x₁ - x₂ - x₃ + x₄ + x₅ - x₆| ≤ |x₁| + |x₂| + |x₃| + |x₄| + |x₅| + |x₆| :=
        fun x₁ x₂ x₃ x₄ x₅ x₆ ↦ by
          have h1 := habs_sub (x₁ - x₂ - x₃ + x₄ + x₅) x₆
          have h2 := abs_add_le (x₁ - x₂ - x₃ + x₄) x₅
          have h3 := abs_add_le (x₁ - x₂ - x₃) x₄
          have h4 := habs_sub (x₁ - x₂) x₃
          have h5 := habs_sub x₁ x₂
          linarith
      rw [hid]
      have hle_sum := htri6
        (M 0 0 * M 1 1 * M 2 2 - P 0 0 * P 1 1 * P 2 2)
        (M 0 0 * M 1 2 * M 2 1 - P 0 0 * P 1 2 * P 2 1)
        (M 0 1 * M 1 0 * M 2 2 - P 0 1 * P 1 0 * P 2 2)
        (M 0 1 * M 1 2 * M 2 0 - P 0 1 * P 1 2 * P 2 0)
        (M 0 2 * M 1 0 * M 2 1 - P 0 2 * P 1 0 * P 2 1)
        (M 0 2 * M 1 1 * M 2 0 - P 0 2 * P 1 1 * P 2 0)
      have t1 := hterm 0 0 1 1 2 2
      have t2 := hterm 0 0 1 2 2 1
      have t3 := hterm 0 1 1 0 2 2
      have t4 := hterm 0 1 1 2 2 0
      have t5 := hterm 0 2 1 0 2 1
      have t6 := hterm 0 2 1 1 2 0
      linarith
    let c1 : Matrix (Fin 3) (Fin 3) ℝ → ℝ := fun A ↦
      (A 1 1 * A 2 2 - A 1 2 * A 2 1) + (A 0 0 * A 2 2 - A 0 2 * A 2 0) +
        (A 0 0 * A 1 1 - A 0 1 * A 1 0)
    have hc1_diff : |c1 M - c1 P| ≤ 24 * 10 ^ (-12 : ℤ) := by
      have hm := fun i₁ j₁ i₂ j₂ ↦
        hprod2_diff (M i₁ j₁) (M i₂ j₂) (P i₁ j₁) (P i₂ j₂)
          (hM_abs i₁ j₁) (hM_abs i₂ j₂) (hP_abs i₁ j₁) (hP_abs i₂ j₂)
          (hM_P_entry i₁ j₁) (hM_P_entry i₂ j₂)
      have hid : c1 M - c1 P =
          ((M 1 1 * M 2 2 - P 1 1 * P 2 2) - (M 1 2 * M 2 1 - P 1 2 * P 2 1)) +
          ((M 0 0 * M 2 2 - P 0 0 * P 2 2) - (M 0 2 * M 2 0 - P 0 2 * P 2 0)) +
          ((M 0 0 * M 1 1 - P 0 0 * P 1 1) - (M 0 1 * M 1 0 - P 0 1 * P 1 0)) := by
        simp only [c1]; ring
      have htri6' : ∀ x₁ x₂ x₃ x₄ x₅ x₆ : ℝ,
          |(x₁ - x₂) + (x₃ - x₄) + (x₅ - x₆)| ≤ |x₁| + |x₂| + |x₃| + |x₄| + |x₅| + |x₆| :=
        fun x₁ x₂ x₃ x₄ x₅ x₆ ↦ by
          have h1 := abs_add_le ((x₁ - x₂) + (x₃ - x₄)) (x₅ - x₆)
          have h2 := abs_add_le (x₁ - x₂) (x₃ - x₄)
          have h3 := habs_sub x₁ x₂
          have h4 := habs_sub x₃ x₄
          have h5 := habs_sub x₅ x₆
          linarith
      rw [hid]
      have hle_sum := htri6'
        (M 1 1 * M 2 2 - P 1 1 * P 2 2) (M 1 2 * M 2 1 - P 1 2 * P 2 1)
        (M 0 0 * M 2 2 - P 0 0 * P 2 2) (M 0 2 * M 2 0 - P 0 2 * P 2 0)
        (M 0 0 * M 1 1 - P 0 0 * P 1 1) (M 0 1 * M 1 0 - P 0 1 * P 1 0)
      have h1 := hm 1 1 2 2; have h2 := hm 1 2 2 1
      have h3 := hm 0 0 2 2; have h4 := hm 0 2 2 0
      have h5 := hm 0 0 1 1; have h6 := hm 0 1 1 0
      linarith
    have hP_val : ∀ i j : Fin 3, P i j =
        1 + ⟪v i, w j⟫_ℝ + ⟪v i, w j⟫_ℝ ^ 2 / 2 + ⟪v i, w j⟫_ℝ ^ 3 / 6 := fun i j ↦ by
      simp [P, Finset.sum_range_succ, Nat.factorial]
    have hP_det_lb : (6 : ℝ) * 10 ^ (-9 : ℤ) ≤ |P.det| := by
      rw [Matrix.det_fin_three P]
      simp only [hP_val, PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, v, w]
      norm_num
    have hP_c1_ub : |c1 P| ≤ 10 ^ (-5 : ℤ) := by
      simp only [c1, hP_val, PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, v, w]
      norm_num
    have hM_det_lb : (5 : ℝ) * 10 ^ (-9 : ℤ) ≤ |M.det| := by
      have : |P.det| ≤ |M.det| + |M.det - P.det| := by
        have := abs_add_le (M.det) (P.det - M.det)
        simpa [abs_sub_comm] using this
      linarith [show (72 : ℝ) * 10 ^ (-12 : ℤ) ≤ 10 ^ (-9 : ℤ) by norm_num]
    have hM_c1_ub : |c1 M| ≤ 2 * 10 ^ (-5 : ℤ) := by
      have : |c1 M| ≤ |c1 P| + |c1 M - c1 P| := by
        simpa using abs_add_le (c1 P) (c1 M - c1 P)
      linarith [show (24 : ℝ) * 10 ^ (-12 : ℤ) ≤ 10 ^ (-5 : ℤ) by norm_num]
    have hM_tr_ub : |M 0 0 + M 1 1 + M 2 2| ≤ 6 := by
      have h1 := abs_add_le (M 0 0 + M 1 1) (M 2 2)
      have h2 := abs_add_le (M 0 0) (M 1 1)
      linarith [hM_abs 0 0, hM_abs 1 1, hM_abs 2 2]
    have hpoly : z ^ 3 - ((M 0 0 + M 1 1 + M 2 2 : ℝ) : ℂ) * z ^ 2 +
        ((c1 M : ℝ) : ℂ) * z - ((M.det : ℝ) : ℂ) = 0 := by
      have heval : (M.map (algebraMap ℝ ℂ)).charpoly.eval z = 0 := hroot
      change (Polynomial.evalRingHom z) (M.map (algebraMap ℝ ℂ)).charpoly = 0 at heval
      rw [Matrix.charpoly, RingHom.map_det] at heval
      let Q : Matrix (Fin 3) (Fin 3) ℂ :=
        ((M.map (algebraMap ℝ ℂ)).charmatrix).map (Polynomial.evalRingHom z)
      have hQ_eq : Q = Matrix.of fun i j : Fin 3 ↦
          (if i = j then z else 0) - ((M i j : ℝ) : ℂ) := by
        ext i j
        by_cases hij : i = j <;>
          simp [Q, hij]
      have hQ_det : Q.det = z ^ 3 - ((M 0 0 + M 1 1 + M 2 2 : ℝ) : ℂ) * z ^ 2 +
          ((c1 M : ℝ) : ℂ) * z - ((M.det : ℝ) : ℂ) := by
        rw [hQ_eq, Matrix.det_fin_three, Matrix.det_fin_three]
        simp [c1]
        ring
      change Q.det = 0 at heval
      rwa [hQ_det] at heval
    have hdet_eq : ((M.det : ℝ) : ℂ) =
        z ^ 3 - ((M 0 0 + M 1 1 + M 2 2 : ℝ) : ℂ) * z ^ 2 + ((c1 M : ℝ) : ℂ) * z :=
      sub_eq_zero.mp hpoly |>.symm
    have hdet_ub : |M.det| ≤
        ‖z‖ ^ 3 + |M 0 0 + M 1 1 + M 2 2| * ‖z‖ ^ 2 + |c1 M| * ‖z‖ := by
      have hn := congrArg norm hdet_eq
      rw [Complex.norm_real, Real.norm_eq_abs] at hn
      rw [hn]
      calc ‖z ^ 3 - ((M 0 0 + M 1 1 + M 2 2 : ℝ) : ℂ) * z ^ 2 + ((c1 M : ℝ) : ℂ) * z‖
          ≤ ‖z ^ 3 - ((M 0 0 + M 1 1 + M 2 2 : ℝ) : ℂ) * z ^ 2‖ +
              ‖((c1 M : ℝ) : ℂ) * z‖ := norm_add_le _ _
        _ ≤ (‖z ^ 3‖ + ‖((M 0 0 + M 1 1 + M 2 2 : ℝ) : ℂ) * z ^ 2‖) +
              ‖((c1 M : ℝ) : ℂ) * z‖ := by gcongr; exact norm_sub_le _ _
        _ = ‖z‖ ^ 3 + |M 0 0 + M 1 1 + M 2 2| * ‖z‖ ^ 2 + |c1 M| * ‖z‖ := by
            simp only [norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hrhs_ub : ‖z‖ ^ 3 + |M 0 0 + M 1 1 + M 2 2| * ‖z‖ ^ 2 + |c1 M| * ‖z‖ ≤
        (3 / 250000 : ℝ) ^ 3 + 6 * (3 / 250000 : ℝ) ^ 2 +
          (2 * 10 ^ (-5 : ℤ)) * (3 / 250000 : ℝ) := by
      gcongr
    have hnum_lt :
        (3 / 250000 : ℝ) ^ 3 + 6 * (3 / 250000 : ℝ) ^ 2 + (2 * 10 ^ (-5 : ℤ)) * (3 / 250000 : ℝ) <
          (5 : ℝ) * 10 ^ (-9 : ℤ) := by norm_num
    have hchain : (5 : ℝ) * 10 ^ (-9 : ℤ) < (5 : ℝ) * 10 ^ (-9 : ℤ) :=
      (hM_det_lb.trans (hdet_ub.trans hrhs_ub)).trans_lt hnum_lt
    exact lt_irrefl _ hchain

/-- Low-rank Taylor perturbation determinant bound (`prop:detbound`, `lem:eigbound`):
for `ν = 2 √(d ‖v‖_∞ ‖w‖_∞) ≤ 1`, `choose (p + d - 1) d ≤ n / 2`, and `4 n^2 ≤ p!`,
`|det((exp ⟪v_i, w_j⟫)_{ij})| ≤ (ν / 2)^{p n}`. -/
theorem abs_det_expInnerMatrix_le {n d p : ℕ} (v w : Config n d)
    (hν : 2 * Real.sqrt ((d : ℝ) * configSupNorm v * configSupNorm w) ≤ 1)
    (hchoose : Nat.choose (p + d - 1) d ≤ n / 2)
    (hfact : 4 * n ^ 2 ≤ Nat.factorial p) :
    |(expInnerMatrix v w).det| ≤
      (2 * Real.sqrt ((d : ℝ) * configSupNorm v * configSupNorm w) / 2) ^ (p * n) := by
  set μ : ℝ := (d : ℝ) * configSupNorm v * configSupNorm w
  set ν : ℝ := 2 * Real.sqrt μ
  have hμ_nn : 0 ≤ μ :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg d) (configSupNorm_nonneg v)) (configSupNorm_nonneg w)
  have hν_half : ν / 2 = Real.sqrt μ := by simp only [ν]; ring
  have hν_half_sq : (ν / 2) ^ 2 = μ := by rw [hν_half, Real.sq_sqrt hμ_nn]
  have hμ_le : μ ≤ 1 / 4 := by
    have h1 : ν / 2 ≤ 1 / 2 := by linarith
    have h2 : (ν / 2) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    linarith [hν_half_sq]
  cases Nat.eq_zero_or_pos n with
  | inl hn0 =>
      subst hn0
      simp
  | inr hn_pos =>
      let L : ℕ := Nat.choose (p + d - 1) d
      let A : Matrix (Fin n) (Fin n) ℝ := ∑ k ∈ Finset.range p, expInnerTerm v w k
      let E : Matrix (Fin n) (Fin n) ℝ := expInnerMatrix v w - A
      have hrank : A.rank ≤ L := rank_sum_expInnerTerm_le v w
      have hM_op : ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (expInnerMatrix v w)‖ ≤
          2 * (n : ℝ) := by
        have hexp1 : Real.exp (1 : ℝ) ≤ 4 := le_trans Real.exp_one_lt_d9.le (by norm_num)
        have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          refine le_of_sq_le_sq ?_ zero_le_two
          rw [← Real.exp_nat_mul]; norm_num; exact hexp1
        exact (norm_toEuclideanCLM_expInnerMatrix_le v w).trans
          ((mul_le_mul_of_nonneg_left
            ((Real.exp_le_exp.mpr (by linarith)).trans hexp_half) (Nat.cast_nonneg n)).trans_eq
            (by ring))
      have hE_op : ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) E‖ ≤
          μ ^ p / (2 * (n : ℝ)) := by
        have h1 := norm_toEuclideanCLM_expInnerMatrix_sub_sum_le (p := p) v w (by linarith)
        have hfact_r : 4 * (n : ℝ) ^ 2 ≤ (Nat.factorial p : ℝ) := by exact_mod_cast hfact
        have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
        have h2 : 2 * (n : ℝ) / (Nat.factorial p : ℝ) * μ ^ p ≤ μ ^ p / (2 * (n : ℝ)) := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [pow_nonneg hμ_nn p]
        exact h1.trans h2
      have hdet := abs_det_le_of_rank_and_tail_bound hchoose (expInnerMatrix v w) A E
        (add_sub_cancel A _).symm hrank (by positivity) (by positivity) hM_op hE_op
      have h2n_ge : (1 : ℝ) ≤ 2 * (n : ℝ) := by
        have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn_pos
        linarith
      have h2L_le : 2 * L ≤ n := by omega
      have hsub_ge : L ≤ n - L := by omega
      have hpow_split : (2 * (n : ℝ)) ^ L * (μ ^ p / (2 * (n : ℝ))) ^ (n - L) ≤
          (μ ^ p) ^ (n - L) := by
        rw [div_pow, mul_div_assoc']
        have hden : (2 * (n : ℝ)) ^ L ≤ (2 * (n : ℝ)) ^ (n - L) :=
          pow_le_pow_right₀ h2n_ge hsub_ge
        rw [div_le_iff₀ (by positivity)]
        exact (mul_le_mul_of_nonneg_right hden (pow_nonneg (pow_nonneg hμ_nn p) _)).trans_eq
          (mul_comm _ _)
      have hfinal : (μ ^ p) ^ (n - L) ≤ (ν / 2) ^ (p * n) := by
        rw [← hν_half_sq, ← pow_mul, ← pow_mul]
        have hexp_le : p * n ≤ 2 * (p * (n - L)) := by
          rw [← mul_assoc 2 p (n - L), mul_comm 2 p, mul_assoc p 2 (n - L)]
          exact Nat.mul_le_mul_left p (by omega)
        have hbase_nn : 0 ≤ ν / 2 := by rw [hν_half]; exact Real.sqrt_nonneg _
        have hbase_le : ν / 2 ≤ 1 := by linarith
        exact pow_le_pow_of_le_one hbase_nn hbase_le hexp_le
      exact hdet.trans (hpow_split.trans hfinal)

/-- Existence of polynomial degree `p = Ω(n^{1/d})` satisfying `choose (p + d - 1) d ≤ n / 2`
and `4 n^2 ≤ p!` for all sufficiently large `n`. -/
theorem exists_poly_choose_and_factorial_bound {d : ℕ} (hd : 0 < d) :
    ∃ c_p > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∃ p : ℕ,
      Nat.choose (p + d - 1) d ≤ n / 2 ∧
      4 * n ^ 2 ≤ Nat.factorial p ∧
      c_p * (n : ℝ) ^ (1 / (d : ℝ)) ≤ p := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let α : ℝ := 1 / (d : ℝ)
  have hα_pos : 0 < α := by positivity
  let c₀ : ℝ := (1 / 2 : ℝ) ^ α / 2
  have hc₀_pos : 0 < c₀ := by positivity
  refine ⟨c₀ / 2, by positivity, ?_⟩
  have htend_p : Tendsto (fun n : ℕ ↦ c₀ * (n : ℝ) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα_pos).comp tendsto_natCast_atTop_atTop |>.const_mul_atTop hc₀_pos
  have hbound_n : ∀ᶠ n : ℕ in atTop, 4 * (n : ℝ) ^ 2 ≤
      ((Nat.floor (c₀ * (n : ℝ) ^ α) : ℕ) : ℝ) ^ (2 * d + 1) := by
    have hlarge : ∀ᶠ n : ℕ in atTop,
        max (2 : ℝ) (8 * (2 / c₀) ^ (2 * d)) ≤ c₀ * (n : ℝ) ^ α :=
      htend_p.eventually_ge_atTop _
    filter_upwards [hlarge, eventually_ge_atTop 1] with n hn_large _
    set x : ℝ := c₀ * (n : ℝ) ^ α
    set p : ℕ := Nat.floor x
    have hx_ge2 : 2 ≤ x := le_trans (le_max_left _ _) hn_large
    have hp_ge : x / 2 ≤ (p : ℝ) := by
      have h1 : x - 1 < (p : ℝ) := Nat.sub_one_lt_floor x
      linarith
    have hn_le : (n : ℝ) ≤ (2 / c₀) ^ d * (p : ℝ) ^ d := by
      have hn_rpow : ((n : ℝ) ^ α) ^ d = (n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
        simp [α, hd_pos.ne']
      have hxp : x ≤ 2 * (p : ℝ) := by linarith
      have hx_pow : x ^ d ≤ (2 * (p : ℝ)) ^ d := pow_le_pow_left₀ (by positivity) hxp d
      have hx_eq : x ^ d = c₀ ^ d * (n : ℝ) := by
        simp only [x, mul_pow, hn_rpow]
      rw [hx_eq, mul_pow] at hx_pow
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have hmul : (n : ℝ) * c₀ ^ d = c₀ ^ d * (n : ℝ) := mul_comm _ _
      rw [hmul]
      exact hx_pow
    have h4n2 : 4 * (n : ℝ) ^ 2 ≤ 4 * (2 / c₀) ^ (2 * d) * (p : ℝ) ^ (2 * d) := by
      calc 4 * (n : ℝ) ^ 2 ≤ 4 * ((2 / c₀) ^ d * (p : ℝ) ^ d) ^ 2 := by gcongr
        _ = 4 * (2 / c₀) ^ (2 * d) * (p : ℝ) ^ (2 * d) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm d 2]
            ring
    have hp_ge_const : 4 * (2 / c₀) ^ (2 * d) ≤ (p : ℝ) := by
      have h1 : 8 * (2 / c₀) ^ (2 * d) ≤ x := le_trans (le_max_right _ _) hn_large
      linarith
    calc 4 * (n : ℝ) ^ 2 ≤ 4 * (2 / c₀) ^ (2 * d) * (p : ℝ) ^ (2 * d) := h4n2
      _ ≤ (p : ℝ) * (p : ℝ) ^ (2 * d) :=
          mul_le_mul_of_nonneg_right hp_ge_const (by positivity)
      _ = (p : ℝ) ^ (2 * d + 1) := by ring
  filter_upwards [htend_p.eventually_ge_atTop (max (d : ℝ) (4 * (2 * d + 1) + 2)),
    hbound_n, eventually_ge_atTop 2] with n hp_large hn_pow _
  set x : ℝ := c₀ * (n : ℝ) ^ α
  set p : ℕ := Nat.floor x
  have hp_gt : x - 1 < (p : ℝ) := Nat.sub_one_lt_floor x
  have hx_ge : max (d : ℝ) (4 * (2 * d + 1) + 2) ≤ x := hp_large
  have hp_le_x : (p : ℝ) ≤ x := Nat.floor_le (by positivity)
  have hpd : d ≤ p := by
    have h1 : (d : ℝ) ≤ x := le_trans (le_max_left _ _) hx_ge
    have h2 : (d : ℝ) < (p : ℝ) + 1 := by linarith
    have h3 : d < p + 1 := by exact_mod_cast h2
    omega
  refine ⟨p, ?_, ?_, ?_⟩
  · have hchoose_le : Nat.choose (p + d - 1) d ≤ (2 * p) ^ d := by
      have h1 : Nat.choose (p + d - 1) d ≤ (p + d - 1) ^ d := Nat.choose_le_pow _ _
      have h2 : (p + d - 1) ^ d ≤ (2 * p) ^ d := Nat.pow_le_pow_left (by omega) d
      exact h1.trans h2
    have h2p_le : (2 * (p : ℝ)) ^ d ≤ (n / 2 : ℝ) := by
      have h1 : 2 * (p : ℝ) ≤ (n / 2 : ℝ) ^ α := by
        calc 2 * (p : ℝ) ≤ 2 * x := by linarith
          _ = (1 / 2 : ℝ) ^ α * (n : ℝ) ^ α := by simp only [x, c₀]; ring
          _ = ((1 / 2 : ℝ) * (n : ℝ)) ^ α :=
              (Real.mul_rpow (by positivity) (Nat.cast_nonneg n)).symm
          _ = (n / 2 : ℝ) ^ α := by ring_nf
      calc (2 * (p : ℝ)) ^ d ≤ ((n / 2 : ℝ) ^ α) ^ d :=
            pow_le_pow_left₀ (by positivity) h1 d
        _ = (n / 2 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            simp [α, hd_pos.ne']
    have h2p_nat : (2 * p) ^ d ≤ n / 2 := by
      have h2p_cast : (((2 * p) ^ d : ℕ) : ℝ) ≤ (n / 2 : ℝ) := by simpa using h2p_le
      exact Nat.le_div_iff_mul_le zero_lt_two |>.mpr (by
        have : (((2 * p) ^ d * 2 : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith
        exact_mod_cast this)
    exact hchoose_le.trans h2p_nat
  · have hm : 4 * (2 * d + 1) + 2 ≤ p := by
      have h1 : (4 * (2 * d + 1) + 2 : ℝ) ≤ x := le_trans (le_max_right _ _) hx_ge
      have h2 : (4 * (2 * d + 1) + 1 : ℝ) < (p : ℝ) := by linarith
      have h3 : 4 * (2 * d + 1) + 1 < p := by exact_mod_cast h2
      omega
    have hfact_pow : (p : ℝ) ^ (2 * d + 1) ≤ (Nat.factorial p : ℝ) := by
      have hnat : p ^ (2 * d + 1) ≤ Nat.factorial p := by
        have h1 : p ≤ 2 * (p / 2) + 1 := by omega
        have h2 : 2 * d + 1 ≤ p / 2 := by omega
        have hprod : (p / 2) ^ (p / 2) ≤ Nat.factorial p := by
          have hcard : (Finset.Ico (p / 2) p).card = p - p / 2 := Nat.card_Ico _ _
          have h1' : (p / 2) ^ (p - p / 2) ≤ ∏ k ∈ Finset.Ico (p / 2) p, k := by
            calc (p / 2) ^ (p - p / 2) = ∏ _k ∈ Finset.Ico (p / 2) p, (p / 2) := by
                  rw [Finset.prod_const, hcard]
              _ ≤ ∏ k ∈ Finset.Ico (p / 2) p, k :=
                  Finset.prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) fun k hk ↦
                    (Finset.mem_Ico.mp hk).1
          have h2' : ∏ k ∈ Finset.Ico (p / 2) p, k ≤ Nat.factorial p := by
            rw [← Finset.prod_Ico_id_eq_factorial]
            have hsub' : Finset.Ico (p / 2) p ⊆ Finset.Ico 1 (p + 1) := by
              intro k hk
              rw [Finset.mem_Ico] at hk ⊢
              omega
            exact Finset.prod_le_prod_of_subset_of_one_le hsub' fun k hk _ ↦
              (Finset.mem_Ico.mp hk).1
          exact (Nat.pow_le_pow_right (by omega) (by omega)).trans (h1'.trans h2')
        have h2pow : p ^ (2 * d + 1) ≤ (p / 2) ^ (2 * (2 * d + 1)) := by
          rw [pow_mul]
          refine Nat.pow_le_pow_left ?_ (2 * d + 1)
          have hq : 4 ≤ p / 2 := by omega
          nlinarith
        have hexp_le2 : 2 * (2 * d + 1) ≤ p / 2 := by omega
        have hbase_le2 : (p / 2) ^ (2 * (2 * d + 1)) ≤ (p / 2) ^ (p / 2) :=
          Nat.pow_le_pow_right (by omega) hexp_le2
        exact h2pow.trans (hbase_le2.trans hprod)
      exact_mod_cast hnat
    have h4n2 : (4 * n ^ 2 : ℝ) ≤ (Nat.factorial p : ℝ) := hn_pow.trans hfact_pow
    exact_mod_cast h4n2
  · have hx_ge2 : 2 ≤ x := by
      have h2le : (2 : ℝ) ≤ 4 * (2 * (d : ℝ) + 1) + 2 := by linarith [hd_pos]
      exact h2le.trans (le_trans (le_max_right _ _) hx_ge)
    linarith

end DeterminantBound

end Papers.arxiv_2205_12250

end
