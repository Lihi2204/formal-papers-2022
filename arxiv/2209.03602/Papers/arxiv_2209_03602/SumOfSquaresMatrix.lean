module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Kafshdar Goharshady, S. Hitarth,
   Fatemeh Mohammadi, Harshit J Motwani, "Template-based Program Synthesis using Stellensätze",
   arXiv:2209.03602, https://arxiv.org/abs/2209.03602. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Ring.SumsOfSquares
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.LinearAlgebra.Matrix.SemidefLDLT

/-!
# Sum-of-Squares Gram Matrices and Cholesky Decomposition (Theorems 6 and 7)

This module formalizes **Theorem 6** (`thm:sos_semi`, `main.tex:902-905`), **Theorem 7**
(`thm:chole`, `main.tex:908-910`), and their combined Cholesky–Gram representation
(`main.tex:912-915`) from Section 3.2 of *Template-based Program Synthesis using Stellensätze*
(`arXiv:2209.03602`):

- **Theorem 7 (`cholesky_iff_posSemidef`)**: a symmetric real square matrix `Q` is positive
  semidefinite iff `Q = L * Lᵀ` for a lower-triangular matrix `L` with nonnegative diagonal
  entries (proved cleanly via `PaperLib.LinearAlgebra.Matrix.SemidefLDLT`).
- **Theorem 6 (`isSOS_iff_exists_posSemidef_gram`)**: a real polynomial `p ∈ ℝ[x₁, …, xₙ]`
  of total degree at most `2 * d` is a sum of squares (`IsSumSq p`) iff `p = aᵀ Q a` for some
  positive semidefinite matrix `Q` of order `Nat.choose (n + d) d`, where `a` is the vector of
  all monomials of degree `≤ d`.
- **Cholesky–Gram Corollary (`isSOS_iff_exists_cholesky_gram`)**: `p` (of degree `≤ 2 * d`) is
  a sum of squares iff `p = aᵀ (L * Lᵀ) a` for a lower-triangular `L` with nonnegative diagonal.

All results are unconditional under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

namespace Papers.arxiv_2209_03602

public section

open MvPolynomial Matrix

/-! ### Part 1: Theorem 7 (`thm:chole`, Cholesky Decomposition) -/

section Cholesky

/-- **Theorem 7 (`thm:chole`, `main.tex:908-910`, Cholesky decomposition)**:
a symmetric real `N × N` matrix `Q` is positive semidefinite if and only if there exists a
lower-triangular real matrix `L` with nonnegative diagonal entries such that `Q = L * Lᵀ`. -/
theorem cholesky_iff_posSemidef {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) (_hsymm : Q.IsSymm) :
    Q.PosSemidef ↔
      ∃ L : Matrix (Fin N) (Fin N) ℝ,
        L.IsLowerTriangular ∧ (∀ i, 0 ≤ L i i) ∧ Q = L * Lᵀ := by
  constructor
  · intro hQ
    obtain ⟨L₀, d, hLDLT⟩ := (Matrix.posSemidef_iff_exists_isSemidefLDLT Q).1 hQ
    let Dsqrt : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal fun i ↦ Real.sqrt (d i)
    let L : Matrix (Fin N) (Fin N) ℝ := L₀ * Dsqrt
    refine ⟨L, ?_, ?_, ?_⟩
    · intro i j hij
      simp only [L, Dsqrt, Matrix.mul_diagonal]
      have hij' : i < j := hij
      rw [hLDLT.isUnitLowerTriangular.apply_of_lt hij', zero_mul]
    · intro i
      simp only [L, Dsqrt, Matrix.mul_diagonal, hLDLT.isUnitLowerTriangular.apply_diag i, one_mul]
      exact Real.sqrt_nonneg _
    · calc Q = L₀ * Matrix.diagonal d * L₀ᵀ := hLDLT.eq_mul_diagonal_mul_transpose
        _ = L₀ * (Dsqrt * Dsqrtᵀ) * L₀ᵀ := by
            congr 2
            ext i j
            simp only [Dsqrt, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
            by_cases hij : i = j
            · subst hij
              simp [Real.mul_self_sqrt (hLDLT.diag_nonneg i)]
            · simp [hij]
        _ = (L₀ * Dsqrt) * (L₀ * Dsqrt)ᵀ := by
            rw [Matrix.transpose_mul]
            simp only [Matrix.mul_assoc]
  · rintro ⟨L, _, _, rfl⟩
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_mul, Matrix.transpose_transpose]
    · have heq : star x ⬝ᵥ (L * Lᵀ) *ᵥ x = ∑ i : Fin N, ((Lᵀ *ᵥ x) i) ^ 2 := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, star_trivial]
        have hvt : x ᵥ* L = Lᵀ *ᵥ x := by
          ext j
          simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
        rw [hvt]
        simp only [dotProduct, sq]
      rw [heq]
      exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _

end Cholesky

/-! ### Part 2: Monomial Basis of Degree `≤ d` and Cardinality `Nat.choose (n + d) d` -/

section MonomialBasis

/-- Finite set of exponent vectors `α : Fin n →₀ ℕ` of total degree `≤ d`. -/
noncomputable def monomialExponents (n d : ℕ) : Finset (Fin n →₀ ℕ) :=
  ((Fintype.piFinset fun _ : Fin n ↦ Finset.range (d + 1)).filter
    fun f ↦ ∑ i : Fin n, f i ≤ d).image Finsupp.equivFunOnFinite.symm

theorem mem_monomialExponents_iff {n d : ℕ} {α : Fin n →₀ ℕ} :
    α ∈ monomialExponents n d ↔ α.degree ≤ d := by
  classical
  simp only [monomialExponents, Finset.mem_image, Finset.mem_filter, Fintype.mem_piFinset,
    Finset.mem_range]
  constructor
  · rintro ⟨f, ⟨_, hsum⟩, rfl⟩
    have hdeg : (Finsupp.equivFunOnFinite.symm f).degree = ∑ i : Fin n, f i := by
      rw [Finsupp.degree_apply]
      exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
        exact Finsupp.notMem_support_iff.1 hi
    omega
  · intro hdeg
    have hsum : ∑ i : Fin n, α i = α.degree := by
      rw [Finsupp.degree_apply]
      symm
      exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦
        Finsupp.notMem_support_iff.1 hi
    refine ⟨⇑α, ⟨fun i ↦ ?_, by omega⟩, ?_⟩
    · have hle : α i ≤ ∑ j : Fin n, α j :=
        Finset.single_le_sum (f := fun j ↦ α j) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega
    · ext i; rfl

theorem card_monomialExponents (n d : ℕ) :
    (monomialExponents n d).card = Nat.choose (n + d) d := by
  classical
  induction n generalizing d with
  | zero =>
    have h1 : monomialExponents 0 d = {0} := by
      ext α
      rw [mem_monomialExponents_iff, Finset.mem_singleton]
      constructor
      · intro _; ext i; exact Fin.elim0 i
      · rintro rfl; simp
    rw [h1, Finset.card_singleton, Nat.zero_add, Nat.choose_self]
  | succ n ihn =>
    induction d with
    | zero =>
      have h1 : monomialExponents (n + 1) 0 = {0} := by
        ext α
        rw [mem_monomialExponents_iff, Finset.mem_singleton]
        constructor
        · intro hdeg
          ext i
          have hle : α i ≤ α.degree := by
            rw [Finsupp.degree_apply]
            have hsub := Finset.sum_subset (f := fun j ↦ α j) (Finset.subset_univ α.support)
              fun j _ hj ↦ Finsupp.notMem_support_iff.1 hj
            rw [hsub]
            exact Finset.single_le_sum (f := fun j ↦ α j) (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_univ i)
          rw [Finsupp.zero_apply]; omega
        · rintro rfl; simp
      rw [h1, Finset.card_singleton, Nat.choose_zero_right]
    | succ d ihd =>
      -- Partition `monomialExponents (n + 1) (d + 1)` into `{α | α 0 = 0}` and `{α | 0 < α 0}`.
      let s0 := (monomialExponents (n + 1) (d + 1)).filter fun α ↦ α 0 = 0
      let s1 := (monomialExponents (n + 1) (d + 1)).filter fun α ↦ α 0 ≠ 0
      have hcard_split : (monomialExponents (n + 1) (d + 1)).card = s0.card + s1.card := by
        have hdisj : Disjoint s0 s1 := Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ h2 h1
        have hunion : s0 ∪ s1 = monomialExponents (n + 1) (d + 1) := by
          ext α; simp only [s0, s1, Finset.mem_union, Finset.mem_filter]; tauto
        rw [← hunion, Finset.card_union_of_disjoint hdisj]
      have hs0 : s0.card = (monomialExponents n (d + 1)).card := by
        refine Finset.card_bij (fun α _ ↦ Finsupp.tail α) ?_ ?_ ?_
        · intro α hα
          simp only [s0, Finset.mem_filter, mem_monomialExponents_iff] at hα
          rw [mem_monomialExponents_iff]
          have hcons : Finsupp.cons (α 0) (Finsupp.tail α) = α := Finsupp.cons_tail α
          have hsum : (Finsupp.tail α).degree = α.degree := by
            have h1 := congrArg Finsupp.degree hcons
            rw [Finsupp.degree_apply, Finsupp.degree_apply] at h1 ⊢
            have h2 : ∑ i : Fin (n + 1), α i = α 0 + ∑ j : Fin n, α j.succ := Fin.sum_univ_succ _
            have h3 : (Finsupp.tail α).degree = ∑ j : Fin n, α j.succ := by
              rw [Finsupp.degree_apply]
              exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦
                Finsupp.notMem_support_iff.1 hj
            have h4 : α.degree = ∑ i : Fin (n + 1), α i := by
              rw [Finsupp.degree_apply]
              exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦
                Finsupp.notMem_support_iff.1 hj
            rw [Finsupp.degree_apply] at h3 h4
            omega
          omega
        · intro α₁ h₁ α₂ h₂ hEq
          simp only [s0, Finset.mem_filter] at h₁ h₂
          ext i
          refine Fin.cases (by rw [h₁.2, h₂.2]) (fun j ↦ ?_) i
          have := congrArg (fun f : Fin n →₀ ℕ ↦ f j) hEq
          simpa [Finsupp.tail_apply] using this
        · intro β hβ
          rw [mem_monomialExponents_iff] at hβ
          refine ⟨Finsupp.cons 0 β, ?_, Finsupp.tail_cons 0 β⟩
          simp only [s0, Finset.mem_filter, mem_monomialExponents_iff, Finsupp.cons_zero, and_true]
          have hdeg : (Finsupp.cons 0 β).degree = β.degree := by
            have h1 : (Finsupp.cons 0 β).degree = ∑ i : Fin (n + 1), (Finsupp.cons 0 β) i := by
              rw [Finsupp.degree_apply]
              exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦
                Finsupp.notMem_support_iff.1 hj
            have h2 : β.degree = ∑ j : Fin n, β j := by
              rw [Finsupp.degree_apply]
              exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦
                Finsupp.notMem_support_iff.1 hj
            rw [h1, Fin.sum_univ_succ]
            simp [h2]
          omega
      have hs1 : s1.card = (monomialExponents (n + 1) d).card := by
        refine Finset.card_bij (fun α _ ↦ α - Finsupp.single 0 1) ?_ ?_ ?_
        · intro α hα
          simp only [s1, Finset.mem_filter, mem_monomialExponents_iff] at hα
          rw [mem_monomialExponents_iff]
          have hle : Finsupp.single (0 : Fin (n + 1)) 1 ≤ α :=
            Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero hα.2)
          have hadd := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
          rw [map_add, Finsupp.degree_single] at hadd
          omega
        · intro α₁ h₁ α₂ h₂ hEq
          simp only [s1, Finset.mem_filter] at h₁ h₂
          have hle₁ : Finsupp.single (0 : Fin (n + 1)) 1 ≤ α₁ :=
            Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero h₁.2)
          have hle₂ : Finsupp.single (0 : Fin (n + 1)) 1 ≤ α₂ :=
            Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero h₂.2)
          rw [← tsub_add_cancel_of_le hle₁, ← tsub_add_cancel_of_le hle₂, hEq]
        · intro β hβ
          rw [mem_monomialExponents_iff] at hβ
          refine ⟨β + Finsupp.single 0 1, ?_, by simp⟩
          simp only [s1, Finset.mem_filter, mem_monomialExponents_iff, Finsupp.add_apply,
            Finsupp.single_eq_same, map_add, Finsupp.degree_single]
          exact ⟨by omega, by omega⟩
      rw [hcard_split, hs0, hs1, ihn (d + 1), ihd]
      have hcomm : n + 1 + (d + 1) = (n + d + 1) + 1 := by omega
      have h1 : n + (d + 1) = n + d + 1 := by omega
      have h2 : n + 1 + d = n + d + 1 := by omega
      rw [hcomm, h1, h2, Nat.choose_succ_succ (n + d + 1) d, add_comm]

/-- Canonical enumeration of the `Nat.choose (n + d) d` exponent vectors of degree `≤ d`. -/
noncomputable def monomialExponentAt (n d : ℕ) : Fin (Nat.choose (n + d) d) ≃
    { α : Fin n →₀ ℕ // α ∈ monomialExponents n d } :=
  (Fin.castOrderIso (card_monomialExponents n d).symm).toEquiv.trans
    (monomialExponents n d).equivFin.symm

/-- The vector `a` of all `Nat.choose (n + d) d` monomials of degree `≤ d` in `ℝ[x₁, …, xₙ]`. -/
noncomputable def monomialBasis (n d : ℕ) :
    Fin (Nat.choose (n + d) d) → MvPolynomial (Fin n) ℝ :=
  fun i ↦ MvPolynomial.monomial (monomialExponentAt n d i).1 1

theorem totalDegree_monomialBasis_le (n d : ℕ) (i : Fin (Nat.choose (n + d) d)) :
    (monomialBasis n d i).totalDegree ≤ d := by
  rw [monomialBasis, MvPolynomial.totalDegree_monomial _ one_ne_zero]
  have hmem := (mem_monomialExponents_iff).1 (monomialExponentAt n d i).2
  simpa [Finsupp.degree_apply, Finsupp.sum] using hmem

/-- The polynomial quadratic form `aᵀ Q a = ∑ i, ∑ j, C (Q i j) * a i * a j`. -/
@[expose] noncomputable def gramPoly {n N : ℕ} (a : Fin N → MvPolynomial (Fin n) ℝ)
    (Q : Matrix (Fin N) (Fin N) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, C (Q i j) * a i * a j

theorem gramPoly_eq {n N : ℕ} (a : Fin N → MvPolynomial (Fin n) ℝ)
    (Q : Matrix (Fin N) (Fin N) ℝ) :
    gramPoly a Q = ∑ i : Fin N, ∑ j : Fin N, C (Q i j) * a i * a j :=
  rfl

theorem eval_gramPoly {n N : ℕ} (a : Fin N → MvPolynomial (Fin n) ℝ)
    (Q : Matrix (Fin N) (Fin N) ℝ) (x : Fin n → ℝ) :
    eval x (gramPoly a Q) = (fun i ↦ eval x (a i)) ⬝ᵥ Q *ᵥ (fun i ↦ eval x (a i)) := by
  simp only [gramPoly, map_sum, map_mul, eval_C, dotProduct, Matrix.mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end MonomialBasis

/-! ### Part 3: Theorem 6 (`thm:sos_semi`) and Cholesky–Gram Representation -/

section SOSGram

/-- A real multivariate polynomial vanishing at every point of `ℝⁿ` is identically zero. -/
private theorem mvPolynomial_eq_zero_of_eval_eq_zero :
    ∀ {n : ℕ} (p : MvPolynomial (Fin n) ℝ), (∀ x : Fin n → ℝ, eval x p = 0) → p = 0
  | 0, p, hp => by
    have h0 := hp Fin.elim0
    have hC : p = C (eval Fin.elim0 p) := by
      have hring : (C.comp (eval Fin.elim0) : MvPolynomial (Fin 0) ℝ →+* MvPolynomial (Fin 0) ℝ) =
          RingHom.id _ := by
        apply MvPolynomial.ringHom_ext'
        · ext c; simp
        · intro i; exact Fin.elim0 i
      exact (RingHom.congr_fun hring p).symm
    rw [hC, h0, map_zero]
  | n + 1, p, hp => by
    let q : Polynomial (MvPolynomial (Fin n) ℝ) := MvPolynomial.finSuccEquiv ℝ n p
    suffices hq : q = 0 by
      exact (MvPolynomial.finSuccEquiv ℝ n).injective (by simpa [q] using hq)
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro k
    change q.coeff k = 0
    apply mvPolynomial_eq_zero_of_eval_eq_zero
    intro x'
    have hpoly_zero : Polynomial.map (eval x') q = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      have hinf : (Set.univ : Set ℝ).Infinite := Set.infinite_univ
      refine hinf.mono fun y _ ↦ ?_
      change Polynomial.eval y (Polynomial.map (eval x') (MvPolynomial.finSuccEquiv ℝ n p)) = 0
      rw [← MvPolynomial.eval_eq_eval_mv_eval']
      exact hp (Fin.cons y x')
    have hk := congrArg (fun f : Polynomial ℝ ↦ f.coeff k) hpoly_zero
    simpa [Polynomial.coeff_map] using hk

/-- Every `IsSumSq` polynomial is a finite sum of squares `∑ i : Fin m, q i ^ 2`. -/
theorem isSumSq_iff_exists_fin_sum_sq {σ : Type*} (p : MvPolynomial σ ℝ) :
    IsSumSq p ↔ ∃ (m : ℕ) (q : Fin m → MvPolynomial σ ℝ), p = ∑ i, q i ^ 2 := by
  constructor
  · intro hp
    induction hp with
    | zero => exact ⟨0, Fin.elim0, by simp⟩
    | sq_add a hs ih =>
      rcases ih with ⟨m, q, rfl⟩
      refine ⟨m + 1, Fin.cons a q, ?_⟩
      rw [Fin.sum_univ_succ, Fin.cons_zero, sq]
      simp [Fin.cons_succ]
  · rintro ⟨m, q, rfl⟩
    exact IsSumSq.sum_sq Finset.univ q

/-- If `p = ∑ k, q_k ^ 2` has total degree `≤ 2 * d`, then every summand `q_k` has total degree
at most `d`. -/
private theorem totalDegree_le_of_sum_sq_totalDegree_le {n d m : ℕ}
    (q : Fin m → MvPolynomial (Fin n) ℝ)
    (hdeg : (∑ k : Fin m, q k ^ 2).totalDegree ≤ 2 * d) :
    ∀ k : Fin m, (q k).totalDegree ≤ d := by
  classical
  set M := Finset.univ.sup fun k : Fin m ↦ (q k).totalDegree
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨k₀, hk₀⟩
  have hMgt : d < M := lt_of_lt_of_le hk₀ (Finset.le_sup (f := fun k : Fin m ↦ (q k).totalDegree)
    (Finset.mem_univ k₀))
  -- Look at the degree-`2 * M` homogeneous component of `p = ∑ k, q k ^ 2`.
  let r : Fin m → MvPolynomial (Fin n) ℝ := fun k ↦ MvPolynomial.homogeneousComponent M (q k)
  have hcomp_sq : ∀ k : Fin m,
      MvPolynomial.homogeneousComponent (2 * M) (q k ^ 2) = r k ^ 2 := by
    intro k
    have hk_le : (q k).totalDegree ≤ M :=
      Finset.le_sup (f := fun j : Fin m ↦ (q j).totalDegree) (Finset.mem_univ k)
    ext α
    rw [MvPolynomial.coeff_homogeneousComponent, sq, sq, MvPolynomial.coeff_mul,
      MvPolynomial.coeff_mul]
    by_cases hα : α.degree = 2 * M
    · rw [ite_eq_left hα]
      apply Finset.sum_congr rfl
      intro uv huv
      rw [Finset.mem_antidiagonal] at huv
      have hsum_deg : uv.1.degree + uv.2.degree = 2 * M := by
        rw [← map_add, huv, hα]
      rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
      by_cases h1 : uv.1.degree = M
      · have h2 : uv.2.degree = M := by omega
        rw [ite_eq_left h1, ite_eq_left h2]
      · by_cases hgt1 : M < uv.1.degree
        · have hz1 : (q k).coeff uv.1 = 0 := by
            by_contra hne
            have hle : uv.1.degree ≤ (q k).totalDegree := by
              rw [Finsupp.degree_apply]
              exact MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.2 hne)
            omega
          rw [hz1, zero_mul, ite_eq_right h1, zero_mul]
        · have hgt2 : M < uv.2.degree := by omega
          have hz2 : (q k).coeff uv.2 = 0 := by
            by_contra hne
            have hle : uv.2.degree ≤ (q k).totalDegree := by
              rw [Finsupp.degree_apply]
              exact MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.2 hne)
            omega
          rw [hz2, mul_zero, ite_eq_right (by omega : uv.2.degree ≠ M), mul_zero]
    · rw [ite_eq_right hα]
      symm
      apply Finset.sum_eq_zero
      intro uv huv
      rw [Finset.mem_antidiagonal] at huv
      rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
      by_cases h1 : uv.1.degree = M
      · have h2 : uv.2.degree ≠ M := by
          intro h2
          apply hα
          rw [← huv, map_add, h1, h2]; omega
        rw [ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
  have hsum_zero : ∑ k : Fin m, r k ^ 2 = 0 := by
    have h1 : MvPolynomial.homogeneousComponent (2 * M) (∑ k : Fin m, q k ^ 2) =
        ∑ k : Fin m, r k ^ 2 := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ hcomp_sq k
    rw [← h1]
    ext α
    rw [MvPolynomial.coeff_homogeneousComponent,
      show (0 : MvPolynomial (Fin n) ℝ).coeff α = 0 from rfl]
    split_ifs with hα
    · by_contra hne
      have hle : α.degree ≤ (∑ k : Fin m, q k ^ 2).totalDegree := by
        rw [Finsupp.degree_apply]
        exact MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.2 hne)
      omega
    · rfl
  have hr_zero : ∀ k : Fin m, r k = 0 := by
    intro k
    apply mvPolynomial_eq_zero_of_eval_eq_zero
    intro x
    have hev := congrArg (eval x) hsum_zero
    simp only [map_sum, map_pow, map_zero] at hev
    have hsq0 : (eval x (r k)) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).1 hev k (Finset.mem_univ k)
    exact sq_eq_zero_iff.1 hsq0
  -- Yet `M = sup_k (q k).totalDegree > 0`, so some `q k₁` has a nonzero coeff of degree `M`!
  have hex_k : ∃ k₁ : Fin m, (q k₁).totalDegree = M := by
    have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨k₀, Finset.mem_univ k₀⟩
    obtain ⟨k₁, _, hk₁⟩ := Finset.exists_mem_eq_sup Finset.univ hne
      (fun k : Fin m ↦ (q k).totalDegree)
    exact ⟨k₁, hk₁.symm⟩
  obtain ⟨k₁, hk₁⟩ := hex_k
  have hq1_ne : q k₁ ≠ 0 := by
    intro hz; rw [hz, MvPolynomial.totalDegree_zero] at hk₁; omega
  have hsupp_ne : (q k₁).support.Nonempty := MvPolynomial.support_nonempty.2 hq1_ne
  obtain ⟨α, hα_mem, hα_deg⟩ := Finset.exists_mem_eq_sup (q k₁).support hsupp_ne
    (fun s : Fin n →₀ ℕ ↦ s.degree)
  have hα_eq : α.degree = M := by
    have htd : (q k₁).totalDegree = (q k₁).support.sup (fun s : Fin n →₀ ℕ ↦ s.degree) := by
      simp only [MvPolynomial.totalDegree, Finsupp.degree_apply, Finsupp.sum]
    omega
  have hc := congrArg (fun f : MvPolynomial (Fin n) ℝ ↦ f.coeff α) (hr_zero k₁)
  rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left hα_eq,
    show (0 : MvPolynomial (Fin n) ℝ).coeff α = 0 from rfl] at hc
  exact (MvPolynomial.mem_support_iff.1 hα_mem) hc

/-- **Theorem 6 (`thm:sos_semi`, `main.tex:902-905`)**:
a polynomial `p ∈ ℝ[x₁, …, xₙ]` of total degree at most `2 * d` is a sum of squares if and only
if there exists a positive semidefinite matrix `Q` of order `Nat.choose (n + d) d` such that
`p = aᵀ Q a`, where `a = monomialBasis n d` is the vector of all monomials of degree `≤ d`. -/
theorem isSOS_iff_exists_posSemidef_gram {n d : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hdeg : p.totalDegree ≤ 2 * d) :
    IsSumSq p ↔
      ∃ Q : Matrix (Fin (Nat.choose (n + d) d)) (Fin (Nat.choose (n + d) d)) ℝ,
        Q.PosSemidef ∧ p = gramPoly (monomialBasis n d) Q := by
  classical
  constructor
  · intro hp
    obtain ⟨m, q, rfl⟩ := (isSumSq_iff_exists_fin_sum_sq p).1 hp
    have hq_deg := totalDegree_le_of_sum_sq_totalDegree_le q hdeg
    let v : Fin m → Fin (Nat.choose (n + d) d) → ℝ :=
      fun k i ↦ (q k).coeff (monomialExponentAt n d i).1
    have hq_eq : ∀ k : Fin m, q k = ∑ i, C (v k i) * monomialBasis n d i := by
      intro k
      conv_lhs => rw [(q k).as_sum]
      have hsub : (q k).support ⊆ monomialExponents n d := by
        intro α hα
        rw [mem_monomialExponents_iff]
        exact le_trans (MvPolynomial.le_totalDegree hα) (hq_deg k)
      rw [Finset.sum_subset hsub fun α _ hnot ↦ by
        rw [MvPolynomial.notMem_support_iff.1 hnot, MvPolynomial.monomial_zero]]
      rw [← Finset.sum_coe_sort (monomialExponents n d)]
      symm
      refine Fintype.sum_equiv (monomialExponentAt n d) _ _ fun i ↦ ?_
      simp [v, monomialBasis, MvPolynomial.C_mul_monomial]
    let Q : Matrix (Fin (Nat.choose (n + d) d)) (Fin (Nat.choose (n + d) d)) ℝ :=
      Matrix.of fun i j ↦ ∑ k : Fin m, v k i * v k j
    refine ⟨Q, ?_, ?_⟩
    · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun x ↦ ?_⟩
      · ext i j
        simp only [Q, Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply]
        exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      · have hquad : star x ⬝ᵥ Q *ᵥ x = ∑ k : Fin m, (∑ i, v k i * x i) ^ 2 := by
          simp only [star_trivial, dotProduct, Matrix.mulVec, Q, Matrix.of_apply]
          calc ∑ i, x i * ∑ j, (∑ k : Fin m, v k i * v k j) * x j
              = ∑ k : Fin m, (∑ i, v k i * x i) * (∑ j, v k j * x j) := by
                simp_rw [Finset.sum_mul, Finset.mul_sum]
                calc ∑ i, ∑ j, ∑ k : Fin m, x i * (v k i * v k j * x j)
                    = ∑ i, ∑ k : Fin m, ∑ j, x i * (v k i * v k j * x j) :=
                      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
                  _ = ∑ k : Fin m, ∑ i, ∑ j, x i * (v k i * v k j * x j) := Finset.sum_comm
                  _ = ∑ k : Fin m, ∑ i, ∑ j, v k i * x i * (v k j * x j) := by
                      apply Finset.sum_congr rfl; intro k _
                      apply Finset.sum_congr rfl; intro i _
                      apply Finset.sum_congr rfl; intro j _
                      ring
            _ = ∑ k : Fin m, (∑ i, v k i * x i) ^ 2 := by
                apply Finset.sum_congr rfl; intro k _; rw [sq]
        rw [hquad]
        exact Finset.sum_nonneg fun k _ ↦ sq_nonneg _
    · simp only [gramPoly, Q, Matrix.of_apply, map_sum, map_mul, Finset.sum_mul]
      calc ∑ k : Fin m, q k ^ 2
          = ∑ k : Fin m, (∑ i, C (v k i) * monomialBasis n d i) *
              (∑ j, C (v k j) * monomialBasis n d j) := by
            apply Finset.sum_congr rfl
            intro k _
            rw [sq, ← hq_eq k]
        _ = ∑ i, ∑ j, ∑ k : Fin m, C (v k i) * C (v k j) * monomialBasis n d i *
              monomialBasis n d j := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            calc ∑ i, ∑ k : Fin m, ∑ j,
                    C (v k i) * monomialBasis n d i * (C (v k j) * monomialBasis n d j)
                = ∑ i, ∑ j, ∑ k : Fin m,
                    C (v k i) * monomialBasis n d i * (C (v k j) * monomialBasis n d j) :=
                  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
              _ = ∑ i, ∑ j, ∑ k : Fin m,
                    C (v k i) * C (v k j) * monomialBasis n d i * monomialBasis n d j := by
                  apply Finset.sum_congr rfl; intro i _
                  apply Finset.sum_congr rfl; intro j _
                  apply Finset.sum_congr rfl; intro k _
                  ring
  · rintro ⟨Q, hQ, rfl⟩
    have hsymm : Q.IsSymm := by
      rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hQ.isHermitian
    obtain ⟨L, _, _, rfl⟩ := (cholesky_iff_posSemidef Q hsymm).1 hQ
    have hgram : gramPoly (monomialBasis n d) (L * Lᵀ) =
        ∑ k : Fin (Nat.choose (n + d) d),
          (∑ i : Fin (Nat.choose (n + d) d), C (L i k) * monomialBasis n d i) ^ 2 := by
      simp only [gramPoly, Matrix.mul_apply, Matrix.transpose_apply, map_sum, map_mul,
        Finset.sum_mul]
      symm
      calc ∑ k, (∑ i, C (L i k) * monomialBasis n d i) ^ 2
          = ∑ k, ∑ i, ∑ j, C (L i k) * monomialBasis n d i *
              (C (L j k) * monomialBasis n d j) := by
            apply Finset.sum_congr rfl; intro k _
            rw [sq, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
        _ = ∑ i, ∑ k, ∑ j, C (L i k) * monomialBasis n d i *
              (C (L j k) * monomialBasis n d j) := Finset.sum_comm
        _ = ∑ i, ∑ j, ∑ k, C (L i k) * monomialBasis n d i *
              (C (L j k) * monomialBasis n d j) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ i, ∑ j, ∑ k, C (L i k) * C (L j k) * monomialBasis n d i *
              monomialBasis n d j := by
            apply Finset.sum_congr rfl; intro i _
            apply Finset.sum_congr rfl; intro j _
            apply Finset.sum_congr rfl; intro k _
            ring
    rw [hgram]
    exact IsSumSq.sum_sq Finset.univ _

/-- **Cholesky–Gram SOS Representation (`main.tex:912-915`)**:
combining Theorems 6 and 7, a polynomial `p ∈ ℝ[x₁, …, xₙ]` of degree `≤ 2 * d` is a sum of
squares if and only if `p = aᵀ (L * Lᵀ) a` for a lower-triangular matrix `L` of order
`Nat.choose (n + d) d` with nonnegative diagonal entries. -/
theorem isSOS_iff_exists_cholesky_gram {n d : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hdeg : p.totalDegree ≤ 2 * d) :
    IsSumSq p ↔
      ∃ L : Matrix (Fin (Nat.choose (n + d) d)) (Fin (Nat.choose (n + d) d)) ℝ,
        L.IsLowerTriangular ∧ (∀ i, 0 ≤ L i i) ∧
        p = gramPoly (monomialBasis n d) (L * Lᵀ) := by
  rw [isSOS_iff_exists_posSemidef_gram p hdeg]
  constructor
  · rintro ⟨Q, hQ, hp⟩
    have hsymm : Q.IsSymm := by
      rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hQ.isHermitian
    obtain ⟨L, hLtri, hLdiag, rfl⟩ := (cholesky_iff_posSemidef Q hsymm).1 hQ
    exact ⟨L, hLtri, hLdiag, hp⟩
  · rintro ⟨L, hLtri, hLdiag, hp⟩
    have hsymm : (L * Lᵀ).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
    exact ⟨L * Lᵀ, (cholesky_iff_posSemidef (L * Lᵀ) hsymm).2 ⟨L, hLtri, hLdiag, rfl⟩, hp⟩

end SOSGram

end

end Papers.arxiv_2209_03602
