module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard von Stengel, "Zero-Sum Games and
   Linear Programming Duality", arXiv:2205.11196, https://arxiv.org/abs/2205.11196, DOI:
   https://doi.org/10.1287/moor.2022.0149. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_11196.Defs
import PaperLib.Optimization.IntegerProgramming.Basic

/-!
# Farkas's Lemma, Linear Programming Duality, and the Theorems of Gordan and Ville

This module formalizes Sections 3 and 4 of Bernhard von
Stengel, *Zero-Sum Games and Linear Programming Duality* (`arXiv:2205.11196`), proved under
standard Lean axioms:

- **Proposition 1**: equivalence of the three forms of Farkas's lemma —
  equalities with nonnegative variables `FarkasEq`, inequalities with
  nonnegative variables `FarkasIneqNonneg`, and inequalities with unconstrained
  variables `FarkasIneqUnconstrained` — via explicit slack, sign-splitting,
  and two-sided inequality constructions, together with unconditional validity over any linearly
  ordered field.
- **Proposition 2**: proof of strong linear programming duality `lp_duality`
  from `FarkasIneqNonneg` via the combined primal-dual system `(\ref{falp})` and violating
  direction `(\ref{viol})`.
- **Proposition 3**: converse derivation of `FarkasIneqNonneg` from
  `lp_duality` via the auxiliary primal-dual pair `(\ref{faP})`–`(\ref{faD})`, and dual
  unboundedness when `(P)` is infeasible and `(D)` is feasible.
- **Proposition 4**: equivalence of Gordan's theorem `GordanAlt`
  (`(\ref{gordan})`), Ville's theorem `VilleAlt` (`(\ref{ville})`), and von Neumann's minimax
  theorem `minimax_theorem` via slack variables, row-stacking, positive game values, and payoff
  shifting `A' = A - 1 u 1ᵀ`.

## Main declarations

- `Papers.arxiv_2205_11196.FarkasEq`, `Papers.arxiv_2205_11196.FarkasIneqNonneg`,
  `Papers.arxiv_2205_11196.FarkasIneqUnconstrained`,
  `Papers.arxiv_2205_11196.farkasEq_implies_farkasIneqNonneg`,
  `Papers.arxiv_2205_11196.farkasIneqNonneg_implies_farkasEq`,
  `Papers.arxiv_2205_11196.farkasIneqNonneg_implies_farkasIneqUnconstrained`,
  `Papers.arxiv_2205_11196.farkasIneqUnconstrained_implies_farkasIneqNonneg`.
- `Papers.arxiv_2205_11196.farkasIneqNonneg_implies_lp_duality`,
  `Papers.arxiv_2205_11196.lp_duality_implies_farkasIneqNonneg`,
  `Papers.arxiv_2205_11196.dual_unbounded_of_primal_infeasible`.
- `Papers.arxiv_2205_11196.GordanAlt`, `Papers.arxiv_2205_11196.VilleAlt`,
  `Papers.arxiv_2205_11196.gordan_implies_ville`,
  `Papers.arxiv_2205_11196.ville_implies_gordan`,
  `Papers.arxiv_2205_11196.minimax_implies_ville`,
  `Papers.arxiv_2205_11196.ville_implies_minimax`.

## Source correspondence

- `9bsum.tex` (`\label{s-farkas}`, equations
  `(\ref{farkeq})`, `(\ref{fark})`, `(\ref{farkine})`, `(\ref{falp})`, `(\ref{viol})`,
  `(\ref{faP})`, `(\ref{faD})`, `(\ref{gordan})`, `(\ref{ville})`, Propositions `\ref{p-farkas}`,
  `\ref{p-fa-lp}`, `\ref{p-lp-fa}`, `\ref{p-govi}`).

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2205_11196

section Helpers

private lemma not_exists_nonneg_mulVec_le_of_dual {m n K : Type*} [Fintype m] [Fintype n]
    [CommSemiring K] [LinearOrder K] [IsStrictOrderedRing K]
    {A : Matrix m n K} {b : m → K} {y : m → K}
    (hy : 0 ≤ y) (hyA : 0 ≤ y ᵥ* A) (hyb : y ⬝ᵥ b < 0) :
    ¬ ∃ x : n → K, 0 ≤ x ∧ A *ᵥ x ≤ b := by
  rintro ⟨x, hx, hAx⟩
  have hle : y ⬝ᵥ (A *ᵥ x) ≤ y ⬝ᵥ b :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hAx i) (hy i)
  have hnonneg : 0 ≤ (y ᵥ* A) ⬝ᵥ x :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hyA j) (hx j)
  rw [Matrix.dotProduct_mulVec] at hle
  exact lt_irrefl 0 (hnonneg.trans_lt (hle.trans_lt hyb))

private lemma dotProduct_pos_of_pos_of_nonneg_ne_zero {n K : Type*} [Fintype n]
    [Semiring K] [LinearOrder K] [IsStrictOrderedRing K]
    {u x : n → K} (hu : ∀ j, 0 < u j) (hx : 0 ≤ x) (hxne : x ≠ 0) :
    0 < u ⬝ᵥ x := by
  have hex : ∃ j₀, x j₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hxne (funext hall)
  obtain ⟨j₀, hj₀⟩ := hex
  have hxj₀ : 0 < x j₀ := lt_of_le_of_ne (hx j₀) (Ne.symm hj₀)
  have hterm : 0 < u j₀ * x j₀ := mul_pos (hu j₀) hxj₀
  refine hterm.trans_le ?_
  exact Finset.single_le_sum (fun j _ ↦ mul_nonneg (hu j).le (hx j)) (Finset.mem_univ j₀)

private def colBlock {m n₁ n₂ K : Type*} (A₁ : Matrix m n₁ K) (A₂ : Matrix m n₂ K) :
    Matrix m (n₁ ⊕ n₂) K :=
  Matrix.of fun i ↦ Sum.elim (A₁ i) (A₂ i)

private def rowBlock {m₁ m₂ n K : Type*} (A₁ : Matrix m₁ n K) (A₂ : Matrix m₂ n K) :
    Matrix (m₁ ⊕ m₂) n K :=
  Matrix.of (Sum.elim (fun i ↦ A₁ i) (fun i ↦ A₂ i))

private lemma mulVec_colBlock {m n₁ n₂ K : Type*} [Fintype n₁] [Fintype n₂] [NonUnitalSemiring K]
    (A₁ : Matrix m n₁ K) (A₂ : Matrix m n₂ K) (x₁ : n₁ → K) (x₂ : n₂ → K) :
    colBlock A₁ A₂ *ᵥ Sum.elim x₁ x₂ = A₁ *ᵥ x₁ + A₂ *ᵥ x₂ := by
  ext i
  simp [colBlock, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma mulVec_rowBlock {m₁ m₂ n K : Type*} [Fintype n] [NonUnitalSemiring K]
    (A₁ : Matrix m₁ n K) (A₂ : Matrix m₂ n K) (x : n → K) :
    rowBlock A₁ A₂ *ᵥ x = Sum.elim (A₁ *ᵥ x) (A₂ *ᵥ x) := by
  ext (i | i) <;> simp [rowBlock, Matrix.mulVec, dotProduct]

private lemma vecMul_rowBlock {m₁ m₂ n K : Type*} [Fintype m₁] [Fintype m₂] [NonUnitalSemiring K]
    (A₁ : Matrix m₁ n K) (A₂ : Matrix m₂ n K) (w₁ : m₁ → K) (w₂ : m₂ → K) :
    Sum.elim w₁ w₂ ᵥ* rowBlock A₁ A₂ = w₁ ᵥ* A₁ + w₂ ᵥ* A₂ := by
  ext j
  simp [rowBlock, Matrix.vecMul, dotProduct, Fintype.sum_sum_type]

private lemma dotProduct_sumElim {m₁ m₂ K : Type*} [Fintype m₁] [Fintype m₂] [NonUnitalSemiring K]
    (u₁ : m₁ → K) (u₂ : m₂ → K) (v₁ : m₁ → K) (v₂ : m₂ → K) :
    Sum.elim u₁ u₂ ⬝ᵥ Sum.elim v₁ v₂ = u₁ ⬝ᵥ v₁ + u₂ ⬝ᵥ v₂ := by
  simp [dotProduct, Fintype.sum_sum_type]

end Helpers

/-! ### Section 3: The Lemma of Farkas and LP duality -/

section FarkasDefs

variable {m n K : Type*} [Fintype m] [Fintype n] [CommSemiring K] [PartialOrder K]

/-- Farkas's lemma with equalities and nonnegative variables:
`¬ ∃ x ≥ 0, A *ᵥ x = b ↔ ∃ y, 0 ≤ y ᵥ* A ∧ y ⬝ᵥ b < 0`. -/
def FarkasEq (A : Matrix m n K) (b : m → K) : Prop :=
  (¬ ∃ x : n → K, 0 ≤ x ∧ A *ᵥ x = b) ↔ ∃ y : m → K, 0 ≤ y ᵥ* A ∧ y ⬝ᵥ b < 0

lemma farkasEq_def (A : Matrix m n K) (b : m → K) :
    FarkasEq A b ↔
      ((¬ ∃ x : n → K, 0 ≤ x ∧ A *ᵥ x = b) ↔ ∃ y : m → K, 0 ≤ y ᵥ* A ∧ y ⬝ᵥ b < 0) :=
  .rfl

@[simp, grind =] lemma farkasEq_iff {A : Matrix m n K} {b : m → K} :
    FarkasEq A b ↔
      ((∀ x : n → K, (∀ j, 0 ≤ x j) → ¬ A *ᵥ x = b) ↔
        ∃ y : m → K, (∀ j, 0 ≤ (y ᵥ* A) j) ∧ y ⬝ᵥ b < 0) := by
  simp [farkasEq_def, Pi.le_def]

/-- Farkas's lemma with inequalities and nonnegative variables:
`¬ ∃ x ≥ 0, A *ᵥ x ≤ b ↔ ∃ y ≥ 0, 0 ≤ y ᵥ* A ∧ y ⬝ᵥ b < 0`. -/
def FarkasIneqNonneg (A : Matrix m n K) (b : m → K) : Prop :=
  (¬ ∃ x : n → K, 0 ≤ x ∧ A *ᵥ x ≤ b) ↔ ∃ y : m → K, 0 ≤ y ∧ 0 ≤ y ᵥ* A ∧ y ⬝ᵥ b < 0

lemma farkasIneqNonneg_def (A : Matrix m n K) (b : m → K) :
    FarkasIneqNonneg A b ↔
      ((¬ ∃ x : n → K, 0 ≤ x ∧ A *ᵥ x ≤ b) ↔ ∃ y : m → K, 0 ≤ y ∧ 0 ≤ y ᵥ* A ∧ y ⬝ᵥ b < 0) :=
  .rfl

@[simp, grind =] lemma farkasIneqNonneg_iff {A : Matrix m n K} {b : m → K} :
    FarkasIneqNonneg A b ↔
      ((∀ x : n → K, (∀ j, 0 ≤ x j) → ¬ ∀ i, (A *ᵥ x) i ≤ b i) ↔
        ∃ y : m → K, (∀ i, 0 ≤ y i) ∧ (∀ j, 0 ≤ (y ᵥ* A) j) ∧ y ⬝ᵥ b < 0) := by
  simp [farkasIneqNonneg_def, Pi.le_def]

/-- Farkas's lemma with inequalities and unconstrained variables:
`¬ ∃ x, A *ᵥ x ≤ b ↔ ∃ y ≥ 0, y ᵥ* A = 0 ∧ y ⬝ᵥ b < 0`. -/
def FarkasIneqUnconstrained (A : Matrix m n K) (b : m → K) : Prop :=
  (¬ ∃ x : n → K, A *ᵥ x ≤ b) ↔ ∃ y : m → K, 0 ≤ y ∧ y ᵥ* A = 0 ∧ y ⬝ᵥ b < 0

lemma farkasIneqUnconstrained_def (A : Matrix m n K) (b : m → K) :
    FarkasIneqUnconstrained A b ↔
      ((¬ ∃ x : n → K, A *ᵥ x ≤ b) ↔ ∃ y : m → K, 0 ≤ y ∧ y ᵥ* A = 0 ∧ y ⬝ᵥ b < 0) :=
  .rfl

@[simp, grind =] lemma farkasIneqUnconstrained_iff {A : Matrix m n K} {b : m → K} :
    FarkasIneqUnconstrained A b ↔
      ((∀ x : n → K, ¬ ∀ i, (A *ᵥ x) i ≤ b i) ↔
        ∃ y : m → K, (∀ i, 0 ≤ y i) ∧ y ᵥ* A = 0 ∧ y ⬝ᵥ b < 0) := by
  simp [farkasIneqUnconstrained_def, Pi.le_def]

end FarkasDefs

section FarkasEquivalence

variable {m n K : Type*} [Fintype m] [Fintype n] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Proposition 1 (`\label{p-farkas}`, part 1)**: equality Farkas (`\ref{farkeq}`) implies
inequality Farkas in nonnegative variables (`\ref{fark}`) via slack variables `[A  I]`. -/
theorem farkasEq_implies_farkasIneqNonneg (A : Matrix m n K) (b : m → K)
    (h : ∀ (A' : Matrix m (n ⊕ m) K) (b' : m → K), FarkasEq A' b') :
    FarkasIneqNonneg A b := by
  classical
  rw [farkasIneqNonneg_def]
  refine ⟨fun hno ↦ ?_, fun ⟨y, hy, hyA, hyb⟩ ↦ not_exists_nonneg_mulVec_le_of_dual hy hyA hyb⟩
  let M : Matrix m (n ⊕ m) K := colBlock A (1 : Matrix m m K)
  have hnoM : ¬ ∃ z : n ⊕ m → K, 0 ≤ z ∧ M *ᵥ z = b := by
    rintro ⟨z, hz, hMz⟩
    refine hno ⟨fun j ↦ z (Sum.inl j), fun j ↦ hz (Sum.inl j), fun i ↦ ?_⟩
    have hi := congrFun hMz i
    have hsplit : z = Sum.elim (fun j ↦ z (Sum.inl j)) (fun k ↦ z (Sum.inr k)) := by
      ext (j | k) <;> rfl
    rw [hsplit, mulVec_colBlock, Pi.add_apply, Matrix.one_mulVec] at hi
    have hsi : 0 ≤ z (Sum.inr i) := hz (Sum.inr i)
    linarith
  obtain ⟨y, hyM, hyb⟩ := ((farkasEq_def M b).mp (h M b)).mp hnoM
  refine ⟨y, fun i ↦ ?_, fun j ↦ ?_, hyb⟩
  · have hi : 0 ≤ (y ᵥ* M) (Sum.inr i) := hyM (Sum.inr i)
    simpa [colBlock, M, Matrix.vecMul, dotProduct, Matrix.one_apply] using hi
  · have hj : 0 ≤ (y ᵥ* M) (Sum.inl j) := hyM (Sum.inl j)
    simpa [colBlock, M, Matrix.vecMul, dotProduct] using hj

/-- **Proposition 1 (`\label{p-farkas}`, part 2)**: inequality Farkas (`\ref{fark}`) implies
equality Farkas (`\ref{farkeq}`) by stacking `[A; -A]` and `[b; -b]`. -/
theorem farkasIneqNonneg_implies_farkasEq (A : Matrix m n K) (b : m → K)
    (h : ∀ (A' : Matrix (m ⊕ m) n K) (b' : m ⊕ m → K), FarkasIneqNonneg A' b') :
    FarkasEq A b := by
  rw [farkasEq_def]
  constructor
  · intro hno
    let M : Matrix (m ⊕ m) n K := rowBlock A (-A)
    let d : m ⊕ m → K := Sum.elim b (-b)
    have hnoM : ¬ ∃ x : n → K, 0 ≤ x ∧ M *ᵥ x ≤ d := by
      rintro ⟨x, hx, hMx⟩
      refine hno ⟨x, hx, funext fun i ↦ le_antisymm (hMx (Sum.inl i)) ?_⟩
      have hi : (-A *ᵥ x) i ≤ -b i := hMx (Sum.inr i)
      simpa [Matrix.neg_mulVec, Pi.neg_apply, neg_le_neg_iff] using hi
    obtain ⟨w, _, hwM, hwd⟩ := ((farkasIneqNonneg_def M d).mp (h M d)).mp hnoM
    let y : m → K := (fun i ↦ w (Sum.inl i)) - (fun i ↦ w (Sum.inr i))
    have hwsplit : w = Sum.elim (fun i ↦ w (Sum.inl i)) (fun i ↦ w (Sum.inr i)) := by
      ext (i | i) <;> rfl
    refine ⟨y, fun j ↦ ?_, ?_⟩
    · have hj := hwM j
      dsimp only [M] at hj
      rw [hwsplit, vecMul_rowBlock, Matrix.vecMul_neg, Pi.add_apply, Pi.neg_apply] at hj
      simpa [y, Matrix.sub_vecMul] using hj
    · dsimp only [d] at hwd
      rw [hwsplit, dotProduct_sumElim, dotProduct_neg] at hwd
      simpa [y, sub_dotProduct] using hwd
  · rintro ⟨y, hyA, hyb⟩ ⟨x, hx, rfl⟩
    have hnonneg : 0 ≤ (y ᵥ* A) ⬝ᵥ x :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hyA j) (hx j)
    rw [Matrix.dotProduct_mulVec] at hyb
    linarith

/-- **Proposition 1 (`\label{p-farkas}`, part 3)**: inequality Farkas in nonnegative variables
(`\ref{fark}`) implies inequality Farkas in unconstrained variables (`\ref{farkine}`) via
`[A  -A]`. -/
theorem farkasIneqNonneg_implies_farkasIneqUnconstrained (A : Matrix m n K) (b : m → K)
    (h : ∀ (A' : Matrix m (n ⊕ n) K) (b' : m → K), FarkasIneqNonneg A' b') :
    FarkasIneqUnconstrained A b := by
  rw [farkasIneqUnconstrained_def]
  constructor
  · intro hno
    let M : Matrix m (n ⊕ n) K := colBlock A (-A)
    have hnoM : ¬ ∃ z : n ⊕ n → K, 0 ≤ z ∧ M *ᵥ z ≤ b := by
      rintro ⟨z, _, hMz⟩
      let x : n → K := (fun j ↦ z (Sum.inl j)) - (fun j ↦ z (Sum.inr j))
      refine hno ⟨x, fun i ↦ ?_⟩
      have hi := hMz i
      dsimp only [M] at hi
      have hsplit : z = Sum.elim (fun j ↦ z (Sum.inl j)) (fun j ↦ z (Sum.inr j)) := by
        ext (j | j) <;> rfl
      rw [hsplit, mulVec_colBlock, Matrix.neg_mulVec, Pi.add_apply, Pi.neg_apply] at hi
      simpa [x, Matrix.mulVec_sub] using hi
    obtain ⟨y, hy, hyM, hyb⟩ := ((farkasIneqNonneg_def M b).mp (h M b)).mp hnoM
    refine ⟨y, hy, funext fun j ↦ le_antisymm ?_ ?_, hyb⟩
    · have hj : 0 ≤ (y ᵥ* M) (Sum.inr j) := hyM (Sum.inr j)
      simp only [colBlock, M, Matrix.vecMul, dotProduct, Matrix.of_apply, Sum.elim_inr,
        Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib, Left.nonneg_neg_iff] at hj
      exact hj
    · have hj : 0 ≤ (y ᵥ* M) (Sum.inl j) := hyM (Sum.inl j)
      simpa [colBlock, M, Matrix.vecMul, dotProduct] using hj
  · rintro ⟨y, hy, hyA, hyb⟩ ⟨x, hAx⟩
    have hle : y ⬝ᵥ (A *ᵥ x) ≤ y ⬝ᵥ b :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hAx i) (hy i)
    rw [Matrix.dotProduct_mulVec, hyA, zero_dotProduct] at hle
    linarith

/-- **Proposition 1 (`\label{p-farkas}`, part 4)**: inequality Farkas in unconstrained variables
(`\ref{farkine}`) implies inequality Farkas in nonnegative variables (`\ref{fark}`) via
`[A; -I]` and `[b; 0]`. -/
theorem farkasIneqUnconstrained_implies_farkasIneqNonneg (A : Matrix m n K) (b : m → K)
    (h : ∀ (A' : Matrix (m ⊕ n) n K) (b' : m ⊕ n → K), FarkasIneqUnconstrained A' b') :
    FarkasIneqNonneg A b := by
  classical
  rw [farkasIneqNonneg_def]
  refine ⟨fun hno ↦ ?_, fun ⟨y, hy, hyA, hyb⟩ ↦ not_exists_nonneg_mulVec_le_of_dual hy hyA hyb⟩
  let M : Matrix (m ⊕ n) n K := rowBlock A (-1)
  let d : m ⊕ n → K := Sum.elim b 0
  have hnoM : ¬ ∃ x : n → K, M *ᵥ x ≤ d := by
    rintro ⟨x, hMx⟩
    refine hno ⟨x, fun j ↦ ?_, fun i ↦ hMx (Sum.inl i)⟩
    have hj := hMx (Sum.inr j)
    dsimp only [M, d] at hj
    rw [mulVec_rowBlock, Sum.elim_inr, Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply,
      Sum.elim_inr, Pi.zero_apply, Left.neg_nonpos_iff] at hj
    exact hj
  obtain ⟨w, hw, hwM, hwd⟩ := ((farkasIneqUnconstrained_def M d).mp (h M d)).mp hnoM
  let y : m → K := fun i ↦ w (Sum.inl i)
  let u : n → K := fun j ↦ w (Sum.inr j)
  have hwsplit : w = Sum.elim y u := by ext (i | j) <;> rfl
  have hu_eq : y ᵥ* A = u := by
    dsimp only [M] at hwM
    rw [hwsplit, vecMul_rowBlock, Matrix.vecMul_neg, Matrix.vecMul_one] at hwM
    exact add_neg_eq_zero.mp hwM
  refine ⟨y, fun i ↦ hw (Sum.inl i), fun j ↦ ?_, ?_⟩
  · rw [hu_eq]; exact hw (Sum.inr j)
  · dsimp only [d] at hwd
    rw [hwsplit, dotProduct_sumElim, dotProduct_zero, add_zero] at hwd
    exact hwd

/-- Unconditional validity of `FarkasIneqUnconstrained` (`\ref{farkine}`) over any linearly
ordered field `K`. -/
theorem farkasIneqUnconstrained_holds (A : Matrix m n K) (b : m → K) :
    FarkasIneqUnconstrained A b := by
  rw [farkasIneqUnconstrained_def, Matrix.exists_mulVec_le_iff_not_exists_dual, not_not]
  simp only [Matrix.mulVec_transpose]

/-- Unconditional validity of `FarkasIneqNonneg` (`\ref{fark}`) over any linearly ordered field
`K`. -/
theorem farkasIneqNonneg_holds (A : Matrix m n K) (b : m → K) :
    FarkasIneqNonneg A b :=
  farkasIneqUnconstrained_implies_farkasIneqNonneg A b fun A' b' ↦
    farkasIneqUnconstrained_holds A' b'

/-- Unconditional validity of `FarkasEq` (`\ref{farkeq}`) over any linearly ordered field `K`. -/
theorem farkasEq_holds (A : Matrix m n K) (b : m → K) :
    FarkasEq A b :=
  farkasIneqNonneg_implies_farkasEq A b fun A' b' ↦ farkasIneqNonneg_holds A' b'

end FarkasEquivalence

/-! ### Propositions 2 and 3: Equivalence of Farkas's Lemma and Strong LP Duality -/

section FarkasAndLP

variable {m n K : Type*} [Fintype m] [Fintype n] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Proposition 2**: `FarkasIneqNonneg` (`\ref{fark}`) implies strong LP
duality (`\ref{t-lp}`) via the system `(\ref{falp})` and violating ray `(\ref{viol})`. -/
theorem farkasIneqNonneg_implies_lp_duality
    (hfark : ∀ (M : Matrix ((m ⊕ n) ⊕ Unit) (n ⊕ m) K) (d : (m ⊕ n) ⊕ Unit → K),
      FarkasIneqNonneg M d)
    {A : Matrix m n K} {b : m → K} {c : n → K}
    (hP : ∃ x, IsPrimalFeasible A b x) (hD : ∃ y, IsDualFeasible A c y) :
    ∃ x y, IsPrimalFeasible A b x ∧ IsDualFeasible A c y ∧ c ⬝ᵥ x = b ⬝ᵥ y ∧
      IsPrimalOptimal A b c x ∧ IsDualOptimal A b c y := by
  let M : Matrix ((m ⊕ n) ⊕ Unit) (n ⊕ m) K :=
    rowBlock
      (rowBlock (colBlock A 0) (colBlock 0 (-Aᵀ)))
      (colBlock (Matrix.of fun _ : Unit ↦ -c) (Matrix.of fun _ : Unit ↦ b))
  let d : (m ⊕ n) ⊕ Unit → K := Sum.elim (Sum.elim b (-c)) 0
  have hfeasM : ∃ z : n ⊕ m → K, 0 ≤ z ∧ M *ᵥ z ≤ d := by
    by_contra hno
    obtain ⟨w, hw, hwM, hwd⟩ := ((farkasIneqNonneg_def M d).mp (hfark M d)).mp hno
    let yh : m → K := fun i ↦ w (Sum.inl (Sum.inl i))
    let xh : n → K := fun j ↦ w (Sum.inl (Sum.inr j))
    let t : K := w (Sum.inr ())
    have hyh_nn : 0 ≤ yh := fun i ↦ hw (Sum.inl (Sum.inl i))
    have hxh_nn : 0 ≤ xh := fun j ↦ hw (Sum.inl (Sum.inr j))
    have ht_nn : 0 ≤ t := hw (Sum.inr ())
    have hw_split : w = Sum.elim (Sum.elim yh xh) (fun _ ↦ t) := by
      ext ((i | j) | ⟨⟩) <;> rfl
    have hAtyh : ∀ j, t * c j ≤ (Aᵀ *ᵥ yh) j := fun j ↦ by
      have hj := hwM (Sum.inl j)
      dsimp only [M, Pi.zero_apply] at hj
      rw [hw_split, vecMul_rowBlock, vecMul_rowBlock, Pi.add_apply, Pi.add_apply] at hj
      have h1 : (yh ᵥ* colBlock A (0 : Matrix m m K)) (Sum.inl j) = (Aᵀ *ᵥ yh) j := by
        simp [colBlock, Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
      have h2 : (xh ᵥ* colBlock (0 : Matrix n n K) (-Aᵀ)) (Sum.inl j) = 0 := by
        simp [colBlock, Matrix.vecMul, dotProduct]
      have h3 : ((fun _ : Unit ↦ t) ᵥ*
          colBlock (Matrix.of fun _ : Unit ↦ -c) (Matrix.of fun _ : Unit ↦ b)) (Sum.inl j) =
          -(t * c j) := by
        simp [colBlock, Matrix.vecMul, dotProduct]
      rw [h1, h2, h3] at hj
      linarith
    have hAxh : ∀ i, (A *ᵥ xh) i ≤ t * b i := fun i ↦ by
      have hi := hwM (Sum.inr i)
      dsimp only [M, Pi.zero_apply] at hi
      rw [hw_split, vecMul_rowBlock, vecMul_rowBlock, Pi.add_apply, Pi.add_apply] at hi
      have h1 : (yh ᵥ* colBlock A (0 : Matrix m m K)) (Sum.inr i) = 0 := by
        simp [colBlock, Matrix.vecMul, dotProduct]
      have h2 : (xh ᵥ* colBlock (0 : Matrix n n K) (-Aᵀ)) (Sum.inr i) = -(A *ᵥ xh) i := by
        simp [colBlock, Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
      have h3 : ((fun _ : Unit ↦ t) ᵥ*
          colBlock (Matrix.of fun _ : Unit ↦ -c) (Matrix.of fun _ : Unit ↦ b)) (Sum.inr i) =
          t * b i := by
        simp [colBlock, Matrix.vecMul, dotProduct]
      rw [h1, h2, h3] at hi
      linarith
    have hdot : b ⬝ᵥ yh < c ⬝ᵥ xh := by
      dsimp only [d] at hwd
      rw [hw_split, dotProduct_sumElim, dotProduct_sumElim, dotProduct_neg] at hwd
      have h0 : (fun _ : Unit ↦ t) ⬝ᵥ (0 : Unit → K) = 0 := by simp
      rw [h0, add_zero, dotProduct_comm yh b, dotProduct_comm xh c] at hwd
      linarith
    rcases lt_or_eq_of_le ht_nn with ht_pos | ht_zero
    · have ht_inv_nn : 0 ≤ t⁻¹ := inv_nonneg.mpr ht_pos.le
      have hx' : IsPrimalFeasible A b (t⁻¹ • xh) :=
        isPrimalFeasible_iff.mpr ⟨fun i ↦ by
          rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
          calc t⁻¹ * (A *ᵥ xh) i ≤ t⁻¹ * (t * b i) :=
                mul_le_mul_of_nonneg_left (hAxh i) ht_inv_nn
            _ = b i := inv_mul_cancel_left₀ ht_pos.ne' (b i),
         fun j ↦ mul_nonneg ht_inv_nn (hxh_nn j)⟩
      have hy' : IsDualFeasible A c (t⁻¹ • yh) :=
        isDualFeasible_iff.mpr ⟨fun j ↦ by
          rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
          calc c j = t⁻¹ * (t * c j) := (inv_mul_cancel_left₀ ht_pos.ne' (c j)).symm
            _ ≤ t⁻¹ * (Aᵀ *ᵥ yh) j := mul_le_mul_of_nonneg_left (hAtyh j) ht_inv_nn,
         fun i ↦ mul_nonneg ht_inv_nn (hyh_nn i)⟩
      have hwd' : c ⬝ᵥ (t⁻¹ • xh) ≤ b ⬝ᵥ (t⁻¹ • yh) := weak_duality hx' hy'
      rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hwd'
      have hle := mul_le_mul_of_nonneg_left hwd' ht_pos.le
      rw [mul_inv_cancel_left₀ ht_pos.ne', mul_inv_cancel_left₀ ht_pos.ne'] at hle
      linarith
    · rw [← ht_zero] at hAtyh hAxh
      simp only [zero_mul] at hAtyh hAxh
      obtain ⟨x₀, hx₀⟩ := hP
      obtain ⟨y₀, hy₀⟩ := hD
      have hwd₀ : c ⬝ᵥ x₀ ≤ b ⬝ᵥ y₀ := weak_duality hx₀ hy₀
      by_cases hcxh : 0 < c ⬝ᵥ xh
      · set α : K := (b ⬝ᵥ y₀ - c ⬝ᵥ x₀ + 1) * (c ⬝ᵥ xh)⁻¹
        have hα_pos : 0 < α := mul_pos (by linarith) (inv_pos.mpr hcxh)
        have hxα : IsPrimalFeasible A b (x₀ + α • xh) :=
          isPrimalFeasible_iff.mpr ⟨fun i ↦ by
            rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            nlinarith [(isPrimalFeasible_iff.mp hx₀).1 i, hAxh i],
           fun j ↦ add_nonneg ((isPrimalFeasible_iff.mp hx₀).2 j)
             (mul_nonneg hα_pos.le (hxh_nn j))⟩
        have hle := weak_duality hxα hy₀
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at hle
        have hval : α * (c ⬝ᵥ xh) = b ⬝ᵥ y₀ - c ⬝ᵥ x₀ + 1 :=
          inv_mul_cancel_right₀ hcxh.ne' _
        linarith
      · push Not at hcxh
        have hbyh : 0 < -(b ⬝ᵥ yh) := by linarith
        set α : K := (b ⬝ᵥ y₀ - c ⬝ᵥ x₀ + 1) * (-(b ⬝ᵥ yh))⁻¹
        have hα_pos : 0 < α := mul_pos (by linarith) (inv_pos.mpr hbyh)
        have hyα : IsDualFeasible A c (y₀ + α • yh) :=
          isDualFeasible_iff.mpr ⟨fun j ↦ by
            rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            nlinarith [(isDualFeasible_iff.mp hy₀).1 j, hAtyh j],
           fun i ↦ add_nonneg ((isDualFeasible_iff.mp hy₀).2 i)
             (mul_nonneg hα_pos.le (hyh_nn i))⟩
        have hle := weak_duality hx₀ hyα
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at hle
        have hval : α * (-(b ⬝ᵥ yh)) = b ⬝ᵥ y₀ - c ⬝ᵥ x₀ + 1 :=
          inv_mul_cancel_right₀ hbyh.ne' _
        linarith
  obtain ⟨z, hz, hMz⟩ := hfeasM
  let x : n → K := fun j ↦ z (Sum.inl j)
  let y : m → K := fun i ↦ z (Sum.inr i)
  have hzsplit : z = Sum.elim x y := by ext (j | i) <;> rfl
  have hx : IsPrimalFeasible A b x :=
    isPrimalFeasible_iff.mpr ⟨fun i ↦ by
      have hi := hMz (Sum.inl (Sum.inl i))
      dsimp only [M, d] at hi
      rw [mulVec_rowBlock, Sum.elim_inl, mulVec_rowBlock, Sum.elim_inl,
        Sum.elim_inl, Sum.elim_inl, hzsplit, mulVec_colBlock, Matrix.zero_mulVec,
        add_zero] at hi
      exact hi,
     fun j ↦ hz (Sum.inl j)⟩
  have hy : IsDualFeasible A c y :=
    isDualFeasible_iff.mpr ⟨fun j ↦ by
      have hj := hMz (Sum.inl (Sum.inr j))
      dsimp only [M, d] at hj
      rw [mulVec_rowBlock, Sum.elim_inl, mulVec_rowBlock, Sum.elim_inr,
        Sum.elim_inl, Sum.elim_inr, hzsplit, mulVec_colBlock, Matrix.zero_mulVec,
        zero_add, Matrix.neg_mulVec, Pi.neg_apply, Pi.neg_apply, neg_le_neg_iff] at hj
      exact hj,
     fun i ↦ hz (Sum.inr i)⟩
  have hle3 : b ⬝ᵥ y ≤ c ⬝ᵥ x := by
    have h3 := hMz (Sum.inr ())
    dsimp only [M, d] at h3
    rw [mulVec_rowBlock, Sum.elim_inr, Sum.elim_inr] at h3
    simp only [colBlock, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] at h3
    change -(c ⬝ᵥ x) + b ⬝ᵥ y ≤ 0 at h3
    linarith
  have heq : c ⬝ᵥ x = b ⬝ᵥ y := le_antisymm (weak_duality hx hy) hle3
  exact ⟨x, y, hx, hy, heq, isPrimalOptimal_of_eq_dual hx hy heq,
    isDualOptimal_of_eq_primal hx hy heq⟩

/-- **Proposition 3 (`\label{p-lp-fa}`, part 1)**: strong LP duality (`\ref{t-lp}`) implies
`FarkasIneqNonneg` (`\ref{fark}`) via the auxiliary primal-dual LPs `(\ref{faP})` and `(\ref{faD})`.
-/
theorem lp_duality_implies_farkasIneqNonneg (A : Matrix m n K) (b : m → K)
    (hlp : ∀ {A' : Matrix m (n ⊕ Unit) K} {b' : m → K} {c' : n ⊕ Unit → K},
      (∃ x, IsPrimalFeasible A' b' x) → (∃ y, IsDualFeasible A' c' y) →
        ∃ x y, IsPrimalFeasible A' b' x ∧ IsDualFeasible A' c' y ∧ c' ⬝ᵥ x = b' ⬝ᵥ y ∧
          IsPrimalOptimal A' b' c' x ∧ IsDualOptimal A' b' c' y) :
    FarkasIneqNonneg A b := by
  rw [farkasIneqNonneg_def]
  refine ⟨fun hno ↦ ?_, fun ⟨y, hy, hyA, hyb⟩ ↦ not_exists_nonneg_mulVec_le_of_dual hy hyA hyb⟩
  let A_aux : Matrix m (n ⊕ Unit) K := Matrix.of fun i ↦ Sum.elim (A i) (fun _ ↦ -1)
  let c_aux : n ⊕ Unit → K := Sum.elim 0 (fun _ ↦ -1)
  let t₀ : K := ∑ i : m, max (-b i) 0
  have ht₀_nn : 0 ≤ t₀ := Finset.sum_nonneg fun i _ ↦ le_max_right _ _
  have hP_aux : ∃ z : n ⊕ Unit → K, IsPrimalFeasible A_aux b z := by
    refine ⟨Sum.elim 0 (fun _ ↦ t₀), isPrimalFeasible_iff.mpr ⟨fun i ↦ ?_, fun k ↦ ?_⟩⟩
    · simp only [A_aux, Matrix.of_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add,
        neg_mul, one_mul, Fintype.sum_unique]
      have hbi : -b i ≤ t₀ :=
        (le_max_left (-b i) 0).trans
          (Finset.single_le_sum (f := fun i' ↦ max (-b i') 0)
            (fun i' _ ↦ le_max_right _ _) (Finset.mem_univ i))
      linarith
    · rcases k with j | ⟨⟩
      · exact le_rfl
      · exact ht₀_nn
  have hD_aux : ∃ y : m → K, IsDualFeasible A_aux c_aux y :=
    ⟨0, isDualFeasible_iff.mpr
      ⟨fun k ↦ by rcases k with j | ⟨⟩ <;> simp [c_aux], fun _ ↦ le_rfl⟩⟩
  obtain ⟨z, y, hz, hy, heq, _, _⟩ := hlp hP_aux hD_aux
  let x : n → K := fun j ↦ z (Sum.inl j)
  let t : K := z (Sum.inr ())
  have ht_nn : 0 ≤ t := (isPrimalFeasible_iff.mp hz).2 (Sum.inr ())
  have hAx : ∀ i, (A *ᵥ x) i - t ≤ b i := fun i ↦ by
    have hi := (isPrimalFeasible_iff.mp hz).1 i
    simpa [A_aux, x, t, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg] using hi
  have ht_ne : t ≠ 0 := by
    intro ht0
    refine hno ⟨x, fun j ↦ (isPrimalFeasible_iff.mp hz).2 (Sum.inl j), fun i ↦ ?_⟩
    linarith [hAx i]
  have ht_pos : 0 < t := lt_of_le_of_ne ht_nn (Ne.symm ht_ne)
  have hdot : y ⬝ᵥ b = -t := by
    rw [dotProduct_comm, ← heq]
    simp [c_aux, t, dotProduct, Fintype.sum_sum_type]
  refine ⟨y, (isDualFeasible_iff.mp hy).2, fun j ↦ ?_, by linarith⟩
  have hj := (isDualFeasible_iff.mp hy).1 (Sum.inl j)
  simpa [A_aux, c_aux, Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm] using hj

/-- **Proposition 3 (`\label{p-lp-fa}`, part 2)**: if `(P)` is infeasible and `(D)` is feasible,
then `(D)` is unbounded (for every bound `M`, there exists a dual feasible `y` with `b ⬝ᵥ y < M`).
-/
theorem dual_unbounded_of_primal_infeasible
    {A : Matrix m n K} {b : m → K} {c : n → K}
    (hP_infeas : ¬ ∃ x, IsPrimalFeasible A b x)
    (hD_feas : ∃ y, IsDualFeasible A c y) :
    ∀ M : K, ∃ y : m → K, IsDualFeasible A c y ∧ b ⬝ᵥ y < M := by
  have hno : ¬ ∃ x : n → K, 0 ≤ x ∧ A *ᵥ x ≤ b :=
    fun ⟨x, hx, hAx⟩ ↦ hP_infeas ⟨x, isPrimalFeasible_iff.mpr ⟨hAx, hx⟩⟩
  obtain ⟨y, hy, hyA, hyb⟩ := ((farkasIneqNonneg_def A b).mp (farkasIneqNonneg_holds A b)).mp hno
  obtain ⟨y₀, hy₀⟩ := hD_feas
  have hneg : 0 < -(y ⬝ᵥ b) := neg_pos.mpr hyb
  intro M
  set α : K := max 0 ((b ⬝ᵥ y₀ - M + 1) * (-(y ⬝ᵥ b))⁻¹)
  have hα_nn : 0 ≤ α := le_max_left _ _
  refine ⟨y₀ + α • y, isDualFeasible_iff.mpr ⟨fun j ↦ ?_,
    fun i ↦ add_nonneg ((isDualFeasible_iff.mp hy₀).2 i) (mul_nonneg hα_nn (hy i))⟩, ?_⟩
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hAyj : (Aᵀ *ᵥ y) j = (y ᵥ* A) j := by
      simp [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
    rw [hAyj]
    linarith [(isDualFeasible_iff.mp hy₀).1 j, mul_nonneg hα_nn (hyA j)]
  · rw [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_comm b y]
    have hα_le : (b ⬝ᵥ y₀ - M + 1) * (-(y ⬝ᵥ b))⁻¹ ≤ α := le_max_right _ _
    have hval : ((b ⬝ᵥ y₀ - M + 1) * (-(y ⬝ᵥ b))⁻¹) * (-(y ⬝ᵥ b)) = b ⬝ᵥ y₀ - M + 1 :=
      inv_mul_cancel_right₀ hneg.ne' _
    nlinarith

end FarkasAndLP

/-! ### Section 4: The theorems of Gordan and Ville -/

section GordanVilleDefs

variable {m n K : Type*} [Fintype m] [Fintype n] [CommSemiring K] [PartialOrder K]

/-- Gordan's theorem of the alternative:
`¬ ∃ x ≥ 0, x ≠ 0 ∧ A *ᵥ x = 0 ↔ ∃ y, ∀ j, 0 < (y ᵥ* A) j`. -/
def GordanAlt (A : Matrix m n K) : Prop :=
  (¬ ∃ x : n → K, 0 ≤ x ∧ x ≠ 0 ∧ A *ᵥ x = 0) ↔ ∃ y : m → K, ∀ j, 0 < (y ᵥ* A) j

lemma gordanAlt_def (A : Matrix m n K) :
    GordanAlt A ↔
      ((¬ ∃ x : n → K, 0 ≤ x ∧ x ≠ 0 ∧ A *ᵥ x = 0) ↔ ∃ y : m → K, ∀ j, 0 < (y ᵥ* A) j) :=
  .rfl

@[simp, grind =] lemma gordanAlt_iff {A : Matrix m n K} :
    GordanAlt A ↔
      ((∀ x : n → K, (∀ j, 0 ≤ x j) → ¬ x = 0 → ¬ A *ᵥ x = 0) ↔
        ∃ y : m → K, ∀ j, 0 < (y ᵥ* A) j) := by
  simp [gordanAlt_def, Pi.le_def]

/-- Ville's theorem of the alternative:
`¬ ∃ x ≥ 0, x ≠ 0 ∧ A *ᵥ x ≤ 0 ↔ ∃ y ≥ 0, ∀ j, 0 < (y ᵥ* A) j`. -/
def VilleAlt (A : Matrix m n K) : Prop :=
  (¬ ∃ x : n → K, 0 ≤ x ∧ x ≠ 0 ∧ A *ᵥ x ≤ 0) ↔ ∃ y : m → K, 0 ≤ y ∧ ∀ j, 0 < (y ᵥ* A) j

lemma villeAlt_def (A : Matrix m n K) :
    VilleAlt A ↔
      ((¬ ∃ x : n → K, 0 ≤ x ∧ x ≠ 0 ∧ A *ᵥ x ≤ 0) ↔ ∃ y : m → K, 0 ≤ y ∧ ∀ j, 0 < (y ᵥ* A) j) :=
  .rfl

@[simp, grind =] lemma villeAlt_iff {A : Matrix m n K} :
    VilleAlt A ↔
      ((∀ x : n → K, (∀ j, 0 ≤ x j) → ¬ x = 0 → ¬ ∀ i, (A *ᵥ x) i ≤ 0) ↔
        ∃ y : m → K, (∀ i, 0 ≤ y i) ∧ ∀ j, 0 < (y ᵥ* A) j) := by
  simp [villeAlt_def, Pi.le_def]

end GordanVilleDefs

section GordanVilleEquivalence

variable {m n K : Type*} [Fintype m] [Fintype n] [CommRing K] [LinearOrder K]
  [IsStrictOrderedRing K]

/-- **Proposition 4 (`\label{p-govi}`, part 1)**: Gordan's theorem (`\ref{gordan}`) implies
Ville's theorem (`\ref{ville}`) via slack variables `A *ᵥ x + s = 0`. -/
theorem gordan_implies_ville (A : Matrix m n K)
    (hg : ∀ (A' : Matrix m (n ⊕ m) K), GordanAlt A') :
    VilleAlt A := by
  classical
  rw [villeAlt_def]
  constructor
  · intro hno
    let M : Matrix m (n ⊕ m) K := colBlock A (1 : Matrix m m K)
    have hnoM : ¬ ∃ z : n ⊕ m → K, 0 ≤ z ∧ z ≠ 0 ∧ M *ᵥ z = 0 := by
      rintro ⟨z, hz, hzne, hMz⟩
      let x : n → K := fun j ↦ z (Sum.inl j)
      let s : m → K := fun i ↦ z (Sum.inr i)
      have hsplit : z = Sum.elim x s := by ext (j | i) <;> rfl
      rw [hsplit, mulVec_colBlock, Matrix.one_mulVec] at hMz
      have hx0 : x = 0 := by
        by_contra hxne
        refine hno ⟨x, fun j ↦ hz (Sum.inl j), hxne, fun i ↦ ?_⟩
        change (A *ᵥ x) i ≤ 0
        have hi : (A *ᵥ x) i + s i = 0 := congrFun hMz i
        have hsi : 0 ≤ s i := hz (Sum.inr i)
        linarith
      have hs0 : s = 0 := by
        rw [hx0, Matrix.mulVec_zero, zero_add] at hMz
        exact hMz
      exact hzne (by rw [hsplit, hx0, hs0]; ext (j | i) <;> rfl)
    obtain ⟨y, hyM⟩ := ((gordanAlt_def M).mp (hg M)).mp hnoM
    refine ⟨y, fun i ↦ ?_, fun j ↦ ?_⟩
    · have hi : 0 < (y ᵥ* M) (Sum.inr i) := hyM (Sum.inr i)
      have hyi : 0 < y i := by
        simpa [colBlock, M, Matrix.vecMul, dotProduct, Matrix.one_apply] using hi
      exact hyi.le
    · have hj : 0 < (y ᵥ* M) (Sum.inl j) := hyM (Sum.inl j)
      simpa [colBlock, M, Matrix.vecMul, dotProduct] using hj
  · rintro ⟨y, hy, hyA⟩ ⟨x, hx, hxne, hAx⟩
    have hpos : 0 < (y ᵥ* A) ⬝ᵥ x := dotProduct_pos_of_pos_of_nonneg_ne_zero hyA hx hxne
    have hnonpos : y ⬝ᵥ (A *ᵥ x) ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hy i) (hAx i)
    rw [Matrix.dotProduct_mulVec] at hnonpos
    linarith

/-- **Proposition 4 (`\label{p-govi}`, part 2)**: Ville's theorem (`\ref{ville}`) implies
Gordan's theorem (`\ref{gordan}`) by stacking `[A; -A]`. -/
theorem ville_implies_gordan (A : Matrix m n K)
    (hv : ∀ (A' : Matrix (m ⊕ m) n K), VilleAlt A') :
    GordanAlt A := by
  rw [gordanAlt_def]
  constructor
  · intro hno
    let M : Matrix (m ⊕ m) n K := rowBlock A (-A)
    have hnoM : ¬ ∃ x : n → K, 0 ≤ x ∧ x ≠ 0 ∧ M *ᵥ x ≤ 0 := by
      rintro ⟨x, hx, hxne, hMx⟩
      refine hno ⟨x, hx, hxne, funext fun i ↦ le_antisymm (hMx (Sum.inl i)) ?_⟩
      have hi : (-A *ᵥ x) i ≤ 0 := hMx (Sum.inr i)
      simpa [Matrix.neg_mulVec, Pi.neg_apply, Left.neg_nonpos_iff] using hi
    obtain ⟨w, _, hwM⟩ := ((villeAlt_def M).mp (hv M)).mp hnoM
    let y : m → K := (fun i ↦ w (Sum.inl i)) - (fun i ↦ w (Sum.inr i))
    have hwsplit : w = Sum.elim (fun i ↦ w (Sum.inl i)) (fun i ↦ w (Sum.inr i)) := by
      ext (i | i) <;> rfl
    refine ⟨y, fun j ↦ ?_⟩
    have hj := hwM j
    dsimp only [M] at hj
    rw [hwsplit, vecMul_rowBlock, Matrix.vecMul_neg, Pi.add_apply, Pi.neg_apply] at hj
    simpa [y, Matrix.sub_vecMul] using hj
  · rintro ⟨y, hyA⟩ ⟨x, hx, hxne, hAx⟩
    have hpos : 0 < (y ᵥ* A) ⬝ᵥ x := dotProduct_pos_of_pos_of_nonneg_ne_zero hyA hx hxne
    rw [← Matrix.dotProduct_mulVec, hAx, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos

end GordanVilleEquivalence

section GordanVilleMinimax

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Proposition 4 (`\label{p-govi}`, part 3)**: von Neumann's minimax theorem (`\ref{t-mm}`)
implies Ville's theorem (`\ref{ville}`) because the game value `v` must be strictly positive. -/
theorem minimax_implies_ville (A : Matrix m n ℝ)
    (hmm : ∃ v : ℝ, IsGameValue A v) :
    VilleAlt A := by
  rw [villeAlt_def]
  constructor
  · intro hno
    obtain ⟨v, hv⟩ := hmm
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := isGameValue_iff.mp hv
    have hxne : (⇑x.weights : n → ℝ) ≠ 0 := by
      intro hx0
      have htot := x.total_of_fintype
      simp [hx0] at htot
    have hv_pos : 0 < v := by
      by_contra hvle; push Not at hvle
      exact hno ⟨⇑x.weights, x.weights_nonneg, hxne,
        fun i ↦ ((isMinMaxStrategy_iff.mp hx).1 i).trans hvle⟩
    exact ⟨⇑y.weights, y.weights_nonneg, fun j ↦ hv_pos.trans_le ((isMaxMinStrategy_iff.mp hy).1 j)⟩
  · rintro ⟨y, hy, hyA⟩ ⟨x, hx, hxne, hAx⟩
    have hpos : 0 < (y ᵥ* A) ⬝ᵥ x := dotProduct_pos_of_pos_of_nonneg_ne_zero hyA hx hxne
    have hnonpos : y ⬝ᵥ (A *ᵥ x) ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hy i) (hAx i)
    rw [Matrix.dotProduct_mulVec] at hnonpos
    linarith

/-- **Proposition 4 (`\label{p-govi}`, part 4)**: Ville's theorem (`\ref{ville}`) implies von
Neumann's minimax theorem (`\ref{t-mm}`) by shifting payoffs `A' = A - 1 u 1ᵀ` around the max-min
value `u`. -/
theorem ville_implies_minimax [Nonempty m] [Nonempty n] (A : Matrix m n ℝ)
    (hville : ∀ (A' : Matrix m n ℝ), VilleAlt A') :
    ∃ v : ℝ, IsGameValue A v ∧
      ∀ {x : Convexity.StdSimplex ℝ n} {v' : ℝ} {y : Convexity.StdSimplex ℝ m} {u' : ℝ},
        IsMinMaxStrategy A x v' → IsMaxMinStrategy A y u' →
          u' = v ∧ v' = v ∧ IsSaddleStrategy A y x v := by
  obtain ⟨y₀, u, hy₀⟩ := exists_isMaxMinStrategy A
  let A' : Matrix m n ℝ := A - Matrix.of fun _ _ ↦ u
  have hA'mul : ∀ (z : n → ℝ) (i : m), (A' *ᵥ z) i = (A *ᵥ z) i - u * ∑ j, z j := fun z i ↦ by
    simp [A', Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  have hA'vec : ∀ (w : m → ℝ) (j : n), (w ᵥ* A') j = (w ᵥ* A) j - (∑ i, w i) * u := fun w j ↦ by
    simp [A', Matrix.vecMul, dotProduct, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  have hex_x : ∃ x : Convexity.StdSimplex ℝ n, ∀ i, (A' *ᵥ ⇑x.weights) i ≤ 0 := by
    by_contra hno
    have hno_cone : ¬ ∃ x : n → ℝ, 0 ≤ x ∧ x ≠ 0 ∧ A' *ᵥ x ≤ 0 := by
      rintro ⟨x, hx, hxne, hA'x⟩
      have hs_pos : 0 < ∑ j, x j := by
        have h1 : ∀ _ : n, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
        simpa [dotProduct] using dotProduct_pos_of_pos_of_nonneg_ne_zero h1 hx hxne
      let xs : Convexity.StdSimplex ℝ n :=
        ⟨Finsupp.equivFunOnFinite.symm (fun j ↦ x j * (∑ j', x j')⁻¹),
          fun j ↦ mul_nonneg (hx j) (inv_nonneg.mpr hs_pos.le), by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
          simp [← Finset.sum_mul, mul_inv_cancel₀ hs_pos.ne']⟩
      refine hno ⟨xs, fun i ↦ ?_⟩
      have hi : (A' *ᵥ ⇑xs.weights) i = (A' *ᵥ x) i * (∑ j', x j')⁻¹ := by
        simp [xs, Matrix.mulVec, dotProduct, ← mul_assoc, ← Finset.sum_mul]
      rw [hi]
      exact mul_nonpos_of_nonpos_of_nonneg (hA'x i) (inv_nonneg.mpr hs_pos.le)
    obtain ⟨w, hw, hwA'⟩ := ((villeAlt_def A').mp (hville A')).mp hno_cone
    obtain ⟨j₀⟩ := ‹Nonempty n›
    have hwne : w ≠ 0 := by
      intro hw0
      have hj₀ := hwA' j₀
      simp [hw0] at hj₀
    have hsw_pos : 0 < ∑ i, w i := by
      have h1 : ∀ _ : m, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
      simpa [dotProduct] using dotProduct_pos_of_pos_of_nonneg_ne_zero h1 hw hwne
    let ys : Convexity.StdSimplex ℝ m :=
      ⟨Finsupp.equivFunOnFinite.symm (fun i ↦ w i * (∑ i', w i')⁻¹),
        fun i ↦ mul_nonneg (hw i) (inv_nonneg.mpr hsw_pos.le), by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
        simp [← Finset.sum_mul, mul_inv_cancel₀ hsw_pos.ne']⟩
    have hys_w : ∀ i, ys.weights i = w i * (∑ i', w i')⁻¹ := fun _ ↦ rfl
    have hysA' : ∀ j, 0 < ((⇑ys.weights) ᵥ* A') j := fun j ↦ by
      have hj : ((⇑ys.weights) ᵥ* A') j = (w ᵥ* A') j * (∑ i', w i')⁻¹ := by
        simp only [Matrix.vecMul, dotProduct, hys_w]
        calc ∑ i : m, w i * (∑ i', w i')⁻¹ * A' i j
            = ∑ i : m, (w i * A' i j) * (∑ i', w i')⁻¹ :=
                Finset.sum_congr rfl fun i _ ↦ by ring
          _ = (∑ i : m, w i * A' i j) * (∑ i', w i')⁻¹ := (Finset.sum_mul _ _ _).symm
      rw [hj]
      exact mul_pos (hwA' j) (inv_pos.mpr hsw_pos)
    let ε : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ ((⇑ys.weights) ᵥ* A') j)
    have hε_pos : 0 < ε := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hysA' j
    have hy_imp : ∀ j, u + ε ≤ ((⇑ys.weights) ᵥ* A) j := fun j ↦ by
      have hle : ε ≤ ((⇑ys.weights) ᵥ* A') j := Finset.inf'_le _ (Finset.mem_univ j)
      rw [hA'vec, ys.total_of_fintype, one_mul] at hle
      linarith
    linarith [(isMaxMinStrategy_iff.mp hy₀).2 ys (u + ε) hy_imp]
  obtain ⟨x₀, hx₀'⟩ := hex_x
  have hx₀ : IsMinMaxStrategy A x₀ u :=
    isMinMaxStrategy_iff.mpr ⟨fun i ↦ by
      have hi := hx₀' i
      rw [hA'mul, x₀.total_of_fintype, mul_one] at hi
      linarith,
     fun x' v' h' ↦ by
      calc u = ∑ j : n, u * x'.weights j := by
              rw [← Finset.mul_sum, x'.total_of_fintype, mul_one]
        _ ≤ ((⇑y₀.weights) ᵥ* A) ⬝ᵥ (⇑x'.weights) :=
              Finset.sum_le_sum fun j _ ↦
                mul_le_mul_of_nonneg_right ((isMaxMinStrategy_iff.mp hy₀).1 j) (x'.weights_nonneg j)
        _ = (⇑y₀.weights) ⬝ᵥ (A *ᵥ ⇑x'.weights) :=
              (Matrix.dotProduct_mulVec (⇑y₀.weights) A (⇑x'.weights)).symm
        _ ≤ ∑ i : m, y₀.weights i * v' :=
              Finset.sum_le_sum fun i _ ↦
                mul_le_mul_of_nonneg_left (h' i) (y₀.weights_nonneg i)
        _ = v' := by rw [← Finset.sum_mul, y₀.total_of_fintype, one_mul]⟩
  refine ⟨u, isGameValue_iff.mpr ⟨⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩⟩, ?_⟩
  intro x v' y u' hx hy
  have hv' : v' = u := hx.value_eq hx₀
  have hu' : u' = u := hy.value_eq hy₀
  refine ⟨hu', hv', isSaddleStrategy_iff_isMinMax_and_isMaxMin.mpr ⟨hv' ▸ hx, hu' ▸ hy⟩⟩

/-- Unconditional validity of Ville's theorem (`\ref{ville}`) for real matrices. -/
theorem villeAlt_holds (A : Matrix m n ℝ) : VilleAlt A := by
  classical
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [villeAlt_def]
    exact ⟨fun _ ↦ ⟨0, le_rfl, fun j ↦ IsEmpty.elim hn j⟩,
      fun _ ⟨x, _, hxne, _⟩ ↦ hxne (funext fun j ↦ IsEmpty.elim hn j)⟩
  · rcases isEmpty_or_nonempty m with hm | hm
    · rw [villeAlt_def]
      obtain ⟨j₀⟩ := hn
      constructor
      · intro hno
        refine False.elim (hno ⟨Pi.single j₀ 1, fun j ↦ ?_, fun h ↦ ?_,
          fun i ↦ IsEmpty.elim hm i⟩)
        · by_cases h : j = j₀ <;> simp [h]
        · simpa using congrFun h j₀
      · rintro ⟨w, _, hpos⟩ _
        have h0 : (w ᵥ* A) j₀ = 0 := by simp [Matrix.vecMul, dotProduct]
        have hj₀ := hpos j₀
        rw [h0] at hj₀
        exact lt_irrefl 0 hj₀
    · exact minimax_implies_ville A ((minimax_theorem A).imp fun _ h ↦ h.1)

/-- Unconditional validity of Gordan's theorem (`\ref{gordan}`) for real matrices. -/
theorem gordanAlt_holds (A : Matrix m n ℝ) : GordanAlt A :=
  ville_implies_gordan A fun A' ↦ villeAlt_holds A'

end GordanVilleMinimax

end Papers.arxiv_2205_11196
