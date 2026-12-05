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

public import Papers.arxiv_2205_11196.DantzigTucker
public import PaperLib.Optimization.LinearProgramming.BasicFeasible
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Perturbation Counterexample and Brooks–Reny Game Matrix Construction

This module formalizes the perturbation counterexample and matrix definitions from Section 9 of
Bernhard von Stengel, *Zero-Sum Games and Linear Programming Duality*
(`arXiv:2205.11196`):

- **Objective perturbation counterexample**: for the two-variable linear program `max x_2` subject
  to `x_2 ≤ 1`, `x ≥ 0` in `ℝ²`, `(x_1, 1)` is primal optimal for every `x_1 ≥ 0` (in particular
  `(0, 1)`), Dantzig's skew-symmetric game `B` has an all-zero row and column yielding an optimal
  pure saddle strategy with `t = 0`, and for every `ε > 0` the perturbed objective `ε x_1 + x_2`
  produces an unbounded linear program.
- **Entrywise matrix and submatrix-inverse norms**: `matrixMaxNorm`, `vecMaxNorm`, and
  `maxSubmatrixInvNorm`.
- **Brooks–Reny matrix `hatA`, scale `α`, shift `d`, and game matrix `P`** (`(\ref{hatA})`,
  `(\ref{dalpha})`, `(\ref{PP})`): `brooksRenyHatA`, `brooksRenyAlpha`, `brooksRenyShift`,
  `brooksRenyGameMatrix`, and their row/column action identities.

## Main declarations

- `Papers.arxiv_2205_11196.perturbation_counterexample`.
- `Papers.arxiv_2205_11196.matrixMaxNorm`, `Papers.arxiv_2205_11196.vecMaxNorm`,
  `Papers.arxiv_2205_11196.maxSubmatrixInvNorm`.
- `Papers.arxiv_2205_11196.brooksRenyHatA`, `Papers.arxiv_2205_11196.brooksRenyAlpha`,
  `Papers.arxiv_2205_11196.brooksRenyShift`, `Papers.arxiv_2205_11196.brooksRenyGameMatrix`.

## Source correspondence

- `9bsum.tex` (`\label{s-adler}`, lines 2216–2321, equations
  `(\ref{hatA})`, `(\ref{dalpha})`, and `(\ref{PP})`).

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2205_11196

/-! ### Perturbation counterexample for Dantzig's game -/

section PerturbationCounterexample

/-- **Objective perturbation counterexample** (`\label{s-adler}`, lines 2223–2233):
for `max x_2` subject to `x_2 ≤ 1`, `x ≥ 0` in `ℝ²`, every `(x₁, 1)` with `x₁ ≥ 0` (in particular
`(0, 1)`) is primal optimal, Dantzig's game `B` admits an optimal pure saddle strategy with `t = 0`
at an all-zero row and column, and for every `ε > 0` the perturbed LP `max (ε x₁ + x₂)` is
primal unbounded. -/
theorem perturbation_counterexample :
    let A : Matrix (Fin 1) (Fin 2) ℝ := !![0, 1]
    let b : Fin 1 → ℝ := ![1]
    let c : Fin 2 → ℝ := ![0, 1]
    IsPrimalOptimal A b c ![0, 1] ∧
    (∀ x₁ : ℝ, 0 ≤ x₁ → IsPrimalOptimal A b c ![x₁, 1]) ∧
    (let B := dantzigGameMatrix A b c
     let j₀ : (Fin 1 ⊕ Fin 2) ⊕ Unit := .inl (.inr 0)
     let z₀ : Convexity.StdSimplex ℝ ((Fin 1 ⊕ Fin 2) ⊕ Unit) := Convexity.StdSimplex.single j₀
     (∀ col, B j₀ col = 0) ∧ (∀ row, B row j₀ = 0) ∧
     z₀.weights (.inr ()) = 0 ∧ IsSaddleStrategy B z₀ z₀ 0 ∧ B *ᵥ ⇑z₀.weights ≤ 0) ∧
    (∀ ε : ℝ, 0 < ε → ∀ M : ℝ, ∃ x : Fin 2 → ℝ, IsPrimalFeasible A b x ∧ M < ![ε, 1] ⬝ᵥ x) := by
  dsimp only
  set A : Matrix (Fin 1) (Fin 2) ℝ := !![0, 1]
  set b : Fin 1 → ℝ := ![1]
  set c : Fin 2 → ℝ := ![0, 1]
  have hopt_gen : ∀ x₁ : ℝ, 0 ≤ x₁ → IsPrimalOptimal A b c ![x₁, 1] := by
    intro x₁ hx₁
    refine isPrimalOptimal_iff.mpr ⟨isPrimalFeasible_iff.mpr ⟨fun i ↦ ?_, fun j ↦ ?_⟩, ?_⟩
    · fin_cases i
      simp [A, b, Matrix.mulVec, dotProduct]
    · fin_cases j <;> simp [hx₁]
    · intro x' hx'
      obtain ⟨hx'1, -⟩ := isPrimalFeasible_iff.mp hx'
      have h0 := hx'1 0
      simp only [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul, zero_add] at h0
      simp [c, dotProduct, Fin.sum_univ_two, h0]
  refine ⟨hopt_gen 0 le_rfl, hopt_gen, ?_, ?_⟩
  · set B := dantzigGameMatrix A b c
    set j₀ : (Fin 1 ⊕ Fin 2) ⊕ Unit := .inl (.inr 0)
    set z₀ : Convexity.StdSimplex ℝ ((Fin 1 ⊕ Fin 2) ⊕ Unit) := Convexity.StdSimplex.single j₀
    have hrow0 : ∀ col, B j₀ col = 0 := by
      intro col
      rcases col with (i | j) | u
      · fin_cases i; simp [B, j₀, A]
      · fin_cases j <;> simp [B, j₀]
      · cases u; simp [B, j₀, c]
    have hcol0 : ∀ row, B row j₀ = 0 := by
      intro row
      rcases row with (i | j) | u
      · fin_cases i; simp [B, j₀, A]
      · fin_cases j <;> simp [B, j₀]
      · cases u; simp [B, j₀, c]
    have hBz0 : B *ᵥ ⇑z₀.weights = 0 := by
      ext row
      simp [Matrix.mulVec, dotProduct, z₀, Convexity.StdSimplex.single, Finsupp.single_apply,
        hcol0 row]
    have hzt0 : z₀.weights (.inr ()) = 0 := by
      simp [z₀, j₀, Convexity.StdSimplex.single]
    refine ⟨hrow0, hcol0, hzt0, ?_, hBz0.le⟩
    refine isSaddleStrategy_iff.mpr ⟨fun y' ↦ ?_, fun x' ↦ ?_⟩
    · rw [expectedPayoff_eq_dotProduct_mulVec, hBz0, dotProduct_zero]
    · rw [expectedPayoff_eq_vecMul_dotProduct]
      have hzB : (⇑z₀.weights) ᵥ* B = 0 := by
        ext col
        simp [Matrix.vecMul, dotProduct, z₀, Convexity.StdSimplex.single, Finsupp.single_apply,
          hrow0 col]
      rw [hzB, zero_dotProduct]
  · intro ε hε M
    let x₁ : ℝ := max 0 ((M + 1) / ε)
    refine ⟨![x₁, 1], isPrimalFeasible_iff.mpr ⟨fun i ↦ ?_, fun j ↦ ?_⟩, ?_⟩
    · fin_cases i
      simp [A, b, Matrix.mulVec, dotProduct]
    · fin_cases j
      · exact le_max_left 0 _
      · exact zero_le_one
    · have hmul : M + 1 ≤ ε * x₁ := by
        have hdiv : (M + 1) / ε ≤ x₁ := le_max_right 0 _
        have h1 := (div_le_iff₀ hε).mp hdiv
        linarith [mul_comm x₁ ε]
      simp only [b, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_one]
      linarith

end PerturbationCounterexample

/-! ### Brooks–Reny matrix `hatA`, scale `α`, and game matrix `P` -/

section BrooksRenyDefs

variable {m n p q : Type*}

/-- Entrywise maximum absolute value `max_{i, j} |D i j|` of a matrix `D` (defaulting to `0` when
`p × q` is empty). -/
noncomputable def matrixMaxNorm [Fintype p] [Fintype q] (D : Matrix p q ℝ) : ℝ := by
  classical
  exact if h : Nonempty (p × q) then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr h) fun idx : p × q ↦ |D idx.1 idx.2|
  else 0

/-- Nonnegativity of `matrixMaxNorm D`. -/
lemma matrixMaxNorm_nonneg [Fintype p] [Fintype q] (D : Matrix p q ℝ) :
    0 ≤ matrixMaxNorm D := by
  classical
  dsimp only [matrixMaxNorm]
  split_ifs with h
  · obtain ⟨idx⟩ := h
    exact (abs_nonneg _).trans (Finset.le_sup' (fun idx : p × q ↦ |D idx.1 idx.2|)
      (Finset.mem_univ idx))
  · exact le_rfl

/-- Every entry `|D i j|` is bounded by `matrixMaxNorm D`. -/
lemma abs_apply_le_matrixMaxNorm [Fintype p] [Fintype q] (D : Matrix p q ℝ) (i : p) (j : q) :
    |D i j| ≤ matrixMaxNorm D := by
  classical
  dsimp only [matrixMaxNorm]
  split_ifs with h
  · exact Finset.le_sup' (fun idx : p × q ↦ |D idx.1 idx.2|) (Finset.mem_univ (i, j))
  · exact False.elim (h ⟨(i, j)⟩)

/-- Upper bound criterion for `matrixMaxNorm D`. -/
lemma matrixMaxNorm_le [Fintype p] [Fintype q] {D : Matrix p q ℝ} {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ i j, |D i j| ≤ M) : matrixMaxNorm D ≤ M := by
  classical
  dsimp only [matrixMaxNorm]
  split_ifs with hne
  · exact Finset.sup'_le _ _ fun idx _ ↦ h idx.1 idx.2
  · exact hM

/-- Entrywise maximum absolute value `max_i |v i|` of a vector `v` (defaulting to `0` when `p` is
empty). -/
noncomputable def vecMaxNorm [Fintype p] (v : p → ℝ) : ℝ := by
  classical
  exact if h : Nonempty p then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr h) fun i : p ↦ |v i|
  else 0

/-- Evaluation of `vecMaxNorm v` as a `Finset.sup'` on nonempty index types. -/
lemma vecMaxNorm_of_nonempty [Fintype p] [h : Nonempty p] (v : p → ℝ) :
    vecMaxNorm v = Finset.univ.sup' (Finset.univ_nonempty_iff.mpr h) fun i : p ↦ |v i| := by
  classical
  dsimp only [vecMaxNorm]
  exact dite_eq_left h

/-- Nonnegativity of `vecMaxNorm v`. -/
lemma vecMaxNorm_nonneg [Fintype p] (v : p → ℝ) : 0 ≤ vecMaxNorm v := by
  classical
  dsimp only [vecMaxNorm]
  split_ifs with h
  · obtain ⟨i⟩ := h
    exact (abs_nonneg _).trans (Finset.le_sup' (fun i : p ↦ |v i|) (Finset.mem_univ i))
  · exact le_rfl

/-- Every coordinate `|v i|` is bounded by `vecMaxNorm v`. -/
lemma abs_apply_le_vecMaxNorm [Fintype p] (v : p → ℝ) (i : p) : |v i| ≤ vecMaxNorm v := by
  classical
  dsimp only [vecMaxNorm]
  split_ifs with h
  · exact Finset.le_sup' (fun i : p ↦ |v i|) (Finset.mem_univ i)
  · exact False.elim (h ⟨i⟩)

/-- Maximum entrywise norm `max_W ‖W⁻¹‖` over all invertible square submatrices
`W = D.submatrix rows cols` of `D`, defaulting to `0` when no invertible square submatrix exists
(`(\ref{dalpha})`). -/
noncomputable def maxSubmatrixInvNorm [Fintype p] [Fintype q] (D : Matrix p q ℝ) : ℝ := by
  classical
  let vals : Finset ℝ :=
    (Finset.range (Fintype.card p + 1)).biUnion fun k ↦
      (Finset.univ.filter fun rc : (Fin k ↪ p) × (Fin k ↪ q) ↦
        IsUnit (D.submatrix rc.1 rc.2).det).image fun rc ↦
          matrixMaxNorm (D.submatrix rc.1 rc.2)⁻¹
  exact if h : vals.Nonempty then vals.max' h else 0

/-- Nonnegativity of `maxSubmatrixInvNorm D`. -/
lemma maxSubmatrixInvNorm_nonneg [Fintype p] [Fintype q] (D : Matrix p q ℝ) :
    0 ≤ maxSubmatrixInvNorm D := by
  classical
  dsimp only [maxSubmatrixInvNorm]
  split_ifs with h
  · obtain ⟨x, hx⟩ := h
    have hx' := hx
    rw [Finset.mem_biUnion] at hx'
    obtain ⟨k, _, hk⟩ := hx'
    rw [Finset.mem_image] at hk
    obtain ⟨rc, _, rfl⟩ := hk
    exact (matrixMaxNorm_nonneg _).trans (Finset.le_max' _ _ hx)
  · exact le_rfl

/-- Any invertible square submatrix `W` satisfies `matrixMaxNorm W⁻¹ ≤ maxSubmatrixInvNorm D`. -/
lemma matrixMaxNorm_inv_le_maxSubmatrixInvNorm [Fintype p] [Fintype q]
    (D : Matrix p q ℝ) {k : ℕ} (rows : Fin k ↪ p) (cols : Fin k ↪ q)
    (hW : IsUnit (D.submatrix rows cols).det) :
    matrixMaxNorm (D.submatrix rows cols)⁻¹ ≤ maxSubmatrixInvNorm D := by
  classical
  dsimp only [maxSubmatrixInvNorm]
  have hk : k ∈ Finset.range (Fintype.card p + 1) := by
    refine Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
    simpa using Fintype.card_le_of_embedding rows
  have hmem : matrixMaxNorm (D.submatrix rows cols)⁻¹ ∈
      (Finset.range (Fintype.card p + 1)).biUnion fun k' ↦
        (Finset.univ.filter fun rc : (Fin k' ↪ p) × (Fin k' ↪ q) ↦
          IsUnit (D.submatrix rc.1 rc.2).det).image fun rc ↦
            matrixMaxNorm (D.submatrix rc.1 rc.2)⁻¹ :=
    Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_image.mpr
      ⟨(rows, cols), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW⟩, rfl⟩⟩
  split_ifs with hne
  · exact Finset.le_max' _ _ hmem
  · exact False.elim (hne ⟨_, hmem⟩)

/-- Skew-extended constraint matrix `hatA = [[0, -Aᵀ], [A, 0], [-cᵀ, bᵀ]]` of size
`(n + m + 1) × (n + m)` (`(\ref{hatA})`). -/
def brooksRenyHatA (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) :
    Matrix ((n ⊕ m) ⊕ Unit) (n ⊕ m) ℝ :=
  Matrix.of fun r col ↦
    match r, col with
    | .inl (.inl _), .inl _ => 0
    | .inl (.inl j), .inr i => -A i j
    | .inl (.inr i), .inl j => A i j
    | .inl (.inr _), .inr _ => 0
    | .inr (), .inl j => -c j
    | .inr (), .inr i => b i

/-- Definitional unfolding lemma for `brooksRenyHatA`. -/
lemma brooksRenyHatA_def (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) :
    brooksRenyHatA A b c = Matrix.of fun r col ↦
      match r, col with
      | .inl (.inl _), .inl _ => 0
      | .inl (.inl j), .inr i => -A i j
      | .inl (.inr i), .inl j => A i j
      | .inl (.inr _), .inr _ => 0
      | .inr (), .inl j => -c j
      | .inr (), .inr i => b i := by
  ext r col; rcases r with (j | i) | ⟨⟩ <;> rcases col with j' | i' <;> simp [brooksRenyHatA]

@[simp, grind =] lemma brooksRenyHatA_inl_inl_inl
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (j j' : n) :
    brooksRenyHatA A b c (.inl (.inl j)) (.inl j') = 0 := by simp [brooksRenyHatA]

@[simp, grind =] lemma brooksRenyHatA_inl_inl_inr
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (j : n) (i : m) :
    brooksRenyHatA A b c (.inl (.inl j)) (.inr i) = -A i j := by simp [brooksRenyHatA]

@[simp, grind =] lemma brooksRenyHatA_inl_inr_inl
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (i : m) (j : n) :
    brooksRenyHatA A b c (.inl (.inr i)) (.inl j) = A i j := by simp [brooksRenyHatA]

@[simp, grind =] lemma brooksRenyHatA_inl_inr_inr
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (i i' : m) :
    brooksRenyHatA A b c (.inl (.inr i)) (.inr i') = 0 := by simp [brooksRenyHatA]

@[simp, grind =] lemma brooksRenyHatA_inr_inl
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (j : n) :
    brooksRenyHatA A b c (.inr ()) (.inl j) = -c j := by simp [brooksRenyHatA]

@[simp, grind =] lemma brooksRenyHatA_inr_inr
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (i : m) :
    brooksRenyHatA A b c (.inr ()) (.inr i) = b i := by simp [brooksRenyHatA]

/-- Top-block row action of `brooksRenyHatA`. -/
lemma brooksRenyHatA_mulVec_inl_inl [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (w : n ⊕ m → ℝ) (j : n) :
    (brooksRenyHatA A b c *ᵥ w) (.inl (.inl j)) =
      -(Aᵀ *ᵥ fun i ↦ w (.inr i)) j := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, brooksRenyHatA_inl_inl_inl,
    brooksRenyHatA_inl_inl_inr, zero_mul, Finset.sum_const_zero, zero_add, neg_mul,
    Finset.sum_neg_distrib, Matrix.transpose_apply]

/-- Middle-block row action of `brooksRenyHatA`. -/
lemma brooksRenyHatA_mulVec_inl_inr [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (w : n ⊕ m → ℝ) (i : m) :
    (brooksRenyHatA A b c *ᵥ w) (.inl (.inr i)) =
      (A *ᵥ fun j ↦ w (.inl j)) i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, brooksRenyHatA_inl_inr_inl,
    brooksRenyHatA_inl_inr_inr, zero_mul, Finset.sum_const_zero, add_zero]

/-- Bottom-row action of `brooksRenyHatA`. -/
lemma brooksRenyHatA_mulVec_inr [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (w : n ⊕ m → ℝ) :
    (brooksRenyHatA A b c *ᵥ w) (.inr ()) =
      -c ⬝ᵥ (fun j ↦ w (.inl j)) + b ⬝ᵥ (fun i ↦ w (.inr i)) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, brooksRenyHatA_inr_inl,
    brooksRenyHatA_inr_inr, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

/-- Brooks–Reny scaling factor `α = 2 r² max{‖b‖, ‖c‖} max_W ‖W⁻¹‖ + 1` (`(\ref{dalpha})`),
where `r = (brooksRenyHatA A b c).rank`. -/
noncomputable def brooksRenyAlpha [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) : ℝ :=
  let hatA := brooksRenyHatA A b c
  2 * (hatA.rank : ℝ) ^ 2 * max (vecMaxNorm b) (vecMaxNorm c) *
    maxSubmatrixInvNorm hatA + 1

/-- Definitional unfolding lemma for `brooksRenyAlpha`. -/
lemma brooksRenyAlpha_def [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) :
    brooksRenyAlpha A b c =
      2 * ((brooksRenyHatA A b c).rank : ℝ) ^ 2 * max (vecMaxNorm b) (vecMaxNorm c) *
        maxSubmatrixInvNorm (brooksRenyHatA A b c) + 1 := by
  simp [brooksRenyAlpha]

/-- Lower bound `1 ≤ brooksRenyAlpha A b c`. -/
lemma one_le_brooksRenyAlpha [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) :
    1 ≤ brooksRenyAlpha A b c := by
  rw [brooksRenyAlpha_def]
  have hmax : 0 ≤ max (vecMaxNorm b) (vecMaxNorm c) :=
    (vecMaxNorm_nonneg b).trans (le_max_left _ _)
  have hinv : 0 ≤ maxSubmatrixInvNorm (brooksRenyHatA A b c) := maxSubmatrixInvNorm_nonneg _
  have hterm : 0 ≤ 2 * ((brooksRenyHatA A b c).rank : ℝ) ^ 2 *
      max (vecMaxNorm b) (vecMaxNorm c) * maxSubmatrixInvNorm (brooksRenyHatA A b c) := by
    positivity
  linarith

/-- Strict positivity `0 < brooksRenyAlpha A b c`. -/
lemma brooksRenyAlpha_pos [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) :
    0 < brooksRenyAlpha A b c :=
  zero_lt_one.trans_le (one_le_brooksRenyAlpha A b c)

/-- Constant column-shift vector `[c; -b; 0]` appearing in the Brooks–Reny game matrix `(\ref{PP})`.
-/
@[expose] def brooksRenyShift (b : m → ℝ) (c : n → ℝ) : (n ⊕ m) ⊕ Unit → ℝ :=
  Sum.elim (Sum.elim c (-b)) (fun _ ↦ 0)

@[simp, grind =] lemma brooksRenyShift_inl_inl (b : m → ℝ) (c : n → ℝ) (j : n) :
    brooksRenyShift b c (.inl (.inl j)) = c j := rfl

@[simp, grind =] lemma brooksRenyShift_inl_inr (b : m → ℝ) (c : n → ℝ) (i : m) :
    brooksRenyShift b c (.inl (.inr i)) = -b i := rfl

@[simp, grind =] lemma brooksRenyShift_inr (b : m → ℝ) (c : n → ℝ) :
    brooksRenyShift b c (.inr ()) = 0 := rfl

/-- Entrywise bound `|brooksRenyShift b c r| ≤ max (vecMaxNorm b) (vecMaxNorm c)`. -/
lemma abs_brooksRenyShift_le [Fintype m] [Fintype n]
    (b : m → ℝ) (c : n → ℝ) (r : (n ⊕ m) ⊕ Unit) :
    |brooksRenyShift b c r| ≤ max (vecMaxNorm b) (vecMaxNorm c) := by
  rcases r with (j | i) | ⟨⟩
  · simpa [brooksRenyShift] using
      (abs_apply_le_vecMaxNorm c j).trans (le_max_right (vecMaxNorm b) (vecMaxNorm c))
  · simpa [brooksRenyShift] using
      (abs_apply_le_vecMaxNorm b i).trans (le_max_left (vecMaxNorm b) (vecMaxNorm c))
  · simp only [brooksRenyShift, Sum.elim_inr, abs_zero]
    exact (vecMaxNorm_nonneg b).trans (le_max_left _ _)

/-- Brooks–Reny zero-sum game matrix `P` of size `(n + m + 1) × (n + m + 1)` (`(\ref{PP})`):
`P = [[0, -α Aᵀ, 0], [α A, 0, 0], [-α cᵀ, α bᵀ, 0]] + [c; -b; 0] 1ᵀ`. -/
noncomputable def brooksRenyGameMatrix [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) :
    Matrix ((n ⊕ m) ⊕ Unit) ((n ⊕ m) ⊕ Unit) ℝ :=
  let α := brooksRenyAlpha A b c
  let hatA := brooksRenyHatA A b c
  let d := brooksRenyShift b c
  Matrix.of fun r col ↦
    match col with
    | .inl w => α * hatA r w + d r
    | .inr () => d r

/-- Definitional unfolding lemma for `brooksRenyGameMatrix`. -/
lemma brooksRenyGameMatrix_def [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) :
    brooksRenyGameMatrix A b c = Matrix.of fun r col ↦
      match col with
      | .inl w => brooksRenyAlpha A b c * brooksRenyHatA A b c r w + brooksRenyShift b c r
      | .inr () => brooksRenyShift b c r := by
  ext r col; rcases col with w | ⟨⟩ <;> simp [brooksRenyGameMatrix]

@[simp, grind =] lemma brooksRenyGameMatrix_inl_col [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (r : (n ⊕ m) ⊕ Unit) (w : n ⊕ m) :
    brooksRenyGameMatrix A b c r (.inl w) =
      brooksRenyAlpha A b c * brooksRenyHatA A b c r w + brooksRenyShift b c r := by
  simp [brooksRenyGameMatrix]

@[simp, grind =] lemma brooksRenyGameMatrix_inr_col [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (r : (n ⊕ m) ⊕ Unit) :
    brooksRenyGameMatrix A b c r (.inr ()) = brooksRenyShift b c r := by
  simp [brooksRenyGameMatrix]

/-- Row action of `brooksRenyGameMatrix` on an arbitrary vector `z`. -/
lemma brooksRenyGameMatrix_mulVec [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (z : (n ⊕ m) ⊕ Unit → ℝ) (r : (n ⊕ m) ⊕ Unit) :
    (brooksRenyGameMatrix A b c *ᵥ z) r =
      brooksRenyAlpha A b c * (brooksRenyHatA A b c *ᵥ fun w ↦ z (.inl w)) r +
        brooksRenyShift b c r * ∑ k, z k := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
    PUnit.default_eq_unit, brooksRenyGameMatrix_inl_col, brooksRenyGameMatrix_inr_col, add_mul,
    Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  ring

/-- Row action of `brooksRenyGameMatrix` on a probability vector `z` (`∑ k, z k = 1`). -/
lemma brooksRenyGameMatrix_mulVec_of_sum_eq_one [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    {z : (n ⊕ m) ⊕ Unit → ℝ} (hz : ∑ k, z k = 1) (r : (n ⊕ m) ⊕ Unit) :
    (brooksRenyGameMatrix A b c *ᵥ z) r =
      brooksRenyAlpha A b c * (brooksRenyHatA A b c *ᵥ fun w ↦ z (.inl w)) r +
        brooksRenyShift b c r := by
  rw [brooksRenyGameMatrix_mulVec, hz, mul_one]

/-- First-block column action of `brooksRenyGameMatrix`. -/
lemma brooksRenyGameMatrix_vecMul_inl_inl [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (z : (n ⊕ m) ⊕ Unit → ℝ) (j : n) :
    (z ᵥ* brooksRenyGameMatrix A b c) (.inl (.inl j)) =
      (c ⬝ᵥ (fun j' ↦ z (.inl (.inl j'))) - b ⬝ᵥ (fun i ↦ z (.inl (.inr i)))) +
        brooksRenyAlpha A b c * (Aᵀ *ᵥ fun i ↦ z (.inl (.inr i))) j -
          brooksRenyAlpha A b c * c j * z (.inr ()) := by
  simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
    PUnit.default_eq_unit, brooksRenyGameMatrix_inl_col, brooksRenyHatA_inl_inl_inl,
    brooksRenyHatA_inl_inr_inl, brooksRenyHatA_inr_inl, brooksRenyShift_inl_inl,
    brooksRenyShift_inl_inr, brooksRenyShift_inr, mul_zero, Finset.sum_const_zero, add_zero,
    mul_add, Finset.sum_add_distrib, mul_neg, Finset.sum_neg_distrib, Matrix.mulVec,
    Matrix.transpose_apply]
  rw [Finset.mul_sum,
    Finset.sum_congr rfl fun x _ ↦ (by ring :
      z (.inl (.inr x)) * (brooksRenyAlpha A b c * A x j) =
        brooksRenyAlpha A b c * (A x j * z (.inl (.inr x)))),
    Finset.sum_congr rfl fun x _ ↦ mul_comm (z (.inl (.inl x))) (c x),
    Finset.sum_congr rfl fun x _ ↦ mul_comm (z (.inl (.inr x))) (b x)]
  ring

/-- Second-block column action of `brooksRenyGameMatrix`. -/
lemma brooksRenyGameMatrix_vecMul_inl_inr [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (z : (n ⊕ m) ⊕ Unit → ℝ) (i : m) :
    (z ᵥ* brooksRenyGameMatrix A b c) (.inl (.inr i)) =
      (c ⬝ᵥ (fun j ↦ z (.inl (.inl j))) - b ⬝ᵥ (fun i' ↦ z (.inl (.inr i')))) -
        brooksRenyAlpha A b c * (A *ᵥ fun j ↦ z (.inl (.inl j))) i +
          brooksRenyAlpha A b c * b i * z (.inr ()) := by
  simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
    PUnit.default_eq_unit, brooksRenyGameMatrix_inl_col, brooksRenyHatA_inl_inl_inr,
    brooksRenyHatA_inl_inr_inr, brooksRenyHatA_inr_inr, brooksRenyShift_inl_inl,
    brooksRenyShift_inl_inr, brooksRenyShift_inr, mul_zero, Finset.sum_const_zero, add_zero,
    mul_add, Finset.sum_add_distrib, mul_neg, Finset.sum_neg_distrib, Matrix.mulVec]
  rw [Finset.mul_sum,
    Finset.sum_congr rfl fun x _ ↦ (by ring :
      z (.inl (.inl x)) * (brooksRenyAlpha A b c * A i x) =
        brooksRenyAlpha A b c * (A i x * z (.inl (.inl x)))),
    Finset.sum_congr rfl fun x _ ↦ mul_comm (z (.inl (.inl x))) (c x),
    Finset.sum_congr rfl fun x _ ↦ mul_comm (z (.inl (.inr x))) (b x)]
  ring

/-- Final-column action of `brooksRenyGameMatrix`. -/
lemma brooksRenyGameMatrix_vecMul_inr [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (z : (n ⊕ m) ⊕ Unit → ℝ) :
    (z ᵥ* brooksRenyGameMatrix A b c) (.inr ()) =
      c ⬝ᵥ (fun j ↦ z (.inl (.inl j))) - b ⬝ᵥ (fun i ↦ z (.inl (.inr i))) := by
  simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
    PUnit.default_eq_unit, brooksRenyGameMatrix_inr_col, brooksRenyShift_inl_inl,
    brooksRenyShift_inl_inr, brooksRenyShift_inr, mul_zero, add_zero, mul_neg,
    Finset.sum_neg_distrib]
  simp only [mul_comm]
  ring

end BrooksRenyDefs

end Papers.arxiv_2205_11196
