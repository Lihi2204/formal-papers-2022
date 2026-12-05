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
public import PaperLib.Optimization.LinearProgramming.BasicFeasible

/-!
# Carathéodory–Adler Basic Attainment and the Extended Skew-Symmetric Game `D_M`

This module formalizes Lemma 2, the auxiliary basic feasible system
`(\ref{basic})`, and Theorem 8 from Section 8 of Bernhard von
Stengel, *Zero-Sum Games and Linear Programming Duality* (`arXiv:2205.11196`):

- **Lemma 2**: Carathéodory–Adler basic feasible attainment without strong LP
  duality (`caratheodory_exists_isBasicFeasible`, `caratheodory_adler_dotProduct_le`,
  `caratheodory_adler_min_eq`).
- **Slack-expanded basic feasible solutions**: `slackAugMatrix`,
  `IsIneqBasicFeasible`, `basicSystemMatrix`, `basicSystemRhs`, `IsBasicSystemFeasible`, and
  existence of an optimal basic feasible solution `(z*, w*)` minimizing `w` subject to
  `C *ᵥ z - 1 w ≤ d`, `d ⬝ᵥ z - w ≤ 0`, `0 ≤ z`, `0 ≤ w` (`exists_optimal_basicSystem`).
- **Theorem 8**: extended skew-symmetric game matrix `extendedSkewGameMatrix`
  (`D_M` in `(\ref{DM})`) and `extended_skew_game_theorem` (`v ≥ 0`, part `(a)` `v = 0 ↔ w* = 0`
  with explicit min-max and max-min strategies, part `(b)` when `v > 0` every max-min strategy
  `(q, r, s)` has `r = 0`, `s = v`, `C *ᵥ q ≤ 0`, `d ⬝ᵥ q < 0`, infeasibility of `C *ᵥ z ≤ d`,
  `v < 1`, and `w* = (M + 1) / (v⁻¹ - 1)`), proved directly without strong LP duality.

## Main declarations

- `Papers.arxiv_2205_11196.caratheodory_exists_isBasicFeasible`,
  `Papers.arxiv_2205_11196.caratheodory_adler_dotProduct_le`,
  `Papers.arxiv_2205_11196.caratheodory_adler_min_eq`.
- `Papers.arxiv_2205_11196.slackAugMatrix`,
  `Papers.arxiv_2205_11196.IsIneqBasicFeasible`,
  `Papers.arxiv_2205_11196.basicSystemMatrix`,
  `Papers.arxiv_2205_11196.basicSystemRhs`,
  `Papers.arxiv_2205_11196.IsBasicSystemFeasible`,
  `Papers.arxiv_2205_11196.basicSystem_obj_apply`,
  `Papers.arxiv_2205_11196.exists_optimal_basicSystem`.
- `Papers.arxiv_2205_11196.extendedSkewGameMatrix`,
  `Papers.arxiv_2205_11196.extended_skew_game_theorem`.

## Source correspondence

- `9bsum.tex` (`\label{s-M}`, Lemma `\ref{l-cara}`, equations
  `(\ref{cara})`, `(\ref{basic})`, `(\ref{M})`, `(\ref{DM})`, `(\ref{D=})`, `(\ref{P'})`,
  `(\ref{D'})`, `(\ref{t})`, `(\ref{DD})`, `(\ref{tv})`, `(\ref{Czt})`, `(\ref{w*})`,
  `(\ref{Dbar})`, `(\ref{chain})`, `(\ref{w*=})`, Theorem `\ref{t-DM}`).

## Formalization Notes

None.
-/

public section

open scoped Matrix
open PaperLib

namespace Papers.arxiv_2205_11196

/-! ### Lemma 2: Carathéodory–Adler basic feasible attainment -/

section CaratheodoryAdler

variable {m n K : Type*} [Fintype n] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Lemma 2(a)**: if the standard-form linear system `A *ᵥ x = b`, `0 ≤ x` is
feasible over a linearly ordered field `K`, it admits a basic feasible solution `xStar` whose
support is contained in that of `x`. -/
theorem caratheodory_exists_isBasicFeasible {A : Matrix m n K} {b : m → K} {x : n → K}
    (hx : LinearProgramming.IsPrimalFeasible A b x) :
    ∃ xStar : n → K, LinearProgramming.IsBasicFeasible A b xStar ∧
      {j | xStar j ≠ 0} ⊆ {j | x j ≠ 0} := by
  obtain ⟨xStar, hxStar, -, hsub⟩ :=
    LinearProgramming.exists_isBasicFeasible_dotProduct_le_of_bddBelow (c := 0)
      ⟨0, fun _ _ ↦ by simp⟩ hx
  exact ⟨xStar, hxStar, hsub⟩

/-- **Lemma 2(b) (`\label{l-cara}`, Adler)**: if `c ⬝ᵥ x'` is bounded below over all standard-form
feasible `x'`, then every feasible `x` admits a basic feasible `xStar` with `c ⬝ᵥ xStar ≤ c ⬝ᵥ x`
and support contained in that of `x`. -/
theorem caratheodory_adler_dotProduct_le {A : Matrix m n K} {b : m → K} {c x : n → K}
    (hbdd : ∃ lb : K, ∀ x', LinearProgramming.IsPrimalFeasible A b x' → lb ≤ c ⬝ᵥ x')
    (hx : LinearProgramming.IsPrimalFeasible A b x) :
    ∃ xStar : n → K, LinearProgramming.IsBasicFeasible A b xStar ∧ c ⬝ᵥ xStar ≤ c ⬝ᵥ x ∧
      {j | xStar j ≠ 0} ⊆ {j | x j ≠ 0} :=
  LinearProgramming.exists_isBasicFeasible_dotProduct_le_of_bddBelow hbdd hx

/-- **Lemma 2(c)**: when the standard-form LP `min c ⬝ᵥ x` s.t. `A *ᵥ x = b`,
`0 ≤ x` is feasible and bounded below, the minimum over basic feasible solutions equals the
minimum over all feasible solutions and is attained at a basic feasible `xStar`. -/
theorem caratheodory_adler_min_eq {A : Matrix m n K} {b : m → K} {c : n → K}
    (hfeas : ∃ x, LinearProgramming.IsPrimalFeasible A b x)
    (hbdd : ∃ lb : K, ∀ x', LinearProgramming.IsPrimalFeasible A b x' → lb ≤ c ⬝ᵥ x') :
    ∃ xStar : n → K, LinearProgramming.IsBasicFeasible A b xStar ∧
      IsLeast ((c ⬝ᵥ ·) '' {x | LinearProgramming.IsBasicFeasible A b x}) (c ⬝ᵥ xStar) ∧
      IsLeast ((c ⬝ᵥ ·) '' {x | LinearProgramming.IsPrimalFeasible A b x}) (c ⬝ᵥ xStar) := by
  obtain ⟨xStar, hxStar, hopt⟩ :=
    LinearProgramming.exists_isBasicFeasible_and_isPrimalOptimal_of_bddBelow hfeas hbdd
  obtain ⟨h1, h2⟩ := LinearProgramming.isLeast_basicFeasible_and_primalFeasible hxStar hopt
  exact ⟨xStar, hxStar, h1, h2⟩

end CaratheodoryAdler

/-! ### Slack-expanded basic feasible solutions and system `(\ref{basic})` -/

section SlackBasicSystem

/-- The slack-augmented equality matrix `[A, I]` on `m × (n ⊕ m)`. -/
@[expose] def slackAugMatrix {m n R : Type*} [DecidableEq m] [Zero R] [One R]
    (A : Matrix m n R) : Matrix m (n ⊕ m) R :=
  Matrix.of fun i ↦ Sum.elim (A i) ((1 : Matrix m m R) i)

/-- Definitional unfolding lemma for `slackAugMatrix`. -/
lemma slackAugMatrix_def {m n R : Type*} [DecidableEq m] [Zero R] [One R] (A : Matrix m n R) :
    slackAugMatrix A = Matrix.of fun i ↦ Sum.elim (A i) ((1 : Matrix m m R) i) := rfl

@[simp, grind =] lemma slackAugMatrix_inl {m n R : Type*} [DecidableEq m] [Zero R] [One R]
    (A : Matrix m n R) (i : m) (j : n) : slackAugMatrix A i (.inl j) = A i j := rfl

@[simp, grind =] lemma slackAugMatrix_inr {m n R : Type*} [DecidableEq m] [Zero R] [One R]
    (A : Matrix m n R) (i i' : m) :
    slackAugMatrix A i (.inr i') = (1 : Matrix m m R) i i' := rfl

/-- A vector `x : n → R` is a *basic feasible solution* to the inequality system `A *ᵥ x ≤ b`,
`0 ≤ x` if there exists a nonnegative slack vector `p : m → R` such that `(x, p)` is a basic
feasible solution to `[A, I] *ᵥ (x, p) = b`. -/
@[expose] def IsIneqBasicFeasible {m n R : Type*} [DecidableEq m] [Fintype n] [Fintype m]
    [CommRing R] [PartialOrder R] (A : Matrix m n R) (b : m → R) (x : n → R) : Prop :=
  ∃ p : m → R, LinearProgramming.IsBasicFeasible (slackAugMatrix A) b (Sum.elim x p)

/-- Definitional unfolding lemma for `IsIneqBasicFeasible`. -/
lemma isIneqBasicFeasible_def {m n R : Type*} [DecidableEq m] [Fintype n] [Fintype m]
    [CommRing R] [PartialOrder R] (A : Matrix m n R) (b : m → R) (x : n → R) :
    IsIneqBasicFeasible A b x =
      ∃ p : m → R, LinearProgramming.IsBasicFeasible (slackAugMatrix A) b (Sum.elim x p) := rfl

@[simp, grind =] lemma isIneqBasicFeasible_iff {m n R : Type*} [DecidableEq m]
    [Fintype n] [Fintype m] [CommRing R] [PartialOrder R]
    (A : Matrix m n R) (b : m → R) (x : n → R) :
    IsIneqBasicFeasible A b x ↔
      ∃ p : m → R, LinearProgramming.IsBasicFeasible (slackAugMatrix A) b (Sum.elim x p) := .rfl

private lemma slackAugMatrix_mulVec {m n R : Type*} [DecidableEq m] [Fintype n] [Fintype m]
    [CommSemiring R] (A : Matrix m n R) (x : n → R) (p : m → R) (i : m) :
    (slackAugMatrix A *ᵥ Sum.elim x p) i = (A *ᵥ x) i + p i := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

/-- Every inequality basic feasible solution is inequality primal feasible. -/
theorem IsIneqBasicFeasible.isPrimalFeasible {m n R : Type*} [DecidableEq m]
    [Fintype n] [Fintype m] [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {A : Matrix m n R} {b : m → R} {x : n → R} (hx : IsIneqBasicFeasible A b x) :
    IsPrimalFeasible A b x := by
  obtain ⟨p, hp⟩ := hx
  obtain ⟨hsol, hnonneg⟩ :=
    LinearProgramming.isBasicFeasible_iff_isBasicSolution_and_nonneg.mp hp
  refine isPrimalFeasible_iff.mpr ⟨fun i ↦ ?_, fun j ↦ hnonneg (.inl j)⟩
  have heq := congrFun hsol.mulVec_eq i; rw [slackAugMatrix_mulVec] at heq
  have hp0 : 0 ≤ p i := by simpa using hnonneg (.inr i)
  calc (A *ᵥ x) i ≤ (A *ᵥ x) i + p i := le_add_of_nonneg_right hp0
    _ = b i := heq

/-- Coefficient matrix `[[C, -1], [dᵀ, -1]]` of the auxiliary inequality system `(\ref{basic})`
in variables `(z, w) : k ⊕ Unit`. -/
@[expose] def basicSystemMatrix {k R : Type*} [Ring R] (C : Matrix k k R) (d : k → R) :
    Matrix (k ⊕ Unit) (k ⊕ Unit) R :=
  Matrix.of fun r col ↦ match r, col with
    | .inl i, .inl j => C i j
    | .inl _, .inr () => -1
    | .inr (), .inl j => d j
    | .inr (), .inr () => -1

/-- Definitional unfolding lemma for `basicSystemMatrix`. -/
lemma basicSystemMatrix_def {k R : Type*} [Ring R] (C : Matrix k k R) (d : k → R) :
    basicSystemMatrix C d = Matrix.of fun r col ↦ match r, col with
      | .inl i, .inl j => C i j
      | .inl _, .inr () => -1
      | .inr (), .inl j => d j
      | .inr (), .inr () => -1 := rfl

@[simp, grind =] lemma basicSystemMatrix_inl_inl {k R : Type*} [Ring R]
    (C : Matrix k k R) (d : k → R) (i j : k) :
    basicSystemMatrix C d (.inl i) (.inl j) = C i j := rfl

@[simp, grind =] lemma basicSystemMatrix_inl_inr {k R : Type*} [Ring R]
    (C : Matrix k k R) (d : k → R) (i : k) :
    basicSystemMatrix C d (.inl i) (.inr ()) = -1 := rfl

@[simp, grind =] lemma basicSystemMatrix_inr_inl {k R : Type*} [Ring R]
    (C : Matrix k k R) (d : k → R) (j : k) :
    basicSystemMatrix C d (.inr ()) (.inl j) = d j := rfl

@[simp, grind =] lemma basicSystemMatrix_inr_inr {k R : Type*} [Ring R]
    (C : Matrix k k R) (d : k → R) :
    basicSystemMatrix C d (.inr ()) (.inr ()) = -1 := rfl

/-- Right-hand side `(d, 0)` of the auxiliary inequality system `(\ref{basic})`. -/
@[expose] def basicSystemRhs {k R : Type*} [Zero R] (d : k → R) : k ⊕ Unit → R :=
  Sum.elim d (fun _ ↦ 0)

/-- Definitional unfolding lemma for `basicSystemRhs`. -/
lemma basicSystemRhs_def {k R : Type*} [Zero R] (d : k → R) :
    basicSystemRhs d = Sum.elim d (fun _ ↦ 0) := rfl

@[simp, grind =] lemma basicSystemRhs_inl {k R : Type*} [Zero R] (d : k → R) (i : k) :
    basicSystemRhs d (.inl i) = d i := rfl

@[simp, grind =] lemma basicSystemRhs_inr {k R : Type*} [Zero R] (d : k → R) :
    basicSystemRhs d (.inr ()) = 0 := rfl

/-- Feasibility of `(z, w)` for the auxiliary inequality system `(\ref{basic})`:
`C *ᵥ z - 1 w ≤ d`, `d ⬝ᵥ z - w ≤ 0`, `0 ≤ z`, and `0 ≤ w`. -/
@[expose] def IsBasicSystemFeasible {k R : Type*} [Fintype k] [CommRing R] [PartialOrder R]
    (C : Matrix k k R) (d : k → R) (z : k → R) (w : R) : Prop :=
  (∀ i, (C *ᵥ z) i - w ≤ d i) ∧ d ⬝ᵥ z - w ≤ 0 ∧ (∀ i, 0 ≤ z i) ∧ 0 ≤ w

/-- Definitional unfolding lemma for `IsBasicSystemFeasible`. -/
lemma isBasicSystemFeasible_def {k R : Type*} [Fintype k] [CommRing R] [PartialOrder R]
    (C : Matrix k k R) (d : k → R) (z : k → R) (w : R) :
    IsBasicSystemFeasible C d z w =
      ((∀ i, (C *ᵥ z) i - w ≤ d i) ∧ d ⬝ᵥ z - w ≤ 0 ∧ (∀ i, 0 ≤ z i) ∧ 0 ≤ w) := rfl

@[simp, grind =] lemma isBasicSystemFeasible_iff {k R : Type*} [Fintype k] [CommRing R]
    [PartialOrder R] (C : Matrix k k R) (d : k → R) (z : k → R) (w : R) :
    IsBasicSystemFeasible C d z w ↔
      (∀ i, (C *ᵥ z) i - w ≤ d i) ∧ d ⬝ᵥ z - w ≤ 0 ∧ (∀ i, 0 ≤ z i) ∧ 0 ≤ w := .rfl

private lemma basicSystemMatrix_mulVec_inl {k R : Type*} [Fintype k] [CommRing R]
    (C : Matrix k k R) (d : k → R) (z : k → R) (w : R) (i : k) :
    (basicSystemMatrix C d *ᵥ Sum.elim z (fun _ ↦ w)) (.inl i) = (C *ᵥ z) i - w := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg]

private lemma basicSystemMatrix_mulVec_inr {k R : Type*} [Fintype k] [CommRing R]
    (C : Matrix k k R) (d : k → R) (z : k → R) (w : R) :
    (basicSystemMatrix C d *ᵥ Sum.elim z (fun _ ↦ w)) (.inr ()) = d ⬝ᵥ z - w := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg]

private lemma isPrimalFeasible_basicSystem_iff {k R : Type*} [Fintype k] [CommRing R]
    [PartialOrder R] (C : Matrix k k R) (d : k → R) (z : k → R) (w : R) :
    IsPrimalFeasible (basicSystemMatrix C d) (basicSystemRhs d) (Sum.elim z (fun _ ↦ w)) ↔
      IsBasicSystemFeasible C d z w := by
  rw [isPrimalFeasible_iff, isBasicSystemFeasible_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ ?_, ?_, fun i ↦ h2 (.inl i), h2 (.inr ())⟩,
    fun ⟨hC, hd, hz, hw⟩ ↦ ⟨fun r ↦ ?_, fun u ↦ ?_⟩⟩
  · simpa [basicSystemMatrix_mulVec_inl] using h1 (.inl i)
  · simpa [basicSystemMatrix_mulVec_inr] using h1 (.inr ())
  · rcases r with i | ⟨⟩
    · simpa [basicSystemMatrix_mulVec_inl] using hC i
    · rw [basicSystemMatrix_mulVec_inr]; exact hd
  · rcases u with i | ⟨⟩ <;> simp [hz, hw]

/-- Objective projection `w` on the slack-augmented auxiliary system. -/
lemma basicSystem_obj_apply {k R : Type*} [Fintype k] [Semiring R]
    (z : k → R) (w : R) (p : k ⊕ Unit → R) :
    (Sum.elim (Sum.elim (fun _ : k ↦ (0 : R)) (fun _ : Unit ↦ (1 : R)))
      (fun _ : k ⊕ Unit ↦ (0 : R))) ⬝ᵥ Sum.elim (Sum.elim z (fun _ ↦ w)) p = w := by
  simp [dotProduct, Fintype.sum_sum_type]

/-- Slack-augmented equality feasibility from `IsBasicSystemFeasible`. -/
lemma basicSystem_slack_feasible {k R : Type*} [DecidableEq k] [Fintype k] [CommRing R]
    [PartialOrder R] [IsOrderedRing R] {C : Matrix k k R} {d : k → R} {z : k → R} {w : R}
    (hzw : IsBasicSystemFeasible C d z w) :
    ∃ p : k ⊕ Unit → R, LinearProgramming.IsPrimalFeasible
      (slackAugMatrix (basicSystemMatrix C d)) (basicSystemRhs d)
      (Sum.elim (Sum.elim z (fun _ ↦ w)) p) := by
  refine ⟨fun r ↦ basicSystemRhs d r - (basicSystemMatrix C d *ᵥ Sum.elim z (fun _ ↦ w)) r, ?_⟩
  rw [LinearProgramming.isPrimalFeasible_iff]
  refine ⟨funext fun r ↦ by simp [slackAugMatrix_mulVec], fun u ↦ ?_⟩
  rcases u with (i | _) | (i | u2)
  · exact hzw.2.2.1 i
  · exact hzw.2.2.2
  · simp only [Sum.elim_inr, basicSystemRhs_inl, basicSystemMatrix_mulVec_inl]
    exact sub_nonneg.mpr (hzw.1 i)
  · cases u2; simp only [Sum.elim_inr, basicSystemRhs_inr, basicSystemMatrix_mulVec_inr]
    exact sub_nonneg.mpr hzw.2.1

/-- Standard-form primal optimality on the slack-augmented auxiliary system from minimal `w*`. -/
lemma basicSystem_isPrimalOptimal {k R : Type*} [DecidableEq k] [Fintype k] [CommRing R]
    [PartialOrder R] [IsOrderedRing R] {C : Matrix k k R} {d : k → R} {zStar : k → R} {wStar : R}
    (hStar_feas : IsBasicSystemFeasible C d zStar wStar)
    (hStar_min : ∀ (z : k → R) (w : R), IsBasicSystemFeasible C d z w → wStar ≤ w) :
    ∃ pStar : k ⊕ Unit → R, LinearProgramming.IsPrimalOptimal
      (slackAugMatrix (basicSystemMatrix C d)) (basicSystemRhs d)
      (Sum.elim (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) (fun _ ↦ 0))
      (Sum.elim (Sum.elim zStar (fun _ ↦ wStar)) pStar) := by
  obtain ⟨pStar, hpStar⟩ := basicSystem_slack_feasible hStar_feas
  refine ⟨pStar, hpStar, fun u hu ↦ ?_⟩
  let z' : k → R := fun i ↦ u (.inl (.inl i)); let w' : R := u (.inl (.inr ()))
  have hu_eq : u = Sum.elim (Sum.elim z' (fun _ ↦ w')) (fun r ↦ u (.inr r)) := by
    ext x; rcases x with (i | ⟨⟩) | r <;> rfl
  have hzw' : IsBasicSystemFeasible C d z' w' := by
    refine ⟨fun i ↦ ?_, ?_, fun i ↦ hu.nonneg (.inl (.inl i)), hu.nonneg (.inl (.inr ()))⟩
    · have hr := congrFun hu.mulVec_eq (.inl i)
      rw [hu_eq, slackAugMatrix_mulVec, basicSystemMatrix_mulVec_inl] at hr
      simp only [basicSystemRhs_inl] at hr
      exact (le_add_of_nonneg_right (hu.nonneg (.inr (.inl i)))).trans_eq hr
    · have hr := congrFun hu.mulVec_eq (.inr ())
      rw [hu_eq, slackAugMatrix_mulVec, basicSystemMatrix_mulVec_inr] at hr
      simp only [basicSystemRhs_inr] at hr
      exact (le_add_of_nonneg_right (hu.nonneg (.inr (.inr ())))).trans_eq hr
  rw [basicSystem_obj_apply, hu_eq, basicSystem_obj_apply]; exact hStar_min z' w' hzw'

/-- Existence of an optimal basic feasible solution `(z*, w*)` minimizing `w` subject to
`(\ref{basic})` over any linearly ordered field `K`, proved via Lemma 2(c) on
the slack-expanded equality system. -/
theorem exists_optimal_basicSystem {k K : Type*} [DecidableEq k] [Fintype k]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (C : Matrix k k K) (d : k → K) :
    ∃ (zStar : k → K) (wStar : K),
      IsIneqBasicFeasible (basicSystemMatrix C d) (basicSystemRhs d)
        (Sum.elim zStar (fun _ ↦ wStar)) ∧
      IsBasicSystemFeasible C d zStar wStar ∧
      ∀ (z : k → K) (w : K), IsBasicSystemFeasible C d z w → wStar ≤ w := by
  let M₀ := slackAugMatrix (basicSystemMatrix C d); let rhs := basicSystemRhs d
  let obj : (k ⊕ Unit) ⊕ (k ⊕ Unit) → K :=
    Sum.elim (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) (fun _ ↦ 0)
  have hfeas0 : ∃ u, LinearProgramming.IsPrimalFeasible M₀ rhs u := by
    let w₀ : K := ∑ i : k, max 0 (-d i)
    have hw₀_nonneg : 0 ≤ w₀ := Finset.sum_nonneg fun i _ ↦ le_max_left 0 (-d i)
    obtain ⟨p₀, hp₀⟩ := basicSystem_slack_feasible (C := C) (d := d) (z := 0) (w := w₀)
      ⟨fun i ↦ by
        have hle : -d i ≤ w₀ := (le_max_right 0 (-d i)).trans
          (Finset.single_le_sum (fun i' _ ↦ le_max_left 0 (-d i')) (Finset.mem_univ i))
        simp only [Matrix.mulVec_zero, Pi.zero_apply]; linarith,
       by simp only [dotProduct_zero]; linarith, fun _ ↦ le_rfl, hw₀_nonneg⟩
    exact ⟨_, hp₀⟩
  have hbdd : ∃ lb : K, ∀ u, LinearProgramming.IsPrimalFeasible M₀ rhs u → lb ≤ obj ⬝ᵥ u := by
    refine ⟨0, fun u hu ↦ ?_⟩
    have hu_eq : u = Sum.elim (Sum.elim (fun i ↦ u (.inl (.inl i))) (fun _ ↦ u (.inl (.inr ()))))
        (fun r ↦ u (.inr r)) := by ext x; rcases x with (i | ⟨⟩) | r <;> rfl
    rw [hu_eq, basicSystem_obj_apply]; exact hu.nonneg (.inl (.inr ()))
  obtain ⟨uStar, huStar_bf, -, huStar_least⟩ := caratheodory_adler_min_eq hfeas0 hbdd
  let zStar : k → K := fun i ↦ uStar (.inl (.inl i))
  let wStar : K := uStar (.inl (.inr ()))
  have huStar_eq : uStar = Sum.elim (Sum.elim zStar (fun _ ↦ wStar)) (fun r ↦ uStar (.inr r)) := by
    ext x; rcases x with (i | ⟨⟩) | r <;> rfl
  have hibf : IsIneqBasicFeasible (basicSystemMatrix C d) (basicSystemRhs d)
      (Sum.elim zStar (fun _ ↦ wStar)) := ⟨fun r ↦ uStar (.inr r), huStar_eq ▸ huStar_bf⟩
  refine ⟨zStar, wStar, hibf,
    (isPrimalFeasible_basicSystem_iff C d zStar wStar).mp hibf.isPrimalFeasible, fun z w hzw ↦ ?_⟩
  obtain ⟨p, hp⟩ := basicSystem_slack_feasible hzw
  have hle := huStar_least.2 ⟨_, hp, rfl⟩
  dsimp only at hle; rw [huStar_eq, basicSystem_obj_apply, basicSystem_obj_apply] at hle; exact hle

end SlackBasicSystem

/-! ### Theorem 8: Extended skew-symmetric game matrix `D_M` -/

section ExtendedSkewGame

/-- Extended skew-symmetric payoff matrix `D_M = [[C, -d], [dᵀ, 0], [1ᵀ, -M]]` on
`((k ⊕ Unit) ⊕ Unit) × (k ⊕ Unit)`. -/
@[expose] def extendedSkewGameMatrix {k R : Type*} [Ring R] (C : Matrix k k R) (d : k → R) (M : R) :
    Matrix ((k ⊕ Unit) ⊕ Unit) (k ⊕ Unit) R :=
  Matrix.of fun r col ↦ match r, col with
    | .inl (.inl i), .inl j => C i j
    | .inl (.inl i), .inr () => -d i
    | .inl (.inr ()), .inl j => d j
    | .inl (.inr ()), .inr () => 0
    | .inr (), .inl _ => 1
    | .inr (), .inr () => -M

/-- Definitional unfolding lemma for `extendedSkewGameMatrix`. -/
lemma extendedSkewGameMatrix_def {k R : Type*} [Ring R] (C : Matrix k k R) (d : k → R) (M : R) :
    extendedSkewGameMatrix C d M = Matrix.of fun r col ↦ match r, col with
      | .inl (.inl i), .inl j => C i j
      | .inl (.inl i), .inr () => -d i
      | .inl (.inr ()), .inl j => d j
      | .inl (.inr ()), .inr () => 0
      | .inr (), .inl _ => 1
      | .inr (), .inr () => -M := rfl

@[simp, grind =] lemma extendedSkewGameMatrix_inl_inl_inl {k R : Type*} [Ring R]
    (C : Matrix k k R) (d : k → R) (M : R) (i j : k) :
    extendedSkewGameMatrix C d M (.inl (.inl i)) (.inl j) = C i j := rfl

@[simp, grind =] lemma extendedSkewGameMatrix_inl_inl_inr {k R : Type*} [Ring R]
    (C : Matrix k k R) (d : k → R) (M : R) (i : k) :
    extendedSkewGameMatrix C d M (.inl (.inl i)) (.inr ()) = -d i := rfl

@[simp, grind =] lemma extendedSkewGameMatrix_inl_inr_inl {k R : Type*} [Ring R]
    (C : Matrix k k R) (d : k → R) (M : R) (j : k) :
    extendedSkewGameMatrix C d M (.inl (.inr ())) (.inl j) = d j := rfl

@[simp, grind =] lemma extendedSkewGameMatrix_inl_inr_inr {k R : Type*} [Ring R]
    (C : Matrix k k R) (d : k → R) (M : R) :
    extendedSkewGameMatrix C d M (.inl (.inr ())) (.inr ()) = 0 := rfl

@[simp, grind =] lemma extendedSkewGameMatrix_inr_inl {k R : Type*} [Ring R]
    (C : Matrix k k R) (d : k → R) (M : R) (j : k) :
    extendedSkewGameMatrix C d M (.inr ()) (.inl j) = 1 := rfl

@[simp, grind =] lemma extendedSkewGameMatrix_inr_inr {k R : Type*} [Ring R]
    (C : Matrix k k R) (d : k → R) (M : R) :
    extendedSkewGameMatrix C d M (.inr ()) (.inr ()) = -M := rfl

private def skewSubgameMatrix {k R : Type*} [Ring R] (C : Matrix k k R) (d : k → R) :
    Matrix (k ⊕ Unit) (k ⊕ Unit) R :=
  Matrix.of fun r col ↦ match r, col with
    | .inl i, .inl j => C i j
    | .inl i, .inr () => -d i
    | .inr (), .inl j => d j
    | .inr (), .inr () => 0

private lemma skewSubgameMatrix_transpose_eq_neg {k R : Type*} [Ring R]
    {C : Matrix k k R} (hC : Cᵀ = -C) (d : k → R) :
    (skewSubgameMatrix C d)ᵀ = -skewSubgameMatrix C d := by
  ext r col; rcases r with i | ⟨⟩ <;> rcases col with j | ⟨⟩
  · have h := congrFun (congrFun hC i) j; simpa [skewSubgameMatrix] using h
  · simp [skewSubgameMatrix]
  · simp [skewSubgameMatrix]
  · simp [skewSubgameMatrix]

/-- Row-vector multiplication identity `q ᵥ* C = -(C *ᵥ q)` for skew-symmetric `Cᵀ = -C`. -/
lemma skew_vecMul_eq_neg_mulVec {k R : Type*} [Fintype k] [CommRing R]
    {C : Matrix k k R} (hC : Cᵀ = -C) (q : k → R) : q ᵥ* C = -(C *ᵥ q) := by
  ext j
  simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.neg_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := congrFun (congrFun hC i) j
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at h; rw [h, neg_mul, neg_neg, mul_comm]

private lemma skew_dotProduct_mulVec_self_eq_zero {k R : Type*} [Fintype k] [CommRing R]
    [NoZeroDivisors R] [CharZero R] {C : Matrix k k R} (hC : Cᵀ = -C) (q : k → R) :
    q ⬝ᵥ (C *ᵥ q) = 0 := by
  have h1 : q ⬝ᵥ (C *ᵥ q) = (q ᵥ* C) ⬝ᵥ q := Matrix.dotProduct_mulVec q C q
  rw [skew_vecMul_eq_neg_mulVec hC q, neg_dotProduct, dotProduct_comm] at h1
  have h0 : (C *ᵥ q) ⬝ᵥ q = 0 := add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp h1)
  rwa [dotProduct_comm] at h0

/-- Top-block row action of `extendedSkewGameMatrix`. -/
lemma extendedSkewGameMatrix_mulVec_inl_inl {k : Type*} [Fintype k]
    (C : Matrix k k ℝ) (d : k → ℝ) (M : ℝ) (x : k ⊕ Unit → ℝ) (i : k) :
    (extendedSkewGameMatrix C d M *ᵥ x) (.inl (.inl i)) =
      (C *ᵥ fun j ↦ x (.inl j)) i - d i * x (.inr ()) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg]

/-- Middle-row action of `extendedSkewGameMatrix`. -/
lemma extendedSkewGameMatrix_mulVec_inl_inr {k : Type*} [Fintype k]
    (C : Matrix k k ℝ) (d : k → ℝ) (M : ℝ) (x : k ⊕ Unit → ℝ) :
    (extendedSkewGameMatrix C d M *ᵥ x) (.inl (.inr ())) = d ⬝ᵥ (fun j ↦ x (.inl j)) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- Bottom-row action of `extendedSkewGameMatrix`. -/
lemma extendedSkewGameMatrix_mulVec_inr {k : Type*} [Fintype k]
    (C : Matrix k k ℝ) (d : k → ℝ) (M : ℝ) (x : k ⊕ Unit → ℝ) :
    (extendedSkewGameMatrix C d M *ᵥ x) (.inr ()) = (∑ j : k, x (.inl j)) - M * x (.inr ()) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg]

/-- First-block column action of `extendedSkewGameMatrix`. -/
lemma extendedSkewGameMatrix_vecMul_inl {k : Type*} [Fintype k]
    (C : Matrix k k ℝ) (d : k → ℝ) (M : ℝ) (y : (k ⊕ Unit) ⊕ Unit → ℝ) (j : k) :
    (y ᵥ* extendedSkewGameMatrix C d M) (.inl j) =
      ((fun i ↦ y (.inl (.inl i))) ᵥ* C) j + y (.inl (.inr ())) * d j + y (.inr ()) := by
  simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, add_assoc]

/-- Final-column action of `extendedSkewGameMatrix`. -/
lemma extendedSkewGameMatrix_vecMul_inr {k : Type*} [Fintype k]
    (C : Matrix k k ℝ) (d : k → ℝ) (M : ℝ) (y : (k ⊕ Unit) ⊕ Unit → ℝ) :
    (y ᵥ* extendedSkewGameMatrix C d M) (.inr ()) =
      -(d ⬝ᵥ fun i ↦ y (.inl (.inl i))) - M * y (.inr ()) := by
  simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
    extendedSkewGameMatrix_inl_inl_inr, mul_neg, Finset.sum_neg_distrib]
  have h1 : extendedSkewGameMatrix C d M (.inl (.inr default)) (.inr ()) = 0 := rfl
  have h2 : extendedSkewGameMatrix C d M (.inr default) (.inr ()) = -M := rfl
  have hu : (default : Unit) = () := rfl
  have hcomm : ∑ i : k, y (.inl (.inl i)) * d i = ∑ i : k, d i * y (.inl (.inl i)) :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [h1, h2, hu]; linarith

/-- Sum-of-weights identity on `Convexity.StdSimplex ℝ (k ⊕ Unit)`. -/
lemma stdSimplex_sum_unit {k : Type*} [Fintype k] (x : Convexity.StdSimplex ℝ (k ⊕ Unit)) :
    (∑ i : k, x.weights (.inl i)) + x.weights (.inr ()) = 1 := by
  have htot := x.total_of_fintype; simp only [Fintype.sum_sum_type, Fintype.sum_unique] at htot
  exact htot

private noncomputable def mkSimplexSumUnit {k : Type*} [Fintype k] (z : k → ℝ) (t : ℝ)
    (hz : ∀ i, 0 ≤ z i) (ht : 0 ≤ t) (hsum : (∑ i : k, z i) + t = 1) :
    Convexity.StdSimplex ℝ (k ⊕ Unit) :=
  ⟨Finsupp.equivFunOnFinite.symm (Sum.elim z (fun _ ↦ t)),
    fun u ↦ by
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
      rcases u with i | ⟨⟩ <;> simp [hz, ht],
    by rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; simpa [Fintype.sum_sum_type] using hsum⟩

@[simp] private lemma mkSimplexSumUnit_weights_inl {k : Type*} [Fintype k] {z : k → ℝ} {t : ℝ}
    {hz : ∀ i, 0 ≤ z i} {ht : 0 ≤ t} {hsum : (∑ i : k, z i) + t = 1} (i : k) :
    (mkSimplexSumUnit z t hz ht hsum).weights (.inl i) = z i := rfl

@[simp] private lemma mkSimplexSumUnit_weights_inr {k : Type*} [Fintype k] {z : k → ℝ} {t : ℝ}
    {hz : ∀ i, 0 ≤ z i} {ht : 0 ≤ t} {hsum : (∑ i : k, z i) + t = 1} :
    (mkSimplexSumUnit z t hz ht hsum).weights (.inr ()) = t := rfl

private noncomputable def mkSimplexSumSumUnit {k : Type*} [Fintype k]
    (q : k → ℝ) (r s : ℝ) (hq : ∀ i, 0 ≤ q i) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hsum : (∑ i : k, q i) + r + s = 1) :
    Convexity.StdSimplex ℝ ((k ⊕ Unit) ⊕ Unit) :=
  ⟨Finsupp.equivFunOnFinite.symm (Sum.elim (Sum.elim q (fun _ ↦ r)) (fun _ ↦ s)),
    fun u ↦ by
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
      rcases u with (i | ⟨⟩) | ⟨⟩ <;> simp [hq, hr, hs],
    by rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; simpa [Fintype.sum_sum_type] using hsum⟩

@[simp] private lemma mkSimplexSumSumUnit_weights_inl_inl {k : Type*} [Fintype k]
    {q : k → ℝ} {r s : ℝ} {hq : ∀ i, 0 ≤ q i} {hr : 0 ≤ r} {hs : 0 ≤ s}
    {hsum : (∑ i : k, q i) + r + s = 1} (i : k) :
    (mkSimplexSumSumUnit q r s hq hr hs hsum).weights (.inl (.inl i)) = q i := rfl

@[simp] private lemma mkSimplexSumSumUnit_weights_inl_inr {k : Type*} [Fintype k]
    {q : k → ℝ} {r s : ℝ} {hq : ∀ i, 0 ≤ q i} {hr : 0 ≤ r} {hs : 0 ≤ s}
    {hsum : (∑ i : k, q i) + r + s = 1} :
    (mkSimplexSumSumUnit q r s hq hr hs hsum).weights (.inl (.inr ())) = r := rfl

@[simp] private lemma mkSimplexSumSumUnit_weights_inr {k : Type*} [Fintype k]
    {q : k → ℝ} {r s : ℝ} {hq : ∀ i, 0 ≤ q i} {hr : 0 ≤ r} {hs : 0 ≤ s}
    {hsum : (∑ i : k, q i) + r + s = 1} :
    (mkSimplexSumSumUnit q r s hq hr hs hsum).weights (.inr ()) = s := rfl

private lemma skewSubgame_contra_of_pos_bound {k : Type*} [Fintype k]
    (C : Matrix k k ℝ) (d : k → ℝ) (w₀ : Convexity.StdSimplex ℝ (k ⊕ Unit))
    (hw₀_nonpos : skewSubgameMatrix C d *ᵥ ⇑w₀.weights ≤ 0)
    (q' : k → ℝ) (r' α : ℝ) (hq' : ∀ i, 0 ≤ q' i) (hr' : 0 ≤ r')
    (hsum' : (∑ i : k, q' i) + r' = 1) (hα : 0 < α)
    (hcol1 : ∀ j : k, α ≤ (q' ᵥ* C) j + r' * d j) (hcol2 : α ≤ -(d ⬝ᵥ q')) : False := by
  let y' := mkSimplexSumUnit q' r' hq' hr' hsum'
  have hdot : 0 < ((⇑y'.weights) ᵥ* skewSubgameMatrix C d) ⬝ᵥ (⇑w₀.weights) := by
    calc 0 < α * 1 := by linarith
      _ = α * ∑ col, w₀.weights col := by rw [w₀.total_of_fintype]
      _ = ∑ col, α * w₀.weights col := Finset.mul_sum _ _ _
      _ ≤ ∑ col, ((⇑y'.weights) ᵥ* skewSubgameMatrix C d) col * w₀.weights col := by
          refine Finset.sum_le_sum fun col _ ↦ mul_le_mul_of_nonneg_right ?_ (w₀.weights_nonneg col)
          rcases col with j | ⟨⟩
          · have hj := hcol1 j
            dsimp only [y', skewSubgameMatrix] at hj ⊢
            simp only [mkSimplexSumUnit_weights_inl, Matrix.vecMul, dotProduct,
              Fintype.sum_sum_type, Matrix.of_apply, Fintype.sum_unique] at hj ⊢; exact hj
          · dsimp only [y', skewSubgameMatrix] at hcol2 ⊢
            simp only [mkSimplexSumUnit_weights_inl, Matrix.vecMul, dotProduct,
              Fintype.sum_sum_type, Matrix.of_apply, Fintype.sum_unique, mul_zero,
              add_zero] at hcol2 ⊢
            have hcomm : ∑ i : k, q' i * -d i = -(∑ i : k, d i * q' i) := by
              simp [mul_comm, Finset.sum_neg_distrib]
            rw [hcomm]; exact hcol2
  rw [← Matrix.dotProduct_mulVec] at hdot
  have hdot_nonpos : (⇑y'.weights) ⬝ᵥ (skewSubgameMatrix C d *ᵥ ⇑w₀.weights) ≤ 0 :=
    Finset.sum_nonpos fun col _ ↦
      mul_nonpos_of_nonneg_of_nonpos (y'.weights_nonneg col) (hw₀_nonpos col)
  linarith

/-- **Theorem 8**: properties of the extended skew-symmetric game `D_M`
(`extendedSkewGameMatrix C d M`) for `Cᵀ = -C`, an optimal basic feasible solution `(z*, w*)` to
`(\ref{basic})`, and `M ≥ 1ᵀ z* + 1`, proved directly without strong LP duality. -/
theorem extended_skew_game_theorem {k : Type*} [Fintype k]
    {C : Matrix k k ℝ} (hC : Cᵀ = -C) (d : k → ℝ)
    {zStar : k → ℝ} {wStar M : ℝ}
    (hStar_feas : IsBasicSystemFeasible C d zStar wStar)
    (hStar_min : ∀ (z : k → ℝ) (w : ℝ), IsBasicSystemFeasible C d z w → wStar ≤ w)
    (hM : (∑ i : k, zStar i) + 1 ≤ M) :
    ∃ v : ℝ, IsGameValue (extendedSkewGameMatrix C d M) v ∧ 0 ≤ v ∧
      ((v = 0 ↔ wStar = 0) ∧
        (wStar = 0 →
          let t : ℝ := ((∑ i : k, zStar i) + 1)⁻¹
          let z : k → ℝ := t • zStar
          ∃ (x₀ : Convexity.StdSimplex ℝ (k ⊕ Unit))
            (y₀ : Convexity.StdSimplex ℝ ((k ⊕ Unit) ⊕ Unit)),
            (∀ i, x₀.weights (.inl i) = z i) ∧
            x₀.weights (.inr ()) = t ∧
            (∀ i, y₀.weights (.inl (.inl i)) = z i) ∧
            y₀.weights (.inl (.inr ())) = t ∧
            y₀.weights (.inr ()) = 0 ∧
            IsMinMaxStrategy (extendedSkewGameMatrix C d M) x₀ 0 ∧
            IsMaxMinStrategy (extendedSkewGameMatrix C d M) y₀ 0)) ∧
      (0 < v →
        v < 1 ∧ wStar = (M + 1) / (v⁻¹ - 1) ∧
        ∀ y : Convexity.StdSimplex ℝ ((k ⊕ Unit) ⊕ Unit),
          IsMaxMinStrategy (extendedSkewGameMatrix C d M) y v →
          let q : k → ℝ := fun i ↦ y.weights (.inl (.inl i))
          let r : ℝ := y.weights (.inl (.inr ()))
          let s : ℝ := y.weights (.inr ())
          r = 0 ∧ s = v ∧ (∀ i, (C *ᵥ q) i ≤ 0) ∧ d ⬝ᵥ q < 0 ∧
            ¬ ∃ z : k → ℝ, (∀ i, 0 ≤ z i) ∧ ∀ i, (C *ᵥ z) i ≤ d i) := by
  let D_M := extendedSkewGameMatrix C d M; let D := skewSubgameMatrix C d
  have hM1 : 1 ≤ M := by
    have : 0 ≤ ∑ i : k, zStar i := Finset.sum_nonneg fun i _ ↦ hStar_feas.2.2.1 i; linarith
  have hMp1_pos : 0 < M + 1 := by linarith
  obtain ⟨v, hv_val, _⟩ := minimax_theorem D_M
  obtain ⟨w₀, _, hw₀_nonpos⟩ :=
    exists_saddleStrategy_zero_of_transpose_eq_neg (skewSubgameMatrix_transpose_eq_neg hC d)
  have hv_nonneg : 0 ≤ v := by
    obtain ⟨_, ⟨y, hy⟩⟩ := isGameValue_iff.mp hv_val
    let y₀ := mkSimplexSumSumUnit (fun i ↦ w₀.weights (.inl i)) (w₀.weights (.inr ())) 0
      (fun i ↦ w₀.weights_nonneg (.inl i)) (w₀.weights_nonneg (.inr ())) le_rfl
      (by have := stdSimplex_sum_unit w₀; linarith)
    refine (isMaxMinStrategy_iff.mp hy).2 y₀ 0 fun col ↦ ?_
    have hcol_D : (D *ᵥ ⇑w₀.weights) col ≤ 0 := hw₀_nonpos col
    rcases col with j | ⟨⟩
    · rw [extendedSkewGameMatrix_vecMul_inl]
      have hC_row := congrFun (skew_vecMul_eq_neg_mulVec hC fun i ↦ w₀.weights (.inl i)) j
      have hd_row : (D *ᵥ ⇑w₀.weights) (.inl j) =
          (C *ᵥ fun i ↦ w₀.weights (.inl i)) j - d j * w₀.weights (.inr ()) := by
        simp [D, skewSubgameMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg]
      simp only [y₀, mkSimplexSumSumUnit_weights_inl_inl, mkSimplexSumSumUnit_weights_inl_inr,
        mkSimplexSumSumUnit_weights_inr, Pi.neg_apply] at hC_row ⊢; linarith
    · rw [extendedSkewGameMatrix_vecMul_inr]
      have hd_row : (D *ᵥ ⇑w₀.weights) (.inr ()) = d ⬝ᵥ fun i ↦ w₀.weights (.inl i) := by
        simp [D, skewSubgameMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      simp only [y₀, mkSimplexSumSumUnit_weights_inl_inl, mkSimplexSumSumUnit_weights_inr]; linarith
  have h_part_a_if : wStar = 0 →
      let t : ℝ := ((∑ i : k, zStar i) + 1)⁻¹
      let z : k → ℝ := t • zStar
      ∃ (x₀ : Convexity.StdSimplex ℝ (k ⊕ Unit))
        (y₀ : Convexity.StdSimplex ℝ ((k ⊕ Unit) ⊕ Unit)),
        (∀ i, x₀.weights (.inl i) = z i) ∧ x₀.weights (.inr ()) = t ∧
        (∀ i, y₀.weights (.inl (.inl i)) = z i) ∧ y₀.weights (.inl (.inr ())) = t ∧
        y₀.weights (.inr ()) = 0 ∧
        IsMinMaxStrategy D_M x₀ 0 ∧ IsMaxMinStrategy D_M y₀ 0 := by
    intro hw0; dsimp only
    set S : ℝ := (∑ i : k, zStar i) + 1
    have hS_pos : 0 < S := by
      have : 0 ≤ ∑ i : k, zStar i := Finset.sum_nonneg fun i _ ↦ hStar_feas.2.2.1 i; linarith
    set t : ℝ := S⁻¹; have ht_pos : 0 < t := inv_pos.mpr hS_pos; set z : k → ℝ := t • zStar
    have hz_nonneg : ∀ i, 0 ≤ z i := fun i ↦ mul_nonneg ht_pos.le (hStar_feas.2.2.1 i)
    have hsum_zt : (∑ i : k, z i) + t = 1 := by
      calc (∑ i : k, t * zStar i) + t = t * ((∑ i : k, zStar i) + 1) := by
            rw [← Finset.mul_sum]; ring
        _ = 1 := inv_mul_cancel₀ hS_pos.ne'
    let x₀ := mkSimplexSumUnit z t hz_nonneg ht_pos.le hsum_zt
    let y₀ := mkSimplexSumSumUnit z t 0 hz_nonneg ht_pos.le le_rfl (by linarith)
    have hx₀_row : ∀ row, (D_M *ᵥ ⇑x₀.weights) row ≤ 0 := fun row ↦ by
      rcases row with (i | ⟨⟩) | ⟨⟩
      · rw [extendedSkewGameMatrix_mulVec_inl_inl]
        have hi : (C *ᵥ z) i = t * (C *ᵥ zStar) i := by simp [z, Matrix.mulVec_smul]
        change (C *ᵥ z) i - d i * t ≤ 0
        rw [hi]; have : (C *ᵥ zStar) i ≤ d i := by linarith [hStar_feas.1 i, hw0]
        nlinarith
      · rw [extendedSkewGameMatrix_mulVec_inl_inr]
        have hd : d ⬝ᵥ z = t * (d ⬝ᵥ zStar) := by simp [z, dotProduct_smul]
        change d ⬝ᵥ z ≤ 0
        rw [hd]; have : d ⬝ᵥ zStar ≤ 0 := by linarith [hStar_feas.2.1, hw0]
        nlinarith
      · rw [extendedSkewGameMatrix_mulVec_inr]
        change (∑ j : k, z j) - M * t ≤ 0
        have hsumz : ∑ j : k, z j = t * ∑ j : k, zStar j := by simp [z, ← Finset.mul_sum]
        rw [hsumz]; nlinarith [hM]
    have hy₀_col : ∀ col, 0 ≤ ((⇑y₀.weights) ᵥ* D_M) col := fun col ↦ by
      rcases col with j | ⟨⟩
      · rw [extendedSkewGameMatrix_vecMul_inl]
        change 0 ≤ (z ᵥ* C) j + t * d j + 0
        have hC_row := congrFun (skew_vecMul_eq_neg_mulVec hC z) j
        have hrow := hx₀_row (.inl (.inl j)); rw [extendedSkewGameMatrix_mulVec_inl_inl] at hrow
        change (C *ᵥ z) j - d j * t ≤ 0 at hrow
        simp only [Pi.neg_apply] at hC_row; linarith
      · rw [extendedSkewGameMatrix_vecMul_inr]
        change 0 ≤ -(d ⬝ᵥ z) - M * 0
        have hrow := hx₀_row (.inl (.inr ())); rw [extendedSkewGameMatrix_mulVec_inl_inr] at hrow
        change d ⬝ᵥ z ≤ 0 at hrow; linarith
    have hsad : IsSaddleStrategy D_M y₀ x₀ 0 := isSaddleStrategy_iff.mpr
      ⟨fun y' ↦ by
        rw [expectedPayoff_eq_dotProduct_mulVec]
        exact (Finset.sum_le_sum fun r _ ↦
          mul_le_mul_of_nonneg_left (hx₀_row r) (y'.weights_nonneg r)).trans_eq (by simp),
       fun x' ↦ by
        rw [expectedPayoff_eq_vecMul_dotProduct]
        exact (by simp : (0 : ℝ) = ∑ col, 0 * x'.weights col).trans_le
          (Finset.sum_le_sum fun col _ ↦
            mul_le_mul_of_nonneg_right (hy₀_col col) (x'.weights_nonneg col))⟩
    obtain ⟨hmm, hmx⟩ := isSaddleStrategy_iff_isMinMax_and_isMaxMin.mp hsad
    exact ⟨x₀, y₀, fun _ ↦ rfl, rfl, fun _ ↦ rfl, rfl, rfl, hmm, hmx⟩
  have hv_iff_w : v = 0 ↔ wStar = 0 := by
    refine ⟨fun hv0 ↦ ?_, fun hw0 ↦ ?_⟩
    · rw [hv0] at hv_val
      obtain ⟨⟨x, hx⟩, -⟩ := isGameValue_iff.mp hv_val
      have hx1 := (isMinMaxStrategy_iff.mp hx).1
      let z' : k → ℝ := fun i ↦ x.weights (.inl i); let t : ℝ := x.weights (.inr ())
      have hsum_xt : (∑ i : k, z' i) + t = 1 := stdSimplex_sum_unit x
      have hlast := hx1 (.inr ()); rw [extendedSkewGameMatrix_mulVec_inr] at hlast
      have ht_pos : 0 < t := by
        by_contra hle; push Not at hle
        have : (M + 1) * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hMp1_pos.le hle; linarith
      have hfeas_scaled : IsBasicSystemFeasible C d (t⁻¹ • z') 0 := by
        refine ⟨fun i ↦ ?_, ?_, fun i ↦ mul_nonneg (inv_nonneg.mpr ht_pos.le)
          (x.weights_nonneg (.inl i)), le_rfl⟩
        · have hi := hx1 (.inl (.inl i)); rw [extendedSkewGameMatrix_mulVec_inl_inl] at hi
          have hC_smul : (C *ᵥ (t⁻¹ • z')) i = t⁻¹ * (C *ᵥ z') i := by simp [Matrix.mulVec_smul]
          rw [hC_smul, sub_zero]
          calc t⁻¹ * (C *ᵥ z') i ≤ t⁻¹ * (d i * t) :=
                mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr ht_pos.le)
            _ = d i := by field_simp [ht_pos.ne']
        · have hd := hx1 (.inl (.inr ())); rw [extendedSkewGameMatrix_mulVec_inl_inr] at hd
          have hd_smul : d ⬝ᵥ (t⁻¹ • z') = t⁻¹ * (d ⬝ᵥ z') := by simp [dotProduct_smul]
          rw [hd_smul, sub_zero]; exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht_pos.le) hd
      exact le_antisymm (hStar_min (t⁻¹ • z') 0 hfeas_scaled) hStar_feas.2.2.2
    · obtain ⟨x₀, y₀, _, _, _, _, _, hmm, hmx⟩ := h_part_a_if hw0
      exact hv_val.unique (isGameValue_iff.mpr ⟨⟨x₀, hmm⟩, ⟨y₀, hmx⟩⟩)
  refine ⟨v, hv_val, hv_nonneg, ⟨hv_iff_w, h_part_a_if⟩, fun hv_pos ↦ ?_⟩
  obtain ⟨⟨x, hx⟩, -⟩ := isGameValue_iff.mp hv_val
  have hx1 := (isMinMaxStrategy_iff.mp hx).1
  let z : k → ℝ := fun i ↦ x.weights (.inl i); let t : ℝ := x.weights (.inr ())
  have hsum_zt : (∑ i : k, z i) + t = 1 := stdSimplex_sum_unit x
  have h_analyze_maxmin : ∀ y : Convexity.StdSimplex ℝ ((k ⊕ Unit) ⊕ Unit),
      IsMaxMinStrategy D_M y v →
      let q : k → ℝ := fun i ↦ y.weights (.inl (.inl i))
      let r : ℝ := y.weights (.inl (.inr ()))
      let s : ℝ := y.weights (.inr ())
      s < 1 ∧ v ≤ s ∧ s = v ∧ wStar = (M + 1) / (v⁻¹ - 1) ∧ r = 0 ∧
        (∀ i, (C *ᵥ q) i ≤ 0) ∧ d ⬝ᵥ q < 0 := by
    intro y hy; dsimp only
    have hy1 := (isMaxMinStrategy_iff.mp hy).1
    set q : k → ℝ := fun i ↦ y.weights (.inl (.inl i))
    set r : ℝ := y.weights (.inl (.inr ()))
    set s : ℝ := y.weights (.inr ())
    have hq_nonneg : ∀ i, 0 ≤ q i := fun i ↦ y.weights_nonneg (.inl (.inl i))
    have hr_nonneg : 0 ≤ r := y.weights_nonneg (.inl (.inr ()))
    have hs_nonneg : 0 ≤ s := y.weights_nonneg (.inr ())
    have hsum_qrs : (∑ i : k, q i) + r + s = 1 := by
      have htot := y.total_of_fintype
      simp only [Fintype.sum_sum_type, Fintype.sum_unique] at htot; exact htot
    have hy_inl : ∀ j : k, v ≤ (q ᵥ* C) j + r * d j + s := fun j ↦ by
      have h1 := hy1 (.inl j); rw [extendedSkewGameMatrix_vecMul_inl] at h1; exact h1
    have hy_inr : v ≤ -(d ⬝ᵥ q) - M * s := by
      have h1 := hy1 (.inr ()); rw [extendedSkewGameMatrix_vecMul_inr] at h1; exact h1
    have hs_pos : 0 < s := lt_of_le_of_ne hs_nonneg fun hs0 ↦
      skewSubgame_contra_of_pos_bound C d w₀ hw₀_nonpos q r v hq_nonneg hr_nonneg
        (by rw [← hs0, add_zero] at hsum_qrs; exact hsum_qrs) hv_pos
        (fun j ↦ by linarith [hy_inl j]) (by rw [← hs0, mul_zero, sub_zero] at hy_inr; linarith)
    have hs_lt_one : s < 1 := by
      have hq_sum0 : 0 ≤ ∑ i : k, q i := Finset.sum_nonneg fun i _ ↦ hq_nonneg i
      refine lt_of_le_of_ne (by linarith) fun hs1 ↦ ?_
      have hq0 : ∀ i, q i = 0 := fun i ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ hq_nonneg i').mp (by linarith) i
          (Finset.mem_univ i)
      have hd0 : d ⬝ᵥ q = 0 := by simp [dotProduct, hq0]
      rw [hd0, hs1, neg_zero, zero_sub, mul_one] at hy_inr; linarith
    have hv_eq_t : v = 1 - (M + 1) * t := by
      have hsum_le : ∑ row, y.weights row * (v - (D_M *ᵥ ⇑x.weights) row) ≤ 0 := by
        calc ∑ row, y.weights row * (v - (D_M *ᵥ ⇑x.weights) row)
            = (∑ row, y.weights row) * v - (⇑y.weights) ⬝ᵥ (D_M *ᵥ ⇑x.weights) := by
                simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, dotProduct]
          _ = v - ((⇑y.weights) ᵥ* D_M) ⬝ᵥ (⇑x.weights) := by
                rw [y.total_of_fintype, one_mul, Matrix.dotProduct_mulVec]
          _ ≤ v - ∑ col, v * x.weights col := by
                have hle : ∑ col, v * x.weights col ≤ ((⇑y.weights) ᵥ* D_M) ⬝ᵥ (⇑x.weights) :=
                  Finset.sum_le_sum fun col _ ↦
                    mul_le_mul_of_nonneg_right (hy1 col) (x.weights_nonneg col)
                linarith
          _ = 0 := by rw [← Finset.mul_sum, x.total_of_fintype, mul_one, sub_self]
      have hsum_eq : ∑ row, y.weights row * (v - (D_M *ᵥ ⇑x.weights) row) = 0 :=
        le_antisymm hsum_le (Finset.sum_nonneg fun row _ ↦
          mul_nonneg (y.weights_nonneg row) (sub_nonneg.mpr (hx1 row)))
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun row _ ↦
        mul_nonneg (y.weights_nonneg row) (sub_nonneg.mpr (hx1 row))).mp hsum_eq
        (Sum.inr ()) (Finset.mem_univ (Sum.inr ()))
      have hlast : (D_M *ᵥ ⇑x.weights) (.inr ()) = v := by
        rcases mul_eq_zero.mp hterm0 with hs0 | hd0
        · exact absurd hs0 hs_pos.ne'
        · linarith
      rw [extendedSkewGameMatrix_mulVec_inr] at hlast; linarith
    have hv_le_s : v ≤ s := by
      by_contra hlt; push Not at hlt
      have h1s_pos : 0 < 1 - s := sub_pos.mpr hs_lt_one
      exact skewSubgame_contra_of_pos_bound C d w₀ hw₀_nonpos ((1 - s)⁻¹ • q) ((1 - s)⁻¹ * r)
        ((v - s) / (1 - s)) (fun i ↦ mul_nonneg (inv_nonneg.mpr h1s_pos.le) (hq_nonneg i))
        (mul_nonneg (inv_nonneg.mpr h1s_pos.le) hr_nonneg)
        (by calc (∑ i : k, (1 - s)⁻¹ * q i) + (1 - s)⁻¹ * r
              = (1 - s)⁻¹ * ((∑ i : k, q i) + r) := by rw [← Finset.mul_sum]; ring
            _ = 1 := by rw [show (∑ i : k, q i) + r = 1 - s by linarith,
              inv_mul_cancel₀ h1s_pos.ne'])
        (div_pos (sub_pos.mpr hlt) h1s_pos)
        (fun j ↦ by
          have hsc : (((1 - s)⁻¹ • q) ᵥ* C) j = (1 - s)⁻¹ * (q ᵥ* C) j := by
            simp [Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc]
          rw [hsc, div_eq_inv_mul]
          have : (1 - s)⁻¹ * (v - s) ≤ (1 - s)⁻¹ * ((q ᵥ* C) j + r * d j) :=
            mul_le_mul_of_nonneg_left (by linarith [hy_inl j]) (inv_nonneg.mpr h1s_pos.le)
          linarith)
        (by
          have hsc : d ⬝ᵥ ((1 - s)⁻¹ • q) = (1 - s)⁻¹ * (d ⬝ᵥ q) := by simp [dotProduct_smul]
          rw [hsc, div_eq_inv_mul, ← mul_neg]
          have hMs : 0 < (M + 1) * s := mul_pos hMp1_pos hs_pos
          exact mul_le_mul_of_nonneg_left (by linarith [hy_inr]) (inv_nonneg.mpr h1s_pos.le))
    have hv_lt_one : v < 1 := lt_of_le_of_lt hv_le_s hs_lt_one
    have h1v_pos : 0 < 1 - v := sub_pos.mpr hv_lt_one
    have ht_eq : t = (1 - v) / (M + 1) := (eq_div_iff hMp1_pos.ne').mpr (by linarith)
    have ht_pos : 0 < t := by rw [ht_eq]; exact div_pos h1v_pos hMp1_pos
    have hwStar_le : wStar ≤ v / t := by
      refine hStar_min (t⁻¹ • z) (v / t) ⟨fun i ↦ ?_, ?_,
        fun i ↦ mul_nonneg (inv_nonneg.mpr ht_pos.le) (x.weights_nonneg (.inl i)),
        div_nonneg hv_pos.le ht_pos.le⟩
      · have hi := hx1 (.inl (.inl i)); rw [extendedSkewGameMatrix_mulVec_inl_inl] at hi
        have hC_smul : (C *ᵥ (t⁻¹ • z)) i = t⁻¹ * (C *ᵥ z) i := by simp [Matrix.mulVec_smul]
        rw [hC_smul, div_eq_inv_mul]
        have hmul := mul_le_mul_of_nonneg_left (by linarith : (C *ᵥ z) i - v ≤ d i * t)
          (inv_nonneg.mpr ht_pos.le)
        calc t⁻¹ * (C *ᵥ z) i - t⁻¹ * v ≤ t⁻¹ * (d i * t) := by linarith
          _ = d i := by field_simp [ht_pos.ne']
      · have hd := hx1 (.inl (.inr ())); rw [extendedSkewGameMatrix_mulVec_inl_inr] at hd
        have hd_smul : d ⬝ᵥ (t⁻¹ • z) = t⁻¹ * (d ⬝ᵥ z) := by simp [dotProduct_smul]
        rw [hd_smul, div_eq_inv_mul]
        have hmul := mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr ht_pos.le); linarith
    have hweak_nonneg : 0 ≤ v * (M + 1) - (1 - v) * wStar := by
      rw [ht_eq, div_div_eq_mul_div] at hwStar_le
      have hmul := (le_div_iff₀ h1v_pos).mp hwStar_le; linarith
    set u : ℝ := s - v
    have hu_nonneg : 0 ≤ u := sub_nonneg.mpr hv_le_s
    have hDbar1 : ∀ j : k, 0 ≤ (q ᵥ* C) j + r * d j + u := fun j ↦ by linarith [hy_inl j]
    have hDbar2 : v * (M + 1) ≤ -(d ⬝ᵥ q) - M * u := by linarith [hy_inr]
    have hDbar3 : (∑ i : k, q i) + r + u = 1 - v := by linarith
    let expr : ℝ :=
      q ⬝ᵥ (fun i ↦ (C *ᵥ zStar) i - d i - wStar) +
        r * (d ⬝ᵥ zStar - wStar) + u * ((∑ i : k, zStar i) - M - wStar)
    have hexpr_le : expr ≤ -u := by
      have h1 : q ⬝ᵥ (fun i ↦ (C *ᵥ zStar) i - d i - wStar) ≤ 0 :=
        Finset.sum_nonpos fun i _ ↦
          mul_nonpos_of_nonneg_of_nonpos (hq_nonneg i) (by linarith [hStar_feas.1 i] :
            (C *ᵥ zStar) i - d i - wStar ≤ 0)
      have h2 := mul_nonpos_of_nonneg_of_nonpos hr_nonneg hStar_feas.2.1
      have h3 : u * ((∑ i : k, zStar i) - M - wStar) ≤ u * (-1) :=
        mul_le_mul_of_nonneg_left (by linarith [hM, hStar_feas.2.2.2]) hu_nonneg
      linarith
    have hexpr_ge : v * (M + 1) - (1 - v) * wStar ≤ expr := by
      have hqC : q ⬝ᵥ (C *ᵥ zStar) = (q ᵥ* C) ⬝ᵥ zStar := Matrix.dotProduct_mulVec q C zStar
      have hcomm : ∑ i : k, d i * q i = ∑ i : k, q i * d i :=
        Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      have hexpr_id : expr =
          (fun j ↦ (q ᵥ* C) j + r * d j + u) ⬝ᵥ zStar +
            (-(d ⬝ᵥ q) - M * u) - ((∑ i : k, q i) + r + u) * wStar := by
        simp only [expr, dotProduct, mul_sub, add_mul, mul_assoc, Finset.sum_sub_distrib,
          Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul] at hqC ⊢
        rw [hqC, hcomm]; ring
      have hterm1 : 0 ≤ (fun j ↦ (q ᵥ* C) j + r * d j + u) ⬝ᵥ zStar :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (hDbar1 j) (hStar_feas.2.2.1 j)
      rw [hexpr_id, hDbar3]; linarith
    have hu0 : u = 0 := by linarith
    have hweak_eq0 : v * (M + 1) - (1 - v) * wStar = 0 := by linarith
    have hwStar_eq : wStar = (M + 1) / (v⁻¹ - 1) := by
      have hinv_ne : v⁻¹ - 1 ≠ 0 := fun h ↦ by
        have : v = 1 := inv_eq_one.mp (sub_eq_zero.mp h); linarith
      field_simp [hv_pos.ne', h1v_pos.ne', hinv_ne]; linarith
    have hqC_nonneg : ∀ j : k, 0 ≤ (q ᵥ* C) j + r * d j := fun j ↦ by linarith [hDbar1 j, hu0]
    have hdq_neg : d ⬝ᵥ q < 0 := by
      rw [hu0, mul_zero, sub_zero] at hDbar2
      have : 0 < v * (M + 1) := mul_pos hv_pos hMp1_pos; linarith
    have hr0 : r = 0 := by
      refine le_antisymm ?_ hr_nonneg
      by_contra hgt; push Not at hgt
      have hdot_ge : 0 ≤ ((q ᵥ* C) + r • d) ⬝ᵥ q :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (hqC_nonneg j) (hq_nonneg j)
      have hdot_expand : ((q ᵥ* C) + r • d) ⬝ᵥ q = q ⬝ᵥ (C *ᵥ q) + r * (d ⬝ᵥ q) := by
        rw [add_dotProduct, smul_dotProduct, smul_eq_mul, Matrix.dotProduct_mulVec]
      rw [hdot_expand, skew_dotProduct_mulVec_self_eq_zero hC q, zero_add] at hdot_ge
      have : r * (d ⬝ᵥ q) < 0 := mul_neg_of_pos_of_neg hgt hdq_neg; linarith
    have hCq_nonpos : ∀ i : k, (C *ᵥ q) i ≤ 0 := fun i ↦ by
      have hi := hqC_nonneg i; rw [hr0, zero_mul, add_zero] at hi
      have hCi := congrFun (skew_vecMul_eq_neg_mulVec hC q) i
      simp only [Pi.neg_apply] at hCi; linarith
    exact ⟨hs_lt_one, hv_le_s, by linarith, hwStar_eq, hr0, hCq_nonpos, hdq_neg⟩
  obtain ⟨_, ⟨y_ex, hy_ex⟩⟩ := isGameValue_iff.mp hv_val
  obtain ⟨hs_lt, hv_le, _, hwStar_eq, _, _, _⟩ := h_analyze_maxmin y_ex hy_ex
  refine ⟨lt_of_le_of_lt hv_le hs_lt, hwStar_eq, fun y hy ↦ ?_⟩
  obtain ⟨_, _, hs_eq_v, _, hr0, hCq_nonpos, hdq_neg⟩ := h_analyze_maxmin y hy
  refine ⟨hr0, hs_eq_v, hCq_nonpos, hdq_neg, fun ⟨z', hz'0, hCz'⟩ ↦ ?_⟩
  have h1 : 0 ≤ -(z' ⬝ᵥ (C *ᵥ fun i ↦ y.weights (.inl (.inl i)))) :=
    neg_nonneg.mpr (Finset.sum_nonpos fun i _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hz'0 i) (hCq_nonpos i))
  have h2 : -(z' ⬝ᵥ (C *ᵥ fun i ↦ y.weights (.inl (.inl i)))) =
      (C *ᵥ z') ⬝ᵥ (fun i ↦ y.weights (.inl (.inl i))) := by
    rw [Matrix.dotProduct_mulVec, skew_vecMul_eq_neg_mulVec hC z', neg_dotProduct, neg_neg]
  have h3 : (C *ᵥ z') ⬝ᵥ (fun i ↦ y.weights (.inl (.inl i))) ≤
      d ⬝ᵥ (fun i ↦ y.weights (.inl (.inl i))) :=
    Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (hCz' i) (y.weights_nonneg (.inl (.inl i)))
  linarith

end ExtendedSkewGame

end Papers.arxiv_2205_11196
