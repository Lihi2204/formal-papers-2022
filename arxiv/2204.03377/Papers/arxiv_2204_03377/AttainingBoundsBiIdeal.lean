module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Craig Miller,
   "The $\mathcal{R}$-height of semigroups and their bi-ideals", arXiv:2204.03377 (v2),
   https://arxiv.org/abs/2204.03377v2. Original paper copyright (c) 2022 Craig Miller, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import PaperLib.GroupTheory.Semigroup.BrandtExtension
public import Papers.arxiv_2204_03377.Preliminaries
public import Papers.arxiv_2204_03377.Bounds
public import Mathlib.Data.Fintype.Card

/-!
# Attaining the Bounds on $\mathcal{R}$-Height (Section 4, Part 1)

This module formalizes the first part of Section 4 (`sec:attainbounds`) of Craig Miller,
*"The $\mathcal{R}$-height of semigroups and their bi-ideals"* (`arXiv:2204.03377v2`, lines
409–594), addressing the attainability of the Section 3 bounds on $\HR$:

1. **Open Problem (1)**: `BiIdealUpperBoundAttainableProblem` asking whether for every $n \ge 1$
   there exists a semigroup $S$ with a bi-ideal $B$ satisfying $\HR(S) = n$ and $\HR(B) = 3n - 1$.
2. **Question (6)**: `rHeight_twoSidedIdeal_top` ($\HR(S) = \HR(A)$ for $A = S$) and
   `exists_twoSidedIdeal_rHeight_eq` via `EndRight (Fin n)`.
3. **Question (2) and Theorem `\label{thm:bi-ideal}`**: the $n = 1$ trivial-semigroup case
   (`question2_case_one`), the finite semigroup `BiIdealSemigroup n` ($n \ge 2$) of order
   $12(n - 1) + 1$ with completely simple kernel $\{0\}$ and bi-ideal `biIdealWitness n` realizing
   $\HR(S) = n$ and $\HR(B) = 3n - 2$ (`thm_bi_ideal`), the posets of $\mathcal{R}_S$-classes
   (`fig:bi-ideal`) and $\mathcal{R}_B$-classes for $n = 2$ (`fig:bi-ideal,n=2`), and the
   $10$-element Brandt subsemigroup $\langle y, z, t \rangle \simeq^* \mathcal{B}^0(1, 3)$.
4. **Theorem `\label{thm:Brandt}` and Question (3)**: `thm_brandt` for Brandt extensions
   $\mathcal{B}^0(S, I)$ and `exists_finite_rightIdeal_rHeight_eq_two_mul_sub_one` constructing
   finite semigroups with principal right ideals satisfying $\HR(S) = n$ and $\HR(A) = 2n - 1$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_03377

open Semigroup

/-! ### 1. Open Problem (1) and Question (6) -/

section OpenProblemAndQuestion6

/-- **Open Problem (1) (`main.tex:424-426`)**: For each $n \ge 1$, does there exist a semigroup $S$
with a bi-ideal $B$ such that $\HR(S) = n$ and $\HR(B) = 3n - 1$? -/
@[expose] def BiIdealUpperBoundAttainableProblem : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ∃ (S : Type) (_ : Semigroup S) (B : BiIdeal S),
      rHeight S = n ∧ rHeight B = 3 * n - 1

lemma biIdealUpperBoundAttainableProblem_def :
    BiIdealUpperBoundAttainableProblem = (∀ n : ℕ, 1 ≤ n →
      ∃ (S : Type) (_ : Semigroup S) (B : BiIdeal S), rHeight S = n ∧ rHeight B = 3 * n - 1) := rfl

/-- Every semigroup $S$ satisfies $\HR(A) = \HR(S)$ for its full two-sided ideal $A = S$. -/
theorem rHeight_twoSidedIdeal_top (S : Type*) [Semigroup S] :
    rHeight (TwoSidedIdeal.top S) = rHeight S := by
  let e : TwoSidedIdeal.top S ≃* S :=
    { toFun := Subtype.val, invFun := fun s ↦ ⟨s, TwoSidedIdeal.mem_top s⟩,
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
  exact e.rHeight_eq

/-- **Question (6) (`main.tex:428`)**: For every $n \ge 1$, there exists a semigroup $S$ with a
two-sided ideal $A$ such that $\HR(S) = n$ and $\HR(A) = n$. -/
theorem exists_twoSidedIdeal_rHeight_eq {n : ℕ} (hn : 1 ≤ n) :
    ∃ (S : Type) (_ : Semigroup S) (A : TwoSidedIdeal S), rHeight S = n ∧ rHeight A = n := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hS : rHeight (EndRight (Fin n)) = n := by
    simpa only [Fintype.card_fin] using endOp_rHeight_eq_card (Fin n)
  exact ⟨EndRight (Fin n), inferInstance, TwoSidedIdeal.top (EndRight (Fin n)),
    hS, (rHeight_twoSidedIdeal_top (EndRight (Fin n))).trans hS⟩

end OpenProblemAndQuestion6

/-! ### 2. Question (2) Base Case ($n = 1$) and Presentation for $n \ge 2$ -/

section Question2Presentation

/-- **Question (2), case $n = 1$ (`main.tex:429`)**: Taking $S$ to be the trivial semigroup
`Unit` and $B = S$ gives a completely simple kernel $K = S$ with $\HR(S) = 1$ and
$\HR(B) = 1 = 3(1) - 2$. -/
theorem question2_case_one :
    ∃ (S : Type) (_ : Semigroup S) (K : TwoSidedIdeal S) (B : BiIdeal S),
      IsKernel S K ∧ IsCompletelySimple K ∧ rHeight S = 1 ∧ rHeight B = 3 * (1 : ℕ∞) - 2 := by
  let K := TwoSidedIdeal.top Unit; let B := K.toBiIdeal
  have hCS : IsCompletelySimple K :=
    ⟨⟨⟨(), trivial⟩⟩, isSimple_iff_forall_exists_mul_mul.mpr fun a _ ↦ ⟨a, a, Subtype.ext rfl⟩,
      ⟨(), trivial⟩, Subtype.ext rfl, fun f _ _ _ ↦ Subtype.ext rfl⟩
  have hK : IsKernel Unit K := twoSidedIdeal_isKernel_of_isCompletelySimple hCS
  have hS1 : rHeight Unit = 1 :=
    (isRightSimple_iff_forall_exists_mul.mpr fun _ _ ↦ ⟨(), rfl⟩).rHeight_eq_one
  have : Nonempty B := ⟨⟨(), trivial⟩⟩
  have hB1 : rHeight B = 1 :=
    (isRightSimple_iff_forall_exists_mul.mpr fun _ _ ↦
      ⟨⟨(), trivial⟩, Subtype.ext rfl⟩).rHeight_eq_one
  refine ⟨Unit, inferInstance, K, B, hK, hCS, hS1, ?_⟩
  rw [hB1]; decide

/-- Four generators $\{x, y, z, t\}$ of the semigroup in Theorem `\label{thm:bi-ideal}`. -/
inductive BiIdealGen : Type
  | x : BiIdealGen | y : BiIdealGen | z : BiIdealGen | t : BiIdealGen
  deriving DecidableEq

instance instFintypeBiIdealGen : Fintype BiIdealGen where
  elems := ⟨[BiIdealGen.x, BiIdealGen.y, BiIdealGen.z, BiIdealGen.t], by decide⟩
  complete g := by cases g <;> simp

/-- Positive power $a^{k+1}$ in `FreeSemigroup BiIdealGen`, avoiding $0$-power ambiguity when
$n = 2$. -/
@[expose] def fsPowSucc (a : BiIdealGen) : ℕ → FreeSemigroup BiIdealGen
  | 0 => FreeSemigroup.of a
  | k + 1 => fsPowSucc a k * FreeSemigroup.of a

lemma fsPowSucc_zero (a : BiIdealGen) : fsPowSucc a 0 = FreeSemigroup.of a := rfl
lemma fsPowSucc_succ (a : BiIdealGen) (k : ℕ) :
    fsPowSucc a (k + 1) = fsPowSucc a k * FreeSemigroup.of a := rfl

/-- Defining relations on `WithZero (FreeSemigroup BiIdealGen)` for Theorem `\label{thm:bi-ideal}`
($n \ge 2$). -/
@[expose] def biIdealRels (n : ℕ) :
    Set (WithZero (FreeSemigroup BiIdealGen) × WithZero (FreeSemigroup BiIdealGen)) :=
  let gx := FreeSemigroup.of BiIdealGen.x; let gy := FreeSemigroup.of BiIdealGen.y
  let gz := FreeSemigroup.of BiIdealGen.z; let gt := FreeSemigroup.of BiIdealGen.t
  { (↑(gx * gy * gz * gt), ↑gx), (↑(gy * gz * gt * gy), ↑gy),
    (↑(gz * gt * gy * gz), ↑gz), (↑(gt * gy * gz * gt), ↑gt),
    (↑(fsPowSucc BiIdealGen.x (n - 1)), 0), (↑(gy * gy), 0), (↑(gz * gz), 0), (↑(gt * gt), 0),
    (↑(gx * gz), 0), (↑(gx * gt), 0), (↑(gy * gx), 0), (↑(gy * gt), 0),
    (↑(gz * gx), 0), (↑(gz * gy), 0), (↑(gt * gz), 0),
    (↑(gt * fsPowSucc BiIdealGen.x (n - 2)), 0) }

lemma biIdealRels_def (n : ℕ) :
    biIdealRels n =
      let gx := FreeSemigroup.of BiIdealGen.x; let gy := FreeSemigroup.of BiIdealGen.y
      let gz := FreeSemigroup.of BiIdealGen.z; let gt := FreeSemigroup.of BiIdealGen.t
      { (↑(gx * gy * gz * gt), ↑gx), (↑(gy * gz * gt * gy), ↑gy),
        (↑(gz * gt * gy * gz), ↑gz), (↑(gt * gy * gz * gt), ↑gt),
        (↑(fsPowSucc BiIdealGen.x (n - 1)), 0), (↑(gy * gy), 0), (↑(gz * gz), 0), (↑(gt * gt), 0),
        (↑(gx * gz), 0), (↑(gx * gt), 0), (↑(gy * gx), 0), (↑(gy * gt), 0),
        (↑(gz * gx), 0), (↑(gz * gy), 0), (↑(gt * gz), 0),
        (↑(gt * fsPowSucc BiIdealGen.x (n - 2)), 0) } := rfl

/-- The semigroup $S$ defined by the presentation in Theorem `\label{thm:bi-ideal}`. -/
abbrev BiIdealSemigroup (n : ℕ) : Type := PresentedSemigroupWithZero (biIdealRels n)

lemma biIdealSemigroup_def (n : ℕ) :
    BiIdealSemigroup n = PresentedSemigroupWithZero (biIdealRels n) := rfl

/-- Canonical generator map `BiIdealGen → BiIdealSemigroup n`. -/
def biIdealOf (n : ℕ) (g : BiIdealGen) : BiIdealSemigroup n :=
  PresentedSemigroupWithZero.of (biIdealRels n) g

lemma biIdealOf_def (n : ℕ) (g : BiIdealGen) :
    biIdealOf n g = PresentedSemigroupWithZero.of (biIdealRels n) g := by rfl

/-- The generating set $X = \{x, y, z, tx\} \subseteq S$ in Theorem `\label{thm:bi-ideal}`. -/
def biIdealGenSet (n : ℕ) : Set (BiIdealSemigroup n) :=
  {biIdealOf n .x, biIdealOf n .y, biIdealOf n .z, biIdealOf n .t * biIdealOf n .x}

lemma biIdealGenSet_def (n : ℕ) :
    biIdealGenSet n =
      {biIdealOf n .x, biIdealOf n .y, biIdealOf n .z, biIdealOf n .t * biIdealOf n .x} := by
  rfl

/-- The bi-ideal $B = X \cup X S^1 X$ generated by $X = \{x, y, z, tx\}$. -/
def biIdealWitness (n : ℕ) : BiIdeal (BiIdealSemigroup n) :=
  BiIdeal.span (biIdealGenSet n)

lemma biIdealWitness_def (n : ℕ) :
    biIdealWitness n = BiIdeal.span (biIdealGenSet n) := by rfl

@[simp]
theorem mem_biIdealWitness_iff {n : ℕ} {s : BiIdealSemigroup n} :
    s ∈ biIdealWitness n ↔
      s ∈ biIdealGenSet n ∨ ∃ x₁ ∈ biIdealGenSet n, ∃ u : WithOne (BiIdealSemigroup n),
        ∃ x₂ ∈ biIdealGenSet n, (x₁ : WithOne (BiIdealSemigroup n)) * u * x₂ = s := by
  rfl

instance instNonemptyBiIdealWitness (n : ℕ) : Nonempty (biIdealWitness n) :=
  ⟨⟨biIdealOf n .x, BiIdeal.subset_span _ (Or.inl rfl)⟩⟩

end Question2Presentation

/-! ### 3. Van der Waerden Normal Form and Cardinality of `BiIdealSemigroup n` -/

private lemma fin3_cases (c : Fin 3) : c = 0 ∨ c = 1 ∨ c = 2 := by decide +revert

private lemma fin4_cases (r : Fin 4) : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by decide +revert

section NormalForm

private inductive State (n : ℕ) : Type
  | one : State n
  | zero : State n
  | elem (row : Fin 4) (k : Fin (n - 1)) (col : Fin 3) : State n
  deriving DecidableEq

private def stepX (n : ℕ) : State n → State n
  | .zero => .zero
  | .one => if h : 0 < n - 1 then .elem 0 ⟨0, h⟩ 0 else .zero
  | .elem row k col =>
    if row.1 = 1 ∧ k.1 = 0 then
      if col.1 = 2 then if hk : 1 < n - 1 then .elem 1 ⟨1, hk⟩ 0 else .zero else .zero
    else if row.1 = 2 ∧ k.1 = 0 then
      if col.1 = 1 then if hk : 1 < n - 1 then .elem 2 ⟨1, hk⟩ 0 else .zero else .zero
    else if col.1 = 0 then
      if hk : k.1 + 1 < n - 1 then .elem row ⟨k.1 + 1, hk⟩ 0 else .zero
    else .zero

private def stepY (n : ℕ) : State n → State n
  | .zero => .zero
  | .one => if h : 0 < n - 1 then .elem 1 ⟨0, h⟩ 0 else .zero
  | .elem row k col =>
    if row.1 = 1 ∧ k.1 = 0 then if col.1 = 2 then .elem 1 k 0 else .zero
    else if row.1 = 2 ∧ k.1 = 0 then if col.1 = 1 then .elem 2 k 2 else .zero
    else if col.1 = 0 then .elem row k 1 else .zero

private def stepZ (n : ℕ) : State n → State n
  | .zero => .zero
  | .one => if h : 0 < n - 1 then .elem 2 ⟨0, h⟩ 0 else .zero
  | .elem row k col =>
    if row.1 = 1 ∧ k.1 = 0 then if col.1 = 0 then .elem 1 k 1 else .zero
    else if row.1 = 2 ∧ k.1 = 0 then if col.1 = 2 then .elem 2 k 0 else .zero
    else if col.1 = 1 then .elem row k 2 else .zero

private def stepT (n : ℕ) : State n → State n
  | .zero => .zero
  | .one => if h : 0 < n - 1 then .elem 3 ⟨0, h⟩ 0 else .zero
  | .elem row k col =>
    if row.1 = 1 ∧ k.1 = 0 then if col.1 = 1 then .elem 1 k 2 else .zero
    else if row.1 = 2 ∧ k.1 = 0 then if col.1 = 0 then .elem 2 k 1 else .zero
    else if col.1 = 2 then .elem row k 0 else .zero

private def step (n : ℕ) (st : State n) : BiIdealGen → State n
  | .x => stepX n st
  | .y => stepY n st
  | .z => stepZ n st
  | .t => stepT n st

private def ZeroEnd (n : ℕ) : Type :=
  {f : EndRight (State n) // f.unop State.zero = State.zero}

private instance instSemigroupWithZeroZeroEnd (n : ℕ) : SemigroupWithZero (ZeroEnd n) where
  mul f g := ⟨f.1 * g.1, by simp only [EndRight.mul_apply, f.2, g.2]⟩
  mul_assoc f g h := Subtype.ext (mul_assoc f.1 g.1 h.1)
  zero := ⟨EndRight.of (State n) (fun _ ↦ State.zero), rfl⟩
  zero_mul f := Subtype.ext (EndRight.ext fun _ ↦ f.2)
  mul_zero f := Subtype.ext (EndRight.ext fun _ ↦ rfl)

private def stepGen (n : ℕ) (g : BiIdealGen) : ZeroEnd n :=
  ⟨EndRight.of (State n) (fun st ↦ step n st g), by cases g <;> rfl⟩

private lemma stepPowX_eval {n : ℕ} (m : ℕ) (st : State n) :
    (SemigroupWithZeroPresentation.eval (stepGen n)
      (fsPowSucc .x m : WithZero (FreeSemigroup BiIdealGen))).1.unop st =
      (stepX n)^[m + 1] st := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [fsPowSucc_succ, WithZero.coe_mul, map_mul]
    change stepX n ((SemigroupWithZeroPresentation.eval (stepGen n)
      (fsPowSucc .x m : WithZero (FreeSemigroup BiIdealGen))).1.unop st) = _
    rw [ih, ← Function.iterate_succ_apply' (stepX n) (m + 1) st]

private lemma iterate_stepX_zero (n m : ℕ) : (stepX n)^[m] .zero = .zero := by
  induction m with | zero => rfl | succ m ih => rw [Function.iterate_succ_apply', ih]; rfl

private lemma iterate_stepX_elem_reg {n : ℕ} (m : ℕ) (row : Fin 4) (k : Fin (n - 1))
    (hreg : row.1 = 0 ∨ row.1 = 3 ∨ 1 ≤ k.1) :
    (stepX n)^[m] (.elem row k 0) =
      if hk : k.1 + m < n - 1 then .elem row ⟨k.1 + m, hk⟩ 0 else .zero := by
  induction m generalizing k with
  | zero => simp [k.isLt]
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    have hstep : stepX n (.elem row k 0) =
        if hk : k.1 + 1 < n - 1 then .elem row ⟨k.1 + 1, hk⟩ 0 else .zero := by
      rcases hreg with hr0 | hr3 | hk1
      · simp [stepX, hr0]
      · simp [stepX, hr3]
      · simp [stepX, show k.1 ≠ 0 by omega]
    rw [hstep]
    by_cases hk : k.1 + 1 < n - 1
    · simp only [hk, ↓reduceDIte, ih ⟨k.1 + 1, hk⟩ (Or.inr (Or.inr (by dsimp; omega)))]
      by_cases hkm : k.1 + (m + 1) < n - 1
      · simp only [show k.1 + 1 + m < n - 1 by omega, hkm, ↓reduceDIte]
        congr 1; exact Fin.ext (by dsimp; omega)
      · simp only [show ¬ (k.1 + 1 + m < n - 1) by omega, hkm, ↓reduceDIte]
    · simp only [hk, show ¬ (k.1 + (m + 1) < n - 1) by omega, ↓reduceDIte, iterate_stepX_zero]

private lemma stepX_cases {n : ℕ} (st : State n) :
    stepX n st = .zero ∨
      ∃ r k, stepX n st = .elem r k 0 ∧ (r.1 = 0 ∨ r.1 = 3 ∨ 1 ≤ k.1) := by
  cases st with
  | zero => exact Or.inl rfl
  | one =>
    by_cases h0n : 0 < n - 1
    · exact Or.inr ⟨0, ⟨0, h0n⟩, by simp [stepX, h0n], Or.inl rfl⟩
    · exact Or.inl (by simp [stepX, h0n])
  | elem row k col =>
    dsimp only [stepX]; split_ifs with h1 _ hk1 h2 _ hk2 _ hk3
    all_goals first
      | exact Or.inl rfl
      | exact Or.inr ⟨1, ⟨1, hk1⟩, rfl, Or.inr (Or.inr (by dsimp; omega))⟩
      | exact Or.inr ⟨2, ⟨1, hk2⟩, rfl, Or.inr (Or.inr (by dsimp; omega))⟩
      | exact Or.inr ⟨row, ⟨k.1 + 1, hk3⟩, rfl, Or.inr (Or.inr (Nat.succ_pos _))⟩

private lemma iterate_stepX_n {n : ℕ} (hn : 2 ≤ n) (st : State n) :
    (stepX n)^[n] st = .zero := by
  have hk : n = n - 1 + 1 := by omega
  rw [show (stepX n)^[n] st = (stepX n)^[n - 1 + 1] st by congr 1, Function.iterate_succ_apply]
  rcases stepX_cases st with h0 | ⟨r, k, hst, hreg⟩
  · rw [h0, iterate_stepX_zero]
  · rw [hst, iterate_stepX_elem_reg (n - 1) r k hreg]
    simp only [show ¬ (k.1 + (n - 1) < n - 1) by omega, ↓reduceDIte]

private lemma stepX_one_zero_two {n : ℕ} (h0n : 0 < n - 1) :
    stepX n (.elem 1 ⟨0, h0n⟩ 2) =
      if hk : 1 < n - 1 then .elem 1 ⟨1, hk⟩ 0 else .zero := rfl

private lemma stepX_two_zero_one {n : ℕ} (h0n : 0 < n - 1) :
    stepX n (.elem 2 ⟨0, h0n⟩ 1) =
      if hk : 1 < n - 1 then .elem 2 ⟨1, hk⟩ 0 else .zero := rfl

private lemma iterate_stepX_from1 {n : ℕ} (r : Fin 4) :
    (stepX n)^[n - 2] (if hk : 1 < n - 1 then .elem r ⟨1, hk⟩ 0 else .zero) = .zero := by
  split_ifs with hk1
  · rw [iterate_stepX_elem_reg (n - 2) r ⟨1, hk1⟩ (Or.inr (Or.inr (by dsimp; omega)))]
    simp only [show ¬ (1 + (n - 2) < n - 1) by omega, ↓reduceDIte]
  · exact iterate_stepX_zero n _

private lemma iterate_stepX_t {n : ℕ} (hn : 2 ≤ n) (st : State n) :
    (stepX n)^[n - 1] (stepT n st) = .zero := by
  have h0n : 0 < n - 1 := by omega
  have hk : n - 1 = n - 2 + 1 := by omega
  have hiter1 : ∀ x : State n, (stepX n)^[n - 1] x = (stepX n)^[n - 2] (stepX n x) := fun x ↦ by
    rw [show (stepX n)^[n - 1] x = (stepX n)^[n - 2 + 1] x by congr 1, Function.iterate_succ_apply]
  cases st with
  | zero => exact iterate_stepX_zero n _
  | one =>
    change (stepX n)^[n - 1] (if h : 0 < n - 1 then .elem 3 ⟨0, h⟩ 0 else .zero) = .zero
    simp only [h0n, ↓reduceDIte, iterate_stepX_elem_reg (n - 1) 3 ⟨0, h0n⟩ (Or.inr (Or.inl rfl)),
      Nat.zero_add, lt_self_iff_false]
  | elem row k col =>
    dsimp only [stepT]; split_ifs with h1 _ h2 _ _
    · obtain rfl : row = 1 := Fin.ext h1.1; obtain rfl : k = ⟨0, h0n⟩ := Fin.ext h1.2
      rw [hiter1, stepX_one_zero_two h0n]; exact iterate_stepX_from1 1
    · exact iterate_stepX_zero n _
    · obtain rfl : row = 2 := Fin.ext h2.1; obtain rfl : k = ⟨0, h0n⟩ := Fin.ext h2.2
      rw [hiter1, stepX_two_zero_one h0n]; exact iterate_stepX_from1 2
    · exact iterate_stepX_zero n _
    · rw [iterate_stepX_elem_reg (n - 1) row k (by
        rcases fin4_cases row with rfl | rfl | rfl | rfl <;> simp_all <;> omega)]
      simp only [show ¬ (k.1 + (n - 1) < n - 1) by omega, ↓reduceDIte]
    · exact iterate_stepX_zero n _

private lemma stepGen_respects {n : ℕ} (hn : 2 ≤ n) :
    ∀ u v, (u, v) ∈ biIdealRels n →
      SemigroupWithZeroPresentation.eval (stepGen n) u =
        SemigroupWithZeroPresentation.eval (stepGen n) v := by
  have h0n : 0 < n - 1 := by omega
  intro u v huv; apply Subtype.ext; apply EndRight.ext; intro st
  rcases huv with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    change stepT n (stepZ n (stepY n (stepX n st))) = stepX n st
    cases st with
    | zero => rfl | one => simp [stepX, stepY, stepZ, stepT, h0n]
    | elem row k col => dsimp only [stepX]; split_ifs <;> simp [stepY, stepZ, stepT]
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    change stepY n (stepT n (stepZ n (stepY n st))) = stepY n st
    cases st with
    | zero => rfl | one => simp [stepY, stepZ, stepT, h0n]
    | elem r k c =>
      fin_cases r <;> fin_cases c <;> by_cases hk0 : k.1 = 0 <;> simp [stepY, stepZ, stepT, hk0]
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    change stepZ n (stepY n (stepT n (stepZ n st))) = stepZ n st
    cases st with
    | zero => rfl | one => simp [stepY, stepZ, stepT, h0n]
    | elem r k c =>
      fin_cases r <;> fin_cases c <;> by_cases hk0 : k.1 = 0 <;> simp [stepY, stepZ, stepT, hk0]
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    change stepT n (stepZ n (stepY n (stepT n st))) = stepT n st
    cases st with
    | zero => rfl | one => simp [stepY, stepZ, stepT, h0n]
    | elem r k c =>
      fin_cases r <;> fin_cases c <;> by_cases hk0 : k.1 = 0 <;> simp [stepY, stepZ, stepT, hk0]
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rw [SemigroupWithZeroPresentation.eval_zero, stepPowX_eval, show (n - 1) + 1 = n by omega]
    exact iterate_stepX_n hn st
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; change stepY n (stepY n st) = .zero
    cases st with
    | zero => rfl | one => simp [stepY, h0n]
    | elem r k c => fin_cases r <;> fin_cases c <;> by_cases hk0 : k.1 = 0 <;> simp [stepY, hk0]
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; change stepZ n (stepZ n st) = .zero
    cases st with
    | zero => rfl | one => simp [stepZ, h0n]
    | elem r k c => fin_cases r <;> fin_cases c <;> by_cases hk0 : k.1 = 0 <;> simp [stepZ, hk0]
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; change stepT n (stepT n st) = .zero
    cases st with
    | zero => rfl | one => simp [stepT, h0n]
    | elem r k c => fin_cases r <;> fin_cases c <;> by_cases hk0 : k.1 = 0 <;> simp [stepT, hk0]
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; change stepZ n (stepX n st) = .zero
    cases st with
    | zero => rfl | one => simp [stepX, stepZ, h0n]
    | elem r k c => dsimp only [stepX]; split_ifs <;> simp [stepZ]
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; change stepT n (stepX n st) = .zero
    cases st with
    | zero => rfl | one => simp [stepX, stepT, h0n]
    | elem r k c => dsimp only [stepX]; split_ifs <;> simp [stepT]
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; change stepX n (stepY n st) = .zero
    cases st with
    | zero => rfl | one => simp [stepX, stepY, h0n]
    | elem r k c =>
      fin_cases r <;> fin_cases c <;> by_cases hk0 : k.1 = 0 <;> simp [stepX, stepY, hk0]
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; change stepT n (stepY n st) = .zero
    cases st with
    | zero => rfl | one => simp [stepY, stepT, h0n]
    | elem r k c =>
      fin_cases r <;> fin_cases c <;> by_cases hk0 : k.1 = 0 <;> simp [stepY, stepT, hk0]
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; change stepX n (stepZ n st) = .zero
    cases st with
    | zero => rfl | one => simp [stepX, stepZ, h0n]
    | elem r k c =>
      fin_cases r <;> fin_cases c <;> by_cases hk0 : k.1 = 0 <;> simp [stepX, stepZ, hk0]
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; change stepY n (stepZ n st) = .zero
    cases st with
    | zero => rfl | one => simp [stepY, stepZ, h0n]
    | elem r k c =>
      fin_cases r <;> fin_cases c <;> by_cases hk0 : k.1 = 0 <;> simp [stepY, stepZ, hk0]
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; change stepZ n (stepT n st) = .zero
    cases st with
    | zero => rfl | one => simp [stepZ, stepT, h0n]
    | elem r k c =>
      fin_cases r <;> fin_cases c <;> by_cases hk0 : k.1 = 0 <;> simp [stepZ, stepT, hk0]
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rw [SemigroupWithZeroPresentation.eval_zero, WithZero.coe_mul, map_mul]
    change (SemigroupWithZeroPresentation.eval (stepGen n)
      (fsPowSucc .x (n - 2) : WithZero (FreeSemigroup BiIdealGen))).1.unop (stepT n st) = .zero
    rw [stepPowX_eval, show (n - 2) + 1 = n - 1 by omega]; exact iterate_stepX_t hn st

private def toZeroEndHom {n : ℕ} (hn : 2 ≤ n) : BiIdealSemigroup n →ₙ* ZeroEnd n :=
  PresentedSemigroupWithZero.lift (stepGen n) (stepGen_respects hn)

private lemma toZeroEndHom_zero {n : ℕ} (hn : 2 ≤ n) : toZeroEndHom hn 0 = 0 :=
  PresentedSemigroupWithZero.lift_zero _ _

private lemma toZeroEndHom_of {n : ℕ} (hn : 2 ≤ n) (g : BiIdealGen) (st : State n) :
    (toZeroEndHom hn (biIdealOf n g)).1.unop st = step n st g := rfl

private lemma toZeroEndHom_mul_apply {n : ℕ} (hn : 2 ≤ n) (a b : BiIdealSemigroup n)
    (st : State n) :
    (toZeroEndHom hn (a * b)).1.unop st =
      (toZeroEndHom hn b).1.unop ((toZeroEndHom hn a).1.unop st) := by
  rw [map_mul]; rfl

private def decodeState {n : ℕ} : State n → Option (Fin 4 × Fin (n - 1) × Fin 3)
  | .zero => none | .one => none | .elem r k c => some (r, k, c)

private def stateOfNF {n : ℕ} : Option (Fin 4 × Fin (n - 1) × Fin 3) → State n
  | none => .zero | some (r, k, c) => .elem r k c

private def stepNF {n : ℕ} (u : Option (Fin 4 × Fin (n - 1) × Fin 3)) (g : BiIdealGen) :
    Option (Fin 4 × Fin (n - 1) × Fin 3) :=
  decodeState (step n (stateOfNF u) g)

private def toNF {n : ℕ} (hn : 2 ≤ n) (q : BiIdealSemigroup n) :
    Option (Fin 4 × Fin (n - 1) × Fin 3) :=
  decodeState ((toZeroEndHom hn q).1.unop .one)

private def powX (n m : ℕ) : BiIdealSemigroup n :=
  PresentedSemigroupWithZero.mk (biIdealRels n) (fsPowSucc .x m)

private lemma powX_zero (n : ℕ) : powX n 0 = biIdealOf n .x := rfl

private lemma powX_succ (n m : ℕ) : powX n (m + 1) = powX n m * biIdealOf n .x := by
  change PresentedSemigroupWithZero.mk (biIdealRels n)
      (↑(fsPowSucc BiIdealGen.x m * FreeSemigroup.of BiIdealGen.x)) = _
  rw [WithZero.coe_mul, map_mul]; rfl

private lemma powX_succ_left (n m : ℕ) : powX n (m + 1) = biIdealOf n .x * powX n m := by
  induction m with
  | zero => rfl
  | succ m ih => conv_lhs => rw [powX_succ, ih, mul_assoc, ← powX_succ]

private lemma rel_quad {n : ℕ} (a b c d : BiIdealGen)
    (h : (↑(FreeSemigroup.of a * FreeSemigroup.of b * FreeSemigroup.of c * FreeSemigroup.of d),
      ↑(FreeSemigroup.of a)) ∈ biIdealRels n) :
    biIdealOf n a * biIdealOf n b * biIdealOf n c * biIdealOf n d = biIdealOf n a := by
  simpa only [biIdealOf, PresentedSemigroupWithZero.of_def, WithZero.coe_mul, map_mul] using
    PresentedSemigroupWithZero.mk_eq_mk_of_mem h

private lemma rel_pair_zero {n : ℕ} (a b : BiIdealGen)
    (h : (↑(FreeSemigroup.of a * FreeSemigroup.of b),
      (0 : WithZero (FreeSemigroup BiIdealGen))) ∈ biIdealRels n) :
    biIdealOf n a * biIdealOf n b = 0 := by
  have hm := (PresentedSemigroupWithZero.mk_eq_mk_of_mem h).trans
    (PresentedSemigroupWithZero.mk_zero (R := biIdealRels n))
  simpa only [biIdealOf, PresentedSemigroupWithZero.of_def, WithZero.coe_mul, map_mul] using hm

private lemma rel_xyzt (n : ℕ) :
    biIdealOf n .x * biIdealOf n .y * biIdealOf n .z * biIdealOf n .t = biIdealOf n .x :=
  rel_quad .x .y .z .t (by simp [biIdealRels])

private lemma rel_yzty_assoc (n : ℕ) :
    biIdealOf n .y * (biIdealOf n .z * (biIdealOf n .t * biIdealOf n .y)) = biIdealOf n .y := by
  rw [← mul_assoc, ← mul_assoc]; exact rel_quad .y .z .t .y (by simp [biIdealRels])

private lemma rel_ztyz_assoc (n : ℕ) :
    biIdealOf n .z * (biIdealOf n .t * (biIdealOf n .y * biIdealOf n .z)) = biIdealOf n .z := by
  rw [← mul_assoc, ← mul_assoc]; exact rel_quad .z .t .y .z (by simp [biIdealRels])

private lemma rel_tyzt_assoc (n : ℕ) :
    biIdealOf n .t * (biIdealOf n .y * (biIdealOf n .z * biIdealOf n .t)) = biIdealOf n .t := by
  rw [← mul_assoc, ← mul_assoc]; exact rel_quad .t .y .z .t (by simp [biIdealRels])

private lemma rel_powX (n : ℕ) : powX n (n - 1) = 0 :=
  (PresentedSemigroupWithZero.mk_eq_mk_of_mem (by simp [biIdealRels])).trans
    (PresentedSemigroupWithZero.mk_zero (R := biIdealRels n))

private lemma rel_t_powX (n : ℕ) : biIdealOf n .t * powX n (n - 2) = 0 := by
  have hm := (PresentedSemigroupWithZero.mk_eq_mk_of_mem (show
    (↑(FreeSemigroup.of BiIdealGen.t * fsPowSucc BiIdealGen.x (n - 2)),
      (0 : WithZero (FreeSemigroup BiIdealGen))) ∈ biIdealRels n by simp [biIdealRels])).trans
    (PresentedSemigroupWithZero.mk_zero (R := biIdealRels n))
  simpa only [powX, biIdealOf, PresentedSemigroupWithZero.of_def, WithZero.coe_mul,
    map_mul] using hm

private lemma rel_yy (n : ℕ) : biIdealOf n .y * biIdealOf n .y = 0 :=
  rel_pair_zero .y .y (by simp [biIdealRels])
private lemma rel_zz (n : ℕ) : biIdealOf n .z * biIdealOf n .z = 0 :=
  rel_pair_zero .z .z (by simp [biIdealRels])
private lemma rel_tt (n : ℕ) : biIdealOf n .t * biIdealOf n .t = 0 :=
  rel_pair_zero .t .t (by simp [biIdealRels])
private lemma rel_yx (n : ℕ) : biIdealOf n .y * biIdealOf n .x = 0 :=
  rel_pair_zero .y .x (by simp [biIdealRels])
private lemma rel_yt (n : ℕ) : biIdealOf n .y * biIdealOf n .t = 0 :=
  rel_pair_zero .y .t (by simp [biIdealRels])
private lemma rel_zx (n : ℕ) : biIdealOf n .z * biIdealOf n .x = 0 :=
  rel_pair_zero .z .x (by simp [biIdealRels])
private lemma rel_zy (n : ℕ) : biIdealOf n .z * biIdealOf n .y = 0 :=
  rel_pair_zero .z .y (by simp [biIdealRels])
private lemma rel_tz (n : ℕ) : biIdealOf n .t * biIdealOf n .z = 0 :=
  rel_pair_zero .t .z (by simp [biIdealRels])

private lemma powX_mul_z (n m : ℕ) : powX n m * biIdealOf n .z = 0 := by
  have hxz : biIdealOf n .x * biIdealOf n .z = 0 := rel_pair_zero .x .z (by simp [biIdealRels])
  cases m with | zero => exact hxz | succ m => rw [powX_succ, mul_assoc, hxz, mul_zero]

private lemma powX_mul_t (n m : ℕ) : powX n m * biIdealOf n .t = 0 := by
  have hxt : biIdealOf n .x * biIdealOf n .t = 0 := rel_pair_zero .x .t (by simp [biIdealRels])
  cases m with | zero => exact hxt | succ m => rw [powX_succ, mul_assoc, hxt, mul_zero]

private lemma powX_mul_yzt_assoc (n m : ℕ) :
    powX n m * (biIdealOf n .y * (biIdealOf n .z * biIdealOf n .t)) = powX n m := by
  cases m with
  | zero => rw [← mul_assoc, ← mul_assoc]; exact rel_xyzt n
  | succ m =>
    rw [powX_succ, mul_assoc, ← mul_assoc (biIdealOf n .x), ← mul_assoc (biIdealOf n .x * _),
      rel_xyzt]

private def addCol (n : ℕ) (a : BiIdealSemigroup n) (c : Fin 3) : BiIdealSemigroup n :=
  if c.1 = 0 then a else if c.1 = 1 then a * biIdealOf n .y else a * biIdealOf n .y * biIdealOf n .z

/-- Canonical normal-form element in row `r` ($R,S,T,U$), level `k`, column `c` ($0,1,2$). -/
def ofElem (n : ℕ) (r : Fin 4) (k : Fin (n - 1)) (c : Fin 3) : BiIdealSemigroup n :=
  if r.1 = 0 then addCol n (powX n k.1) c
  else if r.1 = 1 then
    if k.1 = 0 then
      if c.1 = 0 then biIdealOf n .y
      else if c.1 = 1 then biIdealOf n .y * biIdealOf n .z
      else biIdealOf n .y * biIdealOf n .z * biIdealOf n .t
    else addCol n (biIdealOf n .y * biIdealOf n .z * biIdealOf n .t * powX n (k.1 - 1)) c
  else if r.1 = 2 then
    if k.1 = 0 then
      if c.1 = 0 then biIdealOf n .z
      else if c.1 = 1 then biIdealOf n .z * biIdealOf n .t
      else biIdealOf n .z * biIdealOf n .t * biIdealOf n .y
    else addCol n (biIdealOf n .z * biIdealOf n .t * powX n (k.1 - 1)) c
  else
    if k.1 = 0 then addCol n (biIdealOf n .t) c
    else addCol n (biIdealOf n .t * powX n (k.1 - 1)) c

private def ofNF (n : ℕ) : Option (Fin 4 × Fin (n - 1) × Fin 3) → BiIdealSemigroup n
  | none => 0
  | some (r, k, c) => ofElem n r k c

private lemma toZeroEndHom_powX {n : ℕ} (hn : 2 ≤ n) (m : ℕ) (st : State n) :
    (toZeroEndHom hn (powX n m)).1.unop st = (stepX n)^[m + 1] st :=
  stepPowX_eval m st

private lemma toZeroEndHom_powX_one {n : ℕ} (hn : 2 ≤ n) (m : ℕ) (hm : m < n - 1) :
    (toZeroEndHom hn (powX n m)).1.unop .one = .elem 0 ⟨m, hm⟩ 0 := by
  have h0n : 0 < n - 1 := by omega
  rw [toZeroEndHom_powX, Function.iterate_succ_apply]
  simp only [stepX, h0n, ↓reduceDIte, iterate_stepX_elem_reg m 0 ⟨0, h0n⟩ (Or.inl rfl),
    Nat.zero_add, hm]

private lemma toZeroEndHom_addCol {n : ℕ} (hn : 2 ≤ n) (a : BiIdealSemigroup n)
    (st : State n) (r : Fin 4) (k : Fin (n - 1)) (c : Fin 3)
    (hreg : r.1 = 0 ∨ r.1 = 3 ∨ 1 ≤ k.1)
    (ha : (toZeroEndHom hn a).1.unop st = .elem r k 0) :
    (toZeroEndHom hn (addCol n a c)).1.unop st = .elem r k c := by
  have hk_not : ¬ (r.1 = 1 ∧ k.1 = 0) ∧ ¬ (r.1 = 2 ∧ k.1 = 0) := by omega
  rcases fin3_cases c with rfl | rfl | rfl
  · exact ha
  · simp only [addCol, Fin.val_one, Nat.one_ne_zero, ↓reduceIte, toZeroEndHom_mul_apply, ha,
      toZeroEndHom_of, step, stepY, hk_not.1, hk_not.2, Fin.val_zero]
  · simp only [addCol, Fin.val_two, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte,
      show (2 : ℕ) ≠ 1 by decide, toZeroEndHom_mul_apply, ha, toZeroEndHom_of, step, stepY,
      stepZ, hk_not.1, hk_not.2, Fin.val_zero, Fin.val_one]

private lemma toZeroEndHom_ofElem {n : ℕ} (hn : 2 ≤ n) (r : Fin 4) (k : Fin (n - 1)) (c : Fin 3) :
    (toZeroEndHom hn (ofElem n r k c)).1.unop .one = .elem r k c := by
  have h0n : 0 < n - 1 := by omega
  rcases fin4_cases r with rfl | rfl | rfl | rfl
  · refine toZeroEndHom_addCol hn (powX n k.1) .one 0 k c (Or.inl rfl) ?_
    simpa only [Fin.eta] using toZeroEndHom_powX_one hn k.1 k.isLt
  · by_cases hk0 : k.1 = 0
    · obtain rfl : k = ⟨0, h0n⟩ := Fin.ext hk0
      rcases fin3_cases c with rfl | rfl | rfl
      · simp [ofElem, toZeroEndHom_of, step, stepY, h0n]
      · rw [show ofElem n 1 ⟨0, h0n⟩ 1 = biIdealOf n .y * biIdealOf n .z by simp [ofElem],
          toZeroEndHom_mul_apply, toZeroEndHom_of, toZeroEndHom_of]; simp [step, stepY, stepZ, h0n]
      · rw [show ofElem n 1 ⟨0, h0n⟩ 2 = biIdealOf n .y * biIdealOf n .z * biIdealOf n .t by
          simp [ofElem], toZeroEndHom_mul_apply, toZeroEndHom_mul_apply, toZeroEndHom_of,
          toZeroEndHom_of, toZeroEndHom_of]; simp [step, stepY, stepZ, stepT, h0n]
    · have h1n : 1 < n - 1 := by omega
      simp only [ofElem, Fin.val_one, Nat.one_ne_zero, ↓reduceIte, hk0]
      refine toZeroEndHom_addCol hn _ .one 1 k c (Or.inr (Or.inr (by omega))) ?_
      rw [toZeroEndHom_mul_apply, toZeroEndHom_mul_apply, toZeroEndHom_mul_apply,
        toZeroEndHom_of, toZeroEndHom_of, toZeroEndHom_of, toZeroEndHom_powX]
      simp only [step, stepY, stepZ, stepT, h0n, ↓reduceDIte, Fin.val_zero, Fin.val_one,
        and_self, ↓reduceIte, Function.iterate_succ_apply, stepX_one_zero_two h0n, h1n,
        iterate_stepX_elem_reg (k.1 - 1) 1 ⟨1, h1n⟩ (Or.inr (Or.inr (by dsimp; omega))),
        show 1 + (k.1 - 1) < n - 1 by have := k.isLt; omega]
      congr 1; exact Fin.ext (by dsimp; omega)
  · by_cases hk0 : k.1 = 0
    · obtain rfl : k = ⟨0, h0n⟩ := Fin.ext hk0
      rcases fin3_cases c with rfl | rfl | rfl
      · simp [ofElem, toZeroEndHom_of, step, stepZ, h0n]
      · rw [show ofElem n 2 ⟨0, h0n⟩ 1 = biIdealOf n .z * biIdealOf n .t by simp [ofElem],
          toZeroEndHom_mul_apply, toZeroEndHom_of, toZeroEndHom_of]; simp [step, stepZ, stepT, h0n]
      · rw [show ofElem n 2 ⟨0, h0n⟩ 2 = biIdealOf n .z * biIdealOf n .t * biIdealOf n .y by
          simp [ofElem], toZeroEndHom_mul_apply, toZeroEndHom_mul_apply, toZeroEndHom_of,
          toZeroEndHom_of, toZeroEndHom_of]; simp [step, stepZ, stepT, stepY, h0n]
    · have h1n : 1 < n - 1 := by omega
      simp only [ofElem, Fin.val_two, show (2 : ℕ) ≠ 0 by decide,
        show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, hk0]
      refine toZeroEndHom_addCol hn _ .one 2 k c (Or.inr (Or.inr (by omega))) ?_
      rw [toZeroEndHom_mul_apply, toZeroEndHom_mul_apply, toZeroEndHom_of, toZeroEndHom_of,
        toZeroEndHom_powX]
      simp only [step, stepZ, stepT, h0n, ↓reduceDIte, Fin.val_two, Fin.val_zero,
        and_self, ↓reduceIte, Function.iterate_succ_apply]
      rw [ite_eq_right_iff.mpr (by intro h; simp_all), stepX_two_zero_one h0n]
      simp only [h1n, ↓reduceDIte,
        iterate_stepX_elem_reg (k.1 - 1) 2 ⟨1, h1n⟩ (Or.inr (Or.inr (by dsimp; omega))),
        show 1 + (k.1 - 1) < n - 1 by have := k.isLt; omega]
      congr 1; exact Fin.ext (by dsimp; omega)
  · by_cases hk0 : k.1 = 0
    · obtain rfl : k = ⟨0, h0n⟩ := Fin.ext hk0
      simp only [ofElem, show (3 : Fin 4).1 ≠ 0 by decide, show (3 : Fin 4).1 ≠ 1 by decide,
        show (3 : Fin 4).1 ≠ 2 by decide, ↓reduceIte]
      refine toZeroEndHom_addCol hn _ .one 3 ⟨0, h0n⟩ c (Or.inr (Or.inl rfl)) ?_
      simp [toZeroEndHom_of, step, stepT, h0n]
    · simp only [ofElem, show (3 : Fin 4).1 ≠ 0 by decide, show (3 : Fin 4).1 ≠ 1 by decide,
        show (3 : Fin 4).1 ≠ 2 by decide, ↓reduceIte, hk0]
      refine toZeroEndHom_addCol hn _ .one 3 k c (Or.inr (Or.inl rfl)) ?_
      rw [toZeroEndHom_mul_apply, toZeroEndHom_of, toZeroEndHom_powX]
      simp only [step, stepT, h0n, ↓reduceDIte, show (k.1 - 1) + 1 = k.1 by omega,
        iterate_stepX_elem_reg k.1 3 ⟨0, h0n⟩ (Or.inr (Or.inl rfl)), Nat.zero_add,
        k.isLt, Fin.eta]

private lemma toNF_ofNF {n : ℕ} (hn : 2 ≤ n) (u : Option (Fin 4 × Fin (n - 1) × Fin 3)) :
    toNF hn (ofNF n u) = u := by
  cases u with
  | none => simp only [toNF, ofNF, toZeroEndHom_zero]; rfl
  | some p => rcases p with ⟨r, k, c⟩; simp only [toNF, ofNF, toZeroEndHom_ofElem, decodeState]

private lemma powX_mul_x_eq {n : ℕ} (k : Fin (n - 1)) :
    powX n k.1 * biIdealOf n .x = if k.1 + 1 < n - 1 then powX n (k.1 + 1) else 0 := by
  rw [← powX_succ]; split_ifs with hk
  · rfl
  · rw [show k.1 + 1 = n - 1 by omega, rel_powX]

private lemma t_powX_mul_x_eq {n : ℕ} (k : Fin (n - 1)) :
    (if k.1 = 0 then biIdealOf n .t else biIdealOf n .t * powX n (k.1 - 1)) * biIdealOf n .x =
      if k.1 + 1 < n - 1 then biIdealOf n .t * powX n k.1 else 0 := by
  by_cases hk0 : k.1 = 0
  · simp only [hk0, ↓reduceIte, powX_zero]; split_ifs with hk1
    · rfl
    · simpa only [show n - 2 = 0 by omega, powX_zero] using rel_t_powX n
  · simp only [hk0, ↓reduceIte, mul_assoc, ← powX_succ, show k.1 - 1 + 1 = k.1 by omega]
    split_ifs with hk1
    · rfl
    · rw [show k.1 = n - 2 by omega, rel_t_powX]

private lemma addCol_mul_x {n : ℕ} (a : BiIdealSemigroup n) (c : Fin 3) :
    addCol n a c * biIdealOf n .x = if c.1 = 0 then a * biIdealOf n .x else 0 := by
  rcases fin3_cases c with rfl | rfl | rfl <;> simp [addCol, mul_assoc, rel_yx, rel_zx]

private lemma ofElem_mul_x {n : ℕ} (r : Fin 4) (k : Fin (n - 1)) (c : Fin 3) :
    ofElem n r k c * biIdealOf n .x = ofNF n (stepNF (some (r, k, c)) .x) := by
  have hp := powX_mul_x_eq k; have ht := t_powX_mul_x_eq k
  rcases fin4_cases r with rfl | rfl | rfl | rfl
  · rcases fin3_cases c with rfl | rfl | rfl
    · by_cases hk1 : k.1 + 1 < n - 1 <;>
        simp [ofElem, addCol, stepNF, stateOfNF, step, stepX, hk1, decodeState, ofNF, hp]
    all_goals simp [ofElem, addCol_mul_x, stepNF, stateOfNF, step, stepX, decodeState, ofNF]
  · by_cases hk0 : k.1 = 0
    · simp only [hk0, ↓reduceIte] at ht
      rcases fin3_cases c with rfl | rfl | rfl
      · simp [ofElem, hk0, stepNF, stateOfNF, step, stepX, decodeState, ofNF, rel_yx]
      · simp [ofElem, hk0, stepNF, stateOfNF, step, stepX, decodeState, ofNF, mul_assoc, rel_zx]
      · by_cases hk1 : 1 < n - 1
        · simp [ofElem, hk0, stepNF, stateOfNF, step, stepX, hk1, decodeState, ofNF, addCol,
            mul_assoc, powX_zero]
        · simp only [Nat.zero_add, hk1, ↓reduceIte] at ht
          simp [ofElem, hk0, stepNF, stateOfNF, step, stepX, hk1, decodeState, ofNF, mul_assoc, ht]
    · simp only [hk0, ↓reduceIte] at ht
      rcases fin3_cases c with rfl | rfl | rfl
      · by_cases hk1 : k.1 + 1 < n - 1 <;>
          simp [ofElem, addCol, hk0, stepNF, stateOfNF, step, stepX, hk1, decodeState, ofNF,
            mul_assoc, ht]
      all_goals simp [ofElem, addCol_mul_x, hk0, stepNF, stateOfNF, step, stepX, decodeState, ofNF]
  · by_cases hk0 : k.1 = 0
    · simp only [hk0, ↓reduceIte] at ht
      rcases fin3_cases c with rfl | rfl | rfl
      · simp [ofElem, hk0, stepNF, stateOfNF, step, stepX, decodeState, ofNF, rel_zx]
      · by_cases hk1 : 1 < n - 1
        · simp [ofElem, hk0, stepNF, stateOfNF, step, stepX, hk1, decodeState, ofNF, addCol,
            mul_assoc, powX_zero]
        · simp only [Nat.zero_add, hk1, ↓reduceIte] at ht
          simp [ofElem, hk0, stepNF, stateOfNF, step, stepX, hk1, decodeState, ofNF, mul_assoc, ht]
      · simp [ofElem, hk0, stepNF, stateOfNF, step, stepX, decodeState, ofNF, mul_assoc, rel_yx]
    · simp only [hk0, ↓reduceIte] at ht
      rcases fin3_cases c with rfl | rfl | rfl
      · by_cases hk1 : k.1 + 1 < n - 1 <;>
          simp [ofElem, addCol, hk0, stepNF, stateOfNF, step, stepX, hk1, decodeState, ofNF,
            mul_assoc, ht]
      all_goals simp [ofElem, addCol_mul_x, hk0, stepNF, stateOfNF, step, stepX, decodeState, ofNF]
  · rcases fin3_cases c with rfl | rfl | rfl
    · have hL : ofElem n 3 k 0 =
          if k.1 = 0 then biIdealOf n .t else biIdealOf n .t * powX n (k.1 - 1) := by
        simp [ofElem, addCol]
      have hR : stepX n (.elem 3 k 0) =
          if h : k.1 + 1 < n - 1 then .elem 3 ⟨k.1 + 1, h⟩ 0 else .zero := rfl
      rw [hL, ht]; dsimp only [stepNF, stateOfNF, step]; rw [hR]
      by_cases hk1 : k.1 + 1 < n - 1 <;> simp [hk1, decodeState, ofNF, ofElem, addCol]
    all_goals by_cases hk0 : k.1 = 0 <;>
      simp [ofElem, addCol_mul_x, hk0, stepNF, stateOfNF, step, stepX, decodeState, ofNF]

private lemma ofElem_mul_y (n : ℕ) (r : Fin 4) (k : Fin (n - 1)) (c : Fin 3) :
    ofElem n r k c * biIdealOf n .y = ofNF n (stepNF (some (r, k, c)) .y) := by
  fin_cases r <;> fin_cases c <;> by_cases hk0 : k.1 = 0 <;>
    simp [ofElem, addCol, hk0, stepNF, stateOfNF, step, stepY, decodeState, ofNF,
      mul_assoc, rel_yy, rel_zy, rel_yzty_assoc]

private lemma ofElem_mul_z (n : ℕ) (r : Fin 4) (k : Fin (n - 1)) (c : Fin 3) :
    ofElem n r k c * biIdealOf n .z = ofNF n (stepNF (some (r, k, c)) .z) := by
  fin_cases r <;> fin_cases c <;> by_cases hk0 : k.1 = 0 <;>
    simp [ofElem, addCol, hk0, stepNF, stateOfNF, step, stepZ, decodeState, ofNF,
      mul_assoc, powX_mul_z, rel_zz, rel_tz, rel_ztyz_assoc]

private lemma ofElem_mul_t (n : ℕ) (r : Fin 4) (k : Fin (n - 1)) (c : Fin 3) :
    ofElem n r k c * biIdealOf n .t = ofNF n (stepNF (some (r, k, c)) .t) := by
  fin_cases r <;> fin_cases c <;> by_cases hk0 : k.1 = 0 <;>
    simp [ofElem, addCol, hk0, stepNF, stateOfNF, step, stepT, decodeState, ofNF,
      mul_assoc, powX_mul_t, powX_mul_yzt_assoc, rel_yt, rel_tt, rel_tyzt_assoc]

private lemma ofNF_mul_of {n : ℕ} (u : Option (Fin 4 × Fin (n - 1) × Fin 3)) (g : BiIdealGen) :
    ofNF n u * biIdealOf n g = ofNF n (stepNF u g) := by
  cases u with
  | none =>
    cases g <;> simp [ofNF, stepNF, stateOfNF, step, stepX, stepY, stepZ, stepT, decodeState]
  | some p =>
    rcases p with ⟨r, k, c⟩; cases g
    · exact ofElem_mul_x r k c
    · exact ofElem_mul_y n r k c
    · exact ofElem_mul_z n r k c
    · exact ofElem_mul_t n r k c

private def foldMul (n : ℕ) (q : BiIdealSemigroup n) : List BiIdealGen → BiIdealSemigroup n
  | [] => q
  | g :: gs => foldMul n (q * biIdealOf n g) gs

private lemma foldMul_mul_right (n : ℕ) (q₁ q₂ : BiIdealSemigroup n) (tl : List BiIdealGen) :
    foldMul n (q₁ * q₂) tl = q₁ * foldMul n q₂ tl := by
  induction tl generalizing q₂ with
  | nil => rfl
  | cons g gs ih => simp only [foldMul, mul_assoc, ih]

private lemma mk_freeSemigroup_eq_foldMul (n : ℕ) (hd : BiIdealGen) (tl : List BiIdealGen) :
    PresentedSemigroupWithZero.mk (biIdealRels n) (FreeSemigroup.mk hd tl) =
      foldMul n (biIdealOf n hd) tl := by
  induction tl generalizing hd with
  | nil => rfl
  | cons g gs ih =>
    change PresentedSemigroupWithZero.mk (biIdealRels n)
        ((FreeSemigroup.of hd * FreeSemigroup.mk g gs : FreeSemigroup BiIdealGen)) = _
    rw [WithZero.coe_mul, map_mul, ih g, ← foldMul_mul_right]; rfl

private lemma exists_ofNF_foldMul {n : ℕ} (tl : List BiIdealGen)
    (u : Option (Fin 4 × Fin (n - 1) × Fin 3)) :
    ∃ v, foldMul n (ofNF n u) tl = ofNF n v := by
  induction tl generalizing u with
  | nil => exact ⟨u, rfl⟩
  | cons g gs ih => simp only [foldMul, ofNF_mul_of]; exact ih (stepNF u g)

private lemma exists_ofNF {n : ℕ} (hn : 2 ≤ n) (q : BiIdealSemigroup n) :
    ∃ u, q = ofNF n u := by
  have h0n : 0 < n - 1 := by omega
  induction q using PresentedSemigroupWithZero.inductionOn with | h w =>
  cases w with
  | zero => exact ⟨none, rfl⟩
  | coe w =>
    rcases w with ⟨hd, tl⟩; rw [mk_freeSemigroup_eq_foldMul]
    have hgen : ∃ u, biIdealOf n hd = ofNF n u := by
      cases hd
      · exact ⟨some (0, ⟨0, h0n⟩, 0), by simp [ofNF, ofElem, addCol, powX_zero]⟩
      · exact ⟨some (1, ⟨0, h0n⟩, 0), by simp [ofNF, ofElem]⟩
      · exact ⟨some (2, ⟨0, h0n⟩, 0), by simp [ofNF, ofElem]⟩
      · exact ⟨some (3, ⟨0, h0n⟩, 0), by simp [ofNF, ofElem, addCol]⟩
    obtain ⟨u, hu⟩ := hgen; rw [hu]; exact exists_ofNF_foldMul tl u

/-- Normal-form bijection for `BiIdealSemigroup n` ($n \ge 2$) onto
`Option (Fin 4 × Fin (n - 1) × Fin 3)`. -/
noncomputable def biIdealSemigroupEquiv {n : ℕ} (hn : 2 ≤ n) :
    BiIdealSemigroup n ≃ Option (Fin 4 × Fin (n - 1) × Fin 3) where
  toFun := toNF hn
  invFun := ofNF n
  left_inv q := by obtain ⟨u, rfl⟩ := exists_ofNF hn q; rw [toNF_ofNF]
  right_inv u := toNF_ofNF hn u

/-- Finite structure on `BiIdealSemigroup n` for $n \ge 2$. -/
@[instance_reducible]
noncomputable def fintypeBiIdealSemigroup {n : ℕ} (hn : 2 ≤ n) : Fintype (BiIdealSemigroup n) :=
  Fintype.ofEquiv (Option (Fin 4 × Fin (n - 1) × Fin 3)) (biIdealSemigroupEquiv hn).symm

/-- Order of the presentation semigroup: $|S| = 12(n - 1) + 1$ for $n \ge 2$. -/
theorem biIdealSemigroup_card {n : ℕ} (hn : 2 ≤ n) :
    @Fintype.card (BiIdealSemigroup n) (fintypeBiIdealSemigroup hn) = 12 * (n - 1) + 1 := by
  let _ := fintypeBiIdealSemigroup hn
  rw [Fintype.card_congr (biIdealSemigroupEquiv hn), Fintype.card_option, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]; ring

private lemma eq_iff_toZeroEndHom_one {n : ℕ} (hn : 2 ≤ n) {a b : BiIdealSemigroup n} :
    a = b ↔ (toZeroEndHom hn a).1.unop .one = (toZeroEndHom hn b).1.unop .one := by
  refine ⟨fun h ↦ h ▸ rfl, fun h ↦ ?_⟩
  obtain ⟨u, rfl⟩ := exists_ofNF hn a; obtain ⟨v, rfl⟩ := exists_ofNF hn b
  rw [← toNF_ofNF hn u, ← toNF_ofNF hn v]
  exact congrArg (ofNF n) (congrArg decodeState h)

private lemma foldMul_preserves {n : ℕ} (hn : 2 ≤ n) (P : State n → Prop)
    (hstep : ∀ st, P st → ∀ g : BiIdealGen, P (step n st g))
    (tl : List BiIdealGen) (q : BiIdealSemigroup n)
    (hq : ∀ st, P st → P ((toZeroEndHom hn q).1.unop st))
    (st : State n) (hst : P st) :
    P ((toZeroEndHom hn (foldMul n q tl)).1.unop st) := by
  induction tl generalizing q st with
  | nil => exact hq st hst
  | cons g gs ih =>
    refine ih (q * biIdealOf n g) (fun s hs ↦ ?_) st hst
    rw [toZeroEndHom_mul_apply, toZeroEndHom_of]; exact hstep _ (hq s hs) g

private lemma toZeroEndHom_preserves {n : ℕ} (hn : 2 ≤ n) (P : State n → Prop)
    (h0 : P .zero) (hstep : ∀ st, P st → ∀ g : BiIdealGen, P (step n st g))
    (u : BiIdealSemigroup n) (st : State n) (hst : P st) :
    P ((toZeroEndHom hn u).1.unop st) := by
  induction u using PresentedSemigroupWithZero.inductionOn with | h w =>
  cases w with
  | zero => rw [PresentedSemigroupWithZero.mk_zero, toZeroEndHom_zero]; exact h0
  | coe w =>
    rcases w with ⟨hd, tl⟩; rw [mk_freeSemigroup_eq_foldMul]
    exact foldMul_preserves hn P hstep tl (biIdealOf n hd)
      (fun s hs ↦ by rw [toZeroEndHom_of]; exact hstep s hs hd) st hst

private def RowKRel {n : ℕ} (r : Fin 4) (k : Fin (n - 1)) : State n → Prop
  | .zero => True | .one => False | .elem r' k' _ => r' = r ∧ k.1 ≤ k'.1

private lemma step_rowKRel {n : ℕ} (r : Fin 4) (k : Fin (n - 1)) {st : State n}
    (hst : RowKRel r k st) (g : BiIdealGen) : RowKRel r k (step n st g) := by
  cases st with
  | zero => cases g <;> exact trivial
  | one => exact False.elim hst
  | elem r' k' c' =>
    rcases hst with ⟨rfl, hk⟩
    cases g <;> dsimp only [step, stepX, stepY, stepZ, stepT]
    · split_ifs with h1 _ _ h2 _ _ _ _
      · exact ⟨Fin.ext h1.1.symm, by dsimp; omega⟩
      · exact trivial
      · exact trivial
      · exact ⟨Fin.ext h2.1.symm, by dsimp; omega⟩
      · exact trivial
      · exact trivial
      · exact ⟨rfl, by dsimp; omega⟩
      · exact trivial
      · exact trivial
    all_goals split_ifs <;> simp only [RowKRel] <;>
      first | trivial | exact ⟨Fin.ext (by simp_all), hk⟩

private lemma toZeroEndHom_elem_row_k_mono {n : ℕ} (hn : 2 ≤ n) (u : BiIdealSemigroup n)
    {r r' : Fin 4} {k k' : Fin (n - 1)} {c c' : Fin 3}
    (hu : (toZeroEndHom hn u).1.unop (.elem r k c) = .elem r' k' c') :
    r' = r ∧ k.1 ≤ k'.1 := by
  have h := toZeroEndHom_preserves hn (RowKRel r k) trivial
    (fun _ hs g ↦ step_rowKRel r k hs g) u (.elem r k c) ⟨rfl, le_rfl⟩
  rwa [hu] at h

end NormalForm

/-! ### 4. Theorem `\label{thm:bi-ideal}`, Figures, Question (2), and Brandt Remark -/

section ThmBiIdeal

/-- Excluded five-element subset $\{t, zt, ty, yzt, tyz\} = S \setminus B$ for $n \ge 2$. -/
@[expose] def biIdealExcluded (n : ℕ) : Set (BiIdealSemigroup n) :=
  { biIdealOf n .t,
    biIdealOf n .z * biIdealOf n .t,
    biIdealOf n .t * biIdealOf n .y,
    biIdealOf n .y * biIdealOf n .z * biIdealOf n .t,
    biIdealOf n .t * biIdealOf n .y * biIdealOf n .z }

lemma biIdealExcluded_def (n : ℕ) :
    biIdealExcluded n = { biIdealOf n .t, biIdealOf n .z * biIdealOf n .t,
      biIdealOf n .t * biIdealOf n .y, biIdealOf n .y * biIdealOf n .z * biIdealOf n .t,
      biIdealOf n .t * biIdealOf n .y * biIdealOf n .z } := rfl

private lemma toZeroEndHom_genSet_ne_yzt_zt {n : ℕ} (hn : 2 ≤ n) (h0n : 0 < n - 1)
    {x₂ : BiIdealSemigroup n} (hx₂ : x₂ ∈ biIdealGenSet n) (st : State n) :
    (toZeroEndHom hn x₂).1.unop st ≠ .elem 1 ⟨0, h0n⟩ 2 ∧
      (toZeroEndHom hn x₂).1.unop st ≠ .elem 2 ⟨0, h0n⟩ 1 := by
  have hstepX : ∀ s : State n, stepX n s ≠ .elem 1 ⟨0, h0n⟩ 2 ∧ stepX n s ≠ .elem 2 ⟨0, h0n⟩ 1 :=
    fun s ↦ by rcases stepX_cases s with h | ⟨r, k, h, _⟩ <;> simp [h]
  rcases hx₂ with rfl | rfl | rfl | rfl
  · exact hstepX st
  · rw [toZeroEndHom_of]; cases st with
    | zero => simp [step, stepY]
    | one => dsimp only [step, stepY]; (split_ifs; simp)
    | elem r k c =>
      dsimp only [step, stepY]
      split_ifs with h1 _ h2 _ _
      · exact ⟨by simp, by simp⟩
      · exact ⟨by simp, by simp⟩
      · exact ⟨by simp, by simp⟩
      · exact ⟨by simp, by simp⟩
      · constructor <;> intro heq <;> cases heq; exact h2 ⟨rfl, rfl⟩
      · exact ⟨by simp, by simp⟩
  · rw [toZeroEndHom_of]; cases st with
    | zero => simp [step, stepZ]
    | one => dsimp only [step, stepZ]; (split_ifs; simp)
    | elem r k c =>
      dsimp only [step, stepZ]
      split_ifs with h1 _ _ _ _
      · exact ⟨by simp, by simp⟩
      · exact ⟨by simp, by simp⟩
      · exact ⟨by simp, by simp⟩
      · exact ⟨by simp, by simp⟩
      · constructor <;> intro heq <;> cases heq; exact h1 ⟨rfl, rfl⟩
      · exact ⟨by simp, by simp⟩
  · rw [toZeroEndHom_mul_apply, toZeroEndHom_of, toZeroEndHom_of]; exact hstepX (step n st .t)

private lemma biIdealWitness_mul_mem {n : ℕ} {a b : BiIdealSemigroup n}
    (ha : a ∈ biIdealWitness n) (hb : b ∈ biIdealWitness n) : a * b ∈ biIdealWitness n :=
  (biIdealWitness n).mul_mem ha hb

private lemma powX_mem_biIdealWitness (n m : ℕ) : powX n m ∈ biIdealWitness n := by
  have hx : biIdealOf n .x ∈ biIdealWitness n := BiIdeal.subset_span _ (Or.inl rfl)
  induction m with
  | zero => exact hx
  | succ m ih => rw [powX_succ]; exact biIdealWitness_mul_mem ih hx

private lemma t_powX_mem_biIdealWitness (n m : ℕ) :
    biIdealOf n .t * powX n m ∈ biIdealWitness n := by
  have htx : biIdealOf n .t * biIdealOf n .x ∈ biIdealWitness n :=
    BiIdeal.subset_span _ (Or.inr (Or.inr (Or.inr rfl)))
  cases m with
  | zero => exact htx
  | succ m =>
    rw [powX_succ_left, ← mul_assoc]
    exact biIdealWitness_mul_mem htx (powX_mem_biIdealWitness n m)

private lemma addCol_mem_biIdealWitness {n : ℕ} {a : BiIdealSemigroup n}
    (ha : a ∈ biIdealWitness n) (c : Fin 3) : addCol n a c ∈ biIdealWitness n := by
  have hy : biIdealOf n .y ∈ biIdealWitness n := BiIdeal.subset_span _ (Or.inr (Or.inl rfl))
  have hz : biIdealOf n .z ∈ biIdealWitness n :=
    BiIdeal.subset_span _ (Or.inr (Or.inr (Or.inl rfl)))
  rcases fin3_cases c with rfl | rfl | rfl
  · exact ha
  · simpa [addCol] using biIdealWitness_mul_mem ha hy
  · simpa [addCol] using biIdealWitness_mul_mem (biIdealWitness_mul_mem ha hy) hz

private lemma exists_mul_of_span_eq {n : ℕ} {x₁ x₂ s : BiIdealSemigroup n}
    (u : WithOne (BiIdealSemigroup n)) (h : (x₁ : WithOne (BiIdealSemigroup n)) * u * x₂ = s) :
    (∃ a, s = x₁ * a) ∧ (∃ b, s = b * x₂) := by
  cases u with
  | one =>
    rw [mul_one, ← WithOne.coe_mul, WithOne.coe_inj] at h
    exact ⟨⟨x₂, h.symm⟩, ⟨x₁, h.symm⟩⟩
  | coe w =>
    rw [← WithOne.coe_mul, ← WithOne.coe_mul, WithOne.coe_inj] at h
    exact ⟨⟨w * x₂, by simpa [mul_assoc] using h.symm⟩, ⟨x₁ * w, h.symm⟩⟩

/-- Exact characterization of $B = S \setminus \{t, zt, ty, yzt, tyz\}$ for $n \ge 2$. -/
theorem mem_biIdealWitness_iff_not_mem_excluded {n : ℕ} (hn : 2 ≤ n)
    {s : BiIdealSemigroup n} :
    s ∈ biIdealWitness n ↔ s ∉ biIdealExcluded n := by
  have h0n : 0 < n - 1 := by omega
  have hy : biIdealOf n .y ∈ biIdealWitness n := BiIdeal.subset_span _ (Or.inr (Or.inl rfl))
  have hz : biIdealOf n .z ∈ biIdealWitness n :=
    BiIdeal.subset_span _ (Or.inr (Or.inr (Or.inl rfl)))
  constructor
  · intro hb hs
    have htx_one : (toZeroEndHom hn (biIdealOf n .t * biIdealOf n .x)).1.unop .one =
        if h : 1 < n - 1 then .elem 3 ⟨1, h⟩ 0 else .zero := by
      rw [toZeroEndHom_mul_apply, toZeroEndHom_of, toZeroEndHom_of]; simp [step, stepT, stepX, h0n]
    have hnotR3 : ∀ c : Fin 3, (toZeroEndHom hn s).1.unop .one ≠ .elem 3 ⟨0, h0n⟩ c := fun c hc ↦ by
      rcases mem_biIdealWitness_iff.mp hb with hX | ⟨x₁, hx₁, u, _, _, hxb⟩
      · rcases hX with rfl | rfl | rfl | rfl
        · simp [toZeroEndHom_of, step, stepX, h0n] at hc
        · simp [toZeroEndHom_of, step, stepY, h0n] at hc
        · simp [toZeroEndHom_of, step, stepZ, h0n] at hc
        · rw [htx_one] at hc; by_cases h1 : 1 < n - 1 <;> simp [h1] at hc
      · obtain ⟨⟨tail, rfl⟩, _⟩ := exists_mul_of_span_eq u hxb
        rw [toZeroEndHom_mul_apply] at hc
        rcases hx₁ with rfl | rfl | rfl | rfl
        · rw [show (toZeroEndHom hn (biIdealOf n .x)).1.unop .one = .elem 0 ⟨0, h0n⟩ 0 by
            simp [toZeroEndHom_of, step, stepX, h0n]] at hc
          exact absurd (toZeroEndHom_elem_row_k_mono hn tail hc).1 (by decide)
        · rw [show (toZeroEndHom hn (biIdealOf n .y)).1.unop .one = .elem 1 ⟨0, h0n⟩ 0 by
            simp [toZeroEndHom_of, step, stepY, h0n]] at hc
          exact absurd (toZeroEndHom_elem_row_k_mono hn tail hc).1 (by decide)
        · rw [show (toZeroEndHom hn (biIdealOf n .z)).1.unop .one = .elem 2 ⟨0, h0n⟩ 0 by
            simp [toZeroEndHom_of, step, stepZ, h0n]] at hc
          exact absurd (toZeroEndHom_elem_row_k_mono hn tail hc).1 (by decide)
        · rw [htx_one] at hc; split_ifs at hc
          · have hk := (toZeroEndHom_elem_row_k_mono hn tail hc).2; dsimp at hk; omega
          · rw [(toZeroEndHom hn tail).2] at hc; cases hc
    have hnot12 : (toZeroEndHom hn s).1.unop .one ≠ .elem 1 ⟨0, h0n⟩ 2 ∧
        (toZeroEndHom hn s).1.unop .one ≠ .elem 2 ⟨0, h0n⟩ 1 := by
      rcases mem_biIdealWitness_iff.mp hb with hX | ⟨_, _, u, x₂, hx₂, hxb⟩
      · exact toZeroEndHom_genSet_ne_yzt_zt hn h0n hX .one
      · obtain ⟨_, ⟨hd, rfl⟩⟩ := exists_mul_of_span_eq u hxb
        rw [toZeroEndHom_mul_apply]; exact toZeroEndHom_genSet_ne_yzt_zt hn h0n hx₂ _
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact hnotR3 0 (by simp [toZeroEndHom_of, step, stepT, h0n])
    · exact hnot12.2 (by
        rw [toZeroEndHom_mul_apply, toZeroEndHom_of, toZeroEndHom_of]
        simp [step, stepZ, stepT, h0n])
    · exact hnotR3 1 (by
        rw [toZeroEndHom_mul_apply, toZeroEndHom_of, toZeroEndHom_of]
        simp [step, stepT, stepY, h0n])
    · exact hnot12.1 (by
        rw [toZeroEndHom_mul_apply, toZeroEndHom_mul_apply, toZeroEndHom_of, toZeroEndHom_of,
          toZeroEndHom_of]; simp [step, stepY, stepZ, stepT, h0n])
    · exact hnotR3 2 (by
        rw [toZeroEndHom_mul_apply, toZeroEndHom_mul_apply, toZeroEndHom_of, toZeroEndHom_of,
          toZeroEndHom_of]; simp [step, stepT, stepY, stepZ, h0n])
  · intro hs
    obtain ⟨u, rfl⟩ := exists_ofNF hn s
    cases u with
    | none => simpa [ofNF, rel_yy] using biIdealWitness_mul_mem hy hy
    | some p =>
      rcases p with ⟨r, k, c⟩
      rcases fin4_cases r with rfl | rfl | rfl | rfl
      · simpa [ofNF, ofElem] using addCol_mem_biIdealWitness (powX_mem_biIdealWitness n k.1) c
      · by_cases hk0 : k.1 = 0
        · obtain rfl : k = ⟨0, h0n⟩ := Fin.ext hk0
          rcases fin3_cases c with rfl | rfl | rfl
          · simpa [ofNF, ofElem] using hy
          · simpa [ofNF, ofElem] using biIdealWitness_mul_mem hy hz
          · exact False.elim (hs (by simp [ofNF, ofElem, biIdealExcluded]))
        · have hb : biIdealOf n .y * biIdealOf n .z * biIdealOf n .t * powX n (k.1 - 1) ∈
              biIdealWitness n := by
            rw [mul_assoc, mul_assoc]
            exact biIdealWitness_mul_mem hy (biIdealWitness_mul_mem hz
              (t_powX_mem_biIdealWitness n (k.1 - 1)))
          simpa [ofNF, ofElem, hk0] using addCol_mem_biIdealWitness hb c
      · by_cases hk0 : k.1 = 0
        · obtain rfl : k = ⟨0, h0n⟩ := Fin.ext hk0
          rcases fin3_cases c with rfl | rfl | rfl
          · simpa [ofNF, ofElem] using hz
          · exact False.elim (hs (by simp [ofNF, ofElem, biIdealExcluded]))
          · simpa [ofNF, ofElem] using BiIdeal.mul_mul_mem (biIdealWitness n) (biIdealOf n .t) hz hy
        · have hb : biIdealOf n .z * biIdealOf n .t * powX n (k.1 - 1) ∈ biIdealWitness n := by
            rw [mul_assoc]; exact biIdealWitness_mul_mem hz (t_powX_mem_biIdealWitness n (k.1 - 1))
          simpa [ofNF, ofElem, hk0] using addCol_mem_biIdealWitness hb c
      · by_cases hk0 : k.1 = 0
        · obtain rfl : k = ⟨0, h0n⟩ := Fin.ext hk0
          exfalso; apply hs
          rcases fin3_cases c with rfl | rfl | rfl <;> simp [ofNF, ofElem, addCol, biIdealExcluded]
        · simpa [ofNF, ofElem, hk0] using
            addCol_mem_biIdealWitness (t_powX_mem_biIdealWitness n (k.1 - 1)) c

/-- The singleton zero ideal $\{0\}$ of `BiIdealSemigroup n`. -/
def zeroIdeal (n : ℕ) : TwoSidedIdeal (BiIdealSemigroup n) where
  carrier := {0}
  mul_mem' := by rintro a b rfl _; simp
  mul_left_mem' := by rintro s a rfl; simp
  mul_right_mem' := by rintro a s rfl; simp

/-- The zero ideal $\{0\}$ is completely simple. -/
theorem isCompletelySimple_zeroIdeal (n : ℕ) : IsCompletelySimple (zeroIdeal n) :=
  ⟨⟨⟨0, rfl⟩⟩, isSimple_iff_forall_exists_mul_mul.mpr fun a b ↦
      ⟨a, a, Subtype.ext (by simp [show a.1 = 0 from a.2, show b.1 = 0 from b.2])⟩,
    ⟨0, rfl⟩, Subtype.ext (zero_mul 0), fun f _ _ _ ↦ Subtype.ext f.2⟩

/-- The zero ideal $\{0\}$ is the kernel of `BiIdealSemigroup n`. -/
theorem isKernel_zeroIdeal (n : ℕ) : IsKernel (BiIdealSemigroup n) (zeroIdeal n) :=
  twoSidedIdeal_isKernel_of_isCompletelySimple (isCompletelySimple_zeroIdeal n)

private def nextColGen {n : ℕ} (r : Fin 4) (k : Fin (n - 1)) (c : Fin 3) : BiIdealGen :=
  if r.1 = 1 ∧ k.1 = 0 then (if c.1 = 0 then .z else if c.1 = 1 then .t else .y)
  else if r.1 = 2 ∧ k.1 = 0 then (if c.1 = 0 then .t else if c.1 = 1 then .y else .z)
  else (if c.1 = 0 then .y else if c.1 = 1 then .z else .t)

private lemma ofElem_mul_nextCol {n : ℕ} (hn : 2 ≤ n) (r : Fin 4) (k : Fin (n - 1))
    (c : Fin 3) :
    ofElem n r k c * biIdealOf n (nextColGen r k c) = ofElem n r k (c + 1) := by
  rw [eq_iff_toZeroEndHom_one hn, toZeroEndHom_mul_apply, toZeroEndHom_ofElem,
    toZeroEndHom_ofElem, toZeroEndHom_of]
  fin_cases r <;> fin_cases c <;> by_cases hk0 : k.1 = 0 <;>
    simp [nextColGen, step, stepY, stepZ, stepT, hk0]

private lemma greenRLE_ofElem_same {n : ℕ} (hn : 2 ≤ n) (r : Fin 4) (k : Fin (n - 1))
    (c₁ c₂ : Fin 3) :
    GreenRLE (ofElem n r k c₁) (ofElem n r k c₂) := by
  have hstep : ∀ c : Fin 3, GreenRLE (ofElem n r k (c + 1)) (ofElem n r k c) := fun c ↦
    greenRLE_iff.mpr ⟨(biIdealOf n (nextColGen r k c) : BiIdealSemigroup n),
      by rw [← WithOne.coe_mul, ofElem_mul_nextCol hn]⟩
  have h0 := hstep 0; have h1 := hstep 1; have h2 := hstep 2
  fin_cases c₁ <;> fin_cases c₂
  · exact GreenRLE.refl _
  · exact h2.trans h1
  · exact h2
  · exact h0
  · exact GreenRLE.refl _
  · exact h0.trans h2
  · exact h1.trans h0
  · exact h1
  · exact GreenRLE.refl _

private def exitCol {n : ℕ} (r : Fin 4) (k : Fin (n - 1)) : Fin 3 :=
  if r.1 = 1 ∧ k.1 = 0 then 2 else if r.1 = 2 ∧ k.1 = 0 then 1 else 0

private lemma ofElem_mul_x_step {n : ℕ} (hn : 2 ≤ n) (r : Fin 4) (k : Fin (n - 1))
    (hk : k.1 + 1 < n - 1) :
    ofElem n r k (exitCol r k) * biIdealOf n .x = ofElem n r ⟨k.1 + 1, hk⟩ 0 := by
  rw [eq_iff_toZeroEndHom_one hn, toZeroEndHom_mul_apply, toZeroEndHom_ofElem,
    toZeroEndHom_ofElem, toZeroEndHom_of]
  by_cases hk0 : k.1 = 0
  · fin_cases r <;> simp [exitCol, step, stepX, hk0, show 1 < n - 1 by omega]
  · fin_cases r <;> simp [exitCol, step, stepX, hk0, hk]

private lemma greenRLE_ofElem_of_le {n : ℕ} (hn : 2 ≤ n) (r : Fin 4)
    {k₁ k₂ : Fin (n - 1)} (hk : k₂.1 ≤ k₁.1) (c₁ c₂ : Fin 3) :
    GreenRLE (ofElem n r k₁ c₁) (ofElem n r k₂ c₂) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk; clear hk
  induction d generalizing k₁ c₁ with
  | zero => obtain rfl : k₁ = k₂ := Fin.ext (by omega); exact greenRLE_ofElem_same hn r k₁ c₁ c₂
  | succ d ih =>
    let km : Fin (n - 1) := ⟨k₂.1 + d, by have := k₁.isLt; omega⟩
    have hkm1 : km.1 + 1 < n - 1 := by have := k₁.isLt; dsimp [km]; omega
    have hstep : GreenRLE (ofElem n r k₁ 0) (ofElem n r km (exitCol r km)) := by
      have hk1 : k₁ = ⟨km.1 + 1, hkm1⟩ := Fin.ext (by dsimp [km]; omega)
      rw [hk1]
      exact greenRLE_iff.mpr ⟨(biIdealOf n .x : BiIdealSemigroup n),
        by rw [← WithOne.coe_mul, ofElem_mul_x_step hn r km hkm1]⟩
    exact (greenRLE_ofElem_same hn r k₁ c₁ 0).trans (hstep.trans (ih (k₁ := km) _ rfl))

/-- Characterization of Green's $\le_{\mathcal{R}}$ preorder on nonzero normal forms in
`BiIdealSemigroup n`. -/
theorem greenRLE_ofElem_iff {n : ℕ} (hn : 2 ≤ n) {r₁ r₂ : Fin 4}
    {k₁ k₂ : Fin (n - 1)} {c₁ c₂ : Fin 3} :
    GreenRLE (ofElem n r₁ k₁ c₁) (ofElem n r₂ k₂ c₂) ↔ r₁ = r₂ ∧ k₂.1 ≤ k₁.1 := by
  constructor
  · intro h; obtain ⟨u, hu⟩ := greenRLE_iff.mp h; cases u with
    | one =>
      rw [mul_one, WithOne.coe_inj, eq_iff_toZeroEndHom_one hn,
        toZeroEndHom_ofElem, toZeroEndHom_ofElem] at hu
      cases hu; exact ⟨rfl, le_rfl⟩
    | coe s =>
      rw [← WithOne.coe_mul, WithOne.coe_inj, eq_iff_toZeroEndHom_one hn,
        toZeroEndHom_mul_apply, toZeroEndHom_ofElem, toZeroEndHom_ofElem] at hu
      exact toZeroEndHom_elem_row_k_mono hn s hu
  · rintro ⟨rfl, hk⟩; exact greenRLE_ofElem_of_le hn r₁ hk c₁ c₂

/-- Zero is below every element of `BiIdealSemigroup n` in Green's $\le_{\mathcal{R}}$ order. -/
theorem greenRLE_zero_biIdeal (n : ℕ) (a : BiIdealSemigroup n) : GreenRLE 0 a :=
  greenRLE_iff.mpr ⟨(0 : BiIdealSemigroup n), by rw [← WithOne.coe_mul, mul_zero]⟩

/-- Only `0` satisfies `a ≤_R 0` in `BiIdealSemigroup n`. -/
theorem greenRLE_zero_iff_biIdeal {n : ℕ} {a : BiIdealSemigroup n} :
    GreenRLE a 0 ↔ a = 0 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact GreenRLE.refl 0⟩
  obtain ⟨u, hu⟩ := greenRLE_iff.mp h; cases u with
  | one => exact (WithOne.coe_inj.mp ((mul_one _).symm.trans hu)).symm
  | coe y =>
    have hm := WithOne.coe_inj.mp ((WithOne.coe_mul (0 : BiIdealSemigroup n) y).trans hu)
    rwa [zero_mul, eq_comm] at hm

/-- The $\mathcal{R}_S$-class $R_{k+1}, S_{k+1}, T_{k+1}, U_{k+1}$ ($r = 0,1,2,3$) of
Figure `\ref{fig:bi-ideal}`. -/
def biIdealRClassSet (n : ℕ) (r : Fin 4) (k : Fin (n - 1)) : Set (BiIdealSemigroup n) :=
  {ofElem n r k 0, ofElem n r k 1, ofElem n r k 2}

/-- Each block `biIdealRClassSet n r k` is an $\mathcal{R}_S$-class, and $\{0\}$ is a
singleton $\mathcal{R}_S$-class (`fig:bi-ideal`). -/
theorem fig_biIdeal_rClasses {n : ℕ} (hn : 2 ≤ n) :
    (∀ (r : Fin 4) (k : Fin (n - 1)),
      biIdealRClassSet n r k = greenRClass (ofElem n r k 0)) ∧
    ({0} : Set (BiIdealSemigroup n)) = greenRClass 0 := by
  refine ⟨fun r k ↦ Set.ext fun s ↦ ?_, Set.ext fun s ↦ ?_⟩
  · constructor
    · rintro (rfl | rfl | rfl)
      · exact GreenR.refl _
      · exact ⟨greenRLE_ofElem_same hn r k 1 0, greenRLE_ofElem_same hn r k 0 1⟩
      · exact ⟨greenRLE_ofElem_same hn r k 2 0, greenRLE_ofElem_same hn r k 0 2⟩
    · intro hs; obtain ⟨u, rfl⟩ := exists_ofNF hn s; cases u with
      | none =>
        have h0 := greenRLE_zero_iff_biIdeal.mp hs.2
        rw [eq_iff_toZeroEndHom_one hn, toZeroEndHom_ofElem, toZeroEndHom_zero] at h0; cases h0
      | some p =>
        rcases p with ⟨r', k', c'⟩
        have h1 := (greenRLE_ofElem_iff hn).mp hs.1; have h2 := (greenRLE_ofElem_iff hn).mp hs.2
        obtain rfl : r' = r := h1.1
        obtain rfl : k' = k := Fin.ext (le_antisymm h2.2 h1.2)
        rcases fin3_cases c' with rfl | rfl | rfl <;> simp [ofNF, biIdealRClassSet]
  · rw [mem_greenRClass_iff, Set.mem_singleton_iff]
    exact ⟨by rintro rfl; exact GreenR.refl 0, fun h ↦ greenRLE_zero_iff_biIdeal.mp h.1⟩

/-- Vertical chains and inter-row incomparability in Figure `\ref{fig:bi-ideal}`. -/
theorem fig_biIdeal_poset_order {n : ℕ} (hn : 2 ≤ n) :
    (∀ (r : Fin 4) (k : Fin (n - 1)) (c : Fin 3),
      GreenRLE (0 : BiIdealSemigroup n) (ofElem n r k c) ∧ ¬ GreenRLE (ofElem n r k c) 0) ∧
    (∀ (r : Fin 4) {k₁ k₂ : Fin (n - 1)} (c₁ c₂ : Fin 3), k₁.1 < k₂.1 →
      GreenRLE (ofElem n r k₂ c₂) (ofElem n r k₁ c₁) ∧
        ¬ GreenRLE (ofElem n r k₁ c₁) (ofElem n r k₂ c₂)) ∧
    (∀ {r₁ r₂ : Fin 4} (k₁ k₂ : Fin (n - 1)) (c₁ c₂ : Fin 3), r₁ ≠ r₂ →
      ¬ GreenRLE (ofElem n r₁ k₁ c₁) (ofElem n r₂ k₂ c₂)) := by
  refine ⟨fun r k c ↦ ⟨greenRLE_zero_biIdeal n _, fun h ↦ ?_⟩,
    fun r k₁ k₂ c₁ c₂ hk ↦ ⟨(greenRLE_ofElem_iff hn).mpr ⟨rfl, hk.le⟩, fun h ↦ ?_⟩,
    fun k₁ k₂ c₁ c₂ hne h ↦ hne ((greenRLE_ofElem_iff hn).mp h).1⟩
  · have h0 := greenRLE_zero_iff_biIdeal.mp h
    rw [eq_iff_toZeroEndHom_one hn, toZeroEndHom_ofElem, toZeroEndHom_zero] at h0; cases h0
  · exact absurd ((greenRLE_ofElem_iff hn).mp h).2 (by omega)

/-- For $n \ge 2$, the semigroup `BiIdealSemigroup n` has $\mathcal{R}$-height $n$. -/
theorem rHeight_biIdealSemigroup {n : ℕ} (hn : 2 ≤ n) :
    rHeight (BiIdealSemigroup n) = n := by
  refine le_antisymm ?_ ?_
  · have hnot : ¬ ((n + 1 : ℕ) : ℕ∞) ≤ rHeight (BiIdealSemigroup n) := by
      intro hle; obtain ⟨f, hf⟩ := le_rHeight_iff.mp hle
      have hf_ne : ∀ i : Fin n, f i.succ ≠ 0 := fun i h0 ↦
        (hf (Fin.succ_pos i)).2 (by rw [h0]; exact greenRLE_zero_biIdeal n _)
      have hex : ∀ i : Fin n, ∃ r k c, f i.succ = ofElem n r k c := fun i ↦ by
        obtain ⟨u, hu⟩ := exists_ofNF hn (f i.succ); cases u with
        | none => exact False.elim (hf_ne i hu)
        | some p => exact ⟨p.1, p.2.1, p.2.2, hu⟩
      choose r k c hmk using hex
      have hk_anti : StrictAnti k := fun i j hij ↦ by
        have hlt := hf (Fin.succ_lt_succ_iff.mpr hij)
        rw [hmk i, hmk j, greenRLE_ofElem_iff hn, greenRLE_ofElem_iff hn] at hlt
        exact Fin.lt_def.mpr (by omega)
      have hcard := Fintype.card_le_of_injective k hk_anti.injective
      simp only [Fintype.card_fin] at hcard; omega
    exact Order.le_of_lt_add_one (lt_of_not_ge hnot)
  · let f : Fin n → BiIdealSemigroup n := fun i ↦
      if hi : i.1 = 0 then 0 else ofElem n 0 ⟨(n - 1) - i.1, by omega⟩ 0
    refine le_rHeight_iff.mpr ⟨f, fun i j hij ↦ ?_⟩
    have hj : j.1 ≠ 0 := by have : i.1 < j.1 := hij; omega
    by_cases hi : i.1 = 0
    · simp only [f, hi, ↓reduceDIte, hj]; exact (fig_biIdeal_poset_order hn).1 0 _ 0
    · simp only [f, hi, ↓reduceDIte, hj]
      exact (fig_biIdeal_poset_order hn).2.1 0 0 0 (by
        change (n - 1) - j.1 < (n - 1) - i.1; have : i.1 < j.1 := hij; omega)

private lemma mul_addCol {n : ℕ} (a b : BiIdealSemigroup n) (c : Fin 3) :
    addCol n (a * b) c = a * addCol n b c := by
  rcases fin3_cases c with rfl | rfl | rfl <;> simp [addCol, mul_assoc]

private lemma toZeroEndHom_addCol_zero {n : ℕ} (hn : 2 ≤ n) (a : BiIdealSemigroup n)
    (st : State n) (ha : (toZeroEndHom hn a).1.unop st = .zero) (c : Fin 3) :
    (toZeroEndHom hn (addCol n a c)).1.unop st = .zero := by
  rcases fin3_cases c with rfl | rfl | rfl
  · exact ha
  · change (toZeroEndHom hn (a * biIdealOf n .y)).1.unop st = .zero
    rw [toZeroEndHom_mul_apply, ha]; exact (toZeroEndHom hn _).2
  · change (toZeroEndHom hn (a * biIdealOf n .y * biIdealOf n .z)).1.unop st = .zero
    rw [toZeroEndHom_mul_apply, toZeroEndHom_mul_apply, ha, (toZeroEndHom hn _).2]
    exact (toZeroEndHom hn _).2

private lemma toZeroEndHom_mul_zero_left {n : ℕ} (hn : 2 ≤ n) {a b : BiIdealSemigroup n}
    {st : State n} (ha : (toZeroEndHom hn a).1.unop st = .zero) :
    (toZeroEndHom hn (a * b)).1.unop st = .zero := by
  rw [toZeroEndHom_mul_apply, ha]; exact (toZeroEndHom hn b).2

private lemma toZeroEndHom_ofElem_zero_of_step {n : ℕ} (hn : 2 ≤ n) (r' : Fin 4)
    (k' : Fin (n - 1)) (c' : Fin 3) {st : State n}
    (hstep : (r' = 0 → stepX n st = .zero) ∧ (r' = 1 → stepY n st = .zero) ∧
      (r' = 2 → stepZ n st = .zero) ∧ (r' = 3 → stepT n st = .zero)) :
    (toZeroEndHom hn (ofElem n r' k' c')).1.unop st = .zero := by
  rcases fin4_cases r' with rfl | rfl | rfl | rfl
  · have hx0 : (toZeroEndHom hn (powX n k'.1)).1.unop st = .zero := by
      rw [toZeroEndHom_powX, Function.iterate_succ_apply, hstep.1 rfl, iterate_stepX_zero]
    simpa [ofElem] using toZeroEndHom_addCol_zero hn _ _ hx0 c'
  · have hy0 : (toZeroEndHom hn (biIdealOf n .y)).1.unop st = .zero := by
      rw [toZeroEndHom_of]; exact hstep.2.1 rfl
    by_cases hk0 : k'.1 = 0
    · rcases fin3_cases c' with rfl | rfl | rfl
      · rw [show ofElem n 1 k' 0 = biIdealOf n .y by simp [ofElem, hk0]]; exact hy0
      · rw [show ofElem n 1 k' 1 = biIdealOf n .y * biIdealOf n .z by simp [ofElem, hk0]]
        exact toZeroEndHom_mul_zero_left hn hy0
      · rw [show ofElem n 1 k' 2 = biIdealOf n .y * (biIdealOf n .z * biIdealOf n .t) by
          simp [ofElem, hk0, mul_assoc]]; exact toZeroEndHom_mul_zero_left hn hy0
    · simp only [ofElem, Fin.val_one, Nat.one_ne_zero, ↓reduceIte, hk0]
      rw [mul_assoc (biIdealOf n .y), mul_assoc (biIdealOf n .y), mul_addCol]
      exact toZeroEndHom_mul_zero_left hn hy0
  · have hz0 : (toZeroEndHom hn (biIdealOf n .z)).1.unop st = .zero := by
      rw [toZeroEndHom_of]; exact hstep.2.2.1 rfl
    by_cases hk0 : k'.1 = 0
    · rcases fin3_cases c' with rfl | rfl | rfl
      · rw [show ofElem n 2 k' 0 = biIdealOf n .z by simp [ofElem, hk0]]; exact hz0
      · rw [show ofElem n 2 k' 1 = biIdealOf n .z * biIdealOf n .t by simp [ofElem, hk0]]
        exact toZeroEndHom_mul_zero_left hn hz0
      · rw [show ofElem n 2 k' 2 = biIdealOf n .z * (biIdealOf n .t * biIdealOf n .y) by
          simp [ofElem, hk0, mul_assoc]]; exact toZeroEndHom_mul_zero_left hn hz0
    · simp only [ofElem, Fin.val_two, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
        ↓reduceIte, hk0]
      rw [mul_assoc (biIdealOf n .z), mul_addCol]; exact toZeroEndHom_mul_zero_left hn hz0
  · have ht0 : (toZeroEndHom hn (biIdealOf n .t)).1.unop st = .zero := by
      rw [toZeroEndHom_of]; exact hstep.2.2.2 rfl
    by_cases hk0 : k'.1 = 0
    · simpa [ofElem, hk0] using toZeroEndHom_addCol_zero hn _ _ ht0 c'
    · simp only [ofElem, show (3 : Fin 4).1 ≠ 0 by decide, show (3 : Fin 4).1 ≠ 1 by decide,
        show (3 : Fin 4).1 ≠ 2 by decide, ↓reduceIte, hk0, mul_addCol]
      exact toZeroEndHom_mul_zero_left hn ht0

private lemma addCol_powX_elem0_act_ne {n : ℕ} (hn : 2 ≤ n) {a : BiIdealSemigroup n}
    {k : Fin (n - 1)} {c₁ c₂ c' : Fin 3} (m : ℕ)
    (ha : (toZeroEndHom hn a).1.unop (.elem 0 k c₁) = .elem 0 k 0)
    (heq : (toZeroEndHom hn (addCol n (a * powX n m) c')).1.unop (.elem 0 k c₁) =
      .elem 0 k c₂) : False := by
  rw [mul_addCol, toZeroEndHom_mul_apply, ha] at heq
  have hp : (toZeroEndHom hn (powX n m)).1.unop (.elem 0 k 0) =
      if h : k.1 + (m + 1) < n - 1 then .elem 0 ⟨k.1 + (m + 1), h⟩ 0 else .zero := by
    rw [toZeroEndHom_powX]; exact iterate_stepX_elem_reg (m + 1) 0 k (Or.inl rfl)
  by_cases hk : k.1 + (m + 1) < n - 1
  · simp only [hk, ↓reduceDIte] at hp
    rw [toZeroEndHom_addCol hn _ (.elem 0 k 0) 0 ⟨k.1 + (m + 1), hk⟩ c' (Or.inl rfl) hp] at heq
    have hval := congrArg Fin.val (State.elem.inj heq).2.1; dsimp at hval; omega
  · simp only [hk, ↓reduceDIte] at hp; rw [toZeroEndHom_addCol_zero hn _ _ hp c'] at heq; cases heq

/-- Within row `0` at level `k`, no element of `biIdealWitness n` right-translates column `c₁`
back to a strictly smaller column `c₂`. -/
theorem ofElem_act_elem0_col12 {n : ℕ} (hn : 2 ≤ n) {u : BiIdealSemigroup n}
    (hu : u ∈ biIdealWitness n) {k : Fin (n - 1)} {c₁ c₂ : Fin 3} (hcol : c₂.1 < c₁.1)
    (heq : ofElem n 0 k c₁ * u = ofElem n 0 k c₂) : False := by
  have h0n : 0 < n - 1 := by omega
  have hc1_ne0 : c₁.1 ≠ 0 := by omega
  have hnot : u ∉ biIdealExcluded n := (mem_biIdealWitness_iff_not_mem_excluded hn).mp hu
  obtain ⟨v, rfl⟩ := exists_ofNF hn u
  rw [eq_iff_toZeroEndHom_one hn, toZeroEndHom_mul_apply, toZeroEndHom_ofElem,
    toZeroEndHom_ofElem] at heq
  cases v with
  | none => simp only [ofNF, toZeroEndHom_zero] at heq; cases heq
  | some p =>
    rcases p with ⟨r', k', c'⟩; dsimp only [ofNF] at heq
    rcases fin4_cases r' with rfl | rfl | rfl | rfl
    · rw [toZeroEndHom_ofElem_zero_of_step hn 0 k' c'
        ⟨fun _ ↦ by simp [stepX, hc1_ne0], fun h ↦ absurd h (by decide),
         fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩] at heq; cases heq
    · rw [toZeroEndHom_ofElem_zero_of_step hn 1 k' c'
        ⟨fun h ↦ absurd h (by decide), fun _ ↦ by simp [stepY, hc1_ne0],
         fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩] at heq; cases heq
    · by_cases hc1_2 : c₁.1 = 2
      · rw [toZeroEndHom_ofElem_zero_of_step hn 2 k' c'
          ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide),
           fun _ ↦ by simp [stepZ, hc1_2], fun h ↦ absurd h (by decide)⟩] at heq; cases heq
      · obtain rfl : c₁ = 1 := Fin.ext (by omega)
        by_cases hk0 : k'.1 = 0
        · obtain rfl : k' = ⟨0, h0n⟩ := Fin.ext hk0
          rcases fin3_cases c' with rfl | rfl | rfl
          · rw [show ofElem n 2 ⟨0, h0n⟩ 0 = biIdealOf n .z by simp [ofElem],
              toZeroEndHom_of] at heq
            suffices h : State.elem 0 k 2 = State.elem 0 k c₂ by cases h; simp at hcol
            simpa [step, stepZ] using heq
          · exact hnot (by simp [ofNF, ofElem, biIdealExcluded])
          · rw [show ofElem n 2 ⟨0, h0n⟩ 2 = biIdealOf n .z * biIdealOf n .t * biIdealOf n .y by
              simp [ofElem], toZeroEndHom_mul_apply, toZeroEndHom_mul_apply, toZeroEndHom_of,
              toZeroEndHom_of, toZeroEndHom_of] at heq
            suffices h : State.elem 0 k 1 = State.elem 0 k c₂ by cases h; simp at hcol
            simpa [step, stepZ, stepT, stepY] using heq
        · have hz1 : (toZeroEndHom hn (biIdealOf n .z * biIdealOf n .t)).1.unop (.elem 0 k 1) =
              .elem 0 k 0 := by
            rw [toZeroEndHom_mul_apply, toZeroEndHom_of, toZeroEndHom_of]; simp [step, stepZ, stepT]
          simp only [ofElem, Fin.val_two, show (2 : ℕ) ≠ 0 by decide,
            show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, hk0] at heq
          exact addCol_powX_elem0_act_ne hn (k'.1 - 1) hz1 heq
    · by_cases hc1_1 : c₁.1 = 1
      · rw [toZeroEndHom_ofElem_zero_of_step hn 3 k' c'
          ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide),
           fun h ↦ absurd h (by decide), fun _ ↦ by simp [stepT, hc1_1]⟩] at heq; cases heq
      · obtain rfl : c₁ = 2 := Fin.ext (by omega)
        by_cases hk0 : k'.1 = 0
        · obtain rfl : k' = ⟨0, h0n⟩ := Fin.ext hk0
          exact hnot (by rcases fin3_cases c' with rfl | rfl | rfl <;>
            simp [ofNF, ofElem, addCol, biIdealExcluded])
        · have ht1 : (toZeroEndHom hn (biIdealOf n .t)).1.unop (.elem 0 k 2) = .elem 0 k 0 := by
            rw [toZeroEndHom_of]; rfl
          simp only [ofElem, show (3 : Fin 4).1 ≠ 0 by decide, show (3 : Fin 4).1 ≠ 1 by decide,
            show (3 : Fin 4).1 ≠ 2 by decide, ↓reduceIte, hk0] at heq
          exact addCol_powX_elem0_act_ne hn (k'.1 - 1) ht1 heq

/-- Normal-form coordinates `(r, k, c)` determine `ofElem n r k c` injectively ($n \ge 2$). -/
theorem ofElem_inj {n : ℕ} (hn : 2 ≤ n) {r₁ r₂ : Fin 4} {k₁ k₂ : Fin (n - 1)}
    {c₁ c₂ : Fin 3} :
    ofElem n r₁ k₁ c₁ = ofElem n r₂ k₂ c₂ ↔ r₁ = r₂ ∧ k₁ = k₂ ∧ c₁ = c₂ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
  rw [eq_iff_toZeroEndHom_one hn, toZeroEndHom_ofElem, toZeroEndHom_ofElem] at h
  cases h; exact ⟨rfl, rfl, rfl⟩

/-- Every normal-form element `ofElem n r k c` is nonzero ($n \ge 2$). -/
theorem ofElem_ne_zero {n : ℕ} (hn : 2 ≤ n) (r : Fin 4) (k : Fin (n - 1)) (c : Fin 3) :
    ofElem n r k c ≠ 0 :=
  fun h0 ↦ ((fig_biIdeal_poset_order hn).1 r k c).2 (by rw [h0])

/-- Exhaustiveness of `ofElem`: every element of `BiIdealSemigroup n` is `0` or `ofElem n r k c`. -/
theorem exists_ofElem_or_zero {n : ℕ} (hn : 2 ≤ n) (s : BiIdealSemigroup n) :
    s = 0 ∨ ∃ r k c, s = ofElem n r k c := by
  obtain ⟨u, rfl⟩ := exists_ofNF hn s
  cases u with
  | none => exact Or.inl rfl
  | some p => exact Or.inr ⟨p.1, p.2.1, p.2.2, rfl⟩

/-- Zero belongs to `biIdealWitness n` (for instance via $y^2 = 0$). -/
theorem zero_mem_biIdealWitness (n : ℕ) : (0 : BiIdealSemigroup n) ∈ biIdealWitness n := by
  have hy : biIdealOf n .y ∈ biIdealWitness n := BiIdeal.subset_span _ (Or.inr (Or.inl rfl))
  simpa only [rel_yy] using biIdealWitness_mul_mem hy hy

/-- Stepping along row `0` from column `0` to `1` via right-multiplication by `y`. -/
theorem ofElem_zero_mul_y (n : ℕ) (k : Fin (n - 1)) :
    ofElem n 0 k 0 * biIdealOf n .y = ofElem n 0 k 1 := by
  simp [ofElem, addCol]

/-- Stepping along row `0` from column `1` to `2` via right-multiplication by `z`. -/
theorem ofElem_zero_mul_z (n : ℕ) (k : Fin (n - 1)) :
    ofElem n 0 k 1 * biIdealOf n .z = ofElem n 0 k 2 := by
  simp [ofElem, addCol, mul_assoc]

/-- Stepping from `(0, k, 2)` to `(0, k + 1, 0)` via right-multiplication by `t * x`. -/
theorem ofElem_zero_two_mul_tx {n : ℕ} (hn : 2 ≤ n) {k : Fin (n - 1)} (hk : k.1 + 1 < n - 1) :
    ofElem n 0 k 2 * (biIdealOf n .t * biIdealOf n .x) = ofElem n 0 ⟨k.1 + 1, hk⟩ 0 := by
  rw [← mul_assoc]
  have ht : ofElem n 0 k 2 * biIdealOf n .t = ofElem n 0 k 0 := by
    simp only [ofElem, Fin.val_zero, ↓reduceIte, addCol, Fin.val_two, show (2 : ℕ) ≠ 0 by decide,
      show (2 : ℕ) ≠ 1 by decide, mul_assoc, powX_mul_yzt_assoc]
  rw [ht]
  exact ofElem_mul_x_step hn 0 k hk

/-- Normal-form expressions at $k = 0$ in terms of the generators $x, y, z, t$. -/
theorem ofElem_k0_eq {n : ℕ} (h0n : 0 < n - 1) :
    ofElem n 0 ⟨0, h0n⟩ 0 = biIdealOf n .x ∧
      ofElem n 0 ⟨0, h0n⟩ 1 = biIdealOf n .x * biIdealOf n .y ∧
      ofElem n 0 ⟨0, h0n⟩ 2 = biIdealOf n .x * biIdealOf n .y * biIdealOf n .z ∧
      ofElem n 1 ⟨0, h0n⟩ 0 = biIdealOf n .y ∧
      ofElem n 1 ⟨0, h0n⟩ 1 = biIdealOf n .y * biIdealOf n .z ∧
      ofElem n 1 ⟨0, h0n⟩ 2 = biIdealOf n .y * biIdealOf n .z * biIdealOf n .t ∧
      ofElem n 2 ⟨0, h0n⟩ 0 = biIdealOf n .z ∧
      ofElem n 2 ⟨0, h0n⟩ 1 = biIdealOf n .z * biIdealOf n .t ∧
      ofElem n 2 ⟨0, h0n⟩ 2 = biIdealOf n .z * biIdealOf n .t * biIdealOf n .y ∧
      ofElem n 3 ⟨0, h0n⟩ 0 = biIdealOf n .t ∧
      ofElem n 3 ⟨0, h0n⟩ 1 = biIdealOf n .t * biIdealOf n .y ∧
      ofElem n 3 ⟨0, h0n⟩ 2 = biIdealOf n .t * biIdealOf n .y * biIdealOf n .z := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [ofElem, addCol, powX_zero]

end ThmBiIdeal

end Papers.arxiv_2204_03377
