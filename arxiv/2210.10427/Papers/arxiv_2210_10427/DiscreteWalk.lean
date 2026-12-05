module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oriane Blondel, "A note on the antisymmetry
   in the speed of a random walk in reversible dynamic random environment", arXiv:2210.10427,
   https://arxiv.org/abs/2210.10427, DOI: https://doi.org/10.1214/23-ecp514. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2210_10427.Environments

import Mathlib.Probability.IdentDistribIndep

/-!
# Discrete-Time ε-Random Walk: Construction, Backward Walk, Non-Crossing, and Translation Invariance

This module formalizes the discrete-time `ε`-random walk `(X^{x,ε}_n)_{n ∈ ℕ}` from
`arxiv-2210.10427` (Section 2.2 and Section 3), including the arrow field
`A^ε_{x,n}`, parity conservation, spatial shift invariance `X^{x,ε} - x =^{(d)} X^{0,ε}`, the
coupled backward walk `\widehat{X}`, and the deterministic non-crossing lemma
`(\widehat{X}_0 - X_0)(\widehat{X}_N - X_N) ≥ 0`.

## Main declarations

- `Papers.«arxiv-2210.10427».discreteDir`,
  `Papers.«arxiv-2210.10427».discreteArrow`,
  `Papers.«arxiv-2210.10427».walkOfArrows`,
  `Papers.«arxiv-2210.10427».discreteWalk`,
  `Papers.«arxiv-2210.10427».discreteWalkDet`: discrete jump direction, local arrow field
  `A^ε_{x,n}`, deterministic trajectory of an arrow field, and the discrete-time `ε`-random walk.
- `Papers.«arxiv-2210.10427».even_discreteWalk_sub`,
  `Papers.«arxiv-2210.10427».identDistrib_discreteWalk_sub`: parity conservation and shift
  invariance `X^{x,ε} - x =^{(d)} X^{0,ε}`.
- `Papers.«arxiv-2210.10427».backwardWalkFromEnd`,
  `Papers.«arxiv-2210.10427».backwardWalk`,
  `Papers.«arxiv-2210.10427».even_backwardWalk_sub`: the coupled backward walk `\widehat{X}`
  started from `x` at terminal time `N`.
- `Papers.«arxiv-2210.10427».noncrossing_walkOfArrows`: deterministic non-crossing property
  `(\widehat{X}_0 - X_0)(\widehat{X}_N - X_N) ≥ 0` under same initial parity.

## Source correspondence

- `antisymmetry.tex`:
  - Section 2.2 (L139–L155): `discreteDir`, `discreteArrow`, `discreteWalk`,
    `even_discreteWalk_sub`, `identDistrib_discreteWalk_sub` (using the intended spatial site `y`
    in `y + A^ε_{y,n}` at L152).
  - Backward walk construction (L187–L191): `backwardWalkFromEnd`, `backwardWalk`.
  - Lemma 2 (L205–L214): `noncrossing_walkOfArrows`.
-/

@[expose] public section

namespace Papers.arxiv_2210_10427

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

/-! ### Arrow rules and deterministic trajectory helper lemmas -/

section DeterministicArrows

/-- Jump direction in `{-1, 1}` prescribed by bias `ε`, local occupation `b : Bool`, and
uniform draw `u : ℝ`. Returns `1` iff `(b = true ∧ u ≤ 1/2 + ε) ∨ (b = false ∧ u ≤ 1/2 - ε)`, and
`-1` otherwise. -/
noncomputable def discreteDir (ε : ℝ) (b : Bool) (u : ℝ) : ℤ :=
  match b with
  | true => @ite ℤ (u ≤ 1 / 2 + ε) (Classical.propDecidable _) 1 (-1)
  | false => @ite ℤ (u ≤ 1 / 2 - ε) (Classical.propDecidable _) 1 (-1)

/-- Definitional expansion of `discreteDir`. -/
theorem discreteDir_def (ε : ℝ) (b : Bool) (u : ℝ) :
    discreteDir ε b u =
      match b with
      | true => @ite ℤ (u ≤ 1 / 2 + ε) (Classical.propDecidable _) 1 (-1)
      | false => @ite ℤ (u ≤ 1 / 2 - ε) (Classical.propDecidable _) 1 (-1) := rfl

/-- Jump direction of `discreteDir` on an occupied site (`true`). -/
@[simp, grind =]
theorem discreteDir_true (ε : ℝ) (u : ℝ) :
    discreteDir ε true u = @ite ℤ (u ≤ 1 / 2 + ε) (Classical.propDecidable _) 1 (-1) := rfl

/-- Jump direction of `discreteDir` on an empty site (`false`). -/
@[simp, grind =]
theorem discreteDir_false (ε : ℝ) (u : ℝ) :
    discreteDir ε false u = @ite ℤ (u ≤ 1 / 2 - ε) (Classical.propDecidable _) 1 (-1) := rfl

/-- Every jump direction lies in `{-1, 1}`. -/
theorem discreteDir_mem_pair (ε : ℝ) (b : Bool) (u : ℝ) :
    discreteDir ε b u = 1 ∨ discreteDir ε b u = -1 := by
  cases b
  · rw [discreteDir_false]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rw [discreteDir_true]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- Joint measurability of `discreteDir ε` as a map `Bool × ℝ → ℤ`. -/
@[fun_prop]
theorem measurable_discreteDir_uncurry (ε : ℝ) :
    Measurable (fun p : Bool × ℝ ↦ discreteDir ε p.1 p.2) := by
  have h1 : MeasurableSet {u : ℝ | u ≤ 1 / 2 + ε} := measurableSet_Iic
  have h0 : MeasurableSet {u : ℝ | u ≤ 1 / 2 - ε} := measurableSet_Iic
  refine measurable_to_countable' fun z ↦ ?_
  let S : Set (Bool × ℝ) := ({true} ×ˢ {u : ℝ | u ≤ 1 / 2 + ε}) ∪
      ({false} ×ˢ {u : ℝ | u ≤ 1 / 2 - ε})
  have hS : MeasurableSet S :=
    ((measurableSet_singleton true).prod h1).union ((measurableSet_singleton false).prod h0)
  have hf : (fun p : Bool × ℝ ↦ discreteDir ε p.1 p.2) =
      Set.piecewise S (fun _ ↦ (1 : ℤ)) (fun _ ↦ (-1 : ℤ)) := by
    ext ⟨b, u⟩
    cases b
    · by_cases hu : u ≤ 1 / 2 - ε
      · have hmem : (false, u) ∈ S := Or.inr ⟨rfl, hu⟩
        rw [discreteDir_false, Set.piecewise_eq_of_mem _ _ _ hmem,
          ite_eq_left_of_eq_true _ _ (eq_true hu)]
      · have hmem : (false, u) ∉ S := fun h ↦ by
          rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact Bool.false_ne_true h1
          · exact hu h2
        rw [discreteDir_false, Set.piecewise_eq_of_notMem _ _ _ hmem,
          ite_eq_right_of_eq_false _ _ (eq_false hu)]
    · by_cases hu : u ≤ 1 / 2 + ε
      · have hmem : (true, u) ∈ S := Or.inl ⟨rfl, hu⟩
        rw [discreteDir_true, Set.piecewise_eq_of_mem _ _ _ hmem,
          ite_eq_left_of_eq_true _ _ (eq_true hu)]
      · have hmem : (true, u) ∉ S := fun h ↦ by
          rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hu h2
          · exact Bool.false_ne_true h1.symm
        rw [discreteDir_true, Set.piecewise_eq_of_notMem _ _ _ hmem,
          ite_eq_right_of_eq_false _ _ (eq_false hu)]
  rw [hf]
  exact (Measurable.piecewise hS measurable_const measurable_const) (measurableSet_singleton z)

/-- Measurability of `discreteDir ε b` in `u : ℝ`. -/
@[fun_prop]
theorem measurable_discreteDir (ε : ℝ) (b : Bool) : Measurable (discreteDir ε b) :=
  (measurable_discreteDir_uncurry ε).comp (measurable_const.prodMk measurable_id)

/-- Negating `discreteDir ε b u` reflects `(ε, u)` to `(-ε, 1 - u)` away from the threshold
points `1 / 2 ± ε`. -/
theorem neg_discreteDir_eq (ε : ℝ) (b : Bool) {u : ℝ} (h1 : u ≠ 1 / 2 + ε) (h2 : u ≠ 1 / 2 - ε) :
    -discreteDir ε b u = discreteDir (-ε) b (1 - u) := by
  cases b
  · rw [discreteDir_false, discreteDir_false]
    by_cases hu : u ≤ 1 / 2 - ε
    · have hnot : ¬ (1 - u ≤ 1 / 2 - (-ε)) := fun hle ↦ h2 (by linarith)
      rw [ite_eq_left_of_eq_true _ _ (eq_true hu), ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    · have hle : 1 - u ≤ 1 / 2 - (-ε) := by linarith
      rw [ite_eq_right_of_eq_false _ _ (eq_false hu),
        ite_eq_left_of_eq_true _ _ (eq_true hle), neg_neg]
  · rw [discreteDir_true, discreteDir_true]
    by_cases hu : u ≤ 1 / 2 + ε
    · have hnot : ¬ (1 - u ≤ 1 / 2 + (-ε)) := fun hle ↦ h1 (by linarith)
      rw [ite_eq_left_of_eq_true _ _ (eq_true hu), ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    · have hle : 1 - u ≤ 1 / 2 + (-ε) := by linarith
      rw [ite_eq_right_of_eq_false _ _ (eq_false hu),
        ite_eq_left_of_eq_true _ _ (eq_true hle), neg_neg]

/-- Forward discrete trajectory started at `x : ℤ` generated by an arrow field
`A : ℤ → ℕ → ℤ`. -/
def walkOfArrows (A : ℤ → ℕ → ℤ) (x : ℤ) : ℕ → ℤ
  | 0 => x
  | n + 1 => walkOfArrows A x n + A (walkOfArrows A x n) n

/-- Definitional expansion of `walkOfArrows`. -/
theorem walkOfArrows_def (A : ℤ → ℕ → ℤ) (x : ℤ) :
    walkOfArrows A x = fun n ↦ match n with
      | 0 => x
      | k + 1 => walkOfArrows A x k + A (walkOfArrows A x k) k := by
  ext n
  cases n <;> rfl

/-- Initial position of `walkOfArrows`. -/
@[simp, grind =]
theorem walkOfArrows_zero (A : ℤ → ℕ → ℤ) (x : ℤ) : walkOfArrows A x 0 = x := rfl

/-- One-step recursion of `walkOfArrows`. -/
@[simp, grind =]
theorem walkOfArrows_succ (A : ℤ → ℕ → ℤ) (x : ℤ) (n : ℕ) :
    walkOfArrows A x (n + 1) = walkOfArrows A x n + A (walkOfArrows A x n) n := rfl

/-- Parity invariant for nearest-neighbor walks: `walkOfArrows A x n` has the same parity as
`(n : ℤ) + x`. -/
theorem even_walkOfArrows_sub {A : ℤ → ℕ → ℤ} (hA : ∀ y k, A y k = 1 ∨ A y k = -1)
    (x : ℤ) (n : ℕ) : Even (walkOfArrows A x n - ((n : ℤ) + x)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [walkOfArrows_succ, Nat.cast_succ]
    have hsub : walkOfArrows A x n + A (walkOfArrows A x n) n - ((n : ℤ) + 1 + x) =
        (walkOfArrows A x n - ((n : ℤ) + x)) + (A (walkOfArrows A x n) n - 1) := by ring
    rw [hsub]
    refine ih.add ?_
    rcases hA (walkOfArrows A x n) n with h | h <;> rw [h]
    · exact ⟨0, by ring⟩
    · exact ⟨-1, by ring⟩

/-- Spatial shift covariance of `walkOfArrows`: subtracting the starting site `x` shifts the arrow
field by `x`. -/
theorem walkOfArrows_shift (A : ℤ → ℕ → ℤ) (x : ℤ) (n : ℕ) :
    walkOfArrows A x n - x = walkOfArrows (fun y k ↦ A (y + x) k) 0 n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [walkOfArrows_succ, walkOfArrows_succ, ← ih]
    have heq : walkOfArrows A x n - x + x = walkOfArrows A x n := sub_add_cancel _ _
    rw [heq]
    ring

/-- Spatial mirror covariance of `walkOfArrows`: negating the starting site `x` and reflecting
`y ↦ -y` and `A ↦ -A` negates the entire trajectory. -/
theorem walkOfArrows_neg (A : ℤ → ℕ → ℤ) (x : ℤ) (n : ℕ) :
    walkOfArrows (fun y k ↦ -A (-y) k) (-x) n = -walkOfArrows A x n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [walkOfArrows_succ, ih, neg_neg]
    ring

/-- Backward trajectory `m ↦ \widehat{X}_{N - m}` indexed by backward steps `m : ℕ` from
terminal position `x` at time `N`. -/
def backwardWalkFromEnd (A : ℤ → ℕ → ℤ) (N : ℕ) (x : ℤ) : ℕ → ℤ
  | 0 => x
  | m + 1 => backwardWalkFromEnd A N x m - A (backwardWalkFromEnd A N x m) (N - m)

/-- Definitional expansion of `backwardWalkFromEnd`. -/
theorem backwardWalkFromEnd_def (A : ℤ → ℕ → ℤ) (N : ℕ) (x : ℤ) :
    backwardWalkFromEnd A N x = fun m ↦ match m with
      | 0 => x
      | k + 1 => backwardWalkFromEnd A N x k - A (backwardWalkFromEnd A N x k) (N - k) := by
  ext m
  cases m <;> rfl

/-- Terminal value (`m = 0` steps back from `N`) of `backwardWalkFromEnd`. -/
@[simp, grind =]
theorem backwardWalkFromEnd_zero (A : ℤ → ℕ → ℤ) (N : ℕ) (x : ℤ) :
    backwardWalkFromEnd A N x 0 = x := rfl

/-- Backward recursion step of `backwardWalkFromEnd`. -/
@[simp, grind =]
theorem backwardWalkFromEnd_succ (A : ℤ → ℕ → ℤ) (N : ℕ) (x : ℤ) (m : ℕ) :
    backwardWalkFromEnd A N x (m + 1) =
      backwardWalkFromEnd A N x m - A (backwardWalkFromEnd A N x m) (N - m) := rfl

/-- Parity invariant for `backwardWalkFromEnd`: after `m` steps backward from `x`, the position
has the parity of `x + m`. -/
theorem even_backwardWalkFromEnd_sub {A : ℤ → ℕ → ℤ} (hA : ∀ y k, A y k = 1 ∨ A y k = -1)
    (N : ℕ) (x : ℤ) (m : ℕ) : Even (backwardWalkFromEnd A N x m - (x + m)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [backwardWalkFromEnd_succ, Nat.cast_succ]
    have hsub : backwardWalkFromEnd A N x m - A (backwardWalkFromEnd A N x m) (N - m) -
          (x + ((m : ℤ) + 1)) =
        (backwardWalkFromEnd A N x m - (x + m)) -
          (A (backwardWalkFromEnd A N x m) (N - m) + 1) := by
      ring
    rw [hsub]
    refine ih.sub ?_
    rcases hA (backwardWalkFromEnd A N x m) (N - m) with h | h <;> rw [h]
    · exact ⟨1, by ring⟩
    · exact ⟨0, by ring⟩

private lemma backwardWalkFromEnd_neg {A : ℤ → ℕ → ℤ} (N : ℕ) (x : ℤ) (m : ℕ) :
    backwardWalkFromEnd (fun y k ↦ -A (-y) k) N (-x) m = -backwardWalkFromEnd A N x m := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [backwardWalkFromEnd_succ, ih, neg_neg]
    ring

private lemma noncrossing_walkOfArrows_gt {A : ℤ → ℕ → ℤ} (hA : ∀ y k, A y k = 1 ∨ A y k = -1)
    (N : ℕ) {x₀ x₁ : ℤ} (hx : Even (backwardWalkFromEnd A N x₁ N - walkOfArrows A x₀ 0))
    (hgt : walkOfArrows A x₀ N < x₁) :
    walkOfArrows A x₀ 0 ≤ backwardWalkFromEnd A N x₁ N := by
  let bwd : ℕ → ℤ := fun k ↦ backwardWalkFromEnd A N x₁ (N - k)
  let fwd : ℕ → ℤ := walkOfArrows A x₀
  have hstep : ∀ k, k < N →
      bwd k = bwd (k + 1) - A (bwd (k + 1)) (k + 1) := by
    intro k hk
    have hsub : N - k = N - (k + 1) + 1 := by omega
    have hsub2 : N - (N - (k + 1)) = k + 1 := by omega
    simp only [bwd, hsub, backwardWalkFromEnd_succ, hsub2]
  have heven : ∀ k ≤ N, Even (bwd k - fwd k) := by
    intro k hk
    have h0 : Even (bwd 0 - fwd 0) := hx
    clear hgt hx
    induction k with
    | zero => exact h0
    | succ k ih =>
      have hk' : k < N := hk
      have ihk := ih hk'.le
      have heqb : bwd (k + 1) = bwd k + A (bwd (k + 1)) (k + 1) := by
        linarith [hstep k hk']
      have heqf : fwd (k + 1) = fwd k + A (fwd k) k := walkOfArrows_succ A x₀ k
      have hdiff : bwd (k + 1) - fwd (k + 1) =
          (bwd k - fwd k) + (A (bwd (k + 1)) (k + 1) - A (fwd k) k) := by
        linarith [heqb, heqf]
      rw [hdiff]
      refine ihk.add ?_
      rcases hA (bwd (k + 1)) (k + 1) with h1 | h1 <;>
        rcases hA (fwd k) k with h2 | h2 <;> rw [h1, h2]
      · exact ⟨0, by ring⟩
      · exact ⟨1, by ring⟩
      · exact ⟨-1, by ring⟩
      · exact ⟨0, by ring⟩
  have hinv : ∀ j ≤ N,
      fwd (N - j) < bwd (N - j) ∨
        (bwd (N - j) = fwd (N - j) ∧ N - j < N ∧ A (fwd (N - j)) (N - j) = -1) := by
    intro j hj
    induction j with
    | zero =>
      left
      simpa [fwd, bwd] using hgt
    | succ j ih =>
      have hjN : j ≤ N := Nat.le_of_succ_le hj
      have hkN : N - (j + 1) < N := by omega
      have hsucc : N - (j + 1) + 1 = N - j := by omega
      have hs := hstep (N - (j + 1)) hkN
      rw [hsucc] at hs
      have hfwd_succ :
          fwd (N - j) = fwd (N - (j + 1)) + A (fwd (N - (j + 1))) (N - (j + 1)) := by
        dsimp only [fwd]
        rw [← hsucc, walkOfArrows_succ]
      have hA_bwd := hA (bwd (N - j)) (N - j)
      have hA_fwd := hA (fwd (N - (j + 1))) (N - (j + 1))
      rcases ih hjN with hlt | ⟨heq, _, hAm⟩
      · have hge2 : fwd (N - j) + 2 ≤ bwd (N - j) := by
          obtain ⟨m, hm⟩ := heven (N - j) (Nat.sub_le N j)
          omega
        have hge : fwd (N - (j + 1)) ≤ bwd (N - (j + 1)) := by
          rcases hA_bwd with hb | hb <;> rcases hA_fwd with hf | hf <;> linarith
        rcases eq_or_lt_of_le hge with heq' | hlt'
        · right
          refine ⟨heq'.symm, hkN, ?_⟩
          rcases hA_bwd with hb | hb <;> rcases hA_fwd with hf | hf <;> omega
        · exact Or.inl hlt'
      · have hAbwd_m : A (bwd (N - j)) (N - j) = -1 := heq ▸ hAm
        have hge : fwd (N - (j + 1)) ≤ bwd (N - (j + 1)) := by
          rcases hA_fwd with hf | hf <;> linarith
        rcases eq_or_lt_of_le hge with heq' | hlt'
        · right
          refine ⟨heq'.symm, hkN, ?_⟩
          rcases hA_fwd with hf | hf <;> omega
        · exact Or.inl hlt'
  rcases hinv N le_rfl with hlt | ⟨heq, _, _⟩
  · simpa [fwd, bwd] using hlt.le
  · simpa [fwd, bwd] using heq.ge

/-- **Deterministic non-crossing property**: for any nearest-neighbor arrow field `A : ℤ → ℕ → ℤ`
taking values in `{-1, 1}`, if the backward walk from `(x₁, N)` and the forward walk from
`(x₀, 0)` share the same initial parity at time `0`, then
`(\widehat{X}_0 - X_0)(\widehat{X}_N - X_N) ≥ 0`. -/
theorem noncrossing_walkOfArrows {A : ℤ → ℕ → ℤ} (hA : ∀ y k, A y k = 1 ∨ A y k = -1)
    (N : ℕ) {x₀ x₁ : ℤ} (hx : Even (backwardWalkFromEnd A N x₁ N - walkOfArrows A x₀ 0)) :
    0 ≤ (backwardWalkFromEnd A N x₁ N - walkOfArrows A x₀ 0) * (x₁ - walkOfArrows A x₀ N) := by
  rcases lt_trichotomy (walkOfArrows A x₀ N) x₁ with hgt | heq | hlt
  · have h0 : 0 ≤ backwardWalkFromEnd A N x₁ N - walkOfArrows A x₀ 0 :=
      sub_nonneg.mpr (noncrossing_walkOfArrows_gt hA N hx hgt)
    exact mul_nonneg h0 (sub_nonneg.mpr hgt.le)
  · simp [heq]
  · let A' : ℤ → ℕ → ℤ := fun y k ↦ -A (-y) k
    have hA' : ∀ y k, A' y k = 1 ∨ A' y k = -1 := by
      intro y k
      rcases hA (-y) k with h | h <;> [right; left] <;> simp [A', h]
    have hx' : Even (backwardWalkFromEnd A' N (-x₁) N - walkOfArrows A' (-x₀) 0) := by
      rw [backwardWalkFromEnd_neg, walkOfArrows_neg]
      have hneg_eq :
          -backwardWalkFromEnd A N x₁ N - -walkOfArrows A x₀ 0 =
            -(backwardWalkFromEnd A N x₁ N - walkOfArrows A x₀ 0) := by ring
      rw [hneg_eq]
      exact hx.neg
    have hgt' : walkOfArrows A' (-x₀) N < -x₁ := by
      rw [walkOfArrows_neg]
      exact neg_lt_neg hlt
    have hle' := noncrossing_walkOfArrows_gt hA' N hx' hgt'
    rw [backwardWalkFromEnd_neg, walkOfArrows_neg] at hle'
    have h0 : backwardWalkFromEnd A N x₁ N - walkOfArrows A x₀ 0 ≤ 0 := by linarith
    exact mul_nonneg_of_nonpos_of_nonpos h0 (sub_nonpos.mpr hlt.le)

end DeterministicArrows

/-! ### Discrete-time random walk, backward coupling, and spatial translation invariance -/

section DiscreteWalkDefs

/-- Local discrete arrow `A^ε_{x,n}(ω) ∈ {-1, 1}` built from environment `η` and uniform family
`U`. -/
noncomputable def discreteArrow {Ω : Type*} (ε : ℝ) (η : ℕ → Ω → ℤ → Bool)
    (U : ℤ × ℕ → Ω → ℝ) (x : ℤ) (n : ℕ) (ω : Ω) : ℤ :=
  discreteDir ε (η n ω x) (U (x, n) ω)

/-- Definitional expansion of `discreteArrow`. -/
theorem discreteArrow_def {Ω : Type*} (ε : ℝ) (η : ℕ → Ω → ℤ → Bool)
    (U : ℤ × ℕ → Ω → ℝ) (x : ℤ) (n : ℕ) (ω : Ω) :
    discreteArrow ε η U x n ω = discreteDir ε (η n ω x) (U (x, n) ω) := rfl

/-- Every value of `discreteArrow` lies in `{-1, 1}`. -/
theorem discreteArrow_mem_pair {Ω : Type*} (ε : ℝ) (η : ℕ → Ω → ℤ → Bool)
    (U : ℤ × ℕ → Ω → ℝ) (x : ℤ) (n : ℕ) (ω : Ω) :
    discreteArrow ε η U x n ω = 1 ∨ discreteArrow ε η U x n ω = -1 :=
  discreteDir_mem_pair ε (η n ω x) (U (x, n) ω)

/-- Measurability of `discreteArrow ε η U x n` on `Ω`. -/
@[fun_prop]
theorem measurable_discreteArrow {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ)
    {η : ℕ → Ω → ℤ → Bool} {U : ℤ × ℕ → Ω → ℝ} {x : ℤ} {n : ℕ}
    (hη : Measurable (η n)) (hU : Measurable (U (x, n))) :
    Measurable (discreteArrow ε η U x n) := by
  have heq : discreteArrow ε η U x n =
      fun ω ↦ discreteDir ε ((fun ζ : ℤ → Bool ↦ ζ x) (η n ω)) (U (x, n) ω) := rfl
  rw [heq]
  exact (measurable_discreteDir_uncurry ε).comp
    (((measurable_pi_apply x).comp hη).prodMk hU)

/-- Discrete-time `ε`-random walk `(X^{x,ε}_n)_{n ∈ ℕ}` started at `x : ℤ`. -/
noncomputable def discreteWalk {Ω : Type*} (ε : ℝ) (η : ℕ → Ω → ℤ → Bool)
    (U : ℤ × ℕ → Ω → ℝ) (x : ℤ) (n : ℕ) (ω : Ω) : ℤ :=
  walkOfArrows (fun y k ↦ discreteArrow ε η U y k ω) x n

/-- Definitional expansion of `discreteWalk`. -/
theorem discreteWalk_def {Ω : Type*} (ε : ℝ) (η : ℕ → Ω → ℤ → Bool)
    (U : ℤ × ℕ → Ω → ℝ) (x : ℤ) (n : ℕ) (ω : Ω) :
    discreteWalk ε η U x n ω = walkOfArrows (fun y k ↦ discreteArrow ε η U y k ω) x n := rfl

/-- Initial value `X^{x,ε}_0 = x` of `discreteWalk`. -/
@[simp, grind =]
theorem discreteWalk_zero {Ω : Type*} (ε : ℝ) (η : ℕ → Ω → ℤ → Bool)
    (U : ℤ × ℕ → Ω → ℝ) (x : ℤ) (ω : Ω) :
    discreteWalk ε η U x 0 ω = x := rfl

/-- Step recursion `X^{x,ε}_{n+1} = X^{x,ε}_n + A^ε_{X^{x,ε}_n, n}` of `discreteWalk`. -/
@[simp, grind =]
theorem discreteWalk_succ {Ω : Type*} (ε : ℝ) (η : ℕ → Ω → ℤ → Bool)
    (U : ℤ × ℕ → Ω → ℝ) (x : ℤ) (n : ℕ) (ω : Ω) :
    discreteWalk ε η U x (n + 1) ω =
      discreteWalk ε η U x n ω + discreteArrow ε η U (discreteWalk ε η U x n ω) n ω := rfl

private lemma measurable_eval_int {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {w : Ω → ℤ} {g : ℤ → Ω → α} (hw : Measurable w) (hg : ∀ y, Measurable (g y)) :
    Measurable fun ω ↦ g (w ω) ω := by
  intro s hs
  have hpre : (fun ω ↦ g (w ω) ω) ⁻¹' s = ⋃ y : ℤ, w ⁻¹' {y} ∩ g y ⁻¹' s := by
    ext ω
    simp [Set.mem_iUnion]
  rw [hpre]
  exact MeasurableSet.iUnion fun y ↦ (hw (measurableSet_singleton y)).inter (hg y hs)

/-- Measurability of `discreteWalk ε η U x n` on `Ω`. -/
@[fun_prop]
theorem measurable_discreteWalk {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ)
    {η : ℕ → Ω → ℤ → Bool} {U : ℤ × ℕ → Ω → ℝ}
    (hη : ∀ k, Measurable (η k)) (hU : ∀ p, Measurable (U p)) (x : ℤ) (n : ℕ) :
    Measurable (discreteWalk ε η U x n) := by
  induction n with
  | zero =>
    rw [show discreteWalk ε η U x 0 = fun _ ↦ x from rfl]
    exact measurable_const
  | succ n ih =>
    rw [show discreteWalk ε η U x (n + 1) = fun ω ↦
        discreteWalk ε η U x n ω + discreteArrow ε η U (discreteWalk ε η U x n ω) n ω from rfl]
    exact ih.add (measurable_eval_int ih (g := fun y ω ↦ discreteArrow ε η U y n ω)
      fun y ↦ measurable_discreteArrow ε (hη n) (hU (y, n)))

/-- **Parity conservation**: `X^{x,ε}_n` has the same parity as `(n : ℤ) + x`. -/
theorem even_discreteWalk_sub {Ω : Type*} (ε : ℝ) (η : ℕ → Ω → ℤ → Bool)
    (U : ℤ × ℕ → Ω → ℝ) (x : ℤ) (n : ℕ) (ω : Ω) :
    Even (discreteWalk ε η U x n ω - ((n : ℤ) + x)) :=
  even_walkOfArrows_sub (fun y k ↦ discreteArrow_mem_pair ε η U y k ω) x n

/-- Coupled backward walk `\widehat{X}_n` defined on `[0, N]` with terminal value
`\widehat{X}_N = x` and backward transitions
`\widehat{X}_{k} = \widehat{X}_{k+1} - A^ε_{\widehat{X}_{k+1}, k+1}` for `k < N`. -/
noncomputable def backwardWalk {Ω : Type*} (ε : ℝ) (η : ℕ → Ω → ℤ → Bool)
    (U : ℤ × ℕ → Ω → ℝ) (N : ℕ) (x : ℤ) (n : ℕ) (ω : Ω) : ℤ :=
  backwardWalkFromEnd (fun y k ↦ discreteArrow ε η U y k ω) N x (N - n)

/-- Definitional expansion of `backwardWalk`. -/
theorem backwardWalk_def {Ω : Type*} (ε : ℝ) (η : ℕ → Ω → ℤ → Bool)
    (U : ℤ × ℕ → Ω → ℝ) (N : ℕ) (x : ℤ) (n : ℕ) (ω : Ω) :
    backwardWalk ε η U N x n ω =
      backwardWalkFromEnd (fun y k ↦ discreteArrow ε η U y k ω) N x (N - n) := rfl

/-- Terminal value `\widehat{X}_N = x` of `backwardWalk`. -/
@[simp, grind =]
theorem backwardWalk_self {Ω : Type*} (ε : ℝ) (η : ℕ → Ω → ℤ → Bool)
    (U : ℤ × ℕ → Ω → ℝ) (N : ℕ) (x : ℤ) (ω : Ω) :
    backwardWalk ε η U N x N ω = x := by
  simp [backwardWalk_def]

/-- Backward time-reversed recursion step for `backwardWalk` when `n < N`. -/
theorem backwardWalk_rev_succ {Ω : Type*} (ε : ℝ) (η : ℕ → Ω → ℤ → Bool)
    (U : ℤ × ℕ → Ω → ℝ) {N n : ℕ} (hn : n < N) (x : ℤ) (ω : Ω) :
    backwardWalk ε η U N x (N - (n + 1)) ω =
      backwardWalk ε η U N x (N - n) ω -
        discreteArrow ε η U (backwardWalk ε η U N x (N - n) ω) (N - n) ω := by
  have h1 : N - (N - (n + 1)) = n + 1 := by omega
  have h2 : N - (N - n) = n := by omega
  rw [backwardWalk_def, backwardWalk_def, h1, h2, backwardWalkFromEnd_succ]

/-- Parity invariant for `backwardWalk` when `n ≤ N`: `\widehat{X}_n` has the same parity as
`x + (N - n)`. -/
theorem even_backwardWalk_sub {Ω : Type*} (ε : ℝ) (η : ℕ → Ω → ℤ → Bool)
    (U : ℤ × ℕ → Ω → ℝ) {N n : ℕ} (hn : n ≤ N) (x : ℤ) (ω : Ω) :
    Even (backwardWalk ε η U N x n ω - (x + ((N : ℤ) - n))) := by
  rw [← Int.ofNat_sub hn]
  exact even_backwardWalkFromEnd_sub (fun y k ↦ discreteArrow_mem_pair ε η U y k ω) N x (N - n)

/-- Measurability of `backwardWalk ε η U N x n` on `Ω`. -/
@[fun_prop]
theorem measurable_backwardWalk {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ)
    {η : ℕ → Ω → ℤ → Bool} {U : ℤ × ℕ → Ω → ℝ}
    (hη : ∀ k, Measurable (η k)) (hU : ∀ p, Measurable (U p)) (N : ℕ) (x : ℤ) (n : ℕ) :
    Measurable (backwardWalk ε η U N x n) := by
  have haux : ∀ m : ℕ,
      Measurable fun ω ↦ backwardWalkFromEnd (fun y k ↦ discreteArrow ε η U y k ω) N x m := by
    intro m
    induction m with
    | zero => exact measurable_const
    | succ m ih =>
      have hsucc :
          (fun ω ↦ backwardWalkFromEnd (fun y k ↦ discreteArrow ε η U y k ω) N x (m + 1)) =
            fun ω ↦ backwardWalkFromEnd (fun y k ↦ discreteArrow ε η U y k ω) N x m -
              discreteArrow ε η U
                (backwardWalkFromEnd (fun y k ↦ discreteArrow ε η U y k ω) N x m) (N - m) ω :=
        rfl
      rw [hsucc]
      exact ih.sub (measurable_eval_int ih (g := fun y ω ↦ discreteArrow ε η U y (N - m) ω)
        fun y ↦ measurable_discreteArrow ε (hη (N - m)) (hU (y, N - m)))
  exact haux (N - n)

/-- Deterministic walk operator mapping `(η, U)` to `(X^{x,ε}_n)_{n ∈ ℕ}`. -/
noncomputable def discreteWalkDet (ε : ℝ) (x : ℤ)
    (p : (ℕ → ℤ → Bool) × (ℤ × ℕ → ℝ)) (n : ℕ) : ℤ :=
  walkOfArrows (fun y k ↦ discreteDir ε (p.1 k y) (p.2 (y, k))) x n

/-- Definitional expansion of `discreteWalkDet`. -/
theorem discreteWalkDet_def (ε : ℝ) (x : ℤ)
    (p : (ℕ → ℤ → Bool) × (ℤ × ℕ → ℝ)) (n : ℕ) :
    discreteWalkDet ε x p n =
      walkOfArrows (fun y k ↦ discreteDir ε (p.1 k y) (p.2 (y, k))) x n := rfl

/-- Measurability of `discreteWalkDet ε x` as a map into `ℕ → ℤ`. -/
@[fun_prop]
theorem measurable_discreteWalkDet (ε : ℝ) (x : ℤ) : Measurable (discreteWalkDet ε x) := by
  refine measurable_pi_iff.mpr fun n ↦ ?_
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hsucc : (fun p : (ℕ → ℤ → Bool) × (ℤ × ℕ → ℝ) ↦ discreteWalkDet ε x p (n + 1)) =
        fun p ↦ discreteWalkDet ε x p n +
          discreteDir ε (p.1 n (discreteWalkDet ε x p n))
            (p.2 (discreteWalkDet ε x p n, n)) := rfl
    rw [hsucc]
    refine ih.add (measurable_eval_int ih
      (g := fun y p ↦ discreteDir ε (p.1 n y) (p.2 (y, n))) fun y ↦ ?_)
    have hb : Measurable fun p : (ℕ → ℤ → Bool) × (ℤ × ℕ → ℝ) ↦ p.1 n y :=
      (measurable_pi_apply y).comp ((measurable_pi_apply n).comp measurable_fst)
    have hu : Measurable fun p : (ℕ → ℤ → Bool) × (ℤ × ℕ → ℝ) ↦ p.2 (y, n) :=
      (measurable_pi_apply (y, n)).comp measurable_snd
    exact (measurable_discreteDir_uncurry ε).comp (hb.prodMk hu)

private lemma uniform_unitInterval_map_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : pdf.IsUniform X (Set.Icc (0 : ℝ) 1) P) :
    P.map X = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  rw [hX.map_eq, ProbabilityTheory.cond]
  simp [Real.volume_Icc]

private lemma identDistrib_reindex_uniform {Ω α β : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Countable β] {U : α → Ω → ℝ} (hU_meas : ∀ a, Measurable (U a))
    (hU_unif : ∀ a, pdf.IsUniform (U a) (Set.Icc (0 : ℝ) 1) P)
    (hU_indep : iIndepFun U P) {e₁ e₂ : β → α}
    (he₁ : Function.Injective e₁) (he₂ : Function.Injective e₂)
    {g₁ : ℝ → ℝ} (hg₁ : Measurable g₁)
    (hid₁ : ∀ a, IdentDistrib (fun ω ↦ g₁ (U a ω)) (U a) P P) :
    IdentDistrib (fun ω (b : β) ↦ g₁ (U (e₁ b) ω)) (fun ω (b : β) ↦ U (e₂ b) ω) P P := by
  have hind₁ : iIndepFun (fun (b : β) ω ↦ g₁ (U (e₁ b) ω)) P :=
    (hU_indep.precomp he₁).comp (fun _ ↦ g₁) (fun _ ↦ hg₁)
  have hind₂ : iIndepFun (fun (b : β) ω ↦ U (e₂ b) ω) P := hU_indep.precomp he₂
  refine IdentDistrib.pi (fun b ↦ ?_) hind₁ hind₂
  refine (hid₁ (e₁ b)).trans ?_
  exact ⟨(hU_meas (e₁ b)).aemeasurable, (hU_meas (e₂ b)).aemeasurable,
    (uniform_unitInterval_map_eq (hU_unif (e₁ b))).trans
      (uniform_unitInterval_map_eq (hU_unif (e₂ b))).symm⟩

/-- **Spatial shift invariance of the discrete walk**: for every `x : ℤ`,
`(X^{x,ε}_n - x)_{n ∈ ℕ} =^{(d)} (X^{0,ε}_n)_{n ∈ ℕ}`. -/
theorem identDistrib_discreteWalk_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ε : ℝ) {η : ℕ → Ω → ℤ → Bool} {U : ℤ × ℕ → Ω → ℝ}
    (hU_meas : ∀ p, Measurable (U p))
    (hη_stat : IsStationaryDiscreteEnv P η)
    (hU_unif : ∀ p, pdf.IsUniform (U p) (Set.Icc (0 : ℝ) 1) P)
    (hU_indep : iIndepFun U P)
    (hUη_indep : IndepFun (fun ω p ↦ U p ω) (fun ω n ↦ η n ω) P)
    (x : ℤ) :
    IdentDistrib (fun ω n ↦ discreteWalk ε η U x n ω - x)
      (fun ω n ↦ discreteWalk ε η U 0 n ω) P P := by
  have := hU_indep.isProbabilityMeasure
  let sfun : (ℕ → ℤ → Bool) → (ℕ → ℤ → Bool) := fun ζ k ↦ shiftConfig x (ζ k)
  have hsfun : Measurable sfun :=
    measurable_pi_iff.mpr fun k ↦ (measurable_shiftConfig x).comp (measurable_pi_apply k)
  let e : ℤ × ℕ → ℤ × ℕ := fun p ↦ (p.1 + x, p.2)
  have he : Function.Injective e := by
    intro ⟨y₁, k₁⟩ ⟨y₂, k₂⟩ h
    simp only [e, Prod.mk.injEq] at h
    exact Prod.ext (add_right_cancel h.1) h.2
  let rfun : (ℤ × ℕ → ℝ) → (ℤ × ℕ → ℝ) := fun u p ↦ u (e p)
  have hrfun : Measurable rfun := measurable_pi_iff.mpr fun p ↦ measurable_pi_apply (e p)
  have hη_id : IdentDistrib (fun ω n ↦ shiftConfig x (η n ω)) (fun ω n ↦ η n ω) P P :=
    hη_stat.identDistrib_shiftConfig x
  have hU_id : IdentDistrib (fun ω (p : ℤ × ℕ) ↦ U (e p) ω) (fun ω (p : ℤ × ℕ) ↦ U p ω) P P :=
    identDistrib_reindex_uniform hU_meas hU_unif hU_indep he Function.injective_id
      measurable_id (fun a ↦ IdentDistrib.refl (hU_meas a).aemeasurable)
  have hind_shift : IndepFun (fun ω n ↦ shiftConfig x (η n ω))
      (fun ω (p : ℤ × ℕ) ↦ U (e p) ω) P :=
    hUη_indep.symm.comp hsfun hrfun
  have hind_orig : IndepFun (fun ω n ↦ η n ω) (fun ω (p : ℤ × ℕ) ↦ U p ω) P :=
    hUη_indep.symm
  have hpair := hη_id.prodMk hU_id hind_shift hind_orig
  have hcomp := hpair.comp (measurable_discreteWalkDet ε 0)
  have hleft : (discreteWalkDet ε 0 ∘ fun ω ↦
      ((fun n ↦ shiftConfig x (η n ω)), (fun p ↦ U (e p) ω))) =
      fun ω n ↦ discreteWalk ε η U x n ω - x := by
    ext ω n
    simp only [Function.comp_apply, discreteWalkDet_def, discreteWalk_def, walkOfArrows_shift]
    rfl
  have hright : (discreteWalkDet ε 0 ∘ fun ω ↦
      ((fun n ↦ η n ω), (fun p ↦ U p ω))) =
      fun ω n ↦ discreteWalk ε η U 0 n ω := by
    ext ω n
    rfl
  simpa only [hleft, hright] using hcomp

end DiscreteWalkDefs

end Papers.arxiv_2210_10427
