module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luchen Shi, Will McCance, Hongjie Zeng,
   "Enumeration of Random Walk Positions in $L_1$-norm ball in $\mathbb{Z}^d$",
   arXiv:2210.00408, https://arxiv.org/abs/2210.00408v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomWalk.LatticeWalk.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Walk Sequences, $L_1$-Norm Ball Characterization, and Slicing Recurrence

This module formalizes Sections 1 and 2 of Luchen Shi, Will McCance, and Hongjie Zeng,
"Enumeration of Random Walk Positions in $L_1$-norm ball in $\mathbb{Z}^d$" (`arXiv:2210.00408`).
We model nearest-neighbor lattice walks in $\mathbb{Z}^d$ using the signed standard basis steps
`TauCeti.Probability.latticeSignedBasis d`, define the walk sequence set $W_n^d$ (`walkSeqSet`)
and reachable position set $P_n^d$ (`walkPosSet`), bridge `walkPosSet` to positive transition
probabilities of `TauCeti.Probability.latticeWalk d`, prove the exact $L_1$-norm ball and parity
characterization of $P_n^d$, and derive the slicing recurrence
$|P_n^{d+1}| = |P_n^d| + 2 \sum_{k=0}^{n-1} |P_k^d|$ together with the explicit formulas for
$d = 1, 2, 3, 4$.

## Main declarations

- `Papers.arxiv_2210_00408.l1Norm`: the $\mathbb{N}$-valued $L_1$-norm on `Fin d → ℤ`, bridged to
  `PiLp 1 (fun _ : Fin d ↦ ℝ)` via `l1Norm_eq_piLp_norm` and `l1Norm_le_iff_mem_closedBall`,
  together with `l1Norm_eq_one_iff_mem_range_latticeSignedBasis` and `card_nearestNeighbors`.
- `Papers.arxiv_2210_00408.walkSeqSet`, `Papers.arxiv_2210_00408.card_walkSeqSet`: the set
  $W_n^d$ of $n$-step nearest-neighbor walk sequences and its cardinality $(2d)^n$.
- `Papers.arxiv_2210_00408.walkEndpoint`, `Papers.arxiv_2210_00408.walkPosSet`: the $n$-step
  position $S_n$ and the reachable position set $P_n^d$, together with
  `mem_closedBall_of_mem_walkPosSet`.
- `Papers.arxiv_2210_00408.mem_walkPosSet_iff_latticeWalk_ne_zero`: bridge showing $y \in P_n^d$
  iff `(TauCeti.Probability.latticeWalk d ^ n) 0 {y} ≠ 0`.
- `Papers.arxiv_2210_00408.mem_walkPosSet_iff`: for $d \ge 1$, $x \in P_n^d$ iff
  `l1Norm x ≤ n ∧ Even (n - l1Norm x)`.
- `Papers.arxiv_2210_00408.card_walkPosSet_succ`,
  `Papers.arxiv_2210_00408.card_walkPosSet_succ_alt`: the slicing recurrence for $|P_n^{d+1}|$.
- `Papers.arxiv_2210_00408.card_walkPosSet_one`, `card_walkPosSet_two_two`,
  `card_walkPosSet_two`, `card_walkPosSet_three`, `card_walkPosSet_four`: closed-form formulas for
  dimensions $1 \le d \le 4$.

## Source correspondence

- `main.tex`:
  - Section 1 (Preliminaries and Notations): `l1Norm`, `l1Norm_eq_piLp_norm`,
    `l1Norm_le_iff_mem_closedBall`, `l1Norm_eq_one_iff_mem_range_latticeSignedBasis`,
    `card_nearestNeighbors`, `walkSeqSet`, `card_walkSeqSet`, `walkEndpoint`, `walkPosSet`,
    `mem_closedBall_of_mem_walkPosSet`, `mem_walkPosSet_iff_latticeWalk_ne_zero`,
    `mem_walkPosSet_iff`.
  - Section 2 (Recursive Formula for $|P_n^d|$): `card_walkPosSet_one`, `card_walkPosSet_two_two`,
    `card_walkPosSet_succ`, `card_walkPosSet_succ_alt`, `card_walkPosSet_two`,
    `card_walkPosSet_three_mul`, `card_walkPosSet_three`, `card_walkPosSet_four_mul`,
    `card_walkPosSet_four`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_00408

open scoped BigOperators

/-! ### $L_1$-Norm on $\mathbb{Z}^d$ -/

section L1Norm

/-- The integer-valued $L_1$-norm of `x : Fin d → ℤ`, defined as $\sum_{i=0}^{d-1} |x_i|$. -/
def l1Norm {d : ℕ} (x : Fin d → ℤ) : ℕ := ∑ i : Fin d, (x i).natAbs

/-- Definitional expansion of `l1Norm`. -/
theorem l1Norm_def {d : ℕ} (x : Fin d → ℤ) :
    l1Norm x = ∑ i : Fin d, (x i).natAbs := (rfl)

/-- The $L_1$-norm of the zero vector is `0`. -/
@[simp, grind =]
theorem l1Norm_zero (d : ℕ) : l1Norm (0 : Fin d → ℤ) = 0 := by
  simp [l1Norm]

/-- Negation preserves the $L_1$-norm. -/
@[simp, grind =]
theorem l1Norm_neg {d : ℕ} (x : Fin d → ℤ) : l1Norm (-x) = l1Norm x := by
  simp [l1Norm, Int.natAbs_neg]

/-- The $L_1$-norm vanishes iff the vector is zero. -/
@[simp, grind =]
theorem l1Norm_eq_zero {d : ℕ} {x : Fin d → ℤ} : l1Norm x = 0 ↔ x = 0 := by
  simp [l1Norm, Finset.sum_eq_zero_iff, funext_iff]

/-- The $L_1$-norm of a single-coordinate vector `Pi.single i c` is `c.natAbs`. -/
@[simp, grind =]
theorem l1Norm_single {d : ℕ} (i : Fin d) (c : ℤ) :
    l1Norm (Pi.single i c) = c.natAbs := by
  simp [l1Norm, Pi.single_apply, apply_ite Int.natAbs]

/-- Every signed basis step has $L_1$-norm equal to `1`. -/
@[simp, grind =]
theorem l1Norm_signedBasis (d : ℕ) (p : Fin d × Bool) :
    l1Norm (PaperLib.ProbabilityTheory.latticeSignedBasis d p) = 1 := by
  rw [PaperLib.ProbabilityTheory.latticeSignedBasis_def, l1Norm_single]
  cases p.2 <;> simp

/-- Triangle inequality for `l1Norm`. -/
theorem l1Norm_add_le {d : ℕ} (x y : Fin d → ℤ) :
    l1Norm (x + y) ≤ l1Norm x + l1Norm y := by
  simp only [l1Norm, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ Int.natAbs_add_le (x i) (y i)

/-- Adding a signed basis step changes `l1Norm` by `± 1`, preserving `l1Norm x + 1 ≡ l1Norm (x + s)
(mod 2)`. -/
theorem even_l1Norm_add_signedBasis_sub {d : ℕ} (x : Fin d → ℤ) (p : Fin d × Bool) :
    Even (l1Norm x + 1 - l1Norm (x + PaperLib.ProbabilityTheory.latticeSignedBasis d p)) ∧
      l1Norm (x + PaperLib.ProbabilityTheory.latticeSignedBasis d p) ≤ l1Norm x + 1 := by
  have hle : l1Norm (x + PaperLib.ProbabilityTheory.latticeSignedBasis d p) ≤ l1Norm x + 1 := by
    simpa [l1Norm_signedBasis] using
      l1Norm_add_le x (PaperLib.ProbabilityTheory.latticeSignedBasis d p)
  refine ⟨?_, hle⟩
  rw [Nat.even_sub hle, Nat.even_iff, Nat.even_iff]
  have hmod : ∀ (k : ℕ) (z : Fin k → ℤ), l1Norm z % 2 = (∑ i : Fin k, z i).natAbs % 2 := by
    intro k z
    induction k with
    | zero => simp [l1Norm]
    | succ k ih =>
      simp only [l1Norm, Fin.sum_univ_castSucc]
      have h2 := ih (fun i ↦ z i.castSucc)
      simp only [l1Norm] at h2
      omega
  have h1 := hmod d (x + PaperLib.ProbabilityTheory.latticeSignedBasis d p)
  have h2 := hmod d x
  have hsum : ∑ i : Fin d, (x + PaperLib.ProbabilityTheory.latticeSignedBasis d p) i =
      (∑ i : Fin d, x i) + if p.2 then 1 else -1 := by
    simp only [Pi.add_apply, Finset.sum_add_distrib,
      PaperLib.ProbabilityTheory.sum_latticeSignedBasis]
  rw [hsum] at h1
  rcases hb : p.2 with _ | _ <;> simp [hb] at h1 <;> omega

/-- Bridge connecting `l1Norm x` to the real $L_1$-norm on `PiLp 1 (fun _ : Fin d ↦ ℝ)`. -/
theorem l1Norm_eq_piLp_norm {d : ℕ} (x : Fin d → ℤ) :
    (l1Norm x : ℝ) = ‖WithLp.toLp 1 (fun i : Fin d ↦ (x i : ℝ))‖ := by
  rw [PiLp.norm_eq_of_L1]
  simp only [l1Norm, Nat.cast_sum, Real.norm_eq_abs]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

/-- Bridge connecting `l1Norm x ≤ n` to membership in the closed $L_1$-norm ball $B^1(n)$ in
`PiLp 1 (fun _ : Fin d ↦ ℝ)`. -/
theorem l1Norm_le_iff_mem_closedBall {d n : ℕ} (x : Fin d → ℤ) :
    l1Norm x ≤ n ↔
      WithLp.toLp 1 (fun i : Fin d ↦ (x i : ℝ)) ∈
        Metric.closedBall (0 : PiLp 1 (fun _ : Fin d ↦ ℝ)) (n : ℝ) := by
  rw [Metric.mem_closedBall, dist_zero_right, ← l1Norm_eq_piLp_norm, Nat.cast_le]

/-- A vector in $\mathbb{Z}^d$ has $L_1$-norm $1$ iff it is a signed standard basis vector
`PaperLib.ProbabilityTheory.latticeSignedBasis d p` (the $2d$ nearest neighbors of the origin). -/
theorem l1Norm_eq_one_iff_mem_range_latticeSignedBasis {d : ℕ} (y : Fin d → ℤ) :
    l1Norm y = 1 ↔ y ∈ Set.range (PaperLib.ProbabilityTheory.latticeSignedBasis d) := by
  constructor
  · intro hy
    rw [l1Norm_def] at hy
    have hne : ∃ i : Fin d, (y i).natAbs ≠ 0 := by
      by_contra h
      push Not at h
      have h0 : ∑ i : Fin d, (y i).natAbs = 0 := Finset.sum_eq_zero fun i _ ↦ h i
      omega
    rcases hne with ⟨i, hi⟩
    have hi_le : (y i).natAbs ≤ 1 := by
      have hle : (y i).natAbs ≤ ∑ j : Fin d, (y j).natAbs :=
        Finset.single_le_sum (f := fun j ↦ (y j).natAbs) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i)
      omega
    have hi_one : (y i).natAbs = 1 := by omega
    have hother : ∀ j : Fin d, j ≠ i → (y j).natAbs = 0 := by
      intro j hj
      have hsub : (y i).natAbs + (y j).natAbs ≤ ∑ k : Fin d, (y k).natAbs := by
        have hmem : ({i, j} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
        have hsum := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun k ↦ (y k).natAbs) hmem (fun _ _ _ ↦ Nat.zero_le _)
        rwa [Finset.sum_pair hj.symm] at hsum
      omega
    have hyi : y i = 1 ∨ y i = -1 := by omega
    refine ⟨(i, decide (y i = 1)), funext fun j ↦ ?_⟩
    rw [PaperLib.ProbabilityTheory.latticeSignedBasis_apply]
    by_cases hji : j = i
    · subst hji
      rcases hyi with h1 | h1 <;> simp [h1]
    · have hj0 : (y j).natAbs = 0 := hother j hji
      simp [hji]
      omega
  · rintro ⟨p, rfl⟩
    exact l1Norm_signedBasis d p

/-- Each lattice point `x ∈ ℤ^d` has exactly `2 * d` nearest neighbors at $L_1$-distance `1`
(Section 1). -/
theorem card_nearestNeighbors (d : ℕ) (x : Fin d → ℤ) :
    (Finset.univ.image (fun p : Fin d × Bool ↦ x +
      PaperLib.ProbabilityTheory.latticeSignedBasis d p)).card =
      2 * d ∧
      ∀ y : Fin d → ℤ,
        y ∈ Finset.univ.image
          (fun p : Fin d × Bool ↦ x + PaperLib.ProbabilityTheory.latticeSignedBasis d p) ↔
        l1Norm (y - x) = 1 := by
  refine ⟨?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (fun p₁ p₂ h ↦
      PaperLib.ProbabilityTheory.latticeSignedBasis_injective d (add_left_cancel h)),
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
  · intro y
    simp only [Finset.mem_image, Finset.mem_univ, true_and,
      l1Norm_eq_one_iff_mem_range_latticeSignedBasis, Set.mem_range]
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p, (add_sub_cancel_left x _).symm⟩
    · rintro ⟨p, hp⟩
      exact ⟨p, by rw [hp, add_sub_cancel]⟩

/-- Splitting the $L_1$-norm on `Fin (d + 1) → ℤ` into its first `d` coordinates and last
coordinate. -/
theorem l1Norm_snoc {d : ℕ} (x : Fin (d + 1) → ℤ) :
    l1Norm x = l1Norm (fun i : Fin d ↦ x i.castSucc) + (x (Fin.last d)).natAbs := by
  rw [l1Norm, Fin.sum_univ_castSucc]; rfl

end L1Norm

/-! ### Walk Sequence Set $W_n^d$ and Position Set $P_n^d$ -/

section WalkSets

/-- The finite set $W_n^d$ of all $n$-step nearest-neighbor walk sequences in $\mathbb{Z}^d$,
represented as functions `Fin n → Fin d × Bool` where `(i, b)` stands for the signed standard
basis step `± e_i`. -/
def walkSeqSet (d n : ℕ) : Finset (Fin n → Fin d × Bool) := Finset.univ

/-- Definitional expansion of `walkSeqSet`. -/
theorem walkSeqSet_def (d n : ℕ) :
    walkSeqSet d n = (Finset.univ : Finset (Fin n → Fin d × Bool)) := (rfl)

/-- Cardinality of $W_n^d$: $|W_n^d| = (2d)^n$. -/
@[simp, grind =]
theorem card_walkSeqSet (d n : ℕ) : (walkSeqSet d n).card = (2 * d) ^ n := by
  rw [walkSeqSet_def, Finset.card_univ, Fintype.card_fun, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_bool, mul_comm]

/-- The endpoint position $S_n = \sum_{t=0}^{n-1} X_t \in \mathbb{Z}^d$ reached by an $n$-step
walk sequence `w : Fin n → Fin d × Bool`. -/
def walkEndpoint (d n : ℕ) (w : Fin n → Fin d × Bool) : Fin d → ℤ :=
  ∑ t : Fin n, PaperLib.ProbabilityTheory.latticeSignedBasis d (w t)

/-- Definitional expansion of `walkEndpoint`. -/
theorem walkEndpoint_def (d n : ℕ) (w : Fin n → Fin d × Bool) :
    walkEndpoint d n w = ∑ t : Fin n, PaperLib.ProbabilityTheory.latticeSignedBasis d (w t) := (rfl)

/-- The `0`-step walk always ends at the origin. -/
@[simp, grind =]
theorem walkEndpoint_zero (d : ℕ) (w : Fin 0 → Fin d × Bool) :
    walkEndpoint d 0 w = 0 := by
  simp [walkEndpoint]

/-- The set $P_n^d$ of all possible positions in $\mathbb{Z}^d$ after an $n$-step nearest-neighbor
walk starting from the origin. -/
def walkPosSet (d n : ℕ) : Finset (Fin d → ℤ) :=
  (walkSeqSet d n).image (walkEndpoint d n)

/-- Definitional expansion of `walkPosSet`. -/
theorem walkPosSet_def (d n : ℕ) :
    walkPosSet d n = (walkSeqSet d n).image (walkEndpoint d n) := (rfl)

/-- Membership in `walkPosSet d n` in terms of `walkEndpoint`. -/
theorem mem_walkPosSet_iff_exists (d n : ℕ) (x : Fin d → ℤ) :
    x ∈ walkPosSet d n ↔ ∃ w : Fin n → Fin d × Bool, walkEndpoint d n w = x := by
  simp [walkPosSet_def, walkSeqSet_def]

/-- Base case $n = 0$: $P_0^d = \{0\}$. -/
@[simp, grind =]
theorem walkPosSet_zero (d : ℕ) : walkPosSet d 0 = {0} := by
  ext x
  simp [mem_walkPosSet_iff_exists, eq_comm]

/-- Cardinality at $n = 0$: $|P_0^d| = 1$. -/
@[grind =]
theorem card_walkPosSet_zero (d : ℕ) : (walkPosSet d 0).card = 1 := by
  simp

/-- Bridge to `TauCeti.Probability.latticeWalk`: for $d \ge 1$, a lattice point $y \in \mathbb{Z}^d$
belongs to $P_n^d$ if and only if the $n$-step transition probability of `latticeWalk d` from $0$
to $\{y\}$ is nonzero. -/
theorem mem_walkPosSet_iff_latticeWalk_ne_zero (d n : ℕ) [NeZero d] (y : Fin d → ℤ) :
    y ∈ walkPosSet d n ↔ (PaperLib.ProbabilityTheory.latticeWalk d ^ n) 0 {y} ≠ 0 := by
  rw [PaperLib.ProbabilityTheory.latticeWalk_pow_apply_singleton]
  have hden_ne_top : (2 * (d : ENNReal)) ^ n ≠ ⊤ :=
    ENNReal.pow_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top d))
  simp only [ne_eq, ENNReal.div_eq_zero_iff, Nat.cast_eq_zero, Finset.card_eq_zero, hden_ne_top,
    or_false, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies, not_forall, not_not,
    zero_add]
  rw [mem_walkPosSet_iff_exists]
  rfl

end WalkSets

/-! ### Exact $L_1$-Norm Ball and Parity Characterization of $P_n^d$ -/

section L1Characterization

private lemma mem_walkPosSet_mp {d n : ℕ} {x : Fin d → ℤ} (hx : x ∈ walkPosSet d n) :
    l1Norm x ≤ n ∧ Even (n - l1Norm x) := by
  rw [mem_walkPosSet_iff_exists] at hx
  rcases hx with ⟨w, rfl⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : walkEndpoint d (n + 1) w =
        walkEndpoint d n (fun t ↦ w t.castSucc) +
          PaperLib.ProbabilityTheory.latticeSignedBasis d (w (Fin.last n)) := by
      simp [walkEndpoint, Fin.sum_univ_castSucc]
    rw [hsplit]
    obtain ⟨ih_le, ih_even⟩ := ih (fun t ↦ w t.castSucc)
    obtain ⟨heven_step, hle_step⟩ :=
      even_l1Norm_add_signedBasis_sub (walkEndpoint d n (fun t ↦ w t.castSucc)) (w (Fin.last n))
    have hle : l1Norm (walkEndpoint d n (fun t ↦ w t.castSucc) +
        PaperLib.ProbabilityTheory.latticeSignedBasis d (w (Fin.last n))) ≤ n + 1 :=
      hle_step.trans (Nat.add_le_add_right ih_le 1)
    refine ⟨hle, ?_⟩
    rw [Nat.even_sub hle, Nat.even_iff, Nat.even_iff]
    rw [Nat.even_sub ih_le, Nat.even_iff, Nat.even_iff] at ih_even
    rw [Nat.even_sub hle_step, Nat.even_iff, Nat.even_iff] at heven_step
    omega

private lemma walkEndpoint_cast {d m n : ℕ} (h : m = n) (w : Fin n → Fin d × Bool) :
    walkEndpoint d m (fun t ↦ w (t.cast h)) = walkEndpoint d n w := by
  subst h; rfl

private lemma walkEndpoint_append {d m n : ℕ} (w₁ : Fin m → Fin d × Bool)
    (w₂ : Fin n → Fin d × Bool) :
    walkEndpoint d (m + n) (Fin.append w₁ w₂) = walkEndpoint d m w₁ + walkEndpoint d n w₂ := by
  simp only [walkEndpoint, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp

private lemma exists_walk_of_l1Norm_eq {d : ℕ} (x : Fin d → ℤ) :
    ∃ w : Fin (l1Norm x) → Fin d × Bool, walkEndpoint d (l1Norm x) w = x := by
  induction d with
  | zero =>
    have hx : x = 0 := funext fun i ↦ Fin.elim0 i
    subst hx
    refine ⟨fun t ↦ Fin.elim0 (by simpa [l1Norm] using t), ?_⟩
    ext i; exact Fin.elim0 i
  | succ d ih =>
    let x' : Fin d → ℤ := fun i ↦ x i.castSucc
    let c : ℤ := x (Fin.last d)
    obtain ⟨w', hw'⟩ := ih x'
    have hsplit : l1Norm x = l1Norm x' + c.natAbs := l1Norm_snoc x
    let b : Bool := decide (0 ≤ c)
    let wLast : Fin c.natAbs → Fin (d + 1) × Bool := fun _ ↦ (Fin.last d, b)
    let wAppend : Fin (l1Norm x' + c.natAbs) → Fin (d + 1) × Bool :=
      Fin.append (fun t ↦ ((w' t).1.castSucc, (w' t).2)) wLast
    refine ⟨fun t ↦ wAppend (t.cast hsplit), ?_⟩
    rw [walkEndpoint_cast hsplit wAppend, walkEndpoint_append]
    have h1 : walkEndpoint (d + 1) (l1Norm x') (fun t ↦ ((w' t).1.castSucc, (w' t).2)) =
        fun j : Fin (d + 1) ↦ Fin.lastCases 0 x' j := by
      ext j
      induction j using Fin.lastCases with
      | last =>
        simp only [walkEndpoint, Finset.sum_apply,
          PaperLib.ProbabilityTheory.latticeSignedBasis_apply, Fin.lastCases_last]
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        rw [ite_eq_right]
        intro h
        exact absurd h.symm (Fin.castSucc_ne_last _)
      | cast j =>
        have hcoord := congrFun hw' j
        simp only [walkEndpoint, Finset.sum_apply,
          PaperLib.ProbabilityTheory.latticeSignedBasis_apply] at hcoord ⊢
        simpa [Fin.castSucc_inj] using hcoord
    have h2 : walkEndpoint (d + 1) c.natAbs wLast = Pi.single (Fin.last d) c := by
      ext j
      simp only [walkEndpoint, wLast, Finset.sum_apply, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, PaperLib.ProbabilityTheory.latticeSignedBasis_apply,
        Pi.single_apply]
      by_cases hj : j = Fin.last d
      · subst hj
        simp only [↓reduceIte, b]
        by_cases hc : 0 ≤ c
        · simp only [hc, decide_true, ↓reduceIte, mul_one]
          omega
        · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, mul_neg, mul_one]
          omega
      · simp [hj]
    rw [h1, h2]
    ext j
    induction j using Fin.lastCases with
    | last => simp [c]
    | cast j =>
      simp only [Pi.add_apply, Fin.lastCases_castSucc, Pi.single_apply]
      rw [ite_eq_right (Fin.castSucc_ne_last j), add_zero]

private lemma walkEndpoint_alternating (d : ℕ) [NeZero d] (k : ℕ) :
    walkEndpoint d (2 * k) (fun t ↦ (0, decide (Even (t : ℕ)))) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    have hcast :=
      walkEndpoint_cast hk (fun t : Fin (2 * k + 1 + 1) ↦ ((0 : Fin d), decide (Even (t : ℕ))))
    simp only [Fin.val_cast] at hcast
    rw [hcast]
    simp only [walkEndpoint, Fin.sum_univ_castSucc]
    have hprev : ∑ x : Fin (2 * k),
        PaperLib.ProbabilityTheory.latticeSignedBasis d
          ((0 : Fin d), decide (Even (x : ℕ))) = 0 := by
      simpa [walkEndpoint] using ih
    have heven : Even (2 * k) := even_two_mul k
    have hodd : ¬Even (2 * k + 1) := Nat.not_even_iff_odd.mpr (odd_two_mul_add_one k)
    simp only [Fin.val_castSucc, Fin.val_last, heven, hodd, decide_true,
      decide_false, PaperLib.ProbabilityTheory.latticeSignedBasis_true,
      PaperLib.ProbabilityTheory.latticeSignedBasis_false]
    rw [hprev, zero_add, add_neg_cancel]

private lemma exists_zero_walk_two_mul (d : ℕ) [NeZero d] (k : ℕ) :
    ∃ w : Fin (2 * k) → Fin d × Bool, walkEndpoint d (2 * k) w = 0 :=
  ⟨_, walkEndpoint_alternating d k⟩

/-- Exact characterization of $P_n^d$ (Section 1 of the paper): for $d \ge 1$, a point
$x \in \mathbb{Z}^d$ is reachable in $n$ steps iff $\|x\|_1 \le n$ and $n - \|x\|_1$ is even. -/
theorem mem_walkPosSet_iff {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (x : Fin d → ℤ) :
    x ∈ walkPosSet d n ↔ l1Norm x ≤ n ∧ Even (n - l1Norm x) := by
  refine ⟨mem_walkPosSet_mp, ?_⟩
  rintro ⟨hle, ⟨k, hk⟩⟩
  have hne : NeZero d := ⟨by omega⟩
  have hn : n = l1Norm x + 2 * k := by omega
  obtain ⟨w1, hw1⟩ := exists_walk_of_l1Norm_eq x
  obtain ⟨w2, hw2⟩ := exists_zero_walk_two_mul d k
  rw [mem_walkPosSet_iff_exists]
  refine ⟨fun t ↦ (Fin.append w1 w2) (t.cast hn), ?_⟩
  rw [walkEndpoint_cast hn (Fin.append w1 w2), walkEndpoint_append, hw1, hw2, add_zero]

/-- Every reachable position $x \in P_n^d$ lies inside the closed $L_1$-norm ball $B^1(n)$ of
radius $n$ around the origin in `PiLp 1 (fun _ : Fin d ↦ ℝ)` (Section 1). -/
theorem mem_closedBall_of_mem_walkPosSet {d n : ℕ} {x : Fin d → ℤ} (hx : x ∈ walkPosSet d n) :
    WithLp.toLp 1 (fun i : Fin d ↦ (x i : ℝ)) ∈
      Metric.closedBall (0 : PiLp 1 (fun _ : Fin d ↦ ℝ)) (n : ℝ) :=
  (l1Norm_le_iff_mem_closedBall x).mp (mem_walkPosSet_mp hx).1

end L1Characterization

/-! ### Base Case $d = 1$ and Figure 2 Example $P_2^2$ -/

section BaseCases

/-- In dimension $d = 1$, $P_n^1$ has cardinality $|P_n^1| = n + 1$ (Section 2). -/
@[simp, grind =]
theorem card_walkPosSet_one (n : ℕ) : (walkPosSet 1 n).card = n + 1 := by
  have himg : walkPosSet 1 n =
      (Finset.range (n + 1)).image (fun k : ℕ ↦ fun _ : Fin 1 ↦ 2 * (k : ℤ) - n) := by
    ext x
    rw [mem_walkPosSet_iff (by omega) n x, Finset.mem_image]
    simp only [Finset.mem_range, l1Norm, Fin.sum_univ_one]
    constructor
    · rintro ⟨hle, ⟨m, hm⟩⟩
      have hpar : ∃ k : ℕ, k ≤ n ∧ x 0 = 2 * (k : ℤ) - n := by
        rcases le_or_gt 0 (x 0) with hx0 | hx0
        · refine ⟨(n + (x 0).natAbs) / 2, by omega, ?_⟩
          omega
        · refine ⟨(n - (x 0).natAbs) / 2, by omega, ?_⟩
          omega
      rcases hpar with ⟨k, hk, hxk⟩
      refine ⟨k, Nat.lt_succ_of_le hk, funext fun i ↦ ?_⟩
      fin_cases i; exact hxk.symm
    · rintro ⟨k, hk, rfl⟩
      have hkn : k ≤ n := Nat.lt_succ_iff.mp hk
      have hle : ((2 * (k : ℤ) - n).natAbs) ≤ n := by omega
      refine ⟨hle, ?_⟩
      rw [Nat.even_sub hle, Nat.even_iff, Nat.even_iff]
      rcases le_or_gt (n : ℤ) (2 * (k : ℤ)) with h | h <;> omega
  rw [himg, Finset.card_image_of_injective _ (fun a b h ↦ by
    have h0 := congrFun h 0
    omega), Finset.card_range]

/-- Explicit check from Section 2 (Figure 2): $|P_2^2| = 9$. -/
theorem card_walkPosSet_two_two : (walkPosSet 2 2).card = 9 := by
  have himg : walkPosSet 2 2 =
      Finset.filter (fun x : Fin 2 → ℤ ↦
        l1Norm x ≤ 2 ∧ Even (2 - l1Norm x))
        (Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (-2 : ℤ) 2) := by
    ext x
    rw [mem_walkPosSet_iff (by omega) 2 x, Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun h ↦ ⟨fun i ↦ ?_, h⟩, fun h ↦ h.2⟩
    have hle := h.1
    simp only [l1Norm, Fin.sum_univ_two] at hle
    fin_cases i <;> simp <;> omega
  rw [himg]
  decide

end BaseCases

/-! ### Slicing Recurrence (Equation 1) and Low-Dimensional Formulas -/

section SlicingRecurrence

private lemma card_walkPosSet_succ_fiber (d : ℕ) (hd : 1 ≤ d) (n : ℕ) (z : ℤ)
    (hz : z ∈ Finset.Icc (-(n : ℤ)) n) :
    (Finset.filter (fun x : Fin (d + 1) → ℤ ↦ x (Fin.last d) = z)
        (walkPosSet (d + 1) n)).card =
      (walkPosSet d (n - z.natAbs)).card := by
  have hz_le : z.natAbs ≤ n := by
    rw [Finset.mem_Icc] at hz
    omega
  apply Finset.card_bij
    (fun x _ i ↦ x i.castSucc)
    (fun x hx ↦ ?_)
    (fun x₁ hx₁ x₂ hx₂ h ↦ ?_)
    (fun y hy ↦ ?_)
  · rw [Finset.mem_filter, mem_walkPosSet_iff (by omega) n x] at hx
    rw [mem_walkPosSet_iff hd (n - z.natAbs)]
    rcases hx with ⟨⟨hle, heven⟩, hxlast⟩
    rw [l1Norm_snoc, hxlast] at hle heven
    refine ⟨by omega, ?_⟩
    rwa [Nat.sub_sub, add_comm z.natAbs]
  · rw [Finset.mem_filter] at hx₁ hx₂
    ext i
    induction i using Fin.lastCases with
    | last => exact hx₁.2.trans hx₂.2.symm
    | cast i => exact congrFun h i
  · rw [mem_walkPosSet_iff hd (n - z.natAbs)] at hy
    refine ⟨Fin.snoc y z, Finset.mem_filter.mpr ⟨?_, by simp⟩, ?_⟩
    · rw [mem_walkPosSet_iff (by omega) n, l1Norm_snoc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      have hy1 := hy.1
      have hy2 := hy.2
      change l1Norm y + z.natAbs ≤ n ∧ Even (n - (l1Norm y + z.natAbs))
      refine ⟨by omega, ?_⟩
      rw [add_comm _ z.natAbs, ← Nat.sub_sub]
      exact hy2
    · ext i; simp

/-- Slicing recurrence for $|P_n^{d+1}|$ (Section 2, Equation 1): for all $d \ge 1$ and
$n \in \mathbb{N}$, $|P_n^{d+1}| = |P_n^d| + 2 \sum_{k=0}^{n-1} |P_k^d|$. -/
theorem card_walkPosSet_succ {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    (walkPosSet (d + 1) n).card =
      (walkPosSet d n).card + 2 * ∑ k ∈ Finset.range n, (walkPosSet d k).card := by
  have hpart : (walkPosSet (d + 1) n).card =
      ∑ z ∈ Finset.Icc (-(n : ℤ)) n,
        (Finset.filter (fun x : Fin (d + 1) → ℤ ↦ x (Fin.last d) = z)
          (walkPosSet (d + 1) n)).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro x hx
    rw [Finset.mem_coe, mem_walkPosSet_iff (by omega) n x, l1Norm_snoc] at hx
    rw [Finset.mem_coe, Finset.mem_Icc]
    dsimp only
    omega
  rw [hpart]
  have hcongr : ∑ z ∈ Finset.Icc (-(n : ℤ)) n,
        (Finset.filter (fun x : Fin (d + 1) → ℤ ↦ x (Fin.last d) = z)
          (walkPosSet (d + 1) n)).card =
      ∑ z ∈ Finset.Icc (-(n : ℤ)) n, (walkPosSet d (n - z.natAbs)).card :=
    Finset.sum_congr rfl fun z hz ↦ card_walkPosSet_succ_fiber d hd n z hz
  rw [hcongr]
  have hsplit : Finset.Icc (-(n : ℤ)) n =
      Finset.Icc (-(n : ℤ)) (-1) ∪ {0} ∪ Finset.Icc (1 : ℤ) n := by
    ext z
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]
    omega
  have hdisj1 : Disjoint (Finset.Icc (-(n : ℤ)) (-1)) ({0} : Finset ℤ) := by
    rw [Finset.disjoint_singleton_right, Finset.mem_Icc]; omega
  have hdisj2 : Disjoint (Finset.Icc (-(n : ℤ)) (-1) ∪ {0}) (Finset.Icc (1 : ℤ) n) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton] at hz1 hz2
    omega
  rw [hsplit, Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
  have hzero : (walkPosSet d (n - (0 : ℤ).natAbs)).card = (walkPosSet d n).card := by simp
  have hpos : ∑ z ∈ Finset.Icc (1 : ℤ) n, (walkPosSet d (n - z.natAbs)).card =
      ∑ k ∈ Finset.range n, (walkPosSet d k).card := by
    apply Finset.sum_bij (fun z _ ↦ n - z.natAbs)
    · intro z hz
      rw [Finset.mem_Icc] at hz
      rw [Finset.mem_range]
      omega
    · intro z₁ hz₁ z₂ hz₂ h
      rw [Finset.mem_Icc] at hz₁ hz₂
      omega
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨(n - k : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro z _; rfl
  have hneg : ∑ z ∈ Finset.Icc (-(n : ℤ)) (-1), (walkPosSet d (n - z.natAbs)).card =
      ∑ k ∈ Finset.range n, (walkPosSet d k).card := by
    apply Finset.sum_bij (fun z _ ↦ n - z.natAbs)
    · intro z hz
      rw [Finset.mem_Icc] at hz
      rw [Finset.mem_range]
      omega
    · intro z₁ hz₁ z₂ hz₂ h
      rw [Finset.mem_Icc] at hz₁ hz₂
      omega
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨-((n - k : ℤ)), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro z _; rfl
  rw [hzero, hpos, hneg]
  ring

/-- Alternative form of the slicing recurrence (Section 2, Equation 1) in `ℕ`:
$|P_n^{d+1}| = 2 \sum_{k=0}^n |P_k^d| - |P_n^d|$. -/
theorem card_walkPosSet_succ_alt {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    (walkPosSet (d + 1) n).card =
      2 * ∑ k ∈ Finset.range (n + 1), (walkPosSet d k).card - (walkPosSet d n).card := by
  rw [card_walkPosSet_succ hd n, Finset.sum_range_succ, mul_add]
  omega

/-- Rational-valued alternative form of the slicing recurrence (Section 2, Equation 1):
$|P_n^{d+1}| = 2 \sum_{k=0}^n |P_k^d| - |P_n^d|$ in `ℚ`. -/
theorem card_walkPosSet_succ_rat {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    ((walkPosSet (d + 1) n).card : ℚ) =
      2 * ∑ k ∈ Finset.range (n + 1), ((walkPosSet d k).card : ℚ) - (walkPosSet d n).card := by
  have h := card_walkPosSet_succ hd n
  have hq : ((walkPosSet (d + 1) n).card : ℚ) =
      (walkPosSet d n).card + 2 * ∑ k ∈ Finset.range n, ((walkPosSet d k).card : ℚ) := by
    exact_mod_cast h
  rw [hq, Finset.sum_range_succ]
  ring

/-- Explicit formula for $d = 2$ (Section 2): $|P_n^2| = (n + 1)^2$. -/
@[simp, grind =]
theorem card_walkPosSet_two (n : ℕ) : (walkPosSet 2 n).card = (n + 1) ^ 2 := by
  rw [card_walkPosSet_succ (d := 1) (by omega) n]
  simp only [card_walkPosSet_one]
  have hsum : 2 * ∑ k ∈ Finset.range n, (k + 1) = n * (n + 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  rw [hsum]
  ring

/-- Integral polynomial identity for $d = 3$ (Section 2):
$3 |P_n^3| = 2 n^3 + 6 n^2 + 7 n + 3$. -/
theorem card_walkPosSet_three_mul (n : ℕ) :
    3 * (walkPosSet 3 n).card = 2 * n ^ 3 + 6 * n ^ 2 + 7 * n + 3 := by
  rw [card_walkPosSet_succ (d := 2) (by omega) n]
  simp only [card_walkPosSet_two]
  have hsum : 3 * (2 * ∑ k ∈ Finset.range n, (k + 1) ^ 2) = n * (n + 1) * (2 * n + 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, mul_add, ih]
      ring
  rw [mul_add, hsum]
  ring

/-- Rational closed-form formula for $d = 3$ (Section 2):
$|P_n^3| = \frac{2}{3} n^3 + 2 n^2 + \frac{7}{3} n + 1$. -/
theorem card_walkPosSet_three (n : ℕ) :
    ((walkPosSet 3 n).card : ℚ) = 2 / 3 * n ^ 3 + 2 * n ^ 2 + 7 / 3 * n + 1 := by
  have h : (3 : ℚ) * ((walkPosSet 3 n).card : ℚ) =
      2 * (n : ℚ) ^ 3 + 6 * (n : ℚ) ^ 2 + 7 * (n : ℚ) + 3 := by
    exact_mod_cast card_walkPosSet_three_mul n
  linarith

/-- Integral polynomial identity for $d = 4$ (Section 4 example verified from the recurrence):
$3 |P_n^4| = n^4 + 4 n^3 + 8 n^2 + 8 n + 3$. -/
theorem card_walkPosSet_four_mul (n : ℕ) :
    3 * (walkPosSet 4 n).card = n ^ 4 + 4 * n ^ 3 + 8 * n ^ 2 + 8 * n + 3 := by
  rw [card_walkPosSet_succ (d := 3) (by omega) n]
  have heval : 2 * ∑ k ∈ Finset.range n, (2 * k ^ 3 + 6 * k ^ 2 + 7 * k + 3) =
      n ^ 4 + 2 * n ^ 3 + 2 * n ^ 2 + n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hsum : 3 * ∑ k ∈ Finset.range n, (walkPosSet 3 k).card =
      ∑ k ∈ Finset.range n, (2 * k ^ 3 + 6 * k ^ 2 + 7 * k + 3) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ card_walkPosSet_three_mul k
  have h3 := card_walkPosSet_three_mul n
  calc
    3 * ((walkPosSet 3 n).card + 2 * ∑ k ∈ Finset.range n, (walkPosSet 3 k).card)
      = 3 * (walkPosSet 3 n).card +
          2 * (3 * ∑ k ∈ Finset.range n, (walkPosSet 3 k).card) := by ring
    _ = (2 * n ^ 3 + 6 * n ^ 2 + 7 * n + 3) +
          (n ^ 4 + 2 * n ^ 3 + 2 * n ^ 2 + n) := by rw [h3, hsum, heval]
    _ = n ^ 4 + 4 * n ^ 3 + 8 * n ^ 2 + 8 * n + 3 := by ring

/-- Rational closed-form formula for $d = 4$ (Section 4):
$|P_n^4| = \frac{1}{3} n^4 + \frac{4}{3} n^3 + \frac{8}{3} n^2 + \frac{8}{3} n + 1$. -/
theorem card_walkPosSet_four (n : ℕ) :
    ((walkPosSet 4 n).card : ℚ) =
      1 / 3 * n ^ 4 + 4 / 3 * n ^ 3 + 8 / 3 * n ^ 2 + 8 / 3 * n + 1 := by
  have h : (3 : ℚ) * ((walkPosSet 4 n).card : ℚ) =
      (n : ℚ) ^ 4 + 4 * (n : ℚ) ^ 3 + 8 * (n : ℚ) ^ 2 + 8 * (n : ℚ) + 3 := by
    exact_mod_cast card_walkPosSet_four_mul n
  linarith

end SlicingRecurrence

end Papers.arxiv_2210_00408
