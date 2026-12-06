module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pagdame Tiebekabe, Serge Adonsou, "On
   Pillai's problem involving two linear recurrent sequences : Padovan and Fibonacci",
   arXiv:2207.11331, https://arxiv.org/abs/2207.11331v1, DOI:
   https://doi.org/10.26637/mjm1003/003. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_11331.PadovanFibonacci
import Mathlib.Tactic

/-!
# Certified Finite Search and Table of Multi-Representable Differences

This module formalizes the finite classification of all solutions to the Pillai-type Diophantine
equation $\mathcal{P}_m - F_n = \mathcal{P}_{m_1} - F_{n_1}$ for $n \le 317$ under standard Lean
axioms, matching Table 1 and the 35 values of $c$ in the main theorem of `arXiv:2207.11331v1`.

## Proof architecture

1. **Public specification (`pillaiTable`, `pillaiValues`)**: We record the 35 integers $c$ admitting
   at least two representations $c = \mathcal{P}_m - F_n$ with $m > 3$ and $n > 1$, together with
   all corresponding index pairs $(m, n)$ from Table 1, and verify existence of distinct
   representations (`pillaiValues_has_two_reps`) and exactness on every listed pair
   (`pillaiTable_sound`).
2. **Reduction to $4 \le m_1 < m \le 550$ and $2 \le n_1 < n \le 317$**: For any distinct pairs
   $(m_1, n_1) \ne (m, n)$ with $m_1, m > 3$, $n_1, n > 1$, and $n \le 317$ (after ordering
   $m_1 \le m$), strict monotonicity of $\mathcal{P}$ on $[4, \infty)$ and of $F$ on $[2, \infty)$
   forces $4 \le m_1 < m$ and $2 \le n_1 < n \le 317$. Moreover, the five-step gap bound
   $\mathcal{P}_{m-5} \le \mathcal{P}_m - \mathcal{P}_{m_1} = F_n - F_{n_1} < F_n \le F_{317}$
   combined with $F_{317} < \mathcal{P}_{546}$ forces $m \le 550$, together with the window bounds
   $F_{n-2} + 2 \le \mathcal{P}_m$ and $\mathcal{P}_{m-5} + 1 \le F_n$.
3. **Two-pointer monotone scan with segment-tree binary search**: Rather than evaluating a naive
   four-dimensional loop, we build balanced segment trees over $(\mathcal{P}_4, \dots,
   \mathcal{P}_{550})$ and $(F_2, \dots, F_{317})$, advance a monotone two-pointer window across
   $5 \le m \le 550$, prune the inner difference loops via bounded history lists with explicit
   under-fuel soundness guards, and prove that every sound pass of the boolean verifier implies
   membership in `pillaiTable` (`pillai_table_complete_le_317`).

## Main declarations

* `Papers.arxiv_2207_11331.pillaiValues`: the 35 integers $c$ having at least two representations
  as $\mathcal{P}_m - F_n$ with $m > 3$ and $n > 1$.
* `Papers.arxiv_2207_11331.pillaiTable`: the full Table 1 association list mapping each $c \in
  \mathrm{pillaiValues}$ to all of its representations $(m, n)$ with $m > 3$, $n > 1$, $n \le 317$.
* `Papers.arxiv_2207_11331.pillaiTable_sound`: every pair $(m, n)$ listed in `pillaiTable` under
  key $c$ satisfies $m > 3$, $n > 1$, and $(\mathcal{P}_m : \mathbb{Z}) - F_n = c$.
* `Papers.arxiv_2207_11331.pillaiValues_has_two_reps`: every $c \in \mathrm{pillaiValues}$ admits
  at least two distinct pairs $(m_1, n_1) \ne (m, n)$ with $m_1, m > 3$, $n_1, n > 1$, and
  $\mathcal{P}_m - F_n = \mathcal{P}_{m_1} - F_{n_1} = c$.
* `Papers.arxiv_2207_11331.pillai_padovan_le_550_of_fib_le_317`: if $4 \le m_1 < m$,
  $2 \le n_1 < n \le 317$, and $\mathcal{P}_m - F_n = \mathcal{P}_{m_1} - F_{n_1}$, then
  $m \le 550$.
* `Papers.arxiv_2207_11331.pillai_table_complete_le_317`: ordered completeness of `pillaiTable`
  for $4 \le m_1 < m \le 550$ and $2 \le n_1 < n \le 317$.
* `Papers.arxiv_2207_11331.pillai_finite_search_le_317`: symmetric finite-search classification
  for all distinct pairs $(m_1, n_1) \ne (m, n)$ with $m_1, m > 3$, $n_1, n > 1$, and
  $\max(n_1, n) \le 317$.

## Source correspondence

* Section 1 (`\label{ppth:principal}`, lines 122–127): `pillaiValues`,
  `pillaiValues_has_two_reps`.
* Section 3 (`ppsec3`, lines 231–248) and Table 1 (`\label{pplist}`, lines 600–678):
  `pillaiTable`, `pillaiTable_sound`, `pillai_padovan_le_550_of_fib_le_317`,
  `pillai_table_complete_le_317`, `pillai_finite_search_le_317`.

## Formalization Notes

None for the Table 1 list of 35 values of $c$ and their representations $(m, n)$ (on line 248 the
prose writes "If $n < 300$, then $m \le 190$" with the ratio inverted relative to
$\log_\alpha(\delta^{300}) \approx 513$; our certified search covers the full range $n \le 317$ and
$m \le 550$ required by the Baker–Davenport reduction, confirming that no solutions exist with
$m \ge 25$).
-/

public section

namespace Papers.arxiv_2207_11331

/-! ## 1. Table 1 Data and Forward Soundness -/

/-- The 35 integers $c$ admitting at least two representations of the form $\mathcal{P}_m - F_n$
with $m > 3$ and $n > 1$. -/
def pillaiValues : List ℤ :=
  [-226, -82, -52, -30, -27, -18, -9, -6, -5, -4, -3, -1, 0, 1, 2, 3, 4, 6,
   7, 8, 10, 11, 13, 15, 16, 20, 25, 31, 32, 36, 44, 52, 62, 111, 262]

/-- Explicit definition of `pillaiValues`. -/
theorem pillaiValues_def :
    pillaiValues =
      [-226, -82, -52, -30, -27, -18, -9, -6, -5, -4, -3, -1, 0, 1, 2, 3, 4, 6,
       7, 8, 10, 11, 13, 15, 16, 20, 25, 31, 32, 36, 44, 52, 62, 111, 262] := by
  rfl

/-- Association table recording, for each $c \in \mathrm{pillaiValues}$, all index pairs $(m, n)$
with $m > 3$ and $n > 1$ satisfying $\mathcal{P}_m - F_n = c$. -/
def pillaiTable : List (ℤ × List (ℕ × ℕ)) :=
  [(-226, [(8, 13), (19, 14)]), (-82, [(8, 11), (19, 13)]),
   (-52, [(5, 10), (14, 11)]), (-30, [(6, 9), (18, 12)]),
   (-27, [(8, 9), (13, 10)]), (-18, [(5, 8), (11, 9), (14, 10)]),
   (-9, [(6, 7), (10, 8)]), (-6, [(4, 6), (8, 7), (13, 9), (15, 10)]),
   (-5, [(5, 6), (11, 8)]), (-4, [(6, 6), (9, 7)]),
   (-3, [(4, 5), (7, 6), (17, 11)]), (-1, [(4, 4), (6, 5), (8, 6), (10, 7)]),
   (0, [(4, 3), (5, 4), (7, 5), (12, 8)]), (1, [(4, 2), (5, 3), (6, 4), (9, 6)]),
   (2, [(5, 2), (6, 3), (7, 4), (8, 5)]), (3, [(6, 2), (7, 3), (11, 7), (14, 9)]),
   (4, [(7, 2), (8, 4), (9, 5), (10, 6)]), (6, [(8, 2), (9, 4), (24, 15)]),
   (7, [(9, 3), (10, 5), (13, 8), (19, 12)]), (8, [(9, 2), (11, 6), (12, 7)]),
   (10, [(10, 3), (16, 10)]), (11, [(10, 2), (11, 5)]),
   (13, [(11, 4), (12, 6)]), (15, [(11, 2), (13, 7), (15, 9)]),
   (16, [(12, 5), (14, 8)]), (20, [(12, 2), (13, 6)]),
   (25, [(13, 4), (18, 11)]), (31, [(16, 9), (17, 10)]),
   (32, [(14, 5), (21, 13)]), (36, [(14, 2), (15, 7)]),
   (44, [(15, 5), (16, 8)]), (52, [(16, 7), (17, 9)]),
   (62, [(16, 4), (19, 11)]), (111, [(18, 4), (20, 11)]),
   (262, [(21, 4), (22, 11)])]

/-- Explicit definition of `pillaiTable`. -/
theorem pillaiTable_def :
    pillaiTable.length = 35 ∧ pillaiTable.map Prod.fst = pillaiValues := by
  decide

private def checkTableSound : Bool :=
  pillaiTable.all fun (c, ps) ↦
    decide (2 ≤ ps.length) && ps.Nodup &&
      ps.all fun (m, n) ↦
        decide (3 < m ∧ 1 < n ∧ (padovan m : ℤ) - (Nat.fib n : ℤ) = c)

private theorem checkTableSound_eq_true : checkTableSound = true := by
  decide

/-- Every entry $(c, \mathrm{ps})$ in `pillaiTable` has at least two distinct pairs, and every
$(m, n) \in \mathrm{ps}$ satisfies $m > 3$, $n > 1$, and $(\mathcal{P}_m : \mathbb{Z}) - F_n = c$.
-/
theorem pillaiTable_sound {c : ℤ} {ps : List (ℕ × ℕ)} (hrow : (c, ps) ∈ pillaiTable) :
    2 ≤ ps.length ∧ ps.Nodup ∧
      ∀ m n, (m, n) ∈ ps → 3 < m ∧ 1 < n ∧ (padovan m : ℤ) - (Nat.fib n : ℤ) = c := by
  have hall := List.all_eq_true.mp checkTableSound_eq_true (c, ps) hrow
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Prod.forall] at hall
  exact ⟨hall.1.1, hall.1.2, hall.2⟩

/-- Every $c \in \mathrm{pillaiValues}$ has at least two distinct representations as
$(\mathcal{P}_m : \mathbb{Z}) - F_n$ with $m > 3$ and $n > 1$. -/
theorem pillaiValues_has_two_reps {c : ℤ} (hc : c ∈ pillaiValues) :
    ∃ m₁ n₁ m n : ℕ,
      3 < m₁ ∧ 1 < n₁ ∧ 3 < m ∧ 1 < n ∧ (m₁, n₁) ≠ (m, n) ∧
        (padovan m₁ : ℤ) - (Nat.fib n₁ : ℤ) = c ∧
        (padovan m : ℤ) - (Nat.fib n : ℤ) = c := by
  rw [← pillaiTable_def.2, List.mem_map] at hc
  obtain ⟨⟨c', ps⟩, hmem, rfl⟩ := hc
  obtain ⟨hlen, hnodup, hps⟩ := pillaiTable_sound hmem
  rcases ps with _ | ⟨⟨m₁, n₁⟩, _ | ⟨⟨m, n⟩, rest⟩⟩
  · simp at hlen
  · simp at hlen
  · rw [List.nodup_cons] at hnodup
    have hne : (m₁, n₁) ≠ (m, n) := fun heq ↦ hnodup.1 (by simp [heq])
    have h1 := hps m₁ n₁ (by simp)
    have h2 := hps m n (by simp)
    exact ⟨m₁, n₁, m, n, h1.1, h1.2.1, h2.1, h2.2.1, hne, h1.2.2, h2.2.2⟩

/-! ## 2. Index Ordering and Upper Bound $m \le 550$ from $n \le 317$ -/

private def forceNat {α : Type} (n : ℕ) (x : α) : α :=
  if Nat.beq n 0 then x else x

private lemma forceNat_eq {α : Type} (n : ℕ) (x : α) : forceNat n x = x := by
  unfold forceNat
  split_ifs <;> rfl

private def fibStep : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a
  | k + 1, a, b =>
    let s := a + b
    forceNat s (fibStep k b s)

private lemma fibStep_spec (k i : ℕ) :
    fibStep k (Nat.fib i) (Nat.fib (i + 1)) = Nat.fib (i + k) := by
  induction k generalizing i with
  | zero => simp [fibStep]
  | succ k ih =>
    simp only [fibStep, forceNat_eq]
    have hrec : Nat.fib i + Nat.fib (i + 1) = Nat.fib (i + 2) := Nat.fib_add_two.symm
    rw [hrec, ih (i + 1)]
    congr 1
    omega

private def padStep : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a, _, _ => a
  | k + 1, a, b, c =>
    let s := a + b
    forceNat s (padStep k b c s)

private lemma padStep_spec (k i : ℕ) :
    padStep k (padovan i) (padovan (i + 1)) (padovan (i + 2)) = padovan (i + k) := by
  induction k generalizing i with
  | zero => simp [padStep]
  | succ k ih =>
    simp only [padStep, forceNat_eq]
    have hrec : padovan i + padovan (i + 1) = padovan (i + 3) := by
      rw [add_comm, ← padovan_add_three]
    rw [hrec, ih (i + 1)]
    congr 1
    omega

private def fibIter : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, p => p
  | k + 1, (a, b) => fibIter k (fibStep 32 a b, fibStep 32 b (a + b))

private lemma fibIter_spec (k i : ℕ) :
    fibIter k (Nat.fib i, Nat.fib (i + 1)) = (Nat.fib (i + 32 * k), Nat.fib (i + 32 * k + 1)) := by
  induction k generalizing i with
  | zero => simp [fibIter]
  | succ k ih =>
    simp only [fibIter]
    have h2 : Nat.fib i + Nat.fib (i + 1) = Nat.fib (i + 2) := Nat.fib_add_two.symm
    rw [h2, fibStep_spec 32 i, fibStep_spec 32 (i + 1),
      show i + 1 + 32 = (i + 32) + 1 by omega, ih (i + 32)]
    congr 2 <;> omega

private def padIter : ℕ → ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  | 0, t => t
  | k + 1, (a, b, c) =>
    padIter k (padStep 32 a b c, padStep 32 b c (a + b), padStep 32 c (a + b) (b + c))

private lemma padIter_spec (k i : ℕ) :
    padIter k (padovan i, padovan (i + 1), padovan (i + 2)) =
      (padovan (i + 32 * k), padovan (i + 32 * k + 1), padovan (i + 32 * k + 2)) := by
  induction k generalizing i with
  | zero => simp [padIter]
  | succ k ih =>
    simp only [padIter]
    have h3 : padovan i + padovan (i + 1) = padovan (i + 3) := by
      rw [add_comm, ← padovan_add_three]
    have h4 : padovan (i + 1) + padovan (i + 2) = padovan (i + 4) := by
      rw [add_comm, ← padovan_add_three]
    rw [h3, h4, padStep_spec 32 i, padStep_spec 32 (i + 1), padStep_spec 32 (i + 2),
      show i + 1 + 32 = (i + 32) + 1 by omega, show i + 2 + 32 = (i + 32) + 2 by omega,
      ih (i + 32)]
    ext <;> dsimp only
    · congr 1; omega
    · congr 1; omega
    · congr 1; omega

private def checkFib317LtPad546 : Bool :=
  let f := fibIter 9 (0, 1)
  let p := padIter 17 (1, 1, 1)
  Nat.ble (fibStep 29 f.1 f.2 + 1) (padStep 2 p.1 p.2.1 p.2.2)

private theorem checkFib317LtPad546_eq_true : checkFib317LtPad546 = true := by
  decide +kernel

private theorem fib_317_lt_padovan_546 : Nat.fib 317 < padovan 546 := by
  have h : fibStep 29 (fibIter 9 (0, 1)).1 (fibIter 9 (0, 1)).2 + 1 ≤
      padStep 2 (padIter 17 (1, 1, 1)).1 (padIter 17 (1, 1, 1)).2.1
        (padIter 17 (1, 1, 1)).2.2 :=
    Nat.ble_eq.mp checkFib317LtPad546_eq_true
  have hf0 : ((0 : ℕ), (1 : ℕ)) = (Nat.fib 0, Nat.fib (0 + 1)) := by decide
  have hp0 : ((1 : ℕ), (1 : ℕ), (1 : ℕ)) = (padovan 0, padovan (0 + 1), padovan (0 + 2)) := by
    decide
  have hf9 : fibIter 9 (0, 1) = (Nat.fib 288, Nat.fib 289) := by
    rw [hf0, fibIter_spec 9 0]
  have hp17 : padIter 17 (1, 1, 1) = (padovan 544, padovan 545, padovan 546) := by
    rw [hp0, padIter_spec 17 0]
  have hlhs : fibStep 29 (fibIter 9 (0, 1)).1 (fibIter 9 (0, 1)).2 = Nat.fib 317 := by
    rw [hf9]
    exact fibStep_spec 29 288
  have hrhs : padStep 2 (padIter 17 (1, 1, 1)).1 (padIter 17 (1, 1, 1)).2.1
      (padIter 17 (1, 1, 1)).2.2 = padovan 546 := by
    rw [hp17]
    exact padStep_spec 2 544
  omega

/-- If $4 \le m_1 < m$, $2 \le n_1 < n \le 317$, and
$(\mathcal{P}_m : \mathbb{Z}) - F_n = (\mathcal{P}_{m_1} : \mathbb{Z}) - F_{n_1}$, then $m \le 550$,
$F_{n-2} + 2 \le \mathcal{P}_m$, and $\mathcal{P}_{m-5} + 1 \le F_n$. -/
theorem pillai_padovan_le_550_of_fib_le_317 {m₁ n₁ m n : ℕ}
    (hm₁ : 4 ≤ m₁) (hmm : m₁ < m) (hn₁ : 2 ≤ n₁) (hnn : n₁ < n) (hn : n ≤ 317)
    (heq : (padovan m : ℤ) - (Nat.fib n : ℤ) = (padovan m₁ : ℤ) - (Nat.fib n₁ : ℤ)) :
    m ≤ 550 ∧ Nat.fib (n - 2) + 2 ≤ padovan m ∧ padovan (m - 5) + 1 ≤ Nat.fib n := by
  have hpm_lt : padovan m₁ < padovan m :=
    padovan_strictMonoOn (Set.mem_Ici.mpr hm₁) (Set.mem_Ici.mpr (by omega)) hmm
  have hfn_lt : Nat.fib n₁ < Nat.fib n :=
    fib_strictMonoOn (Set.mem_Ici.mpr hn₁) (Set.mem_Ici.mpr (by omega)) hnn
  have heq_nat : padovan m - padovan m₁ = Nat.fib n - Nat.fib n₁ := by omega
  have hm5 : 5 ≤ m := by omega
  have hpad_gap : padovan (m - 5) ≤ padovan m - padovan m₁ :=
    padovan_sub_ge_padovan_sub_five hm5 hmm
  have hfib_gap : Nat.fib (n - 2) ≤ Nat.fib n - Nat.fib n₁ :=
    fib_sub_ge_fib_sub_two (by omega) hnn
  have hpm1_ge : 2 ≤ padovan m₁ := by
    have h4 : padovan 4 = 2 := by decide
    rw [← h4]
    exact padovan_mono hm₁
  have hfn1_ge : 1 ≤ Nat.fib n₁ := Nat.fib_pos.mpr (by omega)
  have hwin1 : Nat.fib (n - 2) + 2 ≤ padovan m := by omega
  have hwin2 : padovan (m - 5) + 1 ≤ Nat.fib n := by omega
  have hm_le : m ≤ 550 := by
    by_contra hgt
    have hm546 : 546 ≤ m - 5 := by omega
    have hp546 : padovan 546 ≤ padovan (m - 5) := padovan_mono hm546
    have hfn317 : Nat.fib n ≤ Nat.fib 317 := Nat.fib_mono hn
    have hlt := fib_317_lt_padovan_546
    omega
  exact ⟨hm_le, hwin1, hwin2⟩

/-! ## 3. Segment Trees and Monotone Two-Pointer Certified Verifier -/

private inductive SegMod where
  | leaf (idx val rem : ℕ)
  | node (maxL : ℕ) (l r : SegMod)

private structure PadExM where
  (idx a b c ra rb rc : ℕ)

private def stepPadExM {α : Type} (s : PadExM) (k : PadExM → α) : α :=
  let i1 := s.idx + 1
  let n := s.a + s.b
  let rn := Nat.land (s.ra + s.rb) 1048575
  forceNat (i1 + n + rn) (k ⟨i1, s.b, s.c, n, s.rb, s.rc, rn⟩)

private def buildPadSegM (limit : ℕ) : ℕ → PadExM → (SegMod × ℕ × PadExM)
  | 0, s =>
    if Nat.ble limit s.idx then (.leaf s.idx s.c s.rc, s.c, s)
    else stepPadExM s (fun s' ↦ (.leaf s.idx s.a s.ra, s.a, s'))
  | d + 1, s =>
    if Nat.ble limit s.idx then (.leaf limit s.c s.rc, s.c, s)
    else
      match buildPadSegM limit d s with
      | (l, maxL, s1) =>
        match buildPadSegM limit d s1 with
        | (r, maxR, s2) => (.node maxL l r, maxR, s2)

private structure FibExM where
  (idx a b ra rb : ℕ)

private def stepFibExM {α : Type} (s : FibExM) (k : FibExM → α) : α :=
  let i1 := s.idx + 1
  let n := s.a + s.b
  let rn := Nat.land (s.ra + s.rb) 1048575
  forceNat (i1 + n + rn) (k ⟨i1, s.b, n, s.rb, rn⟩)

private def buildFibSegM (limit : ℕ) : ℕ → FibExM → (SegMod × ℕ × FibExM)
  | 0, s =>
    if Nat.ble limit s.idx then (.leaf s.idx s.b s.rb, s.b, s)
    else stepFibExM s (fun s' ↦ (.leaf s.idx s.a s.ra, s.a, s'))
  | d + 1, s =>
    if Nat.ble limit s.idx then (.leaf limit s.b s.rb, s.b, s)
    else
      match buildFibSegM limit d s with
      | (l, maxL, s1) =>
        match buildFibSegM limit d s1 with
        | (r, maxR, s2) => (.node maxL l r, maxR, s2)

private def findAddEqM (off target rOff rTarget : ℕ) : SegMod → Option ℕ
  | .leaf idx v rv =>
    if Nat.beq (Nat.land (rv + rOff) 1048575) rTarget && Nat.beq (v + off) target then
      some idx
    else none
  | .node maxL l r =>
    if Nat.ble target (maxL + off) then findAddEqM off target rOff rTarget l
    else findAddEqM off target rOff rTarget r

private def pairEqB (p q : ℕ × ℕ) : Bool :=
  Nat.beq p.1 q.1 && Nat.beq p.2 q.2

private def listMemPairB (p : ℕ × ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | q :: qs => pairEqB p q || listMemPairB p qs

private def matchDiffKeyB (pm fn : ℕ) : ℤ → Bool
  | .ofNat k => Nat.beq pm (fn + k)
  | .negSucc k => Nat.beq (pm + k + 1) fn

private def lookupRowDiffB (pm fn : ℕ) : List (ℤ × List (ℕ × ℕ)) → Option (List (ℕ × ℕ))
  | [] => none
  | (k, ps) :: rest => if matchDiffKeyB pm fn k then some ps else lookupRowDiffB pm fn rest

private def inTableDiffB (pm fn : ℕ) (p1 p2 : ℕ × ℕ) : Bool :=
  match lookupRowDiffB pm fn pillaiTable with
  | none => false
  | some ps => listMemPairB p1 ps && listMemPairB p2 ps

private def takeMaxL {α : Type} : ℕ → List α → List α
  | 0, _ => []
  | _, [] => []
  | k + 1, x :: xs => x :: takeMaxL k xs

private structure HistItem where
  (idx val rem : ℕ)
  deriving DecidableEq

private structure FibEntry where
  (n fn2 fn rfn : ℕ) (hist : List HistItem)

private structure FibChunkOut where
  (entries : List FibEntry) (n f0 f1 f2 rf1 rf2 : ℕ) (hist : List HistItem)

private def buildFibChunk : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List HistItem → FibChunkOut
  | 0, n, f0, f1, f2, rf1, rf2, hist => ⟨[], n, f0, f1, f2, rf1, rf2, hist⟩
  | k + 1, n, f0, f1, f2, rf1, rf2, hist =>
    if Nat.ble 318 n then ⟨[], n, f0, f1, f2, rf1, rf2, hist⟩
    else
      let e : FibEntry := ⟨n, f0, f2, rf2, hist⟩
      let hist' := takeMaxL 17 (⟨n, f2, rf2⟩ :: hist)
      let f3 := f1 + f2
      let rf3 := Nat.land (rf1 + rf2) 1048575
      forceNat (f3 + rf3) (
        let out := buildFibChunk k (n + 1) f1 f2 f3 rf2 rf3 hist'
        ⟨e :: out.entries, out.n, out.f0, out.f1, out.f2, out.rf1, out.rf2, out.hist⟩)

private def buildFibAll : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List HistItem → List FibEntry
  | 0, _, _, _, _, _, _, _ => []
  | chunks + 1, n, f0, f1, f2, rf1, rf2, hist =>
    if Nat.ble 318 n then []
    else
      let out := buildFibChunk 16 n f0 f1 f2 rf1 rf2 hist
      out.entries ++ buildFibAll chunks out.n out.f0 out.f1 out.f2 out.rf1 out.rf2 out.hist

private def checkHistPos (ft : SegMod) (m n pm fn rpm rfn : ℕ) : List HistItem → Bool
  | [] => false
  | [it] =>
    if Nat.ble (it.val + fn) pm then true
    else if Nat.ble 5 it.idx then false
    else
      let rTgt := Nat.land (it.rem + rfn) 1048575
      match findAddEqM pm (it.val + fn) rpm rTgt ft with
      | none => true
      | some n1 =>
        if Nat.ble (n1 + 1) n then inTableDiffB pm fn (it.idx, n1) (m, n) else true
  | it :: rest =>
    if Nat.ble (it.val + fn) pm then true
    else
      let rTgt := Nat.land (it.rem + rfn) 1048575
      let ok :=
        match findAddEqM pm (it.val + fn) rpm rTgt ft with
        | none => true
        | some n1 =>
          if Nat.ble (n1 + 1) n then inTableDiffB pm fn (it.idx, n1) (m, n) else true
      ok && checkHistPos ft m n pm fn rpm rfn rest

private def checkHistNeg (pt : SegMod) (m n pm fn rpm rfn : ℕ) : List HistItem → Bool
  | [] => false
  | [it] =>
    if Nat.ble (it.val + pm) (fn + 1) then true
    else if Nat.ble 3 it.idx then false
    else
      let rTgt := Nat.land (it.rem + rpm) 1048575
      match findAddEqM fn (it.val + pm) rfn rTgt pt with
      | none => true
      | some m1 =>
        if Nat.ble (m1 + 1) m then inTableDiffB pm fn (m1, it.idx) (m, n) else true
  | it :: rest =>
    if Nat.ble (it.val + pm) (fn + 1) then true
    else
      let rTgt := Nat.land (it.rem + rpm) 1048575
      let ok :=
        match findAddEqM fn (it.val + pm) rfn rTgt pt with
        | none => true
        | some m1 =>
          if Nat.ble (m1 + 1) m then inTableDiffB pm fn (m1, it.idx) (m, n) else true
      ok && checkHistNeg pt m n pm fn rpm rfn rest

private def advanceFib (pm5 : ℕ) : List FibEntry → List FibEntry
  | [] => []
  | e :: es => if Nat.ble (pm5 + 1) e.fn then e :: es else advanceFib pm5 es

private def scanFibPrefix (pt ft : SegMod) (m pm rpm : ℕ) (histP : List HistItem) :
    List FibEntry → Bool
  | [] => true
  | e :: es =>
    if Nat.ble (pm + 1) (e.fn2 + 2) then true
    else
      let ok :=
        if Nat.ble e.fn pm then checkHistPos ft m e.n pm e.fn rpm e.rfn histP
        else checkHistNeg pt m e.n pm e.fn rpm e.rfn e.hist
      ok && scanFibPrefix pt ft m pm rpm histP es

private structure PadScan where
  (m p0 p1 p2 p3 p4 p5 rp3 rp4 rp5 : ℕ) (histP : List HistItem) (fibs : List FibEntry)

private def stepPadScan (pt ft : SegMod) (s : PadScan) : Bool × PadScan :=
  let fibs' := advanceFib s.p0 s.fibs
  let ok := scanFibPrefix pt ft s.m s.p5 s.rp5 s.histP fibs'
  let p6 := s.p4 + s.p3
  let rp6 := Nat.land (s.rp4 + s.rp3) 1048575
  let hist' := takeMaxL 26 (⟨s.m, s.p5, s.rp5⟩ :: s.histP)
  forceNat (p6 + rp6)
    (ok, ⟨s.m + 1, s.p1, s.p2, s.p3, s.p4, s.p5, p6, s.rp4, s.rp5, rp6, hist', fibs'⟩)

private def runChunk (pt ft : SegMod) : ℕ → PadScan → Bool × PadScan
  | 0, s => (true, s)
  | k + 1, s =>
    if Nat.ble 551 s.m then (true, s)
    else
      match stepPadScan pt ft s with
      | (ok1, s1) =>
        if ok1 then runChunk pt ft k s1 else (false, s1)

private def runAllChunks (pt ft : SegMod) : ℕ → PadScan → Bool
  | 0, s => Nat.ble 551 s.m
  | chunks + 1, s =>
    if Nat.ble 551 s.m then true
    else
      match runChunk pt ft 16 s with
      | (ok1, s1) => ok1 && runAllChunks pt ft chunks s1

private def checkTwoPointerM : Bool :=
  match buildPadSegM 551 10 ⟨4, 2, 3, 4, 2, 3, 4⟩, buildFibSegM 318 9 ⟨2, 1, 2, 1, 2⟩ with
  | (pt, _, _), (ft, _, _) =>
    let fibs := buildFibAll 22 3 1 1 2 1 2 [⟨2, 1, 1⟩]
    let init : PadScan := ⟨5, 1, 1, 1, 2, 2, 3, 2, 2, 3, [⟨4, 2, 2⟩], fibs⟩
    runAllChunks pt ft 36 init

private theorem checkTwoPointerM_eq_true : checkTwoPointerM = true := by
  decide +kernel

/-! ## 4. Soundness of the Segment Trees and Two-Pointer Verifier -/

private lemma land_mask20_eq_mod (x : ℕ) : Nat.land x 1048575 = x % 1048576 := by
  change x &&& (2 ^ 20 - 1) = x % 2 ^ 20
  exact Nat.and_two_pow_sub_one_eq_mod x 20

private lemma mod20_add (a b : ℕ) :
    Nat.land (a % 1048576 + b % 1048576) 1048575 = (a + b) % 1048576 := by
  rw [land_mask20_eq_mod, Nat.add_mod_mod, Nat.mod_add_mod]

private def SegModInv (seq : ℕ → ℕ) (lo hi : ℕ) : SegMod → Prop
  | .leaf idx v rv =>
    rv = v % 1048576 ∧ ((hi = lo + 1 ∧ idx = lo ∧ v = seq lo) ∨ lo = hi)
  | .node maxL l r =>
    ∃ mid, lo ≤ mid ∧ mid ≤ hi ∧
      (∀ k, lo ≤ k → k < mid → seq k ≤ maxL) ∧
      (∀ k, mid ≤ k → k < hi → maxL < seq k) ∧
      SegModInv seq lo mid l ∧
      SegModInv seq mid hi r

private lemma findAddEqM_complete {seq : ℕ → ℕ} {lo hi : ℕ} {t : SegMod}
    (hinv : SegModInv seq lo hi t)
    {k off target rOff rTarget : ℕ}
    (hk_lo : lo ≤ k) (hk_hi : k < hi)
    (hval : seq k + off = target)
    (hroff : rOff = off % 1048576)
    (hrtgt : rTarget = target % 1048576) :
    findAddEqM off target rOff rTarget t = some k := by
  induction t generalizing lo hi with
  | leaf idx v rv =>
    rcases hinv with ⟨hrv, ⟨rfl, rfl, rfl⟩ | hlo_eq⟩
    · have hk_eq : k = idx := by omega
      subst hk_eq
      simp only [findAddEqM]
      have hrem : Nat.land (seq k % 1048576 + rOff) 1048575 = rTarget := by
        rw [hroff, mod20_add, hval, hrtgt]
      rw [hrv, hrem, hval]
      simp
    · omega
  | node maxL l r ihl ihr =>
    rcases hinv with ⟨mid, hlo_mid, hmid_hi, hleL, hgtR, hinvL, hinvR⟩
    simp only [findAddEqM]
    by_cases hk_mid : k < mid
    · have hble : Nat.ble target (maxL + off) = true := by
        rw [Nat.ble_eq, ← hval]
        exact Nat.add_le_add_right (hleL k hk_lo hk_mid) off
      rw [hble]
      simp only [↓reduceIte]
      exact ihl hinvL hk_lo hk_mid
    · have hmid_le : mid ≤ k := Nat.le_of_not_lt hk_mid
      have hgt : maxL + off < target := by
        rw [← hval]
        exact Nat.add_lt_add_right (hgtR k hmid_le hk_hi) off
      have hble : Nat.ble target (maxL + off) = false := by
        rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]
        omega
      rw [hble]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ihr hinvR hmid_le hk_hi

private def PadExMValid (s : PadExM) : Prop :=
  s.a = padovan s.idx ∧ s.b = padovan (s.idx + 1) ∧ s.c = padovan (s.idx + 2) ∧
    s.ra = s.a % 1048576 ∧ s.rb = s.b % 1048576 ∧ s.rc = s.c % 1048576

private lemma buildPadSegM_spec (limit d : ℕ) (s : PadExM)
    (hs : PadExMValid s) (h4 : 4 ≤ s.idx) (hlim : s.idx ≤ limit) :
    (buildPadSegM limit d s).2.2.idx = min limit (s.idx + 2 ^ d) ∧
      PadExMValid (buildPadSegM limit d s).2.2 ∧
      (∀ k, s.idx ≤ k → k < min limit (s.idx + 2 ^ d) →
        padovan k ≤ (buildPadSegM limit d s).2.1) ∧
      (min limit (s.idx + 2 ^ d) < limit →
        (buildPadSegM limit d s).2.1 < padovan (min limit (s.idx + 2 ^ d))) ∧
      SegModInv padovan s.idx (min limit (s.idx + 2 ^ d)) (buildPadSegM limit d s).1 := by
  induction d generalizing s with
  | zero =>
    rcases hs with ⟨ha, hb, hc, hra, hrb, hrc⟩
    simp only [buildPadSegM, pow_zero]
    by_cases hle : limit ≤ s.idx
    · rw [Nat.ble_eq.mpr hle]
      simp only [↓reduceIte]
      have hmin : min limit (s.idx + 1) = s.idx := by omega
      rw [hmin]
      exact ⟨rfl, ⟨ha, hb, hc, hra, hrb, hrc⟩, fun _ h1 h2 ↦ by omega,
        fun h ↦ by omega, ⟨hrc, Or.inr rfl⟩⟩
    · have hble : Nat.ble limit s.idx = false :=
        Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp hle)
      rw [hble]
      simp only [Bool.false_eq_true, ↓reduceIte, stepPadExM, forceNat_eq]
      have hmin : min limit (s.idx + 1) = s.idx + 1 := by omega
      rw [hmin]
      have hrec : s.a + s.b = padovan (s.idx + 3) := by
        rw [ha, hb, add_comm, ← padovan_add_three]
      have hrn : Nat.land (s.ra + s.rb) 1048575 = (s.a + s.b) % 1048576 := by
        rw [hra, hrb, mod20_add]
      refine ⟨rfl, ⟨hb, hc, hrec, hrb, hrc, hrn⟩, fun k hk1 hk2 ↦ ?_, fun _ ↦ ?_,
        ⟨hra, Or.inl ⟨rfl, rfl, ha⟩⟩⟩
      · have hk_eq : k = s.idx := by omega
        rw [hk_eq, ha]
      · rw [ha]
        exact padovan_strictMonoOn (Set.mem_Ici.mpr h4) (Set.mem_Ici.mpr (by omega)) (by omega)
  | succ d ih =>
    rcases hs with ⟨ha, hb, hc, hra, hrb, hrc⟩
    simp only [buildPadSegM]
    by_cases hle : limit ≤ s.idx
    · rw [Nat.ble_eq.mpr hle]
      simp only [↓reduceIte]
      have hp : 0 < 2 ^ (d + 1) := pow_pos (by positivity) (d + 1)
      have hmin : min limit (s.idx + 2 ^ (d + 1)) = s.idx := by omega
      rw [hmin]
      exact ⟨rfl, ⟨ha, hb, hc, hra, hrb, hrc⟩, fun _ h1 h2 ↦ by omega,
        fun h ↦ by omega, ⟨hrc, Or.inr rfl⟩⟩
    · have hble : Nat.ble limit s.idx = false :=
        Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp hle)
      rw [hble]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hp : 0 < 2 ^ d := pow_pos (by positivity) d
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      have ih1 := ih s ⟨ha, hb, hc, hra, hrb, hrc⟩ h4 hlim
      rcases h1 : buildPadSegM limit d s with ⟨l, maxL, s1⟩
      rw [h1] at ih1
      set mid := min limit (s.idx + 2 ^ d) with hmid_def
      rcases ih1 with ⟨hs1_idx, hs1_val, hleL, hltL, hinvL⟩
      dsimp only at hs1_idx hs1_val hleL hltL hinvL
      have hlo_mid : s.idx ≤ mid := by omega
      have ih2 := ih s1 hs1_val (by omega) (by rw [hs1_idx]; exact min_le_left _ _)
      rcases h2 : buildPadSegM limit d s1 with ⟨r, maxR, s2⟩
      rw [h2] at ih2
      have hmin2 : min limit (s1.idx + 2 ^ d) = min limit (s.idx + 2 ^ (d + 1)) := by
        rw [hs1_idx, hmid_def, hpow]
        omega
      rw [hmin2] at ih2
      set hi := min limit (s.idx + 2 ^ (d + 1)) with hhi_def
      rcases ih2 with ⟨hs2_idx, hs2_val, hleR, hltR, hinvR⟩
      dsimp only at hs2_idx hs2_val hleR hltR hinvR
      rw [hs1_idx] at hleR hinvR
      have hmid_hi : mid ≤ hi := by omega
      refine ⟨hs2_idx, hs2_val, fun k hk1 hk2 ↦ ?_, fun hhi_lt ↦ ?_,
        ⟨mid, hlo_mid, hmid_hi, hleL, fun k hk1 hk2 ↦ ?_, hinvL, hinvR⟩⟩
      · by_cases hmid_lt_hi : mid < hi
        · by_cases hk_mid : k < mid
          · exact le_trans (padovan_mono (Nat.le_of_lt hk_mid)) (hleR mid (le_refl _) hmid_lt_hi)
          · exact hleR k (Nat.le_of_not_lt hk_mid) hk2
        · have hlim_eq : mid = limit := by omega
          have hs1_lim : s1.idx = limit := hs1_idx.trans hlim_eq
          have hble_lim : Nat.ble limit limit = true := Nat.ble_eq.mpr (le_refl _)
          have hleaf : maxR = s1.c := by
            cases d <;> simp only [buildPadSegM, hs1_lim, hble_lim, ↓reduceIte] at h2 <;>
              exact (Prod.mk.inj (Prod.mk.inj h2).2).1.symm
          rw [hleaf, hs1_val.2.2.1, hs1_lim]
          exact padovan_mono (by omega)
      · exact hltR hhi_lt
      · have hmid_lt_lim : mid < limit := lt_of_lt_of_le (lt_of_le_of_lt hk1 hk2) (min_le_left _ _)
        exact lt_of_lt_of_le (hltL hmid_lt_lim) (padovan_mono hk1)

private def FibExMValid (s : FibExM) : Prop :=
  s.a = Nat.fib s.idx ∧ s.b = Nat.fib (s.idx + 1) ∧
    s.ra = s.a % 1048576 ∧ s.rb = s.b % 1048576

private lemma buildFibSegM_spec (limit d : ℕ) (s : FibExM)
    (hs : FibExMValid s) (h2 : 2 ≤ s.idx) (hlim : s.idx ≤ limit) :
    (buildFibSegM limit d s).2.2.idx = min limit (s.idx + 2 ^ d) ∧
      FibExMValid (buildFibSegM limit d s).2.2 ∧
      (∀ k, s.idx ≤ k → k < min limit (s.idx + 2 ^ d) →
        Nat.fib k ≤ (buildFibSegM limit d s).2.1) ∧
      (min limit (s.idx + 2 ^ d) < limit →
        (buildFibSegM limit d s).2.1 < Nat.fib (min limit (s.idx + 2 ^ d))) ∧
      SegModInv Nat.fib s.idx (min limit (s.idx + 2 ^ d)) (buildFibSegM limit d s).1 := by
  induction d generalizing s with
  | zero =>
    rcases hs with ⟨ha, hb, hra, hrb⟩
    simp only [buildFibSegM, pow_zero]
    by_cases hle : limit ≤ s.idx
    · rw [Nat.ble_eq.mpr hle]
      simp only [↓reduceIte]
      have hmin : min limit (s.idx + 1) = s.idx := by omega
      rw [hmin]
      exact ⟨rfl, ⟨ha, hb, hra, hrb⟩, fun _ h1 h2 ↦ by omega,
        fun h ↦ by omega, ⟨hrb, Or.inr rfl⟩⟩
    · have hble : Nat.ble limit s.idx = false :=
        Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp hle)
      rw [hble]
      simp only [Bool.false_eq_true, ↓reduceIte, stepFibExM, forceNat_eq]
      have hmin : min limit (s.idx + 1) = s.idx + 1 := by omega
      rw [hmin]
      have hrec : s.a + s.b = Nat.fib (s.idx + 2) := by
        rw [ha, hb]
        exact Nat.fib_add_two.symm
      have hrn : Nat.land (s.ra + s.rb) 1048575 = (s.a + s.b) % 1048576 := by
        rw [hra, hrb, mod20_add]
      refine ⟨rfl, ⟨hb, hrec, hrb, hrn⟩, fun k hk1 hk2 ↦ ?_, fun _ ↦ ?_,
        ⟨hra, Or.inl ⟨rfl, rfl, ha⟩⟩⟩
      · have hk_eq : k = s.idx := by omega
        rw [hk_eq, ha]
      · rw [ha]
        exact fib_strictMonoOn (Set.mem_Ici.mpr h2) (Set.mem_Ici.mpr (by omega)) (by omega)
  | succ d ih =>
    rcases hs with ⟨ha, hb, hra, hrb⟩
    simp only [buildFibSegM]
    by_cases hle : limit ≤ s.idx
    · rw [Nat.ble_eq.mpr hle]
      simp only [↓reduceIte]
      have hp : 0 < 2 ^ (d + 1) := pow_pos (by positivity) (d + 1)
      have hmin : min limit (s.idx + 2 ^ (d + 1)) = s.idx := by omega
      rw [hmin]
      exact ⟨rfl, ⟨ha, hb, hra, hrb⟩, fun _ h1 h2 ↦ by omega,
        fun h ↦ by omega, ⟨hrb, Or.inr rfl⟩⟩
    · have hble : Nat.ble limit s.idx = false :=
        Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp hle)
      rw [hble]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hp : 0 < 2 ^ d := pow_pos (by positivity) d
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      have ih1 := ih s ⟨ha, hb, hra, hrb⟩ h2 hlim
      rcases h1 : buildFibSegM limit d s with ⟨l, maxL, s1⟩
      rw [h1] at ih1
      set mid := min limit (s.idx + 2 ^ d) with hmid_def
      rcases ih1 with ⟨hs1_idx, hs1_val, hleL, hltL, hinvL⟩
      dsimp only at hs1_idx hs1_val hleL hltL hinvL
      have hlo_mid : s.idx ≤ mid := by omega
      have ih2 := ih s1 hs1_val (by omega) (by rw [hs1_idx]; exact min_le_left _ _)
      rcases h2 : buildFibSegM limit d s1 with ⟨r, maxR, s2⟩
      rw [h2] at ih2
      have hmin2 : min limit (s1.idx + 2 ^ d) = min limit (s.idx + 2 ^ (d + 1)) := by
        rw [hs1_idx, hmid_def, hpow]
        omega
      rw [hmin2] at ih2
      set hi := min limit (s.idx + 2 ^ (d + 1)) with hhi_def
      rcases ih2 with ⟨hs2_idx, hs2_val, hleR, hltR, hinvR⟩
      dsimp only at hs2_idx hs2_val hleR hltR hinvR
      rw [hs1_idx] at hleR hinvR
      have hmid_hi : mid ≤ hi := by omega
      refine ⟨hs2_idx, hs2_val, fun k hk1 hk2 ↦ ?_, fun hhi_lt ↦ ?_,
        ⟨mid, hlo_mid, hmid_hi, hleL, fun k hk1 hk2 ↦ ?_, hinvL, hinvR⟩⟩
      · by_cases hmid_lt_hi : mid < hi
        · by_cases hk_mid : k < mid
          · exact le_trans (Nat.fib_mono (Nat.le_of_lt hk_mid)) (hleR mid (le_refl _) hmid_lt_hi)
          · exact hleR k (Nat.le_of_not_lt hk_mid) hk2
        · have hlim_eq : mid = limit := by omega
          have hs1_lim : s1.idx = limit := hs1_idx.trans hlim_eq
          have hble_lim : Nat.ble limit limit = true := Nat.ble_eq.mpr (le_refl _)
          have hleaf : maxR = s1.b := by
            cases d <;> simp only [buildFibSegM, hs1_lim, hble_lim, ↓reduceIte] at h2 <;>
              exact (Prod.mk.inj (Prod.mk.inj h2).2).1.symm
          rw [hleaf, hs1_val.2.1, hs1_lim]
          exact Nat.fib_mono (by omega)
      · exact hltR hhi_lt
      · have hmid_lt_lim : mid < limit := lt_of_lt_of_le (lt_of_le_of_lt hk1 hk2) (min_le_left _ _)
        exact lt_of_lt_of_le (hltL hmid_lt_lim) (Nat.fib_mono hk1)

private lemma pairEqB_eq_true {p q : ℕ × ℕ} (h : pairEqB p q = true) : p = q := by
  unfold pairEqB at h
  rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at h
  exact Prod.ext h.1 h.2

private lemma listMemPairB_eq_true {p : ℕ × ℕ} {ps : List (ℕ × ℕ)}
    (h : listMemPairB p ps = true) : p ∈ ps := by
  induction ps with
  | nil => simp [listMemPairB] at h
  | cons q qs ih =>
    simp only [listMemPairB, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · rw [pairEqB_eq_true h1]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem q (ih h2)

private lemma matchDiffKeyB_eq_true {pm fn : ℕ} {k : ℤ}
    (h : matchDiffKeyB pm fn k = true) : (pm : ℤ) - (fn : ℤ) = k := by
  cases k with
  | ofNat j =>
    simp only [matchDiffKeyB, Nat.beq_eq] at h
    change (pm : ℤ) - (fn : ℤ) = (j : ℤ)
    omega
  | negSucc j =>
    simp only [matchDiffKeyB, Nat.beq_eq] at h
    omega

private lemma lookupRowDiffB_some {pm fn : ℕ} {tbl : List (ℤ × List (ℕ × ℕ))} {ps : List (ℕ × ℕ)}
    (h : lookupRowDiffB pm fn tbl = some ps) :
    ((pm : ℤ) - (fn : ℤ), ps) ∈ tbl := by
  induction tbl with
  | nil => simp [lookupRowDiffB] at h
  | cons row rest ih =>
    rcases row with ⟨k, qs⟩
    simp only [lookupRowDiffB] at h
    split_ifs at h with hm
    · injection h with hps
      subst hps
      rw [matchDiffKeyB_eq_true hm]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

private lemma inTableDiffB_sound {pm fn : ℕ} {p1 p2 : ℕ × ℕ}
    (h : inTableDiffB pm fn p1 p2 = true) :
    ∃ ps, ((pm : ℤ) - (fn : ℤ), ps) ∈ pillaiTable ∧ p1 ∈ ps ∧ p2 ∈ ps := by
  unfold inTableDiffB at h
  cases hrow : lookupRowDiffB pm fn pillaiTable with
  | none => rw [hrow] at h; simp at h
  | some ps =>
    rw [hrow, Bool.and_eq_true] at h
    exact ⟨ps, lookupRowDiffB_some hrow, listMemPairB_eq_true h.1, listMemPairB_eq_true h.2⟩

private def mkHistItem (seq : ℕ → ℕ) (idx : ℕ) : HistItem :=
  ⟨idx, seq idx, seq idx % 1048576⟩

private def HistValid (seq : ℕ → ℕ) (base top : ℕ) (hist : List HistItem) : Prop :=
  ∃ lo, base ≤ lo ∧ lo < top ∧
    hist = (List.range (top - lo)).map (fun i ↦ mkHistItem seq (top - 1 - i))

private lemma takeMaxL_eq_take {α : Type} (k : ℕ) (xs : List α) :
    takeMaxL k xs = xs.take k := by
  induction k generalizing xs with
  | zero => simp [takeMaxL]
  | succ k ih =>
    cases xs with
    | nil => simp [takeMaxL]
    | cons x rest => simp [takeMaxL, ih]

private lemma histValid_step (seq : ℕ → ℕ) (cap base top : ℕ) (hcap : 1 ≤ cap)
    (hist : List HistItem) (h : HistValid seq base top hist) :
    HistValid seq base (top + 1) (takeMaxL cap (mkHistItem seq top :: hist)) := by
  rcases h with ⟨lo, hbase, hlt, rfl⟩
  rw [takeMaxL_eq_take]
  set len := min cap (top + 1 - lo)
  refine ⟨top + 1 - len, by omega, by omega, ?_⟩
  apply List.ext_getElem
  · simp [len]
    omega
  · intro i hi1 hi2
    simp only [List.length_take, List.length_cons, List.length_map, List.length_range] at hi1
    rw [List.getElem_take, List.getElem_map, List.getElem_range]
    rcases i with _ | j
    · simp
    · simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_range]
      have hidx : top - 1 - j = top + 1 - 1 - (j + 1) := by omega
      rw [hidx]

private lemma checkHistPos_sound_aux {ft : SegMod} (hft : SegModInv Nat.fib 2 318 ft)
    {m n : ℕ} (hn318 : n < 318)
    {m₁ n₁ : ℕ} (hm₁4 : 4 ≤ m₁) (hn₁2 : 2 ≤ n₁) (hn₁n : n₁ < n)
    (heq : padovan m + Nat.fib n₁ = padovan m₁ + Nat.fib n)
    (len : ℕ) :
    ∀ {top lo : ℕ} {hist : List HistItem},
      4 ≤ lo → lo < top → top ≤ m → len = top - lo → m₁ < top →
      hist = (List.range len).map (fun i ↦ mkHistItem padovan (top - 1 - i)) →
      checkHistPos ft m n (padovan m) (Nat.fib n)
        (padovan m % 1048576) (Nat.fib n % 1048576) hist = true →
      ∃ ps, ((padovan m : ℤ) - (Nat.fib n : ℤ), ps) ∈ pillaiTable ∧
        (m₁, n₁) ∈ ps ∧ (m, n) ∈ ps := by
  have hfn1_pos : 1 ≤ Nat.fib n₁ := Nat.fib_pos.mpr (by omega)
  have hgt_pm : padovan m < padovan m₁ + Nat.fib n := by omega
  induction len with
  | zero => intro _ _ _ _ _ _ hlen _ _ _; omega
  | succ k ih =>
    intro top lo hist hlo4 hlo_top htop_m hlen hm₁_top hhist hok
    rcases k with _ | k'
    · have hhist1 : hist = [mkHistItem padovan (top - 1)] := by
        rw [hhist]; simp
      rw [hhist1] at hok
      dsimp only [checkHistPos, mkHistItem] at hok
      have hle_val : padovan m₁ + Nat.fib n ≤ padovan (top - 1) + Nat.fib n :=
        Nat.add_le_add_right (padovan_mono (by omega)) _
      have hnot_ble : Nat.ble (padovan (top - 1) + Nat.fib n) (padovan m) = false := by
        rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega
      rw [hnot_ble] at hok
      simp only [Bool.false_eq_true, ↓reduceIte] at hok
      by_cases hm1_eq : m₁ = top - 1
      · rw [← hm1_eq] at hok
        by_cases h5 : 5 ≤ m₁
        · rw [Nat.ble_eq.mpr h5] at hok
          simp at hok
        · have hble5 : Nat.ble 5 m₁ = false := Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp h5)
          rw [hble5] at hok
          simp only [Bool.false_eq_true, ↓reduceIte] at hok
          have hfind := findAddEqM_complete hft hn₁2 (lt_trans hn₁n hn318)
            (by omega : Nat.fib n₁ + padovan m = padovan m₁ + Nat.fib n) rfl
            (mod20_add (padovan m₁) (Nat.fib n))
          rw [hfind] at hok
          dsimp only at hok
          rw [Nat.ble_eq.mpr hn₁n] at hok
          simp only [↓reduceIte] at hok
          exact inTableDiffB_sound hok
      · have h5 : 5 ≤ top - 1 := by omega
        rw [Nat.ble_eq.mpr h5] at hok
        simp at hok
    · set tail : List HistItem :=
        (List.range (k' + 1)).map (fun i ↦ mkHistItem padovan (top - 1 - 1 - i))
      have hcons : hist = mkHistItem padovan (top - 1) :: tail := by
        rw [hhist, List.range_succ_eq_map]
        simp only [List.map_cons, Nat.sub_zero, List.map_map, Function.comp_def, tail]
        congr 1
        apply List.map_congr_left
        intro x _
        have hx : top - 1 - (x + 1) = top - 1 - 1 - x := by omega
        rw [hx]
      have htail_ne : tail ≠ [] := by simp [tail]
      rcases htail_eq : tail with _ | ⟨t0, ts⟩
      · exact absurd htail_eq htail_ne
      rw [hcons, htail_eq] at hok
      dsimp only [checkHistPos, mkHistItem] at hok
      have hle_val : padovan m₁ + Nat.fib n ≤ padovan (top - 1) + Nat.fib n :=
        Nat.add_le_add_right (padovan_mono (by omega)) _
      have hnot_ble : Nat.ble (padovan (top - 1) + Nat.fib n) (padovan m) = false := by
        rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega
      rw [hnot_ble] at hok
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok
      by_cases hm1_eq : m₁ = top - 1
      · have hok1 := hok.1
        rw [← hm1_eq] at hok1
        have hfind := findAddEqM_complete hft hn₁2 (lt_trans hn₁n hn318)
          (by omega : Nat.fib n₁ + padovan m = padovan m₁ + Nat.fib n) rfl
          (mod20_add (padovan m₁) (Nat.fib n))
        rw [hfind] at hok1
        dsimp only at hok1
        rw [Nat.ble_eq.mpr hn₁n] at hok1
        simp only [↓reduceIte] at hok1
        exact inTableDiffB_sound hok1
      · exact ih hlo4 (by omega) (by omega) (by omega) (by omega) htail_eq.symm hok.2

private lemma checkHistNeg_sound_aux {pt : SegMod} (hpt : SegModInv padovan 4 551 pt)
    {m n : ℕ} (hm551 : m < 551)
    {m₁ n₁ : ℕ} (hm₁4 : 4 ≤ m₁) (hm₁m : m₁ < m) (hn₁2 : 2 ≤ n₁)
    (heq : padovan m + Nat.fib n₁ = padovan m₁ + Nat.fib n)
    (len : ℕ) :
    ∀ {top lo : ℕ} {hist : List HistItem},
      2 ≤ lo → lo < top → top ≤ n → len = top - lo → n₁ < top →
      hist = (List.range len).map (fun i ↦ mkHistItem Nat.fib (top - 1 - i)) →
      checkHistNeg pt m n (padovan m) (Nat.fib n)
        (padovan m % 1048576) (Nat.fib n % 1048576) hist = true →
      ∃ ps, ((padovan m : ℤ) - (Nat.fib n : ℤ), ps) ∈ pillaiTable ∧
        (m₁, n₁) ∈ ps ∧ (m, n) ∈ ps := by
  have hpm1_ge : 2 ≤ padovan m₁ := by
    have h4 : padovan 4 = 2 := by decide
    rw [← h4]; exact padovan_mono hm₁4
  have hgt_fn : Nat.fib n + 2 ≤ Nat.fib n₁ + padovan m := by omega
  induction len with
  | zero => intro _ _ _ _ _ _ hlen _ _ _; omega
  | succ k ih =>
    intro top lo hist hlo2 hlo_top htop_n hlen hn₁_top hhist hok
    rcases k with _ | k'
    · have hhist1 : hist = [mkHistItem Nat.fib (top - 1)] := by
        rw [hhist]; simp
      rw [hhist1] at hok
      dsimp only [checkHistNeg, mkHistItem] at hok
      have hle_val : Nat.fib n₁ + padovan m ≤ Nat.fib (top - 1) + padovan m :=
        Nat.add_le_add_right (Nat.fib_mono (by omega)) _
      have hnot_ble : Nat.ble (Nat.fib (top - 1) + padovan m) (Nat.fib n + 1) = false := by
        rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega
      rw [hnot_ble] at hok
      simp only [Bool.false_eq_true, ↓reduceIte] at hok
      by_cases hn1_eq : n₁ = top - 1
      · rw [← hn1_eq] at hok
        by_cases h3 : 3 ≤ n₁
        · rw [Nat.ble_eq.mpr h3] at hok
          simp at hok
        · have hble3 : Nat.ble 3 n₁ = false := Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp h3)
          rw [hble3] at hok
          simp only [Bool.false_eq_true, ↓reduceIte] at hok
          have hfind := findAddEqM_complete hpt hm₁4 (lt_trans hm₁m hm551)
            (by omega : padovan m₁ + Nat.fib n = Nat.fib n₁ + padovan m) rfl
            (mod20_add (Nat.fib n₁) (padovan m))
          rw [hfind] at hok
          dsimp only at hok
          rw [Nat.ble_eq.mpr hm₁m] at hok
          simp only [↓reduceIte] at hok
          exact inTableDiffB_sound hok
      · have h3 : 3 ≤ top - 1 := by omega
        rw [Nat.ble_eq.mpr h3] at hok
        simp at hok
    · set tail : List HistItem :=
        (List.range (k' + 1)).map (fun i ↦ mkHistItem Nat.fib (top - 1 - 1 - i))
      have hcons : hist = mkHistItem Nat.fib (top - 1) :: tail := by
        rw [hhist, List.range_succ_eq_map]
        simp only [List.map_cons, Nat.sub_zero, List.map_map, Function.comp_def, tail]
        congr 1
        apply List.map_congr_left
        intro x _
        have hx : top - 1 - (x + 1) = top - 1 - 1 - x := by omega
        rw [hx]
      have htail_ne : tail ≠ [] := by simp [tail]
      rcases htail_eq : tail with _ | ⟨t0, ts⟩
      · exact absurd htail_eq htail_ne
      rw [hcons, htail_eq] at hok
      dsimp only [checkHistNeg, mkHistItem] at hok
      have hle_val : Nat.fib n₁ + padovan m ≤ Nat.fib (top - 1) + padovan m :=
        Nat.add_le_add_right (Nat.fib_mono (by omega)) _
      have hnot_ble : Nat.ble (Nat.fib (top - 1) + padovan m) (Nat.fib n + 1) = false := by
        rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega
      rw [hnot_ble] at hok
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok
      by_cases hn1_eq : n₁ = top - 1
      · have hok1 := hok.1
        rw [← hn1_eq] at hok1
        have hfind := findAddEqM_complete hpt hm₁4 (lt_trans hm₁m hm551)
          (by omega : padovan m₁ + Nat.fib n = Nat.fib n₁ + padovan m) rfl
          (mod20_add (Nat.fib n₁) (padovan m))
        rw [hfind] at hok1
        dsimp only at hok1
        rw [Nat.ble_eq.mpr hm₁m] at hok1
        simp only [↓reduceIte] at hok1
        exact inTableDiffB_sound hok1
      · exact ih hlo2 (by omega) (by omega) (by omega) (by omega) htail_eq.symm hok.2

private def FibEntryValid (e : FibEntry) : Prop :=
  3 ≤ e.n ∧ e.n < 318 ∧ e.fn2 = Nat.fib (e.n - 2) ∧ e.fn = Nat.fib e.n ∧
    e.rfn = Nat.fib e.n % 1048576 ∧ HistValid Nat.fib 2 e.n e.hist

private def FibListValid (nCur : ℕ) (fibs : List FibEntry) : Prop :=
  3 ≤ nCur ∧ nCur ≤ 318 ∧ fibs.length = 318 - nCur ∧
    ∀ i (hi : i < fibs.length),
      (fibs[i]).n = nCur + i ∧ FibEntryValid fibs[i]

private def FibChunkValid (n hi : ℕ) (out : FibChunkOut) : Prop :=
  out.n = hi ∧ out.entries.length = hi - n ∧
    (∀ i (hi_idx : i < out.entries.length),
      (out.entries[i]).n = n + i ∧ FibEntryValid out.entries[i]) ∧
    out.f0 = Nat.fib (hi - 2) ∧ out.f1 = Nat.fib (hi - 1) ∧ out.f2 = Nat.fib hi ∧
    out.rf1 = out.f1 % 1048576 ∧ out.rf2 = out.f2 % 1048576 ∧
    HistValid Nat.fib 2 hi out.hist

private lemma buildFibChunk_spec (k n f0 f1 f2 rf1 rf2 : ℕ) (hist : List HistItem)
    (hn3 : 3 ≤ n) (hn318 : n ≤ 318)
    (hf0 : f0 = Nat.fib (n - 2)) (hf1 : f1 = Nat.fib (n - 1)) (hf2 : f2 = Nat.fib n)
    (hrf1 : rf1 = f1 % 1048576) (hrf2 : rf2 = f2 % 1048576)
    (hhist : HistValid Nat.fib 2 n hist) :
    FibChunkValid n (min 318 (n + k)) (buildFibChunk k n f0 f1 f2 rf1 rf2 hist) := by
  induction k generalizing n f0 f1 f2 rf1 rf2 hist with
  | zero =>
    dsimp only [buildFibChunk, FibChunkValid]
    rw [add_zero, min_eq_right hn318, Nat.sub_self]
    exact ⟨rfl, rfl, fun _ h ↦ by simp at h, hf0, hf1, hf2, hrf1, hrf2, hhist⟩
  | succ k ih =>
    simp only [buildFibChunk]
    by_cases hle : 318 ≤ n
    · rw [Nat.ble_eq.mpr hle]
      simp only [↓reduceIte]
      have hmin : min 318 (n + (k + 1)) = n := by omega
      rw [hmin]
      exact ⟨rfl, by simp, fun _ h ↦ by simp at h, hf0, hf1, hf2, hrf1, hrf2, hhist⟩
    · have hlt : n < 318 := Nat.lt_of_not_le hle
      have hble : Nat.ble 318 n = false := Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp hle)
      rw [hble]
      simp only [Bool.false_eq_true, ↓reduceIte, forceNat_eq]
      have hf3 : f1 + f2 = Nat.fib (n + 1) := by
        rw [hf1, hf2]
        have hrec := Nat.fib_add_two (n := n - 1)
        simpa [show n - 1 + 1 = n by omega, show n - 1 + 2 = n + 1 by omega] using hrec.symm
      have hrf3 : Nat.land (rf1 + rf2) 1048575 = (f1 + f2) % 1048576 := by
        rw [hrf1, hrf2, mod20_add]
      have hhist' : HistValid Nat.fib 2 (n + 1) (takeMaxL 17 (⟨n, f2, rf2⟩ :: hist)) := by
        rw [hf2, hrf2, hf2]
        exact histValid_step Nat.fib 17 2 n (by decide) hist hhist
      have ih_res := ih (n + 1) f1 f2 (f1 + f2) rf2 (Nat.land (rf1 + rf2) 1048575)
        (takeMaxL 17 (⟨n, f2, rf2⟩ :: hist)) (by omega) (by omega)
        (by simpa [show n + 1 - 2 = n - 1 by omega] using hf1)
        (by simpa using hf2) hf3 hrf2 hrf3 hhist'
      have hmin : min 318 (n + 1 + k) = min 318 (n + (k + 1)) := by omega
      rw [hmin] at ih_res
      rcases ih_res with ⟨hn'', hlen_es, hes_val, ha, hb, hc_eq, hra, hrb, hh''⟩
      refine ⟨hn'', ?_, ?_, ha, hb, hc_eq, hra, hrb, hh''⟩
      · dsimp only [List.length]
        rw [hlen_es]
        omega
      · intro i hi_i
        rcases i with _ | j
        · dsimp only [List.getElem_cons_zero]
          exact ⟨by omega, hn3, hlt, hf0, hf2, by rw [hrf2, hf2], hhist⟩
        · simp only [List.length_cons] at hi_i
          have hj : j < (buildFibChunk k (n + 1) f1 f2 (f1 + f2) rf2
            (Nat.land (rf1 + rf2) 1048575) (takeMaxL 17 (⟨n, f2, rf2⟩ :: hist))).entries.length :=
            by omega
          obtain ⟨hjn, hjv⟩ := hes_val j hj
          simp only [List.getElem_cons_succ]
          exact ⟨by omega, hjv⟩

private lemma buildFibAll_spec (chunks n f0 f1 f2 rf1 rf2 : ℕ) (hist : List HistItem)
    (hn3 : 3 ≤ n) (hn318 : n ≤ 318) (hcov : 318 ≤ n + 16 * chunks)
    (hf0 : f0 = Nat.fib (n - 2)) (hf1 : f1 = Nat.fib (n - 1)) (hf2 : f2 = Nat.fib n)
    (hrf1 : rf1 = f1 % 1048576) (hrf2 : rf2 = f2 % 1048576)
    (hhist : HistValid Nat.fib 2 n hist) :
    FibListValid n (buildFibAll chunks n f0 f1 f2 rf1 rf2 hist) := by
  induction chunks generalizing n f0 f1 f2 rf1 rf2 hist with
  | zero =>
    have heq : n = 318 := by omega
    subst heq
    exact ⟨hn3, le_refl _, by simp [buildFibAll], fun _ h ↦ by simp [buildFibAll] at h⟩
  | succ chunks ih =>
    simp only [buildFibAll]
    by_cases hle : 318 ≤ n
    · have heq : n = 318 := by omega
      subst heq
      have hble : Nat.ble 318 318 = true := Nat.ble_eq.mpr (le_refl _)
      rw [hble]
      simp only [↓reduceIte]
      exact ⟨hn3, le_refl _, by simp, fun _ h ↦ by simp at h⟩
    · have hble : Nat.ble 318 n = false := Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp hle)
      rw [hble]
      simp only [Bool.false_eq_true, ↓reduceIte]
      set out := buildFibChunk 16 n f0 f1 f2 rf1 rf2 hist
      set mid := min 318 (n + 16)
      have hch : FibChunkValid n mid out := buildFibChunk_spec 16 n f0 f1 f2 rf1 rf2 hist hn3 hn318
        hf0 hf1 hf2 hrf1 hrf2 hhist
      rcases hch with ⟨hout_n, hlen_es, hes_val, ha, hb, hc_eq, hra, hrb, hh'⟩
      have ih_res := ih out.n out.f0 out.f1 out.f2 out.rf1 out.rf2 out.hist
        (by omega) (by rw [hout_n]; exact min_le_left _ _)
        (by omega) (by rwa [hout_n]) (by rwa [hout_n]) (by rwa [hout_n]) hra hrb (by rwa [hout_n])
      rcases ih_res with ⟨_, _, hlen_rest, hrest_val⟩
      set rest := buildFibAll chunks out.n out.f0 out.f1 out.f2 out.rf1 out.rf2 out.hist
      change FibListValid n (out.entries ++ rest)
      refine ⟨hn3, hn318, by rw [List.length_append, hlen_es, hlen_rest]; omega, ?_⟩
      intro i hi_i
      rw [List.length_append] at hi_i
      by_cases hi_es : i < out.entries.length
      · rw [List.getElem_append_left hi_es]
        exact hes_val i hi_es
      · have hi_ge : out.entries.length ≤ i := Nat.le_of_not_lt hi_es
        rw [List.getElem_append_right hi_ge]
        have hj : i - out.entries.length < rest.length := by omega
        obtain ⟨hjn, hjv⟩ := hrest_val (i - out.entries.length) hj
        exact ⟨by omega, hjv⟩

private lemma advanceFib_spec (pm5 : ℕ) {nCur : ℕ} {fibs : List FibEntry}
    (hfibs : FibListValid nCur fibs) :
    ∃ nCur', nCur ≤ nCur' ∧
      (∀ n, nCur ≤ n → n < nCur' → Nat.fib n < pm5 + 1) ∧
      FibListValid nCur' (advanceFib pm5 fibs) := by
  induction fibs generalizing nCur with
  | nil =>
    rcases hfibs with ⟨hn3, _, hlen, _⟩
    have heq : nCur = 318 := by simp at hlen; omega
    subst heq
    exact ⟨318, le_refl _, fun _ h1 h2 ↦ by omega, hn3, le_refl _, by simp [advanceFib],
      fun _ h ↦ by simp [advanceFib] at h⟩
  | cons e es ih =>
    rcases hfibs with ⟨hn3, hn318, hlen, hval⟩
    simp only [advanceFib]
    have he0 := hval 0 (by simp)
    simp only [List.getElem_cons_zero, add_zero] at he0
    rcases he0 with ⟨hen, _, _, _, hefn, _, _⟩
    have hes_valid : FibListValid (nCur + 1) es := by
      refine ⟨by omega, by simp at hlen; omega, by simp at hlen; omega, ?_⟩
      intro i hi
      have hi1 : i + 1 < (e :: es).length := by simp [hi]
      obtain ⟨h1, h2⟩ := hval (i + 1) hi1
      simp only [List.getElem_cons_succ] at h1 h2
      exact ⟨by omega, h2⟩
    by_cases hge : pm5 + 1 ≤ e.fn
    · rw [Nat.ble_eq.mpr hge]
      simp only [↓reduceIte]
      exact ⟨nCur, le_refl _, fun _ h1 h2 ↦ by omega, hn3, hn318, hlen, hval⟩
    · have hble : Nat.ble (pm5 + 1) e.fn = false :=
        Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp hge)
      rw [hble]
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨nCur', hle', hdrop', hvalid'⟩ := ih hes_valid
      refine ⟨nCur', by omega, fun k hk1 hk2 ↦ ?_, hvalid'⟩
      by_cases hk_eq : k = nCur
      · subst hk_eq
        rw [hen] at hefn
        omega
      · exact hdrop' k (by omega) hk2

private lemma scanFibPrefix_sound {pt ft : SegMod}
    (hpt : SegModInv padovan 4 551 pt) (hft : SegModInv Nat.fib 2 318 ft)
    {m : ℕ} (hm551 : m < 551) {histP : List HistItem}
    (hhistP : HistValid padovan 4 m histP)
    {nCur : ℕ} {fibs : List FibEntry} (hfibs : FibListValid nCur fibs)
    (hok : scanFibPrefix pt ft m (padovan m) (padovan m % 1048576) histP fibs = true)
    {m₁ n₁ n : ℕ} (hm₁4 : 4 ≤ m₁) (hm₁m : m₁ < m)
    (hn₁2 : 2 ≤ n₁) (hn₁n : n₁ < n) (hn_ge : nCur ≤ n) (hn318 : n < 318)
    (hwin1 : Nat.fib (n - 2) + 2 ≤ padovan m)
    (heq : padovan m + Nat.fib n₁ = padovan m₁ + Nat.fib n) :
    ∃ ps, ((padovan m : ℤ) - (Nat.fib n : ℤ), ps) ∈ pillaiTable ∧
      (m₁, n₁) ∈ ps ∧ (m, n) ∈ ps := by
  induction fibs generalizing nCur with
  | nil =>
    rcases hfibs with ⟨_, _, hlen, _⟩
    simp at hlen; omega
  | cons e es ih =>
    rcases hfibs with ⟨hn3, _, hlen, hval⟩
    obtain ⟨hen, _, _, hefn2, hefn, herfn, hehist⟩ := hval 0 (by simp)
    simp only [List.getElem_cons_zero, add_zero] at hen hefn2 hefn herfn hehist
    simp only [scanFibPrefix] at hok
    have hfn2_le : e.fn2 + 2 ≤ padovan m := by
      rw [hefn2, hen]
      have hmono : Nat.fib (nCur - 2) ≤ Nat.fib (n - 2) := Nat.fib_mono (by omega)
      omega
    have hnot_stop : Nat.ble (padovan m + 1) (e.fn2 + 2) = false := by
      rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega
    rw [hnot_stop] at hok
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok
    by_cases hn_eq : n = nCur
    · subst hn_eq
      have hok1 := hok.1
      rw [hefn, herfn, hen] at hok1
      by_cases hcmp : Nat.fib n ≤ padovan m
      · rw [Nat.ble_eq.mpr hcmp] at hok1
        simp only [↓reduceIte] at hok1
        rcases hhistP with ⟨loP, hloP4, hloPm, hhistP_eq⟩
        exact checkHistPos_sound_aux hft hn318 hm₁4 hn₁2 hn₁n heq (m - loP)
          hloP4 hloPm (le_refl _) rfl hm₁m hhistP_eq hok1
      · have hble_f : Nat.ble (Nat.fib n) (padovan m) = false :=
          Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp hcmp)
        rw [hble_f] at hok1
        simp only [Bool.false_eq_true, ↓reduceIte] at hok1
        rw [hen] at hehist
        rcases hehist with ⟨loF, hloF2, hloFn, hhistF_eq⟩
        exact checkHistNeg_sound_aux hpt hm551 hm₁4 hm₁m hn₁2 heq (n - loF)
          hloF2 hloFn (le_refl _) rfl hn₁n hhistF_eq hok1
    · have hes_valid : FibListValid (nCur + 1) es := by
        refine ⟨by omega, by simp at hlen; omega, by simp at hlen; omega, ?_⟩
        intro i hi
        obtain ⟨h1, h2⟩ := hval (i + 1) (by simp [hi])
        simp only [List.getElem_cons_succ] at h1 h2
        exact ⟨by omega, h2⟩
      exact ih hes_valid hok.2 (by omega)

private def PadScanValid (s : PadScan) : Prop :=
  5 ≤ s.m ∧ s.m ≤ 551 ∧
    s.p0 = padovan (s.m - 5) ∧ s.p1 = padovan (s.m - 4) ∧ s.p2 = padovan (s.m - 3) ∧
    s.p3 = padovan (s.m - 2) ∧ s.p4 = padovan (s.m - 1) ∧ s.p5 = padovan s.m ∧
    s.rp3 = s.p3 % 1048576 ∧ s.rp4 = s.p4 % 1048576 ∧ s.rp5 = s.p5 % 1048576 ∧
    HistValid padovan 4 s.m s.histP ∧
    ∃ nCur, (∀ n, 3 ≤ n → n < nCur → Nat.fib n < padovan (s.m - 5) + 1) ∧
      FibListValid nCur s.fibs

private lemma stepPadScan_spec {pt ft : SegMod}
    (hpt : SegModInv padovan 4 551 pt) (hft : SegModInv Nat.fib 2 318 ft)
    {s : PadScan} (hs : PadScanValid s) (hm_lt : s.m < 551) :
    (stepPadScan pt ft s).2.m = s.m + 1 ∧
      ((stepPadScan pt ft s).1 = true → PadScanValid (stepPadScan pt ft s).2 ∧
        ∀ m₁ n₁ n, 4 ≤ m₁ → m₁ < s.m → 2 ≤ n₁ → n₁ < n → n < 318 →
          Nat.fib (n - 2) + 2 ≤ padovan s.m → padovan (s.m - 5) + 1 ≤ Nat.fib n →
          padovan s.m + Nat.fib n₁ = padovan m₁ + Nat.fib n →
          ∃ ps, ((padovan s.m : ℤ) - (Nat.fib n : ℤ), ps) ∈ pillaiTable ∧
            (m₁, n₁) ∈ ps ∧ (s.m, n) ∈ ps) := by
  rcases hs with ⟨hm5, _, hp0, hp1, hp2, hp3, hp4, hp5, hrp3, hrp4, hrp5, hhistP,
    nCur, hnCur_lt, hfibs⟩
  dsimp only [stepPadScan]
  rw [forceNat_eq]
  refine ⟨rfl, fun hok ↦ ?_⟩
  obtain ⟨nCur', hnle, hdrop, hfibs'⟩ := advanceFib_spec s.p0 hfibs
  have hp6 : s.p4 + s.p3 = padovan (s.m + 1) := by
    rw [hp4, hp3]
    have hrec := padovan_add_three (s.m - 2)
    simpa [show s.m - 2 + 3 = s.m + 1 by omega, show s.m - 2 + 1 = s.m - 1 by omega]
      using hrec.symm
  have hrp6 : Nat.land (s.rp4 + s.rp3) 1048575 = (s.p4 + s.p3) % 1048576 := by
    rw [hrp4, hrp3, mod20_add]
  have hhist' : HistValid padovan 4 (s.m + 1)
      (takeMaxL 26 (⟨s.m, s.p5, s.rp5⟩ :: s.histP)) := by
    rw [hp5, hrp5, hp5]
    exact histValid_step padovan 26 4 s.m (by decide) s.histP hhistP
  have hnCur'_lt : ∀ n, 3 ≤ n → n < nCur' → Nat.fib n < padovan (s.m + 1 - 5) + 1 := by
    intro n hn3 hlt
    have hm_sub : padovan (s.m - 5) ≤ padovan (s.m + 1 - 5) := padovan_mono (by omega)
    by_cases hlt0 : n < nCur
    · have h1 := hnCur_lt n hn3 hlt0
      omega
    · have h2 := hdrop n (by omega) hlt
      rw [hp0] at h2
      omega
  refine ⟨⟨by dsimp; omega, by dsimp; omega,
    by simpa [show s.m + 1 - 5 = s.m - 4 by omega] using hp1,
    by simpa [show s.m + 1 - 4 = s.m - 3 by omega] using hp2,
    by simpa [show s.m + 1 - 3 = s.m - 2 by omega] using hp3,
    by simpa [show s.m + 1 - 2 = s.m - 1 by omega] using hp4,
    by simpa using hp5, hp6, hrp4, hrp5, hrp6, hhist', nCur', hnCur'_lt, hfibs'⟩, ?_⟩
  intro m₁ n₁ n hm₁4 hm₁m hn₁2 hn₁n hn318 hwin1 hwin2 heq
  have hn_ge : nCur' ≤ n := by
    by_contra hlt_n
    have hn3 : 3 ≤ n := by omega
    by_cases hlt0 : n < nCur
    · have := hnCur_lt n hn3 hlt0; omega
    · have := hdrop n (by omega) (by omega)
      rw [hp0] at this; omega
  dsimp only at hok
  rw [hp5, hrp5, hp5] at hok
  exact scanFibPrefix_sound hpt hft hm_lt hhistP hfibs' hok
    hm₁4 hm₁m hn₁2 hn₁n hn_ge hn318 hwin1 heq

private lemma runChunk_spec {pt ft : SegMod}
    (hpt : SegModInv padovan 4 551 pt) (hft : SegModInv Nat.fib 2 318 ft)
    (k : ℕ) {s : PadScan} (hs : PadScanValid s)
    (hok : (runChunk pt ft k s).1 = true) :
    (runChunk pt ft k s).2.m = min 551 (s.m + k) ∧ PadScanValid (runChunk pt ft k s).2 ∧
      ∀ m m₁ n₁ n, s.m ≤ m → m < min 551 (s.m + k) →
        4 ≤ m₁ → m₁ < m → 2 ≤ n₁ → n₁ < n → n < 318 →
        Nat.fib (n - 2) + 2 ≤ padovan m → padovan (m - 5) + 1 ≤ Nat.fib n →
        padovan m + Nat.fib n₁ = padovan m₁ + Nat.fib n →
        ∃ ps, ((padovan m : ℤ) - (Nat.fib n : ℤ), ps) ∈ pillaiTable ∧
          (m₁, n₁) ∈ ps ∧ (m, n) ∈ ps := by
  induction k generalizing s with
  | zero =>
    have hm551 : s.m ≤ 551 := hs.2.1
    rw [add_zero, min_eq_right hm551]
    exact ⟨rfl, hs, fun _ _ _ _ h1 h2 ↦ by omega⟩
  | succ k ih =>
    simp only [runChunk] at hok ⊢
    by_cases hle : 551 ≤ s.m
    · rw [Nat.ble_eq.mpr hle]
      simp only [↓reduceIte]
      have heq : s.m = 551 := by linarith [hs.2.1]
      have hmin : min 551 (s.m + (k + 1)) = 551 := by omega
      rw [hmin]
      exact ⟨heq, hs, fun _ _ _ _ h1 h2 ↦ by omega⟩
    · have hm_lt : s.m < 551 := Nat.lt_of_not_le hle
      have hble : Nat.ble 551 s.m = false := Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp hle)
      rw [hble] at hok ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at hok ⊢
      have hstep := stepPadScan_spec hpt hft hs hm_lt
      set s1 := (stepPadScan pt ft s).2
      rcases hstep with ⟨hs1_m, hstep_ok⟩
      cases hok1 : (stepPadScan pt ft s).1 with
      | false =>
        rw [hok1] at hok
        simp at hok
      | true =>
        rw [hok1] at hok hstep_ok
        simp only [↓reduceIte] at hok ⊢
        obtain ⟨hs1_valid, hs1_sound⟩ := hstep_ok rfl
        obtain ⟨hres_m, hres_valid, hres_sound⟩ := ih hs1_valid hok
        have hmin : min 551 (s1.m + k) = min 551 (s.m + (k + 1)) := by omega
        rw [hmin] at hres_m hres_sound
        refine ⟨hres_m, hres_valid, ?_⟩
        intro m m₁ n₁ n hm1 hm2 hm₁4 hm₁m hn₁2 hn₁n hn318 hw1 hw2 heq
        by_cases hm_eq : m = s.m
        · subst hm_eq
          exact hs1_sound m₁ n₁ n hm₁4 hm₁m hn₁2 hn₁n hn318 hw1 hw2 heq
        · exact hres_sound m m₁ n₁ n (by omega) hm2 hm₁4 hm₁m hn₁2 hn₁n hn318 hw1 hw2 heq

private lemma runAllChunks_sound {pt ft : SegMod}
    (hpt : SegModInv padovan 4 551 pt) (hft : SegModInv Nat.fib 2 318 ft)
    (chunks : ℕ) {s : PadScan} (hs : PadScanValid s)
    (hok : runAllChunks pt ft chunks s = true) :
    ∀ m m₁ n₁ n, s.m ≤ m → m < 551 →
      4 ≤ m₁ → m₁ < m → 2 ≤ n₁ → n₁ < n → n < 318 →
      Nat.fib (n - 2) + 2 ≤ padovan m → padovan (m - 5) + 1 ≤ Nat.fib n →
      padovan m + Nat.fib n₁ = padovan m₁ + Nat.fib n →
      ∃ ps, ((padovan m : ℤ) - (Nat.fib n : ℤ), ps) ∈ pillaiTable ∧
        (m₁, n₁) ∈ ps ∧ (m, n) ∈ ps := by
  induction chunks generalizing s with
  | zero =>
    simp only [runAllChunks, Nat.ble_eq] at hok
    intro _ _ _ _ h1 h2; omega
  | succ chunks ih =>
    simp only [runAllChunks] at hok
    by_cases hle : 551 ≤ s.m
    · intro _ _ _ _ h1 h2; omega
    · have hble : Nat.ble 551 s.m = false := Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp hle)
      rw [hble] at hok
      simp only [Bool.false_eq_true, ↓reduceIte] at hok
      rcases hc : runChunk pt ft 16 s with ⟨ok1, s1⟩
      rw [hc, Bool.and_eq_true] at hok
      have hch := runChunk_spec hpt hft 16 hs (by rw [hc]; exact hok.1)
      rw [hc] at hch
      obtain ⟨hs1_m, hs1_valid, hs1_sound⟩ := hch
      dsimp only at hs1_m hs1_valid
      intro m m₁ n₁ n hm1 hm2 hm₁4 hm₁m hn₁2 hn₁n hn318 hw1 hw2 heq
      by_cases hm_ch : m < min 551 (s.m + 16)
      · exact hs1_sound m m₁ n₁ n hm1 hm_ch hm₁4 hm₁m hn₁2 hn₁n hn318 hw1 hw2 heq
      · exact ih hs1_valid hok.2 m m₁ n₁ n (by omega) hm2 hm₁4 hm₁m hn₁2 hn₁n hn318 hw1 hw2 heq

/-! ## 5. Complete Finite-Search Theorems for $n \le 317$ -/

/-- Ordered completeness of `pillaiTable` across $4 \le m_1 < m \le 550$ and
$2 \le n_1 < n \le 317$. -/
theorem pillai_table_complete_le_317 {m₁ n₁ m n : ℕ}
    (hm₁ : 4 ≤ m₁) (hmm : m₁ < m) (hn₁ : 2 ≤ n₁) (hnn : n₁ < n) (hn : n ≤ 317)
    (heq : (padovan m : ℤ) - (Nat.fib n : ℤ) = (padovan m₁ : ℤ) - (Nat.fib n₁ : ℤ)) :
    ∃ ps, ((padovan m : ℤ) - (Nat.fib n : ℤ), ps) ∈ pillaiTable ∧
      (m₁, n₁) ∈ ps ∧ (m, n) ∈ ps := by
  obtain ⟨hm550, hwin1, hwin2⟩ := pillai_padovan_le_550_of_fib_le_317 hm₁ hmm hn₁ hnn hn heq
  have hpm_lt : padovan m₁ < padovan m :=
    padovan_strictMonoOn (Set.mem_Ici.mpr hm₁) (Set.mem_Ici.mpr (by omega)) hmm
  have hfn_lt : Nat.fib n₁ < Nat.fib n :=
    fib_strictMonoOn (Set.mem_Ici.mpr hn₁) (Set.mem_Ici.mpr (by omega)) hnn
  have heq_nat : padovan m + Nat.fib n₁ = padovan m₁ + Nat.fib n := by omega
  have hrun := checkTwoPointerM_eq_true
  unfold checkTwoPointerM at hrun
  have hpad_init : PadExMValid ⟨4, 2, 3, 4, 2, 3, 4⟩ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
  have hpad_seg := (buildPadSegM_spec 551 10 ⟨4, 2, 3, 4, 2, 3, 4⟩ hpad_init
    (by decide) (by decide)).2.2.2.2
  have hminP : min 551 (4 + 2 ^ 10) = 551 := by decide
  rw [hminP] at hpad_seg
  have hfib_init : FibExMValid ⟨2, 1, 2, 1, 2⟩ := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
  have hfib_seg := (buildFibSegM_spec 318 9 ⟨2, 1, 2, 1, 2⟩ hfib_init
    (by decide) (by decide)).2.2.2.2
  have hminF : min 318 (2 + 2 ^ 9) = 318 := by decide
  rw [hminF] at hfib_seg
  rcases hp_eq : buildPadSegM 551 10 ⟨4, 2, 3, 4, 2, 3, 4⟩ with ⟨pt, _, _⟩
  rcases hf_eq : buildFibSegM 318 9 ⟨2, 1, 2, 1, 2⟩ with ⟨ft, _, _⟩
  rw [hp_eq] at hpad_seg hrun
  rw [hf_eq] at hfib_seg hrun
  have hhistF2 : HistValid Nat.fib 2 3 [⟨2, 1, 1⟩] := by
    refine ⟨2, le_refl _, by decide, ?_⟩
    decide
  have hfibs := buildFibAll_spec 22 3 1 1 2 1 2 [⟨2, 1, 1⟩]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hhistF2
  have hhistP4 : HistValid padovan 4 5 [⟨4, 2, 2⟩] := by
    refine ⟨4, le_refl _, by decide, ?_⟩
    decide
  have hscan_init : PadScanValid
      ⟨5, 1, 1, 1, 2, 2, 3, 2, 2, 3, [⟨4, 2, 2⟩],
        buildFibAll 22 3 1 1 2 1 2 [⟨2, 1, 1⟩]⟩ := by
    refine ⟨by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide,
      hhistP4, 3, fun _ h1 h2 ↦ by omega, hfibs⟩
  exact runAllChunks_sound hpad_seg hfib_seg 36 hscan_init hrun
    m m₁ n₁ n (by dsimp; omega) (by omega) hm₁ hmm hn₁ hnn (by omega) hwin1 hwin2 heq_nat

/-- Symmetric finite-search classification for $n_1, n \le 317$: for any two distinct pairs
$(m_1, n_1) \ne (m, n)$ with $m_1, m > 3$, $n_1, n > 1$, $\max(n_1, n) \le 317$, and
$(\mathcal{P}_{m_1} : \mathbb{Z}) - F_{n_1} = (\mathcal{P}_m : \mathbb{Z}) - F_n = c$, the integer
$c$ belongs to `pillaiValues` and both pairs appear in the row of $c$ in `pillaiTable`. -/
theorem pillai_finite_search_le_317 {m₁ n₁ m n : ℕ} {c : ℤ}
    (hm₁ : 3 < m₁) (hn₁ : 1 < n₁) (hm : 3 < m) (hn : 1 < n)
    (hne : (m₁, n₁) ≠ (m, n)) (hn₁_le : n₁ ≤ 317) (hn_le : n ≤ 317)
    (hc₁ : (padovan m₁ : ℤ) - (Nat.fib n₁ : ℤ) = c)
    (hc₂ : (padovan m : ℤ) - (Nat.fib n : ℤ) = c) :
    c ∈ pillaiValues ∧ ∃ ps, (c, ps) ∈ pillaiTable ∧ (m₁, n₁) ∈ ps ∧ (m, n) ∈ ps := by
  have heq : (padovan m : ℤ) - (Nat.fib n : ℤ) = (padovan m₁ : ℤ) - (Nat.fib n₁ : ℤ) :=
    hc₂.trans hc₁.symm
  rcases lt_trichotomy m₁ m with hmm | rfl | hmm
  · have hpm_lt : padovan m₁ < padovan m :=
      padovan_strictMonoOn (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) hmm
    have hfn_lt : Nat.fib n₁ < Nat.fib n := by omega
    have hnn : n₁ < n := by
      by_contra hle
      have hge : Nat.fib n ≤ Nat.fib n₁ := Nat.fib_mono (by omega)
      omega
    obtain ⟨ps, hrow, hp1, hp2⟩ :=
      pillai_table_complete_le_317 (by omega) hmm (by omega) hnn hn_le heq
    rw [hc₂] at hrow
    have hc_mem : c ∈ pillaiValues := by
      rw [← pillaiTable_def.2, List.mem_map]
      exact ⟨(c, ps), hrow, rfl⟩
    exact ⟨hc_mem, ps, hrow, hp1, hp2⟩
  · have hfn_eq : Nat.fib n = Nat.fib n₁ := by omega
    have hn_eq : n = n₁ :=
      fib_strictMonoOn.injOn (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) hfn_eq
    subst hn_eq
    exact absurd rfl hne
  · have hpm_lt : padovan m < padovan m₁ :=
      padovan_strictMonoOn (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) hmm
    have hfn_lt : Nat.fib n < Nat.fib n₁ := by omega
    have hnn : n < n₁ := by
      by_contra hle
      have hge : Nat.fib n₁ ≤ Nat.fib n := Nat.fib_mono (by omega)
      omega
    obtain ⟨ps, hrow, hp2, hp1⟩ :=
      pillai_table_complete_le_317 (by omega) hmm (by omega) hnn hn₁_le heq.symm
    rw [hc₁] at hrow
    have hc_mem : c ∈ pillaiValues := by
      rw [← pillaiTable_def.2, List.mem_map]
      exact ⟨(c, ps), hrow, rfl⟩
    exact ⟨hc_mem, ps, hrow, hp1, hp2⟩

end Papers.arxiv_2207_11331
