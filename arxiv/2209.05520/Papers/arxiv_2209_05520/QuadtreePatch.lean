module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Grandoni, Claire Mathieu, Hang
   Zhou, "Unsplittable Euclidean Capacitated Vehicle Routing: A $(2+\epsilon)$-Approximation
   Algorithm", arXiv:2209.05520, https://arxiv.org/abs/2209.05520. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05520.QuadtreePatchGraph
public import Papers.arxiv_2209_05520.QuadtreeSubdivide
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 2D Shifted Dissection Patching, Portal Snapping, and Expectation Bound

Implements the 4-phase Arora–Asano patching pipeline on subdivided grid tours (`QuadtreeSubdivide`)
using the 1D surgery primitives of `QuadtreePatchGraph`:

- `lev2`: 2-adic dissection level of a grid line `u` (`0 ≤ lev2 h u ≤ h`), with exact shift
  counting (`count_dvd_shift`, `sum_pow_lev2_shift_le`).
- `shiftGVert` / `shiftEdge`: translates an initial grid multigraph by `(a, b) ∈ {0, ..., L - 1}²`,
  preserving costs, degrees, and connectivity.
- `axisPatchStep` / `axisPatchRun`: pure bottom-up open-interval patching schedule (shared across
  vertical and horizontal axes) whose firing counts depend only on the orthogonal shift and sum to
  at most `t / (r0 - 1)`.
- `patch_shifted_tour`: executes the 4 mutually orthogonal phases (vertical patching, horizontal
  patching, level-`lev2` portal snapping, and zero-cost single-point parity reduction), producing a
  portal-aligned Eulerian grid multigraph with at most `r0 + 4` bridges per side of every dissection
  box.
- `exists_good_shift_patched_tours`: averages over `(a, b) ∈ {0, ..., L - 1}²` for `K` tours
  simultaneously to prove the existence of a good shift with cost multiplier
  `1 + √2 * (8 / (r0 - 1) + (h + 1) / m0)`.
-/

public section

namespace Papers.arxiv_2209_05520

open Cslib.Algorithms.Lean.Euler

/-! ### 2-Adic Dissection Level and Shift Averages -/

/-- Highest exponent `j ≤ h` such that `2^j ∣ n` (returns `0` when `n` is odd or `h = 0`). -/
@[expose] def lev2 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | h + 1, n => if 2 ^ (h + 1) ∣ n then h + 1 else lev2 h n

theorem lev2_le (h n : ℕ) : lev2 h n ≤ h := by
  induction h with
  | zero => simp [lev2]
  | succ h ih => unfold lev2; split_ifs <;> omega

theorem pow_lev2_dvd (h n : ℕ) : 2 ^ lev2 h n ∣ n := by
  induction h with
  | zero => simp [lev2]
  | succ h ih =>
    unfold lev2
    split_ifs with hd
    · exact hd
    · exact ih

theorem le_lev2_iff {h n j : ℕ} (hj : j ≤ h) : j ≤ lev2 h n ↔ 2 ^ j ∣ n := by
  induction h with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0; simp [lev2]
  | succ h ih =>
    unfold lev2
    split_ifs with hd
    · constructor
      · intro _; exact dvd_trans (Nat.pow_dvd_pow 2 hj) hd
      · intro _; exact hj
    · by_cases hjeq : j = h + 1
      · subst hjeq
        have hlt : lev2 h n ≤ h := lev2_le h n
        exact ⟨fun h1 => by omega, fun h2 => absurd h2 hd⟩
      · exact ih (by omega)

theorem lev2_lt_of_not_dvd {h n j : ℕ} (hj : j ≤ h) (hnd : ¬ 2 ^ j ∣ n) : lev2 h n < j := by
  by_contra hge
  exact hnd ((le_lev2_iff hj).mp (by omega))

/-- Exact count of shifts `a ∈ {0, ..., d * m - 1}` with `d ∣ u + a`. -/
private theorem count_dvd_range_mul (u d : ℕ) (hd : 0 < d) :
    ∀ m : ℕ, ((List.range (m * d)).filter fun a => decide (d ∣ u + a)).length = m := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have hmul : (m + 1) * d = m * d + d := by ring
    rw [hmul, List.range_add, List.filter_append, List.length_append, ih]
    suffices h1 :
        (((List.range d).map (m * d + ·)).filter fun a => decide (d ∣ u + a)).length = 1 by
      omega
    rw [List.filter_map, List.length_map]
    -- Exactly one `r < d` satisfies `d ∣ u + (m * d + r)`, namely `r = (d - (u % d)) % d`.
    let r0 := (d - u % d) % d
    have hr0_lt : r0 < d := Nat.mod_lt _ hd
    have hiff : ∀ r < d, (d ∣ u + (m * d + r)) ↔ r = r0 := by
      intro r hr
      have hmod : (u + (m * d + r)) % d = (u % d + r) % d := by
        rw [Nat.add_mod, Nat.add_mod (m * d) r, Nat.mul_mod_left, zero_add, Nat.mod_mod,
          Nat.mod_eq_of_lt hr]
      rw [Nat.dvd_iff_mod_eq_zero, hmod]
      have hu_lt : u % d < d := Nat.mod_lt u hd
      by_cases hu0 : u % d = 0
      · have hr0_0 : r0 = 0 := by simp [r0, hu0]
        rw [hu0, zero_add, Nat.mod_eq_of_lt hr, hr0_0]
      · have hr0_val : r0 = d - u % d := by
          dsimp only [r0]; exact Nat.mod_eq_of_lt (by omega)
        rw [hr0_val]
        constructor
        · intro h
          have hlt2 : u % d + r < 2 * d := by omega
          by_cases hlt1 : u % d + r < d
          · rw [Nat.mod_eq_of_lt hlt1] at h; omega
          · have hsub : (u % d + r) % d = u % d + r - d := by
              have := Nat.mod_eq_sub_mod (by omega : d ≤ u % d + r)
              rw [this, Nat.mod_eq_of_lt (by omega)]
            rw [hsub] at h; omega
        · intro hr_eq; rw [hr_eq, Nat.add_sub_of_le (by omega), Nat.mod_self]
    have hfilt : ((List.range d).filter fun x => decide (d ∣ u + (m * d + x))) = [r0] := by
      have hsub : ∀ k ≤ d,
          ((List.range k).filter fun x => decide (d ∣ u + (m * d + x))) =
            if r0 < k then [r0] else [] := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [List.range_succ, List.filter_append, ihk (by omega), List.filter_cons,
            List.filter_nil]
          have hiffk := hiff k (by omega)
          by_cases hkr : k = r0
          · have ht : decide (d ∣ u + (m * d + k)) = true := decide_eq_true (hiffk.mpr hkr)
            subst hkr
            simp [ht]
          · have hf : decide (d ∣ u + (m * d + k)) = false :=
              decide_eq_false (mt hiffk.mp hkr)
            simp only [hf, Bool.false_eq_true, ↓reduceIte, List.append_nil]
            have hcmp : (r0 < k) ↔ (r0 < k + 1) := by omega
            simp [hcmp]
      simpa [hr0_lt] using hsub d (le_refl d)
    simpa [Function.comp_def] using congrArg List.length hfilt

/-- Exact shift count: among `a ∈ {0, ..., 2^h - 1}`, exactly `2^{h - j}` shifts have
`2^j ∣ u + a`. -/
theorem count_dvd_shift (h u j : ℕ) (hj : j ≤ h) :
    ((List.range (2 ^ h)).filter fun a => decide (2 ^ j ∣ u + a)).length = 2 ^ (h - j) := by
  have hpow : 2 ^ h = 2 ^ (h - j) * 2 ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hj]
  rw [hpow]
  exact count_dvd_range_mul u (2 ^ j) (Nat.pos_of_ne_zero (by positivity)) (2 ^ (h - j))

/-- Exact binary identity `2^k = 1 + ∑_{j=0}^{k-1} 2^j`, giving a telescoping sum for
`2^(lev2 h n)`. -/
private theorem pow_lev2_eq_sum (h n : ℕ) :
    2 ^ lev2 h n = 1 + ((List.range h).map fun j =>
      if 2 ^ (j + 1) ∣ n then 2 ^ j else 0).sum := by
  induction h with
  | zero => simp [lev2]
  | succ h ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    unfold lev2
    split_ifs with hd
    · have hprev : ∀ j ∈ List.range h, 2 ^ (j + 1) ∣ n := fun j hj =>
        dvd_trans (Nat.pow_dvd_pow 2 (by have := List.mem_range.mp hj; omega)) hd
      have hsum : ((List.range h).map fun j => if 2 ^ (j + 1) ∣ n then 2 ^ j else 0).sum =
          ((List.range h).map fun j => 2 ^ j).sum := by
        congr 1; exact List.map_congr_left fun j hj => by simp [hprev j hj]
      have hgeom : ∀ m : ℕ, 1 + ((List.range m).map fun j => 2 ^ j).sum = 2 ^ m := by
        intro m; induction m with
        | zero => simp
        | succ m ihm =>
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
            List.sum_singleton, pow_succ]
          omega
      rw [hsum, ← Nat.add_assoc, hgeom h, pow_succ]; ring
    · rw [add_zero]; exact ih

/-- Shift average of `2^(lev2 h (u + a))` over `a < 2^h` is at most `(h + 1) * 2^h`. -/
theorem sum_pow_lev2_shift_le (h u : ℕ) :
    ((List.range (2 ^ h)).map fun a => 2 ^ lev2 h (u + a)).sum ≤ (h + 1) * 2 ^ h := by
  have h1 : ∀ a, 2 ^ lev2 h (u + a) =
      1 + ((List.range h).map fun j => if 2 ^ (j + 1) ∣ u + a then 2 ^ j else 0).sum :=
    fun a => pow_lev2_eq_sum h (u + a)
  have hswap : ∀ (A B : List ℕ) (f : ℕ → ℕ → ℕ),
      (A.map fun a => (B.map fun j => f a j).sum).sum =
      (B.map fun j => (A.map fun a => f a j).sum).sum := by
    intro A B f
    induction A with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      clear ih
      induction B with
      | nil => simp
      | cons b bs ihb => simp only [List.map_cons, List.sum_cons]; omega
  have hconst : ∀ (A : List ℕ) (c : ℕ), (A.map fun _ => c).sum = A.length * c := by
    intro A c; induction A with
    | nil => simp
    | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring
  have hsum_add : ∀ (A : List ℕ) (f g : ℕ → ℕ),
      (A.map fun a => f a + g a).sum = (A.map f).sum + (A.map g).sum := by
    intro A f g; induction A with
    | nil => simp
    | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; omega
  have hterm : ∀ j < h,
      ((List.range (2 ^ h)).map fun a => if 2 ^ (j + 1) ∣ u + a then 2 ^ j else 0).sum =
        2 ^ (h - 1) := by
    intro j hj
    have hfilt : ∀ (l : List ℕ) (p : ℕ → Bool) (c : ℕ),
        (l.map fun a => if p a = true then c else 0).sum = (l.filter p).length * c := by
      intro l p c; induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        cases p a <;> simp [ih]; ring
    have heq := hfilt (List.range (2 ^ h)) (fun a => decide (2 ^ (j + 1) ∣ u + a)) (2 ^ j)
    have heq2 : ((List.range (2 ^ h)).map fun a => if 2 ^ (j + 1) ∣ u + a then 2 ^ j else 0).sum =
        ((List.range (2 ^ h)).filter fun a => decide (2 ^ (j + 1) ∣ u + a)).length * 2 ^ j := by
      simpa [decide_eq_true_eq] using heq
    rw [heq2, count_dvd_shift h u (j + 1) (by omega), ← pow_add]
    congr 1; omega
  have hmain : ((List.range (2 ^ h)).map fun a => 2 ^ lev2 h (u + a)).sum =
      2 ^ h + h * 2 ^ (h - 1) := by
    have hmap : ((List.range (2 ^ h)).map fun a => 2 ^ lev2 h (u + a)) =
        (List.range (2 ^ h)).map fun a =>
          1 + ((List.range h).map fun j => if 2 ^ (j + 1) ∣ u + a then 2 ^ j else 0).sum :=
      List.map_congr_left fun a _ => h1 a
    rw [hmap, hsum_add, hconst, List.length_range, Nat.mul_one, hswap]
    have hinner : ((List.range h).map fun j =>
        ((List.range (2 ^ h)).map fun a => if 2 ^ (j + 1) ∣ u + a then 2 ^ j else 0).sum) =
        (List.range h).map fun _ => 2 ^ (h - 1) :=
      List.map_congr_left fun j hj => hterm j (List.mem_range.mp hj)
    rw [hinner, hconst, List.length_range]
  rw [hmain]
  have hle : 2 ^ (h - 1) ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le h 1)
  have hmul : h * 2 ^ (h - 1) ≤ h * 2 ^ h := Nat.mul_le_mul_left h hle
  calc 2 ^ h + h * 2 ^ (h - 1) ≤ 2 ^ h + h * 2 ^ h := by omega
    _ = (h + 1) * 2 ^ h := by ring

/-! ### Pure Combinatorial 1D Open-Interval Patching Schedule -/

/-- Decidable predicate for whether coordinate `c` lies strictly inside open segment
`(q * W, (q + 1) * W)`. -/
@[expose] noncomputable def inOpenSeg (W q : ℕ) (p : ℕ × ℝ) : Bool :=
  by classical exact decide (((q * W : ℕ) : ℝ) < p.2 ∧ p.2 < (((q + 1) * W : ℕ) : ℝ))

theorem inOpenSeg_eq (W q : ℕ) (p : ℕ × ℝ) :
    inOpenSeg W q p =
      by classical exact decide (((q * W : ℕ) : ℝ) < p.2 ∧ p.2 < (((q + 1) * W : ℕ) : ℝ)) := rfl

/-- Sorted merge of `(ℕ × ℝ)` in lexicographic non-decreasing order `(c, coord)`. -/
@[expose] noncomputable def sortPts (pts : List (ℕ × ℝ)) : List (ℕ × ℝ) :=
  by classical exact pts.mergeSort fun a b => decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2))

theorem sortPts_perm (pts : List (ℕ × ℝ)) : (sortPts pts).Perm pts := by
  classical exact List.mergeSort_perm pts _

theorem sortPts_pairwise {pts : List (ℕ × ℝ)}
    (hb : ∀ p ∈ pts, (p.1 : ℝ) ≤ p.2 ∧ p.2 ≤ (p.1 : ℝ) + 1) :
    (sortPts pts).Pairwise fun a b => a.1 ≤ b.1 ∧ a.2 ≤ b.2 := by
  classical
  have hle : ∀ a b : ℕ × ℝ,
      ((a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)) ∨ (b.1 < a.1 ∨ (b.1 = a.1 ∧ b.2 ≤ a.2))) := by
    intro a b
    by_cases h1 : a.1 < b.1
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : b.1 < a.1
      · exact Or.inr (Or.inl h2)
      · have heq : a.1 = b.1 := by omega
        rcases le_total a.2 b.2 with h | h
        · exact Or.inl (Or.inr ⟨heq, h⟩)
        · exact Or.inr (Or.inr ⟨heq.symm, h⟩)
  have htr : ∀ a b c : ℕ × ℝ,
      decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)) = true →
      decide (b.1 < c.1 ∨ (b.1 = c.1 ∧ b.2 ≤ c.2)) = true →
      decide (a.1 < c.1 ∨ (a.1 = c.1 ∧ a.2 ≤ c.2)) = true := by
    intro a b c h1 h2
    simp only [decide_eq_true_eq] at h1 h2 ⊢
    rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, le_trans h1b h2b⟩
  have htot : ∀ a b : ℕ × ℝ,
      (decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)) ||
        decide (b.1 < a.1 ∨ (b.1 = a.1 ∧ b.2 ≤ a.2))) = true := by
    intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hle a b
  have hpw := List.pairwise_mergeSort htr htot pts
  have hmem : ∀ p ∈ sortPts pts, (p.1 : ℝ) ≤ p.2 ∧ p.2 ≤ (p.1 : ℝ) + 1 := fun p hp =>
    hb p ((sortPts_perm pts).mem_iff.mp hp)
  clear htr htot hle
  suffices hgen : ∀ l : List (ℕ × ℝ),
      (∀ p ∈ l, (p.1 : ℝ) ≤ p.2 ∧ p.2 ≤ (p.1 : ℝ) + 1) →
      l.Pairwise (fun a b => decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)) = true) →
      l.Pairwise (fun a b => a.1 ≤ b.1 ∧ a.2 ≤ b.2) from hgen (sortPts pts) hmem hpw
  intro l hbl hpl
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.pairwise_cons] at hpl ⊢
    refine ⟨fun b hb => ?_, ih (fun q hq => hbl q (List.mem_cons_of_mem a hq)) hpl.2⟩
    have hcond := of_decide_eq_true (hpl.1 b hb)
    have ha := hbl a List.mem_cons_self
    have hb' := hbl b (List.mem_cons_of_mem a hb)
    rcases hcond with hlt | ⟨heq, hle'⟩
    · refine ⟨by omega, ?_⟩
      have : ((a.1 : ℝ) + 1) ≤ (b.1 : ℝ) := by exact_mod_cast hlt
      linarith
    · exact ⟨by omega, hle'⟩

/-- One open-segment step of the pure 1D patching schedule: if `sel` in `(q * W, (q + 1) * W)` has
length `> r0`, replace it by `1` or `2` copies of its sorted maximum and increment the firing count
by `1`. -/
@[expose] noncomputable def segPatchStep (r0 W q : ℕ) (st : List (ℕ × ℝ) × ℕ) :
    List (ℕ × ℝ) × ℕ :=
  let sel := st.1.filter (inOpenSeg W q)
  let rest := st.1.filter fun p => !(inOpenSeg W q p)
  if h : r0 < sel.length then
    let sp := sortPts sel
    have hne : sp ≠ [] := by
      intro h0
      have hlen := (sortPts_perm sel).length_eq
      rw [show sortPts sel = [] from h0] at hlen; simp at hlen; omega
    let pMax := sp.getLast hne
    let k := if sel.length % 2 = 1 then 1 else 2
    (List.replicate k pMax ++ rest, st.2 + 1)
  else st

theorem segPatchStep_snd_le (r0 W q : ℕ) (st : List (ℕ × ℝ) × ℕ) :
    st.2 ≤ (segPatchStep r0 W q st).2 := by
  unfold segPatchStep; dsimp only; split_ifs <;> omega

theorem segPatchStep_nil (r0 W q c : ℕ) : segPatchStep r0 W q ([], c) = ([], c) := by
  simp [segPatchStep]

/-- Runs one level (width `W`) across all `q ∈ List.range (2 * L)`. -/
@[expose] noncomputable def levelPatchStep (r0 L W : ℕ) (pts : List (ℕ × ℝ)) :
    List (ℕ × ℝ) × ℕ :=
  (List.range (2 * L)).foldl (fun st q => segPatchStep r0 W q st) (pts, 0)

/-- Runs `d` bottom-up levels `j = 0, ..., d - 1` of widths `step0 * 2^j`, returning the final
coordinate list and the per-level firing counts `counts : List ℕ` (length `d`). -/
@[expose] noncomputable def axisPatchRun (r0 L step0 : ℕ) (pts : List (ℕ × ℝ)) :
    ℕ → List (ℕ × ℝ) × List ℕ
  | 0 => (pts, [])
  | d + 1 =>
    let prev := axisPatchRun r0 L step0 pts d
    let step := levelPatchStep r0 L (step0 * 2 ^ d) prev.1
    (step.1, prev.2 ++ [step.2])

@[simp] theorem axisPatchRun_zero (r0 L step0 : ℕ) (pts : List (ℕ × ℝ)) :
    axisPatchRun r0 L step0 pts 0 = (pts, []) := rfl

theorem axisPatchRun_succ (r0 L step0 : ℕ) (pts : List (ℕ × ℝ)) (d : ℕ) :
    axisPatchRun r0 L step0 pts (d + 1) =
      let prev := axisPatchRun r0 L step0 pts d
      let step := levelPatchStep r0 L (step0 * 2 ^ d) prev.1
      (step.1, prev.2 ++ [step.2]) := rfl

/-- Splitting a list by a Boolean predicate and its negation yields a permutation of the list. -/
theorem perm_filter_append_filter_not {α : Type*} (p : α → Bool) (l : List α) :
    (l.filter p ++ l.filter fun x => !p x).Perm l := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.filter_cons]
    cases p a
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact List.perm_middle.trans (ih.cons a)
    · simp only [↓reduceIte, Bool.not_true, List.cons_append]
      exact ih.cons a

private theorem segPatchStep_budget {r0 W q : ℕ} (hr0 : 3 ≤ r0) (st : List (ℕ × ℝ) × ℕ) :
    (segPatchStep r0 W q st).1.length + (r0 - 1) * (segPatchStep r0 W q st).2 ≤
      st.1.length + (r0 - 1) * st.2 := by
  by_cases h : r0 < (st.1.filter (inOpenSeg W q)).length
  · simp only [segPatchStep, h, ↓reduceDIte, List.length_append, List.length_replicate]
    have hpart : (st.1.filter (inOpenSeg W q)).length +
        (st.1.filter fun p => !(inOpenSeg W q p)).length = st.1.length := by
      have hp := (perm_filter_append_filter_not (inOpenSeg W q) st.1).length_eq
      rwa [List.length_append] at hp
    have hk : (if (st.1.filter (inOpenSeg W q)).length % 2 = 1 then 1 else 2) ≤ 2 := by
      split_ifs <;> omega
    have hmul : (r0 - 1) * (st.2 + 1) = (r0 - 1) * st.2 + (r0 - 1) := by ring
    omega
  · simp only [segPatchStep, h, ↓reduceDIte]; exact le_refl _

private theorem levelPatchStep_budget {r0 L W : ℕ} (hr0 : 3 ≤ r0) (pts : List (ℕ × ℝ)) :
    (levelPatchStep r0 L W pts).1.length + (r0 - 1) * (levelPatchStep r0 L W pts).2 ≤
      pts.length := by
  have hfold : ∀ (qs : List ℕ) (st : List (ℕ × ℝ) × ℕ),
      (qs.foldl (fun s q => segPatchStep r0 W q s) st).1.length +
        (r0 - 1) * (qs.foldl (fun s q => segPatchStep r0 W q s) st).2 ≤
      st.1.length + (r0 - 1) * st.2 := by
    intro qs
    induction qs with
    | nil => intro st; exact le_refl _
    | cons q qs ih =>
      intro st
      simp only [List.foldl_cons]
      exact (ih _).trans (segPatchStep_budget hr0 st)
  simpa [levelPatchStep] using hfold (List.range (2 * L)) (pts, 0)

/-- Fundamental Arora patching budget: total segment firings across all levels `0..d-1`
are at most `pts.length / (r0 - 1)` (independent of the parallel shift!). -/
theorem axisPatchRun_count_budget {r0 L step0 : ℕ} (hr0 : 3 ≤ r0) (pts : List (ℕ × ℝ)) (d : ℕ) :
    (axisPatchRun r0 L step0 pts d).1.length +
      (r0 - 1) * (axisPatchRun r0 L step0 pts d).2.sum ≤ pts.length := by
  induction d with
  | zero => simp [axisPatchRun]
  | succ d ih =>
    unfold axisPatchRun
    dsimp only
    rw [List.sum_append, List.sum_singleton, Nat.mul_add]
    have hstep := levelPatchStep_budget (L := L) (W := step0 * 2 ^ d) hr0
      (axisPatchRun r0 L step0 pts d).1
    omega

theorem axisPatchRun_counts_length (r0 L step0 : ℕ) (pts : List (ℕ × ℝ)) (d : ℕ) :
    (axisPatchRun r0 L step0 pts d).2.length = d := by
  induction d with
  | zero => simp [axisPatchRun]
  | succ d ih => simp [axisPatchRun, ih]

/-- Prefix stability: the first `d` firing counts of `axisPatchRun ... (d + k)` equal those of
`axisPatchRun ... d` (so running up to `lev2 h (u + a) ≤ h` uses the exact prefix of the
`a`-independent `h + 1`-level schedule!). -/
theorem axisPatchRun_counts_take (r0 L step0 : ℕ) (pts : List (ℕ × ℝ)) {d h : ℕ} (hd : d ≤ h) :
    (axisPatchRun r0 L step0 pts h).2.take d = (axisPatchRun r0 L step0 pts d).2 := by
  induction h with
  | zero =>
    have hd0 : d = 0 := by omega
    subst hd0; simp [axisPatchRun]
  | succ h ih =>
    by_cases heq : d = h + 1
    · subst heq
      rw [List.take_of_length_le (by rw [axisPatchRun_counts_length])]
    · conv_lhs => unfold axisPatchRun
      dsimp only
      rw [List.take_append_of_le_length (by rw [axisPatchRun_counts_length]; omega)]
      exact ih (by omega)

/-- Key bound on open-segment counts after `levelPatchStep`:
1. Every open segment of width `W` with `q < 2 * L` has `≤ r0` points.
2. For any `W' ∣ W`, no open segment of width `W'` can exceed `max (old count) 2`! -/
private theorem segPatchStep_preserves_open {r0 W q : ℕ} (hr0 : 3 ≤ r0)
    (st : List (ℕ × ℝ) × ℕ) :
    (∀ p ∈ (segPatchStep r0 W q st).1, p ∈ st.1) ∧
    ((segPatchStep r0 W q st).1.filter (inOpenSeg W q)).length ≤ r0 ∧
    (∀ q' ≠ q,
      ((segPatchStep r0 W q st).1.filter (inOpenSeg W q')).length =
        (st.1.filter (inOpenSeg W q')).length) ∧
    (∀ W' q', W' ∣ W → 0 < W' →
      ((segPatchStep r0 W q st).1.filter (inOpenSeg W' q')).length ≤
        max ((st.1.filter (inOpenSeg W' q')).length) r0) := by
  have hdisj : ∀ q₁ q₂, q₁ ≠ q₂ → ∀ p, inOpenSeg W q₁ p = true → inOpenSeg W q₂ p = false := by
    intro q₁ q₂ hne p h1
    classical
    simp only [inOpenSeg, decide_eq_true_eq, decide_eq_false_iff_not, not_and] at h1 ⊢
    intro h2 h3
    by_cases hlt : q₁ < q₂
    · have : (((q₁ + 1) * W : ℕ) : ℝ) ≤ ((q₂ * W : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_right W hlt
      linarith
    · have hgt : q₂ < q₁ := by omega
      have : (((q₂ + 1) * W : ℕ) : ℝ) ≤ ((q₁ * W : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_right W hgt
      linarith
  by_cases h : r0 < (st.1.filter (inOpenSeg W q)).length
  · simp only [segPatchStep, h, ↓reduceDIte]
    set sel := st.1.filter (inOpenSeg W q)
    set rest := st.1.filter fun p => !(inOpenSeg W q p)
    set sp := sortPts sel
    have hne : sp ≠ [] := by
      intro h0
      have hlen := (sortPts_perm sel).length_eq
      rw [show sortPts sel = [] from h0] at hlen; simp at hlen; omega
    set pMax := sp.getLast hne
    set k := if sel.length % 2 = 1 then 1 else 2
    have hk_le : k ≤ 2 := by dsimp only [k]; split_ifs <;> omega
    have hpMax_sel : pMax ∈ sel := (sortPts_perm sel).mem_iff.mp (List.getLast_mem hne)
    have hpMax_st : pMax ∈ st.1 := (List.mem_filter.mp hpMax_sel).1
    have hpMax_in : inOpenSeg W q pMax = true := (List.mem_filter.mp hpMax_sel).2
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with hrep | hrest
      · rw [(List.mem_replicate.mp hrep).2]; exact hpMax_st
      · exact (List.mem_filter.mp hrest).1
    · rw [List.filter_append, List.length_append]
      have hrest0 : (rest.filter (inOpenSeg W q)).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro p hp
        have hnp := (List.mem_filter.mp hp).2
        cases h1 : inOpenSeg W q p
        · exact Bool.false_ne_true
        · rw [h1] at hnp; exact Bool.noConfusion hnp
      have hrep_le : ((List.replicate k pMax).filter (inOpenSeg W q)).length ≤ k :=
        List.length_filter_le _ _ |>.trans (by simp)
      omega
    · intro q' hq'
      rw [List.filter_append, List.length_append]
      have hrep0 : ((List.replicate k pMax).filter (inOpenSeg W q')).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro p hp
        rw [(List.mem_replicate.mp hp).2]
        simp [hdisj q q' (Ne.symm hq') pMax hpMax_in]
      have hrest_eq : rest.filter (inOpenSeg W q') = st.1.filter (inOpenSeg W q') := by
        dsimp only [rest]
        rw [List.filter_filter]
        refine List.filter_congr fun p _ => ?_
        cases h1 : inOpenSeg W q' p
        · simp
        · simp [hdisj q' q hq' p h1]
      rw [hrep0, zero_add, hrest_eq]
    · intro W' q' hdvd hW'pos
      obtain ⟨m, rfl⟩ := hdvd
      have hm_or : ((q' + 1) ≤ q * m) ∨ ((q + 1) * m ≤ q') ∨
          (q * m ≤ q' ∧ q' + 1 ≤ (q + 1) * m) := by omega
      rcases hm_or with hleft | hright | hsub
      · -- Disjoint on the left: `inOpenSeg W' q'` implies `!(inOpenSeg (W' * m) q)`
        have hdisj' : ∀ p, inOpenSeg W' q' p = true → inOpenSeg (W' * m) q p = false := by
          intro p h1
          classical
          simp only [inOpenSeg, decide_eq_true_eq, decide_eq_false_iff_not, not_and] at h1 ⊢
          intro h2 _
          have : (((q' + 1) * W' : ℕ) : ℝ) ≤ ((q * (W' * m) : ℕ) : ℝ) := by
            exact_mod_cast (show (q' + 1) * W' ≤ q * (W' * m) by
              calc (q' + 1) * W' ≤ (q * m) * W' := Nat.mul_le_mul_right W' hleft
                _ = q * (W' * m) := by ring)
          linarith
        have hrep0 : ((List.replicate k pMax).filter (inOpenSeg W' q')).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro p hp hc; rw [(List.mem_replicate.mp hp).2] at hc
          have := hdisj' pMax hc; simp [hpMax_in] at this
        have hrest_eq : rest.filter (inOpenSeg W' q') = st.1.filter (inOpenSeg W' q') := by
          dsimp only [rest]; rw [List.filter_filter]
          refine List.filter_congr fun p _ => ?_
          cases h1 : inOpenSeg W' q' p
          · simp
          · simp [hdisj' p h1]
        rw [List.filter_append, List.length_append, hrep0, zero_add, hrest_eq]
        exact le_max_left _ _
      · -- Disjoint on the right
        have hdisj' : ∀ p, inOpenSeg W' q' p = true → inOpenSeg (W' * m) q p = false := by
          intro p h1
          classical
          simp only [inOpenSeg, decide_eq_true_eq, decide_eq_false_iff_not, not_and] at h1 ⊢
          intro _ h3
          have : (((q + 1) * (W' * m) : ℕ) : ℝ) ≤ ((q' * W' : ℕ) : ℝ) := by
            exact_mod_cast (show (q + 1) * (W' * m) ≤ q' * W' by
              calc (q + 1) * (W' * m) = ((q + 1) * m) * W' := by ring
                _ ≤ q' * W' := Nat.mul_le_mul_right W' hright)
          linarith
        have hrep0 : ((List.replicate k pMax).filter (inOpenSeg W' q')).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro p hp hc; rw [(List.mem_replicate.mp hp).2] at hc
          have := hdisj' pMax hc; simp [hpMax_in] at this
        have hrest_eq : rest.filter (inOpenSeg W' q') = st.1.filter (inOpenSeg W' q') := by
          dsimp only [rest]; rw [List.filter_filter]
          refine List.filter_congr fun p _ => ?_
          cases h1 : inOpenSeg W' q' p
          · simp
          · simp [hdisj' p h1]
        rw [List.filter_append, List.length_append, hrep0, zero_add, hrest_eq]
        exact le_max_left _ _
      · -- Subinterval: every point of `inOpenSeg W' q'` is inside `inOpenSeg (W' * m) q`,
        -- so `rest` contributes 0 points and `replicate k pMax` contributes at most `k ≤ 2 ≤ r0`!
        have hsub' : ∀ p, inOpenSeg W' q' p = true → inOpenSeg (W' * m) q p = true := by
          intro p h1
          classical
          simp only [inOpenSeg, decide_eq_true_eq] at h1 ⊢
          have hlo : ((q * (W' * m) : ℕ) : ℝ) ≤ ((q' * W' : ℕ) : ℝ) := by
            exact_mod_cast (show q * (W' * m) ≤ q' * W' by
              calc q * (W' * m) = (q * m) * W' := by ring
                _ ≤ q' * W' := Nat.mul_le_mul_right W' hsub.1)
          have hhi : (((q' + 1) * W' : ℕ) : ℝ) ≤ (((q + 1) * (W' * m) : ℕ) : ℝ) := by
            exact_mod_cast (show (q' + 1) * W' ≤ (q + 1) * (W' * m) by
              calc (q' + 1) * W' ≤ ((q + 1) * m) * W' := Nat.mul_le_mul_right W' hsub.2
                _ = (q + 1) * (W' * m) := by ring)
          exact ⟨lt_of_le_of_lt hlo h1.1, lt_of_lt_of_le h1.2 hhi⟩
        have hrest0 : (rest.filter (inOpenSeg W' q')).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro p hp hc
          have hnp := (List.mem_filter.mp hp).2
          have := hsub' p hc; simp [this] at hnp
        have hrep_le : ((List.replicate k pMax).filter (inOpenSeg W' q')).length ≤ k :=
          (List.length_filter_le _ _).trans (by simp)
        rw [List.filter_append, List.length_append, hrest0, add_zero]
        exact le_trans (by omega) (le_max_right _ _)
  · have hst : segPatchStep r0 W q st = st := by simp [segPatchStep, h]
    rw [hst]
    exact ⟨fun _ hp => hp, by omega, fun _ _ => rfl, fun _ _ _ _ => le_max_left _ _⟩

theorem axisPatchRun_open_le {r0 L step0 : ℕ} (hr0 : 3 ≤ r0) (hstep : 0 < step0)
    (pts : List (ℕ × ℝ)) (d : ℕ) :
    (∀ p ∈ (axisPatchRun r0 L step0 pts d).1, p ∈ pts) ∧
    ∀ j < d, ∀ q < 2 * L,
      ((axisPatchRun r0 L step0 pts d).1.filter (inOpenSeg (step0 * 2 ^ j) q)).length ≤ r0 := by
  have hlevel : ∀ W, 0 < W → ∀ (cur : List (ℕ × ℝ)),
      (∀ p ∈ (levelPatchStep r0 L W cur).1, p ∈ cur) ∧
      (∀ q < 2 * L, ((levelPatchStep r0 L W cur).1.filter (inOpenSeg W q)).length ≤ r0) ∧
      (∀ W' q', W' ∣ W → 0 < W' →
        ((levelPatchStep r0 L W cur).1.filter (inOpenSeg W' q')).length ≤
          max ((cur.filter (inOpenSeg W' q')).length) r0) := by
    intro W hW cur
    suffices hfold : ∀ m ≤ 2 * L,
        let st := (List.range m).foldl (fun s q => segPatchStep r0 W q s) (cur, 0)
        (∀ p ∈ st.1, p ∈ cur) ∧
        (∀ q < m, (st.1.filter (inOpenSeg W q)).length ≤ r0) ∧
        (∀ W' q', W' ∣ W → 0 < W' →
          (st.1.filter (inOpenSeg W' q')).length ≤
            max ((cur.filter (inOpenSeg W' q')).length) r0) by
      exact hfold (2 * L) (le_refl _)
    intro m hm
    induction m with
    | zero =>
      refine ⟨fun _ h => h, fun _ h => by omega, fun _ _ _ _ => le_max_left _ _⟩
    | succ m ihm =>
      obtain ⟨hmem, hle_m, hsub_m⟩ := ihm (by omega)
      set prev := (List.range m).foldl (fun s q => segPatchStep r0 W q s) (cur, 0)
      have hstep_eq : (List.range (m + 1)).foldl (fun s q => segPatchStep r0 W q s) (cur, 0) =
          segPatchStep r0 W m prev := by
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hstep_eq]
      obtain ⟨h1, h2, h3, h4⟩ := segPatchStep_preserves_open (W := W) (q := m) hr0 prev
      refine ⟨fun p hp => hmem p (h1 p hp), ?_, ?_⟩
      · intro q hq
        by_cases hqm : q = m
        · subst hqm; exact h2
        · rw [h3 q hqm]; exact hle_m q (by omega)
      · intro W' q' hdvd hW'pos
        have hstep4 := h4 W' q' hdvd hW'pos
        have hprev4 := hsub_m W' q' hdvd hW'pos
        exact hstep4.trans (max_le hprev4 (le_max_right _ _))
  induction d with
  | zero => exact ⟨fun _ h => h, fun _ hj => by omega⟩
  | succ d ih =>
    obtain ⟨hmem_d, hopen_d⟩ := ih
    obtain ⟨hmem_s, hopen_s, hpres_s⟩ := hlevel (step0 * 2 ^ d) (by positivity)
      (axisPatchRun r0 L step0 pts d).1
    unfold axisPatchRun; dsimp only
    refine ⟨fun p hp => hmem_d p (hmem_s p hp), ?_⟩
    intro j hj q hq
    by_cases hjd : j = d
    · subst hjd; exact hopen_s q hq
    · have hdvd : step0 * 2 ^ j ∣ step0 * 2 ^ d :=
        Nat.mul_dvd_mul_left step0 (Nat.pow_dvd_pow 2 (by omega))
      have h1 := hpres_s (step0 * 2 ^ j) q hdvd (by positivity)
      have h2 := hopen_d j (by omega) q hq
      exact h1.trans (max_le h2 (le_refl _))

/-! ### Bridge Extraction and Multigraph Execution of Phases 1–4 -/

/-- Decidable test whether edge `e` is a vertical bridge on line `x = u` (`1 ≤ u`). -/
@[expose] noncomputable def isVBridgeOn (u : ℕ) (e : GVert × GVert) : Bool :=
  by classical exact decide (∃ cy y, IsVBridgeAt u cy y e)

theorem isVBridgeOn_eq (u : ℕ) (e : GVert × GVert) :
    isVBridgeOn u e = by classical exact decide (∃ cy y, IsVBridgeAt u cy y e) := rfl

/-- Decidable test whether edge `e` is a horizontal bridge on line `y = v` (`1 ≤ v`). -/
@[expose] noncomputable def isHBridgeOn (v : ℕ) (e : GVert × GVert) : Bool :=
  by classical exact decide (∃ cx x, IsHBridgeAt cx v x e)

theorem isHBridgeOn_eq (v : ℕ) (e : GVert × GVert) :
    isHBridgeOn v e = by classical exact decide (∃ cx x, IsHBridgeAt cx v x e) := rfl

/-- Extracts the `(cy, y)` coordinates of a vertical bridge on `x = u`. -/
@[expose] noncomputable def vBridgeCoord (e : GVert × GVert) : ℕ × ℝ :=
  match e.1 with
  | GVert.port _ cy _ y => (cy, y)
  | GVert.leaf _ _ => (0, 0)

@[simp] theorem vBridgeCoord_port (cx cy : ℕ) (s : Fin 4) (y : ℝ) (v : GVert) :
    vBridgeCoord (GVert.port cx cy s y, v) = (cy, y) := rfl

/-- Extracts the `(cx, x)` coordinates of a horizontal bridge on `y = v`. -/
@[expose] noncomputable def hBridgeCoord (e : GVert × GVert) : ℕ × ℝ :=
  match e.1 with
  | GVert.port cx _ _ x => (cx, x)
  | GVert.leaf _ _ => (0, 0)

@[simp] theorem hBridgeCoord_port (cx cy : ℕ) (s : Fin 4) (x : ℝ) (v : GVert) :
    hBridgeCoord (GVert.port cx cy s x, v) = (cx, x) := rfl

theorem isVBridgeAt_of_isVBridgeOn {u : ℕ} {e : GVert × GVert}
    (h : isVBridgeOn u e = true) :
    IsVBridgeAt u (vBridgeCoord e).1 (vBridgeCoord e).2 e := by
  classical
  simp only [isVBridgeOn, decide_eq_true_eq] at h
  obtain ⟨cy, y, hu, hor⟩ := h
  rcases hor with rfl | rfl <;>
    exact ⟨hu, by simp [vBridgeCoord, mkVBridge_eq, Prod.swap]⟩

theorem isHBridgeAt_of_isHBridgeOn {v : ℕ} {e : GVert × GVert}
    (h : isHBridgeOn v e = true) :
    IsHBridgeAt (hBridgeCoord e).1 v (hBridgeCoord e).2 e := by
  classical
  simp only [isHBridgeOn, decide_eq_true_eq] at h
  obtain ⟨cx, x, hv, hor⟩ := h
  rcases hor with rfl | rfl <;>
    exact ⟨hv, by simp [hBridgeCoord, mkHBridge_eq, Prod.swap]⟩

theorem vBridgeCoord_in_bounds {L u : ℕ} {e : GVert × GVert}
    (hval : IsValidGridEdge L e) (hv : isVBridgeOn u e = true) :
    (vBridgeCoord e).1 < 2 * L ∧ ((vBridgeCoord e).1 : ℝ) ≤ (vBridgeCoord e).2 ∧
      (vBridgeCoord e).2 ≤ ((vBridgeCoord e).1 : ℝ) + 1 := by
  have hvb := isVBridgeAt_of_isVBridgeOn hv
  rcases hvb with ⟨_, heq | hsw⟩
  · have h1 := hval.1; rw [heq] at h1
    simp only [mkVBridge_eq, GVert.inGrid_port, OfNat.one_ne_ofNat] at h1
    exact h1.2
  · have h1 := hval.1; rw [hsw] at h1
    simp only [mkVBridge_eq, Prod.swap, GVert.inGrid_port, OfNat.ofNat_ne_zero] at h1
    exact h1.2

theorem hBridgeCoord_in_bounds {L v : ℕ} {e : GVert × GVert}
    (hval : IsValidGridEdge L e) (hh : isHBridgeOn v e = true) :
    (hBridgeCoord e).1 < 2 * L ∧ ((hBridgeCoord e).1 : ℝ) ≤ (hBridgeCoord e).2 ∧
      (hBridgeCoord e).2 ≤ ((hBridgeCoord e).1 : ℝ) + 1 := by
  have hhb := isHBridgeAt_of_isHBridgeOn hh
  rcases hhb with ⟨_, heq | hsw⟩
  · have h1 := hval.1; rw [heq] at h1
    simp only [mkHBridge_eq, GVert.inGrid_port, or_true, ↓reduceIte] at h1
    exact ⟨h1.1, h1.2.2⟩
  · have h1 := hval.1; rw [hsw] at h1
    simp only [mkHBridge_eq, Prod.swap, GVert.inGrid_port, true_or, ↓reduceIte] at h1
    exact ⟨h1.1, h1.2.2⟩

theorem isVBridgeAt_unique {u₁ u₂ cy₁ cy₂ : ℕ} {y₁ y₂ : ℝ} {e : GVert × GVert}
    (h1 : IsVBridgeAt u₁ cy₁ y₁ e) (h2 : IsVBridgeAt u₂ cy₂ y₂ e) :
    u₁ = u₂ ∧ cy₁ = cy₂ ∧ y₁ = y₂ := by
  rcases h1 with ⟨hu1, rfl | rfl⟩ <;> rcases h2 with ⟨hu2, h | h⟩ <;>
    (simp only [mkVBridge_eq, Prod.swap, Prod.mk.injEq, GVert.port.injEq, Fin.mk.injEq] at h;
     first | omega | (refine ⟨by omega, by omega, by linarith⟩))

theorem isHBridgeAt_unique {cx₁ cx₂ v₁ v₂ : ℕ} {x₁ x₂ : ℝ} {e : GVert × GVert}
    (h1 : IsHBridgeAt cx₁ v₁ x₁ e) (h2 : IsHBridgeAt cx₂ v₂ x₂ e) :
    cx₁ = cx₂ ∧ v₁ = v₂ ∧ x₁ = x₂ := by
  rcases h1 with ⟨hv1, rfl | rfl⟩ <;> rcases h2 with ⟨hv2, h | h⟩ <;>
    (simp only [mkHBridge_eq, Prod.swap, Prod.mk.injEq, GVert.port.injEq, Fin.mk.injEq] at h;
     first | omega | (refine ⟨by omega, by omega, by linarith⟩))

private theorem pairwise_coord_perm_eq {l₁ l₂ : List (ℕ × ℝ)} (hp : l₁.Perm l₂)
    (h1 : l₁.Pairwise fun a b => a.1 ≤ b.1 ∧ a.2 ≤ b.2)
    (h2 : l₂.Pairwise fun a b => a.1 ≤ b.1 ∧ a.2 ≤ b.2) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact (List.Perm.eq_nil hp.symm).symm
  | cons a as ih =>
    cases l₂ with
    | nil => exact absurd (List.Perm.eq_nil hp) (List.cons_ne_nil a as)
    | cons b bs =>
      have hab : a = b := by
        by_cases heq : a = b
        · exact heq
        · have ha_mem : a ∈ bs :=
            (List.mem_cons.mp (hp.mem_iff.mp List.mem_cons_self)).resolve_left heq
          have hb_mem : b ∈ as :=
            (List.mem_cons.mp (hp.symm.mem_iff.mp List.mem_cons_self)).resolve_left (Ne.symm heq)
          have hle1 := (List.pairwise_cons.mp h1).1 b hb_mem
          have hle2 := (List.pairwise_cons.mp h2).1 a ha_mem
          exact Prod.ext (by omega) (by linarith)
      subst hab
      exact congrArg (a :: ·)
        (ih ((List.perm_cons a).mp hp) (List.pairwise_cons.mp h1).2 (List.pairwise_cons.mp h2).2)

/-- Predicate asserting that every bridge in `H` lies on an exact `m0`-scaled level-`lev2` portal
of its grid line (`2^{lev2 h u + 1} ∣ 2 * m0 * y` vertically and `2^{lev2 h v} ∣ 2 * m0 * x`
horizontally). -/
@[expose] def IsPortalAligned (m0 h : ℕ) (H : List (GVert × GVert)) : Prop :=
  (∀ e ∈ H, ∀ u cy y, IsVBridgeAt u cy y e →
    ∃ k : ℕ, y = (k : ℝ) * ((2 ^ lev2 h u : ℕ) : ℝ) / (m0 : ℝ)) ∧
  (∀ e ∈ H, ∀ cx v x, IsHBridgeAt cx v x e →
    ∃ k : ℕ, x = (k : ℝ) * ((2 ^ lev2 h v : ℕ) : ℝ) / (2 * (m0 : ℝ)))

/-- Predicate asserting that `H` has at most `r0` open-interior bridges in every dissection segment
and at most `2` bridges at any single `(cell, coord)` point, implying at most `r0 + 4` bridges on
every side of every dissection box! -/
@[expose] def IsCrossingBounded (r0 h : ℕ) (H : List (GVert × GVert)) : Prop :=
  (∀ u, 1 ≤ u → u < 2 * 2 ^ h →
    (∀ j ≤ lev2 h u, ∀ q < 2 * 2 ^ h,
      ((H.filter fun e => isVBridgeOn u e && inOpenSeg (2 * 2 ^ j) q (vBridgeCoord e)).length ≤
        r0)) ∧
    (∀ cy y,
      (H.filter fun e => by classical exact decide (IsVBridgeAt u cy y e)).length ≤ 2)) ∧
  (∀ v, 1 ≤ v → v < 2 * 2 ^ h →
    (∀ j ≤ lev2 h v, ∀ q < 2 * 2 ^ h,
      ((H.filter fun e => isHBridgeOn v e && inOpenSeg (2 ^ j) q (hBridgeCoord e)).length ≤
        r0)) ∧
    (∀ cx x,
      (H.filter fun e => by classical exact decide (IsHBridgeAt cx v x e)).length ≤ 2))

/-- Helper: sorting `sel` to match `sortPts (sel.map coord)` gives a permutation witness. -/
theorem perm_sort_by_coord {α : Type*} (coord : α → ℕ × ℝ) (sel : List α) :
    ∃ sel' : List α, sel.Perm sel' ∧ sel'.map coord = sortPts (sel.map coord) := by
  have hp : (sortPts (sel.map coord)).Perm (sel.map coord) := sortPts_perm _
  have hgen : ∀ (l : List α) (ys : List (ℕ × ℝ)), ys.Perm (l.map coord) →
      ∃ l' : List α, l.Perm l' ∧ l'.map coord = ys := by
    intro l ys h
    induction ys generalizing l with
    | nil =>
      have hl : l = [] := List.map_eq_nil_iff.mp (List.Perm.eq_nil h.symm)
      subst hl; exact ⟨[], List.Perm.refl _, rfl⟩
    | cons y ys ih =>
      have hym : y ∈ l.map coord := h.mem_iff.mp List.mem_cons_self
      obtain ⟨x, hx, hxy⟩ := List.mem_map.mp hym
      obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hx
      have hperm1 : (l₁ ++ x :: l₂).Perm (x :: (l₁ ++ l₂)) := List.perm_middle
      have hys_p : ys.Perm ((l₁ ++ l₂).map coord) := by
        have h1 : (y :: ys).Perm (y :: (l₁ ++ l₂).map coord) := by
          refine h.trans ?_
          rw [← hxy]; exact hperm1.map coord
        exact (List.perm_cons y).mp h1
      obtain ⟨l', hl', hmap'⟩ := ih (l₁ ++ l₂) hys_p
      exact ⟨x :: l', hperm1.trans (hl'.cons x), by simp [hxy, hmap']⟩
  exact hgen sel _ hp

/-- Executes one vertical open-segment patching step on `H` along `x = u` for width `W = 2 * 2^j`
(`j ≤ lev2 h u`), tracking exact correspondence with `segPatchStep` and certifying that all newly
added `hBridge`s sit at corners `x = u` with `2^(lev2 h v') ∣ u` (zero open-interior bridges). -/
theorem exec_vSegPatch {h r0 u j q : ℕ}
    (hu1 : 1 ≤ u) [DecidableEq GVert] (hu2 : u < 2 * 2 ^ h) (hj : j ≤ lev2 h u)
    {H : List (GVert × GVert)} {root : GVert}
    (heven : ∀ x, Even (degree H x))
    (hvalid : ∀ e ∈ H, IsValidGridEdge (2 ^ h) e)
    (hconn : ∀ e ∈ H, Relation.EqvGen (fun a b => (a, b) ∈ H) e.1 root)
    {st : List (ℕ × ℝ) × ℕ}
    (hst : st.1.Perm ((H.filter (isVBridgeOn u)).map vBridgeCoord)) :
    let W := 2 * 2 ^ j
    let st' := segPatchStep r0 W q st
    ∃ H' : List (GVert × GVert),
      (∀ x, Even (degree H' x)) ∧
      (∀ e ∈ H', IsValidGridEdge (2 ^ h) e) ∧
      (∀ x, Relation.EqvGen (fun a b => (a, b) ∈ H) x root →
        Relation.EqvGen (fun a b => (a, b) ∈ H') x root) ∧
      (∀ e ∈ H', Relation.EqvGen (fun a b => (a, b) ∈ H') e.1 root) ∧
      (H'.map gEdgeCost).sum ≤ (H.map gEdgeCost).sum + 4 * (W : ℝ) * ((st'.2 - st.2 : ℕ) : ℝ) ∧
      st'.1.Perm ((H'.filter (isVBridgeOn u)).map vBridgeCoord) ∧
      (∀ u' ≠ u, H'.filter (isVBridgeOn u') = H.filter (isVBridgeOn u')) ∧
      (∀ v', ∃ extraC : List (ℕ × ℝ),
        (∀ p ∈ extraC, ∃ m : ℕ, p.2 = ((m * 2 ^ lev2 h v' : ℕ) : ℝ)) ∧
        ((H'.filter (isHBridgeOn v')).map hBridgeCoord).Perm
          (((H.filter (isHBridgeOn v')).map hBridgeCoord) ++ extraC)) := by
  intro W st'
  set pSeg : GVert × GVert → Bool := fun e => isVBridgeOn u e && inOpenSeg W q (vBridgeCoord e)
  set selE := H.filter pSeg
  set restE := H.filter fun e => !pSeg e
  have hperm_split : H.Perm (selE ++ restE) := (perm_filter_append_filter_not pSeg H).symm
  have hsel_coords : (selE.map vBridgeCoord).Perm (st.1.filter (inOpenSeg W q)) := by
    have h1 : selE =
        (H.filter (isVBridgeOn u)).filter (fun e => inOpenSeg W q (vBridgeCoord e)) := by
      dsimp only [selE, pSeg]; rw [List.filter_filter]
      exact List.filter_congr fun e _ => by cases isVBridgeOn u e <;> simp
    rw [h1]
    have hmap : (((H.filter (isVBridgeOn u)).filter fun e =>
        inOpenSeg W q (vBridgeCoord e)).map vBridgeCoord) =
        ((H.filter (isVBridgeOn u)).map vBridgeCoord).filter (inOpenSeg W q) := by
      clear h1 hst hperm_split
      induction H.filter (isVBridgeOn u) with
      | nil => simp
      | cons e es ih =>
        simp only [List.filter_cons, List.map_cons]
        cases inOpenSeg W q (vBridgeCoord e) <;> simp [ih]
    rw [hmap]
    exact (hst.filter (inOpenSeg W q)).symm
  have hlen_eq : selE.length = (st.1.filter (inOpenSeg W q)).length := by
    have := hsel_coords.length_eq; rwa [List.length_map] at this
  by_cases hgt : r0 < (st.1.filter (inOpenSeg W q)).length
  · obtain ⟨sel', hsel_perm, hsel'_map⟩ := perm_sort_by_coord vBridgeCoord selE
    set pts := sortPts (selE.map vBridgeCoord)
    have hpts_ne : pts ≠ [] := by
      intro h0
      have hlen := (sortPts_perm (selE.map vBridgeCoord)).length_eq
      rw [show sortPts (selE.map vBridgeCoord) = [] from h0] at hlen; simp at hlen; omega
    have hpts_b : ∀ p ∈ pts, p.1 < 2 * 2 ^ h ∧ (p.1 : ℝ) ≤ p.2 ∧ p.2 ≤ (p.1 : ℝ) + 1 := by
      intro p hp
      have hm := (sortPts_perm _).mem_iff.mp hp
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
      have heH : e ∈ H := (List.mem_filter.mp he).1
      have heV : isVBridgeOn u e = true := by
        have h := (List.mem_filter.mp he).2
        simp only [pSeg, Bool.and_eq_true] at h; exact h.1
      exact vBridgeCoord_in_bounds (hvalid e heH) heV
    have hpw : pts.Pairwise fun a b => a.1 ≤ b.1 ∧ a.2 ≤ b.2 :=
      sortPts_pairwise fun p hp => by
        have hb := hpts_b p ((sortPts_perm _).symm.mem_iff.mp hp); exact hb.2
    have hsel'_len : sel'.length = pts.length := by rw [← hsel'_map, List.length_map]
    have hsel'_vb : ∀ i (hi : i < pts.length),
        IsVBridgeAt u (pts[i]'hi).1 (pts[i]'hi).2 (sel'[i]'(hsel'_len.symm ▸ hi)) := by
      intro i hi
      have he_mem : sel'[i]'(hsel'_len.symm ▸ hi) ∈ selE :=
        hsel_perm.mem_iff.mpr (List.getElem_mem _)
      have heV : isVBridgeOn u (sel'[i]'(hsel'_len.symm ▸ hi)) = true := by
        have h := (List.mem_filter.mp he_mem).2
        simp only [pSeg, Bool.and_eq_true] at h; exact h.1
      have hcoord : vBridgeCoord (sel'[i]'(hsel'_len.symm ▸ hi)) = pts[i]'hi := by
        have h' := congrArg (fun l => l[i]?) hsel'_map
        rw [List.getElem?_eq_getElem (by rw [List.length_map]; omega), List.getElem_map,
          List.getElem?_eq_getElem hi] at h'
        exact Option.some.inj h'
      rw [← hcoord]; exact isVBridgeAt_of_isVBridgeOn heV
    obtain ⟨H', heven', hvalid', hconn1', hconn2', hcost', extra, rfl, hextra⟩ :=
      patch_vBridges hu1 hu2 heven hvalid hconn
        (hperm_split.trans (hsel_perm.append_right restE))
        hpts_ne hsel'_len hsel'_vb hpw hpts_b
    -- Show `pts.getLast hpts_ne = (sortPts (st.1.filter (inOpenSeg W q))).getLast ...`
    have hst'_eq : st' = (List.replicate
        (if (st.1.filter (inOpenSeg W q)).length % 2 = 1 then 1 else 2)
        ((sortPts (st.1.filter (inOpenSeg W q))).getLast (by
          intro h0; have hlen := (sortPts_perm (st.1.filter (inOpenSeg W q))).length_eq
          rw [h0] at hlen; simp at hlen; omega)) ++
        st.1.filter (fun p => !(inOpenSeg W q p)), st.2 + 1) := by
      dsimp only [st']; unfold segPatchStep; simp [hgt]
    have hsort_eq : pts = sortPts (st.1.filter (inOpenSeg W q)) := by
      have hp_both : pts.Perm (sortPts (st.1.filter (inOpenSeg W q))) :=
        (sortPts_perm _).trans (hsel_coords.trans (sortPts_perm _).symm)
      have hpw2 : (sortPts (st.1.filter (inOpenSeg W q))).Pairwise fun a b =>
          a.1 ≤ b.1 ∧ a.2 ≤ b.2 :=
        sortPts_pairwise fun p hp => by
          have := hst.mem_iff.mp (List.mem_filter.mp hp).1
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp this
          exact (vBridgeCoord_in_bounds (hvalid e (List.mem_filter.mp he).1)
            (List.mem_filter.mp he).2).2
      exact pairwise_coord_perm_eq hp_both hpw hpw2
    have hpMax_eq : pts.getLast hpts_ne =
        (sortPts (st.1.filter (inOpenSeg W q))).getLast (by
          intro h0; have hlen := (sortPts_perm (st.1.filter (inOpenSeg W q))).length_eq
          rw [h0] at hlen; simp at hlen; omega) := by
      congr 1
    have hpts_inSeg : ∀ p ∈ pts, ((q * W : ℕ) : ℝ) < p.2 ∧ p.2 < (((q + 1) * W : ℕ) : ℝ) := by
      intro p hp
      have hm := (sortPts_perm _).mem_iff.mp hp
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
      have hseg := (List.mem_filter.mp he).2
      simp only [pSeg, Bool.and_eq_true] at hseg
      classical
      simpa [inOpenSeg] using hseg.2
    have hdiff_le : (pts.getLast hpts_ne).2 - (pts.head hpts_ne).2 ≤ (W : ℝ) := by
      have h1 := hpts_inSeg _ (List.head_mem hpts_ne)
      have h2 := hpts_inSeg _ (List.getLast_mem hpts_ne)
      have hcast : (((q + 1) * W : ℕ) : ℝ) - ((q * W : ℕ) : ℝ) = (W : ℝ) := by push_cast; ring
      linarith
    have hmin_ge : q * W ≤ (pts.head hpts_ne).1 := by
      have h1 := hpts_inSeg _ (List.head_mem hpts_ne)
      have hb1 := hpts_b _ (List.head_mem hpts_ne)
      have : ((q * W : ℕ) : ℝ) < ((pts.head hpts_ne).1 : ℝ) + 1 := by linarith
      have : q * W < (pts.head hpts_ne).1 + 1 := by exact_mod_cast this
      omega
    have hmax_lt : (pts.getLast hpts_ne).1 < (q + 1) * W := by
      have h2 := hpts_inSeg _ (List.getLast_mem hpts_ne)
      have hb2 := hpts_b _ (List.getLast_mem hpts_ne)
      have : ((pts.getLast hpts_ne).1 : ℝ) < (((q + 1) * W : ℕ) : ℝ) := by linarith
      exact_mod_cast this
    set kBridge := if pts.length % 2 = 1 then 1 else 2
    have hk_eq : kBridge = if (st.1.filter (inOpenSeg W q)).length % 2 = 1 then 1 else 2 := by
      have : pts.length = (st.1.filter (inOpenSeg W q)).length := by
        rw [← hlen_eq, ← List.length_map (f := vBridgeCoord), (sortPts_perm _).length_eq]
      simp [kBridge, this]
    refine ⟨_, heven', hvalid', hconn1', hconn2', ?_, ?_, ?_, ?_⟩
    · have hsub1 : st'.2 - st.2 = 1 := by rw [hst'_eq]; simp
      rw [hsub1]; simp only [Nat.cast_one, mul_one]
      linarith
    · -- Updated vertical bridge coordinates on `x = u`
      have hfilt_nb : (List.replicate kBridge (mkVBridge u (pts.getLast hpts_ne).1
          (pts.getLast hpts_ne).2)).filter (isVBridgeOn u) =
          List.replicate kBridge (mkVBridge u (pts.getLast hpts_ne).1 (pts.getLast hpts_ne).2) := by
        refine List.filter_eq_self.mpr fun e he => ?_
        rw [(List.mem_replicate.mp he).2]
        classical
        exact decide_eq_true ⟨_, _, hu1, Or.inl rfl⟩
      have hfilt_ex : extra.filter (isVBridgeOn u) = [] := by
        rw [List.filter_eq_nil_iff]; intro e he
        classical
        simp only [isVBridgeOn, decide_eq_true_eq, not_exists]
        intro cy y hvb; exact (hextra e he).1 u cy y hvb
      have hfilt_rest : ((restE.filter (isVBridgeOn u)).map vBridgeCoord).Perm
          (st.1.filter fun p => !(inOpenSeg W q p)) := by
        have h1 : restE.filter (isVBridgeOn u) =
            (H.filter (isVBridgeOn u)).filter fun e => !(inOpenSeg W q (vBridgeCoord e)) := by
          dsimp only [restE, pSeg]; rw [List.filter_filter, List.filter_filter]
          exact List.filter_congr fun e _ => by cases isVBridgeOn u e <;> simp
        rw [h1]
        have hmap : (((H.filter (isVBridgeOn u)).filter fun e =>
            !(inOpenSeg W q (vBridgeCoord e))).map vBridgeCoord) =
            ((H.filter (isVBridgeOn u)).map vBridgeCoord).filter fun p => !(inOpenSeg W q p) := by
          clear h1 hst hperm_split
          induction H.filter (isVBridgeOn u) with
          | nil => simp
          | cons e es ih =>
            simp only [List.filter_cons, List.map_cons]
            cases inOpenSeg W q (vBridgeCoord e) <;> simp [ih]
        rw [hmap]; exact (hst.filter _).symm
      rw [hst'_eq, List.filter_append, List.filter_append, hfilt_nb, hfilt_ex, List.append_nil,
        List.map_append]
      have hmap_nb : (List.replicate kBridge (mkVBridge u (pts.getLast hpts_ne).1
          (pts.getLast hpts_ne).2)).map vBridgeCoord =
          List.replicate kBridge (pts.getLast hpts_ne) := by
        simp [vBridgeCoord, mkVBridge_eq]
      rw [hmap_nb, ← hk_eq, ← hpMax_eq]
      exact hfilt_rest.symm.append_left _
    · -- Other vertical lines `u' ≠ u` are completely untouched!
      intro u' hu'
      have hnb0 : (List.replicate kBridge (mkVBridge u (pts.getLast hpts_ne).1
          (pts.getLast hpts_ne).2)).filter (isVBridgeOn u') = [] := by
        rw [List.filter_eq_nil_iff]; intro e he
        rw [(List.mem_replicate.mp he).2]
        classical
        simp only [isVBridgeOn, decide_eq_true_eq, not_exists]
        intro cy y hvb
        exact hu' (isVBridgeAt_unique hvb ⟨hu1, Or.inl rfl⟩).1
      have hex0 : extra.filter (isVBridgeOn u') = [] := by
        rw [List.filter_eq_nil_iff]; intro e he
        classical
        simp only [isVBridgeOn, decide_eq_true_eq, not_exists]
        intro cy y hvb; exact (hextra e he).1 u' cy y hvb
      have hrest_eq : restE.filter (isVBridgeOn u') = H.filter (isVBridgeOn u') := by
        dsimp only [restE, pSeg]; rw [List.filter_filter]
        refine List.filter_congr fun e _ => ?_
        cases h1 : isVBridgeOn u' e
        · simp
        · have hu_false : isVBridgeOn u e = false := by
            classical
            simp only [isVBridgeOn, decide_eq_false_iff_not, not_exists]
            intro cy y hvb
            exact hu' (isVBridgeAt_unique (isVBridgeAt_of_isVBridgeOn h1) hvb).1
          simp [hu_false]
      rw [List.filter_append, List.filter_append, hnb0, hex0, List.nil_append, List.nil_append,
        hrest_eq]
    · -- All newly added `hBridge`s on every `y = v'` sit at exact multiples of `2^(lev2 h v')`!
      intro v'
      refine ⟨(extra.filter (isHBridgeOn v')).map hBridgeCoord, ?_, ?_⟩
      · intro p hp
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
        have he_ex := (List.mem_filter.mp he).1
        have hhb := (List.mem_filter.mp he).2
        rcases (hextra e he_ex).2 with hcell | ⟨cx', v'', _, hv1, hv2, hhb'⟩
        · have := isHBridgeAt_of_isHBridgeOn hhb
          rcases this with ⟨hvpos, heq | heq⟩ <;>
            (rw [heq] at hcell; simp [mkHBridge_eq, Prod.swap] at hcell; omega)
        · have huniq := isHBridgeAt_unique (isHBridgeAt_of_isHBridgeOn hhb) hhb'
          have hv_eq : v' = v'' := huniq.2.1
          have hx_eq : (hBridgeCoord e).2 = (u : ℝ) := huniq.2.2
          subst hv_eq
          have hv_lo : q * W < v' := by omega
          have hv_hi : v' < (q + 1) * W := by omega
          have hndvd : ¬ 2 ^ (j + 1) ∣ v' := by
            rintro ⟨m, hm⟩
            have hW_eq : W = 2 ^ (j + 1) := by dsimp only [W]; rw [pow_succ]; ring
            rw [hW_eq] at hv_lo hv_hi
            have : q < m := by nlinarith
            have : m < q + 1 := by nlinarith
            omega
          have hlev_le : lev2 h v' ≤ j := by
            by_cases hjh : j + 1 ≤ h
            · have := lev2_lt_of_not_dvd hjh hndvd; omega
            · have := lev2_le h v'; omega
          have hdvd_u : 2 ^ lev2 h v' ∣ u :=
            dvd_trans (Nat.pow_dvd_pow 2 (le_trans hlev_le hj)) (pow_lev2_dvd h u)
          obtain ⟨m, hm⟩ := hdvd_u
          refine ⟨m, ?_⟩
          rw [hx_eq, hm, Nat.mul_comm]
      · have hnb0 : (List.replicate kBridge (mkVBridge u (pts.getLast hpts_ne).1
            (pts.getLast hpts_ne).2)).filter (isHBridgeOn v') = [] := by
          rw [List.filter_eq_nil_iff]; intro e he
          rw [(List.mem_replicate.mp he).2]
          classical
          simp only [isHBridgeOn, decide_eq_true_eq, not_exists]
          intro cx x ⟨_, hhb⟩
          rcases hhb with h | h <;> simp [mkVBridge_eq, mkHBridge_eq, Prod.swap] at h
        have hsel0 : selE.filter (isHBridgeOn v') = [] := by
          rw [List.filter_eq_nil_iff]; intro e he
          have heV : isVBridgeOn u e = true := by
            have h := (List.mem_filter.mp he).2
            simp only [pSeg, Bool.and_eq_true] at h; exact h.1
          classical
          simp only [isHBridgeOn, decide_eq_true_eq, not_exists]
          intro cx x hh1
          have hv1 := isVBridgeAt_of_isVBridgeOn heV
          rcases hv1 with ⟨_, heq | heq⟩ <;> rcases hh1 with ⟨_, h | h⟩ <;>
            (rw [heq] at h; simp [mkVBridge_eq, mkHBridge_eq, Prod.swap] at h)
        rw [List.filter_append, List.filter_append, hnb0, List.nil_append, List.map_append]
        have hp := hperm_split.filter (isHBridgeOn v')
        rw [List.filter_append, hsel0, List.nil_append] at hp
        exact List.perm_append_comm.trans ((hp.symm.map hBridgeCoord).append_right _)
  · -- No firing on this segment: `H' = H`!
    have hst'_eq : st' = st := by dsimp only [st']; unfold segPatchStep; simp [hgt]
    refine ⟨H, heven, hvalid, fun _ h => h, hconn, ?_, hst'_eq ▸ hst,
      fun _ _ => rfl, fun _ => ⟨[], by simp, by simp⟩⟩
    rw [hst'_eq]; simp

/-- Executes one horizontal open-segment patching step on `H` along `y = v` for width `W = 2^j`
(`j ≤ lev2 h v`), allowing an arbitrary multiset `corners` of level-`lev2 h v` corner `hBridge`s
(added by Phase 1) that never enter any open segment `inOpenSeg (2^j') q'`. -/
theorem exec_hSegPatch {h r0 v j q : ℕ}
    (hv1 : 1 ≤ v) [DecidableEq GVert] (hv2 : v < 2 * 2 ^ h) (hj : j ≤ lev2 h v)
    {H : List (GVert × GVert)} {root : GVert}
    (heven : ∀ x, Even (degree H x))
    (hvalid : ∀ e ∈ H, IsValidGridEdge (2 ^ h) e)
    (hconn : ∀ e ∈ H, Relation.EqvGen (fun a b => (a, b) ∈ H) e.1 root)
    {st : List (ℕ × ℝ) × ℕ} {corners : List (ℕ × ℝ)}
    (hcorn : ∀ p ∈ corners, ∀ j' ≤ lev2 h v, ∀ q', inOpenSeg (2 ^ j') q' p = false)
    (hst : (st.1 ++ corners).Perm ((H.filter (isHBridgeOn v)).map hBridgeCoord)) :
    let W := 2 ^ j
    let st' := segPatchStep r0 W q st
    ∃ H' : List (GVert × GVert),
      (∀ x, Even (degree H' x)) ∧
      (∀ e ∈ H', IsValidGridEdge (2 ^ h) e) ∧
      (∀ x, Relation.EqvGen (fun a b => (a, b) ∈ H) x root →
        Relation.EqvGen (fun a b => (a, b) ∈ H') x root) ∧
      (∀ e ∈ H', Relation.EqvGen (fun a b => (a, b) ∈ H') e.1 root) ∧
      (H'.map gEdgeCost).sum ≤ (H.map gEdgeCost).sum + 4 * (W : ℝ) * ((st'.2 - st.2 : ℕ) : ℝ) ∧
      (st'.1 ++ corners).Perm ((H'.filter (isHBridgeOn v)).map hBridgeCoord) ∧
      (∀ v' ≠ v, H'.filter (isHBridgeOn v') = H.filter (isHBridgeOn v')) ∧
      (∀ u', ∃ extraC : List (ℕ × ℝ),
        (∀ p ∈ extraC, ∃ m : ℕ, p.2 = ((m * (2 * 2 ^ lev2 h u') : ℕ) : ℝ)) ∧
        ((H'.filter (isVBridgeOn u')).map vBridgeCoord).Perm
          (((H.filter (isVBridgeOn u')).map vBridgeCoord) ++ extraC)) := by
  intro W st'
  set pSeg : GVert × GVert → Bool := fun e => isHBridgeOn v e && inOpenSeg W q (hBridgeCoord e)
  set selE := H.filter pSeg
  set restE := H.filter fun e => !pSeg e
  have hperm_split : H.Perm (selE ++ restE) := (perm_filter_append_filter_not pSeg H).symm
  have hcorn_in : corners.filter (inOpenSeg W q) = [] := by
    rw [List.filter_eq_nil_iff]; intro p hp; simp [hcorn p hp j hj q, W]
  have hcorn_out : corners.filter (fun p => !(inOpenSeg W q p)) = corners :=
    List.filter_eq_self.mpr fun p hp => by simp [hcorn p hp j hj q, W]
  have hsel_coords : (selE.map hBridgeCoord).Perm (st.1.filter (inOpenSeg W q)) := by
    have h1 : selE =
        (H.filter (isHBridgeOn v)).filter (fun e => inOpenSeg W q (hBridgeCoord e)) := by
      dsimp only [selE, pSeg]; rw [List.filter_filter]
      exact List.filter_congr fun e _ => by cases isHBridgeOn v e <;> simp
    rw [h1]
    have hmap : (((H.filter (isHBridgeOn v)).filter fun e =>
        inOpenSeg W q (hBridgeCoord e)).map hBridgeCoord) =
        ((H.filter (isHBridgeOn v)).map hBridgeCoord).filter (inOpenSeg W q) := by
      clear h1 hst hperm_split
      induction H.filter (isHBridgeOn v) with
      | nil => simp
      | cons e es ih =>
        simp only [List.filter_cons, List.map_cons]
        cases inOpenSeg W q (hBridgeCoord e) <;> simp [ih]
    rw [hmap]
    have hp := (hst.filter (inOpenSeg W q)).symm
    rwa [List.filter_append, hcorn_in, List.append_nil] at hp
  have hlen_eq : selE.length = (st.1.filter (inOpenSeg W q)).length := by
    have := hsel_coords.length_eq; rwa [List.length_map] at this
  by_cases hgt : r0 < (st.1.filter (inOpenSeg W q)).length
  · obtain ⟨sel', hsel_perm, hsel'_map⟩ := perm_sort_by_coord hBridgeCoord selE
    set pts := sortPts (selE.map hBridgeCoord)
    have hpts_ne : pts ≠ [] := by
      intro h0
      have hlen := (sortPts_perm (selE.map hBridgeCoord)).length_eq
      rw [show sortPts (selE.map hBridgeCoord) = [] from h0] at hlen; simp at hlen; omega
    have hpts_b : ∀ p ∈ pts, p.1 < 2 * 2 ^ h ∧ (p.1 : ℝ) ≤ p.2 ∧ p.2 ≤ (p.1 : ℝ) + 1 := by
      intro p hp
      have hm := (sortPts_perm _).mem_iff.mp hp
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
      have heH : e ∈ H := (List.mem_filter.mp he).1
      have heH' : isHBridgeOn v e = true := by
        have h := (List.mem_filter.mp he).2
        simp only [pSeg, Bool.and_eq_true] at h; exact h.1
      exact hBridgeCoord_in_bounds (hvalid e heH) heH'
    have hpw : pts.Pairwise fun a b => a.1 ≤ b.1 ∧ a.2 ≤ b.2 :=
      sortPts_pairwise fun p hp => by
        have hb := hpts_b p ((sortPts_perm _).symm.mem_iff.mp hp); exact hb.2
    have hsel'_len : sel'.length = pts.length := by rw [← hsel'_map, List.length_map]
    have hsel'_hb : ∀ i (hi : i < pts.length),
        IsHBridgeAt (pts[i]'hi).1 v (pts[i]'hi).2 (sel'[i]'(hsel'_len.symm ▸ hi)) := by
      intro i hi
      have he_mem : sel'[i]'(hsel'_len.symm ▸ hi) ∈ selE :=
        hsel_perm.mem_iff.mpr (List.getElem_mem _)
      have heH' : isHBridgeOn v (sel'[i]'(hsel'_len.symm ▸ hi)) = true := by
        have h := (List.mem_filter.mp he_mem).2
        simp only [pSeg, Bool.and_eq_true] at h; exact h.1
      have hcoord : hBridgeCoord (sel'[i]'(hsel'_len.symm ▸ hi)) = pts[i]'hi := by
        have h' := congrArg (fun l => l[i]?) hsel'_map
        rw [List.getElem?_eq_getElem (by rw [List.length_map]; omega), List.getElem_map,
          List.getElem?_eq_getElem hi] at h'
        exact Option.some.inj h'
      rw [← hcoord]; exact isHBridgeAt_of_isHBridgeOn heH'
    obtain ⟨H', heven', hvalid', hconn1', hconn2', hcost', extra, rfl, hextra⟩ :=
      patch_hBridges hv1 hv2 heven hvalid hconn
        (hperm_split.trans (hsel_perm.append_right restE))
        hpts_ne hsel'_len hsel'_hb hpw hpts_b
    have hst'_eq : st' = (List.replicate
        (if (st.1.filter (inOpenSeg W q)).length % 2 = 1 then 1 else 2)
        ((sortPts (st.1.filter (inOpenSeg W q))).getLast (by
          intro h0; have hlen := (sortPts_perm (st.1.filter (inOpenSeg W q))).length_eq
          rw [h0] at hlen; simp at hlen; omega)) ++
        st.1.filter (fun p => !(inOpenSeg W q p)), st.2 + 1) := by
      dsimp only [st']; unfold segPatchStep; simp [hgt]
    have hsort_eq : pts = sortPts (st.1.filter (inOpenSeg W q)) := by
      have hp_both : pts.Perm (sortPts (st.1.filter (inOpenSeg W q))) :=
        (sortPts_perm _).trans (hsel_coords.trans (sortPts_perm _).symm)
      have hpw2 : (sortPts (st.1.filter (inOpenSeg W q))).Pairwise fun a b =>
          a.1 ≤ b.1 ∧ a.2 ≤ b.2 :=
        sortPts_pairwise fun p hp => by
          have := hst.mem_iff.mp (List.mem_append_left corners (List.mem_filter.mp hp).1)
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp this
          exact (hBridgeCoord_in_bounds (hvalid e (List.mem_filter.mp he).1)
            (List.mem_filter.mp he).2).2
      exact pairwise_coord_perm_eq hp_both hpw hpw2
    have hpMax_eq : pts.getLast hpts_ne =
        (sortPts (st.1.filter (inOpenSeg W q))).getLast (by
          intro h0; have hlen := (sortPts_perm (st.1.filter (inOpenSeg W q))).length_eq
          rw [h0] at hlen; simp at hlen; omega) := by
      congr 1
    have hpts_inSeg : ∀ p ∈ pts, ((q * W : ℕ) : ℝ) < p.2 ∧ p.2 < (((q + 1) * W : ℕ) : ℝ) := by
      intro p hp
      have hm := (sortPts_perm _).mem_iff.mp hp
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
      have hseg := (List.mem_filter.mp he).2
      simp only [pSeg, Bool.and_eq_true] at hseg
      classical
      simpa [inOpenSeg] using hseg.2
    have hdiff_le : (pts.getLast hpts_ne).2 - (pts.head hpts_ne).2 ≤ (W : ℝ) := by
      have h1 := hpts_inSeg _ (List.head_mem hpts_ne)
      have h2 := hpts_inSeg _ (List.getLast_mem hpts_ne)
      have hcast : (((q + 1) * W : ℕ) : ℝ) - ((q * W : ℕ) : ℝ) = (W : ℝ) := by push_cast; ring
      linarith
    have hmin_ge : q * W ≤ (pts.head hpts_ne).1 := by
      have h1 := hpts_inSeg _ (List.head_mem hpts_ne)
      have hb1 := hpts_b _ (List.head_mem hpts_ne)
      have : ((q * W : ℕ) : ℝ) < ((pts.head hpts_ne).1 : ℝ) + 1 := by linarith
      have : q * W < (pts.head hpts_ne).1 + 1 := by exact_mod_cast this
      omega
    have hmax_lt : (pts.getLast hpts_ne).1 < (q + 1) * W := by
      have h2 := hpts_inSeg _ (List.getLast_mem hpts_ne)
      have hb2 := hpts_b _ (List.getLast_mem hpts_ne)
      have : ((pts.getLast hpts_ne).1 : ℝ) < (((q + 1) * W : ℕ) : ℝ) := by linarith
      exact_mod_cast this
    set kBridge := if pts.length % 2 = 1 then 1 else 2
    have hk_eq : kBridge = if (st.1.filter (inOpenSeg W q)).length % 2 = 1 then 1 else 2 := by
      have : pts.length = (st.1.filter (inOpenSeg W q)).length := by
        rw [← hlen_eq, ← List.length_map (f := hBridgeCoord), (sortPts_perm _).length_eq]
      simp [kBridge, this]
    refine ⟨_, heven', hvalid', hconn1', hconn2', ?_, ?_, ?_, ?_⟩
    · have hsub1 : st'.2 - st.2 = 1 := by rw [hst'_eq]; simp
      rw [hsub1]; simp only [Nat.cast_one, mul_one]
      linarith
    · have hfilt_nb : (List.replicate kBridge (mkHBridge (pts.getLast hpts_ne).1 v
          (pts.getLast hpts_ne).2)).filter (isHBridgeOn v) =
          List.replicate kBridge (mkHBridge (pts.getLast hpts_ne).1 v (pts.getLast hpts_ne).2) := by
        refine List.filter_eq_self.mpr fun e he => ?_
        rw [(List.mem_replicate.mp he).2]
        classical
        exact decide_eq_true ⟨_, _, hv1, Or.inl rfl⟩
      have hfilt_ex : extra.filter (isHBridgeOn v) = [] := by
        rw [List.filter_eq_nil_iff]; intro e he
        classical
        simp only [isHBridgeOn, decide_eq_true_eq, not_exists]
        intro cx x hhb; exact (hextra e he).1 cx v x hhb
      have hfilt_rest : ((restE.filter (isHBridgeOn v)).map hBridgeCoord).Perm
          ((st.1.filter fun p => !(inOpenSeg W q p)) ++ corners) := by
        have h1 : restE.filter (isHBridgeOn v) =
            (H.filter (isHBridgeOn v)).filter fun e => !(inOpenSeg W q (hBridgeCoord e)) := by
          dsimp only [restE, pSeg]; rw [List.filter_filter, List.filter_filter]
          exact List.filter_congr fun e _ => by cases isHBridgeOn v e <;> simp
        rw [h1]
        have hmap : (((H.filter (isHBridgeOn v)).filter fun e =>
            !(inOpenSeg W q (hBridgeCoord e))).map hBridgeCoord) =
            ((H.filter (isHBridgeOn v)).map hBridgeCoord).filter fun p => !(inOpenSeg W q p) := by
          clear h1 hst hperm_split
          induction H.filter (isHBridgeOn v) with
          | nil => simp
          | cons e es ih =>
            simp only [List.filter_cons, List.map_cons]
            cases inOpenSeg W q (hBridgeCoord e) <;> simp [ih]
        rw [hmap]
        have hp := (hst.filter fun p => !(inOpenSeg W q p)).symm
        rwa [List.filter_append, hcorn_out] at hp
      rw [hst'_eq, List.filter_append, List.filter_append, hfilt_nb, hfilt_ex, List.append_nil,
        List.map_append]
      have hmap_nb : (List.replicate kBridge (mkHBridge (pts.getLast hpts_ne).1 v
          (pts.getLast hpts_ne).2)).map hBridgeCoord =
          List.replicate kBridge (pts.getLast hpts_ne) := by
        simp [hBridgeCoord, mkHBridge_eq]
      rw [hmap_nb, ← hk_eq, ← hpMax_eq, List.append_assoc]
      exact hfilt_rest.symm.append_left _
    · intro v' hv'
      have hnb0 : (List.replicate kBridge (mkHBridge (pts.getLast hpts_ne).1 v
          (pts.getLast hpts_ne).2)).filter (isHBridgeOn v') = [] := by
        rw [List.filter_eq_nil_iff]; intro e he
        rw [(List.mem_replicate.mp he).2]
        classical
        simp only [isHBridgeOn, decide_eq_true_eq, not_exists]
        intro cx x hhb; exact hv' (isHBridgeAt_unique hhb ⟨hv1, Or.inl rfl⟩).2.1
      have hex0 : extra.filter (isHBridgeOn v') = [] := by
        rw [List.filter_eq_nil_iff]; intro e he
        classical
        simp only [isHBridgeOn, decide_eq_true_eq, not_exists]
        intro cx x hhb; exact (hextra e he).1 cx v' x hhb
      have hrest_eq : restE.filter (isHBridgeOn v') = H.filter (isHBridgeOn v') := by
        dsimp only [restE, pSeg]; rw [List.filter_filter]
        refine List.filter_congr fun e _ => ?_
        cases h1 : isHBridgeOn v' e
        · simp
        · have hv_false : isHBridgeOn v e = false := by
            classical
            simp only [isHBridgeOn, decide_eq_false_iff_not, not_exists]
            intro cx x hhb
            exact hv' (isHBridgeAt_unique (isHBridgeAt_of_isHBridgeOn h1) hhb).2.1
          simp [hv_false]
      rw [List.filter_append, List.filter_append, hnb0, hex0, List.nil_append, List.nil_append,
        hrest_eq]
    · -- All newly added `vBridge`s on every `x = u'` sit at multiples of `2 * 2^(lev2 h u')`!
      intro u'
      refine ⟨(extra.filter (isVBridgeOn u')).map vBridgeCoord, ?_, ?_⟩
      · intro p hp
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
        have he_ex := (List.mem_filter.mp he).1
        have hvb := (List.mem_filter.mp he).2
        rcases (hextra e he_ex).2 with hcell | ⟨u'', cy', _, hu1', hu2', hvb'⟩
        · have := isVBridgeAt_of_isVBridgeOn hvb
          rcases this with ⟨hupos, heq | heq⟩ <;>
            (rw [heq] at hcell; simp [mkVBridge_eq, Prod.swap] at hcell; omega)
        · have huniq := isVBridgeAt_unique (isVBridgeAt_of_isVBridgeOn hvb) hvb'
          have hu_eq : u' = u'' := huniq.1
          have hy_eq : (vBridgeCoord e).2 = (v : ℝ) := huniq.2.2
          subst hu_eq
          have hu_lo : q * W < u' := by omega
          have hu_hi : u' < (q + 1) * W := by omega
          have hndvd : ¬ 2 ^ j ∣ u' := by
            rintro ⟨m, hm⟩
            dsimp only [W] at hu_lo hu_hi
            have : q < m := by nlinarith
            have : m < q + 1 := by nlinarith
            omega
          have hlev_lt : lev2 h u' < j := lev2_lt_of_not_dvd (le_trans hj (lev2_le h v)) hndvd
          have hdvd_v : 2 * 2 ^ lev2 h u' ∣ v := by
            have : 2 * 2 ^ lev2 h u' = 2 ^ (lev2 h u' + 1) := by rw [pow_succ]; ring
            rw [this]
            exact dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (pow_lev2_dvd h v)
          obtain ⟨m, hm⟩ := hdvd_v
          refine ⟨m, ?_⟩
          rw [hy_eq, hm, Nat.mul_comm]
      · have hnb0 : (List.replicate kBridge (mkHBridge (pts.getLast hpts_ne).1 v
            (pts.getLast hpts_ne).2)).filter (isVBridgeOn u') = [] := by
          rw [List.filter_eq_nil_iff]; intro e he
          rw [(List.mem_replicate.mp he).2]
          classical
          simp only [isVBridgeOn, decide_eq_true_eq, not_exists]
          intro cy y ⟨_, hvb⟩
          rcases hvb with h | h <;> simp [mkVBridge_eq, mkHBridge_eq, Prod.swap] at h
        have hsel0 : selE.filter (isVBridgeOn u') = [] := by
          rw [List.filter_eq_nil_iff]; intro e he
          have heH' : isHBridgeOn v e = true := by
            have h := (List.mem_filter.mp he).2
            simp only [pSeg, Bool.and_eq_true] at h; exact h.1
          classical
          simp only [isVBridgeOn, decide_eq_true_eq, not_exists]
          intro cy y hv1
          have hh1 := isHBridgeAt_of_isHBridgeOn heH'
          rcases hv1 with ⟨_, heq | heq⟩ <;> rcases hh1 with ⟨_, h | h⟩ <;>
            (rw [heq] at h; simp [mkVBridge_eq, mkHBridge_eq, Prod.swap] at h)
        rw [List.filter_append, List.filter_append, hnb0, List.nil_append, List.map_append]
        have hp := hperm_split.filter (isVBridgeOn u')
        rw [List.filter_append, hsel0, List.nil_append] at hp
        exact List.perm_append_comm.trans ((hp.symm.map vBridgeCoord).append_right _)
  · have hst'_eq : st' = st := by dsimp only [st']; unfold segPatchStep; simp [hgt]
    refine ⟨H, heven, hvalid, fun _ h => h, hconn, ?_, hst'_eq ▸ hst,
      fun _ _ => rfl, fun _ => ⟨[], by simp, by simp⟩⟩
    rw [hst'_eq]; simp

end Papers.arxiv_2209_05520
