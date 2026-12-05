module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dominique Désérable, "Arrowhead and Diamond Diameters", arXiv:2205.00489 (v1),
https://arxiv.org/abs/2205.00489. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2205_00489.AntipodalCycles

import Mathlib.Tactic.LinearCombination

/-!
# Oriented Diameter and Antipodals of $\overrightarrow{\mathcal{AT}}_n$

This module formalizes Section 4.1 (,
Lemma 4.1 and Proposition 4.1) of Dominique Désérable, *Arrowhead and Diamond Diameters*
(`arXiv:2205.00489v1`, `ADD_arXiv.tex`), establishing:

- Strong connectivity of $\overrightarrow{\mathcal{AT}}_n$ for all $n \in \mathbb{N}$
  (`isStronglyConnected_arrowheadDigraph`).
- Exact directed distance formula from $(0, 0)$ (`dist_arrowheadDigraph_eq_formula`,
  `dist_arrowheadDigraph_of_le`).
- Oriented diameter recurrence $\vec{D}_0 = 0$ and $\vec{D}_n = 2 \vec{D}_{n-1} + 1$ for $n > 0$
  (`diam_arrowheadDigraph_zero`, `diam_arrowheadDigraph_succ`), and closed forms
  $\vec{D}_n = 2^n - 1 = \sqrt{N} - 1$ where $N = |G_n| = 4^n$ (`diam_arrowheadDigraph`,
  `diam_arrowheadDigraph_real`).
- Exact antipodal characterization `arrowheadAntipodals n = omegaSet n ∪ omegaBarSet n` for
  $n \ge 1$ (`arrowheadAntipodals_eq`), inclusion `omegaSet n ⊆ arrowheadAntipodals n`
  (`omegaSet_subset_arrowheadAntipodals`), and exact counts $\mathcal{N}_{\vec{A},0} = 1$,
  $\mathcal{N}_{\vec{A},1} = 3$, and $\mathcal{N}_{\vec{A},n} = 6$ for $n > 1$
  (`ncard_arrowheadAntipodals_zero`, `ncard_arrowheadAntipodals_one`,
  `ncard_arrowheadAntipodals_of_gt_one`).
-/

@[expose] public section

namespace Papers.arxiv_2205_00489

/-! ### Helper: building directed walks in $\overrightarrow{\mathcal{AT}}_n$ -/

private lemma exists_arrowWalk_arrowhead_step {n : ℕ} (u s : Vertex n)
    (hs : s ∈ arrowheadGenPos n) (k : ℕ) :
    ∃ p : TauCeti.ArrowWalk (arrowheadDigraph n).AdjHom u (u + k • s), p.length = k := by
  induction k with
  | zero =>
    have h0 : u + (0 : ℕ) • s = u := by simp
    rw [h0]
    exact ⟨TauCeti.ArrowWalk.nil u, rfl⟩
  | succ k ih =>
    obtain ⟨p, hp⟩ := ih
    have hadj : (arrowheadDigraph n).Adj (u + k • s) (u + (k + 1) • s) := by
      rw [arrowheadDigraph_adj, succ_nsmul]
      simpa [add_sub_cancel_left] using hs
    exact ⟨TauCeti.ArrowWalk.cons p ⟨hadj⟩, by change p.length + 1 = k + 1; omega⟩

/-- Helper: concatenate three directed walks along generator steps reaching endpoint `v`. -/
private lemma exists_arrowWalk_arrowhead_three_steps {n : ℕ}
    {g1 g2 g3 v : Vertex n}
    (h1 : g1 ∈ arrowheadGenPos n) (h2 : g2 ∈ arrowheadGenPos n) (h3 : g3 ∈ arrowheadGenPos n)
    (a b c : ℕ) (hend : a • g1 + b • g2 + c • g3 = v) :
    ∃ p : TauCeti.ArrowWalk (arrowheadDigraph n).AdjHom 0 v, p.length = a + b + c := by
  subst hend
  obtain ⟨p1, hp1⟩ := exists_arrowWalk_arrowhead_step (0 : Vertex n) g1 h1 a
  obtain ⟨p2, hp2⟩ := exists_arrowWalk_arrowhead_step (0 + a • g1) g2 h2 b
  obtain ⟨p3, hp3⟩ := exists_arrowWalk_arrowhead_step (0 + a • g1 + b • g2) g3 h3 c
  let p12 := TauCeti.ArrowWalk.comp p1 p2
  let p123 := TauCeti.ArrowWalk.comp p12 p3
  have h12 : p12.length = p1.length + p2.length :=
    @Quiver.Path.length_comp (Vertex n) ⟨(arrowheadDigraph n).AdjHom⟩ _ _ p1 _ p2
  have h123 : p123.length = p12.length + p3.length :=
    @Quiver.Path.length_comp (Vertex n) ⟨(arrowheadDigraph n).AdjHom⟩ _ _ p12 _ p3
  have h0 : (0 : Vertex n) + a • g1 + b • g2 + c • g3 = a • g1 + b • g2 + c • g3 := by simp
  rw [← h0]
  exact ⟨p123, by omega⟩

/-! ### Directed arrowhead digraph $\overrightarrow{\mathcal{AT}}_n$ -/

/-- Closed-form directed distance formula from $(0, 0)$ in $\overrightarrow{\mathcal{AT}}_n$
for $(x, y)$ with $x.\mathrm{val} \le y.\mathrm{val}$:
$\min(x + y,\; \text{if } x = 0 \text{ then } x + y \text{ else } 2^n + y - 2x,\;
\text{if } y = 0 \text{ then } x + y \text{ else } 2 \cdot 2^n + x - 2y)$,
symmetrized by coordinate swap. -/
def arrowheadDistFormula {n : ℕ} (v : Vertex n) : ℕ :=
  let x := min v.1.val v.2.val
  let y := max v.1.val v.2.val
  let N := 2 ^ n
  let v1 := x + y
  let v2 := if x = 0 then x + y else N + y - 2 * x
  let v3 := if y = 0 then x + y else 2 * N + x - 2 * y
  min v1 (min v2 v3)

lemma arrowheadDistFormula_def {n : ℕ} (v : Vertex n) :
    arrowheadDistFormula v =
      let x := min v.1.val v.2.val
      let y := max v.1.val v.2.val
      min (x + y)
        (min (if x = 0 then x + y else 2 ^ n + y - 2 * x)
             (if y = 0 then x + y else 2 * 2 ^ n + x - 2 * y)) := rfl

lemma arrowheadDistFormula_of_le {n : ℕ} {v : Vertex n} (hxy : v.1.val ≤ v.2.val) :
    arrowheadDistFormula v =
      min (v.1.val + v.2.val)
        (min (if v.1.val = 0 then v.1.val + v.2.val else 2 ^ n + v.2.val - 2 * v.1.val)
             (if v.2.val = 0 then v.1.val + v.2.val else 2 * 2 ^ n + v.1.val - 2 * v.2.val)) := by
  simp [arrowheadDistFormula_def, min_eq_left hxy, max_eq_right hxy]

lemma arrowheadDistFormula_swap {n : ℕ} (v : Vertex n) :
    arrowheadDistFormula v.swap = arrowheadDistFormula v := by
  simp [arrowheadDistFormula_def, min_comm, max_comm]

/-- For every triple of nonnegative step counts $(a, b, c)$ with
$a (1, 0) + b (0, 1) + c (-1, -1) = v$ in $G_n$, we have `arrowheadDistFormula v ≤ a + b + c`. -/
private lemma arrowheadDistFormula_le_of_step_counts {n : ℕ} {v : Vertex n}
    (hxy : v.1.val ≤ v.2.val) {a b c : ℕ}
    (ha : ((a : ZMod (2 ^ n)) - (c : ZMod (2 ^ n))) = v.1)
    (hb : ((b : ZMod (2 ^ n)) - (c : ZMod (2 ^ n))) = v.2) :
    arrowheadDistFormula v ≤ a + b + c := by
  rw [arrowheadDistFormula_of_le hxy]
  set x := v.1.val
  set y := v.2.val
  set N := 2 ^ n
  have hxN : x < N := v.1.val_lt
  have hyN : y < N := v.2.val_lt
  have hNpos : 0 < N := Nat.two_pow_pos n
  set r := c % N
  have hr_le : r ≤ c := Nat.mod_le c N
  have hrN : r < N := Nat.mod_lt c hNpos
  have ha_ge : (x + r) % N ≤ a := by
    have hmod : ((a : ℕ) : ZMod N) = ((x + r : ℕ) : ZMod N) := by
      have hcr : (c : ZMod N) = (r : ZMod N) := by
        rw [ZMod.natCast_eq_natCast_iff]
        exact (Nat.mod_modEq c N).symm
      calc (a : ZMod N) = v.1 + (c : ZMod N) := eq_add_of_sub_eq ha
        _ = (x : ZMod N) + (r : ZMod N) := by simp [x, hcr]
        _ = ((x + r : ℕ) : ZMod N) := by push_cast; rfl
    rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq] at hmod
    calc (x + r) % N = a % N := hmod.symm
      _ ≤ a := Nat.mod_le a N
  have hb_ge : (y + r) % N ≤ b := by
    have hmod : ((b : ℕ) : ZMod N) = ((y + r : ℕ) : ZMod N) := by
      have hcr : (c : ZMod N) = (r : ZMod N) := by
        rw [ZMod.natCast_eq_natCast_iff]
        exact (Nat.mod_modEq c N).symm
      calc (b : ZMod N) = v.2 + (c : ZMod N) := eq_add_of_sub_eq hb
        _ = (y : ZMod N) + (r : ZMod N) := by simp [y, hcr]
        _ = ((y + r : ℕ) : ZMod N) := by push_cast; rfl
    rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq] at hmod
    calc (y + r) % N = b % N := hmod.symm
      _ ≤ b := Nat.mod_le b N
  by_cases hyr : y + r < N
  · have hxr : x + r < N := by omega
    rw [Nat.mod_eq_of_lt hxr] at ha_ge
    rw [Nat.mod_eq_of_lt hyr] at hb_ge
    have h1 : x + y ≤ a + b + c := by omega
    exact le_trans (min_le_left _ _) h1
  · by_cases hxr : x + r < N
    · have hy_pos : y ≠ 0 := by omega
      have hyr_mod : (y + r) % N = y + r - N := by
        have hlt : y + r - N < N := by omega
        calc (y + r) % N = ((y + r - N) + N) % N := by congr 1; omega
          _ = (y + r - N) % N := Nat.add_mod_right _ _
          _ = y + r - N := Nat.mod_eq_of_lt hlt
      rw [Nat.mod_eq_of_lt hxr] at ha_ge
      rw [hyr_mod] at hb_ge
      have h3 : 2 * N + x - 2 * y ≤ a + b + c := by omega
      refine le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) ?_
      simpa [hy_pos] using h3
    · have hx_pos : x ≠ 0 := by omega
      have hxr_mod : (x + r) % N = x + r - N := by
        have hlt : x + r - N < N := by omega
        calc (x + r) % N = ((x + r - N) + N) % N := by congr 1; omega
          _ = (x + r - N) % N := Nat.add_mod_right _ _
          _ = x + r - N := Nat.mod_eq_of_lt hlt
      have hyr_mod : (y + r) % N = y + r - N := by
        have hlt : y + r - N < N := by omega
        calc (y + r) % N = ((y + r - N) + N) % N := by congr 1; omega
          _ = (y + r - N) % N := Nat.add_mod_right _ _
          _ = y + r - N := Nat.mod_eq_of_lt hlt
      rw [hxr_mod] at ha_ge
      rw [hyr_mod] at hb_ge
      have h2 : N + y - 2 * x ≤ a + b + c := by omega
      refine le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) ?_
      simpa [hx_pos] using h2

/-- Every directed walk in $\overrightarrow{\mathcal{AT}}_n$ decomposes into nonnegative step
counts $(a, b, c)$ of $(1, 0)$, $(0, 1)$, $(-1, -1)$ with $a + b + c = p.\mathrm{length}$. -/
private lemma exists_step_counts_of_arrowWalk_arrowhead {n : ℕ} :
    ∀ {u v : Vertex n} (p : TauCeti.ArrowWalk (arrowheadDigraph n).AdjHom u v),
      ∃ a b c : ℕ,
        ((a : ZMod (2 ^ n)) - (c : ZMod (2 ^ n))) = v.1 - u.1 ∧
        ((b : ZMod (2 ^ n)) - (c : ZMod (2 ^ n))) = v.2 - u.2 ∧
        a + b + c = p.length
  | _, _, @Quiver.Path.nil _ .(_) _ => ⟨0, 0, 0, by simp, by simp, rfl⟩
  | u, v, @Quiver.Path.cons _ .(_) _ w _ q e => by
    obtain ⟨a, b, c, ha, hb, hlen⟩ := exists_step_counts_of_arrowWalk_arrowhead q
    have hstep : v - w ∈ arrowheadGenPos n := (arrowheadDigraph_adj w v).mp e.down
    simp only [mem_arrowheadGenPos, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub] at hstep
    have hqlen : TauCeti.ArrowWalk.length (TauCeti.ArrowWalk.cons q e) =
        TauCeti.ArrowWalk.length q + 1 := rfl
    rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨a, b, c + 1, ?_, ?_, by rw [hqlen]; omega⟩
      · push_cast; linear_combination ha - h1
      · push_cast; linear_combination hb - h2
    · refine ⟨a + 1, b, c, ?_, ?_, by rw [hqlen]; omega⟩
      · push_cast; linear_combination ha - h1
      · linear_combination hb - h2
    · refine ⟨a, b + 1, c, ?_, ?_, by rw [hqlen]; omega⟩
      · linear_combination ha - h1
      · push_cast; linear_combination hb - h2

/-- Upper bound: for $(x, y) \in G_n$ with $x.\mathrm{val} \le y.\mathrm{val}$, there exists a
directed walk in $\overrightarrow{\mathcal{AT}}_n$ from $0$ to $v$ of length
`arrowheadDistFormula v`. -/
private lemma exists_arrowWalk_arrowhead_of_le {n : ℕ} (v : Vertex n) (hxy : v.1.val ≤ v.2.val) :
    ∃ p : TauCeti.ArrowWalk (arrowheadDigraph n).AdjHom 0 v,
      p.length ≤ arrowheadDistFormula v := by
  rw [arrowheadDistFormula_of_le hxy]
  set x := v.1.val
  set y := v.2.val
  have hxN : x < 2 ^ n := v.1.val_lt
  have hyN : y < 2 ^ n := v.2.val_lt
  have hN0 : ((2 ^ n : ℕ) : ZMod (2 ^ n)) = 0 := ZMod.natCast_self (2 ^ n)
  have hv_eq : v = ((x : ZMod (2 ^ n)), (y : ZMod (2 ^ n))) := by ext <;> simp [x, y]
  have hs1 : ((-1 : ZMod (2 ^ n)), (-1 : ZMod (2 ^ n))) ∈ arrowheadGenPos n := by
    rw [mem_arrowheadGenPos]; exact Or.inl rfl
  have hs2 : ((1 : ZMod (2 ^ n)), (0 : ZMod (2 ^ n))) ∈ arrowheadGenPos n := by
    rw [mem_arrowheadGenPos]; exact Or.inr (Or.inl rfl)
  have hs3 : ((0 : ZMod (2 ^ n)), (1 : ZMod (2 ^ n))) ∈ arrowheadGenPos n := by
    rw [mem_arrowheadGenPos]; exact Or.inr (Or.inr rfl)
  -- Candidate 1: a = x, b = y, c = 0 -> length x + y
  have hp1 : ∃ p : TauCeti.ArrowWalk (arrowheadDigraph n).AdjHom 0 v, p.length ≤ x + y := by
    have hend : x • ((1 : ZMod (2 ^ n)), (0 : ZMod (2 ^ n))) +
        y • ((0 : ZMod (2 ^ n)), (1 : ZMod (2 ^ n))) +
        0 • ((-1 : ZMod (2 ^ n)), (-1 : ZMod (2 ^ n))) = v := by
      rw [hv_eq]; ext <;> simp
    obtain ⟨p, hp⟩ := exists_arrowWalk_arrowhead_three_steps hs2 hs3 hs1 x y 0 hend
    exact ⟨p, by omega⟩
  -- Candidate 2 (if x > 0): a = 0, b = y - x, c = 2^n - x -> length 2^n + y - 2x
  have hp2 : ∃ p : TauCeti.ArrowWalk (arrowheadDigraph n).AdjHom 0 v,
      p.length ≤ (if x = 0 then x + y else 2 ^ n + y - 2 * x) := by
    by_cases hx0 : x = 0
    · simpa [hx0] using hp1
    · simp only [hx0, ↓reduceIte]
      have hend : 0 • ((1 : ZMod (2 ^ n)), (0 : ZMod (2 ^ n))) +
          (y - x) • ((0 : ZMod (2 ^ n)), (1 : ZMod (2 ^ n))) +
          (2 ^ n - x) • ((-1 : ZMod (2 ^ n)), (-1 : ZMod (2 ^ n))) = v := by
        rw [hv_eq]
        have hNx : ((2 ^ n - x : ℕ) : ZMod (2 ^ n)) + (x : ZMod (2 ^ n)) = 0 := by
          rw [← Nat.cast_add, Nat.sub_add_cancel hxN.le, hN0]
        have hyx : ((y - x : ℕ) : ZMod (2 ^ n)) + (x : ZMod (2 ^ n)) = (y : ZMod (2 ^ n)) := by
          rw [← Nat.cast_add, Nat.sub_add_cancel hxy]
        ext
        · have hsmul : (0 • ((1 : ZMod (2 ^ n)), (0 : ZMod (2 ^ n))) +
              (y - x) • ((0 : ZMod (2 ^ n)), (1 : ZMod (2 ^ n))) +
              (2 ^ n - x) • ((-1 : ZMod (2 ^ n)), (-1 : ZMod (2 ^ n)))).1 =
              -((2 ^ n - x : ℕ) : ZMod (2 ^ n)) := by simp
          rw [hsmul]
          linear_combination -hNx
        · have hsmul : (0 • ((1 : ZMod (2 ^ n)), (0 : ZMod (2 ^ n))) +
              (y - x) • ((0 : ZMod (2 ^ n)), (1 : ZMod (2 ^ n))) +
              (2 ^ n - x) • ((-1 : ZMod (2 ^ n)), (-1 : ZMod (2 ^ n)))).2 =
              ((y - x : ℕ) : ZMod (2 ^ n)) - ((2 ^ n - x : ℕ) : ZMod (2 ^ n)) := by
            simp [sub_eq_add_neg]
          rw [hsmul]
          linear_combination hyx - hNx
      obtain ⟨p, hp⟩ :=
        exists_arrowWalk_arrowhead_three_steps hs2 hs3 hs1 0 (y - x) (2 ^ n - x) hend
      exact ⟨p, by omega⟩
  -- Candidate 3 (if y > 0): a = 2^n + x - y, b = 0, c = 2^n - y -> length 2*2^n + x - 2y
  have hp3 : ∃ p : TauCeti.ArrowWalk (arrowheadDigraph n).AdjHom 0 v,
      p.length ≤ (if y = 0 then x + y else 2 * 2 ^ n + x - 2 * y) := by
    by_cases hy0 : y = 0
    · simpa [hy0] using hp1
    · simp only [hy0, ↓reduceIte]
      have hend : (2 ^ n + x - y) • ((1 : ZMod (2 ^ n)), (0 : ZMod (2 ^ n))) +
          0 • ((0 : ZMod (2 ^ n)), (1 : ZMod (2 ^ n))) +
          (2 ^ n - y) • ((-1 : ZMod (2 ^ n)), (-1 : ZMod (2 ^ n))) = v := by
        rw [hv_eq]
        have hNy : ((2 ^ n - y : ℕ) : ZMod (2 ^ n)) + (y : ZMod (2 ^ n)) = 0 := by
          rw [← Nat.cast_add, Nat.sub_add_cancel hyN.le, hN0]
        have hNxy : ((2 ^ n + x - y : ℕ) : ZMod (2 ^ n)) + (y : ZMod (2 ^ n)) =
            (x : ZMod (2 ^ n)) := by
          have : 2 ^ n + x - y + y = 2 ^ n + x := by omega
          rw [← Nat.cast_add, this, Nat.cast_add, hN0, zero_add]
        ext
        · have hsmul : ((2 ^ n + x - y) • ((1 : ZMod (2 ^ n)), (0 : ZMod (2 ^ n))) +
              0 • ((0 : ZMod (2 ^ n)), (1 : ZMod (2 ^ n))) +
              (2 ^ n - y) • ((-1 : ZMod (2 ^ n)), (-1 : ZMod (2 ^ n)))).1 =
              ((2 ^ n + x - y : ℕ) : ZMod (2 ^ n)) - ((2 ^ n - y : ℕ) : ZMod (2 ^ n)) := by
            simp [sub_eq_add_neg]
          rw [hsmul]
          linear_combination hNxy - hNy
        · have hsmul : ((2 ^ n + x - y) • ((1 : ZMod (2 ^ n)), (0 : ZMod (2 ^ n))) +
              0 • ((0 : ZMod (2 ^ n)), (1 : ZMod (2 ^ n))) +
              (2 ^ n - y) • ((-1 : ZMod (2 ^ n)), (-1 : ZMod (2 ^ n)))).2 =
              -((2 ^ n - y : ℕ) : ZMod (2 ^ n)) := by simp
          rw [hsmul]
          linear_combination -hNy
      obtain ⟨p, hp⟩ :=
        exists_arrowWalk_arrowhead_three_steps hs2 hs3 hs1 (2 ^ n + x - y) 0 (2 ^ n - y) hend
      exact ⟨p, by omega⟩
  set c2 := if x = 0 then x + y else 2 ^ n + y - 2 * x
  set c3 := if y = 0 then x + y else 2 * 2 ^ n + x - 2 * y
  rcases le_total (x + y) (min c2 c3) with h1 | h1
  · rw [min_eq_left h1]; exact hp1
  · rw [min_eq_right h1]
    rcases le_total c2 c3 with h2 | h2
    · rw [min_eq_left h2]; exact hp2
    · rw [min_eq_right h2]; exact hp3

/-- $\overrightarrow{\mathcal{AT}}_n$ is strongly connected for every $n \in \mathbb{N}$. -/
theorem isStronglyConnected_arrowheadDigraph (n : ℕ) :
    (arrowheadDigraph n).IsStronglyConnected := by
  intro u v
  have hed0 : ∀ w : Vertex n, (arrowheadDigraph n).edist 0 w ≠ ⊤ := by
    intro w
    by_cases hxy : w.1.val ≤ w.2.val
    · obtain ⟨p, _⟩ := exists_arrowWalk_arrowhead_of_le w hxy
      exact ne_top_of_le_ne_top (ENat.natCast_ne_top p.length) (Digraph.edist_le_length p)
    · have hxy' : w.swap.1.val ≤ w.swap.2.val := by simp; omega
      obtain ⟨p, _⟩ := exists_arrowWalk_arrowhead_of_le w.swap hxy'
      have hswap : (arrowheadDigraph n).edist 0 w = (arrowheadDigraph n).edist 0 w.swap := by
        have h := (arrowheadDigraphSwapIso n).edist_eq 0 w
        simpa using h.symm
      rw [hswap]
      exact ne_top_of_le_ne_top (ENat.natCast_ne_top p.length) (Digraph.edist_le_length p)
  have htrans : (arrowheadDigraph n).edist u v = (arrowheadDigraph n).edist 0 (v - u) :=
    edist_arrowheadDigraph_eq_zero u v
  exact Digraph.edist_ne_top_iff_reflTransGen.mp (htrans ▸ hed0 (v - u))

/-- Exact directed distance formula from $(0, 0)$ in $\overrightarrow{\mathcal{AT}}_n$. -/
theorem dist_arrowheadDigraph_eq_formula {n : ℕ} (v : Vertex n) :
    (arrowheadDigraph n).dist 0 v = arrowheadDistFormula v := by
  have hsc := isStronglyConnected_arrowheadDigraph n
  have hle : ∀ w : Vertex n, w.1.val ≤ w.2.val →
      (arrowheadDigraph n).dist 0 w = arrowheadDistFormula w := by
    intro w hxy
    apply le_antisymm
    · obtain ⟨p, hp⟩ := exists_arrowWalk_arrowhead_of_le w hxy
      exact (hsc.dist_le_length p).trans hp
    · obtain ⟨p, _, hp⟩ := hsc.exists_isPath_length_eq_dist 0 w
      obtain ⟨a, b, c, ha, hb, hlen⟩ := exists_step_counts_of_arrowWalk_arrowhead p
      simp only [Prod.fst_zero, sub_zero, Prod.snd_zero] at ha hb
      rw [← hp, ← hlen]
      exact arrowheadDistFormula_le_of_step_counts hxy ha hb
  by_cases hxy : v.1.val ≤ v.2.val
  · exact hle v hxy
  · rw [← dist_arrowheadDigraph_swap v, ← arrowheadDistFormula_swap v]
    exact hle v.swap (by simp; omega)

/-- Explicit directed distance formula in $\overrightarrow{\mathcal{AT}}_n$ for
$x.\mathrm{val} \le y.\mathrm{val}$. -/
theorem dist_arrowheadDigraph_of_le {n : ℕ} {v : Vertex n} (hxy : v.1.val ≤ v.2.val) :
    (arrowheadDigraph n).dist 0 v =
      min (v.1.val + v.2.val)
        (min (if v.1.val = 0 then v.1.val + v.2.val else 2 ^ n + v.2.val - 2 * v.1.val)
             (if v.2.val = 0 then v.1.val + v.2.val else 2 * 2 ^ n + v.1.val - 2 * v.2.val)) := by
  rw [dist_arrowheadDigraph_eq_formula, arrowheadDistFormula_of_le hxy]

/-- Every vertex in $\overrightarrow{\mathcal{AT}}_n$ has directed distance at most $2^n - 1$
from the origin. -/
private lemma dist_arrowheadDigraph_le (n : ℕ) (v : Vertex n) :
    (arrowheadDigraph n).dist 0 v ≤ 2 ^ n - 1 := by
  have hbound : ∀ w : Vertex n, w.1.val ≤ w.2.val →
      (arrowheadDigraph n).dist 0 w ≤ 2 ^ n - 1 := by
    intro w hxy
    rw [dist_arrowheadDigraph_of_le hxy]
    set x := w.1.val
    set y := w.2.val
    set N := 2 ^ n
    have hxN : x < N := w.1.val_lt
    have hyN : y < N := w.2.val_lt
    have hNpos : 1 ≤ N := Nat.one_le_two_pow
    by_cases hx0 : x = 0
    · simp only [hx0, ↓reduceIte, zero_add]
      exact le_trans (min_le_left _ _) (by omega)
    · have hy0 : y ≠ 0 := by omega
      simp only [hx0, hy0, ↓reduceIte]
      set m := min (x + y) (min (N + y - 2 * x) (2 * N + x - 2 * y))
      have hm1 : m ≤ x + y := min_le_left _ _
      have hm2 : m ≤ N + y - 2 * x := le_trans (min_le_right _ _) (min_le_left _ _)
      have hm3 : m ≤ 2 * N + x - 2 * y := le_trans (min_le_right _ _) (min_le_right _ _)
      by_contra hlt
      push Not at hlt
      have hmN : N ≤ m := by omega
      have h1 : N ≤ x + y := le_trans hmN hm1
      have h2 : N ≤ N + y - 2 * x := le_trans hmN hm2
      have h3 : N ≤ 2 * N + x - 2 * y := le_trans hmN hm3
      have h3x : 3 * x = N := by omega
      have hdvd : 3 ∣ 2 ^ n := ⟨x, h3x.symm⟩
      have hcop : Nat.Coprime 3 2 := by decide
      have h1dvd : 3 ∣ 1 := (hcop.pow_right n).dvd_of_dvd_mul_right (by simpa using hdvd)
      omega
  by_cases hxy : v.1.val ≤ v.2.val
  · exact hbound v hxy
  · rw [← dist_arrowheadDigraph_swap v]
    exact hbound v.swap (by simp; omega)

/-- The oriented diameter of $\overrightarrow{\mathcal{AT}}_n$ equals $2^n - 1$ for every
$n \in \mathbb{N}$ (Lemma 4.1, Proposition 4.1). -/
theorem diam_arrowheadDigraph (n : ℕ) : (arrowheadDigraph n).diam = 2 ^ n - 1 := by
  have hsc := isStronglyConnected_arrowheadDigraph n
  apply le_antisymm
  · rw [hsc.diam_le_iff]
    intro u v
    rw [dist_arrowheadDigraph_eq_zero]
    exact dist_arrowheadDigraph_le n (v - u)
  · cases n with
    | zero => simp
    | succ k =>
      have hrel := torusDiamSeq_add_pred (n := k + 1) (Nat.succ_pos k)
      simp only [Nat.add_sub_cancel] at hrel
      set d := torusDiamSeq k
      set D := torusDiamSeq (k + 1)
      set N := 2 ^ (k + 1)
      have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have h2N : 2 ≤ N := by
        have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (Nat.succ_pos k)
        simpa [N] using this
      have hle : d ≤ D := by
        rcases Nat.even_or_odd (k + 1) with he | ho
        · rw [show D = torusDiamSeq (k + 1) from rfl, torusDiamSeq_succ_even he]; omega
        · rw [show D = torusDiamSeq (k + 1) from rfl, torusDiamSeq_succ_odd ho]; omega
      have hdN : d < N := by omega
      have hDN : D < N := by omega
      let w : Vertex (k + 1) := ((d : ZMod N), (D : ZMod N))
      have hw1 : w.1.val = d := ZMod.val_natCast_of_lt hdN
      have hw2 : w.2.val = D := ZMod.val_natCast_of_lt hDN
      have hdist : (arrowheadDigraph (k + 1)).dist 0 w = N - 1 := by
        rw [dist_arrowheadDigraph_of_le (by rw [hw1, hw2]; exact hle), hw1, hw2]
        by_cases hd0 : d = 0
        · have hD_eq : D = N - 1 := by omega
          have hDpos : D ≠ 0 := by omega
          have hN2 : N = 2 := by
            rcases Nat.even_or_odd (k + 1) with he | ho
            · have h3 := three_mul_torusDiamSeq_even he; omega
            · have h3 := three_mul_torusDiamSeq_odd ho; omega
          simp only [hd0, hDpos, ↓reduceIte, zero_add]
          omega
        · have hDpos : D ≠ 0 := by omega
          simp only [hd0, hDpos, ↓reduceIte]
          rcases Nat.even_or_odd (k + 1) with he | ho
          · have h3 := three_mul_torusDiamSeq_even he; omega
          · have h3 := three_mul_torusDiamSeq_odd ho; omega
      rw [← hdist]
      exact hsc.dist_le_diam 0 w

/-- Base case of the oriented diameter of $\overrightarrow{\mathcal{AT}}_n$: $\vec{D}_0 = 0$. -/
@[simp] theorem diam_arrowheadDigraph_zero : (arrowheadDigraph 0).diam = 0 := by
  simp [diam_arrowheadDigraph]

/-- Recurrence for the oriented diameter of $\overrightarrow{\mathcal{AT}}_n$:
$\vec{D}_n = 2 \vec{D}_{n-1} + 1$ for $n > 0$. -/
theorem diam_arrowheadDigraph_succ {n : ℕ} (hn : 0 < n) :
    (arrowheadDigraph n).diam = 2 * (arrowheadDigraph (n - 1)).diam + 1 := by
  rw [diam_arrowheadDigraph, diam_arrowheadDigraph]
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ, mul_comm]
  have hpos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
  omega

/-- Closed-form expression for the oriented diameter of $\overrightarrow{\mathcal{AT}}_n$:
$\vec{D}_n = \sqrt{N} - 1$ where $N = |G_n| = 4^n$. -/
theorem diam_arrowheadDigraph_real (n : ℕ) :
    ((arrowheadDigraph n).diam : ℝ) = Real.sqrt (Fintype.card (Vertex n)) - 1 := by
  rw [diam_arrowheadDigraph, sqrt_card_vertex, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_one]

private lemma arith_arrowhead_min_odd {N D d x y : ℕ}
    (hN8 : 8 ≤ N) (hxy : x ≤ y) (hyN : y < N)
    (hrel : d + D = N - 1) (h3 : 3 * D = 2 * N - 1) :
    min (x + y) (min (if x = 0 then x + y else N + y - 2 * x)
      (if y = 0 then x + y else 2 * N + x - 2 * y)) = N - 1 ↔
      (x = d + 1 ∧ y = D) ∨ (x = d + 1 ∧ y = D + 1) ∨ (x = d ∧ y = D) := by
  constructor
  · intro hmin
    have h1 : N - 1 ≤ x + y := hmin ▸ min_le_left _ _
    have hy0 : y ≠ 0 := by omega
    have h3' : N - 1 ≤ 2 * N + x - 2 * y := by
      have := hmin ▸ le_trans (min_le_right _ _) (min_le_right _ _)
      simpa [hy0] using this
    have hx0 : x ≠ 0 := by omega
    have h2 : N - 1 ≤ N + y - 2 * x := by
      have := hmin ▸ le_trans (min_le_right _ _) (min_le_left _ _)
      simpa [hx0] using this
    omega
  · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩) <;> rw [hx, hy]
    · have h1 : d + 1 ≠ 0 := by omega
      have h2 : D ≠ 0 := by omega
      simp only [h1, h2, ↓reduceIte]; omega
    · have h1 : d + 1 ≠ 0 := by omega
      have h2 : D + 1 ≠ 0 := by omega
      simp only [h1, h2, ↓reduceIte]; omega
    · have h1 : d ≠ 0 := by omega
      have h2 : D ≠ 0 := by omega
      simp only [h1, h2, ↓reduceIte]; omega

private lemma arith_arrowhead_min_even {N D d x y : ℕ}
    (hN4 : 4 ≤ N) (hxy : x ≤ y) (hyN : y < N)
    (hrel : d + D = N - 1) (h3 : 3 * D = 2 * (N - 1)) :
    min (x + y) (min (if x = 0 then x + y else N + y - 2 * x)
      (if y = 0 then x + y else 2 * N + x - 2 * y)) = N - 1 ↔
      (x = d ∧ y = D + 1) ∨ (x = d ∧ y = D) ∨ (x = d + 1 ∧ y = D + 1) := by
  constructor
  · intro hmin
    have h1 : N - 1 ≤ x + y := hmin ▸ min_le_left _ _
    have hy0 : y ≠ 0 := by omega
    have h3' : N - 1 ≤ 2 * N + x - 2 * y := by
      have := hmin ▸ le_trans (min_le_right _ _) (min_le_right _ _)
      simpa [hy0] using this
    have hx0 : x ≠ 0 := by omega
    have h2 : N - 1 ≤ N + y - 2 * x := by
      have := hmin ▸ le_trans (min_le_right _ _) (min_le_left _ _)
      simpa [hx0] using this
    omega
  · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩) <;> rw [hx, hy]
    · have h1 : d ≠ 0 := by omega
      have h2 : D + 1 ≠ 0 := by omega
      simp only [h1, h2, ↓reduceIte]; omega
    · have h1 : d ≠ 0 := by omega
      have h2 : D ≠ 0 := by omega
      simp only [h1, h2, ↓reduceIte]; omega
    · have h1 : d + 1 ≠ 0 := by omega
      have h2 : D + 1 ≠ 0 := by omega
      simp only [h1, h2, ↓reduceIte]; omega

/-- Exact arithmetic classification of antipodals of $\overrightarrow{\mathcal{AT}}_n$ with
$x.\mathrm{val} \le y.\mathrm{val}$ for $n \ge 1$: they are precisely the elements of
$\Omega_n$ with $x.\mathrm{val} \le y.\mathrm{val}$. -/
private lemma mem_arrowheadAntipodals_of_le_iff {n : ℕ} (hn : 1 ≤ n) {v : Vertex n}
    (hxy : v.1.val ≤ v.2.val) :
    v ∈ arrowheadAntipodals n ↔ v ∈ omegaSet n := by
  rw [mem_arrowheadAntipodals, dist_arrowheadDigraph_of_le hxy, diam_arrowheadDigraph]
  have hxN : v.1.val < 2 ^ n := v.1.val_lt
  have hyN : v.2.val < 2 ^ n := v.2.val_lt
  have hrel := torusDiamSeq_add_pred (n := n) (by omega)
  have hn0 : n ≠ 0 := by omega
  have hv_eq : ∀ a b : ℕ, v = ((a : ZMod (2 ^ n)), (b : ZMod (2 ^ n))) ↔
      v.1.val = a % 2 ^ n ∧ v.2.val = b % 2 ^ n := by
    intro a b
    constructor
    · intro h
      have h1 := congrArg (fun p : Vertex n ↦ p.1.val) h
      have h2 := congrArg (fun p : Vertex n ↦ p.2.val) h
      simp only [ZMod.val_natCast] at h1 h2
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      ext
      · apply ZMod.val_injective; rw [ZMod.val_natCast]; exact h1
      · apply ZMod.val_injective; rw [ZMod.val_natCast]; exact h2
  by_cases hn1 : n = 1
  · subst hn1
    rw [omegaSet_one]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [show ((1 : ZMod (2 ^ 1)), (1 : ZMod (2 ^ 1))) = (((1 : ℕ) : ZMod (2 ^ 1)),
          ((1 : ℕ) : ZMod (2 ^ 1))) from rfl,
      show ((1 : ZMod (2 ^ 1)), (0 : ZMod (2 ^ 1))) = (((1 : ℕ) : ZMod (2 ^ 1)),
          ((0 : ℕ) : ZMod (2 ^ 1))) from rfl,
      show ((0 : ZMod (2 ^ 1)), (1 : ZMod (2 ^ 1))) = (((0 : ℕ) : ZMod (2 ^ 1)),
          ((1 : ℕ) : ZMod (2 ^ 1))) from rfl,
      hv_eq 1 1, hv_eq 1 0, hv_eq 0 1]
    simp only [Nat.reducePow] at hxN hyN hxy ⊢
    by_cases hx0 : v.1.val = 0 <;> by_cases hy0 : v.2.val = 0 <;> simp [hx0, hy0] <;> omega
  · have hN4 : 4 ≤ 2 ^ n := by
      have : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
      simpa using this
    rcases Nat.even_or_odd n with heven | hodd
    · have h3 := three_mul_torusDiamSeq_even heven
      rw [arith_arrowhead_min_even hN4 hxy hyN hrel h3, mem_omegaSet_iff,
        omegaA_even (by omega) heven, omegaB_even (by omega) heven, omegaC_even (by omega) heven]
      rw [hv_eq (torusDiamSeq (n - 1)) (torusDiamSeq n + 1),
        hv_eq (torusDiamSeq (n - 1)) (torusDiamSeq n),
        hv_eq (torusDiamSeq (n - 1) + 1) (torusDiamSeq n + 1),
        Nat.mod_eq_of_lt (by omega : torusDiamSeq (n - 1) + 1 < 2 ^ n),
        Nat.mod_eq_of_lt (by omega : torusDiamSeq (n - 1) < 2 ^ n),
        Nat.mod_eq_of_lt (by omega : torusDiamSeq n < 2 ^ n),
        Nat.mod_eq_of_lt (by omega : torusDiamSeq n + 1 < 2 ^ n)]
    · have h3 := three_mul_torusDiamSeq_odd hodd
      have hN8 : 8 ≤ 2 ^ n := by
        have hn3 : 3 ≤ n := by rcases hodd with ⟨k, rfl⟩; omega
        have : 2 ^ 3 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn3
        simpa using this
      rw [arith_arrowhead_min_odd hN8 hxy hyN hrel h3, mem_omegaSet_iff,
        omegaA_odd hodd, omegaB_odd hodd, omegaC_odd hodd]
      rw [hv_eq (torusDiamSeq (n - 1) + 1) (torusDiamSeq n),
        hv_eq (torusDiamSeq (n - 1) + 1) (torusDiamSeq n + 1),
        hv_eq (torusDiamSeq (n - 1)) (torusDiamSeq n),
        Nat.mod_eq_of_lt (by omega : torusDiamSeq (n - 1) + 1 < 2 ^ n),
        Nat.mod_eq_of_lt (by omega : torusDiamSeq (n - 1) < 2 ^ n),
        Nat.mod_eq_of_lt (by omega : torusDiamSeq n < 2 ^ n),
        Nat.mod_eq_of_lt (by omega : torusDiamSeq n + 1 < 2 ^ n)]

/-- For every $n \ge 1$, the antipodals of $\overrightarrow{\mathcal{AT}}_n$ are precisely
$\Omega_n \cup \overline{\Omega}_n$. -/
theorem arrowheadAntipodals_eq {n : ℕ} (hn : 1 ≤ n) :
    arrowheadAntipodals n = omegaSet n ∪ omegaBarSet n := by
  have hmem_omega : ∀ u ∈ omegaSet n, u ∈ arrowheadAntipodals n := by
    intro u hu
    by_cases hle : u.1.val ≤ u.2.val
    · exact (mem_arrowheadAntipodals_of_le_iff hn hle).mpr hu
    · have hn1 : n = 1 := by
        by_contra hne
        have := omegaSet_fst_lt_snd (by omega) hu
        omega
      subst hn1
      have hswap_mem : u.swap ∈ omegaSet 1 := by
        rw [← omegaBarSet_one_eq, omegaBarSet_eq_swap_image]
        exact ⟨u, hu, rfl⟩
      have hle' : u.swap.1.val ≤ u.swap.2.val := by simp; omega
      have hswap_antip := (mem_arrowheadAntipodals_of_le_iff le_rfl hle').mpr hswap_mem
      rw [mem_arrowheadAntipodals, ← dist_arrowheadDigraph_swap u]
      exact hswap_antip
  ext v
  simp only [Set.mem_union]
  constructor
  · intro hv
    by_cases hle : v.1.val ≤ v.2.val
    · exact Or.inl ((mem_arrowheadAntipodals_of_le_iff hn hle).mp hv)
    · right
      rw [omegaBarSet_eq_swap_image]
      have hle' : v.swap.1.val ≤ v.swap.2.val := by simp; omega
      have hv' : v.swap ∈ arrowheadAntipodals n := by
        rw [mem_arrowheadAntipodals, dist_arrowheadDigraph_swap]
        exact hv
      exact ⟨v.swap, (mem_arrowheadAntipodals_of_le_iff hn hle').mp hv', by simp⟩
  · rintro (hv | hv)
    · exact hmem_omega v hv
    · rw [omegaBarSet_eq_swap_image] at hv
      rcases hv with ⟨u, hu, rfl⟩
      rw [mem_arrowheadAntipodals, dist_arrowheadDigraph_swap]
      exact hmem_omega u hu

/-- For every $n \in \mathbb{N}$,
$\Omega_n \subseteq \mathrm{Antipodals}(\overrightarrow{\mathcal{AT}}_n)$. -/
theorem omegaSet_subset_arrowheadAntipodals (n : ℕ) :
    omegaSet n ⊆ arrowheadAntipodals n := by
  rcases n with _ | k
  · rw [omegaSet_zero]
    intro v hv
    rw [Set.mem_singleton_iff] at hv
    subst hv
    simp [mem_arrowheadAntipodals, Prod.mk_zero_zero, diam_arrowheadDigraph_zero]
  · rw [arrowheadAntipodals_eq (Nat.succ_pos k)]
    exact Set.subset_union_left

/-- In $\overrightarrow{\mathcal{AT}}_0$, $(0, 0)$ is the unique antipodal vertex, so
$\mathcal{N}_{\vec{A},0} = 1$. -/
theorem ncard_arrowheadAntipodals_zero : (arrowheadAntipodals 0).ncard = 1 := by
  have hsub : Subsingleton (Vertex 0) := by
    have : Subsingleton (ZMod (2 ^ 0)) := by
      rw [pow_zero]
      infer_instance
    infer_instance
  have heq : arrowheadAntipodals 0 = {(0 : Vertex 0)} := by
    ext v
    rw [Subsingleton.elim v 0]
    simp [mem_arrowheadAntipodals, diam_arrowheadDigraph_zero]
  rw [heq, Set.ncard_singleton]

/-- In $\overrightarrow{\mathcal{AT}}_1$, the number of antipodal vertices is
$|\Omega_1 \cup \overline{\Omega}_1| = |\Omega_1| = 3$. -/
theorem ncard_arrowheadAntipodals_one : (arrowheadAntipodals 1).ncard = 3 := by
  rw [arrowheadAntipodals_eq le_rfl, omegaBarSet_one_eq, Set.union_self, ncard_omegaSet le_rfl]

/-- For $n > 1$, $\overrightarrow{\mathcal{AT}}_n$ has $|\Omega_n \cup \overline{\Omega}_n| = 6$
antipodal vertices. -/
theorem ncard_arrowheadAntipodals_of_gt_one {n : ℕ} (hn : 1 < n) :
    (arrowheadAntipodals n).ncard = 6 := by
  rw [arrowheadAntipodals_eq (by omega), ncard_omegaSet_union_omegaBarSet (by omega)]

end Papers.arxiv_2205_00489
