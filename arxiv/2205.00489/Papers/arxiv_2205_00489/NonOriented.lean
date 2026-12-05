module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dominique Désérable, "Arrowhead and Diamond Diameters", arXiv:2205.00489 (v1),
https://arxiv.org/abs/2205.00489. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2205_00489.Structure

import Mathlib.Tactic.LinearCombination

/-!
# Non-Oriented Distance and Diameter of $\mathcal{T}_n$

This module formalizes Section 3.1 of Dominique Désérable, *Arrowhead and Diamond Diameters*
(`arXiv:2205.00489v1`, `ADD_arXiv.tex`), establishing:

1. **Exact distance formula in $\mathcal{T}_n$**: for $(x, y) \in G_n$ with
   $x.\mathrm{val} \le y.\mathrm{val}$, the graph distance from $(0, 0)$ to $(x, y)$ in
   $\mathcal{T}_n$ equals $\min(y.\mathrm{val}, 2^n - x.\mathrm{val}, 2^n + x.\mathrm{val} -
   y.\mathrm{val})$, together with connectivity of $\mathcal{T}_n$.
2. **Non-oriented diameter recurrence and closed form** (Lemma 3.1, Lemma 3.2, Proposition 3.1):
   $D_0 = 0$, $D_n = 2 D_{n-1} + 1$ for $n$ odd, $D_n = 2 D_{n-1}$ for $n$ even;
   $D_{n-1} + D_n = 2^n - 1$ for $n > 0$; $D_n - D_{n-2} = 2^{n-1}$ for $n > 1$;
   and $3 D_n = 2 \cdot 2^n - 1$ ($n$ odd) or $3 D_n = 2 (2^n - 1)$ ($n$ even), i.e.
   $D_n = (2 \sqrt{N} - 1) / 3$ or $D_n = 2 (\sqrt{N} - 1) / 3$ where $N = 4^n$.

## Main declarations

- `torusGraph_connected`, `dist_torusGraph_eq_formula`, `dist_torusGraph_of_le`.
- `torusDiamSeq`, `diam_torusGraph_eq_seq`, `diam_torusGraph_zero`, `diam_torusGraph_odd`,
  `diam_torusGraph_even`, `diam_torusGraph_add_pred`, `diam_torusGraph_sub_two`,
  `three_mul_diam_torusGraph_odd`, `three_mul_diam_torusGraph_even`,
  `diam_torusGraph_real_odd`, `diam_torusGraph_real_even`.

## Source correspondence

- `ADD_arXiv.tex`:
  - : `diam_torusGraph_zero`,
    `diam_torusGraph_odd`, `diam_torusGraph_even`.
  - , ,
    : `diam_torusGraph_add_pred`,
    `diam_torusGraph_sub_two`.
  - : `three_mul_diam_torusGraph_odd`,
    `three_mul_diam_torusGraph_even`, `diam_torusGraph_real_odd`, `diam_torusGraph_real_even`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_00489

/-! ### Exact graph metric in $\mathcal{T}_n$ -/

/-- Auxiliary hexagonal metric on `Vertex n` defined for $(x, y)$ with $x.\mathrm{val} \le
y.\mathrm{val}$ by $\min(y.\mathrm{val}, 2^n - x.\mathrm{val}, 2^n + x.\mathrm{val} -
y.\mathrm{val})$, symmetrized by coordinate swap. -/
def torusDistFormula {n : ℕ} (v : Vertex n) : ℕ :=
  if v.1.val ≤ v.2.val then
    min v.2.val (min (2 ^ n - v.1.val) (2 ^ n + v.1.val - v.2.val))
  else
    min v.1.val (min (2 ^ n - v.2.val) (2 ^ n + v.2.val - v.1.val))

lemma torusDistFormula_def {n : ℕ} (v : Vertex n) :
    torusDistFormula v =
      if v.1.val ≤ v.2.val then
        min v.2.val (min (2 ^ n - v.1.val) (2 ^ n + v.1.val - v.2.val))
      else
        min v.1.val (min (2 ^ n - v.2.val) (2 ^ n + v.2.val - v.1.val)) := rfl

lemma torusDistFormula_of_le {n : ℕ} {v : Vertex n} (h : v.1.val ≤ v.2.val) :
    torusDistFormula v = min v.2.val (min (2 ^ n - v.1.val) (2 ^ n + v.1.val - v.2.val)) := by
  simp [torusDistFormula, h]

lemma torusDistFormula_swap {n : ℕ} (v : Vertex n) :
    torusDistFormula v.swap = torusDistFormula v := by
  unfold torusDistFormula
  simp only [Prod.fst_swap, Prod.snd_swap]
  by_cases h1 : v.2.val ≤ v.1.val <;> by_cases h2 : v.1.val ≤ v.2.val
  · have heq : v.1.val = v.2.val := le_antisymm h2 h1
    simp [heq]
  · simp [h1, h2]
  · simp [h1, h2]
  · omega

lemma torusDistFormula_zero (n : ℕ) : torusDistFormula (0 : Vertex n) = 0 := by
  simp [torusDistFormula]

private lemma exists_walk_add_step {n : ℕ} (u : Vertex n) (s : Vertex n)
    (hs : s ∈ arrowheadGen n) (k : ℕ) :
    ∃ p : (torusGraph n).Walk u (u + k • s), p.length ≤ k := by
  induction k generalizing u with
  | zero =>
    exact ⟨SimpleGraph.Walk.copy SimpleGraph.Walk.nil rfl (by simp), by simp⟩
  | succ k ih =>
    by_cases hs0 : s = 0
    · subst hs0
      exact ⟨SimpleGraph.Walk.copy SimpleGraph.Walk.nil rfl (by simp), by simp⟩
    · have hadj : (torusGraph n).Adj u (u + s) := by
        rw [torusGraph_adj]
        refine ⟨?_, by simpa using hs⟩
        intro heq
        exact hs0 (by simpa using heq.symm)
      obtain ⟨q, hq⟩ := ih (u + s)
      have hend : u + s + k • s = u + (k + 1) • s := by
        rw [succ_nsmul', add_assoc]
      exact ⟨(SimpleGraph.Walk.cons hadj q).copy rfl hend, by simp; omega⟩

/-- Upper bound: for any $v = (x, y) \in G_n$ with $x.\mathrm{val} \le y.\mathrm{val}$,
there is a walk in $\mathcal{T}_n$ from $0$ to $v$ of length at most `torusDistFormula v`. -/
private lemma exists_walk_torusGraph_of_le {n : ℕ} (v : Vertex n) (hxy : v.1.val ≤ v.2.val) :
    ∃ p : (torusGraph n).Walk 0 v, p.length ≤ torusDistFormula v := by
  rw [torusDistFormula_of_le hxy]
  set x := v.1.val
  set y := v.2.val
  have hxN : x < 2 ^ n := v.1.val_lt
  have hyN : y < 2 ^ n := v.2.val_lt
  have hv_eq : v = ((x : ZMod (2 ^ n)), (y : ZMod (2 ^ n))) := by
    ext <;> simp [x, y]
  have hs1 : ((-1 : ZMod (2 ^ n)), (-1 : ZMod (2 ^ n))) ∈ arrowheadGen n := by
    rw [mem_arrowheadGen]; exact Or.inl rfl
  have hs2 : ((1 : ZMod (2 ^ n)), (0 : ZMod (2 ^ n))) ∈ arrowheadGen n := by
    rw [mem_arrowheadGen]; exact Or.inr (Or.inl rfl)
  have hs3 : ((0 : ZMod (2 ^ n)), (1 : ZMod (2 ^ n))) ∈ arrowheadGen n := by
    rw [mem_arrowheadGen]; exact Or.inr (Or.inr (Or.inl rfl))
  have ht1 : ((1 : ZMod (2 ^ n)), (1 : ZMod (2 ^ n))) ∈ arrowheadGen n := by
    rw [mem_arrowheadGen]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have hns2 : ((-1 : ZMod (2 ^ n)), (0 : ZMod (2 ^ n))) ∈ arrowheadGen n := by
    rw [mem_arrowheadGen]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hns3 : ((0 : ZMod (2 ^ n)), (-1 : ZMod (2 ^ n))) ∈ arrowheadGen n := by
    rw [mem_arrowheadGen]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have hN0 : ((2 ^ n : ℕ) : ZMod (2 ^ n)) = 0 := ZMod.natCast_self (2 ^ n)
  -- Path 1 of length y: x steps of (1,1) + (y - x) steps of (0,1)
  have hpath1 : ∃ p : (torusGraph n).Walk 0 v, p.length ≤ y := by
    obtain ⟨p1, hp1⟩ := exists_walk_add_step (0 : Vertex n) (1, 1) ht1 x
    obtain ⟨p2, hp2⟩ := exists_walk_add_step (0 + x • ((1, 1) : Vertex n)) (0, 1) hs3 (y - x)
    have hend : (0 : Vertex n) + x • (1, 1) + (y - x) • (0, 1) = v := by
      rw [hv_eq, zero_add]
      ext
      · simp
      · have hsmul : ((x • ((1 : ZMod (2 ^ n)), (1 : ZMod (2 ^ n)))) +
            ((y - x) • ((0 : ZMod (2 ^ n)), (1 : ZMod (2 ^ n))))).2 =
            (x : ZMod (2 ^ n)) + ((y - x : ℕ) : ZMod (2 ^ n)) := by simp
        rw [hsmul, ← Nat.cast_add, Nat.add_sub_of_le hxy]
    exact ⟨(p1.append p2).copy rfl hend, by simp; omega⟩
  -- Path 2 of length 2^n - x: (2^n - y) steps of (-1,-1) + (y - x) steps of (-1,0)
  have hpath2 : ∃ p : (torusGraph n).Walk 0 v, p.length ≤ 2 ^ n - x := by
    obtain ⟨p1, hp1⟩ := exists_walk_add_step (0 : Vertex n) (-1, -1) hs1 (2 ^ n - y)
    obtain ⟨p2, hp2⟩ :=
      exists_walk_add_step (0 + (2 ^ n - y) • ((-1, -1) : Vertex n)) (-1, 0) hns2 (y - x)
    have hend : (0 : Vertex n) + (2 ^ n - y) • (-1, -1) + (y - x) • (-1, 0) = v := by
      rw [hv_eq, zero_add]
      ext
      · have hsmul : (((2 ^ n - y) • ((-1 : ZMod (2 ^ n)), (-1 : ZMod (2 ^ n)))) +
            ((y - x) • ((-1 : ZMod (2 ^ n)), (0 : ZMod (2 ^ n))))).1 =
            -((2 ^ n - y : ℕ) : ZMod (2 ^ n)) - ((y - x : ℕ) : ZMod (2 ^ n)) := by
          simp [sub_eq_add_neg]
        rw [hsmul]
        have hsum : ((2 ^ n - y : ℕ) : ZMod (2 ^ n)) + ((y - x : ℕ) : ZMod (2 ^ n)) +
            (x : ZMod (2 ^ n)) = 0 := by
          rw [← Nat.cast_add, ← Nat.cast_add, show 2 ^ n - y + (y - x) + x = 2 ^ n by omega, hN0]
        linear_combination -hsum
      · have hsmul : (((2 ^ n - y) • ((-1 : ZMod (2 ^ n)), (-1 : ZMod (2 ^ n)))) +
            ((y - x) • ((-1 : ZMod (2 ^ n)), (0 : ZMod (2 ^ n))))).2 =
            -((2 ^ n - y : ℕ) : ZMod (2 ^ n)) := by simp
        rw [hsmul]
        have hsum : ((2 ^ n - y : ℕ) : ZMod (2 ^ n)) + (y : ZMod (2 ^ n)) = 0 := by
          rw [← Nat.cast_add, Nat.sub_add_cancel hyN.le, hN0]
        linear_combination -hsum
    exact ⟨(p1.append p2).copy rfl hend, by simp; omega⟩
  -- Path 3 of length 2^n + x - y: x steps of (1,0) + (2^n - y) steps of (0,-1)
  have hpath3 : ∃ p : (torusGraph n).Walk 0 v, p.length ≤ 2 ^ n + x - y := by
    obtain ⟨p1, hp1⟩ := exists_walk_add_step (0 : Vertex n) (1, 0) hs2 x
    obtain ⟨p2, hp2⟩ :=
      exists_walk_add_step (0 + x • ((1, 0) : Vertex n)) (0, -1) hns3 (2 ^ n - y)
    have hend : (0 : Vertex n) + x • (1, 0) + (2 ^ n - y) • (0, -1) = v := by
      rw [hv_eq, zero_add]
      ext
      · simp
      · have hsmul : ((x • ((1 : ZMod (2 ^ n)), (0 : ZMod (2 ^ n)))) +
            ((2 ^ n - y) • ((0 : ZMod (2 ^ n)), (-1 : ZMod (2 ^ n))))).2 =
            -((2 ^ n - y : ℕ) : ZMod (2 ^ n)) := by simp
        rw [hsmul]
        have hsum : ((2 ^ n - y : ℕ) : ZMod (2 ^ n)) + (y : ZMod (2 ^ n)) = 0 := by
          rw [← Nat.cast_add, Nat.sub_add_cancel hyN.le, hN0]
        linear_combination -hsum
    exact ⟨(p1.append p2).copy rfl hend, by simp; omega⟩
  rcases le_total y (min (2 ^ n - x) (2 ^ n + x - y)) with h1 | h1
  · rw [min_eq_left h1]
    exact hpath1
  · rw [min_eq_right h1]
    rcases le_total (2 ^ n - x) (2 ^ n + x - y) with h2 | h2
    · rw [min_eq_left h2]
      exact hpath2
    · rw [min_eq_right h2]
      exact hpath3

/-- Every vertex in $\mathcal{T}_n$ is reachable from $0$ in at most `torusDistFormula v` steps. -/
private lemma exists_walk_torusGraph {n : ℕ} (v : Vertex n) :
    ∃ p : (torusGraph n).Walk 0 v, p.length ≤ torusDistFormula v := by
  by_cases h : v.1.val ≤ v.2.val
  · exact exists_walk_torusGraph_of_le v h
  · have h' : v.swap.1.val ≤ v.swap.2.val := by simp; omega
    obtain ⟨p, hp⟩ := exists_walk_torusGraph_of_le v.swap h'
    rw [torusDistFormula_swap] at hp
    have hu : (torusGraphSwapIso n).toHom 0 = 0 := by simp [Prod.swap_zero]
    have hv : (torusGraphSwapIso n).toHom v.swap = v := by simp
    refine ⟨(p.map (torusGraphSwapIso n).toHom).copy hu hv, ?_⟩
    rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map]
    exact hp

/-- $\mathcal{T}_n$ is connected for every $n \in \mathbb{N}$. -/
theorem torusGraph_connected (n : ℕ) : (torusGraph n).Connected := by
  rw [SimpleGraph.connected_iff]
  refine ⟨fun u v ↦ ?_, ⟨0⟩⟩
  obtain ⟨p, _⟩ := exists_walk_torusGraph (v - u)
  have hp := p.map (torusGraphAddLeftIso n u).toHom
  exact ⟨hp.copy (by simp) (by simp)⟩

/-- Lower bound: for any walk $p$ from $u$ to $v$ in $\mathcal{T}_n$, there exist integers
$a, b \in \mathbb{Z}$ such that $(a, b) \equiv v - u \pmod{2^n}$ and
$\max(|a|, |b|, |a - b|) \le p.\mathrm{length}$. -/
private lemma exists_int_lift_of_walk_torusGraph {n : ℕ} :
    ∀ {u v : Vertex n} (p : (torusGraph n).Walk u v),
      ∃ a b : ℤ,
        ((a : ZMod (2 ^ n)) = v.1 - u.1) ∧
        ((b : ZMod (2 ^ n)) = v.2 - u.2) ∧
        |a| ≤ p.length ∧ |b| ≤ p.length ∧ |a - b| ≤ p.length
  | _, _, .nil => ⟨0, 0, by simp, by simp, by simp, by simp, by simp⟩
  | u, v, .cons (v := w) hadj q => by
    obtain ⟨a, b, ha, hb, h1, h2, h3⟩ := exists_int_lift_of_walk_torusGraph q
    have hstep := (torusGraph_adj u w).mp hadj |>.2
    simp only [mem_arrowheadGen, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub] at hstep
    have hcombine : ∀ da db : ℤ,
        (da : ZMod (2 ^ n)) = w.1 - u.1 →
        (db : ZMod (2 ^ n)) = w.2 - u.2 →
        |da| ≤ 1 → |db| ≤ 1 → |da - db| ≤ 1 →
        ∃ a' b' : ℤ,
          ((a' : ZMod (2 ^ n)) = v.1 - u.1) ∧
          ((b' : ZMod (2 ^ n)) = v.2 - u.2) ∧
          |a'| ≤ (SimpleGraph.Walk.cons hadj q).length ∧
          |b'| ≤ (SimpleGraph.Walk.cons hadj q).length ∧
          |a' - b'| ≤ (SimpleGraph.Walk.cons hadj q).length := by
      intro da db hda hdb hd1 hd2 hd3
      refine ⟨a + da, b + db, ?_, ?_, ?_, ?_, ?_⟩
      · push_cast; rw [ha, hda]; ring
      · push_cast; rw [hb, hdb]; ring
      · rw [SimpleGraph.Walk.length_cons]
        have := abs_add_le a da; omega
      · rw [SimpleGraph.Walk.length_cons]
        have := abs_add_le b db; omega
      · rw [SimpleGraph.Walk.length_cons]
        have hsub : a + da - (b + db) = (a - b) + (da - db) := by ring
        rw [hsub]
        have := abs_add_le (a - b) (da - db); omega
    rcases hstep with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · exact hcombine (-1) (-1) (by simpa using h1'.symm) (by simpa using h2'.symm)
        (by norm_num) (by norm_num) (by norm_num)
    · exact hcombine 1 0 (by simpa using h1'.symm) (by simpa using h2'.symm)
        (by norm_num) (by norm_num) (by norm_num)
    · exact hcombine 0 1 (by simpa using h1'.symm) (by simpa using h2'.symm)
        (by norm_num) (by norm_num) (by norm_num)
    · exact hcombine 1 1 (by simpa using h1'.symm) (by simpa using h2'.symm)
        (by norm_num) (by norm_num) (by norm_num)
    · exact hcombine (-1) 0 (by simpa using h1'.symm) (by simpa using h2'.symm)
        (by norm_num) (by norm_num) (by norm_num)
    · exact hcombine 0 (-1) (by simpa using h1'.symm) (by simpa using h2'.symm)
        (by norm_num) (by norm_num) (by norm_num)

/-- Lower bound: for $x.\mathrm{val} \le y.\mathrm{val}$, every integer lift $(a, b) \equiv
(x, y) \pmod{2^n}$ satisfies `torusDistFormula (x, y) ≤ max |a| (max |b| |a - b|)`. -/
private lemma torusDistFormula_le_of_int_lift {n : ℕ} {v : Vertex n} (hxy : v.1.val ≤ v.2.val)
    {a b : ℤ} (ha : (a : ZMod (2 ^ n)) = v.1) (hb : (b : ZMod (2 ^ n)) = v.2)
    {L : ℕ} (h1 : |a| ≤ L) (h2 : |b| ≤ L) (h3 : |a - b| ≤ L) :
    torusDistFormula v ≤ L := by
  rw [torusDistFormula_of_le hxy]
  set x : ℤ := (v.1.val : ℤ)
  set y : ℤ := (v.2.val : ℤ)
  set N : ℤ := ((2 ^ n : ℕ) : ℤ)
  have hNpos : 0 < N := by positivity
  have hdvd_a : N ∣ (a - x) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp [ha, x]
  have hdvd_b : N ∣ (b - y) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp [hb, y]
  obtain ⟨ka, hka⟩ := hdvd_a
  obtain ⟨kb, hkb⟩ := hdvd_b
  have ha_eq : a = x + N * ka := by linarith
  have hb_eq : b = y + N * kb := by linarith
  have hL1 : -(L : ℤ) ≤ a ∧ a ≤ L := abs_le.mp h1
  have hL2 : -(L : ℤ) ≤ b ∧ b ≤ L := abs_le.mp h2
  have hL3 : -(L : ℤ) ≤ a - b ∧ a - b ≤ L := abs_le.mp h3
  set m : ℕ := min v.2.val (min (2 ^ n - v.1.val) (2 ^ n + v.1.val - v.2.val))
  suffices hZ : (m : ℤ) ≤ L by exact Int.ofNat_le.mp hZ
  have hmin1 : (m : ℤ) ≤ y := Int.ofNat_le.mpr (min_le_left _ _)
  have hmin2 : (m : ℤ) ≤ N - x := by
    have hm2 : m ≤ 2 ^ n - v.1.val := le_trans (min_le_right _ _) (min_le_left _ _)
    have hcast : ((2 ^ n - v.1.val : ℕ) : ℤ) = N - x := Nat.cast_sub v.1.val_lt.le
    linarith [Int.ofNat_le.mpr hm2]
  have hmin3 : (m : ℤ) ≤ N + x - y := by
    have hm3 : m ≤ 2 ^ n + v.1.val - v.2.val := le_trans (min_le_right _ _) (min_le_right _ _)
    have hle : v.2.val ≤ 2 ^ n + v.1.val := by have := v.2.val_lt; omega
    have hcast : ((2 ^ n + v.1.val - v.2.val : ℕ) : ℤ) = N + x - y := by
      rw [Nat.cast_sub hle, Nat.cast_add]
    linarith [Int.ofNat_le.mpr hm3]
  by_cases hkb0 : 0 ≤ kb
  · have : y ≤ b := by nlinarith
    linarith
  · have hkb1 : kb ≤ -1 := by omega
    by_cases hka0 : ka ≤ -1
    · have : N - x ≤ -a := by nlinarith
      linarith
    · have hka_ge : 0 ≤ ka := by omega
      have : N + x - y ≤ a - b := by nlinarith
      linarith

/-- Exact distance formula from the origin in $\mathcal{T}_n$: for every vertex $v \in G_n$,
`(torusGraph n).dist 0 v = torusDistFormula v`. -/
theorem dist_torusGraph_eq_formula {n : ℕ} (v : Vertex n) :
    (torusGraph n).dist 0 v = torusDistFormula v := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := exists_walk_torusGraph v
    exact (SimpleGraph.dist_le p).trans hp
  · by_cases hxy : v.1.val ≤ v.2.val
    · obtain ⟨p, hp⟩ := (torusGraph_connected n).exists_walk_length_eq_dist 0 v
      obtain ⟨a, b, ha, hb, h1, h2, h3⟩ := exists_int_lift_of_walk_torusGraph p
      simp only [Prod.fst_zero, sub_zero, Prod.snd_zero] at ha hb
      rw [← hp]
      exact torusDistFormula_le_of_int_lift hxy ha hb h1 h2 h3
    · have hxy' : v.swap.1.val ≤ v.swap.2.val := by simp; omega
      rw [← dist_torusGraph_swap v, ← torusDistFormula_swap v]
      obtain ⟨q, hq⟩ := (torusGraph_connected n).exists_walk_length_eq_dist 0 v.swap
      obtain ⟨a, b, ha, hb, h1, h2, h3⟩ := exists_int_lift_of_walk_torusGraph q
      simp only [Prod.fst_zero, sub_zero, Prod.snd_zero] at ha hb
      rw [← hq]
      exact torusDistFormula_le_of_int_lift hxy' ha hb h1 h2 h3

/-- Explicit distance formula when $x.\mathrm{val} \le y.\mathrm{val}$. -/
theorem dist_torusGraph_of_le {n : ℕ} {v : Vertex n} (hxy : v.1.val ≤ v.2.val) :
    (torusGraph n).dist 0 v =
      min v.2.val (min (2 ^ n - v.1.val) (2 ^ n + v.1.val - v.2.val)) := by
  rw [dist_torusGraph_eq_formula, torusDistFormula_of_le hxy]

/-! ### Non-oriented diameter recurrence, relations, and closed form -/

/-- Auxiliary recursive sequence $D_n$ satisfying $D_0 = 0$, $D_n = 2 D_{n-1} + 1$ ($n$ odd),
and $D_n = 2 D_{n-1}$ ($n$ even). -/
def torusDiamSeq : ℕ → ℕ
  | 0 => 0
  | n + 1 => if Odd (n + 1) then 2 * torusDiamSeq n + 1 else 2 * torusDiamSeq n

lemma torusDiamSeq_def (n : ℕ) :
    torusDiamSeq n =
      match n with
      | 0 => 0
      | k + 1 => if Odd (k + 1) then 2 * torusDiamSeq k + 1 else 2 * torusDiamSeq k := by
  cases n <;> rfl

@[simp] lemma torusDiamSeq_zero : torusDiamSeq 0 = 0 := rfl

@[simp] lemma torusDiamSeq_one : torusDiamSeq 1 = 1 := by
  simp [torusDiamSeq]

@[simp] lemma torusDiamSeq_two : torusDiamSeq 2 = 2 := by
  simp [torusDiamSeq]

lemma torusDiamSeq_succ_odd {n : ℕ} (h : Odd (n + 1)) :
    torusDiamSeq (n + 1) = 2 * torusDiamSeq n + 1 := by
  simp [torusDiamSeq, h]

lemma torusDiamSeq_succ_even {n : ℕ} (h : Even (n + 1)) :
    torusDiamSeq (n + 1) = 2 * torusDiamSeq n := by
  have hno : ¬ Odd (n + 1) := Nat.not_odd_iff_even.mpr h
  simp [torusDiamSeq, hno]

/-- Simultaneous closed-form identity for both parities of $n$. -/
private lemma three_mul_torusDiamSeq_both (n : ℕ) :
    (Odd n → 3 * torusDiamSeq n = 2 * 2 ^ n - 1) ∧
    (Even n → 3 * torusDiamSeq n = 2 * (2 ^ n - 1)) := by
  induction n with
  | zero =>
    refine ⟨fun h ↦ absurd h (by decide), fun _ ↦ by simp [torusDiamSeq]⟩
  | succ k ih =>
    have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    refine ⟨fun hodd ↦ ?_, fun heven ↦ ?_⟩
    · have hke : Even k := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd)
      have hp := ih.2 hke
      rw [torusDiamSeq_succ_odd hodd, pow_succ]
      omega
    · have hko : Odd k := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp heven)
      have hp := ih.1 hko
      rw [torusDiamSeq_succ_even heven, pow_succ]
      omega

/-- Closed-form integer identity $3 D_n = 2 \cdot 2^n - 1$ for $n$ odd. -/
lemma three_mul_torusDiamSeq_odd {n : ℕ} (hodd : Odd n) :
    3 * torusDiamSeq n = 2 * 2 ^ n - 1 :=
  (three_mul_torusDiamSeq_both n).1 hodd

/-- Closed-form integer identity $3 D_n = 2 (2^n - 1)$ for $n$ even. -/
lemma three_mul_torusDiamSeq_even {n : ℕ} (heven : Even n) :
    3 * torusDiamSeq n = 2 * (2 ^ n - 1) :=
  (three_mul_torusDiamSeq_both n).2 heven

lemma torusDiamSeq_add_pred {n : ℕ} (hn : 0 < n) :
    torusDiamSeq (n - 1) + torusDiamSeq n = 2 ^ n - 1 := by
  rcases n with _ | k
  · omega
  · simp only [Nat.add_sub_cancel]
    have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rcases Nat.even_or_odd k with hke | hko
    · have hk1 : Odd (k + 1) := hke.add_one
      have h1 := three_mul_torusDiamSeq_even hke
      have h2 := three_mul_torusDiamSeq_odd hk1
      rw [pow_succ] at h2 ⊢
      omega
    · have hk1 : Even (k + 1) := hko.add_one
      have h1 := three_mul_torusDiamSeq_odd hko
      have h2 := three_mul_torusDiamSeq_even hk1
      rw [pow_succ] at h2 ⊢
      omega

/-- Upper bound: every vertex $v \in G_n$ has distance at most `torusDiamSeq n` from $0$. -/
private lemma dist_torusGraph_le_torusDiamSeq (n : ℕ) (v : Vertex n) :
    (torusGraph n).dist 0 v ≤ torusDiamSeq n := by
  rw [dist_torusGraph_eq_formula]
  have h2n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hbound : ∀ x y : ℕ, x ≤ y → y < 2 ^ n →
      min y (min (2 ^ n - x) (2 ^ n + x - y)) ≤ torusDiamSeq n := by
    intro x y hxy hyN
    set m := min y (min (2 ^ n - x) (2 ^ n + x - y))
    have hm1 : m ≤ y := min_le_left _ _
    have hm2 : m ≤ 2 ^ n - x := le_trans (min_le_right _ _) (min_le_left _ _)
    have hm3 : m ≤ 2 ^ n + x - y := le_trans (min_le_right _ _) (min_le_right _ _)
    rcases Nat.even_or_odd n with heven | hodd
    · have h3 := three_mul_torusDiamSeq_even heven
      omega
    · have h3 := three_mul_torusDiamSeq_odd hodd
      omega
  by_cases h : v.1.val ≤ v.2.val
  · rw [torusDistFormula_of_le h]
    exact hbound v.1.val v.2.val h v.2.val_lt
  · rw [← torusDistFormula_swap, torusDistFormula_of_le (by simp; omega)]
    exact hbound v.2.val v.1.val (by omega) v.1.val_lt

/-- Attainment: for every $n \in \mathbb{N}$, there exists a vertex at distance `torusDiamSeq n`
from $0$ in $\mathcal{T}_n$. -/
private lemma exists_dist_torusGraph_eq_torusDiamSeq (n : ℕ) :
    ∃ v : Vertex n, (torusGraph n).dist 0 v = torusDiamSeq n := by
  cases n with
  | zero =>
    exact ⟨0, by simp [torusDiamSeq]⟩
  | succ k =>
    have hsum := torusDiamSeq_add_pred (n := k + 1) (Nat.succ_pos k)
    simp only [Nat.add_sub_cancel] at hsum
    have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hle : torusDiamSeq k ≤ torusDiamSeq (k + 1) := by
      rcases Nat.even_or_odd (k + 1) with he | ho
      · rw [torusDiamSeq_succ_even he]; omega
      · rw [torusDiamSeq_succ_odd ho]; omega
    have hlt1 : torusDiamSeq k < 2 ^ (k + 1) := by omega
    have hlt2 : torusDiamSeq (k + 1) < 2 ^ (k + 1) := by omega
    refine ⟨((torusDiamSeq k : ZMod (2 ^ (k + 1))), (torusDiamSeq (k + 1) : ZMod (2 ^ (k + 1)))),
      ?_⟩
    have hv1 : ((torusDiamSeq k : ZMod (2 ^ (k + 1))).val) = torusDiamSeq k :=
      ZMod.val_natCast_of_lt hlt1
    have hv2 : ((torusDiamSeq (k + 1) : ZMod (2 ^ (k + 1))).val) = torusDiamSeq (k + 1) :=
      ZMod.val_natCast_of_lt hlt2
    rw [dist_torusGraph_of_le (by simpa [hv1, hv2] using hle)]
    simp only [hv1, hv2]
    rcases Nat.even_or_odd (k + 1) with he | ho
    · have h3 := three_mul_torusDiamSeq_even he; omega
    · have h3 := three_mul_torusDiamSeq_odd ho; omega

/-- The non-oriented diameter of $\mathcal{T}_n$ equals `torusDiamSeq n`. -/
theorem diam_torusGraph_eq_seq (n : ℕ) : (torusGraph n).diam = torusDiamSeq n := by
  have hne : (torusGraph n).ediam ≠ ⊤ :=
    (SimpleGraph.connected_iff_ediam_ne_top (G := torusGraph n)).mp (torusGraph_connected n)
  apply le_antisymm
  · rw [← Nat.cast_le (α := ℕ∞), SimpleGraph.natCast_diam_eq_ediam_iff.mpr hne,
      SimpleGraph.ediam_le_iff]
    intro u v
    rw [edist_torusGraph_eq_zero, ← (torusGraph_connected n 0 (v - u)).coe_dist_eq_edist]
    exact Nat.cast_le.mpr (dist_torusGraph_le_torusDiamSeq n (v - u))
  · obtain ⟨v, hv⟩ := exists_dist_torusGraph_eq_torusDiamSeq n
    rw [← hv]
    exact SimpleGraph.dist_le_diam hne

/-- Base case of the non-oriented diameter recurrence: $D_0 = 0$. -/
@[simp] theorem diam_torusGraph_zero : (torusGraph 0).diam = 0 := by
  rw [diam_torusGraph_eq_seq, torusDiamSeq_zero]

/-- Odd-level recurrence for the non-oriented diameter of $\mathcal{T}_n$:
for $n$ odd, $D_n = 2 D_{n-1} + 1$. -/
theorem diam_torusGraph_odd {n : ℕ} (hodd : Odd n) :
    (torusGraph n).diam = 2 * (torusGraph (n - 1)).diam + 1 := by
  rcases n with _ | k
  · exact absurd hodd (by decide)
  · simp only [Nat.add_sub_cancel, diam_torusGraph_eq_seq, torusDiamSeq_succ_odd hodd]

/-- Even-level recurrence for the non-oriented diameter of $\mathcal{T}_n$:
for $n > 0$ even, $D_n = 2 D_{n-1}$. -/
theorem diam_torusGraph_even {n : ℕ} (hn : 0 < n) (heven : Even n) :
    (torusGraph n).diam = 2 * (torusGraph (n - 1)).diam := by
  rcases n with _ | k
  · omega
  · simp only [Nat.add_sub_cancel, diam_torusGraph_eq_seq, torusDiamSeq_succ_even heven]

/-- Consecutive-level sum identity for the non-oriented diameter:
for all $n > 0$, $D_{n-1} + D_n = 2^n - 1$. -/
theorem diam_torusGraph_add_pred {n : ℕ} (hn : 0 < n) :
    (torusGraph (n - 1)).diam + (torusGraph n).diam = 2 ^ n - 1 := by
  rw [diam_torusGraph_eq_seq, diam_torusGraph_eq_seq]
  exact torusDiamSeq_add_pred hn

/-- Two-step difference identity for the non-oriented diameter:
for all $n > 1$, $D_n - D_{n-2} = 2^{n-1}$. -/
theorem diam_torusGraph_sub_two {n : ℕ} (hn : 1 < n) :
    (torusGraph n).diam - (torusGraph (n - 2)).diam = 2 ^ (n - 1) := by
  have h1 := diam_torusGraph_add_pred (n := n) (by omega)
  have h2 := diam_torusGraph_add_pred (n := n - 1) (by omega)
  have hsub : n - 1 - 1 = n - 2 := by omega
  rw [hsub] at h2
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ n by omega), pow_succ, mul_comm]
  have h2n1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
  omega

/-- Exact integer formula for the non-oriented diameter when $n$ is odd:
$3 D_n = 2 \cdot 2^n - 1$. -/
theorem three_mul_diam_torusGraph_odd {n : ℕ} (hodd : Odd n) :
    3 * (torusGraph n).diam = 2 * 2 ^ n - 1 := by
  rw [diam_torusGraph_eq_seq]
  exact three_mul_torusDiamSeq_odd hodd

/-- Exact integer formula for the non-oriented diameter when $n$ is even:
$3 D_n = 2 (2^n - 1)$. -/
theorem three_mul_diam_torusGraph_even {n : ℕ} (heven : Even n) :
    3 * (torusGraph n).diam = 2 * (2 ^ n - 1) := by
  rw [diam_torusGraph_eq_seq]
  exact three_mul_torusDiamSeq_even heven

/-- Closed-form expression for the non-oriented diameter of $\mathcal{T}_n$ when $n$ is odd:
$D_n = \frac{2 \sqrt{N} - 1}{3}$ where $N = |G_n| = 4^n$. -/
theorem diam_torusGraph_real_odd {n : ℕ} (hodd : Odd n) :
    ((torusGraph n).diam : ℝ) = (2 * Real.sqrt (Fintype.card (Vertex n)) - 1) / 3 := by
  rw [sqrt_card_vertex]
  have h3 := three_mul_diam_torusGraph_odd hodd
  have h2n : 1 ≤ 2 * 2 ^ n := by
    have := Nat.one_le_two_pow (n := n)
    omega
  have h3R : (3 : ℝ) * ((torusGraph n).diam : ℝ) = 2 * (2 ^ n : ℝ) - 1 := by
    have hcast : ((3 * (torusGraph n).diam : ℕ) : ℝ) = ((2 * 2 ^ n - 1 : ℕ) : ℝ) := by
      exact_mod_cast h3
    rw [Nat.cast_mul, Nat.cast_sub h2n, Nat.cast_mul, Nat.cast_pow] at hcast
    simpa using hcast
  linarith

/-- Closed-form expression for the non-oriented diameter of $\mathcal{T}_n$ when $n$ is even:
$D_n = \frac{2 (\sqrt{N} - 1)}{3}$ where $N = |G_n| = 4^n$. -/
theorem diam_torusGraph_real_even {n : ℕ} (heven : Even n) :
    ((torusGraph n).diam : ℝ) = (2 * (Real.sqrt (Fintype.card (Vertex n)) - 1)) / 3 := by
  rw [sqrt_card_vertex]
  have h3 := three_mul_diam_torusGraph_even heven
  have h2n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h3R : (3 : ℝ) * ((torusGraph n).diam : ℝ) = 2 * ((2 ^ n : ℝ) - 1) := by
    have hcast : ((3 * (torusGraph n).diam : ℕ) : ℝ) = ((2 * (2 ^ n - 1) : ℕ) : ℝ) := by
      exact_mod_cast h3
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h2n, Nat.cast_pow] at hcast
    simpa using hcast
  linarith

end Papers.arxiv_2205_00489
