module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shenwei Huang, Yiao Ju, T. Karthick,
   "Coloring ($P_5$, kite)-free graphs", arXiv:2204.08631 (v1), https://arxiv.org/abs/2204.08631v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08631.Defs

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# $\overline{C_9}$-Containing Case (Lemma `thm:c9bar`)

Formalizes Lemma `\label{thm:c9bar}` of `arXiv:2204.08631v1` (*Coloring ($P_5$, kite)-free
graphs*, Huang–Ju–Karthick): every `(2K_2, K_3 + K_1, C_5, K_5)`-free graph containing an induced
`\overline{C_9}` is `5`-colorable, plus shared antihole properties `(1)(i)`–`(iv)`.

## Main declarations

- `Papers.arxiv_2204_08631.complCycle_adj_add`,
  `Papers.arxiv_2204_08631.complCycle_nadj_add_one`,
  `Papers.arxiv_2204_08631.complCycle_prop_i`, `Papers.arxiv_2204_08631.complCycle_prop_ii`,
  `Papers.arxiv_2204_08631.complCycle_prop_iii`, `Papers.arxiv_2204_08631.complCycle_prop_iv`
- `Papers.arxiv_2204_08631.colorable_five_of_twoK2_k3P1_c5_k5_hasC9Bar`
- `colorable_five_of_isReducedP5KiteFree_of_c5Free_of_cliqueFree_five_of_hasC9Bar`

## Source correspondence

- `main.tex`, Subsection 2.1 (`\label{thm:c9bar}`, ll. 288–411).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_08631

open SimpleGraph

section ComplCycleProps

variable {V : Type*} {G : SimpleGraph V}

/-- In `(cycleGraph n)ᶜ ↪g G` (`[NeZero n]`), `f i` and `f (i + k)` are adjacent when
`k ∉ {0, 1, -1}`. -/
theorem complCycle_adj_add {n : ℕ} [NeZero n] (f : (cycleGraph n)ᶜ ↪g G)
    (i k : Fin n) (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm : k + 1 ≠ 0) : G.Adj (f i) (f (i + k)) := by
  rw [f.map_rel_iff]
  refine ⟨fun h ↦ hk0 (by simpa using congrArg (· - i) h.symm), fun h ↦ ?_⟩
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h with h1 | h1
  · exact hk1 (by simpa using congrArg (· - i) h1)
  · have h' := congrArg (· - i) h1; rw [sub_self, add_assoc, add_sub_cancel_left] at h'
    exact hkm h'.symm

/-- Shift-relative adjacency in `(cycleGraph n)ᶜ ↪g G` when `b - a ∉ {0, 1, -1}`. -/
theorem complCycle_adj_add_add {n : ℕ} [NeZero n] (f : (cycleGraph n)ᶜ ↪g G)
    (i a b : Fin n) (h0 : b - a ≠ 0) (h1 : b - a ≠ 1) (h2 : (b - a) + 1 ≠ 0) :
    G.Adj (f (i + a)) (f (i + b)) := by
  have h := complCycle_adj_add f (i + a) (b - a) h0 h1 h2
  rwa [show i + a + (b - a) = i + b by abel] at h

/-- Consecutive vertices `f i` and `f (i + 1)` in `(cycleGraph n)ᶜ ↪g G` (`3 ≤ n`) are
non-adjacent. -/
theorem complCycle_nadj_add_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (f : (cycleGraph n)ᶜ ↪g G)
    (i : Fin n) : ¬ G.Adj (f i) (f (i + 1)) := by
  rw [f.map_rel_iff]; exact fun ⟨_, h⟩ ↦ h (TauCeti.cycleGraph_adj_add_one hn i)

/-- Shift-relative non-adjacency in `(cycleGraph n)ᶜ ↪g G` when `b - a = 1 ∨ a - b = 1`. -/
theorem complCycle_nadj_add_add {n : ℕ} [NeZero n] (hn : 3 ≤ n) (f : (cycleGraph n)ᶜ ↪g G)
    (i a b : Fin n) (h : b - a = 1 ∨ a - b = 1) : ¬ G.Adj (f (i + a)) (f (i + b)) := by
  rcases h with h | h
  · rw [show i + b = (i + a) + 1 by rw [eq_add_of_sub_eq h]; abel]
    exact complCycle_nadj_add_one hn f (i + a)
  · rw [show i + a = (i + b) + 1 by rw [eq_add_of_sub_eq h]; abel]
    exact fun hadj ↦ complCycle_nadj_add_one hn f (i + b) hadj.symm

private lemma complCycle_adj_ofNat {n : ℕ} [NeZero n] (hn : 6 ≤ n) (f : (cycleGraph n)ᶜ ↪g G)
    (i : Fin n) {k : ℕ} (hk2 : 2 ≤ k) (hk4 : k + 2 ≤ n) :
    G.Adj (f i) (f (i + Fin.ofNat n k)) := by
  refine complCycle_adj_add f i (Fin.ofNat n k) ?_ ?_ ?_ <;>
    intro h <;> have hv := congrArg Fin.val h
  · simp [Nat.mod_eq_of_lt (by omega : k < n)] at hv; omega
  · simp [Nat.mod_eq_of_lt (by omega : k < n), Nat.mod_eq_of_lt (by omega : 1 < n)] at hv; omega
  · simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : k < n), Nat.mod_eq_of_lt (by omega : 1 < n),
      Nat.mod_eq_of_lt (by omega : k + 1 < n)] at hv

private lemma fin_two_eq {n : ℕ} [NeZero n] (hn : 3 ≤ n) : (2 : Fin n) = 1 + 1 :=
  Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 2 < n)])

private lemma complCycle_adj_pm1 {n : ℕ} [NeZero n] (hn : 6 ≤ n) (f : (cycleGraph n)ᶜ ↪g G)
    (i : Fin n) : G.Adj (f (i - 1)) (f (i + 1)) := by
  have h := complCycle_adj_ofNat hn f (i - 1) (k := 2) (by omega) (by omega)
  rwa [show Fin.ofNat n 2 = (2 : Fin n) from rfl, fin_two_eq (by omega),
    show i - 1 + (1 + 1) = i + 1 by abel] at h

private lemma complCycle_nadj_pred {n : ℕ} [NeZero n] (hn : 3 ≤ n) (f : (cycleGraph n)ᶜ ↪g G)
    (i : Fin n) : ¬ G.Adj (f i) (f (i - 1)) := fun h ↦
  complCycle_nadj_add_one hn f (i - 1) (by rw [sub_add_cancel]; exact h.symm)

/-- Property `(1)(i)`: in `(K_3 + K_1)`-free `G` with `(cycleGraph n)ᶜ ↪g G` (`6 ≤ n`), every
vertex has a neighbor in `{f i, f (i + 2), f (i - 2)}`. -/
theorem complCycle_prop_i {n : ℕ} [NeZero n] (hn : 6 ≤ n)
    (hK3P1 : G.IsInducedSubgraphFree k3PlusP1Graph) (f : (cycleGraph n)ᶜ ↪g G) (u : V)
    (i : Fin n) : G.Adj u (f i) ∨ G.Adj u (f (i + 2)) ∨ G.Adj u (f (i - 2)) := by
  have h0m2 : G.Adj (f i) (f (i - 2)) := by
    have h := complCycle_adj_ofNat hn f (i - 2) (k := 2) (by omega) (by omega)
    rw [show Fin.ofNat n 2 = (2 : Fin n) from rfl, sub_add_cancel] at h; exact h.symm
  have h2m2 : G.Adj (f (i + 2)) (f (i - 2)) := by
    have h := complCycle_adj_ofNat hn f (i - 2) (k := 4) (by omega) (by omega)
    have h4 : Fin.ofNat n 4 = (2 : Fin n) + 2 := Fin.ext (by
      simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 2 < n), Nat.mod_eq_of_lt (by omega : 4 < n)])
    rw [h4, show i - 2 + (2 + 2) = i + 2 by abel] at h; exact h.symm
  exact triangle_dominating hK3P1 (complCycle_adj_ofNat hn f i (k := 2) (by omega) (by omega))
    h0m2 h2m2 u

/-- Property `(1)(ii)`: in `2K_2`-free `G` with `(cycleGraph n)ᶜ ↪g G` (`6 ≤ n`), if `u` is
adjacent to `f i`, then `u` is adjacent to `f (i + 1)` or `f (i - 1)`. -/
theorem complCycle_prop_ii {n : ℕ} [NeZero n] (hn : 6 ≤ n)
    (h2K2 : G.IsInducedSubgraphFree twoK2Graph) (f : (cycleGraph n)ᶜ ↪g G) (u : V) (i : Fin n)
    (hadj : G.Adj u (f i)) : G.Adj u (f (i + 1)) ∨ G.Adj u (f (i - 1)) := by
  by_contra! hna
  exact ((isInducedSubgraphFree_iff _ _).mp h2K2).false
    (twoK2GraphEmbedding hadj (complCycle_adj_pm1 hn f i) hna.2 hna.1
      (complCycle_nadj_pred (by omega) f i) (complCycle_nadj_add_one (by omega) f i))

/-- Property `(1)(iii)`: in `C_5`-free `G` with `(cycleGraph n)ᶜ ↪g G` (`6 ≤ n`), if `u` is
adjacent to `f i` and `f (i + 1)`, then `u` is adjacent to `f (i + 2)` or `f (i - 1)`. -/
theorem complCycle_prop_iii {n : ℕ} [NeZero n] (hn : 6 ≤ n)
    (hC5 : G.IsInducedSubgraphFree (cycleGraph 5)) (f : (cycleGraph n)ᶜ ↪g G) (u : V) (i : Fin n)
    (h0 : G.Adj u (f i)) (h1 : G.Adj u (f (i + 1))) :
    G.Adj u (f (i + 2)) ∨ G.Adj u (f (i - 1)) := by
  by_contra! hna
  have h2m1 : G.Adj (f (i + 2)) (f (i - 1)) := by
    have h := complCycle_adj_ofNat hn f (i - 1) (k := 3) (by omega) (by omega)
    have h3 : Fin.ofNat n 3 = (1 : Fin n) + 2 := Fin.ext (by
      simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 2 < n), Nat.mod_eq_of_lt (by omega : 3 < n)])
    rw [h3, show i - 1 + (1 + 2) = i + 2 by abel] at h; exact h.symm
  have hn21 : ¬ G.Adj (f (i + 2)) (f (i + 1)) := fun h ↦
    complCycle_nadj_add_one (by omega) f (i + 1)
      (by rw [add_assoc, ← fin_two_eq (by omega)]; exact h.symm)
  exact not_c5_of_free hC5 h0 (complCycle_adj_ofNat hn f i (k := 2) (by omega) (by omega))
    h2m1 (complCycle_adj_pm1 hn f i) h1.symm hna.1 hna.2
    (complCycle_nadj_pred (by omega) f i) (complCycle_nadj_add_one (by omega) f i) hn21

/-- Property `(1)(iv)`: in `(K_3 + K_1)`-free `G` with `(cycleGraph n)ᶜ ↪g G` (`6 ≤ n`), if `u`
is non-adjacent to `f i`, then `u` is non-adjacent to `f (i + 1)` or `f (i - 1)`. -/
theorem complCycle_prop_iv {n : ℕ} [NeZero n] (hn : 6 ≤ n)
    (hK3P1 : G.IsInducedSubgraphFree k3PlusP1Graph) (f : (cycleGraph n)ᶜ ↪g G) (u : V) (i : Fin n)
    (hnadj : ¬ G.Adj u (f i)) : ¬ G.Adj u (f (i + 1)) ∨ ¬ G.Adj u (f (i - 1)) := by
  by_contra! ha
  exact ((isInducedSubgraphFree_iff _ _).mp hK3P1).false
    (k3PlusP1GraphEmbedding ha.1 ha.2 (complCycle_adj_pm1 hn f i).symm hnadj
      (fun h ↦ complCycle_nadj_add_one (by omega) f i h.symm)
      (fun h ↦ complCycle_nadj_pred (by omega) f i h.symm))

end ComplCycleProps

section C9BarCase

variable {V : Type*} {G : SimpleGraph V}

private lemma not_twoK2_of_free (h2K2 : G.IsInducedSubgraphFree twoK2Graph)
    {v₀ v₁ v₂ v₃ : V} (h01 : G.Adj v₀ v₁) (h23 : G.Adj v₂ v₃)
    (h02 : ¬ G.Adj v₀ v₂) (h03 : ¬ G.Adj v₀ v₃) (h12 : ¬ G.Adj v₁ v₂) (h13 : ¬ G.Adj v₁ v₃) :
    False :=
  ((isInducedSubgraphFree_iff _ _).mp h2K2).false (twoK2GraphEmbedding h01 h23 h02 h03 h12 h13)

private lemma not_k3P1_of_free (hK3P1 : G.IsInducedSubgraphFree k3PlusP1Graph)
    {v₀ v₁ v₂ v₃ : V} (h01 : G.Adj v₀ v₁) (h02 : G.Adj v₀ v₂) (h12 : G.Adj v₁ v₂)
    (h03 : ¬ G.Adj v₀ v₃) (h13 : ¬ G.Adj v₁ v₃) (h23 : ¬ G.Adj v₂ v₃) : False :=
  ((isInducedSubgraphFree_iff _ _).mp hK3P1).false (k3PlusP1GraphEmbedding h01 h02 h12 h03 h13 h23)

private def maskA9 (k : Fin 9) : Bool := k == 0 || k == 1 || k == 2 || k == 7 || k == 8
private def maskB9 (k : Fin 9) : Bool := k == 2 || k == 3 || k == 4 || k == 5 || k == 6 || k == 7

private def A9 (f : (cycleGraph 9)ᶜ ↪g G) (i : Fin 9) : Set V :=
  {u | u ∉ Set.range f ∧ ∀ k : Fin 9, G.Adj u (f (i + k)) ↔ maskA9 k = true}

private def B9 (f : (cycleGraph 9)ᶜ ↪g G) (i : Fin 9) : Set V :=
  {u | u ∉ Set.range f ∧ ∀ k : Fin 9, G.Adj u (f (i + k)) ↔ maskB9 k = true}

private lemma A9_adj {f : (cycleGraph 9)ᶜ ↪g G} {i a : Fin 9} {u : V} (hu : u ∈ A9 f (i + a))
    (b : Fin 9) (hk : maskA9 (b - a) = true := by decide) : G.Adj u (f (i + b)) := by
  have h := (hu.2 (b - a)).mpr hk; rwa [show i + a + (b - a) = i + b by abel] at h

private lemma A9_nadj {f : (cycleGraph 9)ᶜ ↪g G} {i a : Fin 9} {u : V} (hu : u ∈ A9 f (i + a))
    (b : Fin 9) (h : G.Adj u (f (i + b))) (hk : maskA9 (b - a) = false := by decide) :
    False := by
  rw [show i + b = (i + a) + (b - a) by abel] at h
  exact absurd ((hu.2 (b - a)).mp h) (by simp [hk])

private lemma B9_adj {f : (cycleGraph 9)ᶜ ↪g G} {i a : Fin 9} {u : V} (hu : u ∈ B9 f (i + a))
    (b : Fin 9) (hk : maskB9 (b - a) = true := by decide) : G.Adj u (f (i + b)) := by
  have h := (hu.2 (b - a)).mpr hk; rwa [show i + a + (b - a) = i + b by abel] at h

private lemma B9_nadj {f : (cycleGraph 9)ᶜ ↪g G} {i a : Fin 9} {u : V} (hu : u ∈ B9 f (i + a))
    (b : Fin 9) (h : G.Adj u (f (i + b))) (hk : maskB9 (b - a) = false := by decide) :
    False := by
  rw [show i + b = (i + a) + (b - a) by abel] at h
  exact absurd ((hu.2 (b - a)).mp h) (by simp [hk])

private def allBits : ℕ → (ℕ → Bool) → ℕ → Bool
  | 0, f, acc => f acc
  | d + 1, f, acc => allBits d f (2 * acc) && allBits d f (2 * acc + 1)

private lemma allBits_true : ∀ d f acc, allBits d f acc = true →
    ∀ k, acc * 2 ^ d ≤ k → k < (acc + 1) * 2 ^ d → f k = true
  | 0, _, acc, h, k, hk1, hk2 => by obtain rfl : k = acc := (by simp at hk1 hk2; omega); exact h
  | d + 1, f, acc, h, k, hk1, hk2 => by
    simp only [allBits, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge k ((2 * acc + 1) * 2 ^ d) with hlt | hge
    · exact allBits_true d f (2 * acc) h.1 k (by ring_nf at hk1 ⊢; omega) hlt
    · exact allBits_true d f (2 * acc + 1) h.2 k hge (by ring_nf at hk2 ⊢; omega)

private def encode9 (b : Fin 9 → Bool) : ℕ :=
  (b 0).toNat + 2 * ((b 1).toNat + 2 * ((b 2).toNat + 2 * ((b 3).toNat + 2 *
  ((b 4).toNat + 2 * ((b 5).toNat + 2 * ((b 6).toNat + 2 * ((b 7).toNat + 2 * (b 8).toNat)))))))

private lemma testBit_encode9 (b : Fin 9 → Bool) (k : Fin 9) :
    Nat.testBit (encode9 b) k.val = b k := by
  have hs : ∀ (x : Bool) (n m : ℕ), Nat.testBit (x.toNat + 2 * n) (m + 1) = Nat.testBit n m :=
    fun x n m ↦ by cases x <;> simp [Nat.testBit_succ, Nat.add_div]
  have h0 : ∀ x : Bool, decide (x.toNat % 2 = 1) = x := by decide
  fin_cases k <;> simp [encode9, hs, h0]

private def checkMask9 (m : ℕ) : Bool :=
  let p (k : ℕ) : Bool := Nat.testBit m (k % 9)
  let r := List.range 9
  !(r.all fun i ↦ p i || p (i + 2) || p (i + 7)) ||
  !(r.all fun i ↦ !p i || p (i + 1) || p (i + 8)) ||
  !(r.all fun i ↦ !p i || !p (i + 1) || p (i + 2) || p (i + 8)) ||
  !(r.all fun i ↦ p i || !p (i + 1) || !p (i + 8)) ||
  !(r.all fun i ↦ !(p i && p (i + 2) && p (i + 4) && p (i + 6))) ||
  (r.any fun i ↦ r.all fun k ↦ p (i + k) == (k == 0 || k == 1 || k == 2 || k == 7 || k == 8)) ||
  (r.any fun i ↦
    r.all fun k ↦ p (i + k) == (k == 2 || k == 3 || k == 4 || k == 5 || k == 6 || k == 7))

private lemma checkMask9_all : allBits 9 checkMask9 0 = true := by decide

private lemma mem_A9_or_B9_of_not_range (h2K2 : G.IsInducedSubgraphFree twoK2Graph)
    (hK3P1 : G.IsInducedSubgraphFree k3PlusP1Graph)
    (hC5 : G.IsInducedSubgraphFree (cycleGraph 5)) (hK5 : G.CliqueFree 5)
    (f : (cycleGraph 9)ᶜ ↪g G) {u : V} (hu : u ∉ Set.range f) :
    (∃ i : Fin 9, u ∈ A9 f i) ∨ (∃ i : Fin 9, u ∈ B9 f i) := by
  classical
  let b : Fin 9 → Bool := fun k ↦ decide (G.Adj u (f k))
  let m := encode9 b
  have hm : m < 512 := by
    have hle : ∀ k, (b k).toNat ≤ 1 := fun k ↦ by cases b k <;> decide
    have := hle 0; have := hle 1; have := hle 2; have := hle 3; have := hle 4
    have := hle 5; have := hle 6; have := hle 7; have := hle 8; simp only [m, encode9]; omega
  have hbit : ∀ (a c : ℕ) (ha : a < 9),
      Nat.testBit m ((a + c) % 9) = true ↔ G.Adj u (f (⟨a, ha⟩ + Fin.ofNat 9 c)) := fun a c ha ↦ by
    have heq : (⟨(a + c) % 9, Nat.mod_lt _ (by omega)⟩ : Fin 9) = ⟨a, ha⟩ + Fin.ofNat 9 c :=
      Fin.ext (by simp [Fin.val_add])
    have h := testBit_encode9 b ⟨(a + c) % 9, Nat.mod_lt _ (by omega)⟩
    simp only [heq] at h; dsimp only [m]; rw [h]; simp [b]
  have hf0 : ∀ i (hi : i < 9), Nat.testBit m (i % 9) = true ↔ G.Adj u (f ⟨i, hi⟩) := fun i hi ↦ by
    simpa using hbit i 0 hi
  have hc1 : ∀ x : Fin 9, x + Fin.ofNat 9 1 = x + 1 := fun _ ↦ rfl
  have hc2 : ∀ x : Fin 9, x + Fin.ofNat 9 2 = x + 2 := fun _ ↦ rfl
  have hc4 : ∀ x : Fin 9, x + Fin.ofNat 9 4 = x + 4 := fun _ ↦ rfl
  have hc6 : ∀ x : Fin 9, x + Fin.ofNat 9 6 = x + 6 := fun _ ↦ rfl
  have hs1 : ∀ x : Fin 9, x + Fin.ofNat 9 8 = x - 1 := fun x ↦ by rw [sub_eq_add_neg]; rfl
  have hs2 : ∀ x : Fin 9, x + Fin.ofNat 9 7 = x - 2 := fun x ↦ by rw [sub_eq_add_neg]; rfl
  have hchk := allBits_true 9 checkMask9 0 checkMask9_all m (Nat.zero_le _) (by simpa using hm)
  simp only [checkMask9, Bool.or_eq_true, Bool.not_eq_true'] at hchk
  have h1 : ((List.range 9).all fun i ↦ Nat.testBit m (i % 9) || Nat.testBit m ((i + 2) % 9) ||
      Nat.testBit m ((i + 7) % 9)) = true := List.all_eq_true.mpr fun i hi ↦ by
    have hi9 := List.mem_range.mp hi
    simp only [Bool.or_eq_true, hf0 i hi9, hbit i 2 hi9, hbit i 7 hi9, hc2, hs2]
    rcases complCycle_prop_i (by omega) hK3P1 f u ⟨i, hi9⟩ with h | h | h
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    · exact .inr h
  have h2 : ((List.range 9).all fun i ↦ !Nat.testBit m (i % 9) || Nat.testBit m ((i + 1) % 9) ||
      Nat.testBit m ((i + 8) % 9)) = true := List.all_eq_true.mpr fun i hi ↦ by
    have hi9 := List.mem_range.mp hi
    by_cases ha : Nat.testBit m (i % 9) = true
    · simp only [Bool.or_eq_true, hbit i 1 hi9, hbit i 8 hi9, hc1, hs1]
      exact (complCycle_prop_ii (by omega) h2K2 f u ⟨i, hi9⟩ ((hf0 i hi9).mp ha)).elim
        (.inl ∘ .inr) .inr
    · simp [ha]
  have h3 : ((List.range 9).all fun i ↦ !Nat.testBit m (i % 9) || !Nat.testBit m ((i + 1) % 9) ||
      Nat.testBit m ((i + 2) % 9) || Nat.testBit m ((i + 8) % 9)) = true :=
    List.all_eq_true.mpr fun i hi ↦ by
      have hi9 := List.mem_range.mp hi
      by_cases ha0 : Nat.testBit m (i % 9) = true
      · by_cases ha1 : Nat.testBit m ((i + 1) % 9) = true
        · simp only [Bool.or_eq_true, hbit i 2 hi9, hbit i 8 hi9, hc2, hs1]
          have ha1' : G.Adj u (f (⟨i, hi9⟩ + 1)) := by
            have := (hbit i 1 hi9).mp ha1
            rwa [hc1] at this
          exact (complCycle_prop_iii (by omega) hC5 f u ⟨i, hi9⟩ ((hf0 i hi9).mp ha0)
            ha1').elim (.inl ∘ .inr) .inr
        · simp [ha1]
      · simp [ha0]
  have h4 : ((List.range 9).all fun i ↦ Nat.testBit m (i % 9) || !Nat.testBit m ((i + 1) % 9) ||
      !Nat.testBit m ((i + 8) % 9)) = true := List.all_eq_true.mpr fun i hi ↦ by
    have hi9 := List.mem_range.mp hi
    by_cases ha0 : Nat.testBit m (i % 9) = true
    · simp [ha0]
    · simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
      rcases complCycle_prop_iv (by omega) hK3P1 f u ⟨i, hi9⟩ (by rwa [← hf0 i hi9]) with h | h
      · exact .inl (.inr fun h' ↦ h (by have h'' := (hbit i 1 hi9).mp h'; rwa [hc1] at h''))
      · exact .inr fun h' ↦ h (by have h'' := (hbit i 8 hi9).mp h'; rwa [hs1] at h'')
  have h5 : ((List.range 9).all fun i ↦ !(Nat.testBit m (i % 9) && Nat.testBit m ((i + 2) % 9) &&
      Nat.testBit m ((i + 4) % 9) && Nat.testBit m ((i + 6) % 9))) = true :=
    List.all_eq_true.mpr fun i hi ↦ by
      have hi9 := List.mem_range.mp hi
      rw [Bool.not_eq_true', Bool.eq_false_iff]; intro ht
      simp only [Bool.and_eq_true, hf0 i hi9, hbit i 2 hi9, hbit i 4 hi9, hbit i 6 hi9,
        hc2, hc4, hc6] at ht
      exact CliqueFree.not_five hK5 ht.1.1.1 ht.1.1.2 ht.1.2 ht.2
        (by simpa using complCycle_adj_add_add f ⟨i, hi9⟩ 0 2 (by decide) (by decide) (by decide))
        (by simpa using complCycle_adj_add_add f ⟨i, hi9⟩ 0 4 (by decide) (by decide) (by decide))
        (by simpa using complCycle_adj_add_add f ⟨i, hi9⟩ 0 6 (by decide) (by decide) (by decide))
        (complCycle_adj_add_add f ⟨i, hi9⟩ 2 4 (by decide) (by decide) (by decide))
        (complCycle_adj_add_add f ⟨i, hi9⟩ 2 6 (by decide) (by decide) (by decide))
        (complCycle_adj_add_add f ⟨i, hi9⟩ 4 6 (by decide) (by decide) (by decide))
  simp only [h1, h2, h3, h4, h5, Bool.true_eq_false, false_or, List.any_eq_true, List.all_eq_true,
    List.mem_range] at hchk
  have hfin : ∀ k : Fin 9, Fin.ofNat 9 k.val = k := fun k ↦ Fin.ext (by simp)
  rcases hchk with ⟨i, hi, hp⟩ | ⟨i, hi, hp⟩
  · refine .inl ⟨⟨i, hi⟩, hu, fun k ↦ ?_⟩
    have hpk := hp k.val k.isLt; simp only [beq_iff_eq] at hpk
    rw [← hfin k, ← hbit i k.val hi, hpk]; fin_cases k <;> decide
  · refine .inr ⟨⟨i, hi⟩, hu, fun k ↦ ?_⟩
    have hpk := hp k.val k.isLt; simp only [beq_iff_eq] at hpk
    rw [← hfin k, ← hbit i k.val hi, hpk]; fin_cases k <;> decide

private lemma A9_nadj_self (h2K2 : G.IsInducedSubgraphFree twoK2Graph) (f : (cycleGraph 9)ᶜ ↪g G)
    {i : Fin 9} {a a' : V} (ha : a ∈ A9 f i) (ha' : a' ∈ A9 f i) : ¬ G.Adj a a' := fun hadj ↦ by
  rw [← add_zero i] at ha ha'
  have h36 := complCycle_adj_add_add f i 3 6 (by decide) (by decide) (by decide)
  exact not_twoK2_of_free h2K2 hadj h36 (A9_nadj ha 3) (A9_nadj ha 6)
    (A9_nadj ha' 3) (A9_nadj ha' 6)

private lemma A9_nadj_succ (h2K2 : G.IsInducedSubgraphFree twoK2Graph) (f : (cycleGraph 9)ᶜ ↪g G)
    {i : Fin 9} {a a' : V} (ha : a ∈ A9 f i) (ha' : a' ∈ A9 f (i + 1)) : ¬ G.Adj a a' :=
  fun hadj ↦ by
    rw [← add_zero i] at ha
    have h46 := complCycle_adj_add_add f i 4 6 (by decide) (by decide) (by decide)
    exact not_twoK2_of_free h2K2 hadj h46 (A9_nadj ha 4) (A9_nadj ha 6)
      (A9_nadj ha' 4) (A9_nadj ha' 6)

private lemma B9_nadj_self (h2K2 : G.IsInducedSubgraphFree twoK2Graph) (f : (cycleGraph 9)ᶜ ↪g G)
    {i : Fin 9} {b b' : V} (hb : b ∈ B9 f i) (hb' : b' ∈ B9 f i) : ¬ G.Adj b b' := fun hadj ↦ by
  rw [← add_zero i] at hb hb'
  have h81 := complCycle_adj_add_add f i 8 1 (by decide) (by decide) (by decide)
  exact not_twoK2_of_free h2K2 hadj h81 (B9_nadj hb 8) (B9_nadj hb 1)
    (B9_nadj hb' 8) (B9_nadj hb' 1)

private lemma B9_nadj_succ (hK5 : G.CliqueFree 5) (f : (cycleGraph 9)ᶜ ↪g G)
    {i : Fin 9} {b b' : V} (hb : b ∈ B9 f i) (hb' : b' ∈ B9 f (i + 1)) : ¬ G.Adj b b' :=
  fun hadj ↦ by
    rw [← add_zero i] at hb
    exact CliqueFree.not_five hK5 hadj (B9_adj hb 3) (B9_adj hb 5) (B9_adj hb 7)
      (B9_adj hb' 3) (B9_adj hb' 5) (B9_adj hb' 7)
      (complCycle_adj_add_add f i 3 5 (by decide) (by decide) (by decide))
      (complCycle_adj_add_add f i 3 7 (by decide) (by decide) (by decide))
      (complCycle_adj_add_add f i 5 7 (by decide) (by decide) (by decide))

private lemma A9_B9_nadj_four_or_five (hK5 : G.CliqueFree 5) (f : (cycleGraph 9)ᶜ ↪g G)
    {i j : Fin 9} (hj : j = i + 4 ∨ j = i + 5) {a b : V} (ha : a ∈ A9 f i) (hb : b ∈ B9 f j) :
    ¬ G.Adj a b := fun hadj ↦ by
  rw [← add_zero i] at ha
  rcases hj with rfl | rfl <;>
    exact CliqueFree.not_five hK5 hadj (A9_adj ha 7) (A9_adj ha 0) (A9_adj ha 2)
      (B9_adj hb 7) (B9_adj hb 0) (B9_adj hb 2)
      (complCycle_adj_add_add f i 7 0 (by decide) (by decide) (by decide))
      (complCycle_adj_add_add f i 7 2 (by decide) (by decide) (by decide))
      (complCycle_adj_add_add f i 0 2 (by decide) (by decide) (by decide))

private lemma not_both_adj_A9_B9_three (h2K2 : G.IsInducedSubgraphFree twoK2Graph)
    (hK5 : G.CliqueFree 5) (f : (cycleGraph 9)ᶜ ↪g G) {i : Fin 9} {a b b' : V}
    (ha : a ∈ A9 f i) (hb : b ∈ B9 f (i + 3)) (hb' : b' ∈ B9 f (i + 6))
    (hab : G.Adj a b) (hab' : G.Adj a b') : False := by
  rw [← add_zero i] at ha
  have hbb' : G.Adj b b' := by
    by_contra hnab
    exact not_twoK2_of_free h2K2 (B9_adj hb 5) (B9_adj hb' 4) hnab (B9_nadj hb 4)
      (fun h ↦ B9_nadj hb' 5 h.symm) (complCycle_nadj_add_add (by omega) f i 5 4 (by decide))
  exact CliqueFree.not_five hK5 hab hab' (A9_adj ha 8) (A9_adj ha 1) hbb'
    (B9_adj hb 8) (B9_adj hb 1) (B9_adj hb' 8) (B9_adj hb' 1)
    (complCycle_adj_add_add f i 8 1 (by decide) (by decide) (by decide))

private lemma not_adj_A9_add_two_of_neighbors (hK3P1 : G.IsInducedSubgraphFree k3PlusP1Graph)
    (hK5 : G.CliqueFree 5) (f : (cycleGraph 9)ᶜ ↪g G) {i : Fin 9} {a a' b b' : V}
    (ha : a ∈ A9 f i) (ha' : a' ∈ A9 f (i + 2)) (hb : b ∈ B9 f (i + 3))
    (hb' : b' ∈ B9 f (i + 8)) (hab : G.Adj a b) (ha'b' : G.Adj a' b') : ¬ G.Adj a a' :=
  fun haa' ↦ by
    rw [← add_zero i] at ha
    have hab' : G.Adj a b' := by
      by_contra h; exact not_k3P1_of_free hK3P1 (A9_adj ha 7) (A9_adj ha 0)
        (complCycle_adj_add_add f i 7 0 (by decide) (by decide) (by decide))
        h (fun h' ↦ B9_nadj hb' 7 h'.symm) (fun h' ↦ B9_nadj hb' 0 h'.symm)
    have ha'b : G.Adj a' b := by
      by_contra h; exact not_k3P1_of_free hK3P1 (B9_adj hb 5) (B9_adj hb 7)
        (complCycle_adj_add_add f i 5 7 (by decide) (by decide) (by decide))
        (fun h' ↦ h h'.symm) (fun h' ↦ A9_nadj ha' 5 h'.symm) (fun h' ↦ A9_nadj ha' 7 h'.symm)
    have hbb' : G.Adj b b' := by
      by_contra h; exact not_k3P1_of_free hK3P1 (B9_adj hb 7) (B9_adj hb 0)
        (complCycle_adj_add_add f i 7 0 (by decide) (by decide) (by decide))
        h (fun h' ↦ B9_nadj hb' 7 h'.symm) (fun h' ↦ B9_nadj hb' 0 h'.symm)
    exact CliqueFree.not_five hK5 haa' hab hab' (A9_adj ha 1)
      ha'b ha'b' (A9_adj ha' 1) hbb' (B9_adj hb 1) (B9_adj hb' 1)

private lemma not_both_adj_B9_A9_three (h2K2 : G.IsInducedSubgraphFree twoK2Graph)
    (hK3P1 : G.IsInducedSubgraphFree k3PlusP1Graph)
    (hC5 : G.IsInducedSubgraphFree (cycleGraph 5)) (hK5 : G.CliqueFree 5)
    (f : (cycleGraph 9)ᶜ ↪g G) (hAll : ∀ j : Fin 9, ∃ x ∈ A9 f j, ∃ y ∈ B9 f (j + 3), G.Adj x y)
    {i : Fin 9} {b a a' : V} (hb : b ∈ B9 f i) (ha : a ∈ A9 f (i + 3))
    (ha' : a' ∈ A9 f (i + 6)) (hba : G.Adj b a) (hba' : G.Adj b a') : False := by
  have hnaa' : ¬ G.Adj a a' := fun hadj ↦ not_k3P1_of_free hK3P1 hba hba' hadj
    (B9_nadj (show b ∈ B9 f (i + 0) by rwa [add_zero]) 0)
    (fun h ↦ A9_nadj ha 0 h) (fun h ↦ A9_nadj ha' 0 h)
  obtain ⟨x, hx, y, hy, hxy⟩ := hAll (i + 5)
  have hy8 : y ∈ B9 f (i + 8) := by rwa [add_assoc] at hy
  have hnxb : ¬ G.Adj x b := A9_B9_nadj_four_or_five hK5 f (j := i)
    (by left; rw [add_assoc, show (5 + 4 : Fin 9) = 0 from rfl, add_zero]) hx hb
  have hnay : ¬ G.Adj a y := A9_B9_nadj_four_or_five hK5 f (j := i + 8)
    (by right; rw [add_assoc, show (3 + 5 : Fin 9) = 8 from rfl]) ha hy8
  have hnby : ¬ G.Adj b y := fun h ↦
    B9_nadj_succ hK5 f hy8 (by rwa [add_assoc, show (8 + 1 : Fin 9) = 0 from rfl, add_zero]) h.symm
  have hna'x : ¬ G.Adj a' x := fun h ↦ A9_nadj_succ h2K2 f hx (by rwa [add_assoc]) h.symm
  have hax : G.Adj a x := by
    by_contra h; exact not_twoK2_of_free h2K2 hba.symm hxy h hnay (fun h' ↦ hnxb h'.symm) hnby
  have ha'y : G.Adj a' y := by
    by_contra h; exact not_twoK2_of_free h2K2 hba'.symm hxy hna'x h (fun h' ↦ hnxb h'.symm) hnby
  exact not_c5_of_free hC5 hba hax hxy ha'y.symm hba'.symm
    (fun h ↦ hnxb h.symm) hnby hnay hnaa' (fun h ↦ hna'x h.symm)

private lemma isIndepSet_window (h2K2 : G.IsInducedSubgraphFree twoK2Graph)
    (hK5 : G.CliqueFree 5) (f : (cycleGraph 9)ᶜ ↪g G) (j : Fin 9)
    {Q' A4 A5 A6 B0 B1 : Set V} (hQs : Q' ⊆ {f j, f (j + 1)})
    (hA4 : A4 ⊆ A9 f (j + 4)) (hA5 : A5 ⊆ A9 f (j + 5)) (hA6 : A6 ⊆ A9 f (j + 6))
    (hB0 : B0 ⊆ B9 f j) (hB1 : B1 ⊆ B9 f (j + 1))
    (h46 : ∀ a ∈ A4, ∀ a' ∈ A6, ¬ G.Adj a a') (h41 : ∀ a ∈ A4, ∀ b ∈ B1, ¬ G.Adj a b)
    (h60 : ∀ a ∈ A6, ∀ b ∈ B0, ¬ G.Adj a b) : G.IsIndepSet (Q' ∪ (A4 ∪ A5 ∪ A6) ∪ (B0 ∪ B1)) := by
  intro x hx y hy hne hadj
  have hQ : ∀ q₁ ∈ Q', ∀ q₂ ∈ Q', q₁ ≠ q₂ → ¬ G.Adj q₁ q₂ := fun q₁ h1 q₂ h2 hn ha ↦ by
    rcases hQs h1 with rfl | rfl <;> rcases hQs h2 with rfl | rfl
    · exact hn rfl
    · exact complCycle_nadj_add_one (by omega) f j ha
    · exact complCycle_nadj_add_one (by omega) f j ha.symm
    · exact hn rfl
  have s45 : j + 4 + 1 = j + 5 := by rw [add_assoc, show (4 + 1 : Fin 9) = 5 from rfl]
  have s56 : j + 5 + 1 = j + 6 := by rw [add_assoc, show (5 + 1 : Fin 9) = 6 from rfl]
  have hAA : ∀ a₁ ∈ A4 ∪ A5 ∪ A6, ∀ a₂ ∈ A4 ∪ A5 ∪ A6, ¬ G.Adj a₁ a₂ := fun _ ha₁ _ ha₂ h ↦ by
    rcases ha₁ with (ha₁ | ha₁) | ha₁ <;> rcases ha₂ with (ha₂ | ha₂) | ha₂
    · exact A9_nadj_self h2K2 f (hA4 ha₁) (hA4 ha₂) h
    · exact A9_nadj_succ h2K2 f (hA4 ha₁) (s45 ▸ hA5 ha₂) h
    · exact h46 _ ha₁ _ ha₂ h
    · exact A9_nadj_succ h2K2 f (hA4 ha₂) (s45 ▸ hA5 ha₁) h.symm
    · exact A9_nadj_self h2K2 f (hA5 ha₁) (hA5 ha₂) h
    · exact A9_nadj_succ h2K2 f (hA5 ha₁) (s56 ▸ hA6 ha₂) h
    · exact h46 _ ha₂ _ ha₁ h.symm
    · exact A9_nadj_succ h2K2 f (hA5 ha₂) (s56 ▸ hA6 ha₁) h.symm
    · exact A9_nadj_self h2K2 f (hA6 ha₁) (hA6 ha₂) h
  have hBB : ∀ b₁ ∈ B0 ∪ B1, ∀ b₂ ∈ B0 ∪ B1, ¬ G.Adj b₁ b₂ := fun _ hb₁ _ hb₂ h ↦ by
    rcases hb₁ with hb₁ | hb₁ <;> rcases hb₂ with hb₂ | hb₂
    · exact B9_nadj_self h2K2 f (hB0 hb₁) (hB0 hb₂) h
    · exact B9_nadj_succ hK5 f (hB0 hb₁) (hB1 hb₂) h
    · exact B9_nadj_succ hK5 f (hB0 hb₂) (hB1 hb₁) h.symm
    · exact B9_nadj_self h2K2 f (hB1 hb₁) (hB1 hb₂) h
  have hQA : ∀ q ∈ Q', ∀ a ∈ A4 ∪ A5 ∪ A6, ¬ G.Adj q a := fun _ hq _ ha h ↦ by
    rcases hQs hq with rfl | rfl <;> rcases ha with (ha | ha) | ha <;> first
      | exact A9_nadj (hA4 ha) 0 (by simpa using h.symm)
      | exact A9_nadj (hA5 ha) 0 (by simpa using h.symm)
      | exact A9_nadj (hA6 ha) 0 (by simpa using h.symm)
      | exact A9_nadj (hA4 ha) 1 h.symm | exact A9_nadj (hA5 ha) 1 h.symm
      | exact A9_nadj (hA6 ha) 1 h.symm
  have hQB : ∀ q ∈ Q', ∀ b ∈ B0 ∪ B1, ¬ G.Adj q b := fun _ hq _ hb h ↦ by
    rcases hQs hq with rfl | rfl <;> rcases hb with hb | hb <;> first
      | exact B9_nadj (show _ ∈ B9 f (j + 0) by simpa using hB0 hb) 0 (by simpa using h.symm)
      | exact B9_nadj (hB1 hb) 0 (by simpa using h.symm)
      | exact B9_nadj (show _ ∈ B9 f (j + 0) by simpa using hB0 hb) 1 h.symm
      | exact B9_nadj (hB1 hb) 1 h.symm
  have hAB : ∀ a ∈ A4 ∪ A5 ∪ A6, ∀ b ∈ B0 ∪ B1, ¬ G.Adj a b := fun _ ha _ hb h ↦ by
    rcases ha with (ha | ha) | ha <;> rcases hb with hb | hb
    · exact A9_B9_nadj_four_or_five hK5 f (j := j)
        (.inr (by rw [add_assoc, show (4 + 5 : Fin 9) = 0 from rfl, add_zero])) (hA4 ha) (hB0 hb) h
    · exact h41 _ ha _ hb h
    · exact A9_B9_nadj_four_or_five hK5 f (j := j)
        (.inl (by rw [add_assoc, show (5 + 4 : Fin 9) = 0 from rfl, add_zero])) (hA5 ha) (hB0 hb) h
    · exact A9_B9_nadj_four_or_five hK5 f (j := j + 1)
        (.inr (by rw [add_assoc, show (5 + 5 : Fin 9) = 1 from rfl])) (hA5 ha) (hB1 hb) h
    · exact h60 _ ha _ hb h
    · exact A9_B9_nadj_four_or_five hK5 f (j := j + 1)
        (.inl (by rw [add_assoc, show (6 + 4 : Fin 9) = 1 from rfl])) (hA6 ha) (hB1 hb) h
  rcases hx with (hx | hx) | hx <;> rcases hy with (hy | hy) | hy
  · exact hQ x hx y hy hne hadj
  · exact hQA x hx y hy hadj
  · exact hQB x hx y hy hadj
  · exact hQA y hy x hx hadj.symm
  · exact hAA x hx y hy hadj
  · exact hAB x hx y hy hadj
  · exact hQB y hy x hx hadj.symm
  · exact hAB y hy x hx hadj.symm
  · exact hBB x hx y hy hadj

private lemma colorable_of_QAB_cover (h2K2 : G.IsInducedSubgraphFree twoK2Graph)
    (hK3P1 : G.IsInducedSubgraphFree k3PlusP1Graph)
    (hC5 : G.IsInducedSubgraphFree (cycleGraph 5)) (hK5 : G.CliqueFree 5)
    (f : (cycleGraph 9)ᶜ ↪g G) (s : Fin 5 → Set V) (hind : ∀ c : Fin 5, G.IsIndepSet (s c))
    (hQ : ∀ j : Fin 9, ∃ c : Fin 5, f j ∈ s c)
    (hA : ∀ j : Fin 9, ∀ u ∈ A9 f j, ∃ c : Fin 5, u ∈ s c)
    (hB : ∀ j : Fin 9, ∀ u ∈ B9 f j, ∃ c : Fin 5, u ∈ s c) : G.Colorable 5 := by
  refine colorable_of_iso (induceUnivIso G).symm
    (colorable_induce_of_fin_partition s (fun u _ ↦ ?_) hind)
  by_cases hq : u ∈ Set.range f
  · obtain ⟨j, rfl⟩ := hq; exact hQ j
  · rcases mem_A9_or_B9_of_not_range h2K2 hK3P1 hC5 hK5 f hq with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact hA j u hj
    · exact hB j u hj

private def complCycleShift (f : (cycleGraph 9)ᶜ ↪g G) (i₀ : Fin 9) : (cycleGraph 9)ᶜ ↪g G :=
  complCycleGraphEmbedding (by omega) (fun j ↦ f (i₀ + j))
    (fun i j _ hne h1 h2 ↦ complCycle_adj_add_add f i₀ i j (sub_ne_zero.mpr hne.symm)
      (fun h ↦ h1 (by rw [eq_add_of_sub_eq h]; abel))
      (fun h ↦ h2 (by rw [← sub_eq_zero, show i - (j + 1) = -((j - i) + 1) by abel, h, neg_zero])))
    (fun i _ ↦ by
      rw [show i₀ + (i + 1) = (i₀ + i) + 1 by abel]
      exact complCycle_nadj_add_one (by omega) f (i₀ + i))

private def complCycleRev (f : (cycleGraph 9)ᶜ ↪g G) : (cycleGraph 9)ᶜ ↪g G :=
  complCycleGraphEmbedding (by omega) (fun j ↦ f (-j))
    (fun i j _ hne h1 h2 ↦ by
      simpa using complCycle_adj_add_add f 0 (-i) (-j)
        (fun h ↦ hne (neg_inj.mp (sub_eq_zero.mp h).symm))
        (fun h ↦ h2
          (by rw [← sub_eq_zero, show i - (j + 1) = (-j) - (-i) - 1 by abel, h, sub_self]))
        (fun h ↦ h1 (by rw [← sub_eq_zero, show j - (i + 1) = -((-j) - (-i) + 1) by abel, h,
          neg_zero])))
    (fun i _ hadj ↦ complCycle_nadj_add_one (by omega) f (-i - 1)
      (by rw [show -i - 1 + 1 = -i by abel, show -(i + 1) = -i - 1 by abel] at *; exact hadj.symm))

private lemma colorable_case1_zero (h2K2 : G.IsInducedSubgraphFree twoK2Graph)
    (hK3P1 : G.IsInducedSubgraphFree k3PlusP1Graph)
    (hC5 : G.IsInducedSubgraphFree (cycleGraph 5)) (hK5 : G.CliqueFree 5)
    (f : (cycleGraph 9)ᶜ ↪g G) (hAnti : IsAntiCompleteBetween G (A9 f 8) (B9 f 2)) :
    G.Colorable 5 := by
  classical
  let A2' := {a ∈ A9 f 1 | ∃ b ∈ B9 f 4, G.Adj a b}
  let A2'' := {a ∈ A9 f 1 | ∀ b ∈ B9 f 4, ¬ G.Adj a b}
  let A4' := {a ∈ A9 f 3 | ∃ b ∈ B9 f 0, G.Adj a b}
  let A4'' := {a ∈ A9 f 3 | ∀ b ∈ B9 f 0, ¬ G.Adj a b}
  let s1 := {f 0, f 1} ∪ (∅ ∪ A9 f 5 ∪ A9 f 6) ∪ (∅ ∪ B9 f 1)
  let s2 := {f 2, f 3} ∪ (∅ ∪ A9 f 7 ∪ A9 f 8) ∪ (B9 f 2 ∪ B9 f 3)
  let s3 := {f 4, f 5} ∪ (∅ ∪ A9 f 0 ∪ A2'') ∪ (B9 f 4 ∪ B9 f 5)
  let s4 := {f 8} ∪ (A4'' ∪ A9 f 4 ∪ ∅) ∪ (B9 f 8 ∪ B9 f 0)
  let s5 := {f 6, f 7} ∪ (A2' ∪ A9 f 2 ∪ A4') ∪ (B9 f 6 ∪ B9 f 7)
  have hs1 : G.IsIndepSet s1 := isIndepSet_window h2K2 hK5 f 0 Set.Subset.rfl (by simp)
    (by simp) Set.Subset.rfl (by simp) (by simp) (by simp) (by simp) (by simp)
  have hs2 : G.IsIndepSet s2 := isIndepSet_window h2K2 hK5 f 2 Set.Subset.rfl (by simp)
    Set.Subset.rfl Set.Subset.rfl Set.Subset.rfl Set.Subset.rfl (by simp) (by simp) hAnti
  have hs3 : G.IsIndepSet s3 := isIndepSet_window h2K2 hK5 f 4 Set.Subset.rfl (by simp)
    Set.Subset.rfl (fun _ h ↦ h.1) Set.Subset.rfl Set.Subset.rfl (by simp) (by simp)
    fun _ ha _ hb ↦ ha.2 _ hb
  have hs4 : G.IsIndepSet s4 := isIndepSet_window h2K2 hK5 f 8 (fun _ h ↦ .inl h)
    (fun _ h ↦ h.1) Set.Subset.rfl (by simp) Set.Subset.rfl Set.Subset.rfl (by simp)
    (fun _ ha _ hb ↦ ha.2 _ hb) (by simp)
  have hs5 : G.IsIndepSet s5 := isIndepSet_window h2K2 hK5 f 6 Set.Subset.rfl
    (fun _ h ↦ h.1) Set.Subset.rfl (fun _ h ↦ h.1) Set.Subset.rfl Set.Subset.rfl
    (fun _ ⟨ha1, _, hb4, hab4⟩ _ ⟨ha3, _, hb0, hab0⟩ ↦
      not_adj_A9_add_two_of_neighbors hK3P1 hK5 f (i := 1) ha1 ha3 hb4 hb0 hab4 hab0)
    (fun _ ⟨ha1, _, hb4, hab4⟩ _ hb7 hadj ↦
      not_both_adj_A9_B9_three h2K2 hK5 f (i := 1) ha1 hb4 hb7 hab4 hadj)
    (fun _ ⟨ha3, _, hb0, hab0⟩ _ hb6 hadj ↦
      not_both_adj_A9_B9_three h2K2 hK5 f (i := 3) ha3 hb6 hb0 hadj hab0)
  refine colorable_of_QAB_cover h2K2 hK3P1 hC5 hK5 f ![s1, s2, s3, s4, s5]
    (fun c ↦ by fin_cases c <;> assumption) (fun j ↦ ?_) (fun j u hu ↦ ?_) (fun j u hu ↦ ?_)
  · fin_cases j <;> first
      | exact ⟨0, .inl (.inl (.inl rfl))⟩ | exact ⟨0, .inl (.inl (.inr rfl))⟩
      | exact ⟨1, .inl (.inl (.inl rfl))⟩ | exact ⟨1, .inl (.inl (.inr rfl))⟩
      | exact ⟨2, .inl (.inl (.inl rfl))⟩ | exact ⟨2, .inl (.inl (.inr rfl))⟩
      | exact ⟨3, .inl (.inl rfl)⟩
      | exact ⟨4, .inl (.inl (.inl rfl))⟩ | exact ⟨4, .inl (.inl (.inr rfl))⟩
  · fin_cases j <;> first
      | exact ⟨0, .inl (.inr (.inl (.inr hu)))⟩ | exact ⟨0, .inl (.inr (.inr hu))⟩
      | exact ⟨1, .inl (.inr (.inl (.inr hu)))⟩ | exact ⟨1, .inl (.inr (.inr hu))⟩
      | exact ⟨2, .inl (.inr (.inl (.inr hu)))⟩ | exact ⟨3, .inl (.inr (.inl (.inr hu)))⟩
      | exact ⟨4, .inl (.inr (.inl (.inr hu)))⟩
      | by_cases he : ∃ b ∈ B9 f 4, G.Adj u b
        · exact ⟨4, .inl (.inr (.inl (.inl ⟨hu, he⟩)))⟩
        · exact ⟨2, .inl (.inr (.inr ⟨hu, fun b hb h ↦ he ⟨b, hb, h⟩⟩))⟩
      | by_cases he : ∃ b ∈ B9 f 0, G.Adj u b
        · exact ⟨4, .inl (.inr (.inr ⟨hu, he⟩))⟩
        · exact ⟨3, .inl (.inr (.inl (.inl ⟨hu, fun b hb h ↦ he ⟨b, hb, h⟩⟩)))⟩
  · fin_cases j <;> first
      | exact ⟨0, .inr (.inr hu)⟩ | exact ⟨1, .inr (.inl hu)⟩ | exact ⟨1, .inr (.inr hu)⟩
      | exact ⟨2, .inr (.inl hu)⟩ | exact ⟨2, .inr (.inr hu)⟩
      | exact ⟨3, .inr (.inl hu)⟩ | exact ⟨3, .inr (.inr hu)⟩
      | exact ⟨4, .inr (.inl hu)⟩ | exact ⟨4, .inr (.inr hu)⟩

private lemma colorable_case2 (h2K2 : G.IsInducedSubgraphFree twoK2Graph)
    (hK3P1 : G.IsInducedSubgraphFree k3PlusP1Graph)
    (hC5 : G.IsInducedSubgraphFree (cycleGraph 5)) (hK5 : G.CliqueFree 5)
    (f : (cycleGraph 9)ᶜ ↪g G)
    (hAll : ∀ j : Fin 9, ∃ x ∈ A9 f j, ∃ y ∈ B9 f (j + 3), G.Adj x y) : G.Colorable 5 := by
  classical
  let A7' := {a ∈ A9 f 6 | ∃ b ∈ B9 f 0, G.Adj a b}
  let A7'' := {a ∈ A9 f 6 | ∀ b ∈ B9 f 0, ¬ G.Adj a b}
  let A9' := {a ∈ A9 f 8 | ∃ b ∈ B9 f 5, G.Adj a b}
  let A9'' := {a ∈ A9 f 8 | ∀ b ∈ B9 f 5, ¬ G.Adj a b}
  let B8' := {b ∈ B9 f 7 | ∀ a ∈ A9 f 1, ¬ G.Adj b a}
  let B8'' := {b ∈ B9 f 7 | ∃ a ∈ A9 f 1, G.Adj b a}
  let s1 := {f 0, f 1} ∪ (∅ ∪ A9 f 5 ∪ A7'') ∪ (B9 f 0 ∪ B9 f 1)
  let s2 := {f 2, f 3} ∪ (A7' ∪ A9 f 7 ∪ A9') ∪ (B9 f 2 ∪ B9 f 3)
  let s3 := {f 4, f 5} ∪ (A9'' ∪ A9 f 0 ∪ ∅) ∪ (B9 f 4 ∪ B9 f 5)
  let s4 := {f 6, f 7} ∪ (A9 f 1 ∪ A9 f 2 ∪ ∅) ∪ (B9 f 6 ∪ B8')
  let s5 := {f 8} ∪ (∅ ∪ A9 f 3 ∪ A9 f 4) ∪ (B8'' ∪ B9 f 8)
  have hs1 : G.IsIndepSet s1 := isIndepSet_window h2K2 hK5 f 0 Set.Subset.rfl (by simp)
    Set.Subset.rfl (fun _ h ↦ h.1) Set.Subset.rfl Set.Subset.rfl (by simp) (by simp)
    fun _ ha _ hb ↦ ha.2 _ hb
  have hs2 : G.IsIndepSet s2 := isIndepSet_window h2K2 hK5 f 2 Set.Subset.rfl
    (fun _ h ↦ h.1) Set.Subset.rfl (fun _ h ↦ h.1) Set.Subset.rfl Set.Subset.rfl
    (fun _ ⟨ha6, _, hb0, hab0⟩ _ ⟨ha8, _, hb5, hab5⟩ ↦
      not_adj_A9_add_two_of_neighbors hK3P1 hK5 f (i := 6) ha6 ha8 hb0 hb5 hab0 hab5)
    (fun _ ⟨ha6, _, hb0, hab0⟩ _ hb3 hadj ↦
      not_both_adj_A9_B9_three h2K2 hK5 f (i := 6) ha6 hb0 hb3 hab0 hadj)
    (fun _ ⟨ha8, _, hb5, hab5⟩ _ hb2 hadj ↦
      not_both_adj_A9_B9_three h2K2 hK5 f (i := 8) ha8 hb2 hb5 hadj hab5)
  have hs3 : G.IsIndepSet s3 := isIndepSet_window h2K2 hK5 f 4 Set.Subset.rfl (fun _ h ↦ h.1)
    Set.Subset.rfl (by simp) Set.Subset.rfl Set.Subset.rfl (by simp)
    (fun _ ha _ hb ↦ ha.2 _ hb) (by simp)
  have hs4 : G.IsIndepSet s4 := isIndepSet_window h2K2 hK5 f 6 Set.Subset.rfl Set.Subset.rfl
    Set.Subset.rfl (by simp) Set.Subset.rfl (fun _ h ↦ h.1) (by simp)
    (fun _ ha _ hb hadj ↦ hb.2 _ ha hadj.symm) (by simp)
  have hs5 : G.IsIndepSet s5 := isIndepSet_window h2K2 hK5 f 7 (fun _ h ↦ .inr h) (by simp)
    Set.Subset.rfl Set.Subset.rfl (fun _ h ↦ h.1) Set.Subset.rfl (by simp) (by simp)
    fun _ ha4 _ ⟨hb7, _, ha1, hba1⟩ hadj ↦
      not_both_adj_B9_A9_three h2K2 hK3P1 hC5 hK5 f hAll (i := 7) hb7 ha1 ha4 hba1 hadj.symm
  refine colorable_of_QAB_cover h2K2 hK3P1 hC5 hK5 f ![s1, s2, s3, s4, s5]
    (fun c ↦ by fin_cases c <;> assumption) (fun j ↦ ?_) (fun j u hu ↦ ?_) (fun j u hu ↦ ?_)
  · fin_cases j <;> first
      | exact ⟨0, .inl (.inl (.inl rfl))⟩ | exact ⟨0, .inl (.inl (.inr rfl))⟩
      | exact ⟨1, .inl (.inl (.inl rfl))⟩ | exact ⟨1, .inl (.inl (.inr rfl))⟩
      | exact ⟨2, .inl (.inl (.inl rfl))⟩ | exact ⟨2, .inl (.inl (.inr rfl))⟩
      | exact ⟨3, .inl (.inl (.inl rfl))⟩ | exact ⟨3, .inl (.inl (.inr rfl))⟩
      | exact ⟨4, .inl (.inl rfl)⟩
  · fin_cases j <;> first
      | exact ⟨0, .inl (.inr (.inl (.inr hu)))⟩ | exact ⟨1, .inl (.inr (.inl (.inr hu)))⟩
      | exact ⟨2, .inl (.inr (.inl (.inr hu)))⟩ | exact ⟨3, .inl (.inr (.inl (.inl hu)))⟩
      | exact ⟨3, .inl (.inr (.inl (.inr hu)))⟩ | exact ⟨4, .inl (.inr (.inl (.inr hu)))⟩
      | exact ⟨4, .inl (.inr (.inr hu))⟩
      | by_cases he : ∃ b ∈ B9 f 0, G.Adj u b
        · exact ⟨1, .inl (.inr (.inl (.inl ⟨hu, he⟩)))⟩
        · exact ⟨0, .inl (.inr (.inr ⟨hu, fun b hb h ↦ he ⟨b, hb, h⟩⟩))⟩
      | by_cases he : ∃ b ∈ B9 f 5, G.Adj u b
        · exact ⟨1, .inl (.inr (.inr ⟨hu, he⟩))⟩
        · exact ⟨2, .inl (.inr (.inl (.inl ⟨hu, fun b hb h ↦ he ⟨b, hb, h⟩⟩)))⟩
  · fin_cases j <;> first
      | exact ⟨0, .inr (.inl hu)⟩ | exact ⟨0, .inr (.inr hu)⟩
      | exact ⟨1, .inr (.inl hu)⟩ | exact ⟨1, .inr (.inr hu)⟩
      | exact ⟨2, .inr (.inl hu)⟩ | exact ⟨2, .inr (.inr hu)⟩
      | exact ⟨3, .inr (.inl hu)⟩ | exact ⟨4, .inr (.inr hu)⟩
      | by_cases he : ∃ a ∈ A9 f 1, G.Adj u a
        · exact ⟨4, .inr (.inl ⟨hu, he⟩)⟩
        · exact ⟨3, .inr (.inr ⟨hu, fun a ha h ↦ he ⟨a, ha, h⟩⟩)⟩

/-- **Lemma**: Every `(2K_2, K_3 + K_1, C_5, K_5)`-free graph containing
an induced `\overline{C_9}` is `5`-colorable (under standard Lean axioms). -/
theorem colorable_five_of_twoK2_k3P1_c5_k5_hasC9Bar {G : SimpleGraph V}
    (h2K2 : G.IsInducedSubgraphFree twoK2Graph) (hK3P1 : G.IsInducedSubgraphFree k3PlusP1Graph)
    (hC5 : G.IsInducedSubgraphFree (cycleGraph 5)) (hK5 : G.CliqueFree 5)
    (hC9bar : Nonempty ((cycleGraph 9)ᶜ ↪g G)) : G.Colorable 5 := by
  obtain ⟨f⟩ := hC9bar
  by_cases hCase1 : ∃ i : Fin 9,
      IsAntiCompleteBetween G (A9 f i) (B9 f (i + 3)) ∨
      IsAntiCompleteBetween G (A9 f i) (B9 f (i - 3))
  · have hShift : ∀ (f₀ : (cycleGraph 9)ᶜ ↪g G) (i : Fin 9),
        IsAntiCompleteBetween G (A9 f₀ i) (B9 f₀ (i + 3)) → G.Colorable 5 := by
      intro f₀ i hAnti
      let f' := complCycleShift f₀ (i + 1)
      refine colorable_case1_zero h2K2 hK3P1 hC5 hK5 f' fun a ha b hb ↦ ?_
      have hr : ∀ u : V, u ∉ Set.range f' → u ∉ Set.range f₀ := fun u hu ⟨k, hk⟩ ↦
        hu ⟨k - (i + 1), by change f₀ (i + 1 + (k - (i + 1))) = u; rw [← hk]; congr 1; abel⟩
      refine hAnti ⟨hr a ha.1, fun k ↦ ?_⟩ ⟨hr b hb.1, fun k ↦ ?_⟩
      · have h := ha.2 k
        rwa [show f' (8 + k) = f₀ (i + k) by
          change f₀ (i + 1 + (8 + k)) = f₀ (i + k)
          rw [show (8 : Fin 9) = -1 from rfl]; congr 1; abel] at h
      · have h := hb.2 k
        rwa [show f' (2 + k) = f₀ (i + 3 + k) by
          change f₀ (i + 1 + (2 + k)) = f₀ (i + 3 + k)
          rw [show (2 : Fin 9) = 3 - 1 from rfl]; congr 1; abel] at h
    rcases hCase1 with ⟨i, hAnti | hAnti⟩
    · exact hShift f i hAnti
    · let f' := complCycleRev f
      refine hShift f' (-i) fun a ha b hb ↦ ?_
      have hr : ∀ u : V, u ∉ Set.range f' → u ∉ Set.range f := fun u hu ⟨k, hk⟩ ↦
        hu ⟨-k, by change f (-(-k)) = u; rwa [neg_neg]⟩
      refine hAnti ⟨hr a ha.1, fun k ↦ ?_⟩ ⟨hr b hb.1, fun k ↦ ?_⟩
      · have h := ha.2 (-k)
        rw [show f' (-i + -k) = f (i + k) by change f (-(-i + -k)) = f (i + k); congr 1; abel] at h
        rw [h]; fin_cases k <;> decide
      · have h := hb.2 (-k)
        rw [show f' (-i + 3 + -k) = f (i - 3 + k) by
          change f (-(-i + 3 + -k)) = f (i - 3 + k); congr 1; abel] at h
        rw [h]; fin_cases k <;> decide
  · push Not at hCase1
    exact colorable_case2 h2K2 hK3P1 hC5 hK5 f fun j ↦ by
      by_contra! hnone; exact (hCase1 j).1 fun a ha b hb hadj ↦ hnone a ha b hb hadj

/-- Convenience corollary of `colorable_five_of_twoK2_k3P1_c5_k5_hasC9Bar` from
`IsReducedP5KiteFree G`. -/
theorem colorable_five_of_isReducedP5KiteFree_of_c5Free_of_cliqueFree_five_of_hasC9Bar
    {G : SimpleGraph V} (hG : IsReducedP5KiteFree G)
    (hC5 : G.IsInducedSubgraphFree (cycleGraph 5))
    (hK5 : G.CliqueFree 5) (hC9bar : Nonempty ((cycleGraph 9)ᶜ ↪g G)) : G.Colorable 5 :=
  colorable_five_of_twoK2_k3P1_c5_k5_hasC9Bar hG.twoK2 hG.k3PlusP1 hC5 hK5 hC9bar

end C9BarCase

end Papers.arxiv_2204_08631
