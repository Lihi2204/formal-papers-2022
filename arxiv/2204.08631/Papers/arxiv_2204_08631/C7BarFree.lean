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

public import Papers.arxiv_2204_08631.C9BarFree
public import Papers.arxiv_2204_08631.OmegaPlusTwo

import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# $\overline{C_9}$-Free and $C_5$-Free Cases (`thm:c7bar`, `thm:c5k5-free`, `thm:c5-free`)

This module formalizes Lemmas `\label{thm:c7bar}`, and
`\label{thm:c5-free}` of `arXiv:2204.08631v1` (*Coloring ($P_5$, kite)-free graphs*,
Huang–Ju–Karthick):

- Every finite `(2K_2, K_3 + K_1, C_5, K_5, \overline{C_9})`-free graph is `5`-colorable
  (`\label{thm:c7bar}`, via `IsBerge.colorable_cliqueNum` in the
  `(\overline{C_7} \vee K_1)`-free case, and structural decomposition otherwise).
- Every finite `(2K_2, K_3 + K_1, C_5, K_5)`-free graph is `5`-colorable.
- Every finite `(2K_2, K_3 + K_1, C_5, K_6)`-free graph is `7`-colorable.

## Main declarations

- `Papers.arxiv_2204_08631.colorable_five_of_twoK2_k3P1_c5_k5_c9BarFree`
- `colorable_five_of_isReducedP5KiteFree_of_c5Free_of_cliqueFree_five_of_c9BarFree`
- `Papers.arxiv_2204_08631.colorable_five_of_twoK2_k3P1_c5_k5`
- `Papers.arxiv_2204_08631.colorable_seven_of_twoK2_k3P1_c5_k6`
- `Papers.arxiv_2204_08631.colorable_seven_of_isReducedP5KiteFree_of_c5Free_of_cliqueFree_six`

## Source correspondence

- `main.tex`, Section 2 (`\label{thm:c5-free}`, and `\label{thm:c7bar}`, ll. 263–284, 415–536).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_08631

open SimpleGraph

section C7BarK1FreeCase

variable {V : Type*} {G : SimpleGraph V}

private lemma isInducedSubgraphFree_c5PlusK1_of_c5
    (hC5 : G.IsInducedSubgraphFree (cycleGraph 5)) :
    G.IsInducedSubgraphFree c5PlusK1Graph := by
  rw [isInducedSubgraphFree_iff]; refine ⟨fun f ↦ ?_⟩
  exact ((isInducedSubgraphFree_iff _ _).mp hC5).false
    { toFun := fun i ↦ f (.inl i)
      inj' := fun i j h ↦ Sum.inl.inj (f.injective h)
      map_rel_iff' := fun {i j} ↦ by
        change G.Adj (f (.inl i)) (f (.inl j)) ↔ (cycleGraph 5).Adj i j
        rw [f.map_rel_iff, c5PlusK1Graph_adj_inl] }

private lemma neighbor_union_nonNeighbor (G : SimpleGraph V) (v u : V) :
    u ∈ G.neighborSet v ∨ u ∈ insert v (nonNeighborSet G v) := by
  by_cases huv : u = v
  · subst huv; exact .inr (Set.mem_insert _ _)
  · by_cases hadj : G.Adj v u
    · exact .inl hadj
    · exact .inr (Set.mem_insert_of_mem _ ⟨huv, hadj⟩)

private lemma not_cycleGraph_adj_of_val_gap {n a b : ℕ} (ha : a < n) (hb : b < n)
    (hab : a + 2 ≤ b) (hbn : b + 2 ≤ n + a) : ¬ (cycleGraph n).Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
  intro h; have : NeZero n := ⟨by omega⟩
  have h1 : (1 : Fin n).val = 1 := by
    change (1 % n : ℕ) = 1; exact Nat.mod_eq_of_lt (by omega)
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h with h' | h' <;>
    have hv := congrArg Fin.val h' <;> rw [Fin.val_add, h1] at hv
  · change b = (a + 1) % n at hv; rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
  · change a = (b + 1) % n at hv
    by_cases hbn1 : b + 1 < n
    · rw [Nat.mod_eq_of_lt hbn1] at hv; omega
    · have hbn_eq : b + 1 = n := by omega
      rw [hbn_eq, Nat.mod_self] at hv; omega

private lemma complCycle_adj_of_val_gap {n : ℕ} {W : Type*} {H : SimpleGraph W}
    (f : (cycleGraph n)ᶜ ↪g H) (a b : ℕ) (ha : a < n) (hb : b < n)
    (hab : a + 2 ≤ b) (hbn : b + 2 ≤ n + a) : H.Adj (f ⟨a, ha⟩) (f ⟨b, hb⟩) :=
  f.map_rel_iff.mpr ⟨fun heq ↦ by have := congrArg Fin.val heq; simp at this; omega,
    not_cycleGraph_adj_of_val_gap ha hb hab hbn⟩

private lemma colorable_five_of_c7BarK1Free [Finite V]
    (h2K2 : G.IsInducedSubgraphFree twoK2Graph) (hK3P1 : G.IsInducedSubgraphFree k3PlusP1Graph)
    (hC5 : G.IsInducedSubgraphFree (cycleGraph 5)) (hK5 : G.CliqueFree 5)
    (hC9bar : G.IsInducedSubgraphFree (cycleGraph 9)ᶜ)
    (hC7barK1 : G.IsInducedSubgraphFree ((cycleGraph 7)ᶜ.join (⊤ : SimpleGraph Unit))) :
    G.Colorable 5 := by
  classical
  by_cases hEmpty : IsEmpty V
  · exact (Colorable.of_isEmpty (0 : ℕ)).mono (by omega)
  · rw [not_isEmpty_iff] at hEmpty; obtain ⟨v⟩ := hEmpty
    let N := G.neighborSet v; let H := G.induce N
    have hK4 : H.CliqueFree 4 := cliqueFree_pred_induce_neighborSet (by omega) hK5 v
    have hBerge : PaperLib.SimpleGraph.IsBerge H := by
      refine ⟨?_, ?_⟩
      · rintro ⟨n, hodd, hn, ⟨e⟩⟩
        let e' : cycleGraph n ↪g G := (Embedding.induce N).comp e
        rcases eq_or_lt_of_le hn with rfl | hgt
        · exact ((isInducedSubgraphFree_iff _ _).mp hC5).false e'
        · have hn7 : 7 ≤ n := by rcases hodd with ⟨k, hk⟩; omega
          have : NeZero n := ⟨by omega⟩
          have h1v : (1 : Fin n).val = 1 := by
            change (1 % n : ℕ) = 1; exact Nat.mod_eq_of_lt (by omega)
          have hadj : ∀ a : ℕ, (ha0 : a < n) → (ha1 : a + 1 < n) →
              G.Adj (e' ⟨a, ha0⟩) (e' ⟨a + 1, ha1⟩) := fun a ha0 ha1 ↦ e'.map_rel_iff.mpr (by
            have h := TauCeti.cycleGraph_adj_add_one (m := n) (by omega) ⟨a, ha0⟩
            rwa [show (⟨a, ha0⟩ : Fin n) + 1 = ⟨a + 1, ha1⟩ from
              Fin.ext (by rw [Fin.val_add, h1v, Nat.mod_eq_of_lt ha1])] at h)
          have hna : ∀ a b : ℕ, (ha : a < n) → (hb : b < n) → a + 2 ≤ b → b + 2 ≤ n + a →
              ¬ G.Adj (e' ⟨a, ha⟩) (e' ⟨b, hb⟩) := fun a b ha hb hab hbn h ↦
            not_cycleGraph_adj_of_val_gap ha hb hab hbn (e'.map_rel_iff.mp h)
          exact ((isInducedSubgraphFree_iff _ _).mp h2K2).false (twoK2GraphEmbedding
            (hadj 0 (by omega) (by omega)) (hadj 3 (by omega) (by omega))
            (hna 0 3 (by omega) (by omega) (by omega) (by omega))
            (hna 0 4 (by omega) (by omega) (by omega) (by omega))
            (hna 1 3 (by omega) (by omega) (by omega) (by omega))
            (hna 1 4 (by omega) (by omega) (by omega) (by omega)))
      · rintro ⟨n, hodd, hn, ⟨e⟩⟩
        let eH : (cycleGraph n)ᶜ ↪g H := compl_compl H ▸ Embedding.complEquiv e
        let eG : (cycleGraph n)ᶜ ↪g G := (Embedding.induce N).comp eH
        have hlt : n = 5 ∨ n = 7 ∨ n = 9 ∨ 11 ≤ n := by rcases hodd with ⟨k, hk⟩; omega
        rcases hlt with rfl | rfl | rfl | hn11
        · exact ((isInducedSubgraphFree_iff _ _).mp hC5).false
            (eG.comp cycleGraphFiveIsoCompl.toEmbedding)
        · let emb : ((cycleGraph 7)ᶜ.join (⊤ : SimpleGraph Unit)) ↪g G :=
            { toFun := Sum.elim eG (fun _ ↦ v)
              inj' := fun x y hxy ↦ by
                rcases x with x | x <;> rcases y with y | y
                · exact congrArg Sum.inl (eG.injective hxy)
                · change eG x = v at hxy
                  have h : G.Adj v (eG x) := (eH x).2
                  rw [hxy] at h; exact absurd h (G.loopless.irrefl v)
                · change v = eG y at hxy
                  have h : G.Adj v (eG y) := (eH y).2
                  rw [← hxy] at h; exact absurd h (G.loopless.irrefl v)
                · rfl
              map_rel_iff' := fun {x y} ↦ by
                rcases x with x | x <;> rcases y with y | y
                · change G.Adj (eG x) (eG y) ↔ _
                  rw [SimpleGraph.join_adj_inl, eG.map_rel_iff]
                · change G.Adj (eG x) v ↔ _; exact ⟨fun _ ↦ by simp, fun _ ↦ (eH x).2.symm⟩
                · change G.Adj v (eG y) ↔ _; exact ⟨fun _ ↦ by simp, fun _ ↦ (eH y).2⟩
                · change G.Adj v v ↔ _; simp }
          exact ((isInducedSubgraphFree_iff _ _).mp hC7barK1).false emb
        · exact ((isInducedSubgraphFree_iff _ _).mp hC9bar).false eG
        · exact CliqueFree.not_four hK4
            (complCycle_adj_of_val_gap eH 0 2 (by omega) (by omega) (by omega) (by omega))
            (complCycle_adj_of_val_gap eH 0 4 (by omega) (by omega) (by omega) (by omega))
            (complCycle_adj_of_val_gap eH 0 6 (by omega) (by omega) (by omega) (by omega))
            (complCycle_adj_of_val_gap eH 2 4 (by omega) (by omega) (by omega) (by omega))
            (complCycle_adj_of_val_gap eH 2 6 (by omega) (by omega) (by omega) (by omega))
            (complCycle_adj_of_val_gap eH 4 6 (by omega) (by omega) (by omega) (by omega))
    have hω_le : H.cliqueNum ≤ 3 := by
      obtain ⟨s, hs⟩ := H.exists_isNClique_cliqueNum; by_contra! hgt
      obtain ⟨t, hts, hcard⟩ := Finset.exists_subset_card_eq (by rw [hs.2]; omega : 4 ≤ s.card)
      exact hK4 t ⟨fun a ha b hb hab ↦ hs.1 (hts ha) (hts hb) hab, hcard⟩
    have hRed : IsReducedP5KiteFree G := (isReducedP5KiteFree_iff G).mpr
      ⟨h2K2, hK3P1, isInducedSubgraphFree_c5PlusK1_of_c5 hC5⟩
    exact colorable_of_union_induce (neighbor_union_nonNeighbor G v)
      (hBerge.colorable_cliqueNum.mono hω_le) (colorable_two_induce_insert_nonNeighborSet hRed v)

end C7BarK1FreeCase

section C7BarStructure

variable {V : Type*} {G : SimpleGraph V}

private lemma not_twoK2_of_free7 (h2K2 : G.IsInducedSubgraphFree twoK2Graph)
    {v₀ v₁ v₂ v₃ : V} (h01 : G.Adj v₀ v₁) (h23 : G.Adj v₂ v₃) (h02 : ¬ G.Adj v₀ v₂)
    (h03 : ¬ G.Adj v₀ v₃) (h12 : ¬ G.Adj v₁ v₂) (h13 : ¬ G.Adj v₁ v₃) : False :=
  ((isInducedSubgraphFree_iff _ _).mp h2K2).false (twoK2GraphEmbedding h01 h23 h02 h03 h12 h13)

private lemma not_k3P1_of_free7 (hK3P1 : G.IsInducedSubgraphFree k3PlusP1Graph)
    {v₀ v₁ v₂ v₃ : V} (h01 : G.Adj v₀ v₁) (h02 : G.Adj v₀ v₂) (h12 : G.Adj v₁ v₂)
    (h03 : ¬ G.Adj v₀ v₃) (h13 : ¬ G.Adj v₁ v₃) (h23 : ¬ G.Adj v₂ v₃) : False :=
  ((isInducedSubgraphFree_iff _ _).mp hK3P1).false
    (k3PlusP1GraphEmbedding h01 h02 h12 h03 h13 h23)

private lemma ca7 (f : (cycleGraph 7)ᶜ ↪g G) (i a b : Fin 7) (h0 : b - a ≠ 0 := by decide)
    (h1 : b - a ≠ 1 := by decide) (h2 : (b - a) + 1 ≠ 0 := by decide) :
    G.Adj (f (i + a)) (f (i + b)) := complCycle_adj_add_add f i a b h0 h1 h2

private lemma cna7 (f : (cycleGraph 7)ᶜ ↪g G) (i a b : Fin 7)
    (h : b - a = 1 ∨ a - b = 1 := by decide) : ¬ G.Adj (f (i + a)) (f (i + b)) :=
  complCycle_nadj_add_add (by omega) f i a b h

private def maskA7 (k : Fin 7) : Bool := k == 6 || k == 0 || k == 1
private def maskB7 (k : Fin 7) : Bool := k == 2 || k == 3 || k == 4 || k == 5
private def maskD7 (k : Fin 7) : Bool := k == 0 || k == 1 || k == 2 || k == 5 || k == 6

private lemma maskA7_neg (k : Fin 7) : maskA7 (-k) = maskA7 k := by fin_cases k <;> decide
private lemma maskD7_neg (k : Fin 7) : maskD7 (-k) = maskD7 k := by fin_cases k <;> decide

private def part7 (m : Fin 7 → Bool) (f : (cycleGraph 7)ᶜ ↪g G) (i : Fin 7) : Set V :=
  {u | u ∉ Set.range f ∧ ∀ k : Fin 7, G.Adj u (f (i + k)) ↔ m k = true}

private abbrev A7 (f : (cycleGraph 7)ᶜ ↪g G) (i : Fin 7) : Set V := part7 maskA7 f i
private abbrev B7 (f : (cycleGraph 7)ᶜ ↪g G) (i : Fin 7) : Set V := part7 maskB7 f i
private abbrev D7 (f : (cycleGraph 7)ᶜ ↪g G) (i : Fin 7) : Set V := part7 maskD7 f i

private def W7 (f : (cycleGraph 7)ᶜ ↪g G) : Set V :=
  {u | u ∉ Set.range f ∧ ∀ k : Fin 7, G.Adj u (f k)}

private lemma part7_adj {m : Fin 7 → Bool} {f : (cycleGraph 7)ᶜ ↪g G} {i a : Fin 7} {u : V}
    (hu : u ∈ part7 m f (i + a)) (b : Fin 7) (hk : m (b - a) = true := by decide) :
    G.Adj u (f (i + b)) := by
  have h := (hu.2 (b - a)).mpr hk; rwa [show i + a + (b - a) = i + b by abel] at h

private lemma part7_nadj {m : Fin 7 → Bool} {f : (cycleGraph 7)ᶜ ↪g G} {i a : Fin 7} {u : V}
    (hu : u ∈ part7 m f (i + a)) (b : Fin 7) (h : G.Adj u (f (i + b)))
    (hk : m (b - a) = false := by decide) : False := by
  rw [show i + b = (i + a) + (b - a) by abel] at h
  exact absurd ((hu.2 (b - a)).mp h) (by simp [hk])

private lemma part7_adj_at {m : Fin 7 → Bool} {f : (cycleGraph 7)ᶜ ↪g G} {i : Fin 7} {u : V}
    (hu : u ∈ part7 m f i) (b : Fin 7) (hk : m (b - i) = true := by decide) :
    G.Adj u (f b) := by
  have h := (hu.2 (b - i)).mpr hk; rwa [add_sub_cancel] at h

private lemma part7_nadj_at {m : Fin 7 → Bool} {f : (cycleGraph 7)ᶜ ↪g G} {i b : Fin 7} {u : V}
    (hu : u ∈ part7 m f i) (h : G.Adj u (f b)) (hk : m (b - i) = false := by decide) :
    False := by
  rw [show b = i + (b - i) by abel] at h
  exact absurd ((hu.2 (b - i)).mp h) (by simp [hk])

private lemma W7_adj {f : (cycleGraph 7)ᶜ ↪g G} {u : V} (hu : u ∈ W7 f) (i b : Fin 7) :
    G.Adj u (f (i + b)) := hu.2 (i + b)

private def allBits7 : ℕ → (ℕ → Bool) → ℕ → Bool
  | 0, f, acc => f acc
  | d + 1, f, acc => allBits7 d f (2 * acc) && allBits7 d f (2 * acc + 1)

private lemma allBits7_true : ∀ d f acc, allBits7 d f acc = true →
    ∀ k, acc * 2 ^ d ≤ k → k < (acc + 1) * 2 ^ d → f k = true
  | 0, _, acc, h, k, hk1, hk2 => by obtain rfl : k = acc := (by simp at hk1 hk2; omega); exact h
  | d + 1, f, acc, h, k, hk1, hk2 => by
    simp only [allBits7, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge k ((2 * acc + 1) * 2 ^ d) with hlt | hge
    · exact allBits7_true d f (2 * acc) h.1 k (by ring_nf at hk1 ⊢; omega) hlt
    · exact allBits7_true d f (2 * acc + 1) h.2 k hge (by ring_nf at hk2 ⊢; omega)

private def encode7 (b : Fin 7 → Bool) : ℕ :=
  (b 0).toNat + 2 * ((b 1).toNat + 2 * ((b 2).toNat + 2 * ((b 3).toNat + 2 *
  ((b 4).toNat + 2 * ((b 5).toNat + 2 * (b 6).toNat)))))

private lemma encode7_lt (b : Fin 7 → Bool) : encode7 b < 128 := by
  have hle : ∀ k, (b k).toNat ≤ 1 := fun k ↦ by cases b k <;> decide
  have := hle 0; have := hle 1; have := hle 2; have := hle 3
  have := hle 4; have := hle 5; have := hle 6; simp only [encode7]; omega

private lemma testBit_encode7 (b : Fin 7 → Bool) (k : Fin 7) :
    Nat.testBit (encode7 b) k.val = b k := by
  have hs : ∀ (x : Bool) (n m : ℕ), Nat.testBit (x.toNat + 2 * n) (m + 1) = Nat.testBit n m :=
    fun x n m ↦ by cases x <;> simp [Nat.testBit_succ, Nat.add_div]
  have h0 : ∀ x : Bool, decide (x.toNat % 2 = 1) = x := by decide
  fin_cases k <;> simp [encode7, hs, h0]

private lemma fin7_testBit_mod (p : Fin 7 → Bool) {x : ℕ} (hx : x < 7) :
    Nat.testBit (encode7 p) (x % 7) = true → p ⟨x, hx⟩ = true := fun h ↦ by
  rw [← testBit_encode7 p ⟨x, hx⟩]; simpa [Nat.mod_eq_of_lt hx] using h

private def checkMask7 (m : ℕ) : Bool :=
  let p (k : ℕ) : Bool := Nat.testBit m (k % 7); let r := List.range 7
  !(r.all fun i ↦ p i || p (i + 2) || p (i + 5)) ||
  !(r.all fun i ↦ !p i || p (i + 1) || p (i + 6)) ||
  !(r.all fun i ↦ !p i || !p (i + 1) || p (i + 2) || p (i + 6)) ||
  !(r.all fun i ↦ p i || !p (i + 1) || !p (i + 6)) ||
  (r.any fun i ↦ r.all fun k ↦ p (i + k) == maskA7 (Fin.ofNat 7 k)) ||
  (r.any fun i ↦ r.all fun k ↦ p (i + k) == maskB7 (Fin.ofNat 7 k)) ||
  (r.any fun i ↦ r.all fun k ↦ p (i + k) == maskD7 (Fin.ofNat 7 k)) ||
  (r.all fun k ↦ p k)

private lemma checkMask7_all : allBits7 7 checkMask7 0 = true := by decide

private lemma mem_A7_B7_D7_or_W7_of_not_range
    (h2K2 : G.IsInducedSubgraphFree twoK2Graph) (hK3P1 : G.IsInducedSubgraphFree k3PlusP1Graph)
    (hC5 : G.IsInducedSubgraphFree (cycleGraph 5))
    (f : (cycleGraph 7)ᶜ ↪g G) {u : V} (hu : u ∉ Set.range f) :
    (∃ i : Fin 7, u ∈ A7 f i) ∨ (∃ i : Fin 7, u ∈ B7 f i) ∨
      (∃ i : Fin 7, u ∈ D7 f i) ∨ u ∈ W7 f := by
  classical
  let b : Fin 7 → Bool := fun k ↦ decide (G.Adj u (f k))
  let m := encode7 b
  have hbit : ∀ (a c : ℕ) (ha : a < 7),
      Nat.testBit m ((a + c) % 7) = true ↔ G.Adj u (f (⟨a, ha⟩ + Fin.ofNat 7 c)) :=
    fun a c ha ↦ by
      have heq : (⟨(a + c) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = ⟨a, ha⟩ + Fin.ofNat 7 c :=
        Fin.ext (by simp [Fin.val_add])
      have h := testBit_encode7 b ⟨(a + c) % 7, Nat.mod_lt _ (by omega)⟩
      simp only [heq] at h; dsimp only [m]; rw [h]; simp [b]
  have hf0 : ∀ i (hi : i < 7), Nat.testBit m (i % 7) = true ↔ G.Adj u (f ⟨i, hi⟩) :=
    fun i hi ↦ by simpa using hbit i 0 hi
  have hc1 : ∀ x : Fin 7, x + Fin.ofNat 7 1 = x + 1 := fun _ ↦ rfl
  have hc2 : ∀ x : Fin 7, x + Fin.ofNat 7 2 = x + 2 := fun _ ↦ rfl
  have hs1 : ∀ x : Fin 7, x + Fin.ofNat 7 6 = x - 1 := fun x ↦ by rw [sub_eq_add_neg]; rfl
  have hs2 : ∀ x : Fin 7, x + Fin.ofNat 7 5 = x - 2 := fun x ↦ by rw [sub_eq_add_neg]; rfl
  have hchk := allBits7_true 7 checkMask7 0 checkMask7_all m (Nat.zero_le _)
    (by simpa using encode7_lt b)
  simp only [checkMask7, Bool.or_eq_true, Bool.not_eq_true'] at hchk
  have h1 : ((List.range 7).all fun i ↦ Nat.testBit m (i % 7) || Nat.testBit m ((i + 2) % 7) ||
      Nat.testBit m ((i + 5) % 7)) = true := List.all_eq_true.mpr fun i hi ↦ by
    have hi7 := List.mem_range.mp hi
    simp only [Bool.or_eq_true, hf0 i hi7, hbit i 2 hi7, hbit i 5 hi7, hc2, hs2]
    rcases complCycle_prop_i (by omega) hK3P1 f u ⟨i, hi7⟩ with h | h | h <;>
      [exact .inl (.inl h); exact .inl (.inr h); exact .inr h]
  have h2 : ((List.range 7).all fun i ↦ !Nat.testBit m (i % 7) || Nat.testBit m ((i + 1) % 7) ||
      Nat.testBit m ((i + 6) % 7)) = true := List.all_eq_true.mpr fun i hi ↦ by
    have hi7 := List.mem_range.mp hi
    by_cases ha : Nat.testBit m (i % 7) = true
    · simp only [Bool.or_eq_true, hbit i 1 hi7, hbit i 6 hi7, hc1, hs1]
      exact (complCycle_prop_ii (by omega) h2K2 f u ⟨i, hi7⟩ ((hf0 i hi7).mp ha)).elim
        (.inl ∘ .inr) .inr
    · simp [ha]
  have h3 : ((List.range 7).all fun i ↦ !Nat.testBit m (i % 7) ||
      !Nat.testBit m ((i + 1) % 7) || Nat.testBit m ((i + 2) % 7) ||
      Nat.testBit m ((i + 6) % 7)) = true := List.all_eq_true.mpr fun i hi ↦ by
    have hi7 := List.mem_range.mp hi
    by_cases ha0 : Nat.testBit m (i % 7) = true
    · by_cases ha1 : Nat.testBit m ((i + 1) % 7) = true
      · simp only [Bool.or_eq_true, hbit i 2 hi7, hbit i 6 hi7, hc2, hs1]
        have ha1' : G.Adj u (f (⟨i, hi7⟩ + 1)) := (hbit i 1 hi7).mp ha1
        exact (complCycle_prop_iii (by omega) hC5 f u ⟨i, hi7⟩ ((hf0 i hi7).mp ha0) ha1').elim
          (.inl ∘ .inr) .inr
      · simp [ha1]
    · simp [ha0]
  have h4 : ((List.range 7).all fun i ↦ Nat.testBit m (i % 7) || !Nat.testBit m ((i + 1) % 7) ||
      !Nat.testBit m ((i + 6) % 7)) = true := List.all_eq_true.mpr fun i hi ↦ by
    have hi7 := List.mem_range.mp hi
    by_cases ha0 : Nat.testBit m (i % 7) = true
    · simp [ha0]
    · simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
      rcases complCycle_prop_iv (by omega) hK3P1 f u ⟨i, hi7⟩ (by rwa [← hf0 i hi7]) with h | h
      · exact .inl (.inr fun h' ↦ h (by have h'' := (hbit i 1 hi7).mp h'; rwa [hc1] at h''))
      · exact .inr fun h' ↦ h (by have h'' := (hbit i 6 hi7).mp h'; rwa [hs1] at h'')
  simp only [h1, h2, h3, h4, Bool.true_eq_false, false_or, List.any_eq_true, List.all_eq_true,
    List.mem_range] at hchk
  have mkPart : ∀ (mask : Fin 7 → Bool),
      (∃ i < 7, ∀ k < 7, Nat.testBit m ((i + k) % 7) == mask (Fin.ofNat 7 k)) →
      ∃ i : Fin 7, u ∈ part7 mask f i := fun mask ⟨i, hi, hp⟩ ↦ ⟨⟨i, hi⟩, hu, fun k ↦ by
    have hpk := hp k.val k.isLt; simp only [beq_iff_eq] at hpk
    rw [← show Fin.ofNat 7 k.val = k from Fin.ext (by simp), ← hbit i k.val hi, hpk]⟩
  rcases hchk with ((hA | hB) | hD) | hp
  · exact .inl (mkPart maskA7 hA)
  · exact .inr (.inl (mkPart maskB7 hB))
  · exact .inr (.inr (.inl (mkPart maskD7 hD)))
  · exact .inr (.inr (.inr ⟨hu, fun k ↦
      (hf0 k.val k.isLt).mp (by simpa [Nat.mod_eq_of_lt k.isLt] using hp k.val k.isLt)⟩))

private lemma W7_A7_adj (hK3P1 : G.IsInducedSubgraphFree k3PlusP1Graph) (f : (cycleGraph 7)ᶜ ↪g G)
    {i : Fin 7} {x a : V} (hx : x ∈ W7 f) (ha : a ∈ A7 f i) : G.Adj x a := by
  rw [← add_zero i] at ha; by_contra h
  exact not_k3P1_of_free7 hK3P1 (W7_adj hx i 5) (W7_adj hx i 2) (ca7 f i 5 2)
    h (fun h' ↦ part7_nadj ha 5 h'.symm) (fun h' ↦ part7_nadj ha 2 h'.symm)

private lemma W7_B7_adj (hK3P1 : G.IsInducedSubgraphFree k3PlusP1Graph) (f : (cycleGraph 7)ᶜ ↪g G)
    {i : Fin 7} {x b : V} (hx : x ∈ W7 f) (hb : b ∈ B7 f i) : G.Adj x b := by
  rw [← add_zero i] at hb; by_contra h
  exact not_k3P1_of_free7 hK3P1 (W7_adj hx i 6) (W7_adj hx i 1) (ca7 f i 6 1)
    h (fun h' ↦ part7_nadj hb 6 h'.symm) (fun h' ↦ part7_nadj hb 1 h'.symm)

private lemma W7_D7_nadj (hK5 : G.CliqueFree 5) (f : (cycleGraph 7)ᶜ ↪g G) {i : Fin 7}
    {x d : V} (hx : x ∈ W7 f) (hd : d ∈ D7 f i) : ¬ G.Adj x d := fun hadj ↦ by
  rw [← add_zero i] at hd
  exact CliqueFree.not_five hK5 hadj (W7_adj hx i 5) (W7_adj hx i 0) (W7_adj hx i 2)
    (part7_adj hd 5) (part7_adj hd 0) (part7_adj hd 2)
    (ca7 f i 5 0) (ca7 f i 5 2) (ca7 f i 0 2)

private lemma D7_cliqueFree_three (hK3P1 : G.IsInducedSubgraphFree k3PlusP1Graph)
    (hK5 : G.CliqueFree 5) (f : (cycleGraph 7)ᶜ ↪g G) {w : V} (hw : w ∈ W7 f) {i j k : Fin 7}
    {x y z : V} (hx : x ∈ D7 f i) (hy : y ∈ D7 f j) (hz : z ∈ D7 f k)
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z) : False :=
  not_k3P1_of_free7 hK3P1 hxy hxz hyz (fun h ↦ W7_D7_nadj hK5 f hw hx h.symm)
    (fun h ↦ W7_D7_nadj hK5 f hw hy h.symm) (fun h ↦ W7_D7_nadj hK5 f hw hz h.symm)

private lemma A7_nadj_self (h2K2 : G.IsInducedSubgraphFree twoK2Graph) (f : (cycleGraph 7)ᶜ ↪g G)
    {i : Fin 7} {a a' : V} (ha : a ∈ A7 f i) (ha' : a' ∈ A7 f i) : ¬ G.Adj a a' := fun hadj ↦ by
  rw [← add_zero i] at ha ha'
  exact not_twoK2_of_free7 h2K2 hadj (ca7 f i 5 2)
    (part7_nadj ha 5) (part7_nadj ha 2) (part7_nadj ha' 5) (part7_nadj ha' 2)

private lemma A7_nadj_succ (h2K2 : G.IsInducedSubgraphFree twoK2Graph) (f : (cycleGraph 7)ᶜ ↪g G)
    {i : Fin 7} {a a' : V} (ha : a ∈ A7 f i) (ha' : a' ∈ A7 f (i + 1)) :
    ¬ G.Adj a a' := fun hadj ↦ by
  rw [← add_zero i] at ha
  exact not_twoK2_of_free7 h2K2 hadj (ca7 f i 3 5)
    (part7_nadj ha 3) (part7_nadj ha 5) (part7_nadj ha' 3) (part7_nadj ha' 5)

private lemma A7_empty_of_add_three (h2K2 : G.IsInducedSubgraphFree twoK2Graph)
    (hC5 : G.IsInducedSubgraphFree (cycleGraph 5)) (f : (cycleGraph 7)ᶜ ↪g G)
    {i : Fin 7} {a a' : V} (ha : a ∈ A7 f i) (ha' : a' ∈ A7 f (i + 3)) : False := by
  rw [← add_zero i] at ha
  by_cases hadj : G.Adj a a'
  · exact not_c5_of_free hC5 (part7_adj ha 1) (ca7 f i 1 5) (ca7 f i 5 2)
      (part7_adj ha' 2).symm hadj.symm (part7_nadj ha 5) (part7_nadj ha 2)
      (cna7 f i 1 2) (fun h ↦ part7_nadj ha' 1 h.symm) (fun h ↦ part7_nadj ha' 5 h.symm)
  · exact not_twoK2_of_free7 h2K2 (part7_adj ha 1) (part7_adj ha' 2) hadj
      (part7_nadj ha 2) (fun h ↦ part7_nadj ha' 1 h.symm) (cna7 f i 1 2)

private lemma B7_nadj_self (h2K2 : G.IsInducedSubgraphFree twoK2Graph) (f : (cycleGraph 7)ᶜ ↪g G)
    {i : Fin 7} {b b' : V} (hb : b ∈ B7 f i) (hb' : b' ∈ B7 f i) : ¬ G.Adj b b' := fun hadj ↦ by
  rw [← add_zero i] at hb hb'
  exact not_twoK2_of_free7 h2K2 hadj (ca7 f i 6 1)
    (part7_nadj hb 6) (part7_nadj hb 1) (part7_nadj hb' 6) (part7_nadj hb' 1)

private lemma B7_nadj_succ (hK3P1 : G.IsInducedSubgraphFree k3PlusP1Graph) (hK5 : G.CliqueFree 5)
    (f : (cycleGraph 7)ᶜ ↪g G) {w : V} (hw : w ∈ W7 f) {i : Fin 7} {b b' : V}
    (hb : b ∈ B7 f i) (hb' : b' ∈ B7 f (i + 1)) : ¬ G.Adj b b' := fun hadj ↦ by
  rw [← add_zero i] at hb
  exact CliqueFree.not_five hK5 hadj (part7_adj hb 5) (part7_adj hb 3)
    (W7_B7_adj hK3P1 f hw hb).symm (part7_adj hb' 5) (part7_adj hb' 3)
    (W7_B7_adj hK3P1 f hw hb').symm (ca7 f i 5 3) (W7_adj hw i 5).symm (W7_adj hw i 3).symm

private lemma D7_nadj_self (hK5 : G.CliqueFree 5) (f : (cycleGraph 7)ᶜ ↪g G)
    {i : Fin 7} {x y : V} (hx : x ∈ D7 f i) (hy : y ∈ D7 f i) : ¬ G.Adj x y := fun hadj ↦ by
  rw [← add_zero i] at hx hy
  exact CliqueFree.not_five hK5 hadj (part7_adj hx 5) (part7_adj hx 0) (part7_adj hx 2)
    (part7_adj hy 5) (part7_adj hy 0) (part7_adj hy 2)
    (ca7 f i 5 0) (ca7 f i 5 2) (ca7 f i 0 2)

private lemma W7_nadj_self (hK5 : G.CliqueFree 5) (f : (cycleGraph 7)ᶜ ↪g G)
    {x y : V} (hx : x ∈ W7 f) (hy : y ∈ W7 f) : ¬ G.Adj x y := fun hadj ↦
  CliqueFree.not_five hK5 hadj (W7_adj hx 0 0) (W7_adj hx 0 2) (W7_adj hx 0 4)
    (W7_adj hy 0 0) (W7_adj hy 0 2) (W7_adj hy 0 4) (ca7 f 0 0 2) (ca7 f 0 0 4) (ca7 f 0 2 4)

private lemma A7_B7_nadj_three_four (hK3P1 : G.IsInducedSubgraphFree k3PlusP1Graph)
    (hK5 : G.CliqueFree 5) (f : (cycleGraph 7)ᶜ ↪g G) {w : V} (hw : w ∈ W7 f)
    {i j : Fin 7} (hj : j = i + 3 ∨ j = i + 4) {a b : V} (ha : a ∈ A7 f i) (hb : b ∈ B7 f j) :
    ¬ G.Adj a b := fun hadj ↦ by
  rw [← add_zero i] at ha
  rcases hj with rfl | rfl <;> exact CliqueFree.not_five hK5 hadj (part7_adj ha 6)
    (part7_adj ha 1) (W7_A7_adj hK3P1 f hw ha).symm (part7_adj hb 6) (part7_adj hb 1)
    (W7_B7_adj hK3P1 f hw hb).symm (ca7 f i 6 1) (W7_adj hw i 6).symm (W7_adj hw i 1).symm

private lemma A7_not_both_adj_B7_pm2 (h2K2 : G.IsInducedSubgraphFree twoK2Graph)
    (hK3P1 : G.IsInducedSubgraphFree k3PlusP1Graph) (hK5 : G.CliqueFree 5)
    (f : (cycleGraph 7)ᶜ ↪g G) {w : V} (hw : w ∈ W7 f) {i : Fin 7} {a b b' : V}
    (ha : a ∈ A7 f i) (hb : b ∈ B7 f (i + 2)) (hb' : b' ∈ B7 f (i - 2))
    (hab : G.Adj a b) (hab' : G.Adj a b') : False := by
  rw [← add_zero i] at ha; have hb5 : b' ∈ B7 f (i + 5) := by rwa [sub_eq_add_neg] at hb'
  have hbb' : G.Adj b b' := by
    by_contra hnab
    exact not_twoK2_of_free7 h2K2 (part7_adj hb5 3) (part7_adj hb 4) (fun h ↦ hnab h.symm)
      (part7_nadj hb5 4) (fun h ↦ part7_nadj hb 3 h.symm) (cna7 f i 3 4)
  exact CliqueFree.not_five hK5 hab hab' (part7_adj ha 0) (W7_A7_adj hK3P1 f hw ha).symm
    hbb' (part7_adj hb 0) (W7_B7_adj hK3P1 f hw hb).symm
    (part7_adj hb5 0) (W7_B7_adj hK3P1 f hw hb5).symm (W7_adj hw i 0).symm

private lemma D7_adj_add_two (h2K2 : G.IsInducedSubgraphFree twoK2Graph)
    (f : (cycleGraph 7)ᶜ ↪g G) {i : Fin 7} {x y : V}
    (hx : x ∈ D7 f i) (hy : y ∈ D7 f (i + 2)) : G.Adj x y := by
  rw [← add_zero i] at hx; by_contra h
  exact not_twoK2_of_free7 h2K2 (part7_adj hx 5) (part7_adj hy 4) h (part7_nadj hx 4)
    (fun h' ↦ part7_nadj hy 5 h'.symm) (cna7 f i 5 4)

private lemma D7_adj_add_three (hC5 : G.IsInducedSubgraphFree (cycleGraph 5))
    (f : (cycleGraph 7)ᶜ ↪g G) {i : Fin 7} {x y : V}
    (hx : x ∈ D7 f i) (hy : y ∈ D7 f (i + 3)) : G.Adj x y := by
  rw [← add_zero i] at hx; by_contra h
  exact not_c5_of_free hC5 (part7_adj hx 5) (part7_adj hy 5).symm (part7_adj hy 4)
    (ca7 f i 4 6) (part7_adj hx 6).symm h (part7_nadj hx 4) (cna7 f i 5 4) (cna7 f i 5 6)
    (part7_nadj hy 6)

private lemma D7_nadj_succ (h2K2 : G.IsInducedSubgraphFree twoK2Graph) (hK5 : G.CliqueFree 5)
    (f : (cycleGraph 7)ᶜ ↪g G) {w : V} (hw : w ∈ W7 f) {i : Fin 7} {x y : V}
    (hx : x ∈ D7 f i) (hy : y ∈ D7 f (i + 1)) : ¬ G.Adj x y := fun hadj ↦ by
  rw [← add_zero i] at hx
  exact not_twoK2_of_free7 h2K2 hadj (W7_adj hw i 4) (fun h ↦ W7_D7_nadj hK5 f hw hx h.symm)
    (part7_nadj hx 4) (fun h ↦ W7_D7_nadj hK5 f hw hy h.symm) (part7_nadj hy 4)

private lemma A7_D7_empty_pm1 (h2K2 : G.IsInducedSubgraphFree twoK2Graph)
    (hK3P1 : G.IsInducedSubgraphFree k3PlusP1Graph) (hK5 : G.CliqueFree 5)
    (f : (cycleGraph 7)ᶜ ↪g G) {w : V} (hw : w ∈ W7 f) {i : Fin 7} {a x y : V}
    (ha : a ∈ A7 f i) (hx : x ∈ D7 f (i + 1)) (hy : y ∈ D7 f (i - 1)) : False := by
  rw [← add_zero i] at ha; have hy6 : y ∈ D7 f (i + 6) := by rwa [sub_eq_add_neg] at hy
  have had : ∀ {d : Fin 7} {z : V}, z ∈ D7 f (i + d) → (d = 1 ∨ d = 6) → ¬ G.Adj a z := by
    rintro d z hz (rfl | rfl) h
    · exact not_k3P1_of_free7 hK3P1 h (part7_adj ha 6) (part7_adj hz 6)
        (part7_nadj ha 5) (part7_nadj hz 5) (cna7 f i 6 5)
    · exact not_k3P1_of_free7 hK3P1 h (part7_adj ha 1) (part7_adj hz 1)
        (part7_nadj ha 2) (part7_nadj hz 2) (cna7 f i 1 2)
  have hx8 : x ∈ D7 f ((i + 6) + 2) := by rwa [add_assoc, show (6 + 2 : Fin 7) = 1 from rfl]
  exact not_twoK2_of_free7 h2K2 (W7_A7_adj hK3P1 f hw (by simpa using ha)).symm
    (D7_adj_add_two h2K2 f hy6 hx8).symm (had hx (.inl rfl)) (had hy6 (.inr rfl))
    (W7_D7_nadj hK5 f hw hx) (W7_D7_nadj hK5 f hw hy6)

private lemma A7_adj_add_two (hC5 : G.IsInducedSubgraphFree (cycleGraph 5))
    (f : (cycleGraph 7)ᶜ ↪g G) {i : Fin 7} {a a' : V}
    (ha : a ∈ A7 f i) (ha' : a' ∈ A7 f (i + 2)) : G.Adj a a' := by
  rw [← add_zero i] at ha; by_contra h
  exact not_c5_of_free hC5 (part7_adj ha 1) (part7_adj ha' 1).symm (part7_adj ha' 2)
    (ca7 f i 2 0) (part7_adj ha 0).symm h (part7_nadj ha 2) (cna7 f i 1 2) (cna7 f i 1 0)
    (part7_nadj ha' 0)

private lemma A7_D7_adj_zero_two_five (hK3P1 : G.IsInducedSubgraphFree k3PlusP1Graph)
    (f : (cycleGraph 7)ᶜ ↪g G) {i j : Fin 7} (hj : j = i ∨ j = i + 2 ∨ j = i + 5)
    {a x : V} (ha : a ∈ A7 f i) (hx : x ∈ D7 f j) : G.Adj a x := by
  rw [← add_zero i] at ha; by_contra h
  rcases hj with hji | rfl | rfl
  · rw [hji, ← add_zero i] at hx
    exact not_k3P1_of_free7 hK3P1 (part7_adj hx 2) (part7_adj hx 5) (ca7 f i 2 5)
      (fun h' ↦ h h'.symm) (fun h' ↦ part7_nadj ha 2 h'.symm) (fun h' ↦ part7_nadj ha 5 h'.symm)
  · exact not_k3P1_of_free7 hK3P1 (part7_adj hx 2) (part7_adj hx 4) (ca7 f i 2 4)
      (fun h' ↦ h h'.symm) (fun h' ↦ part7_nadj ha 2 h'.symm) (fun h' ↦ part7_nadj ha 4 h'.symm)
  · exact not_k3P1_of_free7 hK3P1 (part7_adj hx 5) (part7_adj hx 3) (ca7 f i 5 3)
      (fun h' ↦ h h'.symm) (fun h' ↦ part7_nadj ha 5 h'.symm) (fun h' ↦ part7_nadj ha 3 h'.symm)

private lemma B7_D7_nadj_three_four (hK3P1 : G.IsInducedSubgraphFree k3PlusP1Graph)
    (f : (cycleGraph 7)ᶜ ↪g G) {i j : Fin 7} (hj : j = i + 3 ∨ j = i + 4)
    {b d : V} (hb : b ∈ B7 f i) (hd : d ∈ D7 f j) : ¬ G.Adj b d := fun hadj ↦ by
  rw [← add_zero i] at hb
  rcases hj with rfl | rfl
  · exact not_k3P1_of_free7 hK3P1 hadj (part7_adj hb 5) (part7_adj hd 5)
      (part7_nadj hb 6) (part7_nadj hd 6) (cna7 f i 5 6)
  · exact not_k3P1_of_free7 hK3P1 hadj (part7_adj hb 2) (part7_adj hd 2)
      (part7_nadj hb 1) (part7_nadj hd 1) (cna7 f i 2 1)

end C7BarStructure

section C7BarColoring

variable {V : Type*} {G : SimpleGraph V}

private def complCycle7Shift (f : (cycleGraph 7)ᶜ ↪g G) (i₀ : Fin 7) :
    (cycleGraph 7)ᶜ ↪g G :=
  complCycleGraphEmbedding (by omega) (fun j ↦ f (i₀ + j))
    (fun i j _ hne h1 h2 ↦ complCycle_adj_add_add f i₀ i j (sub_ne_zero.mpr hne.symm)
      (fun h ↦ h1 (by rw [eq_add_of_sub_eq h]; abel))
      (fun h ↦ h2 (by rw [← sub_eq_zero, show i - (j + 1) = -((j - i) + 1) by abel, h,
        neg_zero])))
    (fun i _ ↦ by
      rw [show i₀ + (i + 1) = (i₀ + i) + 1 by abel]
      exact complCycle_nadj_add_one (by omega) f (i₀ + i))

private lemma not_range_complCycle7Shift {f : (cycleGraph 7)ᶜ ↪g G} {i₀ : Fin 7} {u : V} :
    u ∉ Set.range (complCycle7Shift f i₀) ↔ u ∉ Set.range f := by
  refine ⟨fun h ⟨k, hk⟩ ↦ h ⟨k - i₀, ?_⟩, fun h ⟨k, hk⟩ ↦ h ⟨i₀ + k, hk⟩⟩
  change f (i₀ + (k - i₀)) = u; rwa [add_sub_cancel]

private lemma mem_part7_complCycle7Shift {m : Fin 7 → Bool} {f : (cycleGraph 7)ᶜ ↪g G}
    {i₀ j : Fin 7} {u : V} : u ∈ part7 m (complCycle7Shift f i₀) j ↔ u ∈ part7 m f (i₀ + j) := by
  simp only [part7, Set.mem_ofPred_eq, not_range_complCycle7Shift]
  refine and_congr_right fun _ ↦ forall_congr' fun k ↦ ?_
  have h : complCycle7Shift f i₀ (j + k) = f (i₀ + j + k) := by
    change f (i₀ + (j + k)) = f (i₀ + j + k); rw [add_assoc]
  rw [h]

private lemma mem_W7_complCycle7Shift {f : (cycleGraph 7)ᶜ ↪g G} {i₀ : Fin 7} {u : V} :
    u ∈ W7 (complCycle7Shift f i₀) ↔ u ∈ W7 f := by
  refine ⟨fun ⟨hu, h⟩ ↦ ⟨not_range_complCycle7Shift.mp hu, fun k ↦ ?_⟩,
    fun ⟨hu, h⟩ ↦ ⟨not_range_complCycle7Shift.mpr hu, fun k ↦ h (i₀ + k)⟩⟩
  have hk := h (k - i₀); change G.Adj u (f (i₀ + (k - i₀))) at hk; rwa [add_sub_cancel] at hk

private def complCycle7Refl (f : (cycleGraph 7)ᶜ ↪g G) : (cycleGraph 7)ᶜ ↪g G :=
  complCycleGraphEmbedding (by omega) (fun j ↦ f (4 - j))
    (fun i j _ hne h1 h2 ↦ by
      simpa using complCycle_adj_add_add f 0 (4 - i) (4 - j)
        (fun h ↦ hne ((sub_right_inj).mp (sub_eq_zero.mp h).symm))
        (fun h ↦ h2 (by
          rw [← sub_eq_zero, show i - (j + 1) = (4 - j) - (4 - i) - 1 by abel, h, sub_self]))
        (fun h ↦ h1 (by
          rw [← sub_eq_zero, show j - (i + 1) = -((4 - j) - (4 - i) + 1) by abel, h, neg_zero])))
    (fun i _ hadj ↦ complCycle_nadj_add_one (by omega) f (4 - (i + 1)) (by
      rw [show 4 - (i + 1) + 1 = 4 - i by abel]; exact hadj.symm))

private lemma not_range_complCycle7Refl {f : (cycleGraph 7)ᶜ ↪g G} {u : V} :
    u ∉ Set.range (complCycle7Refl f) ↔ u ∉ Set.range f := by
  refine ⟨fun h ⟨k, hk⟩ ↦ h ⟨4 - k, ?_⟩, fun h ⟨k, hk⟩ ↦ h ⟨4 - k, hk⟩⟩
  change f (4 - (4 - k)) = u; rwa [sub_sub_cancel]

private lemma mem_part7_complCycle7Refl {m : Fin 7 → Bool} (hm : ∀ k : Fin 7, m (-k) = m k)
    {f : (cycleGraph 7)ᶜ ↪g G} {j : Fin 7} {u : V} :
    u ∈ part7 m (complCycle7Refl f) j ↔ u ∈ part7 m f (4 - j) := by
  simp only [part7, Set.mem_ofPred_eq, not_range_complCycle7Refl]
  refine and_congr_right fun _ ↦ ⟨fun h k ↦ ?_, fun h k ↦ ?_⟩
  · have hk := h (-k); change G.Adj u (f (4 - (j + -k))) ↔ _ at hk
    rw [show (4 - (j + -k) : Fin 7) = (4 - j) + k by abel, hm] at hk; exact hk
  · have hk := h (-k); change G.Adj u (f (4 - (j + k))) ↔ _
    rw [show (4 - (j + k) : Fin 7) = (4 - j) + -k by abel, hk, hm]

private lemma mem_W7_complCycle7Refl {f : (cycleGraph 7)ᶜ ↪g G} {u : V} :
    u ∈ W7 (complCycle7Refl f) ↔ u ∈ W7 f := by
  refine ⟨fun ⟨hu, h⟩ ↦ ⟨not_range_complCycle7Refl.mp hu, fun k ↦ ?_⟩,
    fun ⟨hu, h⟩ ↦ ⟨not_range_complCycle7Refl.mpr hu, fun k ↦ h (4 - k)⟩⟩
  have hk := h (4 - k); change G.Adj u (f (4 - (4 - k))) at hk; rwa [sub_sub_cancel] at hk

private lemma fin7_sub_eq_of_mod {a b c : ℕ} (ha : a < 7) (hb : b < 7) (hc : c < 7)
    (heq : (b + 7 - a) % 7 = c) : (⟨b, hb⟩ - ⟨a, ha⟩ : Fin 7) = ⟨c, hc⟩ := by
  refine Fin.ext ?_
  rcases le_or_gt a b with hab | hab
  · rw [Fin.sub_val_of_le (Fin.le_def.mpr hab)]; change b - a = c
    have hmod : (b + 7 - a) % 7 = b - a := by
      rw [show b + 7 - a = (b - a) + 7 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hab)]; change 7 + b - a = c
    have hmod : (b + 7 - a) % 7 = 7 + b - a := by
      rw [show b + 7 - a = 7 + b - a by omega, Nat.mod_eq_of_lt (by omega)]
    omega

private lemma fin7_sub_ne_of_mod {a b c : ℕ} (ha : a < 7) (hb : b < 7) (hc : c < 7)
    (hne : (b + 7 - a) % 7 ≠ c) : (⟨b, hb⟩ - ⟨a, ha⟩ : Fin 7) ≠ ⟨c, hc⟩ :=
  fun heq ↦ by
    have hv := congrArg Fin.val heq
    rcases le_or_gt a b with hab | hab
    · rw [Fin.sub_val_of_le (Fin.le_def.mpr hab)] at hv; change b - a = c at hv
      exact hne (by rw [show b + 7 - a = (b - a) + 7 by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega), hv])
    · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hab)] at hv; change 7 + b - a = c at hv
      exact hne (by rw [show b + 7 - a = 7 + b - a by omega, hv, Nat.mod_eq_of_lt hc])

private def checkA7 (m : ℕ) : Bool :=
  let p (k : ℕ) : Bool := Nat.testBit m (k % 7); let r := List.range 7
  !(r.all fun i ↦ r.all fun j ↦ !(p i && p j && ((j + 7 - i) % 7 == 3))) ||
  (r.any fun i ↦ r.all fun j ↦
    !p j || (j == (i + 1) % 7) || (j == (i + 2) % 7) || (j == (i + 3) % 7))

private lemma checkA7_all : allBits7 7 checkA7 0 = true := by decide

private lemma exists_shift_of_A7_empty (p : Fin 7 → Bool)
    (h : ∀ i j : Fin 7, p i = true → p j = true → j - i ≠ 3) :
    ∃ i₀ : Fin 7, ∀ j : Fin 7, p j = true → j = i₀ + 1 ∨ j = i₀ + 2 ∨ j = i₀ + 3 := by
  let m := encode7 p
  have hchk := allBits7_true 7 checkA7 0 checkA7_all m (Nat.zero_le _)
    (by simpa using encode7_lt p)
  simp only [checkA7, Bool.or_eq_true, Bool.not_eq_true'] at hchk
  have hno : ((List.range 7).all fun i ↦ (List.range 7).all fun j ↦
      !(Nat.testBit m (i % 7) && Nat.testBit m (j % 7) && ((j + 7 - i) % 7 == 3))) = true := by
    rw [List.all_eq_true]; intro i hi; rw [List.all_eq_true]; intro j hj
    have hi7 := List.mem_range.mp hi; have hj7 := List.mem_range.mp hj
    rw [Bool.not_eq_true', Bool.eq_false_iff]; intro hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact h ⟨i, hi7⟩ ⟨j, hj7⟩ (fin7_testBit_mod p hi7 hc.1.1) (fin7_testBit_mod p hj7 hc.1.2)
      (fin7_sub_eq_of_mod hi7 hj7 (by omega) hc.2)
  simp only [hno, Bool.true_eq_false, false_or, List.any_eq_true, List.all_eq_true,
    List.mem_range] at hchk
  rcases hchk with ⟨i₀, hi₀, hall⟩
  refine ⟨⟨i₀, hi₀⟩, fun j hj ↦ ?_⟩
  have h1 := hall j.val j.isLt
  have htb : Nat.testBit m (j.val % 7) = true := by
    rw [Nat.mod_eq_of_lt j.isLt]; exact (testBit_encode7 p j).trans hj
  simp only [htb, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq, or_assoc] at h1
  rcases h1 with h1 | h2 | h3
  · exact .inl (Fin.ext (by simpa [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 7)] using h1))
  · exact .inr (.inl (Fin.ext (by
      simpa [Fin.val_add, Nat.mod_eq_of_lt (by omega : 2 < 7)] using h2)))
  · exact .inr (.inr (Fin.ext (by
      simpa [Fin.val_add, Nat.mod_eq_of_lt (by omega : 3 < 7)] using h3)))

private def checkD7 (m : ℕ) : Bool :=
  let p (k : ℕ) : Bool := Nat.testBit m (k % 7); let r := List.range 7
  let adj (a b : ℕ) : Bool := let d := (b + 7 - a) % 7; d != 0 && d != 1 && d != 6
  (r.any fun i ↦ r.any fun j ↦ r.any fun k ↦
    p i && p j && p k && adj i j && adj i k && adj j k) ||
  (r.any fun s ↦ r.all fun j ↦ !p j || j == 4 || j == 5 || j == s || j == (s + 1) % 7) ||
  (r.any fun s ↦ r.all fun j ↦ !p j || j == 5 || j == 6 || j == s || j == (s + 1) % 7) ||
  (r.any fun s ↦ r.all fun j ↦ !p j || j == 6 || j == 0 || j == s || j == (s + 1) % 7) ||
  (p 1 && p 3 &&
    ((r.all fun j ↦ !p j || j == 1 || j == 2 || j == 3 || j == 4) ||
     (r.all fun j ↦ !p j || j == 0 || j == 1 || j == 3 || j == 4) ||
     (r.all fun j ↦ !p j || j == 0 || j == 1 || j == 2 || j == 3)))

private lemma checkD7_all : allBits7 7 checkD7 0 = true := by decide

private lemma fin7_mem_four_of_all (p : Fin 7 → Bool) {a b c d : ℕ}
    (ha : a < 7) (hb : b < 7) (hc : c < 7) (hd : d < 7)
    (hall : ((List.range 7).all fun j ↦ !Nat.testBit (encode7 p) (j % 7) ||
      j == a || j == b || j == c || j == d) = true) :
    ∀ j : Fin 7, p j = true → j = ⟨a, ha⟩ ∨ j = ⟨b, hb⟩ ∨ j = ⟨c, hc⟩ ∨ j = ⟨d, hd⟩ := by
  intro j hj
  have h1 := List.all_eq_true.mp hall j.val (List.mem_range.mpr j.isLt)
  have htb : Nat.testBit (encode7 p) (j.val % 7) = true := by
    rw [Nat.mod_eq_of_lt j.isLt]; exact (testBit_encode7 p j).trans hj
  simp only [htb, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq, or_assoc] at h1
  rcases h1 with h1 | h2 | h3 | h4
  · exact .inl (Fin.ext h1)
  · exact .inr (.inl (Fin.ext h2))
  · exact .inr (.inr (.inl (Fin.ext h3)))
  · exact .inr (.inr (.inr (Fin.ext h4)))

private lemma classify_D7_triangleFree (p : Fin 7 → Bool)
    (htri : ∀ i j k : Fin 7, p i = true → p j = true → p k = true →
      j - i ≠ 0 → j - i ≠ 1 → j - i ≠ 6 → k - i ≠ 0 → k - i ≠ 1 → k - i ≠ 6 →
      k - j ≠ 0 → k - j ≠ 1 → k - j ≠ 6 → False) :
    (∃ s : Fin 7, ∀ j : Fin 7, p j = true → j = 4 ∨ j = 5 ∨ j = s ∨ j = s + 1) ∨
    (∃ s : Fin 7, ∀ j : Fin 7, p j = true → j = 5 ∨ j = 6 ∨ j = s ∨ j = s + 1) ∨
    (∃ s : Fin 7, ∀ j : Fin 7, p j = true → j = 6 ∨ j = 0 ∨ j = s ∨ j = s + 1) ∨
    (p 1 = true ∧ p 3 = true ∧
      ((∀ j : Fin 7, p j = true → j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) ∨
       (∀ j : Fin 7, p j = true → j = 0 ∨ j = 1 ∨ j = 3 ∨ j = 4) ∨
       (∀ j : Fin 7, p j = true → j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3))) := by
  let m := encode7 p
  have hchk := allBits7_true 7 checkD7 0 checkD7_all m (Nat.zero_le _)
    (by simpa using encode7_lt p)
  simp only [checkD7, Bool.or_eq_true, or_assoc] at hchk
  have hno : ¬ (List.any (List.range 7) fun i ↦ List.any (List.range 7) fun j ↦
      List.any (List.range 7) fun k ↦
        Nat.testBit m (i % 7) && Nat.testBit m (j % 7) && Nat.testBit m (k % 7) &&
          ((j + 7 - i) % 7 != 0 && (j + 7 - i) % 7 != 1 && (j + 7 - i) % 7 != 6) &&
          ((k + 7 - i) % 7 != 0 && (k + 7 - i) % 7 != 1 && (k + 7 - i) % 7 != 6) &&
          ((k + 7 - j) % 7 != 0 && (k + 7 - j) % 7 != 1 && (k + 7 - j) % 7 != 6)) = true := by
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
    rintro ⟨i, hi, j, hj, k, hk,
      hpi, hpj, hpk, hij0, hij1, hij6, hik0, hik1, hik6, hjk0, hjk1, hjk6⟩
    exact htri ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩
      (fin7_testBit_mod p hi hpi) (fin7_testBit_mod p hj hpj) (fin7_testBit_mod p hk hpk)
      (fin7_sub_ne_of_mod hi hj (by omega) hij0) (fin7_sub_ne_of_mod hi hj (by omega) hij1)
      (fin7_sub_ne_of_mod hi hj (by omega) hij6) (fin7_sub_ne_of_mod hi hk (by omega) hik0)
      (fin7_sub_ne_of_mod hi hk (by omega) hik1) (fin7_sub_ne_of_mod hi hk (by omega) hik6)
      (fin7_sub_ne_of_mod hj hk (by omega) hjk0) (fin7_sub_ne_of_mod hj hk (by omega) hjk1)
      (fin7_sub_ne_of_mod hj hk (by omega) hjk6)
  have mkCov : ∀ {a b : ℕ} (ha : a < 7) (hb : b < 7),
      (∃ s ∈ List.range 7, ((List.range 7).all fun j ↦ !Nat.testBit m (j % 7) ||
        j == a || j == b || j == s || j == (s + 1) % 7) = true) →
      ∃ s : Fin 7, ∀ j : Fin 7, p j = true →
        j = ⟨a, ha⟩ ∨ j = ⟨b, hb⟩ ∨ j = s ∨ j = s + 1 := fun ha hb ⟨s, hs, hall⟩ ↦ by
    have hs7 := List.mem_range.mp hs
    have hs_succ : (⟨(s + 1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = ⟨s, hs7⟩ + 1 :=
      Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 7)])
    exact ⟨⟨s, hs7⟩, fun j hj ↦ by
      simpa [hs_succ] using fin7_mem_four_of_all p ha hb hs7 (Nat.mod_lt _ (by omega)) hall j hj⟩
  rcases hchk with htri' | h1 | h2 | h3 | h4
  · exact absurd htri' hno
  · exact .inl (mkCov (by omega) (by omega) (List.any_eq_true.mp h1))
  · exact .inr (.inl (mkCov (by omega) (by omega) (List.any_eq_true.mp h2)))
  · exact .inr (.inr (.inl (mkCov (by omega) (by omega) (List.any_eq_true.mp h3))))
  · simp only [Bool.and_eq_true, Bool.or_eq_true, or_assoc] at h4
    have hp1 : p 1 = true := by rw [← testBit_encode7 p 1]; exact h4.1.1
    have hp3 : p 3 = true := by rw [← testBit_encode7 p 3]; exact h4.1.2
    refine .inr (.inr (.inr ⟨hp1, hp3, ?_⟩))
    rcases h4.2 with h1234 | h0134 | h0123
    · exact .inl (fin7_mem_four_of_all p (by omega) (by omega) (by omega) (by omega) h1234)
    · exact .inr (.inl (fin7_mem_four_of_all p (by omega) (by omega) (by omega) (by omega) h0134))
    · exact .inr (.inr (fin7_mem_four_of_all p (by omega) (by omega) (by omega) (by omega) h0123))

private lemma isIndepSet_union {s t : Set V} (hs : G.IsIndepSet s) (ht : G.IsIndepSet t)
    (hst : ∀ x ∈ s, ∀ y ∈ t, ¬ G.Adj x y) : G.IsIndepSet (s ∪ t) := by
  intro x hx y hy _ hadj
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact hs hx hy hadj.ne hadj
  · exact hst x hx y hy hadj
  · exact hst y hy x hx hadj.symm
  · exact ht hx hy hadj.ne hadj

private lemma isIndepSet_v_B (h2K2 : G.IsInducedSubgraphFree twoK2Graph)
    (f : (cycleGraph 7)ᶜ ↪g G) (i : Fin 7) : G.IsIndepSet ({f i} ∪ B7 f i) := by
  refine isIndepSet_union (fun _ hx _ hy hne _ ↦ hne (hx.trans hy.symm))
    (fun _ hb _ hb' _ h ↦ B7_nadj_self h2K2 f hb hb' h) fun _ hx _ hb h ↦ ?_
  rw [Set.mem_singleton_iff.mp hx] at h; exact part7_nadj_at hb h.symm (by rw [sub_self]; decide)

private lemma isIndepSet_v_B_pair (h2K2 : G.IsInducedSubgraphFree twoK2Graph)
    (hK3P1 : G.IsInducedSubgraphFree k3PlusP1Graph) (hK5 : G.CliqueFree 5)
    (f : (cycleGraph 7)ᶜ ↪g G) {w : V} (hw : w ∈ W7 f) (i : Fin 7) :
    G.IsIndepSet (({f i} ∪ B7 f i) ∪ ({f (i + 1)} ∪ B7 f (i + 1))) := by
  refine isIndepSet_union (isIndepSet_v_B h2K2 f i) (isIndepSet_v_B h2K2 f (i + 1))
    fun x hx y hy h ↦ ?_
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy] at h
    exact complCycle_nadj_add_one (by omega) f i h
  · rw [Set.mem_singleton_iff.mp hx] at h; exact part7_nadj hy 0 (by simpa using h.symm)
  · rw [Set.mem_singleton_iff.mp hy] at h
    exact part7_nadj (i := i) (a := 0) (by simpa using hx) 1 h
  · exact B7_nadj_succ hK3P1 hK5 f hw hx hy h

private lemma isIndepSet_D_pair (h2K2 : G.IsInducedSubgraphFree twoK2Graph)
    (hK5 : G.CliqueFree 5) (f : (cycleGraph 7)ᶜ ↪g G) {w : V} (hw : w ∈ W7 f) (s : Fin 7) :
    G.IsIndepSet (D7 f s ∪ D7 f (s + 1)) :=
  isIndepSet_union (fun _ hx _ hy _ h ↦ D7_nadj_self hK5 f hx hy h)
    (fun _ hx _ hy _ h ↦ D7_nadj_self hK5 f hx hy h)
    fun _ hx _ hy h ↦ D7_nadj_succ h2K2 hK5 f hw hx hy h

private lemma isIndepSet_W_D_pair (h2K2 : G.IsInducedSubgraphFree twoK2Graph)
    (hK5 : G.CliqueFree 5) (f : (cycleGraph 7)ᶜ ↪g G) {w : V} (hw : w ∈ W7 f) (s : Fin 7) :
    G.IsIndepSet (W7 f ∪ (D7 f s ∪ D7 f (s + 1))) := by
  refine isIndepSet_union (fun _ hx _ hy _ h ↦ W7_nadj_self hK5 f hx hy h)
    (isIndepSet_D_pair h2K2 hK5 f hw s) fun _ hx _ hy h ↦ ?_
  rcases hy with hy | hy <;> exact W7_D7_nadj hK5 f hx hy h

private lemma nadj_vB_D (hK3P1 : G.IsInducedSubgraphFree k3PlusP1Graph)
    (f : (cycleGraph 7)ᶜ ↪g G) {i j : Fin 7} (hj : j = i + 3 ∨ j = i + 4)
    {x y : V} (hx : x ∈ {f i} ∪ B7 f i) (hy : y ∈ D7 f j) : ¬ G.Adj x y := fun h ↦ by
  rcases hx with hx | hx
  · rw [Set.mem_singleton_iff.mp hx] at h
    rcases hj with rfl | rfl
    · exact part7_nadj_at hy h.symm (by rw [show i - (i + 3) = 4 by abel]; decide)
    · exact part7_nadj_at hy h.symm (by rw [show i - (i + 4) = 3 by abel]; decide)
  · exact B7_D7_nadj_three_four hK3P1 f hj hx hy h

private lemma isIndepSet_vB_D (h2K2 : G.IsInducedSubgraphFree twoK2Graph)
    (hK3P1 : G.IsInducedSubgraphFree k3PlusP1Graph) (hK5 : G.CliqueFree 5)
    (f : (cycleGraph 7)ᶜ ↪g G) {i j : Fin 7} (hj : j = i + 3 ∨ j = i + 4) :
    G.IsIndepSet (({f i} ∪ B7 f i) ∪ D7 f j) :=
  isIndepSet_union (isIndepSet_v_B h2K2 f i) (fun _ hx _ hy _ h ↦ D7_nadj_self hK5 f hx hy h)
    fun _ hx _ hy h ↦ nadj_vB_D hK3P1 f hj hx hy h

private lemma isIndepSet_vB_D_pair (h2K2 : G.IsInducedSubgraphFree twoK2Graph)
    (hK3P1 : G.IsInducedSubgraphFree k3PlusP1Graph) (hK5 : G.CliqueFree 5)
    (f : (cycleGraph 7)ᶜ ↪g G) {w : V} (hw : w ∈ W7 f) (i : Fin 7) :
    G.IsIndepSet (({f i} ∪ B7 f i) ∪ (D7 f (i + 3) ∪ D7 f (i + 4))) := by
  have hD := isIndepSet_D_pair h2K2 hK5 f hw (i + 3)
  rw [add_assoc, show (3 + 1 : Fin 7) = 4 from rfl] at hD
  refine isIndepSet_union (isIndepSet_v_B h2K2 f i) hD fun _ hx _ hy h ↦ ?_
  rcases hy with hy | hy
  · exact nadj_vB_D hK3P1 f (.inl rfl) hx hy h
  · exact nadj_vB_D hK3P1 f (.inr rfl) hx hy h

private lemma isIndepSet_vB_pair_D (h2K2 : G.IsInducedSubgraphFree twoK2Graph)
    (hK3P1 : G.IsInducedSubgraphFree k3PlusP1Graph) (hK5 : G.CliqueFree 5)
    (f : (cycleGraph 7)ᶜ ↪g G) {w : V} (hw : w ∈ W7 f) (i : Fin 7) :
    G.IsIndepSet ((({f i} ∪ B7 f i) ∪ ({f (i + 1)} ∪ B7 f (i + 1))) ∪ D7 f (i + 4)) := by
  refine isIndepSet_union (isIndepSet_v_B_pair h2K2 hK3P1 hK5 f hw i)
    (fun _ hx _ hy _ h ↦ D7_nadj_self hK5 f hx hy h) fun _ hx _ hy h ↦ ?_
  rcases hx with hx | hx
  · exact nadj_vB_D hK3P1 f (.inr rfl) hx hy h
  · exact nadj_vB_D hK3P1 f (.inl (by abel)) hx hy h

private def baseS0 (f : (cycleGraph 7)ᶜ ↪g G) : Set V :=
  ({f 4} ∪ B7 f 4) ∪ ({f 5} ∪ B7 f 5) ∪
    (A7 f 1 ∪ {a ∈ A7 f 2 | ∃ b ∈ B7 f 0, G.Adj a b})

private def baseS1 (f : (cycleGraph 7)ᶜ ↪g G) : Set V :=
  ({f 6} ∪ B7 f 6) ∪ ({f 0} ∪ B7 f 0) ∪
    ({a ∈ A7 f 2 | ∀ b ∈ B7 f 0, ¬ G.Adj a b} ∪ A7 f 3)

private lemma isIndepSet_baseS0 (h2K2 : G.IsInducedSubgraphFree twoK2Graph)
    (hK3P1 : G.IsInducedSubgraphFree k3PlusP1Graph) (hK5 : G.CliqueFree 5)
    (f : (cycleGraph 7)ᶜ ↪g G) {w : V} (hw : w ∈ W7 f) : G.IsIndepSet (baseS0 f) := by
  have hsA : G.IsIndepSet (A7 f 1 ∪ {a ∈ A7 f 2 | ∃ b ∈ B7 f 0, G.Adj a b}) :=
    isIndepSet_union (fun _ ha _ ha' _ h ↦ A7_nadj_self h2K2 f ha ha' h)
      (fun _ ha _ ha' _ h ↦ A7_nadj_self h2K2 f ha.1 ha'.1 h)
      fun _ ha _ ha' h ↦ A7_nadj_succ h2K2 f ha ha'.1 h
  have h45 := isIndepSet_v_B_pair h2K2 hK3P1 hK5 f hw 4
  rw [show (4 + 1 : Fin 7) = 5 from rfl] at h45
  refine isIndepSet_union h45 hsA fun _ hx _ hy h ↦ ?_
  rcases hx with (hx | hx) | (hx | hx) <;> rcases hy with hy | ⟨hy, b0, hb0, hab0⟩
  · rw [Set.mem_singleton_iff.mp hx] at h; exact part7_nadj_at hy h.symm
  · rw [Set.mem_singleton_iff.mp hx] at h; exact part7_nadj_at hy h.symm
  · exact A7_B7_nadj_three_four hK3P1 hK5 f hw (.inl rfl) hy hx h.symm
  · exact A7_not_both_adj_B7_pm2 h2K2 hK3P1 hK5 f hw hy hx hb0 h.symm hab0
  · rw [Set.mem_singleton_iff.mp hx] at h; exact part7_nadj_at hy h.symm
  · rw [Set.mem_singleton_iff.mp hx] at h; exact part7_nadj_at hy h.symm
  · exact A7_B7_nadj_three_four hK3P1 hK5 f hw (.inr rfl) hy hx h.symm
  · exact A7_B7_nadj_three_four hK3P1 hK5 f hw (.inl rfl) hy hx h.symm

private lemma isIndepSet_baseS1 (h2K2 : G.IsInducedSubgraphFree twoK2Graph)
    (hK3P1 : G.IsInducedSubgraphFree k3PlusP1Graph) (hK5 : G.CliqueFree 5)
    (f : (cycleGraph 7)ᶜ ↪g G) {w : V} (hw : w ∈ W7 f) : G.IsIndepSet (baseS1 f) := by
  have hsA : G.IsIndepSet ({a ∈ A7 f 2 | ∀ b ∈ B7 f 0, ¬ G.Adj a b} ∪ A7 f 3) :=
    isIndepSet_union (fun _ ha _ ha' _ h ↦ A7_nadj_self h2K2 f ha.1 ha'.1 h)
      (fun _ ha _ ha' _ h ↦ A7_nadj_self h2K2 f ha ha' h)
      fun _ ha _ ha' h ↦ A7_nadj_succ h2K2 f ha.1 ha' h
  have h60 := isIndepSet_v_B_pair h2K2 hK3P1 hK5 f hw 6
  rw [show (6 + 1 : Fin 7) = 0 from rfl] at h60
  refine isIndepSet_union h60 hsA fun _ hx _ hy h ↦ ?_
  rcases hx with (hx | hx) | (hx | hx) <;> rcases hy with ⟨hy, hno⟩ | hy
  · rw [Set.mem_singleton_iff.mp hx] at h; exact part7_nadj_at hy h.symm
  · rw [Set.mem_singleton_iff.mp hx] at h; exact part7_nadj_at hy h.symm
  · exact A7_B7_nadj_three_four hK3P1 hK5 f hw (.inr rfl) hy hx h.symm
  · exact A7_B7_nadj_three_four hK3P1 hK5 f hw (.inl rfl) hy hx h.symm
  · rw [Set.mem_singleton_iff.mp hx] at h; exact part7_nadj_at hy h.symm
  · rw [Set.mem_singleton_iff.mp hx] at h; exact part7_nadj_at hy h.symm
  · exact hno _ hx h.symm
  · exact A7_B7_nadj_three_four hK3P1 hK5 f hw (.inr rfl) hy hx h.symm

private lemma colorable_of_base_D_cover (h2K2 : G.IsInducedSubgraphFree twoK2Graph)
    (hK3P1 : G.IsInducedSubgraphFree k3PlusP1Graph) (hC5 : G.IsInducedSubgraphFree (cycleGraph 5))
    (f : (cycleGraph 7)ᶜ ↪g G) (s : Fin 5 → Set V) (hind : ∀ c : Fin 5, G.IsIndepSet (s c))
    (hs0 : ({f 4} ∪ B7 f 4) ∪ ({f 5} ∪ B7 f 5) ⊆ s 0)
    (hs1 : ({f 6} ∪ B7 f 6) ∪ ({f 0} ∪ B7 f 0) ⊆ s 1)
    (hs2 : {f 1} ∪ B7 f 1 ⊆ s 2) (hs3 : {f 3} ∪ B7 f 3 ⊆ s 3)
    (hv2 : {f 2} ∪ B7 f 2 ⊆ s 2 ∨ {f 2} ∪ B7 f 2 ⊆ s 3) (hs4 : W7 f ⊆ s 4)
    (hA : ∀ j : Fin 7, ∀ u ∈ A7 f j, ∃ c : Fin 5, u ∈ s c)
    (hD : ∀ j : Fin 7, ∀ u ∈ D7 f j, ∃ c : Fin 5, u ∈ s c) : G.Colorable 5 := by
  refine colorable_of_iso (induceUnivIso G).symm
    (colorable_induce_of_fin_partition s (fun u _ ↦ ?_) hind)
  have hvB : ∀ j : Fin 7, u ∈ {f j} ∪ B7 f j → ∃ c : Fin 5, u ∈ s c := fun j hj ↦ by
    fin_cases j
    · exact ⟨1, hs1 (.inr hj)⟩
    · exact ⟨2, hs2 hj⟩
    · rcases hv2 with h | h <;> [exact ⟨2, h hj⟩; exact ⟨3, h hj⟩]
    · exact ⟨3, hs3 hj⟩
    · exact ⟨0, hs0 (.inl hj)⟩
    · exact ⟨0, hs0 (.inr hj)⟩
    · exact ⟨1, hs1 (.inl hj)⟩
  by_cases hq : u ∈ Set.range f
  · obtain ⟨j, rfl⟩ := hq; exact hvB j (.inl rfl)
  · rcases mem_A7_B7_D7_or_W7_of_not_range h2K2 hK3P1 hC5 f hq with
      ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨j, hj⟩ | hw
    · exact hA j u hj
    · exact hvB j (.inr hj)
    · exact hD j u hj
    · exact ⟨4, hs4 hw⟩

private lemma colorable_baseA_cover (h2K2 : G.IsInducedSubgraphFree twoK2Graph)
    (hK3P1 : G.IsInducedSubgraphFree k3PlusP1Graph)
    (hC5 : G.IsInducedSubgraphFree (cycleGraph 5)) (hK5 : G.CliqueFree 5)
    (f : (cycleGraph 7)ᶜ ↪g G) {w : V} (hw : w ∈ W7 f)
    (hA : ∀ j : Fin 7, j ≠ 1 → j ≠ 2 → j ≠ 3 → A7 f j = ∅)
    (s2 s3 : Set V) (s : Fin 7) (hs2 : G.IsIndepSet s2) (hs3 : G.IsIndepSet s3)
    (h2 : {f 1} ∪ B7 f 1 ⊆ s2) (h3 : {f 3} ∪ B7 f 3 ⊆ s3)
    (hv2 : {f 2} ∪ B7 f 2 ⊆ s2 ∨ {f 2} ∪ B7 f 2 ⊆ s3)
    (hD : ∀ j : Fin 7, ∀ u ∈ D7 f j, ∃ c : Fin 5,
      u ∈ ![baseS0 f, baseS1 f, s2, s3, W7 f ∪ (D7 f s ∪ D7 f (s + 1))] c) : G.Colorable 5 := by
  classical
  refine colorable_of_base_D_cover h2K2 hK3P1 hC5 f
    ![baseS0 f, baseS1 f, s2, s3, W7 f ∪ (D7 f s ∪ D7 f (s + 1))]
    (fun c ↦ by
      fin_cases c
      · exact isIndepSet_baseS0 h2K2 hK3P1 hK5 f hw
      · exact isIndepSet_baseS1 h2K2 hK3P1 hK5 f hw
      · exact hs2
      · exact hs3
      · exact isIndepSet_W_D_pair h2K2 hK5 f hw s)
    (fun _ h ↦ .inl h) (fun _ h ↦ .inl h) h2 h3 hv2 (fun _ h ↦ .inl h) (fun j u hu ↦ ?_) hD
  fin_cases j
  · exact absurd hu (by rw [hA _ (by decide) (by decide) (by decide)]; simp)
  · exact ⟨0, .inr (.inl hu)⟩
  · by_cases he : ∃ b ∈ B7 f 0, G.Adj u b
    · exact ⟨0, .inr (.inr ⟨hu, he⟩)⟩
    · exact ⟨1, .inr (.inl ⟨hu, fun b hb h ↦ he ⟨b, hb, h⟩⟩)⟩
  · exact ⟨1, .inr (.inr hu)⟩
  · exact absurd hu (by rw [hA _ (by decide) (by decide) (by decide)]; simp)
  · exact absurd hu (by rw [hA _ (by decide) (by decide) (by decide)]; simp)
  · exact absurd hu (by rw [hA _ (by decide) (by decide) (by decide)]; simp)

private lemma colorable_c4_canonical (h2K2 : G.IsInducedSubgraphFree twoK2Graph)
    (hK3P1 : G.IsInducedSubgraphFree k3PlusP1Graph)
    (hC5 : G.IsInducedSubgraphFree (cycleGraph 5)) (hK5 : G.CliqueFree 5)
    (f : (cycleGraph 7)ᶜ ↪g G) {w : V} (hw : w ∈ W7 f)
    (hA : ∀ j : Fin 7, j ≠ 3 → A7 f j = ∅) {s : Fin 7}
    (hD : ∀ j : Fin 7, (D7 f j).Nonempty → j = 0 ∨ j = 1 ∨ j = s ∨ j = s + 1) :
    G.Colorable 5 := by
  let s0 := (({f 4} ∪ B7 f 4) ∪ ({f 5} ∪ B7 f 5)) ∪ D7 f 1
  let s1 := ({f 6} ∪ B7 f 6) ∪ ({f 0} ∪ B7 f 0) ∪ (∅ ∪ A7 f 3)
  let s2 := ({f 1} ∪ B7 f 1) ∪ ({f 2} ∪ B7 f 2)
  let s3 := ({f 3} ∪ B7 f 3) ∪ D7 f 0
  let s4 := W7 f ∪ (D7 f s ∪ D7 f (s + 1))
  have hs1 : G.IsIndepSet s1 := (isIndepSet_baseS1 h2K2 hK3P1 hK5 f hw).mono fun _ hx ↦ by
    rcases hx with hx | (hx | hx); exacts [.inl hx, False.elim hx, .inr (.inr hx)]
  refine colorable_of_base_D_cover h2K2 hK3P1 hC5 f ![s0, s1, s2, s3, s4]
    (fun c ↦ by
      fin_cases c
      · exact isIndepSet_vB_pair_D h2K2 hK3P1 hK5 f hw 4
      · exact hs1
      · exact isIndepSet_v_B_pair h2K2 hK3P1 hK5 f hw 1
      · exact isIndepSet_vB_D h2K2 hK3P1 hK5 f (i := 3) (j := 0) (.inr rfl)
      · exact isIndepSet_W_D_pair h2K2 hK5 f hw s)
    (fun _ h ↦ .inl h) (fun _ h ↦ .inl h) (fun _ h ↦ .inl h) (fun _ h ↦ .inl h)
    (.inl fun _ h ↦ .inr h) (fun _ h ↦ .inl h) (fun j u hu ↦ ?_) (fun j u hu ↦ ?_)
  · by_cases hj : j = 3
    · subst hj; exact ⟨1, .inr (.inr hu)⟩
    · exact absurd hu (by rw [hA j hj]; simp)
  · rcases hD j ⟨u, hu⟩ with rfl | rfl | rfl | rfl
    · exact ⟨3, .inr hu⟩
    · exact ⟨0, .inr hu⟩
    · exact ⟨4, .inr (.inl hu)⟩
    · exact ⟨4, .inr (.inr hu)⟩

private lemma refl_D7_cov {f : (cycleGraph 7)ᶜ ↪g G} {a b c d : Fin 7}
    (hcov : ∀ j : Fin 7, (D7 f j).Nonempty → j = a ∨ j = b ∨ j = c ∨ j = d)
    (j : Fin 7) (hj : (D7 (complCycle7Refl f) j).Nonempty) :
    j = 4 - a ∨ j = 4 - b ∨ j = 4 - c ∨ j = 4 - d := by
  obtain ⟨u, hu⟩ := hj
  have hsub : ∀ x : Fin 7, 4 - j = x → j = 4 - x := fun x h ↦ by subst h; abel
  rcases hcov (4 - j) ⟨u, (mem_part7_complCycle7Refl maskD7_neg).mp hu⟩ with h | h | h | h
  · exact .inl (hsub a h)
  · exact .inr (.inl (hsub b h))
  · exact .inr (.inr (.inl (hsub c h)))
  · exact .inr (.inr (.inr (hsub d h)))

private lemma colorable_c4_A1_empty (h2K2 : G.IsInducedSubgraphFree twoK2Graph)
    (hK3P1 : G.IsInducedSubgraphFree k3PlusP1Graph)
    (hC5 : G.IsInducedSubgraphFree (cycleGraph 5)) (hK5 : G.CliqueFree 5)
    (f : (cycleGraph 7)ᶜ ↪g G) {w : V} (hw : w ∈ W7 f)
    (hA : ∀ j : Fin 7, j ≠ 3 → A7 f j = ∅)
    (hD : (∀ j : Fin 7, (D7 f j).Nonempty → j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) ∨
      (∀ j : Fin 7, (D7 f j).Nonempty → j = 0 ∨ j = 1 ∨ j = 3 ∨ j = 4) ∨
      (∀ j : Fin 7, (D7 f j).Nonempty → j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3)) :
    G.Colorable 5 := by
  by_cases hA3 : (A7 f 3).Nonempty
  · obtain ⟨a3, ha3⟩ := hA3
    have hD24 : D7 f 2 = ∅ ∨ D7 f 4 = ∅ := by
      by_contra! hne; obtain ⟨d2, hd2⟩ := hne.1; obtain ⟨d4, hd4⟩ := hne.2
      exact A7_D7_empty_pm1 h2K2 hK3P1 hK5 f hw ha3
        (by simpa [show (3 + 1 : Fin 7) = 4 from rfl] using hd4)
        (by simpa [show (3 - 1 : Fin 7) = 2 from rfl] using hd2)
    rcases hD24 with hD2 | hD4
    · refine colorable_c4_canonical h2K2 hK3P1 hC5 hK5 f hw hA (s := 3) fun j hj ↦ ?_
      have hj2 : j ≠ 2 := fun h ↦ by subst h; simp [hD2] at hj
      rcases hD with h | h | h <;> rcases h j hj with rfl | rfl | rfl | rfl <;> simp_all
    · refine colorable_c4_canonical h2K2 hK3P1 hC5 hK5 f hw hA (s := 2) fun j hj ↦ ?_
      have hj4 : j ≠ 4 := fun h ↦ by subst h; simp [hD4] at hj
      rcases hD with h | h | h <;> rcases h j hj with rfl | rfl | rfl | rfl <;> simp_all
  · have hAempty : ∀ j : Fin 7, A7 f j = ∅ := fun j ↦ by
      by_cases hj : j = 3
      · exact hj ▸ Set.not_nonempty_iff_eq_empty.mp hA3
      · exact hA j hj
    rcases hD with h1234 | h0134 | h0123
    · let f' := complCycle7Refl f
      have hA' : ∀ j : Fin 7, j ≠ 3 → A7 f' j = ∅ := fun j _ ↦ by
        ext u; simp only [Set.mem_empty_iff_false, iff_false]
        rw [mem_part7_complCycle7Refl maskA7_neg]
        change u ∉ A7 f (4 - j)
        rw [hAempty]; simp
      refine colorable_c4_canonical h2K2 hK3P1 hC5 hK5 f' (mem_W7_complCycle7Refl.mpr hw) hA'
        (s := 2) fun j hj ↦ ?_
      rcases refl_D7_cov h1234 j hj with rfl | rfl | rfl | rfl <;> simp
    · exact colorable_c4_canonical h2K2 hK3P1 hC5 hK5 f hw hA (s := 3)
        fun j hj ↦ by rcases h0134 j hj with rfl | rfl | rfl | rfl <;> simp
    · exact colorable_c4_canonical h2K2 hK3P1 hC5 hK5 f hw hA (s := 2)
        fun j hj ↦ by rcases h0123 j hj with rfl | rfl | rfl | rfl <;> simp

end C7BarColoring

section MainTheorems

variable {V : Type*} {G : SimpleGraph V}

private lemma D7_triangleFree (h2K2 : G.IsInducedSubgraphFree twoK2Graph)
    (hK3P1 : G.IsInducedSubgraphFree k3PlusP1Graph)
    (hC5 : G.IsInducedSubgraphFree (cycleGraph 5)) (hK5 : G.CliqueFree 5)
    (f : (cycleGraph 7)ᶜ ↪g G) {w : V} (hw : w ∈ W7 f) :
    ∀ i j k : Fin 7, (D7 f i).Nonempty → (D7 f j).Nonempty → (D7 f k).Nonempty →
      j - i ≠ 0 → j - i ≠ 1 → j - i ≠ 6 →
      k - i ≠ 0 → k - i ≠ 1 → k - i ≠ 6 → k - j ≠ 0 → k - j ≠ 1 → k - j ≠ 6 → False := by
  intro i j k hi hj hk hij0 hij1 hij6 hik0 hik1 hik6 hjk0 hjk1 hjk6
  obtain ⟨x, hx⟩ := hi; obtain ⟨y, hy⟩ := hj; obtain ⟨z, hz⟩ := hk
  have hD_adj : ∀ {a b : Fin 7} {u v : V},
      u ∈ D7 f a → v ∈ D7 f b → b - a ≠ 0 → b - a ≠ 1 → b - a ≠ 6 → G.Adj u v := by
    intro a b u v hu hv h0 h1 h6
    have hdiff : b = a + 2 ∨ b = a + 3 ∨ a = b + 2 ∨ a = b + 3 := by
      have : b - a = 2 ∨ b - a = 3 ∨ b - a = 4 ∨ b - a = 5 := by
        generalize d : b - a = x at h0 h1 h6; fin_cases x <;> simp_all
      rcases this with h | h | h | h
      · exact .inl (eq_add_of_sub_eq' h)
      · exact .inr (.inl (eq_add_of_sub_eq' h))
      · exact .inr (.inr (.inr (by
          rw [show (4 : Fin 7) = -3 from rfl] at h
          exact eq_add_of_sub_eq' (by rw [← neg_sub b a, h, neg_neg]))))
      · exact .inr (.inr (.inl (by
          rw [show (5 : Fin 7) = -2 from rfl] at h
          exact eq_add_of_sub_eq' (by rw [← neg_sub b a, h, neg_neg]))))
    rcases hdiff with rfl | rfl | rfl | rfl
    · exact D7_adj_add_two h2K2 f hu hv
    · exact D7_adj_add_three hC5 f hu hv
    · exact (D7_adj_add_two h2K2 f hv hu).symm
    · exact (D7_adj_add_three hC5 f hv hu).symm
  exact D7_cliqueFree_three hK3P1 hK5 f hw hx hy hz
    (hD_adj hx hy hij0 hij1 hij6) (hD_adj hx hz hik0 hik1 hik6) (hD_adj hy hz hjk0 hjk1 hjk6)

/-- **Lemma**: Every finite
`(2K_2, K_3 + K_1, C_5, K_5, \overline{C_9})`-free graph is `5`-colorable (via the Strong Perfect
Graph Theorem `IsBerge.colorable_cliqueNum` in the `(\overline{C_7} \vee K_1)`-free case). -/
theorem colorable_five_of_twoK2_k3P1_c5_k5_c9BarFree [Finite V]
    (h2K2 : G.IsInducedSubgraphFree twoK2Graph) (hK3P1 : G.IsInducedSubgraphFree k3PlusP1Graph)
    (hC5 : G.IsInducedSubgraphFree (cycleGraph 5)) (hK5 : G.CliqueFree 5)
    (hC9bar : G.IsInducedSubgraphFree (cycleGraph 9)ᶜ) : G.Colorable 5 := by
  classical
  by_cases hC7barK1 : G.IsInducedSubgraphFree ((cycleGraph 7)ᶜ.join (⊤ : SimpleGraph Unit))
  · exact colorable_five_of_c7BarK1Free h2K2 hK3P1 hC5 hK5 hC9bar hC7barK1
  · rw [isInducedSubgraphFree_iff, not_isEmpty_iff] at hC7barK1; obtain ⟨emb⟩ := hC7barK1
    let f₀ : (cycleGraph 7)ᶜ ↪g G :=
      { toFun := fun i ↦ emb (.inl i)
        inj' := fun i j h ↦ Sum.inl.inj (emb.injective h)
        map_rel_iff' := fun {i j} ↦ by
          change G.Adj (emb (.inl i)) (emb (.inl j)) ↔ (cycleGraph 7)ᶜ.Adj i j
          simp [emb.map_rel_iff] }
    let w : V := emb (.inr ())
    have hw₀ : w ∈ W7 f₀ := by
      have hadj : ∀ k : Fin 7, G.Adj w (f₀ k) := fun k ↦ emb.map_rel_iff.mpr (by simp)
      exact ⟨fun ⟨k, hk⟩ ↦ G.loopless.irrefl w (hk ▸ hadj k), hadj⟩
    have hA_sh := exists_shift_of_A7_empty (fun j ↦ decide (A7 f₀ j).Nonempty)
      fun i j hi hj hsub ↦ by
        simp only [decide_eq_true_eq] at hi hj; obtain ⟨a, ha⟩ := hi; obtain ⟨a', ha'⟩ := hj
        exact A7_empty_of_add_three h2K2 hC5 f₀ ha
          (by rw [← hsub, show i + (j - i) = j by abel]; exact ha')
    obtain ⟨i₀, hi₀⟩ := hA_sh; let f := complCycle7Shift f₀ i₀
    have hw : w ∈ W7 f := mem_W7_complCycle7Shift.mpr hw₀
    have hA : ∀ j : Fin 7, j ≠ 1 → j ≠ 2 → j ≠ 3 → A7 f j = ∅ := fun j h1 h2 h3 ↦ by
      ext u; simp only [Set.mem_empty_iff_false, iff_false]; intro hu
      have hne : (A7 f₀ (i₀ + j)).Nonempty := ⟨u, mem_part7_complCycle7Shift.mp hu⟩
      rcases hi₀ (i₀ + j) (decide_eq_true_eq.mpr hne) with h | h | h
      · exact h1 (add_left_cancel h)
      · exact h2 (add_left_cancel h)
      · exact h3 (add_left_cancel h)
    have hsub : ∀ a b : Fin 7, 4 - a = b → a = 4 - b := fun a b h ↦ by subst h; abel
    have c1 : ∀ {g : (cycleGraph 7)ᶜ ↪g G}, w ∈ W7 g →
        (∀ j : Fin 7, j ≠ 1 → j ≠ 2 → j ≠ 3 → A7 g j = ∅) → ∀ {s : Fin 7},
        (∀ j : Fin 7, (D7 g j).Nonempty → j = 4 ∨ j = 5 ∨ j = s ∨ j = s + 1) →
        G.Colorable 5 := fun {g} hwg hAg {s} hDg ↦
      colorable_baseA_cover h2K2 hK3P1 hC5 hK5 g hwg hAg
        (({g 1} ∪ B7 g 1) ∪ (D7 g 4 ∪ D7 g 5)) (({g 2} ∪ B7 g 2) ∪ ({g 3} ∪ B7 g 3)) s
        (isIndepSet_vB_D_pair h2K2 hK3P1 hK5 g hwg 1) (isIndepSet_v_B_pair h2K2 hK3P1 hK5 g hwg 2)
        (fun _ h ↦ .inl h) (fun _ h ↦ .inr h) (.inr fun _ h ↦ .inl h) fun j u hu ↦ by
          rcases hDg j ⟨u, hu⟩ with rfl | rfl | rfl | rfl <;>
            [exact ⟨2, .inr (.inl hu)⟩; exact ⟨2, .inr (.inr hu)⟩;
             exact ⟨4, .inr (.inl hu)⟩; exact ⟨4, .inr (.inr hu)⟩]
    rcases classify_D7_triangleFree (fun j ↦ decide (D7 f j).Nonempty)
        (fun i j k hi hj hk ↦ D7_triangleFree h2K2 hK3P1 hC5 hK5 f hw i j k
          (decide_eq_true_eq.mp hi) (decide_eq_true_eq.mp hj) (decide_eq_true_eq.mp hk)) with
      ⟨s, hs⟩ | ⟨s, hs⟩ | ⟨s, hs⟩ | ⟨hD1, hD3, hDcov⟩
    · exact c1 hw hA fun j hj ↦ hs j (decide_eq_true hj)
    · exact colorable_baseA_cover h2K2 hK3P1 hC5 hK5 f hw hA
        ((({f 1} ∪ B7 f 1) ∪ ({f 2} ∪ B7 f 2)) ∪ D7 f 5) (({f 3} ∪ B7 f 3) ∪ D7 f 6) s
        (isIndepSet_vB_pair_D h2K2 hK3P1 hK5 f hw 1)
        (isIndepSet_vB_D h2K2 hK3P1 hK5 f (i := 3) (j := 6) (.inl rfl))
        (fun _ h ↦ .inl (.inl h)) (fun _ h ↦ .inl h) (.inl fun _ h ↦ .inl (.inr h))
        fun j u hu ↦ by
          rcases hs j (decide_eq_true ⟨u, hu⟩) with rfl | rfl | rfl | rfl <;>
            [exact ⟨2, .inr hu⟩; exact ⟨3, .inr hu⟩;
             exact ⟨4, .inr (.inl hu)⟩; exact ⟨4, .inr (.inr hu)⟩]
    · let f' := complCycle7Refl f
      have hA' : ∀ j : Fin 7, j ≠ 1 → j ≠ 2 → j ≠ 3 → A7 f' j = ∅ := fun j h1 h2 h3 ↦ by
        ext u; simp only [Set.mem_empty_iff_false, iff_false]; intro hu
        have hu' : u ∈ A7 f (4 - j) := (mem_part7_complCycle7Refl maskA7_neg).mp hu
        rw [hA (4 - j) (fun h ↦ h3 (hsub j 1 h)) (fun h ↦ h2 (hsub j 2 h))
          (fun h ↦ h1 (hsub j 3 h))] at hu'; exact hu'
      refine c1 (mem_W7_complCycle7Refl.mpr hw) hA' (s := 3 - s) fun j hj ↦ ?_
      rcases refl_D7_cov (fun k hk ↦ hs k (decide_eq_true hk)) j hj with h | h | h | h
      · exact .inr (.inl (by simpa using h))
      · exact .inl (by simpa using h)
      · exact .inr (.inr (.inr (by rw [h, show (4 : Fin 7) = 3 + 1 from rfl]; abel)))
      · exact .inr (.inr (.inl (by rw [h, show (4 : Fin 7) = 3 + 1 from rfl]; abel)))
    · simp only [decide_eq_true_eq] at hD1 hD3 hDcov
      obtain ⟨d1, hd1⟩ := hD1; obtain ⟨d3, hd3⟩ := hD3
      have hA2 : A7 f 2 = ∅ := by
        ext a2; simp only [Set.mem_empty_iff_false, iff_false]; intro ha2
        exact A7_D7_empty_pm1 h2K2 hK3P1 hK5 f hw ha2
          (by simpa [show (2 + 1 : Fin 7) = 3 from rfl] using hd3)
          (by simpa [show (2 - 1 : Fin 7) = 1 from rfl] using hd1)
      have hA13 : A7 f 1 = ∅ ∨ A7 f 3 = ∅ := by
        by_contra! hne; obtain ⟨a1, ha1⟩ := hne.1; obtain ⟨a3, ha3⟩ := hne.2
        exact CliqueFree.not_five hK5
          (A7_adj_add_two hC5 f ha1 (by simpa [show (1 + 2 : Fin 7) = 3 from rfl] using ha3))
          (A7_D7_adj_zero_two_five hK3P1 f (.inl rfl) ha1 hd1)
          (A7_D7_adj_zero_two_five hK3P1 f (.inr (.inl rfl)) ha1
            (by simpa [show (1 + 2 : Fin 7) = 3 from rfl] using hd3))
          (part7_adj_at ha1 2)
          (A7_D7_adj_zero_two_five hK3P1 f (.inr (.inr rfl)) ha3
            (by simpa [show (3 - 2 : Fin 7) = 1 from rfl] using hd1))
          (A7_D7_adj_zero_two_five hK3P1 f (.inl rfl) ha3 hd3) (part7_adj_at ha3 2)
          (D7_adj_add_two h2K2 f hd1 (by simpa [show (1 + 2 : Fin 7) = 3 from rfl] using hd3))
          (part7_adj_at hd1 2) (part7_adj_at hd3 2)
      rcases hA13 with hA1 | hA3
      · refine colorable_c4_A1_empty h2K2 hK3P1 hC5 hK5 f hw (fun j hj3 ↦ ?_) hDcov
        by_cases hj1 : j = 1
        · rw [hj1, hA1]
        · by_cases hj2 : j = 2
          · rw [hj2, hA2]
          · exact hA j hj1 hj2 hj3
      · let f' := complCycle7Refl f
        have hA' : ∀ j : Fin 7, j ≠ 3 → A7 f' j = ∅ := fun j hj3 ↦ by
          ext u; simp only [Set.mem_empty_iff_false, iff_false]; intro hu
          have hu' : u ∈ A7 f (4 - j) := (mem_part7_complCycle7Refl maskA7_neg).mp hu
          by_cases hj1 : j = 1
          · rw [show 4 - j = 3 by subst hj1; decide, hA3] at hu'; exact hu'
          · by_cases hj2 : j = 2
            · rw [show 4 - j = 2 by subst hj2; decide, hA2] at hu'; exact hu'
            · rw [hA (4 - j) (fun h ↦ hj3 (hsub j 1 h)) (fun h ↦ hj2 (hsub j 2 h))
                (fun h ↦ hj1 (hsub j 3 h))] at hu'; exact hu'
        refine colorable_c4_A1_empty h2K2 hK3P1 hC5 hK5 f' (mem_W7_complCycle7Refl.mpr hw) hA' ?_
        rcases hDcov with h1234 | h0134 | h0123
        · refine .inr (.inr fun j hj ↦ ?_)
          rcases refl_D7_cov h1234 j hj with rfl | rfl | rfl | rfl <;> simp
        · refine .inr (.inl fun j hj ↦ ?_)
          rcases refl_D7_cov h0134 j hj with rfl | rfl | rfl | rfl <;> simp
        · refine .inl fun j hj ↦ ?_
          rcases refl_D7_cov h0123 j hj with rfl | rfl | rfl | rfl <;> simp

/-- Convenience wrapper for `\label{thm:c7bar}` from `IsReducedP5KiteFree G`. -/
theorem colorable_five_of_isReducedP5KiteFree_of_c5Free_of_cliqueFree_five_of_c9BarFree
    [Finite V] (hG : IsReducedP5KiteFree G)
    (hC5 : G.IsInducedSubgraphFree (cycleGraph 5)) (hK5 : G.CliqueFree 5)
    (hC9bar : G.IsInducedSubgraphFree (cycleGraph 9)ᶜ) : G.Colorable 5 :=
  colorable_five_of_twoK2_k3P1_c5_k5_c9BarFree hG.twoK2 hG.k3PlusP1 hC5 hK5 hC9bar

/-- **Lemma**: Every finite `(2K_2, K_3 + K_1, C_5, K_5)`-free graph
is `5`-colorable (via `\label{thm:c9bar}` and `\label{thm:c7bar}`). -/
theorem colorable_five_of_twoK2_k3P1_c5_k5 [Finite V]
    (h2K2 : G.IsInducedSubgraphFree twoK2Graph) (hK3P1 : G.IsInducedSubgraphFree k3PlusP1Graph)
    (hC5 : G.IsInducedSubgraphFree (cycleGraph 5)) (hK5 : G.CliqueFree 5) : G.Colorable 5 := by
  by_cases hC9bar : Nonempty ((cycleGraph 9)ᶜ ↪g G)
  · exact colorable_five_of_twoK2_k3P1_c5_k5_hasC9Bar h2K2 hK3P1 hC5 hK5 hC9bar
  · exact colorable_five_of_twoK2_k3P1_c5_k5_c9BarFree h2K2 hK3P1 hC5 hK5
      ((isInducedSubgraphFree_iff _ _).mpr (not_nonempty_iff.mp hC9bar))

/-- **Lemma**: Every finite `(2K_2, K_3 + K_1, C_5, K_6)`-free graph is
`7`-colorable (via `\label{lem:omega+2}` and `\label{thm:c5k5-free}`). -/
theorem colorable_seven_of_twoK2_k3P1_c5_k6 [Finite V]
    (h2K2 : G.IsInducedSubgraphFree twoK2Graph) (hK3P1 : G.IsInducedSubgraphFree k3PlusP1Graph)
    (hC5 : G.IsInducedSubgraphFree (cycleGraph 5)) (hK6 : G.CliqueFree 6) : G.Colorable 7 := by
  by_cases hEmpty : IsEmpty V
  · exact (Colorable.of_isEmpty (0 : ℕ)).mono (by omega)
  · rw [not_isEmpty_iff] at hEmpty; obtain ⟨v⟩ := hEmpty
    have hN_col : (G.induce (G.neighborSet v)).Colorable 5 :=
      colorable_five_of_twoK2_k3P1_c5_k5
        (h2K2.induce _) (hK3P1.induce _) (hC5.induce _) (hK6.induce_neighborSet v)
    have hRed : IsReducedP5KiteFree G := (isReducedP5KiteFree_iff G).mpr
      ⟨h2K2, hK3P1, isInducedSubgraphFree_c5PlusK1_of_c5 hC5⟩
    exact colorable_of_union_induce (neighbor_union_nonNeighbor G v) hN_col
      (colorable_two_induce_insert_nonNeighborSet hRed v)

/-- Convenience wrapper for `\label{thm:c5-free}` from `IsReducedP5KiteFree G`. -/
theorem colorable_seven_of_isReducedP5KiteFree_of_c5Free_of_cliqueFree_six [Finite V]
    (hG : IsReducedP5KiteFree G)
    (hC5 : G.IsInducedSubgraphFree (cycleGraph 5)) (hK6 : G.CliqueFree 6) : G.Colorable 7 :=
  colorable_seven_of_twoK2_k3P1_c5_k6 hG.twoK2 hG.k3PlusP1 hC5 hK6

end MainTheorems

end Papers.arxiv_2204_08631
