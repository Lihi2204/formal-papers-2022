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

public import Papers.arxiv_2209_05520.QuadtreeDissection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Arora–Asano Single-Color Gluing Soundness and Markovian State-Independence

Establishes the soundness and Markovian state-independence of `glueColorStep`
(`QuadtreeDissection.lean`) required for the bottom-up Arora–Asano dynamic program:

- `wallPt`, `portalPt_liftPortal1_wall`, `portalPt_liftPortal2_wall`: exact integer coordinates of
  shared-wall portals between sibling boxes.
- `allValidPairs`: finite enumeration of all canonical sorted valid portal-pair configurations,
  bounding the single-color DP state space.
- `ColorEntrySound`, `glueColorStep_sound`: cost, terminal-permutation, demand, and depot-visit
  soundness of single-color gluing.
- `glueColorStep_map_fst_eq`: exact Markovian state-independence of `glueColorStep` from walk
  payloads, justifying state deduplication (`dedupKeepMin`).
-/

public section

namespace Papers.arxiv_2209_05520

/-! ### Shared-Wall Portal Coordinates -/

/-- Scaled integer coordinates of portal index `w` on the shared wall between `b.child1` and
`b.child2`. -/
@[expose] def wallPt (m0 : ℕ) (b : DBox) (w : ℕ) : ℕ × ℕ :=
  if b.isVert then
    (2 * m0 * (b.1.1 + b.2.1 / 2), 2 * m0 * b.1.2 + w * b.2.2)
  else
    (2 * m0 * b.1.1 + w * b.2.1, 2 * m0 * (b.1.2 + b.2.2 / 2))

theorem wallPt_eq (m0 : ℕ) (b : DBox) (w : ℕ) :
    wallPt m0 b w =
      if b.isVert then
        (2 * m0 * (b.1.1 + b.2.1 / 2), 2 * m0 * b.1.2 + w * b.2.2)
      else
        (2 * m0 * b.1.1 + w * b.2.1, 2 * m0 * (b.1.2 + b.2.2 / 2)) := rfl

theorem portalPt_liftPortal1_wall {m0 : ℕ} {b : DBox} (hv : b.Valid) (hnot : b.isLeaf = false)
    {p w : ℕ} (hp : p < totalPortals m0)
    (hlift : liftPortal1 m0 b.isVert p = some (Sum.inl w)) :
    w < sidePortals m0 ∧ portalPt m0 b.child1 p = wallPt m0 b w := by
  obtain ⟨_, _, hV, hH⟩ := DBox.valid_children hv hnot
  rw [liftPortal1_eq] at hlift
  dsimp only at hlift
  set ps := sidePortals m0
  have hps_pos : 0 < ps := by dsimp only [ps]; rw [sidePortals_eq]; omega
  set s := p / ps
  set k := p % ps
  have hk_lt : k < ps := Nat.mod_lt p hps_pos
  have hs_lt : s < 4 := by
    dsimp only [s, ps]; rw [totalPortals_eq] at hp
    exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  change (if b.isVert then
      if s = 1 then some (Sum.inl k)
      else if s = 3 then some (Sum.inr (3 * ps + k))
      else if s = 0 then if k % 2 = 0 then some (Sum.inr (k / 2)) else none
      else if s = 2 then if k % 2 = 0 then some (Sum.inr (2 * ps + k / 2)) else none
      else none
    else
      if s = 2 then some (Sum.inl k)
      else if s = 0 then some (Sum.inr k)
      else if s = 1 then if k % 2 = 0 then some (Sum.inr (ps + k / 2)) else none
      else if s = 3 then if k % 2 = 0 then some (Sum.inr (3 * ps + k / 2)) else none
      else none) = some (Sum.inl w) at hlift
  cases hvf : b.isVert with
  | true =>
    simp only [hvf, ↓reduceIte] at hlift
    match hs : s with
    | 1 =>
      simp only [↓reduceIte, Option.some.injEq, Sum.inl.injEq] at hlift
      subst hlift
      refine ⟨hk_lt, ?_⟩
      simp [portalPt_eq, wallPt, DBox.child1_eq, hvf, show p / sidePortals m0 = 1 from hs,
        show p % sidePortals m0 = k from rfl]
    | 3 => simp at hlift
    | 0 =>
      simp only [show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 3 by decide, ↓reduceIte] at hlift
      by_cases hev : k % 2 = 0 <;> simp [hev] at hlift
    | 2 =>
      simp only [show (2 : ℕ) ≠ 1 by decide, show (2 : ℕ) ≠ 3 by decide,
        show (2 : ℕ) ≠ 0 by decide, ↓reduceIte] at hlift
      by_cases hev : k % 2 = 0 <;> simp [hev] at hlift
    | _ + 4 => omega
  | false =>
    simp only [hvf, Bool.false_eq_true, ↓reduceIte] at hlift
    match hs : s with
    | 2 =>
      simp only [↓reduceIte, Option.some.injEq, Sum.inl.injEq] at hlift
      subst hlift
      refine ⟨hk_lt, ?_⟩
      simp [portalPt_eq, wallPt, DBox.child1_eq, hvf, show p / sidePortals m0 = 2 from hs,
        show p % sidePortals m0 = k from rfl]
    | 0 => simp at hlift
    | 1 =>
      simp only [show (1 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at hlift
      by_cases hev : k % 2 = 0 <;> simp [hev] at hlift
    | 3 =>
      simp only [show (3 : ℕ) ≠ 2 by decide, show (3 : ℕ) ≠ 0 by decide,
        show (3 : ℕ) ≠ 1 by decide, ↓reduceIte] at hlift
      by_cases hev : k % 2 = 0 <;> simp [hev] at hlift
    | _ + 4 => omega

theorem portalPt_liftPortal2_wall {m0 : ℕ} {b : DBox} (hv : b.Valid) (hnot : b.isLeaf = false)
    {p w : ℕ} (hp : p < totalPortals m0)
    (hlift : liftPortal2 m0 b.isVert p = some (Sum.inl w)) :
    w < sidePortals m0 ∧ portalPt m0 b.child2 p = wallPt m0 b w := by
  obtain ⟨_, _, hV, hH⟩ := DBox.valid_children hv hnot
  rw [liftPortal2_eq] at hlift
  dsimp only at hlift
  set ps := sidePortals m0
  have hps_pos : 0 < ps := by dsimp only [ps]; rw [sidePortals_eq]; omega
  set s := p / ps
  set k := p % ps
  have hk_lt : k < ps := Nat.mod_lt p hps_pos
  have hs_lt : s < 4 := by
    dsimp only [s, ps]; rw [totalPortals_eq] at hp
    exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  change (if b.isVert then
      if s = 3 then some (Sum.inl k)
      else if s = 1 then some (Sum.inr (ps + k))
      else if s = 0 then if k % 2 = 0 then some (Sum.inr (m0 + k / 2)) else none
      else if s = 2 then if k % 2 = 0 then some (Sum.inr (2 * ps + (m0 + k / 2))) else none
      else none
    else
      if s = 0 then some (Sum.inl k)
      else if s = 2 then some (Sum.inr (2 * ps + k))
      else if s = 1 then if k % 2 = 0 then some (Sum.inr (ps + (m0 + k / 2))) else none
      else if s = 3 then if k % 2 = 0 then some (Sum.inr (3 * ps + (m0 + k / 2))) else none
      else none) = some (Sum.inl w) at hlift
  cases hvf : b.isVert with
  | true =>
    simp only [hvf, ↓reduceIte] at hlift
    match hs : s with
    | 3 =>
      simp only [↓reduceIte, Option.some.injEq, Sum.inl.injEq] at hlift
      subst hlift
      refine ⟨hk_lt, ?_⟩
      simp [portalPt_eq, wallPt, DBox.child2_eq, hvf, show p / sidePortals m0 = 3 from hs,
        show p % sidePortals m0 = k from rfl]
    | 1 => simp at hlift
    | 0 =>
      simp only [show (0 : ℕ) ≠ 3 by decide, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte] at hlift
      by_cases hev : k % 2 = 0 <;> simp [hev] at hlift
    | 2 =>
      simp only [show (2 : ℕ) ≠ 3 by decide, show (2 : ℕ) ≠ 1 by decide,
        show (2 : ℕ) ≠ 0 by decide, ↓reduceIte] at hlift
      by_cases hev : k % 2 = 0 <;> simp [hev] at hlift
    | _ + 4 => omega
  | false =>
    simp only [hvf, Bool.false_eq_true, ↓reduceIte] at hlift
    match hs : s with
    | 0 =>
      simp only [↓reduceIte, Option.some.injEq, Sum.inl.injEq] at hlift
      subst hlift
      refine ⟨hk_lt, ?_⟩
      simp [portalPt_eq, wallPt, DBox.child2_eq, hvf, show p / sidePortals m0 = 0 from hs,
        show p % sidePortals m0 = k from rfl]
    | 2 => simp at hlift
    | 1 =>
      simp only [show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte] at hlift
      by_cases hev : k % 2 = 0 <;> simp [hev] at hlift
    | 3 =>
      simp only [show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 2 by decide,
        show (3 : ℕ) ≠ 1 by decide, ↓reduceIte] at hlift
      by_cases hev : k % 2 = 0 <;> simp [hev] at hlift
    | _ + 4 => omega

/-! ### Canonical Pair Ordering and Finite Enumeration `allValidPairs` -/

/-- Canonical orientation of a portal pair `(p, q)` as `(min p q, max p q)`. -/
@[expose] def canonPair (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.1 ≤ p.2 then p else (p.2, p.1)

theorem canonPair_eq (p : ℕ × ℕ) :
    canonPair p = if p.1 ≤ p.2 then p else (p.2, p.1) := rfl

/-- Non-strict lexicographic order on portal pairs `ℕ × ℕ`. -/
@[expose] def pairLexLe (x y : ℕ × ℕ) : Prop :=
  x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 ≤ y.2)

theorem pairLexLe_refl (x : ℕ × ℕ) : pairLexLe x x :=
  Or.inr ⟨rfl, le_refl _⟩

theorem pairLexLe_trans {x y z : ℕ × ℕ} (h1 : pairLexLe x y) (h2 : pairLexLe y z) :
    pairLexLe x z := by
  unfold pairLexLe at *; omega

theorem pairLexLe_antisymm {x y : ℕ × ℕ} (h1 : pairLexLe x y) (h2 : pairLexLe y x) :
    x = y := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  unfold pairLexLe at *; exact Prod.ext (by omega) (by omega)

theorem pairLexLe_total (x y : ℕ × ℕ) : pairLexLe x y ∨ pairLexLe y x := by
  unfold pairLexLe; omega

theorem pairwise_perm_eq {l₁ l₂ : List (ℕ × ℕ)} (hp : l₁.Perm l₂)
    (h1 : l₁.Pairwise pairLexLe) (h2 : l₂.Pairwise pairLexLe) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact (List.Perm.nil_eq hp)
  | cons a as ih =>
    cases l₂ with
    | nil => exact absurd hp.symm (by simp)
    | cons b bs =>
      have ha_mem : a ∈ b :: bs := hp.mem_iff.mp List.mem_cons_self
      have hb_mem : b ∈ a :: as := hp.symm.mem_iff.mp List.mem_cons_self
      have hab : pairLexLe a b := by
        rcases List.mem_cons.mp hb_mem with hba_eq | hb_as
        · rw [hba_eq]; exact pairLexLe_refl a
        · exact (List.pairwise_cons.mp h1).1 b hb_as
      have hba : pairLexLe b a := by
        rcases List.mem_cons.mp ha_mem with hab_eq | ha_bs
        · rw [hab_eq]; exact pairLexLe_refl b
        · exact (List.pairwise_cons.mp h2).1 a ha_bs
      have heq : a = b := pairLexLe_antisymm hab hba
      subst heq
      congr 1
      exact ih ((List.perm_cons a).mp hp) (List.pairwise_cons.mp h1).2 (List.pairwise_cons.mp h2).2

private theorem insertPairSeg_pairwise {l : List ((ℕ × ℕ) × List (Option ℕ))}
    (hl : (l.map Prod.fst).Pairwise pairLexLe) (a : (ℕ × ℕ) × List (Option ℕ)) :
    ((insertPairSeg l a).map Prod.fst).Pairwise pairLexLe := by
  rw [insertPairSeg_eq]
  set lt : ((ℕ × ℕ) × List (Option ℕ)) → ((ℕ × ℕ) × List (Option ℕ)) → Bool :=
    fun x y => decide (x.1.1 < y.1.1 ∨ (x.1.1 = y.1.1 ∧ x.1.2 < y.1.2))
  simp only [List.map_append, List.map_cons, List.pairwise_append, List.pairwise_cons]
  have hsub1 : ((l.filter fun x => !lt a x).map Prod.fst).Pairwise pairLexLe :=
    hl.sublist ((List.filter_sublist).map Prod.fst)
  have hsub2 : ((l.filter fun x => lt a x).map Prod.fst).Pairwise pairLexLe :=
    hl.sublist ((List.filter_sublist).map Prod.fst)
  have hle1 : ∀ p ∈ (l.filter fun x => !lt a x).map Prod.fst, pairLexLe p a.1 := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    have hnot := (List.mem_filter.mp hx).2
    simp only [lt, Bool.not_eq_true', decide_eq_false_iff_not] at hnot
    unfold pairLexLe; omega
  have hle2 : ∀ p ∈ (l.filter fun x => lt a x).map Prod.fst, pairLexLe a.1 p := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    have hlt := (List.mem_filter.mp hx).2
    simp only [lt, decide_eq_true_eq] at hlt
    unfold pairLexLe; omega
  refine ⟨hsub1, ⟨hle2, hsub2⟩, fun p hp q hq => ?_⟩
  rcases List.mem_cons.mp hq with rfl | hq'
  · exact hle1 p hp
  · exact pairLexLe_trans (hle1 p hp) (hle2 q hq')

theorem sortPairSegs_pairwise (l : List ((ℕ × ℕ) × List (Option ℕ))) :
    ((sortPairSegs l).map Prod.fst).Pairwise pairLexLe := by
  rw [sortPairSegs_eq]
  suffices h : ∀ (t acc : List ((ℕ × ℕ) × List (Option ℕ))),
      (acc.map Prod.fst).Pairwise pairLexLe →
      ((t.foldl insertPairSeg acc).map Prod.fst).Pairwise pairLexLe by
    exact h _ [] (by simp)
  intro t
  induction t with
  | nil => intro acc hacc; simpa using hacc
  | cons a as ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    exact ih _ (insertPairSeg_pairwise hacc a)

theorem sortPairSegs_map_fst_perm (l : List ((ℕ × ℕ) × List (Option ℕ))) :
    ((sortPairSegs l).map Prod.fst).Perm ((l.map Prod.fst).map canonPair) := by
  have hp := (sortPairSegs_perm l).map Prod.fst
  refine hp.trans ?_
  rw [List.map_map, List.map_map]
  suffices h : Prod.fst ∘ canonPairSeg = canonPair ∘ Prod.fst by rw [h]
  funext e
  simp only [Function.comp_apply, canonPairSeg_eq, canonPair]
  split_ifs <;> rfl

theorem sortPairSegs_map_fst_eq_of_perm {l₁ l₂ : List ((ℕ × ℕ) × List (Option ℕ))}
    (hp : ((l₁.map Prod.fst).map canonPair).Perm ((l₂.map Prod.fst).map canonPair)) :
    (sortPairSegs l₁).map Prod.fst = (sortPairSegs l₂).map Prod.fst :=
  pairwise_perm_eq
    ((sortPairSegs_map_fst_perm l₁).trans (hp.trans (sortPairSegs_map_fst_perm l₂).symm))
    (sortPairSegs_pairwise l₁) (sortPairSegs_pairwise l₂)

theorem sortPairSegs_map_fst_congr {l₁ l₂ : List ((ℕ × ℕ) × List (Option ℕ))}
    (h : l₁.map Prod.fst = l₂.map Prod.fst) :
    (sortPairSegs l₁).map Prod.fst = (sortPairSegs l₂).map Prod.fst :=
  sortPairSegs_map_fst_eq_of_perm (by rw [h])

theorem sortPairSegs_canon_le (l : List ((ℕ × ℕ) × List (Option ℕ))) :
    ∀ p ∈ (sortPairSegs l).map Prod.fst, p.1 ≤ p.2 := by
  intro p hp
  have hmem := (sortPairSegs_map_fst_perm l).mem_iff.mp hp
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hmem
  unfold canonPair; split_ifs <;> omega

/-- All canonical pairs `(p, q)` with `p ≤ q < totalPortals m0`, listed in strictly increasing
lexicographic order. -/
@[expose] def allCanonPairs (m0 : ℕ) : List (ℕ × ℕ) :=
  (List.range (totalPortals m0)).flatMap fun p =>
    (List.range (totalPortals m0 - p)).map fun d => (p, p + d)

/-- All non-decreasing lists of length at most `k` drawn from an ordered pool `pool`. -/
@[expose] def nonDecLists : ℕ → List (ℕ × ℕ) → List (List (ℕ × ℕ))
  | 0, _ => [[]]
  | k + 1, pool =>
    [] :: (pool.tails.flatMap fun
      | [] => []
      | x :: xs => (nonDecLists k (x :: xs)).map (x :: ·))

/-- Finite list of all canonical sorted valid portal-pair configurations for `(m0, rSide)`. -/
@[expose] def allValidPairs (m0 rSide : ℕ) : List (List (ℕ × ℕ)) :=
  (nonDecLists (2 * rSide) (allCanonPairs m0)).filter (validPairs m0 rSide)

theorem allValidPairs_eq (m0 rSide : ℕ) :
    allValidPairs m0 rSide =
      (nonDecLists (2 * rSide) (allCanonPairs m0)).filter (validPairs m0 rSide) := rfl

private theorem mem_tails_of_append {α : Type*} (l₁ l₂ : List α) :
    l₂ ∈ (l₁ ++ l₂).tails := by
  induction l₁ with
  | nil => cases l₂ <;> simp
  | cons a as ih =>
    simp only [List.cons_append, List.tails]
    exact List.mem_cons_of_mem _ ih

private theorem mem_allCanonPairs {m0 : ℕ} {p : ℕ × ℕ}
    (hle : p.1 ≤ p.2) (hlt : p.2 < totalPortals m0) : p ∈ allCanonPairs m0 := by
  unfold allCanonPairs
  rw [List.mem_flatMap]
  refine ⟨p.1, List.mem_range.mpr (by omega), ?_⟩
  rw [List.mem_map]
  refine ⟨p.2 - p.1, List.mem_range.mpr (by omega), ?_⟩
  exact Prod.ext rfl (by omega)

private theorem allCanonPairs_strict_pairwise (m0 : ℕ) :
    (allCanonPairs m0).Pairwise (fun x y => pairLexLe x y ∧ x ≠ y) := by
  unfold allCanonPairs
  rw [List.pairwise_flatMap]
  refine ⟨fun p _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    refine List.pairwise_lt_range.imp fun {d₁ d₂} hlt => ?_
    exact ⟨Or.inr ⟨rfl, by omega⟩, fun h => by have := congrArg Prod.snd h; omega⟩
  · refine List.pairwise_lt_range.imp fun {p₁ p₂} hlt => ?_
    intro x hx y hy
    obtain ⟨d₁, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨d₂, _, rfl⟩ := List.mem_map.mp hy
    exact ⟨Or.inl hlt, fun h => by have := congrArg Prod.fst h; omega⟩

private theorem mem_nonDecLists_of_pairwise :
    ∀ {k : ℕ} {pool l : List (ℕ × ℕ)},
      pool.Pairwise (fun x y => pairLexLe x y ∧ x ≠ y) →
      l.length ≤ k →
      (∀ x ∈ l, x ∈ pool) →
      l.Pairwise pairLexLe →
      l ∈ nonDecLists k pool
  | _, pool, [], _, _, _, _ => by
    cases ‹ℕ› <;> simp [nonDecLists]
  | 0, _, _ :: _, _, hlen, _, _ => by simp at hlen
  | k + 1, pool, a :: as, hpool, hlen, hsub, hpw => by
    simp only [nonDecLists, List.mem_cons, List.mem_flatMap]
    right
    have ha : a ∈ pool := hsub a List.mem_cons_self
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha
    refine ⟨a :: l₂, mem_tails_of_append l₁ (a :: l₂), ?_⟩
    rw [List.mem_map]
    have hpool' : (a :: l₂).Pairwise (fun x y => pairLexLe x y ∧ x ≠ y) :=
      hpool.sublist (List.sublist_append_right l₁ (a :: l₂))
    have hsub' : ∀ x ∈ as, x ∈ a :: l₂ := by
      intro x hx
      have hx_mem : x ∈ l₁ ++ a :: l₂ := hsub x (List.mem_cons_of_mem a hx)
      rcases List.mem_append.mp hx_mem with hx1 | hx2
      · exfalso
        have hax : pairLexLe a x := (List.pairwise_cons.mp hpw).1 x hx
        have hxa := (List.pairwise_append.mp hpool).2.2 x hx1 a List.mem_cons_self
        exact hxa.2 (pairLexLe_antisymm hxa.1 hax)
      · exact hx2
    exact ⟨as, mem_nonDecLists_of_pairwise hpool' (by simpa using hlen) hsub'
      (List.pairwise_cons.mp hpw).2, rfl⟩

theorem mem_allValidPairs_of_valid_sorted {m0 rSide : ℕ} {pairs : List (ℕ × ℕ)}
    (hv : validPairs m0 rSide pairs = true)
    (hle : ∀ p ∈ pairs, p.1 ≤ p.2)
    (hpw : pairs.Pairwise pairLexLe) :
    pairs ∈ allValidPairs m0 rSide := by
  unfold allValidPairs
  rw [List.mem_filter]
  refine ⟨?_, hv⟩
  rw [validPairs_eq] at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
  refine mem_nonDecLists_of_pairwise (allCanonPairs_strict_pairwise m0) hv.1.1.2
    (fun p hp => mem_allCanonPairs (hle p hp) (hv.1.2 p hp).2) hpw

theorem sortPairSegs_mem_allValidPairs {m0 rSide : ℕ}
    {l : List ((ℕ × ℕ) × List (Option ℕ))}
    (hv : validPairs m0 rSide ((sortPairSegs l).map Prod.fst) = true) :
    (sortPairSegs l).map Prod.fst ∈ allValidPairs m0 rSide :=
  mem_allValidPairs_of_valid_sorted hv (sortPairSegs_canon_le l) (sortPairSegs_pairwise l)

/-! ### Single-Color Soundness (`ColorEntrySound` and `glueColorStep_sound`) -/

/-- Soundness invariant for a single-color DP entry `(st, walks)` with real cost bound `realCost`
on a valid dissection box `b`. -/
@[expose] def ColorEntrySound (m0 rSide maxDem : ℕ) (nodePos : Option ℕ → Plane)
    (demMap : ℕ → ℕ) (b : DBox) (st : ColorState)
    (walks : List (List (Option ℕ))) (realCost : ℝ) : Prop :=
  let mode := st.1.1.1
  let hasDepot := st.1.1.2
  let pairs := st.1.2
  let dem := st.2
  dem ≤ maxDem ∧
  0 ≤ realCost ∧
  dem = ((walks.flatten.filterMap id).map demMap).sum ∧
  hasDepot = walks.flatten.any Option.isNone ∧
  ( (mode = 0 ∧ hasDepot = false ∧ pairs = [] ∧ walks = [] ∧ dem = 0) ∨
    (mode = 1 ∧ hasDepot = true ∧ pairs = [] ∧
      ∃ w, walks = [w] ∧
        tourCostPoints (nodePos none)
          ((rotateClosedToTour w).map (nodePos ∘ some)) ≤ realCost) ∨
    (mode = 2 ∧ validPairs m0 rSide pairs = true ∧ walks.length = pairs.length ∧
      ((pairs.zip walks).map fun e =>
        walkCostPoints (natPtToPlane (portalPt m0 b e.1.1))
          (e.2.map nodePos) (natPtToPlane (portalPt m0 b e.1.2))).sum ≤ realCost) )

private theorem perm_any_isNone {l₁ l₂ : List (Option ℕ)} (h : l₁.Perm l₂) :
    l₁.any Option.isNone = l₂.any Option.isNone := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  exact ⟨fun ⟨x, hx, hxn⟩ => ⟨x, h.mem_iff.mp hx, hxn⟩,
    fun ⟨x, hx, hxn⟩ => ⟨x, h.symm.mem_iff.mp hx, hxn⟩⟩

private theorem perm_sum_dem {l₁ l₂ : List (Option ℕ)} (h : l₁.Perm l₂) (demMap : ℕ → ℕ) :
    ((l₁.filterMap id).map demMap).sum = ((l₂.filterMap id).map demMap).sum :=
  ((h.filterMap id).map demMap).sum_eq

private def wallsOfRaw (L : List ((Option (Sum ℕ ℕ) × Option (Sum ℕ ℕ)) × List (Option ℕ))) :
    List ℕ :=
  L.flatMap fun e =>
    (match e.1.1 with | some (Sum.inl w) => [w] | _ => []) ++
    (match e.1.2 with | some (Sum.inl w) => [w] | _ => [])

private theorem wallsOfRaw_length_eq (L : List ((Option (Sum ℕ ℕ) × Option (Sum ℕ ℕ)) ×
    List (Option ℕ))) :
    (wallsOfRaw L).length =
      (L.flatMap fun x =>
        (match x.1.1 with | some (Sum.inl _) => [0] | _ => []) ++
        (match x.1.2 with | some (Sum.inl _) => [0] | _ => [])).length := by
  induction L with
  | nil => simp [wallsOfRaw]
  | cons e es ih =>
    simp only [wallsOfRaw, List.flatMap_cons, List.length_append] at ih ⊢
    rw [ih]
    congr 1
    cases e.1.1 with
    | none =>
      cases e.1.2 with
      | none => simp
      | some s2 => cases s2 <;> simp
    | some s1 =>
      cases s1 <;> cases e.1.2 with
      | none => simp
      | some s2 => cases s2 <;> simp

private theorem wallsOfRaw_getD_fst
    {L : List ((Option (Sum ℕ ℕ) × Option (Sum ℕ ℕ)) × List (Option ℕ))}
    {i : ℕ} (hi : i < L.length) {w : ℕ} (hw : (L[i]'hi).1.1 = some (Sum.inl w)) :
    let wPrev := (wallsOfRaw (L.take i)).length
    wPrev < (wallsOfRaw L).length ∧ (wallsOfRaw L).getD wPrev 0 = w := by
  intro wPrev
  have hsplit : L = L.take i ++ (L[i]'hi) :: L.drop (i + 1) := by
    rw [List.cons_getElem_drop_succ (h := hi), List.take_append_drop]
  have hwL : wallsOfRaw L = wallsOfRaw (L.take i) ++
      (w :: (match (L[i]'hi).1.2 with | some (Sum.inl w2) => [w2] | _ => [])) ++
      wallsOfRaw (L.drop (i + 1)) := by
    unfold wallsOfRaw
    conv_lhs => rw [hsplit]
    simp only [List.flatMap_append, List.flatMap_cons, hw, List.cons_append, List.nil_append,
      List.append_assoc]
  rw [hwL]
  constructor
  · simp [wPrev]
  · rw [List.append_assoc, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (le_refl _)]
    simp

private theorem wallsOfRaw_getD_snd
    {L : List ((Option (Sum ℕ ℕ) × Option (Sum ℕ ℕ)) × List (Option ℕ))}
    {i : ℕ} (hi : i < L.length) {w : ℕ} (hw : (L[i]'hi).1.2 = some (Sum.inl w)) :
    let wPrev := (wallsOfRaw (L.take i)).length
    let wInc := match (L[i]'hi).1.1 with | some (Sum.inl _) => 1 | _ => 0
    wPrev + wInc < (wallsOfRaw L).length ∧ (wallsOfRaw L).getD (wPrev + wInc) 0 = w := by
  intro wPrev wInc
  have hsplit : L = L.take i ++ (L[i]'hi) :: L.drop (i + 1) := by
    rw [List.cons_getElem_drop_succ (h := hi), List.take_append_drop]
  have hwL : wallsOfRaw L = wallsOfRaw (L.take i) ++
      ((match (L[i]'hi).1.1 with | some (Sum.inl w1) => [w1] | _ => []) ++ [w]) ++
      wallsOfRaw (L.drop (i + 1)) := by
    unfold wallsOfRaw
    conv_lhs => rw [hsplit]
    simp only [List.flatMap_append, List.flatMap_cons, hw, List.append_assoc]
  have hpre_len : (wallsOfRaw (L.take i) ++
      (match (L[i]'hi).1.1 with | some (Sum.inl w1) => [w1] | _ => [])).length = wPrev + wInc := by
    simp only [List.length_append, wPrev, wInc]
    cases (L[i]'hi).1.1 with
    | none => simp
    | some s1 => cases s1 <;> simp
  rw [hwL]
  have hrew : wallsOfRaw (L.take i) ++
      ((match (L[i]'hi).1.1 with | some (Sum.inl w1) => [w1] | _ => []) ++ [w]) ++
      wallsOfRaw (L.drop (i + 1)) =
      (wallsOfRaw (L.take i) ++
        (match (L[i]'hi).1.1 with | some (Sum.inl w1) => [w1] | _ => [])) ++
      (w :: wallsOfRaw (L.drop (i + 1))) := by simp [List.append_assoc]
  rw [hrew]
  constructor
  · rw [List.length_append, hpre_len]; simp
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hpre_len]
    simp

private theorem map_fst_zipIdx_eq {α : Type*} (L : List α) :
    L.zipIdx.map Prod.fst = L := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

private theorem flatMap_zipIdx_snd {α β : Type*} (L : List (α × List β))
    (f : (α × List β) × ℕ → GlueEnd × GlueEnd) :
    ((L.zipIdx.map fun pe => (f pe, pe.1.2)).flatMap Prod.snd) = L.flatMap Prod.snd := by
  rw [List.flatMap_map]
  have h : ((L.zipIdx).flatMap fun pe => pe.1.2) = ((L.zipIdx.map Prod.fst).flatMap Prod.snd) := by
    rw [List.flatMap_map]
  rw [h, map_fst_zipIdx_eq]

private theorem zip_flatMap_snd {α β : Type*} (a : List α) (b : List (List β))
    (hlen : b.length = a.length) :
    ((a.zip b).flatMap Prod.snd) = b.flatten := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.zip_cons_cons, List.flatMap_cons, List.flatten_cons]
      rw [ih ys (by simpa using hlen)]

theorem glueColorStep_sound {m0 rSide maxDem : ℕ} {nodePos : Option ℕ → Plane}
    {demMap : ℕ → ℕ} {b : DBox} (hv : b.Valid) (hnot : b.isLeaf = false)
    {c1 c2 cP : ColorState × List (List (Option ℕ))} {cost1 cost2 : ℝ}
    (hs1 : ColorEntrySound m0 rSide maxDem nodePos demMap b.child1 c1.1 c1.2 cost1)
    (hs2 : ColorEntrySound m0 rSide maxDem nodePos demMap b.child2 c2.1 c2.2 cost2)
    (hmem : cP ∈ glueColorStep m0 rSide maxDem b.isVert c1 c2) :
    ColorEntrySound m0 rSide maxDem nodePos demMap b cP.1 cP.2 (cost1 + cost2) ∧
      cP.2.flatten.Perm (c1.2.flatten ++ c2.2.flatten) := by
  obtain ⟨hd1_le, hcost1_nn, hd1_eq, hhd1_eq, hcase1⟩ := hs1
  obtain ⟨hd2_le, hcost2_nn, hd2_eq, hhd2_eq, hcase2⟩ := hs2
  rw [glueColorStep_eq] at hmem
  dsimp only at hmem
  by_cases hdem : maxDem < c1.1.2 + c2.1.2
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hdem)] at hmem; simp at hmem
  rw [ite_eq_right_of_eq_false _ _ (eq_false hdem)] at hmem
  by_cases h00 : c1.1.1.1.1 = 0 ∧ c2.1.1.1.1 = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h00)] at hmem
    simp only [List.mem_singleton] at hmem; subst hmem
    rcases hcase1 with ⟨_, hhd1, hp1, hw1, hd1⟩ | ⟨hm1, _⟩ | ⟨hm1, _⟩
    · rcases hcase2 with ⟨_, hhd2, hp2, hw2, hd2⟩ | ⟨hm2, _⟩ | ⟨hm2, _⟩
      · refine ⟨⟨by dsimp; omega, by linarith, by simp, by simp,
          Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩⟩, ?_⟩
        simp [hw1, hw2]
      · omega
      · omega
    · omega
    · omega
  rw [ite_eq_right_of_eq_false _ _ (eq_false h00)] at hmem
  by_cases h10 : c1.1.1.1.1 = 1 ∧ c2.1.1.1.1 = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h10)] at hmem
    rcases hcase1 with ⟨hm1, _⟩ | ⟨_, hhd1, hp1, w1, hw1, htc1⟩ | ⟨hm1, _⟩
    · omega
    · rcases hcase2 with ⟨_, hhd2, hp2, hw2, hd2⟩ | ⟨hm2, _⟩ | ⟨hm2, _⟩
      · simp only [hhd1, ↓reduceIte, List.mem_singleton] at hmem; subst hmem
        refine ⟨⟨by dsimp; omega, by linarith, hd1_eq, by dsimp; rw [← hhd1, hhd1_eq],
          Or.inr (Or.inl ⟨rfl, rfl, rfl, w1, hw1, by linarith⟩)⟩, ?_⟩
        simp [hw2]
      · omega
      · omega
    · omega
  rw [ite_eq_right_of_eq_false _ _ (eq_false h10)] at hmem
  by_cases h01 : c1.1.1.1.1 = 0 ∧ c2.1.1.1.1 = 1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h01)] at hmem
    rcases hcase2 with ⟨hm2, _⟩ | ⟨_, hhd2, hp2, w2, hw2, htc2⟩ | ⟨hm2, _⟩
    · omega
    · rcases hcase1 with ⟨_, hhd1, hp1, hw1, hd1⟩ | ⟨hm1, _⟩ | ⟨hm1, _⟩
      · simp only [hhd2, ↓reduceIte, List.mem_singleton] at hmem; subst hmem
        refine ⟨⟨by dsimp; omega, by linarith, hd2_eq, by dsimp; rw [← hhd2, hhd2_eq],
          Or.inr (Or.inl ⟨rfl, rfl, rfl, w2, hw2, by linarith⟩)⟩, ?_⟩
        simp [hw1]
      · omega
      · omega
    · omega
  rw [ite_eq_right_of_eq_false _ _ (eq_false h01)] at hmem
  by_cases h1or : c1.1.1.1.1 = 1 ∨ c2.1.1.1.1 = 1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1or)] at hmem; simp at hmem
  rw [ite_eq_right_of_eq_false _ _ (eq_false h1or)] at hmem
  -- Now neither mode is 1, so each child is mode 0 or mode 2.
  have h1_info : c1.2.length = c1.1.1.2.length ∧
      (∀ p ∈ c1.1.1.2, p.1 < totalPortals m0 ∧ p.2 < totalPortals m0) ∧
      ((c1.1.1.2.zip c1.2).map fun e =>
        walkCostPoints (natPtToPlane (portalPt m0 b.child1 e.1.1))
          (e.2.map nodePos) (natPtToPlane (portalPt m0 b.child1 e.1.2))).sum ≤ cost1 := by
    rcases hcase1 with ⟨_, _, hp1, hw1, _⟩ | ⟨hm1, _⟩ | ⟨_, hv1, hlen1, hsum1⟩
    · simp [hp1, hw1, hcost1_nn]
    · exact absurd (Or.inl hm1) h1or
    · rw [validPairs_eq] at hv1
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv1
      exact ⟨hlen1, hv1.1.2, hsum1⟩
  have h2_info : c2.2.length = c2.1.1.2.length ∧
      (∀ p ∈ c2.1.1.2, p.1 < totalPortals m0 ∧ p.2 < totalPortals m0) ∧
      ((c2.1.1.2.zip c2.2).map fun e =>
        walkCostPoints (natPtToPlane (portalPt m0 b.child2 e.1.1))
          (e.2.map nodePos) (natPtToPlane (portalPt m0 b.child2 e.1.2))).sum ≤ cost2 := by
    rcases hcase2 with ⟨_, _, hp2, hw2, _⟩ | ⟨hm2, _⟩ | ⟨_, hv2, hlen2, hsum2⟩
    · simp [hp2, hw2, hcost2_nn]
    · exact absurd (Or.inr hm2) h1or
    · rw [validPairs_eq] at hv2
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv2
      exact ⟨hlen2, hv2.1.2, hsum2⟩
  set raw1 := (c1.1.1.2.zip c1.2).map fun e =>
    ((liftPortal1 m0 b.isVert e.1.1, liftPortal1 m0 b.isVert e.1.2), e.2)
  set raw2 := (c2.1.1.2.zip c2.2).map fun e =>
    ((liftPortal2 m0 b.isVert e.1.1, liftPortal2 m0 b.isVert e.1.2), e.2)
  by_cases hbadSome :
      ((!(raw1.all fun e => e.1.1.isSome && e.1.2.isSome)) ||
       (!(raw2.all fun e => e.1.1.isSome && e.1.2.isSome))) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hbadSome)] at hmem; simp at hmem
  rw [ite_eq_right_of_eq_false _ _ (eq_false hbadSome)] at hmem
  have hall1 : ∀ e ∈ raw1, e.1.1.isSome = true ∧ e.1.2.isSome = true := by
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false,
      List.all_eq_true, Bool.and_eq_true] at hbadSome
    exact hbadSome.1
  have hall2 : ∀ e ∈ raw2, e.1.1.isSome = true ∧ e.1.2.isSome = true := by
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false,
      List.all_eq_true, Bool.and_eq_true] at hbadSome
    exact hbadSome.2
  set walls1 := wallsOfRaw raw1
  set walls2 := wallsOfRaw raw2
  set a := walls1.length
  by_cases hbadA : walls2.length ≠ a ∨ rSide < a
  · erw [ite_eq_left_of_eq_true _ _ (eq_true hbadA)] at hmem; simp at hmem
  erw [ite_eq_right_of_eq_false _ _ (eq_false hbadA)] at hmem
  obtain ⟨hw2_len, ha_le⟩ : walls2.length = a ∧ a ≤ rSide := by omega
  -- Extract the witness permutation `π` from `filterMap`.
  rw [List.mem_filterMap] at hmem
  obtain ⟨π, hπ_mem, hπ_some⟩ := hmem
  have hπ_perm : π.Perm (List.range a) := by
    have ha_lt : a < (permsTable rSide).length := by simp [permsTable_eq]; omega
    change π ∈ (permsTable rSide).getD a [] at hπ_mem
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha_lt, Option.getD_some] at hπ_mem
    simp only [permsTable_eq, List.getElem_map, List.getElem_range, permsOfLen_eq] at hπ_mem
    exact (mem_allPermsList_iff (List.range a) π).mp hπ_mem
  have hπ_len : π.length = a := by rw [hπ_perm.length_eq, List.length_range]
  set okWall := (List.range a).all fun k =>
    decide (walls1.getD k 0 = walls2.getD (π.getD k 0) 0)
  by_cases hok : (!okWall) = true
  · erw [ite_eq_left_of_eq_true _ _ (eq_true hok)] at hπ_some; simp at hπ_some
  erw [ite_eq_right_of_eq_false _ _ (eq_false hok)] at hπ_some
  have hok_all : ∀ k < a, walls1.getD k 0 = walls2.getD (π.getD k 0) 0 := by
    intro k hk
    have hokT : okWall = true := by cases h : okWall <;> simp_all
    exact of_decide_eq_true (List.all_eq_true.mp hokT k (List.mem_range.mpr hk))
  -- Define `endPos` matching both child1 and child2 portals identically.
  let endPos : GlueEnd → Plane := fun e =>
    if e.1 = 0 then natPtToPlane (wallPt m0 b (walls1.getD e.2 0))
    else natPtToPlane (portalPt m0 b e.2)
  set segs1 : List GlueSeg := (raw1.zipIdx).map fun pe =>
    let i := pe.2
    let e := pe.1
    let wPrev := ((raw1.take i).flatMap fun x =>
      (match x.1.1 with | some (Sum.inl _) => [0] | _ => []) ++
      (match x.1.2 with | some (Sum.inl _) => [0] | _ => [])).length
    let e1 : GlueEnd := match e.1.1 with
      | some (Sum.inl _) => (0, 0 + wPrev)
      | some (Sum.inr pP) => (1 + 0 + 2 * i, pP)
      | none => (0, 0)
    let wInc := match e.1.1 with | some (Sum.inl _) => 1 | _ => 0
    let e2 : GlueEnd := match e.1.2 with
      | some (Sum.inl _) => (0, 0 + wPrev + wInc)
      | some (Sum.inr pP) => (1 + 0 + 2 * i + 1, pP)
      | none => (0, 0)
    ((e1, e2), e.2)
  set oOff2 := 2 * raw1.length
  set segs2 : List GlueSeg := (raw2.zipIdx).map fun pe =>
    let i := pe.2
    let e := pe.1
    let wPrev := ((raw2.take i).flatMap fun x =>
      (match x.1.1 with | some (Sum.inl _) => [0] | _ => []) ++
      (match x.1.2 with | some (Sum.inl _) => [0] | _ => [])).length
    let e1 : GlueEnd := match e.1.1 with
      | some (Sum.inl _) => (0, π.idxOf wPrev)
      | some (Sum.inr pP) => (1 + oOff2 + 2 * i, pP)
      | none => (0, 0)
    let wInc := match e.1.1 with | some (Sum.inl _) => 1 | _ => 0
    let e2 : GlueEnd := match e.1.2 with
      | some (Sum.inl _) => (0, π.idxOf (wPrev + wInc))
      | some (Sum.inr pP) => (1 + oOff2 + 2 * i + 1, pP)
      | none => (0, 0)
    ((e1, e2), e.2)
  have hcost_segs1 : (segs1.map (segWalkCost endPos nodePos)).sum ≤ cost1 := by
    refine le_trans (le_of_eq ?_) h1_info.2.2
    have hzip_len : (c1.1.1.2.zip c1.2).length = raw1.length := by simp [raw1]
    congr 1
    apply List.ext_getElem
    · simp [segs1, hzip_len]
    · intro i h1 h2
      simp only [segs1, List.length_map, List.length_zipIdx] at h1
      have hi_z : i < (c1.1.1.2.zip c1.2).length := by omega
      have hi_p : i < c1.1.1.2.length := by
        rw [List.length_zip, h1_info.1, min_self] at hi_z; exact hi_z
      have hpair_lt := h1_info.2.1 (c1.1.1.2[i]'hi_p) (List.getElem_mem hi_p)
      have hraw_eq : raw1[i]'h1 =
          ((liftPortal1 m0 b.isVert (c1.1.1.2[i]'hi_p).1,
            liftPortal1 m0 b.isVert (c1.1.1.2[i]'hi_p).2),
            (c1.1.1.2.zip c1.2)[i].2) := by
        simp [raw1, List.getElem_zip]
      have hpair_eq : ((c1.1.1.2.zip c1.2)[i]'hi_z).1 = c1.1.1.2[i]'hi_p := by
        simp [List.getElem_zip]
      simp only [segs1, List.getElem_map, List.getElem_zipIdx, zero_add, segWalkCost_eq]
      rw [hpair_eq]
      have hwPrev_eq : ((raw1.take i).flatMap fun x =>
          (match x.1.1 with | some (Sum.inl _) => [0] | _ => []) ++
          (match x.1.2 with | some (Sum.inl _) => [0] | _ => [])).length =
          (wallsOfRaw (raw1.take i)).length := (wallsOfRaw_length_eq (raw1.take i)).symm
      have h1_some := hall1 (raw1[i]'h1) (List.getElem_mem h1)
      have he1_eq : endPos (match (raw1[i]'h1).1.1 with
          | some (Sum.inl _) => (0, ((raw1.take i).flatMap fun x =>
              (match x.1.1 with | some (Sum.inl _) => [0] | _ => []) ++
              (match x.1.2 with | some (Sum.inl _) => [0] | _ => [])).length)
          | some (Sum.inr pP) => (1 + 0 + 2 * i, pP)
          | none => (0, 0)) =
          natPtToPlane (portalPt m0 b.child1 (c1.1.1.2[i]'hi_p).1) := by
        cases hlp : (raw1[i]'h1).1.1 with
        | none => rw [hlp] at h1_some; simp at h1_some
        | some s1 =>
          have hlp' : liftPortal1 m0 b.isVert (c1.1.1.2[i]'hi_p).1 = some s1 := by
            rw [hraw_eq] at hlp; exact hlp
          cases s1 with
            | inl w =>
              have hwg := wallsOfRaw_getD_fst h1 hlp
              have hpt := (portalPt_liftPortal1_wall hv hnot hpair_lt.1 hlp').2
              simp only [endPos, ↓reduceIte, hwPrev_eq, walls1, hwg.2, hpt]
            | inr pP =>
              have hpt := (portalPt_liftPortal1_outer hv hnot hpair_lt.1 hlp').2
              have hne : 1 + 0 + 2 * i ≠ 0 := by omega
              simp only [endPos, hne, ↓reduceIte, hpt]
      have he2_eq : endPos (match (raw1[i]'h1).1.2 with
          | some (Sum.inl _) => (0, ((raw1.take i).flatMap fun x =>
              (match x.1.1 with | some (Sum.inl _) => [0] | _ => []) ++
              (match x.1.2 with | some (Sum.inl _) => [0] | _ => [])).length +
              match (raw1[i]'h1).1.1 with | some (Sum.inl _) => 1 | _ => 0)
          | some (Sum.inr pP) => (1 + 0 + 2 * i + 1, pP)
          | none => (0, 0)) =
          natPtToPlane (portalPt m0 b.child1 (c1.1.1.2[i]'hi_p).2) := by
        cases hlp : (raw1[i]'h1).1.2 with
        | none => rw [hlp] at h1_some; simp at h1_some
        | some s2 =>
          have hlp' : liftPortal1 m0 b.isVert (c1.1.1.2[i]'hi_p).2 = some s2 := by
            rw [hraw_eq] at hlp; exact hlp
          cases s2 with
          | inl w =>
            have hwg := wallsOfRaw_getD_snd h1 hlp
            have hpt := (portalPt_liftPortal1_wall hv hnot hpair_lt.2 hlp').2
            simp only [endPos, ↓reduceIte, hwPrev_eq, walls1, hwg.2, hpt]
          | inr pP =>
            have hpt := (portalPt_liftPortal1_outer hv hnot hpair_lt.2 hlp').2
            have hne : 1 + 0 + 2 * i + 1 ≠ 0 := by omega
            simp only [endPos, hne, ↓reduceIte, hpt]
      have hwalk_eq : (raw1[i]'h1).2 = ((c1.1.1.2.zip c1.2)[i]'hi_z).2 := by
        rw [hraw_eq]
      rw [he1_eq, he2_eq, hwalk_eq]
  have hcost_segs2 : (segs2.map (segWalkCost endPos nodePos)).sum ≤ cost2 := by
    refine le_trans (le_of_eq ?_) h2_info.2.2
    have hzip_len : (c2.1.1.2.zip c2.2).length = raw2.length := by simp [raw2]
    have hidx_wall : ∀ j < a, walls1.getD (π.idxOf j) 0 = walls2.getD j 0 := by
      intro j hj
      have hj_mem : j ∈ π := hπ_perm.mem_iff.mpr (List.mem_range.mpr hj)
      have hidx_lt : π.idxOf j < a := by rw [← hπ_len]; exact List.idxOf_lt_length_of_mem hj_mem
      have hget : π.getD (π.idxOf j) 0 = j := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        exact List.getElem_idxOf (by omega)
      rw [hok_all (π.idxOf j) hidx_lt, hget]
    congr 1
    apply List.ext_getElem
    · simp [segs2, hzip_len]
    · intro i h1 h2
      simp only [segs2, List.length_map, List.length_zipIdx] at h1
      have hi_z : i < (c2.1.1.2.zip c2.2).length := by omega
      have hi_p : i < c2.1.1.2.length := by
        rw [List.length_zip, h2_info.1, min_self] at hi_z; exact hi_z
      have hpair_lt := h2_info.2.1 (c2.1.1.2[i]'hi_p) (List.getElem_mem hi_p)
      have hraw_eq : raw2[i]'h1 =
          ((liftPortal2 m0 b.isVert (c2.1.1.2[i]'hi_p).1,
            liftPortal2 m0 b.isVert (c2.1.1.2[i]'hi_p).2),
            (c2.1.1.2.zip c2.2)[i].2) := by
        simp [raw2, List.getElem_zip]
      have hpair_eq : ((c2.1.1.2.zip c2.2)[i]'hi_z).1 = c2.1.1.2[i]'hi_p := by
        simp [List.getElem_zip]
      simp only [segs2, List.getElem_map, List.getElem_zipIdx, zero_add, segWalkCost_eq]
      rw [hpair_eq]
      have hwPrev_eq : ((raw2.take i).flatMap fun x =>
          (match x.1.1 with | some (Sum.inl _) => [0] | _ => []) ++
          (match x.1.2 with | some (Sum.inl _) => [0] | _ => [])).length =
          (wallsOfRaw (raw2.take i)).length := (wallsOfRaw_length_eq (raw2.take i)).symm
      have h2_some := hall2 (raw2[i]'h1) (List.getElem_mem h1)
      have he1_eq : endPos (match (raw2[i]'h1).1.1 with
          | some (Sum.inl _) => (0, π.idxOf ((raw2.take i).flatMap fun x =>
              (match x.1.1 with | some (Sum.inl _) => [0] | _ => []) ++
              (match x.1.2 with | some (Sum.inl _) => [0] | _ => [])).length)
          | some (Sum.inr pP) => (1 + oOff2 + 2 * i, pP)
          | none => (0, 0)) =
          natPtToPlane (portalPt m0 b.child2 (c2.1.1.2[i]'hi_p).1) := by
        cases hlp : (raw2[i]'h1).1.1 with
        | none => rw [hlp] at h2_some; simp at h2_some
        | some s1 =>
          have hlp' : liftPortal2 m0 b.isVert (c2.1.1.2[i]'hi_p).1 = some s1 := by
            rw [hraw_eq] at hlp; exact hlp
          cases s1 with
          | inl w =>
            have hwg := wallsOfRaw_getD_fst h1 hlp
            have hpt := (portalPt_liftPortal2_wall hv hnot hpair_lt.1 hlp').2
            have hwlt : (wallsOfRaw (raw2.take i)).length < a := by rw [← hw2_len]; exact hwg.1
            simp only [endPos, ↓reduceIte, hwPrev_eq, hidx_wall _ hwlt, walls2, hwg.2, hpt]
          | inr pP =>
            have hpt := (portalPt_liftPortal2_outer hv hnot hpair_lt.1 hlp').2
            have hne : 1 + oOff2 + 2 * i ≠ 0 := by omega
            simp only [endPos, hne, ↓reduceIte, hpt]
      have he2_eq : endPos (match (raw2[i]'h1).1.2 with
          | some (Sum.inl _) => (0, π.idxOf (((raw2.take i).flatMap fun x =>
              (match x.1.1 with | some (Sum.inl _) => [0] | _ => []) ++
              (match x.1.2 with | some (Sum.inl _) => [0] | _ => [])).length +
              match (raw2[i]'h1).1.1 with | some (Sum.inl _) => 1 | _ => 0))
          | some (Sum.inr pP) => (1 + oOff2 + 2 * i + 1, pP)
          | none => (0, 0)) =
          natPtToPlane (portalPt m0 b.child2 (c2.1.1.2[i]'hi_p).2) := by
        cases hlp : (raw2[i]'h1).1.2 with
        | none => rw [hlp] at h2_some; simp at h2_some
        | some s2 =>
          have hlp' : liftPortal2 m0 b.isVert (c2.1.1.2[i]'hi_p).2 = some s2 := by
            rw [hraw_eq] at hlp; exact hlp
          cases s2 with
          | inl w =>
            have hwg := wallsOfRaw_getD_snd h1 hlp
            have hpt := (portalPt_liftPortal2_wall hv hnot hpair_lt.2 hlp').2
            have hwlt : (wallsOfRaw (raw2.take i)).length +
                (match (raw2[i]'h1).1.1 with | some (Sum.inl _) => 1 | _ => 0) < a := by
              rw [← hw2_len]; exact hwg.1
            simp only [endPos, ↓reduceIte, hwPrev_eq, hidx_wall _ hwlt, walls2, hwg.2, hpt]
          | inr pP =>
            have hpt := (portalPt_liftPortal2_outer hv hnot hpair_lt.2 hlp').2
            have hne : 1 + oOff2 + 2 * i + 1 ≠ 0 := by omega
            simp only [endPos, hne, ↓reduceIte, hpt]
      have hwalk_eq : (raw2[i]'h1).2 = ((c2.1.1.2.zip c2.2)[i]'hi_z).2 := by
        rw [hraw_eq]
      rw [he1_eq, he2_eq, hwalk_eq]
  have hflat12 : (segs1 ++ segs2).flatMap Prod.snd = c1.2.flatten ++ c2.2.flatten := by
    rw [List.flatMap_append]
    congr 1
    · rw [show segs1.flatMap Prod.snd = raw1.flatMap Prod.snd from flatMap_zipIdx_snd raw1 _]
      simp only [raw1, List.flatMap_map]
      exact zip_flatMap_snd c1.1.1.2 c1.2 h1_info.1
    · rw [show segs2.flatMap Prod.snd = raw2.flatMap Prod.snd from flatMap_zipIdx_snd raw2 _]
      simp only [raw2, List.flatMap_map]
      exact zip_flatMap_snd c2.1.1.2 c2.2 h2_info.1
  have hsum_segs : ((segs1 ++ segs2).map (segWalkCost endPos nodePos)).sum ≤ cost1 + cost2 := by
    rw [List.map_append, List.sum_append]; linarith
  change (match contractAll a (segs1 ++ segs2) with
    | none => none
    | some (Sum.inr w) =>
      if (c1.1.1.1.2 || c2.1.1.1.2) = true then
        some ((((1, true), []), c1.1.2 + c2.1.2), [w])
      else none
    | some (Sum.inl finalSegs) =>
      if (!(finalSegs.all fun s => decide (0 < s.1.1.1 ∧ 0 < s.1.2.1))) = true then none
      else
        let sorted := sortPairSegs (finalSegs.map fun s => ((s.1.1.2, s.1.2.2), s.2))
        let pairsP := sorted.map Prod.fst
        let walksP := sorted.map Prod.snd
        if validPairs m0 rSide pairsP = true then
          some ((((2, c1.1.1.1.2 || c2.1.1.1.2), pairsP), c1.1.2 + c2.1.2), walksP)
        else none) = some cP at hπ_some
  cases hcon : contractAll a (segs1 ++ segs2) with
  | none => rw [hcon] at hπ_some; simp at hπ_some
  | some res =>
    rw [hcon] at hπ_some
    have hsound := contractAll_sound endPos nodePos hcon
    cases res with
    | inr w =>
      dsimp only at hπ_some hsound
      by_cases hhd : (c1.1.1.1.2 || c2.1.1.1.2) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hhd), Option.some.injEq] at hπ_some
        subst hπ_some
        have hw_perm : w.Perm (c1.2.flatten ++ c2.2.flatten) := by
          rw [← hflat12]; exact hsound.2
        have hw_any : w.any Option.isNone = true := by
          rw [perm_any_isNone hw_perm, List.any_append, ← hhd1_eq, ← hhd2_eq]; exact hhd
        have hw_dem : c1.1.2 + c2.1.2 = ((w.filterMap id).map demMap).sum := by
          rw [perm_sum_dem hw_perm demMap, List.filterMap_append, List.map_append,
            List.sum_append, hd1_eq, hd2_eq]
        refine ⟨⟨by dsimp; omega, by linarith, by simpa using hw_dem, by simpa using hw_any.symm,
          Or.inr (Or.inl ⟨rfl, rfl, rfl, w, rfl, (hsound.1 hw_any).trans hsum_segs⟩)⟩,
          by simpa using hw_perm⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hhd)] at hπ_some; cases hπ_some
    | inl finalSegs =>
      dsimp only at hπ_some hsound
      by_cases hbadOut : (!(finalSegs.all fun s => decide (0 < s.1.1.1 ∧ 0 < s.1.2.1))) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hbadOut)] at hπ_some; cases hπ_some
      rw [ite_eq_right_of_eq_false _ _ (eq_false hbadOut)] at hπ_some
      have hallOut : ∀ s ∈ finalSegs, 0 < s.1.1.1 ∧ 0 < s.1.2.1 := by
        intro s hs
        have hallT : (finalSegs.all fun s => decide (0 < s.1.1.1 ∧ 0 < s.1.2.1)) = true := by
          cases h : (finalSegs.all fun s => decide (0 < s.1.1.1 ∧ 0 < s.1.2.1))
          · rw [h] at hbadOut; simp at hbadOut
          · rfl
        exact of_decide_eq_true (List.all_eq_true.mp hallT s hs)
      set sorted := sortPairSegs (finalSegs.map fun s => ((s.1.1.2, s.1.2.2), s.2))
      by_cases hvp : validPairs m0 rSide (sorted.map Prod.fst) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hvp), Option.some.injEq] at hπ_some
        subst hπ_some
        have hfl_perm : (sorted.map Prod.snd).flatten.Perm (c1.2.flatten ++ c2.2.flatten) := by
          rw [show (sorted.map Prod.snd).flatten = sorted.flatMap Prod.snd from
            (List.flatMap_def).symm]
          have h1 := sortPairSegs_flatten_perm (finalSegs.map fun s => ((s.1.1.2, s.1.2.2), s.2))
          rw [List.flatMap_map] at h1
          exact h1.trans (by rw [← hflat12]; exact hsound.2)
        have hhd_eq' : (c1.1.1.1.2 || c2.1.1.1.2) =
            (sorted.map Prod.snd).flatten.any Option.isNone := by
          rw [perm_any_isNone hfl_perm, List.any_append, ← hhd1_eq, ← hhd2_eq]
        have hdem_eq' : c1.1.2 + c2.1.2 =
            (((sorted.map Prod.snd).flatten.filterMap id).map demMap).sum := by
          rw [perm_sum_dem hfl_perm demMap, List.filterMap_append, List.map_append,
            List.sum_append, hd1_eq, hd2_eq]
        have hzip_eq : (sorted.map Prod.fst).zip (sorted.map Prod.snd) = sorted := by
          induction sorted with
          | nil => simp
          | cons s ss ih => simp [ih]
        have hcost_sorted :
            (((sorted.map Prod.fst).zip (sorted.map Prod.snd)).map fun e =>
              walkCostPoints (natPtToPlane (portalPt m0 b e.1.1))
                (e.2.map nodePos) (natPtToPlane (portalPt m0 b e.1.2))).sum ≤ cost1 + cost2 := by
          rw [hzip_eq]
          rw [sortPairSegs_walkCost_eq (fun p => natPtToPlane (portalPt m0 b p)) nodePos]
          rw [List.map_map]
          have hmap_eq : (finalSegs.map ((fun e : (ℕ × ℕ) × List (Option ℕ) =>
              walkCostPoints (natPtToPlane (portalPt m0 b e.1.1))
                (e.2.map nodePos) (natPtToPlane (portalPt m0 b e.1.2))) ∘
              fun s : GlueSeg => ((s.1.1.2, s.1.2.2), s.2))) =
              finalSegs.map (segWalkCost endPos nodePos) := by
            refine List.map_congr_left fun s hs => ?_
            obtain ⟨h1, h2⟩ := hallOut s hs
            have hne1 : s.1.1.1 ≠ 0 := by omega
            have hne2 : s.1.2.1 ≠ 0 := by omega
            simp [Function.comp_apply, segWalkCost_eq, endPos, hne1, hne2]
          rw [hmap_eq]
          exact hsound.1.trans hsum_segs
        refine ⟨⟨by dsimp; omega, by linarith, hdem_eq', hhd_eq',
          Or.inr (Or.inr ⟨rfl, hvp, by simp, hcost_sorted⟩)⟩, hfl_perm⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hvp)] at hπ_some; cases hπ_some

/-! ### Exact Markovian State-Independence (`glueColorStep_map_fst_eq`) -/

/-- Structural equivalence of two `ContractState`s having identical endpoint pairs (ignoring walk
payloads). -/
def ContractStateEqFst : ContractState → ContractState → Prop
  | Sum.inl e1, Sum.inl e2 => e1.map Prod.fst = e2.map Prod.fst
  | Sum.inr _, Sum.inr _ => True
  | _, _ => False

private theorem filter_map_fst_eq {α β : Type*} (f : α → Bool)
    {l₁ l₂ : List (α × β)} (h : l₁.map Prod.fst = l₂.map Prod.fst) :
    (l₁.filter fun e => f e.1).map Prod.fst = (l₂.filter fun e => f e.1).map Prod.fst := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => simp
    | cons _ _ => simp at h
  | cons a as ih =>
    cases l₂ with
    | nil => simp at h
    | cons b bs =>
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨hab, htail⟩ := h
      simp only [List.filter_cons, hab]
      cases f b.1 <;> simp [hab, ih htail]

private theorem contractOne_map_fst (k : ℕ) :
    ∀ {s1 s2 : ContractState}, ContractStateEqFst s1 s2 →
      match contractOne k s1, contractOne k s2 with
      | none, none => True
      | some r1, some r2 => ContractStateEqFst r1 r2
      | _, _ => False
  | Sum.inr _, Sum.inr _, _ => by simp [contractOne]
  | Sum.inl _, Sum.inr _, h => h.elim
  | Sum.inr _, Sum.inl _, h => h.elim
  | Sum.inl e1, Sum.inl e2, h => by
    unfold contractOne
    dsimp only
    let touchEnd : GlueEnd × GlueEnd → Bool := fun p => decide (p.1 = (0, k) ∨ p.2 = (0, k))
    have hinc : (e1.filter fun e => touchEnd e.1).map Prod.fst =
        (e2.filter fun e => touchEnd e.1).map Prod.fst := filter_map_fst_eq touchEnd h
    have hrest : (e1.filter fun e => !touchEnd e.1).map Prod.fst =
        (e2.filter fun e => !touchEnd e.1).map Prod.fst :=
      filter_map_fst_eq (fun p => !touchEnd p) h
    have hisEmp : (e1.filter fun e => !touchEnd e.1).isEmpty =
        (e2.filter fun e => !touchEnd e.1).isEmpty := by
      have hlen : (e1.filter fun e => !touchEnd e.1).length =
          (e2.filter fun e => !touchEnd e.1).length := by
        simpa using congrArg List.length hrest
      cases h1 : e1.filter fun e => !touchEnd e.1 <;>
        cases h2 : e2.filter fun e => !touchEnd e.1 <;> simp_all
    cases h1 : e1.filter fun e => touchEnd e.1 with
    | nil =>
      cases h2 : e2.filter fun e => touchEnd e.1 with
      | nil => simp
      | cons _ _ => rw [h1, h2] at hinc; simp at hinc
    | cons a1 t1 =>
      cases h2 : e2.filter fun e => touchEnd e.1 with
      | nil => rw [h1, h2] at hinc; simp at hinc
      | cons a2 t2 =>
        rw [h1, h2] at hinc
        simp only [List.map_cons, List.cons.injEq] at hinc
        rcases a1 with ⟨⟨u1, v1⟩, w1⟩
        rcases a2 with ⟨⟨u2, v2⟩, w2⟩
        obtain ⟨huv, htail⟩ := hinc
        simp only [Prod.mk.injEq] at huv
        obtain ⟨rfl, rfl⟩ := huv
        cases t1 with
        | nil =>
          cases t2 with
          | nil =>
            dsimp only
            rw [hisEmp]
            by_cases hc : u1 = (0, k) ∧ v1 = (0, k) ∧
                (e2.filter fun e => !touchEnd e.1).isEmpty = true
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hc),
                ite_eq_left_of_eq_true _ _ (eq_true hc)]
              trivial
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hc),
                ite_eq_right_of_eq_false _ _ (eq_false hc)]
              trivial
          | cons _ _ => simp at htail
        | cons b1 t1' =>
          cases t2 with
          | nil => simp at htail
          | cons b2 t2' =>
            simp only [List.map_cons, List.cons.injEq] at htail
            rcases b1 with ⟨⟨u1', v1'⟩, w1'⟩
            rcases b2 with ⟨⟨u2', v2'⟩, w2'⟩
            obtain ⟨huv', htail'⟩ := htail
            simp only [Prod.mk.injEq] at huv'
            obtain ⟨rfl, rfl⟩ := huv'
            cases t1' with
            | nil =>
              cases t2' with
              | nil =>
                dsimp only
                by_cases hbad : (u1 = (0, k) ∧ v1 = (0, k)) ∨ (u1' = (0, k) ∧ v1' = (0, k))
                · rw [ite_eq_left_of_eq_true _ _ (eq_true hbad),
                    ite_eq_left_of_eq_true _ _ (eq_true hbad)]
                  trivial
                · rw [ite_eq_right_of_eq_false _ _ (eq_false hbad),
                    ite_eq_right_of_eq_false _ _ (eq_false hbad)]
                  dsimp only [ContractStateEqFst]
                  simp only [List.map_cons, List.cons.injEq]
                  refine ⟨?_, hrest⟩
                  by_cases hv : v1 = (0, k) <;> by_cases hu : u1' = (0, k) <;>
                    simp [hv, hu]
              | cons _ _ => simp at htail'
            | cons _ _ =>
              cases t2' with
              | nil => simp at htail'
              | cons _ _ => trivial

theorem contractAll_map_fst (a : ℕ) {e1 e2 : List GlueSeg}
    (h : e1.map Prod.fst = e2.map Prod.fst) :
    match contractAll a e1, contractAll a e2 with
    | none, none => True
    | some r1, some r2 => ContractStateEqFst r1 r2
    | _, _ => False := by
  rw [contractAll_eq, contractAll_eq]
  induction a with
  | zero => simpa [ContractStateEqFst] using h
  | succ k ih =>
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    cases h1 : (List.range k).foldl (fun st j => st.bind (contractOne j)) (some (Sum.inl e1)) <;>
      cases h2 : (List.range k).foldl (fun st j => st.bind (contractOne j)) (some (Sum.inl e2))
    · simp
    · rw [h1, h2] at ih; exact ih.elim
    · rw [h1, h2] at ih; exact ih.elim
    · rw [h1, h2] at ih
      simp only [Option.bind]
      exact contractOne_map_fst k ih

theorem glueColorStep_map_fst_eq (m0 rSide maxDem : ℕ) (isVert : Bool)
    {st1 st2 : ColorState} {w1 w1' w2 w2' : List (List (Option ℕ))}
    (h1 : st1.1.1.1 ≠ 1 → w1.length = st1.1.2.length)
    (h1' : st1.1.1.1 ≠ 1 → w1'.length = st1.1.2.length)
    (h2 : st2.1.1.1 ≠ 1 → w2.length = st2.1.2.length)
    (h2' : st2.1.1.1 ≠ 1 → w2'.length = st2.1.2.length) :
    (glueColorStep m0 rSide maxDem isVert (st1, w1) (st2, w2)).map Prod.fst =
      (glueColorStep m0 rSide maxDem isVert (st1, w1') (st2, w2')).map Prod.fst := by
  rw [glueColorStep_eq, glueColorStep_eq]
  dsimp only
  by_cases hdem : maxDem < st1.2 + st2.2
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hdem), ite_eq_left_of_eq_true _ _ (eq_true hdem)]
  rw [ite_eq_right_of_eq_false _ _ (eq_false hdem), ite_eq_right_of_eq_false _ _ (eq_false hdem)]
  by_cases h00 : st1.1.1.1 = 0 ∧ st2.1.1.1 = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h00), ite_eq_left_of_eq_true _ _ (eq_true h00)]
  rw [ite_eq_right_of_eq_false _ _ (eq_false h00), ite_eq_right_of_eq_false _ _ (eq_false h00)]
  by_cases h10 : st1.1.1.1 = 1 ∧ st2.1.1.1 = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h10), ite_eq_left_of_eq_true _ _ (eq_true h10)]
    cases st1.1.1.2 <;> rfl
  rw [ite_eq_right_of_eq_false _ _ (eq_false h10), ite_eq_right_of_eq_false _ _ (eq_false h10)]
  by_cases h01 : st1.1.1.1 = 0 ∧ st2.1.1.1 = 1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h01), ite_eq_left_of_eq_true _ _ (eq_true h01)]
    cases st2.1.1.2 <;> rfl
  rw [ite_eq_right_of_eq_false _ _ (eq_false h01), ite_eq_right_of_eq_false _ _ (eq_false h01)]
  by_cases h1or : st1.1.1.1 = 1 ∨ st2.1.1.1 = 1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1or), ite_eq_left_of_eq_true _ _ (eq_true h1or)]
  rw [ite_eq_right_of_eq_false _ _ (eq_false h1or), ite_eq_right_of_eq_false _ _ (eq_false h1or)]
  have hm1 : st1.1.1.1 ≠ 1 := fun h => h1or (Or.inl h)
  have hm2 : st2.1.1.1 ≠ 1 := fun h => h1or (Or.inr h)
  have hlen1 := h1 hm1; have hlen1' := h1' hm1
  have hlen2 := h2 hm2; have hlen2' := h2' hm2
  set raw1 := (st1.1.2.zip w1).map fun e =>
    ((liftPortal1 m0 isVert e.1.1, liftPortal1 m0 isVert e.1.2), e.2)
  set raw1' := (st1.1.2.zip w1').map fun e =>
    ((liftPortal1 m0 isVert e.1.1, liftPortal1 m0 isVert e.1.2), e.2)
  set raw2 := (st2.1.2.zip w2).map fun e =>
    ((liftPortal2 m0 isVert e.1.1, liftPortal2 m0 isVert e.1.2), e.2)
  set raw2' := (st2.1.2.zip w2').map fun e =>
    ((liftPortal2 m0 isVert e.1.1, liftPortal2 m0 isVert e.1.2), e.2)
  have hraw1_eq : raw1.map Prod.fst = raw1'.map Prod.fst := by
    simp only [raw1, raw1', List.map_map]
    change (st1.1.2.zip w1).map ((fun p : ℕ × ℕ =>
      (liftPortal1 m0 isVert p.1, liftPortal1 m0 isVert p.2)) ∘ Prod.fst) =
      (st1.1.2.zip w1').map ((fun p : ℕ × ℕ =>
      (liftPortal1 m0 isVert p.1, liftPortal1 m0 isVert p.2)) ∘ Prod.fst)
    rw [← List.map_map, ← List.map_map, List.map_fst_zip (by omega), List.map_fst_zip (by omega)]
  have hraw2_eq : raw2.map Prod.fst = raw2'.map Prod.fst := by
    simp only [raw2, raw2', List.map_map]
    change (st2.1.2.zip w2).map ((fun p : ℕ × ℕ =>
      (liftPortal2 m0 isVert p.1, liftPortal2 m0 isVert p.2)) ∘ Prod.fst) =
      (st2.1.2.zip w2').map ((fun p : ℕ × ℕ =>
      (liftPortal2 m0 isVert p.1, liftPortal2 m0 isVert p.2)) ∘ Prod.fst)
    rw [← List.map_map, ← List.map_map, List.map_fst_zip (by omega), List.map_fst_zip (by omega)]
  have hall_eq : ∀ {α β : Type} (f : α → Bool) {l₁ l₂ : List (α × β)},
      l₁.map Prod.fst = l₂.map Prod.fst →
      (l₁.all fun e => f e.1) = (l₂.all fun e => f e.1) := by
    intro α β f l₁ l₂ h
    have ha : (l₁.all fun e => f e.1) = ((l₁.map Prod.fst).all f) := by rw [List.all_map]; rfl
    have hb : (l₂.all fun e => f e.1) = ((l₂.map Prod.fst).all f) := by rw [List.all_map]; rfl
    rw [ha, hb, h]
  have hwalls_eq : ∀ {l₁ l₂ : List ((Option (Sum ℕ ℕ) × Option (Sum ℕ ℕ)) × List (Option ℕ))},
      l₁.map Prod.fst = l₂.map Prod.fst → wallsOfRaw l₁ = wallsOfRaw l₂ := by
    intro l₁ l₂ h
    have hf : ∀ l : List ((Option (Sum ℕ ℕ) × Option (Sum ℕ ℕ)) × List (Option ℕ)),
        wallsOfRaw l = (l.map Prod.fst).flatMap fun p =>
          (match p.1 with | some (Sum.inl w) => [w] | _ => []) ++
          (match p.2 with | some (Sum.inl w) => [w] | _ => []) := fun l => by
      simp [wallsOfRaw, List.flatMap_map]
    rw [hf, hf, h]
  have hsome1 := hall_eq (fun p : Option (Sum ℕ ℕ) × Option (Sum ℕ ℕ) =>
    p.1.isSome && p.2.isSome) hraw1_eq
  have hsome2 := hall_eq (fun p : Option (Sum ℕ ℕ) × Option (Sum ℕ ℕ) =>
    p.1.isSome && p.2.isSome) hraw2_eq
  have hw1_eq : wallsOfRaw raw1 = wallsOfRaw raw1' := hwalls_eq hraw1_eq
  have hw2_eq : wallsOfRaw raw2 = wallsOfRaw raw2' := hwalls_eq hraw2_eq
  have hraw1_len : raw1.length = raw1'.length := by simpa using congrArg List.length hraw1_eq
  have hraw2_len : raw2.length = raw2'.length := by simpa using congrArg List.length hraw2_eq
  rw [hsome1, hsome2]
  by_cases hbadSome :
      ((!(raw1'.all fun e => e.1.1.isSome && e.1.2.isSome)) ||
       (!(raw2'.all fun e => e.1.1.isSome && e.1.2.isSome))) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hbadSome),
      ite_eq_left_of_eq_true _ _ (eq_true hbadSome)]
  rw [ite_eq_right_of_eq_false _ _ (eq_false hbadSome),
    ite_eq_right_of_eq_false _ _ (eq_false hbadSome)]
  have hw1_raw : (raw1.flatMap fun e =>
      (match e.1.1 with | some (Sum.inl w) => [w] | _ => []) ++
      (match e.1.2 with | some (Sum.inl w) => [w] | _ => [])) = wallsOfRaw raw1' := hw1_eq
  have hw2_raw : (raw2.flatMap fun e =>
      (match e.1.1 with | some (Sum.inl w) => [w] | _ => []) ++
      (match e.1.2 with | some (Sum.inl w) => [w] | _ => [])) = wallsOfRaw raw2' := hw2_eq
  by_cases hbadA : (wallsOfRaw raw2').length ≠ (wallsOfRaw raw1').length ∨
      rSide < (wallsOfRaw raw1').length
  · erw [hw1_raw, hw2_raw, ite_eq_left_of_eq_true _ _ (eq_true hbadA),
      ite_eq_left_of_eq_true _ _ (eq_true hbadA)]
  erw [hw1_raw, hw2_raw, ite_eq_right_of_eq_false _ _ (eq_false hbadA),
    ite_eq_right_of_eq_false _ _ (eq_false hbadA)]
  rw [List.map_filterMap, List.map_filterMap]
  refine List.filterMap_congr fun π _ => ?_
  by_cases hok : (!((List.range (wallsOfRaw raw1').length).all fun k =>
      decide ((wallsOfRaw raw1').getD k 0 = (wallsOfRaw raw2').getD (π.getD k 0) 0))) = true
  · erw [ite_eq_left_of_eq_true _ _ (eq_true hok), ite_eq_left_of_eq_true _ _ (eq_true hok)]
  erw [ite_eq_right_of_eq_false _ _ (eq_false hok),
    ite_eq_right_of_eq_false _ _ (eq_false hok)]
  have hsegs1_eq : ∀ i (h1 : i < raw1.length) (h2 : i < raw1'.length),
      (raw1[i]'h1).1 = (raw1'[i]'h2).1 ∧
      ((raw1.take i).flatMap fun x =>
        (match x.1.1 with | some (Sum.inl _) => [0] | _ => []) ++
        (match x.1.2 with | some (Sum.inl _) => [0] | _ => [])).length =
      ((raw1'.take i).flatMap fun x =>
        (match x.1.1 with | some (Sum.inl _) => [0] | _ => []) ++
        (match x.1.2 with | some (Sum.inl _) => [0] | _ => [])).length := by
    intro i hi1 hi2
    refine ⟨by
      simpa [hi1, hi2] using congrArg (fun l => l[i]?) hraw1_eq, ?_⟩
    rw [← wallsOfRaw_length_eq, ← wallsOfRaw_length_eq]
    congr 1
    exact hwalls_eq (by rw [List.map_take, List.map_take, hraw1_eq])
  have hsegs2_eq : ∀ i (h1 : i < raw2.length) (h2 : i < raw2'.length),
      (raw2[i]'h1).1 = (raw2'[i]'h2).1 ∧
      ((raw2.take i).flatMap fun x =>
        (match x.1.1 with | some (Sum.inl _) => [0] | _ => []) ++
        (match x.1.2 with | some (Sum.inl _) => [0] | _ => [])).length =
      ((raw2'.take i).flatMap fun x =>
        (match x.1.1 with | some (Sum.inl _) => [0] | _ => []) ++
        (match x.1.2 with | some (Sum.inl _) => [0] | _ => [])).length := by
    intro i hi1 hi2
    refine ⟨by
      simpa [hi1, hi2] using congrArg (fun l => l[i]?) hraw2_eq, ?_⟩
    rw [← wallsOfRaw_length_eq, ← wallsOfRaw_length_eq]
    congr 1
    exact hwalls_eq (by rw [List.map_take, List.map_take, hraw2_eq])
  have hmap_both :
      (((raw1.zipIdx.map fun pe =>
        let i := pe.2; let e := pe.1
        let wPrev := ((raw1.take i).flatMap fun x =>
          (match x.1.1 with | some (Sum.inl _) => [0] | _ => []) ++
          (match x.1.2 with | some (Sum.inl _) => [0] | _ => [])).length
        let e1 : GlueEnd := match e.1.1 with
          | some (Sum.inl _) => (0, 0 + wPrev)
          | some (Sum.inr pP) => (1 + 0 + 2 * i, pP) | none => (0, 0)
        let wInc := match e.1.1 with | some (Sum.inl _) => 1 | _ => 0
        let e2 : GlueEnd := match e.1.2 with
          | some (Sum.inl _) => (0, 0 + wPrev + wInc)
          | some (Sum.inr pP) => (1 + 0 + 2 * i + 1, pP) | none => (0, 0)
        ((e1, e2), e.2)) ++
      (raw2.zipIdx.map fun pe =>
        let i := pe.2; let e := pe.1
        let wPrev := ((raw2.take i).flatMap fun x =>
          (match x.1.1 with | some (Sum.inl _) => [0] | _ => []) ++
          (match x.1.2 with | some (Sum.inl _) => [0] | _ => [])).length
        let e1 : GlueEnd := match e.1.1 with
          | some (Sum.inl _) => (0, π.idxOf wPrev)
          | some (Sum.inr pP) => (1 + 2 * raw1.length + 2 * i, pP) | none => (0, 0)
        let wInc := match e.1.1 with | some (Sum.inl _) => 1 | _ => 0
        let e2 : GlueEnd := match e.1.2 with
          | some (Sum.inl _) => (0, π.idxOf (wPrev + wInc))
          | some (Sum.inr pP) => (1 + 2 * raw1.length + 2 * i + 1, pP) | none => (0, 0)
        ((e1, e2), e.2))).map Prod.fst) =
      (((raw1'.zipIdx.map fun pe =>
        let i := pe.2; let e := pe.1
        let wPrev := ((raw1'.take i).flatMap fun x =>
          (match x.1.1 with | some (Sum.inl _) => [0] | _ => []) ++
          (match x.1.2 with | some (Sum.inl _) => [0] | _ => [])).length
        let e1 : GlueEnd := match e.1.1 with
          | some (Sum.inl _) => (0, 0 + wPrev)
          | some (Sum.inr pP) => (1 + 0 + 2 * i, pP) | none => (0, 0)
        let wInc := match e.1.1 with | some (Sum.inl _) => 1 | _ => 0
        let e2 : GlueEnd := match e.1.2 with
          | some (Sum.inl _) => (0, 0 + wPrev + wInc)
          | some (Sum.inr pP) => (1 + 0 + 2 * i + 1, pP) | none => (0, 0)
        ((e1, e2), e.2)) ++
      (raw2'.zipIdx.map fun pe =>
        let i := pe.2; let e := pe.1
        let wPrev := ((raw2'.take i).flatMap fun x =>
          (match x.1.1 with | some (Sum.inl _) => [0] | _ => []) ++
          (match x.1.2 with | some (Sum.inl _) => [0] | _ => [])).length
        let e1 : GlueEnd := match e.1.1 with
          | some (Sum.inl _) => (0, π.idxOf wPrev)
          | some (Sum.inr pP) => (1 + 2 * raw1'.length + 2 * i, pP) | none => (0, 0)
        let wInc := match e.1.1 with | some (Sum.inl _) => 1 | _ => 0
        let e2 : GlueEnd := match e.1.2 with
          | some (Sum.inl _) => (0, π.idxOf (wPrev + wInc))
          | some (Sum.inr pP) => (1 + 2 * raw1'.length + 2 * i + 1, pP) | none => (0, 0)
        ((e1, e2), e.2))).map Prod.fst) := by
    rw [List.map_append, List.map_append]
    congr 1
    · apply List.ext_getElem
      · simp [hraw1_len]
      · intro i h1 h2
        simp only [List.length_map, List.length_zipIdx] at h1 h2
        obtain ⟨he, hwp⟩ := hsegs1_eq i h1 h2
        simp only [List.getElem_map, List.getElem_zipIdx, zero_add]
        rw [he, hwp]
    · apply List.ext_getElem
      · simp [hraw2_len]
      · intro i h1 h2
        simp only [List.length_map, List.length_zipIdx] at h1 h2
        obtain ⟨he, hwp⟩ := hsegs2_eq i h1 h2
        simp only [List.getElem_map, List.getElem_zipIdx, zero_add]
        rw [he, hwp, hraw1_len]
  have hcon := contractAll_map_fst (wallsOfRaw raw1').length hmap_both
  suffices hpost : ∀ (r1 r2 : Option ContractState),
      (match r1, r2 with
        | none, none => True
        | some s1, some s2 => ContractStateEqFst s1 s2
        | _, _ => False) →
      Option.map Prod.fst (match r1 with
        | none => none
        | some (Sum.inr w) =>
          if (st1.1.1.2 || st2.1.1.2) = true then
            some ((((1, true), []), st1.2 + st2.2), [w])
          else none
        | some (Sum.inl finalSegs) =>
          if (!(finalSegs.all fun s => decide (0 < s.1.1.1 ∧ 0 < s.1.2.1))) = true then none
          else
            let sorted := sortPairSegs (finalSegs.map fun s => ((s.1.1.2, s.1.2.2), s.2))
            if validPairs m0 rSide (sorted.map Prod.fst) = true then
              some ((((2, st1.1.1.2 || st2.1.1.2), sorted.map Prod.fst), st1.2 + st2.2),
                sorted.map Prod.snd)
            else none) =
      Option.map Prod.fst (match r2 with
        | none => none
        | some (Sum.inr w) =>
          if (st1.1.1.2 || st2.1.1.2) = true then
            some ((((1, true), []), st1.2 + st2.2), [w])
          else none
        | some (Sum.inl finalSegs) =>
          if (!(finalSegs.all fun s => decide (0 < s.1.1.1 ∧ 0 < s.1.2.1))) = true then none
          else
            let sorted := sortPairSegs (finalSegs.map fun s => ((s.1.1.2, s.1.2.2), s.2))
            if validPairs m0 rSide (sorted.map Prod.fst) = true then
              some ((((2, st1.1.1.2 || st2.1.1.2), sorted.map Prod.fst), st1.2 + st2.2),
                sorted.map Prod.snd)
            else none) by
    exact hpost _ _ hcon
  intro r1 r2 hrel
  cases r1 with
  | none =>
    cases r2 with
    | none => rfl
    | some _ => exact hrel.elim
  | some s1 =>
    cases r2 with
    | none => exact hrel.elim
    | some s2 =>
      cases s1 with
      | inr wA =>
        cases s2 with
        | inr wB =>
          dsimp only; cases (st1.1.1.2 || st2.1.1.2) <;> rfl
        | inl _ => exact hrel.elim
      | inl fA =>
        cases s2 with
        | inr _ => exact hrel.elim
        | inl fB =>
          dsimp only [ContractStateEqFst] at hrel
          have hout_eq : (fA.all fun s => decide (0 < s.1.1.1 ∧ 0 < s.1.2.1)) =
              (fB.all fun s => decide (0 < s.1.1.1 ∧ 0 < s.1.2.1)) :=
            hall_eq (fun p : GlueEnd × GlueEnd => decide (0 < p.1.1 ∧ 0 < p.2.1)) hrel
          have hpair_eq :
              (sortPairSegs (fA.map fun s => ((s.1.1.2, s.1.2.2), s.2))).map Prod.fst =
              (sortPairSegs (fB.map fun s => ((s.1.1.2, s.1.2.2), s.2))).map Prod.fst :=
            sortPairSegs_map_fst_congr (by
              simp only [List.map_map]
              change (fA.map ((fun p : GlueEnd × GlueEnd => (p.1.2, p.2.2)) ∘ Prod.fst)) =
                (fB.map ((fun p : GlueEnd × GlueEnd => (p.1.2, p.2.2)) ∘ Prod.fst))
              rw [← List.map_map, ← List.map_map, hrel])
          dsimp only
          rw [hout_eq, hpair_eq]
          by_cases ho : (!(fB.all fun s => decide (0 < s.1.1.1 ∧ 0 < s.1.2.1))) = true
          · rw [ite_eq_left_of_eq_true _ _ (eq_true ho), ite_eq_left_of_eq_true _ _ (eq_true ho)]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false ho),
              ite_eq_right_of_eq_false _ _ (eq_false ho)]
            by_cases hv : validPairs m0 rSide
                ((sortPairSegs (fB.map fun s => ((s.1.1.2, s.1.2.2), s.2))).map Prod.fst) = true
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hv),
                ite_eq_left_of_eq_true _ _ (eq_true hv)]
              rfl
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hv),
                ite_eq_right_of_eq_false _ _ (eq_false hv)]

end Papers.arxiv_2209_05520
