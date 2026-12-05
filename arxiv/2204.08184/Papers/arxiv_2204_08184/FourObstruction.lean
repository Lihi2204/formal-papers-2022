module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harigovind V R, Pramod P Nair, "On The
   Diameter of Pancake Graphs", arXiv:2204.08184, https://arxiv.org/abs/2204.08184. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08184.SpanningTrees

import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Automorphism-Orbit Obstruction for Proposition 1 on `P_4` (Erratum 1)

Establishes that Proposition 1 of Harigovind V R and Pramod P Nair, *On The Diameter of Pancake
Graphs* (`arXiv:2204.08184v1`), fails not only on general rigid graphs (`rigHamSix`) but already on
the pancake graph `pancakeGraph 4` itself (`24` vertices):

1. **Cycle-asymmetry of `4`-flips**: no `6`-cycle in `pancakeGraph 4` contains `s(1, prefixRev 4 4)`
   (`not_exists_isCycle_six_one_four`), whereas both `s(1, prefixRev 4 2)` and
   `s(1, prefixRev 4 3)` lie in a `6`-cycle (`exists_isCycle_six_one_two_and_three`). Consequently,
   every graph automorphism of `pancakeGraph 4` commutes with right multiplication by
   `prefixRev 4 4` (`aut_mul_prefixRev_four`).
2. **Exact automorphism bound (`|Aut(P_4)| ≤ 48`)**: using exact shortest-word `P_4` distances and
   the `6`-tuple distance signature relative to the canonical `C_6`-copy
   `[1, r_2, r_2 r_3, r_2 r_3 r_2, r_3 r_2, r_3]`, every automorphism is uniquely determined by
   `(φ 1, idx ∈ Fin 2)`, yielding `Nat.card (pancakeGraph 4 ≃g pancakeGraph 4) ≤ 48`
   (`card_pancakeGraph_four_iso_le`).
3. **Universal refutation of Proposition 1 on `P_4`**: rotating three explicit `24`-vertex
   Hamiltonian cycles with `4`, `10`, and `12` occurrences of `prefixRev 4 4` produces `72`
   Hamiltonian paths whose subgraphs are pairwise distinct (`3 × 24 = 72 > 48`), proving that no
   Hamiltonian path in `pancakeGraph 4` has a path-covering automorphism orbit
   (`not_isPathCovering_autOrbit_pancakeGraph_four`).

## Main declarations

* `Papers.arxiv_2204_08184.not_exists_isCycle_six_one_four`.
* `Papers.arxiv_2204_08184.exists_isCycle_six_one_two_and_three`.
* `Papers.arxiv_2204_08184.aut_mul_prefixRev_four`.
* `Papers.arxiv_2204_08184.card_pancakeGraph_four_iso_le`.
* `Papers.arxiv_2204_08184.not_isPathCovering_autOrbit_pancakeGraph_four`.
* `Papers.arxiv_2204_08184.not_proposition1_pancakeGraph_four`.

## Source correspondence

Corresponds to `Harigovind.tex` (`arXiv:2204.08184v1`),
Observations, Proposition 1 (lines 68--86), instantiated on `G = pancakeGraph 4`.

## Formalization Notes

* **Erratum 1 on `P_4` (`Harigovind.tex` lines 68--86)**:
  `not_isPathCovering_autOrbit_pancakeGraph_four` proves unconditionally that for every
  Hamiltonian path `p` in `pancakeGraph 4`, `autOrbit (pancakeGraph 4) p.toSubgraph` is not path
  covering (`|Aut(P_4)| ≤ 48 < 72`).
-/

@[expose] public section

namespace Papers.arxiv_2204_08184

open SimpleGraph Equiv.Perm

/-! ### 1. Tuple Encoding, Flip-Walk Positions, and Non-Backtracking Extraction -/

section FlipTuplesAndWalks

private structure Tup4 where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
deriving DecidableEq

private def flipTup4 (k : ℕ) (x : Tup4) : Tup4 :=
  match k with
  | 2 => ⟨x.b, x.a, x.c, x.d⟩
  | 3 => ⟨x.c, x.b, x.a, x.d⟩
  | 4 => ⟨x.d, x.c, x.b, x.a⟩
  | _ => x

private def tup4Exec (x : Tup4) : List ℕ → Tup4
  | [] => x
  | k :: ks => tup4Exec (flipTup4 k x) ks

private def tupNodup : List Tup4 → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && tupNodup xs

private def tup4Get (t : Tup4) (i : ℕ) : ℕ :=
  match i with
  | 0 => t.a
  | 1 => t.b
  | 2 => t.c
  | _ => t.d

private def tup4Mul (u v : Tup4) : Tup4 :=
  ⟨tup4Get u v.a, tup4Get u v.b, tup4Get u v.c, tup4Get u v.d⟩

private def tup4InvIdx (t : Tup4) (j : ℕ) : ℕ :=
  if t.a == j then 0 else if t.b == j then 1 else if t.c == j then 2 else 3

private def tup4Inv (t : Tup4) : Tup4 :=
  ⟨tup4InvIdx t 0, tup4InvIdx t 1, tup4InvIdx t 2, tup4InvIdx t 3⟩

private def isFlip4Bool (ks : List ℕ) : Bool :=
  ks.all fun k ↦ 2 ≤ k && k ≤ 4

private def permToTup4 (σ : Equiv.Perm (Fin 4)) : Tup4 :=
  ⟨(σ 0).val, (σ 1).val, (σ 2).val, (σ 3).val⟩

private lemma permToTup4_injective : Function.Injective permToTup4 := by
  intro σ τ h
  have h0 : (σ 0).val = (τ 0).val := congrArg Tup4.a h
  have h1 : (σ 1).val = (τ 1).val := congrArg Tup4.b h
  have h2 : (σ 2).val = (τ 2).val := congrArg Tup4.c h
  have h3 : (σ 3).val = (τ 3).val := congrArg Tup4.d h
  apply Equiv.Perm.ext
  intro i
  ext
  fin_cases i <;> assumption

private lemma permToTup4_one : permToTup4 (1 : Equiv.Perm (Fin 4)) = ⟨0, 1, 2, 3⟩ := rfl

private lemma permToTup4_mul_prefixRev (σ : Equiv.Perm (Fin 4)) {k : ℕ} (hk : 2 ≤ k ∧ k ≤ 4) :
    permToTup4 (σ * prefixRev 4 k) = flipTup4 k (permToTup4 σ) := by
  rcases (by omega : k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl <;>
    simp [permToTup4, flipTup4, Equiv.Perm.mul_apply, prefixRev_apply_lt, prefixRev_apply_ge]

private lemma permToTup4_mul_prefixRevProd (u : Equiv.Perm (Fin 4)) :
    ∀ (ks : List ℕ), IsFlipWord 4 ks →
      permToTup4 (u * prefixRevProd 4 ks) = tup4Exec (permToTup4 u) ks
  | [], _ => by simp [tup4Exec]
  | k :: ks, hks => by
    obtain ⟨hk, hrest_w⟩ := isFlipWord_cons.mp hks
    have hrest := permToTup4_mul_prefixRevProd (u * prefixRev 4 k) ks hrest_w
    simp only [prefixRevProd_cons, ← mul_assoc, tup4Exec]
    rw [hrest, permToTup4_mul_prefixRev u hk]

private lemma tup4Get_permToTup4 (u : Equiv.Perm (Fin 4)) (i : Fin 4) :
    tup4Get (permToTup4 u) i.val = (u i).val := by
  fin_cases i <;> rfl

private lemma permToTup4_mul (u v : Equiv.Perm (Fin 4)) :
    permToTup4 (u * v) = tup4Mul (permToTup4 u) (permToTup4 v) := by
  simp only [permToTup4, tup4Mul, Equiv.Perm.mul_apply]
  congr 1 <;> exact (tup4Get_permToTup4 u _).symm

private lemma tup4InvIdx_permToTup4 (u : Equiv.Perm (Fin 4)) (j : Fin 4) :
    tup4InvIdx (permToTup4 u) j.val = (u⁻¹ j).val := by
  have hu : u (u⁻¹ j) = j := u.apply_symm_apply j
  generalize hi : u⁻¹ j = i at hu ⊢
  have hj : j = u i := hu.symm
  rw [hj]
  have hne {a b : Fin 4} (hab : a ≠ b) : ((u a).val == (u b).val) = false :=
    beq_false_of_ne fun h ↦ hab (u.injective (Fin.ext h))
  fin_cases i <;> simp [tup4InvIdx, permToTup4, hne]

private lemma permToTup4_inv (u : Equiv.Perm (Fin 4)) :
    permToTup4 u⁻¹ = tup4Inv (permToTup4 u) := by
  simp only [permToTup4, tup4Inv]
  congr 1 <;> exact (tup4InvIdx_permToTup4 u _).symm

private lemma tupNodup_imp_nodup : ∀ {xs : List Tup4}, tupNodup xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [tupNodup, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, tupNodup_imp_nodup h.2⟩

private lemma isFlip4Bool_iff {ks : List ℕ} : isFlip4Bool ks = true ↔ IsFlipWord 4 ks := by
  simp [isFlip4Bool, isFlipWord_iff]

private lemma eq_of_nodup_map {α β : Type*} (f : α → β) :
    ∀ {xs : List α}, (xs.map f).Nodup → ∀ ⦃a b : α⦄, a ∈ xs → b ∈ xs → f a = f b → a = b
  | [], _, _, _, ha, _, _ => absurd ha List.not_mem_nil
  | x :: xs, hnd, a, b, ha, hb, heq => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rw [List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · exact absurd ⟨b, hb, heq.symm⟩ hnd.1
    · exact absurd ⟨a, ha, heq⟩ hnd.1
    · exact eq_of_nodup_map f hnd.2 ha hb heq

private lemma prefixRevProd_append (n : ℕ) :
    ∀ A B : List ℕ, prefixRevProd n (A ++ B) = prefixRevProd n A * prefixRevProd n B
  | [], B => by simp
  | k :: A, B => by simp [prefixRevProd_cons, prefixRevProd_append n A B, mul_assoc]

private lemma getVert_pancakeWalkOfFlips (n : ℕ) (u : Equiv.Perm (Fin n)) :
    ∀ (ks : List ℕ) (hks : ∀ k ∈ ks, 2 ≤ k ∧ k ≤ n) (t : ℕ), t ≤ ks.length →
      (pancakeWalkOfFlips n u ks hks).getVert t = u * prefixRevProd n (ks.take t)
  | [], _, t, ht => by
    have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
    subst ht0
    rw [Walk.getVert_zero, List.take_nil, prefixRevProd_nil, mul_one]
  | k :: ks, hks, 0, _ => by
    rw [Walk.getVert_zero, List.take_zero, prefixRevProd_nil, mul_one]
  | k :: ks, hks, t + 1, ht => by
    have ht' : t ≤ ks.length := Nat.le_of_succ_le_succ ht
    have ih := getVert_pancakeWalkOfFlips n (u * prefixRev n k) ks
      (fun m hm ↦ hks m (List.mem_cons_of_mem k hm)) t ht'
    rw [pancakeWalkOfFlips_cons, Walk.getVert_copy, Walk.getVert_cons_succ, ih,
      List.take_succ_cons, prefixRevProd_cons, mul_assoc]

private lemma snd_eq_getVert_one {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v), p.snd = p.getVert 1
  | _, _, .nil => rfl
  | _, _, .cons _ _ => rfl

private lemma exists_flips_of_walk_pancake {n : ℕ} {u v : Equiv.Perm (Fin n)}
    (w : (pancakeGraph n).Walk u v) :
    ∃ ks : List ℕ, IsFlipWord n ks ∧ ks.length = w.length ∧
      (∀ t ≤ w.length, w.getVert t = u * prefixRevProd n (ks.take t)) ∧
      u * prefixRevProd n ks = v := by
  induction w with
  | nil =>
    refine ⟨[], isFlipWord_nil n, rfl, fun t ht ↦ ?_, by simp⟩
    have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
    subst ht0
    simp
  | @cons u w' v hadj q ih =>
    obtain ⟨k, hk2, hkn, rfl⟩ := pancakeGraph_adj.mp hadj
    obtain ⟨ks, hword, hlen, hget, hprod⟩ := ih
    refine ⟨k :: ks, isFlipWord_cons.mpr ⟨⟨hk2, hkn⟩, hword⟩, by simp [hlen], ?_, ?_⟩
    · intro t ht
      cases t with
      | zero => simp
      | succ s =>
        rw [Walk.getVert_cons_succ, hget s (Nat.le_of_succ_le_succ ht),
          List.take_succ_cons, prefixRevProd_cons, mul_assoc]
    · simpa [prefixRevProd_cons, mul_assoc] using hprod

private lemma isChain_ne_of_walk_getVert {n : ℕ} {u v : Equiv.Perm (Fin n)}
    (w : (pancakeGraph n).Walk u v) (ks : List ℕ) (hword : IsFlipWord n ks)
    (hlen : ks.length = w.length)
    (hget : ∀ t ≤ w.length, w.getVert t = u * prefixRevProd n (ks.take t))
    (hne : ∀ t, t + 2 ≤ w.length → w.getVert t ≠ w.getVert (t + 2)) :
    ks.IsChain (· ≠ ·) := by
  suffices hsub : ∀ (m : ℕ) (i : ℕ) (L : List ℕ), L.length = m → i + L.length ≤ w.length →
      IsFlipWord n L →
      (∀ t ≤ L.length, w.getVert (i + t) = w.getVert i * prefixRevProd n (L.take t)) →
      L.IsChain (· ≠ ·) by
    simpa [hlen] using hsub ks.length 0 ks rfl (by omega) hword fun t ht ↦ by
      simpa using hget t (by omega)
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro i L hm hlen' hword' hget'
    match L with
    | [] => exact .nil
    | [a] => exact .singleton a
    | a :: b :: rest =>
      rw [List.isChain_cons_cons]
      have ha : 2 ≤ a ∧ a ≤ n := (isFlipWord_cons.mp hword').1
      have hword_tail : IsFlipWord n (b :: rest) := (isFlipWord_cons.mp hword').2
      have hstep02 : w.getVert (i + 2) = w.getVert i * prefixRev n a * prefixRev n b := by
        have h2 := hget' 2 (by simp)
        simpa [prefixRevProd_cons, mul_assoc] using h2
      have hab : a ≠ b := by
        intro heq
        subst heq
        have hback : w.getVert (i + 2) = w.getVert i := by
          rw [hstep02, mul_assoc, prefixRev_sq, mul_one]
        exact hne i (by simp at hlen'; omega) hback.symm
      refine ⟨hab, ih (b :: rest).length (by simp [← hm]) (i + 1) (b :: rest) rfl
        (by simp at hlen' ⊢; omega) hword_tail fun t ht ↦ ?_⟩
      have ht1 : t + 1 ≤ (a :: b :: rest).length := by simp at ht ⊢; omega
      have h1 : w.getVert (i + 1) = w.getVert i * prefixRev n a := by
        simpa using hget' 1 (by simp)
      have hcurr := hget' (t + 1) ht1
      rw [show i + 1 + t = i + (t + 1) by omega, hcurr, h1, List.take_succ_cons,
        prefixRevProd_cons, mul_assoc]

end FlipTuplesAndWalks

/-! ### 2. `6`-Cycle Asymmetry and Automorphism Commutation with `prefixRev 4 4` -/

section CycleAsymmetry

private def nbSuccs (prev : ℕ) : List ℕ :=
  [2, 3, 4].filter (· ≠ prev)

private def nbWords (prev : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | m + 1 => (nbSuccs prev).flatMap fun a ↦ (nbWords a m).map (a :: ·)

private lemma mem_nbWords {prev m : ℕ} {L : List ℕ} (hword : IsFlipWord 4 L)
    (hlen : L.length = m) (hchain : (prev :: L).IsChain (· ≠ ·)) :
    L ∈ nbWords prev m := by
  induction m generalizing prev L with
  | zero =>
    cases L with
    | nil => simp [nbWords]
    | cons _ _ => simp at hlen
  | succ m ih =>
    cases L with
    | nil => simp at hlen
    | cons a rest =>
      rw [List.isChain_cons_cons] at hchain
      obtain ⟨ha, hword'⟩ := isFlipWord_cons.mp hword
      have ha_mem : a ∈ nbSuccs prev := by
        simp only [nbSuccs, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
          decide_eq_true_eq]
        exact ⟨by omega, hchain.1.symm⟩
      have hrest := ih hword' (by simpa using hlen) hchain.2
      simp only [nbWords, List.mem_flatMap, List.mem_map]
      exact ⟨a, ha_mem, rest, hrest, rfl⟩

private lemma nbWords_four_five_no_id :
    (nbWords 4 5).all (fun L ↦ tup4Exec ⟨0, 1, 2, 3⟩ (4 :: L) != ⟨0, 1, 2, 3⟩) = true := by
  decide

private lemma not_exists_isCycle_six_one_four_start :
    ∀ c : (pancakeGraph 4).Walk 1 1,
      c.IsCycle → c.length = 6 → c.getVert 1 = prefixRev 4 4 → False := by
  intro c hc hlen hget1
  obtain ⟨ks, hword, hks_len, hget, hprod⟩ := exists_flips_of_walk_pancake c
  have hchain : ks.IsChain (· ≠ ·) :=
    isChain_ne_of_walk_getVert c ks hword hks_len hget fun t ht ↦ by
      have hsub := hc.getVert_sub_one_ne_getVert_add_one (i := t + 1) (by omega)
      simpa using hsub
  cases ks with
  | nil => simp [hlen] at hks_len
  | cons k0 rest =>
    have hk0_w : 2 ≤ k0 ∧ k0 ≤ 4 := (isFlipWord_cons.mp hword).1
    have hrest_w : IsFlipWord 4 rest := (isFlipWord_cons.mp hword).2
    have hk0_eq : prefixRev 4 k0 = prefixRev 4 4 := by
      have h1 := hget 1 (by omega)
      rw [hget1] at h1
      simpa using h1.symm
    have hk0 : k0 = 4 := prefixRev_injective (by omega) hk0_w.2 (by omega) (by omega) hk0_eq
    subst hk0
    have hrest_len : rest.length = 5 := by
      simp only [List.length_cons, hlen] at hks_len
      omega
    have hmem : rest ∈ nbWords 4 5 := mem_nbWords hrest_w hrest_len hchain
    have hcheck := List.all_eq_true.mp nbWords_four_five_no_id rest hmem
    have hexec : tup4Exec ⟨0, 1, 2, 3⟩ (4 :: rest) = ⟨0, 1, 2, 3⟩ := by
      rw [← permToTup4_one, ← permToTup4_mul_prefixRevProd 1 (4 :: rest) hword]
      simp only [one_mul] at hprod ⊢
      rw [hprod]
    simp [hexec] at hcheck

/-- No `6`-cycle in `pancakeGraph 4` contains the edge `s(1, prefixRev 4 4)`. -/
theorem not_exists_isCycle_six_one_four :
    ∀ ⦃v : Equiv.Perm (Fin 4)⦄ (c : (pancakeGraph 4).Walk v v),
      c.IsCycle → c.length = 6 → s(1, prefixRev 4 4) ∈ c.edges → False := by
  intro v c hc hlen hed
  have h1 : (1 : Equiv.Perm (Fin 4)) ∈ c.support := c.fst_mem_support_of_mem_edges hed
  let c0 : (pancakeGraph 4).Walk 1 1 := c.rotate 1 h1
  have hc0 : c0.IsCycle := hc.rotate h1
  have hlen0 : c0.length = 6 := (Walk.length_rotate c (u := 1) h1).trans hlen
  have hed0 : s((1 : Equiv.Perm (Fin 4)), prefixRev 4 4) ∈ c0.edges :=
    (c.rotate_edges 1 h1).mem_iff.mpr hed
  obtain ⟨i, hi, heq⟩ := (Walk.mk_mem_edges_iff_exists c0).mp hed0
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨hi1, hi4⟩ | ⟨hi4, hi1⟩
  · have hi0 : i = 0 := by
      have h := (hc0.getVert_endpoint_iff hi.le).mp hi1
      omega
    subst hi0
    exact not_exists_isCycle_six_one_four_start c0 hc0 hlen0 hi4
  · have hi_last : i + 1 = c0.length := by
      have h := (hc0.getVert_endpoint_iff hi).mp hi1
      omega
    have hrev : c0.reverse.getVert 1 = prefixRev 4 4 := by
      rw [Walk.getVert_reverse, ← hi_last]
      simpa [Nat.add_sub_cancel] using hi4
    exact not_exists_isCycle_six_one_four_start c0.reverse hc0.reverse (by simpa using hlen0) hrev

/-- Both `s(1, prefixRev 4 2)` and `s(1, prefixRev 4 3)` lie in a `6`-cycle of `pancakeGraph 4`. -/
theorem exists_isCycle_six_one_two_and_three :
    ∃ c : (pancakeGraph 4).Walk 1 1,
      c.IsCycle ∧ c.length = 6 ∧
        s(1, prefixRev 4 2) ∈ c.edges ∧ s(1, prefixRev 4 3) ∈ c.edges := by
  have hword5 : IsFlipWord 4 [3, 2, 3, 2, 3] := by decide
  have hprod : prefixRev 4 2 * prefixRevProd 4 [3, 2, 3, 2, 3] = 1 := by
    apply permToTup4_injective
    have hm := permToTup4_mul_prefixRevProd (prefixRev 4 2) [3, 2, 3, 2, 3] hword5
    have h2 : permToTup4 (prefixRev 4 2) = flipTup4 2 ⟨0, 1, 2, 3⟩ := by
      simpa [permToTup4_one] using
        permToTup4_mul_prefixRev (1 : Equiv.Perm (Fin 4)) ⟨by omega, by omega⟩
    rw [hm, h2, permToTup4_one]
    decide
  let q : (pancakeGraph 4).Walk (prefixRev 4 2) 1 :=
    (pancakeWalkOfFlips 4 (prefixRev 4 2) [3, 2, 3, 2, 3] (isFlipWord_iff.mp hword5)).copy rfl
      hprod
  have hq_len : q.length = 5 :=
    (Walk.length_copy
      (pancakeWalkOfFlips 4 (prefixRev 4 2) [3, 2, 3, 2, 3] (isFlipWord_iff.mp hword5)) rfl
      hprod).trans
      (length_pancakeWalkOfFlips 4 (prefixRev 4 2) [3, 2, 3, 2, 3] (isFlipWord_iff.mp hword5))
  have hq_get (t : Fin 6) : permToTup4 (q.getVert t.val) =
      tup4Exec (flipTup4 2 ⟨0, 1, 2, 3⟩) ([3, 2, 3, 2, 3].take t.val) := by
    rw [show q.getVert t.val =
        (pancakeWalkOfFlips 4 (prefixRev 4 2) [3, 2, 3, 2, 3]
          (isFlipWord_iff.mp hword5)).getVert t.val from Walk.getVert_copy _ _ _ _]
    rw [getVert_pancakeWalkOfFlips 4 _ _ _ t.val (by simp; omega)]
    rw [permToTup4_mul_prefixRevProd _ _ (fun x hx ↦ hword5 x (List.mem_of_mem_take hx))]
    have h2 : permToTup4 (prefixRev 4 2) = flipTup4 2 ⟨0, 1, 2, 3⟩ := by
      simpa [permToTup4_one] using
        permToTup4_mul_prefixRev (1 : Equiv.Perm (Fin 4)) ⟨by omega, by omega⟩
    rw [h2]
  have hq_path : q.IsPath := by
    rw [← Walk.IsPath.getVert_injOn_iff]
    intro a ha b hb hab
    simp only [Set.mem_ofPred_eq, hq_len] at ha hb
    have ha' : a < 6 := Nat.lt_succ_of_le ha
    have hb' : b < 6 := Nat.lt_succ_of_le hb
    have hEq := congrArg permToTup4 hab
    change permToTup4 (q.getVert (⟨a, ha'⟩ : Fin 6).val) =
      permToTup4 (q.getVert (⟨b, hb'⟩ : Fin 6).val) at hEq
    rw [hq_get ⟨a, ha'⟩, hq_get ⟨b, hb'⟩] at hEq
    have hinj : ∀ s t : Fin 6, s ≠ t →
        tup4Exec (flipTup4 2 ⟨0, 1, 2, 3⟩) ([3, 2, 3, 2, 3].take s.val) ≠
          tup4Exec (flipTup4 2 ⟨0, 1, 2, 3⟩) ([3, 2, 3, 2, 3].take t.val) := by
      decide
    by_contra hne
    have hs_ne : (⟨a, ha'⟩ : Fin 6) ≠ ⟨b, hb'⟩ := fun h ↦ hne (congrArg Fin.val h)
    exact hinj ⟨a, ha'⟩ ⟨b, hb'⟩ hs_ne hEq
  have hadj : (pancakeGraph 4).Adj 1 (prefixRev 4 2) :=
    pancakeGraph_adj.mpr ⟨2, by omega, by omega, (one_mul _).symm⟩
  have hnot_edge : s(1, prefixRev 4 2) ∉ q.edges := by
    intro hmem
    rw [Sym2.eq_swap] at hmem
    have hsnd : (1 : Equiv.Perm (Fin 4)) = q.snd := hq_path.eq_snd_of_mem_edges hmem
    have h5 : q.getVert 5 = 1 := hq_len ▸ Walk.getVert_length q
    have h5t := congrArg permToTup4 h5
    have h1t := congrArg permToTup4 hsnd
    rw [h1t, snd_eq_getVert_one q] at h5t
    change permToTup4 (q.getVert (5 : Fin 6).val) =
      permToTup4 (q.getVert (1 : Fin 6).val) at h5t
    rw [hq_get 5, hq_get 1] at h5t
    revert h5t
    decide
  let c : (pancakeGraph 4).Walk 1 1 := Walk.cons hadj q
  have hc : c.IsCycle := (Walk.cons_isCycle_iff q hadj).mpr ⟨hq_path, hnot_edge⟩
  have hc_len : c.length = 6 := by simp [c, hq_len]
  have hed2 : s(1, prefixRev 4 2) ∈ c.edges := by simp [c]
  have hed3 : s(1, prefixRev 4 3) ∈ c.edges := by
    have h5_eq : c.getVert 5 = prefixRev 4 3 := by
      apply permToTup4_injective
      change permToTup4 (q.getVert (4 : Fin 6).val) = permToTup4 (prefixRev 4 3)
      rw [hq_get 4]
      have h3 : permToTup4 (prefixRev 4 3) = flipTup4 3 ⟨0, 1, 2, 3⟩ := by
        simpa [permToTup4_one] using
          permToTup4_mul_prefixRev (1 : Equiv.Perm (Fin 4)) ⟨by omega, by omega⟩
      rw [h3]
      decide
    have h6_eq : c.getVert 6 = 1 := hc_len ▸ Walk.getVert_length c
    have hmem5 := (Walk.mk_mem_edges_iff_exists c).mpr ⟨5, by simp [hc_len], rfl⟩
    rw [h5_eq, h6_eq, Sym2.eq_swap] at hmem5
    exact hmem5
  exact ⟨c, hc, hc_len, hed2, hed3⟩

/-- Every graph automorphism of `pancakeGraph 4` commutes with right multiplication by
`prefixRev 4 4`. -/
theorem aut_mul_prefixRev_four (φ : pancakeGraph 4 ≃g pancakeGraph 4) (u : Equiv.Perm (Fin 4)) :
    φ (u * prefixRev 4 4) = φ u * prefixRev 4 4 := by
  let ψ : pancakeGraph 4 ≃g pancakeGraph 4 :=
    ((pancakeGraphMulLeftIso 4 u).trans φ).trans (pancakeGraphMulLeftIso 4 (φ u)⁻¹)
  have hψ1 : ψ 1 = 1 := by
    simp [ψ, pancakeGraphMulLeftIso_apply]
  have hadj4 : (pancakeGraph 4).Adj 1 (prefixRev 4 4) :=
    pancakeGraph_adj.mpr ⟨4, by omega, by omega, (one_mul _).symm⟩
  have hadjψ : (pancakeGraph 4).Adj 1 (ψ (prefixRev 4 4)) := by
    simpa [hψ1] using ψ.map_rel_iff.mpr hadj4
  obtain ⟨k, hk2, hk4, hψ4⟩ := pancakeGraph_adj.mp hadjψ
  have hk_cases : k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · exfalso
    obtain ⟨c, hc, hlen, hed2, _⟩ := exists_isCycle_six_one_two_and_three
    let c' := c.map ψ.symm.toHom
    have hc' : c'.IsCycle := hc.map ψ.symm.injective
    have hlen' : c'.length = 6 := by simpa [c'] using hlen
    have hed' : s(1, prefixRev 4 4) ∈ c'.edges := by
      have hmem : s(ψ.symm 1, ψ.symm (prefixRev 4 2)) ∈ c'.edges := by
        rw [Walk.edges_map, List.mem_map]
        exact ⟨s(1, prefixRev 4 2), hed2, rfl⟩
      have hsymm1 : ψ.symm 1 = 1 := by
        conv_lhs => rw [← hψ1]
        exact ψ.symm_apply_apply 1
      have hψ4' : ψ (prefixRev 4 4) = prefixRev 4 2 := by simpa [one_mul] using hψ4
      have hsymm4 : ψ.symm (prefixRev 4 2) = prefixRev 4 4 := by
        rw [← hψ4', ψ.symm_apply_apply]
      rwa [hsymm1, hsymm4] at hmem
    exact not_exists_isCycle_six_one_four c' hc' hlen' hed'
  · exfalso
    obtain ⟨c, hc, hlen, _, hed3⟩ := exists_isCycle_six_one_two_and_three
    let c' := c.map ψ.symm.toHom
    have hc' : c'.IsCycle := hc.map ψ.symm.injective
    have hlen' : c'.length = 6 := by simpa [c'] using hlen
    have hed' : s(1, prefixRev 4 4) ∈ c'.edges := by
      have hmem : s(ψ.symm 1, ψ.symm (prefixRev 4 3)) ∈ c'.edges := by
        rw [Walk.edges_map, List.mem_map]
        exact ⟨s(1, prefixRev 4 3), hed3, rfl⟩
      have hsymm1 : ψ.symm 1 = 1 := by
        conv_lhs => rw [← hψ1]
        exact ψ.symm_apply_apply 1
      have hψ4' : ψ (prefixRev 4 4) = prefixRev 4 3 := by simpa [one_mul] using hψ4
      have hsymm4 : ψ.symm (prefixRev 4 3) = prefixRev 4 4 := by
        rw [← hψ4', ψ.symm_apply_apply]
      rwa [hsymm1, hsymm4] at hmem
    exact not_exists_isCycle_six_one_four c' hc' hlen' hed'
  · have hEq : (φ u)⁻¹ * φ (u * prefixRev 4 4) = prefixRev 4 4 := by
      simpa [ψ, pancakeGraphMulLeftIso_apply, one_mul] using hψ4
    calc
      φ (u * prefixRev 4 4) = φ u * ((φ u)⁻¹ * φ (u * prefixRev 4 4)) := by simp
      _ = φ u * prefixRev 4 4 := by rw [hEq]

end CycleAsymmetry

/-! ### 3. Exact `P_4` Distances, Distance-Signature Rigidity, and `|Aut(P_4)| ≤ 48` -/

section AutomorphismBound

private def allTable4 : List (Tup4 × List ℕ) :=
  [ (⟨0, 1, 2, 3⟩, []),
    (⟨1, 0, 2, 3⟩, [2]),
    (⟨2, 1, 0, 3⟩, [3]),
    (⟨3, 2, 1, 0⟩, [4]),
    (⟨2, 0, 1, 3⟩, [2, 3]),
    (⟨3, 2, 0, 1⟩, [2, 4]),
    (⟨1, 2, 0, 3⟩, [3, 2]),
    (⟨3, 0, 1, 2⟩, [3, 4]),
    (⟨2, 3, 1, 0⟩, [4, 2]),
    (⟨1, 2, 3, 0⟩, [4, 3]),
    (⟨0, 2, 1, 3⟩, [2, 3, 2]),
    (⟨3, 1, 0, 2⟩, [2, 3, 4]),
    (⟨2, 3, 0, 1⟩, [2, 4, 2]),
    (⟨0, 2, 3, 1⟩, [2, 4, 3]),
    (⟨3, 0, 2, 1⟩, [3, 2, 4]),
    (⟨0, 3, 1, 2⟩, [3, 4, 2]),
    (⟨1, 0, 3, 2⟩, [3, 4, 3]),
    (⟨1, 3, 2, 0⟩, [4, 2, 3]),
    (⟨0, 1, 3, 2⟩, [4, 2, 4]),
    (⟨2, 1, 3, 0⟩, [4, 3, 2]),
    (⟨0, 3, 2, 1⟩, [4, 3, 4]),
    (⟨3, 1, 2, 0⟩, [2, 3, 2, 4]),
    (⟨1, 3, 0, 2⟩, [2, 3, 4, 2]),
    (⟨2, 0, 3, 1⟩, [2, 4, 3, 2]) ]

private def tup4DistFromId (t : Tup4) : ℕ :=
  match allTable4.find? (fun p ↦ p.1 == t) with
  | some (_, ks) => ks.length
  | none => 4

private def flipsOfLen4 : ℕ → List (List ℕ)
  | 0 => [[]]
  | m + 1 => [2, 3, 4].flatMap fun a ↦ (flipsOfLen4 m).map (a :: ·)

private def shortFlips4 : List (List ℕ) :=
  flipsOfLen4 0 ++ flipsOfLen4 1 ++ flipsOfLen4 2 ++ flipsOfLen4 3

private lemma mem_flipsOfLen4 {m : ℕ} {L : List ℕ} (hword : IsFlipWord 4 L)
    (hlen : L.length = m) : L ∈ flipsOfLen4 m := by
  induction m generalizing L with
  | zero =>
    cases L with
    | nil => simp [flipsOfLen4]
    | cons _ _ => simp at hlen
  | succ m ih =>
    cases L with
    | nil => simp at hlen
    | cons a rest =>
      obtain ⟨ha, hword'⟩ := isFlipWord_cons.mp hword
      have hrest := ih hword' (by simpa using hlen)
      simp only [flipsOfLen4, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil,
        or_false]
      exact ⟨a, by omega, rest, hrest, rfl⟩

private lemma mem_shortFlips4 {L : List ℕ} (hword : IsFlipWord 4 L) (hlen : L.length ≤ 3) :
    L ∈ shortFlips4 := by
  have hcases : L.length = 0 ∨ L.length = 1 ∨ L.length = 2 ∨ L.length = 3 := by omega
  rcases hcases with h | h | h | h <;> simp only [shortFlips4, List.mem_append]
  · exact Or.inl (Or.inl (Or.inl (mem_flipsOfLen4 hword h)))
  · exact Or.inl (Or.inl (Or.inr (mem_flipsOfLen4 hword h)))
  · exact Or.inl (Or.inr (mem_flipsOfLen4 hword h))
  · exact Or.inr (mem_flipsOfLen4 hword h)

private lemma allTable4_valid :
    allTable4.all (fun p ↦
      isFlip4Bool p.2 && (tup4Exec ⟨0, 1, 2, 3⟩ p.2 == p.1) &&
      (tup4DistFromId p.1 == p.2.length) && (p.2.length ≤ 4)) = true := by
  decide

private lemma allTable4_nodup : tupNodup (allTable4.map Prod.fst) = true := by
  decide

private lemma allTable4_length : allTable4.length = 24 := by
  decide

private lemma shortFlips4_lower :
    shortFlips4.all (fun L ↦ tup4DistFromId (tup4Exec ⟨0, 1, 2, 3⟩ L) ≤ L.length) = true := by
  decide

private lemma exists_mem_allTable4 (σ : Equiv.Perm (Fin 4)) :
    ∃ p ∈ allTable4, prefixRevProd 4 p.2 = σ := by
  let permList : List (Equiv.Perm (Fin 4)) := allTable4.map (fun p ↦ prefixRevProd 4 p.2)
  have hmap : permList.map permToTup4 = allTable4.map Prod.fst := by
    simp only [permList, List.map_map, Function.comp_def, List.map_inj_left]
    intro p hp
    have hval := List.all_eq_true.mp allTable4_valid p hp
    simp only [Bool.and_eq_true, beq_iff_eq] at hval
    have hword : IsFlipWord 4 p.2 := isFlip4Bool_iff.mp hval.1.1.1
    simpa [permToTup4_one] using (permToTup4_mul_prefixRevProd 1 p.2 hword).trans hval.1.1.2
  have hnd : permList.Nodup := by
    refine List.Nodup.of_map permToTup4 ?_
    rw [hmap]
    exact tupNodup_imp_nodup allTable4_nodup
  have huniv : permList.toFinset = Finset.univ := by
    refine Finset.eq_univ_of_card permList.toFinset ?_
    rw [List.toFinset_card_of_nodup hnd, Fintype.card_perm, Fintype.card_fin]
    have hplen : permList.length = 24 := by simpa [permList] using allTable4_length
    rw [hplen]
    decide
  have hmem : σ ∈ permList := by
    rw [← List.mem_toFinset, huniv]
    exact Finset.mem_univ σ
  rw [List.mem_map] at hmem
  exact hmem

private lemma dist_pancakeGraph_four_one_eq (σ : Equiv.Perm (Fin 4)) :
    (pancakeGraph 4).dist 1 σ = tup4DistFromId (permToTup4 σ) := by
  obtain ⟨p, hp, rfl⟩ := exists_mem_allTable4 σ
  have hval := List.all_eq_true.mp allTable4_valid p hp
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hval
  have hword : IsFlipWord 4 p.2 := isFlip4Bool_iff.mp hval.1.1.1
  have htup : permToTup4 (prefixRevProd 4 p.2) = p.1 := by
    simpa [permToTup4_one] using (permToTup4_mul_prefixRevProd 1 p.2 hword).trans hval.1.1.2
  have hdist_eq : tup4DistFromId (permToTup4 (prefixRevProd 4 p.2)) = p.2.length := by
    rw [htup]
    exact hval.1.2
  have hle : (pancakeGraph 4).dist 1 (prefixRevProd 4 p.2) ≤ p.2.length := by
    have hex := exists_walk_length_eq_pancakeGraph_iff_flipWord.mpr
      ⟨p.2, rfl, hword, by rw [inv_one, one_mul]⟩
    obtain ⟨w, hw⟩ := hex
    exact hw ▸ (pancakeGraph 4).dist_le w
  have hge : p.2.length ≤ (pancakeGraph 4).dist 1 (prefixRevProd 4 p.2) := by
    by_contra hlt
    have hlt' : (pancakeGraph 4).dist 1 (prefixRevProd 4 p.2) < p.2.length := by omega
    have hle3 : (pancakeGraph 4).dist 1 (prefixRevProd 4 p.2) ≤ 3 := by omega
    obtain ⟨w, hw⟩ := (connected_pancakeGraph 4 1 (prefixRevProd 4 p.2)).exists_walk_length_eq_dist
    obtain ⟨L, hLlen, hLword, hLprod⟩ :=
      exists_walk_length_eq_pancakeGraph_iff_flipWord.mp ⟨w, hw⟩
    have hmemL : L ∈ shortFlips4 := mem_shortFlips4 hLword (by omega)
    have hchk := List.all_eq_true.mp shortFlips4_lower L hmemL
    simp only [decide_eq_true_eq] at hchk
    simp only [inv_one, one_mul] at hLprod
    have hexec : tup4Exec ⟨0, 1, 2, 3⟩ L = p.1 := by
      rw [← htup, ← permToTup4_one, ← permToTup4_mul_prefixRevProd 1 L hLword]
      simp only [one_mul, hLprod]
    rw [hexec, hval.1.2] at hchk
    omega
  rw [hdist_eq]
  exact le_antisymm hle hge

private def c3Tups4 : List Tup4 :=
  [ ⟨0, 1, 2, 3⟩, ⟨1, 0, 2, 3⟩, ⟨2, 0, 1, 3⟩, ⟨0, 2, 1, 3⟩, ⟨1, 2, 0, 3⟩, ⟨2, 1, 0, 3⟩ ]

private def c3Perms4 : List (Equiv.Perm (Fin 4)) :=
  [ 1, prefixRev 4 2, prefixRevProd 4 [2, 3], prefixRevProd 4 [2, 3, 2],
    prefixRevProd 4 [3, 2], prefixRev 4 3 ]

private lemma c3Perms4_map : c3Perms4.map permToTup4 = c3Tups4 := by
  have h1 : permToTup4 (1 : Equiv.Perm (Fin 4)) = ⟨0, 1, 2, 3⟩ := rfl
  have h2 : permToTup4 (prefixRev 4 2) = ⟨1, 0, 2, 3⟩ := by
    simpa [permToTup4_one] using
      (permToTup4_mul_prefixRev 1 ⟨by omega, by omega⟩).trans (by decide)
  have h23 : permToTup4 (prefixRevProd 4 [2, 3]) = ⟨2, 0, 1, 3⟩ := by
    simpa [permToTup4_one] using
      (permToTup4_mul_prefixRevProd 1 [2, 3] (by decide)).trans (by decide)
  have h232 : permToTup4 (prefixRevProd 4 [2, 3, 2]) = ⟨0, 2, 1, 3⟩ := by
    simpa [permToTup4_one] using
      (permToTup4_mul_prefixRevProd 1 [2, 3, 2] (by decide)).trans (by decide)
  have h32 : permToTup4 (prefixRevProd 4 [3, 2]) = ⟨1, 2, 0, 3⟩ := by
    simpa [permToTup4_one] using
      (permToTup4_mul_prefixRevProd 1 [3, 2] (by decide)).trans (by decide)
  have h3 : permToTup4 (prefixRev 4 3) = ⟨2, 1, 0, 3⟩ := by
    simpa [permToTup4_one] using
      (permToTup4_mul_prefixRev 1 ⟨by omega, by omega⟩).trans (by decide)
  simp only [c3Perms4, List.map_cons, List.map_nil, c3Tups4, h1, h2, h23, h232, h32, h3]

private def sig4 (t : Tup4) : List ℕ :=
  c3Tups4.map fun c ↦ tup4DistFromId (tup4Mul (tup4Inv t) c)

private lemma sig4_nodup : ((allTable4.map Prod.fst).map sig4).Nodup := by
  decide

private lemma sig4_injective (u v : Equiv.Perm (Fin 4))
    (h : ∀ c ∈ c3Perms4, (pancakeGraph 4).dist u c = (pancakeGraph 4).dist v c) :
    u = v := by
  obtain ⟨pu, hpu, rfl⟩ := exists_mem_allTable4 u
  obtain ⟨pv, hpv, rfl⟩ := exists_mem_allTable4 v
  have hdist_u (c : Equiv.Perm (Fin 4)) :
      (pancakeGraph 4).dist (prefixRevProd 4 pu.2) c =
        tup4DistFromId (tup4Mul (tup4Inv (permToTup4 (prefixRevProd 4 pu.2))) (permToTup4 c)) := by
    have hmul := dist_pancakeGraph_mul_left 4 (prefixRevProd 4 pu.2)⁻¹ (prefixRevProd 4 pu.2) c
    rw [inv_mul_cancel] at hmul
    rw [← hmul, dist_pancakeGraph_four_one_eq, permToTup4_mul, permToTup4_inv]
  have hdist_v (c : Equiv.Perm (Fin 4)) :
      (pancakeGraph 4).dist (prefixRevProd 4 pv.2) c =
        tup4DistFromId (tup4Mul (tup4Inv (permToTup4 (prefixRevProd 4 pv.2))) (permToTup4 c)) := by
    have hmul := dist_pancakeGraph_mul_left 4 (prefixRevProd 4 pv.2)⁻¹ (prefixRevProd 4 pv.2) c
    rw [inv_mul_cancel] at hmul
    rw [← hmul, dist_pancakeGraph_four_one_eq, permToTup4_mul, permToTup4_inv]
  have hval_u := List.all_eq_true.mp allTable4_valid pu hpu
  have hval_v := List.all_eq_true.mp allTable4_valid pv hpv
  simp only [Bool.and_eq_true, beq_iff_eq] at hval_u hval_v
  have htu : permToTup4 (prefixRevProd 4 pu.2) = pu.1 := by
    simpa [permToTup4_one] using
      (permToTup4_mul_prefixRevProd 1 pu.2 (isFlip4Bool_iff.mp hval_u.1.1.1)).trans hval_u.1.1.2
  have htv : permToTup4 (prefixRevProd 4 pv.2) = pv.1 := by
    simpa [permToTup4_one] using
      (permToTup4_mul_prefixRevProd 1 pv.2 (isFlip4Bool_iff.mp hval_v.1.1.1)).trans hval_v.1.1.2
  have hsig : sig4 pu.1 = sig4 pv.1 := by
    simp only [sig4, ← c3Perms4_map, List.map_map, Function.comp_def, List.map_inj_left]
    intro c hc
    have heqc := h c hc
    rw [hdist_u c, hdist_v c, htu, htv] at heqc
    exact heqc
  have htup_eq : pu.1 = pv.1 := eq_of_nodup_map sig4 sig4_nodup
    (List.mem_map.mpr ⟨pu, hpu, rfl⟩) (List.mem_map.mpr ⟨pv, hpv, rfl⟩) hsig
  apply permToTup4_injective
  rw [htu, htv, htup_eq]

private lemma aut_step_two_or_three (χ : pancakeGraph 4 ≃g pancakeGraph 4)
    {u : Equiv.Perm (Fin 4)} {k a : ℕ} (hk : k = 2 ∨ k = 3) (ha : a = 2 ∨ a = 3) (hne : a ≠ k)
    (hu : χ u = u) (ha_fix : χ (u * prefixRev 4 a) = u * prefixRev 4 a) :
    χ (u * prefixRev 4 k) = u * prefixRev 4 k := by
  have hadj : (pancakeGraph 4).Adj u (u * prefixRev 4 k) :=
    pancakeGraph_adj.mpr ⟨k, by omega, by omega, rfl⟩
  have hadj' : (pancakeGraph 4).Adj u (χ (u * prefixRev 4 k)) := by
    simpa [hu] using χ.map_rel_iff.mpr hadj
  obtain ⟨m, hm2, hm4, hm_eq⟩ := pancakeGraph_adj.mp hadj'
  have hm_cases : m = 2 ∨ m = 3 ∨ m = 4 := by omega
  rcases hm_cases with rfl | rfl | rfl
  · rcases hk with rfl | rfl
    · exact hm_eq
    · exfalso
      rcases ha with rfl | rfl
      · have hmul : u * prefixRev 4 3 = u * prefixRev 4 2 :=
          (χ.injective (hm_eq.trans ha_fix.symm))
        have hr : prefixRev 4 3 = prefixRev 4 2 := mul_left_cancel hmul
        exact absurd (prefixRev_injective (by omega) (by omega) (by omega) (by omega) hr)
          (by omega)
      · exact hne rfl
  · rcases hk with rfl | rfl
    · exfalso
      rcases ha with rfl | rfl
      · exact hne rfl
      · have h23 : u * prefixRev 4 2 = u * prefixRev 4 3 :=
          χ.injective (hm_eq.trans ha_fix.symm)
        have hr : prefixRev 4 2 = prefixRev 4 3 := mul_left_cancel h23
        exact absurd (prefixRev_injective (by omega) (by omega) (by omega) (by omega) hr)
          (by omega)
    · exact hm_eq
  · exfalso
    have h4 : χ (u * prefixRev 4 4) = u * prefixRev 4 4 :=
      (aut_mul_prefixRev_four χ u).trans (by rw [hu])
    have hmul := χ.injective (hm_eq.trans h4.symm)
    have hr : prefixRev 4 k = prefixRev 4 4 := mul_left_cancel hmul
    exact absurd (prefixRev_injective (by omega) (by omega) (by omega) (by omega) hr) (by omega)

private lemma aut_eq_refl_of_fix_one_two (χ : pancakeGraph 4 ≃g pancakeGraph 4)
    (h1 : χ 1 = 1) (h2 : χ (prefixRev 4 2) = prefixRev 4 2) :
    χ = Iso.refl := by
  have h2' : χ (1 * prefixRev 4 2) = 1 * prefixRev 4 2 := by simpa using h2
  have h3 : χ (prefixRev 4 3) = prefixRev 4 3 := by
    simpa using aut_step_two_or_three χ (u := 1) (k := 3) (a := 2)
      (Or.inr rfl) (Or.inl rfl) (by omega) h1 h2'
  have h23 : χ (prefixRevProd 4 [2, 3]) = prefixRevProd 4 [2, 3] := by
    have hback : χ (prefixRev 4 2 * prefixRev 4 2) = prefixRev 4 2 * prefixRev 4 2 := by
      simpa [prefixRev_sq] using h1
    simpa [prefixRevProd_cons] using aut_step_two_or_three χ (u := prefixRev 4 2) (k := 3) (a := 2)
      (Or.inr rfl) (Or.inl rfl) (by omega) h2 hback
  have h32 : χ (prefixRevProd 4 [3, 2]) = prefixRevProd 4 [3, 2] := by
    have hback : χ (prefixRev 4 3 * prefixRev 4 3) = prefixRev 4 3 * prefixRev 4 3 := by
      simpa [prefixRev_sq] using h1
    simpa [prefixRevProd_cons] using aut_step_two_or_three χ (u := prefixRev 4 3) (k := 2) (a := 3)
      (Or.inl rfl) (Or.inr rfl) (by omega) h3 hback
  have h232 : χ (prefixRevProd 4 [2, 3, 2]) = prefixRevProd 4 [2, 3, 2] := by
    have hback : χ (prefixRevProd 4 [2, 3] * prefixRev 4 3) =
        prefixRevProd 4 [2, 3] * prefixRev 4 3 := by
      simpa [prefixRevProd_cons, mul_assoc, prefixRev_sq] using h2
    have hstep := aut_step_two_or_three χ (u := prefixRevProd 4 [2, 3]) (k := 2) (a := 3)
      (Or.inl rfl) (Or.inr rfl) (by omega) h23 hback
    simpa [prefixRevProd_cons, mul_assoc] using hstep
  have hfix : ∀ c ∈ c3Perms4, χ c = c := by
    intro c hc
    simp only [c3Perms4, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  exact RelIso.ext fun u ↦ sig4_injective (χ u) u fun c hc ↦ by
    calc
      (pancakeGraph 4).dist (χ u) c = (pancakeGraph 4).dist (χ u) (χ c) := by rw [hfix c hc]
      _ = (pancakeGraph 4).dist u c := χ.dist_eq u c

private noncomputable def isoToPair (φ : pancakeGraph 4 ≃g pancakeGraph 4) :
    Equiv.Perm (Fin 4) × Fin 2 :=
  let _ : Decidable (φ (prefixRev 4 2) = φ 1 * prefixRev 4 2) := Classical.propDecidable _
  if φ (prefixRev 4 2) = φ 1 * prefixRev 4 2 then (φ 1, 0) else (φ 1, 1)

private lemma isoToPair_injective : Function.Injective isoToPair := by
  classical
  intro φ ψ heq
  have h1 : φ 1 = ψ 1 := by
    have := congrArg Prod.fst heq
    dsimp [isoToPair] at this
    split_ifs at this <;> exact this
  have h2_choice (θ : pancakeGraph 4 ≃g pancakeGraph 4) :
      θ (prefixRev 4 2) = θ 1 * prefixRev 4 2 ∨
        θ (prefixRev 4 2) = θ 1 * prefixRev 4 3 := by
    have hadj : (pancakeGraph 4).Adj (θ 1) (θ (prefixRev 4 2)) :=
      θ.map_rel_iff.mpr (pancakeGraph_adj.mpr ⟨2, by omega, by omega, (one_mul _).symm⟩)
    obtain ⟨k, hk2, hk4, hk_eq⟩ := pancakeGraph_adj.mp hadj
    have hk_cases : k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · exact Or.inl hk_eq
    · exact Or.inr hk_eq
    · exfalso
      have h4 := aut_mul_prefixRev_four θ 1
      rw [one_mul] at h4
      rw [← h4] at hk_eq
      have hmul := θ.injective hk_eq
      exact absurd (prefixRev_injective (by omega) (by omega) (by omega) (by omega) hmul)
        (by omega)
  have h2 : φ (prefixRev 4 2) = ψ (prefixRev 4 2) := by
    have hsnd := congrArg Prod.snd heq
    dsimp [isoToPair] at hsnd
    split_ifs at hsnd with hφ hψ hψ
    · rw [hφ, hψ, h1]
    · simp at hsnd
    · simp at hsnd
    · have hφ3 : φ (prefixRev 4 2) = φ 1 * prefixRev 4 3 := (h2_choice φ).resolve_left hφ
      have hψ3 : ψ (prefixRev 4 2) = ψ 1 * prefixRev 4 3 := (h2_choice ψ).resolve_left hψ
      rw [hφ3, hψ3, h1]
  let χ : pancakeGraph 4 ≃g pancakeGraph 4 := φ.trans ψ.symm
  have hχ1 : χ 1 = 1 := by
    change ψ.symm (φ 1) = 1
    rw [h1, ψ.symm_apply_apply]
  have hχ2 : χ (prefixRev 4 2) = prefixRev 4 2 := by
    change ψ.symm (φ (prefixRev 4 2)) = prefixRev 4 2
    rw [h2, ψ.symm_apply_apply]
  have hχ_id := aut_eq_refl_of_fix_one_two χ hχ1 hχ2
  exact RelIso.ext fun x ↦ by
    have hx := congrArg (fun θ : pancakeGraph 4 ≃g pancakeGraph 4 ↦ θ x) hχ_id
    change ψ.symm (φ x) = x at hx
    exact (ψ.symm_apply_eq.mp hx)

/-- The automorphism group of `pancakeGraph 4` has cardinality at most `48` (in fact equal to
`48`, corresponding to `S_4 × C_2`). -/
theorem card_pancakeGraph_four_iso_le :
    Nat.card (pancakeGraph 4 ≃g pancakeGraph 4) ≤ 48 := by
  calc
    Nat.card (pancakeGraph 4 ≃g pancakeGraph 4)
        ≤ Nat.card (Equiv.Perm (Fin 4) × Fin 2) :=
          Nat.card_le_card_of_injective (f := isoToPair) isoToPair_injective
    _ = 48 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin,
        Fintype.card_fin]
      decide

end AutomorphismBound

/-! ### 4. Universal Refutation of Proposition 1 on `pancakeGraph 4` (`72 > 48`) -/

section RefutationOnFour

private def cycFour1 : List ℕ :=
  [2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 4]

private def cycFour2 : List ℕ :=
  [3, 4, 3, 4, 3, 2, 4, 3, 4, 2, 3, 4, 3, 4, 3, 4, 3, 2, 4, 3, 4, 2, 3, 4]

private def cycFour3 : List ℕ :=
  [3, 4, 3, 4, 3, 4, 2, 4, 3, 4, 3, 4, 3, 4, 2, 4, 3, 4, 3, 4, 3, 4, 2, 4]

private def cycFourList (c : Fin 3) : List ℕ :=
  match c with
  | 0 => cycFour1
  | 1 => cycFour2
  | 2 => cycFour3

private def rotFlips (L : List ℕ) (i : Fin 24) : List ℕ :=
  (L.drop i.val ++ L.take i.val).take 23

private noncomputable def cycVert (L : List ℕ) (m : ℕ) : Equiv.Perm (Fin 4) :=
  prefixRevProd 4 (L.take (m % 24))

private structure IsHamCycleWord (L : List ℕ) : Prop where
  isFlip : IsFlipWord 4 L
  len : L.length = 24
  prod_one : prefixRevProd 4 L = 1
  nodup_verts : tupNodup ((List.finRange 24).map fun k ↦
    tup4Exec ⟨0, 1, 2, 3⟩ (L.take k.val)) = true

private lemma cycFourList_spec (c : Fin 3) : IsHamCycleWord (cycFourList c) := by
  have h1 : isFlip4Bool cycFour1 = true ∧ cycFour1.length = 24 ∧
      tup4Exec ⟨0, 1, 2, 3⟩ cycFour1 = ⟨0, 1, 2, 3⟩ ∧
      tupNodup ((List.finRange 24).map fun k ↦
        tup4Exec ⟨0, 1, 2, 3⟩ (cycFour1.take k.val)) = true := by decide
  have h2 : isFlip4Bool cycFour2 = true ∧ cycFour2.length = 24 ∧
      tup4Exec ⟨0, 1, 2, 3⟩ cycFour2 = ⟨0, 1, 2, 3⟩ ∧
      tupNodup ((List.finRange 24).map fun k ↦
        tup4Exec ⟨0, 1, 2, 3⟩ (cycFour2.take k.val)) = true := by decide
  have h3 : isFlip4Bool cycFour3 = true ∧ cycFour3.length = 24 ∧
      tup4Exec ⟨0, 1, 2, 3⟩ cycFour3 = ⟨0, 1, 2, 3⟩ ∧
      tupNodup ((List.finRange 24).map fun k ↦
        tup4Exec ⟨0, 1, 2, 3⟩ (cycFour3.take k.val)) = true := by decide
  fin_cases c
  · have hw := isFlip4Bool_iff.mp h1.1
    refine ⟨hw, h1.2.1, permToTup4_injective ?_, h1.2.2.2⟩
    simpa [cycFourList, permToTup4_one] using
      (permToTup4_mul_prefixRevProd 1 cycFour1 hw).trans h1.2.2.1
  · have hw := isFlip4Bool_iff.mp h2.1
    refine ⟨hw, h2.2.1, permToTup4_injective ?_, h2.2.2.2⟩
    simpa [cycFourList, permToTup4_one] using
      (permToTup4_mul_prefixRevProd 1 cycFour2 hw).trans h2.2.2.1
  · have hw := isFlip4Bool_iff.mp h3.1
    refine ⟨hw, h3.2.1, permToTup4_injective ?_, h3.2.2.2⟩
    simpa [cycFourList, permToTup4_one] using
      (permToTup4_mul_prefixRevProd 1 cycFour3 hw).trans h3.2.2.1

private lemma rotFlips_isFlipWord {L : List ℕ} (hword : IsFlipWord 4 L) (i : Fin 24) :
    IsFlipWord 4 (rotFlips L i) := by
  intro k hk
  have hk' := List.mem_of_mem_take hk
  rw [List.mem_append] at hk'
  rcases hk' with hk' | hk'
  · exact hword k (List.mem_of_mem_drop hk')
  · exact hword k (List.mem_of_mem_take hk')

private lemma rotFlips_length {L : List ℕ} (hlen : L.length = 24) (i : Fin 24) :
    (rotFlips L i).length = 23 := by
  simp [rotFlips, hlen]

private lemma cycVert_succ {L : List ℕ} (hs : IsHamCycleWord L) (m : ℕ) :
    cycVert L (m + 1) =
      cycVert L m * prefixRev 4 (L[m % 24]'(by rw [hs.len]; exact Nat.mod_lt m (by omega))) := by
  by_cases hm : m % 24 < 23
  · have hmod : (m + 1) % 24 = m % 24 + 1 := by omega
    rw [cycVert, hmod, List.take_add_one, List.getElem?_eq_getElem (by rw [hs.len]; omega),
      Option.toList_some, prefixRevProd_append, prefixRevProd_cons, prefixRevProd_nil, mul_one]
    rfl
  · have hm23 : m % 24 = 23 := by omega
    have hmod : (m + 1) % 24 = 0 := by omega
    have hLidx : L[m % 24]'(by rw [hs.len]; exact Nat.mod_lt m (by omega)) =
        L[23]'(by rw [hs.len]; omega) := by
      congr 1
    have htake23 : L.take (m % 24) = L.take 23 := by rw [hm23]
    rw [cycVert, hmod, List.take_zero, prefixRevProd_nil, cycVert, hLidx, htake23]
    have htake : L.take 23 ++ [L[23]'(by rw [hs.len]; omega)] = L := by
      have h24 : L.take (23 + 1) = L := List.take_of_length_le hs.len.le
      have h23 : L.take 23 ++ [L[23]'(by rw [hs.len]; omega)] = L.take (23 + 1) := by
        conv_rhs =>
          rw [List.take_add_one, List.getElem?_eq_getElem (by rw [hs.len]; omega),
            Option.toList_some]
      exact h23.trans h24
    have hap : prefixRevProd 4 (L.take 23) * prefixRev 4 (L[23]'(by rw [hs.len]; omega)) =
        prefixRevProd 4 L := by
      conv_rhs => rw [← htake, prefixRevProd_append, prefixRevProd_cons, prefixRevProd_nil, mul_one]
    exact hs.prod_one.symm.trans hap.symm

private lemma cycVert_mul_rotFlips {L : List ℕ} (hs : IsHamCycleWord L) (i : Fin 24) :
    ∀ t : ℕ, t ≤ 23 → cycVert L i.val * prefixRevProd 4 ((rotFlips L i).take t) =
      cycVert L (i.val + t)
  | 0, _ => by simp
  | t + 1, ht => by
    have ht23 : t < 23 := by omega
    have hrot_len : (L.drop i.val ++ L.take i.val).length = 24 := by
      simp [hs.len]
    have hget : (L.drop i.val ++ L.take i.val)[t]'(by omega) =
        L[(i.val + t) % 24]'(by rw [hs.len]; exact Nat.mod_lt _ (by omega)) := by
      by_cases hit : t < (L.drop i.val).length
      · have hit24 : i.val + t < 24 := by
          simp only [List.length_drop, hs.len] at hit
          omega
        have hmod : i.val + t = (i.val + t) % 24 := (Nat.mod_eq_of_lt hit24).symm
        rw [List.getElem_append_left hit, List.getElem_drop]
        congr 1
      · have hlen_drop : (L.drop i.val).length = 24 - i.val := by simp [hs.len]
        have hit24 : 24 ≤ i.val + t := by omega
        have hmod : (i.val + t) % 24 = i.val + t - 24 := by omega
        rw [List.getElem_append_right (by omega), List.getElem_take]
        congr 1
        omega
    have htake_eq : (rotFlips L i).take (t + 1) =
        (rotFlips L i).take t ++
          [L[(i.val + t) % 24]'(by rw [hs.len]; exact Nat.mod_lt _ (by omega))] := by
      simp only [rotFlips, List.take_take, show min (t + 1) 23 = t + 1 by omega,
        show min t 23 = t by omega]
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some, hget]
    rw [htake_eq, prefixRevProd_append, prefixRevProd_cons, prefixRevProd_nil, mul_one,
      ← mul_assoc, cycVert_mul_rotFlips hs i t (by omega), ← cycVert_succ hs (i.val + t)]
    rfl

private lemma cycVert_injective {L : List ℕ} (hs : IsHamCycleWord L) :
    Function.Injective (fun m : Fin 24 ↦ cycVert L m.val) := by
  intro m₁ m₂ heq
  dsimp only at heq
  have h1 : permToTup4 (cycVert L m₁.val) = tup4Exec ⟨0, 1, 2, 3⟩ (L.take m₁.val) := by
    rw [cycVert, Nat.mod_eq_of_lt m₁.isLt, ← one_mul (prefixRevProd 4 (L.take m₁.val)),
      permToTup4_mul_prefixRevProd 1 (L.take m₁.val)
        (fun k hk ↦ hs.isFlip k (List.mem_of_mem_take hk))]
    rfl
  have h2 : permToTup4 (cycVert L m₂.val) = tup4Exec ⟨0, 1, 2, 3⟩ (L.take m₂.val) := by
    rw [cycVert, Nat.mod_eq_of_lt m₂.isLt, ← one_mul (prefixRevProd 4 (L.take m₂.val)),
      permToTup4_mul_prefixRevProd 1 (L.take m₂.val)
        (fun k hk ↦ hs.isFlip k (List.mem_of_mem_take hk))]
    rfl
  have htups : tup4Exec ⟨0, 1, 2, 3⟩ (L.take m₁.val) =
      tup4Exec ⟨0, 1, 2, 3⟩ (L.take m₂.val) := by
    rw [← h1, ← h2, heq]
  exact eq_of_nodup_map (fun k : Fin 24 ↦ tup4Exec ⟨0, 1, 2, 3⟩ (L.take k.val))
    (tupNodup_imp_nodup hs.nodup_verts) (List.mem_finRange m₁) (List.mem_finRange m₂) htups

private lemma cycVert_mod_inj {L : List ℕ} (hs : IsHamCycleWord L) {a b : ℕ}
    (h : cycVert L a = cycVert L b) : a % 24 = b % 24 := by
  let ma : Fin 24 := ⟨a % 24, Nat.mod_lt a (by omega)⟩
  let mb : Fin 24 := ⟨b % 24, Nat.mod_lt b (by omega)⟩
  have h' : cycVert L ma.val = cycVert L mb.val := by
    simpa [ma, mb, cycVert, Nat.mod_mod] using h
  exact congrArg Fin.val (cycVert_injective hs h')

private noncomputable def rotWalk (c : Fin 3) (i : Fin 24) :
    (pancakeGraph 4).Walk (cycVert (cycFourList c) i.val)
      (cycVert (cycFourList c) i.val * prefixRevProd 4 (rotFlips (cycFourList c) i)) :=
  pancakeWalkOfFlips 4 (cycVert (cycFourList c) i.val) (rotFlips (cycFourList c) i)
    (isFlipWord_iff.mp (rotFlips_isFlipWord (cycFourList_spec c).isFlip i))

private lemma rotWalk_length (c : Fin 3) (i : Fin 24) : (rotWalk c i).length = 23 := by
  simp [rotWalk, rotFlips_length (cycFourList_spec c).len]

private lemma rotWalk_getVert (c : Fin 3) (i : Fin 24) {t : ℕ} (ht : t ≤ 23) :
    (rotWalk c i).getVert t = cycVert (cycFourList c) (i.val + t) := by
  have htlen : t ≤ (rotFlips (cycFourList c) i).length := by
    rw [rotFlips_length (cycFourList_spec c).len]; exact ht
  simpa [rotWalk] using
    (getVert_pancakeWalkOfFlips 4 (cycVert (cycFourList c) i.val) (rotFlips (cycFourList c) i) _
      t htlen).trans (cycVert_mul_rotFlips (cycFourList_spec c) i t ht)

private lemma rotWalk_isPath (c : Fin 3) (i : Fin 24) : (rotWalk c i).IsPath := by
  rw [← Walk.IsPath.getVert_injOn_iff]
  intro t₁ ht₁ t₂ ht₂ heq
  simp only [Set.mem_ofPred_eq, rotWalk_length] at ht₁ ht₂
  rw [rotWalk_getVert c i ht₁, rotWalk_getVert c i ht₂] at heq
  have hmod := cycVert_mod_inj (cycFourList_spec c) heq
  omega

private lemma rotWalk_isHamiltonian (c : Fin 3) (i : Fin 24) : (rotWalk c i).IsHamiltonian := by
  have hp := rotWalk_isPath c i
  refine hp.isHamiltonian_of_mem fun w ↦ ?_
  have huniv : (rotWalk c i).support.toFinset = Finset.univ := by
    refine Finset.eq_univ_of_card (rotWalk c i).support.toFinset ?_
    rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support, rotWalk_length,
      Fintype.card_perm, Fintype.card_fin]
    decide
  have hmem : w ∈ (rotWalk c i).support.toFinset := huniv ▸ Finset.mem_univ w
  exact List.mem_toFinset.mp hmem

private noncomputable def fourEdgeCard (T : (pancakeGraph 4).Subgraph) : ℕ :=
  {u : Equiv.Perm (Fin 4) | T.Adj u (u * prefixRev 4 4)}.ncard

private lemma sym2_four_edge_eq_iff {u x : Equiv.Perm (Fin 4)} {k : ℕ} (hk : 2 ≤ k ∧ k ≤ 4) :
    s(x, x * prefixRev 4 4) = s(u, u * prefixRev 4 k) ↔
      k = 4 ∧ (x = u ∨ x = u * prefixRev 4 4) := by
  rw [Sym2.eq_iff]
  constructor
  · rintro (⟨rfl, h2⟩ | ⟨h1, h2⟩)
    · have hk4 : prefixRev 4 4 = prefixRev 4 k := mul_left_cancel h2
      have heq := prefixRev_injective (by omega) (by omega) (by omega) hk.2 hk4
      exact ⟨heq.symm, Or.inl rfl⟩
    · have hx : x = u * prefixRev 4 k := h1
      rw [hx, mul_assoc] at h2
      have hmul : prefixRev 4 k * prefixRev 4 4 = 1 := by
        simpa using mul_left_cancel (a := u) (h2.trans (mul_one u).symm)
      have hkeq4 : prefixRev 4 k = prefixRev 4 4 := by
        calc
          prefixRev 4 k = prefixRev 4 k * (prefixRev 4 4 * prefixRev 4 4) := by
            rw [prefixRev_sq, mul_one]
          _ = (prefixRev 4 k * prefixRev 4 4) * prefixRev 4 4 := by rw [← mul_assoc]
          _ = prefixRev 4 4 := by rw [hmul, one_mul]
      have hk4 := prefixRev_injective (by omega) hk.2 (by omega) (by omega) hkeq4
      subst hk4
      exact ⟨rfl, Or.inr hx⟩
  · rintro ⟨rfl, rfl | rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, by simp [mul_assoc, prefixRev_sq]⟩

private lemma fourEdgeCard_pancakeWalkOfFlips :
    ∀ {u : Equiv.Perm (Fin 4)} (ks : List ℕ) (hks : IsFlipWord 4 ks),
      (pancakeWalkOfFlips 4 u ks (isFlipWord_iff.mp hks)).IsPath →
        fourEdgeCard (pancakeWalkOfFlips 4 u ks (isFlipWord_iff.mp hks)).toSubgraph =
          2 * ks.count 4
  | u, [], _, _ => by
    simp only [fourEdgeCard, List.count_nil, mul_zero]
    have hset : {x : Equiv.Perm (Fin 4) |
        (pancakeWalkOfFlips 4 u [] (isFlipWord_iff.mp (isFlipWord_nil 4))).toSubgraph.Adj x
          (x * prefixRev 4 4)} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hadj
      rw [Walk.adj_toSubgraph_iff_mem_edges, pancakeWalkOfFlips_nil, Walk.edges_copy,
        Walk.edges_nil] at hadj
      exact List.not_mem_nil hadj
    rw [hset, Set.ncard_empty]
  | u, k :: ks, hks, hp => by
    obtain ⟨hk, hks'⟩ := isFlipWord_cons.mp hks
    let q := pancakeWalkOfFlips 4 (u * prefixRev 4 k) ks (isFlipWord_iff.mp hks')
    have hcons : (pancakeWalkOfFlips 4 u (k :: ks) (isFlipWord_iff.mp hks)).edges =
        s(u, u * prefixRev 4 k) :: q.edges := by
      rw [pancakeWalkOfFlips_cons, Walk.edges_copy, Walk.edges_cons]
    have hnd : (s(u, u * prefixRev 4 k) :: q.edges).Nodup := by
      rw [← hcons]
      exact hp.isTrail.edges_nodup
    have hnotmem : s(u, u * prefixRev 4 k) ∉ q.edges := (List.nodup_cons.mp hnd).1
    have hq_path : q.IsPath := by
      rw [pancakeWalkOfFlips_cons, Walk.isPath_copy] at hp
      exact hp.of_cons
    have ih := fourEdgeCard_pancakeWalkOfFlips ks hks' hq_path
    let Sq : Set (Equiv.Perm (Fin 4)) :=
      {x : Equiv.Perm (Fin 4) | q.toSubgraph.Adj x (x * prefixRev 4 4)}
    let Sp : Set (Equiv.Perm (Fin 4)) :=
      {x : Equiv.Perm (Fin 4) |
        (pancakeWalkOfFlips 4 u (k :: ks) (isFlipWord_iff.mp hks)).toSubgraph.Adj x
          (x * prefixRev 4 4)}
    have hmem_iff (x : Equiv.Perm (Fin 4)) :
        x ∈ Sp ↔ (k = 4 ∧ (x = u ∨ x = u * prefixRev 4 4)) ∨ x ∈ Sq := by
      simp only [Sp, Sq, Set.mem_ofPred_eq, Walk.adj_toSubgraph_iff_mem_edges, hcons,
        List.mem_cons]
      rw [sym2_four_edge_eq_iff hk]
    by_cases hk4 : k = 4
    · subst hk4
      have hu_not : u ∉ Sq := by
        intro hmem
        simp only [Sq, Set.mem_ofPred_eq, Walk.adj_toSubgraph_iff_mem_edges] at hmem
        exact hnotmem hmem
      have hur_not : u * prefixRev 4 4 ∉ Sq := by
        intro hmem
        simp only [Sq, Set.mem_ofPred_eq, Walk.adj_toSubgraph_iff_mem_edges] at hmem
        have hs2 : s(u * prefixRev 4 4, u * prefixRev 4 4 * prefixRev 4 4) =
            s(u, u * prefixRev 4 4) := by
          rw [mul_assoc, prefixRev_sq, mul_one, Sym2.eq_swap]
        exact hnotmem (hs2 ▸ hmem)
      have hne_ur : u ≠ u * prefixRev 4 4 := by
        intro heq
        have hr : (1 : Equiv.Perm (Fin 4)) = prefixRev 4 4 := by
          simpa using mul_left_cancel heq
        exact absurd hr.symm (prefixRev_ne_one (by omega) (by omega))
      have hSp : Sp = insert u (insert (u * prefixRev 4 4) Sq) := by
        ext x
        simp only [hmem_iff, true_and, Set.mem_insert_iff]
        tauto
      change Sp.ncard = 2 * (4 :: ks).count 4
      rw [hSp, Set.ncard_insert_of_notMem (by simp [hne_ur, hu_not]) (Set.toFinite _),
        Set.ncard_insert_of_notMem hur_not (Set.toFinite _)]
      have ih' : Sq.ncard = 2 * ks.count 4 := ih
      rw [ih', List.count_cons_self]
      omega
    · have hSp : Sp = Sq := by
        ext x
        simp [hmem_iff, hk4]
      change Sp.ncard = 2 * (k :: ks).count 4
      rw [hSp]
      have ih' : Sq.ncard = 2 * ks.count 4 := ih
      rw [ih', List.count_cons_of_ne hk4]

private lemma rotFlips_count_four_bounds {L : List ℕ} (hlen : L.length = 24) (i : Fin 24) :
    L.count 4 ≤ (rotFlips L i).count 4 + 1 ∧ (rotFlips L i).count 4 ≤ L.count 4 := by
  let rot := L.drop i.val ++ L.take i.val
  have hrot_count : rot.count 4 = L.count 4 := by
    dsimp [rot]
    rw [List.count_append, Nat.add_comm, ← List.count_append, List.take_append_drop]
  have hrot_len : rot.length = 24 := by simp [rot, hlen]
  have hsplit : rotFlips L i ++ rot.drop 23 = rot := List.take_append_drop 23 rot
  have hdrop_len : (rot.drop 23).length = 1 := by simp [hrot_len]
  have hdrop_le : (rot.drop 23).count 4 ≤ 1 := by
    calc
      (rot.drop 23).count 4 ≤ (rot.drop 23).length := List.count_le_length
      _ = 1 := hdrop_len
  have hsum : (rotFlips L i).count 4 + (rot.drop 23).count 4 = L.count 4 := by
    rw [← List.count_append, hsplit, hrot_count]
  omega

private lemma fin3_cases (c : Fin 3) : c = 0 ∨ c = 1 ∨ c = 2 := by
  fin_cases c <;> simp

private lemma rotWalk_eq_cyc_of_toSubgraph_eq {c₁ c₂ : Fin 3} {i₁ i₂ : Fin 24}
    (heq : (rotWalk c₁ i₁).toSubgraph = (rotWalk c₂ i₂).toSubgraph) : c₁ = c₂ := by
  have hcard := congrArg fourEdgeCard heq
  dsimp only [rotWalk] at hcard
  rw [fourEdgeCard_pancakeWalkOfFlips (rotFlips (cycFourList c₁) i₁)
      (rotFlips_isFlipWord (cycFourList_spec c₁).isFlip i₁) (rotWalk_isPath c₁ i₁),
    fourEdgeCard_pancakeWalkOfFlips (rotFlips (cycFourList c₂) i₂)
      (rotFlips_isFlipWord (cycFourList_spec c₂).isFlip i₂) (rotWalk_isPath c₂ i₂)] at hcard
  have hb1 := rotFlips_count_four_bounds (cycFourList_spec c₁).len i₁
  have hb2 := rotFlips_count_four_bounds (cycFourList_spec c₂).len i₂
  have hc1 : cycFour1.count 4 = 4 := by decide
  have hc2 : cycFour2.count 4 = 10 := by decide
  have hc3 : cycFour3.count 4 = 12 := by decide
  rcases fin3_cases c₁ with rfl | rfl | rfl <;>
    rcases fin3_cases c₂ with rfl | rfl | rfl <;>
    simp only [cycFourList] at hcard hb1 hb2 <;> first | rfl | omega

private lemma missing_edge_notMem_rotWalk (c : Fin 3) (i : Fin 24) :
    s(cycVert (cycFourList c) (i.val + 23), cycVert (cycFourList c) (i.val + 24)) ∉
      (rotWalk c i).edges := by
  intro hed
  obtain ⟨t, ht, hteq⟩ := (Walk.mk_mem_edges_iff_exists (rotWalk c i)).mp hed
  rw [rotWalk_length] at ht
  rw [rotWalk_getVert c i ht.le, rotWalk_getVert c i (by omega), Sym2.eq_iff] at hteq
  rcases hteq with ⟨h1, _⟩ | ⟨h1, h2⟩
  · have hmod := cycVert_mod_inj (cycFourList_spec c) h1
    omega
  · have hmod1 := cycVert_mod_inj (cycFourList_spec c) h1
    have hmod2 := cycVert_mod_inj (cycFourList_spec c) h2
    omega

private lemma missing_edge_mem_rotWalk_of_ne (c : Fin 3) {i j : Fin 24} (hne : i ≠ j) :
    s(cycVert (cycFourList c) (i.val + 23), cycVert (cycFourList c) (i.val + 24)) ∈
      (rotWalk c j).edges := by
  let t : ℕ := (i.val + 23 + 24 - j.val) % 24
  have ht23 : t < 23 := by
    have hmod_ne : (i.val + 23) % 24 ≠ (j.val + 23) % 24 := by
      intro heq
      apply hne
      apply Fin.ext
      omega
    have ht_lt24 : t < 24 := Nat.mod_lt _ (by omega)
    have hnot23 : t ≠ 23 := by
      intro h23
      apply hmod_ne
      have : (j.val + t) % 24 = (i.val + 23) % 24 := by
        dsimp [t]
        omega
      rw [h23] at this
      exact this.symm
    omega
  have hmem := (Walk.mk_mem_edges_iff_exists (rotWalk c j)).mpr
    ⟨t, by rw [rotWalk_length]; exact ht23, rfl⟩
  rw [rotWalk_getVert c j ht23.le, rotWalk_getVert c j (by omega)] at hmem
  have hmod1 : (j.val + t) % 24 = (i.val + 23) % 24 := by
    dsimp [t]
    omega
  have hmod2 : (j.val + (t + 1)) % 24 = (i.val + 24) % 24 := by
    dsimp [t]
    omega
  have hv1 : cycVert (cycFourList c) (j.val + t) = cycVert (cycFourList c) (i.val + 23) := by
    simp [cycVert, hmod1]
  have hv2 : cycVert (cycFourList c) (j.val + (t + 1)) =
      cycVert (cycFourList c) (i.val + 24) := by
    simp [cycVert, hmod2]
  rwa [hv1, hv2] at hmem

private lemma rotWalk_toSubgraph_injective :
    Function.Injective (fun p : Fin 3 × Fin 24 ↦ (rotWalk p.1 p.2).toSubgraph) := by
  intro ⟨c₁, i₁⟩ ⟨c₂, i₂⟩ heq
  dsimp only at heq
  obtain rfl := rotWalk_eq_cyc_of_toSubgraph_eq heq
  by_cases hi : i₁ = i₂
  · subst hi; rfl
  · exfalso
    have hmem : s(cycVert (cycFourList c₁) (i₁.val + 23),
        cycVert (cycFourList c₁) (i₁.val + 24)) ∈ (rotWalk c₁ i₂).toSubgraph.edgeSet :=
      (rotWalk c₁ i₂).mem_edges_toSubgraph.mpr (missing_edge_mem_rotWalk_of_ne c₁ hi)
    rw [← heq, Walk.mem_edges_toSubgraph] at hmem
    exact missing_edge_notMem_rotWalk c₁ i₁ hmem

/-- For every Hamiltonian path `p` in `pancakeGraph 4`, the automorphism-group orbit
`autOrbit (pancakeGraph 4) p.toSubgraph` is not path covering (`|Aut(P_4)| ≤ 48 < 72`). -/
theorem not_isPathCovering_autOrbit_pancakeGraph_four :
    ∀ ⦃u v : Equiv.Perm (Fin 4)⦄ (p : (pancakeGraph 4).Walk u v),
      p.IsHamiltonian → ¬ IsPathCovering (pancakeGraph 4) (autOrbit _ p.toSubgraph) := by
  intro u v p hp hcov
  have htree : ∀ T ∈ autOrbit _ p.toSubgraph, IsSpanningTree T := hcov.1
  have hinOrbit (x : Fin 3 × Fin 24) :
      ∃ φ : pancakeGraph 4 ≃g pancakeGraph 4,
        p.toSubgraph.map φ.toHom = (rotWalk x.1 x.2).toSubgraph := by
    obtain ⟨T, hTmem, hin⟩ := hcov.2 (Set.mem_univ _) (Set.mem_univ _) (rotWalk x.1 x.2)
      (rotWalk_isPath x.1 x.2)
    have hTeq : T = (rotWalk x.1 x.2).toSubgraph :=
      eq_toSubgraph_of_walkInSubgraph_isHamiltonian (htree T hTmem)
        (rotWalk_isHamiltonian x.1 x.2) hin
    rcases mem_autOrbit_iff.mp hTmem with ⟨φ, rfl⟩
    exact ⟨φ, hTeq⟩
  let f : Fin 3 × Fin 24 → pancakeGraph 4 ≃g pancakeGraph 4 :=
    fun x ↦ Classical.choose (hinOrbit x)
  have hf_inj : Function.Injective f := by
    intro x y heq
    dsimp only [f] at heq
    have hx := Classical.choose_spec (hinOrbit x)
    have hy := Classical.choose_spec (hinOrbit y)
    have hsub : (rotWalk x.1 x.2).toSubgraph = (rotWalk y.1 y.2).toSubgraph := by
      rw [← hx, ← hy, heq]
    exact rotWalk_toSubgraph_injective hsub
  let _ : Finite (pancakeGraph 4 ≃g pancakeGraph 4) :=
    Finite.of_injective isoToPair isoToPair_injective
  have hle : Nat.card (Fin 3 × Fin 24) ≤ 48 :=
    (Nat.card_le_card_of_injective f hf_inj).trans card_pancakeGraph_four_iso_le
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hle
  omega

/-- `pancakeGraph 4` is Hamiltonian and admits a Hamiltonian path, yet no Hamiltonian path in
`pancakeGraph 4` has a path-covering automorphism-group orbit. -/
theorem not_proposition1_pancakeGraph_four :
    (pancakeGraph 4).IsHamiltonian ∧
      (∃ (u v : Equiv.Perm (Fin 4)) (p : (pancakeGraph 4).Walk u v), p.IsHamiltonian) ∧
      ∀ ⦃u v : Equiv.Perm (Fin 4)⦄ (p : (pancakeGraph 4).Walk u v),
        p.IsHamiltonian → ¬ IsPathCovering (pancakeGraph 4) (autOrbit _ p.toSubgraph) :=
  ⟨isHamiltonian_pancakeGraph (by omega),
    ⟨_, _, rotWalk 0 0, rotWalk_isHamiltonian 0 0⟩,
    not_isPathCovering_autOrbit_pancakeGraph_four⟩

end RefutationOnFour

end Papers.arxiv_2204_08184
