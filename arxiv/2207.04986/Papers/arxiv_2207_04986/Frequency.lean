module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Grange, "Order-Invariance in the
   Two-Variable Fragment of First-Order Logic", arXiv:2207.04986,
   https://arxiv.org/abs/2207.04986. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_04986.EnvTypes
public import Papers.arxiv_2207_04986.PebbleGames
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin

/-!
# Neighborhood Counting, Scattering, and Frequency Thresholds (`arXiv:2207.04986`)

This module formalizes Proposition `prop:FO_neigh`, Lemma `lem:scatter`, Lemma `lem:threshold`,
and the small-model isomorphism reduction from Sections 3.1–3.2 (`sec:defneigh`, `sec:freqneigh`)
of Julien Grange, *"Order-Invariance in the Two-Variable Fragment of First-Order Logic"*
(`arXiv:2207.04986`).

## Main definitions

* `maxRelArity`, `fHat`: maximal relation arity and FO quantifier rank for neighborhood counting.
* `scatterBound`: explicit threshold `g(m, δ, s)` for Lemma `lem:scatter`.
* `freqTypesGe`, `rareOccSum`, `freqThresholdBound`, `minFreqThreshold`, `freqTypes`: frequent
  and rare `k`-neighborhood types.

## Main results

* `nbhdCountEqUpTo_of_foEquiv` (`prop:FO_neigh`): FO-similarity at depth `fHat L d k t` implies
  agreement of `k`-neighborhood-type counts up to threshold `t`.
* `exists_scattered` (`lem:scatter`): scattering elements from large subsets in bounded-degree
  structures.
* `exists_freq_threshold` (`lem:threshold`): uniform frequency threshold `T`.
* `freqTypes_eq_of_nbhdCountEqUpTo`, `not_mem_freqTypes_of_const_in_ball`,
  `equiv_of_freq_empty`: consequences for the linear-order construction.
-/

public section

namespace Papers.arxiv_2207_04986

open FirstOrder Language Structure
open Cslib.Logic.FO Cslib.Logic.FO.Locality

universe u v w w'

/-! ### Multi-step Ehrenfeucht–Fraïssé moves and Proposition `prop:FO_neigh` -/

/-- Upper bound on the arity of all relation symbols in a finite signature `L`. -/
noncomputable def maxRelArity (L : Language.{u, v}) [Finite (Σ l, L.Relations l)] : ℕ :=
  let S := (Set.toFinite (Set.univ : Set (Σ l, L.Relations l))).toFinset
  S.sup Sigma.fst

/-- Every relation symbol of `L` has arity at most `maxRelArity L`. -/
theorem le_maxRelArity {L : Language.{u, v}} [Finite (Σ l, L.Relations l)] {l : ℕ}
    (R : L.Relations l) : l ≤ maxRelArity L := by
  let S := (Set.toFinite (Set.univ : Set (Σ l, L.Relations l))).toFinset
  exact Finset.le_sup (f := Sigma.fst) (b := ⟨l, R⟩) (by simp)

/-- Restricting or reindexing pebble coordinates preserves `DuplicatorWins`. -/
theorem duplicatorWins_comp {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] :
    ∀ {r p q : ℕ} {a : Fin p → M} {b : Fin p → N} (g : Fin q → Fin p),
      DuplicatorWins L r a b → DuplicatorWins L r (a ∘ g) (b ∘ g)
  | 0, _, _, _, _, g, h =>
    duplicatorWins_zero.2 ⟨fun i j => h.partialIso.eq_iff (g i) (g j),
      fun R f => h.partialIso.relMap_iff R (g ∘ f)⟩
  | r + 1, p, q, a, b, g, h => by
    refine duplicatorWins_succ.2 ⟨⟨fun i j => h.partialIso.eq_iff (g i) (g j),
      fun R f => h.partialIso.relMap_iff R (g ∘ f)⟩, fun c => ?_, fun d => ?_⟩
    · obtain ⟨d, hd⟩ := h.forth c
      let g' : Fin (q + 1) → Fin (p + 1) := Fin.snoc (fun i => (g i).castSucc) (Fin.last p)
      have ha : Fin.snoc (a ∘ g) c = Fin.snoc a c ∘ g' := by
        funext i; cases i using Fin.lastCases <;> simp [g']
      have hb : Fin.snoc (b ∘ g) d = Fin.snoc b d ∘ g' := by
        funext i; cases i using Fin.lastCases <;> simp [g']
      exact ⟨d, ha ▸ hb ▸ duplicatorWins_comp g' hd⟩
    · obtain ⟨c, hc⟩ := h.back d
      let g' : Fin (q + 1) → Fin (p + 1) := Fin.snoc (fun i => (g i).castSucc) (Fin.last p)
      have ha : Fin.snoc (a ∘ g) c = Fin.snoc a c ∘ g' := by
        funext i; cases i using Fin.lastCases <;> simp [g']
      have hb : Fin.snoc (b ∘ g) d = Fin.snoc b d ∘ g' := by
        funext i; cases i using Fin.lastCases <;> simp [g']
      exact ⟨c, ha ▸ hb ▸ duplicatorWins_comp g' hc⟩

/-- Play `m` `forth` moves of `DuplicatorWins` on a tuple `u : Fin m → M`. -/
theorem duplicatorWins_forth_tuple {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] :
    ∀ {m n p : ℕ} {a : Fin p → M} {b : Fin p → N} (u : Fin m → M),
      DuplicatorWins L (n + m) a b →
      ∃ v : Fin m → N, DuplicatorWins L n (Fin.append a u) (Fin.append b v)
  | 0, n, p, a, b, u, h => by
    refine ⟨Fin.elim0, ?_⟩
    have ha : Fin.append a u = a ∘ Fin.cast (Nat.add_zero p) := by
      funext i; exact Fin.append_left a u ⟨i.val, by omega⟩
    have hb : Fin.append b Fin.elim0 = b ∘ Fin.cast (Nat.add_zero p) := by
      funext i; exact Fin.append_left b Fin.elim0 ⟨i.val, by omega⟩
    exact ha ▸ hb ▸ duplicatorWins_comp (Fin.cast (Nat.add_zero p)) h
  | m + 1, n, p, a, b, u, h => by
    have h1 : DuplicatorWins L ((n + 1) + m) a b := by
      simpa only [Nat.add_assoc, Nat.add_comm 1 m] using h
    obtain ⟨v', hv'⟩ := duplicatorWins_forth_tuple (u := Fin.init u) h1
    obtain ⟨d, hd⟩ := hv'.forth (u (Fin.last m))
    refine ⟨Fin.snoc v' d, ?_⟩
    let g : Fin (p + (m + 1)) → Fin (p + m + 1) := Fin.cast (Nat.add_assoc p m 1).symm
    let sA : Fin (p + m + 1) → M := Fin.snoc (Fin.append a (Fin.init u)) (u (Fin.last m))
    let sB : Fin (p + m + 1) → N := Fin.snoc (Fin.append b v') d
    have ha : Fin.append a u = sA ∘ g := by
      funext i
      cases i using Fin.addCases with
      | left i₁ =>
        have hidx : g (Fin.castAdd (m + 1) i₁) = (Fin.castAdd m i₁).castSucc := Fin.ext rfl
        simp [sA, hidx, Fin.append_left]
      | right i₂ =>
        cases i₂ using Fin.lastCases with
        | last =>
          change Fin.append a u (Fin.natAdd p (Fin.last m)) = sA (g (Fin.natAdd p (Fin.last m)))
          rw [Fin.append_right,
            show g (Fin.natAdd p (Fin.last m)) = Fin.last (p + m) from Fin.ext rfl]
          dsimp only [sA]; rw [Fin.snoc_last]
        | cast j =>
          change Fin.append a u (Fin.natAdd p j.castSucc) = sA (g (Fin.natAdd p j.castSucc))
          rw [Fin.append_right,
            show g (Fin.natAdd p j.castSucc) = (Fin.natAdd p j).castSucc from Fin.ext rfl]
          dsimp only [sA]; rw [Fin.snoc_castSucc, Fin.append_right]; rfl
    have hb : Fin.append b (Fin.snoc v' d) = sB ∘ g := by
      funext i
      cases i using Fin.addCases with
      | left i₁ =>
        have hidx : g (Fin.castAdd (m + 1) i₁) = (Fin.castAdd m i₁).castSucc := Fin.ext rfl
        simp [sB, hidx, Fin.append_left]
      | right i₂ =>
        cases i₂ using Fin.lastCases with
        | last =>
          change Fin.append b (Fin.snoc v' d) (Fin.natAdd p (Fin.last m)) =
            sB (g (Fin.natAdd p (Fin.last m)))
          rw [Fin.append_right,
            show g (Fin.natAdd p (Fin.last m)) = Fin.last (p + m) from Fin.ext rfl,
            Fin.snoc_last]
          dsimp only [sB]; rw [Fin.snoc_last]
        | cast j =>
          change Fin.append b (Fin.snoc v' d) (Fin.natAdd p j.castSucc) =
            sB (g (Fin.natAdd p j.castSucc))
          rw [Fin.append_right,
            show g (Fin.natAdd p j.castSucc) = (Fin.natAdd p j).castSucc from Fin.ext rfl,
            Fin.snoc_castSucc]
          dsimp only [sB]; rw [Fin.snoc_castSucc, Fin.append_right]
    exact ha ▸ hb ▸ duplicatorWins_comp g hd

/-- Play `m` `back` moves of `DuplicatorWins` on a tuple `v : Fin m → N`. -/
theorem duplicatorWins_back_tuple {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {m n p : ℕ} {a : Fin p → M} {b : Fin p → N}
    (v : Fin m → N) (h : DuplicatorWins L (n + m) a b) :
    ∃ u : Fin m → M, DuplicatorWins L n (Fin.append a u) (Fin.append b v) := by
  obtain ⟨u, hu⟩ := duplicatorWins_forth_tuple v h.symm
  exact ⟨u, hu.symm⟩

/-- Pull back a Gaifman walk of length at most `s` in `N` to a walk of length at most `s` in `M`
using `s * maxRelArity L` rounds of `DuplicatorWins (relLang L)`. -/
private theorem pullback_walk_of_duplicatorWins {L : Language.{u, v}} [Finite (Σ l, L.Relations l)]
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] :
    ∀ {s p : ℕ} {xs : Fin p → M} {ys : Fin p → N} (i₀ : Fin p) (y : N),
      @DuplicatorWins (relLang L) M N (relStruct L M) (relStruct L N) (s * maxRelArity L) p xs ys →
      (gaifmanGraph L N).edist (ys i₀) y ≤ s →
      ∃ x : M, (gaifmanGraph L M).edist (xs i₀) x ≤ s ∧
        @PartialIso (relLang L) M N (relStruct L M) (relStruct L N) (p + 1)
          (Fin.snoc xs x) (Fin.snoc ys y)
  | 0, p, xs, ys, i₀, y, h, hdist => by
    let _ := relStruct L M
    let _ := relStruct L N
    have hy : ys i₀ = y := SimpleGraph.edist_eq_zero_iff.1
      (nonpos_iff_eq_zero.1 (by exact_mod_cast hdist))
    refine ⟨xs i₀, by simp, ?_⟩
    subst hy
    have hpi := h.partialIso
    let idx : Fin (p + 1) → Fin p := Fin.snoc id i₀
    have hx : Fin.snoc xs (xs i₀) = xs ∘ idx := by
      funext j; cases j using Fin.lastCases <;> simp [idx]
    have hy' : Fin.snoc ys (ys i₀) = ys ∘ idx := by
      funext j; cases j using Fin.lastCases <;> simp [idx]
    rw [hx, hy']
    exact ⟨fun i j => hpi.eq_iff (idx i) (idx j),
      fun R f => hpi.relMap_iff R (idx ∘ f)⟩
  | s + 1, p, xs, ys, i₀, y, h, hdist => by
    let _ := relStruct L M
    let _ := relStruct L N
    have hne : (gaifmanGraph L N).edist (ys i₀) y ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top _) hdist
    obtain ⟨walk, hwalk⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
    cases walk with
    | nil =>
      refine ⟨xs i₀, by simp, ?_⟩
      have hpi := h.partialIso
      let idx : Fin (p + 1) → Fin p := Fin.snoc id i₀
      have hx : Fin.snoc xs (xs i₀) = xs ∘ idx := by
        funext j; cases j using Fin.lastCases <;> simp [idx]
      have hy' : Fin.snoc ys (ys i₀) = ys ∘ idx := by
        funext j; cases j using Fin.lastCases <;> simp [idx]
      rw [hx, hy']
      exact ⟨fun i j => hpi.eq_iff (idx i) (idx j),
        fun R f => hpi.relMap_iff R (idx ∘ f)⟩
    | @cons _ z _ hadj rest =>
      have hrest : (gaifmanGraph L N).edist z y ≤ s := by
        rw [← hwalk, SimpleGraph.Walk.length_cons, Nat.cast_le] at hdist
        exact (SimpleGraph.edist_le rest).trans (by exact_mod_cast (by omega : rest.length ≤ s))
      rw [gaifmanGraph_adj] at hadj
      obtain ⟨_, l, R, t, hR, ⟨a₁, ha₁⟩, a₂, ha₂⟩ := hadj
      have hl : l ≤ maxRelArity L := le_maxRelArity R
      have hmono : DuplicatorWins (relLang L) (s * maxRelArity L + l) xs ys :=
        h.mono (by rw [Nat.succ_mul]; omega)
      obtain ⟨t', ht'⟩ := duplicatorWins_back_tuple t hmono
      have hpi_step := ht'.partialIso
      have hta₁ : xs i₀ = t' a₁ := by
        have h1 : Fin.append ys t (Fin.castAdd l i₀) = Fin.append ys t (Fin.natAdd p a₁) := by
          simp [Fin.append_left, Fin.append_right, ha₁]
        have h2 := (hpi_step.eq_iff (Fin.castAdd l i₀) (Fin.natAdd p a₁)).2 h1
        simpa [Fin.append_left, Fin.append_right] using h2
      have hR' : Structure.RelMap R t' := by
        have hrel := hpi_step.relMap_iff (RelLangRel.orig R) (fun j => Fin.natAdd p j)
        have hcompB : Fin.append ys t ∘ (fun j => Fin.natAdd p j) = t := by
          funext j; simp [Fin.append_right]
        have hcompA : Fin.append xs t' ∘ (fun j => Fin.natAdd p j) = t' := by
          funext j; simp [Fin.append_right]
        rw [hcompA, hcompB] at hrel
        exact (relStruct_relMap_orig R t').1 (hrel.2 ((relStruct_relMap_orig R t).2 hR))
      have hdist1 : (gaifmanGraph L M).edist (xs i₀) (t' a₂) ≤ 1 := by
        rw [hta₁]
        exact edist_le_one_of_relMap hR' a₁ a₂
      have hdist_z : (gaifmanGraph L N).edist (Fin.append ys t (Fin.natAdd p a₂)) y ≤ s := by
        simpa [Fin.append_right, ha₂] using hrest
      obtain ⟨x, hxdist, hxpi⟩ := pullback_walk_of_duplicatorWins (Fin.natAdd p a₂) y ht' hdist_z
      have hxdist' : (gaifmanGraph L M).edist (t' a₂) x ≤ s := by
        simpa [Fin.append_right] using hxdist
      refine ⟨x, ?_, ?_⟩
      · calc (gaifmanGraph L M).edist (xs i₀) x
            ≤ (gaifmanGraph L M).edist (xs i₀) (t' a₂) + (gaifmanGraph L M).edist (t' a₂) x :=
              SimpleGraph.edist_triangle
          _ ≤ 1 + s := add_le_add hdist1 hxdist'
          _ = ((s + 1 : ℕ) : ℕ∞) := by rw [Nat.cast_add, Nat.cast_one, add_comm]
      · let emb : Fin (p + 1) → Fin (p + l + 1) :=
          Fin.snoc (fun i => (Fin.castAdd l i).castSucc) (Fin.last (p + l))
        have hxs : Fin.snoc xs x = Fin.snoc (Fin.append xs t') x ∘ emb := by
          funext j
          cases j using Fin.lastCases with
          | last => simp [emb]
          | cast i => simp [emb, Fin.append_left]
        have hys : Fin.snoc ys y = Fin.snoc (Fin.append ys t) y ∘ emb := by
          funext j
          cases j using Fin.lastCases with
          | last => simp [emb]
          | cast i => simp [emb, Fin.append_left]
        rw [hxs, hys]
        exact ⟨fun i j => hxpi.eq_iff (emb i) (emb j),
          fun R' f => hxpi.relMap_iff R' (emb ∘ f)⟩

/-- In bounded-degree structures, sufficiently deep `DuplicatorWins (relLang L)` on singleton
tuples forces isomorphic `k`-neighborhoods. -/
theorem nbhdIso_of_duplicatorWins {L : Language.{u, v}} [Finite (Σ l, L.Relations l)]
    {d k : ℕ} {A : FinStruct.{u, v, w} L} (hA : HasDegreeLe d A)
    {B : FinStruct.{u, v, w'} L}
    {a : A.carrier} {b : B.carrier}
    (h : @DuplicatorWins (relLang L) A.carrier B.carrier (relStruct L A.carrier)
      (relStruct L B.carrier) ((d + 1) ^ k + k * maxRelArity L) 1 (fun _ => a) (fun _ => b)) :
    @NbhdIso (relLang L) A.carrier B.carrier (relStruct L A.carrier) (relStruct L B.carrier)
      1 k (fun _ => a) (fun _ => b) := by
  classical
  let _ := relStruct L A.carrier
  let _ := relStruct L B.carrier
  have hballA : @ball (relLang L) A.carrier (relStruct L A.carrier) 1 (fun _ => a) k =
      ball L (fun _ : Fin 1 => a) k := ball_relStruct L _ k
  have hballB : @ball (relLang L) B.carrier (relStruct L B.carrier) 1 (fun _ => b) k =
      ball L (fun _ : Fin 1 => b) k := ball_relStruct L _ k
  let _ : Fintype (ball L (fun _ : Fin 1 => a) k) := Fintype.ofFinite _
  let eB_A := Fintype.equivFin (ball L (fun _ : Fin 1 => a) k)
  let m := Fintype.card (ball L (fun _ : Fin 1 => a) k)
  have hm : m ≤ (d + 1) ^ k := by
    have hcard : m = (ball L (fun _ : Fin 1 => a) k).ncard := by
      change Fintype.card (ball L (fun _ : Fin 1 => a) k) = _
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact hcard ▸ ball_ncard_le hA a k
  let u : Fin m → A.carrier := fun i => (eB_A.symm i).1
  have hmono : DuplicatorWins (relLang L) (k * maxRelArity L + m) (fun _ : Fin 1 => a)
      (fun _ : Fin 1 => b) := h.mono (by omega)
  obtain ⟨v, hv⟩ := duplicatorWins_forth_tuple u hmono
  have hpi := hv.partialIso
  let f : A.carrier → B.carrier := fun x =>
    if hx : x ∈ ball L (fun _ : Fin 1 => a) k then v (eB_A ⟨x, hx⟩) else b
  have hf_apply : ∀ x (hx : x ∈ ball L (fun _ : Fin 1 => a) k),
      f x = v (eB_A ⟨x, hx⟩) := fun x hx => by simp [f, hx]
  have hf_a : f a = b := by
    have ha : a ∈ ball L (fun _ : Fin 1 => a) k := mem_ball_self _ k 0
    let i₀ := eB_A ⟨a, ha⟩
    have hui₀ : u i₀ = a := by simp [u, i₀]
    have h1 : Fin.append (fun _ : Fin 1 => a) u (Fin.castAdd m 0) =
        Fin.append (fun _ : Fin 1 => a) u (Fin.natAdd 1 i₀) := by
      simp [Fin.append_left, Fin.append_right, hui₀]
    have h2 := (hpi.eq_iff (Fin.castAdd m 0) (Fin.natAdd 1 i₀)).1 h1
    simp only [Fin.append_left, Fin.append_right] at h2
    rw [hf_apply a ha]
    exact h2.symm
  have hrel_ball : ∀ {l : ℕ} (R : (relLang L).Relations l) (t : Fin l → A.carrier),
      (∀ i, t i ∈ ball L (fun _ : Fin 1 => a) k) →
      (Structure.RelMap R (f ∘ t) ↔ Structure.RelMap R t) := by
    intro l R t ht
    let idx : Fin l → Fin (1 + m) := fun i => Fin.natAdd 1 (eB_A ⟨t i, ht i⟩)
    have hA_eq : Fin.append (fun _ : Fin 1 => a) u ∘ idx = t := by
      funext i; simp [idx, Fin.append_right, u]
    have hB_eq : Fin.append (fun _ : Fin 1 => b) v ∘ idx = f ∘ t := by
      funext i; simp [idx, Fin.append_right, f, ht i]
    have h := hpi.relMap_iff R idx
    rw [hA_eq, hB_eq] at h
    exact h.symm
  have hmaps : Set.MapsTo f (ball L (fun _ : Fin 1 => a) k) (ball L (fun _ : Fin 1 => b) k) := by
    intro x hx
    rw [mem_ball_const] at hx ⊢
    have hne : (gaifmanGraph L A.carrier).edist a x ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top _) hx
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
    have hplen : p.length ≤ k := by rw [← hp, Nat.cast_le] at hx; exact hx
    have hrev : ∀ {z y : A.carrier} (q : (gaifmanGraph L A.carrier).Walk z y),
        a = y → q.length ≤ k → (gaifmanGraph L B.carrier).edist b (f z) ≤ q.length := by
      intro z y q
      induction q with
      | nil => intro hy _; subst hy; rw [hf_a]; simp
      | @cons w₁ w₂ w₃ hadj rest ih =>
        intro hw₃ hq
        subst hw₃
        have hrest_le : rest.length ≤ k := by
          simp only [SimpleGraph.Walk.length_cons] at hq; omega
        have hw₂_dist : (gaifmanGraph L A.carrier).edist a w₂ ≤ ((k - 1 : ℕ) : ℕ∞) := by
          have h1 : (gaifmanGraph L A.carrier).edist a w₂ ≤ (rest.length : ℕ∞) := by
            simpa only [SimpleGraph.Walk.length_reverse] using SimpleGraph.edist_le rest.reverse
          simp only [SimpleGraph.Walk.length_cons] at hq
          exact h1.trans (by exact_mod_cast (by omega : rest.length ≤ k - 1))
        obtain ⟨_, l, R, t, hR, ⟨i₁, hi₁⟩, i₂, hi₂⟩ := gaifmanGraph_adj.1 hadj
        have ht_in : ∀ j, t j ∈ ball L (fun _ : Fin 1 => a) k := by
          intro j
          rw [mem_ball_const]
          have hstep : (gaifmanGraph L A.carrier).edist w₂ (t j) ≤ 1 :=
            hi₂ ▸ edist_le_one_of_relMap hR i₂ j
          have hkk : 1 ≤ k := by simp only [SimpleGraph.Walk.length_cons] at hq; omega
          calc (gaifmanGraph L A.carrier).edist a (t j)
              ≤ (gaifmanGraph L A.carrier).edist a w₂ + (gaifmanGraph L A.carrier).edist w₂ (t j) :=
                SimpleGraph.edist_triangle
            _ ≤ ((k - 1 : ℕ) : ℕ∞) + 1 := add_le_add hw₂_dist hstep
            _ = (k : ℕ∞) := by norm_cast; omega
        have hR_B : Structure.RelMap R (f ∘ t) :=
          (relStruct_relMap_orig R (f ∘ t)).1
            ((hrel_ball (RelLangRel.orig R) t ht_in).2 ((relStruct_relMap_orig R t).2 hR))
        have hedge : (gaifmanGraph L B.carrier).edist (f w₂) (f w₁) ≤ 1 := by
          have := edist_le_one_of_relMap hR_B i₂ i₁
          simpa [Function.comp_apply, hi₁, hi₂] using this
        calc (gaifmanGraph L B.carrier).edist b (f w₁)
            ≤ (gaifmanGraph L B.carrier).edist b (f w₂) +
                (gaifmanGraph L B.carrier).edist (f w₂) (f w₁) :=
              SimpleGraph.edist_triangle
          _ ≤ rest.length + 1 := add_le_add (ih rfl hrest_le) hedge
          _ = ((SimpleGraph.Walk.cons hadj rest).length : ℕ∞) := by
              simp [SimpleGraph.Walk.length_cons]
    exact (hrev p.reverse rfl (by simpa using hplen)).trans
      (by simpa [SimpleGraph.Walk.length_reverse] using (Nat.cast_le.2 hplen : (p.length : ℕ∞) ≤ k))
  refine nbhdIso_iff.2 ⟨f, ⟨?_, fun _ => hf_a, fun R t ht => hrel_ball R t (by rwa [hballA] at ht)⟩⟩
  rw [hballA, hballB]
  refine ⟨hmaps, ?_, ?_⟩
  · intro x hx y hy hxy
    rw [hf_apply x hx, hf_apply y hy] at hxy
    have h1 := (hpi.eq_iff (Fin.natAdd 1 (eB_A ⟨x, hx⟩)) (Fin.natAdd 1 (eB_A ⟨y, hy⟩))).2
      (by simpa [Fin.append_right] using hxy)
    simpa [Fin.append_right, u] using h1
  · intro y hy
    rw [mem_ball_const] at hy
    have hdist : (gaifmanGraph L B.carrier).edist
        (Fin.append (fun _ : Fin 1 => b) v (Fin.castAdd m 0)) y ≤ k := by
      simpa [Fin.append_left] using hy
    obtain ⟨x, hxdist, hxpi⟩ := pullback_walk_of_duplicatorWins (Fin.castAdd m 0) y hv hdist
    have hxball : x ∈ ball L (fun _ : Fin 1 => a) k := by
      rw [mem_ball_const]
      simpa [Fin.append_left] using hxdist
    refine ⟨x, hxball, ?_⟩
    let j := eB_A ⟨x, hxball⟩
    let snocA : Fin (1 + m + 1) → A.carrier := Fin.snoc (Fin.append (fun _ : Fin 1 => a) u) x
    have h1 : snocA (Fin.natAdd 1 j).castSucc = snocA (Fin.last (1 + m)) := by
      dsimp only [snocA]
      rw [Fin.snoc_castSucc, Fin.snoc_last, Fin.append_right]
      simp [u, j]
    have h2 := (hxpi.eq_iff (Fin.natAdd 1 j).castSucc (Fin.last (1 + m))).1 h1
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.append_right] at h2
    rw [hf_apply x hxball]
    exact h2

/-- The FO quantifier-rank depth `fHat L d k t` needed for Proposition `prop:FO_neigh`. -/
noncomputable def fHat (L : Language.{u, v}) [Finite (Σ l, L.Relations l)] (d k t : ℕ) : ℕ :=
  (t + 1) + (d + 1) ^ k + k * maxRelArity L

/-- One-sided lower-bound transfer for neighborhood-type counts from `RelFOEquiv`. -/
private theorem occCount_le_of_relFOEquiv {L : Language.{u, v}}
    [Finite (Σ l, L.Relations l)] {d k t : ℕ}
    {M : FinStruct.{u, v, w} L} (hM : HasDegreeLe d M)
    {N : FinStruct.{u, v, w'} L} (hN : HasDegreeLe d N)
    (hMN : RelFOEquiv (fHat L d k t) M N) (τ : NeighType L d k) {j : ℕ} (hj : j ≤ t + 1)
    (hoccM : j ≤ occCount k M hM τ) :
    j ≤ occCount k N hN τ := by
  classical
  let S : Set M.carrier := {a : M.carrier | neighTypeOf k M hM a = τ}
  have hfinS : S.Finite := Set.toFinite S
  rw [occCount_eq] at hoccM
  have hcardS : j ≤ hfinS.toFinset.card := by
    rwa [Set.ncard_eq_toFinset_card S hfinS] at hoccM
  obtain ⟨P, hPsub, hPcard⟩ := Finset.exists_subset_card_eq hcardS
  let eP : Fin j ≃ P := (Fintype.equivFinOfCardEq (by simp [hPcard])).symm
  let u : Fin j → M.carrier := fun i => (eP i).1
  have hu_inj : Function.Injective u := fun i₁ i₂ heq => eP.injective (Subtype.ext heq)
  have hu_tp : ∀ i, neighTypeOf k M hM (u i) = τ := fun i =>
    hfinS.mem_toFinset.1 (hPsub (eP i).2)
  let _ := relStruct L M.carrier
  let _ := relStruct L N.carrier
  have hmono : DuplicatorWins (relLang L) (((d + 1) ^ k + k * maxRelArity L) + j)
      (default : Fin 0 → M.carrier) (default : Fin 0 → N.carrier) :=
    (relFOEquiv_iff.1 hMN).mono (by simp only [fHat]; omega)
  obtain ⟨v, hv⟩ := duplicatorWins_forth_tuple u hmono
  have hv_inj : Function.Injective v := by
    intro i₁ i₂ heq
    have h1 : Fin.append (default : Fin 0 → N.carrier) v (Fin.natAdd 0 i₁) =
        Fin.append (default : Fin 0 → N.carrier) v (Fin.natAdd 0 i₂) := by
      rw [Fin.append_right, Fin.append_right]
      exact heq
    have h2 := (hv.partialIso.eq_iff (Fin.natAdd 0 i₁) (Fin.natAdd 0 i₂)).2 h1
    rw [Fin.append_right, Fin.append_right] at h2
    exact hu_inj h2
  have hv_tp : ∀ i, neighTypeOf k N hN (v i) = τ := by
    intro i
    rw [← hu_tp i, eq_comm, neighTypeOf_eq_iff]
    have hsingle : DuplicatorWins (relLang L) ((d + 1) ^ k + k * maxRelArity L)
        (fun _ : Fin 1 => u i) (fun _ : Fin 1 => v i) := by
      have hcomp := duplicatorWins_comp (fun _ : Fin 1 => Fin.natAdd 0 i) hv
      have ha : Fin.append (default : Fin 0 → M.carrier) u ∘ (fun _ : Fin 1 => Fin.natAdd 0 i) =
          fun _ : Fin 1 => u i := by
        funext _; exact Fin.append_right (default : Fin 0 → M.carrier) u i
      have hb : Fin.append (default : Fin 0 → N.carrier) v ∘ (fun _ : Fin 1 => Fin.natAdd 0 i) =
          fun _ : Fin 1 => v i := by
        funext _; exact Fin.append_right (default : Fin 0 → N.carrier) v i
      rwa [ha, hb] at hcomp
    exact nbhdIso_of_duplicatorWins hM hsingle
  have hsub : Set.range v ⊆ {b : N.carrier | neighTypeOf k N hN b = τ} := by
    rintro _ ⟨i, rfl⟩
    exact hv_tp i
  rw [occCount_eq]
  calc j = Nat.card (Fin j) := by simp
    _ = (Set.range v).ncard := by
        rw [Set.ncard_range_of_injective hv_inj, Nat.card_fin]
    _ ≤ {b : N.carrier | neighTypeOf k N hN b = τ}.ncard := Set.ncard_le_ncard hsub

/-- **Proposition `prop:FO_neigh` (relationalized EF form)**: `RelFOEquiv (fHat L d k t) A B`
implies `NbhdCountEqUpTo k t hA hB`. -/
theorem nbhdCountEqUpTo_of_relFOEquiv {L : Language.{u, v}}
    [Finite (Σ l, L.Relations l)] {d k t : ℕ}
    {A : FinStruct.{u, v, w} L} (hA : HasDegreeLe d A)
    {B : FinStruct.{u, v, w'} L} (hB : HasDegreeLe d B)
    (h : RelFOEquiv (fHat L d k t) A B) :
    NbhdCountEqUpTo k t hA hB := by
  rw [nbhdCountEqUpTo_iff]
  intro τ
  by_cases hA_le : occCount k A hA τ ≤ t
  · left
    have h1 : occCount k A hA τ ≤ occCount k B hB τ :=
      occCount_le_of_relFOEquiv hA hB h τ (by omega) le_rfl
    have h2 : ¬ (occCount k A hA τ + 1 ≤ occCount k B hB τ) := by
      intro hgt
      have := occCount_le_of_relFOEquiv hB hA h.symm τ (by omega) hgt
      omega
    omega
  · right
    have h1 : t + 1 ≤ occCount k A hA τ := by omega
    have h2 : t + 1 ≤ occCount k B hB τ := occCount_le_of_relFOEquiv hA hB h τ le_rfl h1
    omega

/-- **Proposition `prop:FO_neigh` (`main.tex:584-588`)**: For all `k, t ∈ ℕ`, there exists
`fHat(k, t) ∈ ℕ` (depending also on `L` and `d`) such that for all degree-`≤ d` structures `A, B`,
`A ≡^{FO}_{fHat(k, t)} B → ⟦A⟧_k =^t ⟦B⟧_k`. -/
theorem nbhdCountEqUpTo_of_foEquiv {L : Language.{u, v}} [Finite L.Constants]
    [Finite (Σ l, L.Relations l)] (d k t : ℕ) :
    ∃ fhat : ℕ, ∀ {A : FinStruct.{u, v, w} L} (hA : HasDegreeLe d A)
      {B : FinStruct.{u, v, w'} L} (hB : HasDegreeLe d B),
      FOEquiv fhat A B → NbhdCountEqUpTo k t hA hB := by
  refine ⟨fHat L d k t, ?_⟩
  intro A hA B hB h
  exact nbhdCountEqUpTo_of_relFOEquiv hA hB (relFOEquiv_of_foEquiv h)

/-! ### Lemma `lem:scatter` and Lemma `lem:threshold` (`sec:freqneigh`) -/

/-- Explicit threshold function `g(m, δ, s)` for Lemma `lem:scatter` (`main.tex:606-609`),
strictly positive and monotone in `s`. -/
def scatterBound (d N m δ s : ℕ) : ℕ :=
  (s + (N + 1) * m) * (d + 1) ^ δ + 1

theorem scatterBound_mono_s {d N m δ s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    scatterBound d N m δ s₁ ≤ scatterBound d N m δ s₂ := by
  simp only [scatterBound]
  gcongr

theorem lt_scatterBound_of_le_m {d N m δ s : ℕ} :
    m < scatterBound d N m δ s := by
  simp only [scatterBound]
  have h1 : 1 ≤ (d + 1) ^ δ := Nat.one_le_pow δ (d + 1) (Nat.succ_pos d)
  have h2 : m ≤ (s + (N + 1) * m) * (d + 1) ^ δ := by
    calc m = 1 * m := (Nat.one_mul m).symm
      _ ≤ (N + 1) * m := Nat.mul_le_mul_right m (Nat.succ_pos N)
      _ ≤ s + (N + 1) * m := Nat.le_add_left _ _
      _ = (s + (N + 1) * m) * 1 := (Nat.mul_one _).symm
      _ ≤ (s + (N + 1) * m) * (d + 1) ^ δ := Nat.mul_le_mul_left _ h1
  omega

/-- Auxiliary greedy selection of `r` scattered elements, one from each set `D i`. -/
private theorem exists_scattered_aux {L : Language.{u, v}} {d δ s : ℕ}
    {A : FinStruct.{u, v, w} L} (hA : HasDegreeLe d A)
    {B : Set A.carrier} (hB : B.ncard ≤ s) :
    ∀ {r : ℕ} (D : Fin r → Set A.carrier),
      (∀ i, (s + r) * (d + 1) ^ δ + 1 ≤ (D i).ncard) →
      ∃ c : Fin r → A.carrier,
        (∀ i, c i ∈ D i) ∧
        (∀ i, ∀ b ∈ B, (δ : ℕ∞) < (gaifmanGraph L A.carrier).edist (c i) b) ∧
        (∀ i j, i ≠ j → (δ : ℕ∞) < (gaifmanGraph L A.carrier).edist (c i) (c j))
  | 0, _, _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | r + 1, D, hD => by
    classical
    obtain ⟨c', hc'D, hc'B, hc'dist⟩ := exists_scattered_aux hA hB (Fin.init D) fun i =>
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega : s + r ≤ s + (r + 1))) 1).trans
        (hD i.castSucc)
    let U : Set A.carrier := B ∪ Set.range c'
    have hUcard : U.ncard ≤ s + r := by
      calc U.ncard ≤ B.ncard + (Set.range c').ncard := Set.ncard_union_le _ _
        _ ≤ s + r := by
          have hr : (Set.range c').ncard ≤ r := by
            rw [← Set.image_univ]
            exact (Set.ncard_image_le (Set.toFinite Set.univ)).trans (by simp)
          exact Nat.add_le_add hB hr
    let Forbid : Set A.carrier := ⋃ u ∈ U, ball L (fun _ : Fin 1 => u) δ
    have hfinU : U.Finite := Set.toFinite U
    let Uf : Finset A.carrier := hfinU.toFinset
    have hmemUf : ∀ x, x ∈ Uf ↔ x ∈ U := fun x => hfinU.mem_toFinset
    have hF_eq : Forbid = ⋃ u ∈ Uf, ball L (fun _ : Fin 1 => u) δ := by
      ext x; simp [Forbid, hmemUf]
    have hF_le : Forbid.ncard ≤ Uf.card * (d + 1) ^ δ := by
      rw [hF_eq]
      induction Uf using Finset.induction_on with
      | empty => simp
      | @insert u t hut ih =>
        rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem hut, Nat.add_mul, Nat.one_mul]
        have h1 := Set.ncard_union_le (ball L (fun _ : Fin 1 => u) δ)
          (⋃ v ∈ t, ball L (fun _ : Fin 1 => v) δ)
        have h2 := ball_ncard_le hA u δ
        omega
    have hUf_card : Uf.card = U.ncard := by
      rw [← Set.ncard_coe_finset Uf]
      congr 1; ext x; exact hmemUf x
    rw [hUf_card] at hF_le
    have hF_lt : Forbid.ncard < (D (Fin.last r)).ncard := by
      have hcardLast := hD (Fin.last r)
      have hmul : U.ncard * (d + 1) ^ δ ≤ (s + r) * (d + 1) ^ δ :=
        Nat.mul_le_mul_right _ hUcard
      have hstep : (s + r) * (d + 1) ^ δ ≤ (s + (r + 1)) * (d + 1) ^ δ :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have hex : ∃ x ∈ D (Fin.last r), x ∉ Forbid := by
      by_contra hnone
      push Not at hnone
      have hsub : D (Fin.last r) ⊆ Forbid := fun x hx => hnone x hx
      have hle := Set.ncard_le_ncard hsub
      omega
    obtain ⟨x, hxD, hxF⟩ := hex
    have hx_far : ∀ u ∈ U, (δ : ℕ∞) < (gaifmanGraph L A.carrier).edist x u := by
      intro u hu
      by_contra hle
      rw [not_lt, SimpleGraph.edist_comm] at hle
      exact hxF (Set.mem_biUnion hu (mem_ball_const.2 hle))
    refine ⟨Fin.snoc c' x, ?_, ?_, ?_⟩
    · intro i
      cases i using Fin.lastCases with
      | last => simpa using hxD
      | cast j => rw [Fin.snoc_castSucc]; exact hc'D j
    · intro i b hb
      cases i using Fin.lastCases with
      | last => simpa using hx_far b (.inl hb)
      | cast j => simpa using hc'B j b hb
    · intro i j hij
      cases i using Fin.lastCases with
      | last =>
        cases j using Fin.lastCases with
        | last => exact absurd rfl hij
        | cast j' => simpa using hx_far (c' j') (.inr ⟨j', rfl⟩)
      | cast i' =>
        cases j using Fin.lastCases with
        | last =>
          simpa [SimpleGraph.edist_comm] using hx_far (c' i') (.inr ⟨i', rfl⟩)
        | cast j' =>
          have hne : i' ≠ j' := fun h => hij (by rw [h])
          simpa using hc'dist i' j' hne

/-- **Lemma `lem:scatter` (`main.tex:606-609`)**: Given `m, δ, s ∈ ℕ`, for every structure `A` of
degree at most `d`, every subset `B ⊆ A` of size at most `s`, and every family `C₁, …, Cₙ ⊆ A`
(with `n ≤ N`) of subsets of size at least `scatterBound d N m δ s`, there exist elements
`c j i ∈ C j` (`j : Fin n`, `i : Fin m`) at distance `> δ` from `B` and pairwise at distance
`> δ`. -/
theorem exists_scattered {L : Language.{u, v}} {d N m δ s : ℕ}
    {A : FinStruct.{u, v, w} L} (hA : HasDegreeLe d A)
    {B : Set A.carrier} (hB : B.ncard ≤ s)
    {n : ℕ} (hn : n ≤ N) (C : Fin n → Set A.carrier)
    (hC : ∀ j, scatterBound d N m δ s ≤ (C j).ncard) :
    ∃ c : Fin n → Fin m → A.carrier,
      (∀ j i, c j i ∈ C j) ∧
      (∀ j i, ∀ b ∈ B, (δ : ℕ∞) < (gaifmanGraph L A.carrier).edist (c j i) b) ∧
      (∀ j₁ i₁ j₂ i₂, (j₁, i₁) ≠ (j₂, i₂) →
        (δ : ℕ∞) < (gaifmanGraph L A.carrier).edist (c j₁ i₁) (c j₂ i₂)) := by
  let e : Fin (n * m) ≃ Fin n × Fin m := finProdFinEquiv.symm
  let D : Fin (n * m) → Set A.carrier := fun idx => C (e idx).1
  have hD : ∀ idx, (s + n * m) * (d + 1) ^ δ + 1 ≤ (D idx).ncard := by
    intro idx
    have hnm : n * m ≤ (N + 1) * m := Nat.mul_le_mul_right m (Nat.le_succ_of_le hn)
    have hle : (s + n * m) * (d + 1) ^ δ + 1 ≤ scatterBound d N m δ s := by
      simp only [scatterBound]
      gcongr
    exact hle.trans (hC (e idx).1)
  obtain ⟨c', hc'D, hc'B, hc'dist⟩ := exists_scattered_aux hA hB D hD
  refine ⟨fun j i => c' (e.symm (j, i)), ?_, ?_, ?_⟩
  · intro j i
    simpa [D] using hc'D (e.symm (j, i))
  · intro j i b hb
    exact hc'B (e.symm (j, i)) b hb
  · intro j₁ i₁ j₂ i₂ hne
    exact hc'dist (e.symm (j₁, i₁)) (e.symm (j₂, i₂)) (fun h => hne (e.symm.injective h))

/-- The set `Freq[A]_k^{\ge t}` of `k`-neighborhood types with at least `t` occurrences in `A`. -/
def freqTypesGe {L : Language.{u, v}} {d : ℕ} (k : ℕ) (A : FinStruct.{u, v, w} L)
    (hA : HasDegreeLe d A) (t : ℕ) : Set (NeighType L d k) :=
  {τ | t ≤ occCount k A hA τ}

theorem mem_freqTypesGe_iff {L : Language.{u, v}} {d : ℕ} {k : ℕ} {A : FinStruct.{u, v, w} L}
    {hA : HasDegreeLe d A} {t : ℕ} {τ : NeighType L d k} :
    τ ∈ freqTypesGe k A hA t ↔ t ≤ occCount k A hA τ := by rfl

/-- Total number of occurrences of rare `k`-neighborhood types (those outside `Freq[A]_k^{\ge t}`).
-/
noncomputable def rareOccSum {L : Language.{u, v}} [Finite L.Constants]
    [Finite (Σ l, L.Relations l)] {d : ℕ} (k : ℕ) (A : FinStruct.{u, v, w} L)
    (hA : HasDegreeLe d A) (t : ℕ) : ℕ :=
  let _ : Fintype (NeighType L d k) := Fintype.ofFinite _
  let _ := Classical.decPred (fun τ : NeighType L d k => τ ∉ freqTypesGe k A hA t)
  ∑ τ ∈ Finset.univ.filter (fun τ => τ ∉ freqTypesGe k A hA t), occCount k A hA τ

theorem rareOccSum_eq_sum {L : Language.{u, v}} [Finite L.Constants]
    [Finite (Σ l, L.Relations l)] {d : ℕ} (k : ℕ) (A : FinStruct.{u, v, w} L)
    (hA : HasDegreeLe d A) (t : ℕ) [Fintype (NeighType L d k)]
    [DecidablePred (fun τ : NeighType L d k => τ ∉ freqTypesGe k A hA t)] :
    rareOccSum k A hA t =
      ∑ τ ∈ Finset.univ.filter (fun τ => τ ∉ freqTypesGe k A hA t), occCount k A hA τ := by
  simp only [rareOccSum]
  congr 1
  ext τ
  simp

/-- Iterative threshold ladder `t_0 = g(m, δ, 0)`, `t_{i+1} = g(m, δ, N * t_i)`. -/
def freqThresholdStep (d N m δ : ℕ) : ℕ → ℕ
  | 0 => scatterBound d N m δ 0
  | i + 1 => scatterBound d N m δ (N * freqThresholdStep d N m δ i)

theorem freqThresholdStep_mono (d N m δ : ℕ) : Monotone (freqThresholdStep d N m δ) := by
  refine monotone_nat_of_le_succ fun i => ?_
  induction i with
  | zero => exact scatterBound_mono_s (Nat.zero_le _)
  | succ i ih => exact scatterBound_mono_s (Nat.mul_le_mul_left N ih)

/-- Uniform upper bound `T` in Lemma `lem:threshold` (`main.tex:634-637`). -/
noncomputable def freqThresholdBound (L : Language.{u, v}) (d k m δ : ℕ) : ℕ :=
  freqThresholdStep d (Nat.card (NeighType L d k)) m δ (Nat.card (NeighType L d k) + 1)

/-- Whether `t` is a valid frequency threshold for `A` (at parameters `k, m, δ`). -/
def IsValidFreqThreshold {L : Language.{u, v}} [Finite L.Constants]
    [Finite (Σ l, L.Relations l)] {d : ℕ} (k m δ : ℕ)
    {A : FinStruct.{u, v, w} L} (hA : HasDegreeLe d A) (t : ℕ) : Prop :=
  t ≤ freqThresholdBound L d k m δ ∧
    scatterBound d (Nat.card (NeighType L d k)) m δ (rareOccSum k A hA t) ≤ t

theorem isValidFreqThreshold_iff {L : Language.{u, v}} [Finite L.Constants]
    [Finite (Σ l, L.Relations l)] {d : ℕ} {k m δ : ℕ}
    {A : FinStruct.{u, v, w} L} {hA : HasDegreeLe d A} {t : ℕ} :
    IsValidFreqThreshold k m δ hA t ↔
      t ≤ freqThresholdBound L d k m δ ∧
        scatterBound d (Nat.card (NeighType L d k)) m δ (rareOccSum k A hA t) ≤ t := by rfl

/-- Uniform explicit threshold existence directly referencing `freqThresholdBound`. -/
theorem exists_validFreqThreshold {L : Language.{u, v}} [Finite L.Constants]
    [Finite (Σ l, L.Relations l)] {d : ℕ} (k m δ : ℕ)
    {A : FinStruct.{u, v, w} L} (hA : HasDegreeLe d A) :
    ∃ t : ℕ, IsValidFreqThreshold k m δ hA t := by
  classical
  let N := Nat.card (NeighType L d k)
  let _ : Fintype (NeighType L d k) := Fintype.ofFinite _
  let R : ℕ → Finset (NeighType L d k) := fun i =>
    Finset.univ.filter (fun τ => τ ∉ freqTypesGe k A hA (freqThresholdStep d N m δ i))
  have hRmono : ∀ i, R i ⊆ R (i + 1) := by
    intro i τ hτ
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, mem_freqTypesGe_iff, not_le] at hτ ⊢
    exact lt_of_lt_of_le hτ (freqThresholdStep_mono d N m δ (Nat.le_succ i))
  have hcard_le : ∀ i, (R i).card ≤ N := fun i => by
    have h1 := Finset.card_le_univ (R i)
    rwa [← Nat.card_eq_fintype_card] at h1
  have hex_eq : ∃ i ≤ N, (R i).card = (R (i + 1)).card := by
    by_contra hnone
    push Not at hnone
    have hstrict : ∀ i ≤ N + 1, i ≤ (R i).card := by
      intro i
      induction i with
      | zero => intro _; exact Nat.zero_le _
      | succ i ih =>
        intro hi
        have hlt : (R i).card < (R (i + 1)).card :=
          lt_of_le_of_ne (Finset.card_le_card (hRmono i)) (hnone i (by omega))
        have := ih (by omega)
        omega
    have := hstrict (N + 1) le_rfl
    have := hcard_le (N + 1)
    omega
  obtain ⟨i, hiN, hcard_eq⟩ := hex_eq
  have hReq : R i = R (i + 1) := Finset.eq_of_subset_of_card_le (hRmono i) (le_of_eq hcard_eq.symm)
  refine ⟨freqThresholdStep d N m δ (i + 1),
    freqThresholdStep_mono d N m δ (by omega), ?_⟩
  have hsum_le : rareOccSum k A hA (freqThresholdStep d N m δ (i + 1)) ≤
      N * freqThresholdStep d N m δ i := by
    have hsum_eq : rareOccSum k A hA (freqThresholdStep d N m δ (i + 1)) =
        ∑ τ ∈ R (i + 1), occCount k A hA τ :=
      rareOccSum_eq_sum k A hA (freqThresholdStep d N m δ (i + 1))
    rw [hsum_eq, ← hReq]
    calc ∑ τ ∈ R i, occCount k A hA τ
        ≤ ∑ _τ ∈ R i, freqThresholdStep d N m δ i := by
          refine Finset.sum_le_sum fun τ hτ => ?_
          simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, mem_freqTypesGe_iff,
            not_le] at hτ
          exact le_of_lt hτ
      _ = (R i).card * freqThresholdStep d N m δ i := by simp
      _ ≤ N * freqThresholdStep d N m δ i := Nat.mul_le_mul_right _ (hcard_le i)
  exact scatterBound_mono_s hsum_le

/-- **Lemma `lem:threshold` (`main.tex:634-637`)**: For all `k, m, δ ∈ ℕ`, there exists `T ∈ ℕ`
(depending only on `L, d, k, m, δ`) such that for every degree-`≤ d` structure `A`, there is a
threshold `t ≤ T` satisfying `t ≥ g(m, δ, ∑_{τ ∉ Freq[A]_k^{\ge t}} |A|_τ)`. -/
theorem exists_freq_threshold {L : Language.{u, v}} [Finite L.Constants]
    [Finite (Σ l, L.Relations l)] (d k m δ : ℕ) :
    ∃ T : ℕ, ∀ {A : FinStruct.{u, v, w} L} (hA : HasDegreeLe d A),
      ∃ t ≤ T,
        scatterBound d (Nat.card (NeighType L d k)) m δ (rareOccSum k A hA t) ≤ t :=
  ⟨freqThresholdBound L d k m δ, fun hA => by
    obtain ⟨t, ht₁, ht₂⟩ := exists_validFreqThreshold k m δ hA
    exact ⟨t, ht₁, ht₂⟩⟩

/-- The smallest valid frequency threshold `t(A)` given by Lemma `lem:threshold`. -/
noncomputable def minFreqThreshold {L : Language.{u, v}} [Finite L.Constants]
    [Finite (Σ l, L.Relations l)] {d : ℕ} (k m δ : ℕ)
    {A : FinStruct.{u, v, w} L} (hA : HasDegreeLe d A) : ℕ :=
  let _ := Classical.decPred (IsValidFreqThreshold k m δ hA)
  Nat.find (exists_validFreqThreshold k m δ hA)

theorem minFreqThreshold_spec {L : Language.{u, v}} [Finite L.Constants]
    [Finite (Σ l, L.Relations l)] {d : ℕ} (k m δ : ℕ)
    {A : FinStruct.{u, v, w} L} (hA : HasDegreeLe d A) :
    IsValidFreqThreshold k m δ hA (minFreqThreshold k m δ hA) := by
  classical
  exact Nat.find_spec (exists_validFreqThreshold k m δ hA)

/-- The set `Freq[A]` of frequent `k`-neighborhood types in `A` (at the smallest valid threshold
`minFreqThreshold k m δ hA`). -/
noncomputable def freqTypes {L : Language.{u, v}} [Finite L.Constants]
    [Finite (Σ l, L.Relations l)] {d : ℕ} (k m δ : ℕ)
    {A : FinStruct.{u, v, w} L} (hA : HasDegreeLe d A) :
    Set (NeighType L d k) :=
  freqTypesGe k A hA (minFreqThreshold k m δ hA)

theorem mem_freqTypes_iff {L : Language.{u, v}} [Finite L.Constants]
    [Finite (Σ l, L.Relations l)] {d : ℕ} {k m δ : ℕ}
    {A : FinStruct.{u, v, w} L} {hA : HasDegreeLe d A} {τ : NeighType L d k} :
    τ ∈ freqTypes k m δ hA ↔ minFreqThreshold k m δ hA ≤ occCount k A hA τ := by rfl

/-- If `⟦A⟧_k =^T ⟦B⟧_k` where `T = freqThresholdBound L d k m δ`, then `A` and `B` have the
exact same smallest valid threshold and the exact same set of frequent `k`-neighborhood types
(`main.tex:660`). -/
theorem freqTypes_eq_of_nbhdCountEqUpTo {L : Language.{u, v}} [Finite L.Constants]
    [Finite (Σ l, L.Relations l)] {d : ℕ} (k m δ : ℕ)
    {A : FinStruct.{u, v, w} L} (hA : HasDegreeLe d A)
    {B : FinStruct.{u, v, w'} L} (hB : HasDegreeLe d B)
    (heq : NbhdCountEqUpTo k (freqThresholdBound L d k m δ) hA hB) :
    minFreqThreshold k m δ hA = minFreqThreshold k m δ hB ∧
    freqTypes k m δ hA = freqTypes k m δ hB := by
  classical
  rw [nbhdCountEqUpTo_iff] at heq
  have hfreq_iff : ∀ t ≤ freqThresholdBound L d k m δ,
      ∀ τ : NeighType L d k, τ ∈ freqTypesGe k A hA t ↔ τ ∈ freqTypesGe k B hB t := by
    intro t ht τ
    simp only [mem_freqTypesGe_iff]
    rcases heq τ with h | ⟨h1, h2⟩
    · rw [h]
    · exact ⟨fun _ => by omega, fun _ => by omega⟩
  have hsum_eq : ∀ t ≤ freqThresholdBound L d k m δ,
      rareOccSum k A hA t = rareOccSum k B hB t := by
    intro t ht
    let _ : Fintype (NeighType L d k) := Fintype.ofFinite _
    rw [rareOccSum_eq_sum k A hA t, rareOccSum_eq_sum k B hB t]
    have hfilt : Finset.univ.filter (fun τ => τ ∉ freqTypesGe k A hA t) =
        Finset.univ.filter (fun τ => τ ∉ freqTypesGe k B hB t) := by
      ext τ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfreq_iff t ht τ]
    rw [hfilt]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_freqTypesGe_iff, not_le] at hτ
    rcases heq τ with h | ⟨_, h2⟩
    · exact h
    · omega
  have hvalid_iff : ∀ t, IsValidFreqThreshold k m δ hA t ↔ IsValidFreqThreshold k m δ hB t := by
    intro t
    constructor
    · rintro ⟨ht, hs⟩
      exact ⟨ht, hsum_eq t ht ▸ hs⟩
    · rintro ⟨ht, hs⟩
      exact ⟨ht, (hsum_eq t ht).symm ▸ hs⟩
  have ht_eq : minFreqThreshold k m δ hA = minFreqThreshold k m δ hB := by
    have hle1 : minFreqThreshold k m δ hA ≤ minFreqThreshold k m δ hB :=
      Nat.find_min' _ ((hvalid_iff _).2 (minFreqThreshold_spec k m δ hB))
    have hle2 : minFreqThreshold k m δ hB ≤ minFreqThreshold k m δ hA :=
      Nat.find_min' _ ((hvalid_iff _).1 (minFreqThreshold_spec k m δ hA))
    exact le_antisymm hle1 hle2
  refine ⟨ht_eq, ?_⟩
  ext τ
  simp only [freqTypes, ← ht_eq]
  exact hfreq_iff (minFreqThreshold k m δ hA) (minFreqThreshold_spec k m δ hA).1 τ

/-- Total cardinality of the set of rare occurrences equals `rareOccSum`. -/
theorem rareSet_ncard_eq_rareOccSum {L : Language.{u, v}} [Finite L.Constants]
    [Finite (Σ l, L.Relations l)] {d : ℕ} (k : ℕ) (A : FinStruct.{u, v, w} L)
    (hA : HasDegreeLe d A) (t : ℕ) :
    {a : A.carrier | neighTypeOf k A hA a ∉ freqTypesGe k A hA t}.ncard =
      rareOccSum k A hA t := by
  classical
  let _ : Fintype A.carrier := Fintype.ofFinite _
  let _ : Fintype (NeighType L d k) := Fintype.ofFinite _
  let S : Finset A.carrier :=
    Finset.univ.filter (fun a => neighTypeOf k A hA a ∉ freqTypesGe k A hA t)
  let R : Finset (NeighType L d k) :=
    Finset.univ.filter (fun τ => τ ∉ freqTypesGe k A hA t)
  have h1 : {a : A.carrier | neighTypeOf k A hA a ∉ freqTypesGe k A hA t}.ncard = S.card := by
    rw [← Set.ncard_coe_finset S]
    congr 1; ext a; simp [S]
  rw [h1]
  have hpart : S.card = ∑ τ ∈ R, (S.filter (fun a => neighTypeOf k A hA a = τ)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext a
      simp only [S, R, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨neighTypeOf k A hA a, h, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
    · intro τ₁ _ τ₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro a ha₁ ha₂
      simp only [Finset.mem_filter] at ha₁ ha₂
      exact hne (ha₁.2.symm.trans ha₂.2)
  rw [hpart, rareOccSum_eq_sum k A hA t]
  refine Finset.sum_congr rfl fun τ hτ => ?_
  have hset : (S.filter (fun a => neighTypeOf k A hA a = τ) : Set A.carrier) =
      {a : A.carrier | neighTypeOf k A hA a = τ} := by
    ext a
    simp only [Finset.mem_coe, Finset.mem_filter, S, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ hτ, h⟩⟩
  rw [← Set.ncard_coe_finset, hset, occCount_eq]

/-- Any element whose `k`-ball contains the interpretation of a constant symbol has at most
`(d + 1) ^ k` occurrences of its `k`-neighborhood type, and hence is rare whenever
`m ≥ (d + 1) ^ k`. -/
theorem not_mem_freqTypes_of_const_in_ball {L : Language.{u, v}} [Finite L.Constants]
    [Finite (Σ l, L.Relations l)] {d k m δ : ℕ} (hm : (d + 1) ^ k ≤ m)
    {A : FinStruct.{u, v, w} L} (hA : HasDegreeLe d A) (c : L.Constants)
    {a : A.carrier} (ha : Structure.funMap c Fin.elim0 ∈ ball L (fun _ : Fin 1 => a) k) :
    neighTypeOf k A hA a ∉ freqTypes k m δ hA := by
  let _ := relStruct L A.carrier
  have hsub : {x : A.carrier | neighTypeOf k A hA x = neighTypeOf k A hA a} ⊆
      ball L (fun _ : Fin 1 => Structure.funMap c Fin.elim0) k := by
    intro x hx
    obtain ⟨g, H⟩ := nbhdIso_iff.1 ((neighTypeOf_eq_iff k hA hA a x).1 hx.symm)
    have hcball : Structure.funMap c Fin.elim0 ∈
        @ball (relLang L) A.carrier (relStruct L A.carrier) 1 (fun _ => a) k := by
      rwa [ball_relStruct]
    have hgc : g (Structure.funMap c Fin.elim0) = Structure.funMap c Fin.elim0 := by
      have hrel := H.relMap_iff (RelLangRel.const c) (fun _ : Fin 1 => Structure.funMap c Fin.elim0)
        (fun _ => hcball)
      exact (relStruct_relMap_const c _).1 (hrel.2 ((relStruct_relMap_const c _).2 rfl))
    have hmem := H.bijOn.mapsTo hcball
    rw [hgc, ball_relStruct, mem_ball_const, SimpleGraph.edist_comm] at hmem
    exact mem_ball_const.2 hmem
  have hocc : occCount k A hA (neighTypeOf k A hA a) ≤ (d + 1) ^ k :=
    (occCount_eq k A hA _).symm ▸
      (Set.ncard_le_ncard hsub).trans (ball_ncard_le hA (Structure.funMap c Fin.elim0) k)
  have hlt : m < minFreqThreshold k m δ hA :=
    lt_of_lt_of_le lt_scatterBound_of_le_m (minFreqThreshold_spec k m δ hA).2
  intro hmem
  rw [mem_freqTypes_iff] at hmem
  omega

/-- If `Nat.card A.carrier ≤ Bnd` and `RelFOEquiv (Bnd + 1) A B` over a relation-and-constant
signature `L`, then `A` and `B` are isomorphic `L`-structures (`main.tex:667`). -/
theorem equiv_of_card_le_of_relFOEquiv {L : Language.{u, v}} (hL : IsRelConstLanguage L)
    {Bnd : ℕ} {A : FinStruct.{u, v, w} L} {B : FinStruct.{u, v, w'} L}
    (hcard : Nat.card A.carrier ≤ Bnd) (h : RelFOEquiv (Bnd + 1) A B) :
    Nonempty (A.carrier ≃[L] B.carrier) := by
  classical
  let _ := relStruct L A.carrier
  let _ := relStruct L B.carrier
  let _ : Fintype A.carrier := Fintype.ofFinite _
  let m := Nat.card A.carrier
  let eA : Fin m ≃ A.carrier :=
    (Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card (α := A.carrier)).symm).symm
  have hmono : DuplicatorWins (relLang L) (1 + m)
      (default : Fin 0 → A.carrier) (default : Fin 0 → B.carrier) :=
    (relFOEquiv_iff.1 h).mono (by omega)
  obtain ⟨v, hv⟩ := duplicatorWins_forth_tuple eA hmono
  have hv_inj : Function.Injective v := by
    intro i j hij
    have h1 : Fin.append (default : Fin 0 → B.carrier) v (Fin.natAdd 0 i) =
        Fin.append (default : Fin 0 → B.carrier) v (Fin.natAdd 0 j) := by
      rw [Fin.append_right, Fin.append_right]; exact hij
    have h2 := (hv.partialIso.eq_iff (Fin.natAdd 0 i) (Fin.natAdd 0 j)).2 h1
    rw [Fin.append_right, Fin.append_right] at h2
    exact eA.injective h2
  have hv_surj : Function.Surjective v := by
    intro y
    obtain ⟨x, hx⟩ := hv.back y
    let i := eA.symm x
    let snocA : Fin (0 + m + 1) → A.carrier :=
      Fin.snoc (Fin.append (default : Fin 0 → A.carrier) eA) x
    have h1 : snocA (Fin.natAdd 0 i).castSucc = snocA (Fin.last (0 + m)) := by
      dsimp only [snocA]
      rw [Fin.snoc_castSucc, Fin.snoc_last, Fin.append_right]
      exact eA.apply_symm_apply x
    have h2 := (hx.partialIso.eq_iff (Fin.natAdd 0 i).castSucc (Fin.last (0 + m))).1 h1
    rw [Fin.snoc_castSucc, Fin.snoc_last, Fin.append_right] at h2
    exact ⟨i, h2⟩
  let e : A.carrier ≃ B.carrier := eA.symm.trans (Equiv.ofBijective v ⟨hv_inj, hv_surj⟩)
  refine ⟨{ toEquiv := e, map_fun' := ?_, map_rel' := ?_ }⟩
  · intro n f x
    cases n with
    | zero =>
      let i := eA.symm (Structure.funMap f Fin.elim0)
      have hrel := hv.partialIso.relMap_iff (RelLangRel.const f) (fun _ : Fin 1 => Fin.natAdd 0 i)
      have hA_c : Structure.RelMap (L := relLang L) (RelLangRel.const f)
          (Fin.append (default : Fin 0 → A.carrier) eA ∘ fun _ => Fin.natAdd 0 i) := by
        refine (relStruct_relMap_const f _).2 ?_
        change Fin.append (default : Fin 0 → A.carrier) eA (Fin.natAdd 0 i) = _
        rw [Fin.append_right]
        exact eA.apply_symm_apply _
      have hB_c : v i = Structure.funMap f Fin.elim0 := by
        have h' := (relStruct_relMap_const f _).1 (hrel.1 hA_c)
        change Fin.append (default : Fin 0 → B.carrier) v (Fin.natAdd 0 i) = _ at h'
        rwa [Fin.append_right] at h'
      have hx0 : x = Fin.elim0 := funext fun j => j.elim0
      have hex0 : e.toFun ∘ Fin.elim0 = Fin.elim0 := funext fun j => j.elim0
      rw [hx0, hex0]
      exact hB_c
    | succ n => exact ((isRelConstLanguage_iff L).1 hL n).elim f
  · intro l R x
    let idx : Fin l → Fin (0 + m) := fun j => Fin.natAdd 0 (eA.symm (x j))
    have hA_eq : Fin.append (default : Fin 0 → A.carrier) eA ∘ idx = x := by
      funext j
      change Fin.append (default : Fin 0 → A.carrier) eA (Fin.natAdd 0 (eA.symm (x j))) = x j
      rw [Fin.append_right]
      exact eA.apply_symm_apply (x j)
    have hB_eq : Fin.append (default : Fin 0 → B.carrier) v ∘ idx = e ∘ x := by
      funext j
      change Fin.append (default : Fin 0 → B.carrier) v (Fin.natAdd 0 (eA.symm (x j))) =
        v (eA.symm (x j))
      rw [Fin.append_right]
    have hrel := hv.partialIso.relMap_iff (RelLangRel.orig R) idx
    rw [hA_eq, hB_eq] at hrel
    exact ((relStruct_relMap_orig R (e ∘ x)).symm.trans (hrel.symm.trans
      (relStruct_relMap_orig R x)))

/-- When no `k`-neighborhood type is frequent in `A`, `Nat.card A.carrier ≤ T * N` and hence
`RelFOEquiv (T * N + 1) A B` guarantees `A ≃[L] B` (`main.tex:667`). -/
theorem equiv_of_freq_empty {L : Language.{u, v}} (hL : IsRelConstLanguage L)
    [Finite L.Constants] [Finite (Σ l, L.Relations l)] {d k m δ : ℕ}
    {A : FinStruct.{u, v, w} L} (hA : HasDegreeLe d A)
    {B : FinStruct.{u, v, w'} L}
    (hempty : freqTypes k m δ hA = ∅)
    (h : RelFOEquiv (freqThresholdBound L d k m δ * Nat.card (NeighType L d k) + 1) A B) :
    Nonempty (A.carrier ≃[L] B.carrier) := by
  classical
  have hcard : Nat.card A.carrier ≤
      freqThresholdBound L d k m δ * Nat.card (NeighType L d k) := by
    have hall : (Set.univ : Set A.carrier) =
        {a : A.carrier | neighTypeOf k A hA a ∉ freqTypes k m δ hA} := by
      ext a; simp [hempty]
    have hncard : Nat.card A.carrier = rareOccSum k A hA (minFreqThreshold k m δ hA) := by
      rw [← Set.ncard_univ, hall]
      exact rareSet_ncard_eq_rareOccSum k A hA (minFreqThreshold k m δ hA)
    let _ : Fintype (NeighType L d k) := Fintype.ofFinite _
    rw [hncard, rareOccSum_eq_sum k A hA (minFreqThreshold k m δ hA)]
    calc ∑ τ ∈ Finset.univ.filter (fun τ => τ ∉ freqTypesGe k A hA (minFreqThreshold k m δ hA)),
            occCount k A hA τ
        ≤ ∑ _τ ∈ Finset.univ.filter (fun τ => τ ∉ freqTypesGe k A hA (minFreqThreshold k m δ hA)),
            freqThresholdBound L d k m δ := by
          refine Finset.sum_le_sum fun τ hτ => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_freqTypesGe_iff,
            not_le] at hτ
          exact le_trans (le_of_lt hτ) (minFreqThreshold_spec k m δ hA).1
      _ ≤ Finset.univ.card * freqThresholdBound L d k m δ := by
          rw [Finset.sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right _ (Finset.card_le_univ _)
      _ = freqThresholdBound L d k m δ * Nat.card (NeighType L d k) := by
          rw [Nat.mul_comm, Finset.card_univ, Nat.card_eq_fintype_card]
  exact equiv_of_card_le_of_relFOEquiv hL hcard h

end Papers.arxiv_2207_04986
