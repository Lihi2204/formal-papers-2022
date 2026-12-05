module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvaro Carbonero, Dylan Obata, "The
   Integer-Magic Spectra of Trees", arXiv:2202.09477, https://arxiv.org/abs/2202.09477. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_09477.Spectrum

import PaperLib.Combinatorics.SimpleGraph.BoxProductMetric
import PaperLib.Combinatorics.VertexSpan.Metric

/-!
# Headline-Domain Spectrum Witnesses for Trees of Diameter Zero, Six, and Seven

This module provides concrete non-vacuity and headline-domain witnesses for Theorem
 and the Abstract of Carbonero and Obata, *The Integer-Magic Spectra of Trees*
(`arXiv:2202.09477`), verified in Lean with standard axioms across all three branches of the main
classification and trees of diameter zero, six, and seven:

1. **Structural parent-tree helpers**: constructs `parentTree` on `Fin (n + 1)` from a monotone
   parent pointer `parent i < i` (`i ≠ 0`), proves `isTree_parentTree` without walk enumeration,
   and develops structural distance, signed-depth, diameter, layer-count, and bottom-up
   forced-weight evaluation lemmas.
2. **Concrete spectrum witnesses**:
   - `pathGraph_one_spectrum_witness`: $P_1$ ($\mathrm{diam} = 0$, $\sigma = -1$, $C = \emptyset$,
     $D = \{1\}$, $\mathrm{IM}(P_1) = \{h \in \mathbb{N} \mid 0 < h\}$).
   - `pathGraph_seven_spectrum_witness`: $P_7$ ($\mathrm{diam} = 6$, Case 1 with vanishing forced
     edge weight $f(1,2) = 0$, $\mathrm{IM}(P_7) = \emptyset$).
   - `diam_six_no_zero_empty_witness`: an $11$-vertex tree of diameter $6$ (Case 1 with
     nonvanishing forced edge weights, $C = \{-1, 1\}$, $\sigma = 1 \in C$,
     $\mathrm{IM}(T) = \emptyset$).
   - `diam_six_binary_spectrum_witness`: the $15$-vertex complete binary tree of height $3$ and
     diameter $6$ (Case 3, $C = \{-3, -1, 1, 3\}$, $\sigma = 5 \notin C$, $D = \{5\}$,
     $\mathrm{IM}(T) = 5\mathbb{N}_{>0}$).
   - `diam_seven_symmetric_spectrum_witness`: a $16$-vertex symmetric bicenter tree of diameter $7$
     (Case 2, $C = \{-3, -2, -1, 1, 2, 3\}$, $\sigma = 0 \notin C$,
     $\mathrm{IM}(T) = \{h \in \mathbb{N} \mid 4 \le h\}$).

## Main declarations

- `Papers.arxiv_2202_09477.pathGraph_one_spectrum_witness`
- `Papers.arxiv_2202_09477.pathGraph_seven_spectrum_witness`
- `Papers.arxiv_2202_09477.diam_six_no_zero_empty_witness`
- `Papers.arxiv_2202_09477.diam_six_binary_spectrum_witness`
- `Papers.arxiv_2202_09477.diam_seven_symmetric_spectrum_witness`

## Source correspondence

Corresponds to the Abstract and Section 4 (`\section{The Main Result}`, Theorem )
of `main.tex` (`arXiv:2202.09477`), exercising
`intMagicSpectrum_eq_of_isTree`, `treeSigma`, `treeForcedDivisors`, `sigmaEven`, `sigmaOdd`, and
`forcedDivisors` on trees of diameter $0$, $6$, and $7$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_09477

open SimpleGraph
open scoped Finset

/-! ### 1. Structural Parent-Tree, Distance, and Forced-Weight Helpers -/

section StructuralHelpers

private def parentTree {n : ℕ} (parent : Fin (n + 1) → Fin (n + 1))
    (hpar : ∀ i : Fin (n + 1), i ≠ 0 → parent i < i) : SimpleGraph (Fin (n + 1)) where
  Adj u v := (u ≠ 0 ∧ parent u = v) ∨ (v ≠ 0 ∧ parent v = u)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by rcases h with ⟨hu, heq⟩ | ⟨hu, heq⟩ <;> exact (hpar u hu).ne heq⟩

private lemma parentTree_adj {n : ℕ} (parent : Fin (n + 1) → Fin (n + 1))
    (hpar : ∀ i : Fin (n + 1), i ≠ 0 → parent i < i) (u v : Fin (n + 1)) :
    (parentTree parent hpar).Adj u v ↔
      (u ≠ 0 ∧ parent u = v) ∨ (v ≠ 0 ∧ parent v = u) :=
  Iff.rfl

private lemma isTree_parentTree {n : ℕ} (parent : Fin (n + 1) → Fin (n + 1))
    (hpar : ∀ i : Fin (n + 1), i ≠ 0 → parent i < i) :
    (parentTree parent hpar).IsTree := by
  let T := parentTree parent hpar
  have hreach0 : ∀ k : ℕ, ∀ i : Fin (n + 1), i.val = k → T.Reachable i 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro i hik
      by_cases hi0 : i = 0
      · subst hi0
        exact Reachable.refl 0
      · have hlt : (parent i).val < k := hik ▸ hpar i hi0
        have hadj : T.Adj i (parent i) := Or.inl ⟨hi0, rfl⟩
        exact hadj.reachable.trans (ih _ hlt (parent i) rfl)
  have hconn : T.Connected :=
    ⟨fun u v ↦ (hreach0 u.val u rfl).trans (hreach0 v.val v rfl).symm⟩
  refine ⟨hconn, fun v c hc ↦ ?_⟩
  classical
  let S : Finset (Fin (n + 1)) := c.support.toFinset
  have hSne : S.Nonempty := ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
  let m : Fin (n + 1) := S.max' hSne
  have hm_mem : m ∈ c.support := List.mem_toFinset.mp (Finset.max'_mem S hSne)
  have hm_max : ∀ x ∈ c.support, x ≤ m := fun x hx ↦
    Finset.le_max' S x (List.mem_toFinset.mpr hx)
  let c' := c.rotate m hm_mem
  have hc' : c'.IsCycle := hc.rotate hm_mem
  have hnil : ¬c'.Nil := hc'.not_nil
  have hlt_par : ∀ x : Fin (n + 1), T.Adj m x → x ∈ c'.support → x = parent m := by
    intro x hadj hx
    have hx_mem : x ∈ c.support := (c.mem_support_rotate_iff m hm_mem).mp hx
    have hx_le : x ≤ m := hm_max x hx_mem
    have hx_ne : x ≠ m := hadj.ne.symm
    have hx_lt : x < m := lt_of_le_of_ne hx_le hx_ne
    rcases hadj with ⟨_, rfl⟩ | ⟨hx0, hpx⟩
    · rfl
    · exfalso
      have hlt := hpar x hx0
      exact not_lt_of_ge (hpx ▸ hx_lt).le hlt
  have ha_mem : c'.snd ∈ c'.support := c'.getVert_mem_support 1
  have hb_mem : c'.penultimate ∈ c'.support := c'.getVert_mem_support (c'.length - 1)
  have ha_eq : c'.snd = parent m := hlt_par c'.snd (c'.adj_snd hnil) ha_mem
  have hb_eq : c'.penultimate = parent m :=
    hlt_par c'.penultimate (c'.adj_penultimate hnil).symm hb_mem
  exact hc'.snd_ne_penultimate (ha_eq.trans hb_eq.symm)

private lemma dist_le_of_step {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (r : V) (d : V → ℕ) (hr : d r = 0)
    (hstep : ∀ v, v ≠ r → ∃ w, G.Adj v w ∧ d w + 1 = d v) (v : V) :
    G.dist r v ≤ d v := by
  have haux : ∀ k : ℕ, ∀ x : V, d x = k → G.dist r x ≤ k := by
    intro k
    induction k with
    | zero =>
      intro x hdx
      by_cases hxr : x = r
      · subst hxr; simp
      · obtain ⟨w, _, hw⟩ := hstep x hxr
        omega
    | succ k ih =>
      intro x hdx
      by_cases hxr : x = r
      · subst hxr; simp
      · obtain ⟨w, hxw, hw⟩ := hstep x hxr
        have hw_le : G.dist r w ≤ k := ih w (by omega)
        have htri : G.dist r x ≤ G.dist r w + G.dist w x := hconn.dist_triangle
        have hwx : G.dist w x = 1 := dist_eq_one_iff_adj.mpr hxw.symm
        omega
  exact haux (d v) v rfl

private lemma walk_le_of_lip {V : Type*} {G : SimpleGraph V} (d : V → ℕ)
    (hlip : ∀ ⦃u v : V⦄, G.Adj u v → d u ≤ d v + 1) :
    ∀ {u v : V} (p : G.Walk u v), d u ≤ d v + p.length
  | _, _, .nil => by simp
  | a, _, .cons hab q => by
    rw [Walk.length_cons]
    have h1 := hlip hab
    have ih := walk_le_of_lip d hlip q
    omega

private lemma le_dist_of_lip {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (d : V → ℕ) (hlip : ∀ ⦃u v : V⦄, G.Adj u v → d u ≤ d v + 1) (u v : V) :
    d u ≤ d v + G.dist u v := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
  rw [← hp]
  exact walk_le_of_lip d hlip p

private lemma dist_eq_of_step {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (r : V) (d : V → ℕ) (hr : d r = 0)
    (hlip : ∀ ⦃u v : V⦄, G.Adj u v → d u ≤ d v + 1)
    (hstep : ∀ v, v ≠ r → ∃ w, G.Adj v w ∧ d w + 1 = d v) (v : V) :
    G.dist r v = d v := by
  refine le_antisymm (dist_le_of_step hconn r d hr hstep v) ?_
  have h1 := le_dist_of_lip hconn d hlip v r
  rw [hr, zero_add, SimpleGraph.dist_comm] at h1
  exact h1

private lemma dist_zero_parentTree {n : ℕ} (parent : Fin (n + 1) → Fin (n + 1))
    (hpar : ∀ i : Fin (n + 1), i ≠ 0 → parent i < i) (depth : Fin (n + 1) → ℕ)
    (h0 : depth 0 = 0) (hd : ∀ i : Fin (n + 1), i ≠ 0 → depth i = depth (parent i) + 1)
    (v : Fin (n + 1)) :
    (parentTree parent hpar).dist 0 v = depth v := by
  refine dist_eq_of_step (isTree_parentTree parent hpar).connected 0 depth h0 ?_ ?_ v
  · intro a b hab
    rcases hab with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
    · have := hd a ha; omega
    · have := hd b hb; omega
  · intro x hx
    exact ⟨parent x, Or.inl ⟨hx, rfl⟩, (hd x hx).symm⟩

private lemma dist_parentTree_of_spec {n : ℕ} (parent : Fin (n + 1) → Fin (n + 1))
    (hpar : ∀ i : Fin (n + 1), i ≠ 0 → parent i < i) (r : Fin (n + 1))
    (d : Fin (n + 1) → ℕ) (hr : d r = 0)
    (hlip : ∀ i : Fin (n + 1), i ≠ 0 → d i ≤ d (parent i) + 1 ∧ d (parent i) ≤ d i + 1)
    (hstep : ∀ v : Fin (n + 1), v ≠ r →
      ∃ w : Fin (n + 1), (parentTree parent hpar).Adj v w ∧ d w + 1 = d v)
    (v : Fin (n + 1)) :
    (parentTree parent hpar).dist r v = d v := by
  refine dist_eq_of_step (isTree_parentTree parent hpar).connected r d hr ?_ hstep v
  intro a b hab
  rcases hab with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
  · exact (hlip a ha).1
  · exact (hlip b hb).2

private lemma walk_natAbs_sub_le_length {V : Type*} {G : SimpleGraph V} (sdepth : V → ℤ)
    (hs : ∀ ⦃u v : V⦄, G.Adj u v → (sdepth u - sdepth v).natAbs ≤ 1) :
    ∀ {a b : V} (p : G.Walk a b), (sdepth a - sdepth b).natAbs ≤ p.length
  | _, _, .nil => by simp
  | x, z, .cons (v := y) hxy q => by
    rw [Walk.length_cons]
    have hstep : (sdepth x - sdepth y).natAbs ≤ 1 := hs hxy
    have ih := walk_natAbs_sub_le_length sdepth hs q
    have htri : (sdepth x - sdepth z).natAbs ≤
        (sdepth x - sdepth y).natAbs + (sdepth y - sdepth z).natAbs := by
      have heq : sdepth x - sdepth z = (sdepth x - sdepth y) + (sdepth y - sdepth z) := by ring
      rw [heq]
      exact Int.natAbs_add_le _ _
    omega

private lemma natAbs_sdepth_sub_le_dist_parentTree {n : ℕ}
    (parent : Fin (n + 1) → Fin (n + 1))
    (hpar : ∀ i : Fin (n + 1), i ≠ 0 → parent i < i) (sdepth : Fin (n + 1) → ℤ)
    (hs : ∀ i : Fin (n + 1), i ≠ 0 → (sdepth i - sdepth (parent i)).natAbs ≤ 1)
    (a b : Fin (n + 1)) :
    (sdepth a - sdepth b).natAbs ≤ (parentTree parent hpar).dist a b := by
  have hconn := (isTree_parentTree parent hpar).connected
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist a b
  rw [← hp]
  refine walk_natAbs_sub_le_length sdepth ?_ p
  intro x y hxy
  rcases hxy with ⟨hx, rfl⟩ | ⟨hy, rfl⟩
  · exact hs x hx
  · rw [← Int.natAbs_neg, neg_sub]
    exact hs y hy

private lemma diam_eq_of_bounds {V : Type*} {T : SimpleGraph V}
    (hconn : T.Connected) {d : ℕ} (hle : ∀ a b : V, T.dist a b ≤ d)
    {a b : V} (hge : d ≤ T.dist a b) :
    T.diam = d := by
  have hed : T.ediam = d := by
    refine le_antisymm ?_ ?_
    · refine ediam_le_of_edist_le fun x y ↦ ?_
      rw [← (hconn x y).coe_dist_eq_edist, Nat.cast_le]
      exact hle x y
    · calc (d : ℕ∞) ≤ (T.dist a b : ℕ∞) := Nat.cast_le.mpr hge
        _ = T.edist a b := (hconn a b).coe_dist_eq_edist
        _ ≤ T.ediam := edist_le_ediam
  rw [diam, hed, ENat.toNat_natCast]

private lemma mem_center_of_dist_le {V : Type*} {T : SimpleGraph V}
    (hconn : T.Connected) {c : V} {r : ℕ} (hrad : T.radius = r)
    (hle : ∀ v : V, T.dist c v ≤ r) :
    c ∈ T.center := by
  rw [mem_center_iff, hrad]
  refine le_antisymm ?_ (hrad ▸ T.radius_le_eccent)
  refine iSup_le fun v ↦ ?_
  rw [← (hconn c v).coe_dist_eq_edist, Nat.cast_le]
  exact hle v

private lemma even_diam_center_zero_parentTree {n : ℕ}
    (parent : Fin (n + 1) → Fin (n + 1))
    (hpar : ∀ i : Fin (n + 1), i ≠ 0 → parent i < i)
    (depth : Fin (n + 1) → ℕ) (h0 : depth 0 = 0)
    (hd : ∀ i : Fin (n + 1), i ≠ 0 → depth i = depth (parent i) + 1)
    (hle : ∀ x : Fin (n + 1), depth x ≤ 3)
    (sdepth : Fin (n + 1) → ℤ)
    (hs : ∀ i : Fin (n + 1), i ≠ 0 → (sdepth i - sdepth (parent i)).natAbs ≤ 1)
    {a b : Fin (n + 1)} (hab : (sdepth a - sdepth b).natAbs = 6) :
    (parentTree parent hpar).diam = 6 ∧
      (parentTree parent hpar).center = ({0} : Set (Fin (n + 1))) ∧
      ∀ v, centerDist (parentTree parent hpar) v = depth v := by
  let T := parentTree parent hpar
  have hT := isTree_parentTree parent hpar
  have hd0 : ∀ v : Fin (n + 1), T.dist 0 v = depth v :=
    dist_zero_parentTree parent hpar depth h0 hd
  have hdiam_le : ∀ x y : Fin (n + 1), T.dist x y ≤ 6 := fun x y ↦ by
    have htri : T.dist x y ≤ T.dist x 0 + T.dist 0 y := hT.connected.dist_triangle
    rw [SimpleGraph.dist_comm (u := x) (v := 0), hd0 x, hd0 y] at htri
    have hx := hle x
    have hy := hle y
    omega
  have hdiam_ge : 6 ≤ T.dist a b := by
    have hsd := natAbs_sdepth_sub_le_dist_parentTree parent hpar sdepth hs a b
    dsimp [T]
    omega
  have hdiam : T.diam = 6 := diam_eq_of_bounds hT.connected hdiam_le hdiam_ge
  have hrad : T.radius = 3 := hT.radius_eq_of_diam_eq_two_mul (k := 3) hdiam
  have hc0 : (0 : Fin (n + 1)) ∈ T.center :=
    mem_center_of_dist_le hT.connected hrad fun v ↦ (hd0 v).symm ▸ hle v
  have hcenter : T.center = ({0} : Set (Fin (n + 1))) :=
    hT.center_eq_singleton_of_diam_eq_two_mul (k := 3) hdiam hc0
  have hcd : ∀ v : Fin (n + 1), centerDist T v = depth v := fun v ↦ by
    rw [centerDist_eq_dist_of_center_eq_singleton hcenter, SimpleGraph.dist_comm, hd0 v]
  exact ⟨hdiam, hcenter, hcd⟩

private lemma ncard_centerLayer_eq_card_filter {V : Type*} [Fintype V]
    {T : SimpleGraph V} (cd : V → ℕ) (hcd : ∀ v, centerDist T v = cd v) (i : ℕ) :
    (centerLayer T i).ncard = (Finset.univ.filter fun v ↦ cd v = i).card := by
  have hset : centerLayer T i =
      ((Finset.univ.filter fun v ↦ cd v = i : Finset V) : Set V) := by
    ext v
    simp [mem_centerLayer_iff, hcd v]
  rw [hset, Set.ncard_coe_finset]

private lemma sigmaEven_eq_of_centerDist {V : Type*} [Fintype V]
    {T : SimpleGraph V} (cd : V → ℕ) (hcd : ∀ v, centerDist T v = cd v) (k : ℕ) :
    sigmaEven T k = ∑ i ∈ Finset.Icc 1 (k + 1),
      (-1 : ℤ) ^ (k + i) * (((Finset.univ.filter fun v ↦ cd v = k + 1 - i).card : ℕ) : ℤ) := by
  rw [sigmaEven_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ncard_centerLayer_eq_card_filter cd hcd]

private lemma forcedWeight_eq_one_sub_sum {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    (cd : V → ℕ) (hcd : ∀ v, centerDist T v = cd v)
    {u : V} (hm : cd u ≤ T.diam / 2) :
    forcedWeight hT u (cd u) =
      1 - ∑ w ∈ Finset.univ.filter (fun w ↦ T.Adj u w ∧ cd w = cd u + 1),
        forcedWeight hT w (cd u + 1) := by
  have hu : u ∈ centerLayer T (cd u) := mem_centerLayer_iff.mpr (hcd u)
  have hs :
      ((Finset.univ.filter (fun w ↦ T.Adj u w ∧ cd w = cd u + 1) : Finset V) : Set V) =
        branchLayer hT u (cd u + 1) := by
    rw [branchLayer_succ_eq_adj hT hu]
    ext w
    simp [mem_centerLayer_iff, hcd w]
  have hfw := forcedWeight_add_sum_succ hT hu hm hs
  omega

private lemma forcedWeight_eq_one_sub_sum_parentTree {n : ℕ}
    {parent : Fin (n + 1) → Fin (n + 1)}
    (hpar : ∀ i : Fin (n + 1), i ≠ 0 → parent i < i)
    (hT : (parentTree parent hpar).IsTree)
    (cd : Fin (n + 1) → ℕ) (hcd : ∀ v, centerDist (parentTree parent hpar) v = cd v)
    {u : Fin (n + 1)} (hm : cd u ≤ (parentTree parent hpar).diam / 2) :
    forcedWeight hT u (cd u) =
      1 - ∑ w ∈ Finset.univ.filter (fun w ↦
            ((u ≠ 0 ∧ parent u = w) ∨ (w ≠ 0 ∧ parent w = u)) ∧ cd w = cd u + 1),
        forcedWeight hT w (cd u + 1) := by
  classical
  have hfilt :
      Finset.univ.filter (fun w ↦ (parentTree parent hpar).Adj u w ∧ cd w = cd u + 1) =
        Finset.univ.filter (fun w ↦
          ((u ≠ 0 ∧ parent u = w) ∨ (w ≠ 0 ∧ parent w = u)) ∧ cd w = cd u + 1) := by
    ext w
    simp [parentTree_adj]
  rw [← hfilt]
  exact forcedWeight_eq_one_sub_sum hT cd hcd hm

private lemma forcedWeight_empty_parentTree {n : ℕ}
    {parent : Fin (n + 1) → Fin (n + 1)}
    (hpar : ∀ i : Fin (n + 1), i ≠ 0 → parent i < i)
    (hT : (parentTree parent hpar).IsTree)
    (cd : Fin (n + 1) → ℕ) (hcd : ∀ v, centerDist (parentTree parent hpar) v = cd v)
    (u : Fin (n + 1)) (m : ℕ) (hu : cd u = m) (hm : m ≤ (parentTree parent hpar).diam / 2)
    (hfilt : Finset.univ.filter (fun w : Fin (n + 1) ↦
      ((u ≠ 0 ∧ parent u = w) ∨ (w ≠ 0 ∧ parent w = u)) ∧ cd w = m + 1) = ∅) :
    forcedWeight hT u m = 1 := by
  have hsub := forcedWeight_eq_one_sub_sum_parentTree hpar hT cd hcd (u := u) (hu.symm ▸ hm)
  rw [hu, hfilt, Finset.sum_empty, sub_zero] at hsub
  exact hsub

private lemma forcedWeight_singleton_parentTree {n : ℕ}
    {parent : Fin (n + 1) → Fin (n + 1)}
    (hpar : ∀ i : Fin (n + 1), i ≠ 0 → parent i < i)
    (hT : (parentTree parent hpar).IsTree)
    (cd : Fin (n + 1) → ℕ) (hcd : ∀ v, centerDist (parentTree parent hpar) v = cd v)
    (u a : Fin (n + 1)) (m : ℕ) (hu : cd u = m) (hm : m ≤ (parentTree parent hpar).diam / 2)
    (hfilt : Finset.univ.filter (fun w : Fin (n + 1) ↦
      ((u ≠ 0 ∧ parent u = w) ∨ (w ≠ 0 ∧ parent w = u)) ∧ cd w = m + 1) = {a})
    {wa : ℤ} (ha : forcedWeight hT a (m + 1) = wa) :
    forcedWeight hT u m = 1 - wa := by
  have hsub := forcedWeight_eq_one_sub_sum_parentTree hpar hT cd hcd (u := u) (hu.symm ▸ hm)
  rw [hu, hfilt, Finset.sum_singleton, ha] at hsub
  exact hsub

private lemma forcedWeight_pair_parentTree {n : ℕ}
    {parent : Fin (n + 1) → Fin (n + 1)}
    (hpar : ∀ i : Fin (n + 1), i ≠ 0 → parent i < i)
    (hT : (parentTree parent hpar).IsTree)
    (cd : Fin (n + 1) → ℕ) (hcd : ∀ v, centerDist (parentTree parent hpar) v = cd v)
    (u a b : Fin (n + 1)) (m : ℕ) (hu : cd u = m) (hm : m ≤ (parentTree parent hpar).diam / 2)
    (hne : a ≠ b)
    (hfilt : Finset.univ.filter (fun w : Fin (n + 1) ↦
      ((u ≠ 0 ∧ parent u = w) ∨ (w ≠ 0 ∧ parent w = u)) ∧ cd w = m + 1) = {a, b})
    {wa wb : ℤ} (ha : forcedWeight hT a (m + 1) = wa)
    (hb : forcedWeight hT b (m + 1) = wb) :
    forcedWeight hT u m = 1 - (wa + wb) := by
  have hsub := forcedWeight_eq_one_sub_sum_parentTree hpar hT cd hcd (u := u) (hu.symm ▸ hm)
  rw [hu, hfilt, Finset.sum_pair hne, ha, hb] at hsub
  exact hsub

private lemma forcedWeight_eq_one_of_eq_half_diam {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {k : ℕ} (hk : T.diam / 2 = k)
    {u : V} (hu : centerDist T u = k) :
    forcedWeight hT u k = 1 := by
  subst hk
  have hu_l : u ∈ centerLayer T (T.diam / 2) := mem_centerLayer_iff.mpr hu
  have hsum := forcedWeight_add_sum_succ (s := ∅) hT hu_l le_rfl (by
    rw [Finset.coe_empty]
    exact (branchLayer_eq_empty_of_half_diam_lt hT u (Nat.lt_succ_self _)).symm)
  simpa using hsum

private lemma mem_range_edgeSet_parentTree {n : ℕ} {parent : Fin (n + 1) → Fin (n + 1)}
    (hpar : ∀ i : Fin (n + 1), i ≠ 0 → parent i < i)
    (g : (parentTree parent hpar).EdgeLabeling ℤ) (s : Set ℤ)
    (hg : ∀ u : Fin (n + 1), ∀ hu : u ≠ 0, g.get u (parent u) (Or.inl ⟨hu, rfl⟩) ∈ s) :
    ∀ e : (parentTree parent hpar).edgeSet, g e ∈ s := by
  rintro ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | _ a b =>
    have hadj : (parentTree parent hpar).Adj a b := he
    change g.get a b hadj ∈ s
    rcases (parentTree_adj parent hpar a b).mp hadj with ⟨ha, h⟩ | ⟨hb, h⟩
    · subst h
      exact hg a ha
    · rw [EdgeLabeling.get_comm]
      subst h
      exact hg b hb

private lemma eq_neg_one_or_one_of_dvd_one {m : ℤ} (h : m ∣ (1 : ℤ)) :
    m = -1 ∨ m = 1 := by
  have hna : m.natAbs ∣ 1 := Int.ofNat_dvd.mp (Int.natAbs_dvd.mpr h)
  have h1 : m.natAbs = 1 := Nat.dvd_one.mp hna
  omega

private lemma eq_neg_one_or_one_of_dvd_neg_one {m : ℤ} (h : m ∣ (-1 : ℤ)) :
    m = -1 ∨ m = 1 :=
  eq_neg_one_or_one_of_dvd_one (dvd_neg.mp h)

private lemma dvd_neg_two_cases {m : ℤ} (h : m ∣ (-2 : ℤ)) :
    m = -2 ∨ m = -1 ∨ m = 1 ∨ m = 2 := by
  have hna : m.natAbs ∣ 2 := Int.ofNat_dvd.mp (Int.natAbs_dvd.mpr (dvd_neg.mp h))
  have hle : m.natAbs ≤ 2 := Nat.le_of_dvd (by decide) hna
  have hcases : m.natAbs = 0 ∨ m.natAbs = 1 ∨ m.natAbs = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · rw [h0] at hna
    exact absurd hna (by decide)
  · omega
  · omega

private lemma dvd_three_cases {m : ℤ} (h : m ∣ (3 : ℤ)) :
    m = -3 ∨ m = -1 ∨ m = 1 ∨ m = 3 := by
  have hna : m.natAbs ∣ 3 := Int.ofNat_dvd.mp (Int.natAbs_dvd.mpr h)
  have hle : m.natAbs ≤ 3 := Nat.le_of_dvd (by decide) hna
  have hcases : m.natAbs = 0 ∨ m.natAbs = 1 ∨ m.natAbs = 2 ∨ m.natAbs = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · rw [h0] at hna
    exact absurd hna (by decide)
  · omega
  · rw [h2] at hna
    exact absurd hna (by decide)
  · omega

end StructuralHelpers

/-! ### 2. Concrete Headline-Domain Spectrum Witnesses -/

section ConcreteWitnesses

/-- Boundary diameter-`0` witness: on `pathGraph 1`, `T.diam = 0`, `T.center = {0}`,
`sigmaEven T 0 = -1`, `forcedDivisors hT 0 = ∅`, `spectrumDivisors (-1) ∅ = {1}`,
`treeSigma hT = -1`, `treeForcedDivisors hT = ∅`, and
`T.intMagicSpectrum = {h : ℕ | 0 < h}`. -/
theorem pathGraph_one_spectrum_witness :
    let T := pathGraph 1
    let hT : T.IsTree := isTree_pathGraph.mpr (by decide)
    T.diam = 0 ∧
      T.center = ({0} : Set (Fin 1)) ∧
      sigmaEven T 0 = -1 ∧
      forcedDivisors hT (0 : Fin 1) = ∅ ∧
      spectrumDivisors (-1) (∅ : Set ℤ) = {1} ∧
      treeSigma hT = -1 ∧
      treeForcedDivisors hT = ∅ ∧
      T.intMagicSpectrum = {h : ℕ | 0 < h} := by
  intro T hT
  obtain ⟨hdiam, -, hcenter⟩ := pathGraph_one_diam_radius_center
  have hc0 : (0 : Fin 1) ∈ T.center := by simp [T, hcenter]
  have hl0 : (centerLayer T 0).ncard = 1 := by
    rw [centerLayer_zero_of_even hT ⟨0, by omega⟩ hc0, Set.ncard_singleton]
  have hsig : sigmaEven T 0 = -1 := by
    rw [sigmaEven_def, Nat.zero_add, Finset.Icc_self, Finset.sum_singleton]
    simp [hl0]
  have hfd : forcedDivisors hT (0 : Fin 1) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro m ⟨⟨e, he⟩, -⟩
    induction e using Sym2.inductionOn with
    | _ u v =>
      have hadj : T.Adj u v := he
      exact hadj.ne (Subsingleton.elim u v)
  have hD : spectrumDivisors (-1) (∅ : Set ℤ) = {1} := by
    ext d
    simp only [mem_spectrumDivisors_iff, Set.mem_empty_iff_false, not_false_eq_true, and_true,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨hd_pos, hd_dvd⟩
      have hle := Int.le_of_dvd (by decide) (dvd_neg.mp hd_dvd)
      omega
    · rintro rfl
      simp
  have htsig : treeSigma hT = -1 := by
    rw [treeSigma_even hT ⟨0, by omega⟩, hdiam]
    simpa using hsig
  have htfd : treeForcedDivisors hT = ∅ := by
    rw [treeForcedDivisors_even hT ⟨0, by omega⟩ (0 : Fin 1), hfd]
  have hspec : T.intMagicSpectrum = {h : ℕ | 0 < h} := by
    rw [intMagicSpectrum_eq_of_isTree hT, htsig, htfd,
      treeSpectrumFormula_of_ne (by simp) (by decide), hD]
    ext h
    simp
  exact ⟨hdiam, hcenter, hsig, hfd, hD, htsig, htfd, hspec⟩

/-- Diameter-`6` Case 1 witness with a vanishing forced edge weight: on `pathGraph 7`,
`T.diam = 6`, `T.center = {3}`, `sigmaEven T 3 = 1`,
`(forcedLabeling hT 3).get 1 2 (by decide) = 0`, `(0 : ℤ) ∈ forcedDivisors hT 3`,
`(1 : ℤ) ∈ forcedDivisors hT 3`, `treeSigma hT = 1`, `treeForcedDivisors hT = Set.univ`, and
`T.intMagicSpectrum = ∅`. -/
theorem pathGraph_seven_spectrum_witness :
    let T := pathGraph 7
    let hT : T.IsTree := isTree_pathGraph.mpr (by decide)
    T.diam = 6 ∧
      T.center = ({3} : Set (Fin 7)) ∧
      sigmaEven T 3 = 1 ∧
      (forcedLabeling hT (3 : Fin 7)).get 1 2 (by decide) = 0 ∧
      (0 : ℤ) ∈ forcedDivisors hT (3 : Fin 7) ∧
      (1 : ℤ) ∈ forcedDivisors hT (3 : Fin 7) ∧
      treeSigma hT = 1 ∧
      treeForcedDivisors hT = Set.univ ∧
      T.intMagicSpectrum = ∅ := by
  intro T hT
  have hdiam : T.diam = 6 := by simp [T]
  have hrad : T.radius = 3 := hT.radius_eq_of_diam_eq_two_mul (k := 3) hdiam
  have hc3 : (3 : Fin 7) ∈ T.center := by
    rw [mem_center_iff, hrad, eccent_pathGraph]
    simp
  have hcenter : T.center = ({3} : Set (Fin 7)) :=
    hT.center_eq_singleton_of_diam_eq_two_mul (k := 3) hdiam hc3
  let cd : Fin 7 → ℕ := fun v ↦ Nat.dist v.val 3
  have hcd : ∀ v : Fin 7, centerDist T v = cd v := fun v ↦ by
    rw [centerDist_eq_dist_of_center_eq_singleton hcenter, dist_pathGraph_eq_natDist]
    rfl
  have hsig : sigmaEven T 3 = 1 := by
    rw [sigmaEven_eq_of_centerDist cd hcd 3]
    decide
  have hfw0 : forcedWeight hT (0 : Fin 7) 3 = 1 :=
    forcedWeight_eq_one_of_eq_half_diam hT (by rw [hdiam]) (hcd 0)
  have hfw1 : forcedWeight hT (1 : Fin 7) 2 = 0 := by
    have hsub := forcedWeight_eq_one_sub_sum hT cd hcd (u := (1 : Fin 7)) (by rw [hdiam]; decide)
    have hfilt : Finset.univ.filter (fun w : Fin 7 ↦ T.Adj 1 w ∧ cd w = cd 1 + 1) = {0} := by
      decide
    rw [show cd (1 : Fin 7) = 2 by decide] at hsub hfilt
    rw [hfilt, Finset.sum_singleton, hfw0] at hsub
    omega
  have hzero : (forcedLabeling hT (3 : Fin 7)).get 1 2 (by decide) = 0 := by
    rw [forcedLabeling_get_of_centerDist hT 3 (by decide) (hcd 1) (by rw [hcd 2]; decide),
      show cd (1 : Fin 7) = 2 by decide, hfw1]
  have h0_mem : (0 : ℤ) ∈ forcedDivisors hT (3 : Fin 7) :=
    (zero_mem_forcedDivisors_iff hT 3).mpr ⟨⟨s(1, 2), by decide⟩, hzero⟩
  have h1_mem : (1 : ℤ) ∈ forcedDivisors hT (3 : Fin 7) :=
    one_mem_forcedDivisors_of_nonempty_edgeSet hT 3 ⟨⟨s(1, 2), by decide⟩⟩
  have htsig : treeSigma hT = 1 := by
    rw [treeSigma_even hT ⟨3, by omega⟩, hdiam]
    simpa using hsig
  have htfd : treeForcedDivisors hT = Set.univ := by
    rw [treeForcedDivisors_even hT ⟨3, by omega⟩ 3,
      forcedDivisors_eq_univ_of_zero_mem hT 3 h0_mem]
  have hspec : T.intMagicSpectrum = ∅ := by
    rw [intMagicSpectrum_eq_of_isTree hT, htsig, htfd, treeSpectrumFormula_of_mem (Set.mem_univ _)]
  exact ⟨hdiam, hcenter, hsig, hzero, h0_mem, h1_mem, htsig, htfd, hspec⟩

/-- Diameter-`6` Case 1 witness with nonvanishing forced edge weights: an `11`-vertex tree with
`T.diam = 6`, `T.center = {0}`, `∀ e : T.edgeSet, forcedLabeling hT 0 e ≠ 0`,
`forcedDivisors hT 0 = {-1, 1}`, `sigmaEven T 3 = 1`, `treeSigma hT = 1`,
`treeForcedDivisors hT = {-1, 1}`, and `T.intMagicSpectrum = ∅`. -/
theorem diam_six_no_zero_empty_witness :
    let parent : Fin 11 → Fin 11 := ![0, 0, 0, 1, 1, 2, 2, 3, 3, 5, 5]
    let T : SimpleGraph (Fin 11) :=
      { Adj := fun u v ↦ (u ≠ 0 ∧ parent u = v) ∨ (v ≠ 0 ∧ parent v = u)
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨by decide⟩ }
    ∃ hT : T.IsTree,
      T.diam = 6 ∧
        T.center = ({0} : Set (Fin 11)) ∧
        (∀ e : T.edgeSet, forcedLabeling hT 0 e ≠ 0) ∧
        (0 : ℤ) ∉ forcedDivisors hT 0 ∧
        forcedDivisors hT 0 = {-1, 1} ∧
        sigmaEven T 3 = 1 ∧
        treeSigma hT = 1 ∧
        treeForcedDivisors hT = {-1, 1} ∧
        T.intMagicSpectrum = ∅ := by
  let parent : Fin 11 → Fin 11 := ![0, 0, 0, 1, 1, 2, 2, 3, 3, 5, 5]
  have hpar : ∀ i : Fin 11, i ≠ 0 → parent i < i := by decide
  let T := parentTree parent hpar
  have hT : T.IsTree := isTree_parentTree parent hpar
  let depth : Fin 11 → ℕ := ![0, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3]
  let sdepth : Fin 11 → ℤ := ![0, -1, 1, -2, -2, 2, 2, -3, -3, 3, 3]
  obtain ⟨hdiam, hcenter, hcd⟩ := even_diam_center_zero_parentTree parent hpar depth rfl
    (by decide) (by decide) sdepth (by decide) (a := 7) (b := 9) (by decide)
  have hfw3_eq : ∀ u : Fin 11, depth u = 3 → forcedWeight hT u 3 = 1 := fun u hu ↦
    forcedWeight_eq_one_of_eq_half_diam hT (by rw [hdiam]) ((hcd u).trans hu)
  have hfw4 : forcedWeight hT 4 2 = 1 :=
    forcedWeight_empty_parentTree hpar hT depth hcd 4 2 rfl (by rw [hdiam]; decide) (by decide)
  have hfw6 : forcedWeight hT 6 2 = 1 :=
    forcedWeight_empty_parentTree hpar hT depth hcd 6 2 rfl (by rw [hdiam]; decide) (by decide)
  have hfw3 : forcedWeight hT 3 2 = -1 :=
    forcedWeight_pair_parentTree hpar hT depth hcd 3 7 8 2 rfl (by rw [hdiam]; decide) (by decide)
      (by decide) (hfw3_eq 7 rfl) (hfw3_eq 8 rfl)
  have hfw5 : forcedWeight hT 5 2 = -1 :=
    forcedWeight_pair_parentTree hpar hT depth hcd 5 9 10 2 rfl (by rw [hdiam]; decide) (by decide)
      (by decide) (hfw3_eq 9 rfl) (hfw3_eq 10 rfl)
  have hfw1 : forcedWeight hT 1 1 = 1 :=
    forcedWeight_pair_parentTree hpar hT depth hcd 1 3 4 1 rfl (by rw [hdiam]; decide) (by decide)
      (by decide) hfw3 hfw4
  have hfw2 : forcedWeight hT 2 1 = 1 :=
    forcedWeight_pair_parentTree hpar hT depth hcd 2 5 6 1 rfl (by rw [hdiam]; decide) (by decide)
      (by decide) hfw5 hfw6
  have hstep_depth : ∀ u : Fin 11, u ≠ 0 → depth (parent u) + 1 = depth u := by decide
  have hstep_cd : ∀ u : Fin 11, u ≠ 0 → centerDist T (parent u) + 1 = depth u :=
    fun u hu ↦ by rw [hcd (parent u)]; exact hstep_depth u hu
  have hget_u : ∀ u : Fin 11, ∀ hu : u ≠ 0,
      (forcedLabeling hT 0).get u (parent u) (Or.inl ⟨hu, rfl⟩) ∈ ({-1, 1} : Set ℤ) := by
    intro u hu
    rw [forcedLabeling_get_of_centerDist hT 0 (Or.inl ⟨hu, rfl⟩) (hcd u) (hstep_cd u hu)]
    fin_cases u
    · exact (hu rfl).elim
    · exact Or.inr hfw1
    · exact Or.inr hfw2
    · exact Or.inl hfw3
    · exact Or.inr hfw4
    · exact Or.inl hfw5
    · exact Or.inr hfw6
    · exact Or.inr (hfw3_eq 7 rfl)
    · exact Or.inr (hfw3_eq 8 rfl)
    · exact Or.inr (hfw3_eq 9 rfl)
    · exact Or.inr (hfw3_eq 10 rfl)
  have hedge_vals : ∀ e : T.edgeSet, forcedLabeling hT 0 e ∈ ({-1, 1} : Set ℤ) :=
    mem_range_edgeSet_parentTree hpar (forcedLabeling hT 0) ({-1, 1} : Set ℤ) hget_u
  have hne0 : ∀ e : T.edgeSet, forcedLabeling hT 0 e ≠ 0 := fun e he ↦ by
    have hv := hedge_vals e
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with h | h <;> rw [h] at he <;> simp at he
  have h0_notMem : (0 : ℤ) ∉ forcedDivisors hT 0 := by
    rw [zero_mem_forcedDivisors_iff]
    rintro ⟨e, he⟩
    exact hne0 e he
  have hfd : forcedDivisors hT 0 = {-1, 1} := by
    ext m
    rw [mem_forcedDivisors_iff]
    constructor
    · rintro ⟨e, he⟩
      rcases hedge_vals e with h | h
      · rw [h] at he
        exact eq_neg_one_or_one_of_dvd_neg_one he
      · rw [h] at he
        exact eq_neg_one_or_one_of_dvd_one he
    · have h31 : T.Adj 3 (parent 3) := Or.inl ⟨by decide, rfl⟩
      have hget3 : (forcedLabeling hT 0).get 3 (parent 3) h31 = -1 := by
        rw [forcedLabeling_get_of_centerDist hT 0 h31 (hcd 3) (hstep_cd 3 (by decide)),
          show depth 3 = 2 by rfl, hfw3]
      rintro (rfl | rfl)
      · exact ⟨⟨s(3, parent 3), h31⟩, by
          change (-1 : ℤ) ∣ (forcedLabeling hT 0).get 3 (parent 3) h31
          rw [hget3]⟩
      · exact ⟨⟨s(1, 0), Or.inl ⟨by decide, rfl⟩⟩, one_dvd _⟩
  have hsig : sigmaEven T 3 = 1 := by
    rw [sigmaEven_eq_of_centerDist depth hcd 3]
    decide
  have htsig : treeSigma hT = 1 := by
    rw [treeSigma_even hT ⟨3, by omega⟩, hdiam]
    simpa using hsig
  have htfd : treeForcedDivisors hT = {-1, 1} := by
    rw [treeForcedDivisors_even hT ⟨3, by omega⟩ 0, hfd]
  have hspec : T.intMagicSpectrum = ∅ := by
    rw [intMagicSpectrum_eq_of_isTree hT, htsig, htfd, treeSpectrumFormula_of_mem (by simp)]
  exact ⟨hT, hdiam, hcenter, hne0, h0_notMem, hfd, hsig, htsig, htfd, hspec⟩

/-- Diameter-`6` Case 3 witness: the `15`-vertex complete binary tree of height `3` (`parent i =
(i - 1) / 2` for `i ≠ 0`) satisfies `T.diam = 6`, `T.center = {0}`, `sigmaEven T 3 = 5`,
`forcedDivisors hT 0 = {-3, -1, 1, 3}`, `spectrumDivisors 5 (forcedDivisors hT 0) = {5}`,
`treeSigma hT = 5`, `treeForcedDivisors hT = {-3, -1, 1, 3}`,
`T.intMagicSpectrum = {h : ℕ | 0 < h ∧ 5 ∣ h}`, `(5 : ℕ) ∈ T.intMagicSpectrum`, and
`(3 : ℕ) ∉ T.intMagicSpectrum`. -/
theorem diam_six_binary_spectrum_witness :
    let parent : Fin 15 → Fin 15 := fun i ↦ ⟨(i.val - 1) / 2, by omega⟩
    let T : SimpleGraph (Fin 15) :=
      { Adj := fun u v ↦ (u ≠ 0 ∧ parent u = v) ∨ (v ≠ 0 ∧ parent v = u)
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun u h ↦ by
          rcases h with ⟨hu, heq⟩ | ⟨hu, heq⟩
          · have hpos : 0 < u.val := Fin.pos_of_ne_zero hu
            have hval : (u.val - 1) / 2 = u.val := congrArg Fin.val heq
            omega
          · have hpos : 0 < u.val := Fin.pos_of_ne_zero hu
            have hval : (u.val - 1) / 2 = u.val := congrArg Fin.val heq
            omega⟩ }
    ∃ hT : T.IsTree,
      T.diam = 6 ∧
        T.center = ({0} : Set (Fin 15)) ∧
        sigmaEven T 3 = 5 ∧
        forcedDivisors hT 0 = {-3, -1, 1, 3} ∧
        spectrumDivisors 5 (forcedDivisors hT 0) = {5} ∧
        treeSigma hT = 5 ∧
        treeForcedDivisors hT = {-3, -1, 1, 3} ∧
        T.intMagicSpectrum = {h : ℕ | 0 < h ∧ 5 ∣ h} ∧
        (5 : ℕ) ∈ T.intMagicSpectrum ∧
        (3 : ℕ) ∉ T.intMagicSpectrum := by
  let parent : Fin 15 → Fin 15 := fun i ↦ ⟨(i.val - 1) / 2, by omega⟩
  have hpar : ∀ i : Fin 15, i ≠ 0 → parent i < i := by
    intro i hi
    change (i.val - 1) / 2 < i.val
    have : 0 < i.val := Fin.pos_of_ne_zero hi
    omega
  let T := parentTree parent hpar
  have hT : T.IsTree := isTree_parentTree parent hpar
  let depth : Fin 15 → ℕ := ![0, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3]
  let sdepth : Fin 15 → ℤ := ![0, -1, 1, -2, -2, 2, 2, -3, -3, -3, -3, 3, 3, 3, 3]
  obtain ⟨hdiam, hcenter, hcd⟩ := even_diam_center_zero_parentTree parent hpar depth rfl
    (by decide) (by decide) sdepth (by decide) (a := 7) (b := 11) (by decide)
  have hfw3_eq : ∀ u : Fin 15, depth u = 3 → forcedWeight hT u 3 = 1 := fun u hu ↦
    forcedWeight_eq_one_of_eq_half_diam hT (by rw [hdiam]) ((hcd u).trans hu)
  have hfw3 : forcedWeight hT 3 2 = -1 :=
    forcedWeight_pair_parentTree hpar hT depth hcd 3 7 8 2 rfl (by rw [hdiam]; decide) (by decide)
      (by decide) (hfw3_eq 7 rfl) (hfw3_eq 8 rfl)
  have hfw4 : forcedWeight hT 4 2 = -1 :=
    forcedWeight_pair_parentTree hpar hT depth hcd 4 9 10 2 rfl (by rw [hdiam]; decide) (by decide)
      (by decide) (hfw3_eq 9 rfl) (hfw3_eq 10 rfl)
  have hfw5 : forcedWeight hT 5 2 = -1 :=
    forcedWeight_pair_parentTree hpar hT depth hcd 5 11 12 2 rfl (by rw [hdiam]; decide) (by decide)
      (by decide) (hfw3_eq 11 rfl) (hfw3_eq 12 rfl)
  have hfw6 : forcedWeight hT 6 2 = -1 :=
    forcedWeight_pair_parentTree hpar hT depth hcd 6 13 14 2 rfl (by rw [hdiam]; decide) (by decide)
      (by decide) (hfw3_eq 13 rfl) (hfw3_eq 14 rfl)
  have hfw1 : forcedWeight hT 1 1 = 3 :=
    forcedWeight_pair_parentTree hpar hT depth hcd 1 3 4 1 rfl (by rw [hdiam]; decide) (by decide)
      (by decide) hfw3 hfw4
  have hfw2 : forcedWeight hT 2 1 = 3 :=
    forcedWeight_pair_parentTree hpar hT depth hcd 2 5 6 1 rfl (by rw [hdiam]; decide) (by decide)
      (by decide) hfw5 hfw6
  have hstep_depth : ∀ u : Fin 15, u ≠ 0 → depth (parent u) + 1 = depth u := by decide
  have hstep_cd : ∀ u : Fin 15, u ≠ 0 → centerDist T (parent u) + 1 = depth u :=
    fun u hu ↦ by rw [hcd (parent u)]; exact hstep_depth u hu
  have hget_u : ∀ u : Fin 15, ∀ hu : u ≠ 0,
      (forcedLabeling hT 0).get u (parent u) (Or.inl ⟨hu, rfl⟩) ∈ ({-1, 1, 3} : Set ℤ) := by
    intro u hu
    rw [forcedLabeling_get_of_centerDist hT 0 (Or.inl ⟨hu, rfl⟩) (hcd u) (hstep_cd u hu)]
    fin_cases u
    · exact (hu rfl).elim
    · exact Or.inr (Or.inr hfw1)
    · exact Or.inr (Or.inr hfw2)
    · exact Or.inl hfw3
    · exact Or.inl hfw4
    · exact Or.inl hfw5
    · exact Or.inl hfw6
    · exact Or.inr (Or.inl (hfw3_eq 7 rfl))
    · exact Or.inr (Or.inl (hfw3_eq 8 rfl))
    · exact Or.inr (Or.inl (hfw3_eq 9 rfl))
    · exact Or.inr (Or.inl (hfw3_eq 10 rfl))
    · exact Or.inr (Or.inl (hfw3_eq 11 rfl))
    · exact Or.inr (Or.inl (hfw3_eq 12 rfl))
    · exact Or.inr (Or.inl (hfw3_eq 13 rfl))
    · exact Or.inr (Or.inl (hfw3_eq 14 rfl))
  have hedge_vals : ∀ e : T.edgeSet, forcedLabeling hT 0 e ∈ ({-1, 1, 3} : Set ℤ) :=
    mem_range_edgeSet_parentTree hpar (forcedLabeling hT 0) ({-1, 1, 3} : Set ℤ) hget_u
  have hfd : forcedDivisors hT 0 = {-3, -1, 1, 3} := by
    ext m
    rw [mem_forcedDivisors_iff]
    constructor
    · rintro ⟨e, he⟩
      rcases hedge_vals e with h | h | h
      · rw [h] at he
        rcases eq_neg_one_or_one_of_dvd_neg_one he with rfl | rfl <;> simp
      · rw [h] at he
        rcases eq_neg_one_or_one_of_dvd_one he with rfl | rfl <;> simp
      · rw [h] at he
        rcases dvd_three_cases he with rfl | rfl | rfl | rfl <;> simp
    · have h10 : T.Adj 1 (parent 1) := Or.inl ⟨by decide, rfl⟩
      have h31 : T.Adj 3 (parent 3) := Or.inl ⟨by decide, rfl⟩
      have hget1 : (forcedLabeling hT 0).get 1 (parent 1) h10 = 3 := by
        rw [forcedLabeling_get_of_centerDist hT 0 h10 (hcd 1) (hstep_cd 1 (by decide)),
          show depth 1 = 1 by rfl, hfw1]
      have hget3 : (forcedLabeling hT 0).get 3 (parent 3) h31 = -1 := by
        rw [forcedLabeling_get_of_centerDist hT 0 h31 (hcd 3) (hstep_cd 3 (by decide)),
          show depth 3 = 2 by rfl, hfw3]
      rintro (rfl | rfl | rfl | rfl)
      · exact ⟨⟨s(1, parent 1), h10⟩, by
          change (-3 : ℤ) ∣ (forcedLabeling hT 0).get 1 (parent 1) h10
          rw [hget1]
          decide⟩
      · exact ⟨⟨s(3, parent 3), h31⟩, by
          change (-1 : ℤ) ∣ (forcedLabeling hT 0).get 3 (parent 3) h31
          rw [hget3]⟩
      · exact ⟨⟨s(7, 3), Or.inl ⟨by decide, rfl⟩⟩, one_dvd _⟩
      · exact ⟨⟨s(1, parent 1), h10⟩, by
          change (3 : ℤ) ∣ (forcedLabeling hT 0).get 1 (parent 1) h10
          rw [hget1]⟩
  have hsig : sigmaEven T 3 = 5 := by
    rw [sigmaEven_eq_of_centerDist depth hcd 3]
    decide
  have hD : spectrumDivisors 5 (forcedDivisors hT 0) = {5} := by
    rw [hfd]
    ext d
    rw [mem_spectrumDivisors_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hd_pos, hd_dvd, hd_not⟩
      have hle : d ≤ 5 := Int.ofNat_le.mp (Int.le_of_dvd (by decide) hd_dvd)
      have hcases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl
      · exfalso; apply hd_not; simp
      · exfalso; exact absurd hd_dvd (by decide)
      · exfalso; apply hd_not; simp
      · exfalso; exact absurd hd_dvd (by decide)
      · rfl
    · rintro rfl
      refine ⟨by decide, dvd_refl 5, ?_⟩
      simp
  have htsig : treeSigma hT = 5 := by
    rw [treeSigma_even hT ⟨3, by omega⟩, hdiam]
    simpa using hsig
  have htfd : treeForcedDivisors hT = {-3, -1, 1, 3} := by
    rw [treeForcedDivisors_even hT ⟨3, by omega⟩ 0, hfd]
  have hspec : T.intMagicSpectrum = {h : ℕ | 0 < h ∧ 5 ∣ h} := by
    rw [intMagicSpectrum_eq_of_isTree hT, htsig, htfd,
      treeSpectrumFormula_of_ne (by simp) (by decide), ← hfd, hD]
    ext h
    simp
  have h5 : (5 : ℕ) ∈ T.intMagicSpectrum := by
    rw [hspec, Set.mem_ofPred_eq]
    exact ⟨by decide, dvd_refl 5⟩
  have h3 : (3 : ℕ) ∉ T.intMagicSpectrum := by
    rw [hspec, Set.mem_ofPred_eq]
    rintro ⟨_, hdvd⟩
    exact absurd hdvd (by decide)
  exact ⟨hT, hdiam, hcenter, hsig, hfd, hD, htsig, htfd, hspec, h5, h3⟩

/-- Diameter-`7` Case 2 witness: a `16`-vertex symmetric bicenter tree (`0` and `1` adjacent) with
`T.diam = 7`, `T.center = {0, 1}`, `(forcedLabeling hT 0).get 0 1 (by decide) = -2`,
`sigmaOdd hT 0 1 3 = 0`, `treeSigma hT = 0`, `(0 : ℤ) ∉ forcedDivisors hT 0`,
`forcedDivisors hT 0 = {-3, -2, -1, 1, 2, 3}`, `treeForcedDivisors hT = {-3, -2, -1, 1, 2, 3}`,
`T.intMagicSpectrum = {h : ℕ | 4 ≤ h}`, `(4 : ℕ) ∈ T.intMagicSpectrum`,
`(2 : ℕ) ∉ T.intMagicSpectrum`, and `(3 : ℕ) ∉ T.intMagicSpectrum`. -/
theorem diam_seven_symmetric_spectrum_witness :
    let parent : Fin 16 → Fin 16 := ![0, 0, 0, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7]
    let T : SimpleGraph (Fin 16) :=
      { Adj := fun u v ↦ (u ≠ 0 ∧ parent u = v) ∨ (v ≠ 0 ∧ parent v = u)
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨by decide⟩ }
    ∃ hT : T.IsTree,
      T.diam = 7 ∧
        T.center = ({0, 1} : Set (Fin 16)) ∧
        (forcedLabeling hT 0).get 0 1 (by decide) = -2 ∧
        sigmaOdd hT 0 1 3 = 0 ∧
        treeSigma hT = 0 ∧
        (0 : ℤ) ∉ forcedDivisors hT 0 ∧
        forcedDivisors hT 0 = {-3, -2, -1, 1, 2, 3} ∧
        treeForcedDivisors hT = {-3, -2, -1, 1, 2, 3} ∧
        T.intMagicSpectrum = {h : ℕ | 4 ≤ h} ∧
        (4 : ℕ) ∈ T.intMagicSpectrum ∧
        (2 : ℕ) ∉ T.intMagicSpectrum ∧
        (3 : ℕ) ∉ T.intMagicSpectrum := by
  let parent : Fin 16 → Fin 16 := ![0, 0, 0, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7]
  have hpar : ∀ i : Fin 16, i ≠ 0 → parent i < i := by decide
  let T := parentTree parent hpar
  have hT : T.IsTree := isTree_parentTree parent hpar
  let d0 : Fin 16 → ℕ := ![0, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4]
  let d1 : Fin 16 → ℕ := ![1, 0, 2, 1, 3, 3, 2, 2, 4, 4, 4, 4, 3, 3, 3, 3]
  have hd0 : ∀ v : Fin 16, T.dist 0 v = d0 v :=
    dist_zero_parentTree parent hpar d0 rfl (by decide)
  have hstep1 : ∀ v : Fin 16, v ≠ 1 → ∃ w : Fin 16, T.Adj v w ∧ d1 w + 1 = d1 v := by
    intro v hv
    by_cases hv0 : v = 0
    · subst hv0
      exact ⟨1, Or.inr ⟨by decide, rfl⟩, by decide⟩
    · refine ⟨parent v, Or.inl ⟨hv0, rfl⟩, ?_⟩
      revert v hv hv0
      decide
  have hd1 : ∀ v : Fin 16, T.dist 1 v = d1 v :=
    dist_parentTree_of_spec parent hpar 1 d1 rfl (by decide) hstep1
  let sdepth : Fin 16 → ℤ := ![0, 1, -1, 2, -2, -2, 3, 3, -3, -3, -3, -3, 4, 4, 4, 4]
  have hsd : ∀ a b : Fin 16, (sdepth a - sdepth b).natAbs ≤ T.dist a b :=
    natAbs_sdepth_sub_le_dist_parentTree parent hpar sdepth (by decide)
  have hside : ∀ v : Fin 16, d0 v ≤ 3 ∨ d1 v ≤ 3 := by decide
  have hd0_le4 : ∀ v : Fin 16, d0 v ≤ 4 := by decide
  have hd1_le4 : ∀ v : Fin 16, d1 v ≤ 4 := by decide
  have h01 : T.dist 0 1 = 1 := by rw [hd0 1]; decide
  have h10 : T.dist 1 0 = 1 := by rw [SimpleGraph.dist_comm, h01]
  have hdiam_le : ∀ a b : Fin 16, T.dist a b ≤ 7 := fun a b ↦ by
    rcases hside a with ha0 | ha1 <;> rcases hside b with hb0 | hb1
    · have htri : T.dist a b ≤ T.dist a 0 + T.dist 0 b := hT.connected.dist_triangle
      rw [SimpleGraph.dist_comm (u := a) (v := 0), hd0 a, hd0 b] at htri
      omega
    · have htri1 : T.dist a b ≤ T.dist a 0 + T.dist 0 b := hT.connected.dist_triangle
      have htri2 : T.dist 0 b ≤ T.dist 0 1 + T.dist 1 b := hT.connected.dist_triangle
      rw [SimpleGraph.dist_comm (u := a) (v := 0), hd0 a] at htri1
      rw [h01, hd1 b] at htri2
      omega
    · have htri1 : T.dist a b ≤ T.dist a 1 + T.dist 1 b := hT.connected.dist_triangle
      have htri2 : T.dist 1 b ≤ T.dist 1 0 + T.dist 0 b := hT.connected.dist_triangle
      rw [SimpleGraph.dist_comm (u := a) (v := 1), hd1 a] at htri1
      rw [h10, hd0 b] at htri2
      omega
    · have htri : T.dist a b ≤ T.dist a 1 + T.dist 1 b := hT.connected.dist_triangle
      rw [SimpleGraph.dist_comm (u := a) (v := 1), hd1 a, hd1 b] at htri
      omega
  have hdiam_ge : 7 ≤ T.dist 8 12 := by
    have h812 := hsd 8 12
    have hval : (sdepth 8 - sdepth 12).natAbs = 7 := by decide
    omega
  have hdiam : T.diam = 7 := diam_eq_of_bounds hT.connected hdiam_le hdiam_ge
  have hrad : T.radius = 4 := hT.radius_eq_of_diam_eq_two_mul_add_one (k := 3) hdiam
  have hc0 : (0 : Fin 16) ∈ T.center :=
    mem_center_of_dist_le hT.connected hrad fun v ↦ (hd0 v).symm ▸ hd0_le4 v
  have hc1 : (1 : Fin 16) ∈ T.center :=
    mem_center_of_dist_le hT.connected hrad fun v ↦ (hd1 v).symm ▸ hd1_le4 v
  have hcenter : T.center = ({0, 1} : Set (Fin 16)) :=
    hT.center_eq_pair_of_mem_center_ne_of_diam_eq_two_mul_add_one (k := 3) hdiam hc0 hc1 (by decide)
  let cd : Fin 16 → ℕ := fun v ↦ min (d0 v) (d1 v)
  have hcd : ∀ v : Fin 16, centerDist T v = cd v := fun v ↦ by
    rw [centerDist_eq_min_dist_of_center_eq_pair hcenter,
      SimpleGraph.dist_comm (u := v) (v := 0), SimpleGraph.dist_comm (u := v) (v := 1),
      hd0 v, hd1 v]
  have hadj01 : T.Adj 0 1 := Or.inr ⟨by decide, rfl⟩
  have hbl0 : ∀ i : ℕ,
      (branchLayer hT 0 i).ncard =
        (Finset.univ.filter fun v : Fin 16 ↦ cd v = i ∧ d0 v < d1 v).card :=
    fun i ↦ by
      have hset : branchLayer hT 0 i =
          ((Finset.univ.filter fun v : Fin 16 ↦ cd v = i ∧ d0 v < d1 v : Finset (Fin 16)) :
            Set (Fin 16)) := by
        ext v
        rw [mem_branchLayer_iff, mem_centerLayer_iff, hcd v,
          branchVerts_odd_center hT ⟨3, hdiam⟩ hc0 hc1 (by decide),
          ← hT.dist_lt_iff_mem_bridgeReachSet hadj01,
          SimpleGraph.dist_comm (u := v) (v := 0), SimpleGraph.dist_comm (u := v) (v := 1),
          hd0 v, hd1 v]
        simp
      rw [hset, Set.ncard_coe_finset]
  have hbl1 : ∀ i : ℕ,
      (branchLayer hT 1 i).ncard =
        (Finset.univ.filter fun v : Fin 16 ↦ cd v = i ∧ d1 v < d0 v).card :=
    fun i ↦ by
      have hset : branchLayer hT 1 i =
          ((Finset.univ.filter fun v : Fin 16 ↦ cd v = i ∧ d1 v < d0 v : Finset (Fin 16)) :
            Set (Fin 16)) := by
        ext v
        rw [mem_branchLayer_iff, mem_centerLayer_iff, hcd v,
          branchVerts_odd_center hT ⟨3, hdiam⟩ hc1 hc0 (by decide),
          ← hT.dist_lt_iff_mem_bridgeReachSet hadj01.symm,
          SimpleGraph.dist_comm (u := v) (v := 0), SimpleGraph.dist_comm (u := v) (v := 1),
          hd0 v, hd1 v]
        simp
      rw [hset, Set.ncard_coe_finset]
  have hsig01 : sigmaOdd hT 0 1 3 = 0 := by
    rw [sigmaOdd_def]
    simp_rw [hbl0, hbl1]
    decide
  have hsig10 : sigmaOdd hT 1 0 3 = 0 := by
    rw [sigmaOdd_swap hT 1 0 3, hsig01, neg_zero]
  have hfw3_eq : ∀ u : Fin 16, cd u = 3 → forcedWeight hT u 3 = 1 := fun u hu ↦
    forcedWeight_eq_one_of_eq_half_diam hT (by rw [hdiam]) ((hcd u).trans hu)
  have hfw4 : forcedWeight hT 4 2 = -1 :=
    forcedWeight_pair_parentTree hpar hT cd hcd 4 8 9 2 rfl (by rw [hdiam]; decide) (by decide)
      (by decide) (hfw3_eq 8 rfl) (hfw3_eq 9 rfl)
  have hfw5 : forcedWeight hT 5 2 = -1 :=
    forcedWeight_pair_parentTree hpar hT cd hcd 5 10 11 2 rfl (by rw [hdiam]; decide) (by decide)
      (by decide) (hfw3_eq 10 rfl) (hfw3_eq 11 rfl)
  have hfw6 : forcedWeight hT 6 2 = -1 :=
    forcedWeight_pair_parentTree hpar hT cd hcd 6 12 13 2 rfl (by rw [hdiam]; decide) (by decide)
      (by decide) (hfw3_eq 12 rfl) (hfw3_eq 13 rfl)
  have hfw7 : forcedWeight hT 7 2 = -1 :=
    forcedWeight_pair_parentTree hpar hT cd hcd 7 14 15 2 rfl (by rw [hdiam]; decide) (by decide)
      (by decide) (hfw3_eq 14 rfl) (hfw3_eq 15 rfl)
  have hfw2 : forcedWeight hT 2 1 = 3 :=
    forcedWeight_pair_parentTree hpar hT cd hcd 2 4 5 1 rfl (by rw [hdiam]; decide) (by decide)
      (by decide) hfw4 hfw5
  have hfw3 : forcedWeight hT 3 1 = 3 :=
    forcedWeight_pair_parentTree hpar hT cd hcd 3 6 7 1 rfl (by rw [hdiam]; decide) (by decide)
      (by decide) hfw6 hfw7
  have hfw0 : forcedWeight hT 0 0 = -2 :=
    forcedWeight_singleton_parentTree hpar hT cd hcd 0 2 0 rfl (by rw [hdiam]; decide)
      (by decide) hfw2
  have hfw1 : forcedWeight hT 1 0 = -2 :=
    forcedWeight_singleton_parentTree hpar hT cd hcd 1 3 0 rfl (by rw [hdiam]; decide)
      (by decide) hfw3
  have hget01 : (forcedLabeling hT 0).get 0 1 hadj01 = -2 := by
    rw [forcedLabeling_get_of_mem_center hT 0 hc0 hc1 hadj01, hfw0]
  have hstep_cd_raw : ∀ u : Fin 16, u ≠ 0 → u ≠ 1 → cd (parent u) + 1 = cd u := by decide
  have hstep_cd : ∀ u : Fin 16, u ≠ 0 → u ≠ 1 → centerDist T (parent u) + 1 = cd u :=
    fun u hu0 hu1 ↦ by rw [hcd (parent u)]; exact hstep_cd_raw u hu0 hu1
  have hget_all : ∀ c₁ ∈ T.center, ∀ u : Fin 16, ∀ hu : u ≠ 0,
      (forcedLabeling hT c₁).get u (parent u) (Or.inl ⟨hu, rfl⟩) ∈
        ({-2, -1, 1, 3} : Set ℤ) := by
    intro c₁ hc₁ u hu
    by_cases hu1 : u = 1
    · subst hu1
      have hadj10 : T.Adj 1 0 := Or.inl ⟨by decide, rfl⟩
      have hc_cases : c₁ = 0 ∨ c₁ = 1 := by simpa [hcenter] using hc₁
      have hval : (forcedLabeling hT c₁).get 1 0 hadj10 = -2 := by
        rcases hc_cases with rfl | rfl
        · rw [EdgeLabeling.get_comm,
            forcedLabeling_get_of_mem_center hT 0 hc0 hc1 hadj10.symm, hfw0]
        · rw [forcedLabeling_get_of_mem_center hT 1 hc1 hc0 hadj10, hfw1]
      exact Or.inl hval
    · rw [forcedLabeling_get_of_centerDist hT c₁ (Or.inl ⟨hu, rfl⟩) (hcd u) (hstep_cd u hu hu1)]
      fin_cases u
      · exact (hu rfl).elim
      · exact (hu1 rfl).elim
      · exact Or.inr (Or.inr (Or.inr hfw2))
      · exact Or.inr (Or.inr (Or.inr hfw3))
      · exact Or.inr (Or.inl hfw4)
      · exact Or.inr (Or.inl hfw5)
      · exact Or.inr (Or.inl hfw6)
      · exact Or.inr (Or.inl hfw7)
      · exact Or.inr (Or.inr (Or.inl (hfw3_eq 8 rfl)))
      · exact Or.inr (Or.inr (Or.inl (hfw3_eq 9 rfl)))
      · exact Or.inr (Or.inr (Or.inl (hfw3_eq 10 rfl)))
      · exact Or.inr (Or.inr (Or.inl (hfw3_eq 11 rfl)))
      · exact Or.inr (Or.inr (Or.inl (hfw3_eq 12 rfl)))
      · exact Or.inr (Or.inr (Or.inl (hfw3_eq 13 rfl)))
      · exact Or.inr (Or.inr (Or.inl (hfw3_eq 14 rfl)))
      · exact Or.inr (Or.inr (Or.inl (hfw3_eq 15 rfl)))
  have hfd_eq : ∀ c₁ ∈ T.center, forcedDivisors hT c₁ = {-3, -2, -1, 1, 2, 3} := fun c₁ hc₁ ↦ by
    have hedge_vals : ∀ e : T.edgeSet, forcedLabeling hT c₁ e ∈ ({-2, -1, 1, 3} : Set ℤ) :=
      mem_range_edgeSet_parentTree hpar (forcedLabeling hT c₁) ({-2, -1, 1, 3} : Set ℤ)
        (hget_all c₁ hc₁)
    ext m
    rw [mem_forcedDivisors_iff]
    constructor
    · rintro ⟨e, he⟩
      rcases hedge_vals e with h | h | h | h
      · rw [h] at he
        rcases dvd_neg_two_cases he with rfl | rfl | rfl | rfl <;> simp
      · rw [h] at he
        rcases eq_neg_one_or_one_of_dvd_neg_one he with rfl | rfl <;> simp
      · rw [h] at he
        rcases eq_neg_one_or_one_of_dvd_one he with rfl | rfl <;> simp
      · rw [h] at he
        rcases dvd_three_cases he with rfl | rfl | rfl | rfl <;> simp
    · have h01_c₁ : (forcedLabeling hT c₁).get 0 1 hadj01 = -2 := by
        have hc_cases : c₁ = 0 ∨ c₁ = 1 := by simpa [hcenter] using hc₁
        rcases hc_cases with rfl | rfl
        · exact hget01
        · rw [EdgeLabeling.get_comm,
            forcedLabeling_get_of_mem_center hT 1 hc1 hc0 hadj01.symm, hfw1]
      have h20 : T.Adj 2 (parent 2) := Or.inl ⟨by decide, rfl⟩
      have h42 : T.Adj 4 (parent 4) := Or.inl ⟨by decide, rfl⟩
      have hget2 : (forcedLabeling hT c₁).get 2 (parent 2) h20 = 3 := by
        rw [forcedLabeling_get_of_centerDist hT c₁ h20 (hcd 2)
          (hstep_cd 2 (by decide) (by decide)), show cd 2 = 1 by rfl, hfw2]
      have hget4 : (forcedLabeling hT c₁).get 4 (parent 4) h42 = -1 := by
        rw [forcedLabeling_get_of_centerDist hT c₁ h42 (hcd 4)
          (hstep_cd 4 (by decide) (by decide)), show cd 4 = 2 by rfl, hfw4]
      rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨⟨s(2, parent 2), h20⟩, by
          change (-3 : ℤ) ∣ (forcedLabeling hT c₁).get 2 (parent 2) h20
          rw [hget2]
          decide⟩
      · exact ⟨⟨s(0, 1), hadj01⟩, by
          rw [show forcedLabeling hT c₁ ⟨s(0, 1), hadj01⟩ = -2 from h01_c₁]⟩
      · exact ⟨⟨s(4, parent 4), h42⟩, by
          change (-1 : ℤ) ∣ (forcedLabeling hT c₁).get 4 (parent 4) h42
          rw [hget4]⟩
      · exact ⟨⟨s(8, 4), Or.inl ⟨by decide, rfl⟩⟩, one_dvd _⟩
      · exact ⟨⟨s(0, 1), hadj01⟩, by
          rw [show forcedLabeling hT c₁ ⟨s(0, 1), hadj01⟩ = -2 from h01_c₁]
          decide⟩
      · exact ⟨⟨s(2, parent 2), h20⟩, by
          change (3 : ℤ) ∣ (forcedLabeling hT c₁).get 2 (parent 2) h20
          rw [hget2]⟩
  have hfd0 : forcedDivisors hT 0 = {-3, -2, -1, 1, 2, 3} := hfd_eq 0 hc0
  have h0_notMem : (0 : ℤ) ∉ forcedDivisors hT 0 := by
    rw [hfd0]
    simp
  obtain ⟨c₁, hc₁, c₂, hc₂, hne, htsig_eq, htfd_eq⟩ :=
    treeSigma_and_forcedDivisors_odd_mem hT ⟨3, by omega⟩
  have hhalf : T.diam / 2 = 3 := by rw [hdiam]
  have htsig : treeSigma hT = 0 := by
    rw [htsig_eq, hhalf]
    have h1 : c₁ = 0 ∨ c₁ = 1 := by simpa [hcenter] using hc₁
    have h2 : c₂ = 0 ∨ c₂ = 1 := by simpa [hcenter] using hc₂
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact (hne rfl).elim
    · exact hsig01
    · exact hsig10
    · exact (hne rfl).elim
  have htfd : treeForcedDivisors hT = {-3, -2, -1, 1, 2, 3} := by
    rw [htfd_eq]
    exact hfd_eq c₁ hc₁
  have hspec : T.intMagicSpectrum = {h : ℕ | 4 ≤ h} := by
    rw [intMagicSpectrum_eq_of_isTree hT, htsig, htfd,
      treeSpectrumFormula_of_zero (by simp) rfl]
    ext h
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  have h4 : (4 : ℕ) ∈ T.intMagicSpectrum := by rw [hspec, Set.mem_ofPred_eq]
  have h2 : (2 : ℕ) ∉ T.intMagicSpectrum := by rw [hspec, Set.mem_ofPred_eq]; decide
  have h3 : (3 : ℕ) ∉ T.intMagicSpectrum := by rw [hspec, Set.mem_ofPred_eq]; decide
  exact ⟨hT, hdiam, hcenter, hget01, hsig01, htsig, h0_notMem, hfd0, htfd, hspec, h4, h2, h3⟩

end ConcreteWitnesses

end Papers.arxiv_2202_09477
