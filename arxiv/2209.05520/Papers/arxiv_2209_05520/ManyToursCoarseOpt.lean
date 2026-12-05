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

public import Papers.arxiv_2209_05520.ManyToursCoarseGeom
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2209_05520.Assignment
import Papers.arxiv_2209_05520.Rad

/-!
# Coarse Optimum Bound (`lem:coarse`, Lemma 13, Section 5.1)

Proves `lem_coarse` (`main.tex:538-595`): for `0 < ε ≤ 1 / 2`, under `HasBoundedDistance ε` and
`OPT.length ≥ gammaThreshold ε`, the optimal cost of the coarse instance `I'` satisfies
`opt I' ≤ (1 + 187 * ε) * opt I`, via `lem_assignment`, `ratPolar_card_mul_two_Dmax_le`, and
`lem_rad`.
-/

public section

namespace Papers.arxiv_2209_05520

private theorem pairwise_imp_of_mem {α : Type*} {R S : α → α → Prop} :
    ∀ {l : List α}, l.Pairwise R → (∀ a ∈ l, ∀ b ∈ l, R a b → S a b) → l.Pairwise S
  | [], _, _ => List.Pairwise.nil
  | a :: as, h, himp => by
    rw [List.pairwise_cons] at h ⊢
    exact ⟨fun b hb => himp a List.mem_cons_self b (List.mem_cons_of_mem a hb) (h.1 b hb),
      pairwise_imp_of_mem h.2 fun x hx y hy =>
        himp x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)⟩

private theorem count_eq_ite_of_nodup {α : Type*} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    (a : α) : l.count a = if a ∈ l then 1 else 0 := by
  by_cases ha : a ∈ l
  · simp [ha, List.count_eq_one_of_mem hnd ha]
  · simp [ha, List.count_eq_zero.mpr ha]

private theorem sum_ite_eq_one_of_nodup {α : Type*} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    {u : α} (hu : u ∈ l) : (l.map fun v => if v = u then 1 else 0).sum = 1 := by
  induction l with
  | nil => simp at hu
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hu with rfl | hmem
    · have h0 : (as.map fun v => if v = u then 1 else 0).sum = 0 :=
        List.sum_eq_zero fun r hr => by
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
          have hne : v ≠ u := fun h => hnd.1 (h ▸ hv)
          simp [hne]
      simp [h0]
    · have hne : a ≠ u := fun h => hnd.1 (h ▸ hmem)
      simp [hne, ih hnd.2 hmem]

private theorem filter_nonempty_flatMap {α β : Type*} (f : α → List β)
    [DecidablePred (fun x => f x ≠ [])]
    (l : List α) : (l.filter fun x => decide (f x ≠ [])).flatMap f = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : f x = []
    · simp only [List.filter_cons, List.flatMap_cons, h, ne_eq, not_true_eq_false, decide_false,
        Bool.false_eq_true, ↓reduceIte, List.nil_append, ih]
    · simp only [List.filter_cons, List.flatMap_cons, h, ne_eq, not_false_eq_true, decide_true,
        ↓reduceIte, ih]

private theorem filter_nonempty_flatMap_sub {α β : Type*} (f g : α → List β)
    [DecidablePred (fun x => f x ≠ [])] (hsub : ∀ x, f x = [] → g x = []) (l : List α) :
    (l.filter fun x => decide (f x ≠ [])).flatMap g = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : f x = []
    · have hg : g x = [] := hsub x h
      simp only [List.filter_cons, List.flatMap_cons, h, hg, ne_eq, not_true_eq_false,
        decide_false, Bool.false_eq_true, ↓reduceIte, List.nil_append, ih]
    · simp only [List.filter_cons, List.flatMap_cons, h, ne_eq, not_false_eq_true, decide_true,
        ↓reduceIte, ih]

private theorem filter_nonempty_flatten {α : Type*} (L : List (List α)) :
    (L.filter fun t => decide (t ≠ [])).flatten = L.flatten := by
  induction L with
  | nil => rfl
  | cons t ts ih =>
    by_cases h : t = []
    · simp only [List.filter_cons, List.flatten_cons, h, ne_eq, not_true_eq_false, decide_false,
        Bool.false_eq_true, ↓reduceIte, List.nil_append, ih]
    · simp only [List.filter_cons, List.flatten_cons, h, ne_eq, not_false_eq_true, decide_true,
        ↓reduceIte, ih]

private theorem map_finRange_getElem {α : Type*} (L : List α) :
    (List.finRange L.length).map (fun a : Fin L.length => L[a.1]'a.2) = L := by
  refine List.ext_getElem (by rw [List.length_map, List.length_finRange]) fun i hi1 hi2 => ?_
  simp only [List.getElem_map, List.getElem_finRange]
  rfl

private theorem sum_map_const_mul {α : Type*} (c : ℝ) (f : α → ℝ) (l : List α) :
    (l.map fun a => c * f a).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]

private theorem sum_map_toList_eq_finset {α : Type*} (s : Finset α) (f : α → ℝ) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  classical
  rw [← List.sum_toFinset f (Finset.nodup_toList s)]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext x
  simp

private theorem coarse_items_partition_indices {I : CVRPInstance} {δ : ℝ}
    (bigItems clusterItems : List ((RatPoint × ℚ) × List ℕ)) :
    let items := bigItems ++ clusterItems
    let bigIdxs : List ℕ := List.range bigItems.length
    let goodIdxs : List ℕ := (List.range items.length).filter fun k =>
      decide (bigItems.length ≤ k ∧ δ ≤ ((items.getD k (((0, 0), 0), [])).2.map I.demandNat).sum)
    let badIdxs : List ℕ := (List.range items.length).filter fun k =>
      decide (bigItems.length ≤ k ∧ ((items.getD k (((0, 0), 0), [])).2.map I.demandNat).sum < δ)
    (bigIdxs ++ goodIdxs ++ badIdxs).Perm (List.range items.length) := by
  classical
  intro items bigIdxs goodIdxs badIdxs
  have h1 : List.range items.length =
      bigIdxs ++ (List.range items.length).filter fun k => decide (bigItems.length ≤ k) := by
    have hlen_le : bigItems.length ≤ items.length := by simp [items]
    have hadd := List.range_add (n := bigItems.length) (m := items.length - bigItems.length)
    have heq : bigItems.length + (items.length - bigItems.length) = items.length := by omega
    rw [heq] at hadd
    rw [hadd, List.filter_append]
    have h0 :
        (List.range bigItems.length).filter (fun k => decide (bigItems.length ≤ k)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro k hk
      have hk_lt : k < bigItems.length := List.mem_range.mp hk
      simp [Nat.not_le.mpr hk_lt]
    have hall : ((List.range (items.length - bigItems.length)).map (bigItems.length + ·)).filter
        (fun k => decide (bigItems.length ≤ k)) =
        (List.range (items.length - bigItems.length)).map (bigItems.length + ·) := by
      rw [List.filter_eq_self]
      intro k hk
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hk
      simp
    rw [h0, List.nil_append, hall]
  have h2 : (goodIdxs ++ badIdxs).Perm
      ((List.range items.length).filter fun k => decide (bigItems.length ≤ k)) := by
    let p : ℕ → Bool := fun k =>
      decide (δ ≤ ((items.getD k (((0, 0), 0), [])).2.map I.demandNat).sum)
    have hsp := perm_filter_sublist_split p
      ((List.range items.length).filter fun k => decide (bigItems.length ≤ k))
    have hgood_eq : goodIdxs =
        ((List.range items.length).filter fun k => decide (bigItems.length ≤ k)).filter p := by
      dsimp only [goodIdxs, p]
      rw [List.filter_filter]
      refine List.filter_congr fun k _ => ?_
      set d : ℝ := ((items.getD k (((0, 0), 0), [])).2.map I.demandNat).sum
      by_cases hA : bigItems.length ≤ k <;> by_cases hB : δ ≤ d <;> simp [hA, hB]
    have hbad_eq : badIdxs =
        ((List.range items.length).filter fun k => decide (bigItems.length ≤ k)).filter
          fun k => !p k := by
      dsimp only [badIdxs, p]
      rw [List.filter_filter]
      refine List.filter_congr fun k _ => ?_
      set d : ℝ := ((items.getD k (((0, 0), 0), [])).2.map I.demandNat).sum
      by_cases hA : bigItems.length ≤ k <;> by_cases hB : δ ≤ d
      · simp [hA, hB, not_lt.mpr hB]
      · simp [hA, hB, lt_of_not_ge hB]
      · simp [hA]
      · simp [hA]
    rw [hgood_eq, hbad_eq]
    exact hsp
  rw [List.append_assoc]
  conv_rhs => rw [h1]
  exact List.Perm.append_left bigIdxs h2

/-- Phase 1 of `lem_coarse`: via `lem_assignment`, construct tours `tTilde`
partitioning all big items and good clusters with demand `≤ 1 + 2 * δ` and cost
`≤ (1 + ε) * tourCost I OPT[a]`. -/
private theorem lem_coarse_phase1 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    {algTSP : RatCVRPInput → CVRPSolution}
    (halgTSP : ∀ (y : RatCVRPInput) (hy : y.ValidNonneg),
      (y.toInstance hy).totalDemand ≤ 1 →
      Feasible (y.toInstance hy) (algTSP y) ∧
        (algTSP y).length ≤ 1 ∧
        solCost (y.toInstance hy) (algTSP y) ≤
          (1 + (1 : ℝ) / (Nat.ceil (1 / ε) : ℝ)) * opt (y.toInstance hy))
    (x : RatCVRPInput) (hx : x.ValidNonneg) (hpos : 0 < x.2.length)
    (hbd : HasBoundedDistance ε (x.toInstance hx))
    {OPT : CVRPSolution} (hOPT : IsOptimal (x.toInstance hx) OPT)
    (hx' : (manyToursCoarseInput
      (RatPolarParams.ofEpsC ((1 : ℝ) / (Nat.ceil (1 / ε) : ℝ)) (boundedDistConst ε))
      (Nat.ceil (1 / ε)) algTSP x
      (ratSqrtApprox
        (RatPolarParams.ofEpsC ((1 : ℝ) / (Nat.ceil (1 / ε) : ℝ)) (boundedDistConst ε)).sqrtPrec
        (minRatSqDist x))
      (demandCommonDen x)).ValidNonneg) :
    let qDen : ℕ := Nat.ceil (1 / ε)
    let δ : ℝ := (1 : ℝ) / (qDen : ℝ)
    let rp := RatPolarParams.ofEpsC δ (boundedDistConst ε)
    let dminHat := ratSqrtApprox rp.sqrtPrec (minRatSqDist x)
    let D := demandCommonDen x
    let I := x.toInstance hx
    let bigItems := (x.2.zipIdx.filter fun e => decide ((1 : ℚ) / (qDen : ℚ) ≤ e.1.2)).map
      fun e => (e.1, [e.2])
    let items := manyToursItems rp qDen algTSP x dminHat D
    let I' := (manyToursCoarseInput rp qDen algTSP x dminHat D).toInstance hx'
    let bigIdxs := List.range bigItems.length
    let goodIdxs := (List.range items.length).filter fun k =>
      decide (bigItems.length ≤ k ∧ δ ≤ ((items.getD k (((0, 0), 0), [])).2.map I.demandNat).sum)
    ∃ tTilde : Fin OPT.length → List ℕ,
      ((List.finRange OPT.length).map tTilde).flatten.Perm (bigIdxs ++ goodIdxs) ∧
      ∀ a : Fin OPT.length,
        tourDemand I' ((tTilde a).filter fun k => decide (k < bigItems.length)) ≤ 1 ∧
        tourDemand I' (tTilde a) ≤ 1 + 2 * δ ∧
        tourCost I' (tTilde a) ≤ (1 + ε) * tourCost I (OPT[a.1]'a.2) := by
  classical
  intro qDen δ rp dminHat D I bigItems items I' bigIdxs goodIdxs
  have hIpos : 0 < I.n := hpos
  set Dmin := I.minDist hIpos
  have hqDen_ge : 1 / ε ≤ (qDen : ℝ) := Nat.le_ceil (1 / ε)
  have hqDen_pos : 0 < qDen := Nat.ceil_pos.mpr (by positivity)
  have hqDenR_pos : (0 : ℝ) < (qDen : ℝ) := by exact_mod_cast hqDen_pos
  have hδ0 : 0 < δ := div_pos one_pos hqDenR_pos
  have hδ_le_ε : δ ≤ ε := by
    dsimp only [δ]; rw [div_le_iff₀ hqDenR_pos]
    rw [div_le_iff₀ hε0] at hqDen_ge; linarith
  have hδ1 : δ ≤ 1 / 2 := hδ_le_ε.trans hε1
  obtain ⟨hDmin, _⟩ := hbd hIpos
  set smallTagged := manyToursSmallTagged rp qDen x dminHat D
  set clusterItems := rp.allIdxs.flatMap (cellClusters rp qDen algTSP x dminHat D smallTagged)
  have hitems_eq : items = bigItems ++ clusterItems := rfl
  have hitems_len : items.length = bigItems.length + clusterItems.length := by
    rw [hitems_eq, List.length_append]
  have hI'_n : I'.n = items.length := List.length_map _
  have hI'_dep : I'.depot = I.depot := rfl
  obtain ⟨hit_ne, hit_perm⟩ := manyToursItems_partition hδ0 halgTSP rp qDen x hx dminHat D
  have hit_nd : (items.map Prod.snd).flatten.Nodup :=
    hit_perm.nodup_iff.mpr List.nodup_range
  have hI'_pos : ∀ k (hk : k < items.length), I'.posNat k = ratPointToPlane (items[k]'hk).1.1 := by
    intro k hk
    have hk' : k < I'.n := hI'_n ▸ hk
    rw [I'.posNat_of_lt hk']
    change ratPointToPlane ((manyToursCoarseInput rp qDen algTSP x dminHat D).2[k]'hk').1 = _
    simp [manyToursCoarseInput_eq, items]
  have hI'_dem : ∀ k (hk : k < items.length), I'.demandNat k = ((items[k]'hk).1.2 : ℝ) := by
    intro k hk
    have hk' : k < I'.n := hI'_n ▸ hk
    rw [I'.demandNat_of_lt hk']
    change (((manyToursCoarseInput rp qDen algTSP x dminHat D).2[k]'hk').2 : ℝ) = _
    simp [manyToursCoarseInput_eq, items]
  have hbig_spec : ∀ k (hk : k < bigItems.length),
      let hk_it : k < items.length := by omega
      ∃ u : ℕ, ∃ _hu : u < I.n,
        (items[k]'hk_it).2 = [u] ∧
        I'.posNat k = I.posNat u ∧
        I'.demandNat k = I.demandNat u ∧
        δ ≤ I.demandNat u := by
    intro k hk hk_it
    have hget_it : items[k]'hk_it = bigItems[k]'hk := by
      simp only [hitems_eq, List.getElem_append_left hk]
    have hmem : bigItems[k]'hk ∈ bigItems := List.getElem_mem hk
    obtain ⟨e, he, hEq⟩ := List.mem_map.mp hmem
    have hf := List.mem_filter.mp he
    obtain ⟨u, hu, hget⟩ := List.mem_iff_getElem.mp hf.1
    rw [List.length_zipIdx] at hu
    rw [List.getElem_zipIdx] at hget
    have he1 : e.1 = x.2[u]'hu := by rw [← hget]
    have he2 : e.2 = u := by rw [← hget]; simp
    have hgeQ : (1 : ℚ) / (qDen : ℚ) ≤ (x.2[u]'hu).2 := he1 ▸ of_decide_eq_true hf.2
    have hgeR : δ ≤ I.demandNat u := by
      rw [I.demandNat_of_lt hu]
      have hR : (((1 : ℚ) / (qDen : ℚ) : ℚ) : ℝ) ≤ ((x.2[u]'hu).2 : ℝ) := by exact_mod_cast hgeQ
      rw [Rat.cast_div, Rat.cast_one, Rat.cast_natCast] at hR
      exact hR
    refine ⟨u, hu, ?_, ?_, ?_, hgeR⟩
    · rw [hget_it, ← hEq, he2]
    · rw [hI'_pos k hk_it, hget_it, ← hEq, I.posNat_of_lt hu, he1]; rfl
    · rw [hI'_dem k hk_it, hget_it, ← hEq, I.demandNat_of_lt hu, he1]; rfl
  have hcluster_item_spec := clusterItem_spec hε0 hε1 halgTSP x hx hpos hbd
  let isGood (k : ℕ) : Prop :=
    bigItems.length ≤ k ∧ δ ≤ ((items.getD k (((0, 0), 0), [])).2.map I.demandNat).sum
  let A := Fin OPT.length
  let B := { k : Fin items.length // isGood k.1 }
  let tourA (a : A) : List ℕ := OPT[a.1]'a.2
  have hOPT_nd : OPT.flatten.Nodup := hOPT.1.covers_exact.nodup_iff.mpr List.nodup_range
  have hex_owner : ∀ u < I.n, ∃ a : A, u ∈ tourA a := fun u hu => by
    have hmem : u ∈ OPT.flatten := hOPT.1.covers_exact.mem_iff.mpr (List.mem_range.mpr hu)
    obtain ⟨t, ht, hut⟩ := List.mem_flatten.mp hmem
    obtain ⟨a, ha, hget⟩ := List.mem_iff_getElem.mp ht
    exact ⟨⟨a, ha⟩, show u ∈ OPT[a]'ha from hget ▸ hut⟩
  have huniq_owner : ∀ (u : ℕ) (a₁ a₂ : A), u ∈ tourA a₁ → u ∈ tourA a₂ → a₁ = a₂ := by
    intro u a₁ a₂ h1 h2
    by_contra hne
    have hval : a₁.1 ≠ a₂.1 := fun h => hne (Fin.ext h)
    have hdisj := (List.nodup_flatten.mp hOPT_nd).2
    have hpw := List.pairwise_iff_getElem.mp hdisj
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · exact List.disjoint_left.mp (hpw a₁.1 a₂.1 a₁.2 a₂.2 hlt) h1 h2
    · exact List.disjoint_left.mp (hpw a₂.1 a₁.1 a₂.2 a₁.2 hgt) h2 h1
  let E : A → B → Prop := fun a b => ∃ u ∈ (items[b.1.1]'b.1.2).2, u ∈ tourA a
  let wB : B → ℝ := fun b => ((items[b.1.1]'b.1.2).2.map I.demandNat).sum
  let wE : A → B → ℝ := fun a b =>
    (((items[b.1.1]'b.1.2).2.filter fun u => decide (u ∈ tourA a)).map I.demandNat).sum
  have hB_cluster : ∀ b : B, items[b.1.1]'b.1.2 ∈ clusterItems := fun b => by
    have hge : bigItems.length ≤ b.1.1 := b.2.1
    have hb_lt : b.1.1 < items.length := b.1.2
    have hlt : b.1.1 - bigItems.length < clusterItems.length := by omega
    have hget : items[b.1.1]'b.1.2 = clusterItems[b.1.1 - bigItems.length]'hlt := by
      simp only [hitems_eq, List.getElem_append_right hge]
    rw [hget]
    exact List.getElem_mem hlt
  have hB_dem_eq : ∀ b : B, I'.demandNat b.1.1 = wB b := fun b => by
    rw [hI'_dem b.1.1 b.1.2]
    have hsp := (hcluster_item_spec _ (hB_cluster b)).2.2.2.2
    have hge : δ ≤ ((items[b.1.1]'b.1.2).2.map I.demandNat).sum := by
      have := b.2.2; rwa [getD_of_lt _ _ b.1.2] at this
    exact hsp hge
  have hB_lt_2δ : ∀ b : B, wB b < 2 * δ := fun b =>
    (hcluster_item_spec _ (hB_cluster b)).2.2.2.1
  have hB_ge_δ : ∀ b : B, δ ≤ wB b := fun b => by
    have := b.2.2; rwa [getD_of_lt _ _ b.1.2] at this
  have hN : ∀ b : B, ∃ a : A, E a b := fun b => by
    have hne := hit_ne (items[b.1.1]'b.1.2) (List.getElem_mem b.1.2)
    cases heq : (items[b.1.1]'b.1.2).2 with
    | nil => exact absurd heq hne
    | cons u us =>
      have hu : u < I.n :=
        ((hcluster_item_spec _ (hB_cluster b)).2.1 u (heq ▸ List.mem_cons_self)).1
      obtain ⟨a, ha⟩ := hex_owner u hu
      exact ⟨a, u, heq ▸ List.mem_cons_self, ha⟩
  have hwE_nn : ∀ a b, E a b → 0 ≤ wE a b := fun a b _ =>
    List.sum_nonneg fun r hr => by
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hr; exact I.demandNat_nonneg u
  have hwB_nn : ∀ b, 0 ≤ wB b := fun b =>
    List.sum_nonneg fun r hr => by
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hr; exact I.demandNat_nonneg u
  have hwB_le : ∀ b : B, wB b ≤ ∑ a ∈ Finset.univ.filter (fun a => E a b), wE a b := by
    intro b
    have hzero : ∀ a : A, ¬ E a b → wE a b = 0 := fun a hna => by
      dsimp only [wE]
      have hnil : (items[b.1.1]'b.1.2).2.filter (fun u => decide (u ∈ tourA a)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro u hu
        simp only [decide_eq_true_eq]
        exact fun hua => hna ⟨u, hu, hua⟩
      rw [hnil]; simp
    have hfilt_eq : ∑ a ∈ Finset.univ.filter (fun a => E a b), wE a b = ∑ a : A, wE a b := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : E a b
      · simp [h]
      · simp [h, hzero a h]
    rw [hfilt_eq]
    have hnd_b : (items[b.1.1]'b.1.2).2.Nodup :=
      (List.nodup_flatten.mp hit_nd).1 _ (List.mem_map_of_mem (List.getElem_mem b.1.2))
    have hsum_all : ∑ a : A, wE a b = wB b := by
      let ownU : ℕ → A := fun u =>
        if h : u < I.n then (hex_owner u h).choose else (hN b).choose
      have hcongr : ∀ a : A,
          (items[b.1.1]'b.1.2).2.filter (fun u => decide (u ∈ tourA a)) =
          (items[b.1.1]'b.1.2).2.filter (fun u => decide (ownU u = a)) := fun a => by
        refine List.filter_congr fun u hu => ?_
        have hu_lt : u < I.n := ((hcluster_item_spec _ (hB_cluster b)).2.1 u hu).1
        have hmem_own : u ∈ tourA (ownU u) := by
          dsimp only [ownU]; simp only [hu_lt, ↓reduceDIte]; exact (hex_owner u hu_lt).choose_spec
        simp only [decide_eq_decide]
        exact ⟨fun h => huniq_owner u (ownU u) a hmem_own h, fun h => h ▸ hmem_own⟩
      dsimp only [wE, wB]
      simp_rw [hcongr]
      exact sum_fin_filter_eq_sum_list _ hnd_b I.demandNat ownU
    linarith
  obtain ⟨f, hf_edge, hf_load⟩ := lem_assignment E wE wB hN hwE_nn hwB_nn hwB_le
  have hmaxW_le : maxWeight wB ≤ 2 * δ :=
    maxWeight_le (by positivity) fun b => (hB_lt_2δ b).le
  have hitems_disj : ∀ k₁ k₂ (hk₁ : k₁ < items.length) (hk₂ : k₂ < items.length),
      k₁ ≠ k₂ → List.Disjoint (items[k₁]'hk₁).2 (items[k₂]'hk₂).2 := by
    intro k₁ k₂ hk₁ hk₂ hne
    have hpw := List.pairwise_iff_getElem.mp (List.nodup_flatten.mp hit_nd).2
    have hlen : (items.map Prod.snd).length = items.length := List.length_map _
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h := hpw k₁ k₂ (hlen.symm ▸ hk₁) (hlen.symm ▸ hk₂) hlt
      simpa using h
    · have h := hpw k₂ k₁ (hlen.symm ▸ hk₂) (hlen.symm ▸ hk₁) hgt
      exact (by simpa using h : List.Disjoint (items[k₂]'hk₂).2 (items[k₁]'hk₁).2).symm
  let witB (b : B) : ℕ := (hf_edge b).choose
  have hwitB_mem_b : ∀ b : B, witB b ∈ (items[b.1.1]'b.1.2).2 := fun b => (hf_edge b).choose_spec.1
  have hwitB_mem_a : ∀ b : B, witB b ∈ tourA (f b) := fun b => (hf_edge b).choose_spec.2
  let bigSlot (u : ℕ) : List ℕ :=
    bigIdxs.filter fun k => decide (u ∈ (items.getD k (((0, 0), 0), [])).2)
  let goodSlot (a : A) (u : ℕ) : List ℕ :=
    goodIdxs.filter fun k =>
      decide (∃ hk : k < items.length, ∃ hg : isGood k,
        f ⟨⟨k, hk⟩, hg⟩ = a ∧ witB ⟨⟨k, hk⟩, hg⟩ = u)
  let slot (a : A) (u : ℕ) : List ℕ := bigSlot u ++ goodSlot a u
  let tTilde (a : A) : List ℕ := (tourA a).flatMap (slot a)
  have hbigSlot_of_lt : ∀ u (k : ℕ), k ∈ bigSlot u ↔
      ∃ hk : k < bigItems.length,
        (items[k]'(by omega)).2 = [u] := by
    intro u k
    simp only [bigSlot, bigIdxs, List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨hk, hu⟩
      have hk_it : k < items.length := by omega
      rw [getD_of_lt _ _ hk_it] at hu
      obtain ⟨v, _, h2, _, _, _⟩ := hbig_spec k hk
      rw [h2, List.mem_singleton] at hu
      exact ⟨hk, hu ▸ h2⟩
    · rintro ⟨hk, h2⟩
      have hk_it : k < items.length := by omega
      refine ⟨hk, ?_⟩
      rw [getD_of_lt _ _ hk_it, h2]
      exact List.mem_singleton_self u
  have hbigSlot_len : ∀ u, (bigSlot u).length ≤ 1 := fun u => by
    have hnd : (bigSlot u).Nodup := List.nodup_range.filter _
    cases h : bigSlot u with
    | nil => simp
    | cons k₁ tl =>
      cases tl with
      | nil => simp
      | cons k₂ rest =>
        have hk1 : k₁ ∈ bigSlot u := h ▸ List.mem_cons_self
        have hk2 : k₂ ∈ bigSlot u := h ▸ List.mem_cons_of_mem _ List.mem_cons_self
        have hne : k₁ ≠ k₂ := by
          rw [h, List.nodup_cons] at hnd
          exact fun heq => hnd.1 (heq ▸ List.mem_cons_self)
        obtain ⟨h1, hs1⟩ := (hbigSlot_of_lt u k₁).mp hk1
        obtain ⟨h2, hs2⟩ := (hbigSlot_of_lt u k₂).mp hk2
        have hd := hitems_disj k₁ k₂ (by omega) (by omega) hne
        exact absurd (hs2 ▸ List.mem_singleton_self u)
          (List.disjoint_left.mp hd (hs1 ▸ List.mem_singleton_self u))
  have hslot_disj : ∀ a u, bigSlot u = [] ∨ goodSlot a u = [] := by
    intro a u
    by_cases hb : bigSlot u = []
    · exact Or.inl hb
    · right
      rw [List.eq_nil_iff_forall_not_mem]
      intro k hk
      cases hbig_eq : bigSlot u with
      | nil => exact hb hbig_eq
      | cons kb _ =>
        have hkb : kb ∈ bigSlot u := hbig_eq ▸ List.mem_cons_self
        obtain ⟨hkb_lt, hkb_snd⟩ := (hbigSlot_of_lt u kb).mp hkb
        obtain ⟨v, _, hv_snd, _, _, hv_ge⟩ := hbig_spec kb hkb_lt
        have huv : u = v := (List.cons.inj (hkb_snd.symm.trans hv_snd)).1
        obtain ⟨hk_lt, hkg_good, _, hwit⟩ := of_decide_eq_true (List.mem_filter.mp hk).2
        have hsm_lt := ((hcluster_item_spec _ (hB_cluster ⟨⟨k, hk_lt⟩, hkg_good⟩)).2.1
          (witB ⟨⟨k, hk_lt⟩, hkg_good⟩) (hwitB_mem_b ⟨⟨k, hk_lt⟩, hkg_good⟩)).2.1
        rw [hwit, huv] at hsm_lt
        linarith
  have hPhase1_perm :
      ((List.finRange OPT.length).map tTilde).flatten.Perm (bigIdxs ++ goodIdxs) := by
    have hnd_big : bigIdxs.Nodup := List.nodup_range
    have hnd_good : goodIdxs.Nodup := List.nodup_range.filter _
    have hcount : ∀ k : ℕ,
        (((List.finRange OPT.length).map tTilde).flatten).count k =
          (bigIdxs ++ goodIdxs).count k := by
      intro k
      have hsum_A : ∀ L : List A,
          (L.map tTilde).flatten.count k = (L.map fun a => (tTilde a).count k).sum := by
        intro L; induction L with
        | nil => simp
        | cons a as ih => simp [List.count_append, ih]
      have hsum_t : ∀ a : A, (tTilde a).count k =
          ((tourA a).map fun u => (bigSlot u).count k + (goodSlot a u).count k).sum := by
        intro a
        dsimp only [tTilde]
        have hgen : ∀ l : List ℕ, (l.flatMap (slot a)).count k =
            (l.map fun u => (bigSlot u).count k + (goodSlot a u).count k).sum := by
          intro l; induction l with
          | nil => simp
          | cons u us ih =>
            simp only [List.flatMap_cons, List.count_append, List.map_cons, List.sum_cons, slot, ih]
        exact hgen (tourA a)
      rw [hsum_A]
      simp_rw [hsum_t]
      have hsplit_sum : ∀ L : List A,
          (L.map fun a =>
            ((tourA a).map fun u => (bigSlot u).count k + (goodSlot a u).count k).sum).sum =
          (L.map fun a => ((tourA a).map fun u => (bigSlot u).count k).sum).sum +
          (L.map fun a => ((tourA a).map fun u => (goodSlot a u).count k).sum).sum := by
        intro L; induction L with
        | nil => simp
        | cons a as ih =>
          have hadd : ∀ l : List ℕ,
              (l.map fun u => (bigSlot u).count k + (goodSlot a u).count k).sum =
              (l.map fun u => (bigSlot u).count k).sum +
              (l.map fun u => (goodSlot a u).count k).sum := by
            intro l; induction l with | nil => simp | cons u us ihu => simp [ihu]; omega
          simp only [List.map_cons, List.sum_cons, hadd, ih]; omega
      rw [hsplit_sum, List.count_append]
      have hbig_cnt :
          ((List.finRange OPT.length).map fun a =>
            ((tourA a).map fun u => (bigSlot u).count k).sum).sum = bigIdxs.count k := by
        have hflat_opt : ((List.finRange OPT.length).map tourA).flatten = OPT.flatten := by
          congr 1; exact map_finRange_getElem OPT
        have h1 : ((List.finRange OPT.length).map fun a =>
            ((tourA a).map fun u => (bigSlot u).count k).sum).sum =
            (OPT.flatten.map fun u => (bigSlot u).count k).sum := by
          rw [← hflat_opt]
          have hgen : ∀ L : List A,
              (L.map fun a => ((tourA a).map fun u => (bigSlot u).count k).sum).sum =
              ((L.map tourA).flatten.map fun u => (bigSlot u).count k).sum := by
            intro L; induction L with
            | nil => simp
            | cons a as ih => simp [List.map_append, List.sum_append, ih]
          exact hgen (List.finRange OPT.length)
        rw [h1, (hOPT.1.covers_exact.map fun u => (bigSlot u).count k).sum_eq]
        by_cases hk : k < bigItems.length
        · have hk_mem : k ∈ bigIdxs := List.mem_range.mpr hk
          rw [count_eq_ite_of_nodup hnd_big]
          simp only [hk_mem, ↓reduceIte]
          obtain ⟨u, hu, hu_snd, _, _, _⟩ := hbig_spec k hk
          have heq_u : ∀ v : ℕ, (bigSlot v).count k = if v = u then 1 else 0 := fun v => by
            have hnd_bs : (bigSlot v).Nodup := List.nodup_range.filter _
            rw [count_eq_ite_of_nodup hnd_bs]
            split_ifs with h1 h2 h2
            · rfl
            · obtain ⟨_, hvv⟩ := (hbigSlot_of_lt v k).mp h1
              exact absurd (List.cons.inj (hvv.symm.trans hu_snd)).1 h2
            · subst h2
              exact absurd ((hbigSlot_of_lt v k).mpr ⟨hk, hu_snd⟩) h1
            · rfl
          simp_rw [heq_u]
          exact sum_ite_eq_one_of_nodup List.nodup_range (List.mem_range.mpr hu)
        · have hk_nmem : k ∉ bigIdxs := by simp [bigIdxs, hk]
          rw [List.count_eq_zero.mpr hk_nmem]
          exact List.sum_eq_zero fun r hr => by
            obtain ⟨v, _, rfl⟩ := List.mem_map.mp hr
            rw [List.count_eq_zero]
            intro hmem
            obtain ⟨hlt, _⟩ := (hbigSlot_of_lt v k).mp hmem
            exact hk hlt
      have hgood_cnt :
          ((List.finRange OPT.length).map fun a =>
            ((tourA a).map fun u => (goodSlot a u).count k).sum).sum =
            goodIdxs.count k := by
        by_cases hk : k ∈ goodIdxs
        · rw [count_eq_ite_of_nodup hnd_good]
          simp only [hk, ↓reduceIte]
          have hk_lt : k < items.length := List.mem_range.mp (List.mem_filter.mp hk).1
          have hk_good : isGood k := of_decide_eq_true (List.mem_filter.mp hk).2
          set bk : B := ⟨⟨k, hk_lt⟩, hk_good⟩
          have hgs_eq : ∀ a u, (goodSlot a u).count k =
              if f bk = a ∧ witB bk = u then 1 else 0 := fun a u => by
            have hnd_gs : (goodSlot a u).Nodup := hnd_good.filter _
            rw [count_eq_ite_of_nodup hnd_gs]
            by_cases hcond : f bk = a ∧ witB bk = u
            · have hmem : k ∈ goodSlot a u :=
                List.mem_filter.mpr ⟨hk, decide_eq_true ⟨hk_lt, hk_good, hcond⟩⟩
              simp [hcond, hmem]
            · have hnmem : k ∉ goodSlot a u := by
                intro hm
                obtain ⟨_, _, h1, h2⟩ := of_decide_eq_true (List.mem_filter.mp hm).2
                exact hcond ⟨h1, h2⟩
              simp [hcond, hnmem]
          simp_rw [hgs_eq]
          have hinner : ∀ a : A,
              ((tourA a).map fun u => if f bk = a ∧ witB bk = u then 1 else 0).sum =
                if a = f bk then 1 else 0 := fun a => by
            by_cases hfa : a = f bk
            · subst hfa
              have hnd_t : (tourA (f bk)).Nodup :=
                (List.nodup_flatten.mp hOPT_nd).1 _ (List.getElem_mem _)
              have hrew : ((tourA (f bk)).map fun u =>
                  if f bk = f bk ∧ witB bk = u then 1 else 0) =
                  ((tourA (f bk)).map fun u => if u = witB bk then 1 else 0) :=
                List.map_congr_left fun u _ => by
                  by_cases hu : u = witB bk <;> simp [hu, eq_comm]
              rw [hrew]
              simp only [↓reduceIte]
              exact sum_ite_eq_one_of_nodup hnd_t (hwitB_mem_a bk)
            · have hne' : f bk ≠ a := Ne.symm hfa
              simp [hfa, hne']
          simp_rw [hinner]
          exact sum_ite_eq_one_of_nodup (List.nodup_finRange _) (List.mem_finRange _)
        · rw [List.count_eq_zero.mpr hk]
          refine List.sum_eq_zero fun r hr => ?_
          obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr
          refine List.sum_eq_zero fun s hs => ?_
          obtain ⟨u, _, rfl⟩ := List.mem_map.mp hs
          rw [List.count_eq_zero]
          exact fun hm => hk (List.mem_filter.mp hm).1
      rw [hbig_cnt, hgood_cnt]
    exact List.perm_iff_count.mpr hcount
  refine ⟨tTilde, hPhase1_perm, fun a => ?_⟩
  let tBig := (tTilde a).filter fun k => decide (k < bigItems.length)
  let tGood := (tTilde a).filter fun k => decide (bigItems.length ≤ k)
  have ht_nd : (tTilde a).Nodup := by
    have hnd_all : ((List.finRange OPT.length).map tTilde).flatten.Nodup :=
      hPhase1_perm.nodup_iff.mpr (by
        refine List.nodup_append.mpr ⟨List.nodup_range, List.nodup_range.filter _, ?_⟩
        exact List.disjoint_iff_ne.mp (List.disjoint_left.mpr fun k h1 h2 => by
          dsimp only [goodIdxs] at h2
          have hk1 : k < bigItems.length := List.mem_range.mp h1
          have hk2 : bigItems.length ≤ k := (of_decide_eq_true (List.mem_filter.mp h2).2).1
          omega))
    exact (List.nodup_flatten.mp hnd_all).1 _ (List.mem_map_of_mem (List.mem_finRange a))
  have ht_split : (tBig ++ tGood).Perm (tTilde a) := by
    have h := perm_filter_sublist_split (fun k => decide (k < bigItems.length)) (tTilde a)
    have hgeq : (tTilde a).filter (fun k => !decide (k < bigItems.length)) = tGood :=
      List.filter_congr fun k _ => by
        by_cases hk : k < bigItems.length
        · simp [hk, Nat.not_le.mpr hk]
        · simp [hk, Nat.le_of_not_lt hk]
    rwa [hgeq] at h
  have htGood_mem : ∀ k, k ∈ tGood ↔ ∃ b : B, b.1.1 = k ∧ f b = a := by
    intro k
    simp only [tGood, tTilde, List.mem_filter, List.mem_flatMap, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨u, _, hk_slot⟩, hge⟩
      rcases List.mem_append.mp hk_slot with hb | hg
      · have : k < bigItems.length := List.mem_range.mp (List.mem_filter.mp hb).1
        omega
      · obtain ⟨hk_lt, hk_g, hfa, _⟩ := of_decide_eq_true (List.mem_filter.mp hg).2
        exact ⟨⟨⟨k, hk_lt⟩, hk_g⟩, rfl, hfa⟩
    · rintro ⟨b, rfl, hfa⟩
      refine ⟨⟨witB b, hfa ▸ hwitB_mem_a b, List.mem_append_right _ ?_⟩, b.2.1⟩
      exact List.mem_filter.mpr ⟨List.mem_filter.mpr
        ⟨List.mem_range.mpr b.1.2, decide_eq_true b.2⟩,
        decide_eq_true ⟨b.1.2, b.2, hfa, rfl⟩⟩
  have htGood_dem : tourDemand I' tGood = ∑ b ∈ Finset.univ.filter (fun b => f b = a), wB b := by
    rw [tourDemand_eq]
    have hnd_g : tGood.Nodup := ht_nd.filter _
    rw [← List.sum_toFinset _ hnd_g]
    refine Finset.sum_bij (fun k hk => ((htGood_mem k).mp (List.mem_toFinset.mp hk)).choose)
      ?_ ?_ ?_ ?_
    · intro k hk
      have hspec := ((htGood_mem k).mp (List.mem_toFinset.mp hk)).choose_spec
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.2⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      have h1 := ((htGood_mem k₁).mp (List.mem_toFinset.mp hk₁)).choose_spec.1
      have h2 := ((htGood_mem k₂).mp (List.mem_toFinset.mp hk₂)).choose_spec.1
      rw [← h1, ← h2, heq]
    · intro b hb
      have hfa : f b = a := (Finset.mem_filter.mp hb).2
      have hb_mem : b.1.1 ∈ tGood.toFinset :=
        List.mem_toFinset.mpr ((htGood_mem b.1.1).mpr ⟨b, rfl, hfa⟩)
      refine ⟨b.1.1, hb_mem, ?_⟩
      apply Subtype.ext; apply Fin.ext
      exact ((htGood_mem b.1.1).mp (List.mem_toFinset.mp hb_mem)).choose_spec.1
    · intro k hk
      have h1 := ((htGood_mem k).mp (List.mem_toFinset.mp hk)).choose_spec.1
      conv_lhs => rw [← h1]
      exact hB_dem_eq _
  have hbase_load :
      tourDemand I' tBig + ∑ b ∈ Finset.univ.filter (fun b => E a b), wE a b ≤ 1 := by
    have hcapA := hOPT.1.cap (tourA a) (List.getElem_mem a.2)
    rw [tourDemand_eq] at hcapA
    have hnd_tA : (tourA a).Nodup := (List.nodup_flatten.mp hOPT_nd).1 _ (List.getElem_mem a.2)
    let filtB : List B := (Finset.univ.filter fun b : B => E a b).toList
    have hpart_tA :
        ((tBig.flatMap fun k => (items.getD k (((0, 0), 0), [])).2) ++
          (filtB.flatMap fun b =>
            (items[b.1.1]'b.1.2).2.filter fun u => decide (u ∈ tourA a))).Nodup ∧
        ∀ u ∈ (tBig.flatMap fun k => (items.getD k (((0, 0), 0), [])).2) ++
          (filtB.flatMap fun b =>
            (items[b.1.1]'b.1.2).2.filter fun u => decide (u ∈ tourA a)),
          u ∈ tourA a := by
      have htBig_sub : ∀ k ∈ tBig, k < bigItems.length ∧
          ∃ u ∈ tourA a, (items.getD k (((0, 0), 0), [])).2 = [u] := fun k hk => by
        have hk1 := List.mem_filter.mp hk
        have hk_lt : k < bigItems.length := of_decide_eq_true hk1.2
        obtain ⟨u, hu, hk_slot⟩ := List.mem_flatMap.mp hk1.1
        rcases List.mem_append.mp hk_slot with hb | hg
        · obtain ⟨_, h2⟩ := (hbigSlot_of_lt u k).mp hb
          have hk_it : k < items.length := by omega
          exact ⟨hk_lt, u, hu, by rw [getD_of_lt _ _ hk_it, h2]⟩
        · have : bigItems.length ≤ k := (of_decide_eq_true (List.mem_filter.mp hg).2).2.choose.1
          omega
      constructor
      · refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
        · rw [List.nodup_flatMap]
          refine ⟨fun k hk => ?_, ?_⟩
          · obtain ⟨_, u, _, hu⟩ := htBig_sub k hk; rw [hu]; exact List.nodup_singleton u
          · exact pairwise_imp_of_mem (ht_nd.filter _) fun k₁ hk₁ k₂ hk₂ hne => by
              dsimp only [Function.onFun]
              have h1 := (htBig_sub k₁ hk₁).1
              have h2 := (htBig_sub k₂ hk₂).1
              have hi1 : k₁ < items.length := by omega
              have hi2 : k₂ < items.length := by omega
              rw [getD_of_lt _ _ hi1, getD_of_lt _ _ hi2]
              exact hitems_disj k₁ k₂ hi1 hi2 hne
        · rw [List.nodup_flatMap]
          refine ⟨fun b _ => ((List.nodup_flatten.mp hit_nd).1 _
            (List.mem_map_of_mem (List.getElem_mem b.1.2))).filter _, ?_⟩
          exact (Finset.nodup_toList _).imp fun {b₁ b₂} hne =>
            List.disjoint_left.mpr fun u hu1 hu2 =>
              List.disjoint_left.mp (hitems_disj b₁.1.1 b₂.1.1 b₁.1.2 b₂.1.2
                (fun h => hne (Subtype.ext (Fin.ext h))))
                (List.mem_filter.mp hu1).1 (List.mem_filter.mp hu2).1
        · refine List.disjoint_iff_ne.mp (List.disjoint_left.mpr fun u hu1 hu2 => ?_)
          obtain ⟨k, hk, huk⟩ := List.mem_flatMap.mp hu1
          obtain ⟨b, _, hub⟩ := List.mem_flatMap.mp hu2
          have hk_lt : k < bigItems.length := (htBig_sub k hk).1
          have hk_it : k < items.length := by omega
          have hb_ge : bigItems.length ≤ b.1.1 := b.2.1
          have hne : k ≠ b.1.1 := by omega
          rw [getD_of_lt _ _ hk_it] at huk
          exact List.disjoint_left.mp (hitems_disj k b.1.1 hk_it b.1.2 hne)
            huk (List.mem_filter.mp hub).1
      · intro u hu
        rcases List.mem_append.mp hu with h1 | h2
        · obtain ⟨k, hk, huk⟩ := List.mem_flatMap.mp h1
          obtain ⟨_, v, hv, hkv⟩ := htBig_sub k hk
          rw [hkv, List.mem_singleton] at huk
          exact huk ▸ hv
        · obtain ⟨b, _, hub⟩ := List.mem_flatMap.mp h2
          exact of_decide_eq_true (List.mem_filter.mp hub).2
    have hsum_big :
        ((tBig.flatMap fun k => (items.getD k (((0, 0), 0), [])).2).map I.demandNat).sum =
          tourDemand I' tBig := by
      rw [tourDemand_eq, List.map_flatMap, sum_flatMap_real]
      refine congrArg List.sum (List.map_congr_left fun k hk => ?_)
      have hk_lt : k < bigItems.length := of_decide_eq_true (List.mem_filter.mp hk).2
      have hk_it : k < items.length := by omega
      obtain ⟨u, _, hu_snd, _, hu_dem, _⟩ := hbig_spec k hk_lt
      rw [getD_of_lt _ _ hk_it, hu_snd, hu_dem]
      simp
    have hsum_goodE :
        ((filtB.flatMap fun b =>
          (items[b.1.1]'b.1.2).2.filter fun u => decide (u ∈ tourA a)).map I.demandNat).sum =
        ∑ b ∈ Finset.univ.filter (fun b => E a b), wE a b := by
      rw [List.map_flatMap, sum_flatMap_real]
      exact sum_map_toList_eq_finset (Finset.univ.filter fun b : B => E a b) (wE a)
    have hle_tA :
        (((tBig.flatMap fun k => (items.getD k (((0, 0), 0), [])).2) ++
          (filtB.flatMap fun b =>
            (items[b.1.1]'b.1.2).2.filter fun u => decide (u ∈ tourA a))).map I.demandNat).sum ≤
        ((tourA a).map I.demandNat).sum := by
      rw [← List.sum_toFinset _ hpart_tA.1, ← List.sum_toFinset _ hnd_tA]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun u hu => List.mem_toFinset.mpr (hpart_tA.2 u (List.mem_toFinset.mp hu)))
        (fun u _ _ => I.demandNat_nonneg u)
    rw [List.map_append, List.sum_append, hsum_big, hsum_goodE] at hle_tA
    linarith
  have hbig_le1 : tourDemand I' tBig ≤ 1 := by
    have hnn : 0 ≤ ∑ b ∈ Finset.univ.filter (fun b => E a b), wE a b :=
      Finset.sum_nonneg fun b hb => hwE_nn a b (Finset.mem_filter.mp hb).2
    linarith
  have hdem_tTilde : tourDemand I' (tTilde a) ≤ 1 + 2 * δ := by
    have hsplit_d : tourDemand I' (tTilde a) = tourDemand I' tBig + tourDemand I' tGood := by
      rw [tourDemand_eq, tourDemand_eq, tourDemand_eq,
        ← (ht_split.map I'.demandNat).sum_eq, List.map_append, List.sum_append]
    linarith [hf_load a, hmaxW_le]
  have hcost_tTilde : tourCost I' (tTilde a) ≤ (1 + ε) * tourCost I (tourA a) := by
    by_cases hnil : tTilde a = []
    · rw [hnil, tourCost_nil]
      exact mul_nonneg (by linarith) (tourCost_nonneg I (tourA a))
    · set active := (tourA a).filter fun u => decide (slot a u ≠ [])
      have hfl_eq : active.flatMap (slot a) = tTilde a :=
        filter_nonempty_flatMap (slot a) (tourA a)
      have hact_ne : active ≠ [] := fun h => hnil (by rw [← hfl_eq, h]; simp)
      let pairList := active.map fun u => (I.posNat u, (slot a u).map I'.posNat)
      have hpair_ne : ∀ it ∈ pairList, it.2 ≠ [] := fun it hit => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hit
        have hne_s : slot a u ≠ [] := of_decide_eq_true (List.mem_filter.mp hu).2
        simp [hne_s]
      have hwalk := walkCostPoints_flatMap_le pairList hpair_ne I.depot I.depot
      have hfl_pts : pairList.flatMap Prod.snd = (tTilde a).map I'.posNat := by
        dsimp only [pairList]
        rw [List.flatMap_map, ← hfl_eq, List.map_flatMap]
      have hfst_pts : pairList.map Prod.fst = active.map I.posNat := by
        dsimp only [pairList]; rw [List.map_map]; rfl
      have hbase_cost : walkCostPoints I.depot (active.map I.posNat) I.depot ≤
          tourCost I (tourA a) := by
        rw [tourCost_eq, ← tourCostPoints_eq_walkCostPoints (by simp [hact_ne])]
        exact tourCostPoints_sublist_le ((List.filter_sublist).map I.posNat)
      have hconn_each : ∀ u ∈ active,
          segConnCost (I.posNat u) ((slot a u).map I'.posNat) ≤
            ((goodSlot a u).length : ℝ) * (δ ^ 2 * Dmin / 2) := by
        intro u _
        rcases hslot_disj a u with hb0 | hg0
        · have hs_eq : slot a u = goodSlot a u := by simp [slot, hb0]
          rw [hs_eq]
          have hclose : ∀ p ∈ (goodSlot a u).map I'.posNat,
              dist p (I.posNat u) ≤ δ ^ 2 * Dmin / 4 := fun p hp => by
            obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
            obtain ⟨hk_lt, hk_g, _, hwit⟩ := of_decide_eq_true (List.mem_filter.mp hk).2
            set bk : B := ⟨⟨k, hk_lt⟩, hk_g⟩
            have hcl : dist (I.posNat (witB bk)) (ratPointToPlane (items[k]'hk_lt).1.1) ≤
                δ ^ 2 * Dmin / 4 :=
              ((hcluster_item_spec _ (hB_cluster bk)).2.1 (witB bk) (hwitB_mem_b bk)).2.2
            rw [hI'_pos k hk_lt, dist_comm]
            exact hwit ▸ hcl
          have h1 := segConnCost_le_two_mul_length_mul (I.posNat u) (δ ^ 2 * Dmin / 4)
            (by positivity) _ hclose
          rw [List.length_map] at h1
          linarith
        · have hs_eq : slot a u = bigSlot u := by simp [slot, hg0]
          rw [hs_eq, hg0, List.length_nil, Nat.cast_zero, zero_mul]
          cases hbq : bigSlot u with
          | nil => simp
          | cons kb tl =>
            have htl_nil : tl = [] := by
              have hle := hbigSlot_len u
              rw [hbq] at hle
              simpa using hle
            rw [htl_nil]
            obtain ⟨hkb_lt, hkb_snd⟩ := (hbigSlot_of_lt u kb).mp (hbq ▸ List.mem_cons_self)
            obtain ⟨v, _, hv_snd, hv_pos, _, _⟩ := hbig_spec kb hkb_lt
            have huv : u = v := (List.cons.inj (hkb_snd.symm.trans hv_snd)).1
            rw [List.map_singleton, hv_pos, ← huv, segConnCost_singleton_self]
      have hconn_sum :
          (pairList.map fun it => segConnCost it.1 it.2).sum ≤
            (tGood.length : ℝ) * (δ ^ 2 * Dmin / 2) := by
        dsimp only [pairList]
        rw [List.map_map]
        have h1 : (active.map fun u => segConnCost (I.posNat u) ((slot a u).map I'.posNat)).sum ≤
            (active.map fun u => ((goodSlot a u).length : ℝ) * (δ ^ 2 * Dmin / 2)).sum :=
          List.sum_le_sum fun u hu => hconn_each u hu
        have hlen_eq : (active.map fun u => (goodSlot a u).length).sum = tGood.length := by
          have hfg : (tourA a).flatMap (goodSlot a) = tGood := by
            dsimp only [tGood, tTilde]
            rw [List.filter_flatMap]
            refine congrArg List.flatten (List.map_congr_left fun u _ => ?_)
            dsimp only [slot]
            rw [List.filter_append]
            have hb0 : (bigSlot u).filter (fun k => decide (bigItems.length ≤ k)) = [] := by
              rw [List.filter_eq_nil_iff]; intro k hk
              have hk_lt : k < bigItems.length := List.mem_range.mp (List.mem_filter.mp hk).1
              simp [Nat.not_le.mpr hk_lt]
            have hg1 : (goodSlot a u).filter (fun k => decide (bigItems.length ≤ k)) =
                goodSlot a u := by
              rw [List.filter_eq_self]; intro k hk
              have hge := (of_decide_eq_true (List.mem_filter.mp hk).2).2.choose.1
              exact decide_eq_true hge
            rw [hb0, List.nil_append, hg1]
          have hfl_g : active.flatMap (goodSlot a) = tGood := by
            rw [← hfg]
            exact filter_nonempty_flatMap_sub (slot a) (goodSlot a)
              (fun u hu => (List.append_eq_nil_iff.mp hu).2) (tourA a)
          rw [← hfl_g, List.length_flatMap]
        have hsum_mul : ∀ l : List ℕ,
            (l.map fun u => ((goodSlot a u).length : ℝ) * (δ ^ 2 * Dmin / 2)).sum =
              ((l.map fun u => (goodSlot a u).length).sum : ℝ) * (δ ^ 2 * Dmin / 2) := by
          intro l; induction l with
          | nil => simp
          | cons u us ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_mul, ih]
        rw [hsum_mul, hlen_eq] at h1
        exact h1
      have htGood_cnt : (tGood.length : ℝ) * δ ≤ 2 := by
        have h1 : (tGood.length : ℝ) * δ ≤ tourDemand I' tGood := by
          rw [tourDemand_eq]
          have heach : ∀ k ∈ tGood, δ ≤ I'.demandNat k := fun k hk => by
            obtain ⟨b, rfl, _⟩ := (htGood_mem k).mp hk
            rw [hB_dem_eq b]; exact hB_ge_δ b
          have hsum := List.sum_le_sum heach
          simpa [List.sum_replicate, smul_eq_mul] using hsum
        have h2 : tourDemand I' tGood ≤ 1 + 2 * δ := by
          have hbig_nn := tourDemand_nonneg I' tBig
          have hsplit_d :
              tourDemand I' (tTilde a) = tourDemand I' tBig + tourDemand I' tGood := by
            rw [tourDemand_eq, tourDemand_eq, tourDemand_eq,
              ← (ht_split.map I'.demandNat).sum_eq, List.map_append, List.sum_append]
          linarith
        linarith
      have hmul_conn : (tGood.length : ℝ) * (δ ^ 2 * Dmin / 2) ≤ ε * tourCost I (tourA a) := by
        have h2Dmin : 2 * Dmin ≤ tourCost I (tourA a) := by
          have hneA := hOPT.1.nonempty_tours (tourA a) (List.getElem_mem a.2)
          cases hta : tourA a with
          | nil => exact absurd hta hneA
          | cons u us =>
            have hu_mem : u ∈ OPT[a.1]'a.2 := show u ∈ tourA a from hta ▸ List.mem_cons_self
            have hu_lt : u < I.n := hOPT.1.mem_lt (List.getElem_mem a.2) hu_mem
            have h1 : 2 * dist (I.posNat u) I.depot ≤ tourCost I (u :: us) := by
              rw [tourCost_eq]
              exact two_mul_dist_le_tourCostPoints (List.mem_map_of_mem List.mem_cons_self)
            have h2 : Dmin ≤ dist (I.posNat u) I.depot := by
              rw [I.posNat_of_lt hu_lt]
              have hle := I.minDist_le hIpos ⟨u, hu_lt⟩; rwa [CVRPInstance.depotDist_eq] at hle
            linarith
        have hstep1 : (tGood.length : ℝ) * (δ ^ 2 * Dmin / 2) =
            ((tGood.length : ℝ) * δ) * (δ * Dmin / 2) := by ring
        have hstep2 : ((tGood.length : ℝ) * δ) * (δ * Dmin / 2) ≤ 2 * (δ * Dmin / 2) :=
          mul_le_mul_of_nonneg_right htGood_cnt (by positivity)
        have hstep3 : 2 * (δ * Dmin / 2) = (δ / 2) * (2 * Dmin) := by ring
        have hstep4 : (δ / 2) * (2 * Dmin) ≤ ε * tourCost I (tourA a) :=
          mul_le_mul (by linarith) h2Dmin (by positivity) hε0.le
        linarith
      rw [tourCost_eq, tourCostPoints_eq_walkCostPoints (by simp [hnil]), hI'_dep]
      rw [hfl_pts, hfst_pts] at hwalk
      linarith
  exact ⟨hbig_le1, hdem_tTilde, hcost_tTilde⟩

/-- Phase 2 of `lem_coarse`: trim each Phase-1 tour `tTilde a` via `greedyPrefix`, producing
feasible tours `S_kept` (cost `≤ (1 + ε) * opt I`) and dropped good-cluster indices `R` with
weighted radial sum `≤ 8 * ε * ((1 + ε) * opt I)`. -/
private theorem lem_coarse_trim {I I' : CVRPInstance} (hdep : I'.depot = I.depot)
    {ε δ : ℝ} (hδ0 : 0 < δ) (hδ_le_ε : δ ≤ ε) (hε0 : 0 < ε)
    {OPT : CVRPSolution} (hOPT : IsOptimal I OPT)
    {bigLen : ℕ} {goodIdxs : List ℕ}
    (hgood_nd : goodIdxs.Nodup)
    (hgood_ge : ∀ k ∈ goodIdxs, bigLen ≤ k)
    (hgood_dem : ∀ k ∈ goodIdxs, I'.demandNat k < 2 * δ)
    (tTilde : Fin OPT.length → List ℕ)
    (hPhase1_perm :
      ((List.finRange OPT.length).map tTilde).flatten.Perm (List.range bigLen ++ goodIdxs))
    (hPhase1_props : ∀ a : Fin OPT.length,
      tourDemand I' ((tTilde a).filter fun k => decide (k < bigLen)) ≤ 1 ∧
      tourDemand I' (tTilde a) ≤ 1 + 2 * δ ∧
      tourCost I' (tTilde a) ≤ (1 + ε) * tourCost I (OPT[a.1]'a.2)) :
    ∃ (S_kept : CVRPSolution) (R : List ℕ),
      (∀ t ∈ S_kept, t ≠ [] ∧ tourDemand I' t ≤ 1) ∧
      (S_kept.flatten ++ R).Perm (List.range bigLen ++ goodIdxs) ∧
      solCost I' S_kept ≤ (1 + ε) * opt I ∧
      (∀ k ∈ R, k ∈ goodIdxs) ∧
      (R.map fun k => 4 * dist (I'.posNat k) I.depot * I'.demandNat k).sum ≤
        8 * ε * ((1 + ε) * opt I) := by
  classical
  let A := Fin OPT.length
  let trimPair (a : A) : List ℕ × List ℕ :=
    let t := tTilde a
    let tBig := t.filter fun k => decide (k < bigLen)
    let tGood := t.filter fun k => decide (bigLen ≤ k)
    let gSplit := greedyPrefix I'.demandNat (1 - tourDemand I' tBig) tGood
    let kept := t.filter fun k => decide (k < bigLen ∨ k ∈ gSplit.1)
    (kept, gSplit.2)
  have hnd_all : ((List.finRange OPT.length).map tTilde).flatten.Nodup :=
    hPhase1_perm.nodup_iff.mpr (by
      refine List.nodup_append.mpr ⟨List.nodup_range, hgood_nd, ?_⟩
      exact List.disjoint_iff_ne.mp (List.disjoint_left.mpr fun k h1 h2 => by
        have hk1 : k < bigLen := List.mem_range.mp h1
        have hk2 : bigLen ≤ k := hgood_ge k h2
        omega))
  have htrim_props : ∀ a : A,
      let p := trimPair a
      (p.1 ++ p.2).Perm (tTilde a) ∧
      tourDemand I' p.1 ≤ 1 ∧
      tourCost I' p.1 ≤ tourCost I' (tTilde a) ∧
      tourDemand I' p.2 ≤ 4 * δ ∧
      (∀ k ∈ p.2, k ∈ goodIdxs ∧ 2 * dist (I'.posNat k) I.depot ≤ tourCost I' (tTilde a)) := by
    intro a
    dsimp only [trimPair]
    set t := tTilde a
    set tBig := t.filter fun k => decide (k < bigLen)
    set tGood := t.filter fun k => decide (bigLen ≤ k)
    have hP1 := hPhase1_props a
    have hP1_big : tourDemand I' tBig ≤ 1 := hP1.1
    have hP1_tot : tourDemand I' t ≤ 1 + 2 * δ := hP1.2.1
    have hcap_nn : 0 ≤ 1 - tourDemand I' tBig := by linarith
    obtain ⟨hg_app, hg_le, hg_max⟩ :=
      greedyPrefix_spec I'.demandNat tGood (1 - tourDemand I' tBig) hcap_nn
    set g1 := (greedyPrefix I'.demandNat (1 - tourDemand I' tBig) tGood).1
    set g2 := (greedyPrefix I'.demandNat (1 - tourDemand I' tBig) tGood).2
    set kept := t.filter fun k => decide (k < bigLen ∨ k ∈ g1)
    have ht_nd : t.Nodup :=
      (List.nodup_flatten.mp hnd_all).1 _ (List.mem_map_of_mem (List.mem_finRange a))
    have htGood_nd : tGood.Nodup := ht_nd.filter _
    have hg_disj : List.Disjoint g1 g2 := by
      rw [← hg_app, List.nodup_append] at htGood_nd
      exact List.disjoint_iff_ne.mpr htGood_nd.2.2
    have hperm_kd : (kept ++ g2).Perm t := by
      have hnot : t.filter (fun k => !decide (k < bigLen ∨ k ∈ g1)) = g2 := by
        have h1 : t.filter (fun k => !decide (k < bigLen ∨ k ∈ g1)) =
            tGood.filter fun k => decide (k ∉ g1) := by
          dsimp only [tGood]
          rw [List.filter_filter]
          refine List.filter_congr fun k _ => ?_
          by_cases hlt : k < bigLen <;> by_cases hm : k ∈ g1
          · simp [hlt, hm, Nat.not_le.mpr hlt]
          · simp [hlt, hm, Nat.not_le.mpr hlt]
          · simp [hlt, hm, Nat.le_of_not_lt hlt]
          · simp [hlt, hm, Nat.le_of_not_lt hlt]
        rw [h1, ← hg_app, List.filter_append]
        have h0 : g1.filter (fun k => decide (k ∉ g1)) = [] := by
          rw [List.filter_eq_nil_iff]; intro k hk; simp [hk]
        have hall : g2.filter (fun k => decide (k ∉ g1)) = g2 := by
          rw [List.filter_eq_self]; intro k hk
          exact decide_eq_true fun h => List.disjoint_right.mp hg_disj hk h
        rw [h0, List.nil_append, hall]
      have hsp := perm_filter_sublist_split (fun k => decide (k < bigLen ∨ k ∈ g1)) t
      rwa [hnot] at hsp
    have hkept_perm : kept.Perm (tBig ++ g1) := by
      have ht_sp : (tBig ++ tGood).Perm t := by
        have h := perm_filter_sublist_split (fun k => decide (k < bigLen)) t
        have hgeq : t.filter (fun k => !decide (k < bigLen)) = tGood :=
          List.filter_congr fun k _ => by
            by_cases hk : k < bigLen
            · simp [hk, Nat.not_le.mpr hk]
            · simp [hk, Nat.le_of_not_lt hk]
        rwa [hgeq] at h
      have h1 : (kept ++ g2).Perm ((tBig ++ g1) ++ g2) := by
        rw [List.append_assoc, hg_app]
        exact hperm_kd.trans ht_sp.symm
      exact (List.perm_append_right_iff g2).mp h1
    have hkept_dem : tourDemand I' kept = tourDemand I' tBig + (g1.map I'.demandNat).sum := by
      rw [tourDemand_eq, tourDemand_eq, (hkept_perm.map I'.demandNat).sum_eq, List.map_append,
        List.sum_append]
    have hkept_le1 : tourDemand I' kept ≤ 1 := by linarith
    have hkept_cost : tourCost I' kept ≤ tourCost I' t := by
      rw [tourCost_eq, tourCost_eq]
      exact tourCostPoints_sublist_le ((List.filter_sublist).map I'.posNat)
    have hdrop_mem : ∀ k ∈ g2,
        k ∈ goodIdxs ∧ 2 * dist (I'.posNat k) I.depot ≤ tourCost I' t := by
      intro k hk
      have hk_tGood : k ∈ tGood := hg_app ▸ List.mem_append_right g1 hk
      have hk_t : k ∈ t := (List.mem_filter.mp hk_tGood).1
      have hk_ge : bigLen ≤ k := of_decide_eq_true (List.mem_filter.mp hk_tGood).2
      have hk_flat : k ∈ ((List.finRange OPT.length).map tTilde).flatten :=
        List.mem_flatten.mpr ⟨t, List.mem_map_of_mem (List.mem_finRange a), hk_t⟩
      have hk_bg : k ∈ List.range bigLen ++ goodIdxs := hPhase1_perm.subset hk_flat
      have hk_good : k ∈ goodIdxs := by
        rcases List.mem_append.mp hk_bg with hb | hg
        · have : k < bigLen := List.mem_range.mp hb; omega
        · exact hg
      have hdist_le : 2 * dist (I'.posNat k) I.depot ≤ tourCost I' t := by
        rw [tourCost_eq, hdep]
        exact two_mul_dist_le_tourCostPoints (List.mem_map_of_mem hk_t)
      exact ⟨hk_good, hdist_le⟩
    have hdrop_le4δ : tourDemand I' g2 ≤ 4 * δ := by
      cases hg2_eq : g2 with
      | nil => rw [tourDemand_eq, List.map_nil, List.sum_nil]; positivity
      | cons k0 ks =>
        have hgt := hg_max k0 ks hg2_eq
        have hk0_lt : I'.demandNat k0 < 2 * δ :=
          hgood_dem k0 (hdrop_mem k0 (hg2_eq ▸ List.mem_cons_self)).1
        have htot_eq : tourDemand I' kept + tourDemand I' (k0 :: ks) = tourDemand I' t := by
          rw [← hg2_eq, tourDemand_eq, tourDemand_eq, tourDemand_eq,
            ← (hperm_kd.map I'.demandNat).sum_eq, List.map_append, List.sum_append]
        linarith
    exact ⟨hperm_kd, hkept_le1, hkept_cost, hdrop_le4δ, hdrop_mem⟩
  let S_kept : CVRPSolution :=
    ((List.finRange OPT.length).map fun a => (trimPair a).1).filter fun t => decide (t ≠ [])
  let R : List ℕ := ((List.finRange OPT.length).map fun a => (trimPair a).2).flatten
  have hsum_tT : ((List.finRange OPT.length).map fun a => tourCost I' (tTilde a)).sum ≤
      (1 + ε) * opt I := by
    have h1 : ((List.finRange OPT.length).map fun a => tourCost I' (tTilde a)).sum ≤
        ((List.finRange OPT.length).map fun a =>
          ((1 : ℝ) + ε) * tourCost I (OPT[a.1]'a.2)).sum :=
      List.sum_le_sum fun a _ => (hPhase1_props a).2.2
    have h2 : ((List.finRange OPT.length).map fun a =>
          ((1 : ℝ) + ε) * tourCost I (OPT[a.1]'a.2)).sum =
        ((1 : ℝ) + ε) * opt I := by
      rw [← hOPT.2, solCost_eq, sum_map_const_mul]
      congr 1
      have hOPT_map := map_finRange_getElem OPT
      conv_rhs => rw [← hOPT_map, List.map_map]
      rfl
    linarith
  refine ⟨S_kept, R, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have h1 := List.mem_filter.mp ht
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp h1.1
    exact ⟨of_decide_eq_true h1.2, (htrim_props a).2.1⟩
  · have hfl_kept : S_kept.flatten =
        ((List.finRange OPT.length).map fun a => (trimPair a).1).flatten :=
      filter_nonempty_flatten _
    rw [hfl_kept]
    have hpair : ∀ L : List A,
        ((L.map fun a => (trimPair a).1).flatten ++
          (L.map fun a => (trimPair a).2).flatten).Perm
          (L.map tTilde).flatten := by
      intro L; induction L with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.flatten_cons]
        have h1 : (((trimPair a).1 ++ (as.map fun b => (trimPair b).1).flatten) ++
            ((trimPair a).2 ++ (as.map fun b => (trimPair b).2).flatten)).Perm
            (((trimPair a).1 ++ (trimPair a).2) ++
              ((as.map fun b => (trimPair b).1).flatten ++
                (as.map fun b => (trimPair b).2).flatten)) := by
          simp only [List.append_assoc]
          exact List.Perm.append_left _ (List.perm_append_comm_assoc _ _ _)
        exact h1.trans ((htrim_props a).1.append ih)
    exact (hpair (List.finRange OPT.length)).trans hPhase1_perm
  · have hsub : S_kept.Sublist ((List.finRange OPT.length).map fun a => (trimPair a).1) :=
      List.filter_sublist
    have h1 : solCost I' S_kept ≤
        (((List.finRange OPT.length).map fun a => (trimPair a).1).map (tourCost I')).sum := by
      rw [solCost_eq]
      exact List.Sublist.sum_le_sum (hsub.map (tourCost I')) fun r hr => by
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp hr; exact tourCost_nonneg I' t
    rw [List.map_map] at h1
    change solCost I' S_kept ≤
      ((List.finRange OPT.length).map fun a => tourCost I' (trimPair a).1).sum at h1
    have h2 : ((List.finRange OPT.length).map fun a => tourCost I' (trimPair a).1).sum ≤
        ((List.finRange OPT.length).map fun a => tourCost I' (tTilde a)).sum :=
      List.sum_le_sum fun a _ => (htrim_props a).2.2.1
    linarith
  · intro k hk
    obtain ⟨l, hl, hkl⟩ := List.mem_flatten.mp hk
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hl
    exact ((htrim_props a).2.2.2.2 k hkl).1
  · dsimp only [R]
    rw [List.map_flatten, List.sum_flatten, List.map_map, List.map_map]
    change ((List.finRange OPT.length).map fun a =>
      (((trimPair a).2).map fun k => 4 * dist (I'.posNat k) I.depot * I'.demandNat k).sum).sum ≤ _
    have heach_a : ∀ a : A,
        (((trimPair a).2).map fun k => 4 * dist (I'.posNat k) I.depot * I'.demandNat k).sum ≤
          8 * ε * tourCost I' (tTilde a) := by
      intro a
      have hp := htrim_props a
      have h1 :
          (((trimPair a).2).map fun k => 4 * dist (I'.posNat k) I.depot * I'.demandNat k).sum ≤
          (((trimPair a).2).map fun k => 2 * tourCost I' (tTilde a) * I'.demandNat k).sum :=
        List.sum_le_sum fun k hk => by
          have hd := (hp.2.2.2.2 k hk).2
          have hnn := I'.demandNat_nonneg k
          nlinarith
      rw [sum_map_const_mul, ← tourDemand_eq] at h1
      have h2 : 2 * tourCost I' (tTilde a) * tourDemand I' (trimPair a).2 ≤
          2 * tourCost I' (tTilde a) * (4 * ε) :=
        mul_le_mul_of_nonneg_left (hp.2.2.2.1.trans (by linarith))
          (mul_nonneg zero_le_two (tourCost_nonneg I' (tTilde a)))
      linarith
    have hsum_A :
        ((List.finRange OPT.length).map fun a =>
          (((trimPair a).2).map fun k => 4 * dist (I'.posNat k) I.depot * I'.demandNat k).sum).sum ≤
        ((List.finRange OPT.length).map fun a => 8 * ε * tourCost I' (tTilde a)).sum :=
      List.sum_le_sum fun a _ => heach_a a
    rw [sum_map_const_mul] at hsum_A
    exact hsum_A.trans (mul_le_mul_of_nonneg_left hsum_tT (by positivity))

/-- Phase 3 of `lem_coarse`: order `R` by polar grid centers and apply `lem_rad` to route `R`
within cost `29 * ε * opt I + ∑_{k ∈ R} 4 * dist(pos k, depot) * demand k`. -/
private theorem lem_coarse_route_R {I I' : CVRPInstance} (hdep : I'.depot = I.depot)
    {ε Dmax : ℝ} (hDmax_nn : 0 ≤ Dmax)
    (rp : RatPolarParams) (depQ : RatPoint) (dminHat : ℚ)
    (hcard_opt : (rp.allIdxs.length : ℝ) * (2 * Dmax) ≤ 25 * ε * opt I)
    (R : List ℕ)
    (hR_spec : ∀ k ∈ R, k < I'.n ∧
      ∃ ij ∈ rp.allIdxs, I'.posNat k = ratPointToPlane (rp.ratCenter depQ dminHat ij.1 ij.2) ∧
      dist (I'.posNat k) I.depot ≤ (9 / 8 : ℝ) * Dmax) :
    ∃ S_R' : CVRPSolution,
      (∀ t ∈ S_R', t ≠ [] ∧ tourDemand I' t ≤ 1) ∧
      S_R'.flatten.Perm R ∧
      solCost I' S_R' ≤
        29 * ε * opt I +
          (R.map fun k => 4 * dist (I'.posNat k) I.depot * I'.demandNat k).sum := by
  classical
  let cellOf (k : ℕ) : ℕ × ℕ :=
    if h : k ∈ R then (hR_spec k h).2.choose else (0, 0)
  let R_ord : List ℕ := rp.allIdxs.flatMap fun ij => R.filter fun k => decide (cellOf k = ij)
  have hR_ord_perm : R_ord.Perm R :=
    nodup_flatMap_range_filter rp.allIdxs R cellOf (allIdxs_nodup rp) fun k hk => by
      dsimp only [cellOf]; simp only [hk, ↓reduceDIte]; exact (hR_spec k hk).2.choose_spec.1
  have hR_ord_cost : tourCost I' R_ord ≤ 29 * ε * opt I := by
    have hgen : ∀ L : List (ℕ × ℕ),
        (∀ ij ∈ L, ∀ k ∈ R.filter (fun k => decide (cellOf k = ij)),
          I'.posNat k = ratPointToPlane (rp.ratCenter depQ dminHat ij.1 ij.2) ∧
          dist (I'.posNat k) I.depot ≤ (9 / 8 : ℝ) * Dmax) →
        tourCost I' (L.flatMap fun ij => R.filter fun k => decide (cellOf k = ij)) ≤
          (L.length : ℝ) * ((9 / 8 : ℝ) * (2 * Dmax)) := by
      intro L hL; induction L with
      | nil => simp [tourCost_nil]
      | cons ij ijs ih =>
        rw [List.flatMap_cons, tourCost_eq, List.map_append]
        have h1 := tourCostPoints_append_le I'.depot
          ((R.filter fun k => decide (cellOf k = ij)).map I'.posNat)
          ((ijs.flatMap fun ij' => R.filter fun k => decide (cellOf k = ij')).map I'.posNat)
        rw [← tourCost_eq, ← tourCost_eq] at h1
        have hih := ih fun p hp => hL p (List.mem_cons_of_mem _ hp)
        have hgrp : tourCost I' (R.filter fun k => decide (cellOf k = ij)) ≤
            (9 / 8 : ℝ) * (2 * Dmax) := by
          cases hfe : R.filter (fun k => decide (cellOf k = ij)) with
          | nil => rw [tourCost_nil]; linarith
          | cons k0 ks =>
            have hk0 := hL ij List.mem_cons_self k0 (hfe ▸ List.mem_cons_self)
            rw [tourCost_eq, hdep]
            have hconst := tourCostPoints_const_le I.depot (I'.posNat k0)
              ((k0 :: ks).map I'.posNat) fun p hp => by
                obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
                have hkk := hL ij List.mem_cons_self k (hfe ▸ hk)
                rw [hkk.1, hk0.1]
            linarith [hk0.2]
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        linarith
    have hcell_ok : ∀ ij ∈ rp.allIdxs, ∀ k ∈ R.filter (fun k => decide (cellOf k = ij)),
        I'.posNat k = ratPointToPlane (rp.ratCenter depQ dminHat ij.1 ij.2) ∧
        dist (I'.posNat k) I.depot ≤ (9 / 8 : ℝ) * Dmax := by
      intro ij _ k hk
      have hkf := List.mem_filter.mp hk
      have hceq : cellOf k = ij := of_decide_eq_true hkf.2
      have hsp := (hR_spec k hkf.1).2.choose_spec
      have hcho : (hR_spec k hkf.1).2.choose = ij := by
        dsimp only [cellOf] at hceq; simp only [hkf.1, ↓reduceDIte] at hceq; exact hceq
      exact hcho ▸ hsp.2
    have h1 := hgen rp.allIdxs hcell_ok
    have hmul : (rp.allIdxs.length : ℝ) * ((9 / 8 : ℝ) * (2 * Dmax)) =
        (9 / 8 : ℝ) * ((rp.allIdxs.length : ℝ) * (2 * Dmax)) := by ring
    nlinarith
  let R_fin : List (Fin I'.n) := R_ord.pmap (fun k (hk : k < I'.n) => ⟨k, hk⟩)
    fun k hk => (hR_spec k (hR_ord_perm.subset hk)).1
  have hR_fin_len : R_fin.length = R_ord.length := List.length_pmap
  have hR_fin_val : ∀ j (hj : j < R_fin.length), (R_fin[j]'hj).1 = R_ord[j]'(hR_fin_len ▸ hj) := by
    intro j hj; simp [R_fin]
  let I_R := I'.subinstance R_fin
  obtain ⟨S_R, hS_R_feas, hS_R_cost⟩ :=
    lem_rad I_R (t_TSP := List.range I_R.n) (List.Perm.refl _)
  let S_R' : CVRPSolution := S_R.map fun t => t.map fun j => R_ord.getD j 0
  have hI_R_pos : ∀ j (hj : j < I_R.n), I_R.posNat j = I'.posNat (R_ord.getD j 0) := fun j hj => by
    have hj_ord : j < R_ord.length := hR_fin_len ▸ hj
    rw [I_R.posNat_of_lt hj, getD_of_lt _ _ hj_ord]
    change I'.pos (R_fin[j]'hj) = I'.posNat (R_ord[j]'hj_ord)
    have hval := hR_fin_val j hj
    have hlt : R_ord[j]'hj_ord < I'.n := hval ▸ (R_fin[j]'hj).2
    rw [I'.posNat_of_lt hlt]
    congr 1; exact Fin.ext hval
  have hI_R_dem : ∀ j (hj : j < I_R.n), I_R.demandNat j = I'.demandNat (R_ord.getD j 0) := by
    intro j hj
    have hj_ord : j < R_ord.length := hR_fin_len ▸ hj
    rw [I_R.demandNat_of_lt hj, getD_of_lt _ _ hj_ord]
    change I'.demand (R_fin[j]'hj) = I'.demandNat (R_ord[j]'hj_ord)
    have hval := hR_fin_val j hj
    have hlt : R_ord[j]'hj_ord < I'.n := hval ▸ (R_fin[j]'hj).2
    rw [I'.demandNat_of_lt hlt]
    congr 1; exact Fin.ext hval
  have hS_R'_cost_eq : solCost I' S_R' = solCost I_R S_R := by
    rw [solCost_eq, solCost_eq]; dsimp only [S_R']; rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    simp only [Function.comp_apply, tourCost_eq, List.map_map]
    change tourCostPoints I'.depot (t.map (I'.posNat ∘ fun j => R_ord.getD j 0)) =
      tourCostPoints I'.depot (t.map I_R.posNat)
    congr 1
    refine List.map_congr_left fun j hj => (hI_R_pos j (hS_R_feas.mem_lt ht hj)).symm
  have hTSP_cost_eq : tourCost I_R (List.range I_R.n) = tourCost I' R_ord := by
    rw [tourCost_eq, tourCost_eq]
    change tourCostPoints I'.depot ((List.range I_R.n).map I_R.posNat) =
      tourCostPoints I'.depot (R_ord.map I'.posNat)
    congr 1
    refine List.ext_getElem (by simp [I_R, hR_fin_len]) fun j hj1 _ => by
      simp only [List.getElem_map, List.getElem_range]
      have hj : j < I_R.n := by simpa using hj1
      rw [hI_R_pos j hj, getD_of_lt _ _ (hR_fin_len ▸ hj)]
  have hsum_eq : (∑ v : Fin I_R.n, 4 * I_R.depotDist v * I_R.demand v) =
      (R.map fun k => 4 * dist (I'.posNat k) I.depot * I'.demandNat k).sum := by
    rw [← (hR_ord_perm.map fun k => 4 * dist (I'.posNat k) I.depot * I'.demandNat k).sum_eq]
    have h1 : (R_ord.map fun k => 4 * dist (I'.posNat k) I.depot * I'.demandNat k) =
        (List.range I_R.n).map fun j => 4 * dist (I_R.posNat j) I.depot * I_R.demandNat j := by
      refine List.ext_getElem (by simp [I_R, hR_fin_len])
        fun j _ hj2 => by
          have hj : j < I_R.n := by simpa using hj2
          simp only [List.getElem_map, List.getElem_range]
          rw [hI_R_pos j hj, hI_R_dem j hj, getD_of_lt _ _ (hR_fin_len ▸ hj)]
    rw [h1, sum_range_eq_fin]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [I_R.posNat_of_lt v.2, I_R.demandNat_of_lt v.2, CVRPInstance.depotDist_eq]
    change 4 * dist (I_R.pos v) I'.depot * I_R.demand v =
      4 * dist (I_R.pos v) I.depot * I_R.demand v
    rw [hdep]
  refine ⟨S_R', ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp ht
    refine ⟨by simp [hS_R_feas.nonempty_tours t0 ht0], ?_⟩
    have hcap0 := hS_R_feas.cap t0 ht0
    rw [tourDemand_eq] at hcap0 ⊢
    rw [List.map_map]
    have hcongr : t0.map (I'.demandNat ∘ fun j => R_ord.getD j 0) = t0.map I_R.demandNat :=
      List.map_congr_left fun j hj => (hI_R_dem j (hS_R_feas.mem_lt ht0 hj)).symm
    rwa [hcongr]
  · have h1 : S_R'.flatten = S_R.flatten.map fun j => R_ord.getD j 0 := by
      dsimp only [S_R']; rw [List.map_flatten]
    have h2 : (List.range I_R.n).map (fun j => R_ord.getD j 0) = R_ord := by
      refine List.ext_getElem (by simp [I_R, hR_fin_len])
        fun j _ hj2 => by
          simp only [List.getElem_map, List.getElem_range]
          exact getD_of_lt _ _ hj2
    rw [h1]
    exact ((hS_R_feas.covers_exact.map _).trans (by rw [h2])).trans hR_ord_perm
  · rw [hS_R'_cost_eq]
    rw [hTSP_cost_eq, hsum_eq] at hS_R_cost
    linarith

/-- **Lemma 13 (`lem:coarse`, `main.tex:538-595`)**:
For `0 < ε ≤ 1 / 2`, under `HasBoundedDistance ε` and `OPT.length ≥ gammaThreshold ε`, the
optimal cost of the coarse instance `I'` satisfies `opt I' ≤ (1 + 187 * ε) * opt I`. -/
theorem lem_coarse {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    {algTSP : RatCVRPInput → CVRPSolution}
    (halgTSP : ∀ (y : RatCVRPInput) (hy : y.ValidNonneg),
      (y.toInstance hy).totalDemand ≤ 1 →
      Feasible (y.toInstance hy) (algTSP y) ∧
        (algTSP y).length ≤ 1 ∧
        solCost (y.toInstance hy) (algTSP y) ≤
          (1 + (1 : ℝ) / (Nat.ceil (1 / ε) : ℝ)) * opt (y.toInstance hy))
    (x : RatCVRPInput) (hx : x.ValidNonneg) (hpos : 0 < x.2.length)
    (hbd : HasBoundedDistance ε (x.toInstance hx))
    {OPT : CVRPSolution} (hOPT : IsOptimal (x.toInstance hx) OPT)
    (hGamma : gammaThreshold ε ≤ (OPT.length : ℝ))
    (hx' : (manyToursCoarseInput
      (RatPolarParams.ofEpsC ((1 : ℝ) / (Nat.ceil (1 / ε) : ℝ)) (boundedDistConst ε))
      (Nat.ceil (1 / ε)) algTSP x
      (ratSqrtApprox
        (RatPolarParams.ofEpsC ((1 : ℝ) / (Nat.ceil (1 / ε) : ℝ)) (boundedDistConst ε)).sqrtPrec
        (minRatSqDist x))
      (demandCommonDen x)).ValidNonneg) :
    let qDen : ℕ := Nat.ceil (1 / ε)
    let rp := RatPolarParams.ofEpsC ((1 : ℝ) / (qDen : ℝ)) (boundedDistConst ε)
    let dminHat := ratSqrtApprox rp.sqrtPrec (minRatSqDist x)
    let D := demandCommonDen x
    opt ((manyToursCoarseInput rp qDen algTSP x dminHat D).toInstance hx') ≤
      (1 + 187 * ε) * opt (x.toInstance hx) := by
  classical
  intro qDen rp dminHat D
  set I := x.toInstance hx
  have hIpos : 0 < I.n := hpos
  set δ : ℝ := (1 : ℝ) / (qDen : ℝ)
  set Dmin := I.minDist hIpos
  set Dmax := I.maxDist hIpos
  have hqDen_ge : 1 / ε ≤ (qDen : ℝ) := Nat.le_ceil (1 / ε)
  have hqDen_pos : 0 < qDen := Nat.ceil_pos.mpr (by positivity)
  have hqDenR_pos : (0 : ℝ) < (qDen : ℝ) := by exact_mod_cast hqDen_pos
  have hδ0 : 0 < δ := div_pos one_pos hqDenR_pos
  have hδ_le_ε : δ ≤ ε := by
    dsimp only [δ]; rw [div_le_iff₀ hqDenR_pos]
    rw [div_le_iff₀ hε0] at hqDen_ge; linarith
  obtain ⟨hDmin, _⟩ := hbd hIpos
  have hDmax_nn : 0 ≤ Dmax := hDmin.le.trans (I.minDist_le_maxDist hIpos)
  set smallTagged := manyToursSmallTagged rp qDen x dminHat D
  set bigItems := (x.2.zipIdx.filter fun e => decide ((1 : ℚ) / (qDen : ℚ) ≤ e.1.2)).map
    fun e => (e.1, [e.2])
  set clusterItems := rp.allIdxs.flatMap (cellClusters rp qDen algTSP x dminHat D smallTagged)
  set items := manyToursItems rp qDen algTSP x dminHat D
  have hitems_eq : items = bigItems ++ clusterItems := rfl
  have hitems_len : items.length = bigItems.length + clusterItems.length := by
    rw [hitems_eq, List.length_append]
  set x' := manyToursCoarseInput rp qDen algTSP x dminHat D
  set I' := x'.toInstance hx'
  have hI'_n : I'.n = items.length := List.length_map _
  have hI'_dep : I'.depot = I.depot := rfl
  have hI'_pos : ∀ k (hk : k < items.length), I'.posNat k = ratPointToPlane (items[k]'hk).1.1 := by
    intro k hk
    have hk' : k < I'.n := hI'_n ▸ hk
    rw [I'.posNat_of_lt hk']
    change ratPointToPlane (x'.2[k]'hk').1 = _
    simp [x', manyToursCoarseInput_eq, items]
  have hI'_dem : ∀ k (hk : k < items.length), I'.demandNat k = ((items[k]'hk).1.2 : ℝ) := by
    intro k hk
    have hk' : k < I'.n := hI'_n ▸ hk
    rw [I'.demandNat_of_lt hk']
    change ((x'.2[k]'hk').2 : ℝ) = _
    simp [x', manyToursCoarseInput_eq, items]
  have hcluster_item_spec := clusterItem_spec hε0 hε1 halgTSP x hx hpos hbd
  have hbad_card := badCluster_card_le hε0 halgTSP x hx
  have hcard_opt : (rp.allIdxs.length : ℝ) * (2 * Dmax) ≤ 25 * ε * opt I :=
    ratPolar_card_mul_two_Dmax_le hε0 hε1 hbd hIpos hOPT hGamma
  have hopt_nn : 0 ≤ opt I := opt_nonneg I
  let bigIdxs : List ℕ := List.range bigItems.length
  let goodIdxs : List ℕ := (List.range items.length).filter fun k =>
    decide (bigItems.length ≤ k ∧ δ ≤ ((items.getD k (((0, 0), 0), [])).2.map I.demandNat).sum)
  let badIdxs : List ℕ := (List.range items.length).filter fun k =>
    decide (bigItems.length ≤ k ∧ ((items.getD k (((0, 0), 0), [])).2.map I.demandNat).sum < δ)
  have hpart_all : (bigIdxs ++ goodIdxs ++ badIdxs).Perm (List.range items.length) :=
    coarse_items_partition_indices (I := I) (δ := δ) bigItems clusterItems
  have hcl_mem : ∀ k (hk_lt : k < items.length), bigItems.length ≤ k →
      items[k]'hk_lt ∈ clusterItems := fun k hk_lt hk_ge => by
    have hlt : k - bigItems.length < clusterItems.length := by omega
    have hget : items[k]'hk_lt = clusterItems[k - bigItems.length]'hlt := by
      simp only [hitems_eq, List.getElem_append_right hk_ge]
    rw [hget]
    exact List.getElem_mem hlt
  have hgood_props : ∀ k ∈ goodIdxs, bigItems.length ≤ k ∧ k < items.length ∧
      I'.demandNat k < 2 * δ ∧
      ∃ ij ∈ rp.allIdxs, I'.posNat k = ratPointToPlane (rp.ratCenter x.1 dminHat ij.1 ij.2) ∧
        dist (I'.posNat k) I.depot ≤ (9 / 8 : ℝ) * Dmax := by
    intro k hk
    have hf := List.mem_filter.mp hk
    have hk_lt : k < items.length := List.mem_range.mp hf.1
    obtain ⟨hk_ge, hk_dem_ge⟩ := of_decide_eq_true hf.2
    rw [getD_of_lt _ _ hk_lt] at hk_dem_ge
    obtain ⟨⟨ij, hij, hcent⟩, _, hdep, hlt2δ, heq_dem⟩ :=
      hcluster_item_spec _ (hcl_mem k hk_lt hk_ge)
    refine ⟨hk_ge, hk_lt, ?_, ij, hij, ?_, ?_⟩
    · rw [hI'_dem k hk_lt, heq_dem hk_dem_ge]; exact hlt2δ
    · rw [hI'_pos k hk_lt, hcent]
    · rw [hI'_pos k hk_lt]; exact hdep
  obtain ⟨tTilde, hP1_perm, hP1_props⟩ :=
    lem_coarse_phase1 hε0 hε1 halgTSP x hx hpos hbd hOPT hx'
  obtain ⟨S_kept, R, hS_kept_feas, hS_kept_perm, hS_kept_cost, hR_good, hrad_sum_le⟩ :=
    lem_coarse_trim hI'_dep hδ0 hδ_le_ε hε0 hOPT (List.nodup_range.filter _)
      (fun k hk => (hgood_props k hk).1) (fun k hk => (hgood_props k hk).2.2.1)
      tTilde hP1_perm hP1_props
  obtain ⟨S_R', hS_R'_feas, hS_R'_perm, hS_R'_cost⟩ :=
    lem_coarse_route_R hI'_dep hDmax_nn rp x.1 dminHat hcard_opt R fun k hk =>
      ⟨hI'_n ▸ (hgood_props k (hR_good k hk)).2.1, (hgood_props k (hR_good k hk)).2.2.2⟩
  let S_bad : CVRPSolution := badIdxs.map fun k => [k]
  have hS_bad_cost : solCost I' S_bad ≤ 29 * ε * opt I := by
    rw [solCost_eq]
    dsimp only [S_bad]; rw [List.map_map]
    change (badIdxs.map fun k => tourCost I' [k]).sum ≤ 29 * ε * opt I
    have heach : ∀ k ∈ badIdxs, tourCost I' [k] ≤ (9 / 8 : ℝ) * (2 * Dmax) := fun k hk => by
      have hf := List.mem_filter.mp hk
      have hk_lt : k < items.length := List.mem_range.mp hf.1
      have hk_ge : bigItems.length ≤ k := (of_decide_eq_true hf.2).1
      have hd := (hcluster_item_spec _ (hcl_mem k hk_lt hk_ge)).2.2.1
      rw [tourCost_singleton, hI'_pos k hk_lt, hI'_dep]
      linarith
    have h1 : (badIdxs.map fun k => tourCost I' [k]).sum ≤
        (badIdxs.length : ℝ) * ((9 / 8 : ℝ) * (2 * Dmax)) := by
      have hsum := List.sum_le_sum heach
      simpa [List.sum_replicate, smul_eq_mul] using hsum
    have hcardR : (badIdxs.length : ℝ) ≤ (rp.allIdxs.length : ℝ) := by exact_mod_cast hbad_card
    have h2 : (badIdxs.length : ℝ) * (2 * Dmax) ≤ (rp.allIdxs.length : ℝ) * (2 * Dmax) :=
      mul_le_mul_of_nonneg_right hcardR (by linarith)
    nlinarith
  let S' : CVRPSolution := S_kept ++ S_bad ++ S_R'
  have hS'_feas : Feasible I' S' := by
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      rcases List.mem_append.mp ht with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · exact (hS_kept_feas t h1).1
        · obtain ⟨k, _, rfl⟩ := List.mem_map.mp h2; simp
      · exact (hS_R'_feas t h3).1
    · have hfl_bad : S_bad.flatten = badIdxs := by
        dsimp only [S_bad]
        induction badIdxs with | nil => simp | cons _ _ ih => simp [ih]
      rw [hI'_n, List.flatten_append, List.flatten_append, hfl_bad]
      have h1 : ((S_kept.flatten ++ badIdxs) ++ S_R'.flatten).Perm
          ((S_kept.flatten ++ R) ++ badIdxs) := by
        have h2 := List.Perm.append_left (S_kept.flatten ++ badIdxs) hS_R'_perm
        have h3 : ((S_kept.flatten ++ badIdxs) ++ R).Perm ((S_kept.flatten ++ R) ++ badIdxs) := by
          simp only [List.append_assoc]
          exact List.Perm.append_left _ List.perm_append_comm
        exact h2.trans h3
      exact (h1.trans (hS_kept_perm.append_right badIdxs)).trans hpart_all
    · intro t ht
      rcases List.mem_append.mp ht with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · exact (hS_kept_feas t h1).2
        · obtain ⟨k, _, rfl⟩ := List.mem_map.mp h2
          rw [tourDemand_singleton]
          exact I'.demandNat_le_one k
      · exact (hS_R'_feas t h3).2
  have hS'_cost : solCost I' S' ≤ (1 + 187 * ε) * opt I := by
    rw [solCost_append, solCost_append]
    have hε_sq : ε ^ 2 ≤ ε / 2 := by nlinarith
    nlinarith
  exact (opt_le_solCost hS'_feas).trans hS'_cost

end Papers.arxiv_2209_05520
