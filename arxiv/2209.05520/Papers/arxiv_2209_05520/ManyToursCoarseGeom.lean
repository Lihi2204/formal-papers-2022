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

public import Papers.arxiv_2209_05520.ManyToursCoarse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cluster Geometry, Bad-Cluster Cardinality, and List Helpers for `lem:coarse`

Provides reusable geometric and combinatorial lemmas supporting `lem_coarse` (Section 5.1):

- `segConnCost_le_two_mul_length_mul`, `tourCostPoints_const_le`, `greedyPrefix`,
  `greedyPrefix_spec`, `perm_filter_sublist_split`, `nodup_flatMap_range_filter`,
  `sum_fin_filter_eq_sum_list`.
- `clusterItem_spec`: every clustered item lives at a polar center within `(9/8) * D_max` of the
  depot, within `δ² * D_min / 4` of all its small terminals, with segment demand `< 2 * δ` and
  exact demand when good (`≥ δ`).
- `badCluster_card_le`: the total number of bad clustered items is at most `rp.allIdxs.length`.
-/

public section

namespace Papers.arxiv_2209_05520

/-! ### Geometric and Combinatorial Helpers -/

theorem segConnCost_le_two_mul_length_mul (p : Plane) (r : ℝ) (hr : 0 ≤ r) :
    ∀ pts : List Plane, (∀ q ∈ pts, dist q p ≤ r) →
      segConnCost p pts ≤ 2 * (pts.length : ℝ) * r
  | [], _ => by simp
  | [q], hq => by
    rw [segConnCost_cons]
    have h1 : dist q p ≤ r := hq q List.mem_cons_self
    have h1' : dist p q ≤ r := by rw [dist_comm]; exact h1
    simp only [pathCostPoints_singleton, add_zero, List.getLast_singleton, List.length_singleton,
      Nat.cast_one]
    linarith
  | q₁ :: q₂ :: rest, hq => by
    have ih := segConnCost_le_two_mul_length_mul p r hr (q₂ :: rest)
      fun q h => hq q (List.mem_cons_of_mem _ h)
    rw [segConnCost_cons, pathCostPoints_cons_cons, List.getLast_cons_cons]
    rw [segConnCost_cons] at ih
    have h1 : dist q₁ p ≤ r := hq q₁ List.mem_cons_self
    have h1' : dist p q₁ ≤ r := by rw [dist_comm]; exact h1
    have h2 : dist q₂ p ≤ r := hq q₂ (List.mem_cons_of_mem _ List.mem_cons_self)
    have h2' : dist p q₂ ≤ r := by rw [dist_comm]; exact h2
    have htri : dist q₁ q₂ ≤ dist q₁ p + dist p q₂ := dist_triangle q₁ p q₂
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at ih ⊢
    linarith

theorem tourCostPoints_const_le (O z : Plane) :
    ∀ pts : List Plane, (∀ p ∈ pts, p = z) → tourCostPoints O pts ≤ 2 * dist z O
  | [], _ => by rw [tourCostPoints_nil]; exact mul_nonneg zero_le_two dist_nonneg
  | [p], hp => by
    have hpz : p = z := hp p List.mem_cons_self
    rw [hpz, tourCostPoints_singleton]
  | p :: q :: rest, hp => by
    have hpz : p = z := hp p List.mem_cons_self
    have hqz : q = z := hp q (List.mem_cons_of_mem _ List.mem_cons_self)
    have ih := tourCostPoints_const_le O z (q :: rest) fun u hu => hp u (List.mem_cons_of_mem _ hu)
    rw [tourCostPoints_cons, walkCostPoints_cons, walkCostPoints_cons, hpz, hqz, dist_self,
      zero_add]
    rwa [tourCostPoints_cons, walkCostPoints_cons, hqz] at ih

/-- Greedily splits a list `l` into `(pre, suf)` so `pre` is the longest prefix of total weight
at most `cap`. -/
noncomputable def greedyPrefix (w : ℕ → ℝ) (cap : ℝ) : List ℕ → List ℕ × List ℕ
  | [] => ([], [])
  | a :: as =>
    if w a ≤ cap then
      let res := greedyPrefix w (cap - w a) as
      (a :: res.1, res.2)
    else ([], a :: as)

theorem greedyPrefix_spec (w : ℕ → ℝ) :
    ∀ (l : List ℕ) (cap : ℝ), 0 ≤ cap →
      let res := greedyPrefix w cap l
      res.1 ++ res.2 = l ∧
      (res.1.map w).sum ≤ cap ∧
      ∀ a as, res.2 = a :: as → cap < (res.1.map w).sum + w a
  | [], cap, hcap => by
    dsimp only [greedyPrefix]
    exact ⟨rfl, by simpa using hcap, fun _ _ h => nomatch h⟩
  | a :: as, cap, hcap => by
    dsimp only [greedyPrefix]
    split_ifs with hle
    · have ih := greedyPrefix_spec w as (cap - w a) (by linarith)
      refine ⟨by simp [ih.1], ?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons]; linarith [ih.2.1]
      · intro x xs hx
        have hgt := ih.2.2 x xs hx
        simp only [List.map_cons, List.sum_cons]; linarith
    · refine ⟨rfl, by simpa using hcap, fun x xs hx => ?_⟩
      simp only [List.cons.injEq] at hx
      rw [← hx.1, List.map_nil, List.sum_nil, zero_add]
      exact lt_of_not_ge hle

theorem perm_filter_sublist_split {α : Type*} (p : α → Bool) :
    ∀ l : List α, (l.filter p ++ l.filter fun x => !p x).Perm l
  | [] => List.Perm.nil
  | a :: as => by
    have ih := perm_filter_sublist_split p as
    cases h : p a
    · simp only [List.filter_cons, h, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact List.perm_middle.trans (ih.cons a)
    · simp only [List.filter_cons, h, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
        List.cons_append]
      exact ih.cons a

theorem nodup_flatMap_range_filter {α : Type*} [DecidableEq α] (L : List α)
    (l : List ℕ) (owner : ℕ → α) (hL : L.Nodup) (hown : ∀ x ∈ l, owner x ∈ L) :
    (L.flatMap fun a => l.filter fun x => decide (owner x = a)).Perm l := by
  refine List.perm_iff_count.mpr fun u => ?_
  have hgen : ∀ (M : List α), M.Nodup →
      (M.flatMap fun a => l.filter fun x => decide (owner x = a)).count u =
        (l.filter fun x => decide (owner x ∈ M)).count u := by
    intro M hM
    induction M with
    | nil => simp
    | cons a as ih =>
      rw [List.nodup_cons] at hM
      rw [List.flatMap_cons, List.count_append, ih hM.2]
      clear ih hown
      induction l with
      | nil => simp
      | cons x xs ihx =>
        rw [List.filter_cons, List.filter_cons, List.filter_cons]
        by_cases hxa : owner x = a
        · have hxnas : owner x ∉ as := hxa ▸ hM.1
          have h1 : decide (owner x = a) = true := decide_eq_true hxa
          have h2 : decide (owner x ∈ as) = false := decide_eq_false hxnas
          have h3 : decide (owner x ∈ a :: as) = true := decide_eq_true (by simp [hxa])
          simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, List.count_cons]
          omega
        · by_cases hxas : owner x ∈ as
          · have h1 : decide (owner x = a) = false := decide_eq_false hxa
            have h2 : decide (owner x ∈ as) = true := decide_eq_true hxas
            have h3 : decide (owner x ∈ a :: as) = true := decide_eq_true (by simp [hxas])
            simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, List.count_cons]
            omega
          · have h1 : decide (owner x = a) = false := decide_eq_false hxa
            have h2 : decide (owner x ∈ as) = false := decide_eq_false hxas
            have h3 : decide (owner x ∈ a :: as) = false :=
              decide_eq_false (by simp [hxa, hxas])
            simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
            exact ihx
  rw [hgen L hL]
  have hall : l.filter (fun x => decide (owner x ∈ L)) = l :=
    List.filter_eq_self.mpr fun x hx => decide_eq_true (hown x hx)
  rw [hall]

theorem sum_fin_filter_eq_sum_list {α : Type*} [Fintype α] [DecidableEq α]
    (l : List ℕ) (hnd : l.Nodup) (f : ℕ → ℝ) (owner : ℕ → α) :
    ∑ a : α, ((l.filter fun x => decide (owner x = a)).map f).sum = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    have hstep : ∀ a : α,
        (((x :: xs).filter fun y => decide (owner y = a)).map f).sum =
          (if owner x = a then f x else 0) +
            ((xs.filter fun y => decide (owner y = a)).map f).sum := by
      intro a
      by_cases h : owner x = a
      · simp [h]
      · simp [h]
    simp only [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [ih hnd.2, List.map_cons, List.sum_cons]

/-! ### Cluster Item Geometry and Bad-Cluster Count -/

/-- Geometric and demand properties of every clustered item produced in `manyToursItems`. -/
theorem clusterItem_spec {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    {algTSP : RatCVRPInput → CVRPSolution}
    (halgTSP : ∀ (y : RatCVRPInput) (hy : y.ValidNonneg),
      (y.toInstance hy).totalDemand ≤ 1 →
      Feasible (y.toInstance hy) (algTSP y) ∧
        (algTSP y).length ≤ 1 ∧
        solCost (y.toInstance hy) (algTSP y) ≤
          (1 + (1 : ℝ) / (Nat.ceil (1 / ε) : ℝ)) * opt (y.toInstance hy))
    (x : RatCVRPInput) (hx : x.ValidNonneg) (hpos : 0 < x.2.length)
    (hbd : HasBoundedDistance ε (x.toInstance hx)) :
    let qDen : ℕ := Nat.ceil (1 / ε)
    let δ : ℝ := (1 : ℝ) / (qDen : ℝ)
    let rp := RatPolarParams.ofEpsC δ (boundedDistConst ε)
    let dminHat := ratSqrtApprox rp.sqrtPrec (minRatSqDist x)
    let D := demandCommonDen x
    let I := x.toInstance hx
    let hIpos : 0 < I.n := hpos
    let smallTagged := manyToursSmallTagged rp qDen x dminHat D
    let clusterItems := rp.allIdxs.flatMap (cellClusters rp qDen algTSP x dminHat D smallTagged)
    ∀ it ∈ clusterItems,
      (∃ ij ∈ rp.allIdxs, it.1.1 = rp.ratCenter x.1 dminHat ij.1 ij.2) ∧
      (∀ u ∈ it.2, u < I.n ∧ I.demandNat u < δ ∧
        dist (I.posNat u) (ratPointToPlane it.1.1) ≤ δ ^ 2 * I.minDist hIpos / 4) ∧
      dist (ratPointToPlane it.1.1) I.depot ≤ (9 / 8 : ℝ) * I.maxDist hIpos ∧
      (it.2.map I.demandNat).sum < 2 * δ ∧
      (δ ≤ (it.2.map I.demandNat).sum → (it.1.2 : ℝ) = (it.2.map I.demandNat).sum) := by
  intro qDen δ rp dminHat D I hIpos smallTagged clusterItems it hit
  set C := boundedDistConst ε
  set Dmin := I.minDist hIpos
  set Dmax := I.maxDist hIpos
  have hC1 : 1 ≤ C := one_le_boundedDistConst hε0 (by linarith)
  have hqDen_ge : 1 / ε ≤ (qDen : ℝ) := Nat.le_ceil (1 / ε)
  have hqDen_pos : 0 < qDen := Nat.ceil_pos.mpr (by positivity)
  have hqDenR_pos : (0 : ℝ) < (qDen : ℝ) := by exact_mod_cast hqDen_pos
  have hδ0 : 0 < δ := div_pos one_pos hqDenR_pos
  have hδ_le_ε : δ ≤ ε := by
    dsimp only [δ]; rw [div_le_iff₀ hqDenR_pos]
    rw [div_le_iff₀ hε0] at hqDen_ge; linarith
  have hδ1 : δ ≤ 1 / 2 := hδ_le_ε.trans hε1
  obtain ⟨hDmin, hDmax⟩ := hbd hIpos
  have hDmin_le_Dmax : Dmin ≤ Dmax := I.minDist_le_maxDist hIpos
  have hdminSq : (minRatSqDist x : ℝ) = Dmin ^ 2 := minRatSqDist_eq_minDist_sq x hx hpos
  obtain ⟨hd_pos, hrad0, hrad_last, hrad_step, hang_step⟩ :=
    RatPolarParams.ofEpsC_grid_props hδ0 hδ1 hC1 hDmin hDmax x.1 hdminSq
  set G : PolarGrid := rp.toPolarGrid x.1 dminHat hd_pos
  have hD_pos : 0 < D := demandCommonDen_pos x
  have hDR_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have hDq_pos : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD_pos
  obtain ⟨ij, hij, hcl_ij⟩ := List.mem_flatMap.mp hit
  set Qij := (smallTagged.filter fun t => decide (t.1 = ij)).map Prod.snd
  have hQspec : ∀ u ∈ Qij,
      u.1 < I.n ∧ ((u.2 : ℝ) / (D : ℝ) = I.demandNat u.1) ∧ I.demandNat u.1 < δ ∧
      u.2 * qDen < D ∧
      dist (I.posNat u.1) (ratPointToPlane (rp.ratCenter x.1 dminHat ij.1 ij.2)) ≤
        δ ^ 2 * Dmin / 4 := by
    intro u hu
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hu
    have hf := List.mem_filter.mp he
    have heq_ij : e.1 = ij := of_decide_eq_true hf.2
    obtain ⟨en, hen, rfl⟩ := List.mem_map.mp hf.1
    have hflt := List.mem_filter.mp hen
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hflt.1
    rw [List.length_zipIdx] at hk
    rw [List.getElem_zipIdx] at hget
    have hen1 : en.1 = x.2[k]'hk := by rw [← hget]
    have hen2 : en.2 = k := by rw [← hget]; simp
    have hmem_en : en.1 ∈ x.2 := hen1 ▸ List.getElem_mem hk
    have hndR := natDem_div_eq_real hD_pos (hx _ hmem_en).1 (dvd_demandCommonDen_of_mem hmem_en)
    have hndQ := natDem_div_eq_rat hD_pos (hx _ hmem_en).1 (dvd_demandCommonDen_of_mem hmem_en)
    have hqlt : en.1.2 < (1 : ℚ) / (qDen : ℚ) := of_decide_eq_true hflt.2
    have hlt_nat : natDem D en.1.2 * qDen < D := by
      have hltQ : ((natDem D en.1.2 : ℕ) : ℚ) / (D : ℚ) < (1 : ℚ) / (qDen : ℚ) :=
        hndQ.symm ▸ hqlt
      have hqDenQ : (0 : ℚ) < (qDen : ℚ) := by exact_mod_cast hqDen_pos
      rw [div_lt_div_iff₀ hDq_pos hqDenQ, one_mul] at hltQ
      exact_mod_cast hltQ
    have hdem_lt : I.demandNat en.2 < δ := by
      rw [hen2, I.demandNat_of_lt hk]
      have hR : ((en.1.2 : ℚ) : ℝ) < (((1 : ℚ) / (qDen : ℚ) : ℚ) : ℝ) := by exact_mod_cast hqlt
      rw [Rat.cast_div, Rat.cast_one, Rat.cast_natCast] at hR
      change ((x.2[k]'hk).2 : ℝ) < δ
      rwa [← hen1]
    have hlt_rc := rp.closestRatCenter_lt x.1 dminHat en.1.1
    have hd_lo : Dmin ≤ dist (ratPointToPlane en.1.1) G.depot := by
      rw [hen1]; have h := I.minDist_le hIpos ⟨k, hk⟩; rwa [CVRPInstance.depotDist_eq] at h
    have hd_hi : dist (ratPointToPlane en.1.1) G.depot ≤ Dmax := by
      rw [hen1]; have h := I.le_maxDist hIpos ⟨k, hk⟩; rwa [CVRPInstance.depotDist_eq] at h
    obtain ⟨idx', hclose'⟩ := G.exists_close_pt hDmin hδ0 hδ1 hC1 hDmax
      hrad0 hrad_last hrad_step hang_step hd_lo hd_hi
    set idx0 : Fin rp.N1 × Fin rp.N2 :=
      (⟨(rp.closestRatCenter x.1 dminHat en.1.1).1, hlt_rc.1⟩,
       ⟨(rp.closestRatCenter x.1 dminHat en.1.1).2, hlt_rc.2⟩)
    have hmin_d := rp.closestRatCenter_min_dist x.1 dminHat hd_pos en.1.1 idx'
    have hdist_z : dist (I.posNat en.2)
        (ratPointToPlane (rp.ratCenter x.1 dminHat ij.1 ij.2)) ≤ δ ^ 2 * Dmin / 4 := by
      have hcz := rp.ratPointToPlane_ratCenter x.1 dminHat hd_pos idx0
      have h1 : rp.ratCenter x.1 dminHat idx0.1.1 idx0.2.1 =
          rp.ratCenter x.1 dminHat ij.1 ij.2 := by
        have hx1 : idx0.1.1 = ij.1 := congrArg Prod.fst heq_ij
        have hx2 : idx0.2.1 = ij.2 := congrArg Prod.snd heq_ij
        rw [hx1, hx2]
      rw [h1] at hcz
      have hpos_k : I.posNat en.2 = ratPointToPlane en.1.1 := by
        rw [hen2, I.posNat_of_lt hk, hen1]; rfl
      rw [hpos_k, hcz]
      exact hmin_d.trans hclose'
    refine ⟨hen2 ▸ hk, ?_, hdem_lt, hlt_nat, hdist_z⟩
    rw [hen2, I.demandNat_of_lt hk]
    change ((natDem D en.1.2 : ℕ) : ℝ) / (D : ℝ) = ((x.2[k]'hk).2 : ℝ)
    rw [← hen1, hndR]
  obtain ⟨htour_perm, _⟩ :=
    cellTspTour_spec hδ0 halgTSP x hx Qij (fun u hu => (hQspec u hu).1) (List.Perm.refl _)
  set tour := cellTspTour algTSP x Qij
  obtain ⟨hfl, hne, goodSegs, badSegs, hsegs_eq, _, _, hbad_lt, hgood_lt⟩ :=
    greedySegsNat_spec qDen D tour
  obtain ⟨seg, hseg, rfl⟩ := List.mem_map.mp hcl_ij
  have hseg_sum : ((seg.map Prod.fst).map I.demandNat).sum =
      ((seg.map Prod.snd).sum : ℝ) / (D : ℝ) := by
    have hsum_div : ∀ (l : List (ℕ × ℕ)),
        ((l.map Prod.snd).sum : ℝ) / (D : ℝ) = (l.map fun u => (u.2 : ℝ) / (D : ℝ)).sum := by
      intro l; induction l with
      | nil => simp
      | cons a as ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div, ih]
    rw [List.map_map, hsum_div]
    refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
    exact (hQspec u (htour_perm.subset (hfl ▸ List.mem_flatten.mpr ⟨seg, hseg, hu⟩))).2.1.symm
  have hseg_small : ∀ u ∈ tour, u.2 * qDen < D := fun u hu =>
    (hQspec u (htour_perm.subset hu)).2.2.2.1
  have hs_lt_2D : (seg.map Prod.snd).sum * qDen < 2 * D := by
    rw [hsegs_eq] at hseg
    rcases List.mem_append.mp hseg with hg | hb
    · exact hgood_lt hseg_small seg hg
    · have := hbad_lt seg hb; omega
  have hsum_lt_2δ : ((seg.map Prod.fst).map I.demandNat).sum < 2 * δ := by
    rw [hseg_sum]
    dsimp only [δ]
    rw [mul_one_div, div_lt_div_iff₀ hDR_pos hqDenR_pos]
    exact_mod_cast hs_lt_2D
  have hseg_ne := hne seg hseg
  cases hseg_eq : seg with
  | nil => exact absurd hseg_eq hseg_ne
  | cons u0 us =>
    have hu0_spec := hQspec u0 (htour_perm.subset
      (hfl ▸ List.mem_flatten.mpr ⟨seg, hseg, hseg_eq ▸ List.mem_cons_self⟩))
    have hu0_dep : dist (I.posNat u0.1) I.depot ≤ Dmax := by
      rw [I.posNat_of_lt hu0_spec.1]
      have h := I.le_maxDist hIpos ⟨u0.1, hu0_spec.1⟩
      rwa [CVRPInstance.depotDist_eq] at h
    have htri := dist_triangle (ratPointToPlane (rp.ratCenter x.1 dminHat ij.1 ij.2))
      (I.posNat u0.1) I.depot
    rw [dist_comm (ratPointToPlane (rp.ratCenter x.1 dminHat ij.1 ij.2)) (I.posNat u0.1)] at htri
    have hδsq : δ ^ 2 ≤ 1 / 4 := by nlinarith
    have hz_dep : dist (ratPointToPlane (rp.ratCenter x.1 dminHat ij.1 ij.2)) I.depot ≤
        (9 / 8 : ℝ) * Dmax := by
      nlinarith [hu0_spec.2.2.2.2]
    refine ⟨⟨ij, hij, rfl⟩, ?_, hz_dep, ?_, ?_⟩
    · intro u hu
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
      have hp_spec := hQspec p (htour_perm.subset
        (hfl ▸ List.mem_flatten.mpr ⟨seg, hseg, hseg_eq ▸ hp⟩))
      exact ⟨hp_spec.1, hp_spec.2.2.1, hp_spec.2.2.2.2⟩
    · simpa [hseg_eq] using hsum_lt_2δ
    · intro hge
      have hge' : δ ≤ ((seg.map Prod.snd).sum : ℝ) / (D : ℝ) := by
        rw [← hseg_sum, hseg_eq]; exact hge
      have hge_nat : D ≤ (seg.map Prod.snd).sum * qDen := by
        dsimp only [δ] at hge'
        rw [div_le_div_iff₀ hqDenR_pos hDR_pos, one_mul] at hge'
        exact_mod_cast hge'
      dsimp only
      rw [← hseg_eq, hseg_sum]
      simp only [hge_nat, ↓reduceIte, Rat.cast_div, Rat.cast_natCast]

/-- The number of bad clustered items (`demand < δ`) is at most `rp.allIdxs.length`
(at most one per polar grid cell). -/
theorem badCluster_card_le {ε : ℝ} (hε0 : 0 < ε)
    {algTSP : RatCVRPInput → CVRPSolution}
    (halgTSP : ∀ (y : RatCVRPInput) (hy : y.ValidNonneg),
      (y.toInstance hy).totalDemand ≤ 1 →
      Feasible (y.toInstance hy) (algTSP y) ∧
        (algTSP y).length ≤ 1 ∧
        solCost (y.toInstance hy) (algTSP y) ≤
          (1 + (1 : ℝ) / (Nat.ceil (1 / ε) : ℝ)) * opt (y.toInstance hy))
    (x : RatCVRPInput) (hx : x.ValidNonneg) :
    let qDen : ℕ := Nat.ceil (1 / ε)
    let δ : ℝ := (1 : ℝ) / (qDen : ℝ)
    let rp := RatPolarParams.ofEpsC δ (boundedDistConst ε)
    let dminHat := ratSqrtApprox rp.sqrtPrec (minRatSqDist x)
    let D := demandCommonDen x
    let I := x.toInstance hx
    let bigItems := (x.2.zipIdx.filter fun e => decide ((1 : ℚ) / (qDen : ℚ) ≤ e.1.2)).map
      fun e => (e.1, [e.2])
    let items := manyToursItems rp qDen algTSP x dminHat D
    ((List.range items.length).filter fun k =>
      decide (bigItems.length ≤ k ∧
        ((items.getD k (((0, 0), 0), [])).2.map I.demandNat).sum < δ)).length ≤
      rp.allIdxs.length := by
  classical
  intro qDen δ rp dminHat D I bigItems items
  have hqDen_pos : 0 < qDen := Nat.ceil_pos.mpr (by positivity)
  have hqDenR_pos : (0 : ℝ) < (qDen : ℝ) := by exact_mod_cast hqDen_pos
  have hδ0 : 0 < δ := div_pos one_pos hqDenR_pos
  have hD_pos : 0 < D := demandCommonDen_pos x
  have hDR_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  set smallTagged := manyToursSmallTagged rp qDen x dminHat D
  set clusterItems := rp.allIdxs.flatMap (cellClusters rp qDen algTSP x dminHat D smallTagged)
  have hitems_eq : items = bigItems ++ clusterItems := rfl
  have hfilt_eq :
      ((List.range items.length).filter fun k =>
        decide (bigItems.length ≤ k ∧
          ((items.getD k (((0, 0), 0), [])).2.map I.demandNat).sum < δ)).length =
      (clusterItems.filter fun cl => decide ((cl.2.map I.demandNat).sum < δ)).length := by
    have h1 : List.range items.length =
        List.range bigItems.length ++
          (List.range clusterItems.length).map (bigItems.length + ·) := by
      rw [hitems_eq, List.length_append, List.range_add]
    rw [h1, List.filter_append, List.length_append]
    have h0 : ((List.range bigItems.length).filter fun k =>
        decide (bigItems.length ≤ k ∧
          ((items.getD k (((0, 0), 0), [])).2.map I.demandNat).sum < δ)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro k hk
      have hklt : k < bigItems.length := List.mem_range.mp hk
      simp [Nat.not_le.mpr hklt]
    rw [h0, List.length_nil, zero_add]
    have hmap : ((List.range clusterItems.length).map (bigItems.length + ·)).filter (fun k =>
        decide (bigItems.length ≤ k ∧
          ((items.getD k (((0, 0), 0), [])).2.map I.demandNat).sum < δ)) =
        ((List.range clusterItems.length).filter fun j =>
          decide (((clusterItems.getD j (((0, 0), 0), [])).2.map I.demandNat).sum < δ)).map
            (bigItems.length + ·) := by
      rw [List.filter_map]
      congr 1
      refine List.filter_congr fun j hj => ?_
      have hjlt : j < clusterItems.length := List.mem_range.mp hj
      have hlt_it : bigItems.length + j < items.length := by
        rw [hitems_eq, List.length_append]; omega
      have hget1 : items.getD (bigItems.length + j) (((0, 0), 0), []) = clusterItems[j]'hjlt := by
        rw [getD_of_lt _ _ hlt_it]
        simp [hitems_eq]
      have hget2 : clusterItems.getD j (((0, 0), 0), []) = clusterItems[j]'hjlt :=
        getD_of_lt _ _ hjlt
      simp only [Function.comp_apply]
      rw [hget1, hget2]
      simp
    rw [hmap, List.length_map]
    have hcl_eq : (List.range clusterItems.length).map
        (fun j => clusterItems.getD j (((0, 0), 0), [])) = clusterItems := by
      refine List.ext_getElem (by simp) fun i hi1 hi2 => by
        simp only [List.getElem_map, List.getElem_range]
        exact getD_of_lt _ _ hi2
    conv_rhs => rw [← hcl_eq, List.filter_map, List.length_map]
    rfl
  rw [hfilt_eq]
  have hper_cell : ∀ ij ∈ rp.allIdxs,
      ((cellClusters rp qDen algTSP x dminHat D smallTagged ij).filter fun cl =>
        decide ((cl.2.map I.demandNat).sum < δ)).length ≤ 1 := by
    intro ij _
    set Qij := (smallTagged.filter fun t => decide (t.1 = ij)).map Prod.snd
    have hQlt : ∀ u ∈ Qij, u.1 < x.2.length := fun u hu => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hu
      obtain ⟨en, hen, rfl⟩ := List.mem_map.mp (List.mem_filter.mp he).1
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp (List.mem_filter.mp hen).1
      rw [List.length_zipIdx] at hk; rw [List.getElem_zipIdx] at hget
      have hen2 : en.2 = k := by rw [← hget]; simp
      simpa [hen2] using hk
    obtain ⟨htour_perm, _⟩ := cellTspTour_spec hδ0 halgTSP x hx Qij hQlt (List.Perm.refl _)
    set tour := cellTspTour algTSP x Qij
    obtain ⟨hfl, _, goodSegs, badSegs, hsegs_eq, hbad_len, hgood_ge, _, _⟩ :=
      greedySegsNat_spec qDen D tour
    have hseg_sum_eq : ∀ seg ∈ greedySegsNat qDen D tour,
        ((seg.map Prod.fst).map I.demandNat).sum = ((seg.map Prod.snd).sum : ℝ) / (D : ℝ) := by
      intro seg hseg
      have hsum_div : ∀ (l : List (ℕ × ℕ)),
          ((l.map Prod.snd).sum : ℝ) / (D : ℝ) = (l.map fun u => (u.2 : ℝ) / (D : ℝ)).sum := by
        intro l; induction l with
        | nil => simp
        | cons a as ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div, ih]
      rw [List.map_map, hsum_div]
      refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
      have huQ : u ∈ Qij := htour_perm.subset (hfl ▸ List.mem_flatten.mpr ⟨seg, hseg, hu⟩)
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp huQ
      obtain ⟨en, hen, rfl⟩ := List.mem_map.mp (List.mem_filter.mp he).1
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp (List.mem_filter.mp hen).1
      rw [List.length_zipIdx] at hk; rw [List.getElem_zipIdx] at hget
      have hen1 : en.1 = x.2[k]'hk := by rw [← hget]
      have hen2 : en.2 = k := by rw [← hget]; simp
      have hmem_en : en.1 ∈ x.2 := hen1 ▸ List.getElem_mem hk
      have hndR := natDem_div_eq_real hD_pos (hx _ hmem_en).1 (dvd_demandCommonDen_of_mem hmem_en)
      simp only [Function.comp_apply, hen2, I.demandNat_of_lt hk]
      change ((x.2[k]'hk).2 : ℝ) = ((natDem D en.1.2 : ℕ) : ℝ) / (D : ℝ)
      rw [← hen1, hndR]
    rw [cellClusters_eq]
    rw [List.filter_map, List.length_map]
    change ((greedySegsNat qDen D tour).filter fun seg =>
      decide (((seg.map Prod.fst).map I.demandNat).sum < δ)).length ≤ 1
    have hsub_len : ∀ L : List (List (ℕ × ℕ)),
        (∀ seg ∈ L, ¬ ((seg.map Prod.fst).map I.demandNat).sum < δ) →
        (L.filter fun seg => decide (((seg.map Prod.fst).map I.demandNat).sum < δ)) = [] := by
      intro L hL; rw [List.filter_eq_nil_iff]; intro s hs
      simp only [decide_eq_true_eq]; exact hL s hs
    have hgood_not : ∀ seg ∈ goodSegs, ¬ ((seg.map Prod.fst).map I.demandNat).sum < δ := by
      intro seg hseg
      have hmem : seg ∈ greedySegsNat qDen D tour := hsegs_eq ▸ List.mem_append_left _ hseg
      rw [hseg_sum_eq seg hmem]
      push Not
      dsimp only [δ]
      rw [div_le_div_iff₀ hqDenR_pos hDR_pos, one_mul]
      exact_mod_cast hgood_ge seg hseg
    rw [hsegs_eq, List.filter_append, hsub_len goodSegs hgood_not, List.nil_append]
    exact (List.length_filter_le _ _).trans hbad_len
  have hflat_len : ∀ L : List (ℕ × ℕ), (∀ ij ∈ L,
      ((cellClusters rp qDen algTSP x dminHat D smallTagged ij).filter fun cl =>
        decide ((cl.2.map I.demandNat).sum < δ)).length ≤ 1) →
      ((L.flatMap (cellClusters rp qDen algTSP x dminHat D smallTagged)).filter fun cl =>
        decide ((cl.2.map I.demandNat).sum < δ)).length ≤ L.length := by
    intro L hL; induction L with
    | nil => simp
    | cons ij ijs ih =>
      rw [List.flatMap_cons, List.filter_append, List.length_append, List.length_cons]
      have h1 := hL ij List.mem_cons_self
      have h2 := ih fun p hp => hL p (List.mem_cons_of_mem _ hp)
      omega
  exact hflat_len rp.allIdxs hper_cell

end Papers.arxiv_2209_05520
