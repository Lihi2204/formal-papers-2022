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

public import Papers.arxiv_2209_05520.ManyToursW
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coarse Instance Properties and Tour Expansion Soundness (Section 5.1)

Proves the structural invariants of `manyToursItems`, `manyToursCoarseInput`, and `expandTour`:

- `manyToursItems_partition`: the flattened original terminal indices across `manyToursItems`
  form an exact permutation of `List.range x.2.length` with every item nonempty.
- `manyToursCoarseInput_props`: `I'` is `ValidNonneg`, `AllBig`, and satisfies
  `maxDist I' ≤ (2 * C + 2) * minDist I'`.
- `expandSol_feasible_and_cost`: splicing any feasible solution `S'` of `I'` via `expandTour`
  yields a feasible solution `S` of `I` with `solCost I S ≤ solCost I' S' + W`.
-/

public section

namespace Papers.arxiv_2209_05520

private theorem smallTagged_cell_mem_lt (rp : RatPolarParams) (qDen : ℕ) (x : RatCVRPInput)
    (dminHat : ℚ) (D : ℕ) (ij : ℕ × ℕ) {u : ℕ × ℕ}
    (hu : u ∈ ((manyToursSmallTagged rp qDen x dminHat D).filter fun t => decide (t.1 = ij)).map
      Prod.snd) : u.1 < x.2.length := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hu
  obtain ⟨en, hen, rfl⟩ := List.mem_map.mp (List.mem_filter.mp he).1
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp (List.mem_filter.mp hen).1
  rw [List.length_zipIdx] at hk
  rw [List.getElem_zipIdx] at hget
  have hen2 : en.2 = k := by rw [← hget]; simp
  simpa [hen2] using hk

/-- The flattened original terminal indices across `manyToursItems` form an exact permutation of
`List.range x.2.length`, and every item has a nonempty original index list. -/
theorem manyToursItems_partition {δ : ℝ} (hδ : 0 < δ) {algTSP : RatCVRPInput → CVRPSolution}
    (halgTSP : ∀ (y : RatCVRPInput) (hy : y.ValidNonneg),
      (y.toInstance hy).totalDemand ≤ 1 →
      Feasible (y.toInstance hy) (algTSP y) ∧
        (algTSP y).length ≤ 1 ∧
        solCost (y.toInstance hy) (algTSP y) ≤ (1 + δ) * opt (y.toInstance hy))
    (rp : RatPolarParams) (qDen : ℕ) (x : RatCVRPInput) (hx : x.ValidNonneg)
    (dminHat : ℚ) (D : ℕ) :
    let items := manyToursItems rp qDen algTSP x dminHat D
    (∀ it ∈ items, it.2 ≠ []) ∧
    (items.map Prod.snd).flatten.Perm (List.range x.2.length) := by
  intro items
  set smallTagged := manyToursSmallTagged rp qDen x dminHat D
  have hcell_ne_and_perm : ∀ ij : ℕ × ℕ,
      let Qij := (smallTagged.filter fun t => decide (t.1 = ij)).map Prod.snd
      let cls := cellClusters rp qDen algTSP x dminHat D smallTagged ij
      (∀ cl ∈ cls, cl.2 ≠ []) ∧
      (cls.map Prod.snd).flatten.Perm (Qij.map Prod.fst) := by
    intro ij Qij cls
    have hQlt : ∀ u ∈ Qij, u.1 < x.2.length := fun _ hu =>
      smallTagged_cell_mem_lt rp qDen x dminHat D ij hu
    have hcyc_self : ((Qij.map fun u => (x.toInstance hx).posNat u.1).dedup).Perm
        (Qij.map fun u => (x.toInstance hx).posNat u.1).dedup := List.Perm.refl _
    obtain ⟨htour_perm, _⟩ := cellTspTour_spec hδ halgTSP x hx Qij hQlt hcyc_self
    set tour := cellTspTour algTSP x Qij
    obtain ⟨hfl, hne, _⟩ := greedySegsNat_spec qDen D tour
    refine ⟨?_, ?_⟩
    · intro cl hcl
      obtain ⟨seg, hseg, rfl⟩ := List.mem_map.mp hcl
      simp [hne seg hseg]
    · have h1 : (cls.map Prod.snd).flatten = (tour.map Prod.fst) := by
        dsimp only [cls]; rw [cellClusters_eq, List.map_map]
        change ((greedySegsNat qDen D tour).map (List.map Prod.fst)).flatten = tour.map Prod.fst
        rw [← List.map_flatten, hfl]
      rw [h1]
      exact htour_perm.map Prod.fst
  refine ⟨?_, ?_⟩
  · intro it hit
    rcases List.mem_append.mp hit with hbig | hcl
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hbig; simp
    · obtain ⟨ij, _, hcl_ij⟩ := List.mem_flatMap.mp hcl
      exact (hcell_ne_and_perm ij).1 it hcl_ij
  · set bigEntries := x.2.zipIdx.filter fun e => decide ((1 : ℚ) / (qDen : ℚ) ≤ e.1.2)
    set smallEntries := x.2.zipIdx.filter fun e => decide (e.1.2 < (1 : ℚ) / (qDen : ℚ))
    have hbig_flat : ((bigEntries.map fun e => (e.1, [e.2])).map Prod.snd).flatten =
        bigEntries.map Prod.snd := by
      rw [List.map_map]
      induction bigEntries with | nil => simp | cons _ _ ih => simp [ih]
    have hcl_perm :
        ((rp.allIdxs.flatMap (cellClusters rp qDen algTSP x dminHat D smallTagged)).map
          Prod.snd).flatten.Perm (smallEntries.map Prod.snd) := by
      have h1 :
          ((rp.allIdxs.flatMap (cellClusters rp qDen algTSP x dminHat D smallTagged)).map
            Prod.snd).flatten.Perm
          ((rp.allIdxs.flatMap fun ij =>
            (smallTagged.filter fun t => decide (t.1 = ij)).map Prod.snd).map Prod.fst) := by
        have hstep : ∀ L : List (ℕ × ℕ),
            ((L.flatMap (cellClusters rp qDen algTSP x dminHat D smallTagged)).map
              Prod.snd).flatten.Perm
            ((L.flatMap fun ij =>
              (smallTagged.filter fun t => decide (t.1 = ij)).map Prod.snd).map Prod.fst) := by
          intro L; induction L with
          | nil => simp
          | cons ij ijs ih =>
            simp only [List.flatMap_cons, List.map_append, List.flatten_append]
            exact (hcell_ne_and_perm ij).2.append ih
        exact hstep rp.allIdxs
      have h2 :
          (rp.allIdxs.flatMap fun ij =>
            (smallTagged.filter fun t => decide (t.1 = ij)).map Prod.snd).Perm
          (smallTagged.map Prod.snd) := by
        refine List.perm_iff_count.mpr fun u => ?_
        have hgen : ∀ (L : List (ℕ × ℕ)), L.Nodup →
            (L.flatMap fun ij =>
              (smallTagged.filter fun t => decide (t.1 = ij)).map Prod.snd).count u =
              ((smallTagged.filter fun e => decide (e.1 ∈ L)).map Prod.snd).count u := by
          intro L hL; induction L with
          | nil => simp
          | cons a as ih =>
            rw [List.nodup_cons] at hL
            rw [List.flatMap_cons, List.count_append, ih hL.2]
            have hpart : ∀ (st : List ((ℕ × ℕ) × (ℕ × ℕ))),
                ((st.filter fun e => decide (e.1 = a)).map Prod.snd).count u +
                  ((st.filter fun e => decide (e.1 ∈ as)).map Prod.snd).count u =
                ((st.filter fun e => decide (e.1 ∈ a :: as)).map Prod.snd).count u := by
              intro st; induction st with
              | nil => simp
              | cons e es ihes =>
                by_cases hea : e.1 = a
                · have hnas : e.1 ∉ as := hea ▸ hL.1
                  have h1 : decide (e.1 = a) = true := decide_eq_true hea
                  have h2 : decide (e.1 ∈ as) = false := decide_eq_false hnas
                  have h3 : decide (e.1 ∈ a :: as) = true := decide_eq_true (by simp [hea])
                  simp only [List.filter_cons, h1, h2, h3, Bool.false_eq_true, ↓reduceIte,
                    List.map_cons, List.count_cons]
                  omega
                · by_cases heas : e.1 ∈ as
                  · have h1 : decide (e.1 = a) = false := decide_eq_false hea
                    have h2 : decide (e.1 ∈ as) = true := decide_eq_true heas
                    have h3 : decide (e.1 ∈ a :: as) = true := decide_eq_true (by simp [heas])
                    simp only [List.filter_cons, h1, h2, h3, Bool.false_eq_true, ↓reduceIte,
                      List.map_cons, List.count_cons]
                    omega
                  · have h1 : decide (e.1 = a) = false := decide_eq_false hea
                    have h2 : decide (e.1 ∈ as) = false := decide_eq_false heas
                    have h3 : decide (e.1 ∈ a :: as) = false :=
                      decide_eq_false (by simp [hea, heas])
                    simp only [List.filter_cons, h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
                    exact ihes
            exact hpart smallTagged
        rw [hgen rp.allIdxs (allIdxs_nodup rp)]
        have hall : smallTagged.filter (fun e => decide (e.1 ∈ rp.allIdxs)) = smallTagged := by
          rw [List.filter_eq_self]
          intro e he
          obtain ⟨en, _, rfl⟩ := List.mem_map.mp he
          exact decide_eq_true ((rp.mem_allIdxs_iff _).mpr
            (rp.closestRatCenter_lt x.1 dminHat en.1.1))
        rw [hall]
      have h3 : (smallTagged.map Prod.snd).map Prod.fst = smallEntries.map Prod.snd := by
        dsimp only [smallTagged, smallEntries]; rw [manyToursSmallTagged_eq]
        simp [List.map_map, Function.comp_def]
      exact h1.trans ((h2.map Prod.fst).trans (by rw [h3]))
    have hsplit_zip : (bigEntries ++ smallEntries).Perm x.2.zipIdx := by
      have hgen : ∀ L : List ((RatPoint × ℚ) × ℕ),
          (L.filter (fun e => decide ((1 : ℚ) / (qDen : ℚ) ≤ e.1.2)) ++
            L.filter (fun e => decide (e.1.2 < (1 : ℚ) / (qDen : ℚ)))).Perm L := by
        intro L; induction L with
        | nil => simp
        | cons a as ih =>
          by_cases h : (1 : ℚ) / (qDen : ℚ) ≤ a.1.2
          · have hnot : ¬ a.1.2 < (1 : ℚ) / (qDen : ℚ) := not_lt.mpr h
            simp only [List.filter_cons, h, hnot, decide_true, decide_false, Bool.false_eq_true,
              ↓reduceIte, List.cons_append]
            exact ih.cons a
          · have hlt : a.1.2 < (1 : ℚ) / (qDen : ℚ) := lt_of_not_ge h
            simp only [List.filter_cons, h, hlt, decide_true, decide_false, Bool.false_eq_true,
              ↓reduceIte]
            exact List.perm_middle.trans (ih.cons a)
      exact hgen x.2.zipIdx
    have hzip_snd : x.2.zipIdx.map Prod.snd = List.range x.2.length := by
      refine List.ext_getElem (by simp) fun i hi1 hi2 => by simp
    dsimp only [items]; rw [manyToursItems_eq]
    rw [List.map_append, List.flatten_append, hbig_flat]
    have h1 := List.Perm.append_left (bigEntries.map Prod.snd) hcl_perm
    have h2 : (bigEntries.map Prod.snd ++ smallEntries.map Prod.snd).Perm
        (x.2.zipIdx.map Prod.snd) := by
      rw [← List.map_append]
      exact hsplit_zip.map Prod.snd
    rw [hzip_snd] at h2
    exact h1.trans h2

/-- Validity, `AllBig`, and bounded-distance properties of the coarse instance `I'`
(`manyToursCoarseInput`) required to invoke `lem_big_demands_general_C`. -/
theorem manyToursCoarseInput_props {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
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
    let C := boundedDistConst ε
    let rp := RatPolarParams.ofEpsC δ C
    let dminHat := ratSqrtApprox rp.sqrtPrec (minRatSqDist x)
    let D := demandCommonDen x
    let x' := manyToursCoarseInput rp qDen algTSP x dminHat D
    ∃ hx' : x'.ValidNonneg,
      AllBig δ (x'.toInstance hx') ∧
      ∀ h' : 0 < (x'.toInstance hx').n,
        0 < (x'.toInstance hx').minDist h' ∧
        (x'.toInstance hx').maxDist h' ≤ (2 * C + 2) * (x'.toInstance hx').minDist h' := by
  intro qDen δ C rp dminHat D x'
  set I := x.toInstance hx
  have hIpos : 0 < I.n := hpos
  set Dmin := I.minDist hIpos
  set Dmax := I.maxDist hIpos
  have hC1 : 1 ≤ C := one_le_boundedDistConst hε0 (by linarith)
  have hqDen_ge : 1 / ε ≤ (qDen : ℝ) := Nat.le_ceil (1 / ε)
  have hqDen_ge2 : 2 ≤ qDen := by
    have : (2 : ℝ) ≤ (qDen : ℝ) := by
      have h1 : (2 : ℝ) ≤ 1 / ε := (le_div_iff₀ hε0).mpr (by linarith)
      linarith
    exact_mod_cast this
  have hqDenR_pos : (0 : ℝ) < (qDen : ℝ) := by exact_mod_cast (by omega : 0 < qDen)
  have hδ0 : 0 < δ := div_pos one_pos hqDenR_pos
  have hδ_le_ε : δ ≤ ε := by
    dsimp only [δ]; rw [div_le_iff₀ hqDenR_pos]
    rw [div_le_iff₀ hε0] at hqDen_ge; linarith
  have hδ1 : δ ≤ 1 / 2 := hδ_le_ε.trans hε1
  obtain ⟨hDmin, hDmax⟩ := hbd hIpos
  have hdminSq : (minRatSqDist x : ℝ) = Dmin ^ 2 := minRatSqDist_eq_minDist_sq x hx hpos
  obtain ⟨hd_pos, hrad0, hrad_last, hrad_step, hang_step⟩ :=
    RatPolarParams.ofEpsC_grid_props hδ0 hδ1 hC1 hDmin hDmax x.1 hdminSq
  set G : PolarGrid := rp.toPolarGrid x.1 dminHat hd_pos
  have hD_pos : 0 < D := demandCommonDen_pos x
  have hDq_pos : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD_pos
  set smallTagged := manyToursSmallTagged rp qDen x dminHat D
  have hitem_props : ∀ it ∈ manyToursItems rp qDen algTSP x dminHat D,
      (1 : ℚ) / (qDen : ℚ) ≤ it.1.2 ∧ it.1.2 ≤ 1 ∧
      Dmin / 2 ≤ dist (ratPointToPlane it.1.1) (ratPointToPlane x.1) ∧
      dist (ratPointToPlane it.1.1) (ratPointToPlane x.1) ≤ (C + 1) * Dmin := by
    intro it hit
    rcases List.mem_append.mp hit with hbig | hcl
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hbig
      have hf := List.mem_filter.mp he
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hf.1
      rw [List.length_zipIdx] at hk
      rw [List.getElem_zipIdx] at hget
      have he1 : e.1 = x.2[k]'hk := by rw [← hget]
      have hge : (1 : ℚ) / (qDen : ℚ) ≤ e.1.2 := of_decide_eq_true hf.2
      have hle1 : e.1.2 ≤ 1 := (hx _ (he1 ▸ List.getElem_mem hk)).2
      have hd_lo : Dmin ≤ dist (ratPointToPlane e.1.1) (ratPointToPlane x.1) := by
        rw [he1]
        have h := I.minDist_le hIpos ⟨k, hk⟩
        rw [CVRPInstance.depotDist_eq] at h
        exact h
      have hd_hi : dist (ratPointToPlane e.1.1) (ratPointToPlane x.1) ≤ Dmax := by
        rw [he1]
        have h := I.le_maxDist hIpos ⟨k, hk⟩
        rw [CVRPInstance.depotDist_eq] at h
        exact h
      exact ⟨hge, hle1, by linarith, by linarith⟩
    · obtain ⟨ij, hij, hcl_ij⟩ := List.mem_flatMap.mp hcl
      set Qij := (smallTagged.filter fun t => decide (t.1 = ij)).map Prod.snd
      have hQlt : ∀ u ∈ Qij, u.1 < x.2.length := fun _ hu =>
        smallTagged_cell_mem_lt rp qDen x dminHat D ij hu
      obtain ⟨htour_perm, _⟩ :=
        cellTspTour_spec hδ0 halgTSP x hx Qij hQlt (List.Perm.refl _)
      set tour := cellTspTour algTSP x Qij
      obtain ⟨hfl, hne, goodSegs, badSegs, hsegs_eq, _, hgood_ge, hbad_lt, hgood_lt⟩ :=
        greedySegsNat_spec qDen D tour
      obtain ⟨seg, hseg, rfl⟩ := List.mem_map.mp hcl_ij
      have htour_small : ∀ u ∈ tour, u.2 * qDen < D := fun u hu => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp (htour_perm.subset hu)
        obtain ⟨en, hen, rfl⟩ := List.mem_map.mp (List.mem_filter.mp he).1
        have hflt := List.mem_filter.mp hen
        obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hflt.1
        rw [List.length_zipIdx] at hk
        rw [List.getElem_zipIdx] at hget
        have hen1 : en.1 = x.2[k]'hk := by rw [← hget]
        have hqlt : en.1.2 < (1 : ℚ) / (qDen : ℚ) := of_decide_eq_true hflt.2
        have hmem_en : en.1 ∈ x.2 := hen1 ▸ List.getElem_mem hk
        have hnd := natDem_div_eq_rat hD_pos (hx _ hmem_en).1 (dvd_demandCommonDen_of_mem hmem_en)
        have hltQ : ((natDem D en.1.2 : ℕ) : ℚ) / (D : ℚ) < (1 : ℚ) / (qDen : ℚ) :=
          hnd.symm ▸ hqlt
        have hqDenQ : (0 : ℚ) < (qDen : ℚ) := by exact_mod_cast (by omega : 0 < qDen)
        rw [div_lt_div_iff₀ hDq_pos hqDenQ, one_mul] at hltQ
        exact_mod_cast hltQ
      set s := (seg.map Prod.snd).sum
      have hs_lt_2D : s * qDen < 2 * D := by
        rw [hsegs_eq] at hseg
        rcases List.mem_append.mp hseg with hg | hb
        · exact hgood_lt htour_small seg hg
        · have hblt := hbad_lt seg hb
          dsimp only [s]; omega
      have h1q_le1 : (1 : ℚ) / (qDen : ℚ) ≤ 1 := by
        have hq1 : (1 : ℚ) ≤ (qDen : ℚ) := by exact_mod_cast (by omega : 1 ≤ qDen)
        exact (div_le_one (by positivity : (0 : ℚ) < (qDen : ℚ))).mpr hq1
      have hdQ_bounds :
          (1 : ℚ) / (qDen : ℚ) ≤
            (if D ≤ s * qDen then (s : ℚ) / (D : ℚ) else (1 : ℚ) / (qDen : ℚ)) ∧
          (if D ≤ s * qDen then (s : ℚ) / (D : ℚ) else (1 : ℚ) / (qDen : ℚ)) ≤ 1 := by
        split_ifs with hge
        · constructor
          · have hqDenQ : (0 : ℚ) < (qDen : ℚ) := by exact_mod_cast (by omega : 0 < qDen)
            rw [div_le_div_iff₀ hqDenQ hDq_pos, one_mul]
            exact_mod_cast hge
          · rw [div_le_one hDq_pos]
            have hs_le_D : s ≤ D := by
              have : s * 2 ≤ s * qDen := Nat.mul_le_mul_left s hqDen_ge2
              omega
            exact_mod_cast hs_le_D
        · exact ⟨le_rfl, h1q_le1⟩
      have hseg_ne := hne seg hseg
      cases hseg_eq : seg with
      | nil => exact absurd hseg_eq hseg_ne
      | cons u0 us =>
        have hu0_Q : u0 ∈ Qij :=
          htour_perm.subset (hfl ▸ List.mem_flatten.mpr ⟨seg, hseg, hseg_eq ▸ List.mem_cons_self⟩)
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hu0_Q
        have hf := List.mem_filter.mp he
        have heq_ij : e.1 = ij := of_decide_eq_true hf.2
        obtain ⟨en, hen, rfl⟩ := List.mem_map.mp hf.1
        obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp (List.mem_filter.mp hen).1
        rw [List.length_zipIdx] at hk
        rw [List.getElem_zipIdx] at hget
        have hen1 : en.1 = x.2[k]'hk := by rw [← hget]
        have hlt := rp.closestRatCenter_lt x.1 dminHat en.1.1
        have hd_lo : Dmin ≤ dist (ratPointToPlane en.1.1) G.depot := by
          rw [hen1]
          have h := I.minDist_le hIpos ⟨k, hk⟩
          rw [CVRPInstance.depotDist_eq] at h
          exact h
        have hd_hi : dist (ratPointToPlane en.1.1) G.depot ≤ Dmax := by
          rw [hen1]
          have h := I.le_maxDist hIpos ⟨k, hk⟩
          rw [CVRPInstance.depotDist_eq] at h
          exact h
        obtain ⟨idx', hclose'⟩ := G.exists_close_pt hDmin hδ0 hδ1 hC1 hDmax
          hrad0 hrad_last hrad_step hang_step hd_lo hd_hi
        set idx0 : Fin rp.N1 × Fin rp.N2 :=
          (⟨(rp.closestRatCenter x.1 dminHat en.1.1).1, hlt.1⟩,
           ⟨(rp.closestRatCenter x.1 dminHat en.1.1).2, hlt.2⟩)
        have hmin_d := rp.closestRatCenter_min_dist x.1 dminHat hd_pos en.1.1 idx'
        have hdist_z : dist (ratPointToPlane en.1.1)
            (ratPointToPlane (rp.ratCenter x.1 dminHat ij.1 ij.2)) ≤ δ ^ 2 * Dmin / 4 := by
          have hcz := rp.ratPointToPlane_ratCenter x.1 dminHat hd_pos idx0
          have h1 : rp.ratCenter x.1 dminHat idx0.1.1 idx0.2.1 =
              rp.ratCenter x.1 dminHat ij.1 ij.2 := by
            have hx1 : idx0.1.1 = ij.1 := congrArg Prod.fst heq_ij
            have hx2 : idx0.2.1 = ij.2 := congrArg Prod.snd heq_ij
            rw [hx1, hx2]
          rw [h1] at hcz
          rw [hcz]
          exact hmin_d.trans hclose'
        have htri_lo := dist_triangle (ratPointToPlane en.1.1)
          (ratPointToPlane (rp.ratCenter x.1 dminHat ij.1 ij.2)) (ratPointToPlane x.1)
        have htri_hi := dist_triangle
          (ratPointToPlane (rp.ratCenter x.1 dminHat ij.1 ij.2))
          (ratPointToPlane en.1.1) (ratPointToPlane x.1)
        rw [dist_comm (ratPointToPlane (rp.ratCenter x.1 dminHat ij.1 ij.2))
          (ratPointToPlane en.1.1)] at htri_hi
        have hδsq_le : δ ^ 2 ≤ 1 / 4 := by nlinarith
        have hδsq : δ ^ 2 * Dmin / 4 ≤ Dmin / 2 := by nlinarith
        have hd_lo' : Dmin ≤ dist (ratPointToPlane en.1.1) (ratPointToPlane x.1) := hd_lo
        have hd_hi' : dist (ratPointToPlane en.1.1) (ratPointToPlane x.1) ≤ Dmax := hd_hi
        exact ⟨hdQ_bounds.1, hdQ_bounds.2, by linarith, by linarith⟩
  have hx' : x'.ValidNonneg := by
    intro p hp
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hp
    have hp' := hitem_props it hit
    exact ⟨le_trans (by positivity) hp'.1, hp'.2.1⟩
  refine ⟨hx', ?_, ?_⟩
  · intro v
    change δ ≤ ((x'.2.get v).2 : ℝ)
    have hmem : x'.2.get v ∈ x'.2 := List.get_mem x'.2 v
    obtain ⟨it, hit, hEq⟩ := List.mem_map.mp hmem
    have hge : (1 : ℚ) / (qDen : ℚ) ≤ it.1.2 := (hitem_props it hit).1
    have hgeR : (((1 : ℚ) / (qDen : ℚ) : ℚ) : ℝ) ≤ (it.1.2 : ℝ) := by exact_mod_cast hge
    simpa [δ, hEq] using hgeR
  · intro h'
    obtain ⟨vmin, hvmin⟩ := (x'.toInstance hx').exists_depotDist_eq_minDist h'
    obtain ⟨vmax, hvmax⟩ := (x'.toInstance hx').exists_depotDist_eq_maxDist h'
    obtain ⟨it1, hit1, hEq1⟩ := List.mem_map.mp (List.get_mem x'.2 vmin)
    obtain ⟨it2, hit2, hEq2⟩ := List.mem_map.mp (List.get_mem x'.2 vmax)
    have hmin_ge : Dmin / 2 ≤ (x'.toInstance hx').minDist h' := by
      rw [← hvmin, CVRPInstance.depotDist_eq]
      change Dmin / 2 ≤ dist (ratPointToPlane (x'.2.get vmin).1) (ratPointToPlane x.1)
      rw [← hEq1]; exact (hitem_props it1 hit1).2.2.1
    have hmax_le : (x'.toInstance hx').maxDist h' ≤ (C + 1) * Dmin := by
      rw [← hvmax, CVRPInstance.depotDist_eq]
      change dist (ratPointToPlane (x'.2.get vmax).1) (ratPointToPlane x.1) ≤ (C + 1) * Dmin
      rw [← hEq2]; exact (hitem_props it2 hit2).2.2.2
    refine ⟨by linarith, ?_⟩
    nlinarith

/-- Splicing any feasible solution `S'` of the coarse instance `I'` via `expandTour` yields a
feasible solution `S` of `I` with `solCost I S ≤ solCost I' S' + W`. -/
theorem expandSol_feasible_and_cost {δ : ℝ} (hδ : 0 < δ) {algTSP : RatCVRPInput → CVRPSolution}
    (halgTSP : ∀ (y : RatCVRPInput) (hy : y.ValidNonneg),
      (y.toInstance hy).totalDemand ≤ 1 →
      Feasible (y.toInstance hy) (algTSP y) ∧
        (algTSP y).length ≤ 1 ∧
        solCost (y.toInstance hy) (algTSP y) ≤ (1 + δ) * opt (y.toInstance hy))
    (rp : RatPolarParams) (qDen : ℕ) (hqDen : 0 < qDen)
    (x : RatCVRPInput) (hx : x.ValidNonneg) (dminHat : ℚ) (D : ℕ)
    (hD : D = demandCommonDen x)
    (hx' : (manyToursCoarseInput rp qDen algTSP x dminHat D).ValidNonneg)
    {S' : CVRPSolution}
    (hS' : Feasible ((manyToursCoarseInput rp qDen algTSP x dminHat D).toInstance hx') S') :
    let items := manyToursItems rp qDen algTSP x dminHat D
    let S := S'.map (expandTour items)
    Feasible (x.toInstance hx) S ∧
      solCost (x.toInstance hx) S ≤
        solCost ((manyToursCoarseInput rp qDen algTSP x dminHat D).toInstance hx') S' +
          clusteringCost rp qDen algTSP x hx dminHat D := by
  intro items S
  set I := x.toInstance hx
  set x' := manyToursCoarseInput rp qDen algTSP x dminHat D
  set I' := x'.toInstance hx'
  have hI'_n : I'.n = items.length := List.length_map _
  obtain ⟨hit_ne, hit_perm⟩ := manyToursItems_partition hδ halgTSP rp qDen x hx dminHat D
  have hD_pos : 0 < D := hD ▸ demandCommonDen_pos x
  have hDR_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have hqDenR_pos : (0 : ℝ) < (qDen : ℝ) := by exact_mod_cast hqDen
  have hitem_dem : ∀ it ∈ items, (it.2.map I.demandNat).sum ≤ (it.1.2 : ℝ) := by
    intro it hit
    rcases List.mem_append.mp hit with hbig | hcl
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hbig
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp (List.mem_filter.mp he).1
      rw [List.length_zipIdx] at hk
      rw [List.getElem_zipIdx] at hget
      have he1 : e.1 = x.2[k]'hk := by rw [← hget]
      have he2 : e.2 = k := by rw [← hget]; simp
      simp only [List.map_singleton, List.sum_singleton, he2, I.demandNat_of_lt hk]
      change ((x.2[k]'hk).2 : ℝ) ≤ (e.1.2 : ℝ)
      rw [he1]
    · obtain ⟨ij, _, hcl_ij⟩ := List.mem_flatMap.mp hcl
      obtain ⟨seg, hseg, rfl⟩ := List.mem_map.mp hcl_ij
      set Qij := ((manyToursSmallTagged rp qDen x dminHat D).filter fun t => decide (t.1 = ij)).map
        Prod.snd
      have hQlt : ∀ u ∈ Qij, u.1 < x.2.length := fun _ hu =>
        smallTagged_cell_mem_lt rp qDen x dminHat D ij hu
      obtain ⟨htour_perm, _⟩ := cellTspTour_spec hδ halgTSP x hx Qij hQlt (List.Perm.refl _)
      obtain ⟨hfl, _, _⟩ := greedySegsNat_spec qDen D (cellTspTour algTSP x Qij)
      have hseg_sum : ((seg.map Prod.fst).map I.demandNat).sum =
          ((seg.map Prod.snd).sum : ℝ) / (D : ℝ) := by
        have hsum_div : ∀ (l : List (ℕ × ℕ)),
            ((l.map Prod.snd).sum : ℝ) / (D : ℝ) = (l.map fun u => (u.2 : ℝ) / (D : ℝ)).sum := by
          intro l; induction l with
          | nil => simp
          | cons a as ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div, ih]
        rw [List.map_map, hsum_div]
        refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
        have huQ : u ∈ Qij :=
          htour_perm.subset (hfl ▸ List.mem_flatten.mpr ⟨seg, hseg, hu⟩)
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp huQ
        obtain ⟨en, hen, rfl⟩ := List.mem_map.mp (List.mem_filter.mp he).1
        obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp (List.mem_filter.mp hen).1
        rw [List.length_zipIdx] at hk
        rw [List.getElem_zipIdx] at hget
        have hen1 : en.1 = x.2[k]'hk := by rw [← hget]
        have hen2 : en.2 = k := by rw [← hget]; simp
        have hmem_en : en.1 ∈ x.2 := hen1 ▸ List.getElem_mem hk
        have hdvd : en.1.2.den ∣ D := hD ▸ dvd_demandCommonDen_of_mem hmem_en
        have hreal := natDem_div_eq_real hD_pos (hx _ hmem_en).1 hdvd
        simp only [Function.comp_apply, hen2, I.demandNat_of_lt hk]
        change ((x.2[k]'hk).2 : ℝ) = ((natDem D en.1.2 : ℕ) : ℝ) / (D : ℝ)
        rw [← hen1, hreal]
      dsimp only
      rw [hseg_sum]
      by_cases hge : D ≤ (seg.map Prod.snd).sum * qDen
      · simp only [hge, ↓reduceIte, Rat.cast_div, Rat.cast_natCast, le_refl]
      · simp only [hge, ↓reduceIte, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
        have hlt : (seg.map Prod.snd).sum * qDen < D := Nat.lt_of_not_le hge
        have hltR : ((seg.map Prod.snd).sum : ℝ) * (qDen : ℝ) ≤ (D : ℝ) := by exact_mod_cast hlt.le
        rw [div_le_div_iff₀ hDR_pos hqDenR_pos, one_mul]
        exact hltR
  have hfeas : Feasible I S := by
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
      have ht'_ne := hS'.nonempty_tours t' ht'
      cases ht'eq : t' with
      | nil => exact absurd ht'eq ht'_ne
      | cons k ks =>
        have hk : k < items.length := hI'_n ▸ hS'.mem_lt ht' (ht'eq ▸ List.mem_cons_self)
        have hget : items.getD k (((0, 0), 0), []) = items[k]'hk := getD_of_lt _ _ hk
        have hne_k := hit_ne (items[k]'hk) (List.getElem_mem hk)
        simp only [expandTour_eq, List.flatMap_cons, hget]
        exact fun hnil => hne_k (List.append_eq_nil_iff.mp hnil).1
    · have hflat : ∀ L : CVRPSolution,
          (L.map (expandTour items)).flatten =
            L.flatten.flatMap fun k => (items.getD k (((0, 0), 0), [])).2 := fun L => by
        induction L with
        | nil => simp
        | cons t ts ih => simp [expandTour_eq, List.flatten_cons, List.flatMap_append, ih]
      have hrng_flat :
          ((List.range items.length).flatMap fun k => (items.getD k (((0, 0), 0), [])).2) =
            (items.map Prod.snd).flatten := by
        rw [List.flatten_eq_flatMap]
        have h1 : (List.range items.length).map (fun k => items.getD k (((0, 0), 0), [])) =
            items := by
          refine List.ext_getElem (by simp) fun i hi1 hi2 => by
            simp only [List.getElem_map, List.getElem_range]
            exact getD_of_lt _ _ hi2
        conv_rhs => rw [← h1]
        simp only [List.map_map, List.flatMap_map]
        rfl
      rw [show S = S'.map (expandTour items) from rfl, hflat S']
      have hcov : S'.flatten.Perm (List.range items.length) := hI'_n ▸ hS'.covers_exact
      exact (hcov.flatMap (fun _ _ => List.Perm.refl _)).trans (by rw [hrng_flat]; exact hit_perm)
    · intro t ht
      obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
      have hcap' := hS'.cap t' ht'
      rw [tourDemand_eq] at hcap'
      rw [tourDemand_eq]
      rw [expandTour_eq]
      rw [List.map_flatMap, sum_flatMap_real]
      have hle : (t'.map fun k => ((items.getD k (((0, 0), 0), [])).2.map I.demandNat).sum).sum ≤
          (t'.map I'.demandNat).sum := by
        refine List.sum_le_sum fun k hk => ?_
        have hk_lt : k < items.length := hI'_n ▸ hS'.mem_lt ht' hk
        have hk' : k < I'.n := hI'_n ▸ hk_lt
        rw [getD_of_lt _ _ hk_lt, I'.demandNat_of_lt hk']
        have h1 := hitem_dem (items[k]'hk_lt) (List.getElem_mem hk_lt)
        have h2 : I'.demand ⟨k, hk'⟩ = ((items[k]'hk_lt).1.2 : ℝ) := by
          change ((x'.2[k]'hk').2 : ℝ) = ((items[k]'hk_lt).1.2 : ℝ)
          simp [x', manyToursCoarseInput_eq, items]
        rwa [h2]
      exact hle.trans hcap'
  refine ⟨hfeas, ?_⟩
  let connOf (k : ℕ) : ℝ :=
    segConnCost (ratPointToPlane (items.getD k (((0, 0), 0), [])).1.1)
      ((items.getD k (((0, 0), 0), [])).2.map I.posNat)
  have htour_le : ∀ t' ∈ S',
      tourCost I (expandTour items t') ≤ tourCost I' t' + (t'.map connOf).sum := by
    intro t' ht'
    have ht'_ne := hS'.nonempty_tours t' ht'
    rw [tourCost_eq, tourCost_eq]
    have hexp_ne : (expandTour items t').map I.posNat ≠ [] := by
      have := hfeas.nonempty_tours _ (List.mem_map_of_mem ht')
      simp [this]
    have hmap'_ne : t'.map I'.posNat ≠ [] := by simp [ht'_ne]
    rw [tourCostPoints_eq_walkCostPoints hexp_ne, tourCostPoints_eq_walkCostPoints hmap'_ne]
    let pairList := t'.map fun k =>
      (ratPointToPlane (items.getD k (((0, 0), 0), [])).1.1,
        (items.getD k (((0, 0), 0), [])).2.map I.posNat)
    have hpair_ne : ∀ it ∈ pairList, it.2 ≠ [] := fun it hit => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hit
      have hk_lt : k < items.length := hI'_n ▸ hS'.mem_lt ht' hk
      rw [getD_of_lt _ _ hk_lt]
      simp [hit_ne (items[k]'hk_lt) (List.getElem_mem hk_lt)]
    have hwalk := walkCostPoints_flatMap_le pairList hpair_ne I.depot I.depot
    have hfl_eq : pairList.flatMap Prod.snd = (expandTour items t').map I.posNat := by
      dsimp only [pairList]; rw [expandTour_eq]
      rw [List.flatMap_map, List.map_flatMap]
    have hfst_eq : pairList.map Prod.fst = t'.map I'.posNat := by
      dsimp only [pairList]; rw [List.map_map]
      refine List.map_congr_left fun k hk => ?_
      have hk_lt : k < items.length := hI'_n ▸ hS'.mem_lt ht' hk
      have hk' : k < I'.n := hI'_n ▸ hk_lt
      simp only [Function.comp_apply]
      rw [getD_of_lt _ _ hk_lt, I'.posNat_of_lt hk']
      change ratPointToPlane (items[k]'hk_lt).1.1 = ratPointToPlane (x'.2[k]'hk').1
      simp [x', manyToursCoarseInput_eq, items]
    have hconn_eq : (pairList.map fun it => segConnCost it.1 it.2).sum = (t'.map connOf).sum := by
      dsimp only [pairList, connOf]; rw [List.map_map]; rfl
    have hdep_eq : I'.depot = I.depot := rfl
    rw [hfl_eq, hfst_eq, hconn_eq, ← hdep_eq] at hwalk
    exact hwalk
  have hsum_tours : solCost I S ≤ solCost I' S' + (S'.flatten.map connOf).sum := by
    rw [solCost_eq, solCost_eq]
    dsimp only [S]
    rw [List.map_map]
    have h1 : (S'.map (tourCost I ∘ expandTour items)).sum ≤
        (S'.map fun t' => tourCost I' t' + (t'.map connOf).sum).sum :=
      List.sum_le_sum fun t' ht' => htour_le t' ht'
    have hsplit : ∀ L : List (List ℕ),
        (L.map fun t' => tourCost I' t' + (t'.map connOf).sum).sum =
          (L.map (tourCost I')).sum + (L.flatten.map connOf).sum := by
      intro L; induction L with
      | nil => simp
      | cons t ts ih =>
        simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.map_append,
          List.sum_append, ih]
        ring
    rw [hsplit] at h1
    exact h1
  have hconn_eq_W : (S'.flatten.map connOf).sum =
      clusteringCost rp qDen algTSP x hx dminHat D := by
    have hcov : S'.flatten.Perm (List.range items.length) := hI'_n ▸ hS'.covers_exact
    rw [(hcov.map connOf).sum_eq]
    have hrng_eq : (List.range items.length).map connOf =
        items.map fun it => segConnCost (ratPointToPlane it.1.1) (it.2.map I.posNat) := by
      refine List.ext_getElem (by simp) fun i hi1 hi2 => by
        have hi_lt : i < items.length := by simpa using hi2
        simp only [List.getElem_map, List.getElem_range, connOf]
        rw [getD_of_lt _ _ hi_lt]
    rw [hrng_eq, clusteringCost_eq]
    dsimp only [items]; rw [manyToursItems_eq]
    rw [List.map_append, List.sum_append]
    have hbig0 :
        (((x.2.zipIdx.filter fun e => decide ((1 : ℚ) / (qDen : ℚ) ≤ e.1.2)).map
          fun e => (e.1, [e.2])).map fun it =>
            segConnCost (ratPointToPlane it.1.1) (it.2.map I.posNat)).sum = 0 := by
      refine List.sum_eq_zero fun r hr => ?_
      obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hr
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hit
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp (List.mem_filter.mp he).1
      rw [List.length_zipIdx] at hk
      rw [List.getElem_zipIdx] at hget
      have he1 : e.1 = x.2[k]'hk := by rw [← hget]
      have he2 : e.2 = k := by rw [← hget]; simp
      simp only [List.map_singleton, he2, I.posNat_of_lt hk]
      have hpt : I.pos ⟨k, hk⟩ = ratPointToPlane e.1.1 := by rw [he1]; rfl
      rw [hpt, segConnCost_singleton_self]
    rw [hbig0, zero_add]
  linarith

end Papers.arxiv_2209_05520
