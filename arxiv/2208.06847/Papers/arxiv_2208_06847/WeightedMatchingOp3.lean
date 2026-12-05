module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor V. Fomin, Petr A. Golovach, Tanmay
   Inamdar, Nidhi Purohit, Saket Saurabh, "Exact Exponential Algorithms for Clustering
   Problems", arXiv:2208.06847, https://arxiv.org/abs/2208.06847. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06847.WeightedMatchingOps12
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Operation 3 (Dual Update & Tutte Infeasibility) and Full Step Theorems

Proves Tutte infeasibility when all dual-step candidates vanish (`op3_tutte_infeasible`),
`DualInv` preservation and strict `totalPotential` progress under the integral dual update
(`op3_preserves_and_progress`), and combines Operations 1–3 into the top-level step theorems
`dualInv_dualStep` and `dualStep_progress`.
-/

public section

namespace Papers.arxiv_2208_06847

open Finset SimpleGraph Cslib.Complexity Turing.MultiTapeTM

/-! ### Helper: `2 * numVD - D.length` Sum Identity -/

private theorem two_mul_numVD_sub_len_eq_sum' {G : WeightedGraph} {st : DualState}
    (hV : BlossomFamilyValid G.numVerts st.blossoms) :
    2 * numVD G st - (computeD (contractedTightGraph G st.y st.blossoms)).length =
      ∑ r ∈ (computeD (contractedTightGraph G st.y st.blossoms)).toFinset,
        (2 * (fiberNodes G.numVerts st.blossoms r).length - 1) := by
  set H := contractedTightGraph G st.y st.blossoms
  set D := computeD H
  have hge1 : ∀ r ∈ D.toFinset, 1 ≤ (fiberNodes G.numVerts st.blossoms r).length := fun r hr ↦ by
    have hrS := H.toSimpleGraph.gallaiEdmondsD_subset H.vertices.toFinset
      ((mem_computeD_iff H r).mp (List.mem_toFinset.mp hr))
    obtain ⟨q, hq⟩ := odd_length_fiberNodes hV (List.mem_toFinset.mp hrS)
    omega
  have hsum :
      (∑ r ∈ D.toFinset, (2 * (fiberNodes G.numVerts st.blossoms r).length - 1)) + D.toFinset.card =
        2 * ∑ r ∈ D.toFinset, (fiberNodes G.numVerts st.blossoms r).length := by
    have hcard : D.toFinset.card = ∑ _ ∈ D.toFinset, 1 := by simp
    rw [Finset.mul_sum, hcard, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have h1 := hge1 r hr; omega
  have hlenD : D.length = D.toFinset.card := (List.toFinset_card_of_nodup (nodup_computeD H)).symm
  have hVD : numVD G st = ∑ r ∈ D.toFinset, (fiberNodes G.numVerts st.blossoms r).length :=
    numVD_eq_sum_fiber
  rw [hlenD, hVD]
  omega

private theorem even_inBlossom_card' {G : WeightedGraph} (hG : G.IsValid)
    (M : GraphPM (G.toSimpleGraph hG)) (B : List ℕ) :
    Even (Finset.univ.filter fun u : Fin G.numVerts ↦ u.1 ∈ B ∧ (M.partner u).1 ∈ B).card := by
  let S : Finset (Fin G.numVerts) :=
    Finset.univ.filter fun u : Fin G.numVerts ↦ u.1 ∈ B ∧ (M.partner u).1 ∈ B
  let H := G.toSimpleGraph hG
  let m : Fin G.numVerts → Option (Fin G.numVerts) :=
    fun u ↦ if u ∈ S then some (M.partner u) else none
  have hm : H.IsMatchOn S m := by
    refine ⟨fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩
    · simp only [m] at huv; split_ifs at huv with hu; cases huv
      have hpS : M.partner u ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, M.involutive u] at hu ⊢
        exact ⟨hu.2, hu.1⟩
      exact ⟨hu, hpS, M.adj_partner u⟩
    · simp only [m] at huv ⊢; split_ifs at huv with hu; cases huv
      have hpS : M.partner u ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, M.involutive u] at hu ⊢
        exact ⟨hu.2, hu.1⟩
      simp [hpS, M.involutive u]
  have hcard : matchedOn S m = S.card := by
    rw [matchedOn_def]; have hfilt : S.filter (fun u ↦ (m u).isSome) = S := by ext u; simp [m]
    rw [hfilt]
  exact hcard ▸ even_matchedOn hm

/-! ### Tutte Infeasibility Certificate -/

/-- When `D ≠ ∅`, all `D`-components are singletons, and all three dual-step candidate lists are
empty, Tutte's odd-component condition certifies that `G` has no perfect matching. -/
private theorem op3_tutte_infeasible {G : WeightedGraph} (hG : G.IsValid) {st : DualState}
    (hInv : DualInv G st)
    (hDne : (computeD (contractedTightGraph G st.y st.blossoms)).isEmpty = false)
    (hsing : (computeDComps (contractedTightGraph G st.y st.blossoms)
      (computeD (contractedTightGraph G st.y st.blossoms))).find?
      (fun K ↦ decide (1 < K.length)) = none)
    (hc1 : ∀ u < G.numVerts, ∀ v < G.numVerts,
      repNode st.blossoms u ∈ computeD (contractedTightGraph G st.y st.blossoms) →
      repNode st.blossoms v ∈ computeD (contractedTightGraph G st.y st.blossoms) →
      repNode st.blossoms u ≠ repNode st.blossoms v → G.wEdge u v = none)
    (hc2 : ∀ u < G.numVerts, ∀ v < G.numVerts,
      repNode st.blossoms u ∈ computeD (contractedTightGraph G st.y st.blossoms) →
      repNode st.blossoms v ∉ computeD (contractedTightGraph G st.y st.blossoms) →
      repNode st.blossoms v ∉ computeA (contractedTightGraph G st.y st.blossoms)
        (computeD (contractedTightGraph G st.y st.blossoms)) → G.wEdge u v = none)
    (hc3 : ∀ bz ∈ outermostBlossoms st.blossoms,
      bz.1.headD 0 ∉ computeA (contractedTightGraph G st.y st.blossoms)
        (computeD (contractedTightGraph G st.y st.blossoms))) :
    ¬ Nonempty (GraphPM (G.toSimpleGraph hG)) := by
  classical
  rintro ⟨M⟩
  obtain ⟨hV, _, _, _, _, _, _⟩ := hInv
  set H := contractedTightGraph G st.y st.blossoms
  set D := computeD H
  set A := computeA H D
  set S := H.vertices.toFinset
  have hDfin : D.toFinset = H.toSimpleGraph.gallaiEdmondsD S := toFinset_computeD H
  have hAfin : A.toFinset = H.toSimpleGraph.gallaiEdmondsA S := toFinset_computeA H
  have hcomp_eq : (H.toSimpleGraph.gallaiEdmondsComps S).card = D.toFinset.card := by
    have hsum : ∑ K ∈ H.toSimpleGraph.gallaiEdmondsComps S, K.card = D.toFinset.card := by
      rw [hDfin, ← (H.toSimpleGraph.gallaiEdmondsComps_props S).2.2.2,
        Finset.card_biUnion (H.toSimpleGraph.gallaiEdmondsComps_props S).2.2.1]
      rfl
    have hall1 : ∀ K ∈ H.toSimpleGraph.gallaiEdmondsComps S, K.card = 1 := fun K hK ↦ by
      obtain ⟨L, hL, rfl⟩ := List.mem_map.mp ((mem_computeDComps_toFinset_iff H K).mpr hK)
      have hnone := List.find?_eq_none.mp hsing L hL
      have hle1 : L.length ≤ 1 := by simpa using hnone
      obtain ⟨hnod, hne⟩ := nodup_of_mem_computeDComps (nodup_computeD H) hL
      rw [List.toFinset_card_of_nodup hnod]
      have hpos := List.length_pos_iff.mpr hne
      omega
    rw [Finset.sum_congr rfl hall1, Finset.sum_const, smul_eq_mul, mul_one] at hsum
    exact hsum
  have hAltD : A.toFinset.card < D.toFinset.card := by
    have hDpos : 0 < D.toFinset.card := by
      have hne : D ≠ [] := List.isEmpty_eq_false_iff.mp hDne
      rw [List.toFinset_card_of_nodup (nodup_computeD H)]
      exact List.length_pos_iff.mpr hne
    obtain ⟨d₀, hd₀⟩ := Finset.card_pos.mp hDpos
    obtain ⟨_, m₀, hm₀, hm₀max, hm₀d⟩ := mem_gallaiEdmondsD.mp (hDfin ▸ hd₀)
    have hltS : H.toSimpleGraph.maxMatchedOn S < S.card := by
      rw [← hm₀max, matchedOn_def]
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,
        fun h ↦ by
          have hd₀S := H.toSimpleGraph.gallaiEdmondsD_subset S (hDfin ▸ hd₀)
          have := h ▸ hd₀S; simp [hm₀d] at this⟩)
    have hstruc := (H.toSimpleGraph.gallai_edmonds_structure S).2
    rw [hcomp_eq, ← hAfin] at hstruc; omega
  have hA_sing : ∀ v < G.numVerts, repNode st.blossoms v ∈ A → v ∈ A := fun v _ hvA ↦ by
    cases ho : outerBlossom st.blossoms v with
    | none => rw [repNode_eq_of_outerBlossom_none ho] at hvA; exact hvA
    | some B =>
      obtain ⟨z, hB, hvB⟩ := (outerBlossom_eq_some_iff hV).mp ho
      exact absurd (repNode_of_mem_outermost hV hB hvB ▸ hvA) (hc3 (B, z) hB)
  have hexit : ∀ d ∈ D.toFinset, ∃ x : Fin G.numVerts,
      repNode st.blossoms x.1 = d ∧ (M.partner x).1 ∈ A.toFinset := fun d hd ↦ by
    have hdD : d ∈ D := List.mem_toFinset.mp hd
    have hdS := H.toSimpleGraph.gallaiEdmondsD_subset S ((mem_computeD_iff H d).mp hdD)
    have hdodd := odd_length_fiberNodes hV (List.mem_toFinset.mp hdS)
    set F := fiberNodes G.numVerts st.blossoms d
    have hF_nod : F.Nodup := (List.nodup_range).filter _
    have hF_lt : ∀ v ∈ F, v < G.numVerts := fun v hv ↦ List.mem_range.mp (List.mem_filter.mp hv).1
    have hF_card : (Finset.univ.filter fun u : Fin G.numVerts ↦ u.1 ∈ F).card = F.length := by
      rw [← List.toFinset_card_of_nodup hF_nod]
      refine Finset.card_bij (fun (u : Fin G.numVerts) _ ↦ u.1)
        (fun u hu ↦ List.mem_toFinset.mpr (Finset.mem_filter.mp hu).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun x hx ↦ ⟨⟨x, hF_lt x (List.mem_toFinset.mp hx)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.mem_toFinset.mp hx⟩, rfl⟩)
    have hsplit : (Finset.univ.filter fun u : Fin G.numVerts ↦ u.1 ∈ F ∧ (M.partner u).1 ∈ F).card +
        (Finset.univ.filter fun u : Fin G.numVerts ↦ u.1 ∈ F ∧ (M.partner u).1 ∉ F).card =
        F.length := by
      rw [← hF_card, ← Finset.card_union_of_disjoint]
      · congr 1; ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and]; tauto
      · rw [Finset.disjoint_filter]; intro u _ h1 h2; exact h2.2 h1.2
    obtain ⟨r, hr⟩ := even_inBlossom_card' hG M F
    obtain ⟨q, hq⟩ := hdodd
    have hne : (Finset.univ.filter fun u : Fin G.numVerts ↦
        u.1 ∈ F ∧ (M.partner u).1 ∉ F).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hx⟩ := hne
    obtain ⟨_, hxF, hpxNotF⟩ := Finset.mem_filter.mp hx
    have hrx : repNode st.blossoms x.1 = d := decide_eq_true_eq.mp (List.mem_filter.mp hxF).2
    have hrpx_ne : repNode st.blossoms (M.partner x).1 ≠ d := fun h ↦
      hpxNotF (List.mem_filter.mpr ⟨List.mem_range.mpr (M.partner x).2, decide_eq_true h⟩)
    have hadj : (G.wEdge x.1 (M.partner x).1).isSome = true := M.adj_partner x
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hadj
    have hrpx_A : repNode st.blossoms (M.partner x).1 ∈ A := by
      by_contra hnotA
      by_cases hDpx : repNode st.blossoms (M.partner x).1 ∈ D
      · have hnone := hc1 x.1 x.2 (M.partner x).1 (M.partner x).2 (hrx ▸ hdD) hDpx
          (hrx ▸ hrpx_ne.symm)
        rw [hw] at hnone; cases hnone
      · have hnone := hc2 x.1 x.2 (M.partner x).1 (M.partner x).2 (hrx ▸ hdD) hDpx hnotA
        rw [hw] at hnone; cases hnone
    exact ⟨x, hrx, List.mem_toFinset.mpr (hA_sing (M.partner x).1 (M.partner x).2 hrpx_A)⟩
  let f : ℕ → ℕ := fun d ↦ if hd : d ∈ D.toFinset then (M.partner (hexit d hd).choose).1 else 0
  have hmaps : Set.MapsTo f (D.toFinset : Set ℕ) (A.toFinset : Set ℕ) := fun d hd ↦ by
    have hd' : d ∈ D.toFinset := Finset.mem_coe.mp hd
    simp only [Finset.mem_coe, f, hd', ↓reduceDIte]; exact (hexit d hd').choose_spec.2
  have hinj : Set.InjOn f (D.toFinset : Set ℕ) := fun d₁ hd₁ d₂ hd₂ heq ↦ by
    have hd₁' : d₁ ∈ D.toFinset := Finset.mem_coe.mp hd₁
    have hd₂' : d₂ ∈ D.toFinset := Finset.mem_coe.mp hd₂
    simp only [f, hd₁', hd₂', ↓reduceDIte] at heq
    have hx := M.partner_bijective.1 (Fin.ext heq)
    rw [← (hexit d₁ hd₁').choose_spec.1, ← (hexit d₂ hd₂').choose_spec.1, hx]
  have hle : D.toFinset.card ≤ A.toFinset.card := Finset.card_le_card_of_injOn f hmaps hinj
  omega

/-! ### Operation 3: Dual Update Preservation & Progress -/

/-- **Operation 3**: integral dual update with `delta` preserves `DualInv G` and strictly increases
`totalPotential G`. -/
private theorem op3_preserves_and_progress {G : WeightedGraph} (hG : G.IsValid) {st : DualState}
    (hInv : DualInv G st)
    (hsing : (computeDComps (contractedTightGraph G st.y st.blossoms)
      (computeD (contractedTightGraph G st.y st.blossoms))).find?
      (fun K ↦ decide (1 < K.length)) = none)
    (hno0 : (outermostBlossoms st.blossoms).find?
      (fun bz ↦ (computeA (contractedTightGraph G st.y st.blossoms)
        (computeD (contractedTightGraph G st.y st.blossoms))).contains (bz.1.headD 0) &&
        decide (bz.2 = 0)) = none)
    {delta : ℤ}
    (hdelta_mem : delta ∈
      ((List.range G.numVerts).flatMap fun u ↦
        if (computeD (contractedTightGraph G st.y st.blossoms)).contains
            (repNode st.blossoms u) then
          (List.range G.numVerts).flatMap fun v ↦
            if decide (repNode st.blossoms u ≠ repNode st.blossoms v) &&
                (computeD (contractedTightGraph G st.y st.blossoms)).contains
                  (repNode st.blossoms v) then
              match G.wEdge u v with
              | none => []
              | some w => [halfNonneg ((2 * (w : ℤ)) - st.y.getD u 0 - st.y.getD v 0)]
            else []
        else []) ++
      ((List.range G.numVerts).flatMap fun u ↦
        if (computeD (contractedTightGraph G st.y st.blossoms)).contains
            (repNode st.blossoms u) then
          (List.range G.numVerts).flatMap fun v ↦
            if !(computeD (contractedTightGraph G st.y st.blossoms)).contains
                  (repNode st.blossoms v) &&
                !(computeA (contractedTightGraph G st.y st.blossoms)
                  (computeD (contractedTightGraph G st.y st.blossoms))).contains
                  (repNode st.blossoms v) then
              match G.wEdge u v with
              | none => []
              | some w => [(2 * (w : ℤ)) - st.y.getD u 0 - st.y.getD v 0]
            else []
        else []) ++
      (((outermostBlossoms st.blossoms).filter fun bz ↦
        (computeA (contractedTightGraph G st.y st.blossoms)
          (computeD (contractedTightGraph G st.y st.blossoms))).contains (bz.1.headD 0)).map
        fun bz ↦ halfNonneg bz.2))
    (hdelta_le1 : ∀ u < G.numVerts, ∀ v < G.numVerts, ∀ w, G.wEdge u v = some w →
      repNode st.blossoms u ∈ computeD (contractedTightGraph G st.y st.blossoms) →
      repNode st.blossoms v ∈ computeD (contractedTightGraph G st.y st.blossoms) →
      repNode st.blossoms u ≠ repNode st.blossoms v →
      delta ≤ halfNonneg (2 * (w : ℤ) - st.y.getD u 0 - st.y.getD v 0))
    (hdelta_le2 : ∀ u < G.numVerts, ∀ v < G.numVerts, ∀ w, G.wEdge u v = some w →
      repNode st.blossoms u ∈ computeD (contractedTightGraph G st.y st.blossoms) →
      repNode st.blossoms v ∉ computeD (contractedTightGraph G st.y st.blossoms) →
      repNode st.blossoms v ∉ computeA (contractedTightGraph G st.y st.blossoms)
        (computeD (contractedTightGraph G st.y st.blossoms)) →
      delta ≤ 2 * (w : ℤ) - st.y.getD u 0 - st.y.getD v 0)
    (hdelta_le3 : ∀ bz ∈ outermostBlossoms st.blossoms,
      bz.1.headD 0 ∈ computeA (contractedTightGraph G st.y st.blossoms)
        (computeD (contractedTightGraph G st.y st.blossoms)) →
      delta ≤ halfNonneg bz.2) :
    let H := contractedTightGraph G st.y st.blossoms
    let D := computeD H
    let A := computeA H D
    let outs := outermostBlossoms st.blossoms
    let y' := (List.range G.numVerts).map fun v ↦
      let r := repNode st.blossoms v
      if D.contains r then st.y.getD v 0 + delta
      else if A.contains r then st.y.getD v 0 - delta
      else st.y.getD v 0
    let blossoms' := st.blossoms.map fun bz ↦
      if outs.contains bz then
        let r := bz.1.headD 0
        if D.contains r then (bz.1, bz.2 + 2 * delta)
        else if A.contains r then (bz.1, bz.2 - 2 * delta)
        else bz
      else bz
    let st' : DualState := { y := y', blossoms := blossoms', done := 0 }
    DualInv G st' ∧ totalPotential G st < totalPotential G st' := by
  classical
  obtain ⟨hV, hF, hFC, ⟨p, hpar⟩, _, _, _⟩ := hInv
  set H := contractedTightGraph G st.y st.blossoms
  set D := computeD H
  set A := computeA H D
  set S := H.vertices.toFinset
  set outs := outermostBlossoms st.blossoms
  set y' := (List.range G.numVerts).map fun v ↦
    let r := repNode st.blossoms v
    if D.contains r then st.y.getD v 0 + delta
    else if A.contains r then st.y.getD v 0 - delta
    else st.y.getD v 0
  set blossoms' := st.blossoms.map fun bz ↦
    if outs.contains bz then
      let r := bz.1.headD 0
      if D.contains r then (bz.1, bz.2 + 2 * delta)
      else if A.contains r then (bz.1, bz.2 - 2 * delta)
      else bz
    else bz
  set st' : DualState := { y := y', blossoms := blossoms', done := 0 }
  have hDA_disj : ∀ r, r ∈ D → r ∉ A := fun r hrD hrA ↦
    Finset.disjoint_left.mp (H.toSimpleGraph.disjoint_gallaiEdmondsD_gallaiEdmondsA S)
      ((mem_computeD_iff H r).mp hrD) ((mem_computeA_iff H r).mp hrA)
  have hno_DD_tight : ∀ r₁ r₂, r₁ ∈ D → r₂ ∈ D → ¬H.toSimpleGraph.Adj r₁ r₂ :=
    fun r₁ r₂ hr₁ hr₂ hadj ↦ by
      have hr₁GE := (mem_computeD_iff H r₁).mp hr₁
      have hr₂GE := (mem_computeD_iff H r₂).mp hr₂
      obtain ⟨_, hCcl, _, hCun⟩ := H.toSimpleGraph.gallaiEdmondsComps_props S
      obtain ⟨K, hK, hr₁K⟩ := Finset.mem_biUnion.mp (hCun.symm ▸ hr₁GE)
      have hr₂K : r₂ ∈ K := hCcl K hK r₁ hr₁K r₂ hr₂GE hadj
      obtain ⟨L, hL, rfl⟩ := List.mem_map.mp ((mem_computeDComps_toFinset_iff H K).mpr hK)
      have hle1 : L.length ≤ 1 := by simpa using List.find?_eq_none.mp hsing L hL
      have hcard2 : 2 ≤ L.toFinset.card :=
        Finset.one_lt_card.mpr ⟨r₁, hr₁K, r₂, hr₂K, hadj.ne⟩
      have := L.toFinset_card_le; omega
  have hno_DC_tight : ∀ r₁ r₂, r₁ ∈ D → r₂ ∈ S → r₂ ∉ D → r₂ ∉ A → ¬H.toSimpleGraph.Adj r₁ r₂ :=
    fun r₁ r₂ hr₁ hr₂S hr₂D hr₂A hadj ↦
      hr₂A ((mem_computeA_iff H r₂).mpr (mem_gallaiEdmondsA.mpr
        ⟨hr₂S, fun h ↦ hr₂D ((mem_computeD_iff H r₂).mpr h),
          r₁, (mem_computeD_iff H r₁).mp hr₁, hadj⟩))
  -- Identify which candidate achieved delta and deduce 1 ≤ delta
  have hdelta_case :
      (∃ u < G.numVerts, ∃ v < G.numVerts, ∃ w, G.wEdge u v = some w ∧
        repNode st.blossoms u ∈ D ∧ repNode st.blossoms v ∈ D ∧
        repNode st.blossoms u ≠ repNode st.blossoms v ∧
        delta = halfNonneg (2 * (w : ℤ) - st.y.getD u 0 - st.y.getD v 0)) ∨
      (∃ u < G.numVerts, ∃ v < G.numVerts, ∃ w, G.wEdge u v = some w ∧
        repNode st.blossoms u ∈ D ∧ repNode st.blossoms v ∉ D ∧ repNode st.blossoms v ∉ A ∧
        delta = 2 * (w : ℤ) - st.y.getD u 0 - st.y.getD v 0) ∨
      (∃ bz ∈ outs, bz.1.headD 0 ∈ A ∧ delta = halfNonneg bz.2) := by
    rcases List.mem_append.mp hdelta_mem with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · left
        obtain ⟨u, hu, h1'⟩ := List.mem_flatMap.mp h1
        split_ifs at h1' with huD
        · obtain ⟨v, hv, h1''⟩ := List.mem_flatMap.mp h1'
          split_ifs at h1'' with hcond
          · obtain ⟨hne, hvD⟩ := Bool.and_eq_true _ _ |>.mp hcond
            cases hw : G.wEdge u v with
            | none => rw [hw] at h1''; cases h1''
            | some w =>
              rw [hw] at h1''
              exact ⟨u, List.mem_range.mp hu, v, List.mem_range.mp hv, w, hw,
                List.contains_iff_mem.mp huD, List.contains_iff_mem.mp hvD,
                decide_eq_true_eq.mp hne, List.mem_singleton.mp h1''⟩
          · cases h1''
        · cases h1'
      · right; left
        obtain ⟨u, hu, h2'⟩ := List.mem_flatMap.mp h2
        split_ifs at h2' with huD
        · obtain ⟨v, hv, h2''⟩ := List.mem_flatMap.mp h2'
          split_ifs at h2'' with hcond
          · obtain ⟨hvD, hvA⟩ := Bool.and_eq_true _ _ |>.mp hcond
            cases hw : G.wEdge u v with
            | none => rw [hw] at h2''; cases h2''
            | some w =>
              rw [hw] at h2''
              exact ⟨u, List.mem_range.mp hu, v, List.mem_range.mp hv, w, hw,
                List.contains_iff_mem.mp huD,
                (fun h ↦ by rw [List.contains_iff_mem.mpr h] at hvD; cases hvD),
                (fun h ↦ by rw [List.contains_iff_mem.mpr h] at hvA; cases hvA),
                List.mem_singleton.mp h2''⟩
          · cases h2''
        · cases h2'
    · right; right
      obtain ⟨bz, hbz, rfl⟩ := List.mem_map.mp h3
      obtain ⟨hbz_out, hbzA⟩ := List.mem_filter.mp hbz
      exact ⟨bz, hbz_out, List.contains_iff_mem.mp hbzA, rfl⟩
  have hdelta_pos : 1 ≤ delta := by
    rcases hdelta_case with ⟨u, hu, v, hv, w, hw, huD, hvD, hne, rfl⟩ |
        ⟨u, hu, v, hv, w, hw, huD, hvD, hvA, rfl⟩ | ⟨bz, hbz_out, hbzA, rfl⟩
    · have hbs0 := blossomSum_eq_zero_of_rep_ne hV hne
      have hfe := hF.2 u v w hw; rw [hbs0, sub_zero] at hfe
      have hneq : st.y.getD u 0 + st.y.getD v 0 ≠ 2 * (w : ℤ) := fun heq ↦
        hno_DD_tight _ _ huD hvD ((adj_contractedTightGraph_iff hG ..).mpr
          ⟨hne, u, hu, v, hv, rfl, rfl, by
            rw [isTightEdge_eq_of_wEdge_some hw, hbs0, sub_zero]; exact decide_eq_true heq⟩)
      have hpu := hpar u hu huD; have hpv := hpar v hv hvD
      rw [halfNonneg_eq_div_two (by omega)]; omega
    · have hne : repNode st.blossoms u ≠ repNode st.blossoms v := fun h ↦ hvD (h ▸ huD)
      have hbs0 := blossomSum_eq_zero_of_rep_ne hV hne
      have hfe := hF.2 u v w hw; rw [hbs0, sub_zero] at hfe
      have hrvS : repNode st.blossoms v ∈ S := by
        simp only [S, H, List.mem_toFinset, mem_contractedTightGraph_vertices_iff]
        exact ⟨repNode_lt hV hv, repNode_idem hV v⟩
      have hneq : st.y.getD u 0 + st.y.getD v 0 ≠ 2 * (w : ℤ) := fun heq ↦
        hno_DC_tight _ _ huD hrvS hvD hvA ((adj_contractedTightGraph_iff hG ..).mpr
          ⟨hne, u, hu, v, hv, rfl, rfl, by
            rw [isTightEdge_eq_of_wEdge_some hw, hbs0, sub_zero]; exact decide_eq_true heq⟩)
      omega
    · have hbz_mem := (List.mem_filter.mp hbz_out).1
      have hnot0 := List.find?_eq_none.mp hno0 bz hbz_out
      have hne0 : bz.2 ≠ 0 := fun h ↦ by
        rw [List.contains_iff_mem.mpr hbzA, h] at hnot0; simp at hnot0
      have hzpos := (hV.1 bz hbz_mem).2.2.2.2.1
      obtain ⟨q, hq⟩ := (hV.1 bz hbz_mem).2.2.2.2.2
      rw [halfNonneg_eq_div_two hzpos]; omega
  -- Blossom sets unchanged
  have hmap_fst : blossoms'.map Prod.fst = st.blossoms.map Prod.fst := by
    unfold blossoms'; rw [List.map_map]
    refine List.map_congr_left fun bz _ ↦ ?_
    dsimp only [Function.comp_apply]; split_ifs <;> rfl
  have hV' : BlossomFamilyValid G.numVerts blossoms' := by
    refine ⟨fun b' hb' ↦ ?_, hmap_fst ▸ hV.2.1, fun b₁ h₁ b₂ h₂ ↦ ?_⟩
    · obtain ⟨bz, hbz, rfl⟩ := List.mem_map.mp hb'
      have h1 := hV.1 bz hbz
      dsimp only
      split_ifs with hout hD hA
      · exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, by omega, h1.2.2.2.2.2.add ⟨delta, by ring⟩⟩
      · have hle := hdelta_le3 bz (List.contains_iff_mem.mp hout) (List.contains_iff_mem.mp hA)
        rw [halfNonneg_eq_div_two h1.2.2.2.2.1] at hle
        exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, by omega, h1.2.2.2.2.2.sub ⟨delta, by ring⟩⟩
      · exact h1
      · exact h1
    · obtain ⟨b₁', hb₁', rfl⟩ := List.mem_map.mp h₁
      obtain ⟨b₂', hb₂', rfl⟩ := List.mem_map.mp h₂
      have hf1 : (if outs.contains b₁' then
        if D.contains (b₁'.1.headD 0) then (b₁'.1, b₁'.2 + 2 * delta)
        else if A.contains (b₁'.1.headD 0) then (b₁'.1, b₁'.2 - 2 * delta)
        else b₁' else b₁').1 = b₁'.1 := by split_ifs <;> rfl
      have hf2 : (if outs.contains b₂' then
        if D.contains (b₂'.1.headD 0) then (b₂'.1, b₂'.2 + 2 * delta)
        else if A.contains (b₂'.1.headD 0) then (b₂'.1, b₂'.2 - 2 * delta)
        else b₂' else b₂').1 = b₂'.1 := by split_ifs <;> rfl
      rw [hf1, hf2]; exact hV.2.2 b₁' hb₁' b₂' hb₂'
  have hmem_fst : ∀ B, (∃ z, (B, z) ∈ blossoms') ↔ (∃ z, (B, z) ∈ st.blossoms) := fun B ↦ by
    have h1 : B ∈ blossoms'.map Prod.fst ↔ B ∈ st.blossoms.map Prod.fst := by rw [hmap_fst]
    simp only [List.mem_map, Prod.exists] at h1
    exact ⟨fun ⟨z, hz⟩ ↦ by obtain ⟨_, b, hab, rfl⟩ := h1.mp ⟨B, z, hz, rfl⟩; exact ⟨b, hab⟩,
      fun ⟨z, hz⟩ ↦ by obtain ⟨_, b, hab, rfl⟩ := h1.mpr ⟨B, z, hz, rfl⟩; exact ⟨b, hab⟩⟩
  have hout_fst : ∀ B, (∃ z, (B, z) ∈ outermostBlossoms blossoms') ↔
      (∃ z, (B, z) ∈ outermostBlossoms st.blossoms) := fun B ↦ by
    simp only [mem_outermostBlossoms_iff]
    constructor
    · rintro ⟨z, hz, hmax⟩
      obtain ⟨z₀, hz₀⟩ := (hmem_fst B).mp ⟨z, hz⟩
      refine ⟨z₀, hz₀, fun c hc ↦ ?_⟩
      obtain ⟨z', hz'⟩ := (hmem_fst c.1).mpr ⟨c.2, hc⟩
      exact hmax (c.1, z') hz'
    · rintro ⟨z₀, hz₀, hmax⟩
      obtain ⟨z, hz⟩ := (hmem_fst B).mpr ⟨z₀, hz₀⟩
      refine ⟨z, hz, fun c hc ↦ ?_⟩
      obtain ⟨z', hz'⟩ := (hmem_fst c.1).mp ⟨c.2, hc⟩
      exact hmax (c.1, z') hz'
  have hrep_eq : ∀ v, repNode blossoms' v = repNode st.blossoms v := fun v ↦ by
    cases ho : outerBlossom st.blossoms v with
    | none =>
      have ho' : outerBlossom blossoms' v = none :=
        (outerBlossom_eq_none_iff hV').mpr fun b hb hv ↦ by
          obtain ⟨z₀, hz₀⟩ := (hmem_fst b.1).mp ⟨b.2, hb⟩
          exact (outerBlossom_eq_none_iff hV).mp ho (b.1, z₀) hz₀ hv
      exact repNode_eq_of_outerBlossom_eq (ho'.trans ho.symm)
    | some B =>
      obtain ⟨z₀, hB₀, hvB⟩ := (outerBlossom_eq_some_iff hV).mp ho
      obtain ⟨z, hB⟩ := (hout_fst B).mpr ⟨z₀, hB₀⟩
      rw [repNode_of_mem_outermost hV' hB hvB, repNode_of_mem_outermost hV hB₀ hvB]
  have hy'_getD : ∀ v < G.numVerts, y'.getD v 0 =
      if D.contains (repNode st.blossoms v) then st.y.getD v 0 + delta
      else if A.contains (repNode st.blossoms v) then st.y.getD v 0 - delta
      else st.y.getD v 0 := fun v hv ↦ by
    unfold y'; rw [List.getD_eq_getElem _ _ (by simp [hv])]; simp
  have hbsum_same : ∀ u < G.numVerts, ∀ v < G.numVerts,
      repNode st.blossoms u = repNode st.blossoms v → u ≠ v →
      blossomSum blossoms' u v = blossomSum st.blossoms u v +
        (if D.contains (repNode st.blossoms u) then 2 * delta
         else if A.contains (repNode st.blossoms u) then -(2 * delta)
         else 0) := fun u _ v _ hreq hne ↦ by
    rcases (repNode_eq_iff hV).mp hreq with heq | ⟨bmax, hbmax, hub, hvb⟩
    · exact absurd heq hne
    · have hrmax := repNode_of_mem_outermost hV hbmax hub
      have huniq_out : ∀ bz ∈ st.blossoms, bz.1.contains u = true → bz.1.contains v = true →
          bz ∈ outs → bz = bmax := fun bz hbz hcu _ hbo ↦ by
        have heq1 : bz.1 = bmax.1 := by
          by_contra hneb
          exact Finset.disjoint_left.mp (outermost_disjoint hV hbo hbmax hneb)
            (List.mem_toFinset.mpr (List.contains_iff_mem.mp hcu)) (List.mem_toFinset.mpr hub)
        have h1 : ∀ l : List (List ℕ × ℤ), (l.map Prod.fst).Nodup →
            ∀ x ∈ l, ∀ y ∈ l, x.1 = y.1 → x = y := by
          intro l; induction l with
          | nil => intro _ _ h; cases h
          | cons c cs ihl =>
            intro hnd' x hx y hy hxy
            rw [List.map_cons, List.nodup_cons] at hnd'
            rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
            · rfl
            · exact absurd (hxy ▸ List.mem_map.mpr ⟨y, hy', rfl⟩) hnd'.1
            · exact absurd (hxy.symm ▸ List.mem_map.mpr ⟨x, hx', rfl⟩) hnd'.1
            · exact ihl hnd'.2 x hx' y hy' hxy
        exact h1 st.blossoms hV.2.1 bz hbz bmax (List.mem_filter.mp hbmax).1 heq1
      let f : List ℕ × ℤ → List ℕ × ℤ := fun bz ↦
        if outs.contains bz then
          if D.contains (bz.1.headD 0) then (bz.1, bz.2 + 2 * delta)
          else if A.contains (bz.1.headD 0) then (bz.1, bz.2 - 2 * delta)
          else bz
        else bz
      have hf_fst : ∀ bz, (f bz).1 = bz.1 := fun bz ↦ by dsimp [f]; split_ifs <;> rfl
      have hdiff_sum : ∀ l : List (List ℕ × ℤ), (l.map Prod.fst).Nodup →
          (∀ bz ∈ l, bz.1.contains u = true → bz.1.contains v = true →
            outs.contains bz = true → bz = bmax) →
          blossomSum (l.map f) u v = blossomSum l u v +
            if bmax ∈ l then
              (if D.contains (bmax.1.headD 0) then 2 * delta
               else if A.contains (bmax.1.headD 0) then -(2 * delta)
               else 0)
            else 0 := by
        intro l; induction l with
        | nil => intros; simp [blossomSum_nil]
        | cons c cs ih =>
          intro hnd huniq
          rw [List.map_cons, List.nodup_cons] at hnd
          have ih' := ih hnd.2 fun bz hbz ↦ huniq bz (List.mem_cons_of_mem _ hbz)
          rw [List.map_cons, blossomSum_cons, blossomSum_cons, hf_fst]
          by_cases hcb : c.1.contains u && c.1.contains v
          · rw [hcb]; simp only [↓reduceIte]
            obtain ⟨hcu, hcv⟩ := Bool.and_eq_true _ _ |>.mp hcb
            by_cases hcmax : c = bmax
            · subst hcmax
              have hnot_cs : c ∉ cs := fun h ↦ hnd.1 (List.mem_map.mpr ⟨c, h, rfl⟩)
              have hcout : outs.contains c = true := List.contains_iff_mem.mpr hbmax
              simp only [List.mem_cons_self, ↓reduceIte, hnot_cs] at ih' ⊢
              rw [ih', add_zero]; dsimp only [f]; rw [hcout]; simp only [↓reduceIte]
              split_ifs <;> ring
            · have hnot_out : outs.contains c = false := by
                rw [Bool.eq_false_iff]; intro ho
                exact hcmax (huniq c (List.mem_cons_self ..) hcu hcv ho)
              have hfc : f c = c := by dsimp only [f]; rw [hnot_out]; rfl
              rw [hfc, ih']
              have hmem_iff : (bmax ∈ c :: cs) ↔ bmax ∈ cs := by simp [Ne.symm hcmax]
              simp only [hmem_iff]; ring
          · have hcb' : (c.1.contains u && c.1.contains v) = false := by simpa using hcb
            rw [hcb']; simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
            have hcmax : c ≠ bmax := fun h ↦ by
              subst h
              have : (c.1.contains u && c.1.contains v) = true :=
                Bool.and_eq_true _ _ |>.mpr
                  ⟨List.contains_iff_mem.mpr hub, List.contains_iff_mem.mpr hvb⟩
              rw [this] at hcb'; cases hcb'
            have hmem_iff : (bmax ∈ c :: cs) ↔ bmax ∈ cs := by simp [Ne.symm hcmax]
            rw [ih']; simp only [hmem_iff]
      have hres := hdiff_sum st.blossoms hV.2.1 fun bz hbz hcu hcv ho ↦
        huniq_out bz hbz hcu hcv (List.contains_iff_mem.mp ho)
      have hbmax_mem : bmax ∈ st.blossoms := (List.mem_filter.mp hbmax).1
      simpa only [blossoms', f, hbmax_mem, ↓reduceIte, hrmax] using hres
  have hslack_same : ∀ u < G.numVerts, ∀ v < G.numVerts,
      repNode st.blossoms u = repNode st.blossoms v → u ≠ v →
      y'.getD u 0 + y'.getD v 0 - blossomSum blossoms' u v =
        st.y.getD u 0 + st.y.getD v 0 - blossomSum st.blossoms u v := fun u hu v hv hreq hne ↦ by
    rw [hy'_getD u hu, hy'_getD v hv, hbsum_same u hu v hv hreq hne, ← hreq]
    split_ifs <;> ring
  have hF' : DualFeasible G y' blossoms' := by
    refine ⟨by simp [y'], fun u v w hw ↦ ?_⟩
    obtain ⟨hu, hv⟩ := WeightedGraph.lt_numVerts_of_wEdge hG hw
    have huv : u ≠ v := fun h ↦ by rw [h, hG.2.2.2] at hw; cases hw
    by_cases hreq : repNode st.blossoms u = repNode st.blossoms v
    · rw [hslack_same u hu v hv hreq huv]; exact hF.2 u v w hw
    · have hbs0' := blossomSum_eq_zero_of_rep_ne hV' ((hrep_eq u).symm ▸ (hrep_eq v).symm ▸ hreq)
      have hbs0 := blossomSum_eq_zero_of_rep_ne hV hreq
      have hfe := hF.2 u v w hw; rw [hbs0, sub_zero] at hfe
      rw [hbs0', sub_zero, hy'_getD u hu, hy'_getD v hv]
      by_cases huD : repNode st.blossoms u ∈ D <;> by_cases hvD : repNode st.blossoms v ∈ D
      · have hle := hdelta_le1 u hu v hv w hw huD hvD hreq
        rw [halfNonneg_eq_div_two (by omega)] at hle
        simp only [List.contains_iff_mem.mpr huD, List.contains_iff_mem.mpr hvD, ↓reduceIte]; omega
      · by_cases hvA : repNode st.blossoms v ∈ A
        · simp only [List.contains_iff_mem.mpr huD, Bool.eq_false_iff.mpr
            (fun h ↦ hvD (List.contains_iff_mem.mp h)), List.contains_iff_mem.mpr hvA,
            ↓reduceIte, Bool.false_eq_true]; omega
        · have hle := hdelta_le2 u hu v hv w hw huD hvD hvA
          simp only [List.contains_iff_mem.mpr huD, Bool.eq_false_iff.mpr
            (fun h ↦ hvD (List.contains_iff_mem.mp h)), Bool.eq_false_iff.mpr
            (fun h ↦ hvA (List.contains_iff_mem.mp h)), ↓reduceIte, Bool.false_eq_true]; omega
      · by_cases huA : repNode st.blossoms u ∈ A
        · simp only [List.contains_iff_mem.mpr hvD, Bool.eq_false_iff.mpr
            (fun h ↦ huD (List.contains_iff_mem.mp h)), List.contains_iff_mem.mpr huA,
            ↓reduceIte, Bool.false_eq_true]; omega
        · have hle := hdelta_le2 v hv u hu w (hG.2.2.1 u v ▸ hw) hvD huD huA
          simp only [List.contains_iff_mem.mpr hvD, Bool.eq_false_iff.mpr
            (fun h ↦ huD (List.contains_iff_mem.mp h)), Bool.eq_false_iff.mpr
            (fun h ↦ huA (List.contains_iff_mem.mp h)), ↓reduceIte, Bool.false_eq_true]; omega
      · simp only [Bool.eq_false_iff.mpr (fun h ↦ huD (List.contains_iff_mem.mp h)),
          Bool.eq_false_iff.mpr (fun h ↦ hvD (List.contains_iff_mem.mp h)),
          Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> omega
  have hFC' : BlossomFactorCritical G y' blossoms' := by
    intro b' hb'
    obtain ⟨bz, hbz, rfl⟩ := List.mem_map.mp hb'
    have hfst_eq : (if outs.contains bz then
      if D.contains (bz.1.headD 0) then (bz.1, bz.2 + 2 * delta)
      else if A.contains (bz.1.headD 0) then (bz.1, bz.2 - 2 * delta)
      else bz else bz).1 = bz.1 := by split_ifs <;> rfl
    rw [hfst_eq]
    have hsub_rep : ∀ v, repNode (subBlossoms blossoms' bz.1) v =
        repNode (subBlossoms st.blossoms bz.1) v := by
      have hsub_fst : (subBlossoms blossoms' bz.1).map Prod.fst =
          (subBlossoms st.blossoms bz.1).map Prod.fst := by
        rw [subBlossoms_eq_filter, subBlossoms_eq_filter]; dsimp only [blossoms']
        rw [List.filter_map, List.map_map]
        dsimp only [Function.comp_def]
        have hcomp : (fun x : List ℕ × ℤ ↦ isProperSubList (if outs.contains x then
            if D.contains (x.1.headD 0) then (x.1, x.2 + 2 * delta)
            else if A.contains (x.1.headD 0) then (x.1, x.2 - 2 * delta)
            else x else x).1 bz.1) = (fun x : List ℕ × ℤ ↦ isProperSubList x.1 bz.1) := by
          ext x; split_ifs <;> rfl
        rw [hcomp]
        refine List.map_congr_left fun x _ ↦ ?_
        split_ifs <;> rfl
      have hV1 := blossomFamilyValid_subBlossoms hV' bz.1
      have hV0 := blossomFamilyValid_subBlossoms hV bz.1
      have hmem_f : ∀ B, (∃ z, (B, z) ∈ subBlossoms blossoms' bz.1) ↔
          (∃ z, (B, z) ∈ subBlossoms st.blossoms bz.1) := fun B ↦ by
        have h1 : B ∈ (subBlossoms blossoms' bz.1).map Prod.fst ↔
            B ∈ (subBlossoms st.blossoms bz.1).map Prod.fst := by rw [hsub_fst]
        simp only [List.mem_map, Prod.exists] at h1
        exact ⟨fun ⟨z, hz⟩ ↦ by obtain ⟨_, b, hab, rfl⟩ := h1.mp ⟨B, z, hz, rfl⟩; exact ⟨b, hab⟩,
          fun ⟨z, hz⟩ ↦ by obtain ⟨_, b, hab, rfl⟩ := h1.mpr ⟨B, z, hz, rfl⟩; exact ⟨b, hab⟩⟩
      have hout_f : ∀ B, (∃ z, (B, z) ∈ outermostBlossoms (subBlossoms blossoms' bz.1)) ↔
          (∃ z, (B, z) ∈ outermostBlossoms (subBlossoms st.blossoms bz.1)) := fun B ↦ by
        simp only [mem_outermostBlossoms_iff]
        constructor
        · rintro ⟨z, hz, hmax⟩
          obtain ⟨z₀, hz₀⟩ := (hmem_f B).mp ⟨z, hz⟩
          refine ⟨z₀, hz₀, fun c hc ↦ ?_⟩
          obtain ⟨z', hz'⟩ := (hmem_f c.1).mpr ⟨c.2, hc⟩
          exact hmax (c.1, z') hz'
        · rintro ⟨z₀, hz₀, hmax⟩
          obtain ⟨z, hz⟩ := (hmem_f B).mpr ⟨z₀, hz₀⟩
          refine ⟨z, hz, fun c hc ↦ ?_⟩
          obtain ⟨z', hz'⟩ := (hmem_f c.1).mp ⟨c.2, hc⟩
          exact hmax (c.1, z') hz'
      intro v
      cases ho : outerBlossom (subBlossoms st.blossoms bz.1) v with
      | none =>
        have ho' : outerBlossom (subBlossoms blossoms' bz.1) v = none :=
          (outerBlossom_eq_none_iff hV1).mpr fun b hb hv ↦ by
            obtain ⟨z₀, hz₀⟩ := (hmem_f b.1).mp ⟨b.2, hb⟩
            exact (outerBlossom_eq_none_iff hV0).mp ho (b.1, z₀) hz₀ hv
        exact repNode_eq_of_outerBlossom_eq (ho'.trans ho.symm)
      | some B =>
        obtain ⟨z₀, hB₀, hvB⟩ := (outerBlossom_eq_some_iff hV0).mp ho
        obtain ⟨z, hB⟩ := (hout_f B).mpr ⟨z₀, hB₀⟩
        rw [repNode_of_mem_outermost hV1 hB hvB, repNode_of_mem_outermost hV0 hB₀ hvB]
    have htight_in : ∀ u ∈ bz.1, ∀ v ∈ bz.1,
        isTightEdge G y' blossoms' u v = isTightEdge G st.y st.blossoms u v := fun u hu v hv ↦ by
      cases hw : G.wEdge u v with
      | none => rw [isTightEdge_eq_of_wEdge_none hw, isTightEdge_eq_of_wEdge_none hw]
      | some w =>
        have huv : u ≠ v := fun h ↦ by rw [h, hG.2.2.2] at hw; cases hw
        obtain ⟨bmax, hbmax, hsub⟩ := exists_outermost_supset hV hbz
        have hreq : repNode st.blossoms u = repNode st.blossoms v :=
          (repNode_eq_iff hV).mpr (Or.inr ⟨bmax, hbmax,
            List.mem_toFinset.mp (hsub (List.mem_toFinset.mpr hu)),
            List.mem_toFinset.mp (hsub (List.mem_toFinset.mpr hv))⟩)
        rw [isTightEdge_eq_of_wEdge_some hw, isTightEdge_eq_of_wEdge_some hw,
          hslack_same u ((hV.1 bz hbz).2.1 u hu) v ((hV.1 bz hbz).2.1 v hv) hreq huv]
    have hG_eq : blossomChildrenGraph G y' blossoms' bz.1 =
        blossomChildrenGraph G st.y st.blossoms bz.1 :=
      blossomChildrenGraph_congr_rep hsub_rep htight_in
    rw [hG_eq]; exact hFC bz hbz
  set H' := contractedTightGraph G y' blossoms'
  have hV'_eq : H'.vertices.toFinset = S := by
    ext r; simp only [H', S, H, List.mem_toFinset, mem_contractedTightGraph_vertices_iff, hrep_eq]
  have htight_DA_CC : ∀ r₁ r₂, H.toSimpleGraph.Adj r₁ r₂ →
      ((r₁ ∈ D ∧ r₂ ∈ A) ∨ (r₁ ∈ A ∧ r₂ ∈ D) ∨ (r₁ ∉ D ∧ r₁ ∉ A ∧ r₂ ∉ D ∧ r₂ ∉ A)) →
      H'.toSimpleGraph.Adj r₁ r₂ := fun r₁ r₂ hadj hcase ↦ by
    obtain ⟨hne, u, hu, v, hv, hru, hrv, ht⟩ := (adj_contractedTightGraph_iff hG ..).mp hadj
    refine (adj_contractedTightGraph_iff hG ..).mpr ⟨hne, u, hu, v, hv,
      (hrep_eq u).trans hru, (hrep_eq v).trans hrv, ?_⟩
    obtain ⟨w, hw, heq⟩ := isTightEdge_eq_true_iff.mp ht
    rw [isTightEdge_eq_of_wEdge_some hw]
    have hbs0 := blossomSum_eq_zero_of_rep_ne hV (hru ▸ hrv ▸ hne)
    have hbs0' := blossomSum_eq_zero_of_rep_ne hV'
      ((hrep_eq u).symm ▸ (hrep_eq v).symm ▸ hru ▸ hrv ▸ hne)
    rw [hbs0, sub_zero] at heq
    rw [hbs0', sub_zero, hy'_getD u hu, hy'_getD v hv, hru, hrv]
    refine decide_eq_true ?_
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
    · have h2D := fun h ↦ hDA_disj _ h h2
      simp only [List.contains_iff_mem.mpr h1, List.contains_iff_mem.mpr h2,
        Bool.eq_false_iff.mpr (fun h ↦ h2D (List.contains_iff_mem.mp h)),
        ↓reduceIte, Bool.false_eq_true]; omega
    · have h1D := fun h ↦ hDA_disj _ h h1
      simp only [List.contains_iff_mem.mpr h2, List.contains_iff_mem.mpr h1,
        Bool.eq_false_iff.mpr (fun h ↦ h1D (List.contains_iff_mem.mp h)),
        ↓reduceIte, Bool.false_eq_true]; omega
    · simp only [Bool.eq_false_iff.mpr (fun h ↦ h1 (List.contains_iff_mem.mp h)),
        Bool.eq_false_iff.mpr (fun h ↦ h2 (List.contains_iff_mem.mp h)),
        Bool.eq_false_iff.mpr (fun h ↦ h3 (List.contains_iff_mem.mp h)),
        Bool.eq_false_iff.mpr (fun h ↦ h4 (List.contains_iff_mem.mp h)),
        Bool.false_eq_true, ↓reduceIte]; exact heq
  -- Any max matching of H survives intact in H'!
  have hmatch_survives : ∀ m, H.toSimpleGraph.IsMatchOn S m →
      matchedOn S m = H.toSimpleGraph.maxMatchedOn S →
      H'.toSimpleGraph.IsMatchOn H'.vertices.toFinset m := fun m hm hmmax ↦ by
    rw [hV'_eq]
    refine ⟨fun x y hxy ↦ ⟨(hm.1 x y hxy).1, (hm.1 x y hxy).2.1,
      htight_DA_CC x y (hm.1 x y hxy).2.2 ?_⟩, hm.2⟩
    have htight_m := H.toSimpleGraph.gallai_edmonds_tightness hm hmmax
    by_cases hxD : x ∈ D
    · by_cases hyD : y ∈ D
      · exact absurd (hm.1 x y hxy).2.2 (hno_DD_tight x y hxD hyD)
      · left; refine ⟨hxD, (mem_computeA_iff H y).mpr (mem_gallaiEdmondsA.mpr
          ⟨(hm.1 x y hxy).2.1, fun h ↦ hyD ((mem_computeD_iff H y).mpr h),
            x, (mem_computeD_iff H x).mp hxD, (hm.1 x y hxy).2.2⟩)⟩
    · by_cases hxA : x ∈ A
      · obtain ⟨v, hvD, hxv⟩ := htight_m.1 x ((mem_computeA_iff H x).mp hxA)
        have hyv : y = v := Option.some.inj (hxy.symm.trans hxv)
        exact Or.inr (Or.inl ⟨hxA, hyv ▸ (mem_computeD_iff H v).mpr hvD⟩)
      · have hyNotD : y ∉ D := fun hyD ↦ hxA ((mem_computeA_iff H x).mpr (mem_gallaiEdmondsA.mpr
          ⟨(hm.1 x y hxy).1, fun h ↦ hxD ((mem_computeD_iff H x).mpr h),
            y, (mem_computeD_iff H y).mp hyD, (hm.1 x y hxy).2.2.symm⟩))
        have hyNotA : y ∉ A := fun hyA ↦ by
          obtain ⟨v, hvD, hyv⟩ := htight_m.1 y ((mem_computeA_iff H y).mp hyA)
          exact hxD ((Option.some.inj ((hm.2 x y hxy).symm.trans hyv)) ▸
            (mem_computeD_iff H v).mpr hvD)
        exact Or.inr (Or.inr ⟨hxD, hxA, hyNotD, hyNotA⟩)
  obtain ⟨m₀, hm₀, hm₀max⟩ := H.toSimpleGraph.exists_isMatchOn_maxMatchedOn S
  have hm₀' := hmatch_survives m₀ hm₀ hm₀max
  have hunm_in : ∀ r ∈ H'.vertices.toFinset, m₀ r = none → r ∈ D.toFinset := fun r hr hmr ↦ by
    rw [hV'_eq] at hr
    exact List.mem_toFinset.mpr ((mem_computeD_iff H r).mpr
      (mem_gallaiEdmondsD.mpr ⟨hr, m₀, hm₀, hm₀max, hmr⟩))
  have hpar_old : ∀ v < G.numVerts, repNode blossoms' v ∈ D.toFinset →
      y'.getD v 0 % 2 = (p + delta) % 2 := fun v hv hvD ↦ by
    rw [hrep_eq] at hvD
    have hvD' := List.mem_toFinset.mp hvD
    simp only [hy'_getD v hv, List.contains_iff_mem.mpr hvD', ↓reduceIte]
    have hpv := hpar v hv hvD'
    omega
  have hInv' : DualInv G st' :=
    ⟨hV', hF', hFC', ⟨p + delta, parity_const_on_D_of_lift hG hV' hFC' hm₀' hunm_in hpar_old⟩,
      fun h ↦ by dsimp only [st'] at h; omega,
      fun h ↦ by dsimp only [st'] at h; omega, by dsimp only [st']; omega⟩
  -- Prove dualDeficiency G st' ≤ dualDeficiency G st and strict progress!
  have hdef_le : dualDeficiency G st' ≤ dualDeficiency G st := by
    rw [dualDeficiency_eq, dualDeficiency_eq]; dsimp only [st']
    have hle := matchedOn_le_maxMatchedOn hm₀'
    rw [hV'_eq, hm₀max] at hle
    change H'.vertices.toFinset.card - H'.toSimpleGraph.maxMatchedOn H'.vertices.toFinset ≤
      S.card - H.toSimpleGraph.maxMatchedOn S
    rw [hV'_eq]; omega
  refine ⟨hInv', totalPotential_lt_of_def_or_psi ?_⟩
  by_cases hlt : dualDeficiency G st' < dualDeficiency G st
  · exact Or.inl hlt
  · right
    have hdef_eq : dualDeficiency G st' = dualDeficiency G st := by omega
    refine ⟨hdef_eq, ?_⟩
    have hmax_eq : H'.toSimpleGraph.maxMatchedOn S = H.toSimpleGraph.maxMatchedOn S := by
      have hdef := hdef_eq; rw [dualDeficiency_eq,
        dualDeficiency_eq] at hdef; dsimp only [st'] at hdef
      change H'.vertices.toFinset.card - H'.toSimpleGraph.maxMatchedOn H'.vertices.toFinset =
        S.card - H.toSimpleGraph.maxMatchedOn S at hdef
      rw [hV'_eq] at hdef
      have h1 := H.toSimpleGraph.maxMatchedOn_le_card S
      have h2 := H'.toSimpleGraph.maxMatchedOn_le_card S
      omega
    set D' := computeD H'
    set A' := computeA H' D'
    have hD_sub_D' : D.toFinset ⊆ D'.toFinset := fun r hr ↦ by
      obtain ⟨hrS, m, hm, hmmax, hmr⟩ :=
        mem_gallaiEdmondsD.mp ((mem_computeD_iff H r).mp (List.mem_toFinset.mp hr))
      have hm' := hmatch_survives m hm hmmax
      rw [hV'_eq] at hm'
      exact List.mem_toFinset.mpr ((mem_computeD_iff H' r).mpr (mem_gallaiEdmondsD.mpr
        ⟨hV'_eq.symm ▸ hrS, m, hV'_eq ▸ hm', by rw [hV'_eq, hmmax, hmax_eq], hmr⟩))
    have hfib_eq : ∀ r, fiberNodes G.numVerts blossoms' r = fiberNodes G.numVerts st.blossoms r :=
      fun r ↦ fiberNodes_congr fun v _ ↦ hrep_eq v
    have hbit0 : zeroABlossomBit G st = 0 := by
      rw [zeroABlossomBit_eq]
      have hfalse : ((outermostBlossoms st.blossoms).any fun bz ↦
          A.contains (bz.1.headD 0) && decide (bz.2 = 0)) = false := by
        rw [List.any_eq_false]; exact List.find?_eq_none.mp hno0
      change (if ((outermostBlossoms st.blossoms).any fun bz ↦
          A.contains (bz.1.headD 0) && decide (bz.2 = 0)) then 1 else 0) = 0
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
    have hnonD_le : numNonDBlossoms G st' ≤ numNonDBlossoms G st := by
      rw [numNonDBlossoms_eq, numNonDBlossoms_eq]; dsimp only [st']
      have hbl_map : (blossoms'.filter fun bz ↦
          !(bz.1.all fun v ↦ D'.contains (repNode blossoms' v))).length =
          (st.blossoms.filter fun bz ↦
            !(bz.1.all fun v ↦ D'.contains (repNode st.blossoms v))).length := by
        unfold blossoms'; rw [List.filter_map, List.length_map]
        congr 1; refine List.filter_congr fun bz _ ↦ ?_
        dsimp only [Function.comp_def]
        have hf : (if outs.contains bz then
          if D.contains (bz.1.headD 0) then (bz.1, bz.2 + 2 * delta)
          else if A.contains (bz.1.headD 0) then (bz.1, bz.2 - 2 * delta)
          else bz else bz).1 = bz.1 := by split_ifs <;> rfl
        rw [hf]; congr 1
        change (bz.1.all fun v ↦ D'.contains (repNode blossoms' v)) =
          (bz.1.all fun v ↦ D'.contains (repNode st.blossoms v))
        exact Bool.eq_iff_iff.mpr (by simp only [List.all_eq_true, hrep_eq])
      rw [hbl_map]
      have hnod_bl : st.blossoms.Nodup := List.Nodup.of_map Prod.fst hV.2.1
      rw [← List.toFinset_card_of_nodup (hnod_bl.filter _),
        ← List.toFinset_card_of_nodup (hnod_bl.filter _)]
      refine Finset.card_le_card fun bz hbz ↦ ?_
      obtain ⟨hbz_mem, hnot'⟩ := List.mem_filter.mp (List.mem_toFinset.mp hbz)
      refine List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hbz_mem, ?_⟩)
      rw [Bool.not_eq_true', Bool.eq_false_iff] at hnot' ⊢
      intro hall; apply hnot'
      rw [List.all_eq_true] at hall ⊢
      intro v hv
      exact List.contains_iff_mem.mpr (List.mem_toFinset.mp
        (hD_sub_D' (List.mem_toFinset.mpr (List.contains_iff_mem.mp (hall v hv)))))
    have hnonD_le_N : numNonDBlossoms G st ≤ G.numVerts :=
      (List.length_filter_le _ _).trans (length_blossoms_le hV)
    by_cases hD_strict : D.toFinset ⊂ D'.toFinset
    · -- Strictly more pseudonodes in D' → phi1 strictly increases!
      have hphi1_lt : 2 * numVD G st - D.length < 2 * numVD G st' - D'.length := by
        have h1 := two_mul_numVD_sub_len_eq_sum' (G := G) (st := st) hV
        have h2 := two_mul_numVD_sub_len_eq_sum' (G := G) (st := st') hV'
        change 2 * numVD G st - D.length =
          ∑ r ∈ D.toFinset, (2 * (fiberNodes G.numVerts st.blossoms r).length - 1) at h1
        change 2 * numVD G st' - D'.length =
          ∑ r ∈ D'.toFinset, (2 * (fiberNodes G.numVerts blossoms' r).length - 1) at h2
        rw [h1, h2]
        obtain ⟨q, hqD', hqNotD⟩ := Finset.exists_of_ssubset hD_strict
        have hqS' := H'.toSimpleGraph.gallaiEdmondsD_subset H'.vertices.toFinset
          ((mem_computeD_iff H' q).mp (List.mem_toFinset.mp hqD'))
        obtain ⟨k, hk⟩ := odd_length_fiberNodes hV' (List.mem_toFinset.mp hqS')
        have hqpos : 1 ≤ 2 * (fiberNodes G.numVerts blossoms' q).length - 1 := by omega
        have hsub : insert q D.toFinset ⊆ D'.toFinset := Finset.insert_subset hqD' hD_sub_D'
        have hsum_ins := Finset.sum_le_sum_of_subset
          (f := fun r ↦ 2 * (fiberNodes G.numVerts blossoms' r).length - 1) hsub
        rw [Finset.sum_insert hqNotD] at hsum_ins
        have heq_D : ∑ r ∈ D.toFinset, (2 * (fiberNodes G.numVerts st.blossoms r).length - 1) =
            ∑ r ∈ D.toFinset, (2 * (fiberNodes G.numVerts blossoms' r).length - 1) :=
          Finset.sum_congr rfl fun r _ ↦ by rw [hfib_eq r]
        omega
      rw [potentialPsi_eq, potentialPsi_eq]
      change 2 * (2 * numVD G st - D.length + (G.numVerts - numNonDBlossoms G st)) +
          zeroABlossomBit G st <
        2 * (2 * numVD G st' - D'.length + (G.numVerts - numNonDBlossoms G st')) +
          zeroABlossomBit G st'
      rw [hbit0]; omega
    · -- D' = D!
      have hDeq : D'.toFinset = D.toFinset :=
        le_antisymm (by by_contra h; exact hD_strict (Finset.ssubset_iff_subset_ne.mpr
          ⟨hD_sub_D', fun heq ↦ h (heq ▸ Finset.Subset.rfl)⟩)) hD_sub_D'
      have hD_mem_iff : ∀ r, r ∈ D' ↔ r ∈ D := fun r ↦ by
        rw [← List.mem_toFinset, hDeq, List.mem_toFinset]
      -- A ⊆ A' (since all D-A tight edges stayed tight!)
      have hA_sub_A' : A.toFinset ⊆ A'.toFinset := fun a ha ↦ by
        have haA : a ∈ A := List.mem_toFinset.mp ha
        obtain ⟨haS, haNotD, d, hdD, hadj⟩ := mem_gallaiEdmondsA.mp ((mem_computeA_iff H a).mp haA)
        have hdD_list := (mem_computeD_iff H d).mpr hdD
        have hadj' := htight_DA_CC d a hadj (Or.inl ⟨hdD_list, haA⟩)
        exact List.mem_toFinset.mpr ((mem_computeA_iff H' a).mpr (mem_gallaiEdmondsA.mpr
          ⟨hV'_eq.symm ▸ haS, fun h ↦ haNotD ((mem_computeD_iff H a).mp
            ((hD_mem_iff a).mp ((mem_computeD_iff H' a).mpr h))),
            d, (mem_computeD_iff H' d).mp ((hD_mem_iff d).mpr hdD_list), hadj'⟩))
      -- Component count of H on D equals |D| (all singletons)
      have hcomp_H : (H.toSimpleGraph.gallaiEdmondsComps S).card = D.toFinset.card := by
        have hsum : ∑ K ∈ H.toSimpleGraph.gallaiEdmondsComps S, K.card = D.toFinset.card := by
          rw [toFinset_computeD H, ← (H.toSimpleGraph.gallaiEdmondsComps_props S).2.2.2,
            Finset.card_biUnion (H.toSimpleGraph.gallaiEdmondsComps_props S).2.2.1]; rfl
        have hall1 : ∀ K ∈ H.toSimpleGraph.gallaiEdmondsComps S, K.card = 1 := fun K hK ↦ by
          obtain ⟨L, hL, rfl⟩ := List.mem_map.mp ((mem_computeDComps_toFinset_iff H K).mpr hK)
          have hle1 : L.length ≤ 1 := by simpa using List.find?_eq_none.mp hsing L hL
          obtain ⟨hnod, hne⟩ := nodup_of_mem_computeDComps (nodup_computeD H) hL
          rw [List.toFinset_card_of_nodup hnod]; have := List.length_pos_iff.mpr hne; omega
        rw [Finset.sum_congr rfl hall1, Finset.sum_const, smul_eq_mul, mul_one] at hsum; exact hsum
      have hstruc_H := (H.toSimpleGraph.gallai_edmonds_structure S).2
      have hstruc_H' := (H'.toSimpleGraph.gallai_edmonds_structure H'.vertices.toFinset).2
      rw [← toFinset_computeA H', hV'_eq, hmax_eq] at hstruc_H'
      rw [hcomp_H, ← toFinset_computeA H] at hstruc_H
      change S.card + A'.toFinset.card =
        H.toSimpleGraph.maxMatchedOn S + (H'.toSimpleGraph.gallaiEdmondsComps S).card at hstruc_H'
      change S.card + A.toFinset.card =
        H.toSimpleGraph.maxMatchedOn S + D.toFinset.card at hstruc_H
      rcases hdelta_case with ⟨u, hu, v, hv, w, hw, huD, hvD, hne, hdeq⟩ |
          ⟨u, hu, v, hv, w, hw, huD, hvD, hvA, hdeq⟩ | ⟨bz, hbz_out, hbzA, hdeq⟩
      · -- Case delta ∈ cands1: contradiction via gallai_edmonds_structure!
        exfalso
        have hbs0 := blossomSum_eq_zero_of_rep_ne hV hne
        have hbs0' := blossomSum_eq_zero_of_rep_ne hV' ((hrep_eq u).symm ▸ (hrep_eq v).symm ▸ hne)
        have hfe := hF.2 u v w hw; rw [hbs0, sub_zero] at hfe
        have hpu := hpar u hu huD; have hpv := hpar v hv hvD
        have h2d : 2 * delta = 2 * (w : ℤ) - st.y.getD u 0 - st.y.getD v 0 := by
          rw [hdeq, halfNonneg_eq_div_two (by omega)]; omega
        have ht' : isTightEdge G y' blossoms' u v = true := by
          rw [isTightEdge_eq_of_wEdge_some hw]
          simp only [hbs0', sub_zero, hy'_getD u hu, hy'_getD v hv,
            List.contains_iff_mem.mpr huD, List.contains_iff_mem.mpr hvD, ↓reduceIte]
          exact decide_eq_true (by omega)
        have hadj' : H'.toSimpleGraph.Adj (repNode st.blossoms u) (repNode st.blossoms v) :=
          (adj_contractedTightGraph_iff hG ..).mpr ⟨hne, u, hu, v, hv, hrep_eq u, hrep_eq v, ht'⟩
        have huD' : repNode st.blossoms u ∈ H'.toSimpleGraph.gallaiEdmondsD S :=
          hV'_eq ▸ (mem_computeD_iff H' _).mp ((hD_mem_iff _).mpr huD)
        have hvD' : repNode st.blossoms v ∈ H'.toSimpleGraph.gallaiEdmondsD S :=
          hV'_eq ▸ (mem_computeD_iff H' _).mp ((hD_mem_iff _).mpr hvD)
        obtain ⟨hCb, hCcl, hCdisj, hCun⟩ := H'.toSimpleGraph.gallaiEdmondsComps_props S
        obtain ⟨K, hK, huK⟩ := Finset.mem_biUnion.mp (hCun.symm ▸ huD')
        have hvK : repNode st.blossoms v ∈ K := hCcl K hK _ huK _ hvD' hadj'
        have hKge2 : 2 ≤ K.card := Finset.one_lt_card.mpr ⟨_, huK, _, hvK, hne⟩
        have hsum_K : ∑ K' ∈ H'.toSimpleGraph.gallaiEdmondsComps S, K'.card = D.toFinset.card := by
          change ∑ K' ∈ H'.toSimpleGraph.gallaiEdmondsComps S, (id K').card = D.toFinset.card
          rw [← Finset.card_biUnion hCdisj, hCun, ← hDeq, ← hV'_eq, toFinset_computeD H']
        have hsum_ge : (H'.toSimpleGraph.gallaiEdmondsComps S).card + 1 ≤
            ∑ K' ∈ H'.toSimpleGraph.gallaiEdmondsComps S, K'.card := by
          rw [← Finset.add_sum_erase _ _ hK]
          have hrest : ((H'.toSimpleGraph.gallaiEdmondsComps S).erase K).card ≤
              ∑ K' ∈ (H'.toSimpleGraph.gallaiEdmondsComps S).erase K, K'.card := by
            have := Finset.sum_le_sum (s := (H'.toSimpleGraph.gallaiEdmondsComps S).erase K)
              fun K' hK' ↦
                Nat.succ_le_of_lt (Finset.card_pos.mpr (hCb K' (Finset.mem_of_mem_erase hK')).1)
            simpa using this
          have hce := Finset.card_erase_add_one hK; omega
        have hAle := Finset.card_le_card hA_sub_A'
        omega
      · -- Case delta ∈ cands2: contradiction via gallai_edmonds_structure!
        exfalso
        have hne : repNode st.blossoms u ≠ repNode st.blossoms v := fun h ↦ hvD (h ▸ huD)
        have hbs0' := blossomSum_eq_zero_of_rep_ne hV' ((hrep_eq u).symm ▸ (hrep_eq v).symm ▸ hne)
        have ht' : isTightEdge G y' blossoms' u v = true := by
          rw [isTightEdge_eq_of_wEdge_some hw]
          simp only [hbs0', sub_zero, hy'_getD u hu, hy'_getD v hv,
            List.contains_iff_mem.mpr huD, Bool.eq_false_iff.mpr
              (fun h ↦ hvD (List.contains_iff_mem.mp h)), Bool.eq_false_iff.mpr
              (fun h ↦ hvA (List.contains_iff_mem.mp h)), ↓reduceIte, Bool.false_eq_true]
          exact decide_eq_true (by omega)
        have hadj' : H'.toSimpleGraph.Adj (repNode st.blossoms u) (repNode st.blossoms v) :=
          (adj_contractedTightGraph_iff hG ..).mpr ⟨hne, u, hu, v, hv, hrep_eq u, hrep_eq v, ht'⟩
        have hrvS : repNode st.blossoms v ∈ S := by
          simp only [S, H, List.mem_toFinset, mem_contractedTightGraph_vertices_iff]
          exact ⟨repNode_lt hV hv, repNode_idem hV v⟩
        have hrvA' : repNode st.blossoms v ∈ A'.toFinset :=
          List.mem_toFinset.mpr ((mem_computeA_iff H' _).mpr (mem_gallaiEdmondsA.mpr
            ⟨hV'_eq.symm ▸ hrvS,
              fun h ↦ hvD ((hD_mem_iff _).mp ((mem_computeD_iff H' _).mpr h)),
              repNode st.blossoms u, (mem_computeD_iff H' _).mp ((hD_mem_iff _).mpr huD),
              hadj'⟩))
        have hAlt : A.toFinset.card < A'.toFinset.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hA_sub_A', fun heq ↦ hvA (List.mem_toFinset.mp (heq ▸ hrvA'))⟩)
        have hcomp_le : (H'.toSimpleGraph.gallaiEdmondsComps S).card ≤ D.toFinset.card := by
          obtain ⟨hCb, _, hCdisj, hCun⟩ := H'.toSimpleGraph.gallaiEdmondsComps_props S
          have hsum : ∑ K' ∈ H'.toSimpleGraph.gallaiEdmondsComps S, K'.card = D.toFinset.card := by
            change ∑ K' ∈ H'.toSimpleGraph.gallaiEdmondsComps S, (id K').card = D.toFinset.card
            rw [← Finset.card_biUnion hCdisj, hCun, ← hDeq, ← hV'_eq, toFinset_computeD H']
          have h1 := Finset.sum_le_sum fun K' hK' ↦
            Nat.succ_le_of_lt (Finset.card_pos.mpr (hCb K' hK').1)
          simp only [Finset.sum_const, smul_eq_mul] at h1
          omega
        omega
      · -- Case delta ∈ cands3: zeroABlossomBit flips from 0 to 1!
        have hbz_mem := (List.mem_filter.mp hbz_out).1
        have h2d : 2 * delta = bz.2 := by
          have hzpos := (hV.1 bz hbz_mem).2.2.2.2.1
          obtain ⟨q, hq⟩ := (hV.1 bz hbz_mem).2.2.2.2.2
          rw [hdeq, halfNonneg_eq_div_two hzpos]; omega
        have hbz_notD : bz.1.headD 0 ∉ D := fun h ↦ hDA_disj _ h hbzA
        have hbz'_mem : (bz.1, 0) ∈ blossoms' := by
          refine List.mem_map.mpr ⟨bz, hbz_mem, ?_⟩
          simp only [List.contains_iff_mem.mpr hbz_out, ↓reduceIte,
            Bool.eq_false_iff.mpr (fun h ↦ hbz_notD (List.contains_iff_mem.mp h)),
            Bool.false_eq_true, List.contains_iff_mem.mpr hbzA]
          exact Prod.ext rfl (by omega)
        have hbz'_out : (bz.1, 0) ∈ outermostBlossoms blossoms' := by
          obtain ⟨z, hz⟩ := (hout_fst bz.1).mpr ⟨bz.2, hbz_out⟩
          have hnd := hV'.2.1
          have h1 : ∀ l : List (List ℕ × ℤ), (l.map Prod.fst).Nodup →
              ∀ x ∈ l, ∀ y ∈ l, x.1 = y.1 → x = y := by
            intro l; induction l with
            | nil => intro _ _ h; cases h
            | cons c cs ihl =>
              intro hnd' x hx y hy hxy
              rw [List.map_cons, List.nodup_cons] at hnd'
              rcases List.mem_cons.mp hx with rfl | hx' <;>
                rcases List.mem_cons.mp hy with rfl | hy'
              · rfl
              · exact absurd (hxy ▸ List.mem_map.mpr ⟨y, hy', rfl⟩) hnd'.1
              · exact absurd (hxy.symm ▸ List.mem_map.mpr ⟨x, hx', rfl⟩) hnd'.1
              · exact ihl hnd'.2 x hx' y hy' hxy
          have hzeq := h1 blossoms' hnd (bz.1, z) (List.mem_filter.mp hz).1 (bz.1, 0) hbz'_mem rfl
          exact hzeq ▸ hz
        have hbit1 : zeroABlossomBit G st' = 1 := by
          rw [zeroABlossomBit_eq]; dsimp only [st']
          have hany : ((outermostBlossoms blossoms').any fun b ↦
              A'.contains (b.1.headD 0) && decide (b.2 = 0)) = true :=
            List.any_eq_true.mpr ⟨(bz.1, 0), hbz'_out, Bool.and_eq_true _ _ |>.mpr
              ⟨List.contains_iff_mem.mpr (List.mem_toFinset.mp
                (hA_sub_A' (List.mem_toFinset.mpr hbzA))), rfl⟩⟩
          change (if ((outermostBlossoms blossoms').any fun b ↦
              A'.contains (b.1.headD 0) && decide (b.2 = 0)) then 1 else 0) = 1
          simp only [hany, ↓reduceIte]
        have hphi1_eq : 2 * numVD G st' - D'.length = 2 * numVD G st - D.length := by
          have h1 := two_mul_numVD_sub_len_eq_sum' (G := G) (st := st) hV
          have h2 := two_mul_numVD_sub_len_eq_sum' (G := G) (st := st') hV'
          change 2 * numVD G st - D.length =
            ∑ r ∈ D.toFinset, (2 * (fiberNodes G.numVerts st.blossoms r).length - 1) at h1
          change 2 * numVD G st' - D'.length =
            ∑ r ∈ D'.toFinset, (2 * (fiberNodes G.numVerts blossoms' r).length - 1) at h2
          rw [h1, h2, hDeq]
          exact Finset.sum_congr rfl fun r _ ↦ by rw [hfib_eq r]
        rw [potentialPsi_eq, potentialPsi_eq]
        change 2 * (2 * numVD G st - D.length + (G.numVerts - numNonDBlossoms G st)) +
            zeroABlossomBit G st <
          2 * (2 * numVD G st' - D'.length + (G.numVerts - numNonDBlossoms G st')) +
            zeroABlossomBit G st'
        rw [hbit0, hbit1, hphi1_eq]
        omega

/-! ### Top-Level Step Theorems -/

/-- **Main Invariant & Progress Theorem**: on any valid weighted graph `G`, `dualStep G`
preserves `DualInv G`, and whenever both `st.done = 0` and `(dualStep G st).done = 0`,
`totalPotential G` strictly increases. -/
theorem dualStep_spec {G : WeightedGraph} (hG : G.IsValid) {st : DualState}
    (hInv : DualInv G st) :
    DualInv G (dualStep G st) ∧
      (st.done = 0 → (dualStep G st).done = 0 →
        totalPotential G st < totalPotential G (dualStep G st)) := by
  by_cases hdone : st.done ≠ 0
  · rw [dualStep_of_done_ne_zero G hdone]
    exact ⟨hInv, fun h0 _ ↦ absurd h0 hdone⟩
  · have hdone0 : st.done = 0 := by omega
    cases hD : (computeD (contractedTightGraph G st.y st.blossoms)).isEmpty with
    | true =>
      rw [dualStep_of_done_zero_empty G hdone0 hD]
      have hDnil : computeD (contractedTightGraph G st.y st.blossoms) = [] := by
        cases hDeq : computeD (contractedTightGraph G st.y st.blossoms) with
        | nil => rfl
        | cons _ _ => simp [hDeq] at hD
      exact ⟨⟨hInv.1, hInv.2.1, hInv.2.2.1, hInv.2.2.2.1, fun _ ↦ hDnil,
        fun h ↦ by dsimp only at h; omega, by dsimp only; omega⟩, fun _ h1 ↦ by cases h1⟩
    | false =>
      cases hfind : (computeDComps (contractedTightGraph G st.y st.blossoms)
        (computeD (contractedTightGraph G st.y st.blossoms))).find?
        (fun K ↦ decide (1 < K.length)) with
      | some K =>
        rw [dualStep_of_find_comp G hdone0 hD hfind]
        have hK := List.mem_of_find?_eq_some hfind
        have hfind' := List.find?_some hfind
        have hKlen : 1 < K.length := decide_eq_true_eq.mp hfind'
        have hres := op1_preserves_and_progress hG hInv hdone0 hK hKlen
        exact ⟨hres.1, fun _ _ ↦ hres.2⟩
      | none =>
        cases hfind0 : (outermostBlossoms st.blossoms).find? (fun bz ↦
          (computeA (contractedTightGraph G st.y st.blossoms)
            (computeD (contractedTightGraph G st.y st.blossoms))).contains (bz.1.headD 0) &&
            decide (bz.2 = 0)) with
        | some bz =>
          rw [dualStep_of_find_zeroA G hdone0 hD hfind hfind0]
          have hbz := List.mem_of_find?_eq_some hfind0
          have hfind' := List.find?_some hfind0
          have hpred := Bool.and_eq_true _ _ |>.mp hfind'
          have hres := op2_preserves_and_progress hG hInv hdone0 hbz
            (List.contains_iff_mem.mp hpred.1) (decide_eq_true_eq.mp hpred.2)
          exact ⟨hres.1, fun _ _ ↦ hres.2⟩
        | none =>
          cases hmin : minIntOption (dualStepOp3Cands G st) with
          | none =>
            rw [dualStep_of_min_none G hdone0 hD hfind hfind0 hmin]
            have hnil := (minIntOption_eq_none_iff _).mp hmin
            have hc1 : ∀ u < G.numVerts, ∀ v < G.numVerts,
                repNode st.blossoms u ∈ computeD (contractedTightGraph G st.y st.blossoms) →
                repNode st.blossoms v ∈ computeD (contractedTightGraph G st.y st.blossoms) →
                repNode st.blossoms u ≠ repNode st.blossoms v → G.wEdge u v = none := by
              intro u hu v hv huD hvD hne
              cases hw : G.wEdge u v with
              | none => rfl
              | some w =>
                have hmem := mem_dualStepOp3Cands_cands1 hu hv hw huD hvD hne
                rw [hnil] at hmem; cases hmem
            have hc2 : ∀ u < G.numVerts, ∀ v < G.numVerts,
                repNode st.blossoms u ∈ computeD (contractedTightGraph G st.y st.blossoms) →
                repNode st.blossoms v ∉ computeD (contractedTightGraph G st.y st.blossoms) →
                repNode st.blossoms v ∉ computeA (contractedTightGraph G st.y st.blossoms)
                  (computeD (contractedTightGraph G st.y st.blossoms)) → G.wEdge u v = none := by
              intro u hu v hv huD hvD hvA
              cases hw : G.wEdge u v with
              | none => rfl
              | some w =>
                have hmem := mem_dualStepOp3Cands_cands2 hu hv hw huD hvD hvA
                rw [hnil] at hmem; cases hmem
            have hc3 : ∀ bz ∈ outermostBlossoms st.blossoms,
                bz.1.headD 0 ∉ computeA (contractedTightGraph G st.y st.blossoms)
                  (computeD (contractedTightGraph G st.y st.blossoms)) := by
              intro bz hbz hA
              have hmem := mem_dualStepOp3Cands_cands3 hbz hA
              rw [hnil] at hmem; cases hmem
            exact ⟨⟨hInv.1, hInv.2.1, hInv.2.2.1, hInv.2.2.2.1, fun h ↦ by dsimp only at h; omega,
              fun _ hG' ↦ op3_tutte_infeasible hG' hInv hD hfind hc1 hc2 hc3,
              by dsimp only; omega⟩, fun _ h2 ↦ by cases h2⟩
          | some delta =>
            rw [dualStep_of_min_some G hdone0 hD hfind hfind0 hmin]
            obtain ⟨hmem, hall⟩ := minIntOption_spec hmin
            have hres := op3_preserves_and_progress hG hInv hfind hfind0 hmem
              (fun u hu v hv w hw huD hvD hne ↦
                hall _ (mem_dualStepOp3Cands_cands1 hu hv hw huD hvD hne))
              (fun u hu v hv w hw huD hvD hvA ↦
                hall _ (mem_dualStepOp3Cands_cands2 hu hv hw huD hvD hvA))
              (fun bz hbz hA ↦ hall _ (mem_dualStepOp3Cands_cands3 hbz hA))
            exact ⟨hres.1, fun _ _ ↦ hres.2⟩

end Papers.arxiv_2208_06847
