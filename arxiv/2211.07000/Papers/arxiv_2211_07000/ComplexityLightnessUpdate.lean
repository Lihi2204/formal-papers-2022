module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Shakiba, "Online Correlation Clustering
   for Dynamic Complete Signed Graphs", arXiv:2211.07000, https://arxiv.org/abs/2211.07000.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.WordRAM.DFS.CSR
public import CslibFrontier.Computability.WordRAM.Realization.Basic
public import CslibFrontier.DataStructure.Memory.Spec
public import Papers.arxiv_2211_07000.CSRSubroutines
public import Papers.arxiv_2211_07000.Defs
public import Papers.arxiv_2211_07000.LocalFlipSubroutines

import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2211_07000.EdgeFlipAnalysis

/-!
# Dynamic Lightness Maintenance Complexity after an Edge Sign Flip

This module proves Theorem `thm:flip:edge:time:complexity:updating:g:plus` (`main.tex:346-349`)
of Ali Shakiba, "Online Correlation Clustering for Dynamic Complete Signed Graphs"
(`arXiv:2211.07000`), together with the joint non-vacuity witness `exists_localFlipState`.

## Main results

- `thm_flip_edge_time_complexity_updating_g_plus`: exactness of updated `agreeCount`,
  `IsEpsLight`, and incident `IsEpsAgreement` across all of $S$ (and globally across $V$ via
  `cor_agreecount_not_changing_non_neighbors` and `thm_lightness_edge_flip_iff`), with
  `memoryCost ≤ 12 * (G.degree u + G.degree v + 2)^2 + 34 * (G.degree u + G.degree v + 2) + 26`
  and `s'.frontier - s.frontier = |S| ≤ G.degree u + G.degree v + 2`.
- `exists_localFlipState`: non-vacuity witness showing every finite graph `G` and vertices
  `u, v` admit a valid `LocalFlipLayout` and initial RAM state satisfying all hypotheses.

## References

- Ali Shakiba, "Online Correlation Clustering for Dynamic Complete Signed Graphs",
  `arXiv:2211.07000` (2022), Section 3.1.3 (`thm:flip:edge:time:complexity:updating:g:plus`).
-/

public section

namespace Papers.arxiv_2211_07000

open Cslib.DataStructure
open Cslib.WordRAM.Realization
open Cslib.Algorithms.WordRAM.DFS

section DynamicLightnessTheorem

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Theorem `thm:flip:edge:time:complexity:updating:g:plus` (`main.tex:346-349`):
Given any graph `G : SimpleGraph V`, distinct vertices `u ≠ v`, flip direction
`isNegToPos = decide (¬ G.Adj u v)`, an embedding `emb : Fin L.sSize ↪ V` enumerating the
affected set $S = N_{G^+}(u) \cup N_{G^+}(v) \cup \{u, v\}$, and a CSR representation of the
local induced subgraph $H^+[S]$ together with global post-flip degrees and pre-flip agreement
counts/flags in `LocalFlipLayout`:
1. `updateLightnessAfterFlipProg` updates `agreeCnt`, `isLight`, `uAgree`, and `vAgree` for
   all vertices in $S$ to match `H = flipEdge G u v` exactly (and by
   `cor_agreecount_not_changing_non_neighbors` and `thm_lightness_edge_flip_iff`, all vertices
   $z \notin S$ already retain their exact post-flip `agreeCount` and `IsEpsLight`);
2. `memoryCost ≤ 12 * (G.degree u + G.degree v + 2)^2 + 34 * (G.degree u + G.degree v + 2) + 26`
   (i.e. $O((\deg_{G^+}(u) + \deg_{G^+}(v))^2)$ time);
3. working memory allocated beyond $H^+[S]$ is exactly
   `s'.frontier - s.frontier = |S| ≤ G.degree u + G.degree v + 2`
   (i.e. $O(\deg_{G^+}(u) + \deg_{G^+}(v))$ working memory). -/
public theorem thm_flip_edge_time_complexity_updating_g_plus
    (L : LocalFlipLayout) {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} (huv : u ≠ v) (ε : ℝ)
    (emb : Fin L.sSize ↪ V)
    (hemb : ∀ z : V, z ∈ affectedSet G u v ↔ ∃ i : Fin L.sSize, emb i = z)
    {uIdx vIdx : Fin L.sSize} (hu : emb uIdx = u) (hv : emb vIdx = v)
    {adj : Fin L.sSize → List (Fin L.sSize)}
    (hA : AdjListRepresents adj (inducedLocalGraph (flipEdge G u v) emb))
    {s : Memory.State}
    (hdisj : L.Disjoint (csrOffset adj L.sSize) s.frontier)
    (hcsr : CSRAt adj L.offBase L.edgeBase s.mem)
    (hdeg : ∀ w : Fin L.sSize, s.mem (L.degBase + w.val) = (flipEdge G u v).degree (emb w))
    (hcnt : ∀ w : Fin L.sSize, s.mem (L.agreeCntBase + w.val) = agreeCount G ε (emb w))
    (huAgree : ∀ w : Fin L.sSize,
      s.mem (L.uAgreeBase + w.val) =
        @ite ℕ (IsEpsAgreement G ε u (emb w)) (Classical.propDecidable _) 1 0)
    (hvAgree : ∀ w : Fin L.sSize,
      s.mem (L.vAgreeBase + w.val) =
        @ite ℕ (IsEpsAgreement G ε v (emb w)) (Classical.propDecidable _) 1 0) :
    let H := flipEdge G u v
    let p := updateLightnessAfterFlipProg L uIdx.val vIdx.val (decide (¬ G.Adj u v)) ε
    let s' := (Memory.spec 0).clientState s p
    (∀ w : Fin L.sSize, s'.mem (L.agreeCntBase + w.val) = agreeCount H ε (emb w)) ∧
    (∀ w : Fin L.sSize, s'.mem (L.isLightBase + w.val) = 1 ↔ IsEpsLight H ε (emb w)) ∧
    (∀ w : Fin L.sSize,
      s'.mem (L.uAgreeBase + w.val) =
        @ite ℕ (IsEpsAgreement H ε u (emb w)) (Classical.propDecidable _) 1 0) ∧
    (∀ w : Fin L.sSize,
      s'.mem (L.vAgreeBase + w.val) =
        @ite ℕ (IsEpsAgreement H ε v (emb w)) (Classical.propDecidable _) 1 0) ∧
    (∀ z : V, z ∉ affectedSet G u v →
      agreeCount H ε z = agreeCount G ε z ∧ (IsEpsLight H ε z ↔ IsEpsLight G ε z)) ∧
    memoryCost p s ≤
      12 * (G.degree u + G.degree v + 2) ^ 2 + 34 * (G.degree u + G.degree v + 2) + 26 ∧
    s'.frontier - s.frontier = L.sSize ∧
    L.sSize ≤ G.degree u + G.degree v + 2 := by
  classical
  intro H p s'
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hdisj
  have huvIdx : uIdx ≠ vIdx := fun h => huv (hu.symm.trans ((congrArg emb h).trans hv))
  have hsSize_eq : L.sSize = (affectedSet G u v).card := by
    have hbij : (Finset.univ : Finset (Fin L.sSize)).card = (affectedSet G u v).card := by
      refine Finset.card_bij (fun i _ => emb i) ?_ ?_ ?_
      · intro i _; exact (hemb (emb i)).mpr ⟨i, rfl⟩
      · intro i _ j _ h; exact emb.injective h
      · intro z hz; obtain ⟨i, rfl⟩ := (hemb z).mp hz; exact ⟨i, Finset.mem_univ i, rfl⟩
    simpa using hbij
  have hsSize_le : L.sSize ≤ G.degree u + G.degree v + 2 :=
    hsSize_eq ▸ card_affectedSet_le G u v
  let markBase := s.frontier
  let s1 := (Memory.spec 0).clientState s (Memory.alloc L.sSize)
  have hfr1 : s1.frontier = markBase + L.sSize := by
    dsimp only [s1, markBase]; rw [clientState_alloc_eq]
  have hmem1_lt : ∀ a < markBase, s1.mem a = s.mem a := by
    intro a ha
    dsimp only [s1, markBase]
    rw [clientState_alloc_eq]
    dsimp only
    exact ite_eq_right_of_eq_false _ _ (eq_false (by omega))
  have hzero1 : ∀ w < L.sSize, s1.mem (markBase + w) = 0 := by
    intro w hw
    dsimp only [s1, markBase]
    rw [clientState_alloc_eq]
    dsimp only
    exact ite_eq_left_of_eq_true _ _ (eq_true (by omega))
  have hinv1 : FlipStateInv L H emb adj uIdx vIdx markBase (IsEpsAgreement G ε) s1 := by
    refine ⟨fun x y => isEpsAgreement_comm G ε x y,
      fun x h => G.loopless.irrefl x (isEpsAgreement_adj h), ?_, hzero1, ?_, ?_, ?_, ?_⟩
    · refine ⟨fun i hi => ?_, fun i k hk => ?_⟩
      · rw [hmem1_lt _ (by omega)]; exact hcsr.1 i hi
      · have hk_lt : csrOffset adj i.val + k < csrOffset adj L.sSize := by
          have ha := csrOffset_succ adj i.isLt
          simp only [Fin.eta] at ha
          have hb := csrOffset_mono adj (by omega : i.val + 1 ≤ L.sSize)
          omega
        rw [hmem1_lt _ (by omega)]; exact hcsr.2 i k hk
    · intro w; rw [hmem1_lt _ (by omega)]; exact hdeg w
    · intro w; rw [hmem1_lt _ (by omega), hcnt w, relCount_isEpsAgreement]
    · intro w; rw [hmem1_lt _ (by omega), huAgree w, hu]
    · intro w; rw [hmem1_lt _ (by omega), hvAgree w, hv]
  -- Step 1: Pre-step (handles removing `{u, v}` if `+` to `-`)
  let preProg : Memory.Prog Unit :=
    if decide (¬ G.Adj u v) then
      pure ()
    else
      Memory.read (L.uAgreeBase + vIdx.val) >>= fun oldFlag =>
      if oldFlag = 1 then
        Memory.write (L.uAgreeBase + vIdx.val) 0 >>= fun _ =>
        Memory.write (L.vAgreeBase + uIdx.val) 0 >>= fun _ =>
        Memory.read (L.agreeCntBase + uIdx.val) >>= fun cu =>
        Memory.write (L.agreeCntBase + uIdx.val) (cu - 1) >>= fun _ =>
        Memory.read (L.agreeCntBase + vIdx.val) >>= fun cv =>
        Memory.write (L.agreeCntBase + vIdx.val) (cv - 1)
      else
        pure ()
  let R1 : V → V → Prop := relSetPair (IsEpsAgreement G ε) u v False
  have hR1_of_not_ag : ¬ IsEpsAgreement G ε u v → R1 = IsEpsAgreement G ε := by
    intro hnot
    funext a b; apply propext
    dsimp only [R1]
    rw [relSetPair_iff]
    by_cases hp : s(a, b) = s(u, v)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hp)]
      rcases Sym2.eq_iff.mp hp with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · rw [h1', h2']; exact ⟨False.elim, hnot⟩
      · rw [h1', h2']; exact ⟨False.elim, fun h => hnot ((isEpsAgreement_comm G ε v u).mp h)⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hp)]
  let s2 := (Memory.spec 0).clientState s1 preProg
  have hpre : s2.frontier = s1.frontier ∧
      FlipStateInv L H emb adj uIdx vIdx markBase R1 s2 ∧
      memoryCost preProg s1 ≤ 7 := by
    by_cases hneg : ¬ G.Adj u v
    · have hdec : decide (¬ G.Adj u v) = true := decide_eq_true hneg
      have hs2_eq : s2 = s1 := by
        dsimp only [s2, preProg]
        rw [hdec, ite_eq_left_of_eq_true _ _ (eq_true rfl), clientState_pure_eq]
      have hcost_pre : memoryCost preProg s1 ≤ 7 := by
        dsimp only [preProg]
        rw [hdec, ite_eq_left_of_eq_true _ _ (eq_true rfl), memoryCost_pure]; omega
      have hR1_fn := hR1_of_not_ag (fun h => hneg (isEpsAgreement_adj h))
      exact ⟨hs2_eq ▸ rfl, hs2_eq ▸ hR1_fn.symm ▸ hinv1, hcost_pre⟩
    · have hdec : decide (¬ G.Adj u v) = false := decide_eq_false hneg
      by_cases hagG : IsEpsAgreement G ε u v
      · have hold1 : s1.mem (L.uAgreeBase + vIdx.val) = 1 := by
          have := hinv1.uAgree_ok vIdx; rw [hu, hv] at this; simpa [hagG] using this
        have hcnt_ne : L.agreeCntBase + uIdx.val ≠ L.agreeCntBase + vIdx.val := by
          intro h; exact huvIdx (Fin.ext (by omega))
        let mem2 := Function.update
          (Function.update
            (Function.update (Function.update s1.mem (L.uAgreeBase + vIdx.val) 0)
              (L.vAgreeBase + uIdx.val) 0)
            (L.agreeCntBase + uIdx.val) (s1.mem (L.agreeCntBase + uIdx.val) - 1))
          (L.agreeCntBase + vIdx.val) (s1.mem (L.agreeCntBase + vIdx.val) - 1)
        have hs2_eq : s2 = ⟨mem2, s1.frontier⟩ := by
          dsimp only [s2, preProg]
          rw [hdec, ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true),
            clientState_bind_read, hold1, ite_eq_left_of_eq_true _ _ (eq_true rfl),
            clientState_bind_write, clientState_bind_write, clientState_bind_read]
          dsimp only
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            clientState_bind_write, clientState_bind_read]
          dsimp only
          rw [Function.update_of_ne hcnt_ne.symm, Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), clientState_write]
        have hcost_pre : memoryCost preProg s1 ≤ 7 := by
          dsimp only [preProg]
          rw [hdec, ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true),
            memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hold1,
            ite_eq_left_of_eq_true _ _ (eq_true rfl),
            memoryCost_bind', memoryCost_write, memoryCost_bind', memoryCost_write,
            memoryCost_bind', memoryCost_read, memoryCost_bind', memoryCost_write,
            memoryCost_bind', memoryCost_read, memoryCost_write]
        have hrem := relCount_relSetPair_remove hinv1.symm huv hagG not_false
        refine ⟨hs2_eq ▸ rfl, hs2_eq ▸ flipStateInv_update_uv huv hu hv
          ⟨h1, h2, h3, h4, h5, h6, h7⟩ hinv1 False 0 _ _ (by simp)
          (by rw [hinv1.cnt_ok uIdx, hu, hrem.2.2.1])
          (by rw [hinv1.cnt_ok vIdx, hv, hrem.2.2.2.1])
          hrem.2.2.2.2, hcost_pre⟩
      · have hold0 : s1.mem (L.uAgreeBase + vIdx.val) = 0 := by
          have := hinv1.uAgree_ok vIdx; rw [hu, hv] at this; simpa [hagG] using this
        have hs2_eq : s2 = s1 := by
          dsimp only [s2, preProg]
          rw [hdec, ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true),
            clientState_bind_read, hold0, ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
            clientState_pure_eq]
        have hcost_pre : memoryCost preProg s1 ≤ 7 := by
          dsimp only [preProg]
          rw [hdec, ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true),
            memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hold0,
            ite_eq_right_of_eq_false _ _ (eq_false (by omega)), memoryCost_pure]
          omega
        exact ⟨hs2_eq ▸ rfl, hs2_eq ▸ (hR1_of_not_ag hagG).symm ▸ hinv1, hcost_pre⟩
  obtain ⟨hfr2, hinv2, hcost2⟩ := hpre
  -- Step 2: Scan incident edges of `u` in `H[S]` (`w ≠ v`)
  let scanUProg := scanIncidentEndpointProg L markBase uIdx.val vIdx.val L.uAgreeBase ε
  let R2 := relUpdateList H ε emb uIdx vIdx R1 (adj uIdx)
  let s3 := (Memory.spec 0).clientState s2 scanUProg
  have hscanU : s3.frontier = s2.frontier ∧
      FlipStateInv L H emb adj uIdx vIdx markBase R2 s3 ∧
      memoryCost scanUProg s2 ≤ 3 + L.sSize * (12 + 6 * L.sSize) :=
    scanIncidentEndpointProg_spec (ε := ε) emb hemb hA huvIdx hu hv
      ⟨h1, h2, h3, h4, h5, h6, h7⟩ hinv2 (Or.inl ⟨rfl, rfl, rfl⟩)
  obtain ⟨hfr3, hinv3, hcost3⟩ := hscanU
  -- Step 3: Scan incident edges of `v` in `H[S]` (`w ≠ u`)
  let scanVProg := scanIncidentEndpointProg L markBase vIdx.val uIdx.val L.vAgreeBase ε
  let R3 := relUpdateList H ε emb vIdx uIdx R2 (adj vIdx)
  let s4 := (Memory.spec 0).clientState s3 scanVProg
  have hscanV : s4.frontier = s3.frontier ∧
      FlipStateInv L H emb adj uIdx vIdx markBase R3 s4 ∧
      memoryCost scanVProg s3 ≤ 3 + L.sSize * (12 + 6 * L.sSize) :=
    scanIncidentEndpointProg_spec (ε := ε) emb hemb hA huvIdx hu hv
      ⟨h1, h2, h3, h4, h5, h6, h7⟩ hinv3 (Or.inr ⟨rfl, rfl, rfl⟩)
  obtain ⟨hfr4, hinv4, hcost4⟩ := hscanV
  -- Step 4: Post-step (handles adding `{u, v}` if `-` to `+`)
  let postProg : Memory.Prog Unit :=
    if decide (¬ G.Adj u v) then
      Memory.read (L.degBase + uIdx.val) >>= fun degU =>
      Memory.read (L.degBase + vIdx.val) >>= fun degV =>
      countCommonNeighborsProg L.offBase L.edgeBase markBase uIdx.val vIdx.val >>= fun common =>
      let sym := degU + degV - 2 * common
      if ((sym : ℝ) / ((max degU degV : ℕ) : ℝ) < ε) then
        Memory.write (L.uAgreeBase + vIdx.val) 1 >>= fun _ =>
        Memory.write (L.vAgreeBase + uIdx.val) 1 >>= fun _ =>
        Memory.read (L.agreeCntBase + uIdx.val) >>= fun cu =>
        Memory.write (L.agreeCntBase + uIdx.val) (cu + 1) >>= fun _ =>
        Memory.read (L.agreeCntBase + vIdx.val) >>= fun cv =>
        Memory.write (L.agreeCntBase + vIdx.val) (cv + 1)
      else
        pure ()
    else
      pure ()
  have hR3_uv_false : ¬ R3 u v := by
    intro h
    have h1n : ¬ ∃ w ∈ adj vIdx, w ≠ uIdx ∧ s(u, v) = s(emb vIdx, emb w) := by
      rintro ⟨w, _, hwu, heq⟩
      rw [hv] at heq
      rcases Sym2.eq_iff.mp heq with ⟨h1', _⟩ | ⟨h1', _⟩
      · exact huv h1'
      · exact hwu (emb.injective (h1'.symm.trans hu.symm))
    have h2n : ¬ ∃ w ∈ adj uIdx, w ≠ vIdx ∧ s(u, v) = s(emb uIdx, emb w) := by
      rintro ⟨w, _, hwv, heq⟩
      rw [hu] at heq
      rcases Sym2.eq_iff.mp heq with ⟨_, h2'⟩ | ⟨_, h2'⟩
      · exact hwv (emb.injective (h2'.symm.trans hv.symm))
      · exact huv h2'.symm
    have h' : R1 u v := by
      dsimp only [R3, R2] at h
      rw [relUpdateList_iff, ite_eq_right_of_eq_false _ _ (eq_false h1n),
        relUpdateList_iff, ite_eq_right_of_eq_false _ _ (eq_false h2n)] at h
      exact h
    dsimp only [R1] at h'
    rw [relSetPair_iff, ite_eq_left_of_eq_true _ _ (eq_true rfl)] at h'
    exact h'
  have hR3_of_ne_uv : ∀ a b : V, s(a, b) ≠ s(u, v) → (R3 a b ↔ IsEpsAgreement H ε a b) := by
    intro a b hne
    by_cases h1e : ∃ w ∈ adj vIdx, w ≠ uIdx ∧ s(a, b) = s(emb vIdx, emb w)
    · dsimp only [R3]
      rw [relUpdateList_iff, ite_eq_left_of_eq_true _ _ (eq_true h1e)]
    · by_cases h2e : ∃ w ∈ adj uIdx, w ≠ vIdx ∧ s(a, b) = s(emb uIdx, emb w)
      · dsimp only [R3, R2]
        rw [relUpdateList_iff, ite_eq_right_of_eq_false _ _ (eq_false h1e),
          relUpdateList_iff, ite_eq_left_of_eq_true _ _ (eq_true h2e)]
      · dsimp only [R3, R2, R1]
        rw [relUpdateList_iff, ite_eq_right_of_eq_false _ _ (eq_false h1e),
          relUpdateList_iff, ite_eq_right_of_eq_false _ _ (eq_false h2e),
          relSetPair_iff, ite_eq_right_of_eq_false _ _ (eq_false hne)]
        by_cases ha_uv : a = u ∨ a = v
        · have hnot_H : ¬ H.Adj a b := by
            intro hadjH
            have hb_S : b ∈ affectedSet G u v := by
              rw [← affectedSet_flipEdge G u v, mem_affectedSet]
              rcases ha_uv with rfl | rfl
              · exact Or.inl hadjH
              · exact Or.inr (Or.inl hadjH)
            obtain ⟨w, rfl⟩ := (hemb b).mp hb_S
            rcases ha_uv with rfl | rfl
            · have hwv : w ≠ vIdx := fun h => hne (by rw [h, hv])
              have hw_mem : w ∈ adj uIdx :=
                (hA.mem_adj_iff uIdx w).mpr (show H.Adj (emb uIdx) (emb w) by rwa [hu])
              exact h2e ⟨w, hw_mem, hwv, by rw [hu]⟩
            · have hwu : w ≠ uIdx := fun h => hne (by rw [h, hu, Sym2.eq_swap])
              have hw_mem : w ∈ adj vIdx :=
                (hA.mem_adj_iff vIdx w).mpr (show H.Adj (emb vIdx) (emb w) by rwa [hv])
              exact h1e ⟨w, hw_mem, hwu, by rw [hv]⟩
          have hnot_G : ¬ G.Adj a b := fun h => hnot_H ((flipEdge_adj_of_ne G hne).mpr h)
          exact ⟨fun h => absurd (isEpsAgreement_adj h) hnot_G,
            fun h => absurd (isEpsAgreement_adj h) hnot_H⟩
        · push Not at ha_uv
          by_cases hb_uv : b = u ∨ b = v
          · have hnot_H : ¬ H.Adj b a := by
              intro hadjH
              have ha_S : a ∈ affectedSet G u v := by
                rw [← affectedSet_flipEdge G u v, mem_affectedSet]
                rcases hb_uv with rfl | rfl
                · exact Or.inl hadjH
                · exact Or.inr (Or.inl hadjH)
              obtain ⟨w, rfl⟩ := (hemb a).mp ha_S
              rcases hb_uv with rfl | rfl
              · have hwv : w ≠ vIdx := fun h => hne (by rw [h, hv, Sym2.eq_swap])
                have hw_mem : w ∈ adj uIdx :=
                  (hA.mem_adj_iff uIdx w).mpr (show H.Adj (emb uIdx) (emb w) by rwa [hu])
                exact h2e ⟨w, hw_mem, hwv, by rw [hu, Sym2.eq_swap]⟩
              · have hwu : w ≠ uIdx := fun h => hne (by rw [h, hu])
                have hw_mem : w ∈ adj vIdx :=
                  (hA.mem_adj_iff vIdx w).mpr (show H.Adj (emb vIdx) (emb w) by rwa [hv])
                exact h1e ⟨w, hw_mem, hwu, by rw [hv, Sym2.eq_swap]⟩
            have hnot_G : ¬ G.Adj a b := fun h => hnot_H ((flipEdge_adj_of_ne G hne).mpr h).symm
            exact ⟨fun h => absurd (isEpsAgreement_adj h) hnot_G,
              fun h => absurd (isEpsAgreement_adj h).symm hnot_H⟩
          · push Not at hb_uv
            exact (isEpsAgreement_flipEdge_of_disjoint G ha_uv.1 ha_uv.2 hb_uv.1 hb_uv.2).symm
  have hR3_eq_H_of_not_ag : ¬ IsEpsAgreement H ε u v → R3 = IsEpsAgreement H ε := by
    intro hnot
    funext a b; apply propext
    by_cases hp : s(a, b) = s(u, v)
    · rcases Sym2.eq_iff.mp hp with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · rw [h1', h2']; exact ⟨fun h => absurd h hR3_uv_false, fun h => absurd h hnot⟩
      · rw [h1', h2']
        exact ⟨fun h => absurd ((hinv4.symm v u).mp h) hR3_uv_false,
          fun h => absurd ((isEpsAgreement_comm H ε v u).mp h) hnot⟩
    · exact hR3_of_ne_uv a b hp
  let s5 := (Memory.spec 0).clientState s4 postProg
  have hpost : s5.frontier = s4.frontier ∧
      FlipStateInv L H emb adj uIdx vIdx markBase (IsEpsAgreement H ε) s5 ∧
      memoryCost postProg s4 ≤ 12 + 6 * L.sSize := by
    classical
    by_cases hneg : ¬ G.Adj u v
    · have hdec : decide (¬ G.Adj u v) = true := decide_eq_true hneg
      have hadjH_uv : H.Adj u v := (flipEdge_adj_endpoints G huv).mpr hneg
      have hdisj_edge : ∀ e < csrOffset adj L.sSize, ∀ w < L.sSize,
          L.edgeBase + e ≠ markBase + w := fun e he w hw => by omega
      have hdegU : s4.mem (L.degBase + uIdx.val) = H.degree u := by
        have h := hinv4.deg_ok uIdx; rwa [hu] at h
      have hdegV : s4.mem (L.degBase + vIdx.val) = H.degree v := by
        have h := hinv4.deg_ok vIdx; rwa [hv] at h
      have hcc := countCommonNeighborsProg_spec hA hinv4.csr hdisj_edge hinv4.zero_mark uIdx vIdx
      have hcomm_eq : ((inducedLocalGraph H emb).neighborFinset uIdx ∩
            (inducedLocalGraph H emb).neighborFinset vIdx).card =
          (H.neighborFinset u ∩ H.neighborFinset v).card := by
        have h := local_common_neighbors_eq G emb hemb hu hv (Or.inl rfl) (w := vIdx)
        rwa [hu, hv] at h
      have hiff_uv : (((H.degree u + H.degree v -
            2 * ((inducedLocalGraph H emb).neighborFinset uIdx ∩
              (inducedLocalGraph H emb).neighborFinset vIdx).card : ℕ) : ℝ) /
            ((max (H.degree u) (H.degree v) : ℕ) : ℝ) < ε) ↔
          IsEpsAgreement H ε u v := by
        rw [hcomm_eq, isEpsAgreement_iff, nonAgreement_eq, card_symmDiff_neighborFinset_eq H]
        exact ⟨fun h => ⟨hadjH_uv, h⟩, fun h => h.2⟩
      have hR4_eq : relSetPair R3 u v (IsEpsAgreement H ε u v) = IsEpsAgreement H ε := by
        funext a b; apply propext
        rw [relSetPair_iff]
        by_cases hp : s(a, b) = s(u, v)
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hp)]
          rcases Sym2.eq_iff.mp hp with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · rw [h1', h2']
          · rw [h1', h2']; exact isEpsAgreement_comm H ε u v
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hp)]
          exact hR3_of_ne_uv a b hp
      have hdu_le : (inducedLocalGraph H emb).degree uIdx ≤ L.sSize := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact le_trans (Finset.card_le_univ _) (by simp)
      have hdv_le : (inducedLocalGraph H emb).degree vIdx ≤ L.sSize := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact le_trans (Finset.card_le_univ _) (by simp)
      by_cases hagH : IsEpsAgreement H ε u v
      · have hcnt_ne : L.agreeCntBase + uIdx.val ≠ L.agreeCntBase + vIdx.val := by
          intro h; exact huvIdx (Fin.ext (by omega))
        let mem5 := Function.update
          (Function.update
            (Function.update (Function.update s4.mem (L.uAgreeBase + vIdx.val) 1)
              (L.vAgreeBase + uIdx.val) 1)
            (L.agreeCntBase + uIdx.val) (s4.mem (L.agreeCntBase + uIdx.val) + 1))
          (L.agreeCntBase + vIdx.val) (s4.mem (L.agreeCntBase + vIdx.val) + 1)
        have hs5_eq : s5 = ⟨mem5, s4.frontier⟩ := by
          dsimp only [s5, postProg]
          rw [hdec, ite_eq_left_of_eq_true _ _ (eq_true rfl),
            clientState_bind_read, hdegU, clientState_bind_read, hdegV,
            clientState_bind_eq, hcc.1, hcc.2.1,
            ite_eq_left_of_eq_true _ _ (eq_true (hiff_uv.mpr hagH)),
            clientState_bind_write, clientState_bind_write, clientState_bind_read]
          dsimp only
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            clientState_bind_write, clientState_bind_read]
          dsimp only
          rw [Function.update_of_ne hcnt_ne.symm, Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), clientState_write]
        have hcost_post : memoryCost postProg s4 ≤ 12 + 6 * L.sSize := by
          dsimp only [postProg]
          rw [hdec, ite_eq_left_of_eq_true _ _ (eq_true rfl),
            memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hdegU,
            memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hdegV,
            memoryCost_bind', hcc.1, hcc.2.1,
            ite_eq_left_of_eq_true _ _ (eq_true (hiff_uv.mpr hagH)),
            memoryCost_bind', memoryCost_write, memoryCost_bind', memoryCost_write,
            memoryCost_bind', memoryCost_read, memoryCost_bind', memoryCost_write,
            memoryCost_bind', memoryCost_read, memoryCost_write]
          have hc : memoryCost (countCommonNeighborsProg L.offBase L.edgeBase markBase
              uIdx.val vIdx.val) s4 ≤ 4 + 4 * (inducedLocalGraph H emb).degree uIdx +
              2 * (inducedLocalGraph H emb).degree vIdx := hcc.2.2
          omega
        have hadd := relCount_relSetPair_add hinv4.symm huv hR3_uv_false hagH
        refine ⟨hs5_eq ▸ rfl, hs5_eq ▸ hR4_eq ▸ flipStateInv_update_uv huv hu hv
          ⟨h1, h2, h3, h4, h5, h6, h7⟩ hinv4 (IsEpsAgreement H ε u v) 1 _ _ (by simp [hagH])
          (by rw [hinv4.cnt_ok uIdx, hu, hadd.1])
          (by rw [hinv4.cnt_ok vIdx, hv, hadd.2.1])
          hadd.2.2, hcost_post⟩
      · have hnot_lt : ¬ (((H.degree u + H.degree v -
              2 * ((inducedLocalGraph H emb).neighborFinset uIdx ∩
                (inducedLocalGraph H emb).neighborFinset vIdx).card : ℕ) : ℝ) /
              ((max (H.degree u) (H.degree v) : ℕ) : ℝ) < ε) :=
          fun h => hagH (hiff_uv.mp h)
        have hs5_eq : s5 = s4 := by
          dsimp only [s5, postProg]
          rw [hdec, ite_eq_left_of_eq_true _ _ (eq_true rfl),
            clientState_bind_read, hdegU, clientState_bind_read, hdegV,
            clientState_bind_eq, hcc.1, hcc.2.1,
            ite_eq_right_of_eq_false _ _ (eq_false hnot_lt), clientState_pure_eq]
        have hcost_post : memoryCost postProg s4 ≤ 12 + 6 * L.sSize := by
          dsimp only [postProg]
          rw [hdec, ite_eq_left_of_eq_true _ _ (eq_true rfl),
            memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hdegU,
            memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hdegV,
            memoryCost_bind', hcc.1, hcc.2.1,
            ite_eq_right_of_eq_false _ _ (eq_false hnot_lt), memoryCost_pure]
          have hc : memoryCost (countCommonNeighborsProg L.offBase L.edgeBase markBase
              uIdx.val vIdx.val) s4 ≤ 4 + 4 * (inducedLocalGraph H emb).degree uIdx +
              2 * (inducedLocalGraph H emb).degree vIdx := hcc.2.2
          omega
        exact ⟨hs5_eq ▸ rfl, hs5_eq ▸ (hR3_eq_H_of_not_ag hagH) ▸ hinv4, hcost_post⟩
    · have hadjG : G.Adj u v := not_not.mp hneg
      have hdec : decide (¬ G.Adj u v) = false := decide_eq_false hneg
      have hs5_eq : s5 = s4 := by
        dsimp only [s5, postProg]
        rw [hdec, ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true), clientState_pure_eq]
      have hcost_post : memoryCost postProg s4 ≤ 12 + 6 * L.sSize := by
        dsimp only [postProg]
        rw [hdec, ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true), memoryCost_pure]
        omega
      have hnot_H_uv : ¬ IsEpsAgreement H ε u v := fun h =>
        ((flipEdge_adj_endpoints G huv).mp (isEpsAgreement_adj h)) hadjG
      exact ⟨hs5_eq ▸ rfl, hs5_eq ▸ (hR3_eq_H_of_not_ag hnot_H_uv) ▸ hinv4, hcost_post⟩
  obtain ⟨hfr5, hinv5, hcost5⟩ := hpost
  -- Step 5: Recompute `isLight` for all `w ∈ Fin L.sSize`
  let lightBody : ℕ → Memory.Prog Unit := fun w =>
    Memory.read (L.degBase + w) >>= fun degW =>
    Memory.read (L.agreeCntBase + w) >>= fun cntW =>
    let flag := if ((cntW : ℝ) < ε * (degW : ℝ)) then 1 else 0
    Memory.write (L.isLightBase + w) flag
  have hlightLoop := forRangeProg_inv 0 L.sSize lightBody
    (fun k t =>
      t.frontier = s5.frontier ∧
      (∀ a, (∀ w < L.sSize, a ≠ L.isLightBase + w) → t.mem a = s5.mem a) ∧
      (∀ w : Fin L.sSize, w.val < k →
        (t.mem (L.isLightBase + w.val) = 1 ↔ IsEpsLight H ε (emb w))))
    (fun _ => 3)
    (fun i hi t ⟨hfr_t, hout_t, hdone_t⟩ => by
      simp only [Nat.zero_add]
      let w : Fin L.sSize := ⟨i, hi⟩
      have hdegW : t.mem (L.degBase + i) = H.degree (emb w) := by
        rw [hout_t _ (fun z hz => by omega)]; exact hinv5.deg_ok w
      have hcntW : t.mem (L.agreeCntBase + i) = agreeCount H ε (emb w) := by
        rw [hout_t _ (fun z hz => by omega), hinv5.cnt_ok w, relCount_isEpsAgreement]
      have hst_t : (Memory.spec 0).clientState t (lightBody i) =
          ⟨Function.update t.mem (L.isLightBase + i)
            (if ((agreeCount H ε (emb w) : ℝ) < ε * (H.degree (emb w) : ℝ)) then 1 else 0),
           t.frontier⟩ := by
        dsimp only [lightBody]
        rw [clientState_bind_read, hdegW, clientState_bind_read, hcntW, clientState_write]
      refine ⟨?_, ?_⟩
      · rw [hst_t]
        refine ⟨hfr_t, fun a ha => ?_, fun z hz => ?_⟩
        · dsimp only
          rw [Function.update_of_ne (ha i hi), hout_t a ha]
        · dsimp only
          by_cases hzi : z.val = i
          · have hzw : z = w := Fin.ext hzi
            subst hzw
            rw [Function.update_self, isEpsLight_iff]
            split_ifs with h <;> simp [h]
          · have hne : L.isLightBase + z.val ≠ L.isLightBase + i := by omega
            rw [Function.update_of_ne hne]
            exact hdone_t z (by omega)
      · dsimp only [lightBody]
        rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
          memoryCost_write])
    (s := s5)
    ⟨rfl, fun _ _ => rfl, fun _ h => by omega⟩
  set s6 := (Memory.spec 0).clientState s5 (forRangeProg 0 L.sSize lightBody)
  obtain ⟨⟨hfr6, hout6, hlight6⟩, hcost6⟩ := hlightLoop
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hcost6
  have hs'_eq : s' = s6 := by
    dsimp only [s', p]
    rw [updateLightnessAfterFlipProg_eq_bind, clientState_bind_eq, clientResult_alloc_eq,
      clientState_bind_eq, clientState_bind_eq, clientState_bind_eq, clientState_bind_eq]
  have hcost_all : memoryCost p s ≤
      12 * (G.degree u + G.degree v + 2) ^ 2 + 34 * (G.degree u + G.degree v + 2) + 26 := by
    have hcost_sSize : memoryCost p s ≤ 12 * L.sSize ^ 2 + 34 * L.sSize + 26 := by
      dsimp only [p]
      rw [updateLightnessAfterFlipProg_eq_bind, memoryCost_bind', memoryCost_alloc,
        clientResult_alloc_eq, memoryCost_bind', memoryCost_bind', memoryCost_bind',
        memoryCost_bind']
      change (L.sSize + 1) + (memoryCost preProg s1 +
        (memoryCost scanUProg s2 +
          (memoryCost scanVProg s3 +
            (memoryCost postProg s4 + memoryCost (forRangeProg 0 L.sSize lightBody) s5)))) ≤ _
      have hsq : L.sSize * (12 + 6 * L.sSize) = 12 * L.sSize + 6 * L.sSize ^ 2 := by ring
      omega
    have hmono1 : L.sSize ^ 2 ≤ (G.degree u + G.degree v + 2) ^ 2 :=
      Nat.pow_le_pow_left hsSize_le 2
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, hcost_all, ?_, hsSize_le⟩
  · intro w
    rw [hs'_eq, hout6 _ (fun z hz => by omega), hinv5.cnt_ok w, relCount_isEpsAgreement]
  · intro w
    rw [hs'_eq]; exact hlight6 w w.isLt
  · intro w
    rw [hs'_eq, hout6 _ (fun z hz => by omega), hinv5.uAgree_ok w, hu]
  · intro w
    rw [hs'_eq, hout6 _ (fun z hz => by omega), hinv5.vAgree_ok w, hv]
  · intro z hz
    exact ⟨(cor_agreecount_not_changing_non_neighbors G hz).symm,
      (thm_lightness_edge_flip_iff G hz).symm⟩
  · rw [hs'_eq, hfr6, hfr5, hfr4, hfr3, hfr2, hfr1]; omega

/-- Joint non-vacuity witness for `thm_flip_edge_time_complexity_updating_g_plus`:
for every finite simple graph `G`, vertices `u, v`, and threshold `ε`, there exist
an explicit `LocalFlipLayout`, an embedding of `affectedSet G u v`, a CSR adjacency list of
$H^+[S]$, and an initial `Memory.State` satisfying all hypotheses of the theorem. -/
public theorem exists_localFlipState (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (ε : ℝ) :
    ∃ (L : LocalFlipLayout) (emb : Fin L.sSize ↪ V) (uIdx vIdx : Fin L.sSize)
      (adj : Fin L.sSize → List (Fin L.sSize)) (s : Memory.State),
      (∀ z : V, z ∈ affectedSet G u v ↔ ∃ i : Fin L.sSize, emb i = z) ∧
      emb uIdx = u ∧ emb vIdx = v ∧
      AdjListRepresents adj (inducedLocalGraph (flipEdge G u v) emb) ∧
      L.Disjoint (csrOffset adj L.sSize) s.frontier ∧
      CSRAt adj L.offBase L.edgeBase s.mem ∧
      (∀ w : Fin L.sSize, s.mem (L.degBase + w.val) = (flipEdge G u v).degree (emb w)) ∧
      (∀ w : Fin L.sSize, s.mem (L.agreeCntBase + w.val) = agreeCount G ε (emb w)) ∧
      (∀ w : Fin L.sSize,
        s.mem (L.uAgreeBase + w.val) =
          @ite ℕ (IsEpsAgreement G ε u (emb w)) (Classical.propDecidable _) 1 0) ∧
      (∀ w : Fin L.sSize,
        s.mem (L.vAgreeBase + w.val) =
          @ite ℕ (IsEpsAgreement G ε v (emb w)) (Classical.propDecidable _) 1 0) := by
  classical
  let S := affectedSet G u v
  let sSize := S.card
  let eEquiv : Fin sSize ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let emb : Fin sSize ↪ V :=
    ⟨fun i => (eEquiv i).val, fun i j h => eEquiv.injective (Subtype.ext h)⟩
  have hemb : ∀ z : V, z ∈ S ↔ ∃ i : Fin sSize, emb i = z := by
    intro z
    constructor
    · intro hz
      refine ⟨eEquiv.symm ⟨z, hz⟩, ?_⟩
      change (eEquiv (eEquiv.symm ⟨z, hz⟩)).val = z
      simp
    · rintro ⟨i, rfl⟩
      exact (eEquiv i).property
  have huS : u ∈ S := (mem_affectedSet G u v u).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hvS : v ∈ S := (mem_affectedSet G u v v).mpr (Or.inr (Or.inr (Or.inr rfl)))
  obtain ⟨uIdx, hu⟩ := (hemb u).mp huS
  obtain ⟨vIdx, hv⟩ := (hemb v).mp hvS
  obtain ⟨adj, hA⟩ := exists_adjListRepresents (inducedLocalGraph (flipEdge G u v) emb)
  let numE := csrOffset adj sSize
  let L : LocalFlipLayout :=
    { sSize := sSize
      offBase := 0
      edgeBase := sSize + 1
      degBase := sSize + 1 + numE
      agreeCntBase := 2 * sSize + 1 + numE
      isLightBase := 3 * sSize + 1 + numE
      uAgreeBase := 4 * sSize + 1 + numE
      vAgreeBase := 5 * sSize + 1 + numE }
  let fr := 6 * sSize + 1 + numE
  let edgeVal : ℕ → ℕ := fun e =>
    if h : ∃ p : Fin sSize × ℕ, p.2 < (adj p.1).length ∧ csrOffset adj p.1.val + p.2 = e then
      ((adj (Classical.choose h).1)[(Classical.choose h).2]'(Classical.choose_spec h).1).val
    else 0
  have hedgeVal_spec : ∀ (i : Fin sSize) (k : ℕ) (hk : k < (adj i).length),
      edgeVal (csrOffset adj i.val + k) = ((adj i)[k]'hk).val := by
    intro i k hk
    have hex : ∃ p : Fin sSize × ℕ, p.2 < (adj p.1).length ∧
        csrOffset adj p.1.val + p.2 = csrOffset adj i.val + k := ⟨(i, k), hk, rfl⟩
    dsimp only [edgeVal]
    simp only [hex, ↓reduceDIte]
    have hspec := Classical.choose_spec hex
    have h1 : (Classical.choose hex).1.val = i.val := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hm1 := csrOffset_succ adj (Classical.choose hex).1.isLt
        simp only [Fin.eta] at hm1
        have hm2 := csrOffset_mono adj (by omega : (Classical.choose hex).1.val + 1 ≤ i.val)
        omega
      · have hm1 := csrOffset_succ adj i.isLt
        simp only [Fin.eta] at hm1
        have hm2 := csrOffset_mono adj (by omega : i.val + 1 ≤ (Classical.choose hex).1.val)
        omega
    have hp1 : (Classical.choose hex).1 = i := Fin.ext h1
    have hp2 : (Classical.choose hex).2 = k := by
      have h2 := hspec.2
      rw [hp1] at h2
      omega
    have hget :
        (adj (Classical.choose hex).1)[(Classical.choose hex).2]'hspec.1 = (adj i)[k]'hk := by
      simp only [hp1, hp2]
    exact congrArg Fin.val hget
  let mem : ℕ → ℕ := fun a =>
    if h1 : a < L.edgeBase then csrOffset adj a
    else if h2 : a < L.degBase then edgeVal (a - L.edgeBase)
    else if h3 : a < L.agreeCntBase then
      (flipEdge G u v).degree (emb ⟨a - L.degBase, by dsimp only [L] at h2 h3 ⊢; omega⟩)
    else if h4 : a < L.isLightBase then
      agreeCount G ε (emb ⟨a - L.agreeCntBase, by dsimp only [L] at h3 h4 ⊢; omega⟩)
    else if h5 : a < L.uAgreeBase then 0
    else if h6 : a < L.vAgreeBase then
      if IsEpsAgreement G ε u (emb ⟨a - L.uAgreeBase, by dsimp only [L] at h5 h6 ⊢; omega⟩)
      then 1 else 0
    else if h7 : a < fr then
      if IsEpsAgreement G ε v (emb ⟨a - L.vAgreeBase, by dsimp only [L, fr] at h6 h7 ⊢; omega⟩)
      then 1 else 0
    else 0
  refine ⟨L, emb, uIdx, vIdx, adj, ⟨mem, fr⟩, hemb, hu, hv, hA,
    ⟨by dsimp only [L]; omega, by dsimp only [L]; omega, by dsimp only [L]; omega,
     by dsimp only [L]; omega, by dsimp only [L]; omega, by dsimp only [L]; omega,
     by dsimp only [L, fr]; omega⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun i hi => ?_, fun i k hk => ?_⟩
    · have hi' : i ≤ sSize := hi
      dsimp only [mem, L]
      rw [Nat.zero_add]
      simp only [show i < sSize + 1 by omega, ↓reduceDIte]
    · have hi_lt : i.val < sSize := i.isLt
      have hk_lt : csrOffset adj i.val + k < numE := by
        have ha := csrOffset_succ adj hi_lt
        simp only [Fin.eta] at ha
        have hb := csrOffset_mono adj (by omega : i.val + 1 ≤ sSize)
        omega
      dsimp only [mem, L]
      simp only [show ¬ (sSize + 1 + csrOffset adj i.val + k < sSize + 1) by omega,
        show sSize + 1 + csrOffset adj i.val + k < sSize + 1 + numE by omega, ↓reduceDIte]
      have hsub : sSize + 1 + csrOffset adj i.val + k - (sSize + 1) = csrOffset adj i.val + k := by
        omega
      rw [hsub]
      exact hedgeVal_spec i k hk
  · intro w
    have hw_lt : w.val < sSize := w.isLt
    dsimp only [mem, L]
    simp only [
      show ¬ (sSize + 1 + numE + w.val < sSize + 1) by omega,
      show ¬ (sSize + 1 + numE + w.val < sSize + 1 + numE) by omega,
      show sSize + 1 + numE + w.val < 2 * sSize + 1 + numE by omega, ↓reduceDIte]
    have hidx : (⟨sSize + 1 + numE + w.val - (sSize + 1 + numE), by omega⟩ : Fin sSize) = w :=
      Fin.ext (by dsimp only; omega)
    rw [hidx]
  · intro w
    have hw_lt : w.val < sSize := w.isLt
    dsimp only [mem, L]
    simp only [
      show ¬ (2 * sSize + 1 + numE + w.val < sSize + 1) by omega,
      show ¬ (2 * sSize + 1 + numE + w.val < sSize + 1 + numE) by omega,
      show ¬ (2 * sSize + 1 + numE + w.val < 2 * sSize + 1 + numE) by omega,
      show 2 * sSize + 1 + numE + w.val < 3 * sSize + 1 + numE by omega, ↓reduceDIte]
    have hidx : (⟨2 * sSize + 1 + numE + w.val - (2 * sSize + 1 + numE), by omega⟩ : Fin sSize) =
        w := Fin.ext (by dsimp only; omega)
    rw [hidx]
  · intro w
    have hw_lt : w.val < sSize := w.isLt
    dsimp only [mem, L]
    simp only [
      show ¬ (4 * sSize + 1 + numE + w.val < sSize + 1) by omega,
      show ¬ (4 * sSize + 1 + numE + w.val < sSize + 1 + numE) by omega,
      show ¬ (4 * sSize + 1 + numE + w.val < 2 * sSize + 1 + numE) by omega,
      show ¬ (4 * sSize + 1 + numE + w.val < 3 * sSize + 1 + numE) by omega,
      show ¬ (4 * sSize + 1 + numE + w.val < 4 * sSize + 1 + numE) by omega,
      show 4 * sSize + 1 + numE + w.val < 5 * sSize + 1 + numE by omega, ↓reduceDIte]
    have hidx : (⟨4 * sSize + 1 + numE + w.val - (4 * sSize + 1 + numE), by omega⟩ : Fin sSize) =
        w := Fin.ext (by dsimp only; omega)
    rw [hidx]
  · intro w
    have hw_lt : w.val < sSize := w.isLt
    dsimp only [mem, L, fr]
    simp only [
      show ¬ (5 * sSize + 1 + numE + w.val < sSize + 1) by omega,
      show ¬ (5 * sSize + 1 + numE + w.val < sSize + 1 + numE) by omega,
      show ¬ (5 * sSize + 1 + numE + w.val < 2 * sSize + 1 + numE) by omega,
      show ¬ (5 * sSize + 1 + numE + w.val < 3 * sSize + 1 + numE) by omega,
      show ¬ (5 * sSize + 1 + numE + w.val < 4 * sSize + 1 + numE) by omega,
      show ¬ (5 * sSize + 1 + numE + w.val < 5 * sSize + 1 + numE) by omega,
      show 5 * sSize + 1 + numE + w.val < 6 * sSize + 1 + numE by omega, ↓reduceDIte]
    have hidx : (⟨5 * sSize + 1 + numE + w.val - (5 * sSize + 1 + numE), by omega⟩ : Fin sSize) =
        w := Fin.ext (by dsimp only; omega)
    rw [hidx]

end DynamicLightnessTheorem

end Papers.arxiv_2211_07000
