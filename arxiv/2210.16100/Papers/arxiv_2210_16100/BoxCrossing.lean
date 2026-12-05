module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob van den Berg, Henk Don, "An OSSS-type
   inequality for uniformly drawn subsets of fixed size", arXiv:2210.16100,
   https://arxiv.org/abs/2210.16100. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_16100.BoxExploration

/-!
# Schramm–Steif Monochromatic Arm Extraction and Revealment Decay Bounds

Formalization of the revealment estimates in Section 3.2 (`\label{sec-proof-thm-5.1}`, Eqs. 27–31)
of Jacob van den Berg and Henk Don, *"An OSSS-type inequality for uniformly drawn subsets of fixed
size"*, `arXiv:2210.16100`:

1. **Monochromatic arm extraction** (`arm_of_isRevealed_schrammSteifTree`): if a box site $w$ is
   revealed by `schrammSteifTree hR y₀` and has vertical distance $M = |y(w) - y_0| \ge 4$ from
   $y_0$, then `extendBoxConfig _ ω` contains either a `true` path from `hexBall p_w 2` to
   `hexSphere p_w (M - 2)` or a `false` path from `hexBall p_w 2` to `hexSphere p_w (M - 2)`.
2. **Single-tree and height-averaged revealment decay** (`revealment_schrammSteifTree_le`,
   `avg_revealment_schrammSteifTree_le`): polynomial decay $O(M^{-c_4})$ for individual trees
   and $O(R^{-\alpha})$ ($\alpha = \min(c_4, 1/2) > 0$) when averaged over
   $y_0 \in \mathrm{Fin}\, R$.

## Main declarations

- `Papers.arxiv_2210_16100.arm_of_isRevealed_schrammSteifTree`,
  `Papers.arxiv_2210_16100.critProb_hexArmEvent_two_le`,
  `Papers.arxiv_2210_16100.schrammSteifRevealmentConst`,
  `Papers.arxiv_2210_16100.revealment_schrammSteifTree_le`.
- `Papers.arxiv_2210_16100.boxCrossingExp`,
  `Papers.arxiv_2210_16100.schrammSteifAvgRevealmentConst`,
  `Papers.arxiv_2210_16100.avg_revealment_schrammSteifTree_le`.

## Source correspondence

- Section 3.2: `arm_of_isRevealed_schrammSteifTree`,
  `revealment_schrammSteifTree_le` (Eqs. 27–29), `avg_revealment_schrammSteifTree_le`
  (Eqs. 30–31).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_16100

open MeasureTheory ProbabilityTheory Set Finset

/-! ### Monochromatic Arm Extraction and Revealment Decay Bounds -/

section RevealmentBounds

private lemma exists_false_walk_to_B1_in_rightFaces {D : Finset (ℤ × ℤ)} (hD : IsHexJordanDomain D)
    {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D) {k₂ k₃ k₄ : ℕ}
    (hc : IsFourArcCorners D e₀ k₂ k₃ k₄) {σ : (ℤ × ℤ) → Bool}
    {b : ℕ} (hb : b < (exploreWalk D (bdryBeta D e₀ k₂) σ
      (fun e ↦ decide (e ∈ bdryArc D e₀ k₃ (bdryOrbitLen D e₀))) (startEdge D e₀ k₂ σ)).length)
    (hbR : hexRight ((exploreWalk D (bdryBeta D e₀ k₂) σ
      (fun e ↦ decide (e ∈ bdryArc D e₀ k₃ (bdryOrbitLen D e₀)))
      (startEdge D e₀ k₂ σ))[b]'hb) ∈ D) :
    ∃ u ∈ edgeFaces (bdryArc D e₀ k₂ k₃),
      ∃ w : SimpleGraph.triangularLatticeGraph.Walk u
        (hexRight ((exploreWalk D (bdryBeta D e₀ k₂) σ
          (fun e ↦ decide (e ∈ bdryArc D e₀ k₃ (bdryOrbitLen D e₀)))
          (startEdge D e₀ k₂ σ))[b]'hb)),
        ∀ p ∈ w.support, p ∈ rightFaces D
          (exploreWalk D (bdryBeta D e₀ k₂) σ
            (fun e ↦ decide (e ∈ bdryArc D e₀ k₃ (bdryOrbitLen D e₀)))
            (startEdge D e₀ k₂ σ)) := by
  set N := bdryOrbitLen D e₀
  set β := bdryBeta D e₀ k₂
  set e_s := startEdge D e₀ k₂ σ
  set stop : HexDirEdge → Bool := fun e ↦ decide (e ∈ bdryArc D e₀ k₃ N)
  set W := exploreWalkAux D β σ stop (inDomEdges D).card e_s
  have hb_len : b < W.length := hb
  change hexRight (W[b]'hb_len) ∈ D at hbR
  change ∃ u ∈ edgeFaces (bdryArc D e₀ k₂ k₃),
    ∃ w : SimpleGraph.triangularLatticeGraph.Walk u (hexRight (W[b]'hb_len)),
      ∀ p ∈ w.support, p ∈ rightFaces D W
  have hMN : k₂ < N := by
    have := hc.k2_lt_k3; have := hc.k3_lt_k4; have := hc.k4_lt_N; omega
  have he_s_in : e_s ∈ inDomEdges D := startEdge_mem_inDomEdges he₀ k₂ σ
  have hsingle := (bdryEdges_single_cycle hD he₀).1
  classical
  let P : ℕ → Prop := fun a ↦
    a ≤ b ∧ ∀ i (_hi1 : a ≤ i) (_hi2 : i ≤ b), hexRight (W[i]'(by omega)) ∈ D
  have hexP : ∃ a, P a := ⟨b, le_rfl, fun i hi1 hi2 ↦ by
    have : i = b := le_antisymm hi2 hi1; subst this; exact hbR⟩
  set a := Nat.find hexP
  have ha : P a := Nat.find_spec hexP
  obtain ⟨w, hw⟩ := exists_walk_rightFaces (D := D) (β := β) (σ := σ) (stop := stop)
    (n := (inDomEdges D).card) (e_start := e_s) ha.1 hb ha.2
  refine ⟨hexRight (W[a]'(by omega)), ?_, w, hw⟩
  rcases Nat.eq_zero_or_pos a with ha0 | hapos
  · have h0 : W[a]'(by omega) = e_s := by
      simp only [ha0]; exact exploreWalkAux_getElem_zero _ _
    rw [h0]
    have hR0 : hexRight e_s ∈ D := h0 ▸ ha.2 a le_rfl ha.1
    have hse_eq : e_s = if σ (hexLeft ((bdryNext D)^[k₂ - 1] e₀)) = true then
        (bdryNext D)^[k₂ - 1] e₀ else hexRev ((bdryNext D)^[k₂ - 1] e₀) := rfl
    rw [hse_eq] at hR0 ⊢
    split_ifs at hR0 ⊢ with hσ
    · exfalso; exact (mem_bdryEdges_iff.mp (bdryNext_iterate_mem he₀ (k₂ - 1))).2 hR0
    · rw [hexRight_hexRev, hc.corner2]
      exact mem_edgeFaces.mpr ⟨_, mem_bdryArc_iff.mpr ⟨k₂, le_rfl, hc.k2_lt_k3, rfl⟩, rfl⟩
  · have hnot : hexRight (W[a - 1]'(by omega)) ∉ D := by
      intro hmem
      exact Nat.find_min hexP (by omega : a - 1 < a) ⟨by omega, fun i hi1 hi2 ↦ by
        rcases (show i = a - 1 ∨ a ≤ i by omega) with rfl | hge
        · exact hmem
        · exact ha.2 i hge hi2⟩
    have hin := exploreWalkAux_subset_inDomEdges he_s_in _
      (List.getElem_mem (l := W) (n := a - 1) (by omega))
    have hL : hexLeft (W[a - 1]'(by omega)) ∈ D := by
      rcases mem_inDomEdges_iff.mp hin with hL | hR
      · exact hL
      · exact absurd hR hnot
    obtain ⟨j, hjN, hjeq⟩ := hsingle _ (mem_bdryEdges_iff.mpr ⟨hL, hnot⟩)
    have hW_len : W.length = (exploreWalkAux D β σ stop (inDomEdges D).card e_s).length := rfl
    have hst := exploreWalkAux_getElem_succ (D := D) (β := β) (σ := σ) (stop := stop)
      (n := (inDomEdges D).card) (e := e_s) (i := a - 1) (by rw [← hW_len]; omega)
    have hnostop : j < k₃ := by
      by_contra hge3
      exact (of_decide_eq_false hst.1)
        (hjeq ▸ mem_bdryArc_iff.mpr ⟨j, not_lt.mp hge3, hjN, rfl⟩)
    have hj1_ge : k₂ ≤ j + 1 := by
      have ht := hst.2.1
      have hjeq' : (bdryNext D)^[j] e₀ =
          (exploreWalkAux D β σ stop (inDomEdges D).card e_s)[a - 1]'(by omega) := hjeq
      have hj1N : j + 1 < N := by
        have := hc.k3_lt_k4; have := hc.k4_lt_N; omega
      rw [← hjeq', invTgt_bdryEdge_iff he₀ hMN hjN, Nat.mod_eq_of_lt hj1N] at ht
      exact ht.2
    have hWa : W[a]'(by omega) = exploreNext D β σ ((bdryNext D)^[j] e₀) := by
      have hidx : a - 1 + 1 = a := by omega
      have hstep : W[a - 1 + 1]'(by omega) = exploreNext D β σ W[a - 1] := hst.2.2
      simp only [hidx] at hstep
      exact hstep.trans (congrArg (exploreNext D β σ) hjeq.symm)
    rw [hWa, hexRight_exploreNext_of_bdry (bdryNext_iterate_mem he₀ j) (hWa ▸ ha.2 a le_rfl ha.1),
      ← Function.iterate_succ_apply' (bdryNext D), Nat.succ_eq_add_one]
    rcases (show j + 1 < k₃ ∨ j + 1 = k₃ by omega) with hlt3 | heq3
    · exact mem_edgeFaces.mpr ⟨_, mem_bdryArc_iff.mpr ⟨j + 1, hj1_ge, hlt3, rfl⟩, rfl⟩
    · rw [heq3, ← hc.corner3]
      exact mem_edgeFaces.mpr ⟨_, mem_bdryArc_iff.mpr ⟨k₃ - 1, by have := hc.k2_lt_k3; omega,
        by have := hc.k2_lt_k3; omega, rfl⟩, rfl⟩

private lemma hexNorm_le_one_of_triangularAdj {p q : ℤ × ℤ}
    (hadj : SimpleGraph.triangularLatticeGraph.Adj p q) :
    hexNorm (q - p) ≤ 1 := by
  have h := hexNorm_sub_le_succ_of_adj p hadj
  rw [sub_self, show (0 : ℤ × ℤ) = (0, 0) from rfl, hexNorm_zero] at h
  omega

private lemma hexNorm_hexLeft_sub_hexRight (e : HexDirEdge) :
    hexNorm (hexLeft e - hexRight e) ≤ 1 := by
  have h1 := hexNorm_le_one_of_triangularAdj (hexLeft_adj_hexRight e)
  rw [← hexNorm_neg] at h1
  convert h1 using 2
  ring

private lemma hexNorm_le_of_walk_to_y {c q_end : ℤ × ℤ} {M : ℕ}
    (hM : M ≤ (q_end.2 - c.2).natAbs) :
    M ≤ hexNorm (q_end - c) := by
  have hle := (hexNorm_le_iff (p := q_end - c) (n := hexNorm (q_end - c))).mp le_rfl
  simp only [Prod.snd_sub] at hle
  omega

private lemma walk_support_zero {V : Type*} {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    w.support[0]'(List.length_pos_iff.mpr (SimpleGraph.Walk.support_ne_nil w)) = u := by
  cases w <;> rfl

private lemma walk_support_adj {V : Type*} {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    ∀ (i : ℕ) (hi : i + 1 < w.support.length),
      G.Adj (w.support[i]'(by omega)) (w.support[i + 1]'hi) := by
  induction w with
  | nil => intro i hi; simp at hi
  | @cons a b c hadj w' ih =>
    intro i hi
    cases i with
    | zero =>
      simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [walk_support_zero w']
      exact hadj
    | succ k =>
      simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_succ]
      exact ih k (Nat.lt_of_succ_lt_succ hi)

private lemma exists_subwalk_of_support {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) :
    ∀ {i j : ℕ} (hij : i ≤ j) (hj : j < w.support.length),
      ∃ w' : G.Walk (w.support[i]'(by omega)) (w.support[j]'hj),
        ∀ p ∈ w'.support,
          ∃ k, i ≤ k ∧ k ≤ j ∧ ∃ hk : k < w.support.length, w.support[k]'hk = p := by
  intro i j hij hj
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero =>
    refine ⟨.nil, fun p hp ↦ ?_⟩
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hp
    exact ⟨i, le_rfl, le_rfl, hj, hp.symm⟩
  | succ k ih =>
    obtain ⟨w', hw'⟩ := ih (by omega) (by omega)
    have hadj := walk_support_adj w (i + k) hj
    refine ⟨w'.append (.cons hadj .nil), fun p hp ↦ ?_⟩
    rw [SimpleGraph.Walk.support_append] at hp
    rcases List.mem_append.mp hp with h1 | h2
    · obtain ⟨m, hm1, hm2, hml, hmp⟩ := hw' p h1
      exact ⟨m, hm1, by omega, hml, hmp⟩
    · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
        List.mem_singleton] at h2
      exact ⟨i + (k + 1), by omega, le_rfl, hj, h2.symm⟩

private lemma hexNorm_sub_le_succ_of_adj (c : ℤ × ℤ) {p q : ℤ × ℤ}
    (hadj : SimpleGraph.triangularLatticeGraph.Adj p q) :
    hexNorm (q - c) ≤ hexNorm (p - c) + 1 := by
  have h1 : q - c = (p - c) + (q - p) := by ring
  rw [h1]
  have h2 := hexNorm_add_le (p - c) (q - p)
  have h3 := hexNorm_le_one_of_triangularAdj hadj
  omega

private lemma trim_walk_to_walkEvent_ball_sphere {D : Finset (ℤ × ℤ)} {c u v : ℤ × ℤ} {r M : ℕ}
    (hrM : r ≤ M) (hu : u ∈ hexBall c r) (hv : M ≤ hexNorm (v - c))
    (w : SimpleGraph.triangularLatticeGraph.Walk u v) {σ : (ℤ × ℤ) → Bool} {b : Bool}
    (hw : ∀ p ∈ w.support, p ∈ D ∧ σ p = b) :
    σ ∈ walkEvent (hexBall c M ∩ D) (hexBall c r) (hexSphere c M) b := by
  classical
  have hlen : 0 < w.support.length := List.length_pos_iff.mpr (SimpleGraph.Walk.support_ne_nil w)
  have hL0 : w.support[0]'hlen = u := walk_support_zero w
  have hLlast : w.support[w.support.length - 1]'(by omega) = v := by
    rw [← List.getLast_eq_getElem (SimpleGraph.Walk.support_ne_nil w)]
    exact SimpleGraph.Walk.getLast_support w
  have hexJ : ∃ k : ℕ, ∃ hk : k < w.support.length, M ≤ hexNorm (w.support[k]'hk - c) :=
    ⟨w.support.length - 1, by omega, hLlast.symm ▸ hv⟩
  let j := Nat.find hexJ
  have hj_lt : j < w.support.length := (Nat.find_spec hexJ).1
  have hj_ge : M ≤ hexNorm (w.support[j]'hj_lt - c) := (Nat.find_spec hexJ).2
  have hj_min : ∀ i < j, ∀ hi : i < w.support.length, hexNorm (w.support[i]'hi - c) < M :=
    fun i hi hil ↦ by
      by_contra hge; exact Nat.find_min hexJ hi ⟨hil, not_lt.mp hge⟩
  have hu_norm := mem_hexBall_iff.mp hu
  rcases Nat.eq_zero_or_pos j with hj0 | hj_pos
  · have h0_ge : M ≤ hexNorm (u - c) := by
      have h := hj_ge; simp only [hj0, hL0] at h; exact h
    have hr_eq : r = M := le_antisymm hrM (h0_ge.trans hu_norm)
    refine ⟨u, hu, u, mem_hexSphere_iff.mpr (le_antisymm (hr_eq ▸ hu_norm) h0_ge), .nil,
      fun p hp ↦ ?_⟩
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hp
    have hpD := (hw p (hp ▸ SimpleGraph.Walk.start_mem_support w)).1
    exact ⟨Finset.mem_inter.mpr ⟨hp ▸ hr_eq ▸ hu, hpD⟩,
      (hw p (hp ▸ SimpleGraph.Walk.start_mem_support w)).2⟩
  · have hj_eq : hexNorm (w.support[j]'hj_lt - c) = M := by
      have hprev := hj_min (j - 1) (by omega) (by omega)
      have hadj : SimpleGraph.triangularLatticeGraph.Adj
          (w.support[j - 1]'(by omega)) (w.support[j]'hj_lt) := by
        simpa only [Nat.sub_add_cancel hj_pos] using walk_support_adj w (j - 1) (by omega)
      have hstep := hexNorm_sub_le_succ_of_adj c hadj
      omega
    obtain ⟨w', hw'⟩ := exists_subwalk_of_support w (Nat.zero_le j) hj_lt
    refine ⟨w.support[0]'hlen, hL0.symm ▸ hu,
      w.support[j]'hj_lt, mem_hexSphere_iff.mpr hj_eq, w', fun p hp ↦ ?_⟩
    obtain ⟨i, _, hij, hil, rfl⟩ := hw' p hp
    have hp_orig := hw _ (List.getElem_mem hil)
    refine ⟨Finset.mem_inter.mpr ⟨mem_hexBall_iff.mpr ?_, hp_orig.1⟩, hp_orig.2⟩
    rcases lt_or_eq_of_le hij with hlt' | rfl
    · exact (hj_min i hlt' hil).le
    · exact hj_eq.le

private lemma arm_of_mem_exploredFaces_cutWalk_above {n : ℕ}
    {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges (hexRhombus n)) {k₂ k₃ k₄ : ℕ}
    (hc : IsFourArcCorners (hexRhombus n) e₀ k₂ k₃ k₄) {y₀ : ℤ}
    (hA1_le : ∀ q ∈ edgeFaces (bdryArc (hexRhombus n) e₀ 0 k₂), q.2 ≤ y₀)
    (σ : (ℤ × ℤ) → Bool) {p_w : ℤ × ℤ}
    (hp_exp : p_w ∈ exploredFaces (hexRhombus n)
      (exploreWalk (hexRhombus n) (bdryBeta (hexRhombus n) e₀ k₂) σ
        (fun e ↦ decide (e ∈ bdryArc (hexRhombus n) e₀ k₃ (bdryOrbitLen (hexRhombus n) e₀)))
        (startEdge (hexRhombus n) e₀ k₂ σ)))
    (habove : y₀ + 4 ≤ p_w.2) :
    let M := (p_w.2 - y₀).natAbs
    σ ∈ walkEvent (hexBall p_w (M - 2) ∩ hexRhombus n)
      (hexBall p_w 2) (hexSphere p_w (M - 2)) true := by
  dsimp only
  set D := hexRhombus n
  set N := bdryOrbitLen D e₀
  set β := bdryBeta D e₀ k₂
  set e_s := startEdge D e₀ k₂ σ
  set stop : HexDirEdge → Bool := fun e ↦ decide (e ∈ bdryArc D e₀ k₃ N)
  have hD : IsHexJordanDomain D := isHexJordanDomain_hexRhombus n
  have hMN : k₂ < N := by
    have := hc.k2_lt_k3; have := hc.k3_lt_k4; have := hc.k4_lt_N; omega
  have hsingle := (bdryEdges_single_cycle hD he₀).1
  have hcolors := exploreWalkAux_left_true_right_false (D := D) (β := β) (σ := σ) (stop := stop)
    (n := (inDomEdges D).card) (invTgt_startEdge he₀ hc.k2_pos hMN σ)
  set M := (p_w.2 - y₀).natAbs
  have hM_eq : (M : ℤ) = p_w.2 - y₀ := by dsimp only [M]; omega
  generalize hW_def : exploreWalk D β σ stop e_s = W at hp_exp
  have hW_aux : W = exploreWalkAux D β σ stop (inDomEdges D).card e_s := hW_def.symm
  have hfrom_left : ∀ {i : ℕ} (hi : i < W.length),
      hexLeft (W[i]'hi) ∈ D → hexNorm (hexLeft (W[i]'hi) - p_w) ≤ 1 →
      σ ∈ walkEvent (hexBall p_w (M - 2) ∩ D) (hexBall p_w 2) (hexSphere p_w (M - 2)) true := by
    intro i hi hLi hdist
    have hi_aux : i < (exploreWalkAux D β σ stop (inDomEdges D).card e_s).length := by
      rwa [← hW_aux]
    have hLi' : hexLeft ((exploreWalk D β σ stop e_s)[i]'hi_aux) ∈ D := by
      simpa only [hW_def] using hLi
    obtain ⟨u, hu, w, hw⟩ := exists_true_walk_in_leftFaces hD he₀ hc.k2_pos hMN hc.corner0
      (b := i) hi_aux hLi'
    have hu_eq : hexLeft ((exploreWalk D (bdryBeta D e₀ k₂) σ
        (fun e ↦ decide (e ∈ bdryArc D e₀ k₃ (bdryOrbitLen D e₀)))
        (startEdge D e₀ k₂ σ))[i]'hi_aux) = hexLeft (W[i]'hi) := by
      have h1 : (exploreWalk D β σ stop e_s)[i]'hi_aux = W[i]'hi := by subst W; rfl
      exact congrArg hexLeft h1
    have huy := hA1_le u hu
    refine trim_walk_to_walkEvent_ball_sphere (by omega)
      (hu_eq ▸ mem_hexBall_iff.mpr (by omega))
      (hexNorm_le_of_walk_to_y (by omega)) w.reverse (fun q hq ↦ ?_)
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hq
    exact ⟨(mem_leftFaces_iff.mp (hw q hq)).2, hcolors.1 q (hw q hq)⟩
  rcases Finset.mem_union.mp hp_exp with hL | hR
  · obtain ⟨⟨e, heW, rfl⟩, hpD⟩ := mem_leftFaces_iff.mp hL
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem heW
    refine hfrom_left hi hpD ?_
    rw [sub_self]; change hexNorm (0, 0) ≤ 1; rw [hexNorm_zero]; omega
  · obtain ⟨⟨e, heW, rfl⟩, hpD⟩ := mem_rightFaces_iff.mp hR
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem heW
    by_cases hLi : hexLeft (W[i]'hi) ∈ D
    · exact hfrom_left hi hLi (hexNorm_hexLeft_sub_hexRight (W[i]'hi))
    · exfalso
      have hrev_mem : hexRev (W[i]'hi) ∈ bdryEdges D := by
        rw [mem_bdryEdges_iff, hexLeft_hexRev, hexRight_hexRev]; exact ⟨hpD, hLi⟩
      obtain ⟨j, hjN, hjeq⟩ := hsingle _ hrev_mem
      have hp_bdry : hexRight (W[i]'hi) = hexLeft ((bdryNext D)^[j] e₀) := by
        have h1 := congrArg hexLeft hjeq
        rw [hexLeft_hexRev] at h1
        exact h1.symm
      have hj_in_A1 : j < k₂ ∨ j = N - 1 := by
        rcases Nat.eq_zero_or_pos i with hi0 | hipos
        · have hW0 : W[i]'hi = e_s := by
            subst hi0; simp only [hW_aux]; exact exploreWalkAux_getElem_zero _ _
          have hinv : invTgt D β σ (W[i]'hi) = true :=
            hW0.symm ▸ invTgt_startEdge he₀ hc.k2_pos hMN σ
          have hWi_eq : W[i]'hi = hexRev ((bdryNext D)^[j] e₀) := by rw [hjeq, hexRev_hexRev]
          rw [hWi_eq, invTgt_rev_bdryEdge_iff he₀ hMN hjN] at hinv
          exact Or.inl hinv.1
        · have hi_aux : i - 1 + 1 < (exploreWalkAux D β σ stop (inDomEdges D).card e_s).length := by
            rw [← hW_aux]; omega
          have hst := exploreWalkAux_getElem_succ (D := D) (β := β) (σ := σ) (stop := stop)
            (n := (inDomEdges D).card) (e := e_s) (i := i - 1) hi_aux
          have hWi : W[i]'hi = exploreNext D β σ (W[i - 1]'(by omega)) := by
            have hidx : i - 1 + 1 = i := by omega
            have hstep : W[i - 1 + 1]'(by omega) = exploreNext D β σ (W[i - 1]'(by omega)) := by
              simp only [hW_aux]; exact hst.2.2
            simpa [hidx] using hstep
          have hinv_prev : invTgt D β σ (W[i - 1]'(by omega)) = true := by
            simp only [hW_aux]; exact hst.2.1
          have hinv : invSrc D β σ (W[i]'hi) = true := hWi ▸ exploreNext_invSrc hinv_prev
          have hWi_eq : W[i]'hi = hexRev ((bdryNext D)^[j] e₀) := by rw [hjeq, hexRev_hexRev]
          rw [hWi_eq, invSrc_rev_bdryEdge_iff he₀ hMN hjN] at hinv
          by_cases hltN : j + 1 < N
          · rw [Nat.mod_eq_of_lt hltN] at hinv; exact Or.inl (by omega)
          · exact Or.inr (by omega)
      have hp_A1 : hexRight (W[i]'hi) ∈ edgeFaces (bdryArc D e₀ 0 k₂) := by
        rcases hj_in_A1 with hjk | rfl
        · exact mem_edgeFaces.mpr ⟨_, mem_bdryArc_iff.mpr ⟨j, Nat.zero_le _, hjk, rfl⟩,
            hp_bdry.symm⟩
        · rw [hp_bdry, hc.corner0]
          exact mem_edgeFaces.mpr ⟨e₀, mem_bdryArc_iff.mpr ⟨0, le_rfl, hc.k2_pos, rfl⟩, rfl⟩
      have hqy := hA1_le _ hp_A1
      linarith

private lemma arm_of_mem_exploredFaces_cutWalk_below {n : ℕ}
    {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges (hexRhombus n)) {k₂ k₃ k₄ : ℕ}
    (hc : IsFourArcCorners (hexRhombus n) e₀ k₂ k₃ k₄) {y₀ : ℤ}
    (hB1_ge : ∀ q ∈ edgeFaces (bdryArc (hexRhombus n) e₀ k₂ k₃), y₀ ≤ q.2)
    (σ : (ℤ × ℤ) → Bool) {p_w : ℤ × ℤ}
    (hp_exp : p_w ∈ exploredFaces (hexRhombus n)
      (exploreWalk (hexRhombus n) (bdryBeta (hexRhombus n) e₀ k₂) σ
        (fun e ↦ decide (e ∈ bdryArc (hexRhombus n) e₀ k₃ (bdryOrbitLen (hexRhombus n) e₀)))
        (startEdge (hexRhombus n) e₀ k₂ σ)))
    (hbelow : p_w.2 + 4 ≤ y₀) :
    let M := (p_w.2 - y₀).natAbs
    σ ∈ walkEvent (hexBall p_w (M - 2) ∩ hexRhombus n)
      (hexBall p_w 2) (hexSphere p_w (M - 2)) false := by
  dsimp only
  set D := hexRhombus n
  set N := bdryOrbitLen D e₀
  set β := bdryBeta D e₀ k₂
  set e_s := startEdge D e₀ k₂ σ
  set stop : HexDirEdge → Bool := fun e ↦ decide (e ∈ bdryArc D e₀ k₃ N)
  have hD : IsHexJordanDomain D := isHexJordanDomain_hexRhombus n
  have hMN : k₂ < N := by
    have := hc.k2_lt_k3; have := hc.k3_lt_k4; have := hc.k4_lt_N; omega
  have hsingle := (bdryEdges_single_cycle hD he₀).1
  have hcolors := exploreWalkAux_left_true_right_false (D := D) (β := β) (σ := σ) (stop := stop)
    (n := (inDomEdges D).card) (invTgt_startEdge he₀ hc.k2_pos hMN σ)
  set M := (p_w.2 - y₀).natAbs
  have hM_eq : (M : ℤ) = y₀ - p_w.2 := by dsimp only [M]; omega
  generalize hW_def : exploreWalk D β σ stop e_s = W at hp_exp
  have hW_aux : W = exploreWalkAux D β σ stop (inDomEdges D).card e_s := hW_def.symm
  have hfrom_right : ∀ {i : ℕ} (hi : i < W.length),
      hexRight (W[i]'hi) ∈ D → hexNorm (hexRight (W[i]'hi) - p_w) ≤ 2 →
      σ ∈ walkEvent (hexBall p_w (M - 2) ∩ D) (hexBall p_w 2) (hexSphere p_w (M - 2)) false := by
    intro i hi hRi hdist
    have hi_aux : i < (exploreWalkAux D β σ stop (inDomEdges D).card e_s).length := by
      rwa [← hW_aux]
    have hRi' : hexRight ((exploreWalk D β σ stop e_s)[i]'hi_aux) ∈ D := by
      simpa only [hW_def] using hRi
    obtain ⟨u, hu, w, hw⟩ := exists_false_walk_to_B1_in_rightFaces hD he₀ hc
      (b := i) hi_aux hRi'
    have hv_eq : hexRight ((exploreWalk D (bdryBeta D e₀ k₂) σ
        (fun e ↦ decide (e ∈ bdryArc D e₀ k₃ (bdryOrbitLen D e₀)))
        (startEdge D e₀ k₂ σ))[i]'hi_aux) = hexRight (W[i]'hi) := by
      have h1 : (exploreWalk D β σ stop e_s)[i]'hi_aux = W[i]'hi := by subst W; rfl
      exact congrArg hexRight h1
    have huy := hB1_ge u hu
    refine trim_walk_to_walkEvent_ball_sphere (by omega)
      (hv_eq ▸ mem_hexBall_iff.mpr hdist)
      (hexNorm_le_of_walk_to_y (by omega)) w.reverse (fun q hq ↦ ?_)
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hq
    exact ⟨(mem_rightFaces_iff.mp (hw q hq)).2, hcolors.2 q (hw q hq)⟩
  rcases Finset.mem_union.mp hp_exp with hL | hR
  · obtain ⟨⟨e, heW, rfl⟩, hpD⟩ := mem_leftFaces_iff.mp hL
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem heW
    by_cases hRi : hexRight (W[i]'hi) ∈ D
    · refine hfrom_right hi hRi ?_
      have h1 := hexNorm_hexLeft_sub_hexRight (W[i]'hi)
      have h2 : hexNorm (hexRight (W[i]'hi) - hexLeft (W[i]'hi)) =
          hexNorm (hexLeft (W[i]'hi) - hexRight (W[i]'hi)) := by
        rw [← hexNorm_neg]; congr 1; ring
      omega
    · obtain ⟨j, hjN, hjeq⟩ := hsingle _ (mem_bdryEdges_iff.mpr ⟨hpD, hRi⟩)
      by_cases hj3 : j < k₃
      · exfalso
        have hp_B1 : hexLeft (W[i]'hi) ∈ edgeFaces (bdryArc D e₀ k₂ k₃) := by
          rcases Nat.eq_zero_or_pos i with hi0 | hipos
          · have hW0 : W[i]'hi = e_s := by
              subst hi0; simp only [hW_aux]; exact exploreWalkAux_getElem_zero _ _
            have hinv : invTgt D β σ (W[i]'hi) = true :=
              hW0.symm ▸ invTgt_startEdge he₀ hc.k2_pos hMN σ
            have hj1N : j + 1 < N := by
              have := hc.k3_lt_k4; have := hc.k4_lt_N; omega
            rw [← hjeq, invTgt_bdryEdge_iff he₀ hMN hjN, Nat.mod_eq_of_lt hj1N] at hinv
            rcases (show k₂ ≤ j ∨ j + 1 = k₂ by omega) with hge | heq2
            · exact mem_edgeFaces.mpr ⟨_, mem_bdryArc_iff.mpr ⟨j, hge, hj3, rfl⟩,
                congrArg hexLeft hjeq⟩
            · rw [← hjeq, show j = k₂ - 1 by omega, hc.corner2]
              exact mem_edgeFaces.mpr ⟨_, mem_bdryArc_iff.mpr ⟨k₂, le_rfl, hc.k2_lt_k3, rfl⟩, rfl⟩
          · have hi_aux :
                i - 1 + 1 < (exploreWalkAux D β σ stop (inDomEdges D).card e_s).length := by
              rw [← hW_aux]; omega
            have hst := exploreWalkAux_getElem_succ (D := D) (β := β) (σ := σ) (stop := stop)
              (n := (inDomEdges D).card) (e := e_s) (i := i - 1) hi_aux
            have hWi : W[i]'hi = exploreNext D β σ (W[i - 1]'(by omega)) := by
              have hidx : i - 1 + 1 = i := by omega
              have hstep : W[i - 1 + 1]'(by omega) = exploreNext D β σ (W[i - 1]'(by omega)) := by
                simp only [hW_aux]; exact hst.2.2
              simpa [hidx] using hstep
            have hinv_prev : invTgt D β σ (W[i - 1]'(by omega)) = true := by
              simp only [hW_aux]; exact hst.2.1
            have hinv : invSrc D β σ (W[i]'hi) = true := hWi ▸ exploreNext_invSrc hinv_prev
            rw [← hjeq, invSrc_bdryEdge_iff he₀ hMN hjN] at hinv
            exact mem_edgeFaces.mpr ⟨_, mem_bdryArc_iff.mpr ⟨j, hinv.2, hj3, rfl⟩,
              congrArg hexLeft hjeq⟩
        have hqy := hB1_ge _ hp_B1
        linarith
      · have hipos : 0 < i := by
          by_contra h0; have hi0 : i = 0 := by omega
          have hW0 : W[i]'hi = e_s := by
            subst hi0; simp only [hW_aux]; exact exploreWalkAux_getElem_zero _ _
          have hR0 := hRi
          rw [hW0] at hR0
          have hse_eq : e_s = if σ (hexLeft ((bdryNext D)^[k₂ - 1] e₀)) = true then
              (bdryNext D)^[k₂ - 1] e₀ else hexRev ((bdryNext D)^[k₂ - 1] e₀) := rfl
          rw [hse_eq] at hR0
          split_ifs at hR0 with hσ
          · have hW0' := hW0; rw [hse_eq] at hW0'
            simp only [hσ, ↓reduceIte] at hW0'
            rw [← hjeq] at hW0'
            have hk2N : k₂ - 1 < bdryOrbitLen D e₀ := by
              have := hc.k2_pos; have := hc.k2_lt_k3
              have := hc.k3_lt_k4; have := hc.k4_lt_N; omega
            have hk_eq := bdryOrbit_injOn he₀ hk2N hjN hW0'.symm
            have := hc.k2_lt_k3; omega
          · apply hR0; rw [hexRight_hexRev]
            exact (mem_bdryEdges_iff.mp (bdryNext_iterate_mem he₀ (k₂ - 1))).1
        have hi_aux : i - 1 + 1 < (exploreWalkAux D β σ stop (inDomEdges D).card e_s).length := by
          rw [← hW_aux]; omega
        have hst := exploreWalkAux_getElem_succ (D := D) (β := β) (σ := σ) (stop := stop)
          (n := (inDomEdges D).card) (e := e_s) (i := i - 1) hi_aux
        have hWi : W[i]'hi = exploreNext D β σ (W[i - 1]'(by omega)) := by
          have hidx : i - 1 + 1 = i := by omega
          have hstep : W[i - 1 + 1]'(by omega) = exploreNext D β σ (W[i - 1]'(by omega)) := by
            simp only [hW_aux]; exact hst.2.2
          simpa [hidx] using hstep
        by_cases hRp : hexRight (W[i - 1]'(by omega)) ∈ D
        · refine hfrom_right (by omega) hRp ?_
          have hadjL := (exploreNext_faces_adj (D := D) (β := β) (σ := σ)
            (W[i - 1]'(by omega))).1
          rw [← hWi] at hadjL
          have h1 : hexNorm (hexLeft (W[i - 1]'(by omega)) - hexLeft (W[i]'hi)) ≤ 1 := by
            rcases hadjL with heq | hadj
            · rw [heq, sub_self]; change hexNorm (0, 0) ≤ 1; rw [hexNorm_zero]; omega
            · exact hexNorm_le_one_of_triangularAdj hadj.symm
          have h2 :
              hexNorm (hexRight (W[i - 1]'(by omega)) - hexLeft (W[i - 1]'(by omega))) ≤ 1 := by
            rw [← hexNorm_neg,
              show -(hexRight (W[i - 1]'(by omega)) - hexLeft (W[i - 1]'(by omega))) =
              hexLeft (W[i - 1]'(by omega)) - hexRight (W[i - 1]'(by omega)) by ring]
            exact hexNorm_hexLeft_sub_hexRight _
          have hsum : hexRight (W[i - 1]'(by omega)) - hexLeft (W[i]'hi) =
              (hexRight (W[i - 1]'(by omega)) - hexLeft (W[i - 1]'(by omega))) +
              (hexLeft (W[i - 1]'(by omega)) - hexLeft (W[i]'hi)) := by ring
          rw [hsum]; exact (hexNorm_add_le _ _).trans (by omega)
        · exfalso
          have hmem_prev : W[i - 1]'(by omega) ∈
              exploreWalkAux D β σ stop (inDomEdges D).card e_s := by
            rw [← hW_aux]; exact List.getElem_mem (by omega)
          have hin := exploreWalkAux_subset_inDomEdges
            (startEdge_mem_inDomEdges he₀ k₂ σ) _ hmem_prev
          have hLp : hexLeft (W[i - 1]'(by omega)) ∈ D := by
            rcases mem_inDomEdges_iff.mp hin with hL' | hR'
            · exact hL'
            · exact absurd hR' hRp
          obtain ⟨j', hj'N, hj'eq⟩ := hsingle _ (mem_bdryEdges_iff.mpr ⟨hLp, hRp⟩)
          have hj'3 : j' < k₃ := by
            by_contra hge3
            have hmem_arc : W[i - 1]'(by omega) ∈ bdryArc D e₀ k₃ N :=
              hj'eq ▸ mem_bdryArc_iff.mpr ⟨j', not_lt.mp hge3, hj'N, rfl⟩
            have hmem_arc' :
                (exploreWalkAux D β σ stop (inDomEdges D).card e_s)[i - 1]'(by omega) ∈
                  bdryArc D e₀ k₃ N := by
              simpa only [← hW_aux] using hmem_arc
            exact (of_decide_eq_false hst.1) hmem_arc'
          have hexp_bdry : exploreNext D β σ ((bdryNext D)^[j'] e₀) =
              bdryNext D ((bdryNext D)^[j'] e₀) := by
            have hj'1N : j' + 1 < N := by
              have := hc.k3_lt_k4; have := hc.k4_lt_N; omega
            have hinv_prev : invTgt D β σ (W[i - 1]'(by omega)) = true := by
              simpa only [← hW_aux] using hst.2.1
            have hinv_j' : invTgt D β σ ((bdryNext D)^[j'] e₀) = true := hj'eq.symm ▸ hinv_prev
            rw [invTgt_bdryEdge_iff he₀ hMN hj'N, Nat.mod_eq_of_lt hj'1N] at hinv_j'
            have hR_not : hexRight (exploreNext D β σ ((bdryNext D)^[j'] e₀)) ∉ D := by
              have hWi' := hWi; rw [← hj'eq] at hWi'; rwa [← hWi']
            have hface_eq :
                hexRight (hexTarget ((bdryNext D)^[j'] e₀),
                    hexRevIdx ((bdryNext D)^[j'] e₀).1 ((bdryNext D)^[j'] e₀).2 + 2) =
                  hexFace (hexTarget ((bdryNext D)^[j'] e₀))
                    (hexRevIdx ((bdryNext D)^[j'] e₀).1 ((bdryNext D)^[j'] e₀).2 + 1) := by
              generalize hexRevIdx ((bdryNext D)^[j'] e₀).1 ((bdryNext D)^[j'] e₀).2 = d
              fin_cases d <;> simp [hexRight_def]
            let e_cur := (bdryNext D)^[j'] e₀
            let d_rev := hexRevIdx e_cur.1 e_cur.2
            have hexp_eq : exploreNext D β σ e_cur =
                if effColor D β σ (hexTarget e_cur)
                    (hexFace (hexTarget e_cur) (d_rev + 1)) = true then
                  (hexTarget e_cur, d_rev + 1)
                else (hexTarget e_cur, d_rev + 2) := rfl
            have hbdry_eq : bdryNext D e_cur =
                if hexFace (hexTarget e_cur) (d_rev + 1) ∈ D then
                  (hexTarget e_cur, d_rev + 1)
                else (hexTarget e_cur, d_rev + 2) := rfl
            change exploreNext D β σ e_cur = bdryNext D e_cur
            change hexRight (exploreNext D β σ e_cur) ∉ D at hR_not
            rw [hexp_eq] at hR_not ⊢
            rw [hbdry_eq]
            split_ifs at hR_not ⊢
            · rfl
            · exfalso
              rename_i h1 h2
              dsimp only [β] at h1
              rw [effColor_of_notMem h2, bdryNext_target_eq_source_succ,
                bdryBeta_bdryNext_source he₀ hMN hj'1N, decide_eq_true_eq] at h1
              omega
            · exfalso
              rename_i _ h2
              rw [← hface_eq] at h2
              exact hR_not h2
            · rfl
          have hWi_bdry : (bdryNext D)^[j] e₀ = (bdryNext D)^[j' + 1] e₀ := by
            calc (bdryNext D)^[j] e₀ = W[i]'hi := hjeq
              _ = exploreNext D β σ (W[i - 1]'(by omega)) := hWi
              _ = exploreNext D β σ ((bdryNext D)^[j'] e₀) := congrArg _ hj'eq.symm
              _ = bdryNext D ((bdryNext D)^[j'] e₀) := hexp_bdry
              _ = (bdryNext D)^[j' + 1] e₀ := (Function.iterate_succ_apply' (bdryNext D) j' e₀).symm
          have hj_eq_succ : j = j' + 1 :=
            bdryOrbit_injOn he₀ hjN (by omega : j' + 1 < N) hWi_bdry
          have hjk3 : j = k₃ := by omega
          have hp_B1 : hexLeft (W[i]'hi) ∈ edgeFaces (bdryArc D e₀ k₂ k₃) := by
            rw [← hjeq, hjk3, ← hc.corner3]
            exact mem_edgeFaces.mpr ⟨_, mem_bdryArc_iff.mpr ⟨k₃ - 1, by have := hc.k2_lt_k3; omega,
              by have := hc.k2_lt_k3; omega, rfl⟩, rfl⟩
          have hqy := hB1_ge _ hp_B1
          linarith
  · obtain ⟨⟨e, heW, rfl⟩, _⟩ := mem_rightFaces_iff.mp hR
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem heW
    refine hfrom_right hi ?_ ?_
    · exact (mem_rightFaces_iff.mp hR).2
    · rw [sub_self]; change hexNorm (0, 0) ≤ 2; rw [hexNorm_zero]; omega

private lemma arm_of_mem_exploredFaces_cutWalk {n : ℕ}
    {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges (hexRhombus n)) {k₂ k₃ k₄ : ℕ}
    (hc : IsFourArcCorners (hexRhombus n) e₀ k₂ k₃ k₄) {y₀ : ℤ}
    (hA1_le : ∀ q ∈ edgeFaces (bdryArc (hexRhombus n) e₀ 0 k₂), q.2 ≤ y₀)
    (hB1_ge : ∀ q ∈ edgeFaces (bdryArc (hexRhombus n) e₀ k₂ k₃), y₀ ≤ q.2)
    (σ : (ℤ × ℤ) → Bool) {p_w : ℤ × ℤ}
    (hp_exp : p_w ∈ exploredFaces (hexRhombus n)
      (exploreWalk (hexRhombus n) (bdryBeta (hexRhombus n) e₀ k₂) σ
        (fun e ↦ decide (e ∈ bdryArc (hexRhombus n) e₀ k₃ (bdryOrbitLen (hexRhombus n) e₀)))
        (startEdge (hexRhombus n) e₀ k₂ σ)))
    (hM : 4 ≤ (p_w.2 - y₀).natAbs) :
    σ ∈ walkEvent (hexBall p_w ((p_w.2 - y₀).natAbs - 2) ∩ hexRhombus n)
        (hexBall p_w 2) (hexSphere p_w ((p_w.2 - y₀).natAbs - 2)) true ∨
      σ ∈ walkEvent (hexBall p_w ((p_w.2 - y₀).natAbs - 2) ∩ hexRhombus n)
        (hexBall p_w 2) (hexSphere p_w ((p_w.2 - y₀).natAbs - 2)) false := by
  rcases (by omega : y₀ + 4 ≤ p_w.2 ∨ p_w.2 + 4 ≤ y₀) with habove | hbelow
  · exact Or.inl (arm_of_mem_exploredFaces_cutWalk_above he₀ hc hA1_le σ hp_exp habove)
  · exact Or.inr (arm_of_mem_exploredFaces_cutWalk_below he₀ hc hB1_ge σ hp_exp hbelow)

private lemma arm_in_rhombus_of_isRevealed {R : ℕ} (hR : 2 ≤ R) (y₀ : Fin R)
    (ω : boxSet R → Bool) {w : boxSet R}
    (hw : IsRevealed (horizCrossingEvent R) (schrammSteifTree hR y₀) ω w)
    (hM : 4 ≤ ((boxGraphIsoRhombus (by omega : 1 ≤ R) w).1.2 - (y₀.1 : ℤ)).natAbs) :
    let hR1 : 1 ≤ R := by omega
    let p_w := (boxGraphIsoRhombus hR1 w).1
    let M := (p_w.2 - (y₀.1 : ℤ)).natAbs
    extendBoxConfig hR1 ω ∈
        walkEvent (hexBall p_w (M - 2) ∩ hexRhombus (R - 1))
          (hexBall p_w 2) (hexSphere p_w (M - 2)) true ∨
      extendBoxConfig hR1 ω ∈
        walkEvent (hexBall p_w (M - 2) ∩ hexRhombus (R - 1))
          (hexBall p_w 2) (hexSphere p_w (M - 2)) false := by
  dsimp only
  have hR1 : 1 ≤ R := by omega
  have hy₀ : y₀.1 ≤ R - 1 := by omega
  set n := R - 1
  set σ := extendBoxConfig hR1 ω
  set p_w := (boxGraphIsoRhombus hR1 w).1
  set M := (p_w.2 - (y₀.1 : ℤ)).natAbs
  have hmem := (mem_schrammSteifFaces_iff hR y₀ ω w).mp
    (exploredFaces_of_isRevealed_schrammSteifTree hR y₀ ω hw)
  rcases Finset.mem_union.mp hmem with hup | hlow
  · exact arm_of_mem_exploredFaces_cutWalk (rhombusBaseEdge_mem n (2 * n + 1))
      (isFourArcCorners_upperCut hR y₀)
      (fun q hq ↦ by rw [edgeFaces_upperCut_A1 hy₀, Finset.mem_filter] at hq; exact hq.2)
      (fun q hq ↦ by
        rw [edgeFaces_upperCut_B1 hy₀, Finset.mem_union, Finset.mem_filter,
          mem_rhombusTop_iff] at hq
        rcases hq with ⟨_, hqy⟩ | ⟨hqy, _, _⟩
        · exact hqy
        · omega)
      σ (by
        rw [upperCutWalk_def] at hup
        change p_w ∈ exploredFaces (hexRhombus n)
          (exploreWalk (hexRhombus n)
            (bdryBeta (hexRhombus n) (rhombusBaseEdge n (2 * n + 1)) (2 * y₀.1 + 2)) σ
            (fun e ↦ decide (e ∈ bdryArc (hexRhombus n) (rhombusBaseEdge n (2 * n + 1))
              (4 * n + 4) (8 * n + 6)))
            (startEdge (hexRhombus n) (rhombusBaseEdge n (2 * n + 1)) (2 * y₀.1 + 2) σ)) at hup
        rwa [bdryOrbitLen_rhombusBaseEdge]) hM
  · have hlow' := arm_of_mem_exploredFaces_cutWalk (rhombusBaseEdge_mem n 0)
      (isFourArcCorners_lowerCut hR y₀)
      (fun q hq ↦ by
        rw [edgeFaces_lowerCut_A1 hy₀, Finset.mem_union, mem_rhombusBottom_iff,
          Finset.mem_filter] at hq
        rcases hq with ⟨hqy, _, _⟩ | ⟨_, hqy⟩
        · omega
        · exact hqy)
      (fun q hq ↦ by rw [edgeFaces_lowerCut_B1 n y₀.1, Finset.mem_filter] at hq; exact hq.2)
      (fun p ↦ !σ p) (by
        rw [lowerCutWalk_def] at hlow
        change p_w ∈ exploredFaces (hexRhombus n)
          (exploreWalk (hexRhombus n)
            (bdryBeta (hexRhombus n) (rhombusBaseEdge n 0) (2 * n + 2 + 2 * y₀.1 + 1))
            (fun p ↦ !σ p)
            (fun e ↦ decide (e ∈ bdryArc (hexRhombus n) (rhombusBaseEdge n 0)
              (4 * n + 4) (8 * n + 6)))
            (startEdge (hexRhombus n) (rhombusBaseEdge n 0)
              (2 * n + 2 + 2 * y₀.1 + 1) (fun p ↦ !σ p))) at hlow
        rwa [bdryOrbitLen_rhombusBaseEdge]) hM
    have hflip_iff : ∀ (r' M' : ℕ) (b : Bool),
        (fun p ↦ !σ p) ∈ walkEvent (hexBall p_w M' ∩ hexRhombus n) (hexBall p_w r')
          (hexSphere p_w M') b ↔
        σ ∈ walkEvent (hexBall p_w M' ∩ hexRhombus n) (hexBall p_w r')
          (hexSphere p_w M') (!b) := by
      intro r' M' b
      simp only [mem_walkEvent_iff]
      change (∃ u, u ∈ hexBall p_w r' ∧ ∃ v, v ∈ hexSphere p_w M' ∧
          ∃ w : SimpleGraph.triangularLatticeGraph.Walk u v,
            ∀ p ∈ w.support, p ∈ hexBall p_w M' ∩ hexRhombus n ∧ (fun q ↦ !σ q) p = b) ↔
        (∃ u, u ∈ hexBall p_w r' ∧ ∃ v, v ∈ hexSphere p_w M' ∧
          ∃ w : SimpleGraph.triangularLatticeGraph.Walk u v,
            ∀ p ∈ w.support, p ∈ hexBall p_w M' ∩ hexRhombus n ∧ σ p = !b)
      simp only [Bool.not_eq_eq_eq_not]
    rw [hflip_iff 2 (M - 2) true, hflip_iff 2 (M - 2) false, Bool.not_true, Bool.not_false]
      at hlow'
    rcases hlow' with h1 | h2
    · exact Or.inr h1
    · exact Or.inl h2

/-- **Section 3.2 Monochromatic Arm Extraction**: if site $w \in V_R$ is revealed by the
Schramm–Steif decision tree $T_{R, y_0}$ under $\omega$ and has vertical distance
$M = |y(w) - y_0| \ge 4$ from $y_0$, then under $\sigma = \mathrm{extendBoxConfig}\, \omega$
either there is a `true` path or a `false` path from `hexBall p_w 2` to `hexSphere p_w (M - 2)`. -/
theorem arm_of_isRevealed_schrammSteifTree {R : ℕ} (hR : 2 ≤ R) (y₀ : Fin R)
    (ω : boxSet R → Bool) {w : boxSet R}
    (hw : IsRevealed (horizCrossingEvent R) (schrammSteifTree hR y₀) ω w)
    (hM : 4 ≤ ((boxGraphIsoRhombus (by omega : 1 ≤ R) w).1.2 - (y₀.1 : ℤ)).natAbs) :
    let hR1 : 1 ≤ R := by omega
    let p_w := (boxGraphIsoRhombus hR1 w).1
    let M := (p_w.2 - (y₀.1 : ℤ)).natAbs
    extendBoxConfig hR1 ω ∈ hexArmEvent p_w 2 (M - 2) true ∨
      extendBoxConfig hR1 ω ∈ hexArmEvent p_w 2 (M - 2) false := by
  dsimp only
  rcases arm_in_rhombus_of_isRevealed hR y₀ ω hw hM with h1 | h2
  · left; obtain ⟨u, hu, z, hz, γ, hγ⟩ := h1
    exact ⟨u, hu, z, hz, γ, fun p hp ↦ ⟨(Finset.mem_inter.mp (hγ p hp).1).1, (hγ p hp).2⟩⟩
  · right; obtain ⟨u, hu, z, hz, γ, hγ⟩ := h2
    exact ⟨u, hu, z, hz, γ, fun p hp ↦ ⟨(Finset.mem_inter.mp (hγ p hp).1).1, (hγ p hp).2⟩⟩

/-- Discrete `hexNorm` annulus one-arm decay from radius $2$ (`true` or `false`). -/
theorem critProb_hexArmEvent_two_le (c : ℤ × ℤ) {M : ℕ} (hM : 2 ≤ M) (b : Bool) :
    critProb (hexArmEvent c 2 M b) ≤
      (2 : ℝ) ^ oneArmExp * oneArmConst * (M : ℝ) ^ (-oneArmExp) := by
  set q : ℝ := 1 - annulusProbLB
  have hq_pos : 0 < q := by linarith [annulusProbLB_lt_one]
  have hq_lt : q < 1 := by linarith [annulusProbLB_pos]
  have hqinv : (1 : ℝ) ≤ q⁻¹ := (one_le_inv₀ hq_pos).mpr hq_lt.le
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlogq_neg : Real.log q < 0 := Real.log_neg hq_pos hq_lt
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hM8 : M < 8
  · have hM_le : (M : ℝ) ≤ 8 := by exact_mod_cast hM8.le
    have hpow_ge : (8 : ℝ) ^ (-armExp) ≤ (M : ℝ) ^ (-armExp) :=
      Real.rpow_le_rpow_of_nonpos hM_pos hM_le (neg_nonpos.mpr armExp_pos.le)
    have h8_cancel : (2 : ℝ) ^ armExp * (4 : ℝ) ^ armExp * (8 : ℝ) ^ (-armExp) = 1 := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num), show (2 : ℝ) * 4 = 8 by norm_num,
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 8), add_neg_cancel, Real.rpow_zero]
    have h4le : (4 : ℝ) ^ armExp ≤ oneArmConst := by
      have hone_eq : oneArmConst = (1 - annulusProbLB)⁻¹ ^ 2 * (4 : ℝ) ^ armExp := rfl
      rw [hone_eq, sq]
      calc (4 : ℝ) ^ armExp = 1 * 1 * (4 : ℝ) ^ armExp := by ring
        _ ≤ (1 - annulusProbLB)⁻¹ * (1 - annulusProbLB)⁻¹ * (4 : ℝ) ^ armExp :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hqinv hqinv zero_le_one (zero_le_one.trans hqinv)) (by positivity)
    have hCpos : 0 ≤ (2 : ℝ) ^ oneArmExp * oneArmConst := by
      have := oneArmConst_pos; positivity
    calc critProb (hexArmEvent c 2 M b) ≤ 1 := critProb_le_one _
      _ = (2 : ℝ) ^ armExp * (4 : ℝ) ^ armExp * (8 : ℝ) ^ (-armExp) := h8_cancel.symm
      _ ≤ (2 : ℝ) ^ oneArmExp * oneArmConst * (M : ℝ) ^ (-oneArmExp) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h4le (by positivity)) hpow_ge
            (Real.rpow_nonneg (by norm_num) (-armExp)) hCpos
  · push Not at hM8
    have hM2_pos : 0 < (M : ℝ) / 2 := by positivity
    have hM2_ge4 : (4 : ℝ) ≤ (M : ℝ) / 2 := by
      have : (8 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM8
      linarith
    let K : ℕ := Nat.floor (Real.log ((M : ℝ) / 2) / Real.log 4)
    have hK_ge1 : 1 ≤ K := Nat.le_floor <| by
      rw [Nat.cast_one, le_div_iff₀ hlog4_pos, one_mul]
      exact Real.log_le_log (by norm_num) hM2_ge4
    have h4K_real : (4 : ℝ) ^ K ≤ (M : ℝ) / 2 := by
      have h1 : (K : ℝ) * Real.log 4 ≤ Real.log ((M : ℝ) / 2) := (le_div_iff₀ hlog4_pos).mp
        (Nat.floor_le (div_nonneg (Real.log_nonneg (by linarith)) hlog4_pos.le))
      calc (4 : ℝ) ^ K = Real.exp ((K : ℝ) * Real.log 4) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]
        _ ≤ Real.exp (Real.log ((M : ℝ) / 2)) := Real.exp_le_exp.mpr h1
        _ = (M : ℝ) / 2 := Real.exp_log hM2_pos
    have h4K_nat : 4 ^ K * 2 ≤ M := by
      have hreal : ((4 ^ K * 2 : ℕ) : ℝ) ≤ (M : ℝ) := by push_cast; linarith
      exact_mod_cast hreal
    have hK_gt : Real.log ((M : ℝ) / 2) / Real.log 4 - 1 < (K : ℝ) :=
      Nat.sub_one_lt_floor (Real.log ((M : ℝ) / 2) / Real.log 4)
    have hqK_le : q ^ K ≤ q⁻¹ * ((M : ℝ) / 2) ^ (-armExp) := by
      have harm_eq : armExp = -Real.log q / Real.log 4 := rfl
      have hexp : (Real.log ((M : ℝ) / 2) / Real.log 4 - 1) * Real.log q =
          -Real.log q + Real.log ((M : ℝ) / 2) * (-armExp) := by
        rw [harm_eq]; field_simp [hlog4_pos.ne']; ring
      calc q ^ K = Real.exp ((K : ℝ) * Real.log q) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq_pos, mul_comm]
        _ ≤ Real.exp ((Real.log ((M : ℝ) / 2) / Real.log 4 - 1) * Real.log q) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hK_gt.le hlogq_neg.le)
        _ = Real.exp (-Real.log q) * Real.exp (Real.log ((M : ℝ) / 2) * (-armExp)) := by
            rw [hexp, Real.exp_add]
        _ = q⁻¹ * ((M : ℝ) / 2) ^ (-armExp) := by
            rw [Real.exp_neg, Real.exp_log hq_pos, Real.rpow_def_of_pos hM2_pos]
    have hhalf_pow : ((M : ℝ) / 2) ^ (-armExp) = (2 : ℝ) ^ armExp * (M : ℝ) ^ (-armExp) := by
      rw [div_eq_mul_inv, Real.rpow_neg (by positivity), Real.mul_rpow hM_pos.le (by norm_num),
        Real.inv_rpow (by norm_num), mul_inv, inv_inv, mul_comm, ← Real.rpow_neg hM_pos.le]
    have hcoeff : q⁻¹ ≤ oneArmConst := by
      have h4ge : 1 ≤ (4 : ℝ) ^ armExp := Real.one_le_rpow (by norm_num) armExp_pos.le
      have hone_eq : oneArmConst = (1 - annulusProbLB)⁻¹ ^ 2 * (4 : ℝ) ^ armExp := rfl
      rw [hone_eq, sq]
      dsimp only [q]
      calc (1 - annulusProbLB)⁻¹ = (1 - annulusProbLB)⁻¹ * 1 * 1 := by ring
        _ ≤ (1 - annulusProbLB)⁻¹ * (1 - annulusProbLB)⁻¹ * (4 : ℝ) ^ armExp :=
            mul_le_mul (mul_le_mul_of_nonneg_left hqinv (by positivity)) h4ge zero_le_one
              (by positivity)
    calc critProb (hexArmEvent c 2 M b)
        ≤ q ^ K := critProb_hexArmEvent_pow_le c (m₀ := 2) (by omega) (by omega) h4K_nat b
      _ ≤ q⁻¹ * ((M : ℝ) / 2) ^ (-armExp) := hqK_le
      _ = (2 : ℝ) ^ armExp * q⁻¹ * (M : ℝ) ^ (-armExp) := by rw [hhalf_pow]; ring
      _ ≤ (2 : ℝ) ^ oneArmExp * oneArmConst * (M : ℝ) ^ (-oneArmExp) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcoeff (by positivity)) (Real.rpow_nonneg hM_pos.le _)

/-- Uniform constant for single-tree Schramm–Steif revealment decay. -/
noncomputable def schrammSteifRevealmentConst : ℝ :=
  max (4 * (4 : ℝ) ^ oneArmExp * oneArmConst) ((3 : ℝ) ^ oneArmExp)

theorem schrammSteifRevealmentConst_pos : 0 < schrammSteifRevealmentConst :=
  lt_of_lt_of_le (by positivity) (le_max_right _ _)

/-- **Section 3.2 Single-Tree Revealment Bound (Eqs. 27–29)**: for every even $R \ge 4$, every
$y_0 \in \mathrm{Fin}\, R$, and every $w \in V_R$ with $M = |y(w) - y_0| \ge 1$,
$\delta_w(T_{R, y_0}) \le C_{\mathrm{rev}} M^{-c_4}$. -/
theorem revealment_schrammSteifTree_le {R : ℕ} (hEven : Even R) (hR : 4 ≤ R) (y₀ : Fin R)
    (w : boxSet R)
    (hM : 1 ≤ ((boxGraphIsoRhombus (by omega : 1 ≤ R) w).1.2 - (y₀.1 : ℤ)).natAbs) :
    revealment (R ^ 2 / 2) (horizCrossingEvent R) (schrammSteifTree (by omega) y₀) w ≤
      schrammSteifRevealmentConst *
        (((boxGraphIsoRhombus (by omega : 1 ≤ R) w).1.2 - (y₀.1 : ℤ)).natAbs : ℝ) ^
          (-oneArmExp) := by
  classical
  have hR1 : 1 ≤ R := by omega
  have hR2 : 2 ≤ R := by omega
  set p_w := (boxGraphIsoRhombus hR1 w).1
  set M := (p_w.2 - (y₀.1 : ℤ)).natAbs
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  by_cases hM4 : M < 4
  · have hM_le : (M : ℝ) ≤ 3 := by exact_mod_cast (show M ≤ 3 by omega)
    have hpow : (3 : ℝ) ^ (-oneArmExp) ≤ (M : ℝ) ^ (-oneArmExp) :=
      Real.rpow_le_rpow_of_nonpos hM_pos hM_le (neg_nonpos.mpr oneArmExp_pos.le)
    have hcancel : (3 : ℝ) ^ oneArmExp * (3 : ℝ) ^ (-oneArmExp) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3), add_neg_cancel, Real.rpow_zero]
    calc revealment (R ^ 2 / 2) (horizCrossingEvent R) (schrammSteifTree hR2 y₀) w
        ≤ 1 := revealment_le_one (R ^ 2 / 2) (horizCrossingEvent R) (schrammSteifTree hR2 y₀) w
      _ = (3 : ℝ) ^ oneArmExp * (3 : ℝ) ^ (-oneArmExp) := hcancel.symm
      _ ≤ schrammSteifRevealmentConst * (M : ℝ) ^ (-oneArmExp) :=
          mul_le_mul (le_max_right _ _) hpow (Real.rpow_nonneg (by norm_num) (-oneArmExp))
            schrammSteifRevealmentConst_pos.le
  · push Not at hM4
    let B₁ : Set (boxSet R → Bool) :=
      {ω | extendBoxConfig hR1 ω ∈
        walkEvent (hexBall p_w (M - 2) ∩ hexRhombus (R - 1))
          (hexBall p_w 2) (hexSphere p_w (M - 2)) true}
    let B₂ : Set (boxSet R → Bool) :=
      {ω | extendBoxConfig hR1 ω ∈
        walkEvent (hexBall p_w (M - 2) ∩ hexRhombus (R - 1))
          (hexBall p_w 2) (hexSphere p_w (M - 2)) false}
    have hB₁_upper : IsUpperSet B₁ := by
      intro ω₁ ω₂ hle h1
      refine isUpperSet_walkEvent_true _ _ _ (fun p ↦ ?_) h1
      by_cases hp : p ∈ hexRhombus (R - 1)
      · simp only [extendBoxConfig_of_mem hR1 _ hp]; exact hle _
      · have hext1 : extendBoxConfig hR1 ω₁ p = false := dite_eq_right fun h ↦ absurd h hp
        have hext2 : extendBoxConfig hR1 ω₂ p = false := dite_eq_right fun h ↦ absurd h hp
        rw [hext1, hext2]
    have hB₂_lower : IsLowerSet B₂ := by
      rintro ω₁ ω₂ hle ⟨u, hu, z, hz, γ, hγ⟩
      refine ⟨u, hu, z, hz, γ, fun p hp ↦ ⟨(hγ p hp).1, ?_⟩⟩
      by_cases hpR : p ∈ hexRhombus (R - 1)
      · have h1 := (hγ p hp).2
        rw [extendBoxConfig_of_mem hR1 _ hpR] at h1 ⊢
        have h2 := hle ((boxGraphIsoRhombus hR1).symm ⟨p, Finset.mem_coe.mpr hpR⟩)
        rw [h1] at h2
        exact Bool.eq_false_of_le_false h2
      · have hext2 : extendBoxConfig hR1 ω₂ p = false := dite_eq_right fun h ↦ absurd h hpR
        rw [hext2]
    have hsub_union : {ω | IsRevealed (horizCrossingEvent R) (schrammSteifTree hR2 y₀) ω w} ⊆
        B₁ ∪ B₂ :=
      fun ω hw ↦ arm_in_rhombus_of_isRevealed hR2 y₀ ω hw
        (by dsimp only [M, p_w] at hM4 ⊢; exact hM4)
    have hEven_sq : Even (Fintype.card (boxSet R)) := by
      rw [fintypeCard_boxSet]; rcases hEven with ⟨m, hm⟩; exact ⟨2 * m ^ 2, by rw [hm]; ring⟩
    have hCard_sq : 2 ≤ Fintype.card (boxSet R) := by rw [fintypeCard_boxSet]; nlinarith
    have hB₁_prob : kOutOfEProb (boxSet R) (R ^ 2 / 2) B₁ ≤
        2 * ((2 : ℝ) ^ oneArmExp * oneArmConst) * ((M - 2 : ℕ) : ℝ) ^ (-oneArmExp) := by
      have h1 : kOutOfEProb (boxSet R) (R ^ 2 / 2) B₁ ≤ 2 * halfBernoulliProb (boxSet R) B₁ := by
        rw [← fintypeCard_boxSet]
        exact kOutOfEProb_half_le_two_mul_bernoulli hEven_sq hCard_sq hB₁_upper
      have h2 : halfBernoulliProb (boxSet R) B₁ ≤ critProb (hexArmEvent p_w 2 (M - 2) true) := by
        rw [halfBernoulliProb_eq_critProb_restrictBoxConfig hR1 B₁]
        refine critProb_mono fun σ hσ ↦ ?_
        obtain ⟨u, hu, z, hz, γ, hγ⟩ := hσ
        refine ⟨u, hu, z, hz, γ, fun p hp ↦ ⟨(Finset.mem_inter.mp (hγ p hp).1).1, ?_⟩⟩
        have hpR := (Finset.mem_inter.mp (hγ p hp).1).2
        have hcol := (hγ p hp).2
        rwa [extendBoxConfig_restrictBoxConfig_of_mem hR1 σ hpR] at hcol
      have h3 := critProb_hexArmEvent_two_le p_w (M := M - 2) (by omega) true
      linarith
    have hB₂_prob : kOutOfEProb (boxSet R) (R ^ 2 / 2) B₂ ≤
        2 * ((2 : ℝ) ^ oneArmExp * oneArmConst) * ((M - 2 : ℕ) : ℝ) ^ (-oneArmExp) := by
      have h1 : kOutOfEProb (boxSet R) (R ^ 2 / 2) B₂ ≤ 2 * halfBernoulliProb (boxSet R) B₂ := by
        rw [← fintypeCard_boxSet]
        exact kOutOfEProb_half_le_two_mul_bernoulli_of_isLowerSet hEven_sq hCard_sq hB₂_lower
      have h2 : halfBernoulliProb (boxSet R) B₂ ≤ critProb (hexArmEvent p_w 2 (M - 2) false) := by
        rw [halfBernoulliProb_eq_critProb_restrictBoxConfig hR1 B₂]
        refine critProb_mono fun σ hσ ↦ ?_
        obtain ⟨u, hu, z, hz, γ, hγ⟩ := hσ
        refine ⟨u, hu, z, hz, γ, fun p hp ↦ ⟨(Finset.mem_inter.mp (hγ p hp).1).1, ?_⟩⟩
        have hpR := (Finset.mem_inter.mp (hγ p hp).1).2
        have hcol := (hγ p hp).2
        rwa [extendBoxConfig_restrictBoxConfig_of_mem hR1 σ hpR] at hcol
      have h3 := critProb_hexArmEvent_two_le p_w (M := M - 2) (by omega) false
      linarith
    have hhalf_le2 : (M : ℝ) / 2 ≤ ((M - 2 : ℕ) : ℝ) := by
      have : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM4
      rw [Nat.cast_sub (by omega)]; push_cast; linarith
    have hhalf_pow : ((M : ℝ) / 2) ^ (-oneArmExp) =
        (2 : ℝ) ^ oneArmExp * (M : ℝ) ^ (-oneArmExp) := by
      rw [div_eq_mul_inv, Real.rpow_neg (by positivity), Real.mul_rpow hM_pos.le (by norm_num),
        Real.inv_rpow (by norm_num), mul_inv, inv_inv, mul_comm, ← Real.rpow_neg hM_pos.le]
    have hpow2 : ((M - 2 : ℕ) : ℝ) ^ (-oneArmExp) ≤
        (2 : ℝ) ^ oneArmExp * (M : ℝ) ^ (-oneArmExp) := by
      rw [← hhalf_pow]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hhalf_le2 (neg_nonpos.mpr oneArmExp_pos.le)
    have h24 : (2 : ℝ) ^ oneArmExp * (2 : ℝ) ^ oneArmExp = (4 : ℝ) ^ oneArmExp := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have hrev_le : revealment (R ^ 2 / 2) (horizCrossingEvent R) (schrammSteifTree hR2 y₀) w ≤
        kOutOfEProb (boxSet R) (R ^ 2 / 2) B₁ + kOutOfEProb (boxSet R) (R ^ 2 / 2) B₂ := by
      rw [revealment_def]
      exact (kOutOfEProb_mono _ hsub_union).trans (kOutOfEProb_union_le _ B₁ B₂)
    have hcoeff_nn : 0 ≤ 2 * ((2 : ℝ) ^ oneArmExp * oneArmConst) := by
      have := oneArmConst_pos; positivity
    have hterm_le : 2 * ((2 : ℝ) ^ oneArmExp * oneArmConst) * ((M - 2 : ℕ) : ℝ) ^ (-oneArmExp) ≤
        2 * ((2 : ℝ) ^ oneArmExp * oneArmConst) *
          ((2 : ℝ) ^ oneArmExp * (M : ℝ) ^ (-oneArmExp)) :=
      mul_le_mul_of_nonneg_left hpow2 hcoeff_nn
    calc revealment (R ^ 2 / 2) (horizCrossingEvent R) (schrammSteifTree hR2 y₀) w
        ≤ 2 * ((2 : ℝ) ^ oneArmExp * oneArmConst) * ((M - 2 : ℕ) : ℝ) ^ (-oneArmExp) +
            2 * ((2 : ℝ) ^ oneArmExp * oneArmConst) * ((M - 2 : ℕ) : ℝ) ^ (-oneArmExp) := by
          linarith
      _ ≤ 2 * ((2 : ℝ) ^ oneArmExp * oneArmConst) *
            ((2 : ℝ) ^ oneArmExp * (M : ℝ) ^ (-oneArmExp)) +
          2 * ((2 : ℝ) ^ oneArmExp * oneArmConst) *
            ((2 : ℝ) ^ oneArmExp * (M : ℝ) ^ (-oneArmExp)) :=
          add_le_add hterm_le hterm_le
      _ = 4 * ((2 : ℝ) ^ oneArmExp * (2 : ℝ) ^ oneArmExp) * oneArmConst *
            (M : ℝ) ^ (-oneArmExp) := by ring
      _ = 4 * (4 : ℝ) ^ oneArmExp * oneArmConst * (M : ℝ) ^ (-oneArmExp) := by rw [h24]
      _ ≤ schrammSteifRevealmentConst * (M : ℝ) ^ (-oneArmExp) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hM_pos.le _)

/-- Polynomial decay exponent $\alpha = \min(c_4, 1/2) > 0$ for height-averaged revealment and
box-crossing pivotal scaling. -/
noncomputable def boxCrossingExp : ℝ :=
  min oneArmExp (1 / 2)

theorem boxCrossingExp_pos : 0 < boxCrossingExp :=
  lt_min oneArmExp_pos (by norm_num)

theorem boxCrossingExp_le_half : boxCrossingExp ≤ 1 / 2 :=
  min_le_right _ _

private lemma rpow_neg_oneArmExp_le_telescoping (m : ℕ) (hm : 1 ≤ m) :
    (m : ℝ) ^ (-oneArmExp) ≤
      2 * ((m : ℝ) ^ (1 - boxCrossingExp) - ((m - 1 : ℕ) : ℝ) ^ (1 - boxCrossingExp)) := by
  set α := boxCrossingExp
  have hα_pos : 0 < α := boxCrossingExp_pos
  have hα_half : α ≤ 1 / 2 := boxCrossingExp_le_half
  have hα_lt1 : α < 1 := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm1_nn : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hm1_eq : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub hm]; push_cast; rfl
  have hle_α : (m : ℝ) ^ (-oneArmExp) ≤ (m : ℝ) ^ (-α) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm) (neg_le_neg (min_le_left _ _))
  have hrpow_ratio : (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ (1 - α) ≤ 1 - (1 - α) / (m : ℝ) := by
    have h := Real.geom_mean_le_arith_mean2_weighted (by linarith) hα_pos.le
      (div_nonneg hm1_nn hm_pos.le) zero_le_one (sub_add_cancel 1 α)
    rw [Real.one_rpow, mul_one, mul_one, hm1_eq, sub_div, div_self hm_pos.ne'] at h
    rw [hm1_eq, sub_div, div_self hm_pos.ne']
    have hring : (1 - α) * (1 - 1 / (m : ℝ)) + α = 1 - (1 - α) / (m : ℝ) := by ring
    linarith [h, hring]
  have hm1a_pos : 0 < (m : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos hm_pos _
  have hmul := mul_le_mul_of_nonneg_left hrpow_ratio hm1a_pos.le
  rw [Real.div_rpow hm1_nn hm_pos.le, mul_div_cancel₀ _ hm1a_pos.ne', mul_sub, mul_one,
    mul_comm ((m : ℝ) ^ (1 - α)) ((1 - α) / (m : ℝ)), div_mul_eq_mul_div, mul_div_assoc,
    ← Real.rpow_sub_one hm_pos.ne', show (1 - α) - 1 = -α by ring] at hmul
  have hhalf_le : (1 / 2 : ℝ) * (m : ℝ) ^ (-α) ≤ (1 - α) * (m : ℝ) ^ (-α) :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hm_pos.le _)
  linarith

private lemma sum_Icc_rpow_neg_oneArmExp_le (R : ℕ) (hR : 1 ≤ R) :
    ∑ m ∈ Finset.Icc 1 R, (m : ℝ) ^ (-oneArmExp) ≤ 2 * (R : ℝ) ^ (1 - boxCrossingExp) := by
  have hsum_le : ∑ m ∈ Finset.Icc 1 R, (m : ℝ) ^ (-oneArmExp) ≤
      ∑ m ∈ Finset.Icc 1 R,
        2 * ((m : ℝ) ^ (1 - boxCrossingExp) - ((m - 1 : ℕ) : ℝ) ^ (1 - boxCrossingExp)) :=
    Finset.sum_le_sum fun m hm ↦ rpow_neg_oneArmExp_le_telescoping m (Finset.mem_Icc.mp hm).1
  rw [← Finset.mul_sum] at hsum_le
  have htel : ∑ m ∈ Finset.Icc 1 R,
      ((m : ℝ) ^ (1 - boxCrossingExp) - ((m - 1 : ℕ) : ℝ) ^ (1 - boxCrossingExp)) =
      (R : ℝ) ^ (1 - boxCrossingExp) := by
    have h0 : (0 : ℝ) ^ (1 - boxCrossingExp) = 0 :=
      Real.zero_rpow (by linarith [boxCrossingExp_le_half])
    clear hsum_le
    induction R, hR using Nat.le_induction with
    | base =>
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, Nat.cast_zero, h0, sub_zero]
    | succ k hk ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]
      ring
  rw [htel] at hsum_le
  exact hsum_le

/-- Uniform constant for height-averaged Schramm–Steif revealment decay. -/
noncomputable def schrammSteifAvgRevealmentConst : ℝ :=
  1 + 4 * schrammSteifRevealmentConst

theorem schrammSteifAvgRevealmentConst_pos : 0 < schrammSteifAvgRevealmentConst := by
  unfold schrammSteifAvgRevealmentConst; linarith [schrammSteifRevealmentConst_pos]

/-- **Section 3.2 Height-Averaged Revealment Bound (Eqs. 30–31)**: for every even $R \ge 4$ and
every site $w \in V_R$, the average of $\delta_w(T_{R, y_0})$ over $y_0 \in \mathrm{Fin}\, R$ is at
most $C_{\mathrm{avg}} R^{-\alpha}$. -/
theorem avg_revealment_schrammSteifTree_le {R : ℕ} (hEven : Even R) (hR : 4 ≤ R) (w : boxSet R) :
    (1 / (R : ℝ)) *
      ∑ y₀ : Fin R, revealment (R ^ 2 / 2) (horizCrossingEvent R)
        (schrammSteifTree (by omega) y₀) w ≤
      schrammSteifAvgRevealmentConst * (R : ℝ) ^ (-boxCrossingExp) := by
  have hR1 : 1 ≤ R := by omega
  have hR2 : 2 ≤ R := by omega
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR1
  let yw : Fin R := (boxCoord R w).2
  have hpy_eq : (boxGraphIsoRhombus hR1 w).1.2 = (yw.1 : ℤ) := by
    simp only [boxGraphIsoRhombus_apply_val, yw]
  have hsplit : ∑ y₀ : Fin R, revealment (R ^ 2 / 2) (horizCrossingEvent R)
        (schrammSteifTree hR2 y₀) w ≤
      1 + ∑ y₀ ∈ Finset.univ.erase yw,
        schrammSteifRevealmentConst * ((y₀.1 : ℤ) - (yw.1 : ℤ)).natAbs ^ (-oneArmExp) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ yw)]
    refine add_le_add (revealment_le_one _ _ _ _) (Finset.sum_le_sum fun y₀ hy₀ ↦ ?_)
    have hne : y₀.1 ≠ yw.1 := fun h ↦ (Finset.mem_erase.mp hy₀).1 (Fin.ext h)
    have hM1 : 1 ≤ ((boxGraphIsoRhombus hR1 w).1.2 - (y₀.1 : ℤ)).natAbs := by rw [hpy_eq]; omega
    have hle := revealment_schrammSteifTree_le hEven hR y₀ w hM1
    have habs_eq : ((boxGraphIsoRhombus hR1 w).1.2 - (y₀.1 : ℤ)).natAbs =
        ((y₀.1 : ℤ) - (yw.1 : ℤ)).natAbs := by rw [hpy_eq]; omega
    rwa [habs_eq] at hle
  have hfiber : ∑ y₀ ∈ Finset.univ.erase yw,
      (((y₀.1 : ℤ) - (yw.1 : ℤ)).natAbs : ℝ) ^ (-oneArmExp) ≤
      2 * ∑ m ∈ Finset.Icc 1 R, (m : ℝ) ^ (-oneArmExp) := by
    have hmap_mem : ∀ y₀ ∈ Finset.univ.erase yw,
        ((y₀.1 : ℤ) - (yw.1 : ℤ)).natAbs ∈ Finset.Icc 1 R := by
      intro y₀ hy₀
      have hne : y₀.1 ≠ yw.1 := fun h ↦ (Finset.mem_erase.mp hy₀).1 (Fin.ext h)
      have hy₀_lt := y₀.2; have hyw_lt := yw.2
      rw [Finset.mem_Icc]; omega
    rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun y₀ : Fin R ↦ ((y₀.1 : ℤ) - (yw.1 : ℤ)).natAbs) hmap_mem,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hcongr : ∑ y₀ ∈ (Finset.univ.erase yw).filter
        (fun y₀ ↦ ((y₀.1 : ℤ) - (yw.1 : ℤ)).natAbs = m),
        (((y₀.1 : ℤ) - (yw.1 : ℤ)).natAbs : ℝ) ^ (-oneArmExp) =
        ∑ _y₀ ∈ (Finset.univ.erase yw).filter
          (fun y₀ ↦ ((y₀.1 : ℤ) - (yw.1 : ℤ)).natAbs = m),
          (m : ℝ) ^ (-oneArmExp) :=
      Finset.sum_congr rfl fun y₀ hy₀ ↦ by
        rw [(Finset.mem_filter.mp hy₀).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hcard_le2 : ((Finset.univ.erase yw).filter
        (fun y₀ : Fin R ↦ ((y₀.1 : ℤ) - (yw.1 : ℤ)).natAbs = m)).card ≤ 2 := by
      let S2 : Finset ℕ := {yw.1 + m, yw.1 - m}
      have hinj : Set.InjOn (fun y₀ : Fin R ↦ y₀.1)
          ((Finset.univ.erase yw).filter
            (fun y₀ : Fin R ↦ ((y₀.1 : ℤ) - (yw.1 : ℤ)).natAbs = m)) :=
        fun a _ b _ h ↦ Fin.ext h
      have himg : ((Finset.univ.erase yw).filter
          (fun y₀ : Fin R ↦ ((y₀.1 : ℤ) - (yw.1 : ℤ)).natAbs = m)).image (fun y₀ : Fin R ↦ y₀.1) ⊆
          S2 := by
        intro x hx
        obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hy₀_er, habs⟩ := Finset.mem_filter.mp hy₀
        have hne : y₀.1 ≠ yw.1 := fun h ↦ (Finset.mem_erase.mp hy₀_er).1 (Fin.ext h)
        simp only [S2, Finset.mem_insert, Finset.mem_singleton]
        omega
      calc ((Finset.univ.erase yw).filter
            (fun y₀ : Fin R ↦ ((y₀.1 : ℤ) - (yw.1 : ℤ)).natAbs = m)).card
          = (((Finset.univ.erase yw).filter
              (fun y₀ : Fin R ↦ ((y₀.1 : ℤ) - (yw.1 : ℤ)).natAbs = m)).image
              (fun y₀ : Fin R ↦ y₀.1)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ S2.card := Finset.card_le_card himg
        _ ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le2)
      (Real.rpow_nonneg (Nat.cast_nonneg m) _)
  have h1_le_Rpow : (1 : ℝ) ≤ (R : ℝ) ^ (1 - boxCrossingExp) :=
    Real.one_le_rpow (by exact_mod_cast hR1) (by linarith [boxCrossingExp_le_half])
  have hsum_total : ∑ y₀ : Fin R,
      revealment (R ^ 2 / 2) (horizCrossingEvent R) (schrammSteifTree hR2 y₀) w ≤
      schrammSteifAvgRevealmentConst * (R : ℝ) ^ (1 - boxCrossingExp) := by
    rw [← Finset.mul_sum] at hsplit
    have h1 := mul_le_mul_of_nonneg_left
      (hfiber.trans (mul_le_mul_of_nonneg_left (sum_Icc_rpow_neg_oneArmExp_le R hR1)
        (by norm_num)))
      schrammSteifRevealmentConst_pos.le
    unfold schrammSteifAvgRevealmentConst
    nlinarith
  have hdiv_pow : (1 / (R : ℝ)) * (R : ℝ) ^ (1 - boxCrossingExp) =
      (R : ℝ) ^ (-boxCrossingExp) := by
    rw [one_div, Real.rpow_sub hR_pos, Real.rpow_one, Real.rpow_neg hR_pos.le]
    field_simp [hR_pos.ne']
  calc (1 / (R : ℝ)) *
        ∑ y₀ : Fin R, revealment (R ^ 2 / 2) (horizCrossingEvent R)
          (schrammSteifTree hR2 y₀) w
      ≤ (1 / (R : ℝ)) * (schrammSteifAvgRevealmentConst * (R : ℝ) ^ (1 - boxCrossingExp)) :=
        mul_le_mul_of_nonneg_left hsum_total (by positivity)
    _ = schrammSteifAvgRevealmentConst *
          ((1 / (R : ℝ)) * (R : ℝ) ^ (1 - boxCrossingExp)) := by ring
    _ = schrammSteifAvgRevealmentConst * (R : ℝ) ^ (-boxCrossingExp) := by rw [hdiv_pow]

end RevealmentBounds

end Papers.arxiv_2210_16100
