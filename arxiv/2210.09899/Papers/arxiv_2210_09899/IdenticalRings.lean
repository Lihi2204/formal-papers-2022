module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Lampis, "First Order Logic on
   Pathwidth Revisited Again", arXiv:2210.09899, https://arxiv.org/abs/2210.09899, DOI:
   https://doi.org/10.46298/lmcs-22(2:26)2026. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09899.RewireLocality

/-!
# Iterated Section Rewiring and Identical-Ring Generation

This module formalizes iterated section-local rewiring (`models_multiRewireGraph_section_iff`)
and Lemma  (`fopathwidth.tex:1369–1417`) of Michael Lampis, *First Order
Logic on Pathwidth Revisited Again* (`arXiv:2210.09899`), including the 5-vertex counterexample
`not_foundid_without_cut_separation` (with joint hypothesis witness
`foundid_counterexample_hypotheses`) showing that `j₁ < j₂` alone leaves a boundary non-terminal
adjacent to an external non-terminal, and the sharp cut-separation repair
`areIdenticalSets_of_rewired_rings` / `areIdenticalSets_of_double_rewire`.
-/

public section

namespace Papers.arxiv_2210_09899

open PaperLib FirstOrder Language Cslib.Logic.FO

section MultiRewire

variable {V : Type*}

private lemma walk_eq_nil_or_concat {H : _root_.SimpleGraph V} {u v : V} (w : H.Walk u v) :
    w.length = 0 ∨ ∃ (y : V) (p : H.Walk u y) (hadj : H.Adj y v), w = p.concat hadj := by
  induction w with
  | nil => exact Or.inl rfl
  | @cons a b c hab rest ih =>
    rcases ih with h0 | ⟨y, p, hyc, rfl⟩
    · cases rest with
      | nil => exact Or.inr ⟨a, .nil, hab, rfl⟩
      | cons _ _ => simp at h0
    · exact Or.inr ⟨y, .cons hab p, hyc, rfl⟩

/-- **Lemma (, `fopathwidth.tex:1216–1225`)**: If every non-terminal vertex
appears in at most `Δ` bags of a ranked path decomposition `(X, ρ)` of a finite `k`-terminal graph
`(G, T)`, `L = Δ * (2 ^ q - 1)`, `4 * L ≤ s₁`, `s₂ + 4 * L < ℓ`, `s₁ + 6 * L < s₂`, and
`ℬ(s₁ - L, s₁ + L)` is block-isomorphic to `ℬ(s₂ - L, s₂ + L)`, then rewiring at `(s₁, s₂)`
preserves satisfaction of every FO formula of quantifier rank at most `q` (and hence of every FO
formula with at most `q` quantifiers). -/
theorem models_rewireGraph_iff [Finite V] {G : _root_.SimpleGraph V} {k ℓ p : ℕ}
    {T : Fin k → V} {X : Fin ℓ → Set V} {ρ : V → Fin p} (hR : IsRankedPathDecomp G X ρ)
    {Δ q : ℕ} (hΔ : ∀ w ∈ nonterminalSet T, bagCount X w ≤ Δ)
    {s₁ s₂ : Fin ℓ} (hs₁ : 4 * (Δ * (2 ^ q - 1)) ≤ s₁.val)
    (hs₂ : s₂.val + 4 * (Δ * (2 ^ q - 1)) < ℓ)
    (hgap : s₁.val + 6 * (Δ * (2 ^ q - 1)) < s₂.val)
    (hiso : IsBlockIsomorphic G T X ρ (s₁.val - Δ * (2 ^ q - 1)) (s₁.val + Δ * (2 ^ q - 1))
      (s₂.val - Δ * (2 ^ q - 1)) (s₂.val + Δ * (2 ^ q - 1)))
    {φ : Language.graph.BoundedFormula Empty k} (hφ : quantifierRank φ ≤ q) :
    models G T φ ↔ models (rewireGraph G T X ρ s₁ s₂) T φ := by
  have h1 := hR.isPathDecomp.one_le
  obtain ⟨hterm, hsim⟩ := isRSimilar_rewireGraph_section hR (a₃ := 0) (a₄ := ℓ - 1)
    (Δ := Δ) (r := 2 ^ q - 1) (s₁ := s₁.val) (s₂ := s₂.val) (by omega)
    (Or.inl rfl) (Or.inl (by omega)) (fun w hw _ ↦ hΔ w hw)
    (by omega) (by omega) hgap hiso
  exact models_iff_of_same_carrier_isRSimilar hterm hsim hφ

/-- Iterated section multi-rewiring preservation theorem: applying `rewireGraph` sequentially on a
list of well-separated block-isomorphic pairs buffered inside `[a₃, a₄]` preserves all FO formulas
of quantifier rank at most `q` and leaves each pair's local window equal to the single rewiring of
`G` at that pair. -/
theorem models_multiRewireGraph_section_iff [Finite V] {G : _root_.SimpleGraph V} {k ℓ p : ℕ}
    {T : Fin k → V} {X : Fin ℓ → Set V} {ρ : V → Fin p} (hR : IsRankedPathDecomp G X ρ)
    {a₃ a₄ Δ q : ℕ} (ha₄ : a₄ < ℓ)
    (hΔ : ∀ w ∈ nonterminalSet T, (∃ j : Fin ℓ, a₃ ≤ j.val ∧ j.val ≤ a₄ ∧ w ∈ X j) →
      bagCount X w ≤ Δ)
    (pairs : List (Fin ℓ × Fin ℓ))
    (hpairs : let L := Δ * (2 ^ q - 1)
      ∀ pq ∈ pairs,
        (a₃ = 0 ∨ a₃ + 3 * L + 4 * Δ ≤ pq.1.val) ∧
        (a₄ + 1 = ℓ ∨ pq.2.val + 3 * L + 4 * Δ ≤ a₄) ∧
        a₃ + L ≤ pq.1.val ∧ pq.1.val + 6 * L < pq.2.val ∧ pq.2.val + L ≤ a₄ ∧
        IsBlockIsomorphic G T X ρ (pq.1.val - L) (pq.1.val + L) (pq.2.val - L) (pq.2.val + L))
    (hsep : let L := Δ * (2 ^ q - 1)
      pairs.Pairwise fun pq₁ pq₂ ↦ pq₁.2.val + 6 * L + 6 * Δ < pq₂.1.val) :
    let H := multiRewireGraph G T X ρ pairs
    (∀ {φ : Language.graph.BoundedFormula Empty k}, quantifierRank φ ≤ q →
      (models G T φ ↔ models H T φ)) ∧
    (∀ x y : V,
      (x ∈ terminalSet T ∨ ∀ pq ∈ pairs,
        ∃ j : Fin ℓ, x ∈ X j ∧ (j.val + 2 * Δ ≤ pq.1.val ∨ pq.2.val + 2 * Δ ≤ j.val)) →
      (H.Adj x y ↔ G.Adj x y)) ∧
    (∀ pq ∈ pairs, ∀ x y : V,
      (∃ j : Fin ℓ, x ∈ X j ∧
        (∀ pq' ∈ pairs, pq' ≠ pq →
          j.val + 2 * Δ ≤ pq'.1.val ∨ pq'.2.val + 2 * Δ ≤ j.val)) →
      (H.Adj x y ↔ (rewireGraph G T X ρ pq.1 pq.2).Adj x y)) := by
  set r := 2 ^ q - 1
  set L := Δ * r
  have hrΔ : r * Δ = L := Nat.mul_comm r Δ
  have hPD := hR.isPathDecomp
  induction pairs using List.reverseRecOn with
  | nil =>
    refine ⟨fun _ ↦ Iff.rfl, fun _ _ _ ↦ Iff.rfl, by simp⟩
  | append_singleton ps pq ih =>
    have hpairs_ps := fun pq' h ↦ hpairs pq' (List.mem_append_left _ h)
    obtain ⟨hpq_left, hpq_right, hpq_lo, hpq_gap, hpq_hi, hpq_iso⟩ :=
      hpairs pq (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    obtain ⟨hsep_ps, _, hsep_last⟩ := List.pairwise_append.mp hsep
    have hps_lt_pq : ∀ pq' ∈ ps, pq'.2.val + 6 * L + 6 * Δ < pq.1.val :=
      fun pq' h ↦ hsep_last pq' h pq (List.mem_singleton.mpr rfl)
    obtain ⟨hmod_ps, hfar_ps, hwin_ps⟩ := ih hpairs_ps hsep_ps
    set H₀ := multiRewireGraph G T X ρ ps
    have hfold : multiRewireGraph G T X ρ (ps ++ [pq]) = rewireGraph H₀ T X ρ pq.1 pq.2 := by
      rw [multiRewireGraph_append, multiRewireGraph_cons, multiRewireGraph_nil]
    rw [hfold]
    have hpq_lt : pq.1 < pq.2 := Fin.lt_def.mpr (by omega)
    have hrnt : RankPreservesNonterminal T X ρ pq.1 pq.2 := by
      convert hpq_iso.rankPreservesNonterminal hR (d := L) (by omega) using 1 <;>
        (ext; simp; omega)
    have hleft_Δ : a₃ = 0 ∨ a₃ + Δ ≤ pq.1.val := hpq_left.imp id fun h ↦ by omega
    have hright_Δ : a₄ + 1 = ℓ ∨ pq.2.val + Δ ≤ a₄ := hpq_right.imp id fun h ↦ by omega
    let b₀ : ℕ := pq.1.val - (3 * L + 3 * Δ)
    have hH₀_right (x y : V)
        (hx : x ∈ terminalSet T ∨ ∃ j : Fin ℓ, b₀ ≤ j.val ∧ x ∈ X j) :
        H₀.Adj x y ↔ G.Adj x y := by
      refine hfar_ps x y ?_
      rcases hx with hxT | ⟨j, hjb, hxj⟩
      · exact Or.inl hxT
      · refine Or.inr fun pq' hpq' ↦ ⟨j, hxj, Or.inr ?_⟩
        have := hps_lt_pq pq' hpq'; omega
    have hcut_eq {u v : V} (hv : v ∈ (X pq.1 ∪ X pq.2) \ terminalSet T) :
        H₀.Adj u v ↔ G.Adj u v := by
      rw [H₀.adj_comm, G.adj_comm]
      refine hH₀_right v u (Or.inr ?_)
      rcases hv.1 with h1 | h2
      · exact ⟨pq.1, by omega, h1⟩
      · exact ⟨pq.2, by omega, h2⟩
    have hdel_eq (x y : V) :
        rewireDelDir H₀ T X pq.1 pq.2 x y ↔ rewireDelDir G T X pq.1 pq.2 x y := by
      simp only [rewireDelDir_iff]
      exact or_congr
        (and_congr_right fun _ ↦ and_congr_right fun hy ↦ hcut_eq ⟨Or.inl hy.1, hy.2⟩)
        (and_congr_right fun _ ↦ and_congr_right fun hy ↦ hcut_eq ⟨Or.inr hy.1, hy.2⟩)
    have hadd_eq (x y : V) :
        rewireAddDir H₀ T X ρ pq.1 pq.2 x y ↔ rewireAddDir G T X ρ pq.1 pq.2 x y := by
      simp only [rewireAddDir_iff]
      exact or_congr
        (and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun v ↦
          and_congr_right fun hv ↦ and_congr_right fun _ ↦ hcut_eq ⟨Or.inl hv.1, hv.2⟩)
        (and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun v ↦
          and_congr_right fun hv ↦ and_congr_right fun _ ↦ hcut_eq ⟨Or.inr hv.1, hv.2⟩)
    have hH₁_right {x y : V}
        (hx : x ∈ terminalSet T ∨ ∃ j : Fin ℓ, b₀ ≤ j.val ∧ x ∈ X j) :
        (rewireGraph H₀ T X ρ pq.1 pq.2).Adj x y ↔ (rewireGraph G T X ρ pq.1 pq.2).Adj x y := by
      simp only [rewireGraph_adj, hdel_eq, hadd_eq, hH₀_right x y hx]
    have hH₁_left {x y : V}
        (hx : x ∈ terminalSet T ∨ ∃ j : Fin ℓ, x ∈ X j ∧
          (j.val + 2 * Δ ≤ pq.1.val ∨ pq.2.val + 2 * Δ ≤ j.val)) :
        (rewireGraph H₀ T X ρ pq.1 pq.2).Adj x y ↔ H₀.Adj x y := by
      have hG_unchanged := rewireGraph_adj_iff_of_outside_window hR ha₄ hleft_Δ hright_Δ hΔ
        (by omega) hpq_lt (by omega) hrnt (b := y) hx
      by_cases hxT : x ∈ terminalSet T
      · rw [hH₁_right (Or.inl hxT), rewireGraph_adj_of_mem_terminalSet hrnt hxT,
          hH₀_right x y (Or.inl hxT)]
      by_cases hx_hi : ∃ j : Fin ℓ, b₀ ≤ j.val ∧ x ∈ X j
      · rw [hH₁_right (Or.inr hx_hi), hG_unchanged, hH₀_right x y (Or.inr hx_hi)]
      · have hno_cut {w : V} {sc : Fin ℓ} (hsc : pq.1.val ≤ sc.val ∧ sc.val ≤ pq.2.val)
            (hw : w ∈ X sc \ terminalSet T) : ¬ G.Adj x w := fun hxw ↦ by
          have ⟨c, hxc, hwc⟩ := hPD.exists_bag_of_adj hxw
          have hclt : c.val < b₀ := lt_of_not_ge fun h ↦ hx_hi ⟨c, h, hxc⟩
          have hbc := hΔ w hw.2 ⟨sc, by omega, by omega, hw.1⟩
          have := span_le_bagCount hPD (a := c) (b := sc) (Fin.le_def.mpr (by omega))
            hwc hw.1; omega
        have hnd1 : ¬ rewireDelDir G T X pq.1 pq.2 x y := by
          rintro (⟨_, hy1, hxy⟩ | ⟨_, hy2, hxy⟩)
          · exact hno_cut ⟨le_rfl, hpq_lt.le⟩ hy1 hxy
          · exact hno_cut ⟨hpq_lt.le, le_rfl⟩ hy2 hxy
        have hna1 : ¬ rewireAddDir G T X ρ pq.1 pq.2 x y := by
          rintro (⟨_, _, w, hw1, _, hxw⟩ | ⟨_, _, w, hw2, _, hxw⟩)
          · exact hno_cut ⟨le_rfl, hpq_lt.le⟩ hw1 hxw
          · exact hno_cut ⟨hpq_lt.le, le_rfl⟩ hw2 hxw
        have hxn1 : x ∉ X pq.1 := fun h ↦ hx_hi ⟨pq.1, by omega, h⟩
        have hxn2 : x ∉ X pq.2 := fun h ↦ hx_hi ⟨pq.2, by omega, h⟩
        have hnd2 : ¬ rewireDelDir G T X pq.1 pq.2 y x := by
          exact fun h ↦ h.elim (fun ⟨_, h, _⟩ ↦ hxn1 h.1) (fun ⟨_, h, _⟩ ↦ hxn2 h.1)
        have hna2 : ¬ rewireAddDir G T X ρ pq.1 pq.2 y x := by
          exact fun h ↦ h.elim (fun ⟨_, h, _⟩ ↦ hxn2 h) (fun ⟨_, h, _⟩ ↦ hxn1 h)
        simp only [rewireGraph_adj, hdel_eq, hadd_eq, hnd1, hnd2, hna1, hna2, not_false_eq_true,
          and_true, or_false]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne, h⟩⟩
    refine ⟨?_, ?_, ?_⟩
    · intro φ hφ
      refine (hmod_ps hφ).trans ?_
      rcases ps with _ | ⟨pq_first, ps_tl⟩
      · obtain ⟨hterm, hsim⟩ := isRSimilar_rewireGraph_section hR ha₄ hpq_left hpq_right hΔ
          hpq_lo hpq_hi hpq_gap hpq_iso
        exact models_iff_of_same_carrier_isRSimilar hterm hsim hφ
      have hfirst_sep := hps_lt_pq pq_first List.mem_cons_self
      have hfirst_lo := (hpairs_ps pq_first List.mem_cons_self).2.2.1
      have hfirst_gap := (hpairs_ps pq_first List.mem_cons_self).2.2.2.1
      obtain ⟨_, hsim_G⟩ := isRSimilar_rewireGraph_section hR ha₄ hpq_left hpq_right hΔ
        hpq_lo hpq_hi hpq_gap hpq_iso
      refine models_iff_of_same_carrier_isRSimilar
        (fun i j ↦ (hH₁_left (Or.inl ⟨i, rfl⟩)).symm) (fun v hvT ↦ ?_) hφ
      let splitPt : ℕ := pq.1.val - (2 * L + 2 * Δ)
      let c₄ : ℕ := if a₄ + 1 = ℓ then a₄ else a₄ - (L + Δ)
      have hc₄_hi : a₄ + 1 = ℓ ∨ c₄ + r * Δ ≤ a₄ := by
        by_cases h0 : a₄ + 1 = ℓ
        · exact Or.inl h0
        · have := hpq_right.resolve_left h0; exact Or.inr (by simp [c₄, h0, hrΔ]; omega)
      by_cases hv_right : ∃ j : Fin ℓ, splitPt ≤ j.val ∧ j.val ≤ c₄ ∧ v ∈ X j
      · let Right : Set V := terminalSet T ∪ {u | u ∈ nonterminalSet T ∧
          ∃ j : Fin ℓ, b₀ ≤ j.val ∧ u ∈ X j}
        have hballG_R : nonterminalBallSet G T r v ⊆ Right := by
          intro u hu
          by_cases huT : u ∈ terminalSet T
          · exact Or.inl huT
          have ⟨j₀, hj₀1, hj₀2, hvj₀⟩ := hv_right
          obtain ⟨j', _, _, hj'lo, _, huj'⟩ := section_ball_subset_block hPD ha₄ hΔ r hvT
            (hpq_left.imp id fun _ ↦ by rw [hrΔ]; omega)
            (hc₄_hi.imp id fun _ ↦ by omega) hvj₀ huT hu
          exact Or.inr ⟨huT, j', by omega, huj'⟩
        have hwalk_eq {K₁ K₂ : _root_.SimpleGraph V}
            (hK : ∀ a b, a ∈ Right → (K₁.Adj a b ↔ K₂.Adj a b))
            (hstay : ∀ (m : ℕ), m < r → ∀ a b, a ∉ terminalSet T → b ∉ terminalSet T →
              (∃ w : K₁.Walk v a, w.length = m ∧ ∀ z ∈ w.support, z ∉ terminalSet T) →
              K₁.Adj a b → b ∈ Right) :
            IsRSimilar K₁ T K₂ T r v v := by
          have hvR : v ∈ Right := by
            have ⟨j₀, hj₀1, _, hvj₀⟩ := hv_right
            exact Or.inr ⟨hvT, j₀, by omega, hvj₀⟩
          have hreach_R : ∀ (m : ℕ), m ≤ r → ∀ {u : V} (w : K₁.Walk v u),
              w.length = m → (∀ z ∈ w.support, z ∉ terminalSet T) → u ∈ Right := by
            intro m; induction m with
            | zero =>
              intro _ u w hwl _; cases w with | nil => exact hvR | cons _ _ => simp at hwl
            | succ m ihm =>
              intro hmr u w hwl hws
              rcases walk_eq_nil_or_concat w with h0 | ⟨y, p, hyu, rfl⟩
              · omega
              simp only [_root_.SimpleGraph.Walk.length_concat] at hwl
              have hps : ∀ z ∈ p.support, z ∉ terminalSet T := fun z hz ↦
                hws z (by rw [_root_.SimpleGraph.Walk.support_concat]
                          exact List.mem_append_left _ hz)
              exact hstay m (by omega) y u (hps y p.end_mem_support)
                (hws u (by simp [_root_.SimpleGraph.Walk.support_concat])) ⟨p, by omega, hps⟩ hyu
          have hball_R : nonterminalBallSet K₁ T r v ⊆ Right := fun u hu ↦
            ((mem_nonterminalBallSet_of_notMem hvT).mp hu).elim Or.inl
              fun ⟨w, hwl, hws⟩ ↦ hreach_R w.length hwl w rfl hws
          let isoR : K₁.induce Right ≃g K₂.induce Right :=
            { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
              map_rel_iff' := fun {a b} ↦ (hK a.val b.val a.2).symm }
          exact isRSimilar_of_local_iso hvT hvR Set.subset_union_left Set.subset_union_left
            isoR (fun _ ↦ rfl) rfl hball_R fun _ hmr y z hy hyT hzT ⟨w₀, hw₀l, hw₀s⟩ hadj ↦
              hstay w₀.length (hw₀l.trans_lt hmr) y z hyT hzT ⟨w₀, rfl, hw₀s⟩
                ((hK y z hy).mpr hadj)
        have hsim1 : IsRSimilar G T H₀ T r v v :=
          hwalk_eq (fun a b ha ↦ (hH₀_right a b (ha.imp id And.right)).symm)
            fun _ hmr _ b _ hbT ⟨w, hwl, hws⟩ hadj ↦ hballG_R <|
              (mem_nonterminalBallSet_of_notMem hvT).mpr (Or.inr ⟨w.concat hadj,
                by simp [hwl]; omega, fun z hz ↦ by
                  rw [_root_.SimpleGraph.Walk.support_concat] at hz
                  exact (List.mem_append.mp hz).elim (hws z) fun h ↦
                    (List.mem_singleton.mp h) ▸ hbT⟩)
        have hsim2 : IsRSimilar (rewireGraph G T X ρ pq.1 pq.2) T
            (rewireGraph H₀ T X ρ pq.1 pq.2) T r v v := by
          refine hwalk_eq (fun a b ha ↦ (hH₁_right (ha.imp id And.right)).symm)
            fun m hmr a b _ hbT ⟨w, hwl, hws⟩ hadj ↦ ?_
          have hind' : ∀ (t : ℕ), t ≤ r → ∀ {u : V}
              (p : (rewireGraph G T X ρ pq.1 pq.2).Walk v u),
              p.length = t → (∀ z ∈ p.support, z ∉ terminalSet T) →
              ∃ ju : Fin ℓ, splitPt ≤ ju.val + t * Δ ∧ u ∈ X ju := by
            intro t; induction t with
            | zero =>
              intro _ u p hpl _
              cases p with
              | nil =>
                have ⟨j₀, hj₀1, _, hvj₀⟩ := hv_right; exact ⟨j₀, by simpa using hj₀1, hvj₀⟩
              | cons _ _ => simp at hpl
            | succ t iht =>
              intro htr u p hpl hps
              rcases walk_eq_nil_or_concat p with h0 | ⟨y, p₀, hyu, rfl⟩
              · omega
              simp only [_root_.SimpleGraph.Walk.length_concat] at hpl
              have hp₀s : ∀ z ∈ p₀.support, z ∉ terminalSet T := fun z hz ↦
                hps z (by rw [_root_.SimpleGraph.Walk.support_concat]
                          exact List.mem_append_left _ hz)
              obtain ⟨jy, hjylo, hyj⟩ := iht (by omega) p₀ (by omega) hp₀s
              have htstep : (t + 1) * Δ = t * Δ + Δ := by ring
              have htΔ : t * Δ + Δ ≤ L := by
                rw [← htstep, ← hrΔ]; exact Nat.mul_le_mul_right Δ htr
              have hyT := hp₀s y p₀.end_mem_support
              by_cases hjya4 : jy.val ≤ a₄
              · rcases hyu.2 with ⟨hGyu, _⟩ | ha1 | ha2
                · have ⟨c, hyc, huc⟩ := hPD.exists_bag_of_adj hGyu
                  have hbc := hΔ y hyT ⟨jy, by omega, hjya4, hyj⟩
                  have hc_lo : jy.val ≤ c.val + Δ := by
                    rcases le_or_gt c jy with hle | hgt
                    · have := span_le_bagCount hPD hle hyc hyj; omega
                    · have : jy.val < c.val := hgt; omega
                  exact ⟨c, by omega, huc⟩
                · rcases ha1 with ⟨_, hu2, _⟩ | ⟨_, hu1, _⟩
                  · exact ⟨pq.2, by omega, hu2⟩
                  · exact ⟨pq.1, by omega, hu1⟩
                · rcases ha2 with ⟨⟨_, _, ju, h1, _, huju⟩, _⟩ | ⟨⟨_, _, ju, h2, huju⟩, _⟩
                  · exact ⟨ju, by have : pq.1.val < ju.val := h1; omega, huju⟩
                  · exact ⟨ju, by have : pq.2.val < ju.val := h2; omega, huju⟩
              · have ha4_buf := hpq_right.resolve_left (by omega)
                have hGyu : G.Adj y u :=
                  (rewireGraph_adj_iff_of_outside_window hR ha₄ hleft_Δ hright_Δ hΔ
                    (by omega) hpq_lt (by omega) hrnt
                    (Or.inr ⟨jy, hyj, Or.inr (by omega)⟩)).mp hyu
                have ⟨c, hyc, huc⟩ := hPD.exists_bag_of_adj hGyu
                have hc_gt : a₄ < c.val + Δ := by
                  by_contra hle
                  let a4F : Fin ℓ := ⟨a₄, ha₄⟩
                  have ha4v : a4F.val = a₄ := rfl
                  have hy_a4 : y ∈ X a4F := hPD.inter_subset_of_le (i := c) (j := a4F) (l := jy)
                    (Fin.le_def.mpr (by omega)) (Fin.le_def.mpr (by omega)) ⟨hyc, hyj⟩
                  have hbc := hΔ y hyT ⟨a4F, by omega, by omega, hy_a4⟩
                  have hsp := span_le_bagCount hPD (a := c) (b := a4F)
                    (Fin.le_def.mpr (by omega)) hyc hy_a4
                  omega
                exact ⟨c, by omega, huc⟩
          have ⟨jb, hjblo, hbj⟩ := hind' (m + 1) hmr (w.concat hadj) (by simp [hwl])
            (fun z hz ↦ by
              rw [_root_.SimpleGraph.Walk.support_concat] at hz
              exact (List.mem_append.mp hz).elim (hws z) fun h ↦ (List.mem_singleton.mp h) ▸ hbT)
          have hmL : (m + 1) * Δ ≤ L := by rw [← hrΔ]; exact Nat.mul_le_mul_right Δ hmr
          exact Or.inr ⟨hbT, jb, by omega, hbj⟩
        exact hsim1.symm.trans ((hsim_G v hvT).trans hsim2)
      · let Safe : Set V := terminalSet T ∪ {u | u ∈ nonterminalSet T ∧
          ∀ j : Fin ℓ, u ∈ X j → j.val + 2 * Δ ≤ pq.1.val ∨ pq.2.val + 2 * Δ ≤ j.val}
        have hSafe_adj {a b : V} (ha : a ∈ Safe) :
            (rewireGraph H₀ T X ρ pq.1 pq.2).Adj a b ↔ H₀.Adj a b := by
          rcases ha with haT | ⟨_, haS⟩
          · exact hH₁_left (Or.inl haT)
          have ⟨ja, haja⟩ := hPD.exists_mem_of_vertex a
          exact hH₁_left (Or.inr ⟨ja, haja, haS ja haja⟩)
        have hH₀_reach : ∀ (t : ℕ), t ≤ r → ∀ {u : V} (p : H₀.Walk v u),
            p.length = t → (∀ z ∈ p.support, z ∉ terminalSet T) →
            ∀ j : Fin ℓ, u ∈ X j →
              j.val < splitPt + t * Δ ∨ (a₄ + 1 ≠ ℓ ∧ c₄ < j.val + t * Δ) := by
          intro t; induction t with
          | zero =>
            intro _ u p hpl _ j huj
            cases p with
            | nil =>
              by_cases hlo : j.val < splitPt
              · exact Or.inl (by simpa using hlo)
              · have hhi : c₄ < j.val := lt_of_not_ge fun hle ↦ hv_right ⟨j, by omega, hle, huj⟩
                exact Or.inr ⟨fun h0 ↦ by simp [c₄, h0] at hhi; omega, by simpa using hhi⟩
            | cons _ _ => simp at hpl
          | succ t iht =>
            intro htr u p hpl hps ju huju
            rcases walk_eq_nil_or_concat p with h0 | ⟨y, p₀, hyu, rfl⟩
            · omega
            simp only [_root_.SimpleGraph.Walk.length_concat] at hpl
            have hp₀s : ∀ z ∈ p₀.support, z ∉ terminalSet T := fun z hz ↦
              hps z (by rw [_root_.SimpleGraph.Walk.support_concat]
                        exact List.mem_append_left _ hz)
            have hy_bound := iht (by omega) p₀ (by omega) hp₀s
            have huT := hps u (by simp [_root_.SimpleGraph.Walk.support_concat])
            have ht_step : t * Δ + Δ = (t + 1) * Δ := by ring
            have htL : (t + 1) * Δ ≤ L := by rw [← hrΔ]; exact Nat.mul_le_mul_right Δ htr
            by_cases hju_hi : a₄ + 1 ≠ ℓ ∧ c₄ < ju.val + (t + 1) * Δ
            · exact Or.inr hju_hi
            have hjua4 : ju.val ≤ a₄ := by
              by_cases h0 : a₄ + 1 = ℓ
              · omega
              · have := hpq_right.resolve_left h0
                have hle : ju.val + (t + 1) * Δ ≤ c₄ := le_of_not_gt fun h ↦ hju_hi ⟨h0, h⟩
                simp [c₄, h0] at hle; omega
            by_cases hju_lo : b₀ ≤ ju.val
            · have hGyu : G.Adj y u :=
                ((hH₀_right u y (Or.inr ⟨ju, hju_lo, huju⟩)).mp hyu.symm).symm
              have ⟨c, hyc, huc⟩ := hPD.exists_bag_of_adj hGyu
              have hu_bc := hΔ u huT ⟨ju, by omega, hjua4, huju⟩
              have hc_dist : ju.val < c.val + Δ ∧ c.val < ju.val + Δ := by
                constructor
                · rcases le_or_gt c ju with h | h
                  · have := span_le_bagCount hPD h huc huju; omega
                  · have : ju.val < c.val := h; omega
                · rcases le_or_gt ju c with h | h
                  · have := span_le_bagCount hPD h huju huc; omega
                  · have : c.val < ju.val := h; omega
              rcases hy_bound c hyc with hclo | ⟨h0, hchi⟩
              · exact Or.inl (by omega)
              · exact Or.inr ⟨h0, by omega⟩
            · exact Or.inl (by omega)
        have hu_safe {t : ℕ} (htr : t ≤ r) {u : V} (huT : u ∉ terminalSet T)
            (p : H₀.Walk v u) (hpl : p.length = t) (hps : ∀ z ∈ p.support, z ∉ terminalSet T) :
            u ∈ Safe := by
          refine Or.inr ⟨huT, fun j huj ↦ ?_⟩
          have htL : t * Δ ≤ L := by rw [← hrΔ]; exact Nat.mul_le_mul_right Δ htr
          rcases hH₀_reach t htr p hpl hps j huj with hlo | ⟨h0, hhi⟩
          · exact Or.inl (by omega)
          · have := hpq_right.resolve_left h0; simp [c₄, h0] at hhi; exact Or.inr (by omega)
        have hvS : v ∈ Safe := hu_safe (Nat.zero_le r) hvT .nil rfl fun z hz ↦
          (List.mem_singleton.mp hz) ▸ hvT
        have hballS : nonterminalBallSet H₀ T r v ⊆ Safe := fun u hu ↦
          ((mem_nonterminalBallSet_of_notMem hvT).mp hu).elim Or.inl
            fun ⟨p, hpl, hps⟩ ↦ hu_safe hpl (hps u p.end_mem_support) p rfl hps
        let isoS : H₀.induce Safe ≃g (rewireGraph H₀ T X ρ pq.1 pq.2).induce Safe :=
          { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
            map_rel_iff' := fun {a b} ↦ hSafe_adj a.2 }
        refine isRSimilar_of_local_iso hvT hvS Set.subset_union_left Set.subset_union_left
          isoS (fun _ ↦ rfl) rfl hballS fun _ hmr y z hy _ hzT hw hadj ↦ ?_
        rcases hw with ⟨w₀, hw₀l, hw₀s⟩
        have hs_eq : (isoS.symm ⟨y, hy⟩).val = y := rfl
        let w₁ : H₀.Walk v z := (w₀.copy rfl hs_eq).concat ((hSafe_adj hy).mp hadj)
        exact hu_safe (t := w₁.length)
          (by simp only [w₁, _root_.SimpleGraph.Walk.length_concat,
                _root_.SimpleGraph.Walk.length_copy]; omega)
          hzT w₁ rfl fun c hc ↦ by
            simp only [w₁, _root_.SimpleGraph.Walk.support_concat,
              _root_.SimpleGraph.Walk.support_copy, List.mem_append, List.mem_singleton] at hc
            exact hc.elim (hw₀s c) fun h ↦ h ▸ hzT
    · intro x y hx
      rcases hx with hxT | hall
      · exact (hH₁_left (Or.inl hxT)).trans (hfar_ps x y (Or.inl hxT))
      · have hx_pq := hall pq (List.mem_append_right _ (List.mem_singleton.mpr rfl))
        exact (hH₁_left (Or.inr hx_pq)).trans
          (hfar_ps x y (Or.inr fun pq' h ↦ hall pq' (List.mem_append_left _ h)))
    · intro pq₀ hpq₀ x y ⟨j, hxj, hother⟩
      rcases List.mem_append.mp hpq₀ with hps₀ | hpq_eq
      · have hne : pq ≠ pq₀ := by
          rintro rfl
          have := hps_lt_pq pq hps₀; have := (hpairs_ps pq hps₀).2.2.2.1; omega
        rw [hH₁_left (Or.inr ⟨j, hxj,
          hother pq (List.mem_append_right _ (List.mem_singleton.mpr rfl)) hne⟩)]
        exact hwin_ps pq₀ hps₀ x y
          ⟨j, hxj, fun pq' hpq' hne' ↦ hother pq' (List.mem_append_left _ hpq') hne'⟩
      · have hpq0 := List.mem_singleton.mp hpq_eq; subst pq₀
        by_cases hxT : x ∈ terminalSet T
        · exact hH₁_right (Or.inl hxT)
        by_cases hjb : b₀ ≤ j.val
        · exact hH₁_right (Or.inr ⟨j, hjb, hxj⟩)
        · rcases ps with _ | ⟨pq₁, ps_tl⟩
          · rfl
          · have hx_far_pq : j.val + 2 * Δ ≤ pq.1.val := by
              have := hps_lt_pq pq₁ List.mem_cons_self; omega
            rw [hH₁_left (Or.inr ⟨j, hxj, Or.inl hx_far_pq⟩),
              rewireGraph_adj_iff_of_outside_window hR ha₄ hleft_Δ hright_Δ hΔ
                (by omega) hpq_lt (by omega) hrnt (Or.inr ⟨j, hxj, Or.inl hx_far_pq⟩)]
            refine hfar_ps x y (Or.inr fun pq' hpq' ↦ ⟨j, hxj, hother pq'
              (List.mem_append_left _ hpq') ?_⟩)
            rintro rfl
            have := hps_lt_pq pq' hpq'; have := (hpairs_ps pq' hpq').2.2.2.1; omega

end MultiRewire

/-! ### Counterexample and sharp repair for  (`fopathwidth.tex:1369–1417`) -/

section FoundIdentical

/-- Concrete 5-vertex counterexample graph for the unseparated literal statement of
 (`fopathwidth.tex:1369–1381`): terminal `0`, plus two disjoint edges `1 ~ 2`
and `3 ~ 4`. -/
def foundidCounterGraph : _root_.SimpleGraph (Fin 5) where
  Adj a b := (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3)
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h <;> omega⟩
  loopless := ⟨fun _ h ↦ by rcases h with h | h | h | h <;> omega⟩

/-- Terminal labeling (`k = 1`, `𝒯(0) = 0`) of `foundidCounterGraph`. -/
def foundidCounterTerminals : Fin 1 → Fin 5 := fun _ ↦ 0

/-- 12-bag path decomposition of `foundidCounterGraph` (`R = 2`, `s₁ = 0`, `s₂ = 9`,
`s₂ - s₁ = 9 > 8 = 4 * R`): `X 0 = {1, 2}`, `X 1 = {1}`, `X 4 = {0}`, `X 9 = {3, 4}`,
`X 10 = {3}`, and all other bags empty. Every non-terminal appears in at most `2 = R` bags. -/
def foundidCounterBags (j : Fin 12) : Set (Fin 5) :=
  if j.val = 0 then {1, 2}
  else if j.val = 1 then {1}
  else if j.val = 4 then {0}
  else if j.val = 9 then {3, 4}
  else if j.val = 10 then {3}
  else ∅

/-- Vertex ranking `ρ : Fin 5 → Fin 2` (`ρ 0 = ρ 1 = ρ 3 = 0`, `ρ 2 = ρ 4 = 1`). -/
def foundidCounterRank (v : Fin 5) : Fin 2 :=
  if v = 2 ∨ v = 4 then 1 else 0

/-- Joint non-vacuity witness showing that `foundidCounterGraph`, `foundidCounterTerminals`,
`foundidCounterBags`, and `foundidCounterRank` satisfy every hypothesis of
(`fopathwidth.tex:1369–1376`) with `R = 2`, `p = 2`, `k = 1`, `ℓ = 12`, `s₁ = 0`, `s₂ = 9`,
`j₁ = 0`, `j₂ = 1`. -/
theorem foundid_counterexample_hypotheses :
    IsRankedPathDecomp foundidCounterGraph foundidCounterBags foundidCounterRank ∧
    (∀ u ∈ nonterminalSet foundidCounterTerminals, bagCount foundidCounterBags u ≤ 2) ∧
    (0 + 4 * 2 < 9) ∧
    IsBlockIsomorphic foundidCounterGraph foundidCounterTerminals
      foundidCounterBags foundidCounterRank 0 (0 + 2) 9 (9 + 2) ∧
    (0 < 1 ∧ 1 ≤ 2 - 1) := by
  have hPD : foundidCounterGraph.IsPathDecomposition foundidCounterBags := by
    refine ⟨by omega, ?_, ?_, ?_⟩
    · ext v
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      fin_cases v
      · exact ⟨⟨4, by omega⟩, by simp [foundidCounterBags]⟩
      · exact ⟨⟨0, by omega⟩, by simp [foundidCounterBags]⟩
      · exact ⟨⟨0, by omega⟩, by simp [foundidCounterBags]⟩
      · exact ⟨⟨9, by omega⟩, by simp [foundidCounterBags]⟩
      · exact ⟨⟨9, by omega⟩, by simp [foundidCounterBags]⟩
    · intro u v hadj
      rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨⟨0, by omega⟩, by simp [foundidCounterBags]⟩
      · exact ⟨⟨0, by omega⟩, by simp [foundidCounterBags]⟩
      · exact ⟨⟨9, by omega⟩, by simp [foundidCounterBags]⟩
      · exact ⟨⟨9, by omega⟩, by simp [foundidCounterBags]⟩
    · intro a b c hab hbc v ⟨hva, hvc⟩
      have hmem (x : Fin 5) (j : Fin 12) :
          x ∈ foundidCounterBags j ↔
            (x = 0 ∧ j.val = 4) ∨ (x = 1 ∧ (j.val = 0 ∨ j.val = 1)) ∨
            (x = 2 ∧ j.val = 0) ∨ (x = 3 ∧ (j.val = 9 ∨ j.val = 10)) ∨
            (x = 4 ∧ j.val = 9) := by
        dsimp only [foundidCounterBags]
        split_ifs <;> fin_cases x <;> simp_all
      rw [hmem] at hva hvc ⊢
      have : a.val ≤ b.val := hab; have : b.val ≤ c.val := hbc
      rcases hva with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
        simp_all <;> omega
  have hR : IsRankedPathDecomp foundidCounterGraph foundidCounterBags foundidCounterRank := by
    refine ⟨hPD, fun j u hu v hv heq ↦ ?_⟩
    dsimp only [foundidCounterBags] at hu hv
    split_ifs at hu hv
    · rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
        first | rfl | exact absurd heq (by decide)
    · rw [Set.mem_singleton_iff.mp hu, Set.mem_singleton_iff.mp hv]
    · rw [Set.mem_singleton_iff.mp hu, Set.mem_singleton_iff.mp hv]
    · rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
        first | rfl | exact absurd heq (by decide)
    · rw [Set.mem_singleton_iff.mp hu, Set.mem_singleton_iff.mp hv]
    · exact hu.elim
  have hbc : ∀ u ∈ nonterminalSet foundidCounterTerminals, bagCount foundidCounterBags u ≤ 2 := by
    intro u _
    have hsub : {j : Fin 12 | u ∈ foundidCounterBags j} ⊆
        if u = 1 then {⟨0, by omega⟩, ⟨1, by omega⟩}
        else if u = 2 then {⟨0, by omega⟩}
        else if u = 3 then {⟨9, by omega⟩, ⟨10, by omega⟩}
        else if u = 4 then {⟨9, by omega⟩}
        else {⟨4, by omega⟩} := by
      intro j hj
      change u ∈ foundidCounterBags j at hj
      have hjv : j.val = 0 ∨ j.val = 1 ∨ j.val = 4 ∨ j.val = 9 ∨ j.val = 10 := by
        dsimp only [foundidCounterBags] at hj
        by_cases h0 : j.val = 0; · exact Or.inl h0
        by_cases h1 : j.val = 1; · exact Or.inr (Or.inl h1)
        by_cases h4 : j.val = 4; · exact Or.inr (Or.inr (Or.inl h4))
        by_cases h9 : j.val = 9; · exact Or.inr (Or.inr (Or.inr (Or.inl h9)))
        by_cases h10 : j.val = 10; · exact Or.inr (Or.inr (Or.inr (Or.inr h10)))
        simp [h0, h1, h4, h9, h10] at hj
      rcases hjv with h | h | h | h | h <;> simp only [foundidCounterBags, h] at hj
      · rcases hj with rfl | rfl <;> simp [Fin.ext_iff, h]
      · subst hj; simp [Fin.ext_iff, h]
      · subst hj; simp [Fin.ext_iff, h]
      · rcases hj with rfl | rfl <;> simp [Fin.ext_iff, h]
      · subst hj; simp [Fin.ext_iff, h]
    refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
    have h2 (a b : Fin 12) : ({a, b} : Set (Fin 12)).ncard ≤ 2 :=
      (Set.ncard_insert_le a {b}).trans (by simp [Set.ncard_singleton])
    have h1 (a : Fin 12) : ({a} : Set (Fin 12)).ncard ≤ 2 := by simp [Set.ncard_singleton]
    split_ifs
    · exact h2 _ _
    · exact h1 _
    · exact h2 _ _
    · exact h1 _
    · exact h1 _
  have hp : HasSameRankProfile foundidCounterBags foundidCounterRank 0 2 9 11 := by
    refine ⟨by omega, by omega, by omega, by omega, by omega, ?_, ?_⟩
    · intro d hd i
      have : d = 0 ∨ d = 1 ∨ d = 2 := by omega
      rcases this with rfl | rfl | rfl <;> fin_cases i
      · exact ⟨fun _ ↦ ⟨3, by simp [foundidCounterBags], by decide⟩,
          fun _ ↦ ⟨1, by simp [foundidCounterBags], by decide⟩⟩
      · exact ⟨fun _ ↦ ⟨4, by simp [foundidCounterBags], by decide⟩,
          fun _ ↦ ⟨2, by simp [foundidCounterBags], by decide⟩⟩
      · exact ⟨fun _ ↦ ⟨3, by simp [foundidCounterBags], by decide⟩,
          fun _ ↦ ⟨1, by simp [foundidCounterBags], by decide⟩⟩
      · constructor <;> rintro ⟨v, hvm, hvρ⟩
        · have : v = 1 := by simpa [foundidCounterBags] using hvm
          subst this; exact absurd hvρ (by decide)
        · have : v = 3 := by simpa [foundidCounterBags] using hvm
          subst this; exact absurd hvρ (by decide)
      · simp [foundidCounterBags]
      · simp [foundidCounterBags]
    · intro d hd1 hd i
      have : d = 1 ∨ d = 2 := by omega
      rcases this with rfl | rfl
      · constructor <;> rintro ⟨v, hvm, _, hvn⟩
        · have hv1 : v = 1 := by simpa [foundidCounterBags] using hvm
          exact False.elim (hvn (by rw [hv1]; simp [foundidCounterBags]))
        · have hv3 : v = 3 := by simpa [foundidCounterBags] using hvm
          exact False.elim (hvn (by rw [hv3]; simp [foundidCounterBags]))
      · constructor <;> rintro ⟨_, hvm, _, _⟩ <;> simp [foundidCounterBags] at hvm
  have hiso : IsBlockIsomorphic foundidCounterGraph foundidCounterTerminals
      foundidCounterBags foundidCounterRank 0 2 9 11 := by
    have hmap1 : canonicalBlockMap foundidCounterBags foundidCounterRank hp 1 = 3 := by
      obtain ⟨hm, hρ⟩ := canonicalBlockMap_mem_and_rank hR hp (d := 0) (by omega)
        (v := 1) (by simp [foundidCounterBags])
      have hw : canonicalBlockMap foundidCounterBags foundidCounterRank hp 1 = 3 ∨
          canonicalBlockMap foundidCounterBags foundidCounterRank hp 1 = 4 := by
        simpa [foundidCounterBags] using hm
      rcases hw with hw | hw
      · exact hw
      · rw [hw] at hρ; exact absurd hρ (by decide)
    have hmap2 : canonicalBlockMap foundidCounterBags foundidCounterRank hp 2 = 4 := by
      obtain ⟨hm, hρ⟩ := canonicalBlockMap_mem_and_rank hR hp (d := 0) (by omega)
        (v := 2) (by simp [foundidCounterBags])
      have hw : canonicalBlockMap foundidCounterBags foundidCounterRank hp 2 = 3 ∨
          canonicalBlockMap foundidCounterBags foundidCounterRank hp 2 = 4 := by
        simpa [foundidCounterBags] using hm
      rcases hw with hw | hw
      · rw [hw] at hρ; exact absurd hρ (by decide)
      · exact hw
    have hblk1 (u : Fin 5) (hu : u ∈ blockVertexSet foundidCounterBags 0 2) : u = 1 ∨ u = 2 := by
      have ⟨j, _, h2, huj⟩ := hu
      have hjv : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
      rcases hjv with h0 | h0 | h0
      · simpa [foundidCounterBags, h0] using huj
      · exact Or.inl (by simpa [foundidCounterBags, h0] using huj)
      · simp [foundidCounterBags, h0] at huj
    have h0_not1 : (0 : Fin 5) ∉ blockVertexSet foundidCounterBags 0 2 :=
      fun h ↦ by rcases hblk1 0 h with h | h <;> exact absurd h (by decide)
    have h0_not2 : (0 : Fin 5) ∉ blockVertexSet foundidCounterBags 9 11 := by
      rintro ⟨j, h1, h2, hj⟩
      have hjv : j.val = 9 ∨ j.val = 10 ∨ j.val = 11 := by omega
      rcases hjv with h0 | h0 | h0
      · simp [foundidCounterBags, h0] at hj
      · simp [foundidCounterBags, h0] at hj
      · simp [foundidCounterBags, h0] at hj
    refine IsBlockIsomorphic.of_profile hR hp
      (fun i ↦ ⟨canonicalBlockMap_of_notMem foundidCounterBags foundidCounterRank hp h0_not1,
        by simp [foundidCounterTerminals, h0_not1, h0_not2]⟩)
      (fun u w hu hw ↦ ?_) (fun u hu i ↦ ?_)
    · rcases hblk1 u hu with rfl | rfl <;> rcases hblk1 w hw with rfl | rfl <;>
        simp [hmap1, hmap2, foundidCounterGraph]
    · rcases hblk1 u hu with rfl | rfl <;>
        simp [hmap1, hmap2, foundidCounterTerminals, foundidCounterGraph]
  exact ⟨hR, hbc, by omega, hiso, by omega, by omega⟩

/-- Counterexample theorem for  (`fopathwidth.tex:1369–1381`): under all
hypotheses of  without requiring cut-bag separation between `j₁` and `j₂`
(taking `j₁ = 0 < 1 = j₂ ≤ R - 1` with `R = 2`), the sets `(Y₁ ∪ X (s₁ + j₂)) \ T = {1}` and
`(Y₂ ∪ X (s₂ + j₂)) \ T = {3}` are *not* identical after rewiring `(0, 1)` and `(9, 10)` (in
either order), because vertex `1 ∈ X 0 ∩ X 1` retains its edge to the external non-terminal
`2 ∈ X 0 \ X 1` whereas `2` is non-adjacent to `3`. -/
theorem not_foundid_without_cut_separation :
    let G₁ := rewireGraph foundidCounterGraph foundidCounterTerminals
      foundidCounterBags foundidCounterRank ⟨0, by omega⟩ ⟨1, by omega⟩
    let G' := rewireGraph G₁ foundidCounterTerminals
      foundidCounterBags foundidCounterRank ⟨9, by omega⟩ ⟨10, by omega⟩
    ¬ AreIdenticalSets G' foundidCounterTerminals
        (rewireRingSet foundidCounterTerminals foundidCounterBags ⟨0, by omega⟩ ⟨1, by omega⟩)
        (rewireRingSet foundidCounterTerminals foundidCounterBags ⟨9, by omega⟩ ⟨10,
          by omega⟩) := by
  have hmid_emp (s : Fin 12) (hs : s.val + 1 < 12) :
      openIntervalOnlySet foundidCounterBags s ⟨s.val + 1, hs⟩ = ∅ := by
    ext u
    simp only [mem_openIntervalOnlySet_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro _ ⟨j, hj1, hj2, _⟩
    have : s.val < j.val := hj1
    have : j.val < s.val + 1 := hj2
    omega
  have hring1 : rewireRingSet foundidCounterTerminals foundidCounterBags
      ⟨0, by omega⟩ ⟨1, by omega⟩ = {1} := by
    ext u
    have he0 : openIntervalOnlySet foundidCounterBags ⟨0, by omega⟩ ⟨1, by omega⟩ = ∅ :=
      hmid_emp ⟨0, by omega⟩ (by dsimp; omega)
    simp only [mem_rewireRingSet_iff, he0, Set.mem_empty_iff_false, false_or,
      foundidCounterBags, foundidCounterTerminals, mem_terminalSet_iff]
    fin_cases u <;> simp
  have hring2 : rewireRingSet foundidCounterTerminals foundidCounterBags
      ⟨9, by omega⟩ ⟨10, by omega⟩ = {3} := by
    ext u
    have he9 : openIntervalOnlySet foundidCounterBags ⟨9, by omega⟩ ⟨10, by omega⟩ = ∅ :=
      hmid_emp ⟨9, by omega⟩ (by dsimp; omega)
    simp only [mem_rewireRingSet_iff, he9, Set.mem_empty_iff_false, false_or,
      foundidCounterBags, foundidCounterTerminals, mem_terminalSet_iff]
    fin_cases u <;> simp
  intro G₁ G' hId
  rw [hring1, hring2] at hId
  have ⟨_, f, _, hf13, _, hffix⟩ := hId
  have hf1 : f 1 = 3 := Set.mem_singleton_iff.mp (hf13 1 rfl)
  have hf2 : f 2 = 2 := hffix 2 (by simp)
  have hnot_mid (s : Fin 12) (hs : s.val + 1 < 12) (u : Fin 5) :
      u ∉ rewireMidSet foundidCounterTerminals foundidCounterBags s ⟨s.val + 1, hs⟩ := by
    rintro ⟨_, _, j, h1, h2, _⟩
    have : s.val < j.val := h1; have : j.val < s.val + 1 := h2; omega
  have h12_not_right1 (u : Fin 5) (hu : u = 1 ∨ u = 2) :
      u ∉ rewireRightSet foundidCounterTerminals foundidCounterBags ⟨1, by omega⟩ := by
    rintro ⟨_, _, j, hj, huj⟩
    have : 1 < j.val := hj
    fin_cases j <;> rcases hu with rfl | rfl <;> simp_all [foundidCounterBags]
  have h123_not_right2 (u : Fin 5) (hu : u = 1 ∨ u = 2 ∨ u = 3) :
      u ∉ rewireRightSet foundidCounterTerminals foundidCounterBags ⟨10, by omega⟩ := by
    rintro ⟨_, _, j, hj, huj⟩
    have : 10 < j.val := hj
    fin_cases j <;> rcases hu with rfl | rfl | rfl <;> simp_all [foundidCounterBags]
  have hadj12_G₁ : G₁.Adj 1 2 := by
    rw [rewireGraph_adj_eq_of_not_active
      (fun h ↦ hnot_mid _ _ 1 h.1) (fun h ↦ hnot_mid _ _ 2 h.1)
      (fun h ↦ h12_not_right1 1 (Or.inl rfl) h.1) (fun h ↦ h12_not_right1 2 (Or.inr rfl) h.1)]
    simp [foundidCounterGraph]
  have hadj12_G' : G'.Adj 1 2 := by
    rw [rewireGraph_adj_eq_of_not_active
      (fun h ↦ hnot_mid _ _ 1 h.1) (fun h ↦ hnot_mid _ _ 2 h.1)
      (fun h ↦ h123_not_right2 1 (Or.inl rfl) h.1)
      (fun h ↦ h123_not_right2 2 (Or.inr (Or.inl rfl)) h.1)]
    exact hadj12_G₁
  have hadj32_G' : G'.Adj 3 2 := by
    rw [← hf1, ← hf2, f.map_adj_iff]
    exact hadj12_G'
  have hnot32_G₁ : ¬ G₁.Adj 3 2 := by
    have h2_not : (2 : Fin 5) ∉ rewireRightSet foundidCounterTerminals foundidCounterBags
        ⟨1, by omega⟩ := h12_not_right1 2 (Or.inr rfl)
    have h3_not_bags : (3 : Fin 5) ∉ foundidCounterBags ⟨0, by omega⟩ ∪
        foundidCounterBags ⟨1, by omega⟩ := by simp [foundidCounterBags]
    have hnot_G : ¬ foundidCounterGraph.Adj 3 2 := by simp [foundidCounterGraph]
    rintro ⟨_, ⟨hg, _⟩ | ha1 | ha2⟩
    · exact hnot_G hg
    · rcases ha1 with ⟨hm, _⟩ | ⟨_, _, v, hv, _, h3v⟩
      · exact hnot_mid _ _ 3 hm
      · fin_cases v <;> simp_all [foundidCounterBags, foundidCounterGraph]
    · rcases ha2 with ⟨hm, _⟩ | ⟨hr, _⟩
      · exact hnot_mid _ _ 2 hm
      · exact h2_not hr
  have hnot32_G' : ¬ G'.Adj 3 2 := by
    rw [rewireGraph_adj_eq_of_not_active
      (fun h ↦ hnot_mid _ _ 3 h.1) (fun h ↦ hnot_mid _ _ 2 h.1)
      (fun h ↦ h123_not_right2 3 (Or.inr (Or.inr rfl)) h.1)
      (fun h ↦ h123_not_right2 2 (Or.inr (Or.inl rfl)) h.1)]
    exact hnot32_G₁
  exact hnot32_G' hadj32_G'

/-- Core identical-ring theorem (repaired , `fopathwidth.tex:1369–1417`, in
general multi-rewire form): given a graph `H` that agrees with `rewireGraph G T X ρ p₁ q₁` around
`[s₁, s₁ + R]` and with `rewireGraph G T X ρ p₂ q₂` around `[s₂, s₂ + R]` (where `p_a = s_a + j₁`,
`q_a = s_a + j₂`, `j₁ + 2 * Δ ≤ j₂ + 1`, `j₂ < R`, `Δ ≤ R`, `s₁ + 4 * R < s₂`, and
`s₁ ≈_R s₂`), the two rings `(Y₁ ∪ X q₁) \ T` and `(Y₂ ∪ X q₂) \ T` are identical in `(H, T)`. -/
theorem areIdenticalSets_of_rewired_rings {V : Type*} {G H : _root_.SimpleGraph V} {k ℓ p : ℕ}
    {T : Fin k → V} {X : Fin ℓ → Set V} {ρ : V → Fin p} (hR : IsRankedPathDecomp G X ρ)
    {a₃ a₄ Δ R s₁ s₂ j₁ j₂ : ℕ} (ha₄ : a₄ < ℓ)
    (hΔ : ∀ w ∈ nonterminalSet T, (∃ j : Fin ℓ, a₃ ≤ j.val ∧ j.val ≤ a₄ ∧ w ∈ X j) →
      bagCount X w ≤ Δ)
    (hΔR : Δ ≤ R) (hs₁ : a₃ ≤ s₁) (hsep : s₁ + 4 * R < s₂) (hs₂ : s₂ + R ≤ a₄)
    (hiso : ApproxBlockL G T X ρ R s₁ s₂)
    (hj_lt : j₁ < j₂) (hj_sep : j₁ + 2 * Δ ≤ j₂ + 1) (hj₂ : j₂ < R)
    (hH₁ : ∀ x y : V, x ∈ rewireRingSet T X ⟨s₁ + j₁, by omega⟩ ⟨s₁ + j₂, by omega⟩ →
      (H.Adj x y ↔ (rewireGraph G T X ρ ⟨s₁ + j₁, by omega⟩ ⟨s₁ + j₂, by omega⟩).Adj x y))
    (hH₂ : ∀ x y : V, x ∈ rewireRingSet T X ⟨s₂ + j₁, by omega⟩ ⟨s₂ + j₂, by omega⟩ →
      (H.Adj x y ↔ (rewireGraph G T X ρ ⟨s₂ + j₁, by omega⟩ ⟨s₂ + j₂, by omega⟩).Adj x y)) :
    AreIdenticalSets H T
      (rewireRingSet T X ⟨s₁ + j₁, by omega⟩ ⟨s₁ + j₂, by omega⟩)
      (rewireRingSet T X ⟨s₂ + j₁, by omega⟩ ⟨s₂ + j₂, by omega⟩) := by
  classical
  let p₁ : Fin ℓ := ⟨s₁ + j₁, by omega⟩
  let q₁ : Fin ℓ := ⟨s₁ + j₂, by omega⟩
  let p₂ : Fin ℓ := ⟨s₂ + j₁, by omega⟩
  let q₂ : Fin ℓ := ⟨s₂ + j₂, by omega⟩
  have hp₁ : p₁.val = s₁ + j₁ := rfl; have hq₁ : q₁.val = s₁ + j₂ := rfl
  have hp₂ : p₂.val = s₂ + j₁ := rfl; have hq₂ : q₂.val = s₂ + j₂ := rfl
  let C₁ := rewireRingSet T X p₁ q₁
  let C₂ := rewireRingSet T X p₂ q₂
  have hPD := hR.isPathDecomp
  have hp₁q₁ : p₁ < q₁ := Fin.lt_def.mpr (by omega)
  have hp₂q₂ : p₂ < q₂ := Fin.lt_def.mpr (by omega)
  -- Helper: any non-terminal ring vertex is isolated from all non-terminals outside the ring.
  have hring_isolated {s : ℕ} (hsa3 : a₃ ≤ s) (hsa4 : s + R ≤ a₄) :
      let ps : Fin ℓ := ⟨s + j₁, by omega⟩
      let qs : Fin ℓ := ⟨s + j₂, by omega⟩
      Disjoint (X ps \ terminalSet T) (X qs \ terminalSet T) ∧
      (∀ u ∈ rewireRingSet T X ps qs, ∀ b : Fin ℓ, u ∈ X b →
        s + j₁ < b.val ∧ b.val < s + j₂ + Δ) ∧
      (∀ u ∈ rewireRingSet T X ps qs, ∀ w ∉ rewireRingSet T X ps qs,
        w ∉ terminalSet T → ¬ (rewireGraph G T X ρ ps qs).Adj u w) := by
    intro ps qs
    have hps : ps.val = s + j₁ := rfl; have hqs : qs.val = s + j₂ := rfl
    have hps_lt : ps < qs := Fin.lt_def.mpr (by omega)
    have hdisj : Disjoint (X ps \ terminalSet T) (X qs \ terminalSet T) := by
      rw [Set.disjoint_left]
      rintro u ⟨h1, huT⟩ ⟨h2, _⟩
      have hbc := hΔ u huT ⟨ps, by omega, by omega, h1⟩
      have hsp := span_le_bagCount hPD hps_lt.le h1 h2
      omega
    have hbounds : ∀ u ∈ rewireRingSet T X ps qs, ∀ b : Fin ℓ, u ∈ X b →
        s + j₁ < b.val ∧ b.val < s + j₂ + Δ := by
      intro u hu b hub
      rw [rewireRingSet_eq] at hu
      rcases hu with huM | hu2
      · have ⟨h1, h2⟩ := rewireMidSet_bounds hPD huM hub
        exact ⟨h1, by have : b.val < s + j₂ := h2; omega⟩
      · have hbc := hΔ u hu2.2 ⟨qs, by omega, by omega, hu2.1⟩
        have hlo : s + j₁ < b.val := by
          by_contra hle
          have := span_le_bagCount hPD (a := b) (b := qs) (Fin.le_def.mpr (by omega)) hub hu2.1
          omega
        have hhi : b.val < s + j₂ + Δ := by
          rcases le_or_gt qs b with hle | hgt
          · have := span_le_bagCount hPD hle hu2.1 hub; omega
          · have : b.val < s + j₂ := hgt; omega
        exact ⟨hlo, hhi⟩
    refine ⟨hdisj, hbounds, fun u hu w hw hwT hadj ↦ ?_⟩
    rw [rewireRingSet_eq] at hu hw
    rcases nonterminal_mem_regions hPD hps_lt hwT with hwL | hw1 | hwM | hw2 | hwR
    · rcases hu with huM | hu2
      · have hG := (rewireGraph_adj_eq_of_not_active
          (fun h ↦ h.2.elim hwL.2.1 (rewireLeftSet_notMem_ge hPD hps_lt.le hwL))
          (fun h ↦ huM.2.1 h.2)
          (fun h ↦ h.2.elim hwL.2.1 (rewireLeftSet_notMem_ge hPD hps_lt.le hwL))
          (fun h ↦ huM.2.1 h.2)).mp hadj
        have ⟨_, _, jw, hjw, hwj⟩ := hwL
        have ⟨_, _, ju, hju, _, huj⟩ := huM
        exact not_adj_of_separated_by_bag hPD hjw hju hwj hwL.2.1 huj
          (fun h ↦ huM.2.1 (Or.inl h)) hG.symm
      · have hu' : u ∉ rewireMidSet T X ps qs ∧ u ∉ rewireRightSet T X qs :=
          ⟨fun h ↦ h.2.1 (Or.inr hu2.1), fun h ↦ h.2.1 hu2.1⟩
        have hwMR : w ∉ rewireMidSet T X ps qs ∧ w ∉ rewireRightSet T X qs :=
          ⟨fun ⟨_, _, jc, hjc, _, hwc⟩ ↦ rewireLeftSet_notMem_ge hPD hjc.le hwL hwc,
           fun ⟨_, _, jc, hjc, hwc⟩ ↦ rewireLeftSet_notMem_ge hPD (hps_lt.trans hjc).le hwL hwc⟩
        have hG := (rewireGraph_adj_eq_of_not_active (fun h ↦ hu'.1 h.1) (fun h ↦ hwMR.1 h.1)
          (fun h ↦ hu'.2 h.1) (fun h ↦ hwMR.2 h.1)).mp hadj
        have ⟨_, _, jw, hjw, hwj⟩ := hwL
        exact not_adj_of_separated_by_bag hPD hjw hps_lt hwj hwL.2.1 hu2.1
          (fun h ↦ Set.disjoint_left.mp hdisj ⟨h, hu2.2⟩ hu2) hG.symm
    · rcases hu with huM | hu2
      · exact rewireGraph_adj_mid_s1 hPD hdisj huM hw1 hadj
      · have hu' : u ∉ rewireMidSet T X ps qs ∧ u ∉ rewireRightSet T X qs :=
          ⟨fun h ↦ h.2.1 (Or.inr hu2.1), fun h ↦ h.2.1 hu2.1⟩
        have hw' : w ∉ rewireMidSet T X ps qs ∧ w ∉ rewireRightSet T X qs :=
          ⟨fun h ↦ h.2.1 (Or.inl hw1.1), fun h ↦ rewireRightSet_notMem_le hPD hps_lt.le h hw1.1⟩
        have hG := (rewireGraph_adj_eq_of_not_active (fun h ↦ hu'.1 h.1) (fun h ↦ hw'.1 h.1)
          (fun h ↦ hu'.2 h.1) (fun h ↦ hw'.2 h.1)).mp hadj
        have ⟨c, huc, hwc⟩ := hPD.exists_bag_of_adj hG
        have hu_bc := hΔ u hu2.2 ⟨qs, by omega, by omega, hu2.1⟩
        have hw_bc := hΔ w hw1.2 ⟨ps, by omega, by omega, hw1.1⟩
        have hc_ge : ps ≤ c := Fin.le_def.mpr (by
          by_contra hlt
          have := span_le_bagCount hPD (a := c) (b := qs) (Fin.le_def.mpr (by omega)) huc hu2.1
          omega)
        have hc_le : c ≤ qs := Fin.le_def.mpr (by
          by_contra hgt
          have := span_le_bagCount hPD (a := ps) (b := c) (Fin.le_def.mpr (by omega)) hw1.1 hwc
          omega)
        have h1 := span_le_bagCount hPD hc_ge hw1.1 hwc
        have h2 := span_le_bagCount hPD hc_le huc hu2.1
        omega
    · exact hw (Or.inl hwM)
    · exact hw (Or.inr hw2)
    · rcases hu with huM | hu2
      · have hnw : w ∉ X ps ∪ X qs := fun h ↦
          h.elim (rewireRightSet_notMem_le hPD hps_lt.le hwR) hwR.2.1
        have hG := (rewireGraph_adj_eq_of_not_active (fun h ↦ hnw h.2) (fun h ↦ huM.2.1 h.2)
          (fun h ↦ hnw h.2) (fun h ↦ huM.2.1 h.2)).mp hadj
        have ⟨_, _, ju, _, hju, huj⟩ := huM
        have ⟨_, _, jw, hjw, hwj⟩ := hwR
        exact not_adj_of_separated_by_bag hPD hju hjw huj (fun h ↦ huM.2.1 (Or.inr h))
          hwj hwR.2.1 hG
      · exact rewireGraph_adj_right_s2 hPD hps_lt hdisj hwR hu2 hadj.symm
  have ⟨hdisj₁, hbounds₁, hisol₁⟩ := hring_isolated hs₁ (by omega)
  have ⟨hdisj₂, _, hisol₂⟩ := hring_isolated (by omega) hs₂
  have hC_disj : Disjoint C₁ C₂ := by
    rw [Set.disjoint_left]
    intro u hu1 hu2
    have ⟨j, huj⟩ := hPD.exists_mem_of_vertex u
    have h1 := (hbounds₁ u hu1 j huj).2
    have h2 : s₂ + j₁ < j.val := by
      rcases (rewireRingSet_eq T X p₂ q₂).subset hu2 with huM | hu2'
      · exact (rewireMidSet_bounds hPD huM huj).1
      · have hbc := hΔ u hu2'.2 ⟨q₂, by omega, by omega, hu2'.1⟩
        by_contra hle
        have := span_le_bagCount hPD (a := j) (b := q₂) (Fin.le_def.mpr (by omega)) huj hu2'.1
        omega
    omega
  have ⟨hp, fIso, hfIso, hfT⟩ := hiso
  let fStar := canonicalBlockMap X ρ hp
  let gStar := canonicalBlockMap X ρ hp.symm
  have hTfix (i : Fin k) : fStar (T i) = T i :=
    (hfIso (blockTerminals T X s₁ (s₁ + R) i)).symm.trans (congrArg Subtype.val (hfT i))
  have hf_adj {a b : V} (ha : a ∈ blockSubgraphSet T X s₁ (s₁ + R))
      (hb : b ∈ blockSubgraphSet T X s₁ (s₁ + R)) :
      G.Adj (fStar a) (fStar b) ↔ G.Adj a b := by
    have hm := @_root_.SimpleGraph.Iso.map_adj_iff _ _ _ _ fIso ⟨a, ha⟩ ⟨b, hb⟩
    change G.Adj (fIso ⟨a, ha⟩).val (fIso ⟨b, hb⟩).val ↔ G.Adj a b at hm
    rwa [hfIso, hfIso] at hm
  have hf_T_iff {u : V} (hu : u ∈ blockVertexSet X s₁ (s₁ + R)) :
      fStar u ∈ terminalSet T ↔ u ∈ terminalSet T := by
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ⟨i, hi ▸ (hTfix i).symm⟩⟩
    have heq : fIso ⟨u, Or.inr hu⟩ = fIso (blockTerminals T X s₁ (s₁ + R) i) :=
      Subtype.ext ((hfIso ⟨u, Or.inr hu⟩).trans (hi.symm.trans
        (congrArg Subtype.val (hfT i)).symm))
    exact ⟨i, (congrArg Subtype.val (fIso.injective heq)).symm⟩
  have hf_C₁ {u : V} (hu : u ∈ C₁) :
      fStar u ∈ C₂ ∧ gStar (fStar u) = u ∧ u ∈ blockVertexSet X s₁ (s₁ + R) ∧
      (u ∈ rewireMidSet T X p₁ q₁ → fStar u ∈ rewireMidSet T X p₂ q₂) ∧
      (u ∈ X q₁ \ terminalSet T → fStar u ∈ X q₂ \ terminalSet T) := by
    have hu_blk : u ∈ blockVertexSet X s₁ (s₁ + R) := by
      rcases ((rewireRingSet_eq T X p₁ q₁).subset hu) with ⟨_, _, j, h1, h2, huj⟩ | ⟨huq, _⟩
      · have : s₁ + j₁ < j.val := h1; have : j.val < s₁ + j₂ := h2
        exact ⟨j, by omega, by omega, huj⟩
      · exact ⟨q₁, by omega, by omega, huq⟩
    have hback' : gStar (fStar u) = u := (canonicalBlockMap_symm_apply hR hp hu_blk).2
    have hmid_map (hm : u ∈ rewireMidSet T X p₁ q₁) : fStar u ∈ rewireMidSet T X p₂ q₂ := by
      have ⟨huT, hnot, j, h1, h2, huj⟩ := hm
      have : s₁ + j₁ < j.val := h1; have : j.val < s₁ + j₂ := h2
      let d := j.val - s₁
      have hfm := (canonicalBlockMap_mem_bag_iff hR hp hu_blk (d := d) (by omega)).mpr
        (by convert huj using 2; ext; simp [d]; omega)
      have hnp2 : fStar u ∉ X p₂ := fun h ↦ hnot (Or.inl
        ((canonicalBlockMap_mem_bag_iff hR hp hu_blk (d := j₁) (by omega)).mp h))
      have hnq2 : fStar u ∉ X q₂ := fun h ↦ hnot (Or.inr
        ((canonicalBlockMap_mem_bag_iff hR hp hu_blk (d := j₂) (by omega)).mp h))
      exact ⟨fun h ↦ huT ((hf_T_iff hu_blk).mp h), fun h ↦ h.elim hnp2 hnq2,
        ⟨s₂ + d, by dsimp [d]; omega⟩, Fin.lt_def.mpr (by dsimp [d]; omega),
          Fin.lt_def.mpr (by dsimp [d]; omega), hfm⟩
    have hq_map (hq : u ∈ X q₁ \ terminalSet T) : fStar u ∈ X q₂ \ terminalSet T :=
      ⟨(canonicalBlockMap_mem_bag_iff hR hp hu_blk (d := j₂) (by omega)).mpr hq.1,
       fun h ↦ hq.2 ((hf_T_iff hu_blk).mp h)⟩
    have hfC₂ : fStar u ∈ C₂ :=
      (rewireRingSet_eq T X p₂ q₂).symm.subset
        (((rewireRingSet_eq T X p₁ q₁).subset hu).imp hmid_map hq_map)
    exact ⟨hfC₂, hback', hu_blk, hmid_map, hq_map⟩
  have hg_C₂ {w : V} (hw : w ∈ C₂) : gStar w ∈ C₁ ∧ fStar (gStar w) = w := by
    have hw_blk : w ∈ blockVertexSet X s₂ (s₂ + R) := by
      rcases ((rewireRingSet_eq T X p₂ q₂).subset hw) with ⟨_, _, j, h1, h2, hwj⟩ | ⟨hwq, _⟩
      · have : s₂ + j₁ < j.val := h1; have : j.val < s₂ + j₂ := h2
        exact ⟨j, by omega, by omega, hwj⟩
      · exact ⟨q₂, by omega, by omega, hwq⟩
    obtain ⟨hg_blk, hback0⟩ := canonicalBlockMap_symm_apply hR hp.symm hw_blk
    have hback : fStar (gStar w) = w := hback0
    have hgT : gStar w ∉ terminalSet T := fun h ↦ hw.2 (hback ▸ (hf_T_iff hg_blk).mpr h)
    refine ⟨?_, hback⟩
    have hw' := (rewireRingSet_eq T X p₂ q₂).subset hw
    change gStar w ∈ rewireRingSet T X p₁ q₁; rw [rewireRingSet_eq]; clear hw; rename' hw' => hw
    rcases hw with ⟨_, hnot, j, h1, h2, hwj⟩ | ⟨hwq, _⟩
    · have : s₂ + j₁ < j.val := h1; have : j.val < s₂ + j₂ := h2
      let d := j.val - s₂
      have hwj' : w ∈ X ⟨s₂ + d, by dsimp [d]; omega⟩ := by
        convert hwj using 2; ext; dsimp [d]; omega
      have hgm := (canonicalBlockMap_mem_bag_iff hR hp hg_blk (d := d) (by omega)).mp
        (hback.symm ▸ hwj')
      have hnp1 : gStar w ∉ X p₁ := fun h ↦ hnot (Or.inl <| hback ▸
        (canonicalBlockMap_mem_bag_iff hR hp hg_blk (d := j₁) (by omega)).mpr h)
      have hnq1 : gStar w ∉ X q₁ := fun h ↦ hnot (Or.inr <| hback ▸
        (canonicalBlockMap_mem_bag_iff hR hp hg_blk (d := j₂) (by omega)).mpr h)
      exact Or.inl ⟨hgT, fun h ↦ h.elim hnp1 hnq1, ⟨s₁ + d, by dsimp [d]; omega⟩,
        Fin.lt_def.mpr (by dsimp [d]; omega), Fin.lt_def.mpr (by dsimp [d]; omega), hgm⟩
    · exact Or.inr ⟨(canonicalBlockMap_mem_bag_iff hR hp hg_blk (d := j₂) (by omega)).mp
        (hback ▸ hwq), hgT⟩
  have hadj_C₁_C₂ {a b : V} (ha : a ∈ C₁) (hb : b ∈ C₁) :
      H.Adj (fStar a) (fStar b) ↔ H.Adj a b := by
    have hfa := hf_C₁ ha; have hfb := hf_C₁ hb
    rw [hH₂ _ _ hfa.1, hH₁ _ _ ha]
    rcases ((rewireRingSet_eq T X p₁ q₁).subset ha) with haM | ha2 <;>
      rcases ((rewireRingSet_eq T X p₁ q₁).subset hb) with hbM | hb2
    · rw [rewireGraph_adj_eq_of_not_active
          (fun h ↦ (hfb.2.2.2.1 hbM).2.1 h.2) (fun h ↦ (hfa.2.2.2.1 haM).2.1 h.2)
          (fun h ↦ (hfb.2.2.2.1 hbM).2.1 h.2) (fun h ↦ (hfa.2.2.2.1 haM).2.1 h.2),
        rewireGraph_adj_eq_of_not_active (fun h ↦ hbM.2.1 h.2) (fun h ↦ haM.2.1 h.2)
          (fun h ↦ hbM.2.1 h.2) (fun h ↦ haM.2.1 h.2)]
      exact hf_adj (Or.inr hfa.2.2.1) (Or.inr hfb.2.2.1)
    · rw [rewireGraph_adj_mid_s2 hPD hp₂q₂ hdisj₂ (hfa.2.2.2.1 haM) (hfb.2.2.2.2 hb2),
        rewireGraph_adj_mid_s2 hPD hp₁q₁ hdisj₁ haM hb2,
        hf_adj (Or.inr hfa.2.2.1) (Or.inr hfb.2.2.1)]
      have hρb : ρ (fStar b) = ρ b :=
        (canonicalBlockMap_mem_and_rank hR hp (d := j₂) (by omega) hb2.1).2
      refine or_congr_right ⟨fun ⟨v', hv', hρ', ha'⟩ ↦ ?_, fun ⟨v, hv, hρv, ha'⟩ ↦ ?_⟩
      · have hv'_blk : v' ∈ blockVertexSet X s₂ (s₂ + R) := ⟨p₂, by omega, by omega, hv'.1⟩
        obtain ⟨hgm, hgρ⟩ := canonicalBlockMap_mem_and_rank hR hp.symm (d := j₁) (by omega) hv'.1
        obtain ⟨hg_blk, hback⟩ := canonicalBlockMap_symm_apply hR hp.symm hv'_blk
        have hgT : gStar v' ∉ terminalSet T := fun h ↦ hv'.2 (hback ▸ (hf_T_iff hg_blk).mpr h)
        refine ⟨gStar v', ⟨hgm, hgT⟩, hgρ.trans (hρ'.trans hρb), ?_⟩
        exact (hf_adj (Or.inr hfa.2.2.1) (Or.inr hg_blk)).mp (by exact (show fStar (gStar v') =
          v' from hback).symm ▸ ha')
      · have hv_blk : v ∈ blockVertexSet X s₁ (s₁ + R) := ⟨p₁, by omega, by omega, hv.1⟩
        obtain ⟨hfm, hfρ⟩ := canonicalBlockMap_mem_and_rank hR hp (d := j₁) (by omega) hv.1
        have hfT' : fStar v ∉ terminalSet T := fun h ↦ hv.2 ((hf_T_iff hv_blk).mp h)
        exact ⟨fStar v, ⟨hfm, hfT'⟩, hfρ.trans (hρv.trans hρb.symm),
          (hf_adj (Or.inr hfa.2.2.1) (Or.inr hv_blk)).mpr ha'⟩
    · rw [(rewireGraph G T X ρ p₂ q₂).adj_comm,
        rewireGraph_adj_mid_s2 hPD hp₂q₂ hdisj₂ (hfb.2.2.2.1 hbM) (hfa.2.2.2.2 ha2),
        (rewireGraph G T X ρ p₁ q₁).adj_comm,
        rewireGraph_adj_mid_s2 hPD hp₁q₁ hdisj₁ hbM ha2,
        hf_adj (Or.inr hfb.2.2.1) (Or.inr hfa.2.2.1)]
      have hρa : ρ (fStar a) = ρ a :=
        (canonicalBlockMap_mem_and_rank hR hp (d := j₂) (by omega) ha2.1).2
      refine or_congr_right ⟨fun ⟨v', hv', hρ', ha'⟩ ↦ ?_, fun ⟨v, hv, hρv, ha'⟩ ↦ ?_⟩
      · have hv'_blk : v' ∈ blockVertexSet X s₂ (s₂ + R) := ⟨p₂, by omega, by omega, hv'.1⟩
        obtain ⟨hgm, hgρ⟩ := canonicalBlockMap_mem_and_rank hR hp.symm (d := j₁) (by omega) hv'.1
        obtain ⟨hg_blk, hback⟩ := canonicalBlockMap_symm_apply hR hp.symm hv'_blk
        have hgT : gStar v' ∉ terminalSet T := fun h ↦ hv'.2 (hback ▸ (hf_T_iff hg_blk).mpr h)
        exact ⟨gStar v', ⟨hgm, hgT⟩, hgρ.trans (hρ'.trans hρa),
          (hf_adj (Or.inr hfb.2.2.1) (Or.inr hg_blk)).mp (by exact (show fStar (gStar v') =
            v' from hback).symm ▸ ha')⟩
      · have hv_blk : v ∈ blockVertexSet X s₁ (s₁ + R) := ⟨p₁, by omega, by omega, hv.1⟩
        obtain ⟨hfm, hfρ⟩ := canonicalBlockMap_mem_and_rank hR hp (d := j₁) (by omega) hv.1
        have hfT' : fStar v ∉ terminalSet T := fun h ↦ hv.2 ((hf_T_iff hv_blk).mp h)
        exact ⟨fStar v, ⟨hfm, hfT'⟩, hfρ.trans (hρv.trans hρa.symm),
          (hf_adj (Or.inr hfb.2.2.1) (Or.inr hv_blk)).mpr ha'⟩
    · have ha' : a ∉ rewireMidSet T X p₁ q₁ ∧ a ∉ rewireRightSet T X q₁ :=
        ⟨fun h ↦ h.2.1 (Or.inr ha2.1), fun h ↦ h.2.1 ha2.1⟩
      have hb' : b ∉ rewireMidSet T X p₁ q₁ ∧ b ∉ rewireRightSet T X q₁ :=
        ⟨fun h ↦ h.2.1 (Or.inr hb2.1), fun h ↦ h.2.1 hb2.1⟩
      have hfa' : fStar a ∉ rewireMidSet T X p₂ q₂ ∧ fStar a ∉ rewireRightSet T X q₂ :=
        ⟨fun h ↦ h.2.1 (Or.inr (hfa.2.2.2.2 ha2).1), fun h ↦ h.2.1 (hfa.2.2.2.2 ha2).1⟩
      have hfb' : fStar b ∉ rewireMidSet T X p₂ q₂ ∧ fStar b ∉ rewireRightSet T X q₂ :=
        ⟨fun h ↦ h.2.1 (Or.inr (hfb.2.2.2.2 hb2).1), fun h ↦ h.2.1 (hfb.2.2.2.2 hb2).1⟩
      rw [rewireGraph_adj_eq_of_not_active (fun h ↦ hfa'.1 h.1) (fun h ↦ hfb'.1 h.1)
          (fun h ↦ hfa'.2 h.1) (fun h ↦ hfb'.2 h.1),
        rewireGraph_adj_eq_of_not_active (fun h ↦ ha'.1 h.1) (fun h ↦ hb'.1 h.1)
          (fun h ↦ ha'.2 h.1) (fun h ↦ hb'.2 h.1)]
      exact hf_adj (Or.inr hfa.2.2.1) (Or.inr hfb.2.2.1)
  have hadj_C₁_ext {a e : V} (ha : a ∈ C₁) (he : e ∉ C₁ ∪ C₂) :
      H.Adj (fStar a) e ↔ H.Adj a e := by
    have hfa := hf_C₁ ha
    rw [hH₂ _ _ hfa.1, hH₁ _ _ ha]
    by_cases heT : e ∈ terminalSet T
    · rcases heT with ⟨i, rfl⟩
      have hnd1a : ¬ rewireDelDir G T X p₁ q₁ a (T i) := by
        rintro (⟨_, h, _⟩ | ⟨_, h, _⟩) <;> exact h.2 ⟨i, rfl⟩
      have hnd2a : ¬ rewireDelDir G T X p₁ q₁ (T i) a := by
        rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h.1 ⟨i, rfl⟩
      have hna2a : ¬ rewireAddDir G T X ρ p₁ q₁ (T i) a := by
        rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h.1 ⟨i, rfl⟩
      have hnd1b : ¬ rewireDelDir G T X p₂ q₂ (fStar a) (T i) := by
        rintro (⟨_, h, _⟩ | ⟨_, h, _⟩) <;> exact h.2 ⟨i, rfl⟩
      have hnd2b : ¬ rewireDelDir G T X p₂ q₂ (T i) (fStar a) := by
        rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h.1 ⟨i, rfl⟩
      have hna2b : ¬ rewireAddDir G T X ρ p₂ q₂ (T i) (fStar a) := by
        rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h.1 ⟨i, rfl⟩
      have hne1 : a ≠ T i := fun h ↦ ha.2 (h ▸ ⟨i, rfl⟩)
      have hne2 : fStar a ≠ T i := fun h ↦ hfa.1.2 (h ▸ ⟨i, rfl⟩)
      have hnaR1 : a ∉ rewireRightSet T X q₁ := fun hr ↦
        ((rewireRingSet_eq T X p₁ q₁).subset ha).elim
          (fun ⟨_, _, j, _, hj2, haj⟩ ↦ rewireRightSet_notMem_le hPD hj2.le hr haj)
          (fun ⟨hq, _⟩ ↦ hr.2.1 hq)
      have hnaR2 : fStar a ∉ rewireRightSet T X q₂ := fun hr ↦
        ((rewireRingSet_eq T X p₂ q₂).subset hfa.1).elim
          (fun ⟨_, _, j, _, hj2, haj⟩ ↦ rewireRightSet_notMem_le hPD hj2.le hr haj)
          (fun ⟨hq, _⟩ ↦ hr.2.1 hq)
      change (rewireGraph G T X ρ p₂ q₂).Adj (fStar a) (T i) ↔
        (rewireGraph G T X ρ p₁ q₁).Adj a (T i)
      simp only [rewireGraph_adj, ne_eq, hne1, hne2, not_false_eq_true, true_and, hnd1a, hnd2a,
        hna2a, hnd1b, hnd2b, hna2b, and_true, or_false]
      simp only [rewireAddDir_iff, hnaR1, hnaR2, false_and, or_false]
      have hG_eq : G.Adj (fStar a) (T i) ↔ G.Adj a (T i) := by
        have h0 := hf_adj (Or.inr hfa.2.2.1) (Or.inl ⟨i, rfl⟩)
        change G.Adj (fStar a) (fStar (T i)) ↔ G.Adj a (T i) at h0
        rwa [hTfix i] at h0
      refine or_congr hG_eq ?_
      have hmid_iff : fStar a ∈ rewireMidSet T X p₂ q₂ ↔ a ∈ rewireMidSet T X p₁ q₁ :=
        ⟨fun hm ↦ ((rewireRingSet_eq T X p₁ q₁).subset ha).resolve_right fun hq ↦
          hm.2.1 (Or.inr (hfa.2.2.2.2 hq).1), hfa.2.2.2.1⟩
      have hTi_q : T i ∈ X q₂ ↔ T i ∈ X q₁ := by
        constructor
        · intro h2
          have hblk2 : T i ∈ blockVertexSet X s₂ (s₂ + R) := ⟨q₂, by omega, by omega, h2⟩
          have hblk1 : T i ∈ blockVertexSet X s₁ (s₁ + R) :=
            ((IsBlockIsomorphic.terminal_mem_iff hR ⟨hp, fIso, hfIso, hfT⟩) i).mpr hblk2
          exact (canonicalBlockMap_mem_bag_iff hR hp hblk1 (d := j₂) (by omega)).mp
            ((hTfix i).symm ▸ h2)
        · intro h1
          have hblk1 : T i ∈ blockVertexSet X s₁ (s₁ + R) := ⟨q₁, by omega, by omega, h1⟩
          have hfm := (canonicalBlockMap_mem_bag_iff hR hp hblk1 (d := j₂) (by omega)).mpr h1
          exact (hTfix i) ▸ hfm
      refine and_congr hmid_iff (and_congr hTi_q ⟨fun ⟨v', hv', hρ', ha'⟩ ↦ ?_,
        fun ⟨v, hv, hρv, ha'⟩ ↦ ?_⟩)
      · have hv'_blk : v' ∈ blockVertexSet X s₂ (s₂ + R) := ⟨p₂, by omega, by omega, hv'.1⟩
        obtain ⟨hgm, hgρ⟩ := canonicalBlockMap_mem_and_rank hR hp.symm (d := j₁) (by omega) hv'.1
        obtain ⟨hg_blk, hback⟩ := canonicalBlockMap_symm_apply hR hp.symm hv'_blk
        exact ⟨gStar v', ⟨hgm, fun h ↦ hv'.2 (hback ▸ (hf_T_iff hg_blk).mpr h)⟩,
          hgρ.trans hρ',
            (hf_adj (Or.inr hfa.2.2.1) (Or.inr hg_blk)).mp (by exact (show fStar (gStar v') =
              v' from hback).symm ▸ ha')⟩
      · have hv_blk : v ∈ blockVertexSet X s₁ (s₁ + R) := ⟨p₁, by omega, by omega, hv.1⟩
        obtain ⟨hfm, hfρ⟩ := canonicalBlockMap_mem_and_rank hR hp (d := j₁) (by omega) hv.1
        exact ⟨fStar v, ⟨hfm, fun h ↦ hv.2 ((hf_T_iff hv_blk).mp h)⟩,
          hfρ.trans hρv, (hf_adj (Or.inr hfa.2.2.1) (Or.inr hv_blk)).mpr ha'⟩
    · exact iff_of_false (hisol₂ (fStar a) hfa.1 e (fun h ↦ he (Or.inr h)) heT)
        (hisol₁ a ha e (fun h ↦ he (Or.inl h)) heT)
  -- Assemble the involutive-style swap automorphism `swap : H ≃g H`!
  let swap (x : V) : V :=
    if x ∈ C₁ then fStar x else if x ∈ C₂ then gStar x else x
  have hswap_inv (x : V) : swap (swap x) = x := by
    by_cases h1 : x ∈ C₁
    · have hf := hf_C₁ h1
      have hnot1 : fStar x ∉ C₁ := Set.disjoint_right.mp hC_disj hf.1
      simp [swap, h1, hnot1, hf.1, hf.2.1]
    · by_cases h2 : x ∈ C₂
      · have hg := hg_C₂ h2
        simp [swap, h1, h2, hg.1, hg.2]
      · simp [swap, h1, h2]
  let auto : H ≃g H :=
    { toFun := swap, invFun := swap
      left_inv := hswap_inv, right_inv := hswap_inv
      map_rel_iff' := fun {x y} ↦ by
        change H.Adj (swap x) (swap y) ↔ H.Adj x y
        by_cases hx1 : x ∈ C₁
        · by_cases hy1 : y ∈ C₁
          · simpa only [swap, hx1, ↓reduceIte, hy1] using hadj_C₁_C₂ hx1 hy1
          by_cases hy2 : y ∈ C₂
          · have hgy := hg_C₂ hy2
            have hfx := hf_C₁ hx1
            have hx_not2 : x ∉ C₂ := Set.disjoint_left.mp hC_disj hx1
            have hfx_not1 : fStar x ∉ C₁ := Set.disjoint_right.mp hC_disj hfx.1
            have hgy_not2 : gStar y ∉ C₂ := Set.disjoint_left.mp hC_disj hgy.1
            simp only [swap, hx1, ↓reduceIte, hy1, hy2]
            have hno_lhs : ¬ H.Adj (fStar x) (gStar y) := by
              rw [hH₂ _ _ hfx.1]
              exact hisol₂ _ hfx.1 _ hgy_not2 hgy.1.2
            have hno_rhs : ¬ H.Adj x y := by
              rw [hH₁ _ _ hx1]
              exact hisol₁ _ hx1 _ hy1 hy2.2
            exact iff_of_false hno_lhs hno_rhs
          · simpa only [swap, hx1, ↓reduceIte, hy1, hy2] using
              hadj_C₁_ext hx1 (fun h ↦ h.elim hy1 hy2)
        · by_cases hx2 : x ∈ C₂
          · have hgx := hg_C₂ hx2
            have hgx_not2 : gStar x ∉ C₂ := Set.disjoint_left.mp hC_disj hgx.1
            by_cases hy1 : y ∈ C₁
            · have hfy := hf_C₁ hy1
              simp only [swap, hx1, ↓reduceIte, hx2, hy1]
              have hno_lhs : ¬ H.Adj (gStar x) (fStar y) := by
                rw [hH₁ _ _ hgx.1]; exact hisol₁ _ hgx.1 _
                  (Set.disjoint_right.mp hC_disj hfy.1) hfy.1.2
              have hno_rhs : ¬ H.Adj x y := by
                rw [hH₂ _ _ hx2]; exact hisol₂ _ hx2 _
                  (Set.disjoint_left.mp hC_disj hy1) hy1.2
              exact iff_of_false hno_lhs hno_rhs
            by_cases hy2 : y ∈ C₂
            · have hgy := hg_C₂ hy2
              simp only [swap, hx1, ↓reduceIte, hx2, hy1, hy2]
              have := (hadj_C₁_C₂ hgx.1 hgy.1).symm
              rwa [hgx.2, hgy.2] at this
            · simp only [swap, hx1, ↓reduceIte, hx2, hy1, hy2]
              have := (hadj_C₁_ext hgx.1 (fun h ↦ h.elim hy1 hy2)).symm
              rwa [hgx.2] at this
          · by_cases hy1 : y ∈ C₁
            · simp only [swap, hx1, ↓reduceIte, hx2, hy1]
              rw [H.adj_comm, H.adj_comm x]
              exact hadj_C₁_ext hy1 fun h ↦ h.elim hx1 hx2
            by_cases hy2 : y ∈ C₂
            · have hgy := hg_C₂ hy2
              simp only [swap, hx1, ↓reduceIte, hx2, hy1, hy2]
              rw [H.adj_comm, H.adj_comm x]
              have := (hadj_C₁_ext hgy.1 fun h ↦ h.elim hx1 hx2).symm
              rwa [hgy.2] at this
            · simp [swap, hx1, hx2, hy1, hy2] }
  refine ⟨hC_disj, auto, fun i ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hn1 : T i ∉ C₁ := fun h ↦ h.2 ⟨i, rfl⟩
    have hn2 : T i ∉ C₂ := fun h ↦ h.2 ⟨i, rfl⟩
    simp [auto, swap, hn1, hn2]
  · change (if x ∈ C₁ then fStar x else if x ∈ C₂ then gStar x else x) ∈ C₂
    rw [ite_eq_left hx]; exact (hf_C₁ hx).1
  · have hn1 : x ∉ C₁ := Set.disjoint_right.mp hC_disj hx
    change (if x ∈ C₁ then fStar x else if x ∈ C₂ then gStar x else x) ∈ C₁
    rw [ite_eq_right hn1, ite_eq_left hx]; exact (hg_C₂ hx).1
  · have hn1 : x ∉ C₁ := fun h ↦ hx (Or.inl h)
    have hn2 : x ∉ C₂ := fun h ↦ hx (Or.inr h)
    simp [auto, swap, hn1, hn2]

/-- **Lemma (repaired , `fopathwidth.tex:1369–1381`)**: Let `(G, T)` be a
`k`-terminal graph with ranked path decomposition `(X, ρ)` in which every non-terminal appears in
at most `Δ ≤ R` bags (`1 ≤ R`), let `s₁ + 4 * R < s₂` with `s₂ + R < ℓ` and `s₁ ≈_R s₂`, and let
`j₁ < j₂ ≤ R - 1` satisfy the sharp cut-separation condition `j₁ + 2 * Δ ≤ j₂ + 1` (which reduces
to bare `j₁ < j₂` when `Δ ≤ 1`). Then after applying the rewiring operation on `(s₁ + j₁, s₁ + j₂)`
and `(s₂ + j₁, s₂ + j₂)`, the two ring sets `(Y₁ ∪ X (s₁ + j₂)) \ T` and `(Y₂ ∪ X (s₂ + j₂)) \ T`
are identical in the sense of . -/
theorem areIdenticalSets_of_double_rewire {V : Type*} {G : _root_.SimpleGraph V} {k ℓ p : ℕ}
    {T : Fin k → V} {X : Fin ℓ → Set V} {ρ : V → Fin p} (hR : IsRankedPathDecomp G X ρ)
    {Δ R s₁ s₂ j₁ j₂ : ℕ} (hR_pos : 1 ≤ R)
    (hΔ : ∀ w ∈ nonterminalSet T, bagCount X w ≤ Δ) (hΔR : Δ ≤ R)
    (hsep : s₁ + 4 * R < s₂) (hs₂ : s₂ + R < ℓ)
    (hiso : ApproxBlockL G T X ρ R s₁ s₂)
    (hj_lt : j₁ < j₂) (hj_sep : j₁ + 2 * Δ ≤ j₂ + 1) (hj₂ : j₂ ≤ R - 1) :
    let G₁ := rewireGraph G T X ρ ⟨s₁ + j₁, by omega⟩ ⟨s₁ + j₂, by omega⟩
    let G' := rewireGraph G₁ T X ρ ⟨s₂ + j₁, by omega⟩ ⟨s₂ + j₂, by omega⟩
    AreIdenticalSets G' T
      (rewireRingSet T X ⟨s₁ + j₁, by omega⟩ ⟨s₁ + j₂, by omega⟩)
      (rewireRingSet T X ⟨s₂ + j₁, by omega⟩ ⟨s₂ + j₂, by omega⟩) := by
  have hPD := hR.isPathDecomp
  let p₁ : Fin ℓ := ⟨s₁ + j₁, by omega⟩
  let q₁ : Fin ℓ := ⟨s₁ + j₂, by omega⟩
  let p₂ : Fin ℓ := ⟨s₂ + j₁, by omega⟩
  let q₂ : Fin ℓ := ⟨s₂ + j₂, by omega⟩
  have hp₁ : p₁.val = s₁ + j₁ := rfl; have hq₁ : q₁.val = s₁ + j₂ := rfl
  have hp₂ : p₂.val = s₂ + j₁ := rfl; have hq₂ : q₂.val = s₂ + j₂ := rfl
  let G₁ := rewireGraph G T X ρ p₁ q₁
  refine areIdenticalSets_of_rewired_rings hR (a₃ := 0) (a₄ := ℓ - 1) (by omega)
    (fun w hw _ ↦ hΔ w hw) hΔR (Nat.zero_le _) hsep
    (by omega) hiso hj_lt hj_sep (by omega) (fun x y hx ↦ ?_) (fun x y hx ↦ ?_)
  · -- `x ∈ C₁`: bags of `x` are `< s₁ + 2R < s₂ - 2R ≤ p₂ - 2Δ`, untouched by `(p₂, q₂)`!
    have hx_bags : ∀ c : Fin ℓ, x ∈ X c → c.val < s₁ + 2 * R := fun c hxc ↦ by
      rcases ((rewireRingSet_eq T X p₁ q₁).subset hx) with hxM | hx2
      · have := (rewireMidSet_bounds hPD hxM hxc).2; change c.val < s₁ + j₂ at this; omega
      · have hbc := hΔ x hx2.2
        rcases le_or_gt q₁ c with hle | hgt
        · have := span_le_bagCount hPD hle hx2.1 hxc; omega
        · have : c.val < s₁ + j₂ := hgt; omega
    have hxn2 : x ∉ X p₂ ∪ X q₂ := fun h ↦
      h.elim (fun hp ↦ by have := hx_bags p₂ hp; omega)
        (fun hq ↦ by have := hx_bags q₂ hq; omega)
    have hno_G₁_cut {w : V} {sc : Fin ℓ} (hsc : s₂ ≤ sc.val) (hw : w ∈ X sc \ terminalSet T) :
        ¬ G₁.Adj x w := fun hxw ↦ by
      have hGxw : G.Adj x w := by
        rw [G₁.adj_comm] at hxw
        have hnw1 : w ∉ X p₁ ∪ X q₁ := fun h ↦ by
          have hbc := hΔ w hw.2
          rcases h with h1 | h1
          · have := span_le_bagCount hPD (a := p₁) (b := sc) (Fin.le_def.mpr (by omega)) h1 hw.1
            omega
          · have := span_le_bagCount hPD (a := q₁) (b := sc) (Fin.le_def.mpr (by omega)) h1 hw.1
            omega
        have hno_w1 {z : V} {sz : Fin ℓ} (hsz : sz.val < s₁ + R) (hz : z ∈ X sz \ terminalSet T) :
            ¬ G.Adj w z := fun hwz ↦ by
          have ⟨c, hwc, hzc⟩ := hPD.exists_bag_of_adj hwz
          have hbcw := hΔ w hw.2; have hbcz := hΔ z hz.2
          have hc1 : sz.val < c.val + Δ ∧ c.val < sz.val + Δ := by
            constructor
            · rcases le_or_gt c sz with h | h
              · have := span_le_bagCount hPD h hzc hz.1; omega
              · have : sz.val < c.val := h; omega
            · rcases le_or_gt sz c with h | h
              · have := span_le_bagCount hPD h hz.1 hzc; omega
              · have : c.val < sz.val := h; omega
          have := span_le_bagCount hPD (a := c) (b := sc) (Fin.le_def.mpr (by omega)) hwc hw.1
          omega
        rcases hxw.2 with ⟨hg, _⟩ | ha1 | ha2
        · exact hg.symm
        · rcases ha1 with ⟨_, _, z, hz, _, hwz⟩ | ⟨_, _, z, hz, _, hwz⟩
          · exact absurd hwz (hno_w1 (by omega) hz)
          · exact absurd hwz (hno_w1 (by omega) hz)
        · exact absurd ha2 (fun h ↦ h.elim (fun ⟨_, h, _⟩ ↦ hnw1 (Or.inr h)) (fun ⟨_, h,
          _⟩ ↦ hnw1 (Or.inl h)))
      have ⟨c, hxc, hwc⟩ := hPD.exists_bag_of_adj hGxw
      have := hx_bags c hxc
      have hbcw := hΔ w hw.2
      have := span_le_bagCount hPD (a := c) (b := sc) (Fin.le_def.mpr (by omega)) hwc hw.1
      omega
    have hnd1 : ¬ rewireDelDir G₁ T X p₂ q₂ x y := by
      rintro (⟨_, h, ha⟩ | ⟨_, h, ha⟩)
      · exact hno_G₁_cut (by omega) h ha
      · exact hno_G₁_cut (by omega) h ha
    have hnd2 : ¬ rewireDelDir G₁ T X p₂ q₂ y x := by
      exact fun h ↦ h.elim (fun ⟨_, h, _⟩ ↦ hxn2 (Or.inl h.1)) (fun ⟨_, h, _⟩ ↦ hxn2 (Or.inr h.1))
    have hna1 : ¬ rewireAddDir G₁ T X ρ p₂ q₂ x y := by
      rintro (⟨_, _, w, hw, _, ha⟩ | ⟨_, _, w, hw, _, ha⟩)
      · exact hno_G₁_cut (by omega) hw ha
      · exact hno_G₁_cut (by omega) hw ha
    have hna2 : ¬ rewireAddDir G₁ T X ρ p₂ q₂ y x := by
      exact fun h ↦ h.elim (fun ⟨_, h, _⟩ ↦ hxn2 (Or.inr h)) (fun ⟨_, h, _⟩ ↦ hxn2 (Or.inl h))
    change (rewireGraph G₁ T X ρ p₂ q₂).Adj x y ↔ G₁.Adj x y
    simp only [rewireGraph_adj, hnd1, hnd2, hna1, hna2, not_false_eq_true, and_true, or_false]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne, h⟩⟩
  · -- `x ∈ C₂`: all edges incident to `(X p₂ ∪ X q₂) \ T` and `C₂` agree between `G₁` and `G`!
    have hfar_eq {u z : V} (huT : u ∉ terminalSet T) {ju : Fin ℓ}
        (hju : s₁ + 3 * R ≤ ju.val) (huj : u ∈ X ju) : G₁.Adj u z ↔ G.Adj u z := by
      have hun1 : u ∉ X p₁ ∪ X q₁ := fun h ↦ by
        have hbcu := hΔ u huT
        rcases h with h1 | h1
        · have := span_le_bagCount hPD (a := p₁) (b := ju) (Fin.le_def.mpr (by omega)) h1 huj; omega
        · have := span_le_bagCount hPD (a := q₁) (b := ju) (Fin.le_def.mpr (by omega)) h1 huj; omega
      have hno1 {w : V} {sw : Fin ℓ} (hsw : sw.val < s₁ + R) (hw : w ∈ X sw \ terminalSet T) :
          ¬ G.Adj u w := fun huw ↦ by
        have ⟨c, huc, hwc⟩ := hPD.exists_bag_of_adj huw
        have hbcu := hΔ u huT; have hbcw := hΔ w hw.2
        have hc_hi : c.val < sw.val + Δ := by
          rcases le_or_gt sw c with h | h
          · have := span_le_bagCount hPD h hw.1 hwc; omega
          · have : c.val < sw.val := h; omega
        have := span_le_bagCount hPD (a := c) (b := ju) (Fin.le_def.mpr (by omega)) huc huj
        omega
      have hnd1 : ¬ rewireDelDir G T X p₁ q₁ u z := by
        rintro (⟨_, h, ha⟩ | ⟨_, h, ha⟩)
        · exact hno1 (by omega) h ha
        · exact hno1 (by omega) h ha
      have hnd2 : ¬ rewireDelDir G T X p₁ q₁ z u := by
        exact fun h ↦ h.elim (fun ⟨_, h, _⟩ ↦ hun1 (Or.inl h.1)) (fun ⟨_, h, _⟩ ↦ hun1 (Or.inr h.1))
      have hna1 : ¬ rewireAddDir G T X ρ p₁ q₁ u z := by
        rintro (⟨_, _, w, hw, _, ha⟩ | ⟨_, _, w, hw, _, ha⟩)
        · exact hno1 (by omega) hw ha
        · exact hno1 (by omega) hw ha
      have hna2 : ¬ rewireAddDir G T X ρ p₁ q₁ z u := by
        exact fun h ↦ h.elim (fun ⟨_, h, _⟩ ↦ hun1 (Or.inr h)) (fun ⟨_, h, _⟩ ↦ hun1 (Or.inl h))
      simp only [G₁, rewireGraph_adj, hnd1, hnd2, hna1, hna2, not_false_eq_true, and_true, or_false]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne, h⟩⟩
    have hcut_eq {u v : V} (hv : v ∈ (X p₂ ∪ X q₂) \ terminalSet T) :
        G₁.Adj u v ↔ G.Adj u v := by
      rw [G₁.adj_comm, G.adj_comm]
      rcases hv.1 with h1 | h2
      · exact hfar_eq hv.2 (ju := p₂) (by omega) h1
      · exact hfar_eq hv.2 (ju := q₂) (by omega) h2
    have hdel_eq (a b : V) : rewireDelDir G₁ T X p₂ q₂ a b ↔ rewireDelDir G T X p₂ q₂ a b := by
      simp only [rewireDelDir_iff]
      exact or_congr
        (and_congr_right fun _ ↦ and_congr_right fun hb ↦ hcut_eq ⟨Or.inl hb.1, hb.2⟩)
        (and_congr_right fun _ ↦ and_congr_right fun hb ↦ hcut_eq ⟨Or.inr hb.1, hb.2⟩)
    have hadd_eq (a b : V) :
        rewireAddDir G₁ T X ρ p₂ q₂ a b ↔ rewireAddDir G T X ρ p₂ q₂ a b := by
      simp only [rewireAddDir_iff]
      exact or_congr
        (and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun v ↦
          and_congr_right fun hv ↦ and_congr_right fun _ ↦ hcut_eq ⟨Or.inl hv.1, hv.2⟩)
        (and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun v ↦
          and_congr_right fun hv ↦ and_congr_right fun _ ↦ hcut_eq ⟨Or.inr hv.1, hv.2⟩)
    have hx_eq : G₁.Adj x y ↔ G.Adj x y := by
      rcases ((rewireRingSet_eq T X p₂ q₂).subset hx) with ⟨hxT, _, jx, hjx1, _, hxj⟩ | ⟨hxq, hxT⟩
      · exact hfar_eq hxT (by have : s₂ + j₁ < jx.val := hjx1; omega) hxj
      · exact hfar_eq hxT (ju := q₂) (by omega) hxq
    change (rewireGraph G₁ T X ρ p₂ q₂).Adj x y ↔ (rewireGraph G T X ρ p₂ q₂).Adj x y
    simp only [rewireGraph_adj, hdel_eq, hadd_eq, hx_eq]

end FoundIdentical

end Papers.arxiv_2210_09899
