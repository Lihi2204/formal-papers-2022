module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eve Vidalis, "A Combinatorial Proof of
   Buryak-Feigin-Nakajima", arXiv:2208.09310v2, https://arxiv.org/abs/2208.09310, DOI:
   https://doi.org/10.37236/11489. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_09310.Involution
public import Papers.arxiv_2208_09310.TreeDistances

import Mathlib.Tactic.Linarith

/-!
# Main Theorems: Equidistribution, Generating Series, and Buryak–Feigin–Nakajima Specialization

Formalizes Proposition 6.10 (`critexchange`), unconditional Theorem 3.3 (`h+ is h-`),
unconditional Theorem 3.2 (`main theorem`), and Corollary 3.6 / the Buryak–Feigin–Nakajima
specialization (eq. (1)) of Eve Vidalis, *A Combinatorial Proof of Buryak-Feigin-Nakajima*
(`arXiv:2208.09310v2`), under standard Lean axioms.

## Main declarations

- `critPlus_add_critPlus_irsc_eq`, `critMinus_irsc_eq_critPlus`, `critPlus_irsc_eq_critMinus`,
  `hPlus_div_irsc_eq_hMinus_div`, `hMinus_div_irsc_eq_hPlus_div`: Proposition 6.10 (`critexchange`)
  and exchange of $h^+_{r/s,c}$ and $h^-_{r/s,c}$ under $I_{r,s,c}$.
- `sum_parCoreFinset_pow_hPlus_div_eq_hMinus_div`, `sum_parCoreFinset_pow_hPlus_eq_hMinus`:
  unconditional Theorem 3.3 (`h+ is h-`) across all $c$-core graded pieces
  $\mathrm{Par}^c_\mu(n)$.
- `tsum_parCore_hPlus`, `tsum_parCore_hMinus`, `tsum_parCore_hPlus_and_hMinus`,
  `tsum_parCore_hPlus_ofReal`, `tsum_parCore_hMinus_ofReal`: unconditional Theorem 3.2
  (`main theorem`) for both `ℝ≥0∞` and `ℝ` slope parameters.
- `tsum_youngDiagram_card_critPlus_of_add_dvd`, `tsum_youngDiagram_card_critMinus_of_add_dvd`:
  Corollary 3.6 ($r + s \mid c$) and the Buryak–Feigin–Nakajima combinatorial formula
  ($c = r + s$, eq. (1)).

## Source correspondence (`A_Combinatorial_Proof_of_Buryak-Feigin-Nakajima.tex`)

- Prop. 6.10 (`critexchange`, `L2425–2458`): `critPlus_add_critPlus_irsc_eq`,
  `critMinus_irsc_eq_critPlus`, `critPlus_irsc_eq_critMinus`, `hPlus_div_irsc_eq_hMinus_div`,
  `hMinus_div_irsc_eq_hPlus_div`.
- Thm. 3.3 (`h+ is h-`, `L1084–1086`, `L291–293`): `sum_parCoreFinset_pow_hPlus_eq_hMinus`.
- Thm. 3.2 (`main theorem`, `L1078–1080`, `L305–307`): `tsum_parCore_hPlus`,
  `tsum_parCore_hMinus`, `tsum_parCore_hPlus_and_hMinus`, `tsum_parCore_hPlus_ofReal`,
  `tsum_parCore_hMinus_ofReal`.
- Cor. 3.6 (`L1158–1182`) & BFN eq. (1) (`L234–240`): `tsum_youngDiagram_card_critPlus_of_add_dvd`,
  `tsum_youngDiagram_card_critMinus_of_add_dvd`.

## Formalization notes
None here; see `README.md#formalization-notes` for the `q`/`t` symbol swap in eqs. (1) and (6)
(`L239`, `L256`) and the
§6.3 `(6, 1)` pre-involution table typos (`L2549–2550`).
-/

public section
open PowerSeries
open scoped BigOperators ENNReal Finset Graph PowerSeries.WithPiTopology

namespace Papers.arxiv_2208_09310
open YoungDiagram

/-! ### 1. Proposition 6.10 (`critexchange`): $I_{r,s,c}$ exchanges $\mathrm{crit}^+$ and
$\mathrm{crit}^-$ -/

private theorem mrscEin_eq_zero_of_not_isMrscVert {r s c : ℕ} (hr : 0 < r) (hs : 0 < s)
    {lam : YoungDiagram} {u : ℤ × ZMod c} (hnot : ¬ IsMrscVert r s c lam u) :
    mrscEin r s c lam u = 0 := by
  rw [← count_east_mrscArrivalWord hr hs, (mrscArrivalWord_eq_nil_iff hr hs).mpr hnot]; rfl

private theorem mrscSin_eq_zero_of_not_isMrscVert {r s c : ℕ} (hr : 0 < r) (hs : 0 < s)
    {lam : YoungDiagram} {u : ℤ × ZMod c} (hnot : ¬ IsMrscVert r s c lam u) :
    mrscSin r s c lam u = 0 := by
  rw [← count_south_mrscArrivalWord hr hs, (mrscArrivalWord_eq_nil_iff hr hs).mpr hnot]; rfl

private theorem sum_range_zmod_eq_sum_cutoffVert {r s c k : ℕ} [NeZero c]
    (lam : YoungDiagram) [Fintype (CutoffVert r s c lam k)]
    (f : ℤ × ZMod c → ℤ) (hf : ∀ u : ℤ × ZMod c, ¬ IsMrscVert r s c lam u → f u = 0) :
    ∑ v ∈ Finset.range (k + 1), ∑ i : ZMod c, f ((v : ℤ), i) =
      ∑ u : CutoffVert r s c lam k, f u.1 := by
  classical
  have hprod : (∑ v ∈ Finset.range (k + 1), ∑ i : ZMod c, f ((v : ℤ), i)) =
      ∑ x ∈ Finset.range (k + 1) ×ˢ (Finset.univ : Finset (ZMod c)), f ((x.1 : ℤ), x.2) :=
    (Finset.sum_product' _ _ _).symm
  rw [hprod, ← Finset.sum_filter_of_ne
    (p := fun x : ℕ × ZMod c ↦ IsMrscVert r s c lam ((x.1 : ℤ), x.2))
    fun x _ hne ↦ by_contra fun hnot ↦ hne (hf _ hnot)]
  refine (Finset.sum_bij (fun (u : CutoffVert r s c lam k) _ ↦ (u.1.1.toNat, u.1.2))
    (fun u _ ↦ ?_) (fun u₁ _ u₂ _ h ↦ ?_) (fun x hx ↦ ?_) (fun u _ ↦ ?_)).symm
  · have hnn := u.2.1.fst_nonneg
    have hle := u.2.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_univ _⟩, ?_⟩
    simpa [Int.toNat_of_nonneg hnn] using u.2.1
  · have heq := Prod.mk.inj h
    have hnn₁ := u₁.2.1.fst_nonneg
    have hnn₂ := u₂.2.1.fst_nonneg
    exact Subtype.ext (Prod.ext (by omega) heq.2)
  · obtain ⟨hmem, hm⟩ := Finset.mem_filter.mp hx
    have hle := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hmem).1)
    refine ⟨⟨((x.1 : ℤ), x.2), hm,
      show ((x.1 : ℤ), x.2).1 ≤ (k : ℤ) from Int.ofNat_le.mpr hle⟩, Finset.mem_univ _, ?_⟩
    exact Prod.ext (Int.toNat_natCast x.1) rfl
  · have hnn := u.2.1.fst_nonneg
    rw [Int.toNat_of_nonneg hnn]

private theorem sum_cutoffEastern_mrscSin_eq_card_cutoffTour {r s c k k₁ : ℕ}
    (hr : 0 < r) (hs : 0 < s) (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁)
    {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    [Fintype (CutoffVert r s c lam k)] [Finite (CutoffEdge r s c lam k)]
    [DecidablePred (IsCutoffEastern hr hs hk hc_dvd hle)]
    [DecidablePred fun i : Fin ((r + s) * k₁) ↦
      IsCutoffEastern hr hs hk hc_dvd hle (cutoffTourVert hr hs hk hc_dvd hle (i.1 + 1)) ∧
      (cutoffTour (c := c) hr hs hk hle i).1.dir = .south] :
    (∑ u : CutoffVert r s c lam k with IsCutoffEastern hr hs hk hc_dvd hle u,
        mrscSin r s c lam u.1) =
      #{i : Fin ((r + s) * k₁) |
        IsCutoffEastern hr hs hk hc_dvd hle (cutoffTourVert hr hs hk hc_dvd hle (i.1 + 1)) ∧
        (cutoffTour (c := c) hr hs hk hle i).1.dir = .south} := by
  classical
  let _ := Fintype.ofFinite (CutoffEdge r s c lam k)
  have hfib : ∀ u : CutoffVert r s c lam k, IsCutoffEastern hr hs hk hc_dvd hle u →
      mrscSin r s c lam u.1 =
        #{e : CutoffEdge r s c lam k | (cutoffGraph r s c lam k).tgt e = u ∧ e.1.dir = .south} :=
    fun u hu ↦ by
      have hne_rt : u ≠ cutoffRoot hr hs hk hc_dvd hle := fun h ↦
        not_isCutoffEastern_and_isCutoffSouthern hr hs hk hc_dvd hle u
          ⟨hu, h ▸ isCutoffSouthern_cutoffRoot hr hs hk hc_dvd hle⟩
      have _ := finite_tgt_mrscAmbientGraph hr hs lam u.1
      have _ : Finite {e : BoundaryEdge lam //
          (mrscAmbientGraph r s c lam).tgt e = u.1 ∧
            (mrscAmbientGraph r s c lam).dir e = .south} :=
        Finite.of_injective
          (fun x : {e : BoundaryEdge lam // (mrscAmbientGraph r s c lam).tgt e = u.1 ∧
              (mrscAmbientGraph r s c lam).dir e = .south} ↦
            (⟨x.1, x.2.1⟩ : {e : BoundaryEdge lam // (mrscAmbientGraph r s c lam).tgt e = u.1}))
          fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
      let _ := Fintype.ofFinite {e : BoundaryEdge lam //
        (mrscAmbientGraph r s c lam).tgt e = u.1 ∧
          (mrscAmbientGraph r s c lam).dir e = .south}
      rw [mrscSin_eq_card_edges, ← Fintype.card_coe, Nat.card_eq_fintype_card]
      refine Fintype.card_congr
        ⟨fun ⟨e, ht, hd⟩ ↦ ⟨⟨e, tgt_cutoff_src_le_of_ne_root hr hs hk hc_dvd hle
            (ht ▸ u.2.2) (ht ▸ fun h ↦ hne_rt (Subtype.ext (h.trans (cutoffRoot_coe hr hs hk
              hc_dvd hle).symm))), ht ▸ u.2.2⟩,
            Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Subtype.ext (by rw [cutoffGraph_tgt_coe]; exact ht), hd⟩⟩,
          fun ⟨e, he⟩ ↦ by
            have ⟨ht, hd⟩ := (Finset.mem_filter.mp he).2
            exact ⟨e.1, by rw [← cutoffGraph_tgt_coe, ht], hd⟩,
          fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ Subtype.ext (Subtype.ext rfl)⟩
  rw [Finset.sum_congr rfl fun u hu ↦ hfib u (Finset.mem_filter.mp hu).2]
  set E_s : Finset (CutoffEdge r s c lam k) := {e : CutoffEdge r s c lam k |
    IsCutoffEastern hr hs hk hc_dvd hle ((cutoffGraph r s c lam k).tgt e) ∧ e.1.dir = .south}
  have hsum_card : (∑ u : CutoffVert r s c lam k with IsCutoffEastern hr hs hk hc_dvd hle u,
        #{e : CutoffEdge r s c lam k |
          (cutoffGraph r s c lam k).tgt e = u ∧ e.1.dir = .south}) = E_s.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := (cutoffGraph r s c lam k).tgt)
      (t := (Finset.univ : Finset (CutoffVert r s c lam k)).filter
        (IsCutoffEastern hr hs hk hc_dvd hle))
      fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.1⟩]
    refine Finset.sum_congr rfl fun u hu ↦ congrArg Finset.card ?_
    ext e
    simp only [E_s, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨ht, hd⟩ ↦ ⟨⟨ht ▸ (Finset.mem_filter.mp hu).2, hd⟩, ht⟩,
      fun ⟨⟨_, hd⟩, ht⟩ ↦ ⟨ht, hd⟩⟩
  rw [hsum_card]
  have hbij := (isAnchoredEulerianTour_cutoffTour hr hs hk hc_dvd hle).bijective
  refine (Finset.card_bij (fun i _ ↦ cutoffTour hr hs hk hle i)
    (fun i hi ↦ by
      have hi' := (Finset.mem_filter.mp hi).2
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (cutoffTourEdge_src_tgt hr hs hk hc_dvd hle i).2 ▸ hi'.1, hi'.2⟩)
    (fun _ _ _ _ h ↦ hbij.1 h)
    fun e he ↦ by
      obtain ⟨i, rfl⟩ := hbij.2 e
      have he' := (Finset.mem_filter.mp he).2
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (cutoffTourEdge_src_tgt hr hs hk hc_dvd hle i).2 ▸ he'.1, he'.2⟩, rfl⟩).symm

private theorem sum_cutoffSouthern_mrscEin_eq_card_cutoffTour {r s c k k₁ : ℕ}
    (hr : 0 < r) (hs : 0 < s) (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁)
    {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    [Fintype (CutoffVert r s c lam k)] [Finite (CutoffEdge r s c lam k)]
    [DecidablePred (IsCutoffSouthern hr hs hk hc_dvd hle)]
    [DecidablePred fun i : Fin ((r + s) * k₁) ↦
      IsCutoffSouthern hr hs hk hc_dvd hle (cutoffTourVert hr hs hk hc_dvd hle (i.1 + 1)) ∧
      (cutoffTour (c := c) hr hs hk hle i).1.dir = .east] :
    (∑ u : CutoffVert r s c lam k with IsCutoffSouthern hr hs hk hc_dvd hle u,
        mrscEin r s c lam u.1) =
      #{i : Fin ((r + s) * k₁) |
        IsCutoffSouthern hr hs hk hc_dvd hle (cutoffTourVert hr hs hk hc_dvd hle (i.1 + 1)) ∧
        (cutoffTour (c := c) hr hs hk hle i).1.dir = .east} := by
  classical
  let _ := Fintype.ofFinite (CutoffEdge r s c lam k)
  have hfib : ∀ u : CutoffVert r s c lam k, IsCutoffSouthern hr hs hk hc_dvd hle u →
      mrscEin r s c lam u.1 =
        #{e : CutoffEdge r s c lam k | (cutoffGraph r s c lam k).tgt e = u ∧ e.1.dir = .east} :=
    fun u _ ↦ by
      have _ := finite_tgt_mrscAmbientGraph hr hs lam u.1
      have _ : Finite {e : BoundaryEdge lam //
          (mrscAmbientGraph r s c lam).tgt e = u.1 ∧
            (mrscAmbientGraph r s c lam).dir e = .east} :=
        Finite.of_injective
          (fun x : {e : BoundaryEdge lam // (mrscAmbientGraph r s c lam).tgt e = u.1 ∧
              (mrscAmbientGraph r s c lam).dir e = .east} ↦
            (⟨x.1, x.2.1⟩ : {e : BoundaryEdge lam // (mrscAmbientGraph r s c lam).tgt e = u.1}))
          fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
      let _ := Fintype.ofFinite {e : BoundaryEdge lam //
        (mrscAmbientGraph r s c lam).tgt e = u.1 ∧
          (mrscAmbientGraph r s c lam).dir e = .east}
      rw [mrscEin_eq_card_edges, ← Fintype.card_coe, Nat.card_eq_fintype_card]
      refine Fintype.card_congr
        ⟨fun ⟨e, ht, hd⟩ ↦
          let hsrc_w := congrArg Prod.fst
            (mrscAmbientGraph_src_of_dir_east (r := r) (s := s) (c := c) hd)
          ⟨⟨e, by rw [ht] at hsrc_w; exact by dsimp only at hsrc_w; linarith [u.2.2],
            ht ▸ u.2.2⟩,
            Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Subtype.ext (by rw [cutoffGraph_tgt_coe]; exact ht), hd⟩⟩,
          fun ⟨e, he⟩ ↦ by
            have ⟨ht, hd⟩ := (Finset.mem_filter.mp he).2
            exact ⟨e.1, by rw [← cutoffGraph_tgt_coe, ht], hd⟩,
          fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ Subtype.ext (Subtype.ext rfl)⟩
  rw [Finset.sum_congr rfl fun u hu ↦ hfib u (Finset.mem_filter.mp hu).2]
  set E_e : Finset (CutoffEdge r s c lam k) := {e : CutoffEdge r s c lam k |
    IsCutoffSouthern hr hs hk hc_dvd hle ((cutoffGraph r s c lam k).tgt e) ∧ e.1.dir = .east}
  have hsum_card : (∑ u : CutoffVert r s c lam k with IsCutoffSouthern hr hs hk hc_dvd hle u,
        #{e : CutoffEdge r s c lam k |
          (cutoffGraph r s c lam k).tgt e = u ∧ e.1.dir = .east}) = E_e.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := (cutoffGraph r s c lam k).tgt)
      (t := (Finset.univ : Finset (CutoffVert r s c lam k)).filter
        (IsCutoffSouthern hr hs hk hc_dvd hle))
      fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.1⟩]
    refine Finset.sum_congr rfl fun u hu ↦ congrArg Finset.card ?_
    ext e
    simp only [E_e, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨ht, hd⟩ ↦ ⟨⟨ht ▸ (Finset.mem_filter.mp hu).2, hd⟩, ht⟩,
      fun ⟨⟨_, hd⟩, ht⟩ ↦ ⟨ht, hd⟩⟩
  rw [hsum_card]
  have hbij := (isAnchoredEulerianTour_cutoffTour hr hs hk hc_dvd hle).bijective
  refine (Finset.card_bij (fun i _ ↦ cutoffTour hr hs hk hle i)
    (fun i hi ↦ by
      have hi' := (Finset.mem_filter.mp hi).2
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (cutoffTourEdge_src_tgt hr hs hk hc_dvd hle i).2 ▸ hi'.1, hi'.2⟩)
    (fun _ _ _ _ h ↦ hbij.1 h)
    fun e he ↦ by
      obtain ⟨i, rfl⟩ := hbij.2 e
      have he' := (Finset.mem_filter.mp he).2
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (cutoffTourEdge_src_tgt hr hs hk hc_dvd hle i).2 ▸ he'.1, he'.2⟩, rfl⟩).symm

private theorem cutoffTour_edge_not_in_tree_iff {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    (i : Fin ((r + s) * k₁)) :
    ((IsCutoffEastern hr hs hk hc_dvd hle (cutoffTourVert hr hs hk hc_dvd hle (i.1 + 1)) ∧
        ¬ ∃ eT ∈ cutoffTreeEdges hr hs hk hc_dvd hle,
          (cutoffGraph r s c lam k).src eT = cutoffTourVert hr hs hk hc_dvd hle i.1 ∧
          (cutoffGraph r s c lam k).tgt eT = cutoffTourVert hr hs hk hc_dvd hle (i.1 + 1)) ↔
      IsCutoffEastern hr hs hk hc_dvd hle (cutoffTourVert hr hs hk hc_dvd hle (i.1 + 1)) ∧
        (cutoffTour (c := c) hr hs hk hle i).1.dir = .south) ∧
    ((IsCutoffSouthern hr hs hk hc_dvd hle (cutoffTourVert hr hs hk hc_dvd hle (i.1 + 1)) ∧
        ¬ ∃ eT ∈ cutoffTreeEdges hr hs hk hc_dvd hle,
          (cutoffGraph r s c lam k).src eT = cutoffTourVert hr hs hk hc_dvd hle i.1 ∧
          (cutoffGraph r s c lam k).tgt eT = cutoffTourVert hr hs hk hc_dvd hle (i.1 + 1)) ↔
      IsCutoffSouthern hr hs hk hc_dvd hle (cutoffTourVert hr hs hk hc_dvd hle (i.1 + 1)) ∧
        (cutoffTour (c := c) hr hs hk hle i).1.dir = .east) := by
  set u := cutoffTourVert hr hs hk hc_dvd hle i.1
  set v := cutoffTourVert hr hs hk hc_dvd hle (i.1 + 1)
  have hs_e : (cutoffGraph r s c lam k).src (cutoffTour hr hs hk hle i) = u :=
    (cutoffTourEdge_src_tgt hr hs hk hc_dvd hle i).1
  have ht_e : (cutoffGraph r s c lam k).tgt (cutoffTour hr hs hk hle i) = v :=
    (cutoffTourEdge_src_tgt hr hs hk hc_dvd hle i).2
  have hT := isOutArborescence_cutoffTreeEdges hr hs hk hc_dvd hle
  refine ⟨?_, ?_⟩
  · refine and_congr_right fun hE ↦ ?_
    have hv_ne : v ≠ cutoffRoot hr hs hk hc_dvd hle := fun h ↦
      not_isCutoffEastern_and_isCutoffSouthern hr hs hk hc_dvd hle v
        ⟨hE, h ▸ isCutoffSouthern_cutoffRoot hr hs hk hc_dvd hle⟩
    obtain ⟨eT, ⟨heT, htT⟩, _⟩ := hT.2.1 v hv_ne
    have hdirT := dir_eq_east_of_isCutoffEastern_of_mem_cutoffTreeEdges hr hs hk hc_dvd hle hE
      heT htT
    constructor
    · intro hno
      refine SEDir.ne_east_iff.mp fun hdir ↦ hno ⟨eT, heT, Subtype.ext ?_, htT⟩
      rw [cutoffGraph_src_coe, ← hs_e, cutoffGraph_src_coe]
      exact mrscAmbientGraph_src_eq_of_tgt_eq_of_dir_eq
        (by rw [← cutoffGraph_tgt_coe, ← cutoffGraph_tgt_coe, htT, ht_e])
        (by rw [mrscAmbientGraph_dir, mrscAmbientGraph_dir, hdirT, hdir])
    · rintro hdir ⟨eT', heT', hsT', htT'⟩
      have hdirT' := dir_eq_east_of_isCutoffEastern_of_mem_cutoffTreeEdges hr hs hk hc_dvd hle hE
        heT' htT'
      have hsrcT' := congrArg Prod.fst (mrscAmbientGraph_src_of_dir_east (r := r) (s := s) (c := c)
        (mrscAmbientGraph_dir r s c lam eT'.1 ▸ hdirT'))
      have hsrci := congrArg Prod.fst (mrscAmbientGraph_src_of_dir_south (r := r) (s := s) (c := c)
        (mrscAmbientGraph_dir r s c lam (cutoffTour hr hs hk hle i).1 ▸ hdir))
      rw [← cutoffGraph_tgt_coe, htT', ← cutoffGraph_src_coe, hsT'] at hsrcT'
      rw [← cutoffGraph_tgt_coe, ht_e, ← cutoffGraph_src_coe, hs_e] at hsrci
      dsimp only at hsrcT' hsrci; omega
  · refine and_congr_right fun hS ↦ ?_
    constructor
    · intro hno
      by_cases hv_rt : v = cutoffRoot hr hs hk hc_dvd hle
      · exact cutoffEdge_tgt_root_dir_east hr _ (by rw [ht_e, hv_rt, cutoffRoot_coe])
      · obtain ⟨eT, ⟨heT, htT⟩, _⟩ := hT.2.1 v hv_rt
        have hdirT := dir_eq_south_of_isCutoffSouthern_of_mem_cutoffTreeEdges hr hs hk hc_dvd hle hS
          heT htT
        refine SEDir.ne_south_iff.mp fun hdir ↦ hno ⟨eT, heT, Subtype.ext ?_, htT⟩
        rw [cutoffGraph_src_coe, ← hs_e, cutoffGraph_src_coe]
        exact mrscAmbientGraph_src_eq_of_tgt_eq_of_dir_eq
          (by rw [← cutoffGraph_tgt_coe, ← cutoffGraph_tgt_coe, htT, ht_e])
          (by rw [mrscAmbientGraph_dir, mrscAmbientGraph_dir, hdirT, hdir])
    · rintro hdir ⟨eT', heT', hsT', htT'⟩
      by_cases hv_rt : v = cutoffRoot hr hs hk hc_dvd hle
      · exact hT.1 eT' heT' (htT'.trans hv_rt)
      · have hdirT' := dir_eq_south_of_isCutoffSouthern_of_mem_cutoffTreeEdges hr hs hk hc_dvd hle
          hS heT' htT'
        have hsrcT' := congrArg Prod.fst (mrscAmbientGraph_src_of_dir_south (r := r) (s := s)
          (c := c) (mrscAmbientGraph_dir r s c lam eT'.1 ▸ hdirT'))
        have hsrci := congrArg Prod.fst (mrscAmbientGraph_src_of_dir_east (r := r) (s := s) (c := c)
          (mrscAmbientGraph_dir r s c lam (cutoffTour hr hs hk hle i).1 ▸ hdir))
        rw [← cutoffGraph_tgt_coe, htT', ← cutoffGraph_src_coe, hsT'] at hsrcT'
        rw [← cutoffGraph_tgt_coe, ht_e, ← cutoffGraph_src_coe, hs_e] at hsrci
        dsimp only at hsrcT' hsrci; omega

/-- Proposition 6.10 (`critexchange`, key sum identity):
$\mathrm{crit}^+_{r/s, c}(I_{r,s,c}(\lambda)) + \mathrm{crit}^+_{r/s, c}(\lambda) =
\mathrm{crit}^+_{r/s, c}(\lambda) + \mathrm{crit}^-_{r/s, c}(\lambda)$ for all coprime positive
integers `r, s` and `0 < c`. -/
theorem critPlus_add_critPlus_irsc_eq {r s c : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c)
    (hrs : Nat.Coprime r s) (lam : YoungDiagram) :
    critPlus r s c (irsc r s c lam) + critPlus r s c lam =
      critPlus r s c lam + critMinus r s c lam := by
  classical
  have _ : NeZero c := ⟨hc.ne'⟩
  let k₁ := c * (maxTopRightWeight r s lam + 1)
  let k := r * s * k₁
  have hk_eq : k = r * s * k₁ := rfl
  have hc_dvd : c ∣ k₁ := dvd_mul_right c _
  have hle : lam ≤ rskDiagram r s k := (maxTopRightWeight_le_iff hr hs).mp <| by
    have h1 : maxTopRightWeight r s lam + 1 ≤ k₁ := Nat.le_mul_of_pos_left _ hc
    have h2 : k₁ ≤ k := Nat.le_mul_of_pos_left _ (Nat.mul_pos hr hs)
    omega
  have hle' : irsc r s c lam ≤ rskDiagram r s k :=
    (irsc_le_rskDiagram_iff hr hs lam).mpr hle
  have _ := finite_cutoffVert hr hs c lam k
  have _ := finite_cutoffEdge hr hs c lam k
  let _ := Fintype.ofFinite (CutoffVert r s c lam k)
  let _ := Fintype.ofFinite (CutoffEdge r s c lam k)
  let fInv : ℤ × ZMod c → ℤ := fun u ↦
    (SEDir.listInvCount (mrscArrivalWord r s c (irsc r s c lam) u) : ℤ) +
      (SEDir.listInvCount (mrscArrivalWord r s c lam u) : ℤ)
  have hfInv0 : ∀ u : ℤ × ZMod c, ¬ IsMrscVert r s c lam u → fInv u = 0 := fun u hnot ↦ by
    have hnot' : ¬ IsMrscVert r s c (irsc r s c lam) u :=
      ((sameMrscGraph_irsc lam).isMrscVert_eq).symm ▸ hnot
    dsimp only [fInv]
    rw [(mrscArrivalWord_eq_nil_iff hr hs).mpr hnot,
      (mrscArrivalWord_eq_nil_iff hr hs).mpr hnot', SEDir.listInvCount_nil, Nat.cast_zero, add_zero]
  let fES : ℤ × ZMod c → ℤ := fun u ↦ ((mrscEin r s c lam u * mrscSin r s c lam u : ℕ) : ℤ)
  have hfES0 : ∀ u : ℤ × ZMod c, ¬ IsMrscVert r s c lam u → fES u = 0 := fun u hnot ↦ by
    dsimp only [fES]
    rw [mrscEin_eq_zero_of_not_isMrscVert hr hs hnot, zero_mul, Nat.cast_zero]
  have hsum_Z : (critPlus r s c (irsc r s c lam) : ℤ) + (critPlus r s c lam : ℤ) =
      (∑ v ∈ Finset.range (k + 1), ∑ i : ZMod c, fES ((v : ℤ), i)) +
        (∑ u : CutoffVert r s c lam k with IsCutoffEastern hr hs hk_eq hc_dvd hle u,
          (mrscSin r s c lam u.1 : ℤ)) -
        (∑ u : CutoffVert r s c lam k with IsCutoffSouthern hr hs hk_eq hc_dvd hle u,
          (mrscEin r s c lam u.1 : ℤ)) := by
    rw [critPlus_eq_sum_range_listInvCount hr hs hle',
      critPlus_eq_sum_range_listInvCount hr hs hle]
    push_cast
    rw [← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib]
    change ∑ v ∈ Finset.range (k + 1), ∑ i : ZMod c, fInv ((v : ℤ), i) = _
    rw [sum_range_zmod_eq_sum_cutoffVert lam fInv hfInv0,
      sum_range_zmod_eq_sum_cutoffVert lam fES hfES0]
    have hpoint : ∀ u : CutoffVert r s c lam k, fInv u.1 = fES u.1 +
        (if IsCutoffEastern hr hs hk_eq hc_dvd hle u then (mrscSin r s c lam u.1 : ℤ) else 0) -
        (if IsCutoffSouthern hr hs hk_eq hc_dvd hle u then (mrscEin r s c lam u.1 : ℤ) else 0) :=
      fun u ↦ by
        by_cases hsw : IsSwitchVert hr hs hk_eq hc_dvd hle u
        · have hsw' := (isMrscSwitch_iff_isSwitchVert hr hs hk_eq hc_dvd hle u).mpr hsw
          have hnE : ¬ IsCutoffEastern hr hs hk_eq hc_dvd hle u := fun h ↦
            ((isCutoffEastern_def _ _ _ _ _ _).mp h).1 hsw
          have hnS : ¬ IsCutoffSouthern hr hs hk_eq hc_dvd hle u := fun h ↦
            ((isCutoffSouthern_def _ _ _ _ _ _).mp h).1 hsw
          rw [ite_eq_right hnE, ite_eq_right hnS, add_zero, sub_zero]
          dsimp only [fInv, fES]
          exact_mod_cast listInvCount_mrscArrivalWord_irsc_add_of_isMrscSwitch hr hs hc hsw'
        · rcases isCutoffEastern_or_isCutoffSouthern_of_not_isSwitchVert hr hs hk_eq hc_dvd hle hsw
              with hE | hS
          · have hnS : ¬ IsCutoffSouthern hr hs hk_eq hc_dvd hle u := fun h ↦
              not_isCutoffEastern_and_isCutoffSouthern hr hs hk_eq hc_dvd hle u ⟨hE, h⟩
            rw [ite_eq_left hE, ite_eq_right hnS, sub_zero]
            have hE' := (isEasternVert_iff_isCutoffEastern hr hs hk_eq hc_dvd hle u).mpr hE
            dsimp only [fInv, fES]
            exact_mod_cast listInvCount_mrscArrivalWord_irsc_add_of_isEasternVert hr hs hc hE'
          · have hnE : ¬ IsCutoffEastern hr hs hk_eq hc_dvd hle u := fun h ↦
              not_isCutoffEastern_and_isCutoffSouthern hr hs hk_eq hc_dvd hle u ⟨h, hS⟩
            rw [ite_eq_right hnE, ite_eq_left hS, add_zero]
            have hS' := (isSouthernVert_iff_isCutoffSouthern hr hs hk_eq hc_dvd hle u).mpr hS
            exact listInvCount_mrscArrivalWord_irsc_add_of_isSouthernVert_int hr hs hc hS'
    simp_rw [hpoint, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_filter]
  set nE : ℕ := #{i : Fin ((r + s) * k₁) |
    IsCutoffEastern hr hs hk_eq hc_dvd hle (cutoffTourVert hr hs hk_eq hc_dvd hle (i.1 + 1)) ∧
    (cutoffTour (c := c) hr hs hk_eq hle i).1.dir = .south}
  set nS : ℕ := #{i : Fin ((r + s) * k₁) |
    IsCutoffSouthern hr hs hk_eq hc_dvd hle (cutoffTourVert hr hs hk_eq hc_dvd hle (i.1 + 1)) ∧
    (cutoffTour (c := c) hr hs hk_eq hle i).1.dir = .east}
  set L : ℕ := Nat.lcm c (r + s)
  have hL_pos : 0 < L := Nat.lcm_pos hc (by omega)
  have hteles : ((r + s) * k₁ : ℤ) + (L : ℤ) * (nE : ℤ) - (L : ℤ) * (nS : ℤ) = 0 := by
    have hstep : ∀ i : Fin ((r + s) * k₁),
        ((cutoffTreeDist hr hs hk_eq hc_dvd hle
            (cutoffTourVert hr hs hk_eq hc_dvd hle (i.1 + 1)) : ℤ) -
          (cutoffTreeDist hr hs hk_eq hc_dvd hle
            (cutoffTourVert hr hs hk_eq hc_dvd hle i.1) : ℤ)) =
        1 +
          (if IsCutoffEastern hr hs hk_eq hc_dvd hle
              (cutoffTourVert hr hs hk_eq hc_dvd hle (i.1 + 1)) ∧
              (cutoffTour (c := c) hr hs hk_eq hle i).1.dir = .south then (L : ℤ) else 0) -
          (if IsCutoffSouthern hr hs hk_eq hc_dvd hle
              (cutoffTourVert hr hs hk_eq hc_dvd hle (i.1 + 1)) ∧
              (cutoffTour (c := c) hr hs hk_eq hle i).1.dir = .east then (L : ℤ) else 0) := by
      intro i
      obtain ⟨hiff1, hiff2⟩ := cutoffTour_edge_not_in_tree_iff hr hs hk_eq hc_dvd hle i
      rcases cutoffTour_dist_sub_cases hr hs hc hrs hk_eq hc_dvd hle i with
        ⟨h1, hdiff⟩ | ⟨h2, hdiff⟩ | ⟨h3, hdiff⟩
      · have hn2 : ¬ (IsCutoffEastern hr hs hk_eq hc_dvd hle
            (cutoffTourVert hr hs hk_eq hc_dvd hle (i.1 + 1)) ∧
            (cutoffTour (c := c) hr hs hk_eq hle i).1.dir = .south) := by
          rw [← hiff1]; intro ⟨hE, hno⟩
          rcases h1 with hsw | hex
          · exact ((isCutoffEastern_def _ _ _ _ _ _).mp hE).1 hsw
          · exact hno hex
        have hn3 : ¬ (IsCutoffSouthern hr hs hk_eq hc_dvd hle
            (cutoffTourVert hr hs hk_eq hc_dvd hle (i.1 + 1)) ∧
            (cutoffTour (c := c) hr hs hk_eq hle i).1.dir = .east) := by
          rw [← hiff2]; intro ⟨hS, hno⟩
          rcases h1 with hsw | hex
          · exact ((isCutoffSouthern_def _ _ _ _ _ _).mp hS).1 hsw
          · exact hno hex
        rw [ite_eq_right hn2, ite_eq_right hn3, add_zero, sub_zero, hdiff]
      · have h2' : IsCutoffEastern hr hs hk_eq hc_dvd hle
            (cutoffTourVert hr hs hk_eq hc_dvd hle (i.1 + 1)) ∧
            (cutoffTour (c := c) hr hs hk_eq hle i).1.dir = .south := hiff1.mp h2
        have hn3 : ¬ (IsCutoffSouthern hr hs hk_eq hc_dvd hle
            (cutoffTourVert hr hs hk_eq hc_dvd hle (i.1 + 1)) ∧
            (cutoffTour (c := c) hr hs hk_eq hle i).1.dir = .east) := fun hS ↦
          not_isCutoffEastern_and_isCutoffSouthern hr hs hk_eq hc_dvd hle _ ⟨h2'.1, hS.1⟩
        rw [ite_eq_left h2', ite_eq_right hn3, sub_zero, hdiff]
      · have h3' : IsCutoffSouthern hr hs hk_eq hc_dvd hle
            (cutoffTourVert hr hs hk_eq hc_dvd hle (i.1 + 1)) ∧
            (cutoffTour (c := c) hr hs hk_eq hle i).1.dir = .east := hiff2.mp h3
        have hn2 : ¬ (IsCutoffEastern hr hs hk_eq hc_dvd hle
            (cutoffTourVert hr hs hk_eq hc_dvd hle (i.1 + 1)) ∧
            (cutoffTour (c := c) hr hs hk_eq hle i).1.dir = .south) := fun hE ↦
          not_isCutoffEastern_and_isCutoffSouthern hr hs hk_eq hc_dvd hle _ ⟨hE.1, h3'.1⟩
        rw [ite_eq_right hn2, ite_eq_left h3', add_zero, hdiff]
    have hsum := sum_cutoffTour_dist_sub_eq_zero hr hs hk_eq hc_dvd hle
    simp_rw [hstep, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_filter,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
    push_cast at hsum
    simpa only [nE, nS, mul_comm (L : ℤ)] using hsum
  have hL_dvd : L ∣ k₁ * (r + s) :=
    Nat.lcm_dvd (dvd_mul_of_dvd_left hc_dvd _) (dvd_mul_left _ _)
  have hmul_div : (k₁ * (r + s) / L : ℕ) * L = k₁ * (r + s) := Nat.div_mul_cancel hL_dvd
  have hdiff_lcm : (nS : ℤ) - (nE : ℤ) = ((k₁ * (r + s) / L : ℕ) : ℤ) := by
    have hmul : (L : ℤ) * ((nS : ℤ) - (nE : ℤ)) = (L : ℤ) * ((k₁ * (r + s) / L : ℕ) : ℤ) := by
      have hcast : (L : ℤ) * ((k₁ * (r + s) / L : ℕ) : ℤ) = ((r + s) * k₁ : ℤ) := by
        exact_mod_cast (mul_comm L _).trans (hmul_div.trans (mul_comm k₁ _))
      linarith [hteles, hcast]
    exact mul_left_cancel₀ (by positivity : (L : ℤ) ≠ 0) hmul
  have hnE_eq := sum_cutoffEastern_mrscSin_eq_card_cutoffTour hr hs hk_eq hc_dvd hle
  have hnS_eq := sum_cutoffSouthern_mrscEin_eq_card_cutoffTour hr hs hk_eq hc_dvd hle
  zify at hnE_eq hnS_eq
  have hctot := critPlus_add_critMinus_eq_of_le_rskDiagram hr hs hrs hk_eq hc_dvd hle
  have hctot' : ((critPlus r s c lam + critMinus r s c lam : ℕ) : ℤ) =
      (∑ v ∈ Finset.range (k + 1), ∑ i : ZMod c, fES ((v : ℤ), i)) -
        ((k₁ * (r + s) / L : ℕ) : ℤ) := by
    simpa only [fES, Nat.cast_sum] using hctot
  zify
  rw [hsum_Z, hnE_eq, hnS_eq]
  omega

/-- Proposition 6.10 (`critexchange`): `critMinus r s c (irsc r s c lam) = critPlus r s c lam`
for coprime positive integers `r, s` and `0 < c`. -/
theorem critMinus_irsc_eq_critPlus {r s c : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c)
    (hrs : Nat.Coprime r s) (lam : YoungDiagram) :
    critMinus r s c (irsc r s c lam) = critPlus r s c lam := by
  have hsum := irsc_critPlus_add_critMinus_eq r s c lam
  have hexch := critPlus_add_critPlus_irsc_eq hr hs hc hrs lam
  omega

/-- Proposition 6.10 (`critexchange`): `critPlus r s c (irsc r s c lam) = critMinus r s c lam`
for coprime positive integers `r, s` and `0 < c`. -/
theorem critPlus_irsc_eq_critMinus {r s c : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c)
    (hrs : Nat.Coprime r s) (lam : YoungDiagram) :
    critPlus r s c (irsc r s c lam) = critMinus r s c lam := by
  have hexch := critPlus_add_critPlus_irsc_eq hr hs hc hrs lam
  omega

/-- The involution $I_{r,s,c}$ exchanges $h^+_{r/s, c}$ into $h^-_{r/s, c}$. -/
theorem hMinus_div_irsc_eq_hPlus_div {r s c : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c)
    (hrs : Nat.Coprime r s) (lam : YoungDiagram) :
    hMinus ((r : ℝ≥0∞) / (s : ℝ≥0∞)) c (irsc r s c lam) =
      hPlus ((r : ℝ≥0∞) / (s : ℝ≥0∞)) c lam := by
  rw [hMinus_div_eq_midStat_add_critMinus hs, hPlus_div_eq_midStat_add_critPlus hs,
    irsc_midStat_eq, critMinus_irsc_eq_critPlus hr hs hc hrs]

/-- The involution $I_{r,s,c}$ exchanges $h^-_{r/s, c}$ into $h^+_{r/s, c}$. -/
theorem hPlus_div_irsc_eq_hMinus_div {r s c : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c)
    (hrs : Nat.Coprime r s) (lam : YoungDiagram) :
    hPlus ((r : ℝ≥0∞) / (s : ℝ≥0∞)) c (irsc r s c lam) =
      hMinus ((r : ℝ≥0∞) / (s : ℝ≥0∞)) c lam := by
  rw [hPlus_div_eq_midStat_add_critPlus hs, hMinus_div_eq_midStat_add_critMinus hs,
    irsc_midStat_eq, critPlus_irsc_eq_critMinus hr hs hc hrs]

/-! ### 2. Unconditional Theorem 3.3 (`h+ is h-`) and Theorem 3.2 (`main theorem`) -/

/-- Rational-slope equidistribution of $h^+_{r/s, c}$ and $h^-_{r/s, c}$ over `parCoreFinset c μ n`
for coprime positive integers `r, s` and `0 < c`. -/
theorem sum_parCoreFinset_pow_hPlus_div_eq_hMinus_div {r s c : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hc : 0 < c) (hrs : Nat.Coprime r s) (μ : YoungDiagram) (n : ℕ)
    {S : Type*} [CommSemiring S] (t : S) :
    ∑ lam ∈ parCoreFinset c μ n, t ^ (hPlus ((r : ℝ≥0∞) / (s : ℝ≥0∞)) c lam) =
      ∑ lam ∈ parCoreFinset c μ n, t ^ (hMinus ((r : ℝ≥0∞) / (s : ℝ≥0∞)) c lam) :=
  (sum_parCoreFinset_pow_hPlus_div_eq_hMinus_div_of_bijection hs (irscEquivParCore hr hs hc μ)
    (fun lam ↦ by rw [irscEquivParCore_apply_coe, irsc_card_eq])
    (fun lam ↦ by rw [irscEquivParCore_apply_coe, irsc_midStat_eq])
    (fun lam ↦ by rw [irscEquivParCore_apply_coe, irsc_critPlus_add_critMinus_eq])
    (fun lam ↦ by rw [irscEquivParCore_apply_coe, critMinus_irsc_eq_critPlus hr hs hc hrs])).2 n t

/-- **Theorem 3.3 (`h+ is h-`)**: for every positive integer `c`, every `μ : YoungDiagram`, every
positive rational `q : ℚ` (`0 < q`), every partition size `n : ℕ`, and any `t` in a commutative
semiring `S`,
$$\sum_{\lambda \in \mathrm{Par}^c_\mu(n)} t^{h^+_{q, c}(\lambda)} =
  \sum_{\lambda \in \mathrm{Par}^c_\mu(n)} t^{h^-_{q, c}(\lambda)}.$$ -/
theorem sum_parCoreFinset_pow_hPlus_eq_hMinus {c : ℕ} (hc : 0 < c) (μ : YoungDiagram)
    {S : Type*} [CommSemiring S] (t : S) {q : ℚ} (hq : 0 < q) (n : ℕ) :
    ∑ lam ∈ parCoreFinset c μ n, t ^ (hPlus (ENNReal.ofReal (q : ℝ)) c lam) =
      ∑ lam ∈ parCoreFinset c μ n, t ^ (hMinus (ENNReal.ofReal (q : ℝ)) c lam) :=
  sum_parCoreFinset_hPlus_eq_hMinus_of_bijections (μ := μ)
    (fun r s hr hs hrs ↦ ⟨irscEquivParCore hr hs hc μ,
      fun lam ↦ by rw [irscEquivParCore_apply_coe, irsc_card_eq],
      fun lam ↦ by rw [irscEquivParCore_apply_coe, irsc_midStat_eq],
      fun lam ↦ by rw [irscEquivParCore_apply_coe, irsc_critPlus_add_critMinus_eq],
      fun lam ↦ by rw [irscEquivParCore_apply_coe, critMinus_irsc_eq_critPlus hr hs hc hrs]⟩)
    t hq n

section MainGeneratingSeries
variable {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R] [IsTopologicalRing R]

/-- **Theorem 3.2 (`main theorem`, $h^+_{x,c}$ part)**: over any Hausdorff topological commutative
ring `R`, for `0 < c`, any $c$-core `μ`, any `x : ℝ≥0∞` with `x ≠ ⊤` ($x \in [0, \infty)$), and
any `t : R`,
$$\sum_{\lambda \in \mathrm{Par}^c_\mu} q^{|\lambda|} t^{h^+_{x, c}(\lambda)} =
  q^{|\mu|} \prod_{i \ge 1} \frac{1}{(1 - q^{i c})^{c - 1}}
  \prod_{j \ge 1} \frac{1}{1 - q^{j c} t}$$
in `R⟦X⟧` (`q = X`). -/
theorem tsum_parCore_hPlus {c : ℕ} (hc : 0 < c) {μ : YoungDiagram} (hμ : μ.IsCore c)
    {x : ℝ≥0∞} (hx : x ≠ ⊤) (t : R) :
    (∑' lam : {lam : YoungDiagram // IsCCoreOf c lam μ},
        (X : R⟦X⟧) ^ lam.1.card * C (t ^ (hPlus x c lam.1))) =
      (X : R⟦X⟧) ^ μ.card *
        (∏' i : ℕ, Ring.inverse ((1 - (X : R⟦X⟧) ^ ((i + 1) * c)) ^ (c - 1))) *
        (∏' j : ℕ, Ring.inverse (1 - (X : R⟦X⟧) ^ ((j + 1) * c) * C t)) :=
  tsum_parCore_hPlus_of_rat_equidist hc hμ
    (fun _ hq n ↦ sum_parCoreFinset_pow_hPlus_eq_hMinus hc μ Polynomial.X hq n) hx t

/-- **Theorem 3.2 (`main theorem`, $h^-_{x,c}$ part)**: over any Hausdorff topological commutative
ring `R`, for `0 < c`, any $c$-core `μ`, any `x : ℝ≥0∞` with `0 < x` ($x \in (0, \infty]$), and
any `t : R`,
$$\sum_{\lambda \in \mathrm{Par}^c_\mu} q^{|\lambda|} t^{h^-_{x, c}(\lambda)} =
  q^{|\mu|} \prod_{i \ge 1} \frac{1}{(1 - q^{i c})^{c - 1}}
  \prod_{j \ge 1} \frac{1}{1 - q^{j c} t}$$
in `R⟦X⟧` (`q = X`). -/
theorem tsum_parCore_hMinus {c : ℕ} (hc : 0 < c) {μ : YoungDiagram} (hμ : μ.IsCore c)
    {x : ℝ≥0∞} (hx : 0 < x) (t : R) :
    (∑' lam : {lam : YoungDiagram // IsCCoreOf c lam μ},
        (X : R⟦X⟧) ^ lam.1.card * C (t ^ (hMinus x c lam.1))) =
      (X : R⟦X⟧) ^ μ.card *
        (∏' i : ℕ, Ring.inverse ((1 - (X : R⟦X⟧) ^ ((i + 1) * c)) ^ (c - 1))) *
        (∏' j : ℕ, Ring.inverse (1 - (X : R⟦X⟧) ^ ((j + 1) * c) * C t)) :=
  tsum_parCore_hMinus_of_rat_equidist hc hμ
    (fun _ hq n ↦ sum_parCoreFinset_pow_hPlus_eq_hMinus hc μ Polynomial.X hq n) hx t

/-- **Theorem 3.2 (`main theorem`, combined)**: simultaneous unconditional bivariate
generating-series formulas for `hPlus x c` (`x ≠ ⊤`) and `hMinus x c` (`0 < x`). -/
theorem tsum_parCore_hPlus_and_hMinus {c : ℕ} (hc : 0 < c) {μ : YoungDiagram} (hμ : μ.IsCore c) :
    (∀ x : ℝ≥0∞, x ≠ ⊤ → ∀ t : R,
        (∑' lam : {lam : YoungDiagram // IsCCoreOf c lam μ},
            (X : R⟦X⟧) ^ lam.1.card * C (t ^ (hPlus x c lam.1))) =
          (X : R⟦X⟧) ^ μ.card *
            (∏' i : ℕ, Ring.inverse ((1 - (X : R⟦X⟧) ^ ((i + 1) * c)) ^ (c - 1))) *
            (∏' j : ℕ, Ring.inverse (1 - (X : R⟦X⟧) ^ ((j + 1) * c) * C t))) ∧
      (∀ x : ℝ≥0∞, 0 < x → ∀ t : R,
        (∑' lam : {lam : YoungDiagram // IsCCoreOf c lam μ},
            (X : R⟦X⟧) ^ lam.1.card * C (t ^ (hMinus x c lam.1))) =
          (X : R⟦X⟧) ^ μ.card *
            (∏' i : ℕ, Ring.inverse ((1 - (X : R⟦X⟧) ^ ((i + 1) * c)) ^ (c - 1))) *
            (∏' j : ℕ, Ring.inverse (1 - (X : R⟦X⟧) ^ ((j + 1) * c) * C t))) :=
  ⟨fun _ hx t ↦ tsum_parCore_hPlus hc hμ hx t, fun _ hx t ↦ tsum_parCore_hMinus hc hμ hx t⟩

/-- Real-parameter specialization of Theorem 3.2 (`main theorem`) for `hPlus` (`0 ≤ x`). -/
theorem tsum_parCore_hPlus_ofReal {c : ℕ} (hc : 0 < c) {μ : YoungDiagram} (hμ : μ.IsCore c)
    (x : ℝ) (t : R) :
    (∑' lam : {lam : YoungDiagram // IsCCoreOf c lam μ},
        (X : R⟦X⟧) ^ lam.1.card * C (t ^ (hPlus (ENNReal.ofReal x) c lam.1))) =
      (X : R⟦X⟧) ^ μ.card *
        (∏' i : ℕ, Ring.inverse ((1 - (X : R⟦X⟧) ^ ((i + 1) * c)) ^ (c - 1))) *
        (∏' j : ℕ, Ring.inverse (1 - (X : R⟦X⟧) ^ ((j + 1) * c) * C t)) :=
  tsum_parCore_hPlus hc hμ ENNReal.ofReal_ne_top t

/-- Real-parameter specialization of Theorem 3.2 (`main theorem`) for `hMinus` (`0 < x`). -/
theorem tsum_parCore_hMinus_ofReal {c : ℕ} (hc : 0 < c) {μ : YoungDiagram} (hμ : μ.IsCore c)
    {x : ℝ} (hx : 0 < x) (t : R) :
    (∑' lam : {lam : YoungDiagram // IsCCoreOf c lam μ},
        (X : R⟦X⟧) ^ lam.1.card * C (t ^ (hMinus (ENNReal.ofReal x) c lam.1))) =
      (X : R⟦X⟧) ^ μ.card *
        (∏' i : ℕ, Ring.inverse ((1 - (X : R⟦X⟧) ^ ((i + 1) * c)) ^ (c - 1))) *
        (∏' j : ℕ, Ring.inverse (1 - (X : R⟦X⟧) ^ ((j + 1) * c) * C t)) :=
  tsum_parCore_hMinus hc hμ (ENNReal.ofReal_pos.mpr hx) t

/-! ### 3. Corollary 3.6 and the Buryak–Feigin–Nakajima combinatorial formula -/

/-- **Corollary 3.6**: when `0 < s`, `0 < c`, and `r + s ∣ c`,
$$\sum_{\lambda \in \mathrm{Par}} q^{|\lambda|} t^{\mathrm{crit}^+_{r/s, c}(\lambda)} =
  \left(\prod_{\substack{i \ge 1 \\ c \nmid i}} \frac{1}{1 - q^i}\right)
  \left(\prod_{i \ge 1} \frac{1}{1 - q^{i c} t}\right)$$
in `R⟦X⟧` (`q = X`). Taking `c = r + s` yields the Buryak–Feigin–Nakajima formula (eq. (1)). -/
theorem tsum_youngDiagram_card_critPlus_of_add_dvd {r s c : ℕ} (hs : 0 < s) (hc : 0 < c)
    (hdvd : r + s ∣ c) (t : R) :
    (∑' lam : YoungDiagram, (X : R⟦X⟧) ^ lam.card * C (t ^ (critPlus r s c lam))) =
      (∏' i : ℕ, if c ∣ (i + 1) then 1 else Ring.inverse (1 - (X : R⟦X⟧) ^ (i + 1))) *
        (∏' i : ℕ, Ring.inverse (1 - (X : R⟦X⟧) ^ ((i + 1) * c) * C t)) := by
  refine tsum_youngDiagram_card_critPlus_of_parCore hc r s t fun μ hμ ↦ ?_
  have hdiv : (r : ℝ≥0∞) / (s : ℝ≥0∞) ≠ ⊤ :=
    (ENNReal.div_lt_top (ENNReal.natCast_ne_top r) (Nat.cast_ne_zero.mpr hs.ne')).ne_top
  simp_rw [← hPlus_div_eq_critPlus_of_add_dvd hs hdvd]
  exact tsum_parCore_hPlus hc hμ hdiv t

/-- Dual `critMinus` form of Corollary 3.6 / Buryak–Feigin–Nakajima eq. (1) (`L234`): when `0 < r`,
`0 < c`, and `r + s ∣ c` (including `s = 0` and `c = r + s`),
$$\sum_{\lambda \in \mathrm{Par}} q^{|\lambda|} t^{\mathrm{crit}^-_{r/s, c}(\lambda)} =
  \left(\prod_{\substack{i \ge 1 \\ c \nmid i}} \frac{1}{1 - q^i}\right)
  \left(\prod_{i \ge 1} \frac{1}{1 - q^{i c} t}\right)$$
in `R⟦X⟧` (`q = X`). -/
theorem tsum_youngDiagram_card_critMinus_of_add_dvd {r s c : ℕ} (hr : 0 < r) (hc : 0 < c)
    (hdvd : r + s ∣ c) (t : R) :
    (∑' lam : YoungDiagram, (X : R⟦X⟧) ^ lam.card * C (t ^ (critMinus r s c lam))) =
      (∏' i : ℕ, if c ∣ (i + 1) then 1 else Ring.inverse (1 - (X : R⟦X⟧) ^ (i + 1))) *
        (∏' i : ℕ, Ring.inverse (1 - (X : R⟦X⟧) ^ ((i + 1) * c) * C t)) := by
  have heq : (∑' lam : YoungDiagram, (X : R⟦X⟧) ^ lam.card * C (t ^ (critMinus r s c lam))) =
      ∑' lam : YoungDiagram, (X : R⟦X⟧) ^ lam.card * C (t ^ (critPlus s r c lam)) := by
    conv_rhs =>
      rw [← Equiv.tsum_eq ⟨YoungDiagram.transpose, YoungDiagram.transpose,
        YoungDiagram.transpose_transpose, YoungDiagram.transpose_transpose⟩
        (fun lam : YoungDiagram ↦ (X : R⟦X⟧) ^ lam.card * C (t ^ (critPlus s r c lam)))]
    refine tsum_congr fun lam ↦ ?_
    simp only [Equiv.coe_fn_mk, YoungDiagram.card_transpose, critPlus_transpose]
  rw [heq]
  exact tsum_youngDiagram_card_critPlus_of_add_dvd hr hc (add_comm r s ▸ hdvd) t

end MainGeneratingSeries

end Papers.arxiv_2208_09310
end
