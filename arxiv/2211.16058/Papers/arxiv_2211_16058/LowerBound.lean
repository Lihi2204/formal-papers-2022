module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Mordechai Etkind, Nir Lev, "Functions
   tiling simultaneously with two arithmetic progressions", arXiv:2211.16058,
   https://arxiv.org/abs/2211.16058, DOI: https://doi.org/10.1112/plms.12570. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16058.TreeRepresentation
import Papers.arxiv_2211_16058.BoundedSupport
import Papers.arxiv_2211_16058.Construction
import Papers.arxiv_2211_16058.IntegerTiling

/-!
# Sharp Support-Measure Lower Bound for Incommensurable Tilings

The strict support-measure lower bound for positive coprime integer tiling levels (`thmA2_4`),
the combined proportionality and `α + β` support-measure lower bound for integrable, nonnegative,
or bounded-support tilers (`corA2_2`), and positive and sharpness witnesses for Etkind & Lev,
*Functions tiling simultaneously with two arithmetic progressions*, Section 7 (Subsection 7.8) and
Section 2.

## Main declarations

- Sharp lower bound for coprime integer levels: `Papers.arxiv_2211_16058.thmA2_4`.
- Combined proportionality & support bound: `Papers.arxiv_2211_16058.corA2_2`.
- Positive & sharpness witnesses: `Papers.arxiv_2211_16058.boxConv_one_sqrt_two_simultaneousTile`,
  `Papers.arxiv_2211_16058.thmA2_4_witness_sqrt_two`,
  `Papers.arxiv_2211_16058.corA2_2_commensurable_witness`,
  `Papers.arxiv_2211_16058.simultaneousTile_zero_zero`.

## Source correspondence

- : `Papers.arxiv_2211_16058.thmA2_4`
- : `Papers.arxiv_2211_16058.corA2_2`

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2211_16058

section LowerBoundTheorem

private lemma ae_eq_const_of_setLIntegral_le {γ : ℝ} [Fact (0 < γ)] {S : Set (AddCircle γ)}
    (hS : MeasurableSet S) {g : AddCircle γ → ℝ≥0∞} (hg : Measurable g) {c : ℕ}
    (hc_le : ∀ x ∈ S, (c : ℝ≥0∞) ≤ g x) (hint : ∫⁻ x in S, g x ≤ (c : ℝ≥0∞) * volume S) :
    MeasurableSet {x ∈ S | g x = (c : ℝ≥0∞)} ∧ {x ∈ S | g x = (c : ℝ≥0∞)} ⊆ S ∧
      volume (S \ {x ∈ S | g x = (c : ℝ≥0∞)}) = 0 := by
  let S₀ := {x ∈ S | g x = (c : ℝ≥0∞)}
  have hdecomp : ∫⁻ x in S, g x = (c : ℝ≥0∞) * volume S + ∫⁻ x in S, (g x - (c : ℝ≥0∞)) := by
    rw [← setLIntegral_const S (c : ℝ≥0∞),
      ← lintegral_add_left (measurable_const : Measurable fun _ : AddCircle γ ↦ (c : ℝ≥0∞))]
    exact setLIntegral_congr_fun hS fun x hx ↦ (add_tsub_cancel_of_le (hc_le x hx)).symm
  have hc_fin : (c : ℝ≥0∞) * volume S ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top c) (circle_subset_measure_ne_top S)
  have hsub_zero : ∫⁻ x in S, (g x - (c : ℝ≥0∞)) = 0 := by
    rw [hdecomp] at hint
    exact le_antisymm ((WithTop.add_le_add_iff_left hc_fin).mp
      (hint.trans (le_of_eq (add_zero _).symm))) bot_le
  have hae := (setLIntegral_eq_zero_iff hS (hg.sub measurable_const)).mp hsub_zero
  have hnull : volume (S \ S₀) = 0 := measure_mono_null
    (fun x hx ↦ show ¬ (x ∈ S → g x - (c : ℝ≥0∞) = 0) from
      fun h ↦ hx.2 ⟨hx.1, le_antisymm (tsub_eq_zero_iff_le.mp (h hx.1)) (hc_le x hx.1)⟩)
    (ae_iff.mp hae)
  exact ⟨hS.inter (hg (measurableSet_singleton _)), fun _ hx ↦ hx.1, hnull⟩

private lemma massPair_ae_eq_indicator_of_full_count {α β : ℝ} [Fact (0 < α)] [Fact (0 < β)]
    (hirr : Irrational (α / β)) {Ω : Set ℝ} (hΩ : MeasurableSet Ω) (hfin : FiniteDegrees α β Ω)
    {p q : ℕ} {JL₀ : Set (AddCircle α)} {JR₀ : Set (AddCircle β)}
    (hJL₀_sub : JL₀ ⊆ totalJumpLeft α β Ω) (hJR₀_sub : JR₀ ⊆ totalJumpRight α β Ω)
    (hJL₀_null : volume (totalJumpLeft α β Ω \ JL₀) = 0)
    (hJR₀_null : volume (totalJumpRight α β Ω \ JR₀) = 0)
    (hcntL : ∀ v ∈ Sum.inl '' JL₀ ∪ Sum.inr '' JR₀, compLeftCount α β Ω v = q)
    (hcntR : ∀ v ∈ Sum.inl '' JL₀ ∪ Sum.inr '' JR₀, compRightCount α β Ω v = p)
    (cA cB : ℝ≥0∞) (k_val : ℕ)
    (hval : ∀ v ∈ Sum.inl '' JL₀ ∪ Sum.inr '' JR₀,
      cA * (compLeftCount α β Ω v : ℝ≥0∞) + cB * (compRightCount α β Ω v : ℝ≥0∞) =
        (k_val : ℝ≥0∞)) :
    (massPair α β Ω cA cB (p + q)).1 =ᵐ[volume] JL₀.indicator (fun _ ↦ (k_val : ℝ≥0∞)) ∧
      (massPair α β Ω cA cB (p + q)).2 =ᵐ[volume] JR₀.indicator (fun _ ↦ (k_val : ℝ≥0∞)) := by
  obtain ⟨_, _, _, _, hV₀A_null, hV₀B_null⟩ :=
    Jnull hirr hΩ hfin hJL₀_sub hJR₀_sub hJL₀_null hJR₀_null
  have hv_tot : ∀ {v}, v ∈ Sum.inl '' JL₀ ∪ Sum.inr '' JR₀ → v ∈ totalJumpSet α β Ω := fun h ↦ by
    rw [totalJumpSet_eq_union]
    rcases h with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · exact Or.inl ⟨a, hJL₀_sub ha, rfl⟩
    · exact Or.inr ⟨b, hJR₀_sub hb, rfl⟩
  have hnot := massPair_eq_zero_of_notMem_finiteTreeVerts hirr hfin cA cB (p + q)
  have hpt : ∀ {u : AddCircle α ⊕ AddCircle β},
      ((inducedGraph α β Ω).connectedComponentMk u).supp.Finite ∧
        ((inducedGraph α β Ω).connectedComponentMk u).toSimpleGraph.IsTree →
      u ∈ activeVerts α β Ω →
      ∀ {v}, v ∈ ((inducedGraph α β Ω).connectedComponentMk u).supp →
      v ∈ Sum.inl '' JL₀ ∪ Sum.inr '' JR₀ →
      (match u with
        | .inl a => (massPair α β Ω cA cB (p + q)).1 a
        | .inr b => (massPair α β Ω cA cB (p + q)).2 b) =
        if u = v then (k_val : ℝ≥0∞) else 0 := by
    intro u hc_ft hu_act v hv_s hv_0
    let c := (inducedGraph α β Ω).connectedComponentMk u
    have hmk : (inducedGraph α β Ω).connectedComponentMk v = c :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hv_s
    have hv_fin : ((inducedGraph α β Ω).connectedComponentMk v).supp.Finite := by
      rw [hmk]; exact hc_ft.1
    have hcard : c.supp.ncard = p + q := by
      have hs := compLeftCount_add_compRightCount_eq hv_fin
      rw [hmk, hcntL v hv_0, hcntR v hv_0] at hs; omega
    obtain ⟨k, hkJ⟩ := mem_totalJumpSet_iff.mp (hv_tot hv_0)
    have hk_le : k + 1 ≤ p + q := hcard ▸ ((JRep hirr hfin).1 c hc_ft.1 hc_ft.2
      ⟨u, SimpleGraph.ConnectedComponent.connectedComponentMk_mem, hu_act⟩).2.2 v k hv_s hkJ |>.1
    obtain ⟨_, _, _, hspec⟩ := massPair_comp_invariant Fact.out Fact.out hirr hfin cA cB
      hc_ft.1 hc_ft.2 ⟨u, SimpleGraph.ConnectedComponent.connectedComponentMk_mem, hu_act⟩
    have hs := hspec v k hv_s hkJ (p + q) hk_le
    by_cases huv : u = v
    · subst huv; rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      have hres := hs.2.2.trans (hval _ hv_0)
      rcases u with a | b <;>
        simpa [compLeftCount_def, compRightCount_def, hmk] using hres
    · rw [ite_eq_right_of_eq_false _ _ (eq_false huv)]; rcases u with a | b
      · exact hs.1 a SimpleGraph.ConnectedComponent.connectedComponentMk_mem huv
      · exact hs.2.1 b SimpleGraph.ConnectedComponent.connectedComponentMk_mem huv
  have hV₀A_ae : ∀ᵐ a ∂volume, a ∈ finiteTreeVertsLeft α β Ω →
      ∃ v ∈ ((inducedGraph α β Ω).connectedComponentMk (.inl a)).supp,
        v ∈ Sum.inl '' JL₀ ∪ Sum.inr '' JR₀ := by
    rw [ae_iff]
    refine measure_mono_null (fun a ha ↦ ?_) hV₀A_null
    push Not at ha; exact ⟨ha.1, fun ⟨_, v, hv₁, hv₂⟩ ↦ ha.2 v hv₁ hv₂⟩
  have hV₀B_ae : ∀ᵐ b ∂volume, b ∈ finiteTreeVertsRight α β Ω →
      ∃ v ∈ ((inducedGraph α β Ω).connectedComponentMk (.inr b)).supp,
        v ∈ Sum.inl '' JL₀ ∪ Sum.inr '' JR₀ := by
    rw [ae_iff]
    refine measure_mono_null (fun b hb ↦ ?_) hV₀B_null
    push Not at hb; exact ⟨hb.1, fun ⟨_, v, hv₁, hv₂⟩ ↦ hb.2 v hv₁ hv₂⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [hV₀A_ae] with a ha_ex
    by_cases ha_A' : a ∈ finiteTreeVertsLeft α β Ω
    · have ha_A'' := mem_finiteTreeVertsLeft_iff.mp ha_A'
      obtain ⟨v, hv_s, hv_0⟩ := ha_ex ha_A'
      have hres := hpt ha_A''.2 (mem_activeVerts_iff.mpr (Or.inl ⟨a, ha_A''.1, rfl⟩)) hv_s hv_0
      by_cases ha_JL₀ : a ∈ JL₀
      · have heq : Sum.inl a = v := by
          obtain ⟨⟨_, _, hv₁_uniq⟩, -⟩ := (JRep hirr hfin).1 _ ha_A''.2.1 ha_A''.2.2
            ⟨.inl a, SimpleGraph.ConnectedComponent.connectedComponentMk_mem,
              mem_activeVerts_iff.mpr (Or.inl ⟨a, ha_A''.1, rfl⟩)⟩
          exact (hv₁_uniq (.inl a) ⟨SimpleGraph.ConnectedComponent.connectedComponentMk_mem,
            by rw [totalJumpSet_eq_union]; exact Or.inl ⟨a, hJL₀_sub ha_JL₀, rfl⟩⟩).trans
            (hv₁_uniq v ⟨hv_s, hv_tot hv_0⟩).symm
        rw [Set.indicator_of_mem ha_JL₀]
        exact hres.trans (ite_eq_left_of_eq_true _ _ (eq_true heq))
      · have hne : Sum.inl a ≠ v := fun h ↦ by
          rcases hv_0 with ⟨a', ha', heq⟩ | ⟨_, _, h'⟩
          · exact ha_JL₀ ((Sum.inl.inj (h.trans heq.symm)) ▸ ha')
          · exact Sum.inr_ne_inl (h'.trans h.symm)
        rw [Set.indicator_of_notMem ha_JL₀]
        exact hres.trans (ite_eq_right_of_eq_false _ _ (eq_false hne))
    · rw [hnot.1 a ha_A', Set.indicator_of_notMem fun h ↦
        ha_A' (totalJumpLeft_subset_finiteTreeVertsLeft hirr hfin (hJL₀_sub h))]
  · filter_upwards [hV₀B_ae] with b hb_ex
    by_cases hb_B' : b ∈ finiteTreeVertsRight α β Ω
    · have hb_B'' := mem_finiteTreeVertsRight_iff.mp hb_B'
      obtain ⟨v, hv_s, hv_0⟩ := hb_ex hb_B'
      have hres := hpt hb_B''.2 (mem_activeVerts_iff.mpr (Or.inr ⟨b, hb_B''.1, rfl⟩)) hv_s hv_0
      by_cases hb_JR₀ : b ∈ JR₀
      · have heq : Sum.inr b = v := by
          obtain ⟨⟨_, _, hv₁_uniq⟩, -⟩ := (JRep hirr hfin).1 _ hb_B''.2.1 hb_B''.2.2
            ⟨.inr b, SimpleGraph.ConnectedComponent.connectedComponentMk_mem,
              mem_activeVerts_iff.mpr (Or.inr ⟨b, hb_B''.1, rfl⟩)⟩
          exact (hv₁_uniq (.inr b) ⟨SimpleGraph.ConnectedComponent.connectedComponentMk_mem,
            by rw [totalJumpSet_eq_union]; exact Or.inr ⟨b, hJR₀_sub hb_JR₀, rfl⟩⟩).trans
            (hv₁_uniq v ⟨hv_s, hv_tot hv_0⟩).symm
        rw [Set.indicator_of_mem hb_JR₀]
        exact hres.trans (ite_eq_left_of_eq_true _ _ (eq_true heq))
      · have hne : Sum.inr b ≠ v := fun h ↦ by
          rcases hv_0 with ⟨_, _, h'⟩ | ⟨b', hb', heq⟩
          · exact Sum.inl_ne_inr (h'.trans h.symm)
          · exact hb_JR₀ ((Sum.inr.inj (h.trans heq.symm)) ▸ hb')
        rw [Set.indicator_of_notMem hb_JR₀]
        exact hres.trans (ite_eq_right_of_eq_false _ _ (eq_false hne))
    · rw [hnot.2 b hb_B', Set.indicator_of_notMem fun h ↦
        hb_B' (totalJumpRight_subset_finiteTreeVertsRight hirr hfin (hJR₀_sub h))]

private lemma measure_finiteTreeVerts_eq_of_full_count {α β : ℝ} [Fact (0 < α)] [Fact (0 < β)]
    (hirr : Irrational (α / β)) {Ω : Set ℝ} (hΩ : MeasurableSet Ω) (hfin : FiniteDegrees α β Ω)
    {p q : ℕ} {JL₀ : Set (AddCircle α)} {JR₀ : Set (AddCircle β)}
    (hJL₀_sub : JL₀ ⊆ totalJumpLeft α β Ω) (hJR₀_sub : JR₀ ⊆ totalJumpRight α β Ω)
    (hJL₀_meas : MeasurableSet JL₀) (hJR₀_meas : MeasurableSet JR₀)
    (hJL₀_null : volume (totalJumpLeft α β Ω \ JL₀) = 0)
    (hJR₀_null : volume (totalJumpRight α β Ω \ JR₀) = 0)
    (hcntL : ∀ v ∈ Sum.inl '' JL₀ ∪ Sum.inr '' JR₀, compLeftCount α β Ω v = q)
    (hcntR : ∀ v ∈ Sum.inl '' JL₀ ∪ Sum.inr '' JR₀, compRightCount α β Ω v = p) :
    volume (finiteTreeVertsLeft α β Ω) =
        (q : ℝ≥0∞) * (volume (totalJumpLeft α β Ω) + volume (totalJumpRight α β Ω)) ∧
      volume (finiteTreeVertsRight α β Ω) =
        (p : ℝ≥0∞) * (volume (totalJumpLeft α β Ω) + volume (totalJumpRight α β Ω)) := by
  have hside : ∀ (cA cB : ℝ≥0∞) (k_val : ℕ),
      (∀ v ∈ Sum.inl '' JL₀ ∪ Sum.inr '' JR₀,
        cA * (compLeftCount α β Ω v : ℝ≥0∞) + cB * (compRightCount α β Ω v : ℝ≥0∞) =
          (k_val : ℝ≥0∞)) →
      cA * volume (finiteTreeVertsLeft α β Ω) + cB * volume (finiteTreeVertsRight α β Ω) =
        (k_val : ℝ≥0∞) * (volume (totalJumpLeft α β Ω) + volume (totalJumpRight α β Ω)) := by
    intro cA cB k_val hval
    classical
    obtain ⟨haeL, haeR⟩ := massPair_ae_eq_indicator_of_full_count hirr hΩ hfin hJL₀_sub hJR₀_sub
      hJL₀_null hJR₀_null hcntL hcntR cA cB k_val hval
    have hJL₀_vol : volume JL₀ = volume (totalJumpLeft α β Ω) :=
      le_antisymm (measure_mono hJL₀_sub)
        ((measure_mono (t := JL₀ ∪ (totalJumpLeft α β Ω \ JL₀)) fun x hx ↦
          (em (x ∈ JL₀)).elim Or.inl fun h ↦ Or.inr ⟨hx, h⟩).trans
          ((measure_union_le _ _).trans_eq (by rw [hJL₀_null, add_zero])))
    have hJR₀_vol : volume JR₀ = volume (totalJumpRight α β Ω) :=
      le_antisymm (measure_mono hJR₀_sub)
        ((measure_mono (t := JR₀ ∪ (totalJumpRight α β Ω \ JR₀)) fun x hx ↦
          (em (x ∈ JR₀)).elim Or.inl fun h ↦ Or.inr ⟨hx, h⟩).trans
          ((measure_union_le _ _).trans_eq (by rw [hJR₀_null, add_zero])))
    have hcons := massPair_lintegral_eq hirr hΩ hfin cA cB (p + q)
    rw [lintegral_congr_ae haeL, lintegral_congr_ae haeR, lintegral_indicator hJL₀_meas,
      lintegral_indicator hJR₀_meas, setLIntegral_const, setLIntegral_const,
      hJL₀_vol, hJR₀_vol, ← mul_add] at hcons
    exact hcons.symm
  refine ⟨?_, ?_⟩
  · simpa using hside 1 0 q (fun v hv ↦ by simp [hcntL v hv])
  · simpa using hside 0 1 p (fun v hv ↦ by simp [hcntR v hv])

private lemma exists_full_jump_const_of_side {α β : ℝ} [Fact (0 < α)] [Fact (0 < β)]
    (hirr : Irrational (α / β)) {Ω : Set ℝ} (hΩ : MeasurableSet Ω) (hfin : FiniteDegrees α β Ω)
    {cA cB : ℝ≥0∞} (k_val : ℕ)
    (hleL : ∀ a ∈ totalJumpLeft α β Ω,
      (k_val : ℝ≥0∞) ≤ cA * (compLeftCount α β Ω (.inl a) : ℝ≥0∞) +
        cB * (compRightCount α β Ω (.inl a) : ℝ≥0∞))
    (hleR : ∀ b ∈ totalJumpRight α β Ω,
      (k_val : ℝ≥0∞) ≤ cA * (compLeftCount α β Ω (.inr b) : ℝ≥0∞) +
        cB * (compRightCount α β Ω (.inr b) : ℝ≥0∞))
    (heq : cA * volume (finiteTreeVertsLeft α β Ω) + cB * volume (finiteTreeVertsRight α β Ω) =
      (k_val : ℝ≥0∞) * (volume (totalJumpLeft α β Ω) + volume (totalJumpRight α β Ω))) :
    ∃ (JL₀ : Set (AddCircle α)) (JR₀ : Set (AddCircle β)),
      JL₀ ⊆ totalJumpLeft α β Ω ∧ JR₀ ⊆ totalJumpRight α β Ω ∧
      MeasurableSet JL₀ ∧ MeasurableSet JR₀ ∧
      volume (totalJumpLeft α β Ω \ JL₀) = 0 ∧ volume (totalJumpRight α β Ω \ JR₀) = 0 ∧
      (∀ a ∈ JL₀, cA * (compLeftCount α β Ω (.inl a) : ℝ≥0∞) +
        cB * (compRightCount α β Ω (.inl a) : ℝ≥0∞) = (k_val : ℝ≥0∞)) ∧
      (∀ b ∈ JR₀, cA * (compLeftCount α β Ω (.inr b) : ℝ≥0∞) +
        cB * (compRightCount α β Ω (.inr b) : ℝ≥0∞) = (k_val : ℝ≥0∞)) := by
  have hα : 0 < α := Fact.out; have hβ : 0 < β := Fact.out
  have hmeas := massPair_measurable hα hβ hirr hΩ hfin cA cB
  have hmJL := measurableSet_totalJumpLeft hα hβ hΩ
  have hmJR := measurableSet_totalJumpRight hα hβ hΩ
  let gL : AddCircle α → ℝ≥0∞ := fun a ↦ ⨆ N : ℕ, ⨅ n : ℕ, (massPair α β Ω cA cB (N + n)).1 a
  let gR : AddCircle β → ℝ≥0∞ := fun b ↦ ⨆ N : ℕ, ⨅ n : ℕ, (massPair α β Ω cA cB (N + n)).2 b
  have hgL_meas : Measurable gL := Measurable.iSup fun N ↦ Measurable.iInf fun n ↦ (hmeas (N + n)).1
  have hgR_meas : Measurable gR := Measurable.iSup fun N ↦ Measurable.iInf fun n ↦ (hmeas (N + n)).2
  have hg_eq : ∀ {v : AddCircle α ⊕ AddCircle β}, v ∈ totalJumpSet α β Ω →
      (match v with | .inl a => gL a | .inr b => gR b) =
        cA * (compLeftCount α β Ω v : ℝ≥0∞) + cB * (compRightCount α β Ω v : ℝ≥0∞) := by
    intro v hv
    let N₀ := ((inducedGraph α β Ω).connectedComponentMk v).supp.ncard
    rcases v with a | b
    · exact le_antisymm
        (iSup_le fun N ↦ iInf_le_of_le N₀
          (massPair_at_mem_totalJumpSet hα hβ hirr hfin cA cB hv (N + N₀) (by omega)).le)
        (le_iSup_of_le N₀ (le_iInf fun n ↦
          (massPair_at_mem_totalJumpSet hα hβ hirr hfin cA cB hv (N₀ + n) (by omega)).ge))
    · exact le_antisymm
        (iSup_le fun N ↦ iInf_le_of_le N₀
          (massPair_at_mem_totalJumpSet hα hβ hirr hfin cA cB hv (N + N₀) (by omega)).le)
        (le_iSup_of_le N₀ (le_iInf fun n ↦
          (massPair_at_mem_totalJumpSet hα hβ hirr hfin cA cB hv (N₀ + n) (by omega)).ge))
  have hgL_eq : ∀ a ∈ totalJumpLeft α β Ω, gL a =
      cA * (compLeftCount α β Ω (.inl a) : ℝ≥0∞) +
        cB * (compRightCount α β Ω (.inl a) : ℝ≥0∞) :=
    fun a ha ↦ hg_eq (v := .inl a) (by rw [totalJumpSet_eq_union]; exact Or.inl ⟨a, ha, rfl⟩)
  have hgR_eq : ∀ b ∈ totalJumpRight α β Ω, gR b =
      cA * (compLeftCount α β Ω (.inr b) : ℝ≥0∞) +
        cB * (compRightCount α β Ω (.inr b) : ℝ≥0∞) :=
    fun b hb ↦ hg_eq (v := .inr b) (by rw [totalJumpSet_eq_union]; exact Or.inr ⟨b, hb, rfl⟩)
  have hsum_le : (∫⁻ a in totalJumpLeft α β Ω, gL a) + (∫⁻ b in totalJumpRight α β Ω, gR b) ≤
      (k_val : ℝ≥0∞) * volume (totalJumpLeft α β Ω) +
        (k_val : ℝ≥0∞) * volume (totalJumpRight α β Ω) := by
    rw [← mul_add, ← heq, setLIntegral_congr_fun hmJL hgL_eq, setLIntegral_congr_fun hmJR hgR_eq]
    exact lintegral_massPair_liminf_le hirr hΩ hfin cA cB
  have hk_L : (k_val : ℝ≥0∞) * volume (totalJumpLeft α β Ω) ≤
      ∫⁻ a in totalJumpLeft α β Ω, gL a := by
    rw [← setLIntegral_const (totalJumpLeft α β Ω) (k_val : ℝ≥0∞)]
    exact setLIntegral_mono_ae' hmJL (ae_of_all _ fun a ha ↦ (hleL a ha).trans (hgL_eq a ha).ge)
  have hk_R : (k_val : ℝ≥0∞) * volume (totalJumpRight α β Ω) ≤
      ∫⁻ b in totalJumpRight α β Ω, gR b := by
    rw [← setLIntegral_const (totalJumpRight α β Ω) (k_val : ℝ≥0∞)]
    exact setLIntegral_mono_ae' hmJR (ae_of_all _ fun b hb ↦ (hleR b hb).trans (hgR_eq b hb).ge)
  have hintL : ∫⁻ a in totalJumpLeft α β Ω, gL a ≤ (k_val : ℝ≥0∞) * volume (totalJumpLeft α β Ω) :=
    (WithTop.add_le_add_iff_right (ENNReal.mul_ne_top (ENNReal.natCast_ne_top k_val)
      (circle_subset_measure_ne_top (totalJumpRight α β Ω)))).mp
      ((add_le_add_right hk_R (∫⁻ a in totalJumpLeft α β Ω, gL a)).trans hsum_le)
  have hintR : ∫⁻ b in totalJumpRight α β Ω, gR b ≤
      (k_val : ℝ≥0∞) * volume (totalJumpRight α β Ω) :=
    (WithTop.add_le_add_iff_left (ENNReal.mul_ne_top (ENNReal.natCast_ne_top k_val)
      (circle_subset_measure_ne_top (totalJumpLeft α β Ω)))).mp
      ((add_le_add_left hk_L (∫⁻ b in totalJumpRight α β Ω, gR b)).trans hsum_le)
  obtain ⟨hm₀L, hsubL, hnullL⟩ := ae_eq_const_of_setLIntegral_le hmJL hgL_meas
    (fun a ha ↦ (hleL a ha).trans (hgL_eq a ha).ge) hintL
  obtain ⟨hm₀R, hsubR, hnullR⟩ := ae_eq_const_of_setLIntegral_le hmJR hgR_meas
    (fun b hb ↦ (hleR b hb).trans (hgR_eq b hb).ge) hintR
  exact ⟨{a ∈ totalJumpLeft α β Ω | gL a = k_val}, {b ∈ totalJumpRight α β Ω | gR b = k_val},
    hsubL, hsubR, hm₀L, hm₀R, hnullL, hnullR,
    fun a ha ↦ (hgL_eq a ha.1).symm.trans ha.2, fun b hb ↦ (hgR_eq b hb.1).symm.trans hb.2⟩

/-- **Sharp support-measure lower bound for positive coprime integer levels**: if `0 < α`, `0 < β`,
`Irrational (α / β)`, `p, q : ℕ` are positive and coprime, and a measurable function `f : ℝ → ℂ`
satisfies `SimultaneousTile f α β (p : ℂ) (q : ℂ)`, then
`ENNReal.ofReal (α + β - min (α / (q : ℝ)) (β / (p : ℝ))) < volume (Function.support f)`. -/
theorem thmA2_4 {f : ℝ → ℂ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hirr : Irrational (α / β))
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q)
    (hf₀ : Measurable f) (htile₀ : SimultaneousTile f α β (p : ℂ) (q : ℂ)) :
    ENNReal.ofReal (α + β - min (α / (q : ℝ)) (β / (p : ℝ))) < volume (Function.support f) := by
  by_contra hlt; push Not at hlt
  have hsupp₀_fin : volume (Function.support f) ≠ ⊤ := (hlt.trans_lt ENNReal.ofReal_lt_top).ne
  obtain ⟨g, hg_meas, -, hsupp_sub, hfin, htile, -, hwA, hwB⟩ :=
    lemFinDegTile hα hβ hf₀ hsupp₀_fin htile₀
  let Ω := Function.support g
  have hΩ_meas : MeasurableSet Ω := hg_meas (measurableSet_singleton 0).compl
  have hΩ_le : volume Ω ≤ ENNReal.ofReal (α + β - min (α / (q : ℝ)) (β / (p : ℝ))) :=
    (measure_mono hsupp_sub).trans hlt
  have hΩ_fin : volume Ω ≠ ⊤ := (hΩ_le.trans_lt ENNReal.ofReal_lt_top).ne
  have : Fact (0 < α) := ⟨hα⟩; have : Fact (0 < β) := ⟨hβ⟩
  have hmA_enn : volume (inducedLeftVerts α Ω) = ENNReal.ofReal α := by
    rw [inducedLeftVerts_def,
      htile.left.volume_coe_image_support_eq hg_meas (Nat.cast_ne_zero.mpr hp.ne')]
  have hmB_enn : volume (inducedRightVerts β Ω) = ENNReal.ofReal β := by
    rw [inducedRightVerts_def,
      htile.right.volume_coe_image_support_eq hg_meas (Nat.cast_ne_zero.mpr hq.ne')]
  have hmΩ_le : (volume Ω).toReal ≤ α + β - min (α / (q : ℝ)) (β / (p : ℝ)) := by
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hmin_nn : 0 ≤ α + β - min (α / (q : ℝ)) (β / (p : ℝ)) := by
      have := min_le_left (α / (q : ℝ)) (β / (p : ℝ))
      have := div_le_self hα.le hq1; linarith
    simpa [ENNReal.toReal_ofReal hmin_nn] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hΩ_le
  have hJM := lemJMlower hΩ_meas hΩ_fin hfin
  have hTR := TreeRep hirr hΩ_meas hfin hp hq hcop hwA hwB
  rw [hmA_enn, ENNReal.toReal_ofReal hα.le, hmB_enn, ENNReal.toReal_ofReal hβ.le] at hJM
  have hJ_enn_eq : volume (totalJumpLeft α β Ω) + volume (totalJumpRight α β Ω) =
      ENNReal.ofReal (min (α / (q : ℝ)) (β / (p : ℝ))) := by
    have hfinJ : volume (totalJumpLeft α β Ω) + volume (totalJumpRight α β Ω) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨circle_subset_measure_ne_top _, circle_subset_measure_ne_top _⟩
    rw [← ENNReal.ofReal_toReal hfinJ,
      ENNReal.toReal_add (circle_subset_measure_ne_top _) (circle_subset_measure_ne_top _)]
    congr 1; linarith
  have hTR_enn := TreeRep_ennreal hirr hΩ_meas hfin hcop hwA hwB
  have ⟨hmA', hmB'⟩ := mesAtag hα hβ hirr hΩ_meas hfin
  have hAB_iff : volume (finiteTreeVertsLeft α β Ω) = ENNReal.ofReal α ↔
      volume (finiteTreeVertsRight α β Ω) = ENNReal.ofReal β := by
    rw [← hmA_enn, ← hmB_enn]
    have hdiff : ∀ {γ : ℝ} [Fact (0 < γ)] {S S' : Set (AddCircle γ)}, S' ⊆ S → MeasurableSet S' →
        (volume S' = volume S ↔ volume (S \ S') = 0) := fun hsub hmS' ↦ by
      rw [measure_sdiff hsub hmS'.nullMeasurableSet (circle_subset_measure_ne_top _)]
      exact ⟨fun h ↦ by rw [h, tsub_self],
        fun h ↦ le_antisymm (measure_mono hsub) (tsub_eq_zero_iff_le.mp h)⟩
    rw [hdiff (finiteTreeVertsLeft_subset α β Ω) hmA',
      hdiff (finiteTreeVertsRight_subset α β Ω) hmB']
    exact volume_finiteTreeVertsLeft_eq_iff_right
  have hfull_count : ∃ (JL₀ : Set (AddCircle α)) (JR₀ : Set (AddCircle β)),
      JL₀ ⊆ totalJumpLeft α β Ω ∧ JR₀ ⊆ totalJumpRight α β Ω ∧
      MeasurableSet JL₀ ∧ MeasurableSet JR₀ ∧
      volume (totalJumpLeft α β Ω \ JL₀) = 0 ∧ volume (totalJumpRight α β Ω \ JR₀) = 0 ∧
      (∀ v ∈ Sum.inl '' JL₀ ∪ Sum.inr '' JR₀, compLeftCount α β Ω v = q) ∧
      (∀ v ∈ Sum.inl '' JL₀ ∪ Sum.inr '' JR₀, compRightCount α β Ω v = p) ∧
      volume (finiteTreeVertsLeft α β Ω) = ENNReal.ofReal α ∧
      volume (finiteTreeVertsRight α β Ω) = ENNReal.ofReal β := by
    rcases min_choice (α / (q : ℝ)) (β / (p : ℝ)) with hmin | hmin
    · have h1 : (q : ℝ≥0∞) * (volume (totalJumpLeft α β Ω) + volume (totalJumpRight α β Ω)) =
          ENNReal.ofReal α := by
        rw [hJ_enn_eq, hmin, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp
      have hA'_eq : volume (finiteTreeVertsLeft α β Ω) = ENNReal.ofReal α :=
        le_antisymm (hmA_enn ▸ measure_mono (finiteTreeVertsLeft_subset α β Ω)) (h1 ▸ hTR_enn.1)
      obtain ⟨JL₀, JR₀, hJL₀_s, hJR₀_s, hJL₀_m, hJR₀_m, hJL₀_n, hJR₀_n, hcL, hcR⟩ :=
        exists_full_jump_const_of_side hirr hΩ_meas hfin (cA := 1) (cB := 0) q
          (fun a ha ↦ by simpa using (le_compCount_of_mem_totalJumpSet hirr hfin hcop hwA hwB
            (by rw [totalJumpSet_eq_union]; exact Or.inl ⟨a, ha, rfl⟩)).1)
          (fun b hb ↦ by simpa using (le_compCount_of_mem_totalJumpSet hirr hfin hcop hwA hwB
            (by rw [totalJumpSet_eq_union]; exact Or.inr ⟨b, hb, rfl⟩)).1)
          (by simpa [hA'_eq] using h1.symm)
      refine ⟨JL₀, JR₀, hJL₀_s, hJR₀_s, hJL₀_m, hJR₀_m, hJL₀_n, hJR₀_n,
        fun v hv ↦ by
          rcases hv with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩ <;>
            [simpa using hcL a ha; simpa using hcR b hb],
        fun v hv ↦ ?_, hA'_eq, hAB_iff.mp hA'_eq⟩
      rcases hv with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
      · have hL : compLeftCount α β Ω (.inl a) = q := by simpa using hcL a ha
        have hmul := (compCount_doubleCount hirr hfin hwA hwB
          (by rw [totalJumpSet_eq_union]; exact Or.inl ⟨a, hJL₀_s ha, rfl⟩)).2.2
        rw [hL] at hmul; nlinarith
      · have hL : compLeftCount α β Ω (.inr b) = q := by simpa using hcR b hb
        have hmul := (compCount_doubleCount hirr hfin hwA hwB
          (by rw [totalJumpSet_eq_union]; exact Or.inr ⟨b, hJR₀_s hb, rfl⟩)).2.2
        rw [hL] at hmul; nlinarith
    · have h1 : (p : ℝ≥0∞) * (volume (totalJumpLeft α β Ω) + volume (totalJumpRight α β Ω)) =
          ENNReal.ofReal β := by
        rw [hJ_enn_eq, hmin, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp
      have hB'_eq : volume (finiteTreeVertsRight α β Ω) = ENNReal.ofReal β :=
        le_antisymm (hmB_enn ▸ measure_mono (finiteTreeVertsRight_subset α β Ω)) (h1 ▸ hTR_enn.2)
      obtain ⟨JL₀, JR₀, hJL₀_s, hJR₀_s, hJL₀_m, hJR₀_m, hJL₀_n, hJR₀_n, hcL, hcR⟩ :=
        exists_full_jump_const_of_side hirr hΩ_meas hfin (cA := 0) (cB := 1) p
          (fun a ha ↦ by simpa using (le_compCount_of_mem_totalJumpSet hirr hfin hcop hwA hwB
            (by rw [totalJumpSet_eq_union]; exact Or.inl ⟨a, ha, rfl⟩)).2)
          (fun b hb ↦ by simpa using (le_compCount_of_mem_totalJumpSet hirr hfin hcop hwA hwB
            (by rw [totalJumpSet_eq_union]; exact Or.inr ⟨b, hb, rfl⟩)).2)
          (by simpa [hB'_eq] using h1.symm)
      refine ⟨JL₀, JR₀, hJL₀_s, hJR₀_s, hJL₀_m, hJR₀_m, hJL₀_n, hJR₀_n, fun v hv ↦ ?_,
        fun v hv ↦ by
          rcases hv with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩ <;>
            [simpa using hcL a ha; simpa using hcR b hb],
        hAB_iff.mpr hB'_eq, hB'_eq⟩
      rcases hv with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
      · have hR : compRightCount α β Ω (.inl a) = p := by simpa using hcL a ha
        have hmul := (compCount_doubleCount hirr hfin hwA hwB
          (by rw [totalJumpSet_eq_union]; exact Or.inl ⟨a, hJL₀_s ha, rfl⟩)).2.2
        rw [hR] at hmul; nlinarith
      · have hR : compRightCount α β Ω (.inr b) = p := by simpa using hcR b hb
        have hmul := (compCount_doubleCount hirr hfin hwA hwB
          (by rw [totalJumpSet_eq_union]; exact Or.inr ⟨b, hJR₀_s hb, rfl⟩)).2.2
        rw [hR] at hmul; nlinarith
  obtain ⟨JL₀, JR₀, hJL₀_sub, hJR₀_sub, hJL₀_m, hJR₀_m, hJL₀_n, hJR₀_n,
    hcntL, hcntR, hA'_eq, hB'_eq⟩ := hfull_count
  obtain ⟨hA_vol, hB_vol⟩ := measure_finiteTreeVerts_eq_of_full_count hirr hΩ_meas hfin
    hJL₀_sub hJR₀_sub hJL₀_m hJR₀_m hJL₀_n hJR₀_n hcntL hcntR
  rw [hA'_eq, hJ_enn_eq] at hA_vol; rw [hB'_eq, hJ_enn_eq] at hB_vol
  have hA_real := congrArg ENNReal.toReal hA_vol; have hB_real := congrArg ENNReal.toReal hB_vol
  rw [ENNReal.toReal_ofReal hα.le, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity)] at hA_real
  rw [ENNReal.toReal_ofReal hβ.le, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity)] at hB_real
  exact hirr.ne_rat ((q : ℚ) / (p : ℚ)) (by
    have hmul : (p : ℝ) * α = (q : ℝ) * β := by nlinarith
    push_cast; field_simp [hβ.ne']; linarith)

end LowerBoundTheorem

section CorollaryAndWitnesses

/-- **Proportionality and support lower bound for integrable, nonnegative, or bounded-support
simultaneous tilers**: if `α, β > 0` are rationally independent and a measurable function
`f : ℝ → ℂ` that is integrable, pointwise nonnegative, or boundedly supported satisfies
`SimultaneousTile f α β p q` with `(p, q) ≠ 0`, then `(p, q)` is proportional to `(β, α)` and
`ENNReal.ofReal (α + β) ≤ volume (Function.support f)`. -/
theorem corA2_2 {f : ℝ → ℂ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hirr : Irrational (α / β))
    {p q : ℂ} (hpq : (p, q) ≠ 0) (hf_meas : Measurable f)
    (hf_hyp : Integrable f volume ∨ IsNonnegComplex f ∨ Bornology.IsBounded (Function.support f))
    (htile : SimultaneousTile f α β p q) :
    IsProportionalVec (p, q) ((β : ℂ), (α : ℂ)) ∧
      ENNReal.ofReal (α + β) ≤ volume (Function.support f) := by
  have hprop : IsProportionalVec (p, q) ((β : ℂ), (α : ℂ)) := by
    rcases hf_hyp with hint | hnn | hbdd
    · exact propA2_1 hα hβ hf_meas (Or.inl hint) htile
    · exact propA2_1 hα hβ hf_meas (Or.inr hnn) htile
    · exact htile.isProportionalVec_of_isBounded_support hα hβ hf_meas hbdd
  have hmul_eq : p * (α : ℂ) = q * (β : ℂ) := (isProportionalVec_real_pair_iff hα.ne').mp hprop
  have hp0 : p ≠ 0 := fun hp ↦ hpq (Prod.ext hp
    ((mul_eq_zero.mp (by simpa [hp] using hmul_eq.symm)).resolve_right
      (Complex.ofReal_ne_zero.mpr hβ.ne')))
  have hq0 : q ≠ 0 := fun hq ↦ hpq (Prod.ext
    ((mul_eq_zero.mp (by simpa [hq] using hmul_eq)).resolve_right
      (Complex.ofReal_ne_zero.mpr hα.ne')) hq)
  have hnot_nat : ¬ IsNatProportional p q := fun hnat ↦ by
    obtain ⟨n, m, hn, hm, hnm⟩ := (isNatProportional_iff_exists_pos_mul_eq hp0 hq0).mp hnat
    have h2 : (n : ℂ) * (α : ℂ) = (m : ℂ) * (β : ℂ) := sub_eq_zero.mp
      ((mul_eq_zero.mp (show q * ((n : ℂ) * (α : ℂ) - (m : ℂ) * (β : ℂ)) = 0 by
        calc q * ((n : ℂ) * (α : ℂ) - (m : ℂ) * (β : ℂ))
            = (n : ℂ) * q * (α : ℂ) - (m : ℂ) * (q * (β : ℂ)) := by ring
          _ = (m : ℂ) * p * (α : ℂ) - (m : ℂ) * (p * (α : ℂ)) := by rw [hnm, hmul_eq]
          _ = 0 := by ring)).resolve_left hq0)
    have h3 : (n : ℝ) * α = (m : ℝ) * β := by exact_mod_cast h2
    exact hirr.ne_rat ((m : ℚ) / (n : ℚ)) (by
      push_cast; field_simp [Nat.cast_ne_zero.mpr hn.ne', hβ.ne']; linarith)
  exact ⟨hprop, thmA2_3 hα hβ hirr hnot_nat hf_meas htile⟩

/-- Positive witness for `corA2_2`: `boxConv 1 (Real.sqrt 2)` is continuous, compactly supported,
pointwise nonnegative, simultaneously tiles `ℝ` with rationally independent steps `1` and
`Real.sqrt 2` at proportional levels `(Real.sqrt 2, 1)`, and has support measure
`1 + Real.sqrt 2`. -/
theorem boxConv_one_sqrt_two_simultaneousTile :
    SimultaneousTile (boxConv 1 (Real.sqrt 2)) 1 (Real.sqrt 2) (Real.sqrt 2) 1 ∧
      volume (Function.support (boxConv 1 (Real.sqrt 2))) = ENNReal.ofReal (1 + Real.sqrt 2) := by
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  obtain ⟨-, -, -, -, -, htile⟩ := simultaneousTile_boxConv zero_lt_one hsqrt
  exact ⟨htile, by rw [support_boxConv_eq_Ioo zero_lt_one hsqrt, Real.volume_Ioo, sub_zero]⟩

/-- Positive witness for `thmA2_4`: for `α = Real.sqrt 2`, `β = 1`, and coprime `(p, q) = (1, 1)`,
there exists a measurable simultaneous tile whose support measure lies strictly in the interval
`(α + β - min α β, α + β - min α β + 1 / 2)`. -/
theorem thmA2_4_witness_sqrt_two :
    ∃ f : ℝ → ℂ, Measurable f ∧ SimultaneousTile f (Real.sqrt 2) 1 (1 : ℂ) (1 : ℂ) ∧
      ENNReal.ofReal (Real.sqrt 2 + 1 - min (Real.sqrt 2 / (1 : ℕ)) (1 / (1 : ℕ))) <
        volume (Function.support f) ∧
      volume (Function.support f) <
        ENNReal.ofReal (Real.sqrt 2 + 1 - min (Real.sqrt 2 / (1 : ℕ)) (1 / (1 : ℕ)) + 1 / 2) := by
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hirr : Irrational (Real.sqrt 2 / 1) := by simpa using irrational_sqrt_two
  obtain ⟨Ω, f, -, -, hf_meas, hf_supp, hΩ_lt, htile⟩ :=
    thmA2_5 hsqrt zero_lt_one hirr Nat.one_pos Nat.one_pos (Nat.coprime_one_left 1)
      (by norm_num : (0 : ℝ) < 1 / 2)
  exact ⟨f, hf_meas, by simpa using htile,
    thmA2_4 hsqrt zero_lt_one hirr Nat.one_pos Nat.one_pos (Nat.coprime_one_left 1) hf_meas htile,
    (measure_mono hf_supp).trans_lt hΩ_lt⟩

/-- Sharpness witness for rational independence in `corA2_2`: with commensurable steps `α = 2`
and `β = 2`, there exists a measurable pointwise nonnegative simultaneous tile `f` at nonzero levels
`(2, 2)` whose support `[0, 2)` has measure `2 < 2 + 2`. -/
theorem corA2_2_commensurable_witness :
    ¬ Irrational ((2 : ℝ) / 2) ∧
      ∃ f : ℝ → ℂ, Measurable f ∧ IsNonnegComplex f ∧ SimultaneousTile f 2 2 2 2 ∧
        volume (Function.support f) < ENNReal.ofReal (2 + 2) := by
  refine ⟨by simp, ?_⟩
  obtain ⟨f, hf_m, hf_nn, hf_tile, _, hvol⟩ := thmA4_2 (by decide : 0 < 2) (by decide : 0 < 2)
  exact ⟨f, hf_m, hf_nn, by simpa using hf_tile, by
    rw [hvol, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]; norm_num⟩

/-- Negative witness showing `(p, q) ≠ 0` in `corA2_2` is essential: the zero function
simultaneously tiles `ℝ` with levels `(0, 0)` and empty support. -/
theorem simultaneousTile_zero_zero (α β : ℝ) :
    SimultaneousTile (fun _ : ℝ ↦ (0 : ℂ)) α β 0 0 ∧
      volume (Function.support (fun _ : ℝ ↦ (0 : ℂ))) = 0 :=
  ⟨SimultaneousTile.zero α β, by simp⟩

end CorollaryAndWitnesses

end Papers.arxiv_2211_16058
