module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ari-Pekka Perkkiö, Erick Treviño-Aguilar,
   "Michael selections and Castaing representations with cadlag functions", arXiv:2204.04632,
   https://arxiv.org/abs/2204.04632v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Real.Cardinality
public import Papers.arxiv_2204_04632.Counterexamples
public import Papers.arxiv_2204_04632.Sufficiency

/-!
# Countable Càdlàg Castaing Representations and Main Characterization Theorem

This module formalizes the localized ball-intersection selection construction and countable dense
càdlàg family theorem (Proposition 10) and establishes the main characterization theorem for
càdlàg representations (Theorem 2), both in arbitrary dimension $d$ (sufficiency with continuity
outside $D_1(\Gamma)$ and countable Castaing density) and in dimension $d = 1$ (complete
equivalence using `IsNonOscillatingFromLeftOnConvex`).

## Main declarations

- `Papers.arxiv_2204_04632.exists_cadlagSelection_on_Icc_ball`: existence of a global càdlàg
  selection $y \in \mathsf{D}(\Gamma)$ continuous outside $D_1(\Gamma)$ that stays inside
  $y_0 + 2 \varepsilon \mathbb{B}$ on a closed subinterval $[a, b] \subseteq \Gamma^{-1}(y_0 +
  \varepsilon \mathbb{B})$ with $b \notin D_1(\Gamma)$.
- `Papers.arxiv_2204_04632.exists_countable_cadlagSelections_dense_of_onConvex`,
  `Papers.arxiv_2204_04632.exists_countable_cadlagSelections_dense`: existence of a countable
  family $\{y_\nu\}_{\nu \in \mathbb{N}} \subseteq \mathsf{D}(\Gamma)$ continuous on
  $[0, T] \setminus D_1(\Gamma)$ such that $\Gamma(t) = \overline{\{y_\nu(t) \mid \nu \in
  \mathbb{N}\}}$ for all $t \in [0, T]$ (Proposition 10).
- `Papers.arxiv_2204_04632.hasCadlagRepresentation_of_isNonOscillatingFromLeft`: sufficiency
  direction of Theorem 2 in arbitrary dimension $d$, including countable density and continuity
  outside $D_1(\Gamma)$.
- `Papers.arxiv_2204_04632.hasCadlagRepresentation_dim1_iff`: complete equivalence in dimension
  $d = 1$ characterizing `HasCadlagRepresentation Γ` via $\tau_r$-inner-semicontinuity, full
  domain of $\vec{\Gamma}$, and `IsNonOscillatingFromLeftOnConvex Γ` (repaired Theorem 2).

## Source correspondence

- Source file: `MichaelSelections_11feb2022.tex`
  (`arXiv:2204.04632v1`)
- Section 5:
  - Proposition 10:
    `Papers.arxiv_2204_04632.exists_cadlagSelection_on_Icc_ball`,
    `Papers.arxiv_2204_04632.exists_countable_cadlagSelections_dense_of_onConvex`,
    `Papers.arxiv_2204_04632.exists_countable_cadlagSelections_dense`.
- Section 2:
  - Theorem 2:
    `Papers.arxiv_2204_04632.hasCadlagRepresentation_of_isNonOscillatingFromLeft`,
    `Papers.arxiv_2204_04632.hasCadlagRepresentation_dim1_iff`.

## Formalization Notes

- In Theorem 2, unrestricted `IsNonOscillatingFromLeft Γ` is
  sufficient in arbitrary dimension $d$ (`hasCadlagRepresentation_of_isNonOscillatingFromLeft`)
  but not necessary (see `Papers/arxiv_2204_04632/Counterexamples.lean`). In dimension $d = 1$,
  replacing `IsNonOscillatingFromLeft Γ` with `IsNonOscillatingFromLeftOnConvex Γ` yields an
  exact if-and-only-if characterization (`hasCadlagRepresentation_dim1_iff`).
-/

@[expose] public section

open Filter Set Topology TopologicalSpace

namespace Papers.arxiv_2204_04632

/-! ### Localized interval selection and Proposition 10 -/

section CountableRepresentation

private lemma isCadlag_update_top {T : ℝ} {E : Type*} [TopologicalSpace E]
    {y : Set.Icc (0 : ℝ) T → E} (hy : IsCadlag y) (v : E) :
    IsCadlag (fun s : Set.Icc (0 : ℝ) T ↦ if s.1 = T then v else y s) := by
  classical
  rw [isCadlag_iff_tendsto]
  refine ⟨fun t hlt ↦ ?_, fun t _ ↦ ?_⟩
  · have hopen : IsOpen {s : Set.Icc (0 : ℝ) T | s.1 < T} :=
      isOpen_Iio.preimage continuous_subtype_val
    have hev : (fun s : Set.Icc (0 : ℝ) T ↦ if s.1 = T then v else y s) =ᶠ[𝓝[>] t] y := by
      refine nhdsWithin_le_nhds (Filter.mem_of_superset (hopen.mem_nhds hlt) fun s hs ↦ ?_)
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_lt hs)
    have hft : (if t.1 = T then v else y t) = y t :=
      ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_lt hlt)
    exact (hy.isRightContinuous t).congr_of_eventuallyEq hev hft
  · rcases hy.tendsto_nhdsLT t with ⟨l, hl⟩
    refine ⟨l, hl.congr' ?_⟩
    rw [EventuallyEq, eventually_nhdsWithin_iff]
    refine Eventually.of_forall fun s hs ↦ ?_
    have hlt : s.1 < T := lt_of_lt_of_le (Subtype.coe_lt_coe.mp hs) t.2.2
    exact (ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_lt hlt)).symm

private lemma continuousAt_update_top_of_lt {T : ℝ} {E : Type*} [TopologicalSpace E]
    {y : Set.Icc (0 : ℝ) T → E} {t : Set.Icc (0 : ℝ) T} (hy : ContinuousAt y t)
    (hlt : t.1 < T) (v : E) :
    ContinuousAt (fun s : Set.Icc (0 : ℝ) T ↦ if s.1 = T then v else y s) t := by
  have hopen : IsOpen {s : Set.Icc (0 : ℝ) T | s.1 < T} :=
    isOpen_Iio.preimage continuous_subtype_val
  have hev : (fun s : Set.Icc (0 : ℝ) T ↦ if s.1 = T then v else y s) =ᶠ[𝓝 t] y :=
    Filter.mem_of_superset (hopen.mem_nhds hlt) fun s hs ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_lt hs)
  exact hy.congr hev.symm

/-- Localized selection lemma: if $[a, b] \subseteq [0, T]$ with $a < b$ and
$b \notin D_1(\Gamma)$ satisfies $[a, b] \cap [0, T] \subseteq \Gamma^{-1}(y_0 + \varepsilon
\mathbb{B})$, then there exists $y \in \mathsf{D}(\Gamma)$ continuous outside $D_1(\Gamma)$ such
that $y(t) \in y_0 + 2 \varepsilon \mathbb{B}$ for all $t \in [a, b] \cap [0, T]$. -/
theorem exists_cadlagSelection_on_Icc_ball {d : ℕ} {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))}
    (hclosed : ∀ t, IsClosed (Γ t)) (hconv : ∀ t, Convex ℝ (Γ t))
    (hfull : HasFullDomain Γ) (hisc : IsTauRIsc Γ)
    (hfullL : HasFullDomain (leftLimitSetMap Γ))
    (hass : IsNonOscillatingFromLeftOnConvex Γ)
    {a : ℝ} {b : Set.Icc (0 : ℝ) T}
    {y₀ : EuclideanSpace ℝ (Fin d)} {ε : ℝ} (hε : 0 < ε)
    (hsub : ∀ z : Set.Icc (0 : ℝ) T, a ≤ z.1 → z.1 ≤ b.1 →
      z ∈ SetValuedMap.preimage Γ (Metric.ball y₀ ε)) :
    ∃ y ∈ cadlagSelections Γ,
      (∀ s ∉ discontinuitySet Γ, ContinuousAt y s) ∧
        ∀ z : Set.Icc (0 : ℝ) T, a ≤ z.1 → z.1 ≤ b.1 → y z ∈ Metric.ball y₀ (2 * ε) := by
  classical
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball y₀ ε
  let φ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d)) := fun z ↦
    if a ≤ z.1 ∧ z.1 ≤ b.1 then Γ z ∩ B else Γ z
  have hφ_conv : ∀ z, Convex ℝ (φ z) := by
    intro z
    dsimp only [φ]
    split_ifs
    · exact (hconv z).inter (convex_ball y₀ ε)
    · exact hconv z
  have hφ_full : HasFullDomain φ := by
    rw [hasFullDomain_iff]
    intro z
    dsimp only [φ]
    split_ifs with hz
    · exact hsub z hz.1 hz.2
    · exact hfull.nonempty z
  have hφ_isc : IsTauRIsc φ := by
    rw [isTauRIsc_iff_forall_exists_Ico]
    intro O hO t ht hlt
    rw [SetValuedMap.mem_preimage_iff] at ht
    dsimp only [φ] at ht
    by_cases hta : t.1 < a
    · split_ifs at ht with h
      · exact absurd hta (not_lt_of_ge h.1)
      rcases isTauROpen_iff.mp (hisc O hO) t ht hlt with ⟨δ, hδ, hδ_sub⟩
      refine ⟨min δ (a - t.1), lt_min hδ (sub_pos.mpr hta), fun s hts hsδ ↦ ?_⟩
      have hsa : s.1 < a := by linarith [min_le_right δ (a - t.1)]
      have hsδ' : s.1 < t.1 + δ := by linarith [min_le_left δ (a - t.1)]
      rw [SetValuedMap.mem_preimage_iff]
      dsimp only [φ]
      split_ifs with hs
      · exact absurd hsa (not_lt_of_ge hs.1)
      exact hδ_sub s hts hsδ'
    · push Not at hta
      by_cases htb_lt : t.1 < b.1
      · split_ifs at ht with h
        swap
        · exact absurd ⟨hta, htb_lt.le⟩ h
        rcases ht with ⟨w, ⟨hwΓ, hwB⟩, hwO⟩
        have ht' : t ∈ SetValuedMap.preimage Γ (O ∩ B) := ⟨w, hwΓ, hwO, hwB⟩
        rcases isTauROpen_iff.mp (hisc (O ∩ B) (hO.inter Metric.isOpen_ball)) t ht' hlt with
          ⟨δ, hδ, hδ_sub⟩
        refine ⟨min δ (b.1 - t.1), lt_min hδ (sub_pos.mpr htb_lt), fun s hts hsδ ↦ ?_⟩
        have hsb : s.1 ≤ b.1 := by linarith [min_le_right δ (b.1 - t.1)]
        have hsδ' : s.1 < t.1 + δ := by linarith [min_le_left δ (b.1 - t.1)]
        rw [SetValuedMap.mem_preimage_iff]
        dsimp only [φ]
        split_ifs with hs
        swap
        · exact absurd ⟨hta.trans hts, hsb⟩ hs
        rcases hδ_sub s hts hsδ' with ⟨u, huΓ, huO, huB⟩
        exact ⟨u, ⟨huΓ, huB⟩, huO⟩
      · push Not at htb_lt
        by_cases htb_eq : t.1 = b.1
        · split_ifs at ht with h
          swap
          · exact absurd ⟨hta, htb_eq.le⟩ h
          rcases ht with ⟨w, ⟨hwΓ, hwB⟩, hwO⟩
          rcases isTauROpen_iff.mp (hisc O hO) t ⟨w, hwΓ, hwO⟩ hlt with ⟨δ, hδ, hδ_sub⟩
          refine ⟨δ, hδ, fun s hts hsδ ↦ ?_⟩
          by_cases hst_eq : s.1 = t.1
          · have hst : s = t := Subtype.ext hst_eq
            subst hst
            rw [SetValuedMap.mem_preimage_iff]
            dsimp only [φ]
            split_ifs
            exact ⟨w, ⟨hwΓ, hwB⟩, hwO⟩
          · have hgt : b.1 < s.1 := by
              refine lt_of_le_of_ne ?_ (fun h ↦ hst_eq (htb_eq.trans h).symm)
              linarith
            rw [SetValuedMap.mem_preimage_iff]
            dsimp only [φ]
            split_ifs with hs
            · exact absurd hgt (not_lt_of_ge hs.2)
            exact hδ_sub s hts hsδ
        · have htb_gt : b.1 < t.1 := lt_of_le_of_ne htb_lt (Ne.symm htb_eq)
          split_ifs at ht with h
          · exact absurd htb_gt (not_lt_of_ge h.2)
          rcases isTauROpen_iff.mp (hisc O hO) t ht hlt with ⟨δ, hδ, hδ_sub⟩
          refine ⟨δ, hδ, fun s hts hsδ ↦ ?_⟩
          have hsb : b.1 < s.1 := lt_of_lt_of_le htb_gt hts
          rw [SetValuedMap.mem_preimage_iff]
          dsimp only [φ]
          split_ifs with hs
          · exact absurd hsb (not_lt_of_ge hs.2)
          exact hδ_sub s hts hsδ
  have hφ_ass : IsNonOscillatingFromLeftOnConvex φ := by
    rw [isNonOscillatingFromLeftOnConvex_def]
    intro t ht O hO_conv hO_open hO_bdd ⟨δ, hδ, hpre⟩
    by_cases hta : t.1 ≤ a
    · let δ' : ℝ := min δ (t.1 / 2)
      have hδ' : 0 < δ' := lt_min hδ (by positivity)
      have hcongr : leftLimitSetMap (fun s ↦ φ s ∩ O) t = leftLimitSetMap (fun s ↦ Γ s ∩ O) t := by
        refine leftLimitSetMap_congr_nhdsLT hδ' fun s _ hs_lt ↦ ?_
        have hsa : s.1 < a := lt_of_lt_of_le hs_lt hta
        dsimp only [φ]
        split_ifs with hs
        · exact absurd hsa (not_lt_of_ge hs.1)
        rfl
      rw [hcongr]
      refine hass t ht O hO_conv hO_open hO_bdd ⟨δ', hδ', fun s hs_gt hs_lt ↦ ?_⟩
      have hs_δ : t.1 - δ < s.1 := lt_of_le_of_lt (by linarith [min_le_left δ (t.1 / 2)]) hs_gt
      have hsa : s.1 < a := lt_of_lt_of_le hs_lt hta
      have hmem := hpre s hs_δ hs_lt
      rw [SetValuedMap.mem_preimage_iff] at hmem ⊢
      dsimp only [φ] at hmem
      split_ifs at hmem with hs
      · exact absurd hsa (not_lt_of_ge hs.1)
      exact hmem
    · push Not at hta
      by_cases htb : t.1 ≤ b.1
      · let δ' : ℝ := min δ (t.1 - a)
        have hδ' : 0 < δ' := lt_min hδ (sub_pos.mpr hta)
        have hcongr : leftLimitSetMap (fun s ↦ φ s ∩ O) t =
            leftLimitSetMap (fun s ↦ Γ s ∩ (B ∩ O)) t := by
          refine leftLimitSetMap_congr_nhdsLT hδ' fun s hs_gt hs_lt ↦ ?_
          have hsa : a < s.1 := by linarith [min_le_right δ (t.1 - a)]
          have hsb : s.1 ≤ b.1 := le_trans hs_lt.le htb
          dsimp only [φ]
          split_ifs with hs
          swap
          · exact absurd ⟨hsa.le, hsb⟩ hs
          exact Set.inter_assoc _ _ _
        rw [hcongr]
        refine hass t ht (B ∩ O) ((convex_ball y₀ ε).inter hO_conv)
          (Metric.isOpen_ball.inter hO_open)
          (Metric.isBounded_ball.subset Set.inter_subset_left) ⟨δ', hδ', fun s hs_gt hs_lt ↦ ?_⟩
        have hs_δ : t.1 - δ < s.1 := lt_of_le_of_lt (by linarith [min_le_left δ (t.1 - a)]) hs_gt
        have hsa : a < s.1 := by linarith [min_le_right δ (t.1 - a)]
        have hsb : s.1 ≤ b.1 := le_trans hs_lt.le htb
        have hmem := hpre s hs_δ hs_lt
        rw [SetValuedMap.mem_preimage_iff] at hmem ⊢
        dsimp only [φ] at hmem
        split_ifs at hmem with hs
        swap
        · exact absurd ⟨hsa.le, hsb⟩ hs
        rcases hmem with ⟨w, ⟨hwΓ, hwB⟩, hwO⟩
        exact ⟨w, hwΓ, hwB, hwO⟩
      · push Not at htb
        let δ' : ℝ := min δ (t.1 - b.1)
        have hδ' : 0 < δ' := lt_min hδ (sub_pos.mpr htb)
        have hcongr : leftLimitSetMap (fun s ↦ φ s ∩ O) t =
            leftLimitSetMap (fun s ↦ Γ s ∩ O) t := by
          refine leftLimitSetMap_congr_nhdsLT hδ' fun s hs_gt _ ↦ ?_
          have hsb : b.1 < s.1 := by linarith [min_le_right δ (t.1 - b.1)]
          dsimp only [φ]
          split_ifs with hs
          · exact absurd hsb (not_lt_of_ge hs.2)
          rfl
        rw [hcongr]
        refine hass t ht O hO_conv hO_open hO_bdd ⟨δ', hδ', fun s hs_gt hs_lt ↦ ?_⟩
        have hs_δ : t.1 - δ < s.1 := lt_of_le_of_lt (by linarith [min_le_left δ (t.1 - b.1)]) hs_gt
        have hsb : b.1 < s.1 := by linarith [min_le_right δ (t.1 - b.1)]
        have hmem := hpre s hs_δ hs_lt
        rw [SetValuedMap.mem_preimage_iff] at hmem ⊢
        dsimp only [φ] at hmem
        split_ifs at hmem with hs
        · exact absurd hsb (not_lt_of_ge hs.2)
        exact hmem
  have hφ_fullL : HasFullDomain (leftLimitSetMap φ) := by
    rw [hasFullDomain_iff]
    intro t
    by_cases ht0 : t.1 = 0
    · rw [leftLimitSetMap_zero _ ht0]
      exact Set.singleton_nonempty 0
    · have hpos : 0 < t.1 := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
      by_cases hta : t.1 ≤ a
      · have hcongr : leftLimitSetMap φ t = leftLimitSetMap Γ t := by
          refine leftLimitSetMap_congr_nhdsLT hpos fun s _ hs_lt ↦ ?_
          have hsa : s.1 < a := lt_of_lt_of_le hs_lt hta
          dsimp only [φ]
          split_ifs with hs
          · exact absurd hsa (not_lt_of_ge hs.1)
          rfl
        rw [hcongr]
        exact hfullL.nonempty t
      · push Not at hta
        by_cases htb : t.1 ≤ b.1
        · let δ' : ℝ := t.1 - a
          have hδ' : 0 < δ' := sub_pos.mpr hta
          have hpreB : ∃ δ > 0, ∀ s : Set.Icc (0 : ℝ) T, t.1 - δ < s.1 → s.1 < t.1 →
              s ∈ SetValuedMap.preimage Γ B := by
            refine ⟨δ', hδ', fun s hs_gt hs_lt ↦ ?_⟩
            have hsa : a < s.1 := by dsimp [δ'] at hs_gt; linarith
            exact hsub s hsa.le (le_trans hs_lt.le htb)
          rcases hass t hpos B (convex_ball y₀ ε) Metric.isOpen_ball Metric.isBounded_ball hpreB
            with ⟨v, hv⟩
          refine ⟨v, ?_⟩
          have hcongr : leftLimitSetMap (fun s ↦ Γ s ∩ B) t = leftLimitSetMap φ t := by
            refine leftLimitSetMap_congr_nhdsLT hδ' fun s hs_gt hs_lt ↦ ?_
            have hsa : a < s.1 := by dsimp [δ'] at hs_gt; linarith
            have hsb : s.1 ≤ b.1 := le_trans hs_lt.le htb
            dsimp only [φ]
            split_ifs with hs
            swap
            · exact absurd ⟨hsa.le, hsb⟩ hs
            rfl
          rwa [hcongr] at hv
        · push Not at htb
          let δ' : ℝ := t.1 - b.1
          have hδ' : 0 < δ' := sub_pos.mpr htb
          have hcongr : leftLimitSetMap φ t = leftLimitSetMap Γ t := by
            refine leftLimitSetMap_congr_nhdsLT hδ' fun s hs_gt _ ↦ ?_
            have hsb : b.1 < s.1 := by dsimp [δ'] at hs_gt; linarith
            dsimp only [φ]
            split_ifs with hs
            · exact absurd hsb (not_lt_of_ge hs.2)
            rfl
          rw [hcongr]
          exact hfullL.nonempty t
  have hD_sub : discontinuitySet φ ⊆ discontinuitySet Γ := by
    intro t ⟨ht0, hnsub⟩
    by_contra htD
    apply hnsub
    have hsubL : Γ t ⊆ leftLimitSetMap Γ t :=
      subset_leftLimitSetMap_of_notMem_discontinuitySet ht0 htD
    by_cases hta : t.1 < a
    · have hcongr : leftLimitSetMap φ t = leftLimitSetMap Γ t := by
        refine leftLimitSetMap_congr_nhdsLT ht0 fun s _ hs_lt ↦ ?_
        have hsa : s.1 < a := hs_lt.trans hta
        dsimp only [φ]
        split_ifs with hs
        · exact absurd hsa (not_lt_of_ge hs.1)
        rfl
      rw [hcongr]
      intro w hw
      dsimp only [φ] at hw
      split_ifs at hw with ht
      · exact absurd hta (not_lt_of_ge ht.1)
      exact hsubL hw
    · push Not at hta
      by_cases htb : t.1 ≤ b.1
      · intro w hw
        dsimp only [φ] at hw
        split_ifs at hw with ht
        swap
        · exact absurd ⟨hta, htb⟩ ht
        rcases hw with ⟨hwΓ, hwB⟩
        have hwL : w ∈ leftLimitSetMap Γ t := hsubL hwΓ
        rcases Metric.isOpen_iff.mp Metric.isOpen_ball w hwB with ⟨η₀, hη₀, hball₀⟩
        let η : ℕ → ℝ := fun m ↦ min (η₀ / 2) (1 / ((m : ℝ) + 1))
        have hη_pos : ∀ m, 0 < η m := fun m ↦ lt_min (by positivity) (by positivity)
        have hv_ex : ∀ m : ℕ, ∃ v ∈ leftLimitSetMap φ t, dist v w ≤ η m := by
          intro m
          have htL_mem : t ∈ SetValuedMap.preimage (leftLimitSetMap Γ) (Metric.ball w (η m)) :=
            ⟨w, hwL, Metric.mem_ball_self (hη_pos m)⟩
          rcases exists_Ioo_subset_preimage_of_mem_leftLimitSetMap Metric.isOpen_ball ht0 htL_mem
            with ⟨δm, hδm, -, hleft_m⟩
          rcases hass t ht0 (Metric.ball w (η m)) (convex_ball w (η m))
            Metric.isOpen_ball Metric.isBounded_ball ⟨δm, hδm, hleft_m⟩ with ⟨v, hv⟩
          have hvφ : v ∈ leftLimitSetMap φ t := by
            have hmono : leftLimitSetMap (fun s ↦ Γ s ∩ Metric.ball w (η m)) t ⊆
                leftLimitSetMap φ t := by
              refine leftLimitSetMap_mono fun s _ ↦ ?_
              dsimp only [φ]
              split_ifs
              · refine Set.inter_subset_inter_right _ fun z hz ↦ hball₀ ?_
                have hle : η m ≤ η₀ / 2 := min_le_left _ _
                rw [Metric.mem_ball] at hz ⊢
                linarith
              · exact Set.inter_subset_left
            exact hmono hv
          have hv_ball : v ∈ Metric.closedBall w (η m) := by
            have hvB : v ∈ leftLimitSetMap (fun _ ↦ Metric.ball w (η m)) t :=
              leftLimitSetMap_mono (fun _ _ ↦ Set.inter_subset_right) hv
            rcases exists_strictMono_tendsto_of_pos ht0 with ⟨s, hs_mono, hs_lim⟩
            have hmem := (mem_leftLimitSetMap_iff_of_pos ht0).mp hvB s hs_mono hs_lim
            rw [TopologicalSpace.seqSetLiminf_const, closure_ball w (hη_pos m).ne'] at hmem
            exact hmem
          exact ⟨v, hvφ, Metric.mem_closedBall.mp hv_ball⟩
        choose v hvφ hv_dist using hv_ex
        have hv_lim : Tendsto v atTop (𝓝 w) := by
          rw [Metric.tendsto_atTop]
          intro r hr
          rcases exists_nat_gt (1 / r) with ⟨N, hN⟩
          refine ⟨N, fun m hm ↦ ?_⟩
          have h1 : dist (v m) w ≤ 1 / ((m : ℝ) + 1) :=
            (hv_dist m).trans (min_le_right _ _)
          have h2 : 1 / ((m : ℝ) + 1) < r := by
            rw [div_lt_iff₀ (by positivity)]
            have hN' : 1 < (N : ℝ) * r := (div_lt_iff₀ hr).mp hN
            have hm' : (N : ℝ) < (m : ℝ) + 1 := by
              have hle : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
              linarith
            nlinarith
          linarith
        exact (isClosed_leftLimitSetMap φ t).mem_of_tendsto hv_lim (Eventually.of_forall hvφ)
      · push Not at htb
        let δ' : ℝ := t.1 - b.1
        have hδ' : 0 < δ' := sub_pos.mpr htb
        have hcongr : leftLimitSetMap φ t = leftLimitSetMap Γ t := by
          refine leftLimitSetMap_congr_nhdsLT hδ' fun s hs_gt _ ↦ ?_
          have hsb : b.1 < s.1 := by dsimp [δ'] at hs_gt; linarith
          dsimp only [φ]
          split_ifs with hs
          · exact absurd hsb (not_lt_of_ge hs.2)
          rfl
        rw [hcongr]
        intro w hw
        dsimp only [φ] at hw
        split_ifs at hw with ht
        · exact absurd ht.2 (not_le_of_gt htb)
        exact hsubL hw
  rcases exists_cadlagSelection_closure hφ_conv hφ_full hφ_isc hφ_fullL hφ_ass with
    ⟨y, ⟨hy_cad, hy_cl⟩, hy_cont⟩
  refine ⟨y, ⟨hy_cad, fun z ↦ ?_⟩, fun s hs ↦ hy_cont s (fun hsφ ↦ hs (hD_sub hsφ)),
    fun z hza hzb ↦ ?_⟩
  · have hsubΓ : φ z ⊆ Γ z := by
      dsimp only [φ]
      split_ifs
      · exact Set.inter_subset_left
      · exact Subset.rfl
    exact (hclosed z).closure_subset_iff.mpr hsubΓ (hy_cl z)
  · have hclz := hy_cl z
    dsimp only [φ] at hclz
    split_ifs at hclz with hz
    swap
    · exact absurd ⟨hza, hzb⟩ hz
    have hsubB : closure (Γ z ∩ B) ⊆ Metric.closedBall y₀ ε :=
      (closure_mono Set.inter_subset_right).trans (closure_ball y₀ hε.ne').le
    have hdist : dist (y z) y₀ ≤ ε := Metric.mem_closedBall.mp (hsubB hclz)
    rw [Metric.mem_ball]
    linarith

private lemma exists_notMem_countable_Ioo {S : Set ℝ} (hS : S.Countable) {a b : ℝ} (hab : a < b) :
    ∃ x : ℝ, a < x ∧ x < b ∧ x ∉ S := by
  by_contra! hall
  have hsub : Set.Ioo a b ⊆ S := fun x hx ↦ hall x hx.1 hx.2
  have hcnt : (Set.Ioo a b).Countable := hS.mono hsub
  have hle : Cardinal.mk (Set.Ioo a b) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0_iff.mpr hcnt
  rw [Cardinal.mk_Ioo_real hab] at hle
  exact not_le_of_gt Cardinal.aleph0_lt_continuum hle

/-- Countable càdlàg Castaing representation under convex left-oscillation exclusion: if
$\Gamma : [0, T] \rightrightarrows \mathbb{R}^d$ is $\tau_r$-inner-semicontinuous, closed
convex-valued with full domain, $\vec{\Gamma}$ has full domain, and
`IsNonOscillatingFromLeftOnConvex Γ` holds, then there exists a sequence
$\{y_\nu\}_{\nu \in \mathbb{N}} \subseteq \mathsf{D}(\Gamma)$ of càdlàg selections continuous on
$[0, T] \setminus D_1(\Gamma)$ such that $\Gamma(t) = \overline{\{y_\nu(t) \mid \nu \in
\mathbb{N}\}}$ for all $t \in [0, T]$. -/
theorem exists_countable_cadlagSelections_dense_of_onConvex {d : ℕ} {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))}
    (hclosed : ∀ t, IsClosed (Γ t)) (hconv : ∀ t, Convex ℝ (Γ t))
    (hfull : HasFullDomain Γ) (hisc : IsTauRIsc Γ)
    (hfullL : HasFullDomain (leftLimitSetMap Γ))
    (hass : IsNonOscillatingFromLeftOnConvex Γ) :
    ∃ y : ℕ → Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d),
      (∀ ν, y ν ∈ cadlagSelections Γ) ∧
      (∀ ν, ∀ s ∉ discontinuitySet Γ, ContinuousAt (y ν) s) ∧
      ∀ t, Γ t = closure (Set.range fun ν ↦ y ν t) := by
  classical
  by_cases hT_nonneg : 0 ≤ T
  swap
  · refine ⟨fun _ t ↦ False.elim (hT_nonneg (t.2.1.trans t.2.2)), fun _ ↦ ?_,
      fun _ t ↦ False.elim (hT_nonneg (t.2.1.trans t.2.2)),
      fun t ↦ False.elim (hT_nonneg (t.2.1.trans t.2.2))⟩
    refine ⟨?_, fun t ↦ False.elim (hT_nonneg (t.2.1.trans t.2.2))⟩
    rw [isCadlag_iff_tendsto]
    exact ⟨fun t ↦ False.elim (hT_nonneg (t.2.1.trans t.2.2)),
      fun t ↦ False.elim (hT_nonneg (t.2.1.trans t.2.2))⟩
  rcases exists_cadlagSelection_closure hconv hfull hisc hfullL hass with
    ⟨yBase, ⟨hyBase_cad, hyBase_cl⟩, hyBase_cont⟩
  have hyBase_sel : yBase ∈ cadlagSelections Γ :=
    ⟨hyBase_cad, fun t ↦ (hclosed t).closure_eq ▸ hyBase_cl t⟩
  let topPt : Set.Icc (0 : ℝ) T := ⟨T, hT_nonneg, le_rfl⟩
  let Dval : Set ℝ := Subtype.val '' discontinuitySet Γ
  have hDval_cnt : Dval.Countable := (countable_discontinuitySet hisc).image Subtype.val
  rcases TopologicalSpace.exists_dense_seq (EuclideanSpace ℝ (Fin d)) with ⟨c, hc_dense⟩
  let r : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
  have hr_pos : ∀ k, 0 < r k := fun k ↦ pow_pos (by norm_num) k
  let B : ℕ × ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun p ↦ Metric.ball (c p.1) (r p.2)
  have hB_open : ∀ p, IsOpen (B p) := fun _ ↦ Metric.isOpen_ball
  let U : ℕ × ℕ → Set (Set.Icc (0 : ℝ) T) := fun p ↦ SetValuedMap.preimage Γ (B p)
  have hU_open : ∀ p, IsTauROpen T (U p) := fun p ↦ hisc (B p) (hB_open p)
  have hexTop : ∀ p : ℕ × ℕ,
      ∃ y : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d),
        y ∈ cadlagSelections Γ ∧ (∀ s ∉ discontinuitySet Γ, ContinuousAt y s) ∧
        ((topPt ∈ discontinuitySet Γ ∨ T = 0) →
          ∀ w ∈ Γ topPt ∩ B p, y topPt ∈ Metric.ball (c p.1) (2 * r p.2)) := by
    intro p
    by_cases h : (topPt ∈ discontinuitySet Γ ∨ T = 0) ∧ (Γ topPt ∩ B p).Nonempty
    · rcases h.2 with ⟨w₀, hw₀Γ, hw₀B⟩
      refine ⟨fun s ↦ if s.1 = T then w₀ else yBase s,
        ⟨isCadlag_update_top hyBase_cad w₀, fun s ↦ ?_⟩, fun s hs ↦ ?_, fun _ _ _ ↦ ?_⟩
      · dsimp only
        split_ifs with hs
        · have hst : s = topPt := Subtype.ext hs
          subst hst
          exact hw₀Γ
        · exact hyBase_sel.2 s
      · by_cases hsT : s.1 = T
        · rcases h.1 with hTD | hT0
          · exfalso
            apply hs
            have hst : s = topPt := Subtype.ext hsT
            subst hst
            exact hTD
          · have heq : (fun z : Set.Icc (0 : ℝ) T ↦ if z.1 = T then w₀ else yBase z) =
                fun _ ↦ w₀ := by
              funext z
              have hzT : z.1 = T := by linarith [z.2.1, z.2.2]
              split_ifs
              rfl
            rw [heq]
            exact continuousAt_const
        · exact continuousAt_update_top_of_lt (hyBase_cont s hs)
            (lt_of_le_of_ne s.2.2 hsT) w₀
      · dsimp only
        split_ifs with htop
        swap
        · exact absurd rfl htop
        rw [Metric.mem_ball] at hw₀B ⊢
        linarith [hr_pos p.2]
    · refine ⟨yBase, hyBase_sel, hyBase_cont, fun hcase w hw ↦ ?_⟩
      exact absurd ⟨hcase, ⟨w, hw⟩⟩ h
  choose yTop hyTop_sel hyTop_cont hyTop_ball using hexTop
  have hexRightEnd : ∀ idx : (ℕ × ℕ) × ℚ,
      ∃ y : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d),
        y ∈ cadlagSelections Γ ∧ (∀ s ∉ discontinuitySet Γ, ContinuousAt y s) ∧
        ((idx.2 : ℝ) < T → topPt ∉ discontinuitySet Γ →
          (∀ z : Set.Icc (0 : ℝ) T, (idx.2 : ℝ) ≤ z.1 → z ∈ U idx.1) →
          y topPt ∈ Metric.ball (c idx.1.1) (2 * r idx.1.2)) := by
    rintro ⟨p, q⟩
    by_cases h : (q : ℝ) < T ∧ topPt ∉ discontinuitySet Γ ∧
        (∀ z : Set.Icc (0 : ℝ) T, (q : ℝ) ≤ z.1 → z ∈ U p)
    · rcases exists_cadlagSelection_on_Icc_ball hclosed hconv hfull hisc hfullL hass
          (hr_pos p.2) (fun z hqz _ ↦ h.2.2 z hqz) with
        ⟨y, hy_sel, hy_cont, hy_ball⟩
      exact ⟨y, hy_sel, hy_cont, fun _ _ _ ↦ hy_ball topPt h.1.le le_rfl⟩
    · refine ⟨yBase, hyBase_sel, hyBase_cont, fun h1 h2 h3 ↦ ?_⟩
      exact absurd ⟨h1, h2, h3⟩ h
  choose yRightEnd hyRightEnd_sel hyRightEnd_cont hyRightEnd_ball using hexRightEnd
  have hdecomp : ∀ p : ℕ × ℕ,
      ∃ (J : Set (Set.Icc (0 : ℝ) T)) (b : J → ℝ),
        J.Countable ∧ J ⊆ U p ∧ (∀ x : J, x.1.1 < b x) ∧
          U p = ⋃ x : J, {s : Set.Icc (0 : ℝ) T | x.1.1 ≤ s.1 ∧ s.1 < b x} :=
    fun p ↦ exists_countable_Ico_eq_of_isTauROpen (hU_open p)
  let Jset : ℕ × ℕ → Set (Set.Icc (0 : ℝ) T) := fun p ↦ (hdecomp p).choose
  let bEnd : ∀ p : ℕ × ℕ, Jset p → ℝ := fun p ↦ (hdecomp p).choose_spec.choose
  have hJ_cnt : ∀ p, (Jset p).Countable := fun p ↦ (hdecomp p).choose_spec.choose_spec.1
  have hU_eq : ∀ p, U p = ⋃ x : Jset p, {s : Set.Icc (0 : ℝ) T | x.1.1 ≤ s.1 ∧ s.1 < bEnd p x} :=
    fun p ↦ (hdecomp p).choose_spec.choose_spec.2.2.2
  have hCountJ : ∀ p, Countable (Jset p) := fun p ↦ (hJ_cnt p).to_subtype
  let Idx3 := Σ p : ℕ × ℕ, Jset p × ℚ
  have hCountIdx3 : Countable Idx3 := inferInstance
  have hexInt : ∀ idx : Idx3,
      ∃ y : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d),
        y ∈ cadlagSelections Γ ∧ (∀ s ∉ discontinuitySet Γ, ContinuousAt y s) ∧
        (idx.2.1.1.1 < (idx.2.2 : ℝ) → (idx.2.2 : ℝ) < min (bEnd idx.1 idx.2.1) T →
          ∀ t : Set.Icc (0 : ℝ) T, idx.2.1.1.1 ≤ t.1 → t.1 ≤ (idx.2.2 : ℝ) →
            y t ∈ Metric.ball (c idx.1.1) (2 * r idx.1.2)) := by
    rintro ⟨p, x, q⟩
    by_cases h : x.1.1 < (q : ℝ) ∧ (q : ℝ) < min (bEnd p x) T
    · rcases exists_notMem_countable_Ioo hDval_cnt h.2 with ⟨bVal, hb_gt, hb_lt_min, _⟩
      let hb_in : bVal ∈ Set.Icc (0 : ℝ) T :=
        ⟨x.1.2.1.trans (h.1.trans hb_gt).le,
         (hb_lt_min.trans_le (min_le_right _ _)).le⟩
      let bPt : Set.Icc (0 : ℝ) T := ⟨bVal, hb_in⟩
      have hsubIcc : ∀ z : Set.Icc (0 : ℝ) T, x.1.1 ≤ z.1 → z.1 ≤ bPt.1 → z ∈ U p := by
        intro z hxz hzb
        rw [hU_eq p]
        refine Set.mem_iUnion.mpr ⟨x, hxz, ?_⟩
        exact lt_of_le_of_lt hzb (lt_of_lt_of_le hb_lt_min (min_le_left _ _))
      rcases exists_cadlagSelection_on_Icc_ball hclosed hconv hfull hisc hfullL hass
          (hr_pos p.2) hsubIcc with
        ⟨y, hy_sel, hy_cont, hy_ball⟩
      refine ⟨y, hy_sel, hy_cont, fun _ _ t hxt htq ↦ ?_⟩
      exact hy_ball t hxt (htq.trans hb_gt.le)
    · refine ⟨yBase, hyBase_sel, hyBase_cont, fun h1 h2 _ _ _ ↦ ?_⟩
      exact absurd ⟨h1, h2⟩ h
  choose yInt hyInt_sel hyInt_cont hyInt_ball using hexInt
  let TotalIdx := (ℕ × ℕ) ⊕ ((ℕ × ℕ) × ℚ) ⊕ Idx3
  have hCountTotal : Countable TotalIdx := inferInstance
  have hNonemptyTotal : Nonempty TotalIdx := ⟨Sum.inl (0, 0)⟩
  let yFam : TotalIdx → Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d) := fun idx ↦
    match idx with
    | Sum.inl p => yTop p
    | Sum.inr (Sum.inl idx2) => yRightEnd idx2
    | Sum.inr (Sum.inr idx3) => yInt idx3
  let enc : ℕ → TotalIdx := Classical.choose (exists_surjective_nat TotalIdx)
  have henc_surj : Function.Surjective enc := Classical.choose_spec (exists_surjective_nat TotalIdx)
  refine ⟨fun ν ↦ yFam (enc ν), fun ν ↦ ?_, fun ν s hs ↦ ?_, fun t ↦ ?_⟩
  · dsimp only
    rcases henc : enc ν with p | idx2 | idx3
    · exact hyTop_sel p
    · exact hyRightEnd_sel idx2
    · exact hyInt_sel idx3
  · dsimp only
    rcases henc : enc ν with p | idx2 | idx3
    · exact hyTop_cont p s hs
    · exact hyRightEnd_cont idx2 s hs
    · exact hyInt_cont idx3 s hs
  · refine Set.Subset.antisymm (fun v hv ↦ ?_) ((hclosed t).closure_subset_iff.mpr ?_)
    · rw [Metric.mem_closure_iff]
      intro δ hδ
      rcases exists_nat_gt (3 / δ) with ⟨k, hk⟩
      have hrk : r k < δ / 3 := by
        dsimp [r]
        have hpos_pow : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos (by norm_num) k
        have hpow_gt : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
        have hk' : 3 < (k : ℝ) * δ := (div_lt_iff₀ hδ).mp hk
        have hinv : (δ / 3)⁻¹ = 3 / δ := inv_div δ 3
        rw [one_div, inv_pow, inv_lt_comm₀ hpos_pow (by positivity), hinv]
        linarith
      rcases hc_dense.exists_dist_lt v (hr_pos k) with ⟨m, hm_dist⟩
      let p : ℕ × ℕ := (m, k)
      have hvB : v ∈ B p := hm_dist
      have htU : t ∈ U p := ⟨v, hv, hvB⟩
      suffices h_hit : ∃ idx : TotalIdx, yFam idx t ∈ Metric.ball (c m) (2 * r k) by
        rcases h_hit with ⟨idx, hidx⟩
        rcases henc_surj idx with ⟨ν, hν⟩
        refine ⟨yFam (enc ν) t, ⟨ν, rfl⟩, ?_⟩
        rw [hν]
        have htri : dist v (yFam idx t) ≤ dist v (c m) + dist (c m) (yFam idx t) :=
          dist_triangle _ _ _
        rw [dist_comm (c m) (yFam idx t)] at htri
        have h1 : dist (yFam idx t) (c m) < 2 * r k := Metric.mem_ball.mp hidx
        linarith
      by_cases htT : t.1 = T
      · have hst : t = topPt := Subtype.ext htT
        subst hst
        by_cases hcase : topPt ∈ discontinuitySet Γ ∨ T = 0
        · exact ⟨Sum.inl p, hyTop_ball p hcase v ⟨hv, hvB⟩⟩
        · push Not at hcase
          have hT_pos : 0 < T := lt_of_le_of_ne hT_nonneg (Ne.symm hcase.2)
          have hnhds : U p ∈ 𝓝 topPt :=
            preimage_mem_nhds_of_notMem_discontinuitySet hisc (hB_open p) hT_pos hcase.1 htU
          rcases Metric.mem_nhds_iff.mp hnhds with ⟨δ₁, hδ₁, hball₁⟩
          rcases exists_rat_btwn (max_lt (sub_lt_self T hδ₁) (sub_lt_self T hT_pos)) with
            ⟨q, hq_lo, hq_hi⟩
          have hq_sub : ∀ z : Set.Icc (0 : ℝ) T, (q : ℝ) ≤ z.1 → z ∈ U p := by
            intro z hqz
            apply hball₁
            rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq,
              abs_of_nonpos (sub_nonpos.mpr z.2.2)]
            have h1 : T - δ₁ < (q : ℝ) := lt_of_le_of_lt (le_max_left _ _) hq_lo
            linarith
          exact ⟨Sum.inr (Sum.inl (p, q)), hyRightEnd_ball (p, q) hq_hi hcase.1 hq_sub⟩
      · have ht_lt_T : t.1 < T := lt_of_le_of_ne t.2.2 htT
        have htU' := htU
        rw [hU_eq p] at htU'
        rcases Set.mem_iUnion.mp htU' with ⟨x, hxt_lo, hxt_hi⟩
        rcases exists_rat_btwn (lt_min hxt_hi ht_lt_T) with ⟨q, hq_gt, hq_lt_min⟩
        have hxq : x.1.1 < (q : ℝ) := lt_of_le_of_lt hxt_lo hq_gt
        exact ⟨Sum.inr (Sum.inr ⟨p, x, q⟩),
          hyInt_ball ⟨p, x, q⟩ hxq hq_lt_min t hxt_lo hq_gt.le⟩
    · rintro _ ⟨ν, rfl⟩
      dsimp only
      rcases henc : enc ν with p | idx2 | idx3
      · exact (hyTop_sel p).2 t
      · exact (hyRightEnd_sel idx2).2 t
      · exact (hyInt_sel idx3).2 t

/-- Countable càdlàg Castaing representation theorem under left-oscillation exclusion
(`IsNonOscillatingFromLeft Γ`). -/
theorem exists_countable_cadlagSelections_dense {d : ℕ} {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))}
    (hclosed : ∀ t, IsClosed (Γ t)) (hconv : ∀ t, Convex ℝ (Γ t))
    (hfull : HasFullDomain Γ) (hisc : IsTauRIsc Γ)
    (hfullL : HasFullDomain (leftLimitSetMap Γ))
    (hass : IsNonOscillatingFromLeft Γ) :
    ∃ y : ℕ → Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d),
      (∀ ν, y ν ∈ cadlagSelections Γ) ∧
      (∀ ν, ∀ s ∉ discontinuitySet Γ, ContinuousAt (y ν) s) ∧
      ∀ t, Γ t = closure (Set.range fun ν ↦ y ν t) :=
  exists_countable_cadlagSelections_dense_of_onConvex hclosed hconv hfull hisc hfullL hass.onConvex

end CountableRepresentation

/-! ### Main Characterization Theorem (Theorem 2) -/

section MainTheoremOne

/-- Sufficiency of left-oscillation exclusion for càdlàg representations in arbitrary dimension
$d$: if $\Gamma : [0, T] \rightrightarrows \mathbb{R}^d$ is closed convex-valued with full domain,
$\tau_r$-inner-semicontinuous, $\vec{\Gamma}$ has full domain, and `IsNonOscillatingFromLeft Γ`
holds, then $\Gamma$ admits a càdlàg representation, a countable càdlàg Castaing representation,
and representation by càdlàg selections continuous on $[0, T] \setminus D_1(\Gamma)$. -/
theorem hasCadlagRepresentation_of_isNonOscillatingFromLeft {d : ℕ} {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))}
    (hclosed : ∀ t, IsClosed (Γ t)) (hconv : ∀ t, Convex ℝ (Γ t))
    (hfull : HasFullDomain Γ) (hisc : IsTauRIsc Γ)
    (hfullL : HasFullDomain (leftLimitSetMap Γ))
    (hass : IsNonOscillatingFromLeft Γ) :
    HasCadlagRepresentation Γ ∧
      HasCountableCadlagRepresentation Γ ∧
      ∀ t, Γ t = closure {v | ∃ y ∈ cadlagSelections Γ,
        (∀ s ∉ discontinuitySet Γ, ContinuousAt y s) ∧ y t = v} := by
  rcases exists_countable_cadlagSelections_dense hclosed hconv hfull hisc hfullL hass with
    ⟨y, hy_sel, hy_cont, hcl⟩
  have hcnt : HasCountableCadlagRepresentation Γ := ⟨y, hy_sel, hcl⟩
  have hrep : HasCadlagRepresentation Γ := hcnt.hasCadlagRepresentation
  refine ⟨hrep, hcnt, fun t ↦ ?_⟩
  refine Set.Subset.antisymm ?_ ((hclosed t).closure_subset_iff.mpr ?_)
  · rw [hcl t]
    exact closure_mono fun _ ⟨ν, hν⟩ ↦ ⟨y ν, hy_sel ν, hy_cont ν, hν⟩
  · rintro _ ⟨z, hz, -, rfl⟩
    exact hz.2 t

/-- Complete characterization of càdlàg representations in dimension $d = 1$: for a convex-valued
mapping $\Gamma : [0, T] \rightrightarrows \mathbb{R}$ with full domain, $\Gamma$ admits a càdlàg
representation if and only if $\Gamma$ is closed-valued, $\tau_r$-inner-semicontinuous,
$\vec{\Gamma}$ has full domain, and $\Gamma$ satisfies `IsNonOscillatingFromLeftOnConvex`. -/
theorem hasCadlagRepresentation_dim1_iff {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin 1))}
    (hconv : ∀ t, Convex ℝ (Γ t)) (hfull : HasFullDomain Γ) :
    HasCadlagRepresentation Γ ↔
      (∀ t, IsClosed (Γ t)) ∧ IsTauRIsc Γ ∧ HasFullDomain (leftLimitSetMap Γ) ∧
        IsNonOscillatingFromLeftOnConvex Γ := by
  refine ⟨fun hrep ↦ necessity_of_hasCadlagRepresentation_dim1 hconv hfull hrep, ?_⟩
  rintro ⟨hclosed, hisc, hfullL, hassConv⟩
  rcases exists_countable_cadlagSelections_dense_of_onConvex hclosed hconv hfull hisc hfullL
    hassConv with ⟨y, hy_sel, -, hcl⟩
  exact (HasCountableCadlagRepresentation.hasCadlagRepresentation ⟨y, hy_sel, hcl⟩)

end MainTheoremOne

end Papers.arxiv_2204_04632
