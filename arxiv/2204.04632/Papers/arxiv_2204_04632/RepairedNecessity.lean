module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ari-Pekka Perkkiö, Erick Treviño-Aguilar,
   "Michael selections and Castaing representations with cadlag functions", arXiv:2204.04632,
   https://arxiv.org/abs/2204.04632v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2204_04632.LeftLimits

/-!
# Shrinking-Interval Remark and Repaired Left-Oscillation Necessity

This module formalizes the shrinking-interval boundary example (Remark 1), introduces the
restricted left-oscillation exclusion conditions `IsNonOscillatingFromLeftOnConvex` and
`IsNonOscillatingFromLeftBalls`, proves single-selection left-limit persistence in arbitrary
dimension $d$, and establishes the repaired necessity theorem in dimension $d = 1$.

## Main declarations

- `Papers.arxiv_2204_04632.remarkOnePhi`,
  `Papers.arxiv_2204_04632.hasCadlagRepresentation_remarkOnePhi`,
  `Papers.arxiv_2204_04632.isNonOscillatingFromLeft_remarkOnePhi`,
  `Papers.arxiv_2204_04632.preimage_remarkOnePhi_Ioo`,
  `Papers.arxiv_2204_04632.top_notMem_preimage_leftLimitSetMap_remarkOnePhi` and
  `Papers.arxiv_2204_04632.top_mem_preimage_leftLimitSetMap_closure_remarkOnePhi`:
  shrinking-interval correspondence $\phi(t) = [0, 1 - t]$ for $t < 1$, $\phi(1) = \{2\}$,
  admitting a càdlàg representation and separating $\vec{\phi}^{-1}(O)$ from
  $\vec{\phi}^{-1}(\overline{O})$ at $t = 1$ for $O = (0, 1)$.
- `Papers.arxiv_2204_04632.IsNonOscillatingFromLeftOnConvex`,
  `Papers.arxiv_2204_04632.IsNonOscillatingFromLeftBalls`,
  `Papers.arxiv_2204_04632.cadlagLeftLim_mem_leftLimitSetMap_inter`,
  `Papers.arxiv_2204_04632.nonempty_leftLimitSetMap_inter_of_exists_cadlagSelection`,
  `Papers.arxiv_2204_04632.isNonOscillatingFromLeftOnConvex_of_hasCadlagRepresentation_dim1`,
  `Papers.arxiv_2204_04632.isNonOscillatingFromLeftBalls_of_hasCadlagRepresentation_dim1`,
  `Papers.arxiv_2204_04632.necessity_of_hasCadlagRepresentation_dim1`: restricted left-oscillation
  conditions and repaired necessity in dimension $d = 1$.

## Source correspondence

- Source file: `MichaelSelections_11feb2022.tex`
  (`arXiv:2204.04632v1`)
- Section 2:
  - Remark 1: `Papers.arxiv_2204_04632.remarkOnePhi`,
    `Papers.arxiv_2204_04632.hasFullDomain_remarkOnePhi`,
    `Papers.arxiv_2204_04632.convex_isClosed_remarkOnePhi`,
    `Papers.arxiv_2204_04632.isTauRIsc_remarkOnePhi`,
    `Papers.arxiv_2204_04632.hasCadlagRepresentation_remarkOnePhi`,
    `Papers.arxiv_2204_04632.isNonOscillatingFromLeft_remarkOnePhi`,
    `Papers.arxiv_2204_04632.leftLimitSetMap_remarkOnePhi_top`,
    `Papers.arxiv_2204_04632.preimage_remarkOnePhi_Ioo`,
    `Papers.arxiv_2204_04632.top_notMem_preimage_leftLimitSetMap_remarkOnePhi`,
    `Papers.arxiv_2204_04632.top_mem_preimage_leftLimitSetMap_closure_remarkOnePhi`.
  - Necessity direction of Theorem 2:
    `Papers.arxiv_2204_04632.necessity_of_hasCadlagRepresentation_dim1`.
- Section 3:
  - Proposition 3:
    `Papers.arxiv_2204_04632.cadlagLeftLim_mem_leftLimitSetMap_inter`,
    `Papers.arxiv_2204_04632.nonempty_leftLimitSetMap_inter_of_exists_cadlagSelection`,
    `Papers.arxiv_2204_04632.IsNonOscillatingFromLeftOnConvex`,
    `Papers.arxiv_2204_04632.IsNonOscillatingFromLeftBalls`,
    `Papers.arxiv_2204_04632.isNonOscillatingFromLeftOnConvex_of_hasCadlagRepresentation_dim1`,
    `Papers.arxiv_2204_04632.isNonOscillatingFromLeftBalls_of_hasCadlagRepresentation_dim1`.

## Formalization Notes

- Statement discrepancy in Proposition 3 and the necessity direction
  of Theorem 2: the supremum argument on
  $A = \{z \in (t - \delta, t) \mid \mathsf{D}(\Gamma \cap O, z) \neq \emptyset\}$ does not yield a
  single càdlàg selection remaining inside $O$ throughout $[t - \delta, t)$, because concatenating
  infinitely many local selections accumulating at $t$ can introduce oscillations destroying the
  left limit at $t$. Counterexamples in $d = 2$ and $d = 1$ are formalized in
  `Papers/arxiv_2204_04632/Counterexamples.lean`; restricting $O$ to convex bounded open sets
  (equivalently open balls in $\mathbb{R}$) restores necessity in dimension $d = 1$ via
  `Papers.arxiv_2204_04632.isNonOscillatingFromLeftOnConvex_of_hasCadlagRepresentation_dim1`.
-/

@[expose] public section

open Filter Set Topology TopologicalSpace

namespace Papers.arxiv_2204_04632

/-! ### Coordinate and left-limit helpers -/

section Helpers

@[simp]
private lemma euclideanDim1Equiv_apply_ofLp_zero (v : EuclideanSpace ℝ (Fin 1)) :
    euclideanDim1Equiv (v 0) = v := by
  rw [← euclideanDim1Equiv_symm_apply, euclideanDim1Equiv.apply_symm_apply]

private lemma mem_image_euclideanDim1Equiv {S : Set ℝ} {v : EuclideanSpace ℝ (Fin 1)} :
    v ∈ euclideanDim1Equiv '' S ↔ v 0 ∈ S := by
  refine ⟨?_, fun hv ↦ ⟨v 0, hv, euclideanDim1Equiv_apply_ofLp_zero v⟩⟩
  rintro ⟨x, hx, rfl⟩
  exact hx

private lemma dist_euclideanDim1 (u v : EuclideanSpace ℝ (Fin 1)) :
    dist u v = |u 0 - v 0| := by
  conv_lhs =>
    rw [← euclideanDim1Equiv_apply_ofLp_zero u, ← euclideanDim1Equiv_apply_ofLp_zero v]
  rw [euclideanDim1Equiv.isometry.dist_eq, Real.dist_eq]

private lemma bddBelow_bddAbove_preimage_dim1 {O : Set (EuclideanSpace ℝ (Fin 1))}
    (hO : Bornology.IsBounded O) :
    BddBelow (euclideanDim1Equiv ⁻¹' O) ∧ BddAbove (euclideanDim1Equiv ⁻¹' O) := by
  rcases hO.subset_closedBall 0 with ⟨R, hR⟩
  have hbound : ∀ x ∈ euclideanDim1Equiv ⁻¹' O, |x| ≤ R := fun x hx ↦ by
    have hnorm : ‖euclideanDim1Equiv x‖ ≤ R := by simpa using hR hx
    rwa [LinearIsometryEquiv.norm_map, Real.norm_eq_abs] at hnorm
  exact ⟨⟨-R, fun x hx ↦ (abs_le.mp (hbound x hx)).1⟩,
    ⟨R, fun x hx ↦ (abs_le.mp (hbound x hx)).2⟩⟩

private lemma exists_mem_Ioo_left {T : ℝ} {t : Set.Icc (0 : ℝ) T} (ht : 0 < t.1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ s₀ : Set.Icc (0 : ℝ) T, t.1 - δ < s₀.1 ∧ s₀.1 < t.1 := by
  let η : ℝ := min (δ / 2) (t.1 / 2)
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hη_le_t : η ≤ t.1 / 2 := min_le_right _ _
  have hη_le_δ : η ≤ δ / 2 := min_le_left _ _
  exact ⟨⟨t.1 - η, by linarith, by linarith [t.2.2]⟩, by dsimp; linarith, by dsimp; linarith⟩

private lemma isCadlag_ite_lt_top {T : ℝ} {E : Type*} [TopologicalSpace E]
    {g : Set.Icc (0 : ℝ) T → E} (hg : Continuous g) (v : E) :
    IsCadlag (fun s : Set.Icc (0 : ℝ) T ↦ if s.1 < T then g s else v) := by
  classical
  rw [isCadlag_iff_tendsto]
  refine ⟨fun t hlt ↦ ?_, fun t _ ↦ ?_⟩
  · have hopen : IsOpen {s : Set.Icc (0 : ℝ) T | s.1 < T} :=
      isOpen_Iio.preimage continuous_subtype_val
    have hev : (fun s : Set.Icc (0 : ℝ) T ↦ if s.1 < T then g s else v) =ᶠ[𝓝[>] t] g := by
      refine nhdsWithin_le_nhds (Filter.mem_of_superset (hopen.mem_nhds hlt) fun s hs ↦ ?_)
      exact ite_eq_left_iff.mpr fun h ↦ absurd hs h
    have hft : (if t.1 < T then g t else v) = g t :=
      ite_eq_left_iff.mpr fun h ↦ absurd hlt h
    rw [ContinuousWithinAt, hft]
    exact (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm
  · refine ⟨g t, (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_⟩
    rw [EventuallyEq, eventually_nhdsWithin_iff]
    refine Eventually.of_forall fun s hs ↦ ?_
    have hlt : s.1 < T := lt_of_lt_of_le (Subtype.coe_lt_coe.mp hs) t.2.2
    exact (ite_eq_left_iff.mpr fun h ↦ absurd hlt h).symm

private lemma mem_leftLimitSetMap_of_forall_pos {d : ℕ} {T : ℝ}
    {Φ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))}
    {t : Set.Icc (0 : ℝ) T} (ht : 0 < t.1) {v : EuclideanSpace ℝ (Fin d)}
    (h : ∀ ε > 0, ∃ δ > 0, ∀ s : Set.Icc (0 : ℝ) T,
      t.1 - δ < s.1 → s.1 < t.1 → ∃ z ∈ Φ s, dist z v < ε) :
    v ∈ leftLimitSetMap Φ t := by
  rw [mem_leftLimitSetMap_iff_of_pos ht]
  intro s hs_mono hs_lim
  rw [TopologicalSpace.mem_seqSetLiminf_iff]
  intro V hV
  rcases Metric.mem_nhds_iff.mp hV with ⟨ε, hε, hball⟩
  rcases h ε hε with ⟨δ, hδ, hδ_spec⟩
  have hev : ∀ᶠ n in atTop, t.1 - δ < (s n).1 := by
    have hval : Tendsto (fun n ↦ (s n).1) atTop (𝓝 t.1) :=
      (continuous_subtype_val.tendsto t).comp hs_lim
    exact hval.eventually (Ioi_mem_nhds (by linarith))
  filter_upwards [hev] with n hn
  rcases hδ_spec (s n) hn (Subtype.coe_lt_coe.mpr (strictMono_lt_of_tendsto hs_mono hs_lim n))
    with ⟨z, hzΦ, hzdist⟩
  exact ⟨z, hball hzdist, hzΦ⟩

private lemma mem_of_convex_real {S : Set ℝ} (hS : Convex ℝ S) {x₁ x₂ z : ℝ}
    (h₁ : x₁ ∈ S) (h₂ : x₂ ∈ S) (hz₁ : x₁ ≤ z) (hz₂ : z ≤ x₂) : z ∈ S := by
  rcases eq_or_lt_of_le (hz₁.trans hz₂) with rfl | hlt
  · have hzx : z = x₁ := le_antisymm hz₂ hz₁
    exact hzx ▸ h₁
  · have hpos : 0 < x₂ - x₁ := sub_pos.mpr hlt
    have ha : 0 ≤ (x₂ - z) / (x₂ - x₁) := div_nonneg (sub_nonneg.mpr hz₂) hpos.le
    have hb : 0 ≤ (z - x₁) / (x₂ - x₁) := div_nonneg (sub_nonneg.mpr hz₁) hpos.le
    have hab : (x₂ - z) / (x₂ - x₁) + (z - x₁) / (x₂ - x₁) = 1 := by
      rw [← add_div, sub_add_sub_cancel, div_self hpos.ne']
    have hcomb : ((x₂ - z) / (x₂ - x₁)) • x₁ + ((z - x₁) / (x₂ - x₁)) • x₂ = z := by
      simp only [smul_eq_mul]
      field_simp [hpos.ne']
      ring
    exact hcomb ▸ hS h₁ h₂ ha hb hab

private lemma ite_of_true {α : Sort*} {P : Prop} {inst : Decidable P} (h : P) {a b : α} :
    @ite α P inst a b = a := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

private lemma ite_of_false {α : Sort*} {P : Prop} {inst : Decidable P} (h : ¬ P) {a b : α} :
    @ite α P inst a b = b := by
  cases inst with
  | isTrue hp => exact absurd hp h
  | isFalse _ => rfl

end Helpers

/-! ### Shrinking-interval boundary example -/

section RemarkOne

/-- Shrinking-interval correspondence $\phi : [0, 1] \rightrightarrows \mathbb{R}$
(`EuclideanSpace ℝ (Fin 1)`) defined by $\phi(t) = [0, 1 - t]$ for $t \in [0, 1)$ and
$\phi(1) = \{2\}$. -/
noncomputable def remarkOnePhi (t : Set.Icc (0 : ℝ) 1) : Set (EuclideanSpace ℝ (Fin 1)) :=
  if t.1 < 1 then euclideanDim1Equiv '' Set.Icc 0 (1 - t.1)
  else {euclideanDim1Equiv 2}

lemma remarkOnePhi_def (t : Set.Icc (0 : ℝ) 1) :
    remarkOnePhi t =
      if t.1 < 1 then euclideanDim1Equiv '' Set.Icc 0 (1 - t.1)
      else {euclideanDim1Equiv 2} := rfl

/-- `remarkOnePhi` has full domain on $[0, 1]$. -/
theorem hasFullDomain_remarkOnePhi : HasFullDomain remarkOnePhi := by
  rw [hasFullDomain_iff]
  intro t
  rw [remarkOnePhi_def]
  split_ifs with hlt
  · exact ⟨euclideanDim1Equiv 0, 0, ⟨le_rfl, sub_nonneg.mpr hlt.le⟩, rfl⟩
  · exact Set.singleton_nonempty _

/-- Every fiber of `remarkOnePhi` is convex and closed. -/
theorem convex_isClosed_remarkOnePhi (t : Set.Icc (0 : ℝ) 1) :
    Convex ℝ (remarkOnePhi t) ∧ IsClosed (remarkOnePhi t) := by
  rw [remarkOnePhi_def]
  split_ifs
  · exact ⟨(convex_Icc 0 (1 - t.1)).linear_image euclideanDim1Equiv.toLinearMap,
      (isCompact_Icc.image euclideanDim1Equiv.continuous).isClosed⟩
  · exact ⟨convex_singleton _, isClosed_singleton⟩

/-- `remarkOnePhi` admits a càdlàg representation on $[0, 1]$, witnessed by the affine-plus-jump
selections $s \mapsto (1 - s)\alpha$ on $[0, 1)$ and $2$ at $1$ for $\alpha \in [0, 1]$. -/
theorem hasCadlagRepresentation_remarkOnePhi : HasCadlagRepresentation remarkOnePhi := by
  rw [hasCadlagRepresentation_iff]
  intro t
  have hclosed : IsClosed (remarkOnePhi t) := (convex_isClosed_remarkOnePhi t).2
  refine Set.Subset.antisymm (fun v hv ↦ subset_closure ?_) (hclosed.closure_subset_iff.mpr ?_)
  · let mkSel : ℝ → Set.Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 1) := fun α s ↦
      if s.1 < 1 then euclideanDim1Equiv ((1 - s.1) * α) else euclideanDim1Equiv 2
    have hSel : ∀ {α : ℝ}, α ∈ Set.Icc (0 : ℝ) 1 → mkSel α ∈ cadlagSelections remarkOnePhi := by
      intro α hα
      rw [mem_cadlagSelections_iff]
      refine ⟨isCadlag_ite_lt_top ?_ (euclideanDim1Equiv 2), fun s ↦ ?_⟩
      · exact euclideanDim1Equiv.continuous.comp
          ((continuous_const.sub continuous_subtype_val).mul continuous_const)
      · dsimp only [mkSel]
        rw [remarkOnePhi_def]
        split_ifs with hs
        · refine ⟨(1 - s.1) * α, ⟨mul_nonneg (sub_nonneg.mpr hs.le) hα.1, ?_⟩, rfl⟩
          nlinarith [hs.le, hα.2]
        · exact Set.mem_singleton _
    rw [remarkOnePhi_def] at hv
    split_ifs at hv with ht
    · rcases hv with ⟨x, hx, rfl⟩
      have hpos : 0 < 1 - t.1 := sub_pos.mpr ht
      have hα : x / (1 - t.1) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hx.1 hpos.le, (div_le_one hpos).mpr hx.2⟩
      refine ⟨mkSel (x / (1 - t.1)), hSel hα, ?_⟩
      dsimp only [mkSel]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h, mul_div_cancel₀ x hpos.ne']
    · rw [Set.mem_singleton_iff] at hv
      subst hv
      refine ⟨mkSel 0, hSel ⟨le_rfl, zero_le_one⟩, ?_⟩
      dsimp only [mkSel]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h ht
  · rintro _ ⟨y, hy, rfl⟩
    exact hy.2 t

/-- `remarkOnePhi` is $\tau_r$-inner-semicontinuous on $[0, 1]$. -/
theorem isTauRIsc_remarkOnePhi : IsTauRIsc remarkOnePhi :=
  isTauRIsc_of_hasCadlagRepresentation hasCadlagRepresentation_remarkOnePhi

/-- `remarkOnePhi` satisfies `IsNonOscillatingFromLeft` on $[0, 1]$. -/
theorem isNonOscillatingFromLeft_remarkOnePhi : IsNonOscillatingFromLeft remarkOnePhi := by
  rw [isNonOscillatingFromLeft_def]
  intro t ht O _hO_open _hO_bdd ⟨δ, hδ, hpre⟩
  by_cases hex : ∃ u ∈ O, u 0 ∈ Set.Icc (0 : ℝ) (1 - t.1)
  · rcases hex with ⟨u, huO, huI⟩
    refine ⟨u, (mem_leftLimitSetMap_iff_of_pos ht).mpr fun s hs_mono hs_lim ↦ ?_⟩
    refine TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mpr
      ⟨fun _ ↦ u, tendsto_const_nhds, Eventually.of_forall fun n ↦ ?_⟩
    have hsn_lt_t : (s n).1 < t.1 :=
      Subtype.coe_lt_coe.mpr (strictMono_lt_of_tendsto hs_mono hs_lim n)
    have hsn_lt_one : (s n).1 < 1 := lt_of_lt_of_le hsn_lt_t t.2.2
    refine ⟨?_, huO⟩
    rw [remarkOnePhi_def, ite_eq_left_iff.mpr fun h ↦ absurd hsn_lt_one h,
      mem_image_euclideanDim1Equiv]
    exact ⟨huI.1, huI.2.trans (by linarith)⟩
  · refine ⟨euclideanDim1Equiv (1 - t.1),
      mem_leftLimitSetMap_of_forall_pos ht fun ε hε ↦ ?_⟩
    refine ⟨min δ ε, lt_min hδ hε, fun s hs_gt hs_lt ↦ ?_⟩
    have hs_δ : t.1 - δ < s.1 := lt_of_le_of_lt (by linarith [min_le_left δ ε]) hs_gt
    have hs_one : s.1 < 1 := lt_of_lt_of_le hs_lt t.2.2
    rcases hpre s hs_δ hs_lt with ⟨z, hzφ, hzO⟩
    rw [remarkOnePhi_def, ite_eq_left_iff.mpr fun h ↦ absurd hs_one h,
      mem_image_euclideanDim1Equiv] at hzφ
    have hnot : z 0 ∉ Set.Icc (0 : ℝ) (1 - t.1) := fun hzI ↦ hex ⟨z, hzO, hzI⟩
    have hgt : 1 - t.1 < z 0 := lt_of_not_ge fun hle ↦ hnot ⟨hzφ.1, hle⟩
    refine ⟨z, ⟨?_, hzO⟩, ?_⟩
    · rw [remarkOnePhi_def, ite_eq_left_iff.mpr fun h ↦ absurd hs_one h,
        mem_image_euclideanDim1Equiv]
      exact hzφ
    · have hzeq : z = euclideanDim1Equiv (z 0) :=
        (euclideanDim1Equiv.apply_symm_apply z).symm
      rw [hzeq, euclideanDim1Equiv.isometry.dist_eq, Real.dist_eq,
        abs_of_pos (sub_pos.mpr hgt)]
      have hs_ε : t.1 - ε < s.1 := lt_of_le_of_lt (by linarith [min_le_right δ ε]) hs_gt
      linarith [hzφ.2]

/-- At the right endpoint $t = 1$, the left-limit fiber $\vec{\phi}_1$ of `remarkOnePhi` is the
singleton $\{0\}$. -/
theorem leftLimitSetMap_remarkOnePhi_top :
    leftLimitSetMap remarkOnePhi ⟨1, zero_le_one, le_rfl⟩ = {euclideanDim1Equiv 0} := by
  let topPt : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  have hpos : 0 < topPt.1 := zero_lt_one
  refine Set.Subset.antisymm (fun v hv ↦ ?_) (fun v hv ↦ ?_)
  · rcases exists_strictMono_tendsto_of_pos hpos with ⟨s, hs_mono, hs_lim⟩
    have hv_lim := (mem_leftLimitSetMap_iff_of_pos hpos).mp hv s hs_mono hs_lim
    rcases TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mp hv_lim with ⟨w, hw_lim, hw_mem⟩
    have hw0_lim : Tendsto (fun n ↦ (w n) 0) atTop (𝓝 (v 0)) :=
      ((PiLp.continuous_apply 2 _ 0).tendsto v).comp hw_lim
    have hs_val : Tendsto (fun n ↦ 1 - (s n).1) atTop (𝓝 (1 - topPt.1)) :=
      tendsto_const_nhds.sub ((continuous_subtype_val.tendsto topPt).comp hs_lim)
    have hbounds : ∀ᶠ n in atTop, 0 ≤ (w n) 0 ∧ (w n) 0 ≤ 1 - (s n).1 := by
      filter_upwards [hw_mem] with n hn
      have hlt : (s n).1 < 1 :=
        Subtype.coe_lt_coe.mpr (strictMono_lt_of_tendsto hs_mono hs_lim n)
      rwa [remarkOnePhi_def, ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
        mem_image_euclideanDim1Equiv] at hn
    have hge : 0 ≤ v 0 := ge_of_tendsto hw0_lim (hbounds.mono fun _ h ↦ h.1)
    have hle : v 0 ≤ 1 - topPt.1 := le_of_tendsto_of_tendsto hw0_lim hs_val
      (hbounds.mono fun _ h ↦ h.2)
    have hv0 : v 0 = 0 := by dsimp [topPt] at hle; linarith
    rw [Set.mem_singleton_iff, ← euclideanDim1Equiv.apply_symm_apply v,
      euclideanDim1Equiv_symm_apply, hv0]
  · rw [Set.mem_singleton_iff] at hv
    subst hv
    rw [mem_leftLimitSetMap_iff_of_pos hpos]
    intro s hs_mono hs_lim
    refine TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mpr
      ⟨fun _ ↦ euclideanDim1Equiv 0, tendsto_const_nhds, Eventually.of_forall fun n ↦ ?_⟩
    have hlt : (s n).1 < 1 :=
      Subtype.coe_lt_coe.mpr (strictMono_lt_of_tendsto hs_mono hs_lim n)
    rw [remarkOnePhi_def, ite_eq_left_iff.mpr fun h ↦ absurd hlt h, mem_image_euclideanDim1Equiv]
    exact ⟨le_rfl, sub_nonneg.mpr hlt.le⟩

/-- For $O = (0, 1) \subseteq \mathbb{R}$, the lower inverse $\phi^{-1}(O)$ of `remarkOnePhi` is
$[0, 1)$. -/
theorem preimage_remarkOnePhi_Ioo :
    SetValuedMap.preimage remarkOnePhi (euclideanDim1Equiv '' Set.Ioo 0 1) =
      {t : Set.Icc (0 : ℝ) 1 | t.1 < 1} := by
  ext t
  rw [SetValuedMap.mem_preimage_iff, Set.mem_ofPred_eq, remarkOnePhi_def]
  split_ifs with ht
  · refine ⟨fun _ ↦ ht, fun _ ↦ ?_⟩
    let x : ℝ := min (1 / 2) ((1 - t.1) / 2)
    have hx_pos : 0 < x := lt_min (by norm_num) (by linarith)
    refine ⟨euclideanDim1Equiv x, ?_, ?_⟩
    · rw [mem_image_euclideanDim1Equiv]
      exact ⟨hx_pos.le, (min_le_right _ _).trans (by linarith)⟩
    · rw [mem_image_euclideanDim1Equiv]
      exact ⟨hx_pos, (min_le_left _ _).trans_lt (by norm_num)⟩
  · refine ⟨fun ⟨v, hv1, hv2⟩ ↦ ?_, fun h ↦ absurd h ht⟩
    rw [Set.mem_singleton_iff] at hv1
    subst hv1
    rw [mem_image_euclideanDim1Equiv, euclideanDim1Equiv_apply_zero, Set.mem_Ioo] at hv2
    linarith

/-- For $O = (0, 1)$, the right endpoint $1$ does not belong to $\vec{\phi}^{-1}(O)$ for
`remarkOnePhi`. -/
theorem top_notMem_preimage_leftLimitSetMap_remarkOnePhi :
    (⟨1, zero_le_one, le_rfl⟩ : Set.Icc (0 : ℝ) 1) ∉
      SetValuedMap.preimage (leftLimitSetMap remarkOnePhi)
        (euclideanDim1Equiv '' Set.Ioo 0 1) := by
  rw [SetValuedMap.mem_preimage_iff, leftLimitSetMap_remarkOnePhi_top,
    Set.singleton_inter_nonempty, mem_image_euclideanDim1Equiv, euclideanDim1Equiv_apply_zero,
    Set.mem_Ioo]
  intro h
  linarith

/-- For $O = (0, 1)$, the right endpoint $1$ belongs to $\vec{\phi}^{-1}(\overline{O})$ for
`remarkOnePhi`. -/
theorem top_mem_preimage_leftLimitSetMap_closure_remarkOnePhi :
    (⟨1, zero_le_one, le_rfl⟩ : Set.Icc (0 : ℝ) 1) ∈
      SetValuedMap.preimage (leftLimitSetMap remarkOnePhi)
        (closure (euclideanDim1Equiv '' Set.Ioo 0 1)) := by
  rw [SetValuedMap.mem_preimage_iff, leftLimitSetMap_remarkOnePhi_top,
    Set.singleton_inter_nonempty]
  have hmem : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (zero_ne_one' ℝ)]
    exact ⟨le_rfl, zero_le_one⟩
  exact image_closure_subset_closure_image euclideanDim1Equiv.continuous ⟨0, hmem, rfl⟩

end RemarkOne

/-! ### Repaired necessity conditions and dimension-1 convex-set necessity -/

section RepairedNecessity

/-- Left-oscillation exclusion restricted to convex bounded open sets
$O \subseteq \mathbb{R}^d$: for every $t \in (0, T]$ and every convex bounded open set $O$, if
$(t - \delta, t) \cap [0, T] \subseteq \Gamma^{-1}(O)$ for some $\delta > 0$, then
$\overrightarrow{\Gamma \cap O}_t \neq \emptyset$. -/
def IsNonOscillatingFromLeftOnConvex {d : ℕ} {T : ℝ}
    (Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ t : Set.Icc (0 : ℝ) T, 0 < t.1 → ∀ O : Set (EuclideanSpace ℝ (Fin d)),
    Convex ℝ O → IsOpen O → Bornology.IsBounded O →
    (∃ δ > 0, ∀ s : Set.Icc (0 : ℝ) T, t.1 - δ < s.1 → s.1 < t.1 →
      s ∈ SetValuedMap.preimage Γ O) →
    (leftLimitSetMap (fun s ↦ Γ s ∩ O) t).Nonempty

lemma isNonOscillatingFromLeftOnConvex_def {d : ℕ} {T : ℝ}
    (Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))) :
    IsNonOscillatingFromLeftOnConvex Γ =
      (∀ t : Set.Icc (0 : ℝ) T, 0 < t.1 → ∀ O : Set (EuclideanSpace ℝ (Fin d)),
        Convex ℝ O → IsOpen O → Bornology.IsBounded O →
        (∃ δ > 0, ∀ s : Set.Icc (0 : ℝ) T, t.1 - δ < s.1 → s.1 < t.1 →
          s ∈ SetValuedMap.preimage Γ O) →
        (leftLimitSetMap (fun s ↦ Γ s ∩ O) t).Nonempty) := rfl

/-- Left-oscillation exclusion restricted to open Euclidean balls
$\mathbb{B}(c, r) \subseteq \mathbb{R}^d$ with $r > 0$. -/
def IsNonOscillatingFromLeftBalls {d : ℕ} {T : ℝ}
    (Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ t : Set.Icc (0 : ℝ) T, 0 < t.1 → ∀ (c : EuclideanSpace ℝ (Fin d)) (r : ℝ),
    0 < r →
    (∃ δ > 0, ∀ s : Set.Icc (0 : ℝ) T, t.1 - δ < s.1 → s.1 < t.1 →
      s ∈ SetValuedMap.preimage Γ (Metric.ball c r)) →
    (leftLimitSetMap (fun s ↦ Γ s ∩ Metric.ball c r) t).Nonempty

lemma isNonOscillatingFromLeftBalls_def {d : ℕ} {T : ℝ}
    (Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))) :
    IsNonOscillatingFromLeftBalls Γ =
      (∀ t : Set.Icc (0 : ℝ) T, 0 < t.1 → ∀ (c : EuclideanSpace ℝ (Fin d)) (r : ℝ),
        0 < r →
        (∃ δ > 0, ∀ s : Set.Icc (0 : ℝ) T, t.1 - δ < s.1 → s.1 < t.1 →
          s ∈ SetValuedMap.preimage Γ (Metric.ball c r)) →
        (leftLimitSetMap (fun s ↦ Γ s ∩ Metric.ball c r) t).Nonempty) := rfl

/-- `IsNonOscillatingFromLeft` implies `IsNonOscillatingFromLeftOnConvex`. -/
theorem IsNonOscillatingFromLeft.onConvex {d : ℕ} {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))}
    (h : IsNonOscillatingFromLeft Γ) : IsNonOscillatingFromLeftOnConvex Γ :=
  fun t ht O _ hO_open hO_bdd hpre ↦ h t ht O hO_open hO_bdd hpre

/-- `IsNonOscillatingFromLeftOnConvex` implies `IsNonOscillatingFromLeftBalls`. -/
theorem IsNonOscillatingFromLeftOnConvex.balls {d : ℕ} {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))}
    (h : IsNonOscillatingFromLeftOnConvex Γ) : IsNonOscillatingFromLeftBalls Γ :=
  fun t ht c r _ hpre ↦
    h t ht (Metric.ball c r) (convex_ball c r) Metric.isOpen_ball Metric.isBounded_ball hpre

/-- `IsNonOscillatingFromLeft` implies `IsNonOscillatingFromLeftBalls`. -/
theorem IsNonOscillatingFromLeft.balls {d : ℕ} {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))}
    (h : IsNonOscillatingFromLeft Γ) : IsNonOscillatingFromLeftBalls Γ :=
  h.onConvex.balls

/-- If a càdlàg selection $y \in \mathsf{D}(\Gamma)$ takes values in $O$ on $(t - \delta, t)$ for
some $\delta > 0$ at $t > 0$, then its left limit $y(t-)$ belongs to
$\overrightarrow{\Gamma \cap O}_t$. -/
theorem cadlagLeftLim_mem_leftLimitSetMap_inter {d : ℕ} {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))}
    {y : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d)} (hy : y ∈ cadlagSelections Γ)
    {t : Set.Icc (0 : ℝ) T} (ht : 0 < t.1) {O : Set (EuclideanSpace ℝ (Fin d))}
    (hO : ∃ δ > 0, ∀ s : Set.Icc (0 : ℝ) T, t.1 - δ < s.1 → s.1 < t.1 → y s ∈ O) :
    cadlagLeftLim y t ∈ leftLimitSetMap (fun s ↦ Γ s ∩ O) t := by
  rcases hO with ⟨δ, hδ, hyO⟩
  rw [mem_leftLimitSetMap_iff_of_pos ht]
  intro s hs_mono hs_lim
  have hev : ∀ᶠ n in atTop, t.1 - δ < (s n).1 := by
    have hval : Tendsto (fun n ↦ (s n).1) atTop (𝓝 t.1) :=
      (continuous_subtype_val.tendsto t).comp hs_lim
    exact hval.eventually (Ioi_mem_nhds (by linarith))
  refine TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mpr
    ⟨fun n ↦ y (s n), tendsto_seq_cadlagLeftLim hy.1 ht hs_mono hs_lim, ?_⟩
  filter_upwards [hev] with n hn
  exact ⟨hy.2 (s n),
    hyO (s n) hn (Subtype.coe_lt_coe.mpr (strictMono_lt_of_tendsto hs_mono hs_lim n))⟩

/-- In any dimension $d$, if some single càdlàg selection $y \in \mathsf{D}(\Gamma)$ remains in $O$
on $(t - \delta, t)$ for $t > 0$ and $\delta > 0$, then
$\overrightarrow{\Gamma \cap O}_t \neq \emptyset$. -/
theorem nonempty_leftLimitSetMap_inter_of_exists_cadlagSelection {d : ℕ} {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))}
    {t : Set.Icc (0 : ℝ) T} (ht : 0 < t.1) {O : Set (EuclideanSpace ℝ (Fin d))}
    (hsel : ∃ y ∈ cadlagSelections Γ, ∃ δ > 0,
      ∀ s : Set.Icc (0 : ℝ) T, t.1 - δ < s.1 → s.1 < t.1 → y s ∈ O) :
    (leftLimitSetMap (fun s ↦ Γ s ∩ O) t).Nonempty := by
  rcases hsel with ⟨y, hy, hO⟩
  exact ⟨cadlagLeftLim y t, cadlagLeftLim_mem_leftLimitSetMap_inter hy ht hO⟩

/-- In dimension $d = 1$, `IsNonOscillatingFromLeftOnConvex` and `IsNonOscillatingFromLeftBalls`
are equivalent because every nonempty convex bounded open subset of $\mathbb{R}$ is an open ball. -/
theorem isNonOscillatingFromLeftOnConvex_iff_balls_dim1 {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin 1))} :
    IsNonOscillatingFromLeftOnConvex Γ ↔ IsNonOscillatingFromLeftBalls Γ := by
  refine ⟨IsNonOscillatingFromLeftOnConvex.balls,
    fun hballs t ht O hO_conv hO_open hO_bdd hpre ↦ ?_⟩
  rcases hpre with ⟨δ, hδ, hδ_pre⟩
  rcases exists_mem_Ioo_left ht hδ with ⟨s₀, hs₀_gt, hs₀_lt⟩
  rcases hδ_pre s₀ hs₀_gt hs₀_lt with ⟨w₀, _, hw₀O⟩
  let U : Set ℝ := euclideanDim1Equiv ⁻¹' O
  have hU_ne : U.Nonempty := ⟨w₀ 0, by simp [U, hw₀O]⟩
  have hU_conv : Convex ℝ U := hO_conv.linear_preimage euclideanDim1Equiv.toLinearMap
  have hU_open : IsOpen U := hO_open.preimage euclideanDim1Equiv.continuous
  rcases bddBelow_bddAbove_preimage_dim1 hO_bdd with ⟨hU_below, hU_above⟩
  let a : ℝ := sInf U
  let b : ℝ := sSup U
  have hU_sub : U ⊆ Set.Ioo a b := by
    intro x hx
    rcases Metric.isOpen_iff.mp hU_open x hx with ⟨r, hr, hball⟩
    have h1 : x - r / 2 ∈ U := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]
      linarith)
    have h2 : x + r / 2 ∈ U := hball (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
      linarith)
    exact ⟨lt_of_le_of_lt (csInf_le hU_below h1) (by linarith),
      lt_of_lt_of_le (by linarith) (le_csSup hU_above h2)⟩
  have hab : a < b := by
    rcases hU_ne with ⟨x, hx⟩
    exact (hU_sub hx).1.trans (hU_sub hx).2
  have hU_eq : U = Set.Ioo a b := by
    refine Set.Subset.antisymm hU_sub fun x ⟨hax, hxb⟩ ↦ ?_
    rcases exists_lt_of_csInf_lt hU_ne hax with ⟨u₁, hu₁U, hu₁x⟩
    rcases exists_lt_of_lt_csSup hU_ne hxb with ⟨u₂, hu₂U, hxu₂⟩
    exact mem_of_convex_real hU_conv hu₁U hu₂U hu₁x.le hxu₂.le
  have hO_eq : O = Metric.ball (euclideanDim1Equiv ((a + b) / 2)) ((b - a) / 2) := by
    ext v
    have hvU : v ∈ O ↔ v 0 ∈ U := by simp [U]
    rw [hvU, hU_eq, Set.mem_Ioo, Metric.mem_ball, dist_euclideanDim1,
      euclideanDim1Equiv_apply_zero, abs_lt]
    constructor <;> intro h <;> constructor <;> linarith
  rw [hO_eq]
  exact hballs t ht (euclideanDim1Equiv ((a + b) / 2)) ((b - a) / 2) (by linarith)
    ⟨δ, hδ, by rwa [← hO_eq]⟩

/-- Repaired necessity in dimension $d = 1$: if $\Gamma : [0, T] \rightrightarrows \mathbb{R}$ has
convex fibers, full domain, and a càdlàg representation, then $\Gamma$ satisfies
`IsNonOscillatingFromLeftOnConvex`. -/
theorem isNonOscillatingFromLeftOnConvex_of_hasCadlagRepresentation_dim1 {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin 1))}
    (hconv : ∀ s, Convex ℝ (Γ s)) (hfull : HasFullDomain Γ)
    (hrep : HasCadlagRepresentation Γ) :
    IsNonOscillatingFromLeftOnConvex Γ := by
  rw [isNonOscillatingFromLeftOnConvex_def]
  intro t ht O hO_conv hO_open hO_bdd ⟨δ, hδ, hpre⟩
  have hne : (Γ t).Nonempty := hfull.nonempty t
  rw [hrep t, closure_nonempty_iff] at hne
  rcases hne with ⟨_, y, hy, _⟩
  let vL : EuclideanSpace ℝ (Fin 1) := cadlagLeftLim y t
  have hy_lim : Tendsto y (𝓝[<] t) (𝓝 vL) := tendsto_cadlagLeftLim hy.1 ht
  by_cases hvL : vL ∈ O
  · have hmem : y ⁻¹' O ∈ 𝓝[<] t := hy_lim (hO_open.mem_nhds hvL)
    rcases Metric.mem_nhdsWithin_iff.mp hmem with ⟨δ₁, hδ₁, hball⟩
    refine ⟨vL, cadlagLeftLim_mem_leftLimitSetMap_inter hy ht ⟨δ₁, hδ₁, fun s hs_gt hs_lt ↦ ?_⟩⟩
    apply hball
    refine ⟨?_, Subtype.coe_lt_coe.mp hs_lt⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]
    linarith
  · let U : Set ℝ := euclideanDim1Equiv ⁻¹' O
    have hU_conv : Convex ℝ U := hO_conv.linear_preimage euclideanDim1Equiv.toLinearMap
    have hU_open : IsOpen U := hO_open.preimage euclideanDim1Equiv.continuous
    rcases bddBelow_bddAbove_preimage_dim1 hO_bdd with ⟨hU_below, hU_above⟩
    rcases exists_mem_Ioo_left ht hδ with ⟨s₀, hs₀_gt, hs₀_lt⟩
    rcases hpre s₀ hs₀_gt hs₀_lt with ⟨w₀, _, hw₀O⟩
    have hU_ne : U.Nonempty := ⟨w₀ 0, by simp [U, hw₀O]⟩
    have hL_notMem : vL 0 ∉ U := by simp [U, hvL]
    have hdich : (∀ u ∈ U, vL 0 ≤ u) ∨ (∀ u ∈ U, u ≤ vL 0) := by
      by_contra! hboth
      rcases hboth with ⟨⟨u₁, hu₁U, hu₁L⟩, ⟨u₂, hu₂U, hLu₂⟩⟩
      exact hL_notMem (mem_of_convex_real hU_conv hu₁U hu₂U hu₁L.le hLu₂.le)
    rcases hdich with hge | hle
    · let a : ℝ := sInf U
      have hLa : vL 0 ≤ a := le_csInf hU_ne hge
      refine ⟨euclideanDim1Equiv a, mem_leftLimitSetMap_of_forall_pos ht fun ε hε ↦ ?_⟩
      rcases exists_lt_of_csInf_lt hU_ne (lt_add_of_pos_right a hε) with ⟨u, huU, hu_lt⟩
      rcases Metric.isOpen_iff.mp hU_open u huU with ⟨r, hr, hr_sub⟩
      have hu_sub : u - r / 2 ∈ U := hr_sub (by
        rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg,
          abs_of_pos (by positivity)]
        linarith)
      have hau : a < u := lt_of_le_of_lt (csInf_le hU_below hu_sub) (by linarith)
      have hLu : 0 < u - vL 0 := by linarith
      rcases Metric.mem_nhdsWithin_iff.mp
        (hy_lim.eventually (Metric.ball_mem_nhds vL hLu)) with ⟨δ₁, hδ₁, hball⟩
      refine ⟨min δ δ₁, lt_min hδ hδ₁, fun s hs_gt hs_lt ↦ ?_⟩
      have hs_δ : t.1 - δ < s.1 := lt_of_le_of_lt (by linarith [min_le_left δ δ₁]) hs_gt
      have hs_δ₁ : t.1 - δ₁ < s.1 := lt_of_le_of_lt (by linarith [min_le_right δ δ₁]) hs_gt
      have hys_dist : dist (y s) vL < u - vL 0 := hball ⟨by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]
        linarith, Subtype.coe_lt_coe.mp hs_lt⟩
      rw [dist_euclideanDim1] at hys_dist
      have hys_lt : (y s) 0 < u := by linarith [(abs_lt.mp hys_dist).2]
      rcases hpre s hs_δ hs_lt with ⟨w, hwΓ, hwO⟩
      have hwU : w 0 ∈ U := by simp [U, hwO]
      have haw : a ≤ w 0 := csInf_le hU_below hwU
      by_cases hwu : w 0 ≤ u
      · refine ⟨w, ⟨hwΓ, hwO⟩, ?_⟩
        rw [dist_euclideanDim1, euclideanDim1Equiv_apply_zero, abs_of_nonneg (sub_nonneg.mpr haw)]
        linarith
      · push Not at hwu
        have huΓ : euclideanDim1Equiv u ∈ Γ s :=
          mem_of_convex_real ((hconv s).linear_preimage euclideanDim1Equiv.toLinearMap)
            (by simp [hy.2 s]) (by simp [hwΓ]) hys_lt.le hwu.le
        refine ⟨euclideanDim1Equiv u, ⟨huΓ, huU⟩, ?_⟩
        rw [dist_euclideanDim1, euclideanDim1Equiv_apply_zero, euclideanDim1Equiv_apply_zero,
          abs_of_pos (sub_pos.mpr hau)]
        linarith
    · let b : ℝ := sSup U
      have hbL : b ≤ vL 0 := csSup_le hU_ne hle
      refine ⟨euclideanDim1Equiv b, mem_leftLimitSetMap_of_forall_pos ht fun ε hε ↦ ?_⟩
      rcases exists_lt_of_lt_csSup hU_ne (sub_lt_self b hε) with ⟨u, huU, hu_gt⟩
      rcases Metric.isOpen_iff.mp hU_open u huU with ⟨r, hr, hr_sub⟩
      have hu_add : u + r / 2 ∈ U := hr_sub (by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
        linarith)
      have hub : u < b := lt_of_lt_of_le (by linarith) (le_csSup hU_above hu_add)
      have huL : 0 < vL 0 - u := by linarith
      rcases Metric.mem_nhdsWithin_iff.mp
        (hy_lim.eventually (Metric.ball_mem_nhds vL huL)) with ⟨δ₁, hδ₁, hball⟩
      refine ⟨min δ δ₁, lt_min hδ hδ₁, fun s hs_gt hs_lt ↦ ?_⟩
      have hs_δ : t.1 - δ < s.1 := lt_of_le_of_lt (by linarith [min_le_left δ δ₁]) hs_gt
      have hs_δ₁ : t.1 - δ₁ < s.1 := lt_of_le_of_lt (by linarith [min_le_right δ δ₁]) hs_gt
      have hys_dist : dist (y s) vL < vL 0 - u := hball ⟨by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]
        linarith, Subtype.coe_lt_coe.mp hs_lt⟩
      rw [dist_euclideanDim1] at hys_dist
      have hys_gt : u < (y s) 0 := by linarith [(abs_lt.mp hys_dist).1]
      rcases hpre s hs_δ hs_lt with ⟨w, hwΓ, hwO⟩
      have hwU : w 0 ∈ U := by simp [U, hwO]
      have hwb : w 0 ≤ b := le_csSup hU_above hwU
      by_cases hwu : u ≤ w 0
      · refine ⟨w, ⟨hwΓ, hwO⟩, ?_⟩
        rw [dist_euclideanDim1, euclideanDim1Equiv_apply_zero, abs_of_nonpos (sub_nonpos.mpr hwb)]
        linarith
      · push Not at hwu
        have huΓ : euclideanDim1Equiv u ∈ Γ s :=
          mem_of_convex_real ((hconv s).linear_preimage euclideanDim1Equiv.toLinearMap)
            (by simp [hwΓ]) (by simp [hy.2 s]) hwu.le hys_gt.le
        refine ⟨euclideanDim1Equiv u, ⟨huΓ, huU⟩, ?_⟩
        rw [dist_euclideanDim1, euclideanDim1Equiv_apply_zero, euclideanDim1Equiv_apply_zero,
          abs_of_neg (sub_neg.mpr hub)]
        linarith

/-- In dimension $d = 1$, convex fibers, full domain, and a càdlàg representation imply
`IsNonOscillatingFromLeftBalls`. -/
theorem isNonOscillatingFromLeftBalls_of_hasCadlagRepresentation_dim1 {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin 1))}
    (hconv : ∀ s, Convex ℝ (Γ s)) (hfull : HasFullDomain Γ)
    (hrep : HasCadlagRepresentation Γ) :
    IsNonOscillatingFromLeftBalls Γ :=
  (isNonOscillatingFromLeftOnConvex_of_hasCadlagRepresentation_dim1 hconv hfull hrep).balls

/-- Combined repaired necessity package in dimension $d = 1$: if
$\Gamma : [0, T] \rightrightarrows \mathbb{R}$ has convex fibers, full domain, and a càdlàg
representation, then its fibers are closed, $\Gamma$ is $\tau_r$-inner-semicontinuous,
$\vec{\Gamma}$ has full domain, and $\Gamma$ satisfies `IsNonOscillatingFromLeftOnConvex`. -/
theorem necessity_of_hasCadlagRepresentation_dim1 {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin 1))}
    (hconv : ∀ s, Convex ℝ (Γ s)) (hfull : HasFullDomain Γ)
    (hrep : HasCadlagRepresentation Γ) :
    (∀ t, IsClosed (Γ t)) ∧ IsTauRIsc Γ ∧ HasFullDomain (leftLimitSetMap Γ) ∧
      IsNonOscillatingFromLeftOnConvex Γ :=
  ⟨isClosed_of_hasCadlagRepresentation hrep,
    isTauRIsc_of_hasCadlagRepresentation hrep,
    hasFullDomain_leftLimitSetMap_of_hasCadlagRepresentation hrep hfull,
    isNonOscillatingFromLeftOnConvex_of_hasCadlagRepresentation_dim1 hconv hfull hrep⟩

end RepairedNecessity

end Papers.arxiv_2204_04632
