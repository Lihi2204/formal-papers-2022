module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naresh Garg, Neeraj Misra, "A unified study
   for estimation of order restricted location/scale parameters under the generalized Pitman
   nearness criterion", arXiv:2209.10803, https://arxiv.org/abs/2209.10803. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2209_10803.LocationModel

/-!
# Location Shrinkage Theorems, Corollaries, and Monotone Median Lemmas

Formalization of Sections 3.1–3.2 in Garg and Misra (`arXiv:2209.10803`): shrinkage estimators
for `θ₁` and `θ₂` under `GPN`, intermediate-estimator and `PNLEE` corollaries, and monotone
likelihood-ratio comparison of conditional medians (`Paper4.tex` L193–262, L546–570).
Strict `GPN > 1/2` requires `ContinuousAt W 0` and `HasStrictMedianNeighborhood`.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2209_10803

section ClampHelpers

/-- Extended-real clamping of `ψ t` to `[l t, u t]` for `l, u : ℝ → EReal`. -/
def locClampEReal (l u : ℝ → EReal) (ψ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (max (l t) (min (ψ t : EReal) (u t))).toReal
/-- Function-level unfolding lemma for `locClampEReal`. -/
theorem locClampEReal_def (l u : ℝ → EReal) (ψ : ℝ → ℝ) :
    locClampEReal l u ψ = fun t ↦ (max (l t) (min (ψ t : EReal) (u t))).toReal := by rfl
/-- Pointwise unfolding lemma for `locClampEReal`. -/
theorem locClampEReal_apply (l u : ℝ → EReal) (ψ : ℝ → ℝ) (t : ℝ) :
    locClampEReal l u ψ t = (max (l t) (min (ψ t : EReal) (u t))).toReal := by rfl
/-- Measurability of `locClampEReal l u ψ` when `l`, `u`, and `ψ` are measurable. -/
theorem measurable_locClampEReal {l u : ℝ → EReal} {ψ : ℝ → ℝ} (hl : Measurable l)
    (hu : Measurable u) (hψ : Measurable ψ) : Measurable (locClampEReal l u ψ) :=
  (hl.max (hψ.coe_real_ereal.min hu)).ereal_toReal

/-- Simplification of `locClampEReal` when both bounds are real-valued coercions. -/
@[simp] theorem locClampEReal_coe_coe (l₀ u₀ ψ : ℝ → ℝ) (t : ℝ) :
    locClampEReal (fun s ↦ (l₀ s : EReal)) (fun s ↦ (u₀ s : EReal)) ψ t =
      max (l₀ t) (min (ψ t) (u₀ t)) := by
  rw [locClampEReal_apply, ← EReal.coe_strictMono.monotone.map_min,
    ← EReal.coe_strictMono.monotone.map_max, EReal.toReal_coe]
/-- Simplification of `locClampEReal` for a finite lower bound and `⊤` upper bound. -/
@[simp] theorem locClampEReal_coe_top (l₀ ψ : ℝ → ℝ) (t : ℝ) :
    locClampEReal (fun s ↦ (l₀ s : EReal)) (fun _ ↦ ⊤) ψ t = max (l₀ t) (ψ t) := by
  rw [locClampEReal_apply, min_top_right, ← EReal.coe_strictMono.monotone.map_max, EReal.toReal_coe]
/-- Simplification of `locClampEReal` for a `⊥` lower bound and finite upper bound. -/
@[simp] theorem locClampEReal_bot_coe (u₀ ψ : ℝ → ℝ) (t : ℝ) :
    locClampEReal (fun _ ↦ ⊥) (fun s ↦ (u₀ s : EReal)) ψ t = min (ψ t) (u₀ t) := by
  rw [locClampEReal_apply, max_bot_left, ← EReal.coe_strictMono.monotone.map_min, EReal.toReal_coe]
/-- Simplification of `locClampEReal` when the bounds are `⊥` and `⊤`. -/
@[simp] theorem locClampEReal_bot_top (ψ : ℝ → ℝ) (t : ℝ) :
    locClampEReal (fun _ ↦ ⊥) (fun _ ↦ ⊤) ψ t = ψ t := by
  rw [locClampEReal_apply, min_top_right, max_bot_left, EReal.toReal_coe]

/-- Finite real-valued clamping `max (l t) (min (ψ t) (u t))`. -/
def locClamp (l u ψ : ℝ → ℝ) (t : ℝ) : ℝ := max (l t) (min (ψ t) (u t))
/-- Function-level unfolding lemma for `locClamp`. -/
theorem locClamp_def (l u ψ : ℝ → ℝ) :
    locClamp l u ψ = fun t ↦ max (l t) (min (ψ t) (u t)) := by rfl
/-- Pointwise unfolding lemma for `locClamp`. -/
@[simp] theorem locClamp_apply (l u ψ : ℝ → ℝ) (t : ℝ) :
    locClamp l u ψ t = max (l t) (min (ψ t) (u t)) := by rfl
/-- Measurability of `locClamp l u ψ` when `l`, `u`, and `ψ` are measurable. -/
theorem measurable_locClamp {l u ψ : ℝ → ℝ} (hl : Measurable l) (hu : Measurable u)
    (hψ : Measurable ψ) : Measurable (locClamp l u ψ) := hl.max (hψ.min hu)
/-- `locClamp` agrees with `locClampEReal` on finite coerced bounds. -/
theorem locClamp_eq_locClampEReal (l u ψ : ℝ → ℝ) (t : ℝ) : locClamp l u ψ t =
    locClampEReal (fun s ↦ (l s : EReal)) (fun s ↦ (u s : EReal)) ψ t := by simp

/-- The order-restricted bivariate location parameter space is nonempty. -/
theorem orderedLocationSet_nonempty : orderedLocationSet.Nonempty :=
  ⟨(0, 0), by rw [mem_orderedLocationSet_iff]⟩

private lemma locClampEReal_between {l u : EReal} {ψ₀ m : ℝ} (hlm : l ≤ (m : EReal))
    (hmu : (m : EReal) ≤ u) : let c := (max l (min (ψ₀ : EReal) u)).toReal
    (c = ψ₀ ∨ ((ψ₀ : EReal) < l ∧ ψ₀ < c ∧ (c : EReal) ≤ l) ∨
      (u < (ψ₀ : EReal) ∧ u ≤ (c : EReal) ∧ c < ψ₀)) ∧
      (¬ (l ≤ (ψ₀ : EReal) ∧ (ψ₀ : EReal) ≤ u) → c ≠ ψ₀) := by
  intro c; have hlu : l ≤ u := hlm.trans hmu
  rcases lt_or_ge (ψ₀ : EReal) l with hlt | hle
  · have hc : (c : EReal) = l := by dsimp [c]; rw [min_eq_left (hlt.trans_le hlu).le,
      max_eq_left hlt.le, EReal.coe_toReal (hlm.trans_lt (EReal.coe_lt_top m)).ne
        ((EReal.bot_lt_coe ψ₀).trans hlt).ne']
    have hr := EReal.coe_lt_coe_iff.1 (hc ▸ hlt)
    exact ⟨Or.inr (Or.inl ⟨hlt, hr, hc.le⟩), fun _ ↦ hr.ne'⟩
  · rcases lt_or_ge u (ψ₀ : EReal) with hult | hule
    · have hc : (c : EReal) = u := by dsimp [c]; rw [min_eq_right hult.le, max_eq_right hlu,
        EReal.coe_toReal (hult.trans (EReal.coe_lt_top ψ₀)).ne
          ((EReal.bot_lt_coe m).trans_le hmu).ne']
      have hr := EReal.coe_lt_coe_iff.1 (hc.symm ▸ hult)
      exact ⟨Or.inr (Or.inr ⟨hult, hc.symm.le, hr⟩), fun _ ↦ hr.ne⟩
    · exact ⟨Or.inl (by dsimp [c]; rw [min_eq_left hule, max_eq_right hle, EReal.toReal_coe]),
        fun h ↦ absurd ⟨hle, hule⟩ h⟩

end ClampHelpers

section PrivateBridges

private lemma locCondGPN_between {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {W : ℝ → ℝ} (hW : IsGeneralLocationLoss W) {l u : EReal}
    (hlm : l ≤ (μ.quantile (1 / 2) : EReal)) (hmu : (μ.quantile (1 / 2) : EReal) ≤ u) {c ψ₀ : ℝ}
    (hc : c = ψ₀ ∨ ((ψ₀ : EReal) < l ∧ ψ₀ < c ∧ (c : EReal) ≤ l) ∨
      (u < (ψ₀ : EReal) ∧ u ≤ (c : EReal) ∧ c < ψ₀)) :
    (1 / 2 : ℝ) ≤ locCondGPN μ W c ψ₀ ∧ (ContinuousAt W 0 →
      HasStrictMedianNeighborhood μ (μ.quantile (1 / 2)) → c ≠ ψ₀ →
        (1 / 2 : ℝ) < locCondGPN μ W c ψ₀) := by
  rcases hc with rfl | ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
  · exact ⟨by simp, fun _ _ h ↦ absurd rfl h⟩
  · exact (fun h ↦ ⟨half_le_locCondGPN μ hW h, fun hW0 hm _ ↦ half_lt_locCondGPN μ hW hm h
      (Or.inl hW0)⟩) (Or.inl ⟨h1, EReal.coe_le_coe_iff.1 (h2.trans hlm)⟩)
  · exact (fun h ↦ ⟨half_le_locCondGPN μ hW h, fun hW0 hm _ ↦ half_lt_locCondGPN μ hW hm h
      (Or.inl hW0)⟩) (Or.inr ⟨EReal.coe_le_coe_iff.1 (hmu.trans h1), h2⟩)

private lemma half_le_integral_mul_locDiffPDF {f : ℝ × ℝ → ℝ} (hf : IsBivariateDensity f)
    (lam : ℝ) {F : ℝ → ℝ} (hint : Integrable (fun t ↦ F t * locDiffPDF f lam t) volume)
    (hF : ∀ t, 0 < locDiffPDF f lam t → (1 / 2 : ℝ) ≤ F t) :
    (1 / 2 : ℝ) ≤ ∫ t, F t * locDiffPDF f lam t := by
  rw [show (1 / 2 : ℝ) = ∫ t, (1 / 2 : ℝ) * locDiffPDF f lam t by
    rw [integral_const_mul, integral_locDiffPDF_eq_one hf lam, mul_one]]
  refine integral_mono ((integrable_locDiffPDF hf lam).const_mul (1 / 2)) hint fun t ↦ ?_
  exact (lt_or_ge 0 (locDiffPDF f lam t)).elim (fun ht ↦ mul_le_mul_of_nonneg_right (hF t ht) ht.le)
    fun ht ↦ by simp [le_antisymm ht (locDiffPDF_nonneg hf lam t)]

private lemma half_lt_integral_mul_locDiffPDF {f : ℝ × ℝ → ℝ} (hf : IsBivariateDensity f)
    (lam : ℝ) {F : ℝ → ℝ} (hint : Integrable (fun t ↦ F t * locDiffPDF f lam t) volume)
    (hF_le : ∀ t, 0 < locDiffPDF f lam t → (1 / 2 : ℝ) ≤ F t) {S : Set ℝ}
    (hS : MeasurableSet S) (hS_pos : 0 < ∫ t in S, locDiffPDF f lam t)
    (hF_lt : ∀ t ∈ S, 0 < locDiffPDF f lam t → (1 / 2 : ℝ) < F t) :
    (1 / 2 : ℝ) < ∫ t, F t * locDiffPDF f lam t := by
  by_contra hnot
  have hhalf := (integrable_locDiffPDF hf lam).const_mul (1 / 2)
  have hΔ0 : ∫ t, (F t * locDiffPDF f lam t - (1 / 2 : ℝ) * locDiffPDF f lam t) = 0 := by
    rw [integral_sub hint hhalf, le_antisymm (not_lt.1 hnot)
      (half_le_integral_mul_locDiffPDF hf lam hint hF_le), integral_const_mul,
      integral_locDiffPDF_eq_one hf lam]; ring
  have hS_ae : (fun t ↦ locDiffPDF f lam t) =ᵐ[volume.restrict S] 0 := by
    filter_upwards [ae_restrict_of_ae ((integral_eq_zero_iff_of_nonneg (fun t ↦
      (lt_or_ge 0 (locDiffPDF f lam t)).elim
        (fun ht ↦ sub_nonneg.2 (mul_le_mul_of_nonneg_right (hF_le t ht) ht.le))
        fun ht ↦ by simp [le_antisymm ht (locDiffPDF_nonneg hf lam t)])
      (hint.sub hhalf)).1 hΔ0), ae_restrict_mem hS] with t ht htS
    exact (lt_or_ge 0 (locDiffPDF f lam t)).elim
      (fun hp ↦ absurd ht (sub_pos.2 (mul_lt_mul_of_pos_right (hF_lt t htS hp) hp)).ne')
      fun hl ↦ le_antisymm hl (locDiffPDF_nonneg hf lam t)
  linarith [show ∫ t in S, locDiffPDF f lam t = 0 by rw [integral_congr_ae hS_ae]; simp]

private lemma diff_pos_of_lt_one {f : ℝ × ℝ → ℝ} (hf : IsBivariateDensity f)
    {A B : Set (ℝ × ℝ)} (hp : ∀ θ ∈ orderedLocationSet, (bivariateLocationMeasure f θ).real A < 1)
    (hsub : Aᶜ ⊆ B) :
    ∀ θ ∈ orderedLocationSet, 0 < (bivariateLocationMeasure f θ).real B := fun θ hθ ↦ by
  have := isProbabilityMeasure_bivariateLocationMeasure hf θ
  have h1 : (1 : ℝ) ≤ (bivariateLocationMeasure f θ).real A +
      (bivariateLocationMeasure f θ).real Aᶜ := by
    simpa [union_compl_self, probReal_univ] using
      measureReal_union_le (μ := bivariateLocationMeasure f θ) A Aᶜ
  linarith [measureReal_mono (μ := bivariateLocationMeasure f θ) hsub (measure_ne_top _ _),
    hp θ hθ]

private def LocBranch (f : ℝ × ℝ → ℝ) (W : ℝ → ℝ) (cθ : ℝ × ℝ → ℝ)
    (condM : ℝ → ℝ → Measure ℝ) (med : ℝ → ℝ → ℝ) : Prop :=
  (∀ lam t, 0 < locDiffPDF f lam t → IsProbabilityMeasure (condM lam t)) ∧
  (∀ lam t, NullSingletonClass (condM lam t)) ∧
  (∀ lam t, med lam t = (condM lam t).quantile (1 / 2)) ∧
  (∀ {ξ ψ : ℝ → ℝ}, Measurable ξ → Measurable ψ → ∀ θ,
    genPitmanNearness (bivariateLocationMeasure f) (fun θ a ↦ W (a - cθ θ))
      (fun p ↦ cθ p - ξ (p.2 - p.1)) (fun p ↦ cθ p - ψ (p.2 - p.1)) θ =
    ∫ t, locCondGPN (condM (θ.2 - θ.1) t) W (ξ t) (ψ t) * locDiffPDF f (θ.2 - θ.1) t) ∧
  (∀ {ξ ψ : ℝ → ℝ}, Measurable ξ → Measurable ψ → ∀ lam,
    Integrable (fun t ↦ locCondGPN (condM lam t) W (ξ t) (ψ t) * locDiffPDF f lam t) volume)
private lemma locBranch1 {f : ℝ × ℝ → ℝ} {W : ℝ → ℝ} (hf : IsBivariateDensity f)
    (hWm : Measurable W) : LocBranch f W Prod.fst (locCondMeasure1 f) (locCondMedian1 f) :=
  ⟨fun _ _ h ↦ isProbabilityMeasure_locCondMeasure1 hf h, fun _ _ ↦ inferInstance,
    locCondMedian1_def f, fun hξ hψ ↦ genPitmanNearness_location_first_eq_integral hf hWm hξ hψ,
    fun hξ hψ ↦ integrable_locCondGPN_mul_locDiffPDF1 hf hWm hξ hψ⟩
private lemma locBranch2 {f : ℝ × ℝ → ℝ} {W : ℝ → ℝ} (hf : IsBivariateDensity f)
    (hWm : Measurable W) : LocBranch f W Prod.snd (locCondMeasure2 f) (locCondMedian2 f) :=
  ⟨fun _ _ h ↦ isProbabilityMeasure_locCondMeasure2 hf h, fun _ _ ↦ inferInstance,
    locCondMedian2_def f, fun hξ hψ ↦ genPitmanNearness_location_second_eq_integral hf hWm hξ hψ,
    fun hξ hψ ↦ integrable_locCondGPN_mul_locDiffPDF2 hf hWm hξ hψ⟩

private lemma coe_hm_finite {f : ℝ × ℝ → ℝ} {m : ℝ → ℝ → ℝ} {l u : ℝ → ℝ}
    (hm : ∀ lam ≥ 0, ∀ t, 0 < locDiffPDF f lam t → l t ≤ m lam t ∧ m lam t ≤ u t) :
    ∀ lam ≥ 0, ∀ t, 0 < locDiffPDF f lam t → (l t : EReal) ≤ (m lam t : EReal) ∧
      (m lam t : EReal) ≤ (u t : EReal) := fun _ h _ ht ↦
  ⟨EReal.coe_le_coe_iff.2 (hm _ h _ ht).1, EReal.coe_le_coe_iff.2 (hm _ h _ ht).2⟩
private lemma ereal_lt_step {ψ ψ₀ l : ℝ → ℝ} (h : ∀ t, ψ t < l t → ψ t < ψ₀ t ∧ ψ₀ t ≤ l t)
    (t : ℝ) (hl : (ψ t : EReal) < (l t : EReal)) :
    ψ t < ψ₀ t ∧ (ψ₀ t : EReal) ≤ (l t : EReal) :=
  let ⟨a, b⟩ := h t (EReal.coe_lt_coe_iff.1 hl); ⟨a, EReal.coe_le_coe_iff.2 b⟩
private lemma ereal_gt_step {ψ ψ₀ u : ℝ → ℝ} (h : ∀ t, u t < ψ t → u t ≤ ψ₀ t ∧ ψ₀ t < ψ t)
    (t : ℝ) (hu : (u t : EReal) < (ψ t : EReal)) :
    (u t : EReal) ≤ (ψ₀ t : EReal) ∧ ψ₀ t < ψ t :=
  let ⟨a, b⟩ := h t (EReal.coe_lt_coe_iff.1 hu); ⟨EReal.coe_le_coe_iff.2 a, b⟩

section
variable {f : ℝ × ℝ → ℝ} (hf : IsBivariateDensity f) {W : ℝ → ℝ} (hW : IsGeneralLocationLoss W)
  {cθ : ℝ × ℝ → ℝ} {condM : ℝ → ℝ → Measure ℝ} {med : ℝ → ℝ → ℝ}
include hf hW
private lemma loc_ge_half_gen (hb : LocBranch f W cθ condM med) {ψ : ℝ → ℝ} {l u : ℝ → EReal}
    (hψ : Measurable ψ) (hl : Measurable l) (hu : Measurable u)
    (hm : ∀ lam ≥ 0, ∀ t, 0 < locDiffPDF f lam t →
      l t ≤ (med lam t : EReal) ∧ (med lam t : EReal) ≤ u t)
    {θ : ℝ × ℝ} (hθ : θ ∈ orderedLocationSet) :
    (1 / 2 : ℝ) ≤ genPitmanNearness (bivariateLocationMeasure f) (fun θ a ↦ W (a - cθ θ))
      (fun p ↦ cθ p - locClampEReal l u ψ (p.2 - p.1)) (fun p ↦ cθ p - ψ (p.2 - p.1)) θ := by
  have hlam : 0 ≤ θ.2 - θ.1 := sub_nonneg.2 (mem_orderedLocationSet_iff.1 hθ)
  rw [hb.2.2.2.1 (measurable_locClampEReal hl hu hψ) hψ θ]
  refine half_le_integral_mul_locDiffPDF hf _
    (hb.2.2.2.2 (measurable_locClampEReal hl hu hψ) hψ _) fun t ht ↦ ?_
  have := hb.1 (θ.2 - θ.1) t ht; have := hb.2.1 (θ.2 - θ.1) t
  obtain ⟨hlm, hmu⟩ := hm (θ.2 - θ.1) hlam t ht
  exact (locCondGPN_between hW (by simpa [hb.2.2.1] using hlm)
    (by simpa [hb.2.2.1] using hmu) (locClampEReal_between hlm hmu).1).1

section
variable (hWc : ContinuousAt W 0) (hmed : ∀ lam ≥ 0, ∀ t, 0 < locDiffPDF f lam t →
  HasStrictMedianNeighborhood (condM lam t) (med lam t))
include hWc hmed
private lemma loc_cor_of_between_gen (hb : LocBranch f W cθ condM med) {ξ ψ : ℝ → ℝ}
    {l u : ℝ → EReal} (hξ : Measurable ξ) (hψ : Measurable ψ)
    (hm : ∀ lam ≥ 0, ∀ t, 0 < locDiffPDF f lam t →
      l t ≤ (med lam t : EReal) ∧ (med lam t : EReal) ≤ u t)
    (hbet : ∀ lam ≥ 0, ∀ t, 0 < locDiffPDF f lam t →
      ξ t = ψ t ∨ ((ψ t : EReal) < l t ∧ ψ t < ξ t ∧ (ξ t : EReal) ≤ l t) ∨
        (u t < (ψ t : EReal) ∧ u t ≤ (ξ t : EReal) ∧ ξ t < ψ t))
    {S : Set ℝ} (hS : MeasurableSet S)
    (hp : ∀ θ ∈ orderedLocationSet,
      0 < (bivariateLocationMeasure f θ).real {p | p.2 - p.1 ∈ S})
    (hSne : ∀ lam ≥ 0, ∀ t ∈ S, 0 < locDiffPDF f lam t → ξ t ≠ ψ t) :
    IsGenPitmanNearerEverywhere (bivariateLocationMeasure f) (fun θ a ↦ W (a - cθ θ))
      orderedLocationSet (fun p ↦ cθ p - ξ (p.2 - p.1)) (fun p ↦ cθ p - ψ (p.2 - p.1)) := by
  rw [isGenPitmanNearerEverywhere_iff]; intro θ hθ
  have hlam : 0 ≤ θ.2 - θ.1 := sub_nonneg.2 (mem_orderedLocationSet_iff.1 hθ)
  rw [hb.2.2.2.1 hξ hψ θ]
  refine half_lt_integral_mul_locDiffPDF hf _ (hb.2.2.2.2 hξ hψ _) (fun t ht ↦ ?_) hS
    (by rw [← bivariateLocation_diff_measureReal_eq hf θ hS]; exact hp θ hθ)
    (fun t htS ht ↦ ?_) <;>
    (have := hb.1 (θ.2 - θ.1) t ht; have := hb.2.1 (θ.2 - θ.1) t
     obtain ⟨hlm, hmu⟩ := hm (θ.2 - θ.1) hlam t ht
     have hq := locCondGPN_between hW (by simpa [hb.2.2.1] using hlm)
       (by simpa [hb.2.2.1] using hmu) (hbet (θ.2 - θ.1) hlam t ht))
  · exact hq.1
  · exact hq.2 hWc (by simpa [hb.2.2.1] using hmed _ hlam t ht) (hSne _ hlam t htS ht)

private lemma loc_cor_ereal_bounds_gen (hb : LocBranch f W cθ condM med) {ψ ψ₀ : ℝ → ℝ}
    (l u : ℝ → EReal) (hψ : Measurable ψ) (hψ₀ : Measurable ψ₀)
    (hm : ∀ lam ≥ 0, ∀ t, 0 < locDiffPDF f lam t →
      l t ≤ (med lam t : EReal) ∧ (med lam t : EReal) ≤ u t)
    (h1 : ∀ t, (ψ t : EReal) < l t → ψ t < ψ₀ t ∧ (ψ₀ t : EReal) ≤ l t)
    (h2 : ∀ t, u t < (ψ t : EReal) → u t ≤ (ψ₀ t : EReal) ∧ ψ₀ t < ψ t)
    (h3 : ∀ t, l t ≤ (ψ t : EReal) → (ψ t : EReal) ≤ u t → ψ₀ t = ψ t)
    {S : Set (ℝ × ℝ)}
    (hp : ∀ θ ∈ orderedLocationSet, (bivariateLocationMeasure f θ).real S < 1)
    (hS : ∀ p, (l (p.2 - p.1) ≤ (ψ (p.2 - p.1) : EReal) ∧
      (ψ (p.2 - p.1) : EReal) ≤ u (p.2 - p.1)) → p ∈ S) :
    IsGenPitmanNearerEverywhere (bivariateLocationMeasure f) (fun θ a ↦ W (a - cθ θ))
      orderedLocationSet (fun p ↦ cθ p - ψ₀ (p.2 - p.1)) (fun p ↦ cθ p - ψ (p.2 - p.1)) := by
  refine loc_cor_of_between_gen hf hW hWc hmed hb hψ₀ hψ hm (fun _ _ t _ ↦ ?_)
    (measurableSet_eq_fun hψ₀ hψ).compl (diff_pos_of_lt_one hf hp fun _ hpS ↦ ?_)
    fun _ _ _ ht _ ↦ ht
  · rcases lt_or_ge (ψ t : EReal) (l t) with hlt | hle
    · exact Or.inr (Or.inl ⟨hlt, h1 t hlt⟩)
    · rcases lt_or_ge (u t) (ψ t : EReal) with hult | hule
      · exact Or.inr (Or.inr ⟨hult, h2 t hult⟩)
      · exact Or.inl (h3 t hle hule)
  · rcases lt_or_ge (ψ _ : EReal) (l _) with hl | hl
    · exact (h1 _ hl).1.ne'
    · rcases lt_or_ge (u _) (ψ _ : EReal) with hu | hu
      · exact (h2 _ hu).2.ne
      · exact absurd (hS _ ⟨hl, hu⟩) hpS
end
end

private lemma shift_ratio_mono_crossMul {g : ℝ → ℝ → ℝ} (hg : ∀ x u, 0 ≤ g x u)
    (hr : ∀ lam ≥ 0, ∀ t ⦃x y : ℝ⦄, x ≤ y → (g x (t - lam) ≠ 0 ∨ g x t ≠ 0) →
      (g y (t - lam) ≠ 0 ∨ g y t ≠ 0) →
      ENNReal.ofReal (g x (t - lam)) / ENNReal.ofReal (g x t) ≤
        ENNReal.ofReal (g y (t - lam)) / ENNReal.ofReal (g y t))
    {lam₁ lam₂ t : ℝ} (hlam : lam₁ ≤ lam₂) ⦃x y : ℝ⦄ (hxy : x ≤ y) :
    g x (t - lam₂) * g y (t - lam₁) ≤ g y (t - lam₂) * g x (t - lam₁) := by
  have hc := (extendedRatioMono_iff_crossMul
    (fun s ↦ hg s ((t - lam₁) - (lam₂ - lam₁))) (fun s ↦ hg s (t - lam₁))).1
    (hr (lam₂ - lam₁) (sub_nonneg.2 hlam) (t - lam₁)) hxy
  simpa only [show (t - lam₁) - (lam₂ - lam₁) = t - lam₂ by ring] using hc

private lemma withDensity_div_quantile_le_of_crossMul {g₁ g₂ : ℝ → ℝ} {d₁ d₂ : ℝ}
    (hg₁_nn : ∀ s, 0 ≤ g₁ s) (hg₂_nn : ∀ s, 0 ≤ g₂ s) (hg₁_int : Integrable g₁ volume)
    (hg₂_int : Integrable g₂ volume) (hd₁_eq : ∫ s, g₁ s = d₁) (hd₂_eq : ∫ s, g₂ s = d₂)
    (hd₁_pos : 0 < d₁) (hd₂_pos : 0 < d₂)
    (hratio : ∀ ⦃x y : ℝ⦄, x ≤ y → g₂ x * g₁ y ≤ g₂ y * g₁ x) :
    (volume.withDensity fun s ↦ ENNReal.ofReal (g₁ s / d₁)).quantile (1 / 2) ≤
      (volume.withDensity fun s ↦ ENNReal.ofReal (g₂ s / d₂)).quantile (1 / 2) := by
  refine quantile_le_quantile_of_crossMul (fun s ↦ div_nonneg (hg₁_nn s) hd₁_pos.le)
    (fun s ↦ div_nonneg (hg₂_nn s) hd₂_pos.le) (hg₁_int.div_const d₁) (hg₂_int.div_const d₂)
    (by rw [integral_div, hd₁_eq, div_self hd₁_pos.ne'])
    (by rw [integral_div, hd₂_eq, div_self hd₂_pos.ne']) fun x y hxy ↦ ?_
  rw [div_mul_div_comm, div_mul_div_comm]
  exact div_le_div_of_nonneg_right (hratio hxy) (mul_pos hd₂_pos hd₁_pos).le

end PrivateBridges

section SmallerLocationParameter

section
variable {f : ℝ × ℝ → ℝ} (hf : IsBivariateDensity f)
include hf
section
variable {W : ℝ → ℝ} (hW : IsGeneralLocationLoss W)
include hW

/-- Non-strict GPN lower bound for `locClampEReal`-shrunk estimators of `θ₁`. -/
theorem location_first_shrinkage_ereal_gpn_ge_half {ψ : ℝ → ℝ} {l u : ℝ → EReal}
    (hψ : Measurable ψ) (hl : Measurable l) (hu : Measurable u)
    (hm : ∀ lam ≥ 0, ∀ t, 0 < locDiffPDF f lam t →
      l t ≤ (locCondMedian1 f lam t : EReal) ∧ (locCondMedian1 f lam t : EReal) ≤ u t)
    {θ : ℝ × ℝ} (hθ : θ ∈ orderedLocationSet) :
    (1 / 2 : ℝ) ≤ genPitmanNearness (bivariateLocationMeasure f) (fun θ a ↦ W (a - θ.1))
      (fun p ↦ p.1 - locClampEReal l u ψ (p.2 - p.1)) (fun p ↦ p.1 - ψ (p.2 - p.1)) θ :=
  loc_ge_half_gen hf hW (locBranch1 hf hW.measurable) hψ hl hu hm hθ

/-- Non-strict GPN lower bound for finite-clamped estimators of `θ₁`. -/
theorem location_first_shrinkage_gpn_ge_half {ψ l u : ℝ → ℝ} (hψ : Measurable ψ)
    (hl : Measurable l) (hu : Measurable u) (hm : ∀ lam ≥ 0, ∀ t, 0 < locDiffPDF f lam t →
      l t ≤ locCondMedian1 f lam t ∧ locCondMedian1 f lam t ≤ u t)
    {θ : ℝ × ℝ} (hθ : θ ∈ orderedLocationSet) :
    (1 / 2 : ℝ) ≤ genPitmanNearness (bivariateLocationMeasure f) (fun θ a ↦ W (a - θ.1))
      (fun p ↦ p.1 - max (l (p.2 - p.1)) (min (ψ (p.2 - p.1)) (u (p.2 - p.1))))
      (fun p ↦ p.1 - ψ (p.2 - p.1)) θ := by
  simpa only [locClampEReal_coe_coe] using location_first_shrinkage_ereal_gpn_ge_half hf hW
    hψ hl.coe_real_ereal hu.coe_real_ereal (coe_hm_finite hm) hθ

section
variable (hWc : ContinuousAt W 0) (hmed : ∀ lam ≥ 0, ∀ t, 0 < locDiffPDF f lam t →
  HasStrictMedianNeighborhood (locCondMeasure1 f lam t) (locCondMedian1 f lam t))
include hWc hmed

/-- General intermediate-estimator improvement theorem for `θ₁` with extended-real bounds. -/
theorem location_first_cor_of_between {ψ ψ₁₀ : ℝ → ℝ} {l u : ℝ → EReal} (hψ : Measurable ψ)
    (hψ₁₀ : Measurable ψ₁₀) (hm : ∀ lam ≥ 0, ∀ t, 0 < locDiffPDF f lam t →
      l t ≤ (locCondMedian1 f lam t : EReal) ∧ (locCondMedian1 f lam t : EReal) ≤ u t)
    (hbet : ∀ t, ψ₁₀ t = ψ t ∨ ((ψ t : EReal) < l t ∧ ψ t < ψ₁₀ t ∧ (ψ₁₀ t : EReal) ≤ l t)
      ∨ (u t < (ψ t : EReal) ∧ u t ≤ (ψ₁₀ t : EReal) ∧ ψ₁₀ t < ψ t))
    (hp : ∀ θ ∈ orderedLocationSet,
      0 < (bivariateLocationMeasure f θ).real {p | ψ₁₀ (p.2 - p.1) ≠ ψ (p.2 - p.1)}) :
    IsGenPitmanNearerEverywhere (bivariateLocationMeasure f) (fun θ a ↦ W (a - θ.1))
      orderedLocationSet (fun p ↦ p.1 - ψ₁₀ (p.2 - p.1)) (fun p ↦ p.1 - ψ (p.2 - p.1)) :=
  loc_cor_of_between_gen hf hW hWc hmed (locBranch1 hf hW.measurable) hψ₁₀ hψ hm
    (fun _ _ t _ ↦ hbet t) (measurableSet_eq_fun hψ₁₀ hψ).compl hp fun _ _ _ ht _ ↦ ht

/-- Strict GPN shrinkage domination for `θ₁` with extended-real bounds `l, u : ℝ → EReal`. -/
theorem location_first_shrinkage_ereal {ψ : ℝ → ℝ} {l u : ℝ → EReal} (hψ : Measurable ψ)
    (hl : Measurable l) (hu : Measurable u) (hm : ∀ lam ≥ 0, ∀ t, 0 < locDiffPDF f lam t →
      l t ≤ (locCondMedian1 f lam t : EReal) ∧ (locCondMedian1 f lam t : EReal) ≤ u t)
    (hp : ∀ θ ∈ orderedLocationSet, 0 < (bivariateLocationMeasure f θ).real
      {p | ¬ (l (p.2 - p.1) ≤ (ψ (p.2 - p.1) : EReal) ∧
        (ψ (p.2 - p.1) : EReal) ≤ u (p.2 - p.1))}) :
    IsGenPitmanNearerEverywhere (bivariateLocationMeasure f) (fun θ a ↦ W (a - θ.1))
      orderedLocationSet (fun p ↦ p.1 - locClampEReal l u ψ (p.2 - p.1))
      (fun p ↦ p.1 - ψ (p.2 - p.1)) :=
  loc_cor_of_between_gen hf hW hWc hmed (locBranch1 hf hW.measurable)
    (measurable_locClampEReal hl hu hψ) hψ hm (fun lam hlam t ht ↦
      (locClampEReal_between (hm lam hlam t ht).1 (hm lam hlam t ht).2).1)
    ((measurableSet_le hl hψ.coe_real_ereal).inter
      (measurableSet_le hψ.coe_real_ereal hu)).compl
    hp fun lam hlam t htS ht ↦
      (locClampEReal_between (hm lam hlam t ht).1 (hm lam hlam t ht).2).2 htS

/-- Strict GPN shrinkage domination for `θ₁` with finite real bounds `l, u : ℝ → ℝ`. -/
theorem location_first_shrinkage {ψ l u : ℝ → ℝ} (hψ : Measurable ψ) (hl : Measurable l)
    (hu : Measurable u) (hm : ∀ lam ≥ 0, ∀ t, 0 < locDiffPDF f lam t →
      l t ≤ locCondMedian1 f lam t ∧ locCondMedian1 f lam t ≤ u t)
    (hp : ∀ θ ∈ orderedLocationSet, (bivariateLocationMeasure f θ).real
      {p | l (p.2 - p.1) ≤ ψ (p.2 - p.1) ∧ ψ (p.2 - p.1) ≤ u (p.2 - p.1)} < 1) :
    IsGenPitmanNearerEverywhere (bivariateLocationMeasure f) (fun θ a ↦ W (a - θ.1))
      orderedLocationSet (fun p ↦ p.1 - max (l (p.2 - p.1)) (min (ψ (p.2 - p.1)) (u (p.2 - p.1))))
      (fun p ↦ p.1 - ψ (p.2 - p.1)) := by
  simpa only [locClampEReal_coe_coe] using location_first_shrinkage_ereal hf hW hWc hmed hψ
    hl.coe_real_ereal hu.coe_real_ereal (coe_hm_finite hm)
    (diff_pos_of_lt_one hf hp fun _ h ↦ by
      simpa only [mem_compl_iff, mem_ofPred_eq, EReal.coe_le_coe_iff] using h)

/-- Strict GPN shrinkage domination (`IsGenPitmanNearer`) for `θ₁` with finite real bounds. -/
theorem location_first_shrinkage_isGenPitmanNearer {ψ l u : ℝ → ℝ} (hψ : Measurable ψ)
    (hl : Measurable l) (hu : Measurable u) (hm : ∀ lam ≥ 0, ∀ t, 0 < locDiffPDF f lam t →
      l t ≤ locCondMedian1 f lam t ∧ locCondMedian1 f lam t ≤ u t)
    (hp : ∀ θ ∈ orderedLocationSet, (bivariateLocationMeasure f θ).real
      {p | l (p.2 - p.1) ≤ ψ (p.2 - p.1) ∧ ψ (p.2 - p.1) ≤ u (p.2 - p.1)} < 1) :
    IsGenPitmanNearer (bivariateLocationMeasure f) (fun θ a ↦ W (a - θ.1)) orderedLocationSet
      (fun p ↦ p.1 - max (l (p.2 - p.1)) (min (ψ (p.2 - p.1)) (u (p.2 - p.1))))
      (fun p ↦ p.1 - ψ (p.2 - p.1)) :=
  (location_first_shrinkage hf hW hWc hmed hψ hl hu hm hp).to_isGenPitmanNearer
    orderedLocationSet_nonempty

/-- Finite-bound intermediate-estimator domination corollary for `θ₁`. -/
theorem location_first_cor {ψ ψ₁₀ l u : ℝ → ℝ} (hψ : Measurable ψ) (hψ₁₀ : Measurable ψ₁₀)
    (hm : ∀ lam ≥ 0, ∀ t, 0 < locDiffPDF f lam t →
      l t ≤ locCondMedian1 f lam t ∧ locCondMedian1 f lam t ≤ u t)
    (h1 : ∀ t, ψ t < l t → ψ t < ψ₁₀ t ∧ ψ₁₀ t ≤ l t)
    (h2 : ∀ t, u t < ψ t → u t ≤ ψ₁₀ t ∧ ψ₁₀ t < ψ t)
    (h3 : ∀ t, l t ≤ ψ t → ψ t ≤ u t → ψ₁₀ t = ψ t)
    (hp : ∀ θ ∈ orderedLocationSet, (bivariateLocationMeasure f θ).real
      {p | l (p.2 - p.1) ≤ ψ (p.2 - p.1) ∧ ψ (p.2 - p.1) ≤ u (p.2 - p.1)} < 1) :
    IsGenPitmanNearerEverywhere (bivariateLocationMeasure f) (fun θ a ↦ W (a - θ.1))
      orderedLocationSet (fun p ↦ p.1 - ψ₁₀ (p.2 - p.1)) (fun p ↦ p.1 - ψ (p.2 - p.1)) :=
  loc_cor_ereal_bounds_gen hf hW hWc hmed (locBranch1 hf hW.measurable) (fun t ↦ (l t : EReal))
    (fun t ↦ (u t : EReal)) hψ hψ₁₀ (coe_hm_finite hm) (ereal_lt_step h1) (ereal_gt_step h2)
    (fun t hl hu ↦ h3 t (EReal.coe_le_coe_iff.1 hl) (EReal.coe_le_coe_iff.1 hu)) hp
    fun _ h ↦ ⟨EReal.coe_le_coe_iff.1 h.1, EReal.coe_le_coe_iff.1 h.2⟩

/-- One-sided lower-bound intermediate-estimator domination corollary for `θ₁`. -/
theorem location_first_cor_lower {ψ ψ₁₀ l : ℝ → ℝ} (hψ : Measurable ψ) (hψ₁₀ : Measurable ψ₁₀)
    (hm : ∀ lam ≥ 0, ∀ t, 0 < locDiffPDF f lam t → l t ≤ locCondMedian1 f lam t)
    (h1 : ∀ t, ψ t < l t → ψ t < ψ₁₀ t ∧ ψ₁₀ t ≤ l t) (h2 : ∀ t, l t ≤ ψ t → ψ₁₀ t = ψ t)
    (hp : ∀ θ ∈ orderedLocationSet,
      (bivariateLocationMeasure f θ).real {p | l (p.2 - p.1) ≤ ψ (p.2 - p.1)} < 1) :
    IsGenPitmanNearerEverywhere (bivariateLocationMeasure f) (fun θ a ↦ W (a - θ.1))
      orderedLocationSet (fun p ↦ p.1 - ψ₁₀ (p.2 - p.1)) (fun p ↦ p.1 - ψ (p.2 - p.1)) :=
  loc_cor_ereal_bounds_gen hf hW hWc hmed (locBranch1 hf hW.measurable) (fun t ↦ (l t : EReal))
    (fun _ ↦ ⊤) hψ hψ₁₀
    (fun lam hlam t ht ↦ ⟨EReal.coe_le_coe_iff.2 (hm lam hlam t ht), le_top⟩)
    (ereal_lt_step h1) (fun _ h ↦ absurd h not_top_lt)
    (fun t hl _ ↦ h2 t (EReal.coe_le_coe_iff.1 hl)) hp fun _ h ↦ EReal.coe_le_coe_iff.1 h.1

/-- One-sided upper-bound intermediate-estimator domination corollary for `θ₁`. -/
theorem location_first_cor_upper {ψ ψ₁₀ u : ℝ → ℝ} (hψ : Measurable ψ) (hψ₁₀ : Measurable ψ₁₀)
    (hm : ∀ lam ≥ 0, ∀ t, 0 < locDiffPDF f lam t → locCondMedian1 f lam t ≤ u t)
    (h1 : ∀ t, u t < ψ t → u t ≤ ψ₁₀ t ∧ ψ₁₀ t < ψ t) (h2 : ∀ t, ψ t ≤ u t → ψ₁₀ t = ψ t)
    (hp : ∀ θ ∈ orderedLocationSet,
      (bivariateLocationMeasure f θ).real {p | ψ (p.2 - p.1) ≤ u (p.2 - p.1)} < 1) :
    IsGenPitmanNearerEverywhere (bivariateLocationMeasure f) (fun θ a ↦ W (a - θ.1))
      orderedLocationSet (fun p ↦ p.1 - ψ₁₀ (p.2 - p.1)) (fun p ↦ p.1 - ψ (p.2 - p.1)) :=
  loc_cor_ereal_bounds_gen hf hW hWc hmed (locBranch1 hf hW.measurable) (fun _ ↦ ⊥)
    (fun t ↦ (u t : EReal)) hψ hψ₁₀
    (fun lam hlam t ht ↦ ⟨bot_le, EReal.coe_le_coe_iff.2 (hm lam hlam t ht)⟩)
    (fun _ h ↦ absurd h not_lt_bot) (ereal_gt_step h1)
    (fun t _ hu ↦ h2 t (EReal.coe_le_coe_iff.1 hu)) hp fun _ h ↦ EReal.coe_le_coe_iff.1 h.2

/-- One-sided lower-bound specialization (`u = ⊤`) of shrinkage domination for `θ₁`. -/
theorem location_first_shrinkage_lower {ψ l : ℝ → ℝ} (hψ : Measurable ψ) (hl : Measurable l)
    (hm : ∀ lam ≥ 0, ∀ t, 0 < locDiffPDF f lam t → l t ≤ locCondMedian1 f lam t)
    (hp : ∀ θ ∈ orderedLocationSet,
      (bivariateLocationMeasure f θ).real {p | l (p.2 - p.1) ≤ ψ (p.2 - p.1)} < 1) :
    IsGenPitmanNearerEverywhere (bivariateLocationMeasure f) (fun θ a ↦ W (a - θ.1))
      orderedLocationSet (fun p ↦ p.1 - max (l (p.2 - p.1)) (ψ (p.2 - p.1)))
      (fun p ↦ p.1 - ψ (p.2 - p.1)) :=
  location_first_cor_lower hf hW hWc hmed hψ (hl.max hψ) hm
    (fun _ h ↦ ⟨lt_max_of_lt_left h, max_le le_rfl h.le⟩) (fun _ h ↦ max_eq_right h) hp

/-- One-sided upper-bound specialization (`l = ⊥`) of shrinkage domination for `θ₁`. -/
theorem location_first_shrinkage_upper {ψ u : ℝ → ℝ} (hψ : Measurable ψ) (hu : Measurable u)
    (hm : ∀ lam ≥ 0, ∀ t, 0 < locDiffPDF f lam t → locCondMedian1 f lam t ≤ u t)
    (hp : ∀ θ ∈ orderedLocationSet,
      (bivariateLocationMeasure f θ).real {p | ψ (p.2 - p.1) ≤ u (p.2 - p.1)} < 1) :
    IsGenPitmanNearerEverywhere (bivariateLocationMeasure f) (fun θ a ↦ W (a - θ.1))
      orderedLocationSet (fun p ↦ p.1 - min (ψ (p.2 - p.1)) (u (p.2 - p.1)))
      (fun p ↦ p.1 - ψ (p.2 - p.1)) :=
  location_first_cor_upper hf hW hWc hmed hψ (hψ.min hu) hm
    (fun _ h ↦ ⟨le_min h.le le_rfl, min_lt_of_right_lt h⟩) (fun _ h ↦ min_eq_left h) hp

/-- Shrinkage improvement over `X₁ - m₀₁` (in particular, `PNLEE`) under finite bounds. -/
theorem location_first_pnlee_nearer (m₀₁ : ℝ) {l u : ℝ → ℝ} (hl : Measurable l)
    (hu : Measurable u) (hm : ∀ lam ≥ 0, ∀ t, 0 < locDiffPDF f lam t →
      l t ≤ locCondMedian1 f lam t ∧ locCondMedian1 f lam t ≤ u t)
    (hp : ∀ θ ∈ orderedLocationSet,
      (bivariateLocationMeasure f θ).real {p | l (p.2 - p.1) ≤ m₀₁ ∧ m₀₁ ≤ u (p.2 - p.1)} < 1) :
    IsGenPitmanNearerEverywhere (bivariateLocationMeasure f) (fun θ a ↦ W (a - θ.1))
      orderedLocationSet (fun p ↦ p.1 - max (l (p.2 - p.1)) (min m₀₁ (u (p.2 - p.1))))
      (fun p ↦ p.1 - m₀₁) :=
  location_first_shrinkage hf hW hWc hmed measurable_const hl hu hm hp

/-- One-sided lower-bound shrinkage improvement over `X₁ - m₀₁`. -/
theorem location_first_pnlee_nearer_lower (m₀₁ : ℝ) {l : ℝ → ℝ} (hl : Measurable l)
    (hm : ∀ lam ≥ 0, ∀ t, 0 < locDiffPDF f lam t → l t ≤ locCondMedian1 f lam t)
    (hp : ∀ θ ∈ orderedLocationSet,
      (bivariateLocationMeasure f θ).real {p | l (p.2 - p.1) ≤ m₀₁} < 1) :
    IsGenPitmanNearerEverywhere (bivariateLocationMeasure f) (fun θ a ↦ W (a - θ.1))
      orderedLocationSet (fun p ↦ p.1 - max (l (p.2 - p.1)) m₀₁) (fun p ↦ p.1 - m₀₁) :=
  location_first_shrinkage_lower hf hW hWc hmed measurable_const hl hm hp

/-- One-sided upper-bound shrinkage improvement over `X₁ - m₀₁`. -/
theorem location_first_pnlee_nearer_upper (m₀₁ : ℝ) {u : ℝ → ℝ} (hu : Measurable u)
    (hm : ∀ lam ≥ 0, ∀ t, 0 < locDiffPDF f lam t → locCondMedian1 f lam t ≤ u t)
    (hp : ∀ θ ∈ orderedLocationSet,
      (bivariateLocationMeasure f θ).real {p | m₀₁ ≤ u (p.2 - p.1)} < 1) :
    IsGenPitmanNearerEverywhere (bivariateLocationMeasure f) (fun θ a ↦ W (a - θ.1))
      orderedLocationSet (fun p ↦ p.1 - min m₀₁ (u (p.2 - p.1))) (fun p ↦ p.1 - m₀₁) :=
  location_first_shrinkage_upper hf hW hWc hmed measurable_const hu hm hp

end
end

/-- Cross-multiplied monotone likelihood-ratio comparison for `locCondMedian1`. -/
theorem locCondMedian1_monotone_of_crossMul {lam₁ lam₂ t : ℝ} (hpos₁ : 0 < locDiffPDF f lam₁ t)
    (hpos₂ : 0 < locDiffPDF f lam₂ t) (hratio : ∀ ⦃x y : ℝ⦄, x ≤ y →
      f (x, x + t - lam₂) * f (y, y + t - lam₁) ≤ f (y, y + t - lam₂) * f (x, x + t - lam₁)) :
    locCondMedian1 f lam₁ t ≤ locCondMedian1 f lam₂ t := by
  simp only [locCondMedian1_def, locCondMeasure1_def, locCondPDF1_def]
  exact withDensity_div_quantile_le_of_crossMul (fun _ ↦ hf.nonneg _) (fun _ ↦ hf.nonneg _)
    (integrable_locCond1_of_locDiffPDF_pos hpos₁) (integrable_locCond1_of_locDiffPDF_pos hpos₂)
    (locDiffPDF_def f lam₁ t).symm (locDiffPDF_def f lam₂ t).symm hpos₁ hpos₂ hratio

/-- Cross-multiplied antitone likelihood-ratio comparison for `locCondMedian1`. -/
theorem locCondMedian1_antitone_of_crossMul {lam₁ lam₂ t : ℝ} (hpos₁ : 0 < locDiffPDF f lam₁ t)
    (hpos₂ : 0 < locDiffPDF f lam₂ t) (hratio : ∀ ⦃x y : ℝ⦄, x ≤ y →
      f (y, y + t - lam₂) * f (x, x + t - lam₁) ≤ f (x, x + t - lam₂) * f (y, y + t - lam₁)) :
    locCondMedian1 f lam₂ t ≤ locCondMedian1 f lam₁ t :=
  locCondMedian1_monotone_of_crossMul hf hpos₂ hpos₁ fun _ _ hxy ↦ by
    simpa only [mul_comm] using hratio hxy

/-- Literal monotone likelihood-ratio comparison for `locCondMedian1` off `0/0` points. -/
theorem locCondMedian1_monotone_of_ratio
    (hratio : ∀ lam ≥ 0, ∀ t ⦃x y : ℝ⦄, x ≤ y → (f (x, x + t - lam) ≠ 0 ∨ f (x, x + t) ≠ 0) →
      (f (y, y + t - lam) ≠ 0 ∨ f (y, y + t) ≠ 0) →
      ENNReal.ofReal (f (x, x + t - lam)) / ENNReal.ofReal (f (x, x + t)) ≤
        ENNReal.ofReal (f (y, y + t - lam)) / ENNReal.ofReal (f (y, y + t)))
    {lam₁ lam₂ t : ℝ} (hlam : lam₁ ≤ lam₂) (hpos₁ : 0 < locDiffPDF f lam₁ t)
    (hpos₂ : 0 < locDiffPDF f lam₂ t) : locCondMedian1 f lam₁ t ≤ locCondMedian1 f lam₂ t :=
  locCondMedian1_monotone_of_crossMul hf hpos₁ hpos₂ fun _ _ hxy ↦ by
    simpa only [add_sub_assoc] using shift_ratio_mono_crossMul (g := fun s u ↦ f (s, s + u))
      (fun _ _ ↦ hf.nonneg _)
      (fun lam hlam' u x' y' hxy' ↦ by simpa only [add_sub_assoc] using hratio lam hlam' u hxy')
      (t := t) hlam hxy

/-- Literal antitone likelihood-ratio comparison for `locCondMedian1` off `0/0` points. -/
theorem locCondMedian1_antitone_of_ratio
    (hratio : ∀ lam ≥ 0, ∀ t ⦃x y : ℝ⦄, x ≤ y → (f (x, x + t - lam) ≠ 0 ∨ f (x, x + t) ≠ 0) →
      (f (y, y + t - lam) ≠ 0 ∨ f (y, y + t) ≠ 0) →
      ENNReal.ofReal (f (y, y + t - lam)) / ENNReal.ofReal (f (y, y + t)) ≤
        ENNReal.ofReal (f (x, x + t - lam)) / ENNReal.ofReal (f (x, x + t)))
    {lam₁ lam₂ t : ℝ} (hlam : lam₁ ≤ lam₂) (hpos₁ : 0 < locDiffPDF f lam₁ t)
    (hpos₂ : 0 < locDiffPDF f lam₂ t) : locCondMedian1 f lam₂ t ≤ locCondMedian1 f lam₁ t :=
  locCondMedian1_antitone_of_crossMul hf hpos₁ hpos₂ fun _ _ hxy ↦ by
    simpa only [neg_neg, add_sub_assoc] using shift_ratio_mono_crossMul
      (g := fun z u ↦ f (-z, -z + u)) (fun _ _ ↦ hf.nonneg _)
      (fun lam hlam' u _ _ hxy' hx hy ↦ by
        rw [← add_sub_assoc] at hx hy
        simpa only [add_sub_assoc] using hratio lam hlam' u (neg_le_neg hxy') hy hx)
      (t := t) hlam (neg_le_neg hxy)

end
end SmallerLocationParameter

section LargerLocationParameter
section
variable {f : ℝ × ℝ → ℝ} (hf : IsBivariateDensity f)
include hf
section
variable {W : ℝ → ℝ} (hW : IsGeneralLocationLoss W)
include hW

/-- Non-strict GPN lower bound for `locClampEReal`-shrunk estimators of `θ₂`. -/
theorem location_second_shrinkage_ereal_gpn_ge_half {ψ : ℝ → ℝ} {l u : ℝ → EReal}
    (hψ : Measurable ψ) (hl : Measurable l) (hu : Measurable u)
    (hm : ∀ lam ≥ 0, ∀ t, 0 < locDiffPDF f lam t →
      l t ≤ (locCondMedian2 f lam t : EReal) ∧ (locCondMedian2 f lam t : EReal) ≤ u t)
    {θ : ℝ × ℝ} (hθ : θ ∈ orderedLocationSet) :
    (1 / 2 : ℝ) ≤ genPitmanNearness (bivariateLocationMeasure f) (fun θ a ↦ W (a - θ.2))
      (fun p ↦ p.2 - locClampEReal l u ψ (p.2 - p.1)) (fun p ↦ p.2 - ψ (p.2 - p.1)) θ :=
  loc_ge_half_gen hf hW (locBranch2 hf hW.measurable) hψ hl hu hm hθ

/-- Non-strict GPN lower bound for finite-clamped estimators of `θ₂`. -/
theorem location_second_shrinkage_gpn_ge_half {ψ l u : ℝ → ℝ} (hψ : Measurable ψ)
    (hl : Measurable l) (hu : Measurable u) (hm : ∀ lam ≥ 0, ∀ t, 0 < locDiffPDF f lam t →
      l t ≤ locCondMedian2 f lam t ∧ locCondMedian2 f lam t ≤ u t)
    {θ : ℝ × ℝ} (hθ : θ ∈ orderedLocationSet) :
    (1 / 2 : ℝ) ≤ genPitmanNearness (bivariateLocationMeasure f) (fun θ a ↦ W (a - θ.2))
      (fun p ↦ p.2 - max (l (p.2 - p.1)) (min (ψ (p.2 - p.1)) (u (p.2 - p.1))))
      (fun p ↦ p.2 - ψ (p.2 - p.1)) θ := by
  simpa only [locClampEReal_coe_coe] using location_second_shrinkage_ereal_gpn_ge_half hf hW
    hψ hl.coe_real_ereal hu.coe_real_ereal (coe_hm_finite hm) hθ

section
variable (hWc : ContinuousAt W 0) (hmed : ∀ lam ≥ 0, ∀ t, 0 < locDiffPDF f lam t →
  HasStrictMedianNeighborhood (locCondMeasure2 f lam t) (locCondMedian2 f lam t))
include hWc hmed

/-- General intermediate-estimator improvement theorem for `θ₂` with extended-real bounds. -/
theorem location_second_cor_of_between {ψ ψ₂₀ : ℝ → ℝ} {l u : ℝ → EReal} (hψ : Measurable ψ)
    (hψ₂₀ : Measurable ψ₂₀) (hm : ∀ lam ≥ 0, ∀ t, 0 < locDiffPDF f lam t →
      l t ≤ (locCondMedian2 f lam t : EReal) ∧ (locCondMedian2 f lam t : EReal) ≤ u t)
    (hbet : ∀ t, ψ₂₀ t = ψ t ∨ ((ψ t : EReal) < l t ∧ ψ t < ψ₂₀ t ∧ (ψ₂₀ t : EReal) ≤ l t)
      ∨ (u t < (ψ t : EReal) ∧ u t ≤ (ψ₂₀ t : EReal) ∧ ψ₂₀ t < ψ t))
    (hp : ∀ θ ∈ orderedLocationSet,
      0 < (bivariateLocationMeasure f θ).real {p | ψ₂₀ (p.2 - p.1) ≠ ψ (p.2 - p.1)}) :
    IsGenPitmanNearerEverywhere (bivariateLocationMeasure f) (fun θ a ↦ W (a - θ.2))
      orderedLocationSet (fun p ↦ p.2 - ψ₂₀ (p.2 - p.1)) (fun p ↦ p.2 - ψ (p.2 - p.1)) :=
  loc_cor_of_between_gen hf hW hWc hmed (locBranch2 hf hW.measurable) hψ₂₀ hψ hm
    (fun _ _ t _ ↦ hbet t) (measurableSet_eq_fun hψ₂₀ hψ).compl hp fun _ _ _ ht _ ↦ ht

/-- Strict GPN shrinkage domination for `θ₂` with extended-real bounds `l, u : ℝ → EReal`. -/
theorem location_second_shrinkage_ereal {ψ : ℝ → ℝ} {l u : ℝ → EReal} (hψ : Measurable ψ)
    (hl : Measurable l) (hu : Measurable u) (hm : ∀ lam ≥ 0, ∀ t, 0 < locDiffPDF f lam t →
      l t ≤ (locCondMedian2 f lam t : EReal) ∧ (locCondMedian2 f lam t : EReal) ≤ u t)
    (hp : ∀ θ ∈ orderedLocationSet, 0 < (bivariateLocationMeasure f θ).real
      {p | ¬ (l (p.2 - p.1) ≤ (ψ (p.2 - p.1) : EReal) ∧
        (ψ (p.2 - p.1) : EReal) ≤ u (p.2 - p.1))}) :
    IsGenPitmanNearerEverywhere (bivariateLocationMeasure f) (fun θ a ↦ W (a - θ.2))
      orderedLocationSet (fun p ↦ p.2 - locClampEReal l u ψ (p.2 - p.1))
      (fun p ↦ p.2 - ψ (p.2 - p.1)) :=
  loc_cor_of_between_gen hf hW hWc hmed (locBranch2 hf hW.measurable)
    (measurable_locClampEReal hl hu hψ) hψ hm (fun lam hlam t ht ↦
      (locClampEReal_between (hm lam hlam t ht).1 (hm lam hlam t ht).2).1)
    ((measurableSet_le hl hψ.coe_real_ereal).inter
      (measurableSet_le hψ.coe_real_ereal hu)).compl
    hp fun lam hlam t htS ht ↦
      (locClampEReal_between (hm lam hlam t ht).1 (hm lam hlam t ht).2).2 htS

/-- Strict GPN shrinkage domination for `θ₂` with finite real bounds `l, u : ℝ → ℝ`. -/
theorem location_second_shrinkage {ψ l u : ℝ → ℝ} (hψ : Measurable ψ) (hl : Measurable l)
    (hu : Measurable u) (hm : ∀ lam ≥ 0, ∀ t, 0 < locDiffPDF f lam t →
      l t ≤ locCondMedian2 f lam t ∧ locCondMedian2 f lam t ≤ u t)
    (hp : ∀ θ ∈ orderedLocationSet, (bivariateLocationMeasure f θ).real
      {p | l (p.2 - p.1) ≤ ψ (p.2 - p.1) ∧ ψ (p.2 - p.1) ≤ u (p.2 - p.1)} < 1) :
    IsGenPitmanNearerEverywhere (bivariateLocationMeasure f) (fun θ a ↦ W (a - θ.2))
      orderedLocationSet (fun p ↦ p.2 - max (l (p.2 - p.1)) (min (ψ (p.2 - p.1)) (u (p.2 - p.1))))
      (fun p ↦ p.2 - ψ (p.2 - p.1)) := by
  simpa only [locClampEReal_coe_coe] using location_second_shrinkage_ereal hf hW hWc hmed hψ
    hl.coe_real_ereal hu.coe_real_ereal (coe_hm_finite hm)
    (diff_pos_of_lt_one hf hp fun _ h ↦ by
      simpa only [mem_compl_iff, mem_ofPred_eq, EReal.coe_le_coe_iff] using h)

/-- Strict GPN shrinkage domination (`IsGenPitmanNearer`) for `θ₂` with finite real bounds. -/
theorem location_second_shrinkage_isGenPitmanNearer {ψ l u : ℝ → ℝ} (hψ : Measurable ψ)
    (hl : Measurable l) (hu : Measurable u) (hm : ∀ lam ≥ 0, ∀ t, 0 < locDiffPDF f lam t →
      l t ≤ locCondMedian2 f lam t ∧ locCondMedian2 f lam t ≤ u t)
    (hp : ∀ θ ∈ orderedLocationSet, (bivariateLocationMeasure f θ).real
      {p | l (p.2 - p.1) ≤ ψ (p.2 - p.1) ∧ ψ (p.2 - p.1) ≤ u (p.2 - p.1)} < 1) :
    IsGenPitmanNearer (bivariateLocationMeasure f) (fun θ a ↦ W (a - θ.2)) orderedLocationSet
      (fun p ↦ p.2 - max (l (p.2 - p.1)) (min (ψ (p.2 - p.1)) (u (p.2 - p.1))))
      (fun p ↦ p.2 - ψ (p.2 - p.1)) :=
  (location_second_shrinkage hf hW hWc hmed hψ hl hu hm hp).to_isGenPitmanNearer
    orderedLocationSet_nonempty

/-- Finite-bound intermediate-estimator domination corollary for `θ₂`. -/
theorem location_second_cor {ψ ψ₂₀ l u : ℝ → ℝ} (hψ : Measurable ψ) (hψ₂₀ : Measurable ψ₂₀)
    (hm : ∀ lam ≥ 0, ∀ t, 0 < locDiffPDF f lam t →
      l t ≤ locCondMedian2 f lam t ∧ locCondMedian2 f lam t ≤ u t)
    (h1 : ∀ t, ψ t < l t → ψ t < ψ₂₀ t ∧ ψ₂₀ t ≤ l t)
    (h2 : ∀ t, u t < ψ t → u t ≤ ψ₂₀ t ∧ ψ₂₀ t < ψ t)
    (h3 : ∀ t, l t ≤ ψ t → ψ t ≤ u t → ψ₂₀ t = ψ t)
    (hp : ∀ θ ∈ orderedLocationSet, (bivariateLocationMeasure f θ).real
      {p | l (p.2 - p.1) ≤ ψ (p.2 - p.1) ∧ ψ (p.2 - p.1) ≤ u (p.2 - p.1)} < 1) :
    IsGenPitmanNearerEverywhere (bivariateLocationMeasure f) (fun θ a ↦ W (a - θ.2))
      orderedLocationSet (fun p ↦ p.2 - ψ₂₀ (p.2 - p.1)) (fun p ↦ p.2 - ψ (p.2 - p.1)) :=
  loc_cor_ereal_bounds_gen hf hW hWc hmed (locBranch2 hf hW.measurable) (fun t ↦ (l t : EReal))
    (fun t ↦ (u t : EReal)) hψ hψ₂₀ (coe_hm_finite hm) (ereal_lt_step h1) (ereal_gt_step h2)
    (fun t hl hu ↦ h3 t (EReal.coe_le_coe_iff.1 hl) (EReal.coe_le_coe_iff.1 hu)) hp
    fun _ h ↦ ⟨EReal.coe_le_coe_iff.1 h.1, EReal.coe_le_coe_iff.1 h.2⟩

/-- One-sided lower-bound intermediate-estimator domination corollary for `θ₂`. -/
theorem location_second_cor_lower {ψ ψ₂₀ l : ℝ → ℝ} (hψ : Measurable ψ) (hψ₂₀ : Measurable ψ₂₀)
    (hm : ∀ lam ≥ 0, ∀ t, 0 < locDiffPDF f lam t → l t ≤ locCondMedian2 f lam t)
    (h1 : ∀ t, ψ t < l t → ψ t < ψ₂₀ t ∧ ψ₂₀ t ≤ l t) (h2 : ∀ t, l t ≤ ψ t → ψ₂₀ t = ψ t)
    (hp : ∀ θ ∈ orderedLocationSet,
      (bivariateLocationMeasure f θ).real {p | l (p.2 - p.1) ≤ ψ (p.2 - p.1)} < 1) :
    IsGenPitmanNearerEverywhere (bivariateLocationMeasure f) (fun θ a ↦ W (a - θ.2))
      orderedLocationSet (fun p ↦ p.2 - ψ₂₀ (p.2 - p.1)) (fun p ↦ p.2 - ψ (p.2 - p.1)) :=
  loc_cor_ereal_bounds_gen hf hW hWc hmed (locBranch2 hf hW.measurable) (fun t ↦ (l t : EReal))
    (fun _ ↦ ⊤) hψ hψ₂₀
    (fun lam hlam t ht ↦ ⟨EReal.coe_le_coe_iff.2 (hm lam hlam t ht), le_top⟩)
    (ereal_lt_step h1) (fun _ h ↦ absurd h not_top_lt)
    (fun t hl _ ↦ h2 t (EReal.coe_le_coe_iff.1 hl)) hp fun _ h ↦ EReal.coe_le_coe_iff.1 h.1

/-- One-sided upper-bound intermediate-estimator domination corollary for `θ₂`. -/
theorem location_second_cor_upper {ψ ψ₂₀ u : ℝ → ℝ} (hψ : Measurable ψ) (hψ₂₀ : Measurable ψ₂₀)
    (hm : ∀ lam ≥ 0, ∀ t, 0 < locDiffPDF f lam t → locCondMedian2 f lam t ≤ u t)
    (h1 : ∀ t, u t < ψ t → u t ≤ ψ₂₀ t ∧ ψ₂₀ t < ψ t) (h2 : ∀ t, ψ t ≤ u t → ψ₂₀ t = ψ t)
    (hp : ∀ θ ∈ orderedLocationSet,
      (bivariateLocationMeasure f θ).real {p | ψ (p.2 - p.1) ≤ u (p.2 - p.1)} < 1) :
    IsGenPitmanNearerEverywhere (bivariateLocationMeasure f) (fun θ a ↦ W (a - θ.2))
      orderedLocationSet (fun p ↦ p.2 - ψ₂₀ (p.2 - p.1)) (fun p ↦ p.2 - ψ (p.2 - p.1)) :=
  loc_cor_ereal_bounds_gen hf hW hWc hmed (locBranch2 hf hW.measurable) (fun _ ↦ ⊥)
    (fun t ↦ (u t : EReal)) hψ hψ₂₀
    (fun lam hlam t ht ↦ ⟨bot_le, EReal.coe_le_coe_iff.2 (hm lam hlam t ht)⟩)
    (fun _ h ↦ absurd h not_lt_bot) (ereal_gt_step h1)
    (fun t _ hu ↦ h2 t (EReal.coe_le_coe_iff.1 hu)) hp fun _ h ↦ EReal.coe_le_coe_iff.1 h.2

/-- One-sided lower-bound specialization (`u = ⊤`) of shrinkage domination for `θ₂`. -/
theorem location_second_shrinkage_lower {ψ l : ℝ → ℝ} (hψ : Measurable ψ) (hl : Measurable l)
    (hm : ∀ lam ≥ 0, ∀ t, 0 < locDiffPDF f lam t → l t ≤ locCondMedian2 f lam t)
    (hp : ∀ θ ∈ orderedLocationSet,
      (bivariateLocationMeasure f θ).real {p | l (p.2 - p.1) ≤ ψ (p.2 - p.1)} < 1) :
    IsGenPitmanNearerEverywhere (bivariateLocationMeasure f) (fun θ a ↦ W (a - θ.2))
      orderedLocationSet (fun p ↦ p.2 - max (l (p.2 - p.1)) (ψ (p.2 - p.1)))
      (fun p ↦ p.2 - ψ (p.2 - p.1)) :=
  location_second_cor_lower hf hW hWc hmed hψ (hl.max hψ) hm
    (fun _ h ↦ ⟨lt_max_of_lt_left h, max_le le_rfl h.le⟩) (fun _ h ↦ max_eq_right h) hp

/-- One-sided upper-bound specialization (`l = ⊥`) of shrinkage domination for `θ₂`. -/
theorem location_second_shrinkage_upper {ψ u : ℝ → ℝ} (hψ : Measurable ψ) (hu : Measurable u)
    (hm : ∀ lam ≥ 0, ∀ t, 0 < locDiffPDF f lam t → locCondMedian2 f lam t ≤ u t)
    (hp : ∀ θ ∈ orderedLocationSet,
      (bivariateLocationMeasure f θ).real {p | ψ (p.2 - p.1) ≤ u (p.2 - p.1)} < 1) :
    IsGenPitmanNearerEverywhere (bivariateLocationMeasure f) (fun θ a ↦ W (a - θ.2))
      orderedLocationSet (fun p ↦ p.2 - min (ψ (p.2 - p.1)) (u (p.2 - p.1)))
      (fun p ↦ p.2 - ψ (p.2 - p.1)) :=
  location_second_cor_upper hf hW hWc hmed hψ (hψ.min hu) hm
    (fun _ h ↦ ⟨le_min h.le le_rfl, min_lt_of_right_lt h⟩) (fun _ h ↦ min_eq_left h) hp

/-- Shrinkage improvement over `X₂ - m₀₂` (in particular, `PNLEE`) under finite bounds. -/
theorem location_second_pnlee_nearer (m₀₂ : ℝ) {l u : ℝ → ℝ} (hl : Measurable l)
    (hu : Measurable u) (hm : ∀ lam ≥ 0, ∀ t, 0 < locDiffPDF f lam t →
      l t ≤ locCondMedian2 f lam t ∧ locCondMedian2 f lam t ≤ u t)
    (hp : ∀ θ ∈ orderedLocationSet,
      (bivariateLocationMeasure f θ).real {p | l (p.2 - p.1) ≤ m₀₂ ∧ m₀₂ ≤ u (p.2 - p.1)} < 1) :
    IsGenPitmanNearerEverywhere (bivariateLocationMeasure f) (fun θ a ↦ W (a - θ.2))
      orderedLocationSet (fun p ↦ p.2 - max (l (p.2 - p.1)) (min m₀₂ (u (p.2 - p.1))))
      (fun p ↦ p.2 - m₀₂) :=
  location_second_shrinkage hf hW hWc hmed measurable_const hl hu hm hp

/-- One-sided lower-bound shrinkage improvement over `X₂ - m₀₂`. -/
theorem location_second_pnlee_nearer_lower (m₀₂ : ℝ) {l : ℝ → ℝ} (hl : Measurable l)
    (hm : ∀ lam ≥ 0, ∀ t, 0 < locDiffPDF f lam t → l t ≤ locCondMedian2 f lam t)
    (hp : ∀ θ ∈ orderedLocationSet,
      (bivariateLocationMeasure f θ).real {p | l (p.2 - p.1) ≤ m₀₂} < 1) :
    IsGenPitmanNearerEverywhere (bivariateLocationMeasure f) (fun θ a ↦ W (a - θ.2))
      orderedLocationSet (fun p ↦ p.2 - max (l (p.2 - p.1)) m₀₂) (fun p ↦ p.2 - m₀₂) :=
  location_second_shrinkage_lower hf hW hWc hmed measurable_const hl hm hp

/-- One-sided upper-bound shrinkage improvement over `X₂ - m₀₂`. -/
theorem location_second_pnlee_nearer_upper (m₀₂ : ℝ) {u : ℝ → ℝ} (hu : Measurable u)
    (hm : ∀ lam ≥ 0, ∀ t, 0 < locDiffPDF f lam t → locCondMedian2 f lam t ≤ u t)
    (hp : ∀ θ ∈ orderedLocationSet,
      (bivariateLocationMeasure f θ).real {p | m₀₂ ≤ u (p.2 - p.1)} < 1) :
    IsGenPitmanNearerEverywhere (bivariateLocationMeasure f) (fun θ a ↦ W (a - θ.2))
      orderedLocationSet (fun p ↦ p.2 - min m₀₂ (u (p.2 - p.1))) (fun p ↦ p.2 - m₀₂) :=
  location_second_shrinkage_upper hf hW hWc hmed measurable_const hu hm hp

end
end

/-- Cross-multiplied monotone likelihood-ratio comparison for `locCondMedian2`. -/
theorem locCondMedian2_monotone_of_crossMul {lam₁ lam₂ t : ℝ} (hpos₁ : 0 < locDiffPDF f lam₁ t)
    (hpos₂ : 0 < locDiffPDF f lam₂ t) (hratio : ∀ ⦃x y : ℝ⦄, x ≤ y →
      f (x - t + lam₂, x) * f (y - t + lam₁, y) ≤ f (y - t + lam₂, y) * f (x - t + lam₁, x)) :
    locCondMedian2 f lam₁ t ≤ locCondMedian2 f lam₂ t := by
  simp only [locCondMedian2_def, locCondMeasure2_def, locCondPDF2_def]
  exact withDensity_div_quantile_le_of_crossMul (fun _ ↦ hf.nonneg _) (fun _ ↦ hf.nonneg _)
    (integrable_locCond2_of_locDiffPDF_pos hpos₁) (integrable_locCond2_of_locDiffPDF_pos hpos₂)
    (locDiffPDF_eq_integral_sub f lam₁ t).symm (locDiffPDF_eq_integral_sub f lam₂ t).symm
    hpos₁ hpos₂ hratio

/-- Cross-multiplied antitone likelihood-ratio comparison for `locCondMedian2`. -/
theorem locCondMedian2_antitone_of_crossMul {lam₁ lam₂ t : ℝ} (hpos₁ : 0 < locDiffPDF f lam₁ t)
    (hpos₂ : 0 < locDiffPDF f lam₂ t) (hratio : ∀ ⦃x y : ℝ⦄, x ≤ y →
      f (y - t + lam₂, y) * f (x - t + lam₁, x) ≤ f (x - t + lam₂, x) * f (y - t + lam₁, y)) :
    locCondMedian2 f lam₂ t ≤ locCondMedian2 f lam₁ t :=
  locCondMedian2_monotone_of_crossMul hf hpos₂ hpos₁ fun _ _ hxy ↦ by
    simpa only [mul_comm] using hratio hxy

/-- Literal monotone likelihood-ratio comparison for `locCondMedian2` off `0/0` points. -/
theorem locCondMedian2_monotone_of_ratio
    (hratio : ∀ lam ≥ 0, ∀ t ⦃x y : ℝ⦄, x ≤ y → (f (x - t + lam, x) ≠ 0 ∨ f (x - t, x) ≠ 0) →
      (f (y - t + lam, y) ≠ 0 ∨ f (y - t, y) ≠ 0) →
      ENNReal.ofReal (f (x - t + lam, x)) / ENNReal.ofReal (f (x - t, x)) ≤
        ENNReal.ofReal (f (y - t + lam, y)) / ENNReal.ofReal (f (y - t, y)))
    {lam₁ lam₂ t : ℝ} (hlam : lam₁ ≤ lam₂) (hpos₁ : 0 < locDiffPDF f lam₁ t)
    (hpos₂ : 0 < locDiffPDF f lam₂ t) : locCondMedian2 f lam₁ t ≤ locCondMedian2 f lam₂ t :=
  locCondMedian2_monotone_of_crossMul hf hpos₁ hpos₂ fun _ _ hxy ↦ by
    simpa only [← sub_add] using shift_ratio_mono_crossMul (g := fun s u ↦ f (s - u, s))
      (fun _ _ ↦ hf.nonneg _)
      (fun lam hlam' u x' y' hxy' ↦ by simpa only [← sub_add] using hratio lam hlam' u hxy')
      (t := t) hlam hxy

/-- Literal antitone likelihood-ratio comparison for `locCondMedian2` off `0/0` points. -/
theorem locCondMedian2_antitone_of_ratio
    (hratio : ∀ lam ≥ 0, ∀ t ⦃x y : ℝ⦄, x ≤ y → (f (x - t + lam, x) ≠ 0 ∨ f (x - t, x) ≠ 0) →
      (f (y - t + lam, y) ≠ 0 ∨ f (y - t, y) ≠ 0) →
      ENNReal.ofReal (f (y - t + lam, y)) / ENNReal.ofReal (f (y - t, y)) ≤
        ENNReal.ofReal (f (x - t + lam, x)) / ENNReal.ofReal (f (x - t, x)))
    {lam₁ lam₂ t : ℝ} (hlam : lam₁ ≤ lam₂) (hpos₁ : 0 < locDiffPDF f lam₁ t)
    (hpos₂ : 0 < locDiffPDF f lam₂ t) : locCondMedian2 f lam₂ t ≤ locCondMedian2 f lam₁ t :=
  locCondMedian2_antitone_of_crossMul hf hpos₁ hpos₂ fun _ _ hxy ↦ by
    simpa only [neg_neg, ← sub_add] using shift_ratio_mono_crossMul
      (g := fun z u ↦ f (-z - u, -z)) (fun _ _ ↦ hf.nonneg _)
      (fun lam hlam' u _ _ hxy' hx hy ↦ by
        rw [← sub_add] at hx hy
        simpa only [← sub_add] using hratio lam hlam' u (neg_le_neg hxy') hy hx)
      (t := t) hlam (neg_le_neg hxy)

end
end LargerLocationParameter
end Papers.arxiv_2209_10803
