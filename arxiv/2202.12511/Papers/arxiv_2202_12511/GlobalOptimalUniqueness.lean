module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harrison H. Li, Art B. Owen, "A general
   characterization of optimal tie-breaker designs", arXiv:2202.12511 (v1),
   https://arxiv.org/abs/2202.12511. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_12511.ShortTermGainAndInfo

/-!
# Extremal Unconstrained Design Forms and Uniqueness (Appendix B)

Complementary two-interval (`IsTwoRootComplForm`) and single-interval (`IsIntervalForm`) design
forms and the Appendix B `μ`-almost-everywhere uniqueness theorem (`\label{app:uniqueness}`) for
feasible designs in `allDesigns` sharing `(ez, exz)` with `ez ∈ (-1, 1)` under standard Lean
axioms.

## Source correspondence

From `rev2.tex`:

- `\label{eq:gen_p_max_min}` (`rev2.tex:1153-1166`): `IsTwoRootComplForm`,
  `isTwoRootComplForm_def`, `isTwoRootComplForm_iff`, `IsIntervalForm`, `isIntervalForm_def`,
  `isIntervalForm_iff`, `isIntervalForm_one_sub_iff`.
- Appendix B `\label{app:uniqueness}` (`rev2.tex:2269-2295`): `ae_eq_of_isIntervalForm`,
  `ae_eq_of_isTwoRootComplForm`.
-/

public section

namespace Papers.arxiv_2202_12511

open MeasureTheory ProbabilityTheory Set

section ExtremalFormsAndUniqueness

/-- Complementary two-interval form (`\label{eq:gen_p_max_min}` for `pMax`, `rev2.tex:1154-1158`):
`p x = 1` outside `[a₁, a₂]` and `p x = 0` on `(a₁, a₂)` `μ`-almost everywhere. -/
def IsTwoRootComplForm (μ : Measure ℝ) (p : ℝ → ℝ) : Prop :=
  ∃ a₁ a₂ : EReal, a₁ ≤ a₂ ∧
    ∀ᵐ x : ℝ ∂μ, (((x : EReal) < a₁ ∨ a₂ < (x : EReal)) → p x = 1) ∧
      ((a₁ < (x : EReal) ∧ (x : EReal) < a₂) → p x = 0)

theorem isTwoRootComplForm_def (μ : Measure ℝ) (p : ℝ → ℝ) :
    IsTwoRootComplForm μ p =
      (∃ a₁ a₂ : EReal, a₁ ≤ a₂ ∧
        ∀ᵐ x : ℝ ∂μ, (((x : EReal) < a₁ ∨ a₂ < (x : EReal)) → p x = 1) ∧
          ((a₁ < (x : EReal) ∧ (x : EReal) < a₂) → p x = 0)) := by rfl

@[simp, grind =]
theorem isTwoRootComplForm_iff {μ : Measure ℝ} {p : ℝ → ℝ} :
    IsTwoRootComplForm μ p ↔
      ∃ a₁ a₂ : EReal, a₁ ≤ a₂ ∧
        ∀ᵐ x : ℝ ∂μ, (((x : EReal) < a₁ ∨ a₂ < (x : EReal)) → p x = 1) ∧
          ((a₁ < (x : EReal) ∧ (x : EReal) < a₂) → p x = 0) := by rfl

/-- Single-interval form (`\label{eq:gen_p_max_min}` for `pMin`, `rev2.tex:1160-1164`):
`p x = 1` on `(b₁, b₂)` and `p x = 0` outside `[b₁, b₂]` `μ`-almost everywhere. -/
def IsIntervalForm (μ : Measure ℝ) (p : ℝ → ℝ) : Prop :=
  ∃ b₁ b₂ : EReal, b₁ ≤ b₂ ∧
    ∀ᵐ x : ℝ ∂μ, ((b₁ < (x : EReal) ∧ (x : EReal) < b₂) → p x = 1) ∧
      (((x : EReal) < b₁ ∨ b₂ < (x : EReal)) → p x = 0)

theorem isIntervalForm_def (μ : Measure ℝ) (p : ℝ → ℝ) :
    IsIntervalForm μ p =
      (∃ b₁ b₂ : EReal, b₁ ≤ b₂ ∧
        ∀ᵐ x : ℝ ∂μ, ((b₁ < (x : EReal) ∧ (x : EReal) < b₂) → p x = 1) ∧
          (((x : EReal) < b₁ ∨ b₂ < (x : EReal)) → p x = 0)) := by rfl

@[simp, grind =]
theorem isIntervalForm_iff {μ : Measure ℝ} {p : ℝ → ℝ} :
    IsIntervalForm μ p ↔
      ∃ b₁ b₂ : EReal, b₁ ≤ b₂ ∧
        ∀ᵐ x : ℝ ∂μ, ((b₁ < (x : EReal) ∧ (x : EReal) < b₂) → p x = 1) ∧
          (((x : EReal) < b₁ ∨ b₂ < (x : EReal)) → p x = 0) := by rfl

theorem isIntervalForm_one_sub_iff {μ : Measure ℝ} {p : ℝ → ℝ} :
    IsIntervalForm μ (fun x ↦ 1 - p x) ↔ IsTwoRootComplForm μ p := by
  rw [isIntervalForm_iff, isTwoRootComplForm_iff]
  constructor
  · rintro ⟨a₁, a₂, hle, hae⟩
    refine ⟨a₁, a₂, hle, ?_⟩
    filter_upwards [hae] with x ⟨h1, h0⟩
    exact ⟨fun hx ↦ by linarith [h0 hx], fun hx ↦ by linarith [h1 hx]⟩
  · rintro ⟨a₁, a₂, hle, hae⟩
    refine ⟨a₁, a₂, hle, ?_⟩
    filter_upwards [hae] with x ⟨h1, h0⟩
    exact ⟨fun hx ↦ by linarith [h0 hx], fun hx ↦ by linarith [h1 hx]⟩

theorem isTwoRootComplForm_ae_eq {μ : Measure ℝ} {p q : ℝ → ℝ} (h : p =ᵐ[μ] q) :
    IsTwoRootComplForm μ p ↔ IsTwoRootComplForm μ q := by
  simp only [isTwoRootComplForm_iff]
  constructor <;> rintro ⟨a₁, a₂, hle, hae⟩ <;> refine ⟨a₁, a₂, hle, ?_⟩ <;>
    filter_upwards [hae, h] with x ⟨h1, h0⟩ hx
  · exact ⟨fun h' ↦ hx ▸ h1 h', fun h' ↦ hx ▸ h0 h'⟩
  · exact ⟨fun h' ↦ hx.symm ▸ h1 h', fun h' ↦ hx.symm ▸ h0 h'⟩

theorem isIntervalForm_ae_eq {μ : Measure ℝ} {p q : ℝ → ℝ} (h : p =ᵐ[μ] q) :
    IsIntervalForm μ p ↔ IsIntervalForm μ q := by
  simp only [isIntervalForm_iff]
  constructor <;> rintro ⟨b₁, b₂, hle, hae⟩ <;> refine ⟨b₁, b₂, hle, ?_⟩ <;>
    filter_upwards [hae, h] with x ⟨h1, h0⟩ hx
  · exact ⟨fun h' ↦ hx ▸ h1 h', fun h' ↦ hx ▸ h0 h'⟩
  · exact ⟨fun h' ↦ hx.symm ▸ h1 h', fun h' ↦ hx.symm ▸ h0 h'⟩

private lemma ae_eq_genRdd_of_ae_threshold {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {p : ℝ → ℝ} (hp : p ∈ allDesigns) {t : EReal}
    (hae : ∀ᵐ x : ℝ ∂μ, (t < (x : EReal) → p x = 1) ∧ ((x : EReal) < t → p x = 0)) :
    p =ᵐ[μ] genRdd μ (ez μ p) := by
  classical
  let p' : ℝ → ℝ := fun x ↦ if t < (x : EReal) then 1 else if (x : EReal) < t then 0 else p x
  have hpR := mem_allDesigns_iff.mp hp
  have hm1 : MeasurableSet {x : ℝ | t < (x : EReal)} :=
    measurableSet_lt measurable_const continuous_coe_real_ereal.measurable
  have hm2 : MeasurableSet {x : ℝ | (x : EReal) < t} :=
    measurableSet_lt continuous_coe_real_ereal.measurable measurable_const
  have hp' : p' ∈ allDesigns := by
    refine mem_allDesigns_iff.mpr (isRandomizedTest_iff.mpr
      ⟨measurable_const.ite hm1 (measurable_const.ite hm2 hpR.measurable), fun x ↦ ?_⟩)
    dsimp [p']
    split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact hpR.mem_Icc x
  have hpp' : p =ᵐ[μ] p' := by
    filter_upwards [hae] with x ⟨h1, h0⟩
    dsimp [p']
    split_ifs with ht1 ht0
    · exact h1 ht1
    · exact h0 ht0
    · rfl
  have hz : ez μ p' ∈ Icc (-1 : ℝ) 1 :=
    ⟨neg_one_le_ez (mem_allDesigns_iff.mp hp'), ez_le_one (mem_allDesigns_iff.mp hp')⟩
  have hez_eq : ez μ p' = ez μ (genRdd μ (ez μ p')) := (ez_genRdd μ hz).symm
  have hp'_thr : (∀ x : ℝ, t < (x : EReal) → p' x = 1) ∧
      (∀ x : ℝ, (x : EReal) < t → p' x = 0) := by
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · dsimp [p']; rw [ite_eq_left hx]
    · dsimp [p']; rw [ite_eq_right (not_lt.mpr hx.le), ite_eq_left hx]
  have hgr_thr : (∀ x : ℝ, genRddThreshold μ (ez μ p') < (x : EReal) →
        genRdd μ (ez μ p') x = 1) ∧
      (∀ x : ℝ, (x : EReal) < genRddThreshold μ (ez μ p') → genRdd μ (ez μ p') x = 0) :=
    ⟨fun x hx ↦ (genRdd_eq_ite_threshold μ (ez μ p') x).1 hx,
      fun x hx ↦ (genRdd_eq_ite_threshold μ (ez μ p') x).2 hx⟩
  have hgen := genRdd_unique_ae hp' (mem_allDesigns_iff.mpr (genRdd_isRandomizedTest μ (ez μ p')))
    hez_eq hp'_thr hgr_thr
  rw [ez_ae_eq hpp'.symm] at hgen
  exact hpp'.trans hgen

lemma intervalForm_finite_or_extremal {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {p : ℝ → ℝ} (hp : p ∈ allDesigns) (hz : ez μ p ∈ Ioo (-1 : ℝ) 1)
    (hform : IsIntervalForm μ p) :
    exz μ p = exzMin μ (ez μ p) ∨ exz μ p = exzMax μ (ez μ p) ∨
      ∃ b₁ b₂ : ℝ, b₁ ≤ b₂ ∧
        ∀ᵐ x : ℝ ∂μ, (b₁ < x ∧ x < b₂ → p x = 1) ∧ (x < b₁ ∨ b₂ < x → p x = 0) := by
  have _ := hμ.isProbabilityMeasure
  have hpR := mem_allDesigns_iff.mp hp
  obtain ⟨b₁, b₂, hle, hae⟩ := isIntervalForm_iff.mp hform
  cases b₁ using EReal.rec with
  | bot =>
    cases b₂ using EReal.rec with
    | bot =>
      have hp0 : p =ᵐ[μ] 0 := by
        filter_upwards [hae] with x ⟨_, h0⟩
        exact h0 (Or.inr (EReal.bot_lt_coe x))
      have hez0 : ez μ p = -1 := by rw [ez_ae_eq hp0, ez_zero]
      exact absurd hez0 hz.1.ne'
    | coe r₂ =>
      left
      let q : ℝ → ℝ := fun x ↦ 1 - p x
      have hq : q ∈ allDesigns := mem_allDesigns_iff.mpr (isRandomizedTest_iff.mpr
        ⟨measurable_const.sub hpR.measurable,
          fun x ↦ ⟨sub_nonneg.mpr (hpR.le_one x), by linarith [hpR.nonneg x]⟩⟩)
      have hq_thr : ∀ᵐ x : ℝ ∂μ, ((r₂ : EReal) < (x : EReal) → q x = 1) ∧
          ((x : EReal) < (r₂ : EReal) → q x = 0) := by
        filter_upwards [hae] with x ⟨h1, h0⟩
        refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
        · dsimp [q]; rw [h0 (Or.inr hx), sub_zero]
        · dsimp [q]; rw [h1 ⟨EReal.bot_lt_coe x, hx⟩, sub_self]
      have hq_eq : q =ᵐ[μ] genRdd μ (ez μ q) := ae_eq_genRdd_of_ae_threshold hq hq_thr
      have hq_ez : ez μ q = -ez μ p := ez_one_sub hpR
      have hq_exz : exz μ q = -exz μ p := exz_one_sub hμ hpR
      rw [hq_ez] at hq_eq
      have h1 : exz μ q = exzMax μ (-ez μ p) := (exz_ae_eq hq_eq).trans (exzMax_def μ _).symm
      rw [exzMin_eq]
      linarith
    | top =>
      have hp1 : p =ᵐ[μ] 1 := by
        filter_upwards [hae] with x ⟨h1, _⟩
        exact h1 ⟨EReal.bot_lt_coe x, EReal.coe_lt_top x⟩
      have hez1 : ez μ p = 1 := by rw [ez_ae_eq hp1, ez_one]
      exact absurd hez1 hz.2.ne
  | top =>
    have htop : b₂ = ⊤ := top_le_iff.mp hle
    subst htop
    have hp0 : p =ᵐ[μ] 0 := by
      filter_upwards [hae] with x ⟨_, h0⟩
      exact h0 (Or.inl (EReal.coe_lt_top x))
    have hez0 : ez μ p = -1 := by rw [ez_ae_eq hp0, ez_zero]
    exact absurd hez0 hz.1.ne'
  | coe r₁ =>
    cases b₂ using EReal.rec with
    | bot => exact absurd hle (by simp)
    | top =>
      right; left
      have hp_thr : ∀ᵐ x : ℝ ∂μ, ((r₁ : EReal) < (x : EReal) → p x = 1) ∧
          ((x : EReal) < (r₁ : EReal) → p x = 0) := by
        filter_upwards [hae] with x ⟨h1, h0⟩
        refine ⟨fun hx ↦ h1 ⟨hx, EReal.coe_lt_top x⟩, fun hx ↦ h0 (Or.inl hx)⟩
      have hp_eq := ae_eq_genRdd_of_ae_threshold hp hp_thr
      exact (exz_ae_eq hp_eq).trans (exzMax_def μ _).symm
    | coe r₂ =>
      right; right
      refine ⟨r₁, r₂, EReal.coe_le_coe_iff.mp hle, ?_⟩
      filter_upwards [hae] with x ⟨h1, h0⟩
      simp only [EReal.coe_lt_coe_iff] at h1 h0
      exact ⟨h1, h0⟩

lemma twoRootComplForm_finite_or_extremal {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {p : ℝ → ℝ} (hp : p ∈ allDesigns) (hz : ez μ p ∈ Ioo (-1 : ℝ) 1)
    (hform : IsTwoRootComplForm μ p) :
    exz μ p = exzMax μ (ez μ p) ∨ exz μ p = exzMin μ (ez μ p) ∨
      ∃ a₁ a₂ : ℝ, a₁ ≤ a₂ ∧
        ∀ᵐ x : ℝ ∂μ, (x < a₁ ∨ a₂ < x → p x = 1) ∧ (a₁ < x ∧ x < a₂ → p x = 0) := by
  have _ := hμ.isProbabilityMeasure
  have hpR := mem_allDesigns_iff.mp hp
  let q : ℝ → ℝ := fun x ↦ 1 - p x
  have hq : q ∈ allDesigns := mem_allDesigns_iff.mpr (isRandomizedTest_iff.mpr
    ⟨measurable_const.sub hpR.measurable,
      fun x ↦ ⟨sub_nonneg.mpr (hpR.le_one x), by linarith [hpR.nonneg x]⟩⟩)
  have hq_ez : ez μ q = -ez μ p := ez_one_sub hpR
  have hq_exz : exz μ q = -exz μ p := exz_one_sub hμ hpR
  have hq_hz : ez μ q ∈ Ioo (-1 : ℝ) 1 := by
    rw [hq_ez]; exact ⟨by linarith [hz.2], by linarith [hz.1]⟩
  have hq_form : IsIntervalForm μ q := isIntervalForm_one_sub_iff.mpr hform
  rcases intervalForm_finite_or_extremal hμ hq hq_hz hq_form with h1 | h2 | ⟨a₁, a₂, hle, hae⟩
  · left; rw [hq_ez, hq_exz, exzMin_eq, neg_neg] at h1; linarith
  · right; left; rw [hq_ez, hq_exz] at h2; rw [exzMin_eq]; linarith
  · right; right
    refine ⟨a₁, a₂, hle, ?_⟩
    filter_upwards [hae] with x ⟨h1, h0⟩
    exact ⟨fun hx ↦ by dsimp [q] at h0; linarith [h0 hx],
      fun hx ↦ by dsimp [q] at h1; linarith [h1 hx]⟩

private lemma setIntegral_Ico_eq_zero_of_sSup {μ : Measure ℝ} [IsFiniteMeasure μ]
    {p : ℝ → ℝ} (hp : IsRandomizedTest p) {b₁ b₂ : ℝ} (hle : b₁ ≤ b₂) :
    let S : Set ℝ := {c ∈ Icc b₁ b₂ | ∫ x in Ico b₁ c, p x ∂μ = 0}
    let b₁' : ℝ := sSup S
    b₁ ≤ b₁' ∧ b₁' ≤ b₂ ∧ (∀ᵐ x ∂μ, x ∈ Ico b₁ b₁' → p x = 0) ∧
      (b₁' < b₂ → ∀ ε > 0, 0 < ∫ x in Ico b₁' (b₁' + ε), p x ∂μ) := by
  intro S b₁'
  have hb₁_mem : b₁ ∈ S := ⟨⟨le_rfl, hle⟩, by simp⟩
  have hne : S.Nonempty := ⟨b₁, hb₁_mem⟩
  have hbdd : BddAbove S := ⟨b₂, fun _ hc ↦ hc.1.2⟩
  have hb₁_le : b₁ ≤ b₁' := le_csSup hbdd hb₁_mem
  have hb₁'_le : b₁' ≤ b₂ := csSup_le hne fun _ hc ↦ hc.1.2
  have hae0 : ∀ᵐ x ∂μ, x ∈ Ico b₁ b₁' → p x = 0 := by
    rcases eq_or_lt_of_le hb₁_le with h_eq | h_lt
    · rw [← h_eq, Ico_self]; exact ae_of_all _ fun _ hx ↦ False.elim hx
    · have hn : ∀ n : ℕ, ∀ᵐ x ∂μ, x ∈ Ico b₁ (max b₁ (b₁' - 1 / ((n : ℝ) + 1))) → p x = 0 := by
        intro n
        set d := max b₁ (b₁' - 1 / ((n : ℝ) + 1))
        have hd_lt : d < b₁' :=
          max_lt h_lt (by linarith [one_div_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)])
        obtain ⟨c, hcS, hdc⟩ := exists_lt_of_lt_csSup hne hd_lt
        have hint0 : ∫ x in Ico b₁ d, p x ∂μ = 0 := by
          refine le_antisymm ?_ (setIntegral_nonneg measurableSet_Ico fun x _ ↦ hp.nonneg x)
          calc ∫ x in Ico b₁ d, p x ∂μ
              ≤ ∫ x in Ico b₁ c, p x ∂μ :=
                setIntegral_mono_set (hp.integrable μ).integrableOn (ae_of_all _ hp.nonneg)
                  (Filter.Eventually.of_forall (Ico_subset_Ico_right hdc.le))
            _ = 0 := hcS.2
        have hres : p =ᵐ[μ.restrict (Ico b₁ d)] 0 :=
          (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hp.nonneg)
            (hp.integrable μ).integrableOn).mp hint0
        exact (ae_restrict_iff' measurableSet_Ico).mp hres
      rw [← ae_all_iff] at hn
      filter_upwards [hn] with x hxn hx_mem
      obtain ⟨n, hn_lt⟩ := exists_nat_one_div_lt (sub_pos.mpr hx_mem.2)
      exact hxn n ⟨hx_mem.1, lt_max_of_lt_right (by linarith)⟩
  refine ⟨hb₁_le, hb₁'_le, hae0, fun hlt ε hε ↦ ?_⟩
  set c := min b₂ (b₁' + ε)
  have hc_mem : c ∈ Icc b₁ b₂ := ⟨hb₁_le.trans (le_min hlt.le (by linarith)), min_le_left _ _⟩
  have hb₁'_lt_c : b₁' < c := lt_min hlt (by linarith)
  have hc_not : c ∉ S := fun hcS ↦ (le_csSup hbdd hcS).not_gt hb₁'_lt_c
  have hne0 : ∫ x in Ico b₁ c, p x ∂μ ≠ 0 := fun h0 ↦ hc_not ⟨hc_mem, h0⟩
  have hpos_full : 0 < ∫ x in Ico b₁ c, p x ∂μ :=
    lt_of_le_of_ne (setIntegral_nonneg measurableSet_Ico fun x _ ↦ hp.nonneg x) hne0.symm
  have hunion : Ico b₁ c = Ico b₁ b₁' ∪ Ico b₁' c :=
    (Ico_union_Ico_eq_Ico hb₁_le hb₁'_lt_c.le).symm
  have hdisj : Disjoint (Ico b₁ b₁') (Ico b₁' c) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ absurd (h1.2.trans_le h2.1) (lt_irrefl _)
  have hzero_left : ∫ x in Ico b₁ b₁', p x ∂μ = 0 :=
    integral_eq_zero_of_ae ((ae_restrict_iff' measurableSet_Ico).mpr hae0)
  have hsplit : ∫ x in Ico b₁ c, p x ∂μ =
      (∫ x in Ico b₁ b₁', p x ∂μ) + ∫ x in Ico b₁' c, p x ∂μ := by
    rw [hunion, setIntegral_union hdisj measurableSet_Ico (hp.integrable μ).integrableOn
      (hp.integrable μ).integrableOn]
  rw [hzero_left, zero_add] at hsplit
  have hsub : ∫ x in Ico b₁' c, p x ∂μ ≤ ∫ x in Ico b₁' (b₁' + ε), p x ∂μ :=
    setIntegral_mono_set (hp.integrable μ).integrableOn (ae_of_all _ hp.nonneg)
      (Filter.Eventually.of_forall (Ico_subset_Ico_right (min_le_right _ _)))
  linarith

private lemma setIntegral_Ioc_eq_zero_of_sInf {μ : Measure ℝ} [IsFiniteMeasure μ]
    {p : ℝ → ℝ} (hp : IsRandomizedTest p) {b₁ b₂ : ℝ} (hle : b₁ ≤ b₂) :
    let S : Set ℝ := {c ∈ Icc b₁ b₂ | ∫ x in Ioc c b₂, p x ∂μ = 0}
    let b₂' : ℝ := sInf S
    b₁ ≤ b₂' ∧ b₂' ≤ b₂ ∧ (∀ᵐ x ∂μ, x ∈ Ioc b₂' b₂ → p x = 0) ∧
      (b₁ < b₂' → ∀ ε > 0, 0 < ∫ x in Ioc (b₂' - ε) b₂', p x ∂μ) := by
  intro S b₂'
  have hb₂_mem : b₂ ∈ S := ⟨⟨hle, le_rfl⟩, by simp⟩
  have hne : S.Nonempty := ⟨b₂, hb₂_mem⟩
  have hbdd : BddBelow S := ⟨b₁, fun _ hc ↦ hc.1.1⟩
  have hb₂'_le : b₂' ≤ b₂ := csInf_le hbdd hb₂_mem
  have hb₁_le : b₁ ≤ b₂' := le_csInf hne fun _ hc ↦ hc.1.1
  have hae0 : ∀ᵐ x ∂μ, x ∈ Ioc b₂' b₂ → p x = 0 := by
    rcases eq_or_lt_of_le hb₂'_le with h_eq | h_lt
    · rw [h_eq, Ioc_self]; exact ae_of_all _ fun _ hx ↦ False.elim hx
    · have hn : ∀ n : ℕ, ∀ᵐ x ∂μ, x ∈ Ioc (min b₂ (b₂' + 1 / ((n : ℝ) + 1))) b₂ → p x = 0 := by
        intro n
        set d := min b₂ (b₂' + 1 / ((n : ℝ) + 1))
        have hd_gt : b₂' < d :=
          lt_min h_lt (by linarith [one_div_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)])
        obtain ⟨c, hcS, hcd⟩ := exists_lt_of_csInf_lt hne hd_gt
        have hint0 : ∫ x in Ioc d b₂, p x ∂μ = 0 := by
          refine le_antisymm ?_ (setIntegral_nonneg measurableSet_Ioc fun x _ ↦ hp.nonneg x)
          calc ∫ x in Ioc d b₂, p x ∂μ
              ≤ ∫ x in Ioc c b₂, p x ∂μ :=
                setIntegral_mono_set (hp.integrable μ).integrableOn (ae_of_all _ hp.nonneg)
                  (Filter.Eventually.of_forall (Ioc_subset_Ioc_left hcd.le))
            _ = 0 := hcS.2
        have hres : p =ᵐ[μ.restrict (Ioc d b₂)] 0 :=
          (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hp.nonneg)
            (hp.integrable μ).integrableOn).mp hint0
        exact (ae_restrict_iff' measurableSet_Ioc).mp hres
      rw [← ae_all_iff] at hn
      filter_upwards [hn] with x hxn hx_mem
      obtain ⟨n, hn_lt⟩ := exists_nat_one_div_lt (sub_pos.mpr hx_mem.1)
      exact hxn n ⟨min_lt_of_right_lt (by linarith), hx_mem.2⟩
  refine ⟨hb₁_le, hb₂'_le, hae0, fun hlt ε hε ↦ ?_⟩
  set c := max b₁ (b₂' - ε)
  have hc_mem : c ∈ Icc b₁ b₂ := ⟨le_max_left _ _, (max_le hlt.le (by linarith)).trans hb₂'_le⟩
  have hc_lt_b₂' : c < b₂' := max_lt hlt (by linarith)
  have hc_not : c ∉ S := fun hcS ↦ (csInf_le hbdd hcS).not_gt hc_lt_b₂'
  have hne0 : ∫ x in Ioc c b₂, p x ∂μ ≠ 0 := fun h0 ↦ hc_not ⟨hc_mem, h0⟩
  have hpos_full : 0 < ∫ x in Ioc c b₂, p x ∂μ :=
    lt_of_le_of_ne (setIntegral_nonneg measurableSet_Ioc fun x _ ↦ hp.nonneg x) hne0.symm
  have hunion : Ioc c b₂ = Ioc c b₂' ∪ Ioc b₂' b₂ :=
    (Ioc_union_Ioc_eq_Ioc hc_lt_b₂'.le hb₂'_le).symm
  have hdisj : Disjoint (Ioc c b₂') (Ioc b₂' b₂) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ absurd (h1.2.trans_lt h2.1) (lt_irrefl _)
  have hzero_right : ∫ x in Ioc b₂' b₂, p x ∂μ = 0 :=
    integral_eq_zero_of_ae ((ae_restrict_iff' measurableSet_Ioc).mpr hae0)
  have hsplit : ∫ x in Ioc c b₂, p x ∂μ =
      (∫ x in Ioc c b₂', p x ∂μ) + ∫ x in Ioc b₂' b₂, p x ∂μ := by
    rw [hunion, setIntegral_union hdisj measurableSet_Ioc (hp.integrable μ).integrableOn
      (hp.integrable μ).integrableOn]
  rw [hzero_right, add_zero] at hsplit
  have hsub : ∫ x in Ioc c b₂', p x ∂μ ≤ ∫ x in Ioc (b₂' - ε) b₂', p x ∂μ :=
    setIntegral_mono_set (hp.integrable μ).integrableOn (ae_of_all _ hp.nonneg)
      (Filter.Eventually.of_forall (Ioc_subset_Ioc_left (le_max_right _ _)))
  linarith

private def IsCanonInterval (μ : Measure ℝ) (p : ℝ → ℝ) (b₁ b₂ : ℝ) : Prop :=
  b₁ ≤ b₂ ∧
    (∀ᵐ x ∂μ, (b₁ < x ∧ x < b₂ → p x = 1) ∧ (x < b₁ ∨ b₂ < x → p x = 0)) ∧
    (b₁ < b₂ → ∀ ε > 0,
      0 < (∫ x in Ico b₁ (b₁ + ε), p x ∂μ) ∧ 0 < (∫ x in Ioc (b₂ - ε) b₂, p x ∂μ))

private lemma exists_canonInterval {μ : Measure ℝ} [IsFiniteMeasure μ]
    {p : ℝ → ℝ} (hp : IsRandomizedTest p) {b₁ b₂ : ℝ} (hle : b₁ ≤ b₂)
    (hae : ∀ᵐ x ∂μ, (b₁ < x ∧ x < b₂ → p x = 1) ∧ (x < b₁ ∨ b₂ < x → p x = 0)) :
    ∃ b₁' b₂' : ℝ, IsCanonInterval μ p b₁' b₂' := by
  obtain ⟨hb₁_le, hb₁'_le, hae_left, hpos_left⟩ := setIntegral_Ico_eq_zero_of_sSup (μ := μ) hp hle
  set b₁' := sSup {c ∈ Icc b₁ b₂ | ∫ x in Ico b₁ c, p x ∂μ = 0}
  obtain ⟨hb₁'_le', hb₂'_le, hae_right, hpos_right⟩ :=
    setIntegral_Ioc_eq_zero_of_sInf (μ := μ) hp hb₁'_le
  set b₂' := sInf {c ∈ Icc b₁' b₂ | ∫ x in Ioc c b₂, p x ∂μ = 0}
  refine ⟨b₁', b₂', hb₁'_le', ?_, fun hlt ε hε ↦ ?_⟩
  · filter_upwards [hae, hae_left, hae_right] with x ⟨h1, h0⟩ hl hr
    refine ⟨fun hx ↦ h1 ⟨hb₁_le.trans_lt hx.1, hx.2.trans_le hb₂'_le⟩, ?_⟩
    rintro (hxl | hxr)
    · by_cases hx1 : x < b₁
      · exact h0 (Or.inl hx1)
      · exact hl ⟨not_lt.mp hx1, hxl⟩
    · by_cases hx2 : b₂ < x
      · exact h0 (Or.inr hx2)
      · exact hr ⟨hxr, not_lt.mp hx2⟩
  · exact ⟨hpos_left (hlt.trans_le hb₂'_le) ε hε, hpos_right hlt ε hε⟩

private lemma setIntegral_sub_mul_pos_of_gt {μ : Measure ℝ} {s : Set ℝ} {f : ℝ → ℝ} {t : ℝ}
    (hs : MeasurableSet s) (hxf : Integrable (fun x ↦ (x - t) * f x) μ)
    (hf0 : ∀ᵐ x ∂μ, x ∈ s → 0 ≤ f x) (hx_gt : ∀ x ∈ s, t < x) (hpos : 0 < ∫ x in s, f x ∂μ) :
    0 < ∫ x in s, (x - t) * f x ∂μ := by
  have hnonneg : ∀ᵐ x ∂(μ.restrict s), 0 ≤ (x - t) * f x := by
    filter_upwards [ae_restrict_mem hs, (ae_restrict_iff' hs).mpr hf0] with x hx hfx
    exact mul_nonneg (sub_nonneg.mpr (hx_gt x hx).le) hfx
  have hge : 0 ≤ ∫ x in s, (x - t) * f x ∂μ := integral_nonneg_of_ae hnonneg
  refine lt_of_le_of_ne hge fun h0 ↦ ?_
  have hae0 : (fun x ↦ (x - t) * f x) =ᵐ[μ.restrict s] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg hxf.integrableOn).mp h0.symm
  have hf_ae0 : f =ᵐ[μ.restrict s] 0 := by
    filter_upwards [ae_restrict_mem hs, hae0] with x hx hprod
    exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr (hx_gt x hx).ne')
  exact hpos.ne' (integral_eq_zero_of_ae hf_ae0)

private lemma setIntegral_sub_mul_pos_of_lt {μ : Measure ℝ} {s : Set ℝ} {f : ℝ → ℝ} {t : ℝ}
    (hs : MeasurableSet s) (hxf : Integrable (fun x ↦ (t - x) * f x) μ)
    (hf0 : ∀ᵐ x ∂μ, x ∈ s → 0 ≤ f x) (hx_lt : ∀ x ∈ s, x < t) (hpos : 0 < ∫ x in s, f x ∂μ) :
    0 < ∫ x in s, (t - x) * f x ∂μ := by
  have hnonneg : ∀ᵐ x ∂(μ.restrict s), 0 ≤ (t - x) * f x := by
    filter_upwards [ae_restrict_mem hs, (ae_restrict_iff' hs).mpr hf0] with x hx hfx
    exact mul_nonneg (sub_nonneg.mpr (hx_lt x hx).le) hfx
  have hge : 0 ≤ ∫ x in s, (t - x) * f x ∂μ := integral_nonneg_of_ae hnonneg
  refine lt_of_le_of_ne hge fun h0 ↦ ?_
  have hae0 : (fun x ↦ (t - x) * f x) =ᵐ[μ.restrict s] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg hxf.integrableOn).mp h0.symm
  have hf_ae0 : f =ᵐ[μ.restrict s] 0 := by
    filter_upwards [ae_restrict_mem hs, hae0] with x hx hprod
    exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr (hx_lt x hx).ne')
  exact hpos.ne' (integral_eq_zero_of_ae hf_ae0)

private lemma integrable_sub_mul_diff {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {p p' : ℝ → ℝ} (hp : IsRandomizedTest p) (hp' : IsRandomizedTest p') (t : ℝ) :
    Integrable (fun x ↦ (x - t) * (p' x - p x)) μ := by
  have _ := hμ.isProbabilityMeasure
  have h1 : Integrable (fun x ↦ x * p' x - x * p x) μ :=
    (exz_integrable hμ hp').sub (exz_integrable hμ hp)
  have h2 : Integrable (fun x ↦ t * (p' x - p x)) μ :=
    ((hp'.integrable μ).sub (hp.integrable μ)).const_mul t
  exact (h1.sub h2).congr (ae_of_all _ fun x ↦ by dsimp only [Pi.sub_apply]; ring)

private lemma integral_sub_mul_diff_eq_zero {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {p p' : ℝ → ℝ} (hp : IsRandomizedTest p) (hp' : IsRandomizedTest p')
    (hez : ez μ p = ez μ p') (hexz : exz μ p = exz μ p') (t : ℝ) :
    ∫ x, (x - t) * (p' x - p x) ∂μ = 0 := by
  have _ := hμ.isProbabilityMeasure
  have hp_int : ∫ x, p x ∂μ = ∫ x, p' x ∂μ := by rw [ez_def, ez_def] at hez; linarith
  have hxp_int : ∫ x, x * p x ∂μ = ∫ x, x * p' x ∂μ := by
    rw [exz_eq_two_mul_integral hμ, exz_eq_two_mul_integral hμ] at hexz; linarith
  have hrew : (fun x ↦ (x - t) * (p' x - p x)) =
      fun x ↦ (x * p' x - x * p x) - t * (p' x - p x) := by ext x; ring
  have h1 : Integrable (fun x ↦ x * p' x - x * p x) μ :=
    (exz_integrable hμ hp').sub (exz_integrable hμ hp)
  have h2 : Integrable (fun x ↦ t * (p' x - p x)) μ :=
    ((hp'.integrable μ).sub (hp.integrable μ)).const_mul t
  rw [hrew, integral_sub h1 h2, integral_sub (exz_integrable hμ hp') (exz_integrable hμ hp),
    integral_const_mul, integral_sub (hp'.integrable μ) (hp.integrable μ),
    hxp_int, hp_int, sub_self, sub_self, mul_zero, sub_zero]

private lemma integral_singleton_mul {μ : Measure ℝ} (t : ℝ) (f : ℝ → ℝ) :
    ∫ x in ({t} : Set ℝ), f x ∂μ = μ.real {t} * f t := by
  rw [Measure.restrict_singleton, integral_smul_measure, integral_dirac, smul_eq_mul, Measure.real]

private lemma ae_eq_of_canonInterval_point {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {p p' : ℝ → ℝ} (hp : IsRandomizedTest p) (hp' : IsRandomizedTest p')
    (hz : ez μ p ∈ Ioo (-1 : ℝ) 1) (hez : ez μ p = ez μ p') (hexz : exz μ p = exz μ p')
    {b₁ b₁' b₂' : ℝ} (hc : IsCanonInterval μ p b₁ b₁) (hc' : IsCanonInterval μ p' b₁' b₂') :
    p =ᵐ[μ] p' := by
  have _ := hμ.isProbabilityMeasure
  have hp_pos : 0 < ∫ x, p x ∂μ := by rw [ez_def] at hz; linarith [hz.1]
  have hp_sing : p =ᵐ[μ] ({b₁} : Set ℝ).indicator p := by
    filter_upwards [hc.2.1] with x ⟨_, h0⟩
    by_cases hx : x = b₁
    · subst hx; simp
    · rw [indicator_of_notMem (by simp [hx]), h0 (lt_or_gt_of_ne hx)]
  have hp_int_eq : ∫ x, p x ∂μ = μ.real {b₁} * p b₁ := by
    rw [integral_congr_ae hp_sing, integral_indicator (measurableSet_singleton b₁),
      integral_singleton_mul]
  have hmb₁_pos : 0 < μ {b₁} := by
    by_contra! h0
    have hmeas0 : μ {b₁} = 0 := nonpos_iff_eq_zero.mp h0
    have hr0 : μ.real {b₁} = 0 := by simp [Measure.real, hmeas0]
    rw [hr0, zero_mul] at hp_int_eq
    linarith
  have hp_sub_int : ∀ t : ℝ, ∫ x, (x - t) * p x ∂μ = (b₁ - t) * ∫ x, p x ∂μ := fun t ↦ by
    have hae : (fun x ↦ (x - t) * p x) =ᵐ[μ]
        ({b₁} : Set ℝ).indicator (fun x ↦ (x - t) * p x) := by
      filter_upwards [hp_sing] with x hx
      by_cases h : x = b₁
      · subst h; simp
      · simp [indicator_of_notMem (by simp [h] : x ∉ ({b₁} : Set ℝ))] at hx ⊢; simp [hx]
    rw [integral_congr_ae hae, integral_indicator (measurableSet_singleton b₁),
      integral_singleton_mul, hp_int_eq]
    ring
  have hp_sub_diff : ∀ t : ℝ,
      ∫ x, (x - t) * p' x ∂μ - (b₁ - t) * ∫ x, p x ∂μ = 0 := fun t ↦ by
    have hi1 : Integrable (fun x ↦ (x - t) * p' x) μ :=
      ((exz_integrable hμ hp').sub ((hp'.integrable μ).const_mul t)).congr
        (ae_of_all _ fun x ↦ by dsimp only [Pi.sub_apply]; ring)
    have hi2 : Integrable (fun x ↦ (x - t) * p x) μ :=
      ((exz_integrable hμ hp).sub ((hp.integrable μ).const_mul t)).congr
        (ae_of_all _ fun x ↦ by dsimp only [Pi.sub_apply]; ring)
    have hrew : (fun x ↦ (x - t) * (p' x - p x)) =
        fun x ↦ (x - t) * p' x - (x - t) * p x := by ext x; ring
    have h0 := integral_sub_mul_diff_eq_zero hμ hp hp' hez hexz t
    rw [hrew, integral_sub hi1 hi2, hp_sub_int t] at h0
    exact h0
  rcases eq_or_lt_of_le hc'.1 with h_eq' | h_lt'
  · subst h_eq'
    have hp'_sing : p' =ᵐ[μ] ({b₁'} : Set ℝ).indicator p' := by
      filter_upwards [hc'.2.1] with x ⟨_, h0⟩
      by_cases hx : x = b₁'
      · subst hx; simp
      · rw [indicator_of_notMem (by simp [hx]), h0 (lt_or_gt_of_ne hx)]
    have hdiff'0 : ∫ x, (x - b₁') * p' x ∂μ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hp'_sing] with x hx
      by_cases h : x = b₁'
      · subst h; simp
      · simp [indicator_of_notMem (by simp [h] : x ∉ ({b₁'} : Set ℝ))] at hx; simp [hx]
    have hmul0 : (b₁ - b₁') * ∫ x, p x ∂μ = 0 := by linarith [hp_sub_diff b₁']
    have hb_eq : b₁ = b₁' := by
      rcases mul_eq_zero.mp hmul0 with hsub | hint0
      · linarith
      · exact absurd hint0 hp_pos.ne'
    subst hb_eq
    have hp'_int_eq : ∫ x, p' x ∂μ = μ.real {b₁} * p' b₁ := by
      rw [integral_congr_ae hp'_sing, integral_indicator (measurableSet_singleton b₁),
        integral_singleton_mul]
    have hp_int_eq' : ∫ x, p x ∂μ = ∫ x, p' x ∂μ := by rw [ez_def, ez_def] at hez; linarith
    have hp_at : p b₁ = p' b₁ := by
      rw [hp_int_eq, hp'_int_eq] at hp_int_eq'
      have hmreal : μ.real {b₁} ≠ 0 := (ENNReal.toReal_pos hmb₁_pos.ne' (measure_ne_top _ _)).ne'
      exact mul_left_cancel₀ hmreal hp_int_eq'
    filter_upwards [hp_sing, hp'_sing] with x hx1 hx2
    by_cases h : x = b₁
    · subst h; exact hp_at
    · have hnot : x ∉ ({b₁} : Set ℝ) := by simp [h]
      rw [indicator_of_notMem hnot] at hx1 hx2
      exact hx1.trans hx2.symm
  · have hsub0 := integral_sub_mul_diff_eq_zero hμ hp hp' hez hexz
    have hnot_lt : ¬ b₁ < b₁' := by
      intro hlt
      have h1 : ∀ᵐ x ∂μ, 0 ≤ (x - b₁') * p' x := by
        filter_upwards [hc'.2.1] with x ⟨_, h0⟩
        by_cases hx : x < b₁'
        · rw [h0 (Or.inl hx), mul_zero]
        · exact mul_nonneg (sub_nonneg.mpr (not_lt.mp hx)) (hp'.nonneg x)
      have hnn : 0 ≤ ∫ x, (x - b₁') * p' x ∂μ := integral_nonneg_of_ae h1
      have hneg : (b₁ - b₁') * ∫ x, p x ∂μ < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr hlt) hp_pos
      linarith [hp_sub_diff b₁']
    have hnot_gt : ¬ b₂' < b₁ := by
      intro hlt
      have h1 : ∀ᵐ x ∂μ, 0 ≤ (x - b₂') * (-p' x) := by
        filter_upwards [hc'.2.1] with x ⟨_, h0⟩
        by_cases hx : b₂' < x
        · rw [h0 (Or.inr hx), neg_zero, mul_zero]
        · exact mul_nonneg_of_nonpos_of_nonpos
            (sub_nonpos.mpr (le_of_not_gt hx)) (neg_nonpos.mpr (hp'.nonneg x))
      have hnp : ∫ x, (x - b₂') * p' x ∂μ ≤ 0 := by
        have hnn : 0 ≤ ∫ x, (x - b₂') * (-p' x) ∂μ := integral_nonneg_of_ae h1
        have hneg' : (fun x ↦ (x - b₂') * (-p' x)) = fun x ↦ -((x - b₂') * p' x) := by ext x; ring
        rw [hneg', integral_neg] at hnn
        linarith
      have hpos' : 0 < (b₁ - b₂') * ∫ x, p x ∂μ := mul_pos (sub_pos.mpr hlt) hp_pos
      linarith [hp_sub_diff b₂']
    have hb1'_le : b₁' ≤ b₁ := not_lt.mp hnot_lt
    have hb1_le : b₁ ≤ b₂' := not_lt.mp hnot_gt
    rcases eq_or_lt_of_le hb1'_le with heq1 | hlt1
    · exfalso
      have h_lt'' : b₁ < b₂' := by rw [← heq1]; exact h_lt'
      have hpos_Ioc : 0 < ∫ x in Ioc b₁ b₂', p' x ∂μ := by
        have h := (hc'.2.2 h_lt' (b₂' - b₁') (sub_pos.mpr h_lt')).2
        rw [sub_sub_cancel, heq1] at h
        exact h
      have hi_diff := integrable_sub_mul_diff hμ hp hp' b₁
      have hsplit : ∫ x, (x - b₁) * (p' x - p x) ∂μ =
          (∫ x in Iic b₁, (x - b₁) * (p' x - p x) ∂μ) +
            ∫ x in Ioi b₁, (x - b₁) * (p' x - p x) ∂μ := by
        have hs := (integral_add_compl (s := Iic b₁) measurableSet_Iic hi_diff).symm
        rwa [compl_Iic] at hs
      have hIic0 : ∫ x in Iic b₁, (x - b₁) * (p' x - p x) ∂μ = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Iic,
          ae_restrict_of_ae hc'.2.1, ae_restrict_of_ae hp_sing] with x hx ⟨_, h0'⟩ hsing
        dsimp only [Pi.zero_apply]
        rcases lt_or_eq_of_le hx with hlt | hxeq
        · have hnot : x ∉ ({b₁} : Set ℝ) := by simp [hlt.ne]
          rw [indicator_of_notMem hnot] at hsing
          rw [← heq1] at hlt
          rw [h0' (Or.inl hlt), hsing, sub_self, mul_zero]
        · rw [hxeq, sub_self, zero_mul]
      have hIoi_pos : 0 < ∫ x in Ioi b₁, (x - b₁) * (p' x - p x) ∂μ := by
        have hae_eq : ∀ᵐ x ∂(μ.restrict (Ioi b₁)),
            (x - b₁) * (p' x - p x) = (x - b₁) * p' x := by
          filter_upwards [ae_restrict_mem measurableSet_Ioi,
            ae_restrict_of_ae hp_sing] with x hx hsing
          have hne : x ≠ b₁ := hx.ne'
          rw [indicator_of_notMem (by simp [hne] : x ∉ ({b₁} : Set ℝ))] at hsing
          rw [hsing, sub_zero]
        rw [integral_congr_ae hae_eq]
        have hpos_Ioi : 0 < ∫ x in Ioi b₁, p' x ∂μ := by
          have hle_set : ∫ x in Ioc b₁ b₂', p' x ∂μ ≤ ∫ x in Ioi b₁, p' x ∂μ :=
            setIntegral_mono_set (hp'.integrable μ).integrableOn (ae_of_all _ hp'.nonneg)
              (Filter.Eventually.of_forall Ioc_subset_Ioi_self)
          linarith
        have hxf : Integrable (fun x ↦ (x - b₁) * p' x) μ :=
          ((exz_integrable hμ hp').sub ((hp'.integrable μ).const_mul b₁)).congr
            (ae_of_all _ fun x ↦ by dsimp only [Pi.sub_apply]; ring)
        exact setIntegral_sub_mul_pos_of_gt measurableSet_Ioi hxf
          (ae_of_all _ fun x _ ↦ hp'.nonneg x) (fun x hx ↦ hx) hpos_Ioi
      linarith [hsub0 b₁]
    rcases eq_or_lt_of_le hb1_le with heq2 | hlt2
    · exfalso
      have h_lt'' : b₁' < b₁ := by rw [heq2]; exact h_lt'
      have hpos_Ico : 0 < ∫ x in Ico b₁' b₁, p' x ∂μ := by
        have h := (hc'.2.2 h_lt' (b₂' - b₁') (sub_pos.mpr h_lt')).1
        rw [add_sub_cancel, ← heq2] at h
        exact h
      have hi_diff := integrable_sub_mul_diff hμ hp hp' b₁
      have hsplit : ∫ x, (x - b₁) * (p' x - p x) ∂μ =
          (∫ x in Iio b₁, (x - b₁) * (p' x - p x) ∂μ) +
            ∫ x in Ici b₁, (x - b₁) * (p' x - p x) ∂μ := by
        have hs := (integral_add_compl (s := Iio b₁) measurableSet_Iio hi_diff).symm
        rwa [compl_Iio] at hs
      have hIci0 : ∫ x in Ici b₁, (x - b₁) * (p' x - p x) ∂μ = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ici,
          ae_restrict_of_ae hc'.2.1, ae_restrict_of_ae hp_sing] with x hx ⟨_, h0'⟩ hsing
        dsimp only [Pi.zero_apply]
        rcases eq_or_lt_of_le hx with hxeq | hgt
        · rw [← hxeq, sub_self, zero_mul]
        · have hnot : x ∉ ({b₁} : Set ℝ) := by simp [hgt.ne']
          rw [indicator_of_notMem hnot] at hsing
          rw [heq2] at hgt
          rw [h0' (Or.inr hgt), hsing, sub_self, mul_zero]
      have hIio_neg : ∫ x in Iio b₁, (x - b₁) * (p' x - p x) ∂μ < 0 := by
        have hae_eq : ∀ᵐ x ∂(μ.restrict (Iio b₁)),
            (x - b₁) * (p' x - p x) = -((b₁ - x) * p' x) := by
          filter_upwards [ae_restrict_mem measurableSet_Iio,
            ae_restrict_of_ae hp_sing] with x hx hsing
          have hne : x ≠ b₁ := hx.ne
          rw [indicator_of_notMem (by simp [hne] : x ∉ ({b₁} : Set ℝ))] at hsing
          rw [hsing, sub_zero]; ring
        rw [integral_congr_ae hae_eq, integral_neg]
        have hpos_Iio : 0 < ∫ x in Iio b₁, p' x ∂μ := by
          have hle_set : ∫ x in Ico b₁' b₁, p' x ∂μ ≤ ∫ x in Iio b₁, p' x ∂μ :=
            setIntegral_mono_set (hp'.integrable μ).integrableOn (ae_of_all _ hp'.nonneg)
              (Filter.Eventually.of_forall Ico_subset_Iio_self)
          linarith
        have hxf : Integrable (fun x ↦ (b₁ - x) * p' x) μ :=
          (((hp'.integrable μ).const_mul b₁).sub (exz_integrable hμ hp')).congr
            (ae_of_all _ fun x ↦ by dsimp only [Pi.sub_apply]; ring)
        linarith [setIntegral_sub_mul_pos_of_lt measurableSet_Iio hxf
          (ae_of_all _ fun x _ ↦ hp'.nonneg x) (fun x hx ↦ hx) hpos_Iio]
      linarith [hsub0 b₁]
    · have hp'_b1 : p' b₁ = 1 := by
        have hae1 : ∀ᵐ x ∂μ, b₁' < x ∧ x < b₂' → p' x = 1 := hc'.2.1.mono fun x hx ↦ hx.1
        by_contra hne
        have hsub : ({b₁} : Set ℝ) ⊆ {x | ¬ (b₁' < x ∧ x < b₂' → p' x = 1)} := by
          intro x hx; rw [mem_singleton_iff.mp hx]; exact fun h ↦ hne (h ⟨hlt1, hlt2⟩)
        exact hmb₁_pos.ne' (measure_mono_null hsub (ae_iff.mp hae1))
      have hle_ae : ∀ᵐ x ∂μ, p x ≤ p' x := by
        filter_upwards [hp_sing] with x hx
        by_cases h : x = b₁
        · rw [h, hp'_b1]; exact hp.le_one b₁
        · rw [indicator_of_notMem (by simp [h] : x ∉ ({b₁} : Set ℝ))] at hx
          rw [hx]; exact hp'.nonneg x
      have hdiff_int : ∫ x, (p' x - p x) ∂μ = 0 := by
        rw [integral_sub (hp'.integrable μ) (hp.integrable μ)]
        rw [ez_def, ez_def] at hez; linarith
      have hae0 : (fun x ↦ p' x - p x) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (hle_ae.mono fun x hx ↦ sub_nonneg.mpr hx)
          ((hp'.integrable μ).sub (hp.integrable μ))).mp hdiff_int
      filter_upwards [hae0] with x hx
      dsimp only [Pi.zero_apply] at hx
      linarith

private lemma canonInterval_not_b1_lt {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {p p' : ℝ → ℝ} (hp : IsRandomizedTest p) (hp' : IsRandomizedTest p')
    (hez : ez μ p = ez μ p') (hexz : exz μ p = exz μ p')
    {b₁ b₂ b₁' b₂' : ℝ} (hb : b₁ < b₂) (_hb' : b₁' < b₂')
    (hc : IsCanonInterval μ p b₁ b₂) (hc' : IsCanonInterval μ p' b₁' b₂') :
    ¬ b₁ < b₁' := by
  intro hlt
  have _ := hμ.isProbabilityMeasure
  have hsub0 := integral_sub_mul_diff_eq_zero hμ hp hp' hez hexz
  have hp_int_eq : ∫ x, (p x - p' x) ∂μ = 0 := by
    rw [integral_sub (hp.integrable μ) (hp'.integrable μ)]
    rw [ez_def, ez_def] at hez; linarith
  rcases le_or_gt b₂ b₁' with hle2 | hlt2
  · have hpos_Ico : 0 < ∫ x in Ico b₁ b₂, p x ∂μ := by
      have h := (hc.2.2 hb (b₂ - b₁) (sub_pos.mpr hb)).1
      simpa [add_sub_cancel] using h
    have hae_nn : ∀ᵐ x ∂μ, 0 ≤ (x - b₂) * (p' x - p x) := by
      filter_upwards [hc.2.1, hc'.2.1] with x ⟨_, h0⟩ ⟨_, h0'⟩
      rcases lt_trichotomy x b₂ with hx | heq | hx
      · have hp'0 : p' x = 0 := h0' (Or.inl (hx.trans_le hle2))
        rw [hp'0, zero_sub, mul_neg]
        exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.le) (hp.nonneg x))
      · rw [heq, sub_self, zero_mul]
      · have hp0 : p x = 0 := h0 (Or.inr hx)
        rw [hp0, sub_zero]
        exact mul_nonneg (sub_nonneg.mpr hx.le) (hp'.nonneg x)
    have hhi : ∫ x in Ico b₁ b₂, (b₂ - x) * (p x - p' x) ∂μ ≤
        ∫ x, (x - b₂) * (p' x - p x) ∂μ := by
      have heq_on : ∀ᵐ x ∂(μ.restrict (Ico b₁ b₂)),
          (b₂ - x) * (p x - p' x) = (x - b₂) * (p' x - p x) := ae_of_all _ fun x ↦ by ring
      rw [integral_congr_ae heq_on]
      exact setIntegral_le_integral (integrable_sub_mul_diff hμ hp hp' b₂) hae_nn
    have hpos_diff : 0 < ∫ x in Ico b₁ b₂, (p x - p' x) ∂μ := by
      have hae_p' : ∀ᵐ x ∂(μ.restrict (Ico b₁ b₂)), p x - p' x = p x := by
        filter_upwards [ae_restrict_mem measurableSet_Ico,
          ae_restrict_of_ae hc'.2.1] with x hx ⟨_, h0'⟩
        rw [h0' (Or.inl (hx.2.trans_le hle2)), sub_zero]
      rwa [integral_congr_ae hae_p']
    have hnn_diff : ∀ᵐ x ∂μ, x ∈ Ico b₁ b₂ → 0 ≤ p x - p' x := by
      filter_upwards [hc'.2.1] with x ⟨_, h0'⟩ hx
      rw [h0' (Or.inl (hx.2.trans_le hle2)), sub_zero]; exact hp.nonneg x
    have hxf : Integrable (fun x ↦ (b₂ - x) * (p x - p' x)) μ :=
      (integrable_sub_mul_diff hμ hp hp' b₂).congr (ae_of_all _ fun x ↦ by dsimp; ring)
    have hpos_prod := setIntegral_sub_mul_pos_of_lt measurableSet_Ico hxf hnn_diff
      (fun _ hx ↦ hx.2) hpos_diff
    linarith [hsub0 b₂]
  · set ε := min (b₁' - b₁) (b₂ - b₁)
    have hε_pos : 0 < ε := lt_min (sub_pos.mpr hlt) (sub_pos.mpr hb)
    have hpos_Ico : 0 < ∫ x in Ico b₁ (b₁ + ε), p x ∂μ := (hc.2.2 hb ε hε_pos).1
    have hIic_nn : ∀ᵐ x ∂μ, x ∈ Iic b₁' → 0 ≤ p x - p' x := by
      filter_upwards [hc.2.1, hc'.2.1] with x ⟨h1, _⟩ ⟨_, h0'⟩ hx
      rcases lt_or_eq_of_le hx with hx_lt | heq
      · rw [h0' (Or.inl hx_lt), sub_zero]; exact hp.nonneg x
      · rw [h1 ⟨heq ▸ hlt, heq ▸ hlt2⟩, heq]; exact sub_nonneg.mpr (hp'.le_one b₁')
    have hIic_pos : 0 < ∫ x in Iic b₁', (p x - p' x) ∂μ := by
      have hsub : Ico b₁ (b₁ + ε) ⊆ Iic b₁' := fun x hx ↦
        (hx.2.trans_le (by dsimp [ε]; linarith [min_le_left (b₁' - b₁) (b₂ - b₁)])).le
      have hae_eq : ∀ᵐ x ∂(μ.restrict (Ico b₁ (b₁ + ε))), p x - p' x = p x := by
        filter_upwards [ae_restrict_mem measurableSet_Ico,
          ae_restrict_of_ae hc'.2.1] with x hx ⟨_, h0'⟩
        have hxb : x < b₁' :=
          hx.2.trans_le (by dsimp [ε]; linarith [min_le_left (b₁' - b₁) (b₂ - b₁)])
        rw [h0' (Or.inl hxb), sub_zero]
      have hle_set : ∫ x in Ico b₁ (b₁ + ε), (p x - p' x) ∂μ ≤
          ∫ x in Iic b₁', (p x - p' x) ∂μ :=
        setIntegral_mono_set ((hp.integrable μ).sub (hp'.integrable μ)).integrableOn
          ((ae_restrict_iff' measurableSet_Iic).mpr hIic_nn) (Filter.Eventually.of_forall hsub)
      rw [integral_congr_ae hae_eq] at hle_set
      linarith
    have hIoi_pos : 0 < ∫ x in Ioi b₁', (p' x - p x) ∂μ := by
      have hs := (integral_add_compl (s := Iic b₁') measurableSet_Iic
        ((hp.integrable μ).sub (hp'.integrable μ))).symm
      dsimp only [Pi.sub_apply] at hs
      rw [compl_Iic, hp_int_eq] at hs
      have hneg : ∫ x in Ioi b₁', (p x - p' x) ∂μ = -(∫ x in Ioi b₁', (p' x - p x) ∂μ) := by
        have hrew : (fun x ↦ p x - p' x) = fun x ↦ -(p' x - p x) := by ext x; ring
        rw [hrew, integral_neg]
      linarith
    have hright : (b₂' < b₂ ∨ (b₂' = b₂ ∧ p' b₂ ≤ p b₂)) ∨
        (b₂ < b₂' ∨ (b₂ = b₂' ∧ p b₂ ≤ p' b₂)) := by
      rcases lt_trichotomy b₂' b₂ with h | heq | h
      · exact Or.inl (Or.inl h)
      · rcases le_total (p' b₂) (p b₂) with hle | hle
        · exact Or.inl (Or.inr ⟨heq, hle⟩)
        · exact Or.inr (Or.inr ⟨heq.symm, hle⟩)
      · exact Or.inr (Or.inl h)
    rcases hright with hle_r | hge_r
    · have hIoi_le0 : ∀ᵐ x ∂(μ.restrict (Ioi b₁')), p' x - p x ≤ 0 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi,
          ae_restrict_of_ae hc.2.1, ae_restrict_of_ae hc'.2.1] with x hx ⟨h1, _⟩ ⟨_, h0'⟩
        rcases lt_trichotomy x b₂' with hx_lt | heq | hx_gt
        · have hx2 : x < b₂ := by
            rcases hle_r with hlt_r | ⟨heq2, _⟩
            · exact hx_lt.trans hlt_r
            · rw [← heq2]; exact hx_lt
          rw [h1 ⟨hlt.trans hx, hx2⟩]; linarith [hp'.le_one x]
        · rcases hle_r with hlt_r | ⟨heq2, hple⟩
          · rw [h1 ⟨hlt.trans hx, heq ▸ hlt_r⟩, heq]; linarith [hp'.le_one b₂']
          · rw [heq, heq2]; linarith
        · rw [h0' (Or.inr hx_gt)]; linarith [hp.nonneg x]
      have hnp : ∫ x in Ioi b₁', (p' x - p x) ∂μ ≤ 0 := integral_nonpos_of_ae hIoi_le0
      linarith
    · have hIoi_ge0 : ∀ᵐ x ∂μ, x ∈ Ioi b₁' → 0 ≤ p' x - p x := by
        filter_upwards [hc.2.1, hc'.2.1] with x ⟨_, h0⟩ ⟨h1', _⟩ hx
        rcases lt_trichotomy x b₂ with hx_lt | heq | hx_gt
        · have hx2' : x < b₂' := by
            rcases hge_r with hlt_r | ⟨heq2, _⟩
            · exact hx_lt.trans hlt_r
            · rw [← heq2]; exact hx_lt
          rw [h1' ⟨hx, hx2'⟩]; linarith [hp.le_one x]
        · rcases hge_r with hlt_r | ⟨heq2, hple⟩
          · rw [h1' ⟨hx, heq ▸ hlt_r⟩, heq]; linarith [hp.le_one b₂]
          · rw [heq]; linarith
        · rw [h0 (Or.inr hx_gt)]; linarith [hp'.nonneg x]
      have hIic_nn_prod : 0 ≤ ∫ x in Iic b₁', (x - b₁') * (p' x - p x) ∂μ := by
        refine integral_nonneg_of_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Iic,
          (ae_restrict_iff' measurableSet_Iic).mpr hIic_nn] with x hx hnn
        have hrew : (x - b₁') * (p' x - p x) = (b₁' - x) * (p x - p' x) := by ring
        rw [hrew]
        exact mul_nonneg (sub_nonneg.mpr hx) hnn
      have hIoi_pos_prod : 0 < ∫ x in Ioi b₁', (x - b₁') * (p' x - p x) ∂μ :=
        setIntegral_sub_mul_pos_of_gt measurableSet_Ioi
          (integrable_sub_mul_diff hμ hp hp' b₁') hIoi_ge0 (fun _ hx ↦ hx) hIoi_pos
      have hsplit := (integral_add_compl (s := Iic b₁') measurableSet_Iic
        (integrable_sub_mul_diff hμ hp hp' b₁')).symm
      rw [compl_Iic, hsub0 b₁'] at hsplit
      linarith

private lemma canonInterval_not_b2_lt {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {p p' : ℝ → ℝ} (hp : IsRandomizedTest p) (hp' : IsRandomizedTest p')
    (hez : ez μ p = ez μ p') (hexz : exz μ p = exz μ p')
    {b₁ b₂ b₂' : ℝ} (_hb : b₁ < b₂) (hb' : b₁ < b₂')
    (hc : IsCanonInterval μ p b₁ b₂) (hc' : IsCanonInterval μ p' b₁ b₂') :
    ¬ b₂ < b₂' := by
  intro hlt
  have _ := hμ.isProbabilityMeasure
  have hsub0 := integral_sub_mul_diff_eq_zero hμ hp hp' hez hexz
  set ε := min (b₂' - b₂) (b₂' - b₁)
  have hε_pos : 0 < ε := lt_min (sub_pos.mpr hlt) (sub_pos.mpr hb')
  have hpos_Ioc : 0 < ∫ x in Ioc (b₂' - ε) b₂', p' x ∂μ := (hc'.2.2 hb' ε hε_pos).2
  have hIoi_nn : ∀ᵐ x ∂μ, x ∈ Ioi b₁ → 0 ≤ p' x - p x := by
    filter_upwards [hc.2.1, hc'.2.1] with x ⟨_, h0⟩ ⟨h1', _⟩ hx
    rcases lt_trichotomy x b₂ with hx_lt | heq | hx_gt
    · rw [h1' ⟨hx, hx_lt.trans hlt⟩]; linarith [hp.le_one x]
    · rw [h1' ⟨hx, heq ▸ hlt⟩, heq]; linarith [hp.le_one b₂]
    · rw [h0 (Or.inr hx_gt), sub_zero]; exact hp'.nonneg x
  have hIoi_pos : 0 < ∫ x in Ioi b₁, (p' x - p x) ∂μ := by
    have hsub : Ioc (b₂' - ε) b₂' ⊆ Ioi b₁ := fun x hx ↦
      lt_of_le_of_lt (by dsimp [ε]; linarith [min_le_right (b₂' - b₂) (b₂' - b₁)]) hx.1
    have hae_eq : ∀ᵐ x ∂(μ.restrict (Ioc (b₂' - ε) b₂')), p' x - p x = p' x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae hc.2.1] with x hx ⟨_, h0⟩
      have hxb : b₂ < x :=
        lt_of_le_of_lt (by dsimp [ε]; linarith [min_le_left (b₂' - b₂) (b₂' - b₁)]) hx.1
      rw [h0 (Or.inr hxb), sub_zero]
    have hle_set : ∫ x in Ioc (b₂' - ε) b₂', (p' x - p x) ∂μ ≤
        ∫ x in Ioi b₁, (p' x - p x) ∂μ :=
      setIntegral_mono_set ((hp'.integrable μ).sub (hp.integrable μ)).integrableOn
        ((ae_restrict_iff' measurableSet_Ioi).mpr hIoi_nn) (Filter.Eventually.of_forall hsub)
    rw [integral_congr_ae hae_eq] at hle_set
    linarith
  have hIic_prod0 : ∫ x in Iic b₁, (x - b₁) * (p' x - p x) ∂μ = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic,
      ae_restrict_of_ae hc.2.1, ae_restrict_of_ae hc'.2.1] with x hx ⟨_, h0⟩ ⟨_, h0'⟩
    dsimp only [Pi.zero_apply]
    rcases lt_or_eq_of_le hx with hlt_x | heq
    · rw [h0 (Or.inl hlt_x), h0' (Or.inl hlt_x), sub_self, mul_zero]
    · rw [heq, sub_self, zero_mul]
  have hIoi_prod_pos : 0 < ∫ x in Ioi b₁, (x - b₁) * (p' x - p x) ∂μ :=
    setIntegral_sub_mul_pos_of_gt measurableSet_Ioi
      (integrable_sub_mul_diff hμ hp hp' b₁) hIoi_nn (fun _ hx ↦ hx) hIoi_pos
  have hsplit := (integral_add_compl (s := Iic b₁) measurableSet_Iic
    (integrable_sub_mul_diff hμ hp hp' b₁)).symm
  rw [compl_Iic, hsub0 b₁] at hsplit
  linarith

/-- **Appendix B (`\label{app:uniqueness}`, `rev2.tex:2269-2295`)**: any two designs `p, p' ∈
allDesigns` in `IsIntervalForm` sharing the same `(ez, exz)` with `ez ∈ (-1, 1)` agree
`μ`-almost everywhere. -/
theorem ae_eq_of_isIntervalForm {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {p p' : ℝ → ℝ} (hp : p ∈ allDesigns) (hp' : p' ∈ allDesigns)
    (hz : ez μ p ∈ Ioo (-1 : ℝ) 1) (hez : ez μ p = ez μ p') (hexz : exz μ p = exz μ p')
    (hform : IsIntervalForm μ p) (hform' : IsIntervalForm μ p') : p =ᵐ[μ] p' := by
  have _ := hμ.isProbabilityMeasure
  have hpR := mem_allDesigns_iff.mp hp
  have hp'R := mem_allDesigns_iff.mp hp'
  have hz' : ez μ p' ∈ Ioo (-1 : ℝ) 1 := hez ▸ hz
  rcases intervalForm_finite_or_extremal hμ hp hz hform with hmin | hmax | ⟨a₁, a₂, ha, hae⟩
  · have hmin' : exz μ p' = exzMin μ (ez μ p') := by rw [← hexz, ← hez, hmin]
    have h1 := (exzMin_le_exz hμ ⟨hz.1.le, hz.2.le⟩ hp rfl).2.mp hmin
    have h2 := (exzMin_le_exz hμ ⟨hz'.1.le, hz'.2.le⟩ hp' rfl).2.mp hmin'
    rw [← hez] at h2
    exact h1.trans h2.symm
  · have hmax' : exz μ p' = exzMax μ (ez μ p') := by rw [← hexz, ← hez, hmax]
    have h1 := (exz_le_exzMax hμ ⟨hz.1.le, hz.2.le⟩ hp rfl).2.mp hmax
    have h2 := (exz_le_exzMax hμ ⟨hz'.1.le, hz'.2.le⟩ hp' rfl).2.mp hmax'
    rw [← hez] at h2
    exact h1.trans h2.symm
  rcases intervalForm_finite_or_extremal hμ hp' hz' hform' with
      hmin' | hmax' | ⟨a₁', a₂', ha', hae'⟩
  · have hmin : exz μ p = exzMin μ (ez μ p) := by rw [hexz, hez, hmin']
    have h1 := (exzMin_le_exz hμ ⟨hz.1.le, hz.2.le⟩ hp rfl).2.mp hmin
    have h2 := (exzMin_le_exz hμ ⟨hz'.1.le, hz'.2.le⟩ hp' rfl).2.mp hmin'
    rw [← hez] at h2
    exact h1.trans h2.symm
  · have hmax : exz μ p = exzMax μ (ez μ p) := by rw [hexz, hez, hmax']
    have h1 := (exz_le_exzMax hμ ⟨hz.1.le, hz.2.le⟩ hp rfl).2.mp hmax
    have h2 := (exz_le_exzMax hμ ⟨hz'.1.le, hz'.2.le⟩ hp' rfl).2.mp hmax'
    rw [← hez] at h2
    exact h1.trans h2.symm
  obtain ⟨b₁, b₂, hc⟩ := exists_canonInterval hpR ha hae
  obtain ⟨b₁', b₂', hc'⟩ := exists_canonInterval hp'R ha' hae'
  rcases eq_or_lt_of_le hc.1 with hb_eq | hb_lt
  · subst hb_eq
    exact ae_eq_of_canonInterval_point hμ hpR hp'R hz hez hexz hc hc'
  rcases eq_or_lt_of_le hc'.1 with hb'_eq | hb'_lt
  · subst hb'_eq
    exact (ae_eq_of_canonInterval_point hμ hp'R hpR hz' hez.symm hexz.symm hc' hc).symm
  have hb1_eq : b₁ = b₁' := le_antisymm
    (not_lt.mp (canonInterval_not_b1_lt hμ hp'R hpR hez.symm hexz.symm hb'_lt hb_lt hc' hc))
    (not_lt.mp (canonInterval_not_b1_lt hμ hpR hp'R hez hexz hb_lt hb'_lt hc hc'))
  subst hb1_eq
  have hb2_eq : b₂ = b₂' := le_antisymm
    (not_lt.mp (canonInterval_not_b2_lt hμ hp'R hpR hez.symm hexz.symm hb'_lt hb_lt hc' hc))
    (not_lt.mp (canonInterval_not_b2_lt hμ hpR hp'R hez hexz hb_lt hb'_lt hc hc'))
  subst hb2_eq
  have hdiff_ae : ∀ᵐ x ∂μ, x ∉ ({b₁, b₂} : Set ℝ) → p' x - p x = 0 := by
    filter_upwards [hc.2.1, hc'.2.1] with x ⟨h1, h0⟩ ⟨h1', h0'⟩ hx
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hx
    rcases lt_trichotomy x b₁ with hx1 | rfl | hx1
    · rw [h0 (Or.inl hx1), h0' (Or.inl hx1), sub_self]
    · exact absurd rfl hx.1
    · rcases lt_trichotomy x b₂ with hx2 | rfl | hx2
      · rw [h1 ⟨hx1, hx2⟩, h1' ⟨hx1, hx2⟩, sub_self]
      · exact absurd rfl hx.2
      · rw [h0 (Or.inr hx2), h0' (Or.inr hx2), sub_self]
  have hsum_eq : ∀ f : ℝ → ℝ, Integrable f μ → (∀ᵐ x ∂μ, x ∉ ({b₁, b₂} : Set ℝ) → f x = 0) →
      ∫ x, f x ∂μ = μ.real {b₁} * f b₁ + μ.real {b₂} * f b₂ := by
    intro f hf hae_f
    have hdisj : Disjoint ({b₁} : Set ℝ) {b₂} := Set.disjoint_singleton.mpr hb_lt.ne
    have hcompl0 : ∫ x in ({b₁, b₂} : Set ℝ)ᶜ, f x ∂μ = 0 :=
      integral_eq_zero_of_ae ((ae_restrict_iff' (by measurability)).mpr hae_f)
    have hs := (integral_add_compl (s := ({b₁, b₂} : Set ℝ)) (by measurability) hf).symm
    rw [hcompl0, add_zero, show ({b₁, b₂} : Set ℝ) = {b₁} ∪ {b₂} from rfl,
      setIntegral_union hdisj (measurableSet_singleton b₂) hf.integrableOn hf.integrableOn,
      integral_singleton_mul, integral_singleton_mul] at hs
    exact hs
  have h1 := hsum_eq (fun x ↦ p' x - p x) ((hp'R.integrable μ).sub (hpR.integrable μ)) hdiff_ae
  have h1_zero : ∫ x, (p' x - p x) ∂μ = 0 := by
    rw [integral_sub (hp'R.integrable μ) (hpR.integrable μ)]
    rw [ez_def, ez_def] at hez; linarith
  have h2 := hsum_eq (fun x ↦ (x - b₁) * (p' x - p x)) (integrable_sub_mul_diff hμ hpR hp'R b₁)
    (hdiff_ae.mono fun x hx hnot ↦ by simp [hx hnot])
  have h2_zero := integral_sub_mul_diff_eq_zero hμ hpR hp'R hez hexz b₁
  rw [h1_zero] at h1
  rw [h2_zero, sub_self, zero_mul, mul_zero, zero_add] at h2
  have hc2 : μ.real {b₂} * (p' b₂ - p b₂) = 0 := by
    have hmul : (b₂ - b₁) * (μ.real {b₂} * (p' b₂ - p b₂)) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hb_lt.ne')
  have hc1 : μ.real {b₁} * (p' b₁ - p b₁) = 0 := by linarith
  have hpt : ∀ t ∈ ({b₁, b₂} : Set ℝ), μ.real {t} * (p' t - p t) = 0 →
      ∀ᵐ x ∂μ, x = t → p x = p' x := by
    intro t _ ht
    rcases mul_eq_zero.mp ht with hm0 | hval0
    · have hmeas0 : μ {t} = 0 := by
        by_contra hne
        exact (ENNReal.toReal_pos hne (measure_ne_top μ {t})).ne' hm0
      have hne_ae : ∀ᵐ x ∂μ, x ≠ t := by
        rw [ae_iff]; convert hmeas0 using 2; ext x; simp
      exact hne_ae.mono fun x hne hxt ↦ absurd hxt hne
    · exact ae_of_all _ fun x hxt ↦ by subst hxt; linarith
  filter_upwards [hdiff_ae, hpt b₁ (mem_insert _ _) hc1,
    hpt b₂ (mem_insert_of_mem _ (mem_singleton _)) hc2] with x hx1 hx2 hx3
  by_cases h1 : x = b₁
  · exact hx2 h1
  · by_cases h2 : x = b₂
    · exact hx3 h2
    · have hnot : x ∉ ({b₁, b₂} : Set ℝ) := by simp [h1, h2]
      linarith [hx1 hnot]

/-- **Appendix B (`\label{app:uniqueness}`, `rev2.tex:2269-2295`)**: any two designs `p, p' ∈
allDesigns` in `IsTwoRootComplForm` sharing the same `(ez, exz)` with `ez ∈ (-1, 1)` agree
`μ`-almost everywhere. -/
theorem ae_eq_of_isTwoRootComplForm {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {p p' : ℝ → ℝ} (hp : p ∈ allDesigns) (hp' : p' ∈ allDesigns)
    (hz : ez μ p ∈ Ioo (-1 : ℝ) 1) (hez : ez μ p = ez μ p') (hexz : exz μ p = exz μ p')
    (hform : IsTwoRootComplForm μ p) (hform' : IsTwoRootComplForm μ p') : p =ᵐ[μ] p' := by
  have _ := hμ.isProbabilityMeasure
  have hpR := mem_allDesigns_iff.mp hp
  have hp'R := mem_allDesigns_iff.mp hp'
  let q : ℝ → ℝ := fun x ↦ 1 - p x
  let q' : ℝ → ℝ := fun x ↦ 1 - p' x
  have hq : q ∈ allDesigns := mem_allDesigns_iff.mpr (isRandomizedTest_iff.mpr
    ⟨measurable_const.sub hpR.measurable,
      fun x ↦ ⟨sub_nonneg.mpr (hpR.le_one x), by linarith [hpR.nonneg x]⟩⟩)
  have hq' : q' ∈ allDesigns := mem_allDesigns_iff.mpr (isRandomizedTest_iff.mpr
    ⟨measurable_const.sub hp'R.measurable,
      fun x ↦ ⟨sub_nonneg.mpr (hp'R.le_one x), by linarith [hp'R.nonneg x]⟩⟩)
  have hq_ez : ez μ q = -ez μ p := ez_one_sub hpR
  have hq'_ez : ez μ q' = -ez μ p' := ez_one_sub hp'R
  have hq_exz : exz μ q = -exz μ p := exz_one_sub hμ hpR
  have hq'_exz : exz μ q' = -exz μ p' := exz_one_sub hμ hp'R
  have hq_hz : ez μ q ∈ Ioo (-1 : ℝ) 1 := by
    rw [hq_ez]; exact ⟨by linarith [hz.2], by linarith [hz.1]⟩
  have hae := ae_eq_of_isIntervalForm hμ hq hq' hq_hz (by rw [hq_ez, hq'_ez, hez])
    (by rw [hq_exz, hq'_exz, hexz]) (isIntervalForm_one_sub_iff.mpr hform)
    (isIntervalForm_one_sub_iff.mpr hform')
  filter_upwards [hae] with x hx
  dsimp [q, q'] at hx
  linarith

end ExtremalFormsAndUniqueness

end Papers.arxiv_2202_12511
