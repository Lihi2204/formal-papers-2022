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

public import Papers.arxiv_2202_12511.MonotoneOptimal

/-!
# Monotone Two-Level Optimal Designs (Theorem 2) and Section 5.3 Discrete Thresholds

Formalization of Theorem 2 (`\label{thm:alt_pmax_pmin_mon}`, `\label{eq:p_opt_mon}`: existence of
an optimal monotone design taking the two-level almost-everywhere form `IsMonotoneTwoLevelAeForm`
under finite third moments) and the Section 5.3 fixed-`x` discrete monotone threshold
characterization and monotonicity lemmas, under standard Lean axioms.

## Source correspondence (`rev2.tex`)

- Theorem 2 (`\label{thm:alt_pmax_pmin_mon}`, `\label{eq:p_opt_mon}`, `1563-1646`):
  `IsMonotoneTwoLevelAeForm`, `isMonotoneTwoLevelAeForm_def`, `isMonotoneTwoLevelAeForm_iff`,
  `IsMonotoneUpperForm.isMonotoneTwoLevelAeForm`, `IsMonotoneLowerForm.isMonotoneTwoLevelAeForm`,
  `monotone_max_sign_flip_claim`, `exists_isOptimalDesign_monotone_twoLevelAeForm`.
- §5.3 (`2073-2105`): `discreteUpperDesign`, `discreteUpperDesign_def`,
  `discreteUpperDesign_apply`, `isMonotoneRandomizedTest_discreteUpperDesign`,
  `isMonotoneUpperForm_discreteUpperDesign`, `discrete_pMaxMon_threshold_mem_range`,
  `discreteUpperDesign_ell_unique`, `discreteUpperDesign_exz_lt_of_eq_threshold`,
  `discreteUpperDesign_exz_le_and_ell_le`, `discreteUpperDesign_params_unique`,
  `discreteUpperDesign_ell_nonunique_at_min_counterexample`,
  `discreteUpperDesign_strict_overlap_counterexample`,
  `discrete_pMaxMon_monotone_threshold_corollary`.
-/

public section

namespace Papers.arxiv_2202_12511

open MeasureTheory ProbabilityTheory Set
open scoped Matrix

section MonotoneTwoLevelOptimal

private lemma integrable_randomized_mul_real_mtl {μ : Measure ℝ} {q f : ℝ → ℝ}
    (hq : IsRandomizedTest q) (hf : Integrable f μ) : Integrable (fun x ↦ q x * f x) μ :=
  hf.norm.mono' (hq.measurable.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (ae_of_all μ fun x ↦ by
      simpa [Real.norm_eq_abs, abs_mul] using mul_le_of_le_one_left
        (abs_nonneg (f x)) (abs_le.mpr ⟨by linarith [hq.nonneg x], hq.le_one x⟩))

private lemma ae_witness_of_pos_mtl {μ : Measure ℝ} {T : Set ℝ} {P : ℝ → Prop}
    (hT : 0 < μ T) (hae : ∀ᵐ x ∂μ, P x) : ∃ x ∈ T, P x := by
  by_contra! hno; exact hT.ne' (measure_mono_null (fun x hx ↦ hno x hx) (ae_iff.mp hae))

private lemma ae_zero_mul_of_max_mtl {μ : Measure ℝ} {f p q : ℝ → ℝ}
    (hf : Integrable f μ) (hp : IsRandomizedTest p) (hq : q ∈ monotoneDesigns)
    (hnn : ∀ᵐ x ∂μ, 0 ≤ (q x - p x) * f x)
    (hmax : ∀ r ∈ monotoneDesigns, ∫ x, r x * f x ∂μ ≤ ∫ x, p x * f x ∂μ) :
    ∀ᵐ x ∂μ, (q x - p x) * f x = 0 := by
  have hqi := integrable_randomized_mul_real_mtl (mem_monotoneDesigns_iff.mp hq).isRandomizedTest hf
  have hpi := integrable_randomized_mul_real_mtl hp hf
  have hrew : (fun x ↦ (q x - p x) * f x) = fun x ↦ q x * f x - p x * f x :=
    funext fun _ ↦ by ring
  exact (integral_eq_zero_iff_of_nonneg_ae hnn (hrew ▸ hqi.sub hpi)).mp (le_antisymm
    (by rw [hrew, integral_sub hqi hpi]; linarith [hmax q hq]) (integral_nonneg_of_ae hnn))

private lemma integral_sub_mul_diff_mtl {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {p q : ℝ → ℝ} (hp : IsRandomizedTest p) (hq : IsRandomizedTest q) (t : ℝ)
    (hint : ∫ x, (p x - q x) ∂μ = 0) :
    Integrable (fun x ↦ (x - t) * (p x - q x)) μ ∧
      ∫ x, (x - t) * (p x - q x) ∂μ = (exz μ p - exz μ q) / 2 := by
  have _ := hμ.isProbabilityMeasure
  have h1 : Integrable (fun x ↦ x * p x - x * q x) μ :=
    (exz_integrable hμ hp).sub (exz_integrable hμ hq)
  have h2 : Integrable (fun x ↦ t * (p x - q x)) μ :=
    ((hp.integrable μ).sub (hq.integrable μ)).const_mul t
  have hr : (fun x ↦ (x - t) * (p x - q x)) = fun x ↦ (x * p x - x * q x) - t * (p x - q x) :=
    funext fun _ ↦ by ring
  refine ⟨hr ▸ h1.sub h2, ?_⟩
  rw [hr, integral_sub h1 h2, integral_const_mul, hint, mul_zero, sub_zero,
    integral_sub (exz_integrable hμ hp) (exz_integrable hμ hq),
    exz_eq_two_mul_integral hμ, exz_eq_two_mul_integral hμ]
  ring

private lemma exz_eq_max_of_ge_mtl {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ) {zBar : ℝ}
    (hz : zBar ∈ Icc (-1 : ℝ) 1) {p : ℝ → ℝ} (hpR : IsRandomizedTest p) (hpz : ez μ p = zBar)
    (t : ℝ) (hle : ∀ᵐ x ∂μ, t ≤ x) (h1 : ∀ᵐ x ∂μ, t < x → p x = 1) :
    exzMax μ zBar ≤ exz μ p := by
  have _ := hμ.isProbabilityMeasure; have hqR := genRdd_isRandomizedTest μ zBar
  obtain ⟨_, hv⟩ := integral_sub_mul_diff_mtl hμ hpR hqR t (by
    rw [integral_sub (hpR.integrable μ) (hqR.integrable μ)]
    have h2 := ez_genRdd μ hz; rw [ez_def] at hpz h2; linarith)
  have hnn : ∀ᵐ x ∂μ, 0 ≤ (x - t) * (p x - genRdd μ zBar x) := (hle.and h1).mono fun x ⟨htx, hx⟩ ↦
    (eq_or_lt_of_le htx).elim (fun h ↦ by simp [h]) fun h ↦
      by rw [hx h]; exact mul_nonneg (sub_nonneg.mpr htx) (sub_nonneg.mpr (hqR.le_one x))
  rw [← exzMax_def] at hv; linarith [hv, integral_nonneg_of_ae hnn]

private lemma gnp_monotone_setup_mtl {μ : Measure ℝ} {m : ℕ}
    {h : Fin m → ℝ → ℝ} {g : ℝ → ℝ} (hh : ∀ i, Integrable (h i) μ) (hg : Integrable g μ) :
    (∀ φ ∈ monotoneDesigns, IsRandomizedTest φ) ∧ IsClosed (momentGraph μ monotoneDesigns h g) ∧
      Convex ℝ (momentGraph μ monotoneDesigns h g) :=
  let hF : ∀ φ ∈ monotoneDesigns, IsRandomizedTest φ :=
    fun _ hφ ↦ (mem_monotoneDesigns_iff.mp hφ).isRandomizedTest
  ⟨hF, monotoneDesigns_def ▸ isClosed_momentGraph_isMonotoneRandomizedTest hh hg,
    convex_momentGraph_of_convex hF convex_monotoneDesigns hh hg⟩

/-- Monotone two-level almost-everywhere form: `0 ≤ ℓ ≤ u ≤ 1` and `t : ℝ` such that `p x = ℓ`
for `x < t` and `p x = u` for `t < x` (`μ`-almost everywhere). -/
def IsMonotoneTwoLevelAeForm (μ : Measure ℝ) (p : ℝ → ℝ) : Prop :=
  ∃ ℓ u : ℝ, 0 ≤ ℓ ∧ ℓ ≤ u ∧ u ≤ 1 ∧ ∃ t : ℝ, ∀ᵐ x ∂μ, (x < t → p x = ℓ) ∧ (t < x → p x = u)

theorem isMonotoneTwoLevelAeForm_def (μ : Measure ℝ) (p : ℝ → ℝ) :
    IsMonotoneTwoLevelAeForm μ p = (∃ ℓ u : ℝ, 0 ≤ ℓ ∧ ℓ ≤ u ∧ u ≤ 1 ∧ ∃ t : ℝ,
      ∀ᵐ x ∂μ, (x < t → p x = ℓ) ∧ (t < x → p x = u)) := by rfl

@[simp, grind =]
theorem isMonotoneTwoLevelAeForm_iff {μ : Measure ℝ} {p : ℝ → ℝ} :
    IsMonotoneTwoLevelAeForm μ p ↔ ∃ ℓ u : ℝ, 0 ≤ ℓ ∧ ℓ ≤ u ∧ u ≤ 1 ∧ ∃ t : ℝ,
      ∀ᵐ x ∂μ, (x < t → p x = ℓ) ∧ (t < x → p x = u) := by rfl

theorem IsMonotoneUpperForm.isMonotoneTwoLevelAeForm {μ : Measure ℝ} {p : ℝ → ℝ}
    (hp : IsMonotoneUpperForm μ p) : IsMonotoneTwoLevelAeForm μ p := by
  obtain ⟨ℓ, hℓ, t, hae⟩ := isMonotoneUpperForm_iff.mp hp; cases t using EReal.rec with
  | bot => exact ⟨1, 1, zero_le_one, le_rfl, le_rfl, 0, hae.mono fun _ h ↦
      ⟨fun _ ↦ h.2 (EReal.bot_lt_coe _), fun _ ↦ h.2 (EReal.bot_lt_coe _)⟩⟩
  | top => exact ⟨ℓ, ℓ, hℓ.1, le_rfl, hℓ.2, 0, hae.mono fun _ h ↦
      ⟨fun _ ↦ h.1 (EReal.coe_lt_top _), fun _ ↦ h.1 (EReal.coe_lt_top _)⟩⟩
  | coe r => exact ⟨ℓ, 1, hℓ.1, hℓ.2, le_rfl, r, hae.mono fun _ h ↦
      ⟨fun x ↦ h.1 (EReal.coe_lt_coe_iff.mpr x), fun x ↦ h.2 (EReal.coe_lt_coe_iff.mpr x)⟩⟩

theorem IsMonotoneLowerForm.isMonotoneTwoLevelAeForm {μ : Measure ℝ} {p : ℝ → ℝ}
    (hp : IsMonotoneLowerForm μ p) : IsMonotoneTwoLevelAeForm μ p := by
  obtain ⟨u, hu, s, hae⟩ := isMonotoneLowerForm_iff.mp hp; cases s using EReal.rec with
  | bot => exact ⟨u, u, hu.1, le_rfl, hu.2, 0, hae.mono fun _ h ↦
      ⟨fun _ ↦ h.2 (EReal.bot_lt_coe _), fun _ ↦ h.2 (EReal.bot_lt_coe _)⟩⟩
  | top => exact ⟨0, 0, le_rfl, le_rfl, zero_le_one, 0, hae.mono fun _ h ↦
      ⟨fun _ ↦ h.1 (EReal.coe_lt_top _), fun _ ↦ h.1 (EReal.coe_lt_top _)⟩⟩
  | coe r => exact ⟨0, u, le_rfl, hu.1, hu.2, r, hae.mono fun _ h ↦
      ⟨fun x ↦ h.1 (EReal.coe_lt_coe_iff.mpr x), fun x ↦ h.2 (EReal.coe_lt_coe_iff.mpr x)⟩⟩

private lemma ae_eq_const_on_of_sign {μ : Measure ℝ} {f p : ℝ → ℝ}
    (hf : Integrable f μ) (hp : p ∈ monotoneDesigns) {a : ℝ} {S : Set ℝ}
    [DecidablePred (· ∈ S)] (hS : MeasurableSet S)
    (hmono_lo : Monotone fun x ↦ if x ∈ S then min (p x) (p a) else p x)
    (hmono_hi : Monotone fun x ↦ if x ∈ S then max (p x) (p a) else p x)
    (hsign : ∀ᵐ x ∂μ, x ∈ S → (x < a → 0 ≤ f x) ∧ (a < x → f x ≤ 0))
    (hmax : ∀ r ∈ monotoneDesigns, ∫ x, r x * f x ∂μ ≤ ∫ x, p x * f x ∂μ) :
    ∀ᵐ x ∂μ, x ∈ S → f x ≠ 0 → p x = p a := by
  have hpM := mem_monotoneDesigns_iff.mp hp; have hpR := hpM.isRandomizedTest
  have mk {g : ℝ → ℝ} (hgm : Measurable g) (hg0 : ∀ x, g x ∈ Icc 0 1)
      (hm : Monotone fun x ↦ if x ∈ S then g x else p x)
      (hs : ∀ᵐ x ∂μ, 0 ≤ ((if x ∈ S then g x else p x) - p x) * f x) :=
    ae_zero_mul_of_max_mtl hf hpR (mem_monotoneDesigns_iff.mpr (isMonotoneRandomizedTest_iff.mpr
      ⟨isRandomizedTest_iff.mpr ⟨hgm.ite hS hpR.measurable,
        fun x ↦ by split_ifs; exacts [hg0 x, hpR.mem_Icc x]⟩, hm⟩)) hs hmax
  have hlo := mk (hpR.measurable.min measurable_const)
    (fun x ↦ ⟨le_min (hpR.nonneg x) (hpR.nonneg a), (min_le_left _ _).trans (hpR.le_one x)⟩)
    hmono_lo (hsign.mono fun x hx ↦ by
      split_ifs with hxS
      · exact (le_or_gt x a).elim (fun h ↦ by simp [min_eq_left (hpM.monotone h)]) fun h ↦ by
          rw [min_eq_right (hpM.monotone h.le)]
          exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hpM.monotone h.le)) ((hx hxS).2 h)
      · simp)
  have hhi := mk (hpR.measurable.max measurable_const)
    (fun x ↦ ⟨(hpR.nonneg x).trans (le_max_left _ _), max_le (hpR.le_one x) (hpR.le_one a)⟩)
    hmono_hi (hsign.mono fun x hx ↦ by
      split_ifs with hxS
      · exact (lt_or_ge x a).elim
          (fun h ↦ by
            rw [max_eq_right (hpM.monotone h.le)]
            exact mul_nonneg (sub_nonneg.mpr (hpM.monotone h.le)) ((hx hxS).1 h))
          fun h ↦ by simp [max_eq_left (hpM.monotone h)]
      · simp)
  filter_upwards [hlo, hhi] with x hxlo hxhi hxS hfx
  have hxS' : S.Mem x := hxS; simp only [hxS', ↓reduceIte] at hxlo hxhi
  rcases lt_trichotomy x a with h | rfl | h
  · rw [max_eq_right (hpM.monotone h.le)] at hxhi
    linarith [(mul_eq_zero.mp hxhi).resolve_right hfx]
  · rfl
  · rw [min_eq_right (hpM.monotone h.le)] at hxlo
    linarith [(mul_eq_zero.mp hxlo).resolve_right hfx]

/-- Claim in proof of Theorem 2: if `f` changes sign from positive to negative across `a`, any
monotone maximizer of `∫ q x * f x ∂μ` is `μ`-a.e. constant `p a`. -/
theorem monotone_max_sign_flip_claim {μ : Measure ℝ} {f p : ℝ → ℝ}
    (hf : Integrable f μ) (hp : p ∈ monotoneDesigns) (a : ℝ)
    (hsign : ∀ᵐ x ∂μ, (x < a → 0 < f x) ∧ (a < x → f x < 0))
    (hmax : ∀ q ∈ monotoneDesigns, ∫ x, q x * f x ∂μ ≤ ∫ x, p x * f x ∂μ) :
    p =ᵐ[μ] fun _ ↦ p a := by
  classical
  have hpM := mem_monotoneDesigns_iff.mp hp
  have hae := ae_eq_const_on_of_sign hf hp MeasurableSet.univ
    (by simp only [mem_univ, ↓reduceIte]; exact fun _ _ h ↦ min_le_min (hpM.monotone h) le_rfl)
    (by simp only [mem_univ, ↓reduceIte]; exact fun _ _ h ↦ max_le_max (hpM.monotone h) le_rfl)
    (hsign.mono fun _ h _ ↦ ⟨fun hx ↦ (h.1 hx).le, fun hx ↦ (h.2 hx).le⟩) hmax
  filter_upwards [hsign, hae] with x hx hfx
  rcases lt_trichotomy x a with h | rfl | h
  exacts [hfx (mem_univ x) (hx.1 h).ne', rfl, hfx (mem_univ x) (hx.2 h).ne]

private lemma cubic_factor (b₂ b₁ b₀ : ℝ) :
    (∃ a₁ : ℝ, ∀ x : ℝ, (x < a₁ → 0 < -(x ^ 3 + b₂ * x ^ 2 + b₁ * x + b₀)) ∧
      (a₁ < x → -(x ^ 3 + b₂ * x ^ 2 + b₁ * x + b₀) < 0)) ∨
    (∃ b₁' b₂' b₃' : ℝ, b₁' ≤ b₂' ∧ b₂' ≤ b₃' ∧ ∀ x : ℝ,
      -(x ^ 3 + b₂ * x ^ 2 + b₁ * x + b₀) = -(x - b₁') * (x - b₂') * (x - b₃')) := by
  let P (x : ℝ) := x ^ 3 + b₂ * x ^ 2 + b₁ * x + b₀; let R := 1 + |b₂| + |b₁| + |b₀|
  have hR_eq : |b₂| + |b₁| + |b₀| = R - 1 := by dsimp [R]; ring
  have hR : 1 ≤ R := by linarith [abs_nonneg b₂, abs_nonneg b₁, abs_nonneg b₀]
  have hbd : |b₂| * R ^ 2 + |b₁| * R + |b₀| ≤ (R - 1) * R ^ 2 := by
    have hR2 : 1 ≤ R ^ 2 := by nlinarith
    have h1 : |b₁| * R ≤ |b₁| * R ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg b₁)
    have h0 : |b₀| ≤ |b₀| * R ^ 2 := le_mul_of_one_le_right (abs_nonneg b₀) hR2
    nlinarith
  have hPR : 0 ≤ P R := by
    dsimp [P]
    nlinarith [neg_abs_le b₂, neg_abs_le b₁, neg_abs_le b₀, hR, sq_nonneg R]
  have hPnR : P (-R) ≤ 0 := by
    dsimp [P]
    nlinarith [le_abs_self b₂, neg_abs_le b₁, le_abs_self b₀, hR, sq_nonneg R]
  obtain ⟨a₁, -, ha₁⟩ := intermediate_value_Icc (by linarith : -R ≤ R)
    (by dsimp [P]; fun_prop : Continuous P).continuousOn (⟨hPnR, hPR⟩ : (0 : ℝ) ∈ Icc _ _)
  let c₁ := b₂ + a₁; let c₀ := b₁ + a₁ * c₁; let D := c₁ ^ 2 - 4 * c₀
  have hP_fac (x : ℝ) : P x = (x - a₁) * (x ^ 2 + c₁ * x + c₀) := by
    dsimp [P, c₁, c₀] at ha₁ ⊢; linear_combination ha₁
  rcases lt_or_ge D 0 with hD | hD
  · refine Or.inl ⟨a₁, fun x ↦ ?_⟩
    have hq : 0 < x ^ 2 + c₁ * x + c₀ := by linarith [sq_nonneg (x + c₁ / 2),
      show x ^ 2 + c₁ * x + c₀ = (x + c₁ / 2) ^ 2 + (-D / 4) by dsimp [D]; ring]
    exact ⟨fun h ↦ by change 0 < -P x; rw [hP_fac x, ← neg_mul]; exact mul_pos (by linarith) hq,
      fun h ↦ by change -P x < 0; rw [hP_fac x]; exact neg_lt_zero.mpr (mul_pos (by linarith) hq)⟩
  · let r₁ := (-c₁ - Real.sqrt D) / 2; let r₂ := (-c₁ + Real.sqrt D) / 2
    have hr12 : r₁ ≤ r₂ := by dsimp [r₁, r₂]; linarith [Real.sqrt_nonneg D]
    have hrew (x : ℝ) : -P x = -(x - a₁) * (x - r₁) * (x - r₂) := by
      rw [hP_fac x, show x ^ 2 + c₁ * x + c₀ = (x - r₁) * (x - r₂) by
        dsimp [r₁, r₂]; have hsq := Real.sq_sqrt hD; ring_nf; rw [hsq]; dsimp [D]; ring]; ring
    exact (le_total a₁ r₁).elim (fun h1 ↦ Or.inr ⟨a₁, r₁, r₂, h1, hr12, hrew⟩) fun h1 ↦
      (le_total a₁ r₂).elim (fun h2 ↦ Or.inr ⟨r₁, a₁, r₂, h1, h2, fun x ↦ by rw [hrew x]; ring⟩)
        fun h2 ↦ Or.inr ⟨r₁, r₂, a₁, hr12, h2, fun x ↦ by rw [hrew x]; ring⟩

private lemma monotone_ite_Iio_Ioi {p : ℝ → ℝ} (hp : Monotone p) {a t b : ℝ}
    (ha : a ≤ t) (hb : t ≤ b) :
    (Monotone fun x ↦ if x ∈ Iio t then min (p x) (p a) else p x) ∧
      (Monotone fun x ↦ if x ∈ Iio t then max (p x) (p a) else p x) ∧
      (Monotone fun x ↦ if x ∈ Ioi t then min (p x) (p b) else p x) ∧
      (Monotone fun x ↦ if x ∈ Ioi t then max (p x) (p b) else p x) := by
  refine ⟨fun x y h ↦ ?_, fun x y h ↦ ?_, fun x y h ↦ ?_, fun x y h ↦ ?_⟩ <;> dsimp <;>
    split_ifs with hx hy hy <;> first
    | exact min_le_min (hp h) le_rfl | exact max_le_max (hp h) le_rfl
    | exact (min_le_left _ _).trans (hp h) | exact (hp h).trans (le_max_left _ _)
    | exact absurd (h.trans_lt hy) hx | exact absurd (hx.trans_le h) hy | exact hp h
    | exact max_le (hp h) (hp (ha.trans (not_lt.mp hy)))
    | exact le_min (hp h) (hp ((not_lt.mp hx).trans hb))

private lemma isMonotoneTwoLevelAeForm_of_max_cubic {μ : Measure ℝ}
    {p : ℝ → ℝ} (hp : p ∈ monotoneDesigns) (b₂ b₁ b₀ : ℝ)
    (hint : Integrable (fun x : ℝ ↦ -(x ^ 3 + b₂ * x ^ 2 + b₁ * x + b₀)) μ)
    (hmax : ∀ q ∈ monotoneDesigns,
      ∫ x, q x * (-(x ^ 3 + b₂ * x ^ 2 + b₁ * x + b₀)) ∂μ ≤
        ∫ x, p x * (-(x ^ 3 + b₂ * x ^ 2 + b₁ * x + b₀)) ∂μ) :
    IsMonotoneTwoLevelAeForm μ p := by
  classical
  have hpM := mem_monotoneDesigns_iff.mp hp; have hpR := hpM.isRandomizedTest
  let f : ℝ → ℝ := fun x ↦ -(x ^ 3 + b₂ * x ^ 2 + b₁ * x + b₀)
  have hconst_of {a : ℝ} (hs : ∀ x, (x < a → 0 < f x) ∧ (a < x → f x < 0)) :
      IsMonotoneTwoLevelAeForm μ p := ⟨p a, p a, hpR.nonneg a, le_rfl, hpR.le_one a, 0,
    (monotone_max_sign_flip_claim hint hp a (ae_of_all μ hs) hmax).mono fun _ h ↦
      ⟨fun _ ↦ h, fun _ ↦ h⟩⟩
  have hdouble (a b : ℝ) (hfac_ab : ∀ x, f x = -(x - a) * (x - b) ^ 2) :
      IsMonotoneTwoLevelAeForm μ p := by
    have hae := ae_eq_const_on_of_sign (a := a) hint hp MeasurableSet.univ
      (by simp only [mem_univ, ↓reduceIte]; exact fun _ _ h ↦ min_le_min (hpM.monotone h) le_rfl)
      (by simp only [mem_univ, ↓reduceIte]; exact fun _ _ h ↦ max_le_max (hpM.monotone h) le_rfl)
      (ae_of_all μ fun x _ ↦ by
        change (x < a → 0 ≤ f x) ∧ (a < x → f x ≤ 0); rw [hfac_ab x]
        exact ⟨fun _ ↦ by nlinarith [sq_nonneg (x - b)],
          fun _ ↦ by nlinarith [sq_nonneg (x - b)]⟩) hmax
    have hae_ne : ∀ᵐ x ∂μ, x ≠ b → p x = p a := hae.mono fun x hx hne ↦
      (eq_or_ne x a).elim (fun h ↦ h ▸ rfl) fun h1 ↦ hx (mem_univ x) (by
        change f x ≠ 0; rw [hfac_ab x]
        exact mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr h1))
          (pow_ne_zero 2 (sub_ne_zero.mpr hne)))
    have hcb (hpb : p b = p a) : IsMonotoneTwoLevelAeForm μ p :=
      ⟨p a, p a, hpR.nonneg a, le_rfl, hpR.le_one a, 0, hae_ne.mono fun x hne ↦
        (eq_or_ne x b).elim (fun h ↦ ⟨fun _ ↦ h ▸ hpb, fun _ ↦ h ▸ hpb⟩)
          fun h ↦ ⟨fun _ ↦ hne h, fun _ ↦ hne h⟩⟩
    rcases lt_trichotomy b a with hba | rfl | hab
    · by_cases h0 : μ (Iio b) = 0
      · exact ⟨0, p a, le_rfl, hpR.nonneg a, hpR.le_one a, b, ((ae_iff.mpr (by
          simp only [not_le]; exact h0) : ∀ᵐ x ∂μ, b ≤ x).and hae_ne).mono fun _ ⟨h1, h2⟩ ↦
            ⟨fun hlt ↦ absurd hlt h1.not_gt, fun hgt ↦ h2 hgt.ne'⟩⟩
      · obtain ⟨x₀, hx₀, hx₀_eq⟩ := ae_witness_of_pos_mtl (pos_iff_ne_zero.mpr h0) hae_ne
        exact hcb (le_antisymm (hpM.monotone hba.le)
          (hx₀_eq (mem_Iio.mp hx₀).ne ▸ hpM.monotone (mem_Iio.mp hx₀).le))
    · exact hconst_of fun x ↦ by rw [hfac_ab x]; exact ⟨fun h ↦ by
        nlinarith [sq_pos_of_neg (sub_neg.mpr h)],
        fun h ↦ by nlinarith [sq_pos_of_pos (sub_pos.mpr h)]⟩
    · by_cases h0 : μ (Ioi b) = 0
      · exact ⟨p a, 1, hpR.nonneg a, hpR.le_one a, le_rfl, b, ((ae_iff.mpr (by
          simp only [not_le]; exact h0) : ∀ᵐ x ∂μ, x ≤ b).and hae_ne).mono fun _ ⟨h1, h2⟩ ↦
            ⟨fun hlt ↦ h2 hlt.ne, fun hgt ↦ absurd hgt h1.not_gt⟩⟩
      · obtain ⟨x₀, hx₀, hx₀_eq⟩ := ae_witness_of_pos_mtl (pos_iff_ne_zero.mpr h0) hae_ne
        exact hcb (le_antisymm (hx₀_eq (mem_Ioi.mp hx₀).ne' ▸ hpM.monotone (mem_Ioi.mp hx₀).le)
          (hpM.monotone hab.le))
  rcases cubic_factor b₂ b₁ b₀ with ⟨a₁, ha₁⟩ | ⟨r₁, r₂, r₃, hr12, hr23, hfac⟩
  · exact hconst_of ha₁
  · rcases eq_or_lt_of_le hr12 with rfl | hlt12
    · exact hdouble r₃ r₁ fun x ↦ by dsimp [f]; rw [hfac x]; ring
    rcases eq_or_lt_of_le hr23 with rfl | hlt23
    · exact hdouble r₁ r₂ fun x ↦ by dsimp [f]; rw [hfac x]; ring
    obtain ⟨hm1, hm2, hm3, hm4⟩ := monotone_ite_Iio_Ioi hpM.monotone hlt12.le hlt23.le
    have h_below : ∀ᵐ x ∂μ, x < r₂ → p x = p r₁ := (ae_eq_const_on_of_sign (a := r₁)
      (S := Iio r₂) hint hp measurableSet_Iio hm1 hm2 (ae_of_all μ fun x hx2 ↦ by
        have h23 : 0 ≤ (x - r₂) * (x - r₃) := mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (mem_Iio.mp hx2).le) (sub_nonpos.mpr ((mem_Iio.mp hx2).trans hlt23).le)
        change (x < r₁ → 0 ≤ f x) ∧ (r₁ < x → f x ≤ 0); dsimp [f]; rw [hfac x]
        exact ⟨fun h1 ↦ by nlinarith [sub_neg.mpr h1],
          fun h1 ↦ by nlinarith [sub_pos.mpr h1]⟩) hmax).mono fun x h1 hx2 ↦
      (eq_or_ne x r₁).elim (fun h ↦ h ▸ rfl) fun hne ↦ h1 (mem_Iio.mpr hx2) (by
        rw [hfac x]; exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hne))
          (sub_ne_zero.mpr hx2.ne)) (sub_ne_zero.mpr (hx2.trans hlt23).ne))
    have h_above : ∀ᵐ x ∂μ, r₂ < x → p x = p r₃ := (ae_eq_const_on_of_sign (a := r₃)
      (S := Ioi r₂) hint hp measurableSet_Ioi hm3 hm4 (ae_of_all μ fun x hx2 ↦ by
        have h12 : 0 ≤ (x - r₁) * (x - r₂) := mul_nonneg
          (sub_nonneg.mpr (hlt12.trans (mem_Ioi.mp hx2)).le) (sub_nonneg.mpr (mem_Ioi.mp hx2).le)
        change (x < r₃ → 0 ≤ f x) ∧ (r₃ < x → f x ≤ 0); dsimp [f]; rw [hfac x]
        exact ⟨fun h3 ↦ by nlinarith [sub_neg.mpr h3],
          fun h3 ↦ by nlinarith [sub_pos.mpr h3]⟩) hmax).mono fun x h2 hx2 ↦
      (eq_or_ne x r₃).elim (fun h ↦ h ▸ rfl) fun hne ↦ h2 (mem_Ioi.mpr hx2) (by
        rw [hfac x]; exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr
          (sub_ne_zero.mpr (hlt12.trans hx2).ne')) (sub_ne_zero.mpr hx2.ne'))
          (sub_ne_zero.mpr hne))
    exact ⟨p r₁, p r₃, hpR.nonneg r₁, hpM.monotone (hlt12.trans hlt23).le, hpR.le_one r₃, r₂,
      h_below.and h_above⟩

/-- **Theorem 2**: assuming `IsCenteredFiniteVar μ` and `Integrable (fun x ↦ |x| ^ 3) μ`, for
every `(zBar, xzBar) ∈ feasibleInputSpace μ` and continuous `Ψ : Matrix (Fin 4) (Fin 4) ℝ → ℝ`,
there exists an optimal monotone design `pOpt ∈ monotoneDesigns` of the two-level a.e. form
`IsMonotoneTwoLevelAeForm μ pOpt`. -/
theorem exists_isOptimalDesign_monotone_twoLevelAeForm {μ : Measure ℝ}
    (hμ : IsCenteredFiniteVar μ) (h3 : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    {zBar xzBar : ℝ} (hq : (zBar, xzBar) ∈ feasibleInputSpace μ)
    {Ψ : Matrix (Fin 4) (Fin 4) ℝ → ℝ} (hΨ : Continuous Ψ) :
    ∃ pOpt ∈ monotoneDesigns,
      IsOptimalDesign μ monotoneDesigns Ψ zBar xzBar pOpt ∧ IsMonotoneTwoLevelAeForm μ pOpt := by
  have _ := hμ.isProbabilityMeasure
  have hobj_cont : Continuous (fun a ↦ Ψ (infoMatrixFromMoments μ zBar xzBar a)) := hΨ.comp
    (continuous_matrix fun i j ↦ by
      simp only [infoMatrixFromMoments_apply]; split_ifs <;> fun_prop)
  obtain ⟨aOpt, haOpt_mem, haOpt_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨IMonMin μ zBar xzBar, left_mem_Icc.mpr (IMonMin_le_IMonMax hμ hq)⟩ hobj_cont.continuousOn
  have hopt_of_eq (p : ℝ → ℝ) (hp : IsFeasibleFor μ monotoneDesigns zBar xzBar p)
      (hpa : ex2z μ p = aOpt) : IsOptimalDesign μ monotoneDesigns Ψ zBar xzBar p :=
    isOptimalDesign_iff.mpr ⟨hp, fun q hqf ↦ by
      rw [infoMatrix_eq_infoMatrixFromMoments μ q, infoMatrix_eq_infoMatrixFromMoments μ p,
        hqf.ez_eq, hqf.exz_eq, hp.ez_eq, hp.exz_eq, hpa]
      exact haOpt_max (by rw [← attainableX2Z_monotoneDesigns_eq_Icc hμ hq]
                          exact mem_attainableX2Z_iff.mpr ⟨q, hqf, rfl⟩)⟩
  rcases eq_or_lt_of_le haOpt_mem.1 with ha_min | ha_gt
  · exact ⟨pMinMon μ zBar xzBar, (pMinMon_isFeasibleFor hμ hq).mem,
      hopt_of_eq _ (pMinMon_isFeasibleFor hμ hq) (by rw [← IMonMin_def, ha_min]),
      (pMinMon_isMonotoneLowerForm hμ hq).isMonotoneTwoLevelAeForm⟩
  rcases eq_or_lt_of_le haOpt_mem.2 with ha_max | ha_lt
  · exact ⟨pMaxMon μ zBar xzBar, (pMaxMon_isFeasibleFor hμ hq).mem,
      hopt_of_eq _ (pMaxMon_isFeasibleFor hμ hq) (by rw [← IMonMax_def, ha_max]),
      (pMaxMon_isMonotoneUpperForm hμ hq).isMonotoneTwoLevelAeForm⟩
  have hq' := hq; rw [mem_feasibleInputSpace_iff] at hq; rcases hq with ⟨hz1, hz2, hxz0, hxz_max⟩
  have hmin_lt_max := ha_gt.trans ha_lt
  have hxz_pos : 0 < xzBar := lt_of_le_of_ne hxz0 fun h0 ↦ hmin_lt_max.ne (by
    rw [IMonMin_def, IMonMax_def, ← h0, ex2z_ae_eq (pMinMon_ae_eq_const_of_xz_zero hμ ⟨hz1, hz2⟩),
      ex2z_ae_eq (pMaxMon_ae_eq_const_of_xz_zero hμ ⟨hz1, hz2⟩)])
  have hxz_lt : xzBar < exzMax μ zBar := lt_of_le_of_ne hxz_max fun htop ↦ hmin_lt_max.ne (by
    rw [IMonMin_def, IMonMax_def, htop, ex2z_ae_eq (pMinMon_ae_eq_genRdd_of_xz_eq_max hμ
      ⟨hz1, hz2⟩), ex2z_ae_eq (pMaxMon_ae_eq_genRdd_of_xz_eq_max hμ ⟨hz1, hz2⟩)])
  let h : Fin 3 → ℝ → ℝ := ![fun _ ↦ 1, id, fun x ↦ x ^ 2]; let g : ℝ → ℝ := fun x ↦ -(x ^ 3)
  have hh : ∀ j : Fin 3, Integrable (h j) μ :=
    fun j ↦ by fin_cases j <;> [exact integrable_const 1; exact hμ.integrable_id;
      exact hμ.integrable_sq]
  have hg : Integrable g μ := (integrable_pow_of_integrable_abs_pow h3).neg
  obtain ⟨hF, hclosed, hconv⟩ := gnp_monotone_setup_mtl hh hg
  obtain ⟨pOpt, hpOpt_mem, k, hpOpt_c, hpOpt_max⟩ := generalizedNeymanPearson_exists hF hh hg
    hclosed hconv (phi2_mem_interior_momentImage_monotone hμ ⟨hz1, hz2⟩ ⟨hxz_pos, hxz_lt⟩
      (pMinMon_isFeasibleFor hμ hq') (pMaxMon_isFeasibleFor hμ hq')
      ⟨by rw [← IMonMin_def]; exact ha_gt, by rw [← IMonMax_def]; exact ha_lt⟩)
  have hpOpt_mom : ez μ pOpt = zBar ∧ exz μ pOpt = xzBar ∧ ex2z μ pOpt = aOpt := by
    change momentVec μ ![fun _ : ℝ ↦ (1 : ℝ), fun x : ℝ ↦ x, fun x : ℝ ↦ x ^ 2] pOpt =
      phi2Homeo μ (zBar, xzBar, aOpt) at hpOpt_c
    rw [← phi2Homeo_moments] at hpOpt_c; have heq := (phi2Homeo μ).injective hpOpt_c
    exact ⟨congrArg Prod.fst heq, congrArg (fun u ↦ u.2.1) heq, congrArg (fun u ↦ u.2.2) heq⟩
  have hint_w : Integrable (fun x : ℝ ↦ -(x ^ 3 + k 2 * x ^ 2 + k 1 * x + k 0)) μ :=
    (show (fun x : ℝ ↦ -(x ^ 3 + k 2 * x ^ 2 + k 1 * x + k 0)) = fun x ↦
      g x - (k 2 * x ^ 2 + k 1 * x + k 0) by ext x; dsimp [g]; ring) ▸
      hg.sub (((hμ.integrable_sq.const_mul (k 2)).add (hμ.integrable_id.const_mul (k 1))).add
        (integrable_const (k 0)))
  exact ⟨pOpt, hpOpt_mem, hopt_of_eq pOpt (isFeasibleFor_iff.mpr ⟨hpOpt_mem, hpOpt_mom.1,
    hpOpt_mom.2.1⟩) hpOpt_mom.2.2, isMonotoneTwoLevelAeForm_of_max_cubic hpOpt_mem (k 2) (k 1)
    (k 0) hint_w fun q hq ↦ by
      simp_rw [show ∀ x, -(x ^ 3 + k 2 * x ^ 2 + k 1 * x + k 0) = g x - ∑ i : Fin 3, k i * h i x
        by intro x; dsimp [g, h]; rw [Fin.sum_univ_three]; dsimp; ring]
      exact hpOpt_max q hq⟩

end MonotoneTwoLevelOptimal

/-! ### Section 5.3: Finite Discrete Monotone Characterization -/

section DiscreteMonotoneCharacterization

/-- Discrete upper-form design `ℓ` for `x < t`, `ε` at `x = t`, and `1` for `t < x`. -/
noncomputable def discreteUpperDesign (ℓ ε t : ℝ) : ℝ → ℝ := fun r ↦
  @ite ℝ (r < t) (Classical.propDecidable _) ℓ (@ite ℝ (r = t) (Classical.propDecidable _) ε 1)

theorem discreteUpperDesign_def (ℓ ε t : ℝ) : discreteUpperDesign ℓ ε t = fun r ↦
    @ite ℝ (r < t) (Classical.propDecidable _) ℓ
      (@ite ℝ (r = t) (Classical.propDecidable _) ε 1) := by rfl

@[simp, grind =]
theorem discreteUpperDesign_apply (ℓ ε t r : ℝ) : discreteUpperDesign ℓ ε t r =
    @ite ℝ (r < t) (Classical.propDecidable _) ℓ
      (@ite ℝ (r = t) (Classical.propDecidable _) ε 1) := by rfl

private lemma discreteUpperDesign_of_lt {ℓ ε t r : ℝ} (h : r < t) :
    discreteUpperDesign ℓ ε t r = ℓ :=
  (discreteUpperDesign_apply ℓ ε t r).trans (ite_eq_left_iff.mpr fun hn ↦ absurd h hn)

private lemma discreteUpperDesign_self (ℓ ε t : ℝ) : discreteUpperDesign ℓ ε t t = ε := by
  rw [discreteUpperDesign_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl t)),
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

private lemma discreteUpperDesign_of_gt {ℓ ε t r : ℝ} (h : t < r) :
    discreteUpperDesign ℓ ε t r = 1 := by
  rw [discreteUpperDesign_apply, ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 h.not_gt),
    ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 h.ne')]

theorem isMonotoneRandomizedTest_discreteUpperDesign {ℓ ε : ℝ} (hℓ : 0 ≤ ℓ) (hℓε : ℓ ≤ ε)
    (hε : ε ≤ 1) (t : ℝ) : IsMonotoneRandomizedTest (discreteUpperDesign ℓ ε t) := by
  classical
  refine isMonotoneRandomizedTest_iff.mpr ⟨isRandomizedTest_iff.mpr ⟨measurable_const.ite
    (measurableSet_lt measurable_id measurable_const) (measurable_const.ite
      (measurableSet_eq_fun measurable_id measurable_const) measurable_const), fun r ↦ by
    simp only [discreteUpperDesign_apply]; split_ifs
    exacts [⟨hℓ, hℓε.trans hε⟩, ⟨hℓ.trans hℓε, hε⟩, ⟨zero_le_one, le_rfl⟩]⟩, fun r₁ r₂ h ↦ by
    rcases lt_trichotomy r₁ t with h1 | h1 | h1 <;> rcases lt_trichotomy r₂ t with h2 | h2 | h2
      <;> simp only [discreteUpperDesign_apply] <;> split_ifs <;> linarith⟩

theorem isMonotoneUpperForm_discreteUpperDesign {μ : Measure ℝ} {ℓ ε : ℝ} (hℓ : 0 ≤ ℓ)
    (hℓε : ℓ ≤ ε) (hε : ε ≤ 1) (t : ℝ) : IsMonotoneUpperForm μ (discreteUpperDesign ℓ ε t) :=
  isMonotoneUpperForm_iff.mpr ⟨ℓ, ⟨hℓ, hℓε.trans hε⟩, (t : EReal), ae_of_all μ fun _ ↦
    ⟨fun h ↦ discreteUpperDesign_of_lt (EReal.coe_lt_coe_iff.mp h),
      fun h ↦ discreteUpperDesign_of_gt (EReal.coe_lt_coe_iff.mp h)⟩⟩

private lemma empiricalFin_ae_iff {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (P : ℝ → Prop) :
    (∀ᵐ y ∂(DiscreteDesign.empiricalFin hn x).toMeasure, P y) ↔ ∀ i : Fin n, P (x i) := by
  classical
  let ξ := DiscreteDesign.empiricalFin hn x
  have hm (i : Fin n) : x i ∈ ξ.support := (DiscreteDesign.empiricalFin_support hn x).symm ▸
    Finset.mem_image_of_mem x (Finset.mem_univ i)
  refine ⟨fun hae i ↦ by_contra fun h ↦ (?_ : 0 < ξ.toMeasure {x i}).ne'
      (measure_mono_null (singleton_subset_iff.mpr h) (ae_iff.mp hae)), fun hall ↦ ?_⟩
  · rw [DiscreteDesign.toMeasure_apply_eq, ENNReal.ofReal_pos, DiscreteDesign.mass_def]
    exact Finset.sum_pos' (fun y _ ↦ by split_ifs <;> [exact ξ.apply_nonneg y; exact le_rfl])
      ⟨x i, hm i, by simp [ξ.apply_pos_of_mem_support (hm i)]⟩
  · rw [ae_iff, DiscreteDesign.toMeasure_apply_eq, ENNReal.ofReal_eq_zero,
      DiscreteDesign.mass_def]
    refine Finset.sum_nonpos fun y hy ↦ ?_
    rw [DiscreteDesign.empiricalFin_support] at hy; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    simp [show x i ∉ {z | ¬P z} from fun h ↦ h (hall i)]

private lemma discrete_integral_eq_sum {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (g : ℝ → ℝ) :
    ∫ y, g y ∂(DiscreteDesign.empiricalFin hn x).toMeasure =
      (n : ℝ)⁻¹ * ∑ i : Fin n, g (x i) := by
  have h := ez_empiricalFin hn x g; rw [ez_def] at h; linarith

private lemma empiricalFin_sum_x_eq_zero {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hμ : IsCenteredFiniteVar (DiscreteDesign.empiricalFin hn x).toMeasure) :
    ∑ i : Fin n, x i = 0 :=
  (mul_eq_zero.mp ((discrete_integral_eq_sum hn x id).symm.trans
    hμ.integral_id_eq_zero)).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne'))

private lemma discrete_ez_eq_sum_diff {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) {p₁ p₂ : ℝ → ℝ}
    (hez : ez (DiscreteDesign.empiricalFin hn x).toMeasure p₁ =
      ez (DiscreteDesign.empiricalFin hn x).toMeasure p₂) :
    ∑ i : Fin n, (p₂ (x i) - p₁ (x i)) = 0 := by
  rw [ez_empiricalFin hn x, ez_empiricalFin hn x] at hez
  exact (mul_eq_zero.mp (by rw [Finset.sum_sub_distrib, mul_sub]; linarith)).resolve_left
    (inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne'))

private lemma sum_diff_false_of_le {n : ℕ} {x : Fin n → ℝ} {p₁ p₂ : ℝ → ℝ}
    (hsum : ∑ i : Fin n, (p₂ (x i) - p₁ (x i)) = 0) (hle : ∀ i : Fin n, p₁ (x i) ≤ p₂ (x i))
    {j : Fin n} (hj : p₁ (x j) < p₂ (x j)) : False :=
  (Finset.sum_pos' (fun i _ ↦ sub_nonneg.mpr (hle i))
    ⟨j, Finset.mem_univ j, sub_pos.mpr hj⟩).ne' hsum

private lemma discrete_exz_sub_eq {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx0 : ∑ i : Fin n, x i = 0) (p₁ p₂ : ℝ → ℝ) (t : ℝ)
    (hsum : ∑ i : Fin n, (p₂ (x i) - p₁ (x i)) = 0) :
    exz (DiscreteDesign.empiricalFin hn x).toMeasure p₂ -
        exz (DiscreteDesign.empiricalFin hn x).toMeasure p₁ =
      2 * (n : ℝ)⁻¹ * ∑ i : Fin n, (x i - t) * (p₂ (x i) - p₁ (x i)) := by
  have hs : ∑ i : Fin n, (x i - t) * (p₂ (x i) - p₁ (x i)) =
      ∑ i, x i * p₂ (x i) - ∑ i, x i * p₁ (x i) := by
    simp_rw [show ∀ i, (x i - t) * (p₂ (x i) - p₁ (x i)) =
      (x i * p₂ (x i) - x i * p₁ (x i)) - t * (p₂ (x i) - p₁ (x i)) by intro; ring,
      Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_zero, sub_zero]
  rw [hs, exz_empiricalFin hn hx0 p₁, exz_empiricalFin hn hx0 p₂]; ring

/-- **Section 5.3 Threshold Representation**: for an empirical measure, every monotone upper-form
design `p` with `ez μ p = zBar` (`zBar ∈ (-1, 1)`) agrees `μ`-a.e. with
`discreteUpperDesign ℓ ε t` for some `t ∈ Set.range x` and `0 ≤ ℓ ≤ ε ≤ 1`, and if
`exz μ p < exzMax μ zBar` then `∃ i, x i < t`. -/
theorem discrete_pMaxMon_threshold_mem_range {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (hμ : IsCenteredFiniteVar (DiscreteDesign.empiricalFin hn x).toMeasure)
    {zBar : ℝ} (hz : zBar ∈ Ioo (-1 : ℝ) 1) {p : ℝ → ℝ}
    (hp : p ∈ monotoneDesigns) (hpz : ez (DiscreteDesign.empiricalFin hn x).toMeasure p = zBar)
    (hup : IsMonotoneUpperForm (DiscreteDesign.empiricalFin hn x).toMeasure p) :
    ∃ t ∈ Set.range x, ∃ ℓ ε : ℝ, 0 ≤ ℓ ∧ ℓ ≤ ε ∧ ε ≤ 1 ∧
      p =ᵐ[(DiscreteDesign.empiricalFin hn x).toMeasure] discreteUpperDesign ℓ ε t ∧
      (exz (DiscreteDesign.empiricalFin hn x).toMeasure p < exzMax
        (DiscreteDesign.empiricalFin hn x).toMeasure zBar → ∃ i : Fin n, x i < t) := by
  let μ := (DiscreteDesign.empiricalFin hn x).toMeasure
  have hpM := mem_monotoneDesigns_iff.mp hp; have hpR := hpM.isRandomizedTest
  obtain ⟨ℓ₀, hℓ₀, t₀, hae₀⟩ := isMonotoneUpperForm_iff.mp hup
  rw [empiricalFin_ae_iff hn x] at hae₀
  have hmax_all {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hpc : ∀ i, p (x i) = c) :
      ∃ t ∈ Set.range x, ∃ ℓ ε : ℝ, 0 ≤ ℓ ∧ ℓ ≤ ε ∧ ε ≤ 1 ∧
        p =ᵐ[μ] discreteUpperDesign ℓ ε t ∧ (exz μ p < exzMax μ zBar → ∃ i : Fin n, x i < t) := by
    obtain ⟨im, -, him⟩ := Finset.exists_max_image Finset.univ x ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    refine ⟨x im, ⟨im, rfl⟩, c, c, hc.1, le_rfl, hc.2, (empiricalFin_ae_iff hn x _).mpr fun i ↦
      by rw [discreteUpperDesign_apply]; split_ifs with h1 h2; exacts
        [hpc i, hpc i, absurd (lt_of_le_of_ne (him i (Finset.mem_univ _)) h2) h1], fun _ ↦ by
      by_contra! hall
      have hxc (i : Fin n) : x i = x im := le_antisymm (him i (Finset.mem_univ i)) (hall i)
      have hsum : ∑ i : Fin n, x i = 0 := empiricalFin_sum_x_eq_zero hn hμ
      simp_rw [hxc] at hsum
      have hx0 : x im = 0 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
        exact (mul_eq_zero.mp hsum).resolve_left (Nat.cast_ne_zero.mpr hn.ne')
      have hsq : ∫ y : ℝ, y ^ 2 ∂μ = 0 := by
        rw [discrete_integral_eq_sum hn x (fun y ↦ y ^ 2)]
        simp [hxc, hx0]
      exact hμ.integral_sq_pos.ne' hsq⟩
  cases t₀ using EReal.rec with
  | bot =>
    refine absurd (hpz.symm.trans ?_) hz.2.ne
    rw [ez_ae_eq (q := (1 : ℝ → ℝ))
      ((empiricalFin_ae_iff hn x _).mpr fun i ↦ (hae₀ i).2 (EReal.bot_lt_coe _)), ez_one]
  | top => exact hmax_all hℓ₀ fun i ↦ (hae₀ i).1 (EReal.coe_lt_top (x i))
  | coe r =>
    simp only [EReal.coe_lt_coe_iff] at hae₀
    by_cases hS : (Finset.univ.filter (fun i ↦ r ≤ x i)).Nonempty
    · obtain ⟨i_t, hi_t, hmin⟩ := Finset.exists_min_image _ x hS
      let t := x i_t; have hrt : r ≤ t := (Finset.mem_filter.mp hi_t).2
      have hbelow (i) (hlt : x i < t) : p (x i) = ℓ₀ := (hae₀ i).1
        (not_le.mp fun h ↦ hlt.not_ge (hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)))
      have habove (i) (hgt : t < x i) : p (x i) = 1 := (hae₀ i).2 (hrt.trans_lt hgt)
      by_cases hex : ∃ i : Fin n, x i < t
      · obtain ⟨i₀, hi₀⟩ := hex
        refine ⟨t, ⟨i_t, rfl⟩, ℓ₀, p t, hℓ₀.1, hbelow i₀ hi₀ ▸ hpM.monotone hi₀.le, hpR.le_one t,
          (empiricalFin_ae_iff hn x _).mpr fun i ↦ (lt_trichotomy (x i) t).elim
            (fun h ↦ by rw [discreteUpperDesign_of_lt h, hbelow i h]) (fun h ↦ h.elim
              (fun h ↦ by rw [h, discreteUpperDesign_self])
              fun h ↦ by rw [discreteUpperDesign_of_gt h, habove i h]), fun _ ↦ ⟨i₀, hi₀⟩⟩
      · push Not at hex
        refine ⟨t, ⟨i_t, rfl⟩, 0, p t, le_rfl, hpR.nonneg t, hpR.le_one t,
          (empiricalFin_ae_iff hn x _).mpr fun i ↦ (eq_or_lt_of_le (hex i)).elim
            (fun h ↦ by rw [h, discreteUpperDesign_self])
            (fun h ↦ by rw [discreteUpperDesign_of_gt h, habove i h]), fun hlt ↦ False.elim <|
          (exz_eq_max_of_ge_mtl hμ ⟨hz.1.le, hz.2.le⟩ hpR hpz t
            ((empiricalFin_ae_iff hn x _).mpr hex)
            ((empiricalFin_ae_iff hn x _).mpr fun i h ↦ habove i h)).not_gt hlt⟩
    · exact hmax_all hℓ₀ fun i ↦ (hae₀ i).1 (not_le.mp fun h ↦
        hS ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩⟩)

/-- **Section 5.3 Uniqueness of `ℓ(t, ε)`**: whenever `∃ i, x i < t`, at most one `ℓ` makes
`discreteUpperDesign ℓ ε t` satisfy a given treatment fraction `ez μ p = zBar`. -/
theorem discreteUpperDesign_ell_unique {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    {ℓ₁ ℓ₂ ε t : ℝ} (hit : ∃ i : Fin n, x i < t)
    (hez : ez (DiscreteDesign.empiricalFin hn x).toMeasure (discreteUpperDesign ℓ₁ ε t) =
      ez (DiscreteDesign.empiricalFin hn x).toMeasure (discreteUpperDesign ℓ₂ ε t)) :
    ℓ₁ = ℓ₂ := by
  obtain ⟨i₀, hi₀⟩ := hit; wlog hlt : ℓ₁ < ℓ₂ generalizing ℓ₁ ℓ₂
  · exact (eq_or_lt_of_le (not_lt.mp hlt)).elim Eq.symm fun h2 ↦ (this hez.symm h2).symm
  exact False.elim (sum_diff_false_of_le (discrete_ez_eq_sum_diff hn x hez)
    (fun i ↦ by simp only [discreteUpperDesign_apply]; split_ifs <;> linarith)
    (by rw [discreteUpperDesign_of_lt hi₀, discreteUpperDesign_of_lt hi₀]; exact hlt))

/-- **Section 5.3 Strict Monotonicity at Fixed Threshold**: for `t ∈ Set.range x` with
`∃ i, x i < t` and `ε₁ < ε₂`, matching `ez` forces `ℓ₂ < ℓ₁` and strictly larger `exz`. -/
theorem discreteUpperDesign_exz_lt_of_eq_threshold {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (hμ : IsCenteredFiniteVar (DiscreteDesign.empiricalFin hn x).toMeasure)
    {ℓ₁ ℓ₂ ε₁ ε₂ t : ℝ} (ht_mem : t ∈ Set.range x) (hit : ∃ i : Fin n, x i < t) (hε : ε₁ < ε₂)
    (hez : ez (DiscreteDesign.empiricalFin hn x).toMeasure (discreteUpperDesign ℓ₁ ε₁ t) =
      ez (DiscreteDesign.empiricalFin hn x).toMeasure (discreteUpperDesign ℓ₂ ε₂ t)) :
    ℓ₂ < ℓ₁ ∧ exz (DiscreteDesign.empiricalFin hn x).toMeasure (discreteUpperDesign ℓ₁ ε₁ t) <
      exz (DiscreteDesign.empiricalFin hn x).toMeasure (discreteUpperDesign ℓ₂ ε₂ t) := by
  obtain ⟨i₀, hi₀⟩ := hit; obtain ⟨j, rfl⟩ := ht_mem
  let p₁ := discreteUpperDesign ℓ₁ ε₁ (x j); let p₂ := discreteUpperDesign ℓ₂ ε₂ (x j)
  have hsum := discrete_ez_eq_sum_diff hn x hez
  have hℓ : ℓ₂ < ℓ₁ := by_contra fun hle ↦ sum_diff_false_of_le hsum (fun i ↦ by
    have := not_lt.mp hle; simp only [discreteUpperDesign_apply]; split_ifs <;> linarith)
    (by rw [discreteUpperDesign_self, discreteUpperDesign_self]; exact hε)
  have hdiff := discrete_exz_sub_eq hn (empiricalFin_sum_x_eq_zero hn hμ) p₁ p₂ (x j) hsum
  have hpos : 0 < ∑ i : Fin n, (x i - x j) * (p₂ (x i) - p₁ (x i)) :=
    Finset.sum_pos' (fun i _ ↦ by
      dsimp [p₁, p₂]; simp only [discreteUpperDesign_apply]; split_ifs with h1 h2
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h1.le) (sub_nonpos.mpr hℓ.le)
      · rw [h2, sub_self, zero_mul]
      · simp) ⟨i₀, Finset.mem_univ i₀, by
        dsimp [p₁, p₂]; rw [discreteUpperDesign_of_lt hi₀, discreteUpperDesign_of_lt hi₀]
        exact mul_pos_of_neg_of_neg (sub_neg.mpr hi₀) (sub_neg.mpr hℓ)⟩
  exact ⟨hℓ, by linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2)
    (inv_pos.mpr (Nat.cast_pos.mpr hn))) hpos]⟩

/-- **Section 5.3 Monotonicity Across Distinct Thresholds**: for `t₂ < t₁` and monotone
`discreteUpperDesign ℓ₁ ε₁ t₁`, `discreteUpperDesign ℓ₂ ε₂ t₂` with equal `ez`, we have
`exz₁ ≤ exz₂`, `ℓ₂ ≤ ℓ₁` (assuming `∃ i, x i < t₂`), and strict inequalities whenever the two
designs differ on `Set.range x ∩ Icc t₂ t₁`. -/
theorem discreteUpperDesign_exz_le_and_ell_le {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (hμ : IsCenteredFiniteVar (DiscreteDesign.empiricalFin hn x).toMeasure)
    {ℓ₁ ℓ₂ ε₁ ε₂ t₁ t₂ : ℝ} (hℓ₁ : ℓ₁ ≤ ε₁) (hε₁ : ε₁ ≤ 1) (hℓ₂ : ℓ₂ ≤ ε₂) (_hε₂ : ε₂ ≤ 1)
    (ht : t₂ < t₁)
    (hez : ez (DiscreteDesign.empiricalFin hn x).toMeasure (discreteUpperDesign ℓ₁ ε₁ t₁) =
      ez (DiscreteDesign.empiricalFin hn x).toMeasure (discreteUpperDesign ℓ₂ ε₂ t₂)) :
    exz (DiscreteDesign.empiricalFin hn x).toMeasure (discreteUpperDesign ℓ₁ ε₁ t₁) ≤
        exz (DiscreteDesign.empiricalFin hn x).toMeasure (discreteUpperDesign ℓ₂ ε₂ t₂) ∧
      ((∃ i : Fin n, x i < t₂) → ℓ₂ ≤ ℓ₁) ∧ ((∃ i : Fin n, x i < t₂) →
        ((t₁ ∈ Set.range x ∧ ε₁ < 1) ∨ (t₂ ∈ Set.range x ∧ ℓ₂ < ε₂) ∨
          (∃ i : Fin n, t₂ < x i ∧ x i < t₁ ∧ ℓ₁ < 1)) → ℓ₂ < ℓ₁ ∧
          exz (DiscreteDesign.empiricalFin hn x).toMeasure (discreteUpperDesign ℓ₁ ε₁ t₁) <
            exz (DiscreteDesign.empiricalFin hn x).toMeasure (discreteUpperDesign ℓ₂ ε₂ t₂)) := by
  let p₁ := discreteUpperDesign ℓ₁ ε₁ t₁; let p₂ := discreteUpperDesign ℓ₂ ε₂ t₂
  have hn_pos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hn)
  have hp₁_le1 (r : ℝ) : p₁ r ≤ 1 := by
    dsimp [p₁]; simp only [discreteUpperDesign_apply]; split_ifs <;> linarith
  have hsum := discrete_ez_eq_sum_diff hn x hez
  have hcontra (hle : ℓ₁ ≤ ℓ₂) (j : Fin n) (hj : p₁ (x j) < p₂ (x j)) : False :=
    sum_diff_false_of_le hsum (fun i ↦ by
      have := hp₁_le1 (x i); dsimp [p₁, p₂] at this ⊢
      simp only [discreteUpperDesign_apply] at this ⊢; split_ifs <;> linarith) hj
  have hell_le : (∃ i : Fin n, x i < t₂) → ℓ₂ ≤ ℓ₁ := fun ⟨i₀, hi₀⟩ ↦ by_contra fun hlt ↦
    hcontra (not_le.mp hlt).le i₀ (by
      dsimp [p₁, p₂]; rw [discreteUpperDesign_of_lt (hi₀.trans ht), discreteUpperDesign_of_lt hi₀]
      exact not_le.mp hlt)
  have hdiff := discrete_exz_sub_eq hn (empiricalFin_sum_x_eq_zero hn hμ) p₁ p₂ t₂ hsum
  have hnn (i : Fin n) : 0 ≤ (x i - t₂) * (p₂ (x i) - p₁ (x i)) := by
    rcases lt_trichotomy (x i) t₂ with h | h | h
    · dsimp [p₁, p₂]; rw [discreteUpperDesign_of_lt (h.trans ht), discreteUpperDesign_of_lt h]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h.le) (sub_nonpos.mpr (hell_le ⟨i, h⟩))
    · rw [h, sub_self, zero_mul]
    · dsimp [p₂]; rw [discreteUpperDesign_of_gt h]
      exact mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr (hp₁_le1 (x i)))
  have hexz_le : exz (DiscreteDesign.empiricalFin hn x).toMeasure p₁ ≤
      exz (DiscreteDesign.empiricalFin hn x).toMeasure p₂ := by
    have hnonneg : 0 ≤ 2 * (n : ℝ)⁻¹ * ∑ i : Fin n, (x i - t₂) * (p₂ (x i) - p₁ (x i)) :=
      mul_nonneg (mul_pos (by norm_num : (0 : ℝ) < 2) hn_pos).le
        (Finset.sum_nonneg fun i _ ↦ hnn i)
    linarith
  refine ⟨hexz_le, hell_le, fun ⟨i₀, hi₀⟩ hstrict ↦ ?_⟩
  have hell_lt : ℓ₂ < ℓ₁ := lt_of_le_of_ne (hell_le ⟨i₀, hi₀⟩) fun heq ↦ by
    obtain ⟨j, hj⟩ : ∃ j : Fin n, p₁ (x j) < p₂ (x j) := by
      rcases hstrict with ⟨⟨j, rfl⟩, _⟩ | ⟨⟨j, rfl⟩, _⟩ | ⟨j, hjt2, hjt1, _⟩
      · exact ⟨j, by dsimp [p₁, p₂]; rwa [discreteUpperDesign_self, discreteUpperDesign_of_gt ht]⟩
      · exact ⟨j, by
          dsimp [p₁, p₂]; rw [discreteUpperDesign_of_lt ht, discreteUpperDesign_self]; linarith⟩
      · exact ⟨j, by
          dsimp [p₁, p₂]; rwa [discreteUpperDesign_of_lt hjt1, discreteUpperDesign_of_gt hjt2]⟩
    exact hcontra heq.ge j hj
  have hsum_pos : 0 < ∑ i : Fin n, (x i - t₂) * (p₂ (x i) - p₁ (x i)) :=
    Finset.sum_pos' (fun i _ ↦ hnn i) ⟨i₀, Finset.mem_univ i₀, by
      dsimp [p₁, p₂]; rw [discreteUpperDesign_of_lt (hi₀.trans ht), discreteUpperDesign_of_lt hi₀]
      exact mul_pos_of_neg_of_neg (sub_neg.mpr hi₀) (sub_neg.mpr hell_lt)⟩
  exact ⟨hell_lt, by linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hn_pos) hsum_pos]⟩

/-- **Section 5.3 Uniqueness of `(t, ℓ, ε)`**: among canonical discrete upper designs with
`t ∈ Set.range x`, `ℓ < ε ≤ 1`, and `∃ i, x i < t`, `(t, ℓ, ε)` is uniquely determined by
`(ez, exz)`. -/
theorem discreteUpperDesign_params_unique {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (hμ : IsCenteredFiniteVar (DiscreteDesign.empiricalFin hn x).toMeasure)
    {ℓ₁ ℓ₂ ε₁ ε₂ t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.range x) (ht₂ : t₂ ∈ Set.range x)
    (hℓε₁ : ℓ₁ < ε₁) (hε₁ : ε₁ ≤ 1) (hℓε₂ : ℓ₂ < ε₂) (hε₂ : ε₂ ≤ 1)
    (hit₁ : ∃ i : Fin n, x i < t₁) (hit₂ : ∃ i : Fin n, x i < t₂)
    (hez : ez (DiscreteDesign.empiricalFin hn x).toMeasure (discreteUpperDesign ℓ₁ ε₁ t₁) =
      ez (DiscreteDesign.empiricalFin hn x).toMeasure (discreteUpperDesign ℓ₂ ε₂ t₂))
    (hexz : exz (DiscreteDesign.empiricalFin hn x).toMeasure (discreteUpperDesign ℓ₁ ε₁ t₁) =
      exz (DiscreteDesign.empiricalFin hn x).toMeasure (discreteUpperDesign ℓ₂ ε₂ t₂)) :
    t₁ = t₂ ∧ ℓ₁ = ℓ₂ ∧ ε₁ = ε₂ := by
  have ht_eq : t₁ = t₂ := by_contra fun hne ↦ (Ne.lt_or_gt hne).elim
    (fun h ↦ ((discreteUpperDesign_exz_le_and_ell_le hn x hμ hℓε₂.le hε₂ hℓε₁.le hε₁ h
      hez.symm).2.2 hit₁ (Or.inr (Or.inl ⟨ht₁, hℓε₁⟩))).2.ne hexz.symm)
    fun h ↦ ((discreteUpperDesign_exz_le_and_ell_le hn x hμ hℓε₁.le hε₁ hℓε₂.le hε₂ h
      hez).2.2 hit₂ (Or.inr (Or.inl ⟨ht₂, hℓε₂⟩))).2.ne hexz
  subst ht_eq
  have hε_eq : ε₁ = ε₂ := by_contra fun hne ↦ (Ne.lt_or_gt hne).elim
    (fun h ↦ (discreteUpperDesign_exz_lt_of_eq_threshold hn x hμ ht₁ hit₁ h hez).2.ne hexz)
    fun h ↦ (discreteUpperDesign_exz_lt_of_eq_threshold hn x hμ ht₁ hit₁ h hez.symm).2.ne
      hexz.symm
  subst hε_eq; exact ⟨rfl, discreteUpperDesign_ell_unique hn x hit₁ hez, rfl⟩

/-- **Counterexample refuting unconditional uniqueness of `ℓ(t, ε)` (`rev2.tex:2078`)**:
when `t = minᵢ xᵢ` (no `xᵢ < t`), `discreteUpperDesign ℓ ε t` ignores `ℓ` on `Set.range x`, so
distinct `ℓ₁ ≠ ℓ₂ ∈ [0, ε]` satisfy the same treatment fraction `ez`. -/
theorem discreteUpperDesign_ell_nonunique_at_min_counterexample :
    let x : Fin 4 → ℝ := ![-3, 0, 1, 2]
    let μ := (DiscreteDesign.empiricalFin (by norm_num : 0 < 4) x).toMeasure
    ∑ i : Fin 4, x i = 0 ∧ Monotone x ∧ 0 < ∑ i : Fin 4, x i ^ 2 ∧
      IsCenteredFiniteVar μ ∧ ¬ (∃ i : Fin 4, x i < (-3 : ℝ)) ∧
      (0 : ℝ) ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ (1 / 4 : ℝ) ∧
      (0 : ℝ) ≤ (1 / 4 : ℝ) ∧ (1 / 4 : ℝ) ≤ (1 / 4 : ℝ) ∧ (1 / 4 : ℝ) ≤ 1 ∧
      (0 : ℝ) ≠ 1 / 4 ∧
      discreteUpperDesign 0 (1 / 4) (-3) ∈ monotoneDesigns ∧
      discreteUpperDesign (1 / 4) (1 / 4) (-3) ∈ monotoneDesigns ∧
      ez μ (discreteUpperDesign 0 (1 / 4) (-3)) = 5 / 8 ∧
      ez μ (discreteUpperDesign (1 / 4) (1 / 4) (-3)) = 5 / 8 := by
  let x : Fin 4 → ℝ := ![-3, 0, 1, 2]
  let μ := (DiscreteDesign.empiricalFin (by norm_num : 0 < 4) x).toMeasure
  have hx0 : ∑ i : Fin 4, x i = 0 := by simp [x, Fin.sum_univ_four]; norm_num
  have hxm : Monotone x := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | (dsimp [x]; norm_num)
  have hxv : 0 < ∑ i : Fin 4, x i ^ 2 := by simp [x, Fin.sum_univ_four]; norm_num
  have hid0 : ∫ y : ℝ, y ∂μ = 0 := by
    rw [show (fun y : ℝ ↦ y) = id from rfl, discrete_integral_eq_sum (by norm_num : 0 < 4) x id]
    simp [id, hx0]
  have hμ : IsCenteredFiniteVar μ := isCenteredFiniteVar_iff.mpr ⟨inferInstance,
    MemLp.of_bound measurable_id.aestronglyMeasurable (∑ i : Fin 4, |x i|)
      ((empiricalFin_ae_iff (by norm_num : 0 < 4) x _).mpr fun i ↦ by
        simpa [Real.norm_eq_abs] using
          Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i)),
    hid0, by
      rw [variance_of_integral_eq_zero measurable_id.aemeasurable hid0,
        show (fun ω : ℝ ↦ id ω ^ 2) = fun y ↦ y ^ 2 from rfl,
        discrete_integral_eq_sum (by norm_num : 0 < 4) x (fun y ↦ y ^ 2)]
      exact mul_pos (inv_pos.mpr (by norm_num)) hxv⟩
  have hno : ¬ ∃ i : Fin 4, x i < (-3 : ℝ) := by
    rintro ⟨i, hi⟩; fin_cases i <;> simp [x] at hi <;> norm_num at hi
  have hez1 : ez μ (discreteUpperDesign 0 (1 / 4) (-3)) = 5 / 8 := by
    rw [ez_empiricalFin (by norm_num : 0 < 4) x, Fin.sum_univ_four]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, discreteUpperDesign_apply]
    norm_num
  have hez2 : ez μ (discreteUpperDesign (1 / 4) (1 / 4) (-3)) = 5 / 8 := by
    rw [ez_empiricalFin (by norm_num : 0 < 4) x, Fin.sum_univ_four]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, discreteUpperDesign_apply]
    norm_num
  exact ⟨hx0, hxm, hxv, hμ, hno, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num,
    mem_monotoneDesigns_iff.mpr (isMonotoneRandomizedTest_discreteUpperDesign le_rfl
      (by norm_num) (by norm_num) (-3)),
    mem_monotoneDesigns_iff.mpr (isMonotoneRandomizedTest_discreteUpperDesign (by norm_num)
      le_rfl (by norm_num) (-3)),
    hez1, hez2⟩

/-- **Counterexample refuting unconditional strict monotonicity in `rev2.tex:2083-2084`**:
when `ε₁ = 1` at `t₁ = 2 > 1 = t₂` and `ε₂ = 2 / 3 = ℓ(t₁, 1)`, the two distinct parameter
triples generate the same empirical design on `x = ![-2, -1, 1, 2]`, yielding equal `exz` and
equal `ℓ` despite `t₁ > t₂`. -/
theorem discreteUpperDesign_strict_overlap_counterexample :
    let x : Fin 4 → ℝ := ![-2, -1, 1, 2]
    let μ := (DiscreteDesign.empiricalFin (by norm_num : 0 < 4) x).toMeasure
    let p₁ := discreteUpperDesign (2 / 3) 1 2
    let p₂ := discreteUpperDesign (2 / 3) (2 / 3) 1
    ∑ i : Fin 4, x i = 0 ∧ StrictMono x ∧ 0 < ∑ i : Fin 4, x i ^ 2 ∧
      IsCenteredFiniteVar μ ∧ (1 : ℝ) < 2 ∧ (2 : ℝ) ∈ Set.range x ∧ (1 : ℝ) ∈ Set.range x ∧
      (∃ i : Fin 4, x i < (1 : ℝ)) ∧
      (0 : ℝ) ≤ 2 / 3 ∧ (2 / 3 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 ∧
      (0 : ℝ) ≤ 2 / 3 ∧ (2 / 3 : ℝ) ≤ 2 / 3 ∧ (2 / 3 : ℝ) ≤ 1 ∧
      p₁ ∈ monotoneDesigns ∧ p₂ ∈ monotoneDesigns ∧
      ez μ p₁ = 1 / 2 ∧ ez μ p₂ = 1 / 2 ∧
      exz μ p₁ = 1 / 3 ∧ exz μ p₂ = 1 / 3 ∧ exz μ p₁ = exz μ p₂ ∧
      (2 / 3 : ℝ) = (2 / 3 : ℝ) := by
  let x : Fin 4 → ℝ := ![-2, -1, 1, 2]
  let μ := (DiscreteDesign.empiricalFin (by norm_num : 0 < 4) x).toMeasure
  have hx0 : ∑ i : Fin 4, x i = 0 := by simp [x, Fin.sum_univ_four]
  have hxs : StrictMono x := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | (dsimp [x]; norm_num)
  have hxv : 0 < ∑ i : Fin 4, x i ^ 2 := by simp [x, Fin.sum_univ_four]; norm_num
  have hid0 : ∫ y : ℝ, y ∂μ = 0 := by
    rw [show (fun y : ℝ ↦ y) = id from rfl, discrete_integral_eq_sum (by norm_num : 0 < 4) x id]
    simp [id, hx0]
  have hμ : IsCenteredFiniteVar μ := isCenteredFiniteVar_iff.mpr ⟨inferInstance,
    MemLp.of_bound measurable_id.aestronglyMeasurable (∑ i : Fin 4, |x i|)
      ((empiricalFin_ae_iff (by norm_num : 0 < 4) x _).mpr fun i ↦ by
        simpa [Real.norm_eq_abs] using
          Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i)),
    hid0, by
      rw [variance_of_integral_eq_zero measurable_id.aemeasurable hid0,
        show (fun ω : ℝ ↦ id ω ^ 2) = fun y ↦ y ^ 2 from rfl,
        discrete_integral_eq_sum (by norm_num : 0 < 4) x (fun y ↦ y ^ 2)]
      exact mul_pos (inv_pos.mpr (by norm_num)) hxv⟩
  have hez1 : ez μ (discreteUpperDesign (2 / 3) 1 2) = 1 / 2 := by
    rw [ez_empiricalFin (by norm_num : 0 < 4) x, Fin.sum_univ_four]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, discreteUpperDesign_apply]
    norm_num
  have hez2 : ez μ (discreteUpperDesign (2 / 3) (2 / 3) 1) = 1 / 2 := by
    rw [ez_empiricalFin (by norm_num : 0 < 4) x, Fin.sum_univ_four]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, discreteUpperDesign_apply]
    norm_num
  have hexz1 : exz μ (discreteUpperDesign (2 / 3) 1 2) = 1 / 3 := by
    rw [exz_empiricalFin (by norm_num : 0 < 4) hx0, Fin.sum_univ_four]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, discreteUpperDesign_apply]
    norm_num
  have hexz2 : exz μ (discreteUpperDesign (2 / 3) (2 / 3) 1) = 1 / 3 := by
    rw [exz_empiricalFin (by norm_num : 0 < 4) hx0, Fin.sum_univ_four]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, discreteUpperDesign_apply]
    norm_num
  exact ⟨hx0, hxs, hxv, hμ, by norm_num, ⟨3, rfl⟩, ⟨2, rfl⟩, ⟨0, by dsimp [x]; norm_num⟩,
    by norm_num, by norm_num, le_rfl, by norm_num, le_rfl, by norm_num,
    mem_monotoneDesigns_iff.mpr (isMonotoneRandomizedTest_discreteUpperDesign (by norm_num)
      (by norm_num) le_rfl 2),
    mem_monotoneDesigns_iff.mpr (isMonotoneRandomizedTest_discreteUpperDesign (by norm_num)
      le_rfl (by norm_num) 1),
    hez1, hez2, hexz1, hexz2, hexz1.trans hexz2.symm, rfl⟩

/-- **Section 5.3 Fixed-`x` Monotone Threshold Corollary**: for centered empirical points
`Monotone x` with positive variance, `pMaxMon` solves the `ex2z`-maximization over
`finiteMonotoneDesigns n` and agrees on `x` with `discreteUpperDesign ℓ ε t`. -/
theorem discrete_pMaxMon_monotone_threshold_corollary {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∑ i : Fin n, x i = 0) (hx_mono : Monotone x) (hvar : 0 < ∑ i : Fin n, x i ^ 2)
    {pBar xpBar : ℝ} (hpBar : pBar ∈ Ioo (0 : ℝ) 1) (hxp_lo : 0 ≤ 2 * xpBar)
    (hxp_hi : 2 * xpBar ≤ exzMax (DiscreteDesign.empiricalFin hn x).toMeasure (2 * pBar - 1)) :
    let μ := (DiscreteDesign.empiricalFin hn x).toMeasure
    IsCenteredFiniteVar μ ∧ ∃ pVec ∈ finiteMonotoneDesigns n,
      IsFiniteOptimalDesign x (finiteMonotoneDesigns n) (fun A ↦ A 1 3) pBar xpBar pVec ∧
      ∃ t ∈ Set.range x, ∃ ℓ ε : ℝ, 0 ≤ ℓ ∧ ℓ ≤ ε ∧ ε ≤ 1 ∧
        (∀ i : Fin n, pVec i = discreteUpperDesign ℓ ε t (x i)) ∧
        (0 < xpBar → 2 * xpBar < exzMax μ (2 * pBar - 1) →
          0 < ℓ ∧ ℓ < ε ∧ ∃ i : Fin n, x i < t) := by
  let μ := (DiscreteDesign.empiricalFin hn x).toMeasure
  have hid0 : ∫ y : ℝ, y ∂μ = 0 := by rw [discrete_integral_eq_sum hn x, hx, mul_zero]
  have hμ : IsCenteredFiniteVar μ := isCenteredFiniteVar_iff.mpr ⟨inferInstance,
    MemLp.of_bound measurable_id.aestronglyMeasurable (∑ i : Fin n, |x i|)
      ((empiricalFin_ae_iff hn x (fun y : ℝ ↦ ‖y‖ ≤ ∑ i : Fin n, |x i|)).mpr fun i ↦ by
        simpa [Real.norm_eq_abs] using
          Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i)),
    hid0, by
      rw [variance_of_integral_eq_zero measurable_id.aemeasurable hid0,
        discrete_integral_eq_sum hn x]; exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hn)) hvar⟩
  have hz : 2 * pBar - 1 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hpBar.1], by linarith [hpBar.2]⟩
  have hq : (2 * pBar - 1, 2 * xpBar) ∈ feasibleInputSpace μ :=
    mem_feasibleInputSpace_iff.mpr ⟨hz.1, hz.2, hxp_lo, hxp_hi⟩
  let pMax := pMaxMon μ (2 * pBar - 1) (2 * xpBar); have hpMax_feas := pMaxMon_isFeasibleFor hμ hq
  have hfin_opt := (isFiniteOptimalDesign_monotoneDesigns_iff_isOptimalDesign hn hx hx_mono
    hpMax_feas.mem (Ψ := fun A ↦ A 1 3)).mpr (isOptimalDesign_iff.mpr ⟨hpMax_feas, fun q hqf ↦ by
      simp only [infoMatrix_apply]; exact pMaxMon_le hμ hq hqf⟩)
  obtain ⟨t₀, ht₀, ℓ₀, ε₀, hℓ₀, hℓε₀, hε₀, hae₀, hbelow₀⟩ :=
    discrete_pMaxMon_threshold_mem_range hn x hμ hz hpMax_feas.mem hpMax_feas.ez_eq
      (pMaxMon_isMonotoneUpperForm hμ hq)
  have hae₀' : ∀ i : Fin n, pMax (x i) = discreteUpperDesign ℓ₀ ε₀ t₀ (x i) :=
    (empiricalFin_ae_iff hn x _).mp hae₀
  refine ⟨hμ, fun i ↦ pMax (x i),
    (isFiniteFeasibleFor_iff.mp (isFiniteOptimalDesign_iff.mp hfin_opt).1).1, hfin_opt, ?_⟩
  by_cases hstrict : 0 < xpBar ∧ 2 * xpBar < exzMax μ (2 * pBar - 1)
  · have hℓ_pos : 0 < ℓ₀ := lt_of_le_of_ne hℓ₀ fun h0 ↦ hstrict.2.ne (by
      have hd_ae := genRdd_unique_ae (t := (t₀ : EReal)) (t' := genRddThreshold μ (2 * pBar - 1))
        (mem_allDesigns_iff.mpr
          (isMonotoneRandomizedTest_discreteUpperDesign hℓ₀ hℓε₀ hε₀ t₀).isRandomizedTest)
        (mem_allDesigns_iff.mpr (genRdd_isRandomizedTest μ _))
        ((hpMax_feas.ez_eq ▸ ez_ae_eq hae₀.symm).trans (ez_genRdd μ ⟨hz.1.le, hz.2.le⟩).symm)
        ⟨fun _ hy ↦ discreteUpperDesign_of_gt (EReal.coe_lt_coe_iff.mp hy),
          fun _ hy ↦ h0 ▸ discreteUpperDesign_of_lt (EReal.coe_lt_coe_iff.mp hy)⟩
        ⟨fun y hy ↦ (genRdd_eq_ite_threshold μ _ y).1 hy,
          fun y hy ↦ (genRdd_eq_ite_threshold μ _ y).2 hy⟩
      rw [← hpMax_feas.exz_eq, exz_ae_eq hae₀, exz_ae_eq hd_ae, ← exzMax_def])
    have hℓ_lt1 : ℓ₀ < 1 := lt_of_le_of_ne (hℓε₀.trans hε₀) fun h1 ↦ hz.2.ne
      (hpMax_feas.ez_eq.symm.trans (by
        rw [ez_ae_eq (q := (1 : ℝ → ℝ)) ((empiricalFin_ae_iff hn x _).mpr fun i ↦ by
          change pMax (x i) = 1
          rw [hae₀' i, discreteUpperDesign_apply]
          split_ifs <;> linarith), ez_one]))
    obtain ⟨i₀, hi₀⟩ := hbelow₀ (hpMax_feas.exz_eq.symm ▸ hstrict.2)
    rcases eq_or_lt_of_le hℓε₀ with rfl | hℓε_lt
    · let S := Finset.univ.filter (fun i ↦ t₀ < x i)
      have hS_ne : S.Nonempty := by_contra fun hem ↦ by
        have hle (i) : x i ≤ t₀ := not_lt.mp fun hgt ↦
          hem ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩⟩
        have haeL : pMax =ᵐ[μ] fun _ ↦ ℓ₀ := (empiricalFin_ae_iff hn x _).mpr fun i ↦ by
          change pMax (x i) = ℓ₀; rw [hae₀' i]; exact (lt_or_eq_of_le (hle i)).elim
            discreteUpperDesign_of_lt fun h ↦ h ▸ discreteUpperDesign_self _ _ _
        linarith [hpMax_feas.exz_eq, hstrict.1,
          show exz μ pMax = 0 by rw [exz_ae_eq haeL, exz_const hμ ℓ₀]]
      obtain ⟨j₁, hj₁, hj₁_min⟩ := Finset.exists_min_image S x hS_ne
      let t₁ := x j₁; have ht₀t₁ : t₀ < t₁ := (Finset.mem_filter.mp hj₁).2
      refine ⟨t₁, ⟨j₁, rfl⟩, ℓ₀, 1, hℓ₀, hℓ_lt1.le, le_rfl, fun i ↦ ?_,
        fun _ _ ↦ ⟨hℓ_pos, hℓ_lt1, ⟨i₀, hi₀.trans ht₀t₁⟩⟩⟩
      change pMax (x i) = discreteUpperDesign ℓ₀ 1 t₁ (x i)
      rw [hae₀' i]; rcases lt_trichotomy (x i) t₁ with hlt | heq | hgt
      · have hle : x i ≤ t₀ := not_lt.mp fun hgt ↦
          hlt.not_ge (hj₁_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩))
        rw [discreteUpperDesign_of_lt hlt]; exact (lt_or_eq_of_le hle).elim
          discreteUpperDesign_of_lt fun h ↦ h ▸ discreteUpperDesign_self _ _ _
      · rw [heq, discreteUpperDesign_self, discreteUpperDesign_of_gt ht₀t₁]
      · rw [discreteUpperDesign_of_gt hgt, discreteUpperDesign_of_gt (ht₀t₁.trans hgt)]
    · exact ⟨t₀, ht₀, ℓ₀, ε₀, hℓ₀, hℓε_lt.le, hε₀, hae₀', fun _ _ ↦ ⟨hℓ_pos, hℓε_lt, ⟨i₀, hi₀⟩⟩⟩
  · exact ⟨t₀, ht₀, ℓ₀, ε₀, hℓ₀, hℓε₀, hε₀, hae₀', fun h1 h2 ↦ absurd ⟨h1, h2⟩ hstrict⟩

end DiscreteMonotoneCharacterization

end Papers.arxiv_2202_12511
