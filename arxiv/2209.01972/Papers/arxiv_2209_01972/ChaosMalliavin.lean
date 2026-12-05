module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caroline Hillairet, Anthony Reveillac, "On
   the chaotic expansion for counting processes", arXiv:2209.01972,
   https://arxiv.org/abs/2209.01972, DOI: https://doi.org/10.1214/24-ejp1193. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01972.WienerItoExtension

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Chaos Kernels, Full-Space Malliavin IBP, and Derivatives on Tensor Powers

Formalizes the chaos coefficient kernels, full-space Malliavin integration by parts, and iterated
Malliavin derivatives of multiple Wiener–Itô integrals of tensor powers from Section 2.2.2 of
Hillairet and Réveillac, *On the chaotic expansion for counting processes* (`arXiv:2209.01972`),
under standard Lean axioms:

- Iterated Malliavin expectation kernels `chaosKernel`, symmetry, measurability, $L^2(\mathbb{X}^j)$
  integrability, and the $L^2$ norm bound `integral_sq_chaosKernel_le`.
- Full-space generalized Malliavin integration-by-parts identities
  `generalized_malliavin_ibp_chaosKernel` and `generalized_malliavin_ibp`.
- $L^2(\mathbb{X}^j)$-integrability of tensor powers `memLp_tensorPow_two` and iterated Malliavin
  derivatives `iterDiff_wienerItoInt_tensorPow_le` and `iterDiff_wienerItoInt_tensorPow_gt`.

## Main declarations

- `Papers.«arxiv-2209.01972».chaosKernel`,
  `Papers.«arxiv-2209.01972».isSymmetricFun_chaosKernel`,
  `Papers.«arxiv-2209.01972».measurable_chaosKernel`,
  `Papers.«arxiv-2209.01972».memLp_chaosKernel_two`,
  `Papers.«arxiv-2209.01972».integral_sq_chaosKernel_le`.
- `Papers.«arxiv-2209.01972».generalized_malliavin_ibp_chaosKernel`,
  `Papers.«arxiv-2209.01972».generalized_malliavin_ibp`.
- `Papers.«arxiv-2209.01972».memLp_tensorPow_two`,
  `Papers.«arxiv-2209.01972».iterDiff_wienerItoInt_tensorPow_le`,
  `Papers.«arxiv-2209.01972».iterDiff_wienerItoInt_tensorPow_gt`.

## Source correspondence

- `main.tex`:
  - `\label{th:chaoticgeneral}`: `chaosKernel`.
  - `\label{theorem:generalizedIPP}`: `generalized_malliavin_ibp_chaosKernel`,
    `generalized_malliavin_ibp`.
  - `\label{prop:derinIj}`: `iterDiff_wienerItoInt_tensorPow_le`,
    `iterDiff_wienerItoInt_tensorPow_gt`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal InnerProductSpace NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2209_01972

/-! ### 1. Chaos Kernels, Full-Space Malliavin IBP, and Derivatives on Tensor Powers -/

/-- Chaos coefficient kernel $f_j^F(x_1, \dots, x_j) := \mathbb{E}[D^j_{(x_1,\dots,x_j)} F]$. -/
def chaosKernel (j : ℕ) (F : ConfigX → ℝ) (x : Fin j → SpaceX) : ℝ :=
  ∫ ω, iterDiff x F ω ∂poissonP

/-- Definitional unfolding of `chaosKernel`. -/
lemma chaosKernel_def (j : ℕ) (F : ConfigX → ℝ) :
    chaosKernel j F = fun x ↦ ∫ ω, iterDiff x F ω ∂poissonP := (rfl)

@[simp, grind =] theorem chaosKernel_apply (j : ℕ) (F : ConfigX → ℝ) (x : Fin j → SpaceX) :
    chaosKernel j F x = ∫ ω, iterDiff x F ω ∂poissonP := (rfl)

/-- `chaosKernel j F` is symmetric in `(x_1, ..., x_j)`. -/
theorem isSymmetricFun_chaosKernel (j : ℕ) (F : ConfigX → ℝ) :
    IsSymmetricFun (chaosKernel j F) := by
  rw [isSymmetricFun_iff]; intro σ x; simp only [chaosKernel_apply, iterDiff_comp_equiv]

private lemma measurable_addFinset_pair' {n : ℕ} (J : Finset (Fin n)) :
    Measurable fun p : (Fin n → SpaceX) × ConfigX ↦ addFinset p.1 J p.2 := by
  have heq : (fun p : (Fin n → SpaceX) × ConfigX ↦ addFinset p.1 J p.2) =
      fun p ↦ addPoints (fun i : Fin J.card ↦ p.1 (J.orderEmbOfFin rfl i)) p.2 := by
    funext ⟨x, ω⟩; ext z
    simp only [addFinset_def, addPoints_def, PointConfig.pts_union, Set.mem_union,
      Finset.coe_image, Set.mem_image, Finset.mem_coe, Set.mem_range]
    refine or_congr_right ⟨fun ⟨k, hk, h⟩ ↦ ?_,
      fun ⟨i, h⟩ ↦ ⟨J.orderEmbOfFin rfl i, J.orderEmbOfFin_mem rfl i, h⟩⟩
    obtain ⟨i, hi⟩ := (J.orderIsoOfFin rfl).surjective ⟨k, hk⟩
    exact ⟨i, (congrArg (fun w : J ↦ x w.1) hi).trans h⟩
  have hm_proj : Measurable fun p : (Fin n → SpaceX) × ConfigX ↦
      (fun i : Fin J.card ↦ p.1 (J.orderEmbOfFin rfl i)) :=
    Measurable.of_eval fun i ↦ (measurable_pi_apply (J.orderEmbOfFin rfl i)).comp measurable_fst
  rw [heq]; exact (measurable_addPoints_pair J.card).comp (hm_proj.prodMk measurable_snd)

/-- Measurability of `chaosKernel j F` when `F` is measurable. -/
@[fun_prop] theorem measurable_chaosKernel (j : ℕ) {F : ConfigX → ℝ} (hF : Measurable F) :
    Measurable (chaosKernel j F) := by
  have hm_pair : Measurable fun p : (Fin j → SpaceX) × ConfigX ↦ iterDiff p.1 F p.2 := by
    rw [show (fun p : (Fin j → SpaceX) × ConfigX ↦ iterDiff p.1 F p.2) = fun p ↦
        ∑ J : Finset (Fin j), (-1 : ℝ) ^ (j - J.card) * F (addFinset p.1 J p.2) from
        funext fun ⟨x, ω⟩ ↦ iterDiff_eq_sum_powerset x F ω]
    exact Finset.measurable_sum Finset.univ fun J _ ↦
      measurable_const.mul (hF.comp (measurable_addFinset_pair' J))
  rw [chaosKernel_def]; exact hm_pair.stronglyMeasurable.integral_prod_right'.measurable

private lemma integral_mul_chaosKernel_rectMeasureTM (T M : ℝ≥0) (j : ℕ)
    {g : (Fin j → SpaceX) → ℝ} (hg : Measurable g) (hg2 : MemLp g 2 (rectMeasureTM T M j))
    {F : ConfigX → ℝ} (hF : Measurable F) (hF2 : MemLp F 2 poissonP) :
    (∫ x, g x * chaosKernel j F x ∂rectMeasureTM T M j) =
      ∫ ω, F ω * wienerItoIntTM T M j g ω ∂poissonP := by
  rw [← generalized_malliavin_ibp_TM T M j hg hg2 hF hF2,
    ← integral_prod_symm _ (integrable_mul_iterDiff T M j hg hg2 hF hF2),
    integral_prod _ (integrable_mul_iterDiff T M j hg hg2 hF hF2)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (integral_const_mul (g x) _).symm)

private lemma cs_bound_of_ibp {A B : ℝ} {F I : ConfigX → ℝ} (hA_nn : 0 ≤ A)
    (hF2 : MemLp F 2 poissonP) (hI2 : MemLp I 2 poissonP)
    (hle : A ≤ ∫ ω, F ω * I ω ∂poissonP) (hIsq : (∫ ω, (I ω) ^ 2 ∂poissonP) = B * A)
    (hB : 0 ≤ B) :
    A ≤ B * ∫ ω, (F ω) ^ 2 ∂poissonP := by
  let uF := hF2.toLp F
  let uI := hI2.toLp I
  have hinner : (∫ ω, F ω * I ω ∂poissonP) = ⟪uI, uF⟫_ℝ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hF2.coeFn_toLp, hI2.coeFn_toLp] with ω h1 h2; simp [uF, uI, h1, h2]
  have hnormF : ‖uF‖ ^ 2 = ∫ ω, (F ω) ^ 2 ∂poissonP := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hF2.coeFn_toLp] with ω h1; simp [uF, h1, sq]
  have hnormI : ‖uI‖ ^ 2 = B * A := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← hIsq]; refine integral_congr_ae ?_
    filter_upwards [hI2.coeFn_toLp] with ω h1; simp [uI, h1, sq]
  have hcs : A ≤ ‖uI‖ * ‖uF‖ :=
    hle.trans (hinner.le.trans ((le_abs_self _).trans (abs_real_inner_le_norm uI uF)))
  by_cases hA0 : A = 0
  · rw [hA0]; exact mul_nonneg hB (integral_nonneg fun ω ↦ sq_nonneg _)
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    have hsq_le : A ^ 2 ≤ (B * A) * ∫ ω, (F ω) ^ 2 ∂poissonP := by
      calc A ^ 2 ≤ (‖uI‖ * ‖uF‖) ^ 2 := pow_le_pow_left₀ hA_nn hcs 2
        _ = ‖uI‖ ^ 2 * ‖uF‖ ^ 2 := mul_pow _ _ 2
        _ = (B * A) * ∫ ω, (F ω) ^ 2 ∂poissonP := by rw [hnormI, hnormF]
    nlinarith

/-- **$L^2(\mathbb{X}^j)$-integrability of `chaosKernel j F`** for $F \in L^2(\mathbb{P})$. -/
theorem memLp_chaosKernel_two (j : ℕ) {F : ConfigX → ℝ} (hF : Measurable F)
    (hF2 : MemLp F 2 poissonP) :
    MemLp (chaosKernel j F) 2 (spaceMeasure j) := by
  have hck_meas := measurable_chaosKernel j hF
  have hck_symm := isSymmetricFun_chaosKernel j F
  let clamp (n : ℕ) (x : Fin j → SpaceX) : ℝ :=
    max (-(n : ℝ)) (min (n : ℝ) (chaosKernel j F x))
  have habs : ∀ (k : ℕ) (x : Fin j → SpaceX), |clamp k x| = min (k : ℝ) |chaosKernel j F x| := by
    intro k x; dsimp only [clamp]
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    rcases le_total 0 (chaosKernel j F x) with h0 | h0
    · have hmin_nn : 0 ≤ min (k : ℝ) (chaosKernel j F x) := le_min hk0 h0
      rw [max_eq_right (le_trans (by linarith) hmin_nn), abs_of_nonneg hmin_nn, abs_of_nonneg h0]
    · rw [min_eq_right (h0.trans hk0), abs_of_nonpos h0]
      rcases le_total (-(k : ℝ)) (chaosKernel j F x) with hk | hk
      · rw [max_eq_right hk, abs_of_nonpos h0, min_eq_right (by linarith)]
      · rw [max_eq_left hk, abs_neg, abs_of_nonneg hk0, min_eq_left (by linarith)]
  let fn : ℕ → (Fin j → SpaceX) → ℝ≥0∞ :=
    fun n x ↦ ENNReal.ofReal ((truncKernel (n : ℝ≥0) (n : ℝ≥0) j (clamp n) x) ^ 2)
  have hbd_n : ∀ n : ℕ, (∫⁻ x, fn n x ∂spaceMeasure j) ≤
      ENNReal.ofReal ((j.factorial : ℝ) * ∫ ω, (F ω) ^ 2 ∂poissonP) := fun n ↦ by
    let g := clamp n
    have hg_meas : Measurable g := measurable_const.max (measurable_const.min hck_meas)
    have hg_symm : IsSymmetricFun g := by
      rw [isSymmetricFun_iff]; intro σ x
      dsimp only [g, clamp]; rw [(isSymmetricFun_iff.mp hck_symm) σ x]
    have hg_lp : MemLp g 2 (rectMeasureTM (n : ℝ≥0) (n : ℝ≥0) j) :=
      MemLp.of_bound hg_meas.aestronglyMeasurable (n : ℝ)
        (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, habs n x]; exact min_le_left _ _)
    have hpwise : ∀ x, (g x) ^ 2 ≤ g x * chaosKernel j F x := fun x ↦ by
      dsimp only [g, clamp]
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      rcases lt_trichotomy (chaosKernel j F x) (-(n : ℝ)) with hlt | heq | hgt
      · rw [min_eq_right (hlt.le.trans (by linarith)), max_eq_left hlt.le]; nlinarith
      · rw [heq, min_eq_right (by linarith), max_self]; ring_nf; exact le_rfl
      · rcases le_total (chaosKernel j F x) (n : ℝ) with hle | hge
        · rw [min_eq_right hle, max_eq_right hgt.le]; ring_nf; exact le_rfl
        · rw [min_eq_left hge, max_eq_right (by linarith)]; nlinarith
    have hint_gck : Integrable (fun x ↦ g x * chaosKernel j F x)
        (rectMeasureTM (n : ℝ≥0) (n : ℝ≥0) j) := by
      simpa only [chaosKernel_apply, integral_const_mul] using
        (integrable_mul_iterDiff (n : ℝ≥0) (n : ℝ≥0) j hg_meas hg_lp hF hF2).integral_prod_left
    have hA_bound := cs_bound_of_ibp (integral_nonneg fun x ↦ sq_nonneg (g x)) hF2
      (memLp_wienerItoIntTM_two _ _ j hg_meas hg_lp)
      ((integral_mono hg_lp.integrable_sq hint_gck hpwise).trans_eq
        (integral_mul_chaosKernel_rectMeasureTM _ _ j hg_meas hg_lp hF hF2))
      (integral_sq_wienerItoIntTM _ _ j hg_symm hg_meas hg_lp) (Nat.cast_nonneg _)
    have hlhs_eq : (∫⁻ x, fn n x ∂spaceMeasure j) =
        ENNReal.ofReal (∫ x, (g x) ^ 2 ∂rectMeasureTM (n : ℝ≥0) (n : ℝ≥0) j) := by
      rw [ofReal_integral_eq_lintegral_ofReal hg_lp.integrable_sq
          (Filter.Eventually.of_forall fun x ↦ sq_nonneg _),
        rectMeasureTM_eq_restrict_rectBox,
        ← lintegral_indicator (measurableSet_rectBox (n : ℝ≥0) (n : ℝ≥0) j)]
      exact lintegral_congr fun x ↦ by
        dsimp only [fn, g]
        by_cases hx : x ∈ rectBox (n : ℝ≥0) (n : ℝ≥0) j <;> simp [truncKernel_apply, hx]
    rw [hlhs_eq]; exact ENNReal.ofReal_le_ofReal hA_bound
  have hmono : Monotone fn := fun m n hmn x ↦ ENNReal.ofReal_le_ofReal (by
    by_cases hx : x ∈ rectBox (m : ℝ≥0) (m : ℝ≥0) j
    · have hbox : x ∈ rectBox (n : ℝ≥0) (n : ℝ≥0) j := mem_rectBox_iff.mpr fun i ↦ by
        have hyi := (mem_rectBox_iff.mp hx) i; rw [mem_rectTM_iff] at hyi ⊢
        exact ⟨hyi.1.trans (by exact_mod_cast hmn), hyi.2.trans (by exact_mod_cast hmn)⟩
      rw [truncKernel_apply, truncKernel_apply, Set.indicator_of_mem hx, Set.indicator_of_mem hbox]
      exact sq_le_sq.mpr (by
        rw [habs m x, habs n x]; exact min_le_min_right _ (by exact_mod_cast hmn))
    · rw [truncKernel_apply, Set.indicator_of_notMem hx, zero_pow two_ne_zero]; exact sq_nonneg _)
  have hiSup : ∀ x, (⨆ n : ℕ, fn n x) = ‖chaosKernel j F x‖ₑ ^ 2 := fun x ↦ by
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    refine le_antisymm (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal ?_) ?_
    · by_cases hx : x ∈ rectBox (n : ℝ≥0) (n : ℝ≥0) j
      · rw [truncKernel_apply, Set.indicator_of_mem hx]; exact sq_le_sq.mpr (by
          rw [habs n x]; exact min_le_right _ _)
      · rw [truncKernel_apply, Set.indicator_of_notMem hx, zero_pow two_ne_zero]; exact sq_nonneg _
    · obtain ⟨B1, hB1⟩ := eventually_atTop.mp (eventually_mem_rectBox x)
      let N : ℕ := max B1 ⌈|chaosKernel j F x|⌉₊
      refine le_iSup_of_le N ?_
      have hx : x ∈ rectBox (N : ℝ≥0) (N : ℝ≥0) j := hB1 N (le_max_left _ _)
      have habsN : |chaosKernel j F x| ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_max_right B1 _)
      dsimp only [fn]; rw [truncKernel_apply, Set.indicator_of_mem hx]
      rw [show (clamp N x) ^ 2 = (chaosKernel j F x) ^ 2 from by
        rw [← sq_abs, ← sq_abs (chaosKernel j F x), habs N x, min_eq_right habsN]]
  have hfin : (∫⁻ x, ‖chaosKernel j F x‖ₑ ^ 2 ∂spaceMeasure j) ≤
      ENNReal.ofReal ((j.factorial : ℝ) * ∫ ω, (F ω) ^ 2 ∂poissonP) := by
    have hfn_eq : (fun x ↦ ‖chaosKernel j F x‖ₑ ^ 2) = fun x ↦ ⨆ n : ℕ, fn n x :=
      funext fun x ↦ (hiSup x).symm
    have hm_fn : ∀ n : ℕ, Measurable (fn n) := fun n ↦ ENNReal.measurable_ofReal.comp
      ((measurable_truncKernel (n : ℝ≥0) (n : ℝ≥0) j
        (measurable_const.max (measurable_const.min hck_meas))).pow_const 2)
    rw [hfn_eq, lintegral_iSup hm_fn hmono]
    exact iSup_le hbd_n
  rw [memLp_two_iff_integrable_sq hck_meas.aestronglyMeasurable]
  refine ⟨(hck_meas.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]; simp_rw [eNorm_pow]; exact hfin.trans_lt ENNReal.ofReal_lt_top

/-- **Generalized Malliavin integration-by-parts formula via `chaosKernel`** on $\mathbb{X}^j$:
for $F \in L^2(\mathbb{P})$ and $g \in L^2_s(\mathbb{X}^j)$,
$\int_{\mathbb{X}^j} g(x)\,f_j^F(x)\,dx = \mathbb{E}[F\,I_j(g)]$. -/
theorem generalized_malliavin_ibp_chaosKernel (j : ℕ) {g : (Fin j → SpaceX) → ℝ}
    (hg_symm : IsSymmetricFun g) (hg : Measurable g) (hg2 : MemLp g 2 (spaceMeasure j))
    {F : ConfigX → ℝ} (hF : Measurable F) (hF2 : MemLp F 2 poissonP) :
    (∫ x, g x * chaosKernel j F x ∂spaceMeasure j) =
      ∫ ω, F ω * wienerItoInt j g ω ∂poissonP := by
  have htL := tendsto_integral_rectMeasureTM j (hg.mul (measurable_chaosKernel j hF))
    (hg2.integrable_mul (memLp_chaosKernel_two j hF hF2))
  have htR := tendsto_integral_mul_of_eLpNorm_two (fun _ ↦ hF2) hF2 (by simp)
    (fun n ↦ memLp_wienerItoIntTM_two (n : ℝ≥0) (n : ℝ≥0) j hg
      (memLp_rectMeasureTM_of_spaceMeasure _ _ j hg2))
    (memLp_wienerItoInt_two j hg_symm hg hg2) (tendsto_eLpNorm_wienerItoIntTM j hg_symm hg hg2)
  have heq : (fun n : ℕ ↦ ∫ x, g x * chaosKernel j F x ∂rectMeasureTM (n : ℝ≥0) (n : ℝ≥0) j) =
      fun n : ℕ ↦ ∫ ω, F ω * wienerItoIntTM (n : ℝ≥0) (n : ℝ≥0) j g ω ∂poissonP :=
    funext fun n ↦ integral_mul_chaosKernel_rectMeasureTM (n : ℝ≥0) (n : ℝ≥0) j
      hg (memLp_rectMeasureTM_of_spaceMeasure _ _ j hg2) hF hF2
  exact tendsto_nhds_unique htL (heq ▸ htR)

/-- **Norm bound for `chaosKernel j F`** on $\mathbb{X}^j$:
$\int_{\mathbb{X}^j} f_j^F(x)^2\,dx \le j! \int_\Omega F(\omega)^2\,d\mathbb{P}(\omega)$. -/
theorem integral_sq_chaosKernel_le (j : ℕ) {F : ConfigX → ℝ} (hF : Measurable F)
    (hF2 : MemLp F 2 poissonP) :
    (∫ x, (chaosKernel j F x) ^ 2 ∂spaceMeasure j) ≤
      (j.factorial : ℝ) * ∫ ω, (F ω) ^ 2 ∂poissonP := by
  have hg_symm := isSymmetricFun_chaosKernel j F
  have hg_meas := measurable_chaosKernel j hF
  have hg_lp := memLp_chaosKernel_two j hF hF2
  exact cs_bound_of_ibp (integral_nonneg fun x ↦ sq_nonneg _) hF2
    (memLp_wienerItoInt_two j hg_symm hg_meas hg_lp)
    (by simpa only [sq] using
      (generalized_malliavin_ibp_chaosKernel j hg_symm hg_meas hg_lp hF hF2).le)
    (integral_sq_wienerItoInt j hg_symm hg_meas hg_lp) (Nat.cast_nonneg _)

/-- **Generalized Malliavin integration-by-parts formula** on $\mathbb{X}^j$: when
$(x, \omega) \mapsto g(x)\,D^j_x F(\omega)$ is integrable on $\mathbb{X}^j \times \Omega$,
$\mathbb{E}[\int_{\mathbb{X}^j} g(x)\,D^j_x F\,dx] = \mathbb{E}[F\,I_j(g)]$. -/
theorem generalized_malliavin_ibp (j : ℕ) {g : (Fin j → SpaceX) → ℝ}
    (hg_symm : IsSymmetricFun g) (hg : Measurable g) (hg2 : MemLp g 2 (spaceMeasure j))
    {F : ConfigX → ℝ} (hF : Measurable F) (hF2 : MemLp F 2 poissonP)
    (hint : Integrable (fun p : (Fin j → SpaceX) × ConfigX ↦ g p.1 * iterDiff p.1 F p.2)
      ((spaceMeasure j).prod poissonP)) :
    (∫ ω, (∫ x, g x * iterDiff x F ω ∂spaceMeasure j) ∂poissonP) =
      ∫ ω, F ω * wienerItoInt j g ω ∂poissonP := by
  rw [← integral_prod_symm _ hint, integral_prod _ hint,
    ← generalized_malliavin_ibp_chaosKernel j hg_symm hg hg2 hF hF2]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ integral_const_mul (g x) _)

private lemma spaceMeasure_zero : spaceMeasure 0 = Measure.dirac Fin.elim0 := by
  simpa [spaceMeasure_def, MeasurableEquiv.map_map_symm,
    Measure.map_dirac' (MeasurableEquiv.ofUniqueOfUnique (Fin 0 → SpaceX) Unit).symm.measurable,
    Subsingleton.elim
      ((MeasurableEquiv.ofUniqueOfUnique (Fin 0 → SpaceX) Unit).symm ()) Fin.elim0]
    using congrArg (fun ν ↦ ν.map (MeasurableEquiv.ofUniqueOfUnique (Fin 0 → SpaceX) Unit).symm)
      (measurePreserving_pi_empty (fun _ : Fin 0 ↦ lebesgueX)).map_eq

/-- If $h \in L^2(\mathbb{X})$, then $h^{\otimes j} \in L^2(\mathbb{X}^j)$ and
$\int_{\mathbb{X}^j} (h^{\otimes j}(x))^2\,dx = (\int_{\mathbb{X}} h(z)^2\,dz)^j$. -/
theorem memLp_tensorPow_two {h : SpaceX → ℝ} (hh : Measurable h) (hh2 : MemLp h 2 lebesgueX)
    (j : ℕ) :
    MemLp (tensorPow h j) 2 (spaceMeasure j) ∧
      (∫ x, (tensorPow h j x) ^ 2 ∂spaceMeasure j) = (∫ z, (h z) ^ 2 ∂lebesgueX) ^ j := by
  induction j with
  | zero =>
    rw [spaceMeasure_zero]
    exact ⟨(memLp_two_iff_integrable_sq (measurable_tensorPow hh 0).aestronglyMeasurable).mpr
      (integrable_dirac (by simp)), by rw [integral_dirac]; simp⟩
  | succ m ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ SpaceX) 0
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ lebesgueX) 0
    have hdecomp : ∀ p : SpaceX × (Fin m → SpaceX),
        (tensorPow h (m + 1) (e.symm p)) ^ 2 = (h p.1) ^ 2 * (tensorPow h m p.2) ^ 2 := by
      rintro ⟨z, y⟩
      simp only [tensorPow_apply, Fin.prod_univ_succ, e, MeasurableEquiv.piFinSuccAbove,
        Fin.insertNthEquiv]
      change (h z * ∏ i : Fin m, h (y i)) ^ 2 = (h z) ^ 2 * (∏ i : Fin m, h (y i)) ^ 2; ring
    have hint_prod := hh2.integrable_sq.mul_prod ih.1.integrable_sq
    have hint_sq : Integrable (fun x : Fin (m + 1) → SpaceX ↦ (tensorPow h (m + 1) x) ^ 2)
        (spaceMeasure (m + 1)) := by
      rw [spaceMeasure_def]
      refine (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mp ?_
      rw [← spaceMeasure_def]
      exact hint_prod.congr (Filter.Eventually.of_forall fun p ↦ (hdecomp p).symm)
    refine ⟨(memLp_two_iff_integrable_sq
      (measurable_tensorPow hh (m + 1)).aestronglyMeasurable).mpr hint_sq, ?_⟩
    rw [spaceMeasure_def,
      ← hmp.symm.integral_comp' (fun x : Fin (m + 1) → SpaceX ↦ (tensorPow h (m + 1) x) ^ 2),
      ← spaceMeasure_def, integral_congr_ae (Filter.Eventually.of_forall hdecomp),
      integral_prod_mul (f := fun z ↦ (h z) ^ 2) (g := fun y ↦ (tensorPow h m y) ^ 2),
      ih.2, pow_succ']

private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_iterDiff_wienerItoIntTM_tensorPow {h : SpaceX → ℝ} (hh : Measurable h)
    (hh2 : MemLp h 2 lebesgueX) (j : ℕ) {k : ℕ} (x : Fin k → SpaceX)
    (hx_inj : Function.Injective x) :
    ∀ᵐ ω ∂poissonP,
      (∀ i, x i ∉ ω.pts) ∧
      (∀ m ≤ j, Tendsto (fun n : ℕ ↦ wienerItoIntTM (n : ℝ≥0) (n : ℝ≥0) m (tensorPow h m) ω)
        atTop (𝓝 (wienerItoInt m (tensorPow h m) ω))) ∧
      Tendsto (fun n : ℕ ↦ iterDiff x (wienerItoIntTM (n : ℝ≥0) (n : ℝ≥0) j (tensorPow h j)) ω)
        atTop (𝓝 (iterDiff x (wienerItoInt j (tensorPow h j)) ω)) := by
  have hae_conv : ∀ᵐ ω ∂poissonP, ∀ m : Fin (j + 1),
      Tendsto (fun n : ℕ ↦ wienerItoIntTM (n : ℝ≥0) (n : ℝ≥0) m.1 (tensorPow h m.1) ω)
        atTop (𝓝 (wienerItoInt m.1 (tensorPow h m.1) ω)) :=
    ae_all_iff.mpr fun m ↦ ae_tendsto_wienerItoIntTM m.1
      (isSymmetricFun_tensorPow h m.1) (measurable_tensorPow hh m.1)
      (memLp_tensorPow_two hh hh2 m.1).1
  filter_upwards [ae_poissonP_notMem_pts x, hae_conv] with ω hxω hconv_fin
  have hconv : ∀ m ≤ j,
      Tendsto (fun n : ℕ ↦ wienerItoIntTM (n : ℝ≥0) (n : ℝ≥0) m (tensorPow h m) ω)
        atTop (𝓝 (wienerItoInt m (tensorPow h m) ω)) :=
    fun m hm ↦ hconv_fin ⟨m, Nat.lt_succ_of_le hm⟩
  refine ⟨hxω, hconv, ?_⟩
  have hJ : ∀ (J : Finset (Fin k)) (m : ℕ), m ≤ j → ∃ c : ℝ,
      Tendsto (fun n : ℕ ↦
        wienerItoIntTM (n : ℝ≥0) (n : ℝ≥0) m (tensorPow h m) (addFinset x J ω)) atTop (𝓝 c) := by
    intro J; classical
    induction J using Finset.induction_on with
    | empty => intro m hm; simpa only [addFinset_empty] using ⟨_, hconv m hm⟩
    | insert i s hi ih =>
      intro m hm
      have hpts_eq : addFinset x (insert i s) ω = addOnePoint (x i) (addFinset x s ω) := by
        ext z; simp only [addFinset_def, addOnePoint_def, PointConfig.pts_union,
          PointConfig.pts_insertPt, Set.mem_union, Set.mem_insert_iff, Finset.coe_insert,
          Finset.coe_image, Set.image_insert_eq]; tauto
      have hnot : x i ∉ (addFinset x s ω).pts := by
        simp only [addFinset_def, PointConfig.pts_union, Set.mem_union, Finset.coe_image,
          Set.mem_image, Finset.mem_coe]
        rintro (hω | ⟨r, hr, hrx⟩)
        · exact hxω i hω
        · exact hi (hx_inj hrx.symm ▸ hr)
      rcases m with _ | d
      · exact ⟨tensorPow h 0 Fin.elim0, by simp [wienerItoIntTM_zero]⟩
      · obtain ⟨c1, hc1⟩ := ih (d + 1) hm
        obtain ⟨c0, hc0⟩ := ih d (Nat.le_of_succ_le hm)
        refine ⟨c1 + ((d + 1 : ℕ) : ℝ) * h (x i) * c0, (hc1.add (hc0.const_mul _)).congr' ?_⟩
        refine eventually_atTop.mpr ⟨max ⌈(x i).1⌉₊ ⌈(x i).2⌉₊, fun n hn ↦ ?_⟩
        have hxi_mem : x i ∈ rectTM (n : ℝ≥0) (n : ℝ≥0) := by
          rw [mem_rectTM_iff]
          exact ⟨(Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans hn),
            (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)⟩
        have hdiff := diffOne_wienerItoIntTM_tensorPow hxi_mem hnot h (d + 1)
        dsimp only at hdiff; rw [diffOne_def] at hdiff; rw [hpts_eq]; linarith
  simp_rw [iterDiff_eq_sum_powerset]
  refine tendsto_sum_finset Finset.univ fun J _ ↦ ?_
  obtain ⟨c, hc⟩ := hJ J j le_rfl
  rw [wienerItoInt_def, hc.limUnder_eq]
  exact hc.const_mul _

/-- **Iterated Malliavin derivative of `wienerItoInt j (tensorPow h j)` for $k \le j$**:
for $h \in L^2(\mathbb{X})$ and pairwise distinct $(x_1, \dots, x_k) \in \mathbb{X}^k$,
$D^k_{(x_1,\dots,x_k)} I_j(h^{\otimes j}) =
\frac{j!}{(j-k)!} I_{j-k}(h^{\otimes (j-k)}) \prod_{i=1}^k h(x_i)$ $\mathbb{P}$-a.s. -/
theorem iterDiff_wienerItoInt_tensorPow_le {h : SpaceX → ℝ} (hh : Measurable h)
    (hh2 : MemLp h 2 lebesgueX) {j k : ℕ} (hkj : k ≤ j)
    (x : Fin k → SpaceX) (hx_inj : Function.Injective x) :
    ∀ᵐ ω ∂poissonP,
      iterDiff x (wienerItoInt j (tensorPow h j)) ω =
        ((j.factorial / (j - k).factorial : ℕ) : ℝ) *
          wienerItoInt (j - k) (tensorPow h (j - k)) ω * ∏ i : Fin k, h (x i) := by
  filter_upwards [tendsto_iterDiff_wienerItoIntTM_tensorPow hh hh2 j x hx_inj] with ω
    ⟨hxω, hconv, htL⟩
  have hev : (fun n : ℕ ↦ ((j.factorial / (j - k).factorial : ℕ) : ℝ) *
      wienerItoIntTM (n : ℝ≥0) (n : ℝ≥0) (j - k) (tensorPow h (j - k)) ω *
        ∏ i : Fin k, h (x i)) =ᶠ[atTop]
      fun n : ℕ ↦ iterDiff x (wienerItoIntTM (n : ℝ≥0) (n : ℝ≥0) j (tensorPow h j)) ω := by
    filter_upwards [eventually_mem_rectBox x] with n hxR
    exact (iterDiff_wienerItoIntTM_tensorPow_le h hkj x hx_inj
      (mem_rectBox_iff.mp hxR) hxω).symm
  exact tendsto_nhds_unique htL
    ((((hconv (j - k) (Nat.sub_le j k)).const_mul _).mul_const _).congr' hev)

/-- **Iterated Malliavin derivative of `wienerItoInt j (tensorPow h j)` for $k > j$**:
for $h \in L^2(\mathbb{X})$ and pairwise distinct $(x_1, \dots, x_k) \in \mathbb{X}^k$,
$D^k_{(x_1,\dots,x_k)} I_j(h^{\otimes j}) = 0$ $\mathbb{P}$-a.s. -/
theorem iterDiff_wienerItoInt_tensorPow_gt {h : SpaceX → ℝ} (hh : Measurable h)
    (hh2 : MemLp h 2 lebesgueX) {j k : ℕ} (hjk : j < k)
    (x : Fin k → SpaceX) (hx_inj : Function.Injective x) :
    ∀ᵐ ω ∂poissonP,
      iterDiff x (wienerItoInt j (tensorPow h j)) ω = 0 := by
  filter_upwards [tendsto_iterDiff_wienerItoIntTM_tensorPow hh hh2 j x hx_inj] with ω
    ⟨hxω, _, htL⟩
  have hev : (fun _ : ℕ ↦ (0 : ℝ)) =ᶠ[atTop]
      fun n : ℕ ↦ iterDiff x (wienerItoIntTM (n : ℝ≥0) (n : ℝ≥0) j (tensorPow h j)) ω := by
    filter_upwards [eventually_mem_rectBox x] with n hxR
    exact (iterDiff_wienerItoIntTM_tensorPow_gt h hjk x hx_inj
      (mem_rectBox_iff.mp hxR) hxω).symm
  exact tendsto_nhds_unique htL (tendsto_const_nhds.congr' hev)

end Papers.arxiv_2209_01972
