module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Owen Shen, "Online Regenerative Learning", arXiv:2209.08657 (v1), https://arxiv.org/abs/2209.08657.
Original paper copyright (c) 2022 Owen Shen, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2209_08657.RegretDefinitions

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Stagewise Lagrangian and Proposition R1

Formalization of the stagewise Lagrangian `stageLagrangian` and Proposition `\ref{R1}` from
Section 4 of Owen Shen, *Online Regenerative Learning* (`arXiv:2209.08657v1`), under standard Lean
axioms: pathwise and expected offline-dual upper bounds (`prop_R1_dual_upper_pathwise`,
`prop_R1_dual_upper`), pointwise maximality at `pStar` (`prop_R1_max`), and expected quadratic
upper bound under conditional survival Lipschitzness (`prop_R1_quad_upper`,
`prop_R1_quad_upper_sub`).

## Source correspondence
- `main.tex` (`arXiv:2209.08657v1`):
  - Prop. `\ref{R1}` (L641–657, L1488–1516): `stageLagrangian`, `prop_R1_dual_upper_pathwise`,
    `prop_R1_dual_upper`, `prop_R1_max`, `prop_R1_quad_upper`, `prop_R1_quad_upper_sub`.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_08657

open Finset Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

private lemma measureReal_Ioc_le_abs_Ioi_sl {ν : Measure ℝ} [IsProbabilityMeasure ν] (u v : ℝ) :
    ν.real (Set.Ioc u v) ≤ |(ν (Set.Ioi u)).toReal - (ν (Set.Ioi v)).toReal| := by
  rcases le_or_gt v u with hvu | huv
  · rw [Set.Ioc_eq_empty (not_lt.mpr hvu), measureReal_empty]; exact abs_nonneg _
  · have hunion : Set.Ioi u = Set.Ioc u v ∪ Set.Ioi v := by
      ext r; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      exact ⟨fun h ↦ (le_or_gt r v).imp (fun hr ↦ ⟨h, hr⟩) id, fun h ↦ h.elim And.left huv.trans⟩
    have hadd : ν.real (Set.Ioi u) = ν.real (Set.Ioc u v) + ν.real (Set.Ioi v) := by
      rw [hunion]
      exact measureReal_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2)
        measurableSet_Ioi
    simp only [Measure.real] at hadd ⊢
    exact (by linarith : (ν (Set.Ioc u v)).toReal =
      (ν (Set.Ioi u)).toReal - (ν (Set.Ioi v)).toReal) ▸ le_abs_self _

/-! ### 2. Stagewise Lagrangian and Proposition R1 -/

section StageLagrangianAndR1

variable {m n : ℕ}

/-- Stagewise Lagrangian `g_t(p) = r I(r > ⟪a, p⟫) + ⟪d - a I(r > ⟪a, p⟫), pStar⟫`. -/
def stageLagrangian (d pStar a : EuclideanSpace ℝ (Fin m)) (r : ℝ)
    (p : EuclideanSpace ℝ (Fin m)) : ℝ :=
  r * (if ⟪a, p⟫_ℝ < r then (1 : ℝ) else 0) +
    ⟪d - (if ⟪a, p⟫_ℝ < r then (1 : ℝ) else 0) • a, pStar⟫_ℝ

theorem stageLagrangian_def (d pStar a : EuclideanSpace ℝ (Fin m)) (r : ℝ)
    (p : EuclideanSpace ℝ (Fin m)) :
    stageLagrangian d pStar a r p = r * (if ⟪a, p⟫_ℝ < r then (1 : ℝ) else 0) +
      ⟪d - (if ⟪a, p⟫_ℝ < r then (1 : ℝ) else 0) • a, pStar⟫_ℝ := by rfl

/-- At `p = pStar`, `stageLagrangian d pStar a r pStar` equals `olpH d pStar a r`. -/
@[simp]
theorem stageLagrangian_self (d pStar a : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    stageLagrangian d pStar a r pStar = olpH d pStar a r := by
  rw [stageLagrangian_def, olpH_def, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
  by_cases h : ⟪a, pStar⟫_ℝ < r
  · simp [h, max_eq_left (sub_pos.mpr h).le]; ring
  · simp [h, max_eq_right (sub_nonpos.mpr (not_lt.mp h))]

/-- Exact pointwise difference identity for `stageLagrangian`. -/
theorem stageLagrangian_self_sub (d pStar a : EuclideanSpace ℝ (Fin m)) (r : ℝ)
    (p : EuclideanSpace ℝ (Fin m)) :
    stageLagrangian d pStar a r pStar - stageLagrangian d pStar a r p =
      (r - ⟪a, pStar⟫_ℝ) *
        ((if ⟪a, pStar⟫_ℝ < r then (1 : ℝ) else 0) - (if ⟪a, p⟫_ℝ < r then (1 : ℝ) else 0)) := by
  simp only [stageLagrangian_def, inner_sub_left, inner_smul_left, RCLike.conj_to_real]; ring

/-- Pointwise nonnegativity `0 ≤ g(p*) - g(p)` for arbitrary `d, pStar, a, r, p`. -/
theorem stageLagrangian_self_sub_nonneg (d pStar a : EuclideanSpace ℝ (Fin m)) (r : ℝ)
    (p : EuclideanSpace ℝ (Fin m)) :
    0 ≤ stageLagrangian d pStar a r pStar - stageLagrangian d pStar a r p := by
  rw [stageLagrangian_self_sub]
  by_cases h1 : ⟪a, pStar⟫_ℝ < r <;> by_cases h2 : ⟪a, p⟫_ℝ < r <;>
    simp only [h1, h2, ↓reduceIte] <;> nlinarith

theorem stageLagrangian_le_self (d pStar a : EuclideanSpace ℝ (Fin m)) (r : ℝ)
    (p : EuclideanSpace ℝ (Fin m)) :
    stageLagrangian d pStar a r p ≤ stageLagrangian d pStar a r pStar :=
  sub_nonneg.mp (stageLagrangian_self_sub_nonneg d pStar a r p)

/-- Pointwise upper bound `g(p*) - g(p) ≤ |⟪a, p - p*⟫|`. -/
theorem stageLagrangian_self_sub_le_abs_inner (d pStar a : EuclideanSpace ℝ (Fin m)) (r : ℝ)
    (p : EuclideanSpace ℝ (Fin m)) :
    stageLagrangian d pStar a r pStar - stageLagrangian d pStar a r p ≤ |⟪a, p - pStar⟫_ℝ| := by
  rw [stageLagrangian_self_sub, inner_sub_right]
  by_cases h1 : ⟪a, pStar⟫_ℝ < r <;> by_cases h2 : ⟪a, p⟫_ℝ < r <;>
    simp only [h1, h2, ↓reduceIte]
  · simp [abs_nonneg]
  · exact (show r - ⟪a, pStar⟫_ℝ ≤ ⟪a, p⟫_ℝ - ⟪a, pStar⟫_ℝ by linarith [not_lt.mp h2]).trans_eq
      (by ring) |>.trans_eq' (by simp [sub_zero]) |>.trans (le_abs_self _)
  · simpa [abs_sub_comm] using (show (r - ⟪a, pStar⟫_ℝ) * (0 - 1) ≤
      ⟪a, pStar⟫_ℝ - ⟪a, p⟫_ℝ by linarith).trans (le_abs_self _)
  · simp [abs_nonneg]

theorem measurable_stageLagrangian_unc (d pStar : EuclideanSpace ℝ (Fin m)) :
    Measurable (fun w : (EuclideanSpace ℝ (Fin m) × ℝ) × EuclideanSpace ℝ (Fin m) ↦
      stageLagrangian d pStar w.1.1 w.1.2 w.2) := by
  simp_rw [stageLagrangian_def]
  have hind : Measurable (fun w : (EuclideanSpace ℝ (Fin m) × ℝ) × EuclideanSpace ℝ (Fin m) ↦
      if ⟪w.1.1, w.2⟫_ℝ < w.1.2 then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_lt (continuous_inner.measurable.comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      (measurable_snd.comp measurable_fst)) measurable_const measurable_const
  exact ((measurable_snd.comp measurable_fst).mul hind).add (continuous_inner.measurable.comp
    ((measurable_const.sub (hind.smul (measurable_fst.comp measurable_fst))).prodMk
      measurable_const))

theorem measurable_stageLagrangian (d pStar p : EuclideanSpace ℝ (Fin m)) :
    Measurable (fun z : EuclideanSpace ℝ (Fin m) × ℝ ↦ stageLagrangian d pStar z.1 z.2 p) :=
  (measurable_stageLagrangian_unc d pStar).comp (measurable_id.prodMk measurable_const)

theorem measurable_stageLagrangian_snd (d pStar a p : EuclideanSpace ℝ (Fin m)) :
    Measurable (fun r : ℝ ↦ stageLagrangian d pStar a r p) :=
  (measurable_stageLagrangian d pStar p).comp (measurable_const.prodMk measurable_id)

theorem integrable_stageLagrangian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (d pStar p : EuclideanSpace ℝ (Fin m))
    {a : Ω → EuclideanSpace ℝ (Fin m)} {r : Ω → ℝ} (ha : Integrable a μ) (hr : Integrable r μ) :
    Integrable (fun ω ↦ stageLagrangian d pStar (a ω) (r ω) p) μ := by
  refine Integrable.mono' ((hr.norm.add (ha.norm.smul ‖pStar‖)).add
      (integrable_const |⟪d, pStar⟫_ℝ|)) ((measurable_stageLagrangian d pStar p).comp_aemeasurable
      (ha.aemeasurable.prodMk hr.aemeasurable)).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [stageLagrangian_def, inner_sub_left, inner_smul_left, RCLike.conj_to_real, Real.norm_eq_abs]
  dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : |r ω * (if ⟪a ω, p⟫_ℝ < r ω then (1 : ℝ) else 0)| ≤ |r ω| := by
    rw [abs_mul]; split_ifs <;> simp [abs_nonneg]
  have h2 : |(if ⟪a ω, p⟫_ℝ < r ω then (1 : ℝ) else 0) * ⟪a ω, pStar⟫_ℝ| ≤ ‖a ω‖ * ‖pStar‖ := by
    rw [abs_mul]; split_ifs <;> simp [abs_real_inner_le_norm, mul_nonneg (norm_nonneg _)
      (norm_nonneg _)]
  linarith [abs_add_le (r ω * if ⟪a ω, p⟫_ℝ < r ω then (1 : ℝ) else 0)
    (⟪d, pStar⟫_ℝ - (if ⟪a ω, p⟫_ℝ < r ω then (1 : ℝ) else 0) * ⟪a ω, pStar⟫_ℝ),
    abs_sub ⟪d, pStar⟫_ℝ ((if ⟪a ω, p⟫_ℝ < r ω then (1 : ℝ) else 0) * ⟪a ω, pStar⟫_ℝ),
    Real.norm_eq_abs (r ω)]

/-- **Proposition R1(1) (pathwise)**:
`offlineOptRev a r d ≤ ∑ t, stageLagrangian d pStar (a t) (r t) pStar`. -/
theorem prop_R1_dual_upper_pathwise (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ)
    {d pStar : EuclideanSpace ℝ (Fin m)} (hd : ∀ i, 0 ≤ d i) (hp : ∀ i, 0 ≤ pStar i) :
    offlineOptRev a r d ≤ ∑ t : Fin n, stageLagrangian d pStar (a t) (r t) pStar := by
  simp_rw [stageLagrangian_self]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using offlineOptRev_le_sum_abs a r hd
  · calc offlineOptRev a r d ≤ (n : ℝ) * olpDualObj d a r pStar :=
          offlineOptRev_le_mul_olpDualObj hn hd hp
      _ = ∑ t : Fin n, olpH d pStar (a t) (r t) := by
          rw [olpDualObj_eq_avg_olpH hn]
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hn0]

/-- **Proposition R1(1) (expected)**: `E[R_n^*] ≤ ∑ t, E[g_t(p*)]`. -/
theorem prop_R1_dual_upper {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (a : Fin n → Ω → EuclideanSpace ℝ (Fin m)) (r : Fin n → Ω → ℝ)
    {d pStar : EuclideanSpace ℝ (Fin m)} (hd : ∀ i, 0 < d i) (hp : ∀ i, 0 ≤ pStar i)
    (ha : ∀ t : Fin n, Integrable (a t) μ) (hr : ∀ t : Fin n, Integrable (r t) μ) :
    ∫ ω, offlineOptRev (fun t ↦ a t ω) (fun t ↦ r t ω) d ∂μ ≤
      ∑ t : Fin n, ∫ ω, stageLagrangian d pStar (a t ω) (r t ω) pStar ∂μ := by
  let a' : Fin n → Ω → EuclideanSpace ℝ (Fin m) := fun t ↦ (ha t).aemeasurable.mk (a t)
  let r' : Fin n → Ω → ℝ := fun t ↦ (hr t).aemeasurable.mk (r t)
  have hae : ∀ᵐ ω ∂μ, (fun t ↦ a t ω) = (fun t ↦ a' t ω) ∧
      (fun t ↦ r t ω) = (fun t ↦ r' t ω) := by
    filter_upwards [ae_all_iff.mpr fun t ↦ (ha t).aemeasurable.ae_eq_mk,
      ae_all_iff.mpr fun t ↦ (hr t).aemeasurable.ae_eq_mk] with ω hωa hωr
    exact ⟨funext hωa, funext hωr⟩
  have hm_off : Measurable (fun ω ↦ offlineOptRev (fun t ↦ a' t ω) (fun t ↦ r' t ω) d) :=
    (measurable_offlineOptRev hd).comp
      ((measurable_pi_iff.mpr fun t ↦ (ha t).aemeasurable.measurable_mk).prodMk
        (measurable_pi_iff.mpr fun t ↦ (hr t).aemeasurable.measurable_mk))
  have hint_off : Integrable (fun ω ↦ offlineOptRev (fun t ↦ a t ω) (fun t ↦ r t ω) d) μ :=
    Integrable.mono' (integrable_finsetSum Finset.univ fun t _ ↦ (hr t).norm)
      (hm_off.aestronglyMeasurable.congr (hae.mono fun ω ⟨h1, h2⟩ ↦ by dsimp only; rw [h1, h2]))
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (offlineOptRev_nonneg _ _ fun i ↦ (hd i).le)]
        exact (offlineOptRev_le_sum_abs _ _ fun i ↦ (hd i).le).trans
          (by simp only [Real.norm_eq_abs, le_refl]))
  calc ∫ ω, offlineOptRev (fun t ↦ a t ω) (fun t ↦ r t ω) d ∂μ
      ≤ ∫ ω, ∑ t : Fin n, stageLagrangian d pStar (a t ω) (r t ω) pStar ∂μ :=
        integral_mono hint_off (integrable_finsetSum Finset.univ fun t _ ↦
          integrable_stageLagrangian d pStar pStar (ha t) (hr t)) fun ω ↦
          prop_R1_dual_upper_pathwise _ _ (fun i ↦ (hd i).le) hp
    _ = ∑ t : Fin n, ∫ ω, stageLagrangian d pStar (a t ω) (r t ω) pStar ∂μ :=
        MeasureTheory.integral_finsetSum Finset.univ fun t _ ↦
          integrable_stageLagrangian d pStar pStar (ha t) (hr t)

/-- **Proposition R1(2)**: `E[g_t(p)] ≤ E[g_t(p*)]`. -/
theorem prop_R1_max {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (d p pStar : EuclideanSpace ℝ (Fin m)) {a : Ω → EuclideanSpace ℝ (Fin m)} {r : Ω → ℝ}
    (ha : Integrable a μ) (hr : Integrable r μ) :
    ∫ ω, stageLagrangian d pStar (a ω) (r ω) p ∂μ ≤
      ∫ ω, stageLagrangian d pStar (a ω) (r ω) pStar ∂μ :=
  integral_mono (integrable_stageLagrangian d pStar p ha hr)
    (integrable_stageLagrangian d pStar pStar ha hr) fun ω ↦
      stageLagrangian_le_self d pStar (a ω) (r ω) p

private lemma stageLagrangian_self_sub_integral_le_of_dens {m : ℕ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (d p pStar x : EuclideanSpace ℝ (Fin m)) {muDens : ℝ}
    (hdens : |((ν (Set.Ioi ⟪x, p⟫_ℝ)).toReal - (ν (Set.Ioi ⟪x, pStar⟫_ℝ)).toReal)| ≤
      muDens * |⟪x, p⟫_ℝ - ⟪x, pStar⟫_ℝ|) :
    ∫ y, (stageLagrangian d pStar x y pStar - stageLagrangian d pStar x y p) ∂ν ≤
      muDens * |⟪x, p⟫_ℝ - ⟪x, pStar⟫_ℝ| ^ 2 := by
  let u := ⟪x, p⟫_ℝ; let uStar := ⟪x, pStar⟫_ℝ; let lo := min u uStar; let hi := max u uStar
  have hf_int : Integrable (fun y ↦
      stageLagrangian d pStar x y pStar - stageLagrangian d pStar x y p) ν :=
    Integrable.of_bound ((measurable_stageLagrangian_snd d pStar x pStar).sub
      (measurable_stageLagrangian_snd d pStar x p)).aestronglyMeasurable |u - uStar|
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (stageLagrangian_self_sub_nonneg _ _ _ _ _)]
        exact (stageLagrangian_self_sub_le_abs_inner _ _ _ _ _).trans_eq (by rw [inner_sub_right]))
  have hpt_y (y : ℝ) : stageLagrangian d pStar x y pStar - stageLagrangian d pStar x y p ≤
      (Set.Ioc lo hi).indicator (fun _ ↦ |u - uStar|) y := by
    by_cases hy : y ∈ Set.Ioc lo hi
    · rw [Set.indicator_of_mem hy]
      exact (stageLagrangian_self_sub_le_abs_inner _ _ _ _ _).trans_eq (by rw [inner_sub_right])
    · rw [Set.indicator_of_notMem hy, stageLagrangian_self_sub]
      rcases le_or_gt y lo with hle | hgt
      · have h1 : ¬ ⟪x, pStar⟫_ℝ < y := not_lt.mpr (hle.trans (min_le_right _ _))
        have h2 : ¬ ⟪x, p⟫_ℝ < y := not_lt.mpr (hle.trans (min_le_left _ _))
        simp [h1, h2]
      · have hhi : hi < y := by by_contra hle; exact hy ⟨hgt, not_lt.mp hle⟩
        have h1 : ⟪x, pStar⟫_ℝ < y := lt_of_le_of_lt (le_max_right _ _) hhi
        have h2 : ⟪x, p⟫_ℝ < y := lt_of_le_of_lt (le_max_left _ _) hhi
        simp [h1, h2]
  calc ∫ y, (stageLagrangian d pStar x y pStar - stageLagrangian d pStar x y p) ∂ν
      ≤ ∫ y, (Set.Ioc lo hi).indicator (fun _ ↦ |u - uStar|) y ∂ν :=
        integral_mono hf_int ((integrable_const _).indicator measurableSet_Ioc) hpt_y
    _ = ν.real (Set.Ioc lo hi) * |u - uStar| := by
        rw [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul]
    _ ≤ (muDens * |u - uStar|) * |u - uStar| := by
        refine mul_le_mul_of_nonneg_right ((measureReal_Ioc_le_abs_Ioi_sl lo hi).trans ?_)
          (abs_nonneg _)
        rcases le_total u uStar with hu | hu
        · simpa [lo, hi, min_eq_left hu, max_eq_right hu] using hdens
        · simpa [lo, hi, min_eq_right hu, max_eq_left hu, abs_sub_comm] using hdens
    _ = muDens * |u - uStar| ^ 2 := by ring

/-- **Proposition R1(3) (difference form)**: under conditional upper survival Lipschitzness
and `‖a‖ ≤ abar` a.s., `E[g(p*) - g(p)] ≤ muDens * abar^2 * ‖p* - p‖^2`. -/
theorem prop_R1_quad_upper {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (d p pStar : EuclideanSpace ℝ (Fin m)) {a : Ω → EuclideanSpace ℝ (Fin m)} {r : Ω → ℝ}
    (ha_meas : AEMeasurable a μ) (hr_meas : AEMeasurable r μ)
    {muDens abar : ℝ} (hmuDens : 0 ≤ muDens) (ha_bdd : ∀ᵐ ω ∂μ, ‖a ω‖ ≤ abar)
    (hdens : ∀ᵐ x ∂(μ.map a),
      |((condDistrib r a μ x) (Set.Ioi ⟪x, p⟫_ℝ)).toReal -
        ((condDistrib r a μ x) (Set.Ioi ⟪x, pStar⟫_ℝ)).toReal| ≤
        muDens * |⟪x, p - pStar⟫_ℝ|) :
    ∫ ω, (stageLagrangian d pStar (a ω) (r ω) pStar -
        stageLagrangian d pStar (a ω) (r ω) p) ∂μ ≤ muDens * abar ^ 2 * ‖pStar - p‖ ^ 2 := by
  let f : EuclideanSpace ℝ (Fin m) → ℝ → ℝ := fun x y ↦
    stageLagrangian d pStar x y pStar - stageLagrangian d pStar x y p
  have hf_meas : Measurable (Function.uncurry f) :=
    (measurable_stageLagrangian d pStar pStar).sub (measurable_stageLagrangian d pStar p)
  have hf_int_μ : Integrable (fun ω ↦ f (a ω) (r ω)) μ :=
    Integrable.of_bound (hf_meas.comp_aemeasurable (ha_meas.prodMk hr_meas)).aestronglyMeasurable
      (abar * ‖p - pStar‖) (ha_bdd.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (stageLagrangian_self_sub_nonneg _ _ _ _ _)]
        exact (stageLagrangian_self_sub_le_abs_inner _ _ _ _ _).trans
          ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hω (norm_nonneg _))))
  have hcomp_eq : ∫ ω, f (a ω) (r ω) ∂μ =
      ∫ x, ∫ y, f x y ∂(condDistrib r a μ x) ∂(μ.map a) := by
    change ∫ ω, Function.uncurry f (a ω, r ω) ∂μ = _
    rw [← integral_map (ha_meas.prodMk hr_meas) hf_meas.aestronglyMeasurable,
      ← compProd_map_condDistrib ha_meas hr_meas, Measure.integral_compProd
      (by rwa [compProd_map_condDistrib ha_meas hr_meas,
        integrable_map_measure hf_meas.aestronglyMeasurable (ha_meas.prodMk hr_meas)])]
    simp_rw [Function.uncurry_apply_pair]
  have hcond_int := ((integrable_map_measure hf_meas.aestronglyMeasurable
    (ha_meas.prodMk hr_meas)).mpr hf_int_μ).integral_condDistrib_map ha_meas hr_meas
  have hx_bdd : ∀ᵐ x ∂(μ.map a), ‖x‖ ≤ abar :=
    (ae_map_iff ha_meas (isClosed_le continuous_norm continuous_const).measurableSet).mpr ha_bdd
  have hpt_x : ∀ᵐ x ∂(μ.map a),
      ∫ y, f x y ∂(condDistrib r a μ x) ≤ muDens * abar ^ 2 * ‖pStar - p‖ ^ 2 := by
    filter_upwards [hx_bdd, hdens] with x hx hdx
    have hinner_bd : |⟪x, p⟫_ℝ - ⟪x, pStar⟫_ℝ| ≤ abar * ‖pStar - p‖ := by
      rw [← inner_sub_right, norm_sub_rev pStar p]
      exact (abs_real_inner_le_norm x _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
    exact (stageLagrangian_self_sub_integral_le_of_dens d p pStar x (by
      simpa only [inner_sub_right] using hdx)).trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hinner_bd 2) hmuDens).trans_eq
        (by ring))
  rw [hcomp_eq]; exact (integral_mono_ae hcond_int (integrable_const _) hpt_x).trans_eq (by simp)

/-- **Proposition R1(3) (expected-value form)** when `r` is integrable. -/
theorem prop_R1_quad_upper_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (d p pStar : EuclideanSpace ℝ (Fin m))
    {a : Ω → EuclideanSpace ℝ (Fin m)} {r : Ω → ℝ}
    (ha : Integrable a μ) (hr : Integrable r μ)
    {muDens abar : ℝ} (hmuDens : 0 ≤ muDens) (ha_bdd : ∀ᵐ ω ∂μ, ‖a ω‖ ≤ abar)
    (hdens : ∀ᵐ x ∂(μ.map a),
      |((condDistrib r a μ x) (Set.Ioi ⟪x, p⟫_ℝ)).toReal -
        ((condDistrib r a μ x) (Set.Ioi ⟪x, pStar⟫_ℝ)).toReal| ≤
        muDens * |⟪x, p - pStar⟫_ℝ|) :
    (∫ ω, stageLagrangian d pStar (a ω) (r ω) pStar ∂μ) -
        (∫ ω, stageLagrangian d pStar (a ω) (r ω) p ∂μ) ≤ muDens * abar ^ 2 * ‖pStar - p‖ ^ 2 := by
  rw [← integral_sub (integrable_stageLagrangian d pStar pStar ha hr)
    (integrable_stageLagrangian d pStar p ha hr)]
  exact prop_R1_quad_upper d p pStar ha.aemeasurable hr.aemeasurable hmuDens ha_bdd hdens

end StageLagrangianAndR1

end Papers.arxiv_2209_08657

end
end
