module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alton Barbehenn, Sihai Dave Zhao, "A
   nonparametric regression alternative to empirical Bayes approaches to simultaneous
   estimation", arXiv:2205.00336, https://arxiv.org/abs/2205.00336. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2205_00336.Defs

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Papers.arxiv_2205_00336.OracleAndRisk
import Papers.arxiv_2205_00336.ConcentrationAndRademacher

/-!
# Piecewise-Linear Implementation for Constrained SURE Minimization

Formalizes the finite-dimensional piecewise-linear reduction of empirical risk minimization over
$\mathcal{D}_{1,n}$ (`pwl_implementation_monotone` with at most $2n$ knots inside
$\mathcal{D}_{1,n}$, and `pwl_implementation_caratheodory` with at most $n + 3$ knots via
Carathéodory's theorem) for `arXiv:2205.00336` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2205_00336.IsPiecewiseLinearWithKnots`: predicate for continuous
  piecewise-affine functions with at most `K` knots.
- `Papers.arxiv_2205_00336.hinge_isPiecewiseLinearWithKnots`: knot bound, Lipschitz/AC
  regularity, explicit `rightDeriv`, boundary constancy, and `rightDeriv` total variation for
  finite hinge combinations.
- `Papers.arxiv_2205_00336.pwl_implementation_monotone`: monotone $2n$-knot reduction inside
  `classD1`.
- `Papers.arxiv_2205_00336.pwl_implementation_caratheodory`,
  `Papers.arxiv_2205_00336.pwl_implementation_caratheodory_eq_of_rightDeriv_max_zero`:
  Carathéodory $(n + 3)$-knot reduction matching `\ref{thrm-pwl-implementation}` (without
  global monotonicity, preserving total variation, sample values, and sample-sum right derivative).

## Source correspondence

Corresponds to `paper.tex` (`\ref{thrm-pwl-implementation}`) and
`supplement.tex` (proof of Theorem `\ref{thrm-pwl-implementation}`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2205_00336

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Piecewise-Linear Knot Predicate and Hinge Basis API -/

section HingeBasis

/-- A function `g : ℝ → ℝ` is continuous and piecewise linear with at most `K` knots if it is
continuous and there exists a finite set `S` of cardinality `≤ K` such that `g` is affine on every
closed interval `[a, b]` whose interior `(a, b)` is disjoint from `S`. -/
def IsPiecewiseLinearWithKnots (g : ℝ → ℝ) (K : ℕ) : Prop :=
  Continuous g ∧ ∃ S : Finset ℝ, S.card ≤ K ∧
    ∀ a b : ℝ, (∀ t ∈ Set.Ioo a b, t ∉ S) → ∃ m c : ℝ, ∀ t ∈ Set.Icc a b, g t = m * t + c

lemma isPiecewiseLinearWithKnots_def (g : ℝ → ℝ) (K : ℕ) :
    IsPiecewiseLinearWithKnots g K ↔
      Continuous g ∧ ∃ S : Finset ℝ, S.card ≤ K ∧
        ∀ a b : ℝ, (∀ t ∈ Set.Ioo a b, t ∉ S) →
          ∃ m c : ℝ, ∀ t ∈ Set.Icc a b, g t = m * t + c := Iff.rfl

theorem IsPiecewiseLinearWithKnots.mono {g : ℝ → ℝ} {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂)
    (hg : IsPiecewiseLinearWithKnots g K₁) : IsPiecewiseLinearWithKnots g K₂ := by
  rcases hg with ⟨hc, S, hS, haff⟩; exact ⟨hc, S, hS.trans hK, haff⟩

/-- Knot-count and piecewise-affinity characterization `IsPiecewiseLinearWithKnots` for finite
hinge combinations. -/
theorem hinge_isPiecewiseLinearWithKnots (β₀ : ℝ) {K : ℕ} (w u : Fin K → ℝ) :
    IsPiecewiseLinearWithKnots (fun t ↦ β₀ + ∑ k : Fin K, w k * max (t - u k) 0) K := by
  refine ⟨by fun_prop, Finset.univ.image u, Finset.card_image_le.trans_eq (Fintype.card_fin K),
    fun a b hdisj ↦ ?_⟩
  rcases lt_or_ge b a with hba | hab
  · exact ⟨0, 0, fun t ht ↦ by linarith [ht.1, ht.2]⟩
  · have hknot : ∀ k : Fin K, u k ≤ a ∨ b ≤ u k := fun k ↦ by
      by_contra! hmem
      exact hdisj (u k) ⟨hmem.1, hmem.2⟩ (Finset.mem_image_of_mem u (Finset.mem_univ k))
    refine ⟨∑ k : Fin K, (if u k ≤ a then w k else 0),
      β₀ - ∑ k : Fin K, (if u k ≤ a then w k * u k else 0), fun t ht ↦ ?_⟩
    have hterm : ∀ k : Fin K, w k * max (t - u k) 0 =
        (if u k ≤ a then w k else 0) * t - (if u k ≤ a then w k * u k else 0) := fun k ↦ by
      split_ifs with hle
      · rw [max_eq_left (by linarith [ht.1] : 0 ≤ t - u k)]; ring
      · rw [max_eq_right (by linarith [ht.2, (hknot k).resolve_left hle] : t - u k ≤ 0)]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_mul]; ring

private lemma lipschitzWith_hinge_unit (u : ℝ) : LipschitzWith 1 (fun t : ℝ ↦ max (t - u) 0) :=
  LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, abs_le, max_def, max_def]
    split_ifs <;> constructor <;>
      linarith [neg_abs_le (t₁ - t₂), le_abs_self (t₁ - t₂), abs_nonneg (t₁ - t₂)]

/-- Global Lipschitz bound for any finite hinge combination. -/
theorem hinge_lipschitzWith (β₀ : ℝ) {K : ℕ} (w u : Fin K → ℝ) :
    LipschitzWith (∑ k : Fin K, ‖w k‖₊)
      (fun t ↦ β₀ + ∑ k : Fin K, w k * max (t - u k) 0) :=
  LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_sum, add_sub_add_left_eq_sub,
      ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [← mul_sub, abs_mul, coe_nnNorm, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (by simpa [Real.dist_eq] using (lipschitzWith_hinge_unit (u k)).dist_le_mul t₁ t₂)
      (abs_nonneg _)

/-- Every finite hinge combination is absolutely continuous on every compact interval. -/
theorem hinge_absolutelyContinuousOnInterval (β₀ : ℝ) {K : ℕ} (w u : Fin K → ℝ) (a c : ℝ) :
    AbsolutelyContinuousOnInterval (fun t ↦ β₀ + ∑ k : Fin K, w k * max (t - u k) 0) a c :=
  (hinge_lipschitzWith β₀ w u).lipschitzOnWith.absolutelyContinuousOnInterval

private lemma hasDerivWithinAt_hinge_unit (u t : ℝ) :
    HasDerivWithinAt (fun s : ℝ ↦ max (s - u) 0) (if u ≤ t then 1 else 0) (Set.Ici t) t := by
  by_cases hut : u ≤ t
  · simp only [hut, ite_true]
    exact ((hasDerivWithinAt_id t (Set.Ici t)).sub_const u).congr
      (fun s hs ↦ max_eq_left (sub_nonneg.mpr (hut.trans hs))) (max_eq_left (sub_nonneg.mpr hut))
  · simp only [hut, ite_false]
    have htu : t < u := lt_of_not_ge hut
    have hev : (fun s : ℝ ↦ max (s - u) 0) =ᶠ[𝓝[Set.Ici t] t] fun _ ↦ 0 :=
      eventually_of_mem (nhdsWithin_le_nhds (Iio_mem_nhds htu)) fun _ hs ↦
        max_eq_right (sub_nonpos.mpr hs.le)
    exact (hasDerivWithinAt_const t (Set.Ici t) 0).congr_of_eventuallyEq hev
      (max_eq_right (sub_nonpos.mpr htu.le))

/-- Explicit right derivative formula for finite hinge combinations. -/
theorem rightDeriv_hinge (β₀ : ℝ) {K : ℕ} (w u : Fin K → ℝ) (t : ℝ) :
    rightDeriv (fun s ↦ β₀ + ∑ k : Fin K, w k * max (s - u k) 0) t =
      ∑ k : Fin K, w k * (if u k ≤ t then 1 else 0) := by
  have hsum : HasDerivWithinAt (fun s ↦ β₀ + ∑ k : Fin K, w k * max (s - u k) 0)
      (∑ k : Fin K, w k * (if u k ≤ t then 1 else 0)) (Set.Ici t) t := by
    simpa using (HasDerivWithinAt.fun_sum fun k _ ↦
      (hasDerivWithinAt_hinge_unit (u k) t).const_mul (w k)).const_add β₀
  rw [rightDeriv_def]; exact hsum.derivWithin (uniqueDiffWithinAt_Ici t)

/-- Right derivative of a constant function vanishes everywhere. -/
theorem rightDeriv_const_eq_zero (c t : ℝ) : rightDeriv (fun _ : ℝ ↦ c) t = 0 := by
  rw [rightDeriv_def]; exact (hasDerivWithinAt_const t (Set.Ici t) c).derivWithin
    (uniqueDiffWithinAt_Ici t)

/-- Left saturation of a hinge combination: when `t` lies at or below every knot `u k`, the
hinge function equals the baseline constant `β₀`. -/
theorem hinge_eq_left_of_le (β₀ : ℝ) {K : ℕ} (w u : Fin K → ℝ) {a_min t : ℝ}
    (hu : ∀ k, a_min ≤ u k) (ht : t ≤ a_min) :
    β₀ + ∑ k : Fin K, w k * max (t - u k) 0 = β₀ := by
  simp [fun k ↦ show w k * max (t - u k) 0 = 0 by
    rw [max_eq_right (sub_nonpos.mpr (ht.trans (hu k))), mul_zero]]

/-- Right saturation of a zero-sum hinge combination: when `∑ k, w k = 0` and every knot `u k`
lies at or below `a_max ≤ t`, the hinge function is constant equal to its value at `a_max`. -/
theorem hinge_eq_right_of_ge (β₀ : ℝ) {K : ℕ} (w u : Fin K → ℝ) (hw : ∑ k : Fin K, w k = 0)
    {a_max t : ℝ} (hu : ∀ k, u k ≤ a_max) (ht : a_max ≤ t) :
    β₀ + ∑ k : Fin K, w k * max (t - u k) 0 = β₀ + ∑ k : Fin K, w k * (a_max - u k) := by
  simp_rw [fun k ↦ show w k * max (t - u k) 0 = w k * t - w k * u k by
      rw [max_eq_left (sub_nonneg.mpr ((hu k).trans ht))]; ring,
    fun k ↦ show w k * (a_max - u k) = w k * a_max - w k * u k by ring,
    Finset.sum_sub_distrib, ← Finset.sum_mul, hw, zero_mul]

private lemma eVariationOn_add_le_self (f g : ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (f + g) s ≤ eVariationOn f s + eVariationOn g s := iSup_le fun ⟨_, u, hu, hus⟩ ↦
  (Finset.sum_le_sum fun i _ ↦ edist_add_add_le (f (u (i + 1))) (g (u (i + 1)))
    (f (u i)) (g (u i))).trans ((Finset.sum_add_distrib).trans_le
      (add_le_add (eVariationOn.sum_le hu hus) (eVariationOn.sum_le hu hus)))

private lemma eVariationOn_indicator_step (c u : ℝ) :
    eVariationOn (fun t : ℝ ↦ c * (if u ≤ t then 1 else 0)) Set.univ ≤ ENNReal.ofReal |c| := by
  wlog hc : 0 ≤ c
  · rw [show (fun t : ℝ ↦ c * (if u ≤ t then 1 else 0)) =
        -(fun t : ℝ ↦ (-c) * (if u ≤ t then 1 else 0)) by ext t; dsimp; split_ifs <;> simp,
      show eVariationOn (-fun t : ℝ ↦ (-c) * (if u ≤ t then 1 else 0)) Set.univ =
        eVariationOn (fun t : ℝ ↦ (-c) * (if u ≤ t then 1 else 0)) Set.univ from
        iSup_congr fun _ ↦ Finset.sum_congr rfl fun _ _ ↦ edist_neg_neg _ _, ← abs_neg c]
    exact this (-c) u (by linarith)
  have hmono : Monotone (fun t : ℝ ↦ c * (if u ≤ t then 1 else 0)) := fun t₁ t₂ hle ↦ by
    dsimp only; split_ifs with h1 h2 h2
    exacts [le_rfl, absurd (h1.trans hle) h2, by simpa using hc, le_rfl]
  rw [eVariationOn.eq_biSup_inter_Icc]
  refine iSup₂_le fun p hp ↦ ?_; rw [Set.univ_inter]
  calc eVariationOn (fun t : ℝ ↦ c * (if u ≤ t then 1 else 0)) (Set.Icc p.1 p.2)
      = ENNReal.ofReal ((if u ≤ p.2 then c else 0) - (if u ≤ p.1 then c else 0)) := by
        simpa [dist_eq_norm, Real.norm_of_nonneg (sub_nonneg.mpr (hmono hp.2.2))] using
          ((hmono.monotoneOn Set.univ).mono (Set.subset_univ _)).eVariationOn_eq
            (Set.left_mem_Icc.mpr hp.2.2) (Set.right_mem_Icc.mpr hp.2.2)
    _ ≤ ENNReal.ofReal |c| :=
        ENNReal.ofReal_le_ofReal (by rw [abs_of_nonneg hc]; split_ifs <;> linarith)

/-- Total variation upper bound for the right derivative of a finite hinge combination. -/
theorem eVariationOn_rightDeriv_hinge_le (β₀ : ℝ) {K : ℕ} (w u : Fin K → ℝ) :
    eVariationOn (rightDeriv (fun s ↦ β₀ + ∑ k : Fin K, w k * max (s - u k) 0)) Set.univ ≤
      ENNReal.ofReal (∑ k : Fin K, |w k|) := by
  rw [show rightDeriv (fun s ↦ β₀ + ∑ k : Fin K, w k * max (s - u k) 0) =
    fun t ↦ ∑ k : Fin K, w k * (if u k ≤ t then 1 else 0) from funext (rightDeriv_hinge β₀ w u)]
  have hgen : ∀ S : Finset (Fin K),
      eVariationOn (fun t ↦ ∑ k ∈ S, w k * (if u k ≤ t then 1 else 0)) Set.univ ≤
        ∑ k ∈ S, ENNReal.ofReal |w k| := fun S ↦ S.induction_on
    (by simp only [Finset.sum_empty, nonpos_iff_eq_zero]
        exact (eVariationOn.eq_zero_iff _).mpr fun _ _ _ _ ↦ edist_self 0)
    (fun a S ha ih ↦ by
      simp_rw [Finset.sum_insert ha]
      exact (eVariationOn_add_le_self _ _ _).trans
        (add_le_add (eVariationOn_indicator_step (w a) (u a)) ih))
  exact (hgen Finset.univ).trans_eq (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _).symm

end HingeBasis

/-! ### 2. Monotone $2n$-Knot Piecewise-Linear Reduction -/

section MonotonePWL

private lemma monotone_of_absCont_rightDeriv_nonneg {f : ℝ → ℝ}
    (hac : ∀ a c, AbsolutelyContinuousOnInterval f a c) (hnn : ∀ t, 0 ≤ rightDeriv f t) :
    Monotone f := fun t₁ t₂ hle ↦ by
  have hdiff : f t₂ - f t₁ = ∫ t in t₁..t₂, rightDeriv f t := by
    rw [intervalIntegral.integral_congr_ae ((rightDeriv_ae_eq_deriv hac).mono fun _ h _ ↦ h),
      (hac t₁ t₂).integral_deriv_eq_sub]
  have h0 : 0 ≤ ∫ t in t₁..t₂, rightDeriv f t :=
    intervalIntegral.integral_nonneg hle fun _ _ ↦ hnn _
  linarith

private lemma abs_sub_add_abs_sub_le_of_between {A B s C : ℝ}
    (hmin : min A B ≤ s) (hmax : s ≤ max A B) : |s - A| + |C - s| ≤ |B - A| + |C - B| := by
  have hsum : |s - A| + |B - s| = |B - A| := by
    rcases le_total A B with hAB | hBA
    · rw [min_eq_left hAB] at hmin; rw [max_eq_right hAB] at hmax
      rw [abs_of_nonneg (sub_nonneg.mpr hmin), abs_of_nonneg (sub_nonneg.mpr hmax),
        abs_of_nonneg (sub_nonneg.mpr hAB)]; ring
    · rw [min_eq_right hBA] at hmin; rw [max_eq_left hBA] at hmax
      rw [abs_of_nonpos (sub_nonpos.mpr hmax), abs_of_nonpos (sub_nonpos.mpr hmin),
        abs_of_nonpos (sub_nonpos.mpr hBA)]; ring
  linarith [abs_sub_le C B s]

private lemma gap_rightDeriv_witness {g : ℝ → ℝ}
    (hac : ∀ a c, AbsolutelyContinuousOnInterval g a c) {a b : ℝ} (hab : a < b) :
    let q := (g b - g a) / (b - a)
    (rightDeriv g a < q → ∃ p ∈ Set.Ioo a b, q < rightDeriv g p) ∧
    (q < rightDeriv g a → ∃ p ∈ Set.Ioo a b, rightDeriv g p < q) := by
  intro q; have hae_rd := rightDeriv_ae_eq_deriv hac
  have hint_rd : IntervalIntegrable (rightDeriv g) volume a b :=
    (hac a b).intervalIntegrable_deriv.congr_ae (ae_restrict_of_ae hae_rd.symm)
  have hint_eq : ∫ t in a..b, rightDeriv g t = q * (b - a) := by
    rw [intervalIntegral.integral_congr_ae (hae_rd.mono fun _ h _ ↦ h),
      (hac a b).integral_deriv_eq_sub]; dsimp only [q]; field_simp [(sub_pos.mpr hab).ne']
  have hae_Ioo : ∀ᵐ t ∂volume.restrict (Ioc a b), t ∈ Set.Ioo a b :=
    (ae_restrict_iff' measurableSet_Ioc).mpr
      ((ae_iff.mpr (by simp) : ∀ᵐ t ∂volume, t ≠ b).mono fun _ ht h ↦ ⟨h.1, lt_of_le_of_ne h.2 ht⟩)
  have hsign : ∀ s : ℝ, s ≠ 0 →
      (∀ t ∈ Set.Ioo a b, 0 ≤ s * (q - rightDeriv g t)) → rightDeriv g a = q := fun s hs hnn ↦ by
    have h0 : ∫ t in Ioc a b, s * (q - rightDeriv g t) = 0 := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le hab.le,
        intervalIntegral.integral_sub intervalIntegrable_const hint_rd,
        intervalIntegral.integral_const, smul_eq_mul, hint_eq]; ring
    have hae := ((integral_eq_zero_iff_of_nonneg_ae (hae_Ioo.mono hnn)
      ((intervalIntegrable_const.sub hint_rd).1.const_mul s)).mp h0).mono fun _ ht ↦ by
        dsimp at ht; exact (sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left hs)).symm
    have hz : ∀ z ∈ Set.Ioo a b, g z = g a + q * (z - a) := fun z hz ↦ by
      have hsub := (hac a z).integral_deriv_eq_sub
      rw [← intervalIntegral.integral_congr_ae (hae_rd.mono fun _ h _ ↦ h),
        intervalIntegral.integral_of_le hz.1.le, integral_congr_ae
          ((Measure.restrict_mono (Ioc_subset_Ioc_right hz.2.le) le_rfl).absolutelyContinuous.ae_eq
            hae),
        setIntegral_const, Real.volume_real_Ioc_of_le hz.1.le, smul_eq_mul, mul_comm] at hsub
      linarith
    have hev : g =ᶠ[𝓝[Set.Ici a] a] fun z ↦ g a + q * (z - a) := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hab), self_mem_nhdsWithin] with z hzb hza
      rcases eq_or_lt_of_le hza with rfl | haz <;> [simp; exact hz z ⟨haz, hzb⟩]
    have hlin : HasDerivWithinAt (fun z ↦ g a + q * (z - a)) q (Set.Ici a) a := by
      simpa using (((hasDerivWithinAt_id a (Set.Ici a)).sub_const a).const_mul q).const_add (g a)
    rw [rightDeriv_def]
    exact (hlin.congr_of_eventuallyEq hev (by simp)).derivWithin (uniqueDiffWithinAt_Ici a)
  exact ⟨fun h ↦ by by_contra! hle; exact h.ne (hsign 1 one_ne_zero fun t ht ↦ by
      simpa using sub_nonneg.mpr (hle t ht)),
    fun h ↦ by by_contra! hge; exact h.ne' (hsign (-1) (by norm_num) fun t ht ↦ by
      linarith [hge t ht])⟩

private lemma gap_piece_params {g : ℝ → ℝ}
    (hac : ∀ a c, AbsolutelyContinuousOnInterval g a c)
    (hnn : ∀ t, 0 ≤ rightDeriv g t) {a b : ℝ} (hab : a < b) :
    ∃ p u s : ℝ, p ∈ Set.Icc a b ∧ u ∈ Set.Ioo a b ∧ 0 ≤ s ∧
      rightDeriv g a * (u - a) + s * (b - u) = g b - g a ∧
      min (rightDeriv g a) (rightDeriv g p) ≤ s ∧
      s ≤ max (rightDeriv g a) (rightDeriv g p) := by
  let L := rightDeriv g a; let Δ := b - a; have hΔ : 0 < Δ := sub_pos.mpr hab
  let q := (g b - g a) / Δ
  have hgba : g b - g a = q * Δ := by dsimp [q]; field_simp [hΔ.ne']
  have hbuild : ∀ (σs p r d : ℝ), (σs = 1 ∨ σs = -1) → p ∈ Set.Ioo a b → 0 < r → 0 < d →
      rightDeriv g p = q + σs * r → L = q - σs * d →
      ∃ p' u s : ℝ, p' ∈ Set.Icc a b ∧ u ∈ Set.Ioo a b ∧ 0 ≤ s ∧
        L * (u - a) + s * (b - u) = g b - g a ∧
        min L (rightDeriv g p') ≤ s ∧ s ≤ max L (rightDeriv g p') := by
    intro σs p r d hσ hp hr hd hp_eq hL_eq
    let δ := r * Δ / (2 * (d + r)); have hden : 0 < 2 * (d + r) := by positivity
    have hδ_pos : 0 < δ := by positivity
    have hδ_lt : δ < Δ :=
      (div_lt_iff₀ hden).mpr (by rw [mul_comm Δ]; exact mul_lt_mul_of_pos_right (by linarith) hΔ)
    have hΔδ : 0 < Δ - δ := sub_pos.mpr hδ_lt
    let u := a + δ; let s := (g b - g a - L * δ) / (Δ - δ)
    have hs_eq : s = q + σs * (d * δ / (Δ - δ)) := by
      dsimp [s]; rw [hgba, hL_eq]; field_simp [hΔδ.ne']; ring
    have heq : L * (u - a) + s * (b - u) = g b - g a := by
      dsimp [u, s, Δ]; rw [add_sub_cancel_left, show b - (a + δ) = b - a - δ by ring,
        div_mul_cancel₀ _ hΔδ.ne']; ring
    have hdiff_pos : 0 < d * δ / (Δ - δ) := div_pos (mul_pos hd hδ_pos) hΔδ
    have hdiff_lt : d * δ / (Δ - δ) < r := by
      rw [div_lt_iff₀ hΔδ]; have : (d + r) * δ = r * Δ / 2 := by dsimp [δ]; field_simp [hden.ne']
      nlinarith
    rcases hσ with rfl | rfl <;>
      refine ⟨p, u, s, ⟨hp.1.le, hp.2.le⟩, ⟨by linarith, by linarith⟩, by linarith [hnn a, hnn p],
        heq, ?_, ?_⟩
    · exact (min_le_left _ _).trans (by linarith)
    · exact (by linarith : s ≤ rightDeriv g p).trans (le_max_right _ _)
    · exact (min_le_right _ _).trans (by linarith)
    · exact (by linarith : s ≤ L).trans (le_max_left _ _)
  rcases lt_trichotomy L q with hlt | heq | hgt
  · obtain ⟨p, hp, hqp⟩ := (gap_rightDeriv_witness hac hab).1 hlt
    exact hbuild 1 p _ _ (Or.inl rfl) hp (sub_pos.mpr hqp) (sub_pos.mpr hlt) (by ring) (by ring)
  · exact ⟨a, (a + b) / 2, L, ⟨le_rfl, hab.le⟩, ⟨by linarith, by linarith⟩, hnn a,
      by calc L * ((a + b) / 2 - a) + L * (b - (a + b) / 2) = L * Δ := by dsimp [Δ]; ring
        _ = g b - g a := by rw [heq, hgba], by simp [L], by simp [L]⟩
  · obtain ⟨p, hp, hpq⟩ := (gap_rightDeriv_witness hac hab).2 hgt
    exact hbuild (-1) p _ _ (Or.inr rfl) hp (sub_pos.mpr hpq) (sub_pos.mpr hgt) (by ring) (by ring)

private lemma exists_rightDeriv_lt_on_Icc {n : ℕ} (hn : 0 < n) {σ b : ℝ} (hb : 0 ≤ b)
    {x : Fin n → ℝ} {g : ℝ → ℝ} (hg : g ∈ classD1 σ hn b x) (t₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s ∈ Set.Icc t₀ (t₀ + (sampleMax hn x - sampleMin hn x + 2 * b + 1) / ε),
      rightDeriv g s < ε := by
  let W := sampleMax hn x - sampleMin hn x + 2 * b; let M := (W + 1) / ε
  have hW : 0 ≤ W := add_nonneg (sub_nonneg.mpr (sampleMin_le_sampleMax hn x)) (by linarith)
  have hM : 0 < M := div_pos (by linarith) hε; by_contra! hmin
  have hae := rightDeriv_ae_eq_deriv hg.2.2.1
  have hlow : W + 1 ≤ ∫ s in t₀..(t₀ + M), rightDeriv g s := by
    have h1 : W + 1 = ∫ _s in t₀..(t₀ + M), ε := by
      rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left]
      dsimp only [M]; field_simp [hε.ne']
    exact h1.trans_le (intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      ((hg.2.2.1 t₀ (t₀ + M)).intervalIntegrable_deriv.congr_ae (ae_restrict_of_ae hae.symm)) hmin)
  have hhi : ∫ s in t₀..(t₀ + M), rightDeriv g s ≤ W := by
    rw [intervalIntegral.integral_congr_ae (f := rightDeriv g) (g := deriv g)
        (hae.mono fun _ h _ ↦ h), (hg.2.2.1 t₀ (t₀ + M)).integral_deriv_eq_sub]
    linarith [(hg.1 t₀).1, (hg.1 (t₀ + M)).2]
  linarith

/-- First coordinate of the sorted sample equals `sampleMin`. -/
theorem sorted_eq_sampleMin {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    x (Tuple.sort x ⟨0, hn⟩) = sampleMin hn x := by
  refine le_antisymm ?_ (sampleMin_le hn x _)
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x
  exact (Tuple.monotone_sort x (Fin.mk_le_mk.mpr (Nat.zero_le _)) :
    x (Tuple.sort x ⟨0, hn⟩) ≤ x (Tuple.sort x ((Tuple.sort x).symm i))).trans_eq
    (by dsimp only [Function.comp_apply]; rw [Equiv.apply_symm_apply]; exact hi.symm)

/-- Last coordinate of the sorted sample equals `sampleMax`. -/
theorem sorted_eq_sampleMax {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    x (Tuple.sort x ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) = sampleMax hn x := by
  refine le_antisymm (le_sampleMax hn x _) ?_
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x
  have hmax : sampleMax hn x = x i := hi
  rw [hmax]
  simpa [Function.comp_apply] using Tuple.monotone_sort x
    (show (Tuple.sort x).symm i ≤ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ from
      Fin.le_def.mpr (Nat.le_sub_one_of_lt ((Tuple.sort x).symm i).isLt))

private lemma sorted_eq_of_no_gap {n : ℕ} (y : Fin n → ℝ) :
    ∀ i j : ℕ, (hi : i ≤ j) → (hj : j < n) →
    (∀ m : Fin (n - 1), i ≤ m.1 → m.1 < j → y ⟨m.1, by omega⟩ = y ⟨m.1 + 1, by omega⟩) →
    y ⟨i, lt_of_le_of_lt hi hj⟩ = y ⟨j, hj⟩ := by
  intro i j hi hj hflat; induction j with
  | zero => exact congrArg y (Fin.ext (by dsimp; omega))
  | succ j ih =>
    rcases eq_or_lt_of_le hi with rfl | hlt
    · rfl
    · exact (ih (by omega) (by omega) fun m hm1 hm2 ↦ hflat m hm1 (by omega)).trans
        (hflat ⟨j, by omega⟩ (by dsimp; omega) (by dsimp; omega))

private lemma fin_sum_castSucc_split {M : ℕ} (hM : 0 < M) (f : Fin M → ℝ) :
    ∑ j : Fin M, f j = (∑ k : Fin (M - 1), f ⟨k.1, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le M 1)⟩) +
      f ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩ := by
  rw [← Fintype.sum_equiv (finCongr (show (M - 1) + 1 = M by omega))
      (fun k ↦ f ⟨k.1, by omega⟩) f (fun _ ↦ rfl), Fin.sum_univ_castSucc]; rfl

private lemma chain_tv_expand_aux {M : ℕ} (hM : 0 < M) (a p : Fin M → ℝ) (ftL ftR : ℝ)
    (val : ℕ → ℝ) (h0 : val 0 = ftL)
    (hodd : ∀ j : ℕ, (hj : j < M) → val (2 * j + 1) = a ⟨j, hj⟩)
    (heven : ∀ j : ℕ, (hj : j < M) → val (2 * j + 2) = p ⟨j, hj⟩)
    (hend : val (2 * M + 1) = ftR) :
    ∑ r ∈ Finset.range (2 * M + 1), |val (r + 1) - val r| =
      |a ⟨0, hM⟩ - ftL| + (∑ j : Fin M, |p j - a j|) +
        (∑ k : Fin (M - 1), |a ⟨k.1 + 1, by omega⟩ - p ⟨k.1, by omega⟩|) +
        |ftR - p ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩| := by
  have hprefix : ∀ m : ℕ, (hm : m < M) →
      ∑ r ∈ Finset.range (2 * m + 1), |val (r + 1) - val r| =
        |a ⟨0, hM⟩ - ftL| + (∑ k : Fin m, |p ⟨k.1, by omega⟩ - a ⟨k.1, by omega⟩|) +
          (∑ k : Fin m, |a ⟨k.1 + 1, by omega⟩ - p ⟨k.1, by omega⟩|) := fun m hm ↦ by
    induction m with
    | zero => simp [h0, hodd 0 hM]
    | succ m ihm =>
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ, ihm (by omega), Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
        hodd m (by omega), show 2 * m + 1 + 1 = 2 * m + 2 by ring, heven m (by omega),
        show 2 * m + 2 + 1 = 2 * (m + 1) + 1 by ring, hodd (m + 1) hm]
      simp only [Fin.val_castSucc, Fin.val_last]; ring
  rw [show 2 * M + 1 = (2 * (M - 1) + 1) + 1 + 1 by omega, Finset.sum_range_succ,
    Finset.sum_range_succ, hprefix (M - 1) (Nat.sub_lt hM Nat.one_pos),
    show 2 * (M - 1) + 1 + 1 = 2 * (M - 1) + 2 by ring, heven _ (Nat.sub_lt hM Nat.one_pos),
    hodd _ (Nat.sub_lt hM Nat.one_pos), show 2 * (M - 1) + 2 + 1 = 2 * M + 1 by omega, hend,
    fin_sum_castSucc_split hM (fun j ↦ |p j - a j|)]; ring

private lemma fin_sum_sub_telescope {n : ℕ} (f : Fin n → ℝ) (k : ℕ) (hk : k < n) :
    ∑ m : Fin (n - 1), (if m.1 < k then f ⟨m.1 + 1, by omega⟩ - f ⟨m.1, by omega⟩ else 0) =
      f ⟨k, hk⟩ - f ⟨0, lt_of_le_of_lt (Nat.zero_le k) hk⟩ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : ∀ m : Fin (n - 1),
        (if m.1 < k + 1 then f ⟨m.1 + 1, by omega⟩ - f ⟨m.1, by omega⟩ else 0) =
          (if m.1 < k then f ⟨m.1 + 1, by omega⟩ - f ⟨m.1, by omega⟩ else 0) +
          (if m = ⟨k, by omega⟩ then f ⟨k + 1, hk⟩ - f ⟨k, by omega⟩ else 0) := fun m ↦ by
      rcases lt_trichotomy m.1 k with h1 | h1 | h1
      · simp [h1, show m.1 < k + 1 by omega, Fin.ext_iff, h1.ne]
      · simp [h1, Fin.ext_iff]
      · simp [h1.not_gt, show ¬ (m.1 < k + 1) by omega, Fin.ext_iff, h1.ne']
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [ih (by omega)]; ring

private lemma sum_range_dite_fin {M : ℕ} (f : Fin M → ℝ) :
    (∑ m ∈ Finset.range M, if hm : m < M then f ⟨m, hm⟩ else 0) = ∑ m : Fin M, f m := by
  rw [← Fin.sum_univ_eq_sum_range (fun m ↦ if hm : m < M then f ⟨m, hm⟩ else 0)]
  exact Finset.sum_congr rfl fun m _ ↦ by simp [m.isLt]

/-- Left endpoint of the `m`-th sorted gap interval. -/
def gapA {n : ℕ} (y : Fin n → ℝ) (m : Fin (n - 1)) : ℝ := y ⟨m.1, by omega⟩

lemma gapA_def {n : ℕ} (y : Fin n → ℝ) (m : Fin (n - 1)) : gapA y m = y ⟨m.1, by omega⟩ := rfl

/-- Right endpoint of the `m`-th sorted gap interval. -/
def gapB {n : ℕ} (y : Fin n → ℝ) (m : Fin (n - 1)) : ℝ := y ⟨m.1 + 1, by omega⟩

lemma gapB_def {n : ℕ} (y : Fin n → ℝ) (m : Fin (n - 1)) : gapB y m = y ⟨m.1 + 1, by omega⟩ :=
  rfl

/-- Convex combination knot in the `m`-th gap interval `[gapA y m, gapB y m]`. -/
def gapU {n : ℕ} (y : Fin n → ℝ) (r : Fin (n - 1) → ℝ) (m : Fin (n - 1)) : ℝ :=
  gapA y m + r m * (gapB y m - gapA y m)

lemma gapU_def {n : ℕ} (y : Fin n → ℝ) (r : Fin (n - 1) → ℝ) (m : Fin (n - 1)) :
    gapU y r m = gapA y m + r m * (gapB y m - gapA y m) := rfl

/-- Previous active right-piece slope preceding gap index `k`. -/
def prevSlope {n : ℕ} (y : Fin n → ℝ) (s : Fin (n - 1) → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => if hk : k < n - 1 then
      if gapA y ⟨k, hk⟩ < gapB y ⟨k, hk⟩ then s ⟨k, hk⟩ else prevSlope y s k
    else prevSlope y s k

lemma prevSlope_zero {n : ℕ} (y : Fin n → ℝ) (s : Fin (n - 1) → ℝ) : prevSlope y s 0 = 0 := rfl

lemma prevSlope_succ {n : ℕ} (y : Fin n → ℝ) (s : Fin (n - 1) → ℝ) (k : ℕ) :
    prevSlope y s (k + 1) = if hk : k < n - 1 then
      if gapA y ⟨k, hk⟩ < gapB y ⟨k, hk⟩ then s ⟨k, hk⟩ else prevSlope y s k
    else prevSlope y s k := rfl

/-- Hinge weight vector for the two-piece gap spline construction. -/
def gapW {n : ℕ} (y : Fin n → ℝ) (L s : Fin (n - 1) → ℝ) :
    Fin ((n - 1) + (n - 1) + 1) → ℝ :=
  Fin.append (Fin.append
      (fun m : Fin (n - 1) ↦ if gapA y m < gapB y m then L m - prevSlope y s m.1 else 0)
      (fun m : Fin (n - 1) ↦ if gapA y m < gapB y m then s m - L m else 0))
    (fun _ : Fin 1 ↦ -prevSlope y s (n - 1))

lemma gapW_def {n : ℕ} (y : Fin n → ℝ) (L s : Fin (n - 1) → ℝ) :
    gapW y L s = Fin.append (Fin.append
        (fun m : Fin (n - 1) ↦ if gapA y m < gapB y m then L m - prevSlope y s m.1 else 0)
        (fun m : Fin (n - 1) ↦ if gapA y m < gapB y m then s m - L m else 0))
      (fun _ : Fin 1 ↦ -prevSlope y s (n - 1)) := rfl

/-- Knot vector for the two-piece gap spline construction. -/
def gapUAll {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) (r : Fin (n - 1) → ℝ) :
    Fin ((n - 1) + (n - 1) + 1) → ℝ :=
  Fin.append (Fin.append (gapA y) (gapU y r))
    (fun _ : Fin 1 ↦ y ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)

lemma gapUAll_def {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) (r : Fin (n - 1) → ℝ) :
    gapUAll hn y r = Fin.append (Fin.append (gapA y) (gapU y r))
      (fun _ : Fin 1 ↦ y ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) := rfl

/-- Two-piece continuous piecewise-linear gap spline with baseline `β₀` and slopes `L`, `s`. -/
def gapFun {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) (β₀ : ℝ)
    (L s r : Fin (n - 1) → ℝ) (t : ℝ) : ℝ :=
  β₀ + ∑ k : Fin ((n - 1) + (n - 1) + 1), gapW y L s k * max (t - gapUAll hn y r k) 0

lemma gapFun_def {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) (β₀ : ℝ)
    (L s r : Fin (n - 1) → ℝ) (t : ℝ) :
    gapFun hn y β₀ L s r t =
      β₀ + ∑ k : Fin ((n - 1) + (n - 1) + 1), gapW y L s k * max (t - gapUAll hn y r k) 0 := rfl

/-- Asymptotic right endpoint value of `gapFun` beyond the largest sample coordinate. -/
def gapEnd {n : ℕ} (y : Fin n → ℝ) (β₀ : ℝ) (L s r : Fin (n - 1) → ℝ) : ℝ :=
  β₀ + ∑ m : Fin (n - 1),
    if gapA y m < gapB y m then (L m * r m + s m * (1 - r m)) * (gapB y m - gapA y m) else 0

lemma gapEnd_def {n : ℕ} (y : Fin n → ℝ) (β₀ : ℝ) (L s r : Fin (n - 1) → ℝ) :
    gapEnd y β₀ L s r = β₀ + ∑ m : Fin (n - 1),
      if gapA y m < gapB y m then (L m * r m + s m * (1 - r m)) * (gapB y m - gapA y m)
      else 0 := rfl

/-- Sum of absolute hinge weight jumps bounding the right-derivative total variation of `gapFun`. -/
def gapTV {n : ℕ} (y : Fin n → ℝ) (L s : Fin (n - 1) → ℝ) : ℝ :=
  ∑ k : Fin ((n - 1) + (n - 1) + 1), |gapW y L s k|

lemma gapTV_def {n : ℕ} (y : Fin n → ℝ) (L s : Fin (n - 1) → ℝ) :
    gapTV y L s = ∑ k : Fin ((n - 1) + (n - 1) + 1), |gapW y L s k| := rfl

/-- Explicit expansion of `gapTV` into active left-gap jumps, interior jumps, and final tail
jump. -/
theorem gapTV_eq {n : ℕ} (y : Fin n → ℝ) (L s : Fin (n - 1) → ℝ) :
    gapTV y L s =
      (∑ m : Fin (n - 1), |if gapA y m < gapB y m then L m - prevSlope y s m.1 else 0|) +
      (∑ m : Fin (n - 1), |if gapA y m < gapB y m then s m - L m else 0|) +
      |prevSlope y s (n - 1)| := by
  dsimp only [gapTV, gapW]; rw [Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Fin.sum_univ_one, abs_neg]

private lemma gapHinge_sum_eq {n : ℕ} (hn : 0 < n) {y : Fin n → ℝ} (hy : Monotone y)
    (L s r : Fin (n - 1) → ℝ) (φ : ℝ → ℝ) :
    ∑ k : Fin ((n - 1) + (n - 1) + 1), gapW y L s k * φ (gapUAll hn y r k) =
      ∑ m : Fin (n - 1), if gapA y m < gapB y m then
        L m * φ (gapA y m) + (s m - L m) * φ (gapU y r m) - s m * φ (gapB y m) else 0 := by
  let tL (m : ℕ) : ℝ := if hm : m < n - 1 then
    if gapA y ⟨m, hm⟩ < gapB y ⟨m, hm⟩ then
      (L ⟨m, hm⟩ - prevSlope y s m) * φ (gapA y ⟨m, hm⟩) +
        (s ⟨m, hm⟩ - L ⟨m, hm⟩) * φ (gapU y r ⟨m, hm⟩) else 0 else 0
  let tR (m : ℕ) : ℝ := if hm : m < n - 1 then
    if gapA y ⟨m, hm⟩ < gapB y ⟨m, hm⟩ then
      L ⟨m, hm⟩ * φ (gapA y ⟨m, hm⟩) + (s ⟨m, hm⟩ - L ⟨m, hm⟩) * φ (gapU y r ⟨m, hm⟩) -
        s ⟨m, hm⟩ * φ (gapB y ⟨m, hm⟩) else 0 else 0
  have hprefix : ∀ (k : ℕ) (hk : k ≤ n - 1), (-prevSlope y s k) * φ (y ⟨k, by omega⟩) +
      ∑ m ∈ Finset.range k, tL m = ∑ m ∈ Finset.range k, tR m := fun k hk ↦ by
    induction k with
    | zero => simp [prevSlope]
    | succ k ih =>
      have hk_lt : k < n - 1 := by omega
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hIH := ih (by omega)
      dsimp only [tL, tR, prevSlope, gapA, gapB] at hIH ⊢; simp only [hk_lt, ↓reduceDIte]
      by_cases hgap : y ⟨k, by omega⟩ < y ⟨k + 1, by omega⟩
      · simp only [hgap, ↓reduceIte]; linarith
      · have heq : y ⟨k, by omega⟩ = y ⟨k + 1, by omega⟩ :=
          le_antisymm (hy (Fin.mk_le_mk.mpr (Nat.le_succ k))) (not_lt.mp hgap)
        simp only [hgap, ↓reduceIte, add_zero]; rw [← heq]; linarith
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [gapW, gapUAll, Fin.append_left, Fin.append_right, Fin.sum_univ_one]
  rw [← Finset.sum_add_distrib, ← sum_range_dite_fin, ← sum_range_dite_fin, add_comm]
  refine Eq.trans ?_ (hprefix (n - 1) le_rfl)
  congr 1; exact Finset.sum_congr rfl fun m _ ↦ by dsimp only [tL]; split_ifs <;> simp

private lemma sum_gapW_eq_zero {n : ℕ} (hn : 0 < n) {y : Fin n → ℝ} (hy : Monotone y)
    (L s r : Fin (n - 1) → ℝ) : ∑ k : Fin ((n - 1) + (n - 1) + 1), gapW y L s k = 0 := by
  have h := gapHinge_sum_eq hn hy L s r (fun _ ↦ 1); simp only [mul_one] at h; rw [h]
  exact Finset.sum_eq_zero fun _ _ ↦ by split_ifs <;> ring

private lemma gapU_mem_Icc {n : ℕ} {y : Fin n → ℝ} (hy : Monotone y) {r : Fin (n - 1) → ℝ}
    (hr : ∀ m, 0 ≤ r m ∧ r m ≤ 1) (m : Fin (n - 1)) :
    gapU y r m ∈ Set.Icc (gapA y m) (gapB y m) := by
  have hle : gapA y m ≤ gapB y m := hy (Fin.mk_le_mk.mpr (Nat.le_succ m.1))
  dsimp only [gapU]; exact ⟨by nlinarith [(hr m).1], by nlinarith [(hr m).2]⟩

private lemma gapU_mem_Ioo {n : ℕ} {y : Fin n → ℝ} {r : Fin (n - 1) → ℝ} {m : Fin (n - 1)}
    (hgap : gapA y m < gapB y m) (hr : 0 < r m ∧ r m < 1) :
    gapA y m < gapU y r m ∧ gapU y r m < gapB y m := by
  have hΔ : 0 < gapB y m - gapA y m := sub_pos.mpr hgap
  dsimp only [gapU]; exact ⟨by linarith [mul_pos hr.1 hΔ], by nlinarith [hr.2]⟩

private lemma gapUAll_mem_Icc {n : ℕ} (hn : 0 < n) {y : Fin n → ℝ} (hy : Monotone y)
    (r : Fin (n - 1) → ℝ) (hr : ∀ m, 0 ≤ r m ∧ r m ≤ 1)
    (k : Fin ((n - 1) + (n - 1) + 1)) :
    gapUAll hn y r k ∈ Set.Icc (y ⟨0, hn⟩) (y ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) := by
  refine Fin.addCases ?_ (fun _ ↦ ?_) k
  · intro j; refine Fin.addCases (fun m ↦ ?_) (fun m ↦ ?_) j <;>
      simp only [gapUAll, Fin.append_left, Fin.append_right]
    · exact ⟨hy (Fin.mk_le_mk.mpr (Nat.zero_le _)), hy (Fin.mk_le_mk.mpr (by omega))⟩
    · have hu := gapU_mem_Icc hy hr m; dsimp only [gapA, gapB] at hu
      exact ⟨(hy (Fin.mk_le_mk.mpr (Nat.zero_le _))).trans hu.1,
        hu.2.trans (hy (Fin.mk_le_mk.mpr (by omega)))⟩
  · simp only [gapUAll, Fin.append_right]
    exact ⟨hy (Fin.mk_le_mk.mpr (Nat.zero_le _)), le_rfl⟩

private lemma rightDeriv_gapFun {n : ℕ} (hn : 0 < n) {y : Fin n → ℝ} (hy : Monotone y)
    (β₀ : ℝ) (L s r : Fin (n - 1) → ℝ) (hr : ∀ m, 0 < r m ∧ r m < 1) (t : ℝ) :
    rightDeriv (gapFun hn y β₀ L s r) t = ∑ m : Fin (n - 1), if gapA y m < gapB y m then
      (if gapA y m ≤ t ∧ t < gapU y r m then L m
       else if gapU y r m ≤ t ∧ t < gapB y m then s m else 0) else 0 := by
  have hrd : rightDeriv (gapFun hn y β₀ L s r) t = _ :=
    rightDeriv_hinge β₀ (gapW y L s) (gapUAll hn y r) t
  rw [hrd, gapHinge_sum_eq hn hy L s r (fun z ↦ if z ≤ t then (1 : ℝ) else 0)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hgap : gapA y m < gapB y m
  · obtain ⟨hua, hub⟩ := gapU_mem_Ioo hgap (hr m)
    rcases lt_or_ge t (gapA y m) with ht1 | ht1
    · simp [hgap, ht1.not_ge, (ht1.trans hua).not_ge, (ht1.trans (hua.trans hub)).not_ge]
    · rcases lt_or_ge t (gapU y r m) with ht2 | ht2
      · simp [hgap, ht1, ht2, ht2.not_ge, (ht2.trans hub).not_ge]
      · rcases lt_or_ge t (gapB y m) with ht3 | ht3
        · simp [hgap, hua.le.trans ht2, ht2.not_gt, ht2, ht3, ht3.not_ge]
        · simp [hgap, hua.le.trans ht2, ht2.not_gt, ht2, ht3.not_gt, ht3]
  · simp [hgap]

/-- Sample-point right derivative formula for the two-piece gap hinge function `gapFun`. -/
theorem rightDeriv_gapFun_sample {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (β₀ : ℝ)
    (L s r : Fin (n - 1) → ℝ) (hr : ∀ m, 0 < r m ∧ r m < 1) (i : Fin n) :
    let y := x ∘ Tuple.sort x
    rightDeriv (gapFun hn y β₀ L s r) (x i) = ∑ m : Fin (n - 1),
      if gapA y m < gapB y m ∧ gapA y m ≤ x i ∧ x i < gapB y m then L m else 0 := by
  intro y; rw [rightDeriv_gapFun hn (Tuple.monotone_sort x) β₀ L s r hr (x i)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hgap : gapA y m < gapB y m
  · obtain ⟨hua, hub⟩ := gapU_mem_Ioo hgap (hr m)
    set j₀ := (Tuple.sort x).symm i; have hxi : x i = y j₀ := by simp [y, j₀]
    by_cases hmem : gapA y m ≤ x i ∧ x i < gapB y m
    · have hj_le : j₀.1 ≤ m.1 := by
        by_contra! hgt
        exact hmem.2.not_ge ((Tuple.monotone_sort x (Fin.mk_le_mk.mpr
          (Nat.succ_le_of_lt hgt))).trans_eq hxi.symm)
      have hle_a : x i ≤ gapA y m := hxi.trans_le
        (Tuple.monotone_sort x (show j₀ ≤ ⟨m.1, by omega⟩ from Fin.mk_le_mk.mpr hj_le))
      simp [y, hgap, hmem.1, hmem.2, hle_a.trans_lt hua]
    · rcases lt_or_ge (x i) (gapA y m) with hlt | hge
      · simp [y, hgap, hlt.not_ge, (hlt.trans hua).not_ge]
      · have hge_b : gapB y m ≤ x i := by contrapose! hmem; exact ⟨hge, hmem⟩
        have hnot_u : ¬ x i < gapU y r m := fun h ↦ hge_b.not_gt (h.trans hub)
        simp [y, hgap, hge_b.not_gt, hnot_u]
  · simp [y, hgap]

/-- Right-tail saturation value of `gapFun` at or above the last sorted coordinate. -/
theorem gapFun_right_eq {n : ℕ} (hn : 0 < n) {y : Fin n → ℝ} (hy : Monotone y)
    (β₀ : ℝ) (L s r : Fin (n - 1) → ℝ) (hr : ∀ m, 0 ≤ r m ∧ r m ≤ 1)
    {t : ℝ} (ht : y ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ≤ t) :
    gapFun hn y β₀ L s r t = gapEnd y β₀ L s r := by
  dsimp only [gapFun, gapEnd]; congr 1
  rw [gapHinge_sum_eq hn hy L s r (fun z ↦ max (t - z) 0)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hgap : gapA y m < gapB y m
  · have hm_b : gapB y m ≤ t := (hy (Fin.mk_le_mk.mpr (by omega))).trans ht
    have hm_u : gapU y r m ≤ t := (gapU_mem_Icc hy hr m).2.trans hm_b
    have hm_a : gapA y m ≤ t := (hy (Fin.mk_le_mk.mpr (Nat.le_succ m.1))).trans hm_b
    simp only [hgap, ↓reduceIte, max_eq_left (sub_nonneg.mpr hm_a),
      max_eq_left (sub_nonneg.mpr hm_u), max_eq_left (sub_nonneg.mpr hm_b)]
    dsimp only [gapU]; ring
  · simp [hgap]

/-- Membership of an admissible two-piece gap hinge function `gapFun` in `classD1`. -/
theorem gapFun_mem_classD1 {n : ℕ} (hn : 0 < n) {σ b : ℝ} (x : Fin n → ℝ)
    (β₀ : ℝ) (L s r : Fin (n - 1) → ℝ)
    (hL : ∀ m, 0 ≤ L m) (hs : ∀ m, 0 ≤ s m) (hr : ∀ m, 0 < r m ∧ r m < 1)
    (hlo : sampleMin hn x - b ≤ β₀)
    (hhi : gapEnd (x ∘ Tuple.sort x) β₀ L s r ≤ sampleMax hn x + b)
    (htv : gapTV (x ∘ Tuple.sort x) L s ≤ tauBound σ hn b x) :
    gapFun hn (x ∘ Tuple.sort x) β₀ L s r ∈ classD1 σ hn b x := by
  let y := x ∘ Tuple.sort x; have hy := Tuple.monotone_sort x
  have hr' : ∀ m, 0 ≤ r m ∧ r m ≤ 1 := fun m ↦ ⟨(hr m).1.le, (hr m).2.le⟩
  have hac : ∀ c₁ c₂, AbsolutelyContinuousOnInterval (gapFun hn y β₀ L s r) c₁ c₂ :=
    fun c₁ c₂ ↦ hinge_absolutelyContinuousOnInterval β₀ (gapW y L s) (gapUAll hn y r) c₁ c₂
  have hmono : Monotone (gapFun hn y β₀ L s r) :=
    monotone_of_absCont_rightDeriv_nonneg hac fun t ↦ by
      rw [rightDeriv_gapFun hn hy β₀ L s r hr t]
      exact Finset.sum_nonneg fun m _ ↦ by
        split_ifs <;> [exact hL m; exact hs m; exact le_rfl; exact le_rfl]
  have hleft : ∀ t ≤ sampleMin hn x, gapFun hn y β₀ L s r t = β₀ := fun t ht ↦
    hinge_eq_left_of_le β₀ (gapW y L s) (gapUAll hn y r)
      (fun k ↦ (sorted_eq_sampleMin hn x).symm ▸ (gapUAll_mem_Icc hn hy r hr' k).1) ht
  have hright : ∀ t ≥ sampleMax hn x, gapFun hn y β₀ L s r t = gapEnd y β₀ L s r := fun t ht ↦
    gapFun_right_eq hn hy β₀ L s r hr' ((sorted_eq_sampleMax hn x).trans_le ht)
  refine ⟨fun t ↦ ⟨hlo.trans ?_, le_trans ?_ hhi⟩, hmono, hac,
    (eVariationOn_rightDeriv_hinge_le β₀ (gapW y L s) (gapUAll hn y r)).trans
      (ENNReal.ofReal_le_ofReal htv)⟩
  · rcases le_or_gt t (sampleMin hn x) with ht | ht <;>
      [rw [hleft t ht]; exact (hleft (sampleMin hn x) le_rfl).symm.trans_le (hmono ht.le)]
  · rcases le_or_gt (sampleMax hn x) t with ht | ht <;>
      [rw [hright t ht]; exact (hmono ht.le).trans_eq (hright (sampleMax hn x) le_rfl)]

/-- Representation of any `g ∈ classD1` by a matching two-piece gap hinge function `gapFun`. -/
theorem exists_hinge_pwl_of_mem_classD1 {n : ℕ} (hn : 0 < n) {σ b : ℝ} (hb : 0 ≤ b)
    (x : Fin n → ℝ) {g : ℝ → ℝ} (hg : g ∈ classD1 σ hn b x) :
    ∃ (L s r : Fin (n - 1) → ℝ),
      (∀ m, 0 ≤ L m ∧ 0 ≤ s m ∧ 0 < r m ∧ r m < 1) ∧
      gapTV (x ∘ Tuple.sort x) L s ≤ tauBound σ hn b x ∧
      let g_tilde : ℝ → ℝ := gapFun hn (x ∘ Tuple.sort x) (g (sampleMin hn x)) L s r
      g_tilde ∈ classD1 σ hn b x ∧ (∀ i : Fin n, g_tilde (x i) = g (x i)) ∧
      (∀ i : Fin n, rightDeriv g_tilde (x i) ≤ rightDeriv g (x i)) ∧
      (∀ i : Fin n, x i < sampleMax hn x → rightDeriv g_tilde (x i) = rightDeriv g (x i)) ∧
      (∀ t ≤ sampleMin hn x, g_tilde t = g (sampleMin hn x)) ∧
      (∀ t ≥ sampleMax hn x, g_tilde t = g (sampleMax hn x)) := by
  have hnn : ∀ t, 0 ≤ rightDeriv g t := fun t ↦
    (rightDeriv_nonneg_and_le_tauBound_of_mem_classD1 hb hg t).1
  let perm := Tuple.sort x; let y : Fin n → ℝ := x ∘ perm
  have hy_mono : Monotone y := Tuple.monotone_sort x
  have hy_min : y ⟨0, hn⟩ = sampleMin hn x := sorted_eq_sampleMin hn x
  have hy_max : y ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = sampleMax hn x := sorted_eq_sampleMax hn x
  have hgap_all : ∀ m : Fin (n - 1), ∃ p u s : ℝ, p ∈ Set.Icc (gapA y m) (gapB y m) ∧
      (gapA y m < gapB y m → u ∈ Set.Ioo (gapA y m) (gapB y m)) ∧ 0 ≤ s ∧
      (gapA y m < gapB y m →
        rightDeriv g (gapA y m) * (u - gapA y m) + s * (gapB y m - u) =
          g (gapB y m) - g (gapA y m)) ∧
      min (rightDeriv g (gapA y m)) (rightDeriv g p) ≤ s ∧
      s ≤ max (rightDeriv g (gapA y m)) (rightDeriv g p) := fun m ↦ by
    by_cases hgap : gapA y m < gapB y m
    · obtain ⟨p, u, s, hp, hu, hs, heq, hmin, hmax⟩ := gap_piece_params hg.2.2.1 hnn hgap
      exact ⟨p, u, s, hp, fun _ ↦ hu, hs, fun _ ↦ heq, hmin, hmax⟩
    · have heq_ab := le_antisymm (hy_mono (Fin.mk_le_mk.mpr (Nat.le_succ m.1))) (not_lt.mp hgap)
      exact ⟨gapA y m, gapA y m, rightDeriv g (gapA y m), ⟨le_rfl, heq_ab.le⟩,
        fun h ↦ absurd h hgap, hnn _, fun h ↦ absurd h hgap, min_le_left _ _, le_max_left _ _⟩
  choose p u_gap s_chain hp_mem hu_mem hs_nn hs_eq hs_min hs_max using hgap_all
  let L_chain : Fin (n - 1) → ℝ := fun m ↦ rightDeriv g (gapA y m)
  let L_full : Fin (n - 1) → ℝ := fun m ↦ if gapA y m < gapB y m then L_chain m else 0
  let s_full : Fin (n - 1) → ℝ := fun m ↦ if gapA y m < gapB y m then s_chain m else 0
  let r_full : Fin (n - 1) → ℝ := fun m ↦
    if gapA y m < gapB y m then (u_gap m - gapA y m) / (gapB y m - gapA y m) else 1 / 2
  have hfull_cond : ∀ m, 0 ≤ L_full m ∧ 0 ≤ s_full m ∧ 0 < r_full m ∧ r_full m < 1 := fun m ↦ by
    by_cases hgap : gapA y m < gapB y m
    · have hΔ := sub_pos.mpr hgap; have hu := hu_mem m hgap
      refine ⟨by simp [L_full, hgap, L_chain, hnn], by simp [s_full, hgap, hs_nn],
        by simp only [r_full, hgap, ↓reduceIte]; exact div_pos (sub_pos.mpr hu.1) hΔ,
        by simp only [r_full, hgap, ↓reduceIte, div_lt_one hΔ]; linarith [hu.2]⟩
    · simp [L_full, s_full, r_full, hgap]; norm_num
  have hu_full_eq : ∀ m, gapA y m < gapB y m → gapU y r_full m = u_gap m := fun m hgap ↦ by
    simp only [gapU, r_full, hgap, ↓reduceIte, div_mul_cancel₀ _ (sub_pos.mpr hgap).ne']; ring
  have htv_le : gapTV y L_full s_full ≤ tauBound σ hn b x := by
    rcases Nat.eq_zero_or_pos (n - 1) with hM0 | hM_pos
    · have h0 : ∀ m : Fin (n - 1), False := fun m ↦ Nat.not_lt_zero m.1 (hM0 ▸ m.isLt)
      rw [gapTV_eq,
        Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin (n - 1)))) (fun m _ ↦ (h0 m).elim),
        Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin (n - 1)))) (fun m _ ↦ (h0 m).elim),
        hM0, prevSlope, abs_zero, add_zero, add_zero]
      exact tauBound_nonneg _ _ _ _
    let L_ext : ℕ → ℝ := fun k ↦ if hk : k < n - 1 then L_chain ⟨k, hk⟩ else 0
    let lhs_m : ℕ → ℝ := fun m ↦ if hm : m < n - 1 then
      |if gapA y ⟨m, hm⟩ < gapB y ⟨m, hm⟩ then L_full ⟨m, hm⟩ - prevSlope y s_full m else 0| +
      |if gapA y ⟨m, hm⟩ < gapB y ⟨m, hm⟩ then s_full ⟨m, hm⟩ - L_full ⟨m, hm⟩ else 0| else 0
    let rhs_m : ℕ → ℝ := fun m ↦ if hm : m < n - 1 then
      |s_chain ⟨m, hm⟩ - L_ext m| + |L_ext (m + 1) - s_chain ⟨m, hm⟩| else 0
    have htv_ind : ∀ k ≤ n - 1, (∑ m ∈ Finset.range k, lhs_m m) +
        |L_ext k - prevSlope y s_full k| ≤ |L_ext 0| + ∑ m ∈ Finset.range k, rhs_m m := by
      intro k hk; induction k with
      | zero => simp [prevSlope]
      | succ k ih =>
        have hk_lt : k < n - 1 := by omega
        rw [Finset.sum_range_succ, Finset.sum_range_succ]; have hIH := ih (by omega)
        dsimp only [lhs_m, rhs_m]; simp only [prevSlope, hk_lt, ↓reduceDIte]
        by_cases hgap : gapA y ⟨k, hk_lt⟩ < gapB y ⟨k, hk_lt⟩
        · simp only [hgap, ↓reduceIte, L_full, L_ext, hk_lt, ↓reduceDIte, s_full] at hIH ⊢
          linarith
        · have hp_eq : p ⟨k, hk_lt⟩ = gapA y ⟨k, hk_lt⟩ := le_antisymm ((hp_mem _).2.trans
            (le_antisymm (hy_mono (Fin.mk_le_mk.mpr (Nat.le_succ k))) (not_lt.mp hgap)).symm.le)
            (hp_mem _).1
          have hs_eq_L : s_chain ⟨k, hk_lt⟩ = L_ext k := by
            have h1 := hs_min ⟨k, hk_lt⟩; have h2 := hs_max ⟨k, hk_lt⟩
            rw [hp_eq, min_self] at h1; rw [hp_eq, max_self] at h2
            simpa [L_ext, hk_lt, L_chain] using le_antisymm h2 h1
          simp only [hgap, ↓reduceIte, abs_zero, add_zero] at hIH ⊢
          linarith [abs_sub_le (L_ext (k + 1)) (L_ext k) (prevSlope y s_full k),
            abs_nonneg (s_chain ⟨k, hk_lt⟩ - L_ext k),
            show |L_ext (k + 1) - L_ext k| = |L_ext (k + 1) - s_chain ⟨k, hk_lt⟩| by rw [hs_eq_L]]
    have htv_bound_chain : gapTV y L_full s_full ≤
        |L_chain ⟨0, hM_pos⟩| + (∑ m : Fin (n - 1), |s_chain m - L_chain m|) +
          (∑ k : Fin (n - 1 - 1), |L_chain ⟨k.1 + 1, by omega⟩ - s_chain ⟨k.1, by omega⟩|) +
          |0 - s_chain ⟨n - 1 - 1, Nat.sub_lt hM_pos Nat.one_pos⟩| := by
      have hM_ind := htv_ind (n - 1) le_rfl
      have hLHS : ∑ m ∈ Finset.range (n - 1), lhs_m m =
          (∑ m : Fin (n - 1),
            |if gapA y m < gapB y m then L_full m - prevSlope y s_full m.1 else 0|) +
          (∑ m : Fin (n - 1), |if gapA y m < gapB y m then s_full m - L_full m else 0|) := by
        dsimp only [lhs_m]
        rw [sum_range_dite_fin (fun m ↦
          |if gapA y m < gapB y m then L_full m - prevSlope y s_full m.1 else 0| +
          |if gapA y m < gapB y m then s_full m - L_full m else 0|), Finset.sum_add_distrib]
      have hRHS : ∑ m ∈ Finset.range (n - 1), rhs_m m =
          (∑ m : Fin (n - 1), |s_chain m - L_chain m|) +
          ((∑ k : Fin (n - 1 - 1), |L_chain ⟨k.1 + 1, by omega⟩ - s_chain ⟨k.1, by omega⟩|) +
            |0 - s_chain ⟨n - 1 - 1, Nat.sub_lt hM_pos Nat.one_pos⟩|) := by
        dsimp only [rhs_m]
        rw [sum_range_dite_fin (fun m ↦ |s_chain m - L_ext m.1| + |L_ext (m.1 + 1) - s_chain m|),
          Finset.sum_add_distrib]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun m _ ↦ by simp [L_ext, m.isLt]) ?_
        rw [fin_sum_castSucc_split hM_pos (fun m ↦ |L_ext (m.1 + 1) - s_chain m|)]
        exact congrArg₂ (· + ·)
          (Finset.sum_congr rfl fun k _ ↦ by simp [L_ext, show k.1 + 1 < n - 1 by omega])
          (by simp [L_ext, show ¬ n - 1 - 1 + 1 < n - 1 by omega])
      rw [hLHS, show L_ext 0 = L_chain ⟨0, hM_pos⟩ by simp [L_ext, hM_pos],
        show L_ext (n - 1) = 0 by simp [L_ext], zero_sub, abs_neg, hRHS] at hM_ind
      rw [gapTV_eq]; linarith
    refine htv_bound_chain.trans (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    have hε2 : 0 < ε / 2 := half_pos hε
    obtain ⟨tL, htL_lt, htL_rd⟩ := exists_rightDeriv_lt_on_Icc hn hb hg
      (gapA y ⟨0, hM_pos⟩ - 1 - (sampleMax hn x - sampleMin hn x + 2 * b + 1) / (ε / 2)) hε2
    obtain ⟨tR, htR_mem, htR_rd⟩ := exists_rightDeriv_lt_on_Icc hn hb hg
      (gapB y ⟨n - 1 - 1, Nat.sub_lt hM_pos Nat.one_pos⟩ + 1) hε2
    have htL_a0 : tL < gapA y ⟨0, hM_pos⟩ := by linarith [htL_lt.2]
    have htR_b : gapB y ⟨n - 1 - 1, Nat.sub_lt hM_pos Nat.one_pos⟩ < tR := by linarith [htR_mem.1]
    let chain : ℕ → ℝ := fun r ↦ if r = 0 then tL else if hr : r ≤ 2 * (n - 1) then
      if r % 2 = 1 then gapA y ⟨(r - 1) / 2, by omega⟩ else p ⟨(r - 2) / 2, by omega⟩ else tR
    have hodd : ∀ j : ℕ, (hj : j < n - 1) → chain (2 * j + 1) = gapA y ⟨j, hj⟩ := fun j hj ↦ by
      simp [chain, show 2 * j + 1 ≤ 2 * (n - 1) by omega, show (2 * j + 1) % 2 = 1 by omega]
    have heven : ∀ j : ℕ, (hj : j < n - 1) → chain (2 * j + 2) = p ⟨j, hj⟩ := fun j hj ↦ by
      simp [chain, show 2 * j + 2 ≤ 2 * (n - 1) by omega]
    have hchain_mono : Monotone chain := monotone_nat_of_le_succ fun r ↦ by
      rcases eq_or_ne r 0 with rfl | hr0
      · rw [show chain 0 = tL from rfl, show (0 : ℕ) + 1 = 2 * 0 + 1 by rfl, hodd 0 hM_pos]
        exact htL_a0.le
      · rcases lt_or_ge r (2 * (n - 1)) with hr1 | hr1
        · rcases Nat.mod_two_eq_zero_or_one r with hmod | hmod
          · rw [show r = 2 * (r / 2 - 1) + 2 by omega, heven _ (by omega),
              show 2 * (r / 2 - 1) + 2 + 1 = 2 * (r / 2) + 1 by omega, hodd _ (by omega)]
            exact (hp_mem _).2.trans (le_of_eq (congrArg y (Fin.ext (by dsimp; omega))))
          · rw [show r = 2 * ((r - 1) / 2) + 1 by omega, hodd _ (by omega),
              show 2 * ((r - 1) / 2) + 1 + 1 = 2 * ((r - 1) / 2) + 2 by omega, heven _ (by omega)]
            exact (hp_mem _).1
        · rcases eq_or_lt_of_le hr1 with rfl | hr2
          · rw [show 2 * (n - 1) = 2 * (n - 1 - 1) + 2 by omega, heven _ (by omega)]
            simpa [chain, show ¬ 2 * (n - 1 - 1) + 2 + 1 ≤ 2 * (n - 1) by omega] using
              (hp_mem _).2.trans htR_b.le
          · simp [chain, hr0, show ¬ r ≤ 2 * (n - 1) by omega, show ¬ r + 1 ≤ 2 * (n - 1) by omega]
    have hchain_real : ∑ r ∈ Finset.range (2 * (n - 1) + 1),
        |rightDeriv g (chain (r + 1)) - rightDeriv g (chain r)| ≤ tauBound σ hn b x := by
      have hsum_le : ∑ r ∈ Finset.range (2 * (n - 1) + 1),
          edist (rightDeriv g (chain (r + 1))) (rightDeriv g (chain r)) ≤
          ENNReal.ofReal (tauBound σ hn b x) :=
        (eVariationOn.sum_le hchain_mono fun _ ↦ Set.mem_univ _).trans hg.2.2.2
      simp_rw [edist_dist, Real.dist_eq,
        ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _] at hsum_le
      exact (ENNReal.ofReal_le_ofReal_iff (tauBound_nonneg σ hn b x)).mp hsum_le
    have hchain_expand := chain_tv_expand_aux hM_pos L_chain (fun j ↦ rightDeriv g (p j))
      (rightDeriv g tL) (rightDeriv g tR) (fun r ↦ rightDeriv g (chain r)) rfl
      (fun j hj ↦ by rw [hodd j hj]) (fun j hj ↦ by rw [heven j hj]) (by simp [chain])
    have hbetw : (∑ j : Fin (n - 1), |s_chain j - L_chain j|) +
        (∑ k : Fin (n - 1 - 1), |L_chain ⟨k.1 + 1, by omega⟩ - s_chain ⟨k.1, by omega⟩|) +
        |0 - s_chain ⟨n - 1 - 1, Nat.sub_lt hM_pos Nat.one_pos⟩| ≤
        (∑ j : Fin (n - 1), |rightDeriv g (p j) - L_chain j|) + (∑ k : Fin (n - 1 - 1),
          |L_chain ⟨k.1 + 1, by omega⟩ - rightDeriv g (p ⟨k.1, by omega⟩)|) +
          |0 - rightDeriv g (p ⟨n - 1 - 1, Nat.sub_lt hM_pos Nat.one_pos⟩)| := by
      rw [fin_sum_castSucc_split hM_pos (fun j ↦ |s_chain j - L_chain j|),
        fin_sum_castSucc_split hM_pos (fun j ↦ |rightDeriv g (p j) - L_chain j|)]
      have hlast_b := abs_sub_add_abs_sub_le_of_between (C := 0)
        (hs_min ⟨n - 1 - 1, Nat.sub_lt hM_pos Nat.one_pos⟩)
        (hs_max ⟨n - 1 - 1, Nat.sub_lt hM_pos Nat.one_pos⟩)
      have hsum_b := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (n - 1 - 1)))) fun k _ ↦
        abs_sub_add_abs_sub_le_of_between (C := L_chain ⟨k.1 + 1, by omega⟩)
          (hs_min ⟨k.1, by omega⟩) (hs_max ⟨k.1, by omega⟩)
      simp only [Finset.sum_add_distrib] at hsum_b; linarith
    have hleft_end : |L_chain ⟨0, hM_pos⟩| ≤
        |L_chain ⟨0, hM_pos⟩ - rightDeriv g tL| + ε / 2 := by
      have h1 := abs_sub_le (L_chain ⟨0, hM_pos⟩) (rightDeriv g tL) 0
      simp only [sub_zero, abs_of_nonneg (hnn tL)] at h1; linarith [htL_rd.le]
    have hright_end : |0 - rightDeriv g (p ⟨n - 1 - 1, Nat.sub_lt hM_pos Nat.one_pos⟩)| ≤
        |rightDeriv g tR - rightDeriv g (p ⟨n - 1 - 1, Nat.sub_lt hM_pos Nat.one_pos⟩)| +
          ε / 2 := by
      have h1 := abs_sub_le 0 (rightDeriv g tR)
        (rightDeriv g (p ⟨n - 1 - 1, Nat.sub_lt hM_pos Nat.one_pos⟩))
      simp only [zero_sub, abs_neg, abs_of_nonneg (hnn tR)] at h1 ⊢; linarith [htR_rd.le]
    linarith [hchain_expand, hchain_real]
  let g_tilde : ℝ → ℝ := gapFun hn y (g (sampleMin hn x)) L_full s_full r_full
  have hgtilde_y : ∀ k : ℕ, (hk : k < n) → g_tilde (y ⟨k, hk⟩) = g (y ⟨k, hk⟩) := fun k hk ↦ by
    dsimp only [g_tilde]
    rw [gapFun_def, gapHinge_sum_eq hn hy_mono L_full s_full r_full (fun z ↦ max (y ⟨k, hk⟩ - z) 0)]
    have hterm : ∀ m : Fin (n - 1),
        (if gapA y m < gapB y m then L_full m * max (y ⟨k, hk⟩ - gapA y m) 0 +
          (s_full m - L_full m) * max (y ⟨k, hk⟩ - gapU y r_full m) 0 -
          s_full m * max (y ⟨k, hk⟩ - gapB y m) 0 else 0) =
        if m.1 < k then g (gapB y m) - g (gapA y m) else 0 := fun m ↦ by
      by_cases hgap : gapA y m < gapB y m
      · have hau := (hu_mem m hgap).1; have hub := (hu_mem m hgap).2
        by_cases hmk : m.1 < k
        · have hb_le : gapB y m ≤ y ⟨k, hk⟩ := hy_mono (Fin.mk_le_mk.mpr hmk)
          simp only [hgap, ↓reduceIte, hmk, hu_full_eq m hgap,
            max_eq_left (sub_nonneg.mpr (hau.le.trans (hub.le.trans hb_le))),
            max_eq_left (sub_nonneg.mpr (hub.le.trans hb_le)),
            max_eq_left (sub_nonneg.mpr hb_le), L_full, s_full]
          rw [← hs_eq m hgap]; ring
        · have hk_le : y ⟨k, hk⟩ ≤ gapA y m := hy_mono (Fin.mk_le_mk.mpr (not_lt.mp hmk))
          simp [hgap, hmk, hu_full_eq m hgap, max_eq_right (sub_nonpos.mpr hk_le),
            max_eq_right (sub_nonpos.mpr (hk_le.trans hau.le)),
            max_eq_right (sub_nonpos.mpr (hk_le.trans (hau.le.trans hub.le)))]
      · have heq : gapA y m = gapB y m := le_antisymm
          (hy_mono (Fin.mk_le_mk.mpr (Nat.le_succ m.1))) (not_lt.mp hgap)
        simp [heq]
    simp_rw [hterm]; simp_rw [gapB_def, gapA_def]
    rw [fin_sum_sub_telescope (fun i ↦ g (y i)) k hk, hy_min]; ring
  have hend_eq : gapEnd y (g (sampleMin hn x)) L_full s_full r_full = g (sampleMax hn x) := by
    have h1 := gapFun_right_eq hn hy_mono (g (sampleMin hn x)) L_full s_full r_full
      (fun m ↦ ⟨(hfull_cond m).2.2.1.le, (hfull_cond m).2.2.2.le⟩) le_rfl
    have hy_end := hgtilde_y (n - 1) (Nat.sub_lt hn Nat.one_pos)
    dsimp only [g_tilde] at hy_end; rw [← h1, hy_end, hy_max]
  have hgtilde_mem : g_tilde ∈ classD1 σ hn b x :=
    gapFun_mem_classD1 hn x (g (sampleMin hn x)) L_full s_full r_full
      (fun m ↦ (hfull_cond m).1) (fun m ↦ (hfull_cond m).2.1)
      (fun m ↦ (hfull_cond m).2.2) (hg.1 _).1 (by rw [hend_eq]; exact (hg.1 _).2) htv_le
  have hgtilde_eval : ∀ i : Fin n, g_tilde (x i) = g (x i) := fun i ↦ by
    set j₀ := perm.symm i
    rw [show x i = y j₀ by simp [y, perm, j₀]]; exact hgtilde_y j₀.1 j₀.isLt
  have hgtilde_left : ∀ t ≤ sampleMin hn x, g_tilde t = g (sampleMin hn x) := fun t ht ↦
    hinge_eq_left_of_le (g (sampleMin hn x)) (gapW y L_full s_full) (gapUAll hn y r_full)
      (fun k ↦ hy_min ▸ (gapUAll_mem_Icc hn hy_mono r_full
        (fun m ↦ ⟨(hfull_cond m).2.2.1.le, (hfull_cond m).2.2.2.le⟩) k).1) ht
  have hgtilde_right : ∀ t ≥ sampleMax hn x, g_tilde t = g (sampleMax hn x) := fun t ht ↦
    hend_eq ▸ gapFun_right_eq hn hy_mono _ _ _ _
      (fun m ↦ ⟨(hfull_cond m).2.2.1.le, (hfull_cond m).2.2.2.le⟩) (hy_max.trans_le ht)
  have hgtilde_rd_eq : ∀ i : Fin n, x i < sampleMax hn x →
      rightDeriv g_tilde (x i) = rightDeriv g (x i) := fun i hi_lt ↦ by
    set j₀ := perm.symm i; have hxi : x i = y j₀ := by simp [y, perm, j₀]
    have hy_lt : y j₀ < y ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by rw [← hxi, hy_max]; exact hi_lt
    let S_ge := Finset.univ.filter fun m : Fin (n - 1) ↦ j₀.1 ≤ m.1 ∧ gapA y m < gapB y m
    have hS_ne : S_ge.Nonempty := by
      by_contra! hno
      exact hy_lt.ne (sorted_eq_of_no_gap y j₀.1 (n - 1) (Nat.le_sub_one_of_lt j₀.isLt)
        (Nat.sub_lt hn Nat.one_pos) fun m hm1 _ ↦ le_antisymm
          (hy_mono (Fin.mk_le_mk.mpr (Nat.le_succ m.1))) (not_lt.mp fun hlt ↦
            Finset.notMem_empty m (hno ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1, hlt⟩)))
    let m_min := S_ge.min' hS_ne
    have hm_mem := Finset.mem_filter.mp (Finset.min'_mem S_ge hS_ne)
    have hm_gap : gapA y m_min < gapB y m_min := hm_mem.2.2
    have hay : gapA y m_min = x i := by
      rw [hxi]; symm
      refine sorted_eq_of_no_gap y j₀.1 m_min.1 hm_mem.2.1 (by omega) fun m hm1 hm2 ↦ ?_
      by_contra hne
      exact (Fin.lt_def.mp (Fin.mk_lt_mk.mpr hm2)).not_ge (Finset.min'_le S_ge m
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1,
          lt_of_le_of_ne (hy_mono (Fin.mk_le_mk.mpr (Nat.le_succ m.1))) hne⟩))
    rw [rightDeriv_gapFun_sample hn x _ _ _ _ (fun m ↦ (hfull_cond m).2.2) i]
    have hterm : ∀ m : Fin (n - 1),
        (if gapA y m < gapB y m ∧ gapA y m ≤ x i ∧ x i < gapB y m then L_full m else 0) =
        if m = m_min then L_chain m_min else 0 := fun m ↦ by
      rcases lt_trichotomy m m_min with hlt | rfl | hgt
      · simp [(show gapB y m ≤ x i by rw [← hay]; exact hy_mono (Fin.mk_le_mk.mpr hlt)).not_gt,
          hlt.ne]
      · simp [hm_gap, hay.le, hay ▸ hm_gap, L_full]
      · simp [(show x i < gapA y m by
          rw [← hay]; exact hm_gap.trans_le (hy_mono (Fin.mk_le_mk.mpr hgt))).not_ge, hgt.ne']
    rw [Finset.sum_congr rfl fun m _ ↦ hterm m, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, L_chain, hay]
  have hgtilde_rd_le : ∀ i : Fin n, rightDeriv g_tilde (x i) ≤ rightDeriv g (x i) := fun i ↦ by
    rcases lt_or_ge (x i) (sampleMax hn x) with hlt | hge
    · exact (hgtilde_rd_eq i hlt).le
    · rw [rightDeriv_gapFun_sample hn x _ _ _ _ (fun m ↦ (hfull_cond m).2.2) i]
      exact (Finset.sum_eq_zero fun m _ ↦ ite_eq_right_iff.mpr fun ⟨_, _, hlt⟩ ↦ False.elim
        (hlt.not_ge ((hy_mono (Fin.mk_le_mk.mpr m.isLt)).trans (hy_max.trans_le hge)))).trans_le
        (hnn (x i))
  exact ⟨L_full, s_full, r_full, hfull_cond, htv_le, hgtilde_mem, hgtilde_eval,
    hgtilde_rd_le, hgtilde_rd_eq, hgtilde_left, hgtilde_right⟩

/-- Monotone piecewise-linear reduction in `classD1` with at most `2 * n` knots
(`prop-pwl` / Section 3 of `arXiv:2205.00336`). -/
theorem pwl_implementation_monotone {n : ℕ} (hn : 0 < n) {σ b : ℝ} (hb : 0 ≤ b)
    (x : Fin n → ℝ) {g : ℝ → ℝ} (hg : g ∈ classD1 σ hn b x) :
    ∃ g_tilde : ℝ → ℝ, g_tilde ∈ classD1 σ hn b x ∧
      IsPiecewiseLinearWithKnots g_tilde (2 * n) ∧
      (∀ i : Fin n, g_tilde (x i) = g (x i)) ∧
      (∀ i : Fin n, rightDeriv g_tilde (x i) ≤ rightDeriv g (x i)) ∧
      (∀ i : Fin n, x i < sampleMax hn x → rightDeriv g_tilde (x i) = rightDeriv g (x i)) ∧
      sureLossRight σ g_tilde x ≤ sureLossRight σ g x ∧
      (∀ t ≤ sampleMin hn x, g_tilde t = g (sampleMin hn x)) ∧
      (∀ t ≥ sampleMax hn x, g_tilde t = g (sampleMax hn x)) := by
  obtain ⟨L, s, r, _, _, hmem, hev, hle, heq, hleft, hright⟩ :=
    exists_hinge_pwl_of_mem_classD1 hn hb x hg
  refine ⟨gapFun hn (x ∘ Tuple.sort x) (g (sampleMin hn x)) L s r, hmem,
    (hinge_isPiecewiseLinearWithKnots _ _ _).mono (by omega), hev, hle, heq, ?_, hleft, hright⟩
  rw [sureLossRight_def, sureLossRight_def]; simp_rw [hev]
  linarith [mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hle i)
    (show 0 ≤ 2 * σ ^ 2 * (n : ℝ)⁻¹ by positivity)]

end MonotonePWL

/-! ### 3. Carathéodory `(n + 3)`-Knot Reduction (`\ref{thrm-pwl-implementation}`) -/

section CaratheodoryReduction

private lemma caratheodory_reduce_hinge {n : ℕ} (x : Fin n → ℝ) (a_min a_max B β₀ : ℝ)
    {K : ℕ} (w u : Fin K → ℝ) (hw_sum : ∑ k : Fin K, w k = 0)
    (hw_abs : ∑ k : Fin K, |w k| ≤ B) (hu_mem : ∀ k : Fin K, u k ∈ Set.Icc a_min a_max) :
    let g_tilde : ℝ → ℝ := fun t ↦ β₀ + ∑ k : Fin K, w k * max (t - u k) 0
    ∃ g_car : ℝ → ℝ, IsPiecewiseLinearWithKnots g_car (n + 3) ∧
      (∀ a c, AbsolutelyContinuousOnInterval g_car a c) ∧
      eVariationOn (rightDeriv g_car) Set.univ ≤ ENNReal.ofReal B ∧
      (∀ i : Fin n, g_car (x i) = g_tilde (x i)) ∧
      ∑ i : Fin n, rightDeriv g_car (x i) = ∑ i : Fin n, rightDeriv g_tilde (x i) ∧
      (∀ t < a_min, rightDeriv g_car t = 0) ∧ (∀ t ≥ a_max, rightDeriv g_car t = 0) := by
  intro g_tilde; let T : ℝ := ∑ k : Fin K, |w k|
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun k _ ↦ abs_nonneg (w k) : 0 ≤ T) with hT0 | hT_pos
  · have hw0 : ∀ k, w k = 0 := fun k ↦ abs_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ abs_nonneg (w j)).mp hT0.symm k
        (Finset.mem_univ k))
    refine ⟨fun _ ↦ β₀,
      by simpa using (hinge_isPiecewiseLinearWithKnots β₀ (Fin.elim0 : Fin 0 → ℝ)
        Fin.elim0).mono (Nat.zero_le _),
      fun _ _ ↦ (LipschitzWith.const β₀).lipschitzOnWith.absolutelyContinuousOnInterval, ?_,
      fun i ↦ by simp [g_tilde, hw0], Finset.sum_congr rfl fun i _ ↦ by
        rw [rightDeriv_const_eq_zero, rightDeriv_hinge]; simp [hw0],
      fun t _ ↦ rightDeriv_const_eq_zero β₀ t, fun t _ ↦ rightDeriv_const_eq_zero β₀ t⟩
    rw [show rightDeriv (fun _ : ℝ ↦ β₀) = fun _ ↦ 0 from funext (rightDeriv_const_eq_zero β₀),
      (eVariationOn.eq_zero_iff _).mpr fun _ _ _ _ ↦ edist_self 0]; exact zero_le
  · let Φ : ℝ → Fin (n + 2) → ℝ := fun u₀ j ↦ if hj : j.1 < n then max (x ⟨j.1, hj⟩ - u₀) 0
      else if j.1 = n then ∑ i : Fin n, (if u₀ ≤ x i then (1 : ℝ) else 0) else 1
    let p : Fin K → ℝ := fun k ↦ |w k| / T
    let sg : Fin K → ℝ := fun k ↦ if 0 ≤ w k then 1 else -1
    let target : Fin (n + 2) → ℝ := ∑ k : Fin K, w k • Φ (u k)
    let S : Set (Fin (n + 2) → ℝ) :=
      {z | ∃ u₀ ∈ Set.Icc a_min a_max, ∃ s ∈ ({(1 : ℝ), -1} : Set ℝ), z = (s * T) • Φ u₀}
    have hmem : target ∈ convexHull ℝ S := mem_convexHull_of_exists_fintype p
      (fun k ↦ (sg k * T) • Φ (u k)) (fun k ↦ div_nonneg (abs_nonneg _) hT_pos.le)
      (by simp_rw [p, ← Finset.sum_div]; exact div_self hT_pos.ne')
      (fun k ↦ ⟨u k, hu_mem k, sg k, by dsimp [sg]; split_ifs <;> simp, rfl⟩)
      (Finset.sum_congr rfl fun k _ ↦ by
        dsimp only [p, sg]; rw [smul_smul]; congr 1
        rcases le_or_gt 0 (w k) with hk | hk
        · simp [hk, abs_of_nonneg hk]; dsimp only [T]; field_simp [hT_pos.ne']
        · simp [hk.not_ge, abs_of_neg hk]; dsimp only [T]; field_simp [hT_pos.ne'])
    rw [convexHull_eq_union] at hmem; simp only [Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨t, hts, ht_indep, ht_mem⟩ := hmem
    obtain ⟨lam, hlam_nn, hlam_sum, hlam_eq⟩ := Finset.mem_convexHull'.mp ht_mem
    have hcard : t.card ≤ n + 3 := by
      rcases t.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
      · simp
      · have hle := ((affineIndependent_iff_linearIndependent_vsub ℝ ((↑) : t → Fin (n + 2) → ℝ)
          ⟨z₀, hz₀⟩).mp ht_indep).fintype_card_le_finrank
        rw [Module.finrank_fin_fun, Fintype.card_subtype_compl (fun z : t ↦ z = ⟨z₀, hz₀⟩),
          Fintype.card_subtype_eq, Fintype.card_coe] at hle; omega
    let e_t : Fin t.card ≃ t := (Finset.equivFin t).symm
    choose u' hu'_mem s' hs'_mem hv'_eq using fun m : Fin t.card ↦ hts (e_t m).2
    let w' : Fin t.card → ℝ := fun m ↦ lam (e_t m) * (s' m * T)
    have hsum_vec : ∑ m : Fin t.card, w' m • Φ (u' m) = target := by
      rw [show ∑ m : Fin t.card, w' m • Φ (u' m) =
          ∑ m : Fin t.card, lam (e_t m) • (e_t m : Fin (n + 2) → ℝ) from
          Finset.sum_congr rfl fun m _ ↦ by dsimp only [w']; rw [mul_smul, hv'_eq m],
        Fintype.sum_equiv e_t _ (fun z : t ↦ lam z • (z : Fin (n + 2) → ℝ)) fun _ ↦ rfl,
        Finset.sum_coe_sort t (fun z ↦ lam z • z)]; exact hlam_eq
    have hsum_abs : ∑ m : Fin t.card, |w' m| = T := by
      simp_rw [fun m ↦ show |w' m| = lam (e_t m) * T by
          have hs1 : |s' m| = 1 := by rcases hs'_mem m with h | h <;> rw [h] <;> norm_num
          dsimp only [w']; rw [abs_mul, abs_mul, abs_of_nonneg (hlam_nn _ (e_t m).2), hs1,
            abs_of_pos hT_pos, one_mul],
        ← Finset.sum_mul, Fintype.sum_equiv e_t _ (fun z : t ↦ lam z) fun _ ↦ rfl,
        Finset.sum_coe_sort t lam, hlam_sum, one_mul]
    have hw'_sum : ∑ m : Fin t.card, w' m = 0 :=
      (by simpa [target, Φ, Finset.sum_apply] using congrFun hsum_vec ⟨n + 1, by omega⟩ :
        ∑ m : Fin t.card, w' m = ∑ k : Fin K, w k).trans hw_sum
    let g_car : ℝ → ℝ := fun s ↦ β₀ + ∑ m : Fin t.card, w' m * max (s - u' m) 0
    refine ⟨g_car, (hinge_isPiecewiseLinearWithKnots β₀ w' u').mono hcard,
      hinge_absolutelyContinuousOnInterval β₀ w' u',
      (eVariationOn_rightDeriv_hinge_le β₀ w' u').trans
        (ENNReal.ofReal_le_ofReal (hsum_abs.symm ▸ hw_abs)),
      fun i ↦ ?_, ?_, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · have hc := congrFun hsum_vec ⟨i.1, by omega⟩
      simp only [target, Φ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, i.isLt,
        ↓reduceDIte] at hc
      simp only [g_car, g_tilde]; linarith
    · have hc := congrFun hsum_vec ⟨n, by omega⟩
      simp only [target, Φ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, lt_self_iff_false,
        ↓reduceDIte, ↓reduceIte, Finset.mul_sum] at hc
      dsimp only [g_car, g_tilde]; simp_rw [rightDeriv_hinge]; rw [Finset.sum_comm]
      exact hc.trans Finset.sum_comm
    · rw [rightDeriv_hinge]
      exact Finset.sum_eq_zero fun m _ ↦ by simp [not_le_of_gt (hs.trans_le (hu'_mem m).1)]
    · rw [rightDeriv_hinge]
      simp_rw [fun m ↦ show w' m * (if u' m ≤ s then 1 else 0) = w' m by
        simp [(hu'_mem m).2.trans hs]]
      exact hw'_sum

private lemma caratheodory_of_classD1 {n : ℕ} (hn : 0 < n) {σ b : ℝ} (hb : 0 ≤ b)
    (x : Fin n → ℝ) {g : ℝ → ℝ} (hg : g ∈ classD1 σ hn b x) :
    ∃ g_car : ℝ → ℝ, IsPiecewiseLinearWithKnots g_car (n + 3) ∧
      (∀ a c, AbsolutelyContinuousOnInterval g_car a c) ∧
      eVariationOn (rightDeriv g_car) Set.univ ≤ ENNReal.ofReal (tauBound σ hn b x) ∧
      (∀ i : Fin n, g_car (x i) = g (x i)) ∧
      ∑ i : Fin n, rightDeriv g_car (x i) =
        ∑ i : Fin n, (if x i < sampleMax hn x then rightDeriv g (x i) else 0) ∧
      (∀ t < sampleMin hn x, rightDeriv g_car t = 0) ∧
      (∀ t ≥ sampleMax hn x, rightDeriv g_car t = 0) := by
  obtain ⟨L, s, r, hcond, htv_le, _, hev, _, heq, _, hright_gtilde⟩ :=
    exists_hinge_pwl_of_mem_classD1 hn hb x hg
  let y := x ∘ Tuple.sort x; have hy := Tuple.monotone_sort x
  obtain ⟨g_car, hpwl, hac, htv, hev_car, hrd_car, hleft, hright⟩ :=
    caratheodory_reduce_hinge x (sampleMin hn x) (sampleMax hn x) (tauBound σ hn b x)
      (g (sampleMin hn x)) (gapW y L s) (gapUAll hn y r)
      (sum_gapW_eq_zero hn hy L s r) htv_le fun k ↦ by
        rw [← sorted_eq_sampleMin hn x, ← sorted_eq_sampleMax hn x]
        exact gapUAll_mem_Icc hn hy r (fun m ↦ ⟨(hcond m).2.2.1.le, (hcond m).2.2.2.le⟩) k
  have hmax0 : rightDeriv (gapFun hn y (g (sampleMin hn x)) L s r) (sampleMax hn x) = 0 := by
    rw [rightDeriv_def]
    exact ((hasDerivWithinAt_const _ _ _).congr hright_gtilde
      (hright_gtilde _ le_rfl)).derivWithin (uniqueDiffWithinAt_Ici _)
  refine ⟨g_car, hpwl, hac, htv, fun i ↦ (hev_car i).trans (hev i), ?_, hleft, hright⟩
  rw [hrd_car]; exact Finset.sum_congr rfl fun i _ ↦ by
    split_ifs with hlt
    · exact heq i hlt
    · rw [le_antisymm (le_sampleMax hn x i) (not_lt.mp hlt)]; exact hmax0

/-- Carathéodory `(n + 3)`-knot piecewise-linear reduction matching
`\ref{thrm-pwl-implementation}` in `arXiv:2205.00336` (preserving total variation, sample
values, and sum of right derivatives without requiring global monotonicity). -/
theorem pwl_implementation_caratheodory {n : ℕ} (hn : 0 < n) {σ b : ℝ} (hb : 0 ≤ b)
    (x : Fin n → ℝ) {g : ℝ → ℝ} (hg : g ∈ classD1 σ hn b x) :
    ∃ g_car : ℝ → ℝ, IsPiecewiseLinearWithKnots g_car (n + 3) ∧
      (∀ a c, AbsolutelyContinuousOnInterval g_car a c) ∧
      eVariationOn (rightDeriv g_car) Set.univ ≤ ENNReal.ofReal (tauBound σ hn b x) ∧
      (∀ i : Fin n, g_car (x i) = g (x i)) ∧
      ∑ i : Fin n, rightDeriv g_car (x i) ≤ ∑ i : Fin n, rightDeriv g (x i) ∧
      sureLossRight σ g_car x ≤ sureLossRight σ g x ∧
      (∀ t < sampleMin hn x, rightDeriv g_car t = 0) ∧
      (∀ t ≥ sampleMax hn x, rightDeriv g_car t = 0) := by
  obtain ⟨g_car, hpwl, hac, htv, hev_g, hsum_eq, hleft, hright⟩ :=
    caratheodory_of_classD1 hn hb x hg
  have hsum_le : ∑ i : Fin n, rightDeriv g_car (x i) ≤ ∑ i : Fin n, rightDeriv g (x i) :=
    hsum_eq.symm ▸ Finset.sum_le_sum fun i _ ↦ by
      split_ifs <;>
        [exact le_rfl; exact (rightDeriv_nonneg_and_le_tauBound_of_mem_classD1 hb hg _).1]
  refine ⟨g_car, hpwl, hac, htv, hev_g, hsum_le, ?_, hleft, hright⟩
  rw [sureLossRight_def, sureLossRight_def]; simp_rw [hev_g]
  linarith [mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ 2 * σ ^ 2 * (n : ℝ)⁻¹ by positivity)]

/-- Exact equality `∑ i, rightDeriv g_car (x i) = ∑ i, rightDeriv g (x i)` in the Carathéodory
`(n + 3)`-knot reduction when `rightDeriv g (sampleMax hn x) = 0`. -/
theorem pwl_implementation_caratheodory_eq_of_rightDeriv_max_zero {n : ℕ} (hn : 0 < n)
    {σ b : ℝ} (hb : 0 ≤ b) (x : Fin n → ℝ) {g : ℝ → ℝ} (hg : g ∈ classD1 σ hn b x)
    (hmax : rightDeriv g (sampleMax hn x) = 0) :
    ∃ g_car : ℝ → ℝ, IsPiecewiseLinearWithKnots g_car (n + 3) ∧
      (∀ a c, AbsolutelyContinuousOnInterval g_car a c) ∧
      eVariationOn (rightDeriv g_car) Set.univ ≤ ENNReal.ofReal (tauBound σ hn b x) ∧
      (∀ i : Fin n, g_car (x i) = g (x i)) ∧
      ∑ i : Fin n, rightDeriv g_car (x i) = ∑ i : Fin n, rightDeriv g (x i) ∧
      sureLossRight σ g_car x ≤ sureLossRight σ g x ∧
      (∀ t < sampleMin hn x, rightDeriv g_car t = 0) ∧
      (∀ t ≥ sampleMax hn x, rightDeriv g_car t = 0) := by
  obtain ⟨g_car, hpwl, hac, htv, hev_g, hsum_eq0, hleft, hright⟩ :=
    caratheodory_of_classD1 hn hb x hg
  have hsum_eq : ∑ i : Fin n, rightDeriv g_car (x i) = ∑ i : Fin n, rightDeriv g (x i) :=
    hsum_eq0.trans (Finset.sum_congr rfl fun i _ ↦ by
      split_ifs with hlt <;> [rfl; rw [le_antisymm (le_sampleMax hn x i) (not_lt.mp hlt), hmax]])
  refine ⟨g_car, hpwl, hac, htv, hev_g, hsum_eq, ?_, hleft, hright⟩
  rw [sureLossRight_def, sureLossRight_def]; simp_rw [hev_g, hsum_eq]; exact le_rfl

end CaratheodoryReduction

end Papers.arxiv_2205_00336
