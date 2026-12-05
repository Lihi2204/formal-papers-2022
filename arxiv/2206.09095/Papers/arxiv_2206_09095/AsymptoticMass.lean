module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Limei Dai, Jiguang Bao, Bo Wang, "Necessary
   and sufficient conditions on existence of radial solutions for exterior Dirichlet problem of
   fully nonlinear elliptic equations", arXiv:2206.09095, https://arxiv.org/abs/2206.09095.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2206_09095.RadialOdeBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Quadratic Asymptotics and Asymptotic Mass Functional for Radial ODE Profiles

Establishes integrability of `s ↦ s (W(s, α) - c_*)` on `(1, ∞)`, quadratic asymptotic expansion
`u(x) = (c_*/2)|x|² + c(α) + O(|x|^{2-n})` with `c(α) = μ(α) + b - c_*/2`, uniqueness of the
asymptotic constant `c`, and continuity, strict monotonicity, coercivity, and surjectivity onto
`[μ(γ₀), ∞)` of the asymptotic mass functional `μ(α)` (`arXiv:2206.09095`).

## Main declarations

- `Papers.arxiv_2206_09095.integrableOn_radialOdeProfile_sub_cStar`: integrability of
  `s ↦ s (W(s, α) - c_*)` on `(1, ∞)` for `n ≥ 3` and `α ≥ γ₀`.
- `Papers.arxiv_2206_09095.hasQuadraticAsymptotics_of_ode`: quadratic asymptotic expansion
  `\eqref{ns3}` with constant `c = μ(α) + b - c_*/2`.
- `Papers.arxiv_2206_09095.eq_of_hasQuadraticAsymptotics_of_ode`: uniqueness of the asymptotic
  constant `c = μ(α) + b - c_*/2`.
- `Papers.arxiv_2206_09095.continuousOn_radialOdeProfile_alpha`: continuity of
  `α ↦ W(r, α)` on `[γ₀, ∞)` for fixed `r ≥ 1`.
- `Papers.arxiv_2206_09095.continuousOn_asympMass`: continuity of `μ(α)` on `[γ₀, ∞)`.
- `Papers.arxiv_2206_09095.strictMonoOn_asympMass`: strict monotonicity of `μ(α)` on `[γ₀, ∞)`.
- `Papers.arxiv_2206_09095.tendsto_asympMass_atTop`: blow-up `lim_{α → +∞} μ(α) = +∞`.
- `Papers.arxiv_2206_09095.range_asympMass_Ici`: surjectivity `μ([γ₀, ∞)) = [μ(γ₀), ∞)`.

## Source correspondence

- `main.tex`: equations `\eqref{ns3}`, `\eqref{mualpha}`,
  `\eqref{asymp}`, Lemma 2.4 (`\label{lemma2}`, lines 221–261), and Theorem 1.3
  (`\label{thmns1}`, lines 128–132 and 263–268).
-/

public section

namespace Papers.arxiv_2206_09095

open Filter
open scoped Topology

section IntegrabilityAndAsymptotics

private lemma one_sub_nat_lt_neg_one {n : ℕ} (hn : 3 ≤ n) : (1 : ℝ) - (n : ℝ) < -1 := by
  have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

private lemma two_sub_nat_neg {n : ℕ} (hn : 3 ≤ n) : (2 : ℝ) - (n : ℝ) < 0 := by
  have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

private lemma mul_rpow_neg_nat {s : ℝ} (hs : 0 < s) (n : ℕ) :
    s * s ^ (-(n : ℝ)) = s ^ ((1 : ℝ) - (n : ℝ)) := by
  calc s * s ^ (-(n : ℝ))
      = s ^ (1 : ℝ) * s ^ (-(n : ℝ)) := by rw [Real.rpow_one]
    _ = s ^ ((1 : ℝ) + -(n : ℝ)) := (Real.rpow_add hs 1 (-(n : ℝ))).symm
    _ = s ^ ((1 : ℝ) - (n : ℝ)) := by ring_nf

private lemma integral_Ioi_rpow_one_sub_nat {n : ℕ} (hn : 3 ≤ n) {r : ℝ} (hr : 0 < r) :
    ∫ s : ℝ in Set.Ioi r, s ^ ((1 : ℝ) - (n : ℝ)) = r ^ ((2 : ℝ) - (n : ℝ)) / ((n : ℝ) - 2) := by
  rw [integral_Ioi_rpow_of_lt (one_sub_nat_lt_neg_one hn) hr]
  have hexp : (1 : ℝ) - (n : ℝ) + 1 = (2 : ℝ) - (n : ℝ) := by ring
  have hden : (2 : ℝ) - (n : ℝ) = -((n : ℝ) - 2) := by ring
  have hne : (n : ℝ) - 2 ≠ 0 := by linarith [two_sub_nat_neg hn]
  rw [hexp, hden]
  field_simp [hne]

/-- Integrability of `s ↦ s (W(s, α) - c_*)` on `(1, ∞)` for `n ≥ 3` and `α ≥ γ₀`. -/
theorem integrableOn_radialOdeProfile_sub_cStar {n : ℕ} {g : ℝ → ℝ} {γ₀ cStar α : ℝ}
    (hn : 3 ≤ n) (hg : IsRadialProfileGenerator n g γ₀ cStar) (hα : γ₀ ≤ α) :
    MeasureTheory.IntegrableOn
      (fun s : ℝ ↦ s * (radialOdeProfile g γ₀ cStar α s - cStar)) (Set.Ioi (1 : ℝ)) := by
  obtain ⟨C, _, hbound⟩ := exists_radialOdeProfile_sub_cStar_le hg hα
  have hsol := isRadialOdeSol_radialOdeProfile hg hα
  have hcont : ContinuousOn (fun s : ℝ ↦ s * (radialOdeProfile g γ₀ cStar α s - cStar))
      (Set.Ioi (1 : ℝ)) :=
    continuousOn_id.mul ((hsol.1.mono Set.Ioi_subset_Ici_self).sub continuousOn_const)
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (fun s : ℝ ↦ s * (radialOdeProfile g γ₀ cStar α s - cStar))
      (MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))) :=
    hcont.aestronglyMeasurable measurableSet_Ioi
  have hdom : MeasureTheory.IntegrableOn (fun s : ℝ ↦ C * s ^ ((1 : ℝ) - (n : ℝ)))
      (Set.Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (one_sub_nat_lt_neg_one hn) zero_lt_one).const_mul C
  refine hdom.mono' hmeas ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with s hs
  have hs1 : 1 ≤ s := le_of_lt hs
  have hs_pos : 0 < s := lt_trans zero_lt_one hs
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hs_pos]
  calc s * |radialOdeProfile g γ₀ cStar α s - cStar|
      ≤ s * (C * s ^ (-(n : ℝ))) := mul_le_mul_of_nonneg_left (hbound s hs1) hs_pos.le
    _ = C * (s * s ^ (-(n : ℝ))) := by ring
    _ = C * s ^ ((1 : ℝ) - (n : ℝ)) := by rw [mul_rpow_neg_nat hs_pos n]

/-- Quadratic asymptotic expansion `\eqref{ns3}` of the radial profile integral
`u(x) = b + ∫₁^{|x|} s W(s, α) ds = (c_*/2)|x|² + c(α) + O(|x|^{2-n})` with
`c(α) = μ(α) + b - c_*/2`. -/
theorem hasQuadraticAsymptotics_of_ode {n : ℕ} {g : ℝ → ℝ} {γ₀ cStar α : ℝ}
    (hn : 3 ≤ n) (hg : IsRadialProfileGenerator n g γ₀ cStar) (hα : γ₀ ≤ α) (b : ℝ) :
    HasQuadraticAsymptotics n cStar
      (asympMass cStar (radialOdeProfile g γ₀ cStar α) + b - cStar / 2)
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        b + ∫ s in (1 : ℝ)..‖x‖, s * radialOdeProfile g γ₀ cStar α s) := by
  rw [hasQuadraticAsymptotics_def]
  set W := radialOdeProfile g γ₀ cStar α
  set φ : ℝ → ℝ := fun s ↦ s * (W s - cStar)
  have hsol := isRadialOdeSol_radialOdeProfile hg hα
  have hint_Ioi : MeasureTheory.IntegrableOn φ (Set.Ioi (1 : ℝ)) :=
    integrableOn_radialOdeProfile_sub_cStar hn hg hα
  obtain ⟨C, _, hbound⟩ := exists_radialOdeProfile_sub_cStar_le hg hα
  refine Asymptotics.IsBigO.of_bound (C / ((n : ℝ) - 2)) ?_
  have hev_cob : ∀ᶠ x : EuclideanSpace ℝ (Fin n) in Bornology.cobounded _, 1 ≤ ‖x‖ :=
    tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop (1 : ℝ))
  filter_upwards [hev_cob] with x hx
  set r : ℝ := ‖x‖
  have hr1 : 1 ≤ r := hx
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  have hsub_uicc : Set.uIcc (1 : ℝ) r ⊆ Set.Ici 1 := by
    rw [Set.uIcc_of_le hr1]
    exact Set.Icc_subset_Ici_self
  have hint_c : IntervalIntegrable (fun s : ℝ ↦ s * cStar) MeasureTheory.volume 1 r :=
    (continuousOn_id.mul continuousOn_const).intervalIntegrable
  have hint_φ : IntervalIntegrable φ MeasureTheory.volume 1 r :=
    (continuousOn_id.mul ((hsol.1.mono hsub_uicc).sub continuousOn_const)).intervalIntegrable
  have hsplit_int : ∫ s in (1 : ℝ)..r, s * W s =
      (∫ s in (1 : ℝ)..r, s * cStar) + (∫ s in (1 : ℝ)..r, φ s) := by
    have heq : (fun s : ℝ ↦ s * W s) = fun s ↦ s * cStar + φ s := by
      ext s; dsimp only [φ]; ring
    rw [heq]
    exact intervalIntegral.integral_add hint_c hint_φ
  have heval_c : ∫ s in (1 : ℝ)..r, s * cStar = (cStar / 2) * r ^ 2 - cStar / 2 := by
    have hderiv : ∀ s ∈ Set.uIcc (1 : ℝ) r,
        HasDerivAt (fun t : ℝ ↦ (cStar / 2) * t ^ 2) (s * cStar) s := by
      intro s _
      convert ((hasDerivAt_pow 2 s).const_mul (cStar / 2)) using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_c]
    ring
  have heval_φ : ∫ s in (1 : ℝ)..r, φ s = asympMass cStar W - ∫ s in Set.Ioi r, φ s := by
    rw [intervalIntegral.integral_of_le hr1]
    have hunion : Set.Ioi (1 : ℝ) = Set.Ioc 1 r ∪ Set.Ioi r := (Set.Ioc_union_Ioi_eq_Ioi hr1).symm
    have hmass : asympMass cStar W =
        (∫ s in Set.Ioc 1 r, φ s) + (∫ s in Set.Ioi r, φ s) := by
      rw [asympMass_def, hunion]
      exact MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_Ioi.mono_set Set.Ioc_subset_Ioi_self) (hint_Ioi.mono_set (Set.Ioi_subset_Ioi hr1))
    linarith
  have hdiff : (b + ∫ s in (1 : ℝ)..r, s * W s) -
      ((cStar / 2) * r ^ 2 + (asympMass cStar W + b - cStar / 2)) =
      -(∫ s in Set.Ioi r, φ s) := by
    rw [hsplit_int, heval_c, heval_φ]
    ring
  rw [hdiff, norm_neg, Real.norm_eq_abs]
  have hdom_r : MeasureTheory.IntegrableOn (fun s : ℝ ↦ C * s ^ ((1 : ℝ) - (n : ℝ))) (Set.Ioi r) :=
    (integrableOn_Ioi_rpow_of_lt (one_sub_nat_lt_neg_one hn) hr_pos).const_mul C
  have htail_le : |∫ s in Set.Ioi r, φ s| ≤ ∫ s in Set.Ioi r, C * s ^ ((1 : ℝ) - (n : ℝ)) := by
    calc |∫ s in Set.Ioi r, φ s|
        = ‖∫ s in Set.Ioi r, φ s‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ s in Set.Ioi r, ‖φ s‖ := MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ s in Set.Ioi r, C * s ^ ((1 : ℝ) - (n : ℝ)) := by
          refine MeasureTheory.setIntegral_mono_on (hint_Ioi.mono_set (Set.Ioi_subset_Ioi hr1)).norm
            hdom_r measurableSet_Ioi fun s hs ↦ ?_
          have hs_gt : 1 < s := lt_of_le_of_lt hr1 hs
          have hs_pos : 0 < s := lt_trans zero_lt_one hs_gt
          rw [Real.norm_eq_abs]
          dsimp only [φ]
          rw [abs_mul, abs_of_pos hs_pos]
          calc s * |W s - cStar|
              ≤ s * (C * s ^ (-(n : ℝ))) :=
                mul_le_mul_of_nonneg_left (hbound s hs_gt.le) hs_pos.le
            _ = C * (s * s ^ (-(n : ℝ))) := by ring
            _ = C * s ^ ((1 : ℝ) - (n : ℝ)) := by rw [mul_rpow_neg_nat hs_pos n]
  have heval_dom : ∫ s in Set.Ioi r, C * s ^ ((1 : ℝ) - (n : ℝ)) =
      (C / ((n : ℝ) - 2)) * r ^ ((2 : ℝ) - (n : ℝ)) := by
    rw [MeasureTheory.integral_const_mul, integral_Ioi_rpow_one_sub_nat hn hr_pos]
    ring
  have hrhs_nonneg : 0 ≤ r ^ ((2 : ℝ) - (n : ℝ)) := Real.rpow_nonneg hr_pos.le _
  rw [Real.norm_of_nonneg hrhs_nonneg]
  exact htail_le.trans_eq heval_dom

/-- Uniqueness of the constant term `c = μ(α) + b - c_*/2` in the quadratic asymptotic expansion
`\eqref{ns3}` when `n ≥ 3`. -/
theorem eq_of_hasQuadraticAsymptotics_of_ode {n : ℕ} {g : ℝ → ℝ} {γ₀ cStar α : ℝ}
    (hn : 3 ≤ n) (hg : IsRadialProfileGenerator n g γ₀ cStar) (hα : γ₀ ≤ α) (b c : ℝ)
    (h : HasQuadraticAsymptotics n cStar c
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        b + ∫ s in (1 : ℝ)..‖x‖, s * radialOdeProfile g γ₀ cStar α s)) :
    c = asympMass cStar (radialOdeProfile g γ₀ cStar α) + b - cStar / 2 := by
  set c' : ℝ := asympMass cStar (radialOdeProfile g γ₀ cStar α) + b - cStar / 2
  have h' : HasQuadraticAsymptotics n cStar c'
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        b + ∫ s in (1 : ℝ)..‖x‖, s * radialOdeProfile g γ₀ cStar α s) :=
    hasQuadraticAsymptotics_of_ode hn hg hα b
  rw [hasQuadraticAsymptotics_def] at h h'
  have hsub : Asymptotics.IsBigO (Bornology.cobounded (EuclideanSpace ℝ (Fin n)))
      (fun _ : EuclideanSpace ℝ (Fin n) ↦ c - c')
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ ((2 : ℝ) - (n : ℝ))) := by
    have hd := h'.sub h
    have hfun : (fun x : EuclideanSpace ℝ (Fin n) ↦
        ((b + ∫ s in (1 : ℝ)..‖x‖, s * radialOdeProfile g γ₀ cStar α s) -
          ((cStar / 2) * ‖x‖ ^ 2 + c')) -
        ((b + ∫ s in (1 : ℝ)..‖x‖, s * radialOdeProfile g γ₀ cStar α s) -
          ((cStar / 2) * ‖x‖ ^ 2 + c))) =
        fun _ : EuclideanSpace ℝ (Fin n) ↦ c - c' := by
      ext x; ring
    rwa [hfun] at hd
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hnorm_tend : Tendsto (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖)
      (Bornology.cobounded (EuclideanSpace ℝ (Fin n))) atTop :=
    tendsto_norm_cobounded_atTop
  have hpow_tend : Tendsto (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ ((2 : ℝ) - (n : ℝ)))
      (Bornology.cobounded (EuclideanSpace ℝ (Fin n))) (nhds 0) := by
    have hpos : 0 < (n : ℝ) - 2 := by linarith [two_sub_nat_neg hn]
    have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ ((2 : ℝ) - (n : ℝ))) =
        (fun t : ℝ ↦ t ^ (-((n : ℝ) - 2))) ∘ (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖) := by
      ext x
      simp only [Function.comp_apply]
      congr 1
      ring
    rw [heq]
    exact (tendsto_rpow_neg_atTop hpos).comp hnorm_tend
  have hconst_tend : Tendsto (fun _ : EuclideanSpace ℝ (Fin n) ↦ c - c')
      (Bornology.cobounded (EuclideanSpace ℝ (Fin n))) (nhds 0) :=
    hsub.trans_tendsto hpow_tend
  have hneBot : (Bornology.cobounded (EuclideanSpace ℝ (Fin n))).NeBot := by
    rw [Filter.neBot_iff, Ne, Bornology.cobounded_eq_bot_iff]
    intro hbd
    obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall
      (0 : EuclideanSpace ℝ (Fin n))).mp hbd.bounded_univ
    let i₀ : Fin n := ⟨0, by omega⟩
    let x₀ : EuclideanSpace ℝ (Fin n) := (|C| + 1) • EuclideanSpace.single i₀ (1 : ℝ)
    have hx₀ := hC (Set.mem_univ x₀)
    rw [Metric.mem_closedBall, dist_zero_right] at hx₀
    have hle : |x₀ i₀| ≤ ‖x₀‖ := PiLp.norm_apply_le x₀ i₀
    have hval : |x₀ i₀| = |C| + 1 := by
      simp [x₀, abs_of_nonneg (by positivity : (0 : ℝ) ≤ |C| + 1)]
    linarith [le_abs_self C]
  have hzero : c - c' = 0 := tendsto_const_nhds_iff.mp hconst_tend
  linarith

end IntegrabilityAndAsymptotics

section ParameterContinuity

/-- Continuity of the radial ODE profile `α ↦ W(r, α)` on `[γ₀, ∞)` for every fixed `r ≥ 1`. -/
theorem continuousOn_radialOdeProfile_alpha {n : ℕ} {g : ℝ → ℝ} {γ₀ cStar r : ℝ}
    (hg : IsRadialProfileGenerator n g γ₀ cStar) (hr : 1 ≤ r) :
    ContinuousOn (fun α ↦ radialOdeProfile g γ₀ cStar α r) (Set.Ici γ₀) := by
  intro α₀ hα₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  by_cases hlt : α₀ < cStar
  · obtain ⟨hw₀_mem, hw₀_eq⟩ := radialOdeProfile_of_lt_cStar hg hα₀ hlt hr
    set w₀ : ℝ := radialOdeProfile g γ₀ cStar α₀ r
    have hcont_lhs : ContinuousWithinAt (fun α ↦ leftPrimitive g γ₀ α + Real.log r)
        (Set.Ico γ₀ cStar) α₀ :=
      ((continuousOn_leftPrimitive hg α₀ ⟨hα₀, hlt⟩).add continuousWithinAt_const)
    have hnhds_eq : nhdsWithin α₀ (Set.Ico γ₀ cStar) = nhdsWithin α₀ (Set.Ici γ₀) := by
      rw [← Set.Ici_inter_Iio, Set.inter_comm]
      exact nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Iio_mem_nhds hlt))
    rcases eq_or_lt_of_le hw₀_mem.1 with hγ₀_eq | hw₀_gt
    · have hw₀_eq' : w₀ = γ₀ := hγ₀_eq.symm
      set b : ℝ := min (γ₀ + ε / 2) ((γ₀ + cStar) / 2)
      have hb_gt : γ₀ < b := lt_min (by linarith) (by linarith [hg.2.1])
      have hb_lt : b < cStar := lt_of_le_of_lt (min_le_right _ _) (by linarith [hg.2.1])
      have hFb_pos : 0 < leftPrimitive g γ₀ b := by
        rw [← leftPrimitive_self g γ₀]
        exact strictMonoOn_leftPrimitive hg ⟨le_rfl, hg.2.1⟩ ⟨hb_gt.le, hb_lt⟩ hb_gt
      have hev_ico : ∀ᶠ α in nhdsWithin α₀ (Set.Ico γ₀ cStar),
          leftPrimitive g γ₀ α + Real.log r < leftPrimitive g γ₀ b := by
        apply hcont_lhs.eventually (Iio_mem_nhds _)
        change leftPrimitive g γ₀ α₀ + Real.log r < leftPrimitive g γ₀ b
        rw [← hw₀_eq, hw₀_eq', leftPrimitive_self g γ₀]
        exact hFb_pos
      rw [hnhds_eq] at hev_ico
      have hev_ici : ∀ᶠ α in nhdsWithin α₀ (Set.Ici γ₀),
          α < cStar ∧ leftPrimitive g γ₀ α + Real.log r < leftPrimitive g γ₀ b :=
        Filter.Eventually.and (nhdsWithin_le_nhds (Iio_mem_nhds hlt)) hev_ico
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_ici
      obtain ⟨δ, hδ, hball⟩ := hev_ici
      refine ⟨δ, hδ, fun α hα hdist ↦ ?_⟩
      obtain ⟨hα_lt, hF_lt⟩ := hball hdist hα
      obtain ⟨hw_mem, hw_eq⟩ := radialOdeProfile_of_lt_cStar hg hα hα_lt hr
      have hw_lt_b : radialOdeProfile g γ₀ cStar α r < b := by
        by_contra hge; push Not at hge
        have hle := (strictMonoOn_leftPrimitive hg).monotoneOn ⟨hb_gt.le, hb_lt⟩ hw_mem hge
        linarith [hw_eq]
      rw [Real.dist_eq, hw₀_eq', abs_of_nonneg (sub_nonneg.mpr hw_mem.1)]
      have hb_le : b ≤ γ₀ + ε / 2 := min_le_left _ _
      linarith
    · set a : ℝ := max ((γ₀ + w₀) / 2) (w₀ - ε / 2)
      set b : ℝ := min ((w₀ + cStar) / 2) (w₀ + ε / 2)
      have ha_gt : γ₀ < a := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have ha_lt : a < w₀ := max_lt (by linarith) (by linarith)
      have hb_gt : w₀ < b := lt_min (by linarith [hw₀_mem.2]) (by linarith)
      have hb_lt : b < cStar := lt_of_le_of_lt (min_le_left _ _) (by linarith [hw₀_mem.2])
      have hFa : leftPrimitive g γ₀ a < leftPrimitive g γ₀ w₀ :=
        strictMonoOn_leftPrimitive hg ⟨ha_gt.le, ha_lt.trans hw₀_mem.2⟩ hw₀_mem ha_lt
      have hFb : leftPrimitive g γ₀ w₀ < leftPrimitive g γ₀ b :=
        strictMonoOn_leftPrimitive hg hw₀_mem ⟨(hw₀_gt.trans hb_gt).le, hb_lt⟩ hb_gt
      have hev_ico : ∀ᶠ α in nhdsWithin α₀ (Set.Ico γ₀ cStar),
          leftPrimitive g γ₀ a < leftPrimitive g γ₀ α + Real.log r ∧
            leftPrimitive g γ₀ α + Real.log r < leftPrimitive g γ₀ b :=
        (hcont_lhs.eventually (Ioi_mem_nhds (by linarith [hw₀_eq]))).and
          (hcont_lhs.eventually (Iio_mem_nhds (by linarith [hw₀_eq])))
      rw [hnhds_eq] at hev_ico
      have hev_ici : ∀ᶠ α in nhdsWithin α₀ (Set.Ici γ₀),
          α < cStar ∧ leftPrimitive g γ₀ a < leftPrimitive g γ₀ α + Real.log r ∧
            leftPrimitive g γ₀ α + Real.log r < leftPrimitive g γ₀ b :=
        Filter.Eventually.and (nhdsWithin_le_nhds (Iio_mem_nhds hlt)) hev_ico
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_ici
      obtain ⟨δ, hδ, hball⟩ := hev_ici
      refine ⟨δ, hδ, fun α hα hdist ↦ ?_⟩
      obtain ⟨hα_lt, h1, h2⟩ := hball hdist hα
      obtain ⟨hw_mem, hw_eq⟩ := radialOdeProfile_of_lt_cStar hg hα hα_lt hr
      have ha_w : a < radialOdeProfile g γ₀ cStar α r := by
        by_contra hle; push Not at hle
        have := (strictMonoOn_leftPrimitive hg).monotoneOn
          hw_mem ⟨ha_gt.le, ha_lt.trans hw₀_mem.2⟩ hle
        linarith [hw_eq]
      have hw_b : radialOdeProfile g γ₀ cStar α r < b := by
        by_contra hge; push Not at hge
        have := (strictMonoOn_leftPrimitive hg).monotoneOn
          ⟨(hw₀_gt.trans hb_gt).le, hb_lt⟩ hw_mem hge
        linarith [hw_eq]
      rw [Real.dist_eq, abs_lt]
      have ha_ge : w₀ - ε / 2 ≤ a := le_max_right _ _
      have hb_le : b ≤ w₀ + ε / 2 := min_le_right _ _
      constructor <;> linarith
  · push Not at hlt
    rcases eq_or_lt_of_le hlt with h_eq_c | hgt
    · subst h_eq_c
      set a : ℝ := max ((γ₀ + cStar) / 2) (cStar - ε / 2)
      set b : ℝ := cStar + ε / 2
      have hb_eq : b = cStar + ε / 2 := rfl
      have ha_gt : γ₀ < a := lt_of_lt_of_le (by linarith [hg.2.1]) (le_max_left _ _)
      have ha_lt : a < cStar := max_lt (by linarith [hg.2.1]) (by linarith)
      have hb_gt : cStar < b := by linarith [hb_eq, hε]
      have hev_lt : ∀ᶠ α in 𝓝[<] cStar,
          leftPrimitive g γ₀ a - Real.log r < leftPrimitive g γ₀ α :=
        (tendsto_leftPrimitive_nhdsLT_cStar hg).eventually (eventually_gt_atTop _)
      have hev_gt : ∀ᶠ α in 𝓝[>] cStar,
          rightPrimitive g cStar α < rightPrimitive g cStar b + Real.log r :=
        (tendsto_rightPrimitive_nhdsGT_cStar hg).eventually (eventually_lt_atBot _)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_lt hev_gt
      obtain ⟨δ₁, hδ₁, hball₁⟩ := hev_lt
      obtain ⟨δ₂, hδ₂, hball₂⟩ := hev_gt
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun α hα hdist ↦ ?_⟩
      rw [radialOdeProfile_of_eq_cStar, Real.dist_eq, abs_lt]
      by_cases hα_lt : α < cStar
      · have hF_lt := hball₁ (lt_of_lt_of_le hdist (min_le_left _ _)) hα_lt
        obtain ⟨hw_mem, hw_eq⟩ := radialOdeProfile_of_lt_cStar hg hα hα_lt hr
        have ha_w : a < radialOdeProfile g γ₀ cStar α r := by
          by_contra hle; push Not at hle
          have := (strictMonoOn_leftPrimitive hg).monotoneOn
            hw_mem ⟨ha_gt.le, ha_lt⟩ hle
          linarith [hw_eq]
        have ha_ge : cStar - ε / 2 ≤ a := le_max_right _ _
        constructor <;> linarith [hw_mem.2]
      · push Not at hα_lt
        rcases eq_or_lt_of_le hα_lt with rfl | hα_gt
        · rw [radialOdeProfile_of_eq_cStar, sub_self]
          constructor <;> linarith
        · have hF_gt := hball₂ (lt_of_lt_of_le hdist (min_le_right _ _)) hα_gt
          obtain ⟨hw_mem, hw_eq⟩ := radialOdeProfile_of_gt_cStar (r := r) hg hα_gt
          have hw_gt_c : cStar < radialOdeProfile g γ₀ cStar α r := hw_mem
          have hw_b : radialOdeProfile g γ₀ cStar α r < b := by
            by_contra hge; push Not at hge
            have := (strictMonoOn_rightPrimitive hg).monotoneOn hb_gt hw_mem hge
            linarith [hw_eq]
          constructor <;> linarith [hb_eq]
    · obtain ⟨hw₀_mem, hw₀_eq⟩ := radialOdeProfile_of_gt_cStar (r := r) hg hgt
      set w₀ : ℝ := radialOdeProfile g γ₀ cStar α₀ r
      have hw₀_gt : cStar < w₀ := hw₀_mem
      set a : ℝ := max ((cStar + w₀) / 2) (w₀ - ε / 2)
      set b : ℝ := w₀ + ε / 2
      have hb_eq : b = w₀ + ε / 2 := rfl
      have ha_gt : cStar < a := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have ha_lt : a < w₀ := max_lt (by linarith) (by linarith)
      have hb_gt : w₀ < b := by linarith [hb_eq, hε]
      have hFa : rightPrimitive g cStar a < rightPrimitive g cStar w₀ :=
        strictMonoOn_rightPrimitive hg ha_gt hw₀_gt ha_lt
      have hFb : rightPrimitive g cStar w₀ < rightPrimitive g cStar b :=
        strictMonoOn_rightPrimitive hg hw₀_gt (ha_gt.trans (ha_lt.trans hb_gt)) hb_gt
      have hcont_lhs : ContinuousAt (fun α ↦ rightPrimitive g cStar α - Real.log r) α₀ :=
        ((continuousOn_rightPrimitive hg).continuousAt (Ioi_mem_nhds hgt)).sub continuousAt_const
      have hev : ∀ᶠ α in nhds α₀,
          cStar < α ∧ rightPrimitive g cStar a < rightPrimitive g cStar α - Real.log r ∧
            rightPrimitive g cStar α - Real.log r < rightPrimitive g cStar b :=
        Filter.Eventually.and (Ioi_mem_nhds hgt)
          ((hcont_lhs.eventually (Ioi_mem_nhds (by linarith [hw₀_eq]))).and
            (hcont_lhs.eventually (Iio_mem_nhds (by linarith [hw₀_eq]))))
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ, hball⟩ := hev
      refine ⟨δ, hδ, fun α _ hdist ↦ ?_⟩
      obtain ⟨hα_gt, h1, h2⟩ := hball hdist
      obtain ⟨hw_mem, hw_eq⟩ := radialOdeProfile_of_gt_cStar (r := r) hg hα_gt
      have ha_w : a < radialOdeProfile g γ₀ cStar α r := by
        by_contra hle; push Not at hle
        have := (strictMonoOn_rightPrimitive hg).monotoneOn hw_mem ha_gt hle
        linarith [hw_eq]
      have hw_b : radialOdeProfile g γ₀ cStar α r < b := by
        by_contra hge; push Not at hge
        have := (strictMonoOn_rightPrimitive hg).monotoneOn
          (ha_gt.trans (ha_lt.trans hb_gt)) hw_mem hge
        linarith [hw_eq]
      rw [Real.dist_eq, abs_lt]
      have ha_ge : w₀ - ε / 2 ≤ a := le_max_right _ _
      constructor <;> linarith [hb_eq]

/-- Continuity of the asymptotic mass functional `μ(α)` on `[γ₀, ∞)` for `n ≥ 3`. -/
theorem continuousOn_asympMass {n : ℕ} {g : ℝ → ℝ} {γ₀ cStar : ℝ}
    (hn : 3 ≤ n) (hg : IsRadialProfileGenerator n g γ₀ cStar) :
    ContinuousOn (fun α ↦ asympMass cStar (radialOdeProfile g γ₀ cStar α)) (Set.Ici γ₀) := by
  intro α₀ hα₀
  rw [ContinuousWithinAt, tendsto_iff_seq_tendsto]
  intro u hu
  obtain ⟨hu_tend, hu_mem⟩ := tendsto_nhdsWithin_iff.mp hu
  have hev_lt : ∀ᶠ k in atTop, u k < α₀ + 1 :=
    hu_tend.eventually (Iio_mem_nhds (lt_add_one α₀))
  rw [eventually_atTop] at hev_lt hu_mem
  obtain ⟨N₁, hN₁⟩ := hev_lt
  obtain ⟨N₂, hN₂⟩ := hu_mem
  let N : ℕ := max N₁ N₂
  let β : ℕ → ℝ := fun k ↦ u (k + N)
  have hβ_mem : ∀ k, β k ∈ Set.Ici γ₀ := fun k ↦
    hN₂ (k + N) (le_trans (le_max_right _ _) (Nat.le_add_left N k))
  have hβ_le : ∀ k, β k ≤ α₀ + 1 := fun k ↦
    (hN₁ (k + N) (le_trans (le_max_left _ _) (Nat.le_add_left N k))).le
  have hβ_tend : Tendsto β atTop (nhds α₀) := hu_tend.comp (tendsto_add_atTop_nat N)
  have hα₀_le : γ₀ ≤ α₀ := hα₀
  have hα₀_add_mem : α₀ + 1 ∈ Set.Ici γ₀ := by
    change γ₀ ≤ α₀ + 1
    linarith
  let bound : ℝ → ℝ := fun s ↦
    s * |radialOdeProfile g γ₀ cStar γ₀ s - cStar| +
      s * |radialOdeProfile g γ₀ cStar (α₀ + 1) s - cStar|
  have hbound_int : MeasureTheory.IntegrableOn bound (Set.Ioi (1 : ℝ)) := by
    have h1 := (integrableOn_radialOdeProfile_sub_cStar hn hg le_rfl).norm
    have h2 := (integrableOn_radialOdeProfile_sub_cStar hn hg hα₀_add_mem).norm
    have h1' : MeasureTheory.IntegrableOn
        (fun s : ℝ ↦ s * |radialOdeProfile g γ₀ cStar γ₀ s - cStar|) (Set.Ioi (1 : ℝ)) := by
      refine MeasureTheory.IntegrableOn.congr_fun h1 (fun s hs ↦ ?_) measurableSet_Ioi
      have hs_pos : 0 < s := lt_trans zero_lt_one hs
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hs_pos]
    have h2' : MeasureTheory.IntegrableOn
        (fun s : ℝ ↦ s * |radialOdeProfile g γ₀ cStar (α₀ + 1) s - cStar|) (Set.Ioi (1 : ℝ)) := by
      refine MeasureTheory.IntegrableOn.congr_fun h2 (fun s hs ↦ ?_) measurableSet_Ioi
      have hs_pos : 0 < s := lt_trans zero_lt_one hs
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hs_pos]
    exact h1'.add h2'
  have hdom_lim : Tendsto
      (fun k ↦ asympMass cStar (radialOdeProfile g γ₀ cStar (β k)))
      atTop (nhds (asympMass cStar (radialOdeProfile g γ₀ cStar α₀))) := by
    simp only [asympMass_def]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence bound
      (fun k ↦ ?_) hbound_int (fun k ↦ ?_) ?_
    · have hsol := isRadialOdeSol_radialOdeProfile hg (hβ_mem k)
      exact (continuousOn_id.mul
        ((hsol.1.mono Set.Ioi_subset_Ici_self).sub continuousOn_const)).aestronglyMeasurable
        measurableSet_Ioi
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with s hs
      have hs1 : 1 ≤ s := le_of_lt hs
      have hs_pos : 0 < s := lt_trans zero_lt_one hs
      have hmono := (radialOdeProfile_strictMonoOn hg hs1).monotoneOn
      have hlo : radialOdeProfile g γ₀ cStar γ₀ s ≤ radialOdeProfile g γ₀ cStar (β k) s :=
        hmono Set.self_mem_Ici (hβ_mem k) (hβ_mem k)
      have hhi : radialOdeProfile g γ₀ cStar (β k) s ≤ radialOdeProfile g γ₀ cStar (α₀ + 1) s :=
        hmono (hβ_mem k) hα₀_add_mem (hβ_le k)
      have habs : |radialOdeProfile g γ₀ cStar (β k) s - cStar| ≤
          |radialOdeProfile g γ₀ cStar γ₀ s - cStar| +
            |radialOdeProfile g γ₀ cStar (α₀ + 1) s - cStar| := by
        rw [abs_le]
        constructor
        · linarith [neg_abs_le (radialOdeProfile g γ₀ cStar γ₀ s - cStar),
            abs_nonneg (radialOdeProfile g γ₀ cStar (α₀ + 1) s - cStar)]
        · linarith [le_abs_self (radialOdeProfile g γ₀ cStar (α₀ + 1) s - cStar),
            abs_nonneg (radialOdeProfile g γ₀ cStar γ₀ s - cStar)]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hs_pos]
      dsimp only [bound]
      calc s * |radialOdeProfile g γ₀ cStar (β k) s - cStar|
          ≤ s * (|radialOdeProfile g γ₀ cStar γ₀ s - cStar| +
              |radialOdeProfile g γ₀ cStar (α₀ + 1) s - cStar|) :=
            mul_le_mul_of_nonneg_left habs hs_pos.le
        _ = s * |radialOdeProfile g γ₀ cStar γ₀ s - cStar| +
              s * |radialOdeProfile g γ₀ cStar (α₀ + 1) s - cStar| := by ring
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with s hs
      have hs1 : 1 ≤ s := le_of_lt hs
      have hcw := continuousOn_radialOdeProfile_alpha hg hs1 α₀ hα₀
      have hlim_w : Tendsto (fun k ↦ radialOdeProfile g γ₀ cStar (β k) s)
          atTop (nhds (radialOdeProfile g γ₀ cStar α₀ s)) :=
        hcw.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hβ_tend
          (Eventually.of_forall hβ_mem))
      exact tendsto_const_nhds.mul (hlim_w.sub tendsto_const_nhds)
  exact (tendsto_add_atTop_iff_nat N).mp hdom_lim

end ParameterContinuity

section MonotonicityCoercivityRange

/-- Strict monotonicity of the asymptotic mass functional `μ(α)` on `[γ₀, ∞)` for `n ≥ 3`
(Proof of Theorem 1.3, line 266). -/
theorem strictMonoOn_asympMass {n : ℕ} {g : ℝ → ℝ} {γ₀ cStar : ℝ}
    (hn : 3 ≤ n) (hg : IsRadialProfileGenerator n g γ₀ cStar) :
    StrictMonoOn (fun α ↦ asympMass cStar (radialOdeProfile g γ₀ cStar α)) (Set.Ici γ₀) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  dsimp only
  set f₁ : ℝ → ℝ := fun s ↦ s * (radialOdeProfile g γ₀ cStar α₁ s - cStar)
  set f₂ : ℝ → ℝ := fun s ↦ s * (radialOdeProfile g γ₀ cStar α₂ s - cStar)
  have hf₁ : MeasureTheory.IntegrableOn f₁ (Set.Ioi (1 : ℝ)) :=
    integrableOn_radialOdeProfile_sub_cStar hn hg hα₁
  have hf₂ : MeasureTheory.IntegrableOn f₂ (Set.Ioi (1 : ℝ)) :=
    integrableOn_radialOdeProfile_sub_cStar hn hg hα₂
  have hsub_eq : asympMass cStar (radialOdeProfile g γ₀ cStar α₂) -
      asympMass cStar (radialOdeProfile g γ₀ cStar α₁) =
      ∫ s in Set.Ioi (1 : ℝ), (f₂ s - f₁ s) := by
    rw [asympMass_def, asympMass_def, ← MeasureTheory.integral_sub hf₂ hf₁]
  have hpos_on : ∀ s ∈ Set.Ioi (1 : ℝ), 0 < f₂ s - f₁ s := by
    intro s hs
    have hs1 : 1 ≤ s := le_of_lt hs
    have hs_pos : 0 < s := lt_trans zero_lt_one hs
    have hw_lt : radialOdeProfile g γ₀ cStar α₁ s < radialOdeProfile g γ₀ cStar α₂ s :=
      radialOdeProfile_strictMonoOn hg hs1 hα₁ hα₂ hlt
    have hfac : f₂ s - f₁ s =
        s * (radialOdeProfile g γ₀ cStar α₂ s - radialOdeProfile g γ₀ cStar α₁ s) := by
      dsimp only [f₁, f₂]; ring
    rw [hfac]
    exact mul_pos hs_pos (sub_pos.mpr hw_lt)
  have hunion : Set.Ioi (1 : ℝ) = Set.Ioc 1 2 ∪ Set.Ioi 2 :=
    (Set.Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
  have hdiff_int : MeasureTheory.IntegrableOn (fun s ↦ f₂ s - f₁ s) (Set.Ioi (1 : ℝ)) :=
    hf₂.sub hf₁
  have hsplit : ∫ s in Set.Ioi (1 : ℝ), (f₂ s - f₁ s) =
      (∫ s in Set.Ioc 1 2, (f₂ s - f₁ s)) + (∫ s in Set.Ioi 2, (f₂ s - f₁ s)) := by
    rw [hunion]
    exact MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hdiff_int.mono_set Set.Ioc_subset_Ioi_self)
      (hdiff_int.mono_set (Set.Ioi_subset_Ioi (by norm_num)))
  have hsol₁ := isRadialOdeSol_radialOdeProfile hg hα₁
  have hsol₂ := isRadialOdeSol_radialOdeProfile hg hα₂
  have hcont_diff : ContinuousOn (fun s ↦ f₂ s - f₁ s) (Set.Icc 1 2) := by
    have hsub_icc : Set.Icc (1 : ℝ) 2 ⊆ Set.Ici 1 := Set.Icc_subset_Ici_self
    exact (continuousOn_id.mul ((hsol₂.1.mono hsub_icc).sub continuousOn_const)).sub
      (continuousOn_id.mul ((hsol₁.1.mono hsub_icc).sub continuousOn_const))
  have hint_pos : 0 < ∫ s in Set.Ioc 1 2, (f₂ s - f₁ s) := by
    rw [← intervalIntegral.integral_of_le (by norm_num)]
    exact intervalIntegral.integral_pos (by norm_num) hcont_diff
      (fun s hs ↦ (hpos_on s hs.1).le) ⟨2, Set.right_mem_Icc.mpr (by norm_num),
        hpos_on 2 (by norm_num)⟩
  have htail_nonneg : 0 ≤ ∫ s in Set.Ioi 2, (f₂ s - f₁ s) :=
    MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun s hs ↦
      (hpos_on s (lt_trans (by norm_num) hs)).le
  linarith [hsub_eq, hsplit]

/-- Coercivity `lim_{α → +∞} μ(α) = +∞` of the asymptotic mass functional for `n ≥ 3`. -/
theorem tendsto_asympMass_atTop {n : ℕ} {g : ℝ → ℝ} {γ₀ cStar : ℝ}
    (hn : 3 ≤ n) (hg : IsRadialProfileGenerator n g γ₀ cStar) :
    Tendsto (fun α ↦ asympMass cStar (radialOdeProfile g γ₀ cStar α)) atTop atTop := by
  set I₀ : ℝ := ∫ s : ℝ in Set.Ioi (1 : ℝ), s ^ ((1 : ℝ) - (n : ℝ))
  have hI₀_eq : I₀ = ((n : ℝ) - 2)⁻¹ := by
    dsimp only [I₀]
    rw [integral_Ioi_rpow_one_sub_nat hn zero_lt_one, Real.one_rpow, one_div]
  have hI₀_pos : 0 < I₀ := by
    rw [hI₀_eq]
    have : 0 < (n : ℝ) - 2 := by linarith [two_sub_nat_neg hn]
    positivity
  have hlin : Tendsto (fun α : ℝ ↦ (α - cStar) * I₀) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-cStar) tendsto_id).atTop_mul_const hI₀_pos
  refine tendsto_atTop_mono' _ ?_ hlin
  filter_upwards [eventually_ge_atTop cStar] with α hα
  have hα_γ₀ : γ₀ ≤ α := le_trans hg.2.1.le hα
  have hdom_int : MeasureTheory.IntegrableOn
      (fun s : ℝ ↦ (α - cStar) * s ^ ((1 : ℝ) - (n : ℝ))) (Set.Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (one_sub_nat_lt_neg_one hn) zero_lt_one).const_mul (α - cStar)
  have hmono := MeasureTheory.setIntegral_mono_on hdom_int
    (integrableOn_radialOdeProfile_sub_cStar hn hg hα_γ₀) measurableSet_Ioi fun s hs ↦ ?_
  · rw [asympMass_def]
    rw [MeasureTheory.integral_const_mul] at hmono
    exact hmono
  · have hs1 : 1 ≤ s := le_of_lt hs
    have hs_pos : 0 < s := lt_trans zero_lt_one hs
    have hw_ge := radialOdeProfile_ge_of_ge_cStar hg hα hs1
    calc (α - cStar) * s ^ ((1 : ℝ) - (n : ℝ))
        = (α - cStar) * (s * s ^ (-(n : ℝ))) := by rw [mul_rpow_neg_nat hs_pos n]
      _ = s * ((α - cStar) * s ^ (-(n : ℝ))) := by ring
      _ ≤ s * (radialOdeProfile g γ₀ cStar α s - cStar) :=
          mul_le_mul_of_nonneg_left (by linarith) hs_pos.le

/-- Surjectivity `μ([γ₀, ∞)) = [μ(γ₀), ∞)` of the asymptotic mass functional on `[γ₀, ∞)`
for `n ≥ 3`. -/
theorem range_asympMass_Ici {n : ℕ} {g : ℝ → ℝ} {γ₀ cStar : ℝ}
    (hn : 3 ≤ n) (hg : IsRadialProfileGenerator n g γ₀ cStar) :
    (fun α ↦ asympMass cStar (radialOdeProfile g γ₀ cStar α)) '' Set.Ici γ₀ =
      Set.Ici (asympMass cStar (radialOdeProfile g γ₀ cStar γ₀)) := by
  set μ : ℝ → ℝ := fun α ↦ asympMass cStar (radialOdeProfile g γ₀ cStar α)
  ext y
  constructor
  · rintro ⟨α, hα, rfl⟩
    rcases eq_or_lt_of_le hα with rfl | hgt
    · exact Set.self_mem_Ici
    · exact le_of_lt (strictMonoOn_asympMass hn hg Set.self_mem_Ici hα hgt)
  · intro hy
    rcases eq_or_lt_of_le hy with rfl | hgt
    · exact ⟨γ₀, Set.self_mem_Ici, rfl⟩
    · have htend := tendsto_asympMass_atTop hn hg
      obtain ⟨b, hb_gt, hb_ge⟩ :=
        ((htend.eventually (eventually_gt_atTop y)).and (eventually_ge_atTop γ₀)).exists
      have hcont : ContinuousOn μ (Set.Icc γ₀ b) :=
        (continuousOn_asympMass hn hg).mono Set.Icc_subset_Ici_self
      obtain ⟨α, hα_icc, hα_eq⟩ := intermediate_value_Icc hb_ge hcont ⟨hgt.le, hb_gt.le⟩
      exact ⟨α, hα_icc.1, hα_eq⟩

end MonotonicityCoercivityRange

end Papers.arxiv_2206_09095
