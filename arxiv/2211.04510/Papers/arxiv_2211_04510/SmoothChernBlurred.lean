module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruihua Fan, Pengfei Zhang, Yingfei Gu,
   "Generalized Real-space Chern Number Formula and Entanglement Hamiltonian", arXiv:2211.04510
   (v1), https://arxiv.org/abs/2211.04510, DOI: https://doi.org/10.21468/SciPostPhys.15.6.249.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04510.PolarStokes
public import Papers.arxiv_2211_04510.SmoothChernLimit
public import Papers.arxiv_2211_04510.GeneralizedFormulas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Explicit $C^2$ Blurred Sector Indicators and Sharp-to-Blurred Trace Invariance

Constructs explicit $C^2$ unit-scale slow-varying blurred sector indicator functions
`blurredIndicatorF` and `blurredIndicatorG` for the standard three-sector Kitaev partition using a
quintic $C^2$ step transition (avoiding $\arctan$ branch cuts), proves their stable angular
asymptotics outside radius $2$ with angular profiles `blurredAngF` and `blurredAngG`, evaluates
their boundary contour integral $\oint_\Sigma f_{\mathrm{ang}}^m \, dg_{\mathrm{ang}}^n =
\frac{m! n!}{(m + n)!}$ (Section 2.2 Eqs. 2.11–2.12, Appendix B Eq. B.10), and establishes the
sharp-to-blurred commutator trace invariance
$2\pi i \mathrm{Tr}[(P A P)^m, (P B P)^n] =
2\pi i \mathrm{Tr}[(P f^{(L)} P)^m, (P g^{(L)} P)^n]$ for every scale $L > 0$ and
$m, n \ge 1$ (Appendix B Eq. B.9).

## Main declarations

- `blurredIndicatorF`, `blurredIndicatorG`: explicit $C^2$ unit-scale `SlowVaryingFn 1` blurred
  indicators of sectors $A$ and $B$.
- `blurredAngF`, `blurredAngG`, `blurredAngG_contDiff`: $2\pi$-periodic angular asymptotics.
- `blurredIndicatorF_hasStableAngularAsymptotics`,
  `blurredIndicatorG_hasStableAngularAsymptotics`: stable angular asymptotics outside radius $2$.
- `blurredAng_contour_eq_beta`: evaluation of the blurred-edge contour integral to the Euler Beta
  factorial ratio.
- `sharp_to_blurred_commutator_eq`: sharp-to-blurred trace invariance for all $L > 0$ and
  $m, n \ge 1$.

## Source correspondence

`main.tex`, Section 2.2 (Eqs. 2.11–2.12) and Appendix B
(, Eqs. B.9–B.10).
-/

public section

noncomputable section

open Complex Filter Topology InnerProductSpace MeasureTheory
open scoped ENNReal NNReal InnerProductSpace lp

namespace Papers.arxiv_2211_04510

/-! ### Section 1: Quintic $C^2$ step function -/

section QuinticStep

private def quinticPoly (t : ℝ) : ℝ := 10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5
private def quinticPoly' (t : ℝ) : ℝ := 30 * t ^ 2 - 60 * t ^ 3 + 30 * t ^ 4
private def quinticPoly'' (t : ℝ) : ℝ := 60 * t - 180 * t ^ 2 + 120 * t ^ 3
private def piecewise01 (c₀ c₁ : ℝ) (p : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ 0 then c₀ else if t < 1 then p t else c₁
private def quinticStep : ℝ → ℝ := piecewise01 0 1 quinticPoly
private def quinticStep' : ℝ → ℝ := piecewise01 0 0 quinticPoly'
private def quinticStep'' : ℝ → ℝ := piecewise01 0 0 quinticPoly''

private lemma piecewise01_of_le_zero {c₀ c₁ : ℝ} {p : ℝ → ℝ} {t : ℝ} (ht : t ≤ 0) :
    piecewise01 c₀ c₁ p t = c₀ := by
  rw [piecewise01, ite_eq_left_iff.mpr fun h ↦ absurd ht h]

private lemma piecewise01_of_one_le {c₀ c₁ : ℝ} {p : ℝ → ℝ} {t : ℝ} (ht : 1 ≤ t) :
    piecewise01 c₀ c₁ p t = c₁ := by
  rw [piecewise01, ite_eq_right_iff.mpr (fun h ↦ absurd h (by linarith)),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr ht))]

private lemma piecewise01_of_mem_Icc {c₀ c₁ : ℝ} {p : ℝ → ℝ} (hp0 : p 0 = c₀) (hp1 : p 1 = c₁)
    {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : piecewise01 c₀ c₁ p t = p t := by
  rw [piecewise01]; split_ifs with hle hlt
  · rw [le_antisymm hle h0, hp0]
  · rfl
  · rw [le_antisymm h1 (not_lt.mp hlt), hp1]

private lemma hasDerivAt_piecewise01 {c₀ c₁ : ℝ} {p p' : ℝ → ℝ}
    (hp : ∀ t, HasDerivAt p (p' t) t) (hp0 : p 0 = c₀) (hp1 : p 1 = c₁)
    (hp'0 : p' 0 = 0) (hp'1 : p' 1 = 0) (t : ℝ) :
    HasDerivAt (piecewise01 c₀ c₁ p) (piecewise01 0 0 p' t) t := by
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · rw [piecewise01_of_le_zero ht0.le]
    refine (hasDerivAt_const t c₀).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds ht0] with x hx
    exact piecewise01_of_le_zero (Set.mem_Iio.mp hx).le
  · rw [piecewise01_of_le_zero le_rfl]
    have hL : HasDerivWithinAt (piecewise01 c₀ c₁ p) 0 (Set.Iic 0) 0 :=
      (hasDerivWithinAt_const 0 (Set.Iic 0) c₀).congr
        (fun x hx ↦ piecewise01_of_le_zero (Set.mem_Iic.mp hx)) (piecewise01_of_le_zero le_rfl)
    have hR : HasDerivWithinAt (piecewise01 c₀ c₁ p) 0 (Set.Ici 0) 0 := by
      have hp_at : HasDerivWithinAt p 0 (Set.Ici 0) 0 := by
        simpa [hp'0] using (hp 0).hasDerivWithinAt
      refine hp_at.congr_of_eventuallyEq ?_ (piecewise01_of_mem_Icc hp0 hp1 le_rfl zero_le_one)
      filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds zero_lt_one),
        self_mem_nhdsWithin] with x hx1 hx0
      exact piecewise01_of_mem_Icc hp0 hp1 (Set.mem_Ici.mp hx0) (Set.mem_Iio.mp hx1).le
    simpa [Set.Iic_union_Ici, hasDerivWithinAt_univ] using hL.union hR
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · rw [piecewise01_of_mem_Icc hp'0 hp'1 ht0.le ht1.le]
      refine (hp t).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds ⟨ht0, ht1⟩] with x hx
      exact piecewise01_of_mem_Icc hp0 hp1 hx.1.le hx.2.le
    · rw [piecewise01_of_one_le le_rfl]
      have hL : HasDerivWithinAt (piecewise01 c₀ c₁ p) 0 (Set.Iic 1) 1 := by
        have hp_at : HasDerivWithinAt p 0 (Set.Iic 1) 1 := by
          simpa [hp'1] using (hp 1).hasDerivWithinAt
        refine hp_at.congr_of_eventuallyEq ?_ (piecewise01_of_mem_Icc hp0 hp1 zero_le_one le_rfl)
        filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds zero_lt_one),
          self_mem_nhdsWithin] with x hx0 hx1
        exact piecewise01_of_mem_Icc hp0 hp1 (Set.mem_Ioi.mp hx0).le (Set.mem_Iic.mp hx1)
      have hR : HasDerivWithinAt (piecewise01 c₀ c₁ p) 0 (Set.Ici 1) 1 :=
        (hasDerivWithinAt_const 1 (Set.Ici 1) c₁).congr
          (fun x hx ↦ piecewise01_of_one_le (Set.mem_Ici.mp hx)) (piecewise01_of_one_le le_rfl)
      simpa [Set.Iic_union_Ici, hasDerivWithinAt_univ] using hL.union hR
    · rw [piecewise01_of_one_le ht1.le]
      refine (hasDerivAt_const t c₁).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds ht1] with x hx
      exact piecewise01_of_one_le (Set.mem_Ioi.mp hx).le

private lemma quinticStep_of_le_zero {t : ℝ} (ht : t ≤ 0) : quinticStep t = 0 :=
  piecewise01_of_le_zero ht

private lemma quinticStep_of_one_le {t : ℝ} (ht : 1 ≤ t) : quinticStep t = 1 :=
  piecewise01_of_one_le ht

private lemma hasDerivAt_quinticStep (t : ℝ) : HasDerivAt quinticStep (quinticStep' t) t :=
  hasDerivAt_piecewise01
    (fun s ↦ by
      unfold quinticPoly quinticPoly'
      exact (((hasDerivAt_pow 3 s).const_mul 10).sub ((hasDerivAt_pow 4 s).const_mul 15)
        |>.add ((hasDerivAt_pow 5 s).const_mul 6)).congr_deriv (by ring))
    (by simp [quinticPoly]) (by unfold quinticPoly; norm_num)
    (by simp [quinticPoly']) (by unfold quinticPoly'; norm_num) t

private lemma hasDerivAt_quinticStep' (t : ℝ) : HasDerivAt quinticStep' (quinticStep'' t) t :=
  hasDerivAt_piecewise01
    (fun s ↦ by
      unfold quinticPoly' quinticPoly''
      exact (((hasDerivAt_pow 2 s).const_mul 30).sub ((hasDerivAt_pow 3 s).const_mul 60)
        |>.add ((hasDerivAt_pow 4 s).const_mul 30)).congr_deriv (by ring))
    (by simp [quinticPoly']) (by unfold quinticPoly'; norm_num)
    (by simp [quinticPoly'']) (by unfold quinticPoly''; norm_num) t

private lemma continuous_quinticStep'' : Continuous quinticStep'' := by
  have h1 : ContinuousOn quinticStep'' (Set.Iic 0) :=
    (continuousOn_const (c := (0 : ℝ))).congr fun _ hx ↦ piecewise01_of_le_zero (Set.mem_Iic.mp hx)
  have h2 : ContinuousOn quinticStep'' (Set.Icc 0 1) :=
    (show Continuous quinticPoly'' by unfold quinticPoly''; fun_prop).continuousOn.congr fun _ hx ↦
      piecewise01_of_mem_Icc (by simp [quinticPoly'']) (by unfold quinticPoly''; norm_num) hx.1 hx.2
  have h3 : ContinuousOn quinticStep'' (Set.Ici 1) :=
    (continuousOn_const (c := (0 : ℝ))).congr fun _ hx ↦ piecewise01_of_one_le (Set.mem_Ici.mp hx)
  have h123 := (h1.union_of_isClosed h2 isClosed_Iic isClosed_Icc).union_of_isClosed h3
    (isClosed_Iic.union isClosed_Icc) isClosed_Ici
  rw [show (Set.Iic (0 : ℝ) ∪ Set.Icc 0 1) ∪ Set.Ici 1 = Set.univ by
    ext x; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Icc, Set.mem_Ici, Set.mem_univ, iff_true]
    rcases le_or_gt x 0 with h | h
    · exact Or.inl (Or.inl h)
    · rcases le_or_gt x 1 with h1 | h1
      · exact Or.inl (Or.inr ⟨h.le, h1⟩)
      · exact Or.inr h1.le] at h123
  exact continuousOn_univ.mp h123

private lemma contDiff_quinticStep : ContDiff ℝ 2 quinticStep := by
  have hcd1 : ContDiff ℝ 1 quinticStep' := contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hasDerivAt_quinticStep' t).differentiableAt,
     by rw [show deriv quinticStep' = quinticStep'' from
          funext fun t ↦ (hasDerivAt_quinticStep' t).deriv]; exact continuous_quinticStep''⟩
  exact (contDiff_succ_iff_deriv (n := 1)).mpr
    ⟨fun t ↦ (hasDerivAt_quinticStep t).differentiableAt, by simp,
     by rw [show deriv quinticStep = quinticStep' from
          funext fun t ↦ (hasDerivAt_quinticStep t).deriv]; exact hcd1⟩

private lemma quinticStep_nonneg (t : ℝ) : 0 ≤ quinticStep t := by
  rw [quinticStep, piecewise01]; split_ifs with h0 h1
  · exact le_rfl
  · have ht0 : 0 < t := not_le.mp h0
    rw [show quinticPoly t = t ^ 3 * (6 * (t - 5 / 4) ^ 2 + 5 / 8) by unfold quinticPoly; ring]
    exact mul_nonneg (by positivity) (by nlinarith [sq_nonneg (t - 5 / 4)])
  · exact zero_le_one

private lemma quinticStep_le_one (t : ℝ) : quinticStep t ≤ 1 := by
  rw [quinticStep, piecewise01]; split_ifs with h0 h1
  · exact zero_le_one
  · have ht0 : 0 < t := not_le.mp h0
    have hsub : 1 - quinticPoly t = (1 - t) ^ 3 * (1 + 3 * t + 6 * t ^ 2) := by
      unfold quinticPoly; ring
    have hpos : 0 ≤ (1 - t) ^ 3 * (1 + 3 * t + 6 * t ^ 2) :=
      mul_nonneg (pow_nonneg (sub_nonneg.mpr h1.le) 3) (by nlinarith [sq_nonneg t])
    linarith
  · exact le_rfl

end QuinticStep

/-! ### Section 2: Blurred indicators via degree-0 homogeneity outside radius $2$ -/

section BlurredConstruction

private def rad (p : ℝ × ℝ) : ℝ := Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
private def unitX (p : ℝ × ℝ) : ℝ := p.1 / rad p
private def unitY (p : ℝ × ℝ) : ℝ := p.2 / rad p
private def radialCutoff (p : ℝ × ℝ) : ℝ := quinticStep (rad p - 1)
private lemma continuous_rad : Continuous rad := by unfold rad; fun_prop

private lemma rad_pos_of_ne_zero {p : ℝ × ℝ} (hp : p ≠ 0) : 0 < rad p := by
  rw [rad]
  refine Real.sqrt_pos.mpr ?_
  by_contra hle; push Not at hle
  have hx : p.1 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
  have hy : p.2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
  exact hp (Prod.ext hx hy)

private lemma rad_smul {s : ℝ} (hs : 0 < s) (p : ℝ × ℝ) :
    rad (s * p.1, s * p.2) = s * rad p := by
  rw [rad, rad]
  have hsq : (s * p.1) ^ 2 + (s * p.2) ^ 2 = s ^ 2 * (p.1 ^ 2 + p.2 ^ 2) := by ring
  rw [hsq, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]

private lemma contDiffAt_rad_of_ne_zero {p : ℝ × ℝ} (hp : p ≠ 0) : ContDiffAt ℝ 2 rad p := by
  have hpos : 0 < p.1 ^ 2 + p.2 ^ 2 := by
    have := rad_pos_of_ne_zero hp
    rw [rad, Real.sqrt_pos] at this; exact this
  have hrpow : ContDiffAt ℝ 2 (fun x : ℝ ↦ x ^ ((1 : ℝ) / 2)) (p.1 ^ 2 + p.2 ^ 2) :=
    Real.contDiffAt_rpow_const_of_ne hpos.ne'
  have hsqrt : ContDiffAt ℝ 2 Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := by
    refine hrpow.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hpos] with x _
    rw [Real.sqrt_eq_rpow]
  have hpoly : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) p := by fun_prop
  exact hsqrt.comp p hpoly

private lemma partialX_scale_eq {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (s : ℝ) (p : ℝ × ℝ) :
    partialX (fun q ↦ f (s * q.1, s * q.2)) p = s * partialX f (s * p.1, s * p.2) := by
  rw [partialX_def, partialX_eq_fderiv hf]
  have h1 : HasDerivAt (fun x : ℝ ↦ (s * x, s * p.2)) (s, (0 : ℝ)) p.1 := by
    simpa using ((hasDerivAt_id p.1).const_mul s).prodMk (hasDerivAt_const p.1 (s * p.2))
  have h2 : HasDerivAt (fun x ↦ f (s * x, s * p.2))
      (fderiv ℝ f (s * p.1, s * p.2) (s, 0)) p.1 :=
    hf.differentiableAt.hasFDerivAt.comp_hasDerivAt p.1 h1
  dsimp only
  rw [h2.deriv, show ((s : ℝ), (0 : ℝ)) = s • ((1 : ℝ), (0 : ℝ)) by simp, map_smul, smul_eq_mul]

private lemma partialY_scale_eq {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (s : ℝ) (p : ℝ × ℝ) :
    partialY (fun q ↦ f (s * q.1, s * q.2)) p = s * partialY f (s * p.1, s * p.2) := by
  rw [partialY_def, partialY_eq_fderiv hf]
  have h1 : HasDerivAt (fun y : ℝ ↦ (s * p.1, s * y)) ((0 : ℝ), s) p.2 := by
    simpa using (hasDerivAt_const p.2 (s * p.1)).prodMk ((hasDerivAt_id p.2).const_mul s)
  have h2 : HasDerivAt (fun y ↦ f (s * p.1, s * y))
      (fderiv ℝ f (s * p.1, s * p.2) (0, s)) p.2 :=
    hf.differentiableAt.hasFDerivAt.comp_hasDerivAt p.2 h1
  dsimp only
  rw [h2.deriv, show ((0 : ℝ), (s : ℝ)) = s • ((0 : ℝ), (1 : ℝ)) by simp, map_smul, smul_eq_mul]

private lemma homog_partialX {g : ℝ × ℝ → ℝ} (hg : Differentiable ℝ g) {k : ℕ}
    (hhom : ∀ (s : ℝ) (q : ℝ × ℝ), 2 < rad q → 1 ≤ s → g (s * q.1, s * q.2) = s⁻¹ ^ k * g q) :
    ∀ (s : ℝ) (q : ℝ × ℝ), 2 < rad q → 1 ≤ s →
      partialX g (s * q.1, s * q.2) = s⁻¹ ^ (k + 1) * partialX g q := by
  intro s q hq hs
  have hs0 : 0 < s := by linarith
  have hopenX : IsOpen {x : ℝ | 2 < rad (x, q.2)} :=
    (isOpen_lt continuous_const continuous_rad).preimage (continuous_id.prodMk continuous_const)
  have hEq : (fun x ↦ g (s * x, s * q.2)) =ᶠ[𝓝 q.1] fun x ↦ s⁻¹ ^ k * g (x, q.2) := by
    filter_upwards [hopenX.mem_nhds hq] with x hx; exact hhom s (x, q.2) hx hs
  have hdx : HasDerivAt (fun x ↦ g (x, q.2)) (partialX g q) q.1 := by
    rw [partialX_def]
    exact (hg.comp (differentiable_id.prodMk
      (differentiable_const q.2))).differentiableAt.hasDerivAt
  have hder : s * partialX g (s * q.1, s * q.2) = s⁻¹ ^ k * partialX g q := by
    rw [← partialX_scale_eq hg s q, partialX_def]
    dsimp only
    rw [hEq.deriv_eq, (hdx.const_mul (s⁻¹ ^ k)).deriv]
  calc partialX g (s * q.1, s * q.2)
      = s⁻¹ * (s * partialX g (s * q.1, s * q.2)) := (inv_mul_cancel_left₀ hs0.ne' _).symm
    _ = s⁻¹ * (s⁻¹ ^ k * partialX g q) := by rw [hder]
    _ = s⁻¹ ^ (k + 1) * partialX g q := by rw [pow_succ', mul_assoc]

private lemma homog_partialY {g : ℝ × ℝ → ℝ} (hg : Differentiable ℝ g) {k : ℕ}
    (hhom : ∀ (s : ℝ) (q : ℝ × ℝ), 2 < rad q → 1 ≤ s → g (s * q.1, s * q.2) = s⁻¹ ^ k * g q) :
    ∀ (s : ℝ) (q : ℝ × ℝ), 2 < rad q → 1 ≤ s →
      partialY g (s * q.1, s * q.2) = s⁻¹ ^ (k + 1) * partialY g q := by
  intro s q hq hs
  have hs0 : 0 < s := by linarith
  have hopenY : IsOpen {y : ℝ | 2 < rad (q.1, y)} :=
    (isOpen_lt continuous_const continuous_rad).preimage (continuous_const.prodMk continuous_id)
  have hEq : (fun y ↦ g (s * q.1, s * y)) =ᶠ[𝓝 q.2] fun y ↦ s⁻¹ ^ k * g (q.1, y) := by
    filter_upwards [hopenY.mem_nhds hq] with y hy; exact hhom s (q.1, y) hy hs
  have hdy : HasDerivAt (fun y ↦ g (q.1, y)) (partialY g q) q.2 := by
    rw [partialY_def]
    exact (hg.comp ((differentiable_const q.1).prodMk
      differentiable_id)).differentiableAt.hasDerivAt
  have hder : s * partialY g (s * q.1, s * q.2) = s⁻¹ ^ k * partialY g q := by
    rw [← partialY_scale_eq hg s q, partialY_def]
    dsimp only
    rw [hEq.deriv_eq, (hdy.const_mul (s⁻¹ ^ k)).deriv]
  calc partialY g (s * q.1, s * q.2)
      = s⁻¹ * (s * partialY g (s * q.1, s * q.2)) := (inv_mul_cancel_left₀ hs0.ne' _).symm
    _ = s⁻¹ * (s⁻¹ ^ k * partialY g q) := by rw [hder]
    _ = s⁻¹ ^ (k + 1) * partialY g q := by rw [pow_succ', mul_assoc]

private lemma continuous_partialX_of_contDiff1 {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    Continuous (partialX g) := by
  rw [show partialX g = fun p ↦ fderiv ℝ g p (1, 0) from
    funext (partialX_eq_fderiv (hg.differentiable one_ne_zero))]
  exact (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma continuous_partialY_of_contDiff1 {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    Continuous (partialY g) := by
  rw [show partialY g = fun p ↦ fderiv ℝ g p (0, 1) from
    funext (partialY_eq_fderiv (hg.differentiable one_ne_zero))]
  exact (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma exists_bound_closedBall_three {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p : ℝ × ℝ, rad p ≤ 3 → |g p| ≤ M := by
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : ℝ × ℝ) 3).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun p hp ↦ ?_⟩
  have hmem : p ∈ Metric.closedBall (0 : ℝ × ℝ) 3 := by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    have h1 : |p.1| ≤ rad p := by
      rw [← Real.sqrt_sq_eq_abs, rad]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg p.2])
    have h2 : |p.2| ≤ rad p := by
      rw [← Real.sqrt_sq_eq_abs, rad]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg p.1])
    exact max_le (by simpa [Real.norm_eq_abs] using h1.trans hp)
      (by simpa [Real.norm_eq_abs] using h2.trans hp)
  have h := hC p hmem
  rw [Real.norm_eq_abs] at h
  exact h.trans (le_max_left _ _)

private lemma bound_of_homog_outside_two {g : ℝ × ℝ → ℝ} {k : ℕ} {M : ℝ}
    (hball : ∀ p, rad p ≤ 3 → |g p| ≤ M)
    (hsc : ∀ (s : ℝ) (q : ℝ × ℝ), 2 < rad q → 1 ≤ s → g (s * q.1, s * q.2) = s⁻¹ ^ k * g q)
    (p : ℝ × ℝ) : |g p| ≤ M := by
  rcases le_or_gt (rad p) 3 with hr | hr
  · exact hball p hr
  · let s : ℝ := rad p / 3
    have hs1 : 1 ≤ s := by dsimp only [s]; linarith
    have hs0 : 0 < s := by linarith
    let q : ℝ × ℝ := (p.1 / s, p.2 / s)
    have hpq : (s * q.1, s * q.2) = p := Prod.ext (mul_div_cancel₀ _ hs0.ne')
      (mul_div_cancel₀ _ hs0.ne')
    have hradq : rad q = 3 := by
      have h1 : rad (s * q.1, s * q.2) = s * rad q := rad_smul hs0 q
      rw [hpq] at h1
      have h2 : s * rad q = s * 3 := by
        dsimp only [s] at h1 ⊢
        linarith [mul_div_cancel₀ (rad p) (by norm_num : (3 : ℝ) ≠ 0)]
      exact mul_left_cancel₀ hs0.ne' h2
    rw [← hpq, hsc s q (by linarith) hs1, abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hs0)]
    have hinv1 : s⁻¹ ^ k ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hs0.le) (inv_le_one_of_one_le₀ hs1)
    exact (mul_le_mul hinv1 (hball q hradq.le) (abs_nonneg _) zero_le_one).trans_eq (one_mul M)

private def mkHomogSlowVarying {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hhom : ∀ (s : ℝ) (p : ℝ × ℝ), 2 < rad p → 1 ≤ s → f (s * p.1, s * p.2) = f p) :
    SlowVaryingFn 1 :=
  let h0 := exists_bound_closedBall_three hf.continuous
  let hx := exists_bound_closedBall_three (contDiff_partialX hf).continuous
  let hy := exists_bound_closedBall_three (contDiff_partialY hf).continuous
  let hxx := exists_bound_closedBall_three (continuous_partialX_of_contDiff1 (contDiff_partialX hf))
  let hxy := exists_bound_closedBall_three (continuous_partialX_of_contDiff1 (contDiff_partialY hf))
  let hyy := exists_bound_closedBall_three (continuous_partialY_of_contDiff1 (contDiff_partialY hf))
  let hhom0 : ∀ (s : ℝ) (q : ℝ × ℝ), 2 < rad q → 1 ≤ s →
      f (s * q.1, s * q.2) = s⁻¹ ^ 0 * f q := fun s q hq hs ↦ by
    rw [pow_zero, one_mul]; exact hhom s q hq hs
  let hpx := homog_partialX (hf.differentiable (by decide)) hhom0
  let hpy := homog_partialY (hf.differentiable (by decide)) hhom0
  { toFun := f
    scale_pos := one_pos
    contDiff := hf
    bound₀ := h0.choose
    bound₁ := max hx.choose hy.choose
    bound₂ := max hxx.choose (max hxy.choose hyy.choose)
    bound₀_nonneg := h0.choose_spec.1
    bound₁_nonneg := le_trans hx.choose_spec.1 (le_max_left _ _)
    bound₂_nonneg := le_trans hxx.choose_spec.1 (le_max_left _ _)
    norm_le := bound_of_homog_outside_two h0.choose_spec.2 hhom0
    partialX_le := fun p ↦ by
      rw [div_one]
      exact bound_of_homog_outside_two (fun q hq ↦ (hx.choose_spec.2 q hq).trans (le_max_left _ _))
        hpx p
    partialY_le := fun p ↦ by
      rw [div_one]
      exact bound_of_homog_outside_two (fun q hq ↦ (hy.choose_spec.2 q hq).trans (le_max_right _ _))
        hpy p
    partialXX_le := fun p ↦ by
      rw [one_pow, div_one]
      exact bound_of_homog_outside_two
        (fun q hq ↦ (hxx.choose_spec.2 q hq).trans (le_max_left _ _))
        (homog_partialX ((contDiff_partialX hf).differentiable one_ne_zero) hpx) p
    partialXY_le := fun p ↦ by
      rw [one_pow, div_one]
      exact bound_of_homog_outside_two
        (fun q hq ↦ (hxy.choose_spec.2 q hq).trans (le_trans (le_max_left _ _) (le_max_right _ _)))
        (homog_partialX ((contDiff_partialY hf).differentiable one_ne_zero) hpy) p
    partialYY_le := fun p ↦ by
      rw [one_pow, div_one]
      exact bound_of_homog_outside_two
        (fun q hq ↦ (hyy.choose_spec.2 q hq).trans (le_trans (le_max_right _ _) (le_max_right _ _)))
        (homog_partialY ((contDiff_partialY hf).differentiable one_ne_zero) hpy) p }

private def blurredRaw (φ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if p = 0 then 0 else radialCutoff p * quinticStep (4 * unitY p) * φ (unitX p)

private lemma contDiff_blurredRaw {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    ContDiff ℝ 2 (blurredRaw φ) := by
  refine contDiff_iff_contDiffAt.mpr fun p ↦ ?_
  by_cases hp : p = 0
  · subst hp
    have hopen : IsOpen {q : ℝ × ℝ | rad q < 1} := isOpen_lt continuous_rad continuous_const
    have h0 : rad (0 : ℝ × ℝ) < 1 := by rw [rad]; simp
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds h0] with q hq
    rw [blurredRaw]
    split_ifs
    · rfl
    · rw [radialCutoff, quinticStep_of_le_zero (by linarith [Set.mem_ofPred_eq.mp hq]),
        zero_mul, zero_mul]
  · have hrad := contDiffAt_rad_of_ne_zero hp
    have hr0 := (rad_pos_of_ne_zero hp).ne'
    have hcd : ContDiffAt ℝ 2 (fun q ↦ radialCutoff q * quinticStep (4 * unitY q) *
        φ (unitX q)) p :=
      ((contDiff_quinticStep.contDiffAt.comp p (hrad.sub contDiffAt_const)).mul
        (contDiff_quinticStep.contDiffAt.comp p (contDiffAt_const.mul
          (contDiffAt_snd.div hrad hr0)))).mul
        (hφ.contDiffAt.comp p (contDiffAt_fst.div hrad hr0))
    refine hcd.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hp] with q hq
    rw [blurredRaw, ite_eq_right_iff.mpr fun h ↦ absurd h hq]

private lemma blurredRaw_homog (φ : ℝ → ℝ) (s : ℝ) (p : ℝ × ℝ) (hp : 2 < rad p) (hs : 1 ≤ s) :
    blurredRaw φ (s * p.1, s * p.2) = blurredRaw φ p := by
  have hs0 : 0 < s := by linarith
  have hp0 : p ≠ 0 := fun h ↦ by subst h; rw [rad] at hp; simp at hp; linarith
  have hsp0 : (s * p.1, s * p.2) ≠ 0 := fun h ↦ hp0 (Prod.ext
    ((mul_eq_zero.mp (congr_arg Prod.fst h)).resolve_left hs0.ne')
    ((mul_eq_zero.mp (congr_arg Prod.snd h)).resolve_left hs0.ne'))
  have hradsp : rad (s * p.1, s * p.2) = s * rad p := rad_smul hs0 p
  have hrc1 : radialCutoff p = 1 := quinticStep_of_one_le (by linarith)
  have hrc2 : radialCutoff (s * p.1, s * p.2) = 1 := by
    rw [radialCutoff, hradsp]; exact quinticStep_of_one_le (by nlinarith)
  have hux : unitX (s * p.1, s * p.2) = unitX p := by
    rw [unitX, unitX, hradsp, mul_div_mul_left _ _ hs0.ne']
  have huy : unitY (s * p.1, s * p.2) = unitY p := by
    rw [unitY, unitY, hradsp, mul_div_mul_left _ _ hs0.ne']
  rw [blurredRaw, blurredRaw, ite_eq_right_iff.mpr fun h ↦ absurd h hsp0,
    ite_eq_right_iff.mpr fun h ↦ absurd h hp0, hrc1, hrc2, hux, huy]

private lemma rad_polar {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    rad (r * Real.cos θ, r * Real.sin θ) = r := by
  rw [rad]
  have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    have := Real.cos_sq_add_sin_sq θ; nlinarith
  rw [hsq, Real.sqrt_sq hr.le]

private lemma blurredRaw_hasStableAngularAsymptotics (φ : ℝ → ℝ) :
    HasStableAngularAsymptotics (blurredRaw φ) 2
      (fun θ ↦ quinticStep (4 * Real.sin θ) * φ (Real.cos θ)) := by
  rw [hasStableAngularAsymptotics_def]
  intro r θ hr
  have hr0 : 0 < r := by linarith
  have hne : (r * Real.cos θ, r * Real.sin θ) ≠ 0 := by
    intro h
    have hrad := congr_arg rad h
    rw [rad_polar hr0 θ, rad] at hrad; simp at hrad; linarith
  rw [blurredRaw, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
  have hrc : radialCutoff (r * Real.cos θ, r * Real.sin θ) = 1 := by
    rw [radialCutoff, rad_polar hr0 θ]; exact quinticStep_of_one_le (by linarith)
  have hux : unitX (r * Real.cos θ, r * Real.sin θ) = Real.cos θ := by
    rw [unitX, rad_polar hr0 θ, mul_div_cancel_left₀ _ hr0.ne']
  have huy : unitY (r * Real.cos θ, r * Real.sin θ) = Real.sin θ := by
    rw [unitY, rad_polar hr0 θ, mul_div_cancel_left₀ _ hr0.ne']
  rw [hrc, hux, huy, one_mul]

private def stepX (u : ℝ) : ℝ :=
  quinticStep (2 * u + 1 / 2)

private lemma contDiff_stepX : ContDiff ℝ 2 stepX :=
  contDiff_quinticStep.comp ((contDiff_const.mul contDiff_id).add contDiff_const)

/-- Explicit $C^2$ unit-scale slow-varying blurred indicator function $f_A$ for sector $A$ of the
standard Kitaev partition. -/
def blurredIndicatorF : SlowVaryingFn 1 :=
  mkHomogSlowVarying (contDiff_blurredRaw contDiff_stepX) (blurredRaw_homog stepX)

/-- Explicit $C^2$ unit-scale slow-varying blurred indicator function $g_B$ for sector $B$ of the
standard Kitaev partition. -/
def blurredIndicatorG : SlowVaryingFn 1 :=
  mkHomogSlowVarying (contDiff_blurredRaw (contDiff_const.sub contDiff_stepX))
    (blurredRaw_homog (fun u ↦ 1 - stepX u))

/-- Angular asymptotic profile $f_{\mathrm{ang}}(\theta)$ of `blurredIndicatorF`. -/
def blurredAngF (θ : ℝ) : ℝ :=
  quinticStep (4 * Real.sin θ) * quinticStep (2 * Real.cos θ + 1 / 2)

/-- Angular asymptotic profile $g_{\mathrm{ang}}(\theta)$ of `blurredIndicatorG`. -/
def blurredAngG (θ : ℝ) : ℝ :=
  quinticStep (4 * Real.sin θ) * (1 - quinticStep (2 * Real.cos θ + 1 / 2))

/-- Continuous differentiability of `blurredAngG`. -/
theorem blurredAngG_contDiff : ContDiff ℝ 1 blurredAngG := by
  have hq : ContDiff ℝ 1 quinticStep := contDiff_quinticStep.of_le (by decide)
  have hs : ContDiff ℝ 1 (fun θ : ℝ ↦ 4 * Real.sin θ) :=
    contDiff_const.mul (Real.contDiff_sin.of_le le_top)
  have hc : ContDiff ℝ 1 (fun θ : ℝ ↦ 2 * Real.cos θ + 1 / 2) :=
    (contDiff_const.mul (Real.contDiff_cos.of_le le_top)).add contDiff_const
  exact (hq.comp hs).mul (contDiff_const.sub (hq.comp hc))

/-- `blurredIndicatorF` has stable angular asymptotics `blurredAngF` outside radius $2$. -/
theorem blurredIndicatorF_hasStableAngularAsymptotics :
    HasStableAngularAsymptotics blurredIndicatorF.toFun 2 blurredAngF :=
  blurredRaw_hasStableAngularAsymptotics stepX

/-- `blurredIndicatorG` has stable angular asymptotics `blurredAngG` outside radius $2$. -/
theorem blurredIndicatorG_hasStableAngularAsymptotics :
    HasStableAngularAsymptotics blurredIndicatorG.toFun 2 blurredAngG :=
  blurredRaw_hasStableAngularAsymptotics (fun u ↦ 1 - stepX u)

end BlurredConstruction

/-! ### Section 3: Blurred-edge Beta contour integral evaluation -/

section ContourEvaluation

/-- Evaluation of the boundary angular contour integral of `(blurredAngF, blurredAngG)` to the
Euler Beta factorial ratio $m! n! / (m + n)!$. -/
theorem blurredAng_contour_eq_beta {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    angularContourIntegral blurredAngF blurredAngG m n =
      (m.factorial : ℝ) * (n.factorial : ℝ) / ((m + n).factorial : ℝ) := by
  let θ₁ : ℝ := Real.arccos (1 / 4)
  let θ₂ : ℝ := Real.arccos (-1 / 4)
  have hθ₁_ge : 0 ≤ θ₁ := Real.arccos_nonneg (1 / 4)
  have hθ₁_le_pi : θ₁ ≤ Real.pi := Real.arccos_le_pi (1 / 4)
  have hθ₂_le_pi : θ₂ ≤ Real.pi := Real.arccos_le_pi (-1 / 4)
  have hθ₁₂ : θ₁ ≤ θ₂ := Real.arccos_le_arccos (by norm_num)
  have hθ₂_le : θ₂ ≤ 2 * Real.pi := by linarith [Real.pi_pos]
  have hcos_θ₁ : Real.cos θ₁ = 1 / 4 := Real.cos_arccos (by norm_num) (by norm_num)
  have hcos_θ₂ : Real.cos θ₂ = -1 / 4 := Real.cos_arccos (by norm_num) (by norm_num)
  have hf_cont : Continuous blurredAngF := by
    unfold blurredAngF
    have hq := contDiff_quinticStep.continuous
    exact (hq.comp (continuous_const.mul Real.continuous_sin)).mul
      (hq.comp ((continuous_const.mul Real.continuous_cos).add continuous_const))
  refine blurred_edge_contour_eq_beta hθ₁_ge hθ₁₂ hθ₂_le hf_cont blurredAngG_contDiff
    ?_ ?_ ?_ ?_ hm hn
  · intro θ hθ
    rw [blurredAngG]
    have hcos : 1 / 4 ≤ Real.cos θ := by
      rw [← hcos_θ₁]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨hθ.1, hθ.2.trans hθ₁_le_pi⟩ ⟨hθ₁_ge, hθ₁_le_pi⟩ hθ.2
    have h1 : quinticStep (2 * Real.cos θ + 1 / 2) = 1 := quinticStep_of_one_le (by linarith)
    rw [h1, sub_self, mul_zero]
  · intro θ hθ
    rw [blurredAngF]
    rcases le_or_gt θ Real.pi with hpi | hpi
    · have hcos : Real.cos θ ≤ -1 / 4 := by
        rw [← hcos_θ₂]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨hθ₁_ge.trans hθ₁₂, hθ₂_le_pi⟩ ⟨hθ₁_ge.trans (hθ₁₂.trans hθ.1), hpi⟩ hθ.1
      have h0 : quinticStep (2 * Real.cos θ + 1 / 2) = 0 := quinticStep_of_le_zero (by linarith)
      rw [h0, mul_zero]
    · have hsin : Real.sin θ ≤ 0 := by
        have h := Real.sin_nonneg_of_mem_Icc (x := θ - Real.pi) ⟨by linarith, by linarith [hθ.2]⟩
        rw [Real.sin_sub_pi] at h; linarith
      have h0 : quinticStep (4 * Real.sin θ) = 0 := quinticStep_of_le_zero (by linarith)
      rw [h0, zero_mul]
  · rw [blurredAngG, hcos_θ₂]
    have hstep0 : quinticStep (2 * (-1 / 4 : ℝ) + 1 / 2) = 0 :=
      quinticStep_of_le_zero (by norm_num)
    have hsin : Real.sin θ₂ = Real.sqrt (1 - (-1 / 4 : ℝ) ^ 2) := Real.sin_arccos (-1 / 4)
    have hsin_ge : 1 / 4 ≤ Real.sin θ₂ := by
      rw [hsin, show (1 / 4 : ℝ) = Real.sqrt ((1 / 4) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    rw [hstep0, sub_zero, quinticStep_of_one_le (by linarith), mul_one]
  · intro θ hθ
    rw [blurredAngF, blurredAngG]
    have hθ0 : 0 ≤ θ := hθ₁_ge.trans hθ.1
    have hθpi : θ ≤ Real.pi := hθ.2.trans hθ₂_le_pi
    have hcos_le : Real.cos θ ≤ 1 / 4 := by
      rw [← hcos_θ₁]
      exact Real.strictAntiOn_cos.antitoneOn ⟨hθ₁_ge, hθ₁_le_pi⟩ ⟨hθ0, hθpi⟩ hθ.1
    have hcos_ge : -1 / 4 ≤ Real.cos θ := by
      rw [← hcos_θ₂]
      exact Real.strictAntiOn_cos.antitoneOn ⟨hθ0, hθpi⟩ ⟨hθ₁_ge.trans hθ₁₂, hθ₂_le_pi⟩ hθ.2
    have hsin_nonneg : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc ⟨hθ0, hθpi⟩
    have hsin_sq : (1 / 4 : ℝ) ^ 2 ≤ (Real.sin θ) ^ 2 := by
      have := Real.sin_sq_add_cos_sq θ; nlinarith
    have hsin_ge : 1 / 4 ≤ Real.sin θ := by nlinarith
    have h1 : quinticStep (4 * Real.sin θ) = 1 := quinticStep_of_one_le (by linarith)
    rw [h1]; ring

end ContourEvaluation

/-! ### Section 4: Sharp-to-blurred commutator trace invariance -/

section SharpToBlurred

private lemma hasExpDecay_diagMulOp {σ : Type*} {f : ℝ × ℝ → ℝ}
    (hf : ∃ M : ℝ, ∀ p : ℝ × ℝ, |f p| ≤ M) :
    HasExpDecay (diagMulOp f : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) := by
  classical
  rw [hasExpDecay_def]
  obtain ⟨M, hM⟩ := hf
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (0, 0))
  refine ⟨M, 1, hM0, one_pos, fun j k ↦ ?_⟩
  rw [diagMulOp_siteBasis ⟨M, hM⟩ k, inner_smul_right, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, inner_siteBasis]
  split_ifs with hjk
  · subst hjk
    rw [norm_one, mul_one, latDist_self, mul_zero, Real.exp_zero, mul_one]
    exact hM _
  · rw [norm_zero, mul_zero]; positivity

private lemma diagMulOp_mul_spatialProj_eq {σ : Type*} {f : ℝ × ℝ → ℝ}
    (hf : ∃ M : ℝ, ∀ p : ℝ × ℝ, |f p| ≤ M) {U : Set (ℤ × ℤ)}
    (hU : ∀ p : ℤ × ℤ, f ((p.1 : ℝ), (p.2 : ℝ)) ≠ 0 → p ∈ U) :
    (diagMulOp f : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) * spatialProj U =
      diagMulOp f := by
  ext ψ j
  change diagMulOp f (spatialProj U ψ) j = diagMulOp f ψ j
  simp only [diagMulOp_apply hf, spatialProj_apply]
  split_ifs with hj
  · rfl
  · have h0 : f ((j.1.1 : ℝ), (j.1.2 : ℝ)) = 0 := by by_contra hne; exact hj (hU j.1 hne)
    simp [h0]

private lemma spatialProj_mul_diagMulOp_eq {σ : Type*} {f : ℝ × ℝ → ℝ}
    (hf : ∃ M : ℝ, ∀ p : ℝ × ℝ, |f p| ≤ M) {U : Set (ℤ × ℤ)}
    (hU : ∀ p : ℤ × ℤ, f ((p.1 : ℝ), (p.2 : ℝ)) ≠ 0 → p ∈ U) :
    (spatialProj U : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) * diagMulOp f =
      diagMulOp f := by
  ext ψ j
  change spatialProj U (diagMulOp f ψ) j = diagMulOp f ψ j
  simp only [diagMulOp_apply hf, spatialProj_apply]
  split_ifs with hj
  · rfl
  · have h0 : f ((j.1.1 : ℝ), (j.1.2 : ℝ)) = 0 := by by_contra hne; exact hj (hU j.1 hne)
    simp [h0]

private lemma isTraceClassOp_diagMulOp_of_finite_supp {σ : Type*} [Finite σ] {f : ℝ × ℝ → ℝ}
    (hf : ∃ M : ℝ, ∀ p : ℝ × ℝ, |f p| ≤ M)
    (hfin : {p : ℤ × ℤ | f ((p.1 : ℝ), (p.2 : ℝ)) ≠ 0}.Finite) :
    IsTraceClassOp (diagMulOp f : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) := by
  rw [← diagMulOp_mul_spatialProj_eq hf (U := {p : ℤ × ℤ | f ((p.1 : ℝ), (p.2 : ℝ)) ≠ 0})
    (fun _ h ↦ h)]
  exact (isTraceClassOp_spatialProj_of_finite hfin).mul_left _

private lemma operatorTrace_diagMulOp_mul_comm {σ : Type*} {f : ℝ × ℝ → ℝ}
    (hf : ∃ M : ℝ, ∀ p : ℝ × ℝ, |f p| ≤ M)
    (M : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ)
    (h1 : IsTraceClassOp (diagMulOp f * M))
    (h2 : IsTraceClassOp (M * diagMulOp f)) :
    (diagMulOp f * M).operatorTrace = (M * diagMulOp f).operatorTrace := by
  rw [operatorTrace_eq_tsum_siteBasis h1, operatorTrace_eq_tsum_siteBasis h2]
  refine tsum_congr fun j ↦ ?_
  have hadj : ⟪siteBasis j, ((diagMulOp f : SingleParticleHilbert σ →L[ℂ]
      SingleParticleHilbert σ) * M) (siteBasis j)⟫_ℂ =
      ⟪diagMulOp f (siteBasis j), M (siteBasis j)⟫_ℂ :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (diagMulOp_isSelfAdjoint f) _ _).symm
  rw [hadj, diagMulOp_siteBasis hf j]
  change ⟪(f ((j.1.1 : ℝ), (j.1.2 : ℝ)) : ℂ) • siteBasis j, M (siteBasis j)⟫_ℂ =
    ⟪siteBasis j, M (diagMulOp f (siteBasis j))⟫_ℂ
  rw [diagMulOp_siteBasis hf j, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]

private lemma isTraceClassOp_diagMulOp_expDecay_sep {σ : Type*} [Finite σ]
    {f g : ℝ × ℝ → ℝ} (hf : ∃ M : ℝ, ∀ p, |f p| ≤ M) (hg : ∃ M : ℝ, ∀ p, |g p| ≤ M)
    {U V : Set (ℤ × ℤ)} {c : ℝ} (hc : 0 < c)
    (hU : ∀ p : ℤ × ℤ, f ((p.1 : ℝ), (p.2 : ℝ)) ≠ 0 → p ∈ U)
    (hV : ∀ p : ℤ × ℤ, g ((p.1 : ℝ), (p.2 : ℝ)) ≠ 0 → p ∈ V)
    (hsep : ∀ a ∈ U, ∀ b ∈ V, c * (latNorm a + latNorm b) ≤ latDist a b)
    {T : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ} (hT : HasExpDecay T) :
    IsTraceClassOp (diagMulOp f * T * diagMulOp g) := by
  have heq : (diagMulOp f : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) * T *
      diagMulOp g = diagMulOp f * (spatialProj U * T * spatialProj V) * diagMulOp g := by
    calc diagMulOp f * T * diagMulOp g
        = (diagMulOp f * spatialProj U) * T * (spatialProj V * diagMulOp g) := by
            rw [diagMulOp_mul_spatialProj_eq hf hU, spatialProj_mul_diagMulOp_eq hg hV]
      _ = diagMulOp f * (spatialProj U * T * spatialProj V) * diagMulOp g := by
            simp only [mul_assoc]
  rw [heq]
  exact ((isTraceClassOp_spatialProj_expDecay_sep hT hc hsep).mul_left _).mul_right _

private lemma comm_diagMulOp_sep_traceClass_and_zero {σ : Type*} [Finite σ]
    {f g : ℝ × ℝ → ℝ} (hf : ∃ M : ℝ, ∀ p, |f p| ≤ M) (hg : ∃ M : ℝ, ∀ p, |g p| ≤ M)
    {U V : Set (ℤ × ℤ)} {c : ℝ} (hc : 0 < c)
    (hU : ∀ p : ℤ × ℤ, f ((p.1 : ℝ), (p.2 : ℝ)) ≠ 0 → p ∈ U)
    (hV : ∀ p : ℤ × ℤ, g ((p.1 : ℝ), (p.2 : ℝ)) ≠ 0 → p ∈ V)
    (hsep : ∀ a ∈ U, ∀ b ∈ V, c * (latNorm a + latNorm b) ≤ latDist a b)
    {L₁ R₁ L₂ R₂ : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ}
    (hL₁ : HasExpDecay L₁) (hR₁ : HasExpDecay R₁)
    (hL₂ : HasExpDecay L₂) (hR₂ : HasExpDecay R₂) :
    let A := L₁ * diagMulOp f * R₁
    let B := L₂ * diagMulOp g * R₂
    IsTraceClassOp (A * B - B * A) ∧ (A * B - B * A).operatorTrace = 0 := by
  intro A B
  have hsep_symm : ∀ b ∈ V, ∀ a ∈ U, c * (latNorm b + latNorm a) ≤ latDist b a := fun b hb a ha ↦ by
    rw [add_comm, latDist_comm]; exact hsep a ha b hb
  let T₁ := diagMulOp f * (R₁ * L₂) * diagMulOp g * R₂
  let T₂ := L₂ * (diagMulOp g * (R₂ * L₁) * diagMulOp f)
  have hT₁ : IsTraceClassOp T₁ :=
    (isTraceClassOp_diagMulOp_expDecay_sep hf hg hc hU hV hsep (hR₁.mul hL₂)).mul_right R₂
  have hT₂ : IsTraceClassOp T₂ :=
    (isTraceClassOp_diagMulOp_expDecay_sep hg hf hc hV hU hsep_symm (hR₂.mul hL₁)).mul_left L₂
  have hAB : A * B = L₁ * T₁ := by dsimp only [A, B, T₁]; simp only [mul_assoc]
  have hBA : B * A = T₂ * R₁ := by dsimp only [A, B, T₂]; simp only [mul_assoc]
  have hAB_tc : IsTraceClassOp (A * B) := hAB ▸ hT₁.mul_left L₁
  have hBA_tc : IsTraceClassOp (B * A) := hBA ▸ hT₂.mul_right R₁
  refine ⟨hAB_tc.sub hBA_tc, ?_⟩
  rw [operatorTrace_sub hAB_tc hBA_tc, hAB, hBA,
    operatorTrace_mul_comm hT₁ L₁, ← operatorTrace_mul_comm hT₂ R₁]
  have hmid1 : T₁ * L₁ = diagMulOp f * (R₁ * B * L₁) := by dsimp only [T₁, B]; simp only [mul_assoc]
  have hmid2 : R₁ * T₂ = (R₁ * B * L₁) * diagMulOp f := by dsimp only [T₂, B]; simp only [mul_assoc]
  rw [hmid1, hmid2,
    operatorTrace_diagMulOp_mul_comm hf (R₁ * B * L₁)
      (hmid1 ▸ hT₁.mul_right L₁) (hmid2 ▸ hT₂.mul_left R₁),
    sub_self]

private lemma pow_sub_pow_eq_sum {R : Type*} [Ring R] (A B : R) :
    ∀ n : ℕ, A ^ n - B ^ n = ∑ k ∈ Finset.range n, A ^ k * (A - B) * B ^ (n - 1 - k)
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have hsplit : A ^ (n + 1) - B ^ (n + 1) = (A ^ n - B ^ n) * B + A ^ n * (A - B) := by
      simp only [pow_succ, mul_sub, sub_mul]; abel
    rw [hsplit, pow_sub_pow_eq_sum A B n, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k < n := Finset.mem_range.mp hk
    rw [show n - k = n - 1 - k + 1 by omega, pow_succ, mul_assoc, mul_assoc]

private lemma isTraceClassOp_sum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ι : Type*} (s : Finset ι) (f : ι → H →L[ℂ] H)
    (hf : ∀ i ∈ s, IsTraceClassOp (f i)) : IsTraceClassOp (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [IsTraceClassOp.zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma operatorTrace_sum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ι : Type*} (s : Finset ι) (f : ι → H →L[ℂ] H)
    (hf : ∀ i ∈ s, IsTraceClassOp (f i)) :
    (∑ i ∈ s, f i).operatorTrace = ∑ i ∈ s, (f i).operatorTrace := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ContinuousLinearMap.operatorTrace_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      operatorTrace_add (hf a (Finset.mem_insert_self _ _))
        (isTraceClassOp_sum s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma comm_pow_trace_eq_of_sub_traceClass_left {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {X₁ X₂ Y : H →L[ℂ] H} {m n : ℕ}
    (hX : IsTraceClassOp (X₁ - X₂)) (h2 : IsTraceClassOp (X₂ ^ m * Y ^ n - Y ^ n * X₂ ^ m)) :
    IsTraceClassOp (X₁ ^ m * Y ^ n - Y ^ n * X₁ ^ m) ∧
      (X₁ ^ m * Y ^ n - Y ^ n * X₁ ^ m).operatorTrace =
        (X₂ ^ m * Y ^ n - Y ^ n * X₂ ^ m).operatorTrace := by
  have hD : IsTraceClassOp (X₁ ^ m - X₂ ^ m) := by
    rw [pow_sub_pow_eq_sum]; exact isTraceClassOp_sum _ _ fun _ _ ↦ (hX.mul_left _).mul_right _
  have hdiff_eq : (X₁ ^ m * Y ^ n - Y ^ n * X₁ ^ m) - (X₂ ^ m * Y ^ n - Y ^ n * X₂ ^ m) =
      (X₁ ^ m - X₂ ^ m) * Y ^ n - Y ^ n * (X₁ ^ m - X₂ ^ m) := by
    simp only [sub_mul, mul_sub]; abel
  have hdiff_tc : IsTraceClassOp
      ((X₁ ^ m * Y ^ n - Y ^ n * X₁ ^ m) - (X₂ ^ m * Y ^ n - Y ^ n * X₂ ^ m)) := by
    rw [hdiff_eq]; exact (hD.mul_right _).sub (hD.mul_left _)
  have h1 : IsTraceClassOp (X₁ ^ m * Y ^ n - Y ^ n * X₁ ^ m) := by
    simpa [add_sub_cancel] using h2.add hdiff_tc
  refine ⟨h1, ?_⟩
  have htr : ((X₁ ^ m * Y ^ n - Y ^ n * X₁ ^ m) -
      (X₂ ^ m * Y ^ n - Y ^ n * X₂ ^ m)).operatorTrace = 0 := by
    rw [hdiff_eq]
    have h0 := operatorTrace_comm_eq_zero (Y ^ n) hD
    rw [← neg_sub, operatorTrace_neg ((hD.mul_left _).sub (hD.mul_right _)), h0, neg_zero]
  rw [operatorTrace_sub h1 h2] at htr
  exact sub_eq_zero.mp htr

private lemma comm_pow_trace_eq_of_sub_traceClass_right {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {X Y₁ Y₂ : H →L[ℂ] H} {m n : ℕ}
    (hY : IsTraceClassOp (Y₁ - Y₂)) (h2 : IsTraceClassOp (X ^ m * Y₂ ^ n - Y₂ ^ n * X ^ m)) :
    IsTraceClassOp (X ^ m * Y₁ ^ n - Y₁ ^ n * X ^ m) ∧
      (X ^ m * Y₁ ^ n - Y₁ ^ n * X ^ m).operatorTrace =
        (X ^ m * Y₂ ^ n - Y₂ ^ n * X ^ m).operatorTrace := by
  have h2' : IsTraceClassOp (Y₂ ^ n * X ^ m - X ^ m * Y₂ ^ n) := by simpa [neg_sub] using h2.neg
  obtain ⟨h1', htr'⟩ := comm_pow_trace_eq_of_sub_traceClass_left (m := n) (n := m) hY h2'
  have h1 : IsTraceClassOp (X ^ m * Y₁ ^ n - Y₁ ^ n * X ^ m) := by simpa [neg_sub] using h1'.neg
  refine ⟨h1, ?_⟩
  rw [show (Y₁ ^ n * X ^ m - X ^ m * Y₁ ^ n).operatorTrace =
      -(X ^ m * Y₁ ^ n - Y₁ ^ n * X ^ m).operatorTrace by rw [← neg_sub, operatorTrace_neg h1],
    show (Y₂ ^ n * X ^ m - X ^ m * Y₂ ^ n).operatorTrace =
      -(X ^ m * Y₂ ^ n - Y₂ ^ n * X ^ m).operatorTrace by rw [← neg_sub, operatorTrace_neg h2]]
    at htr'
  exact neg_inj.mp htr'

/-! #### Asymptotic blurred indicators, intermediate profiles, and cone separations -/

private def angStepY (p : ℝ × ℝ) : ℝ :=
  if p = 0 then 0 else quinticStep (4 * unitY p)

private def angStepX (p : ℝ × ℝ) : ℝ :=
  if p = 0 then 0 else quinticStep (2 * unitX p + 1 / 2)

private def fInfFun (p : ℝ × ℝ) : ℝ := angStepY p * angStepX p
private def gInfFun (p : ℝ × ℝ) : ℝ := angStepY p * (1 - angStepX p)
private def a1Fun (p : ℝ × ℝ) : ℝ := if 0 ≤ p.1 ∧ 0 ≤ p.2 then angStepY p else 0
private def b1Fun (p : ℝ × ℝ) : ℝ := if p.1 < 0 ∧ 0 ≤ p.2 then angStepY p else 0
private def c1Fun (p : ℝ × ℝ) : ℝ := 1 - angStepY p
private def hFun (p : ℝ × ℝ) : ℝ := fInfFun p - a1Fun p
private def indAFun (p : ℝ × ℝ) : ℝ := if 0 ≤ p.1 ∧ 0 ≤ p.2 then 1 else 0
private def indBFun (p : ℝ × ℝ) : ℝ := if p.1 < 0 ∧ 0 ≤ p.2 then 1 else 0

private lemma angStepY_mem_Icc (p : ℝ × ℝ) : 0 ≤ angStepY p ∧ angStepY p ≤ 1 := by
  rw [angStepY]; split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨quinticStep_nonneg _, quinticStep_le_one _⟩

private lemma angStepX_mem_Icc (p : ℝ × ℝ) : 0 ≤ angStepX p ∧ angStepX p ≤ 1 := by
  rw [angStepX]; split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨quinticStep_nonneg _, quinticStep_le_one _⟩

private lemma fInfFun_bdd : ∃ M : ℝ, ∀ p, |fInfFun p| ≤ M :=
  ⟨1, fun p ↦ by
    have := angStepY_mem_Icc p; have := angStepX_mem_Icc p
    rw [fInfFun, abs_of_nonneg (by nlinarith)]; nlinarith⟩

private lemma gInfFun_bdd : ∃ M : ℝ, ∀ p, |gInfFun p| ≤ M :=
  ⟨1, fun p ↦ by
    have := angStepY_mem_Icc p; have := angStepX_mem_Icc p
    rw [gInfFun, abs_of_nonneg (by nlinarith)]; nlinarith⟩

private lemma a1Fun_bdd : ∃ M : ℝ, ∀ p, |a1Fun p| ≤ M :=
  ⟨1, fun p ↦ by
    rw [a1Fun]; split_ifs
    · exact abs_le.mpr ⟨by linarith [(angStepY_mem_Icc p).1], (angStepY_mem_Icc p).2⟩
    · norm_num⟩

private lemma b1Fun_bdd : ∃ M : ℝ, ∀ p, |b1Fun p| ≤ M :=
  ⟨1, fun p ↦ by
    rw [b1Fun]; split_ifs
    · exact abs_le.mpr ⟨by linarith [(angStepY_mem_Icc p).1], (angStepY_mem_Icc p).2⟩
    · norm_num⟩

private lemma c1Fun_bdd : ∃ M : ℝ, ∀ p, |c1Fun p| ≤ M :=
  ⟨1, fun p ↦ by
    have := angStepY_mem_Icc p; rw [c1Fun, abs_of_nonneg (by linarith)]; linarith⟩

private lemma hFun_bdd : ∃ M : ℝ, ∀ p, |hFun p| ≤ M := by
  obtain ⟨M₁, h1⟩ := fInfFun_bdd; obtain ⟨M₂, h2⟩ := a1Fun_bdd
  exact ⟨M₁ + M₂, fun p ↦ (abs_sub _ _).trans (add_le_add (h1 p) (h2 p))⟩

private lemma indAFun_bdd : ∃ M : ℝ, ∀ p, |indAFun p| ≤ M :=
  ⟨1, fun p ↦ by rw [indAFun]; split_ifs <;> norm_num⟩

private lemma indBFun_bdd : ∃ M : ℝ, ∀ p, |indBFun p| ≤ M :=
  ⟨1, fun p ↦ by rw [indBFun]; split_ifs <;> norm_num⟩

private lemma diagMulOp_indA_eq {σ : Type*} :
    (diagMulOp indAFun : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) =
      spatialProj standardKitaevPartition.A := by
  refine diagMulOp_indicator standardKitaevPartition.A indAFun_bdd fun p ↦ ?_
  have hmem : p ∈ standardKitaevPartition.A ↔ (0 : ℝ) ≤ p.1 ∧ (0 : ℝ) ≤ p.2 := by
    rw [standardKitaevPartition_A, Set.mem_ofPred_eq]; exact_mod_cast Iff.rfl
  rw [indAFun]; split_ifs with h1 h2 h2 <;> first | rfl | exact absurd (hmem.mpr h1) h2 |
    exact absurd (hmem.mp h2) h1

private lemma diagMulOp_indB_eq {σ : Type*} :
    (diagMulOp indBFun : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) =
      spatialProj standardKitaevPartition.B := by
  refine diagMulOp_indicator standardKitaevPartition.B indBFun_bdd fun p ↦ ?_
  have hmem : p ∈ standardKitaevPartition.B ↔ (p.1 : ℝ) < 0 ∧ (0 : ℝ) ≤ p.2 := by
    rw [standardKitaevPartition_B, Set.mem_ofPred_eq]; exact_mod_cast Iff.rfl
  rw [indBFun]; split_ifs with h1 h2 h2 <;> first | rfl | exact absurd (hmem.mpr h1) h2 |
    exact absurd (hmem.mp h2) h1

private lemma angStepY_eq_zero_of_neg {p : ℝ × ℝ} (hy : p.2 < 0) : angStepY p = 0 := by
  rw [angStepY]; split_ifs
  · rfl
  · have h := div_nonpos_of_nonpos_of_nonneg hy.le (Real.sqrt_nonneg (p.1 ^ 2 + p.2 ^ 2))
    exact quinticStep_of_le_zero (by change 4 * (p.2 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) ≤ 0; linarith)

private lemma a1Fun_add_b1Fun (p : ℝ × ℝ) : a1Fun p + b1Fun p = angStepY p := by
  rw [a1Fun, b1Fun]
  rcases lt_or_ge p.2 0 with hy | hy
  · rw [ite_eq_right_iff.mpr (fun h ↦ by linarith [h.2]),
      ite_eq_right_iff.mpr (fun h ↦ by linarith [h.2]), add_zero, angStepY_eq_zero_of_neg hy]
  · rcases lt_or_ge p.1 0 with hx | hx
    · rw [ite_eq_right_iff.mpr (fun h ↦ by linarith [h.1]),
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hx, hy⟩ h), zero_add]
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hx, hy⟩ h),
        ite_eq_right_iff.mpr (fun h ↦ by linarith [h.1]), add_zero]

private lemma fInfFun_add_gInfFun (p : ℝ × ℝ) : fInfFun p + gInfFun p = angStepY p := by
  rw [fInfFun, gInfFun]; ring

private lemma sep_wedgeAC_B :
    ∀ a ∈ ({p : ℤ × ℤ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 3 * p.2 ≤ p.1} : Set (ℤ × ℤ)),
    ∀ b ∈ standardKitaevPartition.B,
      (1 / 2 : ℝ) * (latNorm a + latNorm b) ≤ latDist a b := by
  rw [standardKitaevPartition_B]
  rintro ⟨ax, ay⟩ ⟨hax, hay, hcone⟩ ⟨bx, by_⟩ ⟨hbx, hby⟩
  have hax' : (0 : ℝ) ≤ ax := by exact_mod_cast hax
  have hay' : (0 : ℝ) ≤ ay := by exact_mod_cast hay
  have hcone' : 3 * (ay : ℝ) ≤ ax := by exact_mod_cast hcone
  have hbx' : (bx : ℝ) < 0 := by exact_mod_cast hbx
  have hby' : (0 : ℝ) ≤ by_ := by exact_mod_cast hby
  simp only [latNorm_def, latDist_def]
  rw [abs_of_nonneg hax', abs_of_nonneg hay', abs_of_neg hbx', abs_of_nonneg hby',
    abs_of_pos (by linarith : (0 : ℝ) < ax - bx)]
  have habs : (by_ : ℝ) - ay ≤ |(ay : ℝ) - by_| := by rw [abs_sub_comm]; exact le_abs_self _
  linarith

private lemma sep_wedgeBC_A :
    ∀ a ∈ ({p : ℤ × ℤ | p.1 < 0 ∧ 0 ≤ p.2 ∧ 3 * p.2 ≤ -p.1} : Set (ℤ × ℤ)),
    ∀ b ∈ standardKitaevPartition.A,
      (1 / 2 : ℝ) * (latNorm a + latNorm b) ≤ latDist a b := by
  rw [standardKitaevPartition_A]
  rintro ⟨ax, ay⟩ ⟨hax, hay, hcone⟩ ⟨bx, by_⟩ ⟨hbx, hby⟩
  have hax' : (ax : ℝ) < 0 := by exact_mod_cast hax
  have hay' : (0 : ℝ) ≤ ay := by exact_mod_cast hay
  have hcone' : 3 * (ay : ℝ) ≤ -(ax : ℝ) := by exact_mod_cast hcone
  have hbx' : (0 : ℝ) ≤ bx := by exact_mod_cast hbx
  have hby' : (0 : ℝ) ≤ by_ := by exact_mod_cast hby
  simp only [latNorm_def, latDist_def]
  rw [abs_of_neg hax', abs_of_nonneg hay', abs_of_nonneg hbx', abs_of_nonneg hby',
    abs_of_neg (by linarith : (ax : ℝ) - bx < 0)]
  have habs : (by_ : ℝ) - ay ≤ |(ay : ℝ) - by_| := by rw [abs_sub_comm]; exact le_abs_self _
  linarith

private lemma sep_wedgeAB_C :
    ∀ a ∈ ({p : ℤ × ℤ | 0 ≤ p.2 ∧ 3 * |p.1| ≤ p.2} : Set (ℤ × ℤ)),
    ∀ c ∈ ({q : ℤ × ℤ | q.2 ≤ 0 ∨ 3 * q.2 ≤ |q.1|} : Set (ℤ × ℤ)),
      (1 / 2 : ℝ) * (latNorm a + latNorm c) ≤ latDist a c := by
  rintro ⟨ax, ay⟩ ⟨hay, hconeA⟩ ⟨cx, cy⟩ hc
  have hay' : (0 : ℝ) ≤ ay := by exact_mod_cast hay
  have hconeA' : 3 * |(ax : ℝ)| ≤ ay := by exact_mod_cast hconeA
  simp only [latNorm_def, latDist_def]
  rw [abs_of_nonneg hay']
  have htri : |(cx : ℝ)| - |(ax : ℝ)| ≤ |(ax : ℝ) - cx| := by
    have := abs_sub_abs_le_abs_sub (cx : ℝ) (ax : ℝ); rw [abs_sub_comm] at this; exact this
  rcases le_or_gt (cy : ℝ) 0 with hcy' | hcy'
  · rw [abs_of_nonpos hcy', abs_of_nonneg (by linarith : (0 : ℝ) ≤ ay - cy)]
    linarith [abs_nonneg (ax : ℝ), abs_nonneg ((ax : ℝ) - cx)]
  · have hconeC' : 3 * (cy : ℝ) ≤ |(cx : ℝ)| := by
      rcases hc with hcy | hconeC
      · exact absurd (by exact_mod_cast hcy : (cy : ℝ) ≤ 0) (not_le.mpr hcy')
      · exact_mod_cast hconeC
    rw [abs_of_pos hcy']
    have h2 : (ay : ℝ) - cy ≤ |(ay : ℝ) - cy| := le_abs_self _
    linarith

private lemma cone_of_four_mul_lt_rad {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hlt : 4 * v < Real.sqrt (u ^ 2 + v ^ 2)) : 3 * v ≤ u := by
  have hsq : (4 * v) ^ 2 < u ^ 2 + v ^ 2 := by
    have h1 := mul_self_lt_mul_self (by positivity) hlt
    rw [Real.mul_self_sqrt (by positivity)] at h1; linarith
  have h9 : (3 * v) ^ 2 ≤ u ^ 2 := by nlinarith
  nlinarith

private lemma supp_a1_sub_indA (p : ℤ × ℤ)
    (h : a1Fun ((p.1 : ℝ), (p.2 : ℝ)) - indAFun ((p.1 : ℝ), (p.2 : ℝ)) ≠ 0) :
    p ∈ ({q : ℤ × ℤ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ 3 * q.2 ≤ q.1} : Set (ℤ × ℤ)) := by
  change 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 3 * p.2 ≤ p.1
  by_cases hA : (0 : ℝ) ≤ p.1 ∧ (0 : ℝ) ≤ p.2
  · refine ⟨by exact_mod_cast hA.1, by exact_mod_cast hA.2, ?_⟩
    by_cases hp0 : ((p.1 : ℝ), (p.2 : ℝ)) = 0
    · have hp1 : (p.1 : ℝ) = 0 := congr_arg Prod.fst hp0
      have hp2 : (p.2 : ℝ) = 0 := congr_arg Prod.snd hp0
      have : p.1 = 0 := by exact_mod_cast hp1
      have : p.2 = 0 := by exact_mod_cast hp2
      omega
    · have hne1 : angStepY ((p.1 : ℝ), (p.2 : ℝ)) ≠ 1 := fun heq ↦ h (by
        rw [a1Fun, indAFun, ite_eq_left_iff.mpr fun h1 ↦ absurd hA h1,
          ite_eq_left_iff.mpr fun h1 ↦ absurd hA h1, heq, sub_self])
      rw [angStepY, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hp0] at hne1
      have hlt : 4 * unitY ((p.1 : ℝ), (p.2 : ℝ)) < 1 := by
        by_contra hge; exact hne1 (quinticStep_of_one_le (not_lt.mp hge))
      rw [unitY, mul_div_assoc', div_lt_one (rad_pos_of_ne_zero hp0)] at hlt
      exact_mod_cast cone_of_four_mul_lt_rad hA.1 hA.2 hlt
  · exfalso; apply h
    rw [a1Fun, indAFun, ite_eq_right_iff.mpr fun h1 ↦ absurd h1 hA,
      ite_eq_right_iff.mpr fun h1 ↦ absurd h1 hA, sub_self]

private lemma supp_b1_sub_indB (p : ℤ × ℤ)
    (h : b1Fun ((p.1 : ℝ), (p.2 : ℝ)) - indBFun ((p.1 : ℝ), (p.2 : ℝ)) ≠ 0) :
    p ∈ ({q : ℤ × ℤ | q.1 < 0 ∧ 0 ≤ q.2 ∧ 3 * q.2 ≤ -q.1} : Set (ℤ × ℤ)) := by
  change p.1 < 0 ∧ 0 ≤ p.2 ∧ 3 * p.2 ≤ -p.1
  by_cases hB : (p.1 : ℝ) < 0 ∧ (0 : ℝ) ≤ p.2
  · refine ⟨by exact_mod_cast hB.1, by exact_mod_cast hB.2, ?_⟩
    have hp0 : ((p.1 : ℝ), (p.2 : ℝ)) ≠ 0 := fun h0 ↦ by
      have : (p.1 : ℝ) = 0 := congr_arg Prod.fst h0; linarith [hB.1]
    have hne1 : angStepY ((p.1 : ℝ), (p.2 : ℝ)) ≠ 1 := fun heq ↦ h (by
      rw [b1Fun, indBFun, ite_eq_left_iff.mpr fun h1 ↦ absurd hB h1,
        ite_eq_left_iff.mpr fun h1 ↦ absurd hB h1, heq, sub_self])
    rw [angStepY, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hp0] at hne1
    have hlt : 4 * unitY ((p.1 : ℝ), (p.2 : ℝ)) < 1 := by
      by_contra hge; exact hne1 (quinticStep_of_one_le (not_lt.mp hge))
    rw [unitY, mul_div_assoc', div_lt_one (rad_pos_of_ne_zero hp0)] at hlt
    have hlt' : 4 * (p.2 : ℝ) < Real.sqrt ((-(p.1 : ℝ)) ^ 2 + (p.2 : ℝ) ^ 2) := by
      simpa [rad] using hlt
    exact_mod_cast cone_of_four_mul_lt_rad (by linarith [hB.1]) hB.2 hlt'
  · exfalso; apply h
    rw [b1Fun, indBFun, ite_eq_right_iff.mpr fun h1 ↦ absurd h1 hB,
      ite_eq_right_iff.mpr fun h1 ↦ absurd h1 hB, sub_self]

private lemma supp_hFun (p : ℤ × ℤ) (h : hFun ((p.1 : ℝ), (p.2 : ℝ)) ≠ 0) :
    p ∈ ({q : ℤ × ℤ | 0 ≤ q.2 ∧ 3 * |q.1| ≤ q.2} : Set (ℤ × ℤ)) := by
  change 0 ≤ p.2 ∧ 3 * |p.1| ≤ p.2
  have hp0 : ((p.1 : ℝ), (p.2 : ℝ)) ≠ 0 := fun h0 ↦
    h (by simp [hFun, fInfFun, a1Fun, angStepY, h0])
  have hy_nonneg : (0 : ℝ) ≤ p.2 := by
    by_contra hy; push Not at hy; apply h
    rw [hFun, fInfFun, a1Fun, angStepY_eq_zero_of_neg hy, zero_mul,
      ite_eq_right_iff.mpr fun hA ↦ by linarith [hA.2], sub_zero]
  refine ⟨by exact_mod_cast hy_nonneg, ?_⟩
  have hr : 0 < rad ((p.1 : ℝ), (p.2 : ℝ)) := rad_pos_of_ne_zero hp0
  have hux_lt : 4 * |(p.1 : ℝ)| < rad ((p.1 : ℝ), (p.2 : ℝ)) := by
    by_contra hge; push Not at hge; apply h
    rcases le_or_gt (0 : ℝ) p.1 with hx | hx
    · rw [abs_of_nonneg hx] at hge
      have h1 : quinticStep (2 * unitX ((p.1 : ℝ), (p.2 : ℝ)) + 1 / 2) = 1 :=
        quinticStep_of_one_le (by
          have : 1 / 4 ≤ unitX ((p.1 : ℝ), (p.2 : ℝ)) := by rw [unitX, le_div_iff₀ hr]; linarith
          linarith)
      rw [hFun, fInfFun, a1Fun, angStepX, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hp0,
        h1, mul_one, ite_eq_left_iff.mpr fun hA ↦ absurd ⟨hx, hy_nonneg⟩ hA, sub_self]
    · rw [abs_of_neg hx] at hge
      have h0 : quinticStep (2 * unitX ((p.1 : ℝ), (p.2 : ℝ)) + 1 / 2) = 0 :=
        quinticStep_of_le_zero (by
          have : unitX ((p.1 : ℝ), (p.2 : ℝ)) ≤ -1 / 4 := by rw [unitX, div_le_iff₀ hr]; linarith
          linarith)
      rw [hFun, fInfFun, a1Fun, angStepX, ite_eq_right_iff.mpr fun h0' ↦ absurd h0' hp0,
        h0, mul_zero, ite_eq_right_iff.mpr fun hA ↦ by linarith [hA.1], sub_self]
  have hlt' : 4 * |(p.1 : ℝ)| < Real.sqrt ((p.2 : ℝ) ^ 2 + |(p.1 : ℝ)| ^ 2) := by
    rw [rad] at hux_lt; dsimp only at hux_lt
    rw [← sq_abs (p.1 : ℝ), add_comm] at hux_lt; exact hux_lt
  exact_mod_cast cone_of_four_mul_lt_rad hy_nonneg (abs_nonneg _) hlt'

private lemma supp_c1Fun (p : ℤ × ℤ) (h : c1Fun ((p.1 : ℝ), (p.2 : ℝ)) ≠ 0) :
    p ∈ ({q : ℤ × ℤ | q.2 ≤ 0 ∨ 3 * q.2 ≤ |q.1|} : Set (ℤ × ℤ)) := by
  change p.2 ≤ 0 ∨ 3 * p.2 ≤ |p.1|
  rcases le_or_gt p.2 0 with hy | hy
  · exact Or.inl hy
  · right
    have hy' : (0 : ℝ) < p.2 := by exact_mod_cast hy
    have hp0 : ((p.1 : ℝ), (p.2 : ℝ)) ≠ 0 := fun h0 ↦ by
      have : (p.2 : ℝ) = 0 := congr_arg Prod.snd h0; linarith
    have hne1 : angStepY ((p.1 : ℝ), (p.2 : ℝ)) ≠ 1 := fun heq ↦ h (by rw [c1Fun, heq, sub_self])
    rw [angStepY, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hp0] at hne1
    have hlt : 4 * unitY ((p.1 : ℝ), (p.2 : ℝ)) < 1 := by
      by_contra hge; exact hne1 (quinticStep_of_one_le (not_lt.mp hge))
    rw [unitY, mul_div_assoc', div_lt_one (rad_pos_of_ne_zero hp0)] at hlt
    have hlt' : 4 * (p.2 : ℝ) < Real.sqrt (|(p.1 : ℝ)| ^ 2 + (p.2 : ℝ) ^ 2) := by
      rw [rad] at hlt; dsimp only at hlt; rw [← sq_abs (p.1 : ℝ)] at hlt; exact hlt
    exact_mod_cast cone_of_four_mul_lt_rad (abs_nonneg _) hy'.le hlt'

/-! #### Step 1: Finite disk cutoff `(fL, gL) ↔ (fInf, gInf)` -/

private lemma finite_disk_lattice (R : ℝ) :
    {p : ℤ × ℤ | rad ((p.1 : ℝ), (p.2 : ℝ)) < R}.Finite := by
  let N : ℤ := ⌈max R 0⌉ + 1
  refine ((Set.finite_Icc (-N) N).prod (Set.finite_Icc (-N) N)).subset fun p hp ↦ ?_
  have hN : R ≤ (N : ℝ) := by
    dsimp only [N]; push_cast; linarith [Int.le_ceil (max R 0), le_max_left R 0]
  have hlt : rad ((p.1 : ℝ), (p.2 : ℝ)) < R := Set.mem_ofPred_eq.mp hp
  have hx : |(p.1 : ℝ)| ≤ N := by
    have h1 : |(p.1 : ℝ)| ≤ rad ((p.1 : ℝ), (p.2 : ℝ)) := by
      rw [← Real.sqrt_sq_eq_abs, rad]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (p.2 : ℝ)])
    linarith
  have hy : |(p.2 : ℝ)| ≤ N := by
    have h1 : |(p.2 : ℝ)| ≤ rad ((p.1 : ℝ), (p.2 : ℝ)) := by
      rw [← Real.sqrt_sq_eq_abs, rad]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (p.1 : ℝ)])
    linarith
  rw [abs_le] at hx hy
  exact ⟨⟨by exact_mod_cast hx.1, by exact_mod_cast hx.2⟩,
    ⟨by exact_mod_cast hy.1, by exact_mod_cast hy.2⟩⟩

private lemma rescale_blurredRaw_eq_outside {φ : ℝ → ℝ} {L : ℝ} (hL : 0 < L) {p : ℝ × ℝ}
    (hge : 2 * L ≤ rad p) :
    blurredRaw φ (p.1 / L, p.2 / L) = angStepY p * φ (unitX p) := by
  have hr : 0 < rad p := lt_of_lt_of_le (by positivity) hge
  have hp0 : p ≠ 0 := fun h0 ↦ by rw [h0, rad] at hr; simp at hr
  have hpL0 : (p.1 / L, p.2 / L) ≠ 0 := fun h0 ↦ hp0 (Prod.ext
    ((div_eq_zero_iff.mp (congr_arg Prod.fst h0)).resolve_right hL.ne')
    ((div_eq_zero_iff.mp (congr_arg Prod.snd h0)).resolve_right hL.ne'))
  have hradL : rad (p.1 / L, p.2 / L) = rad p / L := by
    rw [rad, rad, div_pow, div_pow, ← add_div, Real.sqrt_div (by positivity), Real.sqrt_sq hL.le]
  have hrc : radialCutoff (p.1 / L, p.2 / L) = 1 := by
    rw [radialCutoff, hradL]
    refine quinticStep_of_one_le ?_
    have : 2 ≤ rad p / L := (le_div_iff₀ hL).mpr hge
    linarith
  have hux : unitX (p.1 / L, p.2 / L) = unitX p := by
    rw [unitX, unitX, hradL, div_div_div_cancel_right₀ hL.ne']
  have huy : unitY (p.1 / L, p.2 / L) = unitY p := by
    rw [unitY, unitY, hradL, div_div_div_cancel_right₀ hL.ne']
  rw [blurredRaw, angStepY, ite_eq_right_iff.mpr fun h ↦ absurd h hpL0,
    ite_eq_right_iff.mpr fun h ↦ absurd h hp0, hrc, hux, huy, one_mul]

private lemma rescale_blurredF_sub_fInf_finite_supp {L : ℝ} (hL : 0 < L) :
    {p : ℤ × ℤ | (blurredIndicatorF.rescale hL).toFun ((p.1 : ℝ), (p.2 : ℝ)) -
      fInfFun ((p.1 : ℝ), (p.2 : ℝ)) ≠ 0}.Finite := by
  refine (finite_disk_lattice (2 * L)).subset fun p hp ↦ ?_
  change rad ((p.1 : ℝ), (p.2 : ℝ)) < 2 * L
  by_contra hge; push Not at hge; apply hp
  have hp0 : ((p.1 : ℝ), (p.2 : ℝ)) ≠ 0 := fun h0 ↦ by
    have : 0 < rad ((p.1 : ℝ), (p.2 : ℝ)) := lt_of_lt_of_le (by positivity) hge
    rw [h0, rad] at this; simp at this
  rw [SlowVaryingFn.rescale_apply]
  change blurredRaw stepX ((p.1 : ℝ) / L, (p.2 : ℝ) / L) - fInfFun ((p.1 : ℝ), (p.2 : ℝ)) = 0
  rw [rescale_blurredRaw_eq_outside hL hge, fInfFun, angStepX,
    ite_eq_right_iff.mpr fun h ↦ absurd h hp0, stepX, sub_self]

private lemma rescale_blurredG_sub_gInf_finite_supp {L : ℝ} (hL : 0 < L) :
    {p : ℤ × ℤ | (blurredIndicatorG.rescale hL).toFun ((p.1 : ℝ), (p.2 : ℝ)) -
      gInfFun ((p.1 : ℝ), (p.2 : ℝ)) ≠ 0}.Finite := by
  refine (finite_disk_lattice (2 * L)).subset fun p hp ↦ ?_
  change rad ((p.1 : ℝ), (p.2 : ℝ)) < 2 * L
  by_contra hge; push Not at hge; apply hp
  have hp0 : ((p.1 : ℝ), (p.2 : ℝ)) ≠ 0 := fun h0 ↦ by
    have : 0 < rad ((p.1 : ℝ), (p.2 : ℝ)) := lt_of_lt_of_le (by positivity) hge
    rw [h0, rad] at this; simp at this
  rw [SlowVaryingFn.rescale_apply]
  change blurredRaw (fun u ↦ 1 - stepX u) ((p.1 : ℝ) / L, (p.2 : ℝ) / L) -
    gInfFun ((p.1 : ℝ), (p.2 : ℝ)) = 0
  rw [rescale_blurredRaw_eq_outside hL hge, gInfFun, angStepX,
    ite_eq_right_iff.mpr fun h ↦ absurd h hp0, stepX, sub_self]

/-! #### Step 2: Blurring the $A$–$C$ and $B$–$C$ edges -/

private lemma step2_comm_pow_replace_left {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    {f₁ f₂ g : ℝ × ℝ → ℝ}
    (hf₁ : ∃ M, ∀ p, |f₁ p| ≤ M) (hf₂ : ∃ M, ∀ p, |f₂ p| ≤ M) (hg : ∃ M, ∀ p, |g p| ≤ M)
    {U V : Set (ℤ × ℤ)} {c : ℝ} (hc : 0 < c)
    (hU : ∀ p : ℤ × ℤ, f₁ ((p.1 : ℝ), (p.2 : ℝ)) - f₂ ((p.1 : ℝ), (p.2 : ℝ)) ≠ 0 → p ∈ U)
    (hV : ∀ p : ℤ × ℤ, g ((p.1 : ℝ), (p.2 : ℝ)) ≠ 0 → p ∈ V)
    (hsep : ∀ a ∈ U, ∀ b ∈ V, c * (latNorm a + latNorm b) ≤ latDist a b)
    {m n : ℕ} (hn : 1 ≤ n)
    (h2 : IsTraceClassOp ((P.op * diagMulOp f₂ * P.op) ^ m * (P.op * diagMulOp g * P.op) ^ n -
      (P.op * diagMulOp g * P.op) ^ n * (P.op * diagMulOp f₂ * P.op) ^ m)) :
    let X₁ := P.op * diagMulOp f₁ * P.op
    let X₂ := P.op * diagMulOp f₂ * P.op
    let Y := P.op * diagMulOp g * P.op
    IsTraceClassOp (X₁ ^ m * Y ^ n - Y ^ n * X₁ ^ m) ∧
      (X₁ ^ m * Y ^ n - Y ^ n * X₁ ^ m).operatorTrace =
        (X₂ ^ m * Y ^ n - Y ^ n * X₂ ^ m).operatorTrace := by
  intro X₁ X₂ Y
  have hP := hasExpDecay_gappedProjector P
  have hX₁ : HasExpDecay X₁ := (hP.mul (hasExpDecay_diagMulOp hf₁)).mul hP
  have hX₂ : HasExpDecay X₂ := (hP.mul (hasExpDecay_diagMulOp hf₂)).mul hP
  have hY : HasExpDecay Y := (hP.mul (hasExpDecay_diagMulOp hg)).mul hP
  have hsub_bdd : ∃ M : ℝ, ∀ p, |f₁ p - f₂ p| ≤ M := by
    obtain ⟨M₁, hM₁⟩ := hf₁; obtain ⟨M₂, hM₂⟩ := hf₂
    exact ⟨M₁ + M₂, fun p ↦ (abs_sub _ _).trans (add_le_add (hM₁ p) (hM₂ p))⟩
  have hXsub : X₁ - X₂ = P.op * diagMulOp (fun p ↦ f₁ p - f₂ p) * P.op := by
    dsimp only [X₁, X₂]; rw [diagMulOp_sub hf₁ hf₂, mul_sub, sub_mul]
  have hYpow : Y ^ n = P.op * diagMulOp g * (P.op * Y ^ (n - 1)) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    dsimp only [Y]; simp only [mul_assoc]
  let term : ℕ → SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ := fun k ↦
    (X₁ ^ k * P.op * diagMulOp (fun p ↦ f₁ p - f₂ p) * (P.op * X₂ ^ (m - 1 - k))) * Y ^ n -
      Y ^ n * (X₁ ^ k * P.op * diagMulOp (fun p ↦ f₁ p - f₂ p) * (P.op * X₂ ^ (m - 1 - k)))
  have hdiff : (X₁ ^ m * Y ^ n - Y ^ n * X₁ ^ m) - (X₂ ^ m * Y ^ n - Y ^ n * X₂ ^ m) =
      ∑ k ∈ Finset.range m, term k := by
    have h1 : (X₁ ^ m * Y ^ n - Y ^ n * X₁ ^ m) - (X₂ ^ m * Y ^ n - Y ^ n * X₂ ^ m) =
        (X₁ ^ m - X₂ ^ m) * Y ^ n - Y ^ n * (X₁ ^ m - X₂ ^ m) := by
      simp only [sub_mul, mul_sub]; abel
    rw [h1, pow_sub_pow_eq_sum X₁ X₂ m, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [term]; rw [hXsub]; simp only [mul_assoc]
  have hterm : ∀ k ∈ Finset.range m, IsTraceClassOp (term k) ∧ (term k).operatorTrace = 0 := by
    intro k _
    dsimp only [term]; rw [hYpow]
    exact comm_diagMulOp_sep_traceClass_and_zero hsub_bdd hg hc hU hV hsep
      ((hX₁.pow k).mul hP) (hP.mul (hX₂.pow _)) hP (hP.mul (hY.pow _))
  have hdiff_tc : IsTraceClassOp
      ((X₁ ^ m * Y ^ n - Y ^ n * X₁ ^ m) - (X₂ ^ m * Y ^ n - Y ^ n * X₂ ^ m)) :=
    hdiff ▸ isTraceClassOp_sum _ _ fun k hk ↦ (hterm k hk).1
  change IsTraceClassOp (X₂ ^ m * Y ^ n - Y ^ n * X₂ ^ m) at h2
  have h1_tc : IsTraceClassOp (X₁ ^ m * Y ^ n - Y ^ n * X₁ ^ m) := by
    simpa [add_sub_cancel] using h2.add hdiff_tc
  refine ⟨h1_tc, ?_⟩
  have htr : ((X₁ ^ m * Y ^ n - Y ^ n * X₁ ^ m) -
      (X₂ ^ m * Y ^ n - Y ^ n * X₂ ^ m)).operatorTrace = 0 := by
    rw [hdiff, operatorTrace_sum _ _ fun k hk ↦ (hterm k hk).1]
    exact Finset.sum_eq_zero fun k hk ↦ (hterm k hk).2
  rw [operatorTrace_sub h1_tc h2] at htr
  exact sub_eq_zero.mp htr

/-! #### Step 3: Blurring the $A$–$B$ edge while preserving $f + g = 1 - C_1$ -/

private lemma proj_sub_eq_of_partition {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    {f g c : ℝ × ℝ → ℝ} (hf : ∃ M, ∀ p, |f p| ≤ M) (hg : ∃ M, ∀ p, |g p| ≤ M)
    (hc : ∃ M, ∀ p, |c p| ≤ M) (hsum : ∀ p, f p + g p + c p = 1) :
    (P.op - P.op * diagMulOp f * P.op) - P.op * diagMulOp c * P.op =
      P.op * diagMulOp g * P.op := by
  have hfg : ∃ M : ℝ, ∀ p, |f p + g p| ≤ M := by
    obtain ⟨M₁, h1⟩ := hf; obtain ⟨M₂, h2⟩ := hg
    exact ⟨M₁ + M₂, fun p ↦ (abs_add_le _ _).trans (add_le_add (h1 p) (h2 p))⟩
  have h1 : (diagMulOp f : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) +
      diagMulOp g + diagMulOp c = 1 := by
    rw [← diagMulOp_add hf hg, ← diagMulOp_add hfg hc,
      show (fun p ↦ f p + g p + c p) = fun _ ↦ (1 : ℝ) from funext hsum,
      diagMulOp_const, Complex.ofReal_one, one_smul]
  have hPsum : P.op * diagMulOp f * P.op + P.op * diagMulOp g * P.op +
      P.op * diagMulOp c * P.op = P.op := by
    calc P.op * diagMulOp f * P.op + P.op * diagMulOp g * P.op + P.op * diagMulOp c * P.op
        = P.op * (diagMulOp f + diagMulOp g + diagMulOp c) * P.op := by
            simp only [mul_add, add_mul]
      _ = P.op * 1 * P.op := by rw [h1]
      _ = P.op := by rw [mul_one, P.isIdempotent]
  have hsub : (P.op - P.op * diagMulOp f * P.op) - P.op * diagMulOp c * P.op -
      P.op * diagMulOp g * P.op = P.op - (P.op * diagMulOp f * P.op + P.op * diagMulOp g * P.op +
      P.op * diagMulOp c * P.op) := by abel
  exact sub_eq_zero.mp (hsub.trans (sub_eq_zero.mpr hPsum.symm))

private lemma comm_pow_eq_neg_sum_of_sub {R : Type*} [Ring R] {X Y S C : R}
    (hY : S - C = Y) (hcomm : Commute X S) (m n : ℕ) :
    X ^ m * Y ^ n - Y ^ n * X ^ m =
      -(∑ j ∈ Finset.range n,
        (X ^ m * (Y ^ j * C * S ^ (n - 1 - j)) - (Y ^ j * C * S ^ (n - 1 - j)) * X ^ m)) := by
  have hneg : ∀ a b : R, -a - -b = -(a - b) := fun _ _ ↦ by abel
  have hYpow : Y ^ n - S ^ n = -(∑ j ∈ Finset.range n, Y ^ j * C * S ^ (n - 1 - j)) := by
    rw [pow_sub_pow_eq_sum Y S n, show Y - S = -C by rw [← hY]; abel, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by simp only [mul_neg, neg_mul]
  have hXS : X ^ m * S ^ n - S ^ n * X ^ m = 0 :=
    sub_eq_zero.mpr ((hcomm.pow_left m).pow_right n)
  have h1 : X ^ m * Y ^ n - Y ^ n * X ^ m =
      X ^ m * (Y ^ n - S ^ n) - (Y ^ n - S ^ n) * X ^ m := by
    have : X ^ m * Y ^ n - Y ^ n * X ^ m -
        (X ^ m * (Y ^ n - S ^ n) - (Y ^ n - S ^ n) * X ^ m) =
        X ^ m * S ^ n - S ^ n * X ^ m := by
      simp only [mul_sub, sub_mul]; abel
    exact sub_eq_zero.mp (this.trans hXS)
  rw [h1, hYpow, mul_neg, neg_mul, hneg, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib]

private lemma step3_blur_AB_edge {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    {m n : ℕ} (h0 : IsTraceClassOp ((P.op * diagMulOp a1Fun * P.op) ^ m *
      (P.op * diagMulOp b1Fun * P.op) ^ n -
      (P.op * diagMulOp b1Fun * P.op) ^ n * (P.op * diagMulOp a1Fun * P.op) ^ m)) :
    let X₁ := P.op * diagMulOp fInfFun * P.op
    let Y₁ := P.op * diagMulOp gInfFun * P.op
    let X₀ := P.op * diagMulOp a1Fun * P.op
    let Y₀ := P.op * diagMulOp b1Fun * P.op
    IsTraceClassOp (X₁ ^ m * Y₁ ^ n - Y₁ ^ n * X₁ ^ m) ∧
      (X₁ ^ m * Y₁ ^ n - Y₁ ^ n * X₁ ^ m).operatorTrace =
        (X₀ ^ m * Y₀ ^ n - Y₀ ^ n * X₀ ^ m).operatorTrace := by
  intro X₁ Y₁ X₀ Y₀
  change IsTraceClassOp (X₀ ^ m * Y₀ ^ n - Y₀ ^ n * X₀ ^ m) at h0
  let C := P.op * diagMulOp c1Fun * P.op
  let H := P.op * diagMulOp hFun * P.op
  let S₁ := P.op - X₁
  let S₀ := P.op - X₀
  have hP := hasExpDecay_gappedProjector P
  have hX₁ : HasExpDecay X₁ := (hP.mul (hasExpDecay_diagMulOp fInfFun_bdd)).mul hP
  have hY₁ : HasExpDecay Y₁ := (hP.mul (hasExpDecay_diagMulOp gInfFun_bdd)).mul hP
  have hX₀ : HasExpDecay X₀ := (hP.mul (hasExpDecay_diagMulOp a1Fun_bdd)).mul hP
  have hY₀ : HasExpDecay Y₀ := (hP.mul (hasExpDecay_diagMulOp b1Fun_bdd)).mul hP
  have hS₁ : HasExpDecay S₁ := hP.sub hX₁
  have hS₀ : HasExpDecay S₀ := hP.sub hX₀
  have hX_sub : X₁ - X₀ = H := by
    have hh : hFun = fun p ↦ fInfFun p - a1Fun p := rfl
    dsimp only [X₁, X₀, H]; rw [hh, diagMulOp_sub fInfFun_bdd a1Fun_bdd, mul_sub, sub_mul]
  have hS₁_sub_C : S₁ - C = Y₁ :=
    proj_sub_eq_of_partition P fInfFun_bdd gInfFun_bdd c1Fun_bdd fun p ↦ by
      rw [fInfFun_add_gInfFun, c1Fun]; ring
  have hS₀_sub_C : S₀ - C = Y₀ :=
    proj_sub_eq_of_partition P a1Fun_bdd b1Fun_bdd c1Fun_bdd fun p ↦ by
      rw [a1Fun_add_b1Fun, c1Fun]; ring
  have hS_sub : S₁ - S₀ = -H := by dsimp only [S₁, S₀]; rw [← hX_sub]; abel
  have hY_sub : Y₁ - Y₀ = -H := by rw [← hS₁_sub_C, ← hS₀_sub_C, ← hS_sub]; abel
  have hcomm_proj : ∀ D : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ,
      Commute (P.op * D * P.op) (P.op - P.op * D * P.op) := fun D ↦ by
    have hPX : P.op * (P.op * D * P.op) = P.op * D * P.op := by
      rw [← mul_assoc, ← mul_assoc, P.isIdempotent]
    have hXP : P.op * D * P.op * P.op = P.op * D * P.op := by rw [mul_assoc, P.isIdempotent]
    dsimp only [Commute, SemiconjBy]; rw [mul_sub, sub_mul, hXP, hPX]
  let Z₁ : ℕ → SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ :=
    fun j ↦ Y₁ ^ j * C * S₁ ^ (n - 1 - j)
  let Z₀ : ℕ → SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ :=
    fun j ↦ Y₀ ^ j * C * S₀ ^ (n - 1 - j)
  have hcomm₁ := comm_pow_eq_neg_sum_of_sub hS₁_sub_C (hcomm_proj (diagMulOp fInfFun)) m n
  have hcomm₀ := comm_pow_eq_neg_sum_of_sub hS₀_sub_C (hcomm_proj (diagMulOp a1Fun)) m n
  have hZ_diff_tc : ∀ j : ℕ, IsTraceClassOp (Z₁ j - Z₀ j) := by
    intro j
    have hsplit : Z₁ j - Z₀ j =
        (Y₁ ^ j - Y₀ ^ j) * C * S₁ ^ (n - 1 - j) +
        Y₀ ^ j * C * (S₁ ^ (n - 1 - j) - S₀ ^ (n - 1 - j)) := by
      dsimp only [Z₁, Z₀]; simp only [sub_mul, mul_sub]; abel
    rw [hsplit]
    have hA : IsTraceClassOp ((Y₁ ^ j - Y₀ ^ j) * C * S₁ ^ (n - 1 - j)) := by
      rw [pow_sub_pow_eq_sum Y₁ Y₀ j, hY_sub, Finset.sum_mul, Finset.sum_mul]
      refine isTraceClassOp_sum _ _ fun k _ ↦ ?_
      have heq : Y₁ ^ k * (-H) * Y₀ ^ (j - 1 - k) * C * S₁ ^ (n - 1 - j) =
          -(Y₁ ^ k * P.op * (diagMulOp hFun * (P.op * Y₀ ^ (j - 1 - k) * P.op) *
            diagMulOp c1Fun) * (P.op * S₁ ^ (n - 1 - j))) := by
        dsimp only [H, C]; simp only [mul_neg, neg_mul, mul_assoc]
      rw [heq]
      exact (((isTraceClassOp_diagMulOp_expDecay_sep hFun_bdd c1Fun_bdd (by norm_num)
        supp_hFun supp_c1Fun sep_wedgeAB_C ((hP.mul (hY₀.pow _)).mul hP)).mul_left _).mul_right
        _).neg
    have hB : IsTraceClassOp (Y₀ ^ j * C * (S₁ ^ (n - 1 - j) - S₀ ^ (n - 1 - j))) := by
      rw [pow_sub_pow_eq_sum S₁ S₀ (n - 1 - j), hS_sub, Finset.mul_sum]
      refine isTraceClassOp_sum _ _ fun k _ ↦ ?_
      have hsep_symm : ∀ c ∈ ({q : ℤ × ℤ | q.2 ≤ 0 ∨ 3 * q.2 ≤ |q.1|} : Set (ℤ × ℤ)),
          ∀ a ∈ ({q : ℤ × ℤ | 0 ≤ q.2 ∧ 3 * |q.1| ≤ q.2} : Set (ℤ × ℤ)),
          (1 / 2 : ℝ) * (latNorm c + latNorm a) ≤ latDist c a := fun c hc a ha ↦ by
        rw [add_comm, latDist_comm]; exact sep_wedgeAB_C a ha c hc
      have heq : Y₀ ^ j * C * (S₁ ^ k * (-H) * S₀ ^ (n - 1 - j - 1 - k)) =
          -(Y₀ ^ j * P.op * (diagMulOp c1Fun * (P.op * S₁ ^ k * P.op) * diagMulOp hFun) *
            (P.op * S₀ ^ (n - 1 - j - 1 - k))) := by
        dsimp only [H, C]; simp only [mul_neg, neg_mul, mul_assoc]
      rw [heq]
      exact (((isTraceClassOp_diagMulOp_expDecay_sep c1Fun_bdd hFun_bdd (by norm_num)
        supp_c1Fun supp_hFun hsep_symm ((hP.mul (hS₁.pow _)).mul hP)).mul_left _).mul_right _).neg
    exact hA.add hB
  have hterm_j : ∀ j ∈ Finset.range n,
      IsTraceClassOp ((X₁ ^ m * Z₁ j - Z₁ j * X₁ ^ m) - (X₀ ^ m * Z₀ j - Z₀ j * X₀ ^ m)) ∧
      ((X₁ ^ m * Z₁ j - Z₁ j * X₁ ^ m) - (X₀ ^ m * Z₀ j - Z₀ j * X₀ ^ m)).operatorTrace = 0 := by
    intro j _
    have hsplit : (X₁ ^ m * Z₁ j - Z₁ j * X₁ ^ m) - (X₀ ^ m * Z₀ j - Z₀ j * X₀ ^ m) =
        ((X₁ ^ m - X₀ ^ m) * Z₁ j - Z₁ j * (X₁ ^ m - X₀ ^ m)) +
        (X₀ ^ m * (Z₁ j - Z₀ j) - (Z₁ j - Z₀ j) * X₀ ^ m) := by
      simp only [sub_mul, mul_sub]; abel
    rw [hsplit]
    have hT2_tc : IsTraceClassOp (X₀ ^ m * (Z₁ j - Z₀ j) - (Z₁ j - Z₀ j) * X₀ ^ m) :=
      ((hZ_diff_tc j).mul_left _).sub ((hZ_diff_tc j).mul_right _)
    have hT2_tr : (X₀ ^ m * (Z₁ j - Z₀ j) - (Z₁ j - Z₀ j) * X₀ ^ m).operatorTrace = 0 :=
      operatorTrace_comm_eq_zero (X₀ ^ m) (hZ_diff_tc j)
    let term1 : ℕ → SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ := fun k ↦
      (X₁ ^ k * P.op * diagMulOp hFun * (P.op * X₀ ^ (m - 1 - k))) *
        (Y₁ ^ j * P.op * diagMulOp c1Fun * (P.op * S₁ ^ (n - 1 - j))) -
      (Y₁ ^ j * P.op * diagMulOp c1Fun * (P.op * S₁ ^ (n - 1 - j))) *
        (X₁ ^ k * P.op * diagMulOp hFun * (P.op * X₀ ^ (m - 1 - k)))
    have hT1_sum : (X₁ ^ m - X₀ ^ m) * Z₁ j - Z₁ j * (X₁ ^ m - X₀ ^ m) =
        ∑ k ∈ Finset.range m, term1 k := by
      rw [pow_sub_pow_eq_sum X₁ X₀ m, hX_sub, Finset.sum_mul, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [term1, H, Z₁, C]; simp only [mul_assoc]
    have hT1_each : ∀ k ∈ Finset.range m,
        IsTraceClassOp (term1 k) ∧ (term1 k).operatorTrace = 0 :=
      fun k _ ↦ comm_diagMulOp_sep_traceClass_and_zero hFun_bdd c1Fun_bdd (by norm_num)
        supp_hFun supp_c1Fun sep_wedgeAB_C
        ((hX₁.pow k).mul hP) (hP.mul (hX₀.pow _)) ((hY₁.pow j).mul hP) (hP.mul (hS₁.pow _))
    have hT1_tc : IsTraceClassOp ((X₁ ^ m - X₀ ^ m) * Z₁ j - Z₁ j * (X₁ ^ m - X₀ ^ m)) :=
      hT1_sum ▸ isTraceClassOp_sum _ _ fun k hk ↦ (hT1_each k hk).1
    have hT1_tr : ((X₁ ^ m - X₀ ^ m) * Z₁ j - Z₁ j * (X₁ ^ m - X₀ ^ m)).operatorTrace = 0 := by
      rw [hT1_sum, operatorTrace_sum _ _ fun k hk ↦ (hT1_each k hk).1]
      exact Finset.sum_eq_zero fun k hk ↦ (hT1_each k hk).2
    refine ⟨hT1_tc.add hT2_tc, ?_⟩
    rw [operatorTrace_add hT1_tc hT2_tc, hT1_tr, hT2_tr, add_zero]
  have hneg : ∀ a b : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ,
      -a - -b = -(a - b) := fun _ _ ↦ by abel
  have hdiff_eq : (X₁ ^ m * Y₁ ^ n - Y₁ ^ n * X₁ ^ m) - (X₀ ^ m * Y₀ ^ n - Y₀ ^ n * X₀ ^ m) =
      -(∑ j ∈ Finset.range n,
        ((X₁ ^ m * Z₁ j - Z₁ j * X₁ ^ m) - (X₀ ^ m * Z₀ j - Z₀ j * X₀ ^ m))) := by
    rw [hcomm₁, hcomm₀, hneg, ← Finset.sum_sub_distrib]
  have hdiff_tc : IsTraceClassOp
      ((X₁ ^ m * Y₁ ^ n - Y₁ ^ n * X₁ ^ m) - (X₀ ^ m * Y₀ ^ n - Y₀ ^ n * X₀ ^ m)) :=
    hdiff_eq ▸ (isTraceClassOp_sum _ _ fun j hj ↦ (hterm_j j hj).1).neg
  have h1_tc : IsTraceClassOp (X₁ ^ m * Y₁ ^ n - Y₁ ^ n * X₁ ^ m) := by
    simpa [add_sub_cancel] using h0.add hdiff_tc
  refine ⟨h1_tc, ?_⟩
  have htr : ((X₁ ^ m * Y₁ ^ n - Y₁ ^ n * X₁ ^ m) -
      (X₀ ^ m * Y₀ ^ n - Y₀ ^ n * X₀ ^ m)).operatorTrace = 0 := by
    rw [hdiff_eq, operatorTrace_neg (isTraceClassOp_sum _ _ fun j hj ↦ (hterm_j j hj).1),
      operatorTrace_sum _ _ fun j hj ↦ (hterm_j j hj).1,
      Finset.sum_eq_zero fun j hj ↦ (hterm_j j hj).2, neg_zero]
  rw [operatorTrace_sub h1_tc h0] at htr
  exact sub_eq_zero.mp htr

/-- Sharp-to-blurred commutator trace invariance: replacing the sharp sector projectors $A, B$ of
the standard Kitaev partition by the rescaled $C^2$ blurred indicator functions $f^{(L)}, g^{(L)}$
at any scale $L > 0$ preserves $2\pi i \mathrm{Tr}[(P X P)^m, (P Y P)^n]$ for all
$m, n \ge 1$. -/
theorem sharp_to_blurred_commutator_eq {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    {L : ℝ} (hL : 0 < L) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    let A := spatialProj (σ := σ) standardKitaevPartition.A
    let B := spatialProj (σ := σ) standardKitaevPartition.B
    let fL := diagMulOp (σ := σ) (blurredIndicatorF.rescale hL).toFun
    let gL := diagMulOp (σ := σ) (blurredIndicatorG.rescale hL).toFun
    (2 * Real.pi * Complex.I) *
      ((P.op * A * P.op) ^ m * (P.op * B * P.op) ^ n -
       (P.op * B * P.op) ^ n * (P.op * A * P.op) ^ m).operatorTrace =
    (2 * Real.pi * Complex.I) *
      ((P.op * fL * P.op) ^ m * (P.op * gL * P.op) ^ n -
       (P.op * gL * P.op) ^ n * (P.op * fL * P.op) ^ m).operatorTrace := by
  intro A B fL gL
  congr 1
  have hAB_tc : IsTraceClassOp
      ((P.op * diagMulOp indAFun * P.op) ^ m * (P.op * diagMulOp indBFun * P.op) ^ n -
       (P.op * diagMulOp indBFun * P.op) ^ n * (P.op * diagMulOp indAFun * P.op) ^ m) := by
    rw [diagMulOp_indA_eq, diagMulOp_indB_eq]
    exact isTraceClassOp_comm_sector_pow P standardKitaevPartition m n
  obtain ⟨hA1B_tc, hA1B_tr⟩ := step2_comm_pow_replace_left P a1Fun_bdd indAFun_bdd indBFun_bdd
    (by norm_num) supp_a1_sub_indA
    (fun p hp ↦ by
      rw [standardKitaevPartition_B, Set.mem_ofPred_eq]
      by_contra hB; apply hp
      have hB' : ¬ ((p.1 : ℝ) < 0 ∧ (0 : ℝ) ≤ p.2) := fun ⟨h1, h2⟩ ↦
        hB ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      rw [indBFun, ite_eq_right_iff.mpr fun h1 ↦ absurd h1 hB'])
    sep_wedgeAC_B hn hAB_tc
  have hBA1_tc : IsTraceClassOp
      ((P.op * diagMulOp indBFun * P.op) ^ n * (P.op * diagMulOp a1Fun * P.op) ^ m -
       (P.op * diagMulOp a1Fun * P.op) ^ m * (P.op * diagMulOp indBFun * P.op) ^ n) := by
    simpa [neg_sub] using hA1B_tc.neg
  obtain ⟨hB1A1_tc, hB1A1_tr⟩ := step2_comm_pow_replace_left P b1Fun_bdd indBFun_bdd a1Fun_bdd
    (by norm_num) supp_b1_sub_indB
    (fun p hp ↦ by
      rw [standardKitaevPartition_A, Set.mem_ofPred_eq]
      by_contra hA; apply hp
      have hA' : ¬ ((0 : ℝ) ≤ p.1 ∧ (0 : ℝ) ≤ p.2) := fun ⟨h1, h2⟩ ↦
        hA ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      rw [a1Fun, ite_eq_right_iff.mpr fun h1 ↦ absurd h1 hA'])
    sep_wedgeBC_A hm hBA1_tc
  have hA1B1_tc : IsTraceClassOp
      ((P.op * diagMulOp a1Fun * P.op) ^ m * (P.op * diagMulOp b1Fun * P.op) ^ n -
       (P.op * diagMulOp b1Fun * P.op) ^ n * (P.op * diagMulOp a1Fun * P.op) ^ m) := by
    simpa [neg_sub] using hB1A1_tc.neg
  have hA1B1_tr :
      ((P.op * diagMulOp a1Fun * P.op) ^ m * (P.op * diagMulOp b1Fun * P.op) ^ n -
       (P.op * diagMulOp b1Fun * P.op) ^ n * (P.op * diagMulOp a1Fun * P.op) ^ m).operatorTrace =
      ((P.op * diagMulOp a1Fun * P.op) ^ m * (P.op * diagMulOp indBFun * P.op) ^ n -
       (P.op * diagMulOp indBFun * P.op) ^ n *
         (P.op * diagMulOp a1Fun * P.op) ^ m).operatorTrace := by
    have hneg1 : ((P.op * diagMulOp b1Fun * P.op) ^ n * (P.op * diagMulOp a1Fun * P.op) ^ m -
        (P.op * diagMulOp a1Fun * P.op) ^ m * (P.op * diagMulOp b1Fun * P.op) ^ n).operatorTrace =
        -((P.op * diagMulOp a1Fun * P.op) ^ m * (P.op * diagMulOp b1Fun * P.op) ^ n -
        (P.op * diagMulOp b1Fun * P.op) ^ n *
          (P.op * diagMulOp a1Fun * P.op) ^ m).operatorTrace := by
      rw [← neg_sub, operatorTrace_neg hA1B1_tc]
    have hneg2 : ((P.op * diagMulOp indBFun * P.op) ^ n * (P.op * diagMulOp a1Fun * P.op) ^ m -
        (P.op * diagMulOp a1Fun * P.op) ^ m * (P.op * diagMulOp indBFun * P.op) ^ n).operatorTrace =
        -((P.op * diagMulOp a1Fun * P.op) ^ m * (P.op * diagMulOp indBFun * P.op) ^ n -
        (P.op * diagMulOp indBFun * P.op) ^ n *
          (P.op * diagMulOp a1Fun * P.op) ^ m).operatorTrace := by
      rw [← neg_sub, operatorTrace_neg hA1B_tc]
    rw [hneg1, hneg2] at hB1A1_tr
    exact neg_inj.mp hB1A1_tr
  obtain ⟨hInf_tc, hInf_tr⟩ := step3_blur_AB_edge P hA1B1_tc
  have hfinite_tc : ∀ {φ ψ : ℝ × ℝ → ℝ},
      (∃ M, ∀ p, |φ p| ≤ M) → (∃ M, ∀ p, |ψ p| ≤ M) →
      {p : ℤ × ℤ | φ ((p.1 : ℝ), (p.2 : ℝ)) - ψ ((p.1 : ℝ), (p.2 : ℝ)) ≠ 0}.Finite →
      IsTraceClassOp (P.op * diagMulOp φ * P.op - P.op * diagMulOp ψ * P.op) := by
    intro φ ψ hφ hψ hfin
    have hbdd : ∃ M : ℝ, ∀ p, |φ p - ψ p| ≤ M := by
      obtain ⟨M₁, h1⟩ := hφ; obtain ⟨M₂, h2⟩ := hψ
      exact ⟨M₁ + M₂, fun p ↦ (abs_sub _ _).trans (add_le_add (h1 p) (h2 p))⟩
    rw [show P.op * diagMulOp φ * P.op - P.op * diagMulOp ψ * P.op =
        P.op * diagMulOp (fun p ↦ φ p - ψ p) * P.op by
        rw [diagMulOp_sub hφ hψ, mul_sub, sub_mul]]
    exact ((isTraceClassOp_diagMulOp_of_finite_supp hbdd hfin).mul_left P.op).mul_right P.op
  have hΔf_tc := hfinite_tc (blurredIndicatorF.rescale hL).bdd fInfFun_bdd
    (rescale_blurredF_sub_fInf_finite_supp hL)
  have hΔg_tc := hfinite_tc (blurredIndicatorG.rescale hL).bdd gInfFun_bdd
    (rescale_blurredG_sub_gInf_finite_supp hL)
  obtain ⟨hfLgInf_tc, hfLgInf_tr⟩ := comm_pow_trace_eq_of_sub_traceClass_left hΔf_tc hInf_tc
  obtain ⟨_, hfLgL_tr⟩ := comm_pow_trace_eq_of_sub_traceClass_right hΔg_tc hfLgInf_tc
  dsimp only [A, B, fL, gL]
  rw [← diagMulOp_indA_eq, ← diagMulOp_indB_eq, ← hA1B_tr, ← hA1B1_tr, ← hInf_tr,
    ← hfLgInf_tr, ← hfLgL_tr]

end SharpToBlurred

end Papers.arxiv_2211_04510
