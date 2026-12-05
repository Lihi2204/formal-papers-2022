module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengkui Ye, Yanxin Zhao, "The group of
   quasi-isometries of the real line cannot act effectively on the line", arXiv:2202.04911,
   https://arxiv.org/abs/2202.04911, DOI: https://doi.org/10.2140/agt.2023.23.3835. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04911.NonSimplicity
public import Papers.arxiv_2202_04911.BigAffineObstruction

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Affine Subgroups of $\mathrm{QI}([0, \infty))$

This module constructs the positive-ray dilations $A_t$ ($t > 0$) and fractional-power sublinear
perturbations $B_{i, s}$ ($i \ge 1, s \in \mathbb{R}$) inside $\mathrm{QI}([0, \infty))$, proves
their commutation, addition, and conjugation relations, establishes linear independence of the
classes $B_{i, s}$ across distinct exponents, and embeds `BigAffineGroup`
($\mathbb{R}_{>0} \ltimes \bigoplus_{i \ge 1} \mathbb{R}$) injectively into
$\mathrm{QI}([0, \infty))$, under standard Lean axioms.

## Main declarations

- `posScaleHomeo`, `posScaleSelfQI`, `posScaleQIHom`: positive-ray dilations $x \mapsto t x$,
  membership characterization in `sublinearQISubgroup`, and injectivity of `posScaleQIHom`.
- `posSublinearFun`, `posSublinearHomeo`, `posSublinearSelfQI`, `posSublinearQI`: shifted
  fractional-power homeomorphisms representing $x \mapsto x + s x^{1/(i+1)}$, asymptotic
  bounded-distance approximation `posSublinearSelfQI_approx`, and membership in
  `sublinearQISubgroup`.
- `posScaleQIHom_conj_posSublinearQI`, `posSublinearQI_zero`, `posSublinearQI_add`,
  `posSublinearQI_comm`: generator relations in $\mathrm{QI}([0, \infty))$.
- `directSumToQIPos`, `injective_directSumToQIPos`, `bigAffineToQIPos`,
  `injective_bigAffineToQIPos`, `bigAffineToQIPos_expToBigAffine`: injective group homomorphism
  embedding `BigAffineGroup` into $\mathrm{QI}([0, \infty))$.

## Source correspondence

- `main.tex`:
  - Section 2.2 (`\label{lema1}`, Lemma 2.6, lines 283–378): `posScaleQIHom`, `posSublinearQI`,
    `posScaleQIHom_conj_posSublinearQI`, `posSublinearQI_add`, `posSublinearQI_comm`,
    `directSumToQIPos`, `injective_directSumToQIPos`, `bigAffineToQIPos`,
    `injective_bigAffineToQIPos`.

-/

public section

open Filter Function Set Topology
open scoped DirectSum NNReal

namespace Papers.arxiv_2202_04911

/-! ### Positive-Ray Dilations $A_t$ -/

section PositiveDilations

/-- Dilation homeomorphism $x \mapsto t x$ of $[0, \infty)$ for $t > 0$. -/
noncomputable def posScaleHomeo (t : {t : ℝ // 0 < t}) : Set.Ici (0 : ℝ) ≃ₜ Set.Ici (0 : ℝ) where
  toFun x := ⟨t.1 * x.1, Set.mem_Ici.mpr (mul_nonneg t.2.le (Set.mem_Ici.mp x.2))⟩
  invFun y := ⟨t.1⁻¹ * y.1,
    Set.mem_Ici.mpr (mul_nonneg (inv_nonneg.mpr t.2.le) (Set.mem_Ici.mp y.2))⟩
  left_inv x := Subtype.ext (inv_mul_cancel_left₀ t.2.ne' x.1)
  right_inv y := Subtype.ext (mul_inv_cancel_left₀ t.2.ne' y.1)
  continuous_toFun := (continuous_const.mul continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_const.mul continuous_subtype_val).subtype_mk _

/-- Pointwise evaluation of `posScaleHomeo`. -/
@[simp, grind =]
theorem posScaleHomeo_apply (t : {t : ℝ // 0 < t}) (x : Set.Ici (0 : ℝ)) :
    (posScaleHomeo t x : ℝ) = t.1 * x.1 := by rfl

/-- Pointwise evaluation of `(posScaleHomeo t).symm`. -/
@[simp, grind =]
theorem posScaleHomeo_symm_apply (t : {t : ℝ // 0 < t}) (y : Set.Ici (0 : ℝ)) :
    ((posScaleHomeo t).symm y : ℝ) = t.1⁻¹ * y.1 := by rfl

/-- `posScaleHomeo t` is bi-Lipschitz on $[0, \infty)$. -/
lemma posScaleHomeo_bilip (t : {t : ℝ // 0 < t}) :
    BiLipschitzWith ⟨max t.1⁻¹ 1, by positivity⟩ ⟨max t.1 1, by positivity⟩ (posScaleHomeo t) := by
  refine biLipschitzWith_iff_dist.mpr fun x y ↦ ?_
  rw [Subtype.dist_eq, Real.dist_eq, Subtype.dist_eq, Real.dist_eq, posScaleHomeo_apply,
    posScaleHomeo_apply, ← mul_sub, abs_mul, abs_of_pos t.2]
  change |x.1 - y.1| ≤ max t.1⁻¹ 1 * (t.1 * |x.1 - y.1|) ∧
    t.1 * |x.1 - y.1| ≤ max t.1 1 * |x.1 - y.1|
  refine ⟨?_, mul_le_mul_of_nonneg_right (le_max_left t.1 1) (abs_nonneg _)⟩
  calc |x.1 - y.1| = t.1⁻¹ * (t.1 * |x.1 - y.1|) := (inv_mul_cancel_left₀ t.2.ne' _).symm
    _ ≤ max t.1⁻¹ 1 * (t.1 * |x.1 - y.1|) :=
        mul_le_mul_of_nonneg_right (le_max_left t.1⁻¹ 1) (mul_nonneg t.2.le (abs_nonneg _))

/-- Self-quasi-isometry of $[0, \infty)$ given by $x \mapsto t x$. -/
noncomputable def posScaleSelfQI (t : {t : ℝ // 0 < t}) :
    Metric.SelfQuasiIsometry (Set.Ici (0 : ℝ)) :=
  SelfQuasiIsometry.ofBiLipschitzHomeomorph (posScaleHomeo t) (posScaleHomeo_bilip t)

/-- Definitional unfolding of `posScaleSelfQI`. -/
theorem posScaleSelfQI_def (t : {t : ℝ // 0 < t}) :
    posScaleSelfQI t =
      SelfQuasiIsometry.ofBiLipschitzHomeomorph (posScaleHomeo t) (posScaleHomeo_bilip t) := by rfl

/-- Pointwise evaluation of `posScaleSelfQI`. -/
@[simp, grind =]
theorem posScaleSelfQI_apply (t : {t : ℝ // 0 < t}) (x : Set.Ici (0 : ℝ)) :
    posScaleSelfQI t x = posScaleHomeo t x := by rfl

/-- Group homomorphism $\{t \in \mathbb{R} \mid 0 < t\} \to \mathrm{QI}([0, \infty))$ sending $t$
to the class $[x \mapsto t x]$. -/
noncomputable def posScaleQIHom :
    {t : ℝ // 0 < t} →* Metric.QuasiIsometryGroup (Set.Ici (0 : ℝ)) where
  toFun t := Metric.QuasiIsometryGroup.mk (posScaleSelfQI t)
  map_one' := Metric.QuasiIsometryGroup.mk_eq_one_iff.mpr ⟨0, fun x ↦ by
    rw [Subtype.dist_eq, Real.dist_eq, posScaleSelfQI_apply, posScaleHomeo_apply]
    change |(1 : ℝ) * x.1 - x.1| ≤ 0; simp⟩
  map_mul' t₁ t₂ := by
    rw [Metric.QuasiIsometryGroup.mk_mul_mk]
    exact Metric.QuasiIsometryGroup.mk_eq_iff.mpr ⟨0, fun x ↦ by
      rw [Metric.SelfQuasiIsometry.comp_apply, Subtype.dist_eq, Real.dist_eq, posScaleSelfQI_apply,
        posScaleSelfQI_apply, posScaleSelfQI_apply, posScaleHomeo_apply, posScaleHomeo_apply,
        posScaleHomeo_apply]
      change |(t₁.1 * t₂.1) * x.1 - t₁.1 * (t₂.1 * x.1)| ≤ 0
      rw [mul_assoc, sub_self, abs_zero]⟩

/-- Definitional unfolding of `posScaleQIHom`. -/
theorem posScaleQIHom_def (t : {t : ℝ // 0 < t}) :
    posScaleQIHom t = Metric.QuasiIsometryGroup.mk (posScaleSelfQI t) := by rfl

/-- Multiplication relation $A_{t_1} A_{t_2} = A_{t_1 t_2}$ for `posScaleQIHom`. -/
theorem posScaleQIHom_mul (t₁ t₂ : {t : ℝ // 0 < t}) :
    posScaleQIHom t₁ * posScaleQIHom t₂ = posScaleQIHom ⟨t₁.1 * t₂.1, mul_pos t₁.2 t₂.2⟩ :=
  (posScaleQIHom.map_mul t₁ t₂).symm

/-- A positive-ray dilation class belongs to `sublinearQISubgroup` if and only if $t = 1$. -/
theorem posScaleQIHom_mem_sublinearQISubgroup_iff (t : {t : ℝ // 0 < t}) :
    posScaleQIHom t ∈ sublinearQISubgroup ↔ t = 1 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rw [posScaleQIHom_def, mem_sublinearQISubgroup_mk_iff] at h
    have heq : ∀ᶠ x : ℝ in atTop,
        ((posScaleSelfQI t ⟨max x 0, Set.mem_Ici.mpr (le_max_right x 0)⟩ : ℝ) - x) / x =
          t.1 - 1 := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
      have hx0 : 0 ≤ x := by linarith
      rw [posScaleSelfQI_apply, posScaleHomeo_apply]; dsimp only
      rw [max_eq_left hx0]; field_simp [show x ≠ 0 by linarith]
    have h0 : t.1 - 1 = 0 := tendsto_nhds_unique tendsto_const_nhds (h.congr' heq)
    exact Subtype.ext (show t.1 = 1 by linarith)
  · rintro rfl; rw [map_one]; exact sublinearQISubgroup.one_mem

/-- `posScaleQIHom` is injective. -/
theorem injective_posScaleQIHom : Function.Injective posScaleQIHom :=
  (injective_iff_map_eq_one posScaleQIHom).mpr fun t ht ↦
    (posScaleQIHom_mem_sublinearQISubgroup_iff t).mp (ht ▸ sublinearQISubgroup.one_mem)

end PositiveDilations

/-! ### Fractional-Power Perturbations $B_{i, s}$ -/

section SublinearPerturbations

private lemma boundedDist_of_eventually_le
    {f g : Metric.SelfQuasiIsometry (Set.Ici (0 : ℝ))} {R B : ℝ}
    (hfg : ∀ x : Set.Ici (0 : ℝ), R ≤ x.1 → |(f x : ℝ) - (g x : ℝ)| ≤ B) :
    Metric.BoundedDist f g := by
  obtain ⟨L₁, C₁, hf⟩ := f.exists_isQuasiIsometry
  obtain ⟨L₂, C₂, hg⟩ := g.exists_isQuasiIsometry
  let x₀ : Set.Ici (0 : ℝ) := ⟨0, le_rfl⟩
  refine ⟨max B ((L₁ * max R 0 + C₁) + dist (f x₀) (g x₀) + (L₂ * max R 0 + C₂)), fun x ↦ ?_⟩
  by_cases hx : R ≤ x.1
  · rw [Subtype.dist_eq, Real.dist_eq]; exact (hfg x hx).trans (le_max_left _ _)
  · push Not at hx
    have hdx : dist x x₀ ≤ max R 0 := by
      rw [Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg (Set.mem_Ici.mp x.2)]
      exact hx.le.trans (le_max_left R 0)
    have hd1 : dist (f x) (f x₀) ≤ L₁ * max R 0 + C₁ :=
      (hf.1.dist_le x x₀).trans (by nlinarith [hf.1.pos])
    have hd2 : dist (g x₀) (g x) ≤ L₂ * max R 0 + C₂ := by
      rw [dist_comm]; exact (hg.1.dist_le x x₀).trans (by nlinarith [hg.1.pos])
    exact ((dist_triangle4 (f x) (f x₀) (g x₀) (g x)).trans (by linarith)).trans (le_max_right _ _)

private lemma abs_rpow_sub_rpow_le {α w : ℝ} (u v : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hw : 0 < w)
    (hu : w ≤ u) (hv : w ≤ v) : |u ^ α - v ^ α| ≤ w ^ (α - 1) * |u - v| := by
  have hderiv : ∀ t ∈ Set.Ici w,
      HasDerivWithinAt (fun z : ℝ ↦ z ^ α) (α * t ^ (α - 1)) (Set.Ici w) t := fun t ht ↦
    (Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le hw ht).ne')).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Ici w, ‖α * t ^ (α - 1)‖ ≤ w ^ (α - 1) := fun t ht ↦ by
    have ht_pos : 0 < t := lt_of_lt_of_le hw ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hα0.le (Real.rpow_nonneg ht_pos.le _))]
    calc α * t ^ (α - 1) ≤ 1 * t ^ (α - 1) :=
          mul_le_mul_of_nonneg_right hα1 (Real.rpow_nonneg ht_pos.le _)
      _ ≤ w ^ (α - 1) := by rw [one_mul]; exact Real.rpow_le_rpow_of_nonpos hw ht (by linarith)
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound (convex_Ici w) hv hu

private lemma abs_rpow_sub_rpow_le_of_sqrt_bound {α K u v : ℝ} (hα0 : 0 < α) (hα_half : α ≤ 1 / 2)
    (hK : 0 ≤ K) (hv2 : 2 ≤ v) (hKv : (2 * K) ^ 2 ≤ v) (huv : |u - v| ≤ K * Real.sqrt v) :
    |u ^ α - v ^ α| ≤ 2 * K := by
  have h2K : 2 * K ≤ Real.sqrt v :=
    (Real.sqrt_sq (by positivity : 0 ≤ 2 * K)).symm.trans_le (Real.sqrt_le_sqrt hKv)
  have hKsqrt : K * Real.sqrt v ≤ v / 2 := by
    have hmul := mul_le_mul_of_nonneg_right h2K (Real.sqrt_nonneg v)
    rw [Real.mul_self_sqrt (by linarith)] at hmul; linarith
  have hv_half_ge1 : 1 ≤ v / 2 := by linarith
  have hv_half_pos : 0 < v / 2 := by linarith
  have hu_ge : v / 2 ≤ u := by linarith [(abs_sub_le_iff.mp huv).2]
  have hmvt := abs_rpow_sub_rpow_le u v hα0 (by linarith) hv_half_pos hu_ge (by linarith)
  have hexp : (v / 2) ^ (α - 1) ≤ (Real.sqrt (v / 2))⁻¹ := by
    calc (v / 2) ^ (α - 1)
        ≤ (v / 2) ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hv_half_ge1 (by linarith)
      _ = (Real.sqrt (v / 2))⁻¹ := by rw [Real.rpow_neg hv_half_pos.le, ← Real.sqrt_eq_rpow]
  have hsqrt_v : Real.sqrt v ≤ 2 * Real.sqrt (v / 2) := by
    calc Real.sqrt v ≤ Real.sqrt (2 ^ 2 * (v / 2)) := Real.sqrt_le_sqrt (by linarith)
      _ = 2 * Real.sqrt (v / 2) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hsqrt_pos : 0 < Real.sqrt (v / 2) := Real.sqrt_pos.mpr hv_half_pos
  calc |u ^ α - v ^ α| ≤ (v / 2) ^ (α - 1) * |u - v| := hmvt
    _ ≤ (Real.sqrt (v / 2))⁻¹ * (K * Real.sqrt v) :=
        mul_le_mul hexp huv (abs_nonneg _) (inv_nonneg.mpr hsqrt_pos.le)
    _ ≤ (Real.sqrt (v / 2))⁻¹ * (K * (2 * Real.sqrt (v / 2))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsqrt_v hK) (inv_nonneg.mpr hsqrt_pos.le)
    _ = 2 * K := by field_simp [hsqrt_pos.ne']

/-- Shifted fractional-power perturbation $x + s ((x + M)^\alpha - M^\alpha)$ with
$\alpha = \frac{1}{i + 1}$ and $M = (2 |s| + 1)^2$, agreeing with $x + s x^{1/(i+1)}$ up to bounded
distance while remaining strictly monotone and bi-Lipschitz on all of $[0, \infty)$. -/
noncomputable def posSublinearFun (i : Set.Ici (1 : ℝ)) (s : ℝ) (x : ℝ) : ℝ :=
  let α : ℝ := 1 / (i.1 + 1)
  let M : ℝ := (2 * |s| + 1) ^ 2
  x + s * ((x + M) ^ α - M ^ α)

/-- Definitional unfolding of `posSublinearFun`. -/
theorem posSublinearFun_def (i : Set.Ici (1 : ℝ)) (s : ℝ) (x : ℝ) :
    posSublinearFun i s x =
      x + s * ((x + (2 * |s| + 1) ^ 2) ^ (1 / (i.1 + 1)) -
        ((2 * |s| + 1) ^ 2) ^ (1 / (i.1 + 1))) := by rfl

private lemma posSublinearFun_zero (i : Set.Ici (1 : ℝ)) (s : ℝ) :
    posSublinearFun i s 0 = 0 := by simp [posSublinearFun_def]

private lemma posSublinear_perturbation_lip (i : Set.Ici (1 : ℝ)) (s : ℝ) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |(posSublinearFun i s y - y) - (posSublinearFun i s x - x)| ≤ (1 / 4) * |y - x| := by
  let α : ℝ := 1 / (i.1 + 1)
  let M : ℝ := (2 * |s| + 1) ^ 2
  let g : ℝ → ℝ := fun z ↦ s * ((z + M) ^ α - M ^ α)
  have hi1 : 2 ≤ i.1 + 1 := by linarith [Set.mem_Ici.mp i.2]
  have hα_pos : 0 < α := div_pos zero_lt_one (by linarith)
  have hα_le : α ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hi1
  have hbase : 1 ≤ 2 * |s| + 1 := by linarith [abs_nonneg s]
  have hM1 : 1 ≤ M := by dsimp only [M]; nlinarith
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt g (s * (α * (t + M) ^ (α - 1))) (Set.Ici 0) t := fun t ht ↦ by
    have htM : 0 < t + M := by linarith [Set.mem_Ici.mp ht]
    have hd2 : HasDerivAt (fun z : ℝ ↦ (z + M) ^ α) (α * (t + M) ^ (α - 1)) t := by
      simpa only [one_mul] using
        ((hasDerivAt_id' t).add_const M).rpow_const (p := α) (Or.inl htM.ne')
    exact ((hd2.sub_const (M ^ α)).const_mul s).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Ici (0 : ℝ), ‖s * (α * (t + M) ^ (α - 1))‖ ≤ 1 / 4 := fun t ht ↦ by
    have ht0 : 0 ≤ t := Set.mem_Ici.mp ht
    have hM_pos : 0 < M := by linarith
    have htM_pos : 0 < t + M := by linarith
    have hrpow_tM : (t + M) ^ (α - 1) ≤ (2 * |s| + 1)⁻¹ := by
      calc (t + M) ^ (α - 1) ≤ M ^ (α - 1) :=
            Real.rpow_le_rpow_of_nonpos hM_pos (by linarith) (by linarith)
        _ ≤ M ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
        _ = (2 * |s| + 1)⁻¹ := by
            rw [Real.rpow_neg hM_pos.le, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by linarith)]
    have hs_inv : |s| * (2 * |s| + 1)⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]; linarith
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hα_pos,
      abs_of_pos (Real.rpow_pos_of_pos htM_pos _)]
    calc |s| * (α * (t + M) ^ (α - 1)) = α * (|s| * (t + M) ^ (α - 1)) := by ring
      _ ≤ (1 / 2) * (|s| * (2 * |s| + 1)⁻¹) :=
          mul_le_mul hα_le (mul_le_mul_of_nonneg_left hrpow_tM (abs_nonneg s))
            (by positivity) (by norm_num)
      _ ≤ 1 / 4 := by linarith
  have hmvt :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound (convex_Ici 0) hx hy
  rw [show posSublinearFun i s x - x = g x by dsimp only [posSublinearFun, g]; ring,
    show posSublinearFun i s y - y = g y by dsimp only [posSublinearFun, g]; ring]
  simpa only [Real.norm_eq_abs] using hmvt

private lemma posSublinearFun_sub_bounds (i : Set.Ici (1 : ℝ)) (s : ℝ) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≤ y) :
    (3 / 4) * (y - x) ≤ posSublinearFun i s y - posSublinearFun i s x ∧
      posSublinearFun i s y - posSublinearFun i s x ≤ (5 / 4) * (y - x) := by
  have hlip := posSublinear_perturbation_lip i s hx hy
  rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at hlip
  obtain ⟨hlo, hhi⟩ := abs_le.mp hlip
  exact ⟨by linarith, by linarith⟩

private lemma posSublinearFun_nonneg (i : Set.Ici (1 : ℝ)) (s : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ posSublinearFun i s x := by
  have h := (posSublinearFun_sub_bounds i s le_rfl hx hx).1
  rw [posSublinearFun_zero, sub_zero, sub_zero] at h; linarith

private lemma posSublinearIci_bilip (i : Set.Ici (1 : ℝ)) (s : ℝ) :
    BiLipschitzWith 2 2 (fun x : Set.Ici (0 : ℝ) ↦
      (⟨posSublinearFun i s x.1,
        Set.mem_Ici.mpr (posSublinearFun_nonneg i s x.2)⟩ : Set.Ici (0 : ℝ))) := by
  refine biLipschitzWith_iff_dist.mpr fun x y ↦ ?_
  rw [Subtype.dist_eq, Real.dist_eq, Subtype.dist_eq, Real.dist_eq, NNReal.coe_ofNat]
  have hlip := posSublinear_perturbation_lip i s y.2 x.2
  set d := posSublinearFun i s x.1 - posSublinearFun i s y.1
  set gdiff := (posSublinearFun i s x.1 - x.1) - (posSublinearFun i s y.1 - y.1)
  have hup : |d| ≤ |x.1 - y.1| + |gdiff| := by
    rw [show d = (x.1 - y.1) + gdiff by dsimp only [d, gdiff]; ring]
    exact abs_add_le _ _
  have hlo : |x.1 - y.1| ≤ |d| + |gdiff| := by
    rw [show x.1 - y.1 = d + (-gdiff) by dsimp only [d, gdiff]; ring]
    simpa only [abs_neg] using abs_add_le d (-gdiff)
  constructor <;> linarith [abs_nonneg d, abs_nonneg (x.1 - y.1)]

/-- Homeomorphism of $[0, \infty)$ induced by `posSublinearFun i s`. -/
noncomputable def posSublinearHomeo (i : Set.Ici (1 : ℝ)) (s : ℝ) :
    Set.Ici (0 : ℝ) ≃ₜ Set.Ici (0 : ℝ) :=
  let fIci : Set.Ici (0 : ℝ) → Set.Ici (0 : ℝ) := fun x ↦
    ⟨posSublinearFun i s x.1, Set.mem_Ici.mpr (posSublinearFun_nonneg i s x.2)⟩
  have hbilip : BiLipschitzWith 2 2 fIci := posSublinearIci_bilip i s
  have hmono : StrictMono fIci := fun x y hxy ↦ by
    have hlt : x.1 < y.1 := hxy
    have h := (posSublinearFun_sub_bounds i s x.2 y.2 hlt.le).1
    exact Subtype.coe_lt_coe.mp
      (by change posSublinearFun i s x.1 < posSublinearFun i s y.1; linarith)
  have hsurj : Surjective fIci := fun y ↦ by
    let b : ℝ := (4 / 3) * y.1
    have hb0 : 0 ≤ b := mul_nonneg (by norm_num) y.2
    have hcont_ext : Continuous (fun t : ℝ ↦ (fIci ⟨max t 0, le_max_right t 0⟩ : ℝ)) :=
      continuous_subtype_val.comp
        (hbilip.continuous.comp ((continuous_id.max continuous_const).subtype_mk _))
    have hcont : ContinuousOn (posSublinearFun i s) (Set.Icc 0 b) :=
      hcont_ext.continuousOn.congr fun t ht ↦ by simp [fIci, max_eq_left ht.1]
    have hfb : y.1 ≤ posSublinearFun i s b := by
      have h := (posSublinearFun_sub_bounds i s le_rfl hb0 hb0).1
      rw [posSublinearFun_zero, sub_zero, sub_zero] at h; dsimp only [b] at h ⊢; linarith
    obtain ⟨t, ht, hft⟩ :=
      intermediate_value_Icc hb0 hcont ⟨by rw [posSublinearFun_zero]; exact y.2, hfb⟩
    exact ⟨⟨t, ht.1⟩, Subtype.ext hft⟩
  let e : Set.Ici (0 : ℝ) ≃ Set.Ici (0 : ℝ) := Equiv.ofBijective fIci ⟨hmono.injective, hsurj⟩
  have he_bilip : BiLipschitzWith 2 2 e := hbilip
  { toEquiv := e
    continuous_toFun := he_bilip.continuous
    continuous_invFun := (Equiv.biLipschitzWith_symm he_bilip).continuous }

/-- Pointwise evaluation of `posSublinearHomeo`. -/
@[simp, grind =]
theorem posSublinearHomeo_apply (i : Set.Ici (1 : ℝ)) (s : ℝ) (x : Set.Ici (0 : ℝ)) :
    (posSublinearHomeo i s x : ℝ) = posSublinearFun i s x.1 := by rfl

/-- `posSublinearHomeo i s` is $(2, 2)$-bi-Lipschitz. -/
lemma posSublinearHomeo_bilip (i : Set.Ici (1 : ℝ)) (s : ℝ) :
    BiLipschitzWith 2 2 (posSublinearHomeo i s) :=
  posSublinearIci_bilip i s

/-- Self-quasi-isometry of $[0, \infty)$ representing $x \mapsto x + s x^{1/(i+1)}$. -/
noncomputable def posSublinearSelfQI (i : Set.Ici (1 : ℝ)) (s : ℝ) :
    Metric.SelfQuasiIsometry (Set.Ici (0 : ℝ)) :=
  SelfQuasiIsometry.ofBiLipschitzHomeomorph (posSublinearHomeo i s) (posSublinearHomeo_bilip i s)

/-- Definitional unfolding of `posSublinearSelfQI`. -/
theorem posSublinearSelfQI_def (i : Set.Ici (1 : ℝ)) (s : ℝ) :
    posSublinearSelfQI i s =
      SelfQuasiIsometry.ofBiLipschitzHomeomorph
        (posSublinearHomeo i s) (posSublinearHomeo_bilip i s) := by rfl

/-- Pointwise evaluation of `posSublinearSelfQI`. -/
@[simp, grind =]
theorem posSublinearSelfQI_apply (i : Set.Ici (1 : ℝ)) (s : ℝ) (x : Set.Ici (0 : ℝ)) :
    posSublinearSelfQI i s x = posSublinearHomeo i s x := by rfl

/-- Equivalence class $B_{i, s} \in \mathrm{QI}([0, \infty))$ of `posSublinearSelfQI i s`. -/
noncomputable def posSublinearQI (i : Set.Ici (1 : ℝ)) (s : ℝ) :
    Metric.QuasiIsometryGroup (Set.Ici (0 : ℝ)) :=
  Metric.QuasiIsometryGroup.mk (posSublinearSelfQI i s)

/-- Definitional unfolding of `posSublinearQI`. -/
theorem posSublinearQI_def (i : Set.Ici (1 : ℝ)) (s : ℝ) :
    posSublinearQI i s = Metric.QuasiIsometryGroup.mk (posSublinearSelfQI i s) := by rfl

/-- `posSublinearSelfQI i s` lies at bounded distance from $x \mapsto x + s x^{1/(i+1)}$ on
$[0, \infty)$. -/
theorem posSublinearSelfQI_approx (i : Set.Ici (1 : ℝ)) (s : ℝ) :
    ∃ C : ℝ, ∀ x : Set.Ici (0 : ℝ),
      |(posSublinearSelfQI i s x : ℝ) - (x.1 + s * x.1 ^ (1 / (i.1 + 1)))| ≤ C := by
  let α : ℝ := 1 / (i.1 + 1)
  let M : ℝ := (2 * |s| + 1) ^ 2
  have hi1 : 2 ≤ i.1 + 1 := by linarith [Set.mem_Ici.mp i.2]
  have hα0 : 0 < α := div_pos zero_lt_one (by linarith)
  have hα1 : α ≤ 1 := (one_div_le_one_div_of_le (by norm_num) hi1).trans (by norm_num)
  have hM1 : 1 ≤ M := by
    have : 1 ≤ 2 * |s| + 1 := by linarith [abs_nonneg s]
    dsimp only [M]; nlinarith
  refine ⟨|s| * (M + M ^ α + 2), fun x ↦ ?_⟩
  rw [posSublinearSelfQI_apply, posSublinearHomeo_apply, posSublinearFun_def]
  change |x.1 + s * ((x.1 + M) ^ α - M ^ α) - (x.1 + s * x.1 ^ α)| ≤ |s| * (M + M ^ α + 2)
  rw [show x.1 + s * ((x.1 + M) ^ α - M ^ α) - (x.1 + s * x.1 ^ α) =
    s * (((x.1 + M) ^ α - x.1 ^ α) - M ^ α) by ring, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg s)
  have hMα_nn : 0 ≤ M ^ α := Real.rpow_nonneg (by linarith) α
  by_cases hx1 : 1 ≤ x.1
  · have hmvt := abs_rpow_sub_rpow_le (x.1 + M) x.1 hα0 hα1 zero_lt_one (by linarith) hx1
    rw [Real.one_rpow, one_mul, add_sub_cancel_left, abs_of_pos (by linarith : 0 < M)] at hmvt
    have htri : |((x.1 + M) ^ α - x.1 ^ α) - M ^ α| ≤ |(x.1 + M) ^ α - x.1 ^ α| + M ^ α := by
      simpa only [sub_eq_add_neg, abs_neg, abs_of_nonneg hMα_nn] using
        abs_add_le ((x.1 + M) ^ α - x.1 ^ α) (-M ^ α)
    linarith
  · push Not at hx1
    have hx0 : 0 ≤ x.1 := x.2
    have hmvt := abs_rpow_sub_rpow_le (x.1 + M) M hα0 hα1 (by linarith : 0 < M) (by linarith) le_rfl
    have hM_exp : M ^ (α - 1) ≤ 1 :=
      (Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)).trans_eq (Real.rpow_zero M)
    rw [add_sub_cancel_right, abs_of_nonneg hx0] at hmvt
    have hmvt' : |(x.1 + M) ^ α - M ^ α| ≤ 1 :=
      hmvt.trans ((mul_le_mul hM_exp hx1.le hx0 zero_le_one).trans_eq (one_mul 1))
    have hxα : |x.1 ^ α| ≤ 1 := by
      rw [abs_of_nonneg (Real.rpow_nonneg hx0 α)]
      exact (Real.rpow_le_rpow hx0 hx1.le hα0.le).trans_eq (Real.one_rpow α)
    rw [show ((x.1 + M) ^ α - x.1 ^ α) - M ^ α = ((x.1 + M) ^ α - M ^ α) - x.1 ^ α by ring]
    have htri : |((x.1 + M) ^ α - M ^ α) - x.1 ^ α| ≤ |(x.1 + M) ^ α - M ^ α| + |x.1 ^ α| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le ((x.1 + M) ^ α - M ^ α) (-x.1 ^ α)
    linarith

/-- Every `posSublinearQI i s` belongs to `sublinearQISubgroup`. -/
theorem posSublinearQI_mem_sublinearQISubgroup (i : Set.Ici (1 : ℝ)) (s : ℝ) :
    posSublinearQI i s ∈ sublinearQISubgroup := by
  rw [posSublinearQI_def, mem_sublinearQISubgroup_mk_iff]
  obtain ⟨C, hC⟩ := posSublinearSelfQI_approx i s
  let B : ℝ := max C 0
  have hi1 : 2 ≤ i.1 + 1 := by linarith [Set.mem_Ici.mp i.2]
  have hα_le : 1 / (i.1 + 1) ≤ (1 / 2 : ℝ) := one_div_le_one_div_of_le (by norm_num) hi1
  have htend_upper : Tendsto (fun x : ℝ ↦ |s| * x ^ (-(1 / 2 : ℝ)) + B / x) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ |s| * x ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul |s|
    simpa using h1.add (tendsto_const_nhds.div_atTop tendsto_id)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ htend_upper)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
  have hx0 : 0 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  let xIci : Set.Ici (0 : ℝ) := ⟨x, Set.mem_Ici.mpr hx0⟩
  have hCx : |(posSublinearSelfQI i s xIci : ℝ) - (x + s * x ^ (1 / (i.1 + 1)))| ≤ B :=
    (hC xIci).trans (le_max_left C 0)
  have heq : (posSublinearSelfQI i s ⟨max x 0, Set.mem_Ici.mpr (le_max_right x 0)⟩ : ℝ) =
      (posSublinearSelfQI i s xIci : ℝ) :=
    congrArg (fun z : Set.Ici (0 : ℝ) ↦ (posSublinearSelfQI i s z : ℝ))
      (Subtype.ext (max_eq_left hx0))
  have hnum : |(posSublinearSelfQI i s xIci : ℝ) - x| ≤ |s| * x ^ (1 / 2 : ℝ) + B := by
    have h1 := abs_add_le ((posSublinearSelfQI i s xIci : ℝ) - (x + s * x ^ (1 / (i.1 + 1))))
      (s * x ^ (1 / (i.1 + 1)))
    have hrew : ((posSublinearSelfQI i s xIci : ℝ) - (x + s * x ^ (1 / (i.1 + 1)))) +
        s * x ^ (1 / (i.1 + 1)) = (posSublinearSelfQI i s xIci : ℝ) - x := by ring
    rw [hrew, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx_pos _)] at h1
    linarith [mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 hα_le)
      (abs_nonneg s)]
  rw [heq, Real.norm_eq_abs, abs_div, abs_of_pos hx_pos]
  have hdiv := div_le_div_of_nonneg_right hnum hx0
  rw [add_div, mul_div_assoc, ← Real.rpow_sub_one hx_pos.ne',
    show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num] at hdiv
  exact hdiv

end SublinearPerturbations

/-! ### Generator Relations in $\mathrm{QI}([0, \infty))$ -/

section GeneratorRelations

private lemma posSublinearSelfQI_comp_approx (i : Set.Ici (1 : ℝ)) (s : ℝ)
    (g : Metric.SelfQuasiIsometry (Set.Ici (0 : ℝ))) {R₀ K : ℝ} (hR₀ : 1 ≤ R₀) (hK : 0 ≤ K)
    (hg : ∀ x : Set.Ici (0 : ℝ), R₀ ≤ x.1 → |(g x : ℝ) - x.1| ≤ K * Real.sqrt x.1) :
    ∃ R D : ℝ, 1 ≤ R ∧ ∀ x : Set.Ici (0 : ℝ), R ≤ x.1 →
      |((posSublinearSelfQI i s).comp g x : ℝ) - ((g x : ℝ) + s * x.1 ^ (1 / (i.1 + 1)))| ≤ D := by
  obtain ⟨C₁, hC₁⟩ := posSublinearSelfQI_approx i s
  let R : ℝ := max R₀ (max 2 ((2 * K) ^ 2))
  have hi1 : 2 ≤ i.1 + 1 := by linarith [Set.mem_Ici.mp i.2]
  have hα0 : 0 < 1 / (i.1 + 1) := div_pos zero_lt_one (by linarith)
  have hα_half : 1 / (i.1 + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hi1
  refine ⟨R, max C₁ 0 + |s| * (2 * K), hR₀.trans (le_max_left _ _), fun x hxR ↦ ?_⟩
  have hx_m2 : max 2 ((2 * K) ^ 2) ≤ x.1 := (le_max_right R₀ _).trans hxR
  have hrpow := abs_rpow_sub_rpow_le_of_sqrt_bound hα0 hα_half hK
    ((le_max_left 2 _).trans hx_m2) ((le_max_right 2 _).trans hx_m2)
    (hg x ((le_max_left R₀ _).trans hxR))
  have hc := (hC₁ (g x)).trans (le_max_left C₁ 0)
  rw [Metric.SelfQuasiIsometry.comp_apply,
    show (posSublinearSelfQI i s (g x) : ℝ) - ((g x : ℝ) + s * x.1 ^ (1 / (i.1 + 1))) =
      ((posSublinearSelfQI i s (g x) : ℝ) - ((g x : ℝ) + s * (g x : ℝ) ^ (1 / (i.1 + 1)))) +
        s * ((g x : ℝ) ^ (1 / (i.1 + 1)) - x.1 ^ (1 / (i.1 + 1))) by ring]
  have htri := abs_add_le
    ((posSublinearSelfQI i s (g x) : ℝ) - ((g x : ℝ) + s * (g x : ℝ) ^ (1 / (i.1 + 1))))
    (s * ((g x : ℝ) ^ (1 / (i.1 + 1)) - x.1 ^ (1 / (i.1 + 1))))
  rw [abs_mul] at htri
  linarith [mul_le_mul_of_nonneg_left hrpow (abs_nonneg s)]

private lemma posSublinearSelfQI_comp_two_approx (i j : Set.Ici (1 : ℝ)) (s₁ s₂ : ℝ) :
    ∃ R D : ℝ, 1 ≤ R ∧ ∀ x : Set.Ici (0 : ℝ), R ≤ x.1 →
      |((posSublinearSelfQI i s₁).comp (posSublinearSelfQI j s₂) x : ℝ) -
        (x.1 + s₂ * x.1 ^ (1 / (j.1 + 1)) + s₁ * x.1 ^ (1 / (i.1 + 1)))| ≤ D := by
  obtain ⟨C₂, hC₂⟩ := posSublinearSelfQI_approx j s₂
  let K : ℝ := max C₂ 0 + |s₂|
  have hj1 : 2 ≤ j.1 + 1 := by linarith [Set.mem_Ici.mp j.2]
  have hαj : 1 / (j.1 + 1) ≤ (1 / 2 : ℝ) := one_div_le_one_div_of_le (by norm_num) hj1
  have hg_sqrt : ∀ x : Set.Ici (0 : ℝ), 1 ≤ x.1 →
      |(posSublinearSelfQI j s₂ x : ℝ) - x.1| ≤ K * Real.sqrt x.1 := fun x hx1 ↦ by
    have hc := (hC₂ x).trans (le_max_left C₂ 0)
    have h1 := abs_add_le ((posSublinearSelfQI j s₂ x : ℝ) - (x.1 + s₂ * x.1 ^ (1 / (j.1 + 1))))
      (s₂ * x.1 ^ (1 / (j.1 + 1)))
    have hrew : ((posSublinearSelfQI j s₂ x : ℝ) - (x.1 + s₂ * x.1 ^ (1 / (j.1 + 1)))) +
        s₂ * x.1 ^ (1 / (j.1 + 1)) = (posSublinearSelfQI j s₂ x : ℝ) - x.1 := by ring
    rw [hrew, abs_mul, abs_of_nonneg (Real.rpow_nonneg x.2 _)] at h1
    have hsq1 : 1 ≤ Real.sqrt x.1 := by simpa using Real.sqrt_le_sqrt hx1
    have hpow : x.1 ^ (1 / (j.1 + 1)) ≤ Real.sqrt x.1 :=
      (Real.rpow_le_rpow_of_exponent_le hx1 hαj).trans_eq (Real.sqrt_eq_rpow x.1).symm
    dsimp only [K]
    nlinarith [le_max_right C₂ 0, mul_le_mul_of_nonneg_left hpow (abs_nonneg s₂)]
  obtain ⟨R, D₁, hR1, hD₁⟩ :=
    posSublinearSelfQI_comp_approx i s₁ (posSublinearSelfQI j s₂) le_rfl (by positivity) hg_sqrt
  refine ⟨R, D₁ + max C₂ 0, hR1, fun x hxR ↦ ?_⟩
  have ha := hD₁ x hxR
  have hb := (hC₂ x).trans (le_max_left C₂ 0)
  have htri := abs_add_le
    (((posSublinearSelfQI i s₁).comp (posSublinearSelfQI j s₂) x : ℝ) -
      ((posSublinearSelfQI j s₂ x : ℝ) + s₁ * x.1 ^ (1 / (i.1 + 1))))
    ((posSublinearSelfQI j s₂ x : ℝ) - (x.1 + s₂ * x.1 ^ (1 / (j.1 + 1))))
  have heq : (((posSublinearSelfQI i s₁).comp (posSublinearSelfQI j s₂) x : ℝ) -
      ((posSublinearSelfQI j s₂ x : ℝ) + s₁ * x.1 ^ (1 / (i.1 + 1)))) +
      ((posSublinearSelfQI j s₂ x : ℝ) - (x.1 + s₂ * x.1 ^ (1 / (j.1 + 1)))) =
      ((posSublinearSelfQI i s₁).comp (posSublinearSelfQI j s₂) x : ℝ) -
        (x.1 + s₂ * x.1 ^ (1 / (j.1 + 1)) + s₁ * x.1 ^ (1 / (i.1 + 1))) := by ring
  rw [heq] at htri; linarith

/-- Conjugation relation $A_t B_{i, s} A_t^{-1} = B_{i, s t^{i/(i+1)}}$ in
$\mathrm{QI}([0, \infty))$. -/
theorem posScaleQIHom_conj_posSublinearQI (t : {t : ℝ // 0 < t}) (i : Set.Ici (1 : ℝ)) (s : ℝ) :
    posScaleQIHom t * posSublinearQI i s * (posScaleQIHom t)⁻¹ =
      posSublinearQI i (s * t.1 ^ (i.1 / (i.1 + 1))) := by
  rw [← map_inv posScaleQIHom t, posScaleQIHom_def, posScaleQIHom_def, posSublinearQI_def,
    posSublinearQI_def, Metric.QuasiIsometryGroup.mk_mul_mk, Metric.QuasiIsometryGroup.mk_mul_mk,
    Metric.QuasiIsometryGroup.mk_eq_iff]
  obtain ⟨C₁, hC₁⟩ := posSublinearSelfQI_approx i s
  obtain ⟨C₂, hC₂⟩ := posSublinearSelfQI_approx i (s * t.1 ^ (i.1 / (i.1 + 1)))
  have hi1_pos : 0 < i.1 + 1 := by linarith [Set.mem_Ici.mp i.2]
  refine ⟨t.1 * max C₁ 0 + max C₂ 0, fun x ↦ ?_⟩
  let y : Set.Ici (0 : ℝ) := posScaleSelfQI t⁻¹ x
  have hy_val : y.1 = t.1⁻¹ * x.1 := rfl
  have hc2 := (hC₂ x).trans (le_max_left C₂ 0)
  have hmul_c1 := mul_le_mul_of_nonneg_left ((hC₁ y).trans (le_max_left C₁ 0)) t.2.le
  rw [← abs_of_pos t.2, ← abs_mul, mul_sub] at hmul_c1
  rw [abs_of_pos t.2] at hmul_c1
  have halg : t.1 * (y.1 + s * y.1 ^ (1 / (i.1 + 1))) =
      x.1 + s * t.1 ^ (i.1 / (i.1 + 1)) * x.1 ^ (1 / (i.1 + 1)) := by
    rw [hy_val, mul_add, mul_inv_cancel_left₀ t.2.ne',
      Real.mul_rpow (inv_nonneg.mpr t.2.le) x.2, Real.inv_rpow t.2.le, ← Real.rpow_neg t.2.le]
    have ht_exp : t.1 * t.1 ^ (-(1 / (i.1 + 1))) = t.1 ^ (i.1 / (i.1 + 1)) := by
      calc t.1 * t.1 ^ (-(1 / (i.1 + 1))) = t.1 ^ (1 : ℝ) * t.1 ^ (-(1 / (i.1 + 1))) := by
            rw [Real.rpow_one]
        _ = t.1 ^ (1 + -(1 / (i.1 + 1))) := (Real.rpow_add t.2 _ _).symm
        _ = t.1 ^ (i.1 / (i.1 + 1)) := by congr 1; field_simp [hi1_pos.ne']; ring
    calc x.1 + t.1 * (s * (t.1 ^ (-(1 / (i.1 + 1))) * x.1 ^ (1 / (i.1 + 1))))
        = x.1 + s * (t.1 * t.1 ^ (-(1 / (i.1 + 1)))) * x.1 ^ (1 / (i.1 + 1)) := by ring
      _ = x.1 + s * t.1 ^ (i.1 / (i.1 + 1)) * x.1 ^ (1 / (i.1 + 1)) := by rw [ht_exp]
  rw [halg] at hmul_c1
  rw [Subtype.dist_eq, Real.dist_eq, Metric.SelfQuasiIsometry.comp_apply,
    Metric.SelfQuasiIsometry.comp_apply, posScaleSelfQI_apply, posScaleHomeo_apply]
  change |t.1 * (posSublinearSelfQI i s y : ℝ) -
    (posSublinearSelfQI i (s * t.1 ^ (i.1 / (i.1 + 1))) x : ℝ)| ≤ t.1 * max C₁ 0 + max C₂ 0
  have htri := abs_sub_le (t.1 * (posSublinearSelfQI i s y : ℝ))
    (x.1 + s * t.1 ^ (i.1 / (i.1 + 1)) * x.1 ^ (1 / (i.1 + 1)))
    (posSublinearSelfQI i (s * t.1 ^ (i.1 / (i.1 + 1))) x : ℝ)
  rw [abs_sub_comm (x.1 + s * t.1 ^ (i.1 / (i.1 + 1)) * x.1 ^ (1 / (i.1 + 1)))] at htri
  linarith

/-- Identity relation $B_{i, 0} = 1$ in $\mathrm{QI}([0, \infty))$. -/
@[simp, grind =]
theorem posSublinearQI_zero (i : Set.Ici (1 : ℝ)) : posSublinearQI i 0 = 1 := by
  rw [posSublinearQI_def, Metric.QuasiIsometryGroup.mk_eq_one_iff]
  refine ⟨0, fun x ↦ ?_⟩
  rw [Subtype.dist_eq, Real.dist_eq, posSublinearSelfQI_apply, posSublinearHomeo_apply,
    posSublinearFun_def]
  simp

/-- Addition relation $B_{i, s_1} B_{i, s_2} = B_{i, s_1 + s_2}$ in $\mathrm{QI}([0, \infty))$. -/
theorem posSublinearQI_add (i : Set.Ici (1 : ℝ)) (s₁ s₂ : ℝ) :
    posSublinearQI i s₁ * posSublinearQI i s₂ = posSublinearQI i (s₁ + s₂) := by
  rw [posSublinearQI_def, posSublinearQI_def, posSublinearQI_def,
    Metric.QuasiIsometryGroup.mk_mul_mk, Metric.QuasiIsometryGroup.mk_eq_iff]
  obtain ⟨R, D, _, hD⟩ := posSublinearSelfQI_comp_two_approx i i s₁ s₂
  obtain ⟨C, hC⟩ := posSublinearSelfQI_approx i (s₁ + s₂)
  refine boundedDist_of_eventually_le (R := R) (B := D + max C 0) fun x hxR ↦ ?_
  have ha := hD x hxR
  have hb := (hC x).trans (le_max_left C 0)
  rw [show x.1 + s₂ * x.1 ^ (1 / (i.1 + 1)) + s₁ * x.1 ^ (1 / (i.1 + 1)) =
    x.1 + (s₁ + s₂) * x.1 ^ (1 / (i.1 + 1)) by ring] at ha
  have htri := abs_sub_le ((posSublinearSelfQI i s₁).comp (posSublinearSelfQI i s₂) x : ℝ)
    (x.1 + (s₁ + s₂) * x.1 ^ (1 / (i.1 + 1))) (posSublinearSelfQI i (s₁ + s₂) x : ℝ)
  rw [abs_sub_comm (x.1 + (s₁ + s₂) * x.1 ^ (1 / (i.1 + 1)))] at htri
  linarith

/-- Commutativity relation $B_{i, s_1} B_{j, s_2} = B_{j, s_2} B_{i, s_1}$ in
$\mathrm{QI}([0, \infty))$. -/
theorem posSublinearQI_comm (i j : Set.Ici (1 : ℝ)) (s₁ s₂ : ℝ) :
    posSublinearQI i s₁ * posSublinearQI j s₂ = posSublinearQI j s₂ * posSublinearQI i s₁ := by
  rw [posSublinearQI_def, posSublinearQI_def, Metric.QuasiIsometryGroup.mk_mul_mk,
    Metric.QuasiIsometryGroup.mk_mul_mk, Metric.QuasiIsometryGroup.mk_eq_iff]
  obtain ⟨R₁, D₁, _, hD₁⟩ := posSublinearSelfQI_comp_two_approx i j s₁ s₂
  obtain ⟨R₂, D₂, _, hD₂⟩ := posSublinearSelfQI_comp_two_approx j i s₂ s₁
  refine boundedDist_of_eventually_le (R := max R₁ R₂) (B := D₁ + D₂) fun x hxR ↦ ?_
  have ha := hD₁ x ((le_max_left R₁ R₂).trans hxR)
  have hb := hD₂ x ((le_max_right R₁ R₂).trans hxR)
  rw [show x.1 + s₁ * x.1 ^ (1 / (i.1 + 1)) + s₂ * x.1 ^ (1 / (j.1 + 1)) =
    x.1 + s₂ * x.1 ^ (1 / (j.1 + 1)) + s₁ * x.1 ^ (1 / (i.1 + 1)) by ring] at hb
  have htri := abs_sub_le ((posSublinearSelfQI i s₁).comp (posSublinearSelfQI j s₂) x : ℝ)
    (x.1 + s₂ * x.1 ^ (1 / (j.1 + 1)) + s₁ * x.1 ^ (1 / (i.1 + 1)))
    ((posSublinearSelfQI j s₂).comp (posSublinearSelfQI i s₁) x : ℝ)
  rw [abs_sub_comm (x.1 + s₂ * x.1 ^ (1 / (j.1 + 1)) + s₁ * x.1 ^ (1 / (i.1 + 1)))] at htri
  linarith

end GeneratorRelations

/-! ### Embedding `BigAffineGroup` into $\mathrm{QI}([0, \infty))$ -/

section BigAffineEmbedding

private def posSublinearGenSet : Set (Metric.QuasiIsometryGroup (Set.Ici (0 : ℝ))) :=
  {q | ∃ (i : Set.Ici (1 : ℝ)) (s : ℝ), q = posSublinearQI i s}

private noncomputable def posSublinearClosure :
    Subgroup (Metric.QuasiIsometryGroup (Set.Ici (0 : ℝ))) :=
  Subgroup.closure posSublinearGenSet

private lemma posSublinearClosure_le_sublinearQISubgroup :
    posSublinearClosure ≤ sublinearQISubgroup := by
  intro q hq
  induction hq using Subgroup.closure_induction with
  | mem _ hz => obtain ⟨i, s, rfl⟩ := hz; exact posSublinearQI_mem_sublinearQISubgroup i s
  | one => exact sublinearQISubgroup.one_mem
  | mul _ _ _ _ ih₁ ih₂ => exact sublinearQISubgroup.mul_mem ih₁ ih₂
  | inv _ _ ih => exact sublinearQISubgroup.inv_mem ih

private lemma posSublinearClosure_mul_comm_val
    {x y : Metric.QuasiIsometryGroup (Set.Ici (0 : ℝ))}
    (hx : x ∈ posSublinearClosure) (hy : y ∈ posSublinearClosure) : x * y = y * x := by
  have hgen : ∀ a ∈ posSublinearGenSet, ∀ b ∈ posSublinearClosure, a * b = b * a := by
    intro a ha b hb
    induction hb using Subgroup.closure_induction with
    | mem z hz =>
      obtain ⟨i, s₁, rfl⟩ := ha; obtain ⟨j, s₂, rfl⟩ := hz
      exact posSublinearQI_comm i j s₁ s₂
    | one => simp
    | mul u v _ _ ihu ihv => rw [← mul_assoc, ihu, mul_assoc, ihv, ← mul_assoc]
    | inv u _ ihu =>
      calc a * u⁻¹ = u⁻¹ * (u * a) * u⁻¹ := by group
        _ = u⁻¹ * (a * u) * u⁻¹ := by rw [← ihu]
        _ = u⁻¹ * a := by group
  induction hx using Subgroup.closure_induction with
  | mem a ha => exact hgen a ha y hy
  | one => simp
  | mul u v _ _ ihu ihv => rw [mul_assoc, ihv, ← mul_assoc, ihu, mul_assoc]
  | inv u _ ihu =>
    calc u⁻¹ * y = u⁻¹ * (y * u) * u⁻¹ := by group
      _ = u⁻¹ * (u * y) * u⁻¹ := by rw [← ihu]
      _ = y * u⁻¹ := by group

private noncomputable instance posSublinearClosureCommGroup : CommGroup posSublinearClosure :=
  { (inferInstance : Group posSublinearClosure) with
    mul_comm := fun x y ↦ Subtype.ext (posSublinearClosure_mul_comm_val x.2 y.2) }

private noncomputable def posSublinearCoordAddHom (i : Set.Ici (1 : ℝ)) :
    ℝ →+ Additive posSublinearClosure where
  toFun s := Additive.ofMul ⟨posSublinearQI i s, Subgroup.subset_closure ⟨i, s, rfl⟩⟩
  map_zero' := Additive.toMul.injective (Subtype.ext (posSublinearQI_zero i))
  map_add' s₁ s₂ := Additive.toMul.injective (Subtype.ext (by
    rw [toMul_add, toMul_ofMul, toMul_ofMul, toMul_ofMul]
    exact (posSublinearQI_add i s₁ s₂).symm))

private noncomputable def directSumToClosureAddHom :
    (⨁ _ : Set.Ici (1 : ℝ), ℝ) →+ Additive posSublinearClosure :=
  DirectSum.toAddMonoid posSublinearCoordAddHom

/-- Group homomorphism from `Multiplicative (⨁ _ : Set.Ici (1 : ℝ), ℝ)` to
$\mathrm{QI}([0, \infty))$ sending coordinate $(i, s)$ to `posSublinearQI i s`. -/
noncomputable def directSumToQIPos :
    Multiplicative (⨁ _ : Set.Ici (1 : ℝ), ℝ) →* Metric.QuasiIsometryGroup (Set.Ici (0 : ℝ)) where
  toFun u := (Additive.toMul (directSumToClosureAddHom (Multiplicative.toAdd u))).1
  map_one' := by simp
  map_mul' u v := by simp [toAdd_mul, map_add, toMul_add]

/-- Evaluation of `directSumToQIPos` on a single summand `DirectSum.of _ i s`. -/
@[simp, grind =]
theorem directSumToQIPos_of (i : Set.Ici (1 : ℝ)) (s : ℝ) :
    directSumToQIPos (Multiplicative.ofAdd (DirectSum.of (fun _ ↦ ℝ) i s)) =
      posSublinearQI i s := by
  change (Additive.toMul (directSumToClosureAddHom (DirectSum.of (fun _ ↦ ℝ) i s))).1 =
    posSublinearQI i s
  rw [directSumToClosureAddHom, DirectSum.toAddMonoid_of]; rfl

/-- Every element in the image of `directSumToQIPos` belongs to `sublinearQISubgroup`. -/
theorem directSumToQIPos_mem_sublinearQISubgroup
    (u : Multiplicative (⨁ _ : Set.Ici (1 : ℝ), ℝ)) :
    directSumToQIPos u ∈ sublinearQISubgroup :=
  posSublinearClosure_le_sublinearQISubgroup
    (Additive.toMul (directSumToClosureAddHom (Multiplicative.toAdd u))).2

private lemma directSumToQIPos_finset_sum_approx (F : Finset (Set.Ici (1 : ℝ)))
    (c : Set.Ici (1 : ℝ) → ℝ) (f : Metric.SelfQuasiIsometry (Set.Ici (0 : ℝ)))
    (hf : Metric.QuasiIsometryGroup.mk f =
      directSumToQIPos (Multiplicative.ofAdd (∑ i ∈ F, DirectSum.of (fun _ ↦ ℝ) i (c i)))) :
    ∃ R C : ℝ, 1 ≤ R ∧ ∀ x : Set.Ici (0 : ℝ), R ≤ x.1 →
      |(f x : ℝ) - (x.1 + ∑ i ∈ F, c i * x.1 ^ (1 / (i.1 + 1)))| ≤ C := by
  classical
  induction F using Finset.induction_on generalizing f with
  | empty =>
    rw [Finset.sum_empty, ofAdd_zero, map_one, Metric.QuasiIsometryGroup.mk_eq_one_iff] at hf
    obtain ⟨B, hB⟩ := hf
    refine ⟨1, B, le_rfl, fun x _ ↦ ?_⟩
    simpa only [Finset.sum_empty, add_zero, Subtype.dist_eq, Real.dist_eq, _root_.id_eq] using hB x
  | @insert a F ha ih =>
    rw [Finset.sum_insert ha, ofAdd_add, map_mul, directSumToQIPos_of] at hf
    obtain ⟨g, hg⟩ := Metric.QuasiIsometryGroup.exists_rep
      (directSumToQIPos (Multiplicative.ofAdd (∑ i ∈ F, DirectSum.of (fun _ ↦ ℝ) i (c i))))
    obtain ⟨RF, CF, hRF1, hCF⟩ := ih g hg
    let K : ℝ := max CF 0 + ∑ i ∈ F, |c i|
    have hK : 0 ≤ K := add_nonneg (le_max_right _ _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have hg_sqrt : ∀ x : Set.Ici (0 : ℝ), RF ≤ x.1 →
        |(g x : ℝ) - x.1| ≤ K * Real.sqrt x.1 := fun x hxRF ↦ by
      have hx1 : 1 ≤ x.1 := hRF1.trans hxRF
      have hc := (hCF x hxRF).trans (le_max_left CF 0)
      have h1 := abs_add_le
        ((g x : ℝ) - (x.1 + ∑ i ∈ F, c i * x.1 ^ (1 / (i.1 + 1))))
        (∑ i ∈ F, c i * x.1 ^ (1 / (i.1 + 1)))
      have hrew : ((g x : ℝ) - (x.1 + ∑ i ∈ F, c i * x.1 ^ (1 / (i.1 + 1)))) +
          (∑ i ∈ F, c i * x.1 ^ (1 / (i.1 + 1))) = (g x : ℝ) - x.1 := by ring
      rw [hrew] at h1
      have hsum_le : |∑ i ∈ F, c i * x.1 ^ (1 / (i.1 + 1))| ≤
          (∑ i ∈ F, |c i|) * Real.sqrt x.1 := by
        calc |∑ i ∈ F, c i * x.1 ^ (1 / (i.1 + 1))|
            ≤ ∑ i ∈ F, |c i * x.1 ^ (1 / (i.1 + 1))| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i ∈ F, |c i| * Real.sqrt x.1 := Finset.sum_le_sum fun i _ ↦ by
              have hi1 : 2 ≤ i.1 + 1 := by linarith [Set.mem_Ici.mp i.2]
              have hα : 1 / (i.1 + 1) ≤ (1 / 2 : ℝ) := one_div_le_one_div_of_le (by norm_num) hi1
              rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg x.2 _)]
              exact mul_le_mul_of_nonneg_left
                ((Real.rpow_le_rpow_of_exponent_le hx1 hα).trans_eq (Real.sqrt_eq_rpow x.1).symm)
                (abs_nonneg _)
          _ = (∑ i ∈ F, |c i|) * Real.sqrt x.1 := (Finset.sum_mul _ _ _).symm
      have hsq1 : 1 ≤ Real.sqrt x.1 := by simpa using Real.sqrt_le_sqrt hx1
      dsimp only [K]; nlinarith [le_max_right CF 0]
    obtain ⟨R', D, hR'1, hD⟩ := posSublinearSelfQI_comp_approx a (c a) g hRF1 hK hg_sqrt
    rw [← hg, posSublinearQI_def, Metric.QuasiIsometryGroup.mk_mul_mk,
      Metric.QuasiIsometryGroup.mk_eq_iff] at hf
    obtain ⟨B, hB⟩ := hf
    refine ⟨max R' RF, B + D + CF, hR'1.trans (le_max_left _ _), fun x hxR ↦ ?_⟩
    have hbx := hB x; rw [Subtype.dist_eq, Real.dist_eq] at hbx
    have hdx := hD x ((le_max_left R' RF).trans hxR)
    have hcfx := hCF x ((le_max_right R' RF).trans hxR)
    rw [Finset.sum_insert ha]
    have htri1 := abs_add_le ((f x : ℝ) - ((posSublinearSelfQI a (c a)).comp g x : ℝ))
      (((posSublinearSelfQI a (c a)).comp g x : ℝ) - ((g x : ℝ) + c a * x.1 ^ (1 / (a.1 + 1))))
    have htri2 := abs_add_le
      (((f x : ℝ) - ((posSublinearSelfQI a (c a)).comp g x : ℝ)) +
        (((posSublinearSelfQI a (c a)).comp g x : ℝ) - ((g x : ℝ) + c a * x.1 ^ (1 / (a.1 + 1)))))
      ((g x : ℝ) - (x.1 + ∑ i ∈ F, c i * x.1 ^ (1 / (i.1 + 1))))
    have heq : (((f x : ℝ) - ((posSublinearSelfQI a (c a)).comp g x : ℝ)) +
        (((posSublinearSelfQI a (c a)).comp g x : ℝ) - ((g x : ℝ) + c a * x.1 ^ (1 / (a.1 + 1))))) +
        ((g x : ℝ) - (x.1 + ∑ i ∈ F, c i * x.1 ^ (1 / (i.1 + 1)))) =
        (f x : ℝ) -
          (x.1 + (c a * x.1 ^ (1 / (a.1 + 1)) + ∑ i ∈ F, c i * x.1 ^ (1 / (i.1 + 1)))) := by ring
    rw [heq] at htri2; linarith

private lemma tendsto_finset_sum_zero {α : Type*} (S : Finset α) {f : α → ℝ → ℝ}
    (hf : ∀ a ∈ S, Tendsto (f a) atTop (𝓝 0)) :
    Tendsto (fun x : ℝ ↦ ∑ a ∈ S, f a x) atTop (𝓝 0) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have h1 := hf a (Finset.mem_insert_self a S)
    have h2 := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    simpa [Finset.sum_insert ha] using h1.add h2

/-- `directSumToQIPos` is injective: distinct finite combinations of fractional-power perturbations
define distinct classes in $\mathrm{QI}([0, \infty))$. -/
theorem injective_directSumToQIPos : Function.Injective directSumToQIPos := by
  classical
  refine (injective_iff_map_eq_one directSumToQIPos).mpr fun u hu ↦ ?_
  let v : ⨁ _ : Set.Ici (1 : ℝ), ℝ := Multiplicative.toAdd u
  suffices hv0 : v = 0 by exact Multiplicative.toAdd.injective (hv0.trans toAdd_one.symm)
  by_contra hv_ne
  let F : Finset (Set.Ici (1 : ℝ)) := v.support
  have hv_sum : (∑ i ∈ F, DirectSum.of (fun _ ↦ ℝ) i (v i)) = v := DirectSum.sum_support_of v
  have hF_ne : F.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact hv_ne (by rw [← hv_sum, hemp, Finset.sum_empty])
  let i₀ : Set.Ici (1 : ℝ) := F.min' hF_ne
  have hi₀_mem : i₀ ∈ F := F.min'_mem hF_ne
  have hvi₀ : v i₀ ≠ 0 := DFinsupp.mem_support_iff.mp hi₀_mem
  have hu_sum : directSumToQIPos
      (Multiplicative.ofAdd (∑ i ∈ F, DirectSum.of (fun _ ↦ ℝ) i (v i))) =
      Metric.QuasiIsometryGroup.mk (Metric.SelfQuasiIsometry.id (Set.Ici (0 : ℝ))) := by
    rw [hv_sum, ofAdd_toAdd, hu, Metric.QuasiIsometryGroup.one_eq_mk_id]
  obtain ⟨R, C, hR1, hC⟩ := directSumToQIPos_finset_sum_approx F (fun i ↦ v i)
    (Metric.SelfQuasiIsometry.id (Set.Ici (0 : ℝ))) hu_sum.symm
  let α₀ : ℝ := 1 / (i₀.1 + 1)
  have hi₀_pos : 0 < i₀.1 + 1 := by linarith [Set.mem_Ici.mp i₀.2]
  have hα₀_pos : 0 < α₀ := div_pos zero_lt_one hi₀_pos
  have htend_zero : Tendsto (fun x : ℝ ↦
      (∑ i ∈ F, v i * x ^ (1 / (i.1 + 1))) / x ^ α₀) atTop (𝓝 0) := by
    have hupper : Tendsto (fun x : ℝ ↦ max C 0 * x ^ (-α₀)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hα₀_pos).const_mul (max C 0)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hupper)
    filter_upwards [eventually_ge_atTop R] with x hxR
    have hx0 : 0 ≤ x := by linarith
    have hx_pos : 0 < x := by linarith
    have hcx := (hC ⟨x, Set.mem_Ici.mpr hx0⟩ hxR).trans (le_max_left C 0)
    rw [Metric.SelfQuasiIsometry.id_apply] at hcx
    change |x - (x + ∑ i ∈ F, v i * x ^ (1 / (i.1 + 1)))| ≤ max C 0 at hcx
    rw [sub_add_cancel_left, abs_neg] at hcx
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hx_pos α₀)]
    calc |∑ i ∈ F, v i * x ^ (1 / (i.1 + 1))| / x ^ α₀
        ≤ max C 0 / x ^ α₀ := div_le_div_of_nonneg_right hcx (Real.rpow_nonneg hx0 α₀)
      _ = max C 0 * x ^ (-α₀) := by rw [div_eq_mul_inv, Real.rpow_neg hx0]
  have htend_vi₀ : Tendsto (fun x : ℝ ↦
      (∑ i ∈ F, v i * x ^ (1 / (i.1 + 1))) / x ^ α₀) atTop (𝓝 (v i₀)) := by
    have hrest : Tendsto (fun x : ℝ ↦
        v i₀ + ∑ j ∈ F.erase i₀, v j * x ^ (1 / (j.1 + 1) - α₀)) atTop (𝓝 (v i₀)) := by
      have hsum0 : Tendsto (fun x : ℝ ↦
          ∑ j ∈ F.erase i₀, v j * x ^ (1 / (j.1 + 1) - α₀)) atTop (𝓝 0) :=
        tendsto_finset_sum_zero (F.erase i₀) fun j hj ↦ by
          obtain ⟨hjne, hjF⟩ := Finset.mem_erase.mp hj
          have hij_lt : i₀.1 < j.1 := Subtype.coe_lt_coe.mpr
            (lt_of_le_of_ne (F.min'_le j hjF) hjne.symm)
          have hexp_lt : 1 / (j.1 + 1) < α₀ := one_div_lt_one_div_of_lt hi₀_pos (by linarith)
          simpa [neg_sub] using (tendsto_rpow_neg_atTop (sub_pos.mpr hexp_lt)).const_mul (v j)
      simpa using tendsto_const_nhds.add hsum0
    refine hrest.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
    have hx_pos : 0 < x := by linarith
    rw [← Finset.add_sum_erase _ _ hi₀_mem, add_div, Finset.sum_div,
      mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hx_pos α₀).ne']
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_div_assoc, ← Real.rpow_sub hx_pos]
  exact hvi₀ (tendsto_nhds_unique htend_vi₀ htend_zero)

private lemma directSumToQIPos_bigAffineAct (t : {t : ℝ // 0 < t})
    (n : Multiplicative (⨁ _ : Set.Ici (1 : ℝ), ℝ)) :
    directSumToQIPos (bigAffineAct t n) =
      posScaleQIHom t * directSumToQIPos n * (posScaleQIHom t)⁻¹ := by
  let v : ⨁ _ : Set.Ici (1 : ℝ), ℝ := Multiplicative.toAdd n
  suffices hv : directSumToQIPos (bigAffineAct t (Multiplicative.ofAdd v)) =
      posScaleQIHom t * directSumToQIPos (Multiplicative.ofAdd v) * (posScaleQIHom t)⁻¹ by
    simpa [v] using hv
  induction v using DirectSum.induction_on with
  | zero => simp
  | of i s =>
    have hact : bigAffineAct t (Multiplicative.ofAdd (DirectSum.of (fun _ ↦ ℝ) i s)) =
        Multiplicative.ofAdd (DirectSum.of (fun _ ↦ ℝ) i (s * t.1 ^ (i.1 / (i.1 + 1)))) := by
      rw [bigAffineAct_def, toAdd_ofAdd, DirectSum.map_of]
      congr 2; change t.1 ^ (i.1 / (i.1 + 1)) * s = s * t.1 ^ (i.1 / (i.1 + 1)); ring
    rw [hact, directSumToQIPos_of, directSumToQIPos_of, posScaleQIHom_conj_posSublinearQI]
  | add x y ihx ihy =>
    rw [ofAdd_add, map_mul, map_mul, map_mul, ihx, ihy]; group

/-- Group homomorphism embedding `BigAffineGroup` into $\mathrm{QI}([0, \infty))$. -/
noncomputable def bigAffineToQIPos :
    BigAffineGroup →* Metric.QuasiIsometryGroup (Set.Ici (0 : ℝ)) :=
  SemidirectProduct.lift directSumToQIPos posScaleQIHom fun t ↦
    MonoidHom.ext fun n ↦ directSumToQIPos_bigAffineAct t n

/-- Evaluation of `bigAffineToQIPos` on the normal direct-sum factor. -/
@[simp, grind =]
theorem bigAffineToQIPos_inl (u : Multiplicative (⨁ _ : Set.Ici (1 : ℝ), ℝ)) :
    bigAffineToQIPos (SemidirectProduct.inl u) = directSumToQIPos u :=
  SemidirectProduct.lift_inl _ _ _ u

/-- Evaluation of `bigAffineToQIPos` on the positive-dilation factor. -/
@[simp, grind =]
theorem bigAffineToQIPos_inr (t : {t : ℝ // 0 < t}) :
    bigAffineToQIPos (SemidirectProduct.inr t) = posScaleQIHom t :=
  SemidirectProduct.lift_inr _ _ _ t

/-- Decomposition formula for `bigAffineToQIPos` into its normal and dilation factors. -/
theorem bigAffineToQIPos_apply (g : BigAffineGroup) :
    bigAffineToQIPos g = directSumToQIPos g.left * posScaleQIHom g.right := by
  conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right g]
  rw [map_mul, bigAffineToQIPos_inl, bigAffineToQIPos_inr]

/-- Evaluation of `bigAffineToQIPos` on `bigAffineA t`. -/
@[simp, grind =]
theorem bigAffineToQIPos_bigAffineA (t : {t : ℝ // 0 < t}) :
    bigAffineToQIPos (bigAffineA t) = posScaleQIHom t := by
  rw [bigAffineA_def, bigAffineToQIPos_inr]

/-- Evaluation of `bigAffineToQIPos` on `bigAffineB i s`. -/
@[simp, grind =]
theorem bigAffineToQIPos_bigAffineB (i : Set.Ici (1 : ℝ)) (s : ℝ) :
    bigAffineToQIPos (bigAffineB i s) = posSublinearQI i s := by
  rw [bigAffineB_def, bigAffineToQIPos_inl, directSumToQIPos_of]

/-- Evaluation of `bigAffineToQIPos` along `expToBigAffine`. -/
theorem bigAffineToQIPos_expToBigAffine (a : ℝ) :
    bigAffineToQIPos (expToBigAffine (Multiplicative.ofAdd a)) =
      posScaleQIHom ⟨Real.exp a, Real.exp_pos a⟩ := by
  rw [expToBigAffine_apply, bigAffineToQIPos_bigAffineA]

/-- `bigAffineToQIPos` is injective: $\mathbb{R}_{>0} \ltimes \bigoplus_{i \ge 1} \mathbb{R}$
embeds as a subgroup of $\mathrm{QI}([0, \infty))$. -/
theorem injective_bigAffineToQIPos : Function.Injective bigAffineToQIPos := by
  refine (injective_iff_map_eq_one bigAffineToQIPos).mpr fun g hg ↦ ?_
  rw [bigAffineToQIPos_apply] at hg
  have hmem : posScaleQIHom g.right ∈ sublinearQISubgroup := by
    rw [eq_inv_of_mul_eq_one_right hg]
    exact sublinearQISubgroup.inv_mem (directSumToQIPos_mem_sublinearQISubgroup g.left)
  have hright : g.right = 1 := (posScaleQIHom_mem_sublinearQISubgroup_iff g.right).mp hmem
  rw [hright, map_one, mul_one] at hg
  exact SemidirectProduct.ext
    (injective_directSumToQIPos (hg.trans directSumToQIPos.map_one.symm)) hright

end BigAffineEmbedding

end Papers.arxiv_2202_04911

end
