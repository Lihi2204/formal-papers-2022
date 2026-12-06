module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Ruzhansky, Anjali Shriwastawa,
   Bankteshwar Tiwari, "Hardy inequalities on metric measure spaces, IV: The case $p=1$",
   arXiv:2212.07236 (v1), https://arxiv.org/abs/2212.07236, DOI:
   https://doi.org/10.1515/forum-2023-0319. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.CartanHadamardPolar
public import PaperLib.MeasureTheory.Integral.PolarHardy.CartanHadamard
public import PaperLib.MeasureTheory.Integral.PolarHardy.Endpoint

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Hyperbolic Spaces and Constant-Curvature Cartan--Hadamard Manifolds

Formalizes Sections 3.2(b) and 3.2(c) of Ruzhansky--Shriwastawa--Tiwari (`arXiv:2212.07236v1`,
compiled `main.tex` lines 379--443, stopping before `\end{document}` at line 645), under standard
Lean axioms:
- **Section 3.2(b)**: sharp repaired Corollary 3.4 (`HyperbolicHardyCond`) and best constants for
  power-$\sinh$ weights on $\mathbb{H}^n$ (`TauCeti.Mostow.HypSpace m`, $n = m + 1 \ge 1$), plus
  boundary counterexamples at $(\alpha, \beta) = (0, \frac{n-1}{q})$ and $(0, \frac{n}{q})$.
- **Section 3.2(c)**: sharp parameter characterizations and best constants on Cartan--Hadamard
  manifolds of constant sectional curvature $-b$ ($b = 0$ and $b > 0$), instantiated on
  `EuclideanSpace ℝ (Fin (d + 1))` and `TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d _)`.
-/

public section

namespace Papers.arxiv_2212_07236

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set
open TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Real Topology

/-! ### 1. Sharp Parameter Predicates and One-Dimensional `sinh` Endpoint Analysis -/

/-- Exact necessary and sufficient parameter condition for the weighted $p = 1$, $1 \le q < \infty$
radial Hardy inequality with weights $(\sinh |x|_a)^{-\beta q}$ and $(\sinh |x|_a)^\alpha$ on a
hyperbolic space of dimension `n ≥ 1` (repaired Corollary 3.4). -/
def HyperbolicHardyCond (n : ℕ) (q α β : ℝ) : Prop :=
  (0 < -β * q + n ∧ α ≤ 0 ∧ ((n : ℝ) - 1) / q < β ∧ ((n : ℝ) - 1) / q ≤ α + β) ∨
  (-β * q + n = 0 ∧ α < 0 ∧ ((n : ℝ) - 1) / q ≤ α + β) ∨
  (-β * q + n < 0 ∧ α ≤ 0 ∧ ((n : ℝ) - 1) / q ≤ α + β ∧ α + β ≤ (n : ℝ) / q)

/-- Unfolding lemma for `HyperbolicHardyCond`. -/
theorem hyperbolicHardyCond_iff (n : ℕ) (q α β : ℝ) :
    HyperbolicHardyCond n q α β ↔
      (0 < -β * q + n ∧ α ≤ 0 ∧ ((n : ℝ) - 1) / q < β ∧ ((n : ℝ) - 1) / q ≤ α + β) ∨
      (-β * q + n = 0 ∧ α < 0 ∧ ((n : ℝ) - 1) / q ≤ α + β) ∨
      (-β * q + n < 0 ∧ α ≤ 0 ∧ ((n : ℝ) - 1) / q ≤ α + β ∧ α + β ≤ (n : ℝ) / q) :=
  Iff.rfl

/-- Exact necessary and sufficient parameter condition for the weighted $p = 1$, $1 \le q < \infty$
power-weight radial Hardy inequality on a flat (`b = 0`) Cartan--Hadamard manifold of dimension
`n ≥ 1`. -/
def FlatCartanHadamardHardyCond (n : ℕ) (q α β : ℝ) : Prop :=
  (n : ℝ) < β * q ∧ α < 0 ∧ α + β = (n : ℝ) / q

/-- Unfolding lemma for `FlatCartanHadamardHardyCond`. -/
theorem flatCartanHadamardHardyCond_iff (n : ℕ) (q α β : ℝ) :
    FlatCartanHadamardHardyCond n q α β ↔ (n : ℝ) < β * q ∧ α < 0 ∧ α + β = (n : ℝ) / q :=
  Iff.rfl

section OneDimHelpers
private lemma hyperbolicCond_iff_conj {n : ℕ} {q α β : ℝ} (hq : 0 < q) :
    HyperbolicHardyCond n q α β ↔
      α ≤ 0 ∧ -β * q + ((n : ℝ) - 1) < 0 ∧ ((n : ℝ) - 1) / q ≤ α + β ∧
        (-β * q + n = 0 → α < 0) ∧ (-β * q + n < 0 → α + β ≤ (n : ℝ) / q) := by
  have hβ_iff : ((n : ℝ) - 1) / q < β ↔ -β * q + ((n : ℝ) - 1) < 0 := by
    rw [div_lt_iff₀ hq]; constructor <;> intro h <;> linarith
  constructor
  · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩)
    · exact ⟨h2, hβ_iff.mp h3, h4, fun h0 ↦ absurd h0 h1.ne', fun hlt ↦ absurd hlt h1.not_gt⟩
    · have hβ : ((n : ℝ) - 1) / q < β := by rw [div_lt_iff₀ hq]; linarith
      exact ⟨h2.le, hβ_iff.mp hβ, h3, fun _ ↦ h2, fun hlt ↦ absurd hlt h1.not_lt⟩
    · have hβ : ((n : ℝ) - 1) / q < β := by rw [div_lt_iff₀ hq]; linarith
      exact ⟨h2, hβ_iff.mp hβ, h3, fun h0 ↦ absurd h0 h1.ne, fun _ ↦ h4⟩
  · rintro ⟨hα, hβ, hsum, hzero, hneg⟩
    rcases lt_trichotomy (-β * q + n) 0 with hlt | heq | hgt
    · exact Or.inr (Or.inr ⟨hlt, hα, hsum, hneg hlt⟩)
    · exact Or.inr (Or.inl ⟨heq, hzero heq, hsum⟩)
    · exact Or.inl ⟨hgt, hα, hβ_iff.mpr hβ, hsum⟩
private lemma toNNReal_lt_top_witness {x : ℝ≥0∞} (hx : x < ⊤) : ∃ M : ℝ≥0, (M : ℝ≥0∞) < ⊤ ∧ x ≤ M :=
  ⟨x.toNNReal, ENNReal.coe_lt_top, le_of_eq (ENNReal.coe_toNNReal hx.ne).symm⟩
private lemma ofReal_le_coe_nnreal_le {x : ℝ} {M : ℝ≥0} (h : ENNReal.ofReal x ≤ M) : x ≤ M := by
  rwa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg M)] at h
private lemma r_le_sinh_of_nonneg {r : ℝ} (hr : 0 ≤ r) : r ≤ Real.sinh r := by
  have hmono : MonotoneOn (fun t : ℝ ↦ Real.sinh t - t) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (Real.continuous_sinh.sub continuous_id).continuousOn
      (Real.differentiable_sinh.sub differentiable_id).differentiableOn fun x _ ↦ by
        change 0 ≤ deriv (Real.sinh - id) x
        rw [((Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)).deriv]; linarith [Real.one_le_cosh x]
  simpa using hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hr) hr
private lemma sinh_pos_of_pos {r : ℝ} (hr : 0 < r) : 0 < Real.sinh r :=
  lt_of_lt_of_le hr (r_le_sinh_of_nonneg hr.le)
private lemma sinh_le_two_mul_of_mem_Icc {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Real.sinh r ≤ 2 * r := by
  have h16 : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
  have hexp_neg1 : (5 / 6 : ℝ) ^ 6 ≤ Real.exp (-1) :=
    (pow_le_pow_left₀ (by norm_num) h16 6).trans_eq (by rw [← Real.exp_nat_mul]; norm_num)
  have hexp1 : Real.exp 1 < 3 := by
    have hprod : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  have hmono : MonotoneOn (fun t : ℝ ↦ 2 * t - Real.sinh t) (Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      ((continuous_const.mul continuous_id).sub Real.continuous_sinh).continuousOn
      (((differentiable_const 2).mul differentiable_id).sub
        Real.differentiable_sinh).differentiableOn fun x hx ↦ by
        have hx' : x ∈ Icc (0 : ℝ) 1 := interior_subset hx
        change 0 ≤ deriv ((fun y ↦ 2 * id y) - Real.sinh) x
        rw [(((hasDerivAt_id x).const_mul 2).sub (Real.hasDerivAt_sinh x)).deriv, Real.cosh_eq]
        have he1 : Real.exp x ≤ Real.exp 1 := Real.exp_le_exp.mpr hx'.2
        have he2 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hx'.1]); linarith
  simpa using hmono ⟨le_rfl, zero_le_one⟩ ⟨hr0, hr1⟩ hr0
private lemma sinh_le_half_exp (r : ℝ) : Real.sinh r ≤ (1 / 2) * Real.exp r := by
  have := Real.exp_pos (-r); rw [Real.sinh_eq]; linarith
private lemma exp_sub_le_sinh_of_le {R r : ℝ} (hr : R ≤ r) :
    ((1 - Real.exp (-2 * R)) / 2) * Real.exp r ≤ Real.sinh r := by
  have h1 : Real.exp (-2 * r) ≤ Real.exp (-2 * R) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (-r) = Real.exp (-2 * r) * Real.exp r := by rw [← Real.exp_add]; ring_nf
  rw [Real.sinh_eq, h2]; nlinarith [Real.exp_pos r]
private lemma essSup_Ioo_of_right_continuous {f : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hfR : 0 < f R) (hmono : ∀ r ∈ Ioo (0 : ℝ) R, f r ≤ f R) (hcont : ContinuousAt f R) :
    essSup (fun r : ℝ ↦ ENNReal.ofReal (f r)) (volume.restrict (Ioo 0 R)) =
      ENNReal.ofReal (f R) := by
  refine le_antisymm (essSup_le_of_ae_le _ ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦
    ENNReal.ofReal_le_ofReal (hmono r hr))) ?_
  by_contra hlt; rw [not_le] at hlt
  set c := essSup (fun r : ℝ ↦ ENNReal.ofReal (f r)) (volume.restrict (Ioo 0 R)); set t := c.toReal
  have ht_lt : t < f R := by
    rw [← ENNReal.ofReal_toReal (lt_trans hlt ENNReal.ofReal_lt_top).ne] at hlt
    exact (ENNReal.ofReal_lt_ofReal_iff hfR).mp hlt
  obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.mp hcont (f R - t) (sub_pos.mpr ht_lt)
  set r₀ := max (R / 2) (R - δ / 2)
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le (half_pos hR) (le_max_left _ _)
  have hr₀_lt : r₀ < R := max_lt (half_lt_self hR) (by linarith)
  have hsub : Ioo r₀ R ⊆ Ioo 0 R ∩ {r : ℝ | c < ENNReal.ofReal (f r)} := fun r hr ↦ by
    refine ⟨⟨hr₀_pos.trans hr.1, hr.2⟩, ?_⟩
    have hr_gt : R - δ / 2 < r := (le_max_right _ _).trans_lt hr.1
    have habs := hδ (by rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr.2)]; linarith)
    rw [Real.dist_eq] at habs; have ht_lt_r : t < f r := by linarith [(abs_lt.mp habs).1]
    rw [← ENNReal.ofReal_toReal (lt_trans hlt ENNReal.ofReal_lt_top).ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg ht_lt_r)).mpr ht_lt_r
  have hmeas0 : volume (Ioo r₀ R) = 0 := by
    have h0 : (volume.restrict (Ioo 0 R)) {r : ℝ | c < ENNReal.ofReal (f r)} = 0 :=
      meas_essSup_lt (f := fun r : ℝ ↦ ENNReal.ofReal (f r)) (μ := volume.restrict (Ioo 0 R))
    rw [Measure.restrict_apply' measurableSet_Ioo, inter_comm] at h0
    exact measure_mono_null hsub h0
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_nonpos] at hmeas0; exact hr₀_lt.not_ge hmeas0
private lemma essSup_Ioo_eq_top_of_unbound {f : ℝ → ℝ≥0∞} {R : ℝ} (_hR : 0 < R)
    (hub : ∀ M : ℝ≥0, ∃ δ ∈ Ioo 0 R, ∀ r ∈ Ioo 0 δ, (M : ℝ≥0∞) < f r) :
    essSup f (volume.restrict (Ioo 0 R)) = ⊤ := by
  rw [essSup_eq_sInf, sInf_eq_top]; intro a ha; by_contra htop
  obtain ⟨δ, hδ, hgt⟩ := hub (a.toNNReal + 1)
  have hsub : Ioo 0 δ ⊆ Ioo 0 R ∩ {r : ℝ | a < f r} := fun r hr ↦ ⟨⟨hr.1, hr.2.trans hδ.2⟩,
    lt_of_lt_of_le (by rw [← ENNReal.coe_toNNReal htop]; exact_mod_cast lt_add_one _)
      (hgt r hr).le⟩
  have hmeas0 : volume (Ioo 0 δ) = 0 := by
    simp only [Set.mem_ofPred_eq, Measure.restrict_apply' measurableSet_Ioo, inter_comm] at ha
    exact measure_mono_null hsub ha
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_nonpos] at hmeas0; exact hδ.1.not_ge hmeas0
private lemma essSup_Ioo_sinh_neg_alpha {α R : ℝ} (hα : α ≤ 0) (hR : 0 < R) :
    essSup (fun r : ℝ ↦ (ENNReal.ofReal (Real.sinh r ^ α))⁻¹) (volume.restrict (Ioo 0 R)) =
      ENNReal.ofReal (Real.sinh R ^ (-α)) := by
  have hae : (fun r : ℝ ↦ (ENNReal.ofReal (Real.sinh r ^ α))⁻¹) =ᵐ[volume.restrict (Ioo 0 R)]
      fun r : ℝ ↦ ENNReal.ofReal (Real.sinh r ^ (-α)) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ by
      dsimp only; rw [Real.rpow_neg (sinh_pos_of_pos hr.1).le,
        ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos (sinh_pos_of_pos hr.1) _)]
  rw [essSup_congr_ae hae]
  exact essSup_Ioo_of_right_continuous hR (Real.rpow_pos_of_pos (sinh_pos_of_pos hR) _)
    (fun r hr ↦ Real.rpow_le_rpow (sinh_pos_of_pos hr.1).le (Real.sinh_le_sinh.mpr hr.2.le)
      (neg_nonneg.mpr hα))
    ((Real.continuousAt_rpow_const _ _ (Or.inl (sinh_pos_of_pos hR).ne')).comp
      Real.continuous_sinh.continuousAt)
private lemma essSup_Ioo_sinh_pos_alpha {α R : ℝ} (hα : 0 < α) (hR : 0 < R) :
    essSup (fun r : ℝ ↦ (ENNReal.ofReal (Real.sinh r ^ α))⁻¹) (volume.restrict (Ioo 0 R)) = ⊤ := by
  refine essSup_Ioo_eq_top_of_unbound hR fun M ↦ ?_
  set M' : ℝ := (M : ℝ) + 1; have hM' : 0 < M' := add_pos_of_nonneg_of_pos M.coe_nonneg zero_lt_one
  set δ := min (min (R / 2) 1) (M' ^ (-(1 / α)) / 2)
  refine ⟨δ, ⟨lt_min (lt_min (half_pos hR) zero_lt_one) (half_pos (Real.rpow_pos_of_pos hM' _)),
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hR)⟩, fun r hr ↦ ?_⟩
  have hsinh_lt : Real.sinh r < M' ^ (-(1 / α)) := by
    have h1 := sinh_le_two_mul_of_mem_Icc hr.1.le
      (hr.2.le.trans ((min_le_left _ _).trans (min_le_right _ _)))
    linarith [hr.2.trans_le (min_le_right _ _)]
  have hpow_gt : (M : ℝ) < (Real.sinh r ^ α)⁻¹ := by
    have h1 : Real.sinh r ^ α < (M' ^ (-(1 / α))) ^ α :=
      Real.rpow_lt_rpow (sinh_pos_of_pos hr.1).le hsinh_lt hα
    rw [← Real.rpow_mul hM'.le, neg_mul, one_div_mul_cancel hα.ne', Real.rpow_neg_one] at h1
    exact lt_trans (lt_add_one _)
      ((lt_inv_comm₀ (Real.rpow_pos_of_pos (sinh_pos_of_pos hr.1) _) hM').mp h1)
  rw [← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos (sinh_pos_of_pos hr.1) _),
    ← ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr
    (Real.rpow_pos_of_pos (sinh_pos_of_pos hr.1) _))).mpr hpow_gt
private noncomputable def sinhTail (s R : ℝ) : ℝ≥0∞ :=
  ∫⁻ r in Ioi R, ENNReal.ofReal (Real.sinh r ^ s)
private lemma sinhTail_pos {s R : ℝ} (hR : 0 < R) : 0 < sinhTail s R := by
  have hm : Measurable (fun r : ℝ ↦ ENNReal.ofReal (Real.sinh r ^ s)) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_sinh.measurable.pow_const s)
  rw [sinhTail, lintegral_pos_iff_support hm]
  exact lt_of_lt_of_le (by simp) (measure_mono fun r (hr : r ∈ Ioi R) ↦ by
    simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact Real.rpow_pos_of_pos (sinh_pos_of_pos (hR.trans hr)) _)
private lemma sinhTail_eq_top_of_nonneg {s R : ℝ} (hs : 0 ≤ s) (hR : 0 < R) : sinhTail s R = ⊤ := by
  unfold sinhTail
  have hc : 0 < ENNReal.ofReal (Real.sinh R ^ s) :=
    ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (sinh_pos_of_pos hR) _)
  have hle : ∫⁻ _ in Ioi R, ENNReal.ofReal (Real.sinh R ^ s) ≤
      ∫⁻ r in Ioi R, ENNReal.ofReal (Real.sinh r ^ s) :=
    setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun r hr ↦ ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (sinh_pos_of_pos hR).le (Real.sinh_le_sinh.mpr hr.le) hs))
  rw [setLIntegral_const, Real.volume_Ioi, ENNReal.mul_top hc.ne'] at hle; exact top_unique hle
private lemma lintegral_Ioi_exp_mul {s R : ℝ} (hs : s < 0) :
    ∫⁻ r in Ioi R, ENNReal.ofReal (Real.exp (s * r)) =
      ENNReal.ofReal (Real.exp (s * R) / (-s)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi hs R)
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le), integral_exp_mul_Ioi hs R]; congr 1; ring
private lemma sinhTail_ge_exp_of_neg {s R : ℝ} (hs : s < 0) (hR : 0 < R) :
    ENNReal.ofReal ((1 / 2 : ℝ) ^ s * (Real.exp (s * R) / (-s))) ≤ sinhTail s R := by
  unfold sinhTail
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _), ← lintegral_Ioi_exp_mul hs,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun r hr ↦ ?_)
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]; refine ENNReal.ofReal_le_ofReal ?_
  have h1 := Real.rpow_le_rpow_of_nonpos (sinh_pos_of_pos (hR.trans hr)) (sinh_le_half_exp r) hs.le
  rwa [Real.mul_rpow (by norm_num) (Real.exp_pos r).le, ← Real.exp_mul, mul_comm r s] at h1
private lemma sinhTail_le_exp_of_neg {s R : ℝ} (hs : s < 0) (hR : 0 < R) :
    sinhTail s R ≤
      ENNReal.ofReal (((1 - Real.exp (-2 * R)) / 2) ^ s * (Real.exp (s * R) / (-s))) := by
  have hc : 0 < (1 - Real.exp (-2 * R)) / 2 := by
    have : Real.exp (-2 * R) < 1 := Real.exp_lt_one_iff.mpr (by linarith); linarith
  unfold sinhTail
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _), ← lintegral_Ioi_exp_mul hs,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun r hr ↦ ?_)
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _)]; refine ENNReal.ofReal_le_ofReal ?_
  have h1 := Real.rpow_le_rpow_of_nonpos
    (mul_pos hc (Real.exp_pos r)) (exp_sub_le_sinh_of_le hr.le) hs.le
  rwa [Real.mul_rpow hc.le (Real.exp_pos r).le, ← Real.exp_mul, mul_comm r s] at h1
private lemma sinhTail_split {s R : ℝ} (hR : R ≤ 1) :
    sinhTail s R = (∫⁻ r in Ioc R 1, ENNReal.ofReal (Real.sinh r ^ s)) + sinhTail s 1 := by
  unfold sinhTail
  rw [← Ioc_union_Ioi_eq_Ioi hR, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
private lemma sinhTail_lt_top_of_neg {s R : ℝ} (hs : s < 0) (hR : 0 < R) : sinhTail s R < ⊤ :=
  (sinhTail_le_exp_of_neg hs hR).trans_lt ENNReal.ofReal_lt_top
private lemma lintegral_Ioc_sinh_rpow_bounds {s R : ℝ} (hs : s < 0) (hR0 : 0 < R) :
    (∫⁻ r in Ioc R 1, ENNReal.ofReal (2 ^ s * r ^ s)) ≤
      (∫⁻ r in Ioc R 1, ENNReal.ofReal (Real.sinh r ^ s)) ∧
    (∫⁻ r in Ioc R 1, ENNReal.ofReal (Real.sinh r ^ s)) ≤
      ∫⁻ r in Ioc R 1, ENNReal.ofReal (r ^ s) := by
  refine ⟨setLIntegral_mono_ae' measurableSet_Ioc
      (ae_of_all _ fun r hr ↦ ENNReal.ofReal_le_ofReal ?_),
    setLIntegral_mono_ae' measurableSet_Ioc (ae_of_all _ fun r hr ↦ ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_nonpos (hR0.trans hr.1)
        (r_le_sinh_of_nonneg (hR0.trans hr.1).le) hs.le))⟩
  have hr0 : 0 < r := hR0.trans hr.1
  have h1 := Real.rpow_le_rpow_of_nonpos
    (sinh_pos_of_pos hr0) (sinh_le_two_mul_of_mem_Icc hr0.le hr.2) hs.le
  rwa [Real.mul_rpow (by norm_num) hr0.le] at h1
private lemma lintegral_Ioc_rpow_of_gt_neg_one {s R : ℝ} (hs : -1 < s) (hR0 : 0 < R) :
    ∫⁻ r in Ioc R 1, ENNReal.ofReal (r ^ s) ≤ ENNReal.ofReal ((s + 1)⁻¹) := by
  have hle : ∫⁻ r in Ioc R 1, ENNReal.ofReal (r ^ s) ≤
      ∫⁻ r in Ioc (0 : ℝ) 1, ENNReal.ofReal (r ^ s) :=
    lintegral_mono_set (Ioc_subset_Ioc_left hR0.le)
  rw [← ofReal_integral_eq_lintegral_ofReal
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < s)).1
      ((ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦ Real.rpow_nonneg hr.1.le _),
    ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl hs)] at hle
  simpa [Real.zero_rpow (by linarith : s + 1 ≠ 0)] using hle
private lemma lintegral_Ioc_inv_eq_ofReal_neg_log {R : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1) :
    ∫⁻ r in Ioc R 1, ENNReal.ofReal (r ^ (-1 : ℝ)) = ENNReal.ofReal (-Real.log R) := by
  have hcont : ContinuousOn (fun r : ℝ ↦ r ^ (-1 : ℝ)) (Icc R 1) := by
    simp_rw [Real.rpow_neg_one]
    exact continuousOn_inv₀.mono fun r hr ↦ (lt_of_lt_of_le hR0 hr.1).ne'
  rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      ((ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦ Real.rpow_nonneg (hR0.trans hr.1).le _),
    ← intervalIntegral.integral_of_le hR1,
    show ∫ r in R..1, r ^ (-1 : ℝ) = ∫ r in R..1, r⁻¹ by simp only [Real.rpow_neg_one],
    integral_inv_of_pos hR0 zero_lt_one, one_div, Real.log_inv]
private lemma sinhTail_neg_one_ge_half_neg_log {R : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1) :
    ENNReal.ofReal (2⁻¹ * (-Real.log R)) ≤ sinhTail (-1) R := by
  rw [sinhTail_split hR1]; refine le_trans ?_ le_self_add
  have h1 := (lintegral_Ioc_sinh_rpow_bounds (by norm_num : (-1 : ℝ) < 0) hR0).1
  rw [show (2 : ℝ) ^ (-1 : ℝ) = 2⁻¹ by norm_num] at h1
  have h2 : ∫⁻ r in Ioc R 1, ENNReal.ofReal (2⁻¹ * r ^ (-1 : ℝ)) =
      ENNReal.ofReal (2⁻¹ * (-Real.log R)) := by
    simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Ioc_inv_eq_ofReal_neg_log hR0 hR1]
  exact h2 ▸ h1
private lemma lintegral_Ioc_rpow_of_lt_neg_one {s R : ℝ} (hs : s < -1) (hR0 : 0 < R) (hR1 : R ≤ 1) :
    ∫⁻ r in Ioc R 1, ENNReal.ofReal (r ^ s) = ENNReal.ofReal ((R ^ (s + 1) - 1) / (-(s + 1))) := by
  have hcont : ContinuousOn (fun r : ℝ ↦ r ^ s) (Icc R 1) := fun r hr ↦
    (Real.continuousAt_rpow_const r s (Or.inl (by linarith [hr.1, hR0]))).continuousWithinAt
  rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      ((ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦ Real.rpow_nonneg (hR0.trans hr.1).le _),
    ← intervalIntegral.integral_of_le hR1, integral_rpow (Or.inr ⟨by linarith, fun h0 ↦ by
      rcases mem_uIcc.mp h0 with h | h <;> linarith [h.1, h.2]⟩)]
  congr 1; simp only [Real.one_rpow]; rw [div_neg, ← neg_div, neg_sub]
private noncomputable def hyperbolicEndpointConst1D (n : ℕ) (q α β : ℝ) : ℝ≥0∞ :=
  ⨆ R : Ioi (0 : ℝ), (sinhTail (-β * q + ((n : ℝ) - 1)) R) ^ (1 / q) *
    essSup (fun r : ℝ ↦ (ENNReal.ofReal (Real.sinh r ^ α))⁻¹) (volume.restrict (Ioo 0 (R : ℝ)))
private lemma hyperbolicEndpointConst1D_pos {n : ℕ} {q α β : ℝ} (hq : 0 < q) :
    0 < hyperbolicEndpointConst1D n q α β := by
  refine lt_of_lt_of_le ?_ (le_iSup_of_le ⟨1, zero_lt_one⟩ le_rfl)
  refine ENNReal.mul_pos (ENNReal.rpow_pos_of_nonneg
    (sinhTail_pos (s := -β * q + ((n : ℝ) - 1)) zero_lt_one) (one_div_pos.mpr hq).le).ne' ?_
  rcases le_or_gt α 0 with hα | hα
  · rw [essSup_Ioo_sinh_neg_alpha hα zero_lt_one]
    exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (sinh_pos_of_pos zero_lt_one) _)).ne'
  · rw [essSup_Ioo_sinh_pos_alpha hα zero_lt_one]; exact ENNReal.top_ne_zero
private lemma sinhTail_smallR_product_le {s α q R A p : ℝ} (hα : α ≤ 0) (hq0 : 0 < q)
    (hR0 : 0 < R) (hR1 : R ≤ 1) (hA : 0 ≤ A) (htail : sinhTail s R ≤ ENNReal.ofReal (A * R ^ p)) :
    sinhTail s R ^ (1 / q) * ENNReal.ofReal (Real.sinh R ^ (-α)) ≤
      ENNReal.ofReal (A ^ (1 / q) * 2 ^ (-α) * R ^ (p / q - α)) := by
  have hqinv : 0 < 1 / q := one_div_pos.mpr hq0
  have h1 : sinhTail s R ^ (1 / q) ≤ ENNReal.ofReal (A ^ (1 / q) * R ^ (p / q)) := by
    rw [show A ^ (1 / q) * R ^ (p / q) = (A * R ^ p) ^ (1 / q) by
        rw [Real.mul_rpow hA (Real.rpow_nonneg hR0.le _), ← Real.rpow_mul hR0.le, mul_one_div],
      ← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hA (Real.rpow_nonneg hR0.le _)) hqinv.le]
    exact ENNReal.rpow_le_rpow htail hqinv.le
  have h2 : ENNReal.ofReal (Real.sinh R ^ (-α)) ≤ ENNReal.ofReal (2 ^ (-α) * R ^ (-α)) := by
    refine ENNReal.ofReal_le_ofReal ?_
    have hrp := Real.rpow_le_rpow (sinh_pos_of_pos hR0).le
      (sinh_le_two_mul_of_mem_Icc hR0.le hR1) (neg_nonneg.mpr hα)
    rwa [Real.mul_rpow two_pos.le hR0.le] at hrp
  refine (mul_le_mul' h1 h2).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; rw [sub_eq_add_neg, Real.rpow_add hR0]; ring
private lemma sinhTail_smallR_product_of_Ioc_bound {s α q R A₀ p : ℝ} (hs : s < 0) (hα : α ≤ 0)
    (hq0 : 0 < q) (hR0 : 0 < R) (hR1 : R ≤ 1) (hA₀ : 0 ≤ A₀) (hp : p ≤ 0) (hexp : 0 ≤ p / q - α)
    (hioc : ∫⁻ r in Ioc R 1, ENNReal.ofReal (Real.sinh r ^ s) ≤ ENNReal.ofReal (A₀ * R ^ p)) :
    sinhTail s R ^ (1 / q) * ENNReal.ofReal (Real.sinh R ^ (-α)) ≤
      ENNReal.ofReal ((A₀ + (sinhTail s 1).toReal) ^ (1 / q) * 2 ^ (-α)) := by
  set I1 := (sinhTail s 1).toReal; have hI1_nn : 0 ≤ I1 := ENNReal.toReal_nonneg
  have htail : sinhTail s R ≤ ENNReal.ofReal ((A₀ + I1) * R ^ p) := by
    rw [sinhTail_split hR1, (ENNReal.ofReal_toReal (sinhTail_lt_top_of_neg hs zero_lt_one).ne).symm]
    have hRp_ge1 : 1 ≤ R ^ p := by
      have := Real.rpow_le_rpow_of_nonpos hR0 hR1 hp; rwa [Real.one_rpow] at this
    refine (add_le_add hioc le_rfl).trans ?_
    rw [← ENNReal.ofReal_add (mul_nonneg hA₀ (Real.rpow_nonneg hR0.le _)) hI1_nn]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  refine (sinhTail_smallR_product_le hα hq0 hR0 hR1 (by positivity) htail).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hRp_le1 : R ^ (p / q - α) ≤ 1 := Real.rpow_le_one hR0.le hR1 hexp
  nlinarith [show (0 : ℝ) ≤ (A₀ + I1) ^ (1 / q) * 2 ^ (-α) by positivity]
private lemma exp_rpow_pair_eq_mul {s α q R A B : ℝ} (hs : s < 0) (hA : 0 < A) (hB : 0 < B) :
    ENNReal.ofReal (((A ^ s / (-s)) ^ (1 / q) * B ^ (-α)) * Real.exp ((s / q - α) * R)) =
      ENNReal.ofReal ((A ^ s * (Real.exp (s * R) / (-s))) ^ (1 / q)) *
        ENNReal.ofReal ((B * Real.exp R) ^ (-α)) := by
  have h1 : (A ^ s / (-s)) ^ (1 / q) * Real.exp (s / q * R) =
      (A ^ s * (Real.exp (s * R) / (-s))) ^ (1 / q) := by
    rw [show A ^ s * (Real.exp (s * R) / (-s)) = (A ^ s / (-s)) * Real.exp (s * R) by ring,
      Real.mul_rpow (div_nonneg (Real.rpow_nonneg hA.le _) (neg_nonneg.mpr hs.le))
        (Real.exp_pos _).le, ← Real.exp_mul]; congr 2; ring
  have h2 : B ^ (-α) * Real.exp (-α * R) = (B * Real.exp R) ^ (-α) := by
    rw [Real.mul_rpow hB.le (Real.exp_pos R).le, ← Real.exp_mul, mul_comm R (-α)]
  have hnn : 0 ≤ (A ^ s / (-s)) ^ (1 / q) * Real.exp (s / q * R) :=
    mul_nonneg (Real.rpow_nonneg (div_nonneg (Real.rpow_nonneg hA.le _) (neg_nonneg.mpr hs.le)) _)
      (Real.exp_pos _).le
  rw [show (s / q - α) * R = s / q * R + (-α * R) by ring, Real.exp_add,
    show ((A ^ s / (-s)) ^ (1 / q) * B ^ (-α)) * (Real.exp (s / q * R) * Real.exp (-α * R)) =
      ((A ^ s / (-s)) ^ (1 / q) * Real.exp (s / q * R)) * (B ^ (-α) * Real.exp (-α * R)) by ring,
    ENNReal.ofReal_mul hnn, h1, h2]
private lemma hyperbolicEndpointConst1D_lt_top_iff {n : ℕ} {q α β : ℝ} (hq : 1 ≤ q) :
    hyperbolicEndpointConst1D n q α β < ⊤ ↔ HyperbolicHardyCond n q α β := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq; have hqinv : 0 < 1 / q := one_div_pos.mpr hq0
  rw [hyperbolicCond_iff_conj hq0]; set s := -β * q + ((n : ℝ) - 1)
  constructor
  · intro htop
    have hα : α ≤ 0 := by
      by_contra hα_gt; push Not at hα_gt
      have h1 := (le_iSup_of_le ⟨1, zero_lt_one⟩ le_rfl).trans_lt htop
      rw [essSup_Ioo_sinh_pos_alpha hα_gt zero_lt_one, ENNReal.mul_top
        (ENNReal.rpow_pos_of_nonneg (sinhTail_pos zero_lt_one) hqinv.le).ne'] at h1; simp at h1
    have hs_neg : s < 0 := by
      by_contra hs_nn; push Not at hs_nn
      have h1 := (le_iSup_of_le ⟨1, zero_lt_one⟩ le_rfl).trans_lt htop
      rw [sinhTail_eq_top_of_nonneg hs_nn zero_lt_one, ENNReal.top_rpow_of_pos hqinv,
        essSup_Ioo_sinh_neg_alpha hα zero_lt_one, ENNReal.top_mul (ENNReal.ofReal_pos.mpr
          (Real.rpow_pos_of_pos (sinh_pos_of_pos zero_lt_one) _)).ne'] at h1; simp at h1
    have hsum : ((n : ℝ) - 1) / q ≤ α + β := by
      by_contra hsum_lt; push Not at hsum_lt
      have hexp_pos : 0 < s / q - α := by
        rw [lt_div_iff₀ hq0] at hsum_lt; rw [sub_pos, lt_div_iff₀ hq0]; dsimp [s]; linarith
      obtain ⟨M, _, hM⟩ := toNNReal_lt_top_witness htop
      have hc2_pos : 0 < (1 - Real.exp (-2)) / 2 := by
        have : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num); linarith
      set c₁ : ℝ := ((1 / 2 : ℝ) ^ s / (-s)) ^ (1 / q) * ((1 - Real.exp (-2)) / 2) ^ (-α)
      have hc₁ : 0 < c₁ := mul_pos (Real.rpow_pos_of_pos
        (div_pos (Real.rpow_pos_of_pos (by norm_num) _) (neg_pos.mpr hs_neg)) _)
        (Real.rpow_pos_of_pos hc2_pos _)
      set R := max 1 ((Real.log ((M.toReal + 1) / c₁)) / (s / q - α) + 1)
      have hR1 : 1 ≤ R := le_max_left _ _; have hR0 : 0 < R := zero_lt_one.trans_le hR1
      have hR_bound : (M.toReal + 1) / c₁ < Real.exp ((s / q - α) * R) := by
        have hmul := mul_lt_mul_of_pos_left (lt_of_lt_of_le
          (lt_add_one ((Real.log ((M.toReal + 1) / c₁)) / (s / q - α)))
          (le_max_right (1 : ℝ) _)) hexp_pos
        rw [mul_div_cancel₀ _ hexp_pos.ne'] at hmul
        rwa [← Real.log_lt_log_iff (div_pos (by positivity) hc₁) (Real.exp_pos _), Real.log_exp]
      have hlow : ENNReal.ofReal (c₁ * Real.exp ((s / q - α) * R)) ≤
          hyperbolicEndpointConst1D n q α β := by
        refine le_trans ?_ (le_iSup_of_le ⟨R, hR0⟩ le_rfl)
        rw [essSup_Ioo_sinh_neg_alpha hα hR0, exp_rpow_pair_eq_mul hs_neg (by norm_num) hc2_pos]
        refine mul_le_mul' ?_ ?_
        · rw [← ENNReal.ofReal_rpow_of_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
            (div_pos (Real.exp_pos _) (neg_pos.mpr hs_neg)))]
          exact ENNReal.rpow_le_rpow (sinhTail_ge_exp_of_neg hs_neg hR0) hqinv.le
        · refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
            (mul_pos hc2_pos (Real.exp_pos R)).le ?_ (neg_nonneg.mpr hα))
          have := exp_sub_le_sinh_of_le (le_rfl : R ≤ R)
          have hexp2 : Real.exp (-2 * R) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
          nlinarith [Real.exp_pos R]
      have hcontra := ofReal_le_coe_nnreal_le (hlow.trans hM)
      have hmul := (div_lt_iff₀' hc₁).mp hR_bound; linarith
    have hzero : -β * q + n = 0 → α < 0 := fun h0 ↦ by
      by_contra hα0; push Not at hα0
      have hα_eq : α = 0 := le_antisymm hα hα0
      have hs_eq : -β * q + ((n : ℝ) - 1) = -1 := by linarith
      obtain ⟨M, _, hM⟩ := toNNReal_lt_top_witness htop
      set R := min (1 / 2 : ℝ) (Real.exp (-2 * ((M.toReal + 1) ^ q)))
      have hR0 : 0 < R := lt_min (by norm_num) (Real.exp_pos _)
      have hR1 : R ≤ 1 := (min_le_left _ _).trans (by norm_num)
      have hlog : (M.toReal + 1) ^ q ≤ 2⁻¹ * (-Real.log R) := by
        have h1 := Real.log_le_log hR0 (min_le_right _ _); rw [Real.log_exp] at h1; linarith
      have hlow : ENNReal.ofReal (M.toReal + 1) ≤ hyperbolicEndpointConst1D n q α β := by
        refine le_trans ?_ (le_iSup_of_le ⟨R, hR0⟩ le_rfl)
        rw [essSup_Ioo_sinh_neg_alpha hα hR0, hα_eq, neg_zero, Real.rpow_zero,
          ENNReal.ofReal_one, mul_one, hs_eq,
          show M.toReal + 1 = ((M.toReal + 1) ^ q) ^ (1 / q) by
            rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hq0.ne', Real.rpow_one],
          ← ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
        exact ENNReal.rpow_le_rpow
          ((ENNReal.ofReal_le_ofReal hlog).trans (sinhTail_neg_one_ge_half_neg_log hR0 hR1))
          hqinv.le
      have hcontra := ofReal_le_coe_nnreal_le (hlow.trans hM); linarith
    have hneg : -β * q + n < 0 → α + β ≤ (n : ℝ) / q := fun hlt ↦ by
      by_contra hsum_gt; push Not at hsum_gt
      have hs1 : s + 1 < 0 := by dsimp [s]; linarith
      have hexp_neg : (s + 1) / q - α < 0 := by
        rw [div_lt_iff₀ hq0] at hsum_gt; dsimp [s]; rw [sub_neg, div_lt_iff₀ hq0]; linarith
      obtain ⟨M, _, hM⟩ := toNNReal_lt_top_witness htop
      set c₀ : ℝ := (2 ^ s / (2 * -(s + 1))) ^ (1 / q)
      have hc₀ : 0 < c₀ := Real.rpow_pos_of_pos
        (div_pos (Real.rpow_pos_of_pos two_pos _) (mul_pos two_pos (neg_pos.mpr hs1))) _
      set B := (M.toReal + 1) / c₀ + 1; have hB : 0 < B := by positivity
      set e := (s + 1) / q - α; set R := min ((2 : ℝ) ^ (1 / (s + 1))) (B ^ (1 / e))
      have hR0 : 0 < R := lt_min (Real.rpow_pos_of_pos two_pos _) (Real.rpow_pos_of_pos hB _)
      have hR1 : R ≤ 1 := (min_le_left _ _).trans (Real.rpow_le_one_of_one_le_of_nonpos
        one_le_two (div_nonpos_of_nonneg_of_nonpos zero_le_one hs1.le))
      have hR_gt : M.toReal + 1 < c₀ * R ^ e := by
        have hrpow := Real.rpow_le_rpow_of_nonpos hR0 (min_le_right _ _) hexp_neg.le
        rw [← Real.rpow_mul hB.le, one_div_mul_cancel hexp_neg.ne, Real.rpow_one] at hrpow
        have hmul := mul_le_mul_of_nonneg_left hrpow hc₀.le
        dsimp [B] at hmul; rw [mul_add, mul_div_cancel₀ _ hc₀.ne', mul_one] at hmul
        linarith [mul_pos hc₀ zero_lt_one]
      have htail : ENNReal.ofReal ((2 ^ s / (2 * -(s + 1))) * R ^ (s + 1)) ≤ sinhTail s R := by
        rw [sinhTail_split hR1]; refine le_trans ?_ le_self_add
        have h1 := (lintegral_Ioc_sinh_rpow_bounds hs_neg hR0).1
        simp_rw [ENNReal.ofReal_mul (Real.rpow_nonneg two_pos.le s)] at h1
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_Ioc_rpow_of_lt_neg_one (by linarith) hR0 hR1,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg two_pos.le s)] at h1
        refine le_trans (ENNReal.ofReal_le_ofReal ?_) h1
        have hpos_d : 0 < -(s + 1) := neg_pos.mpr hs1
        have hge2 : 2 ≤ R ^ (s + 1) := by
          have := Real.rpow_le_rpow_of_nonpos hR0 (min_le_left _ _) hs1.le
          rwa [← Real.rpow_mul two_pos.le, one_div_mul_cancel hs1.ne, Real.rpow_one] at this
        have hquot : R ^ (s + 1) / (2 * -(s + 1)) ≤ (R ^ (s + 1) - 1) / (-(s + 1)) := by
          rw [div_le_div_iff₀ (mul_pos two_pos hpos_d) hpos_d]; nlinarith
        rw [div_mul_eq_mul_div, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hquot (Real.rpow_pos_of_pos two_pos _).le
      have hlow : ENNReal.ofReal (c₀ * R ^ e) ≤ hyperbolicEndpointConst1D n q α β := by
        refine le_trans ?_ (le_iSup_of_le ⟨R, hR0⟩ le_rfl); rw [essSup_Ioo_sinh_neg_alpha hα hR0]
        have h1 : ENNReal.ofReal (c₀ * R ^ ((s + 1) / q)) ≤ sinhTail s R ^ (1 / q) := by
          rw [show c₀ * R ^ ((s + 1) / q) = ((2 ^ s / (2 * -(s + 1))) * R ^ (s + 1)) ^ (1 / q) by
              dsimp [c₀]; rw [Real.mul_rpow (div_nonneg (Real.rpow_nonneg two_pos.le _)
                (mul_nonneg two_pos.le (neg_nonneg.mpr hs1.le))) (Real.rpow_nonneg hR0.le _),
                ← Real.rpow_mul hR0.le, mul_one_div],
            ← ENNReal.ofReal_rpow_of_pos (mul_pos (div_pos (Real.rpow_pos_of_pos two_pos _)
              (mul_pos two_pos (neg_pos.mpr hs1))) (Real.rpow_pos_of_pos hR0 _))]
          exact ENNReal.rpow_le_rpow htail hqinv.le
        refine le_trans ?_ (mul_le_mul' h1 (ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow hR0.le (r_le_sinh_of_nonneg hR0.le) (neg_nonneg.mpr hα))))
        rw [← ENNReal.ofReal_mul (mul_nonneg hc₀.le (Real.rpow_nonneg hR0.le _))]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        dsimp [e]; rw [sub_eq_add_neg, Real.rpow_add hR0]; ring
      have hcontra := ofReal_le_coe_nnreal_le (hlow.trans hM); nlinarith
    exact ⟨hα, hs_neg, hsum, hzero, hneg⟩
  · rintro ⟨hα, hs_neg, hsum, hzero, hneg⟩
    have hc2_pos : 0 < (1 - Real.exp (-2)) / 2 := by
      have : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num); linarith
    set c_inf : ℝ := (((1 - Real.exp (-2)) / 2) ^ s / (-s)) ^ (1 / q) * (1 / 2 : ℝ) ^ (-α)
    have hc_inf_pos : 0 < c_inf := mul_pos (Real.rpow_pos_of_pos
      (div_pos (Real.rpow_pos_of_pos hc2_pos _) (neg_pos.mpr hs_neg)) _)
      (Real.rpow_pos_of_pos (by norm_num) _)
    have h_large : ∀ R : ℝ, 1 ≤ R → (sinhTail s R) ^ (1 / q) *
        essSup (fun r : ℝ ↦ (ENNReal.ofReal (Real.sinh r ^ α))⁻¹) (volume.restrict (Ioo 0 R)) ≤
        ENNReal.ofReal c_inf := fun R hR1 ↦ by
      have hR0 : 0 < R := zero_lt_one.trans_le hR1; rw [essSup_Ioo_sinh_neg_alpha hα hR0]
      have hexp_le : s / q - α ≤ 0 := by
        rw [div_le_iff₀ hq0] at hsum; rw [sub_nonpos, div_le_iff₀ hq0]; dsimp [s]; linarith
      have hbase_le : ((1 - Real.exp (-2 * R)) / 2) ^ s ≤ ((1 - Real.exp (-2)) / 2) ^ s :=
        Real.rpow_le_rpow_of_nonpos hc2_pos (by
          have : Real.exp (-2 * R) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith); linarith)
          hs_neg.le
      refine le_trans (mul_le_mul' ?_ ?_)
        ((exp_rpow_pair_eq_mul (q := q) (R := R) (α := α) (B := 1 / 2)
          hs_neg hc2_pos (by norm_num)).symm.trans_le (ENNReal.ofReal_le_ofReal ?_))
      · rw [← ENNReal.ofReal_rpow_of_pos (mul_pos (Real.rpow_pos_of_pos hc2_pos _)
          (div_pos (Real.exp_pos _) (neg_pos.mpr hs_neg)))]
        exact ENNReal.rpow_le_rpow ((sinhTail_le_exp_of_neg hs_neg hR0).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hbase_le
            (div_nonneg (Real.exp_pos _).le (neg_nonneg.mpr hs_neg.le))))) hqinv.le
      · exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
          (sinh_pos_of_pos hR0).le (sinh_le_half_exp R) (neg_nonneg.mpr hα))
      · have hexp1 : Real.exp ((s / q - α) * R) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hexp_le hR0.le)
        dsimp [c_inf] at hc_inf_pos ⊢; nlinarith [hc_inf_pos]
    set I1 := (sinhTail s 1).toReal
    have h_small : ∃ c_zero : ℝ, 0 ≤ c_zero ∧ ∀ R : ℝ, 0 < R → R < 1 →
        (sinhTail s R) ^ (1 / q) *
          essSup (fun r : ℝ ↦ (ENNReal.ofReal (Real.sinh r ^ α))⁻¹) (volume.restrict (Ioo 0 R)) ≤
          ENNReal.ofReal c_zero := by
      rcases lt_trichotomy (s + 1) 0 with hs1_neg | hs1_zero | hs1_pos
      · have hs_lt : s < -1 := by linarith
        have hpos_d : 0 < -(s + 1) := neg_pos.mpr hs1_neg
        have hsum_le : α + β ≤ (n : ℝ) / q := hneg (by dsimp [s] at hs1_neg; linarith)
        have hexp_nn : 0 ≤ (s + 1) / q - α := by
          rw [le_div_iff₀ hq0] at hsum_le; dsimp [s]; rw [sub_nonneg, le_div_iff₀ hq0]; linarith
        refine ⟨((-(s + 1))⁻¹ + I1) ^ (1 / q) * 2 ^ (-α), by positivity, fun R hR0 hR1 ↦ ?_⟩
        rw [essSup_Ioo_sinh_neg_alpha hα hR0]
        refine sinhTail_smallR_product_of_Ioc_bound hs_neg hα hq0 hR0 hR1.le
          (inv_nonneg.mpr hpos_d.le) hs1_neg.le hexp_nn
          ((lintegral_Ioc_sinh_rpow_bounds hs_neg hR0).2.trans ?_)
        rw [lintegral_Ioc_rpow_of_lt_neg_one hs_lt hR0 hR1.le]
        refine ENNReal.ofReal_le_ofReal ?_; rw [div_eq_inv_mul]; nlinarith [inv_pos.mpr hpos_d]
      · have hs_eq : s = -1 := by linarith
        have hα_neg : α < 0 := hzero (by dsimp [s] at hs1_zero; linarith)
        set k : ℝ := ((-α) * q)⁻¹; have hk : 0 < k := inv_pos.mpr (mul_pos (neg_pos.mpr hα_neg) hq0)
        refine ⟨(k + I1) ^ (1 / q) * 2 ^ (-α), by positivity, fun R hR0 hR1 ↦ ?_⟩
        rw [essSup_Ioo_sinh_neg_alpha hα hR0]
        refine sinhTail_smallR_product_of_Ioc_bound hs_neg hα hq0 hR0 hR1.le hk.le
          (mul_nonpos_of_nonpos_of_nonneg hα hq0.le)
          (by rw [mul_div_cancel_right₀ _ hq0.ne', sub_self]) ?_
        have h1 := (lintegral_Ioc_sinh_rpow_bounds hs_neg hR0).2
        rw [hs_eq] at h1 ⊢
        refine h1.trans ((lintegral_Ioc_inv_eq_ofReal_neg_log hR0 hR1.le).trans_le
          (ENNReal.ofReal_le_ofReal ?_))
        have hlog1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hR0 (α * q))
        rw [Real.log_rpow hR0] at hlog1
        have hneg_aq : 0 < (-α) * q := mul_pos (neg_pos.mpr hα_neg) hq0
        have h2 : (-α) * q * (-Real.log R) ≤ R ^ (α * q) := by linarith
        refine ((le_div_iff₀' hneg_aq).mpr h2).trans_eq ?_; dsimp [k]; rw [div_eq_inv_mul]
      · refine ⟨((s + 1)⁻¹ + I1) ^ (1 / q) * 2 ^ (-α), by positivity, fun R hR0 hR1 ↦ ?_⟩
        rw [essSup_Ioo_sinh_neg_alpha hα hR0]
        refine sinhTail_smallR_product_of_Ioc_bound hs_neg hα hq0 hR0 hR1.le
          (inv_nonneg.mpr hs1_pos.le) le_rfl (by simp [hα]) ?_
        rw [Real.rpow_zero, mul_one]
        exact (lintegral_Ioc_sinh_rpow_bounds hs_neg hR0).2.trans
          (lintegral_Ioc_rpow_of_gt_neg_one (by linarith) hR0)
    obtain ⟨c_zero, _, h_small_bound⟩ := h_small
    refine lt_of_le_of_lt (iSup_le fun R ↦ ?_)
      (ENNReal.ofReal_lt_top : ENNReal.ofReal (max c_inf c_zero) < ⊤)
    rcases le_or_gt 1 (R : ℝ) with hR1 | hR1
    · exact (h_large R.1 hR1).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    · exact (h_small_bound R.1 R.2 hR1).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))

end OneDimHelpers

/-! ### 2. Section 3.2(b): Hyperbolic Space & Sharp Repaired Corollary 3.4 -/

section HyperbolicSpace

/-- Left weight $u(x) = (\sinh |x|_a)^{-\beta q}$ on `TauCeti.Mostow.HypSpace m`. -/
@[expose] noncomputable def hypLeftWeight (m : ℕ) (a : TauCeti.Mostow.HypSpace m) (q β : ℝ)
    (x : TauCeti.Mostow.HypSpace m) : ℝ≥0∞ :=
  let _ : MetricSpace (TauCeti.Mostow.HypSpace m) :=
    TauCeti.MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (TauCeti.Mostow.HypSpace m)
  ENNReal.ofReal (Real.sinh (dist x a) ^ (-β * q))

/-- Right weight $v(x) = (\sinh |x|_a)^\alpha$ on `TauCeti.Mostow.HypSpace m`. -/
@[expose] noncomputable def hypRightWeight (m : ℕ) (a : TauCeti.Mostow.HypSpace m) (α : ℝ)
    (x : TauCeti.Mostow.HypSpace m) : ℝ≥0∞ :=
  let _ : MetricSpace (TauCeti.Mostow.HypSpace m) :=
    TauCeti.MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (TauCeti.Mostow.HypSpace m)
  ENNReal.ofReal (Real.sinh (dist x a) ^ α)

/-- Sharp radial endpoint ($p = 1$) Hardy constant $A_{\mathbb{H}^n, q, \alpha, \beta}$ on
`TauCeti.Mostow.HypSpace m` ($n = m + 1$). -/
@[expose] noncomputable def hypHardyConst (m : ℕ) (a : TauCeti.Mostow.HypSpace m)
    (q α β : ℝ) : ℝ≥0∞ :=
  let _ : MetricSpace (TauCeti.Mostow.HypSpace m) :=
    TauCeti.MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (TauCeti.Mostow.HypSpace m)
  radialHardyEndpointConst (TauCeti.riemannianVolume (𝓡 (m + 1)) (TauCeti.Mostow.HypSpace m))
    (fun x ↦ dist x a) q (hypLeftWeight m a q β) (hypRightWeight m a α)

/-- Unfolding lemma for `hypHardyConst`. -/
theorem hypHardyConst_def (m : ℕ) (a : TauCeti.Mostow.HypSpace m) (q α β : ℝ) :
    hypHardyConst m a q α β =
      let _ : MetricSpace (TauCeti.Mostow.HypSpace m) :=
        TauCeti.MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (TauCeti.Mostow.HypSpace m)
      radialHardyEndpointConst (TauCeti.riemannianVolume (𝓡 (m + 1)) (TauCeti.Mostow.HypSpace m))
        (fun x ↦ dist x a) q (hypLeftWeight m a q β) (hypRightWeight m a α) :=
  rfl
private lemma hypSpace_dim_pos (m : ℕ) :
    1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) := by
  rw [finrank_euclideanSpace_fin]; omega
private noncomputable abbrev hypMetricSpace (m : ℕ) : MetricSpace (TauCeti.Mostow.HypSpace m) :=
  TauCeti.MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (TauCeti.Mostow.HypSpace m)
private lemma hypRightWeight_zero (m : ℕ) (a : TauCeti.Mostow.HypSpace m) :
    hypRightWeight m a 0 = fun _ ↦ 1 := by ext x; simp [hypRightWeight]
private lemma measurable_hypSinhWeight (m : ℕ) (a : TauCeti.Mostow.HypSpace m) (p : ℝ) :
    let _ : MetricSpace (TauCeti.Mostow.HypSpace m) :=
      TauCeti.MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (TauCeti.Mostow.HypSpace m)
    Measurable (fun x : TauCeti.Mostow.HypSpace m ↦ ENNReal.ofReal (Real.sinh (dist x a) ^ p)) := by
  let _ := hypMetricSpace m
  exact ENNReal.measurable_ofReal.comp
    ((Real.continuous_sinh.comp (continuous_id.dist continuous_const)).measurable.pow_const _)
private lemma toSphere_euclidean_pos_and_lt_top (n : ℕ) (hn : 1 ≤ n) :
    0 < (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere Set.univ ∧
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere Set.univ < ⊤ := by
  refine ⟨?_, measure_lt_top _ _⟩; rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin]
  let _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  exact ENNReal.mul_pos (Nat.cast_pos.mpr hn).ne'
    (Metric.isOpen_ball.measure_pos _ (Metric.nonempty_ball.mpr zero_lt_one)).ne'
private lemma setLIntegral_hypLeftWeight_gt (m : ℕ) (a : TauCeti.Mostow.HypSpace m)
    (q β : ℝ) {R : ℝ} (hR : 0 < R) :
    let _ : MetricSpace (TauCeti.Mostow.HypSpace m) :=
      TauCeti.MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (TauCeti.Mostow.HypSpace m)
    ∫⁻ y in {y : TauCeti.Mostow.HypSpace m | R < dist y a}, hypLeftWeight m a q β y
        ∂TauCeti.riemannianVolume (𝓡 (m + 1)) (TauCeti.Mostow.HypSpace m) =
      (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere Set.univ *
        sinhTail (-β * q + ((m + 1 : ℕ) - 1 : ℝ)) R := by
  let _ := hypMetricSpace m
  obtain ⟨hCH, hK, _⟩ := TauCeti.Manifold.isCartanHadamard_hypSpace m; let _ := hCH
  let P := cartanHadamardPolarDecomposition (I := 𝓡 (m + 1)) (hypSpace_dim_pos m) a
  have hS := toSphere_euclidean_pos_and_lt_top (m + 1) (by omega)
  have hm : Measurable (fun r : ℝ ↦ ENNReal.ofReal (Real.sinh r ^ (-β * q))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_sinh.measurable.pow_const _)
  dsimp only [hypLeftWeight]; unfold sinhTail
  rw [P.lintegral_radial_gt_eq hm hR.le, ← lintegral_const_mul' _ _ hS.2.ne]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hr0 : 0 < r := hR.trans hr
  have hrad := cartanHadamardPolarDecomposition_radialWeight_of_hasConstantSectionalCurvature
    (I := 𝓡 (m + 1)) (hypSpace_dim_pos m) zero_le_one (by simpa using hK) a hr0
  rw [finrank_euclideanSpace_fin] at hrad
  change ENNReal.ofReal (Real.sinh r ^ (-β * q)) * P.radialWeight r = _
  rw [hrad, TauCeti.Manifold.modelSine_of_neg (by norm_num : (-1 : ℝ) < 0)]
  simp only [neg_neg, Real.sqrt_one, one_mul, div_one, Nat.add_sub_cancel]
  rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.rpow_nonneg (sinh_pos_of_pos hr0).le _)]
  congr 2; rw [← Real.rpow_natCast, ← Real.rpow_add (sinh_pos_of_pos hr0)]; congr 1; push_cast; ring
private lemma closedBall_hypSpace_pos_and_lt_top (m : ℕ) (a : TauCeti.Mostow.HypSpace m)
    {R : ℝ} (hR : 0 < R) :
    let _ : MetricSpace (TauCeti.Mostow.HypSpace m) :=
      TauCeti.MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (TauCeti.Mostow.HypSpace m)
    0 < TauCeti.riemannianVolume (𝓡 (m + 1)) (TauCeti.Mostow.HypSpace m) (Metric.closedBall a R) ∧
      TauCeti.riemannianVolume (𝓡 (m + 1)) (TauCeti.Mostow.HypSpace m)
        (Metric.closedBall a R) < ⊤ := by
  let _ := hypMetricSpace m
  obtain ⟨hCH, _, _⟩ := TauCeti.Manifold.isCartanHadamard_hypSpace m; let _ := hCH
  let P := cartanHadamardPolarDecomposition (I := 𝓡 (m + 1)) (hypSpace_dim_pos m) a
  refine ⟨?_, by simpa [Metric.closedBall] using P.measure_radius_le_lt_top R⟩
  have h1 := P.lintegral_radial_le_eq measurable_one R; simp only [Pi.one_apply, one_mul] at h1
  have hset : {x : TauCeti.Mostow.HypSpace m | dist x a ≤ R} = Metric.closedBall a R := by
    ext x; simp [Metric.mem_closedBall]
  rw [← hset, ← lintegral_indicator_one (P.measurableSet_radius_le R),
    lintegral_indicator (P.measurableSet_radius_le R)]; simp only [Pi.one_apply] at *; rw [h1]
  have hae : ∀ᵐ r ∂volume.restrict (Ioo 0 R), 0 < P.radialWeight r :=
    (ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦
      cartanHadamardPolarDecomposition_radialWeight_pos (I := 𝓡 (m + 1)) (hypSpace_dim_pos m) a hr.1
  by_contra h0; push Not at h0
  have hae0 : P.radialWeight =ᵐ[volume.restrict (Ioo 0 R)] 0 :=
    (lintegral_eq_zero_iff' (by
      simpa only [Pi.one_apply, one_mul, ← P.radialWeight_def] using
        (P.aemeasurable_slice measurable_one).mono_measure
          (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl))).mp (nonpos_iff_eq_zero.mp h0)
  have hbad : ∀ᵐ r ∂volume.restrict (Ioo 0 R), False := by
    filter_upwards [hae, hae0] with r hr1 hr2; exact hr1.ne' hr2
  simp only [ae_iff, not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ,
    Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_nonpos] at hbad; exact hR.not_ge hbad
private lemma radialHardyOp_closedBall_indicator_ge (m : ℕ) (a : TauCeti.Mostow.HypSpace m)
    {q : ℝ} (hq : 0 < q) (β : ℝ) {R : ℝ} (hR : 0 < R) :
    let _ : MetricSpace (TauCeti.Mostow.HypSpace m) :=
      TauCeti.MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (TauCeti.Mostow.HypSpace m)
    let μ := TauCeti.riemannianVolume (𝓡 (m + 1)) (TauCeti.Mostow.HypSpace m)
    (μ (Metric.closedBall a R) ^ q *
        ∫⁻ x in {x | R < dist x a}, hypLeftWeight m a q β x ∂μ) ^ (1 / q) ≤
      (∫⁻ x, radialHardyOp μ (fun y ↦ dist y a)
          ((Metric.closedBall a R).indicator 1) x ^ q * hypLeftWeight m a q β x ∂μ) ^ (1 / q) := by
  let _ := hypMetricSpace m
  obtain ⟨hCH, _, _⟩ := TauCeti.Manifold.isCartanHadamard_hypSpace m; let _ := hCH
  let P := cartanHadamardPolarDecomposition (I := 𝓡 (m + 1)) (hypSpace_dim_pos m) a
  obtain ⟨_, hball_lt⟩ := closedBall_hypSpace_pos_and_lt_top m a hR
  refine ENNReal.rpow_le_rpow ?_ (one_div_pos.mpr hq).le
  rw [← lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hq.le hball_lt.ne).ne]
  refine (setLIntegral_mono_ae' (P.measurableSet_radius_gt R) (ae_of_all _ fun x hx ↦ ?_)).trans
    (setLIntegral_le_lintegral {x | R < dist x a} _)
  have hsub : Metric.closedBall a R ⊆ {z : TauCeti.Mostow.HypSpace m | dist z a ≤ dist x a} :=
    fun z hz ↦ (Metric.mem_closedBall.mp hz).trans (le_of_lt hx)
  rw [radialHardyOp_def, lintegral_indicator_one Metric.isClosed_closedBall.measurableSet,
    Measure.restrict_apply Metric.isClosed_closedBall.measurableSet, inter_eq_left.mpr hsub]
private lemma hypHardyConst_eq_sphere_mul (m : ℕ) (a : TauCeti.Mostow.HypSpace m)
    {q α β : ℝ} (hq : 0 < q) :
    hypHardyConst m a q α β =
      ((volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere Set.univ) ^ (1 / q) *
        hyperbolicEndpointConst1D (m + 1) q α β := by
  let _ := hypMetricSpace m
  obtain ⟨hCH, _, _⟩ := TauCeti.Manifold.isCartanHadamard_hypSpace m; let _ := hCH
  let P := cartanHadamardPolarDecomposition (I := 𝓡 (m + 1)) (hypSpace_dim_pos m) a
  have hWpos (R : ℝ) : ∀ᵐ r ∂volume.restrict (Ioo 0 R), 0 < P.radialWeight r :=
    (ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦
      cartanHadamardPolarDecomposition_radialWeight_pos (I := 𝓡 (m + 1)) (hypSpace_dim_pos m) a hr.1
  have hm_v : Measurable (fun r : ℝ ↦ (ENNReal.ofReal (Real.sinh r ^ α))⁻¹) :=
    (ENNReal.measurable_ofReal.comp (Real.continuous_sinh.measurable.pow_const _)).inv
  rw [hypHardyConst_def, radialHardyEndpointConst_def]; unfold hyperbolicEndpointConst1D
  rw [ENNReal.mul_iSup]; refine iSup_congr fun R ↦ ?_; dsimp only [hypRightWeight]
  rw [setLIntegral_hypLeftWeight_gt m a q β R.2, P.essSup_radial_eq_ball hm_v R.1 (hWpos R.1),
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hq).le, mul_assoc]

/-- Strict positivity of `hypHardyConst m a q α β` for all `q > 0` and `(α, β) ∈ ℝ²`. -/
theorem hypHardyConst_pos (m : ℕ) (a : TauCeti.Mostow.HypSpace m) {q : ℝ} (hq : 0 < q)
    (α β : ℝ) : 0 < hypHardyConst m a q α β := by
  rw [hypHardyConst_eq_sphere_mul m a hq]
  have hS := toSphere_euclidean_pos_and_lt_top (m + 1) (by omega)
  exact ENNReal.mul_pos (ENNReal.rpow_pos hS.1 hS.2.ne).ne' (hyperbolicEndpointConst1D_pos hq).ne'

/-- Exact finiteness characterization for `hypHardyConst m a q α β` (`1 ≤ q`). -/
theorem hypHardyConst_lt_top_iff (m : ℕ) (a : TauCeti.Mostow.HypSpace m)
    {q : ℝ} (hq : 1 ≤ q) (α β : ℝ) :
    hypHardyConst m a q α β < ⊤ ↔ HyperbolicHardyCond (m + 1) q α β := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq; rw [hypHardyConst_eq_sphere_mul m a hq0]
  have hS := toSphere_euclidean_pos_and_lt_top (m + 1) (by omega); rw [ENNReal.mul_lt_top_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ⟨ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hq0).le
    hS.2.ne, (hyperbolicEndpointConst1D_lt_top_iff hq).mpr h⟩⟩
  rcases h with ⟨_, h2⟩ | h0 | h0
  · exact (hyperbolicEndpointConst1D_lt_top_iff hq).mp h2
  · exact absurd h0 (ENNReal.rpow_pos hS.1 hS.2.ne).ne'
  · exact absurd h0 (hyperbolicEndpointConst1D_pos hq0).ne'
private lemma hypSpace_weights_ae (m : ℕ) (a : TauCeti.Mostow.HypSpace m) (q α β : ℝ) :
    let _ : MetricSpace (TauCeti.Mostow.HypSpace m) :=
      TauCeti.MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (TauCeti.Mostow.HypSpace m)
    let μ := TauCeti.riemannianVolume (𝓡 (m + 1)) (TauCeti.Mostow.HypSpace m)
    AEMeasurable (hypLeftWeight m a q β) μ ∧ AEMeasurable (hypRightWeight m a α) μ ∧
      (∀ᵐ x ∂μ, hypRightWeight m a α x < ⊤) ∧ (∀ᵐ x ∂μ, 0 < hypRightWeight m a α x) := by
  let _ := hypMetricSpace m
  obtain ⟨hCH, _, _⟩ := TauCeti.Manifold.isCartanHadamard_hypSpace m; let _ := hCH
  let P := cartanHadamardPolarDecomposition (I := 𝓡 (m + 1)) (hypSpace_dim_pos m) a
  exact ⟨(measurable_hypSinhWeight m a (-β * q)).aemeasurable,
    (measurable_hypSinhWeight m a α).aemeasurable, ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top,
    P.ae_radius_pos.mono fun _ hx ↦
      ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (sinh_pos_of_pos hx) _)⟩

/-- **Sharp Repaired Corollary 3.4 (Nonnegative `ℝ≥0∞` Formulation on $\mathbb{H}^n$,
$n = m + 1 \ge 1$)**: for $1 \le q < \infty$ and $\alpha, \beta \in \mathbb{R}$, the weighted
$p = 1$ radial Hardy inequality on `TauCeti.Mostow.HypSpace m` holds with a finite constant
$C < \infty$ if and only if `HyperbolicHardyCond (m + 1) q α β` holds, and in that case
`hypHardyConst m a q α β` is the sharp least admissible constant. -/
theorem hyperbolic_radialHardyOp_iff_and_best_const (m : ℕ) (a : TauCeti.Mostow.HypSpace m)
    {q : ℝ} (hq : 1 ≤ q) (α β : ℝ) :
    let _ : MetricSpace (TauCeti.Mostow.HypSpace m) :=
      TauCeti.MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (TauCeti.Mostow.HypSpace m)
    let μ := TauCeti.riemannianVolume (𝓡 (m + 1)) (TauCeti.Mostow.HypSpace m)
    ((∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : TauCeti.Mostow.HypSpace m → ℝ≥0∞, AEMeasurable f μ →
        (∫⁻ x, radialHardyOp μ (fun y ↦ dist y a) f x ^ q *
          hypLeftWeight m a q β x ∂μ) ^ (1 / q) ≤
          C * ∫⁻ x, f x * hypRightWeight m a α x ∂μ) ↔
      HyperbolicHardyCond (m + 1) q α β) ∧
    (HyperbolicHardyCond (m + 1) q α β →
      IsLeast {C : ℝ≥0∞ | ∀ f : TauCeti.Mostow.HypSpace m → ℝ≥0∞, Measurable f →
        (∫⁻ x, radialHardyOp μ (fun y ↦ dist y a) f x ^ q *
          hypLeftWeight m a q β x ∂μ) ^ (1 / q) ≤
          C * ∫⁻ x, f x * hypRightWeight m a α x ∂μ}
        (hypHardyConst m a q α β)) := by
  let _ := hypMetricSpace m
  obtain ⟨hCH, _, _⟩ := TauCeti.Manifold.isCartanHadamard_hypSpace m; let _ := hCH
  let P := cartanHadamardPolarDecomposition (I := 𝓡 (m + 1)) (hypSpace_dim_pos m) a
  obtain ⟨hu, hv, hv_lt, hv_pos⟩ := hypSpace_weights_ae m a q α β
  exact ⟨(exists_radialHardyOp_bound_iff P hq hu hv hv_lt).trans
      (hypHardyConst_lt_top_iff m a hq α β),
    fun _ ↦ isLeast_radialHardyEndpointConst P hq hu hv hv_pos hv_lt⟩

/-- **Sharp Repaired Corollary 3.4 (Complex Formulation on $\mathbb{H}^n$,
$n = m + 1 \ge 1$)**: for $1 \le q < \infty$ and $\alpha, \beta \in \mathbb{R}$, the weighted
$p = 1$ radial Hardy inequality holds for all measurable $f : \mathbb{H}^n \to \mathbb{C}$ with a
finite constant $C < \infty$ if and only if `HyperbolicHardyCond (m + 1) q α β` holds, and in that
case `hypHardyConst m a q α β` is the sharp least admissible constant. -/
theorem hyperbolic_complex_hardy_iff_and_best_const (m : ℕ) (a : TauCeti.Mostow.HypSpace m)
    {q : ℝ} (hq : 1 ≤ q) (α β : ℝ) :
    let _ : MetricSpace (TauCeti.Mostow.HypSpace m) :=
      TauCeti.MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (TauCeti.Mostow.HypSpace m)
    let μ := TauCeti.riemannianVolume (𝓡 (m + 1)) (TauCeti.Mostow.HypSpace m)
    ((∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : TauCeti.Mostow.HypSpace m → ℂ, Measurable f →
        (∫⁻ x, (∫⁻ z in {z | dist z a ≤ dist x a}, ‖f z‖ₑ ∂μ) ^ q *
          hypLeftWeight m a q β x ∂μ) ^ (1 / q) ≤
          C * ∫⁻ x, ‖f x‖ₑ * hypRightWeight m a α x ∂μ) ↔
      HyperbolicHardyCond (m + 1) q α β) ∧
    (HyperbolicHardyCond (m + 1) q α β →
      IsLeast {C : ℝ≥0∞ | ∀ f : TauCeti.Mostow.HypSpace m → ℂ, Measurable f →
        (∫⁻ x, (∫⁻ z in {z | dist z a ≤ dist x a}, ‖f z‖ₑ ∂μ) ^ q *
          hypLeftWeight m a q β x ∂μ) ^ (1 / q) ≤
          C * ∫⁻ x, ‖f x‖ₑ * hypRightWeight m a α x ∂μ}
        (hypHardyConst m a q α β)) := by
  let _ := hypMetricSpace m
  obtain ⟨hCH, _, _⟩ := TauCeti.Manifold.isCartanHadamard_hypSpace m; let _ := hCH
  let P := cartanHadamardPolarDecomposition (I := 𝓡 (m + 1)) (hypSpace_dim_pos m) a
  obtain ⟨hu, hv, hv_lt, hv_pos⟩ := hypSpace_weights_ae m a q α β
  refine ⟨⟨fun ⟨C, hC, hbound⟩ ↦ ?_, fun hcond ↦ ?_⟩, fun _ ↦ ?_⟩
  · rw [← (exists_complex_radialHardy_bound_iff P hq hu hv hv_lt).trans
      (hypHardyConst_lt_top_iff m a hq α β)]
    exact ⟨C, hC, fun f hf ↦ le_trans (by gcongr with x; exact eNorm_integral_le_lintegral_eNorm _)
      (hbound f hf)⟩
  · obtain ⟨C, hC, hbound⟩ := ((exists_radialHardyOp_bound_iff P hq hu hv hv_lt).trans
      (hypHardyConst_lt_top_iff m a hq α β)).mpr hcond
    exact ⟨C, hC, fun f hf ↦ by
      simpa only [radialHardyOp_def] using hbound (fun z ↦ ‖f z‖ₑ) hf.eNorm.aemeasurable⟩
  · have hleast_lin := isLeast_radialHardyEndpointConst P hq hu hv hv_pos hv_lt
    have hleast_out := isLeast_radialHardyEndpointConst_complex P hq hu hv hv_pos hv_lt
    refine ⟨fun f hf ↦ ?_, fun C hC ↦ hleast_out.2 fun f hf ↦ le_trans
      (by gcongr with x; exact eNorm_integral_le_lintegral_eNorm _) (hC f hf)⟩
    rw [hypHardyConst_def]
    simpa only [radialHardyOp_def] using hleast_lin.1 (fun z ↦ ‖f z‖ₑ) hf.eNorm
private lemma lintegral_closedBall_indicator_hypRightWeight_zero (m : ℕ)
    (a : TauCeti.Mostow.HypSpace m) (R : ℝ) :
    let _ : MetricSpace (TauCeti.Mostow.HypSpace m) :=
      TauCeti.MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (TauCeti.Mostow.HypSpace m)
    let μ := TauCeti.riemannianVolume (𝓡 (m + 1)) (TauCeti.Mostow.HypSpace m)
    ∫⁻ x, (Metric.closedBall a R).indicator 1 x * hypRightWeight m a 0 x ∂μ =
      μ (Metric.closedBall a R) := by
  let _ := hypMetricSpace m
  rw [hypRightWeight_zero]; simp only [mul_one]
  exact lintegral_indicator_one Metric.isClosed_closedBall.measurableSet

/-- **Counterexample 1 to unguarded Corollary 3.4 (`main.tex:416-420`) at $(\alpha, \beta) =
(0, \frac{n-1}{q})$**: on $\mathbb{H}^n = \mathrm{HypSpace}\;m$ ($n = m + 1 \ge 1$), the exterior
weight integral diverges for every $R > 0$, testing $f = \mathbf{1}_{\overline{B}(a, 1)}$ yields
infinite LHS against finite RHS $\mathrm{vol}(\overline{B}(a, 1)) < \infty$, and no finite
constant $C < \infty$ satisfies the inequality for all measurable $f : \mathbb{H}^n \to \mathbb{C}$.
-/
theorem hyperbolic_counterexample_lower_boundary (m : ℕ) (a : TauCeti.Mostow.HypSpace m)
    {q : ℝ} (hq : 1 ≤ q) :
    let _ : MetricSpace (TauCeti.Mostow.HypSpace m) :=
      TauCeti.MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (TauCeti.Mostow.HypSpace m)
    let μ := TauCeti.riemannianVolume (𝓡 (m + 1)) (TauCeti.Mostow.HypSpace m)
    let β := (m : ℝ) / q
    (∀ R : ℝ, 0 < R → ∫⁻ x in {x | R < dist x a}, hypLeftWeight m a q β x ∂μ = ⊤) ∧
    (∫⁻ x, (Metric.closedBall a 1).indicator 1 x * hypRightWeight m a 0 x ∂μ =
        μ (Metric.closedBall a 1) ∧
      μ (Metric.closedBall a 1) < ⊤ ∧
      (∫⁻ x, radialHardyOp μ (fun y ↦ dist y a)
        ((Metric.closedBall a 1).indicator 1) x ^ q * hypLeftWeight m a q β x ∂μ) ^ (1 / q) = ⊤) ∧
    ¬ ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : TauCeti.Mostow.HypSpace m → ℂ, Measurable f →
      (∫⁻ x, (∫⁻ z in {z | dist z a ≤ dist x a}, ‖f z‖ₑ ∂μ) ^ q *
        hypLeftWeight m a q β x ∂μ) ^ (1 / q) ≤
        C * ∫⁻ x, ‖f x‖ₑ * hypRightWeight m a 0 x ∂μ := by
  let _ := hypMetricSpace m; have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hS := toSphere_euclidean_pos_and_lt_top (m + 1) (by omega); set β := (m : ℝ) / q
  have hexp0 : -β * q + ((m + 1 : ℕ) - 1 : ℝ) = 0 := by
    dsimp [β]; push_cast; field_simp [hq0.ne']; ring
  have hext_top : ∀ R : ℝ, 0 < R →
      ∫⁻ x in {x | R < dist x a}, hypLeftWeight m a q β x
        ∂TauCeti.riemannianVolume (𝓡 (m + 1)) (TauCeti.Mostow.HypSpace m) = ⊤ := fun R hR ↦ by
    rw [setLIntegral_hypLeftWeight_gt m a q β hR, hexp0,
      sinhTail_eq_top_of_nonneg le_rfl hR, ENNReal.mul_top hS.1.ne']
  obtain ⟨hball_pos, hball_lt⟩ := closedBall_hypSpace_pos_and_lt_top m a zero_lt_one
  refine ⟨hext_top, ⟨lintegral_closedBall_indicator_hypRightWeight_zero m a 1, hball_lt, ?_⟩, ?_⟩
  · have hlow := radialHardyOp_closedBall_indicator_ge m a hq0 β zero_lt_one; dsimp only at hlow
    rw [hext_top 1 zero_lt_one, ENNReal.mul_top (ENNReal.rpow_pos hball_pos hball_lt.ne).ne',
      ENNReal.top_rpow_of_pos (one_div_pos.mpr hq0)] at hlow; exact top_unique hlow
  · rw [(hyperbolic_complex_hardy_iff_and_best_const m a hq 0 β).1, hyperbolicCond_iff_conj hq0]
    rintro ⟨_, hlt, _, _, _⟩
    have hmul : -β * q + ((m + 1 : ℕ) - 1 : ℝ) = 0 := hexp0; push_cast at hmul; linarith

/-- **Counterexample 2 to unguarded Corollary 3.4 (`main.tex:416-420`) at $(\alpha, \beta) =
(0, \frac{n}{q})$**: on $\mathbb{H}^n = \mathrm{HypSpace}\;m$ ($n = m + 1 \ge 1$), testing
$f = \mathbf{1}_{\overline{B}(a, R)}$ as $R \to 0^+$ shows that no finite constant $C < \infty$
can bound LHS / RHS uniformly, and no finite constant $C < \infty$ satisfies the inequality for
all measurable $f : \mathbb{H}^n \to \mathbb{C}$. -/
theorem hyperbolic_counterexample_upper_boundary (m : ℕ) (a : TauCeti.Mostow.HypSpace m)
    {q : ℝ} (hq : 1 ≤ q) :
    let _ : MetricSpace (TauCeti.Mostow.HypSpace m) :=
      TauCeti.MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (TauCeti.Mostow.HypSpace m)
    let μ := TauCeti.riemannianVolume (𝓡 (m + 1)) (TauCeti.Mostow.HypSpace m)
    let β := ((m + 1 : ℕ) : ℝ) / q
    (∀ C : ℝ≥0, ∃ R ∈ Ioo (0 : ℝ) 1,
      0 < μ (Metric.closedBall a R) ∧ μ (Metric.closedBall a R) < ⊤ ∧
      ENNReal.ofReal C *
          ∫⁻ x, (Metric.closedBall a R).indicator 1 x * hypRightWeight m a 0 x ∂μ <
        (∫⁻ x, radialHardyOp μ (fun y ↦ dist y a)
          ((Metric.closedBall a R).indicator 1) x ^ q * hypLeftWeight m a q β x ∂μ) ^ (1 / q)) ∧
    ¬ ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : TauCeti.Mostow.HypSpace m → ℂ, Measurable f →
      (∫⁻ x, (∫⁻ z in {z | dist z a ≤ dist x a}, ‖f z‖ₑ ∂μ) ^ q *
        hypLeftWeight m a q β x ∂μ) ^ (1 / q) ≤
        C * ∫⁻ x, ‖f x‖ₑ * hypRightWeight m a 0 x ∂μ := by
  let _ := hypMetricSpace m
  have hq0 : 0 < q := zero_lt_one.trans_le hq; have hqinv : 0 < 1 / q := one_div_pos.mpr hq0
  have hS := toSphere_euclidean_pos_and_lt_top (m + 1) (by omega); set β := ((m + 1 : ℕ) : ℝ) / q
  have hexp_neg1 : -β * q + ((m + 1 : ℕ) - 1 : ℝ) = -1 := by
    dsimp [β]; push_cast; field_simp [hq0.ne']; ring
  refine ⟨fun C ↦ ?_, ?_⟩
  · set c : ℝ := (C : ℝ)
    set S_real := ((volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere Set.univ).toReal
    have hS_pos : 0 < S_real := ENNReal.toReal_pos hS.1.ne' hS.2.ne
    set target := 4 * ((c + 1) ^ q / S_real); set R := min (1 / 2 : ℝ) (Real.exp (-target))
    have hR0 : 0 < R := lt_min (by norm_num) (Real.exp_pos _)
    have hR1 : R < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    obtain ⟨hball_pos, hball_lt⟩ := closedBall_hypSpace_pos_and_lt_top m a hR0
    set B := TauCeti.riemannianVolume (𝓡 (m + 1)) (TauCeti.Mostow.HypSpace m)
      (Metric.closedBall a R)
    have hc1_pos : 0 < (c + 1) ^ q :=
      Real.rpow_pos_of_pos (add_pos_of_nonneg_of_pos C.coe_nonneg zero_lt_one) _
    have hlog_ge : (c + 1) ^ q < S_real * (2⁻¹ * (-Real.log R)) := by
      have h1 := Real.log_le_log hR0 (min_le_right _ _); rw [Real.log_exp] at h1
      have hmul := mul_le_mul_of_nonneg_left (by linarith : target ≤ -Real.log R)
        (mul_nonneg hS_pos.le (by norm_num : (0 : ℝ) ≤ 2⁻¹))
      have heq : S_real * 2⁻¹ * target = 2 * (c + 1) ^ q := by
        dsimp [target]; field_simp [hS_pos.ne']; norm_num
      linarith [show S_real * (2⁻¹ * (-Real.log R)) = S_real * 2⁻¹ * (-Real.log R) by ring]
    have hprod : ENNReal.ofReal ((c + 1) ^ q) <
        ((volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere Set.univ) *
          sinhTail (-1) R := by
      refine ((ENNReal.ofReal_lt_ofReal_iff (hc1_pos.trans hlog_ge)).mpr hlog_ge).trans_le ?_
      rw [ENNReal.ofReal_mul hS_pos.le, ENNReal.ofReal_toReal hS.2.ne]
      exact mul_le_mul_of_nonneg_left (sinhTail_neg_one_ge_half_neg_log hR0 hR1.le) zero_le
    have hC_lt : ENNReal.ofReal c <
        (((volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere Set.univ) *
          sinhTail (-1) R) ^ (1 / q) := by
      have h1 : ENNReal.ofReal c < (ENNReal.ofReal ((c + 1) ^ q)) ^ (1 / q) := by
        rw [ENNReal.ofReal_rpow_of_pos hc1_pos,
          ← Real.rpow_mul (add_nonneg C.coe_nonneg zero_le_one),
          mul_one_div_cancel hq0.ne', Real.rpow_one]
        exact (ENNReal.ofReal_lt_ofReal_iff
          (add_pos_of_nonneg_of_pos C.coe_nonneg zero_lt_one)).mpr (lt_add_one _)
      exact h1.trans_le (ENNReal.rpow_le_rpow hprod.le hqinv.le)
    refine ⟨R, ⟨hR0, hR1⟩, hball_pos, hball_lt, ?_⟩
    rw [lintegral_closedBall_indicator_hypRightWeight_zero]
    refine lt_of_lt_of_le (ENNReal.mul_lt_mul_left hball_pos.ne' hball_lt.ne hC_lt) ?_
    have hlow := radialHardyOp_closedBall_indicator_ge m a hq0 β hR0; dsimp only at hlow
    rwa [← hexp_neg1, ← setLIntegral_hypLeftWeight_gt m a q β hR0, mul_comm _ B,
      ← show (B ^ q) ^ (1 / q) = B by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one],
      ← ENNReal.mul_rpow_of_nonneg _ _ hqinv.le]
  · rw [(hyperbolic_complex_hardy_iff_and_best_const m a hq 0 β).1, hyperbolicCond_iff_conj hq0]
    rintro ⟨_, _, _, hzero, _⟩
    have h0 : -β * q + ((m + 1 : ℕ) : ℝ) = 0 := by dsimp [β]; field_simp [hq0.ne']; ring
    exact lt_irrefl 0 (hzero h0)

end HyperbolicSpace

/-! ### 3. Section 3.2(c): Cartan--Hadamard Manifolds of Constant Sectional Curvature `-b` -/

section ConstantCurvatureCartanHadamard
private lemma lintegral_Ioi_rpow_of_lt_neg_one {s R : ℝ} (hs : s < -1) (hR : 0 < R) :
    ∫⁻ r in Ioi R, ENNReal.ofReal (r ^ s) = ENNReal.ofReal (-R ^ (s + 1) / (s + 1)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt hs hR)
      ((ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦ Real.rpow_nonneg (hR.trans hr).le _),
    integral_Ioi_rpow_of_lt hs hR]
private lemma lintegral_Ioi_rpow_eq_top_of_neg_one_le {s R : ℝ} (hs : -1 ≤ s) (hR : 0 < R) :
    ∫⁻ r in Ioi R, ENNReal.ofReal (r ^ s) = ⊤ := by
  by_contra htop; have hlt : ∫⁻ r in Ioi R, ENNReal.ofReal (r ^ s) < ⊤ := lt_top_iff_ne_top.mpr htop
  have hae : (fun r : ℝ ↦ ‖r ^ s‖ₑ) =ᵐ[volume.restrict (Ioi R)]
      fun r : ℝ ↦ ENNReal.ofReal (r ^ s) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦ by
      dsimp only; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (hR.trans hr).le s)]
  exact not_integrableOn_Ioi_rpow_of_neg_one_le hs
    ⟨(measurable_id.pow_const s).aestronglyMeasurable,
      by rwa [hasFiniteIntegral_iff_eNorm, lintegral_congr_ae hae]⟩
private lemma essSup_Ioo_rpow_neg_alpha {α R : ℝ} (hα : α ≤ 0) (hR : 0 < R) :
    essSup (fun r : ℝ ↦ (ENNReal.ofReal (r ^ α))⁻¹) (volume.restrict (Ioo 0 R)) =
      ENNReal.ofReal (R ^ (-α)) := by
  have hae : (fun r : ℝ ↦ (ENNReal.ofReal (r ^ α))⁻¹) =ᵐ[volume.restrict (Ioo 0 R)]
      fun r : ℝ ↦ ENNReal.ofReal (r ^ (-α)) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ by
      dsimp only
      rw [Real.rpow_neg hr.1.le, ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hr.1 _)]
  rw [essSup_congr_ae hae]
  exact essSup_Ioo_of_right_continuous hR (Real.rpow_pos_of_pos hR _)
    (fun r hr ↦ Real.rpow_le_rpow hr.1.le hr.2.le (neg_nonneg.mpr hα))
    (Real.continuousAt_rpow_const R (-α) (Or.inl hR.ne'))
private lemma essSup_Ioo_rpow_pos_alpha {α R : ℝ} (hα : 0 < α) (hR : 0 < R) :
    essSup (fun r : ℝ ↦ (ENNReal.ofReal (r ^ α))⁻¹) (volume.restrict (Ioo 0 R)) = ⊤ := by
  refine essSup_Ioo_eq_top_of_unbound hR fun M ↦ ?_
  set M' : ℝ := (M : ℝ) + 1; have hM' : 0 < M' := add_pos_of_nonneg_of_pos M.coe_nonneg zero_lt_one
  set δ := min (R / 2) (M' ^ (-(1 / α)) / 2)
  have hδ0 : 0 < δ := lt_min (half_pos hR) (half_pos (Real.rpow_pos_of_pos hM' _))
  refine ⟨δ, ⟨hδ0, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hR)⟩, fun r hr ↦ ?_⟩
  have hr_lt : r < M' ^ (-(1 / α)) :=
    hr.2.trans_le ((min_le_right _ _).trans (half_le_self (Real.rpow_nonneg hM'.le _)))
  have hpow_gt : (M : ℝ) < (r ^ α)⁻¹ := by
    have h1 : r ^ α < (M' ^ (-(1 / α))) ^ α := Real.rpow_lt_rpow hr.1.le hr_lt hα
    rw [← Real.rpow_mul hM'.le, neg_mul, one_div_mul_cancel hα.ne', Real.rpow_neg_one] at h1
    exact lt_trans (lt_add_one _) ((lt_inv_comm₀ (Real.rpow_pos_of_pos hr.1 _) hM').mp h1)
  rw [← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hr.1 _), ← ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr (Real.rpow_pos_of_pos hr.1 _))).mpr hpow_gt
private lemma essSup_Ioo_comp_mul_left {c R : ℝ} (hc : 0 < c) (_hR : 0 < R)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    essSup (fun r : ℝ ↦ g (c * r)) (volume.restrict (Ioo 0 R)) =
      essSup g (volume.restrict (Ioo 0 (c * R))) := by
  rw [essSup_eq_sInf, essSup_eq_sInf]; congr 1; ext a; simp only [Set.mem_ofPred_eq]
  have hS_meas : MeasurableSet (Ioo 0 (c * R) ∩ {t | a < g t}) :=
    measurableSet_Ioo.inter (measurableSet_lt measurable_const hg)
  have hpre : (fun r : ℝ ↦ c * r) ⁻¹' (Ioo 0 (c * R) ∩ {t | a < g t}) =
      Ioo 0 R ∩ {r | a < g (c * r)} := by
    ext r; simp only [mem_preimage, mem_inter_iff, mem_Ioo, Set.mem_ofPred_eq]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦
        ⟨⟨pos_of_mul_pos_right h1 hc.le, lt_of_mul_lt_mul_left h2 hc.le⟩, h3⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨mul_pos hc h1, mul_lt_mul_of_pos_left h2 hc⟩, h3⟩⟩
  rw [Measure.restrict_apply' measurableSet_Ioo, Measure.restrict_apply' measurableSet_Ioo,
    inter_comm _ (Ioo 0 R), inter_comm _ (Ioo 0 (c * R)), ← hpre]
  have hmap := Measure.map_apply (μ := volume) (measurable_id'.const_mul c) hS_meas
  rw [Real.map_volume_mul_left hc.ne', smul_apply, smul_eq_mul] at hmap; rw [← hmap]
  have hc_pos : 0 < ENNReal.ofReal |c⁻¹| :=
    ENNReal.ofReal_pos.mpr (abs_pos.mpr (inv_ne_zero hc.ne'))
  exact ⟨fun h ↦ (mul_eq_zero.mp h).resolve_left hc_pos.ne', fun h ↦ by rw [h, mul_zero]⟩
private noncomputable def flatCartanHadamardConst (n : ℕ) (q β : ℝ) : ℝ≥0∞ :=
  ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere Set.univ) ^ (1 / q) *
    ENNReal.ofReal (|β * q - (n : ℝ)| ^ (-(1 / q)))
private lemma flatCartanHadamardConst_lt_top {n : ℕ} (hn : 1 ≤ n) {q β : ℝ} (hq : 0 < q) :
    flatCartanHadamardConst n q β < ⊤ :=
  ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hq).le
    (toSphere_euclidean_pos_and_lt_top n hn).2.ne) ENNReal.ofReal_lt_top
private lemma flatSlice_prod_eq {s q α R : ℝ} (hs1 : s + 1 < 0) (hR : 0 < R) :
    (ENNReal.ofReal (-R ^ (s + 1) / (s + 1))) ^ (1 / q) * ENNReal.ofReal (R ^ (-α)) =
      ENNReal.ofReal ((-(s + 1)) ^ (-(1 / q)) * R ^ ((s + 1) / q - α)) := by
  have hpos : 0 < -(s + 1) := neg_pos.mpr hs1
  have hquot : -R ^ (s + 1) / (s + 1) = R ^ (s + 1) * (-(s + 1))⁻¹ := by field_simp [hpos.ne']
  have harg : 0 < R ^ (s + 1) * (-(s + 1))⁻¹ :=
    mul_pos (Real.rpow_pos_of_pos hR _) (inv_pos.mpr hpos)
  rw [hquot, ENNReal.ofReal_rpow_of_pos harg, ← ENNReal.ofReal_mul (Real.rpow_nonneg harg.le _)]
  congr 1; rw [Real.mul_rpow (Real.rpow_nonneg hR.le _) (inv_nonneg.mpr hpos.le),
    ← Real.rpow_mul hR.le, mul_one_div, Real.inv_rpow hpos.le,
    Real.rpow_neg hpos.le, mul_comm (R ^ _), sub_eq_add_neg, Real.rpow_add hR]; ring
private lemma aemeasurable_ofReal_comp_dist_rpow {M : Type*} [PseudoMetricSpace M]
    [MeasurableSpace M] [OpensMeasurableSpace M] (μ : Measure M) {g : ℝ → ℝ} (hg : Continuous g)
    (a : M) (p : ℝ) :
    AEMeasurable (fun x : M ↦ ENNReal.ofReal (g (dist x a) ^ p)) μ :=
  (ENNReal.measurable_ofReal.comp
    ((hg.comp (continuous_id.dist continuous_const)).measurable.pow_const p)).aemeasurable

section GeneralManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [TauCeti.Manifold.IsCartanHadamard I M] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

/-- **Section 3.2(c) (`b = 0`): Exact Endpoint Constant on Flat Cartan--Hadamard Manifolds**:
on a Cartan--Hadamard manifold $(M, g)$ of dimension $n = \mathrm{finrank}_{\mathbb{R}} E \ge 1$
with constant sectional curvature $0$, the radial $p = 1$ endpoint constant for power weights
$u(x) = |x|_a^{-\beta q}$ and $v(x) = |x|_a^\alpha$ equals
$|\mathbb{S}^{n-1}|^{1/q} |\beta q - n|^{-1/q}$ when `FlatCartanHadamardHardyCond n q α β` holds,
and $\infty$ otherwise. -/
theorem flatCartanHadamard_hardyEndpointConst_eq (hdim : 1 ≤ Module.finrank ℝ E)
    (hK : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) 0)
    (a : M) {q : ℝ} (hq : 1 ≤ q) (α β : ℝ) :
    radialHardyEndpointConst (TauCeti.riemannianVolume I M) (fun x ↦ dist x a) q
      (fun x ↦ ENNReal.ofReal (dist x a ^ (-β * q)))
      (fun x ↦ ENNReal.ofReal (dist x a ^ α)) =
      @ite _ (FlatCartanHadamardHardyCond (Module.finrank ℝ E) q α β) (Classical.propDecidable _)
        (((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).toSphere Set.univ) ^
            (1 / q) *
          ENNReal.ofReal (|β * q - (Module.finrank ℝ E : ℝ)| ^ (-(1 / q))))
        ⊤ := by
  classical
  have hq0 : 0 < q := zero_lt_one.trans_le hq; have hqinv : 0 < 1 / q := one_div_pos.mpr hq0
  have hdim1 : 1 ≤ Module.finrank ℝ E := hdim
  let P := cartanHadamardPolarDecomposition (I := I) hdim1 a
  have hS := toSphere_euclidean_pos_and_lt_top (Module.finrank ℝ E) hdim1
  have hWpos (R : ℝ) : ∀ᵐ r ∂volume.restrict (Ioo 0 R), 0 < P.radialWeight r :=
    (ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦
      cartanHadamardPolarDecomposition_radialWeight_pos (I := I) hdim1 a hr.1
  have hm_u : Measurable (fun r : ℝ ↦ ENNReal.ofReal (r ^ (-β * q))) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
  have hm_v : Measurable (fun r : ℝ ↦ (ENNReal.ofReal (r ^ α))⁻¹) :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).inv
  set n := Module.finrank ℝ E; set s := -β * q + ((n : ℝ) - 1)
  let slice : ℝ → ℝ≥0∞ := fun R ↦
    (∫⁻ y in {y : M | R < dist y a}, ENNReal.ofReal (dist y a ^ (-β * q))
        ∂TauCeti.riemannianVolume I M) ^ (1 / q) *
      essSup (fun y : M ↦ (ENNReal.ofReal (dist y a ^ α))⁻¹)
        ((TauCeti.riemannianVolume I M).restrict {y | dist y a ≤ R})
  have hU_eq : ∀ R : ℝ, 0 < R →
      ∫⁻ y in {y : M | R < dist y a}, ENNReal.ofReal (dist y a ^ (-β * q))
        ∂TauCeti.riemannianVolume I M =
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere Set.univ) *
        ∫⁻ r in Ioi R, ENNReal.ofReal (r ^ s) := fun R hR ↦ by
    rw [P.lintegral_radial_gt_eq hm_u hR.le, ← lintegral_const_mul' _ _ hS.2.ne]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr0 : 0 < r := hR.trans hr
    have hrad := cartanHadamardPolarDecomposition_radialWeight_of_hasConstantSectionalCurvature
      (I := I) hdim1 le_rfl (by simpa using hK) a hr0
    rw [hrad]; simp only [neg_zero, TauCeti.Manifold.modelSine_zero_left]
    rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr0.le _)]
    congr 2; rw [← Real.rpow_natCast, ← Real.rpow_add hr0, Nat.cast_sub hdim1, Nat.cast_one]
  have hslice_eq : ∀ {R : ℝ}, 0 < R → s < -1 → α ≤ 0 → slice R =
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere Set.univ) ^ (1 / q) *
        ENNReal.ofReal ((-(s + 1)) ^ (-(1 / q)) * R ^ ((s + 1) / q - α)) := by
    intro R hR hs1 hα0; dsimp only [slice]
    rw [hU_eq R hR, lintegral_Ioi_rpow_of_lt_neg_one hs1 hR,
      P.essSup_radial_eq_ball hm_v R (hWpos R), essSup_Ioo_rpow_neg_alpha hα0 hR,
      ENNReal.mul_rpow_of_nonneg _ _ hqinv.le, mul_assoc, flatSlice_prod_eq (by linarith) hR]
  by_cases hcond : FlatCartanHadamardHardyCond n q α β
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]; obtain ⟨hβq, hα, hsum⟩ := hcond
    have hs_lt : s < -1 := by dsimp [s]; linarith
    have hexp0 : (s + 1) / q - α = 0 := by
      have h1 : (α + β) * q = (n : ℝ) / q * q := congrArg (fun x : ℝ ↦ x * q) hsum
      rw [add_mul, div_mul_cancel₀ _ hq0.ne'] at h1; dsimp [s]; field_simp [hq0.ne']; linarith
    have hslice : ∀ R : ℝ, 0 < R → slice R =
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere Set.univ) ^ (1 / q) *
          ENNReal.ofReal (|β * q - (n : ℝ)| ^ (-(1 / q))) := fun R hR ↦ by
      rw [hslice_eq hR hs_lt hα.le, hexp0, Real.rpow_zero, mul_one,
        show |β * q - (n : ℝ)| = -(s + 1) by
          rw [show β * q - (n : ℝ) = -(s + 1) by dsimp [s]; ring, abs_of_pos (by linarith)]]
    rw [radialHardyEndpointConst_def]; change ⨆ R : Ioi (0 : ℝ), slice R.1 = _
    exact le_antisymm (iSup_le fun R ↦ (hslice R.1 R.2).le)
      (le_trans (hslice 1 zero_lt_one).ge (le_iSup_of_le ⟨1, zero_lt_one⟩ le_rfl))
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond, eq_top_iff, radialHardyEndpointConst_def]
    change ⊤ ≤ ⨆ R : Ioi (0 : ℝ), slice R.1
    by_cases hβq : (n : ℝ) < β * q
    · by_cases hα : α ≤ 0
      · have hsum_ne : α + β ≠ (n : ℝ) / q := fun hs ↦ by
          apply hcond; refine ⟨hβq, ?_, hs⟩
          have hq_eq : (α + β) * q = (n : ℝ) / q * q := congrArg (fun x : ℝ ↦ x * q) hs
          rw [add_mul, div_mul_cancel₀ _ hq0.ne'] at hq_eq
          exact neg_of_mul_neg_left (by linarith : α * q < 0) hq0.le
        have hs_lt : s < -1 := by dsimp [s]; linarith
        set e : ℝ := (s + 1) / q - α
        have he_ne : e ≠ 0 := fun he0 ↦ hsum_ne <| by
          have hq_eq : ((s + 1) / q - α) * q = 0 := by change e * q = 0; rw [he0, zero_mul]
          rw [sub_mul, div_mul_cancel₀ _ hq0.ne'] at hq_eq; dsimp [s] at hq_eq
          rw [eq_div_iff hq0.ne']; linarith
        set S_pow := ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere Set.univ) ^ (1 / q)
        have hS_lt : S_pow < ⊤ := ENNReal.rpow_lt_top_of_nonneg hqinv.le hS.2.ne
        set c₀ : ℝ := S_pow.toReal * (-(s + 1)) ^ (-(1 / q))
        have hc₀ : 0 < c₀ := mul_pos (ENNReal.toReal_pos (ENNReal.rpow_pos hS.1 hS.2.ne).ne'
          hS_lt.ne) (Real.rpow_pos_of_pos (by linarith) _)
        rw [top_le_iff]; by_contra hne_top
        obtain ⟨C₀, _, hC₀⟩ := toNNReal_lt_top_witness (lt_top_iff_ne_top.mpr hne_top)
        set B := (C₀.toReal + 1) / c₀; have hB : 0 < B := by positivity
        set R := B ^ (1 / e); have hR0 : 0 < R := Real.rpow_pos_of_pos hB _
        have hsliceR : slice R = ENNReal.ofReal (C₀.toReal + 1) := by
          rw [hslice_eq hR0 hs_lt hα, ← ENNReal.ofReal_toReal hS_lt.ne,
            ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
          congr 1; calc S_pow.toReal * ((-(s + 1)) ^ (-(1 / q)) * R ^ ((s + 1) / q - α))
              = c₀ * R ^ e := by dsimp [c₀, e]; ring
            _ = C₀.toReal + 1 := by
              dsimp [R]; rw [← Real.rpow_mul hB.le, one_div_mul_cancel he_ne, Real.rpow_one]
              dsimp [B]; exact mul_div_cancel₀ _ hc₀.ne'
        have hle : ENNReal.ofReal (C₀.toReal + 1) ≤ ↑C₀ := by
          rw [← hsliceR]; exact (le_iSup_of_le ⟨R, hR0⟩ le_rfl).trans hC₀
        have hcontra := ofReal_le_coe_nnreal_le hle; linarith
      · push Not at hα; refine le_trans ?_ (le_iSup_of_le ⟨1, zero_lt_one⟩ le_rfl)
        dsimp only [slice]
        rw [P.essSup_radial_eq_ball hm_v 1 (hWpos 1), essSup_Ioo_rpow_pos_alpha hα zero_lt_one,
          hU_eq 1 zero_lt_one,
          lintegral_Ioi_rpow_of_lt_neg_one (by dsimp [s]; linarith) zero_lt_one, ENNReal.mul_top]
        refine (ENNReal.rpow_pos (ENNReal.mul_pos hS.1.ne' (ENNReal.ofReal_pos.mpr ?_).ne')
          (ENNReal.mul_ne_top hS.2.ne ENNReal.ofReal_ne_top)).ne'
        have hs1 : s + 1 < 0 := by dsimp [s]; linarith
        rw [Real.one_rpow]; exact div_pos_of_neg_of_neg (by norm_num) hs1
    · push Not at hβq; refine le_trans ?_ (le_iSup_of_le ⟨1, zero_lt_one⟩ le_rfl)
      dsimp only [slice]
      rw [hU_eq 1 zero_lt_one,
        lintegral_Ioi_rpow_eq_top_of_neg_one_le (by dsimp [s]; linarith) zero_lt_one,
        ENNReal.mul_top hS.1.ne', ENNReal.top_rpow_of_pos hqinv, ENNReal.top_mul ?_]
      rw [P.essSup_radial_eq_ball hm_v 1 (hWpos 1)]
      rcases le_or_gt α 0 with hα | hα
      · rw [essSup_Ioo_rpow_neg_alpha hα zero_lt_one]; simp
      · rw [essSup_Ioo_rpow_pos_alpha hα zero_lt_one]; exact ENNReal.top_ne_zero
private abbrev ComplexRadialHardyIffAndLeast (μ : Measure M) (q : ℝ) (u v : M → ℝ≥0∞)
    (a : M) (Cond : Prop) (C_best : ℝ≥0∞) : Prop :=
  ((∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : M → ℂ, Measurable f →
      (∫⁻ x, (∫⁻ z in {z | dist z a ≤ dist x a}, ‖f z‖ₑ ∂μ) ^ q * u x ∂μ) ^ (1 / q) ≤
        C * ∫⁻ x, ‖f x‖ₑ * v x ∂μ) ↔ Cond) ∧
  (Cond → IsLeast {C : ℝ≥0∞ | ∀ f : M → ℂ, Measurable f →
      (∫⁻ x, (∫⁻ z in {z | dist z a ≤ dist x a}, ‖f z‖ₑ ∂μ) ^ q * u x ∂μ) ^ (1 / q) ≤
        C * ∫⁻ x, ‖f x‖ₑ * v x ∂μ} C_best)
private lemma complex_radialHardy_iff_and_best_const_of_endpointConst
    (hdim : 1 ≤ Module.finrank ℝ E) (a : M) {q : ℝ} (hq : 1 ≤ q) {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_pos : ∀ r : ℝ, 0 < r → 0 < g r) (α β : ℝ)
    {C_best : ℝ≥0∞} {Cond : Prop}
    (hconst : radialHardyEndpointConst (TauCeti.riemannianVolume I M) (fun x ↦ dist x a) q
      (fun x ↦ ENNReal.ofReal (g (dist x a) ^ (-β * q)))
      (fun x ↦ ENNReal.ofReal (g (dist x a) ^ α)) = C_best)
    (hlt_iff : C_best < ⊤ ↔ Cond) :
    ComplexRadialHardyIffAndLeast (TauCeti.riemannianVolume I M) q
      (fun x ↦ ENNReal.ofReal (g (dist x a) ^ (-β * q)))
      (fun x ↦ ENNReal.ofReal (g (dist x a) ^ α)) a Cond C_best := by
  let P := cartanHadamardPolarDecomposition (I := I) hdim a
  have hu := aemeasurable_ofReal_comp_dist_rpow (TauCeti.riemannianVolume I M) hg_cont a (-β * q)
  have hv := aemeasurable_ofReal_comp_dist_rpow (TauCeti.riemannianVolume I M) hg_cont a α
  have hv_lt : ∀ᵐ x ∂TauCeti.riemannianVolume I M,
      ENNReal.ofReal (g (dist x a) ^ α) < ⊤ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hv_pos : ∀ᵐ x ∂TauCeti.riemannianVolume I M,
      0 < ENNReal.ofReal (g (dist x a) ^ α) :=
    P.ae_radius_pos.mono fun _ hx ↦ ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (hg_pos _ hx) _)
  refine ⟨⟨fun ⟨C, hC, hbound⟩ ↦ ?_, fun hcond ↦ ?_⟩, fun _ ↦ ?_⟩
  · rw [← hlt_iff, ← hconst, ← exists_complex_radialHardy_bound_iff P hq hu hv hv_lt]
    exact ⟨C, hC, fun f hf ↦ le_trans (by gcongr with x; exact eNorm_integral_le_lintegral_eNorm _)
      (hbound f hf)⟩
  · rw [← hlt_iff, ← hconst, ← exists_radialHardyOp_bound_iff P hq hu hv hv_lt] at hcond
    obtain ⟨C, hC, hbound⟩ := hcond
    exact ⟨C, hC, fun f hf ↦ by
      simpa only [radialHardyOp_def] using hbound (fun z ↦ ‖f z‖ₑ) hf.eNorm.aemeasurable⟩
  · have hleast_lin := isLeast_radialHardyEndpointConst P hq hu hv hv_pos hv_lt
    have hleast_out := isLeast_radialHardyEndpointConst_complex P hq hu hv hv_pos hv_lt
    rw [hconst] at hleast_lin hleast_out
    refine ⟨fun f hf ↦ ?_, fun C hC ↦ hleast_out.2 fun f hf ↦ le_trans
      (by gcongr with x; exact eNorm_integral_le_lintegral_eNorm _) (hC f hf)⟩
    simpa only [radialHardyOp_def] using hleast_lin.1 (fun z ↦ ‖f z‖ₑ) hf.eNorm

/-- **Section 3.2(c) (`b = 0`): Flat Cartan--Hadamard Power-Weight Hardy Theorem**:
on any Cartan--Hadamard manifold $(M, g)$ of dimension $n = \mathrm{finrank}_{\mathbb{R}} E \ge 1$
with constant sectional curvature $0$, the weighted $p = 1$, $1 \le q < \infty$ radial Hardy
inequality with $u(x) = |x|_a^{-\beta q}$ and $v(x) = |x|_a^\alpha$ holds with a finite constant
if and only if $\beta q > n$, $\alpha < 0$, and $\alpha + \beta = \frac{n}{q}$, with sharp
least constant $C = |\mathbb{S}^{n-1}|^{1/q} |\beta q - n|^{-1/q}$. -/
theorem flatCartanHadamard_hardy_iff_and_best_const (hdim : 1 ≤ Module.finrank ℝ E)
    (hK : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) 0)
    (a : M) {q : ℝ} (hq : 1 ≤ q) (α β : ℝ) :
    let μ := TauCeti.riemannianVolume I M
    let C_best :=
      ((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).toSphere Set.univ) ^
          (1 / q) *
        ENNReal.ofReal (|β * q - (Module.finrank ℝ E : ℝ)| ^ (-(1 / q)))
    ((∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : M → ℂ, Measurable f →
        (∫⁻ x, (∫⁻ z in {z | dist z a ≤ dist x a}, ‖f z‖ₑ ∂μ) ^ q *
          ENNReal.ofReal (dist x a ^ (-β * q)) ∂μ) ^ (1 / q) ≤
          C * ∫⁻ x, ‖f x‖ₑ * ENNReal.ofReal (dist x a ^ α) ∂μ) ↔
      FlatCartanHadamardHardyCond (Module.finrank ℝ E) q α β) ∧
    (FlatCartanHadamardHardyCond (Module.finrank ℝ E) q α β →
      IsLeast {C : ℝ≥0∞ | ∀ f : M → ℂ, Measurable f →
        (∫⁻ x, (∫⁻ z in {z | dist z a ≤ dist x a}, ‖f z‖ₑ ∂μ) ^ q *
          ENNReal.ofReal (dist x a ^ (-β * q)) ∂μ) ^ (1 / q) ≤
          C * ∫⁻ x, ‖f x‖ₑ * ENNReal.ofReal (dist x a ^ α) ∂μ}
        C_best) := by
  classical
  have hq0 : 0 < q := zero_lt_one.trans_le hq; have hdim1 : 1 ≤ Module.finrank ℝ E := hdim
  have hres := complex_radialHardy_iff_and_best_const_of_endpointConst hdim a hq continuous_id'
    (fun _ hr ↦ hr) α β (flatCartanHadamard_hardyEndpointConst_eq hdim hK a hq α β) (by
      split_ifs with hcond
      · exact ⟨fun _ ↦ hcond, fun _ ↦ flatCartanHadamardConst_lt_top hdim1 hq0⟩
      · exact ⟨fun htop ↦ absurd htop (lt_irrefl ⊤), fun h ↦ absurd h hcond⟩)
  refine ⟨hres.1, fun hcond ↦ ?_⟩
  have hleast := hres.2 hcond; rwa [ite_eq_left_iff.mpr fun h ↦ absurd hcond h] at hleast

/-- **Section 3.2(c) (`b > 0`): Exact Endpoint Constant on Negatively Curved Cartan--Hadamard
Manifolds**: on a Cartan--Hadamard manifold $(M, g)$ of dimension
$n = \mathrm{finrank}_{\mathbb{R}} E \ge 1$ with constant sectional curvature $-b$ ($b > 0$), the
radial $p = 1$ endpoint constant for weights $u_b(x) = (\sinh(\sqrt{b}\,|x|_a))^{-\beta q}$ and
$v_b(x) = (\sinh(\sqrt{b}\,|x|_a))^\alpha$ satisfies the exact scaling identity
$$A_{M, b, q, \alpha, \beta} = b^{-n/(2q)} A_{\mathbb{H}^n, q, \alpha, \beta}.$$ -/
theorem negCurvCartanHadamard_hardyEndpointConst_eq (hdim : 1 ≤ Module.finrank ℝ E)
    {b : ℝ} (hb : 0 < b)
    (hK : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) (-b))
    (a : M) {q : ℝ} (hq : 0 < q) (α β : ℝ) :
    radialHardyEndpointConst (TauCeti.riemannianVolume I M) (fun x ↦ dist x a) q
      (fun x ↦ ENNReal.ofReal (Real.sinh (Real.sqrt b * dist x a) ^ (-β * q)))
      (fun x ↦ ENNReal.ofReal (Real.sinh (Real.sqrt b * dist x a) ^ α)) =
      ENNReal.ofReal (b ^ (-((Module.finrank ℝ E : ℝ) / (2 * q)))) *
        hypHardyConst (Module.finrank ℝ E - 1)
          (TauCeti.WithMetric.toWithMetric
            (TauCeti.Mostow.hypMetric (Module.finrank ℝ E - 1)) 0) q α β := by
  have hqinv : 0 < 1 / q := one_div_pos.mpr hq; have hdim1 : 1 ≤ Module.finrank ℝ E := hdim
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Module.finrank ℝ E ≠ 0)
  rw [Nat.succ_eq_add_one] at hm; rw [hm, Nat.add_sub_cancel]
  let P := cartanHadamardPolarDecomposition (I := I) hdim1 a
  have hS := toSphere_euclidean_pos_and_lt_top (m + 1) (by omega)
  have hWpos (R : ℝ) : ∀ᵐ r ∂volume.restrict (Ioo 0 R), 0 < P.radialWeight r :=
    (ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦
      cartanHadamardPolarDecomposition_radialWeight_pos (I := I) hdim1 a hr.1
  set sb := Real.sqrt b; have hsb : 0 < sb := Real.sqrt_pos.mpr hb; set s := -β * q + (m : ℝ)
  have hm_u : Measurable (fun r : ℝ ↦ ENNReal.ofReal (Real.sinh (sb * r) ^ (-β * q))) :=
    ENNReal.measurable_ofReal.comp
      ((Real.continuous_sinh.comp (continuous_const.mul continuous_id)).measurable.pow_const _)
  have hm_v : Measurable (fun r : ℝ ↦ (ENNReal.ofReal (Real.sinh (sb * r) ^ α))⁻¹) :=
    (ENNReal.measurable_ofReal.comp
      ((Real.continuous_sinh.comp (continuous_const.mul continuous_id)).measurable.pow_const _)).inv
  have hscale_const : ENNReal.ofReal (b ^ (-(((m + 1 : ℕ) : ℝ) / (2 * q)))) =
      (ENNReal.ofReal (sb ^ (-((m + 1 : ℕ) : ℝ)))) ^ (1 / q) := by
    rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hsb _)]; congr 1
    rw [show sb = b ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow b, ← Real.rpow_mul hb.le,
      ← Real.rpow_mul hb.le]; congr 1; ring
  have hU : ∀ R : ℝ, 0 < R → ∫⁻ y in {y : M | R < dist y a},
      ENNReal.ofReal (Real.sinh (sb * dist y a) ^ (-β * q)) ∂TauCeti.riemannianVolume I M =
      ENNReal.ofReal (sb ^ (-((m + 1 : ℕ) : ℝ))) *
        ((volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere Set.univ) *
        sinhTail (-β * q + ((m + 1 : ℕ) - 1 : ℝ)) (sb * R) := fun R hR ↦ by
    rw [P.lintegral_radial_gt_eq hm_u hR.le]
    have hcongr : ∫⁻ r in Ioi R,
        ENNReal.ofReal (Real.sinh (sb * r) ^ (-β * q)) * P.radialWeight r =
        ((volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere Set.univ) *
          ENNReal.ofReal (sb ^ (-(m : ℝ))) *
          ∫⁻ r in Ioi R, ENNReal.ofReal (Real.sinh (sb * r) ^ s) *
            ENNReal.ofReal (r ^ (0 : ℝ)) := by
      rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top hS.2.ne ENNReal.ofReal_ne_top)]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      have hr0 : 0 < r := hR.trans hr
      have hrad := cartanHadamardPolarDecomposition_radialWeight_of_hasConstantSectionalCurvature
        (I := I) hdim1 hb.le hK a hr0
      rw [hm, Nat.add_sub_cancel] at hrad
      rw [hrad, TauCeti.Manifold.modelSine_of_neg (neg_lt_zero.mpr hb), neg_neg]
      simp only [Real.rpow_zero, ENNReal.ofReal_one, mul_one]
      have hsinh_pos : 0 < Real.sinh (sb * r) := sinh_pos_of_pos (mul_pos hsb hr0)
      rw [← mul_assoc, mul_comm (ENNReal.ofReal (Real.sinh (sb * r) ^ (-β * q))), mul_assoc,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hsinh_pos.le _), mul_assoc,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hsb.le _)]
      congr 2; change Real.sinh (sb * r) ^ (-β * q) * (Real.sinh (sb * r) / sb) ^ m = _
      rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_natCast sb, div_eq_mul_inv,
        ← Real.rpow_neg hsb.le]; dsimp [s]; rw [Real.rpow_add hsinh_pos]; ring
    rw [hcongr]
    have hsub := TauCeti.setLIntegral_comp_mul_left_mul_rpow
      (fun t : ℝ ↦ ENNReal.ofReal (Real.sinh t ^ s)) hsb (S := Ioi (sb * R)) (T := Ioi R)
      measurableSet_Ioi (fun r ↦ by
        simp only [mem_Ioi]; exact ⟨fun hr ↦ mul_lt_mul_of_pos_left hr hsb,
          fun hr ↦ lt_of_mul_lt_mul_left hr hsb.le⟩) (fun r hr ↦ (hR.trans hr).le) 0
    simp only [zero_add, Real.rpow_zero, ENNReal.ofReal_one, mul_one] at hsub ⊢
    rw [hsub, ← show s = -β * q + ((m + 1 : ℕ) - 1 : ℝ) by dsimp [s]; push_cast; ring]
    change _ = _ * _ * sinhTail s (sb * R); unfold sinhTail
    have hpow_mul : ENNReal.ofReal (sb ^ (-(m : ℝ))) * ENNReal.ofReal (sb ^ (-1 : ℝ)) =
        ENNReal.ofReal (sb ^ (-((m + 1 : ℕ) : ℝ))) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hsb.le _), ← Real.rpow_add hsb]
      congr 2; push_cast; ring
    rw [← mul_assoc, mul_assoc (volume.toSphere univ), hpow_mul, mul_comm (volume.toSphere univ)]
  have hV : ∀ R : ℝ, 0 < R →
      essSup (fun y : M ↦ (ENNReal.ofReal (Real.sinh (sb * dist y a) ^ α))⁻¹)
        ((TauCeti.riemannianVolume I M).restrict {y | dist y a ≤ R}) =
      essSup (fun t : ℝ ↦ (ENNReal.ofReal (Real.sinh t ^ α))⁻¹)
        (volume.restrict (Ioo 0 (sb * R))) := fun R hR ↦ by
    rw [P.essSup_radial_eq_ball hm_v R (hWpos R)]
    exact essSup_Ioo_comp_mul_left hsb hR
      (ENNReal.measurable_ofReal.comp (Real.continuous_sinh.measurable.pow_const _)).inv
  rw [radialHardyEndpointConst_def, hypHardyConst_eq_sphere_mul m
    (TauCeti.WithMetric.toWithMetric (TauCeti.Mostow.hypMetric m) 0) hq]
  unfold hyperbolicEndpointConst1D
  let eR : Ioi (0 : ℝ) ≃ Ioi (0 : ℝ) :=
    { toFun := fun R ↦ ⟨sb * R.1, mul_pos hsb R.2⟩,
      invFun := fun T ↦ ⟨sb⁻¹ * T.1, mul_pos (inv_pos.mpr hsb) T.2⟩,
      left_inv := fun R ↦ Subtype.ext (inv_mul_cancel_left₀ hsb.ne' R.1),
      right_inv := fun T ↦ Subtype.ext (mul_inv_cancel_left₀ hsb.ne' T.1) }
  conv_rhs => rw [← eR.iSup_comp]
  rw [← mul_assoc, ENNReal.mul_iSup]; simp only [eR, Equiv.coe_fn_mk]
  refine iSup_congr fun R ↦ ?_
  rw [hU R.1 R.2, hV R.1 R.2, ENNReal.mul_rpow_of_nonneg _ _ hqinv.le,
    ENNReal.mul_rpow_of_nonneg _ _ hqinv.le, ← hscale_const, mul_assoc]

/-- **Section 3.2(c) (`b > 0`): Negatively Curved Cartan--Hadamard Hardy Theorem**:
on any Cartan--Hadamard manifold $(M, g)$ of dimension $n = \mathrm{finrank}_{\mathbb{R}} E \ge 1$
with constant sectional curvature $-b$ ($b > 0$), the weighted $p = 1$, $1 \le q < \infty$ radial
Hardy inequality with $u_b(x) = (\sinh(\sqrt{b}\,|x|_a))^{-\beta q}$ and
$v_b(x) = (\sinh(\sqrt{b}\,|x|_a))^\alpha$ holds with a finite constant if and only if
`HyperbolicHardyCond n q α β` holds, with sharp least constant
$C = b^{-n/(2q)} A_{\mathbb{H}^n, q, \alpha, \beta}$. -/
theorem negCurvCartanHadamard_hardy_iff_and_best_const (hdim : 1 ≤ Module.finrank ℝ E)
    {b : ℝ} (hb : 0 < b)
    (hK : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) (-b))
    (a : M) {q : ℝ} (hq : 1 ≤ q) (α β : ℝ) :
    let μ := TauCeti.riemannianVolume I M
    let C_best := ENNReal.ofReal (b ^ (-((Module.finrank ℝ E : ℝ) / (2 * q)))) *
      hypHardyConst (Module.finrank ℝ E - 1)
        (TauCeti.WithMetric.toWithMetric
          (TauCeti.Mostow.hypMetric (Module.finrank ℝ E - 1)) 0) q α β
    ((∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : M → ℂ, Measurable f →
        (∫⁻ x, (∫⁻ z in {z | dist z a ≤ dist x a}, ‖f z‖ₑ ∂μ) ^ q *
          ENNReal.ofReal (Real.sinh (Real.sqrt b * dist x a) ^ (-β * q)) ∂μ) ^ (1 / q) ≤
          C * ∫⁻ x, ‖f x‖ₑ *
            ENNReal.ofReal (Real.sinh (Real.sqrt b * dist x a) ^ α) ∂μ) ↔
      HyperbolicHardyCond (Module.finrank ℝ E) q α β) ∧
    (HyperbolicHardyCond (Module.finrank ℝ E) q α β →
      IsLeast {C : ℝ≥0∞ | ∀ f : M → ℂ, Measurable f →
        (∫⁻ x, (∫⁻ z in {z | dist z a ≤ dist x a}, ‖f z‖ₑ ∂μ) ^ q *
          ENNReal.ofReal (Real.sinh (Real.sqrt b * dist x a) ^ (-β * q)) ∂μ) ^ (1 / q) ≤
          C * ∫⁻ x, ‖f x‖ₑ *
            ENNReal.ofReal (Real.sinh (Real.sqrt b * dist x a) ^ α) ∂μ}
        C_best) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Module.finrank ℝ E ≠ 0)
  rw [Nat.succ_eq_add_one] at hm
  have hb_pos : 0 < ENNReal.ofReal (b ^ (-((Module.finrank ℝ E : ℝ) / (2 * q)))) :=
    ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hb _)
  refine complex_radialHardy_iff_and_best_const_of_endpointConst hdim a hq
    (Real.continuous_sinh.comp (Continuous.const_mul continuous_id' (Real.sqrt b)))
    (fun _ hx ↦ sinh_pos_of_pos (mul_pos (Real.sqrt_pos.mpr hb) hx)) α β
    (negCurvCartanHadamard_hardyEndpointConst_eq hdim hb hK a hq0 α β) ?_
  rw [ENNReal.mul_lt_top_iff]; refine ⟨?_, fun hcond ↦ ?_⟩
  · rintro (⟨_, h2⟩ | h0 | h0)
    · rw [hm] at ⊢; rw [hm, Nat.add_sub_cancel] at h2
      exact (hypHardyConst_lt_top_iff m _ hq α β).mp h2
    · exact absurd h0 hb_pos.ne'
    · rw [hm, Nat.add_sub_cancel] at h0; exact absurd h0 (hypHardyConst_pos m _ hq0 α β).ne'
  · rw [hm] at hcond ⊢
    exact Or.inl ⟨ENNReal.ofReal_lt_top, (hypHardyConst_lt_top_iff m _ hq α β).mpr hcond⟩

end GeneralManifold

/-- **Concrete Flat Instantiation (`b = 0`)**: sharp power-weight $p = 1$ radial Hardy theorem on
`EuclideanSpace ℝ (Fin (d + 1))` (dimension $n = d + 1 \ge 1$). -/
theorem euclideanSpace_power_hardy_iff_and_best_const (d : ℕ)
    (a : EuclideanSpace ℝ (Fin (d + 1))) {q : ℝ} (hq : 1 ≤ q) (α β : ℝ) :
    let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (d + 1)))
        (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
        (IB := 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)))) (n := ∞)
    let μ := TauCeti.riemannianVolume 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)))
      (EuclideanSpace ℝ (Fin (d + 1)))
    let C_best :=
      ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere Set.univ) ^ (1 / q) *
        ENNReal.ofReal (|β * q - ((d + 1 : ℕ) : ℝ)| ^ (-(1 / q)))
    ((∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : EuclideanSpace ℝ (Fin (d + 1)) → ℂ, Measurable f →
        (∫⁻ x, (∫⁻ z in {z | dist z a ≤ dist x a}, ‖f z‖ₑ ∂μ) ^ q *
          ENNReal.ofReal (dist x a ^ (-β * q)) ∂μ) ^ (1 / q) ≤
          C * ∫⁻ x, ‖f x‖ₑ * ENNReal.ofReal (dist x a ^ α) ∂μ) ↔
      FlatCartanHadamardHardyCond (d + 1) q α β) ∧
    (FlatCartanHadamardHardyCond (d + 1) q α β →
      IsLeast {C : ℝ≥0∞ | ∀ f : EuclideanSpace ℝ (Fin (d + 1)) → ℂ, Measurable f →
        (∫⁻ x, (∫⁻ z in {z | dist z a ≤ dist x a}, ‖f z‖ₑ ∂μ) ^ q *
          ENNReal.ofReal (dist x a ^ (-β * q)) ∂μ) ^ (1 / q) ≤
          C * ∫⁻ x, ‖f x‖ₑ * ENNReal.ofReal (dist x a ^ α) ∂μ}
        C_best) := by
  intro _
  obtain ⟨_, hK, _⟩ := TauCeti.Manifold.euclideanSpace_cartanHadamard_witness d
  have hdim : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) := by
    rw [finrank_euclideanSpace_fin]; omega
  have hres := flatCartanHadamard_hardy_iff_and_best_const
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)))) hdim hK a (q := q) hq α β
  rwa [finrank_euclideanSpace_fin] at hres

/-- **Concrete Negatively Curved Instantiation (`b > 0`)**: sharp $p = 1$ radial Hardy theorem on
`TauCeti.WithMetric (TauCeti.hyperbolicModelMetric d (neg_lt_zero.mpr hb))` ($n = d + 1 \ge 1$). -/
theorem hyperbolicModel_hardy_iff_and_best_const (d : ℕ) {b : ℝ} (hb : 0 < b) :
    let F := WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)
    let gH := TauCeti.hyperbolicModelMetric d (neg_lt_zero.mpr hb)
    let N := TauCeti.WithMetric gH
    let _ : MetricSpace N :=
      let _ : T3Space N := (TauCeti.WithMetric.homeomorph gH).isEmbedding.t3Space
      let _ : PreconnectedSpace N :=
        DenseRange.preconnectedSpace (TauCeti.WithMetric.homeomorph gH).symm.surjective.denseRange
          (TauCeti.WithMetric.homeomorph gH).symm.continuous
      TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, F) N
    let _ : IsContinuousRiemannianBundle F (fun x : N ↦ TangentSpace 𝓘(ℝ, F) x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, F)) (n := ∞)
    let _ : TauCeti.Manifold.IsCartanHadamard 𝓘(ℝ, F) N :=
      (TauCeti.Manifold.isCartanHadamard_hyperbolicModel d hb).2.1
    let _ : LindelofSpace N := lindelofSpace_of_isCartanHadamard (I := 𝓘(ℝ, F)) (M := N)
    ∀ (a : N) {q : ℝ}, 1 ≤ q → ∀ (α β : ℝ),
      let μ := TauCeti.riemannianVolume 𝓘(ℝ, F) N
      let C_best := ENNReal.ofReal (b ^ (-(((d + 1 : ℕ) : ℝ) / (2 * q)))) *
        hypHardyConst d (TauCeti.WithMetric.toWithMetric (TauCeti.Mostow.hypMetric d) 0) q α β
      ((∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : N → ℂ, Measurable f →
          (∫⁻ x, (∫⁻ z in {z | dist z a ≤ dist x a}, ‖f z‖ₑ ∂μ) ^ q *
            ENNReal.ofReal (Real.sinh (Real.sqrt b * dist x a) ^ (-β * q)) ∂μ) ^ (1 / q) ≤
            C * ∫⁻ x, ‖f x‖ₑ *
              ENNReal.ofReal (Real.sinh (Real.sqrt b * dist x a) ^ α) ∂μ) ↔
        HyperbolicHardyCond (d + 1) q α β) ∧
      (HyperbolicHardyCond (d + 1) q α β →
        IsLeast {C : ℝ≥0∞ | ∀ f : N → ℂ, Measurable f →
          (∫⁻ x, (∫⁻ z in {z | dist z a ≤ dist x a}, ‖f z‖ₑ ∂μ) ^ q *
            ENNReal.ofReal (Real.sinh (Real.sqrt b * dist x a) ^ (-β * q)) ∂μ) ^ (1 / q) ≤
            C * ∫⁻ x, ‖f x‖ₑ *
              ENNReal.ofReal (Real.sinh (Real.sqrt b * dist x a) ^ α) ∂μ}
          C_best) := by
  intro F gH N _ _ _ _ a q hq α β
  obtain ⟨hdimF, _, hK, _⟩ := TauCeti.Manifold.isCartanHadamard_hyperbolicModel d hb
  have hdim : 1 ≤ Module.finrank ℝ F := hdimF ▸ by omega
  have hres := negCurvCartanHadamard_hardy_iff_and_best_const
    (I := 𝓘(ℝ, F)) hdim hb hK a (q := q) hq α β
  rw [hdimF, Nat.add_sub_cancel] at hres; exact hres

end ConstantCurvatureCartanHadamard

end Papers.arxiv_2212_07236
