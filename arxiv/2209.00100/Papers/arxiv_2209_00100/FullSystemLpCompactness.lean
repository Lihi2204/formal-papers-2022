module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre-Emmanuel Jabin and Benoît Perthame,
   "Collective motion driven by nutrient consumption", arXiv:2209.00100 (staged 2022-08-31),
   https://arxiv.org/abs/2209.00100. Original paper copyright (c) 2022 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_00100.BoxL1Compactness
public import Papers.arxiv_2209_00100.FullSystemCompactness

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.UniformSpace.Ascoli

/-!
# Strong $L^p_{\mathrm{loc}}$ Precompactness of the Nutrient Field

Formalization of the strong $L^p_{\mathrm{loc}}((0, \infty) \times \mathbb{R})$ compactness
conclusion of Lemma 5 from Jabin and Perthame (`arXiv:2209.00100`,
Section 3, lines 463--491): combining the uniform space-time $L^1$-translation bounds on
$\Phi(x, w_\varepsilon(t, x))$ from `FullSystemCompactness` with the Fr\'echet--Kolmogorov
box precompactness criterion (`exists_subseq_tendsto_L1_box`), the cubic coercivity of
$\Phi(x, \cdot)$ (`abs_sub_cube_le_abs_phiAux_sub`), and a Cantor diagonal extraction yields a
global subsequence $(w_{\varepsilon_{\varphi(n)}}, v_{\varepsilon_{\varphi(n)}})$ converging
strongly in $L^p((0, T) \times (-R, R))$ for every $T > 0$, $R > 0$, and $1 \le p < \infty$.

## Main declarations

- `exists_subseq_tendsto_L1_fullLogV`: strong $L^p_{\mathrm{loc}}((0, \infty) \times \mathbb{R})$
  precompactness of $w_{\varepsilon_n} = \ln v_{\varepsilon_n}$ and $v_{\varepsilon_n}$ for all
  $1 \le p < \infty$ given a smooth Hopf--Cole sequence and $L^1_{\mathrm{loc}}$ limit of
  $v_{\varepsilon_n}^0$.
- `exists_subseq_tendsto_L1_fullLogV_of_isDiffSol`: unconditional strong
  $L^p_{\mathrm{loc}}((0, \infty) \times \mathbb{R})$ precompactness of $w_{\varepsilon_n}$ and
  $v_{\varepsilon_n}$ from `IsDiffSol` and `IsFullInitAssump` alone, extracting the locally
  uniform initial nutrient limit $v_{\mathrm{lim}}^0$ via Arzel\`a--Ascoli.

## Source correspondence

Reference: `NutrientConsume_dim1_29_8.tex` (`arXiv:2209.00100`),
Section 3 (`\label{sec:full}`, lines 463--491).

- `\label{lm:vepscompact}` — `exists_subseq_tendsto_L1_fullLogV`,
  `exists_subseq_tendsto_L1_fullLogV_of_isDiffSol`.

## Formalization notes

None.
-/

public section


namespace Papers.arxiv_2209_00100

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Interval NNReal Topology

noncomputable section

private lemma measurable_phiAux_comp {μ : ℝ} {g : ℝ → ℝ} {w : ℝ × ℝ → ℝ}
    (hg : Measurable g) (hw : Measurable w) :
    Measurable (fun p : ℝ × ℝ ↦ phiAux μ g p.2 (w p)) := by
  let F : (ℝ × ℝ) × ℝ → ℝ := fun q ↦
    if 0 ≤ w q.1 then
      if 0 < q.2 ∧ q.2 ≤ w q.1 then |entropyQTilde μ (g q.1.2) - entropyQTilde μ q.2| else 0
    else
      if w q.1 < q.2 ∧ q.2 ≤ 0 then -|entropyQTilde μ (g q.1.2) - entropyQTilde μ q.2| else 0
  have hbase_meas : Measurable (fun q : (ℝ × ℝ) × ℝ ↦
      |entropyQTilde μ (g q.1.2) - entropyQTilde μ q.2|) :=
    continuous_abs.measurable.comp
      (((continuous_entropyQTilde μ).measurable.comp
        (hg.comp (measurable_snd.comp measurable_fst))).sub
        ((continuous_entropyQTilde μ).measurable.comp measurable_snd))
  have hF_meas : Measurable F := by
    dsimp only [F]
    refine Measurable.ite (measurableSet_le measurable_const (hw.comp measurable_fst)) ?_ ?_
    · exact Measurable.ite
        ((measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_le measurable_snd (hw.comp measurable_fst)))
        hbase_meas measurable_const
    · exact Measurable.ite
        ((measurableSet_lt (hw.comp measurable_fst) measurable_snd).inter
          (measurableSet_le measurable_snd measurable_const))
        hbase_meas.neg measurable_const
  have hint_meas : Measurable (fun p : ℝ × ℝ ↦ ∫ t : ℝ, F (p, t)) :=
    hF_meas.stronglyMeasurable.integral_prod_right'.measurable
  have heq : (fun p : ℝ × ℝ ↦ ∫ t : ℝ, F (p, t)) =
      fun p : ℝ × ℝ ↦ phiAux μ g p.2 (w p) := by
    ext p
    rw [phiAux_def]
    by_cases hwp : 0 ≤ w p
    · have hF_p : (fun t : ℝ ↦ F (p, t)) =
          Set.indicator (Set.Ioc 0 (w p))
            (fun t ↦ |entropyQTilde μ (g p.2) - entropyQTilde μ t|) := by
        ext t
        simp only [F, hwp, ↓reduceIte, Set.indicator_apply, Set.mem_Ioc]
      rw [hF_p, integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le hwp]
    · have hwp_lt : w p < 0 := lt_of_not_ge hwp
      have hF_p : (fun t : ℝ ↦ F (p, t)) =
          Set.indicator (Set.Ioc (w p) 0)
            (fun t ↦ -|entropyQTilde μ (g p.2) - entropyQTilde μ t|) := by
        ext t
        simp only [F, hwp, ↓reduceIte, Set.indicator_apply, Set.mem_Ioc]
      rw [hF_p, integral_indicator measurableSet_Ioc, integral_neg,
        intervalIntegral.integral_of_ge hwp_lt.le]
  rwa [← heq]

private lemma abs_le_add_cube_div_sq {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) :
    a ≤ δ + a ^ 3 / δ ^ 2 := by
  rcases le_or_gt a δ with hle | hgt
  · linarith [show 0 ≤ a ^ 3 / δ ^ 2 by positivity]
  · have h1 : a * δ ^ 2 ≤ a ^ 3 := by
      calc a * δ ^ 2 ≤ a * a ^ 2 :=
            mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hgt.le) ha
        _ = a ^ 3 := by ring
    have h2 : a ≤ a ^ 3 / δ ^ 2 := (le_div_iff₀ (sq_pos_of_pos hδ)).mpr h1
    linarith

private lemma rpow_le_rpow_sub_one_mul {a B p : ℝ} (ha : 0 ≤ a) (haB : a ≤ B) (hp : 1 ≤ p) :
    a ^ p ≤ B ^ (p - 1) * a := by
  have hB : 0 ≤ B := ha.trans haB
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hp_ne : p ≠ 0 := by linarith
    rw [Real.zero_rpow hp_ne, mul_zero]
  · have hsplit : a ^ p = a ^ (p - 1) * a := by
      calc a ^ p = a ^ ((p - 1) + 1) := by ring_nf
        _ = a ^ (p - 1) * a ^ (1 : ℝ) := Real.rpow_add ha_pos (p - 1) 1
        _ = a ^ (p - 1) * a := by rw [Real.rpow_one]
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow ha haB (sub_nonneg.mpr hp)) ha

private lemma exp_sub_exp_abs_le {M x y : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M) :
    |Real.exp x - Real.exp y| ≤ Real.exp M * |x - y| := by
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (C := Real.exp M)
    (fun z _ ↦ (Real.hasDerivAt_exp z).differentiableAt)
    (fun z hz ↦ by
      rw [Real.norm_eq_abs, (Real.hasDerivAt_exp z).deriv, abs_of_pos (Real.exp_pos z)]
      have hz_le : z ≤ M := by
        rw [segment_eq_image] at hz
        obtain ⟨θ, hθ, rfl⟩ := hz
        simp only [smul_eq_mul]
        nlinarith [hθ.1, hθ.2, (abs_le.mp hx).2, (abs_le.mp hy).2]
      exact Real.exp_le_exp.mpr hz_le)
    (convex_segment x y) (right_mem_segment ℝ x y) (left_mem_segment ℝ x y)
  simpa [Real.norm_eq_abs] using hmvt

/-- Strong $L^p_{\mathrm{loc}}((0, \infty) \times \mathbb{R})$ precompactness of $w_{\varepsilon_n}$
and $v_{\varepsilon_n}$ for all $1 \le p < \infty$ (`\label{lm:vepscompact}`, Lemma 5). -/
theorem exists_subseq_tendsto_L1_fullLogV {μ C₀ : ℝ}
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n ∧ ε n ≤ 1)
    {u₀ v₀ : ℕ → ℝ → ℝ} {u v : ℕ → ℝ → ℝ → ℝ}
    (hsol : ∀ n, IsSmoothHopfColeSol (ε n) μ (u₀ n) (v₀ n) (u n) (v n))
    (hAssump : ∀ n, IsFullInitAssump (ε n) μ C₀ (u₀ n) (v₀ n))
    {v₀_lim : ℝ → ℝ} (hv₀_lim_meas : Measurable v₀_lim)
    (hv₀_lim_bd : ∀ x, Real.exp (-C₀) ≤ v₀_lim x ∧ v₀_lim x ≤ Real.exp C₀)
    (hv₀_lim_conv : ∀ R > 0, Tendsto (fun n ↦ ∫ x in (-R)..R, |v₀ n x - v₀_lim x|) atTop (𝓝 0)) :
    let B₀ : ℝ := Real.exp C₀ + μ * C₀ + 2 * C₀
    let M₁ : ℝ := max C₀ ((B₀ + 1) / μ)
    ∃ (φ : ℕ → ℕ) (w_lim v_lim : ℝ → ℝ → ℝ),
      StrictMono φ ∧
      Measurable (Function.uncurry w_lim) ∧
      Measurable (Function.uncurry v_lim) ∧
      (∀ t x, -M₁ ≤ w_lim t x ∧ w_lim t x ≤ M₁) ∧
      (∀ t x, v_lim t x = Real.exp (w_lim t x)) ∧
      (∀ T > 0, ∀ R > 0, ∀ p : ℝ, 1 ≤ p →
        Tendsto (fun n ↦ ∫ t in (0 : ℝ)..T, ∫ x in (-R)..R,
          |fullLogV (v (φ n)) t x - w_lim t x| ^ p) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ ∫ t in (0 : ℝ)..T, ∫ x in (-R)..R,
          |v (φ n) t x - v_lim t x| ^ p) atTop (𝓝 0)) := by
  intro B₀ M₁
  have hμ : 0 < μ := (hAssump 0).2.1
  have hC₀ : 0 < C₀ := (hAssump 0).2.2.1
  have hM₁_nn : 0 ≤ M₁ := hC₀.le.trans (le_max_left _ _)
  let M_Φ : ℝ := M₁ * (Real.exp C₀ + μ * C₀ + Real.exp M₁ + μ * M₁)
  have hM_Φ_nn : 0 ≤ M_Φ := by dsimp only [M_Φ]; positivity
  let w₀_lim : ℝ → ℝ := fun x ↦ Real.log (v₀_lim x)
  have hw₀_lim_meas : Measurable w₀_lim := hv₀_lim_meas.log
  have hw₀_lim_bd : ∀ x, |w₀_lim x| ≤ C₀ := fun x ↦ by
    have hv_pos : 0 < v₀_lim x := (Real.exp_pos _).trans_le (hv₀_lim_bd x).1
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · rw [← Real.log_exp (-C₀)]
      exact Real.log_le_log (Real.exp_pos _) (hv₀_lim_bd x).1
    · rw [← Real.log_exp C₀]
      exact Real.log_le_log hv_pos (hv₀_lim_bd x).2
  have hw_bd : ∀ n, ∀ t ≥ 0, ∀ x, |fullLogV (v n) t x| ≤ M₁ := fun n t ht x ↦ by
    have hlo := ((hsol n).1.fullLogV_lower_bound (hε n).2 (hAssump n) t ht x).1
    have hhi := ((hsol n).1.1.fullLogV_le_branchPosOf (hε n).1 hμ
      (fun z ↦ ((hAssump n).2.2.2.2.2.1 z).1.le)
      (hAssump n).2.2.2.2.2.2.2.2.1 ht x).1
    have hw₀_le : Real.log (v₀ n x) ≤ C₀ := by
      have habs : |Real.log (v₀ n x)| ≤ C₀ := by
        linarith [(hAssump n).2.2.2.2.2.2.2.2.2.2.2.2.2 x,
          abs_nonneg (deriv (fun y ↦ Real.log (v₀ n y)) x)]
      exact (abs_le.mp habs).2
    have h2 : (B₀ + 1) / μ ≤ M₁ := le_max_right _ _
    dsimp only [B₀] at h2
    rw [abs_le]
    refine ⟨by linarith, ?_⟩
    dsimp only [M₁]
    linarith [hhi, hw₀_le, le_max_left C₀ ((B₀ + 1) / μ)]
  have hbox_k : ∀ k : ℕ, ∀ σ : ℕ → ℕ, StrictMono σ → ∃ (w_k : ℝ × ℝ → ℝ),
      Measurable w_k ∧
      (∀ p : ℝ × ℝ, -M₁ ≤ w_k p ∧ w_k p ≤ M₁) ∧
      ∃ θ : ℕ → ℕ, StrictMono θ ∧
        Tendsto (fun n ↦ ∫ p in Ioc (0 : ℝ) (k + 1) ×ˢ Ioc (-(k + 1 : ℝ)) (k + 1),
          |fullLogV (v (σ (θ n))) p.1 p.2 - w_k p|) atTop (𝓝 0) := fun k σ hσ ↦ by
    let T_k : ℝ := (k : ℝ) + 1
    let R_k : ℝ := (k : ℝ) + 1
    have hT_k : 0 < T_k := by positivity
    have hR_k : 0 < R_k := by positivity
    let B_k : Set (ℝ × ℝ) := Ioc 0 T_k ×ˢ Ioc (-R_k) R_k
    have hB_k_meas : MeasurableSet B_k := measurableSet_Ioc.prod measurableSet_Ioc
    have hB_k_sub_Icc : B_k ⊆ Icc 0 T_k ×ˢ Icc (-R_k) R_k :=
      prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
    have hB_k_vol : volume.real B_k = T_k * (2 * R_k) := by
      rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod,
        Real.volume_Ioc, Real.volume_Ioc, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
      ring
    let Φ_n : ℕ → ℝ → ℝ → ℝ := fun n t x ↦
      phiAux μ (fun y ↦ Real.log (v₀ (σ n) y)) x (fullLogV (v (σ n)) t x)
    have hΦ_cont : ∀ n, ContinuousOn (Function.uncurry (Φ_n n)) (Ici 0 ×ˢ univ) :=
      fun n ↦ (hsol (σ n)).continuousOn_phiAux_fullLogV (hAssump (σ n))
    have hΦ_bd : ∀ n, ∀ t ∈ Icc (0 : ℝ) T_k, ∀ x ∈ Icc (-R_k) R_k, |Φ_n n t x| ≤ M_Φ :=
      fun n t ht x _ ↦ by
        dsimp only [Φ_n]
        have h0 : phiAux μ (fun y ↦ Real.log (v₀ (σ n) y)) x 0 = 0 := by simp [phiAux_def]
        have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
          (C := Real.exp C₀ + μ * C₀ + Real.exp M₁ + μ * M₁)
          (fun z _ ↦ (hasDerivAt_phiAux μ (fun y ↦ Real.log (v₀ (σ n) y)) x z).differentiableAt)
          (fun z hz ↦ by
            rw [Real.norm_eq_abs, (hasDerivAt_phiAux μ (fun y ↦ Real.log (v₀ (σ n) y)) x z).deriv]
            have hz_le : |z| ≤ M₁ := by
              rw [segment_eq_image] at hz
              obtain ⟨θ', hθ', rfl⟩ := hz
              simp only [smul_eq_mul]
              have hw := abs_le.mp (hw_bd (σ n) t ht.1 x)
              exact abs_le.mpr
                ⟨by nlinarith [hθ'.1, hθ'.2, hw.1, hM₁_nn],
                 by nlinarith [hθ'.1, hθ'.2, hw.2, hM₁_nn]⟩
            have hw₀_a : |Real.log (v₀ (σ n) x)| ≤ C₀ := by
              linarith [(hAssump (σ n)).2.2.2.2.2.2.2.2.2.2.2.2.2 x,
                abs_nonneg (deriv (fun y ↦ Real.log (v₀ (σ n) y)) x)]
            have hQw₀ : |entropyQTilde μ (Real.log (v₀ (σ n) x))| ≤ Real.exp C₀ + μ * C₀ := by
              rw [entropyQTilde_def]
              calc |Real.exp (Real.log (v₀ (σ n) x)) - μ * Real.log (v₀ (σ n) x)|
                  ≤ |Real.exp (Real.log (v₀ (σ n) x))| + |μ * Real.log (v₀ (σ n) x)| := abs_sub _ _
                _ ≤ Real.exp C₀ + μ * C₀ := by
                    rw [abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos hμ]
                    exact add_le_add (Real.exp_le_exp.mpr (abs_le.mp hw₀_a).2)
                      (mul_le_mul_of_nonneg_left hw₀_a hμ.le)
            have hQz : |entropyQTilde μ z| ≤ Real.exp M₁ + μ * M₁ := by
              rw [entropyQTilde_def]
              calc |Real.exp z - μ * z|
                  ≤ |Real.exp z| + |μ * z| := abs_sub _ _
                _ ≤ Real.exp M₁ + μ * M₁ := by
                    rw [abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos hμ]
                    exact add_le_add (Real.exp_le_exp.mpr (abs_le.mp hz_le).2)
                      (mul_le_mul_of_nonneg_left hz_le hμ.le)
            linarith [abs_sub (entropyQTilde μ (Real.log (v₀ (σ n) x))) (entropyQTilde μ z),
              abs_abs (entropyQTilde μ (Real.log (v₀ (σ n) x)) - entropyQTilde μ z)])
          (convex_segment (0 : ℝ) (fullLogV (v (σ n)) t x))
          (left_mem_segment ℝ (0 : ℝ) _) (right_mem_segment ℝ _ (fullLogV (v (σ n)) t x))
        rw [Real.norm_eq_abs, Real.norm_eq_abs, h0, sub_zero, sub_zero] at hmvt
        have hmul := mul_le_mul_of_nonneg_left (hw_bd (σ n) t ht.1 x)
          (by positivity : 0 ≤ Real.exp C₀ + μ * C₀ + Real.exp M₁ + μ * M₁)
        dsimp only [M_Φ]
        linarith
    have hΦ_tr_t : ∀ η > 0, ∃ δ₁ > 0, ∀ n, ∀ τ ∈ Icc (0 : ℝ) δ₁,
        (∫ t in (0 : ℝ)..T_k, ∫ x in (-R_k)..R_k, |Φ_n n (t + τ) x - Φ_n n t x|) ≤ η := by
      intro η hη
      let C_t : ℝ := 4 * R_k * M_Φ + 1
      have hCt_pos : 0 < C_t := by dsimp only [C_t]; positivity
      refine ⟨min 1 (η / C_t), lt_min zero_lt_one (div_pos hη hCt_pos), fun n τ hτ ↦ ?_⟩
      have hbound := (hsol (σ n)).integral_abs_phiAux_shift_t_le (hε (σ n)).2
        (hAssump (σ n)) hT_k hR_k ⟨hτ.1, hτ.2.trans (min_le_left _ _)⟩
      have hmul : C_t * τ ≤ C_t * (η / C_t) :=
        mul_le_mul_of_nonneg_left (hτ.2.trans (min_le_right _ _)) hCt_pos.le
      have hsimp : C_t * (η / C_t) = η := mul_div_cancel₀ η hCt_pos.ne'
      dsimp only [Φ_n, C_t] at hbound hmul hsimp ⊢
      linarith
    have hΦ_tr_x : ∀ η > 0, ∃ δ₂ > 0, ∀ n, ∀ h_s : ℝ, |h_s| ≤ δ₂ →
        (∫ t in (0 : ℝ)..T_k, ∫ x in (-R_k)..R_k, |Φ_n n t (x + h_s) - Φ_n n t x|) ≤ η := by
      intro η hη
      let R₁_k : ℝ := R_k + 1
      let L_φ : ℝ := Real.sqrt (C₀ + C₀ ^ 2 + Real.exp C₀ + μ)
      let B_T_unif : ℝ := C₀ + max C₀ ((Real.exp C₀ + μ * C₀ + 2 * C₀ + 1) / μ)
      let C_grad : ℝ := C₀ + L_φ * B_T_unif
      let C_x : ℝ := M₁ * (Real.exp C₀ + μ) * C₀
      let CR : ℝ := entropyNegExplicitBound μ C₀ (2 * R₁_k)
      let K_ent : ℝ := 12 * R₁_k * B_T_unif + T_k * (60 * (C₀ + M₁) / R₁_k) + 6 * T_k * CR + 1
      let C_bv : ℝ := 2 * R₁_k * T_k * C_x + C_grad * K_ent + 1
      have hCbv_pos : 0 < C_bv := by
        have hCR_pos : 0 < CR := entropyNegExplicitBound_pos hμ hC₀ (by positivity)
        dsimp only [C_bv, C_x, C_grad, K_ent, B_T_unif, L_φ, R₁_k]; positivity
      refine ⟨min 1 (η / C_bv), lt_min zero_lt_one (div_pos hη hCbv_pos), fun n h_s hh ↦ ?_⟩
      have hbound := (hsol (σ n)).integral_abs_phiAux_shift_x_le (hε (σ n)).2
        (hAssump (σ n)) hT_k hR_k (hh.trans (min_le_left _ _))
      have hmul : C_bv * |h_s| ≤ C_bv * (η / C_bv) :=
        mul_le_mul_of_nonneg_left (hh.trans (min_le_right _ _)) hCbv_pos.le
      have hsimp : C_bv * (η / C_bv) = η := mul_div_cancel₀ η hCbv_pos.ne'
      dsimp only [Φ_n, C_bv, C_x, C_grad, K_ent, CR, B_T_unif, L_φ, R₁_k] at hbound hmul hsimp ⊢
      linarith
    obtain ⟨Φ_lim, hΦ_lim_int, θ, hθ_mono, hΦ_lim_conv⟩ :=
      exists_subseq_tendsto_L1_box hT_k hR_k hM_Φ_nn Φ_n hΦ_cont hΦ_bd hΦ_tr_t hΦ_tr_x
    let w_cl : ℕ → ℝ × ℝ → ℝ := fun m p ↦ fullLogV (v (σ m)) (max p.1 0) p.2
    have hw_cl_cont : ∀ m, Continuous (w_cl m) := fun m ↦
      ((hsol (σ m)).1.1.continuousOn_v.comp_continuous
        ((continuous_fst.max continuous_const).prodMk continuous_snd)
        fun p ↦ ⟨le_max_right _ _, mem_univ _⟩).log fun p ↦
          ((hsol (σ m)).1.1.v_pos (hAssump (σ m)).2.2.2.2.2.2.2.2.1 (max p.1 0)
            (le_max_right _ _) p.2).ne'
    have hw_cl_eq : ∀ m, ∀ p ∈ B_k, w_cl m p = fullLogV (v (σ m)) p.1 p.2 := fun m p hp ↦ by
      dsimp only [w_cl]
      rw [max_eq_left hp.1.1.le]
    let Ψ_n : ℕ → ℝ × ℝ → ℝ := fun m p ↦ phiAux μ w₀_lim p.2 (w_cl m p)
    have hΨ_meas : ∀ m, Measurable (Ψ_n m) := fun m ↦
      measurable_phiAux_comp hw₀_lim_meas (hw_cl_cont m).measurable
    have hΨ_bd_all : ∀ m p, |Ψ_n m p| ≤ M_Φ := fun m p ↦ by
      dsimp only [Ψ_n]
      have h0 : phiAux μ w₀_lim p.2 0 = 0 := by simp [phiAux_def]
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
        (C := Real.exp C₀ + μ * C₀ + Real.exp M₁ + μ * M₁)
        (fun z _ ↦ (hasDerivAt_phiAux μ w₀_lim p.2 z).differentiableAt)
        (fun z hz ↦ by
          rw [Real.norm_eq_abs, (hasDerivAt_phiAux μ w₀_lim p.2 z).deriv]
          have hz_le : |z| ≤ M₁ := by
            rw [segment_eq_image] at hz
            obtain ⟨θ', hθ', rfl⟩ := hz
            simp only [smul_eq_mul]
            have hw := abs_le.mp (hw_bd (σ m) (max p.1 0) (le_max_right _ _) p.2)
            exact abs_le.mpr
              ⟨by nlinarith [hθ'.1, hθ'.2, hw.1, hM₁_nn],
               by nlinarith [hθ'.1, hθ'.2, hw.2, hM₁_nn]⟩
          have hw₀_a : |w₀_lim p.2| ≤ C₀ := hw₀_lim_bd p.2
          have hQw₀ : |entropyQTilde μ (w₀_lim p.2)| ≤ Real.exp C₀ + μ * C₀ := by
            rw [entropyQTilde_def]
            calc |Real.exp (w₀_lim p.2) - μ * w₀_lim p.2|
                ≤ |Real.exp (w₀_lim p.2)| + |μ * w₀_lim p.2| := abs_sub _ _
              _ ≤ Real.exp C₀ + μ * C₀ := by
                  rw [abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos hμ]
                  exact add_le_add (Real.exp_le_exp.mpr (abs_le.mp hw₀_a).2)
                    (mul_le_mul_of_nonneg_left hw₀_a hμ.le)
          have hQz : |entropyQTilde μ z| ≤ Real.exp M₁ + μ * M₁ := by
            rw [entropyQTilde_def]
            calc |Real.exp z - μ * z|
                ≤ |Real.exp z| + |μ * z| := abs_sub _ _
              _ ≤ Real.exp M₁ + μ * M₁ := by
                  rw [abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos hμ]
                  exact add_le_add (Real.exp_le_exp.mpr (abs_le.mp hz_le).2)
                    (mul_le_mul_of_nonneg_left hz_le hμ.le)
          linarith [abs_abs (entropyQTilde μ (w₀_lim p.2) - entropyQTilde μ z),
            abs_sub (entropyQTilde μ (w₀_lim p.2)) (entropyQTilde μ z)])
        (convex_segment (0 : ℝ) (w_cl m p))
        (left_mem_segment ℝ (0 : ℝ) _) (right_mem_segment ℝ _ (w_cl m p))
      rw [Real.norm_eq_abs, Real.norm_eq_abs, h0, sub_zero, sub_zero] at hmvt
      have hmul := mul_le_mul_of_nonneg_left (hw_bd (σ m) (max p.1 0) (le_max_right _ _) p.2)
        (by positivity : 0 ≤ Real.exp C₀ + μ * C₀ + Real.exp M₁ + μ * M₁)
      dsimp only [M_Φ]
      linarith
    have hlog_lip : ∀ n x, |Real.log (v₀ (σ n) x) - w₀_lim x| ≤
        Real.exp C₀ * |v₀ (σ n) x - v₀_lim x| := fun n x ↦ by
      have hv_pos_n : 0 < v₀ (σ n) x := (hAssump (σ n)).2.2.2.2.2.2.2.2.1 x
      have hv_pos_l : 0 < v₀_lim x := (Real.exp_pos _).trans_le (hv₀_lim_bd x).1
      have hv_lo_n : Real.exp (-C₀) ≤ v₀ (σ n) x := by
        have hw₀_a : |Real.log (v₀ (σ n) x)| ≤ C₀ := by
          linarith [(hAssump (σ n)).2.2.2.2.2.2.2.2.2.2.2.2.2 x,
            abs_nonneg (deriv (fun y ↦ Real.log (v₀ (σ n) y)) x)]
        rw [← Real.exp_log hv_pos_n]
        exact Real.exp_le_exp.mpr (abs_le.mp hw₀_a).1
      have hstep : ∀ a b : ℝ, 0 < a → 0 < b → Real.exp (-C₀) ≤ a → a ≤ b →
          Real.log b - Real.log a ≤ Real.exp C₀ * (b - a) := by
        intro a b ha hb ha_lo hab
        have hlog_le : Real.log a ≤ Real.log b := Real.log_le_log ha hab
        have h1 : Real.exp (-C₀) * (Real.log b - Real.log a) ≤ b - a := by
          calc Real.exp (-C₀) * (Real.log b - Real.log a)
              ≤ a * (Real.log b - Real.log a) :=
                mul_le_mul_of_nonneg_right ha_lo (sub_nonneg.mpr hlog_le)
            _ ≤ a * (Real.exp (Real.log b - Real.log a) - 1) := by
                refine mul_le_mul_of_nonneg_left ?_ ha.le
                linarith [Real.add_one_le_exp (Real.log b - Real.log a)]
            _ = b - a := by
                rw [Real.exp_sub, Real.exp_log hb, Real.exp_log ha]
                field_simp [ha.ne']
        have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos C₀).le
        have hcancel : Real.exp C₀ * (Real.exp (-C₀) * (Real.log b - Real.log a)) =
            Real.log b - Real.log a := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        linarith
      dsimp only [w₀_lim]
      rcases le_or_gt (v₀ (σ n) x) (v₀_lim x) with hle | hgt
      · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hv_pos_n hle)), neg_sub,
          abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
        exact hstep _ _ hv_pos_n hv_pos_l hv_lo_n hle
      · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hv_pos_l hgt.le)),
          abs_of_nonneg (sub_nonneg.mpr hgt.le)]
        exact hstep _ _ hv_pos_l hv_pos_n (hv₀_lim_bd x).1 hgt.le
    have hQ_lip_C₀ : ∀ a b : ℝ, |a| ≤ C₀ → |b| ≤ C₀ →
        |entropyQTilde μ a - entropyQTilde μ b| ≤ (Real.exp C₀ + μ) * |a - b| := fun a b ha hb ↦ by
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (C := Real.exp C₀ + μ)
        (fun z _ ↦ (hasDerivAt_entropyQTilde μ z).differentiableAt)
        (fun z hz ↦ by
          rw [Real.norm_eq_abs, (hasDerivAt_entropyQTilde μ z).deriv]
          have hz_le : z ≤ C₀ := by
            rw [segment_eq_image] at hz
            obtain ⟨θ', hθ', rfl⟩ := hz
            simp only [smul_eq_mul]
            nlinarith [hθ'.1, hθ'.2, (abs_le.mp ha).2, (abs_le.mp hb).2]
          calc |Real.exp z - μ| ≤ |Real.exp z| + |μ| := abs_sub _ _
            _ ≤ Real.exp C₀ + μ := by
                rw [abs_of_pos (Real.exp_pos _), abs_of_pos hμ]
                exact add_le_add (Real.exp_le_exp.mpr hz_le) le_rfl)
        (convex_segment a b) (right_mem_segment ℝ a b) (left_mem_segment ℝ a b)
      simpa [Real.norm_eq_abs] using hmvt
    have hΦ_Ψ_diff : Tendsto
        (fun n ↦ ∫ p in B_k, |Φ_n (θ n) p.1 p.2 - Ψ_n (θ n) p|) atTop (𝓝 0) := by
      let C_diff : ℝ := T_k * (M₁ * (Real.exp C₀ + μ) * Real.exp C₀)
      have h_all : ∀ m : ℕ,
          (∫ p in B_k, |Φ_n m p.1 p.2 - Ψ_n m p|) ≤
          C_diff * (∫ x in (-R_k)..R_k, |v₀ (σ m) x - v₀_lim x|) := fun m ↦ by
        have hpt : ∀ p ∈ B_k, |Φ_n m p.1 p.2 - Ψ_n m p| ≤
            M₁ * (Real.exp C₀ + μ) * Real.exp C₀ * |v₀ (σ m) p.2 - v₀_lim p.2| := fun p hp ↦ by
          have hw_eq := hw_cl_eq m p hp
          have h2 : |Φ_n m p.1 p.2 - Ψ_n m p| ≤
              |fullLogV (v (σ m)) p.1 p.2| *
                |entropyQTilde μ (Real.log (v₀ (σ m) p.2)) - entropyQTilde μ (w₀_lim p.2)| := by
            have h_eq : Φ_n m p.1 p.2 - Ψ_n m p =
                ∫ t in (0 : ℝ)..(fullLogV (v (σ m)) p.1 p.2),
                  (|entropyQTilde μ (Real.log (v₀ (σ m) p.2)) - entropyQTilde μ t| -
                   |entropyQTilde μ (w₀_lim p.2) - entropyQTilde μ t|) := by
              dsimp only [Φ_n, Ψ_n]
              rw [hw_eq, phiAux_def, phiAux_def, intervalIntegral.integral_sub]
              · exact ((continuous_const.sub (continuous_entropyQTilde μ)).abs).intervalIntegrable
                  _ _
              · exact ((continuous_const.sub (continuous_entropyQTilde μ)).abs).intervalIntegrable
                  _ _
            rw [h_eq]
            have hle := intervalIntegral.norm_integral_le_of_norm_le_const
              (a := (0 : ℝ)) (b := fullLogV (v (σ m)) p.1 p.2)
              (f := fun t ↦ |entropyQTilde μ (Real.log (v₀ (σ m) p.2)) - entropyQTilde μ t| -
                |entropyQTilde μ (w₀_lim p.2) - entropyQTilde μ t|)
              (C := |entropyQTilde μ (Real.log (v₀ (σ m) p.2)) - entropyQTilde μ (w₀_lim p.2)|)
              (fun t _ ↦ (Real.norm_eq_abs _).trans_le
                ((abs_abs_sub_abs_le_abs_sub _ _).trans_eq (by rw [sub_sub_sub_cancel_right])))
            simpa [Real.norm_eq_abs, sub_zero, mul_comm] using hle
          have hw₀_a : |Real.log (v₀ (σ m) p.2)| ≤ C₀ := by
            linarith [(hAssump (σ m)).2.2.2.2.2.2.2.2.2.2.2.2.2 p.2,
              abs_nonneg (deriv (fun y ↦ Real.log (v₀ (σ m) y)) p.2)]
          have hQ := hQ_lip_C₀ (Real.log (v₀ (σ m) p.2)) (w₀_lim p.2) hw₀_a (hw₀_lim_bd p.2)
          have hlg := hlog_lip m p.2
          have hw_b := hw_bd (σ m) p.1 hp.1.1.le p.2
          calc |Φ_n m p.1 p.2 - Ψ_n m p|
              ≤ |fullLogV (v (σ m)) p.1 p.2| *
                  |entropyQTilde μ (Real.log (v₀ (σ m) p.2)) - entropyQTilde μ (w₀_lim p.2)| := h2
            _ ≤ M₁ * ((Real.exp C₀ + μ) * (Real.exp C₀ * |v₀ (σ m) p.2 - v₀_lim p.2|)) :=
                mul_le_mul hw_b (hQ.trans (mul_le_mul_of_nonneg_left hlg (by positivity)))
                  (abs_nonneg _) hM₁_nn
            _ = M₁ * (Real.exp C₀ + μ) * Real.exp C₀ * |v₀ (σ m) p.2 - v₀_lim p.2| := by ring
        have hΦ_on : IntegrableOn (fun p : ℝ × ℝ ↦ Φ_n m p.1 p.2) B_k volume :=
          ((hΦ_cont m).mono (prod_mono Icc_subset_Ici_self (subset_univ _))).integrableOn_compact
            (isCompact_Icc.prod isCompact_Icc) |>.mono_set hB_k_sub_Icc
        have hΨ_on : IntegrableOn (Ψ_n m) B_k volume :=
          IntegrableOn.of_bound
            ((measure_mono hB_k_sub_Icc).trans_lt (isCompact_Icc.prod isCompact_Icc).measure_lt_top)
            (hΨ_meas m).aestronglyMeasurable M_Φ (ae_of_all _ fun p ↦ hΨ_bd_all m p)
        let c_diff : ℝ := M₁ * (Real.exp C₀ + μ) * Real.exp C₀
        have hc_diff_nn : 0 ≤ c_diff := by dsimp only [c_diff]; positivity
        have hv₀_diff_on : IntegrableOn
            (fun p : ℝ × ℝ ↦ c_diff * |v₀ (σ m) p.2 - v₀_lim p.2|) B_k volume := by
          refine IntegrableOn.of_bound
            ((measure_mono hB_k_sub_Icc).trans_lt (isCompact_Icc.prod isCompact_Icc).measure_lt_top)
            (measurable_const.mul
              (continuous_abs.measurable.comp
                (((hAssump (σ m)).2.2.2.2.1.continuous.measurable.comp measurable_snd).sub
                  (hv₀_lim_meas.comp measurable_snd)))).aestronglyMeasurable
            (c_diff * (2 * Real.exp C₀)) (ae_of_all _ fun p ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hc_diff_nn, abs_abs]
          refine mul_le_mul_of_nonneg_left ?_ hc_diff_nn
          have hv_n_hi : v₀ (σ m) p.2 ≤ Real.exp C₀ := by
            have hw₀_a : |Real.log (v₀ (σ m) p.2)| ≤ C₀ := by
              linarith [(hAssump (σ m)).2.2.2.2.2.2.2.2.2.2.2.2.2 p.2,
                abs_nonneg (deriv (fun y ↦ Real.log (v₀ (σ m) y)) p.2)]
            rw [← Real.exp_log ((hAssump (σ m)).2.2.2.2.2.2.2.2.1 p.2)]
            exact Real.exp_le_exp.mpr (abs_le.mp hw₀_a).2
          have hv_n_nn : 0 ≤ v₀ (σ m) p.2 := ((hAssump (σ m)).2.2.2.2.2.2.2.2.1 p.2).le
          have hv_l_nn : 0 ≤ v₀_lim p.2 := (Real.exp_pos _).le.trans (hv₀_lim_bd p.2).1
          rw [abs_le]
          exact ⟨by linarith [(hv₀_lim_bd p.2).2], by linarith⟩
        have hmono := setIntegral_mono_on (hΦ_on.sub hΨ_on).norm hv₀_diff_on hB_k_meas
          fun p hp ↦ hpt p hp
        have hrhs_eq : (∫ p in B_k, c_diff * |v₀ (σ m) p.2 - v₀_lim p.2|) =
            C_diff * (∫ x in (-R_k)..R_k, |v₀ (σ m) x - v₀_lim x|) := by
          dsimp only [B_k]
          rw [Measure.volume_eq_prod, setIntegral_prod _ hv₀_diff_on]
          simp only [integral_const_mul, integral_const, smul_eq_mul, Measure.real,
            Measure.restrict_apply_univ, Real.volume_Ioc,
            ENNReal.toReal_ofReal (by linarith : 0 ≤ T_k), sub_zero,
            intervalIntegral.integral_of_le (by linarith : -R_k ≤ R_k)]
          dsimp only [C_diff, c_diff]
          ring
        simpa only [Pi.sub_apply, Real.norm_eq_abs, hrhs_eq] using hmono
      have hconv_sub : Tendsto
          (fun n ↦ C_diff * (∫ x in (-R_k)..R_k, |v₀ (σ (θ n)) x - v₀_lim x|)) atTop (𝓝 0) := by
        have h0 := (hv₀_lim_conv R_k hR_k).comp (hσ.comp hθ_mono).tendsto_atTop
        simpa using h0.const_mul C_diff
      exact squeeze_zero
        (fun n ↦ setIntegral_nonneg hB_k_meas fun _ _ ↦ abs_nonneg _)
        (fun n ↦ h_all (θ n)) hconv_sub
    have hΨ_lim : Tendsto (fun n ↦ ∫ p in B_k, |Ψ_n (θ n) p - Φ_lim p|) atTop (𝓝 0) := by
      have h_le : ∀ n, (∫ p in B_k, |Ψ_n (θ n) p - Φ_lim p|) ≤
          (∫ p in B_k, |Φ_n (θ n) p.1 p.2 - Ψ_n (θ n) p|) +
          (∫ p in B_k, |Φ_n (θ n) p.1 p.2 - Φ_lim p|) := fun n ↦ by
        have hΦ_on : IntegrableOn (fun p : ℝ × ℝ ↦ Φ_n (θ n) p.1 p.2) B_k volume :=
          (((hΦ_cont (θ n)).mono
            (prod_mono Icc_subset_Ici_self (subset_univ _))).integrableOn_compact
            (isCompact_Icc.prod isCompact_Icc)).mono_set hB_k_sub_Icc
        have hΨ_on : IntegrableOn (Ψ_n (θ n)) B_k volume :=
          IntegrableOn.of_bound
            ((measure_mono hB_k_sub_Icc).trans_lt (isCompact_Icc.prod isCompact_Icc).measure_lt_top)
            (hΨ_meas (θ n)).aestronglyMeasurable M_Φ (ae_of_all _ fun p ↦ hΨ_bd_all (θ n) p)
        refine le_trans ?_
          (le_of_eq (integral_add (hΦ_on.sub hΨ_on).norm (hΦ_on.sub hΦ_lim_int).norm))
        refine setIntegral_mono_on (hΨ_on.sub hΦ_lim_int).norm
          ((hΦ_on.sub hΨ_on).norm.add (hΦ_on.sub hΦ_lim_int).norm) hB_k_meas fun p _ ↦ ?_
        change |(Ψ_n (θ n) p - Φ_lim p)| ≤
          |(Φ_n (θ n) p.1 p.2 - Ψ_n (θ n) p)| + |(Φ_n (θ n) p.1 p.2 - Φ_lim p)|
        have htri := abs_sub_le (Ψ_n (θ n) p) (Φ_n (θ n) p.1 p.2) (Φ_lim p)
        rw [abs_sub_comm (Ψ_n (θ n) p) (Φ_n (θ n) p.1 p.2)] at htri
        exact htri
      dsimp only [B_k] at hΦ_Ψ_diff h_le ⊢
      exact squeeze_zero
        (fun n ↦ setIntegral_nonneg hB_k_meas fun _ _ ↦ abs_nonneg _)
        h_le (by simpa only [add_zero] using hΦ_Ψ_diff.add hΦ_lim_conv)
    let w_sub : ℕ → ℝ × ℝ → ℝ := fun n ↦ w_cl (θ n)
    have hw_sub_on : ∀ n, IntegrableOn (w_sub n) B_k volume := fun n ↦
      ((hw_cl_cont (θ n)).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set hB_k_sub_Icc
    let W : ℕ → Lp ℝ 1 (volume.restrict B_k) := fun n ↦ (hw_sub_on n).toL1 (w_sub n)
    have hW_ae : ∀ n, (W n : ℝ × ℝ → ℝ) =ᵐ[volume.restrict B_k] w_sub n :=
      fun n ↦ (hw_sub_on n).coeFn_toL1
    have hW_dist : ∀ m n, dist (W m) (W n) = ∫ p in B_k, |w_sub m p - w_sub n p| := fun m n ↦ by
      rw [dist_eq_norm, L1.norm_eq_integral_norm]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (W m) (W n), hW_ae m, hW_ae n] with p hsub hm hn
      rw [hsub, Pi.sub_apply, hm, hn, Real.norm_eq_abs]
    have hW_cauchy : CauchySeq W := by
      rw [Metric.cauchySeq_iff]
      intro η hη
      let δ : ℝ := η / (2 * (volume.real B_k + 1))
      have hδ : 0 < δ := by
        have hv : 0 ≤ volume.real B_k := measureReal_nonneg
        dsimp only [δ]; positivity
      let K_c : ℝ := 128 * Real.exp M₁ / δ ^ 2
      have hKc_pos : 0 < K_c := by dsimp only [K_c]; positivity
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hΨ_lim (η / (4 * K_c)) (by positivity)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hm_lt : (∫ p in B_k, |Ψ_n (θ m) p - Φ_lim p|) < η / (4 * K_c) := by
        have h1 : dist (∫ p in B_k, |Ψ_n (θ m) p - Φ_lim p|) 0 < η / (4 * K_c) := hN m hm
        rw [Real.dist_eq, sub_zero,
          abs_of_nonneg (setIntegral_nonneg hB_k_meas fun _ _ ↦ abs_nonneg _)] at h1
        exact h1
      have hn_lt : (∫ p in B_k, |Ψ_n (θ n) p - Φ_lim p|) < η / (4 * K_c) := by
        have h1 : dist (∫ p in B_k, |Ψ_n (θ n) p - Φ_lim p|) 0 < η / (4 * K_c) := hN n hn
        rw [Real.dist_eq, sub_zero,
          abs_of_nonneg (setIntegral_nonneg hB_k_meas fun _ _ ↦ abs_nonneg _)] at h1
        exact h1
      have hΨ_on_m : IntegrableOn (Ψ_n (θ m)) B_k volume :=
        IntegrableOn.of_bound
          ((measure_mono hB_k_sub_Icc).trans_lt (isCompact_Icc.prod isCompact_Icc).measure_lt_top)
          (hΨ_meas (θ m)).aestronglyMeasurable M_Φ (ae_of_all _ fun p ↦ hΨ_bd_all (θ m) p)
      have hΨ_on_n : IntegrableOn (Ψ_n (θ n)) B_k volume :=
        IntegrableOn.of_bound
          ((measure_mono hB_k_sub_Icc).trans_lt (isCompact_Icc.prod isCompact_Icc).measure_lt_top)
          (hΨ_meas (θ n)).aestronglyMeasurable M_Φ (ae_of_all _ fun p ↦ hΨ_bd_all (θ n) p)
      have hfin_B : volume B_k < ∞ :=
        (measure_mono hB_k_sub_Icc).trans_lt (isCompact_Icc.prod isCompact_Icc).measure_lt_top
      have hpt_cub : ∀ p ∈ B_k, |w_sub m p - w_sub n p| ≤
          δ + K_c * (|Ψ_n (θ m) p - Φ_lim p| + |Ψ_n (θ n) p - Φ_lim p|) := fun p hp ↦ by
        have hw1 := abs_le.mp (hw_bd (σ (θ m)) p.1 hp.1.1.le p.2)
        have hw2 := abs_le.mp (hw_bd (σ (θ n)) p.1 hp.1.1.le p.2)
        have hcub := abs_sub_cube_le_abs_phiAux_sub μ w₀_lim p.2 (M := M₁) hw1 hw2
        have hstep := abs_le_add_cube_div_sq (abs_nonneg (w_sub m p - w_sub n p)) hδ
        have heq_m : w_sub m p = fullLogV (v (σ (θ m))) p.1 p.2 := hw_cl_eq (θ m) p hp
        have heq_n : w_sub n p = fullLogV (v (σ (θ n))) p.1 p.2 := hw_cl_eq (θ n) p hp
        have hdiv : |w_sub m p - w_sub n p| ^ 3 / δ ^ 2 ≤
            K_c * |Ψ_n (θ m) p - Ψ_n (θ n) p| := by
          rw [div_le_iff₀ (sq_pos_of_pos hδ)]
          dsimp only [K_c, Ψ_n, w_sub] at heq_m heq_n ⊢
          rw [heq_m, heq_n]
          have hcalc : 128 * Real.exp M₁ / δ ^ 2 *
              |phiAux μ w₀_lim p.2 (fullLogV (v (σ (θ m))) p.1 p.2) -
               phiAux μ w₀_lim p.2 (fullLogV (v (σ (θ n))) p.1 p.2)| * δ ^ 2 =
              128 * Real.exp M₁ *
              |phiAux μ w₀_lim p.2 (fullLogV (v (σ (θ m))) p.1 p.2) -
               phiAux μ w₀_lim p.2 (fullLogV (v (σ (θ n))) p.1 p.2)| := by
            field_simp [(sq_pos_of_pos hδ).ne']
          rw [hcalc]
          exact hcub
        have htri := abs_sub_le (Ψ_n (θ m) p) (Φ_lim p) (Ψ_n (θ n) p)
        rw [abs_sub_comm (Φ_lim p) (Ψ_n (θ n) p)] at htri
        nlinarith
      have hint_mono := setIntegral_mono_on ((hw_sub_on m).sub (hw_sub_on n)).norm
        ((integrableOn_const (hs := hfin_B.ne)).add
          (((hΨ_on_m.sub hΦ_lim_int).norm.add (hΨ_on_n.sub hΦ_lim_int).norm).const_mul K_c))
        hB_k_meas hpt_cub
      simp only [Pi.add_apply, Real.norm_eq_abs] at hint_mono
      have h_rhs_eq :
          (∫ x in B_k, δ + K_c * (|(Ψ_n (θ m) - Φ_lim) x| + |(Ψ_n (θ n) - Φ_lim) x|)) =
          volume.real B_k * δ +
            K_c * ((∫ p in B_k, |Ψ_n (θ m) p - Φ_lim p|) +
              (∫ p in B_k, |Ψ_n (θ n) p - Φ_lim p|)) := by
        calc (∫ x in B_k, δ + K_c * (|(Ψ_n (θ m) - Φ_lim) x| + |(Ψ_n (θ n) - Φ_lim) x|))
            = (∫ x in B_k, δ) +
                (∫ x in B_k, K_c * (|(Ψ_n (θ m) - Φ_lim) x| + |(Ψ_n (θ n) - Φ_lim) x|)) :=
              integral_add (integrableOn_const (hs := hfin_B.ne))
                (((hΨ_on_m.sub hΦ_lim_int).abs.add (hΨ_on_n.sub hΦ_lim_int).abs).const_mul K_c)
          _ = volume.real B_k * δ +
                K_c * ((∫ p in B_k, |Ψ_n (θ m) p - Φ_lim p|) +
                  (∫ p in B_k, |Ψ_n (θ n) p - Φ_lim p|)) := by
              rw [setIntegral_const, smul_eq_mul, integral_const_mul,
                integral_add (hΨ_on_m.sub hΦ_lim_int).abs (hΨ_on_n.sub hΦ_lim_int).abs]
              rfl
      rw [h_rhs_eq] at hint_mono
      simp only [Pi.sub_apply] at hint_mono
      have hterm1 : volume.real B_k * δ < η / 2 := by
        dsimp only [δ]
        have hv_nn : 0 ≤ volume.real B_k := measureReal_nonneg
        have hden : 0 < 2 * (volume.real B_k + 1) := by linarith
        rw [mul_div_assoc', div_lt_iff₀ hden]
        nlinarith
      have hterm2 : K_c * ((∫ p in B_k, |Ψ_n (θ m) p - Φ_lim p|) +
          (∫ p in B_k, |Ψ_n (θ n) p - Φ_lim p|)) < η / 2 := by
        have h1 : (∫ p in B_k, |Ψ_n (θ m) p - Φ_lim p|) +
            (∫ p in B_k, |Ψ_n (θ n) p - Φ_lim p|) < 2 * (η / (4 * K_c)) := by linarith
        calc K_c * ((∫ p in B_k, |Ψ_n (θ m) p - Φ_lim p|) +
              (∫ p in B_k, |Ψ_n (θ n) p - Φ_lim p|))
            < K_c * (2 * (η / (4 * K_c))) := mul_lt_mul_of_pos_left h1 hKc_pos
          _ = η / 2 := by field_simp [hKc_pos.ne']; ring
      rw [hW_dist]
      linarith
    obtain ⟨W_lim, hW_lim⟩ := cauchySeq_tendsto_of_complete hW_cauchy
    let w_k : ℝ × ℝ → ℝ := fun p ↦ max (-M₁) (min M₁ ((W_lim : ℝ × ℝ → ℝ) p))
    refine ⟨w_k,
      measurable_const.max (measurable_const.min (Lp.stronglyMeasurable W_lim).measurable),
      fun p ↦ ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩, θ, hθ_mono, ?_⟩
    have hclamp_le : ∀ n, ∀ p ∈ B_k,
        |fullLogV (v (σ (θ n))) p.1 p.2 - w_k p| ≤
        |w_sub n p - (W_lim : ℝ × ℝ → ℝ) p| := fun n p hp ↦ by
      have hw1 := abs_le.mp (hw_bd (σ (θ n)) p.1 hp.1.1.le p.2)
      have heq : fullLogV (v (σ (θ n))) p.1 p.2 = w_sub n p := (hw_cl_eq (θ n) p hp).symm
      rw [heq]
      dsimp only [w_k]
      set y : ℝ := (W_lim : ℝ × ℝ → ℝ) p
      rcases lt_or_ge y (-M₁) with hy1 | hy1
      · rw [min_eq_right (hy1.le.trans (by linarith [hM₁_nn])), max_eq_left hy1.le]
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · rcases le_or_gt y M₁ with hy2 | hy2
        · rw [min_eq_right hy2, max_eq_right hy1]
        · rw [min_eq_left hy2.le, max_eq_right (by linarith [hM₁_nn])]
          rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
          linarith
    have hlim_W :
        Tendsto (fun n ↦ ∫ p in B_k, |w_sub n p - (W_lim : ℝ × ℝ → ℝ) p|) atTop (𝓝 0) := by
      refine (tendsto_iff_dist_tendsto_zero.1 hW_lim).congr fun n ↦ ?_
      rw [dist_eq_norm, L1.norm_eq_integral_norm]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (W n) W_lim, hW_ae n] with p hsub hn
      rw [hsub, Pi.sub_apply, hn, Real.norm_eq_abs]
    have hw_k_on : IntegrableOn w_k B_k volume :=
      IntegrableOn.of_bound
        ((measure_mono hB_k_sub_Icc).trans_lt (isCompact_Icc.prod isCompact_Icc).measure_lt_top)
        (measurable_const.max
          (measurable_const.min (Lp.stronglyMeasurable W_lim).measurable)).aestronglyMeasurable M₁
        (ae_of_all _ fun p ↦ abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩)
    refine squeeze_zero
      (fun n ↦ setIntegral_nonneg hB_k_meas fun _ _ ↦ abs_nonneg _)
      (fun n ↦ ?_) hlim_W
    have h_on_lhs : IntegrableOn (fun p : ℝ × ℝ ↦ fullLogV (v (σ (θ n))) p.1 p.2 - w_k p)
        B_k volume :=
      ((hw_sub_on n).congr_fun (fun p hp ↦ hw_cl_eq (θ n) p hp) hB_k_meas).sub hw_k_on
    exact setIntegral_mono_on h_on_lhs.norm
      ((hw_sub_on n).sub (L1.integrable_coeFn W_lim)).norm hB_k_meas (hclamp_le n)
  -- Cantor diagonalization across k : ℕ
  let DiagProp : ℕ → (ℕ → ℕ) × (ℝ × ℝ → ℝ) → Prop := fun k pair ↦
    StrictMono pair.1 ∧ Measurable pair.2 ∧
    (∀ p : ℝ × ℝ, -M₁ ≤ pair.2 p ∧ pair.2 p ≤ M₁) ∧
    Tendsto (fun n ↦ ∫ p in Ioc (0 : ℝ) (k + 1) ×ˢ Ioc (-(k + 1 : ℝ)) (k + 1),
      |fullLogV (v (pair.1 n)) p.1 p.2 - pair.2 p|) atTop (𝓝 0)
  have h0_ex : ∃ pair, DiagProp 0 pair := by
    obtain ⟨w₀_k, hw₀_m, hw₀_b, θ₀, hθ₀, hc₀⟩ := hbox_k 0 id strictMono_id
    refine ⟨(θ₀, w₀_k), hθ₀, hw₀_m, hw₀_b, ?_⟩
    simpa using hc₀
  have hstep_ex : ∀ k : ℕ, ∀ pair : (ℕ → ℕ) × (ℝ × ℝ → ℝ), DiagProp k pair →
      ∃ next : (ℕ → ℕ) × (ℝ × ℝ → ℝ), DiagProp (k + 1) next ∧
        ∃ θ : ℕ → ℕ, StrictMono θ ∧ next.1 = pair.1 ∘ θ := by
    intro k pair hpair
    obtain ⟨w_next, hwm, hwb, θ, hθ, hc⟩ := hbox_k (k + 1) pair.1 hpair.1
    refine ⟨(pair.1 ∘ θ, w_next), ⟨hpair.1.comp hθ, hwm, hwb, ?_⟩, θ, hθ, rfl⟩
    simpa [Nat.cast_add, Nat.cast_one, add_assoc] using hc
  let diag : ∀ k : ℕ, {pair : (ℕ → ℕ) × (ℝ × ℝ → ℝ) // DiagProp k pair} :=
    Nat.rec ⟨Classical.choose h0_ex, Classical.choose_spec h0_ex⟩ fun k prev ↦
      ⟨Classical.choose (hstep_ex k prev.1 prev.2),
       (Classical.choose_spec (hstep_ex k prev.1 prev.2)).1⟩
  have hdiag_prop : ∀ k : ℕ, DiagProp k (diag k).1 := fun k ↦ (diag k).2
  have hdiag_step : ∀ k : ℕ,
      ∃ θ : ℕ → ℕ, StrictMono θ ∧ (diag (k + 1)).1.1 = (diag k).1.1 ∘ θ :=
    fun k ↦ (Classical.choose_spec (hstep_ex k (diag k).1 (diag k).2)).2
  have hdiag_factor : ∀ k d : ℕ,
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ (diag (k + d)).1.1 = (diag k).1.1 ∘ ψ := by
    intro k d
    induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ihd =>
      obtain ⟨ψ₁, hψ₁, heq₁⟩ := ihd
      obtain ⟨θ, hθ, heq₂⟩ := hdiag_step (k + d)
      refine ⟨ψ₁ ∘ θ, hψ₁.comp hθ, ?_⟩
      rw [← Nat.add_assoc, heq₂, heq₁, Function.comp_assoc]
  let φ : ℕ → ℕ := fun n ↦ (diag n).1.1 n
  have hφ_mono : StrictMono φ := by
    intro m n hmn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hmn
    obtain ⟨ψ, hψ, heq⟩ := hdiag_factor m (d + 1)
    have h1 : (diag (m + (d + 1))).1.1 (m + (d + 1)) = (diag m).1.1 (ψ (m + (d + 1))) := by
      rw [heq]; rfl
    dsimp only [φ]
    rw [Nat.add_assoc m d 1, h1]
    apply (hdiag_prop m).1
    exact lt_of_lt_of_le (by omega : m < m + (d + 1)) (hψ.id_le (m + (d + 1)))
  have hφ_conv_k : ∀ k : ℕ,
      Tendsto (fun n ↦ ∫ p in Ioc (0 : ℝ) (k + 1) ×ˢ Ioc (-(k + 1 : ℝ)) (k + 1),
        |fullLogV (v (φ n)) p.1 p.2 - (diag k).1.2 p|) atTop (𝓝 0) := by
    intro k
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hdiag_prop k).2.2.2 η hη
    refine ⟨max k N, fun n hn ↦ ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (le_of_max_le_left hn)
    obtain ⟨ψ, hψ, heq⟩ := hdiag_factor k d
    have hidx : N ≤ ψ (k + d) := (le_of_max_le_right hn).trans (hψ.id_le (k + d))
    have hφ_eq : φ (k + d) = (diag k).1.1 (ψ (k + d)) := by
      dsimp only [φ]; rw [heq]; rfl
    rw [hφ_eq]
    exact hN (ψ (k + d)) hidx
  have hcompat_k : ∀ k K : ℕ, k ≤ K →
      (diag K).1.2 =ᵐ[volume.restrict (Ioc (0 : ℝ) (k + 1) ×ˢ Ioc (-(k + 1 : ℝ)) (k + 1))]
        (diag k).1.2 := by
    intro k K hkK
    let B_k : Set (ℝ × ℝ) := Ioc (0 : ℝ) (k + 1) ×ˢ Ioc (-(k + 1 : ℝ)) (k + 1)
    let B_K : Set (ℝ × ℝ) := Ioc (0 : ℝ) (K + 1) ×ˢ Ioc (-(K + 1 : ℝ)) (K + 1)
    have hB_k_meas : MeasurableSet B_k := measurableSet_Ioc.prod measurableSet_Ioc
    have hB_K_meas : MeasurableSet B_K := measurableSet_Ioc.prod measurableSet_Ioc
    have hk_le_K : (k : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hkK
    have hsub : B_k ⊆ B_K :=
      prod_mono (Ioc_subset_Ioc_right (by linarith)) (Ioc_subset_Ioc (by linarith) (by linarith))
    have hB_k_fin : volume B_k < ∞ :=
      (measure_mono (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)).trans_lt
        (isCompact_Icc.prod isCompact_Icc).measure_lt_top
    have hB_K_fin : volume B_K < ∞ :=
      (measure_mono (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)).trans_lt
        (isCompact_Icc.prod isCompact_Icc).measure_lt_top
    have hK_on : IntegrableOn (diag K).1.2 B_k volume :=
      (IntegrableOn.of_bound hB_K_fin (hdiag_prop K).2.1.aestronglyMeasurable M₁
        (ae_of_all _ fun p ↦ abs_le.mpr ((hdiag_prop K).2.2.1 p))).mono_set hsub
    have hk_on : IntegrableOn (diag k).1.2 B_k volume :=
      IntegrableOn.of_bound hB_k_fin (hdiag_prop k).2.1.aestronglyMeasurable M₁
        (ae_of_all _ fun p ↦ abs_le.mpr ((hdiag_prop k).2.2.1 p))
    have hlim_K : Tendsto (fun n ↦ ∫ p in B_k, |fullLogV (v (φ n)) p.1 p.2 - (diag K).1.2 p|)
        atTop (𝓝 0) := by
      refine squeeze_zero (fun n ↦ setIntegral_nonneg hB_k_meas fun _ _ ↦ abs_nonneg _)
        (fun n ↦ ?_) (hφ_conv_k K)
      have hw_on : IntegrableOn (fun p : ℝ × ℝ ↦ fullLogV (v (φ n)) p.1 p.2) B_K volume := by
        have hc : Continuous (fun p : ℝ × ℝ ↦ fullLogV (v (φ n)) (max p.1 0) p.2) :=
          ((hsol (φ n)).1.1.continuousOn_v.comp_continuous
            ((continuous_fst.max continuous_const).prodMk continuous_snd)
            fun p ↦ ⟨le_max_right _ _, mem_univ _⟩).log fun p ↦
              ((hsol (φ n)).1.1.v_pos (hAssump (φ n)).2.2.2.2.2.2.2.2.1 (max p.1 0)
                (le_max_right _ _) p.2).ne'
        exact ((hc.continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)).mono_set
          (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)).congr_fun
          (fun p hp ↦ by simp [max_eq_left hp.1.1.le]) hB_K_meas
      have hK_on_K : IntegrableOn (diag K).1.2 B_K volume :=
        IntegrableOn.of_bound hB_K_fin (hdiag_prop K).2.1.aestronglyMeasurable M₁
          (ae_of_all _ fun p ↦ abs_le.mpr ((hdiag_prop K).2.2.1 p))
      exact setIntegral_mono_set (hw_on.sub hK_on_K).norm
        (ae_of_all _ fun _ ↦ abs_nonneg _) (Eventually.of_forall fun _ hp ↦ hsub hp)
    have hzero : (∫ p in B_k, |(diag K).1.2 p - (diag k).1.2 p|) = 0 := by
      refine le_antisymm ?_ (setIntegral_nonneg hB_k_meas fun _ _ ↦ abs_nonneg _)
      have hlim_sum : Tendsto (fun n ↦
          (∫ p in B_k, |fullLogV (v (φ n)) p.1 p.2 - (diag K).1.2 p|) +
          (∫ p in B_k, |fullLogV (v (φ n)) p.1 p.2 - (diag k).1.2 p|)) atTop (𝓝 0) := by
        dsimp only [B_k]
        simpa only [add_zero] using hlim_K.add (hφ_conv_k k)
      refine ge_of_tendsto' hlim_sum fun n ↦ ?_
      have hw_on : IntegrableOn (fun p : ℝ × ℝ ↦ fullLogV (v (φ n)) p.1 p.2) B_k volume := by
        have hc : Continuous (fun p : ℝ × ℝ ↦ fullLogV (v (φ n)) (max p.1 0) p.2) :=
          ((hsol (φ n)).1.1.continuousOn_v.comp_continuous
            ((continuous_fst.max continuous_const).prodMk continuous_snd)
            fun p ↦ ⟨le_max_right _ _, mem_univ _⟩).log fun p ↦
              ((hsol (φ n)).1.1.v_pos (hAssump (φ n)).2.2.2.2.2.2.2.2.1 (max p.1 0)
                (le_max_right _ _) p.2).ne'
        exact ((hc.continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)).mono_set
          (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)).congr_fun
          (fun p hp ↦ by simp [max_eq_left hp.1.1.le]) hB_k_meas
      simp only [← Real.norm_eq_abs]
      refine le_trans ?_
        (le_of_eq (integral_add (hw_on.sub hK_on).norm (hw_on.sub hk_on).norm))
      refine setIntegral_mono_on (hK_on.sub hk_on).norm
        ((hw_on.sub hK_on).norm.add (hw_on.sub hk_on).norm) hB_k_meas fun p _ ↦ ?_
      simp only [Real.norm_eq_abs]
      have htri := abs_sub_le ((diag K).1.2 p) (fullLogV (v (φ n)) p.1 p.2) ((diag k).1.2 p)
      rw [abs_sub_comm ((diag K).1.2 p) (fullLogV (v (φ n)) p.1 p.2)] at htri
      exact htri
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun _ ↦ abs_nonneg _) (hK_on.sub hk_on).norm).mp hzero
    filter_upwards [hae0] with p hp
    exact sub_eq_zero.mp (abs_eq_zero.mp hp)
  -- Glue w_k into global w_lim : ℝ → ℝ → ℝ
  let idxFn : ℝ × ℝ → ℕ := fun p ↦ Nat.floor (max p.1 |p.2|)
  have hidx_meas : Measurable idxFn := by
    let r : ℝ × ℝ → ℝ := fun p ↦ max p.1 |p.2|
    have hr : Measurable r := measurable_fst.max (continuous_abs.measurable.comp measurable_snd)
    have hfib : ∀ k : ℕ, MeasurableSet (idxFn ⁻¹' {k}) := fun k ↦ by
      rcases k with _ | k
      · have heq : idxFn ⁻¹' {0} = {p : ℝ × ℝ | r p < 1} := by
          ext p
          simp only [mem_preimage, mem_singleton_iff, Set.mem_ofPred_eq, idxFn, r]
          rw [Nat.floor_eq_zero]
        rw [heq]
        exact measurableSet_lt hr measurable_const
      · have heq : idxFn ⁻¹' {k + 1} =
            {p : ℝ × ℝ | ((k + 1 : ℕ) : ℝ) ≤ r p ∧ r p < ((k + 1 : ℕ) : ℝ) + 1} := by
          ext p
          simp only [mem_preimage, mem_singleton_iff, Set.mem_ofPred_eq, idxFn, r]
          rw [Nat.floor_eq_iff (by positivity)]
        rw [heq]
        exact (measurableSet_le measurable_const hr).inter (measurableSet_lt hr measurable_const)
    intro s _
    have hs_eq : idxFn ⁻¹' s = ⋃ k ∈ s, idxFn ⁻¹' {k} := by
      ext p; simp
    rw [hs_eq]
    exact MeasurableSet.biUnion (Set.to_countable s) fun k _ ↦ hfib k
  let w_lim_pair : ℝ × ℝ → ℝ := fun p ↦
    if 0 < p.1 then (diag (idxFn p)).1.2 p else 0
  have hw_lim_pair_meas : Measurable w_lim_pair := by
    have hpiece : Measurable (fun p : ℝ × ℝ ↦ (diag (idxFn p)).1.2 p) := by
      intro s hs
      have heq : (fun p : ℝ × ℝ ↦ (diag (idxFn p)).1.2 p) ⁻¹' s =
          ⋃ k : ℕ, ({p : ℝ × ℝ | idxFn p = k} ∩ ((diag k).1.2 ⁻¹' s)) := by
        ext p
        simp only [mem_preimage, mem_iUnion, mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun hp ↦ ⟨idxFn p, rfl, hp⟩, fun ⟨k, hk, hp⟩ ↦ hk ▸ hp⟩
      rw [heq]
      exact MeasurableSet.iUnion fun k ↦
        (hidx_meas (measurableSet_singleton k)).inter ((hdiag_prop k).2.1 hs)
    exact Measurable.ite (measurableSet_lt measurable_const measurable_fst) hpiece measurable_const
  let w_lim : ℝ → ℝ → ℝ := fun t x ↦ w_lim_pair (t, x)
  let v_lim : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (w_lim t x)
  have hw_lim_meas : Measurable (Function.uncurry w_lim) := hw_lim_pair_meas
  have hv_lim_meas : Measurable (Function.uncurry v_lim) := Real.measurable_exp.comp hw_lim_meas
  have hw_lim_bd : ∀ t x, -M₁ ≤ w_lim t x ∧ w_lim t x ≤ M₁ := fun t x ↦ by
    dsimp only [w_lim, w_lim_pair]
    split_ifs
    · exact (hdiag_prop _).2.2.1 (t, x)
    · exact ⟨by linarith, hM₁_nn⟩
  refine ⟨φ, w_lim, v_lim, hφ_mono, hw_lim_meas, hv_lim_meas, hw_lim_bd, fun _ _ ↦ rfl, ?_⟩
  intro T hT R hR p hp
  let K : ℕ := Nat.ceil (max T R)
  have hTK : T ≤ (K : ℝ) := (le_max_left T R).trans (Nat.le_ceil _)
  have hRK : R ≤ (K : ℝ) := (le_max_right T R).trans (Nat.le_ceil _)
  let B_K : Set (ℝ × ℝ) := Ioc (0 : ℝ) (K + 1) ×ˢ Ioc (-(K + 1 : ℝ)) (K + 1)
  have hB_K_meas : MeasurableSet B_K := measurableSet_Ioc.prod measurableSet_Ioc
  have hB_K_fin : volume B_K < ∞ :=
    (measure_mono (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)).trans_lt
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  have hw_lim_ae_K : w_lim_pair =ᵐ[volume.restrict B_K] (diag K).1.2 := by
    have hK1_ae : (diag (K + 1)).1.2 =ᵐ[volume.restrict B_K] (diag K).1.2 := by
      dsimp only [B_K]
      simpa [Nat.cast_add, Nat.cast_one] using hcompat_k K (K + 1) (Nat.le_succ K)
    have hidx_ae : w_lim_pair =ᵐ[volume.restrict B_K] (diag (K + 1)).1.2 := by
      rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' hB_K_meas]
      let Bad : Set (ℝ × ℝ) :=
        ⋃ j ∈ Finset.range (K + 2),
          ({q : ℝ × ℝ | 0 < q.1 ∧ idxFn q = j} ∩
            {q : ℝ × ℝ | (diag j).1.2 q ≠ (diag (K + 1)).1.2 q})
      have hsub_bad : {q : ℝ × ℝ | ¬ w_lim_pair q = (diag (K + 1)).1.2 q} ∩ B_K ⊆ Bad := by
        rintro q ⟨hne, hqB⟩
        have hq_pos : 0 < q.1 := hqB.1.1
        have hq_abs : |q.2| ≤ (K : ℝ) + 1 := abs_le.mpr ⟨hqB.2.1.le, hqB.2.2⟩
        have hmax_le : max q.1 |q.2| ≤ ((K + 1 : ℕ) : ℝ) := by
          push_cast
          exact max_le hqB.1.2 hq_abs
        have hidx_le : idxFn q ≤ K + 1 := Nat.floor_le_of_le hmax_le
        have hidx_mem : idxFn q ∈ Finset.range (K + 2) :=
          Finset.mem_range.mpr (Nat.lt_succ_of_le hidx_le)
        simp only [Bad, mem_iUnion, exists_prop, mem_inter_iff, Set.mem_ofPred_eq]
        refine ⟨idxFn q, hidx_mem, ⟨hq_pos, rfl⟩, ?_⟩
        have hw_eq : w_lim_pair q = (diag (idxFn q)).1.2 q := by
          dsimp only [w_lim_pair]
          split_ifs
          rfl
        rwa [← hw_eq]
      refine measure_mono_null hsub_bad ?_
      dsimp only [Bad]
      simp_rw [← Finset.mem_coe]
      rw [measure_biUnion_null_iff (Finset.countable_toSet _)]
      intro j hj
      have hj_le : j ≤ K + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_coe.mp hj))
      let B_j : Set (ℝ × ℝ) := Ioc (0 : ℝ) (j + 1) ×ˢ Ioc (-(j + 1 : ℝ)) (j + 1)
      have hB_j_meas : MeasurableSet B_j := measurableSet_Ioc.prod measurableSet_Ioc
      have hsub_Bj : {q : ℝ × ℝ | 0 < q.1 ∧ idxFn q = j} ∩
          {q : ℝ × ℝ | (diag j).1.2 q ≠ (diag (K + 1)).1.2 q} ⊆
          {q : ℝ × ℝ | ¬ (diag (K + 1)).1.2 q = (diag j).1.2 q} ∩ B_j := by
        rintro q ⟨⟨hq1_pos, hidx_j⟩, hneq⟩
        refine ⟨Ne.symm hneq, ?_⟩
        have hlt : max q.1 |q.2| < (j : ℝ) + 1 := by
          have := Nat.lt_floor_add_one (max q.1 |q.2|)
          dsimp only [idxFn] at hidx_j
          rwa [hidx_j] at this
        have hq1_lt : q.1 < (j : ℝ) + 1 := (le_max_left _ _).trans_lt hlt
        have hq2_lt : |q.2| < (j : ℝ) + 1 := (le_max_right _ _).trans_lt hlt
        exact ⟨⟨hq1_pos, hq1_lt.le⟩,
          ⟨by linarith [(abs_lt.mp hq2_lt).1], (abs_lt.mp hq2_lt).2.le⟩⟩
      refine measure_mono_null hsub_Bj ?_
      have hcompat_j := hcompat_k j (K + 1) hj_le
      rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' hB_j_meas] at hcompat_j
      simpa [Nat.cast_add, Nat.cast_one] using hcompat_j
    exact hidx_ae.trans hK1_ae
  let B_box : Set (ℝ × ℝ) := Ioc 0 T ×ˢ Ioc (-R) R
  have hB_box_meas : MeasurableSet B_box := measurableSet_Ioc.prod measurableSet_Ioc
  have hB_box_sub_K : B_box ⊆ B_K :=
    prod_mono (Ioc_subset_Ioc_right (by linarith)) (Ioc_subset_Ioc (by linarith) (by linarith))
  have hB_box_fin : volume B_box < ∞ :=
    (measure_mono (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)).trans_lt
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  have hw_L1_box : Tendsto
      (fun n ↦ ∫ q in B_box, |fullLogV (v (φ n)) q.1 q.2 - w_lim q.1 q.2|) atTop (𝓝 0) := by
    have hK_conv : Tendsto
        (fun n ↦ ∫ q in B_K, |fullLogV (v (φ n)) q.1 q.2 - w_lim q.1 q.2|) atTop (𝓝 0) := by
      refine (hφ_conv_k K).congr fun n ↦ ?_
      refine setIntegral_congr_ae hB_K_meas ?_
      have hw_ae := hw_lim_ae_K
      rw [Filter.EventuallyEq, ae_restrict_iff' hB_K_meas] at hw_ae
      filter_upwards [hw_ae] with q hq hqB
      dsimp only [w_lim]
      rw [hq hqB]
    refine squeeze_zero (fun n ↦ setIntegral_nonneg hB_box_meas fun _ _ ↦ abs_nonneg _)
      (fun n ↦ ?_) hK_conv
    have hw_on : IntegrableOn (fun q : ℝ × ℝ ↦ fullLogV (v (φ n)) q.1 q.2) B_K volume := by
      have hc : Continuous (fun q : ℝ × ℝ ↦ fullLogV (v (φ n)) (max q.1 0) q.2) :=
        ((hsol (φ n)).1.1.continuousOn_v.comp_continuous
          ((continuous_fst.max continuous_const).prodMk continuous_snd)
          fun q ↦ ⟨le_max_right _ _, mem_univ _⟩).log fun q ↦
            ((hsol (φ n)).1.1.v_pos (hAssump (φ n)).2.2.2.2.2.2.2.2.1 (max q.1 0)
              (le_max_right _ _) q.2).ne'
      exact ((hc.continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)).congr_fun
        (fun q hq ↦ by simp [max_eq_left hq.1.1.le]) hB_K_meas
    have hwlim_on : IntegrableOn (fun q : ℝ × ℝ ↦ w_lim q.1 q.2) B_K volume :=
      IntegrableOn.of_bound hB_K_fin hw_lim_meas.aestronglyMeasurable M₁
        (ae_of_all _ fun q ↦ abs_le.mpr (hw_lim_bd q.1 q.2))
    exact setIntegral_mono_set (hw_on.sub hwlim_on).norm
      (ae_of_all _ fun _ ↦ abs_nonneg _) (Eventually.of_forall fun _ hq ↦ hB_box_sub_K hq)
  constructor
  · let C_w : ℝ := (2 * M₁) ^ (p - 1)
    have hCw_nn : 0 ≤ C_w := Real.rpow_nonneg (by positivity) _
    refine squeeze_zero
      (fun n ↦ intervalIntegral.integral_nonneg hT.le fun t _ ↦
        intervalIntegral.integral_nonneg (by linarith) fun x _ ↦
          Real.rpow_nonneg (abs_nonneg _) _)
      (fun n ↦ ?_) (by simpa using hw_L1_box.const_mul C_w)
    have hw_on : IntegrableOn (fun q : ℝ × ℝ ↦ fullLogV (v (φ n)) q.1 q.2) B_box volume := by
      have hc : Continuous (fun q : ℝ × ℝ ↦ fullLogV (v (φ n)) (max q.1 0) q.2) :=
        ((hsol (φ n)).1.1.continuousOn_v.comp_continuous
          ((continuous_fst.max continuous_const).prodMk continuous_snd)
          fun q ↦ ⟨le_max_right _ _, mem_univ _⟩).log fun q ↦
            ((hsol (φ n)).1.1.v_pos (hAssump (φ n)).2.2.2.2.2.2.2.2.1 (max q.1 0)
              (le_max_right _ _) q.2).ne'
      exact ((hc.continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)).congr_fun
        (fun q hq ↦ by simp [max_eq_left hq.1.1.le]) hB_box_meas
    have hwlim_on : IntegrableOn (fun q : ℝ × ℝ ↦ w_lim q.1 q.2) B_box volume :=
      IntegrableOn.of_bound hB_box_fin hw_lim_meas.aestronglyMeasurable M₁
        (ae_of_all _ fun q ↦ abs_le.mpr (hw_lim_bd q.1 q.2))
    have hp_on : IntegrableOn
        (fun q : ℝ × ℝ ↦ |fullLogV (v (φ n)) q.1 q.2 - w_lim q.1 q.2| ^ p) B_box volume :=
      IntegrableOn.of_bound hB_box_fin
        ((Real.continuous_rpow_const (q := p)).comp_aestronglyMeasurable
          (hw_on.sub hwlim_on).norm.aestronglyMeasurable)
        ((2 * M₁) ^ p)
        ((ae_restrict_mem hB_box_meas).mono fun q hq ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
          have h1 := hw_bd (φ n) q.1 hq.1.1.le q.2
          have h2 := abs_le.mpr (hw_lim_bd q.1 q.2)
          exact Real.rpow_le_rpow (abs_nonneg _)
            (by linarith [abs_sub (fullLogV (v (φ n)) q.1 q.2) (w_lim q.1 q.2)])
            (zero_le_one.trans hp))
    have hbox_eq : (∫ t in (0 : ℝ)..T, ∫ x in (-R)..R,
        |fullLogV (v (φ n)) t x - w_lim t x| ^ p) =
        ∫ q in B_box, |fullLogV (v (φ n)) q.1 q.2 - w_lim q.1 q.2| ^ p := by
      dsimp only [B_box]
      rw [Measure.volume_eq_prod, setIntegral_prod _ hp_on,
        intervalIntegral.integral_of_le hT.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦
        intervalIntegral.integral_of_le (by linarith : -R ≤ R)
    rw [hbox_eq, ← integral_const_mul]
    refine setIntegral_mono_on hp_on ((hw_on.sub hwlim_on).norm.const_mul C_w)
      hB_box_meas fun q hq ↦ ?_
    have h1 := hw_bd (φ n) q.1 hq.1.1.le q.2
    have h2 := abs_le.mpr (hw_lim_bd q.1 q.2)
    exact rpow_le_rpow_sub_one_mul (abs_nonneg _)
      (by linarith [abs_sub (fullLogV (v (φ n)) q.1 q.2) (w_lim q.1 q.2)]) hp
  · let C_v : ℝ := (Real.exp M₁ * (2 * M₁)) ^ (p - 1) * Real.exp M₁
    have hCv_nn : 0 ≤ C_v := mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
    refine squeeze_zero
      (fun n ↦ intervalIntegral.integral_nonneg hT.le fun t _ ↦
        intervalIntegral.integral_nonneg (by linarith) fun x _ ↦
          Real.rpow_nonneg (abs_nonneg _) _)
      (fun n ↦ ?_) (by simpa using hw_L1_box.const_mul C_v)
    have hv_on : IntegrableOn (fun q : ℝ × ℝ ↦ v (φ n) q.1 q.2) B_box volume := by
      have hc : Continuous (fun q : ℝ × ℝ ↦ v (φ n) (max q.1 0) q.2) :=
        (hsol (φ n)).1.1.continuousOn_v.comp_continuous
          ((continuous_fst.max continuous_const).prodMk continuous_snd)
          fun q ↦ ⟨le_max_right _ _, mem_univ _⟩
      exact ((hc.continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)).congr_fun
        (fun q hq ↦ by simp [max_eq_left hq.1.1.le]) hB_box_meas
    have hvlim_on : IntegrableOn (fun q : ℝ × ℝ ↦ v_lim q.1 q.2) B_box volume :=
      IntegrableOn.of_bound hB_box_fin hv_lim_meas.aestronglyMeasurable (Real.exp M₁)
        (ae_of_all _ fun q ↦ by
          dsimp only [v_lim]
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_exp.mpr (hw_lim_bd q.1 q.2).2)
    have hw_on : IntegrableOn (fun q : ℝ × ℝ ↦ fullLogV (v (φ n)) q.1 q.2) B_box volume := by
      have hc : Continuous (fun q : ℝ × ℝ ↦ fullLogV (v (φ n)) (max q.1 0) q.2) :=
        ((hsol (φ n)).1.1.continuousOn_v.comp_continuous
          ((continuous_fst.max continuous_const).prodMk continuous_snd)
          fun q ↦ ⟨le_max_right _ _, mem_univ _⟩).log fun q ↦
            ((hsol (φ n)).1.1.v_pos (hAssump (φ n)).2.2.2.2.2.2.2.2.1 (max q.1 0)
              (le_max_right _ _) q.2).ne'
      exact ((hc.continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)).congr_fun
        (fun q hq ↦ by simp [max_eq_left hq.1.1.le]) hB_box_meas
    have hwlim_on : IntegrableOn (fun q : ℝ × ℝ ↦ w_lim q.1 q.2) B_box volume :=
      IntegrableOn.of_bound hB_box_fin hw_lim_meas.aestronglyMeasurable M₁
        (ae_of_all _ fun q ↦ abs_le.mpr (hw_lim_bd q.1 q.2))
    have hp_on : IntegrableOn
        (fun q : ℝ × ℝ ↦ |v (φ n) q.1 q.2 - v_lim q.1 q.2| ^ p) B_box volume :=
      IntegrableOn.of_bound hB_box_fin
        ((Real.continuous_rpow_const (q := p)).comp_aestronglyMeasurable
          (hv_on.sub hvlim_on).norm.aestronglyMeasurable)
        ((Real.exp M₁ * (2 * M₁)) ^ p)
        ((ae_restrict_mem hB_box_meas).mono fun q hq ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
          have hv_pos := (hsol (φ n)).1.1.v_pos
            (hAssump (φ n)).2.2.2.2.2.2.2.2.1 q.1 hq.1.1.le q.2
          have hv_eq : v (φ n) q.1 q.2 = Real.exp (fullLogV (v (φ n)) q.1 q.2) := by
            rw [fullLogV_def, Real.exp_log hv_pos]
          have hexp := exp_sub_exp_abs_le (hw_bd (φ n) q.1 hq.1.1.le q.2)
            (abs_le.mpr (hw_lim_bd q.1 q.2))
          rw [hv_eq]
          have h1 := hw_bd (φ n) q.1 hq.1.1.le q.2
          have h2w := abs_le.mpr (hw_lim_bd q.1 q.2)
          have h2 : |Real.exp (fullLogV (v (φ n)) q.1 q.2) - v_lim q.1 q.2| ≤
              Real.exp M₁ * (2 * M₁) := by
            dsimp only [v_lim]
            refine hexp.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
            linarith [abs_sub (fullLogV (v (φ n)) q.1 q.2) (w_lim q.1 q.2)]
          exact Real.rpow_le_rpow (abs_nonneg _) h2 (zero_le_one.trans hp))
    have hbox_eq : (∫ t in (0 : ℝ)..T, ∫ x in (-R)..R,
        |v (φ n) t x - v_lim t x| ^ p) =
        ∫ q in B_box, |v (φ n) q.1 q.2 - v_lim q.1 q.2| ^ p := by
      dsimp only [B_box]
      rw [Measure.volume_eq_prod, setIntegral_prod _ hp_on,
        intervalIntegral.integral_of_le hT.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦
        intervalIntegral.integral_of_le (by linarith : -R ≤ R)
    rw [hbox_eq, ← integral_const_mul]
    refine setIntegral_mono_on hp_on ((hw_on.sub hwlim_on).norm.const_mul C_v)
      hB_box_meas fun q hq ↦ ?_
    have hv_pos := (hsol (φ n)).1.1.v_pos
      (hAssump (φ n)).2.2.2.2.2.2.2.2.1 q.1 hq.1.1.le q.2
    have hv_eq : v (φ n) q.1 q.2 = Real.exp (fullLogV (v (φ n)) q.1 q.2) := by
      rw [fullLogV_def, Real.exp_log hv_pos]
    have hexp := exp_sub_exp_abs_le (hw_bd (φ n) q.1 hq.1.1.le q.2)
      (abs_le.mpr (hw_lim_bd q.1 q.2))
    rw [hv_eq]
    have h1 := hw_bd (φ n) q.1 hq.1.1.le q.2
    have h2w := abs_le.mpr (hw_lim_bd q.1 q.2)
    have h2 : |Real.exp (fullLogV (v (φ n)) q.1 q.2) - v_lim q.1 q.2| ≤
        Real.exp M₁ * (2 * M₁) := by
      dsimp only [v_lim]
      refine hexp.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
      linarith [abs_sub (fullLogV (v (φ n)) q.1 q.2) (w_lim q.1 q.2)]
    refine (rpow_le_rpow_sub_one_mul (abs_nonneg _) h2 hp).trans ?_
    calc (Real.exp M₁ * (2 * M₁)) ^ (p - 1) *
          |Real.exp (fullLogV (v (φ n)) q.1 q.2) - v_lim q.1 q.2|
        ≤ (Real.exp M₁ * (2 * M₁)) ^ (p - 1) *
            (Real.exp M₁ * |fullLogV (v (φ n)) q.1 q.2 - w_lim q.1 q.2|) :=
          mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg (by positivity) _)
      _ = C_v * |fullLogV (v (φ n)) q.1 q.2 - w_lim q.1 q.2| := by
          dsimp only [C_v]; ring

lemma initAssump_v₀_bounds_and_lip {ε μ C₀ : ℝ} {u₀ v₀ : ℝ → ℝ}
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀) :
    Continuous v₀ ∧
    (∀ x, Real.exp (-C₀) ≤ v₀ x ∧ v₀ x ≤ Real.exp C₀) ∧
    (∀ x y, |v₀ x - v₀ y| ≤ (Real.exp C₀ * C₀) * |x - y|) := by
  obtain ⟨_, _, _, _, hv₀_cd, _, _, _, hv₀_pos, _, _, _, _, hw₀_bd⟩ := hAssump
  have hv₀_bd : ∀ x, Real.exp (-C₀) ≤ v₀ x ∧ v₀ x ≤ Real.exp C₀ := fun x ↦ by
    have hw₀ : |Real.log (v₀ x)| ≤ C₀ := by
      linarith [hw₀_bd x, abs_nonneg (deriv (fun y ↦ Real.log (v₀ y)) x)]
    rw [← Real.exp_log (hv₀_pos x)]
    exact ⟨Real.exp_le_exp.mpr (abs_le.mp hw₀).1, Real.exp_le_exp.mpr (abs_le.mp hw₀).2⟩
  have hv₀_diff : Differentiable ℝ v₀ := hv₀_cd.differentiable (by norm_num)
  refine ⟨hv₀_cd.continuous, hv₀_bd, fun x y ↦ ?_⟩
  have hmvt := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ hv₀_diff.differentiableAt)
    (fun z _ ↦ by
      have hlog : HasDerivAt (fun r ↦ Real.log (v₀ r)) (deriv v₀ z / v₀ z) z :=
        (hv₀_diff z).hasDerivAt.log (hv₀_pos z).ne'
      have hdv : deriv v₀ z = v₀ z * deriv (fun r ↦ Real.log (v₀ r)) z := by
        rw [hlog.deriv]
        field_simp [(hv₀_pos z).ne']
      have hdw₀ : |deriv (fun r ↦ Real.log (v₀ r)) z| ≤ C₀ := by
        linarith [hw₀_bd z, abs_nonneg (Real.log (v₀ z))]
      rw [Real.norm_eq_abs, hdv, abs_mul, abs_of_pos (hv₀_pos z)]
      exact mul_le_mul (hv₀_bd z).2 hdw₀ (abs_nonneg _) (Real.exp_pos _).le)
    (mem_univ y) (mem_univ x)
  simpa [Real.norm_eq_abs] using hmvt

private lemma exists_subseq_tendsto_continuousMap_of_lipschitz {K : Type*} [MetricSpace K]
    [CompactSpace K] {M L : ℝ} (hL : 0 ≤ L)
    (g : ℕ → C(K, ℝ))
    (hg_bd : ∀ n (p : K), |g n p| ≤ M)
    (hg_lip : ∀ n (p q : K), |g n p - g n q| ≤ L * dist p q) :
    ∃ (g_lim : C(K, ℝ)) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (g ∘ φ) atTop (𝓝 g_lim) := by
  let ω : ℝ → ℝ := fun r ↦ L * r
  have hω_lim : Tendsto ω (𝓝 0) (𝓝 0) := by
    have h0 : Tendsto (fun r : ℝ ↦ L * r) (𝓝 0) (𝓝 (L * 0)) :=
      (continuous_const.mul continuous_id).continuousAt.tendsto
    rwa [mul_zero] at h0
  let S : Set C(K, ℝ) :=
    {f : C(K, ℝ) | (∀ p, |f p| ≤ M) ∧ ∀ p q, |f p - f q| ≤ ω (dist p q)}
  have hS_eq : Equicontinuous ((↑) : S → K → ℝ) :=
    Metric.equicontinuous_of_continuity_modulus ω hω_lim ((↑) : S → K → ℝ)
      fun p q ⟨_, hf⟩ ↦ hf.2 p q
  have hS_img_eq : ContinuousMap.toFun '' S =
      {h : K → ℝ | (∀ p, |h p| ≤ M) ∧ ∀ p q, |h p - h q| ≤ ω (dist p q)} := by
    ext h
    simp only [mem_image, mem_ofPred_eq, S]
    refine ⟨?_, ?_⟩
    · rintro ⟨f, hf, rfl⟩
      exact hf
    · rintro ⟨hh_bd, hh_lip⟩
      have hh_cont : Continuous h := by
        rw [Metric.continuous_iff]
        intro p ε hε
        refine ⟨ε / (L + 1), div_pos hε (by linarith), fun q hqp ↦ ?_⟩
        rw [Real.dist_eq]
        have hdiv : 0 < ε / (L + 1) := div_pos hε (by linarith)
        calc |h q - h p| ≤ L * dist q p := hh_lip q p
          _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hqp.le hL
          _ < (L + 1) * (ε / (L + 1)) := by nlinarith
          _ = ε := mul_div_cancel₀ ε (by linarith)
      exact ⟨⟨h, hh_cont⟩, ⟨hh_bd, hh_lip⟩, rfl⟩
  have hS_img_compact : IsCompact (ContinuousMap.toFun '' S) := by
    rw [hS_img_eq]
    have hclosed : IsClosed
        {h : K → ℝ | (∀ p, |h p| ≤ M) ∧ ∀ p q, |h p - h q| ≤ ω (dist p q)} := by
      have h1 : IsClosed (⋂ p : K, {h : K → ℝ | h p ∈ Icc (-M) M}) :=
        isClosed_iInter fun p ↦ isClosed_Icc.preimage (continuous_apply p)
      have h2 : IsClosed
          (⋂ p : K, ⋂ q : K, {h : K → ℝ | |h p - h q| ≤ ω (dist p q)}) :=
        isClosed_iInter fun p ↦ isClosed_iInter fun q ↦
          isClosed_le ((continuous_apply p).sub (continuous_apply q)).abs continuous_const
      have heq : {h : K → ℝ | (∀ p, |h p| ≤ M) ∧ ∀ p q, |h p - h q| ≤ ω (dist p q)} =
          (⋂ p : K, {h : K → ℝ | h p ∈ Icc (-M) M}) ∩
          (⋂ p : K, ⋂ q : K, {h : K → ℝ | |h p - h q| ≤ ω (dist p q)}) := by
        ext h
        simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_Icc, abs_le]
      rw [heq]
      exact h1.inter h2
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi (s := fun _ : K ↦ Icc (-M) M) fun _ ↦ isCompact_Icc) hclosed ?_
    intro h hh p _
    exact abs_le.mp (hh.1 p)
  have hS_compact : IsCompact S :=
    ArzelaAscoli.isCompact_of_equicontinuous S hS_img_compact hS_eq
  obtain ⟨g_lim, _, φ, hφ_mono, hφ_lim⟩ :=
    hS_compact.isSeqCompact fun n ↦ (⟨hg_bd n, hg_lip n⟩ : g n ∈ S)
  exact ⟨g_lim, φ, hφ_mono, hφ_lim⟩

lemma exists_subseq_tendsto_L1_loc_of_uniform_lip {a b L : ℝ} (hL : 0 ≤ L)
    (f : ℕ → ℝ → ℝ) (hf_cont : ∀ n, Continuous (f n))
    (hf_bd : ∀ n x, a ≤ f n x ∧ f n x ≤ b)
    (hf_lip : ∀ n x y, |f n x - f n y| ≤ L * |x - y|) :
    ∃ (φ : ℕ → ℕ) (f_lim : ℝ → ℝ),
      StrictMono φ ∧
      Continuous f_lim ∧
      (∀ x, a ≤ f_lim x ∧ f_lim x ≤ b) ∧
      (∀ R > 0, Tendsto (fun n ↦ ∫ x in (-R)..R, |f (φ n) x - f_lim x|) atTop (𝓝 0)) := by
  let M : ℝ := max |a| |b|
  have hf_abs_bd : ∀ n x, |f n x| ≤ M := fun n x ↦ by
    have h1 := hf_bd n x
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
      by linarith [le_abs_self b, le_max_right |a| |b|]⟩
  let mkMap : ∀ k : ℕ, ℕ → C(Icc (-((k : ℝ) + 1)) ((k : ℝ) + 1), ℝ) := fun k m ↦
    ⟨fun p ↦ f m p.1, (hf_cont m).comp continuous_subtype_val⟩
  have hbox_k : ∀ k : ℕ, ∀ σ : ℕ → ℕ, StrictMono σ →
      ∃ (g_k : C(Icc (-((k : ℝ) + 1)) ((k : ℝ) + 1), ℝ)) (θ : ℕ → ℕ),
        StrictMono θ ∧ Tendsto (fun n ↦ mkMap k (σ (θ n))) atTop (𝓝 g_k) := by
    intro k σ _
    have : CompactSpace (Icc (-((k : ℝ) + 1)) ((k : ℝ) + 1)) :=
      isCompact_iff_compactSpace.mp isCompact_Icc
    exact exists_subseq_tendsto_continuousMap_of_lipschitz (M := M) hL (fun n ↦ mkMap k (σ n))
      (fun n p ↦ hf_abs_bd (σ n) p.1)
      (fun n p q ↦ by
        change |f (σ n) p.1 - f (σ n) q.1| ≤ L * dist p.1 q.1
        rw [Real.dist_eq]
        exact hf_lip (σ n) p.1 q.1)
  let chooseLim : ∀ k : ℕ, ∀ σ : ℕ → ℕ, StrictMono σ →
      C(Icc (-((k : ℝ) + 1)) ((k : ℝ) + 1), ℝ) :=
    fun k σ hσ ↦ Classical.choose (hbox_k k σ hσ)
  let chooseSub : ∀ k : ℕ, ∀ σ : ℕ → ℕ, StrictMono σ → (ℕ → ℕ) :=
    fun k σ hσ ↦ Classical.choose (Classical.choose_spec (hbox_k k σ hσ))
  have hchoose_spec : ∀ k : ℕ, ∀ σ : ℕ → ℕ, ∀ hσ : StrictMono σ,
      StrictMono (chooseSub k σ hσ) ∧
      Tendsto (fun n ↦ mkMap k (σ (chooseSub k σ hσ n))) atTop (𝓝 (chooseLim k σ hσ)) :=
    fun k σ hσ ↦ Classical.choose_spec (Classical.choose_spec (hbox_k k σ hσ))
  let step : ∀ k : ℕ, { σ : ℕ → ℕ // StrictMono σ } :=
    Nat.rec
      ⟨chooseSub 0 id strictMono_id, (hchoose_spec 0 id strictMono_id).1⟩
      (fun k prev ↦
        ⟨prev.1 ∘ chooseSub (k + 1) prev.1 prev.2,
          prev.2.comp (hchoose_spec (k + 1) prev.1 prev.2).1⟩)
  let limK : ∀ k : ℕ, C(Icc (-((k : ℝ) + 1)) ((k : ℝ) + 1), ℝ) :=
    Nat.rec
      (chooseLim 0 id strictMono_id)
      (fun k _ ↦ chooseLim (k + 1) (step k).1 (step k).2)
  have hlimK_tendsto : ∀ k : ℕ,
      Tendsto (fun n ↦ mkMap k ((step k).1 n)) atTop (𝓝 (limK k))
    | 0 => (hchoose_spec 0 id strictMono_id).2
    | k + 1 => (hchoose_spec (k + 1) (step k).1 (step k).2).2
  have hsub_of_le : ∀ j k : ℕ, j ≤ k → ∃ α : ℕ → ℕ, StrictMono α ∧
      (step k).1 = (step j).1 ∘ α := by
    intro j k hjk
    induction hjk with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step m _ ih =>
      obtain ⟨α, hα_mono, hα_eq⟩ := ih
      refine ⟨α ∘ chooseSub (m + 1) (step m).1 (step m).2,
        hα_mono.comp (hchoose_spec (m + 1) (step m).1 (step m).2).1, ?_⟩
      ext n
      change (step m).1 (chooseSub (m + 1) (step m).1 (step m).2 n) =
        (step j).1 (α (chooseSub (m + 1) (step m).1 (step m).2 n))
      exact congrFun hα_eq _
  let φ : ℕ → ℕ := fun n ↦ (step n).1 n
  have hφ_mono : StrictMono φ := by
    intro m n hmn
    obtain ⟨α, hα_mono, hα_eq⟩ := hsub_of_le m n hmn.le
    calc (step m).1 m < (step m).1 (α n) := (step m).2 (hmn.trans_le (hα_mono.id_le n))
      _ = (step n).1 n := by rw [hα_eq, Function.comp_apply]
  have hφ_sub_k : ∀ k : ℕ, ∃ β : ℕ → ℕ, StrictMono β ∧
      ∀ n, φ (n + k) = (step k).1 (β n) := by
    intro k
    have hchoose : ∀ n : ℕ, ∃ m : ℕ, (step (n + k)).1 (n + k) = (step k).1 m := fun n ↦ by
      obtain ⟨α, _, hα_eq⟩ := hsub_of_le k (n + k) (Nat.le_add_left k n)
      exact ⟨α (n + k), by rw [hα_eq, Function.comp_apply]⟩
    choose β hβ_eq using hchoose
    refine ⟨β, fun c d hcd ↦ ?_, hβ_eq⟩
    have hlt : (step k).1 (β c) < (step k).1 (β d) := by
      rw [← hβ_eq c, ← hβ_eq d]
      exact hφ_mono (Nat.add_lt_add_right hcd k)
    exact (step k).2.lt_iff_lt.mp hlt
  have hbox_conv_k : ∀ (k : ℕ) (x : ℝ) (hx : x ∈ Icc (-((k : ℝ) + 1)) ((k : ℝ) + 1)),
      Tendsto (fun n ↦ f (φ n) x) atTop (𝓝 (limK k ⟨x, hx⟩)) := by
    intro k x hx
    have : CompactSpace (Icc (-((k : ℝ) + 1)) ((k : ℝ) + 1)) :=
      isCompact_iff_compactSpace.mp isCompact_Icc
    obtain ⟨β, hβ_mono, hβ_eq⟩ := hφ_sub_k k
    rw [← tendsto_add_atTop_iff_nat k, Metric.tendsto_atTop]
    intro η hη
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ((hlimK_tendsto k).comp hβ_mono.tendsto_atTop) η hη
    refine ⟨N, fun n hn ↦ ?_⟩
    have hd := hN n hn
    rw [ContinuousMap.dist_lt_iff hη] at hd
    have hpt := hd ⟨x, hx⟩
    dsimp only [Function.comp_def, mkMap] at hpt
    rwa [← hβ_eq n] at hpt
  let idxOf : ℝ → ℕ := fun x ↦ Nat.ceil |x|
  have hmem_idx : ∀ x : ℝ, x ∈ Icc (-((idxOf x : ℝ) + 1)) ((idxOf x : ℝ) + 1) := fun x ↦ by
    have hceil : |x| ≤ (idxOf x : ℝ) := Nat.le_ceil _
    exact abs_le.mp (by linarith)
  let f_lim : ℝ → ℝ := fun x ↦ limK (idxOf x) ⟨x, hmem_idx x⟩
  have hpt_lim : ∀ x : ℝ, Tendsto (fun n ↦ f (φ n) x) atTop (𝓝 (f_lim x)) :=
    fun x ↦ hbox_conv_k (idxOf x) x (hmem_idx x)
  have hagree_k : ∀ (k : ℕ) (x : ℝ) (hx : x ∈ Icc (-((k : ℝ) + 1)) ((k : ℝ) + 1)),
      f_lim x = limK k ⟨x, hx⟩ := fun k x hx ↦
    tendsto_nhds_unique (hpt_lim x) (hbox_conv_k k x hx)
  have hf_lim_bd : ∀ x, a ≤ f_lim x ∧ f_lim x ≤ b := fun x ↦
    ⟨ge_of_tendsto (hpt_lim x) (Eventually.of_forall fun n ↦ (hf_bd (φ n) x).1),
     le_of_tendsto (hpt_lim x) (Eventually.of_forall fun n ↦ (hf_bd (φ n) x).2)⟩
  have hf_lim_lip : ∀ x y : ℝ, |f_lim x - f_lim y| ≤ L * |x - y| := fun x y ↦
    le_of_tendsto (((hpt_lim x).sub (hpt_lim y)).abs)
      (Eventually.of_forall fun n ↦ hf_lip (φ n) x y)
  have hf_lim_cont : Continuous f_lim := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / (L + 1), div_pos hε (by linarith), fun y hyx ↦ ?_⟩
    rw [Real.dist_eq] at hyx ⊢
    have hdiv : 0 < ε / (L + 1) := div_pos hε (by linarith)
    calc |f_lim y - f_lim x| ≤ L * |y - x| := hf_lim_lip y x
      _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hyx.le hL
      _ < (L + 1) * (ε / (L + 1)) := by nlinarith
      _ = ε := mul_div_cancel₀ ε (by linarith)
  refine ⟨φ, f_lim, hφ_mono, hf_lim_cont, hf_lim_bd, fun R hR ↦ ?_⟩
  let k : ℕ := Nat.ceil R
  have hkR : R ≤ (k : ℝ) + 1 := (Nat.le_ceil R).trans (by linarith)
  have : CompactSpace (Icc (-((k : ℝ) + 1)) ((k : ℝ) + 1)) :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨β, hβ_mono, hβ_eq⟩ := hφ_sub_k k
  rw [Metric.tendsto_atTop]
  intro η hη
  let δ : ℝ := η / (2 * R + 1)
  have hδ : 0 < δ := div_pos hη (by positivity)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp
    ((hlimK_tendsto k).comp hβ_mono.tendsto_atTop) δ hδ
  refine ⟨N₀ + k, fun n hn ↦ ?_⟩
  have hn_sub : n - k + k = n := Nat.sub_add_cancel (by omega)
  have hdist := hN₀ (n - k) (by omega)
  rw [ContinuousMap.dist_lt_iff hδ] at hdist
  have hpt : ∀ x ∈ Icc (-R) R, |f (φ n) x - f_lim x| ≤ δ := fun x hx ↦ by
    have hxk : x ∈ Icc (-((k : ℝ) + 1)) ((k : ℝ) + 1) := ⟨by linarith [hx.1], hx.2.trans hkR⟩
    have hd := hdist ⟨x, hxk⟩
    dsimp only [Function.comp_def, mkMap] at hd
    rw [← hβ_eq (n - k), hn_sub, ← hagree_k k x hxk, Real.dist_eq] at hd
    exact hd.le
  have hle_int : (∫ x in (-R)..R, |f (φ n) x - f_lim x|) ≤ 2 * R * δ := by
    have hcont_abs : Continuous (fun x ↦ |f (φ n) x - f_lim x|) :=
      ((hf_cont (φ n)).sub hf_lim_cont).abs
    have h1 := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -R ≤ R)
      (hcont_abs.intervalIntegrable (-R) R) intervalIntegrable_const hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    linarith
  have hnn_int : 0 ≤ ∫ x in (-R)..R, |f (φ n) x - f_lim x| :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ abs_nonneg _
  have hlt_η : 2 * R * δ < η := by
    dsimp only [δ]
    rw [mul_div_assoc', div_lt_iff₀ (by positivity : 0 < 2 * R + 1)]
    nlinarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_int]
  exact hle_int.trans_lt hlt_η

/-- Strong $L^p_{\mathrm{loc}}((0, \infty) \times \mathbb{R})$ precompactness of
$w_{\varepsilon_n} = \ln v_{\varepsilon_n}$ and $v_{\varepsilon_n}$ for all $1 \le p < \infty$
directly from `IsDiffSol` and `IsFullInitAssump` (`\label{lm:vepscompact}`, Lemma 5). -/
theorem exists_subseq_tendsto_L1_fullLogV_of_isDiffSol {μ C₀ : ℝ}
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n ∧ ε n ≤ 1)
    {u₀ v₀ : ℕ → ℝ → ℝ} {u v : ℕ → ℝ → ℝ → ℝ}
    (hsol : ∀ n, IsDiffSol (ε n) μ (u₀ n) (v₀ n) (u n) (v n))
    (hAssump : ∀ n, IsFullInitAssump (ε n) μ C₀ (u₀ n) (v₀ n)) :
    let B₀ : ℝ := Real.exp C₀ + μ * C₀ + 2 * C₀
    let M₁ : ℝ := max C₀ ((B₀ + 1) / μ)
    ∃ (φ : ℕ → ℕ) (w_lim v_lim : ℝ → ℝ → ℝ),
      StrictMono φ ∧
      Measurable (Function.uncurry w_lim) ∧
      Measurable (Function.uncurry v_lim) ∧
      (∀ t x, -M₁ ≤ w_lim t x ∧ w_lim t x ≤ M₁) ∧
      (∀ t x, v_lim t x = Real.exp (w_lim t x)) ∧
      (∀ T > 0, ∀ R > 0, ∀ p : ℝ, 1 ≤ p →
        Tendsto (fun n ↦ ∫ t in (0 : ℝ)..T, ∫ x in (-R)..R,
          |fullLogV (v (φ n)) t x - w_lim t x| ^ p) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ ∫ t in (0 : ℝ)..T, ∫ x in (-R)..R,
          |v (φ n) t x - v_lim t x| ^ p) atTop (𝓝 0)) := by
  intro B₀ M₁
  have hv₀_prop (n : ℕ) := initAssump_v₀_bounds_and_lip (hAssump n)
  have hC₀ : 0 < C₀ := (hAssump 0).2.2.1
  have hL_nn : 0 ≤ Real.exp C₀ * C₀ := mul_nonneg (Real.exp_pos _).le hC₀.le
  obtain ⟨φ₀, v₀_lim, hφ₀_mono, hv₀_lim_cont, hv₀_lim_bd, hv₀_lim_conv⟩ :=
    exists_subseq_tendsto_L1_loc_of_uniform_lip hL_nn v₀
      (fun n ↦ (hv₀_prop n).1) (fun n ↦ (hv₀_prop n).2.1) (fun n ↦ (hv₀_prop n).2.2)
  let u_ext : ℕ → ℝ → ℝ → ℝ := fun n ↦
    Papers.arxiv_2209_00100.smoothPastExtend (ε (φ₀ n)) μ (u₀ (φ₀ n)) (v₀ (φ₀ n)) (u (φ₀ n))
  have hsol_hc : ∀ n,
      IsSmoothHopfColeSol (ε (φ₀ n)) μ (u₀ (φ₀ n)) (v₀ (φ₀ n)) (u_ext n) (v (φ₀ n)) :=
    fun n ↦ (hsol (φ₀ n)).isSmoothHopfColeSol_smoothPastExtend (hAssump (φ₀ n))
  obtain ⟨φ₁, w_lim, v_lim, hφ₁_mono, hw_meas, hv_meas, hw_bd, hv_eq, hwv_conv⟩ :=
    exists_subseq_tendsto_L1_fullLogV (fun n ↦ hε (φ₀ n)) hsol_hc (fun n ↦ hAssump (φ₀ n))
      hv₀_lim_cont.measurable hv₀_lim_bd hv₀_lim_conv
  exact ⟨φ₀ ∘ φ₁, w_lim, v_lim, hφ₀_mono.comp hφ₁_mono, hw_meas, hv_meas, hw_bd, hv_eq,
    hwv_conv⟩

end

end Papers.arxiv_2209_00100
