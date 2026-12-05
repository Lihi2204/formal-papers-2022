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

public import Papers.arxiv_2209_00100.FullSystemBounds
public import Papers.arxiv_2209_00100.HopfColeInteriorSmooth

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2209_00100.LinearHeatDuhamel
import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.WholeLine

/-!
# Interior Velocity Smoothness for the Hopf-Cole Transformation

Interior $C^2$ spatial regularity, temporal differentiability, and the differentiated viscous
Eikonal PDE for the Hopf--Cole velocity $\psi_\varepsilon(t, x) = \partial_t \varphi_\varepsilon(t,
x) = \varepsilon \partial_t u_\varepsilon(t, x) / u_\varepsilon(t, x)$ associated with classical
solutions `IsDiffSol` of the nutrient-consumption system (`arXiv:2209.00100`).

## Main declarations

- `Papers.arxiv_2209_00100.isDiffSol_hopfCole_interior_smooth`: for strictly positive $C^2$
  bounded globally Lipschitz initial data $(u_0, v_0)$ with bounded first and second spatial
  derivatives of $v_0$, the Hopf--Cole velocity $\psi(t, x) = \partial_t(\varepsilon \ln u(t, x))$
  belongs to $C^2(\mathbb{R})$ for every $t > 0$, is differentiable in $t > 0$ at every $x$, and
  satisfies $\partial_t \psi = \varepsilon \partial_{xx} \psi + 2 \partial_x \varphi \, \partial_x
  \psi - u v$.
- `Papers.arxiv_2209_00100.IsDiffSol.hopfCole_interior_smooth_of_initAssump`: specialization to
  initial data satisfying `IsFullInitAssump`.

## Source correspondence

Reference: `NutrientConsume_dim1_29_8.tex` (`arXiv:2209.00100`).

- `eq:full`, `sec:full` (`\eqref{eq:phieps}`) —
  `Papers.arxiv_2209_00100.isDiffSol_hopfCole_interior_smooth`,
  `Papers.arxiv_2209_00100.IsDiffSol.hopfCole_interior_smooth_of_initAssump`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2209_00100

open Filter Function MeasureTheory Metric Set TauCeti TauCeti.PDE
open scoped ENNReal Interval NNReal Topology

noncomputable section

private lemma contDiff_two_deriv_one' {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (deriv f) := by
  have hf' : ContDiff ℝ (1 + 1) f := hf
  exact (contDiff_succ_iff_deriv.mp hf').2.2

private lemma contDiff_three_deriv_two' {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) :
    ContDiff ℝ 2 (deriv f) := by
  rw [show (3 : WithTop ℕ∞) = (2 : ℕ) + 1 by norm_num, contDiff_succ_iff_deriv] at hf
  exact hf.2.2

private lemma lipschitzWith_of_contDiff_one_bd {f : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ContDiff ℝ 1 f) (hd : ∀ y, |deriv f y| ≤ M) : LipschitzWith M.toNNReal f :=
  lipschitzWith_of_nnNorm_deriv_le (hf.differentiable one_ne_zero) fun y ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal _ hM]
    exact hd y

private lemma deriv_deriv_add_of_contDiff' {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : ℝ) :
    deriv (deriv (f + g)) x = deriv (deriv f) x + deriv (deriv g) x := by
  have h1 : deriv (f + g) = fun y ↦ deriv f y + deriv g y := funext fun y ↦
    (((hf.differentiable (by norm_num) y).hasDerivAt).add
      ((hg.differentiable (by norm_num) y).hasDerivAt)).deriv
  rw [h1]
  exact (((contDiff_two_deriv_one' hf).differentiable one_ne_zero x).hasDerivAt.add
    ((contDiff_two_deriv_one' hg).differentiable one_ne_zero x).hasDerivAt).deriv

private lemma deriv_deriv_sub_of_contDiff' {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : ℝ) :
    deriv (deriv (f - g)) x = deriv (deriv f) x - deriv (deriv g) x := by
  have h1 : deriv (f - g) = fun y ↦ deriv f y - deriv g y := funext fun y ↦
    (((hf.differentiable (by norm_num) y).hasDerivAt).sub
      ((hg.differentiable (by norm_num) y).hasDerivAt)).deriv
  rw [h1]
  exact (((contDiff_two_deriv_one' hf).differentiable one_ne_zero x).hasDerivAt.sub
    ((contDiff_two_deriv_one' hg).differentiable one_ne_zero x).hasDerivAt).deriv

private lemma deriv_deriv_smul_of_contDiff' (c : ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (x : ℝ) :
    deriv (deriv (c • f)) x = c * deriv (deriv f) x := by
  have h1 : deriv (c • f) = fun y ↦ c * deriv f y := funext fun y ↦
    ((hf.differentiable (by norm_num) y).hasDerivAt.const_mul c).deriv
  rw [h1]
  exact ((contDiff_two_deriv_one' hf).differentiable one_ne_zero x).hasDerivAt.const_mul c |>.deriv

private lemma intervalIntegral_deriv_eq_sub_of_integrable {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hf_cont : ContinuousOn f (Icc 0 T))
    (hf_diff : ∀ s ∈ Ioo 0 T, DifferentiableAt ℝ f s)
    (hdf_int : IntervalIntegrable (deriv f) volume 0 T) :
    (∫ s in (0 : ℝ)..T, deriv f s) = f T - f 0 := by
  let δ : ℕ → ℝ := fun n ↦ T / ((n : ℝ) + 2)
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ div_pos hT (by positivity)
  have hδ_lt : ∀ n, δ n < T := fun n ↦
    div_lt_self hT (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
  have hftc_n : ∀ n : ℕ, (∫ s in δ n..T, deriv f s) = f T - f (δ n) := fun n ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (hδ_lt n).le
      (hf_cont.mono (Icc_subset_Icc_left (hδ_pos n).le))
      (fun s hs ↦ (hf_diff s ⟨(hδ_pos n).trans hs.1, hs.2⟩).hasDerivAt)
      (hdf_int.mono_set (by
        rw [uIcc_of_le (hδ_lt n).le, uIcc_of_le hT.le]
        exact Icc_subset_Icc_left (hδ_pos n).le))
  have hδ_lim : Tendsto δ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hrhs_lim : Tendsto (fun n : ℕ ↦ f T - f (δ n)) atTop (𝓝 (f T - f 0)) := by
    have hδ_within : Tendsto δ atTop (𝓝[Icc 0 T] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hδ_lim
        (Eventually.of_forall fun n ↦ ⟨(hδ_pos n).le, (hδ_lt n).le⟩)
    exact tendsto_const_nhds.sub ((hf_cont 0 ⟨le_rfl, hT.le⟩).tendsto.comp hδ_within)
  have hdf_int_on : IntegrableOn (deriv f) (Ioc 0 T) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp hdf_int
  have hdf_meas : AEStronglyMeasurable (deriv f) (volume.restrict (Ioc 0 T)) :=
    hdf_int_on.aestronglyMeasurable
  have hlhs_eq : ∀ n : ℕ,
      (∫ s in δ n..T, deriv f s) = ∫ s in Ioc 0 T, Set.indicator (Ioc (δ n) T) (deriv f) s := by
    intro n
    rw [intervalIntegral.integral_of_le (hδ_lt n).le, setIntegral_indicator measurableSet_Ioc]
    have hinter : Ioc (0 : ℝ) T ∩ Ioc (δ n) T = Ioc (δ n) T := by
      ext s; simp only [mem_inter_iff, mem_Ioc]
      exact ⟨fun ⟨_, hs⟩ ↦ hs, fun hs ↦ ⟨⟨(hδ_pos n).trans hs.1, hs.2⟩, hs⟩⟩
    rw [hinter]
  have hlhs_lim : Tendsto (fun n ↦ ∫ s in δ n..T, deriv f s) atTop
      (𝓝 (∫ s in (0 : ℝ)..T, deriv f s)) := by
    simp_rw [hlhs_eq]
    rw [intervalIntegral.integral_of_le hT.le]
    refine tendsto_integral_of_dominated_convergence (fun s ↦ ‖deriv f s‖)
      (fun n ↦ hdf_meas.indicator measurableSet_Ioc) hdf_int_on.norm
      (fun n ↦ ae_of_all _ fun s ↦ norm_indicator_le_norm_self (deriv f) s) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hev : ∀ᶠ n in atTop, s ∈ Ioc (δ n) T := by
      filter_upwards [hδ_lim.eventually (gt_mem_nhds hs.1)] with n hn
      exact ⟨hn, hs.2⟩
    exact tendsto_const_nhds.congr' (hev.mono fun n hn ↦ (Set.indicator_of_mem hn _).symm)
  exact tendsto_nhds_unique (hlhs_lim.congr' (Eventually.of_forall hftc_n)) hrhs_lim

private lemma continuousOn_intervalIntegral_of_bd_lip {T' Mq Lq : ℝ} (hT' : 0 < T')
    (hMq : 0 ≤ Mq) (hLq : 0 ≤ Lq) {q : ℝ → ℝ → ℝ}
    (hq_cont : ContinuousOn (Function.uncurry q) (Icc 0 T' ×ˢ univ))
    (hq_bd : ∀ s ∈ Icc 0 T', ∀ y, |q s y| ≤ Mq)
    (hq_lip : ∀ s ∈ Icc 0 T', ∀ x y, |q s x - q s y| ≤ Lq * |x - y|) :
    ContinuousOn (Function.uncurry fun τ y ↦ ∫ s in (0 : ℝ)..τ, q s y) (Icc 0 T' ×ˢ univ) := by
  have hq_slice : ∀ y, ContinuousOn (fun s ↦ q s y) (Icc 0 T') := fun y ↦
    hq_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs ↦ ⟨hs, mem_univ y⟩
  have hq_int : ∀ y {a b : ℝ}, a ∈ Icc 0 T' → b ∈ Icc 0 T' →
      IntervalIntegrable (fun s ↦ q s y) volume a b := fun y {a b} ha hb ↦
    ((hq_slice y).mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable
  rw [Metric.continuousOn_iff]
  intro ⟨τ₀, y₀⟩ ⟨hτ₀, _⟩ δ hδ
  set D : ℝ := Mq + T' * Lq + 1
  have hD : 0 < D := by positivity
  refine ⟨δ / D, div_pos hδ hD, fun ⟨τ, y⟩ ⟨hτ, _⟩ hdist ↦ ?_⟩
  have h1 : |(∫ s in (0 : ℝ)..τ, q s y) - (∫ s in (0 : ℝ)..τ₀, q s y)| ≤ Mq * |τ - τ₀| := by
    rw [intervalIntegral.integral_interval_sub_left
      (hq_int y ⟨le_rfl, hT'.le⟩ hτ) (hq_int y ⟨le_rfl, hT'.le⟩ hτ₀), ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    have hs' : s ∈ Icc 0 T' := uIcc_subset_Icc hτ₀ hτ (uIoc_subset_uIcc hs)
    rw [Real.norm_eq_abs]; exact hq_bd s hs' y
  have h2 : |(∫ s in (0 : ℝ)..τ₀, q s y) - (∫ s in (0 : ℝ)..τ₀, q s y₀)| ≤
      T' * Lq * |y - y₀| := by
    rw [← intervalIntegral.integral_sub (hq_int y ⟨le_rfl, hT'.le⟩ hτ₀)
      (hq_int y₀ ⟨le_rfl, hT'.le⟩ hτ₀), ← Real.norm_eq_abs]
    have hmono : (∫ s in (0 : ℝ)..τ₀, ‖q s y - q s y₀‖) ≤ ∫ _ in (0 : ℝ)..τ₀, Lq * |y - y₀| := by
      refine intervalIntegral.integral_mono_on hτ₀.1
        ((hq_int y ⟨le_rfl, hT'.le⟩ hτ₀).sub (hq_int y₀ ⟨le_rfl, hT'.le⟩ hτ₀)).norm
        intervalIntegrable_const fun s hs ↦ ?_
      rw [Real.norm_eq_abs]
      exact hq_lip s ⟨hs.1, hs.2.trans hτ₀.2⟩ y y₀
    refine (intervalIntegral.norm_integral_le_integral_norm hτ₀.1).trans (hmono.trans ?_)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    calc τ₀ * (Lq * |y - y₀|) ≤ T' * (Lq * |y - y₀|) :=
          mul_le_mul_of_nonneg_right hτ₀.2 (by positivity)
      _ = T' * Lq * |y - y₀| := by ring
  have hτ_d : |τ - τ₀| < δ / D := (le_max_left _ _).trans_lt hdist
  have hy_d : |y - y₀| < δ / D := (le_max_right _ _).trans_lt hdist
  rw [Real.dist_eq]
  calc |(∫ s in (0 : ℝ)..τ, q s y) - (∫ s in (0 : ℝ)..τ₀, q s y₀)|
      ≤ |(∫ s in (0 : ℝ)..τ, q s y) - (∫ s in (0 : ℝ)..τ₀, q s y)| +
          |(∫ s in (0 : ℝ)..τ₀, q s y) - (∫ s in (0 : ℝ)..τ₀, q s y₀)| := abs_sub_le _ _ _
    _ ≤ Mq * |τ - τ₀| + T' * Lq * |y - y₀| := add_le_add h1 h2
    _ ≤ Mq * (δ / D) + T' * Lq * (δ / D) :=
        add_le_add (mul_le_mul_of_nonneg_left hτ_d.le hMq)
          (mul_le_mul_of_nonneg_left hy_d.le (mul_nonneg hT'.le hLq))
    _ < D * (δ / D) := by have h0 : 0 < δ / D := div_pos hδ hD; dsimp only [D]; nlinarith
    _ = δ := mul_div_cancel₀ δ hD.ne'

private lemma integral_pow_div_factorial_mul' {L : ℝ} (hL : L ≠ 0) (k : ℕ) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, L * ((L * s) ^ k / (k.factorial : ℝ))) =
      (L * t) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun r ↦ (L * r) ^ (k + 1) / ((k + 1).factorial : ℝ))
        (L * ((L * s) ^ k / (k.factorial : ℝ))) s := fun s _ ↦ by
    have h1 := (((hasDerivAt_id s).const_mul L).pow (k + 1)).div_const ((k + 1).factorial : ℝ)
    refine h1.congr_deriv ?_
    rw [Nat.factorial_succ, id_eq]; push_cast; field_simp
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 t)

private lemma diff_eq_zero_step {T' ε μ B_u Bv0 B L : ℝ} (_hT' : 0 < T') (hε : 0 < ε)
    (hBu : 0 ≤ B_u) (hBv0 : 0 ≤ Bv0) (hB0 : 0 ≤ B) (hLpos : 0 < L)
    (hL_sq : Real.exp (ε⁻¹ * (Bv0 + |μ|) * T') * ε⁻¹ * B_u * Bv0 ≤ L ^ 2)
    (t₀ : ℝ) {u v D : ℝ → ℝ → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ univ))
    (hv_cont : ContinuousOn (Function.uncurry v) (Ici 0 ×ˢ univ))
    (hu_bd : ∀ s ∈ Icc 0 (t₀ + T'), ∀ y, |u s y| ≤ B_u)
    (hv_bd : ∀ s ∈ Icc 0 (t₀ + T'), ∀ y, |v s y| ≤ Bv0)
    (ht₀_pos : 0 < t₀)
    (hD_cont : ContinuousOn (Function.uncurry D) (Icc 0 T' ×ˢ univ))
    (hD_bd : ∀ τ ∈ Icc 0 T', ∀ y, |D τ y| ≤ B)
    (hD_0 : ∀ y, D 0 y = 0)
    (hD_cd2 : ∀ τ ∈ Ioo 0 T', ContDiff ℝ 2 (D τ))
    (hD_diff_t : ∀ τ ∈ Ioo 0 T', ∀ y, DifferentiableAt ℝ (fun r ↦ D r y) τ)
    (hD_pde : ∀ τ ∈ Ioo 0 T', ∀ y,
      deriv (fun r ↦ D r y) τ - ε * deriv (deriv (D τ)) y - ε⁻¹ * (v (t₀ + τ) y - μ) * D τ y =
        ε⁻¹ * ∫ s in (0 : ℝ)..τ, D s y * u (t₀ + s) y * v (t₀ + s) y)
    (n : ℕ)
    (hn : ∀ τ ∈ Icc 0 T', ∀ y, |D τ y| ≤ B * (L * τ) ^ (2 * n) / ((2 * n).factorial : ℝ)) :
    ∀ τ ∈ Icc 0 T', ∀ y, |D τ y| ≤ B * (L * τ) ^ (2 * (n + 1)) /
      ((2 * (n + 1)).factorial : ℝ) := by
  set γ : ℝ := ε⁻¹ * (Bv0 + |μ|)
  have hγ0 : 0 ≤ γ := by positivity
  set A : ℝ := ε⁻¹ * B_u * Bv0 * B / L ^ 2
  have hA0 : 0 ≤ A := by positivity
  let Ψ : ℝ → ℝ → ℝ := fun τ _ ↦
    Real.exp (γ * τ) * (A * (L * τ) ^ (2 * n + 2) / ((2 * n + 2).factorial : ℝ))
  have hΨ_cont : ContinuousOn (Function.uncurry Ψ) (Icc 0 T' ×ˢ univ) := by
    change ContinuousOn (fun p : ℝ × ℝ ↦
      Real.exp (γ * p.1) * (A * (L * p.1) ^ (2 * n + 2) / ((2 * n + 2).factorial : ℝ))) _
    exact (by fun_prop : Continuous _).continuousOn
  have hΨ_nonneg : ∀ τ ∈ Icc 0 T', ∀ y, 0 ≤ Ψ τ y := fun τ hτ _ ↦ by
    dsimp only [Ψ]
    have hlt : 0 ≤ L * τ := mul_nonneg hLpos.le hτ.1
    positivity
  have hΨ_deriv : ∀ τ ∈ Ioo 0 T', ∀ y,
      HasDerivAt (fun r ↦ Ψ r y)
        (γ * Ψ τ y + Real.exp (γ * τ) *
          (A * L * (L * τ) ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ))) τ := fun τ _ y ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ Real.exp (γ * r)) (γ * Real.exp (γ * τ)) τ := by
      simpa [mul_comm] using ((hasDerivAt_id τ).const_mul γ).exp
    have h2 : HasDerivAt
        (fun r : ℝ ↦ A * (L * r) ^ (2 * n + 2) / ((2 * n + 2).factorial : ℝ))
        (A * L * (L * τ) ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) τ := by
      have hp := ((((hasDerivAt_id τ).const_mul L).pow (2 * n + 2)).const_mul A).div_const
        ((2 * n + 2).factorial : ℝ)
      refine hp.congr_deriv ?_
      rw [show 2 * n + 2 = (2 * n + 1) + 1 by ring, Nat.factorial_succ, id_eq]
      push_cast; field_simp
    refine (h1.mul h2).congr_deriv ?_
    dsimp only [Ψ]; ring
  have hrhs_bd : ∀ τ ∈ Icc 0 T', ∀ y,
      |ε⁻¹ * ∫ s in (0 : ℝ)..τ, D s y * u (t₀ + s) y * v (t₀ + s) y| ≤
        A * L * (L * τ) ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) := fun τ hτ y ↦ by
    have hD_slice : ContinuousOn (fun s ↦ D s y) (Icc 0 T') :=
      hD_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs ↦ ⟨hs, mem_univ y⟩
    have hu_slice : ContinuousOn (fun s ↦ u (t₀ + s) y) (Icc 0 T') :=
      hu_cont.comp ((continuous_const.add continuous_id).prodMk continuous_const).continuousOn
        fun s hs ↦ ⟨add_nonneg ht₀_pos.le hs.1, mem_univ y⟩
    have hv_slice : ContinuousOn (fun s ↦ v (t₀ + s) y) (Icc 0 T') :=
      hv_cont.comp ((continuous_const.add continuous_id).prodMk continuous_const).continuousOn
        fun s hs ↦ ⟨add_nonneg ht₀_pos.le hs.1, mem_univ y⟩
    have hint_c : ContinuousOn (fun s ↦ D s y * u (t₀ + s) y * v (t₀ + s) y) (Icc 0 τ) :=
      ((hD_slice.mul hu_slice).mul hv_slice).mono (Icc_subset_Icc_right hτ.2)
    have hint_ii : IntervalIntegrable
        (fun s ↦ D s y * u (t₀ + s) y * v (t₀ + s) y) volume 0 τ :=
      hint_c.intervalIntegrable_of_Icc hτ.1
    have hmono : (∫ s in (0 : ℝ)..τ, ‖D s y * u (t₀ + s) y * v (t₀ + s) y‖) ≤
        ∫ s in (0 : ℝ)..τ, B_u * Bv0 * (B * (L * s) ^ (2 * n) / ((2 * n).factorial : ℝ)) := by
      refine intervalIntegral.integral_mono_on hτ.1 hint_ii.norm
        (Continuous.intervalIntegrable (by fun_prop) 0 τ) fun s hs ↦ ?_
      have hs' : s ∈ Icc 0 T' := ⟨hs.1, hs.2.trans hτ.2⟩
      have hts : t₀ + s ∈ Icc 0 (t₀ + T') := ⟨by linarith [hs.1], by linarith [hs.2, hτ.2]⟩
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have h1 : |D s y| ≤ B * (L * s) ^ (2 * n) / ((2 * n).factorial : ℝ) := hn s hs' y
      have h2 : |u (t₀ + s) y| ≤ B_u := hu_bd (t₀ + s) hts y
      have h3 : |v (t₀ + s) y| ≤ Bv0 := hv_bd (t₀ + s) hts y
      calc |D s y| * |u (t₀ + s) y| * |v (t₀ + s) y|
          ≤ (B * (L * s) ^ (2 * n) / ((2 * n).factorial : ℝ)) * B_u * Bv0 :=
            mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (by
              have : 0 ≤ L * s := mul_nonneg hLpos.le hs.1
              positivity)) h3 (abs_nonneg _) (by
                have : 0 ≤ L * s := mul_nonneg hLpos.le hs.1
                positivity)
        _ = B_u * Bv0 * (B * (L * s) ^ (2 * n) / ((2 * n).factorial : ℝ)) := by ring
    have hI_le : |∫ s in (0 : ℝ)..τ, D s y * u (t₀ + s) y * v (t₀ + s) y| ≤
        B_u * Bv0 * (B / L) * (L * τ) ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) := by
      rw [← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_integral_norm hτ.1).trans (hmono.trans_eq ?_)
      have hfac : ∀ s : ℝ,
          B_u * Bv0 * (B * (L * s) ^ (2 * n) / ((2 * n).factorial : ℝ)) =
            (B_u * Bv0 * (B / L)) * (L * ((L * s) ^ (2 * n) / ((2 * n).factorial : ℝ))) :=
        fun s ↦ by field_simp [hLpos.ne']
      rw [intervalIntegral.integral_congr (fun s _ ↦ hfac s),
        intervalIntegral.integral_const_mul, integral_pow_div_factorial_mul' hLpos.ne' (2 * n) τ]
      ring
    rw [abs_mul, abs_of_pos (inv_pos.mpr hε)]
    calc ε⁻¹ * |∫ s in (0 : ℝ)..τ, D s y * u (t₀ + s) y * v (t₀ + s) y|
        ≤ ε⁻¹ * (B_u * Bv0 * (B / L) * (L * τ) ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hI_le (inv_nonneg.mpr hε.le)
      _ = A * L * (L * τ) ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) := by
          dsimp only [A]; field_simp [hLpos.ne']
  have hcmp_aux : ∀ sg : ℝ, sg = 1 ∨ sg = -1 →
      ∀ ⦃τ⦄, τ ∈ Icc 0 T' → ∀ y, sg * D τ y ≤ Ψ τ y := by
    intro sg hsg
    refine le_of_deriv_sub_mul_deriv_deriv_add_mul_deriv_add_mul_le_of_le_initial
      (a := fun _ _ ↦ ε) (b := fun _ _ ↦ 0) (c := fun τ y ↦ ε⁻¹ * (v (t₀ + τ) y - μ))
      (u := fun τ y ↦ sg * D τ y) (v := Ψ) (T := T') (Lam := ε) (β := 0) (γ := γ)
      (fun _ _ _ ↦ hε.le)
      (fun _ _ y ↦ le_mul_of_one_le_right hε.le (by linarith [sq_nonneg y]))
      (fun _ _ _ ↦ by simp)
      (fun τ hτ y ↦ mul_le_mul_of_nonneg_left
        (by
          have hτ_cc : t₀ + τ ∈ Icc 0 (t₀ + T') := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
          linarith [(abs_le.mp (hv_bd (t₀ + τ) hτ_cc y)).2, neg_abs_le μ])
        (inv_nonneg.mpr hε.le))
      (continuousOn_const.mul hD_cont) hΨ_cont
      ⟨B, by
        rintro _ ⟨⟨τ, y⟩, hτ, rfl⟩
        simp only [Function.uncurry_apply_pair, Pi.sub_apply]
        have h1 : sg * D τ y ≤ |D τ y| := by
          rcases hsg with rfl | rfl
          · rw [one_mul]; exact le_abs_self _
          · rw [neg_one_mul]; exact neg_le_abs _
        linarith [hD_bd τ hτ.1 y, hΨ_nonneg τ hτ.1 y]⟩
      (fun τ hτ y ↦ (contDiff_const.mul (hD_cd2 τ hτ)).contDiffAt)
      (fun _ _ _ ↦ contDiffAt_const)
      (fun τ hτ y ↦ (hD_diff_t τ hτ y).const_mul sg)
      (fun τ hτ y ↦ (hΨ_deriv τ hτ y).differentiableAt)
      (fun τ hτ y ↦ ?_)
      (fun y ↦ by simp [hD_0 y, Ψ])
    have hτcc : τ ∈ Icc 0 T' := Ioo_subset_Icc_self hτ
    have hdt_w : deriv (fun r ↦ sg * D r y) τ = sg * deriv (fun r ↦ D r y) τ :=
      ((hD_diff_t τ hτ y).hasDerivAt.const_mul sg).deriv
    have hdx2_w : deriv (deriv (fun z ↦ sg * D τ z)) y = sg * deriv (deriv (D τ)) y := by
      change deriv (deriv (sg • D τ)) y = _
      exact deriv_deriv_smul_of_contDiff' sg (hD_cd2 τ hτ) y
    have hΨ0 : deriv (fun r ↦ Ψ r y) τ -
        (ε * deriv (deriv (Ψ τ)) y + 0 * deriv (Ψ τ) y +
          ε⁻¹ * (v (t₀ + τ) y - μ) * Ψ τ y) =
        (γ - ε⁻¹ * (v (t₀ + τ) y - μ)) * Ψ τ y + Real.exp (γ * τ) *
          (A * L * (L * τ) ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) := by
      have hdz : deriv (Ψ τ) y = 0 := by change deriv (fun _ : ℝ ↦ Ψ τ y) y = 0; simp
      have hdzz : deriv (deriv (Ψ τ)) y = 0 := by
        have hfun : deriv (Ψ τ) = fun _ ↦ 0 := funext fun z ↦ by
          change deriv (fun _ : ℝ ↦ Ψ τ z) z = 0; simp
        rw [hfun]; simp
      rw [(hΨ_deriv τ hτ y).deriv, hdz, hdzz]; ring
    have hw_op : sg * deriv (fun r ↦ D r y) τ -
        (ε * (sg * deriv (deriv (D τ)) y) +
          0 * deriv (fun z ↦ sg * D τ z) y +
          ε⁻¹ * (v (t₀ + τ) y - μ) * (sg * D τ y)) =
        sg * (ε⁻¹ * ∫ s in (0 : ℝ)..τ, D s y * u (t₀ + s) y * v (t₀ + s) y) := by
      have hpde := hD_pde τ hτ y
      linear_combination sg * hpde
    rw [hdt_w, hdx2_w]
    change sg * deriv (fun r ↦ D r y) τ -
        (ε * (sg * deriv (deriv (D τ)) y) + 0 * deriv (fun z ↦ sg * D τ z) y +
          ε⁻¹ * (v (t₀ + τ) y - μ) * (sg * D τ y)) ≤
        deriv (fun r ↦ Ψ r y) τ -
          (ε * deriv (deriv (Ψ τ)) y + 0 * deriv (Ψ τ) y + ε⁻¹ * (v (t₀ + τ) y - μ) * Ψ τ y)
    rw [hΨ0, hw_op]
    have hc_le : ε⁻¹ * (v (t₀ + τ) y - μ) ≤ γ := by
      have hτ_cc : t₀ + τ ∈ Icc 0 (t₀ + T') := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      exact mul_le_mul_of_nonneg_left
        (by linarith [(abs_le.mp (hv_bd (t₀ + τ) hτ_cc y)).2, neg_abs_le μ])
        (inv_nonneg.mpr hε.le)
    have hΨ_nn' : 0 ≤ (γ - ε⁻¹ * (v (t₀ + τ) y - μ)) * Ψ τ y :=
      mul_nonneg (sub_nonneg.mpr hc_le) (hΨ_nonneg τ hτcc y)
    have hexp_ge : 1 ≤ Real.exp (γ * τ) := Real.one_le_exp (mul_nonneg hγ0 hτcc.1)
    have hrem : sg * (ε⁻¹ * ∫ s in (0 : ℝ)..τ, D s y * u (t₀ + s) y * v (t₀ + s) y) ≤
        A * L * (L * τ) ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) := by
      have h1 : sg * (ε⁻¹ * ∫ s in (0 : ℝ)..τ, D s y * u (t₀ + s) y * v (t₀ + s) y) ≤
          |ε⁻¹ * ∫ s in (0 : ℝ)..τ, D s y * u (t₀ + s) y * v (t₀ + s) y| := by
        rcases hsg with rfl | rfl
        · rw [one_mul]; exact le_abs_self _
        · rw [neg_one_mul]; exact neg_le_abs _
      exact h1.trans (hrhs_bd τ hτcc y)
    have hrhs_nn : 0 ≤ A * L * (L * τ) ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) := by
      have hlt : 0 ≤ L * τ := mul_nonneg hLpos.le hτcc.1
      positivity
    nlinarith [mul_le_mul_of_nonneg_right hexp_ge hrhs_nn]
  intro τ hτ y
  have hpos_le := hcmp_aux 1 (Or.inl rfl) hτ y
  have hneg_le := hcmp_aux (-1) (Or.inr rfl) hτ y
  have h_abs : |D τ y| ≤ Ψ τ y := abs_le.mpr ⟨by linarith, by linarith⟩
  refine h_abs.trans ?_
  dsimp only [Ψ, A]
  have hexp_le : Real.exp (γ * τ) ≤ Real.exp (γ * T') :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ.2 hγ0)
  have hfac_le : Real.exp (γ * τ) * (ε⁻¹ * B_u * Bv0 / L ^ 2) ≤ 1 := by
    rw [← div_le_one (by positivity : 0 < L ^ 2)] at hL_sq
    calc Real.exp (γ * τ) * (ε⁻¹ * B_u * Bv0 / L ^ 2)
        ≤ Real.exp (γ * T') * (ε⁻¹ * B_u * Bv0 / L ^ 2) :=
          mul_le_mul_of_nonneg_right hexp_le (by positivity)
      _ = Real.exp (γ * T') * ε⁻¹ * B_u * Bv0 / L ^ 2 := by ring
      _ ≤ 1 := hL_sq
  have hpow_nn : 0 ≤ B * (L * τ) ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ) := by
    have hlt : 0 ≤ L * τ := mul_nonneg hLpos.le hτ.1
    positivity
  calc Real.exp (γ * τ) * (ε⁻¹ * B_u * Bv0 * B / L ^ 2 *
          (L * τ) ^ (2 * n + 2) / ((2 * n + 2).factorial : ℝ))
      = (Real.exp (γ * τ) * (ε⁻¹ * B_u * Bv0 / L ^ 2)) *
          (B * (L * τ) ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ)) := by
        rw [show 2 * (n + 1) = 2 * n + 2 by ring]; ring
    _ ≤ 1 * (B * (L * τ) ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right hfac_le hpow_nn
    _ = B * (L * τ) ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ) := one_mul _

private lemma diff_eq_zero_of_pde {T' ε μ B_u Bv0 B : ℝ} (hT' : 0 < T') (hε : 0 < ε)
    (hBu : 0 ≤ B_u) (hBv0 : 0 ≤ Bv0) (hB0 : 0 ≤ B)
    (t₀ : ℝ) {u v D : ℝ → ℝ → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ univ))
    (hv_cont : ContinuousOn (Function.uncurry v) (Ici 0 ×ˢ univ))
    (hu_bd : ∀ s ∈ Icc 0 (t₀ + T'), ∀ y, |u s y| ≤ B_u)
    (hv_bd : ∀ s ∈ Icc 0 (t₀ + T'), ∀ y, |v s y| ≤ Bv0)
    (ht₀_pos : 0 < t₀)
    (hD_cont : ContinuousOn (Function.uncurry D) (Icc 0 T' ×ˢ univ))
    (hD_bd : ∀ τ ∈ Icc 0 T', ∀ y, |D τ y| ≤ B)
    (hD_0 : ∀ y, D 0 y = 0)
    (hD_cd2 : ∀ τ ∈ Ioo 0 T', ContDiff ℝ 2 (D τ))
    (hD_diff_t : ∀ τ ∈ Ioo 0 T', ∀ y, DifferentiableAt ℝ (fun r ↦ D r y) τ)
    (hD_pde : ∀ τ ∈ Ioo 0 T', ∀ y,
      deriv (fun r ↦ D r y) τ - ε * deriv (deriv (D τ)) y - ε⁻¹ * (v (t₀ + τ) y - μ) * D τ y =
        ε⁻¹ * ∫ s in (0 : ℝ)..τ, D s y * u (t₀ + s) y * v (t₀ + s) y) :
    ∀ τ ∈ Icc 0 T', ∀ y, D τ y = 0 := by
  set L : ℝ := Real.sqrt (Real.exp (ε⁻¹ * (Bv0 + |μ|) * T') * ε⁻¹ * B_u * Bv0) + 1
  have hLpos : 0 < L := by positivity
  have hL_sq : Real.exp (ε⁻¹ * (Bv0 + |μ|) * T') * ε⁻¹ * B_u * Bv0 ≤ L ^ 2 := by
    have hr : 0 ≤ Real.exp (ε⁻¹ * (Bv0 + |μ|) * T') * ε⁻¹ * B_u * Bv0 := by positivity
    nlinarith [Real.sq_sqrt hr, Real.sqrt_nonneg (Real.exp (ε⁻¹ * (Bv0 +
      |μ|) * T') * ε⁻¹ * B_u * Bv0)]
  have hiter : ∀ n : ℕ, ∀ τ ∈ Icc 0 T', ∀ y,
      |D τ y| ≤ B * (L * τ) ^ (2 * n) / ((2 * n).factorial : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro τ hτ y
      simp only [mul_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
      exact hD_bd τ hτ y
    | succ n ih =>
      exact diff_eq_zero_step hT' hε hBu hBv0 hB0 hLpos hL_sq t₀ hu_cont hv_cont
        hu_bd hv_bd ht₀_pos hD_cont hD_bd hD_0 hD_cd2 hD_diff_t hD_pde n ih
  have h2mul : StrictMono (fun n : ℕ ↦ 2 * n) := fun a b hab ↦ by dsimp only; omega
  intro τ hτ y
  have htend : Tendsto (fun n : ℕ ↦ B * (L * τ) ^ (2 * n) / ((2 * n).factorial : ℝ))
      atTop (𝓝 0) := by
    have hbase := (Real.summable_pow_div_factorial (L * τ)).tendsto_atTop_zero
    have hsub := (hbase.comp h2mul.tendsto_atTop).const_mul B
    simpa only [Function.comp_apply, mul_zero, mul_div_assoc] using hsub
  exact abs_nonpos_iff.mp (ge_of_tendsto htend (Eventually.of_forall fun n ↦ hiter n τ hτ y))

private lemma psi_eq_q_lin_on_slab {ε μ Mu Mv Mv1 Mv2 : ℝ} (hε : 0 < ε)
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsDiffSol ε μ u₀ v₀ u v)
    (hu₀_cd : ContDiff ℝ 2 u₀) (hu₀_pos : ∀ x, 0 < u₀ x) (hu₀_le : ∀ x, u₀ x ≤ Mu)
    (hu₀_lip : ∃ Lu : ℝ≥0, LipschitzWith Lu u₀)
    (hv₀_cd : ContDiff ℝ 2 v₀) (hv₀_nn : ∀ x, 0 ≤ v₀ x) (hv₀_le : ∀ x, v₀ x ≤ Mv)
    (hv₀_lip : ∃ Lv : ℝ≥0, LipschitzWith Lv v₀)
    (hv₀_d1_bd : ∀ x, |deriv v₀ x| ≤ Mv1) (hv₀_d2_bd : ∀ x, |deriv (deriv v₀) x| ≤ Mv2)
    {t : ℝ} (ht : 0 < t) :
    let t₀ := t / 2
    let T := t + 1
    let T' := T - t₀
    ∃ q_lin : ℝ → ℝ → ℝ,
      (∀ τ ∈ Ioc 0 T', ContDiff ℝ 2 (q_lin τ)) ∧
      (∀ τ ∈ Ioo 0 T', ∀ y,
        DifferentiableAt ℝ (fun r ↦ q_lin r y) τ ∧
        deriv (fun r ↦ q_lin r y) τ - ε * deriv (deriv (q_lin τ)) y =
          ε⁻¹ * (v (t₀ + τ) y - μ) * q_lin τ y - ε⁻¹ * (u (t₀ + τ) y) ^ 2 * v (t₀ + τ) y) ∧
      (∀ s ∈ Ioo t₀ T, ∀ y, deriv (fun r ↦ u r y) s = q_lin (s - t₀) y) := by
  intro t₀ T T'
  have ht₀ : 0 < t₀ := half_pos ht
  have hT : 0 < T := by dsimp only [T]; linarith
  have ht₀T : t₀ < T := by dsimp only [t₀, T]; linarith
  have hT' : 0 < T' := sub_pos.mpr ht₀T
  have hR : 0 < ε * T' := mul_pos hε hT'
  set R : ℝ := ε * T'
  have hu₀_nn : ∀ x, 0 ≤ u₀ x := fun x ↦ (hu₀_pos x).le
  obtain ⟨M₃_u, hM₃0, hu_cd3⟩ := isDiffSol_u_interior_contDiff_three hε ht₀ ht₀T h
    hu₀_cd hu₀_nn hu₀_le hu₀_lip hv₀_cd hv₀_nn hv₀_le hv₀_lip hv₀_d1_bd hv₀_d2_bd
  obtain ⟨hu_cd2, -, hdx_cont, hdxx_cont, hu_bds⟩ := h.interior_regular hε
    hu₀_cd hu₀_nn hu₀_le hu₀_lip hv₀_cd hv₀_nn hv₀_le hv₀_lip
  obtain ⟨M_slab, hM_slab0, hM_slab⟩ := hu_bds T hT
  obtain ⟨B_u_raw, hBu_raw⟩ := h.exists_bound hT
  set B_u : ℝ := max B_u_raw 0
  have hBu0 : 0 ≤ B_u := le_max_right _ _
  have hu_bd : ∀ s ∈ Icc 0 T, ∀ y, |u s y| ≤ B_u := fun s hs y ↦
    (hBu_raw s hs y).1.trans (le_max_left _ _)
  obtain ⟨Bv0, Bv1, Bv2, hBv0, hBv1, hBv2, hv_reg⟩ := nutrient_contDiff_two_and_bounds hT hε h
    hu₀_cd hu₀_nn hu₀_le hu₀_lip hv₀_cd hv₀_nn hv₀_le hv₀_lip hv₀_d1_bd hv₀_d2_bd
  set Mu2_int : ℝ := M_slab * (t₀ ^ (-1 / 2 : ℝ) + 1)
  have hMu2_int : 0 ≤ Mu2_int := by positivity
  have hu_d2_int : ∀ s ∈ Icc t₀ T, ∀ y, |deriv (deriv (u s)) y| ≤ Mu2_int := fun s hs y ↦ by
    have hs_oc : s ∈ Ioc 0 T := ⟨ht₀.trans_le hs.1, hs.2⟩
    refine (hM_slab s hs_oc y).2.1.trans ?_
    have hrp : s ^ (-1 / 2 : ℝ) ≤ t₀ ^ (-1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos ht₀ hs.1 (by norm_num)
    dsimp only [Mu2_int]; nlinarith
  have hu_d1_int : ∀ s ∈ Icc t₀ T, ∀ y, |deriv (u s) y| ≤ M_slab := fun s hs y ↦
    (hM_slab s ⟨ht₀.trans_le hs.1, hs.2⟩ y).1
  let w₀ : ℝ → ℝ := fun y ↦ ε * deriv (deriv (u t₀)) y + ε⁻¹ * u t₀ y * (v t₀ y - μ)
  have ht₀_cc : t₀ ∈ Icc t₀ T := ⟨le_rfl, ht₀T.le⟩
  have ht₀_0T : t₀ ∈ Icc 0 T := ⟨ht₀.le, ht₀T.le⟩
  have hw₀_cd : ContDiff ℝ 1 w₀ := by
    have hu_t₀_cd3 : ContDiff ℝ 3 (u t₀) := (hu_cd3 t₀ ht₀_cc).1
    have hu_t₀_cd1 : ContDiff ℝ 1 (u t₀) := (hu_cd2 t₀ ht₀.le).of_le one_le_two
    have hu_d2_cd1 : ContDiff ℝ 1 (deriv (deriv (u t₀))) :=
      contDiff_two_deriv_one' (contDiff_three_deriv_two' hu_t₀_cd3)
    have hv_t₀_cd1 : ContDiff ℝ 1 (v t₀) := (hv_reg t₀ ht₀_0T).1.of_le one_le_two
    exact (contDiff_const.mul hu_d2_cd1).add
      ((contDiff_const.mul hu_t₀_cd1).mul (hv_t₀_cd1.sub contDiff_const))
  set Mw₀ : ℝ := ε * Mu2_int + ε⁻¹ * B_u * (Bv0 + |μ|)
  have hw₀_bd : ∀ y, |w₀ y| ≤ Mw₀ := fun y ↦ by
    have hvμ : |v t₀ y - μ| ≤ Bv0 + |μ| := by
      linarith [abs_sub (v t₀ y) μ, ((hv_reg t₀ ht₀_0T).2 y).1]
    have h1 : |ε * deriv (deriv (u t₀)) y| ≤ ε * Mu2_int := by
      rw [abs_mul, abs_of_pos hε]
      exact mul_le_mul_of_nonneg_left (hu_d2_int t₀ ht₀_cc y) hε.le
    have h2 : |ε⁻¹ * u t₀ y * (v t₀ y - μ)| ≤ ε⁻¹ * B_u * (Bv0 + |μ|) := by
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hε)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hu_bd t₀ ht₀_0T y) (inv_nonneg.mpr hε.le))
        hvμ (abs_nonneg _) (by positivity)
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  set Mdw₀ : ℝ := ε * M₃_u + ε⁻¹ * (M_slab * (Bv0 + |μ|) + B_u * Bv1)
  have hw₀_d1 : ∀ y, |deriv w₀ y| ≤ Mdw₀ := fun y ↦ by
    have hu_t₀_cd3 : ContDiff ℝ 3 (u t₀) := (hu_cd3 t₀ ht₀_cc).1
    have hu_t₀_cd2 : ContDiff ℝ 2 (u t₀) := hu_cd2 t₀ ht₀.le
    have hu_d2_cd1 : ContDiff ℝ 1 (deriv (deriv (u t₀))) :=
      contDiff_two_deriv_one' (contDiff_three_deriv_two' hu_t₀_cd3)
    have hv_t₀_cd2 : ContDiff ℝ 2 (v t₀) := (hv_reg t₀ ht₀_0T).1
    have hd_prod : HasDerivAt (fun z ↦ ε⁻¹ * u t₀ z * (v t₀ z - μ))
        (ε⁻¹ * deriv (u t₀) y * (v t₀ y - μ) + ε⁻¹ * u t₀ y * deriv (v t₀) y) y := by
      have h1 := (hu_t₀_cd2.differentiable (by norm_num) y).hasDerivAt.const_mul ε⁻¹
      have h2 := (hv_t₀_cd2.differentiable (by norm_num) y).hasDerivAt.sub_const μ
      refine (h1.mul h2).congr_deriv ?_; ring
    have hd_w₀ : HasDerivAt w₀
        (ε * deriv (deriv (deriv (u t₀))) y +
          (ε⁻¹ * deriv (u t₀) y * (v t₀ y - μ) + ε⁻¹ * u t₀ y * deriv (v t₀) y)) y :=
      ((hu_d2_cd1.differentiable one_ne_zero y).hasDerivAt.const_mul ε).add hd_prod
    rw [hd_w₀.deriv]
    have h1 : |ε * deriv (deriv (deriv (u t₀))) y| ≤ ε * M₃_u := by
      rw [abs_mul, abs_of_pos hε]
      exact mul_le_mul_of_nonneg_left ((hu_cd3 t₀ ht₀_cc).2 y) hε.le
    have hvμ : |v t₀ y - μ| ≤ Bv0 + |μ| := by
      linarith [abs_sub (v t₀ y) μ, ((hv_reg t₀ ht₀_0T).2 y).1]
    have h2 : |ε⁻¹ * deriv (u t₀) y * (v t₀ y - μ)| ≤ ε⁻¹ * (M_slab * (Bv0 + |μ|)) := by
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hε), mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hu_d1_int t₀ ht₀_cc y) hvμ (abs_nonneg _) hM_slab0)
        (inv_nonneg.mpr hε.le)
    have h3 : |ε⁻¹ * u t₀ y * deriv (v t₀) y| ≤ ε⁻¹ * (B_u * Bv1) := by
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hε), mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hu_bd t₀ ht₀_0T y) ((hv_reg t₀ ht₀_0T).2 y).2.1 (abs_nonneg _) hBu0)
        (inv_nonneg.mpr hε.le)
    calc |ε * deriv (deriv (deriv (u t₀))) y +
            (ε⁻¹ * deriv (u t₀) y * (v t₀ y - μ) + ε⁻¹ * u t₀ y * deriv (v t₀) y)|
        ≤ |ε * deriv (deriv (deriv (u t₀))) y| +
            |ε⁻¹ * deriv (u t₀) y * (v t₀ y - μ) + ε⁻¹ * u t₀ y * deriv (v t₀) y| := abs_add_le _ _
      _ ≤ ε * M₃_u + (|ε⁻¹ * deriv (u t₀) y * (v t₀ y - μ)| + |ε⁻¹ * u t₀ y * deriv (v t₀) y|) :=
          add_le_add h1 (abs_add_le _ _)
      _ ≤ ε * M₃_u + (ε⁻¹ * (M_slab * (Bv0 + |μ|)) + ε⁻¹ * (B_u * Bv1)) :=
          add_le_add (le_refl _) (add_le_add h2 h3)
      _ = Mdw₀ := by dsimp only [Mdw₀]; ring
  let a : ℝ → ℝ → ℝ := fun r y ↦ ε⁻¹ ^ 2 * (v (t₀ + r / ε) y - μ)
  let b : ℝ → ℝ → ℝ := fun r y ↦ -(ε⁻¹ ^ 2 * (u (t₀ + r / ε) y) ^ 2 * v (t₀ + r / ε) y)
  have hmaps : ∀ p ∈ Icc 0 R ×ˢ (univ : Set ℝ), (t₀ + p.1 / ε, p.2) ∈ Icc 0 T ×ˢ (univ : Set ℝ) :=
    fun ⟨r, y⟩ ⟨hr, _⟩ ↦ ⟨⟨add_nonneg ht₀.le (div_nonneg hr.1 hε.le), by
      have : r / ε ≤ T' := (div_le_iff₀ hε).mpr (by linarith [hr.2])
      dsimp only [T'] at this; linarith⟩, mem_univ y⟩
  have hmap_cont : Continuous fun p : ℝ × ℝ ↦ (t₀ + p.1 / ε, p.2) :=
    (continuous_const.add (continuous_fst.div_const ε)).prodMk continuous_snd
  have ha_cont : ContinuousOn (Function.uncurry a) (Icc 0 R ×ˢ univ) := by
    change ContinuousOn (fun p : ℝ × ℝ ↦ ε⁻¹ ^ 2 * (v (t₀ + p.1 / ε) p.2 - μ)) (Icc 0 R ×ˢ univ)
    have hv_cc : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ) :=
      h.continuousOn_v.mono (prod_mono Icc_subset_Ici_self Subset.rfl)
    exact continuousOn_const.mul ((hv_cc.comp hmap_cont.continuousOn hmaps).sub continuousOn_const)
  have hb_cont : ContinuousOn (Function.uncurry b) (Icc 0 R ×ˢ univ) := by
    change ContinuousOn (fun p : ℝ × ℝ ↦
      -(ε⁻¹ ^ 2 * (u (t₀ + p.1 / ε) p.2) ^ 2 * v (t₀ + p.1 / ε) p.2)) (Icc 0 R ×ˢ univ)
    have hu_cc : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ) :=
      h.continuousOn_u.mono (prod_mono Icc_subset_Ici_self Subset.rfl)
    have hv_cc : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ) :=
      h.continuousOn_v.mono (prod_mono Icc_subset_Ici_self Subset.rfl)
    exact ((continuousOn_const.mul ((hu_cc.comp hmap_cont.continuousOn hmaps).pow 2)).mul
      (hv_cc.comp hmap_cont.continuousOn hmaps)).neg
  set Ma : ℝ := ε⁻¹ ^ 2 * (Bv0 + |μ|)
  set Mb : ℝ := ε⁻¹ ^ 2 * B_u ^ 2 * Bv0
  have ha_bd : ∀ r ∈ Icc 0 R, ∀ y, |a r y| ≤ Ma := fun r hr y ↦ by
    have htr : t₀ + r / ε ∈ Icc 0 T := (hmaps (r, y) ⟨hr, mem_univ y⟩).1
    dsimp only [a, Ma]
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hvμ : |v (t₀ + r / ε) y - μ| ≤ Bv0 + |μ| := by
      linarith [abs_sub (v (t₀ + r / ε) y) μ, ((hv_reg _ htr).2 y).1]
    exact mul_le_mul_of_nonneg_left hvμ (sq_nonneg _)
  have hb_bd : ∀ r ∈ Icc 0 R, ∀ y, |b r y| ≤ Mb := fun r hr y ↦ by
    have htr : t₀ + r / ε ∈ Icc 0 T := (hmaps (r, y) ⟨hr, mem_univ y⟩).1
    dsimp only [b, Mb]
    rw [abs_neg, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos (inv_pos.mpr hε)]
    have hu2 : |u (t₀ + r / ε) y| ^ 2 ≤ B_u ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (hu_bd _ htr y) 2
    exact mul_le_mul (mul_le_mul_of_nonneg_left hu2 (sq_nonneg _)) ((hv_reg _ htr).2 y).1
      (abs_nonneg _) (by positivity)
  set La : ℝ≥0 := (ε⁻¹ ^ 2 * Bv1).toNNReal
  have ha_lip : ∀ r ∈ Icc 0 R, LipschitzWith La (a r) := fun r hr ↦ by
    have htr : t₀ + r / ε ∈ Icc 0 T := (hmaps (r, 0) ⟨hr, mem_univ 0⟩).1
    have hcd1 : ContDiff ℝ 1 (a r) :=
      contDiff_const.mul (((hv_reg _ htr).1.of_le one_le_two).sub contDiff_const)
    refine lipschitzWith_of_contDiff_one_bd (by positivity) hcd1 fun y ↦ ?_
    have hd : HasDerivAt (a r) (ε⁻¹ ^ 2 * deriv (v (t₀ + r / ε)) y) y := by
      have hv_da := ((hv_reg _ htr).1.differentiable (by norm_num) y).hasDerivAt
      exact ((hv_da.sub_const μ).const_mul (ε⁻¹ ^ 2)).congr_deriv (by ring)
    rw [hd.deriv, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((hv_reg _ htr).2 y).2.1 (sq_nonneg _)
  set Lb : ℝ≥0 := (ε⁻¹ ^ 2 * (2 * B_u * M_slab * Bv0 + B_u ^ 2 * Bv1)).toNNReal
  have hb_lip : ∀ r ∈ Icc 0 R, LipschitzWith Lb (b r) := fun r hr ↦ by
    have htr : t₀ + r / ε ∈ Icc 0 T := (hmaps (r, 0) ⟨hr, mem_univ 0⟩).1
    have htr_cc : t₀ + r / ε ∈ Icc t₀ T :=
      ⟨by linarith [div_nonneg hr.1 hε.le], htr.2⟩
    have hu_cd1 : ContDiff ℝ 1 (u (t₀ + r / ε)) := (hu_cd2 _ htr.1).of_le one_le_two
    have hv_cd1 : ContDiff ℝ 1 (v (t₀ + r / ε)) := (hv_reg _ htr).1.of_le one_le_two
    have hcd1 : ContDiff ℝ 1 (b r) :=
      ((contDiff_const.mul (hu_cd1.pow 2)).mul hv_cd1).neg
    refine lipschitzWith_of_contDiff_one_bd (by positivity) hcd1 fun y ↦ ?_
    have hu_da := (hu_cd1.differentiable one_ne_zero y).hasDerivAt
    have hv_da := (hv_cd1.differentiable one_ne_zero y).hasDerivAt
    have hd : HasDerivAt (b r)
        (-(ε⁻¹ ^ 2 * (2 * u (t₀ + r / ε) y * deriv (u (t₀ + r / ε)) y * v (t₀ + r / ε) y +
          (u (t₀ + r / ε) y) ^ 2 * deriv (v (t₀ + r / ε)) y))) y := by
      have hsq : HasDerivAt (fun z ↦ (u (t₀ + r / ε) z) ^ 2)
          (2 * u (t₀ + r / ε) y * deriv (u (t₀ + r / ε)) y) y := by
        refine (hu_da.mul hu_da).congr_of_eventuallyEq
          (Eventually.of_forall fun z ↦ by simp only [Pi.mul_apply, sq]) |>.congr_deriv (by ring)
      exact (((hsq.const_mul (ε⁻¹ ^ 2)).mul hv_da).neg).congr_deriv (by ring)
    rw [hd.deriv, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have h1 : |2 * u (t₀ + r / ε) y * deriv (u (t₀ + r / ε)) y * v (t₀ + r / ε) y| ≤
        2 * B_u * M_slab * Bv0 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left (hu_bd _ htr y) (by norm_num))
          (hu_d1_int _ htr_cc y) (abs_nonneg _) (by positivity))
        ((hv_reg _ htr).2 y).1 (abs_nonneg _) (by positivity)
    have h2 : |(u (t₀ + r / ε) y) ^ 2 * deriv (v (t₀ + r / ε)) y| ≤ B_u ^ 2 * Bv1 := by
      rw [abs_mul, abs_pow]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hu_bd _ htr y) 2)
        ((hv_reg _ htr).2 y).2.1 (abs_nonneg _) (by positivity)
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  obtain ⟨w, Mw, Lw_c1, B₂a, B₂b, hMw, hLw_c1, hB₂a, hB₂b, hw_cont, hw_0, hw_bd, hw_c1, hw_c2,
      hw_d2_bd, hw_pde⟩ :=
    exists_linearHeatDuhamel_sol hR hw₀_cd hw₀_bd hw₀_d1 ha_cont hb_cont ha_bd hb_bd ha_lip hb_lip
  let q_lin : ℝ → ℝ → ℝ := fun τ y ↦ w (ε * τ) y
  have hmaps_q : ∀ p ∈ Icc 0 T' ×ˢ (univ : Set ℝ), (ε * p.1, p.2) ∈ Icc 0 R ×ˢ (univ : Set ℝ) :=
    fun ⟨τ, y⟩ ⟨hτ, _⟩ ↦ ⟨⟨mul_nonneg hε.le hτ.1, mul_le_mul_of_nonneg_left hτ.2 hε.le⟩,
      mem_univ y⟩
  have hq_cont : ContinuousOn (Function.uncurry q_lin) (Icc 0 T' ×ˢ univ) :=
    hw_cont.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd).continuousOn hmaps_q
  have hq_0 : ∀ y, q_lin 0 y = w₀ y := fun y ↦ by dsimp only [q_lin]; rw [mul_zero, hw_0 y]
  have hq_bd : ∀ τ ∈ Icc 0 T', ∀ y, |q_lin τ y| ≤ Mw := fun τ hτ y ↦
    hw_bd (ε * τ) ⟨mul_nonneg hε.le hτ.1, mul_le_mul_of_nonneg_left hτ.2 hε.le⟩ y
  have hq_c1 : ∀ τ ∈ Icc 0 T', ContDiff ℝ 1 (q_lin τ) ∧ ∀ y, |deriv (q_lin τ) y| ≤ Lw_c1 :=
    fun τ hτ ↦ hw_c1 (ε * τ) ⟨mul_nonneg hε.le hτ.1, mul_le_mul_of_nonneg_left hτ.2 hε.le⟩
  have hq_c2 : ∀ τ ∈ Ioc 0 T', ContDiff ℝ 2 (q_lin τ) := fun τ hτ ↦
    hw_c2 (ε * τ) ⟨mul_pos hε hτ.1, mul_le_mul_of_nonneg_left hτ.2 hε.le⟩
  have hq_d2_bd : ∀ τ ∈ Ioc 0 T', ∀ y,
      |deriv (deriv (q_lin τ)) y| ≤ (B₂a * ε ^ (-1 / 2 : ℝ)) * τ ^ (-1 / 2 : ℝ) + B₂b :=
    fun τ hτ y ↦ by
      have hετ : ε * τ ∈ Ioc 0 R := ⟨mul_pos hε hτ.1, mul_le_mul_of_nonneg_left hτ.2 hε.le⟩
      refine (hw_d2_bd (ε * τ) hετ y).trans_eq ?_
      rw [Real.mul_rpow hε.le hτ.1.le]; ring
  have hq_pde : ∀ τ ∈ Ioo 0 T', ∀ y,
      DifferentiableAt ℝ (fun r ↦ q_lin r y) τ ∧
      deriv (fun r ↦ q_lin r y) τ - ε * deriv (deriv (q_lin τ)) y =
        ε⁻¹ * (v (t₀ + τ) y - μ) * q_lin τ y - ε⁻¹ * (u (t₀ + τ) y) ^ 2 * v (t₀ + τ) y := by
    intro τ hτ y
    have hετ : ε * τ ∈ Ioo 0 R := ⟨mul_pos hε hτ.1, mul_lt_mul_of_pos_left hτ.2 hε⟩
    obtain ⟨hd_w, hpde_w⟩ := hw_pde (ε * τ) hετ y
    have hcomp : HasDerivAt (fun r ↦ q_lin r y) (ε * deriv (fun s ↦ w s y) (ε * τ)) τ := by
      have hc := hd_w.hasDerivAt.comp τ ((hasDerivAt_id τ).const_mul ε)
      simpa [Function.comp_def, q_lin, mul_comm, mul_one] using hc
    refine ⟨hcomp.differentiableAt, ?_⟩
    rw [hcomp.deriv]
    have hmul : ε * deriv (fun s ↦ w s y) (ε * τ) - ε * deriv (deriv (w (ε * τ))) y =
        ε * (deriv (fun s ↦ w s y) (ε * τ) - deriv (deriv (w (ε * τ))) y) := by ring
    rw [hmul, hpde_w]
    dsimp only [a, b, q_lin]
    rw [mul_div_cancel_left₀ τ hε.ne']
    field_simp [hε.ne']; ring
  let U : ℝ → ℝ → ℝ := fun τ y ↦ u t₀ y + ∫ s in (0 : ℝ)..τ, q_lin s y
  let D : ℝ → ℝ → ℝ := fun τ y ↦ U τ y - u (t₀ + τ) y
  have hq_slice : ∀ y, ContinuousOn (fun s ↦ q_lin s y) (Icc 0 T') := fun y ↦
    hq_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs ↦ ⟨hs, mem_univ y⟩
  have hq_int : ∀ τ ∈ Icc 0 T', ∀ y, IntervalIntegrable (fun s ↦ q_lin s y) volume 0 τ :=
    fun τ hτ y ↦ ((hq_slice y).mono
      (by rw [uIcc_of_le hτ.1]; exact Icc_subset_Icc_right hτ.2)).intervalIntegrable
  obtain ⟨hI_cd2, -, hI_d2⟩ :=
    intervalIntegral_contDiff_two_and_bounds hT' hLw_c1
      (mul_nonneg hB₂a (Real.rpow_nonneg hε.le _)) hB₂b hq_cont hq_c2
      (fun s hs y ↦ (hq_c1 s (Ioc_subset_Icc_self hs)).2 y) hq_d2_bd
  have hD_cont : ContinuousOn (Function.uncurry D) (Icc 0 T' ×ˢ univ) := by
    have hI_cont := continuousOn_intervalIntegral_of_bd_lip hT' hMw hLw_c1 hq_cont hq_bd
      fun s hs x y ↦ by
        have hlip := lipschitzWith_of_contDiff_one_bd hLw_c1 (hq_c1 s hs).1 (hq_c1 s hs).2
        have h1 := hlip.dist_le_mul x y
        rw [Real.coe_toNNReal _ hLw_c1, Real.dist_eq, Real.dist_eq] at h1
        exact h1
    have hu_t0_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u t₀ p.2) (Icc 0 T' ×ˢ univ) :=
      (hu_cd2 t₀ ht₀.le).continuous.comp continuous_snd |>.continuousOn
    have hu_shift_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u (t₀ + p.1) p.2) (Icc 0 T' ×ˢ univ) :=
      h.continuousOn_u.comp
        ((continuous_const.add continuous_fst).prodMk continuous_snd).continuousOn
        fun p hp ↦ ⟨add_nonneg ht₀.le hp.1.1, mem_univ p.2⟩
    exact (hu_t0_cont.add hI_cont).sub hu_shift_cont
  have hD_bd : ∀ τ ∈ Icc 0 T', ∀ y, |D τ y| ≤ 2 * B_u + Mw * T' := fun τ hτ y ↦ by
    have hI_le : |∫ s in (0 : ℝ)..τ, q_lin s y| ≤ Mw * T' := by
      rw [← Real.norm_eq_abs]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := τ)
        (f := fun s ↦ q_lin s y) fun s hs ↦ by
          rw [uIoc_of_le hτ.1] at hs; rw [Real.norm_eq_abs]
          exact hq_bd s ⟨hs.1.le, hs.2.trans hτ.2⟩ y
      rw [sub_zero, abs_of_nonneg hτ.1] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hτ.2 hMw)
    have hts : t₀ + τ ∈ Icc 0 T := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    dsimp only [D, U]
    linarith [abs_add_le (u t₀ y) (∫ s in (0 : ℝ)..τ, q_lin s y),
      abs_sub (u t₀ y + ∫ s in (0 : ℝ)..τ, q_lin s y) (u (t₀ + τ) y),
      hu_bd t₀ ht₀_0T y, hu_bd (t₀ + τ) hts y]
  have hD_0 : ∀ y, D 0 y = 0 := fun y ↦ by dsimp only [D, U]; simp
  have hD_cd2 : ∀ τ ∈ Ioo 0 T', ContDiff ℝ 2 (D τ) := fun τ hτ ↦
    ((hu_cd2 t₀ ht₀.le).add (hI_cd2 τ (Ioo_subset_Icc_self hτ))).sub
      (hu_cd2 (t₀ + τ) (add_nonneg ht₀.le hτ.1.le))
  have hD_diff_t : ∀ τ ∈ Ioo 0 T', ∀ y, DifferentiableAt ℝ (fun r ↦ D r y) τ := fun τ hτ y ↦ by
    have hI_da : HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, q_lin s y) (q_lin τ y) τ :=
      intervalIntegral.integral_hasDerivAt_right (hq_int τ (Ioo_subset_Icc_self hτ) y)
        (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
          (((hq_slice y).mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
          (Ioo_mem_nhds hτ.1 hτ.2))
        ((hq_slice y).continuousAt (Icc_mem_nhds hτ.1 hτ.2))
    have hu_da : HasDerivAt (fun r ↦ u (t₀ + r) y) (deriv (fun s ↦ u s y) (t₀ + τ)) τ := by
      have hc := (h.differentiableAt_u_t (add_pos ht₀ hτ.1) y).hasDerivAt.comp τ
        ((hasDerivAt_id τ).const_add t₀)
      simpa [Function.comp_def, mul_one] using hc
    exact (((hasDerivAt_const τ (u t₀ y)).add hI_da).sub hu_da).differentiableAt
  have hD_pde : ∀ τ ∈ Ioo 0 T', ∀ y,
      deriv (fun r ↦ D r y) τ - ε * deriv (deriv (D τ)) y - ε⁻¹ * (v (t₀ + τ) y - μ) * D τ y =
        ε⁻¹ * ∫ s in (0 : ℝ)..τ, D s y * u (t₀ + s) y * v (t₀ + s) y := by
    intro τ hτ y
    have hτ_oc : τ ∈ Ioc 0 T' := ⟨hτ.1, hτ.2.le⟩
    have hτ_cc : τ ∈ Icc 0 T' := Ioo_subset_Icc_self hτ
    have hI_da : HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, q_lin s y) (q_lin τ y) τ :=
      intervalIntegral.integral_hasDerivAt_right (hq_int τ hτ_cc y)
        (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
          (((hq_slice y).mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
          (Ioo_mem_nhds hτ.1 hτ.2))
        ((hq_slice y).continuousAt (Icc_mem_nhds hτ.1 hτ.2))
    have hu_da : HasDerivAt (fun r ↦ u (t₀ + r) y) (deriv (fun s ↦ u s y) (t₀ + τ)) τ := by
      have hc := (h.differentiableAt_u_t (add_pos ht₀ hτ.1) y).hasDerivAt.comp τ
        ((hasDerivAt_id τ).const_add t₀)
      simpa [Function.comp_def, mul_one] using hc
    have hDt : deriv (fun r ↦ D r y) τ = q_lin τ y - deriv (fun s ↦ u s y) (t₀ + τ) := by
      have hd : HasDerivAt (fun r ↦ D r y) (q_lin τ y - deriv (fun s ↦ u s y) (t₀ + τ)) τ :=
        (((hasDerivAt_const τ (u t₀ y)).add hI_da).sub hu_da).congr_deriv (by ring)
      exact hd.deriv
    have hDxx : deriv (deriv (D τ)) y =
        deriv (deriv (u t₀)) y + (∫ s in (0 : ℝ)..τ, deriv (deriv (q_lin s)) y) -
          deriv (deriv (u (t₀ + τ))) y := by
      have hU_eq : U τ = u t₀ + fun z ↦ ∫ s in (0 : ℝ)..τ, q_lin s z := rfl
      have hD_eq : D τ = U τ - u (t₀ + τ) := rfl
      have hcdU : ContDiff ℝ 2 (u t₀ + fun z ↦ ∫ s in (0 : ℝ)..τ, q_lin s z) :=
        (hu_cd2 t₀ ht₀.le).add (hI_cd2 τ hτ_cc)
      rw [hD_eq, hU_eq, deriv_deriv_sub_of_contDiff' hcdU
        (hu_cd2 (t₀ + τ) (add_nonneg ht₀.le hτ.1.le)) y,
        deriv_deriv_add_of_contDiff' (hu_cd2 t₀ ht₀.le) (hI_cd2 τ hτ_cc) y,
        (hI_d2 τ hτ_oc y).1]
    have hftc_q : q_lin τ y - w₀ y = ∫ s in (0 : ℝ)..τ, deriv (fun r ↦ q_lin r y) s := by
      have hq_sub_cont : ContinuousOn (fun s ↦ q_lin s y) (Icc 0 τ) :=
        (hq_slice y).mono (Icc_subset_Icc_right hτ.2.le)
      have hq_sub_diff : ∀ s ∈ Ioo 0 τ, DifferentiableAt ℝ (fun r ↦ q_lin r y) s := fun s hs ↦
        (hq_pde s ⟨hs.1, hs.2.trans hτ.2⟩ y).1
      have hq_dt_bd : ∀ s ∈ Ioc 0 τ,
          |deriv (fun r ↦ q_lin r y) s| ≤
            ε * (B₂a * ε ^ (-1 / 2 : ℝ) * s ^ (-1 / 2 : ℝ) + B₂b) +
              (Ma * Mw + Mb) * ε := by
        intro s hs
        have hs_oo : s ∈ Ioo 0 T' := ⟨hs.1, hs.2.trans_lt hτ.2⟩
        have hs_oc : s ∈ Ioc 0 T' := ⟨hs.1, hs.2.trans hτ.2.le⟩
        have hp := (hq_pde s hs_oo y).2
        have hp_eq : deriv (fun r ↦ q_lin r y) s =
            ε * deriv (deriv (q_lin s)) y + ε⁻¹ * (v (t₀ + s) y - μ) * q_lin s y -
              ε⁻¹ * (u (t₀ + s) y) ^ 2 * v (t₀ + s) y := by linarith
        rw [hp_eq]
        have h1 : |ε * deriv (deriv (q_lin s)) y| ≤
            ε * (B₂a * ε ^ (-1 / 2 : ℝ) * s ^ (-1 / 2 : ℝ) + B₂b) := by
          rw [abs_mul, abs_of_pos hε]
          exact mul_le_mul_of_nonneg_left (hq_d2_bd s hs_oc y) hε.le
        have hts : t₀ + s ∈ Icc 0 T := ⟨by linarith [hs.1], by linarith [hs.2, hτ.2]⟩
        have h2 : |ε⁻¹ * (v (t₀ + s) y - μ) * q_lin s y| ≤ ε⁻¹ * (Bv0 + |μ|) * Mw := by
          rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hε)]
          have hvμ : |v (t₀ + s) y - μ| ≤ Bv0 + |μ| := by
            linarith [abs_sub (v (t₀ + s) y) μ, ((hv_reg _ hts).2 y).1]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hvμ (inv_nonneg.mpr hε.le))
            (hq_bd s (Ioo_subset_Icc_self hs_oo) y) (abs_nonneg _) (by positivity)
        have h3 : |ε⁻¹ * (u (t₀ + s) y) ^ 2 * v (t₀ + s) y| ≤ ε⁻¹ * B_u ^ 2 * Bv0 := by
          rw [abs_mul, abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hε)]
          exact mul_le_mul (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (abs_nonneg _) (hu_bd _ hts y) 2) (inv_nonneg.mpr hε.le))
            ((hv_reg _ hts).2 y).1 (abs_nonneg _) (by positivity)
        have hm1 : ε⁻¹ * (Bv0 + |μ|) * Mw ≤ Ma * Mw * ε := by
          dsimp only [Ma]; field_simp [hε.ne']; exact le_rfl
        have hm2 : ε⁻¹ * B_u ^ 2 * Bv0 ≤ Mb * ε := by
          dsimp only [Mb]; field_simp [hε.ne']; exact le_rfl
        linarith [abs_sub (ε * deriv (deriv (q_lin s)) y + ε⁻¹ * (v (t₀ + s) y - μ) * q_lin s y)
            (ε⁻¹ * (u (t₀ + s) y) ^ 2 * v (t₀ + s) y),
          abs_add_le (ε * deriv (deriv (q_lin s)) y) (ε⁻¹ * (v (t₀ + s) y - μ) * q_lin s y)]
      have hq_dt_meas : AEStronglyMeasurable (deriv (fun r ↦ q_lin r y))
          (volume.restrict (Ι 0 τ)) := by
        let g : ℝ → ℝ := fun s ↦
          ε * deriv (deriv (q_lin s)) y + ε⁻¹ * (v (t₀ + s) y - μ) * q_lin s y -
            ε⁻¹ * (u (t₀ + s) y) ^ 2 * v (t₀ + s) y
        have hdd_meas : AEStronglyMeasurable (fun s ↦ deriv (deriv (q_lin s)) y)
            (volume.restrict (Ι 0 τ)) := by
          rw [uIoc_of_le hτ.1.le]
          exact (hI_d2 τ hτ_oc y).2.1.aestronglyMeasurable
        have hv_meas : AEStronglyMeasurable (fun s ↦ v (t₀ + s) y) (volume.restrict (Ι 0 τ)) := by
          rw [uIoc_of_le hτ.1.le]
          have hc : ContinuousOn (fun s ↦ v (t₀ + s) y) (Icc 0 τ) :=
            h.continuousOn_v.comp
              ((continuous_const.add continuous_id).prodMk continuous_const).continuousOn
              fun s hs ↦ ⟨add_nonneg ht₀.le hs.1, mem_univ y⟩
          exact (hc.aestronglyMeasurable measurableSet_Icc).mono_measure
            (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
        have hu_meas : AEStronglyMeasurable (fun s ↦ u (t₀ + s) y) (volume.restrict (Ι 0 τ)) := by
          rw [uIoc_of_le hτ.1.le]
          have hc : ContinuousOn (fun s ↦ u (t₀ + s) y) (Icc 0 τ) :=
            h.continuousOn_u.comp
              ((continuous_const.add continuous_id).prodMk continuous_const).continuousOn
              fun s hs ↦ ⟨add_nonneg ht₀.le hs.1, mem_univ y⟩
          exact (hc.aestronglyMeasurable measurableSet_Icc).mono_measure
            (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
        have hq_meas : AEStronglyMeasurable (fun s ↦ q_lin s y) (volume.restrict (Ι 0 τ)) := by
          rw [uIoc_of_le hτ.1.le]
          exact ((hq_slice y).mono (Icc_subset_Icc_right hτ.2.le) |>.aestronglyMeasurable
            measurableSet_Icc).mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
        have hg_meas : AEStronglyMeasurable g (volume.restrict (Ι 0 τ)) :=
          ((hdd_meas.const_mul ε).add
            (((hv_meas.sub aestronglyMeasurable_const).const_mul ε⁻¹).mul hq_meas)).sub
            ((((hu_meas.pow 2).const_mul ε⁻¹).mul hv_meas))
        refine hg_meas.congr ?_
        rw [uIoc_of_le hτ.1.le, ← restrict_Ioo_eq_restrict_Ioc]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        dsimp only [g]
        have hp := (hq_pde s ⟨hs.1, hs.2.trans hτ.2⟩ y).2
        linarith
      have hbound_int : IntervalIntegrable
          (fun s ↦ ε * (B₂a * ε ^ (-1 / 2 : ℝ) * s ^ (-1 / 2 : ℝ) + B₂b) + (Ma * Mw + Mb) * ε)
          volume 0 τ :=
        ((((intervalIntegral.intervalIntegrable_rpow' (r := -1 / 2) (by norm_num)).const_mul
          (B₂a * ε ^ (-1 / 2 : ℝ))).add intervalIntegrable_const).const_mul ε).add
          intervalIntegrable_const
      have hq_dt_int : IntervalIntegrable (deriv (fun r ↦ q_lin r y)) volume 0 τ := by
        refine hbound_int.mono_fun' hq_dt_meas ?_
        rw [uIoc_of_le hτ.1.le]
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        rw [Real.norm_eq_abs]
        exact hq_dt_bd s hs
      have hftc :=
        intervalIntegral_deriv_eq_sub_of_integrable hτ.1 hq_sub_cont hq_sub_diff hq_dt_int
      rw [hq_0 y] at hftc
      exact hftc.symm
    have hu_slice_τ : ContinuousOn (fun s ↦ u (t₀ + s) y) (Icc 0 τ) :=
      h.continuousOn_u.comp
        ((continuous_const.add continuous_id).prodMk continuous_const).continuousOn
        fun s hs ↦ ⟨add_nonneg ht₀.le hs.1, mem_univ y⟩
    have hv_slice_τ : ContinuousOn (fun s ↦ v (t₀ + s) y) (Icc 0 τ) :=
      h.continuousOn_v.comp
        ((continuous_const.add continuous_id).prodMk continuous_const).continuousOn
        fun s hs ↦ ⟨add_nonneg ht₀.le hs.1, mem_univ y⟩
    have hq_slice_τ : ContinuousOn (fun s ↦ q_lin s y) (Icc 0 τ) :=
      (hq_slice y).mono (Icc_subset_Icc_right hτ.2.le)
    have hq_pde_int : (∫ s in (0 : ℝ)..τ, deriv (fun r ↦ q_lin r y) s) =
        ε * (∫ s in (0 : ℝ)..τ, deriv (deriv (q_lin s)) y) +
          (∫ s in (0 : ℝ)..τ, ε⁻¹ * (v (t₀ + s) y - μ) * q_lin s y -
            ε⁻¹ * (u (t₀ + s) y) ^ 2 * v (t₀ + s) y) := by
      have hi1 : IntervalIntegrable (fun s ↦ ε * deriv (deriv (q_lin s)) y) volume 0 τ :=
        (hI_d2 τ hτ_oc y).2.const_mul ε
      have hi2 : IntervalIntegrable
          (fun s ↦ ε⁻¹ * (v (t₀ + s) y - μ) * q_lin s y -
            ε⁻¹ * (u (t₀ + s) y) ^ 2 * v (t₀ + s) y) volume 0 τ :=
        ((((continuousOn_const.mul (hv_slice_τ.sub continuousOn_const)).mul hq_slice_τ).sub
          ((continuousOn_const.mul (hu_slice_τ.pow 2)).mul hv_slice_τ))).intervalIntegrable_of_Icc
          hτ.1.le
      have hcongr : (∫ s in (0 : ℝ)..τ, deriv (fun r ↦ q_lin r y) s) =
          ∫ s in (0 : ℝ)..τ, (ε * deriv (deriv (q_lin s)) y +
            (ε⁻¹ * (v (t₀ + s) y - μ) * q_lin s y -
              ε⁻¹ * (u (t₀ + s) y) ^ 2 * v (t₀ + s) y)) := by
        refine intervalIntegral.integral_congr_ae ?_
        rw [uIoc_of_le hτ.1.le]
        have hne : ∀ᵐ s : ℝ, s ≠ τ := by simp [ae_iff]
        filter_upwards [hne] with s hs_ne hs_ioc
        have hs_oo : s ∈ Ioo 0 T' := ⟨hs_ioc.1, (lt_of_le_of_ne hs_ioc.2 hs_ne).trans hτ.2⟩
        linarith [(hq_pde s hs_oo y).2]
      rw [hcongr, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul]
    have hibp_v :
        (∫ s in (0 : ℝ)..τ, (v (t₀ + s) y - μ) * q_lin s y - (u (t₀ + s) y) ^ 2 * v (t₀ + s) y) =
          (v (t₀ + τ) y - μ) * U τ y - (v t₀ y - μ) * u t₀ y +
            ∫ s in (0 : ℝ)..τ,
              (U s y * u (t₀ + s) y - (u (t₀ + s) y) ^ 2) * v (t₀ + s) y := by
      have hU_cont : ContinuousOn (fun s ↦ U s y) (Icc 0 τ) := by
        have hI : ContinuousOn (fun s ↦ ∫ r in (0 : ℝ)..s, q_lin r y) (Icc 0 τ) := by
          have h' := intervalIntegral.continuousOn_primitive_interval' (μ := volume) (a := (0 : ℝ))
            (hq_int τ hτ_cc y) (by rw [uIcc_of_le hτ.1.le]; exact ⟨le_rfl, hτ.1.le⟩)
          rwa [uIcc_of_le hτ.1.le] at h'
        exact continuousOn_const.add hI
      have hV_cont : ContinuousOn (fun s ↦ v (t₀ + s) y - μ) (Icc 0 τ) :=
        hv_slice_τ.sub continuousOn_const
      have hU_diff : ∀ s ∈ Ioo 0 τ, HasDerivAt (fun r ↦ U r y) (q_lin s y) s := fun s hs ↦ by
        have hs_cc : s ∈ Icc 0 T' := ⟨hs.1.le, (hs.2.trans hτ.2).le⟩
        have hI := intervalIntegral.integral_hasDerivAt_right (hq_int s hs_cc y)
          (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
            (((hq_slice y).mono (Icc_subset_Icc_right hτ.2.le)).aestronglyMeasurable
              measurableSet_Icc)
            (Filter.mem_of_superset (Ioo_mem_nhds hs.1 hs.2) Ioo_subset_Icc_self))
          ((hq_slice y).continuousAt (Icc_mem_nhds hs.1 (hs.2.trans hτ.2)))
        exact ((hasDerivAt_const s (u t₀ y)).add hI).congr_deriv (zero_add _)
      have hV_diff : ∀ s ∈ Ioo 0 τ,
          HasDerivAt (fun r ↦ v (t₀ + r) y - μ) (-(u (t₀ + s) y * v (t₀ + s) y)) s :=
        fun s hs ↦ by
          have hd := (h.differentiableAt_v_t (add_pos ht₀ hs.1) y).hasDerivAt.comp s
            ((hasDerivAt_id s).const_add t₀)
          rw [h.v_ode (add_pos ht₀ hs.1) y] at hd
          simpa [Function.comp_def, mul_one] using hd.sub_const μ
      have hprod_int : IntervalIntegrable
          (fun s ↦ (v (t₀ + s) y - μ) * q_lin s y +
            U s y * (-(u (t₀ + s) y * v (t₀ + s) y))) volume 0 τ :=
        ((hV_cont.mul hq_slice_τ).add
          (hU_cont.mul (hu_slice_τ.mul hv_slice_τ).neg)).intervalIntegrable_of_Icc hτ.1.le
      have hftc_prod := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ.1.le
        (hV_cont.mul hU_cont)
        (fun s hs ↦ by
          have hd := (hV_diff s hs).mul (hU_diff s hs)
          refine hd.congr_deriv ?_; ring)
        hprod_int
      have h1_int : IntervalIntegrable (fun s ↦ (v (t₀ + s) y - μ) * q_lin s y) volume 0 τ :=
        (hV_cont.mul hq_slice_τ).intervalIntegrable_of_Icc hτ.1.le
      have h2_int : IntervalIntegrable (fun s ↦ U s y * (u (t₀ + s) y * v (t₀ + s) y)) volume 0 τ :=
        (hU_cont.mul (hu_slice_τ.mul hv_slice_τ)).intervalIntegrable_of_Icc hτ.1.le
      have h3_int : IntervalIntegrable (fun s ↦ (u (t₀ + s) y) ^ 2 * v (t₀ + s) y) volume 0 τ :=
        ((hu_slice_τ.pow 2).mul hv_slice_τ).intervalIntegrable_of_Icc hτ.1.le
      have hsplit1 : (∫ s in (0 : ℝ)..τ, (v (t₀ + s) y - μ) * q_lin s y +
            U s y * (-(u (t₀ + s) y * v (t₀ + s) y))) =
          (∫ s in (0 : ℝ)..τ, (v (t₀ + s) y - μ) * q_lin s y) -
            (∫ s in (0 : ℝ)..τ, U s y * (u (t₀ + s) y * v (t₀ + s) y)) := by
        have hneg_eq : (fun s ↦ (v (t₀ + s) y - μ) * q_lin s y +
              U s y * (-(u (t₀ + s) y * v (t₀ + s) y))) =
            fun s ↦ (v (t₀ + s) y - μ) * q_lin s y -
              U s y * (u (t₀ + s) y * v (t₀ + s) y) := funext fun s ↦ by ring
        rw [hneg_eq, intervalIntegral.integral_sub h1_int h2_int]
      have hU0 : U 0 y = u t₀ y := by dsimp only [U]; simp
      have hsub_lhs : (∫ s in (0 : ℝ)..τ,
            (v (t₀ + s) y - μ) * q_lin s y - (u (t₀ + s) y) ^ 2 * v (t₀ + s) y) =
          (∫ s in (0 : ℝ)..τ, (v (t₀ + s) y - μ) * q_lin s y) -
            (∫ s in (0 : ℝ)..τ, (u (t₀ + s) y) ^ 2 * v (t₀ + s) y) :=
        intervalIntegral.integral_sub h1_int h3_int
      have hsub_rhs : (∫ s in (0 : ℝ)..τ,
            (U s y * u (t₀ + s) y - (u (t₀ + s) y) ^ 2) * v (t₀ + s) y) =
          (∫ s in (0 : ℝ)..τ, U s y * (u (t₀ + s) y * v (t₀ + s) y)) -
            (∫ s in (0 : ℝ)..τ, (u (t₀ + s) y) ^ 2 * v (t₀ + s) y) := by
        have heq : (fun s ↦ (U s y * u (t₀ + s) y - (u (t₀ + s) y) ^ 2) * v (t₀ + s) y) =
            fun s ↦ U s y * (u (t₀ + s) y * v (t₀ + s) y) -
              (u (t₀ + s) y) ^ 2 * v (t₀ + s) y := funext fun s ↦ by ring
        rw [heq, intervalIntegral.integral_sub h2_int h3_int]
      rw [hsplit1] at hftc_prod
      dsimp only [Pi.mul_apply] at hftc_prod
      rw [add_zero, hU0] at hftc_prod
      linarith
    have hD_int_eq :
        (∫ s in (0 : ℝ)..τ, ε⁻¹ * (v (t₀ + s) y - μ) * q_lin s y -
            ε⁻¹ * (u (t₀ + s) y) ^ 2 * v (t₀ + s) y) =
          ε⁻¹ * ((v (t₀ + τ) y - μ) * U τ y - (v t₀ y - μ) * u t₀ y) +
            ε⁻¹ * ∫ s in (0 : ℝ)..τ, D s y * u (t₀ + s) y * v (t₀ + s) y := by
      have hcongr : (fun s ↦ ε⁻¹ * (v (t₀ + s) y - μ) * q_lin s y -
            ε⁻¹ * (u (t₀ + s) y) ^ 2 * v (t₀ + s) y) =
          fun s ↦ ε⁻¹ * ((v (t₀ + s) y - μ) * q_lin s y -
            (u (t₀ + s) y) ^ 2 * v (t₀ + s) y) := funext fun s ↦ by ring
      have hD_congr : (fun s ↦ (U s y * u (t₀ + s) y - (u (t₀ + s) y) ^ 2) * v (t₀ + s) y) =
          fun s ↦ D s y * u (t₀ + s) y * v (t₀ + s) y := funext fun s ↦ by
        dsimp only [D]; ring
      rw [hcongr, intervalIntegral.integral_const_mul, hibp_v, hD_congr, mul_add]
    have hq_eq_U : q_lin τ y = w₀ y + ε * (∫ s in (0 : ℝ)..τ, deriv (deriv (q_lin s)) y) +
        ε⁻¹ * ((v (t₀ + τ) y - μ) * U τ y - (v t₀ y - μ) * u t₀ y) +
        ε⁻¹ * ∫ s in (0 : ℝ)..τ, D s y * u (t₀ + s) y * v (t₀ + s) y := by
      linarith
    have hu_pde_τ := h.u_pde (by linarith [hτ.1] : 0 < t₀ + τ) y
    have hw₀_def : w₀ y = ε * deriv (deriv (u t₀)) y + ε⁻¹ * u t₀ y * (v t₀ y - μ) := rfl
    rw [hDt, hDxx]
    dsimp only [D]
    linarith
  have hT_eq : t₀ + T' = T := by dsimp only [T']; ring
  have hD_zero : ∀ τ ∈ Icc 0 T', ∀ y, D τ y = 0 :=
    diff_eq_zero_of_pde hT' hε hBu0 hBv0 (by positivity) t₀ h.continuousOn_u h.continuousOn_v
      (fun s hs y ↦ hu_bd s (hT_eq ▸ hs) y)
      (fun s hs y ↦ ((hv_reg s (hT_eq ▸ hs)).2 y).1)
      ht₀ hD_cont hD_bd hD_0 hD_cd2 hD_diff_t hD_pde
  refine ⟨q_lin, hq_c2, hq_pde, fun s hs y ↦ ?_⟩
  have hU_eq_u : ∀ τ ∈ Icc 0 T', U τ y = u (t₀ + τ) y := fun τ hτ ↦ by
    have h0 := hD_zero τ hτ y
    dsimp only [D] at h0
    linarith
  have hs_sub : s - t₀ ∈ Ioo 0 T' := ⟨sub_pos.mpr hs.1, sub_lt_sub_right hs.2 t₀⟩
  have hI_da : HasDerivAt (fun r ↦ U r y) (q_lin (s - t₀) y) (s - t₀) := by
    have hI := intervalIntegral.integral_hasDerivAt_right
      (hq_int (s - t₀) (Ioo_subset_Icc_self hs_sub) y)
      (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
        (((hq_slice y).mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
        (Ioo_mem_nhds hs_sub.1 hs_sub.2))
      ((hq_slice y).continuousAt (Icc_mem_nhds hs_sub.1 hs_sub.2))
    exact ((hasDerivAt_const (s - t₀) (u t₀ y)).add hI).congr_deriv (zero_add _)
  have hU_shift : HasDerivAt (fun r ↦ U (r - t₀) y) (q_lin (s - t₀) y) s := by
    have hc := hI_da.comp s ((hasDerivAt_id s).sub_const t₀)
    simpa [Function.comp_def, mul_one] using hc
  have hu_ev : (fun r ↦ U (r - t₀) y) =ᶠ[𝓝 s] fun r ↦ u r y := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
    have hr_cc : r - t₀ ∈ Icc 0 T' := ⟨sub_nonneg.mpr hr.1.le, sub_le_sub_right hr.2.le t₀⟩
    have h1 := hU_eq_u (r - t₀) hr_cc
    rwa [add_sub_cancel] at h1
  exact (hU_shift.congr_of_eventuallyEq hu_ev.symm).deriv

/-- Interior spatial $C^2$ regularity, temporal differentiability, and the differentiated viscous
Eikonal PDE for the Hopf--Cole velocity $\psi(t, x) = \partial_t (\varepsilon \ln u(t, x))$
on $(0, \infty) \times \mathbb{R}$. -/
theorem isDiffSol_hopfCole_interior_smooth {ε μ Mu Mv Mv1 Mv2 : ℝ} (hε : 0 < ε)
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsDiffSol ε μ u₀ v₀ u v)
    (hu₀_cd : ContDiff ℝ 2 u₀) (hu₀_pos : ∀ x, 0 < u₀ x) (hu₀_le : ∀ x, u₀ x ≤ Mu)
    (hu₀_lip : ∃ Lu : ℝ≥0, LipschitzWith Lu u₀)
    (hv₀_cd : ContDiff ℝ 2 v₀) (hv₀_nn : ∀ x, 0 ≤ v₀ x) (hv₀_le : ∀ x, v₀ x ≤ Mv)
    (hv₀_lip : ∃ Lv : ℝ≥0, LipschitzWith Lv v₀)
    (hv₀_d1_bd : ∀ x, |deriv v₀ x| ≤ Mv1) (hv₀_d2_bd : ∀ x, |deriv (deriv v₀) x| ≤ Mv2) :
    let φ := fullHopfCole ε u
    let ψ : ℝ → ℝ → ℝ := fun t x ↦ deriv (fun s ↦ φ s x) t
    (∀ t > 0, ContDiff ℝ 2 (ψ t)) ∧
    (∀ t > 0, ∀ x, DifferentiableAt ℝ (fun s ↦ ψ s x) t) ∧
    (∀ t > 0, ∀ x, deriv (fun s ↦ ψ s x) t =
      ε * deriv (deriv (ψ t)) x + 2 * deriv (φ t) x * deriv (ψ t) x - u t x * v t x) := by
  intro φ ψ
  have hψ_eq : ∀ {s : ℝ} (hs : 0 < s) (x : ℝ), ψ s x = ε * deriv (fun r ↦ u r x) s / u s x := by
    intro s hs x
    have hu_pos := h.pos_u hε hu₀_pos s hs.le x
    have hda : HasDerivAt (fun r ↦ φ r x) (ε * deriv (fun r ↦ u r x) s / u s x) s := by
      have hlog := ((h.differentiableAt_u_t hs x).hasDerivAt.log hu_pos.ne').const_mul ε
      refine hlog.congr_deriv ?_; ring
    exact hda.deriv
  have hu_cd2_all : ∀ s ≥ 0, ContDiff ℝ 2 (u s) :=
    (h.interior_regular hε hu₀_cd (fun x ↦ (hu₀_pos x).le) hu₀_le hu₀_lip
      hv₀_cd hv₀_nn hv₀_le hv₀_lip).1
  have hmain : ∀ t > 0, ContDiff ℝ 2 (ψ t) ∧ ∀ x,
      DifferentiableAt ℝ (fun s ↦ ψ s x) t ∧
      deriv (fun s ↦ ψ s x) t =
        ε * deriv (deriv (ψ t)) x + 2 * deriv (φ t) x * deriv (ψ t) x - u t x * v t x := by
    intro t ht
    obtain ⟨q_lin, hq_c2, hq_pde, hdu_eq⟩ := psi_eq_q_lin_on_slab hε h hu₀_cd hu₀_pos hu₀_le
      hu₀_lip hv₀_cd hv₀_nn hv₀_le hv₀_lip hv₀_d1_bd hv₀_d2_bd ht
    set t₀ := t / 2
    set T := t + 1
    set T' := T - t₀
    have ht_oo : t ∈ Ioo t₀ T := ⟨half_lt_self ht, by dsimp only [T]; linarith⟩
    have ht_sub_oc : t - t₀ ∈ Ioc 0 T' := ⟨sub_pos.mpr ht_oo.1, sub_le_sub_right ht_oo.2.le t₀⟩
    have ht_sub_oo : t - t₀ ∈ Ioo 0 T' := ⟨sub_pos.mpr ht_oo.1, sub_lt_sub_right ht_oo.2 t₀⟩
    have hψ_fun : ψ t = fun x ↦ ε * q_lin (t - t₀) x / u t x := by
      ext x; rw [hψ_eq ht x, hdu_eq t ht_oo x]
    have hψ_cd2 : ContDiff ℝ 2 (ψ t) := by
      rw [hψ_fun]
      exact (contDiff_const.mul (hq_c2 (t - t₀) ht_sub_oc)).div (hu_cd2_all t ht.le)
        fun x ↦ (h.pos_u hε hu₀_pos t ht.le x).ne'
    refine ⟨hψ_cd2, fun x ↦ ?_⟩
    have hq_cd2 : ContDiff ℝ 2 (q_lin (t - t₀)) := hq_c2 (t - t₀) ht_sub_oc
    have hu_cd2 : ContDiff ℝ 2 (u t) := hu_cd2_all t ht.le
    have hu_pos : 0 < u t x := h.pos_u hε hu₀_pos t ht.le x
    have hq_da_t : HasDerivAt (fun s ↦ q_lin (s - t₀) x)
        (deriv (fun r ↦ q_lin r x) (t - t₀)) t := by
      have hc := (hq_pde (t - t₀) ht_sub_oo x).1.hasDerivAt.comp t ((hasDerivAt_id t).sub_const t₀)
      simpa [Function.comp_def, mul_one] using hc
    have hu_da_t : HasDerivAt (fun s ↦ u s x) (q_lin (t - t₀) x) t := by
      have hd := (h.differentiableAt_u_t ht x).hasDerivAt
      rwa [hdu_eq t ht_oo x] at hd
    have hψ_da : HasDerivAt (fun s ↦ ε * q_lin (s - t₀) x / u s x)
        ((ε * deriv (fun r ↦ q_lin r x) (t - t₀) * u t x -
            ε * q_lin (t - t₀) x * q_lin (t - t₀) x) / (u t x) ^ 2) t := by
      have hd := (hq_da_t.const_mul ε).div hu_da_t hu_pos.ne'
      refine hd.congr_deriv ?_; ring
    have hψ_ev : (fun s ↦ ψ s x) =ᶠ[𝓝 t] fun s ↦ ε * q_lin (s - t₀) x / u s x := by
      filter_upwards [Ioo_mem_nhds ht_oo.1 ht_oo.2] with s hs
      have hs_pos : 0 < s := (half_pos ht).trans hs.1
      rw [hψ_eq hs_pos x, hdu_eq s hs x]
    have hψ_da' := hψ_da.congr_of_eventuallyEq hψ_ev
    refine ⟨hψ_da'.differentiableAt, ?_⟩
    rw [hψ_da'.deriv]
    have hq_x_da := (hq_cd2.differentiable (by norm_num) x).hasDerivAt
    have hu_x_da := (hu_cd2.differentiable (by norm_num) x).hasDerivAt
    have hq_d1_cd : ContDiff ℝ 1 (deriv (q_lin (t - t₀))) := contDiff_two_deriv_one' hq_cd2
    have hu_d1_cd : ContDiff ℝ 1 (deriv (u t)) := contDiff_two_deriv_one' hu_cd2
    have hq_d1_da := (hq_d1_cd.differentiable one_ne_zero x).hasDerivAt
    have hu_d1_da := (hu_d1_cd.differentiable one_ne_zero x).hasDerivAt
    have hdψ_x : ∀ y, HasDerivAt (ψ t)
        ((ε * deriv (q_lin (t - t₀)) y * u t y - ε * q_lin (t - t₀) y * deriv (u t) y) /
          (u t y) ^ 2) y := fun y ↦ by
      rw [hψ_fun]
      have hd := (((hq_cd2.differentiable (by norm_num) y).hasDerivAt.const_mul ε).div
        (hu_cd2.differentiable (by norm_num) y).hasDerivAt
        (h.pos_u hε hu₀_pos t ht.le y).ne')
      refine hd.congr_deriv ?_; ring
    have hdψ_fun : deriv (ψ t) = fun y ↦
        (ε * deriv (q_lin (t - t₀)) y * u t y - ε * q_lin (t - t₀) y * deriv (u t) y) /
          (u t y) ^ 2 := funext fun y ↦ (hdψ_x y).deriv
    have hnum_da : HasDerivAt
        (fun y ↦ ε * deriv (q_lin (t - t₀)) y * u t y - ε * q_lin (t - t₀) y * deriv (u t) y)
        (ε * deriv (deriv (q_lin (t - t₀))) x * u t x - ε * q_lin (t -
          t₀) x * deriv (deriv (u t)) x)
        x := by
      have hA := ((hq_d1_da.const_mul ε).mul hu_x_da)
      have hB := ((hq_x_da.const_mul ε).mul hu_d1_da)
      refine (hA.sub hB).congr_deriv ?_; ring
    have hden_da : HasDerivAt (fun y ↦ (u t y) ^ 2) (2 * u t x * deriv (u t) x) x := by
      refine ((hu_x_da.mul hu_x_da).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ by simp only [Pi.mul_apply, sq])).congr_deriv (by ring)
    have hd2ψ : deriv (deriv (ψ t)) x =
        ((ε * deriv (deriv (q_lin (t - t₀))) x * u t x -
            ε * q_lin (t - t₀) x * deriv (deriv (u t)) x) * (u t x) ^ 2 -
          (ε * deriv (q_lin (t - t₀)) x * u t x - ε * q_lin (t - t₀) x * deriv (u t) x) *
            (2 * u t x * deriv (u t) x)) / ((u t x) ^ 2) ^ 2 := by
      rw [hdψ_fun]
      exact (hnum_da.div hden_da (pow_ne_zero 2 hu_pos.ne')).deriv
    have hdφ : deriv (φ t) x = ε * deriv (u t) x / u t x := by
      have hd : HasDerivAt (fun y ↦ φ t y) (ε * deriv (u t) x / u t x) x := by
        have hlog := (hu_x_da.log hu_pos.ne').const_mul ε
        refine hlog.congr_deriv ?_; ring
      exact hd.deriv
    have hpde_q := (hq_pde (t - t₀) ht_sub_oo x).2
    have hpde_u := h.u_pde ht x
    rw [hdu_eq t ht_oo x] at hpde_u
    rw [add_sub_cancel] at hpde_q
    rw [hd2ψ, hdφ, (hdψ_x x).deriv]
    have hne : u t x ≠ 0 := hu_pos.ne'
    have hq_val : ε * deriv (fun r ↦ q_lin r x) (t - t₀) =
        ε ^ 2 * deriv (deriv (q_lin (t - t₀))) x +
          (v t x - μ) * q_lin (t - t₀) x - (u t x) ^ 2 * v t x := by
      have h1 := congr_arg (ε * ·) hpde_q
      have he : ε * (ε⁻¹ * (v t x - μ) * q_lin (t - t₀) x - ε⁻¹ * (u t x) ^ 2 * v t x) =
          (v t x - μ) * q_lin (t - t₀) x - (u t x) ^ 2 * v t x := by
        field_simp [hε.ne']
      linarith
    have hu_val : ε ^ 2 * deriv (deriv (u t)) x =
        ε * q_lin (t - t₀) x - u t x * (v t x - μ) := by
      have h1 := congr_arg (ε * ·) hpde_u
      have he : ε * (ε⁻¹ * u t x * (v t x - μ)) = u t x * (v t x - μ) := by
        field_simp [hε.ne']
      linarith
    have hmul_q : ε * deriv (fun r ↦ q_lin r x) (t - t₀) * u t x =
        (ε ^ 2 * deriv (deriv (q_lin (t - t₀))) x +
          (v t x - μ) * q_lin (t - t₀) x - (u t x) ^ 2 * v t x) * u t x :=
      congr_arg (· * u t x) hq_val
    have h1_calc :
        (ε * deriv (fun r ↦ q_lin r x) (t - t₀) * u t x -
            ε * q_lin (t - t₀) x * q_lin (t - t₀) x) / u t x ^ 2 =
        (ε ^ 2 * deriv (deriv (q_lin (t - t₀))) x * u t x +
          (v t x - μ) * q_lin (t - t₀) x * u t x - u t x ^ 3 * v t x -
          ε * q_lin (t - t₀) x ^ 2) / u t x ^ 2 := by
      rw [hmul_q]; ring_nf
    have h2_calc :
        ε * (((ε * deriv (deriv (q_lin (t - t₀))) x * u t x -
              ε * q_lin (t - t₀) x * deriv (deriv (u t)) x) * u t x ^ 2 -
            (ε * deriv (q_lin (t - t₀)) x * u t x - ε * q_lin (t - t₀) x * deriv (u t) x) *
              (2 * u t x * deriv (u t) x)) / ((u t x) ^ 2) ^ 2) +
          2 * (ε * deriv (u t) x / u t x) *
            ((ε * deriv (q_lin (t - t₀)) x * u t x - ε * q_lin (t - t₀) x * deriv (u t) x) /
              u t x ^ 2) - u t x * v t x =
        (ε ^ 2 * deriv (deriv (q_lin (t - t₀))) x * u t x -
          ε ^ 2 * q_lin (t - t₀) x * deriv (deriv (u t)) x -
          u t x ^ 3 * v t x) / u t x ^ 2 := by
      field_simp [hne]; ring
    rw [h1_calc, h2_calc]
    have hdiff_num :
        (ε ^ 2 * deriv (deriv (q_lin (t - t₀))) x * u t x +
          (v t x - μ) * q_lin (t - t₀) x * u t x - u t x ^ 3 * v t x -
          ε * q_lin (t - t₀) x ^ 2) -
        (ε ^ 2 * deriv (deriv (q_lin (t - t₀))) x * u t x -
          ε ^ 2 * q_lin (t - t₀) x * deriv (deriv (u t)) x -
          u t x ^ 3 * v t x) = 0 := by
      linear_combination q_lin (t - t₀) x * hu_val
    field_simp [hne]
    linear_combination hdiff_num
  exact ⟨fun t ht ↦ (hmain t ht).1, fun t ht x ↦ ((hmain t ht).2 x).1,
    fun t ht x ↦ ((hmain t ht).2 x).2⟩

/-- Specialization of `isDiffSol_hopfCole_interior_smooth` to initial data satisfying
`IsFullInitAssump`. -/
theorem IsDiffSol.hopfCole_interior_smooth_of_initAssump {ε μ C₀ : ℝ}
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsDiffSol ε μ u₀ v₀ u v)
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀) :
    let φ := fullHopfCole ε u
    let ψ : ℝ → ℝ → ℝ := fun t x ↦ deriv (fun s ↦ φ s x) t
    (∀ t > 0, ContDiff ℝ 2 (ψ t)) ∧
    (∀ t > 0, ∀ x, DifferentiableAt ℝ (fun s ↦ ψ s x) t) ∧
    (∀ t > 0, ∀ x, deriv (fun s ↦ ψ s x) t =
      ε * deriv (deriv (ψ t)) x + 2 * deriv (φ t) x * deriv (ψ t) x - u t x * v t x) := by
  have hAssump' := hAssump
  obtain ⟨hε, _, hC₀, hu₀_cd, hv₀_cd, hu₀_bd, _, _, hv₀_pos, _, _, _, hdw₀_d2, hdw₀_d1⟩ := hAssump
  obtain ⟨hu₀_lip, hv₀_lip⟩ := initAssump_lipschitz hAssump'
  have hu₀_pos : ∀ x, 0 < u₀ x := fun x ↦ (hu₀_bd x).1
  have hu₀_le : ∀ x, u₀ x ≤ C₀ / ε := fun x ↦ (le_div_iff₀' hε).mpr (hu₀_bd x).2
  have hv₀_nn : ∀ x, 0 ≤ v₀ x := fun x ↦ (hv₀_pos x).le
  have hw₀_abs : ∀ x, |Real.log (v₀ x)| ≤ C₀ := fun x ↦ by
    linarith [hdw₀_d1 x, abs_nonneg (deriv (fun y ↦ Real.log (v₀ y)) x)]
  have hdw₀_abs : ∀ x, |deriv (fun y ↦ Real.log (v₀ y)) x| ≤ C₀ := fun x ↦ by
    linarith [hdw₀_d1 x, abs_nonneg (Real.log (v₀ x))]
  have hv₀_le : ∀ x, v₀ x ≤ Real.exp C₀ := fun x ↦ by
    rw [← Real.exp_log (hv₀_pos x)]
    exact Real.exp_le_exp.mpr (abs_le.mp (hw₀_abs x)).2
  have hw₀_c2 : ContDiff ℝ 2 (fun y ↦ Real.log (v₀ y)) := hv₀_cd.log fun y ↦ (hv₀_pos y).ne'
  have hdv₀_eq : deriv v₀ = fun y ↦ v₀ y * deriv (fun z ↦ Real.log (v₀ z)) y := funext fun y ↦ by
    have hd := ((hw₀_c2.differentiable (by norm_num) y).hasDerivAt).exp
    have h1 : Real.exp (Real.log (v₀ y)) = v₀ y := Real.exp_log (hv₀_pos y)
    have hd' : HasDerivAt v₀ (v₀ y * deriv (fun z ↦ Real.log (v₀ z)) y) y := by
      refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun z ↦
        (Real.exp_log (hv₀_pos z)).symm)).congr_deriv ?_
      rw [h1]
    exact hd'.deriv
  have hv₀_d1_bd : ∀ x, |deriv v₀ x| ≤ Real.exp C₀ * C₀ := fun x ↦ by
    rw [hdv₀_eq, abs_mul, abs_of_pos (hv₀_pos x)]
    exact mul_le_mul (hv₀_le x) (hdw₀_abs x) (abs_nonneg _) (Real.exp_pos _).le
  have hv₀_d2_bd : ∀ x, |deriv (deriv v₀) x| ≤ Real.exp C₀ * (C₀ ^ 2 + C₀ / ε) := fun x ↦ by
    have hw₀_d1_c1 : ContDiff ℝ 1 (deriv (fun z ↦ Real.log (v₀ z))) :=
      contDiff_two_deriv_one' hw₀_c2
    have hprod : HasDerivAt (fun y ↦ v₀ y * deriv (fun z ↦ Real.log (v₀ z)) y)
        (deriv v₀ x * deriv (fun z ↦ Real.log (v₀ z)) x +
          v₀ x * deriv (deriv (fun z ↦ Real.log (v₀ z))) x) x :=
      (hv₀_cd.differentiable (by norm_num) x).hasDerivAt.mul
        (hw₀_d1_c1.differentiable one_ne_zero x).hasDerivAt
    rw [hdv₀_eq, hprod.deriv]
    have h1 : |deriv v₀ x * deriv (fun z ↦ Real.log (v₀ z)) x| ≤ Real.exp C₀ * C₀ * C₀ := by
      rw [abs_mul]
      exact mul_le_mul (hv₀_d1_bd x) (hdw₀_abs x) (abs_nonneg _) (by positivity)
    have hdd_le : |deriv (deriv (fun z ↦ Real.log (v₀ z))) x| ≤ C₀ / ε :=
      (le_div_iff₀' hε).mpr (hdw₀_d2 x)
    have h2 : |v₀ x * deriv (deriv (fun z ↦ Real.log (v₀ z))) x| ≤ Real.exp C₀ * (C₀ / ε) := by
      rw [abs_mul, abs_of_pos (hv₀_pos x)]
      exact mul_le_mul (hv₀_le x) hdd_le (abs_nonneg _) (Real.exp_pos _).le
    calc |deriv v₀ x * deriv (fun z ↦ Real.log (v₀ z)) x +
            v₀ x * deriv (deriv (fun z ↦ Real.log (v₀ z))) x|
        ≤ |deriv v₀ x * deriv (fun z ↦ Real.log (v₀ z)) x| +
            |v₀ x * deriv (deriv (fun z ↦ Real.log (v₀ z))) x| := abs_add_le _ _
      _ ≤ Real.exp C₀ * C₀ * C₀ + Real.exp C₀ * (C₀ / ε) := add_le_add h1 h2
      _ = Real.exp C₀ * (C₀ ^ 2 + C₀ / ε) := by ring
  exact isDiffSol_hopfCole_interior_smooth hε h hu₀_cd hu₀_pos hu₀_le hu₀_lip
    hv₀_cd hv₀_nn hv₀_le hv₀_lip hv₀_d1_bd hv₀_d2_bd

end

end Papers.arxiv_2209_00100
