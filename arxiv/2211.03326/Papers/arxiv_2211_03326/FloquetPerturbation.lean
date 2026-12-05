module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahiro Kaminaga, "Perturbation of
   discriminant for one-dimensional discrete Schr\"odinger operator with sparse periodic
   potential", arXiv:2211.03326 (v1), https://arxiv.org/abs/2211.03326. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_03326.Defs
public import Papers.arxiv_2211_03326.SpectralCharacterization
public import Papers.arxiv_2211_03326.ChebyshevDiscriminant
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Asymptotics.Defs

import PaperLib.Analysis.Analytic.TaylorHadamard
import PaperLib.Combinatorics.Analytic.LagrangeInversion
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Analytic.TaylorSeries

/-!
# Floquet Spectrum Perturbations for Small and Large Potential Amplitude

Formalizes Section 6 of Kaminaga (`arXiv:2211.03326v1`): the analytic Lagrange inversion theorem
(proved under standard Lean axioms), a two-parameter simple-root perturbation lemma via the analytic
implicit root theorem, the small-`|v|` Floquet perturbation expansion near $\alpha_j$, the explicit
$L = 5$ spectral curve equations at $v = i/2$ and $v = 5i$, and the large-`|v|` Floquet
perturbation expansion near $\beta_k$ (with counterexamples and sharp repair).

## Main declarations

- `lagrange_inversion`: analytic Lagrange inversion theorem (`thm:Lagrange`).
- `analyticAt_prod_hasFDerivAt_isBigO`, `simple_root_perturb`: two-variable analytic Taylor
  expansion and simple-root perturbation lemma (`lem:Taylorapprox`).
- `floquet_small_v_analytic`, `floquet_small_v`: small-`|v|` Floquet perturbation near
  $\alpha_j = 2\cos\frac{(2j-1)\pi}{2L}$ (`thm:localstructure`).
- `T_five_half_re`, `T_five_half_im`, `U_four_half_re`, `U_four_half_im`,
  `discriminant_five_half_I_re`, `discriminant_five_half_I_im`,
  `mem_sparseFloquetSpectrum_five_half_I_iff`, `discriminant_five_five_mul_I_re`,
  `discriminant_five_five_mul_I_im`, `mem_sparseFloquetSpectrum_five_five_mul_I_iff`: explicit
  $L = 5$ level-curve formulas (`ex:L5a05` and `ex:L5a5`).
- `thm_localstructure2_literal_false`, `thm_localstructure2_literal_pi_div_two_false`,
  `floquet_large_v_analytic`, `floquet_large_v_repaired`: disproofs of the literal formula in
  `thm:localstructure2` and the repaired large-`|v|` expansion near
  $\beta_k = 2\cos\frac{k\pi}{L}$.

## Source correspondence

Corresponds to `SparsePeriodicPotentialArXiv.tex`
(`arXiv:2211.03326v1`), Section 6 (`thm:Lagrange`, `lem:Taylorapprox`, `thm:localstructure`,
`ex:L5a05`, `thm:localstructure2`, and `ex:L5a5`, lines 722–873).
-/

public section

noncomputable section

open scoped Topology
open Polynomial Polynomial.Chebyshev Filter Asymptotics

namespace Papers.arxiv_2211_03326

/-! ### 1. Analytic Lagrange Inversion (`thm:Lagrange`) -/

private lemma poly_trunc_eval_isBigO {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    (fun z : ℂ ↦ f z - ∑ k ∈ Finset.range (n + 1),
        PowerSeries.coeff k (TauCeti.taylorSeries f 0) * z ^ k) =O[𝓝 0]
      fun z : ℂ ↦ ‖z‖ ^ (n + 1) := by
  have hfp := hf.hasFPowerSeriesAt
  refine (hfp.isBigO_sub_partialSum_pow (n + 1)).congr'
    (Eventually.of_forall fun z ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  rw [zero_add, FormalMultilinearSeries.partialSum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, hfp.coeff_taylorSeries k,
    FormalMultilinearSeries.coeff_ofScalars]

private lemma coeff_eq_zero_of_poly_isBigO {Q : ℂ[X]} {n : ℕ}
    (hQ : (fun z : ℂ ↦ Q.eval z) =O[𝓝 0] fun z : ℂ ↦ ‖z‖ ^ (n + 1)) :
    ∀ m ≤ n, Q.coeff m = 0 := by
  intro m hm
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    obtain ⟨S, hS⟩ := Polynomial.X_pow_dvd_iff.mpr fun k hk ↦
      ih k hk (lt_of_lt_of_le hk hm).le
    have hQm : Q.coeff m = S.eval 0 := by
      rw [hS, Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
        Polynomial.coeff_zero_eq_eval_zero]
    rw [hQm]
    obtain ⟨C, hC⟩ := hQ.bound
    have hle : (fun z : ℂ ↦ ‖S.eval z‖) ≤ᶠ[𝓝[≠] 0] fun z : ℂ ↦ C * ‖z‖ ^ (n + 1 - m) := by
      filter_upwards [hC.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hz0
      have hzm : 0 < ‖z‖ ^ m := pow_pos (norm_pos_iff.mpr hz0) m
      have hQeval : Q.eval z = z ^ m * S.eval z := by simp [hS]
      rw [hQeval, norm_mul, norm_pow,
        Real.norm_of_nonneg (pow_nonneg (norm_nonneg z) (n + 1))] at hz
      have hpow : ‖z‖ ^ (n + 1) = ‖z‖ ^ m * ‖z‖ ^ (n + 1 - m) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      rw [hpow] at hz
      exact le_of_mul_le_mul_left (hz.trans_eq (by ring)) hzm
    have ht0 : Tendsto (fun z : ℂ ↦ C * ‖z‖ ^ (n + 1 - m)) (𝓝[≠] 0) (𝓝 0) := by
      have h1 : Tendsto (fun z : ℂ ↦ ‖z‖ ^ (n + 1 - m)) (𝓝 0) (𝓝 0) := by
        simpa [Nat.sub_ne_zero_of_lt (by omega : m < n + 1)] using
          ((continuous_norm.continuousAt (x := (0 : ℂ))).tendsto.pow (n + 1 - m))
      simpa using (tendsto_const_nhds.mul (h1.mono_left nhdsWithin_le_nhds))
    exact tendsto_nhds_unique (S.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds ht0 (Eventually.of_forall fun _ ↦ norm_nonneg _) hle))

private lemma poly_trunc_pow_coeff (V : PowerSeries ℂ) (n : ℕ) :
    let Vn : ℂ[X] := ∑ i ∈ Finset.range (n + 1), Polynomial.C (PowerSeries.coeff i V) * X ^ i
    ∀ k : ℕ, ∀ m ≤ n, (Vn ^ k).coeff m = PowerSeries.coeff m (V ^ k) := by
  intro Vn k
  induction k with
  | zero =>
    intro m _
    simp [Polynomial.coeff_one, PowerSeries.coeff_one]
  | succ k ih =>
    intro m hm
    rw [pow_succ, pow_succ, Polynomial.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [ih p.1 (by omega)]
    congr 1
    simp only [Vn, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single p.2]
    · simp
    · intro b _ hbp; simp [Ne.symm hbp]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

private lemma coeff_subst_trunc_eq {U V : PowerSeries ℂ}
    (hV0 : PowerSeries.constantCoeff V = 0) (n m : ℕ) (hm : m ≤ n) :
    PowerSeries.coeff m (U.subst V) =
      (∑ k ∈ Finset.range (n + 1), Polynomial.C (PowerSeries.coeff k U) *
        (∑ i ∈ Finset.range (n + 1),
          Polynomial.C (PowerSeries.coeff i V) * X ^ i) ^ k).coeff m := by
  have hVs : PowerSeries.HasSubst V := .of_constantCoeff_zero' hV0
  rw [PowerSeries.coeff_subst' hVs]
  have hzero : ∀ d ≥ n + 1, PowerSeries.coeff d U • PowerSeries.coeff m (V ^ d) = 0 := by
    intro d hd
    obtain ⟨W, hW⟩ := pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hV0) d
    have hcoeff0 : PowerSeries.coeff m (V ^ d) = 0 := by
      rw [hW, PowerSeries.coeff_X_pow_mul']
      simp [show ¬ d ≤ m by omega]
    rw [hcoeff0, smul_zero]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1)) (fun d hd ↦ by
    rw [Function.mem_support] at hd
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    push Not at hge
    exact hd (hzero d hge))]
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [poly_trunc_pow_coeff V n k m hm]

private lemma taylorSeries_comp_zero {u v : ℂ → ℂ} (hu : AnalyticAt ℂ u 0)
    (hv : AnalyticAt ℂ v 0) (hv0 : v 0 = 0) :
    TauCeti.taylorSeries (u ∘ v) 0 =
      (TauCeti.taylorSeries u 0).subst (TauCeti.taylorSeries v 0) := by
  ext n
  set U := TauCeti.taylorSeries u 0
  set V := TauCeti.taylorSeries v 0
  have hV0 : PowerSeries.constantCoeff V = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, TauCeti.coeff_taylorSeries]
    simpa using hv0
  let Vn : ℂ[X] := ∑ i ∈ Finset.range (n + 1), Polynomial.C (PowerSeries.coeff i V) * X ^ i
  let P : ℂ[X] := ∑ k ∈ Finset.range (n + 1), Polynomial.C (PowerSeries.coeff k U) * Vn ^ k
  have hv_bigO : v =O[𝓝 0] fun z : ℂ ↦ ‖z‖ := by
    have h1 : (fun z : ℂ ↦ v z - v 0) =O[𝓝 0] fun z : ℂ ↦ z - 0 :=
      hv.differentiableAt.hasDerivAt.isBigO_sub
    simpa [hv0] using h1.norm_right
  have hv_trunc : (fun z : ℂ ↦ v z - Vn.eval z) =O[𝓝 0] fun z : ℂ ↦ ‖z‖ ^ (n + 1) := by
    refine (poly_trunc_eval_isBigO hv n).congr' (Eventually.of_forall fun z ↦ ?_)
      (Eventually.of_forall fun _ ↦ rfl)
    simp only [Vn, Polynomial.eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, V]
  have hpow_diff : ∀ k : ℕ,
      (fun z : ℂ ↦ (v z) ^ k - (Vn.eval z) ^ k) =O[𝓝 0] fun z : ℂ ↦ ‖z‖ ^ (n + 1) := by
    intro k
    induction k with
    | zero => simpa using Asymptotics.isBigO_zero (fun z : ℂ ↦ ‖z‖ ^ (n + 1)) (𝓝 0)
    | succ k ih =>
      have h1 : (fun z : ℂ ↦ (v z - Vn.eval z) * (v z) ^ k) =O[𝓝 0]
          fun z : ℂ ↦ ‖z‖ ^ (n + 1) := by
        simpa using hv_trunc.mul ((hv.continuousAt.pow k).isBigO_one ℝ)
      have h2 : (fun z : ℂ ↦ Vn.eval z * ((v z) ^ k - (Vn.eval z) ^ k)) =O[𝓝 0]
          fun z : ℂ ↦ ‖z‖ ^ (n + 1) := by
        simpa using (Vn.continuous.continuousAt.isBigO_one ℝ).mul ih
      exact (h1.add h2).congr' (Eventually.of_forall fun z ↦ by ring)
        (Eventually.of_forall fun _ ↦ rfl)
  have hu_comp : (fun z : ℂ ↦ u (v z) - ∑ k ∈ Finset.range (n + 1),
      PowerSeries.coeff k U * (v z) ^ k) =O[𝓝 0] fun z : ℂ ↦ ‖z‖ ^ (n + 1) := by
    have ht : Tendsto v (𝓝 0) (𝓝 0) := by simpa [hv0] using hv.continuousAt.tendsto
    have hcomp := (poly_trunc_eval_isBigO hu n).comp_tendsto ht
    have hv_pow : (fun z : ℂ ↦ ‖v z‖ ^ (n + 1)) =O[𝓝 0] fun z : ℂ ↦ ‖z‖ ^ (n + 1) := by
      simpa using hv_bigO.norm_left.pow (n + 1)
    exact hcomp.trans hv_pow
  have hP_eval : ∀ z : ℂ, P.eval z =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k U * (Vn.eval z) ^ k := fun z ↦ by
    simp only [P, Polynomial.eval_finsetSum, eval_mul, eval_C, eval_pow]
  have huv_sub_P : (fun z : ℂ ↦ (u ∘ v) z - P.eval z) =O[𝓝 0] fun z : ℂ ↦ ‖z‖ ^ (n + 1) := by
    have hsum_raw : (∑ k ∈ Finset.range (n + 1), fun z : ℂ ↦
        PowerSeries.coeff k U * ((v z) ^ k - (Vn.eval z) ^ k)) =O[𝓝 0]
        fun z : ℂ ↦ ‖z‖ ^ (n + 1) := by
      refine Asymptotics.IsBigO.sum fun k _ ↦ ?_
      obtain ⟨C, hC⟩ := (hpow_diff k).bound
      refine Asymptotics.IsBigO.of_bound (‖PowerSeries.coeff k U‖ * C) ?_
      filter_upwards [hC] with z hz
      rw [norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)
    have hsum_diff : (fun z : ℂ ↦ ∑ k ∈ Finset.range (n + 1),
        PowerSeries.coeff k U * ((v z) ^ k - (Vn.eval z) ^ k)) =O[𝓝 0]
        fun z : ℂ ↦ ‖z‖ ^ (n + 1) :=
      hsum_raw.congr' (Eventually.of_forall fun z ↦ Finset.sum_apply z _ _)
        (Eventually.of_forall fun _ ↦ rfl)
    refine (hu_comp.add hsum_diff).congr' (Eventually.of_forall fun z ↦ ?_)
      (Eventually.of_forall fun _ ↦ rfl)
    simp only [Function.comp_apply, hP_eval, Finset.sum_sub_distrib, mul_sub]
    ring
  have huv_an : AnalyticAt ℂ (u ∘ v) 0 := (hv0 ▸ hu).comp hv
  let UVn : ℂ[X] := ∑ k ∈ Finset.range (n + 1),
    Polynomial.C (PowerSeries.coeff k (TauCeti.taylorSeries (u ∘ v) 0)) * X ^ k
  have huv_trunc : (fun z : ℂ ↦ (u ∘ v) z - UVn.eval z) =O[𝓝 0] fun z : ℂ ↦ ‖z‖ ^ (n + 1) := by
    refine (poly_trunc_eval_isBigO huv_an n).congr' (Eventually.of_forall fun z ↦ ?_)
      (Eventually.of_forall fun _ ↦ rfl)
    simp only [UVn, Polynomial.eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  have hQ_isBigO : (fun z : ℂ ↦ (UVn - P).eval z) =O[𝓝 0] fun z : ℂ ↦ ‖z‖ ^ (n + 1) := by
    refine (huv_sub_P.sub huv_trunc).congr' (Eventually.of_forall fun z ↦ ?_)
      (Eventually.of_forall fun _ ↦ rfl)
    simp [Polynomial.eval_sub]
  have hQ_zero := coeff_eq_zero_of_poly_isBigO hQ_isBigO n le_rfl
  rw [Polynomial.coeff_sub, sub_eq_zero, (coeff_subst_trunc_eq hV0 n n le_rfl).symm] at hQ_zero
  have hUVn_coeff : UVn.coeff n = PowerSeries.coeff n (TauCeti.taylorSeries (u ∘ v) 0) := by
    simp only [UVn, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single n (fun k _ hk ↦ by simp [Ne.symm hk])
      (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnot)]
    simp
  exact hUVn_coeff.symm.trans hQ_zero

/-- **Analytic Lagrange Inversion (`thm:Lagrange`)**: if $f : \mathbb{C} \to \mathbb{C}$ is analytic
at $z_0$ with $f'(z_0) \ne 0$, then its local inverse $g$ is analytic at $f(z_0)$ and has the
convergent Taylor expansion $g(w) = z_0 + \sum_{n=1}^\infty \frac{g_n}{n!}(w - f(z_0))^n$ with
$g_n = \lim_{z \to z_0} \frac{d^{n-1}}{dz^{n-1}}\bigl(\frac{z - z_0}{f(z) - f(z_0)}\bigr)^n$. -/
theorem lagrange_inversion {f : ℂ → ℂ} {z₀ : ℂ} (hf : AnalyticAt ℂ f z₀)
    (hf' : deriv f z₀ ≠ 0) :
    ∃ g : ℂ → ℂ, ∃ g_coeff : ℕ → ℂ,
      AnalyticAt ℂ g (f z₀) ∧
      g (f z₀) = z₀ ∧
      (∀ᶠ w in 𝓝 (f z₀), f (g w) = w) ∧
      (∀ᶠ z in 𝓝 z₀, g (f z) = z) ∧
      (∀ᶠ w in 𝓝 (f z₀),
        HasSum (fun n : ℕ ↦
          if n = 0 then z₀ else (g_coeff n / (n.factorial : ℂ)) * (w - f z₀) ^ n) (g w) ∧
        g w = z₀ + ∑' n : ℕ,
          (g_coeff (n + 1) / ((n + 1).factorial : ℂ)) * (w - f z₀) ^ (n + 1)) ∧
      ∀ n : ℕ, 1 ≤ n →
        Tendsto (fun z ↦ iteratedDeriv (n - 1) (fun ζ ↦ ((ζ - z₀) / (f ζ - f z₀)) ^ n) z)
          (𝓝[≠] z₀) (𝓝 (g_coeff n)) := by
  let g : ℂ → ℂ := hf.hasStrictDerivAt.localInverse f (deriv f z₀) z₀ hf'
  have hg : AnalyticAt ℂ g (f z₀) := hf.analyticAt_localInverse hf'
  have hgf : ∀ᶠ z in 𝓝 z₀, g (f z) = z := hf.hasStrictDerivAt.eventually_left_inverse hf'
  have hfg : ∀ᶠ w in 𝓝 (f z₀), f (g w) = w := hf.hasStrictDerivAt.eventually_right_inverse hf'
  have hg0 : g (f z₀) = z₀ := hgf.self_of_nhds
  let g_coeff : ℕ → ℂ := fun n ↦ iteratedDeriv n g (f z₀)
  refine ⟨g, g_coeff, hg, hg0, hfg, hgf, ?_, ?_⟩
  · have hfp := hg.hasFPowerSeriesAt
    rw [hasFPowerSeriesAt_iff'] at hfp
    filter_upwards [hfp] with w hw
    have hfun : (fun n : ℕ ↦ (w - f z₀) ^ n •
        (FormalMultilinearSeries.ofScalars ℂ
          (fun m ↦ iteratedDeriv m g (f z₀) / (m.factorial : ℂ))).coeff n) =
        fun n : ℕ ↦ if n = 0 then z₀ else
          (g_coeff n / (n.factorial : ℂ)) * (w - f z₀) ^ n := by
      ext n
      rw [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm]
      cases n with
      | zero => simp [hg0]
      | succ n => simp [g_coeff]
    rw [hfun] at hw
    refine ⟨hw, ?_⟩
    have hts := hw.tsum_eq.symm
    rw [hw.summable.tsum_eq_zero_add] at hts
    simpa using hts
  · let f₀ : ℂ → ℂ := fun h ↦ f (z₀ + h) - f z₀
    let g₀ : ℂ → ℂ := fun k ↦ g (f z₀ + k) - z₀
    let ψ : ℂ → ℂ := dslope f z₀
    let ψ₀ : ℂ → ℂ := fun h ↦ ψ (z₀ + h)
    let φ : ℂ → ℂ := fun z ↦ (ψ z)⁻¹
    let φ₀ : ℂ → ℂ := fun h ↦ (ψ₀ h)⁻¹
    have hf₀_an : AnalyticAt ℂ f₀ 0 :=
      (hf.comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero z₀)).sub analyticAt_const
    have hg₀_an : AnalyticAt ℂ g₀ 0 :=
      (hg.comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero (f z₀))).sub analyticAt_const
    have hψ_an : AnalyticAt ℂ ψ z₀ := hf.dslope z₀
    have hψ₀_an : AnalyticAt ℂ ψ₀ 0 :=
      hψ_an.comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero z₀)
    have hψ_0 : ψ z₀ = deriv f z₀ := dslope_same f z₀
    have hψ₀_0 : ψ₀ 0 ≠ 0 := by simpa [ψ₀, hψ_0] using hf'
    have hφ_an : AnalyticAt ℂ φ z₀ := hψ_an.inv (by simpa [hψ_0] using hf')
    have hφ₀_an : AnalyticAt ℂ φ₀ 0 := hψ₀_an.inv hψ₀_0
    let P₀ := TauCeti.taylorSeries f₀ 0
    let Q₀ := TauCeti.taylorSeries g₀ 0
    let Ψ₀ := TauCeti.taylorSeries ψ₀ 0
    let Φ₀ := TauCeti.taylorSeries φ₀ 0
    have hΦ₀_unit : IsUnit (PowerSeries.constantCoeff Φ₀) := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, TauCeti.coeff_taylorSeries]
      simpa [φ₀] using inv_ne_zero hψ₀_0
    have hΦΨ : Φ₀ * Ψ₀ = 1 := AnalyticAt.taylorSeries_inv_mul hψ₀_an hψ₀_0
    have hf₀_eq : f₀ = (fun h : ℂ ↦ h - 0) * ψ₀ := by
      ext h
      have hs := sub_smul_dslope f z₀ (z₀ + h)
      rw [add_sub_cancel_left, smul_eq_mul] at hs
      simpa [f₀, ψ₀, ψ] using hs.symm
    have hP₀_eq : P₀ = PowerSeries.X * Ψ₀ := by
      dsimp only [P₀]
      rw [hf₀_eq, TauCeti.taylorSeries_mul (f := fun h : ℂ ↦ h - 0)
          (analyticAt_id.sub analyticAt_const) hψ₀_an,
        TauCeti.taylorSeries_sub_const]
    have hP₀_lagrange : P₀ = PowerSeries.lagrangeParam Φ₀ hΦ₀_unit := by
      refine (PowerSeries.isUnit_iff_constantCoeff.mpr hΦ₀_unit).mul_right_cancel ?_
      rw [PowerSeries.lagrangeParam_mul_self, hP₀_eq, mul_assoc, mul_comm Ψ₀ Φ₀, hΦΨ, mul_one]
    have hgf₀ : g₀ ∘ f₀ =ᶠ[𝓝 0] id := by
      have ht : Tendsto (fun h : ℂ ↦ z₀ + h) (𝓝 0) (𝓝 z₀) := by
        have hcont : Continuous (fun h : ℂ ↦ z₀ + h) := by fun_prop
        simpa using hcont.tendsto 0
      filter_upwards [ht.eventually hgf] with h hh
      simp only [Function.comp_apply, f₀, g₀, id_eq]
      rw [add_sub_cancel, hh, add_sub_cancel_left]
    have hQ₀P₀ : PowerSeries.subst P₀ Q₀ = PowerSeries.X := by
      dsimp only [Q₀, P₀]
      rw [← taylorSeries_comp_zero hg₀_an hf₀_an (by simp [f₀]),
        TauCeti.taylorSeries_congr (hgf₀.trans (.of_forall fun h ↦ (sub_zero h).symm)),
        TauCeti.taylorSeries_sub_const]
    have hQ₀_lagrange : Q₀ = PowerSeries.lagrangeSeries Φ₀ hΦ₀_unit := by
      have hP₀_sub : PowerSeries.HasSubst P₀ := by
        rw [hP₀_lagrange]
        exact .of_constantCoeff_zero' (PowerSeries.constantCoeff_lagrangeParam Φ₀ hΦ₀_unit)
      have hT_sub := PowerSeries.hasSubst_lagrangeSeries Φ₀ hΦ₀_unit
      calc Q₀
          = PowerSeries.subst PowerSeries.X Q₀ := (PowerSeries.X_subst Q₀).symm
        _ = PowerSeries.subst (PowerSeries.subst (PowerSeries.lagrangeSeries Φ₀ hΦ₀_unit) P₀)
              Q₀ := by
            rw [hP₀_lagrange, PowerSeries.subst_lagrangeSeries_right]
        _ = PowerSeries.subst (PowerSeries.lagrangeSeries Φ₀ hΦ₀_unit)
              (PowerSeries.subst P₀ Q₀) :=
            (PowerSeries.subst_comp_subst_apply hP₀_sub hT_sub Q₀).symm
        _ = PowerSeries.subst (PowerSeries.lagrangeSeries Φ₀ hΦ₀_unit) PowerSeries.X := by
            rw [hQ₀P₀]
        _ = PowerSeries.lagrangeSeries Φ₀ hΦ₀_unit := PowerSeries.subst_X hT_sub
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hcoeff_lag := PowerSeries.coeff_succ_lagrangeSeries Φ₀ hΦ₀_unit m
    rw [← hQ₀_lagrange, ← TauCeti.taylorSeries_pow hφ₀_an (m + 1)] at hcoeff_lag
    have hQ_coeff : PowerSeries.coeff (m + 1) Q₀ =
        iteratedDeriv (m + 1) g (f z₀) / ((m + 1).factorial : ℂ) := by
      rw [hg₀_an.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars]
      congr 1
      have hsub : g₀ = fun k ↦ -z₀ + g (f z₀ + k) := by ext k; simp only [g₀]; ring
      rw [hsub, iteratedDeriv_const_add (Nat.succ_pos m), iteratedDeriv_comp_const_add]
      dsimp only
      rw [add_zero]
    have hΦ_coeff : PowerSeries.coeff m (TauCeti.taylorSeries (φ₀ ^ (m + 1)) 0) =
        iteratedDeriv m (φ ^ (m + 1)) z₀ / (m.factorial : ℂ) := by
      rw [(hφ₀_an.pow (m + 1)).hasFPowerSeriesAt.coeff_taylorSeries,
        FormalMultilinearSeries.coeff_ofScalars]
      congr 1
      have hcomp : φ₀ ^ (m + 1) = fun h ↦ (φ ^ (m + 1)) (z₀ + h) := by
        ext h; simp [φ₀, φ, ψ₀, Pi.pow_apply]
      rw [hcomp, iteratedDeriv_comp_const_add]
      dsimp only
      rw [add_zero]
    rw [hQ_coeff, hΦ_coeff] at hcoeff_lag
    have hfac_m1 : ((m + 1).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
    have hfac_m : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have halg : algebraMap ℚ ℂ (1 / (m + 1 : ℚ)) = ((m : ℂ) + 1)⁻¹ := by simp [one_div]
    rw [halg] at hcoeff_lag
    have hid_deriv : g_coeff (m + 1) = iteratedDeriv m (φ ^ (m + 1)) z₀ := by
      dsimp only [g_coeff]
      have hmul := congrArg (· * ((m + 1).factorial : ℂ)) hcoeff_lag
      rw [div_mul_cancel₀ _ hfac_m1] at hmul
      rw [hmul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp [hm1, hfac_m]
    have hcont : ContinuousAt (iteratedDeriv m (φ ^ (m + 1))) z₀ := by
      let U : Set ℂ := {z | AnalyticAt ℂ (φ ^ (m + 1)) z}
      have hU_open : IsOpen U := isOpen_analyticAt ℂ (φ ^ (m + 1))
      have hzU : z₀ ∈ U := hφ_an.pow (m + 1)
      have hU_an : AnalyticOnNhd ℂ (φ ^ (m + 1)) U := fun _ hz ↦ hz
      have hU_cd : ContDiffOn ℂ ⊤ (φ ^ (m + 1)) U := hU_an.contDiffOn hU_open.uniqueDiffOn
      have hU_cont : ContinuousOn (iteratedDerivWithin m (φ ^ (m + 1)) U) U :=
        hU_cd.continuousOn_iteratedDerivWithin (by simp) hU_open.uniqueDiffOn
      have hU_eq : Set.EqOn (iteratedDerivWithin m (φ ^ (m + 1)) U)
          (iteratedDeriv m (φ ^ (m + 1))) U :=
        iteratedDerivWithin_of_isOpen hU_open
      exact (hU_cont.congr hU_eq.symm).continuousAt (hU_open.mem_nhds hzU)
    have hnhds : ∀ᶠ z in 𝓝[≠] z₀,
        iteratedDeriv (m + 1 - 1) (fun ζ ↦ ((ζ - z₀) / (f ζ - f z₀)) ^ (m + 1)) z =
          iteratedDeriv m (φ ^ (m + 1)) z := by
      rw [Nat.add_sub_cancel]
      obtain ⟨U, hU_sub, hU_open, hzU⟩ := eventually_nhds_iff.mp hgf
      rw [eventually_nhdsWithin_iff]
      refine Filter.Eventually.mono (hU_open.mem_nhds hzU) fun z hzU' hzne ↦ ?_
      have hV_mem : U \ {z₀} ∈ 𝓝 z := (hU_open.sdiff isClosed_singleton).mem_nhds ⟨hzU', hzne⟩
      refine Filter.EventuallyEq.iteratedDeriv_eq m (Filter.Eventually.mono hV_mem fun ζ hζ ↦ ?_)
      have hds : φ ζ = (ζ - z₀) / (f ζ - f z₀) := by
        simp only [φ, ψ, dslope_of_ne f hζ.2, slope_def_field, inv_div]
      simp [hds]
    rw [hid_deriv]
    exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (hnhds.mono fun z hz ↦ by simpa [Nat.add_sub_cancel] using hz.symm)

/-! ### 2. Two-Variable Taylor Expansion and `lem:Taylorapprox` -/

/-- First-order Taylor expansion with quadratic remainder for a two-variable analytic function
$\varphi : \mathbb{C} \times \mathbb{C} \to \mathbb{C}$ at $(0, 0)$. -/
theorem analyticAt_prod_hasFDerivAt_isBigO {φ : ℂ × ℂ → ℂ} (hφ : AnalyticAt ℂ φ (0, 0)) :
    HasFDerivAt φ
      (deriv (fun s : ℂ ↦ φ (s, 0)) 0 • ContinuousLinearMap.fst ℂ ℂ ℂ +
        deriv (fun t : ℂ ↦ φ (0, t)) 0 • ContinuousLinearMap.snd ℂ ℂ ℂ) (0, 0) ∧
    (fun p : ℂ × ℂ ↦ φ p -
        (φ (0, 0) + deriv (fun s : ℂ ↦ φ (s, 0)) 0 * p.1 +
          deriv (fun t : ℂ ↦ φ (0, t)) 0 * p.2)) =O[𝓝 (0, 0)]
      fun p : ℂ × ℂ ↦ (‖p.1‖ + ‖p.2‖) ^ 2 := by
  obtain ⟨q, hq⟩ := hφ
  let L : ℂ × ℂ →L[ℂ] ℂ := continuousMultilinearCurryFin1 ℂ (ℂ × ℂ) ℂ (q 1)
  have hfd : HasFDerivAt φ L (0, 0) := hq.hasFDerivAt
  have hs : HasDerivAt (fun s : ℂ ↦ φ (s, 0)) (L (1, 0)) 0 := by
    have hp : HasDerivAt (fun s : ℂ ↦ (s, (0 : ℂ))) (1, 0) 0 :=
      (hasDerivAt_id (0 : ℂ)).prodMk (hasDerivAt_const (0 : ℂ) (0 : ℂ))
    exact hfd.comp_hasDerivAt (f := fun s : ℂ ↦ (s, (0 : ℂ))) (0 : ℂ) hp
  have ht : HasDerivAt (fun t : ℂ ↦ φ (0, t)) (L (0, 1)) 0 := by
    have hp : HasDerivAt (fun t : ℂ ↦ ((0 : ℂ), t)) (0, 1) 0 :=
      (hasDerivAt_const (0 : ℂ) (0 : ℂ)).prodMk (hasDerivAt_id (0 : ℂ))
    exact (hfd.comp_hasDerivAt (0 : ℂ) hp : HasDerivAt (fun t : ℂ ↦ φ (0, t)) (L (0, 1)) 0)
  have hL_eq : L =
      deriv (fun s : ℂ ↦ φ (s, 0)) 0 • ContinuousLinearMap.fst ℂ ℂ ℂ +
        deriv (fun t : ℂ ↦ φ (0, t)) 0 • ContinuousLinearMap.snd ℂ ℂ ℂ := by
    refine ContinuousLinearMap.ext fun p ↦ ?_
    have hp : p = p.1 • (1, 0) + p.2 • (0, 1) := by ext <;> simp
    nth_rw 1 [hp]
    simp only [map_add, map_smul, add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, hs.deriv, ht.deriv]
    ring
  refine ⟨hL_eq ▸ hfd, ?_⟩
  have hbig := hq.isBigO_sub_partialSum_pow 2
  have hpart : ∀ p : ℂ × ℂ, q.partialSum 2 p =
      φ (0, 0) + deriv (fun s : ℂ ↦ φ (s, 0)) 0 * p.1 +
        deriv (fun t : ℂ ↦ φ (0, t)) 0 * p.2 := fun p ↦ by
    rw [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.sum_range_one,
      hq.coeff_zero]
    have hLval : q 1 (fun _ ↦ p) = L p := by
      change q 1 (fun _ ↦ p) = continuousMultilinearCurryFin1 ℂ (ℂ × ℂ) ℂ (q 1) p
      rw [continuousMultilinearCurryFin1_apply]
      exact congrArg (q 1) (funext fun i ↦ by fin_cases i; rfl)
    rw [hLval, hL_eq]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    ring
  have hnorm : (fun p : ℂ × ℂ ↦ ‖p‖ ^ 2) =O[𝓝 (0, 0)] fun p : ℂ × ℂ ↦ (‖p.1‖ + ‖p.2‖) ^ 2 := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun p ↦ ?_)
    have hp_le : ‖p‖ ≤ ‖p.1‖ + ‖p.2‖ := by
      rw [Prod.norm_def]
      exact max_le (le_add_of_nonneg_right (norm_nonneg p.2))
        (le_add_of_nonneg_left (norm_nonneg p.1))
    rw [one_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg p) hp_le 2
  refine (hbig.congr' (Eventually.of_forall fun p ↦ ?_)
    (Eventually.of_forall fun _ ↦ rfl)).trans hnorm
  dsimp only
  rw [show (0, 0) + p = p from Prod.ext (zero_add _) (zero_add _), hpart]

/-- **Simple-Root Two-Parameter Perturbation Lemma (`lem:Taylorapprox`)**: if $f, g \in
\mathbb{C}[X]$ and $\alpha \in \mathbb{C}$ is a simple root of $f$ ($f(\alpha) = 0$ and
$f'(\alpha) \ne 0$), then for $(s, t)$ near $(0, 0)$ there is a unique analytic root branch
$\alpha_{\mathrm{fn}}(s, t)$ of $f(z) - s g(z) - t$ in a neighborhood of $\alpha$ satisfying
$\alpha_{\mathrm{fn}}(s, t) = \alpha + \frac{g(\alpha)}{f'(\alpha)} s +
\frac{t}{f'(\alpha)} + O((|s| + |t|)^2)$. (Note: $g(\alpha) \ne 0$ in `lem:Taylorapprox` is
not required by the analytic implicit root theorem and is omitted.) -/
theorem simple_root_perturb {f g : ℂ[X]} {α : ℂ} (hf : f.IsRoot α)
    (hf' : f.derivative.eval α ≠ 0) :
    ∃ α_fn : ℂ × ℂ → ℂ, ∃ δ > 0, ∃ r > 0,
      AnalyticAt ℂ α_fn (0, 0) ∧
      α_fn (0, 0) = α ∧
      (∀ s t : ℂ, ‖s‖ < δ → ‖t‖ < δ →
        α_fn (s, t) ∈ Metric.ball α r ∧
        (f - Polynomial.C s * g - Polynomial.C t).IsRoot (α_fn (s, t)) ∧
        (f - Polynomial.C s * g - Polynomial.C t).derivative.eval (α_fn (s, t)) ≠ 0 ∧
        (∀ z ∈ Metric.ball α r, (f - Polynomial.C s * g - Polynomial.C t).IsRoot z →
          z = α_fn (s, t))) ∧
      (fun p : ℂ × ℂ ↦ α_fn p -
          (α + (g.eval α / f.derivative.eval α) * p.1 +
            (1 / f.derivative.eval α) * p.2)) =O[𝓝 (0, 0)]
        fun p : ℂ × ℂ ↦ (‖p.1‖ + ‖p.2‖) ^ 2 := by
  let F : (ℂ × ℂ) × ℂ → ℂ := fun p ↦ f.eval p.2 - p.1.1 * g.eval p.2 - p.1.2
  have hF_an : AnalyticAt ℂ F ((0, 0), α) :=
    ((analyticAt_snd.aeval_polynomial f).sub
      ((analyticAt_fst.comp analyticAt_fst).mul (analyticAt_snd.aeval_polynomial g))).sub
      (analyticAt_snd.comp analyticAt_fst)
  have hF0 : F ((0, 0), α) = 0 := by simp [F, hf.eq_zero]
  have hF' : deriv (fun z : ℂ ↦ F ((0, 0), z)) α ≠ 0 := by
    have hfun : (fun z : ℂ ↦ F ((0, 0), z)) = fun z ↦ f.eval z := by ext z; simp [F]
    rw [hfun]
    simpa [(f.hasDerivAt α).deriv] using hf'
  obtain ⟨α_fn, hα_an, hα_0, hα_eq, hα_iff⟩ :=
    hF_an.exists_analyticAt_eventually_eq_zero_iff hF0 hF'
  have hF_eq_eval : ∀ s t z : ℂ,
      F ((s, t), z) = (f - Polynomial.C s * g - Polynomial.C t).eval z := fun s t z ↦ by
    simp [F, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hα_iff
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := hα_iff
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp hP
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hQ
  have hball : ∀ᶠ w : ℂ × ℂ in 𝓝 (0, 0), α_fn w ∈ Metric.ball α r :=
    hα_an.continuousAt.eventually (by rw [hα_0]; exact Metric.ball_mem_nhds α hr_pos)
  have hsimp : ∀ᶠ w : ℂ × ℂ in 𝓝 (0, 0),
      (f - Polynomial.C w.1 * g - Polynomial.C w.2).derivative.eval (α_fn w) ≠ 0 := by
    let D : ℂ × ℂ → ℂ := fun w ↦ f.derivative.eval (α_fn w) - w.1 * g.derivative.eval (α_fn w)
    have hD_cont : ContinuousAt D (0, 0) :=
      (f.derivative.continuous.continuousAt.comp hα_an.continuousAt).sub
        ((continuous_fst : Continuous fun w : ℂ × ℂ ↦ w.1).continuousAt.mul
          (g.derivative.continuous.continuousAt.comp hα_an.continuousAt))
    have hD_ne : ∀ᶠ w in 𝓝 (0, 0), D w ≠ 0 :=
      hD_cont.eventually_ne (by simpa [D, hα_0] using hf')
    filter_upwards [hD_ne] with w hw
    simpa [D, Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] using hw
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp ((hball.and hα_eq).and hsimp)
  refine ⟨α_fn, min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, r, hr_pos, hα_an, hα_0, ?_, ?_⟩
  · intro s t hs ht
    have hnorm1 : dist (s, t) (0, 0) < δ₁ := by
      rw [Prod.dist_eq, dist_zero_right, dist_zero_right, max_lt_iff]
      exact ⟨hs.trans_le (min_le_left _ _), ht.trans_le (min_le_left _ _)⟩
    have hnorm2 : dist (s, t) (0, 0) < δ₂ := by
      rw [Prod.dist_eq, dist_zero_right, dist_zero_right, max_lt_iff]
      exact ⟨hs.trans_le (min_le_right _ _), ht.trans_le (min_le_right _ _)⟩
    obtain ⟨⟨hm, hev⟩, hne⟩ := hδ₂ hnorm2
    refine ⟨hm, ?_, hne, fun z hz hrz ↦ ?_⟩
    · change (f - Polynomial.C s * g - Polynomial.C t).eval (α_fn (s, t)) = 0
      rw [← hF_eq_eval s t]
      exact hev
    · have hFz : F ((s, t), z) = 0 := by rw [hF_eq_eval]; exact hrz
      exact ((hPQ (hδ₁ hnorm1) (hr hz)).mp hFz).symm
  · have h_s : deriv (fun s : ℂ ↦ α_fn (s, 0)) 0 = g.eval α / f.derivative.eval α := by
      have hα_s : AnalyticAt ℂ (fun s : ℂ ↦ α_fn (s, 0)) 0 :=
        hα_an.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
      have hds := hα_s.differentiableAt.hasDerivAt
      have hev_s : ((fun s : ℂ ↦ f.eval (α_fn (s, 0))) -
          id * fun s : ℂ ↦ g.eval (α_fn (s, 0))) =ᶠ[𝓝 0] 0 := by
        have ht : Tendsto (fun s : ℂ ↦ (s, (0 : ℂ))) (𝓝 0) (𝓝 (0, 0)) :=
          (continuous_id.prodMk continuous_const).continuousAt.tendsto
        filter_upwards [ht.eventually hα_eq] with s hs
        simpa [F] using hs
      have hder_s := ((f.hasDerivAt (α_fn (0, 0))).comp (0 : ℂ) hds).sub
        ((hasDerivAt_id (0 : ℂ)).mul ((g.hasDerivAt (α_fn (0, 0))).comp (0 : ℂ) hds))
      have h0 := hder_s.deriv.symm.trans (hev_s.deriv_eq.trans (deriv_const (0 : ℂ) (0 : ℂ)))
      simp only [Function.comp_apply, hα_0, id_eq, one_mul, zero_mul, add_zero,
        sub_eq_zero] at h0
      exact eq_div_of_mul_eq hf' (by rw [mul_comm, h0])
    have h_t : deriv (fun t : ℂ ↦ α_fn (0, t)) 0 = 1 / f.derivative.eval α := by
      have hα_t : AnalyticAt ℂ (fun t : ℂ ↦ α_fn (0, t)) 0 :=
        hα_an.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
      have hdt := hα_t.differentiableAt.hasDerivAt
      have hev_t : ((fun t : ℂ ↦ f.eval (α_fn (0, t))) - id) =ᶠ[𝓝 0] 0 := by
        have ht : Tendsto (fun t : ℂ ↦ ((0 : ℂ), t)) (𝓝 0) (𝓝 (0, 0)) :=
          (continuous_const.prodMk continuous_id).continuousAt.tendsto
        filter_upwards [ht.eventually hα_eq] with t ht'
        simpa [F] using ht'
      have hder_t := ((f.hasDerivAt (α_fn (0, 0))).comp (0 : ℂ) hdt).sub (hasDerivAt_id (0 : ℂ))
      have h0 := hder_t.deriv.symm.trans (hev_t.deriv_eq.trans (deriv_const (0 : ℂ) (0 : ℂ)))
      simp only [hα_0, sub_eq_zero] at h0
      exact eq_div_of_mul_eq hf' (by rw [mul_comm, h0])
    have hbig := (analyticAt_prod_hasFDerivAt_isBigO hα_an).2
    rwa [hα_0, h_s, h_t] at hbig

private lemma analytic_prod_half_ball_and_quad_bound {fn : ℂ × ℂ → ℂ} {root c₁ c₂ : ℂ}
    {r : ℝ} (hr : 0 < r) (hfn : AnalyticAt ℂ fn (0, 0)) (hfn0 : fn (0, 0) = root)
    (hbig : (fun p : ℂ × ℂ ↦ fn p - (root + c₁ * p.1 + c₂ * p.2)) =O[𝓝 (0, 0)]
      fun p : ℂ × ℂ ↦ (‖p.1‖ + ‖p.2‖) ^ 2) :
    ∃ C > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ s t : ℂ, ‖s‖ < δ → ‖t‖ < δ →
      ‖fn (s, t) - root‖ < r / 2 ∧
      ‖fn (s, t) - (root + c₁ * s + c₂ * t)‖ ≤ C * (‖s‖ + ‖t‖) ^ 2 := by
  have hhalf : ∀ᶠ p : ℂ × ℂ in 𝓝 (0, 0), fn p ∈ Metric.ball root (r / 2) :=
    hfn.continuousAt.eventually (by rw [hfn0]; exact Metric.ball_mem_nhds _ (half_pos hr))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp hhalf
  obtain ⟨c₀, hc₀⟩ := hbig.bound
  let C := max c₀ 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right c₀ 1)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp hc₀
  refine ⟨C, hC_pos, min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun s t hs ht ↦ ?_⟩
  have hdist₁ : dist (s, t) (0, 0) < δ₁ := by
    rw [Prod.dist_eq, dist_zero_right, dist_zero_right, max_lt_iff]
    exact ⟨hs.trans_le (min_le_left _ _), ht.trans_le (min_le_left _ _)⟩
  have hdist₂ : dist (s, t) (0, 0) < δ₂ := by
    rw [Prod.dist_eq, dist_zero_right, dist_zero_right, max_lt_iff]
    exact ⟨hs.trans_le (min_le_right _ _), ht.trans_le (min_le_right _ _)⟩
  have h1 : ‖fn (s, t) - root‖ < r / 2 := by
    simpa [Metric.mem_ball, dist_eq_norm] using hδ₁ hdist₁
  have h2 : ‖fn (s, t) - (root + c₁ * s + c₂ * t)‖ ≤ c₀ * (‖s‖ + ‖t‖) ^ 2 := by
    simpa [Real.norm_of_nonneg (sq_nonneg _)] using hδ₂ hdist₂
  exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))⟩

/-! ### 3. Small-`|v|` Floquet Perturbation (`thm:localstructure`) -/

private lemma sin_alpha_angle_pos' {L j : ℕ} (hj : 1 ≤ j) (hjL : j ≤ L) :
    0 < Real.sin ((2 * (j : ℝ) - 1) * Real.pi / (2 * (L : ℝ))) := by
  have hL : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hjL' : (j : ℝ) ≤ (L : ℝ) := by exact_mod_cast hjL
  have hpos : 0 < (2 * (j : ℝ) - 1) * Real.pi / (2 * (L : ℝ)) := by
    have : 0 < 2 * (j : ℝ) - 1 := by linarith
    positivity
  have hlt : (2 * (j : ℝ) - 1) * Real.pi / (2 * (L : ℝ)) < Real.pi := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  exact Real.sin_pos_of_pos_of_lt_pi hpos hlt

private lemma small_v_poly_setup {L j : ℕ} (hj : 1 ≤ j) (hjL : j ≤ L) :
    let f : ℂ[X] := 2 * (T ℂ (L : ℤ)).comp (Polynomial.C (1 / 2 : ℂ) * X)
    let g : ℂ[X] := (U ℂ ((L - 1 : ℕ) : ℤ)).comp (Polynomial.C (1 / 2 : ℂ) * X)
    let θ : ℝ := (2 * (j : ℝ) - 1) * Real.pi / (2 * (L : ℝ))
    f.IsRoot (alphaRoot L j : ℂ) ∧
    f.derivative.eval (alphaRoot L j : ℂ) = (L : ℂ) * (-1 : ℂ) ^ (j - 1) / (Real.sin θ : ℂ) ∧
    f.derivative.eval (alphaRoot L j : ℂ) ≠ 0 ∧
    g.eval (alphaRoot L j : ℂ) = (-1 : ℂ) ^ (j - 1) / (Real.sin θ : ℂ) ∧
    g.eval (alphaRoot L j : ℂ) / f.derivative.eval (alphaRoot L j : ℂ) = 1 / (L : ℂ) ∧
    2 / f.derivative.eval (alphaRoot L j : ℂ) =
      2 * (-1 : ℂ) ^ (j - 1) * ((Real.sin θ : ℂ) / (L : ℂ)) := by
  intro f g θ
  have hL : 1 ≤ L := by omega
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsin_ne : Real.sin θ ≠ 0 := (sin_alpha_angle_pos' hj hjL).ne'
  have hsinC : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_ne
  have hm1_ne : (-1 : ℂ) ≠ 0 := by norm_num
  have halpha_half : (alphaRoot L j : ℂ) / 2 = (Real.cos θ : ℂ) := by
    rw [alphaRoot_def, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  have hf_root : f.IsRoot (alphaRoot L j : ℂ) := by
    simp only [f, Polynomial.IsRoot.def, eval_mul, eval_ofNat, eval_comp, eval_C, eval_X]
    rw [show (1 / 2 : ℂ) * (alphaRoot L j : ℂ) = (alphaRoot L j : ℂ) / 2 by ring,
      T_complex_eval_half_alphaRoot hj hjL, mul_zero]
  have hU_val : (U ℂ ((L - 1 : ℕ) : ℤ)).eval (Real.cos θ : ℂ) =
      (-1 : ℂ) ^ (j - 1) / (Real.sin θ : ℂ) := by
    have hU_real : (U ℝ ((L - 1 : ℕ) : ℤ)).eval (Real.cos θ) =
        (-1 : ℝ) ^ (j - 1) / Real.sin θ := by
      rw [U_real_cos_eq_div (L - 1) hsin_ne]
      have harg : (((L - 1 : ℕ) : ℝ) + 1) * θ =
          ((j - 1 : ℕ) : ℝ) * Real.pi + Real.pi / 2 := by
        have hLR : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [Nat.cast_sub hL, Nat.cast_sub hj]
        push_cast
        dsimp only [θ]
        field_simp [hLR]
        ring
      rw [harg, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]
    have hcast := congrArg ((↑) : ℝ → ℂ) hU_real
    have hUR : (((U ℝ ((L - 1 : ℕ) : ℤ)).eval (Real.cos θ) : ℝ) : ℂ) =
        (U ℂ ((L - 1 : ℕ) : ℤ)).eval (Real.cos θ : ℂ) := by
      simp
    rw [hUR] at hcast
    simpa using hcast
  have hg_val : g.eval (alphaRoot L j : ℂ) = (-1 : ℂ) ^ (j - 1) / (Real.sin θ : ℂ) := by
    simp only [g, eval_comp, eval_mul, eval_C, eval_X]
    rw [show (1 / 2 : ℂ) * (alphaRoot L j : ℂ) = (alphaRoot L j : ℂ) / 2 by ring, halpha_half]
    exact hU_val
  have hf_deriv : f.derivative.eval (alphaRoot L j : ℂ) =
      (L : ℂ) * (-1 : ℂ) ^ (j - 1) / (Real.sin θ : ℂ) := by
    have hdf : f.derivative =
        (L : ℂ[X]) * (U ℂ ((L - 1 : ℕ) : ℤ)).comp (Polynomial.C (1 / 2 : ℂ) * X) := by
      simp only [f, derivative_mul, derivative_ofNat, zero_mul, zero_add, derivative_comp,
        derivative_C, derivative_X, mul_one, derivative_T_nat ℂ hL]
      rw [Polynomial.mul_comp, Polynomial.natCast_comp]
      have h2 : (2 : ℂ[X]) * ((L : ℂ[X]) * Polynomial.C (1 / 2 : ℂ)) = (L : ℂ[X]) := by
        rw [mul_comm (L : ℂ[X]), ← mul_assoc, ← Polynomial.C_ofNat (2 : ℕ), ← Polynomial.C_mul]
        norm_num
      linear_combination (U ℂ ((L - 1 : ℕ) : ℤ)).comp (Polynomial.C (1 / 2 : ℂ) * X) * h2
    rw [hdf, eval_mul, eval_natCast]
    change (L : ℂ) * g.eval (alphaRoot L j : ℂ) = _
    rw [hg_val]
    ring
  have hf'_ne : f.derivative.eval (alphaRoot L j : ℂ) ≠ 0 := by
    rw [hf_deriv]
    exact div_ne_zero (mul_ne_zero hL0 (pow_ne_zero _ hm1_ne)) hsinC
  have hsq1 : (-1 : ℂ) ^ (j - 1) * (-1 : ℂ) ^ (j - 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  refine ⟨hf_root, hf_deriv, hf'_ne, hg_val, ?_, ?_⟩
  · rw [hg_val, hf_deriv]
    field_simp [hL0, hsinC, pow_ne_zero (j - 1) hm1_ne]
  · rw [hf_deriv, div_div_eq_mul_div, mul_comm (L : ℂ), ← div_div,
      div_eq_mul_inv _ ((-1 : ℂ) ^ (j - 1)), inv_eq_of_mul_eq_one_right hsq1]
    ring

/-- **Analytic Small-`|v|` Floquet Perturbation (`thm:localstructure`)**: parametric analytic
branch $\alpha_j(v, t)$ ($t = \cos\kappa$) near $\alpha_j = 2\cos\frac{(2j-1)\pi}{2L}$ for
$1 \le j \le L$. -/
theorem floquet_small_v_analytic {L j : ℕ} (hj : 1 ≤ j) (hjL : j ≤ L) :
    ∃ α_fn : ℂ × ℂ → ℂ, ∃ δ > 0, ∃ r > 0,
      AnalyticAt ℂ α_fn (0, 0) ∧
      α_fn (0, 0) = (alphaRoot L j : ℂ) ∧
      (∀ (v : ℂ) (κ : ℝ), ‖v‖ < δ → |Real.cos κ| < δ →
        α_fn (v, (Real.cos κ : ℂ)) ∈
          sparseFloquetSpectrum L v κ ∩ Metric.ball (alphaRoot L j : ℂ) r ∧
        (∀ E ∈ sparseFloquetSpectrum L v κ ∩ Metric.ball (alphaRoot L j : ℂ) r,
          E = α_fn (v, (Real.cos κ : ℂ))) ∧
        (κ ∈ Set.Icc (0 : ℝ) Real.pi →
          α_fn (v, (Real.cos κ : ℂ)) ∈ spectrum ℂ (sparseSchrodinger L v))) ∧
      (fun p : ℂ × ℂ ↦ α_fn p -
          ((alphaRoot L j : ℂ) + p.1 / (L : ℂ) +
            2 * (-1 : ℂ) ^ (j - 1) *
              ((Real.sin ((2 * (j : ℝ) - 1) * Real.pi / (2 * (L : ℝ))) : ℂ) / (L : ℂ)) *
              p.2)) =O[𝓝 (0, 0)]
        fun p : ℂ × ℂ ↦ (‖p.1‖ + ‖p.2‖) ^ 2 := by
  have hL : 1 ≤ L := by omega
  let f : ℂ[X] := 2 * (T ℂ (L : ℤ)).comp (Polynomial.C (1 / 2 : ℂ) * X)
  let g : ℂ[X] := (U ℂ ((L - 1 : ℕ) : ℤ)).comp (Polynomial.C (1 / 2 : ℂ) * X)
  obtain ⟨hf_root, _, hf'_ne, _, hgf', h2f'⟩ := small_v_poly_setup hj hjL
  obtain ⟨α_raw, δ₀, hδ₀_pos, r, hr_pos, hα_an, hα_0, hα_ball, hα_bigO⟩ :=
    simple_root_perturb (g := g) hf_root hf'_ne
  let α_fn : ℂ × ℂ → ℂ := fun p ↦ α_raw (p.1, 2 * p.2)
  have hlin_an : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ (p.1, 2 * p.2)) (0, 0) :=
    analyticAt_fst.prod (analyticAt_const.mul analyticAt_snd)
  have hα_fn_an : AnalyticAt ℂ α_fn (0, 0) := hα_an.comp_of_eq hlin_an (by simp)
  have hα_fn_0 : α_fn (0, 0) = (alphaRoot L j : ℂ) := by simp [α_fn, hα_0]
  have hroot_iff : ∀ v : ℂ, ∀ κ : ℝ, ∀ E : ℂ,
      (f - Polynomial.C v * g - Polynomial.C (2 * (Real.cos κ : ℂ))).IsRoot E ↔
        E ∈ sparseFloquetSpectrum L v κ := by
    intro v κ E
    rw [mem_sparseFloquetSpectrum_iff, discriminant_eq_chebyshev hL, Polynomial.IsRoot.def]
    simp only [f, g, eval_sub, eval_mul, eval_ofNat, eval_comp, eval_C, eval_X]
    rw [show (1 / 2 : ℂ) * E = E / 2 by ring, sub_eq_zero]
  refine ⟨α_fn, δ₀ / 2, half_pos hδ₀_pos, r, hr_pos, hα_fn_an, hα_fn_0, ?_, ?_⟩
  · intro v κ hv hcos
    have hv' : ‖v‖ < δ₀ := hv.trans (half_lt_self hδ₀_pos)
    have ht' : ‖2 * (Real.cos κ : ℂ)‖ < δ₀ := by
      rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
      linarith
    obtain ⟨hm, hrt, _, huniq⟩ := hα_ball v (2 * (Real.cos κ : ℂ)) hv' ht'
    refine ⟨⟨(hroot_iff v κ _).mp hrt, hm⟩, fun E ⟨hE_sp, hE_ball⟩ ↦ ?_, fun hκ ↦ ?_⟩
    · exact huniq E hE_ball ((hroot_iff v κ E).mpr hE_sp)
    · rw [spectrum_sparseSchrodinger_eq_iUnion_sparseFloquetSpectrum hL]
      exact Set.mem_biUnion hκ ((hroot_iff v κ _).mp hrt)
  · have ht : Tendsto (fun p : ℂ × ℂ ↦ (p.1, 2 * p.2)) (𝓝 (0, 0)) (𝓝 (0, 0)) := by
      simpa using
        ((continuous_fst : Continuous fun p : ℂ × ℂ ↦ p.1).prodMk
          (continuous_const.mul (continuous_snd : Continuous fun p : ℂ × ℂ ↦ p.2))).tendsto (0, 0)
    have hcomp := hα_bigO.comp_tendsto ht
    have hnorm : (fun p : ℂ × ℂ ↦ (‖p.1‖ + ‖2 * p.2‖) ^ 2) =O[𝓝 (0, 0)]
        fun p : ℂ × ℂ ↦ (‖p.1‖ + ‖p.2‖) ^ 2 := by
      refine Asymptotics.IsBigO.of_bound 4 (Eventually.of_forall fun p ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _),
        norm_mul, Complex.norm_ofNat]
      have h1 : ‖p.1‖ + 2 * ‖p.2‖ ≤ 2 * (‖p.1‖ + ‖p.2‖) := by linarith [norm_nonneg p.1]
      calc (‖p.1‖ + 2 * ‖p.2‖) ^ 2
          ≤ (2 * (‖p.1‖ + ‖p.2‖)) ^ 2 := by gcongr
        _ = 4 * (‖p.1‖ + ‖p.2‖) ^ 2 := by ring
    refine (hcomp.trans hnorm).congr' (Eventually.of_forall fun p ↦ ?_)
      (Eventually.of_forall fun _ ↦ rfl)
    dsimp only [Function.comp_apply, α_fn]
    rw [hgf', show (1 / f.derivative.eval (alphaRoot L j : ℂ)) * (2 * p.2) =
        (2 / f.derivative.eval (alphaRoot L j : ℂ)) * p.2 by ring, h2f']
    ring

/-- **Small-`|v|` Floquet Perturbation (`thm:localstructure`)**: for $1 \le j \le L$, when $|v|$
and $|\cos\kappa|$ are sufficiently small, the unique element $\alpha_j(v, \kappa)$ of
$\sigma_\kappa(H)$ nearest $\alpha_j = 2\cos\frac{(2j-1)\pi}{2L}$ satisfies
$\alpha_j(v, \kappa) = \alpha_j + \frac{v}{L} + 2(-1)^{j-1}
\frac{\sin\frac{(2j-1)\pi}{2L}}{L}\cos\kappa + O((|v| + |\cos\kappa|)^2)$. -/
theorem floquet_small_v {L j : ℕ} (hj : 1 ≤ j) (hjL : j ≤ L) :
    ∃ δ > 0, ∃ r > 0, ∃ C > 0, ∃ α_pert : ℂ → ℝ → ℂ,
      ∀ (v : ℂ) (κ : ℝ), ‖v‖ < δ → |Real.cos κ| < δ →
        α_pert v κ ∈ sparseFloquetSpectrum L v κ ∩ Metric.ball (alphaRoot L j : ℂ) r ∧
        (∀ E ∈ sparseFloquetSpectrum L v κ ∩ Metric.ball (alphaRoot L j : ℂ) r,
          E = α_pert v κ) ∧
        (∀ E ∈ sparseFloquetSpectrum L v κ, E ≠ α_pert v κ →
          ‖α_pert v κ - (alphaRoot L j : ℂ)‖ < ‖E - (alphaRoot L j : ℂ)‖) ∧
        (κ ∈ Set.Icc (0 : ℝ) Real.pi → α_pert v κ ∈ spectrum ℂ (sparseSchrodinger L v)) ∧
        ‖α_pert v κ - ((alphaRoot L j : ℂ) + v / (L : ℂ) +
          2 * (-1 : ℂ) ^ (j - 1) *
            ((Real.sin ((2 * (j : ℝ) - 1) * Real.pi / (2 * (L : ℝ))) : ℂ) / (L : ℂ)) *
            (Real.cos κ : ℂ))‖ ≤
          C * (‖v‖ + |Real.cos κ|) ^ 2 := by
  obtain ⟨α_fn, δ₁, hδ₁_pos, r, hr_pos, hα_an, hα_0, hα_spec, hα_bigO⟩ :=
    floquet_small_v_analytic hj hjL
  have hbig : (fun p : ℂ × ℂ ↦ α_fn p - ((alphaRoot L j : ℂ) + (1 / (L : ℂ)) * p.1 +
      (2 * (-1 : ℂ) ^ (j - 1) *
        ((Real.sin ((2 * (j : ℝ) - 1) * Real.pi / (2 * (L : ℝ))) : ℂ) / (L : ℂ))) * p.2))
      =O[𝓝 (0, 0)] fun p : ℂ × ℂ ↦ (‖p.1‖ + ‖p.2‖) ^ 2 := by
    refine hα_bigO.congr' (Eventually.of_forall fun p ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    ring
  obtain ⟨C, hC_pos, δ₂, hδ₂_pos, hC⟩ :=
    analytic_prod_half_ball_and_quad_bound hr_pos hα_an hα_0 hbig
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, r, hr_pos, C, hC_pos,
    fun v κ ↦ α_fn (v, (Real.cos κ : ℂ)), fun v κ hv hcos ↦ ?_⟩
  have hcos_norm : ‖(Real.cos κ : ℂ)‖ = |Real.cos κ| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨hmem, huniq, hspec⟩ := hα_spec v κ (hv.trans_le (min_le_left _ _))
    (hcos.trans_le (min_le_left _ _))
  obtain ⟨hlt_half, hbd⟩ := hC v (Real.cos κ : ℂ) (hv.trans_le (min_le_right _ _))
    (by rw [hcos_norm]; exact hcos.trans_le (min_le_right _ _))
  refine ⟨hmem, huniq, fun E hE_sp hE_ne ↦ ?_, hspec, ?_⟩
  · have hE_out : ¬ E ∈ Metric.ball (alphaRoot L j : ℂ) r := fun hE_in ↦
      hE_ne (huniq E ⟨hE_sp, hE_in⟩)
    rw [Metric.mem_ball, dist_eq_norm, not_lt] at hE_out
    linarith
  · rw [hcos_norm] at hbd
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hbd

/-! ### 4. Explicit $L = 5$ Examples (`ex:L5a05` and `ex:L5a5`) -/

private lemma two_mul_T_five_half_eq (E : ℂ) :
    2 * (T ℂ 5).eval (E / 2) = E ^ 5 - 5 * E ^ 3 + 5 * E := by
  have hT3 := (T_small_eq ℂ).2.2.2
  have hT2 := (T_small_eq ℂ).2.2.1
  have hT4 : T ℂ 4 = 2 * X * T ℂ 3 - T ℂ 2 := T_add_two ℂ 2
  have hT5 : T ℂ 5 = 2 * X * T ℂ 4 - T ℂ 3 := T_add_two ℂ 3
  rw [hT5, hT4, hT3, hT2]
  simp only [eval_sub, eval_mul, eval_ofNat, eval_X, eval_pow, eval_one]
  ring

private lemma U_four_half_eq (E : ℂ) :
    (U ℂ 4).eval (E / 2) = E ^ 4 - 3 * E ^ 2 + 1 := by
  have hU3 := (U_small_eq ℂ).2.2.2
  have hU2 := (U_small_eq ℂ).2.2.1
  have hU4 : U ℂ 4 = 2 * X * U ℂ 3 - U ℂ 2 := U_add_two ℂ 2
  rw [hU4, hU3, hU2]
  simp only [eval_sub, eval_mul, eval_ofNat, eval_X, eval_pow, eval_one]
  ring

/-- Real part $\Re(2 T_5((x + iy)/2))$ (`ex:L5a05`, `ex:L5a5`). -/
theorem T_five_half_re (x y : ℝ) :
    (2 * (T ℂ 5).eval (((x : ℂ) + (y : ℂ) * Complex.I) / 2)).re =
      x ^ 5 - 10 * x ^ 3 * y ^ 2 - 5 * x ^ 3 + 5 * x * y ^ 4 + 15 * x * y ^ 2 + 5 * x := by
  rw [two_mul_T_five_half_eq]
  simp [pow_succ]
  ring

/-- Imaginary part $\Im(2 T_5((x + iy)/2))$ (`ex:L5a05`, `ex:L5a5`). -/
theorem T_five_half_im (x y : ℝ) :
    (2 * (T ℂ 5).eval (((x : ℂ) + (y : ℂ) * Complex.I) / 2)).im =
      5 * x ^ 4 * y - 10 * x ^ 2 * y ^ 3 - 15 * x ^ 2 * y + y ^ 5 + 5 * y ^ 3 + 5 * y := by
  rw [two_mul_T_five_half_eq]
  simp [pow_succ]
  ring

/-- Real part $\Re(U_4((x + iy)/2))$ (`ex:L5a05`, `ex:L5a5`). -/
theorem U_four_half_re (x y : ℝ) :
    ((U ℂ 4).eval (((x : ℂ) + (y : ℂ) * Complex.I) / 2)).re =
      x ^ 4 - 6 * x ^ 2 * y ^ 2 - 3 * x ^ 2 + y ^ 4 + 3 * y ^ 2 + 1 := by
  rw [U_four_half_eq]
  simp [pow_succ]
  ring

/-- Imaginary part $\Im(U_4((x + iy)/2))$ (`ex:L5a05`, `ex:L5a5`). -/
theorem U_four_half_im (x y : ℝ) :
    ((U ℂ 4).eval (((x : ℂ) + (y : ℂ) * Complex.I) / 2)).im =
      4 * x ^ 3 * y - 4 * x * y ^ 3 - 6 * x * y := by
  rw [U_four_half_eq]
  simp [pow_succ]
  ring

/-- Real part $\Re\Delta_5(x + iy)$ for $v = i/2$ (`ex:L5a05`). -/
theorem discriminant_five_half_I_re (x y : ℝ) :
    (discriminant 5 (Complex.I / 2) ((x : ℂ) + (y : ℂ) * Complex.I)).re =
      (2 * (T ℂ 5).eval (((x : ℂ) + (y : ℂ) * Complex.I) / 2)).re +
        (1 / 2 : ℝ) * ((U ℂ 4).eval (((x : ℂ) + (y : ℂ) * Complex.I) / 2)).im := by
  rw [discriminant_eq_chebyshev (by omega : 1 ≤ 5)]
  simp [Complex.div_ofNat_re, Complex.div_ofNat_im]

/-- Imaginary part $\Im\Delta_5(x + iy)$ for $v = i/2$ (`ex:L5a05`). -/
theorem discriminant_five_half_I_im (x y : ℝ) :
    (discriminant 5 (Complex.I / 2) ((x : ℂ) + (y : ℂ) * Complex.I)).im =
      (2 * (T ℂ 5).eval (((x : ℂ) + (y : ℂ) * Complex.I) / 2)).im -
        (1 / 2 : ℝ) * ((U ℂ 4).eval (((x : ℂ) + (y : ℂ) * Complex.I) / 2)).re := by
  rw [discriminant_eq_chebyshev (by omega : 1 ≤ 5)]
  simp [Complex.div_ofNat_re, Complex.div_ofNat_im]

/-- Explicit Floquet spectrum equations for $L = 5, v = i/2$ (`ex:L5a05`). -/
theorem mem_sparseFloquetSpectrum_five_half_I_iff (κ x y : ℝ) :
    (x : ℂ) + (y : ℂ) * Complex.I ∈ sparseFloquetSpectrum 5 (Complex.I / 2) κ ↔
      (x ^ 5 - 10 * x ^ 3 * y ^ 2 - 5 * x ^ 3 + 5 * x * y ^ 4 + 15 * x * y ^ 2 + 5 * x) +
          (1 / 2 : ℝ) * (4 * x ^ 3 * y - 4 * x * y ^ 3 - 6 * x * y) = 2 * Real.cos κ ∧
        (5 * x ^ 4 * y - 10 * x ^ 2 * y ^ 3 - 15 * x ^ 2 * y + y ^ 5 + 5 * y ^ 3 + 5 * y) -
          (1 / 2 : ℝ) * (x ^ 4 - 6 * x ^ 2 * y ^ 2 - 3 * x ^ 2 + y ^ 4 + 3 * y ^ 2 + 1) = 0 := by
  rw [mem_sparseFloquetSpectrum_iff, Complex.ext_iff, discriminant_five_half_I_re,
    discriminant_five_half_I_im, T_five_half_re, T_five_half_im, U_four_half_re, U_four_half_im]
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.mul_im, zero_mul, add_zero]

/-- Real part $\Re\Delta_5(x + iy)$ for $v = 5i$ (`ex:L5a5`). -/
theorem discriminant_five_five_mul_I_re (x y : ℝ) :
    (discriminant 5 (5 * Complex.I) ((x : ℂ) + (y : ℂ) * Complex.I)).re =
      (2 * (T ℂ 5).eval (((x : ℂ) + (y : ℂ) * Complex.I) / 2)).re +
        5 * ((U ℂ 4).eval (((x : ℂ) + (y : ℂ) * Complex.I) / 2)).im := by
  rw [discriminant_eq_chebyshev (by omega : 1 ≤ 5)]
  simp

/-- Imaginary part $\Im\Delta_5(x + iy)$ for $v = 5i$ (`ex:L5a5`). -/
theorem discriminant_five_five_mul_I_im (x y : ℝ) :
    (discriminant 5 (5 * Complex.I) ((x : ℂ) + (y : ℂ) * Complex.I)).im =
      (2 * (T ℂ 5).eval (((x : ℂ) + (y : ℂ) * Complex.I) / 2)).im -
        5 * ((U ℂ 4).eval (((x : ℂ) + (y : ℂ) * Complex.I) / 2)).re := by
  rw [discriminant_eq_chebyshev (by omega : 1 ≤ 5)]
  simp

/-- Explicit Floquet spectrum equations for $L = 5, v = 5i$ (`ex:L5a5`). -/
theorem mem_sparseFloquetSpectrum_five_five_mul_I_iff (κ x y : ℝ) :
    (x : ℂ) + (y : ℂ) * Complex.I ∈ sparseFloquetSpectrum 5 (5 * Complex.I) κ ↔
      (x ^ 5 - 10 * x ^ 3 * y ^ 2 - 5 * x ^ 3 + 5 * x * y ^ 4 + 15 * x * y ^ 2 + 5 * x) +
          5 * (4 * x ^ 3 * y - 4 * x * y ^ 3 - 6 * x * y) = 2 * Real.cos κ ∧
        (5 * x ^ 4 * y - 10 * x ^ 2 * y ^ 3 - 15 * x ^ 2 * y + y ^ 5 + 5 * y ^ 3 + 5 * y) -
          5 * (x ^ 4 - 6 * x ^ 2 * y ^ 2 - 3 * x ^ 2 + y ^ 4 + 3 * y ^ 2 + 1) = 0 := by
  rw [mem_sparseFloquetSpectrum_iff, Complex.ext_iff, discriminant_five_five_mul_I_re,
    discriminant_five_five_mul_I_im, T_five_half_re, T_five_half_im, U_four_half_re,
    U_four_half_im]
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.mul_im, zero_mul, add_zero]

/-! ### 5. Large-`|v|` Floquet Perturbation (`thm:localstructure2`) — Erratum 5 -/

private lemma quadratic_two_neg_root (c M : ℝ) (hc : 0 < c) (hM : 4 * c + 10 ≤ M) :
    let E₀ : ℝ := -(2 * c) / (M + Real.sqrt (M ^ 2 + 4 * c))
    (E₀ : ℂ) ^ 2 - (M : ℂ) * (E₀ : ℂ) - (c : ℂ) = 0 ∧
    E₀ ≤ -2 * c / (2 * M + 1) ∧ |E₀| < 1 ∧ E₀ < 0 ∧
    ∀ E : ℂ, E ^ 2 - (M : ℂ) * E - (c : ℂ) = 0 → ‖E‖ < 1 → E = (E₀ : ℂ) := by
  intro E₀
  have hMpos : 0 < M := by linarith
  have hdisc_pos : 0 < M ^ 2 + 4 * c := by positivity
  have hsq : Real.sqrt (M ^ 2 + 4 * c) * Real.sqrt (M ^ 2 + 4 * c) = M ^ 2 + 4 * c :=
    Real.mul_self_sqrt hdisc_pos.le
  have hden_pos : 0 < M + Real.sqrt (M ^ 2 + 4 * c) := by positivity
  have hsqrt_lt : Real.sqrt (M ^ 2 + 4 * c) < M + 1 := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  have hsqrt_gt : M < Real.sqrt (M ^ 2 + 4 * c) := by
    rw [Real.lt_sqrt (by linarith)]
    linarith
  have hE₀_eq : (E₀ : ℝ) ^ 2 - M * E₀ - c = 0 := by
    dsimp only [E₀]
    field_simp [hden_pos.ne']
    ring_nf at hsq ⊢
    nlinarith [hsq]
  have hE₀C : (E₀ : ℂ) ^ 2 - (M : ℂ) * (E₀ : ℂ) - (c : ℂ) = 0 := by exact_mod_cast hE₀_eq
  have hlo : -c / M ≤ E₀ := by
    dsimp only [E₀]
    rw [div_le_div_iff₀ hMpos hden_pos]
    nlinarith [hsqrt_gt]
  have hhi : E₀ ≤ -2 * c / (2 * M + 1) := by
    dsimp only [E₀]
    rw [div_le_div_iff₀ hden_pos (by linarith : 0 < 2 * M + 1)]
    nlinarith [hsqrt_lt]
  have hE₀_neg : E₀ < 0 := div_neg_of_neg_of_pos (by linarith) hden_pos
  have hE₀_abs : |E₀| < 1 := by
    rw [abs_of_neg hE₀_neg]
    have hcM : c / M < 1 := (div_lt_one hMpos).mpr (by linarith)
    rw [neg_div] at hlo
    linarith
  refine ⟨hE₀C, hhi, hE₀_abs, hE₀_neg, fun E hE hEnorm ↦ ?_⟩
  have hfac : (E - (E₀ : ℂ)) * (E + (E₀ : ℂ) - (M : ℂ)) = 0 := by linear_combination hE - hE₀C
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact sub_eq_zero.mp h1
  · exfalso
    have hE2 : E = (M : ℂ) - (E₀ : ℂ) := by linear_combination h2
    have hM_norm : ‖(M : ℂ)‖ = M := by rw [Complex.norm_real, Real.norm_of_nonneg hMpos.le]
    have hE₀_norm : ‖(E₀ : ℂ)‖ = |E₀| := by rw [Complex.norm_real, Real.norm_eq_abs]
    have hsub : ‖(M : ℂ)‖ - ‖(E₀ : ℂ)‖ ≤ ‖(M : ℂ) - (E₀ : ℂ)‖ := norm_sub_norm_le _ _
    rw [← hE2, hM_norm, hE₀_norm] at hsub
    linarith

private lemma two_one_counterexample_core (κ c M : ℝ) (hc : 0 < c)
    (hcos_eq : 2 * (1 + Real.cos κ) = c) (hM : 4 * c + 10 ≤ M) :
    let E₀ : ℝ := -(2 * c) / (M + Real.sqrt (M ^ 2 + 4 * c))
    (M : ℂ) ≠ 0 ∧ ‖(M : ℂ)‖ = M ∧ ‖1 / (M : ℂ)‖ = 1 / M ∧
    (∃ E ∈ sparseFloquetSpectrum 2 (M : ℂ) κ, ‖E - (betaRoot 2 1 : ℂ)‖ < 1 ∧
      ∀ E' ∈ sparseFloquetSpectrum 2 (M : ℂ) κ, E' ≠ E →
        ‖E - (betaRoot 2 1 : ℂ)‖ < ‖E' - (betaRoot 2 1 : ℂ)‖) ∧
    E₀ ≤ -2 * c / (2 * M + 1) ∧ E₀ < 0 ∧
    ∀ E ∈ sparseFloquetSpectrum 2 (M : ℂ) κ, ‖E - (betaRoot 2 1 : ℂ)‖ < 1 → E = (E₀ : ℂ) := by
  intro E₀
  have hMpos : 0 < M := by linarith
  have hbeta : betaRoot 2 1 = 0 := by rw [betaRoot_def]; simp [Real.cos_pi_div_two]
  obtain ⟨hE₀C, hhi, hE₀_abs, hE₀_neg, huniq⟩ := quadratic_two_neg_root c M hc hM
  have hv_ne : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hMpos.ne'
  have hv_norm : ‖(M : ℂ)‖ = M := by rw [Complex.norm_real, Real.norm_of_nonneg hMpos.le]
  have h1v_norm : ‖1 / (M : ℂ)‖ = 1 / M := by rw [norm_div, norm_one, hv_norm, one_div]
  have hsp_iff : ∀ E : ℂ, E ∈ sparseFloquetSpectrum 2 (M : ℂ) κ ↔
      E ^ 2 - (M : ℂ) * E - (c : ℂ) = 0 := fun E ↦ by
    rw [mem_sparseFloquetSpectrum_iff, discriminant_two]
    have hcosC : (2 : ℂ) * (1 + (Real.cos κ : ℂ)) = (c : ℂ) := by exact_mod_cast hcos_eq
    exact ⟨fun h ↦ by linear_combination h + hcosC, fun h ↦ by linear_combination h - hcosC⟩
  refine ⟨hv_ne, hv_norm, h1v_norm, ⟨(E₀ : ℂ), (hsp_iff _).mpr hE₀C, ?_, ?_⟩,
      hhi, hE₀_neg, fun E hE hEnorm ↦ ?_⟩
  · simpa [hbeta, Complex.norm_real, Real.norm_eq_abs] using hE₀_abs
  · intro E' hE' hne
    by_contra! hle
    have hE'_norm : ‖E'‖ < 1 := by
      have : ‖E' - (betaRoot 2 1 : ℂ)‖ ≤ ‖(E₀ : ℂ) - (betaRoot 2 1 : ℂ)‖ := hle
      simp only [hbeta, Complex.ofReal_zero, sub_zero] at this ⊢
      exact this.trans_lt (by simpa [Complex.norm_real, Real.norm_eq_abs] using hE₀_abs)
    exact hne (huniq E' ((hsp_iff E').mp hE') hE'_norm)
  · rw [hbeta, Complex.ofReal_zero, sub_zero] at hEnorm
    exact huniq E ((hsp_iff E).mp hE) hEnorm

/-- Disproof of the literal formula in `thm:localstructure2` at $L = 2, k = 1, \kappa = 0$: the
literal first-order approximation vanishes identically at $L = 2, k = 1, \kappa = 0$, whereas the
nearest Floquet eigenvalue is $-4 / (v + \sqrt{v^2 + 16}) = -4/v + O(v^{-3})$. -/
theorem thm_localstructure2_literal_false :
    ∀ C R δ : ℝ, 0 < C → 0 < R → 0 < δ →
      ∃ v : ℂ, v ≠ 0 ∧ R < ‖v‖ ∧ ‖1 / v‖ < δ ∧ ‖(Real.cos 0 : ℂ) / v‖ < δ ∧
        (∃ E ∈ sparseFloquetSpectrum 2 v 0, ‖E - (betaRoot 2 1 : ℂ)‖ < 1 ∧
          ∀ E' ∈ sparseFloquetSpectrum 2 v 0, E' ≠ E →
            ‖E - (betaRoot 2 1 : ℂ)‖ < ‖E' - (betaRoot 2 1 : ℂ)‖) ∧
        ∀ E ∈ sparseFloquetSpectrum 2 v 0, ‖E - (betaRoot 2 1 : ℂ)‖ < 1 →
          C * (‖1 / v‖ + ‖(Real.cos 0 : ℂ) / v‖) ^ 2 <
            ‖E - ((betaRoot 2 1 : ℂ) -
              ((2 * Real.sin (1 * Real.pi / (2 : ℝ)) ^ 2 / (2 : ℝ) : ℝ) : ℂ) * (1 / v) -
              (-1 : ℂ) ^ 1 *
                ((2 * Real.sin (1 * Real.pi / (2 : ℝ)) ^ 2 / (2 : ℝ) : ℝ) : ℂ) *
                ((Real.cos 0 : ℂ) / v))‖ := by
  intro C R δ hC hR hδ
  let M : ℝ := max (max (R + 1) (2 / δ + 1)) (max 26 (2 * C + 1))
  have hM26 : 26 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hMpos : 0 < M := by linarith
  have hMR : R + 1 ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hMδ : 2 / δ + 1 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hMC : 2 * C + 1 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨hv_ne, hv_norm, h1v_norm, hspec, hhi, hE₀_neg, huniq⟩ :=
    two_one_counterexample_core 0 4 M (by norm_num)
      (by simp [Real.cos_zero]; norm_num) (by linarith [hM26])
  set E₀ : ℝ := -(2 * 4) / (M + Real.sqrt (M ^ 2 + 4 * 4))
  have h1v_lt : 1 / M < δ := by
    have hpos : 0 < 1 / δ := by positivity
    have h2δ : 2 / δ = 2 * (1 / δ) := by ring
    have h1δ : 1 / δ < M := by linarith [hMδ]
    exact (div_lt_iff₀ hMpos).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hδ).mp h1δ)
  refine ⟨(M : ℂ), hv_ne, by rw [hv_norm]; linarith [hMR], by rw [h1v_norm]; exact h1v_lt,
    by rw [Real.cos_zero, Complex.ofReal_one, h1v_norm]; exact h1v_lt, hspec, fun E hE hEnorm ↦ ?_⟩
  rw [huniq E hE hEnorm]
  have hlit : (betaRoot 2 1 : ℂ) -
      ((2 * Real.sin (1 * Real.pi / (2 : ℝ)) ^ 2 / (2 : ℝ) : ℝ) : ℂ) * (1 / (M : ℂ)) -
      (-1 : ℂ) ^ 1 *
        ((2 * Real.sin (1 * Real.pi / (2 : ℝ)) ^ 2 / (2 : ℝ) : ℝ) : ℂ) *
        ((Real.cos 0 : ℂ) / (M : ℂ)) = 0 := by
    simp [betaRoot_def, Real.sin_pi_div_two, Real.cos_pi_div_two, Real.cos_zero]
  rw [hlit, sub_zero, Complex.norm_real, Real.norm_eq_abs, Real.cos_zero, Complex.ofReal_one,
    h1v_norm]
  have habs_ge : 8 / (2 * M + 1) ≤ |E₀| := by
    rw [abs_of_neg hE₀_neg]
    have hhi' : E₀ ≤ -(8 / (2 * M + 1)) := hhi.trans_eq (by ring)
    linarith [hhi']
  have h3M : 3 / M < 8 / (2 * M + 1) := by rw [div_lt_div_iff₀ hMpos (by linarith)]; linarith
  have hrhs_lt : C * (1 / M + 1 / M) ^ 2 < 3 / M := by
    have h2C : 4 * C < 2 * M := by linarith [hMC]
    calc C * (1 / M + 1 / M) ^ 2
        = 4 * C / M ^ 2 := by ring
      _ < (2 * M) / M ^ 2 := by gcongr
      _ = 2 / M := by field_simp [hMpos.ne']
      _ < 3 / M := by gcongr; norm_num
  linarith

/-- Disproof of the literal `1 / v` coefficient in `thm:localstructure2` at
$L = 2, k = 1, \kappa = \pi / 2$ (where $\cos(\pi / 2) = 0$): even with the $\cos\kappa / v$ term
vanishing identically, the $1/v$ coefficient is $-2/v$, not $-1/v$. -/
theorem thm_localstructure2_literal_pi_div_two_false :
    ∀ C R δ : ℝ, 0 < C → 0 < R → 0 < δ →
      ∃ v : ℂ, v ≠ 0 ∧ R < ‖v‖ ∧ ‖1 / v‖ < δ ∧
        ‖(Real.cos (Real.pi / 2) : ℂ) / v‖ < δ ∧
        (∃ E ∈ sparseFloquetSpectrum 2 v (Real.pi / 2), ‖E - (betaRoot 2 1 : ℂ)‖ < 1 ∧
          ∀ E' ∈ sparseFloquetSpectrum 2 v (Real.pi / 2), E' ≠ E →
            ‖E - (betaRoot 2 1 : ℂ)‖ < ‖E' - (betaRoot 2 1 : ℂ)‖) ∧
        ∀ E ∈ sparseFloquetSpectrum 2 v (Real.pi / 2), ‖E - (betaRoot 2 1 : ℂ)‖ < 1 →
          C * (‖1 / v‖ + ‖(Real.cos (Real.pi / 2) : ℂ) / v‖) ^ 2 <
            ‖E - ((betaRoot 2 1 : ℂ) -
              ((2 * Real.sin (1 * Real.pi / (2 : ℝ)) ^ 2 / (2 : ℝ) : ℝ) : ℂ) * (1 / v) -
              (-1 : ℂ) ^ 1 *
                ((2 * Real.sin (1 * Real.pi / (2 : ℝ)) ^ 2 / (2 : ℝ) : ℝ) : ℂ) *
                ((Real.cos (Real.pi / 2) : ℂ) / v))‖ := by
  intro C R δ hC hR hδ
  let M : ℝ := max (max (R + 1) (1 / δ + 1)) (max 18 (2 * C + 1))
  have hM18 : 18 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hMpos : 0 < M := by linarith
  have hMR : R + 1 ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hMδ : 1 / δ + 1 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hMC : 2 * C + 1 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨hv_ne, hv_norm, h1v_norm, hspec, hhi, _, huniq⟩ :=
    two_one_counterexample_core (Real.pi / 2) 2 M (by norm_num)
      (by simp [Real.cos_pi_div_two]) (by linarith [hM18])
  set E₀ : ℝ := -(2 * 2) / (M + Real.sqrt (M ^ 2 + 4 * 2))
  have h1v_lt : 1 / M < δ := (div_lt_iff₀ hMpos).mpr
    (by rw [mul_comm]; exact (div_lt_iff₀ hδ).mp (by linarith [hMδ]))
  refine ⟨(M : ℂ), hv_ne, by rw [hv_norm]; linarith [hMR], by rw [h1v_norm]; exact h1v_lt,
    by simp [Real.cos_pi_div_two, hδ], hspec, fun E hE hEnorm ↦ ?_⟩
  rw [huniq E hE hEnorm]
  have hlit : (betaRoot 2 1 : ℂ) -
      ((2 * Real.sin (1 * Real.pi / (2 : ℝ)) ^ 2 / (2 : ℝ) : ℝ) : ℂ) * (1 / (M : ℂ)) -
      (-1 : ℂ) ^ 1 *
        ((2 * Real.sin (1 * Real.pi / (2 : ℝ)) ^ 2 / (2 : ℝ) : ℝ) : ℂ) *
        ((Real.cos (Real.pi / 2) : ℂ) / (M : ℂ)) = ((-(1 / M) : ℝ) : ℂ) := by
    simp [betaRoot_def, Real.sin_pi_div_two, Real.cos_pi_div_two]
  rw [hlit, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    Real.cos_pi_div_two, Complex.ofReal_zero, zero_div, norm_zero, add_zero, h1v_norm]
  have hhi' : E₀ ≤ -(4 / (2 * M + 1)) := hhi.trans_eq (by ring)
  have h4_gt : 1 / M < 4 / (2 * M + 1) := by rw [div_lt_div_iff₀ hMpos (by linarith)]; linarith
  have hneg_diff : E₀ - -(1 / M) < 0 := by linarith
  have habs_ge : 4 / (2 * M + 1) - 1 / M ≤ |E₀ - -(1 / M)| := by
    rw [abs_of_neg hneg_diff]
    linarith
  have hhalf_lt : 1 / (2 * M) < 4 / (2 * M + 1) - 1 / M := by
    have h1 : 3 / (2 * M) < 4 / (2 * M + 1) := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      linarith
    have h2 : 4 / (2 * M + 1) - 1 / M - 1 / (2 * M) = 4 / (2 * M + 1) - 3 / (2 * M) := by ring
    linarith
  have hC_lt : C * (1 / M) ^ 2 < 1 / (2 * M) := by
    calc C * (1 / M) ^ 2
        = C / M ^ 2 := by ring
      _ < (M / 2) / M ^ 2 := by gcongr; linarith [hMC]
      _ = 1 / (2 * M) := by field_simp [hMpos.ne']
  linarith

private lemma sin_beta_angle_pos' {L k : ℕ} (hk : 1 ≤ k) (hkL : k < L) :
    0 < Real.sin ((k : ℝ) * Real.pi / (L : ℝ)) := by
  have hL : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkL' : (k : ℝ) < (L : ℝ) := by exact_mod_cast hkL
  have hlt : (k : ℝ) * Real.pi / (L : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hL]
    nlinarith [Real.pi_pos]
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) hlt

private lemma large_v_poly_setup {L k : ℕ} (hk : 1 ≤ k) (hkL : k < L) :
    let f : ℂ[X] := (U ℂ ((L - 1 : ℕ) : ℤ)).comp (Polynomial.C (1 / 2 : ℂ) * X)
    let g : ℂ[X] := 2 * (T ℂ (L : ℤ)).comp (Polynomial.C (1 / 2 : ℂ) * X)
    let φ : ℝ := (k : ℝ) * Real.pi / (L : ℝ)
    f.IsRoot (betaRoot L k : ℂ) ∧
    f.derivative.eval (betaRoot L k : ℂ) =
      -((L : ℂ) * (-1 : ℂ) ^ k) / (2 * (Real.sin φ : ℂ) ^ 2) ∧
    f.derivative.eval (betaRoot L k : ℂ) ≠ 0 ∧
    g.eval (betaRoot L k : ℂ) = 2 * (-1 : ℂ) ^ k ∧
    g.eval (betaRoot L k : ℂ) / f.derivative.eval (betaRoot L k : ℂ) =
      -((4 * Real.sin φ ^ 2 / (L : ℝ) : ℝ) : ℂ) ∧
    (1 / f.derivative.eval (betaRoot L k : ℂ)) * (-2 : ℂ) =
      (-1 : ℂ) ^ k * ((4 * Real.sin φ ^ 2 / (L : ℝ) : ℝ) : ℂ) := by
  intro f g φ
  have hL : 1 ≤ L := by omega
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsin_ne : Real.sin φ ≠ 0 := (sin_beta_angle_pos' hk hkL).ne'
  have hsinC : (Real.sin φ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_ne
  have hm1_ne : (-1 : ℂ) ≠ 0 := by norm_num
  have hbeta_half : (betaRoot L k : ℂ) / 2 = (Real.cos φ : ℂ) := by
    rw [betaRoot_def, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  have hf_root : f.IsRoot (betaRoot L k : ℂ) := by
    simp only [f, Polynomial.IsRoot.def, eval_comp, eval_mul, eval_C, eval_X]
    rw [show (1 / 2 : ℂ) * (betaRoot L k : ℂ) = (betaRoot L k : ℂ) / 2 by ring]
    exact U_complex_eval_half_betaRoot hk hkL
  have hg_val : g.eval (betaRoot L k : ℂ) = 2 * (-1 : ℂ) ^ k := by
    simp only [g, eval_mul, eval_ofNat, eval_comp, eval_C, eval_X]
    rw [show (1 / 2 : ℂ) * (betaRoot L k : ℂ) = (betaRoot L k : ℂ) / 2 by ring,
      T_complex_eval_half_betaRoot hk hkL]
  have hcos1 : (Real.cos φ : ℂ) ≠ 1 := by
    intro heq
    have htrig := Real.cos_sq_add_sin_sq φ
    have hR : Real.cos φ = 1 := Complex.ofReal_injective (heq.trans Complex.ofReal_one.symm)
    rw [hR, one_pow] at htrig
    exact hsin_ne (sq_eq_zero_iff.mp (by linarith))
  have hcosm1 : (Real.cos φ : ℂ) ≠ -1 := by
    intro heq
    have htrig := Real.cos_sq_add_sin_sq φ
    have hR : Real.cos φ = -1 := Complex.ofReal_injective (heq.trans (by push_cast; rfl))
    rw [hR] at htrig
    exact hsin_ne (sq_eq_zero_iff.mp (by linarith))
  have hf_deriv : f.derivative.eval (betaRoot L k : ℂ) =
      -((L : ℂ) * (-1 : ℂ) ^ k) / (2 * (Real.sin φ : ℂ) ^ 2) := by
    have hdf : f.derivative =
        Polynomial.C (1 / 2 : ℂ) * (Polynomial.derivative (U ℂ ((L - 1 : ℕ) : ℤ))).comp
          (Polynomial.C (1 / 2 : ℂ) * X) := by
      simp only [f, derivative_comp, derivative_mul, derivative_C, zero_mul, derivative_X,
        mul_one]
      ring
    rw [hdf, eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_X,
      show (1 / 2 : ℂ) * (betaRoot L k : ℂ) = (betaRoot L k : ℂ) / 2 by ring, hbeta_half,
      derivative_U_eval_eq_div (L - 1) hcos1 hcosm1]
    have hLsub : ((L - 1 : ℕ) : ℂ) + 1 = (L : ℂ) := by
      rw [Nat.cast_sub hL]
      push_cast
      ring
    have hLadd : L - 1 + 1 = L := by omega
    rw [hLsub, hLadd, ← hbeta_half, T_complex_eval_half_betaRoot hk hkL,
      U_complex_eval_half_betaRoot hk hkL, mul_zero, sub_zero, hbeta_half]
    have hC : (Real.cos φ : ℂ) ^ 2 + (Real.sin φ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq φ
    rw [show (Real.cos φ : ℂ) ^ 2 - 1 = -(Real.sin φ : ℂ) ^ 2 by linear_combination hC]
    field_simp [hsinC]
  have hf'_ne : f.derivative.eval (betaRoot L k : ℂ) ≠ 0 := by
    rw [hf_deriv]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hL0 (pow_ne_zero _ hm1_ne)))
      (mul_ne_zero two_ne_zero (pow_ne_zero _ hsinC))
  have hsq1 : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hcast : ((4 * Real.sin φ ^ 2 / (L : ℝ) : ℝ) : ℂ) =
      4 * (Real.sin φ : ℂ) ^ 2 / (L : ℂ) := by
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow,
      Complex.ofReal_natCast]
  refine ⟨hf_root, hf_deriv, hf'_ne, hg_val, ?_, ?_⟩
  · rw [hg_val, hf_deriv, hcast]
    field_simp [hL0, hsinC, pow_ne_zero k hm1_ne]
    ring
  · rw [hf_deriv, hcast]
    have hpow_ne : (-1 : ℂ) ^ k ≠ 0 := pow_ne_zero k hm1_ne
    rw [one_div_div, div_mul_eq_mul_div, eq_comm, mul_div_assoc',
      div_eq_div_iff hL0 (neg_ne_zero.mpr (mul_ne_zero hL0 hpow_ne))]
    linear_combination -4 * (L : ℂ) * (Real.sin φ : ℂ) ^ 2 * hsq1

/-- **Analytic Repaired Large-`|v|` Floquet Perturbation (`thm:localstructure2`)**: parametric
analytic branch $\beta_k^{\mathrm{fn}}(s, u)$ ($s = 1/v$, $u = \cos\kappa / v$) near
$\beta_k = 2\cos\frac{k\pi}{L}$ for $1 \le k < L$. -/
theorem floquet_large_v_analytic {L k : ℕ} (hk : 1 ≤ k) (hkL : k < L) :
    ∃ β_fn : ℂ × ℂ → ℂ, ∃ δ > 0, ∃ r > 0,
      AnalyticAt ℂ β_fn (0, 0) ∧
      β_fn (0, 0) = (betaRoot L k : ℂ) ∧
      (∀ (v : ℂ) (κ : ℝ), v ≠ 0 → ‖1 / v‖ < δ → ‖(Real.cos κ : ℂ) / v‖ < δ →
        β_fn (1 / v, (Real.cos κ : ℂ) / v) ∈
          sparseFloquetSpectrum L v κ ∩ Metric.ball (betaRoot L k : ℂ) r ∧
        (∀ E ∈ sparseFloquetSpectrum L v κ ∩ Metric.ball (betaRoot L k : ℂ) r,
          E = β_fn (1 / v, (Real.cos κ : ℂ) / v)) ∧
        (κ ∈ Set.Icc (0 : ℝ) Real.pi →
          β_fn (1 / v, (Real.cos κ : ℂ) / v) ∈ spectrum ℂ (sparseSchrodinger L v))) ∧
      (fun p : ℂ × ℂ ↦ β_fn p -
          ((betaRoot L k : ℂ) -
            ((4 * Real.sin ((k : ℝ) * Real.pi / (L : ℝ)) ^ 2 / (L : ℝ) : ℝ) : ℂ) * p.1 +
            (-1 : ℂ) ^ k *
              ((4 * Real.sin ((k : ℝ) * Real.pi / (L : ℝ)) ^ 2 / (L : ℝ) : ℝ) : ℂ) * p.2))
        =O[𝓝 (0, 0)] fun p : ℂ × ℂ ↦ (‖p.1‖ + ‖p.2‖) ^ 2 := by
  have hL : 1 ≤ L := by omega
  let f : ℂ[X] := (U ℂ ((L - 1 : ℕ) : ℤ)).comp (Polynomial.C (1 / 2 : ℂ) * X)
  let g : ℂ[X] := 2 * (T ℂ (L : ℤ)).comp (Polynomial.C (1 / 2 : ℂ) * X)
  obtain ⟨hf_root, _, hf'_ne, _, hgf', h2f'⟩ := large_v_poly_setup hk hkL
  obtain ⟨β_raw, δ₀, hδ₀_pos, r, hr_pos, hβ_an, hβ_0, hβ_ball, hβ_bigO⟩ :=
    simple_root_perturb (g := g) hf_root hf'_ne
  let β_fn : ℂ × ℂ → ℂ := fun p ↦ β_raw (p.1, -2 * p.2)
  have hlin_an : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ (p.1, -2 * p.2)) (0, 0) :=
    analyticAt_fst.prod (analyticAt_const.mul analyticAt_snd)
  have hβ_fn_an : AnalyticAt ℂ β_fn (0, 0) := hβ_an.comp_of_eq hlin_an (by simp)
  have hβ_fn_0 : β_fn (0, 0) = (betaRoot L k : ℂ) := by simp [β_fn, hβ_0]
  have hroot_iff : ∀ v : ℂ, v ≠ 0 → ∀ κ : ℝ, ∀ E : ℂ,
      (f - Polynomial.C (1 / v) * g - Polynomial.C (-2 * ((Real.cos κ : ℂ) / v))).IsRoot E ↔
        E ∈ sparseFloquetSpectrum L v κ := by
    intro v hv κ E
    rw [mem_sparseFloquetSpectrum_iff, discriminant_eq_chebyshev hL, Polynomial.IsRoot.def]
    simp only [f, g, eval_sub, eval_mul, eval_ofNat, eval_comp, eval_C, eval_X]
    rw [show (1 / 2 : ℂ) * E = E / 2 by ring]
    constructor
    · intro h
      have hm := congrArg (-v * ·) h
      rw [mul_zero] at hm
      have heq : 2 * (T ℂ (L : ℤ)).eval (E / 2) - v * (U ℂ ((L - 1 : ℕ) : ℤ)).eval (E / 2) -
          2 * (Real.cos κ : ℂ) =
          -v * ((U ℂ ((L - 1 : ℕ) : ℤ)).eval (E / 2) -
            1 / v * (2 * (T ℂ (L : ℤ)).eval (E / 2)) - -2 * ((Real.cos κ : ℂ) / v)) := by
        field_simp [hv]
        ring
      linear_combination hm + heq
    · intro h
      have heq : (U ℂ ((L - 1 : ℕ) : ℤ)).eval (E / 2) -
          1 / v * (2 * (T ℂ (L : ℤ)).eval (E / 2)) - -2 * ((Real.cos κ : ℂ) / v) =
          (-1 / v) * (2 * (T ℂ (L : ℤ)).eval (E / 2) -
            v * (U ℂ ((L - 1 : ℕ) : ℤ)).eval (E / 2) - 2 * (Real.cos κ : ℂ)) := by
        field_simp [hv]
        ring
      rw [heq, h, sub_self, mul_zero]
  refine ⟨β_fn, δ₀ / 2, half_pos hδ₀_pos, r, hr_pos, hβ_fn_an, hβ_fn_0, ?_, ?_⟩
  · intro v κ hv h1v hcos
    have h1v' : ‖1 / v‖ < δ₀ := h1v.trans (half_lt_self hδ₀_pos)
    have ht' : ‖-2 * ((Real.cos κ : ℂ) / v)‖ < δ₀ := by
      rw [norm_mul, norm_neg, Complex.norm_ofNat]
      linarith
    obtain ⟨hm, hrt, _, huniq⟩ := hβ_ball (1 / v) (-2 * ((Real.cos κ : ℂ) / v)) h1v' ht'
    refine ⟨⟨(hroot_iff v hv κ _).mp hrt, hm⟩, fun E ⟨hE_sp, hE_ball⟩ ↦ ?_, fun hκ ↦ ?_⟩
    · exact huniq E hE_ball ((hroot_iff v hv κ E).mpr hE_sp)
    · rw [spectrum_sparseSchrodinger_eq_iUnion_sparseFloquetSpectrum hL]
      exact Set.mem_biUnion hκ ((hroot_iff v hv κ _).mp hrt)
  · have ht : Tendsto (fun p : ℂ × ℂ ↦ (p.1, -2 * p.2)) (𝓝 (0, 0)) (𝓝 (0, 0)) := by
      simpa using (continuous_fst.prodMk
        (continuous_const.mul continuous_snd) :
          Continuous fun p : ℂ × ℂ ↦ (p.1, (-2 : ℂ) * p.2)).tendsto (0, 0)
    have hcomp := hβ_bigO.comp_tendsto ht
    have hnorm : (fun p : ℂ × ℂ ↦ (‖p.1‖ + ‖-2 * p.2‖) ^ 2) =O[𝓝 (0, 0)]
        fun p : ℂ × ℂ ↦ (‖p.1‖ + ‖p.2‖) ^ 2 := by
      refine Asymptotics.IsBigO.of_bound 4 (Eventually.of_forall fun p ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _),
        norm_mul, norm_neg, Complex.norm_ofNat]
      have h1 : ‖p.1‖ + 2 * ‖p.2‖ ≤ 2 * (‖p.1‖ + ‖p.2‖) := by linarith [norm_nonneg p.1]
      calc (‖p.1‖ + 2 * ‖p.2‖) ^ 2
          ≤ (2 * (‖p.1‖ + ‖p.2‖)) ^ 2 := by gcongr
        _ = 4 * (‖p.1‖ + ‖p.2‖) ^ 2 := by ring
    refine (hcomp.trans hnorm).congr' (Eventually.of_forall fun p ↦ ?_)
      (Eventually.of_forall fun _ ↦ rfl)
    dsimp only [Function.comp_apply, β_fn]
    rw [hgf', show (1 / f.derivative.eval (betaRoot L k : ℂ)) * (-2 * p.2) =
        ((1 / f.derivative.eval (betaRoot L k : ℂ)) * (-2 : ℂ)) * p.2 by ring, h2f']
    ring

/-- **Repaired Large-`|v|` Floquet Perturbation (`thm:localstructure2`)**: for $1 \le k < L$, when
$|1/v|$ and $|\cos\kappa / v|$ are sufficiently small, the unique element $\beta_k(v, \kappa)$ of
$\sigma_\kappa(H)$ nearest $\beta_k = 2\cos\frac{k\pi}{L}$ satisfies
$\beta_k(v, \kappa) = \beta_k - \frac{4\sin^2\frac{k\pi}{L}}{L}\frac{1}{v} +
(-1)^k\frac{4\sin^2\frac{k\pi}{L}}{L}\frac{\cos\kappa}{v} + O((|1/v| + |\cos\kappa / v|)^2)$. -/
theorem floquet_large_v_repaired {L k : ℕ} (hk : 1 ≤ k) (hkL : k < L) :
    ∃ δ > 0, ∃ r > 0, ∃ C > 0, ∃ β_pert : ℂ → ℝ → ℂ,
      ∀ (v : ℂ) (κ : ℝ), v ≠ 0 → ‖1 / v‖ < δ → ‖(Real.cos κ : ℂ) / v‖ < δ →
        β_pert v κ ∈ sparseFloquetSpectrum L v κ ∩ Metric.ball (betaRoot L k : ℂ) r ∧
        (∀ E ∈ sparseFloquetSpectrum L v κ ∩ Metric.ball (betaRoot L k : ℂ) r,
          E = β_pert v κ) ∧
        (∀ E ∈ sparseFloquetSpectrum L v κ, E ≠ β_pert v κ →
          ‖β_pert v κ - (betaRoot L k : ℂ)‖ < ‖E - (betaRoot L k : ℂ)‖) ∧
        (κ ∈ Set.Icc (0 : ℝ) Real.pi → β_pert v κ ∈ spectrum ℂ (sparseSchrodinger L v)) ∧
        ‖β_pert v κ - ((betaRoot L k : ℂ) -
          ((4 * Real.sin ((k : ℝ) * Real.pi / (L : ℝ)) ^ 2 / (L : ℝ) : ℝ) : ℂ) * (1 / v) +
          (-1 : ℂ) ^ k *
            ((4 * Real.sin ((k : ℝ) * Real.pi / (L : ℝ)) ^ 2 / (L : ℝ) : ℝ) : ℂ) *
            ((Real.cos κ : ℂ) / v))‖ ≤
          C * (‖1 / v‖ + ‖(Real.cos κ : ℂ) / v‖) ^ 2 := by
  obtain ⟨β_fn, δ₁, hδ₁_pos, r, hr_pos, hβ_an, hβ_0, hβ_spec, hβ_bigO⟩ :=
    floquet_large_v_analytic hk hkL
  have hbig : (fun p : ℂ × ℂ ↦ β_fn p - ((betaRoot L k : ℂ) +
      (-((4 * Real.sin ((k : ℝ) * Real.pi / (L : ℝ)) ^ 2 / (L : ℝ) : ℝ) : ℂ)) * p.1 +
      ((-1 : ℂ) ^ k *
        ((4 * Real.sin ((k : ℝ) * Real.pi / (L : ℝ)) ^ 2 / (L : ℝ) : ℝ) : ℂ)) * p.2))
      =O[𝓝 (0, 0)] fun p : ℂ × ℂ ↦ (‖p.1‖ + ‖p.2‖) ^ 2 := by
    refine hβ_bigO.congr' (Eventually.of_forall fun p ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    ring
  obtain ⟨C, hC_pos, δ₂, hδ₂_pos, hC⟩ :=
    analytic_prod_half_ball_and_quad_bound hr_pos hβ_an hβ_0 hbig
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, r, hr_pos, C, hC_pos,
    fun v κ ↦ β_fn (1 / v, (Real.cos κ : ℂ) / v), fun v κ hv h1v hcos ↦ ?_⟩
  obtain ⟨hmem, huniq, hspec⟩ := hβ_spec v κ hv (h1v.trans_le (min_le_left _ _))
    (hcos.trans_le (min_le_left _ _))
  obtain ⟨hlt_half, hbd⟩ := hC (1 / v) ((Real.cos κ : ℂ) / v) (h1v.trans_le (min_le_right _ _))
    (hcos.trans_le (min_le_right _ _))
  refine ⟨hmem, huniq, fun E hE_sp hE_ne ↦ ?_, hspec, ?_⟩
  · have hE_out : ¬ E ∈ Metric.ball (betaRoot L k : ℂ) r := fun hE_in ↦
      hE_ne (huniq E ⟨hE_sp, hE_in⟩)
    rw [Metric.mem_ball, dist_eq_norm, not_lt] at hE_out
    linarith
  · convert hbd using 2
    ring

end Papers.arxiv_2211_03326
