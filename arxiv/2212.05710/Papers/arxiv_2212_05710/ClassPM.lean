module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, "The sharp refined
   Bohr-Rogosinski inequalities for certain classes of harmonic mappings", arXiv:2212.05710,
   https://arxiv.org/abs/2212.05710. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_05710.ClassPAlpha

import PaperLib.Analysis.Complex.Bohr.RefinedCoeff
import PaperLib.Analysis.Complex.PositiveRealPart
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Refined Bohr–Rogosinski Inequalities for the Class $\mathcal{P}^0_{\mathcal{H}}(M)$

This module formalizes Section 2.2 (Lemmas 2.3–2.4 and Theorem 2.2) of Molla Basir Ahamed,
*The sharp refined Bohr-Rogosinski inequalities for certain classes of harmonic mappings*
(`arXiv:2212.05710`), concerning the class
$$\mathcal{P}^0_{\mathcal{H}}(M) =
  \{f = h + \overline{g} \in \mathcal{H}_0 : \mathrm{Re}(z h''(z)) > -M + |z g''(z)|
  \text{ for } z \in \mathbb{D}\}$$
for $0 < M < \frac{1}{2(\log 4 - 1)}$.

## Main declarations

- `IsClassPM`: membership predicate for $\mathcal{P}^0_{\mathcal{H}}(M)$.
- `IsClassPM.norm_taylorCoeffZero_add_le`, `IsClassPM.abs_norm_taylorCoeffZero_sub_le`,
  `IsClassPM.norm_taylorCoeffZero_fst_le`: sharp coefficient estimates
  (Lemma 2.3).
- `IsClassPM.norm_harmonicMap_le`, `IsClassPM.norm_harmonicMap_ge`,
  `IsClassPM.boundaryDistAtZero_ge`: sharp growth estimates and boundary distance lower bound
  (Lemma 2.4 and eq. (2.18)).
- `phiPM`, `bohrRadiusPM`, `existsUnique_bohrRadiusPM`,
  `refinedBohrRogosinskiSum_le_of_isClassPM`: sharp refined Bohr–Rogosinski inequality for
  $N \ge 5$ (Theorem 2.2).
-/

public section

namespace Papers.arxiv_2212_05710

open Complex Filter MeasureTheory Metric Set Topology
open scoped BigOperators Nat

/-! ### Definition of $\mathcal{P}^0_{\mathcal{H}}(M)$ and Carathéodory Reduction -/

section ClassPMDef

/-- The harmonic class
$$\mathcal{P}^0_{\mathcal{H}}(M) = \{f = h + \overline{g} \in \mathcal{H}_0 :
  \mathrm{Re}(z h''(z)) > -M + |z g''(z)| \text{ for all } z \in \mathbb{D}\}.$$ -/
@[expose] def IsClassPM (M : ℝ) (h g : ℂ → ℂ) : Prop :=
  IsNormalizedHarmonicZero h g ∧
    ∀ z ∈ ball (0 : ℂ) 1, -M + ‖z * deriv (deriv g) z‖ < (z * deriv (deriv h) z).re

/-- Definitional characterization of `IsClassPM`. -/
@[grind =]
theorem isClassPM_iff {M : ℝ} {h g : ℂ → ℂ} :
    IsClassPM M h g ↔
      IsNormalizedHarmonicZero h g ∧
        ∀ z ∈ ball (0 : ℂ) 1, -M + ‖z * deriv (deriv g) z‖ < (z * deriv (deriv h) z).re := by
  rfl

/-- Any `M` admitting `(h, g) ∈ 𝒫⁰_ℋ(M)` satisfies `0 < M`. -/
theorem IsClassPM.pos {M : ℝ} {h g : ℂ → ℂ} (hf : IsClassPM M h g) : 0 < M := by
  have h0 := hf.2 0 (mem_ball_self zero_lt_one)
  simp only [zero_mul, norm_zero, add_zero, Complex.zero_re] at h0
  linarith

/-- For `(h, g) ∈ 𝒫⁰_ℋ(M)` and any `ε : ℂ` with `‖ε‖ = 1`, the transform
`F(z) = M + z (h''(z) + ε g''(z))` belongs to `Complex.IsCaratheodoryOnDisc` with `F 0 = M`. -/
theorem IsClassPM.isCaratheodoryOnDisc_transform {M : ℝ} {h g : ℂ → ℂ}
    (hf : IsClassPM M h g) {ε : ℂ} (hε : ‖ε‖ = 1) :
    IsCaratheodoryOnDisc
      (fun z : ℂ ↦ (M : ℂ) + z * (deriv (deriv h) z + ε * deriv (deriv g) z)) := by
  rw [isCaratheodoryOnDisc_iff]
  refine ⟨?_, fun z hz ↦ ?_⟩
  · have hh_an : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) :=
      fun w hw ↦ hf.1.1.1.analyticAt (isOpen_ball.mem_nhds hw)
    have hg_an : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) :=
      fun w hw ↦ hf.1.1.2.1.analyticAt (isOpen_ball.mem_nhds hw)
    exact (differentiableOn_const _).add (differentiableOn_id.mul
      (hh_an.deriv.deriv.differentiableOn.add
        ((differentiableOn_const ε).mul hg_an.deriv.deriv.differentiableOn)))
  · have hstrict := hf.2 z hz
    have hre : ((M : ℂ) + z * (deriv (deriv h) z + ε * deriv (deriv g) z)).re =
        M + (z * deriv (deriv h) z).re + (ε * (z * deriv (deriv g) z)).re := by
      have halg : (M : ℂ) + z * (deriv (deriv h) z + ε * deriv (deriv g) z) =
          (M : ℂ) + z * deriv (deriv h) z + ε * (z * deriv (deriv g) z) := by ring
      rw [halg]
      simp
    have hbound : -‖z * deriv (deriv g) z‖ ≤ (ε * (z * deriv (deriv g) z)).re := by
      calc -‖z * deriv (deriv g) z‖
          = -(‖ε‖ * ‖z * deriv (deriv g) z‖) := by rw [hε, one_mul]
        _ = -‖ε * (z * deriv (deriv g) z)‖ := by rw [← norm_mul]
        _ ≤ (ε * (z * deriv (deriv g) z)).re := neg_le_of_abs_le (Complex.abs_re_le_norm _)
    linarith

end ClassPMDef

/-! ### Sharp Coefficient Bounds (Lemma 2.3) -/

section CoefficientBoundsPM

/-- Summability of `k ↦ c / ((k + N)(k + N - 1)) * r ^ (k + N)` for `0 ≤ r < 1` and `2 ≤ N`. -/
lemma summable_const_div_mul_pred_mul_pow {N : ℕ} (hN : 2 ≤ N) (c : ℝ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    Summable (fun k : ℕ ↦
      c / (((k : ℝ) + (N : ℝ)) * ((k : ℝ) + (N : ℝ) - 1)) * r ^ (k + N)) := by
  have hgeom : Summable (fun k : ℕ ↦ |c| * r ^ (k + N)) :=
    ((summable_geometric_of_lt_one hr0 hr1).mul_left (r ^ N)).mul_left |c| |>.congr
      fun k ↦ by ring
  refine Summable.of_norm_bounded hgeom fun k ↦ ?_
  have hkN1 : (2 : ℝ) ≤ (k : ℝ) + (N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hkN2 : (1 : ℝ) ≤ (k : ℝ) + (N : ℝ) - 1 := by linarith
  have hden1 : (1 : ℝ) ≤ ((k : ℝ) + (N : ℝ)) * ((k : ℝ) + (N : ℝ) - 1) := by nlinarith
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by linarith : (0 : ℝ) <
    ((k : ℝ) + (N : ℝ)) * ((k : ℝ) + (N : ℝ) - 1)), abs_pow, abs_of_nonneg hr0]
  calc |c| / (((k : ℝ) + (N : ℝ)) * ((k : ℝ) + (N : ℝ) - 1)) * r ^ (k + N)
      ≤ |c| / 1 * r ^ (k + N) := by gcongr
    _ = |c| * r ^ (k + N) := by ring

/-- **Lemma 2.3(i)**: For `f = h + \overline{g} ∈ 𝒫⁰_ℋ(M)` and
`n ≥ 2`, `|a_n| + |b_n| ≤ 2M / (n(n - 1))`. -/
theorem IsClassPM.norm_taylorCoeffZero_add_le {M : ℝ} {h g : ℂ → ℂ}
    (hf : IsClassPM M h g) {n : ℕ} (hn : 2 ≤ n) :
    ‖taylorCoeffZero h n‖ + ‖taylorCoeffZero g n‖ ≤
      2 * M / ((n : ℝ) * ((n : ℝ) - 1)) := by
  obtain ⟨ε, hε, hnorm_eq⟩ :=
    exists_unit_norm_add_mul_eq (taylorCoeffZero h n) (taylorCoeffZero g n)
  let H : ℂ → ℂ := fun z ↦ deriv (deriv h) z + ε * deriv (deriv g) z
  let F : ℂ → ℂ := fun z ↦ (M : ℂ) + z * H z
  have hF_car : IsCaratheodoryOnDisc F := hf.isCaratheodoryOnDisc_transform hε
  have hF0 : (F 0).re = M := by simp [F]
  have hm1 : 1 ≤ n - 1 := by omega
  have hcar_bound := hF_car.norm_iteratedDeriv_zero_div_factorial_le hm1
  rw [hF0, ← taylorCoeffZero_def] at hcar_bound
  have hh_an : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) :=
    fun w hw ↦ hf.1.1.1.analyticAt (isOpen_ball.mem_nhds hw)
  have hg_an : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) :=
    fun w hw ↦ hf.1.1.2.1.analyticAt (isOpen_ball.mem_nhds hw)
  have hH_diff : DifferentiableOn ℂ H (ball (0 : ℂ) 1) :=
    hh_an.deriv.deriv.differentiableOn.add
      ((differentiableOn_const ε).mul hg_an.deriv.deriv.differentiableOn)
  have hd2h_an : AnalyticAt ℂ (deriv (deriv h)) 0 :=
    hh_an.deriv.deriv 0 (mem_ball_self zero_lt_one)
  have hd2g_an : AnalyticAt ℂ (fun z : ℂ ↦ ε * deriv (deriv g) z) 0 :=
    analyticAt_const.mul (hg_an.deriv.deriv 0 (mem_ball_self zero_lt_one))
  have hF_coeff : taylorCoeffZero F (n - 1) =
      (n : ℂ) * ((n : ℂ) - 1) * (taylorCoeffZero h n + ε * taylorCoeffZero g n) := by
    have hconst : iteratedDeriv (n - 1) (fun _ : ℂ ↦ (M : ℂ)) 0 = 0 := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm1
      rw [show n - 1 = k + 1 by omega, iteratedDeriv_succ']
      simp
    have hit_add : iteratedDeriv (n - 1) F 0 =
        iteratedDeriv (n - 1) (fun z : ℂ ↦ z * H z) 0 := by
      have hadd := iteratedDeriv_add (n := n - 1) (x := (0 : ℂ))
        (analyticAt_const (v := (M : ℂ))).contDiffAt
        (analyticAt_id.mul (hd2h_an.add hd2g_an)).contDiffAt
      change iteratedDeriv (n - 1) F 0 =
        iteratedDeriv (n - 1) (fun _ : ℂ ↦ (M : ℂ)) 0 +
          iteratedDeriv (n - 1) (fun z : ℂ ↦ z * H z) 0 at hadd
      rw [hadd, hconst, zero_add]
    have htc_id : taylorCoeffZero F (n - 1) = taylorCoeffZero H (n - 2) := by
      rw [taylorCoeffZero_def, hit_add, ← taylorCoeffZero_def (fun z : ℂ ↦ z * H z) (n - 1)]
      have hn_eq : n - 1 = (n - 2) + 1 := by omega
      rw [hn_eq, taylorCoeffZero_id_mul_succ hH_diff]
    have hit_H : iteratedDeriv (n - 2) H 0 =
        iteratedDeriv (n - 2) (deriv (deriv h)) 0 +
          ε * iteratedDeriv (n - 2) (deriv (deriv g)) 0 := by
      change iteratedDeriv (n - 2)
        (deriv (deriv h) + (fun z : ℂ ↦ ε * deriv (deriv g) z)) 0 = _
      rw [iteratedDeriv_add hd2h_an.contDiffAt hd2g_an.contDiffAt,
        iteratedDeriv_const_mul_field ε (deriv (deriv g))]
    have htc_H : taylorCoeffZero H (n - 2) =
        taylorCoeffZero (deriv (deriv h)) (n - 2) +
          ε * taylorCoeffZero (deriv (deriv g)) (n - 2) := by
      rw [taylorCoeffZero_def, hit_H, add_div, mul_div_assoc,
        ← taylorCoeffZero_def (deriv (deriv h)), ← taylorCoeffZero_def (deriv (deriv g))]
    rw [htc_id, htc_H, taylorCoeffZero_deriv, taylorCoeffZero_deriv,
      taylorCoeffZero_deriv, taylorCoeffZero_deriv]
    have h1 : n - 2 + 1 = n - 1 := by omega
    have h2 : n - 1 + 1 = n := by omega
    have hcast : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
    rw [h1, h2, hcast]
    ring
  rw [hF_coeff, norm_mul, norm_mul, Complex.norm_natCast, hnorm_eq] at hcar_bound
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_nonneg : 0 ≤ (n : ℝ) - 1 := by linarith
  have hn1_cast : ‖(n : ℂ) - 1‖ = (n : ℝ) - 1 := by
    have : (n : ℂ) - 1 = (((n : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg hn1_nonneg]
  rw [hn1_cast] at hcar_bound
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  rw [le_div_iff₀ (mul_pos hn_pos hn1_pos)]
  linarith

/-- **Lemma 2.3(ii)**: For `f = h + \overline{g} ∈ 𝒫⁰_ℋ(M)`
and `n ≥ 2`, `||a_n| - |b_n|| ≤ 2M / (n(n - 1))`. -/
theorem IsClassPM.abs_norm_taylorCoeffZero_sub_le {M : ℝ} {h g : ℂ → ℂ}
    (hf : IsClassPM M h g) {n : ℕ} (hn : 2 ≤ n) :
    |‖taylorCoeffZero h n‖ - ‖taylorCoeffZero g n‖| ≤
      2 * M / ((n : ℝ) * ((n : ℝ) - 1)) := by
  have h1 := hf.norm_taylorCoeffZero_add_le hn
  have h2 : |‖taylorCoeffZero h n‖ - ‖taylorCoeffZero g n‖| ≤
      ‖taylorCoeffZero h n‖ + ‖taylorCoeffZero g n‖ :=
    abs_sub_le_iff.mpr ⟨by linarith [norm_nonneg (taylorCoeffZero g n)],
      by linarith [norm_nonneg (taylorCoeffZero h n)]⟩
  exact h2.trans h1

/-- **Lemma 2.3(iii)**: For `f = h + \overline{g} ∈ 𝒫⁰_ℋ(M)`
and `n ≥ 2`, `|a_n| ≤ 2M / (n(n - 1))`. -/
theorem IsClassPM.norm_taylorCoeffZero_fst_le {M : ℝ} {h g : ℂ → ℂ}
    (hf : IsClassPM M h g) {n : ℕ} (hn : 2 ≤ n) :
    ‖taylorCoeffZero h n‖ ≤ 2 * M / ((n : ℝ) * ((n : ℝ) - 1)) := by
  linarith [hf.norm_taylorCoeffZero_add_le hn, norm_nonneg (taylorCoeffZero g n)]

end CoefficientBoundsPM

/-! ### Sharp Growth Estimates and Boundary Distance (Lemma 2.4) -/

section GrowthAndBoundaryDistPM

/-- **Lemma 2.4 (upper bound)**: For `f = h + \overline{g} ∈ 𝒫⁰_ℋ(M)` and
`z ∈ Metric.ball (0 : ℂ) 1`,
`‖f(z)‖ ≤ ‖z‖ + ∑_{k=0}^∞ (2M / ((k + 2)(k + 1))) ‖z‖^{k+2}`. -/
theorem IsClassPM.norm_harmonicMap_le {M : ℝ} {h g : ℂ → ℂ}
    (hf : IsClassPM M h g) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖harmonicMap h g z‖ ≤
      ‖z‖ + ∑' k : ℕ, 2 * M / (((k : ℝ) + 2) * ((k : ℝ) + 1)) * ‖z‖ ^ (k + 2) := by
  have hM := hf.pos
  have hr0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hr1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hsh := hasSum_taylorCoeffZero_mul_pow hf.1.1.1 hz
  have hsg := hasSum_taylorCoeffZero_mul_pow hf.1.1.2.1 hz
  have hsh_tail := (hasSum_nat_add_iff' 2).mpr hsh
  have hsg_tail := (hasSum_nat_add_iff' 2).mpr hsg
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    hf.1.taylorCoeffZero_fst_zero, hf.1.taylorCoeffZero_fst_one,
    hf.1.taylorCoeffZero_snd_zero, hf.1.taylorCoeffZero_snd_one,
    pow_zero, pow_one, mul_one, zero_mul, sub_zero] at hsh_tail hsg_tail
  have hsum_f : HasSum (fun k : ℕ ↦ taylorCoeffZero h (k + 2) * z ^ (k + 2) +
      starRingEnd ℂ (taylorCoeffZero g (k + 2) * z ^ (k + 2)))
      (harmonicMap h g z - z) := by
    have hsg_conj : HasSum (fun k : ℕ ↦ starRingEnd ℂ (taylorCoeffZero g (k + 2) * z ^ (k + 2)))
        (starRingEnd ℂ (g z)) :=
      (Complex.conjCLE.hasSum).mpr (by convert hsg_tail using 1; exact Complex.conj_conj (g z))
    convert hsh_tail.add hsg_conj using 1
    simp only [harmonicMap_apply]
    ring
  have hmaj : Summable (fun k : ℕ ↦ 2 * M / (((k : ℝ) + 2) * ((k : ℝ) + 1)) * ‖z‖ ^ (k + 2)) := by
    have hs := summable_const_div_mul_pred_mul_pow (by omega : 2 ≤ 2) (2 * M) hr0 hr1
    refine hs.congr fun k ↦ ?_
    push_cast; ring_nf
  have hterm_le : ∀ k : ℕ, ‖taylorCoeffZero h (k + 2) * z ^ (k + 2) +
      starRingEnd ℂ (taylorCoeffZero g (k + 2) * z ^ (k + 2))‖ ≤
      2 * M / (((k : ℝ) + 2) * ((k : ℝ) + 1)) * ‖z‖ ^ (k + 2) := by
    intro k
    have hc := hf.norm_taylorCoeffZero_add_le (by omega : 2 ≤ k + 2)
    push_cast at hc
    have hden : ((k : ℝ) + 2) * ((k : ℝ) + 2 - 1) = ((k : ℝ) + 2) * ((k : ℝ) + 1) := by ring
    rw [hden] at hc
    calc ‖taylorCoeffZero h (k + 2) * z ^ (k + 2) +
            starRingEnd ℂ (taylorCoeffZero g (k + 2) * z ^ (k + 2))‖
        ≤ ‖taylorCoeffZero h (k + 2) * z ^ (k + 2)‖ +
            ‖starRingEnd ℂ (taylorCoeffZero g (k + 2) * z ^ (k + 2))‖ := norm_add_le _ _
      _ = (‖taylorCoeffZero h (k + 2)‖ + ‖taylorCoeffZero g (k + 2)‖) * ‖z‖ ^ (k + 2) := by
            simp [norm_pow]; ring
      _ ≤ 2 * M / (((k : ℝ) + 2) * ((k : ℝ) + 1)) * ‖z‖ ^ (k + 2) := by gcongr
  have hnorm_sub : ‖harmonicMap h g z - z‖ ≤
      ∑' k : ℕ, 2 * M / (((k : ℝ) + 2) * ((k : ℝ) + 1)) * ‖z‖ ^ (k + 2) := by
    rw [← hsum_f.tsum_eq]
    exact norm_tsum_le_tsum_norm (hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le) |>.trans
      (Summable.tsum_le_tsum hterm_le
        (hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le) hmaj)
  calc ‖harmonicMap h g z‖ = ‖z + (harmonicMap h g z - z)‖ := by ring_nf
    _ ≤ ‖z‖ + ‖harmonicMap h g z - z‖ := norm_add_le _ _
    _ ≤ ‖z‖ + ∑' k : ℕ, 2 * M / (((k : ℝ) + 2) * ((k : ℝ) + 1)) * ‖z‖ ^ (k + 2) := by linarith

private lemma IsClassPM.radial_deriv_re_ge {M : ℝ} {h g : ℂ → ℂ}
    (hf : IsClassPM M h g) {z : ℂ} (hz0 : z ≠ 0) (hz : z ∈ ball (0 : ℂ) 1)
    {ε : ℂ} (hε_norm : ‖ε‖ = 1) :
    ContinuousOn (fun t : ℝ ↦ (deriv h ((t : ℂ) * z) + ε * deriv g ((t : ℂ) * z)).re)
        (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        1 - 2 * M * Real.log (1 + ‖z‖ * t) ≤
          (deriv h ((t : ℂ) * z) + ε * deriv g ((t : ℂ) * z)).re := by
  have hM := hf.pos
  set r : ℝ := ‖z‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hz0
  have hr1 : r < 1 := mem_ball_zero_iff.mp hz
  have hF_car := hf.isCaratheodoryOnDisc_transform hε_norm
  have hF0 : ((M : ℂ) + 0 * (deriv (deriv h) 0 + ε * deriv (deriv g) 0)).re = M := by simp
  have hh_an : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) :=
    fun w hw ↦ hf.1.1.1.analyticAt (isOpen_ball.mem_nhds hw)
  have hg_an : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) :=
    fun w hw ↦ hf.1.1.2.1.analyticAt (isOpen_ball.mem_nhds hw)
  let psi : ℝ → ℝ := fun t ↦ (deriv h ((t : ℂ) * z) + ε * deriv g ((t : ℂ) * z)).re
  let aux : ℝ → ℝ := fun t ↦ psi t - (1 - 2 * M * Real.log (1 + r * t))
  have hpsi_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt psi
        (z * deriv (deriv h) ((t : ℂ) * z) + ε * (z * deriv (deriv g) ((t : ℂ) * z))).re t := by
    intro t ht
    have htz_mem : (t : ℂ) * z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      nlinarith [ht.2]
    have hline : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z) z t := by
      simpa using Complex.ofRealCLM.hasDerivAt.mul_const z
    have hdh : HasDerivAt (fun s : ℝ ↦ deriv h ((s : ℂ) * z))
        (z * deriv (deriv h) ((t : ℂ) * z)) t :=
      (((hh_an.deriv.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds htz_mem)).hasDerivAt).scomp (g₁ := deriv h) t hline).congr_deriv
        (smul_eq_mul z _)
    have hdg : HasDerivAt (fun s : ℝ ↦ deriv g ((s : ℂ) * z))
        (z * deriv (deriv g) ((t : ℂ) * z)) t :=
      (((hg_an.deriv.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds htz_mem)).hasDerivAt).scomp (g₁ := deriv g) t hline).congr_deriv
        (smul_eq_mul z _)
    have hsum := hdh.add (hdg.const_mul ε)
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hsum
    refine hre.congr_deriv ?_
    simp only [Complex.reCLM_apply]
  have hpsi_cont : ContinuousOn psi (Icc 0 1) :=
    fun t ht ↦ (hpsi_deriv t ht).continuousAt.continuousWithinAt
  have haux_cont : ContinuousOn aux (Icc 0 1) := by
    refine hpsi_cont.sub (continuousOn_const.sub (continuousOn_const.mul ?_))
    refine Real.continuousOn_log.comp (by fun_prop) fun t ht ↦ ?_
    have : 0 < 1 + r * t := by nlinarith [ht.1]
    exact this.ne'
  have haux_deriv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt aux
        ((z * deriv (deriv h) ((t : ℂ) * z) + ε * (z * deriv (deriv g) ((t : ℂ) * z))).re +
          2 * M * r / (1 + r * t)) t := by
    intro t ht
    have h1rt : 0 < 1 + r * t := by nlinarith [ht.1]
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 + r * s) r t := by
      simpa using (hasDerivAt_id t |>.const_mul r).const_add 1
    have hlog := ((Real.hasDerivAt_log h1rt.ne').comp t hlin).const_mul (2 * M)
    refine ((hpsi_deriv t ⟨ht.1.le, ht.2.le⟩).sub
      ((hasDerivAt_const t (1 : ℝ)).sub hlog)).congr_deriv ?_
    ring
  have haux_mono : MonotoneOn aux (Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) haux_cont
      (fun t ht ↦ (haux_deriv t
        (by simpa [interior_Icc] using ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ ?_)
    rw [interior_Icc] at ht
    rw [(haux_deriv t ht).deriv]
    have htz_mem : (t : ℂ) * z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
      nlinarith [ht.2]
    have hnorm_tz : ‖(t : ℂ) * z‖ = t * r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    have hhar := hF_car.re_zero_mul_one_sub_div_one_add_le_re htz_mem
    rw [hF0, hnorm_tz] at hhar
    have hre_eq : ((M : ℂ) + (t : ℂ) * z *
        (deriv (deriv h) ((t : ℂ) * z) + ε * deriv (deriv g) ((t : ℂ) * z))).re =
        M + t * (z * deriv (deriv h) ((t : ℂ) * z) +
          ε * (z * deriv (deriv g) ((t : ℂ) * z))).re := by
      have halg : (M : ℂ) + (t : ℂ) * z *
          (deriv (deriv h) ((t : ℂ) * z) + ε * deriv (deriv g) ((t : ℂ) * z)) =
          (M : ℂ) + (t : ℂ) * (z * deriv (deriv h) ((t : ℂ) * z) +
            ε * (z * deriv (deriv g) ((t : ℂ) * z))) := by ring
      rw [halg]
      simp
    rw [hre_eq] at hhar
    have h1tr : 0 < 1 + t * r := by nlinarith [ht.1]
    have h1rt : 0 < 1 + r * t := by nlinarith [ht.1]
    have hmul_pos : 0 ≤ t * ((z * deriv (deriv h) ((t : ℂ) * z) +
        ε * (z * deriv (deriv g) ((t : ℂ) * z))).re + 2 * M * r / (1 + r * t)) := by
      have h1 : t * ((z * deriv (deriv h) ((t : ℂ) * z) +
          ε * (z * deriv (deriv g) ((t : ℂ) * z))).re + 2 * M * r / (1 + r * t)) =
          t * (z * deriv (deriv h) ((t : ℂ) * z) +
            ε * (z * deriv (deriv g) ((t : ℂ) * z))).re + 2 * M * (t * r) / (1 + t * r) := by
        field_simp [h1tr.ne', h1rt.ne']
      have h2 : M * ((1 - t * r) / (1 + t * r)) - M = -2 * M * (t * r) / (1 + t * r) := by
        field_simp [h1tr.ne']
        ring
      have h3 : 2 * M * (t * r) / (1 + t * r) = -(-2 * M * (t * r) / (1 + t * r)) := by ring
      linarith
    exact nonneg_of_mul_nonneg_right hmul_pos ht.1
  refine ⟨hpsi_cont, fun t ht ↦ ?_⟩
  have h0 : aux 0 = 0 := by
    simp [aux, psi, hf.1.1.2.2.2.1, hf.1.2]
  have hle := haux_mono ⟨le_rfl, zero_le_one⟩ ⟨ht.1, ht.2⟩ ht.1
  dsimp only [aux] at hle
  linarith

/-- Closed-form lower growth bound for `f = h + \overline{g} ∈ 𝒫⁰_ℋ(M)`:
`‖z‖ + 2M(‖z‖ - (1 + ‖z‖) log(1 + ‖z‖)) ≤ ‖f(z)‖` for `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem IsClassPM.radial_lower_le_norm_harmonicMap {M : ℝ} {h g : ℂ → ℂ}
    (hf : IsClassPM M h g) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖z‖ + 2 * M * (‖z‖ - (1 + ‖z‖) * Real.log (1 + ‖z‖)) ≤ ‖harmonicMap h g z‖ := by
  by_cases hz0 : z = 0
  · subst hz0; simp
  have hM := hf.pos
  set r : ℝ := ‖z‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hz0
  have hr1 : r < 1 := mem_ball_zero_iff.mp hz
  let u : ℂ := starRingEnd ℂ z / (r : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    simp only [u, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    exact div_self hr_pos.ne'
  let ε : ℂ := starRingEnd ℂ (u ^ 2)
  have hε_norm : ‖ε‖ = 1 := by simp [ε, norm_pow, hu_norm]
  have hh_an : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) :=
    fun w hw ↦ hf.1.1.1.analyticAt (isOpen_ball.mem_nhds hw)
  have hg_an : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) :=
    fun w hw ↦ hf.1.1.2.1.analyticAt (isOpen_ball.mem_nhds hw)
  let psi : ℝ → ℝ := fun t ↦ (deriv h ((t : ℂ) * z) + ε * deriv g ((t : ℂ) * z)).re
  obtain ⟨hpsi_cont, hpsi_ge⟩ := hf.radial_deriv_re_ge hz0 hz hε_norm
  let f_rad : ℝ → ℝ := fun t ↦ (u * harmonicMap h g ((t : ℂ) * z)).re
  let g_rad : ℝ → ℝ := fun t ↦ r * t + 2 * M * (r * t - (1 + r * t) * Real.log (1 + r * t))
  have hfrad_deriv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt f_rad (r * psi t) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have htz_mem : (t : ℂ) * z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      nlinarith [ht.2]
    have hline : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z) z t := by
      simpa using Complex.ofRealCLM.hasDerivAt.mul_const z
    have hdh : HasDerivAt (fun s : ℝ ↦ h ((s : ℂ) * z)) (deriv h ((t : ℂ) * z) * z) t :=
      (((hh_an.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds htz_mem)).hasDerivAt).scomp t hline).congr_deriv (mul_comm z _)
    have hdg : HasDerivAt (fun s : ℝ ↦ g ((s : ℂ) * z)) (deriv g ((t : ℂ) * z) * z) t :=
      (((hg_an.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds htz_mem)).hasDerivAt).scomp t hline).congr_deriv (mul_comm z _)
    have hdg_conj : HasDerivAt (fun s : ℝ ↦ starRingEnd ℂ (g ((s : ℂ) * z)))
        (starRingEnd ℂ (deriv g ((t : ℂ) * z) * z)) t :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hdg
    have hprod := (hdh.add hdg_conj).const_mul u
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hprod
    refine hre.congr_deriv ?_
    have huz : u * z = (r : ℂ) := by
      dsimp only [u]
      rw [div_mul_eq_mul_div, Complex.conj_mul']
      field_simp [ofReal_ne_zero.mpr hr_pos.ne']
      dsimp only [r]
    have hu_conj_z : u * starRingEnd ℂ z = (r : ℂ) * starRingEnd ℂ ε := by
      dsimp only [ε, u]
      rw [Complex.conj_conj]
      field_simp [ofReal_ne_zero.mpr hr_pos.ne']
    have hexpr : u * (deriv h ((t : ℂ) * z) * z + starRingEnd ℂ (deriv g ((t : ℂ) * z) * z)) =
        (r : ℂ) * deriv h ((t : ℂ) * z) +
          (r : ℂ) * starRingEnd ℂ (ε * deriv g ((t : ℂ) * z)) := by
      rw [map_mul, map_mul, mul_add]
      calc u * (deriv h ((t : ℂ) * z) * z) +
              u * (starRingEnd ℂ (deriv g ((t : ℂ) * z)) * starRingEnd ℂ z)
          = deriv h ((t : ℂ) * z) * (u * z) +
              starRingEnd ℂ (deriv g ((t : ℂ) * z)) * (u * starRingEnd ℂ z) := by ring
        _ = (r : ℂ) * deriv h ((t : ℂ) * z) +
              (r : ℂ) * (starRingEnd ℂ ε * starRingEnd ℂ (deriv g ((t : ℂ) * z))) := by
            rw [huz, hu_conj_z]; ring
    simp only [Complex.reCLM_apply, hexpr, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.conj_re, psi]
    ring
  have hgrad_deriv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt g_rad (r * (1 - 2 * M * Real.log (1 + r * t))) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have h1rt : 0 < 1 + r * t := by nlinarith [ht.1]
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 + r * s) r t := by
      simpa using (hasDerivAt_id t |>.const_mul r).const_add 1
    have hlog := (Real.hasDerivAt_log h1rt.ne').comp t hlin
    have hprod := hlin.mul hlog
    have htot := ((hasDerivAt_id t |>.const_mul r).add
      (((hasDerivAt_id t |>.const_mul r).sub hprod).const_mul (2 * M)))
    refine htot.congr_deriv ?_
    simp only [Function.comp_apply]
    field_simp [h1rt.ne']
    ring
  have hfrad_int : IntervalIntegrable (fun t : ℝ ↦ r * psi t) volume 0 1 := by
    have hcont : ContinuousOn (fun t : ℝ ↦ r * psi t) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      exact continuousOn_const.mul hpsi_cont
    exact hcont.intervalIntegrable
  have hgrad_int : IntervalIntegrable
      (fun t : ℝ ↦ r * (1 - 2 * M * Real.log (1 + r * t))) volume 0 1 := by
    have hcont : ContinuousOn
        (fun t : ℝ ↦ r * (1 - 2 * M * Real.log (1 + r * t))) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      refine continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul ?_))
      refine Real.continuousOn_log.comp (by fun_prop) fun t ht ↦ ?_
      have : 0 < 1 + r * t := by nlinarith [ht.1]
      exact this.ne'
    exact hcont.intervalIntegrable
  have hftc_f := intervalIntegral.integral_eq_sub_of_hasDerivAt hfrad_deriv hfrad_int
  have hftc_g := intervalIntegral.integral_eq_sub_of_hasDerivAt hgrad_deriv hgrad_int
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hgrad_int hfrad_int
    (fun t ht ↦ mul_le_mul_of_nonneg_left (hpsi_ge t ⟨ht.1.le, ht.2.le⟩) hr_pos.le)
  rw [hftc_f, hftc_g] at hmono
  have hf0 : f_rad 0 = 0 := by
    dsimp only [f_rad]
    rw [Complex.ofReal_zero, zero_mul, hf.1.harmonicMap_zero, mul_zero, Complex.zero_re]
  have hf1 : f_rad 1 = (u * harmonicMap h g z).re := by simp [f_rad]
  have hg0 : g_rad 0 = 0 := by simp [g_rad]
  have hg1 : g_rad 1 = r + 2 * M * (r - (1 + r) * Real.log (1 + r)) := by simp [g_rad]
  rw [hf0, hf1, hg0, hg1, sub_zero, sub_zero] at hmono
  calc r + 2 * M * (r - (1 + r) * Real.log (1 + r))
      ≤ (u * harmonicMap h g z).re := hmono
    _ ≤ ‖u * harmonicMap h g z‖ := Complex.re_le_norm _
    _ = ‖harmonicMap h g z‖ := by rw [norm_mul, hu_norm, one_mul]

/-- **Lemma 2.4 (lower bound)**: For `f = h + \overline{g} ∈ 𝒫⁰_ℋ(M)` and
`z ∈ Metric.ball (0 : ℂ) 1`,
`‖z‖ + 2M ∑_{k=0}^∞ ((-1)^{k+1} / ((k + 2)(k + 1))) ‖z‖^{k+2} ≤ ‖f(z)‖`. -/
theorem IsClassPM.norm_harmonicMap_ge {M : ℝ} {h g : ℂ → ℂ}
    (hf : IsClassPM M h g) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖z‖ + 2 * M * ∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * ‖z‖ ^ (k + 2) /
      (((k + 2 : ℝ)) * ((k + 1 : ℝ))) ≤ ‖harmonicMap h g z‖ := by
  rw [tsum_radial_lower_PM M (norm_nonneg z) (mem_ball_zero_iff.mp hz)]
  exact hf.radial_lower_le_norm_harmonicMap hz

/-- **Radial liminf boundary distance lower bound**: For `f = h + \overline{g} ∈ 𝒫⁰_ℋ(M)`,
`1 + 2M(1 - 2 log 2) ≤ boundaryDistAtZero (harmonicMap h g)`. -/
theorem IsClassPM.boundaryDistAtZero_ge {M : ℝ} {h g : ℂ → ℂ}
    (hf : IsClassPM M h g) :
    1 + 2 * M * (1 - 2 * Real.log 2) ≤ boundaryDistAtZero (harmonicMap h g) := by
  have hM := hf.pos
  refine ge_boundaryDistAtZero_of_harmonicMap_coeff_bound hf.1 (C := 2 * M)
    (fun n hn ↦ ?_)
    (L_fn := fun r ↦ r + 2 * M * (r - (1 + r) * Real.log (1 + r)))
    (fun r hr z hz ↦ ?_) (tendsto_radial_lower_PM M)
  · have hc := hf.norm_taylorCoeffZero_add_le hn
    have hge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hden : (n : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
    exact hc.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
  · have hz_ball : z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hz]; exact hr.2
    have hlow := hf.radial_lower_le_norm_harmonicMap hz_ball
    rwa [mem_sphere_zero_iff_norm.mp hz] at hlow

/-- For `f = h + \overline{g} ∈ 𝒫⁰_ℋ(M)` and `z ∈ ball 0 1`,
`1 - 2M log(1 + ‖z‖) ≤ (deriv h z).re - ‖deriv g z‖`. -/
theorem IsClassPM.real_deriv_fst_sub_norm_deriv_snd_ge {M : ℝ} {h g : ℂ → ℂ}
    (hf : IsClassPM M h g) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 - 2 * M * Real.log (1 + ‖z‖) ≤ (deriv h z).re - ‖deriv g z‖ := by
  by_cases hz0 : z = 0
  · subst hz0
    simp [hf.1.1.2.2.2.1, hf.1.2]
  let ε : ℂ := if deriv g z = 0 then 1 else -(starRingEnd ℂ (deriv g z) / (‖deriv g z‖ : ℂ))
  have hε_norm : ‖ε‖ = 1 := by
    by_cases hg0 : deriv g z = 0
    · simp [ε, hg0]
    · simp [ε, hg0]
  have hε_mul : (ε * deriv g z).re = -‖deriv g z‖ := by
    by_cases hg0 : deriv g z = 0
    · simp [ε, hg0]
    · have hnorm_pos : 0 < ‖deriv g z‖ := norm_pos_iff.mpr hg0
      have hcalc : ε * deriv g z = -((‖deriv g z‖ : ℂ)) := by
        dsimp only [ε]
        simp only [hg0, ↓reduceIte]
        rw [neg_mul, div_mul_eq_mul_div, Complex.conj_mul']
        rw [← Complex.ofReal_pow, sq]
        push_cast
        field_simp [ofReal_ne_zero.mpr hnorm_pos.ne']
      rw [hcalc]
      simp
  have hge := (hf.radial_deriv_re_ge hz0 hz hε_norm).2 1 ⟨zero_le_one, le_rfl⟩
  simp only [Complex.ofReal_one, one_mul, mul_one, Complex.add_re] at hge
  linarith

/-- On the subrange `M ≤ 1 / (2 log 2)`, every `f ∈ 𝒫⁰_ℋ(M)` belongs to the close-to-convex
class `𝒫⁰_ℋ(0)` (`IsCloseToConvexPAlpha 0 h g`). -/
theorem IsClassPM.isCloseToConvexPAlpha_zero {M : ℝ} {h g : ℂ → ℂ}
    (hf : IsClassPM M h g) (hM_le : M ≤ 1 / (2 * Real.log 2)) :
    IsCloseToConvexPAlpha 0 h g := by
  refine ⟨hf.1, fun z hz ↦ ?_⟩
  have hM := hf.pos
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hlog_lt : Real.log (1 + ‖z‖) < Real.log 2 :=
    Real.log_lt_log (by positivity) (by linarith)
  have hbound : 2 * M * Real.log (1 + ‖z‖) < 1 := by
    calc 2 * M * Real.log (1 + ‖z‖)
        < 2 * M * Real.log 2 := mul_lt_mul_of_pos_left hlog_lt (by positivity)
      _ ≤ 2 * (1 / (2 * Real.log 2)) * Real.log 2 := by
          gcongr
      _ = 1 := by
          have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
          field_simp [hlog2.ne']
  linarith [hf.real_deriv_fst_sub_norm_deriv_snd_ge hz]

/-- On the disc `ball 0 (min 1 (exp(1 / (2M)) - 1))`, every `f = h + \overline{g} ∈ 𝒫⁰_ℋ(M)`
is locally sense-preserving (`‖deriv g z‖ < ‖deriv h z‖`). -/
theorem IsClassPM.norm_deriv_snd_lt_norm_deriv_fst {M : ℝ} {h g : ℂ → ℂ}
    (hf : IsClassPM M h g) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) (min 1 (Real.exp (1 / (2 * M)) - 1))) :
    ‖deriv g z‖ < ‖deriv h z‖ := by
  have hM := hf.pos
  have hz_lt := mem_ball_zero_iff.mp hz
  have hz1 : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hz_lt.trans_le (min_le_left _ _))
  have hexp : 1 + ‖z‖ < Real.exp (1 / (2 * M)) := by
    have := hz_lt.trans_le (min_le_right _ _)
    linarith
  have hlog : Real.log (1 + ‖z‖) < 1 / (2 * M) :=
    (Real.log_lt_iff_lt_exp (by positivity)).mpr hexp
  have hprod : 2 * M * Real.log (1 + ‖z‖) < 1 := by
    calc 2 * M * Real.log (1 + ‖z‖)
        < 2 * M * (1 / (2 * M)) := mul_lt_mul_of_pos_left hlog (by positivity)
      _ = 1 := by field_simp [hM.ne']
  have hre := hf.real_deriv_fst_sub_norm_deriv_snd_ge hz1
  exact lt_of_lt_of_le (by linarith) (Complex.re_le_norm (deriv h z))

/-- **Topological boundary distance lower bound**: For all `f = h + \overline{g} ∈ 𝒫⁰_ℋ(M)` and
all `0 < M`, the true Euclidean distance to `frontier (f '' 𝔻)` still satisfies
`1 + 2M(1 - 2 log 2) ≤ topologicalBoundaryDistAtZero (harmonicMap h g)`. -/
theorem IsClassPM.topologicalBoundaryDistAtZero_ge {M : ℝ} {h g : ℂ → ℂ}
    (hf : IsClassPM M h g) :
    1 + 2 * M * (1 - 2 * Real.log 2) ≤ topologicalBoundaryDistAtZero (harmonicMap h g) := by
  have hM := hf.pos
  let f := harmonicMap h g
  have hne_img : (f '' ball (0 : ℂ) 1).Nonempty := ⟨f 0, 0, mem_ball_self zero_lt_one, rfl⟩
  have hbdd_img : Bornology.IsBounded (f '' ball (0 : ℂ) 1) := by
    have hsub : f '' ball (0 : ℂ) 1 ⊆ closedBall (0 : ℂ) (1 + 2 * M) := by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := hw
      rw [mem_closedBall_zero_iff]
      have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      have hnorm_le := hf.norm_harmonicMap_le hz
      have hsum_eq : ‖z‖ + ∑' k : ℕ, 2 * M / (((k : ℝ) + 2) * ((k : ℝ) + 1)) * ‖z‖ ^ (k + 2) =
          ‖z‖ + 2 * M * (‖z‖ + (1 - ‖z‖) * Real.log (1 - ‖z‖)) := by
        have hts := tsum_pow_div_mul_pred_ge_two hz0 hz1
        have heq : (∑' k : ℕ, 2 * M / (((k : ℝ) + 2) * ((k : ℝ) + 1)) * ‖z‖ ^ (k + 2)) =
            (2 * M) * ∑' k : ℕ, ‖z‖ ^ (k + 2) / (((k + 2 : ℝ)) * ((k + 1 : ℝ))) := by
          rw [← tsum_mul_left]; congr 1; ext k; ring
        rw [heq, hts]
      have hlog_le : (1 - ‖z‖) * Real.log (1 - ‖z‖) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (Real.log_nonpos (by linarith) (by linarith))
      nlinarith
    exact isBounded_closedBall.subset hsub
  have hne_fr : (frontier (f '' ball (0 : ℂ) 1)).Nonempty :=
    frontier_nonempty_of_isBounded hne_img hbdd_img
  rw [topologicalBoundaryDistAtZero_def]
  refine (Metric.le_infDist hne_fr).mpr fun w hw ↦ ?_
  rw [dist_comm, Complex.dist_eq, hf.1.harmonicMap_zero, sub_zero]
  obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp hw.1
  choose z hz_ball hfz using hu_mem
  obtain ⟨z₀, hz₀_cb, sub, hsub_mono, hsub_tend⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq fun n ↦ ball_subset_closedBall (hz_ball n)
  let r₀ : ℝ := min 1 (Real.exp (1 / (2 * M)) - 1)
  have hr₀_pos : 0 < r₀ :=
    lt_min zero_lt_one (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity)))
  have hf_cont : ContinuousOn f (ball (0 : ℂ) 1) :=
    hf.1.1.1.continuousOn.add (Complex.continuous_conj.comp_continuousOn hf.1.1.2.1.continuousOn)
  have hr₀_le : r₀ ≤ ‖z₀‖ := by
    by_contra! hlt
    have hz₀_r₀ : z₀ ∈ ball (0 : ℂ) r₀ := mem_ball_zero_iff.mpr hlt
    have hz₀_1 : z₀ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hlt.trans_le (min_le_left _ _))
    have hf_lim : Tendsto (fun k ↦ f (z (sub k))) atTop (𝓝 (f z₀)) :=
      (hf_cont z₀ hz₀_1).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsub_tend
          (Eventually.of_forall fun k ↦ hz_ball (sub k)))
    have hu_lim : Tendsto (fun k ↦ f (z (sub k))) atTop (𝓝 w) := by
      convert hu_tend.comp hsub_mono.tendsto_atTop using 1
      ext k
      exact hfz (sub k)
    have hw_eq : w = f z₀ := tendsto_nhds_unique hu_lim hf_lim
    have hjac := hf.norm_deriv_snd_lt_norm_deriv_fst hz₀_r₀
    have hint := harmonicMap_mem_interior_of_norm_deriv_lt hf.1.1.1 hf.1.1.2.1 hz₀_1 hjac
    exact hw.2 (hw_eq ▸ hint)
  let L_fun : ℝ → ℝ := fun r ↦ r + 2 * M * (r - (1 + r) * Real.log (1 + r))
  have hL_anti : AntitoneOn L_fun (Icc r₀ 1) := by
    have hL_deriv : ∀ r ∈ Icc r₀ 1, HasDerivAt L_fun (1 - 2 * M * Real.log (1 + r)) r := by
      intro r hr
      have h1r : 0 < 1 + r := by linarith [hr.1]
      have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 r := by
        simpa using (hasDerivAt_id r).const_add 1
      have hlog := (Real.hasDerivAt_log h1r.ne').comp r hlin
      have hprod := hlin.mul hlog
      refine ((hasDerivAt_id r).add (((hasDerivAt_id r).sub hprod).const_mul (2 * M))).congr_deriv
        ?_
      simp only [Function.comp_apply]
      field_simp [h1r.ne']
      ring
    refine antitoneOn_of_deriv_nonpos (convex_Icc r₀ 1)
      (fun r hr ↦ (hL_deriv r hr).continuousAt.continuousWithinAt)
      (fun r hr ↦ (hL_deriv r (interior_subset hr)).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ ?_)
    rw [interior_Icc] at hr
    rw [(hL_deriv r ⟨hr.1.le, hr.2.le⟩).deriv]
    have hr₀_lt1 : r₀ < 1 := hr.1.trans hr.2
    have hr₀_eq : r₀ = Real.exp (1 / (2 * M)) - 1 := by
      rcases min_cases 1 (Real.exp (1 / (2 * M)) - 1) with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · dsimp only [r₀] at hr₀_lt1
        exact absurd (hmin ▸ hr₀_lt1) (lt_irrefl 1)
      · exact hmin
    have hexp_le : Real.exp (1 / (2 * M)) ≤ 1 + r := by linarith [hr.1]
    have hlog_ge : 1 / (2 * M) ≤ Real.log (1 + r) :=
      (Real.le_log_iff_exp_le (by linarith [hr.1])).mpr hexp_le
    have hmul_ge : 1 ≤ 2 * M * Real.log (1 + r) := by
      calc (1 : ℝ) = 2 * M * (1 / (2 * M)) := by field_simp [hM.ne']
        _ ≤ 2 * M * Real.log (1 + r) := mul_le_mul_of_nonneg_left hlog_ge (by positivity)
    linarith
  have hz₀_le1 : ‖z₀‖ ≤ 1 := mem_closedBall_zero_iff.mp hz₀_cb
  rcases hz₀_le1.eq_or_lt with hz₀_eq1 | hz₀_lt1
  · have hnorm_tend : Tendsto (fun k ↦ ‖z (sub k)‖) atTop (nhdsWithin 1 (Iio 1)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hz₀_eq1 ▸ hsub_tend.norm) (Eventually.of_forall fun k ↦ ?_)
      exact mem_ball_zero_iff.mp (hz_ball (sub k))
    have hL_tend : Tendsto (fun k ↦ L_fun ‖z (sub k)‖) atTop
        (𝓝 (1 + 2 * M * (1 - 2 * Real.log 2))) :=
      (tendsto_radial_lower_PM M).comp hnorm_tend
    have hnorm_f_tend : Tendsto (fun k ↦ ‖f (z (sub k))‖) atTop (𝓝 ‖w‖) := by
      convert (hu_tend.comp hsub_mono.tendsto_atTop).norm using 1
      ext k
      simp only [Function.comp_apply, hfz (sub k)]
    refine le_of_tendsto_of_tendsto hL_tend hnorm_f_tend (Eventually.of_forall fun k ↦ ?_)
    exact hf.radial_lower_le_norm_harmonicMap (hz_ball (sub k))
  · have hz₀_1 : z₀ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hz₀_lt1
    have hf_lim : Tendsto (fun k ↦ f (z (sub k))) atTop (𝓝 (f z₀)) :=
      (hf_cont z₀ hz₀_1).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsub_tend
          (Eventually.of_forall fun k ↦ hz_ball (sub k)))
    have hu_lim : Tendsto (fun k ↦ f (z (sub k))) atTop (𝓝 w) := by
      convert hu_tend.comp hsub_mono.tendsto_atTop using 1
      ext k
      exact hfz (sub k)
    have hw_eq : w = f z₀ := tendsto_nhds_unique hu_lim hf_lim
    have hL1_le : 1 + 2 * M * (1 - 2 * Real.log 2) ≤ L_fun ‖z₀‖ := by
      have hL1_eq : L_fun 1 = 1 + 2 * M * (1 - 2 * Real.log 2) := by
        simp only [L_fun]
        norm_num
      rw [← hL1_eq]
      exact hL_anti ⟨hr₀_le, hz₀_lt1.le⟩ ⟨min_le_left _ _, le_rfl⟩ hz₀_lt1.le
    exact hL1_le.trans (hw_eq ▸ hf.radial_lower_le_norm_harmonicMap hz₀_1)

end GrowthAndBoundaryDistPM

/-! ### Sharp Refined Bohr–Rogosinski Inequality for $\mathcal{P}^0_{\mathcal{H}}(M)$
(Theorem 2.2) -/

section MainTheoremPM

/-- The radial majorant $G_M(r) = r + 2M(r + (1 - r)\log(1 - r))$ in Theorem 2.2. -/
@[expose] noncomputable def upperBoundPM (M r : ℝ) : ℝ :=
  r + 2 * M * (r + (1 - r) * Real.log (1 - r))

/-- Definitional expansion of `upperBoundPM`. -/
theorem upperBoundPM_def (M r : ℝ) :
    upperBoundPM M r = r + 2 * M * (r + (1 - r) * Real.log (1 - r)) := rfl

/-- Corrected finite-sum coefficient bound $\Phi^N_{M, t}(r)$ accounting for
$(|a_1| + |b_1|)^2 = 1$ at $n = 1$ for $f \in \mathcal{H}_0$. -/
@[expose] noncomputable def correctedPhiPM (M : ℝ) (N t : ℕ) (r : ℝ) : ℝ :=
  if t = 0 then 0
  else (r ^ N / (1 - r)) *
    (1 + 4 * M ^ 2 * ∑ n ∈ Finset.Icc 2 t, 1 / ((n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2))

/-- Definitional expansion of `correctedPhiPM`. -/
theorem correctedPhiPM_def (M : ℝ) (N t : ℕ) (r : ℝ) :
    correctedPhiPM M N t r =
      if t = 0 then 0
      else (r ^ N / (1 - r)) *
        (1 + 4 * M ^ 2 * ∑ n ∈ Finset.Icc 2 t, 1 / ((n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2)) :=
  rfl

/-- Dilogarithmic tail majorant $G_{2, t}(r)$ in Theorem 2.2. -/
@[expose] noncomputable def G2PM (t : ℕ) (r : ℝ) : ℝ :=
  (r ^ 2 + 1) * realDilog (r ^ 2) + 2 * (r ^ 2 - 1) * Real.log (1 - r ^ 2) - 3 * r ^ 2 -
    ∑ n ∈ Finset.Icc 2 t, r ^ (2 * n) / ((n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2)

/-- Definitional expansion of `G2PM`. -/
theorem G2PM_def (t : ℕ) (r : ℝ) :
    G2PM t r =
      (r ^ 2 + 1) * realDilog (r ^ 2) + 2 * (r ^ 2 - 1) * Real.log (1 - r ^ 2) - 3 * r ^ 2 -
        ∑ n ∈ Finset.Icc 2 t, r ^ (2 * n) / ((n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2) :=
  rfl

/-- The determining function $\Phi^{N, m, M}_{2, \mu, \lambda, t}(r)$ in Theorem 2.2,
with the corrected $n = 1$ summand in `correctedPhiPM`. -/
@[expose] noncomputable def phiPM (N m : ℕ) (M μ lam : ℝ) (t : ℕ) (r : ℝ) : ℝ :=
  (upperBoundPM M r) ^ m
    + 2 * M * (r + (1 - r) * Real.log (1 - r) -
        ∑ n ∈ Finset.Icc 2 (N - 1), r ^ n / ((n : ℝ) * ((n : ℝ) - 1)))
    + μ * correctedPhiPM M N t r
    + 4 * M ^ 2 * lam * (1 + r / (1 - r)) * G2PM t r
    - (1 + 2 * M * (1 - 2 * Real.log 2))

/-- Definitional expansion of `phiPM`. -/
theorem phiPM_def (N m : ℕ) (M μ lam : ℝ) (t : ℕ) (r : ℝ) :
    phiPM N m M μ lam t r =
      (upperBoundPM M r) ^ m
        + 2 * M * (r + (1 - r) * Real.log (1 - r) -
            ∑ n ∈ Finset.Icc 2 (N - 1), r ^ n / ((n : ℝ) * ((n : ℝ) - 1)))
        + μ * correctedPhiPM M N t r
        + 4 * M ^ 2 * lam * (1 + r / (1 - r)) * G2PM t r
        - (1 + 2 * M * (1 - 2 * Real.log 2)) :=
  rfl

/-- The unique root $R^{m, N, t}_{2, \mu, \lambda}(M) \in (0, 1)$ of
$\Phi^{N, m, M}_{2, \mu, \lambda, t}(r) = 0$. -/
noncomputable def bohrRadiusPM (N m : ℕ) (M μ lam : ℝ) (t : ℕ) : ℝ :=
  Classical.epsilon fun r : ℝ ↦ r ∈ Ioo (0 : ℝ) 1 ∧ phiPM N m M μ lam t r = 0

/-- Positivity of $1 + 2M(1 - 2\log 2)$ for $M < \frac{1}{2(\log 4 - 1)}$. -/
lemma one_add_two_mul_M_pos {M : ℝ} (hM_upper : M < 1 / (2 * (Real.log 4 - 1))) :
    0 < 1 + 2 * M * (1 - 2 * Real.log 2) := by
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
  have hlog4_gt : 1 < Real.log 4 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hden_pos : 0 < 2 * (Real.log 4 - 1) := by linarith
  rw [lt_div_iff₀ hden_pos] at hM_upper
  have hlin : M * (2 * (Real.log 4 - 1)) = 4 * M * Real.log 2 - 2 * M := by
    rw [hlog4]; ring
  linarith

/-- Series expansion of `upperBoundPM M r` on `[0, 1)`. -/
lemma upperBoundPM_eq_tsum {M r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    upperBoundPM M r =
      r + ∑' k : ℕ, 2 * M / (((k : ℝ) + 2) * ((k : ℝ) + 1)) * r ^ (k + 2) := by
  unfold upperBoundPM
  have ht := tsum_pow_div_mul_pred_ge_two hr0 hr1
  have heq : (∑' k : ℕ, 2 * M / (((k : ℝ) + 2) * ((k : ℝ) + 1)) * r ^ (k + 2)) =
      (2 * M) * ∑' k : ℕ, r ^ (k + 2) / (((k + 2 : ℝ)) * ((k + 1 : ℝ))) := by
    rw [← tsum_mul_left]; congr 1; ext k; ring
  rw [heq, ht]

/-- Series expansion of the tail `2M(r + (1 - r) log(1 - r) - ∑_{n=2}^{N-1} r^n / (n(n - 1)))`
on `[0, 1)`. -/
lemma tailPM_eq_tsum {N : ℕ} (hN : 2 ≤ N) {M r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    2 * M * (r + (1 - r) * Real.log (1 - r) -
        ∑ n ∈ Finset.Icc 2 (N - 1), r ^ n / ((n : ℝ) * ((n : ℝ) - 1))) =
      ∑' k : ℕ, 2 * M / (((k : ℝ) + (N : ℝ)) * ((k : ℝ) + (N : ℝ) - 1)) * r ^ (k + N) := by
  have ht := tsum_pow_div_mul_pred_tail hN hr0 hr1
  have heq : (∑' k : ℕ, 2 * M / (((k : ℝ) + (N : ℝ)) * ((k : ℝ) + (N : ℝ) - 1)) * r ^ (k + N)) =
      (2 * M) * ∑' k : ℕ, r ^ (k + N) / (((k + N : ℝ)) * ((k + N : ℝ) - 1)) := by
    rw [← tsum_mul_left]; congr 1; ext k; ring
  rw [heq, ht]

/-- Closed-form series representation of `G2PM t r` on `[0, 1)`. -/
lemma G2PM_eq_tsum {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℕ) :
    G2PM t r =
      ∑' k : ℕ, r ^ (2 * (k + max 2 (t + 1))) /
        (((k : ℝ) + (max 2 (t + 1) : ℕ)) ^ 2 * (((k : ℝ) + (max 2 (t + 1) : ℕ)) - 1) ^ 2) := by
  unfold G2PM
  by_cases ht : t = 0
  · subst ht
    have hemp : Finset.Icc 2 0 = ∅ := by decide
    have hmax0 : max 2 (0 + 1) = 2 := by decide
    rw [hemp, hmax0, Finset.sum_empty, sub_zero, ← tsum_pow_sq_div_mul_pred_sq_ge_two hr0 hr1]
    congr 1; ext k; push_cast; ring_nf
  · have ht1 : 1 ≤ t := by omega
    have hmax : max 2 (t + 1) = t + 1 := by omega
    rw [hmax, ← tsum_pow_sq_div_mul_pred_sq_tail ht1 hr0 hr1]
    congr 1; ext k; push_cast; ring_nf

/-- Pointwise domination `S^f_{μ, λ, m, N}(z, r) - d_0 ≤ phiPM N m M μ lam t r` for
`f = h + \overline{g} ∈ 𝒫⁰_ℋ(M)` on `|z| = r ∈ [0, 1)` with `3 ≤ N`, `t = (N - 1) / 2`. -/
theorem IsClassPM.refinedBohrRogosinskiSum_sub_le_phiPM
    {M μ lam : ℝ} (hμ : 0 ≤ μ) (hlam : 0 ≤ lam)
    {m N : ℕ} (hN : 3 ≤ N) {h g : ℂ → ℂ} (hf : IsClassPM M h g)
    {z : ℂ} {r : ℝ} (hz : z ∈ sphere (0 : ℂ) r) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    refinedBohrRogosinskiSum h g μ lam m N z r -
      (1 + 2 * M * (1 - 2 * Real.log 2)) ≤
        phiPM N m M μ lam ((N - 1) / 2) r := by
  have hM := hf.pos
  set t : ℕ := (N - 1) / 2
  have ht1 : 1 ≤ t := by omega
  have hmax : max 2 (t + 1) = t + 1 := by omega
  have hz_ball : z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hz]; exact hr1
  have hfz_up : ‖harmonicMap h g z‖ ≤ upperBoundPM M r := by
    have h1 := hf.norm_harmonicMap_le hz_ball
    rw [mem_sphere_zero_iff_norm.mp hz] at h1
    rwa [upperBoundPM_eq_tsum hr0 hr1]
  have hfz_pow : ‖harmonicMap h g z‖ ^ m ≤ (upperBoundPM M r) ^ m :=
    pow_le_pow_left₀ (norm_nonneg _) hfz_up m
  have hsh := summable_norm_taylorCoeffZero_mul_pow_of_nonneg hf.1.1.1 hr0 hr1
  have hsg := summable_norm_taylorCoeffZero_mul_pow_of_nonneg hf.1.1.2.1 hr0 hr1
  have htail1 :
      ∑' k : ℕ, (‖taylorCoeffZero h (k + N)‖ + ‖taylorCoeffZero g (k + N)‖) * r ^ (k + N) ≤
        2 * M * (r + (1 - r) * Real.log (1 - r) -
          ∑ n ∈ Finset.Icc 2 (N - 1), r ^ n / ((n : ℝ) * ((n : ℝ) - 1))) := by
    rw [tailPM_eq_tsum (by omega : 2 ≤ N) hr0 hr1]
    have hs_lhs : Summable (fun k : ℕ ↦
        (‖taylorCoeffZero h (k + N)‖ + ‖taylorCoeffZero g (k + N)‖) * r ^ (k + N)) := by
      refine ((summable_nat_add_iff N).mpr (hsh.add hsg)).congr fun k ↦ ?_
      ring
    refine Summable.tsum_le_tsum (fun k ↦ ?_) hs_lhs
      (summable_const_div_mul_pred_mul_pow (by omega : 2 ≤ N) (2 * M) hr0 hr1)
    have hc := hf.norm_taylorCoeffZero_add_le (by omega : 2 ≤ k + N)
    push_cast at hc
    gcongr
  have hfin_sq : ∑ n ∈ Finset.Icc 1 t,
      (‖taylorCoeffZero h n‖ + ‖taylorCoeffZero g n‖) ^ 2 ≤
      1 + 4 * M ^ 2 * ∑ n ∈ Finset.Icc 2 t, 1 / ((n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2) := by
    have hsplit := Finset.add_sum_erase (Finset.Icc 1 t)
      (fun n ↦ (‖taylorCoeffZero h n‖ + ‖taylorCoeffZero g n‖) ^ 2)
      (Finset.mem_Icc.mpr ⟨le_rfl, ht1⟩)
    have herase : (Finset.Icc 1 t).erase 1 = Finset.Icc 2 t := by
      ext n; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
    rw [herase] at hsplit
    have hn1 : (‖taylorCoeffZero h 1‖ + ‖taylorCoeffZero g 1‖) ^ 2 = 1 := by
      simp [hf.1.taylorCoeffZero_fst_one, hf.1.taylorCoeffZero_snd_one]
    have hrest : ∑ n ∈ Finset.Icc 2 t,
        (‖taylorCoeffZero h n‖ + ‖taylorCoeffZero g n‖) ^ 2 ≤
        4 * M ^ 2 * ∑ n ∈ Finset.Icc 2 t, 1 / ((n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
      have hc := hf.norm_taylorCoeffZero_add_le hn2
      calc (‖taylorCoeffZero h n‖ + ‖taylorCoeffZero g n‖) ^ 2
          ≤ (2 * M / ((n : ℝ) * ((n : ℝ) - 1))) ^ 2 := by gcongr
        _ = 4 * M ^ 2 * (1 / ((n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2)) := by
          field_simp; ring
    linarith
  have hmu_term :
      μ * (if t = 0 then (0 : ℝ) else 1) *
        (∑ n ∈ Finset.Icc 1 t, (‖taylorCoeffZero h n‖ + ‖taylorCoeffZero g n‖) ^ 2) *
          (r ^ N / (1 - r)) ≤
      μ * correctedPhiPM M N t r := by
    have ht_ne : t ≠ 0 := by omega
    simp only [correctedPhiPM, ht_ne, ↓reduceIte, mul_one]
    have hrN_nonneg : 0 ≤ r ^ N / (1 - r) := div_nonneg (pow_nonneg hr0 N) (by linarith)
    calc μ * (∑ n ∈ Finset.Icc 1 t, (‖taylorCoeffZero h n‖ + ‖taylorCoeffZero g n‖) ^ 2) *
            (r ^ N / (1 - r))
        = μ * ((r ^ N / (1 - r)) *
            ∑ n ∈ Finset.Icc 1 t, (‖taylorCoeffZero h n‖ + ‖taylorCoeffZero g n‖) ^ 2) := by ring
      _ ≤ μ * ((r ^ N / (1 - r)) *
            (1 + 4 * M ^ 2 * ∑ n ∈ Finset.Icc 2 t, 1 / ((n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2))) := by
          gcongr
  have hlam_maj : Summable (fun k : ℕ ↦
      r ^ (2 * (k + (t + 1))) /
        (((k : ℝ) + (t + 1 : ℕ)) ^ 2 * (((k : ℝ) + (t + 1 : ℕ)) - 1) ^ 2)) := by
    have hs := (summable_nat_add_iff ((t + 1) - 2)).mpr
      (summable_pow_sq_div_mul_pred_sq_ge_two hr0 hr1)
    refine hs.congr fun k ↦ ?_
    have hk_eq : k + (t + 1 - 2) + 2 = k + (t + 1) := by omega
    have hk_r : ((k + (t + 1 - 2) : ℕ) : ℝ) = (k : ℝ) + ((t + 1 : ℕ) : ℝ) - 2 := by
      have : ((k + (t + 1 - 2) : ℕ) : ℝ) + 2 = (k : ℝ) + ((t + 1 : ℕ) : ℝ) := by
        exact_mod_cast hk_eq
      linarith
    rw [hk_eq, hk_r]
    ring
  have hlam_sum : ∑' k : ℕ, (‖taylorCoeffZero h (k + t + 1)‖ +
        ‖taylorCoeffZero g (k + t + 1)‖) ^ 2 * r ^ (2 * (k + t + 1)) ≤
      4 * M ^ 2 * G2PM t r := by
    rw [G2PM_eq_tsum hr0 hr1 t, hmax, ← tsum_mul_left]
    have hterm_lam : ∀ k : ℕ,
        (‖taylorCoeffZero h (k + t + 1)‖ + ‖taylorCoeffZero g (k + t + 1)‖) ^ 2 *
          r ^ (2 * (k + t + 1)) ≤
        4 * M ^ 2 * (r ^ (2 * (k + (t + 1))) /
          (((k : ℝ) + (t + 1 : ℕ)) ^ 2 * (((k : ℝ) + (t + 1 : ℕ)) - 1) ^ 2)) := by
      intro k
      have hc := hf.norm_taylorCoeffZero_add_le (by omega : 2 ≤ k + t + 1)
      push_cast at hc ⊢
      have hidx : k + t + 1 = k + (t + 1) := by omega
      rw [hidx]
      calc (‖taylorCoeffZero h (k + t + 1)‖ + ‖taylorCoeffZero g (k + t + 1)‖) ^ 2 *
              r ^ (2 * (k + (t + 1)))
          ≤ (2 * M / (((k : ℝ) + (t : ℝ) + 1) * ((k : ℝ) + (t : ℝ) + 1 - 1))) ^ 2 *
              r ^ (2 * (k + (t + 1))) := by gcongr
        _ = 4 * M ^ 2 * (r ^ (2 * (k + (t + 1))) /
              (((k : ℝ) + ((t : ℝ) + 1)) ^ 2 * (((k : ℝ) + ((t : ℝ) + 1)) - 1) ^ 2)) := by
            field_simp; ring
    have hs_lhs : Summable (fun k : ℕ ↦ (‖taylorCoeffZero h (k + t + 1)‖ +
        ‖taylorCoeffZero g (k + t + 1)‖) ^ 2 * r ^ (2 * (k + t + 1))) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm_lam
        (hlam_maj.mul_left (4 * M ^ 2))
    exact Summable.tsum_le_tsum hterm_lam hs_lhs (hlam_maj.mul_left (4 * M ^ 2))
  have hlam_term :
      lam * (1 + r / (1 - r)) *
        (∑' k : ℕ, (‖taylorCoeffZero h (k + t + 1)‖ +
          ‖taylorCoeffZero g (k + t + 1)‖) ^ 2 * r ^ (2 * (k + t + 1))) ≤
      4 * M ^ 2 * lam * (1 + r / (1 - r)) * G2PM t r := by
    have hfac : 0 ≤ lam * (1 + r / (1 - r)) :=
      mul_nonneg hlam (add_nonneg zero_le_one (div_nonneg hr0 (by linarith)))
    calc lam * (1 + r / (1 - r)) *
            (∑' k : ℕ, (‖taylorCoeffZero h (k + t + 1)‖ +
              ‖taylorCoeffZero g (k + t + 1)‖) ^ 2 * r ^ (2 * (k + t + 1)))
        ≤ lam * (1 + r / (1 - r)) * (4 * M ^ 2 * G2PM t r) :=
          mul_le_mul_of_nonneg_left hlam_sum hfac
      _ = 4 * M ^ 2 * lam * (1 + r / (1 - r)) * G2PM t r := by ring
  rw [refinedBohrRogosinskiSum_def, phiPM]
  dsimp only
  linarith

/-- Continuity of `phiPM N m M μ lam t` on `[0, 1)`. -/
lemma continuousOn_phiPM (N m : ℕ) (M μ lam : ℝ) (t : ℕ) :
    ContinuousOn (phiPM N m M μ lam t) (Ico 0 1) := by
  unfold phiPM upperBoundPM correctedPhiPM G2PM
  have h1r : ∀ r ∈ Ico (0 : ℝ) 1, 1 - r ≠ 0 := fun r hr ↦ by linarith [hr.2]
  have hlog : ContinuousOn (fun r : ℝ ↦ Real.log (1 - r)) (Ico 0 1) :=
    Real.continuousOn_log.comp (continuous_const.sub continuous_id).continuousOn
      fun r hr ↦ ne_of_gt (by linarith [hr.2])
  have hlog2 : ContinuousOn (fun r : ℝ ↦ Real.log (1 - r ^ 2)) (Ico 0 1) :=
    Real.continuousOn_log.comp (continuous_const.sub (continuous_pow 2)).continuousOn
      fun r hr ↦ ne_of_gt (by nlinarith [hr.1, hr.2])
  have hdilog : ContinuousOn (fun r : ℝ ↦ realDilog (r ^ 2)) (Ico 0 1) :=
    continuousOn_realDilog_Icc.comp (continuous_pow 2).continuousOn
      fun r hr ↦ ⟨by nlinarith [hr.1], by nlinarith [hr.1, hr.2]⟩
  have hG : ContinuousOn (fun r : ℝ ↦ r + 2 * M * (r + (1 - r) * Real.log (1 - r))) (Ico 0 1) :=
    continuousOn_id.add (continuousOn_const.mul (continuousOn_id.add
      ((continuous_const.sub continuous_id).continuousOn.mul hlog)))
  have hsum1 : ContinuousOn
      (fun r : ℝ ↦ ∑ n ∈ Finset.Icc 2 (N - 1), r ^ n / ((n : ℝ) * ((n : ℝ) - 1))) (Ico 0 1) := by
    refine Finset.induction_on (Finset.Icc 2 (N - 1)) ?_ ?_
    · simpa using continuousOn_const
    · intro a s _ ih
      simp only [Finset.sum_insert ‹a ∉ s›]
      exact ((continuous_pow a).continuousOn.div_const _).add ih
  have hPhi : ContinuousOn
      (fun r : ℝ ↦ if t = 0 then (0 : ℝ)
        else (r ^ N / (1 - r)) *
          (1 + 4 * M ^ 2 * ∑ n ∈ Finset.Icc 2 t, 1 / ((n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2)))
      (Ico 0 1) := by
    by_cases ht : t = 0
    · simp [ht, continuousOn_const]
    · simp only [ht, ↓reduceIte]
      exact ((continuous_pow N).continuousOn.div (continuous_const.sub continuous_id).continuousOn
        h1r).mul continuousOn_const
  have hsum2 : ContinuousOn
      (fun r : ℝ ↦ ∑ n ∈ Finset.Icc 2 t, r ^ (2 * n) / ((n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2))
      (Ico 0 1) := by
    refine Finset.induction_on (Finset.Icc 2 t) ?_ ?_
    · simpa using continuousOn_const
    · intro a s _ ih
      simp only [Finset.sum_insert ‹a ∉ s›]
      exact ((continuous_pow (2 * a)).continuousOn.div_const _).add ih
  have hG2 : ContinuousOn
      (fun r : ℝ ↦ (r ^ 2 + 1) * realDilog (r ^ 2) +
        2 * (r ^ 2 - 1) * Real.log (1 - r ^ 2) - 3 * r ^ 2 -
          ∑ n ∈ Finset.Icc 2 t, r ^ (2 * n) / ((n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2))
      (Ico 0 1) :=
    ((((continuous_pow 2).continuousOn.add continuousOn_const).mul hdilog).add
      ((continuousOn_const.mul ((continuous_pow 2).continuousOn.sub continuousOn_const)).mul
        hlog2)).sub (continuousOn_const.mul (continuous_pow 2).continuousOn) |>.sub hsum2
  exact (((hG.pow m).add (continuousOn_const.mul
    ((continuousOn_id.add ((continuous_const.sub continuous_id).continuousOn.mul hlog)).sub
      hsum1))).add (continuousOn_const.mul hPhi)).add
    ((continuousOn_const.mul (continuousOn_const.add
      (continuousOn_id.div (continuous_const.sub continuous_id).continuousOn h1r))).mul hG2)
    |>.sub continuousOn_const

/-- Strict monotonicity of `phiPM N m M μ lam t` on `[0, 1)` for `0 < M`, `0 ≤ μ`, `0 ≤ lam`,
`1 ≤ m`, `2 ≤ N`. -/
lemma strictMonoOn_phiPM {N m : ℕ} (hN : 2 ≤ N) (hm : 1 ≤ m)
    {M μ lam : ℝ} (hM : 0 < M) (hμ : 0 ≤ μ) (hlam : 0 ≤ lam) (t : ℕ) :
    StrictMonoOn (phiPM N m M μ lam t) (Ico 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hM0 : 0 ≤ M := hM.le
  have hr₁0 : 0 ≤ r₁ := hr₁.1
  have hr₂0 : 0 ≤ r₂ := hr₂.1
  have hG_nonneg : 0 ≤ upperBoundPM M r₁ := by
    rw [upperBoundPM_eq_tsum hr₁0 hr₁.2]
    exact add_nonneg hr₁0 (tsum_nonneg fun _ ↦ by positivity)
  have hG_lt : upperBoundPM M r₁ < upperBoundPM M r₂ := by
    rw [upperBoundPM_eq_tsum hr₁0 hr₁.2, upperBoundPM_eq_tsum hr₂0 hr₂.2]
    have hs1 : Summable (fun k : ℕ ↦ 2 * M / (((k : ℝ) + 2) * ((k : ℝ) + 1)) * r₁ ^ (k + 2)) :=
      (summable_const_div_mul_pred_mul_pow (by omega : 2 ≤ 2) (2 * M) hr₁0 hr₁.2).congr
        fun k ↦ by push_cast; ring_nf
    have hs2 : Summable (fun k : ℕ ↦ 2 * M / (((k : ℝ) + 2) * ((k : ℝ) + 1)) * r₂ ^ (k + 2)) :=
      (summable_const_div_mul_pred_mul_pow (by omega : 2 ≤ 2) (2 * M) hr₂0 hr₂.2).congr
        fun k ↦ by push_cast; ring_nf
    have hts := Summable.tsum_le_tsum (fun k ↦ by gcongr) hs1 hs2
    linarith
  have hGm_lt : (upperBoundPM M r₁) ^ m < (upperBoundPM M r₂) ^ m :=
    pow_lt_pow_left₀ hG_lt hG_nonneg (by omega : m ≠ 0)
  have htail_le :
      2 * M * (r₁ + (1 - r₁) * Real.log (1 - r₁) -
        ∑ n ∈ Finset.Icc 2 (N - 1), r₁ ^ n / ((n : ℝ) * ((n : ℝ) - 1))) ≤
      2 * M * (r₂ + (1 - r₂) * Real.log (1 - r₂) -
        ∑ n ∈ Finset.Icc 2 (N - 1), r₂ ^ n / ((n : ℝ) * ((n : ℝ) - 1))) := by
    rw [tailPM_eq_tsum hN hr₁0 hr₁.2, tailPM_eq_tsum hN hr₂0 hr₂.2]
    refine Summable.tsum_le_tsum (fun k ↦ ?_)
      (summable_const_div_mul_pred_mul_pow hN (2 * M) hr₁0 hr₁.2)
      (summable_const_div_mul_pred_mul_pow hN (2 * M) hr₂0 hr₂.2)
    have hkN : (2 : ℝ) ≤ (k : ℝ) + (N : ℝ) := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hcoeff_nonneg : 0 ≤ 2 * M / (((k : ℝ) + (N : ℝ)) * ((k : ℝ) + (N : ℝ) - 1)) :=
      div_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
    gcongr
  have hPhi_le : μ * correctedPhiPM M N t r₁ ≤ μ * correctedPhiPM M N t r₂ := by
    refine mul_le_mul_of_nonneg_left ?_ hμ
    unfold correctedPhiPM
    split_ifs with ht
    · exact le_rfl
    · have hbr : 0 ≤ 1 + 4 * M ^ 2 *
          ∑ n ∈ Finset.Icc 2 t, 1 / ((n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2) := by positivity
      have hrat : r₁ ^ N / (1 - r₁) ≤ r₂ ^ N / (1 - r₂) :=
        div_le_div₀ (pow_nonneg hr₂0 N) (pow_le_pow_left₀ hr₁0 hlt.le N)
          (by linarith [hr₂.2]) (by linarith)
      exact mul_le_mul_of_nonneg_right hrat hbr
  have hG2_le : 4 * M ^ 2 * lam * (1 + r₁ / (1 - r₁)) * G2PM t r₁ ≤
      4 * M ^ 2 * lam * (1 + r₂ / (1 - r₂)) * G2PM t r₂ := by
    rw [G2PM_eq_tsum hr₁0 hr₁.2 t, G2PM_eq_tsum hr₂0 hr₂.2 t]
    set s : ℕ := max 2 (t + 1)
    have hs_ge2 : 2 ≤ s := le_max_left 2 (t + 1)
    have hfac1 : 0 ≤ 4 * M ^ 2 * lam * (1 + r₁ / (1 - r₁)) :=
      mul_nonneg (by positivity) (add_nonneg zero_le_one (div_nonneg hr₁0 (by linarith [hr₁.2])))
    have hfac_le : 4 * M ^ 2 * lam * (1 + r₁ / (1 - r₁)) ≤
        4 * M ^ 2 * lam * (1 + r₂ / (1 - r₂)) := by
      have h1r₂ : 0 < 1 - r₂ := by linarith [hr₂.2]
      gcongr
    have hs1 : Summable (fun k : ℕ ↦
        r₁ ^ (2 * (k + s)) / (((k : ℝ) + (s : ℕ)) ^ 2 * (((k : ℝ) + (s : ℕ)) - 1) ^ 2)) := by
      have hs := (summable_nat_add_iff (s - 2)).mpr
        (summable_pow_sq_div_mul_pred_sq_ge_two hr₁0 hr₁.2)
      refine hs.congr fun k ↦ ?_
      have hk_eq : k + (s - 2) + 2 = k + s := by omega
      have hk_r : ((k + (s - 2) : ℕ) : ℝ) = (k : ℝ) + (s : ℝ) - 2 := by
        have : ((k + (s - 2) : ℕ) : ℝ) + 2 = (k : ℝ) + (s : ℝ) := by exact_mod_cast hk_eq
        linarith
      rw [hk_eq, hk_r]
      ring
    have hs2 : Summable (fun k : ℕ ↦
        r₂ ^ (2 * (k + s)) / (((k : ℝ) + (s : ℕ)) ^ 2 * (((k : ℝ) + (s : ℕ)) - 1) ^ 2)) := by
      have hs := (summable_nat_add_iff (s - 2)).mpr
        (summable_pow_sq_div_mul_pred_sq_ge_two hr₂0 hr₂.2)
      refine hs.congr fun k ↦ ?_
      have hk_eq : k + (s - 2) + 2 = k + s := by omega
      have hk_r : ((k + (s - 2) : ℕ) : ℝ) = (k : ℝ) + (s : ℝ) - 2 := by
        have : ((k + (s - 2) : ℕ) : ℝ) + 2 = (k : ℝ) + (s : ℝ) := by exact_mod_cast hk_eq
        linarith
      rw [hk_eq, hk_r]
      ring
    have hsum_le := Summable.tsum_le_tsum (fun k ↦ by gcongr) hs1 hs2
    have hts1_nonneg : 0 ≤ ∑' k : ℕ,
        r₁ ^ (2 * (k + s)) / (((k : ℝ) + (s : ℕ)) ^ 2 * (((k : ℝ) + (s : ℕ)) - 1) ^ 2) :=
      tsum_nonneg fun _ ↦ by positivity
    exact mul_le_mul hfac_le hsum_le hts1_nonneg (hfac1.trans hfac_le)
  unfold phiPM
  linarith

/-- Value of `phiPM N m M μ lam t` at `r = 0` is strictly negative for `1 ≤ m`, `1 ≤ N`,
`M < 1 / (2 * (Real.log 4 - 1))`. -/
lemma phiPM_zero_neg {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    {M μ lam : ℝ} (hM_upper : M < 1 / (2 * (Real.log 4 - 1))) (t : ℕ) :
    phiPM N m M μ lam t 0 < 0 := by
  have hm_ne : m ≠ 0 := by omega
  have hN_ne : N ≠ 0 := by omega
  have hpos := one_add_two_mul_M_pos hM_upper
  have hs1 : ∑ n ∈ Finset.Icc 2 (N - 1), (0 : ℝ) ^ n / ((n : ℝ) * ((n : ℝ) - 1)) = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by
      have : n ≠ 0 := by linarith [(Finset.mem_Icc.mp hn).1]
      simp [this]
  have hs2 : ∑ n ∈ Finset.Icc 2 t, (0 : ℝ) ^ (2 * n) / ((n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2) = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by
      have : 2 * n ≠ 0 := by linarith [(Finset.mem_Icc.mp hn).1]
      simp [this]
  simp [phiPM, upperBoundPM, correctedPhiPM, G2PM, hm_ne, hN_ne, hs1, hs2]
  linarith

/-- Existence of `r₁ ∈ (0, 1)` where `phiPM N m M μ lam t r₁ > 0` for `0 < M`, `0 ≤ μ`, `0 ≤ lam`,
`1 ≤ m`, `2 ≤ N`. -/
lemma exists_pos_phiPM {N m : ℕ} (hN : 2 ≤ N) (hm : 1 ≤ m) {M μ lam : ℝ}
    (hM : 0 < M) (hμ : 0 ≤ μ) (hlam : 0 ≤ lam) (t : ℕ) :
    ∃ r₁ ∈ Ioo (0 : ℝ) 1, 0 < phiPM N m M μ lam t r₁ := by
  have hM0 : 0 ≤ M := hM.le
  have hquad_le : ∀ r ∈ Ioo (0 : ℝ) 1, r + M * r ^ 2 ≤ upperBoundPM M r := by
    intro r hr
    have hr0 : 0 ≤ r := hr.1.le
    have hlog := tsum_pow_div_mul_pred_ge_two hr0 hr.2
    have hsum := summable_pow_div_mul_pred_ge_two hr0 hr.2
    have h0_le : r ^ 2 / 2 ≤
        ∑' k : ℕ, r ^ (k + 2) / (((k + 2 : ℝ)) * ((k + 1 : ℝ))) := by
      have hterm := hsum.le_tsum 0 fun k _ ↦ by positivity
      simpa [div_eq_mul_inv] using hterm
    unfold upperBoundPM
    nlinarith
  have hlim_gt : 1 + 2 * M * (1 - 2 * Real.log 2) < (1 + M) ^ m := by
    have hpow : 1 + M ≤ (1 + M) ^ m := by
      simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 1 + M) hm
    have h16 : Real.exp 1 < (2 : ℝ) ^ 4 := by
      have := Real.exp_one_lt_d9
      norm_num at *
      linarith
    have hlog16 : 1 < 4 * Real.log 2 := by
      have hlt := Real.log_lt_log (Real.exp_pos 1) h16
      rw [Real.log_exp, Real.log_pow] at hlt
      push_cast at hlt
      linarith
    nlinarith
  have hquad_tend : Tendsto (fun r : ℝ ↦ (r + M * r ^ 2) ^ m)
      (nhdsWithin 1 (Iio 1)) (𝓝 ((1 + M) ^ m)) := by
    have hcont : ContinuousAt (fun r : ℝ ↦ (r + M * r ^ 2) ^ m) 1 := by fun_prop
    convert hcont.tendsto.mono_left nhdsWithin_le_nhds using 2
    ring
  have hev_gt : ∀ᶠ r in nhdsWithin (1 : ℝ) (Iio 1),
      1 + 2 * M * (1 - 2 * Real.log 2) < (r + M * r ^ 2) ^ m :=
    (tendsto_order.mp hquad_tend).1 _ hlim_gt
  obtain ⟨r₁, hr₁_Ioo, hr₁_gt⟩ :=
    (Filter.Eventually.and (Ioo_mem_nhdsLT zero_lt_one) hev_gt).exists
  have hr₁_0 : 0 ≤ r₁ := hr₁_Ioo.1.le
  have hr₁_up : 1 + 2 * M * (1 - 2 * Real.log 2) < (upperBoundPM M r₁) ^ m := by
    have hq0 : 0 ≤ r₁ + M * r₁ ^ 2 := by positivity
    exact hr₁_gt.trans_le (pow_le_pow_left₀ hq0 (hquad_le r₁ hr₁_Ioo) m)
  have h4M2lam : 0 ≤ 4 * M ^ 2 * lam := by positivity
  have htail_nonneg : 0 ≤ 2 * M * (r₁ + (1 - r₁) * Real.log (1 - r₁) -
      ∑ n ∈ Finset.Icc 2 (N - 1), r₁ ^ n / ((n : ℝ) * ((n : ℝ) - 1))) := by
    rw [tailPM_eq_tsum hN hr₁_0 hr₁_Ioo.2]
    refine tsum_nonneg fun k ↦ ?_
    have hkN : (2 : ℝ) ≤ (k : ℝ) + (N : ℝ) := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hkN1 : (0 : ℝ) ≤ (k : ℝ) + (N : ℝ) - 1 := by linarith
    have hkN0 : (0 : ℝ) ≤ (k : ℝ) + (N : ℝ) := by linarith
    exact mul_nonneg (div_nonneg (by linarith : 0 ≤ 2 * M) (mul_nonneg hkN0 hkN1))
      (pow_nonneg hr₁_0 _)
  have hPhi_nonneg : 0 ≤ μ * correctedPhiPM M N t r₁ := by
    refine mul_nonneg hμ ?_
    unfold correctedPhiPM
    split_ifs
    · exact le_rfl
    · have hbr : 0 ≤ 1 + 4 * M ^ 2 *
          ∑ n ∈ Finset.Icc 2 t, 1 / ((n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2) := by positivity
      exact mul_nonneg (div_nonneg (pow_nonneg hr₁_0 N) (by linarith [hr₁_Ioo.2])) hbr
  have hG2_nonneg : 0 ≤ 4 * M ^ 2 * lam * (1 + r₁ / (1 - r₁)) * G2PM t r₁ := by
    rw [G2PM_eq_tsum hr₁_0 hr₁_Ioo.2 t]
    exact mul_nonneg (mul_nonneg (by positivity)
      (add_nonneg zero_le_one (div_nonneg hr₁_0 (by linarith [hr₁_Ioo.2]))))
      (tsum_nonneg fun _ ↦ by positivity)
  refine ⟨r₁, hr₁_Ioo, ?_⟩
  unfold phiPM
  linarith

/-- Existence and uniqueness of `bohrRadiusPM N m M μ lam t ∈ (0, 1)` for `2 ≤ N`, `1 ≤ m`,
`0 < M < 1 / (2(log 4 - 1))`, `0 ≤ μ`, `0 ≤ lam`. -/
theorem existsUnique_bohrRadiusPM {N m : ℕ} (hN : 2 ≤ N) (hm : 1 ≤ m)
    {M μ lam : ℝ} (hM : 0 < M) (hM_upper : M < 1 / (2 * (Real.log 4 - 1)))
    (hμ : 0 ≤ μ) (hlam : 0 ≤ lam) (t : ℕ) :
    ∃! R : ℝ, R ∈ Ioo (0 : ℝ) 1 ∧ phiPM N m M μ lam t R = 0 := by
  obtain ⟨r₁, hr₁, hpos⟩ := exists_pos_phiPM hN hm hM hμ hlam t
  have hneg : phiPM N m M μ lam t 0 < 0 := phiPM_zero_neg (by omega : 1 ≤ N) hm hM_upper t
  have hcont : ContinuousOn (phiPM N m M μ lam t) (Icc 0 r₁) :=
    (continuousOn_phiPM N m M μ lam t).mono (Icc_subset_Ico_right hr₁.2)
  obtain ⟨R, hR_Icc, hR_eq⟩ := intermediate_value_Icc hr₁.1.le hcont ⟨hneg.le, hpos.le⟩
  have hR_ne0 : R ≠ 0 := fun h ↦ by rw [h] at hR_eq; linarith
  have hR_ner₁ : R ≠ r₁ := fun h ↦ by rw [h] at hR_eq; linarith
  have hR_Ioo : R ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hR_Icc.1 hR_ne0.symm, (lt_of_le_of_ne hR_Icc.2 hR_ner₁).trans hr₁.2⟩
  refine ⟨R, ⟨hR_Ioo, hR_eq⟩, ?_⟩
  intro R' ⟨hR'_Ioo, hR'_eq⟩
  have hmono := strictMonoOn_phiPM hN hm hM hμ hlam t
  rcases lt_trichotomy R' R with hlt | rfl | hgt
  · have := hmono (Ioo_subset_Ico_self hR'_Ioo) (Ioo_subset_Ico_self hR_Ioo) hlt
    linarith
  · rfl
  · have := hmono (Ioo_subset_Ico_self hR_Ioo) (Ioo_subset_Ico_self hR'_Ioo) hgt
    linarith

/-- Properties of `bohrRadiusPM N m M μ lam t`: membership in `(0, 1)` and root equation. -/
theorem bohrRadiusPM_spec {N m : ℕ} (hN : 2 ≤ N) (hm : 1 ≤ m)
    {M μ lam : ℝ} (hM : 0 < M) (hM_upper : M < 1 / (2 * (Real.log 4 - 1)))
    (hμ : 0 ≤ μ) (hlam : 0 ≤ lam) (t : ℕ) :
    bohrRadiusPM N m M μ lam t ∈ Ioo (0 : ℝ) 1 ∧
      phiPM N m M μ lam t (bohrRadiusPM N m M μ lam t) = 0 :=
  Classical.epsilon_spec (existsUnique_bohrRadiusPM hN hm hM hM_upper hμ hlam t).exists

/-- **Theorem 2.2** (radial liminf version, with repaired $n = 1$ summand):
For $f = h + \overline{g} \in \mathcal{P}^0_{\mathcal{H}}(M)$ with
$0 < M < \frac{1}{2(\log 4 - 1)}$, $\mu, \lambda \ge 0$, $1 \le m$, and $5 \le N$, we have
$$S^f_{\mu, \lambda, m, N}(z, r) \le \liminf_{s \to 1^-} \inf_{|\zeta| = s} |f(\zeta) - f(0)|$$
for all $|z| = r \le R^{m, N, t}_{2, \mu, \lambda}(M)$. -/
theorem refinedBohrRogosinskiSum_le_of_isClassPM
    {M μ lam : ℝ} (hM_upper : M < 1 / (2 * (Real.log 4 - 1))) (hμ : 0 ≤ μ) (hlam : 0 ≤ lam)
    {m N : ℕ} (hm : 1 ≤ m) (hN : 5 ≤ N) {h g : ℂ → ℂ} (hf : IsClassPM M h g)
    {z : ℂ} {r : ℝ} (hz : z ∈ sphere (0 : ℂ) r) (hr0 : 0 ≤ r)
    (hrR : r ≤ bohrRadiusPM N m M μ lam ((N - 1) / 2)) :
    refinedBohrRogosinskiSum h g μ lam m N z r ≤ boundaryDistAtZero (harmonicMap h g) := by
  set t : ℕ := (N - 1) / 2
  obtain ⟨hR_Ioo, hR_eq⟩ := bohrRadiusPM_spec (by omega : 2 ≤ N) hm hf.pos hM_upper hμ hlam t
  have hr1 : r < 1 := hrR.trans_lt hR_Ioo.2
  have hle0 := (nonpos_and_pos_of_strictMono_root
    (strictMonoOn_phiPM (by omega : 2 ≤ N) hm hf.pos hμ hlam t) hR_Ioo hR_eq).1 r ⟨hr0, hrR⟩
  have hdom := hf.refinedBohrRogosinskiSum_sub_le_phiPM
    (m := m) hμ hlam (by omega : 3 ≤ N) hz hr0 hr1
  have hdist := hf.boundaryDistAtZero_ge
  linarith

/-- **Theorem 2.2** (topological Euclidean boundary distance version): For every
$f = h + \overline{g} \in \mathcal{P}^0_{\mathcal{H}}(M)$ with
$0 < M < \frac{1}{2(\log 4 - 1)}$, $\mu, \lambda \ge 0$, $1 \le m$, and $5 \le N$, we also have
$$S^f_{\mu, \lambda, m, N}(z, r) \le \mathrm{dist}(f(0), \partial f(\mathbb{D}))$$
for all $|z| = r \le R^{m, N, t}_{2, \mu, \lambda}(M)$. -/
theorem refinedBohrRogosinskiSum_le_of_isClassPM_topological
    {M μ lam : ℝ} (hM_upper : M < 1 / (2 * (Real.log 4 - 1))) (hμ : 0 ≤ μ) (hlam : 0 ≤ lam)
    {m N : ℕ} (hm : 1 ≤ m) (hN : 5 ≤ N) {h g : ℂ → ℂ} (hf : IsClassPM M h g)
    {z : ℂ} {r : ℝ} (hz : z ∈ sphere (0 : ℂ) r) (hr0 : 0 ≤ r)
    (hrR : r ≤ bohrRadiusPM N m M μ lam ((N - 1) / 2)) :
    refinedBohrRogosinskiSum h g μ lam m N z r ≤
      topologicalBoundaryDistAtZero (harmonicMap h g) := by
  set t : ℕ := (N - 1) / 2
  obtain ⟨hR_Ioo, hR_eq⟩ := bohrRadiusPM_spec (by omega : 2 ≤ N) hm hf.pos hM_upper hμ hlam t
  have hr1 : r < 1 := hrR.trans_lt hR_Ioo.2
  have hle0 := (nonpos_and_pos_of_strictMono_root
    (strictMonoOn_phiPM (by omega : 2 ≤ N) hm hf.pos hμ hlam t) hR_Ioo hR_eq).1 r ⟨hr0, hrR⟩
  have hdom := hf.refinedBohrRogosinskiSum_sub_le_phiPM
    (m := m) hμ hlam (by omega : 3 ≤ N) hz hr0 hr1
  have hdist := hf.topologicalBoundaryDistAtZero_ge
  linarith

end MainTheoremPM

end Papers.arxiv_2212_05710
