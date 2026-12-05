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

public import Papers.arxiv_2212_05710.ClassPAlphaExtremal

/-!
# Small-$N$ Refined Bohr–Rogosinski Inequalities for $\mathcal{P}^0_{\mathcal{H}}(\alpha)$
(Corollary 2.1)

This module formalizes Corollary 2.1(i)–(iv) of Molla Basir Ahamed,
*The sharp refined Bohr-Rogosinski inequalities for certain classes of harmonic mappings*
(`arXiv:2212.05710`), establishing unique root existence in $(0, 1)$, the refined
Bohr–Rogosinski inequalities, and sharpness on $f_\alpha \in \mathcal{P}^0_{\mathcal{H}}(\alpha)$
for $N = 1, 2, 3, 4$.
-/

@[expose] public section

namespace Papers.arxiv_2212_05710

open Complex Filter Metric Set Topology
open scoped BigOperators Nat

section CorollaryPAlpha

/-- Auxiliary functional $\mathcal{J}^\alpha_1(r) =
r^2 + 4(1 - \alpha)^2 [\mathrm{Li}_2(r^2) - r^2]$ in Corollary 2.1. -/
noncomputable def J1Alpha (α r : ℝ) : ℝ :=
  r ^ 2 + 4 * (1 - α) ^ 2 * (realDilog (r ^ 2) - r ^ 2)

/-- Auxiliary functional $\mathcal{J}^\alpha_2(m, r) =
(F_\alpha(r))^m - 1 - 2(1 - \alpha)(\log 2 - 1)$ in Corollary 2.1. -/
noncomputable def J2Alpha (α : ℝ) (m : ℕ) (r : ℝ) : ℝ :=
  (upperBoundPAlpha α r) ^ m - 1 - 2 * (1 - α) * (Real.log 2 - 1)

/-- Auxiliary functional $\mathcal{J}_3(r) = r + \log(1 - r)$ in Corollary 2.1. -/
noncomputable def J3Alpha (r : ℝ) : ℝ :=
  r + Real.log (1 - r)

/-- Determining function for Corollary 2.1(i) ($N = 1, t = 0$). -/
noncomputable def phiPAlphaN1 (m : ℕ) (α lam r : ℝ) : ℝ :=
  r - 2 * (1 - α) * J3Alpha r + J2Alpha α m r + lam * (1 + r / (1 - r)) * J1Alpha α r

/-- Determining function for Corollary 2.1(ii) ($N = 2, t = 0$). -/
noncomputable def phiPAlphaN2 (m : ℕ) (α lam r : ℝ) : ℝ :=
  -2 * (1 - α) * J3Alpha r + J2Alpha α m r + lam * (1 + r / (1 - r)) * J1Alpha α r

/-- Determining function for Corollary 2.1(iii) ($N = 3, t = 1$). -/
noncomputable def phiPAlphaN3 (m : ℕ) (α μ lam r : ℝ) : ℝ :=
  -2 * (1 - α) * (J3Alpha r + r ^ 2 / 2) + J2Alpha α m r +
    μ * (r ^ 3 / (1 - r)) + lam * (1 + r / (1 - r)) * (J1Alpha α r - r ^ 2)

/-- Determining function for Corollary 2.1(iv) ($N = 4, t = 1$). -/
noncomputable def phiPAlphaN4 (m : ℕ) (α μ lam r : ℝ) : ℝ :=
  -2 * (1 - α) * (J3Alpha r + r ^ 2 / 2 + r ^ 3 / 3) + J2Alpha α m r +
    μ * (r ^ 4 / (1 - r)) + lam * (1 + r / (1 - r)) * (J1Alpha α r - r ^ 2)

/-- The unique root $R^{m, 1, 0}_{1, \mu, \lambda}(\alpha) \in (0, 1)$ in Corollary 2.1(i). -/
noncomputable def bohrRadiusPAlphaN1 (m : ℕ) (α lam : ℝ) : ℝ :=
  Classical.epsilon fun r : ℝ ↦ r ∈ Ioo (0 : ℝ) 1 ∧ phiPAlphaN1 m α lam r = 0

/-- The unique root $R^{m, 2, 0}_{1, \mu, \lambda}(\alpha) \in (0, 1)$ in Corollary 2.1(ii). -/
noncomputable def bohrRadiusPAlphaN2 (m : ℕ) (α lam : ℝ) : ℝ :=
  Classical.epsilon fun r : ℝ ↦ r ∈ Ioo (0 : ℝ) 1 ∧ phiPAlphaN2 m α lam r = 0

/-- The unique root $R^{m, 3, 1}_{1, \mu, \lambda}(\alpha) \in (0, 1)$ in Corollary 2.1(iii). -/
noncomputable def bohrRadiusPAlphaN3 (m : ℕ) (α μ lam : ℝ) : ℝ :=
  Classical.epsilon fun r : ℝ ↦ r ∈ Ioo (0 : ℝ) 1 ∧ phiPAlphaN3 m α μ lam r = 0

/-- The unique root $R^{m, 4, 1}_{1, \mu, \lambda}(\alpha) \in (0, 1)$ in Corollary 2.1(iv). -/
noncomputable def bohrRadiusPAlphaN4 (m : ℕ) (α μ lam : ℝ) : ℝ :=
  Classical.epsilon fun r : ℝ ↦ r ∈ Ioo (0 : ℝ) 1 ∧ phiPAlphaN4 m α μ lam r = 0

/-- Tail bound for $N = 2$: $\sum_{k=0}^\infty (|a_{k+2}| + |b_{k+2}|) r^{k+2} \le
-2(1 - \alpha) \mathcal{J}_3(r)$. -/
lemma IsCloseToConvexPAlpha.tail2_le_J3Alpha {α : ℝ} {h g : ℂ → ℂ}
    (hf : IsCloseToConvexPAlpha α h g) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' k : ℕ, (‖taylorCoeffZero h (k + 2)‖ + ‖taylorCoeffZero g (k + 2)‖) * r ^ (k + 2)) ≤
      -2 * (1 - α) * J3Alpha r := by
  have hsub_eq : -2 * (1 - α) * J3Alpha r =
      ∑' k : ℕ, 2 * (1 - α) / ((k : ℝ) + 2) * r ^ (k + 2) := by
    unfold J3Alpha
    have ht := tsum_pow_div_nat_ge_two hr0 hr1
    have heq : (∑' k : ℕ, 2 * (1 - α) / ((k : ℝ) + 2) * r ^ (k + 2)) =
        (2 * (1 - α)) * ∑' k : ℕ, r ^ (k + 2) / ((k : ℝ) + 2) := by
      rw [← tsum_mul_left]; congr 1; ext k; ring
    rw [heq, ht]
    ring
  rw [hsub_eq]
  have hmaj : Summable (fun k : ℕ ↦ 2 * (1 - α) / ((k : ℝ) + 2) * r ^ (k + 2)) := by
    simpa [Nat.cast_ofNat] using summable_const_div_add_mul_pow (by omega : 1 ≤ 2)
      (2 * (1 - α)) hr0 hr1
  have hterm : ∀ k : ℕ,
      (‖taylorCoeffZero h (k + 2)‖ + ‖taylorCoeffZero g (k + 2)‖) * r ^ (k + 2) ≤
        2 * (1 - α) / ((k : ℝ) + 2) * r ^ (k + 2) := by
    intro k
    have hc := hf.norm_taylorCoeffZero_add_le (by omega : 2 ≤ k + 2)
    push_cast at hc
    gcongr
  have hs_lhs : Summable (fun k : ℕ ↦
      (‖taylorCoeffZero h (k + 2)‖ + ‖taylorCoeffZero g (k + 2)‖) * r ^ (k + 2)) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm hmaj
  exact Summable.tsum_le_tsum hterm hs_lhs hmaj

/-- Series representation of `J1Alpha α r` on `[0, 1)`. -/
lemma J1Alpha_eq_tsum (α : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    J1Alpha α r =
      r ^ 2 + 4 * (1 - α) ^ 2 * ∑' k : ℕ, r ^ (2 * (k + 2)) / ((k : ℝ) + 2) ^ 2 := by
  unfold J1Alpha
  have ht := tsum_pow_sq_div_nat_sq_tail 1 hr0 hr1.le
  simp only [Finset.Icc_self, Finset.sum_singleton, mul_one, Nat.cast_one, one_pow, div_one] at ht
  have heq : (∑' k : ℕ, r ^ (2 * (k + 2)) / ((k : ℝ) + 2) ^ 2) =
      ∑' k : ℕ, r ^ (2 * (k + 1 + 1)) / ((k : ℝ) + 1 + 1) ^ 2 := by
    congr 1; ext k; ring_nf
  rw [heq, ht]

/-- Quadratic tail bound for $t = 0$:
$\sum_{k=0}^\infty (|a_{k+1}| + |b_{k+1}|)^2 r^{2(k+1)} \le \mathcal{J}^\alpha_1(r)$. -/
lemma IsCloseToConvexPAlpha.quad_tail_zero_le_J1Alpha {α : ℝ} (hα1 : α < 1) {h g : ℂ → ℂ}
    (hf : IsCloseToConvexPAlpha α h g) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' k : ℕ, (‖taylorCoeffZero h (k + 0 + 1)‖ +
      ‖taylorCoeffZero g (k + 0 + 1)‖) ^ 2 * r ^ (2 * (k + 0 + 1))) ≤ J1Alpha α r := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hmaj_tail : Summable (fun k : ℕ ↦
      4 * (1 - α) ^ 2 * (r ^ (2 * (k + 2)) / ((k : ℝ) + 2) ^ 2)) := by
    have hs := ((summable_nat_add_iff 1).mpr (summable_pow_sq_div_nat_sq hr0 hr1.le)).mul_left
      (4 * (1 - α) ^ 2)
    refine hs.congr fun k ↦ ?_
    push_cast; ring_nf
  have hterm_tail : ∀ k : ℕ,
      (‖taylorCoeffZero h (k + 1 + 0 + 1)‖ +
        ‖taylorCoeffZero g (k + 1 + 0 + 1)‖) ^ 2 * r ^ (2 * (k + 1 + 0 + 1)) ≤
      4 * (1 - α) ^ 2 * (r ^ (2 * (k + 2)) / ((k : ℝ) + 2) ^ 2) := by
    intro k
    have hc := hf.norm_taylorCoeffZero_add_le (by omega : 2 ≤ k + 1 + 0 + 1)
    push_cast at hc
    have hden : (k : ℝ) + 1 + 0 + 1 = (k : ℝ) + 2 := by ring
    rw [hden] at hc
    have hpow : r ^ (2 * (k + 1 + 0 + 1)) = r ^ (2 * (k + 2)) := by ring
    rw [hpow]
    calc (‖taylorCoeffZero h (k + 1 + 0 + 1)‖ +
            ‖taylorCoeffZero g (k + 1 + 0 + 1)‖) ^ 2 * r ^ (2 * (k + 2))
        ≤ (2 * (1 - α) / ((k : ℝ) + 2)) ^ 2 * r ^ (2 * (k + 2)) := by gcongr
      _ = 4 * (1 - α) ^ 2 * (r ^ (2 * (k + 2)) / ((k : ℝ) + 2) ^ 2) := by
          rw [div_pow]; ring
  have hs_all : Summable (fun k : ℕ ↦ (‖taylorCoeffZero h (k + 0 + 1)‖ +
      ‖taylorCoeffZero g (k + 0 + 1)‖) ^ 2 * r ^ (2 * (k + 0 + 1))) := by
    rw [← summable_nat_add_iff 1]
    exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm_tail hmaj_tail
  rw [← hs_all.sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one, zero_add, hf.1.taylorCoeffZero_fst_one,
    hf.1.taylorCoeffZero_snd_one, norm_one, norm_zero, add_zero, one_pow, mul_one, one_mul]
  rw [J1Alpha_eq_tsum α hr0 hr1, ← tsum_mul_left]
  have htail_le := Summable.tsum_le_tsum hterm_tail ((summable_nat_add_iff 1).mpr hs_all) hmaj_tail
  linarith

/-- Continuity of `phiPAlphaN2 m α lam` on `[0, 1)`. -/
lemma continuousOn_phiPAlphaN2 (m : ℕ) (α lam : ℝ) :
    ContinuousOn (phiPAlphaN2 m α lam) (Ico 0 1) := by
  have h1r : ∀ r ∈ Ico (0 : ℝ) 1, 1 - r ≠ 0 := fun r hr ↦ by linarith [hr.2]
  have hlog : ContinuousOn (fun r : ℝ ↦ Real.log (1 - r)) (Ico 0 1) :=
    Real.continuousOn_log.comp (continuous_const.sub continuous_id).continuousOn
      fun r hr ↦ ne_of_gt (by linarith [hr.2])
  have hdilog : ContinuousOn (fun r : ℝ ↦ realDilog (r ^ 2)) (Ico 0 1) :=
    continuousOn_realDilog_Icc.comp (continuous_pow 2).continuousOn
      fun r hr ↦ ⟨by nlinarith [hr.1], by nlinarith [hr.1, hr.2]⟩
  have hF : ContinuousOn (fun r : ℝ ↦ upperBoundPAlpha α r) (Ico 0 1) := by
    simp_rw [upperBoundPAlpha_def]
    exact continuousOn_id.sub (continuousOn_const.mul (continuousOn_id.add hlog))
  have hJ3 : ContinuousOn J3Alpha (Ico 0 1) := continuousOn_id.add hlog
  have hJ2 : ContinuousOn (J2Alpha α m) (Ico 0 1) :=
    ((hF.pow m).sub continuousOn_const).sub continuousOn_const
  have hJ1 : ContinuousOn (J1Alpha α) (Ico 0 1) :=
    (continuous_pow 2).continuousOn.add
      (continuousOn_const.mul (hdilog.sub (continuous_pow 2).continuousOn))
  unfold phiPAlphaN2
  exact ((continuousOn_const.mul hJ3).add hJ2).add
    ((continuousOn_const.mul (continuousOn_const.add
      (continuousOn_id.div (continuous_const.sub continuous_id).continuousOn h1r))).mul hJ1)

/-- Continuity of `phiPAlphaN1 m α lam` on `[0, 1)`. -/
lemma continuousOn_phiPAlphaN1 (m : ℕ) (α lam : ℝ) :
    ContinuousOn (phiPAlphaN1 m α lam) (Ico 0 1) := by
  have heq : phiPAlphaN1 m α lam = fun r ↦ r + phiPAlphaN2 m α lam r := by
    ext r; unfold phiPAlphaN1 phiPAlphaN2; ring
  rw [heq]
  exact continuousOn_id.add (continuousOn_phiPAlphaN2 m α lam)

/-- Monotonicity of `phiPAlphaN2 m α lam` on `[0, 1)` for `α < 1` and `0 ≤ lam`. -/
lemma monotoneOn_phiPAlphaN2 (m : ℕ) {α lam : ℝ} (hα1 : α < 1) (hlam : 0 ≤ lam) :
    MonotoneOn (phiPAlphaN2 m α lam) (Ico 0 1) := by
  intro r hr R hR hrR
  have hr0 : 0 ≤ r := hr.1
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  unfold phiPAlphaN2 J2Alpha J3Alpha J1Alpha
  have hF_le : upperBoundPAlpha α r ≤ upperBoundPAlpha α R := by
    rw [upperBoundPAlpha_eq_tsum hr.1 hr.2, upperBoundPAlpha_eq_tsum hR.1 hR.2]
    have hts : ∑' k : ℕ, 2 * (1 - α) / ((k : ℝ) + 2) * r ^ (k + 2) ≤
        ∑' k : ℕ, 2 * (1 - α) / ((k : ℝ) + 2) * R ^ (k + 2) := by
      refine Summable.tsum_le_tsum (fun k ↦ by gcongr) ?_ ?_
      · simpa [Nat.cast_ofNat] using summable_const_div_add_mul_pow (by omega : 1 ≤ 2)
          (2 * (1 - α)) hr.1 hr.2
      · simpa [Nat.cast_ofNat] using summable_const_div_add_mul_pow (by omega : 1 ≤ 2)
          (2 * (1 - α)) hR.1 hR.2
    linarith
  have hF_nonneg : 0 ≤ upperBoundPAlpha α r := by
    rw [upperBoundPAlpha_eq_tsum hr.1 hr.2]
    exact add_nonneg hr0 (tsum_nonneg fun _ ↦ by positivity)
  have hFm_le : (upperBoundPAlpha α r) ^ m ≤ (upperBoundPAlpha α R) ^ m :=
    pow_le_pow_left₀ hF_nonneg hF_le m
  have hJ3_le : -2 * (1 - α) * (r + Real.log (1 - r)) ≤
      -2 * (1 - α) * (R + Real.log (1 - R)) := by
    have ht1 := tsum_pow_div_nat_ge_two hr.1 hr.2
    have ht2 := tsum_pow_div_nat_ge_two hR.1 hR.2
    have hs1 : Summable (fun k : ℕ ↦ r ^ (k + 2) / ((k : ℝ) + 2)) :=
      (summable_const_div_add_mul_pow (by omega : 1 ≤ 2) 1 hr.1 hr.2).congr
        fun k ↦ by push_cast; ring
    have hs2 : Summable (fun k : ℕ ↦ R ^ (k + 2) / ((k : ℝ) + 2)) :=
      (summable_const_div_add_mul_pow (by omega : 1 ≤ 2) 1 hR.1 hR.2).congr
        fun k ↦ by push_cast; ring
    have hts := Summable.tsum_le_tsum (fun k ↦ by gcongr) hs1 hs2
    nlinarith
  have hJ1_nonneg : 0 ≤ r ^ 2 + 4 * (1 - α) ^ 2 * (realDilog (r ^ 2) - r ^ 2) := by
    have ht := tsum_pow_sq_div_nat_sq_tail 1 hr.1 hr.2.le
    simp only [Finset.Icc_self, Finset.sum_singleton, mul_one, Nat.cast_one, one_pow, div_one] at ht
    have hts_nonneg : 0 ≤ ∑' k : ℕ, r ^ (2 * (k + 1 + 1)) / ((k : ℝ) + 1 + 1) ^ 2 :=
      tsum_nonneg fun _ ↦ by positivity
    have hsq1 : 0 ≤ (1 - α) ^ 2 := sq_nonneg _
    nlinarith [sq_nonneg r]
  have hJ1_le : r ^ 2 + 4 * (1 - α) ^ 2 * (realDilog (r ^ 2) - r ^ 2) ≤
      R ^ 2 + 4 * (1 - α) ^ 2 * (realDilog (R ^ 2) - R ^ 2) := by
    have ht1 := tsum_pow_sq_div_nat_sq_tail 1 hr.1 hr.2.le
    have ht2 := tsum_pow_sq_div_nat_sq_tail 1 hR.1 hR.2.le
    simp only [Finset.Icc_self, Finset.sum_singleton, mul_one, Nat.cast_one, one_pow, div_one]
      at ht1 ht2
    have hs1 := (summable_nat_add_iff 1).mpr (summable_pow_sq_div_nat_sq hr.1 hr.2.le)
    have hs2 := (summable_nat_add_iff 1).mpr (summable_pow_sq_div_nat_sq hR.1 hR.2.le)
    have hts : ∑' k : ℕ, r ^ (2 * (k + 1 + 1)) / ((k : ℝ) + 1 + 1) ^ 2 ≤
        ∑' k : ℕ, R ^ (2 * (k + 1 + 1)) / ((k : ℝ) + 1 + 1) ^ 2 := by
      refine Summable.tsum_le_tsum (fun k ↦ by gcongr)
        (hs1.congr fun k ↦ by push_cast; ring_nf)
        (hs2.congr fun k ↦ by push_cast; ring_nf)
    have hrR2 : r ^ 2 ≤ R ^ 2 := by nlinarith
    have hsq1 : 0 ≤ (1 - α) ^ 2 := sq_nonneg _
    nlinarith
  have hrat_le : 1 + r / (1 - r) ≤ 1 + R / (1 - R) := by
    have hR0 : 0 ≤ R := hR.1
    have h1R : 0 < 1 - R := by linarith [hR.2]
    gcongr
  have hrat_nonneg : 0 ≤ 1 + r / (1 - r) :=
    add_nonneg zero_le_one (div_nonneg hr0 (by linarith [hr.2]))
  have hprod_le : lam * (1 + r / (1 - r)) *
        (r ^ 2 + 4 * (1 - α) ^ 2 * (realDilog (r ^ 2) - r ^ 2)) ≤
      lam * (1 + R / (1 - R)) *
        (R ^ 2 + 4 * (1 - α) ^ 2 * (realDilog (R ^ 2) - R ^ 2)) := by
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left (mul_le_mul hrat_le hJ1_le hJ1_nonneg (hrat_nonneg.trans hrat_le))
        hlam
  linarith

/-- Strict monotonicity of `phiPAlphaN2 m α lam` on `[0, 1)` for `1 ≤ m`, `α < 1`, `0 ≤ lam`. -/
lemma strictMonoOn_phiPAlphaN2 {m : ℕ} (hm : 1 ≤ m) {α lam : ℝ} (hα1 : α < 1) (hlam : 0 ≤ lam) :
    StrictMonoOn (phiPAlphaN2 m α lam) (Ico 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hr₁0 : 0 ≤ r₁ := hr₁.1
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hF_nonneg : 0 ≤ upperBoundPAlpha α r₁ := by
    rw [upperBoundPAlpha_eq_tsum hr₁0 hr₁.2]
    exact add_nonneg hr₁0 (tsum_nonneg fun _ ↦ by positivity)
  have hF_lt : upperBoundPAlpha α r₁ < upperBoundPAlpha α r₂ := by
    rw [upperBoundPAlpha_eq_tsum hr₁.1 hr₁.2, upperBoundPAlpha_eq_tsum hr₂.1 hr₂.2]
    have hts : ∑' k : ℕ, 2 * (1 - α) / ((k : ℝ) + 2) * r₁ ^ (k + 2) ≤
        ∑' k : ℕ, 2 * (1 - α) / ((k : ℝ) + 2) * r₂ ^ (k + 2) := by
      refine Summable.tsum_le_tsum (fun k ↦ by gcongr) ?_ ?_
      · simpa [Nat.cast_ofNat] using summable_const_div_add_mul_pow (by omega : 1 ≤ 2)
          (2 * (1 - α)) hr₁.1 hr₁.2
      · simpa [Nat.cast_ofNat] using summable_const_div_add_mul_pow (by omega : 1 ≤ 2)
          (2 * (1 - α)) hr₂.1 hr₂.2
    linarith
  have hFm_lt : (upperBoundPAlpha α r₁) ^ m < (upperBoundPAlpha α r₂) ^ m :=
    pow_lt_pow_left₀ hF_lt hF_nonneg (by omega : m ≠ 0)
  have hm0 := monotoneOn_phiPAlphaN2 0 hα1 hlam hr₁ hr₂ hlt.le
  have hrel : ∀ x : ℝ, phiPAlphaN2 m α lam x =
      ((upperBoundPAlpha α x) ^ m - 1) + phiPAlphaN2 0 α lam x := by
    intro x; unfold phiPAlphaN2 J2Alpha; simp only [pow_zero]; ring
  rw [hrel r₁, hrel r₂]
  linarith

/-- Strict monotonicity of `phiPAlphaN1 m α lam` on `[0, 1)` for `α < 1` and `0 ≤ lam`. -/
lemma strictMonoOn_phiPAlphaN1 (m : ℕ) {α lam : ℝ} (hα1 : α < 1) (hlam : 0 ≤ lam) :
    StrictMonoOn (phiPAlphaN1 m α lam) (Ico 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hm2 := monotoneOn_phiPAlphaN2 m hα1 hlam hr₁ hr₂ hlt.le
  have h1 : phiPAlphaN1 m α lam r₁ = r₁ + phiPAlphaN2 m α lam r₁ := by
    unfold phiPAlphaN1 phiPAlphaN2; ring
  have h2 : phiPAlphaN1 m α lam r₂ = r₂ + phiPAlphaN2 m α lam r₂ := by
    unfold phiPAlphaN1 phiPAlphaN2; ring
  linarith

private lemma phiPAlphaN2_zero_neg {m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (lam : ℝ) : phiPAlphaN2 m α lam 0 < 0 := by
  have hm_ne : m ≠ 0 := by omega
  have hpos := one_add_two_mul_log_two_sub_one_pos hα0 hα1
  unfold phiPAlphaN2 J2Alpha J3Alpha J1Alpha
  rw [upperBoundPAlpha_def]
  simp [hm_ne]
  linarith

private lemma tendsto_phiPAlphaN2_atTop (m : ℕ) {α lam : ℝ} (hα1 : α < 1) (hlam : 0 ≤ lam) :
    Tendsto (phiPAlphaN2 m α lam) (nhdsWithin 1 (Iio 1)) atTop := by
  have hbase := tendsto_phiPAlpha_atTop 2 m hα1 le_rfl le_rfl 0
  refine tendsto_atTop_mono' _ ?_ hbase
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  have hphi2 : phiPAlpha 2 m α 0 0 0 r = -2 * (1 - α) * J3Alpha r + J2Alpha α m r := by
    rw [phiPAlpha_def]
    unfold J3Alpha J2Alpha
    have hicc : Finset.Icc 1 (2 - 1) = {1} := by decide
    rw [hicc]
    simp only [Finset.sum_singleton, pow_one, Nat.cast_one, div_one, zero_mul, add_zero, sub_zero]
    ring
  rw [hphi2]
  unfold phiPAlphaN2
  have hJ1_nonneg : 0 ≤ J1Alpha α r := by
    have hr0 : 0 ≤ r := hr.1.le
    rw [J1Alpha_eq_tsum α hr0 hr.2]
    exact add_nonneg (sq_nonneg r)
      (mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity))
  have hfac_nonneg : 0 ≤ lam * (1 + r / (1 - r)) :=
    mul_nonneg hlam (add_nonneg zero_le_one (div_nonneg hr.1.le (by linarith [hr.2])))
  linarith [mul_nonneg hfac_nonneg hJ1_nonneg]

/-- Identity equating `phiPAlphaN3` with `phiPAlpha 3 m α μ lam 1`. -/
lemma phiPAlphaN3_eq_phiPAlpha (m : ℕ) (α μ lam x : ℝ) :
    phiPAlphaN3 m α μ lam x = phiPAlpha 3 m α μ lam 1 x := by
  rw [phiPAlpha_def, correctedGAlpha_def, HAlpha_def]
  unfold phiPAlphaN3 J3Alpha J2Alpha J1Alpha
  have hicc2 : Finset.Icc 1 (3 - 1) = {1, 2} := by decide
  have hicc_empty : Finset.Icc 2 1 = ∅ := by decide
  have hicc1 : Finset.Icc 1 1 = {1} := by decide
  rw [hicc2, hicc_empty, hicc1]
  simp only [Nat.one_ne_zero, ↓reduceIte, Finset.sum_empty, mul_zero, add_zero,
    Finset.sum_singleton, pow_one, Nat.cast_one, div_one, mul_one, one_pow,
    Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true, Finset.sum_insert,
    Nat.cast_ofNat]
  ring

/-- Identity equating `phiPAlphaN4` with `phiPAlpha 4 m α μ lam 1`. -/
lemma phiPAlphaN4_eq_phiPAlpha (m : ℕ) (α μ lam x : ℝ) :
    phiPAlphaN4 m α μ lam x = phiPAlpha 4 m α μ lam 1 x := by
  rw [phiPAlpha_def, correctedGAlpha_def, HAlpha_def]
  unfold phiPAlphaN4 J3Alpha J2Alpha J1Alpha
  have hicc3 : Finset.Icc 1 (4 - 1) = {1, 2, 3} := by decide
  have hicc_empty : Finset.Icc 2 1 = ∅ := by decide
  have hicc1 : Finset.Icc 1 1 = {1} := by decide
  rw [hicc3, hicc_empty, hicc1]
  simp only [Nat.one_ne_zero, ↓reduceIte,
    Finset.sum_empty, mul_zero, add_zero, Finset.sum_singleton, pow_one, Nat.cast_one, div_one,
    mul_one, one_pow, Finset.mem_insert, OfNat.one_ne_ofNat, Finset.mem_singleton, or_self,
    not_false_eq_true, Finset.sum_insert, Nat.cast_ofNat, Nat.reduceEqDiff]
  ring

/-- Existence and uniqueness of `bohrRadiusPAlphaN1 m α lam ∈ (0, 1)` in Corollary 2.1(i). -/
theorem existsUnique_bohrRadiusPAlphaN1 {m : ℕ} (hm : 1 ≤ m)
    {α lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hlam : 0 ≤ lam) :
    ∃! R : ℝ, R ∈ Ioo (0 : ℝ) 1 ∧ phiPAlphaN1 m α lam R = 0 := by
  refine existsUnique_root_Ioo_of_strictMono
    (continuousOn_phiPAlphaN1 m α lam)
    (strictMonoOn_phiPAlphaN1 m hα1 hlam) ?_ ?_
  · have h0 : phiPAlphaN1 m α lam 0 = phiPAlphaN2 m α lam 0 := by
      unfold phiPAlphaN1 phiPAlphaN2; ring
    rw [h0]
    exact phiPAlphaN2_zero_neg hm hα0 hα1 lam
  · refine tendsto_atTop_mono' _ ?_ (tendsto_phiPAlphaN2_atTop m hα1 hlam)
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    unfold phiPAlphaN1 phiPAlphaN2
    linarith [hr.1]

/-- Specification of `bohrRadiusPAlphaN1 m α lam`. -/
theorem bohrRadiusPAlphaN1_spec {m : ℕ} (hm : 1 ≤ m)
    {α lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hlam : 0 ≤ lam) :
    bohrRadiusPAlphaN1 m α lam ∈ Ioo (0 : ℝ) 1 ∧
      phiPAlphaN1 m α lam (bohrRadiusPAlphaN1 m α lam) = 0 :=
  Classical.epsilon_spec (existsUnique_bohrRadiusPAlphaN1 hm hα0 hα1 hlam).exists

/-- Existence and uniqueness of `bohrRadiusPAlphaN2 m α lam ∈ (0, 1)` in Corollary 2.1(ii). -/
theorem existsUnique_bohrRadiusPAlphaN2 {m : ℕ} (hm : 1 ≤ m)
    {α lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hlam : 0 ≤ lam) :
    ∃! R : ℝ, R ∈ Ioo (0 : ℝ) 1 ∧ phiPAlphaN2 m α lam R = 0 :=
  existsUnique_root_Ioo_of_strictMono
    (continuousOn_phiPAlphaN2 m α lam)
    (strictMonoOn_phiPAlphaN2 hm hα1 hlam)
    (phiPAlphaN2_zero_neg hm hα0 hα1 lam)
    (tendsto_phiPAlphaN2_atTop m hα1 hlam)

/-- Specification of `bohrRadiusPAlphaN2 m α lam`. -/
theorem bohrRadiusPAlphaN2_spec {m : ℕ} (hm : 1 ≤ m)
    {α lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hlam : 0 ≤ lam) :
    bohrRadiusPAlphaN2 m α lam ∈ Ioo (0 : ℝ) 1 ∧
      phiPAlphaN2 m α lam (bohrRadiusPAlphaN2 m α lam) = 0 :=
  Classical.epsilon_spec (existsUnique_bohrRadiusPAlphaN2 hm hα0 hα1 hlam).exists

/-- Existence and uniqueness of `bohrRadiusPAlphaN3 m α μ lam ∈ (0, 1)` in Corollary 2.1(iii). -/
theorem existsUnique_bohrRadiusPAlphaN3 {m : ℕ} (hm : 1 ≤ m)
    {α μ lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hμ : 0 ≤ μ) (hlam : 0 ≤ lam) :
    ∃! R : ℝ, R ∈ Ioo (0 : ℝ) 1 ∧ phiPAlphaN3 m α μ lam R = 0 := by
  simp_rw [phiPAlphaN3_eq_phiPAlpha]
  exact existsUnique_bohrRadiusPAlpha (by omega : 1 ≤ 3) hm hα0 hα1 hμ hlam 1

/-- Specification of `bohrRadiusPAlphaN3 m α μ lam`. -/
theorem bohrRadiusPAlphaN3_spec {m : ℕ} (hm : 1 ≤ m)
    {α μ lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hμ : 0 ≤ μ) (hlam : 0 ≤ lam) :
    bohrRadiusPAlphaN3 m α μ lam ∈ Ioo (0 : ℝ) 1 ∧
      phiPAlphaN3 m α μ lam (bohrRadiusPAlphaN3 m α μ lam) = 0 :=
  Classical.epsilon_spec (existsUnique_bohrRadiusPAlphaN3 hm hα0 hα1 hμ hlam).exists

/-- Existence and uniqueness of `bohrRadiusPAlphaN4 m α μ lam ∈ (0, 1)` in Corollary 2.1(iv). -/
theorem existsUnique_bohrRadiusPAlphaN4 {m : ℕ} (hm : 1 ≤ m)
    {α μ lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hμ : 0 ≤ μ) (hlam : 0 ≤ lam) :
    ∃! R : ℝ, R ∈ Ioo (0 : ℝ) 1 ∧ phiPAlphaN4 m α μ lam R = 0 := by
  simp_rw [phiPAlphaN4_eq_phiPAlpha]
  exact existsUnique_bohrRadiusPAlpha (by omega : 1 ≤ 4) hm hα0 hα1 hμ hlam 1

/-- Specification of `bohrRadiusPAlphaN4 m α μ lam`. -/
theorem bohrRadiusPAlphaN4_spec {m : ℕ} (hm : 1 ≤ m)
    {α μ lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hμ : 0 ≤ μ) (hlam : 0 ≤ lam) :
    bohrRadiusPAlphaN4 m α μ lam ∈ Ioo (0 : ℝ) 1 ∧
      phiPAlphaN4 m α μ lam (bohrRadiusPAlphaN4 m α μ lam) = 0 :=
  Classical.epsilon_spec (existsUnique_bohrRadiusPAlphaN4 hm hα0 hα1 hμ hlam).exists

/-- **Corollary 2.1(i)** ($N = 1$): For $f \in \mathcal{P}^0_{\mathcal{H}}(\alpha)$ with
$0 \le \alpha < 1$, $\lambda \ge 0$, and $1 \le m$, we have
$S^f_{\mu, \lambda, m, 1}(z, r) \le d(f(0), \partial f(\mathbb{D}))$ for all
$|z| = r \le R^{m, 1, 0}_{1, \mu, \lambda}(\alpha)$. -/
theorem cor_2_1_N1 {α μ lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hlam : 0 ≤ lam)
    {m : ℕ} (hm : 1 ≤ m) {h g : ℂ → ℂ} (hf : IsCloseToConvexPAlpha α h g)
    {z : ℂ} {r : ℝ} (hz : z ∈ sphere (0 : ℂ) r) (hr0 : 0 ≤ r)
    (hrR : r ≤ bohrRadiusPAlphaN1 m α lam) :
    refinedBohrRogosinskiSum h g μ lam m 1 z r ≤ boundaryDistAtZero (harmonicMap h g) := by
  obtain ⟨hR, hroot⟩ := bohrRadiusPAlphaN1_spec hm hα0 hα1 hlam
  have hr1 : r < 1 := hrR.trans_lt hR.2
  have hz_ball : z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hz]; exact hr1
  have hfz_pow : ‖harmonicMap h g z‖ ^ m ≤ (upperBoundPAlpha α r) ^ m := by
    have h1 := hf.norm_harmonicMap_le hz_ball
    rw [mem_sphere_zero_iff_norm.mp hz, ← upperBoundPAlpha_eq_tsum hr0 hr1] at h1
    exact pow_le_pow_left₀ (norm_nonneg _) h1 m
  have htail1 :
      (∑' k : ℕ, (‖taylorCoeffZero h (k + 1)‖ + ‖taylorCoeffZero g (k + 1)‖) * r ^ (k + 1)) ≤
      r - 2 * (1 - α) * J3Alpha r := by
    have hmaj2 : Summable (fun k : ℕ ↦ 2 * (1 - α) / ((k : ℝ) + 2) * r ^ (k + 2)) := by
      simpa [Nat.cast_ofNat] using summable_const_div_add_mul_pow (by omega : 1 ≤ 2)
        (2 * (1 - α)) hr0 hr1
    have hs1 : Summable (fun k : ℕ ↦ (‖taylorCoeffZero h (k + 1)‖ +
        ‖taylorCoeffZero g (k + 1)‖) * r ^ (k + 1)) := by
      rw [← summable_nat_add_iff 1]
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hmaj2
      have hc := hf.norm_taylorCoeffZero_add_le (by omega : 2 ≤ k + 1 + 1)
      push_cast at hc
      have hidx : k + 1 + 1 = k + 2 := by omega
      have hden : (k : ℝ) + 1 + 1 = (k : ℝ) + 2 := by ring
      rw [hidx] at hc ⊢
      rw [hden] at hc
      gcongr
    rw [← hs1.sum_add_tsum_nat_add 1]
    simp only [Finset.sum_range_one, zero_add, hf.1.taylorCoeffZero_fst_one,
      hf.1.taylorCoeffZero_snd_one, norm_one, norm_zero, add_zero, pow_one, one_mul]
    have htail2 := hf.tail2_le_J3Alpha hr0 hr1
    have heq : (∑' k : ℕ, (‖taylorCoeffZero h (k + 1 + 1)‖ +
        ‖taylorCoeffZero g (k + 1 + 1)‖) * r ^ (k + 1 + 1)) =
        ∑' k : ℕ, (‖taylorCoeffZero h (k + 2)‖ + ‖taylorCoeffZero g (k + 2)‖) * r ^ (k + 2) := by
      congr 1
    rw [heq] at htail2
    linarith
  have hlam1 := hf.quad_tail_zero_le_J1Alpha hα1 hr0 hr1
  have hmono_R := (strictMonoOn_phiPAlphaN1 m hα1 hlam).monotoneOn ⟨hr0, hr1⟩ ⟨hR.1.le, hR.2⟩ hrR
  have hfac_lam : 0 ≤ lam * (1 + r / (1 - r)) :=
    mul_nonneg hlam (add_nonneg zero_le_one (div_nonneg hr0 (by linarith)))
  have hdist := hf.boundaryDistAtZero_ge
  rw [refinedBohrRogosinskiSum_def]
  dsimp only
  simp only [Nat.sub_self, Nat.zero_div, ↓reduceIte, mul_zero, zero_mul, add_zero]
  unfold phiPAlphaN1 J2Alpha at hmono_R hroot
  linarith [mul_le_mul_of_nonneg_left hlam1 hfac_lam]

/-- **Corollary 2.1(ii)** ($N = 2$): For $f \in \mathcal{P}^0_{\mathcal{H}}(\alpha)$ with
$0 \le \alpha < 1$, $\lambda \ge 0$, and $1 \le m$, we have
$S^f_{\mu, \lambda, m, 2}(z, r) \le d(f(0), \partial f(\mathbb{D}))$ for all
$|z| = r \le R^{m, 2, 0}_{1, \mu, \lambda}(\alpha)$. -/
theorem cor_2_1_N2 {α μ lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hlam : 0 ≤ lam)
    {m : ℕ} (hm : 1 ≤ m) {h g : ℂ → ℂ} (hf : IsCloseToConvexPAlpha α h g)
    {z : ℂ} {r : ℝ} (hz : z ∈ sphere (0 : ℂ) r) (hr0 : 0 ≤ r)
    (hrR : r ≤ bohrRadiusPAlphaN2 m α lam) :
    refinedBohrRogosinskiSum h g μ lam m 2 z r ≤ boundaryDistAtZero (harmonicMap h g) := by
  obtain ⟨hR, hroot⟩ := bohrRadiusPAlphaN2_spec hm hα0 hα1 hlam
  have hr1 : r < 1 := hrR.trans_lt hR.2
  have hz_ball : z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hz]; exact hr1
  have hfz_pow : ‖harmonicMap h g z‖ ^ m ≤ (upperBoundPAlpha α r) ^ m := by
    have h1 := hf.norm_harmonicMap_le hz_ball
    rw [mem_sphere_zero_iff_norm.mp hz, ← upperBoundPAlpha_eq_tsum hr0 hr1] at h1
    exact pow_le_pow_left₀ (norm_nonneg _) h1 m
  have htail2 := hf.tail2_le_J3Alpha hr0 hr1
  have hlam1 := hf.quad_tail_zero_le_J1Alpha hα1 hr0 hr1
  have hmono_R := monotoneOn_phiPAlphaN2 m hα1 hlam ⟨hr0, hr1⟩ ⟨hR.1.le, hR.2⟩ hrR
  have hfac_lam : 0 ≤ lam * (1 + r / (1 - r)) :=
    mul_nonneg hlam (add_nonneg zero_le_one (div_nonneg hr0 (by linarith)))
  have hdist := hf.boundaryDistAtZero_ge
  have hdiv : (2 - 1) / 2 = 0 := by decide
  rw [refinedBohrRogosinskiSum_def]
  dsimp only
  rw [hdiv]
  simp only [↓reduceIte, mul_zero, zero_mul, add_zero]
  unfold phiPAlphaN2 J2Alpha at hmono_R hroot
  linarith [mul_le_mul_of_nonneg_left hlam1 hfac_lam]

/-- **Corollary 2.1(iii)** ($N = 3$): For $f \in \mathcal{P}^0_{\mathcal{H}}(\alpha)$ with
$0 \le \alpha < 1$, $\mu, \lambda \ge 0$, and $1 \le m$, we have
$S^f_{\mu, \lambda, m, 3}(z, r) \le d(f(0), \partial f(\mathbb{D}))$ for all
$|z| = r \le R^{m, 3, 1}_{1, \mu, \lambda}(\alpha)$. -/
theorem cor_2_1_N3 {α μ lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hμ : 0 ≤ μ) (hlam : 0 ≤ lam)
    {m : ℕ} (hm : 1 ≤ m) {h g : ℂ → ℂ} (hf : IsCloseToConvexPAlpha α h g)
    {z : ℂ} {r : ℝ} (hz : z ∈ sphere (0 : ℂ) r) (hr0 : 0 ≤ r)
    (hrR : r ≤ bohrRadiusPAlphaN3 m α μ lam) :
    refinedBohrRogosinskiSum h g μ lam m 3 z r ≤ boundaryDistAtZero (harmonicMap h g) := by
  obtain ⟨hR, hroot⟩ := bohrRadiusPAlphaN3_spec hm hα0 hα1 hμ hlam
  have hr1 : r < 1 := hrR.trans_lt hR.2
  have hR_phi : phiPAlpha 3 m α μ lam ((3 - 1) / 2) (bohrRadiusPAlphaN3 m α μ lam) = 0 := by
    have hdiv : (3 - 1) / 2 = 1 := by decide
    rw [hdiv, ← phiPAlphaN3_eq_phiPAlpha]
    exact hroot
  have hle0 := (nonpos_and_pos_of_strictMono_root
    (strictMonoOn_phiPAlpha (by omega : 1 ≤ 3) hm hα1 hμ hlam ((3 - 1) / 2)) hR hR_phi).1
    r ⟨hr0, hrR⟩
  have hdom := hf.refinedBohrRogosinskiSum_sub_le_phiPAlpha (m := m) hα1 hμ hlam
    (by omega : 3 ≤ 3) hz hr0 hr1
  have hdist := hf.boundaryDistAtZero_ge
  linarith

/-- **Corollary 2.1(iv)** ($N = 4$): For $f \in \mathcal{P}^0_{\mathcal{H}}(\alpha)$ with
$0 \le \alpha < 1$, $\mu, \lambda \ge 0$, and $1 \le m$, we have
$S^f_{\mu, \lambda, m, 4}(z, r) \le d(f(0), \partial f(\mathbb{D}))$ for all
$|z| = r \le R^{m, 4, 1}_{1, \mu, \lambda}(\alpha)$. -/
theorem cor_2_1_N4 {α μ lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hμ : 0 ≤ μ) (hlam : 0 ≤ lam)
    {m : ℕ} (hm : 1 ≤ m) {h g : ℂ → ℂ} (hf : IsCloseToConvexPAlpha α h g)
    {z : ℂ} {r : ℝ} (hz : z ∈ sphere (0 : ℂ) r) (hr0 : 0 ≤ r)
    (hrR : r ≤ bohrRadiusPAlphaN4 m α μ lam) :
    refinedBohrRogosinskiSum h g μ lam m 4 z r ≤ boundaryDistAtZero (harmonicMap h g) := by
  obtain ⟨hR, hroot⟩ := bohrRadiusPAlphaN4_spec hm hα0 hα1 hμ hlam
  have hr1 : r < 1 := hrR.trans_lt hR.2
  have hR_phi : phiPAlpha 4 m α μ lam ((4 - 1) / 2) (bohrRadiusPAlphaN4 m α μ lam) = 0 := by
    have hdiv : (4 - 1) / 2 = 1 := by decide
    rw [hdiv, ← phiPAlphaN4_eq_phiPAlpha]
    exact hroot
  have hle0 := (nonpos_and_pos_of_strictMono_root
    (strictMonoOn_phiPAlpha (by omega : 1 ≤ 4) hm hα1 hμ hlam ((4 - 1) / 2)) hR hR_phi).1
    r ⟨hr0, hrR⟩
  have hdom := hf.refinedBohrRogosinskiSum_sub_le_phiPAlpha (m := m) hα1 hμ hlam
    (by omega : 3 ≤ 4) hz hr0 hr1
  have hdist := hf.boundaryDistAtZero_ge
  linarith

/-! ### Exact Extremal Evaluations and Sharpness of Corollary 2.1 -/

private lemma extremalPAlpha_norm_at_real {α r : ℝ} (hα1 : α < 1) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ‖harmonicMap (extremalPAlphaFst α) extremalPAlphaSnd (r : ℂ)‖ = upperBoundPAlpha α r := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hnonneg : 0 ≤ upperBoundPAlpha α r := by
    rw [upperBoundPAlpha_eq_tsum hr0 hr1]
    exact add_nonneg hr0 (tsum_nonneg fun _ ↦ by positivity)
  have hval : harmonicMap (extremalPAlphaFst α) extremalPAlphaSnd (r : ℂ) =
      ((upperBoundPAlpha α r : ℝ) : ℂ) := by
    rw [harmonicMap_apply, upperBoundPAlpha_def]
    change extremalPAlphaFst α (r : ℂ) + starRingEnd ℂ (0 : ℂ) = _
    have hfst : extremalPAlphaFst α (r : ℂ) =
        (r : ℂ) + 2 * (1 - (α : ℂ)) * (-(r : ℂ) - Complex.log (1 - (r : ℂ))) := rfl
    rw [hfst, map_zero, add_zero]
    have hlog : Complex.log (1 - (r : ℂ)) = (Real.log (1 - r) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_log (by linarith)]
    rw [hlog]
    push_cast
    ring
  rw [hval, Complex.norm_real, Real.norm_of_nonneg hnonneg]

private lemma extremalPAlpha_coeff_norm_of_two_le {α : ℝ} (hα1 : α < 1) {n : ℕ} (hn : 2 ≤ n) :
    ‖taylorCoeffZero (extremalPAlphaFst α) n‖ + ‖taylorCoeffZero extremalPAlphaSnd n‖ =
      2 * (1 - α) / (n : ℝ) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hg0 : taylorCoeffZero extremalPAlphaSnd n = 0 := by
    change taylorCoeffZero (fun _ : ℂ ↦ (0 : ℂ)) n = 0
    simp [taylorCoeffZero_def]
  rw [taylorCoeffZero_extremalPAlphaFst_of_two_le α hn, hg0, norm_zero, add_zero,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private lemma extremalPAlpha_tail2_eq_J3Alpha {α r : ℝ} (hα1 : α < 1) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' k : ℕ, (‖taylorCoeffZero (extremalPAlphaFst α) (k + 2)‖ +
      ‖taylorCoeffZero extremalPAlphaSnd (k + 2)‖) * r ^ (k + 2)) =
    -2 * (1 - α) * J3Alpha r := by
  unfold J3Alpha
  have ht := tsum_pow_div_nat_ge_two hr0 hr1
  have heq : (∑' k : ℕ, (‖taylorCoeffZero (extremalPAlphaFst α) (k + 2)‖ +
        ‖taylorCoeffZero extremalPAlphaSnd (k + 2)‖) * r ^ (k + 2)) =
      (2 * (1 - α)) * ∑' k : ℕ, r ^ (k + 2) / ((k : ℝ) + 2) := by
    rw [← tsum_mul_left]
    congr 1; ext k
    rw [extremalPAlpha_coeff_norm_of_two_le hα1 (by omega : 2 ≤ k + 2)]
    push_cast; ring
  rw [heq, ht]
  ring

private lemma extremalPAlpha_quad_tail_zero_eq_J1Alpha {α r : ℝ} (hα1 : α < 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' k : ℕ, (‖taylorCoeffZero (extremalPAlphaFst α) (k + 0 + 1)‖ +
      ‖taylorCoeffZero extremalPAlphaSnd (k + 0 + 1)‖) ^ 2 * r ^ (2 * (k + 0 + 1))) =
    J1Alpha α r := by
  have hf := isCloseToConvexPAlpha_extremalPAlpha hα1
  have hmaj_tail : Summable (fun k : ℕ ↦
      4 * (1 - α) ^ 2 * (r ^ (2 * (k + 2)) / ((k : ℝ) + 2) ^ 2)) := by
    have hs := ((summable_nat_add_iff 1).mpr (summable_pow_sq_div_nat_sq hr0 hr1.le)).mul_left
      (4 * (1 - α) ^ 2)
    refine hs.congr fun k ↦ ?_
    push_cast; ring_nf
  have hterm_eq : ∀ k : ℕ,
      (‖taylorCoeffZero (extremalPAlphaFst α) (k + 1 + 0 + 1)‖ +
        ‖taylorCoeffZero extremalPAlphaSnd (k + 1 + 0 + 1)‖) ^ 2 * r ^ (2 * (k + 1 + 0 + 1)) =
      4 * (1 - α) ^ 2 * (r ^ (2 * (k + 2)) / ((k : ℝ) + 2) ^ 2) := by
    intro k
    have hidx : k + 1 + 0 + 1 = k + 2 := by omega
    rw [hidx, extremalPAlpha_coeff_norm_of_two_le hα1 (by omega : 2 ≤ k + 2)]
    push_cast
    rw [div_pow]; ring
  have hs_all : Summable (fun k : ℕ ↦ (‖taylorCoeffZero (extremalPAlphaFst α) (k + 0 + 1)‖ +
      ‖taylorCoeffZero extremalPAlphaSnd (k + 0 + 1)‖) ^ 2 * r ^ (2 * (k + 0 + 1))) := by
    rw [← summable_nat_add_iff 1]
    exact hmaj_tail.congr fun k ↦ (hterm_eq k).symm
  rw [← hs_all.sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one, zero_add, hf.1.taylorCoeffZero_fst_one,
    hf.1.taylorCoeffZero_snd_one, norm_one, norm_zero, add_zero, one_pow, mul_one, one_mul]
  rw [J1Alpha_eq_tsum α hr0 hr1, ← tsum_mul_left]
  congr 1
  exact tsum_congr fun k ↦ by simpa using hterm_eq k

/-- Exact evaluation of `refinedBohrRogosinskiSum` on `f_α` at `z = (r : ℂ)` for $N = 1$. -/
theorem refinedBohrRogosinskiSum_extremalPAlpha_N1 {α : ℝ} (hα1 : α < 1) (m : ℕ) (μ lam : ℝ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    refinedBohrRogosinskiSum (extremalPAlphaFst α) extremalPAlphaSnd μ lam m 1 (r : ℂ) r =
      phiPAlphaN1 m α lam r + (1 + 2 * (1 - α) * (Real.log 2 - 1)) := by
  have hf := isCloseToConvexPAlpha_extremalPAlpha hα1
  have hmaj2 : Summable (fun k : ℕ ↦ 2 * (1 - α) / ((k : ℝ) + 2) * r ^ (k + 2)) := by
    simpa [Nat.cast_ofNat] using summable_const_div_add_mul_pow (by omega : 1 ≤ 2)
      (2 * (1 - α)) hr0 hr1
  have hs1 : Summable (fun k : ℕ ↦ (‖taylorCoeffZero (extremalPAlphaFst α) (k + 1)‖ +
      ‖taylorCoeffZero extremalPAlphaSnd (k + 1)‖) * r ^ (k + 1)) := by
    rw [← summable_nat_add_iff 1]
    refine hmaj2.congr fun k ↦ ?_
    have hidx : k + 1 + 1 = k + 2 := by omega
    rw [hidx, extremalPAlpha_coeff_norm_of_two_le hα1 (by omega : 2 ≤ k + 2)]
    push_cast; rfl
  have htail1 : (∑' k : ℕ, (‖taylorCoeffZero (extremalPAlphaFst α) (k + 1)‖ +
      ‖taylorCoeffZero extremalPAlphaSnd (k + 1)‖) * r ^ (k + 1)) =
      r - 2 * (1 - α) * J3Alpha r := by
    rw [← hs1.sum_add_tsum_nat_add 1]
    simp only [Finset.sum_range_one, zero_add, hf.1.taylorCoeffZero_fst_one,
      hf.1.taylorCoeffZero_snd_one, norm_one, norm_zero, add_zero, pow_one, one_mul]
    have heq : (∑' k : ℕ, (‖taylorCoeffZero (extremalPAlphaFst α) (k + 1 + 1)‖ +
        ‖taylorCoeffZero extremalPAlphaSnd (k + 1 + 1)‖) * r ^ (k + 1 + 1)) =
        ∑' k : ℕ, (‖taylorCoeffZero (extremalPAlphaFst α) (k + 2)‖ +
          ‖taylorCoeffZero extremalPAlphaSnd (k + 2)‖) * r ^ (k + 2) := by
      congr 1
    rw [heq, extremalPAlpha_tail2_eq_J3Alpha hα1 hr0 hr1]
    ring
  rw [refinedBohrRogosinskiSum_def]
  dsimp only
  simp only [Nat.sub_self, Nat.zero_div, ↓reduceIte, mul_zero, zero_mul, add_zero]
  rw [extremalPAlpha_norm_at_real hα1 hr0 hr1, htail1,
    extremalPAlpha_quad_tail_zero_eq_J1Alpha hα1 hr0 hr1]
  unfold phiPAlphaN1 J2Alpha
  ring

/-- Exact evaluation of `refinedBohrRogosinskiSum` on `f_α` at `z = (r : ℂ)` for $N = 2$. -/
theorem refinedBohrRogosinskiSum_extremalPAlpha_N2 {α : ℝ} (hα1 : α < 1) (m : ℕ) (μ lam : ℝ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    refinedBohrRogosinskiSum (extremalPAlphaFst α) extremalPAlphaSnd μ lam m 2 (r : ℂ) r =
      phiPAlphaN2 m α lam r + (1 + 2 * (1 - α) * (Real.log 2 - 1)) := by
  have hdiv : (2 - 1) / 2 = 0 := by decide
  rw [refinedBohrRogosinskiSum_def]
  dsimp only
  rw [hdiv]
  simp only [↓reduceIte, mul_zero, zero_mul, add_zero]
  rw [extremalPAlpha_norm_at_real hα1 hr0 hr1,
    extremalPAlpha_tail2_eq_J3Alpha hα1 hr0 hr1,
    extremalPAlpha_quad_tail_zero_eq_J1Alpha hα1 hr0 hr1]
  unfold phiPAlphaN2 J2Alpha
  ring

/-- **Sharpness of Corollary 2.1(i)** ($N = 1$): $f_\alpha \in \mathcal{P}^0_{\mathcal{H}}(\alpha)$
attains equality at $r = R^{m, 1, 0}_{1, \mu, \lambda}(\alpha)$ and strictly exceeds
$d(f_\alpha(0), \partial f_\alpha(\mathbb{D}))$ for every $r \in (R, 1)$. -/
theorem sharpness_cor_2_1_N1 {α μ lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hlam : 0 ≤ lam)
    {m : ℕ} (hm : 1 ≤ m) :
    let R := bohrRadiusPAlphaN1 m α lam
    refinedBohrRogosinskiSum (extremalPAlphaFst α) extremalPAlphaSnd μ lam m 1 (R : ℂ) R =
      boundaryDistAtZero (harmonicMap (extremalPAlphaFst α) extremalPAlphaSnd) ∧
    ∀ r ∈ Ioo R 1,
      boundaryDistAtZero (harmonicMap (extremalPAlphaFst α) extremalPAlphaSnd) <
        refinedBohrRogosinskiSum (extremalPAlphaFst α) extremalPAlphaSnd μ lam m 1 (r : ℂ) r := by
  intro R
  obtain ⟨hR, hroot⟩ := bohrRadiusPAlphaN1_spec hm hα0 hα1 hlam
  have hdist := boundaryDistAtZero_extremalPAlpha hα0 hα1
  refine ⟨?_, fun r hr ↦ ?_⟩
  · rw [refinedBohrRogosinskiSum_extremalPAlpha_N1 hα1 m μ lam hR.1.le hR.2, hroot, zero_add,
      hdist]
  · have hpos := (nonpos_and_pos_of_strictMono_root
      (strictMonoOn_phiPAlphaN1 m hα1 hlam) hR hroot).2 r hr
    rw [refinedBohrRogosinskiSum_extremalPAlpha_N1 hα1 m μ lam (hR.1.trans hr.1).le hr.2, hdist]
    linarith

/-- **Sharpness of Corollary 2.1(ii)** ($N = 2$): $f_\alpha \in \mathcal{P}^0_{\mathcal{H}}(\alpha)$
attains equality at $r = R^{m, 2, 0}_{1, \mu, \lambda}(\alpha)$ and strictly exceeds
$d(f_\alpha(0), \partial f_\alpha(\mathbb{D}))$ for every $r \in (R, 1)$. -/
theorem sharpness_cor_2_1_N2 {α μ lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hlam : 0 ≤ lam)
    {m : ℕ} (hm : 1 ≤ m) :
    let R := bohrRadiusPAlphaN2 m α lam
    refinedBohrRogosinskiSum (extremalPAlphaFst α) extremalPAlphaSnd μ lam m 2 (R : ℂ) R =
      boundaryDistAtZero (harmonicMap (extremalPAlphaFst α) extremalPAlphaSnd) ∧
    ∀ r ∈ Ioo R 1,
      boundaryDistAtZero (harmonicMap (extremalPAlphaFst α) extremalPAlphaSnd) <
        refinedBohrRogosinskiSum (extremalPAlphaFst α) extremalPAlphaSnd μ lam m 2 (r : ℂ) r := by
  intro R
  obtain ⟨hR, hroot⟩ := bohrRadiusPAlphaN2_spec hm hα0 hα1 hlam
  have hdist := boundaryDistAtZero_extremalPAlpha hα0 hα1
  refine ⟨?_, fun r hr ↦ ?_⟩
  · rw [refinedBohrRogosinskiSum_extremalPAlpha_N2 hα1 m μ lam hR.1.le hR.2, hroot, zero_add,
      hdist]
  · have hpos := (nonpos_and_pos_of_strictMono_root
      (strictMonoOn_phiPAlphaN2 hm hα1 hlam) hR hroot).2 r hr
    rw [refinedBohrRogosinskiSum_extremalPAlpha_N2 hα1 m μ lam (hR.1.trans hr.1).le hr.2, hdist]
    linarith

/-- **Sharpness of Corollary 2.1(iii)** ($N = 3$):
$f_\alpha \in \mathcal{P}^0_{\mathcal{H}}(\alpha)$ attains equality at
$r = R^{m, 3, 1}_{1, \mu, \lambda}(\alpha)$ and strictly exceeds
$d(f_\alpha(0), \partial f_\alpha(\mathbb{D}))$ for every $r \in (R, 1)$. -/
theorem sharpness_cor_2_1_N3 {α μ lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hμ : 0 ≤ μ) (hlam : 0 ≤ lam) {m : ℕ} (hm : 1 ≤ m) :
    let R := bohrRadiusPAlphaN3 m α μ lam
    refinedBohrRogosinskiSum (extremalPAlphaFst α) extremalPAlphaSnd μ lam m 3 (R : ℂ) R =
      boundaryDistAtZero (harmonicMap (extremalPAlphaFst α) extremalPAlphaSnd) ∧
    ∀ r ∈ Ioo R 1,
      boundaryDistAtZero (harmonicMap (extremalPAlphaFst α) extremalPAlphaSnd) <
        refinedBohrRogosinskiSum (extremalPAlphaFst α) extremalPAlphaSnd μ lam m 3 (r : ℂ) r := by
  intro R
  obtain ⟨hR, hroot⟩ := bohrRadiusPAlphaN3_spec hm hα0 hα1 hμ hlam
  have hroot' : phiPAlpha 3 m α μ lam 1 R = 0 := by
    rw [← phiPAlphaN3_eq_phiPAlpha]; exact hroot
  have hdist := boundaryDistAtZero_extremalPAlpha hα0 hα1
  have hdiv : (3 - 1) / 2 = 1 := by decide
  refine ⟨?_, fun r hr ↦ ?_⟩
  · rw [refinedBohrRogosinskiSum_extremalPAlpha_of_three_le hα1 (by omega : 3 ≤ 3) μ lam
      hR.1.le hR.2, hdiv, hroot', zero_add, hdist]
  · have hpos := (nonpos_and_pos_of_strictMono_root
      (strictMonoOn_phiPAlpha (by omega : 1 ≤ 3) hm hα1 hμ hlam 1) hR hroot').2 r hr
    rw [refinedBohrRogosinskiSum_extremalPAlpha_of_three_le hα1 (by omega : 3 ≤ 3) μ lam
      (hR.1.trans hr.1).le hr.2, hdiv, hdist]
    linarith

/-- **Sharpness of Corollary 2.1(iv)** ($N = 4$):
$f_\alpha \in \mathcal{P}^0_{\mathcal{H}}(\alpha)$ attains equality at
$r = R^{m, 4, 1}_{1, \mu, \lambda}(\alpha)$ and strictly exceeds
$d(f_\alpha(0), \partial f_\alpha(\mathbb{D}))$ for every $r \in (R, 1)$. -/
theorem sharpness_cor_2_1_N4 {α μ lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hμ : 0 ≤ μ) (hlam : 0 ≤ lam) {m : ℕ} (hm : 1 ≤ m) :
    let R := bohrRadiusPAlphaN4 m α μ lam
    refinedBohrRogosinskiSum (extremalPAlphaFst α) extremalPAlphaSnd μ lam m 4 (R : ℂ) R =
      boundaryDistAtZero (harmonicMap (extremalPAlphaFst α) extremalPAlphaSnd) ∧
    ∀ r ∈ Ioo R 1,
      boundaryDistAtZero (harmonicMap (extremalPAlphaFst α) extremalPAlphaSnd) <
        refinedBohrRogosinskiSum (extremalPAlphaFst α) extremalPAlphaSnd μ lam m 4 (r : ℂ) r := by
  intro R
  obtain ⟨hR, hroot⟩ := bohrRadiusPAlphaN4_spec hm hα0 hα1 hμ hlam
  have hroot' : phiPAlpha 4 m α μ lam 1 R = 0 := by
    rw [← phiPAlphaN4_eq_phiPAlpha]; exact hroot
  have hdist := boundaryDistAtZero_extremalPAlpha hα0 hα1
  have hdiv : (4 - 1) / 2 = 1 := by decide
  refine ⟨?_, fun r hr ↦ ?_⟩
  · rw [refinedBohrRogosinskiSum_extremalPAlpha_of_three_le hα1 (by omega : 3 ≤ 4) μ lam
      hR.1.le hR.2, hdiv, hroot', zero_add, hdist]
  · have hpos := (nonpos_and_pos_of_strictMono_root
      (strictMonoOn_phiPAlpha (by omega : 1 ≤ 4) hm hα1 hμ hlam 1) hR hroot').2 r hr
    rw [refinedBohrRogosinskiSum_extremalPAlpha_of_three_le hα1 (by omega : 3 ≤ 4) μ lam
      (hR.1.trans hr.1).le hr.2, hdiv, hdist]
    linarith

end CorollaryPAlpha

end Papers.arxiv_2212_05710
