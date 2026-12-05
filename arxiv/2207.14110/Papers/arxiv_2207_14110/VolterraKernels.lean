module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge González-Camus, "Well-posedness for
   Cauchy fractional problems involving discrete convolution operators", arXiv:2207.14110,
   https://arxiv.org/abs/2207.14110. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_14110.ResolventKernels

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Shifted Volterra Kernel Convolution Identities via Beta-Cauchy Expansions

Shifted Volterra kernel convolution identities for Jorge González-Camus (`arXiv:2207.14110`),
in Lean with standard Lean axioms. For $b \in \ell^1(\mathbb{Z})$, $r \in \mathbb{R}$, and
$0 < \beta \le 1$, we establish Beta-function interval integrability and evaluation formulas,
prove interval integrability of $s \mapsto P_\beta(b, t - s) * S_\beta(b - r I, s)$ and
$s \mapsto P_\beta(b, t - s) * P_\beta(b - r I, s)$, and derive the four shifted Volterra
variation-of-constants kernel identities via dominated convergence of the termwise Mittag–Leffler
Cauchy product.

## Main declarations

* `intervalIntegrable_sub_rpow_mul_rpow`, `integral_sub_rpow_mul_rpow`,
  `rpow_sub_one_mul_rpow_pow`.
* `intervalIntegrable_integralResolventKernel_mul_resolventKernel`,
  `intervalIntegrable_integralResolventKernel_mul_integralResolventKernel`.
* `integral_integralResolventKernel_mul_resolventKernel_sub`,
  `integral_integralResolventKernel_mul_integralResolventKernel_sub`,
  `integral_shifted_integralResolventKernel_mul_resolventKernel_sub`,
  `integral_shifted_integralResolventKernel_mul_integralResolventKernel_sub`.

## Source correspondence

* Section 3 (`main.tex`, lines 420–472): Volterra convolution
  identities linking the unshifted and $-\rho I$-shifted resolvent families
  `resolventKernel` ($S_\beta$) and `integralResolventKernel` ($P_\beta$) needed for the
  mild-solution equivalence between `\eqref{Auxequation}` and `\eqref{fixedpointoperator}`.

## Formalization notes

* None (uses the corrected half-line resolvent definitions from `ResolventKernels`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal Interval Real

namespace Papers.arxiv_2207_14110

/-! ### 1. Beta-Integral and Power Helpers -/

private lemma geom_sum_sub_smul_one (b : ConvL1) (r : ℝ) (n : ℕ) :
    r • ∑ j ∈ Finset.range (n + 1), b ^ j * (b - r • (1 : ConvL1)) ^ (n - j) =
      b ^ (n + 1) - (b - r • (1 : ConvL1)) ^ (n + 1) := by
  set c : ConvL1 := b - r • (1 : ConvL1)
  have hbc : r • (1 : ConvL1) = b - c := by dsimp only [c]; abel
  induction n with
  | zero => simp [hbc]
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, smul_add]
    have hsplit : ∑ x ∈ Finset.range (n + 1), b ^ x * c ^ (n + 1 - x) =
        (∑ x ∈ Finset.range (n + 1), b ^ x * c ^ (n - x)) * c := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [mul_assoc, ← pow_succ,
        Nat.sub_add_comm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    have hcomm : b ^ (n + 1) * c = c * b ^ (n + 1) :=
      (((Commute.refl b).sub_right ((Commute.one_right b).smul_right r)).pow_left
        (n + 1)).eq
    rw [hsplit, ← smul_mul_assoc, ih,
      show r • b ^ (n + 1) = (b - c) * b ^ (n + 1) from by
        rw [← hbc, smul_mul_assoc, one_mul],
      sub_mul, sub_mul, ← pow_succ, ← pow_succ', hcomm]
    noncomm_ring

/-- Interval integrability of the Euler Beta kernel $s \mapsto (t - s)^{p - 1} s^{q - 1}$ on
$[0, t]$ for $p, q, t > 0$. -/
theorem intervalIntegrable_sub_rpow_mul_rpow {p q t : ℝ} (hp : 0 < p) (hq : 0 < q)
    (ht : 0 < t) :
    IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (p - 1) * s ^ (q - 1)) volume 0 t := by
  have hscaled := (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hq hp
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩).comp_mul_right (c := t⁻¹)
  rw [zero_div, div_eq_mul_inv, one_mul, inv_inv] at hscaled
  refine (hscaled.const_mul (t ^ (p - 1) * t ^ (q - 1))).congr fun s hs ↦ ?_
  rw [uIoc_of_le ht.le] at hs
  have hdiv : s * t⁻¹ ≤ 1 := (mul_inv_le_iff₀ ht).mpr (by simpa using hs.2)
  rw [mul_comm ((s * t⁻¹) ^ (q - 1)), mul_mul_mul_comm (t ^ (p - 1)) (t ^ (q - 1)),
    ← Real.mul_rpow ht.le (sub_nonneg.mpr hdiv),
    ← Real.mul_rpow ht.le (mul_nonneg hs.1.le (inv_nonneg.mpr ht.le)),
    show t * (1 - s * t⁻¹) = t - s by field_simp [ht.ne'],
    (show t * (s * t⁻¹) = s by field_simp [ht.ne'])]

/-- Euler Beta integral $\int_0^t (t - s)^{p - 1} s^{q - 1}\,\mathrm{d}s =
t^{p + q - 1} \frac{\Gamma(p)\Gamma(q)}{\Gamma(p + q)}$ for $p, q, t > 0$. -/
theorem integral_sub_rpow_mul_rpow {p q t : ℝ} (hp : 0 < p) (hq : 0 < q) (ht : 0 < t) :
    (∫ s in (0 : ℝ)..t, (t - s) ^ (p - 1) * s ^ (q - 1)) =
      t ^ (p + q - 1) * (Real.Gamma p * Real.Gamma q / Real.Gamma (p + q)) := by
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun s : ℝ ↦ (t - s) ^ (p - 1) * s ^ (q - 1)) (a := (0 : ℝ)) (b := 1) ht.ne'
  rw [mul_zero, mul_one, smul_eq_mul] at hcomp
  have hpull : (∫ u in (0 : ℝ)..1, (t - t * u) ^ (p - 1) * (t * u) ^ (q - 1)) =
      t ^ (p - 1 + (q - 1)) * ∫ u in (0 : ℝ)..1, u ^ (q - 1) * (1 - u) ^ (p - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le zero_le_one] at hu
    rw [show t - t * u = t * (1 - u) by ring, Real.mul_rpow ht.le (sub_nonneg.mpr hu.2),
      Real.mul_rpow ht.le hu.1, Real.rpow_add ht]
    ring
  rw [show ∫ s in (0 : ℝ)..t, (t - s) ^ (p - 1) * s ^ (q - 1) =
        t * ∫ u in (0 : ℝ)..1, (t - t * u) ^ (p - 1) * (t * u) ^ (q - 1) by
      rw [hcomp, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul],
    hpull, TauCeti.integral_rpow_mul_one_sub_rpow hq hp, ProbabilityTheory.beta, ← mul_assoc,
    show t * t ^ (p - 1 + (q - 1)) = t ^ (p + q - 1) from by
      calc t * t ^ (p - 1 + (q - 1))
          = t ^ (1 : ℝ) * t ^ (p - 1 + (q - 1)) := by rw [Real.rpow_one]
        _ = t ^ (p + q - 1) := by rw [← Real.rpow_add ht]; congr 1; ring,
    mul_comm (Real.Gamma q) (Real.Gamma p), add_comm q p]

/-- Power-index combination $s^{\alpha - 1} (s^\beta)^k = s^{\beta k + \alpha - 1}$ for
$s > 0$. -/
theorem rpow_sub_one_mul_rpow_pow {s α β : ℝ} (hs : 0 < s) (k : ℕ) :
    s ^ (α - 1) * (s ^ β) ^ k = s ^ (β * (k : ℝ) + α - 1) := by
  rw [← Real.rpow_natCast (s ^ β) k, ← Real.rpow_mul hs.le, ← Real.rpow_add hs]
  congr 1; ring

/-! ### 2. Interval Integrability of Kernel Convolutions -/

private lemma continuousOn_sum {α E : Type*} [TopologicalSpace α] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] {s : Set α} {ι : Type*} (t : Finset ι)
    {f : ι → α → E} (hf : ∀ i ∈ t, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert i t hi ih =>
    have hsum : (fun x ↦ ∑ j ∈ insert i t, f j x) = fun x ↦ f i x + ∑ j ∈ t, f j x :=
      funext fun x ↦ Finset.sum_insert hi
    rw [hsum]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegrable_integralResolventKernel_mul_aux (b : ConvL1) {β δ t C₂ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hδ0 : 0 < δ) (ht : 0 ≤ t) {R : ℝ → ConvL1}
    (hR_cont : ContinuousOn R (Set.Ioo 0 t))
    (hR_norm : ∀ s ∈ Set.Ioc 0 t, ‖R s‖ ≤ s ^ (δ - 1) * C₂) :
    IntervalIntegrable (fun s : ℝ ↦ integralResolventKernel b β (t - s) * R s) volume 0 t := by
  rcases ht.eq_or_lt with rfl | hpos
  · exact IntervalIntegrable.refl
  · have hcont1 : ContinuousOn (fun s : ℝ ↦ integralResolventKernel b β (t - s))
        (Set.Ioo 0 t) :=
      (continuousOn_integralResolventKernel b hβ0 hβ1).comp
        (continuousOn_const.sub continuousOn_id) fun _ hs ↦ sub_pos.mpr hs.2
    have hmeas : AEStronglyMeasurable
        (fun s : ℝ ↦ integralResolventKernel b β (t - s) * R s)
        (volume.restrict (Set.Ioc 0 t)) := by
      have hioo := (hcont1.mul hR_cont).aestronglyMeasurable (μ := volume) measurableSet_Ioo
      rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    let C : ℝ := Real.mittagLeffler β β (‖b‖ * t ^ β) * C₂
    have hdom := (intervalIntegrable_sub_rpow_mul_rpow hβ0 hδ0 hpos).const_mul C
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpos.le] at hdom ⊢
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
    have hm1 := mittagLeffler_rpow_le hβ0 hβ0 b hts (sub_le_self t hs.1.le)
    have hml0 : 0 ≤ Real.mittagLeffler β β (‖b‖ * t ^ β) :=
      (Real.mittagLeffler_pos hβ0 hβ0
        (mul_nonneg (norm_nonneg b) (Real.rpow_nonneg hpos.le β))).le
    have hker : ‖integralResolventKernel b β (t - s)‖ ≤
        (t - s) ^ (β - 1) * Real.mittagLeffler β β (‖b‖ * t ^ β) :=
      (norm_integralResolventKernel_le b hβ0 hβ1 hts).trans
        (mul_le_mul_of_nonneg_left hm1 (Real.rpow_nonneg hts _))
    refine (norm_mul_le _ _).trans ((mul_le_mul hker (hR_norm s hs) (norm_nonneg _)
      (mul_nonneg (Real.rpow_nonneg hts _) hml0)).trans_eq ?_)
    dsimp only [C]; ring

/-- Interval integrability of $s \mapsto P_\beta(b, t - s) * S_\beta(b - r I, s)$ on $[0, t]$. -/
theorem intervalIntegrable_integralResolventKernel_mul_resolventKernel (b : ConvL1) (r : ℝ)
    {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (ht : 0 ≤ t) :
    IntervalIntegrable
      (fun s : ℝ ↦ integralResolventKernel b β (t - s) * resolventKernel (b - r • 1) β s)
      volume 0 t := by
  refine intervalIntegrable_integralResolventKernel_mul_aux b hβ0 hβ1 zero_lt_one ht
    (C₂ := Real.mittagLeffler β 1 (‖b - r • 1‖ * t ^ β))
    ((continuousOn_resolventKernel (b - r • 1) hβ0 hβ1).mono fun _ hs ↦ hs.1.le)
    fun s hs ↦ ?_
  rw [sub_self, Real.rpow_zero, one_mul]
  exact (norm_resolventKernel_le (b - r • 1) hβ0 hβ1 hs.1.le).trans
    (mittagLeffler_rpow_le hβ0 zero_lt_one (b - r • 1) hs.1.le hs.2)

/-- Interval integrability of $s \mapsto P_\beta(b, t - s) * P_\beta(b - r I, s)$ on $[0, t]$. -/
theorem intervalIntegrable_integralResolventKernel_mul_integralResolventKernel
    (b : ConvL1) (r : ℝ) {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (ht : 0 ≤ t) :
    IntervalIntegrable
      (fun s : ℝ ↦
        integralResolventKernel b β (t - s) * integralResolventKernel (b - r • 1) β s)
      volume 0 t :=
  intervalIntegrable_integralResolventKernel_mul_aux b hβ0 hβ1 hβ0 ht
    ((continuousOn_integralResolventKernel (b - r • 1) hβ0 hβ1).mono fun _ hs ↦ hs.1)
    fun _ hs ↦ (norm_integralResolventKernel_le (b - r • 1) hβ0 hβ1 hs.1.le).trans
      (mul_le_mul_of_nonneg_left
        (mittagLeffler_rpow_le hβ0 hβ0 (b - r • 1) hs.1.le hs.2)
        (Real.rpow_nonneg hs.1.le _))

/-! ### 3. Shifted Volterra Kernel Convolution Identities -/

private lemma volterra_term_eq (b c : ConvL1) {β δ t s : ℝ} (hts : 0 < t - s) (hs : 0 < s)
    (j m : ℕ) :
    (((t - s) ^ (β - 1) * (Real.Gamma (β * (j : ℝ) + β))⁻¹ * ((t - s) ^ β) ^ j) • b ^ j) *
      ((s ^ (δ - 1) * (Real.Gamma (β * (m : ℝ) + δ))⁻¹ * (s ^ β) ^ m) • c ^ m) =
    ((t - s) ^ (β * ((j : ℝ) + 1) - 1) * s ^ (β * (m : ℝ) + δ - 1)) •
      (((Real.Gamma (β * (j : ℝ) + β))⁻¹ * (Real.Gamma (β * (m : ℝ) + δ))⁻¹) •
        (b ^ j * c ^ m)) := by
  rw [smul_mul_smul_comm, smul_smul]; congr 1
  calc ((t - s) ^ (β - 1) * (Real.Gamma (β * (j : ℝ) + β))⁻¹ * ((t - s) ^ β) ^ j) *
        (s ^ (δ - 1) * (Real.Gamma (β * (m : ℝ) + δ))⁻¹ * (s ^ β) ^ m)
      = ((t - s) ^ (β - 1) * ((t - s) ^ β) ^ j) * (s ^ (δ - 1) * (s ^ β) ^ m) *
          ((Real.Gamma (β * (j : ℝ) + β))⁻¹ * (Real.Gamma (β * (m : ℝ) + δ))⁻¹) := by ring
    _ = _ := by
      rw [rpow_sub_one_mul_rpow_pow hts j, rpow_sub_one_mul_rpow_pow hs m]; ring_nf

private lemma hasSum_shifted_volterra_cauchy (b : ConvL1) (r β δ t : ℝ)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hδ0 : 0 < δ) (ht : 0 < t) (R : ℝ → ConvL1)
    (hR_sum : ∀ s ∈ Set.Ioo 0 t, HasSum (fun m : ℕ ↦ (s ^ (δ - 1) *
      (Real.Gamma (β * (m : ℝ) + δ))⁻¹ * (s ^ β) ^ m) • (b - r • (1 : ConvL1)) ^ m) (R s)) :
    HasSum (fun n : ℕ ↦ (t ^ (δ - 1) * (Real.Gamma (β * ((n + 1 : ℕ) : ℝ) + δ))⁻¹ *
        (t ^ β) ^ (n + 1)) • (b ^ (n + 1) - (b - r • (1 : ConvL1)) ^ (n + 1)))
      (r • ∫ s in (0 : ℝ)..t, integralResolventKernel b β (t - s) * R s) := by
  let cA : ℕ → ℝ → ℝ := fun k s ↦
    (t - s) ^ (β - 1) * (Real.Gamma (β * (k : ℝ) + β))⁻¹ * ((t - s) ^ β) ^ k
  let cC : ℕ → ℝ → ℝ := fun m s ↦
    s ^ (δ - 1) * (Real.Gamma (β * (m : ℝ) + δ))⁻¹ * (s ^ β) ^ m
  let F : ℕ → ℝ → ConvL1 := fun n s ↦ ∑ j ∈ Finset.range (n + 1),
    (cA j s • b ^ j) * (cC (n - j) s • (b - r • (1 : ConvL1)) ^ (n - j))
  let bd : ℕ → ℝ → ℝ := fun n s ↦ ∑ j ∈ Finset.range (n + 1),
    (cA j s * ‖b‖ ^ j) * (cC (n - j) s * ‖b - r • (1 : ConvL1)‖ ^ (n - j))
  have hne_t : ∀ᵐ s ∂volume, s ≠ t := ae_iff.mpr (by simp)
  have hcAnn : ∀ j {s}, s ∈ Set.Ioo 0 t → 0 ≤ cA j s := fun j _ hs ↦ mul_nonneg (mul_nonneg
    (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
    (inv_nonneg.mpr (Real.Gamma_pos_of_pos (by positivity)).le))
    (pow_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) β) j)
  have hcCnn : ∀ m {s}, s ∈ Set.Ioo 0 t → 0 ≤ cC m s := fun m _ hs ↦ mul_nonneg (mul_nonneg
    (Real.rpow_nonneg hs.1.le _)
    (inv_nonneg.mpr (Real.Gamma_pos_of_pos (by positivity)).le))
    (pow_nonneg (Real.rpow_nonneg hs.1.le β) m)
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (Ι 0 t)) := fun n ↦ by
    rw [uIoc_of_le ht.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hp1 : ContinuousOn (fun s : ℝ ↦ (t - s) ^ (β - 1)) (Set.Ioo 0 t) :=
      (continuousOn_const.sub continuousOn_id).rpow_const fun _ hs ↦
        Or.inl (sub_pos.mpr hs.2).ne'
    have hp2 : ContinuousOn (fun s : ℝ ↦ s ^ (δ - 1)) (Set.Ioo 0 t) :=
      continuousOn_id.rpow_const fun _ hs ↦ Or.inl hs.1.ne'
    exact (continuousOn_sum (Finset.range (n + 1)) fun j _ ↦ ContinuousOn.mul
      (((hp1.mul continuousOn_const).mul
        (((continuousOn_const.sub continuousOn_id).rpow_const
          fun _ _ ↦ Or.inr hβ0.le).pow j)).smul continuousOn_const)
      (((hp2.mul continuousOn_const).mul
        ((continuousOn_id.rpow_const
          fun _ _ ↦ Or.inr hβ0.le).pow (n - j))).smul continuousOn_const)).aestronglyMeasurable
      measurableSet_Ioo
  have hAsum : ∀ s ∈ Set.Ioo 0 t, HasSum (fun k : ℕ ↦ cA k s * ‖b‖ ^ k)
      ((t - s) ^ (β - 1) * Real.mittagLeffler β β (‖b‖ * (t - s) ^ β)) := fun s _ ↦
    ((Real.hasSum_mittagLeffler hβ0 β (‖b‖ * (t - s) ^ β)).mul_left
      ((t - s) ^ (β - 1))).congr_fun fun k ↦ by
        dsimp only [cA]; rw [mul_pow, div_eq_inv_mul]; ring
  have hCsum : ∀ s ∈ Set.Ioo 0 t, HasSum (fun m : ℕ ↦ cC m s * ‖b - r • (1 : ConvL1)‖ ^ m)
      (s ^ (δ - 1) * Real.mittagLeffler β δ (‖b - r • (1 : ConvL1)‖ * s ^ β)) := fun s _ ↦
    ((Real.hasSum_mittagLeffler hβ0 δ (‖b - r • (1 : ConvL1)‖ * s ^ β)).mul_left
      (s ^ (δ - 1))).congr_fun fun m ↦ by
        dsimp only [cC]; rw [mul_pow, div_eq_inv_mul]; ring
  have hbd_hasSum : ∀ s ∈ Set.Ioo 0 t, HasSum (fun n : ℕ ↦ bd n s) (((t - s) ^ (β - 1) *
      s ^ (δ - 1)) * (Real.mittagLeffler β β (‖b‖ * (t - s) ^ β) *
        Real.mittagLeffler β δ (‖b - r • (1 : ConvL1)‖ * s ^ β))) := fun s hs ↦ by
    have h1 := hasSum_sum_range_mul_of_summable_norm
      (hAsum s hs).summable.norm (hCsum s hs).summable.norm
    rwa [(hAsum s hs).tsum_eq, (hCsum s hs).tsum_eq,
      mul_mul_mul_comm ((t - s) ^ (β - 1)) _ (s ^ (δ - 1)) _] at h1
  have hbd_int : IntervalIntegrable (fun s : ℝ ↦ ∑' n : ℕ, bd n s) volume 0 t := by
    have hcont_ml : ContinuousOn (fun s : ℝ ↦
        Real.mittagLeffler β β (‖b‖ * (t - s) ^ β) *
          Real.mittagLeffler β δ (‖b - r • (1 : ConvL1)‖ * s ^ β)) (Set.uIcc 0 t) := by
      rw [uIcc_of_le ht.le]
      exact ((Real.contDiff_mittagLeffler hβ0 β).continuous.comp_continuousOn
        (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const
          fun _ _ ↦ Or.inr hβ0.le))).mul
        ((Real.contDiff_mittagLeffler hβ0 δ).continuous.comp_continuousOn
          (continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hβ0.le)))
    have hG := (intervalIntegrable_sub_rpow_mul_rpow hβ0 hδ0 ht).mul_continuousOn hcont_ml
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le] at hG ⊢
    refine hG.congr_fun_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne_t] with s hs hst
    exact (hbd_hasSum s ⟨hs.1, lt_of_le_of_ne hs.2 hst⟩).tsum_eq.symm
  have hF_bd : ∀ n : ℕ, ∀ᵐ s ∂volume, s ∈ Ι 0 t → ‖F n s‖ ≤ bd n s := fun n ↦ by
    rw [uIoc_of_le ht.le]
    filter_upwards [hne_t] with s hst hs
    have hsoo : s ∈ Set.Ioo 0 t := ⟨hs.1, lt_of_le_of_ne hs.2 hst⟩
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ (norm_mul_le _ _).trans
      (mul_le_mul (norm_smul_pow_le (hcAnn j hsoo) b j)
        (norm_smul_pow_le (hcCnn (n - j) hsoo) (b - r • 1) (n - j))
        (norm_nonneg _) (mul_nonneg (hcAnn j hsoo) (pow_nonneg (norm_nonneg b) j))))
  have hbd_sum : ∀ᵐ s ∂volume, s ∈ Ι 0 t → Summable (fun n : ℕ ↦ bd n s) := by
    rw [uIoc_of_le ht.le]
    filter_upwards [hne_t] with s hst hs
    exact (hbd_hasSum s ⟨hs.1, lt_of_le_of_ne hs.2 hst⟩).summable
  have hF_sum : ∀ᵐ s ∂volume, s ∈ Ι 0 t →
      HasSum (fun n : ℕ ↦ F n s) (integralResolventKernel b β (t - s) * R s) := by
    rw [uIoc_of_le ht.le]
    filter_upwards [hne_t] with s hst hs
    have hsoo : s ∈ Set.Ioo 0 t := ⟨hs.1, lt_of_le_of_ne hs.2 hst⟩
    have hm := hasSum_sum_range_mul_of_summable_norm
      ((hAsum s hsoo).summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦
        norm_smul_pow_le (hcAnn k hsoo) b k)
      ((hCsum s hsoo).summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦
        norm_smul_pow_le (hcCnn m hsoo) (b - r • 1) m)
    rwa [(hasSum_integralResolventKernel b hβ0 hβ1 (sub_pos.mpr hsoo.2)).tsum_eq,
      (hR_sum s hsoo).tsum_eq] at hm
  refine ((intervalIntegral.hasSum_integral_of_dominated_convergence bd hF_meas
    hF_bd hbd_sum hbd_int hF_sum).const_smul r).congr_fun fun n ↦ ?_
  have heq_ae : ∀ j : ℕ, ∀ᵐ s ∂volume, s ∈ Ι 0 t → (cA j s • b ^ j) *
      (cC (n - j) s • (b - r • (1 : ConvL1)) ^ (n - j)) =
      ((t - s) ^ (β * ((j : ℝ) + 1) - 1) * s ^ (β * ((n - j : ℕ) : ℝ) + δ - 1)) •
        (((Real.Gamma (β * (j : ℝ) + β))⁻¹ * (Real.Gamma (β * ((n - j : ℕ) : ℝ) + δ))⁻¹) •
          (b ^ j * (b - r • 1) ^ (n - j))) := fun j ↦ by
    rw [uIoc_of_le ht.le]
    filter_upwards [hne_t] with s hst hs
    exact volterra_term_eq b (b - r • 1)
      (sub_pos.mpr (lt_of_le_of_ne hs.2 hst)) hs.1 j (n - j)
  have hF_int : ∀ j ∈ Finset.range (n + 1), IntervalIntegrable
      (fun s : ℝ ↦ (cA j s • b ^ j) * (cC (n - j) s • (b - r • (1 : ConvL1)) ^ (n - j)))
      volume 0 t := fun j _ ↦ by
    have hint_b := (intervalIntegrable_sub_rpow_mul_rpow (p := β * ((j : ℝ) + 1))
      (q := β * ((n - j : ℕ) : ℝ) + δ) (by positivity) (by positivity) ht).smul_continuousOn
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (((Real.Gamma (β * (j : ℝ) + β))⁻¹ *
        (Real.Gamma (β * ((n - j : ℕ) : ℝ) + δ))⁻¹) • (b ^ j * (b - r • 1) ^ (n - j))))
        (Set.uIcc 0 t))
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le] at hint_b ⊢
    refine hint_b.congr_fun_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (heq_ae j)] with s hs h
    exact (h (by rw [uIoc_of_le ht.le]; exact hs)).symm
  have hterm : ∀ j ∈ Finset.range (n + 1),
      (∫ s in (0 : ℝ)..t,
        (cA j s • b ^ j) * (cC (n - j) s • (b - r • (1 : ConvL1)) ^ (n - j))) =
      (t ^ (δ - 1) * (Real.Gamma (β * ((n + 1 : ℕ) : ℝ) + δ))⁻¹ * (t ^ β) ^ (n + 1)) •
        (b ^ j * (b - r • (1 : ConvL1)) ^ (n - j)) := by
    intro j hj
    have hjn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hp_pos : 0 < β * ((j : ℝ) + 1) := by positivity
    have hq_pos : 0 < β * ((n - j : ℕ) : ℝ) + δ := by positivity
    rw [intervalIntegral.integral_congr_ae (heq_ae j), intervalIntegral.integral_smul_const,
      integral_sub_rpow_mul_rpow hp_pos hq_pos ht, smul_smul]
    congr 1
    have hG1 : Real.Gamma (β * (j : ℝ) + β) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hG2 : Real.Gamma (β * ((n - j : ℕ) : ℝ) + δ) ≠ 0 :=
      (Real.Gamma_pos_of_pos hq_pos).ne'
    rw [show β * ((j : ℝ) + 1) = β * (j : ℝ) + β by ring,
      show β * (j : ℝ) + β + (β * ((n - j : ℕ) : ℝ) + δ) = β * ((n + 1 : ℕ) : ℝ) + δ by
        push_cast [hjn]; ring,
      show t ^ (β * ((n + 1 : ℕ) : ℝ) + δ - 1) = t ^ (δ - 1) * (t ^ β) ^ (n + 1) by
        rw [← Real.rpow_natCast (t ^ β) (n + 1), ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
        congr 1; ring]
    field_simp [hG1, hG2]
  rw [intervalIntegral.integral_finsetSum hF_int, Finset.sum_congr rfl hterm, ← Finset.smul_sum,
    smul_comm, geom_sum_sub_smul_one]

/-- Shifted Volterra kernel identity between `b` and `b - r • 1` for $P_\beta * S_\beta$. -/
theorem integral_integralResolventKernel_mul_resolventKernel_sub (b : ConvL1) (r : ℝ)
    {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (ht : 0 ≤ t) :
    r • ∫ s in (0 : ℝ)..t,
        integralResolventKernel b β (t - s) * resolventKernel (b - r • 1) β s =
      resolventKernel b β t - resolventKernel (b - r • 1) β t := by
  rcases ht.eq_or_lt with rfl | hpos
  · rw [intervalIntegral.integral_same, smul_zero, resolventKernel_zero b hβ0 hβ1,
      resolventKernel_zero (b - r • 1) hβ0 hβ1, sub_self]
  · have hsum := (hasSum_shifted_volterra_cauchy b r β 1 t hβ0 hβ1 zero_lt_one hpos
      (resolventKernel (b - r • 1) β) fun s _ ↦ by
        simpa only [sub_self, Real.rpow_zero, one_mul] using
          hasSum_resolventKernel (b - r • 1) hβ0 hβ1 s).congr_fun fun n ↦ by
        rw [sub_self, Real.rpow_zero, one_mul]
    have hs1 := (hasSum_nat_add_iff' 1).2 (hasSum_resolventKernel b hβ0 hβ1 t)
    have hs2 := (hasSum_nat_add_iff' 1).2 (hasSum_resolventKernel (b - r • 1) hβ0 hβ1 t)
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, zero_add,
      Real.Gamma_one, inv_one, pow_zero, mul_one, one_smul] at hs1 hs2
    have hdiff := (hs1.sub hs2).congr_fun fun n ↦ by rw [← smul_sub]
    rw [sub_sub_sub_cancel_right] at hdiff
    exact hsum.unique hdiff

/-- Shifted Volterra kernel identity between `b` and `b - r • 1` for $P_\beta * P_\beta$. -/
theorem integral_integralResolventKernel_mul_integralResolventKernel_sub (b : ConvL1) (r : ℝ)
    {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (ht : 0 < t) :
    r • ∫ s in (0 : ℝ)..t,
        integralResolventKernel b β (t - s) * integralResolventKernel (b - r • 1) β s =
      integralResolventKernel b β t - integralResolventKernel (b - r • 1) β t := by
  have hsum := hasSum_shifted_volterra_cauchy b r β β t hβ0 hβ1 hβ0 ht
    (integralResolventKernel (b - r • 1) β) fun s hs ↦
      hasSum_integralResolventKernel (b - r • 1) hβ0 hβ1 hs.1
  have hs1 := (hasSum_nat_add_iff' 1).2 (hasSum_integralResolventKernel b hβ0 hβ1 ht)
  have hs2 := (hasSum_nat_add_iff' 1).2
    (hasSum_integralResolventKernel (b - r • 1) hβ0 hβ1 ht)
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, zero_add,
    pow_zero, mul_one] at hs1 hs2
  have hdiff := (hs1.sub hs2).congr_fun fun n ↦ by rw [← smul_sub]
  rw [sub_sub_sub_cancel_right] at hdiff
  exact hsum.unique hdiff

/-- Symmetric shifted Volterra kernel identity for $P_\beta(b - r I) * S_\beta(b)$ on
$[0, t]$. -/
theorem integral_shifted_integralResolventKernel_mul_resolventKernel_sub (b : ConvL1) (r : ℝ)
    {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (ht : 0 ≤ t) :
    r • ∫ s in (0 : ℝ)..t,
        integralResolventKernel (b - r • 1) β (t - s) * resolventKernel b β s =
      resolventKernel b β t - resolventKernel (b - r • 1) β t := by
  have h :=
    integral_integralResolventKernel_mul_resolventKernel_sub (b - r • 1) (-r) hβ0 hβ1 ht
  simp only [neg_smul, sub_neg_eq_add, sub_add_cancel] at h
  have hneg := congrArg Neg.neg h
  rwa [neg_neg, neg_sub] at hneg

/-- Symmetric shifted Volterra kernel identity for $P_\beta(b - r I) * P_\beta(b)$ on
$(0, t)$. -/
theorem integral_shifted_integralResolventKernel_mul_integralResolventKernel_sub (b : ConvL1)
    (r : ℝ) {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (ht : 0 < t) :
    r • ∫ s in (0 : ℝ)..t,
        integralResolventKernel (b - r • 1) β (t - s) * integralResolventKernel b β s =
      integralResolventKernel b β t - integralResolventKernel (b - r • 1) β t := by
  have h := integral_integralResolventKernel_mul_integralResolventKernel_sub
    (b - r • 1) (-r) hβ0 hβ1 ht
  simp only [neg_smul, sub_neg_eq_add, sub_add_cancel] at h
  have hneg := congrArg Neg.neg h
  rwa [neg_neg, neg_sub] at hneg

end Papers.arxiv_2207_14110
