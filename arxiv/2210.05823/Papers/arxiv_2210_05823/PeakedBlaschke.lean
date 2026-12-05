module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Raymond Cheng and Christopher Felder,
"On Interpolation by Functions in \ell_A^p", arXiv:2210.05823 (v1),
https://arxiv.org/abs/2210.05823. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.Complex.AngularDerivative
public import PaperLib.Analysis.CoronaCauchyBeltrami.FrostmanBlaschke.Defs
public import Papers.arxiv_2210_05823.AnalyticLp

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Dyadic Band Bounds and Truncated Blaschke Peaked Systems

Dyadic shell counting, uniform separation from pseudohyperbolic separation and dyadic band bounds,
and truncated Blaschke peaked test systems with Cauchy--Poisson Taylor coefficient estimates for
Section 3 of Raymond Cheng and
Christopher Felder, *On Interpolation by Functions in $\ell_A^p$* (`arXiv:2210.05823v1`),
formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_05823.HasDyadicBandBound`: uniform cardinality bound on dyadic shells
  $t / 2 < d_j \le t$.
* `Papers.arxiv_2210_05823.sum_rpow_div_le_of_dyadicBandBound`,
  `Papers.arxiv_2210_05823.sum_div_rpow_le_of_dyadicBandBound`: two-sided power-sum bounds from a
  dyadic band bound.
* `Papers.arxiv_2210_05823.one_sub_rpow_bounds`: two-sided linear comparison
  $1 - r \le 1 - r^q \le q (1 - r)$ for $0 \le r < 1$ and $1 < q$.
* `Papers.arxiv_2210_05823.prod_pseudoHyperbolic_ge_and_isUniformlySeparated_of_dyadicBandBound`:
  uniform Blaschke-product lower bound and uniform separation from dyadic band bounds and
  pseudohyperbolic separation.
* `Papers.arxiv_2210_05823.exists_peaked_system`: truncated Blaschke peaked test functions in
  $\ell^p_A$ with exponential Taylor decay and off-diagonal pseudohyperbolic control.

## Source correspondence & errata

* `Cheng_Felder_Interpolation.tex`, Section 3 (`\label{bnd-cond}`, lines 505--523). Source
  discrepancies: None.
-/

public section

namespace Papers.arxiv_2210_05823

open Complex Filter MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal NNReal Real Topology

/-! ### Section 1: Dyadic Band Counting and Two-Sided Power Sums -/

section DyadicBands

/-- A sequence $d : \mathbb{N} \to \mathbb{R}$ satisfies a **dyadic band bound** with constant $K$
if every dyadic shell $\{j \in \mathbb{N} : t / 2 < d_j \le t\}$ ($t > 0$) has cardinality at
most $K$. -/
def HasDyadicBandBound (d : ℕ → ℝ) (K : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ F : Finset ℕ, (∀ j ∈ F, t / 2 < d j ∧ d j ≤ t) → (F.card : ℝ) ≤ K

theorem hasDyadicBandBound_def (d : ℕ → ℝ) (K : ℝ) :
    HasDyadicBandBound d K =
      (∀ t : ℝ, 0 < t → ∀ F : Finset ℕ, (∀ j ∈ F, t / 2 < d j ∧ d j ≤ t) → (F.card : ℝ) ≤ K) := by
  rfl

@[simp, grind =] theorem hasDyadicBandBound_iff {d : ℕ → ℝ} {K : ℝ} :
    HasDyadicBandBound d K ↔
      ∀ t : ℝ, 0 < t → ∀ F : Finset ℕ, (∀ j ∈ F, t / 2 < d j ∧ d j ≤ t) → (F.card : ℝ) ≤ K := by
  rfl

private lemma sum_biUnion_le_of_nonneg (s : Finset ℕ) (t : ℕ → Finset ℕ) {f : ℕ → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ s.biUnion t, f x) ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have hinter : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ ↦ hf x
    linarith

private lemma exists_mem_dyadicBand_of_gt_two_inv_pow {s x : ℝ} (hs : 0 < s) :
    ∀ N : ℕ, s * (2⁻¹ : ℝ) ^ N < x → x ≤ s →
      ∃ r < N, (s * (2⁻¹ : ℝ) ^ r) / 2 < x ∧ x ≤ s * (2⁻¹ : ℝ) ^ r
  | 0, hgt, hle => absurd (hle.trans_lt (by simpa using hgt)) (lt_irrefl _)
  | N + 1, hgt, hle => by
    by_cases hN : s * (2⁻¹ : ℝ) ^ N < x
    · obtain ⟨r, hr, h1, h2⟩ := exists_mem_dyadicBand_of_gt_two_inv_pow hs N hN hle
      exact ⟨r, Nat.lt_succ_of_lt hr, h1, h2⟩
    · refine ⟨N, Nat.lt_succ_self N, ?_, not_lt.mp hN⟩
      simpa [pow_succ, div_eq_mul_inv, mul_assoc] using hgt

/-- Upper bound on $\sum_{j \in F} (d_j / s)^\beta$ over $\{d_j \le s\}$ from a dyadic band bound
on $d$. -/
theorem sum_rpow_div_le_of_dyadicBandBound {d : ℕ → ℝ} {K β s : ℝ}
    (hd : ∀ j, 0 < d j) (hK : 0 ≤ K) (hband : HasDyadicBandBound d K)
    (hβ : 0 < β) (hs : 0 < s) (F : Finset ℕ) (hF : ∀ j ∈ F, d j ≤ s) :
    (∑ j ∈ F, (d j / s) ^ β) ≤ K / (1 - (2 : ℝ) ^ (-β)) := by
  classical
  set q₀ : ℝ := (2 : ℝ) ^ (-β)
  have hq₀_nonneg : 0 ≤ q₀ := Real.rpow_nonneg (by norm_num) _
  have hq₀_lt : q₀ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hβ)
  rcases F.eq_empty_or_nonempty with rfl | hne
  · simp [div_nonneg hK (sub_nonneg.mpr hq₀_lt.le)]
  let m : ℝ := F.inf' hne fun j ↦ d j / s
  have hm_pos : 0 < m :=
    (Finset.lt_inf'_iff hne (f := fun j ↦ d j / s)).mpr fun j _ ↦ div_pos (hd j) hs
  obtain ⟨N, hN⟩ :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num : (2⁻¹ : ℝ) < 1)).eventually (gt_mem_nhds hm_pos)).exists
  let band (r : ℕ) : Finset ℕ :=
    F.filter fun j ↦ (s * (2⁻¹ : ℝ) ^ r) / 2 < d j ∧ d j ≤ s * (2⁻¹ : ℝ) ^ r
  have hsub : F ⊆ (Finset.range N).biUnion band := fun j hj ↦ by
    have hgt : s * (2⁻¹ : ℝ) ^ N < d j := by
      have hmj : m ≤ d j / s := Finset.inf'_le (fun i ↦ d i / s) hj
      rw [mul_comm]; exact (lt_div_iff₀ hs).mp (hN.trans_le hmj)
    obtain ⟨r, hr, h1, h2⟩ := exists_mem_dyadicBand_of_gt_two_inv_pow hs N hgt (hF j hj)
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr hr, Finset.mem_filter.mpr ⟨hj, h1, h2⟩⟩
  have hnn : ∀ j : ℕ, 0 ≤ (d j / s) ^ β :=
    fun j ↦ Real.rpow_nonneg (div_nonneg (hd j).le hs.le) β
  calc ∑ j ∈ F, (d j / s) ^ β
      ≤ ∑ j ∈ (Finset.range N).biUnion band, (d j / s) ^ β :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hnn j
    _ ≤ ∑ r ∈ Finset.range N, ∑ j ∈ band r, (d j / s) ^ β :=
        sum_biUnion_le_of_nonneg (Finset.range N) band hnn
    _ ≤ ∑ r ∈ Finset.range N, K * q₀ ^ r := Finset.sum_le_sum fun r _ ↦ by
        have htr : 0 < s * (2⁻¹ : ℝ) ^ r := by positivity
        have hcard : ((band r).card : ℝ) ≤ K :=
          hband _ htr (band r) fun j hj ↦ (Finset.mem_filter.mp hj).2
        have hterm : ∀ j ∈ band r, (d j / s) ^ β ≤ q₀ ^ r := fun j hj ↦ by
          have hdj : d j / s ≤ (2⁻¹ : ℝ) ^ r :=
            (div_le_iff₀' hs).mpr (Finset.mem_filter.mp hj).2.2
          calc (d j / s) ^ β ≤ ((2⁻¹ : ℝ) ^ r) ^ β :=
                Real.rpow_le_rpow (div_nonneg (hd j).le hs.le) hdj hβ.le
            _ = q₀ ^ r := by
                dsimp [q₀]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
                  ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
                  show (2⁻¹ : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
                  ← Real.rpow_mul (by norm_num)]
                ring_nf
        calc ∑ j ∈ band r, (d j / s) ^ β
            ≤ ∑ _ ∈ band r, q₀ ^ r := Finset.sum_le_sum hterm
          _ = ((band r).card : ℝ) * q₀ ^ r := by simp
          _ ≤ K * q₀ ^ r := mul_le_mul_of_nonneg_right hcard (pow_nonneg hq₀_nonneg r)
    _ = K * ∑ r ∈ Finset.range N, q₀ ^ r := (Finset.mul_sum _ _ _).symm
    _ ≤ K * (1 - q₀)⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ hK
        rw [geom_sum_eq hq₀_lt.ne,
          show (q₀ ^ N - 1) / (q₀ - 1) = (1 - q₀ ^ N) / (1 - q₀) by
            field_simp [sub_ne_zero.mpr hq₀_lt.ne, sub_ne_zero.mpr hq₀_lt.ne']; ring,
          div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_nonneg.mpr (sub_nonneg.mpr hq₀_lt.le))
          (by linarith [pow_nonneg hq₀_nonneg N])
    _ = K / (1 - q₀) := div_eq_mul_inv _ _

/-- Upper bound on $\sum_{j \in F} (s / d_j)^\beta$ over $\{s \le d_j\}$ from a dyadic band bound
on $d$. -/
theorem sum_div_rpow_le_of_dyadicBandBound {d : ℕ → ℝ} {K β s : ℝ}
    (hd : ∀ j, 0 < d j) (hK : 0 ≤ K) (hband : HasDyadicBandBound d K)
    (hβ : 0 < β) (hs : 0 < s) (F : Finset ℕ) (hF : ∀ j ∈ F, s ≤ d j) :
    (∑ j ∈ F, (s / d j) ^ β) ≤ (2 : ℝ) ^ β * K / (1 - (2 : ℝ) ^ (-β)) := by
  classical
  set q₀ : ℝ := (2 : ℝ) ^ (-β)
  have hq₀_nonneg : 0 ≤ q₀ := Real.rpow_nonneg (by norm_num) _
  have hq₀_lt : q₀ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hβ)
  rcases F.eq_empty_or_nonempty with rfl | hne
  · simp [div_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two β) hK) (sub_nonneg.mpr hq₀_lt.le)]
  let M₀ : ℝ := F.sup' hne fun j ↦ d j / s
  obtain ⟨N, hN⟩ :=
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually
      (eventually_ge_atTop (M₀ + 1))).exists
  let band (r : ℕ) : Finset ℕ :=
    F.filter fun j ↦ (s * (2 : ℝ) ^ r) / 2 < d j ∧ d j ≤ s * (2 : ℝ) ^ r
  have hsub : F ⊆ (Finset.range (N + 1)).biUnion band := fun j hj ↦ by
    have hdj_le : d j ≤ s * (2 : ℝ) ^ N := by
      have hjM : d j / s ≤ M₀ := Finset.le_sup' (fun i ↦ d i / s) hj
      exact (div_le_iff₀' hs).mp (hjM.trans (by linarith))
    have h2N : (2 : ℝ) ^ N * (2⁻¹ : ℝ) ^ N = 1 := by rw [← mul_pow]; norm_num
    have hgt : (s * (2 : ℝ) ^ N) * (2⁻¹ : ℝ) ^ (N + 1) < d j := by
      have heq : (s * (2 : ℝ) ^ N) * (2⁻¹ : ℝ) ^ (N + 1) = s / 2 := by
        rw [pow_succ]; linear_combination (s / 2) * h2N
      linarith [hF j hj]
    obtain ⟨m, hm, h1, h2⟩ :=
      exists_mem_dyadicBand_of_gt_two_inv_pow (by positivity) (N + 1) hgt hdj_le
    have hm_le : m ≤ N := Nat.lt_succ_iff.mp hm
    have hpow_eq : (s * (2 : ℝ) ^ N) * (2⁻¹ : ℝ) ^ m = s * (2 : ℝ) ^ (N - m) := by
      rw [mul_assoc]; congr 1
      have hsplit : (2 : ℝ) ^ N = (2 : ℝ) ^ (N - m) * (2 : ℝ) ^ m := by
        rw [← pow_add, Nat.sub_add_cancel hm_le]
      have h2m : (2 : ℝ) ^ m * (2⁻¹ : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
      rw [hsplit, mul_assoc, h2m, mul_one]
    rw [hpow_eq] at h1 h2
    exact Finset.mem_biUnion.mpr ⟨N - m, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le N m)),
      Finset.mem_filter.mpr ⟨hj, h1, h2⟩⟩
  have hnn : ∀ j : ℕ, 0 ≤ (s / d j) ^ β :=
    fun j ↦ Real.rpow_nonneg (div_nonneg hs.le (hd j).le) β
  calc ∑ j ∈ F, (s / d j) ^ β
      ≤ ∑ j ∈ (Finset.range (N + 1)).biUnion band, (s / d j) ^ β :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hnn j
    _ ≤ ∑ r ∈ Finset.range (N + 1), ∑ j ∈ band r, (s / d j) ^ β :=
        sum_biUnion_le_of_nonneg (Finset.range (N + 1)) band hnn
    _ ≤ ∑ r ∈ Finset.range (N + 1), ((2 : ℝ) ^ β * K) * q₀ ^ r := Finset.sum_le_sum fun r _ ↦ by
        have htr : 0 < s * (2 : ℝ) ^ r := by positivity
        have hcard : ((band r).card : ℝ) ≤ K :=
          hband _ htr (band r) fun j hj ↦ (Finset.mem_filter.mp hj).2
        have hterm : ∀ j ∈ band r, (s / d j) ^ β ≤ (2 : ℝ) ^ β * q₀ ^ r := fun j hj ↦ by
          have hlo := (Finset.mem_filter.mp hj).2.1
          have hsd : s / d j ≤ 2 * (2⁻¹ : ℝ) ^ r := by
            rw [div_le_iff₀ (hd j)]
            have h2r : (2 : ℝ) ^ r * (2⁻¹ : ℝ) ^ r = 1 := by rw [← mul_pow]; norm_num
            have hs_eq : s = (2 * (2⁻¹ : ℝ) ^ r) * ((s * (2 : ℝ) ^ r) / 2) := by
              linear_combination -s * h2r
            nlinarith [show 0 < 2 * (2⁻¹ : ℝ) ^ r by positivity]
          calc (s / d j) ^ β ≤ (2 * (2⁻¹ : ℝ) ^ r) ^ β :=
                Real.rpow_le_rpow (div_nonneg hs.le (hd j).le) hsd hβ.le
            _ = (2 : ℝ) ^ β * q₀ ^ r := by
                rw [Real.mul_rpow zero_le_two (by positivity)]; congr 1
                dsimp [q₀]; rw [show (2⁻¹ : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
                  ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two,
                  ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
                ring_nf
        calc ∑ j ∈ band r, (s / d j) ^ β
            ≤ ∑ _ ∈ band r, (2 : ℝ) ^ β * q₀ ^ r := Finset.sum_le_sum hterm
          _ = ((band r).card : ℝ) * ((2 : ℝ) ^ β * q₀ ^ r) := by simp
          _ ≤ K * ((2 : ℝ) ^ β * q₀ ^ r) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = ((2 : ℝ) ^ β * K) * q₀ ^ r := by ring
    _ = ((2 : ℝ) ^ β * K) * ∑ r ∈ Finset.range (N + 1), q₀ ^ r := (Finset.mul_sum _ _ _).symm
    _ ≤ ((2 : ℝ) ^ β * K) * (1 - q₀)⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [geom_sum_eq hq₀_lt.ne,
          show (q₀ ^ (N + 1) - 1) / (q₀ - 1) = (1 - q₀ ^ (N + 1)) / (1 - q₀) by
            field_simp [sub_ne_zero.mpr hq₀_lt.ne, sub_ne_zero.mpr hq₀_lt.ne']; ring,
          div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_nonneg.mpr (sub_nonneg.mpr hq₀_lt.le))
          (by linarith [pow_nonneg hq₀_nonneg (N + 1)])
    _ = (2 : ℝ) ^ β * K / (1 - q₀) := div_eq_mul_inv _ _

end DyadicBands

/-! ### Section 2: Uniform Separation from Dyadic Band Bounds -/

section UniformSeparationEngine

private lemma pseudoHyperbolicExpr_symm (a b : ℂ) :
    TauCeti.pseudoHyperbolicExpr a b = TauCeti.pseudoHyperbolicExpr b a := by
  rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm,
    TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, norm_sub_rev]
  congr 1; rw [← norm_conj (1 - starRingEnd ℂ b * a)]
  simp only [map_sub, map_one, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]

private lemma exp_neg_one_sub_sq_le {γ x : ℝ} (hγ : 0 < γ) (hlo : γ ≤ x) (hhi : x ≤ 1) :
    Real.exp (-(1 - x ^ 2) / (2 * γ ^ 2)) ≤ x := by
  have hx : 0 < x := hγ.trans_le hlo
  have h1x2 : 0 ≤ 1 - x ^ 2 := by nlinarith
  have hq : (1 - x ^ 2) / x ^ 2 ≤ (1 - x ^ 2) / γ ^ 2 :=
    div_le_div_of_nonneg_left h1x2 (sq_pos_of_pos hγ) (pow_le_pow_left₀ hγ.le hlo 2)
  have hexp : 1 / x ^ 2 ≤ Real.exp ((1 - x ^ 2) / γ ^ 2) := calc
    1 / x ^ 2 = (1 - x ^ 2) / x ^ 2 + 1 := by field_simp [hx.ne']; ring
    _ ≤ Real.exp ((1 - x ^ 2) / x ^ 2) := Real.add_one_le_exp _
    _ ≤ Real.exp ((1 - x ^ 2) / γ ^ 2) := Real.exp_le_exp.mpr hq
  have hsq : Real.exp (-(1 - x ^ 2) / (2 * γ ^ 2)) ^ 2 ≤ x ^ 2 := by
    rw [sq, ← Real.exp_add, show -(1 - x ^ 2) / (2 * γ ^ 2) + -(1 - x ^ 2) / (2 * γ ^ 2) =
      -((1 - x ^ 2) / γ ^ 2) by ring, Real.exp_neg]
    exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr
      ((div_le_iff₀ (sq_pos_of_pos hx)).mp hexp |>.trans_eq (mul_comm _ _))
  exact (sq_le_sq₀ (Real.exp_nonneg _) hx.le).mp hsq

private lemma one_sub_pseudoHyperbolicExpr_sq_le {u v : ℂ}
    (hu : u ∈ ball (0 : ℂ) 1) (hv : v ∈ ball (0 : ℂ) 1) :
    1 - TauCeti.pseudoHyperbolicExpr u v ^ 2 ≤
      4 * (if 1 - ‖u‖ ≤ 1 - ‖v‖ then (1 - ‖u‖) / (1 - ‖v‖) else (1 - ‖v‖) / (1 - ‖u‖)) := by
  have hu1 : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
  have hv1 : ‖v‖ < 1 := mem_ball_zero_iff.mp hv
  have hdu : 0 < 1 - ‖u‖ := sub_pos.mpr hu1
  have hdv : 0 < 1 - ‖v‖ := sub_pos.mpr hv1
  have hden_pos := TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hu1.le hv1
  have hden_ge : max (1 - ‖u‖) (1 - ‖v‖) ≤ ‖1 - starRingEnd ℂ v * u‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ v * u)
    rw [norm_one, norm_mul, norm_conj] at htri
    exact max_le (by nlinarith [norm_nonneg u]) (by nlinarith [norm_nonneg v])
  have hid : 1 - TauCeti.pseudoHyperbolicExpr u v ^ 2 =
      (1 - ‖u‖ ^ 2) * (1 - ‖v‖ ^ 2) / ‖1 - starRingEnd ℂ v * u‖ ^ 2 := by
    rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, div_pow,
      one_sub_div (pow_ne_zero 2 hden_pos.ne'), TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub]
  have hnum : (1 - ‖u‖ ^ 2) * (1 - ‖v‖ ^ 2) ≤ 4 * (1 - ‖u‖) * (1 - ‖v‖) := by
    have h1 : 1 - ‖u‖ ^ 2 ≤ 2 * (1 - ‖u‖) := by nlinarith [norm_nonneg u]
    have h2 : 1 - ‖v‖ ^ 2 ≤ 2 * (1 - ‖v‖) := by nlinarith [norm_nonneg v]
    nlinarith [mul_le_mul h1 h2 (by nlinarith [norm_nonneg v]) (by positivity)]
  rw [hid]; split_ifs with hle
  · have hdv_le : 1 - ‖v‖ ≤ ‖1 - starRingEnd ℂ v * u‖ := (le_max_right _ _).trans hden_ge
    rw [div_le_iff₀ (pow_pos hden_pos 2)]
    have hsq : (1 - ‖v‖) ^ 2 ≤ ‖1 - starRingEnd ℂ v * u‖ ^ 2 :=
      (sq_le_sq₀ hdv.le hden_pos.le).mpr hdv_le
    calc (1 - ‖u‖ ^ 2) * (1 - ‖v‖ ^ 2) ≤ 4 * (1 - ‖u‖) * (1 - ‖v‖) := hnum
      _ = (4 * ((1 - ‖u‖) / (1 - ‖v‖))) * (1 - ‖v‖) ^ 2 := by field_simp [hdv.ne']
      _ ≤ (4 * ((1 - ‖u‖) / (1 - ‖v‖))) * ‖1 - starRingEnd ℂ v * u‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
  · have hdu_le : 1 - ‖u‖ ≤ ‖1 - starRingEnd ℂ v * u‖ := (le_max_left _ _).trans hden_ge
    rw [div_le_iff₀ (pow_pos hden_pos 2)]
    have hsq : (1 - ‖u‖) ^ 2 ≤ ‖1 - starRingEnd ℂ v * u‖ ^ 2 :=
      (sq_le_sq₀ hdu.le hden_pos.le).mpr hdu_le
    calc (1 - ‖u‖ ^ 2) * (1 - ‖v‖ ^ 2) ≤ 4 * (1 - ‖u‖) * (1 - ‖v‖) := hnum
      _ = (4 * ((1 - ‖v‖) / (1 - ‖u‖))) * (1 - ‖u‖) ^ 2 := by field_simp [hdu.ne']
      _ ≤ (4 * ((1 - ‖v‖) / (1 - ‖u‖))) * ‖1 - starRingEnd ℂ v * u‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)

private lemma multipliable_and_le_tprod_of_forall_finset {ι : Type*} {r : ι → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hr1 : ∀ i, r i ≤ 1) (hF : ∀ s : Finset ι, δ ≤ ∏ i ∈ s, r i) :
    Multipliable r ∧ δ ≤ ∏' i, r i := by
  have hr_pos : ∀ i, 0 < r i := fun i ↦ hδ.trans_le (by simpa using hF {i})
  have hu_sum : Summable (fun i ↦ -Real.log (r i)) :=
    summable_of_sum_le (fun i ↦ neg_nonneg.mpr (Real.log_nonpos (hr_pos i).le (hr1 i)))
      (c := -Real.log δ) fun s ↦ by
      have hlog := Real.log_le_log hδ (hF s)
      rw [Real.log_prod (fun i _ ↦ (hr_pos i).ne')] at hlog; rw [Finset.sum_neg_distrib]; linarith
  have hprod : HasProd r (Real.exp (-∑' i, -Real.log (r i))) := by
    have hexp := (Real.continuous_exp.tendsto _).comp hu_sum.neg.hasSum
    rw [tsum_neg] at hexp; refine hexp.congr fun s ↦ ?_; dsimp only [Function.comp_def]
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [neg_neg, Real.exp_log (hr_pos i)]
  exact ⟨hprod.multipliable, (ge_of_tendsto hprod (Filter.Eventually.of_forall hF)).trans_eq
    hprod.tprod_eq.symm⟩

/-- Uniform finite Blaschke-product lower bound and uniform separation of $z : \mathbb{N} \to
B(0, 1)$ from a dyadic band bound on $1 - \|z_k\|$ and pairwise pseudohyperbolic separation. -/
theorem prod_pseudoHyperbolic_ge_and_isUniformlySeparated_of_dyadicBandBound
    {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) {K γ : ℝ} (hK : 0 < K) (hγ : 0 < γ)
    (hband : HasDyadicBandBound (fun k ↦ 1 - ‖z k‖) K)
    (hsep : ∀ j k : ℕ, j ≠ k → γ ≤ TauCeti.pseudoHyperbolicExpr (z j) (z k)) :
    (∀ (k : ℕ) (S : Finset ℕ), k ∉ S →
      Real.exp (-12 * K / γ ^ 2) ≤ ∏ j ∈ S, TauCeti.pseudoHyperbolicExpr (z j) (z k)) ∧
    Complex.IsUniformlySeparatedSeq z := by
  classical
  let d : ℕ → ℝ := fun k ↦ 1 - ‖z k‖
  have hd_pos : ∀ k, 0 < d k := fun k ↦ sub_pos.mpr (mem_ball_zero_iff.mp (hz k))
  have hfin_bound : ∀ (k : ℕ) (S : Finset ℕ), k ∉ S →
      Real.exp (-12 * K / γ ^ 2) ≤ ∏ j ∈ S, TauCeti.pseudoHyperbolicExpr (z j) (z k) :=
    fun k S hkS ↦ by
      let S_le := S.filter fun j ↦ d j ≤ d k
      let S_gt := S.filter fun j ↦ ¬ d j ≤ d k
      have h1 : ∑ j ∈ S_le, d j / d k ≤ 2 * K := by
        have h := sum_rpow_div_le_of_dyadicBandBound hd_pos hK.le hband zero_lt_one (hd_pos k) S_le
          fun j hj ↦ (Finset.mem_filter.mp hj).2
        simp only [Real.rpow_one, show (1 : ℝ) - (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 by norm_num] at h
        linarith
      have h2 : ∑ j ∈ S_gt, d k / d j ≤ 4 * K := by
        have h := sum_div_rpow_le_of_dyadicBandBound hd_pos hK.le hband zero_lt_one (hd_pos k) S_gt
          fun j hj ↦ le_of_not_ge (Finset.mem_filter.mp hj).2
        simp only [Real.rpow_one, show (1 : ℝ) - (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 by norm_num] at h
        linarith
      have hsum_def : ∑ j ∈ S, (1 - TauCeti.pseudoHyperbolicExpr (z j) (z k) ^ 2) ≤ 24 * K := by
        calc ∑ j ∈ S, (1 - TauCeti.pseudoHyperbolicExpr (z j) (z k) ^ 2)
            ≤ ∑ j ∈ S, 4 * (if d j ≤ d k then d j / d k else d k / d j) :=
              Finset.sum_le_sum fun j _ ↦ one_sub_pseudoHyperbolicExpr_sq_le (hz j) (hz k)
          _ = 4 * ((∑ j ∈ S_le, d j / d k) + (∑ j ∈ S_gt, d k / d j)) := by
              rw [← Finset.mul_sum]; congr 1
              rw [← Finset.sum_filter_add_sum_filter_not S (fun j ↦ d j ≤ d k)]
              congr 1
              · exact Finset.sum_congr rfl fun j hj ↦ ite_eq_left_iff.mpr fun hnot ↦
                  absurd (Finset.mem_filter.mp hj).2 hnot
              · exact Finset.sum_congr rfl fun j hj ↦ ite_eq_right_iff.mpr fun hle ↦
                  absurd hle (Finset.mem_filter.mp hj).2
          _ ≤ 4 * (2 * K + 4 * K) := by linarith
          _ = 24 * K := by ring
      have hexp_prod : Real.exp (-(∑ j ∈ S, (1 - TauCeti.pseudoHyperbolicExpr (z j) (z k) ^ 2)) /
          (2 * γ ^ 2)) ≤ ∏ j ∈ S, TauCeti.pseudoHyperbolicExpr (z j) (z k) := by
        have hsum_eq :
            -(∑ j ∈ S, (1 - TauCeti.pseudoHyperbolicExpr (z j) (z k) ^ 2)) / (2 * γ ^ 2) =
              ∑ j ∈ S, -(1 - TauCeti.pseudoHyperbolicExpr (z j) (z k) ^ 2) / (2 * γ ^ 2) := by
          simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.sum_neg_distrib]
        rw [hsum_eq, Real.exp_sum]
        refine Finset.prod_le_prod₀ (fun _ _ ↦ Real.exp_nonneg _) fun j hj ↦ ?_
        have hjk : j ≠ k := fun heq ↦ hkS (heq ▸ hj)
        exact exp_neg_one_sub_sq_le hγ (hsep j k hjk)
          (TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one
            (mem_ball_zero_iff.mp (hz j)) (mem_ball_zero_iff.mp (hz k))).le
      refine (Real.exp_le_exp.mpr ?_).trans hexp_prod
      rw [div_le_div_iff₀ (sq_pos_of_pos hγ) (mul_pos zero_lt_two (sq_pos_of_pos hγ))]
      nlinarith [sq_pos_of_pos hγ]
  refine ⟨hfin_bound, hz, Real.exp (-12 * K / γ ^ 2), Real.exp_pos _, fun k ↦ ?_⟩
  refine multipliable_and_le_tprod_of_forall_finset (Real.exp_pos _)
    (fun j ↦ (TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one
      (mem_ball_zero_iff.mp (hz j.1)) (mem_ball_zero_iff.mp (hz k))).le) fun F ↦ ?_
  let S : Finset ℕ := F.map ⟨Subtype.val, Subtype.val_injective⟩
  have hkS : k ∉ S := fun hk ↦ by
    obtain ⟨j, hj, hjk⟩ := Finset.mem_map.mp hk; exact j.2 hjk
  simpa [S] using hfin_bound k S hkS

end UniformSeparationEngine

/-! ### Section 3: Truncated Blaschke Peaked System and Cauchy--Poisson Coefficient Bound -/

section PeakedSystem

private lemma norm_maclaurinCoeff_le_circleAverage {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (closedBall (0 : ℂ) R)) (n : ℕ) :
    ‖(n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0‖ ≤
      ((2 * Real.pi)⁻¹ * ∫ θ : ℝ in 0..2 * Real.pi, ‖f (circleMap 0 R θ)‖) * R⁻¹ ^ n := by
  let R₀ : ℝ≥0 := ⟨R, hR.le⟩
  obtain ⟨r, hFP⟩ := (hf.hasFPowerSeriesOnBall (R := R₀) hR).hasFPowerSeriesAt
  have hfact := hFP.factorial_smul (1 : ℂ) n
  simp only [nsmul_eq_mul, ← iteratedDeriv_eq_iteratedFDeriv] at hfact
  have hcoeff : (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 =
      cauchyPowerSeries f 0 R n (fun _ ↦ 1) := by
    rw [← hfact, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero)]; rfl
  rw [hcoeff]
  calc ‖cauchyPowerSeries f 0 R n (fun _ ↦ 1)‖
      ≤ ‖cauchyPowerSeries f 0 R n‖ * ∏ _ : Fin n, ‖(1 : ℂ)‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
    _ = ‖cauchyPowerSeries f 0 R n‖ := by simp
    _ ≤ ((2 * Real.pi)⁻¹ * ∫ θ : ℝ in 0..2 * Real.pi, ‖f (circleMap 0 R θ)‖) * |R|⁻¹ ^ n :=
        norm_cauchyPowerSeries_le f 0 R n
    _ = ((2 * Real.pi)⁻¹ * ∫ θ : ℝ in 0..2 * Real.pi, ‖f (circleMap 0 R θ)‖) * R⁻¹ ^ n := by
        rw [abs_of_pos hR]

private lemma circleAverage_inv_norm_one_sub_mul_sq {u : ℂ} (hu : ‖u‖ < 1) :
    (2 * Real.pi)⁻¹ * (∫ θ : ℝ in 0..2 * Real.pi, (‖1 - u * circleMap 0 1 θ‖ ^ 2)⁻¹) =
      (1 - ‖u‖ ^ 2)⁻¹ := by
  have hw : starRingEnd ℂ u ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, norm_conj]; exact hu
  have hp := congrArg Complex.re <|
    (diffContOnCl_const (c := (1 : ℂ))).circleAverage_poissonKernel_smul'
      (c := (0 : ℂ)) (R := 1) hw
  rw [Real.circleAverage_def, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.one_re,
    ← Complex.reCLM_apply] at hp
  have hint : IntervalIntegrable
      (fun θ : ℝ ↦ ((‖circleMap 0 1 θ - 0‖ ^ 2 - ‖starRingEnd ℂ u - 0‖ ^ 2) /
        ‖circleMap 0 1 θ - 0 - (starRingEnd ℂ u - 0)‖ ^ 2) • (1 : ℂ)) volume 0 (2 * Real.pi) := by
    refine Continuous.intervalIntegrable ?_ _ _
    have hcm : Continuous (circleMap (0 : ℂ) 1) := continuous_circleMap 0 1
    refine Continuous.smul (Continuous.div
      ((((hcm.sub continuous_const).norm.pow 2).sub continuous_const))
      (((hcm.sub continuous_const).sub continuous_const).norm.pow 2) fun θ ↦ ?_) continuous_const
    have hne : circleMap 0 1 θ - starRingEnd ℂ u ≠ 0 := by
      intro h0
      have h1 : ‖circleMap 0 1 θ‖ = ‖starRingEnd ℂ u‖ := congrArg norm (sub_eq_zero.mp h0)
      simp at h1; linarith
    simpa [sub_zero] using pow_ne_zero 2 hne
  rw [← Complex.reCLM.intervalIntegral_comp_comm hint] at hp
  have hcongr : ∀ θ : ℝ,
      Complex.reCLM (((‖circleMap 0 1 θ - 0‖ ^ 2 - ‖starRingEnd ℂ u - 0‖ ^ 2) /
        ‖circleMap 0 1 θ - 0 - (starRingEnd ℂ u - 0)‖ ^ 2) • (1 : ℂ)) =
      (1 - ‖u‖ ^ 2) * (‖1 - u * circleMap 0 1 θ‖ ^ 2)⁻¹ := fun θ ↦ by
    set ζ := circleMap 0 1 θ
    have hζ : ‖ζ‖ = 1 := by simp [ζ]
    have hden : ‖ζ - starRingEnd ℂ u‖ = ‖1 - u * ζ‖ := by
      have hid : 1 - u * ζ = ζ * starRingEnd ℂ (ζ - starRingEnd ℂ u) := by
        rw [map_sub, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_sub,
          mul_comm ζ (starRingEnd ℂ ζ), Complex.conj_mul', hζ]
        push_cast; ring
      rw [hid, norm_mul, hζ, one_mul, norm_conj]
    simp only [Complex.reCLM_apply, Complex.real_smul, Complex.ofReal_re,
      mul_one, sub_zero, hζ, one_pow, norm_conj, hden, div_eq_mul_inv]
  simp_rw [hcongr, intervalIntegral.integral_const_mul] at hp
  have h1u : 1 - ‖u‖ ^ 2 ≠ 0 := (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hu).ne'
  exact eq_inv_of_mul_eq_one_right (by linear_combination hp)

/-- Two-sided linear comparison $1 - r \le 1 - r^q \le q (1 - r)$ for $0 \le r < 1$ and $1 < q$. -/
theorem one_sub_rpow_bounds {r q : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hq : 1 < q) :
    1 - r ≤ 1 - r ^ q ∧ 1 - r ^ q ≤ q * (1 - r) := by
  refine ⟨by linarith [Real.rpow_le_self_of_le_one hr0 hr1.le hq.le], ?_⟩
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ q) (Icc r 1) :=
    (Real.continuous_rpow_const (zero_lt_one.trans hq).le).continuousOn
  have hdiff : ∀ t ∈ Ioo r 1, HasDerivAt (fun x : ℝ ↦ x ^ q) (q * t ^ (q - 1)) t :=
    fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (hr0.trans_lt ht.1).ne')
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ q) _ hr1 hcont hdiff
  rw [Real.one_rpow, eq_div_iff (sub_pos.mpr hr1).ne'] at hslope
  have hc_le : c ^ (q - 1) ≤ 1 :=
    Real.rpow_le_one (hr0.trans hc.1.le) hc.2.le (sub_nonneg.mpr hq.le)
  linarith [mul_le_mul_of_nonneg_left hc_le (zero_lt_one.trans hq).le,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_le (zero_lt_one.trans hq).le)
      (sub_nonneg.mpr hr1.le)]

/-- Existence of a truncated Blaschke peaked test system $(h_k)$ in $\ell^p_A$ normalized on the
diagonal by $(1 - \|z_k\|^q)^{1/q}$, vanishing on $\{1 - \|z_k\| \le (1 - \|z_j\|) / \varepsilon\}$,
and satisfying Cauchy--Poisson Taylor decay and off-diagonal pseudohyperbolic bounds. -/
theorem exists_peaked_system {p q : ℝ} (hpq : p.HolderConjugate q)
    {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) {K γ : ℝ} (hK : 0 < K) (hγ : 0 < γ)
    (hband : HasDyadicBandBound (fun k ↦ 1 - ‖z k‖) K)
    (hsep : ∀ j k : ℕ, j ≠ k → γ ≤ TauCeti.pseudoHyperbolicExpr (z j) (z k)) :
    ∃ C_err : ℝ, 0 < C_err ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
      ∃ (h : ℕ → LpAnalytic p) (C_coeff : ℝ), 0 < C_coeff ∧
        (∀ k n : ℕ, ‖(h k).coeff n‖ ≤
          C_coeff * (1 - ‖z k‖) ^ (1 / p) * (1 + (ε / 2) * (1 - ‖z k‖))⁻¹ ^ n) ∧
        (∀ k : ℕ, h k (z k) * (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) : ℂ) = 1) ∧
        (∀ j k : ℕ, j ≠ k → 1 - ‖z k‖ ≤ (1 - ‖z j‖) / ε → h k (z j) = 0) ∧
        (∀ j k : ℕ, j ≠ k → (1 - ‖z j‖) / ε < 1 - ‖z k‖ →
          ‖h k (z j) * (((1 - ‖z j‖ ^ q) ^ (1 / q) : ℝ) : ℂ)‖ ≤
            C_err * ((1 - ‖z j‖) / (1 - ‖z k‖)) ^ (1 / q)) := by
  classical
  have hp : 1 < p := hpq.lt
  have hq : 1 < q := hpq.symm.lt
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  let _ : Fact (1 ≤ p) := ⟨hp.le⟩
  refine ⟨4 * q ^ (1 / q) * Real.exp (12 * K / γ ^ 2), by positivity, fun {ε} hε0 hε1 ↦ ?_⟩
  let d : ℕ → ℝ := fun k ↦ 1 - ‖z k‖
  have hd_pos : ∀ k, 0 < d k := fun k ↦ sub_pos.mpr (mem_ball_zero_iff.mp (hz k))
  have hd_le1 : ∀ k, d k ≤ 1 := fun k ↦ by linarith [norm_nonneg (z k)]
  obtain ⟨hfin_prod, hsep_seq⟩ :=
    prod_pseudoHyperbolic_ge_and_isUniformlySeparated_of_dyadicBandBound hz hK hγ hband hsep
  have hblasch := hsep_seq.isBlaschkeSeq
  set δ : ℝ := Real.exp (-12 * K / γ ^ 2)
  have hδ : 0 < δ := Real.exp_pos _
  let b_fac : ℂ → ℂ → ℂ := fun a w ↦ (a - w) / (1 - starRingEnd ℂ a * w)
  have hex_k : ∀ k : ℕ, ∃ hk : LpAnalytic p,
      (∀ n : ℕ, ‖hk.coeff n‖ ≤
        (8 * Real.exp (24 * K + 12 * K / γ ^ 2)) * d k ^ (1 / p) *
          (1 + (ε / 2) * d k)⁻¹ ^ n) ∧
      hk (z k) * (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) : ℂ) = 1 ∧
      (∀ j : ℕ, j ≠ k → d k ≤ d j / ε → hk (z j) = 0) ∧
      (∀ j : ℕ, j ≠ k → d j / ε < d k →
        ‖hk (z j) * (((1 - ‖z j‖ ^ q) ^ (1 / q) : ℝ) : ℂ)‖ ≤
          (4 * q ^ (1 / q) * Real.exp (12 * K / γ ^ 2)) * (d j / d k) ^ (1 / q)) := fun k ↦ by
    have hfin_Sk : {j : ℕ | j ≠ k ∧ ε * d k ≤ d j}.Finite := by
      have hev := hblasch.2.tendsto_cofinite_zero.eventually (gt_mem_nhds (mul_pos hε0 (hd_pos k)))
      exact (Filter.eventually_cofinite.mp hev).subset fun j hj hlt ↦ not_lt.mpr hj.2 hlt
    let S_k : Finset ℕ := hfin_Sk.toFinset
    have hmem_Sk : ∀ j : ℕ, j ∈ S_k ↔ j ≠ k ∧ ε * d k ≤ d j := fun j ↦ hfin_Sk.mem_toFinset
    let R_k : ℝ := 1 + (ε / 2) * d k
    have hRk_gt1 : 1 < R_k := by dsimp [R_k]; linarith [mul_pos (half_pos hε0) (hd_pos k)]
    have hRk_lt2 : R_k < 2 := by dsimp [R_k]; nlinarith [hd_le1 k]
    have hRk_quad : (1 - d k) * R_k ≤ 1 - d k / 2 := by
      have hεd : (ε / 2) * d k ≤ d k / 2 := by nlinarith [hd_pos k]
      have hsq : 0 ≤ (ε / 2) * (d k * d k) :=
        mul_nonneg (half_pos hε0).le (mul_nonneg (hd_pos k).le (hd_pos k).le)
      dsimp [R_k]; linarith
    have hden_Sk : ∀ j ∈ S_k, ∀ w ∈ closedBall (0 : ℂ) R_k,
        d j / 2 ≤ ‖1 - starRingEnd ℂ (z j) * w‖ := fun j hj w hw ↦ by
      have hdj_ge : ε * d k ≤ d j := ((hmem_Sk j).mp hj).2
      have hw_le : ‖w‖ ≤ R_k := mem_closedBall_zero_iff.mp hw
      have htri := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ (z j) * w)
      rw [norm_one, norm_mul, norm_conj] at htri
      have hprod_le : ‖z j‖ * ‖w‖ ≤ (1 - d j) * R_k := mul_le_mul
        (by dsimp [d]; ring_nf; exact le_rfl) hw_le (norm_nonneg w) (sub_nonneg.mpr (hd_le1 j))
      have hquad : (1 - d j) * R_k ≤ 1 - d j / 2 := by
        have hpos_prod : 0 ≤ (ε / 2) * (d j * d k) :=
          mul_nonneg (half_pos hε0).le (mul_nonneg (hd_pos j).le (hd_pos k).le)
        dsimp [R_k]; linarith
      linarith
    let P_k : ℂ → ℂ := fun w ↦ ∏ j ∈ S_k, b_fac (z j) w
    have hPk_diff : DifferentiableOn ℂ P_k (closedBall (0 : ℂ) R_k) :=
      DifferentiableOn.fun_finsetProd fun j hj ↦
        ((differentiableOn_const (z j)).sub differentiableOn_id).div
          ((differentiableOn_const 1).sub ((differentiableOn_const _).mul differentiableOn_id))
          fun w hw ↦ norm_pos_iff.mp ((half_pos (hd_pos j)).trans_le (hden_Sk j hj w hw))
    have hPk_bound : ∀ w ∈ closedBall (0 : ℂ) R_k, ‖P_k w‖ ≤ Real.exp (24 * K) := fun w hw ↦ by
      have hfac_le : ∀ j ∈ S_k, ‖b_fac (z j) w‖ ≤ Real.exp (6 * (ε * d k / d j)) := fun j hj ↦ by
        have hden_ge := hden_Sk j hj w hw
        have hden_pos : 0 < ‖1 - starRingEnd ℂ (z j) * w‖ := (half_pos (hd_pos j)).trans_le hden_ge
        have hdef := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub w (z j)
        rw [norm_sub_rev w (z j)] at hdef
        have hw_sq : ‖w‖ ^ 2 - 1 ≤ 3 * ((ε / 2) * d k) := by
          have hw_le : ‖w‖ ≤ R_k := mem_closedBall_zero_iff.mp hw
          have hsq_le : ‖w‖ ^ 2 ≤ R_k ^ 2 := (sq_le_sq₀ (norm_nonneg w) (by linarith)).mpr hw_le
          have hRk_eq : R_k ^ 2 - 1 ≤ 3 * ((ε / 2) * d k) := by
            have hsmall : (ε / 2) * d k ≤ 1 := by nlinarith [hε0, hε1, hd_pos k, hd_le1 k]
            have ht_nn : 0 ≤ (ε / 2) * d k := mul_nonneg (half_pos hε0).le (hd_pos k).le
            dsimp [R_k]; nlinarith
          linarith
        have hzj_sq : 1 - ‖z j‖ ^ 2 ≤ 2 * d j := by
          have := mem_ball_zero_iff.mp (hz j); dsimp [d]; nlinarith [norm_nonneg (z j)]
        have hquot_nn : 0 ≤ 12 * (ε * d k / d j) :=
          mul_nonneg (by norm_num) (div_nonneg (mul_nonneg hε0.le (hd_pos k).le) (hd_pos j).le)
        have hnum_le : ‖z j - w‖ ^ 2 ≤
            ‖1 - starRingEnd ℂ (z j) * w‖ ^ 2 * (1 + 12 * (ε * d k / d j)) := by
          have hdiff_le : (‖w‖ ^ 2 - 1) * (1 - ‖z j‖ ^ 2) ≤ (3 * ((ε / 2) * d k)) * (2 * d j) := by
            have h1zj_nn : 0 ≤ 1 - ‖z j‖ ^ 2 :=
              (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp (hz j))).le
            have hrhs_nn : 0 ≤ (3 * ((ε / 2) * d k)) * (2 * d j) :=
              mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (half_pos hε0).le (hd_pos k).le))
                (mul_nonneg zero_le_two (hd_pos j).le)
            rcases le_or_gt (‖w‖ ^ 2 - 1) 0 with hle | hgt
            · exact (mul_nonpos_of_nonpos_of_nonneg hle h1zj_nn).trans hrhs_nn
            · exact mul_le_mul hw_sq hzj_sq h1zj_nn (by linarith)
          have hden_sq : (d j / 2) ^ 2 ≤ ‖1 - starRingEnd ℂ (z j) * w‖ ^ 2 :=
            (sq_le_sq₀ (half_pos (hd_pos j)).le hden_pos.le).mpr hden_ge
          have hquot_le : (3 * ((ε / 2) * d k)) * (2 * d j) ≤
              ‖1 - starRingEnd ℂ (z j) * w‖ ^ 2 * (12 * (ε * d k / d j)) := by
            calc (3 * ((ε / 2) * d k)) * (2 * d j)
                = ((d j / 2) ^ 2) * (12 * (ε * d k / d j)) := by
                    field_simp [(hd_pos j).ne']; ring
              _ ≤ ‖1 - starRingEnd ℂ (z j) * w‖ ^ 2 * (12 * (ε * d k / d j)) :=
                    mul_le_mul_of_nonneg_right hden_sq hquot_nn
          linarith
        have hsq_bound : ‖b_fac (z j) w‖ ^ 2 ≤ Real.exp (6 * (ε * d k / d j)) ^ 2 := by
          dsimp [b_fac]; rw [norm_div, div_pow, div_le_iff₀ (pow_pos hden_pos 2)]
          calc ‖z j - w‖ ^ 2
              ≤ ‖1 - starRingEnd ℂ (z j) * w‖ ^ 2 * (1 + 12 * (ε * d k / d j)) := hnum_le
            _ ≤ ‖1 - starRingEnd ℂ (z j) * w‖ ^ 2 * Real.exp (12 * (ε * d k / d j)) :=
                mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (12 * (ε * d k / d j))])
                  (sq_nonneg _)
            _ = Real.exp (6 * (ε * d k / d j)) ^ 2 * ‖1 - starRingEnd ℂ (z j) * w‖ ^ 2 := by
                rw [sq (Real.exp _), ← Real.exp_add,
                  show 6 * (ε * d k / d j) + 6 * (ε * d k / d j) = 12 * (ε * d k / d j) by ring,
                  mul_comm]
        exact (sq_le_sq₀ (norm_nonneg _) (Real.exp_nonneg _)).mp hsq_bound
      have hsum_Sk : ∑ j ∈ S_k, ε * d k / d j ≤ 4 * K := by
        have h := sum_div_rpow_le_of_dyadicBandBound hd_pos hK.le hband zero_lt_one
          (mul_pos hε0 (hd_pos k)) S_k fun j hj ↦ ((hmem_Sk j).mp hj).2
        simp only [Real.rpow_one, show (1 : ℝ) - (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 by norm_num] at h
        linarith
      have hprod_exp : ∏ j ∈ S_k, ‖b_fac (z j) w‖ ≤ ∏ j ∈ S_k, Real.exp (6 * (ε * d k / d j)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j hj ↦ hfac_le j hj
      calc ‖P_k w‖ = ∏ j ∈ S_k, ‖b_fac (z j) w‖ := norm_prod _ _
        _ ≤ ∏ j ∈ S_k, Real.exp (6 * (ε * d k / d j)) := hprod_exp
        _ = Real.exp (6 * ∑ j ∈ S_k, ε * d k / d j) := by rw [← Real.exp_sum, Finset.mul_sum]
        _ ≤ Real.exp (24 * K) := Real.exp_le_exp.mpr (by linarith)
    have hk_not_Sk : k ∉ S_k := fun hk ↦ ((hmem_Sk k).mp hk).1 rfl
    have hPk_zk_norm : δ ≤ ‖P_k (z k)‖ := by
      have heq : ‖P_k (z k)‖ = ∏ j ∈ S_k, TauCeti.pseudoHyperbolicExpr (z j) (z k) := by
        dsimp [P_k]; rw [norm_prod]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        dsimp [b_fac]; rw [norm_div, norm_sub_rev,
          ← TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, pseudoHyperbolicExpr_symm]
      rw [heq]; exact hfin_prod k S_k hk_not_Sk
    have hPk_zk_ne : P_k (z k) ≠ 0 := norm_pos_iff.mp (hδ.trans_le hPk_zk_norm)
    have h1zkq_pos : 0 < 1 - ‖z k‖ ^ q := (hd_pos k).trans_le
      (one_sub_rpow_bounds (norm_nonneg (z k)) (mem_ball_zero_iff.mp (hz k)) hq).1
    let c_k : ℂ := (((1 - ‖z k‖ ^ q) ^ (-(1 / q)) : ℝ) : ℂ) * (P_k (z k))⁻¹ *
      ((((1 - ‖z k‖ ^ 2) ^ 2 : ℝ) : ℂ))
    have hdk_rpow_nn : 0 ≤ d k ^ (-(1 / q)) := Real.rpow_nonneg (hd_pos k).le _
    have hck_norm : ‖c_k‖ ≤ d k ^ (-(1 / q)) * δ⁻¹ * (4 * d k ^ 2) := by
      dsimp [c_k]
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_of_nonneg (Real.rpow_nonneg h1zkq_pos.le _),
        Complex.norm_of_nonneg (sq_nonneg _)]
      have h1 : (1 - ‖z k‖ ^ q) ^ (-(1 / q)) ≤ d k ^ (-(1 / q)) := by
        rw [Real.rpow_neg h1zkq_pos.le, Real.rpow_neg (hd_pos k).le]
        exact inv_anti₀ (Real.rpow_pos_of_pos (hd_pos k) _)
          (Real.rpow_le_rpow (hd_pos k).le
            (one_sub_rpow_bounds (norm_nonneg (z k)) (mem_ball_zero_iff.mp (hz k)) hq).1
            (by positivity))
      have h2 : ‖P_k (z k)‖⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ hPk_zk_norm
      have h3 : (1 - ‖z k‖ ^ 2) ^ 2 ≤ 4 * d k ^ 2 := by
        have : 1 - ‖z k‖ ^ 2 ≤ 2 * d k := by
          have := mem_ball_zero_iff.mp (hz k); dsimp [d]; nlinarith [norm_nonneg (z k)]
        nlinarith [TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp (hz k))]
      exact mul_le_mul (mul_le_mul h1 h2 (inv_nonneg.mpr (norm_nonneg _)) hdk_rpow_nn)
        h3 (sq_nonneg _) (mul_nonneg hdk_rpow_nn (inv_nonneg.mpr hδ.le))
    let H_k : ℂ → ℂ := fun w ↦ c_k * P_k w * ((1 - starRingEnd ℂ (z k) * w) ^ 2)⁻¹
    have hden_zk : ∀ w ∈ closedBall (0 : ℂ) R_k, d k / 2 ≤ ‖1 - starRingEnd ℂ (z k) * w‖ :=
      fun w hw ↦ by
        have hw_le : ‖w‖ ≤ R_k := mem_closedBall_zero_iff.mp hw
        have htri := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ (z k) * w)
        rw [norm_one, norm_mul, norm_conj] at htri
        have hprod_le : ‖z k‖ * ‖w‖ ≤ (1 - d k) * R_k :=
          mul_le_mul (by dsimp [d]; ring_nf; exact le_rfl) hw_le (norm_nonneg w)
            (sub_nonneg.mpr (hd_le1 k))
        linarith [hRk_quad]
    have hHk_diff : DifferentiableOn ℂ H_k (closedBall (0 : ℂ) R_k) :=
      ((differentiableOn_const c_k).mul hPk_diff).mul
        (((differentiableOn_const 1).sub ((differentiableOn_const _).mul differentiableOn_id)).pow 2
          |>.inv fun w hw ↦ pow_ne_zero 2 (norm_pos_iff.mp
            ((half_pos (hd_pos k)).trans_le (hden_zk w hw))))
    have hHk_zk : H_k (z k) * (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) : ℂ) = 1 := by
      have hden_self : 1 - starRingEnd ℂ (z k) * z k = ((1 - ‖z k‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.conj_mul']; push_cast; ring
      have hden_ne : (((1 - ‖z k‖ ^ 2) ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr <|
        pow_ne_zero 2
          (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp (hz k))).ne'
      have hrpow_id : (((1 - ‖z k‖ ^ q) ^ (-(1 / q)) : ℝ) : ℂ) *
          (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.rpow_add h1zkq_pos, neg_add_cancel, Real.rpow_zero,
          Complex.ofReal_one]
      dsimp [H_k, c_k]; rw [hden_self]
      calc (((1 - ‖z k‖ ^ q) ^ (-(1 / q)) : ℝ) : ℂ) * (P_k (z k))⁻¹ *
            (((1 - ‖z k‖ ^ 2) ^ 2 : ℝ) : ℂ) * P_k (z k) *
            (((1 - ‖z k‖ ^ 2 : ℝ) : ℂ) ^ 2)⁻¹ *
            (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) : ℂ)
          = ((((1 - ‖z k‖ ^ q) ^ (-(1 / q)) : ℝ) : ℂ) *
              (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) : ℂ)) *
              ((P_k (z k))⁻¹ * P_k (z k)) *
              ((((1 - ‖z k‖ ^ 2) ^ 2 : ℝ) : ℂ) * (((1 - ‖z k‖ ^ 2) ^ 2 : ℝ) : ℂ)⁻¹) := by
            push_cast; ring
        _ = 1 := by
            rw [hrpow_id, inv_mul_cancel₀ hPk_zk_ne, one_mul, mul_inv_cancel₀ hden_ne, mul_one]
    let u : ℂ := starRingEnd ℂ (z k) * (R_k : ℂ)
    have hu_lt : ‖u‖ < 1 := by
      dsimp [u]; rw [norm_mul, norm_conj, Complex.norm_of_nonneg (by positivity)]
      have h1 : ‖z k‖ * R_k ≤ (1 - d k) * R_k :=
        mul_le_mul_of_nonneg_right (by dsimp [d]; ring_nf; exact le_rfl) (by positivity)
      linarith [hRk_quad, hd_pos k]
    have hcoeff_bound : ∀ n : ℕ, ‖(n.factorial : ℂ)⁻¹ * iteratedDeriv n H_k 0‖ ≤
        (8 * Real.exp (24 * K + 12 * K / γ ^ 2)) * d k ^ (1 / p) * R_k⁻¹ ^ n := fun n ↦ by
      have havg := norm_maclaurinCoeff_le_circleAverage (by positivity : 0 < R_k) hHk_diff n
      let M_k : ℝ := (d k ^ (-(1 / q)) * δ⁻¹ * (4 * d k ^ 2)) * Real.exp (24 * K)
      have hMk_nn : 0 ≤ M_k := mul_nonneg
        (mul_nonneg (mul_nonneg hdk_rpow_nn (inv_nonneg.mpr hδ.le)) (by positivity))
        (Real.exp_nonneg _)
      have hpt : ∀ θ : ℝ, ‖H_k (circleMap 0 R_k θ)‖ ≤
          M_k * (‖1 - u * circleMap 0 1 θ‖ ^ 2)⁻¹ := fun θ ↦ by
        have hmem : circleMap 0 R_k θ ∈ closedBall (0 : ℂ) R_k := by
          rw [mem_closedBall_zero_iff, norm_circleMap_zero, abs_of_pos (by positivity)]
        have harg : starRingEnd ℂ (z k) * circleMap 0 R_k θ = u * circleMap 0 1 θ := by
          dsimp [u]; simp only [circleMap_zero]; push_cast; ring
        dsimp [H_k]; rw [norm_mul, norm_mul, norm_inv, norm_pow, harg]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hck_norm (hPk_bound _ hmem) (norm_nonneg _)
            (mul_nonneg (mul_nonneg hdk_rpow_nn (inv_nonneg.mpr hδ.le)) (by positivity)))
          (inv_nonneg.mpr (sq_nonneg _))
      have hint_bound : (∫ θ : ℝ in 0..2 * Real.pi, ‖H_k (circleMap 0 R_k θ)‖) ≤
          M_k * (∫ θ : ℝ in 0..2 * Real.pi, (‖1 - u * circleMap 0 1 θ‖ ^ 2)⁻¹) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on Real.two_pi_pos.le ?_ ?_ fun θ _ ↦ hpt θ
        · exact ((hHk_diff.continuousOn.comp (continuous_circleMap 0 R_k).continuousOn fun θ _ ↦ by
            rw [mem_closedBall_zero_iff, norm_circleMap_zero, abs_of_pos (by positivity)]).norm)
            |>.intervalIntegrable
        · refine (Continuous.mul continuous_const
              (Continuous.inv₀ (by fun_prop) fun θ ↦ ?_)).intervalIntegrable _ _
          have hden_pos := TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one
            (by simp : ‖circleMap 0 1 θ‖ ≤ 1)
            (by rw [norm_conj]; exact hu_lt : ‖starRingEnd ℂ u‖ < 1)
          rw [RingHomCompTriple.comp_apply, RingHom.id_apply] at hden_pos
          exact pow_ne_zero 2 hden_pos.ne'
      have hpois := circleAverage_inv_norm_one_sub_mul_sq hu_lt
      have h1u_ge : d k / 2 ≤ 1 - ‖u‖ ^ 2 := by
        have h1 : ‖u‖ ≤ 1 - d k / 2 := by
          dsimp [u]; rw [norm_mul, norm_conj, Complex.norm_of_nonneg (by positivity)]
          have : ‖z k‖ * R_k ≤ (1 - d k) * R_k :=
            mul_le_mul_of_nonneg_right (by dsimp [d]; ring_nf; exact le_rfl) (by positivity)
          exact this.trans hRk_quad
        nlinarith [norm_nonneg u]
      have h1u_inv : (1 - ‖u‖ ^ 2)⁻¹ ≤ 2 / d k := by
        rw [inv_le_comm₀ (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hu_lt)
          (div_pos zero_lt_two (hd_pos k)), inv_div]
        linarith
      have havg_le : (2 * Real.pi)⁻¹ * ∫ θ : ℝ in 0..2 * Real.pi, ‖H_k (circleMap 0 R_k θ)‖ ≤
          (8 * Real.exp (24 * K + 12 * K / γ ^ 2)) * d k ^ (1 / p) := by
        calc (2 * Real.pi)⁻¹ * ∫ θ : ℝ in 0..2 * Real.pi, ‖H_k (circleMap 0 R_k θ)‖
            ≤ (2 * Real.pi)⁻¹ * (M_k * ∫ θ : ℝ in 0..2 * Real.pi,
                (‖1 - u * circleMap 0 1 θ‖ ^ 2)⁻¹) :=
              mul_le_mul_of_nonneg_left hint_bound (by positivity)
          _ = M_k * ((2 * Real.pi)⁻¹ * ∫ θ : ℝ in 0..2 * Real.pi,
                (‖1 - u * circleMap 0 1 θ‖ ^ 2)⁻¹) := by ring
          _ = M_k * (1 - ‖u‖ ^ 2)⁻¹ := by rw [hpois]
          _ ≤ M_k * (2 / d k) := mul_le_mul_of_nonneg_left h1u_inv hMk_nn
          _ = (8 * (δ⁻¹ * Real.exp (24 * K))) * (d k ^ (-(1 / q)) * d k ^ 2 * (d k)⁻¹) := by
              dsimp [M_k]; ring
          _ = (8 * Real.exp (24 * K + 12 * K / γ ^ 2)) * d k ^ (1 / p) := by
              congr 1
              · dsimp [δ]; rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring_nf
              · have hp_eq : 1 / p = -(1 / q) + 2 - 1 := by
                  linear_combination hpq.inv_add_inv_eq_one
                rw [hp_eq, ← Real.rpow_natCast (d k) 2, ← Real.rpow_neg_one (d k),
                  ← Real.rpow_add (hd_pos k), ← Real.rpow_add (hd_pos k)]
                congr 1
      exact havg.trans (mul_le_mul_of_nonneg_right havg_le (pow_nonneg (by positivity) n))
    have hmem_lp : Memℓp (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n H_k 0)
        (ENNReal.ofReal p) := by
      rw [memℓp_gen_iff (by rw [ENNReal.toReal_ofReal hp0.le]; exact hp0),
        ENNReal.toReal_ofReal hp0.le]
      let C₀ : ℝ := (8 * Real.exp (24 * K + 12 * K / γ ^ 2)) * d k ^ (1 / p)
      have hC₀_nn : 0 ≤ C₀ := mul_nonneg (by positivity) (Real.rpow_nonneg (hd_pos k).le _)
      have hRinv_lt : (R_k⁻¹) ^ p < 1 :=
        Real.rpow_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hRk_gt1) hp0
      refine ((summable_geometric_of_lt_one (Real.rpow_nonneg (by positivity) p) hRinv_lt).mul_left
        (C₀ ^ p)).of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) fun n ↦ ?_
      have h1 : ‖(n.factorial : ℂ)⁻¹ * iteratedDeriv n H_k 0‖ ^ p ≤ (C₀ * R_k⁻¹ ^ n) ^ p :=
        Real.rpow_le_rpow (norm_nonneg _) (hcoeff_bound n) hp0.le
      rw [Real.mul_rpow hC₀_nn (pow_nonneg (by positivity) n),
        ← Real.rpow_natCast (R_k⁻¹) n, ← Real.rpow_mul (by positivity), mul_comm (n : ℝ),
        Real.rpow_mul (by positivity), Real.rpow_natCast] at h1
      exact h1
    let hk : LpAnalytic p :=
      { toFun := fun w ↦ if w ∈ ball (0 : ℂ) 1 then H_k w else 0
        differentiableOn' := (hHk_diff.mono (ball_subset_closedBall.trans
          (closedBall_subset_closedBall hRk_gt1.le))).congr fun w hw ↦
            ite_eq_left_iff.mpr (absurd hw)
        memℓp_maclaurinCoeff' := by
          have hev : (fun w ↦ if w ∈ ball (0 : ℂ) 1 then H_k w else 0) =ᶠ[𝓝 0] H_k := by
            filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with w hw
            exact ite_eq_left_iff.mpr (absurd hw)
          simp_rw [fun n ↦ hev.iteratedDeriv_eq (n := n)]
          exact hmem_lp
        eq_zero_of_notMem' := fun w hw ↦ ite_eq_right_iff.mpr (absurd · hw) }
    have hcoeff_eq : ∀ n : ℕ, hk.coeff n = (n.factorial : ℂ)⁻¹ * iteratedDeriv n H_k 0 := fun n ↦ by
      have hev : (⇑hk : ℂ → ℂ) =ᶠ[𝓝 0] H_k := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with w hw
        exact ite_eq_left_iff.mpr (absurd hw)
      rw [LpAnalytic.coeff_def]; change (n.factorial : ℂ)⁻¹ * iteratedDeriv n _ 0 = _
      rw [hev.iteratedDeriv_eq]
    have hval_eq : ∀ j : ℕ, hk (z j) = H_k (z j) := fun j ↦ ite_eq_left_iff.mpr (absurd (hz j))
    refine ⟨hk, fun n ↦ (hcoeff_eq n).symm ▸ hcoeff_bound n, by rw [hval_eq k]; exact hHk_zk,
      fun j hjk hle ↦ ?_, fun j hjk hgt ↦ ?_⟩
    · rw [hval_eq j]
      have hjSk : j ∈ S_k := (hmem_Sk j).mpr ⟨hjk, by rw [mul_comm]; exact (le_div_iff₀ hε0).mp hle⟩
      have hPk0 : P_k (z j) = 0 := Finset.prod_eq_zero hjSk (by simp [b_fac])
      simp [H_k, hPk0]
    · rw [hval_eq j]
      have h1zjq_nn : 0 ≤ 1 - ‖z j‖ ^ q := by
        have := (one_sub_rpow_bounds (norm_nonneg (z j)) (mem_ball_zero_iff.mp (hz j)) hq).1
        linarith [hd_pos j]
      have hPk_zj_le : ‖P_k (z j)‖ ≤ 1 := by
        dsimp [P_k]; rw [norm_prod]
        induction S_k using Finset.induction_on with
        | empty => simp
        | @insert m S hm ih =>
          rw [Finset.prod_insert hm]
          have hm_le : ‖b_fac (z m) (z j)‖ ≤ 1 := by
            dsimp [b_fac]; rw [norm_div, norm_sub_rev,
              ← TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm]
            exact (TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one
              (mem_ball_zero_iff.mp (hz j)) (mem_ball_zero_iff.mp (hz m))).le
          exact (mul_le_mul hm_le ih (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
            zero_le_one).trans_eq (one_mul 1)
      have hden_zj_ge : d k ≤ ‖1 - starRingEnd ℂ (z k) * z j‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ (z k) * z j)
        rw [norm_one, norm_mul, norm_conj] at htri
        have hzj_le : ‖z j‖ ≤ 1 := (mem_ball_zero_iff.mp (hz j)).le
        dsimp [d]; nlinarith [norm_nonneg (z k)]
      have hwt_zj : (1 - ‖z j‖ ^ q) ^ (1 / q) ≤ q ^ (1 / q) * d j ^ (1 / q) := by
        calc (1 - ‖z j‖ ^ q) ^ (1 / q)
            ≤ (q * d j) ^ (1 / q) := Real.rpow_le_rpow h1zjq_nn
              (one_sub_rpow_bounds (norm_nonneg (z j)) (mem_ball_zero_iff.mp (hz j)) hq).2
              (by positivity)
          _ = q ^ (1 / q) * d j ^ (1 / q) := Real.mul_rpow hq0.le (hd_pos j).le
      dsimp [H_k]
      rw [norm_mul, norm_mul, norm_mul, norm_inv, norm_pow,
        Complex.norm_of_nonneg (Real.rpow_nonneg h1zjq_nn _)]
      have hden_inv : (‖1 - starRingEnd ℂ (z k) * z j‖ ^ 2)⁻¹ ≤ (d k ^ 2)⁻¹ :=
        inv_anti₀ (sq_pos_of_pos (hd_pos k))
          ((sq_le_sq₀ (hd_pos k).le (norm_nonneg _)).mpr hden_zj_ge)
      have hdj_rpow_nn : 0 ≤ d j ^ (1 / q) := Real.rpow_nonneg (hd_pos j).le _
      calc ‖c_k‖ * ‖P_k (z j)‖ * (‖1 - starRingEnd ℂ (z k) * z j‖ ^ 2)⁻¹ *
            (1 - ‖z j‖ ^ q) ^ (1 / q)
          ≤ (d k ^ (-(1 / q)) * δ⁻¹ * (4 * d k ^ 2)) * 1 * (d k ^ 2)⁻¹ *
              (q ^ (1 / q) * d j ^ (1 / q)) := by
            refine mul_le_mul (mul_le_mul (mul_le_mul hck_norm hPk_zj_le (norm_nonneg _)
              (mul_nonneg (mul_nonneg hdk_rpow_nn (inv_nonneg.mpr hδ.le)) (by positivity)))
              hden_inv (inv_nonneg.mpr (sq_nonneg _))
              (mul_nonneg (mul_nonneg (mul_nonneg hdk_rpow_nn (inv_nonneg.mpr hδ.le))
                (by positivity)) zero_le_one))
              hwt_zj (Real.rpow_nonneg h1zjq_nn _)
              (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hdk_rpow_nn (inv_nonneg.mpr hδ.le))
                (by positivity)) zero_le_one) (inv_nonneg.mpr (sq_nonneg _)))
        _ = (4 * q ^ (1 / q) * δ⁻¹) * (d j ^ (1 / q) * d k ^ (-(1 / q))) := by
            have hdk2 : d k ^ 2 ≠ 0 := pow_ne_zero 2 (hd_pos k).ne'
            calc (d k ^ (-(1 / q)) * δ⁻¹ * (4 * d k ^ 2)) * 1 * (d k ^ 2)⁻¹ *
                  (q ^ (1 / q) * d j ^ (1 / q))
                = (4 * q ^ (1 / q) * δ⁻¹) * (d j ^ (1 / q) * d k ^ (-(1 / q))) *
                    (d k ^ 2 * (d k ^ 2)⁻¹) := by ring
              _ = (4 * q ^ (1 / q) * δ⁻¹) * (d j ^ (1 / q) * d k ^ (-(1 / q))) := by
                    rw [mul_inv_cancel₀ hdk2, mul_one]
        _ = (4 * q ^ (1 / q) * Real.exp (12 * K / γ ^ 2)) * (d j / d k) ^ (1 / q) := by
            dsimp [δ]; rw [← Real.exp_neg, Real.div_rpow (hd_pos j).le (hd_pos k).le,
              div_eq_mul_inv, Real.rpow_neg (hd_pos k).le]; ring_nf
  choose h hh_coeff hh_diag hh_zero hh_off using hex_k
  exact ⟨h, 8 * Real.exp (24 * K + 12 * K / γ ^ 2),
    by positivity, hh_coeff, hh_diag,
    fun j k hjk hle ↦ hh_zero k j hjk hle, fun j k hjk hgt ↦ hh_off k j hjk hgt⟩

end PeakedSystem

end Papers.arxiv_2210_05823

end
