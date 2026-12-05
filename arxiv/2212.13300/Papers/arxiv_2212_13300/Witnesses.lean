module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elves Alves de Barros e Silva, Sergio H.
   Monari Soares, "Semilinear elliptic problems in $\mathbb{R}^N$: the interplay between the
   potential and the nonlinear term", arXiv:2212.13300v2, https://arxiv.org/abs/2212.13300.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13300.Multiplicity

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Order.LiminfLimsup

/-!
# Section 1 Non-Coercive Remark and Domain-Authentic Non-Vacuity Witnesses

This module formalizes the non-coercive potential remark following Proposition 1.4
(`main.tex` lines 288--290) and provides concrete, domain-authentic joint non-vacuity witnesses
on `RN 3` verifying every standing hypothesis and main theorem of `arXiv:2212.13300v2` across
vanishing nonnegative, sign-changing, non-coercive, superlinear power, and exponentially flat
regimes (both `S₀ = 0` and `S₀ > 0`).

## Main declarations

* `Papers.arxiv_2212_13300.exists_noncoercive_satisfiesV1_satisfiesV5_limsup`:
  given `α ≥ 0`, constructs a continuous potential `V ≥ α` satisfying `(V_1)`, `(V_4)`
  (`SatisfiesV5`), `\limsup_{j → ∞} Λ_j / R_j^{(N-2)(q-2)} = ∞`, and
  `\liminf_{|x| → ∞} V(x) = α`.
* `Papers.arxiv_2212_13300.exists_subseq_tendsto_of_satisfiesV5_limsup`:
  extracts a subsequence with `R_{φ k} → ∞` and `r_min < R_{φ k}` preserving `(V_4)`
  (`SatisfiesV5`) and `(\ref{condprop4})`.
* `Papers.arxiv_2212_13300.witnessNonlinSignChanging`,
  `Papers.arxiv_2212_13300.witnessNonlinPower`,
  `Papers.arxiv_2212_13300.witnessNonlinExp`,
  `Papers.arxiv_2212_13300.witnessNonlinExpSignChanging`: concrete nonlinearities on `RN 3`.
* `Papers.arxiv_2212_13300.witnessPotVanishing`,
  `Papers.arxiv_2212_13300.witnessPotSignChanging`,
  `Papers.arxiv_2212_13300.witnessPotRadialGlue`: concrete potentials on `RN 3`.
* `Papers.arxiv_2212_13300.witness_thm1_1_and_1_3_signChanging`,
  `Papers.arxiv_2212_13300.witness_thm4_1_rpow_R_independent`,
  `Papers.arxiv_2212_13300.witness_prop1_4_noncoercive`,
  `Papers.arxiv_2212_13300.witness_prop5_3_and_S0_pos_infinite_sols`,
  `Papers.arxiv_2212_13300.witness_thm1_2_4_2_5_4_and_rem5_5_exp`,
  `Papers.arxiv_2212_13300.witness_rem5_5_general_S0_exp`:
  joint non-vacuity instantiations of all main theorems and remarks on `RN 3`.

## Source correspondence

* `main.tex` (`arXiv:2212.13300v2`):
  Section 1 remark (`main.tex` lines 288--290), Theorems 1.1, 1.2, 1.3, 4.1, 4.2, 5.4,
  Propositions 1.4, 5.3, and Remarks (`main.tex` lines 255, 1224--1227).

## References

* Elves Alves de Barros e Silva and Sergio H. Monari Soares, *Semilinear elliptic problems in
  $\mathbb{R}^N$: the interplay between the potential and the nonlinear term*, `arXiv:2212.13300v2`
  (2022).
-/

public section

noncomputable section

namespace Papers.arxiv_2212_13300

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Interval NNReal Topology

/-! ### 1. Section 1 non-coercive potential remark (`main.tex` lines 288--290) -/

section NonCoerciveRemark

private def tentBump (a b c d h r : ℝ) : ℝ :=
  h * max 0 (min 1 (min ((r - a) / (b - a)) ((d - r) / (d - c))))

private lemma continuous_tentBump (a b c d h : ℝ) : Continuous (tentBump a b c d h) :=
  continuous_const.mul (continuous_const.max (continuous_const.min
    (((continuous_id.sub continuous_const).div_const _).min
      ((continuous_const.sub continuous_id).div_const _))))

private lemma tentBump_nonneg {h : ℝ} (hh : 0 ≤ h) (a b c d r : ℝ) :
    0 ≤ tentBump a b c d h r :=
  mul_nonneg hh (le_max_left _ _)

private lemma tentBump_eq_zero_of_le {a b c d h r : ℝ} (hab : a < b) (hr : r ≤ a) :
    tentBump a b c d h r = 0 := by
  have hm : min 1 (min ((r - a) / (b - a)) ((d - r) / (d - c))) ≤ 0 :=
    (min_le_right _ _).trans ((min_le_left _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))
  rw [tentBump, max_eq_left hm, mul_zero]

private lemma tentBump_eq_zero_of_ge {a b c d h r : ℝ} (hcd : c < d) (hr : d ≤ r) :
    tentBump a b c d h r = 0 := by
  have hm : min 1 (min ((r - a) / (b - a)) ((d - r) / (d - c))) ≤ 0 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))
  rw [tentBump, max_eq_left hm, mul_zero]

private lemma tentBump_eq_of_mem {a b c d h r : ℝ} (hab : a < b) (hcd : c < d)
    (hrb : b ≤ r) (hrc : r ≤ c) : tentBump a b c d h r = h := by
  have h1 : 1 ≤ (r - a) / (b - a) := (one_le_div (sub_pos.mpr hab)).mpr (by linarith)
  have h2 : 1 ≤ (d - r) / (d - c) := (one_le_div (sub_pos.mpr hcd)).mpr (by linarith)
  rw [tentBump, min_eq_left (le_min h1 h2), max_eq_right zero_le_one, mul_one]

private lemma continuous_range_sum {X : Type*} [TopologicalSpace X] (f : ℕ → X → ℝ)
    (hf : ∀ k, Continuous (f k)) : ∀ M : ℕ, Continuous fun x ↦ ∑ k ∈ Finset.range M, f k x
  | 0 => by simp only [Finset.range_zero, Finset.sum_empty]; exact continuous_const
  | M + 1 => by
      simp_rw [Finset.sum_range_succ]
      exact (continuous_range_sum f hf M).add (hf M)

private def radialBumpSum {N : ℕ} (base : RN N → ℝ) (term : ℕ → ℝ → ℝ) (x : RN N) : ℝ :=
  base x + ∑ k ∈ Finset.range (Nat.ceil ‖x‖ + 1), term k ‖x‖

private lemma radialBumpSum_eq_sum {N : ℕ} {base : RN N → ℝ} {term : ℕ → ℝ → ℝ}
    (hsupp : ∀ (k : ℕ) (r : ℝ), r ≤ (k : ℝ) → term k r = 0)
    (M : ℕ) (x : RN N) (hxM : ‖x‖ ≤ M) :
    radialBumpSum base term x = base x + ∑ k ∈ Finset.range M, term k ‖x‖ := by
  dsimp [radialBumpSum]
  rcases le_total M (Nat.ceil ‖x‖ + 1) with hle | hle
  · rw [← Finset.sum_subset (Finset.range_mono hle) fun k _ hn ↦
      hsupp k ‖x‖ (hxM.trans (by exact_mod_cast not_lt.mp (Finset.mem_range.not.mp hn)))]
  · rw [Finset.sum_subset (Finset.range_mono hle) fun k _ hn ↦ by
      rw [Finset.mem_range, not_lt] at hn
      exact hsupp k ‖x‖ ((Nat.le_ceil ‖x‖).trans (by exact_mod_cast (by omega : Nat.ceil ‖x‖ ≤ k)))]

private lemma continuous_radialBumpSum {N : ℕ} {base : RN N → ℝ} {term : ℕ → ℝ → ℝ}
    (hbc : Continuous base) (htc : ∀ k, Continuous (term k))
    (hsupp : ∀ (k : ℕ) (r : ℝ), r ≤ (k : ℝ) → term k r = 0) :
    Continuous (radialBumpSum base term) := by
  rw [continuous_iff_continuousAt]; intro x₀
  let M : ℕ := Nat.ceil (‖x₀‖ + 1) + 1
  have hM_ge : ∀ x ∈ ball x₀ 1, ‖x‖ ≤ M := fun x hx ↦ by
    have htri := norm_add_le (x - x₀) x₀; rw [sub_add_cancel] at htri
    exact (by linarith [show ‖x - x₀‖ < 1 from mem_ball.mp hx] : ‖x‖ ≤ ‖x₀‖ + 1).trans
      ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))
  have hcont_sum : Continuous fun x : RN N ↦ base x + ∑ k ∈ Finset.range M, term k ‖x‖ :=
    hbc.add (continuous_range_sum (fun k x ↦ term k ‖x‖) (fun k ↦ (htc k).comp continuous_norm) M)
  exact hcont_sum.continuousAt.congr (eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self
    zero_lt_one)) fun x hx ↦ (radialBumpSum_eq_sum hsupp M x (hM_ge x hx)).symm)

private def noncoerciveR (γ : ℝ) : ℕ → ℝ
  | 0 => 4
  | k + 1 => max (noncoerciveR γ k + 3)
      (((((k : ℝ) + 1) * noncoerciveR γ k ^ γ) * ((k : ℝ) + 1)) ^ (1 / γ) + 1) + 2

private lemma noncoerciveR_step_ge (γ : ℝ) (k : ℕ) :
    noncoerciveR γ k + 5 ≤ noncoerciveR γ (k + 1) := by
  dsimp [noncoerciveR]; linarith [le_max_left (noncoerciveR γ k + 3)
    (((((k : ℝ) + 1) * noncoerciveR γ k ^ γ) * ((k : ℝ) + 1)) ^ (1 / γ) + 1)]

private lemma noncoerciveR_linear_lb (γ : ℝ) : ∀ k : ℕ, 4 + 5 * (k : ℝ) ≤ noncoerciveR γ k
  | 0 => by simp [noncoerciveR]
  | k + 1 => by push_cast; linarith [noncoerciveR_linear_lb γ k, noncoerciveR_step_ge γ k]

private lemma noncoerciveR_ge_four (γ : ℝ) (k : ℕ) : 4 ≤ noncoerciveR γ k := by
  linarith [noncoerciveR_linear_lb γ k, Nat.cast_nonneg (α := ℝ) k]

private lemma strictMono_noncoerciveR (γ : ℝ) : StrictMono (noncoerciveR γ) :=
  strictMono_nat_of_lt_succ fun k ↦ by linarith [noncoerciveR_step_ge γ k]

/-- **Section 1 non-coercive potential remark (`main.tex` lines 288--290)**: for every `3 ≤ N`,
`2 < q`, and `α ≥ 0`, there exist a continuous potential `V ≥ α` and sequences `(R_j), (Λ_j)`
satisfying `(V_1)`, `(V_4)` (`SatisfiesV5`), and `\limsup_{j → ∞} Λ_j / R_j^{(N-2)(q-2)} = ∞`
while `\liminf_{|x| → ∞} V(x) = α`. -/
theorem exists_noncoercive_satisfiesV1_satisfiesV5_limsup {N : ℕ} (hN : 3 ≤ N)
    {q α : ℝ} (hq : 2 < q) (hα : 0 ≤ α) :
    ∃ (V : RN N → ℝ) (R Λ : ℕ → ℝ) (x_pt : ℕ → RN N),
      Continuous V ∧ (∀ x, α ≤ V x) ∧ EqOn V (fun _ ↦ α) (ball (0 : RN N) 3) ∧
      HasLocalPotBound V 0 2 (α + 1) ∧ SatisfiesV1 N V ∧ IsAdmissiblePot N V ∧
      SatisfiesV5 N V q R Λ ∧ (∀ j, 3 ≤ R j) ∧ Tendsto R atTop atTop ∧
      Filter.limsup (fun j : ℕ ↦ ENNReal.ofReal (Λ j / (R j) ^ (((N : ℝ) - 2) * (q - 2))))
        Filter.atTop = ⊤ ∧
      Tendsto (fun j ↦ ‖x_pt j‖) atTop atTop ∧
      Tendsto (fun j ↦ V (x_pt j)) atTop (𝓝 α) ∧
      Filter.liminf V (Filter.comap norm Filter.atTop) = α := by
  let e₁ : RN N := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  let γ : ℝ := ((N : ℝ) - 2) * (q - 2)
  have hN2 : (2 : ℝ) < N := by exact_mod_cast (by omega : 2 < N)
  have hγ_pos : 0 < γ := mul_pos (by linarith) (sub_pos.mpr hq)
  let R : ℕ → ℝ := noncoerciveR γ
  let m : ℕ → ℝ := fun k ↦ R (k + 1) - 2
  let Λ : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) * (R k) ^ γ
  have hR_ge4 : ∀ k, 4 ≤ R k := noncoerciveR_ge_four γ
  have hR_pos : ∀ k, 0 < R k := fun k ↦ by linarith [hR_ge4 k]
  have hΛ_pos : ∀ k, 0 < Λ k := fun k ↦
    mul_pos (by positivity) (Real.rpow_pos_of_pos (hR_pos k) γ)
  have hm_ge : ∀ k, R k + 3 ≤ m k := fun k ↦ by dsimp [m]; linarith [noncoerciveR_step_ge γ k]
  have hΛ_mono : Monotone Λ := fun i j hij ↦ by
    have hRi : 0 ≤ R i := (hR_pos i).le
    exact mul_le_mul (by linarith [show (i : ℝ) ≤ j by exact_mod_cast hij])
      (Real.rpow_le_rpow hRi ((strictMono_noncoerciveR γ).monotone hij) hγ_pos.le)
      (Real.rpow_nonneg hRi _) (by positivity)
  have hm_pow : ∀ k, Λ k * ((k : ℝ) + 1) ≤ (m k - 1) ^ γ := fun k ↦ by
    have hm1 : (Λ k * ((k : ℝ) + 1)) ^ (1 / γ) ≤ m k - 1 := by
      dsimp [m, R, Λ, noncoerciveR]
      linarith [le_max_right (noncoerciveR γ k + 3)
        (((((k : ℝ) + 1) * noncoerciveR γ k ^ γ) * ((k : ℝ) + 1)) ^ (1 / γ) + 1)]
    have hΛk_pos : 0 < Λ k * ((k : ℝ) + 1) := mul_pos (hΛ_pos k) (by positivity)
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hΛk_pos.le _) hm1 hγ_pos.le
    rwa [← Real.rpow_mul hΛk_pos.le, one_div_mul_cancel hγ_pos.ne', Real.rpow_one] at hpow
  let ψ : ℕ → ℝ → ℝ := fun k ↦ tentBump (R k - 1) (R k) (m k - 1) (m k) ((k : ℝ) + 1)
  let η : ℕ → ℝ → ℝ := fun k ↦
    tentBump (m k - 2) (m k - 1) (R (k + 1)) (R (k + 1) + 1) (1 / ((k : ℝ) + 1))
  let term : ℕ → ℝ → ℝ := fun k r ↦ ψ k r + η k r
  let V : RN N → ℝ := radialBumpSum (fun _ ↦ α) term
  let x_pt : ℕ → RN N := fun k ↦ (m k) • e₁
  have hterm_nn : ∀ k r, 0 ≤ term k r := fun _ _ ↦
    add_nonneg (tentBump_nonneg (by positivity) _ _ _ _ _)
      (tentBump_nonneg (by positivity) _ _ _ _ _)
  have hterm_zero_of_lt : ∀ (k : ℕ) (r : ℝ), r ≤ 4 + 5 * (k : ℝ) - 1 → term k r = 0 :=
    fun k r hr ↦ by
      have := noncoerciveR_linear_lb γ k; have := hm_ge k; dsimp [term, ψ, η]
      rw [tentBump_eq_zero_of_le (by linarith) (by linarith),
        tentBump_eq_zero_of_le (by linarith) (by linarith), add_zero]
  have hsupp : ∀ (k : ℕ) (r : ℝ), r ≤ (k : ℝ) → term k r = 0 := fun k r hr ↦
    hterm_zero_of_lt k r (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hV_eq_sum : ∀ (M : ℕ) (x : RN N), ‖x‖ ≤ M →
      V x = α + ∑ k ∈ Finset.range M, term k ‖x‖ := radialBumpSum_eq_sum hsupp
  have hVc : Continuous V := continuous_radialBumpSum continuous_const
    (fun _ ↦ (continuous_tentBump _ _ _ _ _).add (continuous_tentBump _ _ _ _ _)) hsupp
  have hV_ge_α : ∀ x, α ≤ V x := fun x ↦
    le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦ hterm_nn k ‖x‖)
  have hV_ball3 : EqOn V (fun _ ↦ α) (ball (0 : RN N) 3) := fun x hx ↦ by
    have hx3 : ‖x‖ < 3 := mem_ball_zero_iff.mp hx
    rw [hV_eq_sum 3 x (by rw [Nat.cast_ofNat]; exact hx3.le), Finset.sum_eq_zero fun k _ ↦
      hterm_zero_of_lt k ‖x‖ (by linarith [Nat.cast_nonneg (α := ℝ) k]), add_zero]
  have hloc : HasLocalPotBound V 0 2 (α + 1) := ⟨by linarith, zero_lt_two, fun x hx ↦ by
    rw [hV_ball3 (ball_subset_ball (by norm_num) hx)]; linarith⟩
  have hV1 : SatisfiesV1 N V :=
    ⟨hVc, Or.inl ⟨fun x ↦ hα.trans (hV_ge_α x), 0, 2, α + 1, hloc⟩⟩
  have hR_tend : Tendsto R atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨Nat.ceil b + 1, fun k hk ↦ by
      have hk' : b ≤ (k : ℝ) :=
        (Nat.le_ceil b).trans (by exact_mod_cast (by omega : Nat.ceil b ≤ k))
      linarith [noncoerciveR_linear_lb γ k]⟩
  have hV5 : SatisfiesV5 N V q R Λ := fun j ↦ ⟨hR_pos j, hΛ_pos j, fun x hx ↦ by
    have hex_gt : ∃ k : ℕ, ‖x‖ < R k :=
      let ⟨K₀, hK₀⟩ := eventually_atTop.mp (hR_tend.eventually_gt_atTop ‖x‖); ⟨K₀, hK₀ K₀ le_rfl⟩
    let k₁ := Nat.find hex_gt
    have hk₁_gt : ‖x‖ < R k₁ := Nat.find_spec hex_gt
    have hk₁_pos : 0 < k₁ := Nat.pos_of_ne_zero fun h0 ↦ by
      have := (hR_ge4 j).trans hx; have hR0 : R 0 = 4 := rfl; rw [h0] at hk₁_gt; linarith
    let k := k₁ - 1
    have hk_le : R k ≤ ‖x‖ := not_lt.mp (Nat.find_min hex_gt (Nat.pred_lt hk₁_pos.ne'))
    have hk_lt : ‖x‖ < R (k + 1) := Nat.sub_add_cancel hk₁_pos ▸ hk₁_gt
    have hjk : j ≤ k := by
      by_contra! hlt
      exact (not_lt_of_ge hx) (hk_lt.trans_le ((strictMono_noncoerciveR γ).monotone (by omega)))
    have hM_term : α + term k ‖x‖ ≤ V x := by
      let M := max (Nat.ceil ‖x‖ + 1) (k + 1)
      rw [hV_eq_sum M x ((Nat.le_ceil ‖x‖).trans
        (by exact_mod_cast le_trans (Nat.le_succ _) (le_max_left _ _)))]
      exact add_le_add le_rfl (Finset.single_le_sum (f := fun i ↦ term i ‖x‖)
        (fun i _ ↦ hterm_nn i ‖x‖)
        (Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_right _ _))))
    rcases le_or_gt ‖x‖ (m k - 1) with hx_lo | hx_hi
    · have hψ_k : ψ k ‖x‖ = (k : ℝ) + 1 :=
        tentBump_eq_of_mem (by linarith) (by linarith) hk_le hx_lo
      have hη0 := tentBump_nonneg (h := 1 / ((k : ℝ) + 1)) (by positivity)
        (m k - 2) (m k - 1) (R (k + 1)) (R (k + 1) + 1) ‖x‖
      have hVx_lb : (k : ℝ) + 1 ≤ V x := by dsimp [term] at hM_term; linarith
      calc Λ j ≤ Λ k := hΛ_mono hjk
        _ = (R k) ^ γ * ((k : ℝ) + 1) := by dsimp [Λ]; ring
        _ ≤ ‖x‖ ^ γ * V x := mul_le_mul (Real.rpow_le_rpow (hR_pos k).le hk_le hγ_pos.le)
            hVx_lb (by positivity) (Real.rpow_nonneg (norm_nonneg x) _)
    · have hη_k : η k ‖x‖ = 1 / ((k : ℝ) + 1) :=
        tentBump_eq_of_mem (by linarith) (by linarith) hx_hi.le hk_lt.le
      have hψ0 := tentBump_nonneg (h := (k : ℝ) + 1) (by positivity)
        (R k - 1) (R k) (m k - 1) (m k) ‖x‖
      have hVx_lb : 1 / ((k : ℝ) + 1) ≤ V x := by dsimp [term] at hM_term; linarith
      have hxpow : (m k - 1) ^ γ ≤ ‖x‖ ^ γ :=
        Real.rpow_le_rpow (by linarith [hm_ge k, hR_pos k]) hx_hi.le hγ_pos.le
      have hmul : Λ k = (Λ k * ((k : ℝ) + 1)) * (1 / ((k : ℝ) + 1)) := by
        field_simp [(by positivity : (k : ℝ) + 1 ≠ 0)]
      calc Λ j ≤ Λ k := hΛ_mono hjk
        _ = (Λ k * ((k : ℝ) + 1)) * (1 / ((k : ℝ) + 1)) := hmul
        _ ≤ (m k - 1) ^ γ * (1 / ((k : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right (hm_pow k) (by positivity)
        _ ≤ ‖x‖ ^ γ * V x :=
            mul_le_mul hxpow hVx_lb (by positivity) (Real.rpow_nonneg (norm_nonneg x) _)⟩
  have hlim_top :
      Filter.limsup (fun j : ℕ ↦ ENNReal.ofReal (Λ j / (R j) ^ γ)) Filter.atTop = ⊤ :=
    limsup_div_rpow_eq_top_iff.mpr fun M ↦ ⟨Nat.ceil (max M 0), by
      have hdiv : Λ (Nat.ceil (max M 0)) / (R (Nat.ceil (max M 0))) ^ γ =
          (Nat.ceil (max M 0) : ℝ) + 1 := by
        dsimp [Λ]; field_simp [(Real.rpow_pos_of_pos (hR_pos _) _).ne']
      rw [hdiv]; linarith [le_max_left M 0, Nat.le_ceil (max M 0)]⟩
  have hx_norm : ∀ k, ‖x_pt k‖ = m k := fun k ↦ by
    have hm_pos : 0 < m k := by linarith [hm_ge k, hR_pos k]
    rw [norm_smul, he₁, mul_one, Real.norm_of_nonneg hm_pos.le]
  have hx_tend : Tendsto (fun k ↦ ‖x_pt k‖) atTop atTop := by
    simp_rw [hx_norm]; exact tendsto_atTop_atTop.mpr fun b ↦
      let ⟨K, hK⟩ := tendsto_atTop_atTop.mp hR_tend b
      ⟨K, fun k hk ↦ by linarith [hm_ge k, hK k hk]⟩
  have hV_xpt : ∀ k, V (x_pt k) = α + 1 / ((k : ℝ) + 1) := fun k ↦ by
    let M := max (Nat.ceil (m k) + 1) (k + 1)
    rw [hV_eq_sum M (x_pt k) (by rw [hx_norm]; exact (Nat.le_ceil _).trans (by
      exact_mod_cast le_trans (Nat.le_succ _) (le_max_left _ _))),
      Finset.sum_eq_single k (fun j _ hjk ↦ ?_) (fun h ↦
        (h (Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_right _ _)))).elim)]
    · rw [hx_norm]
      have hψk : ψ k (m k) = 0 := tentBump_eq_zero_of_ge (c := m k - 1) (d := m k)
        (by linarith) le_rfl
      have hηk : η k (m k) = 1 / ((k : ℝ) + 1) := tentBump_eq_of_mem (by linarith)
        (by linarith) (by linarith) (by dsimp [m]; linarith)
      simp [term, hψk, hηk]
    · rw [hx_norm]; dsimp [term, ψ, η]
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · have hRj := (strictMono_noncoerciveR γ).monotone (by omega : j + 1 ≤ k)
        have hmk := hm_ge k; dsimp [m] at hmk
        rw [tentBump_eq_zero_of_ge (by linarith) (by dsimp [m]; linarith),
          tentBump_eq_zero_of_ge (by linarith) (by dsimp [m]; linarith), add_zero]
      · have hRk := (strictMono_noncoerciveR γ).monotone (by omega : k + 1 ≤ j)
        have hmj := hm_ge j; dsimp [m] at hmj
        rw [tentBump_eq_zero_of_le (by linarith) (by dsimp [m]; linarith),
          tentBump_eq_zero_of_le (by linarith) (by dsimp [m]; linarith), add_zero]
  have hV_tend : Tendsto (fun k ↦ V (x_pt k)) atTop (𝓝 α) := by
    simp_rw [hV_xpt]
    simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hliminf : Filter.liminf V (Filter.comap norm Filter.atTop) = α := by
    have : (Filter.comap (norm : RN N → ℝ) Filter.atTop).NeBot :=
      Filter.comap_neBot_iff.mpr fun t ht ↦ let ⟨M, hM⟩ := Filter.mem_atTop_sets.mp ht
        ⟨(max M 0) • e₁, hM _ (by rw [norm_smul, he₁, mul_one,
          Real.norm_of_nonneg (le_max_right M 0)]; exact le_max_left M 0)⟩
    have hfreq_lt : ∀ ε : ℝ, 0 < ε →
        ∃ᶠ x in Filter.comap norm Filter.atTop, V x ≤ α + ε := fun ε hε ↦ by
      rw [Filter.frequently_comap, Filter.frequently_atTop]; intro B
      obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp
        (hV_tend.eventually (Iio_mem_nhds (by linarith : α < α + ε)))
      obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp (hx_tend.eventually_ge_atTop B)
      exact ⟨‖x_pt (max k₀ k₁)‖, hk₁ _ (le_max_right _ _), x_pt (max k₀ k₁), rfl,
        (hk₀ _ (le_max_left _ _)).le⟩
    have hcob : Filter.IsCoboundedUnder (fun x1 x2 ↦ x2 ≤ x1) (Filter.comap norm Filter.atTop) V :=
      ⟨α + 1, fun _ ha ↦ let ⟨_, hax, hx1⟩ := ((Filter.eventually_map.mp ha).and_frequently
        (hfreq_lt 1 zero_lt_one)).exists; hax.trans hx1⟩
    exact le_antisymm (le_of_forall_pos_le_add fun ε hε ↦
      Filter.liminf_le_of_frequently_le (hu := hfreq_lt ε hε)
        ⟨α, Filter.eventually_map.mpr (Eventually.of_forall hV_ge_α)⟩)
      (Filter.le_liminf_of_le hcob (Eventually.of_forall hV_ge_α))
  exact ⟨V, R, Λ, x_pt, hVc, hV_ge_α, hV_ball3, hloc, hV1, hV1.isAdmissiblePot hN, hV5,
    fun j ↦ by linarith [hR_ge4 j], hR_tend, hlim_top, hx_tend, hV_tend, hliminf⟩

/-- **Section 1 subsequence remark (`main.tex` lines 288--290)**: under `(V_4)` (`SatisfiesV5`)
and `(\ref{condprop4})` with continuous `V`, there exists a subsequence `φ` with `r_min < R (φ k)`
for every `k`, `R (φ k) → ∞`, `(V_4)` (`SatisfiesV5`) along `(R ∘ φ, Λ ∘ φ)`, and
`limsup = ⊤`. -/
theorem exists_subseq_tendsto_of_satisfiesV5_limsup {N : ℕ} (hN : 3 ≤ N) {V : RN N → ℝ}
    (hVc : Continuous V) {q : ℝ} {R Λ : ℕ → ℝ} (hV5 : SatisfiesV5 N V q R Λ)
    (hlim : Filter.limsup (fun j : ℕ ↦ ENNReal.ofReal (Λ j / (R j) ^ (((N : ℝ) - 2) * (q - 2))))
      Filter.atTop = ⊤) (r_min : ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ k, r_min < R (φ k)) ∧
      Tendsto (fun k ↦ R (φ k)) atTop atTop ∧
      SatisfiesV5 N V q (R ∘ φ) (Λ ∘ φ) ∧
      Filter.limsup (fun k : ℕ ↦
        ENNReal.ofReal ((Λ ∘ φ) k / ((R ∘ φ) k) ^ (((N : ℝ) - 2) * (q - 2))))
        Filter.atTop = ⊤ := by
  let e₁ : RN N := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have hpick : ∀ k prev : ℕ, ∃ j : ℕ, prev < j ∧ max r_min (k : ℝ) < R j ∧
      (k : ℝ) + 1 ≤ Λ j / (R j) ^ (((N : ℝ) - 2) * (q - 2)) := fun k prev ↦ by
    let B₀ : ℝ := max r_min (k : ℝ)
    obtain ⟨B_V, hB_V⟩ :=
      (isCompact_closedBall (0 : RN N) (max B₀ 1)).exists_bound_of_continuousOn hVc.continuousOn
    let thresh : ℝ := max ((k : ℝ) + 1) (|B_V| + 1)
    let M_pre : ℝ := ∑ i ∈ Finset.range (prev + 1),
      max (Λ i / (R i) ^ (((N : ℝ) - 2) * (q - 2))) 0
    obtain ⟨j, hj⟩ := limsup_div_rpow_eq_top_iff.mp hlim (max thresh (M_pre + 1))
    have hj_gt : prev < j := by
      by_contra! hjle
      have hle : Λ j / (R j) ^ (((N : ℝ) - 2) * (q - 2)) ≤ M_pre :=
        (le_max_left _ 0).trans (Finset.single_le_sum
          (f := fun i ↦ max (Λ i / (R i) ^ (((N : ℝ) - 2) * (q - 2))) 0)
          (fun _ _ ↦ le_max_right _ _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hjle)))
      linarith [(le_max_right thresh (M_pre + 1)).trans hj]
    have hj_th : thresh ≤ Λ j / (R j) ^ (((N : ℝ) - 2) * (q - 2)) := (le_max_left _ _).trans hj
    have hRj_gt : B₀ < R j := by
      by_contra! hle
      have hRj_pos : 0 < R j := (hV5 j).1
      have hxj_norm : ‖(R j) • e₁‖ = R j := by
        rw [norm_smul, he₁, mul_one, Real.norm_of_nonneg hRj_pos.le]
      have hV_lb : Λ j / (R j) ^ (((N : ℝ) - 2) * (q - 2)) ≤ V ((R j) • e₁) := by
        rw [div_le_iff₀ (Real.rpow_pos_of_pos hRj_pos _), mul_comm (V _)]
        simpa only [hxj_norm] using (hV5 j).2.2 ((R j) • e₁) hxj_norm.ge
      have hV_ub : V ((R j) • e₁) ≤ |B_V| := (le_abs_self _).trans ((Real.norm_eq_abs _ ▸
        hB_V ((R j) • e₁) (mem_closedBall_zero_iff.mpr
          (hxj_norm.trans_le (hle.trans (le_max_left _ _))))).trans (le_abs_self B_V))
      linarith [(le_max_right ((k : ℝ) + 1) (|B_V| + 1)).trans hj_th]
    exact ⟨j, hj_gt, hRj_gt, (le_max_left _ _).trans hj_th⟩
  let step : ℕ → ℕ := Nat.rec (Classical.choose (hpick 0 0)) fun k prev ↦
    Classical.choose (hpick (k + 1) prev)
  have hstep_spec : ∀ k : ℕ, max r_min (k : ℝ) < R (step k) ∧
      (k : ℝ) + 1 ≤ Λ (step k) / (R (step k)) ^ (((N : ℝ) - 2) * (q - 2)) := fun k ↦ by
    cases k with
    | zero => exact (Classical.choose_spec (hpick 0 0)).2
    | succ k => exact (Classical.choose_spec (hpick (k + 1) (step k))).2
  refine ⟨step, strictMono_nat_of_lt_succ fun k ↦
      (Classical.choose_spec (hpick (k + 1) (step k))).1,
    fun k ↦ (le_max_left _ _).trans_lt (hstep_spec k).1,
    tendsto_atTop_atTop.mpr fun b ↦ ⟨Nat.ceil b, fun k hk ↦
      (((Nat.le_ceil b).trans (by exact_mod_cast hk)).trans
        (le_max_right r_min (k : ℝ))).trans (hstep_spec k).1.le⟩,
    fun k ↦ hV5 (step k), limsup_div_rpow_eq_top_iff.mpr fun M ↦ ⟨Nat.ceil (max M 0),
      (le_trans (le_max_left M 0) (by linarith [Nat.le_ceil (max M 0)])).trans
        (hstep_spec (Nat.ceil (max M 0))).2⟩⟩

end NonCoerciveRemark

/-! ### 2. Concrete nonlinearities and baseline potentials on `RN 3` -/

section ConcreteExamples

/-- Sign-changing superlinear subcritical odd nonlinearity `(|s| - 1) * |s| * s` on `ℝ^3`
satisfying `(f_1)` (`q = 3`), `(f_2)` (`a₁ = 1, a₂ = 1, p = 4`), `(f_3)` (`θ = 3, S₀ = 2`),
and `(f_4)`, while taking strictly negative values on `(0, 1)`. -/
def witnessNonlinSignChanging (_ : RN 3) (s : ℝ) : ℝ := (|s| - 1) * |s| * s

theorem witnessNonlinSignChanging_def (x : RN 3) (s : ℝ) :
    witnessNonlinSignChanging x s = (|s| - 1) * |s| * s := by rfl

/-- Pure power nonlinearity `s ^ 3` on `ℝ^3` satisfying `(f_1)` (`q = 4`), `(f_2)` (`p = 4`),
`(f_3)` (`θ = 4, S₀ = 0`), and `(f_4)`. -/
def witnessNonlinPower (_ : RN 3) (s : ℝ) : ℝ := s ^ 3

theorem witnessNonlinPower_def (x : RN 3) (s : ℝ) : witnessNonlinPower x s = s ^ 3 := by rfl

/-- Exponentially flat odd nonlinearity `s ^ 3 * exp (-1 / s^2)` (extended by `0` at `s = 0`) on
`ℝ^3` satisfying `(\widehat{f_1})` (`q = 2, a = 1`), `(f_2)` (`p = 4`), `(f_3)` (`θ = 4, S₀ = 0`),
and `(f_4)`. -/
def witnessNonlinExp (_ : RN 3) (s : ℝ) : ℝ :=
  if s = 0 then 0 else s ^ 3 * Real.exp (-1 / s ^ 2)

theorem witnessNonlinExp_def (x : RN 3) (s : ℝ) :
    witnessNonlinExp x s = if s = 0 then 0 else s ^ 3 * Real.exp (-1 / s ^ 2) := by rfl

/-- Sign-changing exponentially flat odd nonlinearity `(|s| - 1) * |s| * s * exp (-1 / s^2)`
(extended by `0` at `s = 0`) on `ℝ^3` satisfying `(\widehat{f_1})` (`q = 2, a = 1`),
`(f_2)` (`a₁ = 1, a₂ = 1, p = 4`), `(f_3)` (`θ = 3, S₀ = 4 > 0`), and `(f_4)`, while taking
strictly negative values on `(0, 1)`. -/
def witnessNonlinExpSignChanging (_ : RN 3) (s : ℝ) : ℝ :=
  if s = 0 then 0 else (|s| - 1) * |s| * s * Real.exp (-1 / s ^ 2)

/-- Unfolding lemma for `Papers.arxiv_2212_13300.witnessNonlinExpSignChanging`. -/
theorem witnessNonlinExpSignChanging_def (x : RN 3) (s : ℝ) :
    witnessNonlinExpSignChanging x s =
      if s = 0 then 0 else (|s| - 1) * |s| * s * Real.exp (-1 / s ^ 2) := by rfl

/-- Vanishing nonnegative baseline potential `(1 + ‖x‖^4)⁻¹` on `ℝ^3`. -/
def witnessPotVanishing (x : RN 3) : ℝ := (1 + ‖x‖ ^ 4)⁻¹

theorem witnessPotVanishing_def (x : RN 3) : witnessPotVanishing x = (1 + ‖x‖ ^ 4)⁻¹ := by rfl

/-- Continuous radial gluing of `V₀` on `ball 0 r_in` to `V_out` on `R ≤ ‖x‖`. -/
def witnessPotRadialGlue (V₀ V_out : RN 3 → ℝ) (r_in R : ℝ) (x : RN 3) : ℝ :=
  let t := max 0 (min 1 ((‖x‖ - r_in) / (R - r_in)))
  (1 - t) * V₀ x + t * V_out x

theorem witnessPotRadialGlue_def (V₀ V_out : RN 3 → ℝ) (r_in R : ℝ) (x : RN 3) :
    witnessPotRadialGlue V₀ V_out r_in R x =
      let t := max 0 (min 1 ((‖x‖ - r_in) / (R - r_in)))
      (1 - t) * V₀ x + t * V_out x := by rfl

/-- Small radius `r ≤ 1 / 2` guaranteeing `2 * |ball 0 r|^{2/3} < S` in `ℝ^3`. -/
def witnessNegRad3 : ℝ :=
  min (1 / 2) ((bestSobolevConst 3 / (4 * (volume.real (ball (0 : RN 3) 1) + 1))) ^ (1 / 2 : ℝ))

/-- Genuinely sign-changing `(V_1)` baseline potential on `ℝ^3` negative at `0` with
`negPotSet ⊆ ball 0 1`. -/
def witnessPotSignChanging (x : RN 3) : ℝ :=
  -2 * max (1 - (‖x‖ / witnessNegRad3) ^ 2) 0 + (1 + ‖x‖ ^ 4)⁻¹

private lemma continuous_witnessPotRadialGlue {V₀ V_out : RN 3 → ℝ} (hV₀ : Continuous V₀)
    (hV_out : Continuous V_out) (r_in R : ℝ) :
    Continuous (witnessPotRadialGlue V₀ V_out r_in R) := by
  let t : RN 3 → ℝ := fun x ↦ max 0 (min 1 ((‖x‖ - r_in) / (R - r_in)))
  have ht : Continuous t :=
    continuous_const.max (continuous_const.min ((continuous_norm.sub continuous_const).div_const _))
  exact ((continuous_const.sub ht).mul hV₀).add (ht.mul hV_out)

private lemma eqOn_witnessPotRadialGlue {V₀ V_out : RN 3 → ℝ} {r_in R : ℝ} (hlt : r_in < R) :
    EqOn (witnessPotRadialGlue V₀ V_out r_in R) V₀ (ball (0 : RN 3) r_in) := fun x hx ↦ by
  have hx' : ‖x‖ < r_in := mem_ball_zero_iff.mp hx
  have hle : (‖x‖ - r_in) / (R - r_in) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr hlt).le
  have ht0 : max 0 (min 1 ((‖x‖ - r_in) / (R - r_in))) = 0 :=
    max_eq_left ((min_le_right _ _).trans hle)
  rw [witnessPotRadialGlue_def]; dsimp only; rw [ht0, sub_zero, one_mul, zero_mul, add_zero]

private lemma witnessPotRadialGlue_eq_out {V₀ V_out : RN 3 → ℝ} {r_in R : ℝ} (hlt : r_in < R)
    {x : RN 3} (hx : R ≤ ‖x‖) : witnessPotRadialGlue V₀ V_out r_in R x = V_out x := by
  have h1 : 1 ≤ (‖x‖ - r_in) / (R - r_in) := (one_le_div (sub_pos.mpr hlt)).mpr (by linarith)
  have ht1 : max 0 (min 1 ((‖x‖ - r_in) / (R - r_in))) = 1 :=
    (max_eq_right (zero_le_one.trans_eq (min_eq_left h1).symm)).trans (min_eq_left h1)
  rw [witnessPotRadialGlue_def]; dsimp only; rw [ht1, sub_self, zero_mul, zero_add, one_mul]

private lemma witnessPotRadialGlue_nonneg_of_ge {V₀ V_out : RN 3 → ℝ} {r_in R : ℝ}
    (hV₀ : ∀ x, r_in ≤ ‖x‖ → 0 ≤ V₀ x) (hV_out : ∀ x, r_in ≤ ‖x‖ → 0 ≤ V_out x)
    {x : RN 3} (hx : r_in ≤ ‖x‖) : 0 ≤ witnessPotRadialGlue V₀ V_out r_in R x := by
  rw [witnessPotRadialGlue_def]; dsimp only
  have ht0 : 0 ≤ max 0 (min 1 ((‖x‖ - r_in) / (R - r_in))) := le_max_left _ _
  have ht1 : max 0 (min 1 ((‖x‖ - r_in) / (R - r_in))) ≤ 1 :=
    max_le zero_le_one (min_le_left _ _)
  exact add_nonneg (mul_nonneg (by linarith) (hV₀ x hx)) (mul_nonneg ht0 (hV_out x hx))

private lemma witnessPotRadialGlue_nonneg {V₀ V_out : RN 3 → ℝ} {r_in R : ℝ} (hlt : r_in < R)
    (hV₀ : ∀ x, 0 ≤ V₀ x) (hV_out : ∀ x, r_in ≤ ‖x‖ → 0 ≤ V_out x) (x : RN 3) :
    0 ≤ witnessPotRadialGlue V₀ V_out r_in R x := by
  by_cases hx : ‖x‖ < r_in
  · rw [eqOn_witnessPotRadialGlue hlt (mem_ball_zero_iff.mpr hx)]; exact hV₀ x
  · exact witnessPotRadialGlue_nonneg_of_ge (fun y _ ↦ hV₀ y) hV_out (not_lt.mp hx)

private lemma le_exp_mul_exp_neg (Λ a : ℝ) : Λ ≤ Real.exp a * (Λ * Real.exp (-a)) :=
  le_of_eq (by rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one])

private lemma exp_neg_inv_sq_le_one (s : ℝ) : Real.exp (-1 / s ^ 2) ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg s))

private lemma le_integral_of_const_le {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hf : Continuous f)
    (h : ∀ t ∈ Icc a b, c ≤ f t) : (b - a) * c ≤ ∫ t in a..b, f t := by
  have hm := intervalIntegral.integral_mono_on (μ := volume) hab
    ((continuous_const : Continuous fun _ : ℝ ↦ c).intervalIntegrable a b)
    (hf.intervalIntegrable a b) h
  rwa [intervalIntegral.integral_const, smul_eq_mul] at hm

private lemma integral_le_of_le_const {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hf : Continuous f)
    (h : ∀ t ∈ Icc a b, f t ≤ c) : ∫ t in a..b, f t ≤ (b - a) * c := by
  have hm := intervalIntegral.integral_mono_on (μ := volume) hab (hf.intervalIntegrable a b)
    ((continuous_const : Continuous fun _ : ℝ ↦ c).intervalIntegrable a b) h
  rwa [intervalIntegral.integral_const, smul_eq_mul] at hm

private lemma continuous_mul_exp_neg_inv_sq {p : ℝ → ℝ} (hp : Continuous p)
    (hp_bd : ∀ s : ℝ, |s| ≤ 1 → |p s| ≤ |s|) :
    Continuous fun s : ℝ ↦ if s = 0 then 0 else p s * Real.exp (-1 / s ^ 2) := by
  let g : ℝ → ℝ := fun s ↦ if s = 0 then 0 else p s * Real.exp (-1 / s ^ 2)
  change Continuous g
  rw [continuous_iff_continuousAt]; intro s₀
  rcases eq_or_ne s₀ 0 with rfl | hs₀
  · rw [Metric.continuousAt_iff]; intro ε hε
    refine ⟨min 1 ε, lt_min zero_lt_one hε, fun {s} hs ↦ ?_⟩
    rw [Real.dist_eq, show g 0 = 0 from by simp [g], sub_zero]
    rw [Real.dist_eq, sub_zero] at hs
    rcases eq_or_ne s 0 with rfl | hs_ne
    · simp [g, hε]
    · simp only [g, hs_ne, ↓reduceIte, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hps : |p s| ≤ |s| := hp_bd s (hs.trans_le (min_le_left _ _)).le
      calc |p s| * Real.exp (-1 / s ^ 2)
          ≤ |s| * 1 := mul_le_mul hps (exp_neg_inv_sq_le_one s) (Real.exp_pos _).le (abs_nonneg s)
        _ < ε := by linarith [hs.trans_le (min_le_right _ _)]
  · have hev : g =ᶠ[𝓝 s₀] fun s ↦ p s * Real.exp (-1 / s ^ 2) :=
      Filter.Eventually.mono (isOpen_ne.mem_nhds hs₀) fun s hs ↦ by simp only [g, hs, ↓reduceIte]
    exact (hp.continuousAt.mul (Real.continuous_exp.continuousAt.comp
      (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hs₀)))).congr hev.symm

private lemma abs_signChanging_cubic_le (s : ℝ) : |(|s| - 1) * |s| * s| ≤ |s| ^ 3 + 1 := by
  rw [abs_mul, abs_mul, abs_abs]
  rcases le_or_gt |s| 1 with h1 | h1
  · have hfac : |(|s| - 1)| ≤ 1 := abs_le.mpr ⟨by linarith [abs_nonneg s], by linarith⟩
    have hsq : |s| * |s| ≤ 1 := by nlinarith [abs_nonneg s]
    calc |(|s| - 1)| * |s| * |s| ≤ 1 * (|s| * |s|) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hfac (by positivity)
      _ ≤ |s| ^ 3 + 1 := by linarith [pow_nonneg (abs_nonneg s) 3]
  · have hfac : |(|s| - 1)| ≤ |s| := abs_le.mpr ⟨by linarith, by linarith⟩
    calc |(|s| - 1)| * |s| * |s| ≤ |s| * |s| * |s| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac (abs_nonneg s)) (abs_nonneg s)
      _ ≤ |s| ^ 3 + 1 := by linarith [show |s| * |s| * |s| = |s| ^ 3 from by ring]

private lemma hasDerivAt_neg_inv_sq {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun r : ℝ ↦ -1 / r ^ 2) (2 * t⁻¹ ^ 3) t := by
  refine ((hasDerivAt_const t (-1 : ℝ)).div (hasDerivAt_pow 2 t) (pow_ne_zero 2 ht)).congr_deriv ?_
  norm_num; field_simp [ht]

private lemma ar_ineq_of_hasDeriv {f : RN 3 → ℝ → ℝ} {g : ℝ → ℝ}
    (hf_cont : Continuous (Function.uncurry f)) (hg_cont : Continuous g)
    (hfg : ∀ x s, f x s = g s) {θ S₀ : ℝ}
    (h0 : θ * ∫ r in (0 : ℝ)..S₀, g r ≤ S₀ * g S₀)
    (f' : ℝ → ℝ) (hf'_nn : ∀ t, S₀ < t → 0 ≤ f' t)
    (hf'_deriv : ∀ t, S₀ < t → HasDerivAt (fun r : ℝ ↦ r * g r) (θ * g t + f' t) t) :
    ∀ x (s : ℝ), S₀ ≤ s → θ * primitive f x s ≤ s * f x s := by
  intro x s hs
  have hprim_eq : ∀ t : ℝ, primitive f x t = ∫ r in (0 : ℝ)..t, g r := fun t ↦ by
    rw [primitive_def]; simp_rw [hfg x]
  let h : ℝ → ℝ := fun t ↦ t * g t - θ * ∫ r in (0 : ℝ)..t, g r
  have hprim_cont : Continuous (fun t ↦ ∫ r in (0 : ℝ)..t, g r) := by
    have heq : (fun t ↦ ∫ r in (0 : ℝ)..t, g r) = fun t ↦ primitive f x t :=
      funext fun t ↦ (hprim_eq t).symm
    rw [heq]
    exact (continuous_primitive hf_cont).comp (continuous_const.prodMk continuous_id)
  have hmono : MonotoneOn h (Ici S₀) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici S₀)
      ((continuous_id.mul hg_cont).sub (continuous_const.mul hprim_cont)).continuousOn
      (f' := f') (fun t ht ↦ by
        have ht' : S₀ < t := by simpa only [interior_Ici, mem_Ioi] using ht
        have h_int : HasDerivAt (fun r : ℝ ↦ θ * ∫ u in (0 : ℝ)..r, g u) (θ * g t) t :=
          (intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
            (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hg_cont.continuousAt).const_mul θ
        exact (((hf'_deriv t ht').sub h_int).congr_deriv (by ring)).hasDerivWithinAt)
      (fun t ht ↦ hf'_nn t (by simpa only [interior_Ici, mem_Ioi] using ht))
  have hle : h S₀ ≤ h s := hmono (Set.mem_Ici.mpr le_rfl) hs hs
  dsimp [h] at hle; rw [hprim_eq s, hfg x s]; linarith

private lemma witnessNonlinSignChanging_hypotheses :
    SatisfiesF1 3 witnessNonlinSignChanging 3 ∧
    SatisfiesF2 3 witnessNonlinSignChanging 1 1 4 ∧
    SatisfiesF3 3 witnessNonlinSignChanging 3 2 ∧
    SatisfiesF4 3 witnessNonlinSignChanging ∧
    witnessNonlinSignChanging 0 (1 / 2) = -1 / 8 := by
  have hcont : Continuous (Function.uncurry witnessNonlinSignChanging) := by
    change Continuous fun p : RN 3 × ℝ ↦ (|p.2| - 1) * |p.2| * p.2; fun_prop
  have hf1 : SatisfiesF1 3 witnessNonlinSignChanging 3 :=
    ⟨hcont, by norm_num, 1, zero_lt_one, 1 / 2, by norm_num, fun _ s _ ↦ by
      rw [witnessNonlinSignChanging_def]
      have hmul : |s * ((|s| - 1) * |s| * s)| = |(|s| - 1)| * |s| ^ 3 := by
        rw [show s * ((|s| - 1) * |s| * s) = (|s| - 1) * |s| * s ^ 2 by ring,
          abs_mul, abs_mul, abs_pow, abs_abs]; ring
      have hfac : |(|s| - 1)| ≤ 1 := abs_le.mpr ⟨by linarith [abs_nonneg s], by linarith⟩
      rw [hmul, one_mul, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg s) 3) hfac⟩
  have hf2 : SatisfiesF2 3 witnessNonlinSignChanging 1 1 4 :=
    ⟨zero_lt_one, zero_lt_one, by norm_num, by norm_num [TauCeti.sobolevConjugate_def],
      fun _ s ↦ by
        rw [witnessNonlinSignChanging_def, one_mul, show (4 : ℝ) - 1 = 3 by norm_num,
          show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact abs_signChanging_cubic_le s⟩
  have hf4 : SatisfiesF4 3 witnessNonlinSignChanging :=
    fun _ _ ↦ by simp [witnessNonlinSignChanging_def]
  have hprim : ∀ x s, primitive witnessNonlinSignChanging x s = |s| ^ 4 / 4 - |s| ^ 3 / 3 := by
    have hnn : ∀ x (t : ℝ), 0 ≤ t →
        primitive witnessNonlinSignChanging x t = t ^ 4 / 4 - t ^ 3 / 3 := fun x t ht ↦ by
      have heq_on : Set.EqOn (fun r : ℝ ↦ r ^ 3 - r ^ 2)
          (witnessNonlinSignChanging x) (uIcc 0 t) := fun r hr ↦ by
        rw [uIcc_of_le ht] at hr; rw [witnessNonlinSignChanging_def, abs_of_nonneg hr.1]; ring
      rw [primitive_def, ← intervalIntegral.integral_congr heq_on, intervalIntegral.integral_sub
        ((continuous_pow 3).intervalIntegrable 0 t) ((continuous_pow 2).intervalIntegrable 0 t),
        integral_pow, integral_pow]; norm_num
    intro x s; rcases le_or_gt 0 s with hs | hs
    · rw [hnn x s hs, abs_of_nonneg hs]
    · rw [← hf4.primitive_even x s, hnn x (-s) (neg_pos.mpr hs).le, abs_of_neg hs]
  have hf3 : SatisfiesF3 3 witnessNonlinSignChanging 3 2 :=
    ⟨by norm_num, by norm_num, fun x s hs _ ↦ by
      rw [hprim x s, witnessNonlinSignChanging_def]
      have h1 : 0 < |s| ^ 4 / 4 - |s| ^ 3 / 3 := by
        rw [show |s| ^ 4 / 4 - |s| ^ 3 / 3 = |s| ^ 3 * (|s| / 4 - 1 / 3) by ring]
        exact mul_pos (pow_pos (by linarith) 3) (by linarith)
      rw [show s * ((|s| - 1) * |s| * s) = |s| ^ 4 - |s| ^ 3 by
        rw [show s * ((|s| - 1) * |s| * s) = (|s| - 1) * |s| * s ^ 2 by ring, ← sq_abs s]; ring]
      exact ⟨h1, by linarith [pow_nonneg (abs_nonneg s) 4]⟩⟩
  exact ⟨hf1, hf2, hf3, hf4, by rw [witnessNonlinSignChanging_def]; norm_num⟩

private lemma witnessNonlinPower_hypotheses :
    SatisfiesF1 3 witnessNonlinPower 4 ∧ SatisfiesF2 3 witnessNonlinPower 1 1 4 ∧
    SatisfiesF3 3 witnessNonlinPower 4 0 ∧ SatisfiesF4 3 witnessNonlinPower := by
  have hcont : Continuous (Function.uncurry witnessNonlinPower) := by
    change Continuous fun p : RN 3 × ℝ ↦ p.2 ^ 3; fun_prop
  have hf1 : SatisfiesF1 3 witnessNonlinPower 4 :=
    ⟨hcont, by norm_num, 1, zero_lt_one, 1, zero_lt_one, fun _ s _ ↦ by
      rw [witnessNonlinPower_def, one_mul, show s * s ^ 3 = s ^ 4 by ring, abs_pow,
        show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]⟩
  have hf2 : SatisfiesF2 3 witnessNonlinPower 1 1 4 :=
    ⟨zero_lt_one, zero_lt_one, by norm_num, by norm_num [TauCeti.sobolevConjugate_def],
      fun _ s ↦ by
        rw [witnessNonlinPower_def, abs_pow, one_mul, show (4 : ℝ) - 1 = 3 by norm_num,
          show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; linarith⟩
  have hf3 : SatisfiesF3 3 witnessNonlinPower 4 0 :=
    ⟨by norm_num, le_rfl, fun x s _ hs0 ↦ by
      have hp : primitive witnessNonlinPower x s = s ^ 4 / 4 := by
        rw [primitive_def]; simpa [witnessNonlinPower_def] using
          (by rw [integral_pow]; norm_num : ∫ t in (0 : ℝ)..s, t ^ 3 = s ^ 4 / 4)
      rw [hp, witnessNonlinPower_def]
      have hs4 : 0 < s ^ 4 := by
        have := pow_pos (abs_pos.mpr hs0) 4
        rw [show |s| ^ 4 = (|s| ^ 2) ^ 2 by ring, sq_abs] at this; linarith
      exact ⟨div_pos hs4 (by norm_num), by linarith⟩⟩
  exact ⟨hf1, hf2, hf3, fun _ s ↦ by simp [witnessNonlinPower_def]; ring⟩

private lemma satisfiesF3_of_odd_nonneg {f : RN 3 → ℝ → ℝ} {θ S₀ : ℝ}
    (hθ : 2 < θ) (hS₀ : 0 ≤ S₀) (hf4 : SatisfiesF4 3 f)
    (hpos_prim : ∀ x (t : ℝ), S₀ ≤ t → t ≠ 0 → 0 < primitive f x t)
    (har : ∀ x (t : ℝ), S₀ ≤ t → θ * primitive f x t ≤ t * f x t) :
    SatisfiesF3 3 f θ S₀ :=
  ⟨hθ, hS₀, fun x s hs hs0 ↦ by
    rcases lt_or_gt_of_ne hs0 with hneg | hpos
    · have hs' : S₀ ≤ -s := by rwa [abs_of_neg hneg] at hs
      have h1 := hpos_prim x (-s) hs' (neg_ne_zero.mpr hs0)
      have h2 := har x (-s) hs'
      rw [hf4.primitive_even] at h1 h2; rw [hf4 x s, neg_mul_neg] at h2; exact ⟨h1, h2⟩
    · have hs' : S₀ ≤ s := by rwa [abs_of_pos hpos] at hs
      exact ⟨hpos_prim x s hs' hs0, har x s hs'⟩⟩

private lemma witnessNonlinExp_hypotheses :
    SatisfiesF1Hat 3 witnessNonlinExp 2 1 ∧ SatisfiesF2 3 witnessNonlinExp 1 1 4 ∧
    SatisfiesF3 3 witnessNonlinExp 4 0 ∧ SatisfiesF4 3 witnessNonlinExp := by
  let g : ℝ → ℝ := fun s ↦ if s = 0 then 0 else s ^ 3 * Real.exp (-1 / s ^ 2)
  have hg_cont : Continuous g := continuous_mul_exp_neg_inv_sq (continuous_pow 3) fun s hs ↦ by
    rw [abs_pow]; have : |s| ^ 2 ≤ 1 := by nlinarith [abs_nonneg s]
    nlinarith [abs_nonneg s]
  have hcont : Continuous (Function.uncurry witnessNonlinExp) := by
    change Continuous fun p : RN 3 × ℝ ↦ g p.2; exact hg_cont.comp continuous_snd
  have hf1h : SatisfiesF1Hat 3 witnessNonlinExp 2 1 :=
    ⟨hcont, by norm_num, zero_lt_one, 1, zero_lt_one, 1, zero_lt_one, fun _ s hs0 hs1 ↦ by
      simp only [witnessNonlinExp_def, hs0, ↓reduceIte, abs_mul, abs_pow,
        abs_of_pos (Real.exp_pos _)]
      rw [mul_assoc, ← Real.exp_add, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        sq_abs, show -1 / s ^ 2 + 1 / s ^ 2 = 0 by ring, Real.exp_zero, mul_one]
      exact pow_le_one₀ (abs_nonneg s) hs1⟩
  have hf2 : SatisfiesF2 3 witnessNonlinExp 1 1 4 :=
    ⟨zero_lt_one, zero_lt_one, by norm_num, by norm_num [TauCeti.sobolevConjugate_def],
      fun _ s ↦ by
        rw [witnessNonlinExp_def, one_mul, show (4 : ℝ) - 1 = 3 by norm_num,
          show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rcases eq_or_ne s 0 with rfl | hs0
        · simp
        · simp only [hs0, ↓reduceIte, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
          linarith [mul_le_of_le_one_right (pow_nonneg (abs_nonneg s) 3) (exp_neg_inv_sq_le_one s)]⟩
  have hf4 : SatisfiesF4 3 witnessNonlinExp := fun _ s ↦ by
    rw [witnessNonlinExp_def, witnessNonlinExp_def]
    by_cases hs0 : s = 0; · subst hs0; simp
    · simp only [neg_ne_zero.mpr hs0, hs0, ↓reduceIte]; ring_nf
  have h_pos_nonneg : ∀ x (s : ℝ), 0 ≤ s →
      4 * primitive witnessNonlinExp x s ≤ s * witnessNonlinExp x s :=
    ar_ineq_of_hasDeriv hcont hg_cont (fun _ _ ↦ rfl)
      (by rw [intervalIntegral.integral_same, mul_zero, zero_mul])
      (fun t ↦ 2 * t * Real.exp (-1 / t ^ 2))
      (fun _ ht ↦ mul_nonneg (by positivity) (Real.exp_pos _).le) fun t ht ↦ by
        have hd := (by simpa using hasDerivAt_pow 4 t :
          HasDerivAt (fun r : ℝ ↦ r ^ 4) (4 * t ^ 3) t).mul (hasDerivAt_neg_inv_sq ht.ne').exp
        refine (hd.congr_of_eventuallyEq (Filter.Eventually.mono (isOpen_Ioi.mem_nhds ht)
          fun r hr ↦ by simp only [g, hr.ne', ↓reduceIte, Pi.mul_apply]; ring)).congr_deriv ?_
        simp only [g, ht.ne', ↓reduceIte]; field_simp [ht.ne']
  exact ⟨hf1h, hf2, satisfiesF3_of_odd_nonneg (by norm_num) le_rfl hf4 (fun _ t ht ht0 ↦ by
    have htp : 0 < t := lt_of_le_of_ne ht ht0.symm
    rw [primitive_def]; change 0 < ∫ r in (0 : ℝ)..t, g r
    exact intervalIntegral.integral_pos htp hg_cont.continuousOn (fun r hr ↦ by
      dsimp [g]; split_ifs
      · exact le_rfl
      · exact mul_nonneg (pow_nonneg hr.1.le 3) (Real.exp_pos _).le)
      ⟨t, right_mem_Icc.mpr ht, by
        simp only [g, ht0, ↓reduceIte]; exact mul_pos (pow_pos htp 3) (Real.exp_pos _)⟩)
    h_pos_nonneg, hf4⟩

private lemma witnessNonlinExpSignChanging_hypotheses :
    SatisfiesF1Hat 3 witnessNonlinExpSignChanging 2 1 ∧
    SatisfiesF2 3 witnessNonlinExpSignChanging 1 1 4 ∧
    SatisfiesF3 3 witnessNonlinExpSignChanging 3 4 ∧
    SatisfiesF4 3 witnessNonlinExpSignChanging ∧
    witnessNonlinExpSignChanging 0 (1 / 2) < 0 := by
  let g : ℝ → ℝ := fun s ↦ if s = 0 then 0 else (|s| - 1) * |s| * s * Real.exp (-1 / s ^ 2)
  have hp_bd : ∀ s : ℝ, |s| ≤ 1 → |(|s| - 1) * |s| * s| ≤ |s| := fun s hs ↦ by
    rw [abs_mul, abs_mul, abs_abs]
    have hfac : |(|s| - 1)| ≤ 1 := abs_le.mpr ⟨by linarith [abs_nonneg s], by linarith⟩
    exact (mul_le_mul_of_nonneg_right (mul_le_mul hfac hs (abs_nonneg s) zero_le_one)
      (abs_nonneg s)).trans (by linarith)
  have hg_cont : Continuous g := continuous_mul_exp_neg_inv_sq
    (((continuous_abs.sub continuous_const).mul continuous_abs).mul continuous_id) hp_bd
  have hcont : Continuous (Function.uncurry witnessNonlinExpSignChanging) := by
    change Continuous fun p : RN 3 × ℝ ↦ g p.2; exact hg_cont.comp continuous_snd
  have hf1h : SatisfiesF1Hat 3 witnessNonlinExpSignChanging 2 1 :=
    ⟨hcont, by norm_num, zero_lt_one, 1, zero_lt_one, 1, zero_lt_one, fun _ s hs0 hs1 ↦ by
      simp only [witnessNonlinExpSignChanging_def, hs0, ↓reduceIte]
      rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc (|(|s| - 1) * |s| * s|),
        ← Real.exp_add, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs,
        show -1 / s ^ 2 + 1 / s ^ 2 = 0 by ring, Real.exp_zero, mul_one]
      exact (hp_bd s hs1).trans hs1⟩
  have hf2 : SatisfiesF2 3 witnessNonlinExpSignChanging 1 1 4 :=
    ⟨zero_lt_one, zero_lt_one, by norm_num, by norm_num [TauCeti.sobolevConjugate_def],
      fun _ s ↦ by
        rw [witnessNonlinExpSignChanging_def, one_mul, show (4 : ℝ) - 1 = 3 by norm_num,
          show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rcases eq_or_ne s 0 with rfl | hs0
        · simp
        · simp only [hs0, ↓reduceIte]
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact (mul_le_mul_of_nonneg_left (exp_neg_inv_sq_le_one s) (abs_nonneg _)).trans
            (by linarith [abs_signChanging_cubic_le s])⟩
  have hf4 : SatisfiesF4 3 witnessNonlinExpSignChanging := fun _ s ↦ by
    rw [witnessNonlinExpSignChanging_def, witnessNonlinExpSignChanging_def]
    by_cases hs0 : s = 0; · subst hs0; simp
    · simp only [neg_ne_zero.mpr hs0, hs0, ↓reduceIte, abs_neg, neg_sq]; ring
  have hg_nn : ∀ t : ℝ, 1 ≤ t → 0 ≤ g t := fun t ht ↦ by
    simp only [g, (by linarith : t ≠ 0), ↓reduceIte, abs_of_nonneg (by linarith : 0 ≤ t)]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
      (Real.exp_pos _).le
  have hg_01 : ∀ t ∈ Icc (0 : ℝ) 1, -(1 : ℝ) ≤ g t ∧ g t ≤ 0 := fun t ⟨ht0, ht1⟩ ↦ by
    by_cases htz : t = 0
    · subst htz; rw [show g 0 = 0 from (by simp [g])]; norm_num
    · simp only [g, htz, ↓reduceIte, abs_of_nonneg ht0]
      have hnn : 0 ≤ (1 - t) * t * t := mul_nonneg (mul_nonneg (by linarith) ht0) ht0
      have hle1 : (1 - t) * t * t ≤ 1 := by
        calc (1 - t) * t * t ≤ 1 * 1 * 1 :=
              mul_le_mul (mul_le_mul (by linarith) ht1 ht0 zero_le_one) ht1 ht0 (by positivity)
          _ = 1 := by norm_num
      have h2 := mul_le_mul hle1 (exp_neg_inv_sq_le_one t) (Real.exp_pos _).le zero_le_one
      have h3 := mul_nonneg hnn (Real.exp_pos (-1 / t ^ 2)).le
      rw [show (t - 1) * t * t * Real.exp (-1 / t ^ 2) =
        -((1 - t) * t * t * Real.exp (-1 / t ^ 2)) by ring]
      exact ⟨by linarith, by linarith⟩
  have hint4_pos : 0 < ∫ t in (0 : ℝ)..4, g t := by
    have hsp1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hg_cont.intervalIntegrable 0 1) (hg_cont.intervalIntegrable 1 2)
    have hsp2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hg_cont.intervalIntegrable 0 2) (hg_cont.intervalIntegrable 2 4)
    have h01 := le_integral_of_const_le zero_le_one hg_cont fun t ht ↦ (hg_01 t ht).1
    have h12 := intervalIntegral.integral_nonneg (μ := volume) (by norm_num : (1 : ℝ) ≤ 2)
      fun t ht ↦ hg_nn t ht.1
    have h24 := le_integral_of_const_le (c := 3) (by norm_num : (2 : ℝ) ≤ 4) hg_cont fun t ht ↦ by
      simp only [g, (by linarith [ht.1] : t ≠ 0), ↓reduceIte,
        abs_of_nonneg (by linarith [ht.1] : 0 ≤ t)]
      have hexpt : (3 / 4 : ℝ) ≤ Real.exp (-1 / t ^ 2) :=
        (by linarith [Real.add_one_le_exp (-1 / 4 : ℝ)] : (3 / 4 : ℝ) ≤ Real.exp (-1 / 4)).trans
          (Real.exp_le_exp.mpr (by
            rw [neg_div, neg_div, neg_le_neg_iff]
            exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by nlinarith [ht.1])))
      exact le_trans (by norm_num) (mul_le_mul (mul_le_mul (mul_le_mul
        (by linarith [ht.1] : (1 : ℝ) ≤ t - 1)
        ht.1 (by norm_num) (by linarith [ht.1])) ht.1 (by norm_num) (by nlinarith [ht.1]))
        hexpt (by norm_num)
        (mul_nonneg (by nlinarith [ht.1]) (by linarith [ht.1])))
    linarith
  have h4_ar : 3 * ∫ r in (0 : ℝ)..4, g r ≤ 4 * g 4 := by
    have hg4 : (180 : ℝ) ≤ 4 * g 4 := by
      simp only [g, show (4 : ℝ) ≠ 0 by norm_num, ↓reduceIte,
        abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      rw [show (-1 : ℝ) / 4 ^ 2 = -1 / 16 by norm_num]; linarith [Real.add_one_le_exp (-1 / 16 : ℝ)]
    have hsp := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hg_cont.intervalIntegrable 0 1) (hg_cont.intervalIntegrable 1 4)
    have h01_le := integral_le_of_le_const zero_le_one hg_cont fun t ht ↦ (hg_01 t ht).2
    have hm := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (1 : ℝ) ≤ 4)
      (hg_cont.intervalIntegrable 1 4)
      ((show Continuous fun t : ℝ ↦ t ^ 3 - t ^ 2 from
        (continuous_pow 3).sub (continuous_pow 2)).intervalIntegrable 1 4) fun t ht ↦ by
        simp only [g, (by linarith [ht.1] : t ≠ 0), ↓reduceIte,
          abs_of_nonneg (by linarith [ht.1] : 0 ≤ t)]
        have hp : 0 ≤ (t - 1) * t * t :=
          mul_nonneg (mul_nonneg (by linarith [ht.1]) (by linarith [ht.1])) (by linarith [ht.1])
        exact (mul_le_mul_of_nonneg_left (exp_neg_inv_sq_le_one t) hp).trans (le_of_eq (by ring))
    rw [intervalIntegral.integral_sub ((continuous_pow 3).intervalIntegrable 1 4)
      ((continuous_pow 2).intervalIntegrable 1 4), integral_pow, integral_pow] at hm
    norm_num at hm; linarith
  have h_pos_nonneg : ∀ x (s : ℝ), 4 ≤ s →
      3 * primitive witnessNonlinExpSignChanging x s ≤ s * witnessNonlinExpSignChanging x s :=
    ar_ineq_of_hasDeriv hcont hg_cont (fun _ _ ↦ rfl) h4_ar
      (fun t ↦ (t ^ 3 + 2 * t - 2) * Real.exp (-1 / t ^ 2))
      (fun t ht ↦ mul_nonneg (by linarith [pow_nonneg (by linarith : 0 ≤ t) 3])
        (Real.exp_pos _).le) fun t ht ↦ by
        have ht_pos : 0 < t := by linarith
        have hd :=
          ((by simpa using hasDerivAt_pow 4 t : HasDerivAt (fun r : ℝ ↦ r ^ 4) (4 * t ^ 3) t).sub
            (by simpa using hasDerivAt_pow 3 t :
              HasDerivAt (fun r : ℝ ↦ r ^ 3) (3 * t ^ 2) t)).mul
            (hasDerivAt_neg_inv_sq ht_pos.ne').exp
        refine (hd.congr_of_eventuallyEq (Filter.Eventually.mono (isOpen_Ioi.mem_nhds ht_pos)
          fun r hr ↦ by
            simp only [g, hr.ne', ↓reduceIte, abs_of_pos hr, Pi.mul_apply, Pi.sub_apply]
            ring)).congr_deriv ?_
        simp only [g, ht_pos.ne', ↓reduceIte, abs_of_pos ht_pos, Pi.sub_apply]
        field_simp [ht_pos.ne']; ring
  have hf3 : SatisfiesF3 3 witnessNonlinExpSignChanging 3 4 :=
    satisfiesF3_of_odd_nonneg (by norm_num) (by norm_num) hf4 (fun _ t ht _ ↦ by
      rw [primitive_def]; change 0 < ∫ r in (0 : ℝ)..t, g r
      have := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hg_cont.intervalIntegrable 0 4) (hg_cont.intervalIntegrable 4 t)
      have := intervalIntegral.integral_nonneg (μ := volume) ht
        fun r hr ↦ hg_nn r (by linarith [hr.1])
      linarith) h_pos_nonneg
  refine ⟨hf1h, hf2, hf3, hf4, ?_⟩
  rw [witnessNonlinExpSignChanging_def]
  simp only [show (1 / 2 : ℝ) ≠ 0 by norm_num, ↓reduceIte,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  exact mul_neg_of_neg_of_pos (by norm_num) (Real.exp_pos _)

private lemma witnessPotVanishing_props :
    SatisfiesV1 3 witnessPotVanishing ∧ negPotSet witnessPotVanishing ⊆ ball (0 : RN 3) 1 ∧
    ((∀ x, 0 ≤ witnessPotVanishing x) →
      ∃ x₀ r₀ V_inf, HasLocalPotBound witnessPotVanishing x₀ r₀ V_inf ∧ ‖x₀‖ + r₀ < 1) := by
  have hVc : Continuous witnessPotVanishing :=
    (continuous_const.add (continuous_norm.pow 4)).inv₀ fun x ↦
      (add_pos_of_pos_of_nonneg zero_lt_one (pow_nonneg (norm_nonneg x) 4)).ne'
  have hVnn : ∀ x, 0 ≤ witnessPotVanishing x := fun x ↦ by rw [witnessPotVanishing_def]; positivity
  have hloc : HasLocalPotBound witnessPotVanishing 0 (1 / 2) 2 :=
    ⟨by norm_num, by norm_num, fun x _ ↦ by
      rw [witnessPotVanishing_def]
      exact (inv_le_one_of_one_le₀ (by linarith [pow_nonneg (norm_nonneg x) 4])).trans
        (by norm_num)⟩
  refine ⟨⟨hVc, Or.inl ⟨hVnn, 0, 1 / 2, 2, hloc⟩⟩,
    by rw [negPotSet_eq_empty_iff.mpr hVnn]; exact empty_subset _,
    fun _ ↦ ⟨0, 1 / 2, 2, hloc, by norm_num⟩⟩

private lemma witnessPotSignChanging_props :
    SatisfiesV1 3 witnessPotSignChanging ∧ negPotSet witnessPotSignChanging ⊆ ball (0 : RN 3) 1 ∧
    (∀ x, (1 : ℝ) ≤ ‖x‖ → 0 ≤ witnessPotSignChanging x) ∧ witnessPotSignChanging 0 = -1 ∧
    ((∀ x, 0 ≤ witnessPotSignChanging x) →
      ∃ x₀ r₀ V_inf, HasLocalPotBound witnessPotSignChanging x₀ r₀ V_inf ∧ ‖x₀‖ + r₀ < 1) := by
  let B : ℝ := volume.real (ball (0 : RN 3) 1)
  have hB0 : 0 ≤ B := measureReal_nonneg
  let T : ℝ := bestSobolevConst 3
  have hT_pos : 0 < T := bestSobolevConst_pos (by decide : 3 ≤ 3)
  let r : ℝ := witnessNegRad3
  have hr_pos : 0 < r :=
    lt_min (by norm_num) (Real.rpow_pos_of_pos (div_pos hT_pos (by linarith)) _)
  have hr_half : r ≤ 1 / 2 := min_le_left _ _
  have hr_sq : r ^ 2 ≤ T / (4 * (B + 1)) :=
    (pow_le_pow_left₀ hr_pos.le (min_le_right _ _) 2).trans_eq (by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
        show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one])
  have hVc : Continuous witnessPotSignChanging :=
    (continuous_const.mul ((continuous_const.sub
      ((continuous_norm.div_const _).pow 2)).max continuous_const)).add
      ((continuous_const.add (continuous_norm.pow 4)).inv₀ fun x ↦
        (add_pos_of_pos_of_nonneg zero_lt_one (pow_nonneg (norm_nonneg x) 4)).ne')
  have hpos_ext : ∀ x, r ≤ ‖x‖ → 0 < witnessPotSignChanging x := fun x hx ↦ by
    have h1 : 1 ≤ (‖x‖ / r) ^ 2 := by
      simpa using pow_le_pow_left₀ zero_le_one ((one_le_div hr_pos).mpr hx) 2
    rw [witnessPotSignChanging, max_eq_right (by linarith : 1 - (‖x‖ / r) ^ 2 ≤ 0),
      mul_zero, zero_add]; positivity
  have hneg_sub : negPotSet witnessPotSignChanging ⊆ ball (0 : RN 3) r := fun x hx ↦ by
    rw [mem_ball_zero_iff]; by_contra! hge
    exact (mem_negPotSet_iff.mp hx).not_ge (hpos_ext x hge).le
  have hneg_ge : ∀ x, -(2 : ℝ) ≤ witnessPotSignChanging x := fun x ↦ by
    have : max (1 - (‖x‖ / r) ^ 2) 0 ≤ 1 := max_le (by linarith [sq_nonneg (‖x‖ / r)]) zero_le_one
    have : 0 ≤ (1 + ‖x‖ ^ 4)⁻¹ := by positivity
    rw [witnessPotSignChanging]; linarith
  have hvol_lt :
      (2 : ℝ) * (volume.real (negPotSet witnessPotSignChanging)) ^ ((2 : ℝ) / (3 : ℝ)) < T := by
    let _ : Nontrivial (RN 3) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
    have hvol_ball : volume.real (ball (0 : RN 3) r) = r ^ 3 * B := by
      have h1 := Measure.addHaar_ball (μ := (volume : Measure (RN 3))) 0 (r := r) hr_pos.le
      have h2 := Measure.addHaar_ball (μ := (volume : Measure (RN 3))) 0 (r := 1) zero_le_one
      rw [finrank_euclideanSpace_fin, one_pow, ENNReal.ofReal_one, one_mul] at h2
      rw [measureReal_def, h1, finrank_euclideanSpace_fin, ← h2, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg hr_pos.le _)]; rfl
    have hrpow_le : volume.real (negPotSet witnessPotSignChanging) ^ ((2 : ℝ) / (3 : ℝ)) ≤
        r ^ 2 * B ^ ((2 : ℝ) / (3 : ℝ)) := by
      have hrp := Real.rpow_le_rpow (z := (2 : ℝ) / (3 : ℝ)) measureReal_nonneg
        ((measureReal_mono hneg_sub isBounded_ball.measure_lt_top.ne).trans_eq hvol_ball)
        (by positivity)
      rwa [Real.mul_rpow (pow_nonneg hr_pos.le _) hB0, ← Real.rpow_natCast r 3,
        ← Real.rpow_mul hr_pos.le, show ((3 : ℕ) : ℝ) * ((2 : ℝ) / 3) = 2 by norm_num,
        Real.rpow_two] at hrp
    have hB_pow : B ^ ((2 : ℝ) / (3 : ℝ)) ≤ B + 1 := by
      rcases le_or_gt B 1 with hB1 | hB1
      · exact (Real.rpow_le_one hB0 hB1 (by positivity)).trans (by linarith)
      · exact (Real.rpow_le_rpow_of_exponent_le hB1.le (by norm_num : (2 : ℝ) / 3 ≤ 1)).trans
          (by rw [Real.rpow_one]; linarith)
    calc 2 * volume.real (negPotSet witnessPotSignChanging) ^ ((2 : ℝ) / (3 : ℝ))
        ≤ 2 * (r ^ 2 * B ^ ((2 : ℝ) / (3 : ℝ))) := by gcongr
      _ ≤ 2 * (T / (4 * (B + 1)) * (B + 1)) := by gcongr
      _ < T := by field_simp [show B + 1 ≠ 0 by linarith]; linarith
  have h0 : witnessPotSignChanging 0 = -1 := by simp [witnessPotSignChanging]; norm_num
  have hne : (negPotSet witnessPotSignChanging).Nonempty :=
    ⟨0, by rw [mem_negPotSet_iff, h0]; norm_num⟩
  have hbdd : Bornology.IsBounded (negPotSet witnessPotSignChanging) :=
    isBounded_ball.subset hneg_sub
  have hinf_gt : -(T / (volume.real (negPotSet witnessPotSignChanging)) ^ ((2 : ℝ) / (3 : ℝ))) <
      sInf (witnessPotSignChanging '' negPotSet witnessPotSignChanging) := by
    have hp_pos : 0 < (volume.real (negPotSet witnessPotSignChanging)) ^ ((2 : ℝ) / (3 : ℝ)) :=
      Real.rpow_pos_of_pos (ENNReal.toReal_pos
        ((isOpen_lt hVc continuous_const).measure_pos volume hne).ne' hbdd.measure_lt_top.ne) _
    exact (by linarith [(lt_div_iff₀ hp_pos).mpr hvol_lt] :
      -(T / (volume.real (negPotSet witnessPotSignChanging)) ^ ((2 : ℝ) / (3 : ℝ))) < -2).trans_le
      (le_csInf (hne.image _) fun _ ⟨x, _, hx⟩ ↦ hx ▸ hneg_ge x)
  exact ⟨⟨hVc, Or.inr ⟨hne, hbdd, hinf_gt⟩⟩, hneg_sub.trans (ball_subset_ball (by linarith)),
    fun x hx ↦ (hpos_ext x (by linarith)).le, h0,
    fun hnn ↦ (not_lt_of_ge (hnn 0) (by rw [h0]; norm_num)).elim⟩

end ConcreteExamples

/-! ### 3. Joint non-vacuity witnesses for all main theorems on `RN 3` -/

section NonVacuityWitnesses

private lemma continuous_div_max_norm (c : ℝ) : Continuous fun x : RN 3 ↦ c / (max ‖x‖ 1) :=
  continuous_const.div (continuous_norm.max continuous_const) fun _ ↦
    (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).ne'

private lemma radialGlue_props {V₀ V_out : RN 3 → ℝ} {R : ℝ} (hVc₀ : Continuous V₀)
    (hV₀_ext : ∀ x, (1 : ℝ) ≤ ‖x‖ → 0 ≤ V₀ x) (hV_out_c : Continuous V_out)
    (hV_out_nn : ∀ x, (1 : ℝ) ≤ ‖x‖ → 0 ≤ V_out x) (hR : 1 < R) :
    let V := witnessPotRadialGlue V₀ V_out 1 R
    Continuous V ∧ EqOn V V₀ (ball (0 : RN 3) 1) ∧ (∀ x, (1 : ℝ) ≤ ‖x‖ → 0 ≤ V x) :=
  ⟨continuous_witnessPotRadialGlue hVc₀ hV_out_c 1 R, eqOn_witnessPotRadialGlue hR, fun _ hx ↦
    witnessPotRadialGlue_nonneg_of_ge hV₀_ext hV_out_nn hx⟩

private lemma radialGlue_vanishing_props {V_out : RN 3 → ℝ} {R : ℝ}
    (hV_out_c : Continuous V_out) (hV_out_nn : ∀ x, (1 : ℝ) ≤ ‖x‖ → 0 ≤ V_out x) (hR : 1 < R) :
    let V := witnessPotRadialGlue witnessPotVanishing V_out 1 R
    Continuous V ∧ (∀ x, 0 ≤ V x) ∧ EqOn V witnessPotVanishing (ball (0 : RN 3) 1) ∧
      SatisfiesV1 3 V := by
  have hnn₀ : ∀ x, 0 ≤ witnessPotVanishing x := fun x ↦ by
    rw [witnessPotVanishing_def]; positivity
  obtain ⟨hVc, hEq, -⟩ := radialGlue_props witnessPotVanishing_props.1.continuous
    (fun x _ ↦ hnn₀ x) hV_out_c hV_out_nn hR
  have hnn := witnessPotRadialGlue_nonneg hR hnn₀ hV_out_nn
  refine ⟨hVc, hnn, hEq, hVc, Or.inl ⟨hnn, 0, 1 / 2, 2, ⟨by norm_num, by norm_num, fun x hx ↦ ?_⟩⟩⟩
  rw [hEq (ball_subset_ball (by norm_num) hx), witnessPotVanishing_def]
  exact (inv_le_one_of_one_le₀ (by linarith [pow_nonneg (norm_nonneg x) 4])).trans (by norm_num)

private lemma radialGlue_inv_v2 {V₀ : RN 3 → ℝ} (hVc₀ : Continuous V₀)
    (hV₀_ext : ∀ x, (1 : ℝ) ≤ ‖x‖ → 0 ≤ V₀ x) {Λ : ℝ} (hΛ : 0 < Λ) :
    let V := witnessPotRadialGlue V₀ (fun x ↦ Λ / (max ‖x‖ 1)) 1 2
    Continuous V ∧ EqOn V V₀ (ball (0 : RN 3) 1) ∧ (∀ x, (1 : ℝ) ≤ ‖x‖ → 0 ≤ V x) ∧
      SatisfiesV2 3 V 3 2 Λ := by
  obtain ⟨hVc, hEq, hnn⟩ := radialGlue_props hVc₀ hV₀_ext (continuous_div_max_norm Λ)
    (fun _ _ ↦ by positivity) (by norm_num : (1 : ℝ) < 2)
  refine ⟨hVc, hEq, hnn, hΛ, by norm_num, fun x hx ↦ ?_⟩
  rw [witnessPotRadialGlue_eq_out (by norm_num) hx, max_eq_left (by linarith), Nat.cast_ofNat,
    show ((3 : ℝ) - 2) * (3 - 2) = 1 by norm_num, Real.rpow_one]
  field_simp [(by linarith : (0 : ℝ) < ‖x‖).ne']; rfl

private lemma radialGlue_exp_vanishing {Λ μ R : ℝ} {φ : RN 3 → ℝ} (hφ : Continuous φ)
    (hR : 1 < R) (hΛ : 0 ≤ Λ) :
    let V := witnessPotRadialGlue witnessPotVanishing
      (fun x ↦ Λ * Real.exp (-μ * (φ x) ^ 2)) 1 R
    Continuous V ∧ (∀ x, 0 ≤ V x) ∧ EqOn V witnessPotVanishing (ball (0 : RN 3) 1) ∧
      ∀ x, R ≤ ‖x‖ → Λ ≤ Real.exp (μ * (φ x) ^ 2) * V x := by
  have hc_out : Continuous fun x : RN 3 ↦ Λ * Real.exp (-μ * (φ x) ^ 2) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (hφ.pow 2)))
  obtain ⟨hVc, hnn, hEq, -⟩ := radialGlue_vanishing_props hc_out (fun _ _ ↦ by positivity) hR
  refine ⟨hVc, hnn, hEq, fun x hx ↦ ?_⟩
  rw [witnessPotRadialGlue_eq_out hR hx, neg_mul]; exact le_exp_mul_exp_neg Λ (μ * (φ x) ^ 2)

private lemma exists_staircasePot_ge {V₀ : RN 3 → ℝ} (hVc₀ : Continuous V₀)
    (hV₀_ext : ∀ x, (1 : ℝ) ≤ ‖x‖ → 0 ≤ V₀ x) {Λ : ℕ → ℝ} (hΛ_pos : ∀ j, 0 < Λ j) :
    ∃ V : RN 3 → ℝ, Continuous V ∧ EqOn V V₀ (ball (0 : RN 3) 1) ∧ (∀ x, V₀ x ≤ V x) ∧
      (∀ x, (1 : ℝ) ≤ ‖x‖ → 0 ≤ V x) ∧ ∀ (j : ℕ) (x : RN 3), (j : ℝ) + 2 ≤ ‖x‖ → Λ j ≤ V x := by
  let A : ℕ → ℝ := fun m ↦
    (Finset.range (m + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m)⟩ Λ
  have hA_ge : ∀ {j m}, j ≤ m → Λ j ≤ A m := fun hjm ↦
    Finset.le_sup' Λ (Finset.mem_range.mpr (Nat.lt_succ_of_le hjm))
  have hA_pos : ∀ m, 0 < A m := fun m ↦ (hΛ_pos 0).trans_le (hA_ge (Nat.zero_le m))
  let ψ : ℕ → ℝ → ℝ := fun m ↦
    tentBump ((m : ℝ) + 1) ((m : ℝ) + 2) ((m : ℝ) + 3) ((m : ℝ) + 4) (A m)
  have hψ_nn : ∀ m r, 0 ≤ ψ m r := fun m _ ↦ tentBump_nonneg (hA_pos m).le _ _ _ _ _
  have hψ_zero : ∀ (m : ℕ) (r : ℝ), r ≤ (m : ℝ) + 1 → ψ m r = 0 := fun m r hr ↦
    tentBump_eq_zero_of_le (a := (m : ℝ) + 1) (b := (m : ℝ) + 2) (by linarith) hr
  have hsupp : ∀ (m : ℕ) (r : ℝ), r ≤ (m : ℝ) → ψ m r = 0 := fun m r hr ↦
    hψ_zero m r (by linarith)
  let V : RN 3 → ℝ := radialBumpSum V₀ ψ
  have hV_eq : ∀ (M : ℕ) (x : RN 3), ‖x‖ ≤ M →
      V x = V₀ x + ∑ m ∈ Finset.range M, ψ m ‖x‖ := radialBumpSum_eq_sum hsupp
  have hV_ge_base : ∀ x, V₀ x ≤ V x := fun x ↦
    le_add_of_nonneg_right (Finset.sum_nonneg fun m _ ↦ hψ_nn m ‖x‖)
  refine ⟨V, continuous_radialBumpSum hVc₀ (fun _ ↦ continuous_tentBump _ _ _ _ _) hsupp,
    fun x hx ↦ by
      have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
      rw [hV_eq 1 x (by rw [Nat.cast_one]; exact hx1.le), Finset.sum_eq_zero
        fun m _ ↦ hψ_zero m ‖x‖ (by linarith [hx1, Nat.cast_nonneg (α := ℝ) m]), add_zero],
    hV_ge_base, fun x hx ↦ (hV₀_ext x hx).trans (hV_ge_base x), fun j x hx ↦ ?_⟩
  let k := Nat.floor ‖x‖; let m := k - 2
  have hm_eq : (m : ℝ) + 2 = k := by
    exact_mod_cast Nat.sub_add_cancel
      (Nat.le_floor (by rw [Nat.cast_ofNat]; linarith [hx, Nat.cast_nonneg (α := ℝ) j]))
  have hψm : ψ m ‖x‖ = A m := tentBump_eq_of_mem (by linarith) (by linarith)
    (hm_eq.symm ▸ Nat.floor_le (norm_nonneg x)) (by linarith [Nat.lt_floor_add_one ‖x‖, hm_eq])
  let M := max (Nat.ceil ‖x‖ + 1) (m + 1)
  have hVx_ge : A m ≤ V x := by
    rw [hV_eq M x ((Nat.le_ceil ‖x‖).trans
      (by exact_mod_cast le_trans (Nat.le_succ _) (le_max_left _ _)))]
    have hV₀_nn : 0 ≤ V₀ x := hV₀_ext x (by linarith [Nat.cast_nonneg (α := ℝ) j])
    have hsum := Finset.single_le_sum (s := Finset.range M) (f := fun i ↦ ψ i ‖x‖)
      (fun i _ ↦ hψ_nn i ‖x‖)
      (Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_right _ _)))
    linarith [hψm]
  have hjm : j ≤ m := by
    have hjx : ((j + 2 : ℕ) : ℝ) ≤ ‖x‖ := by push_cast; exact hx
    have hjk : j + 2 ≤ k := Nat.le_floor hjx; omega
  exact (hA_ge hjm).trans hVx_ge

private lemma exists_staircasePot_signChanging {Λ : ℕ → ℝ} (hΛ_pos : ∀ j, 0 < Λ j) :
    ∃ V : RN 3 → ℝ, Continuous V ∧ EqOn V witnessPotSignChanging (ball (0 : RN 3) 1) ∧
      (∀ x, (1 : ℝ) ≤ ‖x‖ → 0 ≤ V x) ∧ V 0 = -1 ∧ SatisfiesV1 3 V ∧
      ∀ (j : ℕ) (x : RN 3), (j : ℝ) + 2 ≤ ‖x‖ → Λ j ≤ V x := by
  obtain ⟨hV₀, hneg, hpos_ext, h0, hloc⟩ := witnessPotSignChanging_props
  obtain ⟨V, hVc, hEq, -, hnn_ext, hV_lb⟩ := exists_staircasePot_ge hV₀.continuous hpos_ext hΛ_pos
  obtain ⟨_, _, _, _, _, -, -, -, -, -, -, htrans⟩ :=
    satisfiesV1With_of_eqOn_ball (by decide : 3 ≤ 3) hV₀ hneg hloc
  exact ⟨V, hVc, hEq, hnn_ext, (hEq (mem_ball_self zero_lt_one)).trans h0,
    (htrans hVc hEq hnn_ext).satisfiesV1 (by decide : 1 ≤ 3), hV_lb⟩

private lemma satisfiesV5_staircase {V : RN 3 → ℝ} {Λ : ℕ → ℝ} (hΛ_pos : ∀ j, 0 < Λ j)
    (hV_lb : ∀ (j : ℕ) (x : RN 3), (j : ℝ) + 2 ≤ ‖x‖ → Λ j ≤ V x) :
    SatisfiesV5 3 V 3 (fun j ↦ (j : ℝ) + 2) Λ := fun j ↦
  ⟨by linarith [Nat.cast_nonneg (α := ℝ) j], hΛ_pos j, fun x hx ↦ by
    rw [Nat.cast_ofNat, show ((3 : ℝ) - 2) * (3 - 2) = 1 by norm_num, Real.rpow_one,
      ← one_mul (Λ j)]
    exact mul_le_mul (by linarith [Nat.cast_nonneg (α := ℝ) j]) (hV_lb j x hx)
      (hΛ_pos j).le (norm_nonneg x)⟩

/-- **Joint non-vacuity witness for Theorems 1.1 and 1.3, plus
the simultaneous positive/negative remark (`main.tex` line 255)**: instantiates both
vanishing nonnegative (`witnessPotVanishing`) and genuinely sign-changing (`witnessPotSignChanging`)
baseline potentials paired with the genuinely sign-changing odd nonlinearity
`witnessNonlinSignChanging` (`S₀ = 2 > 0`, `witnessNonlinSignChanging 0 (1/2) < 0`). -/
theorem witness_thm1_1_and_1_3_signChanging (l : ℕ) :
    ∃ (Λ₁ Λ₂ : ℝ), 0 < Λ₁ ∧ 0 < Λ₂ ∧
      (let V₁ := witnessPotRadialGlue witnessPotVanishing
          (fun x ↦ Λ₁ / (max ‖x‖ 1)) 1 2;
        Continuous V₁ ∧ (∀ x, 0 ≤ V₁ x) ∧
        SatisfiesV1 3 V₁ ∧ SatisfiesV2 3 V₁ 3 2 Λ₁ ∧
        ∃ hA₁ : IsAdmissiblePot 3 V₁,
          (∃ (u : WeightedD12 3 V₁ hA₁) (u_cont : RN 3 → ℝ),
            u ≠ 0 ∧ IsWeakSol V₁ witnessNonlinSignChanging u ∧
            IsDistributionalSol (by decide : 3 ≤ 3) V₁ witnessNonlinSignChanging u.toD12 ∧
            Continuous u_cont ∧ u.val =ᵐ[volume] u_cont ∧ (∀ x, 0 < u_cont x)) ∧
          (∃ u : Fin l → WeightedD12 3 V₁ hA₁, (∀ i, u i ≠ 0) ∧
            (∀ i, IsWeakSol V₁ witnessNonlinSignChanging (u i)) ∧
            (∀ i, IsDistributionalSol (by decide : 3 ≤ 3) V₁
              witnessNonlinSignChanging (u i).toD12) ∧
            (∀ i j, i ≠ j → u i ≠ u j ∧ u i ≠ -(u j)))) ∧
      (let V₂ := witnessPotRadialGlue witnessPotSignChanging
          (fun x ↦ Λ₂ / (max ‖x‖ 1)) 1 2;
        Continuous V₂ ∧ V₂ 0 = -1 ∧ (∃ x, V₂ x < 0) ∧
        SatisfiesV1 3 V₂ ∧ SatisfiesV2 3 V₂ 3 2 Λ₂ ∧
        ∃ hA₂ : IsAdmissiblePot 3 V₂,
          (∃ (u_pos u_neg : WeightedD12 3 V₂ hA₂) (u_pos_cont u_neg_cont : RN 3 → ℝ),
            u_pos ≠ 0 ∧ IsWeakSol V₂ witnessNonlinSignChanging u_pos ∧
            IsDistributionalSol (by decide : 3 ≤ 3) V₂ witnessNonlinSignChanging u_pos.toD12 ∧
            Continuous u_pos_cont ∧ u_pos.val =ᵐ[volume] u_pos_cont ∧
            (∀ x, 0 < u_pos_cont x) ∧
            u_neg ≠ 0 ∧ IsWeakSol V₂ witnessNonlinSignChanging u_neg ∧
            IsDistributionalSol (by decide : 3 ≤ 3) V₂ witnessNonlinSignChanging u_neg.toD12 ∧
            Continuous u_neg_cont ∧ u_neg.val =ᵐ[volume] u_neg_cont ∧
            (∀ x, u_neg_cont x < 0)) ∧
          (∃ u : Fin l → WeightedD12 3 V₂ hA₂, (∀ i, u i ≠ 0) ∧
            (∀ i, IsWeakSol V₂ witnessNonlinSignChanging (u i)) ∧
            (∀ i, IsDistributionalSol (by decide : 3 ≤ 3) V₂
              witnessNonlinSignChanging (u i).toD12) ∧
            (∀ i j, i ≠ j → u i ≠ u j ∧ u i ≠ -(u j)))) := by
  obtain ⟨hf1, hf2, hf3, hf4, -⟩ := witnessNonlinSignChanging_hypotheses
  obtain ⟨hV₀_1, hneg₁, hloc₁⟩ := witnessPotVanishing_props
  obtain ⟨Λ_a1, hΛ_a1, hpos₁⟩ := exists_pos_solution_of_satisfiesV1_satisfiesV2 (by decide : 3 ≤ 3)
    hV₀_1 (by norm_num : (1 : ℝ) < 2) hneg₁ hloc₁ hf1 hf2 hf3
  obtain ⟨Λ_b1, _, hmult₁⟩ := exists_multiplicity_of_satisfiesV1_satisfiesV2 (by decide : 3 ≤ 3)
    hV₀_1 (by norm_num : (1 : ℝ) < 2) hneg₁ hloc₁ hf1 hf2 hf3 hf4 l
  let Λ₁ := max Λ_a1 Λ_b1; have hΛ₁ : 0 < Λ₁ := lt_of_lt_of_le hΛ_a1 (le_max_left _ _)
  obtain ⟨hV₁_c, hV₁_eq, -, hV₁_v2⟩ := radialGlue_inv_v2 hV₀_1.continuous
    (fun x _ ↦ by rw [witnessPotVanishing_def]; positivity) hΛ₁
  obtain ⟨-, hV₁_nn, -, hV₁_v1⟩ := radialGlue_vanishing_props (continuous_div_max_norm Λ₁)
    (fun _ _ ↦ by positivity) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨hA₁, hS₁⟩ := hpos₁ (le_max_left _ _) hV₁_c hV₁_eq (fun x _ ↦ hV₁_nn x) hV₁_v2
  obtain ⟨hA₁', hM₁⟩ := hmult₁ (le_max_right _ _) hV₁_c hV₁_eq (fun x _ ↦ hV₁_nn x) hV₁_v2
  obtain ⟨hV₀_2, hneg₂, hpos₂, h0₂, hloc₂⟩ := witnessPotSignChanging_props
  obtain ⟨x₀, r₀, V_inf, α, volBd, hr₀, hV_inf, hα, hvol, hsmall, hrad, htrans⟩ :=
    satisfiesV1With_of_eqOn_ball (by decide : 3 ≤ 3) hV₀_2 hneg₂ hloc₂
  obtain ⟨Λ_a2, hΛ_a2, hpm₂⟩ := exists_pos_and_neg_solutions_of_satisfiesV1With_satisfiesV2
    (by decide : 3 ≤ 3) x₀ hr₀ hV_inf hα hvol hsmall (hrad.trans (by norm_num : (1 : ℝ) < 2))
    hf1 hf2 hf3
  obtain ⟨Λ_b2, _, hmult₂⟩ := exists_multiplicity_of_satisfiesV1With_satisfiesV2
    (by decide : 3 ≤ 3) x₀ hr₀ hV_inf hα hvol hsmall (hrad.trans (by norm_num : (1 : ℝ) < 2))
    hf1 hf2 hf3 hf4 l
  let Λ₂ := max Λ_a2 Λ_b2; have hΛ₂ : 0 < Λ₂ := lt_of_lt_of_le hΛ_a2 (le_max_left _ _)
  obtain ⟨hV₂_c, hV₂_eq, hV₂_nn_ext, hV₂_v2⟩ := radialGlue_inv_v2 hV₀_2.continuous hpos₂ hΛ₂
  have hVW₂ := htrans hV₂_c hV₂_eq hV₂_nn_ext
  have hV₂_0 : witnessPotRadialGlue witnessPotSignChanging
      (fun x ↦ Λ₂ / (max ‖x‖ 1)) 1 2 0 = -1 := (hV₂_eq (mem_ball_self zero_lt_one)).trans h0₂
  refine ⟨Λ₁, Λ₂, hΛ₁, hΛ₂, ⟨hV₁_c, hV₁_nn, hV₁_v1, hV₁_v2, hA₁, hS₁, ?_⟩,
    ⟨hV₂_c, hV₂_0, ⟨0, by linarith⟩, hVW₂.satisfiesV1 (by decide : 1 ≤ 3), hV₂_v2,
      hVW₂.isAdmissiblePot (by decide : 3 ≤ 3), hpm₂ (le_max_left _ _) hVW₂ hV₂_v2,
      hmult₂ (le_max_right _ _) hVW₂ hV₂_v2⟩⟩
  have heq_inst : hA₁' = hA₁ := Subsingleton.elim _ _; subst heq_inst; exact hM₁

/-- **Joint non-vacuity witness for Theorem 4.1**: for `witnessNonlinPower`
(`S₀ = 0`) and baseline `witnessPotVanishing`, yields one `R`-independent threshold
`Λ_tilde_star > 0` simultaneously producing positive solutions at both `R = 2` and `R = 5`. -/
theorem witness_thm4_1_rpow_R_independent :
    ∃ Λ_tilde_star > 0,
      (let V₂ := witnessPotRadialGlue witnessPotVanishing
          (fun x ↦ Λ_tilde_star * 2 ^ 2 / (max ‖x‖ 1) ^ 2) 1 2;
        Continuous V₂ ∧ SatisfiesV1 3 V₂ ∧ SatisfiesV3 3 V₂ 4 2 Λ_tilde_star ∧
        ∃ hA₂ : IsAdmissiblePot 3 V₂,
          ∃ (u : WeightedD12 3 V₂ hA₂) (u_cont : RN 3 → ℝ),
            u ≠ 0 ∧ IsWeakSol V₂ witnessNonlinPower u ∧
            IsDistributionalSol (by decide : 3 ≤ 3) V₂ witnessNonlinPower u.toD12 ∧
            Continuous u_cont ∧ u.val =ᵐ[volume] u_cont ∧ (∀ x, 0 < u_cont x)) ∧
      (let V₅ := witnessPotRadialGlue witnessPotVanishing
          (fun x ↦ Λ_tilde_star * 5 ^ 2 / (max ‖x‖ 1) ^ 2) 1 5;
        Continuous V₅ ∧ SatisfiesV1 3 V₅ ∧ SatisfiesV3 3 V₅ 4 5 Λ_tilde_star ∧
        ∃ hA₅ : IsAdmissiblePot 3 V₅,
          ∃ (u : WeightedD12 3 V₅ hA₅) (u_cont : RN 3 → ℝ),
            u ≠ 0 ∧ IsWeakSol V₅ witnessNonlinPower u ∧
            IsDistributionalSol (by decide : 3 ≤ 3) V₅ witnessNonlinPower u.toD12 ∧
            Continuous u_cont ∧ u.val =ᵐ[volume] u_cont ∧ (∀ x, 0 < u_cont x)) := by
  obtain ⟨hf1, hf2, hf3, -⟩ := witnessNonlinPower_hypotheses
  obtain ⟨hV₀, hneg, hloc⟩ := witnessPotVanishing_props
  obtain ⟨Λ_tilde_star, hΛ, hmain⟩ :=
    exists_pos_solution_of_satisfiesV1_satisfiesV3 (by decide : 3 ≤ 3) hV₀ hneg hloc hf1 hf2 hf3
  have mk_branch : ∀ R : ℝ, 1 < R →
      let V := witnessPotRadialGlue witnessPotVanishing
        (fun x ↦ Λ_tilde_star * R ^ 2 / (max ‖x‖ 1) ^ 2) 1 R;
      Continuous V ∧ SatisfiesV1 3 V ∧ SatisfiesV3 3 V 4 R Λ_tilde_star ∧
      ∃ hA : IsAdmissiblePot 3 V, ∃ (u : WeightedD12 3 V hA) (u_cont : RN 3 → ℝ),
        u ≠ 0 ∧ IsWeakSol V witnessNonlinPower u ∧
        IsDistributionalSol (by decide : 3 ≤ 3) V witnessNonlinPower u.toD12 ∧
        Continuous u_cont ∧ u.val =ᵐ[volume] u_cont ∧ (∀ x, 0 < u_cont x) := fun R hR ↦ by
    let V_out : RN 3 → ℝ := fun x ↦ Λ_tilde_star * R ^ 2 / (max ‖x‖ 1) ^ 2
    have hV_out_c : Continuous V_out := continuous_const.div
      ((continuous_norm.max continuous_const).pow 2)
      fun _ ↦ pow_ne_zero 2 (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).ne'
    let V := witnessPotRadialGlue witnessPotVanishing V_out 1 R
    obtain ⟨hVc, hnn, hEq, hV1⟩ :=
      radialGlue_vanishing_props hV_out_c (fun _ _ ↦ by dsimp [V_out]; positivity) hR
    have hV3 : SatisfiesV3 3 V 4 R Λ_tilde_star := ⟨hΛ, by linarith, fun x hx ↦ by
      dsimp [V, V_out]; rw [witnessPotRadialGlue_eq_out hR hx, max_eq_left (by linarith),
        show ((3 : ℝ) - 2) * (4 - 2) = 2 by norm_num]; simp only [Real.rpow_two]
      exact le_of_eq (by field_simp [(by linarith : (0 : ℝ) < ‖x‖).ne'])⟩
    exact ⟨hVc, hV1, hV3, hmain hR le_rfl hVc hEq (fun x _ ↦ hnn x) hV3⟩
  exact ⟨Λ_tilde_star, hΛ, mk_branch 2 (by norm_num), mk_branch 5 (by norm_num)⟩

/-- **Joint non-vacuity witness for Proposition 1.4**: instantiates
`exists_infinitely_many_solutions_of_satisfiesV5_limsup` on a genuinely non-coercive potential `V`
with `\liminf_{|x| → ∞} V(x) = α` and `witnessNonlinPower`, yielding infinitely many pairs of
nontrivial weak and distributional solutions. -/
theorem witness_prop1_4_noncoercive {α : ℝ} (hα : 0 ≤ α) :
    ∃ (V : RN 3 → ℝ) (R Λ : ℕ → ℝ) (hA : IsAdmissiblePot 3 V),
      SatisfiesV1 3 V ∧ SatisfiesV5 3 V 4 R Λ ∧
      Filter.limsup (fun j : ℕ ↦ ENNReal.ofReal (Λ j / (R j) ^ (((3 : ℝ) - 2) * (4 - 2))))
        Filter.atTop = ⊤ ∧
      Filter.liminf V (Filter.comap norm Filter.atTop) = α ∧
      {u : WeightedD12 3 V hA | u ≠ 0 ∧ IsWeakSol V witnessNonlinPower u}.Infinite ∧
      ∃ u : ℕ → WeightedD12 3 V hA, (∀ n, u n ≠ 0) ∧
        (∀ n, IsWeakSol V witnessNonlinPower (u n)) ∧
        (∀ n, IsDistributionalSol (by decide : 3 ≤ 3) V witnessNonlinPower (u n).toD12) ∧
        (∀ i j, i ≠ j → u i ≠ u j ∧ u i ≠ -(u j)) := by
  obtain ⟨hf1, hf2, hf3, hf4⟩ := witnessNonlinPower_hypotheses
  obtain ⟨V, R, Λ, _, _, _, _, _, hV1, _, hV5, _, _, hlim, _, _, hliminf⟩ :=
    exists_noncoercive_satisfiesV1_satisfiesV5_limsup
      (by decide : 3 ≤ 3) (by norm_num : (2 : ℝ) < 4) hα
  obtain ⟨hA, hinf, u, hu_ne, hu_ws, hu_dist, hu_pair⟩ :=
    exists_infinitely_many_solutions_of_satisfiesV5_limsup (by decide : 3 ≤ 3)
      hV1 hV5 hf1 hf2 hf3 hf4 hlim
  exact ⟨V, R, Λ, hA, hV1, hV5, hlim, hliminf, hinf, u, hu_ne, hu_ws, hu_dist, hu_pair⟩

/-- **Joint non-vacuity witness for Proposition 5.3 (`\label{prop5.3}`, `main.tex` lines
1209--1212) and single-potential `S₀ > 0` infinite multiplicity**:
1. Instantiates `exists_seq_threshold_of_satisfiesV5` directly on the genuinely sign-changing
   baseline potential `witnessPotSignChanging` (`V₀ 0 = -1`) and `witnessNonlinSignChanging`
   (`S₀ = 2 > 0`) with `R j = j + 2`, exhibiting concrete `(Λ_star, V, Λ, φ, l_seq)` satisfying
   every hypothesis and concluding infinitely many pairs of nontrivial solutions.
2. Instantiates `exists_seq_threshold_of_satisfiesV5` on a single continuous potential `V ≥ 1`
   (`EqOn V 1 (ball 0 1)`) with `witnessNonlinSignChanging` (`S₀ = 2 > 0`), yielding infinitely
   many pairs of nontrivial weak and distributional solutions. -/
theorem witness_prop5_3_and_S0_pos_infinite_sols :
    (let R : ℕ → ℝ := fun j ↦ (j : ℝ) + 2;
      ∃ (Λ_star : ℕ → ℕ → ℝ) (V : RN 3 → ℝ) (Λ : ℕ → ℝ) (φ l_seq : ℕ → ℕ),
        (∀ j l, 0 < Λ_star j l) ∧ Continuous V ∧
        EqOn V witnessPotSignChanging (ball (0 : RN 3) 1) ∧
        (∀ x, (1 : ℝ) ≤ ‖x‖ → 0 ≤ V x) ∧ V 0 = -1 ∧ (∃ x, V x < 0) ∧
        SatisfiesV1 3 V ∧ SatisfiesV5 3 V 3 R Λ ∧
        Tendsto l_seq atTop atTop ∧ (∀ i, Λ_star (φ i) (l_seq i) ≤ Λ (φ i)) ∧
        ∃ hA : IsAdmissiblePot 3 V,
          {u : WeightedD12 3 V hA | u ≠ 0 ∧ IsWeakSol V witnessNonlinSignChanging u}.Infinite ∧
          ∃ u : ℕ → WeightedD12 3 V hA, (∀ n, u n ≠ 0) ∧
            (∀ n, IsWeakSol V witnessNonlinSignChanging (u n)) ∧
            (∀ n, IsDistributionalSol (by decide : 3 ≤ 3) V witnessNonlinSignChanging
              (u n).toD12) ∧
            (∀ i j, i ≠ j → u i ≠ u j ∧ u i ≠ -(u j))) ∧
    (∃ (V : RN 3 → ℝ) (hA : IsAdmissiblePot 3 V),
      Continuous V ∧ (∀ x, 1 ≤ V x) ∧ EqOn V (fun _ ↦ 1) (ball (0 : RN 3) 1) ∧
      SatisfiesV1 3 V ∧
      {u : WeightedD12 3 V hA | u ≠ 0 ∧ IsWeakSol V witnessNonlinSignChanging u}.Infinite ∧
      ∃ u : ℕ → WeightedD12 3 V hA, (∀ n, u n ≠ 0) ∧
        (∀ n, IsWeakSol V witnessNonlinSignChanging (u n)) ∧
        (∀ n, IsDistributionalSol (by decide : 3 ≤ 3) V witnessNonlinSignChanging (u n).toD12) ∧
        (∀ i j, i ≠ j → u i ≠ u j ∧ u i ≠ -(u j))) := by
  obtain ⟨hf1, hf2, hf3, hf4, -⟩ := witnessNonlinSignChanging_hypotheses
  let R : ℕ → ℝ := fun j ↦ (j : ℝ) + 2
  have hR_gt : ∀ j : ℕ, (1 : ℝ) < R j := fun j ↦ by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) j]
  obtain ⟨hV₀, hneg, -, -, hloc⟩ := witnessPotSignChanging_props
  obtain ⟨Λ_star, hΛ_star_pos, hmain⟩ := exists_seq_threshold_of_satisfiesV5 (by decide : 3 ≤ 3)
    hV₀ hneg hloc (R := R) hR_gt hf1 hf2 hf3 hf4
  let Λ : ℕ → ℝ := fun m ↦ max (Λ_star m m) 1
  have hΛ_pos : ∀ m, 0 < Λ m := fun m ↦ zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨V, hVc, hEq, hnn_ext, hV_0, hV1, hV_lb⟩ := exists_staircasePot_signChanging hΛ_pos
  have hV5 : SatisfiesV5 3 V 3 R Λ := satisfiesV5_staircase hΛ_pos hV_lb
  have hsol := hmain hVc hEq hnn_ext hV5 (φ := id) (l_seq := id) tendsto_id fun _ ↦ le_max_left _ _
  have hloc₁ : HasLocalPotBound (fun _ : RN 3 ↦ (1 : ℝ)) 0 (1 / 2) 1 :=
    ⟨zero_lt_one, by norm_num, fun _ _ ↦ le_rfl⟩
  obtain ⟨Λ_star₁, -, hmain₁⟩ := exists_seq_threshold_of_satisfiesV5 (by decide : 3 ≤ 3)
    (V₀ := fun _ : RN 3 ↦ (1 : ℝ))
    ⟨continuous_const, Or.inl ⟨fun _ ↦ zero_le_one, 0, 1 / 2, 1, hloc₁⟩⟩
    (by rw [negPotSet_eq_empty_iff.mpr fun _ ↦ zero_le_one]; exact empty_subset _)
    (fun _ ↦ ⟨0, 1 / 2, 1, hloc₁, by rw [norm_zero]; norm_num⟩) (R := R) hR_gt hf1 hf2 hf3 hf4
  let Λ₁ : ℕ → ℝ := fun m ↦ max (Λ_star₁ m m) 1
  have hΛ₁_pos : ∀ m, 0 < Λ₁ m := fun m ↦ zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨V₁, hV₁_c, hV₁_eq, hV₁_ge, hV₁_nn_ext, hV₁_lb⟩ := exists_staircasePot_ge
    (V₀ := fun _ : RN 3 ↦ (1 : ℝ)) continuous_const (fun _ _ ↦ zero_le_one) hΛ₁_pos
  have hV₁_v1' : SatisfiesV1 3 V₁ := ⟨hV₁_c, Or.inl ⟨fun x ↦ zero_le_one.trans (hV₁_ge x),
    0, 1 / 2, 1, ⟨zero_lt_one, by norm_num, fun x hx ↦ by
      rw [hV₁_eq (ball_subset_ball (by norm_num) hx)]⟩⟩⟩
  obtain ⟨hA₁, hinf₁, u₁, hu₁_ne, hu₁_ws, hu₁_dist, hu₁_pair⟩ :=
    hmain₁ hV₁_c hV₁_eq hV₁_nn_ext (satisfiesV5_staircase hΛ₁_pos hV₁_lb)
      (φ := id) (l_seq := id) tendsto_id fun _ ↦ le_max_left _ _
  exact ⟨⟨Λ_star, V, Λ, id, id, hΛ_star_pos, hVc, hEq, hnn_ext, hV_0, ⟨0, by linarith⟩, hV1,
      hV5, tendsto_id, fun _ ↦ le_max_left _ _, hsol⟩,
    ⟨V₁, hA₁, hV₁_c, hV₁_ge, hV₁_eq, hV₁_v1', hinf₁, u₁, hu₁_ne, hu₁_ws, hu₁_dist, hu₁_pair⟩⟩

/-- **Joint non-vacuity witness for Theorems 1.2, 4.2,
5.4, Remark 5.5, and the `±` remark (`main.tex` line 255)**:
pairs `witnessNonlinExp` with `witnessPotVanishing` and linear potential `1 + ‖x‖`. -/
theorem witness_thm1_2_4_2_5_4_and_rem5_5_exp (l : ℕ) :
    (∃ Λ_star > 0, ∃ μ_star > 0,
      let V := witnessPotRadialGlue witnessPotVanishing
        (fun x ↦ Λ_star * Real.exp (-μ_star * ‖x‖ ^ 2)) 1 2;
      Continuous V ∧ SatisfiesV1 3 V ∧ SatisfiesV4 3 V 2 2 Λ_star μ_star ∧
      ∃ hA : IsAdmissiblePot 3 V,
        (∃ (u_pos u_neg : WeightedD12 3 V hA) (u_pos_cont u_neg_cont : RN 3 → ℝ),
          u_pos ≠ 0 ∧ IsWeakSol V witnessNonlinExp u_pos ∧
          IsDistributionalSol (by decide : 3 ≤ 3) V witnessNonlinExp u_pos.toD12 ∧
          Continuous u_pos_cont ∧ u_pos.val =ᵐ[volume] u_pos_cont ∧ (∀ x, 0 < u_pos_cont x) ∧
          u_neg ≠ 0 ∧ IsWeakSol V witnessNonlinExp u_neg ∧
          IsDistributionalSol (by decide : 3 ≤ 3) V witnessNonlinExp u_neg.toD12 ∧
          Continuous u_neg_cont ∧ u_neg.val =ᵐ[volume] u_neg_cont ∧ (∀ x, u_neg_cont x < 0)) ∧
        (∃ u : Fin l → WeightedD12 3 V hA, (∀ i, u i ≠ 0) ∧
          (∀ i, IsWeakSol V witnessNonlinExp (u i)) ∧
          (∀ i, IsDistributionalSol (by decide : 3 ≤ 3) V witnessNonlinExp (u i).toD12) ∧
          (∀ i j, i ≠ j → u i ≠ u j ∧ u i ≠ -(u j)))) ∧
    (∃ Λ_hat > 0, ∃ μ_hat > 0,
      (let V₂ := witnessPotRadialGlue witnessPotVanishing
          (fun x ↦ Λ_hat * Real.exp (-μ_hat * (‖x‖ / 2) ^ 2)) 1 2;
        SatisfiesV6 3 V₂ 2 2 Λ_hat μ_hat ∧
        ∃ hA₂ : IsAdmissiblePot 3 V₂, ∃ (u : WeightedD12 3 V₂ hA₂) (u_cont : RN 3 → ℝ),
          u ≠ 0 ∧ IsWeakSol V₂ witnessNonlinExp u ∧
          IsDistributionalSol (by decide : 3 ≤ 3) V₂ witnessNonlinExp u.toD12 ∧
          Continuous u_cont ∧ u.val =ᵐ[volume] u_cont ∧ (∀ x, 0 < u_cont x)) ∧
      (let V₅ := witnessPotRadialGlue witnessPotVanishing
          (fun x ↦ Λ_hat * Real.exp (-μ_hat * (‖x‖ / 5) ^ 2)) 1 5;
        SatisfiesV6 3 V₅ 2 5 Λ_hat μ_hat ∧
        ∃ hA₅ : IsAdmissiblePot 3 V₅, ∃ (u : WeightedD12 3 V₅ hA₅) (u_cont : RN 3 → ℝ),
          u ≠ 0 ∧ IsWeakSol V₅ witnessNonlinExp u ∧
          IsDistributionalSol (by decide : 3 ≤ 3) V₅ witnessNonlinExp u.toD12 ∧
          Continuous u_cont ∧ u.val =ᵐ[volume] u_cont ∧ (∀ x, 0 < u_cont x))) ∧
    (let V_lin : RN 3 → ℝ := fun x ↦ 1 + ‖x‖;
      ∃ hA_lin : IsAdmissiblePot 3 V_lin,
        {u : WeightedD12 3 V_lin hA_lin | u ≠ 0 ∧ IsWeakSol V_lin witnessNonlinExp u}.Infinite ∧
        ∃ u : ℕ → WeightedD12 3 V_lin hA_lin, (∀ n, u n ≠ 0) ∧
          (∀ n, IsWeakSol V_lin witnessNonlinExp (u n)) ∧
          (∀ n, IsDistributionalSol (by decide : 3 ≤ 3) V_lin witnessNonlinExp (u n).toD12) ∧
          (∀ i j, i ≠ j → u i ≠ u j ∧ u i ≠ -(u j))) := by
  obtain ⟨hf1h, hf2, hf3, hf4⟩ := witnessNonlinExp_hypotheses
  obtain ⟨hV₀, hneg, hloc⟩ := witnessPotVanishing_props
  obtain ⟨x₀, r₀, V_inf, α, volBd, hr₀, hV_inf, hα, hvol, hsmall, hrad, htrans⟩ :=
    satisfiesV1With_of_eqOn_ball (by decide : 3 ≤ 3) hV₀ hneg hloc
  obtain ⟨Λ₁, hΛ₁, μ₁, hμ₁, hpm₁⟩ := exists_pos_and_neg_solutions_of_satisfiesV1With_satisfiesV4
    (by decide : 3 ≤ 3) x₀ hr₀ hV_inf hα hvol hsmall (hrad.trans (by norm_num : (1 : ℝ) < 2))
    hf1h hf2 hf3
  obtain ⟨Λ₂, hΛ₂, μ₂, hμ₂, hmult₂⟩ := exists_multiplicity_of_satisfiesV1With_satisfiesV4
    (by decide : 3 ≤ 3) x₀ hr₀ hV_inf hα hvol hsmall (hrad.trans (by norm_num : (1 : ℝ) < 2))
    hf1h hf2 hf3 hf4 l
  let Λ_star := max Λ₁ Λ₂; let μ_star := min μ₁ μ₂
  have hΛ_star : 0 < Λ_star := lt_of_lt_of_le hΛ₁ (le_max_left _ _)
  have hμ_star : 0 < μ_star := lt_min hμ₁ hμ₂
  let V := witnessPotRadialGlue witnessPotVanishing
    (fun x ↦ Λ_star * Real.exp (-μ_star * ‖x‖ ^ 2)) 1 2
  obtain ⟨hVc, hnn, hEq, hV_bd⟩ := radialGlue_exp_vanishing continuous_norm
    (by norm_num : (1 : ℝ) < 2) hΛ_star.le (Λ := Λ_star) (μ := μ_star)
  have hV4 : SatisfiesV4 3 V 2 2 Λ_star μ_star := ⟨hΛ_star, hμ_star, by norm_num, fun x hx ↦ by
    rw [Nat.cast_ofNat, show ((3 : ℝ) - 2) * 2 = 2 by norm_num, Real.rpow_two]; exact hV_bd x hx⟩
  have hVW := htrans hVc hEq (fun x _ ↦ hnn x)
  obtain ⟨Λ_hat, hΛ_hat, μ_hat, hμ_hat, h42⟩ := exists_pos_solution_of_satisfiesV1_satisfiesV6
    (by decide : 3 ≤ 3) hV₀ hneg hloc hf1h hf2 hf3
  have mk_v6 : ∀ R : ℝ, 1 < R →
      let V_R := witnessPotRadialGlue witnessPotVanishing
        (fun x ↦ Λ_hat * Real.exp (-μ_hat * (‖x‖ / R) ^ 2)) 1 R;
      SatisfiesV6 3 V_R 2 R Λ_hat μ_hat ∧
      ∃ hA_R : IsAdmissiblePot 3 V_R, ∃ (u : WeightedD12 3 V_R hA_R) (u_cont : RN 3 → ℝ),
        u ≠ 0 ∧ IsWeakSol V_R witnessNonlinExp u ∧
        IsDistributionalSol (by decide : 3 ≤ 3) V_R witnessNonlinExp u.toD12 ∧
        Continuous u_cont ∧ u.val =ᵐ[volume] u_cont ∧ (∀ x, 0 < u_cont x) := fun R hR ↦ by
    let V_R := witnessPotRadialGlue witnessPotVanishing
      (fun x ↦ Λ_hat * Real.exp (-μ_hat * (‖x‖ / R) ^ 2)) 1 R
    obtain ⟨hVR_c, hnnR, hEqR, hVR_bd⟩ :=
      radialGlue_exp_vanishing (continuous_norm.div_const R) hR hΛ_hat.le (Λ := Λ_hat) (μ := μ_hat)
    have hV6 : SatisfiesV6 3 V_R 2 R Λ_hat μ_hat := ⟨hΛ_hat, hμ_hat, by linarith, fun x hx ↦ by
      rw [Nat.cast_ofNat, show ((3 : ℝ) - 2) * 2 = 2 by norm_num, Real.rpow_two]; exact hVR_bd x hx⟩
    exact ⟨hV6, h42 hR le_rfl hμ_hat le_rfl hVR_c hEqR (fun x _ ↦ hnnR x) hV6⟩
  let V_lin : RN 3 → ℝ := fun x ↦ 1 + ‖x‖
  have hV_lin_v1 : SatisfiesV1 3 V_lin := ⟨continuous_const.add continuous_norm,
    Or.inl ⟨fun _ ↦ by dsimp [V_lin]; positivity, 0, 1, 2, ⟨by norm_num, zero_lt_one,
      fun x hx ↦ by dsimp [V_lin]; linarith [mem_ball_zero_iff.mp hx]⟩⟩⟩
  have hrem55 := exists_infinitely_many_solutions_exp_zero_S0 (by decide : 3 ≤ 3) hV_lin_v1
    (R := fun j : ℕ ↦ (j : ℝ) + 1) (Λ := fun j : ℕ ↦ (j : ℝ) + 1)
    (μ := fun j : ℕ ↦ 1 / ((j : ℝ) + 1)) (r_min := 1) zero_lt_one
    (fun j ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]) (fun j ↦ ⟨by positivity, by positivity,
      fun x hx ↦ by
        have hexp : 1 ≤ Real.exp ((1 / ((j : ℝ) + 1)) * (‖x‖ / ((j : ℝ) + 1)) ^
            ((((3 : ℕ) : ℝ) - 2) * 2)) :=
          Real.one_le_exp (mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _))
        calc (j : ℝ) + 1 = 1 * ((j : ℝ) + 1) := (one_mul _).symm
          _ ≤ _ := mul_le_mul hexp (by dsimp [V_lin]; linarith) (by positivity)
            (Real.exp_pos _).le⟩)
    hf1h hf2 hf3 hf4 fun M ε hε ↦ by
      obtain ⟨k₂, hk₂⟩ := exists_nat_one_div_lt hε
      let j := max (Nat.ceil (max M 0)) k₂
      refine ⟨j, ?_, (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.succ_le_succ (le_max_right _ k₂))).trans hk₂.le⟩
      have hm : max M 0 ≤ (j : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_left _ _)
      linarith [le_max_left M 0]
  exact ⟨⟨Λ_star, hΛ_star, μ_star, hμ_star, hVc, hVW.satisfiesV1 (by decide : 1 ≤ 3), hV4,
      hVW.isAdmissiblePot (by decide : 3 ≤ 3),
      hpm₁ (le_max_left _ _) hμ_star (min_le_left _ _) hVW hV4,
      hmult₂ (le_max_right _ _) hμ_star (min_le_right _ _) hVW hV4⟩,
    ⟨Λ_hat, hΛ_hat, μ_hat, hμ_hat, mk_v6 2 (by norm_num), mk_v6 5 (by norm_num)⟩, hrem55⟩

/-- **Non-vacuity witness for Remark 5.5, general `S₀ > 0` case (`main.tex` lines
1224--1227)**: instantiates `exists_infinitely_many_solutions_exp_general_S0` on the genuinely
sign-changing baseline potential `witnessPotSignChanging` (`V₀ 0 = -1`) and the genuinely
sign-changing exponentially flat nonlinearity `witnessNonlinExpSignChanging` (`S₀ = 4 > 0`,
`witnessNonlinExpSignChanging 0 (1/2) < 0`), exhibiting concrete `(Λ_star, μ_star, V, Λ, μ, φ,
l_seq)` verifying every hypothesis and producing infinitely many pairs of nontrivial solutions. -/
theorem witness_rem5_5_general_S0_exp :
    let R : ℕ → ℝ := fun j ↦ (j : ℝ) + 2;
    ∃ (Λ_star μ_star : ℕ → ℕ → ℝ) (V : RN 3 → ℝ) (Λ μ : ℕ → ℝ) (φ l_seq : ℕ → ℕ),
      (∀ j l, 0 < Λ_star j l) ∧ (∀ j l, 0 < μ_star j l) ∧
      Continuous V ∧ EqOn V witnessPotSignChanging (ball (0 : RN 3) 1) ∧
      (∀ x, (1 : ℝ) ≤ ‖x‖ → 0 ≤ V x) ∧ V 0 = -1 ∧ (∃ x, V x < 0) ∧ SatisfiesV1 3 V ∧
      (∀ j, 0 < Λ j ∧ 0 < μ j ∧
        ∀ x, R j ≤ ‖x‖ → Λ j ≤ Real.exp (μ j * ‖x‖ ^ (((3 : ℝ) - 2) * 2)) * V x) ∧
      Tendsto l_seq atTop atTop ∧
      (∀ i, Λ_star (φ i) (l_seq i) ≤ Λ (φ i) ∧ μ (φ i) ≤ μ_star (φ i) (l_seq i)) ∧
      ∃ hA : IsAdmissiblePot 3 V,
        {u : WeightedD12 3 V hA | u ≠ 0 ∧ IsWeakSol V witnessNonlinExpSignChanging u}.Infinite ∧
        ∃ u : ℕ → WeightedD12 3 V hA, (∀ n, u n ≠ 0) ∧
          (∀ n, IsWeakSol V witnessNonlinExpSignChanging (u n)) ∧
          (∀ n, IsDistributionalSol (by decide : 3 ≤ 3) V witnessNonlinExpSignChanging
            (u n).toD12) ∧
          (∀ i j, i ≠ j → u i ≠ u j ∧ u i ≠ -(u j)) := by
  obtain ⟨hf1h, hf2, hf3, hf4, -⟩ := witnessNonlinExpSignChanging_hypotheses
  obtain ⟨hV₀, hneg, -, -, hloc⟩ := witnessPotSignChanging_props
  let R : ℕ → ℝ := fun j ↦ (j : ℝ) + 2
  have hR_gt : ∀ j : ℕ, (1 : ℝ) < R j := fun j ↦ by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) j]
  obtain ⟨Λ_star, μ_star, hΛ_star_pos, hμ_star_pos, hmain⟩ :=
    exists_infinitely_many_solutions_exp_general_S0 (by decide : 3 ≤ 3) hV₀ hneg hloc (R := R)
      hR_gt hf1h hf2 hf3 hf4
  let Λ : ℕ → ℝ := fun j ↦ max (Λ_star j j) 1; let μ : ℕ → ℝ := fun j ↦ μ_star j j
  have hΛ_pos : ∀ j, 0 < Λ j := fun j ↦ zero_lt_one.trans_le (le_max_right _ _)
  have hμ_pos : ∀ j, 0 < μ j := fun j ↦ hμ_star_pos j j
  obtain ⟨V, hVc, hEq, hnn_ext, hV_0, hV1, hV_lb⟩ := exists_staircasePot_signChanging hΛ_pos
  have hV4_seq : ∀ j, 0 < Λ j ∧ 0 < μ j ∧
      ∀ x, R j ≤ ‖x‖ → Λ j ≤ Real.exp (μ j * ‖x‖ ^ (((3 : ℝ) - 2) * 2)) * V x := fun j ↦
    ⟨hΛ_pos j, hμ_pos j, fun x hx ↦ by
      have hexp : 1 ≤ Real.exp (μ j * ‖x‖ ^ (((3 : ℝ) - 2) * 2)) :=
        Real.one_le_exp (mul_nonneg (hμ_pos j).le (Real.rpow_nonneg (norm_nonneg x) _))
      rw [← one_mul (Λ j)]
      exact mul_le_mul hexp (hV_lb j x hx) (hΛ_pos j).le (Real.exp_pos _).le⟩
  have hsol := hmain hVc hEq hnn_ext (Λ := Λ) (μ := μ)
    (fun j ↦ ⟨(hV4_seq j).1, (hV4_seq j).2.1, fun x hx ↦ by
      rw [Nat.cast_ofNat]; exact (hV4_seq j).2.2 x hx⟩)
    (φ := id) (l_seq := id) tendsto_id fun _ ↦ ⟨le_max_left _ _, le_rfl⟩
  exact ⟨Λ_star, μ_star, V, Λ, μ, id, id, hΛ_star_pos, hμ_star_pos, hVc, hEq, hnn_ext, hV_0,
    ⟨0, by linarith⟩, hV1, hV4_seq, tendsto_id, fun _ ↦ ⟨le_max_left _ _, le_rfl⟩, hsol⟩

end NonVacuityWitnesses

end Papers.arxiv_2212_13300

end
