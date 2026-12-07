module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nicolò Dal Fabbro, Subhrakanti Dey,
Michele Rossi, and Luca Schenato, "SHED: A Newton-type algorithm for federated learning
based on incremental Hessian eigenvector sharing", arXiv:2202.05800 (v2),
https://arxiv.org/abs/2202.05800.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.SteepestDescent.RootConvergence
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Order.Filter.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Discrete-Time Linear System Lyapunov Bounds and SHED Convergence Rates

Formalization of the discrete-time linear system Lyapunov exponent bounds, left/right transition
product conjugation identity, periodic cycle geometric-mean contraction formulas, asymptotic product
perturbation stability, and superlinear product decay criteria for SHED (`arXiv:2202.05800v2`):

1. **Discrete-time linear system transition products and Lyapunov exponents**:
   - `matPrefixProd`: left-multiplied state-transition matrix product `A (t - 1) * ... * A 0`
     (`0 ↦ 1`, `t + 1 ↦ A t * matPrefixProd A t`), with `ℓ²` operator-norm bound
     `l2_opNorm_matPrefixProd_le` and trajectory unrolling `sub_eq_matPrefixProd_mulVec` and
     `norm_sub_le_l2_opNorm_matPrefixProd`.
   - `matrixProductLyapunovExp` and `scalarProductLyapunovBound`: extended-real (`ℝ≥0∞`)
     `Filter.limsup` formulations avoiding `sInf ∅ = 0` totalization artifacts, bridged to
     `Optimization.rootConvergenceFactor` via
     `matrixProductLyapunovExp_le_scalarProductLyapunovBound`,
     `rootConvergenceFactor_le_matrixProductLyapunovExp`, and
     `rootConvergenceFactor_le_scalarProductLyapunovBound`.
   - `matRightPrefixProd`, `matrixRightProductLyapunovExp`, and
     `matrixRightProductLyapunovExp_eq_of_symm_posDef`: similarity-transpose identity
     `(A 0 * ... * A (t - 1))ᵀ = H * (A (t - 1) * ... * A 0) * H⁻¹` for Newton-type error matrices
     `A k = 1 - η k • (Hhat k)⁻¹ * H` (`H.PosDef`, `(Hhat k).IsSymm`), proving equality of the
     right-multiplied Lyapunov exponent and left-multiplied Lyapunov
     exponent.
2. **Periodic contraction product evaluation**:
   - `tendsto_scalarProductRoot_periodic` and `scalarProductLyapunovBound_periodic`: exact
     convergence of `(∏ k ∈ Finset.range t, c k) ^ (1 / t)` to
     `(∏ k ∈ Finset.range T, c k) ^ (1 / T)` for `T`-periodic nonnegative sequences (`0 < T`),
     covering both zero and positive cycle products.
   - `periodicCycleGeoMean_antitone_prefix` and `periodicCycleGeoMean_eq_zero_of_exists`: prefix
     antitonicity under nonincreasing factors in `[0, 1]` and vanishing when any factor in the
     cycle vanishes.
3. **Asymptotic product perturbation and superlinear decay**:
   - `scalarProductLyapunovBound_le_of_eventually_le_add`: perturbation stability under vanishing
     additive errors `c k ≤ d k + ε k` with `0 < d_min ≤ d k ≤ d_max` and `ε k → 0`.
   - `scalarProductLyapunovBound_eq_zero_of_superlinear_set` and
     `tendsto_card_sq_div_of_sqrt_mul`: superlinear product decay (`= 0`) whenever exponentially
     contracting steps `X t ⊆ Finset.range t` satisfy `(X t).card ^ 2 / t → ∞`.
4. **Concrete non-diagonal periodic witness**:
   - `witnessMatSeq` / `witnessBoundSeq`: explicit non-diagonal `2 × 2` period-2 matrix sequence
     with `matrixProductLyapunovExp ≤ scalarProductLyapunovBound < 1` and R-linear trajectory
     convergence `convergesRLinearlyTo_of_witnessMatSeq`.

## Main declarations

- `matPrefixProd`, `matPrefixProd_zero`, `matPrefixProd_succ`, `l2_opNorm_matPrefixProd_le`,
  `sub_eq_matPrefixProd_mulVec`, `norm_sub_le_l2_opNorm_matPrefixProd`.
- `matrixProductLyapunovExp`, `matrixProductLyapunovExp_def`, `scalarProductLyapunovBound`,
  `scalarProductLyapunovBound_def`, `matrixProductLyapunovExp_le_scalarProductLyapunovBound`,
  `rootConvergenceFactor_le_matrixProductLyapunovExp`,
  `rootConvergenceFactor_le_scalarProductLyapunovBound`.
- `matRightPrefixProd`, `matRightPrefixProd_zero`, `matRightPrefixProd_succ`,
  `matrixRightProductLyapunovExp`, `matrixRightProductLyapunovExp_def`,
  `matrixRightProductLyapunovExp_eq_of_symm_posDef`.
- `tendsto_scalarProductRoot_periodic`, `scalarProductLyapunovBound_periodic`,
  `periodicCycleGeoMean_antitone_prefix`, `periodicCycleGeoMean_eq_zero_of_exists`.
- `scalarProductLyapunovBound_le_of_eventually_le_add`,
  `scalarProductLyapunovBound_eq_zero_of_superlinear_set`, `tendsto_card_sq_div_of_sqrt_mul`.
- `witnessMatSeq`, `witnessMatSeq_def`, `witnessMatSeq_even`, `witnessMatSeq_odd`,
  `witnessBoundSeq`, `witnessBoundSeq_def`, `witnessBoundSeq_even`, `witnessBoundSeq_odd`,
  `witnessMatSeq_periodic`, `witnessMatSeq_non_diagonal`,
  `matrixProductLyapunovExp_witnessMatSeq_le`, `scalarProductLyapunovBound_witnessBoundSeq_eq`,
  `scalarProductLyapunovBound_witnessBoundSeq_lt_one`,
  `matrixProductLyapunovExp_witnessMatSeq_lt_one`, `convergesRLinearlyTo_of_witnessMatSeq`.

## Source correspondence

- `JMLR/section_3.tex`:
  `sub_eq_matPrefixProd_mulVec`, `norm_sub_le_l2_opNorm_matPrefixProd`.
- `JMLR/section_4.tex`:
  `matPrefixProd`, `l2_opNorm_matPrefixProd_le`, `matrixProductLyapunovExp`,
  `matRightPrefixProd`, `matrixRightProductLyapunovExp`,
  `matrixRightProductLyapunovExp_eq_of_symm_posDef`, `scalarProductLyapunovBound`,
  `matrixProductLyapunovExp_le_scalarProductLyapunovBound`,
  `rootConvergenceFactor_le_matrixProductLyapunovExp`,
  `rootConvergenceFactor_le_scalarProductLyapunovBound`, `tendsto_scalarProductRoot_periodic`,
  `scalarProductLyapunovBound_periodic`, `periodicCycleGeoMean_antitone_prefix`,
  `periodicCycleGeoMean_eq_zero_of_exists`.
- `JMLR/section_5.tex` & `JMLR/Appendix_A.tex` (Theorem 10 Parts 2–3, Eq. (45)):
  `scalarProductLyapunovBound_periodic`, `scalarProductLyapunovBound_le_of_eventually_le_add`,
  `scalarProductLyapunovBound_eq_zero_of_superlinear_set`, `tendsto_card_sq_div_of_sqrt_mul`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_05800

open Filter Optimization Set
open scoped ENNReal NNReal Topology Matrix Matrix.Norms.L2Operator

/-! ### Private analytic and combinatorial helpers -/

private lemma tendsto_inv_natCast_zero :
    Tendsto (fun k : ℕ ↦ 1 / (k : ℝ)) atTop (𝓝 0) :=
  (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr fun k ↦ (one_div (k : ℝ)).symm

private lemma tendsto_const_rpow_inv {c : ℝ} (hc : 0 < c) :
    Tendsto (fun k : ℕ ↦ c ^ (1 / (k : ℝ))) atTop (𝓝 1) := by
  have h := (Real.continuousAt_const_rpow hc.ne').tendsto.comp tendsto_inv_natCast_zero
  rwa [Real.rpow_zero] at h

private lemma pow_rpow_inv_natCast {a : ℝ} {k : ℕ} (ha : 0 ≤ a) (hk : 1 ≤ k) :
    (a ^ k) ^ (1 / (k : ℝ)) = a := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha, mul_one_div_cancel hk0, Real.rpow_one]

private lemma tendsto_div_nat_div {m : ℕ} (hm : 0 < m) :
    Tendsto (fun k : ℕ ↦ ((k / m : ℕ) : ℝ) / (k : ℝ)) atTop (𝓝 (1 / (m : ℝ))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hlow_lim : Tendsto (fun k : ℕ ↦ 1 / (m : ℝ) - 1 / (k : ℝ)) atTop (𝓝 (1 / (m : ℝ))) := by
    simpa using tendsto_const_nhds.sub tendsto_inv_natCast_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hmod_lt : ((k % m : ℕ) : ℝ) < (m : ℝ) := Nat.cast_lt.mpr (Nat.mod_lt k hm)
    have hdiv_mod : (m : ℝ) * ((k / m : ℕ) : ℝ) + ((k % m : ℕ) : ℝ) = (k : ℝ) := by
      exact_mod_cast Nat.div_add_mod k m
    have hineq : (k : ℝ) - (m : ℝ) ≤ (m : ℝ) * ((k / m : ℕ) : ℝ) := by linarith
    have hsub : 1 / (m : ℝ) - 1 / (k : ℝ) = ((k : ℝ) - (m : ℝ)) / ((m : ℝ) * (k : ℝ)) := by
      field_simp [hm_pos.ne', hk_pos.ne']
    rw [hsub, div_le_div_iff₀ (mul_pos hm_pos hk_pos) hk_pos]
    nlinarith
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hmod_nn : (0 : ℝ) ≤ ((k % m : ℕ) : ℝ) := Nat.cast_nonneg _
    have hdiv_mod : (m : ℝ) * ((k / m : ℕ) : ℝ) + ((k % m : ℕ) : ℝ) = (k : ℝ) := by
      exact_mod_cast Nat.div_add_mod k m
    rw [div_le_div_iff₀ hk_pos hm_pos]
    linarith

private lemma tendsto_const_mul_pow_div_rpow_inv {m : ℕ} {c q : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hq : 0 < q) :
    Tendsto (fun k : ℕ ↦ (c * q ^ (k / m)) ^ (1 / (k : ℝ))) atTop (𝓝 (q ^ (1 / (m : ℝ)))) := by
  have hq_lim :
      Tendsto (fun k : ℕ ↦ q ^ (((k / m : ℕ) : ℝ) / (k : ℝ))) atTop (𝓝 (q ^ (1 / (m : ℝ)))) :=
    (Real.continuousAt_const_rpow hq.ne').tendsto.comp (tendsto_div_nat_div hm)
  have hprod :
      Tendsto (fun k : ℕ ↦ c ^ (1 / (k : ℝ)) * q ^ (((k / m : ℕ) : ℝ) / (k : ℝ)))
        atTop (𝓝 (q ^ (1 / (m : ℝ)))) := by
    simpa only [one_mul] using (tendsto_const_rpow_inv hc).mul hq_lim
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k _
  rw [Real.mul_rpow hc.le (pow_nonneg hq.le _), ← Real.rpow_natCast, ← Real.rpow_mul hq.le,
    mul_one_div]

private lemma limsup_ofReal_rpow_inv_le_of_mul_const {u v : ℕ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hu : ∀ t, 0 ≤ u t) (hv : ∀ t, 0 ≤ v t) (hle : ∀ t, u t ≤ v t * C) :
    Filter.limsup (fun t : ℕ ↦ ENNReal.ofReal (u t ^ (1 / (t : ℝ)))) atTop ≤
      Filter.limsup (fun t : ℕ ↦ ENNReal.ofReal (v t ^ (1 / (t : ℝ)))) atTop := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  obtain ⟨r, hr1, hr2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hc
  have hr_pos : 0 < (r : ℝ) :=
    NNReal.coe_pos.mpr (ENNReal.coe_pos.mp (lt_of_le_of_lt zero_le hr1))
  rcases eq_or_lt_of_le hC with rfl | hC_pos
  · have hzero :
        (fun t : ℕ ↦ ENNReal.ofReal (u t ^ (1 / (t : ℝ)))) =ᶠ[atTop] fun _ ↦ 0 := by
      filter_upwards [eventually_ge_atTop 1] with t ht
      have hu0 : u t = 0 := le_antisymm (by simpa using hle t) (hu t)
      have ht0 : (1 : ℝ) / (t : ℝ) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      rw [hu0, Real.zero_rpow ht0, ENNReal.ofReal_zero]
    rw [Filter.limsup_congr hzero, Filter.limsup_const]
    exact zero_le
  · obtain ⟨s, hs1, hs2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr1
    have hs_pos : 0 < (s : ℝ) :=
      NNReal.coe_pos.mpr (ENNReal.coe_pos.mp (lt_of_le_of_lt zero_le hs1))
    have hsr : (s : ℝ) < (r : ℝ) := ENNReal.coe_lt_coe.mp hs2
    have hlim_s :
        Filter.limsup (fun t : ℕ ↦ ENNReal.ofReal (v t ^ (1 / (t : ℝ)))) atTop <
          ENNReal.ofReal (s : ℝ) := by
      simpa using hs1
    have hev_v : ∀ᶠ t : ℕ in atTop, v t ^ (1 / (t : ℝ)) < (s : ℝ) := by
      filter_upwards [Filter.eventually_lt_of_limsup_lt hlim_s] with t ht
      exact (ENNReal.ofReal_lt_ofReal_iff hs_pos).mp ht
    have hev_C : ∀ᶠ t : ℕ in atTop, C ^ (1 / (t : ℝ)) < (r : ℝ) / (s : ℝ) :=
      (tendsto_const_rpow_inv hC_pos).eventually (Iio_mem_nhds ((one_lt_div hs_pos).mpr hsr))
    have hle_r :
        Filter.limsup (fun t : ℕ ↦ ENNReal.ofReal (u t ^ (1 / (t : ℝ)))) atTop ≤
          ENNReal.ofReal (r : ℝ) := by
      refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [hev_v, hev_C] with t hvt hCt
      refine ENNReal.ofReal_le_ofReal ?_
      calc
        u t ^ (1 / (t : ℝ)) ≤ (v t * C) ^ (1 / (t : ℝ)) :=
          Real.rpow_le_rpow (hu t) (hle t) (by positivity)
        _ = v t ^ (1 / (t : ℝ)) * C ^ (1 / (t : ℝ)) := Real.mul_rpow (hv t) hC_pos.le
        _ ≤ (s : ℝ) * ((r : ℝ) / (s : ℝ)) :=
          mul_le_mul hvt.le hCt.le (Real.rpow_nonneg hC_pos.le _) hs_pos.le
        _ = (r : ℝ) := mul_div_cancel₀ (r : ℝ) hs_pos.ne'
    exact hle_r.trans (by simpa using hr2.le)

private lemma periodic_add_mul {c : ℕ → ℝ} {T : ℕ} (hper : ∀ k, c (k + T) = c k)
    (q k : ℕ) : c (q * T + k) = c k := by
  induction q with
  | zero => simp
  | succ q ih => rw [add_mul, one_mul, add_assoc, add_comm T k, ← add_assoc, hper, ih]

private lemma prod_range_mul_of_periodic {c : ℕ → ℝ} {T : ℕ} (hper : ∀ k, c (k + T) = c k)
    (q : ℕ) :
    ∏ k ∈ Finset.range (q * T), c k = (∏ k ∈ Finset.range T, c k) ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [add_mul, one_mul, Finset.prod_range_add, ih, pow_succ]
    congr 1; exact Finset.prod_congr rfl fun k _ ↦ periodic_add_mul hper q k

private lemma prod_range_of_periodic {c : ℕ → ℝ} {T : ℕ} (hper : ∀ k, c (k + T) = c k)
    (t : ℕ) :
    ∏ k ∈ Finset.range t, c k =
      (∏ k ∈ Finset.range T, c k) ^ (t / T) * ∏ k ∈ Finset.range (t % T), c k := by
  conv_lhs => rw [← Nat.div_add_mod' t T, Finset.prod_range_add]
  rw [prod_range_mul_of_periodic hper]
  congr 1; exact Finset.prod_congr rfl fun k _ ↦ periodic_add_mul hper (t / T) k

private lemma card_mul_card_sub_one_le_two_mul_sum (s : Finset ℕ) :
    s.card * (s.card - 1) ≤ 2 * ∑ k ∈ s, k := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert M s hM ih =>
    have hcard_le : s.card ≤ M :=
      (Finset.card_le_card fun x hx ↦ Finset.mem_range.mpr (hM x hx)).trans_eq
        (Finset.card_range M)
    have hnot : M ∉ s := fun hm ↦ (hM M hm).false
    rw [Finset.card_insert_of_notMem hnot, Finset.sum_insert hnot]
    have hnat : (s.card + 1) * s.card = s.card * (s.card - 1) + 2 * s.card := by
      cases hs : s.card with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel]; ring
    rw [Nat.add_sub_cancel, hnat]
    omega

private lemma card_mul_sub_one_div_two_le_sum (s : Finset ℕ) :
    ((s.card : ℝ) * ((s.card : ℝ) - 1)) / 2 ≤ ((∑ k ∈ s, k : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos s.card with h0 | hpos
  · rw [Finset.card_eq_zero.mp h0]
    simp
  · have hnat : (s.card : ℝ) * ((s.card - 1 : ℕ) : ℝ) ≤ 2 * ((∑ k ∈ s, k : ℕ) : ℝ) := by
      exact_mod_cast card_mul_card_sub_one_le_two_mul_sum s
    rw [Nat.cast_sub hpos, Nat.cast_one] at hnat
    linarith

/-! ### Discrete-Time Linear System Transition Product and Lyapunov Exponent -/

/-- Left-multiplied state-transition matrix product `A (t - 1) * ... * A 0` for a
discrete-time linear system `θ (k + 1) - θStar = A k (θ k - θStar)`, defined recursively by
`0 ↦ 1` and `t + 1 ↦ A t * matPrefixProd A t`. -/
@[expose]
def matPrefixProd {n : ℕ} (A : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => 1
  | t + 1 => A t * matPrefixProd A t

/-- Base case of `matPrefixProd` at `t = 0`. -/
@[simp, grind =]
theorem matPrefixProd_zero {n : ℕ} (A : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    matPrefixProd A 0 = 1 := rfl

/-- Recursive step of `matPrefixProd` at `t + 1`. -/
@[simp, grind =]
theorem matPrefixProd_succ {n : ℕ} (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (t : ℕ) :
    matPrefixProd A (t + 1) = A t * matPrefixProd A t := rfl

/-- Submultiplicative `ℓ²` operator-norm bound on `matPrefixProd`:
`‖matPrefixProd A t‖ ≤ ∏ k ∈ Finset.range t, ‖A k‖`. -/
theorem l2_opNorm_matPrefixProd_le {n : ℕ} (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (t : ℕ) :
    ‖matPrefixProd A t‖ ≤ ∏ k ∈ Finset.range t, ‖A k‖ := by
  induction t with
  | zero =>
    simpa using (Matrix.l2_opNorm_one_le : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1)
  | succ t ih =>
    rw [matPrefixProd_succ, Finset.prod_range_succ, mul_comm (∏ k ∈ Finset.range t, ‖A k‖)]
    exact (Matrix.l2_opNorm_mul (A t) (matPrefixProd A t)).trans
      (mul_le_mul_of_nonneg_left ih (norm_nonneg (A t)))

/-- Unrolling a time-varying linear error recursion
`θ (k + 1) - θStar = WithLp.toLp 2 (A k *ᵥ (θ k - θStar).ofLp)` via
`matPrefixProd`. -/
theorem sub_eq_matPrefixProd_mulVec {n : ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {θ : ℕ → EuclideanSpace ℝ (Fin n)} {θStar : EuclideanSpace ℝ (Fin n)}
    (hstep : ∀ k, θ (k + 1) - θStar = WithLp.toLp 2 (A k *ᵥ (θ k - θStar).ofLp))
    (t : ℕ) :
    θ t - θStar = WithLp.toLp 2 (matPrefixProd A t *ᵥ (θ 0 - θStar).ofLp) := by
  induction t with
  | zero => simp
  | succ t ih => rw [hstep t, ih, matPrefixProd_succ, ← Matrix.mulVec_mulVec]

/-- Euclidean error norm bound `‖θ t - θStar‖ ≤ ‖matPrefixProd A t‖ * ‖θ 0 - θStar‖` for a
discrete-time linear error system. -/
theorem norm_sub_le_l2_opNorm_matPrefixProd {n : ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {θ : ℕ → EuclideanSpace ℝ (Fin n)} {θStar : EuclideanSpace ℝ (Fin n)}
    (hstep : ∀ k, θ (k + 1) - θStar = WithLp.toLp 2 (A k *ᵥ (θ k - θStar).ofLp))
    (t : ℕ) :
    ‖θ t - θStar‖ ≤ ‖matPrefixProd A t‖ * ‖θ 0 - θStar‖ := by
  rw [sub_eq_matPrefixProd_mulVec hstep t]
  exact (matPrefixProd A t).l2_opNorm_mulVec (θ 0 - θStar)

/-- Discrete-time linear system Lyapunov exponent `limsup_{t → ∞} ‖matPrefixProd A t‖ ^ (1 / t)`
valued in `ℝ≥0∞`. -/
@[expose]
noncomputable def matrixProductLyapunovExp {n : ℕ}
    (A : ℕ → Matrix (Fin n) (Fin n) ℝ) : ℝ≥0∞ :=
  Filter.limsup
    (fun t : ℕ ↦ ENNReal.ofReal (‖matPrefixProd A t‖ ^ (1 / (t : ℝ)))) Filter.atTop

/-- Definitional equality unfolding `matrixProductLyapunovExp`. -/
lemma matrixProductLyapunovExp_def {n : ℕ} (A : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    matrixProductLyapunovExp A =
      Filter.limsup
        (fun t : ℕ ↦ ENNReal.ofReal (‖matPrefixProd A t‖ ^ (1 / (t : ℝ)))) Filter.atTop := rfl

/-- Asymptotic geometric-mean scalar bound `limsup_{t → ∞} (∏ k < t, c k) ^ (1 / t)`
valued in `ℝ≥0∞`. -/
@[expose]
noncomputable def scalarProductLyapunovBound (c : ℕ → ℝ) : ℝ≥0∞ :=
  Filter.limsup
    (fun t : ℕ ↦ ENNReal.ofReal ((∏ k ∈ Finset.range t, c k) ^ (1 / (t : ℝ)))) Filter.atTop

/-- Definitional equality unfolding `scalarProductLyapunovBound`. -/
lemma scalarProductLyapunovBound_def (c : ℕ → ℝ) :
    scalarProductLyapunovBound c =
      Filter.limsup
        (fun t : ℕ ↦ ENNReal.ofReal ((∏ k ∈ Finset.range t, c k) ^ (1 / (t : ℝ))))
        Filter.atTop := rfl

/-- Per-step `ℓ²` operator-norm bounds `‖A k‖ ≤ c k` (`0 ≤ c k`) yield
`matrixProductLyapunovExp A ≤ scalarProductLyapunovBound c`. -/
theorem matrixProductLyapunovExp_le_scalarProductLyapunovBound {n : ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ} {c : ℕ → ℝ}
    (hc : ∀ k, 0 ≤ c k) (hA : ∀ k, ‖A k‖ ≤ c k) :
    matrixProductLyapunovExp A ≤ scalarProductLyapunovBound c := by
  have _ := hc
  rw [matrixProductLyapunovExp_def, scalarProductLyapunovBound_def]
  refine Filter.limsup_le_limsup (Eventually.of_forall fun t ↦ ENNReal.ofReal_le_ofReal ?_)
  refine Real.rpow_le_rpow (norm_nonneg _) ?_ (by positivity)
  exact (l2_opNorm_matPrefixProd_le A t).trans
    (Finset.prod_le_prod₀ (fun k _ ↦ norm_nonneg (A k)) (fun k _ ↦ hA k))

/-- The Ortega–Rheinboldt root-convergence factor of a linear error trajectory
`θ (k + 1) - θStar = WithLp.toLp 2 (A k *ᵥ (θ k - θStar).ofLp)` is bounded above by
`matrixProductLyapunovExp A`. -/
theorem rootConvergenceFactor_le_matrixProductLyapunovExp {n : ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {θ : ℕ → EuclideanSpace ℝ (Fin n)} {θStar : EuclideanSpace ℝ (Fin n)}
    (hstep : ∀ k, θ (k + 1) - θStar = WithLp.toLp 2 (A k *ᵥ (θ k - θStar).ofLp)) :
    rootConvergenceFactor θ θStar ≤ matrixProductLyapunovExp A := by
  rw [rootConvergenceFactor_def, matrixProductLyapunovExp_def]
  simp_rw [dist_eq_norm]
  exact limsup_ofReal_rpow_inv_le_of_mul_const (norm_nonneg (θ 0 - θStar))
    (fun t ↦ norm_nonneg (θ t - θStar)) (fun t ↦ norm_nonneg (matPrefixProd A t))
    (norm_sub_le_l2_opNorm_matPrefixProd hstep)

/-- Submultiplicative scalar step bounds `‖θ (k + 1) - θStar‖ ≤ c k * ‖θ k - θStar‖` (`0 ≤ c k`)
yield `rootConvergenceFactor θ θStar ≤ scalarProductLyapunovBound c`. -/
theorem rootConvergenceFactor_le_scalarProductLyapunovBound
    {E : Type*} [SeminormedAddCommGroup E]
    {θ : ℕ → E} {θStar : E} {c : ℕ → ℝ}
    (hc : ∀ k, 0 ≤ c k) (hstep : ∀ k, ‖θ (k + 1) - θStar‖ ≤ c k * ‖θ k - θStar‖) :
    rootConvergenceFactor θ θStar ≤ scalarProductLyapunovBound c := by
  have hprod : ∀ t : ℕ, ‖θ t - θStar‖ ≤ (∏ k ∈ Finset.range t, c k) * ‖θ 0 - θStar‖ := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have h1 : c t * ‖θ t - θStar‖ ≤ c t * ((∏ k ∈ Finset.range t, c k) * ‖θ 0 - θStar‖) :=
        mul_le_mul_of_nonneg_left ih (hc t)
      rw [Finset.prod_range_succ]
      calc
        ‖θ (t + 1) - θStar‖ ≤ c t * ‖θ t - θStar‖ := hstep t
        _ ≤ c t * ((∏ k ∈ Finset.range t, c k) * ‖θ 0 - θStar‖) := h1
        _ = (∏ k ∈ Finset.range t, c k) * c t * ‖θ 0 - θStar‖ := by ring
  rw [rootConvergenceFactor_def, scalarProductLyapunovBound_def]
  simp_rw [dist_eq_norm]
  exact limsup_ofReal_rpow_inv_le_of_mul_const (norm_nonneg (θ 0 - θStar))
    (fun t ↦ norm_nonneg (θ t - θStar))
    (fun t ↦ Finset.prod_nonneg fun k _ ↦ hc k) hprod

/-! ### Periodic Contraction Product Evaluation -/

/-- Exact `t`-th root limit for a `T`-periodic nonnegative scalar sequence (`0 < T`):
`(∏ k ∈ Finset.range t, c k) ^ (1 / t)` converges to
`(∏ k ∈ Finset.range T, c k) ^ (1 / T)`. -/
theorem tendsto_scalarProductRoot_periodic {c : ℕ → ℝ} {T : ℕ}
    (hT : 0 < T) (hc : ∀ k, 0 ≤ c k) (hper : ∀ k, c (k + T) = c k) :
    Filter.Tendsto
      (fun t : ℕ ↦ (∏ k ∈ Finset.range t, c k) ^ (1 / (t : ℝ)))
      Filter.atTop
      (𝓝 ((∏ k ∈ Finset.range T, c k) ^ (1 / (T : ℝ)))) := by
  let P : ℝ := ∏ k ∈ Finset.range T, c k
  have hP_nn : 0 ≤ P := Finset.prod_nonneg fun k _ ↦ hc k
  rcases eq_or_lt_of_le hP_nn with hP0 | hP_pos
  · have hT0 : (1 : ℝ) / (T : ℝ) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr hT.ne')
    rw [show (∏ k ∈ Finset.range T, c k) = P from rfl, ← hP0, Real.zero_rpow hT0]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop T] with t ht
    have hdiv : 1 ≤ t / T := Nat.div_pos ht hT
    have ht0 : (1 : ℝ) / (t : ℝ) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    rw [prod_range_of_periodic hper t, show (∏ k ∈ Finset.range T, c k) = P from rfl, ← hP0,
      zero_pow (by omega), zero_mul, Real.zero_rpow ht0]
  · have hrem_pos : ∀ r < T, 0 < ∏ k ∈ Finset.range r, c k := by
      intro r hr
      have hsplit : P = (∏ k ∈ Finset.range r, c k) * (∏ k ∈ Finset.range (T - r), c (r + k)) := by
        dsimp [P]
        conv_lhs => rw [← Nat.add_sub_cancel' hr.le, Finset.prod_range_add]
      have hP' : 0 < (∏ k ∈ Finset.range r, c k) * (∏ k ∈ Finset.range (T - r), c (r + k)) :=
        hsplit ▸ hP_pos
      exact pos_of_mul_pos_left hP' (Finset.prod_nonneg fun k _ ↦ hc (r + k))
    have hne : (Finset.range T).Nonempty := Finset.nonempty_range_iff.mpr hT.ne'
    let rMin : ℝ := (Finset.range T).inf' hne (fun r ↦ ∏ k ∈ Finset.range r, c k)
    let rMax : ℝ := (Finset.range T).sup' hne (fun r ↦ ∏ k ∈ Finset.range r, c k)
    have hrMin : 0 < rMin :=
      (Finset.lt_inf'_iff hne).mpr fun r hr ↦ hrem_pos r (Finset.mem_range.mp hr)
    have h0mem : 0 ∈ Finset.range T := Finset.mem_range.mpr hT
    have hrMax : 0 < rMax := lt_of_lt_of_le hrMin
      ((Finset.inf'_le _ h0mem).trans (Finset.le_sup' (fun r ↦ ∏ k ∈ Finset.range r, c k) h0mem))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_const_mul_pow_div_rpow_inv hT hrMin hP_pos)
      (tendsto_const_mul_pow_div_rpow_inv hT hrMax hP_pos) (fun t ↦ ?_) (fun t ↦ ?_)
    · have hmem : t % T ∈ Finset.range T := Finset.mem_range.mpr (Nat.mod_lt t hT)
      have hlow : rMin * P ^ (t / T) ≤ ∏ k ∈ Finset.range t, c k := by
        rw [prod_range_of_periodic hper t, mul_comm (P ^ (t / T))]
        exact mul_le_mul_of_nonneg_right (Finset.inf'_le _ hmem) (pow_nonneg hP_pos.le _)
      exact Real.rpow_le_rpow (mul_nonneg hrMin.le (pow_nonneg hP_pos.le _)) hlow (by positivity)
    · have hmem : t % T ∈ Finset.range T := Finset.mem_range.mpr (Nat.mod_lt t hT)
      have hhigh : ∏ k ∈ Finset.range t, c k ≤ rMax * P ^ (t / T) := by
        rw [prod_range_of_periodic hper t, mul_comm (P ^ (t / T))]
        exact mul_le_mul_of_nonneg_right
          (Finset.le_sup' (fun r ↦ ∏ k ∈ Finset.range r, c k) hmem) (pow_nonneg hP_pos.le _)
      exact Real.rpow_le_rpow (Finset.prod_nonneg fun k _ ↦ hc k) hhigh (by positivity)

/-- Exact evaluation of `scalarProductLyapunovBound` for a `T`-periodic
nonnegative scalar sequence (`0 < T`):
`scalarProductLyapunovBound c = ENNReal.ofReal ((∏ k ∈ Finset.range T, c k) ^ (1 / T))`. -/
theorem scalarProductLyapunovBound_periodic {c : ℕ → ℝ} {T : ℕ}
    (hT : 0 < T) (hc : ∀ k, 0 ≤ c k) (hper : ∀ k, c (k + T) = c k) :
    scalarProductLyapunovBound c =
      ENNReal.ofReal ((∏ k ∈ Finset.range T, c k) ^ (1 / (T : ℝ))) :=
  ((ENNReal.continuous_ofReal.tendsto _).comp
    (tendsto_scalarProductRoot_periodic hT hc hper)).limsup_eq

/-- Prefix antitonicity of the periodic cycle geometric mean: if `0 ≤ c k ≤ 1` for all `k`
and `c T ≤ c k` for all `k < T`, then
`(∏ k ∈ Finset.range (T + 1), c k) ^ (1 / (T + 1)) ≤ (∏ k ∈ Finset.range T, c k) ^ (1 / T)`. -/
theorem periodicCycleGeoMean_antitone_prefix {c : ℕ → ℝ} {T : ℕ}
    (hc0 : ∀ k, 0 ≤ c k) (hc1 : ∀ k, c k ≤ 1) (hanti : ∀ k < T, c T ≤ c k) :
    (∏ k ∈ Finset.range (T + 1), c k) ^ (1 / ((T + 1 : ℕ) : ℝ)) ≤
      (∏ k ∈ Finset.range T, c k) ^ (1 / (T : ℝ)) := by
  cases T with
  | zero => simpa using hc1 0
  | succ T =>
    let N : ℕ := T + 1
    let P : ℝ := ∏ k ∈ Finset.range N, c k
    have hP_nn : 0 ≤ P := Finset.prod_nonneg fun k _ ↦ hc0 k
    rcases eq_or_lt_of_le hP_nn with hP0 | hP_pos
    · rw [Finset.prod_range_succ, show (∏ k ∈ Finset.range N, c k) = P from rfl, ← hP0, zero_mul,
        Real.zero_rpow (by positivity), Real.zero_rpow (by positivity)]
    · rcases eq_or_lt_of_le (hc0 N) with hcN0 | hcN_pos
      · rw [Finset.prod_range_succ, ← hcN0, mul_zero, Real.zero_rpow (by positivity)]
        exact Real.rpow_nonneg hP_nn _
      · let m : ℕ := N * (N + 1)
        have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
        have hpow_le : c N ^ N ≤ P := by
          have hconst : c N ^ N = ∏ _ ∈ Finset.range N, c N := by
            rw [Finset.prod_const, Finset.card_range]
          rw [hconst]
          exact Finset.prod_le_prod₀ (fun _ _ ↦ hcN_pos.le)
            (fun k hk ↦ hanti k (Finset.mem_range.mp hk))
        have hexp1 : (1 / ((N + 1 : ℕ) : ℝ)) * (m : ℝ) = (N : ℝ) := by
          push_cast [m, N]; field_simp
        have hexp2 : (1 / (N : ℝ)) * (m : ℝ) = ((N + 1 : ℕ) : ℝ) := by
          push_cast [m, N]; field_simp
        have hm_le :
            ((∏ k ∈ Finset.range (N + 1), c k) ^ (1 / ((N + 1 : ℕ) : ℝ))) ^ (m : ℝ) ≤
              (P ^ (1 / (N : ℝ))) ^ (m : ℝ) := by
          rw [Finset.prod_range_succ, show (∏ k ∈ Finset.range N, c k) = P from rfl,
            ← Real.rpow_mul (mul_nonneg hP_nn hcN_pos.le), hexp1, Real.rpow_natCast,
            ← Real.rpow_mul hP_nn, hexp2, Real.rpow_natCast, mul_pow, pow_succ]
          exact mul_le_mul_of_nonneg_left hpow_le (pow_nonneg hP_nn N)
        have hlhs_nn : 0 ≤ (∏ k ∈ Finset.range (N + 1), c k) ^ (1 / ((N + 1 : ℕ) : ℝ)) :=
          Real.rpow_nonneg (Finset.prod_nonneg fun k _ ↦ hc0 k) _
        calc
          (∏ k ∈ Finset.range (N + 1), c k) ^ (1 / ((N + 1 : ℕ) : ℝ))
              = (((∏ k ∈ Finset.range (N + 1), c k) ^ (1 / ((N + 1 : ℕ) : ℝ))) ^ (m : ℝ)) ^
                  (1 / (m : ℝ)) := by
                rw [← Real.rpow_mul hlhs_nn, mul_one_div_cancel hm_pos.ne', Real.rpow_one]
          _ ≤ ((P ^ (1 / (N : ℝ))) ^ (m : ℝ)) ^ (1 / (m : ℝ)) :=
                Real.rpow_le_rpow (Real.rpow_nonneg hlhs_nn _) hm_le (by positivity)
          _ = P ^ (1 / (N : ℝ)) := by
                rw [← Real.rpow_mul (Real.rpow_nonneg hP_nn _), mul_one_div_cancel hm_pos.ne',
                  Real.rpow_one]

/-- If `k₀ < T`, `∀ k, 0 ≤ c k`, and `c k₀ = 0`, then
`(∏ k ∈ Finset.range T, c k) ^ (1 / T) = 0`. -/
theorem periodicCycleGeoMean_eq_zero_of_exists {c : ℕ → ℝ} {k₀ T : ℕ}
    (hk₀ : k₀ < T) (hc : ∀ k, 0 ≤ c k) (hk₀_zero : c k₀ = 0) :
    (∏ k ∈ Finset.range T, c k) ^ (1 / (T : ℝ)) = 0 := by
  have _ := hc
  have hT0 : (1 : ℝ) / (T : ℝ) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  rw [Finset.prod_eq_zero (Finset.mem_range.mpr hk₀) hk₀_zero, Real.zero_rpow hT0]

/-! ### Asymptotic Product Perturbation and Superlinear Product Decay -/

private lemma scalarProductLyapunovBound_le_of_le_const {d : ℕ → ℝ} {M : ℝ}
    (hM_pos : 0 < M) (hd0 : ∀ k, 0 ≤ d k) (hdM : ∀ k, d k ≤ M) :
    scalarProductLyapunovBound d ≤ ENNReal.ofReal M := by
  rw [scalarProductLyapunovBound_def]
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with t ht
  refine ENNReal.ofReal_le_ofReal ?_
  have hprod_le : ∏ k ∈ Finset.range t, d k ≤ M ^ t := by
    conv_rhs => rw [← Finset.card_range t, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun k _ ↦ hd0 k) (fun k _ ↦ hdM k)
  calc
    (∏ k ∈ Finset.range t, d k) ^ (1 / (t : ℝ))
        ≤ (M ^ t) ^ (1 / (t : ℝ)) :=
          Real.rpow_le_rpow (Finset.prod_nonneg fun k _ ↦ hd0 k) hprod_le (by positivity)
    _ = M := pow_rpow_inv_natCast hM_pos.le ht

private lemma prod_range_le_const_mul_pow_mul_prod {c d : ℕ → ℝ} {δ : ℝ} {N : ℕ}
    (hδ : 0 ≤ δ) (hc : ∀ k, 0 ≤ c k) (hd : ∀ k, 0 < d k)
    (hN : ∀ k ≥ N, c k ≤ (1 + δ) * d k) :
    ∃ K > 0, ∀ t ≥ N,
      ∏ k ∈ Finset.range t, c k ≤ K * ((1 + δ) ^ t * ∏ k ∈ Finset.range t, d k) := by
  let Pc : ℝ := ∏ k ∈ Finset.range N, c k
  let Pd : ℝ := ∏ k ∈ Finset.range N, d k
  have hPc_nn : 0 ≤ Pc := Finset.prod_nonneg fun k _ ↦ hc k
  have hPd_pos : 0 < Pd := Finset.prod_pos fun k _ ↦ hd k
  refine ⟨max (Pc / Pd) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ 1), fun t ht ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
  have htail_le :
      ∏ k ∈ Finset.range m, c (N + k) ≤ (1 + δ) ^ m * ∏ k ∈ Finset.range m, d (N + k) := by
    have h1 :
        ∏ k ∈ Finset.range m, c (N + k) ≤ ∏ k ∈ Finset.range m, ((1 + δ) * d (N + k)) :=
      Finset.prod_le_prod₀ (fun k _ ↦ hc (N + k)) (fun k _ ↦ hN (N + k) (by omega))
    rwa [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range] at h1
  have hdiv :
      (∏ k ∈ Finset.range (N + m), d k) / Pd = ∏ k ∈ Finset.range m, d (N + k) := by
    rw [Finset.prod_range_add d N m, mul_div_cancel_left₀ _ hPd_pos.ne']
  have htail_le' :
      ∏ k ∈ Finset.range m, c (N + k) ≤
        (1 + δ) ^ (N + m) * ((∏ k ∈ Finset.range (N + m), d k) / Pd) := by
    rw [hdiv]
    exact htail_le.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by linarith) (by omega))
      (Finset.prod_nonneg fun k _ ↦ (hd (N + k)).le))
  calc
    ∏ k ∈ Finset.range (N + m), c k
        = Pc * ∏ k ∈ Finset.range m, c (N + k) := Finset.prod_range_add c N m
    _ ≤ Pc * ((1 + δ) ^ (N + m) * ((∏ k ∈ Finset.range (N + m), d k) / Pd)) :=
          mul_le_mul_of_nonneg_left htail_le' hPc_nn
    _ = (Pc / Pd) * ((1 + δ) ^ (N + m) * ∏ k ∈ Finset.range (N + m), d k) := by ring
    _ ≤ max (Pc / Pd) 1 * ((1 + δ) ^ (N + m) * ∏ k ∈ Finset.range (N + m), d k) :=
          mul_le_mul_of_nonneg_right (le_max_left _ 1)
            (mul_nonneg (pow_nonneg (by linarith) _) (Finset.prod_nonneg fun k _ ↦ (hd k).le))

/-- Asymptotic product perturbation stability: if `0 ≤ c k`, `0 < d_min ≤ d k ≤ d_max`,
`ε k → 0`, and eventually `c k ≤ d k + ε k`, then
`scalarProductLyapunovBound c ≤ scalarProductLyapunovBound d`. -/
theorem scalarProductLyapunovBound_le_of_eventually_le_add
    {c d ε : ℕ → ℝ} {d_min d_max : ℝ}
    (hc : ∀ k, 0 ≤ c k) (hd_min_pos : 0 < d_min)
    (hd_min : ∀ k, d_min ≤ d k) (hd_max : ∀ k, d k ≤ d_max)
    (hε : Filter.Tendsto ε Filter.atTop (𝓝 0))
    (hle : ∀ᶠ k in Filter.atTop, c k ≤ d k + ε k) :
    scalarProductLyapunovBound c ≤ scalarProductLyapunovBound d := by
  have hd_pos : ∀ k, 0 < d k := fun k ↦ lt_of_lt_of_le hd_min_pos (hd_min k)
  have hd_bound : scalarProductLyapunovBound d ≤ ENNReal.ofReal (max d_max 1) :=
    scalarProductLyapunovBound_le_of_le_const (lt_of_lt_of_le zero_lt_one (le_max_right d_max 1))
      (fun k ↦ (hd_pos k).le) (fun k ↦ (hd_max k).trans (le_max_left d_max 1))
  have hd_ne_top : scalarProductLyapunovBound d ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hd_bound
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
  obtain ⟨r, hr1, hr2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp
    (ENNReal.lt_add_right hd_ne_top (ENNReal.coe_ne_zero.mpr hη.ne'))
  obtain ⟨s, hs1, hs2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr2
  have hr_pos : 0 < (r : ℝ) :=
    NNReal.coe_pos.mpr (ENNReal.coe_pos.mp (lt_of_le_of_lt zero_le hr1))
  have hrs : (r : ℝ) < (s : ℝ) := ENNReal.coe_lt_coe.mp hs1
  let δ : ℝ := min 1 (((s : ℝ) - (r : ℝ)) / (3 * (r : ℝ)))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos (sub_pos.mpr hrs) (by positivity))
  have hδ_le_one : δ ≤ 1 := min_le_left _ _
  have hδ_sq : (1 + δ) ^ 2 * (r : ℝ) ≤ (s : ℝ) := by
    have h1 : δ ^ 2 ≤ δ := by nlinarith
    have h2 : 3 * δ ≤ ((s : ℝ) - (r : ℝ)) / (r : ℝ) := by
      have hle' : δ ≤ ((s : ℝ) - (r : ℝ)) / (3 * (r : ℝ)) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at hle'
      rw [le_div_iff₀ hr_pos]; linarith
    calc
      (1 + δ) ^ 2 * (r : ℝ) ≤ (1 + 3 * δ) * (r : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) hr_pos.le
      _ = (r : ℝ) + 3 * δ * (r : ℝ) := by ring
      _ ≤ (r : ℝ) + (((s : ℝ) - (r : ℝ)) / (r : ℝ)) * (r : ℝ) :=
        add_le_add_right (mul_le_mul_of_nonneg_right h2 hr_pos.le) _
      _ = (s : ℝ) := by rw [div_mul_cancel₀ _ hr_pos.ne']; ring
  have hev_eps : ∀ᶠ k in atTop, ε k < δ * d_min := by
    refine eventually_atTop.mpr ?_
    obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.mp hε) (δ * d_min) (mul_pos hδ_pos hd_min_pos)
    exact ⟨K₀, fun k hk ↦ (le_abs_self (ε k)).trans_lt (by simpa [Real.dist_eq] using hK₀ k hk)⟩
  have hev_mul : ∀ᶠ k in atTop, c k ≤ (1 + δ) * d k := by
    filter_upwards [hle, hev_eps] with k hk_le hk_eps
    linarith [hk_eps.le.trans (mul_le_mul_of_nonneg_left (hd_min k) hδ_pos.le)]
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev_mul
  obtain ⟨K, hK_pos, hprod_bound⟩ :=
    prod_range_le_const_mul_pow_mul_prod hδ_pos.le hc hd_pos hN
  have hev_d : ∀ᶠ t : ℕ in atTop, (∏ k ∈ Finset.range t, d k) ^ (1 / (t : ℝ)) < (r : ℝ) := by
    have hr_lim : scalarProductLyapunovBound d < ENNReal.ofReal (r : ℝ) := by simpa using hr1
    rw [scalarProductLyapunovBound_def] at hr_lim
    filter_upwards [Filter.eventually_lt_of_limsup_lt hr_lim] with t ht
    exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mp ht
  have hev_K : ∀ᶠ t : ℕ in atTop, K ^ (1 / (t : ℝ)) < 1 + δ :=
    (tendsto_const_rpow_inv hK_pos).eventually (Iio_mem_nhds (by linarith))
  have hle_s : scalarProductLyapunovBound c ≤ (s : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, scalarProductLyapunovBound_def]
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_ge_atTop (max N 1), hev_d, hev_K] with t ht hdt hKt
    have hprod_nn : 0 ≤ (1 + δ) ^ t * ∏ k ∈ Finset.range t, d k :=
      mul_nonneg (pow_nonneg (by linarith) _) (Finset.prod_nonneg fun k _ ↦ (hd_pos k).le)
    refine ENNReal.ofReal_le_ofReal ?_
    calc
      (∏ k ∈ Finset.range t, c k) ^ (1 / (t : ℝ))
          ≤ (K * ((1 + δ) ^ t * ∏ k ∈ Finset.range t, d k)) ^ (1 / (t : ℝ)) :=
            Real.rpow_le_rpow (Finset.prod_nonneg fun k _ ↦ hc k)
              (hprod_bound t ((le_max_left N 1).trans ht)) (by positivity)
      _ = K ^ (1 / (t : ℝ)) * ((1 + δ) ^ t * ∏ k ∈ Finset.range t, d k) ^ (1 / (t : ℝ)) :=
            Real.mul_rpow hK_pos.le hprod_nn
      _ = K ^ (1 / (t : ℝ)) * ((1 + δ) * (∏ k ∈ Finset.range t, d k) ^ (1 / (t : ℝ))) := by
            rw [Real.mul_rpow (pow_nonneg (by linarith) _)
              (Finset.prod_nonneg fun k _ ↦ (hd_pos k).le),
              pow_rpow_inv_natCast (by linarith) ((le_max_right N 1).trans ht)]
      _ ≤ (1 + δ) * ((1 + δ) * (r : ℝ)) :=
            mul_le_mul hKt.le (mul_le_mul_of_nonneg_left hdt.le (by linarith))
              (mul_nonneg (by linarith)
                (Real.rpow_nonneg (Finset.prod_nonneg fun k _ ↦ (hd_pos k).le) _))
              (by linarith)
      _ = (1 + δ) ^ 2 * (r : ℝ) := by ring
      _ ≤ (s : ℝ) := hδ_sq
  exact hle_s.trans hs2.le

/-- If `h t → ∞` as `t → ∞` and eventually `Real.sqrt t * h t ≤ (X t).card`, then
`(X t).card ^ 2 / t → ∞` as `t → ∞`. -/
theorem tendsto_card_sq_div_of_sqrt_mul {X : ℕ → Finset ℕ} {h : ℕ → ℝ}
    (hh : Filter.Tendsto h Filter.atTop Filter.atTop)
    (hle : ∀ᶠ t : ℕ in Filter.atTop, Real.sqrt t * h t ≤ ((X t).card : ℝ)) :
    Filter.Tendsto (fun t : ℕ ↦ ((X t).card : ℝ) ^ 2 / (t : ℝ)) Filter.atTop Filter.atTop := by
  have hh_sq : Tendsto (fun t : ℕ ↦ (h t) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by omega : 2 ≠ 0)).comp hh
  refine tendsto_atTop_mono' atTop ?_ hh_sq
  filter_upwards [eventually_ge_atTop (1 : ℕ), hh.eventually_ge_atTop 0, hle] with t ht1 hh0 hle_t
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
  have hmul_nn : 0 ≤ Real.sqrt t * h t := mul_nonneg (Real.sqrt_nonneg t) hh0
  have hsq : (Real.sqrt t * h t) ^ 2 ≤ ((X t).card : ℝ) ^ 2 := by nlinarith
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg t)] at hsq
  rw [le_div_iff₀ ht_pos]
  linarith

private lemma tendsto_superlinear_exponent {X : ℕ → Finset ℕ}
    (hX_card : Tendsto (fun t : ℕ ↦ ((X t).card : ℝ) ^ 2 / (t : ℝ)) atTop atTop) :
    Tendsto (fun t : ℕ ↦ (((X t).card : ℝ) * (((X t).card : ℝ) - 1)) / (2 * (t : ℝ)))
      atTop atTop := by
  have h4 : Tendsto (fun t : ℕ ↦ (1 / 4 : ℝ) * (((X t).card : ℝ) ^ 2 / (t : ℝ))) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) hX_card
  refine tendsto_atTop_mono' atTop ?_ h4
  filter_upwards [eventually_ge_atTop (1 : ℕ), hX_card.eventually_ge_atTop 4] with t ht1 hge4
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
  have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht1
  have hm_nn : (0 : ℝ) ≤ ((X t).card : ℝ) := Nat.cast_nonneg _
  have hsq4 : 4 ≤ ((X t).card : ℝ) ^ 2 := by
    have h1 : 4 * (t : ℝ) ≤ ((X t).card : ℝ) ^ 2 := (le_div_iff₀ ht_pos).mp hge4
    nlinarith
  have hm2 : 2 ≤ ((X t).card : ℝ) := by nlinarith
  have hnum : (1 / 2 : ℝ) * ((X t).card : ℝ) ^ 2 ≤
      ((X t).card : ℝ) * (((X t).card : ℝ) - 1) := by
    calc
      (1 / 2 : ℝ) * ((X t).card : ℝ) ^ 2
          = ((X t).card : ℝ) * ((1 / 2 : ℝ) * ((X t).card : ℝ)) := by ring
      _ ≤ ((X t).card : ℝ) * (((X t).card : ℝ) - 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hm_nn
  rw [show (1 / 4 : ℝ) * (((X t).card : ℝ) ^ 2 / (t : ℝ)) =
      ((1 / 2 : ℝ) * ((X t).card : ℝ) ^ 2) / (2 * (t : ℝ)) by ring]
  exact div_le_div_of_nonneg_right hnum (by positivity)

/-- Superlinear product decay: if `0 ≤ c k ≤ C` (`0 < C`), `0 < B`, `0 < a < 1`, and for each
`t` there is `X t ⊆ Finset.range t` on which `c k ≤ B * a ^ k` with `(X t).card ^ 2 / t → ∞`,
then `scalarProductLyapunovBound c = 0`. -/
theorem scalarProductLyapunovBound_eq_zero_of_superlinear_set
    {c : ℕ → ℝ} {C B a : ℝ} {X : ℕ → Finset ℕ}
    (hC : 0 < C) (hc0 : ∀ k, 0 ≤ c k) (hcC : ∀ k, c k ≤ C)
    (hB : 0 < B) (ha0 : 0 < a) (ha1 : a < 1)
    (hX_sub : ∀ t, X t ⊆ Finset.range t)
    (hX_bound : ∀ t, ∀ k ∈ X t, c k ≤ B * a ^ k)
    (hX_card : Filter.Tendsto (fun t : ℕ ↦ ((X t).card : ℝ) ^ 2 / (t : ℝ))
      Filter.atTop Filter.atTop) :
    scalarProductLyapunovBound c = 0 := by
  let C' : ℝ := max C 1
  let B' : ℝ := max B 1
  have hC'_pos : 0 < C' := lt_of_lt_of_le hC (le_max_left C 1)
  have hB'_pos : 0 < B' := lt_of_lt_of_le hB (le_max_left B 1)
  let K : ℝ := C' * B'
  have hK_pos : 0 < K := mul_pos hC'_pos hB'_pos
  let q : ℕ → ℝ := fun t ↦ (((X t).card : ℝ) * (((X t).card : ℝ) - 1)) / (2 * (t : ℝ))
  have ha_lim : Tendsto (fun t : ℕ ↦ K * a ^ q t) atTop (𝓝 0) := by
    have ha_base : Tendsto (fun x : ℝ ↦ a ^ x) atTop (𝓝 0) :=
      tendsto_rpow_atTop_of_base_lt_one a (by linarith) ha1
    simpa only [Function.comp_def, mul_zero] using
      tendsto_const_nhds.mul (ha_base.comp (tendsto_superlinear_exponent hX_card))
  have hroot_lim :
      Tendsto (fun t : ℕ ↦ (∏ k ∈ Finset.range t, c k) ^ (1 / (t : ℝ))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ha_lim
      (Eventually.of_forall fun t ↦ Real.rpow_nonneg (Finset.prod_nonneg fun k _ ↦ hc0 k) _) ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with t ht1
    have hrest_le : ∏ k ∈ (Finset.range t) \ X t, c k ≤ C' ^ t := by
      have h1 : ∏ k ∈ (Finset.range t) \ X t, c k ≤ C' ^ ((Finset.range t) \ X t).card := by
        conv_rhs => rw [← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun k _ ↦ hc0 k) (fun k _ ↦ (hcC k).trans (le_max_left C 1))
      exact h1.trans (pow_le_pow_right₀ (le_max_right C 1)
        ((Finset.card_le_card Finset.sdiff_subset).trans_eq (Finset.card_range t)))
    have hX_le :
        ∏ k ∈ X t, c k ≤ B' ^ t * a ^ (((X t).card : ℝ) * (((X t).card : ℝ) - 1) / 2) := by
      have h1 : ∏ k ∈ X t, c k ≤ ∏ k ∈ X t, (B' * a ^ k) :=
        Finset.prod_le_prod₀ (fun k _ ↦ hc0 k) fun k hk ↦
          (hX_bound t k hk).trans
            (mul_le_mul_of_nonneg_right (le_max_left B 1) (pow_nonneg ha0.le k))
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum] at h1
      have ha_pow :
          a ^ (∑ k ∈ X t, k) ≤ a ^ (((X t).card : ℝ) * (((X t).card : ℝ) - 1) / 2) := by
        rw [← Real.rpow_natCast a (∑ k ∈ X t, k)]
        exact Real.rpow_le_rpow_of_exponent_ge ha0 ha1.le (card_mul_sub_one_div_two_le_sum (X t))
      exact h1.trans (mul_le_mul
        (pow_le_pow_right₀ (le_max_right B 1)
          ((Finset.card_le_card (hX_sub t)).trans_eq (Finset.card_range t)))
        ha_pow (pow_nonneg ha0.le _) (pow_nonneg hB'_pos.le _))
    have hprod_le :
        ∏ k ∈ Finset.range t, c k ≤
          K ^ t * a ^ (((X t).card : ℝ) * (((X t).card : ℝ) - 1) / 2) := by
      rw [← Finset.prod_sdiff (hX_sub t)]
      calc
        (∏ k ∈ (Finset.range t) \ X t, c k) * (∏ k ∈ X t, c k)
            ≤ C' ^ t * (B' ^ t * a ^ (((X t).card : ℝ) * (((X t).card : ℝ) - 1) / 2)) :=
              mul_le_mul hrest_le hX_le (Finset.prod_nonneg fun k _ ↦ hc0 k)
                (pow_nonneg hC'_pos.le _)
        _ = K ^ t * a ^ (((X t).card : ℝ) * (((X t).card : ℝ) - 1) / 2) := by
              rw [mul_pow, mul_assoc]
    calc
      (∏ k ∈ Finset.range t, c k) ^ (1 / (t : ℝ))
          ≤ (K ^ t * a ^ (((X t).card : ℝ) * (((X t).card : ℝ) - 1) / 2)) ^ (1 / (t : ℝ)) :=
            Real.rpow_le_rpow (Finset.prod_nonneg fun k _ ↦ hc0 k) hprod_le (by positivity)
      _ = (K ^ t) ^ (1 / (t : ℝ)) *
            (a ^ (((X t).card : ℝ) * (((X t).card : ℝ) - 1) / 2)) ^ (1 / (t : ℝ)) :=
            Real.mul_rpow (pow_nonneg hK_pos.le _) (Real.rpow_nonneg ha0.le _)
      _ = K * a ^ q t := by
            rw [pow_rpow_inv_natCast hK_pos.le ht1, ← Real.rpow_mul ha0.le]
            congr 2
            dsimp [q]
            ring
  rw [scalarProductLyapunovBound_def]
  exact (((ENNReal.continuous_ofReal.tendsto 0).comp hroot_lim).limsup_eq).trans ENNReal.ofReal_zero

/-! ### Non-Trivial Concrete Period-2 Witness and Matrix Product Order Counterexample -/

private lemma l2_opNorm_fin2_le (M : Matrix (Fin 2) (Fin 2) ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hsq : ∀ x₀ x₁ : ℝ,
      (M 0 0 * x₀ + M 0 1 * x₁) ^ 2 + (M 1 0 * x₀ + M 1 1 * x₁) ^ 2 ≤
        r ^ 2 * (x₀ ^ 2 + x₁ ^ 2)) :
    ‖M‖ ≤ r := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M).opNorm_le_bound hr fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg x))).mp ?_
  rw [mul_pow]
  simp only [EuclideanSpace.norm_sq_eq, Matrix.ofLp_toEuclideanCLM, Real.norm_eq_abs, sq_abs,
    Fin.sum_univ_two, Matrix.mulVec, dotProduct]
  exact hsq (x.ofLp 0) (x.ofLp 1)

/-- Period-2 non-diagonal `2 × 2` matrix sequence alternating between the all-`1 / 3` matrix
and the symmetric `(1 / 2, 1 / 4)` matrix. -/
@[expose]
noncomputable def witnessMatSeq (k : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if k % 2 = 0 then Matrix.of fun _ _ : Fin 2 ↦ (1 / 3 : ℝ)
  else Matrix.of fun i j : Fin 2 ↦ if i = j then (1 / 2 : ℝ) else (1 / 4 : ℝ)

/-- Definitional equality unfolding `witnessMatSeq`. -/
lemma witnessMatSeq_def (k : ℕ) :
    witnessMatSeq k =
      if k % 2 = 0 then Matrix.of fun _ _ : Fin 2 ↦ (1 / 3 : ℝ)
      else Matrix.of fun i j : Fin 2 ↦ if i = j then (1 / 2 : ℝ) else (1 / 4 : ℝ) := rfl

/-- Evaluation of `witnessMatSeq` at even indices `2 * m`. -/
@[simp, grind =]
theorem witnessMatSeq_even (m : ℕ) :
    witnessMatSeq (2 * m) = Matrix.of fun _ _ : Fin 2 ↦ (1 / 3 : ℝ) := by
  simp [witnessMatSeq_def]

/-- Evaluation of `witnessMatSeq` at odd indices `2 * m + 1`. -/
@[simp, grind =]
theorem witnessMatSeq_odd (m : ℕ) :
    witnessMatSeq (2 * m + 1) =
      Matrix.of fun i j : Fin 2 ↦ if i = j then (1 / 2 : ℝ) else (1 / 4 : ℝ) := by
  have hmod : (2 * m + 1) % 2 = 1 := by omega
  simp [witnessMatSeq_def, hmod]

/-- Period-2 scalar contraction bound sequence alternating `2 / 3` and `3 / 4`. -/
@[expose]
noncomputable def witnessBoundSeq (k : ℕ) : ℝ :=
  if k % 2 = 0 then (2 / 3 : ℝ) else (3 / 4 : ℝ)

/-- Definitional equality unfolding `witnessBoundSeq`. -/
lemma witnessBoundSeq_def (k : ℕ) :
    witnessBoundSeq k = if k % 2 = 0 then (2 / 3 : ℝ) else (3 / 4 : ℝ) := rfl

/-- Evaluation of `witnessBoundSeq` at even indices `2 * m`. -/
@[simp, grind =]
theorem witnessBoundSeq_even (m : ℕ) :
    witnessBoundSeq (2 * m) = (2 / 3 : ℝ) := by simp [witnessBoundSeq_def]

/-- Evaluation of `witnessBoundSeq` at odd indices `2 * m + 1`. -/
@[simp, grind =]
theorem witnessBoundSeq_odd (m : ℕ) :
    witnessBoundSeq (2 * m + 1) = (3 / 4 : ℝ) := by
  have hmod : (2 * m + 1) % 2 = 1 := by omega
  simp [witnessBoundSeq_def, hmod]

/-- `witnessMatSeq` is 2-periodic. -/
theorem witnessMatSeq_periodic (k : ℕ) :
    witnessMatSeq (k + 2) = witnessMatSeq k := by simp [witnessMatSeq_def]

/-- Every matrix in `witnessMatSeq` is non-diagonal. -/
theorem witnessMatSeq_non_diagonal (k : ℕ) :
    witnessMatSeq k 0 1 ≠ 0 := by rw [witnessMatSeq_def]; split_ifs <;> simp

/-- `matrixProductLyapunovExp witnessMatSeq` is bounded above by
`scalarProductLyapunovBound witnessBoundSeq`. -/
theorem matrixProductLyapunovExp_witnessMatSeq_le :
    matrixProductLyapunovExp witnessMatSeq ≤ scalarProductLyapunovBound witnessBoundSeq := by
  refine matrixProductLyapunovExp_le_scalarProductLyapunovBound ?_ ?_
  · intro k
    rw [witnessBoundSeq_def]
    split_ifs <;> norm_num
  · intro k
    rw [witnessMatSeq_def, witnessBoundSeq_def]
    split_ifs
    · refine l2_opNorm_fin2_le _ (by norm_num) fun x₀ x₁ ↦ ?_
      simp only [Matrix.of_apply]
      nlinarith [sq_nonneg (x₀ - x₁)]
    · refine l2_opNorm_fin2_le _ (by norm_num) fun x₀ x₁ ↦ ?_
      simp only [Matrix.of_apply]
      norm_num
      nlinarith [sq_nonneg (x₀ - x₁)]

/-- Exact evaluation of `scalarProductLyapunovBound witnessBoundSeq` as
`ENNReal.ofReal ((1 / 2 : ℝ) ^ (1 / 2 : ℝ))`. -/
theorem scalarProductLyapunovBound_witnessBoundSeq_eq :
    scalarProductLyapunovBound witnessBoundSeq =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (1 / (2 : ℝ))) := by
  have hper : ∀ k, witnessBoundSeq (k + 2) = witnessBoundSeq k := by
    intro k; simp [witnessBoundSeq_def]
  have hnn : ∀ k, 0 ≤ witnessBoundSeq k := by
    intro k; rw [witnessBoundSeq_def]; split_ifs <;> norm_num
  have h0 : witnessBoundSeq 0 = (2 / 3 : ℝ) := by simpa using witnessBoundSeq_even 0
  have h1 : witnessBoundSeq 1 = (3 / 4 : ℝ) := by simpa using witnessBoundSeq_odd 0
  rw [scalarProductLyapunovBound_periodic (by omega) hnn hper, Finset.prod_range_succ,
    Finset.prod_range_one, h0, h1]
  norm_num

/-- Strict contraction `scalarProductLyapunovBound witnessBoundSeq < 1`. -/
theorem scalarProductLyapunovBound_witnessBoundSeq_lt_one :
    scalarProductLyapunovBound witnessBoundSeq < 1 := by
  rw [scalarProductLyapunovBound_witnessBoundSeq_eq, ← ENNReal.ofReal_one,
    ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
  exact Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)

/-- Strict contraction `matrixProductLyapunovExp witnessMatSeq < 1`. -/
theorem matrixProductLyapunovExp_witnessMatSeq_lt_one :
    matrixProductLyapunovExp witnessMatSeq < 1 :=
  lt_of_le_of_lt matrixProductLyapunovExp_witnessMatSeq_le
    scalarProductLyapunovBound_witnessBoundSeq_lt_one

/-- Any trajectory `θ : ℕ → EuclideanSpace ℝ (Fin 2)` driven by `witnessMatSeq` around `θStar`
converges R-linearly to `θStar`. -/
theorem convergesRLinearlyTo_of_witnessMatSeq
    {θ : ℕ → EuclideanSpace ℝ (Fin 2)} {θStar : EuclideanSpace ℝ (Fin 2)}
    (hstep : ∀ k, θ (k + 1) - θStar = WithLp.toLp 2 (witnessMatSeq k *ᵥ (θ k - θStar).ofLp)) :
    ConvergesRLinearlyTo θ θStar :=
  convergesRLinearlyTo_iff_rootConvergenceFactor_lt_one.mpr
    ((rootConvergenceFactor_le_matrixProductLyapunovExp hstep).trans_lt
      matrixProductLyapunovExp_witnessMatSeq_lt_one)

/-- Right-multiplied matrix prefix product `A 0 * A 1 * ... * A (t - 1)` (`0 ↦ 1`,
`t + 1 ↦ matRightPrefixProd A t * A t`) for the reversed-order Lyapunov bound. -/
@[expose]
def matRightPrefixProd {n : ℕ} (A : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => 1
  | t + 1 => matRightPrefixProd A t * A t

/-- Base case of `matRightPrefixProd` at `t = 0`. -/
@[simp, grind =]
theorem matRightPrefixProd_zero {n : ℕ} (A : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    matRightPrefixProd A 0 = 1 := rfl

/-- Recursive step of `matRightPrefixProd` at `t + 1`. -/
@[simp, grind =]
theorem matRightPrefixProd_succ {n : ℕ} (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (t : ℕ) :
    matRightPrefixProd A (t + 1) = matRightPrefixProd A t * A t := rfl

/-- Lyapunov exponent of the right-multiplied prefix product `matRightPrefixProd A t`. -/
@[expose]
noncomputable def matrixRightProductLyapunovExp {n : ℕ}
    (A : ℕ → Matrix (Fin n) (Fin n) ℝ) : ℝ≥0∞ :=
  Filter.limsup
    (fun t : ℕ ↦ ENNReal.ofReal (‖matRightPrefixProd A t‖ ^ (1 / (t : ℝ)))) Filter.atTop

/-- Definitional equality unfolding `matrixRightProductLyapunovExp`. -/
lemma matrixRightProductLyapunovExp_def {n : ℕ} (A : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    matrixRightProductLyapunovExp A =
      Filter.limsup
        (fun t : ℕ ↦ ENNReal.ofReal (‖matRightPrefixProd A t‖ ^ (1 / (t : ℝ)))) Filter.atTop := rfl

private lemma l2_opNorm_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ‖Mᵀ‖ = ‖M‖ := by
  have hstar : Mᵀ = star M := by ext i j; simp
  rw [hstar, norm_star]

/-- For Newton-type error matrices `A k = 1 - η k • (Hhat k)⁻¹ * H` with symmetric `Hhat k` and
symmetric invertible `H`, `(matRightPrefixProd A t)ᵀ = H * matPrefixProd A t * H⁻¹`, so the
right-multiplied Lyapunov exponent equals the left-multiplied Lyapunov
exponent. -/
theorem matrixRightProductLyapunovExp_eq_of_symm_posDef {n : ℕ}
    {H : Matrix (Fin n) (Fin n) ℝ} (hH_symm : H.IsSymm) (hH_det : IsUnit H.det)
    {Hhat : ℕ → Matrix (Fin n) (Fin n) ℝ} (hHhat : ∀ k, (Hhat k).IsSymm) (η : ℕ → ℝ) :
    matrixRightProductLyapunovExp (fun k ↦ 1 - η k • (Hhat k)⁻¹ * H) =
      matrixProductLyapunovExp (fun k ↦ 1 - η k • (Hhat k)⁻¹ * H) := by
  let A : ℕ → Matrix (Fin n) (Fin n) ℝ := fun k ↦ 1 - η k • (Hhat k)⁻¹ * H
  have hHHinv : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H hH_det
  have hHinvH : H⁻¹ * H = 1 := Matrix.nonsing_inv_mul H hH_det
  have hAT : ∀ k, (A k)ᵀ = H * A k * H⁻¹ := fun k ↦ by
    have hinv_symm : ((Hhat k)⁻¹)ᵀ = (Hhat k)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, (hHhat k).eq]
    have hcomm : (A k)ᵀ * H = H * A k := by
      dsimp only [A]
      rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.smul_mul, Matrix.transpose_smul,
        Matrix.transpose_mul, hH_symm.eq, hinv_symm, Matrix.sub_mul, Matrix.one_mul,
        Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    calc
      (A k)ᵀ = (A k)ᵀ * (H * H⁻¹) := by rw [hHHinv, Matrix.mul_one]
      _ = ((A k)ᵀ * H) * H⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = H * A k * H⁻¹ := by rw [hcomm]
  have hconj : ∀ t, (matRightPrefixProd A t)ᵀ = H * matPrefixProd A t * H⁻¹ := fun t ↦ by
    induction t with
    | zero => simp [hHHinv]
    | succ t ih =>
      rw [matRightPrefixProd_succ, Matrix.transpose_mul, hAT t, ih, matPrefixProd_succ]
      calc
        (H * A t * H⁻¹) * (H * matPrefixProd A t * H⁻¹)
            = H * A t * (H⁻¹ * (H * (matPrefixProd A t * H⁻¹))) := by simp only [Matrix.mul_assoc]
        _ = H * A t * ((H⁻¹ * H) * (matPrefixProd A t * H⁻¹)) := by
            rw [← Matrix.mul_assoc H⁻¹ H]
        _ = H * (A t * matPrefixProd A t) * H⁻¹ := by
            rw [hHinvH, Matrix.one_mul]; simp only [Matrix.mul_assoc]
  rw [matrixRightProductLyapunovExp_def, matrixProductLyapunovExp_def]
  refine le_antisymm ?_ ?_
  · refine limsup_ofReal_rpow_inv_le_of_mul_const (mul_nonneg (norm_nonneg H) (norm_nonneg H⁻¹))
      (fun t ↦ norm_nonneg _) (fun t ↦ norm_nonneg _) fun t ↦ ?_
    rw [← l2_opNorm_transpose (matRightPrefixProd A t), hconj t]
    calc
      ‖H * matPrefixProd A t * H⁻¹‖
          ≤ ‖H * matPrefixProd A t‖ * ‖H⁻¹‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖H‖ * ‖matPrefixProd A t‖) * ‖H⁻¹‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ = ‖matPrefixProd A t‖ * (‖H‖ * ‖H⁻¹‖) := by ring
  · refine limsup_ofReal_rpow_inv_le_of_mul_const (mul_nonneg (norm_nonneg H⁻¹) (norm_nonneg H))
      (fun t ↦ norm_nonneg _) (fun t ↦ norm_nonneg _) fun t ↦ ?_
    have hinv_conj : matPrefixProd A t = H⁻¹ * (matRightPrefixProd A t)ᵀ * H := by
      rw [hconj t]
      exact (calc
        H⁻¹ * (H * matPrefixProd A t * H⁻¹) * H
            = (H⁻¹ * H) * matPrefixProd A t * (H⁻¹ * H) := by simp only [Matrix.mul_assoc]
        _ = matPrefixProd A t := by rw [hHinvH, Matrix.one_mul, Matrix.mul_one]).symm
    rw [hinv_conj]
    calc
      ‖H⁻¹ * (matRightPrefixProd A t)ᵀ * H‖
          ≤ ‖H⁻¹ * (matRightPrefixProd A t)ᵀ‖ * ‖H‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖H⁻¹‖ * ‖(matRightPrefixProd A t)ᵀ‖) * ‖H‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ = ‖matRightPrefixProd A t‖ * (‖H⁻¹‖ * ‖H‖) := by
          rw [l2_opNorm_transpose]; ring

end Papers.arxiv_2202_05800
