module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ren Chunying, Wu Zijun, Xu Dachuan, Yang
   Xiaoguang, "$\frac{\rho}{1-\epsilon}$-approximate pure Nash equilibria algorithms for
   weighted congestion games and their runtimes", arXiv:2208.11309 (v1),
   https://arxiv.org/abs/2208.11309. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11309.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-!
# Polynomial Approximate Potentials, Equilibrium Existence, and Cost Bounds

This module proves all structural results from Section 2.3 of Ren, Wu, Xu, and Yang
(`arXiv:2208.11309v1`): the Christodoulou–Gairing–Giannakopoulos–Spirakis unilateral approximate
potential inequality, the $\rho$-approximate cost potential property of
$\tilde{\Phi} = \rho \cdot \Phi$, existence of $\rho'$-approximate pure Nash equilibria for every
$\rho' \ge \rho(W, d)$, two-sided bounds on $\Phi$ and $\tilde{\Phi}$, and the parametric upper
bound on $N \cdot c_{\max}$.

## Source Correspondence

- `inv_approxRatio_mul_playerCost_sub_le_approxPotential_sub`,
  `isApproxCostPotentialOn_scaledApproxPotential`,
  `exists_approxNashEquilibriumOn_of_ge_approxRatio` — Section 2.3 approximate potential property
  (Definition 3 and Eq. (2.7)).
- `approxPotential_le_socialCost`, `minPosCoeff_le_scaledApproxPotential`,
  `div_approxRatio_le_approxPotential`, `div_approxRatio_le_minApproxPotential`,
  `card_mul_maxPlayerCost_le_param_bound` — Lemma 5 and Eq. (2.8).

## Axioms & Assumptions

All declarations in this module are proved unconditionally under standard Lean axioms.

## Scaling Convention

In Section 2.3, Definition 3 defines a $\rho$-approximate potential function via
$\Phi(S) - \Phi(s'_u, S_{-u}) \ge c_u(S) - \rho \cdot c_u(s'_u, S_{-u})$, while Eq. (2.7)
introduces the unscaled function $\Phi(S) = \sum_{e \in \mathcal{E}} \Psi_e(L(U_e(S)))$ for
$\rho = \frac{2W(d+1)}{2W+d+1}$. Because the unscaled function $\Phi$ satisfies the
$\rho^{-1}$-scaled inequality
$\Phi(S) - \Phi(s'_u, S_{-u}) \ge \rho^{-1} c_u(S) - c_u(s'_u, S_{-u})$
(`inv_approxRatio_mul_playerCost_sub_le_approxPotential_sub`), it is the scaled potential
$\tilde{\Phi} = \rho \cdot \Phi$ that satisfies Definition 3 verbatim
(`isApproxCostPotentialOn_scaledApproxPotential`). See `Counterexamples.lean` and
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2208_11309

open GameTheory


/-! ### Algebraic Power-Difference Helpers for Polynomial Approximate Potentials -/

private lemma range_succ_eq_insert_zero_Icc (d : ℕ) :
    Finset.range (d + 1) = insert 0 (Finset.Icc 1 d) := by
  ext k
  simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
  omega

private lemma sub_pow_succ_ge (x w : ℝ) (hx : 0 ≤ x) (hw : 0 ≤ w) :
    ∀ k : ℕ, w * (x + w) ^ k + (k : ℝ) * w * x ^ k ≤ (x + w) ^ (k + 1) - x ^ (k + 1)
  | 0 => by simp
  | k + 1 => by
    have ih := sub_pow_succ_ge x w hx hw k
    have hmul : (x + w) * (w * (x + w) ^ k + (k : ℝ) * w * x ^ k) ≤
        (x + w) * ((x + w) ^ (k + 1) - x ^ (k + 1)) :=
      mul_le_mul_of_nonneg_left ih (by linarith)
    have hx_le : (k : ℝ) * w * x ^ (k + 1) ≤ (k : ℝ) * w * ((x + w) * x ^ k) := by
      have hkx : 0 ≤ (k : ℝ) * w * x ^ k := by positivity
      calc
        (k : ℝ) * w * x ^ (k + 1) = ((k : ℝ) * w * x ^ k) * x := by rw [pow_succ]; ring
        _ ≤ ((k : ℝ) * w * x ^ k) * (x + w) := mul_le_mul_of_nonneg_left (by linarith) hkx
        _ = (k : ℝ) * w * ((x + w) * x ^ k) := by ring
    have hid : (x + w) ^ (k + 2) - x ^ (k + 2) =
        (x + w) * ((x + w) ^ (k + 1) - x ^ (k + 1)) + w * x ^ (k + 1) := by
      simp only [pow_succ]
      ring
    rw [hid, Nat.cast_add, Nat.cast_one]
    have hxp : (x + w) * (w * (x + w) ^ k + (k : ℝ) * w * x ^ k) =
        w * (x + w) ^ (k + 1) + (k : ℝ) * w * ((x + w) * x ^ k) := by
      rw [pow_succ']
      ring
    linarith

private lemma sub_pow_succ_le_trapezoid (x w : ℝ) (hx : 0 ≤ x) (hw : 0 ≤ w) :
    ∀ k : ℕ, 2 * ((x + w) ^ (k + 1) - x ^ (k + 1)) ≤
      ((k : ℝ) + 1) * w * ((x + w) ^ k + x ^ k)
  | 0 => by simp; linarith
  | k + 1 => by
    let b := x + w
    have hb_ge : x ≤ b := by dsimp [b]; linarith
    have ih : 2 * (b ^ (k + 1) - x ^ (k + 1)) ≤ ((k : ℝ) + 1) * w * (b ^ k + x ^ k) :=
      sub_pow_succ_le_trapezoid x w hx hw k
    have hid : 2 * (b ^ (k + 2) - x ^ (k + 2)) =
        (b + x) * (b ^ (k + 1) - x ^ (k + 1)) + w * (b ^ (k + 1) + x ^ (k + 1)) := by
      dsimp [b]
      simp only [pow_succ]
      ring
    have hmul : (b + x) * (2 * (b ^ (k + 1) - x ^ (k + 1))) ≤
        (b + x) * (((k : ℝ) + 1) * w * (b ^ k + x ^ k)) :=
      mul_le_mul_of_nonneg_left ih (by dsimp [b]; linarith)
    have hrearr : (b + x) * (b ^ k + x ^ k) ≤ 2 * (b ^ (k + 1) + x ^ (k + 1)) := by
      have hbk : x ^ k ≤ b ^ k := pow_le_pow_left₀ hx hb_ge k
      have hprod : 0 ≤ (b - x) * (b ^ k - x ^ k) := mul_nonneg (by linarith) (by linarith)
      have hdiff : 2 * (b ^ (k + 1) + x ^ (k + 1)) - (b + x) * (b ^ k + x ^ k) =
          (b - x) * (b ^ k - x ^ k) := by
        simp only [pow_succ]
        ring
      linarith
    have hkw_nn : 0 ≤ ((k : ℝ) + 1) * w := by positivity
    have hstep : ((k : ℝ) + 1) * w * ((b + x) * (b ^ k + x ^ k)) ≤
        ((k : ℝ) + 1) * w * (2 * (b ^ (k + 1) + x ^ (k + 1))) :=
      mul_le_mul_of_nonneg_left hrearr hkw_nn
    change 2 * (b ^ (k + 2) - x ^ (k + 2)) ≤
      (((k + 1 : ℕ) : ℝ) + 1) * w * (b ^ (k + 1) + x ^ (k + 1))
    rw [hid, Nat.cast_add, Nat.cast_one]
    linarith

private lemma approxEdgePotential_leave_bound {E : Type*} {d : ℕ} (hd : 1 ≤ d) {a : E → ℕ → ℝ}
    {e : E} (ha : ∀ k ∈ Finset.range (d + 1), 0 ≤ a e k) {W w x : ℝ} (hw1 : 1 ≤ w) (hwW : w ≤ W)
    (hx : 0 ≤ x) :
    (approxRatio W d)⁻¹ * (w * ∑ k ∈ Finset.range (d + 1), a e k * (x + w) ^ k) ≤
      approxEdgePotential d a e (x + w) - approxEdgePotential d a e x := by
  have hW_pos : 0 < W := zero_lt_one.trans_le (hw1.trans hwW)
  have hρ_one : 1 ≤ approxRatio W d := (approxRatio_bounds (hw1.trans hwW) hd).1
  have hinv_le_one : (approxRatio W d)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hρ_one
  rw [range_succ_eq_insert_zero_Icc d, Finset.sum_insert (by simp), pow_zero, mul_one, mul_add,
    mul_add, approxEdgePotential_apply, approxEdgePotential_apply]
  have h0 : (approxRatio W d)⁻¹ * (w * a e 0) ≤ a e 0 * (x + w) - a e 0 * x := by
    have ha0 : 0 ≤ a e 0 := ha 0 (Finset.mem_range.mpr (Nat.zero_lt_succ d))
    have hwa0 : 0 ≤ w * a e 0 := mul_nonneg (zero_le_one.trans hw1) ha0
    have hmul := mul_le_mul_of_nonneg_right hinv_le_one hwa0
    linarith
  have hsum : (approxRatio W d)⁻¹ * (w * ∑ k ∈ Finset.Icc 1 d, a e k * (x + w) ^ k) ≤
      (∑ k ∈ Finset.Icc 1 d, a e k * ((x + w) ^ (k + 1) / ((k : ℝ) + 1) + (x + w) ^ k / 2)) -
        ∑ k ∈ Finset.Icc 1 d, a e k * (x ^ (k + 1) / ((k : ℝ) + 1) + x ^ k / 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_mem := Finset.mem_Icc.mp hk
    have hk1 : 1 ≤ k := hk_mem.1
    have hkd : k ≤ d := hk_mem.2
    have hak : 0 ≤ a e k := ha k (Finset.mem_range.mpr (Nat.lt_succ_of_le hkd))
    rw [inv_approxRatio hW_pos d]
    have hterm : (1 / ((d : ℝ) + 1) + 1 / (2 * W)) * (w * (x + w) ^ k) ≤
        ((x + w) ^ (k + 1) / ((k : ℝ) + 1) + (x + w) ^ k / 2) -
          (x ^ (k + 1) / ((k : ℝ) + 1) + x ^ k / 2) := by
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hd_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
      have hkd_real : (k : ℝ) + 1 ≤ (d : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hkd 1
      have hk1_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have hpow_ge := (div_le_div_iff_of_pos_right hk_pos).mpr
        (sub_pow_succ_ge x w hx (by linarith) k)
      have hdiv_d : 1 / ((d : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
        one_div_le_one_div_of_le hk_pos hkd_real
      have hdiv_k : (1 : ℝ) / 2 ≤ (k : ℝ) / ((k : ℝ) + 1) := by
        rw [div_le_div_iff₀ zero_lt_two hk_pos]
        linarith
      have hdiv_W : w / (2 * W) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) zero_lt_two]
        linarith
      have hxw_nn : 0 ≤ (x + w) ^ k := pow_nonneg (by linarith) k
      have hx_nn : 0 ≤ x ^ k := pow_nonneg hx k
      have h1 : (1 / ((d : ℝ) + 1)) * (w * (x + w) ^ k) ≤
          (w * (x + w) ^ k) / ((k : ℝ) + 1) := by
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
          mul_le_mul_of_nonneg_right hdiv_d (mul_nonneg (by linarith) hxw_nn)
      have h2 : (w / 2) * x ^ k ≤ ((k : ℝ) * w * x ^ k) / ((k : ℝ) + 1) := by
        have hwx_nn : 0 ≤ w * x ^ k := mul_nonneg (by linarith) hx_nn
        have := mul_le_mul_of_nonneg_right hdiv_k hwx_nn
        calc
          (w / 2) * x ^ k = (1 / 2) * (w * x ^ k) := by ring
          _ ≤ ((k : ℝ) / ((k : ℝ) + 1)) * (w * x ^ k) := this
          _ = ((k : ℝ) * w * x ^ k) / ((k : ℝ) + 1) := by ring
      have h3 : (1 / (2 * W)) * (w * (x + w) ^ k) ≤ (x + w) ^ k / 2 := by
        have := mul_le_mul_of_nonneg_right hdiv_W hxw_nn
        calc
          (1 / (2 * W)) * (w * (x + w) ^ k) = (w / (2 * W)) * (x + w) ^ k := by ring
          _ ≤ (1 / 2) * (x + w) ^ k := this
          _ = (x + w) ^ k / 2 := by ring
      have hsplit : (w * (x + w) ^ k + (k : ℝ) * w * x ^ k) / ((k : ℝ) + 1) =
          (w * (x + w) ^ k) / ((k : ℝ) + 1) + ((k : ℝ) * w * x ^ k) / ((k : ℝ) + 1) :=
        add_div _ _ _
      have hsub_div : ((x + w) ^ (k + 1) - x ^ (k + 1)) / ((k : ℝ) + 1) =
          (x + w) ^ (k + 1) / ((k : ℝ) + 1) - x ^ (k + 1) / ((k : ℝ) + 1) :=
        sub_div _ _ _
      have hwx_ge : 0 ≤ ((w - 1) / 2) * x ^ k :=
        mul_nonneg (by linarith) hx_nn
      linarith
    have hmul := mul_le_mul_of_nonneg_left hterm hak
    linarith
  linarith

private lemma approxEdgePotential_join_bound {E : Type*} (d : ℕ) {a : E → ℕ → ℝ} {e : E}
    (ha : ∀ k ∈ Finset.range (d + 1), 0 ≤ a e k) {w x : ℝ} (hw1 : 1 ≤ w) (hx : 0 ≤ x) :
    approxEdgePotential d a e (x + w) - approxEdgePotential d a e x ≤
      w * ∑ k ∈ Finset.range (d + 1), a e k * (x + w) ^ k := by
  rw [range_succ_eq_insert_zero_Icc d, Finset.sum_insert (by simp), pow_zero, mul_one, mul_add,
    approxEdgePotential_apply, approxEdgePotential_apply]
  have hsum :
      (∑ k ∈ Finset.Icc 1 d, a e k * ((x + w) ^ (k + 1) / ((k : ℝ) + 1) + (x + w) ^ k / 2)) -
        (∑ k ∈ Finset.Icc 1 d, a e k * (x ^ (k + 1) / ((k : ℝ) + 1) + x ^ k / 2)) ≤
      w * ∑ k ∈ Finset.Icc 1 d, a e k * (x + w) ^ k := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_mem := Finset.mem_Icc.mp hk
    have hak : 0 ≤ a e k := ha k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk_mem.2))
    have hk_pos : (0 : ℝ) < 2 * ((k : ℝ) + 1) := by positivity
    have htrap := (div_le_div_iff_of_pos_right hk_pos).mpr
      (sub_pow_succ_le_trapezoid x w hx (zero_le_one.trans hw1) k)
    have htrap' : ((x + w) ^ (k + 1) - x ^ (k + 1)) / ((k : ℝ) + 1) ≤
        w * ((x + w) ^ k + x ^ k) / 2 := by
      have hk1_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hlhs : 2 * ((x + w) ^ (k + 1) - x ^ (k + 1)) / (2 * ((k : ℝ) + 1)) =
          ((x + w) ^ (k + 1) - x ^ (k + 1)) / ((k : ℝ) + 1) := by
        field_simp
      have hrhs : ((k : ℝ) + 1) * w * ((x + w) ^ k + x ^ k) / (2 * ((k : ℝ) + 1)) =
          w * ((x + w) ^ k + x ^ k) / 2 := by
        field_simp
      rwa [hlhs, hrhs] at htrap
    have hpow_le : x ^ k ≤ (x + w) ^ k := pow_le_pow_left₀ hx (by linarith) k
    have hdiff_nn : 0 ≤ (w - 1) * ((x + w) ^ k - x ^ k) / 2 :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) zero_le_two
    have hterm :
        ((x + w) ^ (k + 1) / ((k : ℝ) + 1) + (x + w) ^ k / 2) -
          (x ^ (k + 1) / ((k : ℝ) + 1) + x ^ k / 2) ≤ w * (x + w) ^ k := by
      have hsub_div : ((x + w) ^ (k + 1) - x ^ (k + 1)) / ((k : ℝ) + 1) =
          (x + w) ^ (k + 1) / ((k : ℝ) + 1) - x ^ (k + 1) / ((k : ℝ) + 1) :=
        sub_div _ _ _
      linarith
    have hmul := mul_le_mul_of_nonneg_left hterm hak
    linarith
  linarith

/-! ### Section 2.3: Approximate Potential Inequality, Equilibrium Existence, and Bounds -/

section ApproxPotentialResults

variable {ι E : Type*}

/-- Exact Christodoulou–Gairing–Giannakopoulos–Spirakis unilateral potential inequality for the
unscaled function `approxPotential`:
$\rho^{-1} c_u(S) - c_u(s'_u, S_{-u}) \le \Phi(S) - \Phi(s'_u, S_{-u})$. -/
theorem inv_approxRatio_mul_playerCost_sub_le_approxPotential_sub [Fintype ι] [DecidableEq ι]
    [Fintype E] {G : WeightedCongestionGame ι E} {W A : ℝ} {d : ℕ} {a : E → ℕ → ℝ}
    (hw : WeightCondition G W) (hL : LatencyCondition G d a A) (S : ι → Finset E) (u : ι)
    (s' : Finset E) :
    (approxRatio W d)⁻¹ * G.playerCost u S - G.playerCost u (Function.update S u s') ≤
      approxPotential G d a S - approxPotential G d a (Function.update S u s') := by
  classical
  let S' := Function.update S u s'
  have hS'u : S' u = s' := Function.update_self u s' S
  have hcost_S : G.playerCost u S =
      ∑ e : E, if e ∈ S u then G.weight u * G.latency e (G.load S e) else 0 := by
    rw [G.playerCost_apply, Finset.mul_sum, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hcost_S' : G.playerCost u S' =
      ∑ e : E, if e ∈ s' then G.weight u * G.latency e (G.load S' e) else 0 := by
    rw [G.playerCost_apply, hS'u, Finset.mul_sum, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hcost_S, Finset.mul_sum, hcost_S', approxPotential_apply, approxPotential_apply,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  by_cases hu : e ∈ S u <;> by_cases hs' : e ∈ s'
  · have hload : G.load S' e = G.load S e := G.load_update_of_mem_of_mem hu hs'
    simp only [hu, hs', ↓reduceIte]
    change (approxRatio W d)⁻¹ * (G.weight u * G.latency e (G.load S e)) -
        G.weight u * G.latency e (G.load S' e) ≤
      approxEdgePotential d a e (G.load S e) - approxEdgePotential d a e (G.load S' e)
    rw [hload, sub_self]
    have hρ1 : 1 ≤ approxRatio W d := (approxRatio_bounds hw.one_le_upper hL.one_le_deg).1
    have hinv : (approxRatio W d)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hρ1
    have hterm_nn : 0 ≤ G.weight u * G.latency e (G.load S e) :=
      mul_nonneg (hw.weight_nonneg u)
        (hL.latency_nonneg e (G.load_nonneg hw.weight_nonneg S e))
    have := mul_le_mul_of_nonneg_right hinv hterm_nn
    linarith
  · have hload : G.load S' e = G.load S e - G.weight u := G.load_update_of_mem_of_notMem hu hs'
    have hload_S : G.load S e = G.load S' e + G.weight u := by linarith
    have hx_nn : 0 ≤ G.load S' e := G.load_nonneg hw.weight_nonneg S' e
    simp only [hu, hs', ↓reduceIte, sub_zero]
    change (approxRatio W d)⁻¹ * (G.weight u * G.latency e (G.load S e)) ≤
      approxEdgePotential d a e (G.load S e) - approxEdgePotential d a e (G.load S' e)
    rw [hload_S, hL.latency_eq e (by linarith [hw.weight_nonneg u])]
    exact approxEdgePotential_leave_bound hL.one_le_deg (fun k hk ↦ hL.coeff_nonneg e hk)
      (hw.one_le_weight u) (hw.weight_le u) hx_nn
  · have hload : G.load S' e = G.load S e + G.weight u := G.load_update_of_notMem_of_mem hu hs'
    have hx_nn : 0 ≤ G.load S e := G.load_nonneg hw.weight_nonneg S e
    simp only [hu, hs', ↓reduceIte, mul_zero, zero_sub]
    change -(G.weight u * G.latency e (G.load S' e)) ≤
      approxEdgePotential d a e (G.load S e) - approxEdgePotential d a e (G.load S' e)
    rw [hload, hL.latency_eq e (by linarith [hw.weight_nonneg u])]
    have hjoin := approxEdgePotential_join_bound d (fun k hk ↦ hL.coeff_nonneg e hk)
      (hw.one_le_weight u) hx_nn
    linarith
  · have hload : G.load S' e = G.load S e := G.load_update_of_notMem_of_notMem hu hs'
    simp only [hu, hs', ↓reduceIte, mul_zero, sub_zero]
    change 0 ≤ approxEdgePotential d a e (G.load S e) - approxEdgePotential d a e (G.load S' e)
    rw [hload, sub_self]

/-- The scaled potential `scaledApproxPotential G W d a = ρ(W, d) * approxPotential G d a` is a
$\rho(W, d)$-approximate cost potential on `G.strategies`. -/
theorem isApproxCostPotentialOn_scaledApproxPotential [Fintype ι] [DecidableEq ι] [Fintype E]
    {G : WeightedCongestionGame ι E} {W A : ℝ} {d : ℕ} {a : E → ℕ → ℝ}
    (hw : WeightCondition G W) (hL : LatencyCondition G d a A) :
    IsApproxCostPotentialOn G.strategies G.playerCost (approxRatio W d)
      (scaledApproxPotential G W d a) := by
  rw [isApproxCostPotentialOn_iff]
  intro S _ u s' _
  have hρ_pos : 0 < approxRatio W d := approxRatio_pos (zero_lt_one.trans_le hw.one_le_upper) d
  have hinv := inv_approxRatio_mul_playerCost_sub_le_approxPotential_sub hw hL S u s'
  have hmul := mul_le_mul_of_nonneg_left hinv hρ_pos.le
  rw [scaledApproxPotential_apply, scaledApproxPotential_apply, ← mul_sub]
  have hlhs : approxRatio W d *
      ((approxRatio W d)⁻¹ * G.playerCost u S - G.playerCost u (Function.update S u s')) =
      G.playerCost u S - approxRatio W d * G.playerCost u (Function.update S u s') := by
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hρ_pos.ne', one_mul]
  linarith

/-- For every $\rho' \ge \rho(W, d)$ (in particular every $\rho' \in [\rho(W, d), d + 1]$),
$\rho' \cdot \Phi$ is a $\rho'$-approximate cost potential and `G` admits a $\rho'$-approximate
pure Nash equilibrium on `G.strategies`. -/
theorem exists_approxNashEquilibriumOn_of_ge_approxRatio [Fintype ι] [DecidableEq ι] [Fintype E]
    {G : WeightedCongestionGame ι E} (hS : NonemptyStrategies G) {W A ρ' : ℝ} {d : ℕ}
    {a : E → ℕ → ℝ} (hw : WeightCondition G W) (hL : LatencyCondition G d a A)
    (hρ' : approxRatio W d ≤ ρ') :
    IsApproxCostPotentialOn G.strategies G.playerCost ρ'
        (fun S ↦ ρ' * approxPotential G d a S) ∧
      ∃ S, IsApproxCostNashEquilibriumOn G.strategies G.playerCost ρ' S := by
  have hρ_pos : 0 < approxRatio W d := approxRatio_pos (zero_lt_one.trans_le hw.one_le_upper) d
  have hρ'_pos : 0 < ρ' := hρ_pos.trans_le hρ'
  have hpot : IsApproxCostPotentialOn G.strategies G.playerCost ρ'
      (fun S ↦ ρ' * approxPotential G d a S) := by
    rw [isApproxCostPotentialOn_iff]
    intro S _ u s' _
    have hinv_le : ρ'⁻¹ ≤ (approxRatio W d)⁻¹ := inv_anti₀ hρ_pos hρ'
    have hc_nn : 0 ≤ G.playerCost u S := G.playerCost_nonneg hw.weight_nonneg hL.latency_nonneg u S
    have hstep1 : ρ'⁻¹ * G.playerCost u S - G.playerCost u (Function.update S u s') ≤
        (approxRatio W d)⁻¹ * G.playerCost u S - G.playerCost u (Function.update S u s') := by
      linarith [mul_le_mul_of_nonneg_right hinv_le hc_nn]
    have hstep2 := hstep1.trans
      (inv_approxRatio_mul_playerCost_sub_le_approxPotential_sub hw hL S u s')
    have hmul := mul_le_mul_of_nonneg_left hstep2 hρ'_pos.le
    have hlhs : ρ' * (ρ'⁻¹ * G.playerCost u S - G.playerCost u (Function.update S u s')) =
        G.playerCost u S - ρ' * G.playerCost u (Function.update S u s') := by
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hρ'_pos.ne', one_mul]
    linarith
  obtain ⟨S, hSeq, -⟩ :=
    exists_isApproxCostNashEquilibriumOn_of_isApproxCostPotentialOn_finite
      (profiles_finite G) hS.profiles_nonempty hpot
  exact ⟨hpot, S, hSeq⟩

/-- Upper bound $\Phi(S) \le C(S) = \sum_{u \in \iota} c_u(S)$ on the unscaled approximate
potential function for every profile `S`. -/
theorem approxPotential_le_socialCost [Fintype ι] [Fintype E] {G : WeightedCongestionGame ι E}
    {W A : ℝ} {d : ℕ} {a : E → ℕ → ℝ} (hw : WeightCondition G W) (hL : LatencyCondition G d a A)
    (S : ι → Finset E) :
    approxPotential G d a S ≤ G.socialCost S := by
  rw [approxPotential_apply, G.socialCost_eq_sum_load_mul_latency]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  by_cases hempty : G.users S e = ∅
  · have h0 : G.load S e = 0 := G.load_eq_zero_of_users_empty hempty
    rw [h0, zero_mul, approxEdgePotential_apply, mul_zero, zero_add]
    refine Finset.sum_nonpos fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [zero_pow (by omega), zero_pow (by omega)]
    simp
  · obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    have heu : e ∈ S u := WeightedCongestionGame.mem_users.mp hu
    have hx_ge : 1 ≤ G.load S e :=
      (hw.one_le_weight u).trans (G.weight_le_load_of_mem hw.weight_nonneg heu)
    have hx_nn : 0 ≤ G.load S e := zero_le_one.trans hx_ge
    rw [approxEdgePotential_apply, hL.latency_eq e hx_nn, range_succ_eq_insert_zero_Icc d,
      Finset.sum_insert (by simp), pow_zero, mul_one, mul_add]
    have h0 : a e 0 * G.load S e = G.load S e * a e 0 := mul_comm _ _
    have hsum :
        (∑ k ∈ Finset.Icc 1 d,
          a e k * (G.load S e ^ (k + 1) / ((k : ℝ) + 1) + G.load S e ^ k / 2)) ≤
        G.load S e * ∑ k ∈ Finset.Icc 1 d, a e k * G.load S e ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_mem := Finset.mem_Icc.mp hk
      have hk1_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_mem.1
      have hak : 0 ≤ a e k :=
        hL.coeff_nonneg e (Finset.mem_range.mpr (Nat.lt_succ_of_le hk_mem.2))
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hpow_le : G.load S e ^ k ≤ G.load S e ^ (k + 1) :=
        pow_le_pow_right₀ hx_ge (Nat.le_succ k)
      have hhalf : G.load S e ^ k / 2 ≤ ((k : ℝ) * G.load S e ^ (k + 1)) / ((k : ℝ) + 1) := by
        rw [div_le_div_iff₀ zero_lt_two hk_pos]
        have h1 : G.load S e ^ k * ((k : ℝ) + 1) ≤ G.load S e ^ k * (2 * (k : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hx_nn k)
        have h2 : G.load S e ^ k * (2 * (k : ℝ)) ≤ G.load S e ^ (k + 1) * (2 * (k : ℝ)) :=
          mul_le_mul_of_nonneg_right hpow_le (by positivity)
        linarith
      have hterm :
          G.load S e ^ (k + 1) / ((k : ℝ) + 1) + G.load S e ^ k / 2 ≤ G.load S e ^ (k + 1) := by
        have hcomb : G.load S e ^ (k + 1) / ((k : ℝ) + 1) +
            ((k : ℝ) * G.load S e ^ (k + 1)) / ((k : ℝ) + 1) = G.load S e ^ (k + 1) := by
          rw [← add_div]
          have hnum : G.load S e ^ (k + 1) + (k : ℝ) * G.load S e ^ (k + 1) =
              ((k : ℝ) + 1) * G.load S e ^ (k + 1) := by ring
          rw [hnum, mul_div_cancel_left₀ _ hk_pos.ne']
        linarith
      calc
        a e k * (G.load S e ^ (k + 1) / ((k : ℝ) + 1) + G.load S e ^ k / 2)
            ≤ a e k * G.load S e ^ (k + 1) := mul_le_mul_of_nonneg_left hterm hak
        _ = G.load S e * (a e k * G.load S e ^ k) := by rw [pow_succ']; ring
    linarith

/-- Sharp lower bound $a_{\min}^+ \le \tilde{\Phi}(S) = \rho(W, d) \cdot \Phi(S)$ on any feasible
profile `S`. -/
theorem minPosCoeff_le_scaledApproxPotential [Fintype ι] [Nonempty ι] [Fintype E]
    {G : WeightedCongestionGame ι E} (hS : NonemptyStrategies G) {W A : ℝ} {d : ℕ}
    {a : E → ℕ → ℝ} (hw : WeightCondition G W) (hL : LatencyCondition G d a A)
    {S : ι → Finset E} (hmem : S ∈ Set.pi Set.univ G.strategies) :
    minPosCoeff d a ≤ scaledApproxPotential G W d a S := by
  obtain ⟨u₀⟩ := ‹Nonempty ι›
  obtain ⟨e₀, he₀⟩ := hS.strategy_nonempty (hmem u₀ trivial)
  obtain ⟨k₀, hk₀, hpos₀⟩ := hL.exists_pos_coeff e₀
  have hload_ge : 1 ≤ G.load S e₀ :=
    (hw.one_le_weight u₀).trans (G.weight_le_load_of_mem hw.weight_nonneg he₀)
  have hW_pos : 0 < W := zero_lt_one.trans_le hw.one_le_upper
  have hρ_bounds := approxRatio_bounds hw.one_le_upper hL.one_le_deg
  have hρ_pos : 0 < approxRatio W d := approxRatio_pos hW_pos d
  have hedge_nn : ∀ e : E, 0 ≤ approxEdgePotential d a e (G.load S e) := by
    intro e
    have hx : 0 ≤ G.load S e := G.load_nonneg hw.weight_nonneg S e
    rw [approxEdgePotential_apply]
    refine add_nonneg
      (mul_nonneg (hL.coeff_nonneg e (Finset.mem_range.mpr (Nat.zero_lt_succ d))) hx)
      (Finset.sum_nonneg fun k hk ↦ ?_)
    have hkd : k ≤ d := (Finset.mem_Icc.mp hk).2
    exact mul_nonneg (hL.coeff_nonneg e (Finset.mem_range.mpr (Nat.lt_succ_of_le hkd)))
      (by positivity)
  have hedge_le_pot : approxEdgePotential d a e₀ (G.load S e₀) ≤ approxPotential G d a S := by
    rw [approxPotential_apply]
    exact Finset.single_le_sum (fun e _ ↦ hedge_nn e) (Finset.mem_univ e₀)
  have hmin_le : minPosCoeff d a ≤ a e₀ k₀ := minPosCoeff_le_of_pos d a hk₀ hpos₀
  rw [scaledApproxPotential_apply]
  rcases Nat.eq_zero_or_pos k₀ with rfl | hk₀_pos
  · have ha0_le : a e₀ 0 ≤ approxEdgePotential d a e₀ (G.load S e₀) := by
      rw [approxEdgePotential_apply]
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 d, a e₀ k *
          (G.load S e₀ ^ (k + 1) / ((k : ℝ) + 1) + G.load S e₀ ^ k / 2) := by
        refine Finset.sum_nonneg fun k hk ↦ ?_
        have hkd : k ≤ d := (Finset.mem_Icc.mp hk).2
        exact mul_nonneg (hL.coeff_nonneg e₀ (Finset.mem_range.mpr (Nat.lt_succ_of_le hkd)))
          (by have := zero_le_one.trans hload_ge; positivity)
      nlinarith
    have h1 : a e₀ 0 ≤ approxRatio W d * approxEdgePotential d a e₀ (G.load S e₀) := by
      calc
        a e₀ 0 = 1 * a e₀ 0 := (one_mul _).symm
        _ ≤ approxRatio W d * approxEdgePotential d a e₀ (G.load S e₀) :=
            mul_le_mul hρ_bounds.1 ha0_le hpos₀.le hρ_pos.le
    have h2 : approxRatio W d * approxEdgePotential d a e₀ (G.load S e₀) ≤
        approxRatio W d * approxPotential G d a S :=
      mul_le_mul_of_nonneg_left hedge_le_pot hρ_pos.le
    linarith
  · have hk₀_Icc : k₀ ∈ Finset.Icc 1 d :=
      Finset.mem_Icc.mpr ⟨hk₀_pos, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₀)⟩
    have hkd : k₀ ≤ d := (Finset.mem_Icc.mp hk₀_Icc).2
    have hinv_le : (approxRatio W d)⁻¹ ≤
        G.load S e₀ ^ (k₀ + 1) / ((k₀ : ℝ) + 1) + G.load S e₀ ^ k₀ / 2 := by
      rw [inv_approxRatio hW_pos d]
      have hpow1 : 1 ≤ G.load S e₀ ^ (k₀ + 1) := one_le_pow₀ hload_ge
      have hpow2 : 1 ≤ G.load S e₀ ^ k₀ := one_le_pow₀ hload_ge
      have hd1 : (k₀ : ℝ) + 1 ≤ (d : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hkd 1
      have hdiv1 : 1 / ((d : ℝ) + 1) ≤ G.load S e₀ ^ (k₀ + 1) / ((k₀ : ℝ) + 1) := by
        calc
          1 / ((d : ℝ) + 1) ≤ 1 / ((k₀ : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) hd1
          _ ≤ G.load S e₀ ^ (k₀ + 1) / ((k₀ : ℝ) + 1) :=
            div_le_div_of_nonneg_right hpow1 (by positivity)
      have hdiv2 : 1 / (2 * W) ≤ G.load S e₀ ^ k₀ / 2 := by
        have hW2 : 1 / (2 * W) ≤ 1 / 2 :=
          one_div_le_one_div_of_le zero_lt_two (by linarith [hw.one_le_upper])
        exact hW2.trans (div_le_div_of_nonneg_right hpow2 zero_le_two)
      linarith
    have hterm_le : a e₀ k₀ * (approxRatio W d)⁻¹ ≤ approxEdgePotential d a e₀ (G.load S e₀) := by
      have hsingle :
          a e₀ k₀ * (G.load S e₀ ^ (k₀ + 1) / ((k₀ : ℝ) + 1) + G.load S e₀ ^ k₀ / 2) ≤
          approxEdgePotential d a e₀ (G.load S e₀) := by
        rw [approxEdgePotential_apply]
        have ha0_nn : 0 ≤ a e₀ 0 * G.load S e₀ :=
          mul_nonneg (hL.coeff_nonneg e₀ (Finset.mem_range.mpr (Nat.zero_lt_succ d)))
            (zero_le_one.trans hload_ge)
        have hsum_ge := Finset.single_le_sum
          (f := fun k ↦ a e₀ k * (G.load S e₀ ^ (k + 1) / ((k : ℝ) + 1) + G.load S e₀ ^ k / 2))
          (fun k hk ↦ mul_nonneg
            (hL.coeff_nonneg e₀
              (Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)))
            (by have := zero_le_one.trans hload_ge; positivity))
          hk₀_Icc
        linarith
      exact (mul_le_mul_of_nonneg_left hinv_le hpos₀.le).trans hsingle
    have h1 : a e₀ k₀ ≤ approxRatio W d * approxEdgePotential d a e₀ (G.load S e₀) := by
      have hmul := mul_le_mul_of_nonneg_left hterm_le hρ_pos.le
      have hlhs : approxRatio W d * (a e₀ k₀ * (approxRatio W d)⁻¹) = a e₀ k₀ := by
        rw [mul_left_comm, mul_inv_cancel₀ hρ_pos.ne', mul_one]
      linarith
    have h2 : approxRatio W d * approxEdgePotential d a e₀ (G.load S e₀) ≤
        approxRatio W d * approxPotential G d a S :=
      mul_le_mul_of_nonneg_left hedge_le_pot hρ_pos.le
    linarith

/-- Lower bound `minPosCoeff d a / approxRatio W d ≤ approxPotential G d a S` on any feasible
profile `S`. -/
theorem div_approxRatio_le_approxPotential [Fintype ι] [Nonempty ι] [Fintype E]
    {G : WeightedCongestionGame ι E} (hS : NonemptyStrategies G) {W A : ℝ} {d : ℕ}
    {a : E → ℕ → ℝ} (hw : WeightCondition G W) (hL : LatencyCondition G d a A)
    {S : ι → Finset E} (hmem : S ∈ Set.pi Set.univ G.strategies) :
    minPosCoeff d a / approxRatio W d ≤ approxPotential G d a S := by
  have hρ_pos : 0 < approxRatio W d := approxRatio_pos (zero_lt_one.trans_le hw.one_le_upper) d
  rw [div_le_iff₀ hρ_pos, mul_comm, ← scaledApproxPotential_apply]
  exact minPosCoeff_le_scaledApproxPotential hS hw hL hmem

/-- Lower bound `minPosCoeff d a / approxRatio W d ≤ minApproxPotential G d a` over feasible
profiles. -/
theorem div_approxRatio_le_minApproxPotential [Fintype ι] [Nonempty ι] [Fintype E]
    {G : WeightedCongestionGame ι E} (hS : NonemptyStrategies G) {W A : ℝ} {d : ℕ}
    {a : E → ℕ → ℝ} (hw : WeightCondition G W) (hL : LatencyCondition G d a A) :
    minPosCoeff d a / approxRatio W d ≤ minApproxPotential G d a := by
  obtain ⟨S, hmem, heq⟩ := exists_eq_minApproxPotential hS d a
  exact heq ▸ div_approxRatio_le_approxPotential hS hw hL hmem

/-- Parametric upper bound
$N \cdot c_{\max} \le N^{d+1} W^{d+1} E (d+1) a_{\max}$ on original player costs. -/
theorem card_mul_maxPlayerCost_le_param_bound [Fintype ι] [Nonempty ι] [Fintype E] [Nonempty E]
    {G : WeightedCongestionGame ι E} (hS : NonemptyStrategies G) {W A : ℝ} {d : ℕ}
    {a : E → ℕ → ℝ} (hw : WeightCondition G W) (hL : LatencyCondition G d a A) :
    (Fintype.card ι : ℝ) * maxPlayerCost G ≤
      (Fintype.card ι : ℝ) ^ (d + 1) * W ^ (d + 1) * (Fintype.card E : ℝ) *
        ((d : ℝ) + 1) * maxCoeff d a := by
  have hNW_ge : 1 ≤ (Fintype.card ι : ℝ) * W := by
    have hN_ge : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
    nlinarith [hw.one_le_upper]
  have hmax_le : maxPlayerCost G ≤
      (Fintype.card ι : ℝ) ^ d * W ^ (d + 1) * (Fintype.card E : ℝ) *
        ((d : ℝ) + 1) * maxCoeff d a := by
    obtain ⟨S₀, hS₀⟩ := hS.profiles_nonempty
    obtain ⟨u₀⟩ := ‹Nonempty ι›
    rw [maxPlayerCost_def]
    refine csSup_le ⟨G.playerCost u₀ S₀, S₀, hS₀, u₀, rfl⟩ ?_
    rintro x ⟨S, hmem, u, rfl⟩
    have hload_le : ∀ e : E, G.load S e ≤ (Fintype.card ι : ℝ) * W := by
      intro e
      calc
        G.load S e ≤ ∑ v : ι, G.weight v := G.load_le_sum_weight hw.weight_nonneg S e
        _ ≤ ∑ _v : ι, W := Finset.sum_le_sum fun v _ ↦ hw.weight_le v
        _ = (Fintype.card ι : ℝ) * W := by simp
    have hedge_le : ∀ e : E, G.latency e (G.load S e) ≤
        ((d : ℝ) + 1) * ((Fintype.card ι : ℝ) ^ d * W ^ d) * maxCoeff d a := by
      intro e
      rw [hL.latency_eq e (G.load_nonneg hw.weight_nonneg S e)]
      calc
        ∑ k ∈ Finset.range (d + 1), a e k * G.load S e ^ k
            ≤ ∑ _k ∈ Finset.range (d + 1), maxCoeff d a * ((Fintype.card ι : ℝ) * W) ^ d := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
              have hpow1 : G.load S e ^ k ≤ ((Fintype.card ι : ℝ) * W) ^ k :=
                pow_le_pow_left₀ (G.load_nonneg hw.weight_nonneg S e) (hload_le e) k
              have hpow2 : ((Fintype.card ι : ℝ) * W) ^ k ≤ ((Fintype.card ι : ℝ) * W) ^ d :=
                pow_le_pow_right₀ hNW_ge hkd
              exact mul_le_mul (le_maxCoeff d a e hk) (hpow1.trans hpow2)
                (pow_nonneg (G.load_nonneg hw.weight_nonneg S e) k) (maxCoeff_pos hL).le
        _ = ((d : ℝ) + 1) * ((Fintype.card ι : ℝ) ^ d * W ^ d) * maxCoeff d a := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
                mul_pow]
              ring
    have hcard_le : ((S u).card : ℝ) ≤ (Fintype.card E : ℝ) := by
      exact_mod_cast Finset.card_le_univ (S u)
    have hB_nn : 0 ≤ ((d : ℝ) + 1) * ((Fintype.card ι : ℝ) ^ d * W ^ d) * maxCoeff d a := by
      have hW_nn : 0 ≤ W := zero_le_one.trans hw.one_le_upper
      exact mul_nonneg (by positivity) (maxCoeff_pos hL).le
    rw [G.playerCost_apply]
    calc
      G.weight u * ∑ e ∈ S u, G.latency e (G.load S e)
          ≤ W * ∑ _e ∈ S u,
              (((d : ℝ) + 1) * ((Fintype.card ι : ℝ) ^ d * W ^ d) * maxCoeff d a) :=
            mul_le_mul (hw.weight_le u) (Finset.sum_le_sum fun e _ ↦ hedge_le e)
              (Finset.sum_nonneg fun e _ ↦
                hL.latency_nonneg e (G.load_nonneg hw.weight_nonneg S e))
              (zero_le_one.trans hw.one_le_upper)
      _ = W * (((S u).card : ℝ) *
            (((d : ℝ) + 1) * ((Fintype.card ι : ℝ) ^ d * W ^ d) * maxCoeff d a)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ W * ((Fintype.card E : ℝ) *
            (((d : ℝ) + 1) * ((Fintype.card ι : ℝ) ^ d * W ^ d) * maxCoeff d a)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_le hB_nn)
              (zero_le_one.trans hw.one_le_upper)
      _ = (Fintype.card ι : ℝ) ^ d * W ^ (d + 1) * (Fintype.card E : ℝ) *
            ((d : ℝ) + 1) * maxCoeff d a := by
            rw [pow_succ]
            ring
  calc
    (Fintype.card ι : ℝ) * maxPlayerCost G
        ≤ (Fintype.card ι : ℝ) *
            ((Fintype.card ι : ℝ) ^ d * W ^ (d + 1) * (Fintype.card E : ℝ) *
              ((d : ℝ) + 1) * maxCoeff d a) :=
          mul_le_mul_of_nonneg_left hmax_le (Nat.cast_nonneg _)
    _ = (Fintype.card ι : ℝ) ^ (d + 1) * W ^ (d + 1) * (Fintype.card E : ℝ) *
          ((d : ℝ) + 1) * maxCoeff d a := by
          rw [pow_succ']
          ring

end ApproxPotentialResults

end Papers.arxiv_2208_11309

end
