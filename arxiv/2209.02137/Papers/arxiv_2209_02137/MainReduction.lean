module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Kunde, "There is no complete
   numerical invariant for smooth conjugacy of circle diffeomorphisms", arXiv:2209.02137v1,
   https://arxiv.org/abs/2209.02137v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02137.ConjHomeoAndR1

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Section 5 (Part II): Property `(R2)`, Proposition 3.1 (`prop:Main`), and Main Theorem A (`theo:A`)

Formalization of property `(R2)` (`abc_not_holder_conjugate_of_not_eZero`), Proposition 3.1
(`prop_main`), Corollary 3.2 (`cor_3_2`), Theorem 3.3 (`thm_3_3`), and Main Theorem A
(`main_theorem_A`, `no_complete_numerical_invariant_smooth_conjugacy`) of Philipp Kunde's *There is
no complete numerical invariant for smooth conjugacy of circle diffeomorphisms*
(`arXiv:2209.02137`).
-/

public section

namespace Papers.arxiv_2209_02137

open Dynamics Filter Function Set
open scoped ContDiff NNReal Topology

section PropertyR2

private lemma deriv_scaledCyclicLift_le {s q : ℕ} (hs : 1 ≤ s) (hq : 1 ≤ q) {t : ℝ}
    (ht0 : 0 < t) (ht20 : t ≤ 1 / 20) (x₀ : ℝ) :
    deriv (scaledCyclicLift s q t) x₀ ≤ (abcDerivBase : ℝ) * (t⁻¹) ^ 3 := by
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have ht_inv1 : 1 ≤ t⁻¹ := by rw [one_le_inv₀ ht0]; linarith
  have hbase1 : (1 : ℝ) ≤ abcDerivBase :=
    (one_le_hatHDerivConst 1).trans hatHDerivConst_one_le_abcDerivBase
  by_cases hint : ∃ m : ℤ, (q : ℝ) * x₀ = m
  · obtain ⟨m, hm⟩ := hint
    let δ : ℝ := t / ((s : ℝ) * (q : ℝ))
    have hδ : 0 < δ := by positivity
    have hx₀ : x₀ = (m : ℝ) / (q : ℝ) := eq_div_of_mul_eq hq_pos.ne' (by linarith)
    have hev : scaledCyclicLift s q t =ᶠ[𝓝 x₀] id := by
      filter_upwards [Ioo_mem_nhds (by linarith : x₀ - δ < x₀) (by linarith : x₀ < x₀ + δ)]
        with y hy
      rw [hx₀] at hy
      rcases le_or_gt ((m : ℝ) / (q : ℝ)) y with hmy | hmy
      · have hqy_ge : (m : ℝ) ≤ (q : ℝ) * y := (div_le_iff₀' hq_pos).mp hmy
        have hqy_lt : (q : ℝ) * y < (m : ℝ) + t / (s : ℝ) := by
          have h1 := mul_lt_mul_of_pos_left hy.2 hq_pos
          dsimp only [δ] at h1
          have heq : (q : ℝ) * ((m : ℝ) / (q : ℝ) + t / ((s : ℝ) * (q : ℝ))) =
              (m : ℝ) + t / (s : ℝ) := by field_simp [hq_pos.ne', hs_pos.ne']
          rwa [heq] at h1
        have hts_lt1 : t / (s : ℝ) < 1 := by rw [div_lt_one hs_pos]; linarith
        have hfl : ⌊(q : ℝ) * y⌋ = m := Int.floor_eq_iff.mpr ⟨hqy_ge, by linarith⟩
        have hfr_le : (s : ℝ) * Int.fract ((q : ℝ) * y) ≤ t := by
          rw [Int.fract, hfl]
          calc (s : ℝ) * ((q : ℝ) * y - (m : ℝ)) ≤ (s : ℝ) * (t / (s : ℝ)) :=
                mul_le_mul_of_nonneg_left (by linarith) hs_pos.le
            _ = t := mul_div_cancel₀ t hs_pos.ne'
        change scaledCyclicLift s q t y = y
        rw [scaledCyclicLift_def, hatHDelta_eq_zero_of_le ht0 ht20 hfr_le, mul_zero, add_zero]
      · have hqy_lt : (q : ℝ) * y < (m : ℝ) := (lt_div_iff₀' hq_pos).mp hmy
        have hqy_gt : (m : ℝ) - t / (s : ℝ) < (q : ℝ) * y := by
          have h1 := mul_lt_mul_of_pos_left hy.1 hq_pos
          dsimp only [δ] at h1
          have heq : (q : ℝ) * ((m : ℝ) / (q : ℝ) - t / ((s : ℝ) * (q : ℝ))) =
              (m : ℝ) - t / (s : ℝ) := by field_simp [hq_pos.ne', hs_pos.ne']
          rwa [heq] at h1
        have hts_lt1 : t / (s : ℝ) < 1 := by rw [div_lt_one hs_pos]; linarith
        have hfl : ⌊(q : ℝ) * y⌋ = m - 1 := Int.floor_eq_iff.mpr
          ⟨by push_cast; linarith, by push_cast; linarith⟩
        have hfr_ge : 1 - t ≤ (s : ℝ) * Int.fract ((q : ℝ) * y) := by
          rw [Int.fract, hfl]; push_cast
          have hsub : 1 - t / (s : ℝ) < (q : ℝ) * y - ((m : ℝ) - 1) := by linarith
          calc 1 - t ≤ (s : ℝ) - t := by linarith
            _ = (s : ℝ) * (1 - t / (s : ℝ)) := by field_simp [hs_pos.ne']
            _ ≤ (s : ℝ) * ((q : ℝ) * y - ((m : ℝ) - 1)) :=
                mul_le_mul_of_nonneg_left hsub.le hs_pos.le
        change scaledCyclicLift s q t y = y
        rw [scaledCyclicLift_def, hatHDelta_eq_zero_of_ge ht0 ht20 hfr_ge, mul_zero, add_zero]
    rw [Filter.EventuallyEq.deriv_eq hev, deriv_id]
    exact one_le_mul_of_one_le_of_one_le hbase1 (one_le_pow₀ ht_inv1)
  · push Not at hint
    let m : ℤ := ⌊(q : ℝ) * x₀⌋
    have hm_lt : (m : ℝ) < (q : ℝ) * x₀ := lt_of_le_of_ne (Int.floor_le _) (hint m).symm
    have hm_gt : (q : ℝ) * x₀ < (m : ℝ) + 1 := Int.lt_floor_add_one _
    have hev : scaledCyclicLift s q t =ᶠ[𝓝 x₀] fun y ↦
        (m : ℝ) / (q : ℝ) +
          ((s : ℝ) * (q : ℝ))⁻¹ * hatHBase t ((s : ℝ) * (q : ℝ) * y - (s : ℝ) * (m : ℝ)) := by
      filter_upwards [Ioo_mem_nhds ((div_lt_iff₀' hq_pos).mpr hm_lt)
        ((lt_div_iff₀' hq_pos).mpr hm_gt)] with y hy
      have hfl : ⌊(q : ℝ) * y⌋ = m := Int.floor_eq_iff.mpr
        ⟨(div_le_iff₀' hq_pos).mp hy.1.le, (lt_div_iff₀' hq_pos).mp hy.2⟩
      change scaledCyclicLift s q t y = (m : ℝ) / (q : ℝ) +
        ((s : ℝ) * (q : ℝ))⁻¹ * hatHBase t ((s : ℝ) * (q : ℝ) * y - (s : ℝ) * (m : ℝ))
      rw [scaledCyclicLift_def, hatHBase_def, Int.fract, hfl]
      have harg : (s : ℝ) * ((q : ℝ) * y - (m : ℝ)) =
          (s : ℝ) * (q : ℝ) * y - (s : ℝ) * (m : ℝ) := by ring
      rw [harg]; field_simp [hs_pos.ne', hq_pos.ne']; ring
    rw [Filter.EventuallyEq.deriv_eq hev]
    have h1 : HasDerivAt (fun y : ℝ ↦ (s : ℝ) * (q : ℝ) * y - (s : ℝ) * (m : ℝ))
        ((s : ℝ) * (q : ℝ)) x₀ := by
      simpa only [mul_one] using
        ((hasDerivAt_id' x₀).const_mul ((s : ℝ) * (q : ℝ))).sub_const ((s : ℝ) * (m : ℝ))
    have h2 : HasDerivAt (fun y : ℝ ↦ (m : ℝ) / (q : ℝ) +
          ((s : ℝ) * (q : ℝ))⁻¹ * hatHBase t ((s : ℝ) * (q : ℝ) * y - (s : ℝ) * (m : ℝ)))
        (0 + ((s : ℝ) * (q : ℝ))⁻¹ *
          (deriv (hatHBase t) ((s : ℝ) * (q : ℝ) * x₀ - (s : ℝ) * (m : ℝ)) *
            ((s : ℝ) * (q : ℝ)))) x₀ :=
      (hasDerivAt_const x₀ _).add
        ((((contDiff_hatHBase t).differentiable
          (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) _).hasDerivAt.comp x₀ h1).const_mul _)
    rw [h2.deriv]
    have hcancel : 0 + ((s : ℝ) * (q : ℝ))⁻¹ *
        (deriv (hatHBase t) ((s : ℝ) * (q : ℝ) * x₀ - (s : ℝ) * (m : ℝ)) *
          ((s : ℝ) * (q : ℝ))) =
        deriv (hatHBase t) ((s : ℝ) * (q : ℝ) * x₀ - (s : ℝ) * (m : ℝ)) := by
      field_simp [hs_pos.ne', hq_pos.ne']; ring
    rw [hcancel, ← iteratedDeriv_one]
    exact (le_abs_self _).trans
      ((abs_iteratedDeriv_hatHBase_le ht0 ht20 le_rfl _).trans
        (mul_le_mul_of_nonneg_right hatHDerivConst_one_le_abcDerivBase (by positivity)))

/-- Two-sided Lipschitz factor `(abcDerivBase : ℝ) * (P.q k : ℝ) ^ (6 * k + 3)` at stage `k`. -/
noncomputable def stageLipFactor (P : AbCScaleDenom) (k : ℕ) : ℝ :=
  (abcDerivBase : ℝ) * (P.q k : ℝ) ^ (6 * k + 3)

/-- `1 ≤ stageLipFactor P k`. -/
theorem one_le_stageLipFactor (P : AbCScaleDenom) (k : ℕ) : 1 ≤ stageLipFactor P k := by
  unfold stageLipFactor
  have hb : (1 : ℝ) ≤ abcDerivBase :=
    (one_le_hatHDerivConst 1).trans hatHDerivConst_one_le_abcDerivBase
  have hq : (1 : ℝ) ≤ P.q k := by exact_mod_cast P.one_le_q k
  exact one_le_mul_of_one_le_of_one_le hb (one_le_pow₀ hq)

private lemma stageOrderIso_biLipschitz (P : AbCScaleDenom) (k : ℕ) (bit : Bool) {u₁ u₂ : ℝ}
    (hu : u₁ ≤ u₂) :
    (stageLipFactor P k)⁻¹ * (u₂ - u₁) ≤
        stageOrderIso P k bit u₂ - stageOrderIso P k bit u₁ ∧
      stageOrderIso P k bit u₂ - stageOrderIso P k bit u₁ ≤
        stageLipFactor P k * (u₂ - u₁) := by
  let ht := stageParamT_pos_and_le_one_twentieth (Nat.succ_pos k) (P.twenty_le_q k)
  let t := stageParamT (k + 1) (P.q k)
  have ht_pos : 0 < t := ht.1
  let L := stageLipFactor P k
  have hL1 : 1 ≤ L := one_le_stageLipFactor P k
  have hL_pos : 0 < L := zero_lt_one.trans_le hL1
  have ht3_eq : (abcDerivBase : ℝ) * (t⁻¹) ^ 3 = L := by
    dsimp only [t, L, stageLipFactor]
    rw [stageParamT_def, inv_inv, ← pow_mul]
    congr 2; omega
  have ht_inv_le_L : t⁻¹ ≤ L := by
    rw [← ht3_eq]
    have hb1 : (1 : ℝ) ≤ abcDerivBase :=
      (one_le_hatHDerivConst 1).trans hatHDerivConst_one_le_abcDerivBase
    have ht_inv1 : 1 ≤ t⁻¹ := by rw [one_le_inv₀ ht_pos]; linarith [ht.2]
    calc t⁻¹ = 1 * (t⁻¹) ^ 1 := by ring
      _ ≤ (abcDerivBase : ℝ) * (t⁻¹) ^ 3 :=
          mul_le_mul hb1 (pow_le_pow_right₀ ht_inv1 (by omega)) (by positivity) (by positivity)
  have hL_inv_le_t : L⁻¹ ≤ t := by
    have h := inv_anti₀ (inv_pos.mpr ht_pos) ht_inv_le_L
    rwa [inv_inv] at h
  let E := scaledCyclicOrderIso (P.one_le_scale k) (P.one_le_q k) ht.1 ht.2
  have hE_mvt : ∀ x₁ x₂ : ℝ, x₁ ≤ x₂ →
      t * (x₂ - x₁) ≤ E x₂ - E x₁ ∧ E x₂ - E x₁ ≤ L * (x₂ - x₁) := by
    intro x₁ x₂ hx
    rcases eq_or_lt_of_le hx with rfl | hlt
    · simp
    · have hFs := contDiff_scaledCyclicLift (P.one_le_scale k) (P.one_le_q k) ht.1 ht.2
      have hdiff := hFs.differentiable (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)
      obtain ⟨c, -, hc⟩ := exists_deriv_eq_slope (scaledCyclicLift (P.scale k) (P.q k) t) hlt
        hdiff.continuous.continuousOn hdiff.differentiableOn
      have hd_lo : t ≤ deriv (scaledCyclicLift (P.scale k) (P.q k) t) c :=
        deriv_scaledCyclicLift_ge (P.one_le_scale k) (P.one_le_q k) ht.1 ht.2 c
      have hd_hi : deriv (scaledCyclicLift (P.scale k) (P.q k) t) c ≤ L := by
        rw [← ht3_eq]
        exact deriv_scaledCyclicLift_le (P.one_le_scale k) (P.one_le_q k) ht.1 ht.2 c
      rw [hc] at hd_lo hd_hi
      have hpos_dx : 0 < x₂ - x₁ := sub_pos.mpr hlt
      exact ⟨(le_div_iff₀ hpos_dx).mp hd_lo, (div_le_iff₀ hpos_dx).mp hd_hi⟩
  cases bit
  · rw [stageOrderIso_false]
    obtain ⟨h1, h2⟩ := hE_mvt u₁ u₂ hu
    exact ⟨(mul_le_mul_of_nonneg_right hL_inv_le_t (sub_nonneg.mpr hu)).trans h1, h2⟩
  · rw [stageOrderIso_true]
    have hsm := E.symm.monotone hu
    obtain ⟨h1, h2⟩ := hE_mvt (E.symm u₁) (E.symm u₂) hsm
    rw [E.apply_symm_apply, E.apply_symm_apply] at h1 h2
    have hlo : L⁻¹ * (u₂ - u₁) ≤ E.symm u₂ - E.symm u₁ := by
      rw [inv_mul_eq_div, div_le_iff₀' hL_pos]; exact h2
    have hhi : E.symm u₂ - E.symm u₁ ≤ L * (u₂ - u₁) := by
      have hhi' : E.symm u₂ - E.symm u₁ ≤ t⁻¹ * (u₂ - u₁) := by
        rw [inv_mul_eq_div, le_div_iff₀' ht_pos]; exact h1
      exact hhi'.trans (mul_le_mul_of_nonneg_right ht_inv_le_L (sub_nonneg.mpr hu))
    exact ⟨hlo, hhi⟩

private lemma abs_stageOrderIso_sub_self_le (P : AbCScaleDenom) (k : ℕ) (bit : Bool) (u : ℝ) :
    |stageOrderIso P k bit u - u| ≤ 1 / (P.q k : ℝ) := by
  let ht := stageParamT_pos_and_le_one_twentieth (Nat.succ_pos k) (P.twenty_le_q k)
  let E := scaledCyclicOrderIso (P.one_le_scale k) (P.one_le_q k) ht.1 ht.2
  cases bit
  · rw [stageOrderIso_false]
    exact abs_scaledCyclicLift_sub_self_le (P.one_le_scale k) (P.one_le_q k) ht.1 ht.2 u
  · rw [stageOrderIso_true]
    have h := abs_scaledCyclicLift_sub_self_le (P.one_le_scale k) (P.one_le_q k) ht.1 ht.2
      (E.symm u)
    change |E (E.symm u) - E.symm u| ≤ _ at h
    rwa [E.apply_symm_apply, abs_sub_comm] at h

/-- Cumulative real-line order isomorphism $F_{\mathbf{a}, n}$ lifting $H_{\mathbf{a}, n}$. -/
@[expose] noncomputable def cumulOrderIso (P : AbCScaleDenom) (a : ℕ → Bool) : ℕ → (ℝ ≃o ℝ)
  | 0 => OrderIso.refl ℝ
  | n + 1 => (stageOrderIso P n (a n)).trans (cumulOrderIso P a n)

/-- `cumulOrderIso P a 0 = OrderIso.refl ℝ`. -/
@[simp] theorem cumulOrderIso_zero (P : AbCScaleDenom) (a : ℕ → Bool) :
    cumulOrderIso P a 0 = OrderIso.refl ℝ := rfl

/-- `cumulOrderIso P a (n + 1) = (stageOrderIso P n (a n)).trans (cumulOrderIso P a n)`. -/
@[simp] theorem cumulOrderIso_succ (P : AbCScaleDenom) (a : ℕ → Bool) (n : ℕ) :
    cumulOrderIso P a (n + 1) = (stageOrderIso P n (a n)).trans (cumulOrderIso P a n) := rfl

/-- Cumulative Lipschitz product $M_n = \prod_{i < n} L_i \ge 1$. -/
noncomputable def cumulLipFactor (P : AbCScaleDenom) (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, stageLipFactor P i

private lemma one_le_cumulLipFactor (P : AbCScaleDenom) (n : ℕ) : 1 ≤ cumulLipFactor P n := by
  induction n with
  | zero => simp [cumulLipFactor]
  | succ n ih =>
    rw [cumulLipFactor, Finset.prod_range_succ]
    exact one_le_mul_of_one_le_of_one_le ih (one_le_stageLipFactor P n)

private lemma cumulOrderIso_coe (P : AbCScaleDenom) (a : ℕ → Bool) (n : ℕ) (x : ℝ) :
    (cumulOrderIso P a n x : UnitAddCircle) = cumulConjDiff P a n (x : UnitAddCircle) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [cumulOrderIso, OrderIso.trans_apply, cumulConjDiff_succ, SmoothCircleDiff.mul_apply]
    rw [ih, stageOrderIso_coe]

private lemma cumulOrderIso_biLipschitz (P : AbCScaleDenom) (a : ℕ → Bool) (n : ℕ) {u₁ u₂ : ℝ}
    (hu : u₁ ≤ u₂) :
    (cumulLipFactor P n)⁻¹ * (u₂ - u₁) ≤
        cumulOrderIso P a n u₂ - cumulOrderIso P a n u₁ ∧
      cumulOrderIso P a n u₂ - cumulOrderIso P a n u₁ ≤
        cumulLipFactor P n * (u₂ - u₁) := by
  induction n generalizing u₁ u₂ with
  | zero =>
    simp [cumulOrderIso, cumulLipFactor]
  | succ n ih =>
    simp only [cumulOrderIso, OrderIso.trans_apply, cumulLipFactor, Finset.prod_range_succ]
    obtain ⟨hs_lo, hs_hi⟩ := stageOrderIso_biLipschitz P n (a n) hu
    obtain ⟨hc_lo, hc_hi⟩ := ih ((stageOrderIso P n (a n)).monotone hu)
    have hM_nn : 0 ≤ cumulLipFactor P n := zero_le_one.trans (one_le_cumulLipFactor P n)
    have hMinv_nn : 0 ≤ (cumulLipFactor P n)⁻¹ := inv_nonneg.mpr hM_nn
    refine ⟨?_, ?_⟩
    · calc (cumulLipFactor P n * stageLipFactor P n)⁻¹ * (u₂ - u₁)
          = (cumulLipFactor P n)⁻¹ * ((stageLipFactor P n)⁻¹ * (u₂ - u₁)) := by
            rw [mul_inv]; ring
        _ ≤ (cumulLipFactor P n)⁻¹ *
              (stageOrderIso P n (a n) u₂ - stageOrderIso P n (a n) u₁) :=
            mul_le_mul_of_nonneg_left hs_lo hMinv_nn
        _ ≤ cumulOrderIso P a n (stageOrderIso P n (a n) u₂) -
              cumulOrderIso P a n (stageOrderIso P n (a n) u₁) := hc_lo
    · calc cumulOrderIso P a n (stageOrderIso P n (a n) u₂) -
              cumulOrderIso P a n (stageOrderIso P n (a n) u₁)
          ≤ cumulLipFactor P n *
              (stageOrderIso P n (a n) u₂ - stageOrderIso P n (a n) u₁) := hc_hi
        _ ≤ cumulLipFactor P n * (stageLipFactor P n * (u₂ - u₁)) :=
            mul_le_mul_of_nonneg_left hs_hi hM_nn
        _ = (cumulLipFactor P n * stageLipFactor P n) * (u₂ - u₁) := (mul_assoc _ _ _).symm

private lemma dist_cumulOrderIso_succ_le (P : AbCScaleDenom) (a : ℕ → Bool) (j : ℕ) (u : ℝ) :
    dist (cumulOrderIso P a j u) (cumulOrderIso P a (j + 1) u) ≤
      cumulLipFactor P j / (P.q j : ℝ) := by
  rw [Real.dist_eq, abs_sub_comm]
  simp only [cumulOrderIso, OrderIso.trans_apply]
  let v := stageOrderIso P j (a j) u
  have hv : |v - u| ≤ 1 / (P.q j : ℝ) := abs_stageOrderIso_sub_self_le P j (a j) u
  have hM_nn : 0 ≤ cumulLipFactor P j := zero_le_one.trans (one_le_cumulLipFactor P j)
  rcases le_total u v with huv | hvu
  · have hsub_nn : 0 ≤ cumulOrderIso P a j v - cumulOrderIso P a j u :=
      sub_nonneg.mpr ((cumulOrderIso P a j).monotone huv)
    rw [abs_of_nonneg hsub_nn]
    have hhi := (cumulOrderIso_biLipschitz P a j huv).2
    rw [abs_of_nonneg (sub_nonneg.mpr huv)] at hv
    calc cumulOrderIso P a j v - cumulOrderIso P a j u
        ≤ cumulLipFactor P j * (v - u) := hhi
      _ ≤ cumulLipFactor P j * (1 / (P.q j : ℝ)) := mul_le_mul_of_nonneg_left hv hM_nn
      _ = cumulLipFactor P j / (P.q j : ℝ) := mul_one_div _ _
  · have hsub_np : cumulOrderIso P a j v - cumulOrderIso P a j u ≤ 0 :=
      sub_nonpos.mpr ((cumulOrderIso P a j).monotone hvu)
    rw [abs_of_nonpos hsub_np, neg_sub]
    have hhi := (cumulOrderIso_biLipschitz P a j hvu).2
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hvu)] at hv
    calc cumulOrderIso P a j u - cumulOrderIso P a j v
        ≤ cumulLipFactor P j * (u - v) := hhi
      _ ≤ cumulLipFactor P j * (1 / (P.q j : ℝ)) := mul_le_mul_of_nonneg_left hv hM_nn
      _ = cumulLipFactor P j / (P.q j : ℝ) := mul_one_div _ _

private lemma cumulLipFactor_eq_pow_mul_prod (P : AbCScaleDenom) (n : ℕ) :
    cumulLipFactor P n =
      (abcDerivBase : ℝ) ^ n * ∏ i ∈ Finset.range n, (P.q i : ℝ) ^ (6 * i + 3) := by
  unfold cumulLipFactor stageLipFactor
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]

private lemma cumulLipFactor_div_q_succ_le (P : AbCScaleDenom) (k m : ℕ) :
    cumulLipFactor P (m + (k + 1)) / (P.q (m + (k + 1)) : ℝ) ≤
      (1 / 128 : ℝ) * (1 / 2 : ℝ) ^ m /
        (cumulLipFactor P k * (P.scale k : ℝ) * (P.q k : ℝ) ^ (2 * k + 2)) := by
  let n : ℕ := m + k
  have hidx : m + (k + 1) = n + 1 := by omega
  rw [hidx]
  have hq_pos : (0 : ℝ) < P.q (n + 1) := by exact_mod_cast P.one_le_q (n + 1)
  have hW_pos : 0 < cumulLipFactor P k * (P.scale k : ℝ) * (P.q k : ℝ) ^ (2 * k + 2) := by
    have := one_le_cumulLipFactor P k
    have : (0 : ℝ) < P.scale k := by exact_mod_cast P.one_le_scale k
    have : (0 : ℝ) < P.q k := by exact_mod_cast P.one_le_q k
    positivity
  rw [div_le_div_iff₀ hq_pos hW_pos]
  have h2_pos : (0 : ℝ) < 128 * (2 : ℝ) ^ m := by positivity
  rw [show (1 / 128 : ℝ) * (1 / 2 : ℝ) ^ m * (P.q (n + 1) : ℝ) =
      (P.q (n + 1) : ℝ) / (128 * (2 : ℝ) ^ m) by
    rw [one_div, one_div, inv_pow, ← mul_inv, inv_mul_eq_div]]
  rw [le_div_iff₀ h2_pos]
  have hqg : (64 : ℝ) * (2 : ℝ) ^ (n + 3) * (abcDerivBase : ℝ) ^ (2 * (n + 1)) *
      (∏ i ∈ Finset.range (n + 1), (P.q i : ℝ) ^ (16 * (i + 1))) ≤ P.q (n + 1) := by
    exact_mod_cast P.q_growth n
  refine le_trans ?_ hqg
  have hs_le : (P.scale k : ℝ) ≤ (2 : ℝ) ^ (k + 2) := by exact_mod_cast P.scale_le_two_pow k
  have hb1 : (1 : ℝ) ≤ abcDerivBase :=
    (one_le_hatHDerivConst 1).trans hatHDerivConst_one_le_abcDerivBase
  have hb_pow : (abcDerivBase : ℝ) ^ (n + 1) * (abcDerivBase : ℝ) ^ k ≤
      (abcDerivBase : ℝ) ^ (2 * (n + 1)) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hb1 (by omega)
  have hprod_k : ∏ i ∈ Finset.range k, (P.q i : ℝ) ^ (6 * i + 3) ≤
      ∏ i ∈ Finset.range (n + 1), (P.q i : ℝ) ^ (6 * i + 3) := by
    have hnat : ∏ i ∈ Finset.range k, (P.q i) ^ (6 * i + 3) ≤
        ∏ i ∈ Finset.range (n + 1), (P.q i) ^ (6 * i + 3) :=
      Finset.prod_le_prod_of_subset_of_one_le (Finset.range_mono (by omega))
        fun i _ _ ↦ Nat.one_le_pow _ _ (P.one_le_q i)
    simpa only [Nat.cast_prod, Nat.cast_pow] using (Nat.cast_le (α := ℝ)).mpr hnat
  have hqk_prod : (P.q k : ℝ) ^ (2 * k + 2) ≤
      ∏ i ∈ Finset.range (n + 1), (P.q i : ℝ) ^ (2 * i + 2) := by
    have hnat : (P.q k) ^ (2 * k + 2) ≤
        ∏ i ∈ Finset.range (n + 1), (P.q i) ^ (2 * i + 2) :=
      Finset.single_le_prod (f := fun i ↦ (P.q i) ^ (2 * i + 2))
        (fun i _ ↦ Nat.one_le_pow _ _ (P.one_le_q i)) (Finset.mem_range.mpr (by omega))
    simpa only [Nat.cast_prod, Nat.cast_pow] using (Nat.cast_le (α := ℝ)).mpr hnat
  have hprod_comb : (∏ i ∈ Finset.range (n + 1), (P.q i : ℝ) ^ (6 * i + 3)) *
        (∏ i ∈ Finset.range k, (P.q i : ℝ) ^ (6 * i + 3)) *
        (P.q k : ℝ) ^ (2 * k + 2) ≤
      ∏ i ∈ Finset.range (n + 1), (P.q i : ℝ) ^ (16 * (i + 1)) := by
    calc (∏ i ∈ Finset.range (n + 1), (P.q i : ℝ) ^ (6 * i + 3)) *
            (∏ i ∈ Finset.range k, (P.q i : ℝ) ^ (6 * i + 3)) *
            (P.q k : ℝ) ^ (2 * k + 2)
        ≤ (∏ i ∈ Finset.range (n + 1), (P.q i : ℝ) ^ (6 * i + 3)) *
            (∏ i ∈ Finset.range (n + 1), (P.q i : ℝ) ^ (6 * i + 3)) *
            (∏ i ∈ Finset.range (n + 1), (P.q i : ℝ) ^ (2 * i + 2)) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left hprod_k
              (Finset.prod_nonneg fun _ _ ↦ by positivity))
            hqk_prod (by positivity) (by positivity)
      _ = ∏ i ∈ Finset.range (n + 1),
            ((P.q i : ℝ) ^ (6 * i + 3) * (P.q i : ℝ) ^ (6 * i + 3) *
              (P.q i : ℝ) ^ (2 * i + 2)) := by
          rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      _ ≤ ∏ i ∈ Finset.range (n + 1), (P.q i : ℝ) ^ (16 * (i + 1)) := by
          have hnat : ∏ i ∈ Finset.range (n + 1),
                ((P.q i) ^ (6 * i + 3) * (P.q i) ^ (6 * i + 3) * (P.q i) ^ (2 * i + 2)) ≤
              ∏ i ∈ Finset.range (n + 1), (P.q i) ^ (16 * (i + 1)) :=
            Finset.prod_le_prod fun i _ ↦ by
              rw [← pow_add, ← pow_add]
              exact Nat.pow_le_pow_right (P.one_le_q i) (by omega)
          simpa only [Nat.cast_prod, Nat.cast_mul, Nat.cast_pow] using
            (Nat.cast_le (α := ℝ)).mpr hnat
  have h2_comb : (128 : ℝ) * (2 : ℝ) ^ m * (P.scale k : ℝ) ≤ (64 : ℝ) * (2 : ℝ) ^ (n + 3) := by
    calc (128 : ℝ) * (2 : ℝ) ^ m * (P.scale k : ℝ)
        ≤ (128 : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (k + 2) :=
          mul_le_mul_of_nonneg_left hs_le (by positivity)
      _ = (64 : ℝ) * (2 : ℝ) ^ (n + 3) := by
          dsimp only [n]
          have h128 : (128 : ℝ) = (64 : ℝ) * (2 : ℝ) ^ 1 := by norm_num
          rw [h128, mul_assoc, mul_assoc, ← pow_add, ← pow_add]
          congr 2; omega
  rw [cumulLipFactor_eq_pow_mul_prod P (n + 1), cumulLipFactor_eq_pow_mul_prod P k]
  calc (((abcDerivBase : ℝ) ^ (n + 1) * ∏ i ∈ Finset.range (n + 1), (P.q i : ℝ) ^ (6 * i + 3)) *
          (((abcDerivBase : ℝ) ^ k * ∏ i ∈ Finset.range k, (P.q i : ℝ) ^ (6 * i + 3)) *
            (P.scale k : ℝ) * (P.q k : ℝ) ^ (2 * k + 2))) * (128 * (2 : ℝ) ^ m)
      = ((128 : ℝ) * (2 : ℝ) ^ m * (P.scale k : ℝ)) *
          ((abcDerivBase : ℝ) ^ (n + 1) * (abcDerivBase : ℝ) ^ k) *
          ((∏ i ∈ Finset.range (n + 1), (P.q i : ℝ) ^ (6 * i + 3)) *
            (∏ i ∈ Finset.range k, (P.q i : ℝ) ^ (6 * i + 3)) *
            (P.q k : ℝ) ^ (2 * k + 2)) := by ring
    _ ≤ (64 : ℝ) * (2 : ℝ) ^ (n + 3) * (abcDerivBase : ℝ) ^ (2 * (n + 1)) *
          (∏ i ∈ Finset.range (n + 1), (P.q i : ℝ) ^ (16 * (i + 1))) :=
        mul_le_mul (mul_le_mul h2_comb hb_pow (by positivity) (by positivity))
          hprod_comb (by positivity) (by positivity)

private lemma summable_cumulLipFactor_div_q (P : AbCScaleDenom) :
    Summable (fun j : ℕ ↦ cumulLipFactor P j / (P.q j : ℝ)) := by
  rw [← summable_nat_add_iff 1]
  have hmaj : Summable (fun m : ℕ ↦ (1 / 128 : ℝ) * (1 / 2 : ℝ) ^ m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine Summable.of_nonneg_of_le
    (fun m ↦ div_nonneg (zero_le_one.trans (one_le_cumulLipFactor P _)) (by positivity))
    (fun m ↦ ?_) hmaj
  refine (cumulLipFactor_div_q_succ_le P 0 m).trans ?_
  have hden1 : 1 ≤ cumulLipFactor P 0 * (P.scale 0 : ℝ) * (P.q 0 : ℝ) ^ (2 * 0 + 2) :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_cumulLipFactor P 0)
        (by exact_mod_cast P.one_le_scale 0))
      (one_le_pow₀ (by exact_mod_cast P.one_le_q 0))
  exact div_le_self (by positivity) hden1

/-- Canonical real lift $F_{\mathbf{a}}(u) = \lim_{n \to \infty} F_{\mathbf{a}, n}(u)$ of
$H_{\mathbf{a}}$. -/
noncomputable def limitConjLift (P : AbCScaleDenom) (a : ℕ → Bool) (u : ℝ) : ℝ :=
  limUnder atTop (fun n ↦ cumulOrderIso P a n u)

/-- Pointwise convergence of `cumulOrderIso P a n u` to `limitConjLift P a u`. -/
theorem tendsto_cumulOrderIso (P : AbCScaleDenom) (a : ℕ → Bool) (u : ℝ) :
    Tendsto (fun n ↦ cumulOrderIso P a n u) atTop (𝓝 (limitConjLift P a u)) :=
  (cauchySeq_of_dist_le_of_summable _ (fun j ↦ dist_cumulOrderIso_succ_le P a j u)
    (summable_cumulLipFactor_div_q P)).tendsto_limUnder

private lemma abs_limitConjLift_sub_cumulOrderIso_succ_le (P : AbCScaleDenom) (a : ℕ → Bool)
    (k : ℕ) (u : ℝ) :
    |limitConjLift P a u - cumulOrderIso P a (k + 1) u| ≤
      1 / (64 * cumulLipFactor P k * (P.scale k : ℝ) * (P.q k : ℝ) ^ (2 * k + 2)) := by
  rw [abs_sub_comm, ← Real.dist_eq]
  have hsum := summable_cumulLipFactor_div_q P
  have h1 := dist_le_tsum_of_dist_le_of_tendsto _
    (fun j ↦ dist_cumulOrderIso_succ_le P a j u) hsum (tendsto_cumulOrderIso P a u) (k + 1)
  have hgeom : Summable (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  let W := cumulLipFactor P k * (P.scale k : ℝ) * (P.q k : ℝ) ^ (2 * k + 2)
  have hW_pos : 0 < W := by
    dsimp only [W]
    have := one_le_cumulLipFactor P k
    have : (0 : ℝ) < P.scale k := by exact_mod_cast P.one_le_scale k
    have : (0 : ℝ) < P.q k := by exact_mod_cast P.one_le_q k
    positivity
  calc dist (cumulOrderIso P a (k + 1) u) (limitConjLift P a u)
      ≤ ∑' m : ℕ, cumulLipFactor P (k + 1 + m) / (P.q (k + 1 + m) : ℝ) := h1
    _ = ∑' m : ℕ, cumulLipFactor P (m + (k + 1)) / (P.q (m + (k + 1)) : ℝ) :=
        tsum_congr fun m ↦ by rw [add_comm]
    _ ≤ ∑' m : ℕ, ((1 / 128 : ℝ) / W) * (1 / 2 : ℝ) ^ m :=
        (hsum.comp_injective (add_left_injective (k + 1))).tsum_le_tsum
          (fun m ↦ by
            have := cumulLipFactor_div_q_succ_le P k m
            dsimp only [W]; linarith [show (1 / 128 : ℝ) * (1 / 2 : ℝ) ^ m / W =
              ((1 / 128 : ℝ) / W) * (1 / 2 : ℝ) ^ m by ring])
          (hgeom.mul_left _)
    _ = ((1 / 128 : ℝ) / W) * ∑' m : ℕ, (1 / 2 : ℝ) ^ m := tsum_mul_left
    _ = ((1 / 128 : ℝ) / W) * 2 := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    _ = 1 / (64 * cumulLipFactor P k * (P.scale k : ℝ) * (P.q k : ℝ) ^ (2 * k + 2)) := by
        dsimp only [W]; field_simp [hW_pos.ne']; ring

/-- `limitConjLift P a` is continuous on $\mathbb{R}$. -/
theorem continuous_limitConjLift (P : AbCScaleDenom) (a : ℕ → Bool) :
    Continuous (limitConjLift P a) := by
  rw [continuous_iff_continuousAt]
  intro u₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk_gt⟩ := exists_nat_gt (1 / (ε / 3))
  have hden_gt : 1 / (ε / 3) <
      64 * cumulLipFactor P k * (P.scale k : ℝ) * (P.q k : ℝ) ^ (2 * k + 2) := by
    have hM1 := one_le_cumulLipFactor P k
    have hs1 : (1 : ℝ) ≤ P.scale k := by exact_mod_cast P.one_le_scale k
    have hqk : (k : ℝ) ≤ P.q k := by
      have h := P.ge_mul_two_pow k
      have hk2 : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
      exact_mod_cast (by nlinarith : k ≤ P.q k)
    have hqk_pow : (k : ℝ) ≤ (P.q k : ℝ) ^ (2 * k + 2) :=
      hqk.trans (le_self_pow₀ (by exact_mod_cast P.one_le_q k) (by omega))
    have hprod1 : 1 ≤ 64 * cumulLipFactor P k * (P.scale k : ℝ) := by nlinarith
    calc 1 / (ε / 3) < k := hk_gt
      _ ≤ 1 * (P.q k : ℝ) ^ (2 * k + 2) := by linarith
      _ ≤ (64 * cumulLipFactor P k * (P.scale k : ℝ)) * (P.q k : ℝ) ^ (2 * k + 2) :=
          mul_le_mul_of_nonneg_right hprod1 (by positivity)
  have htail_lt :
      1 / (64 * cumulLipFactor P k * (P.scale k : ℝ) * (P.q k : ℝ) ^ (2 * k + 2)) < ε / 3 := by
    have hpos3 : 0 < ε / 3 := by linarith
    have hposD : 0 < 64 * cumulLipFactor P k * (P.scale k : ℝ) * (P.q k : ℝ) ^ (2 * k + 2) :=
      (div_pos zero_lt_one hpos3).trans hden_gt
    rw [div_lt_iff₀ hposD]
    have := (div_lt_iff₀ hpos3).mp hden_gt
    linarith
  have hcont_k : Continuous ⇑(cumulOrderIso P a (k + 1)) :=
    (cumulOrderIso P a (k + 1)).toHomeomorph.continuous
  filter_upwards [Metric.tendsto_nhds.mp (hcont_k.tendsto u₀) (ε / 3) (by linarith)] with u hu
  rw [Real.dist_eq] at hu ⊢
  have ht1 := abs_limitConjLift_sub_cumulOrderIso_succ_le P a k u
  have ht2 := abs_limitConjLift_sub_cumulOrderIso_succ_le P a k u₀
  have htri : |limitConjLift P a u - limitConjLift P a u₀| ≤
      |limitConjLift P a u - cumulOrderIso P a (k + 1) u| +
      |cumulOrderIso P a (k + 1) u - cumulOrderIso P a (k + 1) u₀| +
      |limitConjLift P a u₀ - cumulOrderIso P a (k + 1) u₀| := by
    have h_a := abs_sub_le (limitConjLift P a u) (cumulOrderIso P a (k + 1) u)
      (limitConjLift P a u₀)
    have h_b := abs_sub_le (cumulOrderIso P a (k + 1) u) (cumulOrderIso P a (k + 1) u₀)
      (limitConjLift P a u₀)
    rw [abs_sub_comm (cumulOrderIso P a (k + 1) u₀)] at h_b
    linarith
  linarith

/-- `limitConjLift P a` lifts `limitConjHomeo P hα a hhat` along $\mathbb{R} \to \mathbb{S}^1$. -/
theorem limitConjLift_coe (P : AbCScaleDenom) {α : ℝ} (hα : Irrational α)
    (a : ℕ → Bool) {T_a : SmoothCircleDiff}
    (hhat : Tendsto (abcHatDiff P α a) atTop (𝓝 T_a)) (u : ℝ) :
    (limitConjLift P a u : UnitAddCircle) = limitConjHomeo P hα a hhat (u : UnitAddCircle) := by
  have ht1 : Tendsto (fun n ↦ (cumulOrderIso P a n u : UnitAddCircle)) atTop
      (𝓝 (limitConjLift P a u : UnitAddCircle)) :=
    (continuous_quotient_mk'.tendsto _).comp (tendsto_cumulOrderIso P a u)
  have ht2 : Tendsto (fun n ↦ cumulConjContMap P a n (u : UnitAddCircle)) atTop
      (𝓝 (limitConjHomeo P hα a hhat (u : UnitAddCircle))) :=
    tendsto_apply_of_tendsto_continuousMap (limitConjHomeo_spec P hα a hhat).2.2.2.2.1
      (u : UnitAddCircle)
  have hfun : (fun n ↦ (cumulOrderIso P a n u : UnitAddCircle)) =
      fun n ↦ cumulConjContMap P a n (u : UnitAddCircle) :=
    funext fun n ↦ cumulOrderIso_coe P a n u
  rw [hfun] at ht1
  exact tendsto_nhds_unique ht1 ht2

/-- `limitConjLift P a` is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_limitConjLift (P : AbCScaleDenom) {α : ℝ} (hα : Irrational α)
    (a : ℕ → Bool) {T_a : SmoothCircleDiff}
    (hhat : Tendsto (abcHatDiff P α a) atTop (𝓝 T_a)) :
    StrictMono (limitConjLift P a) := by
  have hmono : Monotone (limitConjLift P a) := fun u₁ u₂ hu ↦
    le_of_tendsto_of_tendsto (tendsto_cumulOrderIso P a u₁) (tendsto_cumulOrderIso P a u₂)
      (Eventually.of_forall fun n ↦ (cumulOrderIso P a n).monotone hu)
  intro u₁ u₂ hu
  by_contra! hle
  have heq_f : limitConjLift P a u₁ = limitConjLift P a u₂ := le_antisymm (hmono hu.le) hle
  let u' : ℝ := min ((u₁ + u₂) / 2) (u₁ + 1 / 2)
  have hu'_gt : u₁ < u' := lt_min (by linarith) (by linarith)
  have hu'_le2 : u' ≤ u₂ := (min_le_left _ _).trans (by linarith)
  have hu'_half : u' - u₁ ≤ 1 / 2 := by
    have : u' ≤ u₁ + 1 / 2 := min_le_right _ _
    linarith
  have hval_u' : limitConjLift P a u' = limitConjLift P a u₁ :=
    le_antisymm ((hmono hu'_le2).trans_eq heq_f.symm) (hmono hu'_gt.le)
  have hcoe_eq : (u' : UnitAddCircle) = (u₁ : UnitAddCircle) :=
    (limitConjHomeo P hα a hhat).injective <| by
      rw [← limitConjLift_coe P hα a hhat u', ← limitConjLift_coe P hα a hhat u₁, hval_u']
  have hnorm0 : ‖((u' - u₁ : ℝ) : UnitAddCircle)‖ = 0 := by
    rw [AddCircle.coe_sub, sub_eq_zero.mpr hcoe_eq, norm_zero]
  have hnorm_abs : ‖((u' - u₁ : ℝ) : UnitAddCircle)‖ = |u' - u₁| :=
    (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr
      (by rw [abs_one, abs_of_pos (sub_pos.mpr hu'_gt)]; linarith)
  rw [hnorm_abs, abs_of_pos (sub_pos.mpr hu'_gt)] at hnorm0
  linarith

private lemma hatHBase_inv_diff_le_of_good {s q : ℕ} (hs : 1 ≤ s) (hq : 1 ≤ q) {t : ℝ}
    (ht0 : 0 < t) (ht128 : t ≤ 1 / 128) {w : ℝ} :
    let ht20 : t ≤ 1 / 20 := ht128.trans (by norm_num)
    let E := scaledCyclicOrderIso hs hq ht0 ht20
    let m : ℤ := ⌊w / (s : ℝ)⌋
    let ξ : ℝ := w - (m : ℝ) * (s : ℝ)
    (ξ + t / 5 ≤ 3 * t - t / 4 + 2 * t ^ 2 ∨
      (3 * t + t / 4 ≤ ξ ∧ ξ + t / 5 ≤ 1 - 3 * t - t / 4) ∨
      1 - 3 * t + t / 4 - 2 * t ^ 2 ≤ ξ) →
    (s : ℝ) * (q : ℝ) *
      (E.symm ((w + t / 5) / ((s : ℝ) * (q : ℝ))) - E.symm (w / ((s : ℝ) * (q : ℝ)))) ≤ 9 * t := by
  intro ht20 E m ξ hgood
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hξ_lo : 0 ≤ ξ := by
    dsimp only [ξ, m]
    have := (le_div_iff₀ hs_pos).mp (Int.floor_le (w / (s : ℝ)))
    linarith
  have hξ_hi : ξ < (s : ℝ) := by
    dsimp only [ξ, m]
    have := (div_lt_iff₀ hs_pos).mp (Int.lt_floor_add_one (w / (s : ℝ)))
    linarith
  have hper0 := (scaledCyclicOrderIso_on_period hs hq ht0 ht20 m).2
  have hper1 := (scaledCyclicOrderIso_on_period hs hq ht0 ht20 (m + 1)).2
  let G := ⇑(hatHBaseHomeo t ht0 ht20).symm
  have hG_sm : StrictMono G := fun a b hab ↦ by
    by_contra! hle
    have h := (strictMono_hatHBase ht0 ht20).monotone hle
    simp only [G, ← hatHBaseHomeo_apply ht0 ht20, Homeomorph.apply_symm_apply] at h
    linarith
  have hG_id_le : ∀ y ≤ t, G y = y := (hatHBaseHomeo_symm_affine_pieces ht0 ht20).1
  have hG_id_ge : ∀ y ≥ 1 - t, G y = y := (hatHBaseHomeo_symm_affine_pieces ht0 ht20).2.2.2.2
  have hG_0 : G 0 = 0 := hG_id_le 0 ht0.le
  have hG_1 : G 1 = 1 := hG_id_ge 1 (by linarith)
  have hG_2t : G (3 * t - t / 4 + 2 * t ^ 2) = 2 * t := by
    apply (hatHBaseHomeo t ht0 ht20).injective
    rw [Homeomorph.apply_symm_apply, hatHBaseHomeo_apply,
      (hatHBase_affine_pieces ht0 ht20).2.1 (2 * t) ⟨le_rfl, by nlinarith⟩]
    ring
  have hG_1m2t : G (1 - 3 * t + t / 4 - 2 * t ^ 2) = 1 - 2 * t := by
    apply (hatHBaseHomeo t ht0 ht20).injective
    rw [Homeomorph.apply_symm_apply, hatHBaseHomeo_apply,
      (hatHBase_affine_pieces ht0 ht20).2.2.2.1 (1 - 2 * t) ⟨by nlinarith, le_rfl⟩]
    ring
  have hw_mem : w ∈ Icc ((m : ℝ) * (s : ℝ)) (((m : ℝ) + 1) * (s : ℝ)) :=
    ⟨by dsimp [ξ] at hξ_lo; linarith, by dsimp [ξ] at hξ_hi; linarith⟩
  have hev1 := hper0 w hw_mem
  rcases hgood with hg1 | ⟨hg2a, hg2b⟩ | hg3
  · have hw2_mem : w + t / 5 ∈ Icc ((m : ℝ) * (s : ℝ)) (((m : ℝ) + 1) * (s : ℝ)) :=
      ⟨by linarith [hw_mem.1], by dsimp [ξ] at hg1; nlinarith⟩
    have hev2 := hper0 (w + t / 5) hw2_mem
    have hlo : 0 ≤ G ξ := hG_0 ▸ hG_sm.monotone hξ_lo
    have hhi : G (ξ + t / 5) ≤ 2 * t := hG_2t ▸ hG_sm.monotone hg1
    have hsub : w + t / 5 - (m : ℝ) * (s : ℝ) = ξ + t / 5 := by dsimp [ξ]; ring
    rw [mul_sub, hev2, hev1, hsub]
    dsimp only [G, ξ] at *; linarith
  · have hw2_mem : w + t / 5 ∈ Icc ((m : ℝ) * (s : ℝ)) (((m : ℝ) + 1) * (s : ℝ)) :=
      ⟨by linarith [hw_mem.1], by dsimp [ξ] at hg2b; linarith⟩
    have hev2 := hper0 (w + t / 5) hw2_mem
    have hmid_lo : (1 - t + 8 * t ^ 2) / 2 ≤ G (3 * t + t / 4) := by
      have hv : hatHBase t ((1 - t + 8 * t ^ 2) / 2) ≤ 3 * t + t / 4 := by
        rw [(hatHBase_affine_pieces ht0 ht20).2.1 _ ⟨by nlinarith, le_rfl⟩]; nlinarith
      have h1 := hG_sm.monotone hv
      rwa [show G (hatHBase t ((1 - t + 8 * t ^ 2) / 2)) = (1 - t + 8 * t ^ 2) / 2 from
        (hatHBaseHomeo t ht0 ht20).symm_apply_apply _] at h1
    have hmid_hi : G (1 - 3 * t - t / 4) ≤ (1 + t - 8 * t ^ 2) / 2 := by
      have hv : 1 - 3 * t - t / 4 ≤ hatHBase t ((1 + t - 8 * t ^ 2) / 2) := by
        rw [(hatHBase_affine_pieces ht0 ht20).2.2.2.1 _ ⟨le_rfl, by nlinarith⟩]; nlinarith
      have h1 := hG_sm.monotone hv
      rwa [show G (hatHBase t ((1 + t - 8 * t ^ 2) / 2)) = (1 + t - 8 * t ^ 2) / 2 from
        (hatHBaseHomeo t ht0 ht20).symm_apply_apply _] at h1
    have hlo : (1 - t + 8 * t ^ 2) / 2 ≤ G ξ := hmid_lo.trans (hG_sm.monotone hg2a)
    have hhi : G (ξ + t / 5) ≤ (1 + t - 8 * t ^ 2) / 2 := (hG_sm.monotone hg2b).trans hmid_hi
    have hsub : w + t / 5 - (m : ℝ) * (s : ℝ) = ξ + t / 5 := by dsimp [ξ]; ring
    rw [mul_sub, hev2, hev1, hsub]
    dsimp only [G, ξ] at *; nlinarith
  · rcases le_or_gt (ξ + t / 5) (s : ℝ) with h_in | h_cross
    · have hw2_mem : w + t / 5 ∈ Icc ((m : ℝ) * (s : ℝ)) (((m : ℝ) + 1) * (s : ℝ)) :=
        ⟨by linarith [hw_mem.1], by dsimp [ξ] at h_in; linarith⟩
      have hev2 := hper0 (w + t / 5) hw2_mem
      have hsub : w + t / 5 - (m : ℝ) * (s : ℝ) = ξ + t / 5 := by dsimp [ξ]; ring
      rw [mul_sub, hev2, hev1, hsub]
      rcases le_or_gt ξ (1 - t) with hξ_1mt | hξ_gt1mt
      · have h2_le1 : ξ + t / 5 ≤ 1 := by linarith
        have hlo : 1 - 2 * t ≤ G ξ := hG_1m2t ▸ hG_sm.monotone hg3
        have hhi : G (ξ + t / 5) ≤ 1 := hG_1 ▸ hG_sm.monotone h2_le1
        dsimp only [G, ξ] at *; linarith
      · have h1_id : G ξ = ξ := hG_id_ge ξ hξ_gt1mt.le
        have h2_id : G (ξ + t / 5) = ξ + t / 5 := hG_id_ge _ (by linarith)
        dsimp only [G, ξ] at *; linarith
    · have hξ_gt1mt : 1 - t ≤ ξ := by linarith
      have h1_id : G ξ = ξ := hG_id_ge ξ hξ_gt1mt
      have hw2_mem : w + t / 5 ∈
          Icc (((m + 1 : ℤ) : ℝ) * (s : ℝ)) ((((m + 1 : ℤ) : ℝ) + 1) * (s : ℝ)) := by
        push_cast; exact ⟨by dsimp [ξ] at h_cross; linarith, by dsimp [ξ] at hξ_hi; linarith⟩
      have hev2 := hper1 (w + t / 5) hw2_mem
      have hrem_le : w + t / 5 - ((m + 1 : ℤ) : ℝ) * (s : ℝ) ≤ t := by
        push_cast; dsimp [ξ] at hξ_hi; linarith
      have h2_id : G (w + t / 5 - ((m + 1 : ℤ) : ℝ) * (s : ℝ)) =
          w + t / 5 - ((m + 1 : ℤ) : ℝ) * (s : ℝ) := hG_id_le _ hrem_le
      rw [mul_sub, hev2, hev1]
      dsimp only [G, ξ] at h1_id h2_id ⊢
      push_cast at h2_id ⊢; linarith

private lemma hatHBase_fwd_diff_le_of_good {s q : ℕ} (hs : 1 ≤ s) (hq : 1 ≤ q) {t : ℝ}
    (ht0 : 0 < t) (ht128 : t ≤ 1 / 128) {w : ℝ} :
    let ht20 : t ≤ 1 / 20 := ht128.trans (by norm_num)
    let E := scaledCyclicOrderIso hs hq ht0 ht20
    let m : ℤ := ⌊w / (s : ℝ)⌋
    let ξ : ℝ := w - (m : ℝ) * (s : ℝ)
    (ξ + t / 5 ≤ (1 - t + 8 * t ^ 2) / 2 ∨ (1 + t - 8 * t ^ 2) / 2 ≤ ξ) →
    (s : ℝ) * (q : ℝ) *
      (E ((w + t / 5) / ((s : ℝ) * (q : ℝ))) - E (w / ((s : ℝ) * (q : ℝ)))) ≤ 9 * t := by
  intro ht20 E m ξ hgood
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hξ_lo : 0 ≤ ξ := by
    dsimp only [ξ, m]
    have := (le_div_iff₀ hs_pos).mp (Int.floor_le (w / (s : ℝ)))
    linarith
  have hξ_hi : ξ < (s : ℝ) := by
    dsimp only [ξ, m]
    have := (div_lt_iff₀ hs_pos).mp (Int.lt_floor_add_one (w / (s : ℝ)))
    linarith
  have hper0 := (scaledCyclicOrderIso_on_period hs hq ht0 ht20 m).1
  have hper1 := (scaledCyclicOrderIso_on_period hs hq ht0 ht20 (m + 1)).1
  have hH_sm := strictMono_hatHBase ht0 ht20
  have hw_mem : w ∈ Icc ((m : ℝ) * (s : ℝ)) (((m : ℝ) + 1) * (s : ℝ)) :=
    ⟨by dsimp [ξ] at hξ_lo; linarith, by dsimp [ξ] at hξ_hi; linarith⟩
  have hev1 := hper0 w hw_mem
  rcases hgood with hg1 | hg2
  · have hw2_mem : w + t / 5 ∈ Icc ((m : ℝ) * (s : ℝ)) (((m : ℝ) + 1) * (s : ℝ)) :=
      ⟨by linarith [hw_mem.1], by dsimp [ξ] at hg1; nlinarith⟩
    have hev2 := hper0 (w + t / 5) hw2_mem
    have h0 : 0 ≤ hatHBase t ξ := by
      have := hH_sm.monotone hξ_lo
      rwa [(hatHBase_affine_pieces ht0 ht20).1 0 ht0.le] at this
    have hhi : hatHBase t (ξ + t / 5) ≤ 4 * t := by
      have h1 := hH_sm.monotone hg1
      rw [(hatHBase_affine_pieces ht0 ht20).2.1 _ ⟨by nlinarith, le_rfl⟩] at h1
      nlinarith
    have hsub : w + t / 5 - (m : ℝ) * (s : ℝ) = ξ + t / 5 := by dsimp [ξ]; ring
    rw [mul_sub, hev2, hev1, hsub]
    dsimp only [ξ] at *; linarith
  · rcases le_or_gt (ξ + t / 5) (s : ℝ) with h_in | h_cross
    · have hw2_mem : w + t / 5 ∈ Icc ((m : ℝ) * (s : ℝ)) (((m : ℝ) + 1) * (s : ℝ)) :=
        ⟨by linarith [hw_mem.1], by dsimp [ξ] at h_in; linarith⟩
      have hev2 := hper0 (w + t / 5) hw2_mem
      have hsub : w + t / 5 - (m : ℝ) * (s : ℝ) = ξ + t / 5 := by dsimp [ξ]; ring
      rw [mul_sub, hev2, hev1, hsub]
      rcases le_or_gt ξ (1 - t) with hξ_1mt | hξ_gt1mt
      · have hlo : 1 - 4 * t ≤ hatHBase t ξ := by
          have h1 := hH_sm.monotone hg2
          rw [(hatHBase_affine_pieces ht0 ht20).2.2.2.1 _ ⟨le_rfl, by nlinarith⟩] at h1
          nlinarith
        have hhi : hatHBase t (ξ + t / 5) ≤ 1 := by
          have h1 := hH_sm.monotone (by linarith : ξ + t / 5 ≤ 1)
          rwa [(hatHBase_affine_pieces ht0 ht20).2.2.2.2 1 (by linarith)] at h1
        dsimp only [ξ] at *; linarith
      · have h1_id := (hatHBase_affine_pieces ht0 ht20).2.2.2.2 ξ hξ_gt1mt.le
        have h2_id := (hatHBase_affine_pieces ht0 ht20).2.2.2.2 (ξ + t / 5) (by linarith)
        dsimp only [ξ] at *; linarith
    · have h1_id := (hatHBase_affine_pieces ht0 ht20).2.2.2.2 ξ (by linarith)
      have hw2_mem : w + t / 5 ∈
          Icc (((m + 1 : ℤ) : ℝ) * (s : ℝ)) ((((m + 1 : ℤ) : ℝ) + 1) * (s : ℝ)) := by
        push_cast; exact ⟨by dsimp [ξ] at h_cross; linarith, by dsimp [ξ] at hξ_hi; linarith⟩
      have hev2 := hper1 (w + t / 5) hw2_mem
      have h2_id := (hatHBase_affine_pieces ht0 ht20).1
        (w + t / 5 - ((m + 1 : ℤ) : ℝ) * (s : ℝ)) (by push_cast; dsimp [ξ] at hξ_hi; linarith)
      rw [mul_sub, hev2, hev1]
      dsimp only [ξ] at h1_id ⊢
      push_cast at h2_id ⊢; linarith

private lemma exists_stage_separation_interval (P : AbCScaleDenom) (k : ℕ) {b₁ b₂ : Bool}
    (hne : b₁ ≠ b₂) (β : ℝ) :
    ∃ u₁ u₂ : ℝ, u₁ < u₂ ∧
      stageOrderIso P k b₁ u₂ - stageOrderIso P k b₁ u₁ ≤
        9 * stageParamT (k + 1) (P.q k) / ((P.scale k : ℝ) * (P.q k : ℝ)) ∧
      1 / (5 * (P.scale k : ℝ) * (P.q k : ℝ)) ≤
        stageOrderIso P k b₂ (u₂ + β) - stageOrderIso P k b₂ (u₁ + β) := by
  let s := P.scale k
  let q := P.q k
  let t := stageParamT (k + 1) q
  have ht := stageParamT_pos_and_le_one_twentieth (Nat.succ_pos k) (P.twenty_le_q k)
  have ht0 : 0 < t := ht.1
  have ht128 : t ≤ 1 / 128 := by
    have hq128 : (128 : ℝ) ≤ q := by
      have h := P.ge_mul_two_pow k
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      exact_mod_cast (by nlinarith : 128 ≤ q)
    have hpow : (128 : ℝ) ≤ (q : ℝ) ^ (2 * (k + 1) - 1) :=
      hq128.trans ((pow_one (q : ℝ)).symm.trans_le (pow_le_pow_right₀ (by linarith) (by omega)))
    dsimp only [t]
    rw [stageParamT_def, one_div]
    exact inv_anti₀ (by norm_num) hpow
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast P.one_le_scale k
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast P.one_le_q k
  have hsq_pos : (0 : ℝ) < (s : ℝ) * (q : ℝ) := mul_pos hs_pos hq_pos
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast P.one_le_scale k
  have ht_sq0 : 0 ≤ t ^ 2 := sq_nonneg t
  have ht_sq_hi : t ^ 2 ≤ (1 / 128 : ℝ) * t := by
    simpa only [sq, mul_comm] using mul_le_mul_of_nonneg_right ht128 ht0.le
  let γ : ℝ := (s : ℝ) * (q : ℝ) * β
  cases hb₁ : b₁ <;> cases hb₂ : b₂
  · exact absurd (hb₁.trans hb₂.symm) hne
  · -- Case `b₁ = false, b₂ = true`: `f₁ = E`, `f₂ = E.symm`
    let w₁ : ℝ := 3 * t - t / 10 - γ
    let w₂ : ℝ := 1 - 3 * t - t / 10 - γ
    let m₁ : ℤ := ⌊w₁ / (s : ℝ)⌋
    let m₂ : ℤ := ⌊w₂ / (s : ℝ)⌋
    let ξ₁ : ℝ := w₁ - (m₁ : ℝ) * (s : ℝ)
    let ξ₂ : ℝ := w₂ - (m₂ : ℝ) * (s : ℝ)
    have hgood_or :
        (ξ₁ + t / 5 ≤ (1 - t + 8 * t ^ 2) / 2 ∨ (1 + t - 8 * t ^ 2) / 2 ≤ ξ₁) ∨
        (ξ₂ + t / 5 ≤ (1 - t + 8 * t ^ 2) / 2 ∨ (1 + t - 8 * t ^ 2) / 2 ≤ ξ₂) := by
      by_contra! hbad
      obtain ⟨⟨hb1a, hb1b⟩, ⟨hb2a, hb2b⟩⟩ := hbad
      have hd_w : w₂ - w₁ = 1 - 6 * t := by dsimp [w₁, w₂]; ring
      let dm : ℤ := (m₂ - m₁) * (s : ℤ)
      have hdm_cast : (dm : ℝ) = ((m₂ : ℝ) - (m₁ : ℝ)) * (s : ℝ) := by dsimp [dm]; push_cast; ring
      have hlo_diff : -(7 / 5) * t < (1 - 6 * t) - (dm : ℝ) := by
        dsimp only [ξ₁, ξ₂] at hb1a hb1b hb2a hb2b
        rw [← hd_w, hdm_cast]; linarith
      have hhi_diff : (1 - 6 * t) - (dm : ℝ) < (7 / 5) * t := by
        dsimp only [ξ₁, ξ₂] at hb1a hb1b hb2a hb2b
        rw [← hd_w, hdm_cast]; linarith
      rcases lt_trichotomy dm 1 with hdm_lt | hdm_eq | hdm_gt
      · have hdm0 : (dm : ℝ) ≤ 0 := by exact_mod_cast (by omega : dm ≤ 0)
        linarith
      · have hdm1 : (dm : ℝ) = 1 := by exact_mod_cast hdm_eq
        linarith
      · have hdm2 : (2 : ℝ) ≤ dm := by exact_mod_cast (by omega : 2 ≤ dm)
        linarith
    let E := scaledCyclicOrderIso (P.one_le_scale k) (P.one_le_q k) ht.1 ht.2
    have hsteep_symm : ∀ w₀ : ℝ,
        (w₀ = w₁ ∨ w₀ = w₂) →
        1 / (5 * (s : ℝ) * (q : ℝ)) ≤
          E.symm ((w₀ + t / 5) / ((s : ℝ) * (q : ℝ)) + β) -
            E.symm (w₀ / ((s : ℝ) * (q : ℝ)) + β) := by
      intro w₀ hw₀
      have hper := (scaledCyclicOrderIso_on_period (P.one_le_scale k) (P.one_le_q k) ht.1 ht.2 0).2
      have harg1 : w₀ / ((s : ℝ) * (q : ℝ)) + β = (w₀ + γ) / ((s : ℝ) * (q : ℝ)) := by
        dsimp [γ]; field_simp [hsq_pos.ne']
      have harg2 : (w₀ + t / 5) / ((s : ℝ) * (q : ℝ)) + β =
          (w₀ + t / 5 + γ) / ((s : ℝ) * (q : ℝ)) := by
        dsimp [γ]; field_simp [hsq_pos.ne']
      rw [harg1, harg2]
      rcases hw₀ with rfl | rfl
      · have hm1 : w₁ + γ ∈ Icc ((0 : ℤ) * (s : ℝ)) (((0 : ℤ) + 1) * (s : ℝ)) := by
          simp only [Int.cast_zero, zero_mul, zero_add, one_mul]
          exact ⟨by dsimp [w₁]; linarith, by dsimp [w₁]; linarith⟩
        have hm2 : w₁ + t / 5 + γ ∈ Icc ((0 : ℤ) * (s : ℝ)) (((0 : ℤ) + 1) * (s : ℝ)) := by
          simp only [Int.cast_zero, zero_mul, zero_add, one_mul]
          exact ⟨by dsimp [w₁]; linarith, by dsimp [w₁]; linarith⟩
        have he1 := hper (w₁ + γ) hm1
        have he2 := hper (w₁ + t / 5 + γ) hm2
        simp only [Int.cast_zero, zero_mul, zero_add, sub_zero] at he1 he2
        have hv1 := (hatHBaseHomeo_symm_affine_pieces ht0 ht.2).2.1 (w₁ + γ)
          ⟨by dsimp [w₁]; linarith, by dsimp [w₁]; linarith⟩
        have hv2 := (hatHBaseHomeo_symm_affine_pieces ht0 ht.2).2.1 (w₁ + t / 5 + γ)
          ⟨by dsimp [w₁]; linarith, by dsimp [w₁]; linarith⟩
        rw [hv1] at he1; rw [hv2] at he2
        have hdiff_eq : (s : ℝ) * (q : ℝ) *
            (E.symm ((w₁ + t / 5 + γ) / ((s : ℝ) * (q : ℝ))) -
              E.symm ((w₁ + γ) / ((s : ℝ) * (q : ℝ)))) = 1 / 5 := by
          have hd : (w₁ + t / 5 + γ - 3 * t) - (w₁ + γ - 3 * t) = t / 5 := by ring
          have hsub : (t⁻¹ * (w₁ + t / 5 + γ - 3 * t) + 1 / 4) -
              (t⁻¹ * (w₁ + γ - 3 * t) + 1 / 4) = 1 / 5 := by
            calc _ = t⁻¹ * ((w₁ + t / 5 + γ - 3 * t) - (w₁ + γ - 3 * t)) := by ring
              _ = t⁻¹ * (t / 5) := by rw [hd]
              _ = 1 / 5 := by field_simp [ht0.ne']
          linarith [he1, he2, hsub]
        rw [div_le_iff₀ (by positivity)]
        have hmul_eq : (E.symm ((w₁ + t / 5 + γ) / ((s : ℝ) * (q : ℝ))) -
              E.symm ((w₁ + γ) / ((s : ℝ) * (q : ℝ)))) * (5 * (s : ℝ) * (q : ℝ)) =
            5 * ((s : ℝ) * (q : ℝ) * (E.symm ((w₁ + t / 5 + γ) / ((s : ℝ) * (q : ℝ))) -
              E.symm ((w₁ + γ) / ((s : ℝ) * (q : ℝ))))) := by ring
        linarith
      · have hm1 : w₂ + γ ∈ Icc ((0 : ℤ) * (s : ℝ)) (((0 : ℤ) + 1) * (s : ℝ)) := by
          simp only [Int.cast_zero, zero_mul, zero_add, one_mul]
          exact ⟨by dsimp [w₂]; linarith, by dsimp [w₂]; linarith⟩
        have hm2 : w₂ + t / 5 + γ ∈ Icc ((0 : ℤ) * (s : ℝ)) (((0 : ℤ) + 1) * (s : ℝ)) := by
          simp only [Int.cast_zero, zero_mul, zero_add, one_mul]
          exact ⟨by dsimp [w₂]; linarith, by dsimp [w₂]; linarith⟩
        have he1 := hper (w₂ + γ) hm1
        have he2 := hper (w₂ + t / 5 + γ) hm2
        simp only [Int.cast_zero, zero_mul, zero_add, sub_zero] at he1 he2
        have hv1 := (hatHBaseHomeo_symm_affine_pieces ht0 ht.2).2.2.2.1 (w₂ + γ)
          ⟨by dsimp [w₂]; linarith, by dsimp [w₂]; linarith⟩
        have hv2 := (hatHBaseHomeo_symm_affine_pieces ht0 ht.2).2.2.2.1 (w₂ + t / 5 + γ)
          ⟨by dsimp [w₂]; linarith, by dsimp [w₂]; linarith⟩
        rw [hv1] at he1; rw [hv2] at he2
        have hdiff_eq : (s : ℝ) * (q : ℝ) *
            (E.symm ((w₂ + t / 5 + γ) / ((s : ℝ) * (q : ℝ))) -
              E.symm ((w₂ + γ) / ((s : ℝ) * (q : ℝ)))) = 1 / 5 := by
          have hd : (w₂ + t / 5 + γ - 1 + 3 * t) - (w₂ + γ - 1 + 3 * t) = t / 5 := by ring
          have hsub : (t⁻¹ * (w₂ + t / 5 + γ - 1 + 3 * t) + 3 / 4) -
              (t⁻¹ * (w₂ + γ - 1 + 3 * t) + 3 / 4) = 1 / 5 := by
            calc _ = t⁻¹ * ((w₂ + t / 5 + γ - 1 + 3 * t) - (w₂ + γ - 1 + 3 * t)) := by ring
              _ = t⁻¹ * (t / 5) := by rw [hd]
              _ = 1 / 5 := by field_simp [ht0.ne']
          linarith [he1, he2, hsub]
        rw [div_le_iff₀ (by positivity)]
        have hmul_eq : (E.symm ((w₂ + t / 5 + γ) / ((s : ℝ) * (q : ℝ))) -
              E.symm ((w₂ + γ) / ((s : ℝ) * (q : ℝ)))) * (5 * (s : ℝ) * (q : ℝ)) =
            5 * ((s : ℝ) * (q : ℝ) * (E.symm ((w₂ + t / 5 + γ) / ((s : ℝ) * (q : ℝ))) -
              E.symm ((w₂ + γ) / ((s : ℝ) * (q : ℝ))))) := by ring
        linarith
    rcases hgood_or with hg1 | hg2
    · refine ⟨w₁ / ((s : ℝ) * (q : ℝ)), (w₁ + t / 5) / ((s : ℝ) * (q : ℝ)),
        (div_lt_div_iff_of_pos_right hsq_pos).mpr (by linarith), ?_, ?_⟩
      · rw [stageOrderIso_false, le_div_iff₀' hsq_pos]
        exact hatHBase_fwd_diff_le_of_good (P.one_le_scale k) (P.one_le_q k) ht0 ht128 hg1
      · rw [stageOrderIso_true]
        exact hsteep_symm w₁ (Or.inl rfl)
    · refine ⟨w₂ / ((s : ℝ) * (q : ℝ)), (w₂ + t / 5) / ((s : ℝ) * (q : ℝ)),
        (div_lt_div_iff_of_pos_right hsq_pos).mpr (by linarith), ?_, ?_⟩
      · rw [stageOrderIso_false, le_div_iff₀' hsq_pos]
        exact hatHBase_fwd_diff_le_of_good (P.one_le_scale k) (P.one_le_q k) ht0 ht128 hg2
      · rw [stageOrderIso_true]
        exact hsteep_symm w₂ (Or.inr rfl)
  · -- Case `b₁ = true, b₂ = false`: `f₁ = E.symm`, `f₂ = E`
    let w_L : ℝ := (1 - t + 10 * t ^ 2) / 2 - γ
    let w_R : ℝ := (1 + t - 10 * t ^ 2) / 2 - t / 5 - γ
    let mL : ℤ := ⌊w_L / (s : ℝ)⌋
    let mR : ℤ := ⌊w_R / (s : ℝ)⌋
    let ξL : ℝ := w_L - (mL : ℝ) * (s : ℝ)
    let ξR : ℝ := w_R - (mR : ℝ) * (s : ℝ)
    have hgood_or :
        (ξL + t / 5 ≤ 3 * t - t / 4 + 2 * t ^ 2 ∨
          (3 * t + t / 4 ≤ ξL ∧ ξL + t / 5 ≤ 1 - 3 * t - t / 4) ∨
          1 - 3 * t + t / 4 - 2 * t ^ 2 ≤ ξL) ∨
        (ξR + t / 5 ≤ 3 * t - t / 4 + 2 * t ^ 2 ∨
          (3 * t + t / 4 ≤ ξR ∧ ξR + t / 5 ≤ 1 - 3 * t - t / 4) ∨
          1 - 3 * t + t / 4 - 2 * t ^ 2 ≤ ξR) := by
      by_contra! hbad
      obtain ⟨⟨hL1, hL2, hL3⟩, ⟨hR1, hR2, hR3⟩⟩ := hbad
      have hξR_lo : 0 ≤ ξR := by
        dsimp only [ξR, mR]
        have := (le_div_iff₀ hs_pos).mp (Int.floor_le (w_R / (s : ℝ))); linarith
      have hgap : w_R - w_L = (4 / 5) * t - 10 * t ^ 2 := by dsimp [w_L, w_R]; ring
      have hm_le : mL ≤ mR :=
        Int.floor_mono ((div_le_div_iff_of_pos_right hs_pos).mpr (by linarith))
      rcases eq_or_lt_of_le hm_le with hm_eq | hm_lt
      · have hξ_diff : ξR - ξL = (4 / 5) * t - 10 * t ^ 2 := by
          dsimp [ξL, ξR]; rw [hm_eq]; linarith
        have hL_cases : ξL < 3 * t + t / 4 ∨ 1 - 3 * t - t / 4 < ξL + t / 5 := by
          rcases lt_or_ge ξL (3 * t + t / 4) with h | h
          · exact Or.inl h
          · exact Or.inr (hL2 h)
        have hR_cases : ξR < 3 * t + t / 4 ∨ 1 - 3 * t - t / 4 < ξR + t / 5 := by
          rcases lt_or_ge ξR (3 * t + t / 4) with h | h
          · exact Or.inl h
          · exact Or.inr (hR2 h)
        rcases hL_cases with hLc | hLc <;> rcases hR_cases with hRc | hRc <;> linarith
      · have hm_ge1 : (1 : ℝ) ≤ (mR : ℝ) - (mL : ℝ) := by
          exact_mod_cast (by omega : (1 : ℤ) ≤ mR - mL)
        have hms : (s : ℝ) ≤ ((mR : ℝ) - (mL : ℝ)) * (s : ℝ) := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hm_ge1 hs_pos.le
        have hrel : ξR + ((mR : ℝ) - (mL : ℝ)) * (s : ℝ) - ξL = (4 / 5) * t - 10 * t ^ 2 := by
          dsimp [ξL, ξR]; linarith [hgap]
        linarith
    let E := scaledCyclicOrderIso (P.one_le_scale k) (P.one_le_q k) ht.1 ht.2
    have hsteep_fwd : ∀ w₀ : ℝ,
        (w₀ = w_L ∨ w₀ = w_R) →
        1 / (5 * (s : ℝ) * (q : ℝ)) ≤
          E ((w₀ + t / 5) / ((s : ℝ) * (q : ℝ)) + β) -
            E (w₀ / ((s : ℝ) * (q : ℝ)) + β) := by
      intro w₀ hw₀
      have hper := (scaledCyclicOrderIso_on_period (P.one_le_scale k) (P.one_le_q k) ht.1 ht.2 0).1
      have harg1 : w₀ / ((s : ℝ) * (q : ℝ)) + β = (w₀ + γ) / ((s : ℝ) * (q : ℝ)) := by
        dsimp [γ]; field_simp [hsq_pos.ne']
      have harg2 : (w₀ + t / 5) / ((s : ℝ) * (q : ℝ)) + β =
          (w₀ + t / 5 + γ) / ((s : ℝ) * (q : ℝ)) := by
        dsimp [γ]; field_simp [hsq_pos.ne']
      rw [harg1, harg2]
      have hbounds : (1 - t + 10 * t ^ 2) / 2 ≤ w₀ + γ ∧
          w₀ + t / 5 + γ ≤ (1 + t - 10 * t ^ 2) / 2 := by
        rcases hw₀ with rfl | rfl <;> exact ⟨by dsimp [w_L, w_R]; linarith,
          by dsimp [w_L, w_R]; linarith⟩
      have hm1 : w₀ + γ ∈ Icc ((0 : ℤ) * (s : ℝ)) (((0 : ℤ) + 1) * (s : ℝ)) := by
        simp only [Int.cast_zero, zero_mul, zero_add, one_mul]
        exact ⟨by linarith [hbounds.1], by linarith [hbounds.2]⟩
      have hm2 : w₀ + t / 5 + γ ∈ Icc ((0 : ℤ) * (s : ℝ)) (((0 : ℤ) + 1) * (s : ℝ)) := by
        simp only [Int.cast_zero, zero_mul, zero_add, one_mul]
        exact ⟨by linarith [hbounds.1], by linarith [hbounds.2]⟩
      have he1 := hper (w₀ + γ) hm1
      have he2 := hper (w₀ + t / 5 + γ) hm2
      simp only [Int.cast_zero, zero_mul, zero_add, sub_zero] at he1 he2
      have hv1 := (hatHBase_affine_pieces ht0 ht.2).2.2.1 (w₀ + γ)
        ⟨hbounds.1, by linarith [hbounds.2]⟩
      have hv2 := (hatHBase_affine_pieces ht0 ht.2).2.2.1 (w₀ + t / 5 + γ)
        ⟨by linarith [hbounds.1], hbounds.2⟩
      rw [hv1] at he1; rw [hv2] at he2
      have hdiff_eq : (s : ℝ) * (q : ℝ) *
          (E ((w₀ + t / 5 + γ) / ((s : ℝ) * (q : ℝ))) -
            E ((w₀ + γ) / ((s : ℝ) * (q : ℝ)))) = 1 / 5 := by
        have hd : (w₀ + t / 5 + γ - 1 / 2) - (w₀ + γ - 1 / 2) = t / 5 := by ring
        have hsub : (t⁻¹ * (w₀ + t / 5 + γ - 1 / 2) + 1 / 2) -
            (t⁻¹ * (w₀ + γ - 1 / 2) + 1 / 2) = 1 / 5 := by
          calc _ = t⁻¹ * ((w₀ + t / 5 + γ - 1 / 2) - (w₀ + γ - 1 / 2)) := by ring
            _ = t⁻¹ * (t / 5) := by rw [hd]
            _ = 1 / 5 := by field_simp [ht0.ne']
        linarith [he1, he2, hsub]
      rw [div_le_iff₀ (by positivity)]
      have hmul_eq : (E ((w₀ + t / 5 + γ) / ((s : ℝ) * (q : ℝ))) -
            E ((w₀ + γ) / ((s : ℝ) * (q : ℝ)))) * (5 * (s : ℝ) * (q : ℝ)) =
          5 * ((s : ℝ) * (q : ℝ) * (E ((w₀ + t / 5 + γ) / ((s : ℝ) * (q : ℝ))) -
            E ((w₀ + γ) / ((s : ℝ) * (q : ℝ))))) := by ring
      linarith
    rcases hgood_or with hgL | hgR
    · refine ⟨w_L / ((s : ℝ) * (q : ℝ)), (w_L + t / 5) / ((s : ℝ) * (q : ℝ)),
        (div_lt_div_iff_of_pos_right hsq_pos).mpr (by linarith), ?_, ?_⟩
      · rw [stageOrderIso_true, le_div_iff₀' hsq_pos]
        exact hatHBase_inv_diff_le_of_good (P.one_le_scale k) (P.one_le_q k) ht0 ht128 hgL
      · rw [stageOrderIso_false]
        exact hsteep_fwd w_L (Or.inl rfl)
    · refine ⟨w_R / ((s : ℝ) * (q : ℝ)), (w_R + t / 5) / ((s : ℝ) * (q : ℝ)),
        (div_lt_div_iff_of_pos_right hsq_pos).mpr (by linarith), ?_, ?_⟩
      · rw [stageOrderIso_true, le_div_iff₀' hsq_pos]
        exact hatHBase_inv_diff_le_of_good (P.one_le_scale k) (P.one_le_q k) ht0 ht128 hgR
      · rw [stageOrderIso_false]
        exact hsteep_fwd w_R (Or.inr rfl)
  · exact absurd (hb₁.trans hb₂.symm) hne

private lemma ten_mul_cumulLipFactor_scale_le_q (P : AbCScaleDenom) {k : ℕ} (hk : 1 ≤ k) :
    10 * cumulLipFactor P k * (P.scale k : ℝ) ≤ P.q k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hqg : (64 : ℝ) * (2 : ℝ) ^ (m + 3) * (abcDerivBase : ℝ) ^ (2 * (m + 1)) *
      (∏ i ∈ Finset.range (m + 1), (P.q i : ℝ) ^ (16 * (i + 1))) ≤ P.q (m + 1) := by
    exact_mod_cast P.q_growth m
  refine le_trans ?_ hqg
  have hs_le : (P.scale (m + 1) : ℝ) ≤ (2 : ℝ) ^ ((m + 1) + 2) := by
    exact_mod_cast P.scale_le_two_pow (m + 1)
  have h10 : (10 : ℝ) * (P.scale (m + 1) : ℝ) ≤ (64 : ℝ) * (2 : ℝ) ^ (m + 3) := by
    calc (10 : ℝ) * (P.scale (m + 1) : ℝ)
        ≤ (10 : ℝ) * (2 : ℝ) ^ (m + 3) := mul_le_mul_of_nonneg_left hs_le (by norm_num)
      _ ≤ (64 : ℝ) * (2 : ℝ) ^ (m + 3) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hb1 : (1 : ℝ) ≤ abcDerivBase :=
    (one_le_hatHDerivConst 1).trans hatHDerivConst_one_le_abcDerivBase
  have hb_pow : (abcDerivBase : ℝ) ^ (m + 1) ≤ (abcDerivBase : ℝ) ^ (2 * (m + 1)) :=
    pow_le_pow_right₀ hb1 (by omega)
  have hprod : ∏ i ∈ Finset.range (m + 1), (P.q i : ℝ) ^ (6 * i + 3) ≤
      ∏ i ∈ Finset.range (m + 1), (P.q i : ℝ) ^ (16 * (i + 1)) := by
    have hnat : ∏ i ∈ Finset.range (m + 1), (P.q i) ^ (6 * i + 3) ≤
        ∏ i ∈ Finset.range (m + 1), (P.q i) ^ (16 * (i + 1)) :=
      Finset.prod_le_prod fun i _ ↦ Nat.pow_le_pow_right (P.one_le_q i) (by omega)
    simpa only [Nat.cast_prod, Nat.cast_pow] using (Nat.cast_le (α := ℝ)).mpr hnat
  rw [cumulLipFactor_eq_pow_mul_prod P (m + 1)]
  calc 10 * ((abcDerivBase : ℝ) ^ (m + 1) *
          ∏ i ∈ Finset.range (m + 1), (P.q i : ℝ) ^ (6 * i + 3)) * (P.scale (m + 1) : ℝ)
      = ((10 : ℝ) * (P.scale (m + 1) : ℝ)) * (abcDerivBase : ℝ) ^ (m + 1) *
          ∏ i ∈ Finset.range (m + 1), (P.q i : ℝ) ^ (6 * i + 3) := by ring
    _ ≤ (64 : ℝ) * (2 : ℝ) ^ (m + 3) * (abcDerivBase : ℝ) ^ (2 * (m + 1)) *
          ∏ i ∈ Finset.range (m + 1), (P.q i : ℝ) ^ (16 * (i + 1)) :=
        mul_le_mul (mul_le_mul h10 hb_pow (by positivity) (by positivity))
          hprod (by positivity) (by positivity)

/-- **Property `(R2)` (§5, lines 677–732)**: if $a_n \ne b_n$ for infinitely many $n \in \mathbb{N}$
($\neg (\mathbf{a}\, E_0\, \mathbf{b})$), then $T_{\mathbf{a}}$ and $T_{\mathbf{b}}$ are NOT
$d$-Hölder conjugate for any $d \in (0, 1)$ (across ALL orientation-preserving conjugacies, whether
or not fixing $0$). -/
theorem abc_not_holder_conjugate_of_not_eZero (P : AbCScaleDenom) {α : ℝ} (hα : Irrational α)
    {T : (ℕ → Bool) → SmoothCircleDiff}
    (hhat : ∀ a : ℕ → Bool, Tendsto (abcHatDiff P α a) atTop (𝓝 (T a)))
    {a b : ℕ → Bool} (hnot_e0 : ¬ TauCeti.eZero a b) :
    ¬ ∃ d ∈ Ioo (0 : ℝ) 1, AreConjugateIn (holderOrientPresHomeos d) (T a) (T b) := by
  rintro ⟨d, ⟨hd0, hd1⟩, hg_are⟩
  obtain ⟨g, hg_mem, hg_conj⟩ := (areConjugateIn_iff _ _ _).mp hg_are
  obtain ⟨-, C, hg_hold⟩ := (mem_holderOrientPresHomeos_iff d g).mp hg_mem
  have hSpecA := limitConjHomeo_spec P hα a (hhat a)
  have hSpecB := limitConjHomeo_spec P hα b (hhat b)
  let H_a := limitConjHomeo P hα a (hhat a)
  let H_b := limitConjHomeo P hα b (hhat b)
  have hHb_symm_conj : ⇑H_b.symm ∘ ⇑(T b) ∘ ⇑H_b = circleRotation α := by
    ext z; apply H_b.injective
    rw [comp_apply, Homeomorph.apply_symm_apply, ← hSpecB.2.2.1]
    dsimp only [H_b]
    simp only [comp_apply, Homeomorph.symm_apply_apply]
  let h₁ : UnitAddCircle ≃ₜ UnitAddCircle := g.trans H_a.symm
  have hh₁_conj : ⇑h₁ ∘ ⇑(T b) ∘ ⇑h₁.symm = circleRotation α := by
    ext z; apply H_a.injective
    simp only [h₁, comp_apply, Homeomorph.trans_apply, Homeomorph.symm_trans_apply,
      Homeomorph.symm_symm, Homeomorph.apply_symm_apply]
    have hgz : g (T b (g.symm (H_a z))) = T a (H_a z) := congrFun hg_conj (H_a z)
    rw [hgz, ← hSpecA.2.2.1]
    dsimp only [H_a]
    simp only [comp_apply, Homeomorph.symm_apply_apply]
  obtain ⟨β, hβ_eq⟩ :=
    (exists_rot_comp_of_conj_irrational_rotation hα hh₁_conj hHb_symm_conj).1
  have hg_lift_eq : ∀ u : ℝ,
      g (limitConjLift P b u : UnitAddCircle) =
        (limitConjLift P a (u + β) : UnitAddCircle) := by
    intro u
    rw [limitConjLift_coe P hα b (hhat b) u, limitConjLift_coe P hα a (hhat a) (u + β)]
    apply H_a.symm.injective
    have hu := congrFun hβ_eq (H_b (u : UnitAddCircle))
    simp only [h₁, comp_apply, Homeomorph.trans_apply, Homeomorph.symm_apply_apply] at hu
    rw [hu, circleRotation_coe, add_comm]
    dsimp only [H_a]
    exact (Homeomorph.symm_apply_apply _ _).symm
  let K₀ : ℕ := max 1 (max (⌈3 / d⌉₊ + 1) (⌈(C : ℝ)⌉₊ + 1))
  have hex_k : ∃ k ≥ K₀, a k ≠ b k := by
    by_contra! hall
    exact hnot_e0 (TauCeti.eZero_iff.mpr (eventually_atTop.mpr ⟨K₀, hall⟩))
  obtain ⟨k, hk_ge, hab_k⟩ := hex_k
  have hk1 : 1 ≤ k := (le_max_left 1 _).trans hk_ge
  obtain ⟨u₁, u₂, hu12, hst_b, hst_a⟩ := exists_stage_separation_interval P k hab_k.symm β
  set M_k := cumulLipFactor P k with hM_def
  set s_k := P.scale k with hs_def
  set q_k := P.q k with hq_def
  have hMk1 : 1 ≤ M_k := one_le_cumulLipFactor P k
  have hsk1 : (1 : ℝ) ≤ s_k := by exact_mod_cast P.one_le_scale k
  have hqk_pos : (0 : ℝ) < q_k := by exact_mod_cast P.one_le_q k
  have hqk1 : (1 : ℝ) ≤ q_k := by exact_mod_cast P.one_le_q k
  have h10_le_q : 10 * M_k * (s_k : ℝ) ≤ (q_k : ℝ) := ten_mul_cumulLipFactor_scale_le_q P hk1
  have hcum_b : cumulOrderIso P b (k + 1) u₂ - cumulOrderIso P b (k + 1) u₁ ≤
      9 * M_k / ((s_k : ℝ) * (q_k : ℝ) ^ (2 * k + 2)) := by
    simp only [cumulOrderIso, OrderIso.trans_apply]
    have hsm_u := (stageOrderIso P k (b k)).monotone hu12.le
    have hhi := (cumulOrderIso_biLipschitz P b k hsm_u).2
    rw [← hM_def] at hhi
    have hrew : 9 * stageParamT (k + 1) q_k / ((s_k : ℝ) * (q_k : ℝ)) =
        9 / ((s_k : ℝ) * (q_k : ℝ) ^ (2 * k + 2)) := by
      rw [stageParamT_def]
      have hexp : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [hexp, pow_succ (q_k : ℝ) (2 * k + 1)]
      field_simp [hqk_pos.ne', (show (0 : ℝ) < s_k by positivity).ne']
    calc cumulOrderIso P b k (stageOrderIso P k (b k) u₂) -
            cumulOrderIso P b k (stageOrderIso P k (b k) u₁)
        ≤ M_k * (stageOrderIso P k (b k) u₂ - stageOrderIso P k (b k) u₁) := hhi
      _ ≤ M_k * (9 * stageParamT (k + 1) q_k / ((s_k : ℝ) * (q_k : ℝ))) :=
          mul_le_mul_of_nonneg_left hst_b (zero_le_one.trans hMk1)
      _ = 9 * M_k / ((s_k : ℝ) * (q_k : ℝ) ^ (2 * k + 2)) := by rw [hrew]; ring
  have hcum_a : 1 / (5 * M_k * (s_k : ℝ) * (q_k : ℝ)) ≤
      cumulOrderIso P a (k + 1) (u₂ + β) - cumulOrderIso P a (k + 1) (u₁ + β) := by
    simp only [cumulOrderIso, OrderIso.trans_apply]
    have hsm_u := (stageOrderIso P k (a k)).monotone (add_le_add_left hu12.le β)
    have hlo := (cumulOrderIso_biLipschitz P a k hsm_u).1
    rw [← hM_def] at hlo
    calc 1 / (5 * M_k * (s_k : ℝ) * (q_k : ℝ))
        = M_k⁻¹ * (1 / (5 * (s_k : ℝ) * (q_k : ℝ))) := by
          field_simp [(zero_lt_one.trans_le hMk1).ne']
      _ ≤ M_k⁻¹ * (stageOrderIso P k (a k) (u₂ + β) - stageOrderIso P k (a k) (u₁ + β)) :=
          mul_le_mul_of_nonneg_left hst_a (inv_nonneg.mpr (zero_le_one.trans hMk1))
      _ ≤ cumulOrderIso P a k (stageOrderIso P k (a k) (u₂ + β)) -
            cumulOrderIso P a k (stageOrderIso P k (a k) (u₁ + β)) := hlo
  have hlim_b : limitConjLift P b u₂ - limitConjLift P b u₁ ≤
      10 * M_k / ((s_k : ℝ) * (q_k : ℝ) ^ (2 * k + 2)) := by
    have ht1 := (abs_le.mp (abs_limitConjLift_sub_cumulOrderIso_succ_le P b k u₂)).2
    have ht2 := (abs_le.mp (abs_limitConjLift_sub_cumulOrderIso_succ_le P b k u₁)).1
    rw [← hM_def, ← hs_def, ← hq_def] at ht1 ht2
    have htail_le : 1 / (64 * M_k * (s_k : ℝ) * (q_k : ℝ) ^ (2 * k + 2)) ≤
        (1 / 2 : ℝ) * M_k / ((s_k : ℝ) * (q_k : ℝ) ^ (2 * k + 2)) := by
      have hden_pos : 0 < (s_k : ℝ) * (q_k : ℝ) ^ (2 * k + 2) := by positivity
      have hM_pos : 0 < M_k := zero_lt_one.trans_le hMk1
      rw [div_le_div_iff₀ (by positivity) hden_pos]
      have h32 : (1 : ℝ) ≤ (1 / 2 : ℝ) * M_k * (64 * M_k) := by
        have : 1 ≤ M_k * M_k := one_le_mul_of_one_le_of_one_le hMk1 hMk1
        linarith
      calc 1 * ((s_k : ℝ) * (q_k : ℝ) ^ (2 * k + 2))
          ≤ ((1 / 2 : ℝ) * M_k * (64 * M_k)) * ((s_k : ℝ) * (q_k : ℝ) ^ (2 * k + 2)) :=
            mul_le_mul_of_nonneg_right h32 hden_pos.le
        _ = (1 / 2 : ℝ) * M_k * (64 * M_k * (s_k : ℝ) * (q_k : ℝ) ^ (2 * k + 2)) := by ring
    have hsum : 9 * M_k / ((s_k : ℝ) * (q_k : ℝ) ^ (2 * k + 2)) +
        2 * ((1 / 2 : ℝ) * M_k / ((s_k : ℝ) * (q_k : ℝ) ^ (2 * k + 2))) =
        10 * M_k / ((s_k : ℝ) * (q_k : ℝ) ^ (2 * k + 2)) := by ring
    linarith
  have hlim_a : 1 / (10 * M_k * (s_k : ℝ) * (q_k : ℝ)) ≤
      limitConjLift P a (u₂ + β) - limitConjLift P a (u₁ + β) := by
    have ht1 := (abs_le.mp (abs_limitConjLift_sub_cumulOrderIso_succ_le P a k (u₂ + β))).1
    have ht2 := (abs_le.mp (abs_limitConjLift_sub_cumulOrderIso_succ_le P a k (u₁ + β))).2
    rw [← hM_def, ← hs_def, ← hq_def] at ht1 ht2
    have htail_le : 1 / (64 * M_k * (s_k : ℝ) * (q_k : ℝ) ^ (2 * k + 2)) ≤
        1 / (20 * M_k * (s_k : ℝ) * (q_k : ℝ)) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hpow : (q_k : ℝ) ≤ (q_k : ℝ) ^ (2 * k + 2) := le_self_pow₀ hqk1 (by omega)
      have h1 : 20 * M_k * (s_k : ℝ) ≤ 64 * M_k * (s_k : ℝ) := by
        have : 0 ≤ M_k * (s_k : ℝ) := by positivity
        linarith
      exact mul_le_mul h1 hpow (by positivity) (by positivity)
    have hhalf : 1 / (5 * M_k * (s_k : ℝ) * (q_k : ℝ)) -
        2 * (1 / (20 * M_k * (s_k : ℝ) * (q_k : ℝ))) =
        1 / (10 * M_k * (s_k : ℝ) * (q_k : ℝ)) := by
      field_simp [(zero_lt_one.trans_le hMk1).ne', (show (0 : ℝ) < s_k by positivity).ne',
        hqk_pos.ne']
      ring
    linarith
  have hex_u2' : ∃ u₂' : ℝ, u₁ < u₂' ∧ u₂' ≤ u₂ ∧
      1 / (10 * M_k * (s_k : ℝ) * (q_k : ℝ)) ≤
        limitConjLift P a (u₂' + β) - limitConjLift P a (u₁ + β) ∧
      limitConjLift P a (u₂' + β) - limitConjLift P a (u₁ + β) ≤ 1 / 4 := by
    rcases le_or_gt (limitConjLift P a (u₂ + β) - limitConjLift P a (u₁ + β)) (1 / 4) with hle | hgt
    · exact ⟨u₂, hu12, le_rfl, hlim_a, hle⟩
    · let f_iv : ℝ → ℝ := fun u ↦ limitConjLift P a (u + β) - limitConjLift P a (u₁ + β)
      have hf_cont : Continuous f_iv :=
        ((continuous_limitConjLift P a).comp (continuous_id.add continuous_const)).sub
          continuous_const
      obtain ⟨u₂', ⟨hu_ge, hu_le⟩, hu_eq⟩ := intermediate_value_Icc hu12.le hf_cont.continuousOn
        ⟨by dsimp [f_iv]; norm_num, hgt.le⟩
      have hu_gt : u₁ < u₂' := lt_of_le_of_ne hu_ge fun h ↦ by
        rw [← h] at hu_eq; dsimp [f_iv] at hu_eq; norm_num at hu_eq
      have hlb : 1 / (10 * M_k * (s_k : ℝ) * (q_k : ℝ)) ≤ 1 / 4 := by
        refine one_div_le_one_div_of_le (by norm_num) ?_
        have h1 : (1 : ℝ) ≤ M_k * (s_k : ℝ) * (q_k : ℝ) :=
          one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hMk1 hsk1) hqk1
        linarith
      dsimp only [f_iv] at hu_eq
      exact ⟨u₂', hu_gt, hu_le, by linarith, by linarith⟩
  obtain ⟨u₂', hu1_lt, hu2'_le, ha_lo, ha_hi⟩ := hex_u2'
  have hb_pos : 0 < limitConjLift P b u₂' - limitConjLift P b u₁ :=
    sub_pos.mpr (strictMono_limitConjLift P hα b (hhat b) hu1_lt)
  have hb_hi : limitConjLift P b u₂' - limitConjLift P b u₁ ≤ ((q_k : ℝ)⁻¹) ^ (2 * k + 1) := by
    have hmono_b : limitConjLift P b u₂' ≤ limitConjLift P b u₂ :=
      (strictMono_limitConjLift P hα b (hhat b)).monotone hu2'_le
    have h10M : 10 * M_k ≤ (q_k : ℝ) * (s_k : ℝ) := by
      calc 10 * M_k = 10 * M_k * 1 := (mul_one _).symm
        _ ≤ 10 * M_k * (s_k : ℝ) := mul_le_mul_of_nonneg_left hsk1 (by positivity)
        _ ≤ (q_k : ℝ) := h10_le_q
        _ = (q_k : ℝ) * 1 := (mul_one _).symm
        _ ≤ (q_k : ℝ) * (s_k : ℝ) := mul_le_mul_of_nonneg_left hsk1 hqk_pos.le
    calc limitConjLift P b u₂' - limitConjLift P b u₁
        ≤ limitConjLift P b u₂ - limitConjLift P b u₁ := by linarith
      _ ≤ 10 * M_k / ((s_k : ℝ) * (q_k : ℝ) ^ (2 * k + 2)) := hlim_b
      _ ≤ ((q_k : ℝ) * (s_k : ℝ)) / ((s_k : ℝ) * (q_k : ℝ) ^ (2 * k + 2)) :=
          div_le_div_of_nonneg_right h10M (by positivity)
      _ = ((q_k : ℝ)⁻¹) ^ (2 * k + 1) := by
          rw [pow_succ (q_k : ℝ) (2 * k + 1), inv_pow]
          field_simp [hqk_pos.ne', (show (0 : ℝ) < s_k by positivity).ne']
  let x₁ : UnitAddCircle := (limitConjLift P b u₁ : UnitAddCircle)
  let x₂ : UnitAddCircle := (limitConjLift P b u₂' : UnitAddCircle)
  have hdist_x : dist x₁ x₂ ≤ ((q_k : ℝ)⁻¹) ^ (2 * k + 1) := by
    dsimp only [x₁, x₂]
    rw [dist_comm, dist_eq_norm, ← AddCircle.coe_sub]
    refine (UnitAddCircle.norm_coe_le_abs_add_int _ 0).trans ?_
    rw [Int.cast_zero, add_zero, abs_of_pos hb_pos]
    exact hb_hi
  have hdist_gx : ((q_k : ℝ)⁻¹) ^ 2 ≤ dist (g x₁) (g x₂) := by
    dsimp only [x₁, x₂]
    rw [hg_lift_eq u₁, hg_lift_eq u₂', dist_comm, dist_eq_norm, ← AddCircle.coe_sub]
    have ha_pos : 0 < limitConjLift P a (u₂' + β) - limitConjLift P a (u₁ + β) :=
      lt_of_lt_of_le (by positivity) ha_lo
    have hnorm_eq : ‖((limitConjLift P a (u₂' + β) - limitConjLift P a (u₁ + β) : ℝ) :
        UnitAddCircle)‖ = limitConjLift P a (u₂' + β) - limitConjLift P a (u₁ + β) := by
      rw [(AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr
        (by rw [abs_one, abs_of_pos ha_pos]; linarith), abs_of_pos ha_pos]
    rw [hnorm_eq]
    refine le_trans ?_ ha_lo
    rw [inv_pow, ← one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    calc 10 * M_k * (s_k : ℝ) * (q_k : ℝ) ≤ (q_k : ℝ) * (q_k : ℝ) :=
          mul_le_mul_of_nonneg_right h10_le_q hqk_pos.le
      _ = (q_k : ℝ) ^ 2 := (sq _).symm
  have hd_nn : (d.toNNReal : ℝ) = d := Real.coe_toNNReal d hd0.le
  have hhold_ineq := hg_hold.dist_le_of_le hdist_x
  rw [hd_nn] at hhold_ineq
  let u_inv : ℝ := (q_k : ℝ)⁻¹
  have hu_pos : 0 < u_inv := inv_pos.mpr hqk_pos
  have hu_le1 : u_inv ≤ 1 := inv_le_one_of_one_le₀ hqk1
  have hk_d : ⌈3 / d⌉₊ + 1 ≤ k := (le_max_left _ _).trans ((le_max_right 1 _).trans hk_ge)
  have h3_le : (3 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) * d := by
    have h1 : 3 / d < (k : ℝ) :=
      (Nat.le_ceil (3 / d)).trans_lt (by exact_mod_cast hk_d)
    have h2 : (3 : ℝ) < (k : ℝ) * d := (div_lt_iff₀ hd0).mp h1
    push_cast
    have hexp : (2 * (k : ℝ) + 1) * d = 2 * ((k : ℝ) * d) + d := by ring
    linarith
  have hrpow_le : (u_inv ^ (2 * k + 1)) ^ d ≤ u_inv ^ 3 := by
    calc (u_inv ^ (2 * k + 1)) ^ d
        = (u_inv ^ ((2 * k + 1 : ℕ) : ℝ)) ^ d := by rw [Real.rpow_natCast]
      _ = u_inv ^ (((2 * k + 1 : ℕ) : ℝ) * d) := (Real.rpow_mul hu_pos.le _ _).symm
      _ ≤ u_inv ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hu_pos hu_le1 h3_le
      _ = u_inv ^ 3 := by rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hC_bound : u_inv ^ 2 ≤ (C : ℝ) * u_inv ^ 3 :=
    hdist_gx.trans (hhold_ineq.trans (mul_le_mul_of_nonneg_left hrpow_le C.coe_nonneg))
  have hqk_le_C : (q_k : ℝ) ≤ (C : ℝ) := by
    have hm := mul_le_mul_of_nonneg_right hC_bound (pow_pos hqk_pos 3).le
    have hlhs : u_inv ^ 2 * (q_k : ℝ) ^ 3 = (q_k : ℝ) := by
      dsimp [u_inv]; field_simp [hqk_pos.ne']
    have hrhs : (C : ℝ) * u_inv ^ 3 * (q_k : ℝ) ^ 3 = (C : ℝ) := by
      dsimp [u_inv]; field_simp [hqk_pos.ne']
    linarith
  have hk_C : ⌈(C : ℝ)⌉₊ + 1 ≤ k := (le_max_right _ _).trans ((le_max_right 1 _).trans hk_ge)
  have hC_lt_k : (C : ℝ) < (k : ℝ) :=
    (Nat.le_ceil (C : ℝ)).trans_lt (by exact_mod_cast hk_C)
  have hk_le_qk : (k : ℝ) ≤ (q_k : ℝ) := by
    have hk_nat : k ≤ q_k :=
      Nat.lt_two_pow_self.le.trans
        ((Nat.le_mul_of_pos_left _ (by norm_num)).trans (P.ge_mul_two_pow k))
    exact Nat.cast_le.mpr hk_nat
  linarith

end PropertyR2

section MainPropositionAndTheorems

/-- **Proposition 3.1 (`prop:Main`)**: for every Liouville number $\alpha \in \mathbb{R}$, there
exists a continuous injective map $\Psi : \{0, 1\}^\mathbb{N} \to \mathcal{H}^\infty_\alpha$
satisfying properties `(R1)` and `(R2)`. -/
theorem prop_main {α : ℝ} (hα : Liouville α) :
    ∃ Ψ : (ℕ → Bool) → HInftyAlpha α,
      Continuous Ψ ∧
      Injective Ψ ∧
      (∀ a b : ℕ → Bool,
        TauCeti.eZero a b → AreConjugateIn smoothOrientPresDiffeos (Ψ a).1 (Ψ b).1) ∧
      (∀ a b : ℕ → Bool,
        ¬ TauCeti.eZero a b →
          ¬ ∃ d ∈ Ioo (0 : ℝ) 1, AreConjugateIn (holderOrientPresHomeos d) (Ψ a).1 (Ψ b).1) := by
  obtain ⟨-, T, -, hhat, hrot, -, hcont⟩ := lem_conv_liouville hα
  let D := buildLiouvilleAbCData hα
  let Ψ : (ℕ → Bool) → HInftyAlpha α := fun a ↦ ⟨T a, hrot a⟩
  have hΨ_cont : Continuous Ψ := hcont.subtype_mk hrot
  have hT_inj : Injective T := abc_limit_injective D.singularDenom hα.irrational hhat
  have hΨ_inj : Injective Ψ := fun a b h ↦ hT_inj (congrArg Subtype.val h)
  exact ⟨Ψ, hΨ_cont, hΨ_inj,
    fun a b he0 ↦ abc_areConjugateIn_smooth_of_eZero D.singularDenom α hhat he0,
    fun a b hne0 ↦ abc_not_holder_conjugate_of_not_eZero D.singularDenom hα.irrational hhat hne0⟩

/-- **Corollary 3.2 (Section 3, concrete form)**: for every Liouville number $\alpha$ and every
regularity class $\mathcal{D}$ from Hölder to $C^\infty$, there is a continuous reduction from
$E_0$ to $\mathcal{D}$-conjugacy on $\mathcal{H}^\infty_\alpha$ (and hence also on
`SmoothCircleDiff`). -/
theorem cor_3_2 {α : ℝ} (hα : Liouville α) {D : Set (UnitAddCircle ≃ₜ UnitAddCircle)}
    (hD : IsRegularityFromHolderToSmooth D) :
    IsContinuousReduction (fun a b : ℕ → Bool ↦ TauCeti.eZero a b)
        (fun S T : HInftyAlpha α ↦ AreConjugateIn D S.1 T.1) ∧
      IsContinuousReduction (fun a b : ℕ → Bool ↦ TauCeti.eZero a b) (AreConjugateIn D) := by
  obtain ⟨Ψ, hΨ, -, hR1, hR2⟩ := prop_main hα
  exact ⟨cor_continuous_reduction_alpha hD hΨ hR1 hR2, cor_continuous_reduction hD hΨ hR1 hR2⟩

/-- **Theorem 3.3 (Section 3, concrete form)**: for every Liouville number $\alpha$ and every
regularity class $\mathcal{D}$ from Hölder to $C^\infty$, there is no complete numerical Borel
invariant for $\mathcal{D}$-conjugacy on $\mathcal{H}^\infty_\alpha$. -/
theorem thm_3_3 {α : ℝ} (hα : Liouville α) {D : Set (UnitAddCircle ≃ₜ UnitAddCircle)}
    (hD : IsRegularityFromHolderToSmooth D) :
    HasNoCompleteNumericalBorelInvariant
      (fun S T : HInftyAlpha α ↦ AreConjugateIn D S.1 T.1) := by
  obtain ⟨Ψ, hΨ, -, hR1, hR2⟩ := prop_main hα
  exact thm_no_complete_invariant_alpha hD hΨ hR1 hR2

/-- **Main Theorem A (`theo:A`)**: for every regularity class $\mathcal{D}$ from Hölder to
$C^\infty$, there is no complete numerical Borel invariant for $\mathcal{D}$-conjugacy on the
Polish space $\mathcal{H}^\infty$ (`SmoothCircleDiff`) of orientation-preserving smooth circle
diffeomorphisms. -/
theorem main_theorem_A {D : Set (UnitAddCircle ≃ₜ UnitAddCircle)}
    (hD : IsRegularityFromHolderToSmooth D) :
    HasNoCompleteNumericalBorelInvariant (AreConjugateIn D) := by
  have hα : Liouville (liouvilleNumber 2) := liouville_liouvilleNumber (m := 2) le_rfl
  obtain ⟨Ψ, hΨ, -, hR1, hR2⟩ := prop_main hα
  exact thm_A_abstract hD hΨ hR1 hR2

/-- Non-smoothness formulation of Main Theorem A (`theo:A`) for conjugacy groups $\mathcal{D}$ from
Hölder to $C^\infty$ (`¬ (conjSetoid D hG).IsSmooth`). -/
theorem main_theorem_A_not_isSmooth {D : Set (UnitAddCircle ≃ₜ UnitAddCircle)}
    (hD : IsRegularityFromHolderToSmooth D) (hG : IsConjugacyGroup D) :
    ¬ (conjSetoid D hG).IsSmooth := by
  have hα : Liouville (liouvilleNumber 2) := liouville_liouvilleNumber (m := 2) le_rfl
  obtain ⟨Ψ, hΨ, -, hR1, hR2⟩ := prop_main hα
  exact thm_A_not_isSmooth_abstract hD hG hΨ hR1 hR2

/-- Explicit specialization of Main Theorem A to smooth ($C^\infty$) conjugacy on
`SmoothCircleDiff` (title theorem of `arXiv:2209.02137`). -/
theorem no_complete_numerical_invariant_smooth_conjugacy :
    HasNoCompleteNumericalBorelInvariant (AreConjugateIn smoothOrientPresDiffeos) :=
  main_theorem_A isRegularityFromHolderToSmooth_smoothOrientPresDiffeos

end MainPropositionAndTheorems

end Papers.arxiv_2209_02137
