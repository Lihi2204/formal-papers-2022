module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronen Shaltiel and Emanuele Viola, "On
   Hardness Assumptions Needed for "Extreme High-End" PRGs and Fast Derandomization",
   lipics-itcs-2022-116, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.116. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_itcs_2022_116.Definitions

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

/-!
# Fixing Cost Upper Bound, Random Construction Lower Bound, and PEG Seed-Length Impossibility

This module proves the first main suite of theorems of Shaltiel and Viola (ITCS 2022):

* **Theorem 11** (`theorem11_prg`, `theorem11_peg`): Any black-box `ρ`-hard-function `⇒` `ε`-PRG
  (or `(k, ε)`-PEG with `r ≤ k`) proof `(Con, Red)` with `a ≤ ν * 2^ℓ`, `ε < 1 - 2^(r - m)`,
  `ρ ≥ 0.51`, and `q ≤ 2^ℓ` satisfies `Fix_j(Con) ≤ a + j * (log₂ q + 9) ≤ a + j * (ℓ + 9)` for
  every `j ≤ ν * 2^ℓ / ℓ`.
* **Theorem 14** (`theorem14_peg_seed_lower_bound`): Any black-box `ρ`-hard-function `⇒`
  `(k, ε)`-PEG proof with `r < k`, `a ≤ ν * 2^ℓ`, `ε < 1 - 2^(r - m)`, `ρ ≥ 0.51`, and `q ≤ 2^ℓ`
  must satisfy `r ≥ ℓ - log₂ ℓ - 21`.
* **Theorem 12** (`theorem12_random_con_fixCost`, `theorem12_random_con_no_prg_reduction`):
  Quantitative formalization of the random-construction lower bound on `Fix_j(Con)` and the
  resulting unlikelihood that a random construction admits a black-box PRG reduction with
  `q ≤ 2^ℓ`.
* **Boundary counterexamples** (`theorem11_boundary_counterexample`,
  `theorem14_boundary_counterexample`): Witnessing that the strict inequality `ε < 1 - 2^(r - m)`
  is sharp at the exact boundary `ε = 1 - 2^(r - m)` under the non-strict `≤` in Definitions 1
  and 13.
-/

public section

namespace Papers.lipics_itcs_2022_116

open Cslib Finset Real

/-! ### Elementary Fair-Coin Hoeffding Bound -/

private theorem sinh_le_mul_cosh {u : ℝ} (hu : 0 ≤ u) : Real.sinh u ≤ u * Real.cosh u := by
  let g : ℝ → ℝ := fun t => t * Real.cosh t - Real.sinh t
  have hderiv : ∀ t, HasDerivAt g (t * Real.sinh t) t := by
    intro t
    have h1 : HasDerivAt (fun s => s * Real.cosh s) (1 * Real.cosh t + t * Real.sinh t) t :=
      (hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)
    have h2 : HasDerivAt Real.sinh (Real.cosh t) t := Real.hasDerivAt_sinh t
    have h3 : HasDerivAt (fun s => s * Real.cosh s - Real.sinh s)
        ((1 * Real.cosh t + t * Real.sinh t) - Real.cosh t) t := h1.sub h2
    have hval : (1 * Real.cosh t + t * Real.sinh t) - Real.cosh t = t * Real.sinh t := by ring
    rwa [hval] at h3
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t _ => (hderiv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hderiv t).deriv]
      exact mul_nonneg ht.le (Real.sinh_nonneg_iff.mpr ht.le)
  have h0 : g 0 ≤ g u := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hu hu
  simp only [g, zero_mul, Real.sinh_zero, sub_zero] at h0
  linarith

private theorem cosh_le_exp_half_sq {u : ℝ} (hu : 0 ≤ u) :
    Real.cosh u ≤ Real.exp (u ^ 2 / 2) := by
  let g : ℝ → ℝ := fun t => t ^ 2 / 2 - Real.log (Real.cosh t)
  have hcosh_pos : ∀ t : ℝ, 0 < Real.cosh t := Real.cosh_pos
  have hderiv : ∀ t, HasDerivAt g (t - Real.sinh t / Real.cosh t) t := by
    intro t
    have h1 : HasDerivAt (fun s => s ^ 2 / 2) t t := by
      have := (hasDerivAt_pow 2 t).div_const 2
      simpa [mul_div_cancel_left₀] using this
    have h2 : HasDerivAt (fun s => Real.log (Real.cosh s)) (Real.sinh t / Real.cosh t) t :=
      (Real.hasDerivAt_cosh t).log (hcosh_pos t).ne'
    exact h1.sub h2
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t _ => (hderiv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hderiv t).deriv]
      rw [sub_nonneg, div_le_iff₀ (hcosh_pos t)]
      exact sinh_le_mul_cosh ht.le
  have h0 : g 0 ≤ g u := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hu hu
  simp only [g, zero_pow (by norm_num : 2 ≠ 0), zero_div, Real.cosh_zero, Real.log_one,
    sub_zero] at h0
  have hlog : Real.log (Real.cosh u) ≤ u ^ 2 / 2 := by linarith
  calc Real.cosh u = Real.exp (Real.log (Real.cosh u)) := (Real.exp_log (hcosh_pos u)).symm
    _ ≤ Real.exp (u ^ 2 / 2) := Real.exp_le_exp.mpr hlog

/-- Number of Boolean functions on `ℓ` bits agreeing with a fixed function `c` on at least
`(1/2 + δ) * 2^ℓ` inputs is at most `2^(2^ℓ) * exp(-2 δ^2 * 2^ℓ)`. -/
theorem card_agree_ge_le_hoeffding {ℓ : ℕ} (c : BooleanFunction ℓ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ((Finset.univ.filter (fun f : BooleanFunction ℓ =>
        (1 / 2 + δ) * (2 : ℝ) ^ ℓ ≤
          ((Finset.univ.filter (fun x : BitString ℓ => f x = c x)).card : ℝ))).card : ℝ) ≤
      (2 : ℝ) ^ (2 ^ ℓ) * Real.exp (-2 * δ ^ 2 * (2 : ℝ) ^ ℓ) := by
  set N : ℕ := 2 ^ ℓ
  set t : ℝ := 4 * δ
  have ht : 0 ≤ t := by positivity
  let S : Finset (BooleanFunction ℓ) :=
    Finset.univ.filter (fun f : BooleanFunction ℓ =>
      (1 / 2 + δ) * (2 : ℝ) ^ ℓ ≤
        ((Finset.univ.filter (fun x : BitString ℓ => f x = c x)).card : ℝ))
  have hN_cast : (N : ℝ) = (2 : ℝ) ^ ℓ := by simp [N]
  have hcard_bs : Fintype.card (BitString ℓ) = N := by rw [card_bitString]
  have hmgf : ∑ f : BooleanFunction ℓ,
      Real.exp (t * ((Finset.univ.filter (fun x : BitString ℓ => f x = c x)).card : ℝ)) =
      (1 + Real.exp t) ^ N := by
    have hprod : (∏ x : BitString ℓ,
        ∑ b : Bool, Real.exp (if b = c x then t else 0)) =
        ∑ f : BitString ℓ → Bool, ∏ x : BitString ℓ,
          Real.exp (if f x = c x then t else 0) :=
      Fintype.prod_sum (fun x b => Real.exp (if b = c x then t else 0))
    have hlhs : (∏ x : BitString ℓ,
        ∑ b : Bool, Real.exp (if b = c x then t else 0)) = (1 + Real.exp t) ^ N := by
      have hterm : ∀ x : BitString ℓ,
          ∑ b : Bool, Real.exp (if b = c x then t else 0) = 1 + Real.exp t := by
        intro x
        cases c x <;> simp [add_comm]
      rw [Finset.prod_congr rfl fun x _ => hterm x, Finset.prod_const, Finset.card_univ, hcard_bs]
    rw [← hlhs, hprod]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Real.exp_sum]
    congr 1
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_comm]
  have hmarkov : (S.card : ℝ) * Real.exp (t * ((1 / 2 + δ) * (N : ℝ))) ≤ (1 + Real.exp t) ^ N := by
    rw [← hmgf]
    calc (S.card : ℝ) * Real.exp (t * ((1 / 2 + δ) * (N : ℝ)))
        = ∑ _f ∈ S, Real.exp (t * ((1 / 2 + δ) * (N : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ f ∈ S,
            Real.exp (t * ((Finset.univ.filter (fun x : BitString ℓ => f x = c x)).card : ℝ)) := by
            refine Finset.sum_le_sum fun f hf => Real.exp_le_exp.mpr ?_
            have hmem := (Finset.mem_filter.mp hf).2
            rw [← hN_cast] at hmem
            exact mul_le_mul_of_nonneg_left hmem ht
      _ ≤ ∑ f : BooleanFunction ℓ,
            Real.exp (t * ((Finset.univ.filter (fun x : BitString ℓ => f x = c x)).card : ℝ)) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le
  have hstep : (1 + Real.exp t) * Real.exp (-(t * (1 / 2 + δ))) ≤
      2 * Real.exp (-2 * δ ^ 2) := by
    have hcosh_eq : (1 + Real.exp t) * Real.exp (-(t / 2)) = 2 * Real.cosh (t / 2) := by
      rw [Real.cosh_eq]
      have h1 : Real.exp t * Real.exp (-(t / 2)) = Real.exp (t / 2) := by
        rw [← Real.exp_add]; ring_nf
      rw [add_mul, one_mul, h1]
      ring
    have hsplit : Real.exp (-(t * (1 / 2 + δ))) =
        Real.exp (-(t / 2)) * Real.exp (-(t * δ)) := by
      rw [← Real.exp_add]; ring_nf
    rw [hsplit, ← mul_assoc, hcosh_eq]
    have hle : Real.cosh (t / 2) ≤ Real.exp ((t / 2) ^ 2 / 2) :=
      cosh_le_exp_half_sq (by positivity)
    calc 2 * Real.cosh (t / 2) * Real.exp (-(t * δ))
        ≤ 2 * Real.exp ((t / 2) ^ 2 / 2) * Real.exp (-(t * δ)) := by
          gcongr
      _ = 2 * Real.exp (-2 * δ ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          simp only [t]
          ring
  have hpow_le : ((1 + Real.exp t) * Real.exp (-(t * (1 / 2 + δ)))) ^ N ≤
      (2 * Real.exp (-2 * δ ^ 2)) ^ N :=
    pow_le_pow_left₀ (by positivity) hstep N
  have hdiv : (S.card : ℝ) ≤ (1 + Real.exp t) ^ N * Real.exp (-(t * ((1 / 2 + δ) * (N : ℝ)))) := by
    have hpos : 0 < Real.exp (t * ((1 / 2 + δ) * (N : ℝ))) := Real.exp_pos _
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ hpos]
    exact hmarkov
  have hfinal : (S.card : ℝ) ≤ (2 : ℝ) ^ N * Real.exp (-2 * δ ^ 2 * (N : ℝ)) := by
    calc (S.card : ℝ)
        ≤ (1 + Real.exp t) ^ N * Real.exp (-(t * ((1 / 2 + δ) * (N : ℝ)))) := hdiv
      _ = ((1 + Real.exp t) * Real.exp (-(t * (1 / 2 + δ)))) ^ N := by
          rw [mul_pow, ← Real.exp_nat_mul]
          congr 2
          ring
      _ ≤ (2 * Real.exp (-2 * δ ^ 2)) ^ N := hpow_le
      _ = (2 : ℝ) ^ N * Real.exp (-2 * δ ^ 2 * (N : ℝ)) := by
          rw [mul_pow, ← Real.exp_nat_mul]
          congr 2
          ring
  simpa only [S, N, hN_cast] using hfinal

/-! ### Theorem 11: Fixing-Cost Upper Bound for Black-Box PRG and PEG Proofs -/

/-- Universal constant `ν = 10⁻⁶` used in Theorems 11 and 14. -/
@[expose] noncomputable def theorem11Nu : ℝ := (1 : ℝ) / 1000000

/-- Value of `theorem11Nu`. -/
theorem theorem11Nu_eq : theorem11Nu = (1 : ℝ) / 1000000 := rfl

/-- Core fixing-cost upper bound driven purely by the image-indicator oracle `imageIndicator`.
This unifies Theorem 11 for PRGs and Theorem 11 / Theorem 14 for PEGs. -/
theorem theorem11_core {ℓ r m a q j : ℕ} {ρ : ℝ}
    (Con : BooleanFunction ℓ → (BitString r → BitString m))
    (Red : BitString ℓ → BitString a → DecisionTree (BitString m) Bool)
    (hRed : ∀ f : BooleanFunction ℓ, ∃ α : BitString a,
      RhoHardFnBreaks (fun x => (Red x α).eval (imageIndicator (Con f))) f ρ)
    (hq_bound : MakesAtMostQueries Red q)
    (ha : (a : ℝ) ≤ theorem11Nu * (2 : ℝ) ^ ℓ)
    (hρ : (51 : ℝ) / 100 ≤ ρ)
    (hq_le : q ≤ 2 ^ ℓ)
    (hj : (j : ℝ) ≤ theorem11Nu * (2 : ℝ) ^ ℓ / (ℓ : ℝ)) :
    CanFixWithCost Con j ((a : ℝ) + (j : ℝ) * (Real.logb 2 (q : ℝ) + 9)) ∧
      (1 ≤ j → 1 ≤ q) := by
  by_cases hj0 : j = 0
  · subst hj0
    refine ⟨⟨∅, rfl, ?_⟩, fun h => by omega⟩
    have hfp : fixProb Con (∅ : Finset (BitString m)) = 1 := by
      rw [fixProb_eq]
      have hfilt : (Finset.univ.filter
          (fun F : BooleanFunction ℓ => (∅ : Finset (BitString m)) ⊆ imageSet (Con F))).card =
          2 ^ (2 ^ ℓ) := by
        rw [Finset.filter_true_of_mem (fun _ _ => Finset.empty_subset _), Finset.card_univ,
          card_booleanFunction]
      rw [hfilt]
      have hpos : (2 : ℝ) ^ (2 ^ ℓ) ≠ 0 := by positivity
      simp [hpos]
    rw [hfp]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (Nat.cast_nonneg a))
  have hj_pos : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
  have hℓ_pos : 1 ≤ ℓ := by
    by_contra hℓ0
    push Not at hℓ0
    have hℓeq : ℓ = 0 := by omega
    subst hℓeq
    simp only [Nat.cast_zero, div_zero] at hj
    have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_pos
    linarith
  have hℓ_real : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ_pos
  have htwo_pow_ge : (1000000 : ℝ) ≤ (2 : ℝ) ^ ℓ := by
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_pos
    have hdiv : (1 : ℝ) ≤ theorem11Nu * (2 : ℝ) ^ ℓ / (ℓ : ℝ) := hj1.trans hj
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (ℓ : ℝ))] at hdiv
    unfold theorem11Nu at hdiv
    linarith
  -- Step 1: Pigeonhole over advice α ∈ {0,1}^a.
  choose adviceOf hadvice using hRed
  have hsum_adv : ∑ α : BitString a,
      (Finset.univ.filter (fun f : BooleanFunction ℓ => adviceOf f = α)).card = 2 ^ (2 ^ ℓ) := by
    have hpart := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (BooleanFunction ℓ)))
      (t := (Finset.univ : Finset (BitString a)))
      (f := adviceOf) (fun _ _ => Finset.mem_univ _)
    have hcard_fn : (Finset.univ : Finset (BooleanFunction ℓ)).card = 2 ^ (2 ^ ℓ) := by
      rw [Finset.card_univ, card_booleanFunction]
    omega
  have hex_adv : ∃ α₀ : BitString a,
      (2 : ℝ) ^ (2 ^ ℓ) / (2 : ℝ) ^ a ≤
        ((Finset.univ.filter (fun f : BooleanFunction ℓ => adviceOf f = α₀)).card : ℝ) := by
    by_contra hnone
    push Not at hnone
    have hlt : ∑ α : BitString a,
        ((Finset.univ.filter (fun f : BooleanFunction ℓ => adviceOf f = α)).card : ℝ) <
        ∑ _α : BitString a, (2 : ℝ) ^ (2 ^ ℓ) / (2 : ℝ) ^ a := by
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun α _ => hnone α
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    have hcard_a : ((Finset.univ : Finset (BitString a)).card : ℝ) = (2 : ℝ) ^ a := by
      rw [Finset.card_univ, card_bitString]
      norm_cast
    rw [hcard_a, mul_div_cancel₀ _ (by positivity : (2 : ℝ) ^ a ≠ 0)] at hlt
    have hsum_real : ∑ α : BitString a,
        ((Finset.univ.filter (fun f : BooleanFunction ℓ => adviceOf f = α)).card : ℝ) =
        (2 : ℝ) ^ (2 ^ ℓ) := by exact_mod_cast hsum_adv
    linarith
  obtain ⟨α₀, hα₀⟩ := hex_adv
  let S₀ : Finset (BooleanFunction ℓ) :=
    Finset.univ.filter (fun f : BooleanFunction ℓ => adviceOf f = α₀)
  let T : BitString ℓ → DecisionTree (BitString m) Bool := fun x => Red x α₀
  -- Step 2: Greedy peeling step from i to i + 1.
  have hstep : ∀ (i : ℕ), i < j → ∀ (Z : Finset (BitString m)), Z.card = i →
      0 < (2 : ℝ) ^ a * (400 * (q : ℝ)) ^ i →
      (2 : ℝ) ^ (2 ^ ℓ) / ((2 : ℝ) ^ a * (400 * (q : ℝ)) ^ i) ≤
        ((S₀.filter (fun f => Z ⊆ imageSet (Con f))).card : ℝ) →
      1 ≤ q ∧ ∃ z ∉ Z,
        (2 : ℝ) ^ (2 ^ ℓ) / ((2 : ℝ) ^ a * (400 * (q : ℝ)) ^ (i + 1)) ≤
          ((S₀.filter (fun f => insert z Z ⊆ imageSet (Con f))).card : ℝ) := by
    intro i hi Z _hZcard hdenom_pos hSZ_ge
    let SZ : Finset (BooleanFunction ℓ) := S₀.filter (fun f => Z ⊆ imageSet (Con f))
    let DZ : BooleanFunction m := fun z => decide (z ∈ Z)
    let cZ : BooleanFunction ℓ := fun x => (T x).eval DZ
    let QZ : BitString ℓ → Finset (BitString m) := fun x => (T x).queries DZ \ Z
    have hSZ_pos_lower : 2 * ((2 : ℝ) ^ (2 ^ ℓ) * Real.exp (-2 * ((1 : ℝ) / 200) ^ 2 *
        (2 : ℝ) ^ ℓ)) ≤ (SZ.card : ℝ) := by
      have hq_cast : (400 * (q : ℝ)) ≤ (2 : ℝ) ^ (ℓ + 9) := by
        have h1 : (q : ℝ) ≤ (2 : ℝ) ^ ℓ := by exact_mod_cast hq_le
        calc 400 * (q : ℝ) ≤ 512 * (2 : ℝ) ^ ℓ := by linarith
          _ = (2 : ℝ) ^ 9 * (2 : ℝ) ^ ℓ := by norm_num
          _ = (2 : ℝ) ^ (ℓ + 9) := by rw [← pow_add, add_comm]
      have hdenom_le : (2 : ℝ) ^ a * (400 * (q : ℝ)) ^ i ≤
          (2 : ℝ) ^ ((a : ℝ) + (i : ℝ) * ((ℓ : ℝ) + 9)) := by
        have hpow_i : (400 * (q : ℝ)) ^ i ≤ ((2 : ℝ) ^ (ℓ + 9)) ^ i :=
          pow_le_pow_left₀ (by positivity) hq_cast i
        have hmul : (2 : ℝ) ^ a * (400 * (q : ℝ)) ^ i ≤
            (2 : ℝ) ^ a * ((2 : ℝ) ^ (ℓ + 9)) ^ i :=
          mul_le_mul_of_nonneg_left hpow_i (by positivity)
        refine hmul.trans_eq ?_
        rw [← pow_mul, ← pow_add, ← Real.rpow_natCast]
        congr 1
        push_cast
        ring
      have hnu_pos : 0 < theorem11Nu := by unfold theorem11Nu; norm_num
      have hexp_le : (a : ℝ) + (i : ℝ) * ((ℓ : ℝ) + 9) ≤ 11 * theorem11Nu * (2 : ℝ) ^ ℓ := by
        have hi_le : (i : ℝ) ≤ theorem11Nu * (2 : ℝ) ^ ℓ / (ℓ : ℝ) := by
          have : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hi.le
          exact this.trans hj
        have hprod : (i : ℝ) * ((ℓ : ℝ) + 9) ≤
            (theorem11Nu * (2 : ℝ) ^ ℓ / (ℓ : ℝ)) * ((ℓ : ℝ) + 9) :=
          mul_le_mul_of_nonneg_right hi_le (by positivity)
        have hdiv_le : (theorem11Nu * (2 : ℝ) ^ ℓ / (ℓ : ℝ)) * ((ℓ : ℝ) + 9) ≤
            10 * theorem11Nu * (2 : ℝ) ^ ℓ := by
          have h9 : (ℓ : ℝ) + 9 ≤ 10 * (ℓ : ℝ) := by linarith
          have h1 : (theorem11Nu * (2 : ℝ) ^ ℓ / (ℓ : ℝ)) * ((ℓ : ℝ) + 9) ≤
              (theorem11Nu * (2 : ℝ) ^ ℓ / (ℓ : ℝ)) * (10 * (ℓ : ℝ)) :=
            mul_le_mul_of_nonneg_left h9 (by positivity)
          refine h1.trans_eq ?_
          field_simp [show (ℓ : ℝ) ≠ 0 by positivity]
        linarith
      have hlog2_lt : Real.log 2 < 1 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]
        linarith [Real.exp_one_gt_d9]
      have h2_mul_denom : 2 * ((2 : ℝ) ^ a * (400 * (q : ℝ)) ^ i) ≤
          Real.exp (2 * ((1 : ℝ) / 200) ^ 2 * (2 : ℝ) ^ ℓ) := by
        have hstep1 : 2 * ((2 : ℝ) ^ a * (400 * (q : ℝ)) ^ i) ≤
            (2 : ℝ) ^ (1 + 11 * theorem11Nu * (2 : ℝ) ^ ℓ) := by
          have h2a : (2 : ℝ) ^ a * (400 * (q : ℝ)) ^ i ≤
              (2 : ℝ) ^ (11 * theorem11Nu * (2 : ℝ) ^ ℓ) :=
            hdenom_le.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le)
          calc 2 * ((2 : ℝ) ^ a * (400 * (q : ℝ)) ^ i)
              ≤ 2 * (2 : ℝ) ^ (11 * theorem11Nu * (2 : ℝ) ^ ℓ) := by linarith
            _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (11 * theorem11Nu * (2 : ℝ) ^ ℓ) := by simp
            _ = (2 : ℝ) ^ (1 + 11 * theorem11Nu * (2 : ℝ) ^ ℓ) :=
                (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
        refine hstep1.trans ?_
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        apply Real.exp_le_exp.mpr
        have h1 : Real.log 2 * (1 + 11 * theorem11Nu * (2 : ℝ) ^ ℓ) ≤
            1 * (1 + 11 * theorem11Nu * (2 : ℝ) ^ ℓ) := by
          have hnn : 0 ≤ 1 + 11 * theorem11Nu * (2 : ℝ) ^ ℓ := by positivity
          exact mul_le_mul_of_nonneg_right hlog2_lt.le hnn
        unfold theorem11Nu at h1 ⊢
        linarith
      have hexp_inv : 2 * Real.exp (-2 * ((1 : ℝ) / 200) ^ 2 * (2 : ℝ) ^ ℓ) ≤
          1 / ((2 : ℝ) ^ a * (400 * (q : ℝ)) ^ i) := by
        have hepos : 0 < Real.exp (2 * ((1 : ℝ) / 200) ^ 2 * (2 : ℝ) ^ ℓ) := Real.exp_pos _
        have hneg : Real.exp (-2 * ((1 : ℝ) / 200) ^ 2 * (2 : ℝ) ^ ℓ) =
            (Real.exp (2 * ((1 : ℝ) / 200) ^ 2 * (2 : ℝ) ^ ℓ))⁻¹ := by
          rw [← Real.exp_neg]; congr 1; ring
        rw [hneg, ← div_eq_mul_inv, div_le_div_iff₀ hepos hdenom_pos]
        linarith
      calc 2 * ((2 : ℝ) ^ (2 ^ ℓ) * Real.exp (-2 * ((1 : ℝ) / 200) ^ 2 * (2 : ℝ) ^ ℓ))
          = (2 : ℝ) ^ (2 ^ ℓ) * (2 * Real.exp (-2 * ((1 : ℝ) / 200) ^ 2 * (2 : ℝ) ^ ℓ)) := by
            ring
        _ ≤ (2 : ℝ) ^ (2 ^ ℓ) * (1 / ((2 : ℝ) ^ a * (400 * (q : ℝ)) ^ i)) := by
            gcongr
        _ = (2 : ℝ) ^ (2 ^ ℓ) / ((2 : ℝ) ^ a * (400 * (q : ℝ)) ^ i) := by ring
        _ ≤ (SZ.card : ℝ) := hSZ_ge
    have hSZ_pos : (0 : ℝ) < (SZ.card : ℝ) := lt_of_lt_of_le (by positivity) hSZ_pos_lower
    let hits : BooleanFunction ℓ → Finset (BitString ℓ) := fun f =>
      Finset.univ.filter (fun x : BitString ℓ => (QZ x ∩ imageSet (Con f)).Nonempty)
    let good : Finset (BooleanFunction ℓ) :=
      SZ.filter (fun f => (1 : ℝ) / 200 * (2 : ℝ) ^ ℓ ≤ ((hits f).card : ℝ))
    let bad : Finset (BooleanFunction ℓ) :=
      SZ.filter (fun f => ¬ ((1 : ℝ) / 200 * (2 : ℝ) ^ ℓ ≤ ((hits f).card : ℝ)))
    have hbad_sub : bad ⊆ Finset.univ.filter (fun f : BooleanFunction ℓ =>
        (1 / 2 + (1 : ℝ) / 200) * (2 : ℝ) ^ ℓ ≤
          ((Finset.univ.filter (fun x : BitString ℓ => f x = cZ x)).card : ℝ)) := by
      intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hf_SZ : f ∈ SZ := (Finset.mem_filter.mp hf).1
      have hf_lt : ((hits f).card : ℝ) < (1 : ℝ) / 200 * (2 : ℝ) ^ ℓ :=
        lt_of_not_ge (Finset.mem_filter.mp hf).2
      have hf_S₀ : f ∈ S₀ := (Finset.mem_filter.mp hf_SZ).1
      have hZ_sub : Z ⊆ imageSet (Con f) := (Finset.mem_filter.mp hf_SZ).2
      have hadv_eq : adviceOf f = α₀ := (Finset.mem_filter.mp hf_S₀).2
      have hbreak : RhoHardFnBreaks (fun x => (T x).eval (imageIndicator (Con f))) f ρ := by
        simpa [T, hadv_eq] using hadvice f
      rw [rhoHardFnBreaks_iff, agreementProb_eq] at hbreak
      have hagree_T : ρ * (2 : ℝ) ^ ℓ ≤
          ((Finset.univ.filter (fun x : BitString ℓ =>
            (T x).eval (imageIndicator (Con f)) = f x)).card : ℝ) := by
        rwa [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ ℓ)] at hbreak
      have hsub_agree :
          Finset.univ.filter (fun x : BitString ℓ =>
            (T x).eval (imageIndicator (Con f)) = f x) ⊆
          (Finset.univ.filter (fun x : BitString ℓ => f x = cZ x)) ∪ hits f := by
        intro x hx
        by_cases hxh : x ∈ hits f
        · exact Finset.mem_union_right _ hxh
        · apply Finset.mem_union_left
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          have hdisj : QZ x ∩ imageSet (Con f) = ∅ :=
            Finset.not_nonempty_iff_eq_empty.mp (by simpa [hits] using hxh)
          have heval_eq : (T x).eval (imageIndicator (Con f)) = (T x).eval DZ := by
            apply DecisionTree.eval_eq_of_forall_mem_queries
            intro z hz
            by_cases hzZ : z ∈ Z
            · have hzIm : z ∈ imageSet (Con f) := hZ_sub hzZ
              simp [imageIndicator_apply, DZ, hzZ, hzIm]
            · have hzQ : z ∈ QZ x := Finset.mem_sdiff.mpr ⟨hz, hzZ⟩
              have hzNotIm : z ∉ imageSet (Con f) := by
                intro hmem
                have : z ∈ QZ x ∩ imageSet (Con f) := Finset.mem_inter.mpr ⟨hzQ, hmem⟩
                rw [hdisj] at this
                exact Finset.notMem_empty z this
              simp [imageIndicator_apply, DZ, hzZ, hzNotIm]
          rw [← hx, heval_eq]
      have hcard_union :
          ((Finset.univ.filter (fun x : BitString ℓ =>
            (T x).eval (imageIndicator (Con f)) = f x)).card : ℝ) ≤
          ((Finset.univ.filter (fun x : BitString ℓ => f x = cZ x)).card : ℝ) +
            ((hits f).card : ℝ) := by
        have hnat := (Finset.card_le_card hsub_agree).trans (Finset.card_union_le _ _)
        exact_mod_cast hnat
      have hrho_mul : ((51 : ℝ) / 100) * (2 : ℝ) ^ ℓ ≤ ρ * (2 : ℝ) ^ ℓ :=
        mul_le_mul_of_nonneg_right hρ (by positivity)
      linarith
    have hbad_le : (bad.card : ℝ) ≤ (SZ.card : ℝ) / 2 := by
      have h1 : (bad.card : ℝ) ≤
          ((Finset.univ.filter (fun f : BooleanFunction ℓ =>
            (1 / 2 + (1 : ℝ) / 200) * (2 : ℝ) ^ ℓ ≤
              ((Finset.univ.filter (fun x : BitString ℓ => f x = cZ x)).card : ℝ))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hbad_sub
      have h2 := card_agree_ge_le_hoeffding cZ (δ := (1 : ℝ) / 200) (by norm_num)
      linarith
    have hgood_ge : (SZ.card : ℝ) / 2 ≤ (good.card : ℝ) := by
      have hdisj : Disjoint good bad := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hun : good ∪ bad = SZ := Finset.filter_union_filter_not_eq _ _
      have hsplit : good.card + bad.card = SZ.card := by
        rw [← Finset.card_union_of_disjoint hdisj, hun]
      have hsplit_r : (good.card : ℝ) + (bad.card : ℝ) = (SZ.card : ℝ) := by exact_mod_cast hsplit
      linarith
    have hdouble :
        (1 : ℝ) / 400 * (SZ.card : ℝ) * (2 : ℝ) ^ ℓ ≤
          ∑ x : BitString ℓ,
            ((SZ.filter (fun f => (QZ x ∩ imageSet (Con f)).Nonempty)).card : ℝ) := by
      have hswap : ∑ x : BitString ℓ,
          (SZ.filter (fun f => (QZ x ∩ imageSet (Con f)).Nonempty)).card =
          ∑ f ∈ SZ, (hits f).card := by
        simp only [hits, Finset.card_filter]
        exact Finset.sum_comm
      have hswap_r : ∑ x : BitString ℓ,
          ((SZ.filter (fun f => (QZ x ∩ imageSet (Con f)).Nonempty)).card : ℝ) =
          ∑ f ∈ SZ, ((hits f).card : ℝ) := by exact_mod_cast hswap
      rw [hswap_r]
      have hsub_good : good ⊆ SZ := Finset.filter_subset _ _
      calc (1 : ℝ) / 400 * (SZ.card : ℝ) * (2 : ℝ) ^ ℓ
          ≤ (good.card : ℝ) * ((1 : ℝ) / 200 * (2 : ℝ) ^ ℓ) := by nlinarith
        _ = ∑ _f ∈ good, ((1 : ℝ) / 200 * (2 : ℝ) ^ ℓ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ f ∈ good, ((hits f).card : ℝ) :=
            Finset.sum_le_sum fun f hf => (Finset.mem_filter.mp hf).2
        _ ≤ ∑ f ∈ SZ, ((hits f).card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_good fun _ _ _ => by positivity
    have hex_x : ∃ x₀ : BitString ℓ,
        (1 : ℝ) / 400 * (SZ.card : ℝ) ≤
          ((SZ.filter (fun f => (QZ x₀ ∩ imageSet (Con f)).Nonempty)).card : ℝ) := by
      by_contra hnone
      push Not at hnone
      have hlt : ∑ x : BitString ℓ,
          ((SZ.filter (fun f => (QZ x ∩ imageSet (Con f)).Nonempty)).card : ℝ) <
          ∑ _x : BitString ℓ, (1 : ℝ) / 400 * (SZ.card : ℝ) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun x _ => hnone x
      rw [Finset.sum_const, nsmul_eq_mul] at hlt
      have hcard_x : ((Finset.univ : Finset (BitString ℓ)).card : ℝ) = (2 : ℝ) ^ ℓ := by
        rw [Finset.card_univ, card_bitString]
        norm_cast
      rw [hcard_x] at hlt
      linarith
    obtain ⟨x₀, hx₀⟩ := hex_x
    have hunion :
        ((SZ.filter (fun f => (QZ x₀ ∩ imageSet (Con f)).Nonempty)).card : ℝ) ≤
          ∑ z ∈ QZ x₀, ((SZ.filter (fun f => z ∈ imageSet (Con f))).card : ℝ) := by
      have hnat : (SZ.filter (fun f => (QZ x₀ ∩ imageSet (Con f)).Nonempty)).card ≤
          ∑ z ∈ QZ x₀, (SZ.filter (fun f => z ∈ imageSet (Con f))).card := by
        have hsub : SZ.filter (fun f => (QZ x₀ ∩ imageSet (Con f)).Nonempty) ⊆
            (QZ x₀).biUnion (fun z => SZ.filter (fun f => z ∈ imageSet (Con f))) := by
          intro f hf
          obtain ⟨hfSZ, ⟨z, hz⟩⟩ := Finset.mem_filter.mp hf
          obtain ⟨hzQ, hzIm⟩ := Finset.mem_inter.mp hz
          exact Finset.mem_biUnion.mpr ⟨z, hzQ, Finset.mem_filter.mpr ⟨hfSZ, hzIm⟩⟩
        exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      exact_mod_cast hnat
    have hQZ_card : (QZ x₀).card ≤ q := by
      calc (QZ x₀).card ≤ ((T x₀).queries DZ).card := Finset.card_le_card Finset.sdiff_subset
        _ ≤ (T x₀).depth := DecisionTree.card_queries_le_depth _ _
        _ ≤ q := hq_bound x₀ α₀
    have hQZ_ne : (QZ x₀).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hzero : ((SZ.filter (fun f => (QZ x₀ ∩ imageSet (Con f)).Nonempty)).card : ℝ) ≤ 0 := by
        have hsum0 : ∑ z ∈ QZ x₀, ((SZ.filter (fun f => z ∈ imageSet (Con f))).card : ℝ) = 0 := by
          rw [hempty, Finset.sum_empty]
        linarith
      linarith
    have hq_pos : 1 ≤ q := by
      have h1 : 1 ≤ (QZ x₀).card := Finset.card_pos.mpr hQZ_ne
      omega
    have hex_z : ∃ z ∈ QZ x₀,
        (SZ.card : ℝ) / (400 * (q : ℝ)) ≤
          ((SZ.filter (fun f => z ∈ imageSet (Con f))).card : ℝ) := by
      by_contra hnone
      push Not at hnone
      have hlt : ∑ z ∈ QZ x₀, ((SZ.filter (fun f => z ∈ imageSet (Con f))).card : ℝ) <
          ∑ _z ∈ QZ x₀, (SZ.card : ℝ) / (400 * (q : ℝ)) :=
        Finset.sum_lt_sum_of_nonempty hQZ_ne fun z hz => hnone z hz
      rw [Finset.sum_const, nsmul_eq_mul] at hlt
      have hcard_q : ((QZ x₀).card : ℝ) ≤ (q : ℝ) := by exact_mod_cast hQZ_card
      have hq_rpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
      have hbound : ((QZ x₀).card : ℝ) * ((SZ.card : ℝ) / (400 * (q : ℝ))) ≤
          (1 : ℝ) / 400 * (SZ.card : ℝ) := by
        calc ((QZ x₀).card : ℝ) * ((SZ.card : ℝ) / (400 * (q : ℝ)))
            ≤ (q : ℝ) * ((SZ.card : ℝ) / (400 * (q : ℝ))) := by gcongr
          _ = (1 : ℝ) / 400 * (SZ.card : ℝ) := by field_simp [hq_rpos.ne']
      linarith
    obtain ⟨z, hzQ, hz_ge⟩ := hex_z
    refine ⟨hq_pos, z, (Finset.mem_sdiff.mp hzQ).2, ?_⟩
    have hfilt_eq : SZ.filter (fun f => z ∈ imageSet (Con f)) =
        S₀.filter (fun f => insert z Z ⊆ imageSet (Con f)) := by
      ext f
      simp only [SZ, Finset.mem_filter, Finset.insert_subset_iff]
      tauto
    rw [← hfilt_eq]
    have h400q_pos : (0 : ℝ) < 400 * (q : ℝ) := by positivity
    calc (2 : ℝ) ^ (2 ^ ℓ) / ((2 : ℝ) ^ a * (400 * (q : ℝ)) ^ (i + 1))
        = ((2 : ℝ) ^ (2 ^ ℓ) / ((2 : ℝ) ^ a * (400 * (q : ℝ)) ^ i)) / (400 * (q : ℝ)) := by
            rw [pow_succ, ← mul_assoc, div_div]
      _ ≤ (SZ.card : ℝ) / (400 * (q : ℝ)) := div_le_div_of_nonneg_right hSZ_ge h400q_pos.le
      _ ≤ ((SZ.filter (fun f => z ∈ imageSet (Con f))).card : ℝ) := hz_ge
  -- Step 3: Induct on i ≤ j to build Z of size j and obtain 1 ≤ q.
  have hind : ∀ i ≤ j, (1 ≤ i → 1 ≤ q) ∧ ∃ Z : Finset (BitString m), Z.card = i ∧
      (2 : ℝ) ^ (2 ^ ℓ) / ((2 : ℝ) ^ a * (400 * (q : ℝ)) ^ i) ≤
        ((S₀.filter (fun f => Z ⊆ imageSet (Con f))).card : ℝ) := by
    intro i hi
    induction i with
    | zero =>
      refine ⟨fun h => by omega, ∅, rfl, ?_⟩
      simp only [pow_zero, mul_one, Finset.empty_subset, Finset.filter_true]
      exact hα₀
    | succ k ih =>
      obtain ⟨hq_prev, Z, hZcard, hZsize⟩ := ih (by omega)
      have hdenom_pos : 0 < (2 : ℝ) ^ a * (400 * (q : ℝ)) ^ k := by
        cases k with
        | zero => simp
        | succ k' =>
          have hq1 : 1 ≤ q := hq_prev (by omega)
          have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
          positivity
      obtain ⟨hq1, z, hznot, hnext⟩ := hstep k (by omega) Z hZcard hdenom_pos hZsize
      exact ⟨fun _ => hq1, insert z Z, by rw [Finset.card_insert_of_notMem hznot, hZcard], hnext⟩
  obtain ⟨hq_of_j, Z, hZcard, hZsize⟩ := hind j le_rfl
  have hq1 : 1 ≤ q := hq_of_j hj_pos
  have hqr_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  refine ⟨⟨Z, hZcard, ?_⟩, fun _ => hq1⟩
  rw [fixProb_eq]
  have hsub : S₀.filter (fun f => Z ⊆ imageSet (Con f)) ⊆
      Finset.univ.filter (fun F : BooleanFunction ℓ => Z ⊆ imageSet (Con F)) := by
    intro f hf
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ f, (Finset.mem_filter.mp hf).2⟩
  have hcard_le : ((S₀.filter (fun f => Z ⊆ imageSet (Con f))).card : ℝ) ≤
      ((Finset.univ.filter (fun F : BooleanFunction ℓ => Z ⊆ imageSet (Con F))).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ ℓ) := by positivity
  have hfrac : 1 / ((2 : ℝ) ^ a * (400 * (q : ℝ)) ^ j) ≤
      ((Finset.univ.filter (fun F : BooleanFunction ℓ => Z ⊆ imageSet (Con F))).card : ℝ) /
        (2 : ℝ) ^ (2 ^ ℓ) := by
    rw [div_le_div_iff₀ (by positivity) h2pow_pos]
    calc 1 * (2 : ℝ) ^ (2 ^ ℓ)
        = (2 : ℝ) ^ (2 ^ ℓ) / ((2 : ℝ) ^ a * (400 * (q : ℝ)) ^ j) *
            ((2 : ℝ) ^ a * (400 * (q : ℝ)) ^ j) := by
          field_simp [show (2 : ℝ) ^ a * (400 * (q : ℝ)) ^ j ≠ 0 by positivity]
      _ ≤ ((S₀.filter (fun f => Z ⊆ imageSet (Con f))).card : ℝ) *
            ((2 : ℝ) ^ a * (400 * (q : ℝ)) ^ j) := by gcongr
      _ ≤ ((Finset.univ.filter (fun F : BooleanFunction ℓ => Z ⊆ imageSet (Con F))).card : ℝ) *
            ((2 : ℝ) ^ a * (400 * (q : ℝ)) ^ j) := by gcongr
  refine le_trans ?_ hfrac
  have hdenom_le : (2 : ℝ) ^ a * (400 * (q : ℝ)) ^ j ≤
      (2 : ℝ) ^ ((a : ℝ) + (j : ℝ) * (Real.logb 2 (q : ℝ) + 9)) := by
    have h400q : 400 * (q : ℝ) ≤ (2 : ℝ) ^ (Real.logb 2 (q : ℝ) + 9) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        Real.rpow_logb (by norm_num) (by norm_num) hqr_pos]
      have h29 : (2 : ℝ) ^ (9 : ℝ) = 512 := by norm_num
      rw [h29]
      linarith
    have hpow : (400 * (q : ℝ)) ^ j ≤ ((2 : ℝ) ^ (Real.logb 2 (q : ℝ) + 9)) ^ j :=
      pow_le_pow_left₀ (by positivity) h400q j
    calc (2 : ℝ) ^ a * (400 * (q : ℝ)) ^ j
        ≤ (2 : ℝ) ^ a * ((2 : ℝ) ^ (Real.logb 2 (q : ℝ) + 9)) ^ j :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (2 : ℝ) ^ (a : ℝ) * (2 : ℝ) ^ ((j : ℝ) * (Real.logb 2 (q : ℝ) + 9)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          ring_nf
      _ = (2 : ℝ) ^ ((a : ℝ) + (j : ℝ) * (Real.logb 2 (q : ℝ) + 9)) :=
          (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
  rw [Real.rpow_neg (by norm_num), ← one_div]
  exact one_div_le_one_div_of_le (by positivity) hdenom_le

/-- **Theorem 11 (PRG version).** For every black-box `ρ`-hard-function `⇒` `ε`-PRG proof
`(Con, Red)` with `a ≤ ν * 2^ℓ`, `ε < 1 - 2^(r - m)`, `ρ > 0.51`, and `q ≤ 2^ℓ` queries, every
`j ≤ ν * 2^ℓ / ℓ` satisfies `Fix_j(Con) ≤ a + j * (log₂ q + 9) ≤ a + j * (ℓ + 9)`. -/
theorem theorem11_prg {ℓ r m a q j : ℕ} {ρ ε : ℝ}
    (Con : BooleanFunction ℓ → (BitString r → BitString m))
    (Red : BitString ℓ → BitString a → DecisionTree (BitString m) Bool)
    (hproof : BlackBoxHardFnToPRGProof Con Red ρ ε)
    (hq_bound : MakesAtMostQueries Red q)
    (ha : (a : ℝ) ≤ theorem11Nu * (2 : ℝ) ^ ℓ)
    (hε : ε < 1 - (2 : ℝ) ^ ((r : ℤ) - m))
    (hρ : (51 : ℝ) / 100 < ρ)
    (hq_le : q ≤ 2 ^ ℓ)
    (hj : (j : ℝ) ≤ theorem11Nu * (2 : ℝ) ^ ℓ / (ℓ : ℝ)) :
    fixCost Con j ≤ (((a : ℝ) + (j : ℝ) * (Real.logb 2 (q : ℝ) + 9) : ℝ) : EReal) ∧
      ((a : ℝ) + (j : ℝ) * (Real.logb 2 (q : ℝ) + 9)) ≤ (a : ℝ) + (j : ℝ) * ((ℓ : ℝ) + 9) := by
  have hRed : ∀ f : BooleanFunction ℓ, ∃ α : BitString a,
      RhoHardFnBreaks (fun x => (Red x α).eval (imageIndicator (Con f))) f ρ := fun f =>
    hproof f (imageIndicator (Con f)) (imageIndicator_prgBreaks (Con f) hε)
  obtain ⟨hfix, hq_of_j⟩ :=
    theorem11_core Con Red hRed hq_bound ha hρ.le hq_le hj
  refine ⟨fixCost_le_of_canFixWithCost hfix, ?_⟩
  by_cases hj0 : j = 0
  · subst hj0; simp
  have hq1 : 1 ≤ q := hq_of_j (Nat.one_le_iff_ne_zero.mpr hj0)
  have hlog : Real.logb 2 (q : ℝ) ≤ (ℓ : ℝ) := by
    have hq_real : (q : ℝ) ≤ (2 : ℝ) ^ ℓ := by exact_mod_cast hq_le
    calc Real.logb 2 (q : ℝ)
        ≤ Real.logb 2 ((2 : ℝ) ^ ℓ) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hq_real
      _ = (ℓ : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  gcongr

/-- **Theorem 11 (PEG version).** The same fixing-cost upper bound holds for any black-box
`ρ`-hard-function `⇒` `(k, ε)`-PEG proof with `r ≤ k` and `ρ ≥ 0.51`. -/
theorem theorem11_peg {ℓ r m k a q j : ℕ} {ρ ε : ℝ}
    (Con : BooleanFunction ℓ → (BitString r → BitString m))
    (Red : BitString ℓ → BitString a → DecisionTree (BitString m) Bool)
    (hproof : BlackBoxHardFnToPEGProof Con Red ρ k ε)
    (hq_bound : MakesAtMostQueries Red q)
    (hrk : r ≤ k)
    (ha : (a : ℝ) ≤ theorem11Nu * (2 : ℝ) ^ ℓ)
    (hε : ε < 1 - (2 : ℝ) ^ ((r : ℤ) - m))
    (hρ : (51 : ℝ) / 100 ≤ ρ)
    (hq_le : q ≤ 2 ^ ℓ)
    (hj : (j : ℝ) ≤ theorem11Nu * (2 : ℝ) ^ ℓ / (ℓ : ℝ)) :
    CanFixWithCost Con j ((a : ℝ) + (j : ℝ) * (Real.logb 2 (q : ℝ) + 9)) ∧
      fixCost Con j ≤ (((a : ℝ) + (j : ℝ) * (Real.logb 2 (q : ℝ) + 9) : ℝ) : EReal) := by
  have hRed : ∀ f : BooleanFunction ℓ, ∃ α : BitString a,
      RhoHardFnBreaks (fun x => (Red x α).eval (imageIndicator (Con f))) f ρ := fun f =>
    hproof f (imageIndicator (Con f)) (imageIndicator_pegBreaks (Con f) hrk hε)
  obtain ⟨hfix, _⟩ := theorem11_core Con Red hRed hq_bound ha hρ hq_le hj
  exact ⟨hfix, fixCost_le_of_canFixWithCost hfix⟩

/-! ### Theorem 14: Impossibility of Black-Box PEGs with Short Seed Length -/

/-- **Theorem 14 (Impossibility of black-box PEGs with `r < ℓ - log₂ ℓ - O(1)`).** For any
black-box `ρ`-hard-function `⇒` `(k, ε)`-PEG proof `(Con, Red)` with `r < k`, `a ≤ ν * 2^ℓ`,
`ε < 1 - 2^(r - m)`, `ρ ≥ 0.51`, and `q ≤ 2^ℓ` queries, we must have `r ≥ ℓ - log₂ ℓ - 21`. -/
theorem theorem14_peg_seed_lower_bound {ℓ r m k a q : ℕ} {ρ ε : ℝ}
    (Con : BooleanFunction ℓ → (BitString r → BitString m))
    (Red : BitString ℓ → BitString a → DecisionTree (BitString m) Bool)
    (hproof : BlackBoxHardFnToPEGProof Con Red ρ k ε)
    (hq_bound : MakesAtMostQueries Red q)
    (hrk : r < k)
    (ha : (a : ℝ) ≤ theorem11Nu * (2 : ℝ) ^ ℓ)
    (hε : ε < 1 - (2 : ℝ) ^ ((r : ℤ) - m))
    (hρ : (51 : ℝ) / 100 ≤ ρ)
    (hq_le : q ≤ 2 ^ ℓ) :
    (ℓ : ℝ) - Real.logb 2 (ℓ : ℝ) - 21 ≤ (r : ℝ) := by
  by_contra hlt
  push Not at hlt
  have hℓ_pos : 1 ≤ ℓ := by
    by_contra h0
    have hℓ0 : ℓ = 0 := by omega
    subst hℓ0
    simp only [Nat.cast_zero, Real.logb_zero, sub_zero] at hlt
    have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith
  have hℓ_rpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ_pos
  have hpow_lt : (2 : ℝ) ^ r < theorem11Nu * (2 : ℝ) ^ ℓ / (2 * (ℓ : ℝ)) := by
    have h1 : (2 : ℝ) ^ (r : ℝ) < (2 : ℝ) ^ ((ℓ : ℝ) - Real.logb 2 (ℓ : ℝ) - 21) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
    rw [Real.rpow_natCast] at h1
    refine h1.trans_le ?_
    rw [Real.rpow_sub (by norm_num), Real.rpow_sub (by norm_num),
      Real.rpow_natCast, Real.rpow_logb (by norm_num) (by norm_num) hℓ_rpos]
    have h221 : (2 : ℝ) ^ (21 : ℝ) = 2097152 := by norm_num
    rw [h221, div_div]
    unfold theorem11Nu
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h2ℓ_pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
    nlinarith
  let j : ℕ := 2 ^ r + 1
  have h1_le_2r : (1 : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast Nat.one_le_two_pow
  have hj_le : (j : ℝ) ≤ theorem11Nu * (2 : ℝ) ^ ℓ / (ℓ : ℝ) := by
    have hj_eq : (j : ℝ) = (2 : ℝ) ^ r + 1 := by simp [j]
    rw [hj_eq]
    have hhalf : theorem11Nu * (2 : ℝ) ^ ℓ / (2 * (ℓ : ℝ)) +
        theorem11Nu * (2 : ℝ) ^ ℓ / (2 * (ℓ : ℝ)) =
        theorem11Nu * (2 : ℝ) ^ ℓ / (ℓ : ℝ) := by
      field_simp [hℓ_rpos.ne']
      ring
    linarith
  obtain ⟨⟨Z, hZcard, hZprob⟩, _⟩ :=
    theorem11_peg Con Red hproof hq_bound hrk.le ha hε hρ hq_le hj_le
  have hprob_pos : 0 < fixProb Con Z := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hZprob
  rw [fixProb_eq] at hprob_pos
  have hcard_pos : 0 < (Finset.univ.filter
      (fun F : BooleanFunction ℓ => Z ⊆ imageSet (Con F))).card := by
    by_contra h0
    have heq : (Finset.univ.filter
        (fun F : BooleanFunction ℓ => Z ⊆ imageSet (Con F))).card = 0 := by omega
    rw [heq] at hprob_pos
    simp at hprob_pos
  obtain ⟨F, hF⟩ := Finset.card_pos.mp hcard_pos
  have hsub : Z ⊆ imageSet (Con F) := (Finset.mem_filter.mp hF).2
  have hcard_im : (imageSet (Con F)).card ≤ 2 ^ r := by
    calc (imageSet (Con F)).card ≤ (Finset.univ : Finset (BitString r)).card := Finset.card_image_le
      _ = 2 ^ r := by rw [Finset.card_univ, card_bitString]
  have hle := Finset.card_le_card hsub
  omega

/-! ### Theorem 12: Random Constructions Have High Fixing Cost -/

private theorem choose_le_exp_mul_div_pow (N t : ℕ) (ht : 1 ≤ t) (htN : t ≤ N) :
    (Nat.choose N t : ℝ) ≤ (Real.exp 1 * (N : ℝ) / (t : ℝ)) ^ t := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le ht htN)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  set x : ℝ := (t : ℝ) / (N : ℝ)
  have hx_pos : 0 < x := div_pos ht_pos hN_pos
  have hterm : (Nat.choose N t : ℝ) * x ^ t ≤ (1 + x) ^ N := by
    rw [add_comm, add_pow]
    have hmem : t ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum
      (f := fun k => x ^ k * (1 : ℝ) ^ (N - k) * (Nat.choose N k : ℝ))
      (fun k _ => by positivity) hmem
    simpa [mul_comm, mul_assoc, mul_left_comm] using hle
  have hexp : (1 + x) ^ N ≤ Real.exp (t : ℝ) := by
    calc (1 + x) ^ N ≤ (Real.exp x) ^ N :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp x]) N
      _ = Real.exp ((N : ℝ) * x) := (Real.exp_nat_mul x N).symm
      _ = Real.exp (t : ℝ) := by
          congr 1
          simp only [x]
          field_simp [hN_pos.ne']
  have h1 : (Nat.choose N t : ℝ) * x ^ t ≤ Real.exp (t : ℝ) := hterm.trans hexp
  have h2 : (Nat.choose N t : ℝ) ≤ Real.exp (t : ℝ) / x ^ t :=
    (le_div_iff₀ (pow_pos hx_pos t)).mpr h1
  refine h2.trans_eq ?_
  have hexp_t : Real.exp (t : ℝ) = (Real.exp 1) ^ t := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp_t, ← div_pow]
  congr 1
  simp only [x]
  field_simp [hN_pos.ne', ht_pos.ne']

/-- Number of generators `G : {0,1}^r → {0,1}^m` whose image contains a fixed `j`-element set `Z`
is at most `(2^r)^j * (2^m)^(2^r - j)`, i.e., a fraction at most `2^(-(m - r) * j)` when `r ≤ m`. -/
theorem card_image_superset_le {r m j : ℕ} (Z : Finset (BitString m)) (hZ : Z.card = j)
    (hrm : r ≤ m) :
    ((Finset.univ.filter (fun G : BitString r → BitString m => Z ⊆ imageSet G)).card : ℝ) ≤
      ((Fintype.card (BitString r → BitString m) : ℕ) : ℝ) *
        (2 : ℝ) ^ (-(((m - r) * j : ℕ) : ℝ)) := by
  by_cases hjr : 2 ^ r < j
  · have hempty : Finset.univ.filter (fun G : BitString r → BitString m => Z ⊆ imageSet G) = ∅ := by
      ext G
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hsub
      have h1 : j ≤ (imageSet G).card := by rw [← hZ]; exact Finset.card_le_card hsub
      have h2 : (imageSet G).card ≤ 2 ^ r := by
        calc (imageSet G).card ≤ (Finset.univ : Finset (BitString r)).card := Finset.card_image_le
          _ = 2 ^ r := by rw [Finset.card_univ, card_bitString]
      omega
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    positivity
  push Not at hjr
  let cover : Finset (BitString r → BitString m) :=
    (Finset.univ.filter (fun y : Z → BitString r => Function.Injective y)).biUnion
      (fun y => Finset.univ.filter (fun G : BitString r → BitString m => ∀ z : Z, G (y z) = z.1))
  have hsub : Finset.univ.filter (fun G : BitString r → BitString m => Z ⊆ imageSet G) ⊆ cover := by
    intro G hG
    have hZG : Z ⊆ imageSet G := (Finset.mem_filter.mp hG).2
    have hex : ∀ z : Z, ∃ u : BitString r, G u = z.1 := by
      intro z
      obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (hZG z.2)
      exact ⟨u, hu⟩
    choose y hy using hex
    have hy_inj : Function.Injective y := by
      intro z₁ z₂ heq
      apply Subtype.ext
      rw [← hy z₁, ← hy z₂, heq]
    exact Finset.mem_biUnion.mpr
      ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy_inj⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ G, hy⟩⟩
  have hfiber : ∀ y : Z → BitString r, Function.Injective y →
      (Finset.univ.filter (fun G : BitString r → BitString m => ∀ z : Z, G (y z) = z.1)).card =
        (2 ^ m) ^ (2 ^ r - j) := by
    intro y hy_inj
    let R : Finset (BitString r) := Finset.univ.image y
    have hR_card : R.card = j := by
      rw [Finset.card_image_of_injective _ hy_inj, Finset.card_univ, Fintype.card_coe, hZ]
    have hRc_card : (Rᶜ : Finset (BitString r)).card = 2 ^ r - j := by
      rw [Finset.card_compl, card_bitString, hR_card]
    let mkG : ({ u : BitString r // u ∈ Rᶜ } → BitString m) → (BitString r → BitString m) :=
      fun g u =>
        if hu : u ∈ R then (Classical.choose (Finset.mem_image.mp hu)).1
        else g ⟨u, Finset.mem_compl.mpr hu⟩
    let e : { G : BitString r → BitString m // ∀ z : Z, G (y z) = z.1 } ≃
        ({ u : BitString r // u ∈ Rᶜ } → BitString m) :=
      { toFun := fun G u => G.1 u.1
        invFun := fun g =>
          ⟨mkG g, by
             intro z
             have hmem : y z ∈ R := Finset.mem_image_of_mem y (Finset.mem_univ z)
             simp only [mkG, hmem, ↓reduceDIte]
             have hspec := (Classical.choose_spec (Finset.mem_image.mp hmem)).2
             exact congrArg Subtype.val (hy_inj hspec)⟩
        left_inv := by
          intro G
          apply Subtype.ext
          funext u
          by_cases hu : u ∈ R
          · simp only [mkG, hu, ↓reduceDIte]
            have hspec := (Classical.choose_spec (Finset.mem_image.mp hu)).2
            exact (G.2 (Classical.choose (Finset.mem_image.mp hu))).symm.trans (congrArg G.1 hspec)
          · simp only [mkG, hu, ↓reduceDIte]
        right_inv := by
          intro g
          funext u
          have hnot : u.1 ∉ R := Finset.mem_compl.mp u.2
          simp only [mkG, hnot, ↓reduceDIte] }
    have hcard_sub : (Finset.univ.filter
        (fun G : BitString r → BitString m => ∀ z : Z, G (y z) = z.1)).card =
        Fintype.card { G : BitString r → BitString m // ∀ z : Z, G (y z) = z.1 } := by
      rw [Fintype.card_subtype]
    rw [hcard_sub, Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe, hRc_card,
      card_bitString]
  have hcard_le : (Finset.univ.filter
      (fun G : BitString r → BitString m => Z ⊆ imageSet G)).card ≤
      (2 ^ r) ^ j * (2 ^ m) ^ (2 ^ r - j) := by
    calc (Finset.univ.filter (fun G : BitString r → BitString m => Z ⊆ imageSet G)).card
        ≤ cover.card := Finset.card_le_card hsub
      _ ≤ ∑ y ∈ Finset.univ.filter (fun y : Z → BitString r => Function.Injective y),
            (Finset.univ.filter (fun G : BitString r → BitString m => ∀ z : Z, G (y z) = z.1)).card
          := Finset.card_biUnion_le
      _ = ∑ _y ∈ Finset.univ.filter (fun y : Z → BitString r => Function.Injective y),
            (2 ^ m) ^ (2 ^ r - j) :=
          Finset.sum_congr rfl fun y hy => hfiber y (Finset.mem_filter.mp hy).2
      _ = (Finset.univ.filter (fun y : Z → BitString r => Function.Injective y)).card *
            (2 ^ m) ^ (2 ^ r - j) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ Fintype.card (Z → BitString r) * (2 ^ m) ^ (2 ^ r - j) :=
          Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
      _ = (2 ^ r) ^ j * (2 ^ m) ^ (2 ^ r - j) := by
          rw [Fintype.card_fun, Fintype.card_coe, hZ, card_bitString]
  have hcard_total : Fintype.card (BitString r → BitString m) = (2 ^ m) ^ (2 ^ r) := by
    rw [Fintype.card_fun, card_bitString, card_bitString]
  rw [hcard_total]
  have hcast : ((Finset.univ.filter
      (fun G : BitString r → BitString m => Z ⊆ imageSet G)).card : ℝ) ≤
      ((2 : ℝ) ^ r) ^ j * ((2 : ℝ) ^ m) ^ (2 ^ r - j) := by exact_mod_cast hcard_le
  refine hcast.trans_eq ?_
  have hsplit_exp : (2 ^ r - j) + j = 2 ^ r := Nat.sub_add_cancel hjr
  have hmr : (m - r) * j + r * j = m * j := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hrm]
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_neg (by norm_num),
    Real.rpow_natCast, ← pow_mul, ← pow_mul, ← pow_mul]
  have hpos : ((2 : ℝ) ^ ((m - r) * j)) ≠ 0 := by positivity
  rw [← div_eq_mul_inv, eq_div_iff hpos, ← pow_add, ← pow_add]
  congr 1
  have h1 : m * (2 ^ r - j) + m * j = m * 2 ^ r := by
    rw [← Nat.mul_add, hsplit_exp]
  omega

/-- Helper: cardinality of functions `α → β` mapping every element of `T ⊆ α` into `B ⊆ β`. -/
private theorem card_fun_mapsTo {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (T : Finset α) (B : Finset β) :
    (Finset.univ.filter (fun f : α → β => ∀ a ∈ T, f a ∈ B)).card =
      B.card ^ T.card * (Fintype.card β) ^ (Fintype.card α - T.card) := by
  have hTc_card : (Tᶜ : Finset α).card = Fintype.card α - T.card := by
    rw [Finset.card_compl]
  let mkF : (({ a : α // a ∈ T } → { b : β // b ∈ B }) × ({ a : α // a ∈ Tᶜ } → β)) → (α → β) :=
    fun p a => if ha : a ∈ T then (p.1 ⟨a, ha⟩).1 else p.2 ⟨a, Finset.mem_compl.mpr ha⟩
  let e : { f : α → β // ∀ a ∈ T, f a ∈ B } ≃
      ({ a : α // a ∈ T } → { b : β // b ∈ B }) × ({ a : α // a ∈ Tᶜ } → β) :=
    { toFun := fun f => (fun a => ⟨f.1 a.1, f.2 a.1 a.2⟩, fun a => f.1 a.1)
      invFun := fun p => ⟨mkF p, fun a ha => by simp [mkF, ha]⟩
      left_inv := fun f => by
        apply Subtype.ext; funext a
        by_cases ha : a ∈ T <;> simp [mkF, ha]
      right_inv := fun p => by
        ext a
        · simp [mkF, a.2]
        · have hnot : a.1 ∉ T := Finset.mem_compl.mp a.2
          simp [mkF, hnot] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe,
    Fintype.card_coe, hTc_card]

/-- Helper: union bound over `t`-element subsets `T ⊆ α` for functions mapping at least `t` inputs
into `B ⊆ β`. -/
private theorem card_filter_le_of_subset_at_least_t {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (S : Finset (α → β)) (t : ℕ) (B : Finset β)
    (hS : ∀ f ∈ S, t ≤ (Finset.univ.filter (fun a => f a ∈ B)).card) :
    S.card ≤ Nat.choose (Fintype.card α) t *
      (B.card ^ t * (Fintype.card β) ^ (Fintype.card α - t)) := by
  classical
  have hsub : S ⊆ ((Finset.univ : Finset α).powersetCard t).biUnion
      (fun T => Finset.univ.filter (fun f : α → β => ∀ a ∈ T, f a ∈ B)) := by
    intro f hf
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (hS f hf)
    exact Finset.mem_biUnion.mpr
      ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hTcard⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ f, fun a ha => (Finset.mem_filter.mp (hTsub ha)).2⟩⟩
  calc S.card
      ≤ (((Finset.univ : Finset α).powersetCard t).biUnion
          (fun T => Finset.univ.filter (fun f : α → β => ∀ a ∈ T, f a ∈ B))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ T ∈ (Finset.univ : Finset α).powersetCard t,
          (Finset.univ.filter (fun f : α → β => ∀ a ∈ T, f a ∈ B)).card :=
        Finset.card_biUnion_le
    _ = ∑ _T ∈ (Finset.univ : Finset α).powersetCard t,
          (B.card ^ t * (Fintype.card β) ^ (Fintype.card α - t)) := by
        refine Finset.sum_congr rfl fun T hT => ?_
        have hTcard : T.card = t := (Finset.mem_powersetCard.mp hT).2
        rw [card_fun_mapsTo T B, hTcard]
    _ = ((Finset.univ : Finset α).powersetCard t).card *
          (B.card ^ t * (Fintype.card β) ^ (Fintype.card α - t)) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = Nat.choose (Fintype.card α) t *
          (B.card ^ t * (Fintype.card β) ^ (Fintype.card α - t)) := by
        rw [Finset.card_powersetCard, Finset.card_univ]

/-- **Theorem 12 (Quantitative random-construction lower bound on `Fix_j`).** Over a uniformly
random construction map `Con : ℱ_{ℓ,1} → ℱ_{r,m}`, if `r ≤ m`, `0 ≤ h ≤ 2^ℓ`, and
`h + 4 ≤ (m - r) * j`, then letting `t = ⌊2^(2^ℓ - h)⌋`, the fraction of constructions satisfying
`CanFixWithCost Con j h` is at most `2^(m * j - t)`. -/
theorem theorem12_random_con_fixCost {ℓ r m j : ℕ} {h : ℝ}
    (hrm : r ≤ m) (hh0 : 0 ≤ h) (hh_le : h ≤ (2 : ℝ) ^ ℓ)
    (hgap : h + 4 ≤ (((m - r) * j : ℕ) : ℝ)) :
    uniformFrac (fun Con : BooleanFunction ℓ → (BitString r → BitString m) =>
        CanFixWithCost Con j h) ≤
      (2 : ℝ) ^ ((m * j : ℤ) - (Nat.floor ((2 : ℝ) ^ ((2 : ℝ) ^ ℓ - h)) : ℤ)) := by
  classical
  rw [uniformFrac_eq]
  set N : ℕ := 2 ^ (2 ^ ℓ)
  set M : ℕ := Fintype.card (BitString r → BitString m)
  set t : ℕ := Nat.floor ((2 : ℝ) ^ ((2 : ℝ) ^ ℓ - h))
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    have : 0 < M := Fintype.card_pos
    exact_mod_cast this
  have hMN_pos : (0 : ℝ) < (M : ℝ) ^ N := by positivity
  have h1_le_pow : (1 : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ ℓ - h) :=
    Real.one_le_rpow (by norm_num) (by linarith)
  have hpow_le_N : (2 : ℝ) ^ ((2 : ℝ) ^ ℓ - h) ≤ (N : ℝ) := by
    have hN_eq : (N : ℝ) = (2 : ℝ) ^ ((2 : ℝ) ^ ℓ) := by
      simp only [N, Nat.cast_pow, Nat.cast_ofNat]
      rw [← Real.rpow_natCast]
      simp
    rw [hN_eq]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have ht1 : 1 ≤ t := Nat.le_floor (by simpa using h1_le_pow)
  have ht_le_pow : (t : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ ℓ - h) := Nat.floor_le (by positivity)
  have htN : t ≤ N := by
    have : (t : ℝ) ≤ (N : ℝ) := ht_le_pow.trans hpow_le_N
    exact_mod_cast this
  have hpow_le_2t : (2 : ℝ) ^ ((2 : ℝ) ^ ℓ - h) ≤ 2 * (t : ℝ) := by
    have hlt : (2 : ℝ) ^ ((2 : ℝ) ^ ℓ - h) < (t : ℝ) + 1 := Nat.lt_floor_add_one _
    have ht1_r : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
    linarith
  have hcard_fn : Fintype.card (BooleanFunction ℓ) = N := by rw [card_booleanFunction]
  have hcard_all : Fintype.card (BooleanFunction ℓ → (BitString r → BitString m)) = M ^ N := by
    rw [Fintype.card_fun, hcard_fn]
  rw [hcard_all, Nat.cast_pow]
  let badZ (Z : Finset (BitString m)) :
      Finset (BooleanFunction ℓ → (BitString r → BitString m)) :=
    Finset.univ.filter (fun Con => (2 : ℝ) ^ (-h) ≤ fixProb Con Z)
  have hsub_all : Finset.univ.filter (fun Con : BooleanFunction ℓ → (BitString r → BitString m) =>
      CanFixWithCost Con j h) ⊆
      ((Finset.univ : Finset (BitString m)).powersetCard j).biUnion badZ := by
    intro Con hCon
    obtain ⟨Z, hZcard, hZprob⟩ := (Finset.mem_filter.mp hCon).2
    exact Finset.mem_biUnion.mpr
      ⟨Z, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ Z, hZcard⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ Con, hZprob⟩⟩
  have hbadZ_le : ∀ Z ∈ (Finset.univ : Finset (BitString m)).powersetCard j,
      ((badZ Z).card : ℝ) ≤ (M : ℝ) ^ N * (2 : ℝ) ^ (-(t : ℤ)) := by
    intro Z hZmem
    have hZcard : Z.card = j := (Finset.mem_powersetCard.mp hZmem).2
    let goodG : Finset (BitString r → BitString m) :=
      Finset.univ.filter (fun G => Z ⊆ imageSet G)
    have hbadZ_nat : (badZ Z).card ≤ Nat.choose N t * (goodG.card ^ t * M ^ (N - t)) := by
      have hcard_hit : ∀ Con ∈ badZ Z,
          t ≤ (Finset.univ.filter (fun F : BooleanFunction ℓ => Con F ∈ goodG)).card := by
        intro Con hCon
        have hprob : (2 : ℝ) ^ (-h) ≤ fixProb Con Z := (Finset.mem_filter.mp hCon).2
        have heq_filt : Finset.univ.filter (fun F : BooleanFunction ℓ => Con F ∈ goodG) =
            Finset.univ.filter (fun F : BooleanFunction ℓ => Z ⊆ imageSet (Con F)) := by
          ext F; simp [goodG]
        rw [heq_filt]
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ ℓ) := by positivity
        have hmul : (2 : ℝ) ^ (-h) * (2 : ℝ) ^ (2 ^ ℓ) ≤
            ((Finset.univ.filter (fun F : BooleanFunction ℓ => Z ⊆ imageSet (Con F))).card : ℝ) :=
          (le_div_iff₀ hpos).mp hprob
        have h2eq : (2 : ℝ) ^ ((2 : ℝ) ^ ℓ - h) = (2 : ℝ) ^ (-h) * (2 : ℝ) ^ (2 ^ ℓ) := by
          rw [Real.rpow_sub (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num), mul_comm]
          congr 1
          rw [← Real.rpow_natCast (2 : ℝ) (2 ^ ℓ)]
          push_cast
          rfl
        have hcard_r : (t : ℝ) ≤
            ((Finset.univ.filter (fun F : BooleanFunction ℓ => Z ⊆ imageSet (Con F))).card : ℝ) :=
          ht_le_pow.trans (by linarith)
        exact_mod_cast hcard_r
      have hbound := card_filter_le_of_subset_at_least_t (badZ Z) t goodG hcard_hit
      rwa [hcard_fn] at hbound
    have hgoodG_bound : (goodG.card : ℝ) ≤ (M : ℝ) * (2 : ℝ) ^ (-(((m - r) * j : ℕ) : ℝ)) :=
      card_image_superset_le Z hZcard hrm
    have hgoodG_pow : (goodG.card : ℝ) ^ t * (M : ℝ) ^ (N - t) ≤
        (M : ℝ) ^ N * ((2 : ℝ) ^ (-(((m - r) * j : ℕ) : ℝ))) ^ t := by
      have h1 := pow_le_pow_left₀ (by positivity) hgoodG_bound t
      calc (goodG.card : ℝ) ^ t * (M : ℝ) ^ (N - t)
          ≤ ((M : ℝ) * (2 : ℝ) ^ (-(((m - r) * j : ℕ) : ℝ))) ^ t * (M : ℝ) ^ (N - t) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = ((M : ℝ) ^ t * (M : ℝ) ^ (N - t)) * ((2 : ℝ) ^ (-(((m - r) * j : ℕ) : ℝ))) ^ t := by
            rw [mul_pow]; ring
        _ = (M : ℝ) ^ N * ((2 : ℝ) ^ (-(((m - r) * j : ℕ) : ℝ))) ^ t := by
            rw [← pow_add, Nat.add_sub_of_le htN]
    have hchoose := choose_le_exp_mul_div_pow N t ht1 htN
    have hN_div_t : (N : ℝ) / (t : ℝ) ≤ (2 : ℝ) ^ (h + 1) := by
      have ht_rpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
      rw [div_le_iff₀ ht_rpos]
      have hN_eq : (N : ℝ) = (2 : ℝ) ^ ((2 : ℝ) ^ ℓ) := by
        simp only [N, Nat.cast_pow, Nat.cast_ofNat]; rw [← Real.rpow_natCast]; simp
      rw [hN_eq]
      calc (2 : ℝ) ^ ((2 : ℝ) ^ ℓ)
          = (2 : ℝ) ^ ((2 : ℝ) ^ ℓ - h) * (2 : ℝ) ^ h := by
              rw [← Real.rpow_add (by norm_num)]; ring_nf
        _ ≤ (2 * (t : ℝ)) * (2 : ℝ) ^ h := by gcongr
        _ = (2 : ℝ) ^ (h + 1) * (t : ℝ) := by
              rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
    have hbase : Real.exp 1 * (N : ℝ) / (t : ℝ) * (2 : ℝ) ^ (-(((m - r) * j : ℕ) : ℝ)) ≤ 1 / 2 := by
      have he_lt : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
      calc Real.exp 1 * (N : ℝ) / (t : ℝ) * (2 : ℝ) ^ (-(((m - r) * j : ℕ) : ℝ))
          = Real.exp 1 * ((N : ℝ) / (t : ℝ)) * (2 : ℝ) ^ (-(((m - r) * j : ℕ) : ℝ)) := by ring
        _ ≤ 4 * (2 : ℝ) ^ (h + 1) * (2 : ℝ) ^ (-(((m - r) * j : ℕ) : ℝ)) := by gcongr
        _ = (2 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ (h + 1) * (2 : ℝ) ^ (-(((m - r) * j : ℕ) : ℝ)) := by
            norm_num
        _ = (2 : ℝ) ^ (h + 3 - (((m - r) * j : ℕ) : ℝ)) := by
            rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; congr 1; ring
        _ ≤ (2 : ℝ) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 1 / 2 := by norm_num
    have hbadZ_real : ((badZ Z).card : ℝ) ≤
        (Nat.choose N t : ℝ) * ((goodG.card : ℝ) ^ t * (M : ℝ) ^ (N - t)) := by
      exact_mod_cast hbadZ_nat
    calc ((badZ Z).card : ℝ)
        ≤ (Nat.choose N t : ℝ) * ((goodG.card : ℝ) ^ t * (M : ℝ) ^ (N - t)) := hbadZ_real
      _ ≤ (Real.exp 1 * (N : ℝ) / (t : ℝ)) ^ t *
            ((M : ℝ) ^ N * ((2 : ℝ) ^ (-(((m - r) * j : ℕ) : ℝ))) ^ t) :=
          mul_le_mul hchoose hgoodG_pow (by positivity) (by positivity)
      _ = (M : ℝ) ^ N *
            (Real.exp 1 * (N : ℝ) / (t : ℝ) * (2 : ℝ) ^ (-(((m - r) * j : ℕ) : ℝ))) ^ t := by
          rw [mul_pow]; ring
      _ ≤ (M : ℝ) ^ N * (1 / 2 : ℝ) ^ t := by gcongr
      _ = (M : ℝ) ^ N * (2 : ℝ) ^ (-(t : ℤ)) := by
          rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  have hpowerset_card : (((Finset.univ : Finset (BitString m)).powersetCard j).card : ℝ) ≤
      (2 : ℝ) ^ (m * j) := by
    rw [Finset.card_powersetCard]
    have hcard_m : (Finset.univ : Finset (BitString m)).card = 2 ^ m := by
      rw [Finset.card_univ, card_bitString]
    rw [hcard_m]
    have hch : Nat.choose (2 ^ m) j ≤ (2 ^ m) ^ j := by
      rw [Nat.choose_eq_descFactorial_div_factorial]
      exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow _ _)
    have hch' : Nat.choose (2 ^ m) j ≤ 2 ^ (m * j) := by simpa [← pow_mul] using hch
    exact_mod_cast hch'
  have htotal : ((Finset.univ.filter (fun Con : BooleanFunction ℓ → (BitString r → BitString m) =>
      CanFixWithCost Con j h)).card : ℝ) ≤
      (2 : ℝ) ^ (m * j) * ((M : ℝ) ^ N * (2 : ℝ) ^ (-(t : ℤ))) := by
    have h1 : (Finset.univ.filter (fun Con : BooleanFunction ℓ → (BitString r → BitString m) =>
        CanFixWithCost Con j h)).card ≤
        ∑ Z ∈ (Finset.univ : Finset (BitString m)).powersetCard j, (badZ Z).card :=
      (Finset.card_le_card hsub_all).trans Finset.card_biUnion_le
    have h1r : ((Finset.univ.filter (fun Con : BooleanFunction ℓ → (BitString r → BitString m) =>
        CanFixWithCost Con j h)).card : ℝ) ≤
        ∑ Z ∈ (Finset.univ : Finset (BitString m)).powersetCard j, ((badZ Z).card : ℝ) := by
      exact_mod_cast h1
    calc ((Finset.univ.filter (fun Con : BooleanFunction ℓ → (BitString r → BitString m) =>
            CanFixWithCost Con j h)).card : ℝ)
        ≤ ∑ Z ∈ (Finset.univ : Finset (BitString m)).powersetCard j, ((badZ Z).card : ℝ) := h1r
      _ ≤ ∑ _Z ∈ (Finset.univ : Finset (BitString m)).powersetCard j,
            ((M : ℝ) ^ N * (2 : ℝ) ^ (-(t : ℤ))) :=
          Finset.sum_le_sum fun Z hZ => hbadZ_le Z hZ
      _ = (((Finset.univ : Finset (BitString m)).powersetCard j).card : ℝ) *
            ((M : ℝ) ^ N * (2 : ℝ) ^ (-(t : ℤ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ (m * j) * ((M : ℝ) ^ N * (2 : ℝ) ^ (-(t : ℤ))) := by gcongr
  rw [div_le_iff₀ hMN_pos]
  calc ((Finset.univ.filter (fun Con : BooleanFunction ℓ → (BitString r → BitString m) =>
          CanFixWithCost Con j h)).card : ℝ)
      ≤ (2 : ℝ) ^ (m * j) * ((M : ℝ) ^ N * (2 : ℝ) ^ (-(t : ℤ))) := htotal
    _ = ((2 : ℝ) ^ (m * j) * (2 : ℝ) ^ (-(t : ℤ))) * (M : ℝ) ^ N := by ring
    _ = (2 : ℝ) ^ ((m * j : ℤ) - (t : ℤ)) * (M : ℝ) ^ N := by
        rw [show ((m : ℤ) * (j : ℤ)) = ((m * j : ℕ) : ℤ) by push_cast; rfl,
          zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_neg, zpow_natCast,
          div_eq_mul_inv]

/-- **Theorem 12 (Consequence for random construction maps and black-box PRG reductions).**
Combining Theorem 11 with `theorem12_random_con_fixCost`, the fraction of construction maps
`Con : ℱ_{ℓ,1} → ℱ_{r,m}` that admit ANY black-box `ρ`-hard-function `⇒` `ε`-PRG reduction making
`q ≤ 2^ℓ` queries with advice `a ≤ ν * 2^ℓ` is at most
`2^(m * j - ⌊2^(2^ℓ - (a + j*(ℓ + 9)))⌋)` whenever `j ≤ ν * 2^ℓ / ℓ`,
`a + j * (ℓ + 9) + 4 ≤ (m - r) * j`, and `a + j * (ℓ + 9) ≤ 2^ℓ`. -/
theorem theorem12_random_con_no_prg_reduction {ℓ r m a j : ℕ} {ρ ε : ℝ}
    (hrm : r ≤ m)
    (ha : (a : ℝ) ≤ theorem11Nu * (2 : ℝ) ^ ℓ)
    (hε : ε < 1 - (2 : ℝ) ^ ((r : ℤ) - m))
    (hρ : (51 : ℝ) / 100 ≤ ρ)
    (hj : (j : ℝ) ≤ theorem11Nu * (2 : ℝ) ^ ℓ / (ℓ : ℝ))
    (hh_le : (a : ℝ) + (j : ℝ) * ((ℓ : ℝ) + 9) ≤ (2 : ℝ) ^ ℓ)
    (hgap : (a : ℝ) + (j : ℝ) * ((ℓ : ℝ) + 9) + 4 ≤ (((m - r) * j : ℕ) : ℝ)) :
    uniformFrac (fun Con : BooleanFunction ℓ → (BitString r → BitString m) =>
        ∃ (q : ℕ) (Red : BitString ℓ → BitString a → DecisionTree (BitString m) Bool),
          q ≤ 2 ^ ℓ ∧ MakesAtMostQueries Red q ∧ BlackBoxHardFnToPRGProof Con Red ρ ε) ≤
      (2 : ℝ) ^ ((m * j : ℤ) -
        (Nat.floor ((2 : ℝ) ^ ((2 : ℝ) ^ ℓ - ((a : ℝ) + (j : ℝ) * ((ℓ : ℝ) + 9)))) : ℤ)) := by
  set h : ℝ := (a : ℝ) + (j : ℝ) * ((ℓ : ℝ) + 9)
  refine (uniformFrac_mono fun Con hCon => ?_).trans
    (theorem12_random_con_fixCost hrm (by positivity) hh_le hgap)
  obtain ⟨q, Red, hq_le, hq_bound, hproof⟩ := hCon
  have hRed : ∀ f : BooleanFunction ℓ, ∃ α : BitString a,
      RhoHardFnBreaks (fun x => (Red x α).eval (imageIndicator (Con f))) f ρ := fun f =>
    hproof f (imageIndicator (Con f)) (imageIndicator_prgBreaks (Con f) hε)
  obtain ⟨⟨Z, hZcard, hZprob⟩, hq_of_j⟩ :=
    theorem11_core Con Red hRed hq_bound ha hρ hq_le hj
  refine ⟨Z, hZcard, le_trans ?_ hZprob⟩
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  by_cases hj0 : j = 0
  · subst hj0; simp [h]
  have hq1 : 1 ≤ q := hq_of_j (Nat.one_le_iff_ne_zero.mpr hj0)
  have hlog : Real.logb 2 (q : ℝ) ≤ (ℓ : ℝ) := by
    have hq_real : (q : ℝ) ≤ (2 : ℝ) ^ ℓ := by exact_mod_cast hq_le
    calc Real.logb 2 (q : ℝ)
        ≤ Real.logb 2 ((2 : ℝ) ^ ℓ) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hq_real
      _ = (ℓ : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hle : (a : ℝ) + (j : ℝ) * (Real.logb 2 (q : ℝ) + 9) ≤ h := by
    simp only [h]; gcongr
  linarith


/-! ### Boundary Counterexamples at `ε = 1 - 2^(r - m)` -/

/-- Any generator `G : {0,1}^0 → {0,1}^m` (seed length `r = 0`) is vacuously a
`(1 - 2^(-m))`-PRG for every Boolean function `D : {0,1}^m → {0,1}`. -/
private theorem isEpsPRGFor_zero_seed_boundary {m : ℕ} (G : BitString 0 → BitString m)
    (D : BooleanFunction m) :
    IsEpsPRGFor G D (1 - (2 : ℝ) ^ ((0 : ℤ) - m)) := by
  rw [isEpsPRGFor_iff, prgAcceptProb_eq, uniformAcceptProb_eq]
  let y₀ : BitString 0 := fun i => Fin.elim0 i
  have huniv0 : (Finset.univ : Finset (BitString 0)) = {y₀} := by
    ext y
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    funext i
    exact Fin.elim0 i
  have hpow2 : (2 : ℝ) ^ ((0 : ℤ) - m) = 1 / (2 : ℝ) ^ m := by
    rw [zero_sub, zpow_neg, zpow_natCast, one_div]
  rw [hpow2, pow_zero, div_one]
  set z₀ : BitString m := G y₀
  have hcard_le_all : ((Finset.univ.filter (fun z : BitString m => D z = true)).card : ℝ) ≤
      (2 : ℝ) ^ m := by
    have : (Finset.univ.filter (fun z : BitString m => D z = true)).card ≤ 2 ^ m := by
      calc (Finset.univ.filter (fun z : BitString m => D z = true)).card
          ≤ (Finset.univ : Finset (BitString m)).card := Finset.card_filter_le _ _
        _ = 2 ^ m := by rw [Finset.card_univ, card_bitString]
    exact_mod_cast this
  have hpos_m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  cases hDz : D z₀ with
  | true =>
    have hfilt0 : (Finset.univ.filter (fun y : BitString 0 => D (G y) = true)).card = 1 := by
      rw [huniv0, Finset.filter_singleton]
      simp [z₀, hDz]
    have hmem : z₀ ∈ Finset.univ.filter (fun z : BitString m => D z = true) := by simp [hDz]
    have hcard_ge1 : (1 : ℝ) ≤
        ((Finset.univ.filter (fun z : BitString m => D z = true)).card : ℝ) := by
      exact_mod_cast Finset.one_le_card.mpr ⟨z₀, hmem⟩
    rw [hfilt0, Nat.cast_one, abs_le]
    have hdiv_ge : 1 / (2 : ℝ) ^ m ≤
        ((Finset.univ.filter (fun z : BitString m => D z = true)).card : ℝ) / (2 : ℝ) ^ m :=
      div_le_div_of_nonneg_right hcard_ge1 hpos_m.le
    have hdiv_le :
        ((Finset.univ.filter (fun z : BitString m => D z = true)).card : ℝ) / (2 : ℝ) ^ m ≤ 1 :=
      (div_le_one hpos_m).mpr hcard_le_all
    constructor <;> linarith
  | false =>
    have hfilt0 : (Finset.univ.filter (fun y : BitString 0 => D (G y) = true)).card = 0 := by
      rw [huniv0, Finset.filter_singleton]
      simp [z₀, hDz]
    have hnotmem : z₀ ∉ Finset.univ.filter (fun z : BitString m => D z = true) := by simp [hDz]
    have hsub : Finset.univ.filter (fun z : BitString m => D z = true) ⊆ Finset.univ.erase z₀ := by
      intro z hz
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ z⟩
      rintro rfl
      exact hnotmem hz
    have hcard_le : ((Finset.univ.filter (fun z : BitString m => D z = true)).card : ℝ) ≤
        (2 : ℝ) ^ m - 1 := by
      have hnat : (Finset.univ.filter (fun z : BitString m => D z = true)).card ≤ 2 ^ m - 1 := by
        calc (Finset.univ.filter (fun z : BitString m => D z = true)).card
            ≤ (Finset.univ.erase z₀).card := Finset.card_le_card hsub
          _ = (Finset.univ : Finset (BitString m)).card - 1 :=
              Finset.card_erase_of_mem (Finset.mem_univ _)
          _ = 2 ^ m - 1 := by rw [Finset.card_univ, card_bitString]
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have hcast : ((Finset.univ.filter (fun z : BitString m => D z = true)).card : ℝ) ≤
          ((2 ^ m - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      rwa [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hcast
    rw [hfilt0, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    have hdiv : ((Finset.univ.filter (fun z : BitString m => D z = true)).card : ℝ) / (2 : ℝ) ^ m ≤
        ((2 : ℝ) ^ m - 1) / (2 : ℝ) ^ m := div_le_div_of_nonneg_right hcard_le hpos_m.le
    rw [sub_div, div_self hpos_m.ne'] at hdiv
    exact hdiv

/-- **Boundary counterexample for Theorem 11 at `ε = 1 - 2^(r - m)`.** Under Definition 1's
non-strict `≤`, taking `r = 0`, `m = 1`, `a = 0`, `q = 0`, `ε = 1 - 2^(r - m) = 1/2`, and `ρ = 1`
yields a black-box `1`-hard-function `⇒` `ε`-PRG proof for every `ℓ` whose fixing cost at `j = 2`
is `⊤` (so no finite upper bound holds). This shows why `ε < 1 - 2^(r - m)` is sharp. -/
theorem theorem11_boundary_counterexample (ℓ : ℕ) :
    ∃ (Con : BooleanFunction ℓ → (BitString 0 → BitString 1))
      (Red : BitString ℓ → BitString 0 → DecisionTree (BitString 1) Bool),
      BlackBoxHardFnToPRGProof Con Red 1 (1 - (2 : ℝ) ^ ((0 : ℤ) - 1)) ∧
      MakesAtMostQueries Red 0 ∧
      fixCost Con 2 = ⊤ := by
  refine ⟨fun _ _ _ => false, fun _ _ => .leaf false, ?_, fun _ _ => le_rfl, ?_⟩
  · intro f D hbreak
    exact absurd (isEpsPRGFor_zero_seed_boundary _ D) hbreak
  · rw [fixCost_eq]
    rw [sInf_eq_top]
    rintro e ⟨h, rfl, Z, hZcard, hZprob⟩
    exfalso
    have hprob0 : fixProb (fun (_ : BooleanFunction ℓ) (_ : BitString 0) (_ : Fin 1) => false) Z =
        0 := by
      rw [fixProb_eq]
      have hempty : Finset.univ.filter (fun F : BooleanFunction ℓ =>
          Z ⊆ imageSet (fun (_ : BitString 0) (_ : Fin 1) => false)) = ∅ := by
        ext F
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hsub
        have h1 : 2 ≤ (imageSet (fun (_ : BitString 0) (_ : Fin 1) => false)).card := by
          rw [← hZcard]; exact Finset.card_le_card hsub
        have h2 : (imageSet (fun (_ : BitString 0) (_ : Fin 1) => false)).card ≤ 1 := by
          calc (imageSet (fun (_ : BitString 0) (_ : Fin 1) => false)).card
              ≤ (Finset.univ : Finset (BitString 0)).card := Finset.card_image_le
            _ = 1 := by rw [Finset.card_univ, card_bitString]; norm_num
        omega
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
    rw [hprob0] at hZprob
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-h) := Real.rpow_pos_of_pos (by norm_num) _
    linarith

/-- **Boundary counterexample for Theorem 14 at `ε = 1 - 2^(r - m)`.** Under Definition 13's
non-strict `≤`, taking `r = 0 < k = 1`, `m = 1`, `a = 0`, `q = 0`, `ε = 1 - 2^(r - m) = 1/2`, and
`ρ = 1` yields a black-box `1`-hard-function `⇒` `(k, ε)`-PEG proof for arbitrarily large `ℓ`,
violating `r ≥ ℓ - log₂ ℓ - C` for every constant `C`. -/
theorem theorem14_boundary_counterexample (ℓ : ℕ) :
    ∃ (Con : BooleanFunction ℓ → (BitString 0 → BitString 1))
      (Red : BitString ℓ → BitString 0 → DecisionTree (BitString 1) Bool),
      BlackBoxHardFnToPEGProof Con Red 1 1 (1 - (2 : ℝ) ^ ((0 : ℤ) - 1)) ∧
      MakesAtMostQueries Red 0 := by
  refine ⟨fun _ _ _ => false, fun _ _ => .leaf false, ?_, fun _ _ => le_rfl⟩
  intro f D hbreak
  exfalso
  apply hbreak
  intro _
  have hprg := isEpsPRGFor_zero_seed_boundary (fun (_ : BitString 0) (_ : Fin 1) => false) D
  exact (le_abs_self _).trans hprg

end Papers.lipics_itcs_2022_116
