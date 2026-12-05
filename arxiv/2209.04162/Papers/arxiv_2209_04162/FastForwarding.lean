module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinying Li, Yun Shang, "Improvement of
   quantum walk-based search algorithms in single marked vertex graphs", arXiv:2209.04162,
   https://arxiv.org/abs/2209.04162. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04162.PhaseEstimation

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Fast-Forwarding (Lemma 3)

This module formalizes Lemma 3 (`lem:quantum fast-forwarding`, `main.tex:490–500`, Apers & Sarlette
2019) for simulating the `t`-th power `D(P)^t` of the discriminant matrix of a reversible Markov
chain using `O(√(t log(ε₁⁻¹)))` calls to the controlled Szegedy walk operator `W(P)`.

## Main definitions

- `rwPosProb`, `rwDistProb`: 1D symmetric random walk endpoint and distance-from-origin
  distributions at time `t` (`p_l` in `main.tex:500`).
- `qffPrepVec`, `qffPrepUnitary`: the state-preparation unitary `V_q` mapping `|0^τ⟩` to the
  normalized truncated distance-amplitude superposition `∑_{l < 2^τ} √(p_l / Z) |l⟩`.
- `qffUnitary`: the explicit unitary `U_{qff}(W, t, τ) = (I ⊗ V_q†) W_ctrl (I ⊗ V_q)`
  (`main.tex:500`).
- `projInitAncillaZero`: the orthogonal projection `Π_{v₀ 0} = I ⊗ |v₀⟩⟨v₀| ⊗ |0^τ⟩⟨0^τ|`
  (`main.tex:499`).

## Main results

- `cos_pow_eq_sum_rwDistProb`: exact Chebyshev expansion
  `cos^t φ = ∑_{l=0}^t p_l cos(l φ)`.
- `sum_rwDistProb_tail_le`: Chernoff–Hoeffding tail bound
  `∑_{l ≥ L} p_l ≤ 2 exp(-L² / (2t))`.
- `qffUnitary_apply_fixed`: exact preservation of `1`-eigenvectors of `W`.
- `lemma_3_quantum_fast_forwarding`: Equation `(eq:close)` (`main.tex:498`),
  `‖Π_{v₀ 0} U_{qff}(W(P), t, τ) (|ψ⟩|v₀⟩|0^τ⟩) - (D(P)^t |ψ⟩)|v₀⟩|0^τ⟩‖ ≤ ε₁ ‖ψ‖`
  whenever `√(2 t ln(4 / ε₁)) ≤ 2^τ`.
- `lemma_3_complexity_bounds`: controlled-`W` query count `Γ = 2^τ - 1 = Θ(√(t log(ε₁⁻¹)))`
  and ancilla count `τ = ⌈log₂ Γ⌉`.
-/

namespace Papers.arxiv_2209_04162

open Cslib.Probability Cslib.Quantum Matrix

public section

/-! ## 1D Symmetric Random Walk Weights and Chebyshev Expansion -/

section RandomWalkWeights

/-- Binomial probability `C(t, k) / 2^t` of taking `k` right steps in a `t`-step 1D symmetric
random walk. -/
noncomputable def rwPosProb (t k : ℕ) : ℝ :=
  (t.choose k : ℝ) / (2 : ℝ) ^ t

/-- Every binomial random-walk probability is nonnegative. -/
theorem rwPosProb_nonneg (t k : ℕ) : 0 ≤ rwPosProb t k := by
  unfold rwPosProb
  positivity

/-- The binomial probabilities `rwPosProb t k` sum to `1` over `k ∈ {0, ..., t}`. -/
theorem sum_rwPosProb (t : ℕ) : ∑ k ∈ Finset.range (t + 1), rwPosProb t k = 1 := by
  unfold rwPosProb
  rw [← Finset.sum_div]
  have hbin : ∑ k ∈ Finset.range (t + 1), (t.choose k : ℝ) = (2 : ℝ) ^ t := by
    have h := add_pow (1 : ℝ) (1 : ℝ) t
    norm_num at h
    exact h.symm
  rw [hbin, div_self (by positivity)]

/-- Distance-from-origin probability `p_l` at time `t` of a 1D symmetric random walk
(`main.tex:500`): `p_l = ∑_{k : |2k - t| = l} C(t, k) / 2^t`. -/
noncomputable def rwDistProb (t l : ℕ) : ℝ :=
  ∑ k ∈ (Finset.range (t + 1)).filter (fun k : ℕ ↦ Int.natAbs (2 * (k : ℤ) - t) = l),
    rwPosProb t k

/-- Every distance probability `p_l` is nonnegative. -/
theorem rwDistProb_nonneg (t l : ℕ) : 0 ≤ rwDistProb t l :=
  Finset.sum_nonneg fun k _ ↦ rwPosProb_nonneg t k

/-- Helper: for `k ≤ t`, `|2k - t| ≤ t`. -/
private theorem natAbs_two_mul_sub_le {t k : ℕ} (hk : k ≤ t) :
    Int.natAbs (2 * (k : ℤ) - t) ≤ t := by
  omega

/-- Distance probabilities vanish beyond time `t`: `p_l = 0` for `l > t`. -/
theorem rwDistProb_eq_zero_of_gt {t l : ℕ} (h : t < l) : rwDistProb t l = 0 := by
  unfold rwDistProb
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Finset.mem_filter, Finset.mem_range] at hk
  have hle : Int.natAbs (2 * (k : ℤ) - t) ≤ t := natAbs_two_mul_sub_le (Nat.lt_succ_iff.mp hk.1)
  omega

/-- The distance probabilities `p_l` sum to `1` over `l ∈ {0, ..., t}`. -/
theorem sum_rwDistProb (t : ℕ) : ∑ l ∈ Finset.range (t + 1), rwDistProb t l = 1 := by
  unfold rwDistProb
  rw [Finset.sum_fiberwise_of_maps_to (g := fun k : ℕ ↦ Int.natAbs (2 * (k : ℤ) - t))]
  · exact sum_rwPosProb t
  · intro k hk
    rw [Finset.mem_range] at hk ⊢
    exact Nat.lt_succ_of_le (natAbs_two_mul_sub_le (Nat.lt_succ_iff.mp hk))

/-- **Exact Chebyshev expansion**: `cos^t φ = ∑_{l=0}^t p_l cos(l φ)`. -/
theorem cos_pow_eq_sum_rwDistProb (t : ℕ) (φ : ℝ) :
    Real.cos φ ^ t = ∑ l ∈ Finset.range (t + 1), rwDistProb t l * Real.cos (l * φ) := by
  have hcos_c : (Real.cos φ : ℂ) =
      (Complex.exp ((φ : ℂ) * Complex.I) + Complex.exp (-(φ : ℂ) * Complex.I)) / 2 := by
    have hneg : Complex.exp (-(φ : ℂ) * Complex.I) =
        Complex.cos (φ : ℂ) - Complex.sin (φ : ℂ) * Complex.I := by
      rw [show -(φ : ℂ) * Complex.I = (-(φ : ℂ)) * Complex.I by ring, Complex.exp_mul_I,
        Complex.cos_neg, Complex.sin_neg]
      ring
    rw [Complex.exp_mul_I, hneg, Complex.ofReal_cos]
    ring
  have hpow_c : (Real.cos φ : ℂ) ^ t =
      ∑ k ∈ Finset.range (t + 1),
        (rwPosProb t k : ℂ) * Complex.exp ((((2 * (k : ℤ) - t : ℤ) : ℝ) * φ : ℂ) * Complex.I) := by
    rw [hcos_c, div_pow, add_pow, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hkt : k ≤ t := Nat.lt_succ_iff.mp hk
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    unfold rwPosProb
    push_cast
    have hexp_arg :
        (k : ℂ) * ((φ : ℂ) * Complex.I) + ((t - k : ℕ) : ℂ) * (-(φ : ℂ) * Complex.I) =
          ((2 * (k : ℂ) - (t : ℂ)) * (φ : ℂ)) * Complex.I := by
      rw [Nat.cast_sub hkt]
      ring
    rw [hexp_arg]
    ring
  have hre : Real.cos φ ^ t =
      ∑ k ∈ Finset.range (t + 1),
        rwPosProb t k * Real.cos (((2 * (k : ℤ) - t : ℤ) : ℝ) * φ) := by
    have h := congrArg Complex.re hpow_c
    rw [← Complex.ofReal_pow, Complex.ofReal_re, Complex.re_sum] at h
    rw [h]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hexp_re :
        ((rwPosProb t k : ℂ) *
          Complex.exp (((((2 * (k : ℤ) - t : ℤ) : ℝ) * φ : ℝ) : ℂ) * Complex.I)).re =
          rwPosProb t k * Real.cos (((2 * (k : ℤ) - t : ℤ) : ℝ) * φ) := by
      rw [Complex.exp_mul_I, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
        Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
    simpa only [Complex.ofReal_mul, Complex.ofReal_intCast] using hexp_re
  have hcos_abs : ∀ z : ℤ,
      Real.cos ((z : ℝ) * φ) = Real.cos ((Int.natAbs z : ℝ) * φ) := by
    intro z
    rcases Int.natAbs_eq z with hz | hz
    · have hcast : (z : ℝ) = (z.natAbs : ℝ) := by
        rw [← Int.cast_natCast]
        exact congrArg (Int.cast (R := ℝ)) hz
      rw [hcast]
    · have hcast : (z : ℝ) = -(z.natAbs : ℝ) := by
        rw [← Int.cast_natCast, ← Int.cast_neg]
        exact congrArg (Int.cast (R := ℝ)) hz
      rw [hcast, neg_mul, Real.cos_neg]
  rw [hre]
  calc ∑ k ∈ Finset.range (t + 1), rwPosProb t k * Real.cos (((2 * (k : ℤ) - t : ℤ) : ℝ) * φ)
      = ∑ k ∈ Finset.range (t + 1),
          rwPosProb t k * Real.cos ((Int.natAbs (2 * (k : ℤ) - t) : ℝ) * φ) := by
        refine Finset.sum_congr rfl fun k _ ↦ by rw [hcos_abs]
    _ = ∑ l ∈ Finset.range (t + 1),
          ∑ k ∈ (Finset.range (t + 1)).filter (fun k : ℕ ↦ Int.natAbs (2 * (k : ℤ) - t) = l),
            rwPosProb t k * Real.cos ((Int.natAbs (2 * (k : ℤ) - t) : ℝ) * φ) := by
        symm
        exact Finset.sum_fiberwise_of_maps_to (g := fun k : ℕ ↦ Int.natAbs (2 * (k : ℤ) - t))
          (fun k hk ↦ by
            rw [Finset.mem_range] at hk ⊢
            exact Nat.lt_succ_of_le (natAbs_two_mul_sub_le (Nat.lt_succ_iff.mp hk)))
          (fun k ↦ rwPosProb t k * Real.cos ((Int.natAbs (2 * (k : ℤ) - t) : ℝ) * φ))
    _ = ∑ l ∈ Finset.range (t + 1), rwDistProb t l * Real.cos (l * φ) := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        unfold rwDistProb
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_filter] at hk
        rw [hk.2]

/-- Moment generating function of the 1D symmetric random walk at time `t`:
`∑_{k=0}^t (C(t, k) / 2^t) exp(c (2k - t)) = cosh(c)^t`. -/
theorem sum_rwPosProb_mul_exp (t : ℕ) (c : ℝ) :
    ∑ k ∈ Finset.range (t + 1), rwPosProb t k * Real.exp (c * ((2 * (k : ℤ) - t : ℤ) : ℝ)) =
      Real.cosh c ^ t := by
  rw [Real.cosh_eq, div_pow, add_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hkt : k ≤ t := Nat.lt_succ_iff.mp hk
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
  unfold rwPosProb
  have harg : (k : ℝ) * c + ((t - k : ℕ) : ℝ) * -c = c * ((2 * (k : ℤ) - t : ℤ) : ℝ) := by
    rw [Nat.cast_sub hkt]
    push_cast
    ring
  rw [harg]
  ring

/-- **Chernoff–Hoeffding tail bound** for the 1D symmetric random walk:
for `t ≥ 1` and any distance cutoff `L : ℕ`,
`∑_{l ≥ L} p_l ≤ 2 exp(-L² / (2t))`. -/
theorem sum_rwDistProb_tail_le {t : ℕ} (ht : 0 < t) (L : ℕ) :
    ∑ l ∈ (Finset.range (t + 1)).filter (fun l ↦ L ≤ l), rwDistProb t l ≤
      2 * Real.exp (-((L : ℝ) ^ 2) / (2 * (t : ℝ))) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  let lam : ℝ := (L : ℝ) / (t : ℝ)
  have hlam_nn : 0 ≤ lam := by positivity
  have htail_eq :
      ∑ l ∈ (Finset.range (t + 1)).filter (fun l ↦ L ≤ l), rwDistProb t l =
        ∑ k ∈ (Finset.range (t + 1)).filter (fun k : ℕ ↦ L ≤ Int.natAbs (2 * (k : ℤ) - t)),
          rwPosProb t k := by
    unfold rwDistProb
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.range (t + 1)).filter (fun k : ℕ ↦ L ≤ Int.natAbs (2 * (k : ℤ) - t)))
      (t := (Finset.range (t + 1)).filter (fun l ↦ L ≤ l))
      (g := fun k : ℕ ↦ Int.natAbs (2 * (k : ℤ) - t))
      (f := fun k : ℕ ↦ rwPosProb t k)
      (by
        intro k hk
        rw [Finset.mem_filter, Finset.mem_range] at hk ⊢
        exact ⟨Nat.lt_succ_of_le (natAbs_two_mul_sub_le (Nat.lt_succ_iff.mp hk.1)), hk.2⟩)
    rw [← hfib]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_filter] at hl
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hk, rfl⟩
      exact ⟨⟨hk, hl.2⟩, rfl⟩
    · rintro ⟨⟨hk, _⟩, rfl⟩
      exact ⟨hk, rfl⟩
  rw [htail_eq]
  have hmarkov :
      Real.exp (lam * (L : ℝ)) *
        ∑ k ∈ (Finset.range (t + 1)).filter (fun k : ℕ ↦ L ≤ Int.natAbs (2 * (k : ℤ) - t)),
          rwPosProb t k ≤
        ∑ k ∈ Finset.range (t + 1),
          rwPosProb t k *
            (Real.exp (lam * ((2 * (k : ℤ) - t : ℤ) : ℝ)) +
              Real.exp ((-lam) * ((2 * (k : ℤ) - t : ℤ) : ℝ))) := by
    rw [Finset.mul_sum]
    calc ∑ k ∈ (Finset.range (t + 1)).filter (fun k : ℕ ↦ L ≤ Int.natAbs (2 * (k : ℤ) - t)),
            Real.exp (lam * (L : ℝ)) * rwPosProb t k
        ≤ ∑ k ∈ (Finset.range (t + 1)).filter (fun k : ℕ ↦ L ≤ Int.natAbs (2 * (k : ℤ) - t)),
            rwPosProb t k *
              (Real.exp (lam * ((2 * (k : ℤ) - t : ℤ) : ℝ)) +
                Real.exp ((-lam) * ((2 * (k : ℤ) - t : ℤ) : ℝ))) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [Finset.mem_filter] at hk
          rw [mul_comm (Real.exp (lam * (L : ℝ)))]
          refine mul_le_mul_of_nonneg_left ?_ (rwPosProb_nonneg t k)
          have hcast : (L : ℝ) ≤ (Int.natAbs (2 * (k : ℤ) - t) : ℝ) := by exact_mod_cast hk.2
          rcases Int.natAbs_eq (2 * (k : ℤ) - t) with hz | hz
          · have hle : (L : ℝ) ≤ ((2 * (k : ℤ) - t : ℤ) : ℝ) := by
              rw [hz]; exact_mod_cast hk.2
            have h1 : Real.exp (lam * (L : ℝ)) ≤
                Real.exp (lam * ((2 * (k : ℤ) - t : ℤ) : ℝ)) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hlam_nn)
            linarith [Real.exp_pos ((-lam) * ((2 * (k : ℤ) - t : ℤ) : ℝ))]
          · have hle : (L : ℝ) ≤ -((2 * (k : ℤ) - t : ℤ) : ℝ) := by
              have hcastz : ((2 * (k : ℤ) - t : ℤ) : ℝ) =
                  -(Int.natAbs (2 * (k : ℤ) - t) : ℝ) := by exact_mod_cast hz
              linarith
            have h1 : Real.exp (lam * (L : ℝ)) ≤
                Real.exp ((-lam) * ((2 * (k : ℤ) - t : ℤ) : ℝ)) := by
              refine Real.exp_le_exp.mpr ?_
              have := mul_le_mul_of_nonneg_left hle hlam_nn
              linarith
            linarith [Real.exp_pos (lam * ((2 * (k : ℤ) - t : ℤ) : ℝ))]
      _ ≤ ∑ k ∈ Finset.range (t + 1),
            rwPosProb t k *
              (Real.exp (lam * ((2 * (k : ℤ) - t : ℤ) : ℝ)) +
                Real.exp ((-lam) * ((2 * (k : ℤ) - t : ℤ) : ℝ))) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ ↦ ?_
          exact mul_nonneg (rwPosProb_nonneg t k) (by positivity)
  have hmgf :
      ∑ k ∈ Finset.range (t + 1),
          rwPosProb t k *
            (Real.exp (lam * ((2 * (k : ℤ) - t : ℤ) : ℝ)) +
              Real.exp ((-lam) * ((2 * (k : ℤ) - t : ℤ) : ℝ))) =
        2 * Real.cosh lam ^ t := by
    have hsplit : ∀ k : ℕ,
        rwPosProb t k *
            (Real.exp (lam * ((2 * (k : ℤ) - t : ℤ) : ℝ)) +
              Real.exp ((-lam) * ((2 * (k : ℤ) - t : ℤ) : ℝ))) =
          rwPosProb t k * Real.exp (lam * ((2 * (k : ℤ) - t : ℤ) : ℝ)) +
            rwPosProb t k * Real.exp ((-lam) * ((2 * (k : ℤ) - t : ℤ) : ℝ)) := fun k ↦ mul_add _ _ _
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, sum_rwPosProb_mul_exp, sum_rwPosProb_mul_exp, Real.cosh_neg]
    ring
  have hcosh_le : Real.cosh lam ^ t ≤ Real.exp ((t : ℝ) * (lam ^ 2 / 2)) := by
    calc Real.cosh lam ^ t
        ≤ Real.exp (lam ^ 2 / 2) ^ t :=
          pow_le_pow_left₀ (Real.cosh_pos lam).le (Real.cosh_le_exp_half_sq lam) t
      _ = Real.exp ((t : ℝ) * (lam ^ 2 / 2)) := (Real.exp_nat_mul (lam ^ 2 / 2) t).symm
  have hcomb :
      Real.exp (lam * (L : ℝ)) *
        ∑ k ∈ (Finset.range (t + 1)).filter (fun k : ℕ ↦ L ≤ Int.natAbs (2 * (k : ℤ) - t)),
          rwPosProb t k ≤
        2 * Real.exp ((t : ℝ) * (lam ^ 2 / 2)) := by
    linarith [hmarkov, hmgf]
  have hexp_pos : 0 < Real.exp (lam * (L : ℝ)) := Real.exp_pos _
  have hdiv :
      ∑ k ∈ (Finset.range (t + 1)).filter (fun k : ℕ ↦ L ≤ Int.natAbs (2 * (k : ℤ) - t)),
        rwPosProb t k ≤
        2 * Real.exp ((t : ℝ) * (lam ^ 2 / 2)) / Real.exp (lam * (L : ℝ)) := by
    rw [le_div_iff₀ hexp_pos]
    linarith
  have harg_eq : (t : ℝ) * (lam ^ 2 / 2) - lam * (L : ℝ) = -((L : ℝ) ^ 2) / (2 * (t : ℝ)) := by
    dsimp [lam]
    field_simp [ht_pos.ne']
    ring
  calc ∑ k ∈ (Finset.range (t + 1)).filter (fun k : ℕ ↦ L ≤ Int.natAbs (2 * (k : ℤ) - t)),
          rwPosProb t k
      ≤ 2 * Real.exp ((t : ℝ) * (lam ^ 2 / 2)) / Real.exp (lam * (L : ℝ)) := hdiv
    _ = 2 * (Real.exp ((t : ℝ) * (lam ^ 2 / 2)) / Real.exp (lam * (L : ℝ))) := by ring
    _ = 2 * Real.exp ((t : ℝ) * (lam ^ 2 / 2) - lam * (L : ℝ)) := by rw [← Real.exp_sub]
    _ = 2 * Real.exp (-((L : ℝ) ^ 2) / (2 * (t : ℝ))) := by rw [harg_eq]

end RandomWalkWeights

/-! ## Quantum Fast-Forwarding Unitary and Lemma 3 -/

section QuantumFastForwarding

variable {V : Type*}

/-- Total random-walk probability mass captured inside the truncated ancilla range
`{0, ..., 2^τ - 1}`: `Z = ∑_{l=0}^{2^τ - 1} p_l = 1 - ∑_{x=2^τ}^t p_x` (`main.tex:500`). -/
noncomputable def qffTruncWeight (t τ : ℕ) : ℝ :=
  ∑ l : ZMod (2 ^ τ), rwDistProb t l.val

/-- `qffTruncWeight t τ` equals `∑_{l < 2^τ} p_l`. -/
theorem qffTruncWeight_eq_sum_range (t τ : ℕ) :
    qffTruncWeight t τ = ∑ l ∈ Finset.range (2 ^ τ), rwDistProb t l := by
  unfold qffTruncWeight
  refine Finset.sum_bij (fun (l : ZMod (2 ^ τ)) _ ↦ l.val) ?_ ?_ ?_ ?_
  · intro l _
    rw [Finset.mem_range]
    exact l.val_lt
  · intro a _ b _ hab
    exact (ZMod.val_injective (2 ^ τ)) hab
  · intro m hm
    rw [Finset.mem_range] at hm
    refine ⟨(m : ZMod (2 ^ τ)), Finset.mem_univ _, ?_⟩
    exact ZMod.val_natCast_of_lt hm
  · intro l _
    rfl

/-- `qffTruncWeight t τ` is nonnegative. -/
theorem qffTruncWeight_nonneg (t τ : ℕ) : 0 ≤ qffTruncWeight t τ :=
  Finset.sum_nonneg fun l _ ↦ rwDistProb_nonneg t l.val

/-- `1 - qffTruncWeight t τ` equals the random-walk tail `∑_{2^τ ≤ l ≤ t} p_l`. -/
theorem one_sub_qffTruncWeight_eq_tail (t τ : ℕ) :
    1 - qffTruncWeight t τ =
      ∑ l ∈ (Finset.range (t + 1)).filter (fun l ↦ 2 ^ τ ≤ l), rwDistProb t l := by
  have h1 := sum_rwDistProb t
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.range (t + 1)) (p := fun l ↦ 2 ^ τ ≤ l)]
    at h1
  have hhead :
      ∑ l ∈ (Finset.range (t + 1)).filter (fun l ↦ ¬2 ^ τ ≤ l), rwDistProb t l =
        qffTruncWeight t τ := by
    rw [qffTruncWeight_eq_sum_range]
    have hsub : (Finset.range (t + 1)).filter (fun l ↦ ¬2 ^ τ ≤ l) ⊆ Finset.range (2 ^ τ) := by
      intro l hl
      rw [Finset.mem_filter, not_le] at hl
      exact Finset.mem_range.mpr hl.2
    refine Finset.sum_subset hsub fun l hl hnot ↦ ?_
    rw [Finset.mem_range] at hl
    rw [Finset.mem_filter, Finset.mem_range, not_and] at hnot
    have hgt : t < l := by
      by_contra hle
      push Not at hle
      exact hnot (Nat.lt_succ_of_le hle) (not_le.mpr hl)
    exact rwDistProb_eq_zero_of_gt hgt
  linarith

/-- `qffTruncWeight t τ ≤ 1`. -/
theorem qffTruncWeight_le_one (t τ : ℕ) : qffTruncWeight t τ ≤ 1 := by
  have h := one_sub_qffTruncWeight_eq_tail t τ
  have hnn : 0 ≤ ∑ l ∈ (Finset.range (t + 1)).filter (fun l ↦ 2 ^ τ ≤ l), rwDistProb t l :=
    Finset.sum_nonneg fun l _ ↦ rwDistProb_nonneg t l
  linarith

/-- Tail bound on `1 - qffTruncWeight t τ`: for `t ≥ 1`,
`1 - Z ≤ 2 exp(-(2^τ)² / (2t))`. -/
theorem one_sub_qffTruncWeight_le {t : ℕ} (ht : 0 < t) (τ : ℕ) :
    1 - qffTruncWeight t τ ≤ 2 * Real.exp (-(((2 ^ τ : ℕ) : ℝ) ^ 2) / (2 * (t : ℝ))) := by
  rw [one_sub_qffTruncWeight_eq_tail]
  exact sum_rwDistProb_tail_le ht (2 ^ τ)

/-- Real unit amplitude vector `v_l = √(p_l / Z)` prepared by `V_q` on the `τ`-qubit ancilla
register (`main.tex:500`), falling back to `|0^τ⟩` if `Z = 0` so `V_q` is always unitary. -/
noncomputable def qffPrepVec (t τ : ℕ) : ZMod (2 ^ τ) → ℝ :=
  fun l ↦
    if 0 < qffTruncWeight t τ then
      Real.sqrt (rwDistProb t l.val / qffTruncWeight t τ)
    else
      if l = 0 then 1 else 0

/-- `qffPrepVec t τ` has unit Euclidean norm for all `t, τ`. -/
theorem sum_sq_qffPrepVec (t τ : ℕ) : ∑ l : ZMod (2 ^ τ), qffPrepVec t τ l ^ 2 = 1 := by
  unfold qffPrepVec
  by_cases hpos : 0 < qffTruncWeight t τ
  · simp only [hpos, ↓reduceIte]
    have hsq : ∀ l : ZMod (2 ^ τ),
        Real.sqrt (rwDistProb t l.val / qffTruncWeight t τ) ^ 2 =
          rwDistProb t l.val / qffTruncWeight t τ := fun l ↦
      Real.sq_sqrt (div_nonneg (rwDistProb_nonneg t l.val) hpos.le)
    simp_rw [hsq]
    rw [← Finset.sum_div]
    exact div_self hpos.ne'
  · simp only [hpos, ↓reduceIte]
    have hterm : ∀ l : ZMod (2 ^ τ), (if l = 0 then (1 : ℝ) else 0) ^ 2 = if l = 0 then 1 else 0 :=
      fun l ↦ by split_ifs <;> norm_num
    simp_rw [hterm]
    rw [Finset.sum_ite_eq']
    simp

/-- Explicit state-preparation unitary `V_q` (`main.tex:500`) on `ZMod (2 ^ τ)` mapping `|0^τ⟩` to
`∑_{l=0}^{2^τ-1} √(p_l / Z) |l⟩`. -/
noncomputable def qffPrepUnitary (t τ : ℕ) : Matrix.unitaryGroup (ZMod (2 ^ τ)) ℂ :=
  householderUnitary (qffPrepVec t τ) 0 (sum_sq_qffPrepVec t τ)

/-- Column `0` of `V_q` equals `qffPrepVec t τ`. -/
theorem applyMatrix_qffPrepUnitary_ket_zero (t τ : ℕ) :
    applyMatrix (qffPrepUnitary t τ : Matrix (ZMod (2 ^ τ)) (ZMod (2 ^ τ)) ℂ) (ket 0) =
      WithLp.toLp 2 (fun l : ZMod (2 ^ τ) ↦ (qffPrepVec t τ l : ℂ)) :=
  applyMatrix_householderUnitary_ket (qffPrepVec t τ) 0 (sum_sq_qffPrepVec t τ)

/-- Row `0` of `V_q†` equals `qffPrepVec t τ`. -/
theorem qffPrepUnitary_inv_zero_apply (t τ : ℕ) (l : ZMod (2 ^ τ)) :
    (((qffPrepUnitary t τ)⁻¹ : Matrix.unitaryGroup (ZMod (2 ^ τ)) ℂ) :
        Matrix (ZMod (2 ^ τ)) (ZMod (2 ^ τ)) ℂ) 0 l =
      (qffPrepVec t τ l : ℂ) := by
  have hcol : (qffPrepUnitary t τ : Matrix (ZMod (2 ^ τ)) (ZMod (2 ^ τ)) ℂ) l 0 =
      (qffPrepVec t τ l : ℂ) := by
    have h := congrArg (fun u : EuclideanSpace ℂ (ZMod (2 ^ τ)) ↦ u.ofLp l)
      (applyMatrix_qffPrepUnitary_ket_zero t τ)
    rw [applyMatrix_apply, Matrix.mulVec, dotProduct] at h
    have ht : ∀ m : ZMod (2 ^ τ),
        (qffPrepUnitary t τ : Matrix (ZMod (2 ^ τ)) (ZMod (2 ^ τ)) ℂ) l m *
          (ket (0 : ZMod (2 ^ τ))).ofLp m =
          if m = 0 then (qffPrepUnitary t τ : Matrix (ZMod (2 ^ τ)) (ZMod (2 ^ τ)) ℂ) l 0
          else 0 := by
      intro m
      rw [ket_apply]
      by_cases hm : m = 0
      · subst hm; simp
      · simp [hm]
    simp_rw [ht] at h
    rw [Finset.sum_ite_eq'] at h
    simpa only [Finset.mem_univ, ↓reduceIte] using h
  change star ((qffPrepUnitary t τ : Matrix (ZMod (2 ^ τ)) (ZMod (2 ^ τ)) ℂ) l 0) = _
  rw [hcol]
  exact Complex.conj_ofReal _

/-- **Quantum Fast-Forwarding Unitary** `U_{qff}(W, t, τ) = (I ⊗ V_q†) W_ctrl (I ⊗ V_q)` on
`(V × V) × ZMod (2 ^ τ)` (`main.tex:500`). -/
noncomputable def qffUnitary [Fintype V] [DecidableEq V]
    (W : Matrix.unitaryGroup (V × V) ℂ) (t τ : ℕ) :
    Matrix.unitaryGroup ((V × V) × ZMod (2 ^ τ)) ℂ :=
  kroneckerUnitary (1 : Matrix.unitaryGroup (V × V) ℂ) (qffPrepUnitary t τ)⁻¹ *
    ctrlPow W (2 ^ τ) *
    kroneckerUnitary (1 : Matrix.unitaryGroup (V × V) ℂ) (qffPrepUnitary t τ)

/-- Controlled-`W` calls made by `qffUnitary W t τ`: `2^τ - 1` (`main.tex:493, 500`). -/
def qffControlledCalls (τ : ℕ) : ℕ :=
  2 ^ τ - 1

/-- Number of ancilla qubits in `Reg_3` used by `qffUnitary W t τ`: `τ` (`main.tex:493`). -/
def qffAncillas (τ : ℕ) : ℕ :=
  τ

/-- Orthogonal projection `Π_{v₀ 0} = I ⊗ |v₀⟩⟨v₀| ⊗ |0^τ⟩⟨0^τ|` on `(V × V) × ZMod (2 ^ τ)`
(`main.tex:499`). -/
noncomputable def projInitAncillaZero [DecidableEq V] (v₀ : V) {τ : ℕ}
    (Ψ : EuclideanSpace ℂ ((V × V) × ZMod (2 ^ τ))) :
    EuclideanSpace ℂ ((V × V) × ZMod (2 ^ τ)) :=
  WithLp.toLp 2 fun p ↦ if p.1.2 = v₀ ∧ p.2 = 0 then Ψ.ofLp p else 0

/-- Coordinate formula for `projInitAncillaZero`. -/
@[simp]
theorem projInitAncillaZero_apply [DecidableEq V] (v₀ : V) {τ : ℕ}
    (Ψ : EuclideanSpace ℂ ((V × V) × ZMod (2 ^ τ))) (p : (V × V) × ZMod (2 ^ τ)) :
    (projInitAncillaZero v₀ Ψ).ofLp p = if p.1.2 = v₀ ∧ p.2 = 0 then Ψ.ofLp p else 0 := by
  rfl

/-- `projInitAncillaZero v₀ Ψ = prodState (projInit v₀ (extractAncilla 0 Ψ)) (ket 0)`. -/
theorem projInitAncillaZero_eq_prodState [DecidableEq V] (v₀ : V) {τ : ℕ}
    (Ψ : EuclideanSpace ℂ ((V × V) × ZMod (2 ^ τ))) :
    projInitAncillaZero v₀ Ψ = prodState (projInit v₀ (extractAncilla 0 Ψ)) (ket 0) := by
  ext ⟨⟨x, y⟩, c⟩
  rw [projInitAncillaZero_apply, prodState_apply, projInit_apply, extractAncilla_apply, ket_apply]
  by_cases hy : y = v₀ <;> by_cases hc : c = 0 <;> simp [hy, hc]

/-- `extractAncilla 0` of `qffUnitary W t τ (|Ψ⟩ ⊗ |0^τ⟩)` is the weighted Chebyshev-power
superposition `∑_{l : ZMod (2^τ)} v_l² W^l |Ψ⟩`. -/
theorem extractAncilla_qffUnitary_zero [Fintype V] [DecidableEq V]
    (W : Matrix.unitaryGroup (V × V) ℂ) (t τ : ℕ) (Ψ : EuclideanSpace ℂ (V × V)) :
    extractAncilla (0 : ZMod (2 ^ τ))
        (applyMatrix (qffUnitary W t τ : Matrix ((V × V) × ZMod (2 ^ τ))
          ((V × V) × ZMod (2 ^ τ)) ℂ) (prodState Ψ (ket 0))) =
      ∑ l : ZMod (2 ^ τ),
        ((qffPrepVec t τ l ^ 2 : ℝ) : ℂ) •
          applyMatrix ((W : Matrix (V × V) (V × V) ℂ) ^ l.val) Ψ := by
  have h1 : applyMatrix
      (kroneckerUnitary (1 : Matrix.unitaryGroup (V × V) ℂ) (qffPrepUnitary t τ) :
        Matrix ((V × V) × ZMod (2 ^ τ)) ((V × V) × ZMod (2 ^ τ)) ℂ)
      (prodState Ψ (ket 0)) =
      ∑ l : ZMod (2 ^ τ), (qffPrepVec t τ l : ℂ) • prodState Ψ (ket l) := by
    rw [applyMatrix_kroneckerUnitary_prodState, OneMemClass.coe_one, applyMatrix_one,
      applyMatrix_qffPrepUnitary_ket_zero]
    ext ⟨x, m⟩
    rw [prodState_apply, WithLp.ofLp_sum, Finset.sum_apply]
    have hterm : ∀ l : ZMod (2 ^ τ),
        ((qffPrepVec t τ l : ℂ) • prodState Ψ (ket l)).ofLp (x, m) =
          if l = m then Ψ.ofLp x * (qffPrepVec t τ m : ℂ) else 0 := by
      intro l
      rw [PiLp.smul_apply, smul_eq_mul, prodState_apply, ket_apply]
      by_cases hlm : l = m
      · subst hlm; simp [mul_comm]
      · simp [hlm, Ne.symm hlm]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq']
    simp
  have h2 : applyMatrix
      (ctrlPow W (2 ^ τ) : Matrix ((V × V) × ZMod (2 ^ τ)) ((V × V) × ZMod (2 ^ τ)) ℂ)
      (∑ l : ZMod (2 ^ τ), (qffPrepVec t τ l : ℂ) • prodState Ψ (ket l)) =
      ∑ l : ZMod (2 ^ τ),
        (qffPrepVec t τ l : ℂ) •
          prodState (applyMatrix ((W : Matrix (V × V) (V × V) ℂ) ^ l.val) Ψ) (ket l) := by
    rw [applyMatrix_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [applyMatrix_smul, applyMatrix_ctrlPow_prodState_ket]
  have h3 : applyMatrix (qffUnitary W t τ : Matrix ((V × V) × ZMod (2 ^ τ))
        ((V × V) × ZMod (2 ^ τ)) ℂ) (prodState Ψ (ket 0)) =
      ∑ l : ZMod (2 ^ τ),
        (qffPrepVec t τ l : ℂ) •
          prodState (applyMatrix ((W : Matrix (V × V) (V × V) ℂ) ^ l.val) Ψ)
            (applyMatrix (((qffPrepUnitary t τ)⁻¹ : Matrix.unitaryGroup (ZMod (2 ^ τ)) ℂ) :
              Matrix (ZMod (2 ^ τ)) (ZMod (2 ^ τ)) ℂ) (ket l)) := by
    dsimp only [qffUnitary]
    rw [Submonoid.coe_mul, Submonoid.coe_mul, applyMatrix_mul, applyMatrix_mul, h1, h2,
      applyMatrix_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [applyMatrix_smul, applyMatrix_kroneckerUnitary_prodState, OneMemClass.coe_one,
      applyMatrix_one]
  rw [h3, extractAncilla_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [extractAncilla_smul]
  ext x
  rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, extractAncilla_apply,
    prodState_apply]
  have hket0 :
      (applyMatrix (((qffPrepUnitary t τ)⁻¹ : Matrix.unitaryGroup (ZMod (2 ^ τ)) ℂ) :
        Matrix (ZMod (2 ^ τ)) (ZMod (2 ^ τ)) ℂ) (ket l)).ofLp (0 : ZMod (2 ^ τ)) =
        (qffPrepVec t τ l : ℂ) := by
    rw [applyMatrix_apply, Matrix.mulVec, dotProduct]
    have ht : ∀ m : ZMod (2 ^ τ),
        (((qffPrepUnitary t τ)⁻¹ : Matrix.unitaryGroup (ZMod (2 ^ τ)) ℂ) :
          Matrix (ZMod (2 ^ τ)) (ZMod (2 ^ τ)) ℂ) 0 m * (ket l).ofLp m =
          if m = l then (qffPrepVec t τ l : ℂ) else 0 := by
      intro m
      rw [ket_apply]
      by_cases hml : m = l
      · subst hml
        simp only [↓reduceIte, mul_one]
        exact qffPrepUnitary_inv_zero_apply t τ m
      · simp [hml]
    simp_rw [ht]
    rw [Finset.sum_ite_eq']
    simp
  rw [hket0, Complex.ofReal_pow, sq]
  ring

/-- `qffUnitary W t τ` fixes `|Ψ⟩ ⊗ |0^τ⟩` exactly whenever `W |Ψ⟩ = |Ψ⟩`. -/
theorem qffUnitary_apply_fixed [Fintype V] [DecidableEq V]
    (W : Matrix.unitaryGroup (V × V) ℂ) (t τ : ℕ) {Ψ : EuclideanSpace ℂ (V × V)}
    (hfix : applyMatrix (W : Matrix (V × V) (V × V) ℂ) Ψ = Ψ) :
    applyMatrix (qffUnitary W t τ : Matrix ((V × V) × ZMod (2 ^ τ))
        ((V × V) × ZMod (2 ^ τ)) ℂ) (prodState Ψ (ket 0)) =
      prodState Ψ (ket 0) := by
  have hpow : ∀ m : ℕ, applyMatrix ((W : Matrix (V × V) (V × V) ℂ) ^ m) Ψ = Ψ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', applyMatrix_mul, ih, hfix]
  let Φ := applyMatrix (qffUnitary W t τ : Matrix ((V × V) × ZMod (2 ^ τ))
    ((V × V) × ZMod (2 ^ τ)) ℂ) (prodState Ψ (ket 0))
  have hextr : extractAncilla (0 : ZMod (2 ^ τ)) Φ = Ψ := by
    change extractAncilla 0 (applyMatrix _ (prodState Ψ (ket 0))) = Ψ
    rw [extractAncilla_qffUnitary_zero]
    simp_rw [hpow]
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, sum_sq_qffPrepVec, Complex.ofReal_one, one_smul]
  have hnorm_eq : ‖Φ‖ ^ 2 = ‖Ψ‖ ^ 2 := by
    have hnorm : ‖Φ‖ = ‖Ψ‖ := by
      dsimp only [Φ]
      rw [norm_applyMatrix_unitary, norm_prodState, norm_ket, mul_one]
    rw [hnorm]
  have hzero_rest : ∀ (x : V × V) (c : ZMod (2 ^ τ)), c ≠ 0 → Φ.ofLp (x, c) = 0 := by
    have hsum_all :
        ∑ c : ZMod (2 ^ τ), ∑ x : V × V, ‖Φ.ofLp (x, c)‖ ^ 2 = ‖Ψ‖ ^ 2 := by
      rw [← hnorm_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right]
    have hzero_slice : ∑ x : V × V, ‖Φ.ofLp (x, 0)‖ ^ 2 = ‖Ψ‖ ^ 2 := by
      rw [← hextr, EuclideanSpace.norm_sq_eq]
      simp only [extractAncilla_apply]
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun c : ZMod (2 ^ τ) ↦ ∑ x : V × V, ‖Φ.ofLp (x, c)‖ ^ 2)
      (Finset.mem_univ (0 : ZMod (2 ^ τ)))
    rw [hsum_all, hzero_slice] at hsplit
    have hrest0 : ∑ c ∈ Finset.univ.erase (0 : ZMod (2 ^ τ)),
        ∑ x : V × V, ‖Φ.ofLp (x, c)‖ ^ 2 = 0 := by linarith
    intro x c hc
    have hc0 : ∑ y : V × V, ‖Φ.ofLp (y, c)‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp
        hrest0 c (Finset.mem_erase.mpr ⟨hc, Finset.mem_univ c⟩)
    have hx0 : ‖Φ.ofLp (x, c)‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hc0 x (Finset.mem_univ x)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx0)
  ext ⟨x, c⟩
  change Φ.ofLp (x, c) = (prodState Ψ (ket 0)).ofLp (x, c)
  by_cases hc : c = 0
  · subst hc
    have hx := congrArg (fun u : EuclideanSpace ℂ (V × V) ↦ u.ofLp x) hextr
    simp only [extractAncilla_apply] at hx
    rw [hx, prodState_apply, ket_apply]
    simp
  · rw [hzero_rest x c hc, prodState_apply, ket_apply]
    simp [hc]

/-- Scalar Chebyshev polynomial evaluated by `qffUnitary` on eigenphase `φ`:
`∑_{l : ZMod (2^τ)} v_l² cos(l φ)`. -/
noncomputable def qffPolyVal (t τ : ℕ) (φ : ℝ) : ℝ :=
  ∑ l : ZMod (2 ^ τ), qffPrepVec t τ l ^ 2 * Real.cos ((l.val : ℝ) * φ)

/-- Approximation error of `qffPolyVal t τ φ` vs `cos^t φ` whenever `0 < qffTruncWeight t τ`:
`|qffPolyVal t τ φ - cos^t φ| ≤ 2 (1 - Z)`. -/
theorem abs_qffPolyVal_sub_cos_pow_le {t τ : ℕ} (hpos : 0 < qffTruncWeight t τ) (φ : ℝ) :
    |qffPolyVal t τ φ - Real.cos φ ^ t| ≤ 2 * (1 - qffTruncWeight t τ) := by
  have hpoly : qffPolyVal t τ φ =
      ∑ l ∈ Finset.range (2 ^ τ),
        (rwDistProb t l / qffTruncWeight t τ) * Real.cos ((l : ℝ) * φ) := by
    unfold qffPolyVal qffPrepVec
    simp only [hpos, ↓reduceIte]
    have hterm : ∀ l : ZMod (2 ^ τ),
        Real.sqrt (rwDistProb t l.val / qffTruncWeight t τ) ^ 2 * Real.cos ((l.val : ℝ) * φ) =
          (rwDistProb t l.val / qffTruncWeight t τ) * Real.cos ((l.val : ℝ) * φ) := fun l ↦ by
      rw [Real.sq_sqrt (div_nonneg (rwDistProb_nonneg t l.val) hpos.le)]
    simp_rw [hterm]
    refine Finset.sum_bij (fun (l : ZMod (2 ^ τ)) _ ↦ l.val) ?_ ?_ ?_ ?_
    · intro l _; exact Finset.mem_range.mpr l.val_lt
    · intro a _ b _ hab; exact (ZMod.val_injective (2 ^ τ)) hab
    · intro m hm
      exact ⟨(m : ZMod (2 ^ τ)), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hm)⟩
    · intro l _; rfl
  rw [hpoly, cos_pow_eq_sum_rwDistProb t φ]
  have hsplit := (Finset.sum_filter_add_sum_filter_not (s := Finset.range (t + 1))
    (p := fun l ↦ 2 ^ τ ≤ l) (f := fun l ↦ rwDistProb t l * Real.cos ((l : ℝ) * φ))).symm
  have hhead :
      ∑ l ∈ (Finset.range (t + 1)).filter (fun l ↦ ¬2 ^ τ ≤ l),
          rwDistProb t l * Real.cos ((l : ℝ) * φ) =
        ∑ l ∈ Finset.range (2 ^ τ), rwDistProb t l * Real.cos ((l : ℝ) * φ) := by
    have hsub : (Finset.range (t + 1)).filter (fun l ↦ ¬2 ^ τ ≤ l) ⊆ Finset.range (2 ^ τ) := by
      intro l hl
      rw [Finset.mem_filter, not_le] at hl
      exact Finset.mem_range.mpr hl.2
    refine Finset.sum_subset hsub fun l hl hnot ↦ ?_
    rw [Finset.mem_range] at hl
    rw [Finset.mem_filter, Finset.mem_range, not_and] at hnot
    have hgt : t < l := by
      by_contra hle
      push Not at hle
      exact hnot (Nat.lt_succ_of_le hle) (not_le.mpr hl)
    rw [rwDistProb_eq_zero_of_gt hgt, zero_mul]
  rw [hsplit, hhead]
  have hdiff :
      (∑ l ∈ Finset.range (2 ^ τ),
          (rwDistProb t l / qffTruncWeight t τ) * Real.cos ((l : ℝ) * φ)) -
        ((∑ l ∈ (Finset.range (t + 1)).filter (fun l ↦ 2 ^ τ ≤ l),
            rwDistProb t l * Real.cos ((l : ℝ) * φ)) +
          ∑ l ∈ Finset.range (2 ^ τ), rwDistProb t l * Real.cos ((l : ℝ) * φ)) =
        (∑ l ∈ Finset.range (2 ^ τ),
            (rwDistProb t l / qffTruncWeight t τ - rwDistProb t l) * Real.cos ((l : ℝ) * φ)) -
          ∑ l ∈ (Finset.range (t + 1)).filter (fun l ↦ 2 ^ τ ≤ l),
            rwDistProb t l * Real.cos ((l : ℝ) * φ) := by
    have hsub_sum :
        (∑ l ∈ Finset.range (2 ^ τ),
            (rwDistProb t l / qffTruncWeight t τ) * Real.cos ((l : ℝ) * φ)) -
          ∑ l ∈ Finset.range (2 ^ τ), rwDistProb t l * Real.cos ((l : ℝ) * φ) =
          ∑ l ∈ Finset.range (2 ^ τ),
            (rwDistProb t l / qffTruncWeight t τ - rwDistProb t l) * Real.cos ((l : ℝ) * φ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    linarith
  rw [hdiff]
  have hZ_le : qffTruncWeight t τ ≤ 1 := qffTruncWeight_le_one t τ
  have hpart1 :
      |∑ l ∈ Finset.range (2 ^ τ),
          (rwDistProb t l / qffTruncWeight t τ - rwDistProb t l) * Real.cos ((l : ℝ) * φ)| ≤
        1 - qffTruncWeight t τ := by
    calc |∑ l ∈ Finset.range (2 ^ τ),
            (rwDistProb t l / qffTruncWeight t τ - rwDistProb t l) * Real.cos ((l : ℝ) * φ)|
        ≤ ∑ l ∈ Finset.range (2 ^ τ),
            |(rwDistProb t l / qffTruncWeight t τ - rwDistProb t l) * Real.cos ((l : ℝ) * φ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l ∈ Finset.range (2 ^ τ),
            (rwDistProb t l / qffTruncWeight t τ - rwDistProb t l) := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          rw [abs_mul]
          have hnn : 0 ≤ rwDistProb t l / qffTruncWeight t τ - rwDistProb t l := by
            have : rwDistProb t l * (1 - qffTruncWeight t τ) / qffTruncWeight t τ =
                rwDistProb t l / qffTruncWeight t τ - rwDistProb t l := by
              field_simp [hpos.ne']
            rw [← this]
            exact div_nonneg (mul_nonneg (rwDistProb_nonneg t l) (by linarith)) hpos.le
          rw [abs_of_nonneg hnn]
          exact mul_le_of_le_one_right hnn (Real.abs_cos_le_one _)
      _ = (∑ l ∈ Finset.range (2 ^ τ), rwDistProb t l) / qffTruncWeight t τ -
            ∑ l ∈ Finset.range (2 ^ τ), rwDistProb t l := by
          rw [Finset.sum_sub_distrib, Finset.sum_div]
      _ = 1 - qffTruncWeight t τ := by
          rw [← qffTruncWeight_eq_sum_range, div_self hpos.ne']
  have hpart2 :
      |∑ l ∈ (Finset.range (t + 1)).filter (fun l ↦ 2 ^ τ ≤ l),
          rwDistProb t l * Real.cos ((l : ℝ) * φ)| ≤
        1 - qffTruncWeight t τ := by
    rw [one_sub_qffTruncWeight_eq_tail]
    calc |∑ l ∈ (Finset.range (t + 1)).filter (fun l ↦ 2 ^ τ ≤ l),
            rwDistProb t l * Real.cos ((l : ℝ) * φ)|
        ≤ ∑ l ∈ (Finset.range (t + 1)).filter (fun l ↦ 2 ^ τ ≤ l),
            |rwDistProb t l * Real.cos ((l : ℝ) * φ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l ∈ (Finset.range (t + 1)).filter (fun l ↦ 2 ^ τ ≤ l), rwDistProb t l := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (rwDistProb_nonneg t l)]
          exact mul_le_of_le_one_right (rwDistProb_nonneg t l) (Real.abs_cos_le_one _)
  calc |((∑ l ∈ Finset.range (2 ^ τ),
            (rwDistProb t l / qffTruncWeight t τ - rwDistProb t l) * Real.cos ((l : ℝ) * φ)) -
          ∑ l ∈ (Finset.range (t + 1)).filter (fun l ↦ 2 ^ τ ≤ l),
            rwDistProb t l * Real.cos ((l : ℝ) * φ))|
      ≤ |∑ l ∈ Finset.range (2 ^ τ),
            (rwDistProb t l / qffTruncWeight t τ - rwDistProb t l) * Real.cos ((l : ℝ) * φ)| +
          |∑ l ∈ (Finset.range (t + 1)).filter (fun l ↦ 2 ^ τ ≤ l),
            rwDistProb t l * Real.cos ((l : ℝ) * φ)| := abs_sub _ _
    _ ≤ (1 - qffTruncWeight t τ) + (1 - qffTruncWeight t τ) := add_le_add hpart1 hpart2
    _ = 2 * (1 - qffTruncWeight t τ) := by ring

/-- Helper: `projInit v₀` commutes with finite sums. -/
private theorem projInit_sum {α : Type*} [DecidableEq V] (s : Finset α) (v₀ : V)
    (f : α → EuclideanSpace ℂ (V × V)) :
    projInit v₀ (∑ a ∈ s, f a) = ∑ a ∈ s, projInit v₀ (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext p; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, projInit_add, ih, Finset.sum_insert ha]

/-- Helper: `prodState` commutes with finite sums in its first argument. -/
private theorem prodState_sum_left {α ι κ : Type*} (s : Finset α)
    (f : α → EuclideanSpace ℂ ι) (φ : EuclideanSpace ℂ κ) :
    prodState (∑ a ∈ s, f a) φ = ∑ a ∈ s, prodState (f a) φ := by
  ext ⟨x, y⟩
  simp only [prodState_apply, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_mul]

/-- Action of `Π_{v₀ 0} U_{qff}(W(P), t, τ)` on an eigenvector state `|v_k⟩|v₀⟩|0^τ⟩`. -/
theorem projInitAncillaZero_qffUnitary_eigenvector [Fintype V] [DecidableEq V]
    (P : MarkovChain V) (v₀ k : V) (t τ : ℕ) :
    projInitAncillaZero v₀
        (applyMatrix (qffUnitary (walkOperator P v₀) t τ :
          Matrix ((V × V) × ZMod (2 ^ τ)) ((V × V) × ZMod (2 ^ τ)) ℂ)
          (prodState (prodState (discEigenvector P k) (ket v₀)) (ket 0))) =
      (qffPolyVal t τ (discEigenphase P k) : ℂ) •
        prodState (prodState (discEigenvector P k) (ket v₀)) (ket 0) := by
  rw [projInitAncillaZero_eq_prodState, extractAncilla_qffUnitary_zero, projInit_sum]
  have hterm : ∀ l : ZMod (2 ^ τ),
      projInit v₀ (((qffPrepVec t τ l ^ 2 : ℝ) : ℂ) •
          applyMatrix ((walkOperator P v₀ : Matrix (V × V) (V × V) ℂ) ^ l.val)
            (prodState (discEigenvector P k) (ket v₀))) =
        (((qffPrepVec t τ l ^ 2 * Real.cos ((l.val : ℝ) * discEigenphase P k) : ℝ) : ℂ)) •
          prodState (discEigenvector P k) (ket v₀) := by
    intro l
    rw [projInit_smul, projInit_walkOperator_pow_eigenvector, smul_smul, ← Complex.ofReal_mul]
  simp_rw [hterm]
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, prodState_smul_left]
  rfl

/-- Power action of the complexified discriminant matrix `D(P)^t` on `|v_k⟩`. -/
theorem applyMatrix_discriminant_pow_eigenvector [Fintype V] [DecidableEq V]
    (P : MarkovChain V) (k : V) (t : ℕ) :
    applyMatrix (((discriminantMatrix P).map Complex.ofReal) ^ t) (discEigenvector P k) =
      ((Real.cos (discEigenphase P k) ^ t : ℝ) : ℂ) • discEigenvector P k := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', applyMatrix_mul, ih, applyMatrix_smul, applyMatrix_discriminant_eigenvector,
      smul_smul, ← cos_discEigenphase P k, ← Complex.ofReal_mul, ← pow_succ]

/-- Helper: `projInitAncillaZero v₀` is linear (`add`, `smul`, `sum`). -/
private theorem projInitAncillaZero_add [DecidableEq V] (v₀ : V) {τ : ℕ}
    (Ψ Φ : EuclideanSpace ℂ ((V × V) × ZMod (2 ^ τ))) :
    projInitAncillaZero v₀ (Ψ + Φ) = projInitAncillaZero v₀ Ψ + projInitAncillaZero v₀ Φ := by
  ext p
  simp only [projInitAncillaZero_apply, PiLp.add_apply]
  split_ifs <;> simp

private theorem projInitAncillaZero_smul [DecidableEq V] (v₀ : V) {τ : ℕ} (c : ℂ)
    (Ψ : EuclideanSpace ℂ ((V × V) × ZMod (2 ^ τ))) :
    projInitAncillaZero v₀ (c • Ψ) = c • projInitAncillaZero v₀ Ψ := by
  ext p
  simp only [projInitAncillaZero_apply, PiLp.smul_apply, smul_eq_mul]
  split_ifs <;> simp

private theorem projInitAncillaZero_sum {α : Type*} [DecidableEq V] (s : Finset α) (v₀ : V)
    {τ : ℕ} (f : α → EuclideanSpace ℂ ((V × V) × ZMod (2 ^ τ))) :
    projInitAncillaZero v₀ (∑ a ∈ s, f a) = ∑ a ∈ s, projInitAncillaZero v₀ (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext p; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, projInitAncillaZero_add, ih, Finset.sum_insert ha]

/-- Helper: Parseval identity in the orthonormal eigenbasis `{|v_k⟩}` of `D(P)`. -/
private theorem norm_sq_sum_smul_discEigenvector [Fintype V] [DecidableEq V]
    (P : MarkovChain V) (c : V → ℂ) :
    ‖∑ k : V, c k • discEigenvector P k‖ ^ 2 = ∑ k : V, ‖c k‖ ^ 2 := by
  have horth := orthonormal_iff_ite.mp (discEigenvector_orthonormal P)
  have hinner :
      inner ℂ (∑ k : V, c k • discEigenvector P k) (∑ j : V, c j • discEigenvector P j) =
        ((∑ k : V, ‖c k‖ ^ 2 : ℝ) : ℂ) := by
    rw [sum_inner]
    trans ∑ k : V, ((‖c k‖ ^ 2 : ℝ) : ℂ)
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inner_sum]
      have hterm : ∀ j : V,
          inner ℂ (c k • discEigenvector P k) (c j • discEigenvector P j) =
            if j = k then ((‖c k‖ ^ 2 : ℝ) : ℂ) else 0 := by
        intro j
        rw [inner_smul_left, inner_smul_right, horth k j]
        by_cases hjk : j = k
        · subst hjk
          simp only [↓reduceIte, mul_one]
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        · simp [hjk, Ne.symm hjk]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq']
      simp
    · rw [Complex.ofReal_sum]
  have hinner_norm :
      inner ℂ (∑ k : V, c k • discEigenvector P k) (∑ k : V, c k • discEigenvector P k) =
        ((‖∑ k : V, c k • discEigenvector P k‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    simp
  exact Complex.ofReal_injective (hinner_norm.symm.trans hinner)

/-- **Lemma 3 (`lem:quantum fast-forwarding`, `eq:close`, `main.tex:490–500`)**:
For any Markov chain `P` on `V`, reference vertex `v₀ : V`, time `t ≥ 1`, precision
`ε₁ ∈ (0, 1]`, and ancilla width `τ` satisfying `√(2 t ln(4 / ε₁)) ≤ 2^τ`, the quantum
fast-forwarding unitary `U_{qff}(W(P), t, τ)` satisfies for EVERY `ψ ∈ ℂ^V`:
`‖Π_{v₀ 0} U_{qff}(W(P), t, τ) (|ψ⟩|v₀⟩|0^τ⟩) - (D(P)^t |ψ⟩)|v₀⟩|0^τ⟩‖ ≤ ε₁ ‖ψ‖`. -/
theorem lemma_3_quantum_fast_forwarding [Fintype V] [DecidableEq V]
    (P : MarkovChain V) (v₀ : V) {t : ℕ} (ht : 0 < t) {ε₁ : ℝ}
    (hε₁_pos : 0 < ε₁) (hε₁_le : ε₁ ≤ 1) {τ : ℕ}
    (hτ : Real.sqrt (2 * (t : ℝ) * Real.log (4 / ε₁)) ≤ ((2 ^ τ : ℕ) : ℝ))
    (ψ : EuclideanSpace ℂ V) :
    ‖projInitAncillaZero v₀
        (applyMatrix (qffUnitary (walkOperator P v₀) t τ :
          Matrix ((V × V) × ZMod (2 ^ τ)) ((V × V) × ZMod (2 ^ τ)) ℂ)
          (prodState (prodState ψ (ket v₀)) (ket 0))) -
      prodState (prodState (applyMatrix (((discriminantMatrix P).map Complex.ofReal) ^ t) ψ)
        (ket v₀)) (ket 0)‖ ≤ ε₁ * ‖ψ‖ := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hlog_nn : 0 ≤ Real.log (4 / ε₁) := by
    refine Real.log_nonneg ?_
    rw [one_le_div hε₁_pos]
    linarith
  have hsq_ge : 2 * (t : ℝ) * Real.log (4 / ε₁) ≤ ((2 ^ τ : ℕ) : ℝ) ^ 2 := by
    calc 2 * (t : ℝ) * Real.log (4 / ε₁)
        = Real.sqrt (2 * (t : ℝ) * Real.log (4 / ε₁)) ^ 2 :=
          (Real.sq_sqrt (by positivity)).symm
      _ ≤ ((2 ^ τ : ℕ) : ℝ) ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hτ 2
  have hexp_le : Real.exp (-(((2 ^ τ : ℕ) : ℝ) ^ 2) / (2 * (t : ℝ))) ≤ ε₁ / 4 := by
    have harg : -(((2 ^ τ : ℕ) : ℝ) ^ 2) / (2 * (t : ℝ)) ≤ -Real.log (4 / ε₁) := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    calc Real.exp (-(((2 ^ τ : ℕ) : ℝ) ^ 2) / (2 * (t : ℝ)))
        ≤ Real.exp (-Real.log (4 / ε₁)) := Real.exp_le_exp.mpr harg
      _ = (Real.exp (Real.log (4 / ε₁)))⁻¹ := Real.exp_neg _
      _ = (4 / ε₁)⁻¹ := by rw [Real.exp_log (by positivity)]
      _ = ε₁ / 4 := by field_simp [hε₁_pos.ne']
  have htail_le : 1 - qffTruncWeight t τ ≤ ε₁ / 2 := by
    have h1 := one_sub_qffTruncWeight_le ht τ
    linarith
  have hZ_pos : 0 < qffTruncWeight t τ := by linarith
  have herr_k : ∀ k : V,
      |qffPolyVal t τ (discEigenphase P k) - Real.cos (discEigenphase P k) ^ t| ≤ ε₁ := by
    intro k
    calc |qffPolyVal t τ (discEigenphase P k) - Real.cos (discEigenphase P k) ^ t|
        ≤ 2 * (1 - qffTruncWeight t τ) := abs_qffPolyVal_sub_cos_pow_le hZ_pos _
      _ ≤ 2 * (ε₁ / 2) := by linarith
      _ = ε₁ := by ring
  let c : V → ℂ := fun k ↦ inner ℂ (discEigenvector P k) ψ
  have hψ : ψ = ∑ k : V, c k • discEigenvector P k := eq_sum_inner_discEigenvector P ψ
  have hlhs_exp :
      projInitAncillaZero v₀
        (applyMatrix (qffUnitary (walkOperator P v₀) t τ :
          Matrix ((V × V) × ZMod (2 ^ τ)) ((V × V) × ZMod (2 ^ τ)) ℂ)
          (prodState (prodState ψ (ket v₀)) (ket 0))) =
        prodState (prodState
          (∑ k : V, (c k * (qffPolyVal t τ (discEigenphase P k) : ℂ)) • discEigenvector P k)
          (ket v₀)) (ket 0) := by
    conv_lhs => rw [hψ]
    rw [prodState_sum_left, prodState_sum_left, applyMatrix_sum, projInitAncillaZero_sum,
      prodState_sum_left, prodState_sum_left]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [prodState_smul_left, prodState_smul_left, applyMatrix_smul, projInitAncillaZero_smul,
      projInitAncillaZero_qffUnitary_eigenvector, smul_smul, prodState_smul_left,
      prodState_smul_left]
  have hrhs_exp :
      prodState (prodState (applyMatrix (((discriminantMatrix P).map Complex.ofReal) ^ t) ψ)
        (ket v₀)) (ket (0 : ZMod (2 ^ τ))) =
        prodState (prodState
          (∑ k : V, (c k * ((Real.cos (discEigenphase P k) ^ t : ℝ) : ℂ)) • discEigenvector P k)
          (ket v₀)) (ket (0 : ZMod (2 ^ τ))) := by
    conv_lhs => rw [hψ]
    rw [applyMatrix_sum]
    congr 2
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [applyMatrix_smul, applyMatrix_discriminant_pow_eigenvector, smul_smul]
  have hdiff_vec :
      projInitAncillaZero v₀
        (applyMatrix (qffUnitary (walkOperator P v₀) t τ :
          Matrix ((V × V) × ZMod (2 ^ τ)) ((V × V) × ZMod (2 ^ τ)) ℂ)
          (prodState (prodState ψ (ket v₀)) (ket (0 : ZMod (2 ^ τ))))) -
      prodState (prodState (applyMatrix (((discriminantMatrix P).map Complex.ofReal) ^ t) ψ)
        (ket v₀)) (ket (0 : ZMod (2 ^ τ))) =
      prodState (prodState
        (∑ k : V,
          (c k * ((qffPolyVal t τ (discEigenphase P k) -
              Real.cos (discEigenphase P k) ^ t : ℝ) : ℂ)) • discEigenvector P k)
        (ket v₀)) (ket (0 : ZMod (2 ^ τ))) := by
    rw [hlhs_exp, hrhs_exp]
    ext ⟨⟨x, y⟩, a⟩
    simp only [PiLp.sub_apply, prodState_apply, WithLp.ofLp_sum, Finset.sum_apply,
      PiLp.smul_apply, smul_eq_mul, Complex.ofReal_sub]
    rw [← sub_mul, ← sub_mul, ← Finset.sum_sub_distrib]
    congr 2
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hdiff_vec, norm_prodState, norm_prodState, norm_ket, norm_ket, mul_one, mul_one]
  have hnorm_sq :
      ‖∑ k : V, (c k * ((qffPolyVal t τ (discEigenphase P k) -
          Real.cos (discEigenphase P k) ^ t : ℝ) : ℂ)) • discEigenvector P k‖ ^ 2 ≤
        (ε₁ * ‖ψ‖) ^ 2 := by
    rw [norm_sq_sum_smul_discEigenvector, mul_pow]
    have hψ_sq : ‖ψ‖ ^ 2 = ∑ k : V, ‖c k‖ ^ 2 := by
      conv_lhs => rw [hψ]
      exact norm_sq_sum_smul_discEigenvector P c
    rw [hψ_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    have hle := pow_le_pow_left₀ (abs_nonneg _) (herr_k k) 2
    calc ‖c k‖ ^ 2 * |qffPolyVal t τ (discEigenphase P k) - Real.cos (discEigenphase P k) ^ t| ^ 2
        ≤ ‖c k‖ ^ 2 * ε₁ ^ 2 := mul_le_mul_of_nonneg_left hle (sq_nonneg _)
      _ = ε₁ ^ 2 * ‖c k‖ ^ 2 := mul_comm _ _
  nlinarith [norm_nonneg (∑ k : V, (c k * ((qffPolyVal t τ (discEigenphase P k) -
    Real.cos (discEigenphase P k) ^ t : ℝ) : ℂ)) • discEigenvector P k),
    mul_nonneg hε₁_pos.le (norm_nonneg ψ)]

/-- **Lemma 3 complexity bounds (`main.tex:493`)**: choosing `τ = ⌈log₂ ⌈√(2 t ln(4 / ε₁))⌉⌉`
satisfies the hypothesis of `lemma_3_quantum_fast_forwarding`, invokes the controlled-`W` operator
`qffControlledCalls τ = 2^τ - 1 = Θ(√(t log(ε₁⁻¹)))` times, and uses `τ = ⌈log₂ Γ⌉` ancillas. -/
theorem lemma_3_complexity_bounds {t : ℕ} (ht : 0 < t) {ε₁ : ℝ}
    (hε₁_pos : 0 < ε₁) (hε₁_le : ε₁ ≤ 1) :
    let Γ : ℕ := ⌈Real.sqrt (2 * (t : ℝ) * Real.log (4 / ε₁))⌉₊
    let τ : ℕ := Nat.clog 2 Γ
    Real.sqrt (2 * (t : ℝ) * Real.log (4 / ε₁)) ≤ ((2 ^ τ : ℕ) : ℝ) ∧
      (qffControlledCalls τ : ℝ) ≤ 2 * Real.sqrt (2 * (t : ℝ) * Real.log (4 / ε₁)) + 1 ∧
      qffAncillas τ = Nat.clog 2 Γ := by
  intro Γ τ
  have hlog_ge_one : 1 ≤ Real.log (4 / ε₁) := by
    have h4 : Real.exp 1 ≤ 4 / ε₁ := by
      have hexp1 : Real.exp 1 ≤ 4 := by
        have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
          have := Real.add_one_le_exp (-(1 / 2 : ℝ))
          linarith
        have hle2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          rw [Real.exp_neg] at hhalf
          have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
          rw [le_inv_comm₀ (by norm_num) hpos] at hhalf
          linarith
        have hsq : Real.exp 1 = Real.exp (1 / 2 : ℝ) ^ 2 := by
          rw [sq, ← Real.exp_add]
          norm_num
        rw [hsq]
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have hdiv : (4 : ℝ) ≤ 4 / ε₁ := by
        rw [le_div_iff₀ hε₁_pos]
        nlinarith
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (4 / ε₁) := Real.log_le_log (Real.exp_pos 1) h4
  have hrad_ge_two : (2 : ℝ) ≤ 2 * (t : ℝ) * Real.log (4 / ε₁) := by
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    nlinarith
  have hsqrt_gt_one : 1 < Real.sqrt (2 * (t : ℝ) * Real.log (4 / ε₁)) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  have hΓ_ge_two : 2 ≤ Γ := by
    have h1 : 1 < Γ := Nat.lt_ceil.mpr (by exact_mod_cast hsqrt_gt_one)
    omega
  have hpow_ge : Γ ≤ 2 ^ τ := Nat.le_pow_clog (by norm_num) Γ
  have hτ_pos : 0 < τ := by
    by_contra h0
    have hτ0 : τ = 0 := Nat.eq_zero_of_not_pos h0
    rw [hτ0, pow_zero] at hpow_ge
    omega
  have hpow_lt : 2 ^ (τ - 1) < Γ := by
    have hlt : τ - 1 < Nat.clog 2 Γ := Nat.sub_lt hτ_pos (by norm_num)
    exact (Nat.lt_clog_iff_pow_lt (by norm_num)).mp hlt
  have hpow_le_two_Γ : 2 ^ τ ≤ 2 * Γ - 1 := by
    have hsplit : 2 ^ τ = 2 * 2 ^ (τ - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hτ_pos, pow_succ']
    omega
  refine ⟨?_, ?_, rfl⟩
  · calc Real.sqrt (2 * (t : ℝ) * Real.log (4 / ε₁))
        ≤ (Γ : ℝ) := Nat.le_ceil _
      _ ≤ ((2 ^ τ : ℕ) : ℝ) := by exact_mod_cast hpow_ge
  · have hΓ_lt : (Γ : ℝ) < Real.sqrt (2 * (t : ℝ) * Real.log (4 / ε₁)) + 1 :=
      Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
    have hcalls : qffControlledCalls τ ≤ 2 * Γ - 2 := by
      unfold qffControlledCalls
      omega
    have hcalls_real : (qffControlledCalls τ : ℝ) ≤ 2 * (Γ : ℝ) - 2 := by
      have h2 : 2 ≤ 2 * Γ := by omega
      have hcast : ((2 * Γ - 2 : ℕ) : ℝ) = 2 * (Γ : ℝ) - 2 := by
        rw [Nat.cast_sub h2]
        push_cast
        ring
      calc (qffControlledCalls τ : ℝ)
          ≤ ((2 * Γ - 2 : ℕ) : ℝ) := by exact_mod_cast hcalls
        _ = 2 * (Γ : ℝ) - 2 := hcast
    linarith

end QuantumFastForwarding

end

end Papers.arxiv_2209_04162
