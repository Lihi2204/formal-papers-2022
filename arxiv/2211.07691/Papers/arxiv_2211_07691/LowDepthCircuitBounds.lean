module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashanth Amireddy, Ankit Garg, Neeraj
   Kayal, Chandan Saha, Bhargav Thankey, "Low-depth arithmetic circuit lower bounds via shifted
   partials", arXiv:2211.07691, https://arxiv.org/abs/2211.07691. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07691.LowDepthBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.Finite.Basic

/-!
# Low-Depth Circuit Lower Bounds, Shifted Partials Barrier, and Non-Vacuity Witnesses

Formalization of:
- Corollary 4.12 (`cor:gen-lb`, `sec_low_depth_lb.tex:318-323`): `low_depth_circuit_imm_lb` and
  `low_depth_circuit_imm_lb_log_deg` for simple low-depth `SPCircuit`s computing `IMM_{n, d}` over
  characteristic `0` or `> d`.
- Corollary 4.13 (`sec_low_depth_lb.tex:325-329`): `low_depth_circuit_nw_lb` (with homogenized
  depth `2 * Δ` in `lowDepthK d (2 * Δ)`), `low_depth_circuit_stitchedNW_lb` (universal across all
  `Δ ≥ 1` via `stitchedNWPoly`), and Formalization Note #3 (`nw_cor413_delta_mismatch_witness`,
  proving that the `Δ`-parameterized `k = ⌊(d - 1)/2⌋` at `Δ = 1` admits homogenized depth-`2`
  degree sequences with residue `< 1/2`).
- Appendix C.5 (`app:2d-discuss`, `app_low_depth_lb.tex:239-284`): `monomialCount_log_concave` and
  `shifted_partials_barrier` showing that the upper-bound ratio `Λ` is bounded above by
  `3 * e * (2 / 3) ^ (k / 3) * (e * n) ^ (γ + 2)` uniformly over all shift degrees `ℓ : ℕ`.
- Unconditional non-degenerate joint-hypothesis witnesses for `IMM` and `NW` formulas and circuits.
-/

public section

namespace Papers.arxiv_2211_07691

open MvPolynomial Cslib.Circuits.Arithmetic

variable {K : Type*} [Field K]

/-! ### Helper: variable-to-variable-or-constant substitution on `SPFormula` -/

section SubstConst

/-- Substitute each variable `i : Fin N` by either a variable `j : Fin M` or a field scalar `a : K`,
preserving `productDepth` and `nodeCount`. -/
private def substVarOrConst {N M : ℕ} (ρ : Fin N → Fin M ⊕ K) : SPFormula K N → SPFormula K M
  | .input i =>
      match ρ i with
      | .inl j => .input j
      | .inr a => SPFormula.const a
  | .gate op args => .gate op (fun j => substVarOrConst ρ (args j))

private theorem polynomial_substVarOrConst {N M : ℕ} (ρ : Fin N → Fin M ⊕ K)
    (F : SPFormula K N) :
    (substVarOrConst ρ F).polynomial =
      aeval (fun i => match ρ i with | .inl j => (X j : MvPolynomial (Fin M) K) | .inr a => C a)
        F.polynomial := by
  induction F with
  | input i =>
    dsimp only [substVarOrConst]
    rw [SPFormula.polynomial_input, aeval_X]
    cases h : ρ i with
    | inl j => rw [SPFormula.polynomial_input]
    | inr a => rw [SPFormula.polynomial_const]
  | gate op args ih =>
    cases op with
    | const a =>
      change (SPFormula.const a : SPFormula K M).polynomial =
        aeval _ (SPFormula.const a : SPFormula K N).polynomial
      rw [SPFormula.polynomial_const, SPFormula.polynomial_const, aeval_C, algebraMap_eq]
    | add m c =>
      change (SPFormula.add c (fun j => substVarOrConst ρ (args j))).polynomial =
        aeval _ (SPFormula.add c args).polynomial
      rw [SPFormula.polynomial_add, SPFormula.polynomial_add, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, aeval_C, algebraMap_eq, ih j]
    | mul m =>
      change (SPFormula.mul (fun j => substVarOrConst ρ (args j))).polynomial =
        aeval _ (SPFormula.mul args).polynomial
      rw [SPFormula.polynomial_mul, SPFormula.polynomial_mul, map_prod]
      refine Finset.prod_congr rfl fun j _ => ih j

omit [Field K] in
private theorem productDepth_substVarOrConst_le {N M : ℕ} (ρ : Fin N → Fin M ⊕ K)
    (F : SPFormula K N) : (substVarOrConst ρ F).productDepth ≤ F.productDepth := by
  induction F with
  | input i =>
    dsimp only [substVarOrConst]
    cases ρ i with
    | inl j => simp [SPFormula.productDepth_input]
    | inr a => simp [SPFormula.productDepth_const]
  | gate op args ih =>
    cases op with
    | const a =>
      change (SPFormula.const a : SPFormula K M).productDepth ≤
        (SPFormula.const a : SPFormula K N).productDepth
      rw [SPFormula.productDepth_const, SPFormula.productDepth_const]
    | add m c =>
      change (SPFormula.add c _).productDepth ≤ (SPFormula.add c args).productDepth
      rw [SPFormula.productDepth_add, SPFormula.productDepth_add]
      exact Finset.sup_le fun j _ =>
        (ih j).trans (Finset.le_sup (f := fun i => SPFormula.productDepth (args i))
          (Finset.mem_univ j))
    | mul m =>
      change (SPFormula.mul _).productDepth ≤ (SPFormula.mul args).productDepth
      rw [SPFormula.productDepth_mul, SPFormula.productDepth_mul]
      refine Nat.add_le_add_right ?_ 1
      exact Finset.sup_le fun j _ =>
        (ih j).trans (Finset.le_sup (f := fun i => SPFormula.productDepth (args i))
          (Finset.mem_univ j))

omit [Field K] in
private theorem nodeCount_substVarOrConst_le {N M : ℕ} (ρ : Fin N → Fin M ⊕ K)
    (F : SPFormula K N) : (substVarOrConst ρ F).nodeCount ≤ F.nodeCount := by
  induction F with
  | input i =>
    dsimp only [substVarOrConst]
    cases ρ i with
    | inl j => simp [Cslib.Circuits.Formula.nodeCount_input]
    | inr a =>
      rw [Cslib.Circuits.Formula.nodeCount_input]
      change (SPFormula.const a : SPFormula K M).nodeCount ≤ 1
      simp [SPFormula.const, Cslib.Circuits.Formula.nodeCount_gate]
  | gate op args ih =>
    dsimp only [substVarOrConst]
    rw [Cslib.Circuits.Formula.nodeCount_gate, Cslib.Circuits.Formula.nodeCount_gate]
    exact Nat.add_le_add_right (Finset.sum_le_sum fun j _ => ih j) 1

/-- Algebraic root-extraction helper for converting homogenized formula lower bounds to circuit
lower bounds: if `A⁻¹ * B ^ γ ≤ (4096 ^ d) ^ Δ * S ^ (2 * Δ + 1)` with `1 ≤ Δ`,
`0 ≤ B`, `0 ≤ S`, `0 < A`, `1 ≤ C0`, `A ≤ C0 ^ 3`, then
`((64 * C0) ^ d)⁻¹ * B ^ (γ / (2 * Δ + 1)) ≤ S`. -/
private theorem rpow_root_circuit_lb {d Δ : ℕ} {A C0 B γ S : ℝ} (hΔ : 1 ≤ Δ)
    (hB : 0 ≤ B) (hS : 0 ≤ S) (hA_pos : 0 < A) (hC0_ge1 : 1 ≤ C0) (hAC : A ≤ C0 ^ 3)
    (hbound : (A ^ d)⁻¹ * B ^ γ ≤ ((4096 : ℝ) ^ d) ^ Δ * S ^ (2 * Δ + 1)) :
    ((64 * C0) ^ d)⁻¹ * B ^ (γ / ((2 * Δ + 1 : ℕ) : ℝ)) ≤ S := by
  have hC0_pos : 0 < C0 := by linarith
  have h2Δ1_pos : (0 : ℝ) < ((2 * Δ + 1 : ℕ) : ℝ) := by positivity
  have h1 : (A ^ d)⁻¹ * ((4096 : ℝ) ^ d)⁻¹ ^ Δ * B ^ γ ≤ S ^ (2 * Δ + 1) := by
    have h4096_pos : (0 : ℝ) < ((4096 : ℝ) ^ d) ^ Δ := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr h4096_pos.le)
    rw [← inv_pow] at hmul
    have hcancel : (((4096 : ℝ) ^ d)⁻¹ ^ Δ) * (((4096 : ℝ) ^ d) ^ Δ * S ^ (2 * Δ + 1)) =
        S ^ (2 * Δ + 1) := by
      rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ h4096_pos.ne', one_mul]
    rw [hcancel] at hmul
    linarith
  -- Show `((64 * C0) ^ d)⁻¹ ^ (2 * Δ + 1) ≤ (A ^ d)⁻¹ * ((4096 ^ d)⁻¹) ^ Δ`.
  have hconst : (((64 * C0) ^ d)⁻¹) ^ (2 * Δ + 1) ≤ (A ^ d)⁻¹ * ((4096 : ℝ) ^ d)⁻¹ ^ Δ := by
    rw [inv_pow, inv_pow, ← mul_inv]
    refine inv_anti₀ (by positivity) ?_
    have hA_le : A ^ d ≤ (C0 ^ d) ^ (2 * Δ + 1) := by
      calc A ^ d ≤ (C0 ^ 3) ^ d := pow_le_pow_left₀ hA_pos.le hAC d
        _ = (C0 ^ d) ^ 3 := by rw [← pow_mul, mul_comm 3 d, pow_mul]
        _ ≤ (C0 ^ d) ^ (2 * Δ + 1) := pow_le_pow_right₀ (one_le_pow₀ hC0_ge1) (by omega)
    have h4096_le : ((4096 : ℝ) ^ d) ^ Δ ≤ ((64 : ℝ) ^ d) ^ (2 * Δ + 1) := by
      calc ((4096 : ℝ) ^ d) ^ Δ = (((64 : ℝ) ^ 2) ^ d) ^ Δ := by norm_num
        _ = ((64 : ℝ) ^ d) ^ (2 * Δ) := by
            rw [← pow_mul, ← pow_mul, ← pow_mul]
            congr 1
            ring
        _ ≤ ((64 : ℝ) ^ d) ^ (2 * Δ + 1) :=
            pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by omega)
    calc A ^ d * ((4096 : ℝ) ^ d) ^ Δ
        ≤ (C0 ^ d) ^ (2 * Δ + 1) * ((64 : ℝ) ^ d) ^ (2 * Δ + 1) := by gcongr
      _ = ((64 * C0) ^ d) ^ (2 * Δ + 1) := by
          rw [← mul_pow, mul_comm (C0 ^ d), ← mul_pow]
  have hpow_le : (((64 * C0) ^ d)⁻¹ * B ^ (γ / ((2 * Δ + 1 : ℕ) : ℝ))) ^ (2 * Δ + 1) ≤
      S ^ (2 * Δ + 1) := by
    rw [mul_pow, ← Real.rpow_natCast (B ^ _), ← Real.rpow_mul hB,
      div_mul_cancel₀ _ h2Δ1_pos.ne']
    exact (mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg hB _)).trans h1
  have hroot := Real.rpow_le_rpow (by positivity) hpow_le
    (show (0 : ℝ) ≤ (((2 * Δ + 1 : ℕ) : ℝ))⁻¹ by positivity)
  rw [← Real.rpow_natCast (_ * _), ← Real.rpow_mul (by positivity),
    mul_inv_cancel₀ h2Δ1_pos.ne', Real.rpow_one] at hroot
  rw [← Real.rpow_natCast S, ← Real.rpow_mul hS,
    mul_inv_cancel₀ h2Δ1_pos.ne', Real.rpow_one] at hroot
  exact hroot

end SubstConst

/-! ### Corollary 4.12: Low-depth general circuit lower bound for `IMM` -/

section Corollary412

/-- **Corollary 4.12 (Low-depth circuit lower bound for `IMM`)** (`cor:gen-lb`,
`sec_low_depth_lb.tex:318-323`): over any field `K` with `ringChar K = 0 ∨ d < ringChar K`, for
`Δ ≥ 1`, `20 ≤ lowDepthTau d (2 * Δ)`, `2 ^ 101 ≤ n`, any simple circuit `C : SPCircuit K N` of
product-depth `≤ Δ` computing `IMM_{n, d}` satisfies
`((16448 : ℝ) ^ d)⁻¹ * ((n : ℝ) / (2 * d)) ^ (d^{2^{1 - 2Δ}} / (120 * (2Δ + 1))) ≤
  C.size + N + 1`. -/
theorem low_depth_circuit_imm_lb {n d Δ N : ℕ} [NeZero n] (hΔ : 1 ≤ Δ)
    (hτ : 20 ≤ lowDepthTau d (2 * Δ)) (hn : 2 ^ 101 ≤ n)
    (hchar : ringChar K = 0 ∨ d < ringChar K)
    (e : Fin N → Fin d × Fin n × Fin n)
    (C : SPCircuit K N) (hsimple : C.IsSimple)
    (hC : rename e C.polynomial = imm K n d)
    (hpd : C.productDepth ≤ Δ)
    (hdeg : C.polynomial.IsHomogeneous d) :
    ((16448 : ℝ) ^ d)⁻¹ *
        ((n : ℝ) / (2 * (d : ℝ))) ^
          ((d : ℝ) ^ ((2 : ℝ) ^ (1 - ((2 * Δ : ℕ) : ℤ))) / (120 * ((2 * Δ + 1 : ℕ) : ℝ))) ≤
      ((C.size + N + 1 : ℕ) : ℝ) := by
  have hd_ge1 : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    have hτ20 : (20 : ℝ) ≤ lowDepthTau d (2 * Δ) := by exact_mod_cast hτ
    have hτ_le := lowDepthTau_le d (2 * Δ)
    have hexp : (0 : ℝ) < (2 : ℝ) ^ (1 - ((2 * Δ : ℕ) : ℤ)) := by positivity
    rw [hd0, Nat.cast_zero, Real.zero_rpow hexp.ne'] at hτ_le
    rw [hd0] at hτ20
    linarith
  obtain ⟨F, hF_hom, hF_poly, hF_pd, hF_nc⟩ := homogenizeSPCircuit hchar C hsimple hdeg
  have hF_imm : rename e F.polynomial = imm K n d := by rw [hF_poly, hC]
  have hlb := low_depth_homog_formula_imm_lb (by omega : 1 ≤ 2 * Δ) hτ hn e F hF_imm hF_hom
    (hF_pd.trans (Nat.mul_le_mul_left 2 hpd))
  have hF_nc_ub : (F.nodeCount : ℝ) ≤
      ((4096 : ℝ) ^ d) ^ Δ * ((C.size + N + 1 : ℕ) : ℝ) ^ (2 * Δ + 1) := by
    have hnat : F.nodeCount ≤ (4096 ^ d) ^ Δ * (C.size + N + 1) ^ (2 * Δ + 1) := by
      calc F.nodeCount
          ≤ (homogFactor d) ^ C.productDepth * (C.size + N + 1) ^ (2 * C.productDepth + 1) := hF_nc
        _ ≤ (4096 ^ d) ^ C.productDepth * (C.size + N + 1) ^ (2 * C.productDepth + 1) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (homogFactor_le_pow hd_ge1) _)
        _ ≤ (4096 ^ d) ^ Δ * (C.size + N + 1) ^ (2 * Δ + 1) :=
            Nat.mul_le_mul
              (Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) hpd)
              (Nat.pow_le_pow_right (by omega) (by omega))
    exact_mod_cast hnat
  have hroot := rpow_root_circuit_lb (A := 16796160) (C0 := 257) hΔ (by positivity)
    (Nat.cast_nonneg _) (by norm_num) (by norm_num) (by norm_num)
    (hlb.trans hF_nc_ub)
  have h16448 : (64 * 257 : ℝ) = 16448 := by norm_num
  have hdiv : (d : ℝ) ^ ((2 : ℝ) ^ (1 - ((2 * Δ : ℕ) : ℤ))) / 120 / ((2 * Δ + 1 : ℕ) : ℝ) =
      (d : ℝ) ^ ((2 : ℝ) ^ (1 - ((2 * Δ : ℕ) : ℤ))) / (120 * ((2 * Δ + 1 : ℕ) : ℝ)) := by
    rw [div_div]
  rwa [h16448, hdiv] at hroot

/-- **Corollary 4.12 (`d = O(log n)` specialization)** (`sec_low_depth_lb.tex:321`): when
`4 * d^2 ≤ n` and `15 * d ≤ (d^{2^{1 - 2Δ}} / (480 * (2Δ + 1))) * log₂ n`, the `2^{-O(d)}`
factor is absorbed, yielding
`n ^ (d^{2^{1 - 2Δ}} / (480 * (2Δ + 1))) ≤ C.size + N + 1`. -/
theorem low_depth_circuit_imm_lb_log_deg {n d Δ N : ℕ} [NeZero n] (hΔ : 1 ≤ Δ)
    (hτ : 20 ≤ lowDepthTau d (2 * Δ)) (hn : 2 ^ 101 ≤ n) (hd_sq : 4 * d ^ 2 ≤ n)
    (hd_log : 15 * (d : ℝ) ≤
      (d : ℝ) ^ ((2 : ℝ) ^ (1 - ((2 * Δ : ℕ) : ℤ))) / (480 * ((2 * Δ + 1 : ℕ) : ℝ)) *
        Real.logb 2 n)
    (hchar : ringChar K = 0 ∨ d < ringChar K)
    (e : Fin N → Fin d × Fin n × Fin n)
    (C : SPCircuit K N) (hsimple : C.IsSimple)
    (hC : rename e C.polynomial = imm K n d)
    (hpd : C.productDepth ≤ Δ)
    (hdeg : C.polynomial.IsHomogeneous d) :
    (n : ℝ) ^
        ((d : ℝ) ^ ((2 : ℝ) ^ (1 - ((2 * Δ : ℕ) : ℤ))) / (480 * ((2 * Δ + 1 : ℕ) : ℝ))) ≤
      ((C.size + N + 1 : ℕ) : ℝ) := by
  have hbase := low_depth_circuit_imm_lb hΔ hτ hn hchar e C hsimple hC hpd hdeg
  set γ : ℝ := (d : ℝ) ^ ((2 : ℝ) ^ (1 - ((2 * Δ : ℕ) : ℤ))) / (120 * ((2 * Δ + 1 : ℕ) : ℝ))
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    have hτ20 : (20 : ℝ) ≤ lowDepthTau d (2 * Δ) := by exact_mod_cast hτ
    have hτ_le := lowDepthTau_le d (2 * Δ)
    have hexp : (0 : ℝ) < (2 : ℝ) ^ (1 - ((2 * Δ : ℕ) : ℤ)) := by positivity
    rw [hd0, Nat.cast_zero, Real.zero_rpow hexp.ne'] at hτ_le
    rw [hd0] at hτ20
    linarith
  have hsqrt_le : Real.sqrt n ≤ (n : ℝ) / (2 * (d : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have hsq : (2 * (d : ℝ)) ^ 2 ≤ (n : ℝ) := by
      have : (4 * d ^ 2 : ℝ) ≤ n := by exact_mod_cast hd_sq
      linarith
    have h1 : 2 * (d : ℝ) ≤ Real.sqrt n := by
      calc 2 * (d : ℝ) = Real.sqrt ((2 * (d : ℝ)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt n := Real.sqrt_le_sqrt hsq
    calc Real.sqrt n * (2 * (d : ℝ)) ≤ Real.sqrt n * Real.sqrt n :=
          mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
      _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  have hpow_half : (n : ℝ) ^ (γ / 2) ≤ ((n : ℝ) / (2 * (d : ℝ))) ^ γ := by
    calc (n : ℝ) ^ (γ / 2) = (Real.sqrt n) ^ γ := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]; congr 1; ring
      _ ≤ ((n : ℝ) / (2 * (d : ℝ))) ^ γ :=
          Real.rpow_le_rpow (Real.sqrt_nonneg _) hsqrt_le (by positivity)
  have hγ4_eq : γ / 4 =
      (d : ℝ) ^ ((2 : ℝ) ^ (1 - ((2 * Δ : ℕ) : ℤ))) / (480 * ((2 * Δ + 1 : ℕ) : ℝ)) := by
    dsimp only [γ]; ring
  have h15 : (16448 : ℝ) ^ d ≤ (n : ℝ) ^ (γ / 4) := by
    have h16 : (16448 : ℝ) ≤ (2 : ℝ) ^ (15 : ℕ) := by norm_num
    have hpow2 : (16448 : ℝ) ^ d ≤ (2 : ℝ) ^ (15 * (d : ℝ)) := by
      calc (16448 : ℝ) ^ d ≤ ((2 : ℝ) ^ (15 : ℕ)) ^ d := pow_le_pow_left₀ (by norm_num) h16 d
        _ = (2 : ℝ) ^ ((15 * d : ℕ) : ℝ) := by rw [← pow_mul, Real.rpow_natCast]
        _ = (2 : ℝ) ^ (15 * (d : ℝ)) := by push_cast; rfl
    have hγ4 : (n : ℝ) ^ (γ / 4) = (2 : ℝ) ^ ((γ / 4) * Real.logb 2 n) := by
      rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
    rw [hγ4]
    exact hpow2.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (hγ4_eq ▸ hd_log))
  have hstep : (n : ℝ) ^ (γ / 4) ≤ ((16448 : ℝ) ^ d)⁻¹ * ((n : ℝ) / (2 * (d : ℝ))) ^ γ := by
    rw [le_inv_mul_iff₀ (by positivity)]
    calc (16448 : ℝ) ^ d * (n : ℝ) ^ (γ / 4)
        ≤ (n : ℝ) ^ (γ / 4) * (n : ℝ) ^ (γ / 4) := by gcongr
      _ = (n : ℝ) ^ (γ / 2) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
      _ ≤ ((n : ℝ) / (2 * (d : ℝ))) ^ γ := hpow_half
  rw [← hγ4_eq]
  exact hstep.trans hbase

end Corollary412

/-! ### Corollary 4.13: Low-depth circuit lower bound for `NW` and `stitchedNW` (+ Note #3) -/

section Corollary413

/-- **Formalization Note #3 (`Δ` vs `2 * Δ` parameterization in Corollary 4.13)**:
at `Δ = 1` with `d = 4 * m + 1` (`m ≥ 1`), the `Δ = 1` parameter `k = (d - 1) / 2 = 2 * m` gives a
homogenized product-depth-`2` degree sequence `ds = (2, …, 2, 1)` (with `2 * m` factors of degree
`2` and one of degree `1`) whose residue `residue k ds` is strictly less than `1 / 2` (rather than
`Ω(√d)`). -/
theorem nw_cor413_delta_mismatch_witness (m : ℕ) (hm : 1 ≤ m) :
    let d := 4 * m + 1
    let k := (d - 1) / 2
    let ds : Fin (2 * m + 1) → ℕ := Fin.snoc (fun _ : Fin (2 * m) => 2) 1
    (∑ j, ds j = d) ∧ (∀ j, 1 ≤ ds j) ∧ residue k ds < (1 / 2 : ℝ) := by
  dsimp only
  set d := 4 * m + 1
  set k := (d - 1) / 2
  set ds : Fin (2 * m + 1) → ℕ := Fin.snoc (fun _ : Fin (2 * m) => 2) 1
  have hk_eq : k = 2 * m := by omega
  have hsum : ∑ j, ds j = d := by
    dsimp only [ds]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    omega
  have hpos : ∀ j, 1 ≤ ds j := fun j =>
    Fin.lastCases (by simp [ds]) (fun i => by simp [ds]) j
  refine ⟨hsum, hpos, ?_⟩
  -- Choose integer approximations `ks = (1, …, 1, 0)`.
  let ks : Fin (2 * m + 1) → ℤ := Fin.snoc (fun _ : Fin (2 * m) => (1 : ℤ)) (0 : ℤ)
  have hle := residue_le_half_sum_abs k ds ks
  rw [hsum] at hle
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hsum_abs :
      ∑ i : Fin (2 * m + 1), |(ks i : ℝ) - (k : ℝ) / (d : ℝ) * (ds i : ℝ)| =
        (4 * (m : ℝ)) / (4 * (m : ℝ) + 1) := by
    rw [Fin.sum_univ_castSucc]
    have hlast : |(ks (Fin.last (2 * m)) : ℝ) - (k : ℝ) / (d : ℝ) * (ds (Fin.last (2 * m)) : ℝ)| =
        (2 * (m : ℝ)) / (4 * (m : ℝ) + 1) := by
      simp only [ks, ds, Fin.snoc_last, Int.cast_zero, Nat.cast_one, mul_one, zero_sub, abs_neg]
      rw [abs_of_nonneg (by positivity)]
      rw [hk_eq]; push_cast [d]; rfl
    have hfront : ∀ i : Fin (2 * m),
        |(ks i.castSucc : ℝ) - (k : ℝ) / (d : ℝ) * (ds i.castSucc : ℝ)| =
          1 / (4 * (m : ℝ) + 1) := by
      intro i
      simp only [ks, ds, Fin.snoc_castSucc, Int.cast_one, Nat.cast_ofNat]
      have heq : (1 : ℝ) - (k : ℝ) / (d : ℝ) * 2 = 1 / (4 * (m : ℝ) + 1) := by
        rw [hk_eq]
        have hdR : (d : ℝ) = 4 * (m : ℝ) + 1 := by dsimp only [d]; push_cast; ring
        rw [hdR]
        have hne : (4 * (m : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hne]; push_cast; ring
      rw [heq, abs_of_nonneg (by positivity)]
    simp_rw [hfront]
    rw [hlast, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [hsum_abs] at hle
  have hlt : (1 / 2 : ℝ) * ((4 * (m : ℝ)) / (4 * (m : ℝ) + 1)) < 1 / 2 := by
    have hden : (0 : ℝ) < 4 * (m : ℝ) + 1 := by positivity
    have h1 : (4 * (m : ℝ)) / (4 * (m : ℝ) + 1) < 1 := by
      rw [div_lt_one hden]; linarith
    linarith
  linarith

/-- **Corollary 4.13 (Low-depth circuit lower bound for `NW`, repaired `2 * Δ` parameterization)**
(`sec_low_depth_lb.tex:325-329`): over any field `K` with `ringChar K = 0 ∨ d < ringChar K`, for
`Δ ≥ 1`, `120 ≤ d ≤ (1/150) (log₂ n / log₂ log₂ n)²`, `20 ≤ lowDepthTau d (2 * Δ)`, prime
`n / (2 d) ≤ q ≤ n / d`, and `k = lowDepthK d (2 * Δ)` (matching the homogenized product-depth
`2 * Δ`), any simple circuit `C : SPCircuit K (q * d)` of product-depth `≤ Δ` computing
`rename e (nwPoly K q d k)` satisfies
`((6912 : ℝ) ^ d)⁻¹ * ((n : ℝ) / (4 * d)) ^ (d^{2^{1 - 2Δ}} / (120 * (2Δ + 1))) ≤
  C.size + q * d + 1`. -/
theorem low_depth_circuit_nw_lb {n q d Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hd_lo : 120 ≤ d)
    (hd_hi : (d : ℝ) ≤ (1 / 150 : ℝ) * (Real.logb 2 n / Real.logb 2 (Real.logb 2 n)) ^ 2)
    (hτ : 20 ≤ lowDepthTau d (2 * Δ))
    (hq_prime : q.Prime) (hq_lo : n / (2 * d) ≤ q) (hq_hi : q ≤ n / d)
    (hchar : ringChar K = 0 ∨ d < ringChar K)
    (e : Fin d × Fin q ≃ Fin (q * d))
    (C : SPCircuit K (q * d)) (hsimple : C.IsSimple)
    (hC : C.polynomial = rename e (@nwPoly K _ q d (lowDepthK d (2 * Δ)) ⟨hq_prime.ne_zero⟩))
    (hpd : C.productDepth ≤ Δ) :
    ((6912 : ℝ) ^ d)⁻¹ *
        ((n : ℝ) / (4 * (d : ℝ))) ^
          ((d : ℝ) ^ ((2 : ℝ) ^ (1 - ((2 * Δ : ℕ) : ℤ))) / (120 * ((2 * Δ + 1 : ℕ) : ℝ))) ≤
      ((C.size + q * d + 1 : ℕ) : ℝ) := by
  have : NeZero q := ⟨hq_prime.ne_zero⟩
  have hdeg : C.polynomial.IsHomogeneous d := by
    rw [hC]; exact IsHomogeneous.rename_isHomogeneous (isHomogeneous_nwPoly K q d _)
  obtain ⟨F, hF_hom, hF_poly, hF_pd, hF_nc⟩ := homogenizeSPCircuit hchar C hsimple hdeg
  have hlb := low_depth_homog_formula_nw_lb (by omega : 2 ≤ 2 * Δ) hd_lo hd_hi hτ hq_prime
    hq_lo hq_hi e F (hF_poly.trans hC) hF_hom (hF_pd.trans (Nat.mul_le_mul_left 2 hpd))
  have hF_nc_ub : (F.nodeCount : ℝ) ≤
      ((4096 : ℝ) ^ d) ^ Δ * ((C.size + q * d + 1 : ℕ) : ℝ) ^ (2 * Δ + 1) := by
    have hnat : F.nodeCount ≤ (4096 ^ d) ^ Δ * (C.size + q * d + 1) ^ (2 * Δ + 1) := by
      calc F.nodeCount
          ≤ (homogFactor d) ^ C.productDepth *
              (C.size + q * d + 1) ^ (2 * C.productDepth + 1) := hF_nc
        _ ≤ (4096 ^ d) ^ C.productDepth * (C.size + q * d + 1) ^ (2 * C.productDepth + 1) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (homogFactor_le_pow (by omega)) _)
        _ ≤ (4096 ^ d) ^ Δ * (C.size + q * d + 1) ^ (2 * Δ + 1) :=
            Nat.mul_le_mul
              (Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) hpd)
              (Nat.pow_le_pow_right (by omega) (by omega))
    exact_mod_cast hnat
  have hroot := rpow_root_circuit_lb (A := 1244160) (C0 := 108) hΔ (by positivity)
    (Nat.cast_nonneg _) (by norm_num) (by norm_num) (by norm_num)
    (hlb.trans hF_nc_ub)
  have h6912 : (64 * 108 : ℝ) = 6912 := by norm_num
  have hdiv : (d : ℝ) ^ ((2 : ℝ) ^ (1 - ((2 * Δ : ℕ) : ℤ))) / 120 / ((2 * Δ + 1 : ℕ) : ℝ) =
      (d : ℝ) ^ ((2 : ℝ) ^ (1 - ((2 * Δ : ℕ) : ℤ))) / (120 * ((2 * Δ + 1 : ℕ) : ℝ)) := by
    rw [div_div]
  rwa [h6912, hdiv] at hroot

/-- **Corollary 4.13 (Universal stitched `NW` circuit lower bound for all `Δ ≥ 1`)**
(`sec_low_depth_lb.tex:312-314, 325-329`): a single `Δ`-independent polynomial
`stitchedNWPoly K q d` simultaneously achieves the `2^{-O(d)} n^{Ω(d^{2^{1 - 2Δ}} / Δ)}` lower
bound against all simple low-depth circuits `C` of product-depth `≤ Δ` over characteristic `0` or
`> d`. -/
theorem low_depth_circuit_stitchedNW_lb {n q d Δ N : ℕ} (hΔ : 1 ≤ Δ)
    (hd_lo : 120 ≤ d)
    (hd_hi : (d : ℝ) ≤ (1 / 150 : ℝ) * (Real.logb 2 n / Real.logb 2 (Real.logb 2 n)) ^ 2)
    (hτ : 20 ≤ lowDepthTau d (2 * Δ))
    (hq_prime : q.Prime) (hq_lo : n / (2 * d) ≤ q) (hq_hi : q ≤ n / d)
    (hchar : ringChar K = 0 ∨ d < ringChar K)
    (e : (Fin d × Fin q) ⊕ Fin (d + 1) ≃ Fin N)
    (ex : Fin d × Fin q ≃ Fin (q * d))
    (C : SPCircuit K N) (hsimple : C.IsSimple)
    (hC : C.polynomial = rename e (@stitchedNWPoly K _ q d ⟨hq_prime.ne_zero⟩))
    (hpd : C.productDepth ≤ Δ) :
    ((6912 : ℝ) ^ d)⁻¹ *
        ((n : ℝ) / (4 * (d : ℝ))) ^
          ((d : ℝ) ^ ((2 : ℝ) ^ (1 - ((2 * Δ : ℕ) : ℤ))) / (120 * ((2 * Δ + 1 : ℕ) : ℝ))) ≤
      ((C.size + N + 1 : ℕ) : ℝ) := by
  classical
  have : NeZero q := ⟨hq_prime.ne_zero⟩
  set k := lowDepthK d (2 * Δ)
  have hk_bds := lowDepthK_bounds (by omega : 1 ≤ 2 * Δ) hτ
  have hk_ge : d / 30 ≤ k := by
    have h1 : (d : ℝ) / 4 ≤ (k : ℝ) := hk_bds.1
    have h2 : d ≤ 4 * k := by exact_mod_cast (by linarith : (d : ℝ) ≤ 4 * (k : ℝ))
    omega
  have hk_le : k ≤ (d + 1) / 2 := by
    have h2 : 2 * k ≤ d := by exact_mod_cast (by linarith [hk_bds.2] : (2 * k : ℝ) ≤ d)
    omega
  have hk_lt : k < d + 1 := by omega
  let kFin : Fin (d + 1) := ⟨k, hk_lt⟩
  let ρ : Fin N → Fin (q * d) ⊕ K := fun v =>
    match e.symm v with
    | .inl p => .inl (ex p)
    | .inr i => if i = kFin then .inr 1 else .inr 0
  let F₀ : SPFormula K (q * d) := substVarOrConst ρ C.toSPFormula
  have hF₀_poly : F₀.polynomial = rename ex (nwPoly K q d k) := by
    dsimp only [F₀]
    rw [polynomial_substVarOrConst, SPCircuit.polynomial_toSPFormula, hC, stitchedNWPoly_eq_sum,
      map_sum, map_sum]
    rw [Finset.sum_eq_single kFin]
    · simp only [kFin, hk_ge, hk_le, and_self, ↓reduceIte]
      rw [map_mul, map_mul, rename_X, aeval_X]
      dsimp only [ρ]
      rw [Equiv.symm_apply_apply]
      simp only [kFin, ↓reduceIte, map_one, one_mul]
      rw [← AlgHom.comp_apply (rename (R := K) e) (rename (R := K) Sum.inl),
        ← AlgHom.comp_apply (aeval _)]
      exact AlgHom.congr_fun (algHom_ext fun p => by simp) _
    · intro i _ hik
      split_ifs
      · simp only [map_mul, rename_X, aeval_X, ρ, Equiv.symm_apply_apply, hik, ↓reduceIte,
          C_0, zero_mul]
      · simp
    · intro h; exact absurd (Finset.mem_univ kFin) h
  have hF₀_pd : F₀.productDepth ≤ Δ :=
    (productDepth_substVarOrConst_le ρ C.toSPFormula).trans
      (C.productDepth_toSPFormula_le.trans hpd)
  have hF₀_nc : F₀.nodeCount ≤ (C.size + N + 1) ^ (2 * Δ + 1) :=
    (nodeCount_substVarOrConst_le ρ C.toSPFormula).trans
      ((C.nodeCount_toSPFormula_le hsimple).trans
        (Nat.pow_le_pow_right (by omega) (by omega)))
  obtain ⟨H, hH⟩ := homogenizeSPFormula (d := d) hchar F₀
  let F := H ⟨d, Nat.lt_succ_self d⟩
  obtain ⟨hF_hom, hF_poly, hF_pd, hF_nc⟩ := hH ⟨d, Nat.lt_succ_self d⟩
  have hF_nw : F.polynomial = rename ex (nwPoly K q d k) := by
    rw [hF_poly, hF₀_poly]
    have hdeg := IsHomogeneous.rename_isHomogeneous (f := ex) (isHomogeneous_nwPoly K q d k)
    ext m
    rw [coeff_homogeneousComponent]
    split_ifs with hm
    · rfl
    · by_contra hne
      exact hm (by simpa [Finsupp.degree_eq_weight_one, Pi.one_def] using hdeg (Ne.symm hne))
  have hlb := low_depth_homog_formula_nw_lb (by omega : 2 ≤ 2 * Δ) hd_lo hd_hi hτ hq_prime
    hq_lo hq_hi ex F hF_nw hF_hom (hF_pd.trans (Nat.mul_le_mul_left 2 hF₀_pd))
  have hF_nc_ub : (F.nodeCount : ℝ) ≤
      ((4096 : ℝ) ^ d) ^ Δ * ((C.size + N + 1 : ℕ) : ℝ) ^ (2 * Δ + 1) := by
    have hnat : F.nodeCount ≤ (4096 ^ d) ^ Δ * (C.size + N + 1) ^ (2 * Δ + 1) := by
      calc F.nodeCount
          ≤ (homogFactor d) ^ F₀.productDepth * F₀.nodeCount := hF_nc
        _ ≤ (4096 ^ d) ^ F₀.productDepth * F₀.nodeCount :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (homogFactor_le_pow (by omega)) _)
        _ ≤ (4096 ^ d) ^ Δ * (C.size + N + 1) ^ (2 * Δ + 1) :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) hF₀_pd) hF₀_nc
    exact_mod_cast hnat
  have hroot := rpow_root_circuit_lb (A := 1244160) (C0 := 108) hΔ (by positivity)
    (Nat.cast_nonneg _) (by norm_num) (by norm_num) (by norm_num)
    (hlb.trans hF_nc_ub)
  have h6912 : (64 * 108 : ℝ) = 6912 := by norm_num
  have hdiv : (d : ℝ) ^ ((2 : ℝ) ^ (1 - ((2 * Δ : ℕ) : ℤ))) / 120 / ((2 * Δ + 1 : ℕ) : ℝ) =
      (d : ℝ) ^ ((2 : ℝ) ^ (1 - ((2 * Δ : ℕ) : ℤ))) / (120 * ((2 * Δ + 1 : ℕ) : ℝ)) := by
    rw [div_div]
  rwa [h6912, hdiv] at hroot

end Corollary413

/-! ### Appendix C.5: The `2^{-Ω(k)} n^{O(γ)}` barrier for shifted partials -/

section ShiftedPartialsBarrier

private theorem real_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

/-- **Discrete log-concavity of `m ↦ M(n, m)`**: for all `n ≥ 1`, `ℓ : ℕ`, `1 ≤ c`, and `ℓ₀ ≤ c`,
letting `r = ℓ₀ / c ∈ [0, 1]`, we have
`M(n, ℓ)^(1 - r) * M(n, ℓ + c)^r ≤ M(n, ℓ + ℓ₀)`. -/
theorem monomialCount_log_concave {n c ℓ₀ : ℕ} (hn : 0 < n) (hc : 1 ≤ c) (hℓ₀ : ℓ₀ ≤ c) (ℓ : ℕ) :
    (monomialCount n ℓ : ℝ) ^ (1 - (ℓ₀ : ℝ) / (c : ℝ)) *
        (monomialCount n (ℓ + c) : ℝ) ^ ((ℓ₀ : ℝ) / (c : ℝ)) ≤
      (monomialCount n (ℓ + ℓ₀) : ℝ) := by
  have hmℓ_pos : (0 : ℝ) < monomialCount n ℓ := by exact_mod_cast monomialCount_pos hn ℓ
  have hmc_pos : (0 : ℝ) < monomialCount n (ℓ + c) := by exact_mod_cast monomialCount_pos hn (ℓ + c)
  have hm0_pos : (0 : ℝ) < monomialCount n (ℓ + ℓ₀) := by
    exact_mod_cast monomialCount_pos hn (ℓ + ℓ₀)
  have hc_pos : (0 : ℝ) < c := by exact_mod_cast hc
  let a : ℕ → ℝ := fun m => ((n + m : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)
  have ha_pos : ∀ m, 0 < a m := fun m => by dsimp only [a]; positivity
  have ha_anti : Antitone a := by
    intro i j hij
    dsimp only [a]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hijR : (i : ℝ) ≤ j := by exact_mod_cast hij
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    nlinarith
  have hrat_c : (monomialCount n (ℓ + c) : ℝ) / (monomialCount n ℓ : ℝ) =
      ∏ j ∈ Finset.range c, a (ℓ + j) := by
    rw [monomialCount_add_div_eq_prod hn ℓ c]
    refine Finset.prod_congr rfl fun j _ => by dsimp only [a]; push_cast; ring
  have hrat_0 : (monomialCount n (ℓ + ℓ₀) : ℝ) / (monomialCount n ℓ : ℝ) =
      ∏ j ∈ Finset.range ℓ₀, a (ℓ + j) := by
    rw [monomialCount_add_div_eq_prod hn ℓ ℓ₀]
    refine Finset.prod_congr rfl fun j _ => by dsimp only [a]; push_cast; ring
  have hpow_ineq :
      ((monomialCount n (ℓ + c) : ℝ) / (monomialCount n ℓ : ℝ)) ^ ℓ₀ ≤
        ((monomialCount n (ℓ + ℓ₀) : ℝ) / (monomialCount n ℓ : ℝ)) ^ c := by
    rw [hrat_c, hrat_0]
    have hsplit : ∏ j ∈ Finset.range c, a (ℓ + j) =
        (∏ j ∈ Finset.range ℓ₀, a (ℓ + j)) * ∏ j ∈ Finset.Ico ℓ₀ c, a (ℓ + j) := by
      have hunion : Finset.range c = Finset.range ℓ₀ ∪ Finset.Ico ℓ₀ c := by
        ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range ℓ₀) (Finset.Ico ℓ₀ c) := by
        rw [Finset.disjoint_left]; intro x hx; simp only [Finset.mem_range, Finset.mem_Ico] at hx ⊢
        omega
      rw [hunion, Finset.prod_union hdisj]
    rw [hsplit, mul_pow]
    have hfirst_ge : (a (ℓ + ℓ₀)) ^ ℓ₀ ≤ ∏ j ∈ Finset.range ℓ₀, a (ℓ + j) := by
      calc (a (ℓ + ℓ₀)) ^ ℓ₀ = ∏ _j ∈ Finset.range ℓ₀, a (ℓ + ℓ₀) := by simp
        _ ≤ ∏ j ∈ Finset.range ℓ₀, a (ℓ + j) :=
            real_prod_le_prod _ (fun _ _ => (ha_pos _).le) fun j hj =>
              ha_anti (by have := Finset.mem_range.mp hj; omega)
    have hsecond_le : ∏ j ∈ Finset.Ico ℓ₀ c, a (ℓ + j) ≤ (a (ℓ + ℓ₀)) ^ (c - ℓ₀) := by
      calc ∏ j ∈ Finset.Ico ℓ₀ c, a (ℓ + j)
          ≤ ∏ _j ∈ Finset.Ico ℓ₀ c, a (ℓ + ℓ₀) :=
            real_prod_le_prod _ (fun _ _ => (ha_pos _).le) fun j hj =>
              ha_anti (by have := (Finset.mem_Ico.mp hj).1; omega)
        _ = (a (ℓ + ℓ₀)) ^ (c - ℓ₀) := by simp
    have hcomp : (∏ j ∈ Finset.Ico ℓ₀ c, a (ℓ + j)) ^ ℓ₀ ≤
        (∏ j ∈ Finset.range ℓ₀, a (ℓ + j)) ^ (c - ℓ₀) := by
      calc (∏ j ∈ Finset.Ico ℓ₀ c, a (ℓ + j)) ^ ℓ₀
          ≤ ((a (ℓ + ℓ₀)) ^ (c - ℓ₀)) ^ ℓ₀ := pow_le_pow_left₀ (by positivity) hsecond_le ℓ₀
        _ = ((a (ℓ + ℓ₀)) ^ ℓ₀) ^ (c - ℓ₀) := by rw [← pow_mul, mul_comm, pow_mul]
        _ ≤ (∏ j ∈ Finset.range ℓ₀, a (ℓ + j)) ^ (c - ℓ₀) :=
            pow_le_pow_left₀ (by positivity) hfirst_ge (c - ℓ₀)
    calc (∏ j ∈ Finset.range ℓ₀, a (ℓ + j)) ^ ℓ₀ * (∏ j ∈ Finset.Ico ℓ₀ c, a (ℓ + j)) ^ ℓ₀
        ≤ (∏ j ∈ Finset.range ℓ₀, a (ℓ + j)) ^ ℓ₀ *
            (∏ j ∈ Finset.range ℓ₀, a (ℓ + j)) ^ (c - ℓ₀) := by gcongr
      _ = (∏ j ∈ Finset.range ℓ₀, a (ℓ + j)) ^ c := by
          rw [← pow_add, Nat.add_sub_of_le hℓ₀]
  have hroot := Real.rpow_le_rpow (by positivity) hpow_ineq (show (0 : ℝ) ≤ (c : ℝ)⁻¹ by positivity)
  rw [← Real.rpow_natCast (_ / _), ← Real.rpow_mul (by positivity),
    ← Real.rpow_natCast ((monomialCount n (ℓ + ℓ₀) : ℝ) / _), ← Real.rpow_mul (by positivity),
    mul_inv_cancel₀ hc_pos.ne', Real.rpow_one, ← div_eq_mul_inv] at hroot
  have hmul := mul_le_mul_of_nonneg_left hroot hmℓ_pos.le
  rw [mul_div_cancel₀ _ hmℓ_pos.ne'] at hmul
  refine le_trans (le_of_eq ?_) hmul
  rw [Real.div_rpow hmc_pos.le hmℓ_pos.le, mul_div_assoc', mul_div_right_comm,
    Real.rpow_sub hmℓ_pos, Real.rpow_one]

/-- **Appendix C.5 (Shifted partials barrier)** (`app:2d-discuss`, `app_low_depth_lb.tex:239-284`):
for all `1 ≤ k`, `2 * k ≤ d`, `d ^ 4 ≤ n`, and `0 ≤ γ ≤ k / 12`, there exist feasible `(k₀, ℓ₀)`
with `k₀ ≤ k`, `ℓ₀ ≤ d - k`, and `k₀ + (k / (d - k)) * ℓ₀ ≤ k - γ` such that for **every** shift
degree `ℓ : ℕ`,
`min(M(n, k) M(n, ℓ), M(n, ℓ + d - k)) / (M(n, k₀) M(n, ℓ + ℓ₀)) ≤
  3 * e * (2 / 3)^(k / 3) * (e * n)^(γ + 2)`. -/
theorem shifted_partials_barrier {n d k : ℕ} {γ : ℝ} (hk : 1 ≤ k) (h2k : 2 * k ≤ d)
    (hd4 : d ^ 4 ≤ n) (hγ0 : 0 ≤ γ) (hγk : γ ≤ (k : ℝ) / 12) :
    ∃ k₀ ℓ₀ : ℕ,
      k₀ ≤ k ∧ ℓ₀ ≤ d - k ∧
      (k₀ : ℝ) + (k : ℝ) / ((d - k : ℕ) : ℝ) * (ℓ₀ : ℝ) ≤ (k : ℝ) - γ ∧
      ∀ ℓ : ℕ,
        min ((monomialCount n k : ℝ) * (monomialCount n ℓ : ℝ))
            (monomialCount n (ℓ + d - k) : ℝ) /
          ((monomialCount n k₀ : ℝ) * (monomialCount n (ℓ + ℓ₀) : ℝ)) ≤
        3 * Real.exp 1 * (2 / 3 : ℝ) ^ ((k : ℝ) / 3) * (Real.exp 1 * (n : ℝ)) ^ (γ + 2) := by
  have hd_ge2 : 2 ≤ d := by omega
  have hdk_ge_k : k ≤ d - k := by omega
  have hdk_pos : 0 < d - k := by omega
  have hn_ge_d : d ≤ n := by
    calc d = d ^ 1 := (pow_one d).symm
      _ ≤ d ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ n := hd4
  have hn_pos : 0 < n := by omega
  have he_gt2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hen_ge2 : (2 : ℝ) ≤ Real.exp 1 * (n : ℝ) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
    nlinarith
  by_cases hk12 : k < 12
  · -- Small `k < 12`: choose `ℓ₀ = 0`, `k₀ = ⌊k - γ⌋.toNat`.
    let k₀ : ℕ := ⌊(k : ℝ) - γ⌋.toNat
    have hkγ_nn : 0 ≤ (k : ℝ) - γ := by linarith
    have hk₀_cast : (k₀ : ℝ) = (⌊(k : ℝ) - γ⌋ : ℝ) := by
      dsimp only [k₀]; exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hkγ_nn)
    have hk₀_le_real : (k₀ : ℝ) ≤ (k : ℝ) - γ := by rw [hk₀_cast]; exact Int.floor_le _
    have hk₀_ge_real : (k : ℝ) - γ - 1 ≤ (k₀ : ℝ) := by
      rw [hk₀_cast]; linarith [Int.sub_one_lt_floor ((k : ℝ) - γ)]
    have hk₀_le_k : k₀ ≤ k := by exact_mod_cast (by linarith : (k₀ : ℝ) ≤ (k : ℝ))
    refine ⟨k₀, 0, hk₀_le_k, Nat.zero_le _, by simp [hk₀_le_real], fun ℓ => ?_⟩
    have hmℓ_pos : (0 : ℝ) < monomialCount n ℓ := by exact_mod_cast monomialCount_pos hn_pos ℓ
    have hmk₀_pos : (0 : ℝ) < monomialCount n k₀ := by exact_mod_cast monomialCount_pos hn_pos k₀
    have hstep1 :
        min ((monomialCount n k : ℝ) * (monomialCount n ℓ : ℝ))
            (monomialCount n (ℓ + d - k) : ℝ) /
          ((monomialCount n k₀ : ℝ) * (monomialCount n (ℓ + 0) : ℝ)) ≤
        (monomialCount n k : ℝ) / (monomialCount n k₀ : ℝ) := by
      rw [Nat.add_zero]
      calc min ((monomialCount n k : ℝ) * (monomialCount n ℓ : ℝ))
              (monomialCount n (ℓ + d - k) : ℝ) /
            ((monomialCount n k₀ : ℝ) * (monomialCount n ℓ : ℝ))
          ≤ ((monomialCount n k : ℝ) * (monomialCount n ℓ : ℝ)) /
              ((monomialCount n k₀ : ℝ) * (monomialCount n ℓ : ℝ)) :=
            div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
        _ = (monomialCount n k : ℝ) / (monomialCount n k₀ : ℝ) :=
            mul_div_mul_right _ _ hmℓ_pos.ne'
    have hrat_le : (monomialCount n k : ℝ) / (monomialCount n k₀ : ℝ) ≤
        (Real.exp 1 * (n : ℝ)) ^ (γ + 1) := by
      have heq : k = k₀ + (k - k₀) := (Nat.add_sub_of_le hk₀_le_k).symm
      conv_lhs => rw [heq]
      rw [monomialCount_add_div_eq_prod hn_pos k₀ (k - k₀)]
      have hprod_le : ∏ j ∈ Finset.range (k - k₀), (((n + k₀ + j : ℝ) / (k₀ + j + 1 : ℝ))) ≤
          (Real.exp 1 * (n : ℝ)) ^ (k - k₀) := by
        calc ∏ j ∈ Finset.range (k - k₀), (((n + k₀ + j : ℝ) / (k₀ + j + 1 : ℝ)))
            ≤ ∏ _j ∈ Finset.range (k - k₀), (Real.exp 1 * (n : ℝ)) := by
              refine real_prod_le_prod _ (fun _ _ => by positivity) fun j hj => ?_
              have hj_lt : j < k - k₀ := Finset.mem_range.mp hj
              have h1 : (n : ℝ) + (k₀ : ℝ) + (j : ℝ) ≤ 2 * (n : ℝ) := by
                have : k₀ + j ≤ n := by omega
                have hR : (k₀ : ℝ) + (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
                linarith
              rw [div_le_iff₀ (by positivity)]
              have hden1 : (1 : ℝ) ≤ (k₀ : ℝ) + (j : ℝ) + 1 := by
                linarith [Nat.cast_nonneg (α := ℝ) k₀, Nat.cast_nonneg (α := ℝ) j]
              nlinarith [Nat.cast_nonneg (α := ℝ) n]
          _ = (Real.exp 1 * (n : ℝ)) ^ (k - k₀) := by simp
      have hdiff_le : ((k - k₀ : ℕ) : ℝ) ≤ γ + 1 := by
        rw [Nat.cast_sub hk₀_le_k]; linarith
      calc _ ≤ (Real.exp 1 * (n : ℝ)) ^ (k - k₀) := hprod_le
        _ = (Real.exp 1 * (n : ℝ)) ^ ((k - k₀ : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ (Real.exp 1 * (n : ℝ)) ^ (γ + 1) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) hdiff_le
    have hpow23 : (16 / 81 : ℝ) ≤ (2 / 3 : ℝ) ^ ((k : ℝ) / 3) := by
      have hk4 : (k : ℝ) / 3 ≤ 4 := by
        have : (k : ℝ) ≤ 12 := by exact_mod_cast hk12.le
        linarith
      calc (16 / 81 : ℝ) = (2 / 3 : ℝ) ^ (4 : ℝ) := by norm_num
        _ ≤ (2 / 3 : ℝ) ^ ((k : ℝ) / 3) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hk4
    have hcoeff_ge1 : (1 : ℝ) ≤
        3 * Real.exp 1 * (2 / 3 : ℝ) ^ ((k : ℝ) / 3) * (Real.exp 1 * (n : ℝ)) := by
      calc (1 : ℝ) ≤ 3 * 2 * (16 / 81) * 2 := by norm_num
        _ ≤ 3 * Real.exp 1 * (2 / 3 : ℝ) ^ ((k : ℝ) / 3) * (Real.exp 1 * (n : ℝ)) := by gcongr
    calc _ ≤ (Real.exp 1 * (n : ℝ)) ^ (γ + 1) := hstep1.trans hrat_le
      _ = 1 * (Real.exp 1 * (n : ℝ)) ^ (γ + 1) := (one_mul _).symm
      _ ≤ (3 * Real.exp 1 * (2 / 3 : ℝ) ^ ((k : ℝ) / 3) * (Real.exp 1 * (n : ℝ))) *
            (Real.exp 1 * (n : ℝ)) ^ (γ + 1) :=
          mul_le_mul_of_nonneg_right hcoeff_ge1 (by positivity)
      _ = 3 * Real.exp 1 * (2 / 3 : ℝ) ^ ((k : ℝ) / 3) *
            ((Real.exp 1 * (n : ℝ)) ^ (γ + 1) * (Real.exp 1 * (n : ℝ)) ^ (1 : ℝ)) := by
          rw [Real.rpow_one]; ring
      _ = 3 * Real.exp 1 * (2 / 3 : ℝ) ^ ((k : ℝ) / 3) * (Real.exp 1 * (n : ℝ)) ^ (γ + 2) := by
          rw [← Real.rpow_add (by positivity)]; congr 2; ring
  · -- Main regime `12 ≤ k`: set `ℓ₀ = (d - k) / 2` and `k₀ = ⌊(1 - r) k - γ⌋.toNat`.
    push Not at hk12
    let ℓ₀ : ℕ := (d - k) / 2
    have hℓ₀_le : ℓ₀ ≤ d - k := Nat.div_le_self (d - k) 2
    set r : ℝ := (ℓ₀ : ℝ) / ((d - k : ℕ) : ℝ)
    have hdk_Rpos : (0 : ℝ) < (d - k : ℕ) := by exact_mod_cast hdk_pos
    have hr_lo : (1 / 3 : ℝ) ≤ r := by
      dsimp only [r]
      rw [le_div_iff₀ hdk_Rpos]
      have h1 : d - k ≤ 3 * ℓ₀ := by dsimp only [ℓ₀]; omega
      have hR : ((d - k : ℕ) : ℝ) ≤ 3 * (ℓ₀ : ℝ) := by exact_mod_cast h1
      linarith
    have hr_hi : r ≤ (1 / 2 : ℝ) := by
      dsimp only [r]
      rw [div_le_iff₀ hdk_Rpos]
      have h1 : 2 * ℓ₀ ≤ d - k := by dsimp only [ℓ₀]; omega
      have hR : 2 * (ℓ₀ : ℝ) ≤ ((d - k : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    let target : ℝ := (1 - r) * (k : ℝ) - γ
    have htarget_ge5 : (5 : ℝ) ≤ target := by
      have hkR : (12 : ℝ) ≤ k := by exact_mod_cast hk12
      dsimp only [target]; nlinarith
    let k₀ : ℕ := ⌊target⌋.toNat
    have hk₀_cast : (k₀ : ℝ) = (⌊target⌋ : ℝ) := by
      dsimp only [k₀]; exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by linarith))
    have hk₀_le_target : (k₀ : ℝ) ≤ target := by rw [hk₀_cast]; exact Int.floor_le _
    have hk₀_ge_sub1 : target - 1 ≤ (k₀ : ℝ) := by
      rw [hk₀_cast]; linarith [Int.sub_one_lt_floor target]
    have hk₀_ge1 : 1 ≤ k₀ := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (k₀ : ℝ))
    have hk₀_le_k : k₀ ≤ k := by
      have : (k₀ : ℝ) ≤ (k : ℝ) := by dsimp only [target] at hk₀_le_target; nlinarith
      exact_mod_cast this
    have hk₀_le_23k : (k₀ : ℝ) ≤ (2 / 3 : ℝ) * (k : ℝ) := by
      dsimp only [target] at hk₀_le_target; nlinarith
    have hk₀_ge_k3 : (k : ℝ) / 3 ≤ (k₀ : ℝ) := by
      have hkR : (12 : ℝ) ≤ k := by exact_mod_cast hk12
      dsimp only [target] at hk₀_ge_sub1; nlinarith
    have hfeas : (k₀ : ℝ) + (k : ℝ) / ((d - k : ℕ) : ℝ) * (ℓ₀ : ℝ) ≤ (k : ℝ) - γ := by
      have heq : (k : ℝ) / ((d - k : ℕ) : ℝ) * (ℓ₀ : ℝ) = r * (k : ℝ) := by
        dsimp only [r]; ring
      rw [heq]; dsimp only [target] at hk₀_le_target; linarith
    refine ⟨k₀, ℓ₀, hk₀_le_k, hℓ₀_le, hfeas, fun ℓ => ?_⟩
    -- Step 1: Log-concavity gives `min(M(n, k) M(n, ℓ), M(n, ℓ + d - k)) / (M(n, k₀) M(n, ℓ + ℓ₀))
    -- ≤ M(n, k)^(1 - r) / M(n, k₀)`.
    have hmin_step :
        min ((monomialCount n k : ℝ) * (monomialCount n ℓ : ℝ))
            (monomialCount n (ℓ + d - k) : ℝ) /
          ((monomialCount n k₀ : ℝ) * (monomialCount n (ℓ + ℓ₀) : ℝ)) ≤
        (monomialCount n k : ℝ) ^ (1 - r) / (monomialCount n k₀ : ℝ) := by
      have hlc := monomialCount_log_concave hn_pos hdk_pos hℓ₀_le ℓ
      have hadd_eq : ℓ + (d - k) = ℓ + d - k := by omega
      rw [hadd_eq] at hlc
      set A := (monomialCount n k : ℝ) * (monomialCount n ℓ : ℝ)
      set B := (monomialCount n (ℓ + d - k) : ℝ)
      have hA_nn : 0 ≤ A := by positivity
      have hB_nn : 0 ≤ B := by positivity
      have hm_nn : 0 ≤ min A B := le_min hA_nn hB_nn
      have hmin_rpow : min A B ≤ A ^ (1 - r) * B ^ r := by
        have h1 : (min A B) ^ (1 - r) ≤ A ^ (1 - r) :=
          Real.rpow_le_rpow hm_nn (min_le_left _ _) (by linarith)
        have h2 : (min A B) ^ r ≤ B ^ r :=
          Real.rpow_le_rpow hm_nn (min_le_right _ _) (by linarith)
        calc min A B = (min A B) ^ ((1 - r) + r) := by rw [sub_add_cancel, Real.rpow_one]
          _ = (min A B) ^ (1 - r) * (min A B) ^ r := by
              rcases eq_or_lt_of_le hm_nn with h0 | hpos
              · rw [← h0, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith),
                  Real.zero_rpow (by linarith), mul_zero]
              · exact Real.rpow_add hpos _ _
          _ ≤ A ^ (1 - r) * B ^ r := by gcongr
      have hA_split : A ^ (1 - r) =
          (monomialCount n k : ℝ) ^ (1 - r) * (monomialCount n ℓ : ℝ) ^ (1 - r) :=
        Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hnum : min A B ≤
          (monomialCount n k : ℝ) ^ (1 - r) * (monomialCount n (ℓ + ℓ₀) : ℝ) := by
        calc min A B ≤ A ^ (1 - r) * B ^ r := hmin_rpow
          _ = (monomialCount n k : ℝ) ^ (1 - r) *
                ((monomialCount n ℓ : ℝ) ^ (1 - r) * B ^ r) := by rw [hA_split]; ring
          _ ≤ (monomialCount n k : ℝ) ^ (1 - r) * (monomialCount n (ℓ + ℓ₀) : ℝ) := by
              exact mul_le_mul_of_nonneg_left hlc (by positivity)
      have hmℓ0_pos : (0 : ℝ) < monomialCount n (ℓ + ℓ₀) := by
        exact_mod_cast monomialCount_pos hn_pos (ℓ + ℓ₀)
      calc min A B / ((monomialCount n k₀ : ℝ) * (monomialCount n (ℓ + ℓ₀) : ℝ))
          ≤ ((monomialCount n k : ℝ) ^ (1 - r) * (monomialCount n (ℓ + ℓ₀) : ℝ)) /
              ((monomialCount n k₀ : ℝ) * (monomialCount n (ℓ + ℓ₀) : ℝ)) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ = (monomialCount n k : ℝ) ^ (1 - r) / (monomialCount n k₀ : ℝ) :=
            mul_div_mul_right _ _ hmℓ0_pos.ne'
    -- Step 2: Upper bound `M(n, k) ≤ e * (e * n / k) ^ k`.
    have hMk_ub : (monomialCount n k : ℝ) ≤
        Real.exp 1 * (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
      have hmul : (monomialCount n k : ℝ) * (k.factorial : ℝ) ≤ ((n + k : ℕ) : ℝ) ^ k := by
        have hnat := monomialCount_mul_factorial hn_pos k
        have hprod : ∏ j ∈ Finset.range k, (n + j) ≤ (n + k) ^ k := by
          calc ∏ j ∈ Finset.range k, (n + j)
              ≤ ∏ _j ∈ Finset.range k, (n + k) :=
                Finset.prod_le_prod fun j hj => by have := Finset.mem_range.mp hj; omega
            _ = (n + k) ^ k := by simp
        exact_mod_cast hnat ▸ hprod
      have hnk_pow : ((n + k : ℕ) : ℝ) ^ k ≤ Real.exp 1 * (n : ℝ) ^ k := by
        have h1 : ((n + k : ℕ) : ℝ) = (n : ℝ) * (1 + (k : ℝ) / (n : ℝ)) := by
          push_cast; field_simp [(show (n : ℝ) ≠ 0 by positivity)]
        rw [h1, mul_pow, mul_comm ((n : ℝ) ^ k)]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        calc (1 + (k : ℝ) / (n : ℝ)) ^ k
            ≤ (Real.exp ((k : ℝ) / (n : ℝ))) ^ k :=
              pow_le_pow_left₀ (by positivity)
                (by linarith [Real.add_one_le_exp ((k : ℝ) / (n : ℝ))]) k
          _ = Real.exp ((k : ℝ) * ((k : ℝ) / (n : ℝ))) := by rw [← Real.exp_nat_mul]
          _ ≤ Real.exp 1 := by
              refine Real.exp_le_exp.mpr ?_
              rw [mul_div_assoc', div_le_one (by positivity)]
              have hkk : k * k ≤ n := by
                calc k * k ≤ d * d := Nat.mul_le_mul (by omega) (by omega)
                  _ = d ^ 2 := by ring
                  _ ≤ d ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
                  _ ≤ n := hd4
              exact_mod_cast hkk
      have hfac := div_exp_pow_le_factorial k
      have hk_posR : (0 : ℝ) < k := by exact_mod_cast hk
      have hstep : (monomialCount n k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k ≤
          Real.exp 1 * (n : ℝ) ^ k := by
        calc (monomialCount n k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k
            ≤ (monomialCount n k : ℝ) * (k.factorial : ℝ) :=
              mul_le_mul_of_nonneg_left hfac (Nat.cast_nonneg _)
          _ ≤ ((n + k : ℕ) : ℝ) ^ k := hmul
          _ ≤ Real.exp 1 * (n : ℝ) ^ k := hnk_pow
      have hrew : (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k * ((k : ℝ) / Real.exp 1) ^ k =
        (n : ℝ) ^ k := by
        rw [← mul_pow]; congr 1; field_simp [hk_posR.ne', he_pos.ne']
      have hstep2 : (monomialCount n k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k ≤
          (Real.exp 1 * (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k) * ((k : ℝ) / Real.exp 1) ^ k := by
        rw [mul_assoc, hrew]; exact hstep
      exact le_of_mul_le_mul_right hstep2 (by positivity)
    -- Step 3: Lower bound `M(n, k₀) ≥ (e * n / k₀)^k₀ / (3 * k₀)`.
    have hMk₀_lb : (Real.exp 1 * (n : ℝ) / (k₀ : ℝ)) ^ k₀ / (3 * (k₀ : ℝ)) ≤
        (monomialCount n k₀ : ℝ) := by
      have hmul : (n : ℝ) ^ k₀ ≤ (monomialCount n k₀ : ℝ) * (k₀.factorial : ℝ) := by
        have hnat := monomialCount_mul_factorial hn_pos k₀
        have hprod : n ^ k₀ ≤ ∏ j ∈ Finset.range k₀, (n + j) := by
          calc n ^ k₀ = ∏ _j ∈ Finset.range k₀, n := by simp
            _ ≤ ∏ j ∈ Finset.range k₀, (n + j) := Finset.prod_le_prod fun j _ => by omega
        exact_mod_cast hnat ▸ hprod
      have hfac := factorial_le_three_mul_div_exp_pow hk₀_ge1
      have hk₀_posR : (0 : ℝ) < k₀ := by exact_mod_cast hk₀_ge1
      rw [div_le_iff₀ (by positivity)]
      have hrew : (Real.exp 1 * (n : ℝ) / (k₀ : ℝ)) ^ k₀ * ((k₀ : ℝ) / Real.exp 1) ^ k₀ =
        (n : ℝ) ^ k₀ := by
        rw [← mul_pow]; congr 1; field_simp [hk₀_posR.ne', he_pos.ne']
      have hstep : (Real.exp 1 * (n : ℝ) / (k₀ : ℝ)) ^ k₀ * ((k₀ : ℝ) / Real.exp 1) ^ k₀ ≤
          ((monomialCount n k₀ : ℝ) * (3 * (k₀ : ℝ))) * ((k₀ : ℝ) / Real.exp 1) ^ k₀ := by
        rw [hrew]
        calc (n : ℝ) ^ k₀ ≤ (monomialCount n k₀ : ℝ) * (k₀.factorial : ℝ) := hmul
          _ ≤ (monomialCount n k₀ : ℝ) * (3 * (k₀ : ℝ) * ((k₀ : ℝ) / Real.exp 1) ^ k₀) :=
              mul_le_mul_of_nonneg_left hfac (Nat.cast_nonneg _)
          _ = ((monomialCount n k₀ : ℝ) * (3 * (k₀ : ℝ))) * ((k₀ : ℝ) / Real.exp 1) ^ k₀ := by ring
      exact le_of_mul_le_mul_right hstep (by positivity)
    -- Step 4: Combine into `M(n, k)^(1 - r) / M(n, k₀) ≤ 3 * e * (2/3)^(k/3) * (e * n)^(γ + 2)`.
    have hMk_rpow : (monomialCount n k : ℝ) ^ (1 - r) ≤
        Real.exp 1 * (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ ((1 - r) * (k : ℝ)) := by
      have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) hMk_ub (show (0 : ℝ) ≤ 1 - r by linarith)
      rw [Real.mul_rpow he_pos.le (by positivity), ← Real.rpow_natCast (_ / _),
        ← Real.rpow_mul (by positivity), mul_comm (k : ℝ)] at h1
      have he1r : (Real.exp 1) ^ (1 - r) ≤ Real.exp 1 := by
        calc (Real.exp 1) ^ (1 - r) ≤ (Real.exp 1) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ = Real.exp 1 := Real.rpow_one _
      exact h1.trans (mul_le_mul_of_nonneg_right he1r (by positivity))
    have hdiv_step :
        (monomialCount n k : ℝ) ^ (1 - r) / (monomialCount n k₀ : ℝ) ≤
          3 * Real.exp 1 * (k₀ : ℝ) *
            ((Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ ((1 - r) * (k : ℝ) - (k₀ : ℝ)) *
              ((k₀ : ℝ) / (k : ℝ)) ^ k₀) := by
      have hden_pos : (0 : ℝ) < (Real.exp 1 * (n : ℝ) / (k₀ : ℝ)) ^ k₀ / (3 * (k₀ : ℝ)) := by
        have : (0 : ℝ) < k₀ := by exact_mod_cast hk₀_ge1
        positivity
      have hq := div_le_div₀ (by positivity) hMk_rpow hden_pos hMk₀_lb
      refine hq.trans_eq ?_
      have hk_posR : (0 : ℝ) < k := by exact_mod_cast hk
      have hk₀_posR : (0 : ℝ) < k₀ := by exact_mod_cast hk₀_ge1
      have henk_pos : (0 : ℝ) < Real.exp 1 * (n : ℝ) / (k : ℝ) := by positivity
      have hsplit : (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ ((1 - r) * (k : ℝ)) =
          (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ ((1 - r) * (k : ℝ) - (k₀ : ℝ)) *
            (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k₀ := by
        rw [← Real.rpow_natCast (_ / _) k₀, ← Real.rpow_add henk_pos, sub_add_cancel]
      have hratio_pow :
          (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k₀ / (Real.exp 1 * (n : ℝ) / (k₀ : ℝ)) ^ k₀ =
            ((k₀ : ℝ) / (k : ℝ)) ^ k₀ := by
        rw [← div_pow]
        congr 1
        field_simp [hk_posR.ne', hk₀_posR.ne', he_pos.ne', (show (n : ℝ) ≠ 0 by positivity)]
      rw [div_div_eq_mul_div, hsplit]
      calc Real.exp 1 *
              ((Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ ((1 - r) * (k : ℝ) - (k₀ : ℝ)) *
                (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k₀) * (3 * (k₀ : ℝ)) /
              (Real.exp 1 * (n : ℝ) / (k₀ : ℝ)) ^ k₀
          = 3 * Real.exp 1 * (k₀ : ℝ) *
              ((Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ ((1 - r) * (k : ℝ) - (k₀ : ℝ)) *
                ((Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k₀ /
                  (Real.exp 1 * (n : ℝ) / (k₀ : ℝ)) ^ k₀)) := by ring
        _ = 3 * Real.exp 1 * (k₀ : ℝ) *
              ((Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ ((1 - r) * (k : ℝ) - (k₀ : ℝ)) *
                ((k₀ : ℝ) / (k : ℝ)) ^ k₀) := by rw [hratio_pow]
    have hfac1 : (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ ((1 - r) * (k : ℝ) - (k₀ : ℝ)) ≤
        (Real.exp 1 * (n : ℝ)) ^ (γ + 1) := by
      have hexp_nn : 0 ≤ (1 - r) * (k : ℝ) - (k₀ : ℝ) := by
        dsimp only [target] at hk₀_le_target; linarith
      have hexp_ub : (1 - r) * (k : ℝ) - (k₀ : ℝ) ≤ γ + 1 := by
        dsimp only [target] at hk₀_ge_sub1; linarith
      have hbase_le : Real.exp 1 * (n : ℝ) / (k : ℝ) ≤ Real.exp 1 * (n : ℝ) :=
        div_le_self (by positivity) (by exact_mod_cast hk)
      calc (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ ((1 - r) * (k : ℝ) - (k₀ : ℝ))
          ≤ (Real.exp 1 * (n : ℝ)) ^ ((1 - r) * (k : ℝ) - (k₀ : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hbase_le hexp_nn
        _ ≤ (Real.exp 1 * (n : ℝ)) ^ (γ + 1) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_ub
    have hfac2 : ((k₀ : ℝ) / (k : ℝ)) ^ k₀ ≤ (2 / 3 : ℝ) ^ ((k : ℝ) / 3) := by
      have hbase : (k₀ : ℝ) / (k : ℝ) ≤ 2 / 3 := by
        rw [div_le_iff₀ (by exact_mod_cast hk)]; linarith
      calc ((k₀ : ℝ) / (k : ℝ)) ^ k₀ ≤ (2 / 3 : ℝ) ^ k₀ :=
            pow_le_pow_left₀ (by positivity) hbase k₀
        _ = (2 / 3 : ℝ) ^ (k₀ : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ (2 / 3 : ℝ) ^ ((k : ℝ) / 3) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hk₀_ge_k3
    have hk₀_le_en : (k₀ : ℝ) ≤ Real.exp 1 * (n : ℝ) := by
      have hkn : (k₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hk₀_le_k.trans (by omega : k ≤ n))
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    calc _ ≤ 3 * Real.exp 1 * (k₀ : ℝ) *
              ((Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ ((1 - r) * (k : ℝ) - (k₀ : ℝ)) *
                ((k₀ : ℝ) / (k : ℝ)) ^ k₀) := hmin_step.trans hdiv_step
      _ ≤ 3 * Real.exp 1 * (Real.exp 1 * (n : ℝ)) *
            ((Real.exp 1 * (n : ℝ)) ^ (γ + 1) * (2 / 3 : ℝ) ^ ((k : ℝ) / 3)) := by gcongr
      _ = 3 * Real.exp 1 * (2 / 3 : ℝ) ^ ((k : ℝ) / 3) *
            ((Real.exp 1 * (n : ℝ)) ^ (γ + 1) * (Real.exp 1 * (n : ℝ)) ^ (1 : ℝ)) := by
          rw [Real.rpow_one]; ring
      _ = 3 * Real.exp 1 * (2 / 3 : ℝ) ^ ((k : ℝ) / 3) * (Real.exp 1 * (n : ℝ)) ^ (γ + 2) := by
          rw [← Real.rpow_add (by positivity)]; congr 2; ring

end ShiftedPartialsBarrier

/-! ### Unconditional non-degenerate joint-hypothesis witnesses -/

section NonVacuityWitnesses

/-- Unconditional explicit homogeneous product-depth-`1` formula computing `imm K n d` for any
`n ≥ 1, d ≥ 1` (using `n ^ (d - 1)` matrix-product paths). Witnessing that `IsHomogeneousFormula`,
`productDepth ≤ 1`, and `rename e C.polynomial = imm K n d` are jointly satisfiable on
non-degenerate parameters (e.g. `n ≥ 2 ^ 101`, `d ≥ 20`). -/
theorem exists_homog_formula_imm_witness (n d : ℕ) [NeZero n] (hd : 1 ≤ d) :
    ∃ (N : ℕ) (e : Fin N ≃ Fin d × Fin n × Fin n) (C : SPFormula K N),
      IsHomogeneousFormula C ∧
      C.productDepth ≤ 1 ∧
      rename e C.polynomial = imm K n d := by
  classical
  let N := Fintype.card (Fin d × Fin n × Fin n)
  let e : Fin N ≃ Fin d × Fin n × Fin n := (Fintype.equivFin _).symm
  let Path := Fin (d - 1) → Fin n
  let eqP : Path ≃ Fin (Fintype.card Path) := Fintype.equivFin Path
  let rowOf (p : Path) (i : Fin d) : Fin n :=
    if h : (i : ℕ) = 0 then ⟨0, NeZero.pos n⟩ else p ⟨(i : ℕ) - 1, by omega⟩
  let colOf (p : Path) (i : Fin d) : Fin n :=
    if h : (i : ℕ) + 1 < d then p ⟨(i : ℕ), by omega⟩ else ⟨0, NeZero.pos n⟩
  let termOf (u : Fin (Fintype.card Path)) : SPFormula K N :=
    SPFormula.mul fun i : Fin d => .input (e.symm (i, rowOf (eqP.symm u) i,
      colOf (eqP.symm u) i))
  let C : SPFormula K N := SPFormula.add (fun _ => (1 : K)) termOf
  have hterm_poly : ∀ u, (termOf u).polynomial =
      ∏ i : Fin d, (X (e.symm (i, rowOf (eqP.symm u) i, colOf (eqP.symm u) i)) :
        MvPolynomial (Fin N) K) := fun u => by
    dsimp only [termOf]
    rw [SPFormula.polynomial_mul]
    exact Finset.prod_congr rfl fun _ _ => SPFormula.polynomial_input _
  have hpoly : rename e C.polynomial = imm K n d := by
    rw [SPFormula.polynomial_add, map_sum]
    simp_rw [map_mul, rename_C, C_1, one_mul, hterm_poly, map_prod, rename_X,
      Equiv.apply_symm_apply]
    -- Show the sum over paths equals the `(0, 0)` entry of the matrix product `∏_{i : Fin d} M i`.
    rw [Equiv.sum_comp eqP.symm (fun p : Path =>
      ∏ i : Fin d, (X (i, rowOf p i, colOf p i) : MvPolynomial (Fin d × Fin n × Fin n) K))]
    -- Compare against `imm` by induction on `d ≥ 1`.
    unfold imm
    have hprod_entry : ∀ (m : ℕ) (hm : 1 ≤ m) (A : Fin m →
      Matrix (Fin n) (Fin n) (MvPolynomial (Fin d × Fin n × Fin n) K))
        (a b : Fin n),
        (List.ofFn A).prod a b =
          ∑ p : Fin (m - 1) → Fin n,
            ∏ i : Fin m,
              A i (if h : (i : ℕ) = 0 then a else p ⟨(i : ℕ) - 1, by omega⟩)
                (if h : (i : ℕ) + 1 < m then p ⟨(i : ℕ), by omega⟩ else b) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base =>
        intro A a b
        simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
          Fin.prod_univ_one]
        simp
      | succ m hm ih =>
        intro A a b
        rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
        simp_rw [ih (fun j => A j.succ)]
        -- Reindex `∑ c : Fin n, A 0 a c * ∑ q : Fin (m - 1) → Fin n, ...` as `∑ p : Fin m → Fin n,
        -- ...`.
        let heq : (Fin n × (Fin (m - 1) → Fin n)) ≃ (Fin m → Fin n) :=
          { toFun := fun ⟨c, q⟩ j =>
              if h : (j : ℕ) = 0 then c else q ⟨(j : ℕ) - 1, by omega⟩
            invFun := fun p => (p ⟨0, by omega⟩, fun j => p ⟨(j : ℕ) + 1, by omega⟩)
            left_inv := by
              rintro ⟨c, q⟩
              ext
              · simp
              · next j => simp
            right_inv := by
              intro p
              funext j
              by_cases hj : (j : ℕ) = 0
              · simp only [hj, ↓reduceDIte]; congr 1; exact Fin.ext hj.symm
              · simp only [hj, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp only; omega) }
        have hreindex :
            ∑ p : Fin m → Fin n,
                ∏ i : Fin (m + 1),
                  A i (if h : (i : ℕ) = 0 then a else p ⟨(i : ℕ) - 1, by omega⟩)
                    (if h : (i : ℕ) + 1 < m + 1 then p ⟨(i : ℕ), by omega⟩ else b) =
            ∑ c : Fin n, ∑ q : Fin (m - 1) → Fin n,
                ∏ i : Fin (m + 1),
                  A i (if h : (i : ℕ) = 0 then a else (heq (c, q)) ⟨(i : ℕ) - 1, by omega⟩)
                    (if h : (i : ℕ) + 1 < m + 1 then (heq (c, q)) ⟨(i : ℕ), by omega⟩ else b) :=
          (Fintype.sum_equiv heq _ _ fun _ => rfl).symm.trans (Fintype.sum_prod_type _)
        refine Eq.trans ?_ hreindex.symm
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Fin.prod_univ_succ]
        congr 1
        · simp [heq, show 0 < m by omega]
        · refine Finset.prod_congr rfl fun j _ => ?_
          simp only [Fin.val_succ, Nat.add_sub_cancel]
          refine congrArg₂ (A j.succ) ?_ ?_
          · by_cases hj0 : (j : ℕ) = 0
            · simp [hj0, heq]
            · simp [hj0, heq]
          · by_cases hjm : (j : ℕ) + 1 < m
            · have hjm' : (j : ℕ) + 1 + 1 < m + 1 := by omega
              simp [hjm, hjm', heq]
            · have hjm' : ¬ ((j : ℕ) + 1 + 1 < m + 1) := by omega
              simp [hjm, hjm']
    have h := (hprod_entry d hd (immMatrix K n d) 0 0).symm
    simpa [rowOf, colOf, immMatrix] using h
  have hhom : IsHomogeneousFormula C := by
    refine ⟨⟨d, ?_⟩, fun u => ⟨⟨d, ?_⟩, fun i => isHomogeneousFormula_input _⟩⟩
    · rw [SPFormula.polynomial_add]
      refine IsHomogeneous.sum _ _ _ fun u _ => ?_
      rw [C_1, one_mul, hterm_poly]
      simpa using IsHomogeneous.prod Finset.univ
        (fun i : Fin d =>
          (X (e.symm (i, rowOf (eqP.symm u) i, colOf (eqP.symm u) i)) : MvPolynomial (Fin N) K))
        (fun _ => 1) fun _ _ => isHomogeneous_X K _
    · rw [hterm_poly]
      simpa using IsHomogeneous.prod Finset.univ
        (fun i : Fin d =>
          (X (e.symm (i, rowOf (eqP.symm u) i, colOf (eqP.symm u) i)) : MvPolynomial (Fin N) K))
        (fun _ => 1) fun _ _ => isHomogeneous_X K _
  have hpd : C.productDepth ≤ 1 := by
    rw [SPFormula.productDepth_add]
    refine Finset.sup_le fun u _ => ?_
    dsimp only [termOf]
    rw [SPFormula.productDepth_mul]
    have h0 : Finset.univ.sup (fun i : Fin d =>
        SPFormula.productDepth
          ((Cslib.Circuits.Formula.input
            (e.symm (i, rowOf (eqP.symm u) i, colOf (eqP.symm u) i))) : SPFormula K N)) = 0 := by
      refine le_antisymm (Finset.sup_le fun i _ => ?_) (Nat.zero_le _)
      rw [SPFormula.productDepth_input]
    omega
  exact ⟨N, e, C, hhom, hpd, hpoly⟩

/-- Unconditional non-degenerate witness for Theorem 4.11 (`Δ = 1`): at `q = 5`, `d = 3`,
`k = (3 - 1) / 2 = 1`, there exists a homogeneous product-depth-`1` formula `C` computing
`rename e (nwPoly K 5 3 1)` with `C.nodeCount = 21 ≥ 5 = 5 ^ 1`. -/
theorem nw_depth_one_nonvacuity_witness (e : Fin 3 × Fin 5 ≃ Fin (5 * 3)) :
    ∃ C : SPFormula K (5 * 3),
      IsHomogeneousFormula C ∧
      C.productDepth ≤ 1 ∧
      C.polynomial = rename e (@nwPoly K _ 5 3 ((3 - 1) / 2) ⟨by decide⟩) ∧
      5 ^ ((3 - 1) / 2) ≤ C.nodeCount := by
  classical
  have hq5 : Nat.Prime 5 := by decide
  have : NeZero 5 := ⟨by decide⟩
  let eqC : (Fin 1 → ZMod 5) ≃ Fin 5 := Fintype.equivFinOfCardEq (by simp [ZMod.card])
  let termOf (u : Fin 5) : SPFormula K (5 * 3) :=
    SPFormula.mul fun i : Fin 3 =>
      .input (e (i, ⟨(∑ j : Fin 1, eqC.symm u j * ((i : ℕ) : ZMod 5) ^ (j : ℕ)).val,
        ZMod.val_lt _⟩))
  let C : SPFormula K (5 * 3) := SPFormula.add (fun _ => (1 : K)) termOf
  have hterm_poly : ∀ u, (termOf u).polynomial =
      ∏ i : Fin 3,
        (X (e (i, ⟨(∑ j : Fin 1, eqC.symm u j * ((i : ℕ) : ZMod 5) ^ (j : ℕ)).val,
          ZMod.val_lt _⟩)) : MvPolynomial (Fin (5 * 3)) K) := fun u => by
    dsimp only [termOf]
    rw [SPFormula.polynomial_mul]
    exact Finset.prod_congr rfl fun _ _ => SPFormula.polynomial_input _
  have hpoly : C.polynomial = rename e (nwPoly K 5 3 ((3 - 1) / 2)) := by
    rw [SPFormula.polynomial_add, nwPoly_eq_sum, map_sum]
    simp_rw [C_1, one_mul, hterm_poly, map_prod, rename_X]
    exact Equiv.sum_comp eqC.symm (fun c : Fin 1 → ZMod 5 =>
      ∏ i : Fin 3, (X (e (i, ⟨(∑ j : Fin 1, c j * ((i : ℕ) : ZMod 5) ^ (j : ℕ)).val,
        ZMod.val_lt _⟩)) : MvPolynomial (Fin (5 * 3)) K))
  have hhom : IsHomogeneousFormula C := by
    refine ⟨⟨3, ?_⟩, fun u => ⟨⟨3, ?_⟩, fun i => isHomogeneousFormula_input _⟩⟩
    · rw [hpoly]; exact IsHomogeneous.rename_isHomogeneous (isHomogeneous_nwPoly K 5 3 _)
    · rw [hterm_poly]
      simpa using IsHomogeneous.prod Finset.univ
        (fun i : Fin 3 =>
          (X (e (i, ⟨(∑ j : Fin 1, eqC.symm u j * ((i : ℕ) : ZMod 5) ^ (j : ℕ)).val,
            ZMod.val_lt _⟩)) : MvPolynomial (Fin (5 * 3)) K))
        (fun _ => 1) fun _ _ => isHomogeneous_X K _
  have hpd : C.productDepth ≤ 1 := by
    rw [SPFormula.productDepth_add]
    refine Finset.sup_le fun u _ => ?_
    dsimp only [termOf]
    rw [SPFormula.productDepth_mul]
    have h0 : Finset.univ.sup (fun i : Fin 3 =>
        SPFormula.productDepth
          ((Cslib.Circuits.Formula.input
            (e (i, ⟨(∑ j : Fin 1, eqC.symm u j * ((i : ℕ) : ZMod 5) ^ (j : ℕ)).val,
              ZMod.val_lt _⟩))) : SPFormula K (5 * 3))) = 0 := by
      refine le_antisymm (Finset.sup_le fun i _ => ?_) (Nat.zero_le _)
      rw [SPFormula.productDepth_input]
    omega
  exact ⟨C, hhom, hpd, hpoly, low_depth_homog_formula_nw_lb_depth_one hq5 (by decide) (by decide) e
    C hpoly hhom hpd⟩

end NonVacuityWitnesses

end Papers.arxiv_2211_07691
