/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryuji Takagi, Hiroyasu Tajima, Mile Gu,
   "Universal Sampling Lower Bounds for Quantum Error Mitigation", arXiv:2208.09178,
   https://arxiv.org/abs/2208.09178, DOI: https://doi.org/10.1103/PhysRevLett.131.210602.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_09178.QuantumLSI
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Local Depolarizing Relative-Entropy Contraction (Appendix D, eq. (793))

This module completes the self-contained proof of the Kastoryano–Temme /
Müller-Hermes–Stilck França–Wolf relative-entropy contraction inequality (Appendix D, eq. (793))
by combining `quantum_lsi2` with the Stroock–Varopoulos inequality and Grönwall's ODE argument
along the depolarizing semigroup `ρ_t = 𝒟_{1 - e^{-t}}^{⊗ M}(ρ)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_09178

open scoped Matrix MatrixOrder ComplexOrder ComplexConjugate
open Matrix Cslib.Quantum Filter Topology

/-! ### Step 6: Stroock–Varopoulos Inequality & Depolarizing Semigroup Contraction (eq. (793)) -/

/-- Scalar Stroock–Varopoulos inequality: `4 (√a - √b)^2 ≤ (a - b)(ln a - ln b)` for `a, b > 0`. -/
private theorem scalar_stroock_varopoulos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    4 * (Real.sqrt a - Real.sqrt b) ^ 2 ≤ (a - b) * (Real.log a - Real.log b) := by
  have hmain : ∀ x y : ℝ, 0 < y → y < x →
      4 * (x - y) ^ 2 ≤ (x ^ 2 - y ^ 2) * (Real.log (x ^ 2) - Real.log (y ^ 2)) := by
    intro x y hy hyx
    have hx : 0 < x := lt_trans hy hyx
    set t : ℝ := x / y
    have ht1 : 1 < t := (one_lt_div hy).mpr hyx
    -- Show `h(t) = (t + 1) ln t - 2 (t - 1) ≥ 0` for `t ≥ 1`
    let h : ℝ → ℝ := fun s => (s + 1) * Real.log s - 2 * (s - 1)
    let h' : ℝ → ℝ := fun s => Real.log s + s⁻¹ - 1
    have hh_deriv : ∀ s ∈ Set.Ici (1 : ℝ), HasDerivAt h (h' s) s := by
      intro s hs
      have hs0 : (0 : ℝ) < s := lt_of_lt_of_le zero_lt_one hs
      have hlin : HasDerivAt (fun r : ℝ => r + 1) 1 s := by
        simpa using (hasDerivAt_id s).add_const 1
      have h1 := hlin.fun_mul (Real.hasDerivAt_log (ne_of_gt hs0))
      have h2 : HasDerivAt (fun r : ℝ => 2 * (r - 1)) 2 s := by
        simpa using ((hasDerivAt_id s).sub_const 1).const_mul 2
      have htot := h1.fun_sub h2
      have heq : 1 * Real.log s + (s + 1) * s⁻¹ - 2 = h' s := by
        dsimp only [h']; field_simp [ne_of_gt hs0]; ring
      rwa [heq] at htot
    have hh'_deriv : ∀ s ∈ Set.Ici (1 : ℝ), HasDerivAt h' ((s - 1) / s ^ 2) s := by
      intro s hs
      have hs0 : (0 : ℝ) < s := lt_of_lt_of_le zero_lt_one hs
      have h1 := Real.hasDerivAt_log (ne_of_gt hs0)
      have h2 := (hasDerivAt_id s).fun_inv (ne_of_gt hs0)
      have htot := (h1.fun_add h2).sub_const 1
      have heq : s⁻¹ + -(1 : ℝ) / id s ^ 2 = (s - 1) / s ^ 2 := by
        dsimp only [id_eq]; field_simp [ne_of_gt hs0]; ring
      rwa [heq] at htot
    have hh'_mono : MonotoneOn h' (Set.Ici 1) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 1)
        (fun s hs => (hh'_deriv s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hh'_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          have hs1 : 1 ≤ s := interior_subset hs
          rw [(hh'_deriv s hs1).deriv]
          exact div_nonneg (by linarith) (sq_nonneg _))
    have hh'_nn : ∀ s ∈ Set.Ici (1 : ℝ), 0 ≤ h' s := fun s hs => by
      have h0 : h' 1 = 0 := by simp [h']
      rw [← h0]; exact hh'_mono le_rfl hs hs
    have hh_mono : MonotoneOn h (Set.Ici 1) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 1)
        (fun s hs => (hh_deriv s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hh_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [(hh_deriv s (interior_subset hs)).deriv]
          exact hh'_nn s (interior_subset hs))
    have hht : 0 ≤ h t := by
      have h0 : h 1 = 0 := by simp [h]
      rw [← h0]; exact hh_mono le_rfl (le_of_lt ht1) (le_of_lt ht1)
    have hlogt : Real.log t = Real.log x - Real.log y :=
      Real.log_div (ne_of_gt hx) (ne_of_gt hy)
    have hlog_sq : Real.log (x ^ 2) - Real.log (y ^ 2) = 2 * Real.log t := by
      rw [Real.log_pow, Real.log_pow, hlogt]; push_cast; ring
    rw [hlog_sq]
    have hht' : 2 * (t - 1) ≤ (t + 1) * Real.log t := by dsimp only [h] at hht; linarith
    have hmul := mul_le_mul_of_nonneg_left hht'
      (mul_nonneg (le_of_lt hy) (by linarith : (0 : ℝ) ≤ x - y))
    have hyt : y * t = x := mul_div_cancel₀ x (ne_of_gt hy)
    have h1 : y * (x - y) * (2 * (t - 1)) = 2 * (x - y) ^ 2 := by
      calc
        y * (x - y) * (2 * (t - 1)) = 2 * (x - y) * (y * t - y) := by ring
        _ = 2 * (x - y) ^ 2 := by rw [hyt]; ring
    have h2 : y * (x - y) * ((t + 1) * Real.log t) = (x ^ 2 - y ^ 2) * Real.log t := by
      calc
        y * (x - y) * ((t + 1) * Real.log t) = (x - y) * (y * t + y) * Real.log t := by ring
        _ = (x ^ 2 - y ^ 2) * Real.log t := by rw [hyt]; ring
    linarith
  set x := Real.sqrt a
  set y := Real.sqrt b
  have hx : 0 < x := Real.sqrt_pos.mpr ha
  have hy : 0 < y := Real.sqrt_pos.mpr hb
  have hax : x ^ 2 = a := Real.sq_sqrt (le_of_lt ha)
  have hby : y ^ 2 = b := Real.sq_sqrt (le_of_lt hb)
  rw [← hax, ← hby]
  rcases lt_trichotomy x y with hxy | hxy | hyx
  · have h := hmain y x hx hxy
    nlinarith [sq_nonneg (x - y)]
  · rw [hxy]; simp
  · exact hmain x y hy hyx

/-- Quantum Stroock–Varopoulos inequality for a single-qubit depolarizing channel `Φ_m`:
`4 ℰ_m(√ρ) ≤ Tr((ρ - Φ_m(ρ)) log ρ).re` for every `ρ.PosDef`. -/
private theorem stroock_varopoulos_singleQubit (M : ℕ) (m : Fin M)
    {ρ : Matrix (Fin M → Bool) (Fin M → Bool) ℂ} (hρ : ρ.PosDef) :
    4 * dirichletForm M m (CFC.sqrt ρ) ≤
      ((ρ - (singleQubitCompleteDepolarizing M m).apply ρ) * cfc Real.log ρ).trace.re := by
  have hH := hρ.isHermitian
  let U : Matrix (Fin M → Bool) (Fin M → Bool) ℂ := (hH.eigenvectorUnitary : Matrix _ _ ℂ)
  have hU'U : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  let d := hH.eigenvalues
  have hd_pos : ∀ i, 0 < d i := fun i => hρ.eigenvalues_pos i
  have hspec : ρ = U * diagonal (fun i => (d i : ℂ)) * Uᴴ := by
    simpa [U, d, Unitary.conjStarAlgAut_apply, Function.comp_def,
      Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  have hsqrt_spec : CFC.sqrt ρ = U * diagonal (fun i => (Real.sqrt (d i) : ℂ)) * Uᴴ := by
    have hD : (diagonal fun i => (Real.sqrt (d i) : ℂ)).PosSemidef :=
      Matrix.posSemidef_diagonal_iff.mpr fun i => Complex.nonneg_iff.mpr ⟨Real.sqrt_nonneg _, rfl⟩
    have hconj_psd : (U * diagonal (fun i => (Real.sqrt (d i) : ℂ)) * Uᴴ).PosSemidef :=
      hD.mul_mul_conjTranspose_same U
    have hsq : (U * diagonal (fun i => (Real.sqrt (d i) : ℂ)) * Uᴴ) *
        (U * diagonal (fun i => (Real.sqrt (d i) : ℂ)) * Uᴴ) = ρ := by
      have hmid : (U * diagonal (fun i => (Real.sqrt (d i) : ℂ)) * Uᴴ) *
          (U * diagonal (fun i => (Real.sqrt (d i) : ℂ)) * Uᴴ) =
          U * (diagonal (fun i => (Real.sqrt (d i) : ℂ)) * ((Uᴴ * U) *
            diagonal (fun i => (Real.sqrt (d i) : ℂ)))) * Uᴴ := by simp only [Matrix.mul_assoc]
      rw [hmid, hU'U, Matrix.one_mul, diagonal_mul_diagonal, hspec]
      congr 3; funext i
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt (hd_pos i))]
    rw [← hsq, CFC.sqrt_mul_self _ hconj_psd.nonneg]
  have hlog_spec : cfc Real.log ρ = U * diagonal (fun i => (Real.log (d i) : ℂ)) * Uᴴ := by
    rw [hH.cfc_eq Real.log]
    unfold Matrix.IsHermitian.cfc
    simp [U, d, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose]
  -- Per-Pauli bound: `4 (Tr(ρ) - Tr(√ρ P √ρ Pᴴ)) ≤ Tr((ρ - P ρ Pᴴ) log ρ)`
  have hPauli : ∀ a b : Fin M → Bool,
      4 * (ρ.trace.re -
          (CFC.sqrt ρ * (pauliString a b * CFC.sqrt ρ * (pauliString a b)ᴴ)).trace.re) ≤
        ((ρ - pauliString a b * ρ * (pauliString a b)ᴴ) * cfc Real.log ρ).trace.re := by
    intro a b
    let P := pauliString a b
    let W : Matrix (Fin M → Bool) (Fin M → Bool) ℂ := Uᴴ * P * U
    have hP_u : P ∈ unitaryGroup (Fin M → Bool) ℂ := pauliString_mem_unitaryGroup a b
    have hW_u : W ∈ unitaryGroup (Fin M → Bool) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
      have hP1 : P * Pᴴ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hP_u
      calc
        (Uᴴ * P * U) * (Uᴴ * P * U)ᴴ
          = Uᴴ * P * (U * Uᴴ) * Pᴴ * U := by
            simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = Uᴴ * (P * Pᴴ) * U := by rw [hUU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hP1, Matrix.mul_one, hU'U]
    have hW_row : ∀ i, ∑ j, Complex.normSq (W i j) = 1 := fun i => by
      have h1 : (W * Wᴴ) i i = 1 := by
        have hWW : W * Wᴴ = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hW_u
        rw [hWW, Matrix.one_apply_eq]
      have h2 : ((W * Wᴴ) i i).re = ∑ j, Complex.normSq (W i j) := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      rw [← h2, h1, Complex.one_re]
    have hP_symm : Pᴴ = (Cslib.BitString.signVal (a ⬝ᵥ b) : ℂ) • P := by
      dsimp only [P]; unfold pauliString
      rw [conjTranspose_mul, (pauliXPow_isHermitian a).eq, (pauliZPow_isHermitian b).eq,
        pauliZPow_mul_pauliXPow]
    have hW_symm : ∀ i j, Complex.normSq (W j i) = Complex.normSq (W i j) := fun i j => by
      have hWH : Wᴴ = (Cslib.BitString.signVal (a ⬝ᵥ b) : ℂ) • W := by
        simp only [W, conjTranspose_mul, conjTranspose_conjTranspose, hP_symm, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_assoc]
      have hji : star (W i j) = (Cslib.BitString.signVal (a ⬝ᵥ b) : ℂ) * W j i := by
        have := congrFun (congrFun hWH j) i
        simpa [Matrix.conjTranspose_apply] using this
      have hsign_sq : Complex.normSq (Cslib.BitString.signVal (a ⬝ᵥ b) : ℂ) = 1 := by
        rw [Complex.normSq_ofReal]
        cases (a ⬝ᵥ b) <;> simp [Cslib.BitString.signVal]
      have hns := congrArg Complex.normSq hji
      rw [Complex.star_def, Complex.normSq_conj, map_mul, hsign_sq, one_mul] at hns
      exact hns.symm
    -- Diagonalize trace formulas in eigenbasis `U`
    have hconj_tr : ∀ (f g : (Fin M → Bool) → ℝ),
        ((U * diagonal (fun i => (f i : ℂ)) * Uᴴ) *
            (P * (U * diagonal (fun j => (g j : ℂ)) * Uᴴ) * Pᴴ)).trace.re =
          ∑ i, ∑ j, f i * g j * Complex.normSq (W i j) := by
      intro f g
      have htr : ((U * diagonal (fun i => (f i : ℂ)) * Uᴴ) *
            (P * (U * diagonal (fun j => (g j : ℂ)) * Uᴴ) * Pᴴ)).trace =
          (diagonal (fun i => (f i : ℂ)) * W * diagonal (fun j => (g j : ℂ)) * Wᴴ).trace := by
        have hWH : Uᴴ * Pᴴ * U = Wᴴ := by
          simp only [W, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
        calc
          ((U * diagonal (fun i => (f i : ℂ)) * Uᴴ) *
              (P * (U * diagonal (fun j => (g j : ℂ)) * Uᴴ) * Pᴴ)).trace
            = (U * (diagonal (fun i => (f i : ℂ)) * (Uᴴ * P * U) *
                diagonal (fun j => (g j : ℂ)) * Uᴴ * Pᴴ)).trace := by
              simp only [Matrix.mul_assoc]
          _ = ((diagonal (fun i => (f i : ℂ)) * (Uᴴ * P * U) *
                diagonal (fun j => (g j : ℂ)) * Uᴴ * Pᴴ) * U).trace :=
              Matrix.trace_mul_comm _ _
          _ = (diagonal (fun i => (f i : ℂ)) * W * diagonal (fun j => (g j : ℂ)) * Wᴴ).trace := by
              rw [← hWH]; simp only [W, Matrix.mul_assoc]
      rw [htr]
      have hentry : ∀ i j,
          (diagonal (fun i => (f i : ℂ)) * W * diagonal (fun j => (g j : ℂ))) i j =
            (f i : ℂ) * W i j * (g j : ℂ) := fun i j => by
        rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        hentry, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hmul : (f i : ℂ) * W i j * (g j : ℂ) * star (W i j) =
          ((f i * g j * Complex.normSq (W i j) : ℝ) : ℂ) := by
        calc
          (f i : ℂ) * W i j * (g j : ℂ) * star (W i j)
            = (f i : ℂ) * (g j : ℂ) * (W i j * star (W i j)) := by ring
          _ = ((f i * g j * Complex.normSq (W i j) : ℝ) : ℂ) := by
              rw [Complex.star_def, Complex.mul_conj]; push_cast; ring
      rw [hmul, Complex.ofReal_re]
    have htr_ρ : ρ.trace.re = ∑ i, d i := by
      conv_lhs => rw [hspec]
      rw [Matrix.trace_mul_cycle, hU'U, Matrix.one_mul, trace_diagonal, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => Complex.ofReal_re _
    have htr_ρlog : (ρ * cfc Real.log ρ).trace.re = ∑ i, d i * Real.log (d i) := by
      rw [hlog_spec, hspec]
      have hmid : (U * diagonal (fun i => (d i : ℂ)) * Uᴴ) *
          (U * diagonal (fun i => (Real.log (d i) : ℂ)) * Uᴴ) =
          U * (diagonal (fun i => (d i : ℂ)) * ((Uᴴ * U) *
            diagonal (fun i => (Real.log (d i) : ℂ)))) * Uᴴ := by simp only [Matrix.mul_assoc]
      rw [hmid, hU'U, Matrix.one_mul, diagonal_mul_diagonal, Matrix.trace_mul_cycle, hU'U,
        Matrix.one_mul, trace_diagonal, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [← Complex.ofReal_mul, Complex.ofReal_re]
    have hlhs_eq : 4 * (ρ.trace.re -
          (CFC.sqrt ρ * (P * CFC.sqrt ρ * Pᴴ)).trace.re) =
        2 * ∑ i, ∑ j, (Real.sqrt (d i) - Real.sqrt (d j)) ^ 2 * Complex.normSq (W i j) := by
      rw [htr_ρ, hsqrt_spec, hconj_tr (fun i => Real.sqrt (d i)) (fun j => Real.sqrt (d j))]
      have h1 : ∑ i, ∑ j, d i * Complex.normSq (W i j) = ∑ i, d i := by
        refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, hW_row i, mul_one]
      have h2 : ∑ i, ∑ j, d j * Complex.normSq (W i j) = ∑ i, d i := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hcol : ∑ i, Complex.normSq (W i j) = 1 := by
          rw [← hW_row j]
          exact Finset.sum_congr rfl fun i _ => hW_symm j i
        rw [← Finset.mul_sum, hcol, mul_one]
      have hsplit : ∀ i j, (Real.sqrt (d i) - Real.sqrt (d j)) ^ 2 * Complex.normSq (W i j) =
          d i * Complex.normSq (W i j) + d j * Complex.normSq (W i j) -
            2 * (Real.sqrt (d i) * Real.sqrt (d j) * Complex.normSq (W i j)) := fun i j => by
        rw [sub_sq, Real.sq_sqrt (le_of_lt (hd_pos i)), Real.sq_sqrt (le_of_lt (hd_pos j))]; ring
      simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [h1, h2]
      simp_rw [← Finset.mul_sum]
      ring
    have hrhs_eq : ((ρ - P * ρ * Pᴴ) * cfc Real.log ρ).trace.re =
        (1 / 2) * ∑ i, ∑ j, (d i - d j) * (Real.log (d i) - Real.log (d j)) *
          Complex.normSq (W i j) := by
      rw [Matrix.sub_mul, trace_sub, Complex.sub_re, htr_ρlog]
      have hPlog : (P * ρ * Pᴴ * cfc Real.log ρ).trace.re =
          ∑ i, ∑ j, Real.log (d i) * d j * Complex.normSq (W i j) := by
        rw [Matrix.trace_mul_comm (P * ρ * Pᴴ) (cfc Real.log ρ), hlog_spec, hspec]
        exact hconj_tr (fun i => Real.log (d i)) d
      rw [hPlog]
      have h1 : ∑ i, ∑ j, d i * Real.log (d i) * Complex.normSq (W i j) =
          ∑ i, d i * Real.log (d i) :=
        Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, hW_row i, mul_one]
      have h2 : ∑ i, ∑ j, d j * Real.log (d j) * Complex.normSq (W i j) =
          ∑ i, d i * Real.log (d i) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hcol : ∑ i, Complex.normSq (W i j) = 1 := by
          rw [← hW_row j]
          exact Finset.sum_congr rfl fun i _ => hW_symm j i
        rw [← Finset.mul_sum, hcol, mul_one]
      have h3 : ∑ i, ∑ j, d i * Real.log (d j) * Complex.normSq (W i j) =
          ∑ i, ∑ j, Real.log (d i) * d j * Complex.normSq (W i j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        rw [hW_symm j i]; ring
      have hsplit : ∀ i j,
          (d i - d j) * (Real.log (d i) - Real.log (d j)) * Complex.normSq (W i j) =
          d i * Real.log (d i) * Complex.normSq (W i j) +
            d j * Real.log (d j) * Complex.normSq (W i j) -
            d i * Real.log (d j) * Complex.normSq (W i j) -
            Real.log (d i) * d j * Complex.normSq (W i j) := fun i j => by ring
      simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [h1, h2, h3]
      ring
    rw [hlhs_eq, hrhs_eq]
    have hsum_le :
        ∑ i, ∑ j, 4 * (Real.sqrt (d i) - Real.sqrt (d j)) ^ 2 * Complex.normSq (W i j) ≤
          ∑ i, ∑ j, (d i - d j) * (Real.log (d i) - Real.log (d j)) * Complex.normSq (W i j) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (scalar_stroock_varopoulos (hd_pos i) (hd_pos j))
          (Complex.normSq_nonneg _)
    have h4mul :
        ∑ i, ∑ j, 4 * (Real.sqrt (d i) - Real.sqrt (d j)) ^ 2 * Complex.normSq (W i j) =
          4 * ∑ i, ∑ j, (Real.sqrt (d i) - Real.sqrt (d j)) ^ 2 * Complex.normSq (W i j) := by
      simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [h4mul] at hsum_le
    linarith
  -- Average `hPauli` over the 4 single-qubit Paulis on qubit `m`
  have hsqrt_H : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
  have hsqrt_sq : CFC.sqrt ρ * CFC.sqrt ρ = ρ :=
    CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg
  rw [dirichletForm_eq_sub, hsqrt_H, hsqrt_sq, apply_singleQubitCompleteDepolarizing_eq_sum',
    apply_singleQubitCompleteDepolarizing_eq_sum']
  simp only [Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, trace_sub, trace_smul, smul_eq_mul,
    Matrix.mul_sum, Matrix.sum_mul, trace_sum]
  have h14_re : ∀ z : ℂ, ((4 : ℂ)⁻¹ * z).re = (1 / 4 : ℝ) * z.re := fun z => by
    have : (4 : ℂ)⁻¹ = ((1 / 4 : ℝ) : ℂ) := by norm_num
    rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  simp only [Complex.sub_re, h14_re, Complex.re_sum]
  have h00 := hPauli (Pi.single m false) (Pi.single m false)
  have h01 := hPauli (Pi.single m false) (Pi.single m true)
  have h10 := hPauli (Pi.single m true) (Pi.single m false)
  have h11 := hPauli (Pi.single m true) (Pi.single m true)
  simp only [Matrix.sub_mul, trace_sub, Complex.sub_re] at h00 h01 h10 h11
  simp only [Fintype.sum_bool]
  linarith

/-! ### Depolarizing Semigroup Flow and Grönwall ODE -/

/-- Commutativity of distinct single-qubit completely depolarizing channels. -/
private theorem apply_depol_comm (M : ℕ) {m₁ m₂ : Fin M} (hne : m₁ ≠ m₂)
    (X : Matrix (Fin M → Bool) (Fin M → Bool) ℂ) :
    (singleQubitCompleteDepolarizing M m₁).apply
      ((singleQubitCompleteDepolarizing M m₂).apply X) =
    (singleQubitCompleteDepolarizing M m₂).apply
      ((singleQubitCompleteDepolarizing M m₁).apply X) := by
  have hp_comm : ∀ a₁ b₁ a₂ b₂ : Bool,
      pauliString (Pi.single m₁ a₁) (Pi.single m₁ b₁) *
        pauliString (Pi.single m₂ a₂) (Pi.single m₂ b₂) =
      pauliString (Pi.single m₂ a₂) (Pi.single m₂ b₂) *
        pauliString (Pi.single m₁ a₁) (Pi.single m₁ b₁) := by
    intro a₁ b₁ a₂ b₂
    have hdot1 : (Pi.single m₂ a₂ : Fin M → Bool) ⬝ᵥ (Pi.single m₁ b₁ : Fin M → Bool) = false := by
      unfold dotProduct
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases h : j = m₁
      · subst h; simp [Pi.single_eq_of_ne hne]
      · simp [Pi.single_eq_of_ne h]
    have hdot2 : (Pi.single m₁ a₁ : Fin M → Bool) ⬝ᵥ (Pi.single m₂ b₂ : Fin M → Bool) = false := by
      unfold dotProduct
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases h : j = m₂
      · subst h; simp [Pi.single_eq_of_ne hne.symm]
      · simp [Pi.single_eq_of_ne h]
    have hsign : (Cslib.BitString.signVal false : ℂ) = 1 := by simp [Cslib.BitString.signVal]
    unfold pauliString
    calc
      pauliXPow (Pi.single m₁ a₁) * pauliZPow (Pi.single m₁ b₁) *
          (pauliXPow (Pi.single m₂ a₂) * pauliZPow (Pi.single m₂ b₂))
        = pauliXPow (Pi.single m₁ a₁) * (pauliZPow (Pi.single m₁ b₁) *
            pauliXPow (Pi.single m₂ a₂)) * pauliZPow (Pi.single m₂ b₂) := by
          simp only [Matrix.mul_assoc]
      _ = pauliXPow (Pi.single m₁ a₁ + Pi.single m₂ a₂) *
            pauliZPow (Pi.single m₁ b₁ + Pi.single m₂ b₂) := by
          rw [pauliZPow_mul_pauliXPow, hdot1, hsign, one_smul, ← Matrix.mul_assoc,
            pauliXPow_mul, Matrix.mul_assoc, pauliZPow_mul]
      _ = pauliXPow (Pi.single m₂ a₂ + Pi.single m₁ a₁) *
            pauliZPow (Pi.single m₂ b₂ + Pi.single m₁ b₁) := by
          have ha : (Pi.single m₁ a₁ : Fin M → Bool) + Pi.single m₂ a₂ =
              Pi.single m₂ a₂ + Pi.single m₁ a₁ := add_comm _ _
          have hb : (Pi.single m₁ b₁ : Fin M → Bool) + Pi.single m₂ b₂ =
              Pi.single m₂ b₂ + Pi.single m₁ b₁ := add_comm _ _
          rw [ha, hb]
      _ = pauliXPow (Pi.single m₂ a₂) * pauliZPow (Pi.single m₂ b₂) *
            (pauliXPow (Pi.single m₁ a₁) * pauliZPow (Pi.single m₁ b₁)) := by
          rw [← pauliXPow_mul, ← pauliZPow_mul, Matrix.mul_assoc,
            ← Matrix.mul_assoc (pauliXPow (Pi.single m₁ a₁)),
            show pauliXPow (Pi.single m₁ a₁) * pauliZPow (Pi.single m₂ b₂) =
              pauliZPow (Pi.single m₂ b₂) * pauliXPow (Pi.single m₁ a₁) by
              rw [pauliZPow_mul_pauliXPow, hdot2, hsign, one_smul]]
          simp only [Matrix.mul_assoc]
  have hcomp : ∀ k₁ k₂ : Fin M,
      (singleQubitCompleteDepolarizing M k₁).apply
        ((singleQubitCompleteDepolarizing M k₂).apply X) =
      ((4 : ℂ)⁻¹ * (4 : ℂ)⁻¹) •
        ∑ a₂ : Bool, ∑ b₂ : Bool, ∑ a₁ : Bool, ∑ b₁ : Bool,
          pauliString (Pi.single k₁ a₁) (Pi.single k₁ b₁) *
            (pauliString (Pi.single k₂ a₂) (Pi.single k₂ b₂) * X *
              (pauliString (Pi.single k₂ a₂) (Pi.single k₂ b₂))ᴴ) *
            (pauliString (Pi.single k₁ a₁) (Pi.single k₁ b₁))ᴴ := by
    intro k₁ k₂
    conv_lhs => arg 2; rw [apply_singleQubitCompleteDepolarizing_eq_sum' M k₂]
    rw [QuantumChannel.apply_smul, QuantumChannel.apply_sum]
    simp_rw [QuantumChannel.apply_sum, apply_singleQubitCompleteDepolarizing_eq_sum' M k₁,
      ← Finset.smul_sum]
    rw [smul_smul]
  rw [hcomp m₁ m₂, hcomp m₂ m₁]
  refine congrArg (((4 : ℂ)⁻¹ * (4 : ℂ)⁻¹) • ·) ?_
  -- Reorder `∑ a₂, ∑ b₂, ∑ a₁, ∑ b₁` to `∑ a₁, ∑ b₁, ∑ a₂, ∑ b₂`
  conv_lhs =>
    arg 2; ext a₂; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  conv_lhs =>
    arg 2; ext a₂; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun a₂ _ =>
    Finset.sum_congr rfl fun b₂ _ => ?_
  have hc := hp_comm a₁ b₁ a₂ b₂
  have hcH : (pauliString (Pi.single m₁ a₁) (Pi.single m₁ b₁))ᴴ *
        (pauliString (Pi.single m₂ a₂) (Pi.single m₂ b₂))ᴴ =
      (pauliString (Pi.single m₂ a₂) (Pi.single m₂ b₂))ᴴ *
        (pauliString (Pi.single m₁ a₁) (Pi.single m₁ b₁))ᴴ := by
    rw [← conjTranspose_mul, ← conjTranspose_mul, hc]
  calc
    pauliString (Pi.single m₁ a₁) (Pi.single m₁ b₁) *
        (pauliString (Pi.single m₂ a₂) (Pi.single m₂ b₂) * X *
          (pauliString (Pi.single m₂ a₂) (Pi.single m₂ b₂))ᴴ) *
        (pauliString (Pi.single m₁ a₁) (Pi.single m₁ b₁))ᴴ
      = (pauliString (Pi.single m₁ a₁) (Pi.single m₁ b₁) *
          pauliString (Pi.single m₂ a₂) (Pi.single m₂ b₂)) * X *
        ((pauliString (Pi.single m₂ a₂) (Pi.single m₂ b₂))ᴴ *
          (pauliString (Pi.single m₁ a₁) (Pi.single m₁ b₁))ᴴ) := by simp only [Matrix.mul_assoc]
    _ = (pauliString (Pi.single m₂ a₂) (Pi.single m₂ b₂) *
          pauliString (Pi.single m₁ a₁) (Pi.single m₁ b₁)) * X *
        ((pauliString (Pi.single m₁ a₁) (Pi.single m₁ b₁))ᴴ *
          (pauliString (Pi.single m₂ a₂) (Pi.single m₂ b₂))ᴴ) := by rw [hc, hcH]
    _ = pauliString (Pi.single m₂ a₂) (Pi.single m₂ b₂) *
          (pauliString (Pi.single m₁ a₁) (Pi.single m₁ b₁) * X *
            (pauliString (Pi.single m₁ a₁) (Pi.single m₁ b₁))ᴴ) *
          (pauliString (Pi.single m₂ a₂) (Pi.single m₂ b₂))ᴴ := by simp only [Matrix.mul_assoc]

/-- Idempotence of a single-qubit completely depolarizing channel: `Φ_m (Φ_m X) = Φ_m X`. -/
private theorem apply_depol_idem (M : ℕ) (m : Fin M)
    (X : Matrix (Fin M → Bool) (Fin M → Bool) ℂ) :
    (singleQubitCompleteDepolarizing M m).apply
      ((singleQubitCompleteDepolarizing M m).apply X) =
    (singleQubitCompleteDepolarizing M m).apply X := by
  have hpauli_conj : ∀ (a₁ b₁ a₂ b₂ : Bool),
      pauliString (Pi.single m a₁) (Pi.single m b₁) *
        (pauliString (Pi.single m a₂) (Pi.single m b₂) * X *
          (pauliString (Pi.single m a₂) (Pi.single m b₂))ᴴ) *
        (pauliString (Pi.single m a₁) (Pi.single m b₁))ᴴ =
      pauliString (Pi.single m (a₁ + a₂)) (Pi.single m (b₁ + b₂)) * X *
        (pauliString (Pi.single m (a₁ + a₂)) (Pi.single m (b₁ + b₂)))ᴴ := by
    intro a₁ b₁ a₂ b₂
    let s : ℝ := Cslib.BitString.signVal ((Pi.single m a₂ : Fin M → Bool) ⬝ᵥ Pi.single m b₁)
    have hmul : pauliString (Pi.single m a₁) (Pi.single m b₁) *
          pauliString (Pi.single m a₂) (Pi.single m b₂) =
        (s : ℂ) • pauliString (Pi.single m (a₁ + a₂)) (Pi.single m (b₁ + b₂)) := by
      unfold pauliString
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (pauliZPow _), pauliZPow_mul_pauliXPow,
        Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, pauliXPow_mul,
        Matrix.mul_assoc, pauliZPow_mul, Pi.single_add, Pi.single_add]
    have hs2 : (s : ℂ) * star (s : ℂ) = 1 := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      dsimp only [s]
      cases ((Pi.single m a₂ : Fin M → Bool) ⬝ᵥ Pi.single m b₁) <;>
        simp [Cslib.BitString.signVal]
    calc
      pauliString (Pi.single m a₁) (Pi.single m b₁) *
          (pauliString (Pi.single m a₂) (Pi.single m b₂) * X *
            (pauliString (Pi.single m a₂) (Pi.single m b₂))ᴴ) *
          (pauliString (Pi.single m a₁) (Pi.single m b₁))ᴴ
        = (pauliString (Pi.single m a₁) (Pi.single m b₁) *
            pauliString (Pi.single m a₂) (Pi.single m b₂)) * X *
          (pauliString (Pi.single m a₁) (Pi.single m b₁) *
            pauliString (Pi.single m a₂) (Pi.single m b₂))ᴴ := by
          rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = ((s : ℂ) * star (s : ℂ)) • (pauliString (Pi.single m (a₁ + a₂))
            (Pi.single m (b₁ + b₂)) * X *
            (pauliString (Pi.single m (a₁ + a₂)) (Pi.single m (b₁ + b₂)))ᴴ) := by
          rw [hmul, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
            smul_smul, mul_comm]
      _ = pauliString (Pi.single m (a₁ + a₂)) (Pi.single m (b₁ + b₂)) * X *
            (pauliString (Pi.single m (a₁ + a₂)) (Pi.single m (b₁ + b₂)))ᴴ := by
          rw [hs2, one_smul]
  conv_lhs =>
    arg 2
    rw [apply_singleQubitCompleteDepolarizing_eq_sum' M m]
  rw [QuantumChannel.apply_smul, QuantumChannel.apply_sum]
  simp_rw [QuantumChannel.apply_sum, apply_singleQubitCompleteDepolarizing_eq_sum' M m,
    ← Finset.smul_sum]
  rw [smul_smul]
  have hinner : ∀ a₂ b₂ : Bool,
      (∑ a₁ : Bool, ∑ b₁ : Bool,
        pauliString (Pi.single m a₁) (Pi.single m b₁) *
          (pauliString (Pi.single m a₂) (Pi.single m b₂) * X *
            (pauliString (Pi.single m a₂) (Pi.single m b₂))ᴴ) *
          (pauliString (Pi.single m a₁) (Pi.single m b₁))ᴴ) =
      ∑ a : Bool, ∑ b : Bool,
        pauliString (Pi.single m a) (Pi.single m b) * X *
          (pauliString (Pi.single m a) (Pi.single m b))ᴴ := by
    intro a₂ b₂
    simp_rw [hpauli_conj]
    have ht1 : (true : Bool) + true = false := rfl
    have ht2 : (true : Bool) + false = true := rfl
    have ht3 : (false : Bool) + true = true := rfl
    have ht4 : (false : Bool) + false = false := rfl
    cases a₂ <;> cases b₂ <;> simp only [Fintype.sum_bool, ht1, ht2, ht3, ht4] <;> abel
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, Finset.sum_const, Finset.card_univ,
    Fintype.card_bool, ← Nat.cast_smul_eq_nsmul ℂ 2, ← Nat.cast_smul_eq_nsmul ℂ 2,
    smul_smul, smul_smul]
  congr 1
  norm_num

/-- Smooth depolarizing flow on the first `k ≤ M` qubits:
`depolPrefixFlow M k hk t ρ = ∏_{j < k} (e^{-t} I + (1 - e^{-t}) Φ_j)(ρ)`. -/
private def depolPrefixFlow (M : ℕ) : (k : ℕ) → k ≤ M → ℝ →
    Matrix (Fin M → Bool) (Fin M → Bool) ℂ → Matrix (Fin M → Bool) (Fin M → Bool) ℂ
  | 0, _, _, ρ => ρ
  | k + 1, hk, t, ρ =>
    let A := depolPrefixFlow M k (Nat.le_of_succ_le hk) t ρ
    ((Real.exp (-t) : ℂ) • A) +
      (((1 - Real.exp (-t) : ℝ) : ℂ) • (singleQubitCompleteDepolarizing M ⟨k, hk⟩).apply A)

private theorem depolPrefixFlow_eq_compChain (M : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ M) (t : ℝ) (ht : 0 ≤ t) (ρ : Matrix (Fin M → Bool) (Fin M → Bool) ℂ),
      depolPrefixFlow M k hk t ρ =
        (QuantumChannel.compChain fun j : Fin k =>
          singleQubitDepolarizing M ⟨j.1, lt_of_lt_of_le j.2 hk⟩
            (1 - Real.exp (-t)) (by linarith [Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0)])
            (by linarith [Real.exp_pos (-t)])).apply ρ
  | 0, _, _, _, ρ => by simp [depolPrefixFlow]
  | k + 1, hk, t, ht, ρ => by
    simp only [depolPrefixFlow]
    rw [QuantumChannel.apply_compChain_succ]
    simp only [Fin.val_last, Fin.val_castSucc]
    rw [← depolPrefixFlow_eq_compChain M k (Nat.le_of_succ_le hk) t ht ρ,
      apply_singleQubitDepolarizing]
    have h1 : (1 - (1 - Real.exp (-t)) : ℝ) = Real.exp (-t) := by ring
    rw [h1]

private theorem depolPrefixFlow_comm (M : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ M) (t : ℝ) (m : Fin M), k ≤ m.1 →
      ∀ (ρ : Matrix (Fin M → Bool) (Fin M → Bool) ℂ),
        (singleQubitCompleteDepolarizing M m).apply (depolPrefixFlow M k hk t ρ) =
          depolPrefixFlow M k hk t ((singleQubitCompleteDepolarizing M m).apply ρ)
  | 0, _, _, _, _, _ => rfl
  | k + 1, hk, t, m, hkm, ρ => by
    have hne : m ≠ ⟨k, hk⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    simp only [depolPrefixFlow, QuantumChannel.apply_add, QuantumChannel.apply_smul]
    rw [depolPrefixFlow_comm M k (Nat.le_of_succ_le hk) t m (by omega) ρ,
      apply_depol_comm M hne,
      depolPrefixFlow_comm M k (Nat.le_of_succ_le hk) t m (by omega) ρ]

private theorem depolPrefixFlow_hasDerivAt (M : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ M) (t : ℝ)
      (ρ : Matrix (Fin M → Bool) (Fin M → Bool) ℂ) (x y : Fin M → Bool),
      HasDerivAt (fun s => depolPrefixFlow M k hk s ρ x y)
        ((∑ j : Fin k,
          ((singleQubitCompleteDepolarizing M ⟨j.1, lt_of_lt_of_le j.2 hk⟩).apply
            (depolPrefixFlow M k hk t ρ) - depolPrefixFlow M k hk t ρ)) x y) t
  | 0, _, t, ρ, x, y => by simpa [depolPrefixFlow] using hasDerivAt_const t (ρ x y)
  | k + 1, hk, t, ρ, x, y => by
    have hk' : k ≤ M := Nat.le_of_succ_le hk
    let m : Fin M := ⟨k, hk⟩
    let Φ := singleQubitCompleteDepolarizing M m
    let A : ℝ → Matrix (Fin M → Bool) (Fin M → Bool) ℂ := fun s => depolPrefixFlow M k hk' s ρ
    let A' : Matrix (Fin M → Bool) (Fin M → Bool) ℂ :=
      ∑ j : Fin k, ((singleQubitCompleteDepolarizing M ⟨j.1, lt_of_lt_of_le j.2 hk'⟩).apply (A t) -
        A t)
    have hA_d : ∀ u v, HasDerivAt (fun s => A s u v) (A' u v) t := fun u v =>
      depolPrefixFlow_hasDerivAt M k hk' t ρ u v
    -- Derivative of `Φ (A s)` entry `(x, y)` is `(Φ A') x y`
    have hΦA_d : HasDerivAt (fun s => Φ.apply (A s) x y) (Φ.apply A' x y) t := by
      have hentry : ∀ X : Matrix (Fin M → Bool) (Fin M → Bool) ℂ,
          Φ.apply X x y = ∑ r : Fin Φ.numKraus, ∑ u, ∑ v,
            (Φ.kraus r x u * star (Φ.kraus r y v)) * X u v := fun X => by
        simp only [QuantumChannel.apply_eq_sum, Matrix.sum_apply, Matrix.mul_apply,
          Matrix.conjTranspose_apply]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
      simp_rw [hentry]
      exact HasDerivAt.fun_sum fun r _ => HasDerivAt.fun_sum fun u _ =>
        HasDerivAt.fun_sum fun v _ => (hA_d u v).const_mul _
    -- Derivative of `s ↦ (Real.exp (-s) : ℂ)` is `-(Real.exp (-t) : ℂ)`
    have hc_d : HasDerivAt (fun s : ℝ => (Real.exp (-s) : ℂ)) (-(Real.exp (-t) : ℂ)) t := by
      have hr : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_neg t).exp
      simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_neg] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hr
    have h1mc_d :
        HasDerivAt (fun s : ℝ => ((1 - Real.exp (-s) : ℝ) : ℂ)) (Real.exp (-t) : ℂ) t := by
      have hr : HasDerivAt (fun s : ℝ => 1 - Real.exp (-s)) (Real.exp (-t)) t := by
        have h1 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
          simpa using (hasDerivAt_neg t).exp
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub h1
      simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hr
    have htot := (hc_d.fun_mul (hA_d x y)).fun_add (h1mc_d.fun_mul hΦA_d)
    -- Match derivative value with `∑ j : Fin (k + 1), (Φ_j (F t) - F t)`
    have hval : (-(Real.exp (-t) : ℂ) * A t x y + (Real.exp (-t) : ℂ) * A' x y) +
        ((Real.exp (-t) : ℂ) * Φ.apply (A t) x y +
          ((1 - Real.exp (-t) : ℝ) : ℂ) * Φ.apply A' x y) =
        (∑ j : Fin (k + 1),
          ((singleQubitCompleteDepolarizing M ⟨j.1, lt_of_lt_of_le j.2 hk⟩).apply
            (depolPrefixFlow M (k + 1) hk t ρ) - depolPrefixFlow M (k + 1) hk t ρ)) x y := by
      set F := depolPrefixFlow M (k + 1) hk t ρ
      have hF_def : F = ((Real.exp (-t) : ℂ) • A t) +
          (((1 - Real.exp (-t) : ℝ) : ℂ) • Φ.apply (A t)) := rfl
      have hΦF : Φ.apply F - F = (Real.exp (-t) : ℂ) • (Φ.apply (A t) - A t) := by
        rw [hF_def, QuantumChannel.apply_add, QuantumChannel.apply_smul, QuantumChannel.apply_smul,
          apply_depol_idem M m]
        ext u v; simp; ring
      have hother : ∀ j : Fin k,
          (singleQubitCompleteDepolarizing M ⟨j.1, lt_of_lt_of_le j.2 hk'⟩).apply F - F =
            (Real.exp (-t) : ℂ) •
              ((singleQubitCompleteDepolarizing M
                ⟨j.1, lt_of_lt_of_le j.2 hk'⟩).apply (A t) - A t) +
            ((1 - Real.exp (-t) : ℝ) : ℂ) •
              Φ.apply ((singleQubitCompleteDepolarizing M
                ⟨j.1, lt_of_lt_of_le j.2 hk'⟩).apply (A t) - A t) := by
        intro j
        have hne : (⟨j.1, lt_of_lt_of_le j.2 hk'⟩ : Fin M) ≠ m := fun h => by
          have := congrArg Fin.val h; dsimp [m] at this; omega
        rw [hF_def, QuantumChannel.apply_add, QuantumChannel.apply_smul, QuantumChannel.apply_smul,
          apply_depol_comm M hne, QuantumChannel.apply_sub]
        ext u v; simp; ring
      have hsum_split : (∑ j : Fin (k + 1),
          ((singleQubitCompleteDepolarizing M ⟨j.1, lt_of_lt_of_le j.2 hk⟩).apply F - F)) =
          ((Real.exp (-t) : ℂ) • (Φ.apply (A t) - A t)) +
            ((Real.exp (-t) : ℂ) • A' + ((1 - Real.exp (-t) : ℝ) : ℂ) • Φ.apply A') := by
        rw [Fin.sum_univ_castSucc]
        have hlast : (singleQubitCompleteDepolarizing M ⟨(Fin.last k).1,
            lt_of_lt_of_le (Fin.last k).2 hk⟩).apply F - F = Φ.apply F - F := rfl
        rw [hlast, hΦF]
        have hrest : (∑ j : Fin k,
            ((singleQubitCompleteDepolarizing M ⟨j.castSucc.1,
              lt_of_lt_of_le j.castSucc.2 hk⟩).apply F - F)) =
            (Real.exp (-t) : ℂ) • A' + ((1 - Real.exp (-t) : ℝ) : ℂ) • Φ.apply A' := by
          have h1 : ∀ j : Fin k,
              (singleQubitCompleteDepolarizing M ⟨j.castSucc.1,
                lt_of_lt_of_le j.castSucc.2 hk⟩).apply F - F =
              (Real.exp (-t) : ℂ) •
                ((singleQubitCompleteDepolarizing M
                  ⟨j.1, lt_of_lt_of_le j.2 hk'⟩).apply (A t) - A t) +
              ((1 - Real.exp (-t) : ℝ) : ℂ) •
                Φ.apply ((singleQubitCompleteDepolarizing M
                  ⟨j.1, lt_of_lt_of_le j.2 hk'⟩).apply (A t) - A t) := fun j => hother j
          simp_rw [h1, Finset.sum_add_distrib, ← Finset.smul_sum, ← QuantumChannel.apply_sum]
          rfl
        rw [hrest, add_comm]
      rw [hsum_split]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      ring
    rwa [hval] at htot

/-- **Uniform `M`-qubit local depolarizing relative-entropy contraction (Appendix D, eq. (793))**,
in nats: `S_nats(𝒟_γ^{⊗ M}(ρ) ‖ I/2^M) ≤ (1 - γ)^2 S_nats(ρ ‖ I/2^M)`. -/
theorem relativeEntropyReal_uniformLocalDepolarizing_le (M : ℕ) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {ρ : Matrix (Fin M → Bool) (Fin M → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    relativeEntropyReal ((uniformLocalDepolarizing M γ hγ0 hγ1).apply ρ)
        (maximallyMixed (Fin M → Bool)) ≤
      (1 - γ) ^ 2 * relativeEntropyReal ρ (maximallyMixed (Fin M → Bool)) := by
  by_cases hγ_eq1 : γ = 1
  · subst hγ_eq1
    have hmax : (uniformLocalDepolarizing M 1 hγ0 hγ1).apply ρ = maximallyMixed (Fin M → Bool) := by
      have hge := posSemidef_sub_minEig_uniformLocalDepolarizing M 1 hγ0 hγ1 hρ
      -- `((1 / 2) ^ M : ℂ) • 1 = maximallyMixed (Fin M → Bool)` and both have trace 1!
      have h1 : (((1 / 2 : ℝ) ^ M : ℝ) : ℂ) • (1 : Matrix (Fin M → Bool) (Fin M → Bool) ℂ) =
          maximallyMixed (Fin M → Bool) := by
        rw [maximallyMixed_eq_smul_one]
        congr 1
        simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
          Nat.cast_ofNat, one_div, inv_pow, Complex.ofReal_inv, Complex.ofReal_pow,
          Complex.ofReal_ofNat]
      rw [h1] at hge
      have htr0 : ((uniformLocalDepolarizing M 1 hγ0 hγ1).apply ρ -
          maximallyMixed (Fin M → Bool)).trace = 0 := by
        rw [trace_sub,
          ((uniformLocalDepolarizing M 1 hγ0 hγ1).apply_isDensityMatrix hρ).trace_eq_one,
          (isDensityMatrix_maximallyMixed (Fin M → Bool)).trace_eq_one, sub_self]
      have hzero : (uniformLocalDepolarizing M 1 hγ0 hγ1).apply ρ -
          maximallyMixed (Fin M → Bool) = 0 := by
        have hH := hge.isHermitian
        have hsum0 : ∑ i, hH.eigenvalues i = 0 := by
          let U : Matrix (Fin M → Bool) (Fin M → Bool) ℂ := (hH.eigenvectorUnitary : Matrix _ _ ℂ)
          have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
          have hspec : (uniformLocalDepolarizing M 1 hγ0 hγ1).apply ρ -
              maximallyMixed (Fin M → Bool) =
              U * diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := by
            simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def,
              Matrix.star_eq_conjTranspose] using hH.spectral_theorem
          have htr : ((uniformLocalDepolarizing M 1 hγ0 hγ1).apply ρ -
              maximallyMixed (Fin M → Bool)).trace = ∑ i, (hH.eigenvalues i : ℂ) := by
            conv_lhs => rw [hspec]
            rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul, trace_diagonal]
          rw [htr0] at htr
          have := congrArg Complex.re htr.symm
          simpa using this
        have heig0 : ∀ i, hH.eigenvalues i = 0 := fun i =>
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hge.eigenvalues_nonneg j).mp hsum0 i
            (Finset.mem_univ i)
        have hspec : (uniformLocalDepolarizing M 1 hγ0 hγ1).apply ρ -
            maximallyMixed (Fin M → Bool) =
            (hH.eigenvectorUnitary : Matrix _ _ ℂ) * diagonal (fun i => (hH.eigenvalues i : ℂ)) *
              (hH.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ := by
          simpa [Unitary.conjStarAlgAut_apply, Function.comp_def,
            Matrix.star_eq_conjTranspose] using hH.spectral_theorem
        rw [hspec]
        simp [heig0]
      exact sub_eq_zero.mp hzero
    rw [hmax, relativeEntropyReal_maximallyMixed (isDensityMatrix_maximallyMixed (Fin M → Bool)),
      sub_self, zero_pow two_ne_zero, zero_mul]
    -- `S_nats(I/2^M ‖ I/2^M) = 0`
    have hvn : (maximallyMixed (Fin M → Bool)).vonNeumannEntropy =
        Real.log (Fintype.card (Fin M → Bool)) := by
      rw [maximallyMixed_eq_smul_one]
      have h1 : (((Fintype.card (Fin M → Bool) : ℂ)⁻¹) •
          (1 : Matrix (Fin M → Bool) (Fin M → Bool) ℂ)) =
          diagonal (fun _ => (((Fintype.card (Fin M → Bool) : ℝ)⁻¹ : ℝ) : ℂ)) := by
        ext i j; by_cases h : i = j <;> simp [h]
      rw [Matrix.vonNeumannEntropy_def, h1, cfc_diagonal_real', trace_diagonal,
        RCLike.re_to_complex, Complex.re_sum]
      have hre : ∑ _ : Fin M → Bool,
          ((Real.negMulLog ((Fintype.card (Fin M → Bool) : ℝ)⁻¹) : ℝ) : ℂ).re =
          (Fintype.card (Fin M → Bool) : ℝ) *
            Real.negMulLog ((Fintype.card (Fin M → Bool) : ℝ)⁻¹) := by
        simp
      rw [hre, Real.negMulLog, Real.log_inv]
      have hpos : (0 : ℝ) < Fintype.card (Fin M → Bool) := by positivity
      field_simp [ne_of_gt hpos]
    linarith
  have hγ_lt1 : γ < 1 := lt_of_le_of_ne hγ1 hγ_eq1
  by_cases hγ_eq0 : γ = 0
  · subst hγ_eq0
    have h0 : (uniformLocalDepolarizing M 0 hγ0 hγ1).apply ρ = ρ := by
      have h := depolPrefixFlow_eq_compChain M M le_rfl 0 le_rfl ρ
      have heq0 : depolPrefixFlow M M le_rfl 0 ρ = ρ := by
        have hgen : ∀ k (hk : k ≤ M), depolPrefixFlow M k hk 0 ρ = ρ := by
          intro k hk
          induction k with
          | zero => rfl
          | succ k ih =>
            simp [depolPrefixFlow, ih (Nat.le_of_succ_le hk)]
        exact hgen M le_rfl
      rw [heq0] at h
      have hchan : uniformLocalDepolarizing M 0 hγ0 hγ1 =
          QuantumChannel.compChain (fun j : Fin M =>
            singleQubitDepolarizing M ⟨j.1, lt_of_lt_of_le j.2 le_rfl⟩
              (1 - Real.exp (-0)) (by simp) (by simp)) := by
        rw [uniformLocalDepolarizing_eq_localDepolarizing, localDepolarizing_eq_compChain]
        congr 1; funext j; simp
      rw [hchan, ← h]
    rw [h0]; norm_num
  have hγ_pos : 0 < γ := lt_of_le_of_ne hγ0 (Ne.symm hγ_eq0)
  set T : ℝ := -Real.log (1 - γ)
  have hT_pos : 0 < T := by
    have hlog : Real.log (1 - γ) < 0 := Real.log_neg (by linarith) (by linarith)
    linarith
  have hexpT : Real.exp (-T) = 1 - γ := by
    simp only [T, neg_neg, Real.exp_log (by linarith : (0 : ℝ) < 1 - γ)]
  let flow : ℝ → Matrix (Fin M → Bool) (Fin M → Bool) ℂ := fun t => depolPrefixFlow M M le_rfl t ρ
  have hflow_eq : ∀ (t : ℝ) (ht : 0 ≤ t),
      flow t = (uniformLocalDepolarizing M (1 - Real.exp (-t))
        (by linarith [Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0)])
        (by linarith [Real.exp_pos (-t)])).apply ρ := fun t ht =>
    depolPrefixFlow_eq_compChain M M le_rfl t ht ρ
  have hflow_dm : ∀ t : ℝ, 0 ≤ t → IsDensityMatrix (flow t) := fun t ht => by
    rw [hflow_eq t ht]
    exact (uniformLocalDepolarizing M _ _ _).apply_isDensityMatrix hρ
  have hflow_pos : ∀ t ∈ Set.Ioo (0 : ℝ) T, (flow t).PosDef := fun t ht => by
    rw [hflow_eq t (le_of_lt ht.1)]
    have hγt_pos : 0 < 1 - Real.exp (-t) := by
      have : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith [ht.1])
      linarith
    exact posDef_of_minEig_lower (pow_pos (by linarith) M)
      (posSemidef_sub_minEig_uniformLocalDepolarizing M _ _ _ hρ)
  -- Grönwall function `F(t) = e^{2t} * (-S(flow t) + M ln 2)` is antitone on `[0, T]`
  let F : ℝ → ℝ := fun t =>
    Real.exp (2 * t) * (-(flow t).vonNeumannEntropy + (M : ℝ) * Real.log 2)
  have hF_cont : ContinuousOn F (Set.Icc 0 T) := by
    have hflow_cont : Continuous flow := by
      have hgen : ∀ k (hk : k ≤ M), Continuous (fun t => depolPrefixFlow M k hk t ρ) := by
        intro k hk
        induction k with
        | zero => exact continuous_const
        | succ k ih =>
          have h1 := ih (Nat.le_of_succ_le hk)
          have hc1 : Continuous (fun t : ℝ => (Real.exp (-t) : ℂ)) :=
            Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)
          have hc2 : Continuous (fun t : ℝ => ((1 - Real.exp (-t) : ℝ) : ℂ)) :=
            Complex.continuous_ofReal.comp
              (continuous_const.sub (Real.continuous_exp.comp continuous_neg))
          have hΦ_cont : Continuous (singleQubitCompleteDepolarizing M ⟨k, hk⟩).apply := by
            simp only [funext (singleQubitCompleteDepolarizing M ⟨k, hk⟩).apply_eq_sum]
            fun_prop
          exact (hc1.smul h1).add (hc2.smul (hΦ_cont.comp h1))
      exact hgen M le_rfl
    have hvn_cont : ContinuousOn (fun t => -(flow t).vonNeumannEntropy) (Set.Icc 0 T) := by
      have hmaps : Set.MapsTo flow (Set.Icc 0 T) {A | A.IsHermitian} := fun t ht =>
        (hflow_dm t ht.1).posSemidef.isHermitian
      exact (Matrix.continuousOn_vonNeumannEntropy.comp hflow_cont.continuousOn hmaps).neg
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (hvn_cont.add continuousOn_const)
  have hF_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) T,
      ∃ dF : ℝ, HasDerivAt F dF t ∧ dF ≤ 0 := by
    intro t ht
    let H' : Matrix (Fin M → Bool) (Fin M → Bool) ℂ :=
      ∑ m : Fin M, ((singleQubitCompleteDepolarizing M m).apply (flow t) - flow t)
    have hH'_d : ∀ x y, HasDerivAt (fun s => flow s x y) (H' x y) t := fun x y =>
      depolPrefixFlow_hasDerivAt M M le_rfl t ρ x y
    have hH'_tr : H'.trace = 0 := by
      simp only [H', trace_sum, trace_sub]
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [(singleQubitCompleteDepolarizing M m).trace_apply, sub_self]
    have hvn_d := hasDerivAt_neg_vonNeumannEntropy ht hflow_pos hH'_d
    rw [hH'_tr, Complex.zero_re, add_zero] at hvn_d
    have hS_d : HasDerivAt (fun s => -(flow s).vonNeumannEntropy + (M : ℝ) * Real.log 2)
        ((H' * cfc Real.log (flow t)).trace.re) t := by
      simpa using hvn_d.add_const ((M : ℝ) * Real.log 2)
    have hexp_d : HasDerivAt (fun s : ℝ => Real.exp (2 * s)) (2 * Real.exp (2 * t)) t := by
      have hlin : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      simpa [mul_comm] using hlin.exp
    have hprod := hexp_d.fun_mul hS_d
    refine ⟨_, hprod, ?_⟩
    -- Prove `(H' * log (flow t)).trace.re ≤ -2 * (-S(flow t) + M ln 2)` via SV + LSI-2
    have hdm := hflow_dm t (le_of_lt ht.1)
    have hpos := hflow_pos t ht
    have hSV_sum : 4 * ∑ m : Fin M, dirichletForm M m (CFC.sqrt (flow t)) ≤
        -(H' * cfc Real.log (flow t)).trace.re := by
      rw [Finset.mul_sum]
      have hneg : -(H' * cfc Real.log (flow t)).trace.re =
          ∑ m : Fin M,
            ((flow t - (singleQubitCompleteDepolarizing M m).apply (flow t)) *
              cfc Real.log (flow t)).trace.re := by
        simp only [H', Matrix.sum_mul, trace_sum, Complex.re_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        have h1 : -(((singleQubitCompleteDepolarizing M m).apply (flow t) - flow t) *
            cfc Real.log (flow t)) =
            (flow t - (singleQubitCompleteDepolarizing M m).apply (flow t)) *
              cfc Real.log (flow t) := by
          simp only [Matrix.sub_mul]; abel
        rw [← Complex.neg_re, ← trace_neg, h1]
      rw [hneg]
      exact Finset.sum_le_sum fun m _ => stroock_varopoulos_singleQubit M m hpos
    have hLSI := quantum_lsi2 M (CFC.sqrt (flow t))
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _))
    have hsq : CFC.sqrt (flow t) * CFC.sqrt (flow t) = flow t :=
      CFC.sqrt_mul_sqrt_self _ hdm.posSemidef.nonneg
    have htr1 : (flow t).trace.re = 1 := by rw [hdm.trace_eq_one, Complex.one_re]
    rw [phiEnt_of_trace_sq_eq_one (by rw [hsq, htr1]), hsq, htr1, mul_one] at hLSI
    have hle0 : 2 * (-(flow t).vonNeumannEntropy + (M : ℝ) * Real.log 2) +
        (H' * cfc Real.log (flow t)).trace.re ≤ 0 := by linarith
    have hexp_pos : 0 < Real.exp (2 * t) := Real.exp_pos _
    have hfac : 2 * Real.exp (2 * t) * (-(flow t).vonNeumannEntropy + (M : ℝ) * Real.log 2) +
        Real.exp (2 * t) * (H' * cfc Real.log (flow t)).trace.re =
        Real.exp (2 * t) *
          (2 * (-(flow t).vonNeumannEntropy + (M : ℝ) * Real.log 2) +
            (H' * cfc Real.log (flow t)).trace.re) := by ring
    rw [hfac]
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hexp_pos) hle0
  have hF_anti : AntitoneOn F (Set.Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hF_cont
      (fun t ht => by
        rw [interior_Icc] at ht
        obtain ⟨_, hd, _⟩ := hF_deriv t ht
        exact hd.differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        obtain ⟨dF, hd, hd0⟩ := hF_deriv t ht
        rwa [hd.deriv])
  have hFT0 : F T ≤ F 0 :=
    hF_anti (Set.left_mem_Icc.mpr (le_of_lt hT_pos)) (Set.right_mem_Icc.mpr (le_of_lt hT_pos))
      (le_of_lt hT_pos)
  have hflow0 : flow 0 = ρ := by
    have hgen : ∀ k (hk : k ≤ M), depolPrefixFlow M k hk 0 ρ = ρ := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih => simp [depolPrefixFlow, ih (Nat.le_of_succ_le hk)]
    exact hgen M le_rfl
  have hflowT : flow T = (uniformLocalDepolarizing M γ hγ0 hγ1).apply ρ := by
    rw [hflow_eq T (le_of_lt hT_pos)]
    have h1 : (1 - Real.exp (-T) : ℝ) = γ := by rw [hexpT]; ring
    congr 1; rw [uniformLocalDepolarizing_eq_localDepolarizing, localDepolarizing_eq_compChain]
    congr 1; funext j; simp [h1]
  have hlog_card : Real.log (Fintype.card (Fin M → Bool)) = (M : ℝ) * Real.log 2 := by
    simp [Fintype.card_bool, Fintype.card_fin, Real.log_pow]
  have hrel0 : relativeEntropyReal ρ (maximallyMixed (Fin M → Bool)) =
      -ρ.vonNeumannEntropy + (M : ℝ) * Real.log 2 := by
    rw [relativeEntropyReal_maximallyMixed hρ, hlog_card]; ring
  have hrelT : relativeEntropyReal ((uniformLocalDepolarizing M γ hγ0 hγ1).apply ρ)
        (maximallyMixed (Fin M → Bool)) =
      -((uniformLocalDepolarizing M γ hγ0 hγ1).apply ρ).vonNeumannEntropy +
        (M : ℝ) * Real.log 2 := by
    rw [relativeEntropyReal_maximallyMixed
      ((uniformLocalDepolarizing M γ hγ0 hγ1).apply_isDensityMatrix hρ), hlog_card]; ring
  dsimp only [F] at hFT0
  rw [hflow0, hflowT, mul_zero, Real.exp_zero, one_mul, ← hrel0, ← hrelT] at hFT0
  have hexp_inv : Real.exp (-2 * T) = (1 - γ) ^ 2 := by
    have : -2 * T = (-T) + (-T) := by ring
    rw [this, Real.exp_add, hexpT, sq]
  have hmul := mul_le_mul_of_nonneg_left hFT0 (le_of_lt (Real.exp_pos (-2 * T)))
  have hcancel : Real.exp (-2 * T) * (Real.exp (2 * T) *
      relativeEntropyReal ((uniformLocalDepolarizing M γ hγ0 hγ1).apply ρ)
        (maximallyMixed (Fin M → Bool))) =
      relativeEntropyReal ((uniformLocalDepolarizing M γ hγ0 hγ1).apply ρ)
        (maximallyMixed (Fin M → Bool)) := by
    rw [← mul_assoc, ← Real.exp_add]
    have : -2 * T + 2 * T = 0 := by ring
    rw [this, Real.exp_zero, one_mul]
  rw [hcancel, hexp_inv] at hmul
  exact hmul

/-- **Appendix D eq. (793)** (uniform `M`-qubit local depolarizing contraction, in bits):
`S_bits(𝒟_γ^{⊗ M}(ρ) ‖ I/2^M) ≤ (1 - γ)^2 S_bits(ρ ‖ I/2^M)`. -/
theorem relativeEntropyBitsReal_uniformLocalDepolarizing_le (M : ℕ) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {ρ : Matrix (Fin M → Bool) (Fin M → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    relativeEntropyBitsReal ((uniformLocalDepolarizing M γ hγ0 hγ1).apply ρ)
        (maximallyMixed (Fin M → Bool)) ≤
      (1 - γ) ^ 2 * relativeEntropyBitsReal ρ (maximallyMixed (Fin M → Bool)) := by
  rw [relativeEntropyBitsReal_eq_div_log_two, relativeEntropyBitsReal_eq_div_log_two]
  have h := relativeEntropyReal_uniformLocalDepolarizing_le M hγ0 hγ1 hρ
  have hdiv := div_le_div_of_nonneg_right h (le_of_lt log_two_pos)
  rwa [mul_div_assoc] at hdiv

/-- **Appendix D eq. (793)** (heterogeneous `M`-qubit local depolarizing contraction, in bits):
if `0 ≤ γ ≤ γ_m ≤ 1` for every qubit `m`, then
`S_bits(⨂_m 𝒟_{γ_m}(ρ) ‖ I/2^M) ≤ (1 - γ)^2 S_bits(ρ ‖ I/2^M)`. -/
theorem relativeEntropyBitsReal_localDepolarizing_le (M : ℕ) {γ : ℝ} {γvec : Fin M → ℝ}
    (hγ0 : 0 ≤ γ) (hγ_le : ∀ m, γ ≤ γvec m) (hγ1 : ∀ m, γvec m ≤ 1)
    {ρ : Matrix (Fin M → Bool) (Fin M → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    relativeEntropyBitsReal
        ((localDepolarizing M γvec (fun m => hγ0.trans (hγ_le m)) hγ1).apply ρ)
        (maximallyMixed (Fin M → Bool)) ≤
      (1 - γ) ^ 2 * relativeEntropyBitsReal ρ (maximallyMixed (Fin M → Bool)) := by
  by_cases hM : M = 0
  · subst hM
    have h0 : relativeEntropyBitsReal ρ (maximallyMixed (Fin 0 → Bool)) = 0 := by
      have hle := relativeEntropyBitsReal_maximallyMixed_qubits_le hρ
      have hge : 0 ≤ relativeEntropyBitsReal ρ (maximallyMixed (Fin 0 → Bool)) :=
        div_nonneg (relativeEntropyReal_nonneg hρ (isDensityMatrix_maximallyMixed (Fin 0 → Bool))
          (supportLE_of_posDef (posDef_maximallyMixed (Fin 0 → Bool)))) (le_of_lt log_two_pos)
      simp only [Nat.cast_zero] at hle
      linarith
    have hloc0 : localDepolarizing 0 γvec (fun m => hγ0.trans (hγ_le m)) hγ1 =
        QuantumChannel.id := by
      rw [localDepolarizing_eq_compChain]; exact QuantumChannel.compChain_zero _
    rw [hloc0, QuantumChannel.apply_id, h0, mul_zero]
  have hγ_le1 : γ ≤ 1 :=
    (hγ_le ⟨0, Nat.pos_of_ne_zero hM⟩).trans (hγ1 ⟨0, Nat.pos_of_ne_zero hM⟩)
  by_cases hγ_eq1 : γ = 1
  · subst hγ_eq1
    have hvec1 : γvec = fun _ => (1 : ℝ) := funext fun m => le_antisymm (hγ1 m) (hγ_le m)
    have heq : (localDepolarizing M γvec (fun m => hγ0.trans (hγ_le m)) hγ1).apply ρ =
        (uniformLocalDepolarizing M 1 hγ0 hγ_le1).apply ρ := by
      subst hvec1; rfl
    rw [heq]
    exact relativeEntropyBitsReal_uniformLocalDepolarizing_le M hγ0 hγ_le1 hρ
  have hγ_lt1 : γ < 1 := lt_of_le_of_ne hγ_le1 hγ_eq1
  -- Factor `localDepolarizing M γvec = localDepolarizing M β ∘ uniformLocalDepolarizing M γ`
  let β : Fin M → ℝ := fun m => (γvec m - γ) / (1 - γ)
  have hβ0 : ∀ m, 0 ≤ β m := fun m => div_nonneg (by linarith [hγ_le m]) (by linarith)
  have hβ1 : ∀ m, β m ≤ 1 := fun m => (div_le_one (by linarith)).mpr (by linarith [hγ1 m])
  have hcomp_single : ∀ (m : Fin M) (X : Matrix (Fin M → Bool) (Fin M → Bool) ℂ),
      (singleQubitDepolarizing M m (β m) (hβ0 m) (hβ1 m)).apply
        ((singleQubitDepolarizing M m γ hγ0 hγ_le1).apply X) =
      (singleQubitDepolarizing M m (γvec m) (hγ0.trans (hγ_le m)) (hγ1 m)).apply X := by
    intro m X
    rw [apply_singleQubitDepolarizing, apply_singleQubitDepolarizing,
      apply_singleQubitDepolarizing, QuantumChannel.apply_add, QuantumChannel.apply_smul,
      QuantumChannel.apply_smul, apply_depol_idem M m, smul_add, smul_add, smul_smul, smul_smul,
      smul_smul, smul_smul]
    have hc1 : ((1 - β m : ℝ) : ℂ) * ((1 - γ : ℝ) : ℂ) = ((1 - γvec m : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]; congr 1; dsimp only [β]; field_simp [ne_of_gt (sub_pos.mpr hγ_lt1)]
      ring
    have hc2 : ((1 - β m : ℝ) : ℂ) * (γ : ℂ) + (β m : ℂ) * ((1 - γ : ℝ) : ℂ) +
        (β m : ℂ) * (γ : ℂ) = (γvec m : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        ← Complex.ofReal_add, ← Complex.ofReal_add]
      congr 1; dsimp only [β]; field_simp [ne_of_gt (sub_pos.mpr hγ_lt1)]; ring
    rw [hc1, ← hc2]
    ext i j; simp; ring
  have hcomm_single : ∀ (m₁ m₂ : Fin M) (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
      (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (X : Matrix (Fin M → Bool) (Fin M → Bool) ℂ),
      m₁ ≠ m₂ →
      (singleQubitDepolarizing M m₁ p hp0 hp1).apply
        ((singleQubitDepolarizing M m₂ q hq0 hq1).apply X) =
      (singleQubitDepolarizing M m₂ q hq0 hq1).apply
        ((singleQubitDepolarizing M m₁ p hp0 hp1).apply X) := by
    intro m₁ m₂ p q hp0 hp1 hq0 hq1 X hne
    rw [apply_singleQubitDepolarizing, apply_singleQubitDepolarizing,
      apply_singleQubitDepolarizing, apply_singleQubitDepolarizing,
      QuantumChannel.apply_add, QuantumChannel.apply_smul, QuantumChannel.apply_smul,
      QuantumChannel.apply_add, QuantumChannel.apply_smul, QuantumChannel.apply_smul,
      apply_depol_comm M hne]
    ext i j; simp; ring
  have hfactor : ∀ (k : ℕ) (hk : k ≤ M) (X : Matrix (Fin M → Bool) (Fin M → Bool) ℂ),
      (QuantumChannel.compChain fun j : Fin k =>
        singleQubitDepolarizing M ⟨j.1, lt_of_lt_of_le j.2 hk⟩
          (γvec ⟨j.1, lt_of_lt_of_le j.2 hk⟩)
          (hγ0.trans (hγ_le _)) (hγ1 _)).apply X =
      (QuantumChannel.compChain fun j : Fin k =>
        singleQubitDepolarizing M ⟨j.1, lt_of_lt_of_le j.2 hk⟩
          (β ⟨j.1, lt_of_lt_of_le j.2 hk⟩) (hβ0 _) (hβ1 _)).apply
        ((QuantumChannel.compChain fun j : Fin k =>
          singleQubitDepolarizing M ⟨j.1, lt_of_lt_of_le j.2 hk⟩ γ hγ0 hγ_le1).apply X) := by
    intro k hk
    induction k with
    | zero => intro X; simp
    | succ k ih =>
      intro X
      have hk' : k ≤ M := Nat.le_of_succ_le hk
      have hcomm_chain : ∀ (r : ℕ) (hr : r ≤ k) (Y : Matrix (Fin M → Bool) (Fin M → Bool) ℂ),
          (singleQubitDepolarizing M ⟨k, hk⟩ γ hγ0 hγ_le1).apply
            ((QuantumChannel.compChain fun j : Fin r =>
              singleQubitDepolarizing M ⟨j.1, lt_of_lt_of_le j.2 (hr.trans hk')⟩
                (β ⟨j.1, lt_of_lt_of_le j.2 (hr.trans hk')⟩) (hβ0 _) (hβ1 _)).apply Y) =
          (QuantumChannel.compChain fun j : Fin r =>
            singleQubitDepolarizing M ⟨j.1, lt_of_lt_of_le j.2 (hr.trans hk')⟩
              (β ⟨j.1, lt_of_lt_of_le j.2 (hr.trans hk')⟩) (hβ0 _) (hβ1 _)).apply
            ((singleQubitDepolarizing M ⟨k, hk⟩ γ hγ0 hγ_le1).apply Y) := by
        intro r hr
        induction r with
        | zero => intro Y; simp
        | succ r ihr =>
          intro Y
          rw [QuantumChannel.apply_compChain_succ, QuantumChannel.apply_compChain_succ]
          simp only [Fin.val_last, Fin.val_castSucc]
          have hne :
              (⟨k, hk⟩ : Fin M) ≠ ⟨r, lt_of_lt_of_le (Nat.lt_succ_self r) (hr.trans hk')⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          rw [hcomm_single _ _ _ _ _ _ _ _ _ hne, ihr (Nat.le_of_succ_le hr) Y]
      rw [QuantumChannel.apply_compChain_succ, QuantumChannel.apply_compChain_succ,
        QuantumChannel.apply_compChain_succ]
      simp only [Fin.val_last, Fin.val_castSucc]
      rw [ih hk' X, ← hcomm_chain k le_rfl, ← hcomp_single ⟨k, hk⟩]
  have hfactM : (localDepolarizing M γvec (fun m => hγ0.trans (hγ_le m)) hγ1).apply ρ =
      (localDepolarizing M β hβ0 hβ1).apply ((uniformLocalDepolarizing M γ hγ0 hγ_le1).apply ρ) :=
    hfactor M le_rfl ρ
  have hβ_unital : (localDepolarizing M β hβ0 hβ1).apply (maximallyMixed (Fin M → Bool)) =
      maximallyMixed (Fin M → Bool) :=
    QuantumChannel.apply_maximallyMixed_of_isUnital (isUnital_localDepolarizing M β hβ0 hβ1)
  have hdp := relativeEntropyBits_apply_le (localDepolarizing M β hβ0 hβ1)
    ((uniformLocalDepolarizing M γ hγ0 hγ_le1).apply_isDensityMatrix hρ).posSemidef
    (isDensityMatrix_maximallyMixed (Fin M → Bool)).posSemidef
  rw [← hfactM, hβ_unital] at hdp
  have hfin1 : relativeEntropyBits
      ((localDepolarizing M γvec (fun m => hγ0.trans (hγ_le m)) hγ1).apply ρ)
      (maximallyMixed (Fin M → Bool)) =
      (relativeEntropyBitsReal
        ((localDepolarizing M γvec (fun m => hγ0.trans (hγ_le m)) hγ1).apply ρ)
        (maximallyMixed (Fin M → Bool)) : WithTop ℝ) :=
    relativeEntropyBits_of_supportLE (supportLE_of_posDef (posDef_maximallyMixed (Fin M → Bool)))
  have hfin2 : relativeEntropyBits
      ((uniformLocalDepolarizing M γ hγ0 hγ_le1).apply ρ)
      (maximallyMixed (Fin M → Bool)) =
      (relativeEntropyBitsReal
        ((uniformLocalDepolarizing M γ hγ0 hγ_le1).apply ρ)
        (maximallyMixed (Fin M → Bool)) : WithTop ℝ) :=
    relativeEntropyBits_of_supportLE (supportLE_of_posDef (posDef_maximallyMixed (Fin M → Bool)))
  rw [hfin1, hfin2, WithTop.coe_le_coe] at hdp
  exact hdp.trans (relativeEntropyBitsReal_uniformLocalDepolarizing_le M hγ0 hγ_le1 hρ)

/-- `HasRelEntropyContraction` instance for `localDepolarizing M γvec` with contraction factor
`ξ = (1 - γ)^2` whenever `0 ≤ γ ≤ γ_m ≤ 1` for all `m` (Appendix D, eq. (793)). -/
theorem hasRelEntropyContraction_localDepolarizing (M : ℕ) {γ : ℝ} {γvec : Fin M → ℝ}
    (hγ0 : 0 ≤ γ) (hγ_le : ∀ m, γ ≤ γvec m) (hγ1 : ∀ m, γvec m ≤ 1) :
    HasRelEntropyContraction
      (localDepolarizing M γvec (fun m => hγ0.trans (hγ_le m)) hγ1)
      (maximallyMixed (Fin M → Bool)) ((1 - γ) ^ 2) := by
  refine ⟨QuantumChannel.apply_maximallyMixed_of_isUnital
      (isUnital_localDepolarizing M γvec _ hγ1), fun ρ hρ => ?_⟩
  rw [relativeEntropyBits_of_supportLE (supportLE_of_posDef (posDef_maximallyMixed (Fin M → Bool))),
    relativeEntropyBits_of_supportLE (supportLE_of_posDef (posDef_maximallyMixed (Fin M → Bool))),
    ← WithTop.coe_mul, WithTop.coe_le_coe]
  exact relativeEntropyBitsReal_localDepolarizing_le M hγ0 hγ_le hγ1 hρ

end Papers.arxiv_2208_09178

end
