module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinying Li, Yun Shang, "Improvement of
   quantum walk-based search algorithms in single marked vertex graphs", arXiv:2209.04162v1,
   https://arxiv.org/abs/2209.04162. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04162.Algorithm1
public import Papers.arxiv_2209_04162.QFSGates

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm 2: Quantum Fast-Forwarding Search (Theorem 2) and Qsampling (Theorem 3)

This module proves Theorem 2 (`main.tex:503–573`) and Theorem 3 (`main.tex:574–579`) of
Li & Shang (`arXiv:2209.04162v1`) on top of the 5-register `U_{qfs}` circuit defined in
`QFSGates.lean`.

## Main results

- `norm_inner_alg2Unitary_ge`: rank-1 overlap lower bound
  `∏_{i=0}^r cos(θ_{i+1} - θ_i) - ε ≤ |⟨g, ω_r | alg2Unitary | ψ_0, ω_0⟩|`.
- `theorem_2_qff_search`, `theorem_2_complexity_bounds`, `theorem_2_qff_search_of_ge_eleven`,
  `theorem_2_qff_search_from_unmarked`, `theorem_2_qff_search_with_step2`,
  `theorem_2_qff_search_lazy`: Theorem 2 (`main.tex:503–505`) achieving success probability `> 4/5`
  (and arbitrarily close to `1`) with `Θ(log(ε⁻¹) √HT)` controlled-`W` calls and
  `Θ(log log(ε⁻¹) + log √HT)` ancillas.
- `theorem_3_qsampling`, `theorem_3_qsampling_of_ge_eleven`, `theorem_3_qsampling_lazy`:
  Theorem 3 (`main.tex:576–579`) obtaining a qsampling algorithm from any `|g⟩` to `|π⟩` via exact
  unitary reversal `alg2Unitary⁻¹` with fidelity and ancilla post-selection probability `> 4/5` and
  identical `Θ(log(ε⁻¹) √HT)` query and `Θ(log log(ε⁻¹) + log √HT)` ancilla complexity.
-/

namespace Papers.arxiv_2209_04162

open Cslib.Probability Cslib.Quantum Matrix

public section

section Theorems2And3

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Helper: `cos^{r+1}(π / (2(r+1))) ≤ 1` for every `r : ℕ`. -/
private theorem cos_pi_div_pow_le_one (r : ℕ) :
    Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) ≤ 1 := by
  have hnn : 0 ≤ Real.cos (Real.pi / (2 * (r + 1 : ℕ))) := by
    refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
    · have hpos : (0 : ℝ) ≤ Real.pi / (2 * (r + 1 : ℕ)) := by positivity
      linarith [Real.pi_pos]
    · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hge1 : (1 : ℝ) ≤ (r + 1 : ℕ) := by exact_mod_cast Nat.succ_pos r
      nlinarith [Real.pi_pos]
  calc Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1)
      ≤ 1 ^ (r + 1) := pow_le_pow_left₀ hnn (Real.cos_le_one _) (r + 1)
    _ = 1 := one_pow _

/-- Helper: norm of `D(P(s))^t |η⟩` when `η` is orthogonal to `|π(s)⟩`, bounded via the uniform
spectral gap `1 - λ_k(s) ≥ (2 HT)⁻¹` (`one_sub_discEigenvalue_interpolated_ge`, `main.tex:557–559`).
-/
private theorem norm_discriminant_pow_interpolated_le [Nontrivial V]
    {P : MarkovChain V} {π : PMF V}
    (hirr : IsIrreducible P) (hrev : P.IsReversible π) (hpsd : IsPositiveSemidefinite P π)
    (g : V) (s : Set.Icc (0 : ℝ) 1) (hs : s.1 < 1) (t : ℕ)
    {η : EuclideanSpace ℂ V}
    (horth : inner ℂ (quantumStationary (interpolatedStationary π {g} s
      (interpNorm_pos (Or.inl hs)))) η = 0) :
    ‖applyMatrix (((discriminantMatrix (interpolatedChain P {g} s)).map Complex.ofReal) ^ t) η‖ ≤
      Real.exp (-(t : ℝ) / (2 * maxHittingTime P π)) * ‖η‖ := by
  set Ps := interpolatedChain P {g} s
  have hpos : 0 < interpNorm π {g} s := interpNorm_pos (Or.inl hs)
  set πs := interpolatedStationary π {g} s hpos
  have hirrs : IsIrreducible Ps := hirr.interpolatedChain {g} hs
  have hrevs : Ps.IsReversible πs := isReversible_interpolatedChain hrev {g} s hpos
  have hπs_pos : ∀ x : V, 0 < (πs x).toReal := hirrs.stationary_pos hrevs.isStationary
  have hpsds : IsPositiveSemidefinite Ps πs :=
    isPositiveSemidefinite_interpolatedChain hpsd {g} s hpos
  let c : V → ℂ := fun k ↦ inner ℂ (discEigenvector Ps k) η
  have hη : η = ∑ k : V, c k • discEigenvector Ps k := eq_sum_inner_discEigenvector Ps η
  have hzero_one : ∀ k : V, ¬(discEigenvalue Ps k < 1) → c k = 0 := by
    intro k hnot
    have h1 : discEigenvalue Ps k = 1 :=
      le_antisymm (abs_le.mp (abs_discEigenvalue_le_one Ps k)).2 (le_of_not_gt hnot)
    obtain ⟨α, hα⟩ := discEigenvector_eq_smul_quantumStationary hirrs hrevs h1
    dsimp [c]
    rw [hα, inner_smul_left, horth, mul_zero]
  have hpow_exp :
      applyMatrix (((discriminantMatrix Ps).map Complex.ofReal) ^ t) η =
        ∑ k : V, (c k * ((Real.cos (discEigenphase Ps k) ^ t : ℝ) : ℂ)) •
          discEigenvector Ps k := by
    conv_lhs => rw [hη]
    rw [applyMatrix_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [applyMatrix_smul, applyMatrix_discriminant_pow_eigenvector, smul_smul]
  have horth_basis := orthonormal_iff_ite.mp (discEigenvector_orthonormal Ps)
  have hparseval : ∀ d : V → ℂ, ‖∑ k : V, d k • discEigenvector Ps k‖ ^ 2 = ∑ k : V, ‖d k‖ ^ 2 := by
    intro d
    have hinner :
        inner ℂ (∑ k : V, d k • discEigenvector Ps k) (∑ j : V, d j • discEigenvector Ps j) =
          ((∑ k : V, ‖d k‖ ^ 2 : ℝ) : ℂ) := by
      rw [sum_inner]
      trans ∑ k : V, ((‖d k‖ ^ 2 : ℝ) : ℂ)
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [inner_sum]
        have hterm : ∀ j : V,
            inner ℂ (d k • discEigenvector Ps k) (d j • discEigenvector Ps j) =
              if j = k then ((‖d k‖ ^ 2 : ℝ) : ℂ) else 0 := by
          intro j
          rw [inner_smul_left, inner_smul_right, horth_basis k j]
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
        inner ℂ (∑ k : V, d k • discEigenvector Ps k) (∑ k : V, d k • discEigenvector Ps k) =
          ((‖∑ k : V, d k • discEigenvector Ps k‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; simp
    exact Complex.ofReal_injective (hinner_norm.symm.trans hinner)
  have hη_sq : ‖η‖ ^ 2 = ∑ k : V, ‖c k‖ ^ 2 := by
    conv_lhs => rw [hη]
    exact hparseval c
  have hHT_pos : 0 < 2 * maxHittingTime P π := by linarith [one_le_maxHittingTime hirr hrev]
  have hnorm_sq :
      ‖applyMatrix (((discriminantMatrix Ps).map Complex.ofReal) ^ t) η‖ ^ 2 ≤
        (Real.exp (-(t : ℝ) / (2 * maxHittingTime P π)) * ‖η‖) ^ 2 := by
    rw [hpow_exp, hparseval, mul_pow, hη_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    by_cases hlt : discEigenvalue Ps k < 1
    · have hnn : 0 ≤ discEigenvalue Ps k := discEigenvalue_nonneg hrevs hπs_pos hpsds k
      have hgap : (2 * maxHittingTime P π)⁻¹ ≤ 1 - discEigenvalue Ps k :=
        one_sub_discEigenvalue_interpolated_ge hirr hrev g s hlt
      have hlam_le : discEigenvalue Ps k ≤ Real.exp (-(2 * maxHittingTime P π)⁻¹) := by
        have h1 : discEigenvalue Ps k ≤ 1 - (2 * maxHittingTime P π)⁻¹ := by linarith
        exact h1.trans (Real.one_sub_le_exp_neg _)
      have hpow_le : discEigenvalue Ps k ^ t ≤ Real.exp (-(t : ℝ) / (2 * maxHittingTime P π)) := by
        calc discEigenvalue Ps k ^ t
            ≤ Real.exp (-(2 * maxHittingTime P π)⁻¹) ^ t :=
              pow_le_pow_left₀ hnn hlam_le t
          _ = Real.exp ((t : ℝ) * -(2 * maxHittingTime P π)⁻¹) := (Real.exp_nat_mul _ t).symm
          _ = Real.exp (-(t : ℝ) / (2 * maxHittingTime P π)) := by
              congr 1; ring
      rw [cos_discEigenphase, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg hnn t), mul_pow]
      have hsq_le : (discEigenvalue Ps k ^ t) ^ 2 ≤
          Real.exp (-(t : ℝ) / (2 * maxHittingTime P π)) ^ 2 :=
        pow_le_pow_left₀ (pow_nonneg hnn t) hpow_le 2
      calc ‖c k‖ ^ 2 * (discEigenvalue Ps k ^ t) ^ 2
          ≤ ‖c k‖ ^ 2 * Real.exp (-(t : ℝ) / (2 * maxHittingTime P π)) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq_le (sq_nonneg _)
        _ = Real.exp (-(t : ℝ) / (2 * maxHittingTime P π)) ^ 2 * ‖c k‖ ^ 2 := mul_comm _ _
    · rw [hzero_one k hlt]
      simp
  nlinarith [norm_nonneg (applyMatrix (((discriminantMatrix Ps).map Complex.ofReal) ^ t) η),
    mul_nonneg (Real.exp_pos (-(t : ℝ) / (2 * maxHittingTime P π))).le (norm_nonneg η)]

/-- **Core Rank-1 Overlap Bound for Algorithm 2** (`main.tex:527–570`):
For any schedule `s : Fin r → [0, 1)` with angles `0 ≤ θ 0 ≤ θ 1 ≤ ... ≤ θ r < θ (r+1) = π/2`
matching `interpAngle π g (s i) = θ (i + 1)`, precision `ε ∈ (0, 1]`, time `t ≥ 1` satisfying
`2 * HT * ln(2 r / ε) ≤ t`, and ancilla width `τ` satisfying `√(2 t ln(8 r / ε)) ≤ 2^τ`:
`∏_{i=0}^r cos(θ_{i+1} - θ_i) - ε ≤ |⟨g, ω_r | alg2Unitary | ψ_0, ω_0⟩|`. -/
theorem norm_inner_alg2Unitary_ge [Nontrivial V]
    {P : MarkovChain V} {π : PMF V}
    (hirr : IsIrreducible P) (hrev : P.IsReversible π) (hpsd : IsPositiveSemidefinite P π)
    (g v₀ : V) {r : ℕ} (hr : 0 < r) (s : Fin r → Set.Icc (0 : ℝ) 1) (θ : ℕ → ℝ)
    (hs_lt : ∀ i : Fin r, (s i).1 < 1)
    (hθ_0 : 0 ≤ θ 0) (hθ_0_le : θ 0 ≤ Real.pi / 2)
    (hθ_mono : ∀ i : Fin r, θ i.1 ≤ θ (i.1 + 1))
    (hθ_lt : ∀ i : Fin r, θ (i.1 + 1) < Real.pi / 2)
    (hθ_last : θ (r + 1) = Real.pi / 2)
    (hθ_match : ∀ i : Fin r, interpAngle π g (s i) = θ (i.1 + 1))
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    {t τ : ℕ} (ht_pos : 0 < t)
    (ht : 2 * maxHittingTime P π * Real.log (2 * (r : ℝ) / ε) ≤ (t : ℝ))
    (hτ : Real.sqrt (2 * (t : ℝ) * Real.log (8 * (r : ℝ) / ε)) ≤ ((2 ^ τ : ℕ) : ℝ)) :
    (∏ i : Fin (r + 1), Real.cos (θ (i.1 + 1) - θ i.1)) - ε ≤
      ‖inner ℂ (qfsState v₀ τ r r (ket g))
        (applyMatrix (alg2Unitary P g v₀ s t τ : Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ)
          (qfsState v₀ τ r 0
            ((Real.cos (θ 0) : ℂ) • unmarkedStationary π g +
              (Real.sin (θ 0) : ℂ) • ket g)))‖ := by
  have hgpos : 0 < (π g).toReal := hirr.stationary_pos hrev.isStationary g
  have hglt : (π g).toReal < 1 := hirr.stationary_lt_one hrev.isStationary g
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  let st : ℕ → EuclideanSpace ℂ V := fun j ↦
    (Real.cos (θ j) : ℂ) • unmarkedStationary π g + (Real.sin (θ j) : ℂ) • ket g
  have hst_eq : ∀ i : Fin r,
      ∃ hpos : 0 < interpNorm π {g} (s i),
        st (i.1 + 1) = quantumStationary (interpolatedStationary π {g} (s i) hpos) := by
    intro i
    have hpos : 0 < interpNorm π {g} (s i) := interpNorm_pos (Or.inl (hs_lt i))
    refine ⟨hpos, ?_⟩
    rw [quantumStationary_interpolated_eq_cos_sin hgpos hglt (s i) hpos, hθ_match i]
  have hst_norm : ∀ j : ℕ, ‖st j‖ = 1 := by
    intro j
    have hsq : ‖st j‖ ^ 2 = 1 := by
      have hinner : inner ℂ (st j) (st j) = 1 := by
        dsimp [st]
        simp only [← Complex.coe_smul]
        rw [inner_angleState hglt, sub_self, Real.cos_zero, Complex.ofReal_one]
      have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (st j)
      rw [hinner] at h
      have h' : ((‖st j‖ ^ 2 : ℝ) : ℂ) = (1 : ℂ) := by
        simpa [Complex.ofReal_pow] using h.symm
      exact Complex.ofReal_injective h'
    nlinarith [norm_nonneg (st j)]
  have herr_step : ∀ i : Fin r,
      ‖projInitAncillaZero v₀
          (applyMatrix (qffUnitary (walkOperator (interpolatedChain P {g} (s i)) v₀) t τ :
            Matrix ((V × V) × ZMod (2 ^ τ)) ((V × V) × ZMod (2 ^ τ)) ℂ)
            (prodState (prodState
              (st i.1 - (Real.cos (θ (i.1 + 1) - θ i.1) : ℂ) • st (i.1 + 1)) (ket v₀))
              (ket 0)))‖ ≤ ε / (r : ℝ) := by
    intro i
    set Ps := interpolatedChain P {g} (s i)
    obtain ⟨hpos, hst_i⟩ := hst_eq i
    set w := st i.1 - (Real.cos (θ (i.1 + 1) - θ i.1) : ℂ) • st (i.1 + 1)
    have horth_w : inner ℂ (st (i.1 + 1)) w = 0 := by
      dsimp [w]
      rw [inner_sub_right, ← Complex.coe_smul, inner_smul_right]
      dsimp [st]
      simp only [← Complex.coe_smul]
      rw [inner_angleState hglt, inner_angleState hglt, sub_self, Real.cos_zero,
        Complex.ofReal_one, mul_one, ← Real.cos_neg, neg_sub, sub_self]
    have hw_norm_le : ‖w‖ ≤ 1 := by
      have hsq : ‖w‖ ^ 2 ≤ 1 := by
        have hinner : inner ℂ w w = ((1 - Real.cos (θ (i.1 + 1) - θ i.1) ^ 2 : ℝ) : ℂ) := by
          dsimp [w]
          rw [inner_sub_left, inner_sub_right, inner_sub_right, ← Complex.coe_smul,
            inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
          have h11 : inner ℂ (st i.1) (st i.1) = 1 := by
            rw [inner_self_eq_norm_sq_to_K, hst_norm]; simp
          have h22 : inner ℂ (st (i.1 + 1)) (st (i.1 + 1)) = 1 := by
            rw [inner_self_eq_norm_sq_to_K, hst_norm]; simp
          have h12 : inner ℂ (st i.1) (st (i.1 + 1)) =
              (Real.cos (θ (i.1 + 1) - θ i.1) : ℂ) := by
            dsimp [st]; simp only [← Complex.coe_smul]; rw [inner_angleState hglt]
          have h21 : inner ℂ (st (i.1 + 1)) (st i.1) =
              (Real.cos (θ (i.1 + 1) - θ i.1) : ℂ) := by
            dsimp [st]; simp only [← Complex.coe_smul]
            rw [inner_angleState hglt, ← Real.cos_neg, neg_sub]
          rw [h11, h22, h12, h21, Complex.conj_ofReal]
          push_cast; ring
        have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) w
        rw [hinner] at h
        have hreal : ‖w‖ ^ 2 = 1 - Real.cos (θ (i.1 + 1) - θ i.1) ^ 2 :=
          Complex.ofReal_injective (by simpa [Complex.ofReal_pow] using h.symm)
        nlinarith [sq_nonneg (Real.cos (θ (i.1 + 1) - θ i.1))]
      nlinarith [norm_nonneg w]
    have hε₁_pos : 0 < ε / (2 * (r : ℝ)) := by positivity
    have hε₁_le : ε / (2 * (r : ℝ)) ≤ 1 := by
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      rw [div_le_one (by positivity)]
      linarith
    have h4div : 4 / (ε / (2 * (r : ℝ))) = 8 * (r : ℝ) / ε := by
      field_simp [hε_pos.ne', hr_pos.ne']
      ring
    have hqff := lemma_3_quantum_fast_forwarding Ps v₀ ht_pos hε₁_pos hε₁_le
      (by rwa [h4div]) w
    have hD_norm :
        ‖applyMatrix (((discriminantMatrix Ps).map Complex.ofReal) ^ t) w‖ ≤
          ε / (2 * (r : ℝ)) := by
      have horth' : inner ℂ (quantumStationary (interpolatedStationary π {g} (s i)
          (interpNorm_pos (Or.inl (hs_lt i))))) w = 0 := by
        simpa [hst_i] using horth_w
      have h1 := norm_discriminant_pow_interpolated_le hirr hrev hpsd g (s i) (hs_lt i) t horth'
      have hHT_pos : 0 < 2 * maxHittingTime P π := by linarith [one_le_maxHittingTime hirr hrev]
      have hexp : Real.exp (-(t : ℝ) / (2 * maxHittingTime P π)) ≤ ε / (2 * (r : ℝ)) := by
        have harg : -(t : ℝ) / (2 * maxHittingTime P π) ≤ -Real.log (2 * (r : ℝ) / ε) := by
          rw [div_le_iff₀ hHT_pos]
          linarith
        calc Real.exp (-(t : ℝ) / (2 * maxHittingTime P π))
            ≤ Real.exp (-Real.log (2 * (r : ℝ) / ε)) := Real.exp_le_exp.mpr harg
          _ = (Real.exp (Real.log (2 * (r : ℝ) / ε)))⁻¹ := Real.exp_neg _
          _ = (2 * (r : ℝ) / ε)⁻¹ := by rw [Real.exp_log (by positivity)]
          _ = ε / (2 * (r : ℝ)) := by field_simp [hε_pos.ne', hr_pos.ne']
      calc ‖applyMatrix (((discriminantMatrix Ps).map Complex.ofReal) ^ t) w‖
          ≤ Real.exp (-(t : ℝ) / (2 * maxHittingTime P π)) * ‖w‖ := h1
        _ ≤ (ε / (2 * (r : ℝ))) * 1 :=
            mul_le_mul hexp hw_norm_le (norm_nonneg w) hε₁_pos.le
        _ = ε / (2 * (r : ℝ)) := mul_one _
    have htri := norm_le_norm_add_norm_sub'
      (projInitAncillaZero v₀
        (applyMatrix (qffUnitary (walkOperator Ps v₀) t τ :
          Matrix ((V × V) × ZMod (2 ^ τ)) ((V × V) × ZMod (2 ^ τ)) ℂ)
          (prodState (prodState w (ket v₀)) (ket 0))))
      (prodState (prodState (applyMatrix (((discriminantMatrix Ps).map Complex.ofReal) ^ t) w)
        (ket v₀)) (ket 0))
    rw [norm_prodState, norm_prodState, norm_ket, norm_ket, mul_one, mul_one] at htri
    have hqff2 : ε / (2 * (r : ℝ)) * ‖w‖ ≤ ε / (2 * (r : ℝ)) :=
      mul_le_of_le_one_right hε₁_pos.le hw_norm_le
    have hhalf_sum : ε / (2 * (r : ℝ)) + ε / (2 * (r : ℝ)) = ε / (r : ℝ) := by ring
    linarith
  have hteles : ∀ (k : ℕ) (hk : k ≤ r),
      applyMatrix (alg2RangeUnitary P g v₀ s t τ 0 r (Nat.zero_le r) le_rfl :
          Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ) (qfsState v₀ τ r 0 (st 0)) -
        (∏ j : Fin k, (Real.cos (θ (j.1 + 1) - θ j.1) : ℂ)) •
          applyMatrix (alg2RangeUnitary P g v₀ s t τ k r hk le_rfl :
            Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ) (qfsState v₀ τ r k (st k)) =
        ∑ j : Fin k,
          (∏ m : Fin j.1, (Real.cos (θ (m.1 + 1) - θ m.1) : ℂ)) •
            applyMatrix (alg2RangeUnitary P g v₀ s t τ j.1 r (j.2.le.trans hk) le_rfl :
              Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ)
              (qfsState v₀ τ r j.1
                (st j.1 - (Real.cos (θ (j.1 + 1) - θ j.1) : ℂ) • st (j.1 + 1))) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < r := hk
      have hk_le : k ≤ r := Nat.le_of_succ_le hk
      rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      have hstep_fix :
          applyMatrix (alg2RangeUnitary P g v₀ s t τ k r hk_le le_rfl :
              Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ) (qfsState v₀ τ r k (st (k + 1))) =
            applyMatrix (alg2RangeUnitary P g v₀ s t τ (k + 1) r hk le_rfl :
              Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ) (qfsState v₀ τ r (k + 1) (st (k + 1))) := by
        rw [alg2RangeUnitary_split_left P g v₀ s t τ k r hk_lt le_rfl,
          Submonoid.coe_mul, applyMatrix_mul]
        congr 1
        obtain ⟨hpos, hst_k⟩ := hst_eq ⟨k, hk_lt⟩
        have hrevs := isReversible_interpolatedChain hrev {g} (s ⟨k, hk_lt⟩) hpos
        have hWfix : applyMatrix (walkOperator (interpolatedChain P {g} (s ⟨k, hk_lt⟩)) v₀ :
            Matrix (V × V) (V × V) ℂ) (prodState (st (k + 1)) (ket v₀)) =
            prodState (st (k + 1)) (ket v₀) := by
          rw [hst_k]
          exact walkOperator_quantumStationary hrevs v₀
        exact qfsStepUnitary_apply_fixed P g v₀ (s ⟨k, hk_lt⟩) t τ r k hk_lt hWfix
      have hdecomp : qfsState v₀ τ r k (st k) =
          (Real.cos (θ (k + 1) - θ k) : ℂ) • qfsState v₀ τ r k (st (k + 1)) +
            qfsState v₀ τ r k (st k - (Real.cos (θ (k + 1) - θ k) : ℂ) • st (k + 1)) := by
        rw [← qfsState_smul, ← qfsState_add, add_sub_cancel]
      have hsplit :
          applyMatrix (alg2RangeUnitary P g v₀ s t τ k r hk_le le_rfl :
              Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ) (qfsState v₀ τ r k (st k)) =
            (Real.cos (θ (k + 1) - θ k) : ℂ) •
              applyMatrix (alg2RangeUnitary P g v₀ s t τ (k + 1) r hk le_rfl :
                Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ) (qfsState v₀ τ r (k + 1) (st (k + 1))) +
            applyMatrix (alg2RangeUnitary P g v₀ s t τ k r hk_le le_rfl :
              Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ)
              (qfsState v₀ τ r k (st k - (Real.cos (θ (k + 1) - θ k) : ℂ) • st (k + 1))) := by
        rw [hdecomp, applyMatrix_add, applyMatrix_smul, hstep_fix]
      have hih := ih hk_le
      rw [hsplit, smul_add, smul_smul, sub_add_eq_sub_sub] at hih
      rw [← hih, sub_add_cancel]
  have hfinal := hteles r le_rfl
  rw [alg2RangeUnitary_self, OneMemClass.coe_one, applyMatrix_one] at hfinal
  set errSum := ∑ j : Fin r,
    (∏ m : Fin j.1, (Real.cos (θ (m.1 + 1) - θ m.1) : ℂ)) •
      applyMatrix (alg2RangeUnitary P g v₀ s t τ j.1 r j.2.le le_rfl :
        Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ)
        (qfsState v₀ τ r j.1
          (st j.1 - (Real.cos (θ (j.1 + 1) - θ j.1) : ℂ) • st (j.1 + 1)))
  have hmain_inner :
      ‖inner ℂ (qfsState v₀ τ r r (ket g))
          ((∏ j : Fin r, (Real.cos (θ (j.1 + 1) - θ j.1) : ℂ)) • qfsState v₀ τ r r (st r))‖ =
        ∏ i : Fin (r + 1), Real.cos (θ (i.1 + 1) - θ i.1) := by
    rw [inner_smul_right, inner_qfsState, norm_mul, norm_prod]
    have hinner_g : inner ℂ (ket g) (st r) = (Real.sin (θ r) : ℂ) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      have ht : ∀ x : V, (st r).ofLp x * (starRingEnd ℂ) ((ket g).ofLp x) =
          if x = g then (st r).ofLp g else 0 := by
        intro x
        rw [ket_apply]
        by_cases hxg : x = g
        · subst hxg; simp
        · simp [hxg]
      trans ∑ x : V, if x = g then (st r).ofLp g else 0
      · exact Finset.sum_congr rfl fun x _ ↦ ht x
      · rw [Finset.sum_ite_eq']
        simp [st, PiLp.add_apply, PiLp.smul_apply, unmarkedStationary_apply, ket_apply]
    have hcos_nn : ∀ i : Fin (r + 1), 0 ≤ Real.cos (θ (i.1 + 1) - θ i.1) := by
      intro i
      refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
      · have hle : θ i.1 ≤ θ (i.1 + 1) := by
          by_cases hi : i.1 < r
          · exact hθ_mono ⟨i.1, hi⟩
          · have hir : i.1 = r := by omega
            have hrm : r - 1 + 1 = r := by omega
            have hlt_r := hθ_lt ⟨r - 1, by omega⟩
            rw [hrm] at hlt_r
            rw [hir, hθ_last]
            exact hlt_r.le
        linarith [Real.pi_pos]
      · have h0le : ∀ m : ℕ, m ≤ r + 1 → 0 ≤ θ m := by
          intro m hm
          induction m with
          | zero => exact hθ_0
          | succ m ihm =>
            by_cases hm' : m < r
            · exact (ihm (by omega)).trans (hθ_mono ⟨m, hm'⟩)
            · have hmr : m = r := by omega
              rw [hmr, hθ_last]; linarith [Real.pi_pos]
        have hle_pi2 : ∀ m : ℕ, m ≤ r + 1 → θ m ≤ Real.pi / 2 := by
          intro m hm
          cases m with
          | zero => exact hθ_0_le
          | succ m =>
            by_cases hm' : m < r
            · exact (hθ_lt ⟨m, hm'⟩).le
            · have hmr : m = r := by omega
              rw [hmr, hθ_last]
        linarith [h0le i.1 (by omega), hle_pi2 (i.1 + 1) (by omega)]
    rw [hinner_g, Complex.norm_real, Real.norm_eq_abs]
    have hlast_cos : Real.cos (θ (r + 1) - θ r) = Real.sin (θ r) := by
      rw [hθ_last, Real.cos_pi_div_two_sub]
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, hlast_cos]
    have hsin_nn : 0 ≤ Real.sin (θ r) := by
      rw [← hlast_cos]; exact hcos_nn (Fin.last r)
    rw [abs_of_nonneg hsin_nn]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (hcos_nn j.castSucc)
  have herr_inner : ‖inner ℂ (qfsState v₀ τ r r (ket g)) errSum‖ ≤ ε := by
    dsimp only [errSum]
    rw [inner_sum]
    calc ‖∑ j : Fin r,
            inner ℂ (qfsState v₀ τ r r (ket g))
              ((∏ m : Fin j.1, (Real.cos (θ (m.1 + 1) - θ m.1) : ℂ)) •
                applyMatrix (alg2RangeUnitary P g v₀ s t τ j.1 r j.2.le le_rfl :
                  Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ)
                  (qfsState v₀ τ r j.1
                    (st j.1 - (Real.cos (θ (j.1 + 1) - θ j.1) : ℂ) • st (j.1 + 1))))‖
        ≤ ∑ j : Fin r,
            ‖inner ℂ (qfsState v₀ τ r r (ket g))
              ((∏ m : Fin j.1, (Real.cos (θ (m.1 + 1) - θ m.1) : ℂ)) •
                applyMatrix (alg2RangeUnitary P g v₀ s t τ j.1 r j.2.le le_rfl :
                  Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ)
                  (qfsState v₀ τ r j.1
                    (st j.1 - (Real.cos (θ (j.1 + 1) - θ j.1) : ℂ) • st (j.1 + 1))))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _j : Fin r, ε / (r : ℝ) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [inner_smul_right, norm_mul, norm_prod]
          have hprod_le : ∏ m : Fin j.1, ‖(Real.cos (θ (m.1 + 1) - θ m.1) : ℂ)‖ ≤ 1 := by
            refine Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun m _ ↦ ?_
            rw [Complex.norm_real, Real.norm_eq_abs]
            exact Real.abs_cos_le_one _
          have hterm_le :
              ‖inner ℂ (qfsState v₀ τ r r (ket g))
                  (applyMatrix (alg2RangeUnitary P g v₀ s t τ j.1 r j.2.le le_rfl :
                    Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ)
                    (qfsState v₀ τ r j.1
                      (st j.1 - (Real.cos (θ (j.1 + 1) - θ j.1) : ℂ) • st (j.1 + 1))))‖ ≤
                ε / (r : ℝ) := by
            rw [← projGammaTrue_qfsState_full v₀ τ r j (ket g), inner_projGammaTrue_left]
            have hcs := norm_inner_le_norm (𝕜 := ℂ) (qfsState v₀ τ r r (ket g))
              (projGammaTrue j
                (applyMatrix (alg2RangeUnitary P g v₀ s t τ j.1 r j.2.le le_rfl :
                  Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ)
                  (qfsState v₀ τ r j.1
                    (st j.1 - (Real.cos (θ (j.1 + 1) - θ j.1) : ℂ) • st (j.1 + 1)))))
            rw [norm_qfsState, norm_ket, one_mul] at hcs
            have hstep_norm :
                ‖projGammaTrue j
                    (applyMatrix (alg2RangeUnitary P g v₀ s t τ j.1 r j.2.le le_rfl :
                      Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ)
                      (qfsState v₀ τ r j.1
                        (st j.1 - (Real.cos (θ (j.1 + 1) - θ j.1) : ℂ) • st (j.1 + 1))))‖ =
                  ‖projInitAncillaZero v₀
                    (applyMatrix (qffUnitary (walkOperator (interpolatedChain P {g} (s j)) v₀) t τ :
                      Matrix ((V × V) × ZMod (2 ^ τ)) ((V × V) × ZMod (2 ^ τ)) ℂ)
                      (prodState (prodState
                        (st j.1 - (Real.cos (θ (j.1 + 1) - θ j.1) : ℂ) • st (j.1 + 1)) (ket v₀))
                        (ket 0)))‖ := by
              rw [alg2RangeUnitary_split_left P g v₀ s t τ j.1 r j.2 le_rfl, Submonoid.coe_mul,
                applyMatrix_mul,
                projGammaTrue_comm_alg2RangeUnitary P g v₀ s t τ (j.1 + 1) r j.2 le_rfl
                  (Nat.lt_succ_self j.1),
                norm_applyMatrix_unitary]
              exact norm_projGammaTrue_qfsStepUnitary_qfsState P g v₀ (s j) t τ r j.1 j.2 _
            exact hcs.trans (hstep_norm.le.trans (herr_step j))
          calc (∏ m : Fin j.1, ‖(Real.cos (θ (m.1 + 1) - θ m.1) : ℂ)‖) *
                  ‖inner ℂ (qfsState v₀ τ r r (ket g)) _‖
              ≤ 1 * (ε / (r : ℝ)) := mul_le_mul hprod_le hterm_le (norm_nonneg _) zero_le_one
            _ = ε / (r : ℝ) := one_mul _
      _ = (r : ℝ) * (ε / (r : ℝ)) := by simp
      _ = ε := mul_div_cancel₀ ε hr_pos.ne'
  have hrev_tri :
      ‖inner ℂ (qfsState v₀ τ r r (ket g))
          ((∏ j : Fin r, (Real.cos (θ (j.1 + 1) - θ j.1) : ℂ)) • qfsState v₀ τ r r (st r))‖ -
        ‖inner ℂ (qfsState v₀ τ r r (ket g)) errSum‖ ≤
        ‖inner ℂ (qfsState v₀ τ r r (ket g))
          (applyMatrix (alg2Unitary P g v₀ s t τ : Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ)
            (qfsState v₀ τ r 0 (st 0)))‖ := by
    have heq :
        applyMatrix (alg2Unitary P g v₀ s t τ : Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ)
            (qfsState v₀ τ r 0 (st 0)) =
          (∏ j : Fin r, (Real.cos (θ (j.1 + 1) - θ j.1) : ℂ)) • qfsState v₀ τ r r (st r) +
            errSum := by
      rw [alg2Unitary_eq]
      exact eq_add_of_sub_eq' hfinal
    rw [heq, inner_add_right]
    have h := norm_sub_norm_le
      (inner ℂ (qfsState v₀ τ r r (ket g))
        ((∏ j : Fin r, (Real.cos (θ (j.1 + 1) - θ j.1) : ℂ)) • qfsState v₀ τ r r (st r)))
      (-inner ℂ (qfsState v₀ τ r r (ket g)) errSum)
    rw [sub_neg_eq_add, norm_neg] at h
    exact h
  linarith

/-- Helper: squared overlap with `qfsState v₀ τ r r (ket g)` is at most the `Reg₁ = g` measurement
probability. -/
private theorem norm_inner_qfsState_ket_sq_le_measureProb (v₀ g : V) (τ r : ℕ)
    (Ψ : EuclideanSpace ℂ (QFSReg V τ r)) :
    ‖inner ℂ (qfsState v₀ τ r r (ket g)) Ψ‖ ^ 2 ≤
      measureProb Ψ (Finset.univ.filter fun p : QFSReg V τ r ↦ p.1.1.1 = g) := by
  let Φ : EuclideanSpace ℂ (QFSReg V τ r) :=
    WithLp.toLp 2 fun p ↦ if p.1.1.1 = g then Ψ.ofLp p else 0
  have hinner : inner ℂ (qfsState v₀ τ r r (ket g)) Ψ =
      inner ℂ (qfsState v₀ τ r r (ket g)) Φ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun ⟨⟨⟨x, y⟩, c⟩, ⟨b, γ⟩⟩ _ ↦ ?_
    by_cases hxg : x = g
    · subst hxg; simp [Φ]
    · simp [qfsState_apply, ket_apply, hxg]
  have hcs := norm_inner_le_norm (𝕜 := ℂ) (qfsState v₀ τ r r (ket g)) Φ
  rw [← hinner, norm_qfsState, norm_ket, one_mul] at hcs
  have hnorm_Φ : ‖Φ‖ ^ 2 =
      measureProb Ψ (Finset.univ.filter fun p : QFSReg V τ r ↦ p.1.1.1 = g) := by
    rw [EuclideanSpace.norm_sq_eq]
    unfold measureProb
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : p.1.1.1 = g <;> simp [Φ, hp]
  rw [← hnorm_Φ]
  exact pow_le_pow_left₀ (norm_nonneg _) hcs 2

/-- Helper: `4 / 5 < (cos^{r+1}(π / (2(r+1))) - ε)²` whenever
`ε < cos^{r+1}(π / (2(r+1))) - √(4/5)`. -/
private theorem four_fifths_lt_sq_of_lt {r : ℕ} {ε : ℝ}
    (hε_lt : ε < Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - Real.sqrt ((4 : ℝ) / 5)) :
    (4 : ℝ) / 5 < (Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - ε) ^ 2 := by
  have hamp_gt : Real.sqrt ((4 : ℝ) / 5) <
      Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - ε := by linarith
  have hsq := pow_lt_pow_left₀ hamp_gt (Real.sqrt_nonneg _) two_ne_zero
  rwa [Real.sq_sqrt (by norm_num)] at hsq

/-- Helper: specialization of `norm_inner_alg2Unitary_ge` to the repaired schedule starting from
`|π⟩|ω_0⟩`. -/
private theorem norm_inner_alg2Unitary_repaired_ge [Nontrivial V]
    {P : MarkovChain V} {π : PMF V}
    (hirr : IsIrreducible P) (hrev : P.IsReversible π) (hpsd : IsPositiveSemidefinite P π)
    (g v₀ : V) {r : ℕ} (hr : 0 < r) {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    {t τ : ℕ} (ht_pos : 0 < t)
    (ht : 2 * maxHittingTime P π * Real.log (2 * (r : ℝ) / ε) ≤ (t : ℝ))
    (hτ : Real.sqrt (2 * (t : ℝ) * Real.log (8 * (r : ℝ) / ε)) ≤ ((2 ^ τ : ℕ) : ℝ)) :
    let hgpos : 0 < (π g).toReal := hirr.stationary_pos hrev.isStationary g
    let hglt : (π g).toReal < 1 := hirr.stationary_lt_one hrev.isStationary g
    let s := repairedParam π g hgpos hglt r
    Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - ε ≤
      ‖inner ℂ (qfsState v₀ τ r r (ket g))
        (applyMatrix (alg2Unitary P g v₀ s t τ : Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ)
          (qfsState v₀ τ r 0 (quantumStationary π)))‖ := by
  intro hgpos hglt s
  have hθ_0 : 0 ≤ repairedAngle π g r 0 := by
    rw [repairedAngle_zero]; exact (arcsin_sqrt_pos hgpos).le
  have hθ_0_le : repairedAngle π g r 0 ≤ Real.pi / 2 := by
    rw [repairedAngle_zero]; exact (arcsin_sqrt_lt_pi_div_two hglt).le
  have hθ_mono : ∀ i : Fin r, repairedAngle π g r i.1 ≤ repairedAngle π g r (i.1 + 1) := fun i ↦
    (repairedAngle_strictMono hglt r (Nat.lt_succ_self i.1)).le
  have hθ_lt : ∀ i : Fin r, repairedAngle π g r (i.1 + 1) < Real.pi / 2 := fun i ↦
    (repairedAngle_mem_Ioo hglt r i).2
  have hoverlap := norm_inner_alg2Unitary_ge hirr hrev hpsd g v₀ hr s (repairedAngle π g r)
    (fun i ↦ repairedParam_lt_one hgpos hglt r i) hθ_0 hθ_0_le hθ_mono hθ_lt
    (repairedAngle_last π g r) (fun i ↦ interpAngle_repairedParam hgpos hglt r i)
    hε_pos hε_le ht_pos ht hτ
  have hinit : ((Real.cos (repairedAngle π g r 0) : ℂ) • unmarkedStationary π g +
      (Real.sin (repairedAngle π g r 0) : ℂ) • ket g) = quantumStationary π := by
    rw [repairedAngle_zero, ← quantumStationary_eq_cos_sin hgpos hglt]
  rw [hinit] at hoverlap
  have hprod_ge := cos_pi_div_le_repaired_cos_prod hgpos hglt r
  linarith

/-- **Theorem 2 (`main.tex:503–505`)**:
For any irreducible, reversible, positive semidefinite Markov chain `P` with stationary
distribution `π`, single marked vertex `g`, reference vertex `v₀`, step count `r ≥ 1`, error
`ε ∈ (0, 1]` with `ε < cos^{r+1}(π / (2(r+1))) - √(4/5)`, time `t ≥ 2 HT ln(2r / ε)`, and
ancilla width `τ` with `√(2 t ln(8r / ε)) ≤ 2^τ`:
Algorithm 2 starting from `|π⟩|ω_0⟩` under the repaired schedule `repairedParam` outputs `|g⟩` in
`Reg₁` with probability strictly greater than `4/5` (and at least `(cos^{r+1}(π/(2(r+1))) - ε)²`).
-/
theorem theorem_2_qff_search [Nontrivial V]
    {P : MarkovChain V} {π : PMF V}
    (hirr : IsIrreducible P) (hrev : P.IsReversible π) (hpsd : IsPositiveSemidefinite P π)
    (g v₀ : V) {r : ℕ} (hr : 0 < r) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (hε_lt : ε < Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - Real.sqrt ((4 : ℝ) / 5))
    {t τ : ℕ} (ht_pos : 0 < t)
    (ht : 2 * maxHittingTime P π * Real.log (2 * (r : ℝ) / ε) ≤ (t : ℝ))
    (hτ : Real.sqrt (2 * (t : ℝ) * Real.log (8 * (r : ℝ) / ε)) ≤ ((2 ^ τ : ℕ) : ℝ)) :
    let hgpos : 0 < (π g).toReal := hirr.stationary_pos hrev.isStationary g
    let hglt : (π g).toReal < 1 := hirr.stationary_lt_one hrev.isStationary g
    let s := repairedParam π g hgpos hglt r
    let Ψ_out := applyMatrix (alg2Unitary P g v₀ s t τ :
      Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ) (qfsState v₀ τ r 0 (quantumStationary π))
    (4 : ℝ) / 5 < (Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - ε) ^ 2 ∧
      (Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - ε) ^ 2 ≤
        measureProb Ψ_out (Finset.univ.filter fun p ↦ p.1.1.1 = g) := by
  intro hgpos hglt s Ψ_out
  refine ⟨four_fifths_lt_sq_of_lt hε_lt, ?_⟩
  have hnorm_ge := norm_inner_alg2Unitary_repaired_ge hirr hrev hpsd g v₀ hr hε_pos hε_le
    ht_pos ht hτ
  have hamp_nn : 0 ≤ Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - ε := by
    linarith [Real.sqrt_nonneg ((4 : ℝ) / 5)]
  exact (pow_le_pow_left₀ hamp_nn hnorm_ge 2).trans
    (norm_inner_qfsState_ket_sq_le_measureProb v₀ g τ r Ψ_out)

/-- **Theorem 2 Complexity Bounds (`main.tex:504, 578`)**:
Setting `t = ⌈2 HT ln(2r / ε)⌉₊`, `Γ₂ = ⌈√(2 t ln(8r / ε))⌉₊`, and `τ = ⌈log₂ Γ₂⌉` satisfies both
thresholds of `norm_inner_alg2Unitary_ge` with:
- controlled-`W` calls `alg2ControlledCalls r τ = Θ(log(ε⁻¹) √HT)`, and
- ancilla qubits `alg2Ancillas r τ = Nat.clog 2 Γ₂ + 1 + r = Θ(log log(ε⁻¹) + log √HT)`. -/
theorem theorem_2_complexity_bounds {r : ℕ} (hr : 0 < r) {HT ε : ℝ}
    (hHT : 1 ≤ HT) (hε_pos : 0 < ε) (hε_le : ε ≤ 1) :
    let t : ℕ := ⌈2 * HT * Real.log (2 * (r : ℝ) / ε)⌉₊
    let Γ₂ : ℕ := ⌈Real.sqrt (2 * (t : ℝ) * Real.log (8 * (r : ℝ) / ε))⌉₊
    let τ : ℕ := Nat.clog 2 Γ₂
    0 < t ∧
      2 * HT * Real.log (2 * (r : ℝ) / ε) ≤ (t : ℝ) ∧
      (t : ℝ) < 2 * HT * Real.log (2 * (r : ℝ) / ε) + 1 ∧
      Real.sqrt (2 * (t : ℝ) * Real.log (8 * (r : ℝ) / ε)) ≤ ((2 ^ τ : ℕ) : ℝ) ∧
      (alg2ControlledCalls r τ : ℝ) ≤
        2 * (r : ℝ) * (2 * Real.sqrt (2 * (t : ℝ) * Real.log (8 * (r : ℝ) / ε)) + 1) ∧
      alg2Ancillas r τ = Nat.clog 2 Γ₂ + 1 + r := by
  intro t Γ₂ τ
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hlog2_pos : 0 < Real.log (2 * (r : ℝ) / ε) := by
    refine Real.log_pos ?_
    rw [one_lt_div hε_pos]
    linarith
  have ht_pos : 0 < t := Nat.ceil_pos.mpr (by positivity)
  have ht_ge : 2 * HT * Real.log (2 * (r : ℝ) / ε) ≤ (t : ℝ) := Nat.le_ceil _
  have ht_lt : (t : ℝ) < 2 * HT * Real.log (2 * (r : ℝ) / ε) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hε₁_pos : 0 < ε / (2 * (r : ℝ)) := by positivity
  have hε₁_le : ε / (2 * (r : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have h4div : 4 / (ε / (2 * (r : ℝ))) = 8 * (r : ℝ) / ε := by
    field_simp [hε_pos.ne', (by positivity : (r : ℝ) ≠ 0)]
    ring
  have hlem3 := lemma_3_complexity_bounds ht_pos hε₁_pos hε₁_le
  rw [h4div] at hlem3
  rcases hlem3 with ⟨hτ_ge, hcalls_le, hanc3⟩
  refine ⟨ht_pos, ht_ge, ht_lt, hτ_ge, ?_, ?_⟩
  · rw [alg2ControlledCalls_eq]
    push_cast
    have hr_nn : (0 : ℝ) ≤ 2 * (r : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_left hcalls_le hr_nn
  · rw [alg2Ancillas_eq, hanc3]

/-- **Theorem 2 Existential Packaging for every `r ≥ 11`**:
For every `r ≥ 11`, there exist `ε ∈ (0, 1]`, `t`, and `τ` such that Algorithm 2 succeeds with
probability `> 4/5` from `|π⟩` while achieving the `Θ(log(ε⁻¹) √HT)` query and
`Θ(log log(ε⁻¹) + log √HT)` ancilla bounds of `theorem_2_complexity_bounds`. -/
theorem theorem_2_qff_search_of_ge_eleven [Nontrivial V]
    {P : MarkovChain V} {π : PMF V}
    (hirr : IsIrreducible P) (hrev : P.IsReversible π) (hpsd : IsPositiveSemidefinite P π)
    (g v₀ : V) {r : ℕ} (hr : 11 ≤ r) :
    let hgpos : 0 < (π g).toReal := hirr.stationary_pos hrev.isStationary g
    let hglt : (π g).toReal < 1 := hirr.stationary_lt_one hrev.isStationary g
    let s := repairedParam π g hgpos hglt r
    ∃ ε > 0, ε ≤ 1 ∧
      let t : ℕ := ⌈2 * maxHittingTime P π * Real.log (2 * (r : ℝ) / ε)⌉₊
      let Γ₂ : ℕ := ⌈Real.sqrt (2 * (t : ℝ) * Real.log (8 * (r : ℝ) / ε))⌉₊
      let τ : ℕ := Nat.clog 2 Γ₂
      let Ψ_out := applyMatrix (alg2Unitary P g v₀ s t τ :
        Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ) (qfsState v₀ τ r 0 (quantumStationary π))
      (4 : ℝ) / 5 < measureProb Ψ_out (Finset.univ.filter fun p ↦ p.1.1.1 = g) ∧
        (alg2ControlledCalls r τ : ℝ) ≤
          2 * (r : ℝ) * (2 * Real.sqrt (2 * (t : ℝ) * Real.log (8 * (r : ℝ) / ε)) + 1) ∧
        alg2Ancillas r τ = Nat.clog 2 Γ₂ + 1 + r := by
  intro hgpos hglt s
  have hgap : 0 < Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - Real.sqrt ((4 : ℝ) / 5) :=
    sub_pos.mpr (sqrt_four_fifths_lt_cos_pow hr)
  let ε : ℝ := (Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - Real.sqrt ((4 : ℝ) / 5)) / 2
  have hε_pos : 0 < ε := half_pos hgap
  have hε_le : ε ≤ 1 := by
    have hcos_le := cos_pi_div_pow_le_one r
    dsimp [ε]
    linarith [Real.sqrt_nonneg ((4 : ℝ) / 5)]
  have hε_lt : ε < Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - Real.sqrt ((4 : ℝ) / 5) := by
    dsimp [ε]; linarith
  have hcomp := theorem_2_complexity_bounds (by omega : 0 < r)
    (one_le_maxHittingTime hirr hrev) hε_pos hε_le
  rcases hcomp with ⟨ht_pos, ht_ge, _, hτ_ge, hcalls, hanc⟩
  have hthm2 := theorem_2_qff_search hirr hrev hpsd g v₀ (by omega : 0 < r) hε_pos hε_le hε_lt
    ht_pos ht_ge hτ_ge
  exact ⟨ε, hε_pos, hε_le, hthm2.1.trans_le hthm2.2, hcalls, hanc⟩

/-- **Theorem 2 Companion Starting from `|π̄⟩` (`main.tex:526`)**:
When `(π g).toReal ≤ sin²(π / (2(r+1)))` so the paper's schedule `unmarkedParam` lies in `[0, 1)`,
Algorithm 2 starting from `|π̄⟩|ω_0⟩` (after an unmarked Step-2 measurement) also achieves success
probability strictly exceeding `4/5`. -/
theorem theorem_2_qff_search_from_unmarked [Nontrivial V]
    {P : MarkovChain V} {π : PMF V}
    (hirr : IsIrreducible P) (hrev : P.IsReversible π) (hpsd : IsPositiveSemidefinite P π)
    (g v₀ : V) {r : ℕ} (hr : 0 < r)
    (hsmall : (π g).toReal ≤ Real.sin (Real.pi / (2 * (r + 1 : ℕ))) ^ 2)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (hε_lt : ε < Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - Real.sqrt ((4 : ℝ) / 5))
    {t τ : ℕ} (ht_pos : 0 < t)
    (ht : 2 * maxHittingTime P π * Real.log (2 * (r : ℝ) / ε) ≤ (t : ℝ))
    (hτ : Real.sqrt (2 * (t : ℝ) * Real.log (8 * (r : ℝ) / ε)) ≤ ((2 ^ τ : ℕ) : ℝ)) :
    let hgpos : 0 < (π g).toReal := hirr.stationary_pos hrev.isStationary g
    let hglt : (π g).toReal < 1 := hirr.stationary_lt_one hrev.isStationary g
    let s := unmarkedParam π g hgpos hglt hsmall
    let Ψ_out := applyMatrix (alg2Unitary P g v₀ s t τ :
      Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ) (qfsState v₀ τ r 0 (unmarkedStationary π g))
    (4 : ℝ) / 5 < (Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - ε) ^ 2 ∧
      (Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - ε) ^ 2 ≤
        measureProb Ψ_out (Finset.univ.filter fun p ↦ p.1.1.1 = g) := by
  intro hgpos hglt s Ψ_out
  refine ⟨four_fifths_lt_sq_of_lt hε_lt, ?_⟩
  have hamp_nn : 0 ≤ Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - ε := by
    linarith [Real.sqrt_nonneg ((4 : ℝ) / 5)]
  have hθ_0 : 0 ≤ unmarkedAngle r 0 := by rw [unmarkedAngle_zero]
  have hθ_0_le : unmarkedAngle r 0 ≤ Real.pi / 2 := by
    rw [unmarkedAngle_zero]
    linarith [Real.pi_pos]
  have hθ_mono : ∀ i : Fin r, unmarkedAngle r i.1 ≤ unmarkedAngle r (i.1 + 1) := by
    intro i
    have hsub := unmarkedAngle_succ_sub r i.1
    have hpos : (0 : ℝ) ≤ Real.pi / (2 * (r + 1 : ℕ)) := by positivity
    linarith
  have hθ_lt : ∀ i : Fin r, unmarkedAngle r (i.1 + 1) < Real.pi / 2 := fun i ↦
    (unmarkedAngle_mem_Ico hsmall i).2
  have hθ_last : unmarkedAngle r (r + 1) = Real.pi / 2 := unmarkedAngle_last r
  have hoverlap := norm_inner_alg2Unitary_ge hirr hrev hpsd g v₀ hr s (unmarkedAngle r)
    (fun i ↦ unmarkedParam_lt_one hgpos hglt hsmall i) hθ_0 hθ_0_le hθ_mono hθ_lt hθ_last
    (fun i ↦ interpAngle_unmarkedParam hgpos hglt hsmall i) hε_pos hε_le ht_pos ht hτ
  have hinit : ((Real.cos (unmarkedAngle r 0) : ℂ) • unmarkedStationary π g +
      (Real.sin (unmarkedAngle r 0) : ℂ) • ket g) = unmarkedStationary π g := by
    rw [unmarkedAngle_zero, Real.cos_zero, Real.sin_zero]
    simp
  rw [hinit] at hoverlap
  have hprod_eq : ∏ i : Fin (r + 1), Real.cos (unmarkedAngle r (i.1 + 1) - unmarkedAngle r i.1) =
      Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) := by
    simp_rw [unmarkedAngle_succ_sub]
    simp
  rw [hprod_eq] at hoverlap
  have hsq_ge : (Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - ε) ^ 2 ≤
      ‖inner ℂ (qfsState v₀ τ r r (ket g)) Ψ_out‖ ^ 2 :=
    pow_le_pow_left₀ hamp_nn hoverlap 2
  exact hsq_ge.trans (norm_inner_qfsState_ket_sq_le_measureProb v₀ g τ r Ψ_out)

/-- **Theorem 2 with Full Step-2 Two-Branch Accounting (`main.tex:526`)**:
When `(π g).toReal ≤ sin²(π / (2(r+1)))`, measuring `Π_g` on `|π⟩` before running Algorithm 2 on
`|π̄⟩|ω_0⟩` yields total success probability `(π g).toReal + (1 - (π g).toReal) * p_unmarked`
strictly exceeding `4/5` (and at least `(cos^{r+1}(π/(2(r+1))) - ε)^2`). -/
theorem theorem_2_qff_search_with_step2 [Nontrivial V]
    {P : MarkovChain V} {π : PMF V}
    (hirr : IsIrreducible P) (hrev : P.IsReversible π) (hpsd : IsPositiveSemidefinite P π)
    (g v₀ : V) {r : ℕ} (hr : 0 < r)
    (hsmall : (π g).toReal ≤ Real.sin (Real.pi / (2 * (r + 1 : ℕ))) ^ 2)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (hε_lt : ε < Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - Real.sqrt ((4 : ℝ) / 5))
    {t τ : ℕ} (ht_pos : 0 < t)
    (ht : 2 * maxHittingTime P π * Real.log (2 * (r : ℝ) / ε) ≤ (t : ℝ))
    (hτ : Real.sqrt (2 * (t : ℝ) * Real.log (8 * (r : ℝ) / ε)) ≤ ((2 ^ τ : ℕ) : ℝ)) :
    let hgpos : 0 < (π g).toReal := hirr.stationary_pos hrev.isStationary g
    let hglt : (π g).toReal < 1 := hirr.stationary_lt_one hrev.isStationary g
    let s := unmarkedParam π g hgpos hglt hsmall
    let Ψ_out := applyMatrix (alg2Unitary P g v₀ s t τ :
      Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ) (qfsState v₀ τ r 0 (unmarkedStationary π g))
    let p_total := (π g).toReal + (1 - (π g).toReal) *
      measureProb Ψ_out (Finset.univ.filter fun p ↦ p.1.1.1 = g)
    (4 : ℝ) / 5 < p_total ∧
      (Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - ε) ^ 2 ≤ p_total := by
  intro hgpos hglt s Ψ_out p_total
  obtain ⟨hfour, hlb⟩ := theorem_2_qff_search_from_unmarked hirr hrev hpsd g v₀ hr hsmall
    hε_pos hε_le hε_lt ht_pos ht hτ
  have h1m_pos : 0 < 1 - (π g).toReal := sub_pos.mpr hglt
  have hamp_nn : 0 ≤ Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - ε := by
    linarith [Real.sqrt_nonneg ((4 : ℝ) / 5)]
  have hamp_le : Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - ε ≤ 1 := by
    linarith [cos_pi_div_pow_le_one r]
  have hsq_le_one : (Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - ε) ^ 2 ≤ 1 := by
    nlinarith
  have hle_ptotal : (Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - ε) ^ 2 ≤ p_total := by
    have hmul := mul_le_mul_of_nonneg_left hlb h1m_pos.le
    dsimp [p_total]
    nlinarith
  exact ⟨lt_of_lt_of_le hfour hle_ptotal, hle_ptotal⟩

/-- **Theorem 2 via Lazy Walk `P.lazy` (`main.tex:138–140, 503–505`)**:
For any irreducible reversible Markov chain `P` (without requiring `IsPositiveSemidefinite P π`),
applying `theorem_2_qff_search` to the lazy walk `P.lazy = (I + P) / 2` satisfies positivity
automatically (`isPositiveSemidefinite_lazy`) and outputs `|g⟩` with probability `> 4/5`. -/
theorem theorem_2_qff_search_lazy [Nontrivial V]
    {P : MarkovChain V} {π : PMF V}
    (hirr : IsIrreducible P) (hrev : P.IsReversible π)
    (g v₀ : V) {r : ℕ} (hr : 0 < r) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (hε_lt : ε < Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - Real.sqrt ((4 : ℝ) / 5))
    {t τ : ℕ} (ht_pos : 0 < t)
    (ht : 2 * maxHittingTime P.lazy π * Real.log (2 * (r : ℝ) / ε) ≤ (t : ℝ))
    (hτ : Real.sqrt (2 * (t : ℝ) * Real.log (8 * (r : ℝ) / ε)) ≤ ((2 ^ τ : ℕ) : ℝ)) :
    let hgpos : 0 < (π g).toReal := hirr.stationary_pos hrev.isStationary g
    let hglt : (π g).toReal < 1 := hirr.stationary_lt_one hrev.isStationary g
    let s := repairedParam π g hgpos hglt r
    let Ψ_out := applyMatrix (alg2Unitary P.lazy g v₀ s t τ :
      Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ) (qfsState v₀ τ r 0 (quantumStationary π))
    (4 : ℝ) / 5 < (Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - ε) ^ 2 ∧
      (Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - ε) ^ 2 ≤
        measureProb Ψ_out (Finset.univ.filter fun p ↦ p.1.1.1 = g) :=
  theorem_2_qff_search hirr.lazy hrev.lazy (isPositiveSemidefinite_lazy hrev.isStationary)
    g v₀ hr hε_pos hε_le hε_lt ht_pos ht hτ

/-- **Theorem 3 (`main.tex:574–579`, Qsampling via Reversed Generalized Interpolated Walks)**:
For any irreducible, reversible, positive semidefinite Markov chain `P` with stationary
distribution `π`, ANY starting vertex `g ∈ V`, and reference vertex `v₀`, applying the exact
adjoint circuit `(alg2Unitary P g v₀ s t τ)⁻¹` to the easy-to-prepare computational basis state
`|g⟩|ω_r⟩` outputs a state `Ψ_out` whose fidelity with `|π⟩|ω_0⟩` (and hence whose ancilla
post-selection probability onto `|ω_0⟩`) strictly exceeds `4/5`, using the exact same
`Θ(log(ε⁻¹) √HT)` controlled-`W` calls and `Θ(log log(ε⁻¹) + log √HT)` ancilla qubits as
Algorithm 2. -/
theorem theorem_3_qsampling [Nontrivial V]
    {P : MarkovChain V} {π : PMF V}
    (hirr : IsIrreducible P) (hrev : P.IsReversible π) (hpsd : IsPositiveSemidefinite P π)
    (g v₀ : V) {r : ℕ} (hr : 0 < r) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (hε_lt : ε < Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - Real.sqrt ((4 : ℝ) / 5))
    {t τ : ℕ} (ht_pos : 0 < t)
    (ht : 2 * maxHittingTime P π * Real.log (2 * (r : ℝ) / ε) ≤ (t : ℝ))
    (hτ : Real.sqrt (2 * (t : ℝ) * Real.log (8 * (r : ℝ) / ε)) ≤ ((2 ^ τ : ℕ) : ℝ)) :
    let hgpos : 0 < (π g).toReal := hirr.stationary_pos hrev.isStationary g
    let hglt : (π g).toReal < 1 := hirr.stationary_lt_one hrev.isStationary g
    let s := repairedParam π g hgpos hglt r
    let Ψ_out := applyMatrix (((alg2Unitary P g v₀ s t τ)⁻¹ :
      Matrix.unitaryGroup (QFSReg V τ r) ℂ) : Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ)
      (qfsState v₀ τ r r (ket g))
    (4 : ℝ) / 5 < (Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - ε) ^ 2 ∧
      (Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - ε) ^ 2 ≤
        ‖inner ℂ (qfsState v₀ τ r 0 (quantumStationary π)) Ψ_out‖ ^ 2 ∧
      ‖inner ℂ (qfsState v₀ τ r 0 (quantumStationary π)) Ψ_out‖ ^ 2 ≤
        measureProb Ψ_out (Finset.univ.filter fun p : QFSReg V τ r ↦
          p.1.1.2 = v₀ ∧ p.1.2 = 0 ∧ p.2.1 = false ∧ p.2.2 = qfsFlag r 0) := by
  intro hgpos hglt s Ψ_out
  have hfour_fifths := four_fifths_lt_sq_of_lt hε_lt
  have hamp_nn : 0 ≤ Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - ε := by
    linarith [Real.sqrt_nonneg ((4 : ℝ) / 5)]
  have hfwd := norm_inner_alg2Unitary_repaired_ge hirr hrev hpsd g v₀ hr hε_pos hε_le
    ht_pos ht hτ
  have hadj :
      ‖inner ℂ (qfsState v₀ τ r 0 (quantumStationary π)) Ψ_out‖ =
        ‖inner ℂ (qfsState v₀ τ r r (ket g))
          (applyMatrix (alg2Unitary P g v₀ s t τ : Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ)
            (qfsState v₀ τ r 0 (quantumStationary π)))‖ := by
    let U := alg2Unitary P g v₀ s t τ
    have h1 : inner ℂ (qfsState v₀ τ r 0 (quantumStationary π)) Ψ_out =
        inner ℂ (applyMatrix (U : Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ)
            (qfsState v₀ τ r 0 (quantumStationary π)))
          (qfsState v₀ τ r r (ket g)) := by
      have hu := inner_applyMatrix_unitary U
        (qfsState v₀ τ r 0 (quantumStationary π)) Ψ_out
      rw [← hu]
      congr 1
      dsimp only [Ψ_out, U]
      rw [← applyMatrix_mul, ← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one,
        applyMatrix_one]
    rw [h1, ← inner_conj_symm, RCLike.norm_conj]
  have hnorm_ge : Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - ε ≤
      ‖inner ℂ (qfsState v₀ τ r 0 (quantumStationary π)) Ψ_out‖ := by
    rw [hadj]; exact hfwd
  have hfid_ge : (Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - ε) ^ 2 ≤
      ‖inner ℂ (qfsState v₀ τ r 0 (quantumStationary π)) Ψ_out‖ ^ 2 :=
    pow_le_pow_left₀ hamp_nn hnorm_ge 2
  have hanc_ge :
      ‖inner ℂ (qfsState v₀ τ r 0 (quantumStationary π)) Ψ_out‖ ^ 2 ≤
        measureProb Ψ_out (Finset.univ.filter fun p : QFSReg V τ r ↦
          p.1.1.2 = v₀ ∧ p.1.2 = 0 ∧ p.2.1 = false ∧ p.2.2 = qfsFlag r 0) := by
    let Φ : EuclideanSpace ℂ (QFSReg V τ r) :=
      WithLp.toLp 2 fun p ↦
        if p.1.1.2 = v₀ ∧ p.1.2 = 0 ∧ p.2.1 = false ∧ p.2.2 = qfsFlag r 0 then Ψ_out.ofLp p else 0
    have hinner : inner ℂ (qfsState v₀ τ r 0 (quantumStationary π)) Ψ_out =
        inner ℂ (qfsState v₀ τ r 0 (quantumStationary π)) Φ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun ⟨⟨⟨x, y⟩, c⟩, ⟨b, γ⟩⟩ _ ↦ ?_
      by_cases h : y = v₀ ∧ c = 0 ∧ b = false ∧ γ = qfsFlag r 0
      · simp [Φ, h]
      · simp only [Φ, h, ↓reduceIte, zero_mul]
        have hq0 : (qfsState v₀ τ r 0 (quantumStationary π)).ofLp (((x, y), c), (b, γ)) = 0 := by
          simp only [qfsState_apply, ket_apply]
          push Not at h
          by_cases hy : y = v₀
          · by_cases hc : c = 0
            · by_cases hb : b = false
              · have hγ := h hy hc hb; simp [hγ]
              · simp [hb]
            · simp [hc]
          · simp [hy]
        change Ψ_out.ofLp (((x, y), c), (b, γ)) *
            star ((qfsState v₀ τ r 0 (quantumStationary π)).ofLp (((x, y), c), (b, γ))) = 0
        rw [hq0, star_zero, mul_zero]
    have hcs := norm_inner_le_norm (𝕜 := ℂ) (qfsState v₀ τ r 0 (quantumStationary π)) Φ
    have hnorm_π : ‖quantumStationary π‖ = 1 := by
      have hsq : ‖quantumStationary π‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        have ht : ∀ x : V, ‖(quantumStationary π).ofLp x‖ ^ 2 = (π x).toReal := by
          intro x
          rw [quantumStationary_apply, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt ENNReal.toReal_nonneg]
        simp_rw [ht]
        exact Cslib.Probability.PMF.sum_toReal π
      nlinarith [norm_nonneg (quantumStationary π)]
    rw [← hinner, norm_qfsState, hnorm_π, one_mul] at hcs
    have hnorm_Φ : ‖Φ‖ ^ 2 =
        measureProb Ψ_out (Finset.univ.filter fun p : QFSReg V τ r ↦
          p.1.1.2 = v₀ ∧ p.1.2 = 0 ∧ p.2.1 = false ∧ p.2.2 = qfsFlag r 0) := by
      rw [EuclideanSpace.norm_sq_eq]
      unfold measureProb
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hp : p.1.1.2 = v₀ ∧ p.1.2 = 0 ∧ p.2.1 = false ∧ p.2.2 = qfsFlag r 0 <;>
        simp [Φ, hp]
    rw [← hnorm_Φ]
    exact pow_le_pow_left₀ (norm_nonneg _) hcs 2
  exact ⟨hfour_fifths, hfid_ge, hanc_ge⟩

/-- **Theorem 3 via Lazy Walk `P.lazy` (`main.tex:138–140, 574–579`)**:
For any irreducible reversible Markov chain `P` (without requiring `IsPositiveSemidefinite P π`),
the reversed Algorithm 2 circuit on `P.lazy` prepares `|π⟩|ω_0⟩` from `|g⟩|ω_r⟩` with fidelity and
post-selection probability `> 4/5`. -/
theorem theorem_3_qsampling_lazy [Nontrivial V]
    {P : MarkovChain V} {π : PMF V}
    (hirr : IsIrreducible P) (hrev : P.IsReversible π)
    (g v₀ : V) {r : ℕ} (hr : 0 < r) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (hε_lt : ε < Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - Real.sqrt ((4 : ℝ) / 5))
    {t τ : ℕ} (ht_pos : 0 < t)
    (ht : 2 * maxHittingTime P.lazy π * Real.log (2 * (r : ℝ) / ε) ≤ (t : ℝ))
    (hτ : Real.sqrt (2 * (t : ℝ) * Real.log (8 * (r : ℝ) / ε)) ≤ ((2 ^ τ : ℕ) : ℝ)) :
    let hgpos : 0 < (π g).toReal := hirr.stationary_pos hrev.isStationary g
    let hglt : (π g).toReal < 1 := hirr.stationary_lt_one hrev.isStationary g
    let s := repairedParam π g hgpos hglt r
    let Ψ_out := applyMatrix (((alg2Unitary P.lazy g v₀ s t τ)⁻¹ :
      Matrix.unitaryGroup (QFSReg V τ r) ℂ) : Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ)
      (qfsState v₀ τ r r (ket g))
    (4 : ℝ) / 5 < (Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - ε) ^ 2 ∧
      (Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - ε) ^ 2 ≤
        ‖inner ℂ (qfsState v₀ τ r 0 (quantumStationary π)) Ψ_out‖ ^ 2 ∧
      ‖inner ℂ (qfsState v₀ τ r 0 (quantumStationary π)) Ψ_out‖ ^ 2 ≤
        measureProb Ψ_out (Finset.univ.filter fun p : QFSReg V τ r ↦
          p.1.1.2 = v₀ ∧ p.1.2 = 0 ∧ p.2.1 = false ∧ p.2.2 = qfsFlag r 0) :=
  theorem_3_qsampling hirr.lazy hrev.lazy (isPositiveSemidefinite_lazy hrev.isStationary)
    g v₀ hr hε_pos hε_le hε_lt ht_pos ht hτ

/-- **Theorem 3 Existential Packaging for every `r ≥ 11`**:
For every `r ≥ 11` and ANY `g ∈ V`, there exist `ε ∈ (0, 1]`, `t`, and `τ` such that the reversed
Algorithm 2 circuit prepares `|π⟩|ω_0⟩` from `|g⟩|ω_r⟩` with fidelity and post-selection
probability `> 4/5`, using `Θ(log(ε⁻¹) √HT)` controlled-`W` calls and `Θ(log log(ε⁻¹) + log √HT)`
ancillas. -/
theorem theorem_3_qsampling_of_ge_eleven [Nontrivial V]
    {P : MarkovChain V} {π : PMF V}
    (hirr : IsIrreducible P) (hrev : P.IsReversible π) (hpsd : IsPositiveSemidefinite P π)
    (g v₀ : V) {r : ℕ} (hr : 11 ≤ r) :
    let hgpos : 0 < (π g).toReal := hirr.stationary_pos hrev.isStationary g
    let hglt : (π g).toReal < 1 := hirr.stationary_lt_one hrev.isStationary g
    let s := repairedParam π g hgpos hglt r
    ∃ ε > 0, ε ≤ 1 ∧
      let t : ℕ := ⌈2 * maxHittingTime P π * Real.log (2 * (r : ℝ) / ε)⌉₊
      let Γ₂ : ℕ := ⌈Real.sqrt (2 * (t : ℝ) * Real.log (8 * (r : ℝ) / ε))⌉₊
      let τ : ℕ := Nat.clog 2 Γ₂
      let Ψ_out := applyMatrix (((alg2Unitary P g v₀ s t τ)⁻¹ :
        Matrix.unitaryGroup (QFSReg V τ r) ℂ) : Matrix (QFSReg V τ r) (QFSReg V τ r) ℂ)
        (qfsState v₀ τ r r (ket g))
      (4 : ℝ) / 5 < ‖inner ℂ (qfsState v₀ τ r 0 (quantumStationary π)) Ψ_out‖ ^ 2 ∧
        (alg2ControlledCalls r τ : ℝ) ≤
          2 * (r : ℝ) * (2 * Real.sqrt (2 * (t : ℝ) * Real.log (8 * (r : ℝ) / ε)) + 1) ∧
        alg2Ancillas r τ = Nat.clog 2 Γ₂ + 1 + r := by
  intro hgpos hglt s
  have hgap : 0 < Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - Real.sqrt ((4 : ℝ) / 5) :=
    sub_pos.mpr (sqrt_four_fifths_lt_cos_pow hr)
  let ε : ℝ := (Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - Real.sqrt ((4 : ℝ) / 5)) / 2
  have hε_pos : 0 < ε := half_pos hgap
  have hε_le : ε ≤ 1 := by
    have hcos_le := cos_pi_div_pow_le_one r
    dsimp [ε]
    linarith [Real.sqrt_nonneg ((4 : ℝ) / 5)]
  have hε_lt : ε < Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) - Real.sqrt ((4 : ℝ) / 5) := by
    dsimp [ε]; linarith
  have hcomp := theorem_2_complexity_bounds (by omega : 0 < r)
    (one_le_maxHittingTime hirr hrev) hε_pos hε_le
  rcases hcomp with ⟨ht_pos, ht_ge, _, hτ_ge, hcalls, hanc⟩
  have hthm3 := theorem_3_qsampling hirr hrev hpsd g v₀ (by omega : 0 < r) hε_pos hε_le hε_lt
    ht_pos ht_ge hτ_ge
  exact ⟨ε, hε_pos, hε_le, hthm3.1.trans_le hthm3.2.1, hcalls, hanc⟩

end Theorems2And3

end

end Papers.arxiv_2209_04162
