/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Gao, Nengkun Yu, "Sample optimal
   tomography of quantum Markov chains", arXiv:2209.02240, https://arxiv.org/abs/2209.02240,
   DOI: https://doi.org/10.1109/TIT.2025.3584694. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/


public import Papers.arxiv_2209_02240.KeylIBP

import Mathlib.MeasureTheory.Group.Integral

/-!
# Keyl Unbiased Quantum Tomography Estimator

This module defines the shifted Keyl estimator
`M̂(μ, U) = (1 / n) U diag(μ_r + d - 1 - 2 r) Uᴴ` (O'Donnell–Wright 2016) and proves its exact
operator-level and state-level unbiasedness `𝔼[M̂] = ρ` under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2209_02240.keylUnbiasedDiag` and `Papers.arxiv_2209_02240.keylUnbiasedEst`:
  shifted diagonal matrix and unbiased estimator `M̂(μ, U)`.

## Main results

* `Papers.arxiv_2209_02240.keyl_unbiased_operator_eq`: operator-level Keyl unbiasedness.
* `Papers.arxiv_2209_02240.keyl_unbiased_mean_eq`: `𝔼[M̂] = ρ` for every density matrix `ρ`.
-/

namespace Papers.arxiv_2209_02240

open Matrix ComplexOrder Cslib.Quantum TauCeti MeasureTheory
open scoped MatrixOrder BigOperators Kronecker ComplexConjugate

public section

section KeylUnbiased

/-- Shifted diagonal matrix `diag(μ_r + d - 1 - 2r)` for O'Donnell–Wright's unbiased Keyl
estimator. -/
def keylUnbiasedDiag {n : ℕ} (d : ℕ) (μ : n.Partition) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal fun r : Fin d =>
    ((partRowLen μ r : ℂ) + (d : ℂ) - 1 - 2 * (r.1 : ℂ))

/-- Formula for `keylUnbiasedDiag`. -/
theorem keylUnbiasedDiag_eq {n : ℕ} (d : ℕ) (μ : n.Partition) :
    keylUnbiasedDiag d μ = Matrix.diagonal fun r : Fin d =>
      ((partRowLen μ r : ℂ) + (d : ℂ) - 1 - 2 * (r.1 : ℂ)) := by rfl

/-- Unbiased Keyl estimator `M̂(μ, U) = (1 / n) · U · keylUnbiasedDiag d μ · Uᴴ`. -/
noncomputable def keylUnbiasedEst (n d : ℕ) (μ : n.Partition)
    (U : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  ((n : ℂ)⁻¹) • ((U : Matrix (Fin d) (Fin d) ℂ) * keylUnbiasedDiag d μ *
    (U : Matrix (Fin d) (Fin d) ℂ)ᴴ)

/-- Formula for `keylUnbiasedEst`. -/
theorem keylUnbiasedEst_eq (n d : ℕ) (μ : n.Partition) (U : Matrix.unitaryGroup (Fin d) ℂ) :
    keylUnbiasedEst n d μ U =
      ((n : ℂ)⁻¹) • ((U : Matrix (Fin d) (Fin d) ℂ) * keylUnbiasedDiag d μ *
        (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) := by rfl

private lemma continuous_unitaryGroup_conjTranspose (d : ℕ) :
    Continuous fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      (U : Matrix (Fin d) (Fin d) ℂ)ᴴ :=
  continuous_pi fun r => continuous_pi fun s =>
    continuous_star.comp
      ((continuous_apply r).comp ((continuous_apply s).comp continuous_subtype_val))

/-- Continuity of `U ↦ keylUnbiasedEst n d μ U`. -/
theorem continuous_keylUnbiasedEst (n d : ℕ) (μ : n.Partition) :
    Continuous (keylUnbiasedEst n d μ) :=
  (continuous_const : Continuous fun _ : Matrix.unitaryGroup (Fin d) ℂ =>
    ((n : ℂ)⁻¹)).smul ((continuous_subtype_val.mul continuous_const).mul
      (continuous_unitaryGroup_conjTranspose d))

/-- `keylUnbiasedEst n d μ U` is Hermitian. -/
theorem isHermitian_keylUnbiasedEst (n d : ℕ) (μ : n.Partition)
    (U : Matrix.unitaryGroup (Fin d) ℂ) :
    (keylUnbiasedEst n d μ U).IsHermitian := by
  have hd : (keylUnbiasedDiag d μ).IsHermitian := by
    ext r s
    simp only [conjTranspose_apply, keylUnbiasedDiag, Matrix.diagonal_apply]
    by_cases hrs : s = r
    · subst hrs; simp
    · have hsr : r ≠ s := Ne.symm hrs
      simp [hrs, hsr]
  have h1 : ((U : Matrix (Fin d) (Fin d) ℂ) * keylUnbiasedDiag d μ *
      (U : Matrix (Fin d) (Fin d) ℂ)ᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      hd.eq,
      Matrix.mul_assoc]
  rw [keylUnbiasedEst, Matrix.IsHermitian, conjTranspose_smul, h1.eq]
  simp

/-- **Operator-level Keyl unbiasedness identity**:
`∫_{U ∈ U(d)} (U · keylUnbiasedDiag d μ · Uᴴ)_{i,j} · K_μ(U) dU = P_μ · dπ(E_{j,i})`. -/
theorem keyl_unbiased_operator_eq {n d : ℕ} (μ : n.Partition) (hμ : μ.parts.card ≤ d)
    (i j : Fin d) (x y : Fin n → Fin d) :
    let _ : MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ) := borel _
    (∫ U : Matrix.unitaryGroup (Fin d) ℂ,
      ((U : Matrix (Fin d) (Fin d) ℂ) * keylUnbiasedDiag d μ *
        (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) i j *
      keylDensity n d μ hμ U x y ∂(unitaryHaarProb d)) =
    (youngProj n d μ * derivTensorPow (n := n) (Matrix.single j i (1 : ℂ))) x y := by
  let _ : MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ) := borel _
  have : BorelSpace (Matrix.unitaryGroup (Fin d) ℂ) := ⟨rfl⟩
  have hmeas_eq := unitaryHaarProb_eq d
  -- Step 1: prove the identity on the single-slater integrand g(U) = U^{⊗ n} P_μ (Uᴴ)^{⊗ n}
  let P := slaterProj n d μ hμ
  let g : Matrix.unitaryGroup (Fin d) ℂ → Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
    fun U => tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ) * P *
      (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ))ᴴ
  have hint_g : ∀ (M : Matrix (Fin d) (Fin d) ℂ) (N : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
      (u v : Fin n → Fin d),
      Integrable (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
        ((U : Matrix (Fin d) (Fin d) ℂ) * M * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) i j *
        (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ) * N *
          (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ))ᴴ) u v) (unitaryHaarProb d) := by
    intro M N u v
    rw [hmeas_eq]
    have hcU : Continuous fun U : Matrix.unitaryGroup (Fin d) ℂ =>
        (U : Matrix (Fin d) (Fin d) ℂ) := continuous_subtype_val
    have hcUh := continuous_unitaryGroup_conjTranspose d
    have hcT := continuous_tensorPowerState_unitary n d
    have hcTh : Continuous fun U : Matrix.unitaryGroup (Fin d) ℂ =>
        (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ))ᴴ :=
      continuous_pi fun r => continuous_pi fun s =>
        continuous_star.comp ((continuous_apply r).comp ((continuous_apply s).comp hcT))
    exact (((continuous_apply j).comp ((continuous_apply i).comp
        ((hcU.mul continuous_const).mul hcUh))).mul
      ((continuous_apply v).comp ((continuous_apply u).comp
        ((hcT.mul continuous_const).mul hcTh)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hg_core : ∀ u v : Fin n → Fin d,
      (∫ U : Matrix.unitaryGroup (Fin d) ℂ,
        ((U : Matrix (Fin d) (Fin d) ℂ) * keylUnbiasedDiag d μ *
          (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) i j * g U u v ∂(unitaryHaarProb d)) =
      ∫ U : Matrix.unitaryGroup (Fin d) ℂ,
        (g U * derivTensorPow (n := n) (Matrix.single j i (1 : ℂ))) u v ∂(unitaryHaarProb d) := by
    intro u v
    -- Pointwise completeness: ∑_{a,b} (U E_{b,a} Uᴴ)_{i,j} • (U E_{a,b} Uᴴ) = E_{j,i}
    have hcomp : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
        ∑ a : Fin d, ∑ b : Fin d,
          ((U : Matrix (Fin d) (Fin d) ℂ) * Matrix.single b a (1 : ℂ) *
            (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) i j •
          ((U : Matrix (Fin d) (Fin d) ℂ) * Matrix.single a b (1 : ℂ) *
            (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) =
        Matrix.single j i (1 : ℂ) := by
      intro U
      set U₀ : Matrix (Fin d) (Fin d) ℂ := (U : Matrix (Fin d) (Fin d) ℂ)
      have hUUh : U₀ * U₀ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
      ext k l
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
      have hent : ∀ (r s p q : Fin d),
          (U₀ * Matrix.single r s (1 : ℂ) * U₀ᴴ) p q = U₀ p r * U₀ᴴ s q := by
        intro r s p q
        simp only [Matrix.mul_apply, Matrix.single_apply]
        rw [Finset.sum_eq_single s]
        · rw [Finset.sum_eq_single r]
          · simp
          · intro w _ hw; simp [Ne.symm hw]
          · simp
        · intro w _ hw
          have h0 : ∑ z : Fin d, U₀ p z * (if r = z ∧ s = w then (1 : ℂ) else 0) = 0 :=
            Finset.sum_eq_zero fun z _ => by simp [Ne.symm hw]
          rw [h0, zero_mul]
        · simp
      simp_rw [hent]
      have hprod : ∑ a : Fin d, ∑ b : Fin d, U₀ i b * U₀ᴴ a j * (U₀ k a * U₀ᴴ b l) =
          (∑ a : Fin d, U₀ k a * U₀ᴴ a j) * (∑ b : Fin d, U₀ i b * U₀ᴴ b l) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [hprod]
      have h1 : ∑ a : Fin d, U₀ k a * U₀ᴴ a j = (U₀ * U₀ᴴ) k j := rfl
      have h2 : ∑ b : Fin d, U₀ i b * U₀ᴴ b l = (U₀ * U₀ᴴ) i l := rfl
      rw [h1, h2, hUUh, Matrix.one_apply, Matrix.one_apply]
      by_cases hkj : k = j
      · subst hkj; by_cases hil : i = l <;> simp [hil]
      · have hjk : j ≠ k := Ne.symm hkj
        by_cases hil : i = l <;> simp [hkj, hjk, hil]
    -- Lift to derivTensorPow and multiply on the left by g U
    have hpt_rhs : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
        (g U * derivTensorPow (n := n) (Matrix.single j i (1 : ℂ))) u v =
        ∑ a : Fin d, ∑ b : Fin d,
          ((U : Matrix (Fin d) (Fin d) ℂ) * Matrix.single b a (1 : ℂ) *
            (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) i j *
          (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ) *
            (P * derivTensorPow (n := n) (Matrix.single a b (1 : ℂ))) *
            (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ))ᴴ) u v := by
      intro U
      have hd : derivTensorPow (n := n) (Matrix.single j i (1 : ℂ)) =
          ∑ a : Fin d, ∑ b : Fin d,
            ((U : Matrix (Fin d) (Fin d) ℂ) * Matrix.single b a (1 : ℂ) *
              (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) i j •
            derivTensorPow (n := n) ((U : Matrix (Fin d) (Fin d) ℂ) * Matrix.single a b (1 : ℂ) *
              (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) := by
        rw [← hcomp U]
        have hlin : ∀ (s : Finset (Fin d)) (f : Fin d → Matrix (Fin d) (Fin d) ℂ),
            derivTensorPow (n := n) (∑ k ∈ s, f k) = ∑ k ∈ s, derivTensorPow (n := n) (f k) := by
          intro s f
          induction s using Finset.cons_induction with
          | empty => ext x y; simp [derivTensorPow_apply]
          | cons k s hk ih => rw [Finset.sum_cons, Finset.sum_cons, derivTensorPow_add, ih]
        rw [hlin]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hlin]
        refine Finset.sum_congr rfl fun b _ => derivTensorPow_smul _ _
      rw [hd]
      simp only [Finset.mul_sum, Matrix.mul_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      congr 1
      rw [← derivTensorPow_conj_tensorPowerState U (Matrix.single a b (1 : ℂ))]
      have hUhU : (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ))ᴴ *
          tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ) = 1 := by
        have hUu' : (U : Matrix (Fin d) (Fin d) ℂ)ᴴ * (U : Matrix (Fin d) (Fin d) ℂ) = 1 :=
          Matrix.mem_unitaryGroup_iff'.mp U.2
        rw [tensorPowerState_conjTranspose, tensorPowerState_mul, hUu', tensorPowerState_one]
      have hmul_eq : g U * (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ) *
            derivTensorPow (n := n) (Matrix.single a b 1) *
            (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ))ᴴ) =
          tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ) *
            (P * derivTensorPow (n := n) (Matrix.single a b 1)) *
            (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ))ᴴ := by
        simp only [g, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc ((tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ))ᴴ)
          (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ)), hUhU, Matrix.one_mul]
      rw [hmul_eq]
    simp_rw [hpt_rhs]
    rw [MeasureTheory.integral_finsetSum _ fun a _ =>
      MeasureTheory.integrable_finsetSum _ fun b _ => hint_g _ _ u v]
    have hsplit_ab : ∀ a : Fin d,
        (∫ U : Matrix.unitaryGroup (Fin d) ℂ, ∑ b : Fin d,
          ((U : Matrix (Fin d) (Fin d) ℂ) * Matrix.single b a (1 : ℂ) *
            (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) i j *
          (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ) *
            (P * derivTensorPow (n := n) (Matrix.single a b (1 : ℂ))) *
            (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ))ᴴ) u v ∂(unitaryHaarProb d)) =
        ∑ b : Fin d, ∫ U : Matrix.unitaryGroup (Fin d) ℂ,
          ((U : Matrix (Fin d) (Fin d) ℂ) * Matrix.single b a (1 : ℂ) *
            (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) i j *
          (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ) *
            (P * derivTensorPow (n := n) (Matrix.single a b (1 : ℂ))) *
            (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ))ᴴ) u v ∂(unitaryHaarProb d) :=
      fun a => MeasureTheory.integral_finsetSum _ fun b _ => hint_g _ _ u v
    simp_rw [hsplit_ab]
    -- Evaluate each (a, b) term by trichotomy (a < b, a = b, b < a)
    have hterm_ab : ∀ a b : Fin d,
        (∫ U : Matrix.unitaryGroup (Fin d) ℂ,
          ((U : Matrix (Fin d) (Fin d) ℂ) * Matrix.single b a (1 : ℂ) *
            (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) i j *
          (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ) *
            (P * derivTensorPow (n := n) (Matrix.single a b (1 : ℂ))) *
            (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ))ᴴ) u v ∂(unitaryHaarProb d)) =
        ∫ U : Matrix.unitaryGroup (Fin d) ℂ,
          ((U : Matrix (Fin d) (Fin d) ℂ) *
            (if a < b then Matrix.single a a (1 : ℂ) - Matrix.single b b (1 : ℂ)
              else if a = b then (partRowLen μ a : ℂ) • Matrix.single a a (1 : ℂ)
              else 0) *
            (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) i j * g U u v ∂(unitaryHaarProb d) := by
      intro a b
      rcases lt_trichotomy a b with hab | rfl | hba
      · simp only [hab, ↓reduceIte]
        have hibp := haar_ibp_single (ne_of_lt hab) (Matrix.single b a (1 : ℂ)) P i j u v
        have hcomm_ab : Matrix.single a b (1 : ℂ) * Matrix.single b a (1 : ℂ) -
            Matrix.single b a (1 : ℂ) * Matrix.single a b (1 : ℂ) =
            Matrix.single a a (1 : ℂ) - Matrix.single b b (1 : ℂ) := by
          ext r s
          simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.single_apply]
          have h1 : ∑ k : Fin d,
              (if a = r ∧ b = k then (1 : ℂ) else 0) * (if b = k ∧ a = s then 1 else 0) =
              if a = r ∧ a = s then 1 else 0 := by
            rw [Finset.sum_eq_single b]
            · by_cases hra : a = r <;> by_cases hsa : a = s <;> simp [hra, hsa]
            · intro k _ hk; simp [Ne.symm hk]
            · simp
          have h2 : ∑ k : Fin d,
              (if b = r ∧ a = k then (1 : ℂ) else 0) * (if a = k ∧ b = s then 1 else 0) =
              if b = r ∧ b = s then 1 else 0 := by
            rw [Finset.sum_eq_single a]
            · by_cases hrb : b = r <;> by_cases hsb : b = s <;> simp [hrb, hsb]
            · intro k _ hk; simp [Ne.symm hk]
            · simp
          rw [h1, h2]
        have hann : derivTensorPow (n := n) (Matrix.single a b (1 : ℂ)) * P = 0 :=
          derivTensorPow_single_lt_mul_slaterProj μ hμ hab
        rw [hcomm_ab, hann, zero_sub] at hibp
        have hneg : (∫ U : Matrix.unitaryGroup (Fin d) ℂ,
            ((U : Matrix (Fin d) (Fin d) ℂ) * Matrix.single b a (1 : ℂ) *
              (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) i j *
            (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ) *
              -(P * derivTensorPow (n := n) (Matrix.single a b (1 : ℂ))) *
              (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ))ᴴ) u v ∂(unitaryHaarProb d)) =
          -(∫ U : Matrix.unitaryGroup (Fin d) ℂ,
            ((U : Matrix (Fin d) (Fin d) ℂ) * Matrix.single b a (1 : ℂ) *
              (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) i j *
            (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ) *
              (P * derivTensorPow (n := n) (Matrix.single a b (1 : ℂ))) *
              (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ))ᴴ) u v ∂(unitaryHaarProb d)) := by
          rw [← MeasureTheory.integral_neg]
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
          simp
        rw [hneg] at hibp
        have hsub :
            (∫ U : Matrix.unitaryGroup (Fin d) ℂ,
              ((U : Matrix (Fin d) (Fin d) ℂ) *
                (Matrix.single a a (1 : ℂ) - Matrix.single b b (1 : ℂ)) *
                (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) i j * g U u v ∂(unitaryHaarProb d)) -
            (∫ U : Matrix.unitaryGroup (Fin d) ℂ,
              ((U : Matrix (Fin d) (Fin d) ℂ) * Matrix.single b a (1 : ℂ) *
                (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) i j *
              (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ) *
                (P * derivTensorPow (n := n) (Matrix.single a b (1 : ℂ))) *
                (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ))ᴴ) u v
              ∂(unitaryHaarProb d)) = 0 := by
          rw [sub_eq_add_neg]; exact hibp
        exact (sub_eq_zero.mp hsub).symm
      · simp only [lt_irrefl, ↓reduceIte]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
        rw [slaterProj_mul_derivTensorPow_single_diag μ hμ a]
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, g]
        ring
      · have hnotlt : ¬ a < b := not_lt_of_gt hba
        have hne : a ≠ b := ne_of_gt hba
        simp only [hnotlt, hne, ↓reduceIte]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
        rw [slaterProj_mul_derivTensorPow_single_gt μ hμ hba]
        simp
    simp_rw [hterm_ab]
    have hsum_in : ∀ a : Fin d,
        (∑ b : Fin d, ∫ U : Matrix.unitaryGroup (Fin d) ℂ,
          ((U : Matrix (Fin d) (Fin d) ℂ) *
            (if a < b then Matrix.single a a (1 : ℂ) - Matrix.single b b (1 : ℂ)
              else if a = b then (partRowLen μ a : ℂ) • Matrix.single a a (1 : ℂ)
              else 0) *
            (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) i j * g U u v ∂(unitaryHaarProb d)) =
        ∫ U : Matrix.unitaryGroup (Fin d) ℂ, ∑ b : Fin d,
          ((U : Matrix (Fin d) (Fin d) ℂ) *
            (if a < b then Matrix.single a a (1 : ℂ) - Matrix.single b b (1 : ℂ)
              else if a = b then (partRowLen μ a : ℂ) • Matrix.single a a (1 : ℂ)
              else 0) *
            (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) i j * g U u v ∂(unitaryHaarProb d) :=
      fun a => (MeasureTheory.integral_finsetSum _ fun b _ => hint_g _ _ u v).symm
    -- Combine inner sum over b first, then outer sum over a
    symm
    calc ∑ a : Fin d, ∑ b : Fin d, ∫ U : Matrix.unitaryGroup (Fin d) ℂ,
            ((U : Matrix (Fin d) (Fin d) ℂ) *
              (if a < b then Matrix.single a a (1 : ℂ) - Matrix.single b b (1 : ℂ)
                else if a = b then (partRowLen μ a : ℂ) • Matrix.single a a (1 : ℂ)
                else 0) *
              (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) i j * g U u v ∂(unitaryHaarProb d)
        = ∑ a : Fin d, ∫ U : Matrix.unitaryGroup (Fin d) ℂ, ∑ b : Fin d,
            ((U : Matrix (Fin d) (Fin d) ℂ) *
              (if a < b then Matrix.single a a (1 : ℂ) - Matrix.single b b (1 : ℂ)
                else if a = b then (partRowLen μ a : ℂ) • Matrix.single a a (1 : ℂ)
                else 0) *
              (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) i j * g U u v ∂(unitaryHaarProb d) :=
          Finset.sum_congr rfl fun a _ => hsum_in a
      _ = ∫ U : Matrix.unitaryGroup (Fin d) ℂ, ∑ a : Fin d, ∑ b : Fin d,
            ((U : Matrix (Fin d) (Fin d) ℂ) *
              (if a < b then Matrix.single a a (1 : ℂ) - Matrix.single b b (1 : ℂ)
                else if a = b then (partRowLen μ a : ℂ) • Matrix.single a a (1 : ℂ)
                else 0) *
              (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) i j * g U u v ∂(unitaryHaarProb d) :=
          (MeasureTheory.integral_finsetSum _ fun a _ =>
            MeasureTheory.integrable_finsetSum _ fun b _ => hint_g _ _ u v).symm
      _ = ∫ U : Matrix.unitaryGroup (Fin d) ℂ,
            ((U : Matrix (Fin d) (Fin d) ℂ) * keylUnbiasedDiag d μ *
              (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) i j * g U u v ∂(unitaryHaarProb d) := by
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
          have hdiag_sum :
              ∑ a : Fin d, ∑ b : Fin d,
                (if a < b then Matrix.single a a (1 : ℂ) - Matrix.single b b (1 : ℂ)
                  else if a = b then (partRowLen μ a : ℂ) • Matrix.single a a (1 : ℂ)
                  else 0) = keylUnbiasedDiag d μ := by
            ext r s
            simp only [Matrix.sum_apply, keylUnbiasedDiag, Matrix.diagonal_apply]
            by_cases hrs : r = s
            · subst hrs
              have hval : ∀ a b : Fin d,
                  (if a < b then Matrix.single a a (1 : ℂ) - Matrix.single b b (1 : ℂ)
                    else if a = b then (partRowLen μ a : ℂ) • Matrix.single a a (1 : ℂ)
                    else 0) r r =
                  (if a = r ∧ r < b then (1 : ℂ) else 0) -
                    (if b = r ∧ a < r then (1 : ℂ) else 0) +
                    (if a = r ∧ b = r then (partRowLen μ r : ℂ) else 0) := by
                intro a b
                by_cases h1 : a < b
                · have hne : a ≠ b := ne_of_lt h1
                  by_cases har : a = r <;> by_cases hbr : b = r
                  · exact absurd (har.trans hbr.symm) hne
                  · subst har; simp [h1, hbr]
                  · subst hbr; simp [h1, har]
                  · simp [h1, har, hbr]
                · by_cases h2 : a = b
                  · subst h2
                    by_cases har : a = r
                    · subst har; simp
                    · simp [har]
                  · have hnot1 : ¬ (a = r ∧ r < b) := fun ⟨har, hrb⟩ => h1 (har ▸ hrb)
                    have hnot2 : ¬ (b = r ∧ a < r) := fun ⟨hbr, har⟩ => h1 (hbr ▸ har)
                    have hnot3 : ¬ (a = r ∧ b = r) := fun ⟨har, hbr⟩ => h2 (har.trans hbr.symm)
                    simp [h1, h2, hnot1, hnot2, hnot3]
              simp_rw [hval, Finset.sum_add_distrib, Finset.sum_sub_distrib]
              have hgt : (∑ a : Fin d, ∑ b : Fin d, if a = r ∧ r < b then (1 : ℂ) else 0) =
                  ((d : ℂ) - 1 - (r.1 : ℂ)) := by
                rw [Finset.sum_eq_single r]
                · simp only [true_and, Finset.sum_boole]
                  have hcard : (Finset.univ.filter fun b : Fin d => r < b).card + (r.1 + 1) =
                    d := by
                    have h1 : (Finset.univ.filter fun b : Fin d => r < b).card +
                        (Finset.univ.filter fun b : Fin d => b ≤ r).card = d := by
                      have h := Finset.card_filter_add_card_filter_not
                        (s := (Finset.univ : Finset (Fin d))) (p := fun b : Fin d => r < b)
                      simpa [not_lt] using h
                    have h2 : (Finset.univ.filter fun b : Fin d => b ≤ r).card = r.1 + 1 := by
                      have heq : (Finset.univ.filter fun b : Fin d => b ≤ r) =
                          (Finset.range (r.1 + 1)).attach.image
                            (fun k => ⟨k.1, lt_of_lt_of_le (Finset.mem_range.mp k.2) r.2⟩) := by
                        ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                          Finset.mem_image, Finset.mem_attach, Subtype.exists, Finset.mem_range]
                        constructor
                        · intro hb; exact ⟨b.1, Nat.lt_succ_of_le hb, Fin.ext rfl⟩
                        · rintro ⟨k, hk, hkb⟩
                          have : b.1 = k := congrArg Fin.val hkb.symm
                          exact Nat.le_of_lt_succ (this ▸ hk)
                      rw [heq, Finset.card_image_of_injective _ (fun a b h => by
                        apply Subtype.ext; exact congrArg Fin.val h), Finset.card_attach,
                        Finset.card_range]
                    omega
                  have hcast : (((Finset.univ.filter fun b : Fin d => r < b).card : ℕ) : ℂ) +
                      ((r.1 : ℂ) + 1) = (d : ℂ) := by exact_mod_cast hcard
                  linear_combination hcast
                · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by simp [ha]
                · simp
              have hlt : (∑ a : Fin d, ∑ b : Fin d, if b = r ∧ a < r then (1 : ℂ) else 0) =
                  (r.1 : ℂ) := by
                rw [Finset.sum_comm, Finset.sum_eq_single r]
                · simp only [true_and, Finset.sum_boole]
                  have hcard : (Finset.univ.filter fun a : Fin d => a < r).card = r.1 := by
                    have heq : (Finset.univ.filter fun a : Fin d => a < r) =
                        (Finset.range r.1).attach.image
                          (fun k => ⟨k.1, lt_trans (Finset.mem_range.mp k.2) r.2⟩) := by
                      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                        Finset.mem_image, Finset.mem_attach, Subtype.exists, Finset.mem_range]
                      constructor
                      · intro ha; exact ⟨a.1, ha, Fin.ext rfl⟩
                      · rintro ⟨k, hk, hka⟩
                        have : a.1 = k := congrArg Fin.val hka.symm
                        exact Fin.lt_def.mpr (this ▸ hk)
                    rw [heq, Finset.card_image_of_injective _ (fun a b h => by
                      apply Subtype.ext; exact congrArg Fin.val h), Finset.card_attach,
                      Finset.card_range]
                  exact_mod_cast hcard
                · intro b _ hb; exact Finset.sum_eq_zero fun a _ => by simp [hb]
                · simp
              have heq_r : (∑ a : Fin d, ∑ b : Fin d,
                  if a = r ∧ b = r then (partRowLen μ r : ℂ) else 0) = (partRowLen μ r : ℂ) := by
                rw [Finset.sum_eq_single r]
                · rw [Finset.sum_eq_single r]
                  · simp
                  · intro b _ hb; simp [hb]
                  · simp
                · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by simp [ha]
                · simp
              rw [hgt, hlt, heq_r]; simp; ring
            · simp only [hrs, ↓reduceIte]
              refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
              have hdisj : ∀ c : Fin d, ¬ (c = r ∧ c = s) :=
                fun c ⟨h1, h2⟩ => hrs (h1.symm.trans h2)
              split_ifs <;> simp [hdisj]
          rw [← hdiag_sum]
          simp only [Finset.mul_sum, Finset.sum_mul, Matrix.sum_apply]
  -- Step 2: average over π ∈ S_n and scale by (f^μ d_μ / n!) to get keylDensity and youngProj
  set coeffμ : ℂ := ((spechtDim μ * weylDim d μ : ℕ) : ℂ) / (n.factorial : ℂ)
  have hkd : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
      keylDensity n d μ hμ U =
        coeffμ • ∑ π : Equiv.Perm (Fin n),
          permTensorMatrix n d π * g U * (permTensorMatrix n d π)ᴴ := fun U => by
    simp only [keylDensity_eq, coeffμ, g, P, conjTranspose_mul, Matrix.mul_assoc]
  have hstep1 : (∫ U : Matrix.unitaryGroup (Fin d) ℂ,
        ((U : Matrix (Fin d) (Fin d) ℂ) * keylUnbiasedDiag d μ *
          (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) i j *
        keylDensity n d μ hμ U x y ∂(unitaryHaarProb d)) =
      coeffμ * ∑ π : Equiv.Perm (Fin n),
        ∫ U : Matrix.unitaryGroup (Fin d) ℂ,
          ((U : Matrix (Fin d) (Fin d) ℂ) * keylUnbiasedDiag d μ *
            (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) i j *
          g U (fun k => x (π k)) (fun k => y (π k)) ∂(unitaryHaarProb d) := by
    have hpt : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
        ((U : Matrix (Fin d) (Fin d) ℂ) * keylUnbiasedDiag d μ *
          (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) i j * keylDensity n d μ hμ U x y =
        coeffμ * ∑ π : Equiv.Perm (Fin n),
          ((U : Matrix (Fin d) (Fin d) ℂ) * keylUnbiasedDiag d μ *
            (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) i j *
          g U (fun k => x (π k)) (fun k => y (π k)) := by
      intro U
      rw [hkd U]
      simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [mul_left_comm]
      congr 1
      congr 1
      rw [Matrix.mul_apply, Finset.sum_eq_single (fun k => y (π k))]
      · rw [Matrix.mul_apply, Finset.sum_eq_single (fun k => x (π k))]
        · simp [permTensorMatrix_apply]
        · intro z _ hz
          have hne : x ≠ fun k => z (π.symm k) := by
            intro h; apply hz; funext k; rw [h]; simp
          simp [permTensorMatrix_apply, hne]
        · simp
      · intro z _ hz
        have hne' : y ≠ fun k => z (π.symm k) := fun h => hz (by funext k; rw [h]; simp)
        simp [permTensorMatrix_apply, hne']
      · simp
    simp_rw [hpt]
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_finsetSum _ fun π _ => hint_g _ _ _ _]
  rw [hstep1]
  simp_rw [hg_core]
  -- Pull ∑_π and coeffμ back inside the integral and use keylOp_eq_youngProj!
  have hint_gD : ∀ u v : Fin n → Fin d,
      Integrable (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
        (g U * derivTensorPow (n := n) (Matrix.single j i (1 : ℂ))) u v) (unitaryHaarProb d) := by
    intro u v
    rw [hmeas_eq]
    have hcT := continuous_tensorPowerState_unitary n d
    have hcTh : Continuous fun U : Matrix.unitaryGroup (Fin d) ℂ =>
        (tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ))ᴴ :=
      continuous_pi fun r => continuous_pi fun s =>
        continuous_star.comp ((continuous_apply r).comp ((continuous_apply s).comp hcT))
    exact ((continuous_apply v).comp ((continuous_apply u).comp
      (((hcT.mul continuous_const).mul hcTh).mul continuous_const))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← MeasureTheory.integral_finsetSum _ fun π _ => hint_gD _ _,
    ← MeasureTheory.integral_const_mul]
  have hcombine : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
      coeffμ * ∑ π : Equiv.Perm (Fin n),
        (g U * derivTensorPow (n := n) (Matrix.single j i (1 : ℂ)))
          (fun k => x (π k)) (fun k => y (π k)) =
      (keylDensity n d μ hμ U * derivTensorPow (n := n) (Matrix.single j i (1 : ℂ))) x y := by
    intro U
    rw [hkd U]
    simp only [Matrix.smul_mul, Finset.sum_mul, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun π _ => ?_
    have hcomm := commute_permTensorMatrix_derivTensorPow π⁻¹ (Matrix.single j i (1 : ℂ))
    have h1 : permTensorMatrix n d π * g U * (permTensorMatrix n d π)ᴴ *
          derivTensorPow (n := n) (Matrix.single j i (1 : ℂ)) =
        permTensorMatrix n d π * (g U * derivTensorPow (n := n) (Matrix.single j i (1 : ℂ))) *
          (permTensorMatrix n d π)ᴴ := by
      simp only [permTensorMatrix_conjTranspose, Matrix.mul_assoc, hcomm]
    symm
    rw [h1, Matrix.mul_apply, Finset.sum_eq_single (fun k => y (π k))]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (fun k => x (π k))]
      · simp [permTensorMatrix_apply]
      · intro z _ hz
        have hne : x ≠ fun k => z (π.symm k) := by
          intro h; apply hz; funext k; rw [h]; simp
        simp [permTensorMatrix_apply, hne]
      · simp
    · intro z _ hz
      have hne' : y ≠ fun k => z (π.symm k) := fun h => hz (by funext k; rw [h]; simp)
      simp [permTensorMatrix_apply, hne']
    · simp
  simp_rw [hcombine]
  have hint_kd : ∀ a b : Fin n → Fin d,
      Integrable (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
        keylDensity n d μ hμ U a b) (unitaryHaarProb d) := by
    intro a b
    rw [hmeas_eq]
    exact ((continuous_apply b).comp ((continuous_apply a).comp
      (continuous_keylDensity n d μ hμ))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmul_int : (∫ U : Matrix.unitaryGroup (Fin d) ℂ,
      (keylDensity n d μ hμ U * derivTensorPow (n := n) (Matrix.single j i (1 : ℂ))) x y
      ∂(unitaryHaarProb d)) =
    (keylOp n d μ hμ * derivTensorPow (n := n) (Matrix.single j i (1 : ℂ))) x y := by
    simp only [Matrix.mul_apply]
    rw [MeasureTheory.integral_finsetSum _ fun z _ => (hint_kd x z).mul_const _]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [MeasureTheory.integral_mul_const, ← keylOp_apply]
  rw [hmul_int, keylOp_eq_youngProj]

/-- **Unbiasedness of the Keyl estimator**: for `1 ≤ n` and any density matrix `ρ`,
`𝔼[M̂(μ, U)] = ρ`. -/
theorem keyl_unbiased_mean_eq {n d : ℕ} (hn : 1 ≤ n) {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : IsDensityMatrix ρ) (i j : Fin d) :
    let _ : MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ) := borel _
    (∑ μ : {μ : n.Partition // μ.parts.card ≤ d},
      ∫ U : Matrix.unitaryGroup (Fin d) ℂ,
        keylUnbiasedEst n d μ.1 U i j *
        (keylDensity n d μ.1 μ.2 U * tensorPowerState n ρ).trace ∂(unitaryHaarProb d)) = ρ i j := by
  let _ : MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ) := borel _
  have : BorelSpace (Matrix.unitaryGroup (Fin d) ℂ) := ⟨rfl⟩
  have hmeas_eq := unitaryHaarProb_eq d
  have hterm : ∀ μ : {μ : n.Partition // μ.parts.card ≤ d},
      (∫ U : Matrix.unitaryGroup (Fin d) ℂ,
        keylUnbiasedEst n d μ.1 U i j *
        (keylDensity n d μ.1 μ.2 U * tensorPowerState n ρ).trace ∂(unitaryHaarProb d)) =
      (n : ℂ)⁻¹ * (youngProj n d μ.1 * derivTensorPow (n := n) (Matrix.single j i 1) *
        tensorPowerState n ρ).trace := by
    intro μ
    have hint_xy : ∀ x y : Fin n → Fin d,
        Integrable (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
          ((U : Matrix (Fin d) (Fin d) ℂ) * keylUnbiasedDiag d μ.1 *
            (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) i j *
          keylDensity n d μ.1 μ.2 U x y) (unitaryHaarProb d) := by
      intro x y
      rw [hmeas_eq]
      have hcU : Continuous fun U : Matrix.unitaryGroup (Fin d) ℂ =>
          (U : Matrix (Fin d) (Fin d) ℂ) := continuous_subtype_val
      have hcUh := continuous_unitaryGroup_conjTranspose d
      exact (((continuous_apply j).comp ((continuous_apply i).comp
          ((hcU.mul continuous_const).mul hcUh))).mul
        ((continuous_apply y).comp ((continuous_apply x).comp
          (continuous_keylDensity n d μ.1 μ.2)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hpt : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
        keylUnbiasedEst n d μ.1 U i j *
          (keylDensity n d μ.1 μ.2 U * tensorPowerState n ρ).trace =
        (n : ℂ)⁻¹ * ∑ x : Fin n → Fin d, ∑ y : Fin n → Fin d,
          (((U : Matrix (Fin d) (Fin d) ℂ) * keylUnbiasedDiag d μ.1 *
            (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) i j *
          keylDensity n d μ.1 μ.2 U x y) * tensorPowerState n ρ y x := by
      intro U
      have htr : (keylDensity n d μ.1 μ.2 U * tensorPowerState n ρ).trace =
          ∑ x : Fin n → Fin d, ∑ y : Fin n → Fin d,
            keylDensity n d μ.1 μ.2 U x y * tensorPowerState n ρ y x := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      rw [keylUnbiasedEst, Matrix.smul_apply, smul_eq_mul, htr, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    simp_rw [hpt]
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_finsetSum _ fun x _ =>
        MeasureTheory.integrable_finsetSum _ fun y _ => (hint_xy x y).mul_const _]
    congr 1
    have htr_r : (youngProj n d μ.1 * derivTensorPow (n := n) (Matrix.single j i 1) *
          tensorPowerState n ρ).trace =
        ∑ x : Fin n → Fin d, ∑ y : Fin n → Fin d,
          (youngProj n d μ.1 * derivTensorPow (n := n) (Matrix.single j i 1)) x y *
            tensorPowerState n ρ y x := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [htr_r]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [MeasureTheory.integral_finsetSum _ fun y _ => (hint_xy x y).mul_const _]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [MeasureTheory.integral_mul_const, keyl_unbiased_operator_eq μ.1 μ.2 i j x y]
  simp_rw [hterm, ← Finset.mul_sum, ← trace_sum, ← Finset.sum_mul,
    sum_youngProj_subtype_eq_one, Matrix.one_mul, trace_derivTensorPow_mul_tensorPowerState _ hρ]
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · simp
  · intro k _ hk
    exact Finset.sum_eq_zero fun l _ => by simp [Ne.symm hk]
  · simp

end KeylUnbiased


end

end Papers.arxiv_2209_02240
