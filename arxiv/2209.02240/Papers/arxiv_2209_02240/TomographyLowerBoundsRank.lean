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


public import Papers.arxiv_2209_02240.TomographyRankPacking

import CslibFrontier.Foundations.Quantum.DensityMatrix.Holevo
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# General Rank-`≤ r` Infidelity Lower Bound for Quantum Tomography (Lemma 2.2)

This module proves the general rank-`≤ r` infidelity lower bound `n ≥ Ω(d r / δ)` of Lemma 2.2
(`HHJ`, Haah–Harrow–Ji–Wu–Yu 2016) unconditionally under standard Lean axioms, combining:

* Case `20 * r ≥ d`: isometric embedding of `hhj_lower_infidelity_fullRank` (or
  `two_pure_state_infidelity_lower` for `r = 1`).
* Case `20 * r < d`: `r`-tuple pure-state mixture packing with Markov orthogonality filtering,
  Gilbert–Varshamov packing, `Cslib.Quantum.holevoInformation_kraus_le` +
  `vonNeumannEntropy_subadditivity`, and `symmetric_pure_mixture_entropy_le`.

## Main results

* `Papers.arxiv_2209_02240.lemma_2_2_hhj_lower_infidelity`: `Ω(d r / δ)` rank-`≤ r`
  infidelity lower bound.
-/

namespace Papers.arxiv_2209_02240

open Matrix ComplexOrder Cslib.Quantum Cslib.Probability.PMF
open scoped MatrixOrder BigOperators Kronecker ComplexConjugate

public section

section RankRLowerBound

/-- Holevo upper bound via classical-quantum dilation, multipartite subadditivity, and the Dicke
symmetric-subspace entropy bound. -/
private theorem rankR_holevo_upper {d r n M : ℕ} (hr1 : 1 ≤ r) (hratio : 20 * r < d)
    (hM_ge : 2 ≤ M) {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1)
    (ψOf : Fin M → Fin r → EuclideanSpace ℂ (Fin d))
    (hψ_norm : ∀ a j, ‖ψOf a j‖ = 1)
    (hψ_zero : ∀ a j, ‖ψOf a j ⟨j.1, by omega⟩‖ ^ 2 = 1 - α ^ 2)
    (hψ_tail : ∀ a j, ∑ b : Fin (d - r), ‖ψOf a j ⟨r + b.1, by omega⟩‖ ^ 2 = α ^ 2)
    (hψ_supp : ∀ a j (y : Fin d), y.1 ≠ j.1 → ¬ r ≤ y.1 → ψOf a j y = 0) :
    let m : ℕ := d - r
    let ρ : Fin M → Matrix (Fin d) (Fin d) ℂ :=
      fun a => ((1 : ℝ) / (r : ℝ)) • ∑ j : Fin r, pureState (ψOf a j)
    let _ : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
    let p : PMF (Fin M) := uniformOfFintype (Fin M)
    Real.log 2 * holevoInformation p (fun a => tensorPowerState n (ρ a)) ≤
      (r : ℝ) + (n : ℝ) * α ^ 2 + ((r : ℝ) * (m : ℝ) + (n : ℝ) * α ^ 2) * (1 / 10000) +
        ((n : ℝ) * α ^ 2) * Real.log 10000 := by
  classical
  let m : ℕ := d - r
  have hm_pos : 1 ≤ m := by omega
  let ρ : Fin M → Matrix (Fin d) (Fin d) ℂ :=
    fun a => ((1 : ℝ) / (r : ℝ)) • ∑ j : Fin r, pureState (ψOf a j)
  let _ : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
  let p : PMF (Fin M) := uniformOfFintype (Fin M)
  let pureCopy : Fin M → (Fin n → Fin r) → Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
    fun a f => Matrix.of fun x y => ∏ i : Fin n, pureState (ψOf a (f i)) (x i) (y i)
  have hpureCopy_dens : ∀ a f, IsDensityMatrix (pureCopy a f) := by
    intro a f
    let vec : EuclideanSpace ℂ (Fin n → Fin d) :=
      WithLp.toLp 2 fun x => ∏ i : Fin n, ψOf a (f i) (x i)
    have hvec_norm : ‖vec‖ = 1 := by
      have hsq : ‖vec‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [vec, norm_prod]
        simp_rw [← Finset.prod_pow]
        rw [← Fintype.prod_sum (fun i x => ‖ψOf a (f i) x‖ ^ 2)]
        refine Finset.prod_eq_one fun i _ => ?_
        have h1 := EuclideanSpace.norm_sq_eq (ψOf a (f i))
        rw [hψ_norm a (f i), one_pow] at h1
        exact h1.symm
      nlinarith [norm_nonneg vec]
    have heq : pureCopy a f = pureState vec := by
      ext x y
      simp only [pureCopy, of_apply, pureState_apply, vec, star_prod, ← Finset.prod_mul_distrib]
    rw [heq]; exact isDensityMatrix_pureState hvec_norm
  have hρn_eq : ∀ a : Fin M,
      tensorPowerState n (ρ a) =
        (((1 : ℝ) / ((r : ℝ) ^ n))) • ∑ f : Fin n → Fin r, pureCopy a f := by
    intro a
    ext x y
    simp only [tensorPowerState_apply, ρ, Matrix.smul_apply, Matrix.sum_apply, Complex.real_smul,
      pureCopy, of_apply]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Fintype.prod_sum]
    congr 1
    simp [one_div, inv_pow]
  let σDil : Fin M → Matrix ((Fin n → Fin r) × (Fin n → Fin d))
      ((Fin n → Fin r) × (Fin n → Fin d)) ℂ := fun a =>
    Matrix.of fun p₁ p₂ =>
      if p₁.1 = p₂.1 then (((1 : ℝ) / ((r : ℝ) ^ n) : ℝ) : ℂ) * pureCopy a p₁.1 p₁.2 p₂.2 else 0
  have hσDil_dens : ∀ a : Fin M, IsDensityMatrix (σDil a) := by
    intro a
    have hsum_blk : σDil a = ∑ f : Fin n → Fin r,
        ((1 : ℝ) / ((r : ℝ) ^ n)) •
          (Matrix.diagonal (fun f' : Fin n → Fin r => if f' = f then (1 : ℂ) else 0) ⊗ₖ
            pureCopy a f) := by
      ext ⟨f₁, x₁⟩ ⟨f₂, x₂⟩
      simp only [σDil, of_apply, Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply,
        Matrix.diagonal_apply, Complex.real_smul]
      by_cases h : f₁ = f₂
      · subst h
        rw [Finset.sum_eq_single f₁]
        · simp
        · intro f _ hf; simp [Ne.symm hf]
        · simp
      · simp only [h, ↓reduceIte]
        exact (Finset.sum_eq_zero fun f _ => by
          by_cases hf : f₁ = f <;> simp).symm
    rw [hsum_blk]
    refine ⟨posSemidef_sum _ fun f _ => ?_, ?_⟩
    · refine Matrix.PosSemidef.smul ?_ (by positivity)
      have hdiag_psd : (Matrix.diagonal fun f' : Fin n → Fin r =>
          if f' = f then (1 : ℂ) else 0).PosSemidef := by
        rw [Matrix.posSemidef_diagonal_iff]; intro f'; split_ifs <;> simp
      exact hdiag_psd.kronecker (hpureCopy_dens a f).posSemidef
    · simp only [trace_sum, trace_smul, trace_kronecker, (hpureCopy_dens a _).trace_eq_one,
        mul_one, Complex.real_smul]
      have h1 : ∀ f : Fin n → Fin r,
          (Matrix.diagonal fun f' : Fin n →
            Fin r => if f' = f then (1 : ℂ) else 0).trace = 1 := by
        intro f; simp [Matrix.trace, Matrix.diag_apply]
      simp_rw [h1, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
      have hrn : ((r : ℂ) ^ n) ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (by omega))
      push_cast; field_simp [hrn]
  let K : (Fin n → Fin r) → Matrix (Fin n → Fin d) ((Fin n → Fin r) × (Fin n → Fin d)) ℂ :=
    fun f => Matrix.of fun x p => if p.1 = f ∧ p.2 = x then 1 else 0
  have hK_sum : ∑ f : Fin n → Fin r, (K f)ᴴ * K f = 1 := by
    ext ⟨f₁, x₁⟩ ⟨f₂, x₂⟩
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, K, of_apply,
      Matrix.one_apply, Prod.mk.injEq]
    rw [Finset.sum_eq_single f₁]
    · rw [Finset.sum_eq_single x₁]
      · by_cases h1 : f₂ = f₁
        · subst h1
          by_cases h2 : x₂ = x₁
          · subst h2; simp
          · simp [h2, Ne.symm h2]
        · simp [h1, Ne.symm h1]
      · intro x _ hx; simp [Ne.symm hx]
      · simp
    · intro f _ hf
      exact Finset.sum_eq_zero fun x _ => by simp [Ne.symm hf]
    · simp
  have hK_apply : ∀ a : Fin M, ∑ f : Fin n → Fin r, K f * σDil a * (K f)ᴴ =
      tensorPowerState n (ρ a) := by
    intro a
    rw [hρn_eq a]
    ext x y
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, K, σDil, of_apply,
      Matrix.smul_apply, Complex.real_smul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.sum_eq_single (f, y)]
    · rw [Finset.sum_eq_single (f, x)]
      · simp
      · rintro ⟨f', x'⟩ _ hne
        have : ¬ (f' = f ∧ x' = x) := fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2)
        simp [this]
      · simp
    · rintro ⟨f', y'⟩ _ hne
      have : ¬ (f' = f ∧ y' = y) := fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2)
      simp [this]
    · simp
  have hdpi : holevoInformation p (fun a => tensorPowerState n (ρ a)) ≤
      holevoInformation p σDil := by
    have h := holevoInformation_kraus_le Finset.univ K hK_sum p hσDil_dens
    simpa only [hK_apply] using h
  have hsum_p1 : ∑ a : Fin M, (p a).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top _ _)]
    have hts := p.tsum_coe; rw [tsum_fintype] at hts; rw [hts, ENNReal.toReal_one]
  have hσ_ent : ∀ a : Fin M, vonNeumannEntropy (σDil a) = (n : ℝ) * Real.logb 2 (r : ℝ) := by
    intro a
    rw [rankR_block_diagonal_entropy hr1 (pureCopy a) (hpureCopy_dens a)]
    have h0 : ∀ f, vonNeumannEntropy (pureCopy a f) = 0 := by
      intro f
      let vec : EuclideanSpace ℂ (Fin n → Fin d) :=
        WithLp.toLp 2 fun x => ∏ i : Fin n, ψOf a (f i) (x i)
      have hvec_norm : ‖vec‖ = 1 := by
        have hsq : ‖vec‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp only [vec, norm_prod]
          simp_rw [← Finset.prod_pow]
          rw [← Fintype.prod_sum (fun i x => ‖ψOf a (f i) x‖ ^ 2)]
          refine Finset.prod_eq_one fun i _ => ?_
          have h1 := EuclideanSpace.norm_sq_eq (ψOf a (f i))
          rw [hψ_norm a (f i), one_pow] at h1; exact h1.symm
        nlinarith [norm_nonneg vec]
      have heq : pureCopy a f = pureState vec := by
        ext x y; simp [pureCopy, pureState_apply, vec, star_prod, ← Finset.prod_mul_distrib]
      rw [heq, vonNeumannEntropy_pureState hvec_norm]
    simp [h0]
  let avgCopy : (Fin n → Fin r) → Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
    fun f => ∑ a : Fin M, (p a).toReal • pureCopy a f
  have havgCopy_dens : ∀ f, IsDensityMatrix (avgCopy f) := fun f => by
    refine ⟨posSemidef_sum _ fun a _ =>
      (hpureCopy_dens a f).posSemidef.smul ENNReal.toReal_nonneg, ?_⟩
    simp only [avgCopy, trace_sum, trace_smul]
    have h1 : ∀ a, (p a).toReal • (pureCopy a f).trace = ((p a).toReal : ℂ) := fun a => by
      rw [(hpureCopy_dens a f).trace_eq_one, Complex.real_smul, mul_one]
    simp_rw [h1, ← Complex.ofReal_sum, hsum_p1, Complex.ofReal_one]
  have hσbar_eq : ∑ a : Fin M, (p a).toReal • σDil a =
      Matrix.of fun (p₁ p₂ : (Fin n → Fin r) × (Fin n → Fin d)) =>
        if p₁.1 = p₂.1 then (((1 : ℝ) / ((r : ℝ) ^ n) : ℝ) : ℂ) * avgCopy p₁.1 p₁.2 p₂.2
        else 0 := by
    ext ⟨f₁, x₁⟩ ⟨f₂, x₂⟩
    simp only [Matrix.sum_apply, Matrix.smul_apply, σDil, avgCopy, of_apply, Complex.real_smul]
    by_cases h : f₁ = f₂
    · subst h; simp only [↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    · simp [h]
  have hhol_dil : holevoInformation p σDil =
      ((1 : ℝ) / ((r : ℝ) ^ n)) * ∑ f : Fin n → Fin r, vonNeumannEntropy (avgCopy f) := by
    change vonNeumannEntropy (∑ a : Fin M, (p a).toReal • σDil a) -
        ∑ a : Fin M, (p a).toReal * vonNeumannEntropy (σDil a) = _
    rw [hσbar_eq, rankR_block_diagonal_entropy hr1 avgCopy havgCopy_dens]
    simp_rw [hσ_ent, ← Finset.sum_mul, hsum_p1, one_mul]
    ring
  have havg_f_bound : ∀ f : Fin n → Fin r,
      Real.log 2 * vonNeumannEntropy (avgCopy f) ≤
        (r : ℝ) + (n : ℝ) * α ^ 2 + ((r : ℝ) * (m : ℝ) + (n : ℝ) * α ^ 2) * (1 / 10000) +
          ((n : ℝ) * α ^ 2) * Real.log 10000 := by
    intro f
    let cnt : Fin r → ℕ := fun j => (Finset.univ.filter fun i : Fin n => f i = j).card
    have hcnt_sum : ∑ j : Fin r, cnt j = n := by
      have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
        (t := (Finset.univ : Finset (Fin r))) (f := f) (fun _ _ => Finset.mem_univ _)
      simpa [cnt] using h.symm
    let eFib : ∀ j : Fin r, {i : Fin n // f i = j} ≃ Fin (cnt j) := fun j =>
      (Fintype.equivFin _).trans (finCongr (Fintype.card_subtype _))
    let eIdx : (Fin n) ≃ Σ j : Fin r, Fin (cnt j) :=
      { toFun := fun i => ⟨f i, eFib (f i) ⟨i, rfl⟩⟩
        invFun := fun ⟨j, k⟩ => ((eFib j).symm k).1
        left_inv := fun i => by simp
        right_inv := fun ⟨j, k⟩ => by
          change (⟨f ((eFib j).symm k).1,
            eFib (f ((eFib j).symm k).1) ⟨((eFib j).symm k).1, rfl⟩⟩ : Σ j, Fin (cnt j)) = ⟨j, k⟩
          generalize h : (eFib j).symm k = p
          rcases p with ⟨i, hi⟩
          dsimp only
          refine Sigma.ext hi ?_
          subst hi
          refine heq_of_eq ?_
          have h1 := congrArg (eFib (f i)) h
          simpa using h1.symm }
    let eSpace : (Fin n → Fin d) ≃ ((j : Fin r) → (Fin (cnt j) → Fin d)) :=
      { toFun := fun x j k => x (eIdx.symm ⟨j, k⟩)
        invFun := fun g i => g (eIdx i).1 (eIdx i).2
        left_inv := fun x => by funext i; simp
        right_inv := fun g => by
          funext j k
          dsimp only
          rw [eIdx.apply_symm_apply] }
    let Vre : Matrix ((j : Fin r) → (Fin (cnt j) → Fin d)) (Fin n → Fin d) ℂ :=
      Matrix.of fun g x => if eSpace x = g then 1 else 0
    have hVre : Vreᴴ * Vre = 1 := by
      ext x₁ x₂
      simp only [Matrix.mul_apply, conjTranspose_apply, Vre, of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (eSpace x₁)]
      · by_cases h : x₁ = x₂
        · subst h; simp
        · have hne : eSpace x₂ ≠ eSpace x₁ := fun hc => h (eSpace.injective hc.symm)
          simp [h, hne]
      · intro g _ hg; simp [Ne.symm hg]
      · simp
    let ωRe := Vre * avgCopy f * Vreᴴ
    have hωRe_d : IsDensityMatrix ωRe := by
      refine ⟨(havgCopy_dens f).posSemidef.mul_mul_conjTranspose_same Vre, ?_⟩
      rw [Matrix.trace_mul_cycle, hVre, Matrix.one_mul, (havgCopy_dens f).trace_eq_one]
    have hent_re : vonNeumannEntropy (avgCopy f) = vonNeumannEntropy ωRe :=
      (vonNeumannEntropy_conj_isometry hVre (havgCopy_dens f).posSemidef.isHermitian).symm
    have hsub := vonNeumannEntropy_le_sum_marginals hωRe_d
    have hmarg_eq : ∀ j : Fin r,
        (Matrix.of fun (a b : Fin (cnt j) → Fin d) =>
          ∑ g : (j' : Fin r) → (Fin (cnt j') → Fin d),
            if g j = a then ωRe g (Function.update g j b) else 0) =
        ∑ k : Fin M, (p k).toReal • tensorPowerState (cnt j) (pureState (ψOf k j)) := by
      intro j
      ext u v
      have hωRe_entry : ∀ g₁ g₂, ωRe g₁ g₂ = avgCopy f (eSpace.symm g₁) (eSpace.symm g₂) := by
        intro g₁ g₂
        simp only [ωRe, Matrix.mul_apply, conjTranspose_apply, Vre, of_apply]
        rw [Finset.sum_eq_single (eSpace.symm g₂)]
        · rw [Finset.sum_eq_single (eSpace.symm g₁)]
          · simp
          · intro x _ hx
            simp [show eSpace x ≠ g₁ from fun hc => hx (by rw [← hc, Equiv.symm_apply_apply])]
          · simp
        · intro y _ hy
          simp [show eSpace y ≠ g₂ from fun hc => hy (by rw [← hc, Equiv.symm_apply_apply])]
        · simp
      simp only [of_apply, hωRe_entry, avgCopy, Matrix.sum_apply, Matrix.smul_apply,
        Complex.real_smul, tensorPowerState_apply]
      have hswap : ∑ g : (j' : Fin r) → (Fin (cnt j') → Fin d),
          (if g j = u then ∑ k : Fin M, ((p k).toReal : ℂ) *
            pureCopy k f (eSpace.symm g) (eSpace.symm (Function.update g j v)) else 0) =
          ∑ k : Fin M, ((p k).toReal : ℂ) *
            ∑ g : (j' : Fin r) → (Fin (cnt j') → Fin d),
              if g j = u then pureCopy k f (eSpace.symm g) (eSpace.symm (Function.update g j v))
              else 0 := by
        have h1 : ∀ g, (if g j = u then ∑ k : Fin M, ((p k).toReal : ℂ) *
              pureCopy k f (eSpace.symm g) (eSpace.symm (Function.update g j v)) else 0) =
            ∑ k : Fin M, ((p k).toReal : ℂ) *
              (if g j = u then pureCopy k f (eSpace.symm g) (eSpace.symm (Function.update g j v))
              else 0) := fun g => by by_cases h : g j = u <;> simp [h]
        simp_rw [h1]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum ..).symm
      rw [hswap]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      have hpc : ∀ g : (j' : Fin r) → (Fin (cnt j') → Fin d),
          pureCopy k f (eSpace.symm g) (eSpace.symm (Function.update g j v)) =
          ∏ j' : Fin r, ∏ t : Fin (cnt j'),
            pureState (ψOf k j') (g j' t) (Function.update g j v j' t) := by
        intro g
        simp only [pureCopy, of_apply]
        rw [← eIdx.symm.prod_comp, Fintype.prod_sigma]
        refine Finset.prod_congr rfl fun j' _ => Finset.prod_congr rfl fun t _ => ?_
        have hfj : f (eIdx.symm ⟨j', t⟩) = j' := ((eFib j').symm t).2
        have hg1 : eSpace.symm g (eIdx.symm ⟨j', t⟩) = g j' t := by
          change g (eIdx (eIdx.symm ⟨j', t⟩)).1 (eIdx (eIdx.symm ⟨j', t⟩)).2 = g j' t
          rw [eIdx.apply_symm_apply]
        have hg2 : eSpace.symm (Function.update g j v) (eIdx.symm ⟨j', t⟩) =
            Function.update g j v j' t := by
          change Function.update g j v (eIdx (eIdx.symm ⟨j', t⟩)).1
            (eIdx (eIdx.symm ⟨j', t⟩)).2 = Function.update g j v j' t
          rw [eIdx.apply_symm_apply]
        rw [hfj, hg1, hg2]
      have hfactor_g : ∀ g : (j' : Fin r) → (Fin (cnt j') → Fin d),
          (if g j = u then pureCopy k f (eSpace.symm g) (eSpace.symm (Function.update g j v))
            else 0) =
          ∏ j' : Fin r,
            if hjj : j' = j then
              (if hjj ▸ g j' = u then ∏ t : Fin (cnt j), pureState (ψOf k j) (u t) (v t) else 0)
            else ∏ t : Fin (cnt j'), pureState (ψOf k j') (g j' t) (g j' t) := by
        intro g
        rw [hpc g]
        by_cases hgu : g j = u
        · simp only [hgu, ↓reduceIte]
          refine Finset.prod_congr rfl fun j' _ => ?_
          by_cases hjj : j' = j
          · subst hjj; simp [hgu]
          · simp [hjj]
        · simp only [hgu, ↓reduceIte]
          exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hgu])).symm
      simp_rw [hfactor_g]
      rw [← Fintype.prod_sum (fun (j' : Fin r) (w : Fin (cnt j') → Fin d) =>
        if hjj : j' = j then
          (if hjj ▸ w = u then ∏ t : Fin (cnt j), pureState (ψOf k j) (u t) (v t) else 0)
        else ∏ t : Fin (cnt j'), pureState (ψOf k j') (w t) (w t))]
      rw [Finset.prod_eq_single j]
      · rw [Finset.sum_eq_single u]
        · simp
        · intro w _ hw; simp [hw]
        · simp
      · intro j' _ hne
        simp only [hne, ↓reduceDIte]
        rw [← Fintype.prod_sum (fun (_ : Fin (cnt j')) (x : Fin d) => pureState (ψOf k j') x x)]
        refine Finset.prod_eq_one fun _ _ => ?_
        exact (isDensityMatrix_pureState (hψ_norm k j')).trace_eq_one
      · simp
    have hmarg_bound : ∀ j : Fin r,
        Real.log 2 * vonNeumannEntropy
          (∑ k : Fin M, (p k).toReal • tensorPowerState (cnt j) (pureState (ψOf k j))) ≤
        1 + (cnt j : ℝ) * α ^ 2 + ((m : ℝ) + (cnt j : ℝ) * α ^ 2) * (1 / 10000) +
          ((cnt j : ℝ) * α ^ 2) * Real.log 10000 := by
      intro j
      let emb : Fin (m + 1) → Fin d := fun x =>
        Fin.cases ⟨j.1, by omega⟩ (fun b => ⟨r + b.1, by omega⟩) x
      have hemb_inj : Function.Injective emb := by
        intro x₁ x₂ h
        have hjlt := j.2
        rcases Fin.eq_zero_or_eq_succ x₁ with rfl | ⟨b₁, rfl⟩ <;>
          rcases Fin.eq_zero_or_eq_succ x₂ with rfl | ⟨b₂, rfl⟩
        · rfl
        · exfalso; have hv := congrArg Fin.val h; simp [emb] at hv; omega
        · exfalso; have hv := congrArg Fin.val h; simp [emb] at hv; omega
        · have hv := congrArg Fin.val h; simp [emb] at hv
          congr 1; exact Fin.ext (by omega)
      let ψj : Fin M → EuclideanSpace ℂ (Fin (m + 1)) := fun a =>
        WithLp.toLp 2 fun x => ψOf a j (emb x)
      let Vj : Matrix (Fin d) (Fin (m + 1)) ℂ :=
        Matrix.of fun y x => if emb x = y then 1 else 0
      have hVj_iso : Vjᴴ * Vj = 1 := by
        ext x₁ x₂
        simp only [Matrix.mul_apply, conjTranspose_apply, Vj, of_apply, Matrix.one_apply]
        rw [Finset.sum_eq_single (emb x₁)]
        · by_cases h : x₁ = x₂
          · subst h; simp
          · have hne : emb x₂ ≠ emb x₁ := fun hc => h (hemb_inj hc.symm)
            simp [h, hne]
        · intro y _ hy; simp [Ne.symm hy]
        · simp
      have hψj_fac : ∀ a, pureState (ψOf a j) = Vj * pureState (ψj a) * Vjᴴ := by
        intro a
        ext y₁ y₂
        simp only [pureState_apply, Matrix.mul_apply, conjTranspose_apply, Vj, of_apply]
        have hsupp : ∀ y : Fin d, (∀ x : Fin (m + 1), emb x ≠ y) → ψOf a j y = 0 := by
          intro y hy
          have hne : y.1 ≠ j.1 := fun heq => hy 0 (Fin.ext (by simp [emb, heq]))
          have hlt : ¬ r ≤ y.1 := fun hge =>
            hy (Fin.succ ⟨y.1 - r, by omega⟩) (Fin.ext (by simp [emb]; omega))
          exact hψ_supp a j y hne hlt
        by_cases h1 : ∃ x₁, emb x₁ = y₁
        · rcases h1 with ⟨x₁, rfl⟩
          by_cases h2 : ∃ x₂, emb x₂ = y₂
          · rcases h2 with ⟨x₂, rfl⟩
            rw [Finset.sum_eq_single x₂]
            · rw [Finset.sum_eq_single x₁]
              · simp [ψj]
              · intro x _ hx
                have hne : emb x ≠ emb x₁ := fun hc => hx (hemb_inj hc)
                simp [hne]
              · simp
            · intro x _ hx
              have hne : emb x ≠ emb x₂ := fun hc => hx (hemb_inj hc)
              simp [hne]
            · simp
          · push Not at h2
            rw [hsupp y₂ h2, star_zero, mul_zero]
            symm; exact Finset.sum_eq_zero fun x _ => by simp [h2 x]
        · push Not at h1
          rw [hsupp y₁ h1, zero_mul]
          symm; refine Finset.sum_eq_zero fun x₂ _ => ?_
          have h0 : ∑ x₁, (if emb x₁ = y₁ then (1 : ℂ) else 0) * (ψj a x₁ * star (ψj a x₂)) = 0 :=
            Finset.sum_eq_zero fun x₁ _ => by simp [h1 x₁]
          rw [h0, zero_mul]
      let Vpow : Matrix (Fin (cnt j) → Fin d) (Fin (cnt j) → Fin (m + 1)) ℂ :=
        Matrix.of fun x y => ∏ t : Fin (cnt j), Vj (x t) (y t)
      have hVpow_iso : Vpowᴴ * Vpow = 1 := by
        ext y₁ y₂
        simp only [Matrix.mul_apply, conjTranspose_apply, Vpow, of_apply, Matrix.one_apply,
          star_prod, ← Finset.prod_mul_distrib]
        rw [← Fintype.prod_sum
          (fun (t : Fin (cnt j)) (x : Fin d) => star (Vj x (y₁ t)) * Vj x (y₂ t))]
        have hent : ∀ t : Fin (cnt j), ∑ x : Fin d, star (Vj x (y₁ t)) * Vj x (y₂ t) =
            if y₁ t = y₂ t then (1 : ℂ) else 0 := fun t => by
          simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using
            congrFun (congrFun hVj_iso (y₁ t)) (y₂ t)
        simp_rw [hent]
        by_cases h : y₁ = y₂
        · subst h; simp
        · obtain ⟨t, ht⟩ : ∃ t, y₁ t ≠ y₂ t := by
            by_contra hall; push Not at hall; exact h (funext hall)
          simp only [h, ↓reduceIte]
          exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])
      have hVpow_conj : ∀ A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ,
          Vpow * tensorPowerState (cnt j) A * Vpowᴴ =
            tensorPowerState (cnt j) (Vj * A * Vjᴴ) := by
        intro A
        ext x₁ x₂
        simp only [Matrix.mul_apply, conjTranspose_apply, Vpow, of_apply, tensorPowerState_apply,
          star_prod, Finset.sum_mul]
        have hstep : ∀ y₂ : Fin (cnt j) → Fin (m + 1),
            (∑ y₁ : Fin (cnt j) → Fin (m + 1), (∏ t : Fin (cnt j), Vj (x₁ t) (y₁ t)) *
              (∏ t : Fin (cnt j), A (y₁ t) (y₂ t)) *
              ∏ t : Fin (cnt j), star (Vj (x₂ t) (y₂ t))) =
            ∏ t : Fin (cnt j), (Vj * A) (x₁ t) (y₂ t) * star (Vj (x₂ t) (y₂ t)) := fun y₂ => by
          have h1 : ∀ y₁ : Fin (cnt j) → Fin (m + 1),
              (∏ t : Fin (cnt j), Vj (x₁ t) (y₁ t)) * (∏ t : Fin (cnt j), A (y₁ t) (y₂ t)) *
                ∏ t : Fin (cnt j), star (Vj (x₂ t) (y₂ t)) =
              ∏ t : Fin (cnt j), (Vj (x₁ t) (y₁ t) * A (y₁ t) (y₂ t)) *
                star (Vj (x₂ t) (y₂ t)) :=
            fun y₁ => by simp only [← Finset.prod_mul_distrib]
          simp_rw [h1]
          rw [← Fintype.prod_sum (fun (t : Fin (cnt j)) (u : Fin (m + 1)) =>
            Vj (x₁ t) u * A u (y₂ t) * star (Vj (x₂ t) (y₂ t)))]
          refine Finset.prod_congr rfl fun t _ => by
            rw [← Finset.sum_mul]; rfl
        simp_rw [hstep]
        rw [← Fintype.prod_sum (fun (t : Fin (cnt j)) (u : Fin (m + 1)) =>
          (Vj * A) (x₁ t) u * star (Vj (x₂ t) u))]
        refine Finset.prod_congr rfl fun t _ => by
          simp [Matrix.mul_apply, Finset.sum_mul]
      have hpow_fac : (∑ k : Fin M,
          (p k).toReal • tensorPowerState (cnt j) (pureState (ψOf k j))) =
          Vpow * (∑ k : Fin M,
            (p k).toReal • tensorPowerState (cnt j) (pureState (ψj k))) * Vpowᴴ := by
        simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        rw [hψj_fac k, hVpow_conj]
      have hψj_zero : ∀ a, ‖ψj a 0‖ ^ 2 = 1 - α ^ 2 := fun a => by
        simpa only [ψj, emb, Fin.cases_zero] using hψ_zero a j
      have hψj_tail : ∀ a, ∑ b : Fin m, ‖ψj a b.succ‖ ^ 2 = α ^ 2 := fun a => by
        simpa only [ψj, emb, Fin.cases_succ] using hψ_tail a j
      have hτj_h : (∑ k : Fin M,
          (p k).toReal • tensorPowerState (cnt j) (pureState (ψj k))).IsHermitian := by
        have hψj_n : ∀ a, ‖ψj a‖ = 1 := fun a => by
          have hsq : ‖ψj a‖ ^ 2 = 1 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, hψj_zero a, hψj_tail a]; ring
          nlinarith [norm_nonneg (ψj a)]
        exact (posSemidef_sum _ fun k _ =>
          (isDensityMatrix_tensorPowerState (cnt j)
            (isDensityMatrix_pureState (hψj_n k))).posSemidef.smul
            ENNReal.toReal_nonneg).isHermitian
      rw [hpow_fac, vonNeumannEntropy_conj_isometry hVpow_iso hτj_h]
      have hsym := symmetric_pure_mixture_entropy_le (k := cnt j) hm_pos hα_pos hα_lt
        (fun a => (p a).toReal) (fun _ => ENNReal.toReal_nonneg) hsum_p1 ψj hψj_zero hψj_tail
        (1 / 10000) (by norm_num)
      simpa [one_div_one_div] using hsym
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [hent_re]
    calc Real.log 2 * vonNeumannEntropy ωRe
        ≤ Real.log 2 * ∑ j : Fin r, vonNeumannEntropy
            (∑ k : Fin M, (p k).toReal • tensorPowerState (cnt j) (pureState (ψOf k j))) := by
          simp_rw [hmarg_eq] at hsub
          exact mul_le_mul_of_nonneg_left hsub hlog2.le
      _ = ∑ j : Fin r, Real.log 2 * vonNeumannEntropy
            (∑ k : Fin M, (p k).toReal • tensorPowerState (cnt j) (pureState (ψOf k j))) :=
          Finset.mul_sum ..
      _ ≤ ∑ j : Fin r, (1 + (cnt j : ℝ) * α ^ 2 +
            ((m : ℝ) + (cnt j : ℝ) * α ^ 2) * (1 / 10000) +
            ((cnt j : ℝ) * α ^ 2) * Real.log 10000) :=
          Finset.sum_le_sum fun j _ => hmarg_bound j
      _ = (r : ℝ) + (n : ℝ) * α ^ 2 + ((r : ℝ) * (m : ℝ) + (n : ℝ) * α ^ 2) * (1 / 10000) +
            ((n : ℝ) * α ^ 2) * Real.log 10000 := by
          have hcnt_r : ∑ j : Fin r, (cnt j : ℝ) = (n : ℝ) := by exact_mod_cast hcnt_sum
          have hpt : ∀ j : Fin r, 1 + (cnt j : ℝ) * α ^ 2 +
              ((m : ℝ) + (cnt j : ℝ) * α ^ 2) * (1 / 10000) +
              ((cnt j : ℝ) * α ^ 2) * Real.log 10000 =
              (1 + (m : ℝ) * (1 / 10000)) +
              (cnt j : ℝ) * (α ^ 2 * (1 + 1 / 10000 + Real.log 10000)) := fun j => by ring
          simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcnt_r]
          ring
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc Real.log 2 * holevoInformation p (fun a => tensorPowerState n (ρ a))
      ≤ Real.log 2 * holevoInformation p σDil := mul_le_mul_of_nonneg_left hdpi hlog2.le
    _ = ((1 : ℝ) / ((r : ℝ) ^ n)) * ∑ f : Fin n → Fin r,
          Real.log 2 * vonNeumannEntropy (avgCopy f) := by
        rw [hhol_dil, ← mul_assoc, mul_comm (Real.log 2), mul_assoc, Finset.mul_sum]
    _ ≤ ((1 : ℝ) / ((r : ℝ) ^ n)) * ∑ _f : Fin n → Fin r,
          ((r : ℝ) + (n : ℝ) * α ^ 2 + ((r : ℝ) * (m : ℝ) + (n : ℝ) * α ^ 2) * (1 / 10000) +
            ((n : ℝ) * α ^ 2) * Real.log 10000) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f _ => havg_f_bound f) (by positivity)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, ← mul_assoc, one_div,
          inv_mul_cancel₀ (by positivity), one_mul]

/-- **Case `20 * r < d` of the rank-`≤ r` infidelity lower bound**:
proves `(19 / 5000000) * d * r / δ ≤ n` using `rankR_packing_exists` and `rankR_holevo_upper`. -/
private theorem rankR_small_ratio_lower {d r n : ℕ} (hr1 : 1 ≤ r) (hratio : 20 * r < d)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 144000000)
    (P : TomographyProtocol (Fin d) n)
    (hsucc : ∀ ρ, IsDensityMatrix ρ → Matrix.rank ρ ≤ r →
      (2 : ℝ) / 3 ≤ P.successProb ρ (fun σ => 1 - δ ≤ rootFidelity σ ρ)) :
    (19 : ℝ) / 5000000 * (d : ℝ) * (r : ℝ) / δ ≤ (n : ℝ) := by
  classical
  let m : ℕ := d - r
  let α : ℝ := 5 * Real.sqrt δ
  have hα_pos : 0 < α := by positivity
  have hα_le : α ≤ 1 / 4 := by
    have hsq : Real.sqrt δ ≤ 1 / 12000 := by
      rw [Real.sqrt_le_iff]; constructor <;> norm_num; linarith
    linarith
  have hα2_eq : α ^ 2 = 25 * δ := by
    simp only [α, mul_pow, Real.sq_sqrt hδ_pos.le]; ring
  obtain ⟨M, ψOf, hM_ge, h𝒞_card, hψ_norm, hψ_zero, hψ_tail, hψ_supp,
    hρ_dens, hρ_rank, hfid_sep⟩ := rankR_packing_exists hr1 hratio hδ_pos hδ_le
  let ρ : Fin M → Matrix (Fin d) (Fin d) ℂ :=
    fun a => ((1 : ℝ) / (r : ℝ)) • ∑ j : Fin r, pureState (ψOf a j)
  let Q : Fin M → Matrix (Fin d) (Fin d) ℂ → Prop := fun a σ =>
    IsDensityMatrix σ ∧ 1 - δ ≤ rootFidelity σ (ρ a)
  have hdisj : ∀ a₁ a₂ σ, Q a₁ σ → Q a₂ σ → a₁ = a₂ := by
    intro a₁ a₂ σ ⟨hσ, hf1⟩ ⟨_, hf2⟩
    by_contra hne
    have htri := one_sub_rootFidelity_le_two_mul_add (hρ_dens a₁) hσ (hρ_dens a₂)
    rw [rootFidelity_comm (ρ a₁) σ] at htri
    have hsep := hfid_sep a₁ a₂ hne
    linarith
  have hQ_succ : ∀ a, (2 : ℝ) / 3 ≤ P.successProb (ρ a) (Q a) := fun a => by
    have heq : P.successProb (ρ a) (Q a) =
        P.successProb (ρ a) (fun σ => 1 - δ ≤ rootFidelity σ (ρ a)) := by
      classical
      let _ := P.fintypeOutcome
      simp only [TomographyProtocol.successProb_eq, Q]
      exact Finset.sum_congr rfl fun o _ => by simp [P.estimate_isDensity o]
    rw [heq]; exact hsucc (ρ a) (hρ_dens a) (hρ_rank a)
  have hfano := fano_holevo_lower_bound hM_ge ρ hρ_dens P Q hdisj hQ_succ
  let _ : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
  let p : PMF (Fin M) := uniformOfFintype (Fin M)
  have hhol_ub := rankR_holevo_upper (n := n) hr1 hratio hM_ge hα_pos (by linarith) ψOf
    hψ_norm hψ_zero hψ_tail hψ_supp
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h1 : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    rw [Real.exp_neg] at h1
    have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hp : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
      rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 1 / 2) hp] at h1
      linarith
    have h3 := Real.log_le_log (Real.exp_pos _) h2
    rwa [Real.log_exp] at h3
  have hlog10000 : Real.log 10000 ≤ 10 := by
    have h6 : (7 / 6 : ℝ) ≤ Real.exp (1 / 6 : ℝ) := by
      linarith [Real.add_one_le_exp (1 / 6 : ℝ)]
    have he10 : (10000 : ℝ) ≤ Real.exp 10 := by
      have hp1 : ((7 / 6 : ℝ) ^ 6) ^ 10 ≤ (Real.exp (1 / 6 : ℝ) ^ 6) ^ 10 :=
        pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) h6 6) 10
      rw [← pow_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul] at hp1
      have hnum : (10000 : ℝ) ≤ (7 / 6 : ℝ) ^ (6 * 10) := by norm_num
      have h10 : ((10 : ℕ) : ℝ) * (((6 : ℕ) : ℝ) * (1 / 6 : ℝ)) = 10 := by norm_num
      rw [h10] at hp1
      exact hnum.trans hp1
    calc Real.log 10000 ≤ Real.log (Real.exp 10) := Real.log_le_log (by norm_num) he10
      _ = 10 := Real.log_exp 10
  have hrm_ge19 : 19 ≤ r * m := by
    have : 19 ≤ m := by omega
    nlinarith
  have hlogM : (3 * ((r * m : ℕ) : ℝ)) / 8 - 1 ≤ Real.logb 2 (M : ℝ) := by
    have hM_ge' : (2 : ℝ) ^ ((3 * ((r * m : ℕ) : ℝ)) / 8 - 1) ≤ (M : ℝ) := by
      have h1 : (2 : ℝ) ^ ((3 * ((r * m : ℕ) : ℝ)) / 8 - 1) =
          (1 / 2) * (2 : ℝ) ^ ((3 * ((r * m : ℕ) : ℝ)) / 8) := by
        rw [Real.rpow_sub (by norm_num), Real.rpow_one]; ring
      rw [h1]; linarith [h𝒞_card]
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hM_ge'
    simpa [Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)] using hlog
  have hrm_cast : ((r * m : ℕ) : ℝ) = (r : ℝ) * (m : ℝ) := Nat.cast_mul r m
  rw [hrm_cast] at hlogM
  have hrm19 : (19 : ℝ) ≤ (r : ℝ) * (m : ℝ) := by
    rw [← hrm_cast]; exact_mod_cast hrm_ge19
  have hm19 : (19 : ℝ) ≤ (m : ℝ) := by
    have : 19 ≤ m := by omega
    exact_mod_cast this
  have hna2_ge : (r : ℝ) * (m : ℝ) / 10000 ≤ (n : ℝ) * α ^ 2 := by
    by_contra hlt; push Not at hlt
    have hlhs : (8 : ℝ) / 100 * ((r : ℝ) * (m : ℝ)) ≤
        Real.log 2 * holevoInformation p (fun a => tensorPowerState n (ρ a)) := by
      have h1 : (16 : ℝ) / 100 * ((r : ℝ) * (m : ℝ)) ≤ (2 : ℝ) / 3 * Real.logb 2 (M : ℝ) - 1 := by
        linarith
      have h2 := h1.trans hfano
      have hnn : (0 : ℝ) ≤ (16 : ℝ) / 100 * ((r : ℝ) * (m : ℝ)) := by positivity
      calc (8 : ℝ) / 100 * ((r : ℝ) * (m : ℝ))
          = (1 / 2) * ((16 : ℝ) / 100 * ((r : ℝ) * (m : ℝ))) := by ring
        _ ≤ Real.log 2 * ((16 : ℝ) / 100 * ((r : ℝ) * (m : ℝ))) :=
            mul_le_mul_of_nonneg_right hlog2_ge hnn
        _ ≤ Real.log 2 * holevoInformation p (fun a => tensorPowerState n (ρ a)) :=
            mul_le_mul_of_nonneg_left h2 (Real.log_pos (by norm_num)).le
    have hr_le : (r : ℝ) ≤ (1 / 19) * ((r : ℝ) * (m : ℝ)) := by nlinarith
    have hrhs_lt : (r : ℝ) + (n : ℝ) * α ^ 2 +
        ((r : ℝ) * (m : ℝ) + (n : ℝ) * α ^ 2) * (1 / 10000) +
        ((n : ℝ) * α ^ 2) * Real.log 10000 < (8 : ℝ) / 100 * ((r : ℝ) * (m : ℝ)) := by
      have hmul_log : ((n : ℝ) * α ^ 2) * Real.log 10000 ≤ ((n : ℝ) * α ^ 2) * 10 :=
        mul_le_mul_of_nonneg_left hlog10000 (by positivity)
      nlinarith
    linarith
  have hdm : (19 : ℝ) / 20 * (d : ℝ) ≤ (m : ℝ) := by
    have h1 : (d : ℝ) = (r : ℝ) + (m : ℝ) := by exact_mod_cast (by omega : d = r + m)
    have h2 : 20 * (r : ℝ) ≤ (d : ℝ) := by exact_mod_cast hratio.le
    linarith
  rw [hα2_eq] at hna2_ge
  rw [div_le_iff₀ hδ_pos]
  nlinarith

/-- **Lemma 2.2 (`HHJ` Rank-`≤ r` Infidelity Lower Bound, `main.tex` L479–483)**:
There exists an absolute constant `c > 0` such that for every `d ≥ 2`, every `1 ≤ r ≤ d`,
every `δ ∈ (0, 1 / 144000000]`, and every `n`-copy quantum tomography protocol `P` on `Fin d`
achieving fidelity `≥ 1 - δ` on all rank-`≤ r` density matrices with probability `≥ 2/3`,
`c * d * r / δ ≤ n`. -/
theorem lemma_2_2_hhj_lower_infidelity :
    ∃ c : ℝ, 0 < c ∧ ∀ (d r : ℕ), 2 ≤ d → 1 ≤ r → r ≤ d →
      ∀ (δ : ℝ), 0 < δ → δ ≤ 1 / 144000000 →
      ∀ (n : ℕ) (P : TomographyProtocol (Fin d) n),
        (∀ ρ, IsDensityMatrix ρ → Matrix.rank ρ ≤ r →
          (2 : ℝ) / 3 ≤ P.successProb ρ (fun σ => 1 - δ ≤ rootFidelity σ ρ)) →
        c * (d : ℝ) * (r : ℝ) / δ ≤ (n : ℝ) := by
  obtain ⟨cFull, hcFull_pos, hFull⟩ := hhj_lower_infidelity_fullRank
  refine ⟨min (cFull / 20) (min (1 / 1620) (19 / 5000000)), by positivity,
    fun d r hd hr1 hrd δ hδ_pos hδ_le n P hsucc => ?_⟩
  by_cases hratio : 20 * r < d
  · have h := rankR_small_ratio_lower hr1 hratio hδ_pos hδ_le P hsucc
    have hcle : min (cFull / 20) (min (1 / 1620) (19 / 5000000)) ≤ 19 / 5000000 :=
      (min_le_right _ _).trans (min_le_right _ _)
    calc min (cFull / 20) (min (1 / 1620) (19 / 5000000)) * (d : ℝ) * (r : ℝ) / δ
        ≤ (19 / 5000000) * (d : ℝ) * (r : ℝ) / δ := by gcongr
      _ ≤ (n : ℝ) := h
  · push Not at hratio
    by_cases hr2 : 2 ≤ r
    · -- Embed Fin r ↪ Fin d via isometry V and apply hFull on Fin r!
      let V : Matrix (Fin d) (Fin r) ℂ := Matrix.of fun i j => if i.1 = j.1 then 1 else 0
      have hV_iso : Vᴴ * V = 1 := by
        ext j₁ j₂
        simp only [Matrix.mul_apply, conjTranspose_apply, V, of_apply, Matrix.one_apply]
        rw [Finset.sum_eq_single (Fin.castLE hrd j₁)]
        · by_cases h : j₁ = j₂
          · subst h; simp
          · simp [h, Fin.val_ne_of_ne h]
        · intro i _ hi
          have hne : i.1 ≠ j₁.1 := fun heq => hi (Fin.ext heq)
          simp [hne]
        · simp
      -- Build CPTP retraction channel Ψ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin r) (Fin r) ℂ
      -- Kraus operators: K_0 = Vᴴ, plus for i ≥ r and j : Fin r, K_{i,j} = (1/√r) |j⟩⟨i|
      -- Wait: even simpler! Direct Kraus family indexed by Option (Fin d × Fin r):
      let kraus : Option (Fin d × Fin r) → Matrix (Fin r) (Fin d) ℂ
        | none => Vᴴ
        | some (i, j) => if r ≤ i.1 then
            Matrix.of fun j' i' => if j' = j ∧ i' = i then ((Real.sqrt (r : ℝ) : ℂ)⁻¹) else 0
          else 0
      have hkraus_tp : ∑ a : Option (Fin d × Fin r), (kraus a)ᴴ * kraus a = 1 := by
        rw [Fintype.sum_option]
        ext i₁ i₂
        simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply,
          Matrix.one_apply]
        by_cases hi1 : r ≤ i₁.1
        · have hV0 : ∑ j : Fin r, star (Vᴴ j i₁) * Vᴴ j i₂ = 0 :=
            Finset.sum_eq_zero fun j _ => by
              have hne : i₁.1 ≠ j.1 := by omega
              simp [V, hne]
          simp only [kraus]
          rw [hV0, zero_add, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single i₁]
          · simp only [hi1, ↓reduceIte, of_apply]
            by_cases heq : i₁ = i₂
            · subst heq
              have hterm : ∀ j : Fin r,
                  ∑ j' : Fin r, star (if j' = j then (Real.sqrt (r : ℝ) : ℂ)⁻¹ else 0) *
                    (if j' = j then (Real.sqrt (r : ℝ) : ℂ)⁻¹ else 0) =
                  ((r : ℂ)⁻¹) := by
                intro j
                rw [Finset.sum_eq_single j]
                · simp only [↓reduceIte, star_inv₀, Complex.star_def, Complex.conj_ofReal,
                    ← mul_inv]
                  congr 1; exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg r)
                · intro j' _ hj; simp [hj]
                · simp
              simp only [and_true]
              rw [Finset.sum_congr rfl fun j _ => hterm j]
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ↓reduceIte]
              exact mul_inv_cancel₀ (Nat.cast_ne_zero (R := ℂ).mpr (by omega))
            · simp only [heq, ↓reduceIte]
              exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun j' _ => by
                simp [Ne.symm heq]
          · intro i _ hi
            exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun j' _ => by
              split_ifs <;> simp [Ne.symm hi]
          · simp
        · have hS0 : ∑ p : Fin d × Fin r, ∑ j' : Fin r,
              star (kraus (some p) j' i₁) * kraus (some p) j' i₂ = 0 :=
            Finset.sum_eq_zero fun ⟨i, j⟩ _ => by
              simp only [kraus]
              by_cases hi : r ≤ i.1
              · simp only [hi, ↓reduceIte]
                have hne : i₁ ≠ i := fun h => hi1 (h ▸ hi)
                exact Finset.sum_eq_zero fun j' _ => by simp [hne]
              · simp [hi]
          rw [hS0, add_zero]
          have hi1_lt : i₁.1 < r := by omega
          rw [Finset.sum_eq_single (⟨i₁.1, hi1_lt⟩ : Fin r)]
          · by_cases heq : i₁ = i₂
            · subst heq; simp [kraus, V]
            · have hne : i₂.1 ≠ i₁.1 := fun h => heq (Fin.ext h.symm)
              simp [kraus, V, heq, hne]
          · intro j _ hj
            have hne : i₁.1 ≠ j.1 := fun h => hj (Fin.ext h.symm)
            simp [kraus, V, hne]
          · simp
      let Ψ : QuantumChannel (Fin d) (Fin r) (Option (Fin d × Fin r)) := ⟨kraus, hkraus_tp⟩
      have hΨ_retract : ∀ ρr : Matrix (Fin r) (Fin r) ℂ, Ψ.apply (V * ρr * Vᴴ) = ρr := by
        intro ρr
        rw [Ψ.apply_eq_sum, Fintype.sum_option]
        dsimp only [Ψ, kraus]
        have h0 : Vᴴ * (V * ρr * Vᴴ) * (Vᴴ)ᴴ = ρr := by
          rw [conjTranspose_conjTranspose]
          calc Vᴴ * (V * ρr * Vᴴ) * V
              = (Vᴴ * V) * ρr * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
            _ = ρr := by rw [hV_iso, Matrix.one_mul, Matrix.mul_one]
        have hrest : ∑ p : Fin d × Fin r, kraus (some p) * (V * ρr * Vᴴ) * (kraus (some p))ᴴ =
          0 := by
          refine Finset.sum_eq_zero fun ⟨i, j⟩ _ => ?_
          have hKV : kraus (some (i, j)) * V = 0 := by
            simp only [kraus]
            split_ifs with hi
            · ext j' j''
              simp only [Matrix.mul_apply, V, of_apply, Matrix.zero_apply]
              exact Finset.sum_eq_zero fun i' _ => by
                by_cases h : i' = i
                · subst h
                  have hjlt := j''.2
                  have hne : i'.1 ≠ j''.1 := by omega
                  simp [hne]
                · simp [h]
            · simp
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hKV, Matrix.zero_mul, Matrix.zero_mul,
            Matrix.zero_mul]
        rw [h0, hrest, add_zero]
      -- Pull back P to a TomographyProtocol on Fin r
      let _ := P.fintypeOutcome
      let Vpow : Matrix (Fin n → Fin d) (Fin n → Fin r) ℂ :=
        Matrix.of fun x y => ∏ k : Fin n, V (x k) (y k)
      have hVpow_iso : Vpowᴴ * Vpow = 1 := by
        ext y₁ y₂
        simp only [Matrix.mul_apply, conjTranspose_apply, Vpow, of_apply, Matrix.one_apply,
          star_prod, ← Finset.prod_mul_distrib]
        rw [← Fintype.prod_sum (fun (k : Fin n) (x : Fin d) => star (V x (y₁ k)) * V x (y₂ k))]
        have hent : ∀ k : Fin n, ∑ x : Fin d, star (V x (y₁ k)) * V x (y₂ k) =
            if y₁ k = y₂ k then (1 : ℂ) else 0 := fun k => by
          simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using
            congrFun (congrFun hV_iso (y₁ k)) (y₂ k)
        simp_rw [hent]
        by_cases h : y₁ = y₂
        · subst h; simp
        · obtain ⟨k, hk⟩ : ∃ k, y₁ k ≠ y₂ k := by
            by_contra hall; push Not at hall; exact h (funext hall)
          simp only [h, ↓reduceIte]
          exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
      have hVpow_conj : ∀ ρr : Matrix (Fin r) (Fin r) ℂ,
          Vpow * tensorPowerState n ρr * Vpowᴴ = tensorPowerState n (V * ρr * Vᴴ) := by
        intro ρr
        ext x₁ x₂
        simp only [Matrix.mul_apply, conjTranspose_apply, Vpow, of_apply, tensorPowerState_apply,
          star_prod, Finset.sum_mul]
        have hstep : ∀ y₂ : Fin n → Fin r,
            (∑ y₁ : Fin n → Fin r, (∏ k : Fin n, V (x₁ k) (y₁ k)) *
              (∏ k : Fin n, ρr (y₁ k) (y₂ k)) * ∏ k : Fin n, star (V (x₂ k) (y₂ k))) =
            ∏ k : Fin n, (V * ρr) (x₁ k) (y₂ k) * star (V (x₂ k) (y₂ k)) := fun y₂ => by
          have h1 : ∀ y₁ : Fin n → Fin r,
              (∏ k : Fin n, V (x₁ k) (y₁ k)) * (∏ k : Fin n, ρr (y₁ k) (y₂ k)) *
                ∏ k : Fin n, star (V (x₂ k) (y₂ k)) =
              ∏ k : Fin n, (V (x₁ k) (y₁ k) * ρr (y₁ k) (y₂ k)) * star (V (x₂ k) (y₂ k)) :=
            fun y₁ => by simp only [← Finset.prod_mul_distrib]
          simp_rw [h1]
          rw [← Fintype.prod_sum (fun (k : Fin n) (u : Fin r) =>
            (V (x₁ k) u * ρr u (y₂ k)) * star (V (x₂ k) (y₂ k)))]
          refine Finset.prod_congr rfl fun k _ => by
            rw [← Finset.sum_mul]; rfl
        simp_rw [hstep]
        rw [← Fintype.prod_sum (fun (k : Fin n) (u : Fin r) =>
          (V * ρr) (x₁ k) u * star (V (x₂ k) u))]
        refine Finset.prod_congr rfl fun k _ => by
          simp [Matrix.mul_apply, Finset.sum_mul]
      let povmR : POVM P.Outcome (Fin n → Fin r) :=
        { effect := fun a => Vpowᴴ * P.povm.effect a * Vpow
          posSemidef := fun a => by
            simpa only [conjTranspose_conjTranspose] using
              (P.povm.posSemidef a).mul_mul_conjTranspose_same Vpowᴴ
          sum_effect := by
            rw [← Matrix.sum_mul, ← Matrix.mul_sum, P.povm.sum_effect, Matrix.mul_one,
              hVpow_iso] }
      let Pr : TomographyProtocol (Fin r) n :=
        { Outcome := P.Outcome
          fintypeOutcome := P.fintypeOutcome
          povm := povmR
          estimate := fun a => Ψ.apply (P.estimate a)
          estimate_isDensity := fun a => Ψ.isDensityMatrix_apply (P.estimate_isDensity a) }
      have hPr_succ : ∀ ρr, IsDensityMatrix ρr →
          (2 : ℝ) / 3 ≤ Pr.successProb ρr (fun σ => 1 - δ ≤ rootFidelity σ ρr) := by
        intro ρr hρr
        have hVρ : IsDensityMatrix (V * ρr * Vᴴ) :=
          ⟨hρr.posSemidef.mul_mul_conjTranspose_same V, by
            rw [Matrix.trace_mul_cycle, hV_iso, Matrix.one_mul, hρr.trace_eq_one]⟩
        have hVρ_rank : Matrix.rank (V * ρr * Vᴴ) ≤ r := by
          have hsub : LinearMap.range (V * ρr * Vᴴ).mulVecLin ≤ LinearMap.range V.mulVecLin := by
            rintro _ ⟨v, rfl⟩
            exact ⟨(ρr * Vᴴ) *ᵥ v, by simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]⟩
          calc Matrix.rank (V * ρr * Vᴴ) =
            Module.finrank ℂ (LinearMap.range (V * ρr * Vᴴ).mulVecLin) := rfl
            _ ≤ Module.finrank ℂ (LinearMap.range V.mulVecLin) := Submodule.finrank_mono hsub
            _ ≤ Module.finrank ℂ (Fin r → ℂ) := LinearMap.finrank_range_le V.mulVecLin
            _ = r := by simp
        have hprob_eq : ∀ a : P.Outcome,
            Pr.povm.densityProb (tensorPowerState n ρr) a =
              P.povm.densityProb (tensorPowerState n (V * ρr * Vᴴ)) a := fun a => by
          simp only [Pr, povmR, POVM.densityProb]; congr 1
          rw [← hVpow_conj ρr]
          calc (Vpowᴴ * P.povm.effect a * Vpow * tensorPowerState n ρr).trace
              = (Vpowᴴ * (P.povm.effect a * (Vpow * tensorPowerState n ρr))).trace := by
                simp only [Matrix.mul_assoc]
            _ = (P.povm.effect a * (Vpow * tensorPowerState n ρr) * Vpowᴴ).trace :=
                Matrix.trace_mul_comm _ _
            _ = (P.povm.effect a * (Vpow * tensorPowerState n ρr * Vpowᴴ)).trace := by
                simp only [Matrix.mul_assoc]
        have hmono : P.successProb (V * ρr * Vᴴ) (fun σ => 1 - δ ≤ rootFidelity σ (V * ρr * Vᴴ)) ≤
            Pr.successProb ρr (fun σ => 1 - δ ≤ rootFidelity σ ρr) := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [hprob_eq a]
          by_cases h1 : 1 - δ ≤ rootFidelity (P.estimate a) (V * ρr * Vᴴ)
          · have h2 : 1 - δ ≤ rootFidelity (Pr.estimate a) ρr := by
              have hdpi := rootFidelity_le_apply Ψ
                (P.estimate_isDensity a).posSemidef hVρ.posSemidef
              rw [hΨ_retract ρr] at hdpi; exact h1.trans hdpi
            simp [h1, h2]
          · simp only [h1, ↓reduceIte]; split_ifs
            · exact POVM.densityProb_nonneg P.povm
                (isDensityMatrix_tensorPowerState n hVρ).posSemidef a
            · exact le_rfl
        exact (hsucc (V * ρr * Vᴴ) hVρ hVρ_rank).trans hmono
      have hlb := hFull r hr2 δ hδ_pos hδ_le n Pr hPr_succ
      have hd_le : (d : ℝ) ≤ 20 * (r : ℝ) := by exact_mod_cast hratio
      have hcle : min (cFull / 20) (min (1 / 1620) (19 / 5000000)) ≤ cFull / 20 := min_le_left _ _
      calc min (cFull / 20) (min (1 / 1620) (19 / 5000000)) * (d : ℝ) * (r : ℝ) / δ
          ≤ (cFull / 20) * (20 * (r : ℝ)) * (r : ℝ) / δ := by gcongr
        _ = cFull * (r : ℝ) ^ 2 / δ := by ring
        _ ≤ (n : ℝ) := hlb
    · have hr_eq : r = 1 := by omega
      subst hr_eq
      have h2 := two_pure_state_infidelity_lower hd hδ_pos (by linarith) P hsucc
      have hd20 : (d : ℝ) ≤ 20 := by exact_mod_cast (by omega : d ≤ 20)
      have hcle : min (cFull / 20) (min (1 / 1620) (19 / 5000000)) ≤ 1 / 1620 :=
        (min_le_right _ _).trans (min_le_left _ _)
      calc min (cFull / 20) (min (1 / 1620) (19 / 5000000)) * (d : ℝ) * (1 : ℕ) / δ
          ≤ (1 / 1620) * 20 * 1 / δ := by gcongr; simp
        _ = 1 / (81 * δ) := by ring
        _ ≤ (n : ℝ) := h2

end RankRLowerBound

end

end Papers.arxiv_2209_02240
