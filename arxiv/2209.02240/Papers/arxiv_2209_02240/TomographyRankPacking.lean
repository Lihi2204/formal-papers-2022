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

public import Papers.arxiv_2209_02240.BuresDicke

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Rank-`≤ r` Packing, Multipartite Subadditivity, and Block-Diagonal Entropy

This module supplies the packing construction and von Neumann entropy identities used by
`TomographyLowerBoundsRank.lean` to prove the rank-`≤ r` infidelity lower bound of Lemma 2.2:

* `Papers.arxiv_2209_02240.rankR_packing_exists`: `r`-tuple pure-state mixture packing on
  `Fin d` (`20 * r < d`) with pairwise fidelity `< 1 - 4 * δ`.
* `Papers.arxiv_2209_02240.vonNeumannEntropy_le_sum_marginals`: multipartite subadditivity over
  `Fin s`.
* `Papers.arxiv_2209_02240.rankR_block_diagonal_entropy`: block-diagonal entropy identity for
  uniform classical-quantum mixtures on `(Fin n → Fin r) × (Fin n → Fin d)`.
-/

namespace Papers.arxiv_2209_02240

open Matrix ComplexOrder Cslib.Quantum Cslib.Probability.PMF
open scoped MatrixOrder BigOperators Kronecker ComplexConjugate

public section

section RankRPacking

private def sgnBool (b : Bool) : ℝ := if b then 1 else -1

private def signRowDot {r m : ℕ} (S : Fin r × Fin m → Bool) (j₁ j₂ : Fin r) : ℝ :=
  ∑ b : Fin m, sgnBool (S (j₁, b)) * sgnBool (S (j₂, b))

private def signCrossEnergy {r m : ℕ} (S : Fin r × Fin m → Bool) : ℝ :=
  ∑ j₁ : Fin r, ∑ j₂ : Fin r, if j₁ ≠ j₂ then (signRowDot S j₁ j₂) ^ 2 else 0

private theorem rankR_good_sign_matrix_card {r m : ℕ} (hr1 : 1 ≤ r) (hm1 : 1 ≤ m) :
    3 * 2 ^ (r * m) ≤
      4 * (Finset.univ.filter fun S : Fin r × Fin m → Bool =>
        signCrossEnergy S ≤ 4 * (r : ℝ) ^ 2 * (m : ℝ)).card := by
  classical
  have hsum_cross : ∑ S : Fin r × Fin m → Bool, signCrossEnergy S ≤
      (2 : ℝ) ^ (r * m) * ((r : ℝ) ^ 2 * (m : ℝ)) := by
    have hpair : ∀ j₁ j₂ : Fin r, j₁ ≠ j₂ →
        ∑ S : Fin r × Fin m → Bool, (signRowDot S j₁ j₂) ^ 2 =
          (2 : ℝ) ^ (r * m) * (m : ℝ) := by
      intro j₁ j₂ hne
      have hexp : ∀ S, (signRowDot S j₁ j₂) ^ 2 =
          ∑ b₁ : Fin m, ∑ b₂ : Fin m,
            (sgnBool (S (j₁, b₁)) * sgnBool (S (j₂, b₁))) *
              (sgnBool (S (j₁, b₂)) * sgnBool (S (j₂, b₂))) := by
        intro S; simp only [signRowDot, sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b₁ _ => Finset.mul_sum ..
      simp_rw [hexp]
      rw [Finset.sum_comm]
      have hinner : ∀ b₁ : Fin m,
          ∑ S : Fin r × Fin m → Bool, ∑ b₂ : Fin m,
            (sgnBool (S (j₁, b₁)) * sgnBool (S (j₂, b₁))) *
              (sgnBool (S (j₁, b₂)) * sgnBool (S (j₂, b₂))) =
          (2 : ℝ) ^ (r * m) := by
        intro b₁
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single b₁]
        · have h1 : ∀ S : Fin r × Fin m → Bool,
              (sgnBool (S (j₁, b₁)) * sgnBool (S (j₂, b₁))) *
                (sgnBool (S (j₁, b₁)) * sgnBool (S (j₂, b₁))) = 1 := by
            intro S; cases S (j₁, b₁) <;> cases S (j₂, b₁) <;> norm_num [sgnBool]
          simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prod,
            Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, mul_one, Nat.cast_pow,
            Nat.cast_ofNat]
        · intro b₂ _ hbne
          let flip : (Fin r × Fin m → Bool) ≃ (Fin r × Fin m → Bool) :=
            { toFun := fun S p => if p = (j₁, b₁) then !S p else S p
              invFun := fun S p => if p = (j₁, b₁) then !S p else S p
              left_inv := fun S => by funext p; by_cases h : p = (j₁, b₁) <;> simp [h]
              right_inv := fun S => by funext p; by_cases h : p = (j₁, b₁) <;> simp [h] }
          have hneg : ∀ S : Fin r × Fin m → Bool,
              (sgnBool (flip S (j₁, b₁)) * sgnBool (flip S (j₂, b₁))) *
                (sgnBool (flip S (j₁, b₂)) * sgnBool (flip S (j₂, b₂))) =
              -((sgnBool (S (j₁, b₁)) * sgnBool (S (j₂, b₁))) *
                (sgnBool (S (j₁, b₂)) * sgnBool (S (j₂, b₂)))) := by
            intro S
            have hne1 : (j₂, b₁) ≠ (j₁, b₁) := fun h => hne (Prod.mk.inj h).1.symm
            have hne2 : (j₁, b₂) ≠ (j₁, b₁) := fun h => hbne (Prod.mk.inj h).2
            have hne3 : (j₂, b₂) ≠ (j₁, b₁) := fun h => hne (Prod.mk.inj h).1.symm
            simp only [flip, Equiv.coe_fn_mk, ↓reduceIte, hne1, hne2, hne3]
            cases S (j₁, b₁) <;> cases S (j₂, b₁) <;> cases S (j₁, b₂) <;> cases S (j₂, b₂) <;>
              norm_num [sgnBool]
          have hsum_neg : (∑ S : Fin r × Fin m → Bool,
                ((sgnBool (S (j₁, b₁)) * sgnBool (S (j₂, b₁))) *
                  (sgnBool (S (j₁, b₂)) * sgnBool (S (j₂, b₂))))) =
              -(∑ S : Fin r × Fin m → Bool,
                ((sgnBool (S (j₁, b₁)) * sgnBool (S (j₂, b₁))) *
                  (sgnBool (S (j₁, b₂)) * sgnBool (S (j₂, b₂))))) := by
            rw [← Finset.sum_neg_distrib, ← flip.sum_comp]
            exact Finset.sum_congr rfl fun S _ => hneg S
          linarith
        · simp
      rw [Finset.sum_congr rfl fun b₁ _ => hinner b₁, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_comm]
    calc ∑ S, signCrossEnergy S
        = ∑ j₁ : Fin r, ∑ j₂ : Fin r,
            if j₁ ≠ j₂ then ∑ S, (signRowDot S j₁ j₂) ^ 2 else 0 := by
          simp only [signCrossEnergy]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j₂ _ => ?_
          by_cases h : j₁ ≠ j₂
          · rw [Finset.sum_congr rfl fun _ _ => ite_eq_left h, ite_eq_left h]
          · rw [Finset.sum_congr rfl fun _ _ => ite_eq_right h, ite_eq_right h,
              Finset.sum_const_zero]
      _ ≤ ∑ _j₁ : Fin r, ∑ _j₂ : Fin r, (2 : ℝ) ^ (r * m) * (m : ℝ) := by
          refine Finset.sum_le_sum fun j₁ _ => Finset.sum_le_sum fun j₂ _ => ?_
          split_ifs with h
          · rw [hpair j₁ j₂ h]
          · positivity
      _ = (2 : ℝ) ^ (r * m) * ((r : ℝ) ^ 2 * (m : ℝ)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  let 𝒢 : Finset (Fin r × Fin m → Bool) :=
    Finset.univ.filter fun S => signCrossEnergy S ≤ 4 * (r : ℝ) ^ 2 * (m : ℝ)
  let bad := Finset.univ \ 𝒢
  have hbad_le : (bad.card : ℝ) * (4 * (r : ℝ) ^ 2 * (m : ℝ)) ≤
      (2 : ℝ) ^ (r * m) * ((r : ℝ) ^ 2 * (m : ℝ)) := by
    calc (bad.card : ℝ) * (4 * (r : ℝ) ^ 2 * (m : ℝ))
        = ∑ _S ∈ bad, (4 * (r : ℝ) ^ 2 * (m : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ S ∈ bad, signCrossEnergy S := Finset.sum_le_sum fun S hS => by
          have hnot : S ∉ 𝒢 := (Finset.mem_sdiff.mp hS).2
          simp only [𝒢, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
          exact hnot.le
      _ ≤ ∑ S : Fin r × Fin m → Bool, signCrossEnergy S :=
          Finset.sum_le_univ_sum_of_nonneg fun S =>
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
      _ ≤ (2 : ℝ) ^ (r * m) * ((r : ℝ) ^ 2 * (m : ℝ)) := hsum_cross
  have h4bad : 4 * bad.card ≤ 2 ^ (r * m) := by
    have hpos : (0 : ℝ) < (r : ℝ) ^ 2 * (m : ℝ) := by positivity
    have h1 : (4 * (bad.card : ℝ)) * ((r : ℝ) ^ 2 * (m : ℝ)) ≤
        (2 : ℝ) ^ (r * m) * ((r : ℝ) ^ 2 * (m : ℝ)) := by linarith
    have h2 := le_of_mul_le_mul_right h1 hpos
    exact_mod_cast h2
  have htot : 𝒢.card + bad.card = 2 ^ (r * m) := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ 𝒢)
    rw [add_comm] at h1
    simpa [bad, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] using h1
  have h𝒢_card_eq : 𝒢.card =
      (Finset.univ.filter fun S : Fin r × Fin m → Bool =>
        signCrossEnergy S ≤ 4 * (r : ℝ) ^ 2 * (m : ℝ)).card := rfl
  omega

/-- **Packing construction for `20 * r < d`**: constructs `M ≥ 2` rank-`≤ r` density matrices
`ρ a = (1 / r) ∑_j |ψ_{a,j}⟩⟨ψ_{a,j}|` with `3 * 2 ^ (3 r m / 8) ≤ 4 * M` (`m = d - r`),
pairwise fidelity `< 1 - 4 * δ`, and unit vectors `ψ_{a,j}` supported on `{j} ∪ {r, …, d - 1}`
with `‖ψ_{a,j} j‖² = 1 - α²` and `∑_{b} ‖ψ_{a,j} (r + b)‖² = α²` (`α = 5 √δ`). -/
theorem rankR_packing_exists {d r : ℕ} (hr1 : 1 ≤ r) (hratio : 20 * r < d)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 144000000) :
    let m : ℕ := d - r
    let α : ℝ := 5 * Real.sqrt δ
    ∃ (M : ℕ) (ψOf : Fin M → Fin r → EuclideanSpace ℂ (Fin d)),
      2 ≤ M ∧
      (3 : ℝ) * (2 : ℝ) ^ ((3 * ((r * m : ℕ) : ℝ)) / 8) ≤ 4 * (M : ℝ) ∧
      (∀ a j, ‖ψOf a j‖ = 1) ∧
      (∀ a j, ‖ψOf a j ⟨j.1, by omega⟩‖ ^ 2 = 1 - α ^ 2) ∧
      (∀ a j, ∑ b : Fin m, ‖ψOf a j ⟨r + b.1, by omega⟩‖ ^ 2 = α ^ 2) ∧
      (∀ a j (y : Fin d), y.1 ≠ j.1 → ¬ r ≤ y.1 → ψOf a j y = 0) ∧
      (∀ a, IsDensityMatrix (((1 : ℝ) / (r : ℝ)) • ∑ j : Fin r, pureState (ψOf a j))) ∧
      (∀ a, Matrix.rank (((1 : ℝ) / (r : ℝ)) • ∑ j : Fin r, pureState (ψOf a j)) ≤ r) ∧
      (∀ a₁ a₂ : Fin M, a₁ ≠ a₂ →
        rootFidelity (((1 : ℝ) / (r : ℝ)) • ∑ j : Fin r, pureState (ψOf a₁ j))
          (((1 : ℝ) / (r : ℝ)) • ∑ j : Fin r, pureState (ψOf a₂ j)) < 1 - 4 * δ) := by
  classical
  let m : ℕ := d - r
  have hm_ge19 : 19 * r ≤ m := by omega
  have hm_pos : 1 ≤ m := by omega
  let α : ℝ := 5 * Real.sqrt δ
  have hα_pos : 0 < α := by positivity
  have hα_le : α ≤ 1 / 4 := by
    have hsq : Real.sqrt δ ≤ 1 / 12000 := by
      rw [Real.sqrt_le_iff]; constructor <;> norm_num; linarith
    linarith
  have hα2_eq : α ^ 2 = 25 * δ := by
    simp only [α, mul_pow, Real.sq_sqrt hδ_pos.le]; ring
  let sgn : Bool → ℝ := sgnBool
  let rowDot : (Fin r × Fin m → Bool) → Fin r → Fin r → ℝ := signRowDot
  let crossEnergy : (Fin r × Fin m → Bool) → ℝ := signCrossEnergy
  let 𝒢 : Finset (Fin r × Fin m → Bool) :=
    Finset.univ.filter fun S => crossEnergy S ≤ 4 * (r : ℝ) ^ 2 * (m : ℝ)
  have h𝒢_dense : 3 * 2 ^ (r * m) ≤ 4 * 𝒢.card :=
    rankR_good_sign_matrix_card hr1 hm_pos
  -- Gilbert-Varshamov packing 𝒞 ⊆ 𝒢
  let eRM : Fin r × Fin m ≃ Fin (r * m) := finProdFinEquiv
  let 𝒢fin : Finset (Fin (r * m) → Bool) := 𝒢.image (fun S k => S (eRM.symm k))
  have h𝒢fin_card : 𝒢fin.card = 𝒢.card :=
    Finset.card_image_of_injective 𝒢 fun S₁ S₂ h => by funext p; simpa using congrFun h (eRM p)
  obtain ⟨𝒞fin, h𝒞_sub, h𝒞_sep, h𝒞_card⟩ := exists_hamming_packing 𝒢fin (h𝒢fin_card ▸ h𝒢_dense)
  have hrm_ge19 : 19 ≤ r * m := by nlinarith
  have hM_ge : 2 ≤ 𝒞fin.card := by
    have hpow : (2 : ℝ) ^ (2 : ℝ) ≤ (2 : ℝ) ^ ((3 * ((r * m : ℕ) : ℝ)) / 8) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have : (19 : ℝ) ≤ ((r * m : ℕ) : ℝ) := by exact_mod_cast hrm_ge19
        linarith)
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [← h4] at hpow
    have : (2 : ℝ) ≤ (𝒞fin.card : ℝ) := by linarith
    exact_mod_cast this
  let M := 𝒞fin.card
  let e𝒞 : Fin M ≃ 𝒞fin := ((Fintype.equivFin 𝒞fin).trans (finCongr (Fintype.card_coe 𝒞fin))).symm
  let sOf : Fin M → (Fin r × Fin m → Bool) := fun a p => (e𝒞 a).1 (eRM p)
  have hs_mem : ∀ a : Fin M, sOf a ∈ 𝒢 := by
    intro a
    rcases Finset.mem_image.mp (h𝒞_sub (e𝒞 a).2) with ⟨S, hS𝒢, hSeq⟩
    have heq : sOf a = S := by funext p; simpa [sOf] using (congrFun hSeq (eRM p)).symm
    rwa [heq]
  -- Define r-tuple pure-state mixtures ρ a on Fin d
  let ψOf : Fin M → Fin r → EuclideanSpace ℂ (Fin d) := fun a j =>
    WithLp.toLp 2 fun x : Fin d =>
      if x.1 = j.1 then (Real.sqrt (1 - α ^ 2) : ℂ)
      else if h : r ≤ x.1 then
        ((α / Real.sqrt (m : ℝ) * sgn (sOf a (j, ⟨x.1 - r, by omega⟩)) : ℝ) : ℂ)
      else 0
  have hψ_norm : ∀ a j, ‖ψOf a j‖ = 1 := by
    intro a j
    have hsq : ‖ψOf a j‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      let eD : Fin r ⊕ Fin m ≃ Fin d :=
        (finSumFinEquiv).trans (finCongr (by omega : r + m = d))
      rw [← eD.sum_comp, Fintype.sum_sum_type]
      have hleft : ∑ j' : Fin r, ‖ψOf a j (eD (Sum.inl j'))‖ ^ 2 = 1 - α ^ 2 := by
        rw [Finset.sum_eq_single j]
        · have hj : (eD (Sum.inl j)).1 = j.1 := by simp [eD]
          simp only [ψOf, hj, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
            sq_abs, Real.sq_sqrt (by nlinarith : 0 ≤ 1 - α ^ 2)]
        · intro j' _ hjne
          have h1 : (eD (Sum.inl j')).1 = j'.1 := by simp [eD]
          have hne : (eD (Sum.inl j')).1 ≠ j.1 := by rw [h1]; exact Fin.val_ne_of_ne hjne
          have hlt : ¬ r ≤ (eD (Sum.inl j')).1 := by rw [h1]; omega
          simp [ψOf, hne, hlt]
        · simp
      have hright : ∑ b : Fin m, ‖ψOf a j (eD (Sum.inr b))‖ ^ 2 = α ^ 2 := by
        have hterm : ∀ b : Fin m, ‖ψOf a j (eD (Sum.inr b))‖ ^ 2 = α ^ 2 / (m : ℝ) := by
          intro b
          have hb : (eD (Sum.inr b)).1 = r + b.1 := by simp [eD]
          have hne : (eD (Sum.inr b)).1 ≠ j.1 := by rw [hb]; omega
          have hge : r ≤ (eD (Sum.inr b)).1 := by rw [hb]; omega
          simp only [ψOf, hne, ↓reduceIte, hge, ↓reduceDIte, Complex.norm_real,
            Real.norm_eq_abs, sq_abs, mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
          have hs1 : sgn (sOf a (j, ⟨(eD (Sum.inr b)).1 - r, by omega⟩)) ^ 2 = 1 := by
            cases sOf a (j, ⟨(eD (Sum.inr b)).1 - r, by omega⟩) <;> norm_num [sgn, sgnBool]
          rw [hs1, mul_one]
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))
      rw [hleft, hright]; ring
    nlinarith [norm_nonneg (ψOf a j)]
  let ρ : Fin M → Matrix (Fin d) (Fin d) ℂ := fun a =>
    ((1 : ℝ) / (r : ℝ)) • ∑ j : Fin r, pureState (ψOf a j)
  have hρ_dens : ∀ a, IsDensityMatrix (ρ a) := by
    intro a
    refine ⟨(posSemidef_sum _ fun j _ => (isDensityMatrix_pureState (hψ_norm a j)).posSemidef).smul
      (by positivity), ?_⟩
    simp only [ρ, trace_smul, trace_sum]
    have h1 : ∀ j : Fin r, (pureState (ψOf a j)).trace = 1 := fun j =>
      (isDensityMatrix_pureState (hψ_norm a j)).trace_eq_one
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Complex.real_smul]
    have hrne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hrne]
  have hρ_rank : ∀ a, Matrix.rank (ρ a) ≤ r := by
    intro a
    have hrange : LinearMap.range (ρ a).mulVecLin ≤
        Submodule.span ℂ (Set.range fun j : Fin r => (WithLp.ofLp (ψOf a j) : Fin d → ℂ)) := by
      rintro _ ⟨v, rfl⟩
      have heq : (ρ a).mulVecLin v =
          ∑ j : Fin r, (((1 / (r : ℝ) : ℝ) : ℂ) * ∑ x, star (ψOf a j x) * v x) •
            (WithLp.ofLp (ψOf a j) : Fin d → ℂ) := by
        ext y
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, ρ, Matrix.smul_apply,
          Matrix.sum_apply, Finset.sum_apply, pureState_apply, Complex.real_smul, Pi.smul_apply,
          Finset.mul_sum, Finset.sum_mul, smul_eq_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => by ring
      rw [heq]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    calc Matrix.rank (ρ a) = Module.finrank ℂ (LinearMap.range (ρ a).mulVecLin) := rfl
      _ ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range fun j : Fin r =>
            (WithLp.ofLp (ψOf a j) : Fin d → ℂ))) := Submodule.finrank_mono hrange
      _ ≤ (Set.range fun j : Fin r => (WithLp.ofLp (ψOf a j) : Fin d → ℂ)).toFinset.card :=
          finrank_span_le_card _
      _ ≤ Fintype.card (Fin r) := by
          rw [Set.toFinset_range]
          exact Finset.card_image_le
      _ = r := Fintype.card_fin r
  -- Pairwise infidelity separation: for a₁ ≠ a₂, rootFidelity (ρ a₁) (ρ a₂) < 1 - 4 * δ
  have hfid_sep : ∀ a₁ a₂ : Fin M, a₁ ≠ a₂ → rootFidelity (ρ a₁) (ρ a₂) < 1 - 4 * δ := by
    intro a₁ a₂ hne
    have hpur_a : ∀ a : Fin M, (r : ℝ) * (ρ a * ρ a).trace.re ≤ 1 + (4 / 19) * α ^ 4 := by
      intro a
      have hinner : ∀ j₁ j₂ : Fin r,
          (pureState (ψOf a j₁) * pureState (ψOf a j₂)).trace.re =
            if j₁ = j₂ then 1 else (α ^ 2 / (m : ℝ)) ^ 2 * (rowDot (sOf a) j₁ j₂) ^ 2 := by
        intro j₁ j₂
        have htr : (pureState (ψOf a j₁) * pureState (ψOf a j₂)).trace =
            (∑ x : Fin d, star (ψOf a j₁ x) * ψOf a j₂ x) *
            star (∑ x : Fin d, star (ψOf a j₁ x) * ψOf a j₂ x) := by
          rw [mul_comm]
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState_apply,
            star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
        rw [htr, Complex.star_def, Complex.mul_conj']
        have hdot : ∑ x : Fin d, star (ψOf a j₁ x) * ψOf a j₂ x =
            if j₁ = j₂ then (1 : ℂ)
            else (((α ^ 2 / (m : ℝ)) * rowDot (sOf a) j₁ j₂ : ℝ) : ℂ) := by
          by_cases hj : j₁ = j₂
          · subst hj; simp only [↓reduceIte]
            have h1 := EuclideanSpace.norm_sq_eq (ψOf a j₁)
            rw [hψ_norm a j₁, one_pow] at h1
            have h2 : ∑ x : Fin d, star (ψOf a j₁ x) * ψOf a j₁ x =
                ((∑ x : Fin d, ‖ψOf a j₁ x‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.ofReal_sum]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
            rw [h2, ← h1, Complex.ofReal_one]
          · simp only [hj, ↓reduceIte]
            let eD : Fin r ⊕ Fin m ≃ Fin d :=
              (finSumFinEquiv).trans (finCongr (by omega : r + m = d))
            rw [← eD.sum_comp, Fintype.sum_sum_type]
            have hL0 : ∑ j' : Fin r, star (ψOf a j₁ (eD (Sum.inl j'))) *
                ψOf a j₂ (eD (Sum.inl j')) = 0 := by
              refine Finset.sum_eq_zero fun j' _ => ?_
              have hj' : (eD (Sum.inl j')).1 = j'.1 := by simp [eD]
              have hlt : ¬ r ≤ (eD (Sum.inl j')).1 := by rw [hj']; omega
              by_cases h1 : j' = j₁
              · subst h1
                have h2 : (eD (Sum.inl j')).1 ≠ j₂.1 := by rw [hj']; exact Fin.val_ne_of_ne hj
                simp [ψOf, h2, hlt]
              · have h1' : (eD (Sum.inl j')).1 ≠ j₁.1 := by rw [hj']; exact Fin.val_ne_of_ne h1
                simp [ψOf, h1', hlt]
            have hR : ∑ b : Fin m, star (ψOf a j₁ (eD (Sum.inr b))) *
                ψOf a j₂ (eD (Sum.inr b)) =
                (((α ^ 2 / (m : ℝ)) * rowDot (sOf a) j₁ j₂ : ℝ) : ℂ) := by
              simp only [rowDot, signRowDot, Finset.mul_sum, Complex.ofReal_sum]
              refine Finset.sum_congr rfl fun b _ => ?_
              have hb : (eD (Sum.inr b)).1 = r + b.1 := by simp [eD]
              have hne1 : (eD (Sum.inr b)).1 ≠ j₁.1 := by rw [hb]; omega
              have hne2 : (eD (Sum.inr b)).1 ≠ j₂.1 := by rw [hb]; omega
              have hge : r ≤ (eD (Sum.inr b)).1 := by rw [hb]; omega
              have hsub : (⟨(eD (Sum.inr b)).1 - r, by omega⟩ : Fin m) = b := by
                apply Fin.ext; simp [hb]
              simp only [ψOf, hne1, hne2, ↓reduceIte, hge, ↓reduceDIte, hsub,
                Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
              congr 1
              field_simp [(Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < m)).ne',
                (show (m : ℝ) ≠ 0 by positivity)]
              rw [Real.sq_sqrt (Nat.cast_nonneg m)]
              ring
            rw [hL0, zero_add, hR]
        rw [hdot]
        split_ifs
        · simp
        · rw [Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_pow, Complex.ofReal_re,
            sq_abs, mul_pow]
      have hsq_exp : (r : ℝ) * (ρ a * ρ a).trace.re =
          (1 / (r : ℝ)) * ∑ j₁ : Fin r, ∑ j₂ : Fin r,
            (pureState (ψOf a j₁) * pureState (ψOf a j₂)).trace.re := by
        simp only [ρ, Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum,
          trace_smul, trace_sum, Complex.real_smul, Complex.re_sum, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        have hr_ne : (r : ℝ) ≠ 0 := by positivity
        simp_rw [← Finset.mul_sum]
        rw [← mul_assoc, ← mul_assoc, mul_one_div_cancel hr_ne, one_mul]
        congr 1
        exact Finset.sum_comm
      rw [hsq_exp]
      simp_rw [hinner]
      have hsplit : ∑ j₁ : Fin r, ∑ j₂ : Fin r,
          (if j₁ = j₂ then (1 : ℝ) else (α ^ 2 / (m : ℝ)) ^ 2 * (rowDot (sOf a) j₁ j₂) ^ 2) =
          (r : ℝ) + (α ^ 2 / (m : ℝ)) ^ 2 * crossEnergy (sOf a) := by
        have h1 : ∀ j₁ j₂ : Fin r,
            (if j₁ = j₂ then (1 : ℝ) else (α ^ 2 / (m : ℝ)) ^ 2 * (rowDot (sOf a) j₁ j₂) ^ 2) =
            (if j₁ = j₂ then (1 : ℝ) else 0) +
            (α ^ 2 / (m : ℝ)) ^ 2 * (if j₁ ≠ j₂ then (rowDot (sOf a) j₁ j₂) ^ 2 else 0) := by
          intro j₁ j₂; by_cases h : j₁ = j₂ <;> simp [h]
        simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        simp [Finset.sum_ite_eq]
      rw [hsplit]
      have hgood : crossEnergy (sOf a) ≤ 4 * (r : ℝ) ^ 2 * (m : ℝ) :=
        (Finset.mem_filter.mp (hs_mem a)).2
      have hrm : 19 * (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge19
      have hr_ne : (r : ℝ) ≠ 0 := by positivity
      have hm_ne : (m : ℝ) ≠ 0 := by positivity
      calc (1 / (r : ℝ)) * ((r : ℝ) + (α ^ 2 / (m : ℝ)) ^ 2 * crossEnergy (sOf a))
          ≤ (1 / (r : ℝ)) * ((r : ℝ) + (α ^ 2 / (m : ℝ)) ^ 2 * (4 * (r : ℝ) ^ 2 * (m : ℝ))) := by
            gcongr
        _ = 1 + 4 * ((r : ℝ) / (m : ℝ)) * α ^ 4 := by field_simp [hr_ne, hm_ne]
        _ ≤ 1 + (4 / 19) * α ^ 4 := by
            have hdiv : (r : ℝ) / (m : ℝ) ≤ 1 / 19 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
            nlinarith [pow_nonneg hα_pos.le 4]
    have hhs_lb : (1 - α ^ 2) * α ^ 2 ≤ (r : ℝ) * hilbertSchmidtNorm (ρ a₁ - ρ a₂) ^ 2 := by
      have hdiff_ne : (e𝒞 a₁).1 ≠ (e𝒞 a₂).1 := fun h => hne (e𝒞.injective (Subtype.ext h))
      have hham := h𝒞_sep (e𝒞 a₁).1 (e𝒞 a₁).2 (e𝒞 a₂).1 (e𝒞 a₂).2 hdiff_ne
      have hham_p : r * m ≤
        8 * (Finset.univ.filter fun p : Fin r × Fin m => sOf a₁ p ≠ sOf a₂ p).card := by
        have hce : (Finset.univ.filter fun p : Fin r × Fin m => sOf a₁ p ≠ sOf a₂ p).card =
            (Finset.univ.filter fun k : Fin (r * m) => (e𝒞 a₁).1 k ≠ (e𝒞 a₂).1 k).card :=
          Finset.card_bij (fun p _ => eRM p) (fun p hp => by simpa [sOf] using hp)
            (fun _ _ _ _ h => eRM.injective h)
            (fun k hk => ⟨eRM.symm k, by simpa [sOf] using hk, by simp⟩)
        rw [hce]; exact hham
      have hnorm_sum : hilbertSchmidtNorm (ρ a₁ - ρ a₂) ^ 2 =
          ∑ x : Fin d, ∑ y : Fin d, ‖(ρ a₁ - ρ a₂) x y‖ ^ 2 := by
        rw [hilbertSchmidtNorm_sq]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
          Complex.re_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [hnorm_sum]
      let eD : Fin r ⊕ Fin m ≃ Fin d :=
        (finSumFinEquiv).trans (finCongr (by omega : r + m = d))
      have hge_off : 2 * ∑ j : Fin r, ∑ b : Fin m,
            ‖(ρ a₁ - ρ a₂) (eD (Sum.inl j)) (eD (Sum.inr b))‖ ^ 2 ≤
          ∑ x : Fin d, ∑ y : Fin d, ‖(ρ a₁ - ρ a₂) x y‖ ^ 2 := by
        rw [← eD.sum_comp, Fintype.sum_sum_type]
        have hsym : ∑ b : Fin m, ∑ j : Fin r, ‖(ρ a₁ -
          ρ a₂) (eD (Sum.inr b)) (eD (Sum.inl j))‖ ^ 2 =
            ∑ j : Fin r, ∑ b : Fin m, ‖(ρ a₁ - ρ a₂) (eD (Sum.inl j)) (eD (Sum.inr b))‖ ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
          have hH : (ρ a₁ - ρ a₂)ᴴ = ρ a₁ - ρ a₂ :=
            ((hρ_dens a₁).posSemidef.isHermitian.sub (hρ_dens a₂).posSemidef.isHermitian).eq
          have hent := congrFun (congrFun hH (eD (Sum.inr b))) (eD (Sum.inl j))
          simp only [conjTranspose_apply] at hent
          rw [← hent, norm_star]
        have h1 : ∑ j : Fin r, ∑ b : Fin m, ‖(ρ a₁ - ρ a₂) (eD (Sum.inl j)) (eD (Sum.inr b))‖ ^ 2 ≤
            ∑ j : Fin r, ∑ y : Fin d, ‖(ρ a₁ - ρ a₂) (eD (Sum.inl j)) y‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← eD.sum_comp, Fintype.sum_sum_type]
          linarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin r)))
            fun j' _ => sq_nonneg ‖(ρ a₁ - ρ a₂) (eD (Sum.inl j)) (eD (Sum.inl j'))‖]
        have h2 : ∑ b : Fin m, ∑ j : Fin r, ‖(ρ a₁ - ρ a₂) (eD (Sum.inr b)) (eD (Sum.inl j))‖ ^ 2 ≤
            ∑ b : Fin m, ∑ y : Fin d, ‖(ρ a₁ - ρ a₂) (eD (Sum.inr b)) y‖ ^ 2 := by
          refine Finset.sum_le_sum fun b _ => ?_
          rw [← eD.sum_comp, Fintype.sum_sum_type]
          linarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin m)))
            fun b' _ => sq_nonneg ‖(ρ a₁ - ρ a₂) (eD (Sum.inr b)) (eD (Sum.inr b'))‖]
        linarith
      have hentry : ∀ (j : Fin r) (b : Fin m),
          ‖(ρ a₁ - ρ a₂) (eD (Sum.inl j)) (eD (Sum.inr b))‖ ^ 2 =
          if sOf a₁ (j, b) ≠ sOf a₂ (j, b) then
            4 * (1 - α ^ 2) * α ^ 2 / ((r : ℝ) ^ 2 * (m : ℝ))
          else 0 := by
        intro j b
        have hj : (eD (Sum.inl j)).1 = j.1 := by simp [eD]
        have hb : (eD (Sum.inr b)).1 = r + b.1 := by simp [eD]
        have hval_a : ∀ a : Fin M,
            ρ a (eD (Sum.inl j)) (eD (Sum.inr b)) =
            (((1 / (r : ℝ)) * Real.sqrt (1 - α ^ 2) * (α / Real.sqrt (m : ℝ)) *
              sgn (sOf a (j, b)) : ℝ) : ℂ) := by
          intro a
          simp only [ρ, Matrix.smul_apply, Matrix.sum_apply, pureState_apply, Complex.real_smul]
          rw [Finset.sum_eq_single j]
          · have hne : (eD (Sum.inr b)).1 ≠ j.1 := by rw [hb]; omega
            have hge : r ≤ (eD (Sum.inr b)).1 := by rw [hb]; omega
            have hsub : (⟨(eD (Sum.inr b)).1 - r, by omega⟩ : Fin m) = b := by
              apply Fin.ext; simp [hb]
            simp only [ψOf, hj, ↓reduceIte, hne, hge, ↓reduceDIte, hsub,
              Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
            congr 1; ring
          · intro j' _ hjne
            have h1 : (eD (Sum.inl j)).1 ≠ j'.1 := by rw [hj]; exact Fin.val_ne_of_ne (Ne.symm hjne)
            have hlt : ¬ r ≤ (eD (Sum.inl j)).1 := by rw [hj]; omega
            simp [ψOf, h1, hlt]
          · simp
        rw [Matrix.sub_apply, hval_a a₁, hval_a a₂, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, sq_abs]
        have hdiff_s : (sgn (sOf a₁ (j, b)) - sgn (sOf a₂ (j, b))) ^ 2 =
            if sOf a₁ (j, b) ≠ sOf a₂ (j, b) then 4 else 0 := by
          cases sOf a₁ (j, b) <;> cases sOf a₂ (j, b) <;> norm_num [sgn, sgnBool]
        have hfac : ((1 / (r : ℝ)) * Real.sqrt (1 -
          α ^ 2) * (α / Real.sqrt (m : ℝ)) * sgn (sOf a₁ (j, b)) -
            (1 / (r : ℝ)) * Real.sqrt (1 -
              α ^ 2) * (α / Real.sqrt (m : ℝ)) * sgn (sOf a₂ (j, b))) ^ 2 =
            (1 - α ^ 2) * α ^ 2 / ((r : ℝ) ^ 2 * (m : ℝ)) *
              (sgn (sOf a₁ (j, b)) - sgn (sOf a₂ (j, b))) ^ 2 := by
          have h1 : (Real.sqrt (1 - α ^ 2)) ^ 2 = 1 - α ^ 2 := Real.sq_sqrt (by nlinarith)
          have h2 : (Real.sqrt (m : ℝ)) ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
          have hmne : (m : ℝ) ≠ 0 := by positivity
          have hrne : (r : ℝ) ≠ 0 := by positivity
          calc ((1 / (r : ℝ)) * Real.sqrt (1 -
            α ^ 2) * (α / Real.sqrt (m : ℝ)) * sgn (sOf a₁ (j, b)) -
                (1 / (r : ℝ)) * Real.sqrt (1 -
                  α ^ 2) * (α / Real.sqrt (m : ℝ)) * sgn (sOf a₂ (j, b))) ^ 2
              = ((1 / (r : ℝ)) ^ 2 * Real.sqrt (1 - α ^ 2) ^ 2 * (α ^ 2 / Real.sqrt (m : ℝ) ^ 2)) *
                  (sgn (sOf a₁ (j, b)) - sgn (sOf a₂ (j, b))) ^ 2 := by ring
            _ = _ := by rw [h1, h2]; field_simp [hrne, hmne]
        rw [hfac, hdiff_s]
        split_ifs <;> ring
      set kCard : ℝ := ((Finset.univ.filter fun p : Fin r × Fin m => sOf a₁ p ≠ sOf a₂ p).card : ℝ)
      have hsum_off : 2 * ∑ j : Fin r, ∑ b : Fin m,
            ‖(ρ a₁ - ρ a₂) (eD (Sum.inl j)) (eD (Sum.inr b))‖ ^ 2 =
          kCard * (8 * (1 - α ^ 2) * α ^ 2 / ((r : ℝ) ^ 2 * (m : ℝ))) := by
        simp_rw [hentry, ← Fintype.sum_prod_type']
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        dsimp only [kCard]; ring
      have hham_real : (r : ℝ) * (m : ℝ) ≤ 8 * kCard := by
        dsimp only [kCard]; exact_mod_cast hham_p
      have hprod : (1 - α ^ 2) * α ^ 2 ≤
          (r : ℝ) * (kCard * (8 * (1 - α ^ 2) * α ^ 2 / ((r : ℝ) ^ 2 * (m : ℝ)))) := by
        have hrne : (r : ℝ) ≠ 0 := by positivity
        have hmne : (m : ℝ) ≠ 0 := by positivity
        have hrew : (r : ℝ) * (kCard * (8 * (1 - α ^ 2) * α ^ 2 / ((r : ℝ) ^ 2 * (m : ℝ)))) =
            (8 * kCard) * ((1 - α ^ 2) * α ^ 2 / ((r : ℝ) * (m : ℝ))) := by
          field_simp [hrne, hmne]
        rw [hrew]
        calc (1 - α ^ 2) * α ^ 2
            = ((r : ℝ) * (m : ℝ)) * ((1 - α ^ 2) * α ^ 2 / ((r : ℝ) * (m : ℝ))) := by
              field_simp [hrne, hmne]
          _ ≤ _ := mul_le_mul_of_nonneg_right hham_real (by
              have h1m : 0 ≤ 1 - α ^ 2 := by nlinarith only [hα_le, hα_pos]
              positivity)
      nlinarith only [hge_off, hsum_off, hprod, show (0 : ℝ) < (r : ℝ) by positivity]
    have htr_id : 2 * (ρ a₁ * ρ a₂).trace.re =
        (ρ a₁ * ρ a₁).trace.re + (ρ a₂ * ρ a₂).trace.re - hilbertSchmidtNorm (ρ a₁ - ρ a₂) ^ 2 := by
      have hH1 := (hρ_dens a₁).posSemidef.isHermitian
      have hH2 := (hρ_dens a₂).posSemidef.isHermitian
      rw [hilbertSchmidtNorm_sq, conjTranspose_sub, hH1.eq, hH2.eq, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_sub, trace_sub, trace_sub, trace_sub, Matrix.trace_mul_comm (ρ a₂) (ρ a₁)]
      simp only [Complex.sub_re]; ring
    have hf_sq : rootFidelity (ρ a₁) (ρ a₂) ^ 2 ≤ 1 - α ^ 2 / 3 := by
      have hcs := rootFidelity_sq_le_rank_mul_trace_mul (hρ_dens a₁) (hρ_dens a₂) (hρ_rank a₁)
      have h1 := hpur_a a₁
      have h2 := hpur_a a₂
      have hα2_le : α ^ 2 ≤ 1 / 16 := by nlinarith only [hα_le, hα_pos]
      have hα4 : α ^ 4 ≤ (1 / 16) * α ^ 2 := by nlinarith only [hα2_le, sq_nonneg α]
      have hhs_lb' : α ^ 2 - α ^ 4 ≤ (r : ℝ) * hilbertSchmidtNorm (ρ a₁ - ρ a₂) ^ 2 := by
        linear_combination hhs_lb
      have htr_mul : 2 * ((r : ℝ) * (ρ a₁ * ρ a₂).trace.re) =
          (r : ℝ) * (ρ a₁ * ρ a₁).trace.re + (r : ℝ) * (ρ a₂ * ρ a₂).trace.re -
          (r : ℝ) * hilbertSchmidtNorm (ρ a₁ - ρ a₂) ^ 2 := by
        linear_combination (r : ℝ) * htr_id
      linarith only [hcs, h1, h2, hα4, hhs_lb', htr_mul, sq_nonneg α]
    have hfid_nn : 0 ≤ rootFidelity (ρ a₁) (ρ a₂) := rootFidelity_nonneg _ _
    have h4δ : 1 - 4 * δ > 0 := by linarith only [hδ_le]
    have hlt_sq : rootFidelity (ρ a₁) (ρ a₂) ^ 2 < (1 - 4 * δ) ^ 2 := by
      rw [hα2_eq] at hf_sq
      nlinarith only [hf_sq, hδ_pos, sq_nonneg δ]
    nlinarith only [hlt_sq, hfid_nn, h4δ]
  refine ⟨M, ψOf, hM_ge, h𝒞_card, hψ_norm, ?_, ?_, ?_, hρ_dens, hρ_rank, hfid_sep⟩
  · intro a j
    simp only [ψOf, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (by nlinarith only [hα_le, hα_pos] : 0 ≤ 1 - α ^ 2)]
    rfl
  · intro a j
    have hterm : ∀ b : Fin m, ‖ψOf a j ⟨r + b.1, by omega⟩‖ ^ 2 = α ^ 2 / (m : ℝ) := by
      intro b
      have hne : r + b.1 ≠ j.1 := by omega
      have hge : r ≤ r + b.1 := by omega
      simp only [ψOf, hne, ↓reduceIte, hge, ↓reduceDIte, Complex.norm_real,
        Real.norm_eq_abs, sq_abs, mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
      have hs1 : sgn (sOf a (j, ⟨r + b.1 - r, by omega⟩)) ^ 2 = 1 := by
        cases sOf a (j, ⟨r + b.1 - r, by omega⟩) <;> norm_num [sgn, sgnBool]
      rw [hs1, mul_one]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))
  · intro a j y hne hlt
    simp [ψOf, hne, hlt]

/-- Multipartite subadditivity of von Neumann entropy over `Fin s`. -/
theorem vonNeumannEntropy_le_sum_marginals :
    ∀ {s : ℕ} {κ : Fin s → Type*} [∀ j, Fintype (κ j)] [∀ j, DecidableEq (κ j)]
      {ω : Matrix ((j : Fin s) → κ j) ((j : Fin s) → κ j) ℂ}, IsDensityMatrix ω →
      vonNeumannEntropy ω ≤ ∑ j : Fin s,
        vonNeumannEntropy (Matrix.of fun (a b : κ j) =>
          ∑ g : (i : Fin s) → κ i, if g j = a then ω g (Function.update g j b) else 0) := by
  intro s
  induction s with
  | zero =>
    intro κ _ _ ω hω
    have hcard : Fintype.card ((j : Fin 0) → κ j) = 1 := by simp
    have hle := vonNeumannEntropy_le_logb_card hω
    rw [hcard, Nat.cast_one, Real.logb_one] at hle
    simpa using hle
  | succ s' ih =>
    intro κ _ _ ω hω
    let eSplit : ((j : Fin (s' + 1)) → κ j) ≃ κ 0 × ((j : Fin s') → κ j.succ) :=
      { toFun := fun g => (g 0, fun j => g j.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun g => by funext j; refine Fin.cases (by simp) (fun i => by simp) j
        right_inv := fun ⟨a, g⟩ => by ext <;> simp }
    let Vsp : Matrix (κ 0 × ((j : Fin s') → κ j.succ)) ((j : Fin (s' + 1)) → κ j) ℂ :=
      Matrix.of fun p g => if eSplit g = p then 1 else 0
    have hVsp : Vspᴴ * Vsp = 1 := by
      ext g₁ g₂
      simp only [Matrix.mul_apply, conjTranspose_apply, Vsp, of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (eSplit g₁)]
      · by_cases h : g₁ = g₂
        · subst h; simp
        · have hne : eSplit g₂ ≠ eSplit g₁ := fun hc => h (eSplit.injective hc.symm)
          simp [h, hne]
      · intro p _ hp; simp [Ne.symm hp]
      · simp
    let ω' := Vsp * ω * Vspᴴ
    have hω'_d : IsDensityMatrix ω' := by
      refine ⟨hω.posSemidef.mul_mul_conjTranspose_same Vsp, ?_⟩
      rw [Matrix.trace_mul_cycle, hVsp, Matrix.one_mul, hω.trace_eq_one]
    have hent_eq : vonNeumannEntropy ω = vonNeumannEntropy ω' :=
      (vonNeumannEntropy_conj_isometry hVsp hω.posSemidef.isHermitian).symm
    have hsub := vonNeumannEntropy_subadditivity hω'_d
    have hptR : partialTraceRight ω' = Matrix.of fun (a b : κ 0) =>
        ∑ g : (i : Fin (s' + 1)) →
          κ i, if g 0 = a then ω g (Function.update g 0 b) else 0 := by
      ext a b
      simp only [partialTraceRight_apply, ω', Matrix.mul_apply, conjTranspose_apply, Vsp,
        of_apply]
      have hent : ∀ g' : (j : Fin s') → κ j.succ,
          (∑ x, (∑ y, (if eSplit y = (a, g') then (1 : ℂ) else 0) * ω y x) *
            star (if eSplit x = (b, g') then (1 : ℂ) else 0)) =
          ω (Fin.cons a g') (Fin.cons b g') := by
        intro g'
        rw [Finset.sum_eq_single (Fin.cons b g')]
        · rw [Finset.sum_eq_single (Fin.cons a g')]
          · simp [eSplit]
          · intro y _ hy
            have hne : eSplit y ≠ (a, g') := fun hc =>
              hy (by rw [← eSplit.symm_apply_apply y, hc]; rfl)
            simp [hne]
          · simp
        · intro x _ hx
          have hne : eSplit x ≠ (b, g') := fun hc =>
            hx (by rw [← eSplit.symm_apply_apply x, hc]; rfl)
          simp [hne]
        · simp
      simp_rw [hent]
      conv_rhs => rw [← eSplit.symm.sum_comp, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a]
      · refine Finset.sum_congr rfl fun g' _ => ?_
        simp only [eSplit, Equiv.coe_fn_symm_mk, Fin.cons_zero, ↓reduceIte]
        congr 1; funext j; refine Fin.cases (by simp) (fun i => by simp [Fin.succ_ne_zero]) j
      · intro a' _ ha'; exact Finset.sum_eq_zero fun g' _ => by simp [eSplit, ha']
      · simp
    have hptL : partialTraceLeft ω' = Matrix.of fun (g₁ g₂ : (j : Fin s') → κ j.succ) =>
        ∑ a : κ 0, ω (Fin.cons a g₁) (Fin.cons a g₂) := by
      ext g₁ g₂
      simp only [partialTraceLeft_apply, ω', Matrix.mul_apply, conjTranspose_apply, Vsp,
        of_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single (Fin.cons a g₂)]
      · rw [Finset.sum_eq_single (Fin.cons a g₁)]
        · simp [eSplit]
        · intro y _ hy
          have hne : eSplit y ≠ (a, g₁) := fun hc =>
            hy (by rw [← eSplit.symm_apply_apply y, hc]; rfl)
          simp [hne]
        · simp
      · intro x _ hx
        have hne : eSplit x ≠ (a, g₂) := fun hc =>
          hx (by rw [← eSplit.symm_apply_apply x, hc]; rfl)
        simp [hne]
      · simp
    have hptL_d : IsDensityMatrix (partialTraceLeft ω') := hω'_d.partialTraceLeft
    have hih := ih hptL_d
    have hptL_marg : ∀ j : Fin s',
        (Matrix.of fun (a b : κ j.succ) =>
          ∑ g : (i : Fin s') → κ i.succ,
            if g j = a then partialTraceLeft ω' g (Function.update g j b) else 0) =
        (Matrix.of fun (a b : κ j.succ) =>
          ∑ g : (i : Fin (s' + 1)) → κ i,
            if g j.succ = a then ω g (Function.update g j.succ b) else 0) := by
      intro j
      ext a b
      simp only [of_apply, hptL]
      conv_rhs => rw [← eSplit.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      by_cases hgj : g j = a
      · simp only [hgj, ↓reduceIte, eSplit, Equiv.coe_fn_symm_mk, Fin.cons_succ]
        refine Finset.sum_congr rfl fun c _ => ?_
        congr 1; funext i
        refine Fin.cases (by rw [Function.update_of_ne (Fin.succ_ne_zero j).symm]; simp)
          (fun i' => ?_) i
        by_cases hi : i' = j
        · subst hi; simp
        · simp [hi]
      · simp only [hgj, ↓reduceIte, eSplit, Equiv.coe_fn_symm_mk, Fin.cons_succ,
          Finset.sum_const_zero]
    rw [Fin.sum_univ_succ, hent_eq]
    rw [hptR] at hsub
    simp_rw [hptL_marg] at hih
    linarith

/-- Block-diagonal von Neumann entropy identity on `(Fin n → Fin r) × (Fin n → Fin d)`. -/
theorem rankR_block_diagonal_entropy {n d r : ℕ} (hr1 : 1 ≤ r)
    (B : (Fin n → Fin r) → Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (hB : ∀ f, IsDensityMatrix (B f)) :
    vonNeumannEntropy (Matrix.of fun (p₁ p₂ : (Fin n → Fin r) × (Fin n → Fin d)) =>
        if p₁.1 = p₂.1 then (((1 : ℝ) / ((r : ℝ) ^ n) : ℝ) : ℂ) * B p₁.1 p₁.2 p₂.2 else 0) =
      (n : ℝ) * Real.logb 2 (r : ℝ) +
        ((1 : ℝ) / ((r : ℝ) ^ n)) * ∑ f : Fin n → Fin r, vonNeumannEntropy (B f) := by
  let T : Matrix ((Fin n → Fin r) × (Fin n → Fin d))
      ((Fin n → Fin r) × (Fin n → Fin d)) ℂ :=
    Matrix.of fun p₁ p₂ =>
      if p₁.1 = p₂.1 then (((1 : ℝ) / ((r : ℝ) ^ n) : ℝ) : ℂ) * B p₁.1 p₁.2 p₂.2 else 0
  let hBH : ∀ f, (B f).IsHermitian := fun f => (hB f).posSemidef.isHermitian
  let U : Matrix ((Fin n → Fin r) × (Fin n → Fin d))
      ((Fin n → Fin r) × (Fin n → Fin d)) ℂ :=
    Matrix.of fun p₁ p₂ =>
      if p₁.1 = p₂.1 then
        ((hBH p₁.1).eigenvectorUnitary : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) p₁.2 p₂.2
      else 0
  have hU_diag : Uᴴ * T * U = Matrix.diagonal fun p : (Fin n → Fin r) × (Fin n → Fin d) =>
      ((((1 : ℝ) / ((r : ℝ) ^ n)) * (hBH p.1).eigenvalues p.2 : ℝ) : ℂ) := by
    ext ⟨f₁, x₁⟩ ⟨f₂, x₂⟩
    simp only [Matrix.mul_apply, conjTranspose_apply, U, T, of_apply, Matrix.diagonal_apply,
      Prod.mk.injEq, Fintype.sum_prod_type]
    have hstep1 : ∀ y : Fin n → Fin d,
        ∑ f : Fin n → Fin r, ∑ x : Fin n → Fin d,
          star (if f = f₁ then
              ((hBH f).eigenvectorUnitary : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) x x₁
            else 0) *
            (if f = f₂ then (((1 : ℝ) / ((r : ℝ) ^ n) : ℝ) : ℂ) * B f x y else 0) =
        if f₁ = f₂ then (((1 : ℝ) / ((r : ℝ) ^ n) : ℝ) : ℂ) *
          (((hBH f₁).eigenvectorUnitary : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)ᴴ * B f₁) x₁ y
        else 0 := by
      intro y
      rw [Finset.sum_eq_single f₁]
      · by_cases hf : f₁ = f₂
        · subst hf
          simp only [↓reduceIte, Matrix.mul_apply, conjTranspose_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring
        · simp [hf]
      · intro f _ hf; exact Finset.sum_eq_zero fun x _ => by simp [hf]
      · simp
    rw [Finset.sum_eq_single f₂]
    · simp_rw [hstep1]
      by_cases hf : f₁ = f₂
      · subst hf
        simp only [↓reduceIte, true_and]
        set Uf : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
          ((hBH f₁).eigenvectorUnitary : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
        have hUu' : Ufᴴ * Uf = 1 := Matrix.mem_unitaryGroup_iff'.mp (hBH f₁).eigenvectorUnitary.2
        have hdiag_f : Ufᴴ * B f₁ * Uf =
            Matrix.diagonal fun x => ((hBH f₁).eigenvalues x : ℂ) := by
          have hs : B f₁ =
              Uf * Matrix.diagonal (fun x => ((hBH f₁).eigenvalues x : ℂ)) * Ufᴴ := by
            simpa [Uf, Matrix.star_eq_conjTranspose,
              Function.comp_def] using (hBH f₁).spectral_theorem
          conv_lhs => rw [hs]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Ufᴴ Uf, hUu', Matrix.one_mul, Matrix.mul_one]
        have hpull : ∑ x : Fin n → Fin d,
            (((1 : ℝ) / ((r : ℝ) ^ n) : ℝ) : ℂ) * (Ufᴴ * B f₁) x₁ x * Uf x x₂ =
            (((1 : ℝ) / ((r : ℝ) ^ n) : ℝ) : ℂ) * (Ufᴴ * B f₁ * Uf) x₁ x₂ := by
          rw [Matrix.mul_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring
        rw [hpull, hdiag_f, Matrix.diagonal_apply]
        by_cases hx : x₁ = x₂ <;> simp [hx, Complex.ofReal_mul]
      · simp [hf]
    · intro f _ hf; exact Finset.sum_eq_zero fun y _ => by simp [hf]
    · simp
  have hTh : T.IsHermitian := by
    ext ⟨f₁, x₁⟩ ⟨f₂, x₂⟩
    simp only [conjTranspose_apply, T, of_apply]
    by_cases h : f₁ = f₂
    · subst h
      simp only [↓reduceIte, star_mul', Complex.star_def, Complex.conj_ofReal]
      have h1 := congrFun (congrFun (hBH f₁).eq x₁) x₂
      simpa [conjTranspose_apply] using congrArg ((((1 : ℝ) / ((r : ℝ) ^ n) : ℝ) : ℂ) * ·) h1
    · simp [h, Ne.symm h]
  have hU_iso' : (Uᴴ)ᴴ * Uᴴ = 1 := by
    rw [conjTranspose_conjTranspose]
    ext ⟨f₁, x₁⟩ ⟨f₂, x₂⟩
    simp only [Matrix.mul_apply, conjTranspose_apply, U, of_apply, Matrix.one_apply,
      Prod.mk.injEq, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single f₁]
    · by_cases hf : f₁ = f₂
      · subst hf
        simp only [↓reduceIte, true_and]
        set Uf : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
          ((hBH f₁).eigenvectorUnitary : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
        have hUu : Uf * Ufᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (hBH f₁).eigenvectorUnitary.2
        exact congrFun (congrFun hUu x₁) x₂
      · simp [hf, Ne.symm hf]
    · intro f _ hf; exact Finset.sum_eq_zero fun x _ => by simp [Ne.symm hf]
    · simp
  have hconj := vonNeumannEntropy_conj_isometry hU_iso' hTh
  rw [conjTranspose_conjTranspose, hU_diag, vonNeumannEntropy_diagonal] at hconj
  rw [← hconj, Fintype.sum_prod_type]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hterm : ∀ f : Fin n → Fin r,
      ∑ x : Fin n → Fin d,
        Real.negMulLog (((1 : ℝ) / ((r : ℝ) ^ n)) * (hBH f).eigenvalues x) =
      ((1 : ℝ) / ((r : ℝ) ^ n)) * (Real.log ((r : ℝ) ^ n) +
        ∑ x : Fin n → Fin d, Real.negMulLog ((hBH f).eigenvalues x)) := by
    intro f
    have hsum1 : ∑ x : Fin n → Fin d, (hBH f).eigenvalues x = 1 := by
      set Uf : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
        ((hBH f).eigenvectorUnitary : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
      have hUu' : Ufᴴ * Uf = 1 := Matrix.mem_unitaryGroup_iff'.mp (hBH f).eigenvectorUnitary.2
      have hs : B f = Uf * Matrix.diagonal (fun x => ((hBH f).eigenvalues x : ℂ)) * Ufᴴ := by
        simpa [Uf, Matrix.star_eq_conjTranspose, Function.comp_def] using (hBH f).spectral_theorem
      have htr : (B f).trace = ∑ x : Fin n → Fin d, ((hBH f).eigenvalues x : ℂ) := by
        conv_lhs => rw [hs]
        rw [Matrix.trace_mul_cycle, hUu', Matrix.one_mul]
        simp [Matrix.trace, Matrix.diag_apply]
      have h := congrArg Complex.re htr
      simpa [(hB f).trace_eq_one] using h.symm
    have h1 : ∀ x, Real.negMulLog (((1 : ℝ) / ((r : ℝ) ^ n)) * (hBH f).eigenvalues x) =
        ((1 : ℝ) / ((r : ℝ) ^ n)) * ((hBH f).eigenvalues x * Real.log ((r : ℝ) ^ n) +
          Real.negMulLog ((hBH f).eigenvalues x)) := by
      intro x
      simp only [Real.negMulLog]
      by_cases hx : (hBH f).eigenvalues x = 0
      · simp [hx]
      · have hpos : 0 < (hBH f).eigenvalues x :=
          lt_of_le_of_ne ((hB f).posSemidef.eigenvalues_nonneg x) (Ne.symm hx)
        rw [Real.log_mul (by positivity) hpos.ne', Real.log_div one_ne_zero (by positivity),
          Real.log_one]
        ring
    simp_rw [h1, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, hsum1, one_mul]
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
  have hvn : ∀ f, ∑ x : Fin n → Fin d, Real.negMulLog ((hBH f).eigenvalues x) =
      Real.log 2 * vonNeumannEntropy (B f) := fun f => by
    rw [vonNeumannEntropy_eq_sum_eigenvalues (hBH f), mul_div_cancel₀ _ hlog2.ne']
  simp_rw [hvn, ← Finset.mul_sum, Real.log_pow, Real.logb]
  have hrn : (r : ℝ) ^ n ≠ 0 := by positivity
  field_simp [hlog2.ne', hrn]


end RankRPacking

end

end Papers.arxiv_2209_02240
