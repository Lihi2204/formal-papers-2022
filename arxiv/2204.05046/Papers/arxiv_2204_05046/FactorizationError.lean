module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reuben Wheeler, "Root structures of
   polynomials with sparse exponents", arXiv:2204.05046, https://arxiv.org/abs/2204.05046.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2204_05046.SingleTierClustering
public import Papers.arxiv_2204_05046.SparsePolyDefs
public import Papers.arxiv_2204_05046.TierStratification

import Mathlib.Data.Fintype.BigOperators

/-!
# Rough Factors, Root Size Comparability, and Factorisation Error

Rough factors, tier pivot and coefficient quotient bounds, factor root size comparability
and local root clustering, and the factorisation error bounds of Section 7 of
`arXiv:2204.05046`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2204_05046

open Finset Polynomial

section RoughFactorDefs

/-- Coefficient index `L - (tierPrefix l j.castSucc + (l j - i))` in `Fin (L + 1)`. -/
def tierCoeffIdx {L s : ℕ} (l : Fin s → ℕ) (j : Fin s) (i : ℕ) : Fin (L + 1) :=
  ⟨L - (tierPrefix l j.castSucc + (l j - i)), by omega⟩
theorem tierCoeffIdx_def {L s : ℕ} (l : Fin s → ℕ) (j : Fin s) (i : ℕ) :
    tierCoeffIdx (L := L) l j i = ⟨L - (tierPrefix l j.castSucc + (l j - i)), by omega⟩ := by rfl
theorem tierCoeffIdx_top {L s : ℕ} (l : Fin s → ℕ) (j : Fin s) :
    tierCoeffIdx (L := L) l j (l j) = ⟨L - tierPrefix l j.castSucc, by omega⟩ := by
  ext; simp [tierCoeffIdx_def]
theorem tierCoeffIdx_zero {L s : ℕ} (l : Fin s → ℕ) (j : Fin s) :
    tierCoeffIdx (L := L) l j 0 = ⟨L - tierPrefix l j.succ, by omega⟩ := by
  ext; simp [tierCoeffIdx_def, tierPrefix_succ]
theorem tierCoeffIdx_val_eq {L s : ℕ} (l : Fin s → ℕ) (j : Fin s)
    (hsum : tierPrefix l j.succ ≤ L) {i : ℕ} (hi : i ≤ l j) :
    (tierCoeffIdx (L := L) l j i).1 = L - tierPrefix l j.succ + i := by
  have := tierPrefix_succ l j; simp only [tierCoeffIdx_def]; omega

/-- The `j`-th rough factor `\widetilde{\Psi}_j(t)`. -/
noncomputable def roughFactor {L s : ℕ} (k : Fin (L + 1) → ℕ) (c : Fin (L + 1) → ℂ)
    (l : Fin s → ℕ) (j : Fin s) : ℂ[X] :=
  ∑ i : Fin (l j + 1),
    C (c (tierCoeffIdx l j i.1) / c (tierCoeffIdx l j (l j))) * X ^ tierDistExp k l j i.1
theorem roughFactor_def {L s : ℕ} (k : Fin (L + 1) → ℕ) (c : Fin (L + 1) → ℂ)
    (l : Fin s → ℕ) (j : Fin s) : roughFactor k c l j = ∑ i : Fin (l j + 1),
      C (c (tierCoeffIdx l j i.1) / c (tierCoeffIdx l j (l j))) * X ^ tierDistExp k l j i.1 := by
  rfl
theorem roughFactor_eq_sparsePoly {L s : ℕ} (k : Fin (L + 1) → ℕ) (c : Fin (L + 1) → ℂ)
    (l : Fin s → ℕ) (j : Fin s) : roughFactor k c l j =
      sparsePoly (fun i : Fin (l j + 1) ↦ tierDistExp k l j i.1)
        (fun i ↦ c (tierCoeffIdx l j i.1) / c (tierCoeffIdx l j (l j))) := by
  rw [roughFactor_def, sparsePoly_def]
@[simp] theorem eval_roughFactor {L s : ℕ} (k : Fin (L + 1) → ℕ) (c : Fin (L + 1) → ℂ)
    (l : Fin s → ℕ) (j : Fin s) (t : ℂ) : (roughFactor k c l j).eval t = ∑ i : Fin (l j + 1),
      (c (tierCoeffIdx l j i.1) / c (tierCoeffIdx l j (l j))) * t ^ tierDistExp k l j i.1 := by
  simp [roughFactor_def, Polynomial.eval_finsetSum]

/-- The rough factorisation `\widetilde{\Psi}(t) = \prod_{j=1}^s \widetilde{\Psi}_j(t)`. -/
noncomputable def roughFactorization {L s : ℕ} (k : Fin (L + 1) → ℕ) (c : Fin (L + 1) → ℂ)
    (l : Fin s → ℕ) : ℂ[X] := ∏ j : Fin s, roughFactor k c l j
theorem roughFactorization_def {L s : ℕ} (k : Fin (L + 1) → ℕ) (c : Fin (L + 1) → ℂ)
    (l : Fin s → ℕ) : roughFactorization k c l = ∏ j : Fin s, roughFactor k c l j := by rfl
@[simp] theorem eval_roughFactorization {L s : ℕ} (k : Fin (L + 1) → ℕ) (c : Fin (L + 1) → ℂ)
    (l : Fin s → ℕ) (t : ℂ) :
    (roughFactorization k c l).eval t = ∏ j : Fin s, (roughFactor k c l j).eval t := by
  rw [roughFactorization_def, Polynomial.eval_prod]

/-- The factorisation error `E(t) = \widetilde{\Psi}(t) - \Psi(t)`. -/
noncomputable def roughFactorError {L s : ℕ} (k : Fin (L + 1) → ℕ) (c : Fin (L + 1) → ℂ)
    (l : Fin s → ℕ) : ℂ[X] := roughFactorization k c l - sparsePoly k c
theorem roughFactorError_def {L s : ℕ} (k : Fin (L + 1) → ℕ) (c : Fin (L + 1) → ℂ)
    (l : Fin s → ℕ) : roughFactorError k c l = roughFactorization k c l - sparsePoly k c := by rfl
@[simp] theorem eval_roughFactorError {L s : ℕ} (k : Fin (L + 1) → ℕ) (c : Fin (L + 1) → ℂ)
    (l : Fin s → ℕ) (t : ℂ) : (roughFactorError k c l).eval t =
      (roughFactorization k c l).eval t - (sparsePoly k c).eval t := by
  rw [roughFactorError_def, Polynomial.eval_sub]

theorem tierDistExp_strictMono_fin {L s : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    {l : Fin s → ℕ} {j : Fin s} (hsum : tierPrefix l j.succ ≤ L) :
    StrictMono (fun i : Fin (l j + 1) ↦ tierDistExp k l j i.1) := fun a b hab ↦
  tierDistExp_strictMonoOn hk hsum (Nat.lt_succ_iff.mp a.isLt) (Nat.lt_succ_iff.mp b.isLt) hab

theorem natDegree_roughFactor {L s : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    {c : Fin (L + 1) → ℂ} {l : Fin s → ℕ} {j : Fin s} (hsum : tierPrefix l j.succ ≤ L)
    (hcj : c (tierCoeffIdx l j (l j)) ≠ 0) :
    (roughFactor k c l j).natDegree = tierDegree k l j := by
  rw [roughFactor_eq_sparsePoly]
  have htop : c (tierCoeffIdx l j (Fin.last (l j)).1) / c (tierCoeffIdx l j (l j)) ≠ 0 := by
    rw [Fin.val_last, div_self hcj]; exact one_ne_zero
  simpa [tierDistExp_last] using natDegree_sparsePoly (tierDistExp_strictMono_fin hk hsum) htop

theorem monic_roughFactor {L s : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    {c : Fin (L + 1) → ℂ} {l : Fin s → ℕ} {j : Fin s} (hsum : tierPrefix l j.succ ≤ L)
    (hcj : c (tierCoeffIdx l j (l j)) ≠ 0) : (roughFactor k c l j).Monic := by
  rw [Polynomial.Monic, roughFactor_eq_sparsePoly]
  have htop : c (tierCoeffIdx l j (Fin.last (l j)).1) / c (tierCoeffIdx l j (l j)) ≠ 0 := by
    rw [Fin.val_last, div_self hcj]; exact one_ne_zero
  rw [leadingCoeff_sparsePoly (tierDistExp_strictMono_fin hk hsum) htop, Fin.val_last, div_self hcj]

theorem coeff_roughFactor_zero {L s : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    (c : Fin (L + 1) → ℂ) {l : Fin s → ℕ} {j : Fin s} (hsum : tierPrefix l j.succ ≤ L) :
    (roughFactor k c l j).coeff 0 = c (tierCoeffIdx l j 0) / c (tierCoeffIdx l j (l j)) := by
  rw [roughFactor_eq_sparsePoly]
  exact coeff_sparsePoly_zero (tierDistExp_strictMono_fin hk hsum) (tierDistExp_zero k l j) _

private lemma sum_tierDegree_lt_eq_cumGapDeg {L s : ℕ} {k : Fin (L + 1) → ℕ} (hk : Monotone k)
    (l : Fin s → ℕ) (n : Fin (s + 1)) :
    ∑ j : Fin s, (if j.1 < n.1 then tierDegree k l j else 0) = cumGapDeg k (tierPrefix l n) :=
  Fin.induction (by simp) (fun m ih ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m),
      ite_eq_left_iff.mpr (by simp [Fin.val_succ]),
      show ∑ x ∈ Finset.univ.erase m, (if x.1 < m.succ.1 then tierDegree k l x else 0) =
        ∑ x : Fin s, (if x.1 < m.castSucc.1 then tierDegree k l x else 0) by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), ite_eq_right_iff.mpr (by simp),
          zero_add]
        exact Finset.sum_congr rfl fun x hx ↦ by
          have := Fin.val_ne_of_ne (Finset.mem_erase.mp hx).1
          simp only [show x.1 < m.succ.1 ↔ x.1 < m.castSucc.1 by simp [Fin.val_succ]; omega],
      ih, tierDegree_def]
    have := cumGapDeg_monotone hk (tierPrefix_monotone l (Fin.castSucc_le_succ m)); omega) n

theorem sum_tierDegree_eq_last {L s : ℕ} {k : Fin (L + 1) → ℕ} (hk : Monotone k) (hk0 : k 0 = 0)
    {l : Fin s → ℕ} (hsum : ∑ j : Fin s, l j = L) :
    ∑ j : Fin s, tierDegree k l j = k (Fin.last L) := by
  simpa [tierPrefix_last, hsum, cumGapDeg_last hk0] using
    sum_tierDegree_lt_eq_cumGapDeg hk l (Fin.last s)

theorem monic_roughFactorization {L s : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    {c : Fin (L + 1) → ℂ} {l : Fin s → ℕ} (hsum : ∑ j : Fin s, l j = L)
    (hc : ∀ j : Fin s, c (tierCoeffIdx l j (l j)) ≠ 0) : (roughFactorization k c l).Monic := by
  rw [roughFactorization_def]
  exact Polynomial.monic_prod_of_monic _ _ fun j _ ↦
    monic_roughFactor hk (hsum ▸ tierPrefix_le_last l j.succ) (hc j)

theorem natDegree_roughFactorization {L s : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    (hk0 : k 0 = 0) {c : Fin (L + 1) → ℂ} {l : Fin s → ℕ} (hsum : ∑ j : Fin s, l j = L)
    (hc : ∀ j : Fin s, c (tierCoeffIdx l j (l j)) ≠ 0) :
    (roughFactorization k c l).natDegree = k (Fin.last L) := by
  rw [roughFactorization_def, Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦
    monic_roughFactor hk (hsum ▸ tierPrefix_le_last l j.succ) (hc j),
    Finset.sum_congr rfl fun j _ ↦
      natDegree_roughFactor hk (hsum ▸ tierPrefix_le_last l j.succ) (hc j)]
  exact sum_tierDegree_eq_last hk.monotone hk0 hsum

/-- When `s = 1`, the rough factorisation coincides identically with `sparsePoly k c`. -/
theorem roughFactorization_eq_sparsePoly_of_one {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    (hk0 : k 0 = 0) {c : Fin (L + 1) → ℂ} (hcL : c (Fin.last L) = 1) {l : Fin 1 → ℕ}
    (hl : l 0 = L) : roughFactorization k c l = sparsePoly k c := by
  rw [roughFactorization_def, Fin.prod_univ_one, roughFactor_def, sparsePoly_def]
  have hcast0 : (0 : Fin 1).castSucc = 0 := Fin.ext rfl
  have hlast : tierPrefix l (0 : Fin 1).succ = L := by
    rw [tierPrefix_succ, hcast0, tierPrefix_zero, zero_add, hl]
  have hlast1 : tierPrefix l (1 : Fin 2) = L := hlast
  have htop : tierCoeffIdx (L := L) l 0 (l 0) = Fin.last L := by
    ext; simp [tierCoeffIdx_top, hcast0, Fin.last]
  refine Finset.sum_bij (fun i _ ↦ ⟨i.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun m _ ↦ ⟨⟨m.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun i _ ↦ ?_)
  have heq : (⟨i.1, by omega⟩ : Fin (L + 1)) = tierCoeffIdx (L := L) l 0 i.1 := by
    ext; dsimp; rw [tierCoeffIdx_val_eq l 0 hlast.le (Nat.lt_succ_iff.mp i.isLt), hlast]; omega
  have hdist : tierDistExp k l 0 i.1 = k ⟨i.1, by omega⟩ := by
    rw [tierDistExp_eq_sub hk hlast.le (Nat.lt_succ_iff.mp i.isLt),
      show (⟨L - tierPrefix l (0 : Fin 1).succ, by omega⟩ : Fin (L + 1)) = 0 from
        Fin.ext (by dsimp; rw [hlast1]; omega),
      show (⟨L - tierPrefix l (0 : Fin 1).succ + i.1, by omega⟩ : Fin (L + 1)) =
        ⟨i.1, by omega⟩ from Fin.ext (by dsimp; rw [hlast1]; omega),
      hk0, Nat.sub_zero]
  rw [htop, hcL, div_one, hdist, ← heq]

theorem roughFactorError_eq_zero_of_one {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    (hk0 : k 0 = 0) {c : Fin (L + 1) → ℂ} (hcL : c (Fin.last L) = 1) {l : Fin 1 → ℕ}
    (hl : l 0 = L) : roughFactorError k c l = 0 := by
  rw [roughFactorError_def, roughFactorization_eq_sparsePoly_of_one hk hk0 hcL hl, sub_self]

end RoughFactorDefs

section TierCoeffBounds

private lemma higherTierProd_eq_fin_prod {L s : ℕ} (k : Fin (L + 1) → ℕ)
    (z : Fin (k (Fin.last L)) → ℂ) (l : Fin s → ℕ) (j : Fin s) :
    esymmNeg (higherTierRoots k z l j) (cumGapDeg k (tierPrefix l j.castSucc)) =
      ∏ r : Fin (cumGapDeg k (tierPrefix l j.castSucc)),
        (-z (Fin.castLE (cumGapDeg_le_last k _) r)) := by
  rw [esymmNeg_higherTierRoots_eq_prod]
  have himg : higherTierIdxSet k l j =
      (Finset.univ : Finset (Fin (cumGapDeg k (tierPrefix l j.castSucc)))).image
        (Fin.castLE (cumGapDeg_le_last k _)) := by
    ext i; simp only [mem_higherTierIdxSet_iff, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨q, hq⟩ ↦ hq ▸ q.isLt⟩
  rw [himg, Finset.prod_image fun _ _ _ _ h ↦ Fin.castLE_injective _ h]

private lemma norm_tierPivot_sub_higherTierProd_le {L s : ℕ} {k : Fin (L + 1) → ℕ}
    (hk : StrictMono k) {c : Fin (L + 1) → ℂ} (hcL : c (Fin.last L) = 1)
    {z : Fin (k (Fin.last L)) → ℂ} (hz : IsRootEnumeration (sparsePoly k c) z)
    (hanti : Antitone fun i ↦ ‖z i‖) {l : Fin s → ℕ} {M_in M_sep : ℝ}
    (hreg : IsTierRegime k z l M_in M_sep) (j : Fin s) :
    ‖c (tierCoeffIdx l j (l j)) -
        esymmNeg (higherTierRoots k z l j) (cumGapDeg k (tierPrefix l j.castSucc))‖ ≤
      (2 : ℝ) ^ k (Fin.last L) * (M_in / M_sep) *
        ‖esymmNeg (higherTierRoots k z l j) (cumGapDeg k (tierPrefix l j.castSucc))‖ := by
  have hcL_ne : c (Fin.last L) ≠ 0 := by rw [hcL]; exact one_ne_zero
  have hsum_succ : tierPrefix l j.succ ≤ L := hreg.sum_l ▸ tierPrefix_le_last l j.succ
  have hsum_cast : tierPrefix l j.castSucc < L := by
    have := hreg.l_pos j; rw [tierPrefix_succ] at hsum_succ; omega
  have hD_lt : cumGapDeg k (tierPrefix l j.castSucc) < k (Fin.last L) :=
    cumGapDeg_lt_last hk hsum_cast
  have hc_eq : c (tierCoeffIdx l j (l j)) =
      esymmNeg (Finset.univ.val.map z) (cumGapDeg k (tierPrefix l j.castSucc)) := by
    rw [esymmNeg_cumGapDeg_eq_div hk hcL_ne hz hsum_cast.le, hcL, div_one, tierCoeffIdx_top]
  rw [hc_eq, higherTierProd_eq_fin_prod]
  let D := cumGapDeg k (tierPrefix l j.castSucc)
  have hsep_pos : 0 < M_sep := zero_lt_one.trans_le hreg.one_le_sep
  have hMin_pos : 0 < M_in := zero_lt_one.trans_le hreg.one_le_in
  rcases Nat.eq_zero_or_pos D with hD0 | hDpos
  · rw [show esymmNeg (Finset.univ.val.map z) D = 1 by rw [hD0, esymmNeg_zero],
      Finset.prod_eq_one fun r _ ↦ absurd r.isLt (by omega), sub_self, norm_zero, norm_one, mul_one]
    positivity
  have hsub := norm_esymmNeg_sub_prod_le_of_antitone hanti hD_lt
  obtain ⟨r', hr'j, hr'mem⟩ := exists_tier_of_lt_cumGapDeg k l j.castSucc
    (i := ⟨D - 1, by omega⟩) (by dsimp [D]; omega)
  have hcurr_mem : (⟨D, hD_lt⟩ : Fin (k (Fin.last L))) ∈ tierRootIdxSet k l j :=
    (mem_tierRootIdxSet_iff k l j _).mpr ⟨le_rfl,
      cumGapDeg_strictMono hk hsum_cast.le hsum_succ
        (by rw [tierPrefix_succ]; have := hreg.l_pos j; omega)⟩
  have hratio : ‖z ⟨D, hD_lt⟩‖ ≤ (M_in / M_sep) * ‖z ⟨D - 1, by omega⟩‖ := by
    have hsep_z := tier_root_norm_sep hreg hr'j hr'mem hcurr_mem
    rw [div_mul_eq_mul_div, div_le_iff₀ hMin_pos] at hsep_z
    rw [div_mul_eq_mul_div, le_div_iff₀ hsep_pos]; linarith
  have hprod_split :
      (∏ r : Fin (D - 1), ‖z (Fin.castLE (by omega) r)‖) * ‖z ⟨D - 1, by omega⟩‖ =
        ‖∏ r : Fin D, (-z (Fin.castLE hD_lt.le r))‖ := by
    rw [norm_prod]; simp only [norm_neg]
    have h1 : ∏ x : Fin D, ‖z (Fin.castLE hD_lt.le x)‖ =
        ∏ r : Fin ((D - 1) + 1), ‖z (Fin.castLE (by omega) r)‖ :=
      Fintype.prod_equiv (Fin.castOrderIso (by omega)).toEquiv _ _ fun _ ↦ rfl
    rw [h1, Fin.prod_univ_castSucc]; rfl
  have hch_le : ((k (Fin.last L)).choose D : ℝ) - 1 ≤ (2 : ℝ) ^ k (Fin.last L) := by
    have : ((k (Fin.last L)).choose D : ℝ) ≤ (2 : ℝ) ^ k (Fin.last L) := by
      exact_mod_cast Nat.choose_le_two_pow _ _
    linarith
  have hprod_nn : 0 ≤ ∏ r : Fin (D - 1), ‖z (Fin.castLE (by omega) r)‖ :=
    Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
  refine hsub.trans <| (mul_le_mul hch_le (mul_le_mul_of_nonneg_left hratio hprod_nn)
    (mul_nonneg hprod_nn (norm_nonneg _)) (by positivity)).trans_eq ?_
  rw [← hprod_split]; ring

/-- Under `2 * 2^{k_L} * M_in ≤ M_sep`, every tier pivot coefficient `c_{L - L(j-1)}` is nonzero
and comparable within `[1/2, 3/2]` to `∏_{i < D(L(j-1))} ‖z_i‖`. -/
theorem norm_tierPivot_bounds {L s : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k) (hk0 : k 0 = 0)
    {c : Fin (L + 1) → ℂ} (hc0 : c 0 ≠ 0) (hcL : c (Fin.last L) = 1)
    {z : Fin (k (Fin.last L)) → ℂ} (hz : IsRootEnumeration (sparsePoly k c) z)
    (hanti : Antitone fun i ↦ ‖z i‖) {l : Fin s → ℕ} {M_in M_sep : ℝ}
    (hreg : IsTierRegime k z l M_in M_sep)
    (hsep : 2 * (2 : ℝ) ^ k (Fin.last L) * M_in ≤ M_sep) (j : Fin s) :
    let P := esymmNeg (higherTierRoots k z l j) (cumGapDeg k (tierPrefix l j.castSucc))
    (1 / 2 : ℝ) * ‖P‖ ≤ ‖c (tierCoeffIdx l j (l j))‖ ∧
      ‖c (tierCoeffIdx l j (l j))‖ ≤ (3 / 2 : ℝ) * ‖P‖ ∧ c (tierCoeffIdx l j (l j)) ≠ 0 := by
  intro P
  have hhalf : (2 : ℝ) ^ k (Fin.last L) * (M_in / M_sep) ≤ 1 / 2 := by
    rw [mul_div_assoc', div_le_iff₀ (zero_lt_one.trans_le hreg.one_le_sep)]; linarith
  have hP_pos : 0 < ‖P‖ := norm_pos_iff.mpr (esymmNeg_higherTierRoots_ne_zero hk hk0 hc0 hz l j)
  have herr := (norm_tierPivot_sub_higherTierProd_le hk hcL hz hanti hreg j).trans
    (mul_le_mul_of_nonneg_right hhalf hP_pos.le)
  have h1 := norm_sub_norm_le P (c (tierCoeffIdx l j (l j))); rw [norm_sub_rev] at h1
  have h2 := norm_sub_norm_le (c (tierCoeffIdx l j (l j))) P
  exact ⟨by linarith, by linarith, norm_pos_iff.mp (by linarith)⟩

/-- Tier coefficient quotient upper bound for `roughFactor k c l j`. -/
theorem norm_tierCoeffQuot_le {L s : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k) (hk0 : k 0 = 0)
    {c : Fin (L + 1) → ℂ} (hc0 : c 0 ≠ 0) (hcL : c (Fin.last L) = 1)
    {z : Fin (k (Fin.last L)) → ℂ} (hz : IsRootEnumeration (sparsePoly k c) z)
    (hanti : Antitone fun i ↦ ‖z i‖) {l : Fin s → ℕ} {M_in M_sep : ℝ}
    (hreg : IsTierRegime k z l M_in M_sep)
    (hsep : 2 * (2 : ℝ) ^ k (Fin.last L) * M_in ≤ M_sep) (j : Fin s) {i : ℕ} (hi : i ≤ l j) :
    ‖c (tierCoeffIdx l j i) / c (tierCoeffIdx l j (l j))‖ ≤
      2 * (2 : ℝ) ^ k (Fin.last L) *
        (tierRefHeight k z l j) ^ tierCumGapDeg k l j (l j - i) := by
  have hcL_ne : c (Fin.last L) ≠ 0 := by rw [hcL]; exact one_ne_zero
  have hsum_succ : tierPrefix l j.succ ≤ L := hreg.sum_l ▸ tierPrefix_le_last l j.succ
  have hps := tierPrefix_succ l j
  let D := cumGapDeg k (tierPrefix l j.castSucc); let d := tierCumGapDeg k l j (l j - i)
  have hDd : D + d = cumGapDeg k (tierPrefix l j.castSucc + (l j - i)) := by
    dsimp [D, d]; rw [tierCumGapDeg_def,
      Nat.add_sub_cancel' (cumGapDeg_monotone hk.monotone (Nat.le_add_right _ _))]
  have hDd_le : D + d ≤ k (Fin.last L) := hDd ▸ cumGapDeg_le_last k _
  have hc_num : c (tierCoeffIdx l j i) = esymmNeg (Finset.univ.val.map z) (D + d) := by
    rw [hDd, esymmNeg_cumGapDeg_eq_div hk hcL_ne hz (by omega), hcL, div_one, tierCoeffIdx_def]
  have hnum_bd : ‖c (tierCoeffIdx l j i)‖ ≤ (2 : ℝ) ^ k (Fin.last L) *
      ‖esymmNeg (higherTierRoots k z l j) D‖ * (tierRefHeight k z l j) ^ d := by
    rw [hc_num, higherTierProd_eq_fin_prod]
    have h1 := norm_esymmNeg_le_of_antitone hanti hDd_le
    have hsplit : (∏ r : Fin (D + d), ‖z (Fin.castLE hDd_le r)‖) =
        ‖∏ r : Fin D, (-z (Fin.castLE (cumGapDeg_le_last k _) r))‖ *
          (∏ q : Fin d, ‖z (Fin.castLE hDd_le (Fin.natAdd D q))‖) := by
      rw [Fin.prod_univ_add, norm_prod]; simp only [norm_neg]; rfl
    have htail : (∏ q : Fin d, ‖z (Fin.castLE hDd_le (Fin.natAdd D q))‖) ≤
        (tierRefHeight k z l j) ^ d :=
      (Finset.prod_le_prod₀ (g := fun _ ↦ tierRefHeight k z l j) (fun _ _ ↦ norm_nonneg _)
        fun q _ ↦ by
          rw [tierRefHeight_def]
          exact norm_root_le_refHeight_of_ge hk hanti (Nat.succ_pos _)
            (by have := hreg.l_pos j; omega) (by dsimp [D]; simp)).trans_eq (by simp)
    have hch : ((k (Fin.last L)).choose (D + d) : ℝ) ≤ (2 : ℝ) ^ k (Fin.last L) := by
      exact_mod_cast Nat.choose_le_two_pow _ _
    rw [hsplit] at h1
    exact h1.trans ((mul_le_mul hch (mul_le_mul_of_nonneg_left htail (norm_nonneg _))
      (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
      (by positivity)).trans_eq (by ring))
  obtain ⟨hlo, _, _⟩ := norm_tierPivot_bounds hk hk0 hc0 hcL hz hanti hreg hsep j
  have hP_pos : 0 < ‖esymmNeg (higherTierRoots k z l j) D‖ :=
    norm_pos_iff.mpr (esymmNeg_higherTierRoots_ne_zero hk hk0 hc0 hz l j)
  rw [norm_div, div_le_iff₀ (by linarith)]
  exact hnum_bd.trans <| (by ring : (2 : ℝ) ^ k (Fin.last L) *
      ‖esymmNeg (higherTierRoots k z l j) D‖ * (tierRefHeight k z l j) ^ d =
      2 * (2 : ℝ) ^ k (Fin.last L) * (tierRefHeight k z l j) ^ d *
        ((1 / 2 : ℝ) * ‖esymmNeg (higherTierRoots k z l j) D‖)).trans_le
    (mul_le_mul_of_nonneg_left hlo (by have := tierRefHeight_nonneg k z l j; positivity))

/-- Lower bound on the constant coefficient `c_{L-L(j)} / c_{L-L(j-1)}` of `roughFactor k c l j`. -/
theorem norm_tierCoeffQuot_zero_ge {L s : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    (hk0 : k 0 = 0) {c : Fin (L + 1) → ℂ} (hc0 : c 0 ≠ 0) (hcL : c (Fin.last L) = 1)
    {z : Fin (k (Fin.last L)) → ℂ} (hz : IsRootEnumeration (sparsePoly k c) z)
    (hanti : Antitone fun i ↦ ‖z i‖) {l : Fin s → ℕ} {M_in M_sep : ℝ}
    (hreg : IsTierRegime k z l M_in M_sep)
    (hsep : 2 * (2 : ℝ) ^ k (Fin.last L) * M_in ≤ M_sep) (j : Fin s) :
    (1 / 3 : ℝ) * (tierRefHeight k z l j / M_in) ^ tierDegree k l j ≤
      ‖c (tierCoeffIdx l j 0) / c (tierCoeffIdx l j (l j))‖ := by
  have hcL_ne : c (Fin.last L) ≠ 0 := by rw [hcL]; exact one_ne_zero
  have hsum_succ : tierPrefix l j.succ ≤ L := hreg.sum_l ▸ tierPrefix_le_last l j.succ
  let D := cumGapDeg k (tierPrefix l j.castSucc); let D' := cumGapDeg k (tierPrefix l j.succ)
  have hDle : D ≤ D' :=
    cumGapDeg_monotone hk.monotone (tierPrefix_monotone l (Fin.castSucc_le_succ j))
  have hD'_le : D' ≤ k (Fin.last L) := cumGapDeg_le_last k _
  have hc0_eq : c (tierCoeffIdx l j 0) = esymmNeg (Finset.univ.val.map z) D' := by
    rw [esymmNeg_cumGapDeg_eq_div hk hcL_ne hz hsum_succ, hcL, div_one, tierCoeffIdx_zero]
  have hlo_num : (1 / 2 : ℝ) * ‖∏ r : Fin D', (-z (Fin.castLE hD'_le r))‖ ≤
      ‖c (tierCoeffIdx l j 0)‖ := by
    by_cases hjlast : j.1 + 1 < s
    · let j' : Fin s := ⟨j.1 + 1, hjlast⟩
      have hcast : j'.castSucc = j.succ := Fin.ext rfl
      have hidx : tierCoeffIdx (L := L) l j' (l j') = tierCoeffIdx (L := L) l j 0 := by
        ext; simp [tierCoeffIdx_top, tierCoeffIdx_zero, hcast]
      obtain ⟨hlo', _, _⟩ := norm_tierPivot_bounds hk hk0 hc0 hcL hz hanti hreg hsep j'
      rw [hidx, higherTierProd_eq_fin_prod] at hlo'
      have heq_p : (∏ r : Fin D', (-z (Fin.castLE hD'_le r))) =
          ∏ r : Fin (cumGapDeg k (tierPrefix l j'.castSucc)),
            (-z (Fin.castLE (cumGapDeg_le_last k _) r)) :=
        Fintype.prod_equiv (Fin.castOrderIso (by simp [D', hcast])).toEquiv _ _ fun _ ↦ rfl
      rw [heq_p]; exact hlo'
    · have hD'_eq : D' = k (Fin.last L) := by
        simp only [D', show j.succ = Fin.last s from Fin.ext (by simp; omega),
          tierPrefix_last, hreg.sum_l, cumGapDeg_last hk0]
      have hes : esymmNeg (Finset.univ.val.map z) D' =
        ∏ r : Fin D', (-z (Fin.castLE hD'_le r)) := by
        have h1 := esymmNeg_card (Finset.univ.val.map z)
        rw [show (Finset.univ.val.map z).card = D' by simp [hD'_eq], Multiset.map_map] at h1
        rw [h1]; change ∏ r : Fin (k (Fin.last L)), (-z r) = _
        symm; exact Fintype.prod_equiv (Fin.castOrderIso hD'_eq).toEquiv _ _ fun _ ↦ rfl
      rw [hc0_eq, hes]; linarith [norm_nonneg (∏ r : Fin D', (-z (Fin.castLE hD'_le r)))]
  have hprod_ge : ‖esymmNeg (higherTierRoots k z l j) D‖ *
        (tierRefHeight k z l j / M_in) ^ tierDegree k l j ≤
      ‖∏ r : Fin D', (-z (Fin.castLE hD'_le r))‖ := by
    rw [higherTierProd_eq_fin_prod, norm_prod, norm_prod]; simp only [norm_neg]
    have hadd : D' = D + tierDegree k l j := by rw [tierDegree_def]; omega
    have hsplit : ∏ r : Fin D', ‖z (Fin.castLE hD'_le r)‖ =
        (∏ r : Fin D, ‖z (Fin.castLE (cumGapDeg_le_last k _) r)‖) *
          (∏ q : Fin (tierDegree k l j),
            ‖z (Fin.castLE (by rw [tierDegree_def]; omega) (Fin.natAdd D q))‖) := by
      have h1 : ∏ r : Fin D', ‖z (Fin.castLE hD'_le r)‖ =
          ∏ x : Fin (D + tierDegree k l j), ‖z (Fin.castLE (by omega) x)‖ :=
        Fintype.prod_equiv (Fin.castOrderIso hadd).toEquiv _ _ fun _ ↦ rfl
      rw [h1, Fin.prod_univ_add]; rfl
    rw [hsplit]; refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    have hMin_pos : 0 < M_in := zero_lt_one.trans_le hreg.one_le_in
    refine (by rw [Finset.prod_const, Finset.card_fin] : (tierRefHeight k z l j / M_in) ^
        tierDegree k l j =
          ∏ _q : Fin (tierDegree k l j), (tierRefHeight k z l j / M_in)).trans_le <|
      Finset.prod_le_prod₀ (fun _ _ ↦ div_nonneg (tierRefHeight_nonneg k z l j) hMin_pos.le)
        fun q _ ↦ ?_
    rw [div_le_iff₀ hMin_pos, mul_comm]
    exact (hreg.within_tier j _ ((mem_tierRootIdxSet_iff k l j _).mpr ⟨Nat.le_add_right _ _, by
      have := q.isLt; have := tierDegree_def k l j; dsimp [D]; omega⟩)).1
  obtain ⟨_, hhi, hc_ne⟩ := norm_tierPivot_bounds hk hk0 hc0 hcL hz hanti hreg hsep j
  rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr hc_ne)]
  have h1 := mul_le_mul_of_nonneg_left hhi
    (by have := tierRefHeight_nonneg k z l j; have := hreg.one_le_in; positivity :
      0 ≤ (1 / 3 : ℝ) * (tierRefHeight k z l j / M_in) ^ tierDegree k l j)
  linarith [mul_le_mul_of_nonneg_left hprod_ge (by norm_num : (0 : ℝ) ≤ 1 / 2)]

end TierCoeffBounds

section FactorRootSize

/-- Upper factor root comparability constant `C_hi(K) = 2 * K * 2^K + 1`. -/
noncomputable def factorRootUpperConst (K : ℕ) : ℝ := 2 * (K : ℝ) * (2 : ℝ) ^ K + 1
theorem factorRootUpperConst_def (K : ℕ) :
    factorRootUpperConst K = 2 * (K : ℝ) * (2 : ℝ) ^ K + 1 := by rfl
theorem one_le_factorRootUpperConst (K : ℕ) : 1 ≤ factorRootUpperConst K := by
  rw [factorRootUpperConst_def]; linarith [show (0 : ℝ) ≤ 2 * (K : ℝ) * (2 : ℝ) ^ K by positivity]

/-- Lower factor root comparability constant `c_lo(K, M_in) = 1 / (6 * (K + 1) * 2^K * M_in^K)`. -/
noncomputable def factorRootLowerConst (K : ℕ) (M_in : ℝ) : ℝ :=
  1 / (6 * ((K : ℝ) + 1) * (2 : ℝ) ^ K * M_in ^ K)
theorem factorRootLowerConst_def (K : ℕ) (M_in : ℝ) :
    factorRootLowerConst K M_in = 1 / (6 * ((K : ℝ) + 1) * (2 : ℝ) ^ K * M_in ^ K) := by rfl
theorem factorRootLowerConst_pos (K : ℕ) {M_in : ℝ} (hMin : 1 ≤ M_in) :
    0 < factorRootLowerConst K M_in := by
  rw [factorRootLowerConst_def]; have : 0 < M_in := zero_lt_one.trans_le hMin; positivity
theorem factorRootLowerConst_le_one (K : ℕ) {M_in : ℝ} (hMin : 1 ≤ M_in) :
    factorRootLowerConst K M_in ≤ 1 := by
  have hMpos : 0 < M_in := zero_lt_one.trans_le hMin
  rw [factorRootLowerConst_def, div_le_one (by positivity)]
  have h12 := one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) K] :
    (1 : ℝ) ≤ (K : ℝ) + 1) (one_le_pow₀ (a := (2 : ℝ)) (n := K) (by norm_num))
  nlinarith [one_le_mul_of_one_le_of_one_le h12 (one_le_pow₀ hMin (n := K))]

private lemma strictMono_le_last {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k) :
    L ≤ k (Fin.last L) := by
  have hind : ∀ n (hn : n ≤ L), n ≤ k ⟨n, Nat.lt_succ_of_le hn⟩ := by
    intro n; induction n with
    | zero => intro _; exact Nat.zero_le _
    | succ m ih =>
      intro hm; have := ih (Nat.le_of_succ_le hm)
      have := hk (show (⟨m, by omega⟩ : Fin (L + 1)) < ⟨m + 1, Nat.lt_succ_of_le hm⟩ by
        simp [Fin.lt_def])
      omega
  exact hind L le_rfl

/-- Factor root size comparability: every root `w` of `roughFactor k c l j` satisfies
`c_lo * h(T_j) ≤ ‖w‖ ≤ C_hi * h(T_j)`. -/
theorem factorRootSize_bounds {L s : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k) (hk0 : k 0 = 0)
    {c : Fin (L + 1) → ℂ} (hc0 : c 0 ≠ 0) (hcL : c (Fin.last L) = 1)
    {z : Fin (k (Fin.last L)) → ℂ} (hz : IsRootEnumeration (sparsePoly k c) z)
    (hanti : Antitone fun i ↦ ‖z i‖) {l : Fin s → ℕ} {M_in M_sep : ℝ}
    (hreg : IsTierRegime k z l M_in M_sep)
    (hsep : 2 * (2 : ℝ) ^ k (Fin.last L) * M_in ≤ M_sep) (j : Fin s) {w : ℂ}
    (hw : w ∈ (roughFactor k c l j).roots) :
    factorRootLowerConst (k (Fin.last L)) M_in * tierRefHeight k z l j ≤ ‖w‖ ∧
      ‖w‖ ≤ factorRootUpperConst (k (Fin.last L)) * tierRefHeight k z l j := by
  let K := k (Fin.last L); let h := tierRefHeight k z l j; let D := tierDegree k l j
  have hsum_succ : tierPrefix l j.succ ≤ L := hreg.sum_l ▸ tierPrefix_le_last l j.succ
  have hps := tierPrefix_succ l j
  have hh_pos : 0 < h := by
    dsimp [h]; rw [tierRefHeight_def]
    exact refHeight_pos hk hk0 hc0 hz (Nat.succ_pos _) (by have := hreg.l_pos j; omega)
  obtain ⟨_, _, hcj⟩ := norm_tierPivot_bounds hk hk0 hc0 hcL hz hanti hreg hsep j
  have heval : (roughFactor k c l j).eval w = 0 :=
    (Polynomial.mem_roots (monic_roughFactor hk hsum_succ hcj).ne_zero).mp hw
  rw [eval_roughFactor] at heval
  have hD_le_K : D ≤ K := by
    dsimp [D, K]; rw [tierDegree_def]; exact (Nat.sub_le _ _).trans (cumGapDeg_le_last k _)
  have hlj_le_K : l j ≤ K := (hreg.l_le j).2.trans (strictMono_le_last hk)
  have hcoeff_bd : ∀ i : Fin (l j + 1),
      ‖c (tierCoeffIdx l j i.1) / c (tierCoeffIdx l j (l j))‖ ≤
        2 * (2 : ℝ) ^ K * h ^ (D - tierDistExp k l j i.1) := fun i ↦ by
    have hcum_le : tierCumGapDeg k l j (l j - i.1) ≤ D := by
      dsimp [D]; rw [← tierCumGapDeg_last k l j, tierCumGapDeg_def, tierCumGapDeg_def]
      exact Nat.sub_le_sub_right (cumGapDeg_monotone hk.monotone (by omega)) _
    rw [show D - tierDistExp k l j i.1 = tierCumGapDeg k l j (l j - i.1) by
      dsimp [D]; rw [tierDistExp_def]; omega]
    exact norm_tierCoeffQuot_le hk hk0 hc0 hcL hz hanti hreg hsep j (Nat.lt_succ_iff.mp i.isLt)
  have hMin_pos : 0 < M_in := zero_lt_one.trans_le hreg.one_le_in
  constructor
  · by_contra hlt; push Not at hlt
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (l j + 1))),
      show (0 : Fin (l j + 1)).1 = 0 from rfl, tierDistExp_zero, pow_zero, mul_one] at heval
    have hnorm_c0 : ‖c (tierCoeffIdx l j 0) / c (tierCoeffIdx l j (l j))‖ ≤
        (l j : ℝ) * (2 * (2 : ℝ) ^ K * factorRootLowerConst K M_in * h ^ D) := by
      rw [eq_neg_of_add_eq_zero_left heval, norm_neg]
      refine (norm_sum_le _ _).trans <|
        (Finset.sum_le_sum (g := fun _ ↦ 2 * (2 : ℝ) ^ K * factorRootLowerConst K M_in * h ^ D)
          fun i hi ↦ ?_).trans_eq (by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
              Nat.add_sub_cancel, nsmul_eq_mul])
      rw [norm_mul, norm_pow]
      have he_pos : 1 ≤ tierDistExp k l j i.1 := by
        have hlt_e := tierDistExp_strictMono_fin hk hsum_succ
          (Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero (Fin.val_ne_of_ne (Finset.mem_erase.mp hi).1)) :
            (0 : Fin (l j + 1)) < i)
        dsimp only at hlt_e; simp only [Nat.zero_mod, tierDistExp_zero] at hlt_e; omega
      have hpow_c := (pow_le_pow_of_le_one (factorRootLowerConst_pos K hreg.one_le_in).le
        (factorRootLowerConst_le_one K hreg.one_le_in) he_pos).trans_eq (pow_one _)
      have h1 := mul_le_mul (hcoeff_bd i)
        (pow_le_pow_left₀ (norm_nonneg _) hlt.le (tierDistExp k l j i.1))
        (by positivity) (by positivity)
      rw [mul_pow, show 2 * (2 : ℝ) ^ K * h ^ (D - tierDistExp k l j i.1) *
        (factorRootLowerConst K M_in ^ tierDistExp k l j i.1 * h ^ tierDistExp k l j i.1) =
        2 * (2 : ℝ) ^ K * factorRootLowerConst K M_in ^ tierDistExp k l j i.1 *
          (h ^ (D - tierDistExp k l j i.1) * h ^ tierDistExp k l j i.1) by ring,
        ← pow_add, Nat.sub_add_cancel (tierDistExp_le k l j i.1)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_c (by positivity))
        (pow_nonneg hh_pos.le _))
    have hlo_c0 : (1 / 3 : ℝ) * (1 / M_in ^ K) * h ^ D ≤
        ‖c (tierCoeffIdx l j 0) / c (tierCoeffIdx l j (l j))‖ := by
      refine le_trans ?_ (norm_tierCoeffQuot_zero_ge hk hk0 hc0 hcL hz hanti hreg hsep j)
      rw [div_pow, show (1 / 3 : ℝ) * (1 / M_in ^ K) * h ^ D = (1 / 3 : ℝ) * (h ^ D / M_in ^ K)
        by ring]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (pow_nonneg hh_pos.le D)
        (pow_pos hMin_pos D) (pow_le_pow_right₀ hreg.one_le_in hD_le_K)) (by norm_num)
    have hpos_rhs : 0 < 2 * (2 : ℝ) ^ K * factorRootLowerConst K M_in * h ^ D := by
      have := factorRootLowerConst_pos K hreg.one_le_in; positivity
    have hstrict : (l j : ℝ) * (2 * (2 : ℝ) ^ K * factorRootLowerConst K M_in * h ^ D) <
        (1 / 3 : ℝ) * (1 / M_in ^ K) * h ^ D := by
      refine (mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_of_le hlj_le_K :
        (l j : ℝ) < (K : ℝ) + 1) hpos_rhs).trans_eq ?_
      rw [factorRootLowerConst_def]
      have hK1 : ((K : ℝ) + 1) ≠ 0 := by positivity
      have h2K : (2 : ℝ) ^ K ≠ 0 := by positivity
      have hMK : M_in ^ K ≠ 0 := by positivity
      field_simp [hK1, h2K, hMK]; ring
    linarith
  · by_contra hgt; push Not at hgt
    have hC_pos : 0 < factorRootUpperConst K :=
      lt_of_lt_of_le zero_lt_one (one_le_factorRootUpperConst K)
    have hw_pos : 0 < ‖w‖ := lt_trans (mul_pos hC_pos hh_pos) hgt
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last (l j))),
      Fin.val_last, div_self hcj, one_mul, tierDistExp_last] at heval
    have hratio_lt : h / ‖w‖ < 1 / factorRootUpperConst K := by
      rw [div_lt_div_iff₀ hw_pos hC_pos, one_mul, mul_comm]; exact hgt
    have hratio_le1 : h / ‖w‖ ≤ 1 :=
      hratio_lt.le.trans (div_le_one_of_le₀ (one_le_factorRootUpperConst K) hC_pos.le)
    have hnorm_top : ‖w‖ ^ D ≤ (l j : ℝ) * (2 * (2 : ℝ) ^ K * (h / ‖w‖) * ‖w‖ ^ D) := by
      have htop_eq : ‖w‖ ^ D = ‖∑ i ∈ Finset.univ.erase (Fin.last (l j)),
          (c (tierCoeffIdx l j i.1) / c (tierCoeffIdx l j (l j))) *
            w ^ tierDistExp k l j i.1‖ := by
        rw [← norm_pow, eq_neg_of_add_eq_zero_left heval, norm_neg]
      conv_lhs => rw [htop_eq]
      refine (norm_sum_le _ _).trans <|
        (Finset.sum_le_sum (g := fun _ ↦ 2 * (2 : ℝ) ^ K * (h / ‖w‖) * ‖w‖ ^ D)
          fun i hi ↦ ?_).trans_eq (by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
              Nat.add_sub_cancel, nsmul_eq_mul])
      rw [norm_mul, norm_pow]
      have he_lt : tierDistExp k l j i.1 < D := by
        simpa [D, tierDistExp_last] using tierDistExp_strictMono_fin hk hsum_succ
          (lt_of_le_of_ne (Fin.le_last i) (Finset.mem_erase.mp hi).1)
      have hpow_r := (pow_le_pow_of_le_one (div_nonneg hh_pos.le hw_pos.le) hratio_le1
        (by omega : 1 ≤ D - tierDistExp k l j i.1)).trans_eq (pow_one _)
      have h1 := mul_le_mul_of_nonneg_right (hcoeff_bd i)
        (pow_nonneg hw_pos.le (tierDistExp k l j i.1))
      have hrew : h ^ (D - tierDistExp k l j i.1) * ‖w‖ ^ tierDistExp k l j i.1 =
          (h / ‖w‖) ^ (D - tierDistExp k l j i.1) * ‖w‖ ^ D := by
        have hwD : ‖w‖ ^ D = ‖w‖ ^ (D - tierDistExp k l j i.1) * ‖w‖ ^ tierDistExp k l j i.1 := by
          rw [← pow_add, Nat.sub_add_cancel he_lt.le]
        rw [div_pow, hwD, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hw_pos.ne')]
      rw [mul_assoc, hrew, ← mul_assoc] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_r (by positivity))
        (pow_nonneg hw_pos.le _))
    have hcoef_lt : (l j : ℝ) * (2 * (2 : ℝ) ^ K * (h / ‖w‖)) < 1 :=
      (mul_le_mul (by exact_mod_cast hlj_le_K)
        (mul_le_mul_of_nonneg_left hratio_lt.le (by positivity))
        (by positivity) (Nat.cast_nonneg K)).trans_lt <|
        (by ring : (K : ℝ) * (2 * (2 : ℝ) ^ K * (1 / factorRootUpperConst K)) =
          2 * (K : ℝ) * (2 : ℝ) ^ K / factorRootUpperConst K).trans_lt
        (by rw [div_lt_one hC_pos, factorRootUpperConst_def]; linarith)
    linarith [mul_lt_mul_of_pos_right hcoef_lt (pow_pos hw_pos D)]

/-- Cross-tier root separation for the rough factors (`|w_1| ≫ |w_2| ≫ … ≫ |w_s|`). -/
theorem factorRootSize_sep {L s : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k) (hk0 : k 0 = 0)
    {c : Fin (L + 1) → ℂ} (hc0 : c 0 ≠ 0) (hcL : c (Fin.last L) = 1)
    {z : Fin (k (Fin.last L)) → ℂ} (hz : IsRootEnumeration (sparsePoly k c) z)
    (hanti : Antitone fun i ↦ ‖z i‖) {l : Fin s → ℕ} {M_in M_sep : ℝ}
    (hreg : IsTierRegime k z l M_in M_sep)
    (hsep : 2 * (2 : ℝ) ^ k (Fin.last L) * M_in ≤ M_sep)
    {j₁ j₂ : Fin s} (hj : j₁ < j₂) {w₁ w₂ : ℂ}
    (hw₁ : w₁ ∈ (roughFactor k c l j₁).roots) (hw₂ : w₂ ∈ (roughFactor k c l j₂).roots) :
    (M_sep * factorRootLowerConst (k (Fin.last L)) M_in /
      factorRootUpperConst (k (Fin.last L))) * ‖w₂‖ ≤ ‖w₁‖ := by
  have h1 := (factorRootSize_bounds hk hk0 hc0 hcL hz hanti hreg hsep j₁ hw₁).1
  have h2 := (factorRootSize_bounds hk hk0 hc0 hcL hz hanti hreg hsep j₂ hw₂).2
  have hC_pos : 0 < factorRootUpperConst (k (Fin.last L)) :=
    lt_of_lt_of_le zero_lt_one (one_le_factorRootUpperConst _)
  have hc_nn : 0 ≤ factorRootLowerConst (k (Fin.last L)) M_in :=
    (factorRootLowerConst_pos _ hreg.one_le_in).le
  rw [div_mul_eq_mul_div, div_le_iff₀ hC_pos]
  have := mul_le_mul_of_nonneg_left h2 (mul_nonneg (zero_le_one.trans hreg.one_le_sep) hc_nn)
  have := mul_le_mul_of_nonneg_left (mul_tierRefHeight_le_of_lt hreg hj)
    (mul_nonneg hC_pos.le hc_nn)
  have := mul_le_mul_of_nonneg_right h1 hC_pos.le; linarith

end FactorRootSize

section FactorizationError

/-- Uniform combinatorial prefactor `((L + 1) * (2 * 2^K))^L` for the factorisation error bound. -/
noncomputable def factErrConst (L K : ℕ) : ℝ := (((L : ℝ) + 1) * (2 * (2 : ℝ) ^ K)) ^ L
theorem factErrConst_def (L K : ℕ) :
    factErrConst L K = (((L : ℝ) + 1) * (2 * (2 : ℝ) ^ K)) ^ L := by rfl
theorem factErrConst_pos (L K : ℕ) : 0 < factErrConst L K := by rw [factErrConst_def]; positivity

private def mainTupleMap {s : ℕ} (l : Fin s → ℕ) :
    Option ((p : Fin s) × Fin (l p)) → ((j : Fin s) → Fin (l j + 1))
  | none => fun j ↦ Fin.last (l j)
  | some ⟨p, i⟩ => fun j ↦
      if j < p then 0
      else if h : j = p then ⟨i.1, by rw [h]; exact Nat.lt_succ_of_lt i.isLt⟩
      else Fin.last (l j)

private lemma mainTupleMap_injective {s : ℕ} (l : Fin s → ℕ) :
    Function.Injective (mainTupleMap l) := by
  rintro (_ | ⟨p₁, i₁⟩) (_ | ⟨p₂, i₂⟩) hxy
  · rfl
  · have hv := congrArg Fin.val (congrFun hxy p₂)
    simp only [mainTupleMap, lt_irrefl, ↓reduceIte, ↓reduceDIte, Fin.val_last] at hv
    have := i₂.isLt; omega
  · have hv := congrArg Fin.val (congrFun hxy p₁)
    simp only [mainTupleMap, lt_irrefl, ↓reduceIte, ↓reduceDIte, Fin.val_last] at hv
    have := i₁.isLt; omega
  · have hp : p₁ = p₂ := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hv := congrArg Fin.val (congrFun hxy p₂)
        simp only [mainTupleMap, not_lt.mpr hlt.le, (ne_of_lt hlt).symm, lt_irrefl,
          ↓reduceIte, ↓reduceDIte, Fin.val_last] at hv; have := i₂.isLt; omega
      · have hv := congrArg Fin.val (congrFun hxy p₁)
        simp only [mainTupleMap, not_lt.mpr hlt.le, (ne_of_lt hlt).symm, lt_irrefl,
          ↓reduceIte, ↓reduceDIte, Fin.val_last] at hv; have := i₁.isLt; omega
    subst hp; have hv := congrArg Fin.val (congrFun hxy p₁)
    simp only [mainTupleMap, lt_irrefl, ↓reduceIte, ↓reduceDIte] at hv; rw [Fin.ext hv]

private lemma exists_pair_of_notMem_mainTuples {s : ℕ} (hs : 1 ≤ s) {l : Fin s → ℕ}
    (hl : ∀ j, 1 ≤ l j) {f : (j : Fin s) → Fin (l j + 1)}
    (hnot : f ∉ (Finset.univ : Finset (Option ((p : Fin s) × Fin (l p)))).image (mainTupleMap l)) :
    ∃ a a' : Fin s, a < a' ∧ 0 < (f a).1 ∧ (f a').1 < l a' := by
  classical
  have hmem_some : ∀ (p : Fin s) (i : Fin (l p)), (∀ j < p, f j = 0) → (f p).1 = i.1 →
      (∀ j > p, f j = Fin.last (l j)) → False := fun p i hlt hp hgt ↦
    hnot <| Finset.mem_image.mpr ⟨some ⟨p, i⟩, Finset.mem_univ _, funext fun j ↦ by
      simp only [mainTupleMap]; split_ifs with h1 h2
      · exact (hlt j h1).symm
      · subst h2; exact Fin.ext hp.symm
      · exact (hgt j (lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2))).symm⟩
  let Snz : Finset (Fin s) := Finset.univ.filter fun j ↦ 0 < (f j).1
  have hne : Snz.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall0 : ∀ j : Fin s, f j = 0 := fun j ↦ by
      have : j ∉ Snz := hemp ▸ Finset.notMem_empty j
      simp only [Snz, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at this
      exact Fin.ext this
    exact hmem_some ⟨s - 1, by omega⟩ ⟨0, hl _⟩ (fun j _ ↦ hall0 j)
      (by simp [hall0]) (fun j hj ↦ absurd hj (not_lt.mpr (by change j.1 ≤ s - 1; omega)))
  let a := Snz.min' hne
  have ha_pos : 0 < (f a).1 := (Finset.mem_filter.mp (Snz.min'_mem hne)).2
  have ha_min : ∀ j : Fin s, j < a → f j = 0 := fun j hj ↦ by
    by_contra hne0
    exact absurd (Snz.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Nat.pos_of_ne_zero fun h0 ↦ hne0 (Fin.ext h0)⟩)) (not_le.mpr hj)
  by_contra hno; push Not at hno
  have hall : ∀ a' : Fin s, a < a' → f a' = Fin.last (l a') := fun a' ha' ↦
    Fin.ext (le_antisymm (Nat.lt_succ_iff.mp (f a').isLt) (hno a a' ha' ha_pos))
  by_cases halt : (f a).1 < l a
  · exact hmem_some a ⟨(f a).1, halt⟩ ha_min rfl hall
  · have ha_eq : f a = Fin.last (l a) :=
      Fin.ext (le_antisymm (Nat.lt_succ_iff.mp (f a).isLt) (Nat.le_of_not_lt halt))
    rcases Nat.eq_zero_or_pos a.1 with ha0 | hapos
    · exact hnot <| Finset.mem_image.mpr ⟨none, Finset.mem_univ _, funext fun j ↦
        (lt_or_eq_of_le (show a ≤ j from by change a.1 ≤ j.1; omega)).elim
          (fun hlt ↦ (hall j hlt).symm) (fun heq ↦ heq ▸ ha_eq.symm)⟩
    · let p : Fin s := ⟨a.1 - 1, by omega⟩
      have hpa : p < a := by change a.1 - 1 < a.1; omega
      refine hmem_some p ⟨0, hl p⟩ (fun j hj ↦ ha_min j (lt_trans hj hpa))
        (by simp [ha_min p hpa]) fun j hj ↦ ?_
      have hja : a ≤ j := by change a.1 ≤ j.1; change a.1 - 1 < j.1 at hj; omega
      exact (lt_or_eq_of_le hja).elim (hall j) (fun heq ↦ heq ▸ ha_eq)

private lemma mainTuples_sum_eq_sparsePoly {L s : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    (hk0 : k 0 = 0) {c : Fin (L + 1) → ℂ} (hcL : c (Fin.last L) = 1) {l : Fin s → ℕ}
    (hsum : ∑ j : Fin s, l j = L) (hc : ∀ j : Fin s, c (tierCoeffIdx l j (l j)) ≠ 0) (t : ℂ) :
    let term : (j : Fin s) → Fin (l j + 1) → ℂ := fun j i ↦
      (c (tierCoeffIdx l j i.1) / c (tierCoeffIdx l j (l j))) * t ^ tierDistExp k l j i.1
    (∑ f ∈ (Finset.univ : Finset (Option ((p : Fin s) × Fin (l p)))).image (mainTupleMap l),
        ∏ j : Fin s, term j (f j)) = (sparsePoly k c).eval t := by
  classical
  intro term
  rw [Finset.sum_image (fun _ _ _ _ h ↦ mainTupleMap_injective l h), Fintype.sum_option,
    eval_sparsePoly]
  have htel_coeff : ∀ p : Fin s,
      (∏ j ∈ Finset.univ.filter (· < p), (c (tierCoeffIdx l j 0) / c (tierCoeffIdx l j (l j)))) =
        c (tierCoeffIdx l p (l p)) := fun p ↦ by
    have hind : ∀ n (hn : n < s),
        (∏ j ∈ Finset.univ.filter (fun j : Fin s ↦ j.1 < n),
            (c (tierCoeffIdx l j 0) / c (tierCoeffIdx l j (l j)))) =
          c (tierCoeffIdx l ⟨n, hn⟩ (l ⟨n, hn⟩)) := by
      intro n; induction n with
      | zero =>
        intro h0
        have htop : tierCoeffIdx (L := L) l ⟨0, h0⟩ (l ⟨0, h0⟩) = Fin.last L := by
          ext; rw [tierCoeffIdx_top]; dsimp; rw [tierPrefix_zero, Nat.sub_zero]
        rw [show Finset.univ.filter (fun j : Fin s ↦ j.1 < 0) = ∅ by ext; simp,
          Finset.prod_empty, htop, hcL]
      | succ m ih =>
        intro hm; let jm : Fin s := ⟨m, by omega⟩; let jm1 : Fin s := ⟨m + 1, hm⟩
        rw [show Finset.univ.filter (fun j : Fin s ↦ j.1 < m + 1) =
            insert jm (Finset.univ.filter (fun j : Fin s ↦ j.1 < m)) by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, jm]; omega,
          Finset.prod_insert (by simp [jm]), ih (by omega),
          show tierCoeffIdx (L := L) l jm 0 = tierCoeffIdx (L := L) l jm1 (l jm1) by
            ext; simp [tierCoeffIdx_zero, tierCoeffIdx_top, jm, jm1,
              show jm.succ = jm1.castSucc from Fin.ext rfl],
          div_mul_cancel₀ _ (hc jm)]
    exact hind p.1 p.isLt
  have htel_exp : ∀ p : Fin s, (∑ j ∈ Finset.univ.filter (p < ·), tierDegree k l j) =
      k ⟨L - tierPrefix l p.succ, by omega⟩ := fun p ↦ by
    have hsplit_sum : (∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ j ≤ p), tierDegree k l j) +
        (∑ j ∈ Finset.univ.filter (p < ·), tierDegree k l j) = k (Fin.last L) := by
      rw [← sum_tierDegree_eq_last hk.monotone hk0 hsum]
      convert Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin s ↦ j ≤ p)
        (fun j ↦ tierDegree k l j) using 2
      congr 1; ext j; simp [not_le]
    have hle_sum : (∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ j ≤ p), tierDegree k l j) =
        cumGapDeg k (tierPrefix l p.succ) := by
      rw [← sum_tierDegree_lt_eq_cumGapDeg hk.monotone l p.succ, Finset.sum_filter]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [show j ≤ p ↔ j.1 < p.succ.1 by rw [Fin.le_def, Fin.val_succ]; omega]
    rw [hle_sum, cumGapDeg_of_le k (hsum ▸ tierPrefix_le_last l p.succ)] at hsplit_sum
    have := hk.monotone (Fin.le_last (⟨L - tierPrefix l p.succ, by omega⟩ : Fin (L + 1))); omega
  have hnone : ∏ j : Fin s, term j (mainTupleMap l none j) =
      c (Fin.last L) * t ^ k (Fin.last L) := by
    rw [Finset.prod_congr rfl fun j _ ↦ show term j (mainTupleMap l none j) =
        t ^ tierDegree k l j by simp [term, mainTupleMap, div_self (hc j), tierDistExp_last],
      Finset.prod_pow_eq_pow_sum, sum_tierDegree_eq_last hk.monotone hk0 hsum, hcL, one_mul]
  have hsome : ∀ x : (p : Fin s) × Fin (l p), ∏ j : Fin s, term j (mainTupleMap l (some x) j) =
      c (tierCoeffIdx l x.1 x.2.1) * t ^ k (tierCoeffIdx l x.1 x.2.1) := by
    rintro ⟨p, i⟩; dsimp only
    have hsum_p : tierPrefix l p.succ ≤ L := hsum ▸ tierPrefix_le_last l p.succ
    have hpart : Finset.univ.erase p =
        Finset.univ.filter (· < p) ∪ Finset.univ.filter (p < ·) := by
      ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_filter, true_and]; exact ne_iff_lt_or_gt
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p), hpart, Finset.prod_union
      (Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ not_lt.mpr h1.le h2)]
    have hL1 : ∏ j ∈ Finset.univ.filter (· < p), term j (mainTupleMap l (some ⟨p, i⟩) j) =
        c (tierCoeffIdx l p (l p)) := by
      rw [← htel_coeff p]; exact Finset.prod_congr rfl fun j hj ↦ by
        simp [term, mainTupleMap, (Finset.mem_filter.mp hj).2, tierDistExp_zero]
    have hR1 : ∏ j ∈ Finset.univ.filter (p < ·), term j (mainTupleMap l (some ⟨p, i⟩) j) =
        t ^ k ⟨L - tierPrefix l p.succ, by omega⟩ := by
      rw [← htel_exp p, ← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_congr rfl fun j hj ↦ by
        have hj' := (Finset.mem_filter.mp hj).2
        simp [term, mainTupleMap, not_lt.mpr hj'.le, ne_of_gt hj', div_self (hc j),
          tierDistExp_last]
    have hM1 : term p (mainTupleMap l (some ⟨p, i⟩) p) =
        (c (tierCoeffIdx l p i.1) / c (tierCoeffIdx l p (l p))) * t ^ tierDistExp k l p i.1 := by
      simp [term, mainTupleMap]
    have hdist : tierDistExp k l p i.1 + k ⟨L - tierPrefix l p.succ, by omega⟩ =
        k (tierCoeffIdx l p i.1) := by
      have hps' := tierPrefix_succ l p
      rw [tierDistExp_eq_sub hk hsum_p i.isLt.le,
        show (⟨L - tierPrefix l p.succ + i.1, by omega⟩ : Fin (L + 1)) =
          tierCoeffIdx l p i.1 from Fin.ext (tierCoeffIdx_val_eq l p hsum_p i.isLt.le).symm]
      have hle_fin : (⟨L - tierPrefix l p.succ, by omega⟩ : Fin (L + 1)) ≤
        tierCoeffIdx l p i.1 := by
        rw [Fin.le_def]; dsimp; rw [tierCoeffIdx_val_eq l p hsum_p i.isLt.le]; omega
      have := hk.monotone hle_fin; omega
    rw [hL1, hR1, hM1, show (c (tierCoeffIdx l p i.1) / c (tierCoeffIdx l p (l p)) *
          t ^ tierDistExp k l p i.1) *
        (c (tierCoeffIdx l p (l p)) * t ^ k ⟨L - tierPrefix l p.succ, by omega⟩) =
        (c (tierCoeffIdx l p i.1) / c (tierCoeffIdx l p (l p)) * c (tierCoeffIdx l p (l p))) *
          (t ^ tierDistExp k l p i.1 * t ^ k ⟨L - tierPrefix l p.succ, by omega⟩) by ring,
      div_mul_cancel₀ _ (hc p), ← pow_add, hdist]
  rw [hnone, Finset.sum_congr rfl fun x _ ↦ hsome x]
  symm; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last L))]; congr 1; symm
  refine Finset.sum_bij (fun x _ ↦ tierCoeffIdx l x.1 x.2.1) (fun x _ ↦ ?_)
    (fun x₁ _ x₂ _ heq ↦ ?_) (fun idx hidx ↦ ?_) (fun _ _ ↦ rfl)
  · refine Finset.mem_erase.mpr ⟨fun hlast ↦ ?_, Finset.mem_univ _⟩
    have hv := congrArg Fin.val hlast
    have hsum_x := hsum ▸ tierPrefix_le_last l x.1.succ
    rw [tierCoeffIdx_val_eq l x.1 hsum_x x.2.isLt.le, Fin.val_last] at hv
    have := tierPrefix_succ l x.1; have := x.2.isLt; omega
  · have h1 := tierCoeffIdx_val_eq l x₁.1 (hsum ▸ tierPrefix_le_last l x₁.1.succ) x₁.2.isLt.le
    have h2 := tierCoeffIdx_val_eq l x₂.1 (hsum ▸ tierPrefix_le_last l x₂.1.succ) x₂.2.isLt.le
    have hv : (tierCoeffIdx (L := L) l x₁.1 x₁.2.1).1 = (tierCoeffIdx (L := L) l x₂.1 x₂.2.1).1 :=
      congrArg Fin.val heq
    rw [h1, h2] at hv
    have hp : x₁.1 = x₂.1 := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
      · have := tierPrefix_monotone l (Fin.succ_le_castSucc_iff.mpr hlt)
        have := tierPrefix_succ l x₂.1; have := x₁.2.isLt; have := x₂.2.isLt
        have := hsum ▸ tierPrefix_le_last l x₂.1.succ; omega
      · have := tierPrefix_monotone l (Fin.succ_le_castSucc_iff.mpr hlt)
        have := tierPrefix_succ l x₁.1; have := x₁.2.isLt; have := x₂.2.isLt
        have := hsum ▸ tierPrefix_le_last l x₁.1.succ; omega
    rcases x₁ with ⟨p₁, i₁⟩; rcases x₂ with ⟨p₂, i₂⟩; dsimp only at hp hv; subst hp
    rw [Fin.ext (by omega : i₁.1 = i₂.1)]
  · have hpos : 0 < L - idx.1 := by
      have := idx.isLt; have : idx.1 ≠ L := Fin.val_ne_of_ne (Finset.mem_erase.mp hidx).1; omega
    let S := Finset.univ.filter fun p : Fin s ↦ L - idx.1 ≤ tierPrefix l p.succ
    have hSne : S.Nonempty := by
      have hs : 0 < s := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at hsum; omega
      exact ⟨⟨s - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [show (⟨s - 1, by omega⟩ : Fin s).succ = Fin.last s from Fin.ext (by simp; omega),
          tierPrefix_last, hsum]; omega⟩⟩
    let p := S.min' hSne
    have hp_hi : L - idx.1 ≤ tierPrefix l p.succ := (Finset.mem_filter.mp (S.min'_mem hSne)).2
    have hp_lo : tierPrefix l p.castSucc < L - idx.1 := by
      rcases Nat.eq_zero_or_pos p.1 with hp0 | hppos
      · rwa [show p.castSucc = 0 from Fin.ext hp0, tierPrefix_zero]
      · let p' : Fin s := ⟨p.1 - 1, by omega⟩
        have hnot : p' ∉ S := fun hm ↦ absurd (S.min'_le p' hm)
          (not_le.mpr (by change p.1 - 1 < p.1; omega))
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
        rwa [show p'.succ = p.castSucc from Fin.ext (by simp [p']; omega)] at hnot
    have hps := tierPrefix_succ l p; have hsum_p := hsum ▸ tierPrefix_le_last l p.succ
    let q_val : ℕ := l p - (L - idx.1 - tierPrefix l p.castSucc)
    have hq_lt : q_val < l p := by dsimp [q_val]; omega
    refine ⟨⟨p, ⟨q_val, hq_lt⟩⟩, Finset.mem_univ _, ?_⟩
    ext; dsimp only; rw [tierCoeffIdx_val_eq l p hsum_p hq_lt.le]; dsimp [q_val]; omega

private lemma exists_antitone_threshold {s : ℕ} {h : Fin s → ℝ} (hh : Antitone h) (x : ℝ) :
    ∃ q : Fin (s + 1), (∀ j : Fin s, j.1 < q.1 → x ≤ h j) ∧ (∀ j : Fin s, q.1 ≤ j.1 → h j ≤ x) := by
  induction s with
  | zero => exact ⟨0, fun j ↦ j.elim0, fun j ↦ j.elim0⟩
  | succ m ih =>
    obtain ⟨q, hlt, hge⟩ := ih (fun a b hab ↦ hh (Fin.castSucc_le_castSucc_iff.mpr hab))
    by_cases hx : x ≤ h (Fin.last m)
    · exact ⟨Fin.last (m + 1), fun j _ ↦ hx.trans (hh (Fin.le_last j)),
        fun j hj ↦ absurd j.isLt (not_lt.mpr hj)⟩
    · refine ⟨q.castSucc, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
      · have hjm : j.1 < m := lt_of_lt_of_le hj (Nat.lt_succ_iff.mp q.isLt)
        exact hlt ⟨j.1, hjm⟩ hj
      · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp j.isLt) with hlast | hjm
        · exact (Fin.ext hlast : j = Fin.last m) ▸ (not_le.mp hx).le
        · exact hge ⟨j.1, hjm⟩ hj

private lemma pow_mul_pow_le_div {x y M : ℝ} (d : ℕ) {e : ℕ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hM : 1 ≤ M) (he : 1 ≤ e) (h : y ≤ x / M) : x ^ d * y ^ e ≤ (1 / M) * x ^ (d + e) := by
  have h1 : y ^ e ≤ (1 / M) ^ e * x ^ e :=
    (pow_le_pow_left₀ hy h e).trans_eq (by rw [div_pow, one_div, inv_pow, mul_comm]; rfl)
  have h2 := (pow_le_pow_of_le_one (by positivity)
    (div_le_one_of_le₀ hM (zero_le_one.trans hM)) he).trans_eq (pow_one _)
  exact (mul_le_mul_of_nonneg_left h1 (pow_nonneg hx d)).trans <|
    (by rw [pow_add]; ring : x ^ d * ((1 / M) ^ e * x ^ e) = (1 / M) ^ e * x ^ (d + e)).trans_le
      (mul_le_mul_of_nonneg_right h2 (pow_nonneg hx _))

private lemma pair_pow_le_div {h1 h2 t M : ℝ} (d1 e1 d2 e2 : ℕ) (hh1 : 0 ≤ h1) (hh2 : 0 ≤ h2)
    (ht : 0 ≤ t) (hM : 1 ≤ M) (he1 : 1 ≤ e1) (hd2 : 1 ≤ d2) (ht1 : t ≤ h1) (ht2 : h2 ≤ t)
    (hsep : M * h2 ≤ h1) :
    (h1 ^ d1 * t ^ e1) * (h2 ^ d2 * t ^ e2) ≤ (1 / M) * (h1 ^ (d1 + e1) * t ^ (d2 + e2)) := by
  have hp1 : t ^ e1 ≤ t * h1 ^ (e1 - 1) := by
    conv_lhs => rw [show e1 = 1 + (e1 - 1) by omega, pow_add, pow_one]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht ht1 _) ht
  have hp2 : h2 ^ d2 ≤ h2 * t ^ (d2 - 1) := by
    conv_lhs => rw [show d2 = 1 + (d2 - 1) by omega, pow_add, pow_one]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh2 ht2 _) hh2
  have h2_le : h2 ≤ h1 / M := by rw [le_div_iff₀ (zero_lt_one.trans_le hM), mul_comm]; exact hsep
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hp1 (pow_nonneg hh1 d1))
    (mul_le_mul_of_nonneg_right hp2 (pow_nonneg ht e2)) (by positivity) (by positivity)).trans ?_
  have hpa : h1 ^ d1 * h1 ^ (e1 - 1) * h1 = h1 ^ (d1 + e1) := by
    rw [← pow_add, ← pow_succ, show d1 + (e1 - 1) + 1 = d1 + e1 by omega]
  have hpt : t * t ^ (d2 - 1) * t ^ e2 = t ^ (d2 + e2) := by
    rw [← pow_succ', ← pow_add, show d2 - 1 + 1 + e2 = d2 + e2 by omega]
  calc h1 ^ d1 * (t * h1 ^ (e1 - 1)) * (h2 * t ^ (d2 - 1) * t ^ e2)
      = h2 * (h1 ^ d1 * h1 ^ (e1 - 1)) * (t * t ^ (d2 - 1) * t ^ e2) := by ring
    _ ≤ (h1 / M) * (h1 ^ d1 * h1 ^ (e1 - 1)) * (t * t ^ (d2 - 1) * t ^ e2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2_le (by positivity))
          (by positivity)
    _ = (1 / M) * ((h1 ^ d1 * h1 ^ (e1 - 1) * h1) * (t * t ^ (d2 - 1) * t ^ e2)) := by ring
    _ = (1 / M) * (h1 ^ (d1 + e1) * t ^ (d2 + e2)) := by rw [hpa, hpt]

/-- Master factorisation error bound valid at EVERY `t : ℂ` relative to its canonical tier
threshold `q : Fin (s + 1)` (`‖t‖ ≤ h_j` for `j < q`, `h_j ≤ ‖t‖` for `j ≥ q`). -/
theorem norm_eval_roughFactorError_le_master {L s : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    (hk0 : k 0 = 0) {c : Fin (L + 1) → ℂ} (hc0 : c 0 ≠ 0) (hcL : c (Fin.last L) = 1)
    {z : Fin (k (Fin.last L)) → ℂ} (hz : IsRootEnumeration (sparsePoly k c) z)
    (hanti : Antitone fun i ↦ ‖z i‖) {l : Fin s → ℕ} {M_in M_sep : ℝ}
    (hreg : IsTierRegime k z l M_in M_sep)
    (hsep : 2 * (2 : ℝ) ^ k (Fin.last L) * M_in ≤ M_sep) (t : ℂ) :
    ∃ q : Fin (s + 1),
      (∀ j : Fin s, j.1 < q.1 → ‖t‖ ≤ tierRefHeight k z l j) ∧
      (∀ j : Fin s, q.1 ≤ j.1 → tierRefHeight k z l j ≤ ‖t‖) ∧
      ‖(roughFactorError k c l).eval t‖ ≤ (factErrConst L (k (Fin.last L)) / M_sep) *
        ∏ j : Fin s, if j.1 < q.1 then tierRefHeight k z l j ^ tierDegree k l j
          else ‖t‖ ^ tierDegree k l j := by
  classical
  let K := k (Fin.last L)
  have hc_ne : ∀ j : Fin s, c (tierCoeffIdx l j (l j)) ≠ 0 :=
    fun j ↦ (norm_tierPivot_bounds hk hk0 hc0 hcL hz hanti hreg hsep j).2.2
  have hanti_h : Antitone (tierRefHeight k z l) := fun a b hab ↦
    (eq_or_lt_of_le hab).elim (fun h ↦ h ▸ le_rfl) fun hlt ↦
      (le_mul_of_one_le_left (tierRefHeight_nonneg k z l b) hreg.one_le_sep).trans
        (mul_tierRefHeight_le_of_lt hreg hlt)
  obtain ⟨q, hlt_q, hge_q⟩ := exists_antitone_threshold hanti_h ‖t‖
  refine ⟨q, hlt_q, hge_q, ?_⟩
  let term : (j : Fin s) → Fin (l j + 1) → ℂ := fun j i ↦
    (c (tierCoeffIdx l j i.1) / c (tierCoeffIdx l j (l j))) * t ^ tierDistExp k l j i.1
  let mainSet := (Finset.univ : Finset (Option ((p : Fin s) × Fin (l p)))).image (mainTupleMap l)
  let B : Fin s → ℝ := fun j ↦
    if j.1 < q.1 then tierRefHeight k z l j ^ tierDegree k l j else ‖t‖ ^ tierDegree k l j
  have hB_nn : ∀ j : Fin s, 0 ≤ B j := fun j ↦ by
    dsimp [B]; split_ifs
    · exact pow_nonneg (tierRefHeight_nonneg k z l j) _
    · exact pow_nonneg (norm_nonneg t) _
  have hE_eq : (roughFactorError k c l).eval t =
      ∑ f ∈ Finset.univ \ mainSet, ∏ j : Fin s, term j (f j) := by
    rw [eval_roughFactorError, eval_roughFactorization,
      show ∏ j : Fin s, (roughFactor k c l j).eval t =
        ∑ f : (j : Fin s) → Fin (l j + 1), ∏ j : Fin s, term j (f j) by
        simp only [eval_roughFactor]; exact Fintype.prod_sum term,
      ← Finset.sum_sdiff (Finset.subset_univ mainSet),
      mainTuples_sum_eq_sparsePoly hk hk0 hcL hreg.sum_l hc_ne t, add_sub_cancel_right]
  let C0 : ℝ := 2 * (2 : ℝ) ^ K
  have hterm_raw : ∀ (j : Fin s) (i : Fin (l j + 1)),
      ‖term j i‖ ≤ C0 * (tierRefHeight k z l j ^ tierCumGapDeg k l j (l j - i.1) *
        ‖t‖ ^ tierDistExp k l j i.1) := fun j i ↦ by
    dsimp [term, C0, K]; rw [norm_mul, norm_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (norm_tierCoeffQuot_le hk hk0 hc0 hcL hz hanti hreg hsep j (Nat.lt_succ_iff.mp i.isLt))
      (pow_nonneg (norm_nonneg t) _)
  have hdeg_split : ∀ (j : Fin s) (i : Fin (l j + 1)),
      tierCumGapDeg k l j (l j - i.1) + tierDistExp k l j i.1 = tierDegree k l j := fun j i ↦ by
    have hcum_le : tierCumGapDeg k l j (l j - i.1) ≤ tierDegree k l j := by
      rw [← tierCumGapDeg_last k l j, tierCumGapDeg_def, tierCumGapDeg_def]
      exact Nat.sub_le_sub_right (cumGapDeg_monotone hk.monotone (by omega)) _
    rw [tierDistExp_def]; omega
  have hterm_B : ∀ (j : Fin s) (i : Fin (l j + 1)), ‖term j i‖ ≤ C0 * B j := fun j i ↦ by
    refine (hterm_raw j i).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    dsimp [B]; split_ifs with hjq
    · rw [← hdeg_split j i, pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hlt_q j hjq) _)
        (pow_nonneg (tierRefHeight_nonneg k z l j) _)
    · rw [← hdeg_split j i, pow_add]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (tierRefHeight_nonneg k z l j) (hge_q j (not_lt.mp hjq)) _)
        (pow_nonneg (norm_nonneg _) _)
  have hsep_pos : 0 < M_sep := zero_lt_one.trans_le hreg.one_le_sep
  have hrem_bd : ∀ f ∈ Finset.univ \ mainSet,
      ‖∏ j : Fin s, term j (f j)‖ ≤ (C0 ^ s / M_sep) * ∏ j : Fin s, B j := fun f hf ↦ by
    obtain ⟨a, a', haa', ha_pos, ha'_lt⟩ :=
      exists_pair_of_notMem_mainTuples hreg.s_pos hreg.l_pos (Finset.mem_sdiff.mp hf).2
    have he_a : 1 ≤ tierDistExp k l a (f a).1 := by
      have hlt_e := tierDistExp_strictMono_fin hk (hreg.sum_l ▸ tierPrefix_le_last l a.succ)
        (show (0 : Fin (l a + 1)) < f a from ha_pos)
      dsimp only at hlt_e; rw [show (0 : Fin (l a + 1)).1 = 0 from rfl, tierDistExp_zero] at hlt_e
      omega
    have hd_a' : 1 ≤ tierCumGapDeg k l a' (l a' - (f a').1) := by
      have := hreg.sum_l ▸ tierPrefix_le_last l a'.succ; have := tierPrefix_succ l a'
      rw [tierCumGapDeg_def]
      have := cumGapDeg_strictMono hk (by omega : tierPrefix l a'.castSucc ≤ L)
        (by omega : tierPrefix l a'.castSucc + (l a' - (f a').1) ≤ L) (by omega); omega
    have hsingle_gain : ∀ idx : Fin s, ‖term idx (f idx)‖ ≤ (C0 / M_sep) * B idx →
        ‖∏ j : Fin s, term j (f j)‖ ≤ (C0 ^ s / M_sep) * ∏ j : Fin s, B j := fun idx hidx ↦ by
      rw [norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ idx)]
      refine (mul_le_mul hidx (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
        fun j _ ↦ hterm_B j (f j)) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
        (mul_nonneg (by positivity) (hB_nn idx))).trans_eq ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ idx), Finset.card_fin,
        show (C0 / M_sep) * B idx * (C0 ^ (s - 1) * ∏ j ∈ Finset.univ.erase idx, B j) =
          (C0 * C0 ^ (s - 1) / M_sep) * (B idx * ∏ j ∈ Finset.univ.erase idx, B j) by ring,
        ← pow_succ', Nat.sub_add_cancel hreg.s_pos, Finset.mul_prod_erase _ _ (Finset.mem_univ idx)]
    by_cases h1 : a.1 + 1 < q.1
    · let a1 : Fin s := ⟨a.1 + 1, by omega⟩
      have ht_le : ‖t‖ ≤ tierRefHeight k z l a / M_sep := by
        rw [le_div_iff₀ hsep_pos, mul_comm]
        exact (mul_le_mul_of_nonneg_left (hlt_q a1 h1) hsep_pos.le).trans
          (mul_tierRefHeight_le_of_lt hreg (show a < a1 from by change a.1 < a.1 + 1; omega))
      refine hsingle_gain a ((hterm_raw a (f a)).trans ?_)
      have hpw := pow_mul_pow_le_div (tierCumGapDeg k l a (l a - (f a).1))
        (tierRefHeight_nonneg k z l a) (norm_nonneg t) hreg.one_le_sep he_a ht_le
      rw [hdeg_split] at hpw
      exact (mul_le_mul_of_nonneg_left hpw (by positivity)).trans_eq (by
        dsimp [B]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : a.1 < q.1) h)]; ring)
    · by_cases h2 : q.1 < a'.1
      · let b0 : Fin s := ⟨q.1, by omega⟩
        have hh_le : tierRefHeight k z l a' ≤ ‖t‖ / M_sep := by
          rw [le_div_iff₀ hsep_pos, mul_comm]
          exact (mul_tierRefHeight_le_of_lt hreg (show b0 < a' from h2)).trans (hge_q b0 le_rfl)
        refine hsingle_gain a' ((hterm_raw a' (f a')).trans ?_)
        have hpw := pow_mul_pow_le_div (tierDistExp k l a' (f a').1)
          (norm_nonneg t) (tierRefHeight_nonneg k z l a') hreg.one_le_sep hd_a' hh_le
        rw [Nat.add_comm (tierDistExp _ _ _ _), hdeg_split] at hpw
        rw [mul_comm (tierRefHeight k z l a' ^ _)]
        exact (mul_le_mul_of_nonneg_left hpw (by positivity)).trans_eq (by
          dsimp [B]; rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]; ring)
      · have haq : a.1 < q.1 := by have : a.1 < a'.1 := haa'; omega
        have hqa' : q.1 ≤ a'.1 := by have : a.1 < a'.1 := haa'; omega
        have hpair : ‖term a (f a)‖ * ‖term a' (f a')‖ ≤ (C0 * C0 / M_sep) * (B a * B a') := by
          have hpw := pair_pow_le_div (tierCumGapDeg k l a (l a - (f a).1))
            (tierDistExp k l a (f a).1) (tierCumGapDeg k l a' (l a' - (f a').1))
            (tierDistExp k l a' (f a').1) (tierRefHeight_nonneg k z l a)
            (tierRefHeight_nonneg k z l a') (norm_nonneg t) hreg.one_le_sep he_a hd_a'
            (hlt_q a haq) (hge_q a' hqa') (mul_tierRefHeight_le_of_lt hreg haa')
          rw [hdeg_split, hdeg_split] at hpw
          have hraw := mul_le_mul (hterm_raw a (f a)) (hterm_raw a' (f a')) (norm_nonneg _)
            (by have := tierRefHeight_nonneg k z l a; positivity)
          have hsc := mul_le_mul_of_nonneg_left hpw (by positivity : 0 ≤ C0 * C0)
          dsimp [B]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd haq h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hqa'))]
          exact hraw.trans <| (by ring : C0 * _ * (C0 * _) = C0 * C0 * (_ * _)).trans_le
            (hsc.trans_eq (by ring))
        have ha'_mem : a' ∈ Finset.univ.erase a :=
          Finset.mem_erase.mpr ⟨ne_of_gt haa', Finset.mem_univ _⟩
        have hs2 : 2 ≤ s := by have := a'.isLt; have : a.1 < a'.1 := haa'; omega
        rw [norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
          ← Finset.mul_prod_erase _ _ ha'_mem, ← mul_assoc]
        refine (mul_le_mul hpair (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
          fun j _ ↦ hterm_B j (f j)) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
          (mul_nonneg (by positivity) (mul_nonneg (hB_nn a) (hB_nn a')))).trans_eq ?_
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem ha'_mem,
          Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]
        have hpow_s : C0 * C0 * C0 ^ (s - 1 - 1) = C0 ^ s := by
          rw [mul_assoc, ← pow_succ', ← pow_succ', show s - 1 - 1 + 1 + 1 = s by omega]
        rw [show (C0 * C0 / M_sep) * (B a * B a') *
              (C0 ^ (s - 1 - 1) * ∏ j ∈ (Finset.univ.erase a).erase a', B j) =
            (C0 * C0 * C0 ^ (s - 1 - 1) / M_sep) *
              (B a * (B a' * ∏ j ∈ (Finset.univ.erase a).erase a', B j)) by ring,
          hpow_s, Finset.mul_prod_erase _ _ ha'_mem,
          Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
  have hcard_le : ((Finset.univ \ mainSet).card : ℝ) ≤ ((L : ℝ) + 1) ^ s := by
    have h1 : (Finset.univ \ mainSet).card ≤ ∏ j : Fin s, (l j + 1) :=
      (Finset.card_le_univ _).trans_eq (by rw [Fintype.card_pi]; simp)
    have h2 : ∏ j : Fin s, (l j + 1) ≤ (L + 1) ^ s :=
      (Finset.prod_le_prod fun j _ ↦ Nat.add_le_add_right (hreg.l_le j).2 1).trans_eq (by simp)
    exact_mod_cast h1.trans h2
  have hpow_le : (((L : ℝ) + 1) * C0) ^ s ≤ factErrConst L K := by
    rw [factErrConst_def]
    exact pow_le_pow_right₀ (by
      have h1 : (1 : ℝ) ≤ (L : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) L]
      have h2 : (1 : ℝ) ≤ C0 := by
        dsimp [C0]; linarith [one_le_pow₀ (a := (2 : ℝ)) (n := K) (by norm_num)]
      nlinarith) hreg.s_le
  rw [hE_eq]
  change ‖∑ f ∈ Finset.univ \ mainSet, ∏ j : Fin s, term j (f j)‖ ≤
    (factErrConst L K / M_sep) * ∏ j : Fin s, B j
  refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum hrem_bd).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_right hcard_le (mul_nonneg (by positivity : 0 ≤ C0 ^ s / M_sep)
    (Finset.prod_nonneg (s := Finset.univ) fun j _ ↦ hB_nn j))
  have h2 : ((L : ℝ) + 1) ^ s * ((C0 ^ s / M_sep) * ∏ j : Fin s, B j) =
      ((((L : ℝ) + 1) * C0) ^ s / M_sep) * ∏ j : Fin s, B j := by
    rw [mul_pow ((L : ℝ) + 1) C0 s]; ring
  exact (h1.trans_eq h2).trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hpow_le hsep_pos.le) (Finset.prod_nonneg fun j _ ↦ hB_nn j))

/-- Factorisation error bound for `roughFactorError k c l` on every tier annulus. -/
theorem factErr_bound {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k) (hk0 : k 0 = 0)
    {M_in ε_f C_hi C_lo : ℝ} (hMin : 1 ≤ M_in) (hεf : 0 < ε_f) (hChi : 1 ≤ C_hi) :
    ∃ M_sep_min ≥ 1,
      ∀ {c : Fin (L + 1) → ℂ}, c 0 ≠ 0 → c (Fin.last L) = 1 →
        ∀ {z : Fin (k (Fin.last L)) → ℂ},
          IsRootEnumeration (sparsePoly k c) z → Antitone (fun i ↦ ‖z i‖) →
          ∀ {s : ℕ} {l : Fin s → ℕ} {M_sep : ℝ},
            IsTierRegime k z l M_in M_sep → M_sep_min ≤ M_sep →
            (∀ (r : Fin s) (t : ℂ), ‖t‖ ≤ C_hi * tierRefHeight k z l r →
              (∀ hr : r.1 + 1 < s, tierRefHeight k z l ⟨r.1 + 1, hr⟩ ≤ C_lo * ‖t‖) →
              ‖(roughFactorError k c l).eval t‖ ≤
                ε_f * (∏ j ∈ Finset.univ.filter (fun j : Fin s ↦ j.1 ≤ r.1),
                    tierRefHeight k z l j ^ tierDegree k l j) *
                  ‖t‖ ^ (∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ r.1 < j.1),
                    tierDegree k l j)) ∧
            (∀ (t : ℂ), (∀ h0 : 0 < s, tierRefHeight k z l ⟨0, h0⟩ ≤ C_lo * ‖t‖) →
              ‖(roughFactorError k c l).eval t‖ ≤ ε_f * ‖t‖ ^ k (Fin.last L)) := by
  let K := k (Fin.last L); let C := max C_hi C_lo
  have hC1 : 1 ≤ C := le_trans hChi (le_max_left _ _)
  let M_sep_min := max (2 * (2 : ℝ) ^ K * M_in) (factErrConst L K * C ^ K / ε_f)
  refine ⟨M_sep_min, le_trans (by
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num); nlinarith) (le_max_left _ _),
    fun {c} hc0 hcL {z} hz hanti {s} {l} {M_sep} hreg hMsep ↦ ?_⟩
  have hsep2 : 2 * (2 : ℝ) ^ K * M_in ≤ M_sep := (le_max_left _ _).trans hMsep
  have hMsep_pos : 0 < M_sep := zero_lt_one.trans_le hreg.one_le_sep
  have hanti_h : Antitone (tierRefHeight k z l) := fun a b hab ↦
    (eq_or_lt_of_le hab).elim (fun h ↦ h ▸ le_rfl) fun hlt ↦
      (le_mul_of_one_le_left (tierRefHeight_nonneg k z l b) hreg.one_le_sep).trans
        (mul_tierRefHeight_le_of_lt hreg hlt)
  have hcoef_le : factErrConst L K / M_sep * C ^ K ≤ ε_f := by
    have h1 : factErrConst L K * C ^ K / ε_f ≤ M_sep := (le_max_right _ _).trans hMsep
    rw [div_le_iff₀ hεf] at h1; rw [div_mul_eq_mul_div, div_le_iff₀ hMsep_pos]; linarith
  constructor
  · intro r t ht_hi ht_lo
    obtain ⟨q, _, _, herr⟩ :=
      norm_eval_roughFactorError_le_master hk hk0 hc0 hcL hz hanti hreg hsep2 t
    have hprod_le : (∏ j : Fin s, if j.1 < q.1 then tierRefHeight k z l j ^ tierDegree k l j
          else ‖t‖ ^ tierDegree k l j) ≤
        ∏ j : Fin s, C ^ tierDegree k l j *
          (if j.1 ≤ r.1 then tierRefHeight k z l j ^ tierDegree k l j
            else ‖t‖ ^ tierDegree k l j) :=
      Finset.prod_le_prod₀ (fun j _ ↦ by
        split_ifs
        · exact pow_nonneg (tierRefHeight_nonneg k z l j) _
        · exact pow_nonneg (norm_nonneg _) _) fun j _ ↦ by
        split_ifs with h1 h2 h2
        · exact le_mul_of_one_le_left
            (pow_nonneg (tierRefHeight_nonneg k z l j) _) (one_le_pow₀ hC1)
        · have hr1 : r.1 + 1 < s := by have := j.isLt; omega
          rw [← mul_pow]
          exact pow_le_pow_left₀ (tierRefHeight_nonneg k z l j)
            ((hanti_h (show (⟨r.1 + 1, hr1⟩ : Fin s) ≤ j by change r.1 + 1 ≤ j.1; omega)).trans
              ((ht_lo hr1).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))) _
        · rw [← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg t) (ht_hi.trans <|
            (mul_le_mul_of_nonneg_left (hanti_h (show j ≤
              r from h2)) (zero_le_one.trans hChi)).trans
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (tierRefHeight_nonneg k z l j))) _
        · exact le_mul_of_one_le_left (pow_nonneg (norm_nonneg t) _) (one_le_pow₀ hC1)
    have hprod_rhs : (∏ j : Fin s, C ^ tierDegree k l j *
          (if j.1 ≤ r.1 then tierRefHeight k z l j ^ tierDegree k l j
            else ‖t‖ ^ tierDegree k l j)) =
        C ^ K * ((∏ j ∈ Finset.univ.filter (fun j : Fin s ↦ j.1 ≤ r.1),
            tierRefHeight k z l j ^ tierDegree k l j) *
          ‖t‖ ^ (∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ r.1 < j.1), tierDegree k l j)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        sum_tierDegree_eq_last hk.monotone hk0 hreg.sum_l]
      congr 1
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin s ↦ j.1 ≤ r.1)]
      congr 1
      · exact Finset.prod_congr rfl fun j hj ↦
          ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hj).2 h
      · rw [← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr (by ext j; simp [not_le]) fun j hj ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (Finset.mem_filter.mp hj).2)
    have h1 := mul_le_mul_of_nonneg_left (hprod_le.trans_eq hprod_rhs)
      (div_nonneg (factErrConst_pos L K).le hMsep_pos.le)
    have hnn_rhs : 0 ≤ (∏ j ∈ Finset.univ.filter (fun j : Fin s ↦ j.1 ≤ r.1),
        tierRefHeight k z l j ^ tierDegree k l j) *
        ‖t‖ ^ (∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ r.1 < j.1), tierDegree k l j) :=
      mul_nonneg (Finset.prod_nonneg fun j _ ↦ pow_nonneg (tierRefHeight_nonneg k z l j) _)
        (pow_nonneg (norm_nonneg t) _)
    have h2 := mul_le_mul_of_nonneg_right hcoef_le hnn_rhs
    linarith
  · intro t ht_lo
    obtain ⟨q, _, _, herr⟩ :=
      norm_eval_roughFactorError_le_master hk hk0 hc0 hcL hz hanti hreg hsep2 t
    have hprod_le : (∏ j : Fin s, if j.1 < q.1 then tierRefHeight k z l j ^ tierDegree k l j
          else ‖t‖ ^ tierDegree k l j) ≤ C ^ K * ‖t‖ ^ K := by
      refine (Finset.prod_le_prod₀ (fun j _ ↦ by
        split_ifs
        · exact pow_nonneg (tierRefHeight_nonneg k z l j) _
        · exact pow_nonneg (norm_nonneg _) _) fun j _ ↦ ?_).trans_eq (by
          rw [Finset.prod_pow_eq_pow_sum, sum_tierDegree_eq_last hk.monotone hk0 hreg.sum_l,
            mul_pow])
      split_ifs
      · exact pow_le_pow_left₀ (tierRefHeight_nonneg k z l j)
          ((hanti_h (show (⟨0, hreg.s_pos⟩ : Fin s) ≤ j from Nat.zero_le _)).trans
            ((ht_lo hreg.s_pos).trans
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))) _
      · exact pow_le_pow_left₀ (norm_nonneg t) (le_mul_of_one_le_left (norm_nonneg t) hC1) _
    have h1 := mul_le_mul_of_nonneg_left hprod_le
      (div_nonneg (factErrConst_pos L K).le hMsep_pos.le)
    have h2 := mul_le_mul_of_nonneg_right hcoef_le (pow_nonneg (norm_nonneg t) K)
    linarith

end FactorizationError

section RoughFactorClustering

/-- Number of roots of a complex polynomial (counted with multiplicity) lying in `S : Set ℂ`. -/
noncomputable def rootCountIn (p : ℂ[X]) (S : Set ℂ) : ℕ :=
  (@Multiset.filter ℂ (· ∈ S) (Classical.decPred _) p.roots).card

theorem rootCountIn_def (p : ℂ[X]) (S : Set ℂ) :
    rootCountIn p S = (@Multiset.filter ℂ (· ∈ S) (Classical.decPred _) p.roots).card := by rfl

theorem rootCountIn_eq (p : ℂ[X]) (S : Set ℂ) [DecidablePred (· ∈ S)] :
    rootCountIn p S = (p.roots.filter (· ∈ S)).card := by
  rw [rootCountIn_def]; congr 1; apply congrFun (congrArg _ (Subsingleton.elim _ _))

theorem rootCountIn_mono (p : ℂ[X]) {S T : Set ℂ} (hST : S ⊆ T) :
    rootCountIn p S ≤ rootCountIn p T := by
  classical
  rw [rootCountIn_eq, rootCountIn_eq]
  refine Multiset.card_le_card (Multiset.le_iff_count.mpr fun w ↦ ?_)
  rw [Multiset.count_filter, Multiset.count_filter]
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (hST h1) h2
  · exact Nat.zero_le _
  · exact le_rfl

/-- Local root clustering bound for each rough factor `roughFactor k c l r`. -/
theorem roughFactor_ball_card_le {L : ℕ} (hL : 1 ≤ L) {k : Fin (L + 1) → ℕ}
    (hk : StrictMono k) (hk0 : k 0 = 0) {M_in : ℝ} (hMin : 1 ≤ M_in) :
    ∃ ε_tilde > 0,
      ∀ {c : Fin (L + 1) → ℂ}, c 0 ≠ 0 → c (Fin.last L) = 1 →
        ∀ {z : Fin (k (Fin.last L)) → ℂ}, IsRootEnumeration (sparsePoly k c) z →
          Antitone (fun i ↦ ‖z i‖) →
          ∀ {s : ℕ} {l : Fin s → ℕ} {M_sep : ℝ},
            IsTierRegime k z l M_in M_sep → 2 * (2 : ℝ) ^ k (Fin.last L) * M_in ≤ M_sep →
            ∀ (r : Fin s) (t : ℂ),
              rootCountIn (roughFactor k c l r)
                (Metric.ball t (ε_tilde * tierRefHeight k z l r)) ≤ l r := by
  classical
  let K := k (Fin.last L)
  have hK1 : 1 ≤ K := by
    have := hk (Fin.lt_def.mpr (by simp; omega) : (0 : Fin (L + 1)) < Fin.last L); omega
  let C_hi := factorRootUpperConst K; let c_lo := factorRootLowerConst K M_in
  let M_tilde := C_hi / c_lo
  have hMtilde1 : 1 ≤ M_tilde := (one_le_div (factorRootLowerConst_pos K hMin)).mpr
    ((factorRootLowerConst_le_one K hMin).trans (one_le_factorRootUpperConst K))
  let εOf : ℕ → ℝ := fun D ↦
    if hD : 1 ≤ D then
      Classical.choose (Classical.choose_spec (singleTierStruc D hD hMtilde1)).2
    else 1
  have hne : (Finset.Icc 1 K).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK1⟩⟩
  let ε0 := (Finset.Icc 1 K).inf' hne εOf
  have hε0_pos : 0 < ε0 := (Finset.lt_inf'_iff hne).mpr fun D hD ↦ by
    have hD1 : 1 ≤ D := (Finset.mem_Icc.mp hD).1
    dsimp [εOf]; rw [dite_eq_left hD1]
    exact (Classical.choose_spec (Classical.choose_spec (singleTierStruc D hD1 hMtilde1)).2).1
  refine ⟨ε0 / 2, half_pos hε0_pos, fun {c} hc0 hcL {z} hz hanti {s} {l} {M_sep} hreg hsep r t ↦ ?_⟩
  have hsum : tierPrefix l r.succ ≤ L := hreg.sum_l ▸ tierPrefix_le_last l r.succ
  have hps := tierPrefix_succ l r
  obtain ⟨_, _, hcr⟩ := norm_tierPivot_bounds hk hk0 hc0 hcL hz hanti hreg hsep r
  have hdeg := natDegree_roughFactor hk hsum hcr
  have hmon := monic_roughFactor hk hsum hcr
  let D := tierDegree k l r
  have hD1 : 1 ≤ D := by
    have hlrp := hreg.l_pos r
    have hlt := cumGapDeg_strictMono hk (by omega : tierPrefix l r.castSucc ≤ L) hsum (by omega)
    dsimp [D]; rw [tierDegree_def]; omega
  have hDK : D ≤ K := by
    dsimp [D, K]; rw [tierDegree_def]; exact (Nat.sub_le _ _).trans (cumGapDeg_le_last k _)
  obtain ⟨w0, hw0, _⟩ := exists_sorted_isRootEnumeration (roughFactor k c l r)
  let e : Fin D ≃ Fin (roughFactor k c l r).natDegree := (Fin.castOrderIso hdeg.symm).toEquiv
  let w : Fin D → ℂ := w0 ∘ e
  have hw : IsRootEnumeration (roughFactor k c l r) w :=
    (Polynomial.isRootEnumeration_comp_equiv_iff e).mpr hw0
  have hroots_eq : (roughFactor k c l r).roots = Finset.univ.val.map w := by
    simpa [Algebra.algebraMap_self] using Polynomial.isRootEnumeration_iff.mp hw
  have hh_pos : 0 < tierRefHeight k z l r := by
    rw [tierRefHeight_def]
    exact refHeight_pos hk hk0 hc0 hz (Nat.succ_pos _) (by have := hreg.l_pos r; omega)
  have hC_pos : 0 < C_hi := lt_of_lt_of_le zero_lt_one (one_le_factorRootUpperConst K)
  let h' := C_hi * tierRefHeight k z l r
  have hh'_pos : 0 < h' := mul_pos hC_pos hh_pos
  have hw_bd : ∀ i : Fin D, h' ≤ M_tilde * ‖w i‖ ∧ ‖w i‖ ≤ h' := fun i ↦ by
    have hmem : w i ∈ (roughFactor k c l r).roots := by
      rw [hroots_eq]; exact Multiset.mem_map.mpr ⟨i, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
    obtain ⟨hlo, hhi⟩ := factorRootSize_bounds hk hk0 hc0 hcL hz hanti hreg hsep r hmem
    refine ⟨?_, hhi⟩
    dsimp [h', M_tilde]; rw [div_mul_eq_mul_div, le_div_iff₀ (factorRootLowerConst_pos K hMin)]
    have := mul_le_mul_of_nonneg_left hlo hC_pos.le; linarith
  have h0 : 0 ∈ tierCriticalIndexSet k l r := zero_mem_tierCriticalIndexSet k l r
  have hD_mem : D ∈ tierCriticalIndexSet k l r := by
    dsimp [D]; rw [← tierCumGapDeg_last k l r]
    exact (mem_tierCriticalIndexSet_iff k l r _).mpr ⟨l r, le_rfl, rfl⟩
  have hle : ∀ d ∈ tierCriticalIndexSet k l r, d ≤ D := fun d hd ↦ by
    obtain ⟨m, hm, rfl⟩ := (mem_tierCriticalIndexSet_iff k l r d).mp hd
    dsimp [D]; rw [← tierCumGapDeg_last k l r, tierCumGapDeg_def, tierCumGapDeg_def]
    exact Nat.sub_le_sub_right (cumGapDeg_monotone hk.monotone (by omega)) _
  have hcard_crit : (tierCriticalIndexSet k l r).card = l r + 1 := by
    rw [tierCriticalIndexSet_def, Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab; rw [Finset.coe_range, Set.mem_Iio] at ha hb
    have := cumGapDeg_monotone hk.monotone (Nat.le_add_right (tierPrefix l r.castSucc) a)
    have := cumGapDeg_monotone hk.monotone (Nat.le_add_right (tierPrefix l r.castSucc) b)
    rw [tierCumGapDeg_def, tierCumGapDeg_def] at hab
    have := (cumGapDeg_strictMono hk).injOn (by omega : tierPrefix l r.castSucc + a ≤ L)
      (by omega : tierPrefix l r.castSucc + b ≤ L) (by omega)
    omega
  have hzero : ∀ j ≤ D, j ∉ tierCriticalIndexSet k l r →
      esymmNeg (Finset.univ.val.map w) j = 0 := fun j hj hnot ↦ by
    have htop_ne : c (tierCoeffIdx l r (Fin.last (l r)).1) / c (tierCoeffIdx l r (l r)) ≠ 0 := by
      rw [Fin.val_last, div_self hcr]; exact one_ne_zero
    have hw_sp : IsRootEnumeration (sparsePoly (fun i : Fin (l r + 1) ↦ tierDistExp k l r i.1)
        (fun i ↦ c (tierCoeffIdx l r i.1) / c (tierCoeffIdx l r (l r))))
        (w ∘ (Fin.castOrderIso (tierDistExp_last k l r)).toEquiv) := by
      rw [← roughFactor_eq_sparsePoly]
      exact (Polynomial.isRootEnumeration_comp_equiv_iff _).mpr hw
    have hes := esymmNeg_sparsePoly_eq_zero (tierDistExp_strictMono_fin hk hsum) htop_ne hw_sp
      (by simpa [tierDistExp_last] using hj) fun idx hidx ↦ hnot <| by
        rw [Fin.val_last, tierDistExp_last] at hidx
        have hcum_le : tierCumGapDeg k l r (l r - idx.1) ≤ D := by
          dsimp [D]; rw [← tierCumGapDeg_last k l r, tierCumGapDeg_def, tierCumGapDeg_def]
          exact Nat.sub_le_sub_right (cumGapDeg_monotone hk.monotone (by omega)) _
        have heq_j : j = tierCumGapDeg k l r (l r - idx.1) := by
          rw [hidx, tierDistExp_def]; omega
        rw [heq_j]; exact (mem_tierCriticalIndexSet_iff k l r _).mpr ⟨l r -
          idx.1, Nat.sub_le _ _, rfl⟩
    have hmap_eq : Finset.univ.val.map (w ∘ (Fin.castOrderIso (tierDistExp_last k l r)).toEquiv) =
        Finset.univ.val.map w := by
      have h1 : (Finset.univ : Finset (Fin (tierDistExp k l r (Fin.last (l r)).1))).val.map
          (Fin.castOrderIso (tierDistExp_last k l r)).toEquiv = Finset.univ.val := by
        rw [← Finset.image_val_of_injOn (fun a _ b _ h ↦ (Fin.castOrderIso _).toEquiv.injective h),
          Finset.image_univ_of_surjective (Fin.castOrderIso _).toEquiv.surjective]
      rw [← Multiset.map_map, h1]
    rwa [hmap_eq] at hes
  let S := Finset.univ.filter fun i : Fin D ↦ dist (w i) t < (ε0 / 2) * tierRefHeight k z l r
  rw [rootCountIn_eq]
  have hcard_S : ((roughFactor k c l r).roots.filter
      (· ∈ Metric.ball t ((ε0 / 2) * tierRefHeight k z l r))).card = S.card := by
    rw [hroots_eq, Multiset.filter_map, Multiset.card_map]; rfl
  rw [hcard_S]
  rcases S.eq_empty_or_nonempty with hemp | ⟨i₀, hi₀⟩
  · rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  · have hε_le : ε0 ≤
    Classical.choose (Classical.choose_spec (singleTierStruc D hD1 hMtilde1)).2 := by
      have h1 := Finset.inf'_le εOf (Finset.mem_Icc.mpr ⟨hD1, hDK⟩)
      dsimp [ε0, εOf] at h1 ⊢; rwa [dite_eq_left hD1] at h1
    have hspec :=
      (Classical.choose_spec (Classical.choose_spec (singleTierStruc D hD1 hMtilde1)).2).2
      w h' hh'_pos hw_bd (tierCriticalIndexSet k l r) h0 hD_mem hle
      (fun j hj hnot ↦ by
        rw [hzero j hj hnot, norm_zero]
        have := (Classical.choose_spec (singleTierStruc D hD1 hMtilde1)).1; positivity) i₀
    rw [hcard_crit, Nat.add_sub_cancel] at hspec
    refine (Finset.card_le_card fun i hi ↦ ?_).trans hspec
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    have hd1 := (Finset.mem_filter.mp hi).2; have hd2 := (Finset.mem_filter.mp hi₀).2
    have htri : dist (w i) (w i₀) < ε0 * tierRefHeight k z l r := by
      have := dist_triangle (w i) t (w i₀); rw [dist_comm t (w i₀)] at this; linarith
    have h1 : ε0 * tierRefHeight k z l r ≤
        Classical.choose (Classical.choose_spec (singleTierStruc D hD1 hMtilde1)).2 * h' := by
      have hC1 : 1 ≤ C_hi := one_le_factorRootUpperConst K
      calc ε0 * tierRefHeight k z l r
          ≤ Classical.choose (Classical.choose_spec (singleTierStruc D hD1 hMtilde1)).2 *
              tierRefHeight k z l r := mul_le_mul_of_nonneg_right hε_le hh_pos.le
        _ ≤ Classical.choose (Classical.choose_spec (singleTierStruc D hD1 hMtilde1)).2 *
              (C_hi * tierRefHeight k z l r) := by
            have := (Classical.choose_spec (Classical.choose_spec
              (singleTierStruc D hD1 hMtilde1)).2).1
            exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hh_pos.le hC1) this.le
    exact htri.trans_le h1

end RoughFactorClustering

end Papers.arxiv_2204_05046
