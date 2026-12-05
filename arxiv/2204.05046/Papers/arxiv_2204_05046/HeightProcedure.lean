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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2204_05046.SingleTierClustering
public import Papers.arxiv_2204_05046.TierStratification
public import Papers.arxiv_2204_05046.SparsePolyDefs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Nat

/-!
# Root Tier Height Estimation Procedure

Formalizes Part II, Section 7 (, `main.tex` L601--660) and the within-tier
coefficient quotient bound (, `main.tex` L793) of
`arXiv:2204.05046`:
1. Tier symmetric-function comparability, intermediate-degree
   upper bounds, higher-tier product lower bounds, and
   within-tier coefficient quotient bounds.
2. Greedy height estimation algorithm (`heightIdx`, `heightEst`) and strict antitonicity /
   telescoping identities.
3. Alignment of the greedy procedure with any sufficiently separated tier regime
   (`heightEstProcedure`, `heightEstProcedure_of_growth`, `heightEstProcedure_exists`,
   , ).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2204_05046

open Finset Polynomial

section TierSymmetricBounds

private lemma prod_fin_split {α : Type*} [CommMonoid α] {D0 D1 : ℕ} (h : D0 ≤ D1) (f : ℕ → α) :
    (∏ q : Fin D1, f q.1) = (∏ q : Fin D0, f q.1) * (∏ q : Fin (D1 - D0), f (D0 + q.1)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h; rw [Fin.prod_univ_add, Nat.add_sub_cancel_left]; rfl

private lemma prod_fin_split_one {α : Type*} [CommMonoid α] {D : ℕ} (hD : 1 ≤ D) (f : ℕ → α) :
    (∏ q : Fin D, f q.1) = (∏ q : Fin (D - 1), f q.1) * f (D - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hD; rw [Fin.prod_univ_add, Fin.prod_univ_one]; simp

private lemma prod_ite_pow_one {ι : Type*} (s : Finset ι) (P : ι → Prop) [DecidablePred P]
    (h : ℝ) (f : ι → ℕ) :
    (∏ t ∈ s, if P t then h ^ f t else 1) = h ^ (∑ t ∈ s, if P t then f t else 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]; split_ifs <;> simp [pow_add]

private lemma prod_ite_lt_succ {n : ℕ} (f : Fin n → ℝ) (b : Fin n) :
    (∏ i : Fin n, if i.1 < b.succ.1 then f i else 1) =
      (∏ i : Fin n, if i.1 < b.castSucc.1 then f i else 1) * f b := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ b),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ b),
    ite_eq_left_iff.mpr (by simp), ite_eq_right_iff.mpr (by simp), one_mul, mul_comm]
  refine congrArg (· * _) (Finset.prod_congr rfl fun i hi ↦ ?_)
  have := Fin.val_ne_of_ne (Finset.mem_erase.mp hi).1
  simp only [show i.1 < b.succ.1 ↔ i.1 < b.castSucc.1 by simp [Fin.val_succ]; omega]

private lemma prod_ite_lt_split {n : ℕ} (f : Fin n → ℝ) {a b : ℕ} (hab : a ≤ b) :
    (∏ i : Fin n, if i.1 < b then f i else 1) =
      (∏ i : Fin n, if i.1 < a then f i else 1) *
      (∏ i : Fin n, if a ≤ i.1 ∧ i.1 < b then f i else 1) := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> first | omega | ring

private lemma sum_ite_sub_range {n : ℕ} (g : Fin (n + 1) → ℕ) (hg : Monotone g)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) :
    (∑ i : Fin n, if a ≤ i.1 ∧ i.1 < b then g i.succ - g i.castSucc else 0) =
      g ⟨b, Nat.lt_succ_of_le hb⟩ - g ⟨a, Nat.lt_succ_of_le (hab.trans hb)⟩ := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; simp
  | succ m ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rw [Nat.sub_self]; exact Finset.sum_eq_zero fun i _ ↦ by split_ifs <;> [omega; rfl]
    · let q : Fin n := ⟨m, hb⟩
      have hsp : (∑ i : Fin n, if a ≤ i.1 ∧ i.1 < m + 1 then g i.succ - g i.castSucc else 0) =
          (∑ i : Fin n, if a ≤ i.1 ∧ i.1 < m then g i.succ - g i.castSucc else 0) +
            (g q.succ - g q.castSucc) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ q),
          ite_eq_left_iff.mpr (fun h ↦ by dsimp [q] at h; omega),
          ite_eq_right_iff.mpr (fun h ↦ by dsimp [q] at h; omega), zero_add, add_comm]
        refine congrArg (· + _) (Finset.sum_congr rfl fun i hi ↦ ?_)
        have hne : i.1 ≠ m := by simpa [q] using Fin.val_ne_of_ne (Finset.mem_erase.mp hi).1
        simp only [show i.1 < m + 1 ↔ i.1 < m by omega]
      have h1 : g ⟨a, Nat.lt_succ_of_le (hab.trans hb)⟩ ≤ g q.castSucc :=
        hg (Fin.le_def.mpr (by dsimp [q]; omega))
      have h2 : g q.castSucc ≤ g q.succ := hg (Fin.castSucc_le_succ q)
      have hih := ih (by omega) (by omega)
      rw [show (⟨m, Nat.lt_succ_of_le (by omega)⟩ : Fin (n + 1)) = q.castSucc from Fin.ext rfl,
        show (⟨a, Nat.lt_succ_of_le (by omega)⟩ : Fin (n + 1)) =
          ⟨a, Nat.lt_succ_of_le (hab.trans hb)⟩ from Fin.ext rfl] at hih
      rw [hsp, hih, add_comm, Nat.sub_add_sub_cancel h2 h1]; rfl

section TierHeightProdOps
variable {L s : ℕ} (k : Fin (L + 1) → ℕ) (z : Fin (k (Fin.last L)) → ℂ) (l : Fin s → ℕ)

/-- Product of reference-height powers `∏_{t < r} h(T_t)^{D(T_t)}` for tiers preceding `r`. -/
noncomputable def tierHeightProd (r : Fin (s + 1)) : ℝ :=
  ∏ t : Fin s, if t.1 < r.1 then tierRefHeight k z l t ^ tierDegree k l t else 1
theorem tierHeightProd_def (r : Fin (s + 1)) : tierHeightProd k z l r =
    ∏ t : Fin s, if t.1 < r.1 then tierRefHeight k z l t ^ tierDegree k l t else 1 := by rfl
@[simp] theorem tierHeightProd_zero : tierHeightProd k z l 0 = 1 := by simp [tierHeightProd_def]
theorem tierHeightProd_succ (r : Fin s) : tierHeightProd k z l r.succ =
    tierHeightProd k z l r.castSucc * tierRefHeight k z l r ^ tierDegree k l r := by
  rw [tierHeightProd_def, tierHeightProd_def]; exact prod_ite_lt_succ _ r
theorem tierHeightProd_nonneg (r : Fin (s + 1)) : 0 ≤ tierHeightProd k z l r := by
  rw [tierHeightProd_def]
  exact Finset.prod_nonneg fun t _ ↦ by
    split_ifs <;> [exact pow_nonneg (tierRefHeight_nonneg k z l t) _; exact zero_le_one]
end TierHeightProdOps

theorem tierHeightProd_pos {L s : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k) (hk0 : k 0 = 0)
    {c : Fin (L + 1) → ℂ} (hc0 : c 0 ≠ 0) {z : Fin (k (Fin.last L)) → ℂ}
    (hz : IsRootEnumeration (sparsePoly k c) z) {l : Fin s → ℕ} {M_in M_sep : ℝ}
    (hreg : IsTierRegime k z l M_in M_sep) (r : Fin (s + 1)) : 0 < tierHeightProd k z l r := by
  rw [tierHeightProd_def]
  refine Finset.prod_pos fun t _ ↦ ?_
  split_ifs
  · have hr_sum : tierPrefix l t.succ ≤ L := hreg.sum_l ▸ tierPrefix_le_last l t.succ
    have := hreg.l_pos t; rw [tierPrefix_succ] at hr_sum
    have hpos : 0 < tierRefHeight k z l t := by
      rw [tierRefHeight_def]; exact refHeight_pos hk hk0 hc0 hz (Nat.succ_pos _) (by omega)
    exact pow_pos hpos _
  · exact zero_lt_one

private lemma norm_prefix_prod_bounds {L s : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    {z : Fin (k (Fin.last L)) → ℂ} {l : Fin s → ℕ} {M_in M_sep : ℝ}
    (hreg : IsTierRegime k z l M_in M_sep) (r : Fin (s + 1))
    (hDr : cumGapDeg k (tierPrefix l r) ≤ k (Fin.last L)) :
    (1 / M_in) ^ cumGapDeg k (tierPrefix l r) * tierHeightProd k z l r ≤
        (∏ q : Fin (cumGapDeg k (tierPrefix l r)), ‖z (Fin.castLE hDr q)‖) ∧
      (∏ q : Fin (cumGapDeg k (tierPrefix l r)), ‖z (Fin.castLE hDr q)‖) ≤
        tierHeightProd k z l r := by
  have hMin_pos : 0 < M_in := zero_lt_one.trans_le hreg.one_le_in
  let zN : ℕ → ℝ := fun i ↦ if hi : i < k (Fin.last L) then ‖z ⟨i, hi⟩‖ else 0
  have hzN : ∀ D (hD : D ≤ k (Fin.last L)),
      (∏ q : Fin D, ‖z (Fin.castLE hD q)‖) = ∏ q : Fin D, zN q.1 := fun D hD ↦
    Finset.prod_congr rfl fun q _ ↦ by dsimp [zN]; rw [dite_eq_left (lt_of_lt_of_le q.isLt hD)]; rfl
  suffices hmain : ∀ q : Fin (s + 1), cumGapDeg k (tierPrefix l q) ≤ k (Fin.last L) →
      (1 / M_in) ^ cumGapDeg k (tierPrefix l q) * tierHeightProd k z l q ≤
          (∏ i : Fin (cumGapDeg k (tierPrefix l q)), zN i.1) ∧
        (∏ i : Fin (cumGapDeg k (tierPrefix l q)), zN i.1) ≤ tierHeightProd k z l q by
    simpa [← hzN _ hDr] using hmain r hDr
  intro q hDq
  induction q using Fin.induction with
  | zero => simp [tierPrefix_zero, cumGapDeg_zero, tierHeightProd_zero]
  | succ r ih =>
    let D0 := cumGapDeg k (tierPrefix l r.castSucc); let D1 := cumGapDeg k (tierPrefix l r.succ)
    have hD0_le : D0 ≤ D1 :=
      cumGapDeg_monotone hk.monotone (tierPrefix_monotone l (Fin.castSucc_le_succ r))
    obtain ⟨ih_lo, ih_hi⟩ := ih (hD0_le.trans hDq)
    have hmem : ∀ q : Fin (D1 - D0),
        (⟨D0 + q.1, by omega⟩ : Fin (k (Fin.last L))) ∈ tierRootIdxSet k l r := fun q ↦
      (mem_tierRootIdxSet_iff k l r _).mpr ⟨by dsimp; omega, by dsimp; omega⟩
    have hzT : ∀ q : Fin (D1 - D0), zN (D0 + q.1) = ‖z ⟨D0 + q.1, by omega⟩‖ := fun q ↦ by
      dsimp [zN]; rw [dite_eq_left (by omega)]
    have hlo_t : (1 / M_in) ^ (D1 - D0) * tierRefHeight k z l r ^ (D1 - D0) ≤
        ∏ q : Fin (D1 - D0), zN (D0 + q.1) := by
      rw [← mul_pow, show (1 / M_in * tierRefHeight k z l r) ^ (D1 - D0) =
        ∏ _q : Fin (D1 - D0), (1 / M_in * tierRefHeight k z l r) by simp]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity [tierRefHeight_nonneg k z l r])
        fun q _ ↦ ?_
      rw [hzT q, one_div_mul_eq_div, div_le_iff₀ hMin_pos, mul_comm]
      exact (hreg.within_tier r _ (hmem q)).1
    have hhi_t : (∏ q : Fin (D1 - D0), zN (D0 + q.1)) ≤ tierRefHeight k z l r ^ (D1 - D0) := by
      rw [show tierRefHeight k z l r ^ (D1 - D0) = ∏ _q : Fin (D1 - D0), tierRefHeight k z l r by
        simp]
      exact Finset.prod_le_prod₀ (fun q _ ↦ by rw [hzT q]; exact norm_nonneg _)
        fun q _ ↦ by rw [hzT q]; exact (hreg.within_tier r _ (hmem q)).2
    have hnn_d0 : 0 ≤ ∏ i : Fin D0, zN i.1 :=
      Finset.prod_nonneg fun i _ ↦ by dsimp [zN]; split_ifs <;> positivity
    refine ⟨?_, ?_⟩
    · change (1 / M_in) ^ D1 * tierHeightProd k z l r.succ ≤ ∏ q : Fin D1, zN q.1
      rw [prod_fin_split hD0_le zN, tierHeightProd_succ, tierDegree_def,
        show (1 / M_in) ^ D1 = (1 / M_in) ^ D0 * (1 / M_in) ^ (D1 - D0) by
          rw [← pow_add, Nat.add_sub_cancel' hD0_le]]
      exact (mul_le_mul ih_lo hlo_t (by positivity [tierRefHeight_nonneg k z l r]) hnn_d0).trans_eq'
        (by ring)
    · rw [prod_fin_split hD0_le zN, tierHeightProd_succ, tierDegree_def]
      exact mul_le_mul ih_hi hhi_t
        (Finset.prod_nonneg fun q _ ↦ by rw [hzT q]; exact norm_nonneg _)
        (tierHeightProd_nonneg k z l r.castSucc)

/-- Upper bound in :
`‖S_{D(L(r))}(R)‖ ≤ 2^{k_L} * ∏_{t < r} h(T_t)^{D(T_t)}`. -/
theorem norm_esymmNeg_tierPrefix_le {L s : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    {z : Fin (k (Fin.last L)) → ℂ} (hanti : Antitone fun i ↦ ‖z i‖)
    {l : Fin s → ℕ} {M_in M_sep : ℝ} (hreg : IsTierRegime k z l M_in M_sep) (r : Fin (s + 1)) :
    ‖esymmNeg (Finset.univ.val.map z) (cumGapDeg k (tierPrefix l r))‖ ≤
      (2 : ℝ) ^ k (Fin.last L) * tierHeightProd k z l r := by
  have hDr := cumGapDeg_le_last k (tierPrefix l r)
  have hch : ((k (Fin.last L)).choose (cumGapDeg k (tierPrefix l r)) : ℝ) ≤
      (2 : ℝ) ^ k (Fin.last L) := by exact_mod_cast Nat.choose_le_two_pow (k (Fin.last L)) _
  exact (norm_esymmNeg_le_of_antitone hanti hDr).trans (mul_le_mul hch
    (norm_prefix_prod_bounds hk hreg r hDr).2 (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    (by positivity))

/-- Intermediate-degree upper bound (, `main.tex:626`). -/
theorem norm_esymmNeg_cumGapDeg_le_of_tier {L s : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    {z : Fin (k (Fin.last L)) → ℂ} (hanti : Antitone fun i ↦ ‖z i‖)
    {l : Fin s → ℕ} {M_in M_sep : ℝ} (hreg : IsTierRegime k z l M_in M_sep)
    (r : Fin s) {j : ℕ} (hj_lo : tierPrefix l r.castSucc ≤ j) (_hj_hi : j ≤ tierPrefix l r.succ) :
    ‖esymmNeg (Finset.univ.val.map z) (cumGapDeg k j)‖ ≤
      (2 : ℝ) ^ k (Fin.last L) * tierHeightProd k z l r.castSucc *
        tierRefHeight k z l r ^ (cumGapDeg k j - cumGapDeg k (tierPrefix l r.castSucc)) := by
  let D0 := cumGapDeg k (tierPrefix l r.castSucc); let Dj := cumGapDeg k j
  have hD0_le : D0 ≤ Dj := cumGapDeg_monotone hk.monotone hj_lo
  have hDj_le : Dj ≤ k (Fin.last L) := cumGapDeg_le_last k j
  have hr_pos : tierPrefix l r.castSucc + 1 ≤ L := by
    have := hreg.l_pos r; have hr := hreg.sum_l ▸ tierPrefix_le_last l r.succ
    rw [tierPrefix_succ] at hr; omega
  let zN : ℕ → ℝ := fun i ↦ if hi : i < k (Fin.last L) then ‖z ⟨i, hi⟩‖ else 0
  have hzN : ∀ D (hD : D ≤ k (Fin.last L)),
      (∏ q : Fin D, ‖z (Fin.castLE hD q)‖) = ∏ q : Fin D, zN q.1 := fun D hD ↦
    Finset.prod_congr rfl fun q _ ↦ by dsimp [zN]; rw [dite_eq_left (lt_of_lt_of_le q.isLt hD)]; rfl
  have hzT : ∀ q : Fin (Dj - D0), zN (D0 + q.1) = ‖z ⟨D0 + q.1, by omega⟩‖ := fun q ↦ by
    dsimp [zN]; rw [dite_eq_left (by omega)]
  have htail : (∏ q : Fin (Dj - D0), zN (D0 + q.1)) ≤ tierRefHeight k z l r ^ (Dj - D0) := by
    rw [show tierRefHeight k z l r ^ (Dj - D0) = ∏ _q : Fin (Dj - D0), tierRefHeight k z l r by
      simp]
    exact Finset.prod_le_prod₀ (fun q _ ↦ by rw [hzT q]; exact norm_nonneg _) fun q _ ↦ by
      rw [hzT q, tierRefHeight_def]
      exact norm_root_le_refHeight_of_ge hk hanti (Nat.succ_pos _) hr_pos (by dsimp [D0]; omega)
  have hprod_le : (∏ q : Fin Dj, ‖z (Fin.castLE hDj_le q)‖) ≤
      tierHeightProd k z l r.castSucc * tierRefHeight k z l r ^ (Dj - D0) := by
    rw [hzN Dj hDj_le, prod_fin_split hD0_le zN, ← hzN D0 (hD0_le.trans hDj_le)]
    exact mul_le_mul (norm_prefix_prod_bounds hk hreg r.castSucc (hD0_le.trans hDj_le)).2 htail
      (Finset.prod_nonneg fun q _ ↦ by rw [hzT q]; exact norm_nonneg _)
      (tierHeightProd_nonneg k z l r.castSucc)
  have hch : ((k (Fin.last L)).choose Dj : ℝ) ≤ (2 : ℝ) ^ k (Fin.last L) := by
    exact_mod_cast Nat.choose_le_two_pow (k (Fin.last L)) Dj
  exact (norm_esymmNeg_le_of_antitone hanti hDj_le).trans
    ((mul_le_mul hch hprod_le (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      (by positivity)).trans_eq (by ring))

/-- Tail-tier upper bound for `tierPrefix l r.succ < j ≤ L`. -/
theorem norm_esymmNeg_cumGapDeg_le_of_gt_tierPrefix {L s : ℕ} {k : Fin (L + 1) → ℕ}
    (hk : StrictMono k) {z : Fin (k (Fin.last L)) → ℂ} (hanti : Antitone fun i ↦ ‖z i‖)
    {l : Fin s → ℕ} {M_in M_sep : ℝ} (hreg : IsTierRegime k z l M_in M_sep)
    (r : Fin s) {j : ℕ} (hj_gt : tierPrefix l r.succ < j) (hj_le : j ≤ L) :
    ‖esymmNeg (Finset.univ.val.map z) (cumGapDeg k j)‖ ≤
      ((2 : ℝ) ^ k (Fin.last L) / M_sep) * tierHeightProd k z l r.castSucc *
        tierRefHeight k z l r ^ (cumGapDeg k j - cumGapDeg k (tierPrefix l r.castSucc)) := by
  let S_hi := (Finset.univ : Finset (Fin s)).filter fun t ↦ tierPrefix l t.castSucc < j
  have hS_ne : S_hi.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (tierPrefix_monotone l (Fin.castSucc_le_succ r)).trans_lt hj_gt⟩⟩
  let r' : Fin s := S_hi.max' hS_ne
  have hr'_lt : tierPrefix l r'.castSucc < j := (Finset.mem_filter.mp (S_hi.max'_mem hS_ne)).2
  have hj_le_r' : j ≤ tierPrefix l r'.succ := by
    by_cases hr'_last : r'.1 + 1 = s
    · rw [show r'.succ = Fin.last s from Fin.ext (by simp [hr'_last]), tierPrefix_last, hreg.sum_l]
      exact hj_le
    · by_contra hnot; let r'' : Fin s := ⟨r'.1 + 1, by omega⟩
      have hle'' : r''.1 ≤ r'.1 := S_hi.le_max' r'' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [r'', show r''.castSucc = r'.succ from Fin.ext rfl] using not_le.mp hnot⟩)
      dsimp [r''] at hle''; omega
  have hrr' : r < r' := by
    by_contra hnot
    have := tierPrefix_monotone l (Fin.succ_le_succ_iff.mpr (Nat.le_of_not_lt hnot)); omega
  have hsep_pos : 0 < M_sep := zero_lt_one.trans_le hreg.one_le_sep
  have hr'_bd : tierRefHeight k z l r' ≤ tierRefHeight k z l r / M_sep := by
    rw [le_div_iff₀ hsep_pos, mul_comm]; exact mul_tierRefHeight_le_of_lt hreg hrr'
  have hr'_le := hr'_bd.trans (div_le_self (tierRefHeight_nonneg k z l r) hreg.one_le_sep)
  have hD_lt := cumGapDeg_strictMono hk (hreg.sum_l ▸ tierPrefix_le_last l r'.castSucc) hj_le hr'_lt
  have hpow_r' : tierRefHeight k z l r' ^ (cumGapDeg k j - cumGapDeg k (tierPrefix l r'.castSucc)) ≤
      (1 / M_sep) *
        tierRefHeight k z l r ^ (cumGapDeg k j - cumGapDeg k (tierPrefix l r'.castSucc)) := by
    rw [show cumGapDeg k j - cumGapDeg k (tierPrefix l r'.castSucc) =
      1 + (cumGapDeg k j - cumGapDeg k (tierPrefix l r'.castSucc) - 1) by omega,
      pow_add, pow_one, pow_add, pow_one]
    exact (mul_le_mul hr'_bd (pow_le_pow_left₀ (tierRefHeight_nonneg k z l r') hr'_le _)
      (pow_nonneg (tierRefHeight_nonneg k z l r') _)
      (div_nonneg (tierRefHeight_nonneg k z l r) hsep_pos.le)).trans_eq (by ring)
  have hprod_r' : tierHeightProd k z l r'.castSucc ≤
      tierHeightProd k z l r.castSucc * tierRefHeight k z l r ^
        (cumGapDeg k (tierPrefix l r'.castSucc) - cumGapDeg k (tierPrefix l r.castSucc)) := by
    rw [tierHeightProd_def, tierHeightProd_def,
      prod_ite_lt_split (fun t ↦ tierRefHeight k z l t ^ tierDegree k l t)
        (a := r.castSucc.1) (b := r'.castSucc.1) (by simpa using hrr'.le)]
    refine mul_le_mul_of_nonneg_left ?_ (tierHeightProd_nonneg k z l r.castSucc)
    simp only [Fin.val_castSucc]
    have hexp := sum_ite_sub_range (fun x ↦ cumGapDeg k (tierPrefix l x))
      ((cumGapDeg_monotone hk.monotone).comp (tierPrefix_monotone l))
      (Fin.lt_def.mp hrr').le r'.isLt.le
    rw [show (⟨r'.1, Nat.lt_succ_of_le r'.isLt.le⟩ : Fin (s + 1)) = r'.castSucc from Fin.ext rfl,
      show (⟨r.1, Nat.lt_succ_of_le ((Fin.lt_def.mp hrr').le.trans r'.isLt.le)⟩ : Fin (s + 1)) =
        r.castSucc from Fin.ext rfl] at hexp
    simp_rw [← tierDegree_def] at hexp
    rw [← hexp, ← prod_ite_pow_one Finset.univ (fun t : Fin s ↦ r.1 ≤ t.1 ∧ t.1 < r'.1)]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by
      split_ifs <;> [exact pow_nonneg (tierRefHeight_nonneg k z l _) _; exact zero_le_one])
      fun t _ ↦ ?_
    split_ifs with ht
    · have htr : tierRefHeight k z l t ≤ tierRefHeight k z l r := by
        rcases eq_or_lt_of_le ht.1 with hrt | hrt
        · rw [show t = r from Fin.ext hrt.symm]
        · exact (mul_tierRefHeight_le_of_lt hreg hrt).trans'
            (le_mul_of_one_le_left (tierRefHeight_nonneg k z l t) hreg.one_le_sep)
      exact pow_le_pow_left₀ (tierRefHeight_nonneg k z l t) htr _
    · exact le_rfl
  have hD1 := cumGapDeg_monotone hk.monotone
    (tierPrefix_monotone l (Fin.castSucc_le_castSucc_iff.mpr (Fin.lt_def.mp hrr').le))
  have hexp_add : (cumGapDeg k (tierPrefix l r'.castSucc) - cumGapDeg k (tierPrefix l r.castSucc)) +
      (cumGapDeg k j - cumGapDeg k (tierPrefix l r'.castSucc)) =
      cumGapDeg k j - cumGapDeg k (tierPrefix l r.castSucc) := by omega
  refine (norm_esymmNeg_cumGapDeg_le_of_tier hk hanti hreg r' hr'_lt.le hj_le_r').trans
    ((mul_le_mul (mul_le_mul_of_nonneg_left hprod_r' (by positivity)) hpow_r'
      (pow_nonneg (tierRefHeight_nonneg k z l r') _)
      (mul_nonneg (by positivity) (mul_nonneg (tierHeightProd_nonneg k z l r.castSucc)
        (pow_nonneg (tierRefHeight_nonneg k z l r) _)))).trans_eq ?_)
  rw [← hexp_add, pow_add]; ring

/-- Lower bound in  (`main.tex:624`). -/
theorem le_norm_esymmNeg_tierPrefix {L s : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    (hk0 : k 0 = 0) {z : Fin (k (Fin.last L)) → ℂ} (hanti : Antitone fun i ↦ ‖z i‖)
    {l : Fin s → ℕ} {M_in M_sep : ℝ} (hreg : IsTierRegime k z l M_in M_sep)
    (hsep : 2 * (2 : ℝ) ^ k (Fin.last L) * M_in ≤ M_sep) (r : Fin (s + 1)) :
    (1 / 2 : ℝ) * (1 / M_in) ^ k (Fin.last L) * tierHeightProd k z l r ≤
      ‖esymmNeg (Finset.univ.val.map z) (cumGapDeg k (tierPrefix l r))‖ := by
  have hMin_pos : 0 < M_in := zero_lt_one.trans_le hreg.one_le_in
  have hsep_pos : 0 < M_sep := zero_lt_one.trans_le hreg.one_le_sep
  have hDr : cumGapDeg k (tierPrefix l r) ≤ k (Fin.last L) := cumGapDeg_le_last k _
  have hprod_ge : (1 / M_in) ^ k (Fin.last L) * tierHeightProd k z l r ≤
      ∏ q : Fin (cumGapDeg k (tierPrefix l r)), ‖z (Fin.castLE hDr q)‖ :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by positivity)
      (div_le_one_of_le₀ hreg.one_le_in hMin_pos.le) hDr) (tierHeightProd_nonneg k z l r)).trans
      (norm_prefix_prod_bounds hk hreg r hDr).1
  rcases Nat.eq_zero_or_pos r.1 with hr0 | hr_pos
  · have hr0' : r = 0 := Fin.ext hr0; subst hr0'
    simp only [tierPrefix_zero, cumGapDeg_zero, esymmNeg_zero, norm_one, tierHeightProd_zero,
      mul_one]
    linarith [pow_le_one₀ (n := k (Fin.last L)) (by positivity)
      (div_le_one_of_le₀ hreg.one_le_in hMin_pos.le)]
  · by_cases hr_last : r.1 = s
    · have hr_last' : r = Fin.last s := Fin.ext hr_last; subst hr_last'
      have hDL : cumGapDeg k (tierPrefix l (Fin.last s)) = k (Fin.last L) := by
        rw [tierPrefix_last, hreg.sum_l, cumGapDeg_last hk0]
      have hcard : (Finset.univ.val.map z).card = cumGapDeg k (tierPrefix l (Fin.last s)) := by
        rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin, hDL]
      have hprod_eq : ‖esymmNeg (Finset.univ.val.map z) (cumGapDeg k (tierPrefix l (Fin.last s)))‖ =
          ∏ q : Fin (cumGapDeg k (tierPrefix l (Fin.last s))), ‖z (Fin.castLE hDr q)‖ := by
        conv_lhs => rw [← hcard, esymmNeg_card, Multiset.map_map]
        let e := (Fin.castOrderIso hDL).toEquiv
        have heq : (Finset.univ : Finset (Fin (k (Fin.last L)))) =
            (Finset.univ : Finset (Fin (cumGapDeg k (tierPrefix l (Fin.last s))))).image e := by
          ext i; simp only [Finset.mem_univ, Finset.mem_image, true_and, true_iff]
          exact ⟨e.symm i, e.apply_symm_apply i⟩
        have hmap : (Finset.univ : Finset (Fin (k (Fin.last L)))).val.map ((-·) ∘ z) =
            (Finset.univ : Finset (Fin (cumGapDeg k (tierPrefix l (Fin.last s))))).val.map
              (fun q ↦ -z (Fin.castLE hDr q)) := by
          conv_lhs => rw [heq, Finset.image_val_of_injOn (fun _ _ _ _ h ↦ e.injective h),
            Multiset.map_map]
          rfl
        rw [hmap, ← Finset.prod_eq_multiset_prod, norm_prod]; simp only [norm_neg]
      rw [hprod_eq]
      linarith [mul_nonneg (show 0 ≤ (1 / M_in) ^ k (Fin.last L) by positivity)
        (tierHeightProd_nonneg k z l (Fin.last s))]
    · have hr_lt : r.1 < s := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp r.isLt) hr_last
      have hDn : cumGapDeg k (tierPrefix l r) < k (Fin.last L) := cumGapDeg_lt_last hk (by
        rw [← hreg.sum_l, ← tierPrefix_last]
        exact tierPrefix_strictMono hreg.l_pos (Fin.lt_def.mpr hr_lt))
      let D := cumGapDeg k (tierPrefix l r)
      have hD_pos : 1 ≤ D := by
        have hlt := cumGapDeg_strictMono hk (Nat.zero_le L) (hreg.sum_l ▸ tierPrefix_le_last l r)
          ((tierPrefix_zero l) ▸ tierPrefix_strictMono hreg.l_pos (Fin.lt_def.mpr hr_pos))
        rw [cumGapDeg_zero] at hlt; exact hlt
      let r_prev : Fin s := ⟨r.1 - 1, by omega⟩; let r_next : Fin s := ⟨r.1, hr_lt⟩
      have hmem_prev : (⟨D - 1, by omega⟩ : Fin (k (Fin.last L))) ∈ tierRootIdxSet k l r_prev := by
        refine (mem_tierRootIdxSet_iff k l r_prev _).mpr ⟨?_, ?_⟩
        · have := cumGapDeg_strictMono hk (hreg.sum_l ▸ tierPrefix_le_last l r_prev.castSucc)
            (hreg.sum_l ▸ tierPrefix_le_last l r)
            (tierPrefix_strictMono hreg.l_pos (Fin.lt_def.mpr (by dsimp [r_prev]; omega)))
          dsimp; omega
        · rw [show r_prev.succ = r from Fin.ext (by simp [r_prev]; omega)]; dsimp [D]; omega
      have hmem_next : (⟨D, hDn⟩ : Fin (k (Fin.last L))) ∈ tierRootIdxSet k l r_next := by
        refine (mem_tierRootIdxSet_iff k l r_next _).mpr ⟨le_rfl, ?_⟩
        dsimp [D]; rw [show r = r_next.castSucc from Fin.ext rfl]
        exact cumGapDeg_strictMono hk (hreg.sum_l ▸ tierPrefix_le_last l r_next.castSucc)
          (hreg.sum_l ▸ tierPrefix_le_last l r_next.succ)
          (tierPrefix_strictMono hreg.l_pos (Fin.castSucc_lt_succ (i := r_next)))
      have hsep_z : ‖z ⟨D, hDn⟩‖ ≤ (M_in / M_sep) * ‖z ⟨D - 1, by omega⟩‖ := by
        have hraw := tier_root_norm_sep hreg (Fin.lt_def.mpr (by dsimp [r_prev, r_next]; omega))
          hmem_prev hmem_next
        rw [div_mul_eq_mul_div, le_div_iff₀ hsep_pos]; rw [div_mul_eq_mul_div, div_le_iff₀ hMin_pos]
          at hraw; linarith
      let P : ℝ := ∏ q : Fin D, ‖z (Fin.castLE hDr q)‖
      let zN : ℕ → ℝ := fun i ↦ if hi : i < k (Fin.last L) then ‖z ⟨i, hi⟩‖ else 0
      have hP_split : P =
          (∏ q : Fin (D - 1), ‖z (Fin.castLE (by omega) q)‖) * ‖z ⟨D - 1, by omega⟩‖ := by
        have h1 : P = ∏ q : Fin D, zN q.1 := Finset.prod_congr rfl fun q _ ↦ by
          dsimp [zN]; rw [dite_eq_left (lt_of_lt_of_le q.isLt hDr)]; rfl
        have h2 : (∏ q : Fin (D - 1), ‖z (Fin.castLE (by omega) q)‖) = ∏ q : Fin (D - 1), zN q.1 :=
          Finset.prod_congr rfl fun q _ ↦ by dsimp [zN]; rw [dite_eq_left (by omega)]; rfl
        rw [h1, h2, prod_fin_split_one hD_pos zN]; congr 1; dsimp [zN]; rw [dite_eq_left (by omega)]
      have hch : ((k (Fin.last L)).choose D : ℝ) - 1 ≤ (2 : ℝ) ^ k (Fin.last L) := by
        linarith [show ((k (Fin.last L)).choose D : ℝ) ≤ (2 : ℝ) ^ k (Fin.last L) by
          exact_mod_cast Nat.choose_le_two_pow (k (Fin.last L)) D]
      have hM_le : (2 : ℝ) ^ k (Fin.last L) * (M_in / M_sep) ≤ 1 / 2 := by
        rw [mul_div_assoc', div_le_iff₀ hsep_pos]; linarith
      have herr_le : ‖esymmNeg (Finset.univ.val.map z) D -
          ∏ q : Fin D, (-z (Fin.castLE hDn.le q))‖ ≤ (1 / 2 : ℝ) * P :=
        calc ‖esymmNeg (Finset.univ.val.map z) D - ∏ q : Fin D, (-z (Fin.castLE hDn.le q))‖
            ≤ ((k (Fin.last L)).choose D - 1) *
                ((∏ q : Fin (D - 1), ‖z (Fin.castLE (by omega) q)‖) * ‖z ⟨D, hDn⟩‖) :=
              norm_esymmNeg_sub_prod_le_of_antitone hanti hDn
          _ ≤ (2 : ℝ) ^ k (Fin.last L) * ((∏ q : Fin (D - 1), ‖z (Fin.castLE (by omega) q)‖) *
                ((M_in / M_sep) * ‖z ⟨D - 1, by omega⟩‖)) :=
              mul_le_mul hch (mul_le_mul_of_nonneg_left hsep_z
                (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)) (by positivity) (by positivity)
          _ = ((2 : ℝ) ^ k (Fin.last L) * (M_in / M_sep)) * P := by rw [hP_split]; ring
          _ ≤ (1 / 2 : ℝ) * P :=
              mul_le_mul_of_nonneg_right hM_le (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      have hprod_norm : ‖∏ q : Fin D, (-z (Fin.castLE hDn.le q))‖ = P := by
        rw [norm_prod]; exact Finset.prod_congr rfl fun q _ ↦ by simp [norm_neg]
      have hsub_le := norm_sub_norm_le (∏ q : Fin D, (-z (Fin.castLE hDn.le q)))
        (∏ q : Fin D, (-z (Fin.castLE hDn.le q)) - esymmNeg (Finset.univ.val.map z) D)
      rw [sub_sub_cancel, norm_sub_rev, hprod_norm] at hsub_le; linarith

/-- Under tier separation `2 * 2^{k_L} * M_in ≤ M_sep`, every tier boundary coefficient is
nonzero. -/
theorem coeff_tierPrefix_ne_zero {L s : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    (hk0 : k 0 = 0) {c : Fin (L + 1) → ℂ} (hc0 : c 0 ≠ 0) (hcL : c (Fin.last L) ≠ 0)
    {z : Fin (k (Fin.last L)) → ℂ} (hz : IsRootEnumeration (sparsePoly k c) z)
    (hanti : Antitone fun i ↦ ‖z i‖) {l : Fin s → ℕ} {M_in M_sep : ℝ}
    (hreg : IsTierRegime k z l M_in M_sep)
    (hsep : 2 * (2 : ℝ) ^ k (Fin.last L) * M_in ≤ M_sep) (r : Fin (s + 1)) :
    c ⟨L - tierPrefix l r, by have := hreg.sum_l ▸ tierPrefix_le_last l r; omega⟩ ≠ 0 := by
  have hrL : tierPrefix l r ≤ L := hreg.sum_l ▸ tierPrefix_le_last l r
  have hMin_pos : 0 < M_in := zero_lt_one.trans_le hreg.one_le_in
  have hP_pos := tierHeightProd_pos hk hk0 hc0 hz hreg r
  have hpos : 0 < ‖esymmNeg (Finset.univ.val.map z) (cumGapDeg k (tierPrefix l r))‖ :=
    lt_of_lt_of_le (by positivity) (le_norm_esymmNeg_tierPrefix hk hk0 hanti hreg hsep r)
  rw [esymmNeg_cumGapDeg_eq_div hk hcL hz hrL] at hpos
  intro hzero; rw [hzero, zero_div, norm_zero] at hpos; exact lt_irrefl 0 hpos

/-- Quotient bound  (`main.tex:793`) in prefix-offset
indexing. -/
theorem norm_coeff_div_tierPrefix_le {L s : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    (hk0 : k 0 = 0) {c : Fin (L + 1) → ℂ} (hc0 : c 0 ≠ 0) (hcL : c (Fin.last L) ≠ 0)
    {z : Fin (k (Fin.last L)) → ℂ} (hz : IsRootEnumeration (sparsePoly k c) z)
    (hanti : Antitone fun i ↦ ‖z i‖) {l : Fin s → ℕ} {M_in M_sep : ℝ}
    (hreg : IsTierRegime k z l M_in M_sep)
    (hsep : 2 * (2 : ℝ) ^ k (Fin.last L) * M_in ≤ M_sep) (r : Fin s) {i : ℕ} (hi : i ≤ l r) :
    ‖c ⟨L - (tierPrefix l r.castSucc + i), by
        have := hreg.sum_l ▸ tierPrefix_le_last l r.succ; rw [tierPrefix_succ] at this; omega⟩ /
      c ⟨L - tierPrefix l r.castSucc, by
        have := hreg.sum_l ▸ tierPrefix_le_last l r.castSucc; omega⟩‖ ≤
      2 * (2 : ℝ) ^ k (Fin.last L) * M_in ^ k (Fin.last L) *
        tierRefHeight k z l r ^ tierCumGapDeg k l r i := by
  have hr_sum : tierPrefix l r.succ ≤ L := hreg.sum_l ▸ tierPrefix_le_last l r.succ
  have h1 : tierPrefix l r.castSucc + i ≤ tierPrefix l r.succ := by rw [tierPrefix_succ]; omega
  rw [show c ⟨L - (tierPrefix l r.castSucc + i), by omega⟩ / c ⟨L - tierPrefix l r.castSucc,
        by omega⟩ = esymmNeg (Finset.univ.val.map z) (cumGapDeg k (tierPrefix l r.castSucc + i)) /
          esymmNeg (Finset.univ.val.map z) (cumGapDeg k (tierPrefix l r.castSucc)) by
      rw [esymmNeg_cumGapDeg_eq_div hk hcL hz (h1.trans hr_sum),
        esymmNeg_cumGapDeg_eq_div hk hcL hz ((Nat.le_add_right _ i).trans (h1.trans hr_sum)),
        div_div_div_cancel_right₀ hcL], norm_div]
  have hMin_pos : 0 < M_in := zero_lt_one.trans_le hreg.one_le_in
  have hP_pos := tierHeightProd_pos hk hk0 hc0 hz hreg r.castSucc
  have hden_pos :
      0 < (1 / 2 : ℝ) * (1 / M_in) ^ k (Fin.last L) * tierHeightProd k z l r.castSucc := by
    positivity
  refine (div_le_div₀ (by positivity [tierRefHeight_nonneg k z l r])
    (norm_esymmNeg_cumGapDeg_le_of_tier hk hanti hreg r (Nat.le_add_right _ i) h1) hden_pos
    (le_norm_esymmNeg_tierPrefix hk hk0 hanti hreg hsep r.castSucc)).trans_eq ?_
  rw [tierCumGapDeg_def, one_div_pow]; field_simp [hMin_pos.ne', hP_pos.ne']

/-- Quotient bound  (`main.tex:793`) in `L - L(r+1) + i`
indexing for rough factorization. -/
theorem norm_coeff_sub_tierPrefix_div_le {L s : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    (hk0 : k 0 = 0) {c : Fin (L + 1) → ℂ} (hc0 : c 0 ≠ 0) (hcL : c (Fin.last L) ≠ 0)
    {z : Fin (k (Fin.last L)) → ℂ} (hz : IsRootEnumeration (sparsePoly k c) z)
    (hanti : Antitone fun i ↦ ‖z i‖) {l : Fin s → ℕ} {M_in M_sep : ℝ}
    (hreg : IsTierRegime k z l M_in M_sep)
    (hsep : 2 * (2 : ℝ) ^ k (Fin.last L) * M_in ≤ M_sep) (r : Fin s) {i : ℕ} (hi : i ≤ l r) :
    ‖c ⟨L - tierPrefix l r.succ + i, by
        have := hreg.sum_l ▸ tierPrefix_le_last l r.succ; have := tierPrefix_succ l r; omega⟩ /
      c ⟨L - tierPrefix l r.castSucc, by
        have := hreg.sum_l ▸ tierPrefix_le_last l r.castSucc; omega⟩‖ ≤
      2 * (2 : ℝ) ^ k (Fin.last L) * M_in ^ k (Fin.last L) *
        tierRefHeight k z l r ^ tierCumGapDeg k l r (l r - i) := by
  have hr_sum : tierPrefix l r.succ ≤ L := hreg.sum_l ▸ tierPrefix_le_last l r.succ
  have hr_succ := tierPrefix_succ l r
  have heq : (⟨L - (tierPrefix l r.castSucc + (l r - i)), by rw [hr_succ] at hr_sum; omega⟩ :
      Fin (L + 1)) = ⟨L - tierPrefix l r.succ + i, by omega⟩ := by
    ext; dsimp; rw [hr_succ] at hr_sum ⊢; omega
  rw [← heq]
  exact norm_coeff_div_tierPrefix_le hk hk0 hc0 hcL hz hanti hreg hsep r (Nat.sub_le (l r) i)

/-- Lower bound on the higher-tier root product norm `‖S_{D(L(r))}(U_r)‖`. -/
theorem le_norm_esymmNeg_higherTierRoots {L s : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    {z : Fin (k (Fin.last L)) → ℂ} {l : Fin s → ℕ} {M_in M_sep : ℝ}
    (hreg : IsTierRegime k z l M_in M_sep) (r : Fin s) :
    (1 / M_in) ^ k (Fin.last L) * tierHeightProd k z l r.castSucc ≤
      ‖esymmNeg (higherTierRoots k z l r) (cumGapDeg k (tierPrefix l r.castSucc))‖ := by
  have hMin_pos : 0 < M_in := zero_lt_one.trans_le hreg.one_le_in
  have hDr := cumGapDeg_le_last k (tierPrefix l r.castSucc)
  have hpow := pow_le_pow_of_le_one (by positivity)
    (div_le_one_of_le₀ hreg.one_le_in hMin_pos.le) hDr
  have hprod : ‖esymmNeg (higherTierRoots k z l r) (cumGapDeg k (tierPrefix l r.castSucc))‖ =
      ∏ q : Fin (cumGapDeg k (tierPrefix l r.castSucc)), ‖z (Fin.castLE hDr q)‖ := by
    rw [esymmNeg_higherTierRoots_eq_prod, norm_prod]
    have himg : higherTierIdxSet k l r =
        (Finset.univ : Finset (Fin (cumGapDeg k (tierPrefix l r.castSucc)))).image
          (Fin.castLE hDr) := by
      ext i; simp only [mem_higherTierIdxSet_iff, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨q, hq⟩ ↦ hq ▸ q.isLt⟩
    rw [himg, Finset.prod_image fun _ _ _ _ h ↦ Fin.castLE_injective hDr h]
    simp only [norm_neg]
  rw [hprod]
  exact (mul_le_mul_of_nonneg_right hpow (tierHeightProd_nonneg k z l r.castSucc)).trans
    (norm_prefix_prod_bounds hk hreg r.castSucc hDr).1

/-- Sum of `tierDegree k l t` over trailing tiers `s₁ ≤ t < s`. -/
theorem sum_tierDegree_from_eq {L s : ℕ} {k : Fin (L + 1) → ℕ} (hk : Monotone k) (hk0 : k 0 = 0)
    {l : Fin s → ℕ} (hsum : ∑ r : Fin s, l r = L) {s₁ : ℕ} (hs₁ : s₁ ≤ s) :
    (∑ t : Fin s, if s₁ ≤ t.1 then tierDegree k l t else 0) =
      k (Fin.last L) - cumGapDeg k (tierPrefix l ⟨s₁, Nat.lt_succ_of_le hs₁⟩) := by
  have h := sum_ite_sub_range (fun x ↦ cumGapDeg k (tierPrefix l x))
    ((cumGapDeg_monotone hk).comp (tierPrefix_monotone l)) hs₁ le_rfl
  rw [show (⟨s, Nat.lt_succ_of_le le_rfl⟩ : Fin (s + 1)) = Fin.last s from Fin.ext rfl,
    tierPrefix_last, hsum, cumGapDeg_last hk0] at h
  rw [← h]; refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [t.isLt, and_true, tierDegree_def]

end TierSymmetricBounds

section GreedyHeightProcedure

section GreedyOps
variable {L : ℕ} (k : Fin (L + 1) → ℕ) (c : Fin (L + 1) → ℂ)

/-- Step ratio `‖c_{L - v} / c_{L - u}‖^{1 / (D(v) - D(u))}` for `u < v ≤ L`, and `0` otherwise. -/
noncomputable def heightStepRatio (u v : ℕ) : ℝ :=
  if h : u < v ∧ v ≤ L then
    ‖c ⟨L - v, by omega⟩ / c ⟨L - u, by omega⟩‖ ^
      (1 / ((cumGapDeg k v - cumGapDeg k u : ℕ) : ℝ))
  else 0
theorem heightStepRatio_def (u v : ℕ) : heightStepRatio k c u v =
    if h : u < v ∧ v ≤ L then ‖c ⟨L - v, by omega⟩ / c ⟨L - u, by omega⟩‖ ^
      (1 / ((cumGapDeg k v - cumGapDeg k u : ℕ) : ℝ)) else 0 := by rfl
@[simp] theorem heightStepRatio_apply {u v : ℕ} (huv : u < v) (hvL : v ≤ L) :
    heightStepRatio k c u v = ‖c ⟨L - v, by omega⟩ / c ⟨L - u, by omega⟩‖ ^
      (1 / ((cumGapDeg k v - cumGapDeg k u : ℕ) : ℝ)) := by
  rw [heightStepRatio_def, dite_eq_left ⟨huv, hvL⟩]
theorem heightStepRatio_nonneg (u v : ℕ) : 0 ≤ heightStepRatio k c u v := by
  rw [heightStepRatio_def]; split_ifs <;> [positivity; exact le_rfl]

/-- Largest index `v ∈ (u, L]` maximizing `heightStepRatio k c u v` (and `L` if `u ≥ L`). -/
noncomputable def heightNextIdx (u : ℕ) : ℕ :=
  if hu : u < L then
    ((Finset.Ioc u L).filter fun v ↦ heightStepRatio k c u v =
      (Finset.Ioc u L).sup' (Finset.nonempty_Ioc.mpr hu) (heightStepRatio k c u)).max'
      (let ⟨v, hv, hsup⟩ :=
        Finset.exists_mem_eq_sup' (Finset.nonempty_Ioc.mpr hu) (heightStepRatio k c u)
       ⟨v, Finset.mem_filter.mpr ⟨hv, hsup.symm⟩⟩)
  else L
theorem heightNextIdx_def (u : ℕ) : heightNextIdx k c u = if hu : u < L then
    ((Finset.Ioc u L).filter fun v ↦ heightStepRatio k c u v =
      (Finset.Ioc u L).sup' (Finset.nonempty_Ioc.mpr hu) (heightStepRatio k c u)).max'
      (let ⟨v, hv, hsup⟩ :=
        Finset.exists_mem_eq_sup' (Finset.nonempty_Ioc.mpr hu) (heightStepRatio k c u)
       ⟨v, Finset.mem_filter.mpr ⟨hv, hsup.symm⟩⟩) else L := by rfl
private lemma heightNextIdx_mem {u : ℕ} (hu : u < L) :
    heightNextIdx k c u ∈ (Finset.Ioc u L).filter fun v ↦ heightStepRatio k c u v =
      (Finset.Ioc u L).sup' (Finset.nonempty_Ioc.mpr hu) (heightStepRatio k c u) := by
  rw [heightNextIdx_def, dite_eq_left hu]; exact Finset.max'_mem _ _
theorem lt_heightNextIdx {u : ℕ} (hu : u < L) : u < heightNextIdx k c u :=
  (Finset.mem_Ioc.mp (Finset.mem_filter.mp (heightNextIdx_mem k c hu)).1).1
theorem heightNextIdx_le (u : ℕ) : heightNextIdx k c u ≤ L := by
  by_cases hu : u < L
  · exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp (heightNextIdx_mem k c hu)).1).2
  · rw [heightNextIdx_def, dite_eq_right hu]
theorem heightStepRatio_nextIdx_eq_sup {u : ℕ} (hu : u < L) :
    heightStepRatio k c u (heightNextIdx k c u) =
      (Finset.Ioc u L).sup' (Finset.nonempty_Ioc.mpr hu) (heightStepRatio k c u) :=
  (Finset.mem_filter.mp (heightNextIdx_mem k c hu)).2
theorem le_heightStepRatio_nextIdx {u v : ℕ} (huv : u < v) (hvL : v ≤ L) :
    heightStepRatio k c u v ≤ heightStepRatio k c u (heightNextIdx k c u) := by
  rw [heightStepRatio_nextIdx_eq_sup k c (huv.trans_le hvL)]
  exact Finset.le_sup' (heightStepRatio k c u) (Finset.mem_Ioc.mpr ⟨huv, hvL⟩)
theorem heightStepRatio_lt_of_nextIdx_lt {u v : ℕ} (hu : u < L) (hgt : heightNextIdx k c u < v)
    (hvL : v ≤ L) : heightStepRatio k c u v < heightStepRatio k c u (heightNextIdx k c u) := by
  have huv : u < v := (lt_heightNextIdx k c hu).trans hgt
  refine lt_of_le_of_ne (le_heightStepRatio_nextIdx k c huv hvL) fun heq ↦ ?_
  have hle : v ≤ heightNextIdx k c u := by
    rw [heightNextIdx_def, dite_eq_left hu]
    exact Finset.le_max' _ v (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨huv, hvL⟩,
      heq.trans (heightStepRatio_nextIdx_eq_sup k c hu)⟩)
  omega

/-- Unbounded greedy index sequence `α_raw(0) = 0`, `α_raw(b + 1) = heightNextIdx k c (α_raw b)`. -/
noncomputable def heightIdxRaw : ℕ → ℕ
  | 0 => 0
  | b + 1 => heightNextIdx k c (heightIdxRaw b)
theorem heightIdxRaw_def :
    heightIdxRaw k c = fun b ↦ Nat.rec 0 (fun _ prev ↦ heightNextIdx k c prev) b := by
  funext b; induction b <;> simp [heightIdxRaw, *]
@[simp] theorem heightIdxRaw_zero : heightIdxRaw k c 0 = 0 := by rfl
theorem heightIdxRaw_succ (b : ℕ) :
    heightIdxRaw k c (b + 1) = heightNextIdx k c (heightIdxRaw k c b) := by rfl
theorem heightIdxRaw_le : ∀ b : ℕ, heightIdxRaw k c b ≤ L
  | 0 => Nat.zero_le L
  | b + 1 => heightNextIdx_le k c (heightIdxRaw k c b)
theorem min_le_heightIdxRaw : ∀ b : ℕ, min b L ≤ heightIdxRaw k c b
  | 0 => by simp
  | b + 1 => by
    rw [heightIdxRaw_succ]
    by_cases hb : heightIdxRaw k c b < L
    · have := lt_heightNextIdx k c hb; have := min_le_heightIdxRaw b; omega
    · have := heightIdxRaw_le k c b
      rw [show heightIdxRaw k c b = L by omega, heightNextIdx_def, dite_eq_right (lt_irrefl L)]
      exact min_le_right _ _
theorem heightIdxRaw_exists_eq_last : ∃ b : ℕ, heightIdxRaw k c b = L :=
  ⟨L, le_antisymm (heightIdxRaw_le k c L) (by simpa using min_le_heightIdxRaw k c L)⟩

/-- Number of greedy height estimation steps `a` (first `b` with `heightIdxRaw k c b = L`). -/
noncomputable def heightIdxLen : ℕ := Nat.find (heightIdxRaw_exists_eq_last k c)
theorem heightIdxLen_def : heightIdxLen k c = Nat.find (heightIdxRaw_exists_eq_last k c) := by rfl
theorem heightIdxRaw_heightIdxLen : heightIdxRaw k c (heightIdxLen k c) = L := by
  rw [heightIdxLen_def]; exact Nat.find_spec (heightIdxRaw_exists_eq_last k c)
theorem one_le_heightIdxLen (hL : 1 ≤ L) : 1 ≤ heightIdxLen k c := by
  by_contra h0; have hspec := heightIdxRaw_heightIdxLen k c
  rw [show heightIdxLen k c = 0 by omega, heightIdxRaw_zero] at hspec; omega
theorem heightIdxLen_le : heightIdxLen k c ≤ L := by
  rw [heightIdxLen_def]
  exact Nat.find_min' (heightIdxRaw_exists_eq_last k c)
    (le_antisymm (heightIdxRaw_le k c L) (by simpa using min_le_heightIdxRaw k c L))
theorem heightIdxRaw_lt_of_lt_heightIdxLen {b : ℕ} (hb : b < heightIdxLen k c) :
    heightIdxRaw k c b < L :=
  lt_of_le_of_ne (heightIdxRaw_le k c b)
    (Nat.find_min (heightIdxRaw_exists_eq_last k c) (heightIdxLen_def k c ▸ hb))

/-- Greedy critical index sequence `α : Fin (a + 1) → ℕ` (`α 0 = 0`, `α a = L`). -/
noncomputable def heightIdx (b : Fin (heightIdxLen k c + 1)) : ℕ := heightIdxRaw k c b.1
theorem heightIdx_def (b : Fin (heightIdxLen k c + 1)) :
    heightIdx k c b = heightIdxRaw k c b.1 := by rfl
@[simp] theorem heightIdx_apply (b : Fin (heightIdxLen k c + 1)) :
    heightIdx k c b = heightIdxRaw k c b.1 := by rfl
theorem heightIdx_zero : heightIdx k c 0 = 0 := by simp
theorem heightIdx_last : heightIdx k c (Fin.last (heightIdxLen k c)) = L := by
  simp [heightIdxRaw_heightIdxLen]
theorem heightIdx_le (b : Fin (heightIdxLen k c + 1)) : heightIdx k c b ≤ L :=
  heightIdxRaw_le k c b.1
theorem heightIdx_strictMono : StrictMono (heightIdx k c) :=
  Fin.strictMono_iff_lt_succ.mpr fun b ↦
    lt_heightNextIdx k c (heightIdxRaw_lt_of_lt_heightIdxLen k c b.isLt)

/-- Greedy height estimate sequence `η : Fin a → ℝ`. -/
noncomputable def heightEst (b : Fin (heightIdxLen k c)) : ℝ :=
  heightStepRatio k c (heightIdx k c b.castSucc) (heightIdx k c b.succ)
theorem heightEst_def (b : Fin (heightIdxLen k c)) :
    heightEst k c b = heightStepRatio k c (heightIdx k c b.castSucc) (heightIdx k c b.succ) := by
  rfl
@[simp] theorem heightEst_apply (b : Fin (heightIdxLen k c)) : heightEst k c b =
    ‖c ⟨L - heightIdx k c b.succ, by have := heightIdx_le k c b.succ; omega⟩ /
      c ⟨L - heightIdx k c b.castSucc, by have := heightIdx_le k c b.castSucc; omega⟩‖ ^
      (1 / ((cumGapDeg k (heightIdx k c b.succ) -
        cumGapDeg k (heightIdx k c b.castSucc) : ℕ) : ℝ)) := by
  rw [heightEst_def, heightStepRatio_apply k c
    (heightIdx_strictMono k c Fin.castSucc_lt_succ) (heightIdx_le k c b.succ)]
theorem heightEst_nonneg (b : Fin (heightIdxLen k c)) : 0 ≤ heightEst k c b :=
  heightStepRatio_nonneg k c _ _
theorem le_heightEst (b : Fin (heightIdxLen k c)) {j : ℕ}
    (hbj : heightIdx k c b.castSucc < j) (hjL : j ≤ L) :
    heightStepRatio k c (heightIdx k c b.castSucc) j ≤ heightEst k c b := by
  rw [heightEst_def, heightIdx_apply, heightIdx_apply, Fin.val_succ, heightIdxRaw_succ]
  exact le_heightStepRatio_nextIdx k c hbj hjL
theorem heightEst_lt_of_idx_lt (b : Fin (heightIdxLen k c)) {j : ℕ}
    (hbj : heightIdx k c b.succ < j) (hjL : j ≤ L) :
    heightStepRatio k c (heightIdx k c b.castSucc) j < heightEst k c b := by
  rw [heightEst_def, heightIdx_apply, heightIdx_apply, Fin.val_succ, heightIdxRaw_succ]
  exact heightStepRatio_lt_of_nextIdx_lt k c (heightIdxRaw_lt_of_lt_heightIdxLen k c b.isLt) hbj hjL

end GreedyOps

theorem heightStepRatio_pow_eq {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    (c : Fin (L + 1) → ℂ) {u v : ℕ} (huv : u < v) (hvL : v ≤ L) :
    heightStepRatio k c u v ^ (cumGapDeg k v - cumGapDeg k u) =
      ‖c ⟨L - v, by omega⟩ / c ⟨L - u, by omega⟩‖ := by
  rw [heightStepRatio_apply k c huv hvL, one_div]
  exact Real.rpow_inv_natCast_pow (norm_nonneg _)
    (Nat.sub_pos_of_lt (cumGapDeg_strictMono hk (huv.le.trans hvL) hvL huv)).ne'

theorem heightStepRatio_le_iff_pow_le {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    (c : Fin (L + 1) → ℂ) {u v : ℕ} (huv : u < v) (hvL : v ≤ L) {x : ℝ} (hx : 0 ≤ x) :
    heightStepRatio k c u v ≤ x ↔
      ‖c ⟨L - v, by omega⟩ / c ⟨L - u, by omega⟩‖ ≤ x ^ (cumGapDeg k v - cumGapDeg k u) := by
  rw [← heightStepRatio_pow_eq hk c huv hvL]
  exact (pow_le_pow_iff_left₀ (heightStepRatio_nonneg k c u v) hx
    (Nat.sub_pos_of_lt (cumGapDeg_strictMono hk (huv.le.trans hvL) hvL huv)).ne').symm

theorem le_heightStepRatio_iff_pow_le {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    (c : Fin (L + 1) → ℂ) {u v : ℕ} (huv : u < v) (hvL : v ≤ L) {x : ℝ} (hx : 0 ≤ x) :
    x ≤ heightStepRatio k c u v ↔
      x ^ (cumGapDeg k v - cumGapDeg k u) ≤ ‖c ⟨L - v, by omega⟩ / c ⟨L - u, by omega⟩‖ := by
  rw [← heightStepRatio_pow_eq hk c huv hvL]
  exact (pow_le_pow_iff_left₀ hx (heightStepRatio_nonneg k c u v)
    (Nat.sub_pos_of_lt (cumGapDeg_strictMono hk (huv.le.trans hvL) hvL huv)).ne').symm

theorem heightStepRatio_lt_iff_pow_lt {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    (c : Fin (L + 1) → ℂ) {u v : ℕ} (huv : u < v) (hvL : v ≤ L) {x : ℝ} (hx : 0 ≤ x) :
    heightStepRatio k c u v < x ↔
      ‖c ⟨L - v, by omega⟩ / c ⟨L - u, by omega⟩‖ < x ^ (cumGapDeg k v - cumGapDeg k u) := by
  rw [← heightStepRatio_pow_eq hk c huv hvL]
  exact (pow_lt_pow_iff_left₀ (heightStepRatio_nonneg k c u v) hx
    (Nat.sub_pos_of_lt (cumGapDeg_strictMono hk (huv.le.trans hvL) hvL huv)).ne').symm

private lemma coeff_heightIdxRaw_ne_zero {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    {c : Fin (L + 1) → ℂ} (hc0 : c 0 ≠ 0) (hcL : c (Fin.last L) ≠ 0) :
    ∀ b : ℕ, c ⟨L - heightIdxRaw k c b, by have := heightIdxRaw_le k c b; omega⟩ ≠ 0
  | 0 => by simpa [heightIdxRaw_zero, Fin.last] using hcL
  | b + 1 => by
    have ih := coeff_heightIdxRaw_ne_zero hk hc0 hcL b
    by_cases hb : heightIdxRaw k c b < L
    · have hL_pos : 0 < heightStepRatio k c (heightIdxRaw k c b) L := by
        rw [heightStepRatio_apply k c hb le_rfl]
        exact Real.rpow_pos_of_pos (norm_pos_iff.mpr (div_ne_zero (by simpa using hc0) ih)) _
      have hmax : 0 < heightStepRatio k c (heightIdxRaw k c b) (heightIdxRaw k c (b + 1)) :=
        lt_of_lt_of_le hL_pos (le_heightStepRatio_nextIdx k c hb le_rfl)
      intro hzero
      have hlt : heightIdxRaw k c b < heightIdxRaw k c (b + 1) := lt_heightNextIdx k c hb
      have hle := heightIdxRaw_le k c (b + 1)
      have hd := Nat.sub_pos_of_lt (cumGapDeg_strictMono hk (heightIdxRaw_le k c b) hle hlt)
      rw [heightStepRatio_apply k c hlt hle, hzero, zero_div, norm_zero,
        Real.zero_rpow (by positivity)] at hmax; exact lt_irrefl 0 hmax
    · have heq : heightIdxRaw k c (b + 1) = L := by
        rw [heightIdxRaw_succ, heightNextIdx_def, dite_eq_right hb]
      simpa [heq] using hc0

theorem coeff_heightIdx_ne_zero {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    {c : Fin (L + 1) → ℂ} (hc0 : c 0 ≠ 0) (hcL : c (Fin.last L) ≠ 0)
    (b : Fin (heightIdxLen k c + 1)) :
    c ⟨L - heightIdx k c b, by have := heightIdx_le k c b; omega⟩ ≠ 0 :=
  coeff_heightIdxRaw_ne_zero hk hc0 hcL b.1

theorem heightEst_pos {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    {c : Fin (L + 1) → ℂ} (hc0 : c 0 ≠ 0) (hcL : c (Fin.last L) ≠ 0)
    (b : Fin (heightIdxLen k c)) : 0 < heightEst k c b := by
  rw [heightEst_def, heightStepRatio_apply k c (heightIdx_strictMono k c Fin.castSucc_lt_succ)
    (heightIdx_le k c b.succ)]
  exact Real.rpow_pos_of_pos (norm_pos_iff.mpr (div_ne_zero
    (coeff_heightIdx_ne_zero hk hc0 hcL b.succ) (coeff_heightIdx_ne_zero hk hc0 hcL b.castSucc))) _

theorem heightEst_pow_eq {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    (c : Fin (L + 1) → ℂ) (b : Fin (heightIdxLen k c)) :
    heightEst k c b ^ (cumGapDeg k (heightIdx k c b.succ) -
        cumGapDeg k (heightIdx k c b.castSucc)) =
      ‖c ⟨L - heightIdx k c b.succ, by have := heightIdx_le k c b.succ; omega⟩ /
        c ⟨L - heightIdx k c b.castSucc, by have := heightIdx_le k c b.castSucc; omega⟩‖ :=
  heightStepRatio_pow_eq hk c (heightIdx_strictMono k c Fin.castSucc_lt_succ)
    (heightIdx_le k c b.succ)

private lemma heightEst_succ_lt {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    {c : Fin (L + 1) → ℂ} (hc0 : c 0 ≠ 0) (hcL : c (Fin.last L) ≠ 0)
    (b0 b1 : Fin (heightIdxLen k c)) (hstep : b1.1 = b0.1 + 1) :
    heightEst k c b1 < heightEst k c b0 := by
  have hlt01 := heightIdx_strictMono k c (Fin.castSucc_lt_succ (i := b0))
  have hlt12 := heightIdx_strictMono k c (Fin.castSucc_lt_succ (i := b1))
  have heq1 : b1.castSucc = b0.succ := Fin.ext (by simp [hstep])
  have hlt02 : heightIdx k c b0.castSucc < heightIdx k c b1.succ := hlt01.trans (heq1 ▸ hlt12)
  have hle2 := heightIdx_le k c b1.succ
  have hd2 := Nat.sub_pos_of_lt (cumGapDeg_strictMono hk (heightIdx_le k c b1.castSucc) hle2
    (heq1 ▸ hlt12))
  have hd_add : (cumGapDeg k (heightIdx k c b0.succ) - cumGapDeg k (heightIdx k c b0.castSucc)) +
      (cumGapDeg k (heightIdx k c b1.succ) - cumGapDeg k (heightIdx k c b1.castSucc)) =
      cumGapDeg k (heightIdx k c b1.succ) - cumGapDeg k (heightIdx k c b0.castSucc) := by
    rw [heq1]; have := cumGapDeg_monotone hk.monotone hlt01.le
    have := cumGapDeg_monotone hk.monotone (heq1 ▸ hlt12).le; omega
  have hlt_ratio := heightEst_lt_of_idx_lt k c b0 (heq1 ▸ hlt12) hle2
  rw [heightStepRatio_lt_iff_pow_lt hk c hlt02 hle2 (heightEst_nonneg k c b0)] at hlt_ratio
  have hc1_pos : 0 < ‖c ⟨L - heightIdx k c b0.succ, by have := heightIdx_le k c b0.succ; omega⟩ /
      c ⟨L - heightIdx k c b0.castSucc, by have := heightIdx_le k c b0.castSucc; omega⟩‖ :=
    norm_pos_iff.mpr (div_ne_zero (coeff_heightIdx_ne_zero hk hc0 hcL b0.succ)
      (coeff_heightIdx_ne_zero hk hc0 hcL b0.castSucc))
  have hdiv_eq : ‖c ⟨L - heightIdx k c b1.succ, by omega⟩ /
      c ⟨L - heightIdx k c b0.castSucc, by have := heightIdx_le k c b0.castSucc; omega⟩‖ =
      ‖c ⟨L - heightIdx k c b0.succ, by have := heightIdx_le k c b0.succ; omega⟩ /
        c ⟨L - heightIdx k c b0.castSucc, by have := heightIdx_le k c b0.castSucc; omega⟩‖ *
      ‖c ⟨L - heightIdx k c b1.succ, by omega⟩ /
        c ⟨L - heightIdx k c b1.castSucc, by have := heightIdx_le k c b1.castSucc; omega⟩‖ := by
    have heq_idx : (⟨L - heightIdx k c b1.castSucc,
        by have := heightIdx_le k c b1.castSucc; omega⟩ : Fin (L + 1)) =
        ⟨L - heightIdx k c b0.succ, by have := heightIdx_le k c b0.succ; omega⟩ :=
      Fin.ext (by simp [heq1])
    rw [heq_idx, ← norm_mul, mul_comm,
      div_mul_div_cancel₀ (coeff_heightIdx_ne_zero hk hc0 hcL b0.succ)]
  rw [← hd_add, pow_add, hdiv_eq, heightEst_pow_eq hk c b0, ← heightEst_pow_eq hk c b1] at hlt_ratio
  exact (pow_lt_pow_iff_left₀ (heightEst_nonneg k c b1) (heightEst_nonneg k c b0) hd2.ne').mp
    (lt_of_mul_lt_mul_left hlt_ratio hc1_pos.le)

theorem heightEst_strictAnti {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    {c : Fin (L + 1) → ℂ} (hc0 : c 0 ≠ 0) (hcL : c (Fin.last L) ≠ 0) :
    StrictAnti (heightEst k c) := by
  have hind : ∀ d (i j : Fin (heightIdxLen k c)), j.1 = i.1 + d + 1 →
      heightEst k c j < heightEst k c i := fun d ↦ by
    induction d with
    | zero => exact fun i j hij ↦ heightEst_succ_lt hk hc0 hcL i j hij
    | succ d ih =>
      intro i j hij; let m : Fin (heightIdxLen k c) := ⟨i.1 + d + 1, by omega⟩
      exact (heightEst_succ_lt hk hc0 hcL m j (by simp [m]; omega)).trans (ih i m rfl)
  exact fun i j hij ↦ hind (j.1 - i.1 - 1) i j (by change i.1 < j.1 at hij; omega)

theorem heightEst_antitone {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    {c : Fin (L + 1) → ℂ} (hc0 : c 0 ≠ 0) (hcL : c (Fin.last L) ≠ 0) :
    Antitone (heightEst k c) := (heightEst_strictAnti hk hc0 hcL).antitone

/-- Telescoping product along greedy steps:
`∏_{q < b} η_q^{D(α(q+1)) - D(α(q))} = ‖c_{L - α(b)} / c_L‖`. -/
theorem prod_heightEst_pow_eq {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    {c : Fin (L + 1) → ℂ} (hc0 : c 0 ≠ 0) (hcL : c (Fin.last L) ≠ 0)
    (b : Fin (heightIdxLen k c + 1)) :
    (∏ q : Fin (heightIdxLen k c), if q.1 < b.1 then
        heightEst k c q ^ (cumGapDeg k (heightIdx k c q.succ) -
          cumGapDeg k (heightIdx k c q.castSucc)) else 1) =
      ‖c ⟨L - heightIdx k c b, by have := heightIdx_le k c b; omega⟩ / c (Fin.last L)‖ := by
  induction b using Fin.induction with
  | zero =>
    rw [show (⟨L - heightIdx k c 0, by simp⟩ : Fin (L + 1)) = Fin.last L from
      Fin.ext (by simp [Fin.last]), div_self hcL, norm_one]
    exact Finset.prod_eq_one fun _ _ ↦ by simp
  | succ b ih =>
    rw [prod_ite_lt_succ (fun q ↦ heightEst k c q ^ (cumGapDeg k (heightIdx k c q.succ) -
        cumGapDeg k (heightIdx k c q.castSucc))) b,
      ih, heightEst_pow_eq hk c b, ← norm_mul, mul_comm,
      div_mul_div_cancel₀ (coeff_heightIdx_ne_zero hk hc0 hcL b.castSucc)]

end GreedyHeightProcedure

section HeightProcedureAlignment

/-- Upper comparability factor `C₀(K, M_in) = 2^(K + 1) * M_in^K` in `heightEstProcedure`. -/
def heightEstUpperConst (K : ℕ) (M_in : ℝ) : ℝ := (2 : ℝ) ^ (K + 1) * M_in ^ K
theorem heightEstUpperConst_def (K : ℕ) (M_in : ℝ) :
    heightEstUpperConst K M_in = (2 : ℝ) ^ (K + 1) * M_in ^ K := by rfl
/-- Lower comparability divisor `C₁(K, M_in) = C₀(K, M_in)^(K + 1)` in `heightEstProcedure`. -/
def heightEstLowerConst (K : ℕ) (M_in : ℝ) : ℝ := heightEstUpperConst K M_in ^ (K + 1)
theorem heightEstLowerConst_def (K : ℕ) (M_in : ℝ) :
    heightEstLowerConst K M_in = heightEstUpperConst K M_in ^ (K + 1) := by rfl
theorem one_le_heightEstUpperConst (K : ℕ) {M_in : ℝ} (hMin : 1 ≤ M_in) :
    1 ≤ heightEstUpperConst K M_in :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hMin)
theorem one_le_heightEstLowerConst (K : ℕ) {M_in : ℝ} (hMin : 1 ≤ M_in) :
    1 ≤ heightEstLowerConst K M_in := one_le_pow₀ (one_le_heightEstUpperConst K hMin)
theorem heightEstUpperConst_le_lower (K : ℕ) {M_in : ℝ} (hMin : 1 ≤ M_in) :
    heightEstUpperConst K M_in ≤ heightEstLowerConst K M_in :=
  le_self_pow₀ (one_le_heightEstUpperConst K hMin) (Nat.succ_ne_zero K)
theorem heightEstUpperConst_mono (K : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    heightEstUpperConst K a ≤ heightEstUpperConst K b :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab K) (by positivity)
theorem heightEstLowerConst_mono (K : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    heightEstLowerConst K a ≤ heightEstLowerConst K b :=
  pow_le_pow_left₀ (by rw [heightEstUpperConst_def]; positivity)
    (heightEstUpperConst_mono K ha hab) (K + 1)

private lemma sep_ge_of_align_threshold {K : ℕ} (hK : 1 ≤ K) {M_in M_sep : ℝ} (hMin : 1 ≤ M_in)
    (hM : heightEstUpperConst K M_in * heightEstLowerConst K M_in ^ K < M_sep) :
    2 * (2 : ℝ) ^ K * M_in ≤ M_sep := by
  have h1 : 2 * (2 : ℝ) ^ K * M_in ≤ heightEstUpperConst K M_in := by
    rw [heightEstUpperConst_def, pow_succ']
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ hMin (by omega)) (by positivity)
  have h2 := le_mul_of_one_le_right (zero_le_one.trans (one_le_heightEstUpperConst K hMin))
    (one_le_pow₀ (n := K) (one_le_heightEstLowerConst K hMin))
  linarith

private lemma heightStepRatio_eq_div_esymmNeg {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    {c : Fin (L + 1) → ℂ} (hcL : c (Fin.last L) ≠ 0) {z : Fin (k (Fin.last L)) → ℂ}
    (hz : IsRootEnumeration (sparsePoly k c) z) {u v : ℕ} (huv : u < v) (hvL : v ≤ L) :
    heightStepRatio k c u v ^ (cumGapDeg k v - cumGapDeg k u) =
      ‖esymmNeg (Finset.univ.val.map z) (cumGapDeg k v) /
        esymmNeg (Finset.univ.val.map z) (cumGapDeg k u)‖ := by
  rw [heightStepRatio_pow_eq hk c huv hvL, esymmNeg_cumGapDeg_eq_div hk hcL hz hvL,
    esymmNeg_cumGapDeg_eq_div hk hcL hz (huv.le.trans hvL), div_div_div_cancel_right₀ hcL]

/-- Telescoping block product
`∏_{b₀ ≤ p < q} η_p^{D(α(p+1)) - D(α(p))} = ‖S_{D(α(q))} / S_{D(α(b₀))}‖`. -/
theorem heightEst_block_div_esymmNeg {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    {c : Fin (L + 1) → ℂ} (hc0 : c 0 ≠ 0) (hcL : c (Fin.last L) ≠ 0)
    {z : Fin (k (Fin.last L)) → ℂ} (hz : IsRootEnumeration (sparsePoly k c) z)
    {b₀ q : Fin (heightIdxLen k c + 1)} (hbq : b₀.1 ≤ q.1) :
    (∏ p : Fin (heightIdxLen k c), if b₀.1 ≤ p.1 ∧ p.1 < q.1 then
        heightEst k c p ^ (cumGapDeg k (heightIdx k c p.succ) -
          cumGapDeg k (heightIdx k c p.castSucc)) else 1) =
      ‖esymmNeg (Finset.univ.val.map z) (cumGapDeg k (heightIdx k c q)) /
        esymmNeg (Finset.univ.val.map z) (cumGapDeg k (heightIdx k c b₀))‖ := by
  have hsp := prod_ite_lt_split (fun p : Fin (heightIdxLen k c) ↦
    heightEst k c p ^ (cumGapDeg k (heightIdx k c p.succ) -
      cumGapDeg k (heightIdx k c p.castSucc))) hbq
  rw [prod_heightEst_pow_eq hk hc0 hcL q, prod_heightEst_pow_eq hk hc0 hcL b₀] at hsp
  have hc_b0 := coeff_heightIdx_ne_zero hk hc0 hcL b₀
  have hmul : ‖c ⟨L - heightIdx k c q, by have := heightIdx_le k c q; omega⟩ / c (Fin.last L)‖ =
      ‖c ⟨L - heightIdx k c b₀, by have := heightIdx_le k c b₀; omega⟩ / c (Fin.last L)‖ *
      ‖c ⟨L - heightIdx k c q, by have := heightIdx_le k c q; omega⟩ /
        c ⟨L - heightIdx k c b₀, by have := heightIdx_le k c b₀; omega⟩‖ := by
    rw [← norm_mul, mul_comm, div_mul_div_cancel₀ hc_b0]
  rw [hmul] at hsp
  have hpos : 0 < ‖c ⟨L - heightIdx k c b₀, by have := heightIdx_le k c b₀; omega⟩ /
      c (Fin.last L)‖ := norm_pos_iff.mpr (div_ne_zero hc_b0 hcL)
  rw [← mul_left_cancel₀ hpos.ne' hsp, esymmNeg_cumGapDeg_eq_div hk hcL hz (heightIdx_le k c q),
    esymmNeg_cumGapDeg_eq_div hk hcL hz (heightIdx_le k c b₀), div_div_div_cancel_right₀ hcL]

/-- Upper bound on a telescoping block product when every `heightEst k c p ≤ B` on `[b₀, q)`. -/
theorem heightEst_block_le_pow {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    {c : Fin (L + 1) → ℂ} {b₀ q : Fin (heightIdxLen k c + 1)} (hbq : b₀.1 ≤ q.1) {B : ℝ}
    (hB : ∀ p : Fin (heightIdxLen k c), b₀.1 ≤ p.1 → p.1 < q.1 → heightEst k c p ≤ B) :
    (∏ p : Fin (heightIdxLen k c), if b₀.1 ≤ p.1 ∧ p.1 < q.1 then
        heightEst k c p ^ (cumGapDeg k (heightIdx k c p.succ) -
          cumGapDeg k (heightIdx k c p.castSucc)) else 1) ≤
      B ^ (cumGapDeg k (heightIdx k c q) - cumGapDeg k (heightIdx k c b₀)) := by
  have hexp := sum_ite_sub_range (fun x ↦ cumGapDeg k (heightIdx k c x))
    ((cumGapDeg_monotone hk.monotone).comp (heightIdx_strictMono k c).monotone) hbq
    (Nat.lt_succ_iff.mp q.isLt)
  rw [show (⟨q.1, _⟩ : Fin _) = q from Fin.ext rfl,
    show (⟨b₀.1, _⟩ : Fin _) = b₀ from Fin.ext rfl] at hexp
  rw [← hexp, ← prod_ite_pow_one Finset.univ (fun p : Fin _ ↦ b₀.1 ≤ p.1 ∧ p.1 < q.1)]
  exact Finset.prod_le_prod₀ (fun p _ ↦ by
      split_ifs <;> [exact pow_nonneg (heightEst_nonneg k c p) _; exact zero_le_one])
    fun p _ ↦ by split_ifs with hp <;>
      [exact pow_le_pow_left₀ (heightEst_nonneg k c p) (hB p hp.1 hp.2) _; exact le_rfl]

private lemma pow_le_heightEst_block {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    {c : Fin (L + 1) → ℂ} {b₀ q : Fin (heightIdxLen k c + 1)} (hbq : b₀.1 ≤ q.1)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ p : Fin (heightIdxLen k c), b₀.1 ≤ p.1 → p.1 < q.1 → B ≤ heightEst k c p) :
    B ^ (cumGapDeg k (heightIdx k c q) - cumGapDeg k (heightIdx k c b₀)) ≤
      (∏ p : Fin (heightIdxLen k c), if b₀.1 ≤ p.1 ∧ p.1 < q.1 then
        heightEst k c p ^ (cumGapDeg k (heightIdx k c p.succ) -
          cumGapDeg k (heightIdx k c p.castSucc)) else 1) := by
  have hexp := sum_ite_sub_range (fun x ↦ cumGapDeg k (heightIdx k c x))
    ((cumGapDeg_monotone hk.monotone).comp (heightIdx_strictMono k c).monotone) hbq
    (Nat.lt_succ_iff.mp q.isLt)
  rw [show (⟨q.1, _⟩ : Fin _) = q from Fin.ext rfl,
    show (⟨b₀.1, _⟩ : Fin _) = b₀ from Fin.ext rfl] at hexp
  rw [← hexp, ← prod_ite_pow_one Finset.univ (fun p : Fin _ ↦ b₀.1 ≤ p.1 ∧ p.1 < q.1)]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ by
      split_ifs <;> [exact pow_nonneg hB0 _; exact zero_le_one])
    fun p _ ↦ by split_ifs with hp <;> [exact pow_le_pow_left₀ hB0 (hB p hp.1 hp.2) _; exact le_rfl]

private lemma heightEst_tier_step_bounds {L s : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    (hk0 : k 0 = 0) {c : Fin (L + 1) → ℂ} (hc0 : c 0 ≠ 0) (hcL : c (Fin.last L) ≠ 0)
    {z : Fin (k (Fin.last L)) → ℂ} (hz : IsRootEnumeration (sparsePoly k c) z)
    (hanti : Antitone fun i ↦ ‖z i‖) {l : Fin s → ℕ} {M_in M_sep : ℝ}
    (hreg : IsTierRegime k z l M_in M_sep)
    (hM_big : heightEstUpperConst (k (Fin.last L)) M_in *
      heightEstLowerConst (k (Fin.last L)) M_in ^ k (Fin.last L) < M_sep)
    (r : Fin s) {b₀ : Fin (heightIdxLen k c + 1)} (hb₀_lt : b₀.1 < heightIdxLen k c)
    (hα_lo : heightIdx k c b₀ = tierPrefix l r.castSucc) :
    ∃ b₁ : Fin (heightIdxLen k c + 1), b₀ < b₁ ∧ heightIdx k c b₁ = tierPrefix l r.succ ∧
      ∀ b : Fin (heightIdxLen k c), b₀.1 ≤ b.1 → b.1 < b₁.1 →
        (1 / heightEstLowerConst (k (Fin.last L)) M_in) * tierRefHeight k z l r ≤
          heightEst k c b ∧
        heightEst k c b ≤ heightEstUpperConst (k (Fin.last L)) M_in * tierRefHeight k z l r := by
  let K := k (Fin.last L)
  set C₀ := heightEstUpperConst K M_in; set C₁ := heightEstLowerConst K M_in
  have hL1 : 1 ≤ L := hreg.s_pos.trans hreg.s_le
  have hK1 : 1 ≤ K := by
    have := hk (Fin.lt_def.mpr (by simp; omega) : (0 : Fin (L + 1)) < Fin.last L); omega
  have hsep := sep_ge_of_align_threshold hK1 hreg.one_le_in hM_big
  have hMin_pos : 0 < M_in := zero_lt_one.trans_le hreg.one_le_in
  have hsep_pos : 0 < M_sep := zero_lt_one.trans_le hreg.one_le_sep
  have hC₀_ge : 1 ≤ C₀ := one_le_heightEstUpperConst K hreg.one_le_in
  have hC₁_ge : 1 ≤ C₁ := one_le_heightEstLowerConst K hreg.one_le_in
  have hC₀_pos : 0 < C₀ := zero_lt_one.trans_le hC₀_ge
  have hC₁_pos : 0 < C₁ := zero_lt_one.trans_le hC₁_ge
  have hC₀_eq : C₀ = 2 * (2 : ℝ) ^ K * M_in ^ K := by
    dsimp [C₀]; rw [heightEstUpperConst_def, pow_succ']
  have hr_sum : tierPrefix l r.succ ≤ L := hreg.sum_l ▸ tierPrefix_le_last l r.succ
  have htp_lt : tierPrefix l r.castSucc < tierPrefix l r.succ := by
    rw [tierPrefix_succ]; have := hreg.l_pos r; omega
  have htp_le : tierPrefix l r.castSucc ≤ L := htp_lt.le.trans hr_sum
  have hh_pos : 0 < tierRefHeight k z l r := by
    have := hreg.l_pos r; rw [tierPrefix_succ] at hr_sum; rw [tierRefHeight_def]
    exact refHeight_pos hk hk0 hc0 hz (Nat.succ_pos _) (by omega)
  have hP0_pos := tierHeightProd_pos hk hk0 hc0 hz hreg r.castSucc
  have hS0_lo := le_norm_esymmNeg_tierPrefix hk hk0 hanti hreg hsep r.castSucc
  have hS0_hi := norm_esymmNeg_tierPrefix_le hk hanti hreg r.castSucc
  have hS0_pos : 0 < ‖esymmNeg (Finset.univ.val.map z) (cumGapDeg k (tierPrefix l r.castSucc))‖ :=
    lt_of_lt_of_le (by positivity) hS0_lo
  have hSr1_lo : (1 / 2 : ℝ) * (1 / M_in) ^ K * tierHeightProd k z l r.castSucc *
      tierRefHeight k z l r ^ tierDegree k l r ≤
      ‖esymmNeg (Finset.univ.val.map z) (cumGapDeg k (tierPrefix l r.succ))‖ := by
    have h := le_norm_esymmNeg_tierPrefix hk hk0 hanti hreg hsep r.succ
    rwa [tierHeightProd_succ, ← mul_assoc] at h
  have hC_ratio_le : ∀ j : ℕ, tierPrefix l r.castSucc < j → j ≤ L →
      heightStepRatio k c (tierPrefix l r.castSucc) j ≤ C₀ * tierRefHeight k z l r := by
    intro j hj_gt hj_le
    rw [heightStepRatio_le_iff_pow_le hk c hj_gt hj_le (by positivity),
      ← heightStepRatio_pow_eq hk c hj_gt hj_le,
      heightStepRatio_eq_div_esymmNeg hk hcL hz hj_gt hj_le, norm_div]
    have hnum_le : ‖esymmNeg (Finset.univ.val.map z) (cumGapDeg k j)‖ ≤
        (2 : ℝ) ^ K * tierHeightProd k z l r.castSucc *
          tierRefHeight k z l r ^ (cumGapDeg k j - cumGapDeg k (tierPrefix l r.castSucc)) := by
      by_cases hj_r : j ≤ tierPrefix l r.succ
      · exact norm_esymmNeg_cumGapDeg_le_of_tier hk hanti hreg r hj_gt.le hj_r
      · exact (norm_esymmNeg_cumGapDeg_le_of_gt_tierPrefix hk hanti hreg r (not_le.mp hj_r)
          hj_le).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (div_le_self (by positivity) hreg.one_le_sep) hP0_pos.le) (pow_nonneg hh_pos.le _))
    have hd1 := Nat.sub_pos_of_lt (cumGapDeg_strictMono hk htp_le hj_le hj_gt)
    refine (div_le_div₀ (by positivity) hnum_le (by positivity) hS0_lo).trans ?_
    rw [mul_pow, div_le_iff₀ (by positivity)]
    have hC₀_pow := le_self_pow₀ hC₀_ge
      (by omega : cumGapDeg k j - cumGapDeg k (tierPrefix l r.castSucc) ≠ 0)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₀_pow (by positivity))
      (by positivity)).trans_eq' ?_
    rw [hC₀_eq, one_div_pow]; field_simp [hMin_pos.ne']; rfl
  let b_f : Fin (heightIdxLen k c) := ⟨b₀.1, hb₀_lt⟩
  have hb₀_cast : b_f.castSucc = b₀ := Fin.ext rfl
  have hη₀_le : heightEst k c b_f ≤ C₀ * tierRefHeight k z l r := by
    rw [heightEst_def, hb₀_cast, hα_lo]
    exact hC_ratio_le _ (by
      rw [← hα_lo, ← hb₀_cast]; exact heightIdx_strictMono k c Fin.castSucc_lt_succ)
      (heightIdx_le k c b_f.succ)
  let S_pre := (Finset.univ : Finset (Fin (heightIdxLen k c))).filter fun q ↦
    b₀.1 ≤ q.1 ∧ heightIdx k c q.castSucc < tierPrefix l r.succ
  have hS_ne : S_pre.Nonempty := ⟨b_f, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, le_rfl, by rw [hb₀_cast, hα_lo]; exact htp_lt⟩⟩
  let q_max : Fin (heightIdxLen k c) := S_pre.max' hS_ne
  have hqm_mem := Finset.mem_filter.mp (S_pre.max'_mem hS_ne)
  have hqm_ge : b₀.1 ≤ q_max.1 := hqm_mem.2.1
  have hqm_lt : heightIdx k c q_max.castSucc < tierPrefix l r.succ := hqm_mem.2.2
  have hrange_le : ∀ q : Fin (heightIdxLen k c), b₀.1 ≤ q.1 → q.1 ≤ q_max.1 →
      heightIdx k c q.castSucc < tierPrefix l r.succ ∧
        heightEst k c q ≤ C₀ * tierRefHeight k z l r := fun q hqb hqq ↦ by
    refine ⟨((heightIdx_strictMono k c).monotone
      (Fin.castSucc_le_castSucc_iff.mpr hqq)).trans_lt hqm_lt, ?_⟩
    rcases eq_or_lt_of_le hqb with h0q | h0q
    · rw [show q = b_f from Fin.ext h0q.symm]; exact hη₀_le
    · exact (heightEst_strictAnti hk hc0 hcL (Fin.mk_lt_mk.mpr h0q)).le.trans hη₀_le
  have hS_qm_ge : ∀ q : Fin (heightIdxLen k c), b₀.1 ≤ q.1 → q.1 ≤ q_max.1 →
      (1 / C₁) * tierRefHeight k z l r ≤ heightEst k c q := fun q hqb hqq ↦ by
    have hq_lo : tierPrefix l r.castSucc ≤ heightIdx k c q.castSucc :=
      hα_lo ▸ (heightIdx_strictMono k c).monotone (Fin.le_def.mpr hqb)
    have hq_hi : heightIdx k c q.castSucc < tierPrefix l r.succ := (hrange_le q hqb hqq).1
    have hS_q_le : ‖esymmNeg (Finset.univ.val.map z) (cumGapDeg k (heightIdx k c q.castSucc)) /
        esymmNeg (Finset.univ.val.map z) (cumGapDeg k (tierPrefix l r.castSucc))‖ ≤
        (C₀ * tierRefHeight k z l r) ^
          (cumGapDeg k (heightIdx k c q.castSucc) - cumGapDeg k (tierPrefix l r.castSucc)) := by
      rw [← hα_lo, ← heightEst_block_div_esymmNeg hk hc0 hcL hz (by simpa using hqb)]
      exact heightEst_block_le_pow hk (by simpa using hqb) fun p hp0 hpq ↦
        (hrange_le p hp0 (by simp only [Fin.val_castSucc] at hpq; omega)).2
    have hden_le : ‖esymmNeg (Finset.univ.val.map z) (cumGapDeg k (heightIdx k c q.castSucc))‖ ≤
        (2 : ℝ) ^ K * tierHeightProd k z l r.castSucc * (C₀ * tierRefHeight k z l r) ^
          (cumGapDeg k (heightIdx k c q.castSucc) - cumGapDeg k (tierPrefix l r.castSucc)) := by
      rw [show ‖esymmNeg (Finset.univ.val.map z) (cumGapDeg k (heightIdx k c q.castSucc))‖ =
          ‖esymmNeg (Finset.univ.val.map z) (cumGapDeg k (heightIdx k c q.castSucc)) /
            esymmNeg (Finset.univ.val.map z) (cumGapDeg k (tierPrefix l r.castSucc))‖ *
          ‖esymmNeg (Finset.univ.val.map z) (cumGapDeg k (tierPrefix l r.castSucc))‖ by
        rw [← norm_mul, div_mul_cancel₀ _ (norm_pos_iff.mp hS0_pos)]]
      exact (mul_le_mul hS_q_le hS0_hi (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hden_pos : 0 <
        ‖esymmNeg (Finset.univ.val.map z) (cumGapDeg k (heightIdx k c q.castSucc))‖ := by
      rw [esymmNeg_cumGapDeg_eq_div hk hcL hz (heightIdx_le k c q.castSucc)]
      exact norm_pos_iff.mpr (div_ne_zero (coeff_heightIdx_ne_zero hk hc0 hcL q.castSucc) hcL)
    refine le_trans ?_ (le_heightEst k c q hq_hi hr_sum)
    rw [le_heightStepRatio_iff_pow_le hk c hq_hi hr_sum (by positivity),
      ← heightStepRatio_pow_eq hk c hq_hi hr_sum,
      heightStepRatio_eq_div_esymmNeg hk hcL hz hq_hi hr_sum, norm_div]
    refine le_trans ?_ (div_le_div₀ (by positivity) hSr1_lo hden_pos hden_le)
    rw [le_div_iff₀ (by positivity), mul_pow, mul_pow]
    set d₁ := cumGapDeg k (heightIdx k c q.castSucc) - cumGapDeg k (tierPrefix l r.castSucc)
    set d₂ := cumGapDeg k (tierPrefix l r.succ) - cumGapDeg k (heightIdx k c q.castSucc)
    have hd₁_le : d₁ ≤ K :=
      Nat.sub_le_of_le_add ((cumGapDeg_le_last k _).trans (Nat.le_add_right _ _))
    have hd₂_pos : 1 ≤ d₂ :=
      Nat.sub_pos_of_lt (cumGapDeg_strictMono hk (heightIdx_le k c q.castSucc) hr_sum hq_hi)
    have hD_add : d₁ + d₂ = tierDegree k l r := by
      have := cumGapDeg_monotone hk.monotone hq_lo; have := cumGapDeg_monotone hk.monotone hq_hi.le
      rw [tierDegree_def]; dsimp [d₁, d₂]; omega
    have hC_bound : (1 / C₁) ^ d₂ * C₀ ^ d₁ * (2 : ℝ) ^ K ≤ (1 / 2 : ℝ) * (1 / M_in) ^ K := by
      have h1 : (1 / C₁) ^ d₂ ≤ 1 / C₁ := by
        simpa using pow_le_pow_of_le_one (by positivity) (div_le_one_of_le₀ hC₁_ge hC₁_pos.le)
          hd₂_pos
      refine (mul_le_mul_of_nonneg_right (mul_le_mul h1 (pow_le_pow_right₀ hC₀_ge hd₁_le)
        (by positivity) (by positivity)) (by positivity)).trans_eq ?_
      have hC₁_eq : C₁ = C₀ * C₀ ^ K := by dsimp [C₁]; rw [heightEstLowerConst_def, pow_succ']
      rw [hC₁_eq, one_div_pow]; field_simp [hC₀_pos.ne', hMin_pos.ne']; rw [hC₀_eq]; ring
    calc (1 / C₁) ^ d₂ * tierRefHeight k z l r ^ d₂ *
          ((2 : ℝ) ^ K * tierHeightProd k z l r.castSucc * (C₀ ^ d₁ * tierRefHeight k z l r ^ d₁))
        = ((1 / C₁) ^ d₂ * C₀ ^ d₁ * (2 : ℝ) ^ K) * tierHeightProd k z l r.castSucc *
            (tierRefHeight k z l r ^ d₁ * tierRefHeight k z l r ^ d₂) := by ring
      _ = ((1 / C₁) ^ d₂ * C₀ ^ d₁ * (2 : ℝ) ^ K) * tierHeightProd k z l r.castSucc *
            tierRefHeight k z l r ^ tierDegree k l r := by rw [← pow_add, hD_add]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_bound hP0_pos.le)
            (by positivity)
  have hqm_succ_eq : heightIdx k c q_max.succ = tierPrefix l r.succ := by
    by_contra hne
    have hge_succ : tierPrefix l r.succ ≤ heightIdx k c q_max.succ := by
      by_contra hlt_succ
      have hqm_succ_lt : q_max.1 + 1 < heightIdxLen k c := by
        by_contra hge_len
        have heq_len : q_max.succ = Fin.last (heightIdxLen k c) := Fin.ext (by simp; omega)
        rw [heq_len, heightIdx_last] at hlt_succ; omega
      let q' : Fin (heightIdxLen k c) := ⟨q_max.1 + 1, hqm_succ_lt⟩
      have hle' := S_pre.le_max' q' (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by dsimp [q']; omega, by simpa [q'] using not_le.mp hlt_succ⟩)
      change q'.1 ≤ q_max.1 at hle'; dsimp [q'] at hle'; omega
    have hgt_succ := lt_of_le_of_ne hge_succ (Ne.symm hne)
    set u := heightIdx k c q_max.castSucc; set j := heightIdx k c q_max.succ
    set d₁ := cumGapDeg k u - cumGapDeg k (tierPrefix l r.castSucc)
    set d₂ := cumGapDeg k j - cumGapDeg k u
    have hD_add : d₁ + d₂ = cumGapDeg k j - cumGapDeg k (tierPrefix l r.castSucc) := by
      have hle_u : tierPrefix l r.castSucc ≤ u :=
        hα_lo ▸ (heightIdx_strictMono k c).monotone (Fin.le_def.mpr hqm_ge : b₀ ≤ q_max.castSucc)
      have h1 := cumGapDeg_monotone hk.monotone hle_u
      have h2 := cumGapDeg_monotone hk.monotone
        (heightIdx_strictMono k c (Fin.castSucc_lt_succ (i := q_max))).le
      dsimp [d₁, d₂]; rw [add_comm]; exact Nat.sub_add_sub_cancel h2 h1
    have hD_le : d₁ + d₂ ≤ K := hD_add ▸ Nat.sub_le_of_le_add
      ((cumGapDeg_le_last k _).trans (Nat.le_add_right _ _))
    have hS_u_ge : (1 / 2 : ℝ) * (1 / M_in) ^ K * tierHeightProd k z l r.castSucc *
        ((1 / C₁) * tierRefHeight k z l r) ^ d₁ ≤
        ‖esymmNeg (Finset.univ.val.map z) (cumGapDeg k u)‖ := by
      have hblk : ((1 / C₁) * tierRefHeight k z l r) ^ d₁ ≤
          ‖esymmNeg (Finset.univ.val.map z) (cumGapDeg k u) /
            esymmNeg (Finset.univ.val.map z) (cumGapDeg k (tierPrefix l r.castSucc))‖ := by
        dsimp only [d₁, u]
        rw [← hα_lo, ← heightEst_block_div_esymmNeg hk hc0 hcL hz (q := q_max.castSucc)
          (by simpa using hqm_ge)]
        exact pow_le_heightEst_block hk (q := q_max.castSucc) (by simpa using hqm_ge)
          (by positivity) fun p hp0 hpq ↦
            hS_qm_ge p hp0 (by simp only [Fin.val_castSucc] at hpq; omega)
      rw [show ‖esymmNeg (Finset.univ.val.map z) (cumGapDeg k u)‖ =
          ‖esymmNeg (Finset.univ.val.map z) (cumGapDeg k u) /
            esymmNeg (Finset.univ.val.map z) (cumGapDeg k (tierPrefix l r.castSucc))‖ *
          ‖esymmNeg (Finset.univ.val.map z) (cumGapDeg k (tierPrefix l r.castSucc))‖ by
        rw [← norm_mul, div_mul_cancel₀ _ (norm_pos_iff.mp hS0_pos)]]
      exact (mul_le_mul hblk hS0_lo (by positivity) (norm_nonneg _)).trans_eq' (by ring)
    have hpow_ge : ((1 / C₁) * tierRefHeight k z l r) ^ d₂ ≤
        ‖esymmNeg (Finset.univ.val.map z) (cumGapDeg k j)‖ /
          ‖esymmNeg (Finset.univ.val.map z) (cumGapDeg k u)‖ := by
      rw [← norm_div, ← heightStepRatio_eq_div_esymmNeg hk hcL hz
        (heightIdx_strictMono k c Fin.castSucc_lt_succ) (heightIdx_le k c q_max.succ)]
      exact pow_le_pow_left₀ (by positivity) (hS_qm_ge q_max hqm_ge le_rfl) d₂
    have hden_pos : 0 < ‖esymmNeg (Finset.univ.val.map z) (cumGapDeg k u)‖ := by
      rw [esymmNeg_cumGapDeg_eq_div hk hcL hz (heightIdx_le k c q_max.castSucc)]
      exact norm_pos_iff.mpr (div_ne_zero (coeff_heightIdx_ne_zero hk hc0 hcL q_max.castSucc) hcL)
    have hkey : ((1 / C₁) * tierRefHeight k z l r) ^ d₂ *
        ((1 / 2 : ℝ) * (1 / M_in) ^ K * tierHeightProd k z l r.castSucc *
          ((1 / C₁) * tierRefHeight k z l r) ^ d₁) ≤
        ((2 : ℝ) ^ K / M_sep) * tierHeightProd k z l r.castSucc *
          tierRefHeight k z l r ^ (d₁ + d₂) := by
      rw [hD_add]
      exact (mul_le_mul_of_nonneg_left hS_u_ge (by positivity)).trans
        (((le_div_iff₀ hden_pos).mp hpow_ge).trans
          (norm_esymmNeg_cumGapDeg_le_of_gt_tierPrefix hk hanti hreg r hgt_succ
            (heightIdx_le k c q_max.succ)))
    have hPh_pos : 0 < tierHeightProd k z l r.castSucc * tierRefHeight k z l r ^ (d₁ + d₂) := by
      positivity
    have h1 : (1 / C₁) ^ (d₁ + d₂) * ((1 / 2 : ℝ) * (1 / M_in) ^ K) ≤ (2 : ℝ) ^ K / M_sep :=
      le_of_mul_le_mul_right ((hkey.trans_eq (by ring)).trans_eq' (by
        rw [mul_pow, mul_pow, pow_add (1 / C₁), pow_add (tierRefHeight k z l r)]; ring)) hPh_pos
    rw [le_div_iff₀ hsep_pos] at h1
    have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 * M_in ^ K * C₁ ^ (d₁ + d₂))
    have hlhs : (1 / C₁) ^ (d₁ + d₂) * ((1 / 2 : ℝ) * (1 / M_in) ^ K) * M_sep *
        (2 * M_in ^ K * C₁ ^ (d₁ + d₂)) = M_sep := by
      rw [one_div_pow, one_div_pow]; field_simp [hC₁_pos.ne', hMin_pos.ne']
    have hrhs : (2 : ℝ) ^ K * (2 * M_in ^ K * C₁ ^ (d₁ + d₂)) = C₀ * C₁ ^ (d₁ + d₂) := by
      rw [hC₀_eq]; ring
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hC₁_ge hD_le) hC₀_pos.le]
  refine ⟨q_max.succ, Fin.lt_def.mpr (by simpa using hqm_ge), hqm_succ_eq, fun b hbb0 hbb1 ↦ ?_⟩
  have hble : b.1 ≤ q_max.1 := by simp only [Fin.val_succ] at hbb1; omega
  exact ⟨hS_qm_ge b hbb0 hble, (hrange_le b hbb0 hble).2⟩

/-- Alignment of the greedy height estimation procedure (,
, `main.tex:606--660`). -/
theorem heightEstProcedure {L s : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k) (hk0 : k 0 = 0)
    {c : Fin (L + 1) → ℂ} (hc0 : c 0 ≠ 0) (hcL : c (Fin.last L) ≠ 0)
    {z : Fin (k (Fin.last L)) → ℂ} (hz : IsRootEnumeration (sparsePoly k c) z)
    (hanti : Antitone fun i ↦ ‖z i‖) {l : Fin s → ℕ} {M_in M_sep : ℝ}
    (hreg : IsTierRegime k z l M_in M_sep)
    (hM_big : heightEstUpperConst (k (Fin.last L)) M_in *
      heightEstLowerConst (k (Fin.last L)) M_in ^ k (Fin.last L) < M_sep) :
    s ≤ heightIdxLen k c ∧ heightIdxLen k c ≤ L ∧
    ∃ β : Fin (s + 1) → Fin (heightIdxLen k c + 1),
      β 0 = 0 ∧ β (Fin.last s) = Fin.last (heightIdxLen k c) ∧ StrictMono β ∧
      (∀ r : Fin (s + 1), heightIdx k c (β r) = tierPrefix l r) ∧
      (∀ r : Fin s, ∀ b : Fin (heightIdxLen k c),
        (β r.castSucc).1 ≤ b.1 → b.1 < (β r.succ).1 →
          (1 / heightEstLowerConst (k (Fin.last L)) M_in) * tierRefHeight k z l r ≤
            heightEst k c b ∧
          heightEst k c b ≤ heightEstUpperConst (k (Fin.last L)) M_in * tierRefHeight k z l r) ∧
      (∀ r : Fin s, ∀ b : Fin (heightIdxLen k c),
        tierPrefix l r.castSucc < heightIdx k c b.succ →
        heightIdx k c b.succ ≤ tierPrefix l r.succ →
          (1 / heightEstLowerConst (k (Fin.last L)) M_in) * tierRefHeight k z l r ≤
            heightEst k c b ∧
          heightEst k c b ≤
            heightEstUpperConst (k (Fin.last L)) M_in * tierRefHeight k z l r) := by
  classical
  have hex : ∀ m (hm : m ≤ s), ∃ b : Fin (heightIdxLen k c + 1),
      heightIdx k c b = tierPrefix l ⟨m, Nat.lt_succ_of_le hm⟩ := fun m ↦ by
    induction m with
    | zero => intro _; exact ⟨0, by simp⟩
    | succ m ih =>
      intro hm; obtain ⟨b₀, hb₀⟩ := ih (Nat.le_of_succ_le hm)
      have hb₀_lt : b₀.1 < heightIdxLen k c := by
        have hlt_L : heightIdx k c b₀ < heightIdx k c (Fin.last (heightIdxLen k c)) := by
          rw [hb₀, heightIdx_last, ← hreg.sum_l, ← tierPrefix_last]
          exact tierPrefix_strictMono hreg.l_pos (Fin.lt_def.mpr (by simpa using hm))
        simpa [Fin.lt_def] using (heightIdx_strictMono k c).lt_iff_lt.mp hlt_L
      obtain ⟨b₁, _, hb₁, _⟩ := heightEst_tier_step_bounds hk hk0 hc0 hcL hz hanti hreg hM_big
        ⟨m, hm⟩ hb₀_lt hb₀
      exact ⟨b₁, hb₁⟩
  let β : Fin (s + 1) → Fin (heightIdxLen k c + 1) :=
    fun r ↦ Classical.choose (hex r.1 (Nat.lt_succ_iff.mp r.isLt))
  have hβ_eq : ∀ r : Fin (s + 1), heightIdx k c (β r) = tierPrefix l r := fun r ↦
    Classical.choose_spec (hex r.1 (Nat.lt_succ_iff.mp r.isLt))
  have hβ_strict : StrictMono β := fun _ _ hr ↦
    (heightIdx_strictMono k c).lt_iff_lt.mp (by
      rw [hβ_eq, hβ_eq]; exact tierPrefix_strictMono hreg.l_pos hr)
  have hβ0 : β 0 = 0 :=
    (heightIdx_strictMono k c).injective (by rw [hβ_eq, tierPrefix_zero, heightIdx_zero])
  have hβL : β (Fin.last s) = Fin.last (heightIdxLen k c) :=
    (heightIdx_strictMono k c).injective
      (by rw [hβ_eq, tierPrefix_last, hreg.sum_l, heightIdx_last])
  have hs_le : s ≤ heightIdxLen k c := by
    have := Fintype.card_le_of_injective β hβ_strict.injective; simp at this; omega
  have hcomp : ∀ r : Fin s, ∀ b : Fin (heightIdxLen k c),
      (β r.castSucc).1 ≤ b.1 → b.1 < (β r.succ).1 →
        (1 / heightEstLowerConst (k (Fin.last L)) M_in) * tierRefHeight k z l r ≤ heightEst k c b ∧
        heightEst k c b ≤ heightEstUpperConst (k (Fin.last L)) M_in * tierRefHeight k z l r := by
    intro r b hbl hbu
    have hb₀_lt : (β r.castSucc).1 < heightIdxLen k c := by
      have := hβ_strict (Fin.castSucc_lt_succ (i := r)); have := (β r.succ).isLt; omega
    obtain ⟨b₁, _, hb₁, hbd⟩ := heightEst_tier_step_bounds hk hk0 hc0 hcL hz hanti hreg hM_big r
      hb₀_lt (hβ_eq r.castSucc)
    have hb₁_eq : b₁ = β r.succ :=
      (heightIdx_strictMono k c).injective (hb₁.trans (hβ_eq r.succ).symm)
    exact hbd b hbl (hb₁_eq ▸ hbu)
  refine ⟨hs_le, heightIdxLen_le k c, β, hβ0, hβL, hβ_strict, hβ_eq, hcomp, fun r b hlo hhi ↦ ?_⟩
  have h1 : β r.castSucc < b.succ := (heightIdx_strictMono k c).lt_iff_lt.mp (by rwa [hβ_eq])
  have h2 : b.succ ≤ β r.succ := (heightIdx_strictMono k c).le_iff_le.mp (by rwa [hβ_eq])
  exact hcomp r b (by simp only [Fin.lt_def, Fin.val_succ] at h1; omega)
    (by simp only [Fin.le_def, Fin.val_succ] at h2; omega)

/-- Unconditional height-procedure alignment for any growth function `G` majorizing the tier
existence and alignment thresholds. -/
theorem heightEstProcedure_of_growth {L : ℕ} (hL : 1 ≤ L) {k : Fin (L + 1) → ℕ}
    (hk : StrictMono k) (hk0 : k 0 = 0) {G : ℝ → ℝ}
    (hG_ge : ∀ x ≥ 1, max x ((2 : ℝ) ^ (k (Fin.last L)) ^ 2) ≤ G x)
    (hG_align : ∀ x ≥ 1, heightEstUpperConst (k (Fin.last L)) x *
      heightEstLowerConst (k (Fin.last L)) x ^ k (Fin.last L) < G x)
    {c : Fin (L + 1) → ℂ} (hc0 : c 0 ≠ 0) (hcL : c (Fin.last L) ≠ 0)
    {z : Fin (k (Fin.last L)) → ℂ} (hz : IsRootEnumeration (sparsePoly k c) z)
    (hanti : Antitone fun i ↦ ‖z i‖) :
    ∃ (s : ℕ) (l : Fin s → ℕ) (m : Fin L),
      let M_loc := tierScaleSeq L (k (Fin.last L)) G m.castSucc ^ L *
        tierScaleSeq L (k (Fin.last L)) G 0
      1 ≤ M_loc ∧ M_loc ≤ tierScaleSeq L (k (Fin.last L)) G (Fin.last L) ∧
      IsTierRegime k z l M_loc (G M_loc) ∧ s ≤ heightIdxLen k c ∧ heightIdxLen k c ≤ L ∧
      ∃ β : Fin (s + 1) → Fin (heightIdxLen k c + 1),
        β 0 = 0 ∧ β (Fin.last s) = Fin.last (heightIdxLen k c) ∧ StrictMono β ∧
        (∀ r : Fin (s + 1), heightIdx k c (β r) = tierPrefix l r) ∧
        (∀ r : Fin s, ∀ b : Fin (heightIdxLen k c),
          (β r.castSucc).1 ≤ b.1 → b.1 < (β r.succ).1 →
            (1 / heightEstLowerConst (k (Fin.last L)) M_loc) * tierRefHeight k z l r ≤
              heightEst k c b ∧
            heightEst k c b ≤
              heightEstUpperConst (k (Fin.last L)) M_loc * tierRefHeight k z l r) := by
  obtain ⟨s, l, m, hreg⟩ := exists_isTierRegime_of_growth hL hk hk0 hc0 hcL hz hanti hG_ge
  let M_loc := tierScaleSeq L (k (Fin.last L)) G m.castSucc ^ L *
    tierScaleSeq L (k (Fin.last L)) G 0
  obtain ⟨hs_le, ha_le, β, hβ0, hβL, hβs, hβeq, hcomp, _⟩ :=
    heightEstProcedure hk hk0 hc0 hcL hz hanti hreg (hG_align M_loc hreg.one_le_in)
  exact ⟨s, l, m, hreg.one_le_in, tierScaleSeq_in_le_last hL (k (Fin.last L)) hG_ge m,
    hreg, hs_le, ha_le, β, hβ0, hβL, hβs, hβeq, hcomp⟩

/-- Unconditional height-procedure theorem. -/
theorem heightEstProcedure_exists {L : ℕ} (hL : 1 ≤ L) {k : Fin (L + 1) → ℕ}
    (hk : StrictMono k) (hk0 : k 0 = 0) {S : ℝ} (hS : 1 ≤ S) :
    ∃ M_in ≥ 1,
      ∀ {c : Fin (L + 1) → ℂ}, c 0 ≠ 0 → c (Fin.last L) ≠ 0 →
        ∀ {z : Fin (k (Fin.last L)) → ℂ},
          IsRootEnumeration (sparsePoly k c) z → Antitone (fun i ↦ ‖z i‖) →
          ∃ (s : ℕ) (l : Fin s → ℕ) (β : Fin (s + 1) → Fin (heightIdxLen k c + 1)),
            IsTierRegime k z l M_in S ∧ s ≤ heightIdxLen k c ∧ heightIdxLen k c ≤ L ∧
            β 0 = 0 ∧ β (Fin.last s) = Fin.last (heightIdxLen k c) ∧ StrictMono β ∧
            (∀ r : Fin (s + 1), heightIdx k c (β r) = tierPrefix l r) ∧
            (∀ r : Fin s, ∀ b : Fin (heightIdxLen k c),
              (β r.castSucc).1 ≤ b.1 → b.1 < (β r.succ).1 →
                (1 / heightEstLowerConst (k (Fin.last L)) M_in) * tierRefHeight k z l r ≤
                  heightEst k c b ∧
                heightEst k c b ≤
                  heightEstUpperConst (k (Fin.last L)) M_in * tierRefHeight k z l r) := by
  let K := k (Fin.last L)
  let G : ℝ → ℝ := fun x ↦ max (max x ((2 : ℝ) ^ K ^ 2))
    (max (S * x) (heightEstUpperConst K x * heightEstLowerConst K x ^ K + 1))
  have hG_ge : ∀ x ≥ 1, max x ((2 : ℝ) ^ K ^ 2) ≤ G x := fun _ _ ↦ le_max_left _ _
  have hG_align : ∀ x ≥ 1, heightEstUpperConst K x * heightEstLowerConst K x ^ K < G x :=
    fun x _ ↦ lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨tierScaleSeq L K G (Fin.last L), one_le_tierScaleSeq L K hG_ge (Fin.last L),
    fun {c} hc0 hcL {z} hz hanti ↦ ?_⟩
  obtain ⟨s, l, m, hM1, hM_le, hreg, hs_le, ha_le, β, hβ0, hβL, hβs, hβeq, hcomp⟩ :=
    heightEstProcedure_of_growth hL hk hk0 hG_ge hG_align hc0 hcL hz hanti
  let M_loc := tierScaleSeq L K G m.castSucc ^ L * tierScaleSeq L K G 0
  have hS_le : S ≤ G M_loc := (le_mul_of_one_le_right (zero_le_one.trans hS) hM1).trans
    ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨s, l, β, hreg.mono_bounds hM_le hS hS_le, hs_le, ha_le, hβ0, hβL, hβs, hβeq,
    fun r b hlo hhi ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hcomp r b hlo hhi
  exact ⟨(mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le
      (zero_lt_one.trans_le (one_le_heightEstLowerConst K hM1))
      (heightEstLowerConst_mono K (zero_le_one.trans hM1) hM_le))
      (tierRefHeight_nonneg k z l r)).trans h1,
    h2.trans (mul_le_mul_of_nonneg_right (heightEstUpperConst_mono K (zero_le_one.trans hM1) hM_le)
      (tierRefHeight_nonneg k z l r))⟩

end HeightProcedureAlignment

end Papers.arxiv_2204_05046
