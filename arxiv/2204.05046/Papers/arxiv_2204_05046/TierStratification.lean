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

public import Papers.arxiv_2204_05046.SparsePolyDefs

import Mathlib.Data.Finset.Sort

/-!
# Tier Stratification and Within-Tier Symmetric Equations

Section 4 (, `main.tex` L262--337) of `arXiv:2204.05046`: cancellation
comparability, tier stratification and
`IsTierRegime` existence (, , `tierScaleSeq`,
`exists_isTierRegime_of_growth`), and within-tier symmetric equations
(, `norm_esymmNeg_tierRoots_sub_tierSymmTarget_le`,
`norm_esymmNeg_tierRoots_le_of_notMem`). Source discrepancies: none.
-/

public section

namespace Papers.arxiv_2204_05046

open Finset Polynomial

section CancellationComparability

/-- If `S_j(z) = 0` for norm-antitone `z : Fin n → ℂ` (`1 ≤ j < n`), then
`‖z_{j - 1}‖ ≤ binom(n, j) * ‖z_j‖`. -/
theorem norm_root_le_choose_mul_succ_of_esymmNeg_eq_zero {n : ℕ} {z : Fin n → ℂ}
    (hz : Antitone fun i ↦ ‖z i‖) {j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n)
    (hzero : esymmNeg (Finset.univ.val.map z) j = 0) :
    ‖z ⟨j - 1, by omega⟩‖ ≤ (n.choose j : ℝ) * ‖z ⟨j, hjn⟩‖ := by
  rcases j with _ | m; · omega
  change ‖z ⟨m, by omega⟩‖ ≤ (n.choose (m + 1) : ℝ) * ‖z ⟨m + 1, hjn⟩‖
  have hsub := norm_esymmNeg_sub_prod_le_of_antitone hz hjn
  rw [hzero, zero_sub, norm_neg, norm_prod] at hsub
  simp only [norm_neg, Fin.prod_univ_castSucc] at hsub
  change (∏ r : Fin m, ‖z (Fin.castLE (by omega) r)‖) * ‖z ⟨m, by omega⟩‖ ≤
    ((n.choose (m + 1) : ℝ) - 1) *
      ((∏ r : Fin m, ‖z (Fin.castLE (by omega) r)‖) * ‖z ⟨m + 1, hjn⟩‖) at hsub
  by_cases hzm : ‖z ⟨m, by omega⟩‖ = 0; · rw [hzm]; positivity
  have hP_pos : 0 < ∏ r : Fin m, ‖z (Fin.castLE (by omega) r)‖ := Finset.prod_pos fun r _ ↦
    lt_of_lt_of_le (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzm))
      (hz (Fin.mk_le_mk.mpr r.isLt.le))
  exact le_of_mul_le_mul_left
    (by nlinarith [mul_nonneg hP_pos.le (norm_nonneg (z ⟨m + 1, hjn⟩))]) hP_pos

private lemma norm_root_le_two_pow_mul_of_mem_tranche {L : ℕ} {k : Fin (L + 1) → ℕ}
    (hk : StrictMono k) {c : Fin (L + 1) → ℂ} (hcL : c (Fin.last L) ≠ 0)
    {z : Fin (k (Fin.last L)) → ℂ} (hz : IsRootEnumeration (sparsePoly k c) z)
    (hanti : Antitone fun i ↦ ‖z i‖) {r : ℕ} (hr1 : 1 ≤ r) (hrL : r ≤ L) :
    ∀ d (a b : Fin (k (Fin.last L))), b.1 - a.1 = d → cumGapDeg k (r - 1) ≤ a.1 →
      a.1 ≤ b.1 → b.1 < cumGapDeg k r → ‖z a‖ ≤ ((2 : ℝ) ^ k (Fin.last L)) ^ d * ‖z b‖
  | 0, a, b, _, _, hab, _ => by have : a = b := Fin.ext (by omega); subst this; simp
  | d + 1, a, b, hd, ha, hab, hb => by
    let a' : Fin (k (Fin.last L)) := ⟨a.1 + 1, by omega⟩
    have ha1 : a.1 + 1 ≤ k (Fin.last L) := by have := cumGapDeg_le_last k r; omega
    have hnot : a.1 + 1 ∉ criticalIndexSet k := fun hmem ↦ by
      obtain ⟨p, _, hp⟩ := (mem_criticalIndexSet_iff k (a.1 + 1)).mp hmem
      rcases le_or_gt p (r - 1) with hpr | hpr
      · have := cumGapDeg_monotone hk.monotone hpr; omega
      · have := cumGapDeg_monotone hk.monotone (by omega : r ≤ p); omega
    have h1 : ‖z a‖ ≤ (2 : ℝ) ^ k (Fin.last L) * ‖z a'‖ := by
      have hstep := norm_root_le_choose_mul_succ_of_esymmNeg_eq_zero hanti (by omega)
        (by omega : a.1 + 1 < k (Fin.last L))
        (esymmNeg_eq_zero_of_notMem_criticalIndexSet hk hcL hz ha1 hnot)
      simpa [a'] using hstep.trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.choose_le_two_pow _ _) (norm_nonneg _))
    exact h1.trans <| (mul_le_mul_of_nonneg_left (norm_root_le_two_pow_mul_of_mem_tranche hk hcL
      hz hanti hr1 hrL d a' b (by dsimp [a']; omega) (by dsimp [a']; omega)
      (by dsimp [a']; omega) hb) (by positivity)).trans_eq (by rw [pow_succ']; ring)

/-- Within each tranche `cumGapDeg k (r - 1) ≤ i < cumGapDeg k r` (`1 ≤ r ≤ L`),
`refHeight k z r ≤ 2 ^ (k_L * gapDeg k r) * ‖z i‖`. -/
theorem refHeight_le_tranche_norm_mul {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    {c : Fin (L + 1) → ℂ} (hcL : c (Fin.last L) ≠ 0) {z : Fin (k (Fin.last L)) → ℂ}
    (hz : IsRootEnumeration (sparsePoly k c) z) (hanti : Antitone fun i ↦ ‖z i‖)
    {r : ℕ} (hr1 : 1 ≤ r) (hrL : r ≤ L) {i : Fin (k (Fin.last L))}
    (hi_lo : cumGapDeg k (r - 1) ≤ i.1) (hi_hi : i.1 < cumGapDeg k r) :
    refHeight k z r ≤ (2 : ℝ) ^ (k (Fin.last L) * gapDeg k r) * ‖z i‖ := by
  rw [refHeight_apply hk z hr1 hrL]
  have hsucc : cumGapDeg k r = cumGapDeg k (r - 1) + gapDeg k r := by
    simpa [show r - 1 + 1 = r by omega] using cumGapDeg_succ hk.monotone (j := r - 1) (by omega)
  exact (norm_root_le_two_pow_mul_of_mem_tranche hk hcL hz hanti hr1 hrL
    (i.1 - cumGapDeg k (r - 1)) ⟨cumGapDeg k (r - 1), cumGapDeg_lt_last hk (by omega)⟩
    i rfl le_rfl hi_lo hi_hi).trans (mul_le_mul_of_nonneg_right
      (by rw [pow_mul]; exact pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by omega))
      (norm_nonneg _))

end CancellationComparability

section TierDefinitions

/-- Cumulative tier block count `L(r) = ∑_{i < r} l(i)`. -/
def tierPrefix {s : ℕ} (l : Fin s → ℕ) (r : Fin (s + 1)) : ℕ :=
  ∑ i : Fin s, if i.1 < r.1 then l i else 0
theorem tierPrefix_def {s : ℕ} (l : Fin s → ℕ) (r : Fin (s + 1)) :
    tierPrefix l r = ∑ i : Fin s, if i.1 < r.1 then l i else 0 := by rfl
@[simp] theorem tierPrefix_zero {s : ℕ} (l : Fin s → ℕ) : tierPrefix l 0 = 0 := by
  simp [tierPrefix_def]
theorem tierPrefix_succ {s : ℕ} (l : Fin s → ℕ) (r : Fin s) :
    tierPrefix l r.succ = tierPrefix l r.castSucc + l r := by
  rw [tierPrefix_def, tierPrefix_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ r),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ r), ite_eq_left_iff.mpr (by simp),
    ite_eq_right_iff.mpr (by simp), zero_add, add_comm]
  refine congrArg (· + l r) (Finset.sum_congr rfl fun i hi ↦ ?_)
  have := Fin.val_ne_of_ne (Finset.mem_erase.mp hi).1
  simp only [show i.1 < r.succ.1 ↔ i.1 < r.castSucc.1 by simp [Fin.val_succ]; omega]
@[simp] theorem tierPrefix_last {s : ℕ} (l : Fin s → ℕ) :
    tierPrefix l (Fin.last s) = ∑ i : Fin s, l i := by simp [tierPrefix_def]
theorem tierPrefix_monotone {s : ℕ} (l : Fin s → ℕ) : Monotone (tierPrefix l) := fun _ _ hab ↦
  Finset.sum_le_sum fun _ _ ↦ by
    split_ifs with h1 h2; exacts [le_rfl, absurd (lt_of_lt_of_le h1 hab) h2, by omega, le_rfl]
theorem tierPrefix_strictMono {s : ℕ} {l : Fin s → ℕ} (hl : ∀ r, 1 ≤ l r) :
    StrictMono (tierPrefix l) :=
  Fin.strictMono_iff_lt_succ.mpr fun r ↦ by rw [tierPrefix_succ]; have := hl r; omega
theorem tierPrefix_le_last {s : ℕ} (l : Fin s → ℕ) (r : Fin (s + 1)) :
    tierPrefix l r ≤ ∑ i : Fin s, l i := by simpa using tierPrefix_monotone l (Fin.le_last r)

private lemma refHeight_nonneg {L : ℕ} (k : Fin (L + 1) → ℕ) (z : Fin (k (Fin.last L)) → ℂ)
    (j : ℕ) : 0 ≤ refHeight k z j := by rw [refHeight_def]; split_ifs <;> positivity

section TierIdxOps
variable {L s : ℕ} (k : Fin (L + 1) → ℕ) (z : Fin (k (Fin.last L)) → ℂ)
  (l : Fin s → ℕ) (r : Fin s)

/-- Index set of roots in tier `r`, `[D(L(r)), D(L(r + 1)))`. -/
def tierRootIdxSet : Finset (Fin (k (Fin.last L))) := Finset.univ.filter fun i ↦
  cumGapDeg k (tierPrefix l r.castSucc) ≤ i.1 ∧ i.1 < cumGapDeg k (tierPrefix l r.succ)
theorem tierRootIdxSet_def : tierRootIdxSet k l r = Finset.univ.filter (fun i ↦
    cumGapDeg k (tierPrefix l r.castSucc) ≤ i.1 ∧
      i.1 < cumGapDeg k (tierPrefix l r.succ)) := by rfl
@[simp] theorem mem_tierRootIdxSet_iff (i : Fin (k (Fin.last L))) :
    i ∈ tierRootIdxSet k l r ↔ cumGapDeg k (tierPrefix l r.castSucc) ≤ i.1 ∧
      i.1 < cumGapDeg k (tierPrefix l r.succ) := by simp [tierRootIdxSet_def]

/-- Index set of all roots in strictly higher tiers `q < r`, `[0, D(L(r)))`. -/
def higherTierIdxSet : Finset (Fin (k (Fin.last L))) :=
  Finset.univ.filter fun i ↦ i.1 < cumGapDeg k (tierPrefix l r.castSucc)
theorem higherTierIdxSet_def : higherTierIdxSet k l r =
    Finset.univ.filter fun i ↦ i.1 < cumGapDeg k (tierPrefix l r.castSucc) := by rfl
@[simp] theorem mem_higherTierIdxSet_iff (i : Fin (k (Fin.last L))) :
    i ∈ higherTierIdxSet k l r ↔ i.1 < cumGapDeg k (tierPrefix l r.castSucc) := by
  simp [higherTierIdxSet_def]
theorem disjoint_higherTierIdxSet_tierRootIdxSet :
    Disjoint (higherTierIdxSet k l r) (tierRootIdxSet k l r) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt ((mem_higherTierIdxSet_iff k l r _).mp h1)
    ((mem_tierRootIdxSet_iff k l r _).mp h2).1
private lemma higherTierIdxSet_eq_image : higherTierIdxSet k l r =
    (Finset.univ : Finset (Fin (cumGapDeg k (tierPrefix l r.castSucc)))).image
      (Fin.castLE (cumGapDeg_le_last k _)) := by
  ext i; simp only [mem_higherTierIdxSet_iff, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨q, hq⟩ ↦ hq ▸ q.isLt⟩
theorem card_higherTierIdxSet :
    (higherTierIdxSet k l r).card = cumGapDeg k (tierPrefix l r.castSucc) := by
  rw [higherTierIdxSet_eq_image, Finset.card_image_of_injective _ (Fin.castLE_injective _),
    Finset.card_fin]

/-- Multiset of roots in tier `r`. -/
def tierRoots : Multiset ℂ := (tierRootIdxSet k l r).val.map z
theorem tierRoots_def : tierRoots k z l r = (tierRootIdxSet k l r).val.map z := by rfl

/-- Multiset of roots in higher tiers `1, …, r - 1`. -/
def higherTierRoots : Multiset ℂ := (higherTierIdxSet k l r).val.map z
theorem higherTierRoots_def :
    higherTierRoots k z l r = (higherTierIdxSet k l r).val.map z := by rfl
theorem card_higherTierRoots :
    (higherTierRoots k z l r).card = cumGapDeg k (tierPrefix l r.castSucc) := by
  rw [higherTierRoots_def, Multiset.card_map, Finset.card_val, card_higherTierIdxSet]

/-- Reference height `h(T_r) = h_{L(r - 1) + 1}` for tier `r`. -/
noncomputable def tierRefHeight : ℝ := refHeight k z (tierPrefix l r.castSucc + 1)
theorem tierRefHeight_def :
    tierRefHeight k z l r = refHeight k z (tierPrefix l r.castSucc + 1) := by rfl
theorem tierRefHeight_nonneg : 0 ≤ tierRefHeight k z l r := refHeight_nonneg k z _

/-- Degree (number of roots) of tier `r`: `D(L(r)) - D(L(r - 1))`. -/
def tierDegree : ℕ := cumGapDeg k (tierPrefix l r.succ) - cumGapDeg k (tierPrefix l r.castSucc)
theorem tierDegree_def : tierDegree k l r =
    cumGapDeg k (tierPrefix l r.succ) - cumGapDeg k (tierPrefix l r.castSucc) := by rfl
theorem card_tierRoots : (tierRoots k z l r).card = tierDegree k l r := by
  have himg : (tierRootIdxSet k l r).image Fin.val =
      Finset.Ico (cumGapDeg k (tierPrefix l r.castSucc)) (cumGapDeg k (tierPrefix l r.succ)) := by
    have := cumGapDeg_le_last k (tierPrefix l r.succ)
    ext m; simp only [Finset.mem_image, mem_tierRootIdxSet_iff, Finset.mem_Ico]
    exact ⟨fun ⟨_, hi, him⟩ ↦ him ▸ hi, fun hm ↦ ⟨⟨m, by omega⟩, hm, rfl⟩⟩
  rw [tierRoots_def, Multiset.card_map, Finset.card_val,
    ← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico, tierDegree_def]

/-- Distinguished gap degrees `d_{L(r - 1) + j}` inside tier `r`. -/
def tierGapDeg (j : ℕ) : ℕ := gapDeg k (tierPrefix l r.castSucc + j)
theorem tierGapDeg_def (j : ℕ) :
    tierGapDeg k l r j = gapDeg k (tierPrefix l r.castSucc + j) := by rfl

/-- Cumulative gap degrees `D_{L(r - 1) + j} - D_{L(r - 1)}` inside tier `r`. -/
def tierCumGapDeg (j : ℕ) : ℕ :=
  cumGapDeg k (tierPrefix l r.castSucc + j) - cumGapDeg k (tierPrefix l r.castSucc)
theorem tierCumGapDeg_def (j : ℕ) : tierCumGapDeg k l r j =
    cumGapDeg k (tierPrefix l r.castSucc + j) - cumGapDeg k (tierPrefix l r.castSucc) := by rfl
@[simp] theorem tierCumGapDeg_zero : tierCumGapDeg k l r 0 = 0 := by simp [tierCumGapDeg_def]
theorem tierCumGapDeg_last : tierCumGapDeg k l r (l r) = tierDegree k l r := by
  rw [tierCumGapDeg_def, ← tierPrefix_succ, tierDegree_def]

/-- Set of distinguished critical indices `D(T_r)` for tier `r`. -/
def tierCriticalIndexSet : Finset ℕ := (Finset.range (l r + 1)).image (tierCumGapDeg k l r)
theorem tierCriticalIndexSet_def :
    tierCriticalIndexSet k l r = (Finset.range (l r + 1)).image (tierCumGapDeg k l r) := by rfl
theorem mem_tierCriticalIndexSet_iff (j : ℕ) :
    j ∈ tierCriticalIndexSet k l r ↔ ∃ m ≤ l r, tierCumGapDeg k l r m = j := by
  simp [tierCriticalIndexSet_def]
@[simp] theorem zero_mem_tierCriticalIndexSet : 0 ∈ tierCriticalIndexSet k l r :=
  (mem_tierCriticalIndexSet_iff k l r 0).mpr ⟨0, Nat.zero_le _, tierCumGapDeg_zero k l r⟩

end TierIdxOps

theorem tierCumGapDeg_succ {L s : ℕ} {k : Fin (L + 1) → ℕ} (hk : Monotone k) {l : Fin s → ℕ}
    {r : Fin s} (hsum : tierPrefix l r.succ ≤ L) {j : ℕ} (hj : j < l r) :
    tierCumGapDeg k l r (j + 1) = tierCumGapDeg k l r j + tierGapDeg k l r (j + 1) := by
  have := cumGapDeg_monotone hk (Nat.le_add_right (tierPrefix l r.castSucc) j)
  rw [tierCumGapDeg_def, tierCumGapDeg_def, tierGapDeg_def, ← add_assoc,
    cumGapDeg_succ hk (by rw [tierPrefix_succ] at hsum; omega)]; omega

theorem mem_tierCriticalIndexSet_iff_add_mem_criticalIndexSet {L s : ℕ} {k : Fin (L + 1) → ℕ}
    (hk : StrictMono k) {l : Fin s → ℕ} {r : Fin s} (hsum : tierPrefix l r.succ ≤ L)
    {j : ℕ} (hj : j ≤ tierDegree k l r) : j ∈ tierCriticalIndexSet k l r ↔
      cumGapDeg k (tierPrefix l r.castSucc) + j ∈ criticalIndexSet k := by
  have hps := tierPrefix_succ l r
  have hle_succ := cumGapDeg_monotone hk.monotone (tierPrefix_monotone l (Fin.castSucc_le_succ r))
  refine ⟨fun hmem ↦ ?_, fun hmem ↦ ?_⟩
  · obtain ⟨m, hm, rfl⟩ := (mem_tierCriticalIndexSet_iff k l r j).mp hmem
    rw [tierCumGapDeg_def, Nat.add_sub_cancel' (cumGapDeg_monotone hk.monotone
      (Nat.le_add_right _ m))]; exact cumGapDeg_mem_criticalIndexSet k (by omega)
  · obtain ⟨p, hpL, hp⟩ := (mem_criticalIndexSet_iff k _).mp hmem
    have hp_ge : tierPrefix l r.castSucc ≤ p := Nat.not_lt.mp fun hlt ↦ by
      have := cumGapDeg_strictMono hk hpL (by omega : tierPrefix l r.castSucc ≤ L) hlt; omega
    have hp_le : p ≤ tierPrefix l r.succ := Nat.not_lt.mp fun hgt ↦ by
      have := cumGapDeg_strictMono hk hsum hpL hgt; rw [tierDegree_def] at hj; omega
    refine (mem_tierCriticalIndexSet_iff k l r j).mpr ⟨p - tierPrefix l r.castSucc, by omega,
      by rw [tierCumGapDeg_def, Nat.add_sub_cancel' hp_ge, hp]; omega⟩

/-- Quantitative tier regime predicate: block sizes `l : Fin s → ℕ`
summing to `L`, within-tier bound `M_in ≥ 1`, and between-tier separation `M_sep ≥ 1`. -/
structure IsTierRegime {L s : ℕ} (k : Fin (L + 1) → ℕ)
    (z : Fin (k (Fin.last L)) → ℂ) (l : Fin s → ℕ) (M_in M_sep : ℝ) : Prop where
  s_pos : 1 ≤ s
  s_le : s ≤ L
  l_pos : ∀ r : Fin s, 1 ≤ l r
  sum_l : ∑ r : Fin s, l r = L
  one_le_in : 1 ≤ M_in
  one_le_sep : 1 ≤ M_sep
  within_tier : ∀ r : Fin s, ∀ i ∈ tierRootIdxSet k l r,
    tierRefHeight k z l r ≤ M_in * ‖z i‖ ∧ ‖z i‖ ≤ tierRefHeight k z l r
  between_tier : ∀ r : Fin s, ∀ h : r.1 + 1 < s,
    M_sep * tierRefHeight k z l ⟨r.1 + 1, h⟩ ≤ tierRefHeight k z l r

theorem exists_tier_of_lt_cumGapDeg {L s : ℕ} (k : Fin (L + 1) → ℕ) (l : Fin s → ℕ) :
    ∀ (q : Fin (s + 1)) {i : Fin (k (Fin.last L))}, i.1 < cumGapDeg k (tierPrefix l q) →
      ∃ r' : Fin s, r'.1 < q.1 ∧ i ∈ tierRootIdxSet k l r' := Fin.induction
  (fun {_} hi ↦ by simp at hi) fun q ih {i} hi ↦ by
    by_cases hprev : i.1 < cumGapDeg k (tierPrefix l q.castSucc)
    · exact let ⟨r', hr', h⟩ := ih hprev; ⟨r', Nat.lt_succ_of_lt hr', h⟩
    · exact ⟨q, Nat.lt_succ_self _, (mem_tierRootIdxSet_iff k l q _).mpr ⟨by omega, hi⟩⟩

theorem mul_tierRefHeight_le_of_lt {L s : ℕ} {k : Fin (L + 1) → ℕ}
    {z : Fin (k (Fin.last L)) → ℂ} {l : Fin s → ℕ} {M_in M_sep : ℝ}
    (hreg : IsTierRegime k z l M_in M_sep) {r' r : Fin s} (hrr : r'.1 < r.1) :
    M_sep * tierRefHeight k z l r ≤ tierRefHeight k z l r' := by
  rcases r with ⟨m, hm⟩; change r'.1 < m at hrr
  induction m generalizing r' with
  | zero => omega
  | succ d ih =>
    have hd : d < s := Nat.lt_of_succ_lt hm
    by_cases heq : r'.1 = d
    · exact (Fin.ext heq : r' = ⟨d, hd⟩) ▸ hreg.between_tier ⟨d, hd⟩ hm
    · exact (hreg.between_tier ⟨d, hd⟩ hm).trans ((le_mul_of_one_le_left
        (tierRefHeight_nonneg k z l _) hreg.one_le_sep).trans (ih hd (by omega)))

end TierDefinitions

section PigeonholeExistence

/-- Finite threshold tower `b_0 = 2^(K^2)`, `b_{m+1} = G (b_m^L * b_0)`. -/
noncomputable def tierScaleSeq (L K : ℕ) (G : ℝ → ℝ) (m : Fin (L + 1)) : ℝ :=
  Nat.rec ((2 : ℝ) ^ (K * K)) (fun _ prev ↦ G (prev ^ L * (2 : ℝ) ^ (K * K))) m.1
theorem tierScaleSeq_def (L K : ℕ) (G : ℝ → ℝ) (m : Fin (L + 1)) : tierScaleSeq L K G m =
    Nat.rec ((2 : ℝ) ^ (K * K)) (fun _ prev ↦ G (prev ^ L * (2 : ℝ) ^ (K * K))) m.1 := by rfl
@[simp] theorem tierScaleSeq_zero (L K : ℕ) (G : ℝ → ℝ) :
    tierScaleSeq L K G 0 = (2 : ℝ) ^ (K * K) := by rfl
theorem tierScaleSeq_succ (L K : ℕ) (G : ℝ → ℝ) (m : Fin L) : tierScaleSeq L K G m.succ =
    G (tierScaleSeq L K G m.castSucc ^ L * tierScaleSeq L K G 0) := by rfl
theorem one_le_tierScaleSeq (L K : ℕ) {G : ℝ → ℝ}
    (hG : ∀ x ≥ 1, max x ((2 : ℝ) ^ K ^ 2) ≤ G x) :
    ∀ j : Fin (L + 1), 1 ≤ tierScaleSeq L K G j := Fin.induction
  (by rw [tierScaleSeq_zero]; exact one_le_pow₀ (by norm_num)) fun m ih ↦ by
    have hx : 1 ≤ tierScaleSeq L K G m.castSucc ^ L * (2 : ℝ) ^ (K * K) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ ih) (one_le_pow₀ (by norm_num))
    rw [tierScaleSeq_succ, tierScaleSeq_zero]
    exact hx.trans ((le_max_left _ _).trans (hG _ hx))
theorem tierScaleSeq_monotone {L : ℕ} (hL : 1 ≤ L) (K : ℕ) {G : ℝ → ℝ}
    (hG : ∀ x ≥ 1, max x ((2 : ℝ) ^ K ^ 2) ≤ G x) : Monotone (tierScaleSeq L K G) :=
  Fin.monotone_iff_le_succ.mpr fun m ↦ by
    have hm1 := one_le_tierScaleSeq L K hG m.castSucc
    have hmul : tierScaleSeq L K G m.castSucc ≤
        tierScaleSeq L K G m.castSucc ^ L * tierScaleSeq L K G 0 :=
      (by simpa using pow_le_pow_right₀ hm1 hL : tierScaleSeq L K G m.castSucc ≤ _).trans
        (le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans hm1) _)
          (one_le_tierScaleSeq L K hG 0))
    rw [tierScaleSeq_succ]; exact hmul.trans ((le_max_left _ _).trans (hG _ (hm1.trans hmul)))
theorem tierScaleSeq_in_le_last {L : ℕ} (hL : 1 ≤ L) (K : ℕ) {G : ℝ → ℝ}
    (hG : ∀ x ≥ 1, max x ((2 : ℝ) ^ K ^ 2) ≤ G x) (m : Fin L) :
    tierScaleSeq L K G m.castSucc ^ L * tierScaleSeq L K G 0 ≤
      tierScaleSeq L K G (Fin.last L) := by
  have hx : 1 ≤ tierScaleSeq L K G m.castSucc ^ L * tierScaleSeq L K G 0 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_tierScaleSeq L K hG m.castSucc))
      (one_le_tierScaleSeq L K hG 0)
  exact (((le_max_left _ _).trans (hG _ hx)).trans_eq (tierScaleSeq_succ L K G m).symm).trans
    (tierScaleSeq_monotone hL K hG (Fin.le_last m.succ))

private lemma orderEmbOfFin_img {B : Finset ℕ} {n : ℕ} (hn : B.card = n) :
    (Finset.univ : Finset (Fin n)).image (B.orderEmbOfFin hn) = B :=
  Finset.eq_of_subset_of_card_le
    (fun _ hx ↦ let ⟨r, _, hr⟩ := Finset.mem_image.mp hx; hr ▸ Finset.orderEmbOfFin_mem B hn r)
    (by rw [Finset.card_image_of_injective _ (B.orderEmbOfFin hn).injective, Finset.card_fin, hn])
private lemma orderEmbOfFin_zero_eq {B : Finset ℕ} {s : ℕ} (hs : B.card = s + 1) (h0 : 0 ∈ B) :
    B.orderEmbOfFin hs 0 = 0 := by
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ((orderEmbOfFin_img hs).symm ▸ h0)
  exact Nat.le_zero.mp (((B.orderEmbOfFin hs).monotone (Fin.zero_le i)).trans_eq hi)
private lemma orderEmbOfFin_last_eq {B : Finset ℕ} {s L : ℕ} (hs : B.card = s + 1)
    (hL : L ∈ B) (hle : ∀ x ∈ B, x ≤ L) : B.orderEmbOfFin hs (Fin.last s) = L := by
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ((orderEmbOfFin_img hs).symm ▸ hL)
  exact le_antisymm (hle _ (Finset.orderEmbOfFin_mem B hs (Fin.last s)))
    (hi.symm.trans_le ((B.orderEmbOfFin hs).monotone (Fin.le_last i)))

private lemma refHeight_chain_le {L : ℕ} {k : Fin (L + 1) → ℕ} {z : Fin (k (Fin.last L)) → ℂ}
    {a b : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hstep : ∀ p, a ≤ p → p < b → refHeight k z p ≤ M * refHeight k z (p + 1)) :
    ∀ d, a + d ≤ b → refHeight k z a ≤ M ^ d * refHeight k z (a + d)
  | 0, _ => by simp
  | d + 1, hd => (refHeight_chain_le hM hstep d (by omega)).trans <|
    (mul_le_mul_of_nonneg_left (hstep (a + d) (by omega) (by omega)) (pow_nonneg hM d)).trans_eq
      (by rw [pow_succ', add_assoc]; ring)

/-- Pigeonhole gap existence theorem: for any growth function `G`
majorizing `max x (2 ^ k_L^2)` on `[1, ∞)`, there exist a partition `l : Fin s → ℕ` (`1 ≤ s ≤ L`)
and scale index `m : Fin L` yielding an `IsTierRegime` with within-tier bound `b_m^L * b_0`
and between-tier separation `G (b_m^L * b_0)`. -/
theorem exists_isTierRegime_of_growth {L : ℕ} (hL : 1 ≤ L) {k : Fin (L + 1) → ℕ}
    (hk : StrictMono k) (hk0 : k 0 = 0) {c : Fin (L + 1) → ℂ} (hc0 : c 0 ≠ 0)
    (hcL : c (Fin.last L) ≠ 0) {z : Fin (k (Fin.last L)) → ℂ}
    (hz : IsRootEnumeration (sparsePoly k c) z) (hanti : Antitone fun i ↦ ‖z i‖)
    {G : ℝ → ℝ} (hG_ge : ∀ x ≥ 1, max x ((2 : ℝ) ^ (k (Fin.last L)) ^ 2) ≤ G x) :
    ∃ (s : ℕ) (l : Fin s → ℕ) (m : Fin L), IsTierRegime k z l
      (tierScaleSeq L (k (Fin.last L)) G m.castSucc ^ L * tierScaleSeq L (k (Fin.last L)) G 0)
      (G (tierScaleSeq L (k (Fin.last L)) G m.castSucc ^ L *
        tierScaleSeq L (k (Fin.last L)) G 0)) := by
  classical
  let K := k (Fin.last L); let b := tierScaleSeq L K G
  let R : Fin (L - 1) → ℝ := fun j ↦ refHeight k z (j.1 + 1) / refHeight k z (j.1 + 2)
  let hit : Finset (Fin L) := Finset.univ.filter fun m ↦
    ∃ j : Fin (L - 1), b m.castSucc < R j ∧ R j ≤ b m.succ
  have hhit_lt : hit.card < L := by
    have hinj : Function.Injective fun m : hit ↦
        Classical.choose (Finset.mem_filter.mp m.2).2 := fun m₁ m₂ heq ↦ by
      have h1 := Classical.choose_spec (Finset.mem_filter.mp m₁.2).2
      have h2 := Classical.choose_spec (Finset.mem_filter.mp m₂.2).2
      dsimp only at heq; rw [heq] at h1; ext; by_contra hne
      rcases lt_or_gt_of_ne hne with h | h <;>
        have := tierScaleSeq_monotone hL K hG_ge (Fin.succ_le_castSucc_iff.mpr h) <;> linarith
    exact lt_of_le_of_lt (by simpa using Fintype.card_le_of_injective _ hinj) (by omega)
  obtain ⟨m, hm⟩ : (Finset.univ \ hit).Nonempty := Finset.card_pos.mp <| by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hm_gap : ∀ j : Fin (L - 1), R j ≤ b m.castSucc ∨ b m.succ < R j := fun j ↦ by
    by_contra hnot; push Not at hnot
    exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hnot⟩)
  let M_in : ℝ := b m.castSucc ^ L * b 0; let M_sep : ℝ := b m.succ
  let cuts : Finset ℕ := insert 0 (insert L ((Finset.Ico 1 L).filter fun q ↦
    M_sep * refHeight k z (q + 1) < refHeight k z q))
  have hcuts_le : ∀ x ∈ cuts, x ≤ L := fun x hx ↦ by
    simp only [cuts, Finset.mem_insert, Finset.mem_filter, Finset.mem_Ico] at hx
    rcases hx with rfl | rfl | ⟨⟨_, hxL⟩, _⟩ <;> omega
  let s : ℕ := cuts.card - 1
  have hcard_ge2 : 2 ≤ cuts.card := (Finset.card_pair (by omega : (0 : ℕ) ≠ L)) ▸
    Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨Finset.mem_insert_self (0 : ℕ) _,
      Finset.singleton_subset_iff.mpr
        (Finset.mem_insert_of_mem (Finset.mem_insert_self L _))⟩)
  have hcard_eq : cuts.card = s + 1 := by omega
  have hs_le : s ≤ L := by
    have := Finset.card_le_card (fun x hx ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, hcuts_le x hx⟩)
    simp only [Nat.card_Icc, tsub_zero] at this; omega
  let e := cuts.orderEmbOfFin hcard_eq
  have he0 : e 0 = 0 := orderEmbOfFin_zero_eq hcard_eq (Finset.mem_insert_self _ _)
  have heL : e (Fin.last s) = L := orderEmbOfFin_last_eq hcard_eq
    (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hcuts_le
  let l : Fin s → ℕ := fun r ↦ e r.succ - e r.castSucc
  have hprefix_eq : ∀ q : Fin (s + 1), tierPrefix l q = e q := Fin.induction
    (by rw [tierPrefix_zero, he0]) fun q ih ↦ by
      have := (e.strictMono (Fin.castSucc_lt_succ (i := q))).le
      rw [tierPrefix_succ, ih]; dsimp [l]; omega
  have hm1 : 1 ≤ b m.castSucc := one_le_tierScaleSeq L K hG_ge m.castSucc
  have hbetween : ∀ r : Fin s, ∀ h : r.1 + 1 < s,
      M_sep * tierRefHeight k z l ⟨r.1 + 1, h⟩ ≤ tierRefHeight k z l r := fun r hr ↦ by
    have hq_pos : 0 < e r.succ := he0 ▸ e.strictMono (Fin.lt_def.mpr (Nat.zero_lt_succ _))
    have hq_lt : e r.succ < L :=
      heL ▸ e.strictMono (Fin.lt_def.mpr (by simpa [Fin.val_succ, Fin.val_last] using hr))
    have hsep : M_sep * refHeight k z (e r.succ + 1) < refHeight k z (e r.succ) := by
      have hq_mem : e r.succ ∈ cuts := Finset.orderEmbOfFin_mem cuts hcard_eq r.succ
      simp only [cuts, Finset.mem_insert, Finset.mem_filter, Finset.mem_Ico] at hq_mem
      rcases hq_mem with h0 | hL' | ⟨_, hsep⟩ <;> [omega; omega; exact hsep]
    rw [tierRefHeight_def, show (⟨r.1 + 1, hr⟩ : Fin s).castSucc = r.succ from Fin.ext rfl,
      hprefix_eq, tierRefHeight_def, hprefix_eq]
    exact hsep.le.trans (refHeight_antitone hk hanti (by omega)
      (Nat.succ_le_of_lt (e.strictMono Fin.castSucc_lt_succ)) hq_lt.le)
  have hwithin : ∀ r : Fin s, ∀ i ∈ tierRootIdxSet k l r,
      tierRefHeight k z l r ≤ M_in * ‖z i‖ ∧ ‖z i‖ ≤ tierRefHeight k z l r := fun r i hi ↦ by
    rw [mem_tierRootIdxSet_iff, hprefix_eq, hprefix_eq] at hi
    have hlt_succ : e r.castSucc < e r.succ := e.strictMono Fin.castSucc_lt_succ
    have hleL : e r.succ ≤ L := heL ▸ e.monotone (Fin.le_last r.succ)
    refine ⟨?_, by
      rw [tierRefHeight_def, hprefix_eq]
      exact norm_root_le_refHeight_of_ge hk hanti (Nat.succ_pos _) (by omega)
        (by simpa using hi.1)⟩
    let S := (Finset.Icc (e r.castSucc + 1) (e r.succ)).filter fun t ↦ i.1 < cumGapDeg k t
    have hS_ne : S.Nonempty :=
      ⟨e r.succ, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlt_succ, le_rfl⟩, hi.2⟩⟩
    let t := S.min' hS_ne
    obtain ⟨ht_lo, ht_hi⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp (S.min'_mem hS_ne)).1
    have hcum_lo : cumGapDeg k (t - 1) ≤ i.1 := by
      by_cases hteq : t = e r.castSucc + 1; · simpa [hteq] using hi.1
      · exact Nat.not_lt.mp fun hnot ↦ absurd (S.min'_le (t - 1) (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hnot⟩)) (by omega)
    have h2_le : (2 : ℝ) ^ (K * gapDeg k t) ≤ b 0 := by
      dsimp [b]; rw [tierScaleSeq_zero, gapDeg_apply k (by omega) (ht_hi.trans hleL)]
      exact pow_le_pow_right₀ (by norm_num)
        (Nat.mul_le_mul_left K ((Nat.sub_le _ _).trans (hk.monotone (Fin.le_last _))))
    have hchain := refHeight_chain_le (k := k) (z := z) (a := e r.castSucc + 1) (b := e r.succ)
      (zero_le_one.trans hm1) (fun p hp1 hp2 ↦ by
        have hden := refHeight_pos hk hk0 hc0 hz (by omega : 1 ≤ p + 1) (by omega : p + 1 ≤ L)
        have hnot_mem : p ∉ cuts := fun hmc ↦ by
          obtain ⟨q, _, hq⟩ := Finset.mem_image.mp ((orderEmbOfFin_img hcard_eq).symm ▸ hmc)
          have : r.castSucc < q ∧ q < r.succ := ⟨e.strictMono.lt_iff_lt.mp (by rw [hq]; omega),
            e.strictMono.lt_iff_lt.mp (by rw [hq]; omega)⟩
          simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at this; omega
        have hgap := hm_gap ⟨p - 1, by omega⟩
        simp only [R, show p - 1 + 1 = p by omega, show p - 1 + 2 = p + 1 by omega] at hgap
        exact (div_le_iff₀ hden).mp (hgap.resolve_right fun h2 ↦ hnot_mem
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
            ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, (lt_div_iff₀ hden).mp h2⟩)))))
      (t - (e r.castSucc + 1)) (by omega)
    rw [Nat.add_sub_cancel' ht_lo] at hchain; rw [tierRefHeight_def, hprefix_eq]
    exact hchain.trans <| (mul_le_mul (pow_le_pow_right₀ hm1 (by omega))
      ((refHeight_le_tranche_norm_mul hk hcL hz hanti (by omega : 1 ≤ t) (ht_hi.trans hleL)
        hcum_lo (Finset.mem_filter.mp (S.min'_mem hS_ne)).2).trans
        (mul_le_mul_of_nonneg_right h2_le (norm_nonneg _)))
      (refHeight_nonneg k z t) (pow_nonneg (zero_le_one.trans hm1) L)).trans_eq
      (by dsimp [M_in]; ring)
  exact ⟨s, l, m, ⟨by omega, hs_le, fun r ↦ Nat.sub_pos_of_lt (e.strictMono Fin.castSucc_lt_succ),
    by rw [← tierPrefix_last, hprefix_eq, heL],
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1) (one_le_tierScaleSeq L K hG_ge 0),
    one_le_tierScaleSeq L K hG_ge m.succ, hwithin, hbetween⟩⟩

end PigeonholeExistence

section SymmetricEquationsWithinTier

/-- Normalized target coefficient `c_j(T_r) = S_{D(L(r-1)) + j}(R) / S_{D(L(r-1))}(U_r)`. -/
noncomputable def tierSymmTarget {L s : ℕ} (k : Fin (L + 1) → ℕ)
    (z : Fin (k (Fin.last L)) → ℂ) (l : Fin s → ℕ) (r : Fin s) (j : ℕ) : ℂ :=
  esymmNeg (Finset.univ.val.map z) (cumGapDeg k (tierPrefix l r.castSucc) + j) /
    esymmNeg (higherTierRoots k z l r) (cumGapDeg k (tierPrefix l r.castSucc))
theorem tierSymmTarget_def {L s : ℕ} (k : Fin (L + 1) → ℕ) (z : Fin (k (Fin.last L)) → ℂ)
    (l : Fin s → ℕ) (r : Fin s) (j : ℕ) : tierSymmTarget k z l r j =
      esymmNeg (Finset.univ.val.map z) (cumGapDeg k (tierPrefix l r.castSucc) + j) /
        esymmNeg (higherTierRoots k z l r) (cumGapDeg k (tierPrefix l r.castSucc)) := by rfl
theorem esymmNeg_higherTierRoots_eq_prod {L s : ℕ} (k : Fin (L + 1) → ℕ)
    (z : Fin (k (Fin.last L)) → ℂ) (l : Fin s → ℕ) (r : Fin s) :
    esymmNeg (higherTierRoots k z l r) (cumGapDeg k (tierPrefix l r.castSucc)) =
      ∏ i ∈ higherTierIdxSet k l r, (-z i) := by
  rw [← card_higherTierRoots k z l r, esymmNeg_card, higherTierRoots_def, Multiset.map_map]; rfl
theorem esymmNeg_higherTierRoots_ne_zero {L s : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    (hk0 : k 0 = 0) {c : Fin (L + 1) → ℂ} (hc0 : c 0 ≠ 0) {z : Fin (k (Fin.last L)) → ℂ}
    (hz : IsRootEnumeration (sparsePoly k c) z) (l : Fin s → ℕ) (r : Fin s) :
    esymmNeg (higherTierRoots k z l r) (cumGapDeg k (tierPrefix l r.castSucc)) ≠ 0 := by
  rw [esymmNeg_higherTierRoots_eq_prod, Finset.prod_ne_zero_iff]
  exact fun i _ ↦ neg_ne_zero.mpr (root_ne_zero_of_coeff_zero_ne_zero hk hk0 hc0 hz i)

private lemma norm_higherTierProd_eq_fin_prod {L s : ℕ} (k : Fin (L + 1) → ℕ)
    (z : Fin (k (Fin.last L)) → ℂ) (l : Fin s → ℕ) (r : Fin s) :
    ‖∏ i ∈ higherTierIdxSet k l r, (-z i)‖ =
      ∏ q : Fin (cumGapDeg k (tierPrefix l r.castSucc)),
        ‖z (Fin.castLE (cumGapDeg_le_last k _) q)‖ := by
  rw [norm_prod, higherTierIdxSet_eq_image,
    Finset.prod_image fun _ _ _ _ h ↦ Fin.castLE_injective _ h]; simp only [norm_neg]

private lemma norm_prod_bad_subset_le {L s : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    (hk0 : k 0 = 0) {z : Fin (k (Fin.last L)) → ℂ} (hanti : Antitone fun i ↦ ‖z i‖)
    {l : Fin s → ℕ} {M_in M_sep : ℝ} (hreg : IsTierRegime k z l M_in M_sep) (r : Fin s)
    {j : ℕ} (hj1 : 1 ≤ j) (hj_le : j ≤ tierDegree k l r) {t : Finset (Fin (k (Fin.last L)))}
    (ht_card : t.card = cumGapDeg k (tierPrefix l r.castSucc) + j)
    (ht_bad : ¬ (higherTierIdxSet k l r ⊆ t ∧
      t ⊆ higherTierIdxSet k l r ∪ tierRootIdxSet k l r)) :
    ‖∏ i ∈ t, (-z i)‖ ≤ ‖esymmNeg (higherTierRoots k z l r) (cumGapDeg k
      (tierPrefix l r.castSucc))‖ * (M_in / M_sep) * (tierRefHeight k z l r) ^ j := by
  let U := higherTierIdxSet k l r; let T := tierRootIdxSet k l r
  let D := cumGapDeg k (tierPrefix l r.castSucc); let h := tierRefHeight k z l r
  have hr_hiL : tierPrefix l r.castSucc + 1 ≤ L := by
    have := hreg.l_pos r; have hr := hreg.sum_l ▸ tierPrefix_le_last l r.succ
    rw [tierPrefix_succ] at hr; omega
  have hh_nn : 0 ≤ h := tierRefHeight_nonneg k z l r
  have hsep_pos : 0 < M_sep := lt_of_lt_of_le zero_lt_one hreg.one_le_sep
  have hM_nn : 0 ≤ M_in / M_sep := div_nonneg (zero_le_one.trans hreg.one_le_in) hsep_pos.le
  by_cases hsub : t ⊆ U ∪ T
  · obtain ⟨i₀, hi₀U, hi₀t⟩ := Finset.not_subset.mp (fun hU ↦ ht_bad ⟨hU, hsub⟩)
    obtain ⟨r', hr'r, hi₀r'⟩ := exists_tier_of_lt_cumGapDeg k l r.castSucc
      ((mem_higherTierIdxSet_iff k l r i₀).mp hi₀U)
    have hi₀_bd : h ≤ (M_in / M_sep) * ‖z i₀‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hsep_pos, mul_comm]
      exact (mul_tierRefHeight_le_of_lt hreg hr'r).trans (hreg.within_tier r' i₀ hi₀r').1
    have hdisj : Disjoint (t ∩ U) (t ∩ T) := (disjoint_higherTierIdxSet_tierRootIdxSet k l r).mono
      Finset.inter_subset_right Finset.inter_subset_right
    have ht_sp : t = (t ∩ U) ∪ (t ∩ T) := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hsub]
    have hU_sp : U = (t ∩ U) ∪ (U \ t) := by ext; simp; tauto
    have hdisjU : Disjoint (t ∩ U) (U \ t) :=
      disjoint_sdiff_self_right.mono_left Finset.inter_subset_left
    have hi₀_sd : i₀ ∈ U \ t := Finset.mem_sdiff.mpr ⟨hi₀U, hi₀t⟩
    have hcU := Finset.card_union_of_disjoint hdisjU; rw [← hU_sp, card_higherTierIdxSet] at hcU
    have hct := Finset.card_union_of_disjoint hdisj; rw [← ht_sp, ht_card] at hct
    have hT_prod : ∏ i ∈ t ∩ T, ‖z i‖ ≤ h ^ (j + (U \ t).card) := (Finset.prod_le_prod₀
      (fun _ _ ↦ norm_nonneg _) fun i hi ↦ show ‖z i‖ ≤ h from norm_root_le_refHeight_of_ge hk
        hanti (Nat.succ_pos _) hr_hiL ((mem_tierRootIdxSet_iff k l r i).mp
        (Finset.mem_inter.mp hi).2).1).trans_eq
      (by rw [Finset.prod_const, show (t ∩ T).card = j + (U \ t).card by omega])
    have hU_prod : h ^ ((U \ t).card - 1) ≤ ∏ i ∈ (U \ t).erase i₀, ‖z i‖ :=
      (by rw [Finset.prod_const, Finset.card_erase_of_mem hi₀_sd] :
        h ^ ((U \ t).card - 1) = ∏ _i ∈ (U \ t).erase i₀, h).trans_le <|
        Finset.prod_le_prod₀ (fun _ _ ↦ hh_nn) fun i hi ↦ refHeight_le_norm_root_of_le
          hk hanti (Nat.succ_pos _) hr_hiL ((mem_higherTierIdxSet_iff k l r i).mp
            (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hi)).1).le
    have hpow_eq : h ^ (j + (U \ t).card) = h ^ j * (h * h ^ ((U \ t).card - 1)) := by
      rw [← pow_succ', Nat.sub_add_cancel (Finset.card_pos.mpr ⟨i₀, hi₀_sd⟩), pow_add]
    have hS_norm : ‖esymmNeg (higherTierRoots k z l r) D‖ = ∏ i ∈ U, ‖z i‖ := by
      rw [esymmNeg_higherTierRoots_eq_prod, norm_prod]; simp only [norm_neg]; rfl
    have hnnU : 0 ≤ ∏ i ∈ t ∩ U, ‖z i‖ := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
    rw [norm_prod]; simp only [norm_neg]; conv_lhs => rw [ht_sp, Finset.prod_union hdisj]
    rw [hS_norm]; conv_rhs => rw [hU_sp, Finset.prod_union hdisjU,
      ← Finset.mul_prod_erase (U \ t) (fun i ↦ ‖z i‖) hi₀_sd]
    exact (mul_le_mul_of_nonneg_left (hT_prod.trans_eq hpow_eq) hnnU).trans <|
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul hi₀_bd hU_prod
        (pow_nonneg hh_nn _) (mul_nonneg hM_nn (norm_nonneg _))) (pow_nonneg hh_nn _))
        hnnU).trans_eq (by ring)
  · obtain ⟨i₁, hi₁t, hi₁not⟩ := Finset.not_subset.mp hsub
    have hi₁_ge : cumGapDeg k (tierPrefix l r.succ) ≤ i₁.1 :=
      Nat.not_lt.mp fun hlt ↦ hi₁not <| Finset.mem_union.mpr (if hD1 : i₁.1 < D
        then Or.inl ((mem_higherTierIdxSet_iff k l r i₁).mpr hD1)
        else Or.inr ((mem_tierRootIdxSet_iff k l r i₁).mpr ⟨by omega, hlt⟩))
    have hr_succ_lt : r.1 + 1 < s := Nat.lt_of_not_ge fun hnot ↦ by
      rw [show r.succ = Fin.last s from Fin.ext (by simp; omega), tierPrefix_last, hreg.sum_l,
        cumGapDeg_last hk0] at hi₁_ge; exact absurd i₁.isLt (not_lt.mpr hi₁_ge)
    have hi₁_bd : ‖z i₁‖ ≤ (M_in / M_sep) * h := by
      have := hreg.l_pos ⟨r.1 + 1, hr_succ_lt⟩
      have hle := hreg.sum_l ▸ tierPrefix_le_last l (⟨r.1 + 1, hr_succ_lt⟩ : Fin s).succ
      rw [tierPrefix_succ] at hle; rw [div_mul_eq_mul_div, le_div_iff₀ hsep_pos, mul_comm]
      have hcast : (⟨r.1 + 1, hr_succ_lt⟩ : Fin s).castSucc = r.succ := Fin.ext rfl
      exact (mul_le_mul_of_nonneg_left (norm_root_le_refHeight_of_ge hk hanti (Nat.succ_pos _)
        (by omega) (by simpa [hcast] using hi₁_ge)) hsep_pos.le).trans
        ((hreg.between_tier r hr_succ_lt).trans (le_mul_of_one_le_left hh_nn hreg.one_le_in))
    have hDj_le : D + (j - 1) ≤ k (Fin.last L) := by
      have := cumGapDeg_monotone hk.monotone (tierPrefix_monotone l (Fin.castSucc_le_succ r))
      rw [tierDegree_def] at hj_le
      exact (by omega : D + (j - 1) ≤ cumGapDeg k (tierPrefix l r.succ)).trans
        (cumGapDeg_le_last k _)
    have htail : (∏ q : Fin (j - 1), ‖z (Fin.castLE hDj_le (Fin.natAdd D q))‖) ≤ h ^ (j - 1) :=
      (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun q _ ↦ show ‖z _‖ ≤ h from
        norm_root_le_refHeight_of_ge hk hanti (Nat.succ_pos _) hr_hiL (by dsimp [D]; simp)
      ).trans_eq (by rw [Finset.prod_const, Finset.card_fin])
    have hsplit_fin : (∏ q : Fin (D + (j - 1)), ‖z (Fin.castLE hDj_le q)‖) =
        (∏ q : Fin D, ‖z (Fin.castLE (cumGapDeg_le_last k _) q)‖) *
          (∏ q : Fin (j - 1), ‖z (Fin.castLE hDj_le (Fin.natAdd D q))‖) := by
      rw [Fin.prod_univ_add]; rfl
    rw [← Finset.prod_erase_mul t (fun i ↦ -z i) hi₁t, norm_mul, norm_neg,
      esymmNeg_higherTierRoots_eq_prod, norm_higherTierProd_eq_fin_prod]
    have hleft : ‖∏ i ∈ t.erase i₁, (-z i)‖ ≤
        (∏ q : Fin D, ‖z (Fin.castLE (cumGapDeg_le_last k _) q)‖) * h ^ (j - 1) := by
      refine (norm_prod_neg_le_of_antitone (m := D + (j - 1)) hanti (by
        rw [Finset.card_erase_of_mem hi₁t, ht_card]; dsimp [D]; omega)).trans ?_
      rw [hsplit_fin]
      exact mul_le_mul_of_nonneg_left htail (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    refine (mul_le_mul hleft hi₁_bd (norm_nonneg _)
      (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
        (pow_nonneg hh_nn _))).trans_eq ?_
    rw [← (by rw [← pow_succ, Nat.sub_add_cancel hj1] : h ^ (j - 1) * h = h ^ j)]; ring

/-- Within-tier symmetric function approximation: for `r : Fin s`
and `1 ≤ j ≤ tierDegree k l r`,
`‖S_j(T_r) - c_j(T_r)‖ ≤ choose(k_L, D(L(r - 1)) + j) * (M_in / M_sep) * h(T_r)^j`. -/
theorem norm_esymmNeg_tierRoots_sub_tierSymmTarget_le {L s : ℕ} {k : Fin (L + 1) → ℕ}
    (hk : StrictMono k) (hk0 : k 0 = 0) {c : Fin (L + 1) → ℂ} (hc0 : c 0 ≠ 0)
    {z : Fin (k (Fin.last L)) → ℂ} (hz : IsRootEnumeration (sparsePoly k c) z)
    (hanti : Antitone fun i ↦ ‖z i‖) {l : Fin s → ℕ} {M_in M_sep : ℝ}
    (hreg : IsTierRegime k z l M_in M_sep) (r : Fin s) {j : ℕ} (hj1 : 1 ≤ j)
    (hj_le : j ≤ tierDegree k l r) :
    ‖esymmNeg (tierRoots k z l r) j - tierSymmTarget k z l r j‖ ≤
      ((k (Fin.last L)).choose (cumGapDeg k (tierPrefix l r.castSucc) + j) : ℝ) *
        (M_in / M_sep) * (tierRefHeight k z l r) ^ j := by
  let U := higherTierIdxSet k l r; let T := tierRootIdxSet k l r
  let D := cumGapDeg k (tierPrefix l r.castSucc)
  let P := (Finset.univ : Finset (Fin (k (Fin.last L)))).powersetCard (D + j)
  let good := P.filter fun t ↦ U ⊆ t ∧ t ⊆ U ∪ T
  let bad := P.filter fun t ↦ ¬ (U ⊆ t ∧ t ⊆ U ∪ T)
  have hdisj : Disjoint U T := disjoint_higherTierIdxSet_tierRootIdxSet k l r
  have hU_card : U.card = D := card_higherTierIdxSet k l r
  have hsplit : esymmNeg (Finset.univ.val.map z) (D + j) =
      (∑ t ∈ good, ∏ i ∈ t, (-z i)) + (∑ t ∈ bad, ∏ i ∈ t, (-z i)) := by
    rw [esymmNeg_map_eq_sum_powersetCard, ← Finset.sum_filter_add_sum_filter_not P
      (fun t ↦ U ⊆ t ∧ t ⊆ U ∪ T) (fun t ↦ ∏ i ∈ t, (-z i))]
  have hgood : ∑ t ∈ good, ∏ i ∈ t, (-z i) =
      esymmNeg (higherTierRoots k z l r) D * esymmNeg (tierRoots k z l r) j := by
    rw [esymmNeg_higherTierRoots_eq_prod, tierRoots_def, esymmNeg_map_finset_eq_sum_powersetCard,
      Finset.mul_sum]; symm
    refine Finset.sum_bij (fun t' _ ↦ U ∪ t') (fun t' ht' ↦ ?_) (fun t₁ ht₁ t₂ ht₂ heq ↦ ?_)
      (fun t ht ↦ ?_) (fun t' ht' ↦
        (Finset.prod_union (hdisj.mono_right (Finset.mem_powersetCard.mp ht').1)).symm)
    · obtain ⟨ht'T, ht'card⟩ := Finset.mem_powersetCard.mp ht'
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        rw [Finset.card_union_of_disjoint (hdisj.mono_right ht'T), hU_card, ht'card]⟩,
        Finset.subset_union_left,
        Finset.union_subset Finset.subset_union_left (ht'T.trans Finset.subset_union_right)⟩
    · simpa [Finset.union_sdiff_cancel_left (hdisj.mono_right (Finset.mem_powersetCard.mp ht₁).1),
        Finset.union_sdiff_cancel_left (hdisj.mono_right (Finset.mem_powersetCard.mp ht₂).1)]
        using congrArg (· \ U) heq
    · obtain ⟨htP, hUt, htUT⟩ := Finset.mem_filter.mp ht
      refine ⟨t \ U, Finset.mem_powersetCard.mpr ⟨fun x hx ↦ (Finset.mem_union.mp
        (htUT (Finset.mem_sdiff.mp hx).1)).elim (fun hU ↦ absurd hU (Finset.mem_sdiff.mp hx).2)
        id, by rw [Finset.card_sdiff_of_subset hUt, (Finset.mem_powersetCard.mp htP).2,
        hU_card]; omega⟩, Finset.union_sdiff_of_subset hUt⟩
  have hS_ne := esymmNeg_higherTierRoots_ne_zero hk hk0 hc0 hz l r
  have hdiff : esymmNeg (tierRoots k z l r) j - tierSymmTarget k z l r j =
      -(∑ t ∈ bad, ∏ i ∈ t, (-z i)) / esymmNeg (higherTierRoots k z l r) D := by
    rw [tierSymmTarget_def, hsplit, hgood]; dsimp [D]; field_simp; ring
  let B : ℝ :=
    ‖esymmNeg (higherTierRoots k z l r) D‖ * (M_in / M_sep) * (tierRefHeight k z l r) ^ j
  have hcard : (bad.card : ℝ) ≤ ((k (Fin.last L)).choose (D + j) : ℝ) := by
    exact_mod_cast (Finset.card_filter_le P _).trans (by simp [P, Finset.card_powersetCard])
  have hB_nn : 0 ≤ B := by
    have := hreg.one_le_in; have := hreg.one_le_sep
    have := tierRefHeight_nonneg k z l r; positivity
  have hbad_norm : ‖∑ t ∈ bad, ∏ i ∈ t, (-z i)‖ ≤ ((k (Fin.last L)).choose (D + j) : ℝ) * B :=
    (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun t ht ↦ norm_prod_bad_subset_le hk hk0
      hanti hreg r hj1 hj_le (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).2
      (Finset.mem_filter.mp ht).2).trans <|
      (by simp : ∑ _t ∈ bad, B = (bad.card : ℝ) * B).trans_le
        (mul_le_mul_of_nonneg_right hcard hB_nn)
  rw [hdiff, norm_div, norm_neg, div_le_iff₀ (norm_pos_iff.mpr hS_ne)]
  exact hbad_norm.trans_eq (by dsimp [B]; ring)

/-- For non-critical indices `j ∉ tierCriticalIndexSet k l r`, `esymmNeg (tierRoots k z l r) j`
satisfies the pure error bound `choose(k_L, D(L(r-1)) + j) * (M_in / M_sep) * h(T_r)^j`. -/
theorem norm_esymmNeg_tierRoots_le_of_notMem {L s : ℕ} {k : Fin (L + 1) → ℕ}
    (hk : StrictMono k) (hk0 : k 0 = 0) {c : Fin (L + 1) → ℂ} (hc0 : c 0 ≠ 0)
    (hcL : c (Fin.last L) ≠ 0) {z : Fin (k (Fin.last L)) → ℂ}
    (hz : IsRootEnumeration (sparsePoly k c) z) (hanti : Antitone fun i ↦ ‖z i‖)
    {l : Fin s → ℕ} {M_in M_sep : ℝ} (hreg : IsTierRegime k z l M_in M_sep) (r : Fin s)
    {j : ℕ} (hj_not : j ∉ tierCriticalIndexSet k l r) :
    ‖esymmNeg (tierRoots k z l r) j‖ ≤
      ((k (Fin.last L)).choose (cumGapDeg k (tierPrefix l r.castSucc) + j) : ℝ) *
        (M_in / M_sep) * (tierRefHeight k z l r) ^ j := by
  have hj1 : 1 ≤ j :=
    Nat.pos_of_ne_zero fun h0 ↦ hj_not (h0 ▸ zero_mem_tierCriticalIndexSet k l r)
  by_cases hj_le : j ≤ tierDegree k l r
  · have hD_le : cumGapDeg k (tierPrefix l r.castSucc) + j ≤ k (Fin.last L) := by
      have := cumGapDeg_monotone hk.monotone (tierPrefix_monotone l (Fin.castSucc_le_succ r))
      rw [tierDegree_def] at hj_le
      exact (by omega : cumGapDeg k (tierPrefix l r.castSucc) + j ≤
        cumGapDeg k (tierPrefix l r.succ)).trans (cumGapDeg_le_last k _)
    have htarget : tierSymmTarget k z l r j = 0 := by
      rw [tierSymmTarget_def, esymmNeg_eq_zero_of_notMem_criticalIndexSet hk hcL hz hD_le
        (by rwa [← mem_tierCriticalIndexSet_iff_add_mem_criticalIndexSet hk
          (hreg.sum_l ▸ tierPrefix_le_last l r.succ) hj_le]), zero_div]
    simpa [htarget] using
      norm_esymmNeg_tierRoots_sub_tierSymmTarget_le hk hk0 hc0 hz hanti hreg r hj1 hj_le
  · rw [esymmNeg_of_card_lt (by rw [card_tierRoots]; omega), norm_zero]
    have := hreg.one_le_in; have := hreg.one_le_sep
    have := tierRefHeight_nonneg k z l r; positivity

end SymmetricEquationsWithinTier

end Papers.arxiv_2204_05046
