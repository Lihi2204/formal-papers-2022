module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emilio De Santis, Fabio Spizzichino,
   "Existence and construction of voting situations concordant with ranking patterns",
   arXiv:2205.15679v1, https://arxiv.org/abs/2205.15679v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15679.Defs
public import Papers.arxiv_2205_15679.LoadSharing
public import Papers.arxiv_2205_15679.WeakInduction

import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Existence of Concordant Load-Sharing Models and Voting Situations

Formalization of the Appendix existence and quantitative concordance theorems, Section 3 existence
theorems for strict and weak ranking patterns, and Section 5 extension to order-dependent
load-sharing models from Emilio De Santis and Fabio Spizzichino, *Existence and construction of
voting situations concordant with ranking patterns* (`arXiv:2205.15679`).

## Main declarations

* `exists_rat_lsEpsilon_isPConcordant`, `exists_lsEpsilon_isPConcordant`: inductive continuity
  construction of a `p`-concordant `LS(ε, σ)` model with positive rational parameters `ε` and
  rational permutation probabilities for any strict ranking pattern `σ`.
* `isPConcordant_lsEpsilon_of_explicit_bound`: quantitative sufficient decay condition on `ε`
  guaranteeing `p`-concordance of `LS(ε, σ)` with a strict ranking pattern `σ`.
* `zConst`, `canonicalEps`, `isAdmissibleEps_canonicalEps`, `isPConcordant_lsEpsilon_canonical`,
  `lsEpsilonParams_canonical_rate`: the canonical constant `z_m = 17 * m * m!`, the explicit
  perturbation sequence `ε(h) = z_m^{-(h - 1)}`, and its `p`-concordance.
* `exists_isQConcordant_of_isStrict`, `exists_isQConcordant`: existence of `q`-concordant voting
  situations with positive voter count for all strict and arbitrary (weak) ranking patterns.
* `exists_orderDependentLS_isPConcordant`: existence of an absolutely continuous order-dependent
  load-sharing model `p`-concordant with any ranking pattern `σ`.

## Source correspondence

* `exists_lsEpsilon_isPConcordant`: Theorem `th1semplificato` (`main.tex:2423-2431, 2505-2663`).
* `exists_rat_lsEpsilon_isPConcordant`: Theorem `th1semplificato` and Remark `razionali`
  (`main.tex:2423-2431, 2505-2669`).
* `isPConcordant_lsEpsilon_of_explicit_bound`: Theorem `EpsilonEspliciti`, eq. `stimaepsilonNv`
  (`main.tex:2438-2448`).
* `zConst`, `canonicalEps`, `isPConcordant_lsEpsilon_canonical`, `lsEpsilonParams_canonical_rate`:
  Corollary `MainCrollary`, eqs. `stimaepsilon2`, `qspiega` (`main.tex:1161, 2452-2467`).
* `exists_isQConcordant_of_isStrict`: Theorem `forti` (`main.tex:643-670`).
* `exists_isQConcordant`: Theorem `forti-deboli` (`main.tex:789-905`).
* `exists_orderDependentLS_isPConcordant`: Remark `ExtensionToWeak` (`main.tex:1437-1476`).
-/

@[expose] public section

namespace Papers.arxiv_2205_15679

universe u

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped BigOperators ENNReal

/-! ### Auxiliary combinatorial and algebraic helpers -/

private theorem rank_congr {m : ℕ} (σ : RankingPattern m) {A B : Finset (Fin m)} (hAB : A = B)
    (hA : 2 ≤ A.card) (hB : 2 ≤ B.card) (x : A) (y : B) (hxy : x.1 = y.1) :
    σ.rank A hA x = σ.rank B hB y := by
  subst hAB; cases Subtype.ext hxy; rfl

private theorem card_compl_toFinset {m k : ℕ} (t : PrefixTuple m k) :
    t.toFinsetᶜ.card = m - k := by
  rw [Finset.card_compl, t.card_toFinset, Fintype.card_fin]

private theorem toFinset_compl_eq_of_mem_avoidTuple {m : ℕ} {A : Finset (Fin m)}
    {t : PrefixTuple m (m - A.card)} (ht : t ∈ AvoidTuple A (m - A.card)) :
    t.toFinsetᶜ = A := by
  have hsub : A ⊆ t.toFinsetᶜ :=
    Finset.subset_compl_iff_disjoint_left.mpr (mem_avoidTuple_iff.mp ht)
  refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
  have hle : A.card ≤ m := by simpa [Fintype.card_fin] using Finset.card_le_univ A
  rw [card_compl_toFinset]; omega

private theorem card_avoidTuple_compl {m : ℕ} (A : Finset (Fin m)) :
    (AvoidTuple A (m - A.card)).card = (m - A.card).factorial := by
  let eA : (Aᶜ : Finset (Fin m)) ≃ Fin (m - A.card) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin])
  let e : {t : PrefixTuple m (m - A.card) // t ∈ AvoidTuple A (m - A.card)} ≃
      Equiv.Perm (Fin (m - A.card)) :=
    { toFun := fun t ↦
        Equiv.ofBijective
          (fun r ↦ eA ⟨t.1.1 r, Finset.mem_compl.mpr fun hrA ↦
            not_mem_toFinset_of_mem_avoidTuple t.2 hrA
              ((PrefixTuple.mem_toFinset_iff t.1 (t.1.1 r)).mpr ⟨r, rfl⟩)⟩)
          (Finite.injective_iff_bijective.mp fun _ _ h ↦
            t.1.2 (congrArg Subtype.val (eA.injective h)))
      invFun := fun π ↦
        ⟨⟨fun r ↦ (eA.symm (π r)).1,
          fun _ _ h ↦ π.injective (eA.symm.injective (Subtype.ext h))⟩,
          mem_avoidTuple_iff.mpr (Finset.disjoint_left.mpr fun x hx hxA ↦ by
            rcases (PrefixTuple.mem_toFinset_iff _ x).mp hx with ⟨r, rfl⟩
            exact (Finset.mem_compl.mp (eA.symm (π r)).2) hxA)⟩
      left_inv := fun t ↦ Subtype.ext (Subtype.ext (funext fun r ↦ by simp))
      right_inv := fun π ↦ Equiv.ext fun r ↦ by simp }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_perm, Fintype.card_fin]

private theorem avoidTuple_compl_nonempty {m : ℕ} (A : Finset (Fin m)) :
    (AvoidTuple A (m - A.card)).Nonempty :=
  Finset.card_pos.mp (by rw [card_avoidTuple_compl]; exact Nat.factorial_pos _)

private theorem le_choose_of_pos_of_lt {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r < m) :
    m ≤ m.choose r := by
  induction m generalizing r with
  | zero => omega
  | succ m ih =>
    by_cases h1 : r = 1
    · subst h1; simp
    · by_cases hm : r = m
      · subst hm; simp [Nat.choose_succ_self_right]
      · have hrec : (m + 1).choose r = m.choose (r - 1) + m.choose r := by
          obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
          exact Nat.choose_succ_succ m k
        have hpos : 1 ≤ m.choose (r - 1) := Nat.choose_pos (by omega)
        have hih : m ≤ m.choose r := ih hr1 (by omega)
        omega

private theorem factorial_mul_prod_sub_eq {ℓ k : ℕ} :
    ℓ.factorial * (∏ r : Fin k, (ℓ + k - r.1)) = (ℓ + k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_succ]
    have hshift : (∏ i : Fin k, (ℓ + (k + 1) - i.succ.1)) = ∏ i : Fin k, (ℓ + k - i.1) :=
      Finset.prod_congr rfl fun i _ ↦ by simp [Fin.val_succ]; omega
    have h0 : ℓ + (k + 1) - (0 : Fin (k + 1)).1 = ℓ + k + 1 := by simp; omega
    rw [hshift, h0,
      show ℓ.factorial * ((ℓ + k + 1) * ∏ i : Fin k, (ℓ + k - i.1)) =
        (ℓ + k + 1) * (ℓ.factorial * ∏ i : Fin k, (ℓ + k - i.1)) by ring,
      ih, ← Nat.factorial_succ]
    rfl

private theorem sum_Icc_le_two_mul_of_half {f : ℕ → ℝ} {a n : ℕ}
    (hstep : ∀ r ∈ Finset.Icc a (a + n - 1), f (r + 1) ≤ (1 / 2 : ℝ) * f r) :
    ∑ h ∈ Finset.Icc a (a + n), f h ≤ 2 * f a - f (a + n) := by
  induction n with
  | zero =>
    simp only [add_zero, Finset.Icc_self, Finset.sum_singleton]
    linarith
  | succ n ih =>
    have hIcc : Finset.Icc a (a + (n + 1)) = insert (a + n + 1) (Finset.Icc a (a + n)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : a + n + 1 ∉ Finset.Icc a (a + n) := by simp
    rw [hIcc, Finset.sum_insert hnot, ← add_assoc]
    have hih : ∑ h ∈ Finset.Icc a (a + n), f h ≤ 2 * f a - f (a + n) :=
      ih fun r hr ↦ hstep r (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1, by
        have := (Finset.mem_Icc.mp hr).2; omega⟩)
    have hlast : f (a + n + 1) ≤ (1 / 2 : ℝ) * f (a + n) :=
      hstep (a + n) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    linarith

private theorem continuousAt_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (x : ℝ)
    (h : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun t ↦ ∑ i ∈ s, f i t) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private theorem continuousAt_finset_prod' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (x : ℝ)
    (h : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun t ↦ ∏ i ∈ s, f i t) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-! ### Unbundled rate and winning-probability formulas for `LS(ε, σ)` -/

private def rawRate {m : ℕ} (σ : RankingPattern m) (ε : ℕ → ℝ) (I : Finset (Fin m))
    (j : Fin m) : ℝ :=
  if h : 2 ≤ Iᶜ.card ∧ j ∈ Iᶜ then
    1 - ((σ.rank Iᶜ h.1 ⟨j, h.2⟩ - 1 : ℕ) : ℝ) * ε Iᶜ.card
  else 1

private noncomputable def rawTotalRate (ε : ℕ → ℝ) (h : ℕ) : ℝ :=
  (h : ℝ) - ((h * (h - 1) : ℕ) : ℝ) / 2 * ε h

private noncomputable def rawPrefixWeight {m : ℕ} (σ : RankingPattern m) (ε : ℕ → ℝ) (k : ℕ)
    (t : PrefixTuple m k) : ℝ :=
  ∏ r : Fin k,
    rawRate σ ε (t.take r.1 (le_of_lt r.2)).toFinset (t.1 r) / rawTotalRate ε (m - r.1)

private noncomputable def rawWinProb {m : ℕ} (σ : RankingPattern m) (ε : ℕ → ℝ)
    (A : Finset (Fin m)) (j : Fin m) : ℝ :=
  ∑ k ∈ Finset.range (m - A.card + 1),
    ∑ t ∈ AvoidTuple A k,
      rawPrefixWeight σ ε k t * (rawRate σ ε t.toFinset j / rawTotalRate ε (m - k))

private theorem rawRate_eq_lsEpsilonParams_rate {m : ℕ} (σ : RankingPattern m) (ε : ℕ → ℝ)
    (hε : IsAdmissibleEps m ε) {I : Finset (Fin m)} {j : Fin m} (hj : j ∉ I) :
    rawRate σ ε I j = (lsEpsilonParams σ ε hε).rate I j hj := by
  have hjc : j ∈ Iᶜ := Finset.mem_compl.mpr hj
  unfold rawRate
  by_cases h2 : 2 ≤ Iᶜ.card
  · simp only [h2, hjc, and_self, ↓reduceDIte]
    exact (lsEpsilonParams_rate_of_two_le σ ε hε h2 hj).symm
  · simp only [h2, false_and, ↓reduceDIte]
    exact (lsEpsilonParams_rate_of_lt_two σ ε hε (not_le.mp h2) hj).symm

private theorem rawRate_pos {m : ℕ} (σ : RankingPattern m) {ε : ℕ → ℝ} (hε : IsAdmissibleEps m ε)
    (I : Finset (Fin m)) (j : Fin m) : 0 < rawRate σ ε I j := by
  by_cases hj : j ∉ I
  · rw [rawRate_eq_lsEpsilonParams_rate σ ε hε hj]
    by_cases h2 : 2 ≤ Iᶜ.card
    · rw [lsEpsilonParams_rate_of_two_le σ ε hε h2 hj]
      simpa [h2] using lsEpsilon_rate_pos σ hε hj
    · rw [lsEpsilonParams_rate_of_lt_two σ ε hε (not_le.mp h2) hj]
      exact one_pos
  · unfold rawRate
    have hjc : j ∉ Iᶜ := by simpa using hj
    simp [hjc]

private theorem half_lt_rawTotalRate {m : ℕ} {ε : ℕ → ℝ} (hε : IsAdmissibleEps m ε)
    {h : ℕ} (hh : h ∈ Finset.Icc 1 m) : (h : ℝ) / 2 < rawTotalRate ε h := by
  rcases Finset.mem_Icc.mp hh with ⟨h1, hm⟩
  unfold rawTotalRate
  by_cases h2 : 2 ≤ h
  · have hε_lt : ((h - 1 : ℕ) : ℝ) * ε h < 1 :=
      (hε.2 h (Finset.mem_Icc.mpr ⟨h2, hm⟩)).2
    have hpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmul : ((h * (h - 1) : ℕ) : ℝ) / 2 * ε h = (h : ℝ) / 2 * (((h - 1 : ℕ) : ℝ) * ε h) := by
      push_cast; ring
    rw [hmul]; nlinarith
  · have hh1 : h = 1 := by omega
    subst hh1; norm_num

private theorem rawTotalRate_pos {m : ℕ} {ε : ℕ → ℝ} (hε : IsAdmissibleEps m ε)
    {h : ℕ} (hh : h ∈ Finset.Icc 1 m) : 0 < rawTotalRate ε h := by
  have h1 : (0 : ℝ) < (h : ℝ) / 2 := by
    have := (Finset.mem_Icc.mp hh).1; positivity
  exact lt_trans h1 (half_lt_rawTotalRate hε hh)

private theorem rawTotalRate_le {m : ℕ} {ε : ℕ → ℝ} (hε : IsAdmissibleEps m ε)
    {h : ℕ} (hh : h ∈ Finset.Icc 1 m) : rawTotalRate ε h ≤ (h : ℝ) := by
  rcases Finset.mem_Icc.mp hh with ⟨h1, hm⟩
  unfold rawTotalRate
  by_cases h2 : 2 ≤ h
  · have hε0 : 0 ≤ ε h := (hε.2 h (Finset.mem_Icc.mpr ⟨h2, hm⟩)).1
    have hnn : 0 ≤ ((h * (h - 1) : ℕ) : ℝ) / 2 * ε h := by positivity
    linarith
  · have hh1 : h = 1 := by omega
    subst hh1; norm_num

private theorem rawPrefixWeight_zero {m : ℕ} (σ : RankingPattern m) (ε : ℕ → ℝ)
    (t : PrefixTuple m 0) : rawPrefixWeight σ ε 0 t = 1 := by
  simp [rawPrefixWeight]

private theorem rawPrefixWeight_snoc {m k : ℕ} (σ : RankingPattern m) (ε : ℕ → ℝ)
    (t : PrefixTuple m k) (j : Fin m) (hj : j ∉ t.toFinset) :
    rawPrefixWeight σ ε (k + 1) (t.snoc j hj) =
      rawPrefixWeight σ ε k t * (rawRate σ ε t.toFinset j / rawTotalRate ε (m - k)) := by
  unfold rawPrefixWeight
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun r _ ↦ ?_
    simp only [Fin.val_castSucc]
    rw [t.take_snoc_of_le j hj (le_of_lt r.2), t.snoc_castSucc j hj r]
  · simp only [Fin.val_last]
    rw [t.take_snoc j hj, t.snoc_last j hj]

private theorem rawPrefixWeight_pos {m k : ℕ} (σ : RankingPattern m) {ε : ℕ → ℝ}
    (hε : IsAdmissibleEps m ε) (hk : k ≤ m) (t : PrefixTuple m k) :
    0 < rawPrefixWeight σ ε k t := by
  unfold rawPrefixWeight
  refine Finset.prod_pos fun r _ ↦ div_pos (rawRate_pos σ hε _ _) ?_
  exact rawTotalRate_pos hε (Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le m r.1⟩)

private theorem lsPrefixWeight_lsEpsilon_eq_rawPrefixWeight {m : ℕ} {σ : RankingPattern m}
    (hσ : σ.IsStrict) {ε : ℕ → ℝ} (hε : IsAdmissibleEps m ε) (k : ℕ) (hk : k ≤ m)
    (t : PrefixTuple m k) :
    lsPrefixWeight (lsEpsilonParams σ ε hε).toOrderDependent k hk t =
      rawPrefixWeight σ ε k t := by
  induction k with
  | zero => rw [lsPrefixWeight_zero, rawPrefixWeight_zero]
  | succ k ih =>
    set u := t.take k (Nat.le_succ k)
    set j := t.1 (Fin.last k)
    have hj : j ∉ u.toFinset := t.not_mem_take_toFinset (Fin.last k)
    have ht : t = u.snoc j hj := ((PrefixTuple.snocEquiv m k).apply_symm_apply t).symm
    rw [ht, lsPrefixWeight_snoc _ k hk u j hj, rawPrefixWeight_snoc, ih (le_of_lt hk) u]
    congr 1
    simp only [LoadSharingParams.toOrderDependent_rate,
      LoadSharingParams.toOrderDependent_totalRate]
    rw [rawRate_eq_lsEpsilonParams_rate σ ε hε hj,
      totalRate_lsEpsilonParams hσ ε hε u.toFinset (by rw [card_compl_toFinset]; omega),
      card_compl_toFinset]
    rfl

private theorem winProb_lsEpsilon_eq_rawWinProb {m : ℕ} {σ : RankingPattern m} (hσ : σ.IsStrict)
    {ε : ℕ → ℝ} (hε : IsAdmissibleEps m ε) (A : Finset (Fin m)) {j : Fin m} (hj : j ∈ A) :
    winProb (lsEpsilonMeasure σ ε hε) (fun i x ↦ x i) A j = rawWinProb σ ε A j := by
  rw [show lsEpsilonMeasure σ ε hε = lsMeasure (lsEpsilonParams σ ε hε).toOrderDependent from rfl,
    winProb_lsMeasure (lsEpsilonParams σ ε hε).toOrderDependent A hj]
  unfold rawWinProb
  rw [← Finset.sum_attach (Finset.range (m - A.card + 1))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_attach (AvoidTuple A k.1)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hkm : k.1 < m := lt_m_of_mem_range_sub_card hj k.2
  have hjnot : j ∉ t.1.toFinset := not_mem_toFinset_of_mem_avoidTuple t.2 hj
  rw [lsPrefixWeight_lsEpsilon_eq_rawPrefixWeight hσ hε k.1 (le_of_lt hkm) t.1]
  simp only [LoadSharingParams.toOrderDependent_rate,
    LoadSharingParams.toOrderDependent_totalRate]
  rw [rawRate_eq_lsEpsilonParams_rate σ ε hε hjnot,
    totalRate_lsEpsilonParams hσ ε hε t.1.toFinset (by rw [card_compl_toFinset]; omega),
    card_compl_toFinset]
  rfl

private theorem rawRate_of_compl_eq {m : ℕ} (σ : RankingPattern m) (ε : ℕ → ℝ)
    {I A : Finset (Fin m)} (hIA : Iᶜ = A) (hA : 2 ≤ A.card) (j : A) :
    rawRate σ ε I j.1 = 1 - ((σ.rank A hA j - 1 : ℕ) : ℝ) * ε A.card := by
  have h2 : 2 ≤ Iᶜ.card := hIA ▸ hA
  have hjc : j.1 ∈ Iᶜ := hIA.symm ▸ j.2
  unfold rawRate
  simp only [h2, hjc, and_self, ↓reduceDIte]
  rw [rank_congr σ hIA h2 hA ⟨j.1, hjc⟩ j rfl, hIA]

/-! ### Part 1: Theorem `th1semplificato` and Remark `razionali` -/

private theorem winProb_lsEpsilon_lt_of_zero_gt {m : ℕ} {σ : RankingPattern m} (hσ : σ.IsStrict)
    {ε : ℕ → ℝ} (hε : IsAdmissibleEps m ε) {A : Finset (Fin m)} (hA : 2 ≤ A.card)
    (hpos : 0 < ε A.card) (hzero : ∀ h, A.card < h → h ≤ m → ε h = 0)
    {i j : A} (hij : σ.rank A hA i < σ.rank A hA j) :
    winProb (lsEpsilonMeasure σ ε hε) (fun k x ↦ x k) A j.1 <
      winProb (lsEpsilonMeasure σ ε hε) (fun k x ↦ x k) A i.1 := by
  rw [winProb_lsEpsilon_eq_rawWinProb hσ hε A j.2,
    winProb_lsEpsilon_eq_rawWinProb hσ hε A i.2]
  unfold rawWinProb
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have hle_m : A.card ≤ m := by simpa [Fintype.card_fin] using Finset.card_le_univ A
  have hhead :
      (∑ k ∈ Finset.range (m - A.card), ∑ t ∈ AvoidTuple A k,
        rawPrefixWeight σ ε k t * (rawRate σ ε t.toFinset j.1 / rawTotalRate ε (m - k))) =
      ∑ k ∈ Finset.range (m - A.card), ∑ t ∈ AvoidTuple A k,
        rawPrefixWeight σ ε k t * (rawRate σ ε t.toFinset i.1 / rawTotalRate ε (m - k)) := by
    refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    have hklt : k < m - A.card := Finset.mem_range.mp hk
    have hε0 : ε (m - k) = 0 := hzero (m - k) (by omega) (Nat.sub_le m k)
    have hrate_one : ∀ x : Fin m, rawRate σ ε t.toFinset x = 1 := fun x ↦ by
      unfold rawRate
      split_ifs with h
      · rw [card_compl_toFinset, hε0, mul_zero, sub_zero]
      · rfl
    rw [hrate_one j.1, hrate_one i.1]
  rw [hhead]
  have htail :
      (∑ t ∈ AvoidTuple A (m - A.card),
        rawPrefixWeight σ ε (m - A.card) t *
          (rawRate σ ε t.toFinset j.1 / rawTotalRate ε (m - (m - A.card)))) <
      ∑ t ∈ AvoidTuple A (m - A.card),
        rawPrefixWeight σ ε (m - A.card) t *
          (rawRate σ ε t.toFinset i.1 / rawTotalRate ε (m - (m - A.card))) := by
    refine Finset.sum_lt_sum_of_nonempty (avoidTuple_compl_nonempty A) fun t ht ↦ ?_
    have hcompl : t.toFinsetᶜ = A := toFinset_compl_eq_of_mem_avoidTuple ht
    have hw_pos : 0 < rawPrefixWeight σ ε (m - A.card) t :=
      rawPrefixWeight_pos σ hε (Nat.sub_le m A.card) t
    have htot_pos : 0 < rawTotalRate ε (m - (m - A.card)) :=
      rawTotalRate_pos hε (Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le m _⟩)
    have hri : 1 ≤ σ.rank A hA i := (σ.isRanking A hA).one_le i
    have hrlt : ((σ.rank A hA i - 1 : ℕ) : ℝ) < ((σ.rank A hA j - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : σ.rank A hA i - 1 < σ.rank A hA j - 1)
    have hrate_lt : rawRate σ ε t.toFinset j.1 < rawRate σ ε t.toFinset i.1 := by
      rw [rawRate_of_compl_eq σ ε hcompl hA j, rawRate_of_compl_eq σ ε hcompl hA i]
      nlinarith
    exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hrate_lt htot_pos) hw_pos
  linarith

private theorem continuous_rawRate_update {m : ℕ} (σ : RankingPattern m) (ε : ℕ → ℝ) (n : ℕ)
    (I : Finset (Fin m)) (j : Fin m) :
    Continuous (fun t : ℝ ↦ rawRate σ (fun h ↦ if h = n then t else ε h) I j) := by
  unfold rawRate
  split_ifs with h
  · by_cases hc : Iᶜ.card = n
    · simp only [hc, ↓reduceIte]; fun_prop
    · simp only [hc, ↓reduceIte]; exact continuous_const
  · exact continuous_const

private theorem continuous_rawTotalRate_update (ε : ℕ → ℝ) (n h : ℕ) :
    Continuous (fun t : ℝ ↦ rawTotalRate (fun r ↦ if r = n then t else ε r) h) := by
  unfold rawTotalRate
  by_cases hh : h = n
  · simp only [hh, ↓reduceIte]; fun_prop
  · simp only [hh, ↓reduceIte]; exact continuous_const

private theorem continuousAt_rawWinProb_update {m : ℕ} (σ : RankingPattern m) {ε : ℕ → ℝ}
    (hε : IsAdmissibleEps m ε) {n : ℕ} (hn0 : ε n = 0)
    {A : Finset (Fin m)} (hA : 1 ≤ A.card) (j : Fin m) :
    ContinuousAt (fun t : ℝ ↦ rawWinProb σ (fun h ↦ if h = n then t else ε h) A j) 0 := by
  have heq0 : (fun h ↦ if h = n then (0 : ℝ) else ε h) = ε := by
    funext h
    by_cases hh : h = n
    · subst hh; simp [hn0]
    · simp [hh]
  have hdiv : ∀ (I : Finset (Fin m)) (x : Fin m) (h : ℕ), h ∈ Finset.Icc 1 m →
      ContinuousAt (fun t : ℝ ↦
        rawRate σ (fun r ↦ if r = n then t else ε r) I x /
          rawTotalRate (fun r ↦ if r = n then t else ε r) h) 0 := fun I x h hh ↦ by
    refine (continuous_rawRate_update σ ε n I x).continuousAt.div
      (continuous_rawTotalRate_update ε n h).continuousAt ?_
    rw [heq0]
    exact ne_of_gt (rawTotalRate_pos hε hh)
  have hle_m : A.card ≤ m := by simpa [Fintype.card_fin] using Finset.card_le_univ A
  unfold rawWinProb
  refine continuousAt_finset_sum' _ _ 0 fun k hk ↦ continuousAt_finset_sum' _ _ 0 fun t _ ↦ ?_
  have hk_lt : k < m := by have := Finset.mem_range.mp hk; omega
  refine ContinuousAt.mul ?_
    (hdiv t.toFinset j (m - k) (Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le m k⟩))
  unfold rawPrefixWeight
  refine continuousAt_finset_prod' _ _ 0 fun r _ ↦
    hdiv (t.take r.1 (le_of_lt r.2)).toFinset (t.1 r) (m - r.1)
      (Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le m r.1⟩)

private theorem exists_rat_eps_up_to {m : ℕ} {σ : RankingPattern m} (hσ : σ.IsStrict) :
    ∀ n : ℕ, n ≤ m →
      ∃ (ε : ℕ → ℝ) (hε : IsAdmissibleEps m ε),
        (∀ h ∈ Finset.Icc 2 n, ∃ q : ℚ, 0 < q ∧ ε h = (q : ℝ)) ∧
        (∀ h, n < h → ε h = 0) ∧
        ∀ (A : Finset (Fin m)) (hA : 2 ≤ A.card), A.card ≤ n →
          ∀ i j : A, σ.rank A hA i < σ.rank A hA j →
            winProb (lsEpsilonMeasure σ ε hε) (fun k x ↦ x k) A j.1 <
              winProb (lsEpsilonMeasure σ ε hε) (fun k x ↦ x k) A i.1 := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨fun _ ↦ 0, isAdmissibleEps_zero m, ?_, fun _ _ ↦ rfl, fun A hA hle ↦ by omega⟩
    intro h hh; simp only [Finset.mem_Icc] at hh; omega
  | succ n ih =>
    intro hnm
    by_cases hn0 : n = 0
    · subst hn0
      refine ⟨fun _ ↦ 0, isAdmissibleEps_zero m, ?_, fun _ _ ↦ rfl, fun A hA hle ↦ by omega⟩
      intro h hh; simp only [Finset.mem_Icc] at hh; omega
    · by_cases hn1 : n = 1
      · subst hn1
        let ε₂ : ℕ → ℝ := fun h ↦ if h = 2 then (1 / 2 : ℝ) else 0
        have hε₂ : IsAdmissibleEps m ε₂ := by
          refine ⟨by simp [ε₂], fun h _ ↦ ?_⟩
          by_cases h2 : h = 2
          · subst h2; norm_num [ε₂]
          · simp [ε₂, h2]
        refine ⟨ε₂, hε₂, ?_, ?_, ?_⟩
        · intro h hh
          have h2 : h = 2 := by simp only [Finset.mem_Icc] at hh; omega
          subst h2; exact ⟨(1 / 2 : ℚ), by norm_num, by norm_num [ε₂]⟩
        · intro h hh; simp only [ε₂, show h ≠ 2 by omega, ↓reduceIte]
        · intro A hA hle i j hij
          have hA2 : A.card = 2 := by omega
          exact winProb_lsEpsilon_lt_of_zero_gt hσ hε₂ hA (by simp [ε₂, hA2])
            (fun h hh _ ↦ by simp [ε₂, show h ≠ 2 by omega]) hij
      · have hn2 : 2 ≤ n := by omega
        obtain ⟨εn, hεn, hrat_n, hzero_n, hconc_n⟩ := ih (by omega)
        let εt : ℝ → ℕ → ℝ := fun t h ↦ if h = n + 1 then t else εn h
        have hεt0 : εt 0 = εn := by
          funext h
          by_cases hh : h = n + 1
          · subst hh; simp [εt, hzero_n (n + 1) (by omega)]
          · simp [εt, hh]
        have hev_single : ∀ (A : Finset (Fin m)) (i j : Fin m),
            ∀ᶠ t in nhds (0 : ℝ),
              ∀ (hA : 2 ≤ A.card) (_ : A.card ≤ n) (hi : i ∈ A) (hj : j ∈ A),
                σ.rank A hA ⟨i, hi⟩ < σ.rank A hA ⟨j, hj⟩ →
                  rawWinProb σ (εt t) A j < rawWinProb σ (εt t) A i := by
          intro A i j
          by_cases hcond : ∃ (hA : 2 ≤ A.card) (_ : A.card ≤ n) (hi : i ∈ A) (hj : j ∈ A),
              σ.rank A hA ⟨i, hi⟩ < σ.rank A hA ⟨j, hj⟩
          · rcases hcond with ⟨hA, hle, hi, hj, hlt⟩
            have hcont : ContinuousAt
                (fun t : ℝ ↦ rawWinProb σ (εt t) A i - rawWinProb σ (εt t) A j) 0 :=
              (continuousAt_rawWinProb_update σ hεn (hzero_n (n + 1) (by omega))
                (by omega) i).sub
                (continuousAt_rawWinProb_update σ hεn (hzero_n (n + 1) (by omega))
                  (by omega) j)
            have hpos0 : 0 < rawWinProb σ (εt 0) A i - rawWinProb σ (εt 0) A j := by
              rw [hεt0, ← winProb_lsEpsilon_eq_rawWinProb hσ hεn A hi,
                ← winProb_lsEpsilon_eq_rawWinProb hσ hεn A hj]
              exact sub_pos.mpr (hconc_n A hA hle ⟨i, hi⟩ ⟨j, hj⟩ hlt)
            refine (hcont.eventually (Ioi_mem_nhds hpos0)).mono fun t ht _ _ _ _ _ ↦
              sub_pos.mp ht
          · refine Eventually.of_forall fun _ hA hle hi hj hlt ↦
              absurd ⟨hA, hle, hi, hj, hlt⟩ hcond
        have hev : ∀ᶠ t in nhds (0 : ℝ),
            ∀ (A : Finset (Fin m)) (i j : Fin m)
              (hA : 2 ≤ A.card) (_ : A.card ≤ n) (hi : i ∈ A) (hj : j ∈ A),
              σ.rank A hA ⟨i, hi⟩ < σ.rank A hA ⟨j, hj⟩ →
                rawWinProb σ (εt t) A j < rawWinProb σ (εt t) A i :=
          Filter.eventually_all.mpr fun A ↦
            Filter.eventually_all.mpr fun i ↦
              Filter.eventually_all.mpr fun j ↦ hev_single A i j
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
        have hb_pos : (0 : ℝ) < min δ ((n : ℝ)⁻¹) := lt_min hδ_pos (by positivity)
        obtain ⟨q, hq_pos, hq_lt⟩ := exists_rat_btwn hb_pos
        have hq_pos' : (0 : ℚ) < q := by exact_mod_cast hq_pos
        have hq_lt_δ : (q : ℝ) < δ := lt_of_lt_of_le hq_lt (min_le_left _ _)
        have hq_lt_inv : (q : ℝ) < (n : ℝ)⁻¹ := lt_of_lt_of_le hq_lt (min_le_right _ _)
        have hεq : IsAdmissibleEps m (εt (q : ℝ)) := by
          refine ⟨by simp [εt, show n ≠ 0 by omega, hεn.1], fun h hh ↦ ?_⟩
          by_cases hhn : h = n + 1
          · subst hhn
            simp only [εt, ↓reduceIte, Nat.add_sub_cancel]
            refine ⟨le_of_lt hq_pos, ?_⟩
            have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
            calc (n : ℝ) * (q : ℝ) < (n : ℝ) * (n : ℝ)⁻¹ :=
                  mul_lt_mul_of_pos_left hq_lt_inv hn_pos
              _ = 1 := mul_inv_cancel₀ (ne_of_gt hn_pos)
          · simp only [εt, hhn, ↓reduceIte]
            exact hεn.2 h hh
        refine ⟨εt (q : ℝ), hεq, ?_, ?_, ?_⟩
        · intro h hh
          rcases Finset.mem_Icc.mp hh with ⟨h2, hle⟩
          by_cases hhn : h = n + 1
          · subst hhn; exact ⟨q, hq_pos', by simp [εt]⟩
          · simp only [εt, hhn, ↓reduceIte]
            exact hrat_n h (Finset.mem_Icc.mpr ⟨h2, by omega⟩)
        · intro h hh
          simp only [εt, show h ≠ n + 1 by omega, ↓reduceIte]
          exact hzero_n h (by omega)
        · intro A hA hle i j hij
          by_cases hAn : A.card ≤ n
          · rw [winProb_lsEpsilon_eq_rawWinProb hσ hεq A j.2,
              winProb_lsEpsilon_eq_rawWinProb hσ hεq A i.2]
            have hdist : dist (q : ℝ) 0 < δ := by
              rw [Real.dist_eq, sub_zero, abs_of_pos hq_pos]; exact hq_lt_δ
            exact hδ hdist A i.1 j.1 hA hAn i.2 j.2 hij
          · have hAeq : A.card = n + 1 := by omega
            refine winProb_lsEpsilon_lt_of_zero_gt hσ hεq hA (by simp [εt, hAeq, hq_pos])
              (fun h hh _ ↦ ?_) hij
            simp only [εt, show h ≠ n + 1 by omega, ↓reduceIte]
            exact hzero_n h (by omega)

private theorem exists_rat_rawRate {m : ℕ} (σ : RankingPattern m) {ε : ℕ → ℝ}
    (hrat : ∀ h ∈ Finset.Icc 2 m, ∃ q : ℚ, ε h = (q : ℝ)) (I : Finset (Fin m)) (j : Fin m) :
    ∃ q : ℚ, rawRate σ ε I j = (q : ℝ) := by
  unfold rawRate
  split_ifs with h
  · have hle : Iᶜ.card ≤ m := by simpa [Fintype.card_fin] using Finset.card_le_univ Iᶜ
    obtain ⟨q, hq⟩ := hrat Iᶜ.card (Finset.mem_Icc.mpr ⟨h.1, hle⟩)
    refine ⟨1 - ((σ.rank Iᶜ h.1 ⟨j, h.2⟩ - 1 : ℕ) : ℚ) * q, ?_⟩
    rw [hq]; push_cast; rfl
  · exact ⟨1, by simp⟩

private theorem exists_rat_rawTotalRate {m : ℕ} {ε : ℕ → ℝ}
    (hrat : ∀ h ∈ Finset.Icc 2 m, ∃ q : ℚ, ε h = (q : ℝ))
    {h : ℕ} (hh : h ∈ Finset.Icc 1 m) :
    ∃ q : ℚ, rawTotalRate ε h = (q : ℝ) := by
  rcases Finset.mem_Icc.mp hh with ⟨h1, hm⟩
  unfold rawTotalRate
  by_cases h2 : 2 ≤ h
  · obtain ⟨q, hq⟩ := hrat h (Finset.mem_Icc.mpr ⟨h2, hm⟩)
    refine ⟨(h : ℚ) - ((h * (h - 1) : ℕ) : ℚ) / 2 * q, ?_⟩
    rw [hq]; push_cast; rfl
  · have hh1 : h = 1 := by omega
    subst hh1; exact ⟨1, by norm_num⟩

private theorem exists_rat_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h : ∀ i ∈ s, ∃ q : ℚ, f i = (q : ℝ)) :
    ∃ q : ℚ, (∏ i ∈ s, f i) = (q : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert a s ha ih =>
    obtain ⟨qa, hqa⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨qs, hqs⟩ := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    exact ⟨qa * qs, by rw [Finset.prod_insert ha, hqa, hqs, Rat.cast_mul]⟩

/-- Theorem `th1semplificato` and Remark `razionali`: for every strict ranking pattern `σ`, there
exists an admissible perturbation vector `ε` with positive rational entries on `{2, ..., m}` such
that every permutation probability of `LS(ε, σ)` is rational and any random tuple with law
`LS(ε, σ)` is `p`-concordant with `σ`. -/
theorem exists_rat_lsEpsilon_isPConcordant {m : ℕ} {σ : RankingPattern m} (hσ : σ.IsStrict) :
    ∃ (ε : ℕ → ℝ) (hε : IsAdmissibleEps m ε),
      (∀ h ∈ Finset.Icc 2 m, ∃ q : ℚ, 0 < q ∧ ε h = (q : ℝ)) ∧
      (∀ π : Equiv.Perm (Fin m), ∃ q : ℚ, 0 ≤ q ∧
        permProb (lsEpsilonMeasure σ ε hε) (fun k x ↦ x k) π = (q : ℝ)) ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (X : Fin m → Ω → ℝ),
        HasLaw (fun ω i ↦ X i ω) (lsEpsilonMeasure σ ε hε) P → IsPConcordant P X σ := by
  obtain ⟨ε, hε, hrat, _, hconc⟩ := exists_rat_eps_up_to hσ m le_rfl
  have hconc_law : IsPConcordant (lsEpsilonMeasure σ ε hε) (fun k x ↦ x k) σ := by
    refine (isPConcordant_iff_of_isStrict _ _ hσ).mpr fun A hA i j hij ↦ ?_
    have hle : A.card ≤ m := by simpa [Fintype.card_fin] using Finset.card_le_univ A
    exact hconc A hA hle i j hij
  have hrat' : ∀ h ∈ Finset.Icc 2 m, ∃ q : ℚ, ε h = (q : ℝ) := fun h hh ↦ by
    obtain ⟨q, _, hq⟩ := hrat h hh; exact ⟨q, hq⟩
  refine ⟨ε, hε, hrat, fun π ↦ ?_,
    fun P X hlaw ↦ (isPConcordant_iff_of_hasLaw hlaw σ).mpr hconc_law⟩
  have hperm : permProb (lsEpsilonMeasure σ ε hε) (fun k x ↦ x k) π =
      rawPrefixWeight σ ε m (PrefixTuple.ofPerm π m le_rfl) := by
    calc permProb (lsEpsilonMeasure σ ε hε) (fun k x ↦ x k) π
        = lsPermWeight (lsEpsilonParams σ ε hε).toOrderDependent π :=
            permProb_lsMeasure (lsEpsilonParams σ ε hε).toOrderDependent π
      _ = lsPrefixWeight (lsEpsilonParams σ ε hε).toOrderDependent m le_rfl
            (PrefixTuple.ofPerm π m le_rfl) := rfl
      _ = rawPrefixWeight σ ε m (PrefixTuple.ofPerm π m le_rfl) :=
            lsPrefixWeight_lsEpsilon_eq_rawPrefixWeight hσ hε m le_rfl _
  have hnn : 0 ≤ permProb (lsEpsilonMeasure σ ε hε) (fun k x ↦ x k) π := permProb_nonneg _ _ _
  have hex : ∃ q : ℚ, rawPrefixWeight σ ε m (PrefixTuple.ofPerm π m le_rfl) = (q : ℝ) := by
    unfold rawPrefixWeight
    refine exists_rat_finset_prod Finset.univ _ fun r _ ↦ ?_
    obtain ⟨q₁, hq₁⟩ := exists_rat_rawRate σ hrat' _ _
    obtain ⟨q₂, hq₂⟩ := exists_rat_rawTotalRate hrat'
      (Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le m r.1⟩)
    exact ⟨q₁ / q₂, by rw [hq₁, hq₂, Rat.cast_div]⟩
  obtain ⟨q, hq⟩ := hex
  have hqp : permProb (lsEpsilonMeasure σ ε hε) (fun k x ↦ x k) π = (q : ℝ) := hperm.trans hq
  exact ⟨q, Rat.cast_nonneg.mp (hqp ▸ hnn), hqp⟩

/-- Theorem `th1semplificato`: for every strict ranking pattern `σ`, there exists an admissible
positive perturbation vector `ε` such that any random tuple with law `LS(ε, σ)` is `p`-concordant
with `σ`. -/
theorem exists_lsEpsilon_isPConcordant {m : ℕ} {σ : RankingPattern m} (hσ : σ.IsStrict) :
    ∃ (ε : ℕ → ℝ) (hε : IsAdmissibleEps m ε),
      (∀ h ∈ Finset.Icc 2 m, 0 < ε h) ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (X : Fin m → Ω → ℝ),
        HasLaw (fun ω i ↦ X i ω) (lsEpsilonMeasure σ ε hε) P → IsPConcordant P X σ := by
  obtain ⟨ε, hε, hrat, _, hconc⟩ := exists_rat_lsEpsilon_isPConcordant hσ
  refine ⟨ε, hε, fun h hh ↦ ?_, hconc⟩
  obtain ⟨q, hq, heq⟩ := hrat h hh
  rw [heq]; exact_mod_cast hq

/-! ### Part 2: Quantitative concordance bound (Theorem `EpsilonEspliciti`) -/

private theorem rawPrefixWeight_lower_bound {m ℓ : ℕ} {σ : RankingPattern m}
    {ε : ℕ → ℝ} (hε : IsAdmissibleEps m ε) (hℓ2 : 2 ≤ ℓ) (hℓm : ℓ < m)
    (hsmall : ∀ h ∈ Finset.Icc 3 m, ((h - 1 : ℕ) : ℝ) * ε h < 1 / (32 * (m : ℝ)))
    (k : ℕ) (hk : k ≤ m - ℓ) (t : PrefixTuple m k) :
    (1 - 1 / (32 * (m : ℝ))) ^ k / (∏ r : Fin k, ((m - r.1 : ℕ) : ℝ)) ≤
      rawPrefixWeight σ ε k t := by
  have hm3 : 3 ≤ m := by omega
  have h1sub_pos : 0 < 1 - 1 / (32 * (m : ℝ)) := by
    have hm_pos : (1 : ℝ) < 32 * (m : ℝ) := by
      have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
      linarith
    have hlt1 : 1 / (32 * (m : ℝ)) < 1 := (div_lt_one (by linarith)).mpr hm_pos
    linarith
  induction k with
  | zero => simp [rawPrefixWeight_zero]
  | succ k ih =>
    set u := t.take k (Nat.le_succ k)
    set j := t.1 (Fin.last k)
    have hj : j ∉ u.toFinset := t.not_mem_take_toFinset (Fin.last k)
    have ht : t = u.snoc j hj := ((PrefixTuple.snocEquiv m k).apply_symm_apply t).symm
    rw [ht, rawPrefixWeight_snoc]
    have hmk_icc3 : m - k ∈ Finset.Icc 3 m := Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le m k⟩
    have hmk_icc1 : m - k ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le m k⟩
    have hrate_lb : 1 - 1 / (32 * (m : ℝ)) ≤ rawRate σ ε u.toFinset j := by
      have hcard : u.toFinsetᶜ.card = m - k := card_compl_toFinset u
      have h2 : 2 ≤ u.toFinsetᶜ.card := by omega
      have hjc : j ∈ u.toFinsetᶜ := Finset.mem_compl.mpr hj
      unfold rawRate
      simp only [h2, hjc, and_self, ↓reduceDIte]
      have hrank := (σ.isRanking u.toFinsetᶜ h2).le_card ⟨j, hjc⟩
      have hsub : ((σ.rank u.toFinsetᶜ h2 ⟨j, hjc⟩ - 1 : ℕ) : ℝ) ≤
          ((u.toFinsetᶜ.card - 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_le_sub_right hrank 1
      have hε0 : 0 ≤ ε u.toFinsetᶜ.card :=
        (hε.2 u.toFinsetᶜ.card (Finset.mem_Icc.mpr ⟨h2, by omega⟩)).1
      have hsm : ((u.toFinsetᶜ.card - 1 : ℕ) : ℝ) * ε u.toFinsetᶜ.card < 1 / (32 * (m : ℝ)) := by
        rw [hcard]; exact hsmall (m - k) hmk_icc3
      linarith [mul_le_mul_of_nonneg_right hsub hε0]
    have htot_pos : 0 < rawTotalRate ε (m - k) := rawTotalRate_pos hε hmk_icc1
    have htot_le : rawTotalRate ε (m - k) ≤ ((m - k : ℕ) : ℝ) := rawTotalRate_le hε hmk_icc1
    have hmk_pos : (0 : ℝ) < ((m - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hstep : (1 - 1 / (32 * (m : ℝ))) / ((m - k : ℕ) : ℝ) ≤
        rawRate σ ε u.toFinset j / rawTotalRate ε (m - k) := by
      calc (1 - 1 / (32 * (m : ℝ))) / ((m - k : ℕ) : ℝ)
          ≤ (1 - 1 / (32 * (m : ℝ))) / rawTotalRate ε (m - k) :=
            div_le_div_of_nonneg_left (le_of_lt h1sub_pos) htot_pos htot_le
        _ ≤ rawRate σ ε u.toFinset j / rawTotalRate ε (m - k) :=
            div_le_div_of_nonneg_right hrate_lb (le_of_lt htot_pos)
    have hmul := mul_le_mul (ih (by omega) u) hstep
      (div_nonneg (le_of_lt h1sub_pos) (le_of_lt hmk_pos))
      (le_of_lt (rawPrefixWeight_pos σ hε (by omega) u))
    rw [Fin.prod_univ_castSucc, pow_succ]
    have hcast_eq : (∏ r : Fin k, ((m - r.castSucc.1 : ℕ) : ℝ)) *
        ((m - (Fin.last k).1 : ℕ) : ℝ) =
        (∏ r : Fin k, ((m - r.1 : ℕ) : ℝ)) * ((m - k : ℕ) : ℝ) := by
      simp [Fin.val_castSucc, Fin.val_last]
    rw [hcast_eq, ← div_mul_div_comm]
    exact hmul

private theorem eps_decay_of_explicit_bound {m : ℕ} (hm3 : 3 ≤ m) {ε : ℕ → ℝ}
    (hε : IsAdmissibleEps m ε) (hpos : ∀ h ∈ Finset.Icc 2 m, 0 < ε h)
    (hbound : ∀ ℓ ∈ Finset.Icc 2 (m - 1),
      8 * (ℓ : ℝ) * ε (ℓ + 1) <
        (((m - ℓ).factorial * (ℓ - 1).factorial : ℕ) : ℝ) /
          (2 * (m.factorial : ℝ)) * ε ℓ) :
    (∀ h ∈ Finset.Icc 3 m, ((h - 1 : ℕ) : ℝ) * ε h < 1 / (32 * (m : ℝ))) ∧
    (∀ r ∈ Finset.Icc 2 (m - 1), ε (r + 1) ≤ (1 / 2 : ℝ) * ε r) := by
  have hfac_ratio : ∀ r ∈ Finset.Icc 2 (m - 1),
      (((m - r).factorial * (r - 1).factorial : ℕ) : ℝ) / (m.factorial : ℝ) ≤
        1 / ((m : ℝ) * (r : ℝ)) := by
    intro r hr
    rcases Finset.mem_Icc.mp hr with ⟨hr2, hrm⟩
    have hmr_pos : (0 : ℝ) < (m : ℝ) * (r : ℝ) := by positivity
    have hmfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    rw [div_le_div_iff₀ hmfac_pos hmr_pos, one_mul]
    have hnat : (m - r).factorial * (r - 1).factorial * (m * r) ≤ m.factorial := by
      have hch : m ≤ m.choose r := le_choose_of_pos_of_lt (by omega) (by omega)
      have hrfac : r * (r - 1).factorial = r.factorial := Nat.mul_factorial_pred (by omega)
      have hchoose_eq : m.choose r * (r.factorial * (m - r).factorial) = m.factorial := by
        have := Nat.choose_mul_factorial_mul_factorial (by omega : r ≤ m); linarith
      calc (m - r).factorial * (r - 1).factorial * (m * r)
          = m * (r * (r - 1).factorial * (m - r).factorial) := by ring
        _ = m * (r.factorial * (m - r).factorial) := by rw [hrfac]
        _ ≤ m.choose r * (r.factorial * (m - r).factorial) := Nat.mul_le_mul_right _ hch
        _ = m.factorial := hchoose_eq
    exact_mod_cast hnat
  have hratio : ∀ r ∈ Finset.Icc 2 (m - 1),
      (r : ℝ) * ε (r + 1) < (1 / (16 * (m : ℝ) * (r : ℝ))) * ε r := by
    intro r hr
    have hεr_pos : 0 < ε r :=
      hpos r (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1, by
        have := (Finset.mem_Icc.mp hr).2; omega⟩)
    have hdiv : (((m - r).factorial * (r - 1).factorial : ℕ) : ℝ) /
          (2 * (m.factorial : ℝ)) ≤ 1 / (2 * (m : ℝ) * (r : ℝ)) := by
      have h1 : (((m - r).factorial * (r - 1).factorial : ℕ) : ℝ) / (2 * (m.factorial : ℝ)) =
          (1 / 2) * ((((m - r).factorial * (r - 1).factorial : ℕ) : ℝ) / (m.factorial : ℝ)) := by
        ring
      have h2 : 1 / (2 * (m : ℝ) * (r : ℝ)) = (1 / 2) * (1 / ((m : ℝ) * (r : ℝ))) := by ring
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_left (hfac_ratio r hr) (by norm_num)
    have hlt' : 8 * ((r : ℝ) * ε (r + 1)) < 8 * ((1 / (16 * (m : ℝ) * (r : ℝ))) * ε r) := by
      calc 8 * ((r : ℝ) * ε (r + 1)) = 8 * (r : ℝ) * ε (r + 1) := by ring
        _ < (((m - r).factorial * (r - 1).factorial : ℕ) : ℝ) /
              (2 * (m.factorial : ℝ)) * ε r := hbound r hr
        _ ≤ (1 / (2 * (m : ℝ) * (r : ℝ))) * ε r :=
              mul_le_mul_of_nonneg_right hdiv (le_of_lt hεr_pos)
        _ = 8 * ((1 / (16 * (m : ℝ) * (r : ℝ))) * ε r) := by ring
    linarith
  refine ⟨fun h hh ↦ ?_, fun r hr ↦ ?_⟩
  · rcases Finset.mem_Icc.mp hh with ⟨h3, hhm⟩
    set r := h - 1
    have hr : r ∈ Finset.Icc 2 (m - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hr1 : r + 1 = h := by omega
    have hεr_lt1 : ε r < 1 := by
      have hadm := hε.2 r (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hrge : (1 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ r - 1)
      nlinarith
    have hεr_pos : 0 < ε r := hpos r (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hcoeff : 1 / (16 * (m : ℝ) * (r : ℝ)) ≤ 1 / (32 * (m : ℝ)) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 2 ≤ r)
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith
    calc ((h - 1 : ℕ) : ℝ) * ε h = (r : ℝ) * ε (r + 1) := by rw [hr1]
      _ < (1 / (16 * (m : ℝ) * (r : ℝ))) * ε r := hratio r hr
      _ ≤ (1 / (32 * (m : ℝ))) * ε r := mul_le_mul_of_nonneg_right hcoeff (le_of_lt hεr_pos)
      _ < (1 / (32 * (m : ℝ))) * 1 := mul_lt_mul_of_pos_left hεr_lt1 (by positivity)
      _ = 1 / (32 * (m : ℝ)) := mul_one _
  · rcases Finset.mem_Icc.mp hr with ⟨hr2, hrm⟩
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have hεr_pos : 0 < ε r := hpos r (Finset.mem_Icc.mpr ⟨hr2, by omega⟩)
    have hcoeff : 1 / (16 * (m : ℝ) * (r : ℝ)) ≤ (r : ℝ) * (1 / 2) := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
      have hle1 : 1 / (16 * (m : ℝ) * (r : ℝ)) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by nlinarith)
      nlinarith
    have h2 : (r : ℝ) * ε (r + 1) ≤ (r : ℝ) * ((1 / 2 : ℝ) * ε r) := by
      calc (r : ℝ) * ε (r + 1)
          ≤ (1 / (16 * (m : ℝ) * (r : ℝ))) * ε r := le_of_lt (hratio r hr)
        _ ≤ ((r : ℝ) * (1 / 2)) * ε r := mul_le_mul_of_nonneg_right hcoeff (le_of_lt hεr_pos)
        _ = (r : ℝ) * ((1 / 2 : ℝ) * ε r) := by ring
    exact le_of_mul_le_mul_left h2 hr_pos

private theorem last_term_lower_bound_of_explicit {m : ℕ} {σ : RankingPattern m}
    {ε : ℕ → ℝ} (hε : IsAdmissibleEps m ε) {A : Finset (Fin m)} (hA : 2 ≤ A.card)
    (hℓ_lt : A.card < m) (hεℓ_nn : 0 ≤ ε A.card)
    (hsmall : ∀ h ∈ Finset.Icc 3 m, ((h - 1 : ℕ) : ℝ) * ε h < 1 / (32 * (m : ℝ)))
    {i j : A} (hij : σ.rank A hA i < σ.rank A hA j) :
    (((m - A.card).factorial * (A.card - 1).factorial : ℕ) : ℝ) /
        (2 * (m.factorial : ℝ)) * ε A.card ≤
      (∑ t ∈ AvoidTuple A (m - A.card),
        rawPrefixWeight σ ε (m - A.card) t *
          (rawRate σ ε t.toFinset i.1 / rawTotalRate ε (m - (m - A.card)))) -
      (∑ t ∈ AvoidTuple A (m - A.card),
        rawPrefixWeight σ ε (m - A.card) t *
          (rawRate σ ε t.toFinset j.1 / rawTotalRate ε (m - (m - A.card)))) := by
  set ℓ := A.card with hℓ_def
  have hℓm : ℓ ≤ m := le_of_lt hℓ_lt
  have hm3 : 3 ≤ m := by omega
  rw [← Finset.sum_sub_distrib]
  have hterm_lb : ∀ t ∈ AvoidTuple A (m - ℓ),
      (((ℓ - 1).factorial : ℕ) : ℝ) / (2 * (m.factorial : ℝ)) * ε ℓ ≤
        rawPrefixWeight σ ε (m - ℓ) t *
          (rawRate σ ε t.toFinset i.1 / rawTotalRate ε (m - (m - ℓ))) -
        rawPrefixWeight σ ε (m - ℓ) t *
          (rawRate σ ε t.toFinset j.1 / rawTotalRate ε (m - (m - ℓ))) := by
    intro t ht
    have hcompl : t.toFinsetᶜ = A := toFinset_compl_eq_of_mem_avoidTuple ht
    have hmml : m - (m - ℓ) = ℓ := by omega
    rw [hmml, ← mul_sub, ← sub_div]
    have hrate_diff : ε ℓ ≤ rawRate σ ε t.toFinset i.1 - rawRate σ ε t.toFinset j.1 := by
      rw [rawRate_of_compl_eq σ ε hcompl hA i, rawRate_of_compl_eq σ ε hcompl hA j, ← hℓ_def]
      have hri : 1 ≤ σ.rank A hA i := (σ.isRanking A hA).one_le i
      have hcast : ((σ.rank A hA i - 1 : ℕ) : ℝ) + 1 ≤ ((σ.rank A hA j - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : σ.rank A hA i - 1 + 1 ≤ σ.rank A hA j - 1)
      nlinarith
    have htot_pos : 0 < rawTotalRate ε ℓ :=
      rawTotalRate_pos hε (Finset.mem_Icc.mpr ⟨by omega, hℓm⟩)
    have htot_le : rawTotalRate ε ℓ ≤ (ℓ : ℝ) :=
      rawTotalRate_le hε (Finset.mem_Icc.mpr ⟨by omega, hℓm⟩)
    have hfrac_lb : ε ℓ / (ℓ : ℝ) ≤
        (rawRate σ ε t.toFinset i.1 - rawRate σ ε t.toFinset j.1) / rawTotalRate ε ℓ := by
      calc ε ℓ / (ℓ : ℝ) ≤ ε ℓ / rawTotalRate ε ℓ :=
            div_le_div_of_nonneg_left hεℓ_nn htot_pos htot_le
        _ ≤ (rawRate σ ε t.toFinset i.1 - rawRate σ ε t.toFinset j.1) / rawTotalRate ε ℓ :=
            div_le_div_of_nonneg_right hrate_diff (le_of_lt htot_pos)
    have hbern : (1 / 2 : ℝ) ≤ (1 - 1 / (32 * (m : ℝ))) ^ (m - ℓ) := by
      have hge : (-2 : ℝ) ≤ -(1 / (32 * (m : ℝ))) := by
        have hm_ge : (1 : ℝ) ≤ 32 * (m : ℝ) := by
          have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
          linarith
        have hle1 : 1 / (32 * (m : ℝ)) ≤ 1 := (div_le_one (by linarith)).mpr hm_ge
        linarith
      have hb := one_add_mul_le_pow hge (m - ℓ)
      rw [show (1 : ℝ) + -(1 / (32 * (m : ℝ))) = 1 - 1 / (32 * (m : ℝ)) by ring] at hb
      have hml_le : ((m - ℓ : ℕ) : ℝ) / (32 * (m : ℝ)) ≤ 1 / 32 := by
        have h1 : ((m - ℓ : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m ℓ
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have : ((m - ℓ : ℕ) : ℝ) * -(1 / (32 * (m : ℝ))) =
          -(((m - ℓ : ℕ) : ℝ) / (32 * (m : ℝ))) := by ring
      linarith
    have hprod_eq : (∏ r : Fin (m - ℓ), ((m - r.1 : ℕ) : ℝ)) =
        (m.factorial : ℝ) / (ℓ.factorial : ℝ) := by
      have hnat : ℓ.factorial * (∏ r : Fin (m - ℓ), (m - r.1)) = m.factorial := by
        have h := factorial_mul_prod_sub_eq (ℓ := ℓ) (k := m - ℓ)
        rwa [Nat.add_sub_of_le hℓm] at h
      have hcast : (ℓ.factorial : ℝ) * (∏ r : Fin (m - ℓ), ((m - r.1 : ℕ) : ℝ)) =
          (m.factorial : ℝ) := by exact_mod_cast hnat
      exact eq_div_of_mul_eq (ne_of_gt (Nat.cast_pos.mpr (Nat.factorial_pos ℓ))) (by linarith)
    have hw_lb : (ℓ.factorial : ℝ) / (2 * (m.factorial : ℝ)) ≤
        rawPrefixWeight σ ε (m - ℓ) t := by
      have h1 := rawPrefixWeight_lower_bound (σ := σ) hε hA hℓ_lt hsmall (m - ℓ) le_rfl t
      rw [hprod_eq] at h1
      have hden_pos : (0 : ℝ) < (m.factorial : ℝ) / (ℓ.factorial : ℝ) :=
        div_pos (Nat.cast_pos.mpr (Nat.factorial_pos m))
          (Nat.cast_pos.mpr (Nat.factorial_pos ℓ))
      have h2 : (ℓ.factorial : ℝ) / (2 * (m.factorial : ℝ)) =
          (1 / 2 : ℝ) / ((m.factorial : ℝ) / (ℓ.factorial : ℝ)) := by
        have hℓf : (ℓ.factorial : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (Nat.factorial_pos ℓ))
        have hmf : (m.factorial : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (Nat.factorial_pos m))
        field_simp [hℓf, hmf]
      rw [h2]
      exact le_trans (div_le_div_of_nonneg_right hbern (le_of_lt hden_pos)) h1
    have hmul_lb := mul_le_mul hw_lb hfrac_lb (by positivity)
      (le_of_lt (rawPrefixWeight_pos σ hε (Nat.sub_le m ℓ) t))
    have hsimp : (ℓ.factorial : ℝ) / (2 * (m.factorial : ℝ)) * (ε ℓ / (ℓ : ℝ)) =
        (((ℓ - 1).factorial : ℕ) : ℝ) / (2 * (m.factorial : ℝ)) * ε ℓ := by
      have hℓfac : (ℓ.factorial : ℝ) = (ℓ : ℝ) * (((ℓ - 1).factorial : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_factorial_pred (by omega : ℓ ≠ 0)).symm
      have hℓne : (ℓ : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (by omega))
      rw [hℓfac]; field_simp [hℓne]
    rwa [hsimp] at hmul_lb
  calc (((m - ℓ).factorial * (ℓ - 1).factorial : ℕ) : ℝ) / (2 * (m.factorial : ℝ)) * ε ℓ
      = ((m - ℓ).factorial : ℝ) *
          ((((ℓ - 1).factorial : ℕ) : ℝ) / (2 * (m.factorial : ℝ)) * ε ℓ) := by
        push_cast; ring
    _ = ∑ _t ∈ AvoidTuple A (m - ℓ),
          ((((ℓ - 1).factorial : ℕ) : ℝ) / (2 * (m.factorial : ℝ)) * ε ℓ) := by
        rw [Finset.sum_const, card_avoidTuple_compl, nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum hterm_lb

private theorem early_terms_upper_bound_of_explicit {m : ℕ} {σ : RankingPattern m}
    (hσ : σ.IsStrict) {ε : ℕ → ℝ} (hε : IsAdmissibleEps m ε) {A : Finset (Fin m)}
    (hA : 2 ≤ A.card) (hℓ_lt : A.card < m)
    (hhalf : ∀ r ∈ Finset.Icc 2 (m - 1), ε (r + 1) ≤ (1 / 2 : ℝ) * ε r) (i j : A) :
    (∑ k ∈ Finset.range (m - A.card), ∑ t ∈ AvoidTuple A k,
      rawPrefixWeight σ ε k t * (rawRate σ ε t.toFinset j.1 / rawTotalRate ε (m - k))) -
    (∑ k ∈ Finset.range (m - A.card), ∑ t ∈ AvoidTuple A k,
      rawPrefixWeight σ ε k t * (rawRate σ ε t.toFinset i.1 / rawTotalRate ε (m - k))) ≤
    8 * (A.card : ℝ) * ε (A.card + 1) := by
  set ℓ := A.card with hℓ_def
  rw [← Finset.sum_sub_distrib]
  have hk_ub : ∀ k ∈ Finset.range (m - ℓ),
      (∑ t ∈ AvoidTuple A k,
        rawPrefixWeight σ ε k t * (rawRate σ ε t.toFinset j.1 / rawTotalRate ε (m - k))) -
      (∑ t ∈ AvoidTuple A k,
        rawPrefixWeight σ ε k t * (rawRate σ ε t.toFinset i.1 / rawTotalRate ε (m - k))) ≤
      2 * ε (m - k) := by
    intro k hk
    have hklt : k < m - ℓ := Finset.mem_range.mp hk
    have hmk_icc2 : m - k ∈ Finset.Icc 2 m := Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le m k⟩
    have hmk_icc1 : m - k ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le m k⟩
    have hε_nn : 0 ≤ ε (m - k) := (hε.2 (m - k) hmk_icc2).1
    rw [← Finset.sum_sub_distrib]
    have ht_ub : ∀ t ∈ AvoidTuple A k,
        rawPrefixWeight σ ε k t * (rawRate σ ε t.toFinset j.1 / rawTotalRate ε (m - k)) -
        rawPrefixWeight σ ε k t * (rawRate σ ε t.toFinset i.1 / rawTotalRate ε (m - k)) ≤
        rawPrefixWeight σ ε k t * (2 * ε (m - k)) := by
      intro t ht
      rw [← mul_sub, ← sub_div]
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (rawPrefixWeight_pos σ hε (by omega) t))
      have hcard : t.toFinsetᶜ.card = m - k := card_compl_toFinset t
      have h2 : 2 ≤ t.toFinsetᶜ.card := by omega
      have hjc : j.1 ∈ t.toFinsetᶜ :=
        Finset.mem_compl.mpr (not_mem_toFinset_of_mem_avoidTuple ht j.2)
      have hic : i.1 ∈ t.toFinsetᶜ :=
        Finset.mem_compl.mpr (not_mem_toFinset_of_mem_avoidTuple ht i.2)
      have hrj_le : rawRate σ ε t.toFinset j.1 ≤ 1 := by
        unfold rawRate
        simp only [h2, hjc, and_self, ↓reduceDIte]
        have : 0 ≤ ((σ.rank t.toFinsetᶜ h2 ⟨j.1, hjc⟩ - 1 : ℕ) : ℝ) * ε t.toFinsetᶜ.card := by
          rw [hcard]; positivity
        linarith
      have hri_ge : 1 - ((m - k : ℕ) : ℝ) * ε (m - k) ≤ rawRate σ ε t.toFinset i.1 := by
        unfold rawRate
        simp only [h2, hic, and_self, ↓reduceDIte]
        have hle_c := (σ.isRanking t.toFinsetᶜ h2).le_card ⟨i.1, hic⟩
        have hsub : ((σ.rank t.toFinsetᶜ h2 ⟨i.1, hic⟩ - 1 : ℕ) : ℝ) ≤ ((m - k : ℕ) : ℝ) := by
          exact_mod_cast (by omega : σ.rank t.toFinsetᶜ h2 ⟨i.1, hic⟩ - 1 ≤ m - k)
        rw [congrArg ε hcard]
        linarith [mul_le_mul_of_nonneg_right hsub hε_nn]
      have hdiff_le : rawRate σ ε t.toFinset j.1 - rawRate σ ε t.toFinset i.1 ≤
          ((m - k : ℕ) : ℝ) * ε (m - k) := by linarith
      have htot_lb : ((m - k : ℕ) : ℝ) / 2 < rawTotalRate ε (m - k) :=
        half_lt_rawTotalRate hε hmk_icc1
      have hmk_pos : (0 : ℝ) < ((m - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      calc (rawRate σ ε t.toFinset j.1 - rawRate σ ε t.toFinset i.1) / rawTotalRate ε (m - k)
          ≤ (((m - k : ℕ) : ℝ) * ε (m - k)) / rawTotalRate ε (m - k) :=
            div_le_div_of_nonneg_right hdiff_le (le_of_lt (rawTotalRate_pos hε hmk_icc1))
        _ ≤ (((m - k : ℕ) : ℝ) * ε (m - k)) / (((m - k : ℕ) : ℝ) / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (le_of_lt htot_lb)
        _ = 2 * ε (m - k) := by
            have hne : ((m - k : ℕ) : ℝ) ≠ 0 := ne_of_gt hmk_pos
            field_simp [hne]
    have hsum_w : ∑ t ∈ AvoidTuple A k, rawPrefixWeight σ ε k t ≤ 1 := by
      calc ∑ t ∈ AvoidTuple A k, rawPrefixWeight σ ε k t
          ≤ ∑ t : PrefixTuple m k, rawPrefixWeight σ ε k t :=
            Finset.sum_le_univ_sum_of_nonneg fun t ↦
              le_of_lt (rawPrefixWeight_pos σ hε (by omega) t)
        _ = ∑ t : PrefixTuple m k,
              lsPrefixWeight (lsEpsilonParams σ ε hε).toOrderDependent k (by omega) t :=
            Finset.sum_congr rfl fun t _ ↦
              (lsPrefixWeight_lsEpsilon_eq_rawPrefixWeight hσ hε k (by omega) t).symm
        _ = 1 := sum_lsPrefixWeight_eq_one _ k (by omega)
    calc _ ≤ ∑ t ∈ AvoidTuple A k, rawPrefixWeight σ ε k t * (2 * ε (m - k)) :=
            Finset.sum_le_sum ht_ub
      _ = (∑ t ∈ AvoidTuple A k, rawPrefixWeight σ ε k t) * (2 * ε (m - k)) :=
            (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * (2 * ε (m - k)) := mul_le_mul_of_nonneg_right hsum_w (by positivity)
      _ = 2 * ε (m - k) := one_mul _
  have hreindex : (∑ k ∈ Finset.range (m - ℓ), (2 * ε (m - k))) =
      2 * ∑ h ∈ Finset.Icc (ℓ + 1) m, ε h := by
    rw [← Finset.mul_sum]; congr 1
    refine Finset.sum_bij (fun k _ ↦ m - k) ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro k hk; have := Finset.mem_range.mp hk
      exact Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le m k⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      have := Finset.mem_range.mp hk₁; have := Finset.mem_range.mp hk₂; omega
    · intro h hh; rcases Finset.mem_Icc.mp hh with ⟨h1, h2⟩
      exact ⟨m - h, Finset.mem_range.mpr (by omega), by omega⟩
  have hgeom : ∑ h ∈ Finset.Icc (ℓ + 1) m, ε h ≤ 2 * ε (ℓ + 1) := by
    have hstep := sum_Icc_le_two_mul_of_half (f := ε) (a := ℓ + 1) (n := m - (ℓ + 1))
      fun r hr ↦ hhalf r (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hr).1; omega,
        by have := (Finset.mem_Icc.mp hr).2; omega⟩)
    rw [show ℓ + 1 + (m - (ℓ + 1)) = m by omega] at hstep
    have hεm_nn : 0 ≤ ε m := (hε.2 m (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).1
    linarith
  have hεℓ1_nn : 0 ≤ ε (ℓ + 1) := (hε.2 (ℓ + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).1
  have hℓ_ge2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hA
  calc _ ≤ ∑ k ∈ Finset.range (m - ℓ), (2 * ε (m - k)) := Finset.sum_le_sum hk_ub
    _ = 2 * ∑ h ∈ Finset.Icc (ℓ + 1) m, ε h := hreindex
    _ ≤ 2 * (2 * ε (ℓ + 1)) := mul_le_mul_of_nonneg_left hgeom (by norm_num)
    _ ≤ 8 * (ℓ : ℝ) * ε (ℓ + 1) := by nlinarith

/-- Theorem `EpsilonEspliciti`: for any strict ranking pattern `σ` and any positive admissible
perturbation vector `ε` satisfying the explicit decay inequalities `stimaepsilonNv`, any random
tuple distributed according to `LS(ε, σ)` is `p`-concordant with `σ`. -/
theorem isPConcordant_lsEpsilon_of_explicit_bound {m : ℕ} {σ : RankingPattern m}
    (hσ : σ.IsStrict) {ε : ℕ → ℝ} (hε : IsAdmissibleEps m ε)
    (hpos : ∀ h ∈ Finset.Icc 2 m, 0 < ε h)
    (hbound : ∀ ℓ ∈ Finset.Icc 2 (m - 1),
      8 * (ℓ : ℝ) * ε (ℓ + 1) <
        (((m - ℓ).factorial * (ℓ - 1).factorial : ℕ) : ℝ) /
          (2 * (m.factorial : ℝ)) * ε ℓ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Fin m → Ω → ℝ)
    (hlaw : HasLaw (fun ω i ↦ X i ω) (lsEpsilonMeasure σ ε hε) P) :
    IsPConcordant P X σ := by
  rw [isPConcordant_iff_of_hasLaw hlaw σ, isPConcordant_iff_of_isStrict _ _ hσ]
  intro A hA i j hij
  set ℓ := A.card with hℓ_def
  have hℓm : ℓ ≤ m := by simpa [Fintype.card_fin] using Finset.card_le_univ A
  by_cases hℓ_eq : ℓ = m
  · exact winProb_lsEpsilon_lt_of_zero_gt hσ hε hA
      (hpos ℓ (Finset.mem_Icc.mpr ⟨hA, hℓm⟩)) (fun h hh hm ↦ by omega) hij
  · have hℓ_lt : ℓ < m := lt_of_le_of_ne hℓm hℓ_eq
    obtain ⟨hsmall, hhalf⟩ := eps_decay_of_explicit_bound (by omega) hε hpos hbound
    rw [winProb_lsEpsilon_eq_rawWinProb hσ hε A j.2,
      winProb_lsEpsilon_eq_rawWinProb hσ hε A i.2]
    unfold rawWinProb
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hlast := last_term_lower_bound_of_explicit hε hA hℓ_lt
      (le_of_lt (hpos ℓ (Finset.mem_Icc.mpr ⟨hA, hℓm⟩))) hsmall hij
    have hearly := early_terms_upper_bound_of_explicit hσ hε hA hℓ_lt hhalf i j
    have hbd := hbound ℓ (Finset.mem_Icc.mpr ⟨hA, by omega⟩)
    linarith

/-! ### Part 3: Canonical parameters `zConst`, `canonicalEps`, and Corollary `MainCrollary` -/

/-- Canonical integer base `z_m = 17 * m * m!` (`main.tex:1161`). -/
def zConst (m : ℕ) : ℕ := 17 * m * m.factorial

/-- Unfolding lemma for `zConst`. -/
theorem zConst_def (m : ℕ) : zConst m = 17 * m * m.factorial := rfl

/-- Positivity of `zConst m` for `m > 0`. -/
theorem zConst_pos {m : ℕ} (hm : 0 < m) : 0 < zConst m := by
  rw [zConst_def]
  exact Nat.mul_pos (Nat.mul_pos (by norm_num) hm) (Nat.factorial_pos m)

/-- Canonical perturbation sequence `ε(h) = z_m^{-(h - 1)}` for `h ≥ 2` and `0` otherwise
(eq. `stimaepsilon2`). -/
noncomputable def canonicalEps (m : ℕ) (h : ℕ) : ℝ :=
  if 2 ≤ h then ((zConst m : ℝ) ^ (h - 1))⁻¹ else 0

/-- Evaluation of `canonicalEps m h` for `2 ≤ h`. -/
theorem canonicalEps_of_two_le (m : ℕ) {h : ℕ} (hh : 2 ≤ h) :
    canonicalEps m h = ((zConst m : ℝ) ^ (h - 1))⁻¹ := by
  simp [canonicalEps, hh]

/-- Evaluation of `canonicalEps m h` for `h < 2`. -/
theorem canonicalEps_of_lt_two (m : ℕ) {h : ℕ} (hh : h < 2) :
    canonicalEps m h = 0 := by
  simp [canonicalEps, not_le.mpr hh]

/-- The canonical perturbation vector `canonicalEps m` is admissible for every `m`. -/
theorem isAdmissibleEps_canonicalEps (m : ℕ) : IsAdmissibleEps m (canonicalEps m) := by
  refine ⟨canonicalEps_of_lt_two m (by omega), fun h hh ↦ ?_⟩
  rcases Finset.mem_Icc.mp hh with ⟨h2, hm⟩
  rw [canonicalEps_of_two_le m h2]
  have hz_pos_nat : 0 < zConst m := zConst_pos (by omega)
  have hpow_pos : (0 : ℝ) < (zConst m : ℝ) ^ (h - 1) := by positivity
  refine ⟨by positivity, ?_⟩
  have hlt_nat : h - 1 < (zConst m) ^ (h - 1) := by
    have hlt_z : h - 1 < zConst m := by
      rw [zConst_def]
      have hmul : 17 * m ≤ 17 * m * m.factorial := Nat.le_mul_of_pos_right _ (Nat.factorial_pos m)
      omega
    exact lt_of_lt_of_le hlt_z (Nat.le_self_pow (by omega : h - 1 ≠ 0) (zConst m))
  have hlt_real : ((h - 1 : ℕ) : ℝ) < (zConst m : ℝ) ^ (h - 1) := by exact_mod_cast hlt_nat
  calc ((h - 1 : ℕ) : ℝ) * ((zConst m : ℝ) ^ (h - 1))⁻¹
      < ((zConst m : ℝ) ^ (h - 1)) * ((zConst m : ℝ) ^ (h - 1))⁻¹ :=
        mul_lt_mul_of_pos_right hlt_real (inv_pos.mpr hpow_pos)
    _ = 1 := mul_inv_cancel₀ (ne_of_gt hpow_pos)

/-- Verification of eq. `qspiega`: the hazard rate of `LS(canonicalEps m, σ)` on surviving set
`A` with `|A| ≥ 2` equals `1 - (σ(A, j) - 1) / (17 * m * m!)^{|A| - 1}`. -/
theorem lsEpsilonParams_canonical_rate {m : ℕ} (σ : RankingPattern m)
    {A : Finset (Fin m)} (hA : 2 ≤ A.card) {j : Fin m} (hj : j ∈ A) :
    (lsEpsilonParams σ (canonicalEps m) (isAdmissibleEps_canonicalEps m)).rate Aᶜ j
        (Finset.notMem_compl.mpr hj) =
      1 - ((σ.rank A hA ⟨j, hj⟩ - 1 : ℕ) : ℝ) /
        ((17 * m * m.factorial : ℕ) : ℝ) ^ (A.card - 1) := by
  have hjnot : j ∉ Aᶜ := Finset.notMem_compl.mpr hj
  rw [← rawRate_eq_lsEpsilonParams_rate σ (canonicalEps m) (isAdmissibleEps_canonicalEps m) hjnot,
    rawRate_of_compl_eq σ (canonicalEps m) (compl_compl A) hA ⟨j, hj⟩,
    canonicalEps_of_two_le m hA, zConst_def, div_eq_mul_inv]

/-- Corollary `MainCrollary`: for every strict ranking pattern `σ`, any random tuple distributed
according to the canonical load-sharing model `LS(canonicalEps m, σ)` is `p`-concordant with `σ`. -/
theorem isPConcordant_lsEpsilon_canonical {m : ℕ} {σ : RankingPattern m} (hσ : σ.IsStrict)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Fin m → Ω → ℝ)
    (hlaw : HasLaw (fun ω i ↦ X i ω)
      (lsEpsilonMeasure σ (canonicalEps m) (isAdmissibleEps_canonicalEps m)) P) :
    IsPConcordant P X σ := by
  refine isPConcordant_lsEpsilon_of_explicit_bound hσ (isAdmissibleEps_canonicalEps m)
    (fun h hh ↦ ?_) (fun ℓ hℓ ↦ ?_) P X hlaw
  · rcases Finset.mem_Icc.mp hh with ⟨h2, hm⟩
    rw [canonicalEps_of_two_le m h2]
    have hz_pos : 0 < zConst m := zConst_pos (by omega)
    positivity
  · rcases Finset.mem_Icc.mp hℓ with ⟨hℓ2, hℓm⟩
    have hm3 : 3 ≤ m := by omega
    have hz_pos : (0 : ℝ) < (zConst m : ℝ) := Nat.cast_pos.mpr (zConst_pos (by omega))
    have hpow_pos : (0 : ℝ) < ((zConst m : ℝ) ^ (ℓ - 1))⁻¹ := by positivity
    rw [canonicalEps_of_two_le m (by omega : 2 ≤ ℓ + 1), canonicalEps_of_two_le m hℓ2,
      show ℓ + 1 - 1 = (ℓ - 1) + 1 by omega, pow_succ, mul_inv]
    have hmul_eq : 8 * (ℓ : ℝ) * (((zConst m : ℝ) ^ (ℓ - 1))⁻¹ * (zConst m : ℝ)⁻¹) =
        (8 * (ℓ : ℝ) / (zConst m : ℝ)) * ((zConst m : ℝ) ^ (ℓ - 1))⁻¹ := by ring
    rw [hmul_eq]
    refine mul_lt_mul_of_pos_right ?_ hpow_pos
    rw [div_lt_div_iff₀ hz_pos (by positivity)]
    have hnat : 16 * ℓ * m.factorial <
        zConst m * ((m - ℓ).factorial * (ℓ - 1).factorial) := by
      rw [zConst_def]
      have hfac1 : 1 ≤ (m - ℓ).factorial * (ℓ - 1).factorial :=
        Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
      have hmf : 0 < m.factorial := Nat.factorial_pos m
      calc 16 * ℓ * m.factorial
          < 17 * m * m.factorial := Nat.mul_lt_mul_of_pos_right (by omega) hmf
        _ = (17 * m * m.factorial) * 1 := (mul_one _).symm
        _ ≤ (17 * m * m.factorial) * ((m - ℓ).factorial * (ℓ - 1).factorial) :=
            Nat.mul_le_mul_left _ hfac1
    have hreal : (16 : ℝ) * (ℓ : ℝ) * (m.factorial : ℝ) <
        (zConst m : ℝ) * (((m - ℓ).factorial * (ℓ - 1).factorial : ℕ) : ℝ) := by
      exact_mod_cast hnat
    linarith

/-! ### Part 4: Theorems `forti`, `forti-deboli`, and Remark `ExtensionToWeak` -/

/-- Theorem `forti`: for every `m` and every strict ranking pattern `σ : RankingPattern m`, there
exists a voting situation `N` with positive total voters that is `q`-concordant with `σ`. -/
theorem exists_isQConcordant_of_isStrict {m : ℕ} {σ : RankingPattern m} (hσ : σ.IsStrict) :
    ∃ N : VotingSituation m, 0 < totalVoters N ∧ IsQConcordant N σ := by
  obtain ⟨ε, hε, _, hprat, hconc_all⟩ := exists_rat_lsEpsilon_isPConcordant hσ
  have hconc : IsPConcordant (lsEpsilonMeasure σ ε hε) (fun k x ↦ x k) σ :=
    hconc_all (lsEpsilonMeasure σ ε hε) (fun k x ↦ x k) ⟨aemeasurable_id, Measure.map_id⟩
  choose q hq_nn hq_eq using hprat
  let D : ℕ := ∏ π : Equiv.Perm (Fin m), (q π).den
  have hD_pos : 0 < D := Finset.prod_pos fun π _ ↦ (q π).den_pos
  let N : VotingSituation m := fun π ↦ (q π).num.toNat * (D / (q π).den)
  have hN_cast : ∀ π : Equiv.Perm (Fin m), (N π : ℚ) = q π * (D : ℚ) := fun π ↦ by
    have hdvd : (q π).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ π)
    have hnum_nn : 0 ≤ (q π).num := Rat.num_nonneg.mpr (hq_nn π)
    have htoNat : ((q π).num.toNat : ℚ) = ((q π).num : ℚ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hnum_nn]
    simp only [N, Nat.cast_mul, htoNat,
      Nat.cast_div hdvd (Nat.cast_ne_zero.mpr (ne_of_gt (q π).den_pos))]
    rw [mul_div_left_comm, Rat.num_div_den, mul_comm]
  have hsum_q : ∑ π : Equiv.Perm (Fin m), q π = 1 := by
    refine Rat.cast_injective (α := ℝ) ?_
    rw [Rat.cast_sum, Rat.cast_one]
    have h1 := sum_permProb_eq_one (lsEpsilonMeasure σ ε hε)
      (fun i ↦ measurable_pi_apply i) (isNoTie_lsMeasure (lsEpsilonParams σ ε hε).toOrderDependent)
    simpa only [hq_eq] using h1
  have htot_eq : totalVoters N = D := by
    refine Nat.cast_injective (R := ℚ) ?_
    rw [totalVoters_def, Nat.cast_sum]
    simp_rw [hN_cast]
    rw [← Finset.sum_mul, hsum_q, one_mul]
  have htot_pos : 0 < totalVoters N := htot_eq ▸ hD_pos
  have hpm : ∀ π : Equiv.Perm (Fin m),
      permProb (lsEpsilonMeasure σ ε hε) (fun k x ↦ x k) π =
        (N π : ℝ) / (totalVoters N : ℝ) := fun π ↦ by
    rw [hq_eq π, htot_eq]
    have hq_div : q π = (N π : ℚ) / (D : ℚ) := by
      rw [hN_cast π, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (ne_of_gt hD_pos))]
    rw [hq_div, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  refine ⟨N, htot_pos, ?_⟩
  exact (isPConcordant_iff_isQConcordant N htot_pos (lsEpsilonMeasure σ ε hε)
    (fun i ↦ measurable_pi_apply i)
    (isNoTie_lsMeasure (lsEpsilonParams σ ε hε).toOrderDependent) hpm σ).mp hconc

/-- Theorem `forti-deboli`: for every `m` and every (possibly weak) ranking pattern
`σ : RankingPattern m`, there exists a voting situation `N` with positive total voters that is
`q`-concordant with `σ`. -/
theorem exists_isQConcordant {m : ℕ} (σ : RankingPattern m) :
    ∃ N : VotingSituation m, 0 < totalVoters N ∧ IsQConcordant N σ :=
  exists_isQConcordant_of_forall_strict (fun _ hτ ↦ exists_isQConcordant_of_isStrict hτ) σ

/-- Remark `ExtensionToWeak`: for every `m` and every (possibly weak) ranking pattern
`σ : RankingPattern m`, there exists an order-dependent load-sharing model `M` whose joint law
`lsMeasure M` is absolutely continuous with respect to Lebesgue measure and such that any random
tuple with law `lsMeasure M` is `p`-concordant with `σ`. -/
theorem exists_orderDependentLS_isPConcordant {m : ℕ} (σ : RankingPattern m) :
    ∃ M : OrderDependentLS m,
      lsMeasure M ≪ volume ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (X : Fin m → Ω → ℝ),
        HasLaw (fun ω i ↦ X i ω) (lsMeasure M) P → IsPConcordant P X σ := by
  obtain ⟨N, hn, hN⟩ := exists_isQConcordant σ
  obtain ⟨M, hM⟩ := exists_orderDependentLS_of_pmf (votingPMF N hn)
  have hpm : ∀ π : Equiv.Perm (Fin m),
      permProb (lsMeasure M) (fun i x ↦ x i) π = (N π : ℝ) / (totalVoters N : ℝ) := fun π ↦ by
    rw [hM π]
    change ((N π : ℝ≥0∞) / (totalVoters N : ℝ≥0∞)).toReal = (N π : ℝ) / (totalVoters N : ℝ)
    rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  have hconc : IsPConcordant (lsMeasure M) (fun i x ↦ x i) σ :=
    (isPConcordant_iff_isQConcordant N hn (lsMeasure M)
      (fun i ↦ measurable_pi_apply i) (isNoTie_lsMeasure M) hpm σ).mpr hN
  exact ⟨M, lsMeasure_absolutelyContinuous_volume M,
    fun P X hlaw ↦ (isPConcordant_iff_of_hasLaw hlaw σ).mpr hconc⟩

end Papers.arxiv_2205_15679
