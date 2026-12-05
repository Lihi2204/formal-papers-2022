module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishal Deb, Alan D. Sokal, "Classical
   continued fractions for some multivariate polynomials generalizing the Genocchi and median
   Genocchi numbers", arXiv:2212.07232, https://arxiv.org/abs/2212.07232, DOI:
   https://doi.org/10.1016/j.aam.2024.102756. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07232.GenocchiNumbers
public import Papers.arxiv_2212_07232.SecondTFractionMaster
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Second T-Fraction, `(p, q)`-Generalizations, D-Cycle S-Fractions, and Genocchi Enumerations

This module formalizes Subsections 4.1 and 4.2 of Deb and Sokal (`arXiv:2212.07232v1`) under
standard Lean axioms:

* **§4.2 `(p, q)`-generalizations**: `secondPqPoly_tFraction` (**Theorem 4.7**, with exponent
  `p_{+1}^{k-1}` matching `a_{k-1} = p_{+1}^{k-1} y_1` in §7.5), its record-renouncing
  specialization `secondPqPoly_renounce_records_tFraction` (with `p_{+1}^{k-1}` and
  `δ₁ = λ^2 zₑ zₒ`), `secondStarPqPoly_sFraction` (**Corollary 4.8**), `dcyclePqPoly_sFraction`
  (**Corollary 4.9**, with prefactor `x₁ y₁` and `p_{+1}^k` in `α_{2k}`), and counterexamples to
  the printed exponents/prefactors (`thm_4_7_printed_exponent_counterexample`,
  `remark_4_7_printed_delta_counterexample`, `cor_4_9_printed_prefactor_counterexample`).
* **§4.1 Basic second T-fraction, S-fractions, and Genocchi counts**: `secondPoly_tFraction`
  (**Theorem 4.2**), Pan's D-derangement S-fraction (`dpermEO_cyc_sFraction`),
  `secondStarPoly_sFraction` (**Corollary 4.3**), Randrianarivony--Zeng's and Han's cycle
  S-fractions (`dpermE_cyc_sFraction`, `dpermO_cyc_sFraction`, `dperm_cyc_sFraction`),
  `dcyclePoly_sFraction` (**Corollary 4.6**), and the six Genocchi and median-Genocchi enumerations
  of `DPerm`, `DPermPure`, `DPermE`, `DPermO`, `DPermEO`, and `DCycle`.
-/

namespace Papers.arxiv_2212_07232

open Combinatorics Equiv PowerSeries

public section

/-- Evaluation of a 1-indexed odd/even alternating sequence at odd index `2 * k + 1`. -/
theorem one_indexed_odd_eval {R : Type*} (z : R) (fOdd fEven : ℕ → R) (k : ℕ) :
    (if 2 * k + 1 = 0 then z else
      let j := (2 * k + 1 - 1) / 2
      if Odd (2 * k + 1) then fOdd j else fEven j) = fOdd k := by
  have ho : Odd (2 * k + 1) := ⟨k, rfl⟩
  have hj : (2 * k + 1 - 1) / 2 = k := by omega
  dsimp only
  rw [ite_eq_right (Nat.succ_ne_zero _), ite_eq_left ho, hj]

/-- Evaluation of a 1-indexed odd/even alternating sequence at even index `2 * k + 2`. -/
theorem one_indexed_even_eval {R : Type*} (z : R) (fOdd fEven : ℕ → R) (k : ℕ) :
    (if 2 * k + 2 = 0 then z else
      let j := (2 * k + 2 - 1) / 2
      if Odd (2 * k + 2) then fOdd j else fEven j) = fEven k := by
  have hno : ¬ Odd (2 * k + 2) := by rw [Nat.not_odd_iff_even]; exact ⟨k + 1, by omega⟩
  have hj : (2 * k + 2 - 1) / 2 = k := by omega
  dsimp only
  rw [ite_eq_right (Nat.succ_ne_zero _), ite_eq_right hno, hj]

/-! ### Section 4.2: `(p, q)`-generalizations (Theorem 4.7, Remark, Corollaries 4.8 & 4.9) -/

/-- Partial-numerator sequence `α_m` (`m ≥ 1`) for Theorem 4.7,
with the sharp exponent `p_{+1}^{k-1}` (`pp₁ ^ k` at `m = 2k + 1`) matching §7.5
`a_k = p_{+1}^k y_1`
plugged into `a_{k-1}`. -/
def secondPqAlpha {R : Type*} [CommRing R]
    (x₁ x₂ y₁ yhat₂ u₁ u₂ vhat₂ wₑ wₒ pm₁ pm₂ pp₁ phatp₂ qm₁ qm₂ qhatp₂ sₑ sₒ lam : R)
    (m : ℕ) : R :=
  if m = 0 then 0
  else
    let k := (m - 1) / 2
    if Odd m then
      (lam + (k : R)) * pp₁ ^ k * y₁ * (pm₁ ^ k * x₁ + qm₁ * pqInt pm₁ qm₁ k * u₁)
    else
      (pm₂ ^ k * x₂ + qm₂ * pqInt pm₂ qm₂ k * u₂ + lam * sₑ ^ (k + 1) * wₑ) *
        (phatp₂ ^ k * yhat₂ + qhatp₂ * pqInt phatp₂ qhatp₂ k * vhat₂ + lam * sₒ ^ (k + 1) * wₒ)

theorem secondPqAlpha_def {R : Type*} [CommRing R]
    (x₁ x₂ y₁ yhat₂ u₁ u₂ vhat₂ wₑ wₒ pm₁ pm₂ pp₁ phatp₂ qm₁ qm₂ qhatp₂ sₑ sₒ lam : R)
    (m : ℕ) :
    secondPqAlpha x₁ x₂ y₁ yhat₂ u₁ u₂ vhat₂ wₑ wₒ pm₁ pm₂ pp₁ phatp₂ qm₁ qm₂ qhatp₂ sₑ sₒ lam m =
      if m = 0 then 0
      else
        let k := (m - 1) / 2
        if Odd m then
          (lam + (k : R)) * pp₁ ^ k * y₁ * (pm₁ ^ k * x₁ + qm₁ * pqInt pm₁ qm₁ k * u₁)
        else
          (pm₂ ^ k * x₂ + qm₂ * pqInt pm₂ qm₂ k * u₂ + lam * sₑ ^ (k + 1) * wₑ) *
            (phatp₂ ^ k * yhat₂ + qhatp₂ * pqInt phatp₂ qhatp₂ k * vhat₂ +
              lam * sₒ ^ (k + 1) * wₒ) := by rfl

@[simp]
theorem secondPqAlpha_two_mul_add_one {R : Type*} [CommRing R]
    (x₁ x₂ y₁ yhat₂ u₁ u₂ vhat₂ wₑ wₒ pm₁ pm₂ pp₁ phatp₂ qm₁ qm₂ qhatp₂ sₑ sₒ lam : R) (k : ℕ) :
    secondPqAlpha x₁ x₂ y₁ yhat₂ u₁ u₂ vhat₂ wₑ wₒ pm₁ pm₂ pp₁ phatp₂ qm₁ qm₂ qhatp₂ sₑ sₒ lam
      (2 * k + 1) =
      (lam + (k : R)) * pp₁ ^ k * y₁ * (pm₁ ^ k * x₁ + qm₁ * pqInt pm₁ qm₁ k * u₁) := by
  have ho : Odd (2 * k + 1) := ⟨k, rfl⟩
  rw [secondPqAlpha_def]; dsimp only
  rw [ite_eq_right (Nat.succ_ne_zero _), ite_eq_left ho,
    show (2 * k + 1 - 1) / 2 = k by omega]

@[simp]
theorem secondPqAlpha_two_mul_add_two {R : Type*} [CommRing R]
    (x₁ x₂ y₁ yhat₂ u₁ u₂ vhat₂ wₑ wₒ pm₁ pm₂ pp₁ phatp₂ qm₁ qm₂ qhatp₂ sₑ sₒ lam : R) (k : ℕ) :
    secondPqAlpha x₁ x₂ y₁ yhat₂ u₁ u₂ vhat₂ wₑ wₒ pm₁ pm₂ pp₁ phatp₂ qm₁ qm₂ qhatp₂ sₑ sₒ lam
      (2 * k + 2) =
      (pm₂ ^ k * x₂ + qm₂ * pqInt pm₂ qm₂ k * u₂ + lam * sₑ ^ (k + 1) * wₑ) *
        (phatp₂ ^ k * yhat₂ + qhatp₂ * pqInt phatp₂ qhatp₂ k * vhat₂ +
          lam * sₒ ^ (k + 1) * wₒ) := by
  rw [secondPqAlpha_def]
  have hno : ¬ Odd (2 * k + 2) := by rw [Nat.not_odd_iff_even]; exact ⟨k + 1, by omega⟩
  dsimp only
  rw [ite_eq_right (Nat.succ_ne_zero _), ite_eq_right hno,
    show (2 * k + 2 - 1) / 2 = k by omega]

/-- Partial-denominator sequence `δ_m` (`δ₁ = λ^2 zₑ zₒ`, `δ_m = 0` for `m ≥ 2`) for Theorems 4.2
and 4.7. -/
def secondPqDelta {R : Type*} [CommRing R] (zₑ zₒ lam : R) (m : ℕ) : R :=
  if m = 1 then lam ^ 2 * zₑ * zₒ else 0

theorem secondPqDelta_def {R : Type*} [CommRing R] (zₑ zₒ lam : R) (m : ℕ) :
    secondPqDelta zₑ zₒ lam m = if m = 1 then lam ^ 2 * zₑ * zₒ else 0 := by rfl

@[simp]
theorem secondPqDelta_one {R : Type*} [CommRing R] (zₑ zₒ lam : R) :
    secondPqDelta zₑ zₒ lam 1 = lam ^ 2 * zₑ * zₒ := by simp [secondPqDelta_def]

@[simp]
theorem secondPqDelta_add_two {R : Type*} [CommRing R] (zₑ zₒ lam : R) (k : ℕ) :
    secondPqDelta zₑ zₒ lam (k + 2) = 0 := by
  rw [secondPqDelta_def, ite_eq_right_iff.mpr (by omega)]

private theorem psnestAt_eq_zero_iff_rar {N : ℕ} (σ : Perm (Fin N)) {j : Fin N} (hfix : σ j = j) :
    psnestAt σ j = 0 ↔ IsRecordAntirecord σ j := by
  rw [isRecordAntirecord_iff_mapsTo]
  constructor
  · intro h0
    have hgt0 := (psnestAt_eq_card_gt_of_fixedPt σ hfix).symm.trans h0
    rw [psnestAt_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hgt0
    refine ⟨fun i hi ↦ ?_, hfix, fun l hl ↦ ?_⟩
    · rcases lt_trichotomy (σ i) j with hlt | heq | hgt
      · exact hlt
      · exact absurd (σ.injective (heq.trans hfix.symm)) (ne_of_lt hi)
      · exact absurd ⟨hi, hgt⟩ (h0 (Finset.mem_univ i))
    · rcases lt_trichotomy j (σ l) with hlt | heq | hgt
      · exact hlt
      · exact absurd (σ.injective (hfix.trans heq)) (ne_of_lt hl)
      · exact absurd ⟨hl, hgt⟩ (hgt0 (Finset.mem_univ l))
  · rintro ⟨hlt, _, _⟩
    rw [psnestAt_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro i _ ⟨hi, hgt⟩; exact lt_asymm (hlt i hi) hgt

private theorem prod_ite_card {α R : Type*} [CommMonoid R] (s : Finset α) (P : α → Prop)
    [DecidablePred P] (x y : R) :
    (∏ i ∈ s, if P i then x else y) =
      x ^ (s.filter P).card * y ^ (s.filter (fun i ↦ ¬ P i)).card := by
  classical
  have hun : s = s.filter P ∪ s.filter (fun i ↦ ¬ P i) := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint (s.filter P) (s.filter (fun i ↦ ¬ P i)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  conv_lhs => rw [hun]
  rw [Finset.prod_union hdisj,
    Finset.prod_congr rfl (fun i hi ↦ ite_eq_left (Finset.mem_filter.mp hi).2),
    Finset.prod_congr rfl (fun i hi ↦ ite_eq_right (Finset.mem_filter.mp hi).2),
    Finset.prod_const, Finset.prod_const]

private theorem card_filter_lnestAt_zero {n : ℕ} (σ : DPerm n)
    (P : Fin (2 * n) → Prop) [DecidablePred P]
    (hP : ∀ i, P i → σ.1 i ≠ i ∧ σ.1 i < i ∧ IsEvenPos i) :
    ((Finset.univ.filter P).filter fun i ↦ lnestAt σ.1 i = 0).card =
      (Finset.univ.filter fun i ↦ IsExclAntirecord σ.1 i ∧ P i).card ∧
    ((Finset.univ.filter P).filter fun i ↦ ¬ lnestAt σ.1 i = 0).card =
      (Finset.univ.filter fun i ↦ IsNeitherRecordAntirecord σ.1 i ∧ P i).card := by
  have hiff : ∀ i, P i → (lnestAt σ.1 i = 0 ↔ IsExclAntirecord σ.1 i) ∧
      (lnestAt σ.1 i ≠ 0 ↔ IsNeitherRecordAntirecord σ.1 i) := fun i hi ↦ by
    obtain ⟨hne, hlt, he⟩ := hP i hi
    have hnr : ¬ IsRecord σ.1 i := fun hr ↦ not_lt_of_ge (le_apply_of_isRecord σ.1 hr) hlt
    have hl2 : secondLabel2 σ i = lnestAt σ.1 i := by
      rw [secondLabel2_eq_nesting σ he]; simp [hne]
    have ha : lnestAt σ.1 i = 0 ↔ IsAntirecord σ.1 i := by
      rw [← hl2, ← isAntirecord_even_iff_secondLabel2 σ he]
    simp only [isExclAntirecord_iff, isNeitherRecordAntirecord_iff, hnr, not_false_eq_true,
      and_true, true_and, ha, ne_eq]
  constructor <;> (
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hp : P i
    · simp only [hp, true_and, and_true]
      first | exact (hiff i hp).1 | exact (hiff i hp).2
    · simp only [hp, false_and, and_false])

private theorem card_filter_psnestAt_zero {N : ℕ} (σ : Perm (Fin N))
    (P : Fin N → Prop) [DecidablePred P] :
    ((Finset.univ.filter (fun i ↦ IsFixedPtAt σ i ∧ P i)).filter
      fun i ↦ psnestAt σ i = 0).card =
      (Finset.univ.filter fun i ↦ IsRecordAntirecord σ i ∧ P i).card ∧
    ((Finset.univ.filter (fun i ↦ IsFixedPtAt σ i ∧ P i)).filter
      fun i ↦ ¬ psnestAt σ i = 0).card =
      (Finset.univ.filter fun i ↦ IsNeitherRecordAntirecord σ i ∧ IsFixedPtAt σ i ∧ P i).card := by
  constructor <;> congr 1 <;> ext i <;>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isFixedPtAt_iff]
  · exact ⟨fun ⟨⟨hf, hp⟩, h0⟩ ↦ ⟨(psnestAt_eq_zero_iff_rar σ hf).mp h0, hp⟩,
      fun ⟨hrar, hp⟩ ↦ have hf := apply_eq_of_isRecordAntirecord σ hrar
        ⟨⟨hf, hp⟩, (psnestAt_eq_zero_iff_rar σ hf).mpr hrar⟩⟩
  · exact ⟨fun ⟨⟨hf, hp⟩, hn0⟩ ↦
      ⟨(fixedPt_isNeither_or_isRecordAntirecord σ hf).resolve_right
        fun hrar ↦ hn0 ((psnestAt_eq_zero_iff_rar σ hf).mpr hrar), hf, hp⟩,
      fun ⟨hnr, hf, hp⟩ ↦ ⟨⟨hf, hp⟩, fun h0 ↦ ((isNeitherRecordAntirecord_iff σ i).mp hnr).1
        ((isRecordAntirecord_iff σ i).mp ((psnestAt_eq_zero_iff_rar σ hf).mp h0)).1⟩⟩

/-- Specialization identity expressing `secondPqPoly` (at `v₁ = y₁` and `qp₁ = pp₁`) as an instance
of `secondMasterPoly` (§7.5 Proof of Theorem 4.7, L11846--11898). -/
theorem secondPqPoly_eq_secondMasterPoly {R : Type*} [CommRing R]
    (x₁ x₂ y₁ yhat₂ u₁ u₂ vhat₂ wₑ wₒ zₑ zₒ pm₁ pm₂ pp₁ phatp₂ qm₁ qm₂ qhatp₂ sₑ sₒ lam : R)
    (n : ℕ) :
    secondPqPoly x₁ x₂ y₁ yhat₂ u₁ u₂ y₁ vhat₂ wₑ wₒ zₑ zₒ
      pm₁ pm₂ pp₁ phatp₂ qm₁ qm₂ pp₁ qhatp₂ sₑ sₒ lam n =
      secondMasterPoly
        (fun k ↦ pp₁ ^ k * y₁)
        (fun α β ↦ pm₁ ^ α * qm₁ ^ β * if β = 0 then x₁ else u₁)
        (fun α β ↦ pm₂ ^ α * qm₂ ^ β * if β = 0 then x₂ else u₂)
        (fun α β ↦ phatp₂ ^ α * qhatp₂ ^ β * if β = 0 then yhat₂ else vhat₂)
        (fun k ↦ if k = 0 then zₑ else sₑ ^ k * wₑ)
        (fun k ↦ if k = 0 then zₒ else sₒ ^ k * wₒ)
        lam n := by
  rw [secondPqPoly_def, secondMasterPoly_def]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hcval : (∏ i ∈ cvalSet σ.1, pp₁ ^ (ucrossAt σ.1 i + unestAt σ.1 i) * y₁) =
      pp₁ ^ ucrosscval σ.1 * pp₁ ^ unestcval σ.1 * y₁ ^ ereccval σ.1 * y₁ ^ nrcval σ.1 := by
    simp only [pow_add, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_const,
      ← ucrosscval_def, ← unestcval_def, ← cval_def, ← ereccval_add_nrcval_eq_cval]
    ring
  have hcp := card_filter_lnestAt_zero σ (IsCyclePeak σ.1) fun i hp ↦ by
    obtain ⟨hne, _, he⟩ := ((dperm_parities_of_cycle_type σ.2 i).1).mp hp
    exact ⟨hne, ((isCyclePeak_iff σ.1 i).mp hp).2, he⟩
  have hcf := card_filter_lnestAt_zero σ (IsCycleDoubleFall σ.1) fun i hf ↦ by
    obtain ⟨hne, _, he⟩ := ((dperm_parities_of_cycle_type σ.2 i).2.2.2).mp hf
    exact ⟨hne, ((isCycleDoubleFall_iff σ.1 i).mp hf).2, he⟩
  have hcpeak : (∏ i ∈ cpeakSet σ.1, pm₁ ^ lcrossAt σ.1 i * qm₁ ^ lnestAt σ.1 i *
        if lnestAt σ.1 i = 0 then x₁ else u₁) =
      pm₁ ^ lcrosscpeak σ.1 * qm₁ ^ lnestcpeak σ.1 * x₁ ^ eareccpeak σ.1 * u₁ ^ nrcpeak σ.1 := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      Finset.prod_pow_eq_pow_sum, ← lcrosscpeak_def, ← lnestcpeak_def, prod_ite_card,
      cpeakSet_def, hcp.1, hcp.2, ← eareccpeak_def, ← nrcpeak_def]; ring
  have hcdfall : (∏ i ∈ cdfallSet σ.1, pm₂ ^ lcrossAt σ.1 i * qm₂ ^ lnestAt σ.1 i *
        if lnestAt σ.1 i = 0 then x₂ else u₂) =
      pm₂ ^ lcrosscdfall σ.1 * qm₂ ^ lnestcdfall σ.1 *
        x₂ ^ eareccdfall σ.1 * u₂ ^ nrcdfall σ.1 := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      Finset.prod_pow_eq_pow_sum, ← lcrosscdfall_def, ← lnestcdfall_def, prod_ite_card,
      cdfallSet_def, hcf.1, hcf.2, ← eareccdfall_def, ← nrcdfall_def]; ring
  have hcdrise : (∏ i ∈ cdriseSet σ.1, phatp₂ ^ ucrossAt' σ.1 i * qhatp₂ ^ unestAt' σ.1 i *
        if unestAt' σ.1 i = 0 then yhat₂ else vhat₂) =
      phatp₂ ^ ucrosscdrise' σ.1 * qhatp₂ ^ unestcdrise' σ.1 *
        yhat₂ ^ ereccdrise' σ.1 * vhat₂ ^ nrcdrise' σ.1 := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      Finset.prod_pow_eq_pow_sum, ← ucrosscdrise'_def, ← unestcdrise'_def, prod_ite_card]
    have hiff : ∀ i ∈ cdriseSet σ.1, unestAt' σ.1 i = 0 ↔ IsRecord σ.1 (σ.1.symm i) := fun i hi ↦ by
      have hdr := (mem_cdriseSet σ.1 i).mp hi
      obtain ⟨hne, hso, _⟩ := ((dperm_parities_of_cycle_type σ.2 i).2.2.1).mp hdr
      have hl1 : secondLabel1 σ i = unestAt' σ.1 i := by
        rw [secondLabel1_eq_nesting σ hso]; simp [hne]
      rw [← hl1, isRecord_symm_odd_iff_secondLabel1 σ hso]
    have h1 : ((cdriseSet σ.1).filter fun i ↦ unestAt' σ.1 i = 0).card = ereccdrise' σ.1 := by
      rw [ereccdrise'_def]; congr 1; ext i
      simp only [Finset.mem_filter, mem_cdriseSet, Finset.mem_univ, true_and]
      exact ⟨fun ⟨h, h0⟩ ↦ ⟨h, (hiff i ((mem_cdriseSet _ i).mpr h)).mp h0⟩,
        fun ⟨h, hr⟩ ↦ ⟨h, (hiff i ((mem_cdriseSet _ i).mpr h)).mpr hr⟩⟩
    have h2 : ((cdriseSet σ.1).filter fun i ↦ ¬ unestAt' σ.1 i = 0).card = nrcdrise' σ.1 := by
      rw [nrcdrise'_def]; congr 1; ext i
      simp only [Finset.mem_filter, mem_cdriseSet, Finset.mem_univ, true_and]
      exact ⟨fun ⟨h, hn0⟩ ↦ ⟨h, fun hr ↦ hn0 ((hiff i ((mem_cdriseSet _ i).mpr h)).mpr hr)⟩,
        fun ⟨h, hnr⟩ ↦ ⟨h, fun h0 ↦ hnr ((hiff i ((mem_cdriseSet _ i).mpr h)).mp h0)⟩⟩
    rw [h1, h2]; ring
  have hec := card_filter_psnestAt_zero σ.1 IsEvenPos
  have hoc := card_filter_psnestAt_zero σ.1 IsOddPos
  have hefix : (∏ i ∈ evenFixSet σ.1, if psnestAt σ.1 i = 0 then zₑ else sₑ ^ psnestAt σ.1 i * wₑ) =
      sₑ ^ epsnest σ.1 * zₑ ^ evenrar σ.1 * wₑ ^ evennrfix σ.1 := by
    have hrew : ∀ i ∈ evenFixSet σ.1,
        (if psnestAt σ.1 i = 0 then zₑ else sₑ ^ psnestAt σ.1 i * wₑ) =
          sₑ ^ psnestAt σ.1 i * if psnestAt σ.1 i = 0 then zₑ else wₑ := fun i _ ↦ by
      by_cases h0 : psnestAt σ.1 i = 0 <;> simp [h0]
    rw [Finset.prod_congr rfl hrew, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      ← epsnest_def, prod_ite_card, evenFixSet_def, hec.1, hec.2, ← evenrar_def, ← evennrfix_def]
    ring
  have hofix : (∏ i ∈ oddFixSet σ.1, if psnestAt σ.1 i = 0 then zₒ else sₒ ^ psnestAt σ.1 i * wₒ) =
      sₒ ^ opsnest σ.1 * zₒ ^ oddrar σ.1 * wₒ ^ oddnrfix σ.1 := by
    have hrew : ∀ i ∈ oddFixSet σ.1,
        (if psnestAt σ.1 i = 0 then zₒ else sₒ ^ psnestAt σ.1 i * wₒ) =
          sₒ ^ psnestAt σ.1 i * if psnestAt σ.1 i = 0 then zₒ else wₒ := fun i _ ↦ by
      by_cases h0 : psnestAt σ.1 i = 0 <;> simp [h0]
    rw [Finset.prod_congr rfl hrew, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      ← opsnest_def, prod_ite_card, oddFixSet_def, hoc.1, hoc.2, ← oddrar_def, ← oddnrfix_def]
    ring
  rw [hcval, hcpeak, hcdfall, hcdrise, hefix, hofix]; ring

private theorem sum_pq_record_split {R : Type*} [CommRing R] (p q x u : R) (k : ℕ) :
    (∑ ξ ∈ Finset.range (k + 1), p ^ (k - ξ) * q ^ ξ * if ξ = 0 then x else u) =
      p ^ k * x + q * pqInt p q k * u := by
  rw [Finset.sum_range_succ', add_comm]
  simp only [Nat.sub_zero, pow_zero, mul_one, ↓reduceIte]
  congr 1
  have hsum : (∑ j ∈ Finset.range k, p ^ (k - (j + 1)) * q ^ (j + 1) *
        if j + 1 = 0 then x else u) =
      q * (∑ j ∈ Finset.range k, q ^ j * p ^ (k - 1 - j)) * u := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [ite_eq_right (Nat.succ_ne_zero j), show k - (j + 1) = k - 1 - j by omega,
      pow_succ]; ring
  rw [hsum, ← pqInt_def, pqInt_comm]

/-- **Theorem 4.7** (, §4.2, L5063--5096): *`(p, q)`-generalization of
the second T-fraction for D-permutations*, with the sharp exponent `p_{+1}^{k-1}` (`pp₁ ^ k` in
`α_{2k+1}`). -/
theorem secondPqPoly_tFraction {R : Type*} [CommRing R]
    (x₁ x₂ y₁ yhat₂ u₁ u₂ vhat₂ wₑ wₒ zₑ zₒ pm₁ pm₂ pp₁ phatp₂ qm₁ qm₂ qhatp₂ sₑ sₒ lam : R) :
    (PowerSeries.mk fun n ↦
      secondPqPoly x₁ x₂ y₁ yhat₂ u₁ u₂ y₁ vhat₂ wₑ wₒ zₑ zₒ
        pm₁ pm₂ pp₁ phatp₂ qm₁ qm₂ pp₁ qhatp₂ sₑ sₒ lam n) =
      tFraction
        (secondPqAlpha x₁ x₂ y₁ yhat₂ u₁ u₂ vhat₂ wₑ wₒ pm₁ pm₂ pp₁ phatp₂ qm₁ qm₂ qhatp₂
          sₑ sₒ lam)
        (secondPqDelta zₑ zₒ lam) := by
  have heq : (fun n ↦ secondPqPoly x₁ x₂ y₁ yhat₂ u₁ u₂ y₁ vhat₂ wₑ wₒ zₑ zₒ
      pm₁ pm₂ pp₁ phatp₂ qm₁ qm₂ pp₁ qhatp₂ sₑ sₒ lam n) =
      fun n ↦ secondMasterPoly (fun k ↦ pp₁ ^ k * y₁)
        (fun α β ↦ pm₁ ^ α * qm₁ ^ β * if β = 0 then x₁ else u₁)
        (fun α β ↦ pm₂ ^ α * qm₂ ^ β * if β = 0 then x₂ else u₂)
        (fun α β ↦ phatp₂ ^ α * qhatp₂ ^ β * if β = 0 then yhat₂ else vhat₂)
        (fun k ↦ if k = 0 then zₑ else sₑ ^ k * wₑ)
        (fun k ↦ if k = 0 then zₒ else sₒ ^ k * wₒ) lam n :=
    funext (secondPqPoly_eq_secondMasterPoly x₁ x₂ y₁ yhat₂ u₁ u₂ vhat₂ wₑ wₒ zₑ zₒ
      pm₁ pm₂ pp₁ phatp₂ qm₁ qm₂ qhatp₂ sₑ sₒ lam)
  rw [heq, secondMasterPoly_tFraction]
  refine tFraction_congr (fun m ↦ ?_) fun m ↦ ?_
  · rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k = 2 * k by omega, secondMasterAlpha_two_mul_add_one,
        secondPqAlpha_two_mul_add_one, sum_pq_record_split]; ring
    · rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, secondMasterAlpha_two_mul_add_two,
        secondPqAlpha_two_mul_add_two, sum_pq_record_split, sum_pq_record_split]
      simp only [Nat.succ_ne_zero, ↓reduceIte]; ring
  · rcases m with _ | m <;> simp [secondMasterDelta_def, secondPqDelta_def]

/-- Counterexample to the printed `p_{+1}^k` exponent in `(4.23)`--`(4.24)` of `arXiv:2212.07232v1`:
at `n = 1` over `ℤ` with `p_{+1} = 2` and all other parameters equal to `1`,
`secondPqPoly ... 1 = 2`, whereas the printed `p_{+1}^k` formula gives coefficient `3` at `X^1`. -/
theorem thm_4_7_printed_exponent_counterexample :
    let printedAlpha : ℕ → ℤ := fun m ↦
      if m = 0 then 0
      else
        let k := (m - 1) / 2
        if Odd m then (1 + (k : ℤ)) * (2 : ℤ) ^ (k + 1) * (1 + pqInt 1 1 k)
        else (1 + pqInt 1 1 k + 1) * (1 + pqInt 1 1 k + 1)
    secondPqPoly (1 : ℤ) 1 1 1 1 1 1 1 1 1 1 1 1 1 2 1 1 1 2 1 1 1 1 1 = 2 ∧
      coeff 1 (tFraction printedAlpha (secondPqDelta (1 : ℤ) 1 1)) = 3 ∧
      (PowerSeries.mk fun n ↦
        secondPqPoly (1 : ℤ) 1 1 1 1 1 1 1 1 1 1 1 1 1 2 1 1 1 2 1 1 1 1 n) ≠
        tFraction printedAlpha (secondPqDelta (1 : ℤ) 1 1) := by
  intro printedAlpha
  have h1 : secondPqPoly (1 : ℤ) 1 1 1 1 1 1 1 1 1 1 1 1 1 2 1 1 1 2 1 1 1 1 1 = 2 := by
    have hc := congrArg (coeff 1)
      (secondPqPoly_tFraction (1 : ℤ) 1 1 1 1 1 1 1 1 1 1 1 1 2 1 1 1 1 1 1 1)
    rw [coeff_mk, coeff_one_tFraction, secondPqDelta_one,
      show (1 : ℕ) = 2 * 0 + 1 by rfl, secondPqAlpha_two_mul_add_one] at hc
    simpa using hc
  have h2 : coeff 1 (tFraction printedAlpha (secondPqDelta (1 : ℤ) 1 1)) = 3 := by
    rw [coeff_one_tFraction, secondPqDelta_one]; simp [printedAlpha]
  exact ⟨h1, h2, fun heq ↦ by
    have hc := congrArg (coeff 1) heq; rw [coeff_mk, h1, h2] at hc; omega⟩

/-- Partial-numerator sequence for the record-renouncing specialization (`x₁ = u₁`, `x₂ = u₂`,
`yhat₂ = vhat₂`) in the Remark after Theorem 4.7 (,
L5107--5123), with the sharp exponent `p_{+1}^{k-1}`. -/
def secondPqRenounceAlpha {R : Type*} [CommRing R]
    (x₁ x₂ y₁ yhat₂ wₑ wₒ pm₁ pm₂ pp₁ phatp₂ qm₁ qm₂ qhatp₂ sₑ sₒ lam : R) (m : ℕ) : R :=
  if m = 0 then 0
  else
    let k := (m - 1) / 2
    if Odd m then
      (lam + (k : R)) * pp₁ ^ k * y₁ * pqInt pm₁ qm₁ (k + 1) * x₁
    else
      (pqInt pm₂ qm₂ (k + 1) * x₂ + lam * sₑ ^ (k + 1) * wₑ) *
        (pqInt phatp₂ qhatp₂ (k + 1) * yhat₂ + lam * sₒ ^ (k + 1) * wₒ)

theorem secondPqRenounceAlpha_def {R : Type*} [CommRing R]
    (x₁ x₂ y₁ yhat₂ wₑ wₒ pm₁ pm₂ pp₁ phatp₂ qm₁ qm₂ qhatp₂ sₑ sₒ lam : R) (m : ℕ) :
    secondPqRenounceAlpha x₁ x₂ y₁ yhat₂ wₑ wₒ pm₁ pm₂ pp₁ phatp₂ qm₁ qm₂ qhatp₂ sₑ sₒ lam m =
      if m = 0 then 0
      else
        let k := (m - 1) / 2
        if Odd m then
          (lam + (k : R)) * pp₁ ^ k * y₁ * pqInt pm₁ qm₁ (k + 1) * x₁
        else
          (pqInt pm₂ qm₂ (k + 1) * x₂ + lam * sₑ ^ (k + 1) * wₑ) *
            (pqInt phatp₂ qhatp₂ (k + 1) * yhat₂ + lam * sₒ ^ (k + 1) * wₒ) := by rfl

@[simp]
theorem secondPqRenounceAlpha_two_mul_add_one {R : Type*} [CommRing R]
    (x₁ x₂ y₁ yhat₂ wₑ wₒ pm₁ pm₂ pp₁ phatp₂ qm₁ qm₂ qhatp₂ sₑ sₒ lam : R) (k : ℕ) :
    secondPqRenounceAlpha x₁ x₂ y₁ yhat₂ wₑ wₒ pm₁ pm₂ pp₁ phatp₂ qm₁ qm₂ qhatp₂ sₑ sₒ lam
      (2 * k + 1) =
      (lam + (k : R)) * pp₁ ^ k * y₁ * pqInt pm₁ qm₁ (k + 1) * x₁ := by
  have ho : Odd (2 * k + 1) := ⟨k, rfl⟩
  rw [secondPqRenounceAlpha_def]; dsimp only
  rw [ite_eq_right (Nat.succ_ne_zero _), ite_eq_left ho,
    show (2 * k + 1 - 1) / 2 = k by omega]

@[simp]
theorem secondPqRenounceAlpha_two_mul_add_two {R : Type*} [CommRing R]
    (x₁ x₂ y₁ yhat₂ wₑ wₒ pm₁ pm₂ pp₁ phatp₂ qm₁ qm₂ qhatp₂ sₑ sₒ lam : R) (k : ℕ) :
    secondPqRenounceAlpha x₁ x₂ y₁ yhat₂ wₑ wₒ pm₁ pm₂ pp₁ phatp₂ qm₁ qm₂ qhatp₂ sₑ sₒ lam
      (2 * k + 2) =
      (pqInt pm₂ qm₂ (k + 1) * x₂ + lam * sₑ ^ (k + 1) * wₑ) *
        (pqInt phatp₂ qhatp₂ (k + 1) * yhat₂ + lam * sₒ ^ (k + 1) * wₒ) := by
  rw [secondPqRenounceAlpha_def]
  have hno : ¬ Odd (2 * k + 2) := by rw [Nat.not_odd_iff_even]; exact ⟨k + 1, by omega⟩
  dsimp only
  rw [ite_eq_right (Nat.succ_ne_zero _), ite_eq_right hno,
    show (2 * k + 2 - 1) / 2 = k by omega]

/-- **Remark after Theorem 4.7** (, §4.2, L5107--5123):
renouncing records (`x₁ = u₁`, `x₂ = u₂`, `yhat₂ = vhat₂`), with the sharp exponent `p_{+1}^{k-1}`
and `δ₁ = λ^2 zₑ zₒ`. -/
theorem secondPqPoly_renounce_records_tFraction {R : Type*} [CommRing R]
    (x₁ x₂ y₁ yhat₂ wₑ wₒ zₑ zₒ pm₁ pm₂ pp₁ phatp₂ qm₁ qm₂ qhatp₂ sₑ sₒ lam : R) :
    (PowerSeries.mk fun n ↦
      secondPqPoly x₁ x₂ y₁ yhat₂ x₁ x₂ y₁ yhat₂ wₑ wₒ zₑ zₒ
        pm₁ pm₂ pp₁ phatp₂ qm₁ qm₂ pp₁ qhatp₂ sₑ sₒ lam n) =
      tFraction
        (secondPqRenounceAlpha x₁ x₂ y₁ yhat₂ wₑ wₒ pm₁ pm₂ pp₁ phatp₂ qm₁ qm₂ qhatp₂ sₑ sₒ lam)
        (secondPqDelta zₑ zₒ lam) := by
  rw [secondPqPoly_tFraction]
  refine tFraction_congr (fun m ↦ ?_) fun _ ↦ rfl
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k = 2 * k by omega, secondPqAlpha_two_mul_add_one,
      secondPqRenounceAlpha_two_mul_add_one, ← pow_add_mul_pqInt pm₁ qm₁ k]; ring
  · rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, secondPqAlpha_two_mul_add_two,
      secondPqRenounceAlpha_two_mul_add_two, ← pow_add_mul_pqInt pm₂ qm₂ k,
      ← pow_add_mul_pqInt phatp₂ qhatp₂ k]; ring

/-- Counterexample to printed `δ₁ = zₑ zₒ` (omitting `λ^2`) in `(4.25c)` of `arXiv:2212.07232v1`:
at `n = 1` over `ℤ` with `λ = 2` and all other parameters equal to `1`, `secondPqPoly ... 1 = 6`,
whereas `δ₁ = zₑ zₒ` gives coefficient `3` at `X^1`. -/
theorem remark_4_7_printed_delta_counterexample :
    let printedDelta : ℕ → ℤ := fun m ↦ if m = 1 then 1 else 0
    secondPqPoly (1 : ℤ) 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 2 1 = 6 ∧
      coeff 1 (tFraction
        (secondPqRenounceAlpha (1 : ℤ) 1 1 1 1 1 1 1 1 1 1 1 1 1 1 2) printedDelta) = 3 ∧
      (PowerSeries.mk fun n ↦
        secondPqPoly (1 : ℤ) 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 2 n) ≠
        tFraction (secondPqRenounceAlpha (1 : ℤ) 1 1 1 1 1 1 1 1 1 1 1 1 1 1 2) printedDelta := by
  intro printedDelta
  have h1 : secondPqPoly (1 : ℤ) 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 2 1 = 6 := by
    have hc := congrArg (coeff 1)
      (secondPqPoly_renounce_records_tFraction (1 : ℤ) 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 2)
    rw [coeff_mk, coeff_one_tFraction, secondPqDelta_one,
      show (1 : ℕ) = 2 * 0 + 1 by rfl, secondPqRenounceAlpha_two_mul_add_one] at hc
    simpa using hc
  have h2 : coeff 1 (tFraction
      (secondPqRenounceAlpha (1 : ℤ) 1 1 1 1 1 1 1 1 1 1 1 1 1 1 2) printedDelta) = 3 := by
    rw [coeff_one_tFraction, show (1 : ℕ) = 2 * 0 + 1 by rfl,
      secondPqRenounceAlpha_two_mul_add_one]
    simp [printedDelta]
  exact ⟨h1, h2, fun heq ↦ by
    have hc := congrArg (coeff 1) heq; rw [coeff_mk, h1, h2] at hc; omega⟩

/-- S-fraction coefficient sequence for Corollary 4.8 (, L5170--5176).
-/
def secondStarPqAlpha {R : Type*} [CommRing R] (x u wₑ pm qm lam : R) (m : ℕ) : R :=
  if m = 0 then 0
  else
    let k := (m - 1) / 2
    if Odd m then
      (lam + (k : R)) * (pm ^ k * x + qm * pqInt pm qm k * u + lam * wₑ)
    else
      (lam + ((k + 1 : ℕ) : R)) * (pm ^ k * x + qm * pqInt pm qm k * u)

theorem secondStarPqAlpha_def {R : Type*} [CommRing R] (x u wₑ pm qm lam : R) (m : ℕ) :
    secondStarPqAlpha x u wₑ pm qm lam m =
      if m = 0 then 0
      else
        let k := (m - 1) / 2
        if Odd m then
          (lam + (k : R)) * (pm ^ k * x + qm * pqInt pm qm k * u + lam * wₑ)
        else
          (lam + ((k + 1 : ℕ) : R)) * (pm ^ k * x + qm * pqInt pm qm k * u) := by rfl

@[simp]
theorem secondStarPqAlpha_two_mul_add_one {R : Type*} [CommRing R] (x u wₑ pm qm lam : R)
    (k : ℕ) :
    secondStarPqAlpha x u wₑ pm qm lam (2 * k + 1) =
      (lam + (k : R)) * (pm ^ k * x + qm * pqInt pm qm k * u + lam * wₑ) := by
  have ho : Odd (2 * k + 1) := ⟨k, rfl⟩
  rw [secondStarPqAlpha_def]; dsimp only
  rw [ite_eq_right (Nat.succ_ne_zero _), ite_eq_left ho,
    show (2 * k + 1 - 1) / 2 = k by omega]

@[simp]
theorem secondStarPqAlpha_two_mul_add_two {R : Type*} [CommRing R] (x u wₑ pm qm lam : R)
    (k : ℕ) :
    secondStarPqAlpha x u wₑ pm qm lam (2 * k + 2) =
      (lam + ((k + 1 : ℕ) : R)) * (pm ^ k * x + qm * pqInt pm qm k * u) := by
  rw [secondStarPqAlpha_def]
  have hno : ¬ Odd (2 * k + 2) := by rw [Nat.not_odd_iff_even]; exact ⟨k + 1, by omega⟩
  dsimp only
  rw [ite_eq_right (Nat.succ_ne_zero _), ite_eq_right hno,
    show (2 * k + 2 - 1) / 2 = k by omega]

/-- **Corollary 4.8** (, §4.2, L5143--5178): *S-fraction for
D-permutations counting number of cycles, `(p, q)`-generalization*. -/
theorem secondStarPqPoly_sFraction {R : Type*} [CommRing R] (x u wₑ pm qm lam : R) :
    (PowerSeries.mk fun n ↦ secondStarPqPoly x u wₑ pm qm lam n) =
      sFraction (secondStarPqAlpha x u wₑ pm qm lam) := by
  have heq : (fun n ↦ secondStarPqPoly x u wₑ pm qm lam n) =
      fun n ↦ secondPqPoly x x 1 1 u u 1 1 wₑ 1 wₑ 1 pm pm 1 1 qm qm 1 1 1 1 lam n :=
    funext (secondStarPqPoly_eq_secondPqPoly x u wₑ pm qm lam)
  rw [heq, secondPqPoly_tFraction, sFraction_def]
  refine tFraction_eq_of_even_contraction
    (fun k ↦ by rw [show 2 * (k + 1) = 2 * k + 2 by omega]; exact secondPqDelta_add_two _ _ _ _)
    (fun _ ↦ rfl) ?_ (fun k ↦ ?_) fun k ↦ ?_
  · rw [show (1 : ℕ) = 2 * 0 + 1 by rfl, secondPqAlpha_two_mul_add_one,
      secondStarPqAlpha_two_mul_add_one, secondPqDelta_one, Pi.zero_apply]
    simp only [Nat.cast_zero, add_zero, pow_zero, pqInt_zero, mul_zero, mul_one]; ring
  · rw [show 2 * k + 3 = 2 * (k + 1) + 1 by omega, secondPqAlpha_two_mul_add_two,
      secondPqAlpha_two_mul_add_one, secondStarPqAlpha_two_mul_add_two,
      secondStarPqAlpha_two_mul_add_one,
      show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, secondPqDelta_add_two, Pi.zero_apply]
    simp only [one_pow, mul_one, pqInt_one_one, one_mul, Nat.cast_add, Nat.cast_one]; ring
  · rw [secondPqAlpha_two_mul_add_one, secondPqAlpha_two_mul_add_two,
      secondStarPqAlpha_two_mul_add_one, secondStarPqAlpha_two_mul_add_two]
    simp only [one_pow, mul_one, pqInt_one_one, one_mul, Nat.cast_add, Nat.cast_one]; ring

/-- Extract the `[λ¹]` linear term from a polynomial T-fraction when `P 0 = 1`, `P (n + 1)` has
zero constant term, `δ₁` vanishes to order `O(λ²)`, and `δ_{k+2} = 0`. -/
theorem extract_lam_one_tFraction {R : Type*} [CommRing R]
    {P α δ : ℕ → Polynomial R} {c : R}
    (hTF : PowerSeries.mk P = tFraction α δ)
    (hP0 : P 0 = 1)
    (hPn0 : ∀ n, (P (n + 1)).coeff 0 = 0)
    (hδ1_0 : (δ 1).coeff 0 = 0)
    (hδ1_1 : (δ 1).coeff 1 = 0)
    (hδ2 : ∀ k, δ (k + 2) = 0)
    (hα1_0 : (α 1).coeff 0 = 0)
    (hα1_1 : (α 1).coeff 1 = c) :
    (PowerSeries.mk fun n ↦ (P (n + 1)).coeff 1) =
      PowerSeries.C c * sFraction (fun k ↦ (α (k + 1)).coeff 0) := by
  let ev0 : Polynomial R →+* R := Polynomial.evalRingHom 0
  have hev0 : ∀ f : Polynomial R, ev0 f = f.coeff 0 := fun f ↦
    (Polynomial.coeff_zero_eq_eval_zero f).symm
  let F : PowerSeries (Polynomial R) := PowerSeries.mk P
  let T₁ : PowerSeries (Polynomial R) := tFraction (fun k ↦ α (k + 1)) (fun k ↦ δ (k + 1))
  have hT₁_sfrac : T₁ = sFraction (fun k ↦ α (k + 1)) := by
    rw [sFraction_def]; exact tFraction_congr (fun _ ↦ rfl) hδ2
  have hmap_F : PowerSeries.map ev0 F = 1 := by
    ext m; rcases m with _ | m
    · simp [F, hP0]
    · rw [coeff_map, coeff_mk, hev0, hPn0 m, coeff_one,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m))]
  have hmap_T₁ : PowerSeries.map ev0 T₁ = sFraction (fun k ↦ (α (k + 1)).coeff 0) := by
    rw [hT₁_sfrac, map_sFraction]; exact sFraction_congr fun k ↦ hev0 (α (k + 2))
  have hmul := mul_tFraction_eq_one α δ
  rw [← hTF] at hmul
  change (1 - C (δ 1) * X - C (α 1) * X * T₁) * F = 1 at hmul
  have hrew : (1 - C (δ 1) * X - C (α 1) * X * T₁) * F =
      F - C (δ 1) * (X * F) - C (α 1) * (X * (T₁ * F)) := by ring
  rw [hrew] at hmul
  ext n
  rw [coeff_mk, coeff_C_mul]
  have hn := congrArg (coeff (n + 1)) hmul
  rw [map_sub, map_sub, coeff_mk, coeff_C_mul, coeff_C_mul, coeff_succ_X_mul, coeff_succ_X_mul,
    coeff_mk, coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n))] at hn
  have hPn1 : P (n + 1) = δ 1 * P n + α 1 * coeff n (T₁ * F) := by linear_combination hn
  have hcoeff1_mul : ∀ p q : Polynomial R,
      (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := fun p q ↦ by
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ]
  rw [hPn1, Polynomial.coeff_add, hcoeff1_mul, hcoeff1_mul, hδ1_0, hδ1_1, hα1_0, hα1_1]
  simp only [zero_mul, add_zero, zero_add]
  have h0 : (coeff n (T₁ * F)).coeff 0 = coeff n (sFraction (fun k ↦ (α (k + 1)).coeff 0)) := by
    rw [← hev0, ← coeff_map, map_mul, hmap_T₁, hmap_F, mul_one]
  rw [h0]

/-- Every permutation of `[2(n + 1)]` has strictly positive cycle count `0 < cycCount σ`. -/
theorem cycCount_pos_succ {n : ℕ} (σ : Perm (Fin (2 * (n + 1)))) : 0 < cycCount σ := by
  rw [cycCount_def]
  by_cases h1 : σ = 1
  · subst h1
    have hf : 0 < fixCount (1 : Perm (Fin (2 * (n + 1)))) := by
      rw [fixCount_def]; exact Finset.card_pos.mpr ⟨0, by simp⟩
    omega
  · have hct : 0 < σ.cycleType.card := Multiset.card_pos.mpr (mt Perm.cycleType_eq_zero.mp h1)
    omega

/-- Sum over `DCycle (n + 1)` equals the coefficient of `λ^1` in the `DPerm (n + 1)` sum. -/
theorem sum_dcycle_eq_coeff_one {R : Type*} [CommRing R] (n : ℕ) (w : DPerm (n + 1) → R) :
    (∑ σ : DCycle (n + 1), w σ.1) =
      (∑ σ : DPerm (n + 1), Polynomial.C (w σ) * Polynomial.X ^ cycCount σ.1).coeff 1 := by
  rw [← Polynomial.lcoeff_apply, map_sum,
    ← Finset.sum_subtype (Finset.univ.filter fun σ : DPerm (n + 1) ↦ cycCount σ.1 = 1)
      (fun _ ↦ by simp) w]
  symm
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases h : cycCount σ.1 = 1
  · simp [h]
  · simp [h, Ne.symm h]

/-- S-fraction coefficient sequence for Corollary 4.9
(, L5243--5252), with the sharp exponent `p_{+1}^k`
(`pp₁ ^ (k + 1)` at `2k + 2`). -/
def dcyclePqAlpha {R : Type*} [CommRing R]
    (x₁ x₂ y₁ yhat₂ u₁ u₂ vhat₂ pm₁ pm₂ pp₁ phatp₂ qm₁ qm₂ qhatp₂ : R) (m : ℕ) : R :=
  if m = 0 then 0
  else
    let k := (m - 1) / 2
    if Odd m then
      (pm₂ ^ k * x₂ + qm₂ * pqInt pm₂ qm₂ k * u₂) *
        (phatp₂ ^ k * yhat₂ + qhatp₂ * pqInt phatp₂ qhatp₂ k * vhat₂)
    else
      (pm₁ ^ (k + 1) * x₁ + qm₁ * pqInt pm₁ qm₁ (k + 1) * u₁) *
        (((k + 1 : ℕ) : R) * pp₁ ^ (k + 1) * y₁)

theorem dcyclePqAlpha_def {R : Type*} [CommRing R]
    (x₁ x₂ y₁ yhat₂ u₁ u₂ vhat₂ pm₁ pm₂ pp₁ phatp₂ qm₁ qm₂ qhatp₂ : R) (m : ℕ) :
    dcyclePqAlpha x₁ x₂ y₁ yhat₂ u₁ u₂ vhat₂ pm₁ pm₂ pp₁ phatp₂ qm₁ qm₂ qhatp₂ m =
      if m = 0 then 0
      else
        let k := (m - 1) / 2
        if Odd m then
          (pm₂ ^ k * x₂ + qm₂ * pqInt pm₂ qm₂ k * u₂) *
            (phatp₂ ^ k * yhat₂ + qhatp₂ * pqInt phatp₂ qhatp₂ k * vhat₂)
        else
          (pm₁ ^ (k + 1) * x₁ + qm₁ * pqInt pm₁ qm₁ (k + 1) * u₁) *
            (((k + 1 : ℕ) : R) * pp₁ ^ (k + 1) * y₁) := by rfl

@[simp]
theorem dcyclePqAlpha_two_mul_add_one {R : Type*} [CommRing R]
    (x₁ x₂ y₁ yhat₂ u₁ u₂ vhat₂ pm₁ pm₂ pp₁ phatp₂ qm₁ qm₂ qhatp₂ : R) (k : ℕ) :
    dcyclePqAlpha x₁ x₂ y₁ yhat₂ u₁ u₂ vhat₂ pm₁ pm₂ pp₁ phatp₂ qm₁ qm₂ qhatp₂ (2 * k + 1) =
      (pm₂ ^ k * x₂ + qm₂ * pqInt pm₂ qm₂ k * u₂) *
        (phatp₂ ^ k * yhat₂ + qhatp₂ * pqInt phatp₂ qhatp₂ k * vhat₂) := by
  have ho : Odd (2 * k + 1) := ⟨k, rfl⟩
  rw [dcyclePqAlpha_def]; dsimp only
  rw [ite_eq_right (Nat.succ_ne_zero _), ite_eq_left ho,
    show (2 * k + 1 - 1) / 2 = k by omega]

@[simp]
theorem dcyclePqAlpha_two_mul_add_two {R : Type*} [CommRing R]
    (x₁ x₂ y₁ yhat₂ u₁ u₂ vhat₂ pm₁ pm₂ pp₁ phatp₂ qm₁ qm₂ qhatp₂ : R) (k : ℕ) :
    dcyclePqAlpha x₁ x₂ y₁ yhat₂ u₁ u₂ vhat₂ pm₁ pm₂ pp₁ phatp₂ qm₁ qm₂ qhatp₂ (2 * k + 2) =
      (pm₁ ^ (k + 1) * x₁ + qm₁ * pqInt pm₁ qm₁ (k + 1) * u₁) *
        (((k + 1 : ℕ) : R) * pp₁ ^ (k + 1) * y₁) := by
  rw [dcyclePqAlpha_def]
  have hno : ¬ Odd (2 * k + 2) := by rw [Nat.not_odd_iff_even]; exact ⟨k + 1, by omega⟩
  dsimp only
  rw [ite_eq_right (Nat.succ_ne_zero _), ite_eq_right hno,
    show (2 * k + 2 - 1) / 2 = k by omega]

/-- **Corollary 4.9** (, §4.2, L5224--5254): *S-fraction for
D-cycles, `(p, q)`-generalization*, with the sharp prefactor `x₁ * y₁` and `p_{+1}^k` in `α_{2k}`.
-/
theorem dcyclePqPoly_sFraction {R : Type*} [CommRing R]
    (x₁ x₂ y₁ yhat₂ u₁ u₂ vhat₂ pm₁ pm₂ pp₁ phatp₂ qm₁ qm₂ qhatp₂ : R) :
    (PowerSeries.mk fun n ↦
      dcyclePqPoly x₁ x₂ y₁ yhat₂ u₁ u₂ y₁ vhat₂ pm₁ pm₂ pp₁ phatp₂ qm₁ qm₂ pp₁ qhatp₂ (n + 1)) =
      PowerSeries.C (x₁ * y₁) *
        sFraction (dcyclePqAlpha x₁ x₂ y₁ yhat₂ u₁ u₂ vhat₂
          pm₁ pm₂ pp₁ phatp₂ qm₁ qm₂ qhatp₂) := by
  let cP : R →+* Polynomial R := Polynomial.C
  let w : ∀ {m : ℕ}, DPerm m → R := fun σ ↦
    x₁ ^ eareccpeak σ.1 * x₂ ^ eareccdfall σ.1 * y₁ ^ ereccval σ.1 *
    yhat₂ ^ ereccdrise' σ.1 * u₁ ^ nrcpeak σ.1 * u₂ ^ nrcdfall σ.1 *
    y₁ ^ nrcval σ.1 * vhat₂ ^ nrcdrise' σ.1 * pm₁ ^ lcrosscpeak σ.1 *
    pm₂ ^ lcrosscdfall σ.1 * pp₁ ^ ucrosscval σ.1 * phatp₂ ^ ucrosscdrise' σ.1 *
    qm₁ ^ lnestcpeak σ.1 * qm₂ ^ lnestcdfall σ.1 * pp₁ ^ unestcval σ.1 *
    qhatp₂ ^ unestcdrise' σ.1
  let P : ℕ → Polynomial R := fun n ↦
    secondPqPoly (cP x₁) (cP x₂) (cP y₁) (cP yhat₂) (cP u₁) (cP u₂) (cP y₁) (cP vhat₂)
      1 1 1 1 (cP pm₁) (cP pm₂) (cP pp₁) (cP phatp₂) (cP qm₁) (cP qm₂) (cP pp₁) (cP qhatp₂)
      1 1 Polynomial.X n
  let α := secondPqAlpha (cP x₁) (cP x₂) (cP y₁) (cP yhat₂) (cP u₁) (cP u₂) (cP vhat₂)
    1 1 (cP pm₁) (cP pm₂) (cP pp₁) (cP phatp₂) (cP qm₁) (cP qm₂) (cP qhatp₂) 1 1 Polynomial.X
  let δ := secondPqDelta (1 : Polynomial R) 1 Polynomial.X
  have hP_eq : ∀ m, P m = ∑ σ : DPerm m, cP (w σ) * Polynomial.X ^ cycCount σ.1 := fun m ↦ by
    dsimp only [P, w]; rw [secondPqPoly_def]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [one_pow, mul_one, map_mul, map_pow]
  have hTF : PowerSeries.mk P = tFraction α δ :=
    secondPqPoly_tFraction _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hP0 : P 0 = 1 := by
    have h0 := congrArg (coeff 0) hTF
    rw [coeff_mk, coeff_zero_eq_constantCoeff, constantCoeff_tFraction] at h0
    exact h0
  have hPn0 : ∀ n, (P (n + 1)).coeff 0 = 0 := fun n ↦ by
    rw [hP_eq, ← Polynomial.lcoeff_apply, map_sum]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      ite_eq_right (ne_of_lt (cycCount_pos_succ σ.1)), mul_zero]
  have hα1 : α 1 = cP (x₁ * y₁) * Polynomial.X := by
    dsimp only [α]
    rw [show (1 : ℕ) = 2 * 0 + 1 by rfl, secondPqAlpha_two_mul_add_one]
    simp only [Nat.cast_zero, add_zero, pow_zero, pqInt_zero, mul_zero, one_mul, map_mul]; ring
  have hex := extract_lam_one_tFraction (c := x₁ * y₁) hTF hP0 hPn0
    (by dsimp only [δ]; rw [secondPqDelta_one]; simp)
    (by dsimp only [δ]; rw [secondPqDelta_one]; simp)
    (fun k ↦ by dsimp only [δ]; exact secondPqDelta_add_two _ _ _ k)
    (by rw [hα1]; simp) (by rw [hα1]; simp [cP])
  have hlhs : (PowerSeries.mk fun n ↦ dcyclePqPoly x₁ x₂ y₁ yhat₂ u₁ u₂ y₁ vhat₂
      pm₁ pm₂ pp₁ phatp₂ qm₁ qm₂ pp₁ qhatp₂ (n + 1)) =
      PowerSeries.mk fun n ↦ (P (n + 1)).coeff 1 := by
    ext n; rw [coeff_mk, coeff_mk, hP_eq, dcyclePqPoly_def]
    exact sum_dcycle_eq_coeff_one n w
  rw [hlhs, hex]
  congr 1
  let ev0 : Polynomial R →+* R := Polynomial.evalRingHom 0
  have hev0 : ∀ p : Polynomial R, p.coeff 0 = ev0 p := fun p ↦ Polynomial.coeff_zero_eq_eval_zero p
  have hev0_C : ∀ r : R, ev0 (cP r) = r := fun r ↦ by simp [ev0, cP]
  have hev0_X : ev0 Polynomial.X = 0 := by simp [ev0]
  refine sFraction_congr fun k ↦ ?_
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have h1 : j + j + 1 + 1 = 2 * j + 2 := by omega
    have h2 : j + j + 1 = 2 * j + 1 := by omega
    conv_lhs => rw [h1]
    conv_rhs => rw [h2]
    dsimp only [α]
    rw [secondPqAlpha_two_mul_add_two, dcyclePqAlpha_two_mul_add_one]
    simp only [hev0, map_add, map_mul, map_pow, map_one, map_pqInt, hev0_C, hev0_X, zero_mul,
      add_zero]
  · have h1 : 2 * j + 1 + 1 + 1 = 2 * (j + 1) + 1 := by omega
    have h2 : 2 * j + 1 + 1 = 2 * j + 2 := by omega
    conv_lhs => rw [h1]
    conv_rhs => rw [h2]
    dsimp only [α]
    rw [secondPqAlpha_two_mul_add_one, dcyclePqAlpha_two_mul_add_two]
    simp only [hev0, map_add, map_mul, map_pow, map_natCast, map_pqInt, hev0_C, hev0_X, zero_add]
    ring

/-- Counterexample to the printed prefactor `p_{+1} x₁ y₁` in `(4.30)` of `arXiv:2212.07232v1`:
at `n = 0` (`DCycle 1`) over `ℤ` with `p_{+1} = 2` and all other parameters equal to `1`,
`dcyclePqPoly ... 1 = 1` (not `p_{+1} = 2`). -/
theorem cor_4_9_printed_prefactor_counterexample :
    dcyclePqPoly (1 : ℤ) 1 1 1 1 1 1 1 1 1 2 1 1 1 2 1 1 = 1 ∧
      (2 : ℤ) * 1 * 1 = 2 ∧
      dcyclePqPoly (1 : ℤ) 1 1 1 1 1 1 1 1 1 2 1 1 1 2 1 1 ≠ (2 : ℤ) * 1 * 1 := by
  have hc := congrArg (coeff 0)
    (dcyclePqPoly_sFraction (1 : ℤ) 1 1 1 1 1 1 1 1 2 1 1 1 1)
  rw [coeff_mk, coeff_C_mul, coeff_zero_eq_constantCoeff, constantCoeff_sFraction, mul_one] at hc
  exact ⟨hc, by norm_num, by rw [hc]; decide⟩

/-! ### Section 4.1: Theorem 4.2, Remarks, Corollaries 4.3 & 4.6, and Genocchi Counts -/

/-- Partial-numerator sequence `α_m` (`m ≥ 1`) for Theorem 4.2
(,
L4401--4409). -/
def secondAlpha {R : Type*} [CommRing R]
    (x₁ x₂ y₁ yhat₂ u₁ u₂ vhat₂ wₑ wₒ lam : R) (m : ℕ) : R :=
  if m = 0 then 0
  else
    let k := (m - 1) / 2
    if Odd m then
      (lam + (k : R)) * (x₁ + (k : R) * u₁) * y₁
    else
      (x₂ + (k : R) * u₂ + lam * wₑ) * (yhat₂ + (k : R) * vhat₂ + lam * wₒ)

theorem secondAlpha_def {R : Type*} [CommRing R]
    (x₁ x₂ y₁ yhat₂ u₁ u₂ vhat₂ wₑ wₒ lam : R) (m : ℕ) :
    secondAlpha x₁ x₂ y₁ yhat₂ u₁ u₂ vhat₂ wₑ wₒ lam m =
      if m = 0 then 0
      else
        let k := (m - 1) / 2
        if Odd m then
          (lam + (k : R)) * (x₁ + (k : R) * u₁) * y₁
        else
          (x₂ + (k : R) * u₂ + lam * wₑ) * (yhat₂ + (k : R) * vhat₂ + lam * wₒ) := by rfl

@[simp]
theorem secondAlpha_two_mul_add_one {R : Type*} [CommRing R]
    (x₁ x₂ y₁ yhat₂ u₁ u₂ vhat₂ wₑ wₒ lam : R) (k : ℕ) :
    secondAlpha x₁ x₂ y₁ yhat₂ u₁ u₂ vhat₂ wₑ wₒ lam (2 * k + 1) =
      (lam + (k : R)) * (x₁ + (k : R) * u₁) * y₁ := by
  have ho : Odd (2 * k + 1) := ⟨k, rfl⟩
  rw [secondAlpha_def]; dsimp only
  rw [ite_eq_right (Nat.succ_ne_zero _), ite_eq_left ho,
    show (2 * k + 1 - 1) / 2 = k by omega]

@[simp]
theorem secondAlpha_two_mul_add_two {R : Type*} [CommRing R]
    (x₁ x₂ y₁ yhat₂ u₁ u₂ vhat₂ wₑ wₒ lam : R) (k : ℕ) :
    secondAlpha x₁ x₂ y₁ yhat₂ u₁ u₂ vhat₂ wₑ wₒ lam (2 * k + 2) =
      (x₂ + (k : R) * u₂ + lam * wₑ) * (yhat₂ + (k : R) * vhat₂ + lam * wₒ) := by
  rw [secondAlpha_def]
  have hno : ¬ Odd (2 * k + 2) := by rw [Nat.not_odd_iff_even]; exact ⟨k + 1, by omega⟩
  dsimp only
  rw [ite_eq_right (Nat.succ_ne_zero _), ite_eq_right hno,
    show (2 * k + 2 - 1) / 2 = k by omega]

/-- Partial-denominator sequence `δ_m` (`δ₁ = λ^2 zₑ zₒ`, `δ_m = 0` for `m ≥ 2`) for Theorem 4.2.
-/
def secondDelta {R : Type*} [CommRing R] (zₑ zₒ lam : R) (m : ℕ) : R :=
  if m = 1 then lam ^ 2 * zₑ * zₒ else 0

theorem secondDelta_def {R : Type*} [CommRing R] (zₑ zₒ lam : R) (m : ℕ) :
    secondDelta zₑ zₒ lam m = if m = 1 then lam ^ 2 * zₑ * zₒ else 0 := by rfl

@[simp] theorem secondDelta_one {R : Type*} [CommRing R] (zₑ zₒ lam : R) :
    secondDelta zₑ zₒ lam 1 = lam ^ 2 * zₑ * zₒ := by simp [secondDelta_def]

@[simp] theorem secondDelta_add_two {R : Type*} [CommRing R] (zₑ zₒ lam : R) (k : ℕ) :
    secondDelta zₑ zₒ lam (k + 2) = 0 := by
  rw [secondDelta_def, ite_eq_right_iff.mpr (by omega)]

/-- **Theorem 4.2** (, §4.1, L4386--4410): *Second T-fraction for
D-permutations*. -/
theorem secondPoly_tFraction {R : Type*} [CommRing R]
    (x₁ x₂ y₁ yhat₂ u₁ u₂ vhat₂ wₑ wₒ zₑ zₒ lam : R) :
    (PowerSeries.mk fun n ↦
      secondPoly x₁ x₂ y₁ yhat₂ u₁ u₂ y₁ vhat₂ wₑ wₒ zₑ zₒ lam n) =
      tFraction (secondAlpha x₁ x₂ y₁ yhat₂ u₁ u₂ vhat₂ wₑ wₒ lam)
        (secondDelta zₑ zₒ lam) := by
  have heq : (fun n ↦ secondPoly x₁ x₂ y₁ yhat₂ u₁ u₂ y₁ vhat₂ wₑ wₒ zₑ zₒ lam n) =
      fun n ↦ secondPqPoly x₁ x₂ y₁ yhat₂ u₁ u₂ y₁ vhat₂ wₑ wₒ zₑ zₒ
        1 1 1 1 1 1 1 1 1 1 lam n :=
    funext (secondPoly_eq_secondPqPoly x₁ x₂ y₁ yhat₂ u₁ u₂ y₁ vhat₂ wₑ wₒ zₑ zₒ lam)
  rw [heq, secondPqPoly_tFraction]
  refine tFraction_congr (fun m ↦ ?_) fun m ↦ ?_
  · rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k = 2 * k by omega, secondPqAlpha_two_mul_add_one,
        secondAlpha_two_mul_add_one]
      simp; ring
    · rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, secondPqAlpha_two_mul_add_two,
        secondAlpha_two_mul_add_two]
      simp
  · rcases m with _ | m <;> simp [secondPqDelta_def, secondDelta_def]

private theorem sum_dperm_subtype_zero {R : Type*} [CommRing R] (n : ℕ)
    (P : DPerm n → Prop) [DecidablePred P]
    (f g : DPerm n → R)
    (hvan : ∀ σ : DPerm n, ¬ P σ → g σ = 0)
    (heq : ∀ σ : DPerm n, P σ → f σ = g σ) :
    (∑ σ : {σ : DPerm n // P σ}, f σ.1) = ∑ σ : DPerm n, g σ := by
  rw [← Finset.sum_subtype (Finset.univ.filter P) (fun _ ↦ by simp)]
  have h1 : (∑ σ ∈ Finset.univ.filter P, f σ) = ∑ σ ∈ Finset.univ.filter P, g σ :=
    Finset.sum_congr rfl fun σ hσ ↦ heq σ (Finset.mem_filter.mp hσ).2
  rw [h1]
  exact Finset.sum_subset (Finset.subset_univ _) fun σ _ hnot ↦
    hvan σ fun hp ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)

private theorem sFraction_parity_eq {R : Type*} [CommRing R] (α α' : ℕ → R)
    (hodd : ∀ k, α (2 * k + 1) = α' (2 * k + 1))
    (heven : ∀ k, α (2 * k + 2) = α' (2 * k + 2)) :
    sFraction α = sFraction α' :=
  sFraction_congr fun m ↦ by
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k + 1 = 2 * k + 1 by omega]; exact hodd k
    · rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega]; exact heven k

private theorem ite_two_mul_add_one {α : Type*} {a b c : α} (k : ℕ) :
    (if 2 * k + 1 = 0 then a else if Odd (2 * k + 1) then b else c) = b := by
  have ho : Odd (2 * k + 1) := ⟨k, rfl⟩
  rw [ite_eq_right (Nat.succ_ne_zero _), ite_eq_left ho]

private theorem ite_two_mul_add_two {α : Type*} {a b c : α} (k : ℕ) :
    (if 2 * k + 2 = 0 then a else if Odd (2 * k + 2) then b else c) = c := by
  have hno : ¬ Odd (2 * k + 2) := by rw [Nat.not_odd_iff_even]; exact ⟨k + 1, by omega⟩
  rw [ite_eq_right (Nat.succ_ne_zero _), ite_eq_right hno]

/-- **Pan D-derangement S-fraction Remark** (`\cite[eq.~(4.4)]{Pan_21}`, §4.1, L4426--4433):
the cycle-counting generating series of D-derangements `DPermEO n` equals the S-fraction with
`α_{2k-1} = k (λ + k - 1)` and `α_{2k} = k^2`. -/
theorem dpermEO_cyc_sFraction {R : Type*} [CommRing R] (lam : R) :
    (PowerSeries.mk fun n ↦ ∑ σ : DPermEO n, lam ^ cycCount σ.1.1) =
      sFraction (fun m ↦ if m = 0 then 0 else
        let k := (m - 1) / 2
        if Odd m then ((k + 1 : ℕ) : R) * (lam + (k : R)) else ((k + 1 : ℕ) : R) ^ 2) := by
  have heq : (PowerSeries.mk fun n ↦ ∑ σ : DPermEO n, lam ^ cycCount σ.1.1) =
      PowerSeries.mk fun n ↦ secondPoly (1 : R) 1 1 1 1 1 1 1 0 0 0 0 lam n := by
    ext n; rw [coeff_mk, coeff_mk, secondPoly_def]
    refine sum_dperm_subtype_zero n (fun σ ↦ IsDerangementPerm σ.1)
      (fun σ ↦ lam ^ cycCount σ.1)
      (fun σ ↦ 1 ^ eareccpeak σ.1 * 1 ^ eareccdfall σ.1 * 1 ^ ereccval σ.1 *
        1 ^ ereccdrise' σ.1 * 1 ^ nrcpeak σ.1 * 1 ^ nrcdfall σ.1 * 1 ^ nrcval σ.1 *
        1 ^ nrcdrise' σ.1 * 0 ^ evennrfix σ.1 * 0 ^ oddnrfix σ.1 * 0 ^ evenrar σ.1 *
        0 ^ oddrar σ.1 * lam ^ cycCount σ.1)
      (fun σ hnd ↦ ?_) fun σ hd ↦ by
        rw [isDerangementPerm_def] at hd
        have hf0 : fixCount σ.1 = 0 := by
          rw [fixCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro i hi; rw [mem_fixSet] at hi; exact hd i hi
        have h1 := fixCount_eq_evenfix_add_oddfix σ.1
        have h2 := evenfix_eq_add σ.1
        have h3 := oddfix_eq_add σ.1
        have he1 : evennrfix σ.1 = 0 := by omega
        have he2 : oddnrfix σ.1 = 0 := by omega
        have he3 : evenrar σ.1 = 0 := by omega
        have he4 : oddrar σ.1 = 0 := by omega
        simp [he1, he2, he3, he4]
    rw [isDerangementPerm_def] at hnd; push Not at hnd; obtain ⟨i, hi⟩ := hnd
    have hpos : 0 < evennrfix σ.1 + evenrar σ.1 + oddnrfix σ.1 + oddrar σ.1 := by
      have h1 : 0 < fixCount σ.1 := by
        rw [fixCount_def]; exact Finset.card_pos.mpr ⟨i, (mem_fixSet σ.1 i).mpr hi⟩
      have h2 := fixCount_eq_evenfix_add_oddfix σ.1
      have h3 := evenfix_eq_add σ.1
      have h4 := oddfix_eq_add σ.1
      omega
    rcases Nat.eq_zero_or_pos (evennrfix σ.1) with h1 | h1
    · rcases Nat.eq_zero_or_pos (oddnrfix σ.1) with h2 | h2
      · rcases Nat.eq_zero_or_pos (evenrar σ.1) with h3 | h3
        · have h4 : 0 < oddrar σ.1 := by omega
          simp [zero_pow (Nat.ne_of_gt h4)]
        · simp [zero_pow (Nat.ne_of_gt h3)]
      · simp [zero_pow (Nat.ne_of_gt h2)]
    · simp [zero_pow (Nat.ne_of_gt h1)]
  have hs0 : tFraction (secondAlpha (1 : R) 1 1 1 1 1 1 0 0 lam) (secondDelta 0 0 lam) =
      sFraction (secondAlpha (1 : R) 1 1 1 1 1 1 0 0 lam) := by
    rw [sFraction_def]
    exact tFraction_congr (fun _ ↦ rfl) fun m ↦ by rcases m with _ | m <;> simp [secondDelta_def]
  rw [heq, secondPoly_tFraction, hs0]
  exact sFraction_parity_eq _ _
    (fun k ↦ by
      rw [secondAlpha_two_mul_add_one]; dsimp only
      rw [ite_two_mul_add_one k, show (2 * k + 1 - 1) / 2 = k by omega]; push_cast; ring)
    fun k ↦ by
      rw [secondAlpha_two_mul_add_two]; dsimp only
      rw [ite_two_mul_add_two k, show (2 * k + 2 - 1) / 2 = k by omega]; push_cast; ring

/-- S-fraction coefficient sequence for Corollary 4.3 (, L4502--4506). -/
def secondStarAlpha {R : Type*} [CommRing R] (x u wₑ lam : R) (m : ℕ) : R :=
  if m = 0 then 0
  else
    let k := (m - 1) / 2
    if Odd m then
      (lam + (k : R)) * (x + (k : R) * u + lam * wₑ)
    else
      (lam + ((k + 1 : ℕ) : R)) * (x + (k : R) * u)

theorem secondStarAlpha_def {R : Type*} [CommRing R] (x u wₑ lam : R) (m : ℕ) :
    secondStarAlpha x u wₑ lam m =
      if m = 0 then 0
      else
        let k := (m - 1) / 2
        if Odd m then
          (lam + (k : R)) * (x + (k : R) * u + lam * wₑ)
        else
          (lam + ((k + 1 : ℕ) : R)) * (x + (k : R) * u) := by rfl

@[simp]
theorem secondStarAlpha_two_mul_add_one {R : Type*} [CommRing R] (x u wₑ lam : R) (k : ℕ) :
    secondStarAlpha x u wₑ lam (2 * k + 1) =
      (lam + (k : R)) * (x + (k : R) * u + lam * wₑ) := by
  have ho : Odd (2 * k + 1) := ⟨k, rfl⟩
  rw [secondStarAlpha_def]; dsimp only
  rw [ite_eq_right (Nat.succ_ne_zero _), ite_eq_left ho,
    show (2 * k + 1 - 1) / 2 = k by omega]

@[simp]
theorem secondStarAlpha_two_mul_add_two {R : Type*} [CommRing R] (x u wₑ lam : R) (k : ℕ) :
    secondStarAlpha x u wₑ lam (2 * k + 2) =
      (lam + ((k + 1 : ℕ) : R)) * (x + (k : R) * u) := by
  rw [secondStarAlpha_def]
  have hno : ¬ Odd (2 * k + 2) := by rw [Nat.not_odd_iff_even]; exact ⟨k + 1, by omega⟩
  dsimp only
  rw [ite_eq_right (Nat.succ_ne_zero _), ite_eq_right hno,
    show (2 * k + 2 - 1) / 2 = k by omega]

/-- **Corollary 4.3** (, §4.1.2, L4482--4507): *S-fraction for
specialized D-permutations, counting number of cycles*. -/
theorem secondStarPoly_sFraction {R : Type*} [CommRing R] (x u wₑ lam : R) :
    (PowerSeries.mk fun n ↦ secondStarPoly x u wₑ lam n) =
      sFraction (secondStarAlpha x u wₑ lam) := by
  have heq : (fun n ↦ secondStarPoly x u wₑ lam n) =
      fun n ↦ secondStarPqPoly x u wₑ 1 1 lam n :=
    funext (secondStarPoly_eq_secondStarPqPoly x u wₑ lam)
  rw [heq, secondStarPqPoly_sFraction]
  refine sFraction_congr fun m ↦ ?_
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k + 1 = 2 * k + 1 by omega, secondStarPqAlpha_two_mul_add_one,
      secondStarAlpha_two_mul_add_one]
    simp
  · rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, secondStarPqAlpha_two_mul_add_two,
      secondStarAlpha_two_mul_add_two]
    simp

/-- **Corollary 4.3 Remark 1** (`\cite[Corollary~13]{Randrianarivony_96b}`, §4.1.2, L4516--4522):
S-fraction for D-e-semiderangements `DPermE n` counted by number of cycles. -/
theorem dpermE_cyc_sFraction {R : Type*} [CommRing R] (lam : R) :
    (PowerSeries.mk fun n ↦ ∑ σ : DPermE n, lam ^ cycCount σ.1.1) =
      sFraction (fun m ↦ if m = 0 then 0 else
        let k := (m - 1) / 2
        if Odd m then ((k + 1 : ℕ) : R) * (lam + (k : R))
        else ((k + 1 : ℕ) : R) * (lam + ((k + 1 : ℕ) : R))) := by
  have heq : (PowerSeries.mk fun n ↦ ∑ σ : DPermE n, lam ^ cycCount σ.1.1) =
      PowerSeries.mk fun n ↦ secondStarPoly (1 : R) 1 0 lam n := by
    ext n; rw [coeff_mk, coeff_mk, secondStarPoly_def]
    refine sum_dperm_subtype_zero n (fun σ ↦ IsESemiderangement σ.1)
      (fun σ ↦ lam ^ cycCount σ.1)
      (fun σ ↦ 1 ^ earecCount σ.1 * 1 ^ (nrcpeak σ.1 + nrcdfall σ.1) *
        0 ^ evenfix σ.1 * lam ^ cycCount σ.1)
      (fun σ hne ↦ ?_) fun σ he ↦ by
        rw [isESemiderangement_def] at he
        have hev : evenfix σ.1 = 0 := by
          rw [evenfix_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro i hi; rw [mem_evenFixSet] at hi; exact he i hi.2 hi.1
        simp [hev]
    rw [isESemiderangement_def] at hne; push Not at hne; obtain ⟨i, he, hi⟩ := hne
    have hpos : 0 < evenfix σ.1 := by
      rw [evenfix_def]; exact Finset.card_pos.mpr ⟨i, (mem_evenFixSet σ.1 i).mpr ⟨hi, he⟩⟩
    simp [zero_pow (by omega : evenfix σ.1 ≠ 0)]
  rw [heq, secondStarPoly_sFraction]
  exact sFraction_parity_eq _ _
    (fun k ↦ by
      rw [secondStarAlpha_two_mul_add_one]; dsimp only
      rw [ite_two_mul_add_one k, show (2 * k + 1 - 1) / 2 = k by omega]; push_cast; ring)
    fun k ↦ by
      rw [secondStarAlpha_two_mul_add_two]; dsimp only
      rw [ite_two_mul_add_two k, show (2 * k + 2 - 1) / 2 = k by omega]; push_cast; ring

/-- Reversal symmetry version of **Corollary 4.3 Remark 1**: S-fraction for D-o-semiderangements
`DPermO n` counted by number of cycles. -/
theorem dpermO_cyc_sFraction {R : Type*} [CommRing R] (lam : R) :
    (PowerSeries.mk fun n ↦ ∑ σ : DPermO n, lam ^ cycCount σ.1.1) =
      sFraction (fun m ↦ if m = 0 then 0 else
        let k := (m - 1) / 2
        if Odd m then ((k + 1 : ℕ) : R) * (lam + (k : R))
        else ((k + 1 : ℕ) : R) * (lam + ((k + 1 : ℕ) : R))) := by
  rw [← dpermE_cyc_sFraction lam]
  ext n; rw [coeff_mk, coeff_mk]
  let e : DPermE n ≃ DPermO n :=
    { toFun := fun σ ↦ ⟨dpermRev n σ.1, (isOSemiderangement_def _).mpr fun i ho hfix ↦ by
        rw [dpermRev_apply_val, Fin.rev_eq_iff] at hfix
        exact (isESemiderangement_def _).mp σ.2 i.rev ((isEvenPos_rev i).mpr ho) hfix⟩
      invFun := fun τ ↦ ⟨dpermRev n τ.1, (isESemiderangement_def _).mpr fun i he hfix ↦ by
        rw [dpermRev_apply_val, Fin.rev_eq_iff] at hfix
        exact (isOSemiderangement_def _).mp τ.2 i.rev ((isOddPos_rev i).mpr he) hfix⟩
      left_inv := fun σ ↦ Subtype.ext <| by
        have h := (dpermRev n).symm_apply_apply σ.1; rwa [dpermRev_symm] at h
      right_inv := fun τ ↦ Subtype.ext <| by
        have h := (dpermRev n).symm_apply_apply τ.1; rwa [dpermRev_symm] at h }
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  change lam ^ cycCount (dpermRev n σ.1).1 = lam ^ cycCount σ.1.1
  rw [cycCount_dpermRev]

/-- **Corollary 4.3 Remark 2** (§4.1.2, L4524--4535): S-fraction for `DPerm n` counted by number
of cycles (`x = u = wₑ = 1` in `secondStarAlpha`), with sharp odd-index coefficient
`α_{2k-1} = (λ + k - 1)(λ + k)` and even-index coefficient `α_{2k} = k (λ + k)`. -/
theorem dperm_cyc_sFraction {R : Type*} [CommRing R] (lam : R) :
    (PowerSeries.mk fun n ↦ ∑ σ : DPerm n, lam ^ cycCount σ.1) =
      sFraction (fun m ↦ if m = 0 then 0 else
        let k := (m - 1) / 2
        if Odd m then (lam + (k : R)) * (lam + ((k + 1 : ℕ) : R))
        else ((k + 1 : ℕ) : R) * (lam + ((k + 1 : ℕ) : R))) := by
  have heq : (PowerSeries.mk fun n ↦ ∑ σ : DPerm n, lam ^ cycCount σ.1) =
      PowerSeries.mk fun n ↦ secondStarPoly (1 : R) 1 1 lam n := by
    ext n; simp [secondStarPoly_def]
  rw [heq, secondStarPoly_sFraction]
  exact sFraction_parity_eq _ _
    (fun k ↦ by
      rw [secondStarAlpha_two_mul_add_one]; dsimp only
      rw [ite_two_mul_add_one k, show (2 * k + 1 - 1) / 2 = k by omega]; push_cast; ring)
    fun k ↦ by
      rw [secondStarAlpha_two_mul_add_two]; dsimp only
      rw [ite_two_mul_add_two k, show (2 * k + 2 - 1) / 2 = k by omega]; push_cast; ring

/-- Counterexample to the printed Remark 2 formula `α_{2k-1} = α_{2k} = k (λ + k)` in §4.1.2
(`genocchi_v2c.tex:4527`): at `n = 1` over `ℤ` with `λ = 2`, `∑ σ : DPerm 1, 2 ^ cycCount σ.1 = 6`,
whereas the printed formula has `α₁ = 1 * (2 + 1) = 3`. -/
theorem remark_4_3_2_printed_alpha_counterexample :
    let printedAlpha : ℕ → ℤ := fun m ↦
      if m = 0 then 0 else (((m - 1) / 2 + 1 : ℕ) : ℤ) * (2 + (((m - 1) / 2 + 1 : ℕ) : ℤ))
    (∑ σ : DPerm 1, (2 : ℤ) ^ cycCount σ.1) = 6 ∧
      coeff 1 (sFraction printedAlpha) = 3 ∧
      (PowerSeries.mk fun n ↦ ∑ σ : DPerm n, (2 : ℤ) ^ cycCount σ.1) ≠
        sFraction printedAlpha := by
  intro printedAlpha
  have h1 : (∑ σ : DPerm 1, (2 : ℤ) ^ cycCount σ.1) = 6 := by
    have hc := congrArg (coeff 1) (dperm_cyc_sFraction (2 : ℤ))
    rw [coeff_mk, sFraction_def, coeff_one_tFraction, Pi.zero_apply, zero_add] at hc
    simpa using hc
  have h2 : coeff 1 (sFraction printedAlpha) = 3 := by
    rw [sFraction_def, coeff_one_tFraction, Pi.zero_apply, zero_add]
    simp [printedAlpha]
  exact ⟨h1, h2, fun heq ↦ by
    have hc := congrArg (coeff 1) heq; rw [coeff_mk, h1, h2] at hc; omega⟩

/-- S-fraction coefficient sequence for Corollary 4.6 (,
L4909--4914). -/
def dcycleAlpha {R : Type*} [CommRing R]
    (x₁ x₂ y₁ yhat₂ u₁ u₂ vhat₂ : R) (m : ℕ) : R :=
  if m = 0 then 0
  else
    let k := (m - 1) / 2
    if Odd m then
      (x₂ + (k : R) * u₂) * (yhat₂ + (k : R) * vhat₂)
    else
      (x₁ + ((k + 1 : ℕ) : R) * u₁) * (((k + 1 : ℕ) : R) * y₁)

theorem dcycleAlpha_def {R : Type*} [CommRing R]
    (x₁ x₂ y₁ yhat₂ u₁ u₂ vhat₂ : R) (m : ℕ) :
    dcycleAlpha x₁ x₂ y₁ yhat₂ u₁ u₂ vhat₂ m =
      if m = 0 then 0
      else
        let k := (m - 1) / 2
        if Odd m then
          (x₂ + (k : R) * u₂) * (yhat₂ + (k : R) * vhat₂)
        else
          (x₁ + ((k + 1 : ℕ) : R) * u₁) * (((k + 1 : ℕ) : R) * y₁) := by rfl

@[simp]
theorem dcycleAlpha_two_mul_add_one {R : Type*} [CommRing R]
    (x₁ x₂ y₁ yhat₂ u₁ u₂ vhat₂ : R) (k : ℕ) :
    dcycleAlpha x₁ x₂ y₁ yhat₂ u₁ u₂ vhat₂ (2 * k + 1) =
      (x₂ + (k : R) * u₂) * (yhat₂ + (k : R) * vhat₂) := by
  have ho : Odd (2 * k + 1) := ⟨k, rfl⟩
  rw [dcycleAlpha_def]; dsimp only
  rw [ite_eq_right (Nat.succ_ne_zero _), ite_eq_left ho,
    show (2 * k + 1 - 1) / 2 = k by omega]

@[simp]
theorem dcycleAlpha_two_mul_add_two {R : Type*} [CommRing R]
    (x₁ x₂ y₁ yhat₂ u₁ u₂ vhat₂ : R) (k : ℕ) :
    dcycleAlpha x₁ x₂ y₁ yhat₂ u₁ u₂ vhat₂ (2 * k + 2) =
      (x₁ + ((k + 1 : ℕ) : R) * u₁) * (((k + 1 : ℕ) : R) * y₁) := by
  rw [dcycleAlpha_def]
  have hno : ¬ Odd (2 * k + 2) := by rw [Nat.not_odd_iff_even]; exact ⟨k + 1, by omega⟩
  dsimp only
  rw [ite_eq_right (Nat.succ_ne_zero _), ite_eq_right hno,
    show (2 * k + 2 - 1) / 2 = k by omega]

/-- **Corollary 4.6** (, §4.1.4, L4895--4915): *S-fraction for
D-cycles*. -/
theorem dcyclePoly_sFraction {R : Type*} [CommRing R] (x₁ x₂ y₁ yhat₂ u₁ u₂ vhat₂ : R) :
    (PowerSeries.mk fun n ↦ dcyclePoly x₁ x₂ y₁ yhat₂ u₁ u₂ y₁ vhat₂ (n + 1)) =
      PowerSeries.C (x₁ * y₁) * sFraction (dcycleAlpha x₁ x₂ y₁ yhat₂ u₁ u₂ vhat₂) := by
  have heq : (fun n ↦ dcyclePoly x₁ x₂ y₁ yhat₂ u₁ u₂ y₁ vhat₂ (n + 1)) =
      fun n ↦ dcyclePqPoly x₁ x₂ y₁ yhat₂ u₁ u₂ y₁ vhat₂ 1 1 1 1 1 1 1 1 (n + 1) :=
    funext fun n ↦ dcyclePoly_eq_dcyclePqPoly x₁ x₂ y₁ yhat₂ u₁ u₂ y₁ vhat₂ (n + 1)
  rw [heq, dcyclePqPoly_sFraction]
  congr 1
  refine sFraction_congr fun m ↦ ?_
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k + 1 = 2 * k + 1 by omega, dcyclePqAlpha_two_mul_add_one,
      dcycleAlpha_two_mul_add_one]
    simp
  · rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, dcyclePqAlpha_two_mul_add_two,
      dcycleAlpha_two_mul_add_two]
    simp

/-! ### The six Genocchi and median Genocchi cardinality corollaries -/

private theorem nat_card_eq_of_powerSeries {a b : ℕ → ℕ}
    (ha : (PowerSeries.mk fun n ↦ (a n : ℤ)) = PowerSeries.mk fun n ↦ (b n : ℤ)) (n : ℕ) :
    a n = b n :=
  Int.ofNat_inj.mp (by simpa [coeff_mk] using congrArg (coeff n) ha)

/-- `|DPerm n| = h_{n+1}` (`medianGenocchi (n + 1)`). -/
theorem card_dperm_eq_medianGenocchi_succ (n : ℕ) :
    Fintype.card (DPerm n) = medianGenocchi (n + 1) := by
  have hs := dperm_cyc_sFraction (1 : ℤ)
  simp only [one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hs
  have hsc : sFraction (fun m ↦ if m = 0 then (0 : ℤ) else
      let k := (m - 1) / 2
      if Odd m then (1 + (k : ℤ)) * (1 + ((k + 1 : ℕ) : ℤ))
      else ((k + 1 : ℕ) : ℤ) * (1 + ((k + 1 : ℕ) : ℤ))) =
      sFraction (fun k ↦ if k = 0 then (0 : ℤ) else
        (((k - 1) / 2 + 1 : ℕ) : ℤ) * (((k - 1) / 2 + 2 : ℕ) : ℤ)) :=
    sFraction_parity_eq _ _
      (fun k ↦ by
        dsimp only; rw [ite_two_mul_add_one k, ite_eq_right (Nat.succ_ne_zero _),
          show (2 * k + 1 - 1) / 2 = k by omega]; push_cast; ring)
      (fun k ↦ by
        dsimp only; rw [ite_two_mul_add_two k, ite_eq_right (Nat.succ_ne_zero _),
          show (2 * k + 2 - 1) / 2 = k by omega]; push_cast; ring)
  exact nat_card_eq_of_powerSeries (hs.trans (hsc.trans medianGenocchi_shift_sFraction.symm)) n

/-- `|DPermPure n| = h^\flat_{n+1}` (`medianGenocchiFlat n`). -/
theorem card_dpermPure_eq_medianGenocchiFlat (n : ℕ) :
    Fintype.card (DPermPure n) = medianGenocchiFlat n := by
  have hpoly : (PowerSeries.mk fun m ↦ (Fintype.card (DPermPure m) : ℤ)) =
      PowerSeries.mk fun m ↦ secondPoly (1 : ℤ) 1 1 1 1 1 1 1 1 1 0 0 1 m := by
    ext m; rw [coeff_mk, coeff_mk, secondPoly_def]
    simp only [one_pow, one_mul, mul_one, Fintype.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    refine sum_dperm_subtype_zero m (fun σ ↦ IsPurePerm σ.1)
      (fun _ ↦ (1 : ℤ)) (fun σ ↦ 0 ^ evenrar σ.1 * 0 ^ oddrar σ.1)
      (fun σ hnp ↦ ?_) fun σ hp ↦ by
        rw [isPurePerm_def] at hp
        have hev : evenrar σ.1 = 0 := by
          rw [evenrar_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro i hi; exact hp i (Finset.mem_filter.mp hi).2.1
        have hod : oddrar σ.1 = 0 := by
          rw [oddrar_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro i hi; exact hp i (Finset.mem_filter.mp hi).2.1
        simp [hev, hod]
    rw [isPurePerm_def] at hnp; push Not at hnp; obtain ⟨i, hi⟩ := hnp
    have hpos : 0 < evenrar σ.1 + oddrar σ.1 := by
      rw [evenrar_def, oddrar_def]
      rcases isOddPos_or_isEvenPos i with ho | he
      · have : 0 < (Finset.univ.filter fun j ↦ IsRecordAntirecord σ.1 j ∧ IsOddPos j).card :=
          Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, ho⟩⟩
        omega
      · have : 0 < (Finset.univ.filter fun j ↦ IsRecordAntirecord σ.1 j ∧ IsEvenPos j).card :=
          Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, he⟩⟩
        omega
    rw [dperm_evenrar_eq_oddrar σ] at hpos ⊢
    simp [zero_pow (by omega : oddrar σ.1 ≠ 0)]
  have hs : (PowerSeries.mk fun m ↦ secondPoly (1 : ℤ) 1 1 1 1 1 1 1 1 1 0 0 1 m) =
      sFraction medianGenocchiFlatAlpha := by
    rw [secondPoly_tFraction, sFraction_def]
    refine tFraction_congr (fun m ↦ ?_) fun m ↦ ?_
    · rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [show k + k + 1 = 2 * k + 1 by omega, secondAlpha_two_mul_add_one,
          medianGenocchiFlatAlpha_two_mul_add_one]
        push_cast; ring
      · rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, secondAlpha_two_mul_add_two,
          medianGenocchiFlatAlpha_two_mul_add_two]
        push_cast; ring
    · rcases m with _ | m <;> simp [secondDelta_def]
  exact nat_card_eq_of_powerSeries (hpoly.trans (hs.trans medianGenocchiFlat_sFraction.symm)) n

/-- `|DPermE n| = g_n` (`unsignedGenocchi n`). -/
theorem card_dpermE_eq_unsignedGenocchi (n : ℕ) :
    Fintype.card (DPermE n) = unsignedGenocchi n := by
  have hs := dpermE_cyc_sFraction (1 : ℤ)
  simp only [one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hs
  have hsc : sFraction (fun m ↦ if m = 0 then (0 : ℤ) else
      let k := (m - 1) / 2
      if Odd m then ((k + 1 : ℕ) : ℤ) * (1 + (k : ℤ))
      else ((k + 1 : ℕ) : ℤ) * (1 + ((k + 1 : ℕ) : ℤ))) =
      sFraction genocchiSFracAlpha :=
    sFraction_parity_eq _ _
      (fun k ↦ by
        dsimp only; rw [ite_two_mul_add_one k, genocchiSFracAlpha_two_mul_add_one,
          show (2 * k + 1 - 1) / 2 = k by omega]; push_cast; ring)
      (fun k ↦ by
        dsimp only; rw [ite_two_mul_add_two k, genocchiSFracAlpha_two_mul_add_two,
          show (2 * k + 2 - 1) / 2 = k by omega]; push_cast; ring)
  exact nat_card_eq_of_powerSeries (hs.trans (hsc.trans unsignedGenocchi_sFraction.symm)) n

/-- `|DPermO n| = g_n` (`unsignedGenocchi n`). -/
theorem card_dpermO_eq_unsignedGenocchi (n : ℕ) :
    Fintype.card (DPermO n) = unsignedGenocchi n := by
  rw [← Fintype.card_congr (dpermERevEquivO n)]; exact card_dpermE_eq_unsignedGenocchi n

/-- `|DPermEO n| = h_n` (`medianGenocchi n`). -/
theorem card_dpermEO_eq_medianGenocchi (n : ℕ) :
    Fintype.card (DPermEO n) = medianGenocchi n := by
  have hs := dpermEO_cyc_sFraction (1 : ℤ)
  simp only [one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hs
  have hsc : sFraction (fun m ↦ if m = 0 then (0 : ℤ) else
      let k := (m - 1) / 2
      if Odd m then ((k + 1 : ℕ) : ℤ) * (1 + (k : ℤ)) else ((k + 1 : ℕ) : ℤ) ^ 2) =
      sFraction medianGenocchiSFracAlpha :=
    sFraction_parity_eq _ _
      (fun k ↦ by
        dsimp only; rw [ite_two_mul_add_one k, medianGenocchiSFracAlpha_two_mul_add_one,
          show (2 * k + 1 - 1) / 2 = k by omega]; push_cast; ring)
      (fun k ↦ by
        dsimp only; rw [ite_two_mul_add_two k, medianGenocchiSFracAlpha_two_mul_add_two,
          show (2 * k + 2 - 1) / 2 = k by omega])
  exact nat_card_eq_of_powerSeries (hs.trans (hsc.trans medianGenocchi_sFraction.symm)) n

/-- `|DCycle (n + 1)| = g_n` (`unsignedGenocchi n`, §4.1.4 L4917--4926). -/
theorem card_dcycle_succ_eq_unsignedGenocchi (n : ℕ) :
    Fintype.card (DCycle (n + 1)) = unsignedGenocchi n := by
  have hs := dcyclePoly_sFraction (1 : ℤ) 1 1 1 1 1 1
  have hpoly : (PowerSeries.mk fun m ↦ (Fintype.card (DCycle (m + 1)) : ℤ)) =
      PowerSeries.mk fun m ↦ dcyclePoly (1 : ℤ) 1 1 1 1 1 1 1 (m + 1) := by
    ext m; simp [dcyclePoly_def]
  have hsc : sFraction (dcycleAlpha (1 : ℤ) 1 1 1 1 1 1) = sFraction genocchiSFracAlpha :=
    sFraction_congr fun m ↦ by
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [show k + k + 1 = 2 * k + 1 by omega, dcycleAlpha_two_mul_add_one,
          genocchiSFracAlpha_two_mul_add_one]
        push_cast; ring
      · rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, dcycleAlpha_two_mul_add_two,
          genocchiSFracAlpha_two_mul_add_two]
        push_cast; ring
  have htot : (PowerSeries.mk fun m ↦ (Fintype.card (DCycle (m + 1)) : ℤ)) =
      PowerSeries.mk fun m ↦ (unsignedGenocchi m : ℤ) := by
    rw [hpoly, hs, mul_one, map_one, one_mul, hsc, ← unsignedGenocchi_sFraction]
  exact nat_card_eq_of_powerSeries htot n

end

end Papers.arxiv_2212_07232
