module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Rastegar, "Assorted inequalities for
   pattern occurrences", arXiv:2210.12844, https://arxiv.org/abs/2210.12844v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12844.Defs
public import PaperLib.Probability.StatisticalMechanics.LatticeCorrelation
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Data.Nat.Choose.Sum

/-!
# FKG Correlation Bounds for Pattern Avoidance and Occurrence

Finite-family Fortuin–Kasteleyn–Ginibre (FKG) correlation inequalities on finite distributive
lattices and their applications to permutation pattern avoidance and occurrence probabilities,
formalizing the correlation bounds of Reza Rastegar, *Assorted inequalities for pattern
occurrences* (`arXiv:2210.12844`).

## Main declarations

- `sum_toReal_pmf`, `fkg_sum_antitone`, `fkg_prod_sum_le_of_monotone`,
  `fkg_prod_sum_le_of_antitone`, `fkg_pmf_prod_sum_le_of_monotone`,
  `fkg_pmf_prod_sum_le_of_antitone`: binary antitone and finite-family product FKG inequalities.
- `bernoulliSubsetWeight`, `sum_bernoulliSubsetWeight`,
  `isLogSupermodular_bernoulliSubsetWeight`, `bernoulliSubsetPMF`,
  `isLogSupermodular_bernoulliSubsetPMF`: Bernoulli subset measure on `Finset (Fin n)`.
- `avoidingSubsetsMass`, `avoidingSubsetsPMFMass`, `subseqAvoidsIndicator`,
  `prod_avoidingSubsetsPMFMass_pow_le`, `prod_avoidingSubsetsMass_pow_le`,
  `prod_avoidingSubsetsMeasure_pow_le`, `prod_injTuple_avoidingSubsetsPMFMass_pow_le`,
  `prod_tuple_avoidingSubsetsPMFMass_pow_le`: fixed-location avoidance correlation bounds.
- `prod_chain_avoiding_pow_le_strong`, `prod_chain_avoiding_pow_le`,
  `prod_chain_avoiding_pow_le_of_pmf`, `strictMono_card_eq`, `strictMono_zero_eq_empty`,
  `strictMono_last_eq_univ`, `isSubsetChain_of_strictMono`,
  `prod_strictMonoChain_avoiding_pow_le`: chain-threshold avoidance correlation bounds.
- `prod_containedPatterns_avoidingSubsetsPMFMass_le`,
  `prod_containedPatterns_avoidingSubsetsMass_le`,
  `prod_containedPatterns_avoidingSubsetsMeasure_le`: correlation bounds across `C_d(π)`.
- `exists_nontrivial_bernoulli_witness_thm12a_and_lemma31`,
  `exists_nontrivial_chain_witness_thm12b`: concrete intended-domain non-vacuity witnesses.

## Source correspondence

Corresponds to `assorted_inequalities.tex` (`arXiv:2210.12844`):
- Section 1, lines 216–234 and 243–244: Bernoulli subset measure, avoiding-subset probability, and
  correlation bounds for fixed occurrence-location families and subset chains.
- Section 3, lines 328–332 (`\eqref{fkg_ineq}`): finite-family FKG inequalities.
- Section 3, lines 334–369 (`\eqref{g_pi_1}`, `\eqref{eq1}`, `\eqref{eq1_thm1}`,
  `\eqref{eq2_thm1}`): avoiding-location correlation bounds.
- Section 3, lines 373–411 (`\eqref{g_pi_2}`, `\eqref{rhs_in1}`, `\eqref{lhs_in1}`): chain
  avoidance bounds (`prod_chain_avoiding_pow_le_strong` keeps `x_i` before weakening to `x_l`).
- Section 3, lines 414–434 (`\eqref{thm2-ineq1}`–`\eqref{thm2-ineq3}`): `C_d(π)` correlation bound.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_12844

open Finset

section FiniteFamilyFKG

/-- On any `Fintype`, the real-valued masses of a `PMF` sum to `1`. -/
theorem sum_toReal_pmf {L : Type*} [Fintype L] (μ : PMF L) : ∑ x : L, (μ x).toReal = 1 := by
  have hsum : ∑ x : L, μ x = 1 := by simpa [tsum_fintype] using μ.tsum_coe
  have hne : ∀ x ∈ (Finset.univ : Finset L), μ x ≠ ⊤ := fun x _ ↦ μ.apply_ne_top x
  rw [← ENNReal.toReal_sum hne, hsum, ENNReal.toReal_one]

/-- Binary FKG correlation inequality for antitone functions on a finite distributive lattice. -/
theorem fkg_sum_antitone {L : Type*} [Fintype L] [DistribLattice L] {μ : L → ℝ}
    (hμ : ProbabilityTheory.IsLogSupermodular μ) {f g : L → ℝ}
    (hf : Antitone f) (hg : Antitone g) :
    (∑ x, μ x * f x) * (∑ y, μ y * g y) ≤ (∑ z, μ z) * (∑ x, μ x * (f x * g x)) := by
  have h := ProbabilityTheory.fkg_sum_monotone hμ
    (fun _ _ hxy ↦ neg_le_neg (hf hxy)) (fun _ _ hxy ↦ neg_le_neg (hg hxy))
  have hneg : ∀ u : L → ℝ, (∑ x, μ x * (-u x)) = -∑ x, μ x * u x := fun u ↦ by
    simp_rw [mul_neg, Finset.sum_neg_distrib]
  have hmul : (∑ x, μ x * (-f x * -g x)) = ∑ x, μ x * (f x * g x) :=
    Finset.sum_congr rfl fun x _ ↦ by ring
  rwa [hneg f, hneg g, neg_mul_neg, hmul] at h

private lemma fkg_prod_sum_le_of_pred {ι L : Type*} [Fintype L]
    {μ : L → ℝ} (hμ₀ : ∀ x, 0 ≤ μ x) (hsum : ∑ x : L, μ x = 1)
    (P : (L → ℝ) → Prop) (hP_one : P (fun _ ↦ 1))
    (hP_mul : ∀ {f₁ f₂ : L → ℝ}, P f₁ → P f₂ →
      (∀ x, 0 ≤ f₁ x) → (∀ x, 0 ≤ f₂ x) → P (fun x ↦ f₁ x * f₂ x))
    (hP_fkg : ∀ {f₁ f₂ : L → ℝ}, P f₁ → P f₂ →
      (∑ x, μ x * f₁ x) * (∑ y, μ y * f₂ y) ≤ (∑ z, μ z) * (∑ x, μ x * (f₁ x * f₂ x)))
    (s : Finset ι) (g : ι → L → ℝ)
    (hgP : ∀ i ∈ s, P (g i)) (hg_nonneg : ∀ i ∈ s, ∀ x, 0 ≤ g i x) :
    ∏ i ∈ s, (∑ x : L, μ x * g i x) ≤ ∑ x : L, μ x * ∏ i ∈ s, g i x := by
  classical
  have hP_prod_aux : ∀ t : Finset ι, (∀ i ∈ t, P (g i)) → (∀ i ∈ t, ∀ x, 0 ≤ g i x) →
      P (fun x ↦ ∏ i ∈ t, g i x) ∧ ∀ x, 0 ≤ ∏ i ∈ t, g i x := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => intro _ _; exact ⟨hP_one, fun _ ↦ zero_le_one⟩
    | @insert b t hb ih_t =>
      intro hPt hnt
      have hbt := ih_t (fun i hi ↦ hPt i (Finset.mem_insert_of_mem hi))
        (fun i hi x ↦ hnt i (Finset.mem_insert_of_mem hi) x)
      have hb_nn := fun x ↦ hnt b (Finset.mem_insert_self _ _) x
      exact ⟨by simpa only [Finset.prod_insert hb] using
          hP_mul (hPt b (Finset.mem_insert_self _ _)) hbt.1 hb_nn hbt.2,
        fun x ↦ by simpa only [Finset.prod_insert hb] using mul_nonneg (hb_nn x) (hbt.2 x)⟩
  induction s using Finset.induction_on with
  | empty => simp [hsum]
  | @insert a s ha ih =>
    have hgPs : ∀ i ∈ s, P (g i) := fun i hi ↦ hgP i (Finset.mem_insert_of_mem hi)
    have hg_nns : ∀ i ∈ s, ∀ x, 0 ≤ g i x :=
      fun i hi x ↦ hg_nonneg i (Finset.mem_insert_of_mem hi) x
    have ha_nn : 0 ≤ ∑ x : L, μ x * g a x := Finset.sum_nonneg fun x _ ↦
      mul_nonneg (hμ₀ x) (hg_nonneg a (Finset.mem_insert_self _ _) x)
    have hfkg := hP_fkg (hgP a (Finset.mem_insert_self _ _)) (hP_prod_aux s hgPs hg_nns).1
    rw [hsum, one_mul] at hfkg
    rw [Finset.prod_insert ha]
    exact (mul_le_mul_of_nonneg_left (ih hgPs hg_nns) ha_nn).trans
      (hfkg.trans_eq (Finset.sum_congr rfl fun x _ ↦ by rw [Finset.prod_insert ha]))

/-- Finite-family FKG inequality for nonnegative monotone observables and a normalized
log-supermodular weight on a finite distributive lattice. -/
theorem fkg_prod_sum_le_of_monotone {ι L : Type*} [Fintype L] [DistribLattice L]
    {μ : L → ℝ} (hμ : ProbabilityTheory.IsLogSupermodular μ) (hsum : ∑ x : L, μ x = 1)
    (s : Finset ι) (g : ι → L → ℝ)
    (hg_mono : ∀ i ∈ s, Monotone (g i)) (hg_nonneg : ∀ i ∈ s, ∀ x, 0 ≤ g i x) :
    ∏ i ∈ s, (∑ x : L, μ x * g i x) ≤ ∑ x : L, μ x * ∏ i ∈ s, g i x :=
  fkg_prod_sum_le_of_pred (ProbabilityTheory.isLogSupermodular_iff.mp hμ).1 hsum Monotone
    monotone_const (fun hf₁ hf₂ hf₁_nn hf₂_nn ↦ hf₁.mul hf₂ hf₁_nn hf₂_nn)
    (fun hf₁ hf₂ ↦ ProbabilityTheory.fkg_sum_monotone hμ hf₁ hf₂) s g hg_mono hg_nonneg

/-- Finite-family FKG inequality for nonnegative antitone observables and a normalized
log-supermodular weight on a finite distributive lattice. -/
theorem fkg_prod_sum_le_of_antitone {ι L : Type*} [Fintype L] [DistribLattice L]
    {μ : L → ℝ} (hμ : ProbabilityTheory.IsLogSupermodular μ) (hsum : ∑ x : L, μ x = 1)
    (s : Finset ι) (g : ι → L → ℝ)
    (hg_anti : ∀ i ∈ s, Antitone (g i)) (hg_nonneg : ∀ i ∈ s, ∀ x, 0 ≤ g i x) :
    ∏ i ∈ s, (∑ x : L, μ x * g i x) ≤ ∑ x : L, μ x * ∏ i ∈ s, g i x :=
  fkg_prod_sum_le_of_pred (ProbabilityTheory.isLogSupermodular_iff.mp hμ).1 hsum Antitone
    antitone_const (fun hf₁ hf₂ hf₁_nn hf₂_nn _ _ hxy ↦
      mul_le_mul (hf₁ hxy) (hf₂ hxy) (hf₂_nn _) (hf₁_nn _))
    (fun hf₁ hf₂ ↦ fkg_sum_antitone hμ hf₁ hf₂) s g hg_anti hg_nonneg

/-- Finite-family FKG inequality for nonnegative monotone observables and a `PMF`. -/
theorem fkg_pmf_prod_sum_le_of_monotone {ι L : Type*} [Fintype L] [DistribLattice L]
    (μ : PMF L) (hμ : ProbabilityTheory.IsLogSupermodular (fun x ↦ (μ x).toReal))
    (s : Finset ι) (g : ι → L → ℝ)
    (hg_mono : ∀ i ∈ s, Monotone (g i)) (hg_nonneg : ∀ i ∈ s, ∀ x, 0 ≤ g i x) :
    ∏ i ∈ s, (∑ x : L, (μ x).toReal * g i x) ≤ ∑ x : L, (μ x).toReal * ∏ i ∈ s, g i x :=
  fkg_prod_sum_le_of_monotone hμ (sum_toReal_pmf μ) s g hg_mono hg_nonneg

/-- Finite-family FKG inequality for nonnegative antitone observables and a `PMF`. -/
theorem fkg_pmf_prod_sum_le_of_antitone {ι L : Type*} [Fintype L] [DistribLattice L]
    (μ : PMF L) (hμ : ProbabilityTheory.IsLogSupermodular (fun x ↦ (μ x).toReal))
    (s : Finset ι) (g : ι → L → ℝ)
    (hg_anti : ∀ i ∈ s, Antitone (g i)) (hg_nonneg : ∀ i ∈ s, ∀ x, 0 ≤ g i x) :
    ∏ i ∈ s, (∑ x : L, (μ x).toReal * g i x) ≤ ∑ x : L, (μ x).toReal * ∏ i ∈ s, g i x :=
  fkg_prod_sum_le_of_antitone hμ (sum_toReal_pmf μ) s g hg_anti hg_nonneg

end FiniteFamilyFKG

section BernoulliSubsetMeasure

/-- Product Bernoulli weight `p ^ |A| * (1 - p) ^ (n - |A|)` on subsets `A ⊆ Fin n`. -/
def bernoulliSubsetWeight (n : ℕ) (p : ℝ) (A : Finset (Fin n)) : ℝ :=
  p ^ A.card * (1 - p) ^ (n - A.card)

theorem bernoulliSubsetWeight_def (n : ℕ) (p : ℝ) :
    bernoulliSubsetWeight n p = fun A ↦ p ^ A.card * (1 - p) ^ (n - A.card) := rfl

@[simp, grind =] theorem bernoulliSubsetWeight_apply (n : ℕ) (p : ℝ) (A : Finset (Fin n)) :
    bernoulliSubsetWeight n p A = p ^ A.card * (1 - p) ^ (n - A.card) := rfl

/-- Nonnegativity of `bernoulliSubsetWeight n p` when `0 ≤ p ≤ 1`. -/
theorem bernoulliSubsetWeight_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (A : Finset (Fin n)) : 0 ≤ bernoulliSubsetWeight n p A :=
  mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.mpr hp1) _)

/-- Total mass of `bernoulliSubsetWeight n p` over all subsets of `Fin n` equals `1`. -/
theorem sum_bernoulliSubsetWeight (n : ℕ) (p : ℝ) :
    ∑ A : Finset (Fin n), bernoulliSubsetWeight n p A = 1 := by
  classical
  rw [← Finset.powerset_univ, Finset.powerset_card_biUnion,
    Finset.sum_biUnion fun i _ j _ hij ↦ Finset.disjoint_powersetCard_of_ne hij _ _,
    Finset.card_univ, Fintype.card_fin]
  have hrow : ∀ k ∈ Finset.range (n + 1),
      ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard k, bernoulliSubsetWeight n p A =
        p ^ k * (1 - p) ^ (n - k) * ((n.choose k : ℕ) : ℝ) := fun k _ ↦ by
    rw [Finset.sum_congr rfl fun A hA ↦ by
        rw [bernoulliSubsetWeight_apply, (Finset.mem_powersetCard.mp hA).2],
      Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl hrow, ← add_pow p (1 - p) n]; ring

/-- Exact log-supermodularity equality for `bernoulliSubsetWeight n p`. -/
theorem bernoulliSubsetWeight_mul_eq_union_mul_inter (n : ℕ) (p : ℝ) (A B : Finset (Fin n)) :
    bernoulliSubsetWeight n p A * bernoulliSubsetWeight n p B =
      bernoulliSubsetWeight n p (A ∪ B) * bernoulliSubsetWeight n p (A ∩ B) := by
  have hle : ∀ S : Finset (Fin n), S.card ≤ n :=
    fun S ↦ (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
  have hA := hle A; have hB := hle B; have hAB := hle (A ∪ B); have hAiB := hle (A ∩ B)
  have hcard := Finset.card_union_add_card_inter A B
  have hcompl : (n - A.card) + (n - B.card) = (n - (A ∪ B).card) + (n - (A ∩ B).card) := by omega
  simp only [bernoulliSubsetWeight_apply]
  rw [mul_mul_mul_comm, ← pow_add, ← pow_add, ← hcard, hcompl, pow_add, pow_add]
  ring

/-- For `0 ≤ p ≤ 1`, `bernoulliSubsetWeight n p` is log-supermodular on `Finset (Fin n)`. -/
theorem isLogSupermodular_bernoulliSubsetWeight {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ProbabilityTheory.IsLogSupermodular (bernoulliSubsetWeight n p) := by
  rw [ProbabilityTheory.isLogSupermodular_iff]
  refine ⟨bernoulliSubsetWeight_nonneg hp0 hp1, fun A B ↦ ?_⟩
  change bernoulliSubsetWeight n p A * bernoulliSubsetWeight n p B ≤
    bernoulliSubsetWeight n p (A ∪ B) * bernoulliSubsetWeight n p (A ∩ B)
  exact (bernoulliSubsetWeight_mul_eq_union_mul_inter n p A B).le

/-- Bernoulli subset probability distribution on `Finset (Fin n)` with parameter `p ∈ [0, 1]`. -/
noncomputable def bernoulliSubsetPMF (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    PMF (Finset (Fin n)) :=
  PMF.ofFintype (fun A ↦ ENNReal.ofReal (bernoulliSubsetWeight n p A)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun A _ ↦ bernoulliSubsetWeight_nonneg hp0 hp1 A),
      sum_bernoulliSubsetWeight, ENNReal.ofReal_one])

@[simp, grind =] theorem toReal_bernoulliSubsetPMF_apply (n : ℕ) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A : Finset (Fin n)) :
    (bernoulliSubsetPMF n p hp0 hp1 A).toReal = bernoulliSubsetWeight n p A := by
  rw [bernoulliSubsetPMF, PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (bernoulliSubsetWeight_nonneg hp0 hp1 A)]

/-- For `0 ≤ p ≤ 1`, `bernoulliSubsetPMF n p` is log-supermodular on `Finset (Fin n)`. -/
theorem isLogSupermodular_bernoulliSubsetPMF {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ProbabilityTheory.IsLogSupermodular (fun A ↦ (bernoulliSubsetPMF n p hp0 hp1 A).toReal) := by
  simpa only [toReal_bernoulliSubsetPMF_apply] using isLogSupermodular_bernoulliSubsetWeight hp0 hp1

/-- When `p = 1 / 2`, every subset `A : Finset (Fin n)` has weight `(1 / 2) ^ n`. -/
theorem bernoulliSubsetWeight_half_apply (n : ℕ) (A : Finset (Fin n)) :
    bernoulliSubsetWeight n (1 / 2) A = (1 / 2 : ℝ) ^ n := by
  have hA : A.card ≤ n := (Finset.card_le_univ A).trans_eq (Fintype.card_fin n)
  rw [bernoulliSubsetWeight_apply, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← pow_add,
    Nat.add_sub_of_le hA]

/-- When `p = 1 / 2`, the `PMF` mass of every subset `A : Finset (Fin n)` equals `(1 / 2) ^ n`. -/
theorem toReal_bernoulliSubsetPMF_half_apply (n : ℕ) (hp0 : 0 ≤ (1 / 2 : ℝ))
    (hp1 : (1 / 2 : ℝ) ≤ 1) (A : Finset (Fin n)) :
    (bernoulliSubsetPMF n (1 / 2) hp0 hp1 A).toReal = (1 / 2 : ℝ) ^ n := by
  rw [toReal_bernoulliSubsetPMF_apply, bernoulliSubsetWeight_half_apply]

end BernoulliSubsetMeasure

section AvoidingSubsetsAndFixedLocations

/-- Total weight `ν_ℬ` of subsets `A ⊆ Fin n` containing no member `B ∈ ℬ`. -/
def avoidingSubsetsMass {n : ℕ} (μ : Finset (Fin n) → ℝ) (ℬ : Finset (Finset (Fin n))) : ℝ :=
  ∑ A : Finset (Fin n) with ∀ B ∈ ℬ, ¬ B ⊆ A, μ A

theorem avoidingSubsetsMass_def {n : ℕ} (μ : Finset (Fin n) → ℝ) (ℬ : Finset (Finset (Fin n))) :
    avoidingSubsetsMass μ ℬ = ∑ A : Finset (Fin n) with ∀ B ∈ ℬ, ¬ B ⊆ A, μ A := rfl

@[simp] theorem avoidingSubsetsMass_empty {n : ℕ} (μ : Finset (Fin n) → ℝ) :
    avoidingSubsetsMass μ ∅ = ∑ A : Finset (Fin n), μ A := by simp [avoidingSubsetsMass]

/-- Nonnegativity of `avoidingSubsetsMass μ ℬ` when `μ ≥ 0`. -/
theorem avoidingSubsetsMass_nonneg {n : ℕ} {μ : Finset (Fin n) → ℝ} (hμ : ∀ A, 0 ≤ μ A)
    (ℬ : Finset (Finset (Fin n))) : 0 ≤ avoidingSubsetsMass μ ℬ := Finset.sum_nonneg fun A _ ↦ hμ A

/-- Upper bound `avoidingSubsetsMass μ ℬ ≤ 1` when `μ ≥ 0` and `∑ A, μ A = 1`. -/
theorem avoidingSubsetsMass_le_one {n : ℕ} {μ : Finset (Fin n) → ℝ} (hμ : ∀ A, 0 ≤ μ A)
    (hsum : ∑ A : Finset (Fin n), μ A = 1) (ℬ : Finset (Finset (Fin n))) :
    avoidingSubsetsMass μ ℬ ≤ 1 := (Finset.sum_le_univ_sum_of_nonneg (fun A ↦ hμ A)).trans_eq hsum

/-- Avoiding-subset probability `ν_ℬ` induced by a `PMF` on `Finset (Fin n)`. -/
noncomputable def avoidingSubsetsPMFMass {n : ℕ} (μ : PMF (Finset (Fin n)))
    (ℬ : Finset (Finset (Fin n))) : ℝ := avoidingSubsetsMass (fun A ↦ (μ A).toReal) ℬ

theorem avoidingSubsetsPMFMass_def {n : ℕ} (μ : PMF (Finset (Fin n)))
    (ℬ : Finset (Finset (Fin n))) :
    avoidingSubsetsPMFMass μ ℬ = avoidingSubsetsMass (fun A ↦ (μ A).toReal) ℬ := rfl

@[simp] theorem avoidingSubsetsPMFMass_empty {n : ℕ} (μ : PMF (Finset (Fin n))) :
    avoidingSubsetsPMFMass μ ∅ = 1 := by
  rw [avoidingSubsetsPMFMass_def, avoidingSubsetsMass_empty, sum_toReal_pmf]

/-- Nonnegativity of `avoidingSubsetsPMFMass μ ℬ`. -/
theorem avoidingSubsetsPMFMass_nonneg {n : ℕ} (μ : PMF (Finset (Fin n)))
    (ℬ : Finset (Finset (Fin n))) : 0 ≤ avoidingSubsetsPMFMass μ ℬ :=
  avoidingSubsetsMass_nonneg (fun _ ↦ ENNReal.toReal_nonneg) ℬ

/-- Upper bound `avoidingSubsetsPMFMass μ ℬ ≤ 1`. -/
theorem avoidingSubsetsPMFMass_le_one {n : ℕ} (μ : PMF (Finset (Fin n)))
    (ℬ : Finset (Finset (Fin n))) : avoidingSubsetsPMFMass μ ℬ ≤ 1 :=
  avoidingSubsetsMass_le_one (fun _ ↦ ENNReal.toReal_nonneg) (sum_toReal_pmf μ) ℬ

/-- Agreement of `avoidingSubsetsPMFMass μ ℬ` with `μ.toOuterMeasure`. -/
theorem avoidingSubsetsPMFMass_eq_toOuterMeasure_toReal {n : ℕ} (μ : PMF (Finset (Fin n)))
    (ℬ : Finset (Finset (Fin n))) :
    avoidingSubsetsPMFMass μ ℬ =
      (μ.toOuterMeasure {A : Finset (Fin n) | ∀ B ∈ ℬ, ¬ B ⊆ A}).toReal := by
  let S : Set (Finset (Fin n)) := {A | ∀ B ∈ ℬ, ¬ B ⊆ A}
  rw [PMF.toOuterMeasure_apply_fintype]
  have hne : ∀ A ∈ (Finset.univ : Finset (Finset (Fin n))), S.indicator μ A ≠ ⊤ := fun A _ ↦ by
    by_cases hA : A ∈ S <;> [simpa [hA] using μ.apply_ne_top A; simp [hA]]
  rw [ENNReal.toReal_sum hne, avoidingSubsetsPMFMass_def, avoidingSubsetsMass_def,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  by_cases hA : ∀ B ∈ ℬ, ¬ B ⊆ A
  · rw [Set.indicator_of_mem (hA : A ∈ S), ite_eq_left hA]
  · rw [Set.indicator_of_notMem (hA : A ∉ S), ENNReal.toReal_zero, ite_eq_right hA]

private lemma avoidingSubsetsMass_measureReal_eq {n : ℕ}
    [MeasurableSpace (Finset (Fin n))] [MeasurableSingletonClass (Finset (Fin n))]
    (μ : MeasureTheory.Measure (Finset (Fin n))) [MeasureTheory.IsFiniteMeasure μ]
    (ℬ : Finset (Finset (Fin n))) :
    avoidingSubsetsMass (fun A ↦ μ.real {A}) ℬ =
      μ.real {A : Finset (Fin n) | ∀ B ∈ ℬ, ¬ B ⊆ A} := by
  rw [avoidingSubsetsMass_def, MeasureTheory.sum_measureReal_singleton]; congr 1; ext A; simp

/-- Indicator observable `g_{π, v}(A) = 1` when `π(A)` avoids `v`, and `0` otherwise. -/
def subseqAvoidsIndicator {n d : ℕ} (π : Equiv.Perm (Fin n)) (v : Equiv.Perm (Fin d))
    (A : Finset (Fin n)) : ℝ := if subseqAvoids π v A then 1 else 0

theorem subseqAvoidsIndicator_def {n d : ℕ} (π : Equiv.Perm (Fin n)) (v : Equiv.Perm (Fin d)) :
    subseqAvoidsIndicator π v = fun A ↦ if subseqAvoids π v A then 1 else 0 := rfl

@[simp, grind =] theorem subseqAvoidsIndicator_apply {n d : ℕ} (π : Equiv.Perm (Fin n))
    (v : Equiv.Perm (Fin d)) (A : Finset (Fin n)) :
    subseqAvoidsIndicator π v A = if subseqAvoids π v A then 1 else 0 := rfl

/-- Nonnegativity of `subseqAvoidsIndicator π v A`. -/
theorem subseqAvoidsIndicator_nonneg {n d : ℕ} (π : Equiv.Perm (Fin n)) (v : Equiv.Perm (Fin d))
    (A : Finset (Fin n)) : 0 ≤ subseqAvoidsIndicator π v A := by
  rw [subseqAvoidsIndicator_apply]; split_ifs <;> norm_num

/-- `subseqAvoidsIndicator π v` is antitone on `Finset (Fin n)`. -/
theorem antitone_subseqAvoidsIndicator {n d : ℕ} (π : Equiv.Perm (Fin n))
    (v : Equiv.Perm (Fin d)) : Antitone (subseqAvoidsIndicator π v) := fun A B hAB ↦ by
  simp only [subseqAvoidsIndicator_apply]; split_ifs with hB hA
  exacts [le_rfl, absurd (subseqAvoids_anti hAB hB) hA, zero_le_one, le_rfl]

/-- Product of `subseqAvoidsIndicator π v A` across all `π ∈ S_n` equals `1` iff `|A| < d`. -/
theorem prod_univ_perm_subseqAvoidsIndicator {n d : ℕ} (v : Equiv.Perm (Fin d))
    (A : Finset (Fin n)) :
    (∏ π : Equiv.Perm (Fin n), subseqAvoidsIndicator π v A) = if A.card < d then 1 else 0 := by
  by_cases hA : A.card < d
  · rw [ite_eq_left hA]; exact Finset.prod_eq_one fun π _ ↦ by
      rw [subseqAvoidsIndicator_apply]; exact ite_eq_left (subseqAvoids_of_card_lt π v hA)
  · rw [ite_eq_right hA]
    obtain ⟨π, hπ⟩ := exists_perm_not_subseqAvoids_of_le_card v (Nat.le_of_not_lt hA)
    exact Finset.prod_eq_zero (Finset.mem_univ π)
      (by rw [subseqAvoidsIndicator_apply]; exact ite_eq_right hπ)

/-- Expectation of `subseqAvoidsIndicator π v` equals `avoidingSubsetsMass μ (occSets π v)`. -/
theorem sum_mul_subseqAvoidsIndicator_eq_avoidingSubsetsMass {n d : ℕ}
    (μ : Finset (Fin n) → ℝ) (π : Equiv.Perm (Fin n)) (v : Equiv.Perm (Fin d)) :
    (∑ A : Finset (Fin n), μ A * subseqAvoidsIndicator π v A) =
      avoidingSubsetsMass μ (occSets π v) := by
  rw [avoidingSubsetsMass_def, Finset.sum_filter]; refine Finset.sum_congr rfl fun A _ ↦ ?_
  simp only [subseqAvoidsIndicator_apply, subseqAvoids_iff_forall_not_subset]; split_ifs <;> simp

/-- Weight-function form of the correlation bound over fixed occurrence-location sets in `S_n`. -/
theorem prod_avoidingSubsetsMass_pow_le {n d : ℕ} {μ : Finset (Fin n) → ℝ}
    (hμ : ProbabilityTheory.IsLogSupermodular μ) (hsum : ∑ A : Finset (Fin n), μ A = 1)
    (v : Equiv.Perm (Fin d)) :
    ∏ r ∈ Finset.Icc 1 (n.choose d),
      ∏ ℬ ∈ ((Finset.univ : Finset (Fin n)).powersetCard d).powersetCard r,
        avoidingSubsetsMass μ ℬ ^ cardPermsWithOccSet n v ℬ ≤
      ∑ A : Finset (Fin n) with A.card < d, μ A := by
  have hfkg := fkg_prod_sum_le_of_antitone hμ hsum Finset.univ
    (fun π : Equiv.Perm (Fin n) ↦ subseqAvoidsIndicator π v)
    (fun π _ ↦ antitone_subseqAvoidsIndicator π v) (fun π _ A ↦ subseqAvoidsIndicator_nonneg π v A)
  have hrhs : ∑ A : Finset (Fin n), μ A * ∏ π : Equiv.Perm (Fin n), subseqAvoidsIndicator π v A =
      ∑ A : Finset (Fin n) with A.card < d, μ A := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [prod_univ_perm_subseqAvoidsIndicator]; split_ifs <;> simp
  rw [Finset.prod_congr rfl (fun π _ ↦ sum_mul_subseqAvoidsIndicator_eq_avoidingSubsetsMass μ π v),
    prod_occSets_eq_prod_Icc_powersetCard n v (avoidingSubsetsMass μ)
      (by rw [avoidingSubsetsMass_empty, hsum]), hrhs] at hfkg
  exact hfkg

/-- `PMF` form of the correlation bound over fixed occurrence-location sets in `S_n`. -/
theorem prod_avoidingSubsetsPMFMass_pow_le {n d : ℕ}
    (μ : PMF (Finset (Fin n)))
    (hμ : ProbabilityTheory.IsLogSupermodular (fun A ↦ (μ A).toReal))
    (v : Equiv.Perm (Fin d)) :
    ∏ r ∈ Finset.Icc 1 (n.choose d),
      ∏ ℬ ∈ ((Finset.univ : Finset (Fin n)).powersetCard d).powersetCard r,
        avoidingSubsetsPMFMass μ ℬ ^ cardPermsWithOccSet n v ℬ ≤
      ∑ A : Finset (Fin n) with A.card < d, (μ A).toReal :=
  prod_avoidingSubsetsMass_pow_le hμ (sum_toReal_pmf μ) v

/-- `MeasureTheory.Measure` form of the correlation bound over fixed occurrence-location sets. -/
theorem prod_avoidingSubsetsMeasure_pow_le {n d : ℕ}
    [MeasurableSpace (Finset (Fin n))] [MeasurableSingletonClass (Finset (Fin n))]
    (μ : MeasureTheory.Measure (Finset (Fin n))) [MeasureTheory.IsProbabilityMeasure μ]
    (hμ : ProbabilityTheory.IsLogSupermodular (fun A ↦ μ.real {A}))
    (v : Equiv.Perm (Fin d)) :
    ∏ r ∈ Finset.Icc 1 (n.choose d),
      ∏ ℬ ∈ ((Finset.univ : Finset (Fin n)).powersetCard d).powersetCard r,
        (μ.real {A : Finset (Fin n) | ∀ B ∈ ℬ, ¬ B ⊆ A}) ^ cardPermsWithOccSet n v ℬ ≤
      ∑ A : Finset (Fin n) with A.card < d, μ.real {A} := by
  have hsum : ∑ A : Finset (Fin n), μ.real {A} = 1 := by
    rw [MeasureTheory.sum_measureReal_singleton, Finset.coe_univ, MeasureTheory.probReal_univ]
  simpa only [avoidingSubsetsMass_measureReal_eq] using prod_avoidingSubsetsMass_pow_le hμ hsum v

/-- Ordered-distinct-tuple `PMF` form of the correlation bound over fixed occurrence-location sets
in `S_n`. -/
theorem prod_injTuple_avoidingSubsetsPMFMass_pow_le {n d : ℕ}
    (μ : PMF (Finset (Fin n)))
    (hμ : ProbabilityTheory.IsLogSupermodular (fun A ↦ (μ A).toReal))
    (v : Equiv.Perm (Fin d)) :
    ∏ r ∈ Finset.Icc 1 (n.choose d),
      ∏ B ∈ (Finset.univ : Finset
        (Fin r → {S : Finset (Fin n) //
          S ∈ (Finset.univ : Finset (Fin n)).powersetCard d})).filter
        Function.Injective,
        avoidingSubsetsPMFMass μ (Finset.univ.image (fun k ↦ (B k).1)) ^
          cardPermsWithOccSet n v (Finset.univ.image (fun k ↦ (B k).1)) ≤
      ∑ A : Finset (Fin n) with A.card < d, (μ A).toReal := by
  let P := (Finset.univ : Finset (Fin n)).powersetCard d
  let ψ := fun ℬ : Finset (Finset (Fin n)) ↦
    avoidingSubsetsPMFMass μ ℬ ^ cardPermsWithOccSet n v ℬ
  have hψ_nn : ∀ ℬ, 0 ≤ ψ ℬ := fun ℬ ↦ pow_nonneg (avoidingSubsetsPMFMass_nonneg μ ℬ) _
  have hψ_le : ∀ ℬ, ψ ℬ ≤ 1 := fun ℬ ↦
    pow_le_one₀ (avoidingSubsetsPMFMass_nonneg μ ℬ) (avoidingSubsetsPMFMass_le_one μ ℬ)
  let φ : {r : ℕ} → (Fin r → {S : Finset (Fin n) // S ∈ P}) → Finset (Finset (Fin n)) :=
    fun B ↦ Finset.univ.image (fun k ↦ (B k).1)
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hψ_nn _)
    fun r _ ↦ ?_).trans (prod_avoidingSubsetsPMFMass_pow_le μ hμ v)
  have hmaps : ∀ B ∈ (Finset.univ : Finset
      (Fin r → {S : Finset (Fin n) // S ∈ P})).filter Function.Injective,
      φ B ∈ P.powersetCard r := fun B hB ↦ Finset.mem_powersetCard.mpr ⟨fun S hS ↦ by
        rcases Finset.mem_image.mp hS with ⟨k, _, rfl⟩; exact (B k).2, by
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Finset.mem_filter.mp hB).2
          (Subtype.ext h)), Finset.card_univ, Fintype.card_fin]⟩
  rw [← Finset.prod_fiberwise_of_maps_to hmaps (fun B ↦ ψ (φ B))]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hψ_nn _) fun ℬ hℬ ↦ ?_
  rcases Finset.mem_powersetCard.mp hℬ with ⟨hℬP, hℬcard⟩
  let e : Fin r ≃ ℬ := (ℬ.equivFinOfCardEq hℬcard).symm
  let B₀ : Fin r → {S : Finset (Fin n) // S ∈ P} := fun k ↦ ⟨(e k).1, hℬP (e k).2⟩
  have hB₀_mem : B₀ ∈ ((Finset.univ : Finset
      (Fin r → {S : Finset (Fin n) // S ∈ P})).filter Function.Injective).filter
      (fun B ↦ φ B = ℬ) := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    fun _ _ hij ↦ e.injective
      (Subtype.ext (congrArg (fun x : {S : Finset (Fin n) // S ∈ P} ↦ x.1) hij))⟩, by
    ext S; simp only [φ, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ (e k).2,
      fun hS ↦ ⟨e.symm ⟨S, hS⟩, congrArg Subtype.val (e.apply_symm_apply ⟨S, hS⟩)⟩⟩⟩
  rw [Finset.prod_congr rfl (fun B hB ↦ by rw [(Finset.mem_filter.mp hB).2]), Finset.prod_const]
  exact (pow_le_pow_of_le_one (hψ_nn ℬ) (hψ_le ℬ)
    (Finset.card_pos.mpr ⟨B₀, hB₀_mem⟩)).trans_eq (pow_one _)

/-- Ordered-tuple (possibly with repeats) `PMF` form of the correlation bound over fixed
occurrence-location sets in `S_n`. -/
theorem prod_tuple_avoidingSubsetsPMFMass_pow_le {n d : ℕ}
    (μ : PMF (Finset (Fin n)))
    (hμ : ProbabilityTheory.IsLogSupermodular (fun A ↦ (μ A).toReal))
    (v : Equiv.Perm (Fin d)) :
    ∏ r ∈ Finset.Icc 1 (n.choose d),
      ∏ B : Fin r → {S : Finset (Fin n) //
        S ∈ (Finset.univ : Finset (Fin n)).powersetCard d},
        avoidingSubsetsPMFMass μ (Finset.univ.image (fun k ↦ (B k).1)) ^
          cardPermsWithOccSet n v (Finset.univ.image (fun k ↦ (B k).1)) ≤
      ∑ A : Finset (Fin n) with A.card < d, (μ A).toReal :=
  (Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
    pow_nonneg (avoidingSubsetsPMFMass_nonneg μ _) _) fun _ _ ↦
      Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.filter_subset _ _)
        (fun _ _ ↦ pow_nonneg (avoidingSubsetsPMFMass_nonneg μ _) _)
        (fun _ _ _ ↦ pow_le_one₀ (avoidingSubsetsPMFMass_nonneg μ _)
          (avoidingSubsetsPMFMass_le_one μ _))).trans
    (prod_injTuple_avoidingSubsetsPMFMass_pow_le μ hμ v)

end AvoidingSubsetsAndFixedLocations

section ChainAvoidanceInequality

private noncomputable def chainAvoidThreshold {n d : ℕ} (A : ℕ → Finset (Fin d))
    (v : Equiv.Perm (Fin d)) (π : Equiv.Perm (Fin n)) : ℕ :=
  if h : ∃ l ≤ d, AvoidsPerm π (redSubperm v (A l)) then Nat.find h else d + 1

private lemma chainAvoidThreshold_eq_of_mem {n d : ℕ} {A : ℕ → Finset (Fin d)}
    (hA : IsSubsetChain d A) {v : Equiv.Perm (Fin d)} {π : Equiv.Perm (Fin n)} {l : ℕ}
    (hl : l ∈ Finset.Icc 2 d)
    (hπ : π ∈ permsAvoidsContaining n (redSubperm v (A l)) (redSubperm v (A (l - 1)))) :
    chainAvoidThreshold A v π = l := by
  have hl_icc := Finset.mem_Icc.mp hl
  rcases mem_permsAvoidsContaining_iff.mp hπ with ⟨hAvoid, hCont⟩
  have hex : ∃ m ≤ d, AvoidsPerm π (redSubperm v (A m)) := ⟨l, hl_icc.2, hAvoid⟩
  rw [chainAvoidThreshold, dite_eq_left hex]
  have hm_le : Nat.find hex ≤ l := Nat.find_le ⟨hl_icc.2, hAvoid⟩
  by_contra hne
  exact (not_containsPerm_iff_avoidsPerm _ _).mpr (Nat.find_spec hex).2
    (hCont.of_redSubperm_subset (hA.mono (by omega : Nat.find hex ≤ l - 1) (by omega)))

private lemma chainAvoidThreshold_mem_Icc {n d : ℕ} {A : ℕ → Finset (Fin d)}
    (hA : IsSubsetChain d A) {v : Equiv.Perm (Fin d)} (hn : 1 ≤ n)
    {π : Equiv.Perm (Fin n)} (hπ : π ∈ permsWithOccCount n v 0) :
    chainAvoidThreshold A v π ∈ Finset.Icc 2 d := by
  rw [← biUnion_permsAvoidsContaining_eq_permsWithOccCount_zero hn v hA, Finset.mem_biUnion] at hπ
  rcases hπ with ⟨l, hl, hπl⟩; rwa [chainAvoidThreshold_eq_of_mem hA hl hπl]

private noncomputable def chainThresholdObservable {n d : ℕ} (A : ℕ → Finset (Fin d))
    (v : Equiv.Perm (Fin d)) (x : ℕ → ℝ) (π : Equiv.Perm (Fin n)) (i : Fin (d + 1)) : ℝ :=
  if i.val < chainAvoidThreshold A v π then 1 else x i.val

private lemma chainThresholdObservable_nonneg {n d : ℕ} {A : ℕ → Finset (Fin d)}
    (hA : IsSubsetChain d A) {v : Equiv.Perm (Fin d)} (hn : 1 ≤ n)
    {x : ℕ → ℝ} (hx_pos : ∀ l ∈ Finset.Icc 2 d, 0 < x l)
    {π : Equiv.Perm (Fin n)} (hπ : π ∈ permsWithOccCount n v 0) (i : Fin (d + 1)) :
    0 ≤ chainThresholdObservable A v x π i := by
  have hℓ := Finset.mem_Icc.mp (chainAvoidThreshold_mem_Icc hA hn hπ)
  rw [chainThresholdObservable]; split_ifs
  exacts [zero_le_one, (hx_pos i.val (Finset.mem_Icc.mpr ⟨by omega, Nat.le_of_lt_succ i.isLt⟩)).le]

private lemma antitone_chainThresholdObservable {n d : ℕ} {A : ℕ → Finset (Fin d)}
    (hA : IsSubsetChain d A) {v : Equiv.Perm (Fin d)} (hn : 1 ≤ n)
    {x : ℕ → ℝ} (hx_anti : AntitoneOn x (Set.Icc 2 d)) (hx_lt : ∀ l ∈ Finset.Icc 2 d, x l < 1)
    {π : Equiv.Perm (Fin n)} (hπ : π ∈ permsWithOccCount n v 0) :
    Antitone (chainThresholdObservable A v x π) := fun i j hij ↦ by
  have hℓ := Finset.mem_Icc.mp (chainAvoidThreshold_mem_Icc hA hn hπ)
  have hi_le : i.val ≤ j.val := hij; have hj_le := Nat.le_of_lt_succ j.isLt
  simp only [chainThresholdObservable]; split_ifs
  exacts [le_rfl, by omega, (hx_lt j.val (Finset.mem_Icc.mpr ⟨by omega, hj_le⟩)).le,
    hx_anti ⟨by omega, hi_le.trans hj_le⟩ ⟨by omega, hj_le⟩ hi_le]

private lemma sum_chainThresholdObservable_eq {n d : ℕ} {A : ℕ → Finset (Fin d)}
    (hA : IsSubsetChain d A) (μ : Finset (Fin d) → ℝ) {v : Equiv.Perm (Fin d)} (hn : 1 ≤ n)
    (x : ℕ → ℝ) {π : Equiv.Perm (Fin n)} (hπ : π ∈ permsWithOccCount n v 0) :
    (∑ i : Fin (d + 1), μ (A i.val) * chainThresholdObservable A v x π i) =
      (∑ l ∈ Finset.range (chainAvoidThreshold A v π), μ (A l)) +
        ∑ l ∈ Finset.Icc (chainAvoidThreshold A v π) d, x l * μ (A l) := by
  let ℓ := chainAvoidThreshold A v π
  have hℓ := Finset.mem_Icc.mp (chainAvoidThreshold_mem_Icc hA hn hπ)
  have hrange : Finset.range (d + 1) = Finset.range ℓ ∪ Finset.Icc ℓ d := by
    ext l; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.range ℓ) (Finset.Icc ℓ d) := Finset.disjoint_left.mpr fun l h1 h2 ↦
    by simp only [Finset.mem_range, Finset.mem_Icc] at h1 h2; omega
  simp only [chainThresholdObservable]
  rw [Fin.sum_univ_eq_sum_range (fun l ↦ μ (A l) * (if l < ℓ then 1 else x l)) (d + 1),
    hrange, Finset.sum_union hdisj]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun l hl ↦ by rw [ite_eq_left (Finset.mem_range.mp hl), mul_one])
    (Finset.sum_congr rfl fun l hl ↦ by
      rw [ite_eq_right (not_lt_of_ge (Finset.mem_Icc.mp hl).1), mul_comm])

private lemma prod_chainThresholdObservable_eq {n d : ℕ} {A : ℕ → Finset (Fin d)}
    (hA : IsSubsetChain d A) (v : Equiv.Perm (Fin d)) (hn : 1 ≤ n)
    (x : ℕ → ℝ) (i : Fin (d + 1)) :
    (∏ π ∈ permsWithOccCount n v 0, chainThresholdObservable A v x π i) =
      ∏ l ∈ Finset.Icc 2 i.val,
        x i.val ^ cardPermsAvoidsContaining n (redSubperm v (A l)) (redSubperm v (A (l - 1))) := by
  rw [← biUnion_permsAvoidsContaining_eq_permsWithOccCount_zero hn v hA,
    Finset.prod_biUnion (pairwiseDisjoint_permsAvoidsContaining_of_isSubsetChain n v hA)]
  have hpiece : ∀ l ∈ Finset.Icc 2 d,
      (∏ π ∈ permsAvoidsContaining n (redSubperm v (A l)) (redSubperm v (A (l - 1))),
        chainThresholdObservable A v x π i) = if l ≤ i.val then
          x i.val ^ cardPermsAvoidsContaining n (redSubperm v (A l)) (redSubperm v (A (l - 1)))
        else 1 := fun l hl ↦ by
    rw [Finset.prod_congr rfl (fun π hπ ↦ by
      rw [chainThresholdObservable, chainAvoidThreshold_eq_of_mem hA hl hπ]),
      Finset.prod_const, cardPermsAvoidsContaining_def]
    by_cases hli : l ≤ i.val <;> simp [hli]
  rw [Finset.prod_congr rfl hpiece,
    ← Finset.prod_subset (Finset.Icc_subset_Icc_right (Nat.le_of_lt_succ i.isLt))]
  · exact Finset.prod_congr rfl fun l hl ↦ by simp [(Finset.mem_Icc.mp hl).2]
  · intro l hl hni; simp only [Finset.mem_Icc] at hl hni
    simp [show ¬ l ≤ i.val from fun h ↦ hni ⟨hl.1, h⟩]

private lemma prod_chain_avoiding_eq_zero {d : ℕ} {A : ℕ → Finset (Fin d)}
    (hA : IsSubsetChain d A) (v : Equiv.Perm (Fin d)) {i : ℕ} (hi : i ∈ Finset.Icc 2 d) :
    cardPermsAvoidsContaining 0 (redSubperm v (A i)) (redSubperm v (A (i - 1))) = 0 := by
  have hi_icc := Finset.mem_Icc.mp hi
  have hcard : 0 < (A (i - 1)).card := by rw [hA.card_eq (i - 1) (by omega)]; omega
  exact cardPermsAvoidsContaining_zero_of_pos _ _ hcard

/-- Stronger FKG chain correlation bound retaining `x i ^ (...)` on the right-hand side before
weakening to `x l ^ (...)` via antitonicity. -/
theorem prod_chain_avoiding_pow_le_strong {n d : ℕ} {A : ℕ → Finset (Fin d)}
    (hA : IsSubsetChain d A) (μ : Finset (Fin d) → ℝ)
    (hμ_nonneg : ∀ i ≤ d, 0 ≤ μ (A i)) (hμ_sum : ∑ i ∈ Finset.Iic d, μ (A i) = 1)
    (v : Equiv.Perm (Fin d)) {x : ℕ → ℝ} (hx_pos : ∀ l ∈ Finset.Icc 2 d, 0 < x l)
    (hx_anti : AntitoneOn x (Set.Icc 2 d)) (hx_lt : ∀ l ∈ Finset.Icc 2 d, x l < 1) :
    ∏ i ∈ Finset.Icc 2 d,
      ((∑ l ∈ Finset.range i, μ (A l)) + ∑ l ∈ Finset.Icc i d, x l * μ (A l)) ^
        cardPermsAvoidsContaining n (redSubperm v (A i)) (redSubperm v (A (i - 1))) ≤
      ∑ i ∈ Finset.Iic d, μ (A i) *
        ∏ l ∈ Finset.Icc 2 i,
          x i ^ cardPermsAvoidsContaining n (redSubperm v (A l)) (redSubperm v (A (l - 1))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hlhs : ∏ i ∈ Finset.Icc 2 d,
        ((∑ l ∈ Finset.range i, μ (A l)) + ∑ l ∈ Finset.Icc i d, x l * μ (A l)) ^
          cardPermsAvoidsContaining 0 (redSubperm v (A i)) (redSubperm v (A (i - 1))) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by rw [prod_chain_avoiding_eq_zero hA v hi, pow_zero]
    have h1 : ∀ i ∈ Finset.Iic d, μ (A i) * ∏ l ∈ Finset.Icc 2 i, x i ^
        cardPermsAvoidsContaining 0 (redSubperm v (A l)) (redSubperm v (A (l - 1))) = μ (A i) :=
      fun i hi ↦ by rw [Finset.prod_eq_one (fun l hl ↦ by rw [prod_chain_avoiding_eq_zero hA v
        (Finset.Icc_subset_Icc_right (Finset.mem_Iic.mp hi) hl), pow_zero]), mul_one]
    rw [hlhs, Finset.sum_congr rfl h1, hμ_sum]
  · let w : Fin (d + 1) → ℝ := fun i ↦ μ (A i.val)
    have hw_nn : ∀ i : Fin (d + 1), 0 ≤ w i := fun i ↦ hμ_nonneg i.val (Nat.le_of_lt_succ i.isLt)
    have hw_sum : ∑ i : Fin (d + 1), w i = 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ μ (A i)) (d + 1), Nat.range_succ_eq_Iic]; exact hμ_sum
    have hfkg := fkg_prod_sum_le_of_antitone
      (ProbabilityTheory.isLogSupermodular_of_linearOrder hw_nn) hw_sum (permsWithOccCount n v 0)
      (chainThresholdObservable A v x)
      (fun π hπ ↦ antitone_chainThresholdObservable hA hn hx_anti hx_lt hπ)
      (fun π hπ i ↦ chainThresholdObservable_nonneg hA hn hx_pos hπ i)
    have hlhs : ∏ π ∈ permsWithOccCount n v 0,
        ∑ i : Fin (d + 1), w i * chainThresholdObservable A v x π i =
        ∏ i ∈ Finset.Icc 2 d,
          ((∑ l ∈ Finset.range i, μ (A l)) + ∑ l ∈ Finset.Icc i d, x l * μ (A l)) ^
            cardPermsAvoidsContaining n (redSubperm v (A i)) (redSubperm v (A (i - 1))) := by
      rw [Finset.prod_congr rfl (fun π hπ ↦ sum_chainThresholdObservable_eq hA μ hn x hπ),
        ← biUnion_permsAvoidsContaining_eq_permsWithOccCount_zero hn v hA,
        Finset.prod_biUnion (pairwiseDisjoint_permsAvoidsContaining_of_isSubsetChain n v hA)]
      exact Finset.prod_congr rfl fun i hi ↦ by rw [Finset.prod_congr rfl (fun π hπ ↦ by
        rw [chainAvoidThreshold_eq_of_mem hA hi hπ]),
        Finset.prod_const, cardPermsAvoidsContaining_def]
    have hrhs : ∑ i : Fin (d + 1),
        w i * ∏ π ∈ permsWithOccCount n v 0, chainThresholdObservable A v x π i =
        ∑ i ∈ Finset.Iic d, μ (A i) * ∏ l ∈ Finset.Icc 2 i,
          x i ^ cardPermsAvoidsContaining n (redSubperm v (A l)) (redSubperm v (A (l - 1))) := by
      rw [Finset.sum_congr rfl (fun i _ ↦ by rw [prod_chainThresholdObservable_eq hA v hn x i]),
        Fin.sum_univ_eq_sum_range (fun i ↦ μ (A i) * ∏ l ∈ Finset.Icc 2 i,
          x i ^ cardPermsAvoidsContaining n (redSubperm v (A l))
            (redSubperm v (A (l - 1)))) (d + 1), Nat.range_succ_eq_Iic]
    rwa [hlhs, hrhs] at hfkg

/-- Weight-function form of the chain-avoidance correlation inequality for a subset chain `A` of
`Fin d`. -/
theorem prod_chain_avoiding_pow_le {n d : ℕ} {A : ℕ → Finset (Fin d)} (hA : IsSubsetChain d A)
    (μ : Finset (Fin d) → ℝ) (hμ_nonneg : ∀ i ≤ d, 0 ≤ μ (A i))
    (hμ_sum : ∑ i ∈ Finset.Iic d, μ (A i) = 1) (v : Equiv.Perm (Fin d)) {x : ℕ → ℝ}
    (hx_pos : ∀ l ∈ Finset.Icc 2 d, 0 < x l) (hx_anti : AntitoneOn x (Set.Icc 2 d))
    (hx_lt : ∀ l ∈ Finset.Icc 2 d, x l < 1) :
    ∏ i ∈ Finset.Icc 2 d,
      ((∑ l ∈ Finset.range i, μ (A l)) + ∑ l ∈ Finset.Icc i d, x l * μ (A l)) ^
        cardPermsAvoidsContaining n (redSubperm v (A i)) (redSubperm v (A (i - 1))) ≤
      ∑ i ∈ Finset.Iic d, μ (A i) *
        ∏ l ∈ Finset.Icc 2 i,
          x l ^ cardPermsAvoidsContaining n (redSubperm v (A l)) (redSubperm v (A (l - 1))) := by
  refine (prod_chain_avoiding_pow_le_strong (n := n) hA μ hμ_nonneg hμ_sum v
    hx_pos hx_anti hx_lt).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  have hi_le : i ≤ d := Finset.mem_Iic.mp hi
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ ?_ ?_) (hμ_nonneg i hi_le)
  · intro l hl; have := Finset.mem_Icc.mp hl
    exact pow_nonneg (hx_pos i (Finset.mem_Icc.mpr ⟨by omega, hi_le⟩)).le _
  · intro l hl; have hl_icc := Finset.mem_Icc.mp hl
    exact pow_le_pow_left₀ (hx_pos i (Finset.mem_Icc.mpr ⟨by omega, hi_le⟩)).le
      (hx_anti ⟨hl_icc.1, hl_icc.2.trans hi_le⟩ ⟨by omega, hi_le⟩ hl_icc.2) _

/-- `PMF` form of the chain-avoidance correlation inequality for a `PMF` supported on a maximal
subset chain `A` of `Fin d`. -/
theorem prod_chain_avoiding_pow_le_of_pmf {n d : ℕ}
    {A : ℕ → Finset (Fin d)} (hA : IsSubsetChain d A) (μ : PMF (Finset (Fin d)))
    (hsupp : ∀ S ∈ μ.support, ∃ i ≤ d, S = A i) (v : Equiv.Perm (Fin d)) {x : ℕ → ℝ}
    (hx_pos : ∀ l ∈ Finset.Icc 2 d, 0 < x l) (hx_anti : AntitoneOn x (Set.Icc 2 d))
    (hx_lt : ∀ l ∈ Finset.Icc 2 d, x l < 1) :
    ∏ i ∈ Finset.Icc 2 d,
      ((∑ l ∈ Finset.range i, (μ (A l)).toReal) +
        ∑ l ∈ Finset.Icc i d, x l * (μ (A l)).toReal) ^
          cardPermsAvoidsContaining n (redSubperm v (A i)) (redSubperm v (A (i - 1))) ≤
      ∑ i ∈ Finset.Iic d, (μ (A i)).toReal *
        ∏ l ∈ Finset.Icc 2 i,
          x l ^ cardPermsAvoidsContaining n (redSubperm v (A l)) (redSubperm v (A (l - 1))) := by
  have hinj : Set.InjOn A (Finset.Iic d : Set ℕ) := fun i hi j hj h ↦ by
    rw [Finset.mem_coe, Finset.mem_Iic] at hi hj; rw [← hA.card_eq i hi, ← hA.card_eq j hj, h]
  have hsum : ∑ i ∈ Finset.Iic d, (μ (A i)).toReal = 1 := by
    rw [← Finset.sum_image (f := fun S ↦ (μ S).toReal) hinj]
    refine (Finset.sum_subset (Finset.subset_univ _) fun S _ hS ↦ ?_).trans (sum_toReal_pmf μ)
    have hnmem : S ∉ μ.support := fun hsup ↦ by
      rcases hsupp S hsup with ⟨i, hi, rfl⟩
      exact hS (Finset.mem_image.mpr ⟨i, Finset.mem_Iic.mpr hi, rfl⟩)
    rw [← μ.apply_eq_zero_iff S] at hnmem; simp [hnmem]
  exact prod_chain_avoiding_pow_le hA (fun S ↦ (μ S).toReal)
    (fun _ _ ↦ ENNReal.toReal_nonneg) hsum v hx_pos hx_anti hx_lt

/-- Every member `A i` of a strictly monotone chain `A : Fin (d + 1) → Finset (Fin d)` has
cardinality `i.val`. -/
theorem strictMono_card_eq {d : ℕ} {A : Fin (d + 1) → Finset (Fin d)} (hA : StrictMono A)
    (i : Fin (d + 1)) : (A i).card = i.val := by
  have hlo : ∀ k, ∀ hk : k < d + 1, k ≤ (A ⟨k, hk⟩).card := fun k ↦ by
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk; exact Nat.succ_le_of_lt ((ih (Nat.lt_of_succ_lt hk)).trans_lt
        (Finset.card_lt_card (hA (show (⟨k, _⟩ : Fin (d + 1)) < ⟨k + 1, hk⟩ from
          Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)))))
  have hhi : ∀ m k (hkm : k + m ≤ d),
      (A ⟨k, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right k m) hkm)⟩).card + m ≤
        (A ⟨k + m, Nat.lt_succ_of_le hkm⟩).card := fun m ↦ by
    induction m with
    | zero => intro k _; simp
    | succ m ih =>
      intro k hkm; have h1 := ih k (by omega)
      have h2 := Finset.card_lt_card (show A ⟨k + m, Nat.lt_succ_of_le (by omega)⟩ ⊂
        A ⟨k + (m + 1), Nat.lt_succ_of_le hkm⟩ from hA (Fin.mk_lt_mk.mpr (by omega)))
      omega
  have hi_lo := hlo i.val i.isLt; have hi_hi := hhi (d - i.val) i.val (by omega)
  have hcard_i : (A ⟨i.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right i.val (d - i.val))
      (by omega))⟩).card = (A i).card := congrArg (fun j ↦ (A j).card) (Fin.ext rfl)
  rw [hcard_i] at hi_hi
  have hlast : (A ⟨i.val + (d - i.val), Nat.lt_succ_of_le (by omega)⟩).card ≤ d :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin d)
  omega

/-- The bottom element of a strictly monotone chain `Fin (d + 1) → Finset (Fin d)` is `∅`. -/
theorem strictMono_zero_eq_empty {d : ℕ} {A : Fin (d + 1) → Finset (Fin d)} (hA : StrictMono A) :
    A 0 = ∅ := Finset.card_eq_zero.mp (strictMono_card_eq hA 0)

/-- The top element of a strictly monotone chain `Fin (d + 1) → Finset (Fin d)` is
`Finset.univ`. -/
theorem strictMono_last_eq_univ {d : ℕ} {A : Fin (d + 1) → Finset (Fin d)} (hA : StrictMono A) :
    A (Fin.last d) = Finset.univ :=
  Finset.eq_univ_of_card _ ((strictMono_card_eq hA (Fin.last d)).trans (Fintype.card_fin d).symm)

/-- Extension of a strictly monotone `Fin (d + 1)`-indexed chain to an `IsSubsetChain d`. -/
theorem isSubsetChain_of_strictMono {d : ℕ} {A : Fin (d + 1) → Finset (Fin d)} (hA : StrictMono A) :
    IsSubsetChain d (fun i ↦ if hi : i ≤ d then A ⟨i, Nat.lt_succ_of_le hi⟩ else Finset.univ) := by
  rw [isSubsetChain_iff]; refine ⟨?_, ?_, fun i hi ↦ ?_⟩
  · rw [dite_eq_left (Nat.zero_le d)]; exact strictMono_zero_eq_empty hA
  · rw [dite_eq_left le_rfl]; exact strictMono_last_eq_univ hA
  · rw [dite_eq_left hi.le, dite_eq_left (by omega : i + 1 ≤ d)]
    exact hA (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))

private lemma map_val_filter_fin {d : ℕ} (p : ℕ → Prop) [DecidablePred p]
    (q : Fin (d + 1) → Prop) [DecidablePred q] (hpq : ∀ i : Fin (d + 1), p i.val ↔ q i) :
    (Finset.univ.filter q).map ⟨Fin.val, Fin.val_injective⟩ = (Finset.Iic d).filter p := by
  ext k; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk, Finset.mem_Iic]
  exact ⟨fun ⟨i, hqi, hik⟩ ↦ ⟨hik ▸ Nat.le_of_lt_succ i.isLt, hik ▸ (hpq i).mpr hqi⟩,
    fun ⟨hkd, hpk⟩ ↦ ⟨⟨k, Nat.lt_succ_of_le hkd⟩, (hpq _).mp hpk, rfl⟩⟩

private lemma sum_filter_Iic_val {d : ℕ} (p : ℕ → Prop) [DecidablePred p]
    (q : Fin (d + 1) → Prop) [DecidablePred q] (hpq : ∀ i : Fin (d + 1), p i.val ↔ q i)
    (f : ℕ → ℝ) (g : Fin (d + 1) → ℝ) (hfg : ∀ i : Fin (d + 1), f i.val = g i) :
    ∑ l ∈ (Finset.Iic d).filter p, f l = ∑ l : Fin (d + 1) with q l, g l := by
  rw [← map_val_filter_fin p q hpq, Finset.sum_map]; exact Finset.sum_congr rfl fun l _ ↦ hfg l

private lemma prod_filter_Iic_val {d : ℕ} (p : ℕ → Prop) [DecidablePred p]
    (q : Fin (d + 1) → Prop) [DecidablePred q] (hpq : ∀ i : Fin (d + 1), p i.val ↔ q i)
    (f : ℕ → ℝ) (g : Fin (d + 1) → ℝ) (hfg : ∀ i : Fin (d + 1), f i.val = g i) :
    ∏ l ∈ (Finset.Iic d).filter p, f l = ∏ l : Fin (d + 1) with q l, g l := by
  rw [← map_val_filter_fin p q hpq, Finset.prod_map]; exact Finset.prod_congr rfl fun l _ ↦ hfg l

/-- `Fin (d + 1)`-indexed form of the chain-avoidance correlation inequality for any strictly
monotone chain `A : Fin (d + 1) → Finset (Fin d)` and any `μ : PMF (Fin (d + 1))`. -/
theorem prod_strictMonoChain_avoiding_pow_le {n d : ℕ}
    {A : Fin (d + 1) → Finset (Fin d)} (hA : StrictMono A)
    (μ : PMF (Fin (d + 1))) (v : Equiv.Perm (Fin d)) {x : ℕ → ℝ}
    (hx_pos : ∀ l ∈ Finset.Icc 2 d, 0 < x l)
    (hx_anti : AntitoneOn x (Set.Icc 2 d)) (hx_lt : ∀ l ∈ Finset.Icc 2 d, x l < 1) :
    ∏ i : Fin (d + 1) with 2 ≤ i.val,
      ((∑ l : Fin (d + 1) with l < i, (μ l).toReal) +
        ∑ l : Fin (d + 1) with i ≤ l, x l.val * (μ l).toReal) ^
          cardPermsAvoidsContaining n (redSubperm v (A i))
            (redSubperm v (A ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩)) ≤
      ∑ i : Fin (d + 1), (μ i).toReal *
        ∏ l : Fin (d + 1) with 2 ≤ l.val ∧ l ≤ i,
          x l.val ^ cardPermsAvoidsContaining n (redSubperm v (A l))
            (redSubperm v (A ⟨l.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) l.isLt⟩)) := by
  let A' : ℕ → Finset (Fin d) :=
    fun i ↦ if hi : i ≤ d then A ⟨i, Nat.lt_succ_of_le hi⟩ else Finset.univ
  have hA'_val : ∀ {k : ℕ} (hk : k ≤ d), A' k = A ⟨k, Nat.lt_succ_of_le hk⟩ :=
    fun hk ↦ dite_eq_left hk
  let w : Finset (Fin d) → ℝ := fun S ↦ ∑ j : Fin (d + 1), if A j = S then (μ j).toReal else 0
  have hw_apply : ∀ (i : Fin (d + 1)), w (A i) = (μ i).toReal := fun i ↦ by
    dsimp only [w]
    rw [Finset.sum_eq_single i (fun j _ hji ↦ ite_eq_right fun hij ↦ hji (hA.injective hij))
      (fun hi ↦ absurd (Finset.mem_univ i) hi), ite_eq_left rfl]
  have hw_A' : ∀ {i : ℕ} (hi : i ≤ d), w (A' i) = (μ ⟨i, Nat.lt_succ_of_le hi⟩).toReal :=
    fun hi ↦ by rw [hA'_val hi, hw_apply]
  have hw_sum : ∑ i ∈ Finset.Iic d, w (A' i) = 1 := by
    rw [← Nat.range_succ_eq_Iic, ← Fin.sum_univ_eq_sum_range (fun i ↦ w (A' i)) (d + 1),
      Finset.sum_congr rfl fun i _ ↦ by rw [hA'_val (Nat.le_of_lt_succ i.isLt), Fin.eta, hw_apply],
      sum_toReal_pmf]
  have hbase := prod_chain_avoiding_pow_le (n := n) (isSubsetChain_of_strictMono hA) w
    (fun i hi ↦ by rw [hw_A' hi]; exact ENNReal.toReal_nonneg) hw_sum v hx_pos hx_anti hx_lt
  have hL : ∏ i ∈ Finset.Icc 2 d,
      ((∑ l ∈ Finset.range i, w (A' l)) + ∑ l ∈ Finset.Icc i d, x l * w (A' l)) ^
        cardPermsAvoidsContaining n (redSubperm v (A' i)) (redSubperm v (A' (i - 1))) =
      ∏ i : Fin (d + 1) with 2 ≤ i.val,
        ((∑ l : Fin (d + 1) with l < i, (μ l).toReal) +
          ∑ l : Fin (d + 1) with i ≤ l, x l.val * (μ l).toReal) ^
            cardPermsAvoidsContaining n (redSubperm v (A i))
              (redSubperm v (A ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩)) := by
    rw [show Finset.Icc 2 d = (Finset.Iic d).filter (fun i ↦ 2 ≤ i) by
      ext i; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_Iic, and_comm]]
    refine prod_filter_Iic_val _ _ (fun _ ↦ Iff.rfl) _ _ fun i ↦ ?_
    have hi_le := Nat.le_of_lt_succ i.isLt
    rw [hA'_val hi_le, Fin.eta, hA'_val ((Nat.sub_le _ _).trans hi_le),
      show Finset.range i.val = (Finset.Iic d).filter (fun l ↦ l < i.val) by
        ext l; simp only [Finset.mem_range, Finset.mem_filter, Finset.mem_Iic]; omega,
      show Finset.Icc i.val d = (Finset.Iic d).filter (fun l ↦ i.val ≤ l) by
        ext l; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_Iic]; omega,
      sum_filter_Iic_val (fun l ↦ l < i.val) (fun l : Fin (d + 1) ↦ l < i) (fun _ ↦ Iff.rfl)
        _ _ (fun l ↦ by rw [hw_A' (Nat.le_of_lt_succ l.isLt), Fin.eta]),
      sum_filter_Iic_val (fun l ↦ i.val ≤ l) (fun l : Fin (d + 1) ↦ i ≤ l) (fun _ ↦ Iff.rfl)
        _ _ (fun l ↦ by rw [hw_A' (Nat.le_of_lt_succ l.isLt), Fin.eta])]
  have hR : ∑ i ∈ Finset.Iic d, w (A' i) * ∏ l ∈ Finset.Icc 2 i,
        x l ^ cardPermsAvoidsContaining n (redSubperm v (A' l)) (redSubperm v (A' (l - 1))) =
      ∑ i : Fin (d + 1), (μ i).toReal * ∏ l : Fin (d + 1) with 2 ≤ l.val ∧ l ≤ i,
        x l.val ^ cardPermsAvoidsContaining n (redSubperm v (A l))
          (redSubperm v (A ⟨l.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) l.isLt⟩)) := by
    rw [← Nat.range_succ_eq_Iic, ← Fin.sum_univ_eq_sum_range (fun i ↦ w (A' i) *
      ∏ l ∈ Finset.Icc 2 i, x l ^ cardPermsAvoidsContaining n (redSubperm v (A' l))
        (redSubperm v (A' (l - 1)))) (d + 1)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hw_A' (Nat.le_of_lt_succ i.isLt), Fin.eta,
      show Finset.Icc 2 i.val = (Finset.Iic d).filter (fun l ↦ 2 ≤ l ∧ l ≤ i.val) by
        ext l; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_Iic]; omega]
    congr 1; refine prod_filter_Iic_val _ _ (fun _ ↦ Iff.rfl) _ _ fun l ↦ by
      have hl_le := Nat.le_of_lt_succ l.isLt
      rw [hA'_val hl_le, Fin.eta, hA'_val ((Nat.sub_le _ _).trans hl_le)]
  rwa [hL, hR] at hbase

end ChainAvoidanceInequality

section ContainedPatternsCorrelation

/-- Product of `subseqAvoidsIndicator π v A` across all `v ∈ S_d` equals `1` iff `|A| < d`. -/
theorem prod_univ_pattern_subseqAvoidsIndicator {n d : ℕ} (π : Equiv.Perm (Fin n))
    (A : Finset (Fin n)) :
    (∏ v : Equiv.Perm (Fin d), subseqAvoidsIndicator π v A) = if A.card < d then 1 else 0 := by
  by_cases hA : A.card < d
  · rw [ite_eq_left hA]; exact Finset.prod_eq_one fun v _ ↦ by
      rw [subseqAvoidsIndicator_apply]; exact ite_eq_left (subseqAvoids_of_card_lt π v hA)
  · rw [ite_eq_right hA]
    obtain ⟨v, hv⟩ := exists_pattern_not_subseqAvoids_of_le_card π (Nat.le_of_not_lt hA)
    exact Finset.prod_eq_zero (Finset.mem_univ v)
      (by rw [subseqAvoidsIndicator_apply]; exact ite_eq_right hv)

/-- Weight-function form of the correlation bound over contained patterns `C_d(π)`. -/
theorem prod_containedPatterns_avoidingSubsetsMass_le {n d : ℕ} {μ : Finset (Fin n) → ℝ}
    (hμ : ProbabilityTheory.IsLogSupermodular μ) (hsum : ∑ A : Finset (Fin n), μ A = 1)
    (π : Equiv.Perm (Fin n)) :
    ∏ v ∈ containedPatterns d π, avoidingSubsetsMass μ (occSets π v) ≤
      ∑ A : Finset (Fin n) with A.card < d, μ A := by
  have hfkg := fkg_prod_sum_le_of_antitone hμ hsum Finset.univ
    (fun v : Equiv.Perm (Fin d) ↦ subseqAvoidsIndicator π v)
    (fun v _ ↦ antitone_subseqAvoidsIndicator π v) (fun v _ A ↦ subseqAvoidsIndicator_nonneg π v A)
  have hlhs : ∏ v : Equiv.Perm (Fin d), ∑ A : Finset (Fin n), μ A * subseqAvoidsIndicator π v A =
      ∏ v ∈ containedPatterns d π, avoidingSubsetsMass μ (occSets π v) := by
    rw [Finset.prod_congr rfl fun v _ ↦ sum_mul_subseqAvoidsIndicator_eq_avoidingSubsetsMass μ π v]
    refine (Finset.prod_subset (Finset.subset_univ _) fun v _ hv ↦ ?_).symm
    rw [mem_containedPatterns_iff, not_containsPerm_iff_avoidsPerm, avoidsPerm_iff] at hv
    rw [hv, avoidingSubsetsMass_empty, hsum]
  have hrhs : ∑ A : Finset (Fin n), μ A * ∏ v : Equiv.Perm (Fin d), subseqAvoidsIndicator π v A =
      ∑ A : Finset (Fin n) with A.card < d, μ A := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [prod_univ_pattern_subseqAvoidsIndicator]; split_ifs <;> simp
  rwa [hlhs, hrhs] at hfkg

/-- `PMF` form of the correlation bound over contained patterns `C_d(π)`. -/
theorem prod_containedPatterns_avoidingSubsetsPMFMass_le {n d : ℕ}
    (μ : PMF (Finset (Fin n)))
    (hμ : ProbabilityTheory.IsLogSupermodular (fun A ↦ (μ A).toReal))
    (π : Equiv.Perm (Fin n)) :
    ∏ v ∈ containedPatterns d π, avoidingSubsetsPMFMass μ (occSets π v) ≤
      ∑ A : Finset (Fin n) with A.card < d, (μ A).toReal :=
  prod_containedPatterns_avoidingSubsetsMass_le hμ (sum_toReal_pmf μ) π

/-- `MeasureTheory.Measure` form of the correlation bound over contained patterns `C_d(π)`. -/
theorem prod_containedPatterns_avoidingSubsetsMeasure_le {n d : ℕ}
    [MeasurableSpace (Finset (Fin n))] [MeasurableSingletonClass (Finset (Fin n))]
    (μ : MeasureTheory.Measure (Finset (Fin n))) [MeasureTheory.IsProbabilityMeasure μ]
    (hμ : ProbabilityTheory.IsLogSupermodular (fun A ↦ μ.real {A}))
    (π : Equiv.Perm (Fin n)) :
    ∏ v ∈ containedPatterns d π, μ.real {A : Finset (Fin n) | ∀ B ∈ occSets π v, ¬ B ⊆ A} ≤
      ∑ A : Finset (Fin n) with A.card < d, μ.real {A} := by
  have hsum : ∑ A : Finset (Fin n), μ.real {A} = 1 := by
    rw [MeasureTheory.sum_measureReal_singleton, Finset.coe_univ, MeasureTheory.probReal_univ]
  simpa only [avoidingSubsetsMass_measureReal_eq] using
    prod_containedPatterns_avoidingSubsetsMass_le (d := d) hμ hsum π

end ContainedPatternsCorrelation

section ConcreteWitnesses

/-- Joint intended-domain non-vacuity witness on `bernoulliSubsetPMF 4 (1 / 2)` with `π = 1324`
and `v = 21`: log-supermodularity holds, `c_2(1324) = 2`, both left-hand products are strictly
positive, and the right-hand tail mass equals `5 / 16 < 1`. -/
theorem exists_nontrivial_bernoulli_witness_thm12a_and_lemma31 :
    ∃ (μ : PMF (Finset (Fin 4))) (π : Equiv.Perm (Fin 4)) (v : Equiv.Perm (Fin 2)),
      ProbabilityTheory.IsLogSupermodular (fun A ↦ (μ A).toReal) ∧
      (containedPatterns 2 π).card = 2 ∧
      0 < ∏ w ∈ containedPatterns 2 π, avoidingSubsetsPMFMass μ (occSets π w) ∧
      0 < ∏ r ∈ Finset.Icc 1 (Nat.choose 4 2),
        ∏ ℬ ∈ ((Finset.univ : Finset (Fin 4)).powersetCard 2).powersetCard r,
          avoidingSubsetsPMFMass μ ℬ ^ cardPermsWithOccSet 4 v ℬ ∧
      (∑ A : Finset (Fin 4) with A.card < 2, (μ A).toReal) = 5 / 16 ∧
      (∑ A : Finset (Fin 4) with A.card < 2, (μ A).toReal) < 1 := by
  have hp0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  let μ := bernoulliSubsetPMF 4 (1 / 2) hp0 hp1
  have hμ_apply : ∀ A : Finset (Fin 4), (μ A).toReal = (1 / 16 : ℝ) := fun A ↦ by
    rw [toReal_bernoulliSubsetPMF_half_apply 4 hp0 hp1 A]; norm_num
  have hpos_of_nonempty : ∀ ℬ : Finset (Finset (Fin 4)), (∀ B ∈ ℬ, B.Nonempty) →
      0 < avoidingSubsetsPMFMass μ ℬ := fun ℬ hℬ ↦
    (by rw [hμ_apply]; norm_num : (0 : ℝ) < (μ ∅).toReal).trans_le
      (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun B hB hsub ↦ (hℬ B hB).ne_empty (Finset.subset_empty.mp hsub)⟩))
  have hrhs : (∑ A : Finset (Fin 4) with A.card < 2, (μ A).toReal) = 5 / 16 := by
    rw [Finset.sum_congr rfl fun A _ ↦ hμ_apply A, Finset.sum_const,
      (by decide : ((Finset.univ : Finset (Finset (Fin 4))).filter (fun A ↦ A.card < 2)).card =
        5), nsmul_eq_mul]; norm_num
  refine ⟨μ, perm1324, perm21, isLogSupermodular_bernoulliSubsetPMF hp0 hp1, by decide,
    Finset.prod_pos (fun w _ ↦ hpos_of_nonempty (occSets perm1324 w) fun B hB ↦
      Finset.card_pos.mp (by rw [card_of_mem_occSets hB]; norm_num)),
    Finset.prod_pos (fun r _ ↦ Finset.prod_pos fun ℬ hℬ ↦ pow_pos
      (hpos_of_nonempty ℬ fun B hB ↦ Finset.card_pos.mp (by
        rw [(Finset.mem_powersetCard.mp ((Finset.mem_powersetCard.mp hℬ).1 hB)).2]; norm_num)) _),
    hrhs, by rw [hrhs]; norm_num⟩

/-- Joint intended-domain non-vacuity witness on `perm143265` and `exampleChain143265` with the
uniform `PMF` on the chain and `x l = 1 / l` for `l ∈ [2, 6]`, verifying all chain-inequality
hypotheses and showing the `l = 2` exponent `f_0^{21 | 1}(S_6)` is strictly positive. -/
theorem exists_nontrivial_chain_witness_thm12b :
    ∃ (A : ℕ → Finset (Fin 6)) (μ : PMF (Finset (Fin 6)))
      (v : Equiv.Perm (Fin 6)) (x : ℕ → ℝ),
      IsSubsetChain 6 A ∧ (∀ S ∈ μ.support, ∃ i ≤ 6, S = A i) ∧
      (∀ l ∈ Finset.Icc 2 6, 0 < x l) ∧ AntitoneOn x (Set.Icc 2 6) ∧
      (∀ l ∈ Finset.Icc 2 6, x l < 1) ∧
      (∃ l ∈ Finset.Icc 2 6,
        0 < cardPermsAvoidsContaining 6 (redSubperm v (A l)) (redSubperm v (A (l - 1)))) ∧
      (∏ i ∈ Finset.Icc 2 6,
        ((∑ l ∈ Finset.range i, (μ (A l)).toReal) +
          ∑ l ∈ Finset.Icc i 6, x l * (μ (A l)).toReal) ^
            cardPermsAvoidsContaining 6 (redSubperm v (A i)) (redSubperm v (A (i - 1))) ≤
        ∑ i ∈ Finset.Iic 6, (μ (A i)).toReal *
          ∏ l ∈ Finset.Icc 2 i,
            x l ^ cardPermsAvoidsContaining 6 (redSubperm v (A l)) (redSubperm v (A (l - 1)))) := by
  let u7 : PMF (Fin 7) := PMF.ofFintype (fun _ : Fin 7 ↦ (7 : ENNReal)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))
  let μ : PMF (Finset (Fin 6)) := u7.map (fun i : Fin 7 ↦ exampleChain143265 i.val)
  let x : ℕ → ℝ := fun l ↦ (1 : ℝ) / (l : ℝ)
  have hsupp : ∀ S ∈ μ.support, ∃ i ≤ 6, S = exampleChain143265 i := fun S hS ↦ by
    rw [PMF.support_map] at hS; rcases hS with ⟨i, _, rfl⟩
    exact ⟨i.val, Nat.le_of_lt_succ i.isLt, rfl⟩
  have hx_pos : ∀ l ∈ Finset.Icc 2 6, 0 < x l := fun l hl ↦ by
    have := (Finset.mem_Icc.mp hl).1; exact one_div_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hx_anti : AntitoneOn x (Set.Icc 2 6) := fun a ha b _ hab ↦ by
    have := (Set.mem_Icc.mp ha).1
    exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hab)
  have hx_lt : ∀ l ∈ Finset.Icc 2 6, x l < 1 := fun l hl ↦ by
    have := (Finset.mem_Icc.mp hl).1
    have hgt : (1 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 1 < l)
    exact (div_lt_one (zero_lt_one.trans hgt)).mpr hgt
  have hcard_pos : 0 < cardPermsAvoidsContaining 6
      (redSubperm perm143265 (exampleChain143265 2))
      (redSubperm perm143265 (exampleChain143265 1)) := by
    rw [cardPermsAvoidsContaining_def, Finset.card_pos]
    refine ⟨(1 : Equiv.Perm (Fin 6)), mem_permsAvoidsContaining_iff.mpr ⟨?_, ?_⟩⟩
    · rw [← not_containsPerm_iff_avoidsPerm]; intro hcont
      rcases (containsPerm_iff_exists_orderEmbedding _ _).mp hcont with ⟨e, he⟩
      have hcard2 : (exampleChain143265 2).card = 2 := by decide
      exact (by decide : ¬ (redSubperm perm143265 (exampleChain143265 2) ⟨0, by decide⟩ <
        redSubperm perm143265 (exampleChain143265 2) ⟨1, by decide⟩))
        ((he ⟨0, by omega⟩ ⟨1, by omega⟩).mp (e.lt_iff_lt.mpr (by simp)))
    · refine ⟨{0}, mem_occSets_iff_isOrderIsomorphic.mpr ⟨by decide, fun p q ↦ ?_⟩⟩
      have hcard1 : (exampleChain143265 1).card = 1 := by decide
      have hpq : p = q := Fin.ext (by omega); subst hpq; simp
  refine ⟨exampleChain143265, μ, perm143265, x, isSubsetChain_exampleChain143265, hsupp,
    hx_pos, hx_anti, hx_lt, ⟨2, by decide, hcard_pos⟩,
    prod_chain_avoiding_pow_le_of_pmf isSubsetChain_exampleChain143265 μ hsupp perm143265
      hx_pos hx_anti hx_lt⟩

end ConcreteWitnesses

end Papers.arxiv_2210_12844
