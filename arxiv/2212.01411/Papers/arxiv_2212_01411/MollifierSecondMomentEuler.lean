module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Asher Roberts, "The Multivariate Rate of Convergence for Selberg's Central Limit Theorem",
arXiv:2212.01411 (Ann. Appl. Probab., 2024), https://arxiv.org/abs/2212.01411
(DOI: https://doi.org/10.1214/23-aap2042). Original paper copyright (c) 2024 Asher Roberts,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2212_01411.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Squarefree
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

/-!
# Euler-Product Tail and Two-Stage Combinatorics for the Mollifier Second Moment

This module proves the prime-subset combinatorics, Rankin's trick powerset truncation bounds, and
Abel-summation Euler-product tail estimate required for Lemma 2 of
Asher Roberts (`arXiv:2212.01411`).

## Main declarations

- `SelbergCLT.abs_sum_filter_powerset_sub_prod_le`: Rankin-trick truncation bound on powerset
  double sums over bounded prime-cardinality subsets.
- `SelbergCLT.sum_mollifierSupport_factor`: two-stage multiplicative factorization over
  `mollifierSupport1` and `mollifierSupport2`.
- `SelbergCLT.sum_support_image_eq_powerset`: conversion of squarefree support double sums into
  truncated powerset double sums.
- `SelbergCLT.eventually_norm_zeta_mul_prod_sub_one_le`: Euler-product tail bound
  `ζ(2σ₀) ∏_{p ≤ X} (1 - p^{-2σ₀}) = 1 + O((log log T)^{-2K/K'})`.

## Source correspondence

- Proof of Lemma 2, equations `\eqref{eq:zetasummandfactored}`–
  `\eqref{eq:zetaproductparts}`.

## Formalization Notes

None.
-/

public section

open Complex Filter Finset MeasureTheory Real Set
open scoped BigOperators Topology

namespace Papers.arxiv_2212_01411

namespace SelbergCLT

noncomputable section

private lemma tendsto_log_log_atTop :
    Tendsto (fun T : ℝ ↦ Real.log (Real.log T)) atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

private lemma tendsto_log_log_log_atTop :
    Tendsto (fun T : ℝ ↦ Real.log (Real.log (Real.log T))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_log_atTop

/-! ### Section 1: Prime-subset combinatorics, two-stage factorization, and Rankin's trick -/

private lemma moebius_prod_prime (A : Finset ℕ) (hA : ∀ p ∈ A, p.Prime) :
    ArithmeticFunction.moebius (∏ p ∈ A, p) = (-1 : ℤ) ^ A.card := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a A ha ih =>
    have ha_p : a.Prime := hA a (Finset.mem_insert_self _ _)
    have hA_p : ∀ p ∈ A, p.Prime := fun p hp ↦ hA p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ A, p) := Nat.Coprime.prod_right fun p hp ↦
      ha_p.coprime_iff_not_dvd.2 fun hdvd ↦ ha (by
        have heq := (Nat.prime_dvd_prime_iff_eq ha_p (hA_p p hp)).1 hdvd; rwa [heq])
    rw [Finset.prod_insert ha, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
      ArithmeticFunction.moebius_apply_prime ha_p, ih hA_p, Finset.card_insert_of_notMem ha,
      pow_succ']

private lemma prod_rpow_eq_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (α : ℝ) : (∏ i ∈ s, f i) ^ α = ∏ i ∈ s, f i ^ α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hf_s : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self _ _)) (Finset.prod_nonneg hf_s), ih hf_s]

private lemma gcd_prod_prime_eq {A B : Finset ℕ} (hA : ∀ p ∈ A, p.Prime)
    (hB : ∀ p ∈ B, p.Prime) : Nat.gcd (∏ p ∈ A, p) (∏ p ∈ B, p) = ∏ p ∈ A ∩ B, p := by
  set a := ∏ p ∈ A, p
  set b := ∏ p ∈ B, p
  have ha_pf : a.primeFactors = A := Nat.primeFactors_prod hA
  have hb_pf : b.primeFactors = B := Nat.primeFactors_prod hB
  have ha_ne : a ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp ↦ (hA p hp).ne_zero
  have hb_ne : b ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp ↦ (hB p hp).ne_zero
  have ha_sq : Squarefree a := by
    have h := Nat.squarefree_prod_primeFactors a
    rwa [ha_pf] at h
  have hg_sq : Squarefree (Nat.gcd a b) := ha_sq.squarefree_of_dvd (Nat.gcd_dvd_left a b)
  have hg_ne : Nat.gcd a b ≠ 0 := mt Nat.gcd_eq_zero_iff.1 (fun h ↦ ha_ne h.1)
  have hg_pf : (Nat.gcd a b).primeFactors = A ∩ B := by
    ext p
    simp only [Nat.mem_primeFactors, ne_eq, hg_ne, not_false_eq_true, and_true, Nat.dvd_gcd_iff,
      Finset.mem_inter]
    refine ⟨fun ⟨hp, hpa, hpb⟩ ↦ ⟨ha_pf ▸ Nat.mem_primeFactors.2 ⟨hp, hpa, ha_ne⟩,
      hb_pf ▸ Nat.mem_primeFactors.2 ⟨hp, hpb, hb_ne⟩⟩, fun ⟨hpA, hpB⟩ ↦
      ⟨hA p hpA, (Nat.mem_primeFactors.1 (ha_pf ▸ hpA)).2.1,
        (Nat.mem_primeFactors.1 (hb_pf ▸ hpB)).2.1⟩⟩
  rw [← Nat.prod_primeFactors_of_squarefree hg_sq, hg_pf]

private lemma prod_filter_split {P : Finset ℕ} {A B : Finset ℕ} (hA : A ∈ P.powerset)
    (hB : B ∈ P.powerset) (g₁ g₂ g₃ : ℕ → ℝ) :
    (∏ p ∈ A, g₁ p) * (∏ p ∈ B, g₂ p) * (∏ p ∈ A ∩ B, g₃ p) =
      ∏ q ∈ P,
        (if q ∈ A then g₁ q else 1) * (if q ∈ B then g₂ q else 1) *
          (if q ∈ A ∩ B then g₃ q else 1) := by
  have hAP : A ⊆ P := Finset.mem_powerset.1 hA
  have hBP : B ⊆ P := Finset.mem_powerset.1 hB
  have hABP : A ∩ B ⊆ P := Finset.inter_subset_left.trans hAP
  have fA : (∏ q ∈ P, if q ∈ A then g₁ q else 1) = ∏ p ∈ A, g₁ p := by
    rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hAP]
  have fB : (∏ q ∈ P, if q ∈ B then g₂ q else 1) = ∏ p ∈ B, g₂ p := by
    rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hBP]
  have fAB : (∏ q ∈ P, if q ∈ A ∩ B then g₃ q else 1) = ∏ p ∈ A ∩ B, g₃ p := by
    rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hABP]
  rw [← fA, ← fB, ← fAB, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]

private lemma sum_powerset_prod_eq_prod (P : Finset ℕ) (f : ℕ → Bool → Bool → ℝ) :
    ∑ A ∈ P.powerset, ∑ B ∈ P.powerset,
        ∏ q ∈ P, f q (decide (q ∈ A)) (decide (q ∈ B)) =
      ∏ q ∈ P, (f q false false + f q true false + f q false true + f q true true) := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert a P ha ih =>
    have hinj : ∀ A₁ ∈ P.powerset, ∀ A₂ ∈ P.powerset,
        insert a A₁ = insert a A₂ → A₁ = A₂ := fun A₁ h₁ A₂ h₂ heq ↦ by
      ext x; by_cases hxa : x = a
      · subst hxa
        exact iff_of_false (fun h ↦ ha (Finset.mem_powerset.1 h₁ h))
          (fun h ↦ ha (Finset.mem_powerset.1 h₂ h))
      · simpa [hxa] using Finset.ext_iff.1 heq x
    have hdisj : Disjoint P.powerset (P.powerset.image (insert a)) :=
      Finset.disjoint_left.2 fun A hA hAi ↦ by
        rcases Finset.mem_image.1 hAi with ⟨A₀, _, rfl⟩
        exact ha (Finset.mem_powerset.1 hA (Finset.mem_insert_self a A₀))
    have houter (G : Finset ℕ → ℝ) :
        ∑ A ∈ (insert a P).powerset, G A =
          (∑ A ∈ P.powerset, G A) + (∑ A ∈ P.powerset, G (insert a A)) := by
      rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj]
    have hstep (b₁ b₂ : Bool) :
        ∑ A ∈ P.powerset, ∑ B ∈ P.powerset,
            ∏ q ∈ insert a P,
              f q (decide (q ∈ if b₁ then insert a A else A))
                (decide (q ∈ if b₂ then insert a B else B)) =
          f a b₁ b₂ * ∑ A ∈ P.powerset, ∑ B ∈ P.powerset,
            ∏ q ∈ P, f q (decide (q ∈ A)) (decide (q ∈ B)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun A hA ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun B hB ↦ ?_
      rw [Finset.prod_insert ha]
      have haA : a ∉ A := fun h ↦ ha (Finset.mem_powerset.1 hA h)
      have haB : a ∉ B := fun h ↦ ha (Finset.mem_powerset.1 hB h)
      congr 1
      · cases b₁ <;> cases b₂ <;> simp [haA, haB]
      · refine Finset.prod_congr rfl fun q hq ↦ ?_
        have hqa : q ≠ a := fun h ↦ ha (h ▸ hq)
        cases b₁ <;> cases b₂ <;> simp [hqa]
    rw [houter]; simp_rw [houter, Finset.sum_add_distrib]
    have s00 := hstep false false; have s10 := hstep true false
    have s01 := hstep false true; have s11 := hstep true true
    simp only [Bool.false_eq_true, ↓reduceIte] at s00 s10 s01 s11
    rw [s00, s10, s01, s11, ih, Finset.prod_insert ha]; ring

private lemma sum_powerset_diff_prod_le (P : Finset ℕ) (F : Finset (Finset ℕ))
    (_hF : F ⊆ P.powerset) (L : ℝ) (hL : ∀ A ∈ P.powerset \ F, L < (A.card : ℝ))
    (w : ℕ → Bool → Bool → ℝ) (hw_nn : ∀ q b₁ b₂, 0 ≤ w q b₁ b₂)
    (hw00 : ∀ q, w q false false = 1) :
    ∑ A ∈ P.powerset \ F, ∑ B ∈ P.powerset, ∏ q ∈ P, w q (decide (q ∈ A)) (decide (q ∈ B)) ≤
      Real.exp (-L) * ∏ q ∈ P,
        (1 + Real.exp 1 * w q true false + w q false true + Real.exp 1 * w q true true) := by
  let fl : ℕ → Bool → Bool → ℝ := fun q b₁ b₂ ↦ (if b₁ then Real.exp 1 else 1) * w q b₁ b₂
  have hterm : ∀ A ∈ P.powerset \ F, ∀ B ∈ P.powerset,
      ∏ q ∈ P, w q (decide (q ∈ A)) (decide (q ∈ B)) ≤
        Real.exp (-L) * ∏ q ∈ P, fl q (decide (q ∈ A)) (decide (q ∈ B)) := fun A hA _ _ ↦ by
    have hLA : L < (A.card : ℝ) := hL A hA
    have hexp1 : 1 ≤ Real.exp (-L) * Real.exp (A.card : ℝ) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]; linarith
    have hAP : A ⊆ P := Finset.mem_powerset.1 (Finset.sdiff_subset hA)
    have hcard : Real.exp (A.card : ℝ) = ∏ q ∈ P, (if q ∈ A then Real.exp 1 else 1) := by
      rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hAP,
        Finset.prod_const, ← Real.exp_nsmul, nsmul_eq_mul, mul_one]
    calc ∏ q ∈ P, w q (decide (q ∈ A)) (decide (q ∈ _))
        ≤ (Real.exp (-L) * Real.exp (A.card : ℝ)) *
            ∏ q ∈ P, w q (decide (q ∈ A)) (decide (q ∈ _)) :=
          le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ ↦ hw_nn _ _ _) hexp1
      _ = Real.exp (-L) * ∏ q ∈ P, fl q (decide (q ∈ A)) (decide (q ∈ _)) := by
          rw [mul_assoc, hcard, ← Finset.prod_mul_distrib]
          refine congrArg (Real.exp (-L) * ·) (Finset.prod_congr rfl fun q _ ↦ ?_)
          dsimp only [fl]; by_cases h1 : q ∈ A <;> simp [h1]
  calc ∑ A ∈ P.powerset \ F, ∑ B ∈ P.powerset, ∏ q ∈ P, w q (decide (q ∈ A)) (decide (q ∈ B))
      ≤ ∑ A ∈ P.powerset \ F, ∑ B ∈ P.powerset,
          Real.exp (-L) * ∏ q ∈ P, fl q (decide (q ∈ A)) (decide (q ∈ B)) :=
        Finset.sum_le_sum fun A hA ↦ Finset.sum_le_sum fun B hB ↦ hterm A hA B hB
    _ ≤ ∑ A ∈ P.powerset, ∑ B ∈ P.powerset,
          Real.exp (-L) * ∏ q ∈ P, fl q (decide (q ∈ A)) (decide (q ∈ B)) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.exp_pos _).le
            (Finset.prod_nonneg fun q _ ↦ by
              dsimp only [fl]
              exact mul_nonneg (by split_ifs <;> positivity) (hw_nn q _ _))
    _ = Real.exp (-L) * ∑ A ∈ P.powerset, ∑ B ∈ P.powerset,
          ∏ q ∈ P, fl q (decide (q ∈ A)) (decide (q ∈ B)) := by
        simp_rw [← Finset.mul_sum]
    _ = Real.exp (-L) * ∏ q ∈ P,
          (1 + Real.exp 1 * w q true false + w q false true + Real.exp 1 * w q true true) := by
        rw [sum_powerset_prod_eq_prod]
        refine congrArg (Real.exp (-L) * ·) (Finset.prod_congr rfl fun q _ ↦ ?_)
        simp [fl, hw00 q]

/-- Rankin-trick bound comparing a powerset double sum truncated at prime cardinality `≤ L` against
the full Euler product `∏_{p ∈ P} (1 + g₁ p + g₂ p + g₁ p g₂ p g₃ p)`. -/
theorem abs_sum_filter_powerset_sub_prod_le {P : Finset ℕ} (L : ℝ) (g₁ g₂ g₃ : ℕ → ℝ)
    (hg₁ : ∀ p ∈ P, |g₁ p| ≤ 1 / (p : ℝ)) (hg₂ : ∀ p ∈ P, |g₂ p| ≤ 1 / (p : ℝ))
    (hg₃ : ∀ p ∈ P, |g₁ p * g₂ p * g₃ p| ≤ 1 / (p : ℝ)) :
    let F := P.powerset.filter (fun A ↦ (A.card : ℝ) ≤ L)
    |∑ A ∈ F, ∑ B ∈ F, (∏ p ∈ A, g₁ p) * (∏ p ∈ B, g₂ p) * (∏ p ∈ A ∩ B, g₃ p) -
        ∏ p ∈ P, (1 + g₁ p + g₂ p + g₁ p * g₂ p * g₃ p)| ≤
      2 * Real.exp (-L) * Real.exp ((2 * Real.exp 1 + 1) * ∑ p ∈ P, (1 : ℝ) / p) := by
  intro F
  let term : Finset ℕ → Finset ℕ → ℝ := fun A B ↦
    (∏ p ∈ A, g₁ p) * (∏ p ∈ B, g₂ p) * (∏ p ∈ A ∩ B, g₃ p)
  let f : ℕ → Bool → Bool → ℝ := fun q b₁ b₂ ↦
    (if b₁ then g₁ q else 1) * (if b₂ then g₂ q else 1) * (if b₁ && b₂ then g₃ q else 1)
  have hterm_eq : ∀ A ∈ P.powerset, ∀ B ∈ P.powerset,
      term A B = ∏ q ∈ P, f q (decide (q ∈ A)) (decide (q ∈ B)) := fun A hA B hB ↦ by
    dsimp only [term, f]; rw [prod_filter_split hA hB g₁ g₂ g₃]
    exact Finset.prod_congr rfl fun q _ ↦ by
      by_cases h1 : q ∈ A <;> by_cases h2 : q ∈ B <;> simp [h1, h2]
  have hfull : ∑ A ∈ P.powerset, ∑ B ∈ P.powerset, term A B =
      ∏ p ∈ P, (1 + g₁ p + g₂ p + g₁ p * g₂ p * g₃ p) := by
    rw [Finset.sum_congr rfl fun A hA ↦ Finset.sum_congr rfl fun B hB ↦ hterm_eq A hA B hB,
      sum_powerset_prod_eq_prod]
    exact Finset.prod_congr rfl fun p _ ↦ by simp [f]
  rw [← hfull]
  have hdiff : ∑ A ∈ F, ∑ B ∈ F, term A B - ∑ A ∈ P.powerset, ∑ B ∈ P.powerset, term A B =
      -(∑ p ∈ (P.powerset ×ˢ P.powerset) \ (F ×ˢ F), term p.1 p.2) := by
    have hsub : F ×ˢ F ⊆ P.powerset ×ˢ P.powerset :=
      Finset.product_subset_product (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [← Finset.sum_product' F F term, ← Finset.sum_product' P.powerset P.powerset term,
      ← Finset.sum_sdiff hsub]
    ring
  rw [hdiff, abs_neg]
  have hsdiff_sub : (P.powerset ×ˢ P.powerset) \ (F ×ˢ F) ⊆
      ((P.powerset \ F) ×ˢ P.powerset) ∪ (P.powerset ×ˢ (P.powerset \ F)) := by
    rintro ⟨A, B⟩ hmem
    rw [Finset.mem_sdiff, Finset.mem_product, Finset.mem_product, not_and_or] at hmem
    rcases hmem.2 with hA | hB
    · exact Finset.mem_union_left _
        (Finset.mem_product.2 ⟨Finset.mem_sdiff.2 ⟨hmem.1.1, hA⟩, hmem.1.2⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_product.2 ⟨hmem.1.1, Finset.mem_sdiff.2 ⟨hmem.1.2, hB⟩⟩)
  have hsum_split :
      |∑ p ∈ (P.powerset ×ˢ P.powerset) \ (F ×ˢ F), term p.1 p.2| ≤
        (∑ A ∈ P.powerset \ F, ∑ B ∈ P.powerset, |term A B|) +
          (∑ B ∈ P.powerset \ F, ∑ A ∈ P.powerset, |term A B|) := by
    let S₁ := (P.powerset \ F) ×ˢ P.powerset
    let S₂ := P.powerset ×ˢ (P.powerset \ F)
    have hdisj : Disjoint S₁ (S₂ \ S₁) := Finset.disjoint_left.2 fun x hx₁ hx₂ ↦
      (Finset.mem_sdiff.1 hx₂).2 hx₁
    have h1 : ∑ p ∈ S₁ ∪ S₂, |term p.1 p.2| ≤
        (∑ p ∈ S₁, |term p.1 p.2|) + (∑ p ∈ S₂, |term p.1 p.2|) := by
      calc ∑ p ∈ S₁ ∪ S₂, |term p.1 p.2|
          = ∑ p ∈ S₁ ∪ (S₂ \ S₁), |term p.1 p.2| := by rw [Finset.union_sdiff_self_eq_union]
        _ = (∑ p ∈ S₁, |term p.1 p.2|) + (∑ p ∈ S₂ \ S₁, |term p.1 p.2|) :=
            Finset.sum_union hdisj
        _ ≤ _ := add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
              fun _ _ _ ↦ abs_nonneg _)
    calc |∑ p ∈ (P.powerset ×ˢ P.powerset) \ (F ×ˢ F), term p.1 p.2|
        ≤ ∑ p ∈ (P.powerset ×ˢ P.powerset) \ (F ×ˢ F), |term p.1 p.2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ S₁ ∪ S₂, |term p.1 p.2| :=
          Finset.sum_le_sum_of_subset_of_nonneg hsdiff_sub fun _ _ _ ↦ abs_nonneg _
      _ ≤ (∑ p ∈ S₁, |term p.1 p.2|) + (∑ p ∈ S₂, |term p.1 p.2|) := h1
      _ = _ := by
          rw [Finset.sum_product' (f := fun A B ↦ |term A B|),
            Finset.sum_product' (f := fun A B ↦ |term A B|), Finset.sum_comm (s := P.powerset)]
  have habs_eq : ∀ A ∈ P.powerset, ∀ B ∈ P.powerset,
      |term A B| = ∏ q ∈ P, |f q (decide (q ∈ A)) (decide (q ∈ B))| := fun A hA B hB ↦ by
    rw [hterm_eq A hA B hB, Finset.abs_prod]
  have hL : ∀ A ∈ P.powerset \ F, L < (A.card : ℝ) := fun A hA ↦ by
    by_contra hle; push Not at hle
    exact (Finset.mem_sdiff.1 hA).2 (Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hA).1, hle⟩)
  have hprod_exp (c : ℕ → ℝ) (hc_le : ∀ p ∈ P, c p ≤ (2 * Real.exp 1 + 1) / (p : ℝ))
      (hc_nn : ∀ p ∈ P, 0 ≤ c p) :
      ∏ p ∈ P, (1 + c p) ≤ Real.exp ((2 * Real.exp 1 + 1) * ∑ p ∈ P, (1 : ℝ) / p) := by
    calc ∏ p ∈ P, (1 + c p)
        ≤ ∏ p ∈ P, Real.exp (c p) := Finset.prod_le_prod₀ (fun p hp ↦ by linarith [hc_nn p hp])
            fun p _ ↦ (Real.add_one_le_exp (c p)).trans_eq' (by ring)
      _ = Real.exp (∑ p ∈ P, c p) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (∑ p ∈ P, (2 * Real.exp 1 + 1) / (p : ℝ)) :=
          Real.exp_le_exp.2 (Finset.sum_le_sum hc_le)
      _ = Real.exp ((2 * Real.exp 1 + 1) * ∑ p ∈ P, (1 : ℝ) / p) := by
          congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring
  have hbd1 : ∑ A ∈ P.powerset \ F, ∑ B ∈ P.powerset, |term A B| ≤
      Real.exp (-L) * Real.exp ((2 * Real.exp 1 + 1) * ∑ p ∈ P, (1 : ℝ) / p) := by
    rw [Finset.sum_congr rfl fun A hA ↦ Finset.sum_congr rfl fun B hB ↦
      habs_eq A (Finset.sdiff_subset hA) B hB]
    refine (sum_powerset_diff_prod_le P F (Finset.filter_subset _ _) L hL
      (fun q b₁ b₂ ↦ |f q b₁ b₂|) (fun _ _ _ ↦ abs_nonneg _)
      (fun q ↦ by simp [f])).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have hrew : ∏ q ∈ P, (1 + Real.exp 1 * |f q true false| + |f q false true| +
          Real.exp 1 * |f q true true|) =
        ∏ q ∈ P, (1 + (Real.exp 1 * |g₁ q| + |g₂ q| + Real.exp 1 * |g₁ q * g₂ q * g₃ q|)) :=
      Finset.prod_congr rfl fun q _ ↦ by simp [f]; ring
    rw [hrew]
    refine hprod_exp _ (fun p hp ↦ ?_) (fun p _ ↦ by positivity)
    have h1 := hg₁ p hp; have h2 := hg₂ p hp; have h3 := hg₃ p hp
    have he : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    calc Real.exp 1 * |g₁ p| + |g₂ p| + Real.exp 1 * |g₁ p * g₂ p * g₃ p|
        ≤ Real.exp 1 * (1 / (p : ℝ)) + (1 / (p : ℝ)) + Real.exp 1 * (1 / (p : ℝ)) := by gcongr
      _ = (2 * Real.exp 1 + 1) / (p : ℝ) := by ring
  have hbd2 : ∑ B ∈ P.powerset \ F, ∑ A ∈ P.powerset, |term A B| ≤
      Real.exp (-L) * Real.exp ((2 * Real.exp 1 + 1) * ∑ p ∈ P, (1 : ℝ) / p) := by
    have hswap : ∀ B ∈ P.powerset \ F, ∀ A ∈ P.powerset,
        |term A B| = ∏ q ∈ P, |f q (decide (q ∈ A)) (decide (q ∈ B))| := fun B hB A hA ↦
      habs_eq A hA B (Finset.sdiff_subset hB)
    rw [Finset.sum_congr rfl fun B hB ↦ Finset.sum_congr rfl fun A hA ↦ hswap B hB A hA]
    refine (sum_powerset_diff_prod_le P F (Finset.filter_subset _ _) L hL
      (fun q b₁ b₂ ↦ |f q b₂ b₁|) (fun _ _ _ ↦ abs_nonneg _)
      (fun q ↦ by simp [f])).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have hrew : ∏ q ∈ P, (1 + Real.exp 1 * |f q false true| + |f q true false| +
          Real.exp 1 * |f q true true|) =
        ∏ q ∈ P, (1 + (Real.exp 1 * |g₂ q| + |g₁ q| + Real.exp 1 * |g₁ q * g₂ q * g₃ q|)) :=
      Finset.prod_congr rfl fun q _ ↦ by simp [f]; ring
    rw [hrew]
    refine hprod_exp _ (fun p hp ↦ ?_) (fun p _ ↦ by positivity)
    have h1 := hg₁ p hp; have h2 := hg₂ p hp; have h3 := hg₃ p hp
    have he : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    calc Real.exp 1 * |g₂ p| + |g₁ p| + Real.exp 1 * |g₁ p * g₂ p * g₃ p|
        ≤ Real.exp 1 * (1 / (p : ℝ)) + (1 / (p : ℝ)) + Real.exp 1 * (1 / (p : ℝ)) := by gcongr
      _ = (2 * Real.exp 1 + 1) / (p : ℝ) := by ring
  linarith

/-- Two-stage factorization of a bilinear sum over `mollifierSupport K' T` into the product of
bilinear sums over `mollifierSupport1 K' T` and `mollifierSupport2 K' T`. -/
theorem sum_mollifierSupport_factor {K' T : ℝ} (hY : 0 ≤ paramY K' T)
    (F : ℕ → ℕ → ℝ)
    (hcop : ∀ h₁ ∈ mollifierSupport1 K' T, ∀ h₂ ∈ mollifierSupport2 K' T,
      ∀ k₁ ∈ mollifierSupport1 K' T, ∀ k₂ ∈ mollifierSupport2 K' T,
      F (h₁ * h₂) (k₁ * k₂) = F h₁ k₁ * F h₂ k₂) :
    ∑ h ∈ mollifierSupport K' T, ∑ k ∈ mollifierSupport K' T, F h k =
      (∑ h₁ ∈ mollifierSupport1 K' T, ∑ k₁ ∈ mollifierSupport1 K' T, F h₁ k₁) *
        (∑ h₂ ∈ mollifierSupport2 K' T, ∑ k₂ ∈ mollifierSupport2 K' T, F h₂ k₂) := by
  have hinj : ∀ x ∈ mollifierSupport1 K' T ×ˢ mollifierSupport2 K' T,
      ∀ y ∈ mollifierSupport1 K' T ×ˢ mollifierSupport2 K' T, x.1 * x.2 = y.1 * y.2 → x = y := by
    rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
    rw [Finset.mem_product] at h₁ h₂; dsimp only at heq
    have ha_eq : a₁ = a₂ := Nat.dvd_antisymm
      ((coprime_of_mem_mollifierSupport hY h₁.1 h₂.2).dvd_of_dvd_mul_right ⟨b₁, heq.symm⟩)
      ((coprime_of_mem_mollifierSupport hY h₂.1 h₁.2).dvd_of_dvd_mul_right ⟨b₂, heq⟩)
    exact Prod.ext ha_eq (Nat.eq_of_mul_eq_mul_left
      (Nat.pos_of_ne_zero (mem_mollifierSupport1_iff.1 h₁.1).1.ne_zero) (ha_eq ▸ heq))
  rw [mollifierSupport_def, Finset.sum_image hinj,
    Finset.sum_product' (f := fun h₁ h₂ ↦ ∑ k ∈ _, F (h₁ * h₂) k)]
  simp_rw [Finset.sum_image hinj]
  have hinner : ∀ h₁ h₂,
      ∑ x ∈ mollifierSupport1 K' T ×ˢ mollifierSupport2 K' T, F (h₁ * h₂) (x.1 * x.2) =
        ∑ k₁ ∈ mollifierSupport1 K' T, ∑ k₂ ∈ mollifierSupport2 K' T, F (h₁ * h₂) (k₁ * k₂) :=
    fun h₁ h₂ ↦ Finset.sum_product' (mollifierSupport1 K' T) (mollifierSupport2 K' T)
      (fun k₁ k₂ ↦ F (h₁ * h₂) (k₁ * k₂))
  simp_rw [hinner]
  calc ∑ h₁ ∈ mollifierSupport1 K' T, ∑ h₂ ∈ mollifierSupport2 K' T,
        ∑ k₁ ∈ mollifierSupport1 K' T, ∑ k₂ ∈ mollifierSupport2 K' T, F (h₁ * h₂) (k₁ * k₂)
      = ∑ h₁ ∈ mollifierSupport1 K' T, ∑ h₂ ∈ mollifierSupport2 K' T,
          ∑ k₁ ∈ mollifierSupport1 K' T, ∑ k₂ ∈ mollifierSupport2 K' T, F h₁ k₁ * F h₂ k₂ :=
        Finset.sum_congr rfl fun h₁ hh₁ ↦ Finset.sum_congr rfl fun h₂ hh₂ ↦
          Finset.sum_congr rfl fun k₁ hk₁ ↦ Finset.sum_congr rfl fun k₂ hk₂ ↦
          hcop h₁ hh₁ h₂ hh₂ k₁ hk₁ k₂ hk₂
    _ = ∑ h₁ ∈ mollifierSupport1 K' T, ∑ k₁ ∈ mollifierSupport1 K' T,
          F h₁ k₁ * ∑ h₂ ∈ mollifierSupport2 K' T, ∑ k₂ ∈ mollifierSupport2 K' T, F h₂ k₂ := by
        refine Finset.sum_congr rfl fun h₁ _ ↦ ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k₁ _ ↦ by simp_rw [← Finset.mul_sum]
    _ = _ := by simp_rw [← Finset.sum_mul]

/-- Rewrite a squarefree prime-subset double sum of Möbius-weighted gcd ratios as a powerset double
sum over subsets `A, B ⊆ P` with `A.card ≤ L, B.card ≤ L`. -/
theorem sum_support_image_eq_powerset {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (L α β : ℝ) :
    let F := P.powerset.filter (fun A ↦ (A.card : ℝ) ≤ L)
    let S := F.image (fun A ↦ ∏ p ∈ A, p)
    ∑ h ∈ S, ∑ k ∈ S,
        ((ArithmeticFunction.moebius h * ArithmeticFunction.moebius k : ℤ) : ℝ) *
          ((Nat.gcd h k : ℝ) ^ α / ((h * k : ℕ) : ℝ) ^ β) =
      ∑ A ∈ F, ∑ B ∈ F,
        (∏ p ∈ A, (-((p : ℝ) ^ (-β)))) * (∏ p ∈ B, (-((p : ℝ) ^ (-β)))) *
          (∏ p ∈ A ∩ B, (p : ℝ) ^ α) := by
  intro F S
  have hinj : ∀ A ∈ F, ∀ B ∈ F, (∏ p ∈ A, p) = (∏ p ∈ B, p) → A = B := fun A hA B hB heq ↦ by
    have hAP : ∀ p ∈ A, p.Prime := fun p hp ↦
      hP p (Finset.mem_powerset.1 (Finset.mem_filter.1 hA).1 hp)
    have hBP : ∀ p ∈ B, p.Prime := fun p hp ↦
      hP p (Finset.mem_powerset.1 (Finset.mem_filter.1 hB).1 hp)
    rw [← Nat.primeFactors_prod hAP, heq, Nat.primeFactors_prod hBP]
  rw [Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  rw [Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun B hB ↦ ?_
  have hAP : ∀ p ∈ A, p.Prime := fun p hp ↦
    hP p (Finset.mem_powerset.1 (Finset.mem_filter.1 hA).1 hp)
  have hBP : ∀ p ∈ B, p.Prime := fun p hp ↦
    hP p (Finset.mem_powerset.1 (Finset.mem_filter.1 hB).1 hp)
  rw [moebius_prod_prime A hAP, moebius_prod_prime B hBP, gcd_prod_prime_eq hAP hBP]
  push_cast
  have hpowA : (∏ p ∈ A, (p : ℝ)) ^ (-β) = ∏ p ∈ A, (p : ℝ) ^ (-β) :=
    prod_rpow_eq_finset_prod A (fun p ↦ (p : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _) (-β)
  have hpowB : (∏ p ∈ B, (p : ℝ)) ^ (-β) = ∏ p ∈ B, (p : ℝ) ^ (-β) :=
    prod_rpow_eq_finset_prod B (fun p ↦ (p : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _) (-β)
  have hpowAB : (∏ p ∈ A ∩ B, (p : ℝ)) ^ α = ∏ p ∈ A ∩ B, (p : ℝ) ^ α :=
    prod_rpow_eq_finset_prod (A ∩ B) (fun p ↦ (p : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _) α
  have ha_nn : 0 ≤ (∏ p ∈ A, (p : ℝ)) := Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hb_nn : 0 ≤ (∏ p ∈ B, (p : ℝ)) := Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
  rw [div_eq_mul_inv, ← Real.rpow_neg (mul_nonneg ha_nn hb_nn), Real.mul_rpow ha_nn hb_nn,
    hpowA, hpowB, hpowAB]
  have hnegA : (-1 : ℝ) ^ A.card * ∏ p ∈ A, (p : ℝ) ^ (-β) = ∏ p ∈ A, (-((p : ℝ) ^ (-β))) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p _ ↦ by ring
  have hnegB : (-1 : ℝ) ^ B.card * ∏ p ∈ B, (p : ℝ) ^ (-β) = ∏ p ∈ B, (-((p : ℝ) ^ (-β))) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p _ ↦ by ring
  rw [← hnegA, ← hnegB]; ring

/-! ### Section 2: Euler-product tail estimate -/

private lemma abel_sum_primes_rpow_neg_le {M N : ℕ} {s X : ℝ} (hM : 4 ≤ M) (hMN : M + 1 ≤ N)
    (hX_lt : X < (M + 1 : ℝ)) (hMX : (M : ℝ) ≤ X) (hs1 : 1 < s) (hs2 : s ≤ 2) :
    ∑ p ∈ Nat.primesBelow N \ Nat.primesBelow (M + 1), (p : ℝ) ^ (-s) ≤
      (4 * Real.log 4) * X ^ (1 - s) / ((s - 1) * Real.log X) +
        Real.log 4 * X ^ (1 - s) / Real.log X := by
  have hX4 : 4 ≤ X := le_trans (by exact_mod_cast hM) hMX
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  rcases eq_or_lt_of_le hMN with rfl | hlt
  · rw [Finset.sdiff_self, Finset.sum_empty]; positivity
  set K : ℕ := N - 1
  have hMK : M + 1 ≤ K := by omega
  have hK1 : 1 ≤ K := by omega
  have hset : Nat.primesBelow N \ Nat.primesBelow (M + 1) =
      (Finset.Icc (M + 1) K).filter Nat.Prime := by
    ext p; simp only [Nat.mem_primesBelow, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hpN, hp⟩, hnot⟩
      exact ⟨⟨by by_contra hle; push Not at hle; exact hnot ⟨hle, hp⟩, by omega⟩, hp⟩
    · rintro ⟨⟨hp1, hp2⟩, hp⟩; exact ⟨⟨by omega, hp⟩, fun h ↦ by omega⟩
  rw [hset]
  have htheta_diff : ∀ k : ℕ, 1 ≤ k →
      Chebyshev.theta (k : ℝ) - Chebyshev.theta ((k - 1 : ℕ) : ℝ) =
        if k.Prime then Real.log (k : ℝ) else 0 := fun k hk ↦ by
    rw [Chebyshev.theta, Chebyshev.theta, Nat.floor_natCast, Nat.floor_natCast]
    have hun : Finset.Ioc 0 k = insert k (Finset.Ioc 0 (k - 1)) := by
      ext m; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [hun, Finset.filter_insert]; split_ifs with hkp
    · rw [Finset.sum_insert (by simp)]; ring
    · ring
  have hle_log : ∑ p ∈ (Finset.Icc (M + 1) K).filter Nat.Prime, (p : ℝ) ^ (-s) ≤
      (1 / Real.log X) * ∑ k ∈ Finset.Icc (M + 1) K,
        (Chebyshev.theta (k : ℝ) - Chebyshev.theta ((k - 1 : ℕ) : ℝ)) * (k : ℝ) ^ (-s) := by
    rw [Finset.mul_sum, Finset.sum_filter]; refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_ge : M + 1 ≤ k := (Finset.mem_Icc.1 hk).1
    rw [htheta_diff k (by omega)]; split_ifs with hkp
    · have h1 : 1 ≤ Real.log (k : ℝ) / Real.log X :=
        (one_le_div hlogX_pos).2 (Real.log_le_log (by linarith)
          (hX_lt.le.trans (by exact_mod_cast hk_ge)))
      calc (k : ℝ) ^ (-s) ≤ (Real.log (k : ℝ) / Real.log X) * (k : ℝ) ^ (-s) :=
            le_mul_of_one_le_left (by positivity) h1
        _ = 1 / Real.log X * (Real.log (k : ℝ) * (k : ℝ) ^ (-s)) := by ring
    · simp
  have hpart :
      ∑ k ∈ Finset.Icc (M + 1) K,
        (Chebyshev.theta (k : ℝ) - Chebyshev.theta ((k - 1 : ℕ) : ℝ)) * (k : ℝ) ^ (-s) =
      Chebyshev.theta (K : ℝ) * (K : ℝ) ^ (-s) -
        Chebyshev.theta (M : ℝ) * ((M + 1 : ℕ) : ℝ) ^ (-s) +
        ∑ k ∈ Finset.Icc (M + 1) (K - 1),
          Chebyshev.theta (k : ℝ) * ((k : ℝ) ^ (-s) - ((k + 1 : ℕ) : ℝ) ^ (-s)) := by
    have hun1 : Finset.Icc (M + 1) K = insert K (Finset.Icc (M + 1) (K - 1)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsplit1 : ∑ k ∈ Finset.Icc (M + 1) K, Chebyshev.theta (k : ℝ) * (k : ℝ) ^ (-s) =
        Chebyshev.theta (K : ℝ) * (K : ℝ) ^ (-s) +
          ∑ k ∈ Finset.Icc (M + 1) (K - 1), Chebyshev.theta (k : ℝ) * (k : ℝ) ^ (-s) := by
      rw [hun1, Finset.sum_insert (by simp only [Finset.mem_Icc, not_and, not_le]; intro; omega)]
    have hbij : ∑ k ∈ Finset.Icc (M + 1) K, Chebyshev.theta ((k - 1 : ℕ) : ℝ) * (k : ℝ) ^ (-s) =
        ∑ j ∈ Finset.Icc M (K - 1), Chebyshev.theta (j : ℝ) * ((j + 1 : ℕ) : ℝ) ^ (-s) :=
      Finset.sum_nbij' (fun k ↦ k - 1) (fun j ↦ j + 1)
        (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
        (fun j hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega)
        (fun k hk ↦ by simp only [Finset.mem_Icc] at hk; omega) (fun _ _ ↦ by omega)
        (fun k hk ↦ by simp only [Finset.mem_Icc] at hk; rw [show k - 1 + 1 = k by omega])
    have hun2 : Finset.Icc M (K - 1) = insert M (Finset.Icc (M + 1) (K - 1)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsplit2 : ∑ k ∈ Finset.Icc (M + 1) K, Chebyshev.theta ((k - 1 : ℕ) : ℝ) * (k : ℝ) ^ (-s) =
        Chebyshev.theta (M : ℝ) * ((M + 1 : ℕ) : ℝ) ^ (-s) +
          ∑ k ∈ Finset.Icc (M + 1) (K - 1),
            Chebyshev.theta (k : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-s) := by
      rw [hbij, hun2, Finset.sum_insert (by simp)]
    simp_rw [sub_mul]; rw [Finset.sum_sub_distrib, hsplit1, hsplit2]
    have hsub_s : ∑ k ∈ Finset.Icc (M + 1) (K - 1), Chebyshev.theta (k : ℝ) * (k : ℝ) ^ (-s) -
          ∑ k ∈ Finset.Icc (M + 1) (K - 1), Chebyshev.theta (k : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-s) =
        ∑ k ∈ Finset.Icc (M + 1) (K - 1),
          Chebyshev.theta (k : ℝ) * ((k : ℝ) ^ (-s) - ((k + 1 : ℕ) : ℝ) ^ (-s)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    linarith
  have hK_bd : Chebyshev.theta (K : ℝ) * (K : ℝ) ^ (-s) ≤ Real.log 4 * X ^ (1 - s) := by
    have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 (by omega)
    calc Chebyshev.theta (K : ℝ) * (K : ℝ) ^ (-s)
        ≤ (Real.log 4 * (K : ℝ)) * (K : ℝ) ^ (-s) :=
          mul_le_mul_of_nonneg_right (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg K))
            (by positivity)
      _ = Real.log 4 * (K : ℝ) ^ (1 - s) := by
          rw [mul_assoc (Real.log 4)]
          nth_rw 1 [← Real.rpow_one (K : ℝ)]
          rw [← Real.rpow_add hK_pos]; congr 2
      _ ≤ Real.log 4 * X ^ (1 - s) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by linarith)
            (hX_lt.le.trans (by exact_mod_cast hMK)) (by linarith))
          (Real.log_nonneg (by norm_num))
  have hsum_bd : ∑ k ∈ Finset.Icc (M + 1) (K - 1),
      Chebyshev.theta (k : ℝ) * ((k : ℝ) ^ (-s) - ((k + 1 : ℕ) : ℝ) ^ (-s)) ≤
      (4 * Real.log 4) * X ^ (1 - s) / (s - 1) := by
    have hdiff_le : ∀ k : ℕ, 1 ≤ k →
        (k : ℝ) ^ (-s) - ((k + 1 : ℕ) : ℝ) ^ (-s) ≤ s * (k : ℝ) ^ (-s - 1) := fun k hk ↦ by
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
      have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (-s - 1)) (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) :=
        fun t ht ↦ (Real.continuousAt_rpow_const t _
          (Or.inl (lt_of_lt_of_le hk_pos ht.1).ne')).continuousWithinAt
      have hder : ∀ t ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ),
          HasDerivAt (fun x : ℝ ↦ -(x ^ (-s) / s)) (t ^ (-s - 1)) t := fun t ht ↦ by
        rw [Set.uIcc_of_le hk_le] at ht
        refine ((Real.hasDerivAt_rpow_const (p := -s)
          (Or.inl (lt_of_lt_of_le hk_pos ht.1).ne')).div_const s |>.neg).congr_deriv ?_
        have hs0 : s ≠ 0 := by linarith
        field_simp [hs0]
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
        (hcont.intervalIntegrable_of_Icc hk_le)
      have hsub_eq : (k : ℝ) ^ (-s) - ((k + 1 : ℕ) : ℝ) ^ (-s) =
          s * ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), t ^ (-s - 1) := by
        rw [hint]; field_simp [show s ≠ 0 by linarith]; ring
      rw [hsub_eq]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      refine (intervalIntegral.integral_mono_on hk_le (hcont.intervalIntegrable_of_Icc hk_le)
        intervalIntegrable_const fun t ht ↦
        Real.rpow_le_rpow_of_nonpos hk_pos ht.1 (by linarith)).trans_eq ?_
      rw [intervalIntegral.integral_const, smul_eq_mul, Nat.cast_add, Nat.cast_one]; ring
    have hterm_le : ∀ k ∈ Finset.Icc (M + 1) (K - 1),
        Chebyshev.theta (k : ℝ) * ((k : ℝ) ^ (-s) - ((k + 1 : ℕ) : ℝ) ^ (-s)) ≤
          (Real.log 4 * s) * ∫ t in ((k : ℝ) - 1)..(k : ℝ), t ^ (-s) := fun k hk ↦ by
      have hk1 : M + 1 ≤ k := (Finset.mem_Icc.1 hk).1
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
      have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
        have : (4 : ℝ) ≤ k := by exact_mod_cast (by omega : 4 ≤ k)
        linarith
      have hpow_k : (k : ℝ) * (k : ℝ) ^ (-s - 1) = (k : ℝ) ^ (-s) := by
        nth_rw 1 [← Real.rpow_one (k : ℝ)]
        rw [← Real.rpow_add hk_pos]; congr 1; ring
      have hI_k : (k : ℝ) ^ (-s) ≤ ∫ t in ((k : ℝ) - 1)..(k : ℝ), t ^ (-s) := by
        have hint : IntervalIntegrable (fun t : ℝ ↦ t ^ (-s)) volume ((k : ℝ) - 1) (k : ℝ) :=
          ContinuousOn.intervalIntegrable fun t ht ↦ by
            rw [Set.uIcc_of_le (by linarith : (k : ℝ) - 1 ≤ k)] at ht
            exact (Real.continuousAt_rpow_const t (-s)
              (Or.inl (lt_of_lt_of_le hkm1_pos ht.1).ne')).continuousWithinAt
        calc (k : ℝ) ^ (-s)
            = ∫ _ in ((k : ℝ) - 1)..(k : ℝ), (k : ℝ) ^ (-s) := by
                rw [intervalIntegral.integral_const, smul_eq_mul]; ring
          _ ≤ ∫ t in ((k : ℝ) - 1)..(k : ℝ), t ^ (-s) :=
                intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hint
                  fun t ht ↦ Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hkm1_pos ht.1) ht.2
                    (by linarith)
      calc Chebyshev.theta (k : ℝ) * ((k : ℝ) ^ (-s) - ((k + 1 : ℕ) : ℝ) ^ (-s))
          ≤ (Real.log 4 * (k : ℝ)) * (s * (k : ℝ) ^ (-s - 1)) :=
            mul_le_mul (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg k))
              (hdiff_le k (by omega)) (sub_nonneg.2 (Real.rpow_le_rpow_of_nonpos hk_pos
                (by push_cast; linarith) (by linarith))) (by positivity)
        _ = (Real.log 4 * s) * (k : ℝ) ^ (-s) := by rw [← hpow_k]; ring
        _ ≤ (Real.log 4 * s) * ∫ t in ((k : ℝ) - 1)..(k : ℝ), t ^ (-s) :=
            mul_le_mul_of_nonneg_left hI_k (by positivity)
    have hsum_int : ∀ R : ℕ, M ≤ R →
        ∑ k ∈ Finset.Icc (M + 1) R, ∫ t in ((k : ℝ) - 1)..(k : ℝ), t ^ (-s) =
          ∫ t in (M : ℝ)..(R : ℝ), t ^ (-s) := by
      intro R hR
      induction R with
      | zero => omega
      | succ j ih =>
        rcases eq_or_lt_of_le hR with hMR | hMR
        · rw [← hMR, Finset.Icc_eq_empty (by omega), Finset.sum_empty,
            intervalIntegral.integral_same]
        · have hMj : M ≤ j := by omega
          have hun : Finset.Icc (M + 1) (j + 1) = insert (j + 1) (Finset.Icc (M + 1) j) := by
            ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hun, Finset.sum_insert (by simp), ih hMj]
          have hMpos : (0 : ℝ) < M := Nat.cast_pos.2 (by omega)
          have hI1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (-s)) volume (M : ℝ) (j : ℝ) :=
            ContinuousOn.intervalIntegrable fun t ht ↦ by
              rw [Set.uIcc_of_le (by exact_mod_cast hMj)] at ht
              exact (Real.continuousAt_rpow_const t (-s)
                (Or.inl (lt_of_lt_of_le hMpos ht.1).ne')).continuousWithinAt
          have hI2 : IntervalIntegrable (fun t : ℝ ↦ t ^ (-s)) volume (j : ℝ) ((j : ℝ) + 1) :=
            ContinuousOn.intervalIntegrable fun t ht ↦ by
              rw [Set.uIcc_of_le (by linarith : (j : ℝ) ≤ j + 1)] at ht
              exact (Real.continuousAt_rpow_const t (-s)
                (Or.inl (lt_of_lt_of_le (hMpos.trans_le (by exact_mod_cast hMj))
                  ht.1).ne')).continuousWithinAt
          rw [Nat.cast_succ, add_comm (∫ t in _.._, _), show (j : ℝ) + 1 - 1 = (j : ℝ) by ring]
          exact intervalIntegral.integral_add_adjacent_intervals hI1 hI2
    by_cases hMK1 : M + 1 ≤ K - 1
    · have hMR : M ≤ K - 1 := by omega
      have hMpos : (0 : ℝ) < M := Nat.cast_pos.2 (by omega)
      have hint_eval : ∫ t in (M : ℝ)..((K - 1 : ℕ) : ℝ), t ^ (-s) ≤
          (M : ℝ) ^ (1 - s) / (s - 1) := by
        have h0 : (0 : ℝ) ∉ Set.uIcc (M : ℝ) ((K - 1 : ℕ) : ℝ) :=
          Set.notMem_uIcc_of_lt hMpos (Nat.cast_pos.2 (by omega))
        rw [integral_rpow (Or.inr ⟨by linarith, h0⟩), show -s + 1 = 1 - s by ring,
          show (((K - 1 : ℕ) : ℝ) ^ (1 - s) - (M : ℝ) ^ (1 - s)) / (1 - s) =
            ((M : ℝ) ^ (1 - s) - ((K - 1 : ℕ) : ℝ) ^ (1 - s)) / (s - 1) by
              have hne : s - 1 ≠ 0 := by linarith
              have hne1 : 1 - s ≠ 0 := by linarith
              field_simp [hne, hne1]; ring]
        gcongr; linarith [Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) (K - 1)) (1 - s)]
      have hM_X : (M : ℝ) ^ (1 - s) ≤ 2 * X ^ (1 - s) := by
        have hX2M : X / 2 ≤ (M : ℝ) := by
          have : (M : ℝ) + 1 ≤ 2 * (M : ℝ) := by
            have : (4 : ℝ) ≤ M := by exact_mod_cast hM
            linarith
          linarith
        calc (M : ℝ) ^ (1 - s) ≤ (X / 2) ^ (1 - s) :=
              Real.rpow_le_rpow_of_nonpos (by linarith) hX2M (by linarith)
          _ = (2 : ℝ) ^ (s - 1) * X ^ (1 - s) := by
              rw [Real.div_rpow (by linarith) zero_le_two, div_eq_mul_inv,
                ← Real.rpow_neg zero_le_two, mul_comm]; congr 2; ring
          _ ≤ 2 * X ^ (1 - s) := mul_le_mul_of_nonneg_right
              ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq
                (Real.rpow_one 2))
              (Real.rpow_nonneg (by linarith) _)
      calc ∑ k ∈ Finset.Icc (M + 1) (K - 1),
              Chebyshev.theta (k : ℝ) * ((k : ℝ) ^ (-s) - ((k + 1 : ℕ) : ℝ) ^ (-s))
          ≤ (Real.log 4 * s) * ∫ t in (M : ℝ)..((K - 1 : ℕ) : ℝ), t ^ (-s) :=
            (Finset.sum_le_sum hterm_le).trans_eq
              (by rw [← Finset.mul_sum, hsum_int (K - 1) hMR])
        _ ≤ (Real.log 4 * 2) * (2 * X ^ (1 - s) / (s - 1)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hs2 (Real.log_nonneg (by norm_num)))
              (hint_eval.trans (div_le_div_of_nonneg_right hM_X (by linarith)))
              (intervalIntegral.integral_nonneg (by exact_mod_cast hMR) fun t ht ↦
                Real.rpow_nonneg (hMpos.le.trans ht.1) _) (by positivity)
        _ = (4 * Real.log 4) * X ^ (1 - s) / (s - 1) := by ring
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  have hthetaM : 0 ≤ Chebyshev.theta (M : ℝ) * ((M + 1 : ℕ) : ℝ) ^ (-s) :=
    mul_nonneg (Chebyshev.theta_nonneg _) (by positivity)
  refine hle_log.trans ?_
  rw [hpart]
  calc (1 / Real.log X) *
        (Chebyshev.theta (K : ℝ) * (K : ℝ) ^ (-s) -
          Chebyshev.theta (M : ℝ) * ((M + 1 : ℕ) : ℝ) ^ (-s) +
          ∑ k ∈ Finset.Icc (M + 1) (K - 1), _)
      ≤ (1 / Real.log X) *
          (Real.log 4 * X ^ (1 - s) + (4 * Real.log 4) * X ^ (1 - s) / (s - 1)) := by
        gcongr; linarith
    _ = (4 * Real.log 4) * X ^ (1 - s) / ((s - 1) * Real.log X) +
          Real.log 4 * X ^ (1 - s) / Real.log X := by
        have hne1 : Real.log X ≠ 0 := hlogX_pos.ne'
        have hne2 : s - 1 ≠ 0 := by linarith
        field_simp [hne1, hne2]; ring

private lemma tendsto_paramX_atTop {K' : ℝ} (hK' : 0 < K') : Tendsto (paramX K') atTop atTop := by
  have hlogX : Tendsto (fun T ↦ Real.log (paramX K' T)) atTop atTop := by
    have ht0 : Tendsto (fun T : ℝ ↦ Real.log (Real.log (Real.log T)) / Real.log T)
        atTop (𝓝 0) :=
      ((isLittleO_log_id_atTop.comp_tendsto Real.tendsto_log_atTop).trans
        isLittleO_log_id_atTop).comp_tendsto Real.tendsto_log_atTop |>.tendsto_div_nhds_zero
    have hinv : Tendsto (fun T : ℝ ↦ Real.log T / Real.log (Real.log (Real.log T))) atTop atTop :=
      (Tendsto.inv_tendsto_nhdsGT_zero <| tendsto_nhdsWithin_iff.2 ⟨ht0, by
        filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 0,
          eventually_log_log_log_pos] with T h1 h2
        exact div_pos h2 h1⟩).congr fun T ↦ inv_div _ _
    have hmul := Tendsto.const_mul_atTop (by positivity : 0 < 1 / K') hinv
    exact hmul.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      rw [log_paramX hT]; ring)
  exact (Real.tendsto_exp_atTop.comp hlogX).congr' (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    change Real.exp (Real.log (paramX K' T)) = _
    rw [Real.exp_log (by rw [paramX_def]; exact Real.rpow_pos_of_pos hT _)])

/-- Euler-product tail estimate along `2 * sigmaZero K T`:
`ζ(2σ₀) ∏_{p ≤ X} (1 - p^{-2σ₀}) = 1 + O((log log T)^{-2K/K'})`. -/
theorem eventually_norm_zeta_mul_prod_sub_one_le {K K' : ℝ} (hK' : 0 < K') (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T in atTop,
      ‖riemannZeta ((2 * sigmaZero K T : ℝ) : ℂ) *
        ((∏ p ∈ (Finset.Iic ⌊paramX K' T⌋₊).filter Nat.Prime,
            (1 - (p : ℝ) ^ (-2 * sigmaZero K T)) : ℝ) : ℂ) - 1‖ ≤
        C * (Real.log (Real.log T)) ^ (-(2 * K / K')) := by
  set C₀ : ℝ := (10 * Real.log 4) * (K' / (2 * K))
  refine ⟨C₀ * Real.exp 1 + 1, by positivity, ?_⟩
  have hC_small : ∀ᶠ T in atTop, C₀ * (Real.log (Real.log T)) ^ (-(2 * K / K')) ≤ 1 := by
    have hlim := ((tendsto_rpow_neg_atTop (by positivity : 0 < 2 * K / K')).comp
      tendsto_log_log_atTop).const_mul C₀
    rw [mul_zero] at hlim
    filter_upwards [hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with T hT
    exact hT.le
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_sigmaZero_mem hK,
    (tendsto_paramX_atTop hK').eventually_ge_atTop 5, tendsto_log_log_atTop.eventually_gt_atTop 0,
    tendsto_log_log_log_atTop.eventually_ge_atTop 1, hC_small] with
    T hT1 ⟨hσ_lo, hσ_hi⟩ hX5 hll hlll1 hsmall
  set σ₀ : ℝ := sigmaZero K T
  set s : ℝ := 2 * σ₀
  set X : ℝ := paramX K' T
  set M : ℕ := ⌊X⌋₊
  have hs1 : 1 < s := by dsimp only [s]; linarith
  have hs2 : s ≤ 2 := by dsimp only [s]; linarith
  have hM4 : 4 ≤ M := Nat.le_floor (show ((4 : ℕ) : ℝ) ≤ X by norm_num; linarith)
  have hMX : (M : ℝ) ≤ X := Nat.floor_le (by linarith)
  have hX_lt : X < (M + 1 : ℝ) := Nat.lt_floor_add_one X
  have hlll : 0 < Real.log (Real.log (Real.log T)) := by linarith
  have hs_sub : s - 1 = 2 * paramW K T / Real.log T := by
    dsimp only [s, σ₀]; rw [sigmaZero_def]; ring
  have hlogX_eq : Real.log X = Real.log T / (K' * Real.log (Real.log (Real.log T))) :=
    log_paramX (by linarith)
  have hmul_log : (s - 1) * Real.log X = 2 * K * Real.log (Real.log (Real.log T)) / K' := by
    rw [hs_sub, hlogX_eq, paramW_def]
    field_simp [(Real.log_pos hT1).ne', hlll.ne', hK'.ne']
  have hlogX_ge1 : 1 ≤ Real.log X := by
    have hexp_half : Real.exp (1 / 2) ≤ 2 := by
      have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
      have h2 := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) h1
      rw [← Real.exp_neg] at h2
      norm_num at h2; exact h2
    have hexp1 : Real.exp 1 ≤ 5 := by
      have hsq : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
        rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2)]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (hexp1.trans hX5)
  have hX_pow_eq : X ^ (1 - s) = (Real.log (Real.log T)) ^ (-(2 * K / K')) := by
    rw [Real.rpow_def_of_pos (by linarith), Real.rpow_def_of_pos hll]
    congr 1; rw [mul_comm, show (1 - s) * Real.log X = -((s - 1) * Real.log X) by ring, hmul_log]
    ring
  set P_M : ℝ := ∏ p ∈ (Finset.Iic M).filter Nat.Prime, (1 - (p : ℝ) ^ (-s))
  have hPM_eq : (Finset.Iic M).filter Nat.Prime = Nat.primesBelow (M + 1) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Iic, Nat.mem_primesBelow]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨Nat.lt_succ_of_le h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨Nat.le_of_lt_succ h1, h2⟩⟩
  have heuler_mul := (_root_.riemannZeta_eulerProduct (s := (s : ℂ)) (by simpa using hs1)).const_mul
    (P_M : ℂ)
  have hbound_n : ∀ n : ℕ, M + 1 ≤ n →
      ‖(P_M : ℂ) * (∏ p ∈ Nat.primesBelow n, (1 - (p : ℂ) ^ (-(s : ℂ)))⁻¹) - 1‖ ≤
        C₀ * Real.exp 1 * (Real.log (Real.log T)) ^ (-(2 * K / K')) := fun n hn ↦ by
    have hsub : Nat.primesBelow (M + 1) ⊆ Nat.primesBelow n := fun p hp ↦ by
      rw [Nat.mem_primesBelow] at hp ⊢; exact ⟨hp.1.trans_le hn, hp.2⟩
    have h_half : ∀ p : ℕ, 2 ≤ p → (p : ℝ) ^ (-s) ≤ 1 / 2 := fun p hp ↦
      (Real.rpow_le_rpow_of_nonpos zero_lt_two (by exact_mod_cast hp) (by linarith)).trans
        ((Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : -s ≤ -1)).trans_eq
          (by norm_num))
    have hPM_prod : (P_M : ℂ) = ∏ p ∈ Nat.primesBelow (M + 1), (1 - (p : ℂ) ^ (-(s : ℂ))) := by
      dsimp only [P_M]; rw [hPM_eq, Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.2 (Nat.prime_of_mem_primesBelow hp).pos
      rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_cpow hp_pos.le]; push_cast; rfl
    have hprod_split : ∏ p ∈ Nat.primesBelow n, (1 - (p : ℂ) ^ (-(s : ℂ)))⁻¹ =
        (∏ p ∈ Nat.primesBelow (M + 1), (1 - (p : ℂ) ^ (-(s : ℂ)))⁻¹) *
          (∏ p ∈ Nat.primesBelow n \ Nat.primesBelow (M + 1),
            (1 - (p : ℂ) ^ (-(s : ℂ)))⁻¹) := by
      rw [← Finset.prod_sdiff hsub, mul_comm]
    have hinv_cancel : (∏ p ∈ Nat.primesBelow (M + 1), (1 - (p : ℂ) ^ (-(s : ℂ)))) *
        (∏ p ∈ Nat.primesBelow (M + 1), (1 - (p : ℂ) ^ (-(s : ℂ)))⁻¹) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun p hp ↦ mul_inv_cancel₀ (sub_ne_zero.2 fun h ↦ ?_)
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.2 (Nat.prime_of_mem_primesBelow hp).pos
      have hlt : ‖(p : ℂ) ^ (-(s : ℂ))‖ ≤ 1 / 2 := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
        simpa using h_half p (Nat.prime_of_mem_primesBelow hp).two_le
      have hn1 := congrArg (‖·‖) h; simp at hn1; linarith
    have htail_real :
        (P_M : ℂ) * ∏ p ∈ Nat.primesBelow n, (1 - (p : ℂ) ^ (-(s : ℂ)))⁻¹ =
          ((Real.exp (∑ p ∈ Nat.primesBelow n \ Nat.primesBelow (M + 1),
            -Real.log (1 - (p : ℝ) ^ (-s))) : ℝ) : ℂ) := by
      rw [hPM_prod, hprod_split, ← mul_assoc, hinv_cancel, one_mul, Real.exp_sum,
        Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hp_prime := Nat.prime_of_mem_primesBelow (Finset.mem_sdiff.1 hp).1
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.2 hp_prime.pos
      have hpos : 0 < 1 - (p : ℝ) ^ (-s) := by linarith [h_half p hp_prime.two_le]
      rw [Real.exp_neg, Real.exp_log hpos, Complex.ofReal_inv, Complex.ofReal_sub,
        Complex.ofReal_one, Complex.ofReal_cpow hp_pos.le]
      push_cast; rfl
    set S_n : ℝ := ∑ p ∈ Nat.primesBelow n \ Nat.primesBelow (M + 1),
      -Real.log (1 - (p : ℝ) ^ (-s))
    have hS_nn : 0 ≤ S_n := Finset.sum_nonneg fun p hp ↦ by
      have hp_prime := Nat.prime_of_mem_primesBelow (Finset.mem_sdiff.1 hp).1
      have hpos : 0 < 1 - (p : ℝ) ^ (-s) := by linarith [h_half p hp_prime.two_le]
      exact neg_nonneg.2 (Real.log_nonpos hpos.le
        (by linarith [Real.rpow_pos_of_pos (Nat.cast_pos.2 hp_prime.pos) (-s)]))
    have hS_le : S_n ≤ 2 * ∑ p ∈ Nat.primesBelow n \ Nat.primesBelow (M + 1), (p : ℝ) ^ (-s) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hp_prime := Nat.prime_of_mem_primesBelow (Finset.mem_sdiff.1 hp).1
      have hx := h_half p hp_prime.two_le
      have hpos : 0 < 1 - (p : ℝ) ^ (-s) := by linarith
      rw [← Real.log_inv]
      calc Real.log ((1 - (p : ℝ) ^ (-s))⁻¹)
          ≤ (1 - (p : ℝ) ^ (-s))⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.2 hpos)
        _ = (p : ℝ) ^ (-s) / (1 - (p : ℝ) ^ (-s)) := by field_simp [hpos.ne']; ring
        _ ≤ (p : ℝ) ^ (-s) / (1 / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
        _ = 2 * (p : ℝ) ^ (-s) := by ring
    have hS_bd : S_n ≤ C₀ * (Real.log (Real.log T)) ^ (-(2 * K / K')) := by
      calc S_n ≤ 2 * ((4 * Real.log 4) * X ^ (1 - s) / ((s - 1) * Real.log X) +
              Real.log 4 * X ^ (1 - s) / Real.log X) :=
            hS_le.trans (mul_le_mul_of_nonneg_left
              (abel_sum_primes_rpow_neg_le hM4 hn hX_lt hMX hs1 hs2) zero_le_two)
        _ ≤ 2 * ((4 * Real.log 4) * X ^ (1 - s) / ((s - 1) * Real.log X) +
              Real.log 4 * X ^ (1 - s) / ((s - 1) * Real.log X)) := by
            gcongr; exact mul_le_of_le_one_left (zero_le_one.trans hlogX_ge1) (by linarith)
        _ = (10 * Real.log 4) * (Real.log (Real.log T)) ^ (-(2 * K / K')) /
              (2 * K * Real.log (Real.log (Real.log T)) / K') := by
            rw [hX_pow_eq, hmul_log]; ring
        _ ≤ (10 * Real.log 4) * (Real.log (Real.log T)) ^ (-(2 * K / K')) /
              (2 * K * 1 / K') := by gcongr
        _ = C₀ * (Real.log (Real.log T)) ^ (-(2 * K / K')) := by
            dsimp only [C₀]; field_simp [hK'.ne', hK.ne']
    rw [htail_real, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (Real.one_le_exp hS_nn))]
    have hexp_le : Real.exp S_n - 1 ≤ S_n * Real.exp 1 := by
      have h1 := Real.add_one_le_exp (-S_n)
      have h2 : Real.exp S_n * (1 - Real.exp (-S_n)) = Real.exp S_n - 1 := by
        rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h3 : Real.exp S_n ≤ Real.exp 1 := Real.exp_le_exp.2 (hS_bd.trans hsmall)
      nlinarith [Real.exp_pos S_n]
    calc Real.exp S_n - 1 ≤ S_n * Real.exp 1 := hexp_le
      _ ≤ (C₀ * (Real.log (Real.log T)) ^ (-(2 * K / K'))) * Real.exp 1 :=
          mul_le_mul_of_nonneg_right hS_bd (Real.exp_pos 1).le
      _ = C₀ * Real.exp 1 * (Real.log (Real.log T)) ^ (-(2 * K / K')) := by ring
  have hlim_bd : ‖(P_M : ℂ) * riemannZeta (s : ℂ) - 1‖ ≤
      C₀ * Real.exp 1 * (Real.log (Real.log T)) ^ (-(2 * K / K')) :=
    le_of_tendsto ((heuler_mul.sub_const (1 : ℂ)).norm) (eventually_atTop.2 ⟨M + 1, hbound_n⟩)
  have hrew : P_M = ∏ p ∈ (Finset.Iic ⌊paramX K' T⌋₊).filter Nat.Prime,
      (1 - (p : ℝ) ^ (-2 * sigmaZero K T)) :=
    Finset.prod_congr rfl fun p _ ↦ by dsimp only [s, σ₀]; rw [neg_mul]
  rw [mul_comm, hrew] at hlim_bd
  refine hlim_bd.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hll.le _))

end

end SelbergCLT

end Papers.arxiv_2212_01411
