module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil Cohen, Dor Minzer, Shir Peleg, Aaron
   Potechin, and Amnon Ta-Shma, "Expander Random Walks: The General Case and Limitations",
   lipics-icalp-2022-43, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2022.43. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import CslibFrontier.Foundations.BooleanAnalysis.Bernoulli
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# $\mu$-Biased Boolean Fourier Analysis and Weight Indicator Identities

This module develops the $\mu$-biased Fourier basis on the Boolean hypercube `ι → Bool`
(Section 2.1 of the paper), where `false` encodes $+1$ and `true` encodes $-1$ via
`Cslib.BitString.signVal`, and proves the symmetric Fourier-coefficient bound, the repaired
version of Claim 13 (together with a counterexample to the unscaled literal statement), and
the closed-form level-1 Fourier coefficient of weight indicators.
-/

public section

namespace Papers.lipics_icalp_2022_43

open Finset Cslib.BitString
open scoped BigOperators

section BiasedFourierBasic

variable {ι : Type*}

/-- The normalized single-coordinate $\mu$-biased character `(signVal b - μ) / √(1 - μ^2)`. -/
@[expose] noncomputable def biasedCoord (μ : ℝ) (b : Bool) : ℝ :=
  (signVal b - μ) / Real.sqrt (1 - μ ^ 2)

/-- The $\mu$-biased Fourier character $\chi_S^\mu(x) = \prod_{i \in S} \frac{x_i - \mu}{\sigma}$
with $\sigma = \sqrt{1 - \mu^2}$. -/
@[expose] noncomputable def biasedChi (μ : ℝ) (S : Finset ι) (x : ι → Bool) : ℝ :=
  ∏ i ∈ S, biasedCoord μ (x i)

/-- A real-valued function on `ι → Bool` is symmetric if it is invariant under all coordinate
permutations. -/
@[expose] def IsSymmetric (f : (ι → Bool) → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm ι) (x : ι → Bool), f (fun i => x (σ i)) = f x

theorem biasedCoord_apply (μ : ℝ) (b : Bool) :
    biasedCoord μ b = (signVal b - μ) / Real.sqrt (1 - μ ^ 2) := rfl

theorem biasedChi_apply (μ : ℝ) (S : Finset ι) (x : ι → Bool) :
    biasedChi μ S x = ∏ i ∈ S, biasedCoord μ (x i) := rfl

theorem biasedCoord_zero (b : Bool) : biasedCoord 0 b = signVal b := by
  simp [biasedCoord]

theorem biasedChi_zero (S : Finset ι) (x : ι → Bool) :
    biasedChi 0 S x = chi ℝ S x := by
  simp [biasedChi, biasedCoord_zero, chi_eq_prod_signVal]

theorem biasedChi_empty (μ : ℝ) (x : ι → Bool) : biasedChi μ ∅ x = 1 := by
  simp [biasedChi]

end BiasedFourierBasic

section BiasedFourier

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The $\mu$-biased product expectation over `ι → Bool`, where each coordinate takes `false`
($+1$) with probability `(1 + μ) / 2` and `true` ($-1$) with probability `(1 - μ) / 2`. -/
@[expose] noncomputable def biasedExpect (μ : ℝ) (f : (ι → Bool) → ℝ) : ℝ :=
  bernoulliAverage ((1 - μ) / 2) f

/-- The $\mu$-biased Fourier coefficient $\widehat{f_\mu}(S) = \langle f, \chi_S^\mu \rangle_\mu$.
-/
@[expose] noncomputable def biasedFourierCoeff (μ : ℝ) (f : (ι → Bool) → ℝ)
    (S : Finset ι) : ℝ :=
  biasedExpect μ (fun x => f x * biasedChi μ S x)

theorem biasedFourierCoeff_apply (μ : ℝ) (f : (ι → Bool) → ℝ) (S : Finset ι) :
    biasedFourierCoeff μ f S = biasedExpect μ (fun x => f x * biasedChi μ S x) := rfl

theorem biasedExpect_zero (f : (ι → Bool) → ℝ) :
    biasedExpect 0 f = 𝔼 x, f x := by
  rw [biasedExpect, show (1 - (0 : ℝ)) / 2 = 1 / 2 by norm_num, bernoulliAverage_one_half]

theorem biasedFourierCoeff_zero (f : (ι → Bool) → ℝ) (S : Finset ι) :
    biasedFourierCoeff 0 f S = fourierCoeff f S := by
  simp [biasedFourierCoeff, biasedExpect_zero, biasedChi_zero, fourierCoeff]

theorem biasedExpect_const (μ c : ℝ) :
    biasedExpect (ι := ι) μ (fun _ => c) = c :=
  bernoulliAverage_const _ c

theorem biasedExpect_add (μ : ℝ) (f g : (ι → Bool) → ℝ) :
    biasedExpect μ (fun x => f x + g x) = biasedExpect μ f + biasedExpect μ g :=
  bernoulliAverage_add _ f g

theorem biasedExpect_sub (μ : ℝ) (f g : (ι → Bool) → ℝ) :
    biasedExpect μ (fun x => f x - g x) = biasedExpect μ f - biasedExpect μ g :=
  bernoulliAverage_sub _ f g

theorem biasedExpect_const_mul (μ c : ℝ) (f : (ι → Bool) → ℝ) :
    biasedExpect μ (fun x => c * f x) = c * biasedExpect μ f :=
  bernoulliAverage_const_mul _ c f

theorem biasedExpect_sum {α : Type*} (s : Finset α) (μ : ℝ) (f : α → (ι → Bool) → ℝ) :
    biasedExpect μ (fun x => ∑ a ∈ s, f a x) = ∑ a ∈ s, biasedExpect μ (f a) :=
  bernoulliAverage_sum s _ f

theorem biasedExpect_prod (μ : ℝ) (g : ι → Bool → ℝ) :
    biasedExpect μ (fun x => ∏ i, g i (x i)) =
      ∏ i, (((1 + μ) / 2) * g i false + ((1 - μ) / 2) * g i true) := by
  unfold biasedExpect
  rw [bernoulliAverage_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  ring

private lemma one_sub_sq_pos {μ : ℝ} (hμ : |μ| < 1) : 0 < 1 - μ ^ 2 := by
  have h1 : μ ^ 2 < 1 := by nlinarith [abs_lt.mp hμ]
  linarith

private lemma single_biasedCoord_mean {μ : ℝ} (hμ : |μ| < 1) :
    ((1 + μ) / 2) * biasedCoord μ false + ((1 - μ) / 2) * biasedCoord μ true = 0 := by
  have hpos : 0 < 1 - μ ^ 2 := one_sub_sq_pos hμ
  have hsq : Real.sqrt (1 - μ ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  simp only [biasedCoord, signVal_false, signVal_true]
  field_simp
  ring

private lemma single_biasedCoord_sq_mean {μ : ℝ} (hμ : |μ| < 1) :
    ((1 + μ) / 2) * (biasedCoord μ false * biasedCoord μ false) +
      ((1 - μ) / 2) * (biasedCoord μ true * biasedCoord μ true) = 1 := by
  have hpos : 0 < 1 - μ ^ 2 := one_sub_sq_pos hμ
  have hsq : Real.sqrt (1 - μ ^ 2) * Real.sqrt (1 - μ ^ 2) = 1 - μ ^ 2 :=
    Real.mul_self_sqrt hpos.le
  have hne : Real.sqrt (1 - μ ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  simp only [biasedCoord, signVal_false, signVal_true]
  field_simp
  have hsq' : Real.sqrt (1 - μ ^ 2) ^ 2 = 1 - μ ^ 2 := Real.sq_sqrt hpos.le
  rw [hsq']
  ring

/-- Orthonormality of the $\mu$-biased Fourier characters for $|\mu| < 1$. -/
theorem biasedExpect_biasedChi_mul {μ : ℝ} (hμ : |μ| < 1) (S T : Finset ι) :
    biasedExpect μ (fun x => biasedChi μ S x * biasedChi μ T x) = if S = T then 1 else 0 := by
  let g : ι → Bool → ℝ := fun i b =>
    (if i ∈ S then biasedCoord μ b else 1) * (if i ∈ T then biasedCoord μ b else 1)
  have hfun : (fun x : ι → Bool => biasedChi μ S x * biasedChi μ T x) =
      fun x => ∏ i, g i (x i) := by
    funext x
    simp only [g, biasedChi, prod_mul_distrib, prod_ite_mem, univ_inter]
  rw [hfun, biasedExpect_prod μ g]
  by_cases hST : S = T
  · subst hST
    rw [ite_eq_left rfl]
    refine Finset.prod_eq_one fun i _ => ?_
    by_cases hi : i ∈ S
    · simp only [g, ite_eq_left hi]
      exact single_biasedCoord_sq_mean hμ
    · simp only [g, ite_eq_right hi, mul_one]
      ring
  · rw [ite_eq_right hST]
    have hex : ∃ i, (i ∈ S ∧ i ∉ T) ∨ (i ∉ S ∧ i ∈ T) := by
      by_contra hall
      push Not at hall
      apply hST
      ext i
      exact ⟨fun h => (hall i).1 h, fun h => by_contra fun hn => (hall i).2 hn h⟩
    obtain ⟨i₀, hi₀⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    rcases hi₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [g, ite_eq_left h1, ite_eq_right h2, mul_one]
      exact single_biasedCoord_mean hμ
    · simp only [g, ite_eq_right h1, ite_eq_left h2, one_mul]
      exact single_biasedCoord_mean hμ

theorem biasedExpect_biasedChi {μ : ℝ} (hμ : |μ| < 1) (S : Finset ι) :
    biasedExpect μ (biasedChi μ S) = if S = ∅ then 1 else 0 := by
  have h := biasedExpect_biasedChi_mul (ι := ι) hμ S ∅
  simpa [biasedChi_empty] using h

theorem biasedFourierCoeff_empty (μ : ℝ) (f : (ι → Bool) → ℝ) :
    biasedFourierCoeff μ f ∅ = biasedExpect μ f := by
  simp [biasedFourierCoeff, biasedChi_empty]

private lemma weight_mul_one_add_biasedCoord {μ : ℝ} (hμ : |μ| < 1) (b₁ b₂ : Bool) :
    (if b₁ then (1 - μ) / 2 else 1 - (1 - μ) / 2) *
      (1 + biasedCoord μ b₁ * biasedCoord μ b₂) = if b₁ = b₂ then 1 else 0 := by
  have hpos : 0 < 1 - μ ^ 2 := one_sub_sq_pos hμ
  have hsq : Real.sqrt (1 - μ ^ 2) ^ 2 = 1 - μ ^ 2 := Real.sq_sqrt hpos.le
  have hne : Real.sqrt (1 - μ ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  cases b₁ <;> cases b₂ <;> simp only [biasedCoord, signVal_false, signVal_true,
    Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false]
  · field_simp; rw [hsq]; ring
  · field_simp; rw [hsq]; ring
  · field_simp; rw [hsq]; ring
  · field_simp; rw [hsq]; ring

/-- $\mu$-biased Fourier inversion formula: every function expands uniquely in the $\mu$-biased
Fourier basis for $|\mu| < 1$. -/
theorem sum_biasedFourierCoeff_mul_biasedChi {μ : ℝ} (hμ : |μ| < 1)
    (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    ∑ S : Finset ι, biasedFourierCoeff μ f S * biasedChi μ S x = f x := by
  simp only [biasedFourierCoeff, biasedExpect, bernoulliAverage, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ y : ι → Bool,
      ∑ S : Finset ι, bernoulliWeight ((1 - μ) / 2) y * f y * biasedChi μ S y *
        biasedChi μ S x = (if y = x then 1 else 0) * f y := by
    intro y
    have hfactor : ∑ S : Finset ι, bernoulliWeight ((1 - μ) / 2) y * f y *
        biasedChi μ S y * biasedChi μ S x =
        (bernoulliWeight ((1 - μ) / 2) y * ∑ S : Finset ι,
          ∏ i ∈ S, (biasedCoord μ (y i) * biasedCoord μ (x i))) * f y := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun S _ => ?_
      simp only [biasedChi, prod_mul_distrib]
      ring
    rw [hfactor]
    congr 1
    have hpoa : ∑ S : Finset ι, ∏ i ∈ S, (biasedCoord μ (y i) * biasedCoord μ (x i)) =
        ∏ i : ι, (1 + biasedCoord μ (y i) * biasedCoord μ (x i)) := by
      rw [Finset.prod_one_add]
      rfl
    rw [hpoa, bernoulliWeight, ← prod_mul_distrib]
    have hprod : (∏ i : ι, (if y i then (1 - μ) / 2 else 1 - (1 - μ) / 2) *
        (1 + biasedCoord μ (y i) * biasedCoord μ (x i))) =
        ∏ i : ι, (if y i = x i then (1 : ℝ) else 0) :=
      Finset.prod_congr rfl fun i _ => weight_mul_one_add_biasedCoord hμ (y i) (x i)
    rw [hprod]
    by_cases hyx : y = x
    · subst hyx
      simp
    · rw [ite_eq_right hyx]
      have hex : ∃ i, y i ≠ x i := Function.ne_iff.mp hyx
      obtain ⟨i, hi⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  trans ∑ y : ι → Bool, (if y = x then 1 else 0) * f y
  · refine Finset.sum_congr rfl fun y _ => ?_
    simpa [mul_assoc] using hinner y
  · rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy; simp [hy]
    · intro hx; exact absurd (mem_univ x) hx

/-- Parseval's identity for the $\mu$-biased Fourier basis ($|\mu| < 1$). -/
theorem biasedExpect_sq_eq_sum_biasedFourierCoeff_sq {μ : ℝ} (hμ : |μ| < 1)
    (f : (ι → Bool) → ℝ) :
    biasedExpect μ (fun x => f x ^ 2) = ∑ S : Finset ι, biasedFourierCoeff μ f S ^ 2 := by
  have hfx : ∀ x, f x ^ 2 = ∑ S : Finset ι, biasedFourierCoeff μ f S *
      (f x * biasedChi μ S x) := by
    intro x
    calc f x ^ 2 = f x * f x := sq (f x)
      _ = f x * ∑ S, biasedFourierCoeff μ f S * biasedChi μ S x := by
          rw [sum_biasedFourierCoeff_mul_biasedChi hμ]
      _ = ∑ S, biasedFourierCoeff μ f S * (f x * biasedChi μ S x) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ => by ring
  simp_rw [hfx]
  rw [biasedExpect_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [biasedExpect_const_mul]
  change biasedFourierCoeff μ f S * biasedFourierCoeff μ f S = biasedFourierCoeff μ f S ^ 2
  exact (sq _).symm

theorem biasedExpect_le_const {μ c : ℝ} (hμ : |μ| ≤ 1) {f : (ι → Bool) → ℝ}
    (hf : ∀ x, f x ≤ c) : biasedExpect μ f ≤ c := by
  unfold biasedExpect
  have hp0 : 0 ≤ (1 - μ) / 2 := by linarith [(abs_le.mp hμ).2]
  have hp1 : (1 - μ) / 2 ≤ 1 := by linarith [(abs_le.mp hμ).1]
  calc bernoulliAverage ((1 - μ) / 2) f
      ≤ bernoulliAverage ((1 - μ) / 2) (fun _ => c) :=
        bernoulliAverage_mono hp0 hp1 hf
    _ = c := bernoulliAverage_const _ c

/-- Invariance of $\mu$-biased Fourier coefficients under coordinate permutations. -/
theorem biasedFourierCoeff_comp_perm (μ : ℝ) (σ : Equiv.Perm ι) (f : (ι → Bool) → ℝ)
    (S : Finset ι) :
    biasedFourierCoeff μ (fun x => f (fun i => x (σ i))) S =
      biasedFourierCoeff μ f (S.map σ.symm.toEmbedding) := by
  unfold biasedFourierCoeff biasedExpect
  have hreindex := bernoulliAverage_reindex σ.symm ((1 - μ) / 2)
    (fun y => f y * biasedChi μ (S.map σ.symm.toEmbedding) y)
  rw [← hreindex]
  congr 1
  funext x
  simp only [Equiv.symm_symm]
  congr 1
  simp only [biasedChi, Finset.prod_map, Equiv.coe_toEmbedding, Equiv.apply_symm_apply]

/-- Symmetric functions have equal $\mu$-biased Fourier coefficients on all subsets of the same
cardinality. -/
theorem IsSymmetric.biasedFourierCoeff_eq_of_card_eq {f : (ι → Bool) → ℝ} (hf : IsSymmetric f)
    (μ : ℝ) {S T : Finset ι} (hcard : #S = #T) :
    biasedFourierCoeff μ f S = biasedFourierCoeff μ f T := by
  have hcomp : #((univ : Finset ι) \ S) = #((univ : Finset ι) \ T) := by
    rw [card_sdiff, card_sdiff, inter_univ, inter_univ, hcard]
  let e₁ : S ≃ T := Finset.equivOfCardEq hcard
  let e₂ : ((univ : Finset ι) \ S : Finset ι) ≃ ((univ : Finset ι) \ T : Finset ι) :=
    Finset.equivOfCardEq hcomp
  let σ : Equiv.Perm ι :=
    { toFun := fun i =>
        if hi : i ∈ S then (e₁ ⟨i, hi⟩).1
        else (e₂ ⟨i, mem_sdiff.mpr ⟨mem_univ i, hi⟩⟩).1
      invFun := fun j =>
        if hj : j ∈ T then (e₁.symm ⟨j, hj⟩).1
        else (e₂.symm ⟨j, mem_sdiff.mpr ⟨mem_univ j, hj⟩⟩).1
      left_inv := fun i => by
        by_cases hi : i ∈ S
        · simp [hi, (e₁ ⟨i, hi⟩).2]
        · have hmem : (e₂ ⟨i, mem_sdiff.mpr ⟨mem_univ i, hi⟩⟩).1 ∉ T :=
            (mem_sdiff.mp (e₂ ⟨i, mem_sdiff.mpr ⟨mem_univ i, hi⟩⟩).2).2
          simp [hi, hmem]
      right_inv := fun j => by
        by_cases hj : j ∈ T
        · simp [hj, (e₁.symm ⟨j, hj⟩).2]
        · have hmem : (e₂.symm ⟨j, mem_sdiff.mpr ⟨mem_univ j, hj⟩⟩).1 ∉ S :=
            (mem_sdiff.mp (e₂.symm ⟨j, mem_sdiff.mpr ⟨mem_univ j, hj⟩⟩).2).2
          simp [hj, hmem] }
  have hmap : S.map σ.toEmbedding = T := by
    ext j
    simp only [mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨i, hi, rfl⟩
      simp only [σ, Equiv.coe_fn_mk, dite_eq_left hi]
      exact (e₁ ⟨i, hi⟩).2
    · intro hj
      refine ⟨(e₁.symm ⟨j, hj⟩).1, (e₁.symm ⟨j, hj⟩).2, ?_⟩
      simp [σ, (e₁.symm ⟨j, hj⟩).2]
  have hsym : (fun x => f (fun i => x (σ.symm i))) = f := funext (hf σ.symm)
  have h := biasedFourierCoeff_comp_perm μ σ.symm f S
  simp only [Equiv.symm_symm] at h
  rw [hsym, hmap] at h
  exact h

/-- Key Fourier-mass bound for symmetric functions: if `f` is symmetric and `|f x| ≤ 1` everywhere,
then $|\widehat{f_\mu}(S)| \le 1 / \sqrt{\binom{|\iota|}{|S|}}$. -/
theorem IsSymmetric.abs_biasedFourierCoeff_le_inv_sqrt_choose {f : (ι → Bool) → ℝ}
    (hf : IsSymmetric f) {μ : ℝ} (hμ : |μ| < 1) (hbound : ∀ x, |f x| ≤ 1) (S : Finset ι) :
    |biasedFourierCoeff μ f S| ≤ 1 / Real.sqrt (Nat.choose (Fintype.card ι) #S) := by
  have hparseval := biasedExpect_sq_eq_sum_biasedFourierCoeff_sq hμ f
  have hle1 : biasedExpect μ (fun x => f x ^ 2) ≤ 1 := by
    refine biasedExpect_le_const hμ.le fun x => ?_
    have h1 := hbound x
    have h2 : |f x| ^ 2 ≤ 1 ^ 2 := by nlinarith [abs_nonneg (f x)]
    simpa [sq_abs] using h2
  have hsub : ∑ T ∈ (powersetCard #S (univ : Finset ι)), biasedFourierCoeff μ f T ^ 2 ≤
      ∑ T : Finset ι, biasedFourierCoeff μ f T ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun T => sq_nonneg _
  have hconst : ∑ T ∈ (powersetCard #S (univ : Finset ι)), biasedFourierCoeff μ f T ^ 2 =
      (Nat.choose (Fintype.card ι) #S : ℝ) * biasedFourierCoeff μ f S ^ 2 := by
    have hcongr : ∑ T ∈ (powersetCard #S (univ : Finset ι)), biasedFourierCoeff μ f T ^ 2 =
        ∑ _T ∈ (powersetCard #S (univ : Finset ι)), biasedFourierCoeff μ f S ^ 2 := by
      refine Finset.sum_congr rfl fun T hT => ?_
      rw [hf.biasedFourierCoeff_eq_of_card_eq μ (mem_powersetCard.mp hT).2]
    rw [hcongr, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul]
  have hmul : (Nat.choose (Fintype.card ι) #S : ℝ) * biasedFourierCoeff μ f S ^ 2 ≤ 1 := by
    linarith
  have hchoose_pos : (0 : ℝ) < (Nat.choose (Fintype.card ι) #S : ℝ) := by
    exact_mod_cast Nat.choose_pos (card_le_univ S)
  have hsqrt_pos : 0 < Real.sqrt (Nat.choose (Fintype.card ι) #S) := Real.sqrt_pos.mpr hchoose_pos
  have hsq_le : biasedFourierCoeff μ f S ^ 2 ≤
      (1 / Real.sqrt (Nat.choose (Fintype.card ι) #S)) ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt hchoose_pos.le, le_div_iff₀ hchoose_pos]
    linarith
  have habs_sq : |biasedFourierCoeff μ f S| ^ 2 ≤
      (1 / Real.sqrt (Nat.choose (Fintype.card ι) #S)) ^ 2 := by
    simpa [sq_abs] using hsq_le
  nlinarith [abs_nonneg (biasedFourierCoeff μ f S), div_nonneg zero_le_one hsqrt_pos.le]

end BiasedFourier

/-! ### Weight indicators and Claim 13 -/

section WeightIndicators

/-- The weight-`w` indicator function $\mathbf{1}_w : \{\pm 1\}^t \to \{0, 1\}$, returning `1` iff
exactly `w` coordinates equal `+1` (`false` in `Bool` convention). -/
@[expose] def weightIndicator (t w : ℕ) (x : Fin t → Bool) : ℝ :=
  if #{i : Fin t | x i = false} = w then 1 else 0

/-- The threshold indicator function $\mathbf{1}_{>w} : \{\pm 1\}^{t+1} \to \{0, 1\}$, returning
`1` iff strictly more than `w` coordinates equal `+1` (`false` in `Bool` convention). -/
@[expose] def weightGtIndicator (t w : ℕ) (x : Fin (t + 1) → Bool) : ℝ :=
  if w < #{i : Fin (t + 1) | x i = false} then 1 else 0

theorem weightGtIndicator_apply (t w : ℕ) (x : Fin (t + 1) → Bool) :
    weightGtIndicator t w x = if w < #{i : Fin (t + 1) | x i = false} then 1 else 0 := rfl

private lemma card_false_cons (t : ℕ) (b : Bool) (x : Fin t → Bool) :
    #{i : Fin (t + 1) | (Fin.cons b x : Fin (t + 1) → Bool) i = false} =
      (if b = false then 1 else 0) + #{i : Fin t | x i = false} := by
  classical
  have hsplit : (univ.filter fun i : Fin (t + 1) =>
      (Fin.cons b x : Fin (t + 1) → Bool) i = false) =
      (if b = false then {0} else ∅) ∪
        (univ.filter fun i : Fin t => x i = false).map (Fin.succEmb t) := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · cases b <;> simp
    · cases b <;> simp
  rw [hsplit, card_union_of_disjoint]
  · rw [card_map]
    cases b <;> simp
  · cases b <;> simp

theorem weightIndicator_eq_sub_weightGtIndicator (t w : ℕ) (x : Fin t → Bool) :
    weightIndicator t w x =
      weightGtIndicator t w (Fin.cons false x) - weightGtIndicator t w (Fin.cons true x) := by
  simp only [weightIndicator, weightGtIndicator, card_false_cons, ite_true, Bool.true_eq_false,
    ite_false, zero_add]
  by_cases hw : #{i : Fin t | x i = false} = w
  · rw [ite_eq_left hw, hw, ite_eq_left (by omega), ite_eq_right (by omega)]; ring
  · rw [ite_eq_right hw]
    by_cases hlt : w < #{i : Fin t | x i = false}
    · rw [ite_eq_left (by omega), ite_eq_left hlt]; ring
    · rw [ite_eq_right (by omega), ite_eq_right hlt]; ring

private lemma biasedChi_cons_sub {t : ℕ} {μ : ℝ} (T : Finset (Fin (t + 1))) (x : Fin t → Bool) :
    biasedChi μ T (Fin.cons false x) - biasedChi μ T (Fin.cons true x) =
      if (0 : Fin (t + 1)) ∈ T then
        (2 / Real.sqrt (1 - μ ^ 2)) *
          biasedChi μ ((T.erase 0).preimage Fin.succ (Fin.succ_injective t).injOn) x
      else 0 := by
  classical
  by_cases h0 : (0 : Fin (t + 1)) ∈ T
  · rw [ite_eq_left h0]
    have hprod : ∀ b : Bool, biasedChi μ T (Fin.cons b x) =
        biasedCoord μ b *
          biasedChi μ ((T.erase 0).preimage Fin.succ (Fin.succ_injective t).injOn) x := by
      intro b
      unfold biasedChi
      rw [← mul_prod_erase T _ h0]
      simp only [Fin.cons_zero]
      congr 1
      refine Finset.prod_bij (fun (i : Fin (t + 1)) hi =>
          Fin.pred i (mem_erase.mp hi).1) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [mem_preimage, Fin.succ_pred]
        exact hi
      · intro i₁ hi₁ i₂ hi₂ h
        have h' := congrArg Fin.succ h
        simpa only [Fin.succ_pred] using h'
      · intro j hj
        refine ⟨Fin.succ j, mem_preimage.mp hj, Fin.pred_succ j⟩
      · intro i hi
        have hne : i ≠ 0 := (mem_erase.mp hi).1
        have hcs : (Fin.cons b x : Fin (t + 1) → Bool) i = x (Fin.pred i hne) := by
          have := Fin.cons_succ (α := fun _ => Bool) b x (Fin.pred i hne)
          rwa [Fin.succ_pred] at this
        rw [hcs]
    rw [hprod false, hprod true, ← sub_mul]
    congr 1
    simp only [biasedCoord, signVal_false, signVal_true]
    ring
  · rw [ite_eq_right h0]
    have hEq : biasedChi μ T (Fin.cons false x) = biasedChi μ T (Fin.cons true x) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ 0 := fun heq => h0 (heq ▸ hi)
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hne
      simp
    linarith

/-- **Claim 13 (repaired with the exact factor of `2`)**: for every $S \subseteq [t]$ and
$|\mu| < 1$,
$$\widehat{(\mathbf{1}_w)_\mu}(S) =
  \frac{2}{\sqrt{1 - \mu^2}} \widehat{(\mathbf{1}_{>w})_\mu}(S \cup \{0\}).$$
See `claim13_literal_counterexample` for a disproof of the unscaled formula without the factor
of `2`. -/
theorem claim13_biasedFourierCoeff_weightIndicator {t w : ℕ} {μ : ℝ} (hμ : |μ| < 1)
    (S : Finset (Fin t)) :
    biasedFourierCoeff μ (weightIndicator t w) S =
      (2 / Real.sqrt (1 - μ ^ 2)) *
        biasedFourierCoeff μ (weightGtIndicator t w) (insert 0 (S.map (Fin.succEmb t))) := by
  have hexp : ∀ x : Fin t → Bool, weightIndicator t w x =
      ∑ T : Finset (Fin t),
        ((2 / Real.sqrt (1 - μ ^ 2)) *
          biasedFourierCoeff μ (weightGtIndicator t w) (insert 0 (T.map (Fin.succEmb t)))) *
        biasedChi μ T x := by
    intro x
    rw [weightIndicator_eq_sub_weightGtIndicator,
      ← sum_biasedFourierCoeff_mul_biasedChi hμ (weightGtIndicator t w) (Fin.cons false x),
      ← sum_biasedFourierCoeff_mul_biasedChi hμ (weightGtIndicator t w) (Fin.cons true x),
      ← Finset.sum_sub_distrib]
    have hrew : ∑ T : Finset (Fin (t + 1)),
        (biasedFourierCoeff μ (weightGtIndicator t w) T * biasedChi μ T (Fin.cons false x) -
         biasedFourierCoeff μ (weightGtIndicator t w) T * biasedChi μ T (Fin.cons true x)) =
        ∑ T ∈ (univ : Finset (Finset (Fin (t + 1)))).filter (fun T => (0 : Fin (t + 1)) ∈ T),
          biasedFourierCoeff μ (weightGtIndicator t w) T *
            ((2 / Real.sqrt (1 - μ ^ 2)) *
              biasedChi μ ((T.erase 0).preimage Fin.succ (Fin.succ_injective t).injOn) x) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [← mul_sub, biasedChi_cons_sub]
      by_cases h0 : (0 : Fin (t + 1)) ∈ T
      · simp [h0]
      · simp [h0]
    rw [hrew]
    refine Finset.sum_bij
      (fun T _ => (T.erase 0).preimage Fin.succ (Fin.succ_injective t).injOn) ?_ ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro T₁ hT₁ T₂ hT₂ heq
      have h01 : (0 : Fin (t + 1)) ∈ T₁ := (mem_filter.mp hT₁).2
      have h02 : (0 : Fin (t + 1)) ∈ T₂ := (mem_filter.mp hT₂).2
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [h01, h02]
      · have hj : j ∈ (T₁.erase 0).preimage Fin.succ (Fin.succ_injective t).injOn ↔
            j ∈ (T₂.erase 0).preimage Fin.succ (Fin.succ_injective t).injOn := by rw [heq]
        simpa [Fin.succ_ne_zero] using hj
    · intro U _
      refine ⟨insert 0 (U.map (Fin.succEmb t)),
        mem_filter.mpr ⟨mem_univ _, mem_insert_self _ _⟩, ?_⟩
      ext j
      simp [Fin.succ_ne_zero]
    · intro T hT
      have h0 : (0 : Fin (t + 1)) ∈ T := (mem_filter.mp hT).2
      have hT_eq : insert 0 (((T.erase 0).preimage Fin.succ
          (Fin.succ_injective t).injOn).map (Fin.succEmb t)) = T := by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [h0]
        · simp [Fin.succ_ne_zero]
      rw [hT_eq]
      ring
  unfold biasedFourierCoeff
  simp_rw [hexp, Finset.sum_mul]
  rw [biasedExpect_sum]
  have hterm : ∀ T : Finset (Fin t),
      biasedExpect μ (fun x =>
        ((2 / Real.sqrt (1 - μ ^ 2)) *
          biasedFourierCoeff μ (weightGtIndicator t w) (insert 0 (T.map (Fin.succEmb t)))) *
        biasedChi μ T x * biasedChi μ S x) =
      if T = S then
        (2 / Real.sqrt (1 - μ ^ 2)) *
          biasedFourierCoeff μ (weightGtIndicator t w) (insert 0 (T.map (Fin.succEmb t)))
      else 0 := by
    intro T
    have hassoc : (fun x =>
        ((2 / Real.sqrt (1 - μ ^ 2)) *
          biasedFourierCoeff μ (weightGtIndicator t w) (insert 0 (T.map (Fin.succEmb t)))) *
        biasedChi μ T x * biasedChi μ S x) =
      fun x => ((2 / Real.sqrt (1 - μ ^ 2)) *
          biasedFourierCoeff μ (weightGtIndicator t w) (insert 0 (T.map (Fin.succEmb t)))) *
        (biasedChi μ T x * biasedChi μ S x) := funext fun x => by ring
    rw [hassoc, biasedExpect_const_mul, biasedExpect_biasedChi_mul hμ]
    split_ifs <;> ring
  simp_rw [hterm]
  simp [biasedFourierCoeff]

/-- Counterexample to the unscaled literal statement of Claim 13 (missing factor of `2`):
at `t = 1, w = 0, μ = 0, S = ∅`, $\widehat{\mathbf{1}_0}(\emptyset) = 1/2$ whereas
$\widehat{\mathbf{1}_{>0}}(\{0\}) / \sqrt{1 - 0^2} = 1/4$. -/
theorem claim13_literal_counterexample :
    biasedFourierCoeff 0 (weightIndicator 1 0) ∅ ≠
      (1 / Real.sqrt (1 - (0 : ℝ) ^ 2)) *
        biasedFourierCoeff 0 (weightGtIndicator 1 0)
          (insert 0 ((∅ : Finset (Fin 1)).map (Fin.succEmb 1))) := by
  have hrep := claim13_biasedFourierCoeff_weightIndicator (t := 1) (w := 0) (μ := 0)
    (by norm_num) (∅ : Finset (Fin 1))
  have hval : biasedFourierCoeff 0 (weightIndicator 1 0) ∅ = 1 / 2 := by
    rw [biasedFourierCoeff_empty, biasedExpect_zero, Fintype.expect_eq_sum_div_card]
    have hcard : Fintype.card (Fin 1 → Bool) = 2 := by simp
    rw [hcard]
    have hsum : ∑ x : Fin 1 → Bool, weightIndicator 1 0 x = 1 := by
      have huniv : (univ : Finset (Fin 1 → Bool)) = {fun _ => false, fun _ => true} := by
        ext x
        simp only [mem_univ, mem_insert, mem_singleton, true_iff]
        cases hx : x 0
        · left; funext i; rw [Fin.fin_one_eq_zero i, hx]
        · right; funext i; rw [Fin.fin_one_eq_zero i, hx]
      rw [huniv, Finset.sum_pair (by intro h; have := congrFun h 0; simp at this)]
      have h0 : weightIndicator 1 0 (fun _ => false) = 0 := by
        simp [weightIndicator]
      have h1 : weightIndicator 1 0 (fun _ => true) = 1 := by
        simp [weightIndicator]
      rw [h0, h1, zero_add]
    rw [hsum]
    norm_num
  intro hbad
  norm_num at hrep hbad
  linarith

theorem isSymmetric_weightIndicator (t w : ℕ) : IsSymmetric (weightIndicator t w) := by
  intro σ x
  simp only [weightIndicator]
  congr 1
  congr 1
  refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
  · intro i hi; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
  · intro _ _ _ _ h; exact σ.injective h
  · intro j hj
    refine ⟨σ.symm j, mem_filter.mpr ⟨mem_univ _, ?_⟩, σ.apply_symm_apply j⟩
    simpa [σ.apply_symm_apply] using (mem_filter.mp hj).2

theorem isSymmetric_weightGtIndicator (t w : ℕ) : IsSymmetric (weightGtIndicator t w) := by
  intro σ x
  simp only [weightGtIndicator]
  congr 1
  congr 1
  refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
  · intro i hi; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
  · intro _ _ _ _ h; exact σ.injective h
  · intro j hj
    refine ⟨σ.symm j, mem_filter.mpr ⟨mem_univ _, ?_⟩, σ.apply_symm_apply j⟩
    simpa [σ.apply_symm_apply] using (mem_filter.mp hj).2

/-- Exact closed form for the level-1 uniform Fourier coefficient of `weightIndicator n w`:
$$\widehat{\mathbf{1}_w}(\{i\}) = \frac{2w - n}{n \cdot 2^n} \binom{n}{w}.$$ -/
theorem fourierCoeff_weightIndicator_singleton {n w : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    fourierCoeff (weightIndicator n w) {i} =
      ((2 * (w : ℝ) - (n : ℝ)) / (n : ℝ)) * (Nat.choose n w : ℝ) / 2 ^ n := by
  rw [fourierCoeff_eq_sum]
  simp only [Fintype.card_fin]
  have hsum_all : ∑ x : Fin n → Bool, weightIndicator n w x *
      (∑ j : Fin n, signVal (x j)) =
      (Nat.choose n w : ℝ) * (2 * (w : ℝ) - (n : ℝ)) := by
    have hinner : ∀ x : Fin n → Bool, weightIndicator n w x * ∑ j : Fin n, signVal (x j) =
        if #{j : Fin n | x j = false} = w then 2 * (w : ℝ) - (n : ℝ) else 0 := by
      intro x
      unfold weightIndicator
      by_cases hx : #{j : Fin n | x j = false} = w
      · rw [ite_eq_left hx, ite_eq_left hx, one_mul]
        have hsign : ∀ j : Fin n, signVal (x j) = if x j = false then (1 : ℝ) else -1 := by
          intro j; cases x j <;> simp
        simp_rw [hsign, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg_one]
        have hcomp : #{j : Fin n | ¬ x j = false} = n - #{j : Fin n | x j = false} := by
          have hadd := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
            (p := fun j => x j = false)
          rw [Finset.card_univ, Fintype.card_fin] at hadd
          omega
        rw [hcomp, hx]
        have hwn : w ≤ n := by
          rw [← hx]
          exact (card_filter_le _ _).trans (by simp)
        rw [Nat.cast_sub hwn]
        ring
      · rw [ite_eq_right hx, ite_eq_right hx, zero_mul]
    simp_rw [hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul]
    congr 1
    have hcard : #{x : Fin n → Bool | #{j : Fin n | x j = false} = w} = Nat.choose n w := by
      have hpc : #(powersetCard w (univ : Finset (Fin n))) = Nat.choose n w := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rw [← hpc]
      refine Finset.card_bij (fun x _ => univ.filter fun j => x j = false) ?_ ?_ ?_
      · intro x hx
        exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hx).2⟩
      · intro x₁ _ x₂ _ heq
        funext j
        have hj : j ∈ univ.filter (fun k => x₁ k = false) ↔
            j ∈ univ.filter (fun k => x₂ k = false) := by rw [heq]
        simp only [mem_filter, mem_univ, true_and] at hj
        cases h1 : x₁ j <;> cases h2 : x₂ j <;> simp_all
      · intro S hS
        refine ⟨fun j => decide (j ∉ S), mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
        · convert (mem_powersetCard.mp hS).2 using 2
          ext j; simp
        · ext j; simp
    exact_mod_cast hcard
  have hsym_sum : ∑ j : Fin n, ∑ x : Fin n → Bool, weightIndicator n w x * signVal (x j) =
      (n : ℝ) * ∑ x : Fin n → Bool, weightIndicator n w x * chi ℝ {i} x := by
    have heq : ∀ j : Fin n,
        ∑ x : Fin n → Bool, weightIndicator n w x * signVal (x j) =
        ∑ x : Fin n → Bool, weightIndicator n w x * chi ℝ {i} x := by
      intro j
      have h1 : fourierCoeff (weightIndicator n w) {j} =
          fourierCoeff (weightIndicator n w) {i} := by
        rw [← biasedFourierCoeff_zero, ← biasedFourierCoeff_zero]
        exact (isSymmetric_weightIndicator n w).biasedFourierCoeff_eq_of_card_eq 0 (by simp)
      rw [fourierCoeff_eq_sum, fourierCoeff_eq_sum, Fintype.card_fin] at h1
      have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
      have h3 := (div_left_inj₀ h2).mp h1
      simpa [chi_singleton] using h3
    simp_rw [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hswap : ∑ j : Fin n, ∑ x : Fin n → Bool, weightIndicator n w x * signVal (x j) =
      ∑ x : Fin n → Bool, weightIndicator n w x * ∑ j : Fin n, signVal (x j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hchi : ∑ x : Fin n → Bool, weightIndicator n w x * chi ℝ {i} x =
      ((2 * (w : ℝ) - (n : ℝ)) / (n : ℝ)) * (Nat.choose n w : ℝ) := by
    have hcomb : (n : ℝ) * ∑ x : Fin n → Bool, weightIndicator n w x * chi ℝ {i} x =
        (Nat.choose n w : ℝ) * (2 * (w : ℝ) - (n : ℝ)) := by
      rw [← hsym_sum, hswap, hsum_all]
    field_simp
    linarith
  rw [hchi]

end WeightIndicators

end Papers.lipics_icalp_2022_43
