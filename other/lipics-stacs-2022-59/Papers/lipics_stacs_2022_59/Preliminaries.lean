module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Williamson, "Sharp
   Indistinguishability Bounds from Non-Uniform Approximations", lipics-stacs-2022-59, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2022.59. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Data.BitString.Weight
public import CslibFrontier.Probability.StatisticalDistance
public import Mathlib.Analysis.Real.Pi.Wallis
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries: Discrete Grids, Symmetric Distributions, and Factorial Bounds

This module defines the discrete evaluation grids $D_n^{\text{out}}$ and $D_n^{\text{in}}$
(Equations (1)–(2)), symmetric functions and probability distributions over $\{0, 1\}^n$,
$j$-wise indistinguishability, marginal statistical distance, Facts 5 and 6, factorial and
Wallis/Stirling estimates (Section 2.2), and Claim 20 (Appendix A).
-/

public section

namespace Papers.lipics_stacs_2022_59

open Finset
open Cslib Cslib.BitString
open scoped BigOperators Cslib.Probability.PMF Nat

/-! ### Discrete evaluation grids $D_n^{\text{out}}$ and $D_n^{\text{in}}$ -/

/-- The `i`-th point `-1 + 2 * i / n` of $D_n^{\text{out}}$. -/
@[expose] noncomputable def gridOutPt (n : ℕ) (i : ℕ) : ℝ :=
  -1 + 2 * (i : ℝ) / (n : ℝ)

/-- The `i`-th point `-1 + (2 * i + 1) / n` of $D_n^{\text{in}}$. -/
@[expose] noncomputable def gridInPt (n : ℕ) (i : ℕ) : ℝ :=
  -1 + (2 * (i : ℝ) + 1) / (n : ℝ)

/-- The outer discrete grid $D_n^{\text{out}} = \{-1, -1 + 2/n, \dots, 1\}$. -/
@[expose] noncomputable def gridOut (n : ℕ) : Finset ℝ :=
  (Finset.range (n + 1)).image (gridOutPt n)

/-- The inner discrete grid $D_n^{\text{in}} = \{-1 + 1/n, -1 + 3/n, \dots, 1 - 1/n\}$. -/
@[expose] noncomputable def gridIn (n : ℕ) : Finset ℝ :=
  (Finset.range n).image (gridInPt n)

/-- Weight-to-grid map $\phi(h) = 1 - 2 h / n$ sending Hamming weight $h \in \{0, \dots, n\}$ to
$D_n^{\text{out}}$. -/
@[expose] noncomputable def weightToGrid (n : ℕ) (h : ℕ) : ℝ :=
  1 - 2 * (h : ℝ) / (n : ℝ)

lemma gridOutPt_apply (n i : ℕ) : gridOutPt n i = -1 + 2 * (i : ℝ) / (n : ℝ) := rfl

lemma gridInPt_apply (n i : ℕ) : gridInPt n i = -1 + (2 * (i : ℝ) + 1) / (n : ℝ) := rfl

lemma gridOut_eq_image (n : ℕ) : gridOut n = (Finset.range (n + 1)).image (gridOutPt n) := rfl

lemma gridIn_eq_image (n : ℕ) : gridIn n = (Finset.range n).image (gridInPt n) := rfl

lemma weightToGrid_apply (n h : ℕ) : weightToGrid n h = 1 - 2 * (h : ℝ) / (n : ℝ) := rfl

lemma gridOutPt_injective {n : ℕ} (hn : 0 < n) : Function.Injective (gridOutPt n) := by
  intro i j hij
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [gridOutPt, add_right_inj] at hij
  have : (2 : ℝ) * (i : ℝ) = 2 * (j : ℝ) := (div_left_inj₀ hn').mp hij
  exact Nat.cast_injective (mul_left_cancel₀ two_ne_zero this)

lemma gridInPt_injective {n : ℕ} (hn : 0 < n) : Function.Injective (gridInPt n) := by
  intro i j hij
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [gridInPt, add_right_inj] at hij
  have h1 : 2 * (i : ℝ) + 1 = 2 * (j : ℝ) + 1 := (div_left_inj₀ hn').mp hij
  have h2 : (i : ℝ) = (j : ℝ) := by linarith
  exact Nat.cast_injective h2

theorem card_gridOut {n : ℕ} (hn : 0 < n) : (gridOut n).card = n + 1 := by
  rw [gridOut, Finset.card_image_of_injective _ (gridOutPt_injective hn), Finset.card_range]

theorem card_gridIn {n : ℕ} (hn : 0 < n) : (gridIn n).card = n := by
  rw [gridIn, Finset.card_image_of_injective _ (gridInPt_injective hn), Finset.card_range]

lemma gridOutPt_eq_scale_gridInPt {n : ℕ} (hn : 0 < n) (i : ℕ) :
    gridOutPt n i = ((n + 1 : ℝ) / (n : ℝ)) * gridInPt (n + 1) i := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
  simp only [gridOutPt, gridInPt, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

/-- Equation (1): $D_n^{\text{out}} = \{\frac{n+1}{n} x : x \in D_{n+1}^{\text{in}}\}$. -/
theorem gridOut_eq_image_gridIn {n : ℕ} (hn : 0 < n) :
    gridOut n = (gridIn (n + 1)).image (fun x => ((n + 1 : ℝ) / (n : ℝ)) * x) := by
  rw [gridOut, gridIn, Finset.image_image]
  refine Finset.image_congr fun i _ => ?_
  exact gridOutPt_eq_scale_gridInPt hn i

lemma gridInPt_eq_gridOutPt_sub {n : ℕ} (hn : 0 < n) (i : ℕ) :
    gridInPt n i = gridOutPt n (i + 1) - 1 / (n : ℝ) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [gridInPt, gridOutPt, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

/-- Equation (2): $D_n^{\text{in}} \subset \{x - 1/n : x \in D_n^{\text{out}}\}$. -/
theorem gridIn_subset_shift_gridOut {n : ℕ} (hn : 0 < n) :
    gridIn n ⊆ (gridOut n).image (fun x => x - 1 / (n : ℝ)) := by
  intro t ht
  rw [gridIn, Finset.mem_image] at ht
  obtain ⟨i, hi, rfl⟩ := ht
  rw [Finset.mem_range] at hi
  rw [Finset.mem_image]
  refine ⟨gridOutPt n (i + 1), ?_, (gridInPt_eq_gridOutPt_sub hn i).symm⟩
  rw [gridOut, Finset.mem_image]
  exact ⟨i + 1, Finset.mem_range.mpr (by omega), rfl⟩

lemma weightToGrid_eq_gridOutPt {n h : ℕ} (hn : 0 < n) (hh : h ≤ n) :
    weightToGrid n h = gridOutPt n (n - h) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [weightToGrid, gridOutPt, Nat.cast_sub hh]
  field_simp
  ring

lemma weightToGrid_mem_gridOut {n h : ℕ} (hn : 0 < n) (hh : h ≤ n) :
    weightToGrid n h ∈ gridOut n := by
  rw [weightToGrid_eq_gridOutPt hn hh, gridOut, Finset.mem_image]
  exact ⟨n - h, Finset.mem_range.mpr (by omega), rfl⟩

lemma gridInPt_symm {n i : ℕ} (hn : 0 < n) (hi : i < n) :
    gridInPt n (n - 1 - i) = -gridInPt n i := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hi1 : i ≤ n - 1 := Nat.le_sub_one_of_lt hi
  have h1n : 1 ≤ n := hn
  simp only [gridInPt, Nat.cast_sub hi1, Nat.cast_sub h1n, Nat.cast_one]
  field_simp
  ring

/-! ### Symmetric functions, symmetric distributions, marginals, and indistinguishability -/

/-- A function on `{0, 1}^ι` is symmetric if it depends only on the Hamming weight of its input. -/
@[expose] def IsSymmetricFun {ι α : Type*} [Fintype ι] (f : (ι → Bool) → α) : Prop :=
  ∀ x y : ι → Bool, weight x = weight y → f x = f y

/-- A probability distribution over `{0, 1}^ι` is symmetric if its PMF depends only on the Hamming
weight. -/
@[expose] def IsSymmetricPMF {ι : Type*} [Fintype ι] (μ : PMF (ι → Bool)) : Prop :=
  ∀ x y : ι → Bool, weight x = weight y → μ x = μ y

/-- Restriction of a bitstring `x : Fin n → Bool` to a subset `S : Finset (Fin n)`. -/
@[expose] def restrictBits {n : ℕ} (S : Finset (Fin n)) (x : BitString n) : S → Bool :=
  fun i => x i.1

/-- Marginal distribution of `μ : PMF (BitString n)` on coordinate subset `S`. -/
@[expose] noncomputable def marginal {n : ℕ} (μ : PMF (BitString n)) (S : Finset (Fin n)) :
    PMF (S → Bool) :=
  μ.map (restrictBits S)

/-- Two distributions `μ, ν` over `{0, 1}^n` are perfectly `j`-wise indistinguishable if all
marginals on subsets of size at most `j` are identical. -/
@[expose] def IsIndistinguishable {n : ℕ} (j : ℕ) (μ ν : PMF (BitString n)) : Prop :=
  ∀ S : Finset (Fin n), S.card ≤ j → marginal μ S = marginal ν S

/-- Expectation of a real-valued function under a finite `PMF`. -/
@[expose] noncomputable def pmfExpect {α : Type*} [Fintype α] (μ : PMF α) (f : α → ℝ) : ℝ :=
  ∑ x : α, (μ x).toReal * f x

/-- Signed distinguishing advantage `E_{X ~ μ}[T(X)] - E_{Y ~ ν}[T(Y)]` of a real-valued test. -/
@[expose] noncomputable def signedAdvantage {α : Type*} [Fintype α]
    (μ ν : PMF α) (T : α → ℝ) : ℝ :=
  pmfExpect μ T - pmfExpect ν T

/-- Distinguishing advantage `|E_{X ~ μ}[T(X)] - E_{Y ~ ν}[T(Y)]|` of a Boolean test
`T : α → Bool` (read as `{0, 1}`). -/
@[expose] noncomputable def boolAdvantage {α : Type*} [Fintype α]
    (μ ν : PMF α) (T : α → Bool) : ℝ :=
  |pmfExpect μ (fun x => bitVal ℝ (T x)) - pmfExpect ν (fun x => bitVal ℝ (T x))|

lemma restrictBits_apply {n : ℕ} (S : Finset (Fin n)) (x : BitString n) (i : S) :
    restrictBits S x i = x i.1 := rfl

lemma marginal_eq_map {n : ℕ} (μ : PMF (BitString n)) (S : Finset (Fin n)) :
    marginal μ S = μ.map (restrictBits S) := rfl

lemma pmfExpect_eq_sum {α : Type*} [Fintype α] (μ : PMF α) (f : α → ℝ) :
    pmfExpect μ f = ∑ x : α, (μ x).toReal * f x := rfl

lemma signedAdvantage_eq_sub {α : Type*} [Fintype α] (μ ν : PMF α) (T : α → ℝ) :
    signedAdvantage μ ν T = pmfExpect μ T - pmfExpect ν T := rfl

lemma boolAdvantage_eq_abs_sub {α : Type*} [Fintype α] (μ ν : PMF α) (T : α → Bool) :
    boolAdvantage μ ν T =
      |pmfExpect μ (fun x => bitVal ℝ (T x)) - pmfExpect ν (fun x => bitVal ℝ (T x))| := rfl

lemma pmfExpect_map {α β : Type*} [Fintype α] [Fintype β]
    (μ : PMF α) (g : α → β) (f : β → ℝ) :
    pmfExpect (μ.map g) f = pmfExpect μ (f ∘ g) := by
  classical
  simp only [pmfExpect, PMF.map_apply, tsum_fintype]
  have hterm : ∀ b : β,
      (∑ a : α, if b = g a then μ a else 0).toReal =
        ∑ a : α, if b = g a then (μ a).toReal else 0 := by
    intro b
    rw [ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs <;> simp
    · intro a _
      split_ifs
      · exact μ.apply_ne_top a
      · exact ENNReal.zero_ne_top
  simp_rw [hterm, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [Function.comp]

lemma pmfExpect_add {α : Type*} [Fintype α] (μ : PMF α) (f g : α → ℝ) :
    pmfExpect μ (fun x => f x + g x) = pmfExpect μ f + pmfExpect μ g := by
  simp only [pmfExpect, mul_add, Finset.sum_add_distrib]

lemma pmfExpect_sub {α : Type*} [Fintype α] (μ : PMF α) (f g : α → ℝ) :
    pmfExpect μ (fun x => f x - g x) = pmfExpect μ f - pmfExpect μ g := by
  simp only [pmfExpect, mul_sub, Finset.sum_sub_distrib]

lemma pmfExpect_const_mul {α : Type*} [Fintype α] (μ : PMF α) (c : ℝ) (f : α → ℝ) :
    pmfExpect μ (fun x => c * f x) = c * pmfExpect μ f := by
  simp only [pmfExpect, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

lemma pmfExpect_const {α : Type*} [Fintype α] (μ : PMF α) (c : ℝ) :
    pmfExpect μ (fun _ => c) = c := by
  rw [pmfExpect, ← Finset.sum_mul]
  have h1 : ∑ x : α, (μ x).toReal = 1 := by
    rw [← ENNReal.toReal_one, ← μ.tsum_coe, tsum_fintype,
      ENNReal.toReal_sum fun a _ => μ.apply_ne_top a]
  rw [h1, one_mul]

lemma isIndistinguishable_zero {n : ℕ} (μ ν : PMF (BitString n)) :
    IsIndistinguishable 0 μ ν := by
  intro S hS
  have hSe : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS)
  subst hSe
  ext x
  have htriv : ∀ a : BitString n, x = restrictBits ∅ a :=
    fun a => funext fun ⟨_, hi⟩ => by simp at hi
  simp only [marginal, PMF.map_apply]
  refine (tsum_congr fun a => ?_).trans
    (μ.tsum_coe.trans (ν.tsum_coe.symm.trans (tsum_congr fun a => ?_)))
  · split_ifs with h
    · rfl
    · exact (h (htriv a)).elim
  · split_ifs with h
    · rfl
    · exact (h (htriv a)).elim

lemma isIndistinguishable_mono {n j₁ j₂ : ℕ} (h : j₁ ≤ j₂) {μ ν : PMF (BitString n)}
    (hind : IsIndistinguishable j₂ μ ν) : IsIndistinguishable j₁ μ ν :=
  fun S hS => hind S (hS.trans h)

/-- Any two bitstrings of the same Hamming weight on a finite type are related by a coordinate
permutation. -/
lemma exists_perm_comp_eq_of_weight_eq {ι : Type*} [Fintype ι]
    {x y : ι → Bool} (hxy : weight x = weight y) :
    ∃ σ : Equiv.Perm ι, (fun i => x (σ i)) = y := by
  classical
  let Sx : Finset ι := Finset.univ.filter (fun i => x i = true)
  let Sy : Finset ι := Finset.univ.filter (fun i => y i = true)
  have hcard : Sx.card = Sy.card := hxy
  have hcardc : Sxᶜ.card = Syᶜ.card := by
    simp only [Finset.card_compl, hcard]
  let e1 := Finset.equivOfCardEq hcard.symm
  let e2 := Finset.equivOfCardEq hcardc.symm
  let σ : Equiv.Perm ι :=
    { toFun := fun i => if h : i ∈ Sy then (e1 ⟨i, h⟩).1 else (e2 ⟨i, by simp [h]⟩).1
      invFun := fun i => if h : i ∈ Sx then (e1.symm ⟨i, h⟩).1 else (e2.symm ⟨i, by simp [h]⟩).1
      left_inv := fun i => by
        by_cases h : i ∈ Sy
        · have h1 : (e1 ⟨i, h⟩).1 ∈ Sx := (e1 ⟨i, h⟩).2
          simp [h, h1]
        · have h2 : (e2 ⟨i, by simp [h]⟩).1 ∉ Sx := Finset.mem_compl.mp (e2 ⟨i, by simp [h]⟩).2
          simp [h, h2]
      right_inv := fun i => by
        by_cases h : i ∈ Sx
        · have h1 : (e1.symm ⟨i, h⟩).1 ∈ Sy := (e1.symm ⟨i, h⟩).2
          simp [h, h1]
        · have h2 : (e2.symm ⟨i, by simp [h]⟩).1 ∉ Sy :=
            Finset.mem_compl.mp (e2.symm ⟨i, by simp [h]⟩).2
          simp [h, h2] }
  refine ⟨σ, funext fun i => ?_⟩
  by_cases h : i ∈ Sy
  · have hy : y i = true := (Finset.mem_filter.mp h).2
    have hx : x (σ i) = true := by
      have hmem : σ i ∈ Sx := by simp only [σ, Equiv.coe_fn_mk, h, ↓reduceDIte]; exact (e1 ⟨i, h⟩).2
      exact (Finset.mem_filter.mp hmem).2
    rw [hx, hy]
  · have hy : y i = false := by
      have : y i ≠ true := fun ht => h (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ht⟩)
      cases hyi : y i <;> simp_all
    have hx : x (σ i) = false := by
      have hmem : σ i ∈ Sxᶜ := by
        simp only [σ, Equiv.coe_fn_mk, h, ↓reduceDIte]; exact (e2 ⟨i, by simp [h]⟩).2
      have hnot : σ i ∉ Sx := by simpa using hmem
      have : x (σ i) ≠ true := fun ht => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
      cases hxi : x (σ i) <;> simp_all
    rw [hx, hy]

lemma isSymmetricPMF_iff_perm {ι : Type*} [Fintype ι] (μ : PMF (ι → Bool)) :
    IsSymmetricPMF μ ↔ ∀ (σ : Equiv.Perm ι) (x : ι → Bool), μ (x ∘ σ) = μ x := by
  constructor
  · intro hμ σ x
    exact hμ (x ∘ σ) x (weight_comp_equiv x σ)
  · intro hperm x y hxy
    obtain ⟨σ, rfl⟩ := exists_perm_comp_eq_of_weight_eq hxy
    exact (hperm σ x).symm

/-- **Fact 5**: Any marginal `μ|_S` of a symmetric distribution `μ` over `{0, 1}^n` is also
symmetric. -/
theorem fact5_isSymmetricPMF_marginal {n : ℕ} {μ : PMF (BitString n)}
    (hμ : IsSymmetricPMF μ) (S : Finset (Fin n)) :
    IsSymmetricPMF (marginal μ S) := by
  classical
  intro u v huv
  obtain ⟨σS, hσS⟩ := exists_perm_comp_eq_of_weight_eq huv
  -- Extend `σS : Equiv.Perm S` to `σ : Equiv.Perm (Fin n)` fixing `Sᶜ`
  let σ : Equiv.Perm (Fin n) := Equiv.Perm.ofSubtype σS
  have hσ_mem : ∀ i : S, σ i.1 = (σS i).1 := fun i => Equiv.Perm.ofSubtype_apply_coe σS i
  simp only [marginal, PMF.map_apply, tsum_fintype]
  refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl Bool)).symm _ _ fun x => ?_
  have hrestrict : restrictBits S ((Equiv.arrowCongr σ (Equiv.refl Bool)).symm x) =
      fun i => restrictBits S x (σS i) := by
    funext i
    simp [restrictBits, Equiv.arrowCongr, hσ_mem]
  have hcond : (u = restrictBits S x) ↔
      (v = restrictBits S ((Equiv.arrowCongr σ (Equiv.refl Bool)).symm x)) := by
    rw [hrestrict, ← hσS]
    constructor
    · intro h; funext i; rw [h]
    · intro h
      funext i
      have := congr_fun h (σS.symm i)
      simpa using this
  have hμeq : μ ((Equiv.arrowCongr σ (Equiv.refl Bool)).symm x) = μ x := by
    exact hμ _ x (weight_comp_equiv x σ)
  by_cases hc : u = restrictBits S x
  · simp only [hc, hcond.mp hc, ↓reduceIte, hμeq]
  · simp only [hc, mt hcond.mpr hc, ↓reduceIte]

/-- For any two distributions `μ, ν` and any test `T : α → ℝ` with values in `[0, 1]`, the
signed advantage is at most the statistical distance `dist μ ν`. -/
theorem signedAdvantage_le_dist {α : Type*} [Fintype α] (μ ν : PMF α) (T : α → ℝ)
    (hT0 : ∀ x, 0 ≤ T x) (hT1 : ∀ x, T x ≤ 1) :
    signedAdvantage μ ν T ≤ dist μ ν := by
  classical
  rw [signedAdvantage, pmfExpect, pmfExpect, ← Finset.sum_sub_distrib,
    Cslib.Probability.PMF.dist_eq_sum_filter_lt]
  have hle : ∀ x : α,
      (μ x).toReal * T x - (ν x).toReal * T x ≤
        if (ν x).toReal < (μ x).toReal then (μ x).toReal - (ν x).toReal else 0 := by
    intro x
    rw [← sub_mul]
    split_ifs with h
    · exact mul_le_of_le_one_right (sub_nonneg.mpr h.le) (hT1 x)
    · have hsub : (μ x).toReal - (ν x).toReal ≤ 0 := sub_nonpos.mpr (not_lt.mp h)
      exact mul_nonpos_of_nonpos_of_nonneg hsub (hT0 x)
  calc
    ∑ x : α, ((μ x).toReal * T x - (ν x).toReal * T x)
        ≤ ∑ x : α, if (ν x).toReal < (μ x).toReal then (μ x).toReal - (ν x).toReal else 0 :=
          Finset.sum_le_sum fun x _ => hle x
    _ = ∑ x ∈ Finset.univ.filter (fun a => (ν a).toReal < (μ a).toReal),
          ((μ x).toReal - (ν x).toReal) := by
          rw [Finset.sum_filter]

/-- For any two distributions `μ, ν` and any Boolean test `T : α → Bool`, the distinguishing
advantage is at most `dist μ ν`. -/
theorem boolAdvantage_le_dist {α : Type*} [Fintype α] (μ ν : PMF α) (T : α → Bool) :
    boolAdvantage μ ν T ≤ dist μ ν := by
  rw [boolAdvantage, abs_le]
  have h0 : ∀ x, (0 : ℝ) ≤ bitVal ℝ (T x) := fun x => by cases T x <;> simp [bitVal]
  have h1 : ∀ x, bitVal ℝ (T x) ≤ 1 := fun x => by cases T x <;> simp [bitVal]
  constructor
  · have := signedAdvantage_le_dist ν μ (fun x => bitVal ℝ (T x)) h0 h1
    rw [dist_comm] at this
    simp only [signedAdvantage] at this
    linarith
  · exact signedAdvantage_le_dist μ ν (fun x => bitVal ℝ (T x)) h0 h1

/-- **Fact 6 (optimal symmetric test)**: For symmetric distributions `μ, ν` over `{0, 1}^ι`,
there exists a symmetric Boolean test `Q : (ι → Bool) → Bool` achieving the statistical distance
`dist μ ν` (hence maximizing `E_μ[Q] - E_ν[Q]` over all `[0, 1]`-valued tests). -/
theorem fact6_exists_symmetric_optimal_test {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ ν : PMF (ι → Bool)} (hμ : IsSymmetricPMF μ) (hν : IsSymmetricPMF ν) :
    ∃ Q : (ι → Bool) → Bool, IsSymmetricFun Q ∧
      signedAdvantage μ ν (fun x => bitVal ℝ (Q x)) = dist μ ν := by
  classical
  let Q : (ι → Bool) → Bool := fun x => decide ((ν x).toReal < (μ x).toReal)
  refine ⟨Q, ?_, ?_⟩
  · intro x y hxy
    simp only [Q, hμ x y hxy, hν x y hxy]
  · rw [signedAdvantage, pmfExpect, pmfExpect, ← Finset.sum_sub_distrib,
      Cslib.Probability.PMF.dist_eq_sum_filter_lt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Q, bitVal]
    by_cases h : (ν x).toReal < (μ x).toReal
    · simp [h]
    · simp [h]

/-- **Fact 6 (supremum equality)**: For symmetric distributions `μ, ν`, the supremum of
`E_μ[Q] - E_ν[Q]` over symmetric `[0, 1]`-valued tests equals the supremum over all `[0, 1]`-valued
tests (and both equal `dist μ ν`). -/
theorem fact6_sSup_symmetric_eq_sSup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ ν : PMF (ι → Bool)} (hμ : IsSymmetricPMF μ) (hν : IsSymmetricPMF ν) :
    sSup {v : ℝ | ∃ Q : (ι → Bool) → ℝ, IsSymmetricFun Q ∧
        (∀ x, 0 ≤ Q x ∧ Q x ≤ 1) ∧ signedAdvantage μ ν Q = v} =
      sSup {v : ℝ | ∃ Q : (ι → Bool) → ℝ,
        (∀ x, 0 ≤ Q x ∧ Q x ≤ 1) ∧ signedAdvantage μ ν Q = v} := by
  obtain ⟨Q₀, hQ₀sym, hQ₀eq⟩ := fact6_exists_symmetric_optimal_test hμ hν
  let f₀ : (ι → Bool) → ℝ := fun x => bitVal ℝ (Q₀ x)
  have hf₀sym : IsSymmetricFun f₀ := fun x y hxy => congrArg (bitVal ℝ) (hQ₀sym x y hxy)
  have hf₀bnd : ∀ x, 0 ≤ f₀ x ∧ f₀ x ≤ 1 := fun x => by
    cases h : Q₀ x <;> simp [f₀, bitVal, h]
  have h1 : sSup {v : ℝ | ∃ Q : (ι → Bool) → ℝ, IsSymmetricFun Q ∧
      (∀ x, 0 ≤ Q x ∧ Q x ≤ 1) ∧ signedAdvantage μ ν Q = v} = dist μ ν := by
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨dist μ ν, f₀, hf₀sym, hf₀bnd, hQ₀eq⟩ ?_
      rintro v ⟨Q, _, hQ, rfl⟩
      exact signedAdvantage_le_dist μ ν Q (fun x => (hQ x).1) (fun x => (hQ x).2)
    · refine le_csSup ⟨dist μ ν, ?_⟩ ⟨f₀, hf₀sym, hf₀bnd, hQ₀eq⟩
      rintro v ⟨Q, _, hQ, rfl⟩
      exact signedAdvantage_le_dist μ ν Q (fun x => (hQ x).1) (fun x => (hQ x).2)
  have h2 : sSup {v : ℝ | ∃ Q : (ι → Bool) → ℝ,
      (∀ x, 0 ≤ Q x ∧ Q x ≤ 1) ∧ signedAdvantage μ ν Q = v} = dist μ ν := by
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨dist μ ν, f₀, hf₀bnd, hQ₀eq⟩ ?_
      rintro v ⟨Q, hQ, rfl⟩
      exact signedAdvantage_le_dist μ ν Q (fun x => (hQ x).1) (fun x => (hQ x).2)
    · refine le_csSup ⟨dist μ ν, ?_⟩ ⟨f₀, hf₀bnd, hQ₀eq⟩
      rintro v ⟨Q, hQ, rfl⟩
      exact signedAdvantage_le_dist μ ν Q (fun x => (hQ x).1) (fun x => (hQ x).2)
  rw [h1, h2]

/-! ### Symmetrization of distributions -/

/-- Symmetrization of a PMF `μ` over `{0, 1}^n` by averaging over all coordinate permutations. -/
noncomputable def symmetrizePMF {n : ℕ} (μ : PMF (BitString n)) : PMF (BitString n) :=
  (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun σ =>
    μ.map (fun x i => x (σ i))

lemma symmetrizePMF_apply {n : ℕ} (μ : PMF (BitString n)) (x : BitString n) :
    symmetrizePMF μ x =
      (∑ σ : Equiv.Perm (Fin n), μ (fun i => x (σ.symm i))) /
        (Fintype.card (Equiv.Perm (Fin n))) := by
  classical
  rw [symmetrizePMF, PMF.bind_apply, tsum_fintype]
  have hinner : ∀ σ : Equiv.Perm (Fin n),
      (μ.map (fun a i => a (σ i))) x = μ (fun i => x (σ.symm i)) := by
    intro σ
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (fun i => x (σ.symm i))]
    · split_ifs with h
      · rfl
      · exact (h (funext fun i => by simp)).elim
    · intro a _ ha
      have hne : x ≠ fun i => a (σ i) := by
        intro h
        apply ha
        funext i
        have := congr_fun h (σ.symm i)
        simpa using this.symm
      split_ifs with h
      · exact (hne h).elim
      · rfl
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [Cslib.Probability.PMF.uniformOfFintype_apply, hinner]
  rw [← Finset.mul_sum, div_eq_mul_inv, mul_comm]

theorem isSymmetricPMF_symmetrizePMF {n : ℕ} (μ : PMF (BitString n)) :
    IsSymmetricPMF (symmetrizePMF μ) := by
  rw [isSymmetricPMF_iff_perm]
  intro τ x
  rw [symmetrizePMF_apply, symmetrizePMF_apply]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight τ⁻¹) _ _ fun σ => ?_
  congr 1

theorem isIndistinguishable_symmetrizePMF {n j : ℕ} {μ ν : PMF (BitString n)}
    (hind : IsIndistinguishable j μ ν) :
    IsIndistinguishable j (symmetrizePMF μ) (symmetrizePMF ν) := by
  classical
  intro S hS
  simp only [marginal, symmetrizePMF, PMF.map_bind]
  congr 1
  funext σ
  -- `(μ.map (· ∘ σ)).map (restrictBits S)` equals `((marginal μ (S.image σ)).map ...)`
  let S' : Finset (Fin n) := S.image σ
  have hS' : S'.card ≤ j := (Finset.card_image_le).trans hS
  have hmar : marginal μ S' = marginal ν S' := hind S' hS'
  let reindex : (S' → Bool) → (S → Bool) := fun f i => f ⟨σ i.1, Finset.mem_image_of_mem σ i.2⟩
  have h1 : (μ.map fun x i => x (σ i)).map (restrictBits S) = (marginal μ S').map reindex := by
    rw [marginal, PMF.map_comp, PMF.map_comp]
    rfl
  have h2 : (ν.map fun x i => x (σ i)).map (restrictBits S) = (marginal ν S').map reindex := by
    rw [marginal, PMF.map_comp, PMF.map_comp]
    rfl
  rw [h1, h2, hmar]

lemma pmfExpect_symmetrizePMF_of_isSymmetricFun {n : ℕ} (μ : PMF (BitString n))
    {f : BitString n → ℝ} (hf : IsSymmetricFun f) :
    pmfExpect (symmetrizePMF μ) f = pmfExpect μ f := by
  classical
  simp only [pmfExpect, symmetrizePMF_apply]
  have hcard : ((Fintype.card (Equiv.Perm (Fin n)) : ℕ) : ℝ) ≠ 0 := by positivity
  have htoReal : ∀ x : BitString n,
      ((∑ σ : Equiv.Perm (Fin n), μ (fun i => x (σ.symm i))) /
          (Fintype.card (Equiv.Perm (Fin n)))).toReal =
        (∑ σ : Equiv.Perm (Fin n), (μ (fun i => x (σ.symm i))).toReal) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    intro x
    rw [ENNReal.toReal_div, ENNReal.toReal_natCast,
      ENNReal.toReal_sum fun σ _ => μ.apply_ne_top _]
  simp_rw [htoReal, div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ σ : Equiv.Perm (Fin n),
      ∑ x : BitString n, (μ (fun i => x (σ.symm i))).toReal * f x =
        ∑ x : BitString n, (μ x).toReal * f x := by
    intro σ
    refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl Bool)) _ _ fun x => ?_
    have hfx : f (Equiv.arrowCongr σ (Equiv.refl Bool) x) = f x :=
      hf _ x (weight_comp_equiv x σ.symm)
    rw [hfx]
    rfl
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-! ### Claim 20, Wallis product, and Stirling factorial bounds -/

/-- The Wallis-inverse product $v_k = \prod_{i=1}^k \frac{(i - 1/2)(i + 1/2)}{i^2}$
of Appendix A (Claim 20). -/
@[expose] noncomputable def wallisInvProd (k : ℕ) : ℝ :=
  ∏ i ∈ Finset.Icc 1 k, (((i : ℝ) - 1 / 2) * ((i : ℝ) + 1 / 2)) / ((i : ℝ) ^ 2)

lemma wallisInvProd_eq_prod (k : ℕ) :
    wallisInvProd k =
      ∏ i ∈ Finset.Icc 1 k, (((i : ℝ) - 1 / 2) * ((i : ℝ) + 1 / 2)) / ((i : ℝ) ^ 2) := rfl

lemma wallisInvProd_eq_inv_wallis (k : ℕ) : wallisInvProd k = (Real.Wallis.W k)⁻¹ := by
  induction k with
  | zero => simp [wallisInvProd, Real.Wallis.W]
  | succ k ih =>
    rw [wallisInvProd, Finset.prod_Icc_succ_top (by omega), ← wallisInvProd, ih,
      Real.Wallis.W_succ, mul_inv]
    congr 1
    push_cast
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h2k1 : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
    have h2k3 : 2 * (k : ℝ) + 3 ≠ 0 := by positivity
    field_simp
    ring

lemma wallisInvProd_pos (k : ℕ) : 0 < wallisInvProd k := by
  rw [wallisInvProd]
  refine Finset.prod_pos fun i hi => ?_
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast (Finset.mem_Icc.mp hi).1
  have h1 : (0 : ℝ) < (i : ℝ) - 1 / 2 := by linarith
  have h2 : (0 : ℝ) < (i : ℝ) + 1 / 2 := by linarith
  positivity

/-- **Claim 20 (upper bound)**: $v_k \le 1$ for all $k$. -/
theorem claim20_le_one (k : ℕ) : wallisInvProd k ≤ 1 := by
  induction k with
  | zero => simp [wallisInvProd]
  | succ m ih =>
    rw [wallisInvProd, Finset.prod_Icc_succ_top (by omega), ← wallisInvProd]
    have hfac : ((((m + 1 : ℕ) : ℝ) - 1 / 2) * (((m + 1 : ℕ) : ℝ) + 1 / 2)) /
        (((m + 1 : ℕ) : ℝ) ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    have hpos : 0 ≤ ((((m + 1 : ℕ) : ℝ) - 1 / 2) * (((m + 1 : ℕ) : ℝ) + 1 / 2)) /
        (((m + 1 : ℕ) : ℝ) ^ 2) := by
      have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
      have h1 : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) - 1 / 2 := by linarith
      positivity
    nlinarith [wallisInvProd_pos m]

/-- **Claim 20 (lower bound)**: $\frac{3}{4 k^2} \le v_k$ for all $k \ge 1$. -/
theorem claim20_lower {k : ℕ} (hk : 1 ≤ k) :
    (3 : ℝ) / (4 * (k : ℝ) ^ 2) ≤ wallisInvProd k := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [wallisInvProd, Finset.Icc_self, Finset.prod_singleton, Nat.cast_one]
    norm_num
  | succ m hm ih =>
    rw [wallisInvProd, Finset.prod_Icc_succ_top (by omega), ← wallisInvProd]
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hstep : ((m : ℝ) ^ 2) / ((m + 1 : ℝ) ^ 2) ≤
        ((((m + 1 : ℕ) : ℝ) - 1 / 2) * (((m + 1 : ℕ) : ℝ) + 1 / 2)) /
          (((m + 1 : ℕ) : ℝ) ^ 2) := by
      push_cast
      rw [div_le_div_iff_of_pos_right (by positivity)]
      nlinarith
    have hmul := mul_le_mul ih hstep (by positivity) (wallisInvProd_pos m).le
    refine le_trans ?_ hmul
    push_cast
    have hm0 : (m : ℝ) ≠ 0 := by linarith
    have hm1 : (m : ℝ) + 1 ≠ 0 := by linarith
    rw [le_iff_eq_or_lt]
    left
    field_simp

/-- **Claim 20**: For $k \ge 1$,
$\frac{3}{4 k^2} \le \prod_{i=1}^k \frac{(i-1/2)(i+1/2)}{i^2} \le 1$. -/
theorem claim20_bounds {k : ℕ} (hk : 1 ≤ k) :
    (3 : ℝ) / (4 * (k : ℝ) ^ 2) ≤ wallisInvProd k ∧ wallisInvProd k ≤ 1 :=
  ⟨claim20_lower hk, claim20_le_one k⟩

/-- Sharp Wallis lower bound: `W k ≥ (π / 2) * (4 k + 1) / (4 k + 2)` for all `k ≥ 1`. -/
theorem wallis_W_ge_pi_div_two_mul {k : ℕ} (hk : 1 ≤ k) :
    (Real.pi / 2) * ((4 * (k : ℝ) + 1) / (4 * (k : ℝ) + 2)) ≤ Real.Wallis.W k := by
  let a : ℕ → ℝ := fun m => Real.Wallis.W m * ((4 * (m : ℝ) + 2) / (4 * (m : ℝ) + 1))
  have hanti : Antitone (fun m => a (m + 1)) := by
    refine antitone_nat_of_succ_le fun m => ?_
    dsimp only [a]
    rw [Real.Wallis.W_succ (m + 1)]
    have hWpos : 0 < Real.Wallis.W (m + 1) := Real.Wallis.W_pos (m + 1)
    have hfactor :
        ((2 * ((m + 1 : ℕ) : ℝ) + 2) / (2 * ((m + 1 : ℕ) : ℝ) + 1) *
          ((2 * ((m + 1 : ℕ) : ℝ) + 2) / (2 * ((m + 1 : ℕ) : ℝ) + 3))) *
            ((4 * ((m + 2 : ℕ) : ℝ) + 2) / (4 * ((m + 2 : ℕ) : ℝ) + 1)) ≤
          (4 * ((m + 1 : ℕ) : ℝ) + 2) / (4 * ((m + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      have h1 : (0 : ℝ) < 2 * ((m : ℝ) + 1) + 1 := by positivity
      have h2 : (0 : ℝ) < 2 * ((m : ℝ) + 1) + 3 := by positivity
      have h3 : (0 : ℝ) < 4 * ((m : ℝ) + 1) + 1 := by positivity
      have h4 : (0 : ℝ) < 4 * ((m : ℝ) + 2) + 1 := by positivity
      rw [← sub_nonneg]
      have hdiff :
          (4 * ((m : ℝ) + 1) + 2) / (4 * ((m : ℝ) + 1) + 1) -
            ((2 * ((m : ℝ) + 1) + 2) / (2 * ((m : ℝ) + 1) + 1) *
              ((2 * ((m : ℝ) + 1) + 2) / (2 * ((m : ℝ) + 1) + 3))) *
              ((4 * ((m : ℝ) + 2) + 2) / (4 * ((m : ℝ) + 2) + 1)) =
            (4 * (m : ℝ) + 10) /
              ((2 * ((m : ℝ) + 1) + 1) * (2 * ((m : ℝ) + 1) + 3) *
                (4 * ((m : ℝ) + 2) + 1) * (4 * ((m : ℝ) + 1) + 1)) := by
        field_simp
        ring
      rw [hdiff]
      positivity
    calc
      Real.Wallis.W (m + 1) *
          ((2 * ((m + 1 : ℕ) : ℝ) + 2) / (2 * ((m + 1 : ℕ) : ℝ) + 1) *
            ((2 * ((m + 1 : ℕ) : ℝ) + 2) / (2 * ((m + 1 : ℕ) : ℝ) + 3))) *
          ((4 * ((m + 2 : ℕ) : ℝ) + 2) / (4 * ((m + 2 : ℕ) : ℝ) + 1))
        = Real.Wallis.W (m + 1) *
          (((2 * ((m + 1 : ℕ) : ℝ) + 2) / (2 * ((m + 1 : ℕ) : ℝ) + 1) *
            ((2 * ((m + 1 : ℕ) : ℝ) + 2) / (2 * ((m + 1 : ℕ) : ℝ) + 3))) *
          ((4 * ((m + 2 : ℕ) : ℝ) + 2) / (4 * ((m + 2 : ℕ) : ℝ) + 1))) := by ring
      _ ≤ Real.Wallis.W (m + 1) *
            ((4 * ((m + 1 : ℕ) : ℝ) + 2) / (4 * ((m + 1 : ℕ) : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hfactor hWpos.le
  have htend_ratio : Filter.Tendsto
      (fun m : ℕ => (4 * ((m + 1 : ℕ) : ℝ) + 2) / (4 * ((m + 1 : ℕ) : ℝ) + 1))
      Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun m : ℕ => (1 : ℝ) + 1 / (4 * ((m + 1 : ℕ) : ℝ) + 1))
        Filter.atTop (nhds (1 + 0)) := by
      refine tendsto_const_nhds.add ?_
      refine tendsto_const_nhds.div_atTop ?_
      have hnat : Filter.Tendsto (fun m : ℕ => (m : ℝ)) Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop
      have h4 : Filter.Tendsto (fun m : ℕ => 4 * (m : ℝ) + 5) Filter.atTop Filter.atTop :=
        (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4) hnat).atTop_add
          tendsto_const_nhds
      refine h4.congr fun m => ?_
      push_cast; ring
    rw [add_zero] at h1
    refine h1.congr fun m => ?_
    have hd : 4 * ((m + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  have htend : Filter.Tendsto (fun m : ℕ => a (m + 1)) Filter.atTop (nhds (Real.pi / 2)) := by
    have hW := Real.Wallis.tendsto_W_nhds_pi_div_two.comp (Filter.tendsto_add_atTop_nat 1)
    simpa [a] using hW.mul htend_ratio
  have hle : Real.pi / 2 ≤ a k := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact hanti.le_of_tendsto htend m
  dsimp only [a] at hle
  have hd1 : (0 : ℝ) < 4 * (k : ℝ) + 1 := by positivity
  have hd2 : (0 : ℝ) < 4 * (k : ℝ) + 2 := by positivity
  calc
    (Real.pi / 2) * ((4 * (k : ℝ) + 1) / (4 * (k : ℝ) + 2))
        ≤ (Real.Wallis.W k * ((4 * (k : ℝ) + 2) / (4 * (k : ℝ) + 1))) *
            ((4 * (k : ℝ) + 1) / (4 * (k : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_right hle (by positivity)
    _ = Real.Wallis.W k := by field_simp

/-- Upper bound for `stirlingSeq`: for all `m ≥ 1`, `stirlingSeq m ≤ exp 1 / √2`. -/
theorem stirlingSeq_le_exp_div_sqrt_two {m : ℕ} (hm : 1 ≤ m) :
    Stirling.stirlingSeq m ≤ Real.exp 1 / Real.sqrt 2 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have h := Stirling.stirlingSeq'_antitone (Nat.zero_le r)
  simpa [Function.comp, Stirling.stirlingSeq_one] using h

/-- Equation (10) explicit upper bound: for all `m ≥ 1`, `m! ≤ e * √m * (m / e)^m`. -/
theorem factorial_le_stirling_explicit {m : ℕ} (hm : 1 ≤ m) :
    (m ! : ℝ) ≤ Real.exp 1 * Real.sqrt m * ((m : ℝ) / Real.exp 1) ^ m := by
  have h := stirlingSeq_le_exp_div_sqrt_two hm
  rw [Stirling.stirlingSeq] at h
  have hpos : 0 < Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m := by positivity
  rw [div_le_iff₀ hpos] at h
  refine h.trans_eq ?_
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp

/-- Log-convexity of `Stirling.stirlingSeq` on `ℕ≥1`:
`log (stirlingSeq (m+1)) - log (stirlingSeq (m+2))` is antitone in `m`. -/
lemma log_stirlingSeq_sdiff_antitone :
    Antitone (fun m : ℕ =>
      Real.log (Stirling.stirlingSeq (m + 1)) - Real.log (Stirling.stirlingSeq (m + 2))) := by
  refine antitone_nat_of_succ_le fun m => ?_
  refine hasSum_le (fun k => ?_)
    (Stirling.log_stirlingSeq_sdiff_hasSum (m + 1))
    (Stirling.log_stirlingSeq_sdiff_hasSum m)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine pow_le_pow_left₀ (by positivity) ?_ _
  refine pow_le_pow_left₀ (by positivity) ?_ _
  gcongr
  linarith

/-- Log-convexity of `stirlingSeq`: for `1 ≤ k < n`,
`stirlingSeq n ^ 2 ≤ stirlingSeq (n - k) * stirlingSeq (n + k)`. -/
theorem stirlingSeq_sq_le_mul {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    Stirling.stirlingSeq n ^ 2 ≤
      Stirling.stirlingSeq (n - k) * Stirling.stirlingSeq (n + k) := by
  have hpos_n : 0 < Stirling.stirlingSeq n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact Stirling.stirlingSeq'_pos m
  have hpos_nk : 0 < Stirling.stirlingSeq (n - k) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - k ≠ 0)
    rw [hm]; exact Stirling.stirlingSeq'_pos m
  have hpos_npk : 0 < Stirling.stirlingSeq (n + k) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n + k ≠ 0)
    rw [hm]; exact Stirling.stirlingSeq'_pos m
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow,
    Real.log_mul hpos_nk.ne' hpos_npk.ne']
  push_cast
  let f : ℕ → ℝ := fun m => Real.log (Stirling.stirlingSeq m)
  have hsum1 : f (n - k) - f n = ∑ j ∈ Finset.range k, (f (n - k + j) - f (n - k + j + 1)) := by
    have h := Finset.sum_range_sub' (fun j => f (n - k + j)) k
    have hnk : n - k + k = n := Nat.sub_add_cancel hkn.le
    simpa [hnk, add_assoc] using h.symm
  have hsum2 : f n - f (n + k) = ∑ j ∈ Finset.range k, (f (n + j) - f (n + j + 1)) := by
    have h := Finset.sum_range_sub' (fun j => f (n + j)) k
    simpa [add_assoc] using h.symm
  have hge : f n - f (n + k) ≤ f (n - k) - f n := by
    rw [hsum1, hsum2]
    refine Finset.sum_le_sum fun j _ => ?_
    have hle : n - k + j - 1 ≤ n + j - 1 := by omega
    have hstep := log_stirlingSeq_sdiff_antitone hle
    have h1 : n - k + j - 1 + 1 = n - k + j := by omega
    have h2 : n - k + j - 1 + 2 = n - k + j + 1 := by omega
    have h3 : n + j - 1 + 1 = n + j := by omega
    have h4 : n + j - 1 + 2 = n + j + 1 := by omega
    simpa [f, h1, h2, h3, h4] using hstep
  linarith

end Papers.lipics_stacs_2022_59
