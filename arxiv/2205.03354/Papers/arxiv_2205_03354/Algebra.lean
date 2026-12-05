module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Mishra, David Salac, Matthew G.
   Knepley, "On the order of accuracy for finite difference approximations of partial
   differential equations using stencil composition", arXiv:2205.03354,
   https://arxiv.org/abs/2205.03354. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03354.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Data.Nat.Choose.Sum

/-!
# Algebraic Structure and Accuracy Theory of Stencil Composition

This module proves the algebraic laws, formal Taylor-series homomorphisms, order-of-accuracy
theorems, and analytic truncation-error bounds for finite-difference stencil composition from
Mishra, Salac, and Knepley (`arXiv:2205.03354`, Section 2).

## Main declarations

* `Papers.«arxiv-2205.03354».comp1D_assoc`, `Papers.«arxiv-2205.03354».comp1D_comm`,
  `Papers.«arxiv-2205.03354».compND_assoc`, `Papers.«arxiv-2205.03354».compND_comm`:
  associativity and commutativity of discrete stencil composition (`\label{assoc}`).
* `Papers.«arxiv-2205.03354».apply1D_comp`, `Papers.«arxiv-2205.03354».applyND_comp`:
  equivalence between composed stencil evaluation and iterated stencil application (`eq:C=B(A)`).
* `Papers.«arxiv-2205.03354».rawTaylor1D_comp`, `Papers.«arxiv-2205.03354».taylorSeries1D_comp`,
  `Papers.«arxiv-2205.03354».rawTaylorND_comp`, `Papers.«arxiv-2205.03354».taylorSeriesND_comp`:
  multiplicativity of formal Taylor series under stencil composition.
* `Papers.«arxiv-2205.03354».rawTaylor1D_retarget`,
  `Papers.«arxiv-2205.03354».taylorSeries1D_retarget`: formal Taylor series under stencil
  re-targeting (`eq:Retarget`).
* `Papers.«arxiv-2205.03354».coeff_rawTaylorND_outerProduct`,
  `Papers.«arxiv-2205.03354».coeff_taylorSeriesND_outerProduct`,
  `Papers.«arxiv-2205.03354».hasAccuracyOrderND_outerProduct`: outer-product composition in 2D
  (`sec:2dcomp`).
* `Papers.«arxiv-2205.03354».hasAccuracyOrder1D_ge_mul`,
  `Papers.«arxiv-2205.03354».leadingErrorCoeff1D_mul`,
  `Papers.«arxiv-2205.03354».hasAccuracyOrder1D_mul`: order of accuracy and leading-order error
  coefficient of composed 1D stencils (`\label{Lemma:Accuracy}`, `\label{Prop:CoeffAccuracy}`).
* `Papers.«arxiv-2205.03354».apply1D_sub_iteratedDeriv_isBigO`,
  `Papers.«arxiv-2205.03354».apply1D_comp_sub_iteratedDeriv_isBigO`: analytic `O(h^q)` truncation
  error bounds for `ContDiff` functions.

## Source correspondence

`main.tex` (`arXiv:2205.03354`):
* Section 2.2 (`\label{sec:composition}`, `eq:C=B(A)` at lines 247–250): `apply1D_comp`,
  `rawTaylor1D_comp`, `IsConsistent1D.comp`, `taylorSeries1D_comp`.
* Section 2.2 (`\label{assoc}`, lines 300–313): `comp1D_assoc`, `comp1D_comm`, `compND_assoc`,
  `compND_comm`.
* Section 2.2 (`eq:Retarget` at lines 354–360): `shiftTaylor1D`, `rawTaylor1D_retarget`,
  `taylorSeries1D_retarget`, `retargetCorrection1D`.
* Section 2.2 (`\label{Lemma:Accuracy}` at lines 397–431, `\label{Prop:CoeffAccuracy}` at
  lines 434–443): `hasAccuracyOrder1D_ge_mul`, `leadingErrorCoeff1D_mul`,
  `hasAccuracyOrder1D_mul`, `hasAccuracyOrder1D_comp`.
* Section 2.3 (`\label{sec:2dcomp}`, eq. (544), lines 533–596): `applyND_comp`,
  `rawTaylorND_comp`, `IsConsistentND.comp`, `taylorSeriesND_comp`,
  `coeff_rawTaylorND_outerProduct`, `coeff_taylorSeriesND_outerProduct`,
  `hasAccuracyOrderND_outerProduct`.
-/

public section

open scoped Asymptotics BigOperators Topology

namespace Papers.arxiv_2205_03354

/-! ### Private Convolution and Binomial Helpers -/

private theorem equivFunOnFinite_symm_apply {d : ℕ} (f : Fin d → ℕ) (i : Fin d) :
    (Finsupp.equivFunOnFinite.symm f) i = f i :=
  congr_fun (Finsupp.equivFunOnFinite.apply_symm_apply f) i

private theorem coeff_mul_ofCoeff {G : Type*} [AddCommMonoid G] (f g : G →₀ ℝ) :
    (AddMonoidAlgebra.ofCoeff f * AddMonoidAlgebra.ofCoeff g).coeff =
      f.sum fun u a ↦ g.sum fun v b ↦ Finsupp.single (u + v) (a * b) := by
  classical
  ext w
  rw [AddMonoidAlgebra.coeff_mul]
  simp only [Finsupp.sum_apply, Finsupp.single_apply]

private theorem sum_addMonoidAlgebra_mul {G : Type*} [AddCommMonoid G]
    (f g : G →₀ ℝ) (F : G → ℝ) :
    (AddMonoidAlgebra.ofCoeff f * AddMonoidAlgebra.ofCoeff g).coeff.sum (fun w c ↦ c * F w) =
      f.sum fun u a ↦ g.sum fun v b ↦ (a * b) * F (u + v) := by
  classical
  have h0 : ∀ w : G, (0 : ℝ) * F w = 0 := fun _ ↦ zero_mul _
  have hadd : ∀ (w : G) (c₁ c₂ : ℝ), (c₁ + c₂) * F w = c₁ * F w + c₂ * F w :=
    fun _ c₁ c₂ ↦ add_mul c₁ c₂ _
  rw [coeff_mul_ofCoeff, Finsupp.sum_sum_index h0 hadd]
  refine Finsupp.sum_congr fun u _ ↦ ?_
  rw [Finsupp.sum_sum_index h0 hadd]
  refine Finsupp.sum_congr fun v _ ↦ ?_
  rw [Finsupp.sum_single_index (zero_mul _)]

private theorem add_pow_div_factorial (x y : ℝ) (n : ℕ) :
    (x + y) ^ n / (n.factorial : ℝ) =
      ∑ ij ∈ Finset.antidiagonal n,
        (x ^ ij.1 / (ij.1.factorial : ℝ)) * (y ^ ij.2 / (ij.2.factorial : ℝ)) := by
  rw [add_pow, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hchoose : ((n.choose k : ℕ) : ℝ) * ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) =
      (n.factorial : ℝ) := by
    rw [← mul_assoc]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk0 : ((n - k).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hch0 : ((n.choose k : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hle).ne'
  rw [← hchoose]
  field_simp [hk0, hnk0, hn0, hch0]

/-! ### 1. Associativity, Commutativity, and Discrete Composition (`\label{assoc}`) -/

/-- Lemma (`\label{assoc}`): 1D stencil composition is associative. -/
theorem comp1D_assoc (A B C : Stencil1D) :
    comp1D (comp1D A B) C = comp1D A (comp1D B C) := by
  ext1
  · simp only [comp1D_weights_def, AddMonoidAlgebra.ofCoeff_coeff, mul_assoc]
  · simp only [comp1D_derivOrder, add_assoc]

/-- Lemma (`\label{assoc}`): 1D stencil composition is commutative (`A(B) = B(A)`). -/
theorem comp1D_comm (A B : Stencil1D) :
    comp1D A B = comp1D B A := by
  ext1
  · simp only [comp1D_weights_def, mul_comm]
  · simp only [comp1D_derivOrder, add_comm]

/-- Multi-dimensional stencil composition is associative. -/
theorem compND_assoc {d : ℕ} (A B C : StencilND d) :
    compND (compND A B) C = compND A (compND B C) := by
  ext1
  · simp only [compND_weights_def, AddMonoidAlgebra.ofCoeff_coeff, mul_assoc]
  · simp only [compND_derivOrder, add_assoc]

/-- Multi-dimensional stencil composition is commutative (`A(B) = B(A)`). -/
theorem compND_comm {d : ℕ} (A B : StencilND d) :
    compND A B = compND B A := by
  ext1
  · simp only [compND_weights_def, mul_comm]
  · simp only [compND_derivOrder, add_comm]

/-- Evaluating the composed 1D stencil `comp1D B A` at grid spacing `h ≠ 0` equals applying the
outer stencil `B` to the grid function `x ↦ apply1D A h f x` (`eq:C=B(A)`). -/
theorem apply1D_comp {h : ℝ} (hh : h ≠ 0) (B A : Stencil1D) (f : ℝ → ℝ) (x₀ : ℝ) :
    apply1D (comp1D B A) h f x₀ = apply1D B h (apply1D A h f) x₀ := by
  simp only [apply1D_def, comp1D_derivOrder, comp1D_weights_def]
  have hsum :
      (∑ w ∈
          (AddMonoidAlgebra.ofCoeff B.weights * AddMonoidAlgebra.ofCoeff A.weights).coeff.support,
        (AddMonoidAlgebra.ofCoeff B.weights * AddMonoidAlgebra.ofCoeff A.weights).coeff w *
          f (x₀ + (w : ℝ) * h)) =
      ∑ u ∈ B.weights.support, B.weights u *
        ∑ v ∈ A.weights.support, A.weights v * f (x₀ + (u : ℝ) * h + (v : ℝ) * h) := by
    change (AddMonoidAlgebra.ofCoeff B.weights * AddMonoidAlgebra.ofCoeff A.weights).coeff.sum
      (fun w c ↦ c * f (x₀ + (w : ℝ) * h)) = _
    rw [sum_addMonoidAlgebra_mul]
    simp only [Finsupp.sum, Int.cast_add, add_mul, ← add_assoc, mul_assoc, Finset.mul_sum]
  rw [hsum, Nat.cast_add, neg_add, zpow_add₀ hh]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring

/-- Evaluating the composed `d`-dimensional stencil `compND B A` at nonzero spacings `h` equals
applying `B` to `x ↦ applyND A h f x`. -/
theorem applyND_comp {d : ℕ} {h : Fin d → ℝ} (hh : ∀ i, h i ≠ 0) (B A : StencilND d)
    (f : (Fin d → ℝ) → ℝ) (x₀ : Fin d → ℝ) :
    applyND (compND B A) h f x₀ = applyND B h (applyND A h f) x₀ := by
  simp only [applyND_def, compND_derivOrder, compND_weights_def]
  have hsum :
      (∑ w ∈
          (AddMonoidAlgebra.ofCoeff B.weights * AddMonoidAlgebra.ofCoeff A.weights).coeff.support,
        (AddMonoidAlgebra.ofCoeff B.weights * AddMonoidAlgebra.ofCoeff A.weights).coeff w *
          f (fun i ↦ x₀ i + (w i : ℝ) * h i)) =
      ∑ u ∈ B.weights.support, B.weights u *
        ∑ v ∈ A.weights.support, A.weights v *
          f (fun i ↦ x₀ i + (u i : ℝ) * h i + (v i : ℝ) * h i) := by
    change (AddMonoidAlgebra.ofCoeff B.weights * AddMonoidAlgebra.ofCoeff A.weights).coeff.sum
      (fun w c ↦ c * f (fun i ↦ x₀ i + (w i : ℝ) * h i)) = _
    rw [sum_addMonoidAlgebra_mul]
    simp only [Finsupp.sum, Pi.add_apply, Int.cast_add, add_mul, ← add_assoc, mul_assoc,
      Finset.mul_sum]
  have hprod :
      (∏ i : Fin d, h i ^ (-((B.derivOrder + A.derivOrder) i : ℤ))) =
        (∏ i : Fin d, h i ^ (-(B.derivOrder i : ℤ))) *
          (∏ i : Fin d, h i ^ (-(A.derivOrder i : ℤ))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Pi.add_apply, Nat.cast_add, neg_add, zpow_add₀ (hh i)]
  rw [hsum, hprod]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring

/-! ### 2. Formal Taylor Series Ring Homomorphisms, Re-targeting, and Outer Product -/

/-- The raw 1D formal Taylor series maps stencil composition to multiplication in
`PowerSeries ℝ`. -/
theorem rawTaylor1D_comp (B A : Stencil1D) :
    rawTaylor1D (comp1D B A) = rawTaylor1D B * rawTaylor1D A := by
  ext n
  rw [coeff_rawTaylor1D, PowerSeries.coeff_mul, comp1D_weights_def]
  change (AddMonoidAlgebra.ofCoeff B.weights * AddMonoidAlgebra.ofCoeff A.weights).coeff.sum
    (fun w c ↦ c * ((w : ℝ) ^ n / (n.factorial : ℝ))) = _
  rw [sum_addMonoidAlgebra_mul]
  simp only [Finsupp.sum, Int.cast_add, add_pow_div_factorial, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun (u : ℤ) _ ↦
    Finset.sum_comm (s := A.weights.support) (t := Finset.antidiagonal n)]
  rw [Finset.sum_comm (s := B.weights.support) (t := Finset.antidiagonal n)]
  refine Finset.sum_congr rfl fun (ij : ℕ × ℕ) _ ↦ ?_
  rw [coeff_rawTaylor1D, coeff_rawTaylor1D, Finset.sum_mul]
  refine Finset.sum_congr rfl fun (u : ℤ) _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun (v : ℤ) _ ↦ by ring

/-- Consistency of 1D stencils is preserved under stencil composition. -/
theorem IsConsistent1D.comp {B A : Stencil1D} (hB : IsConsistent1D B) (hA : IsConsistent1D A) :
    IsConsistent1D (comp1D B A) := by
  rw [isConsistent1D_iff] at hB hA ⊢
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · rw [comp1D_derivOrder] at hk
    rw [rawTaylor1D_comp, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ij hij ↦ ?_
    have hij_sum : ij.1 + ij.2 = k := Finset.mem_antidiagonal.mp hij
    rcases lt_or_ge ij.1 B.derivOrder with h1 | h1
    · rw [hB.1 ij.1 h1, zero_mul]
    · have h2 : ij.2 < A.derivOrder := by omega
      rw [hA.1 ij.2 h2, mul_zero]
  · rw [comp1D_derivOrder, rawTaylor1D_comp, PowerSeries.coeff_mul]
    rw [Finset.sum_eq_single (B.derivOrder, A.derivOrder)]
    · rw [hB.2, hA.2, mul_one]
    · intro ij hij hne
      have hij_sum : ij.1 + ij.2 = B.derivOrder + A.derivOrder := Finset.mem_antidiagonal.mp hij
      rcases lt_or_ge ij.1 B.derivOrder with h1 | h1
      · rw [hB.1 ij.1 h1, zero_mul]
      · have h2 : ij.2 < A.derivOrder := by
          by_contra hge
          have h1eq : ij.1 = B.derivOrder := by omega
          have h2eq : ij.2 = A.derivOrder := by omega
          exact hne (Prod.ext h1eq h2eq)
        rw [hA.1 ij.2 h2, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_antidiagonal.mpr (rfl : B.derivOrder + A.derivOrder = _)) hmem

/-- For consistent 1D stencils `A` and `B`, the derivative-shifted formal Taylor series of
`comp1D B A` equals the product `taylorSeries1D B * taylorSeries1D A` (`eq:AccuracyComposition`).
-/
theorem taylorSeries1D_comp {B A : Stencil1D} (hB : IsConsistent1D B) (hA : IsConsistent1D A) :
    taylorSeries1D (comp1D B A) = taylorSeries1D B * taylorSeries1D A := by
  rw [isConsistent1D_iff] at hB hA
  ext α
  rw [coeff_taylorSeries1D, comp1D_derivOrder, rawTaylor1D_comp, PowerSeries.coeff_mul,
    PowerSeries.coeff_mul]
  let emb : ℕ × ℕ ↪ ℕ × ℕ :=
    ⟨fun kl ↦ (B.derivOrder + kl.1, A.derivOrder + kl.2), fun kl₁ kl₂ h ↦ by
      simp only [Prod.mk.injEq, add_right_inj] at h
      exact Prod.ext h.1 h.2⟩
  have emb_apply (kl : ℕ × ℕ) : emb kl = (B.derivOrder + kl.1, A.derivOrder + kl.2) := rfl
  have hsub : (Finset.antidiagonal α).map emb ⊆
      Finset.antidiagonal (B.derivOrder + A.derivOrder + α) := by
    intro ij hij
    rcases Finset.mem_map.mp hij with ⟨kl, hkl, rfl⟩
    rw [Finset.mem_antidiagonal] at hkl ⊢
    rw [emb_apply]
    omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun kl _ ↦ ?_
    rw [emb_apply]
    simp only [coeff_taylorSeries1D]
  · intro ij hij hnotmem
    have hij_sum : ij.1 + ij.2 = B.derivOrder + A.derivOrder + α :=
      Finset.mem_antidiagonal.mp hij
    rcases lt_or_ge ij.1 B.derivOrder with h1 | h1
    · rw [hB.1 ij.1 h1, zero_mul]
    · rcases lt_or_ge ij.2 A.derivOrder with h2 | h2
      · rw [hA.1 ij.2 h2, mul_zero]
      · exfalso
        refine hnotmem (Finset.mem_map.mpr ⟨(ij.1 - B.derivOrder, ij.2 - A.derivOrder), ?_, ?_⟩)
        · rw [Finset.mem_antidiagonal]
          omega
        · ext <;> rw [emb_apply] <;> omega

/-- Exponential shift series `∑_{n ≥ 0} (δ^n / n!) X^n` for lattice offset `δ : ℤ`. -/
@[expose] noncomputable def shiftTaylor1D (δ : ℤ) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ (δ : ℝ) ^ n / (n.factorial : ℝ)

@[simp]
theorem coeff_shiftTaylor1D (δ : ℤ) (n : ℕ) :
    PowerSeries.coeff n (shiftTaylor1D δ) = (δ : ℝ) ^ n / (n.factorial : ℝ) := by
  simp [shiftTaylor1D]

/-- Re-targeting a 1D stencil `S` by lattice offset `δ` multiplies `rawTaylor1D S` by
`shiftTaylor1D δ` (`eq:Retarget`). -/
theorem rawTaylor1D_retarget (S : Stencil1D) (δ : ℤ) :
    rawTaylor1D (retarget1D S δ) = rawTaylor1D S * shiftTaylor1D δ := by
  ext n
  rw [coeff_rawTaylor1D, retarget1D_weights, PowerSeries.coeff_mul]
  change (S.weights.mapDomain (· + δ)).sum
    (fun w c ↦ c * ((w : ℝ) ^ n / (n.factorial : ℝ))) = _
  rw [Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ c₁ c₂ ↦ add_mul c₁ c₂ _)]
  simp only [Finsupp.sum, Int.cast_add, add_pow_div_factorial, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun (ij : ℕ × ℕ) _ ↦ ?_
  rw [coeff_rawTaylor1D, coeff_shiftTaylor1D, Finset.sum_mul]
  refine Finset.sum_congr rfl fun (u : ℤ) _ ↦ by ring

/-- For a consistent 1D stencil `S`, re-targeting by lattice offset `δ` multiplies
`taylorSeries1D S` by `shiftTaylor1D δ` (`eq:Retarget`). -/
theorem taylorSeries1D_retarget {S : Stencil1D} (hS : IsConsistent1D S) (δ : ℤ) :
    taylorSeries1D (retarget1D S δ) = taylorSeries1D S * shiftTaylor1D δ := by
  rw [isConsistent1D_iff] at hS
  ext α
  rw [coeff_taylorSeries1D, retarget1D_derivOrder, rawTaylor1D_retarget, PowerSeries.coeff_mul,
    PowerSeries.coeff_mul]
  let emb : ℕ × ℕ ↪ ℕ × ℕ :=
    ⟨fun kl ↦ (S.derivOrder + kl.1, kl.2), fun kl₁ kl₂ h ↦ by
      simp only [Prod.mk.injEq, add_right_inj] at h
      exact Prod.ext h.1 h.2⟩
  have emb_apply (kl : ℕ × ℕ) : emb kl = (S.derivOrder + kl.1, kl.2) := rfl
  have hsub : (Finset.antidiagonal α).map emb ⊆ Finset.antidiagonal (S.derivOrder + α) := by
    intro ij hij
    rcases Finset.mem_map.mp hij with ⟨kl, hkl, rfl⟩
    rw [Finset.mem_antidiagonal] at hkl ⊢
    rw [emb_apply]
    omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun kl _ ↦ ?_
    rw [emb_apply]
    simp only [coeff_taylorSeries1D]
  · intro ij hij hnotmem
    have hij_sum : ij.1 + ij.2 = S.derivOrder + α := Finset.mem_antidiagonal.mp hij
    rcases lt_or_ge ij.1 S.derivOrder with h1 | h1
    · rw [hS.1 ij.1 h1, zero_mul]
    · exfalso
      refine hnotmem (Finset.mem_map.mpr ⟨(ij.1 - S.derivOrder, ij.2), ?_, ?_⟩)
      · rw [Finset.mem_antidiagonal]
        omega
      · ext
        · rw [emb_apply]; omega
        · rw [emb_apply]

/-- Re-targeting correction series `(C_{y₀ → x₀}, β)` in `eq:Retarget`. -/
@[expose] noncomputable def retargetCorrection1D (S : Stencil1D) (δ : ℤ) : PowerSeries ℝ :=
  taylorSeries1D S * (shiftTaylor1D δ - 1)

/-- Additive decomposition of re-targeted Taylor series into original series plus correction
(`eq:Retarget`, lines 354–360). -/
theorem taylorSeries1D_retarget_add {S : Stencil1D} (hS : IsConsistent1D S) (δ : ℤ) :
    taylorSeries1D (retarget1D S δ) = taylorSeries1D S + retargetCorrection1D S δ := by
  rw [taylorSeries1D_retarget hS δ, retargetCorrection1D, mul_sub, mul_one, add_sub_cancel]

/-- The constant (`h^0`) term of the re-targeting correction series vanishes (`eq:Retarget`,
line 360). -/
@[simp]
theorem coeff_zero_retargetCorrection1D (S : Stencil1D) (δ : ℤ) :
    PowerSeries.coeff 0 (retargetCorrection1D S δ) = 0 := by
  rw [retargetCorrection1D, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_sub, map_one,
    ← congrFun PowerSeries.coeff_zero_eq_constantCoeff (shiftTaylor1D δ), coeff_shiftTaylor1D]
  norm_num

/-- The raw `d`-dimensional formal Taylor series maps stencil composition to multiplication in
`MvPowerSeries (Fin d) ℝ`. -/
theorem rawTaylorND_comp {d : ℕ} (B A : StencilND d) :
    rawTaylorND (compND B A) = rawTaylorND B * rawTaylorND A := by
  ext α
  rw [coeff_rawTaylorND, MvPowerSeries.coeff_mul, compND_weights_def]
  change (AddMonoidAlgebra.ofCoeff B.weights * AddMonoidAlgebra.ofCoeff A.weights).coeff.sum
    (fun w c ↦ c * ∏ i : Fin d, ((w i : ℝ) ^ (α i) / ((α i).factorial : ℝ))) = _
  rw [sum_addMonoidAlgebra_mul]
  have hprod_expand (u v : Fin d → ℤ) :
      (∏ i : Fin d, (((u + v) i : ℤ) : ℝ) ^ (α i) / ((α i).factorial : ℝ)) =
        ∑ p ∈ Finset.antidiagonal α,
          (∏ i : Fin d, ((u i : ℝ) ^ (p.1 i) / ((p.1 i).factorial : ℝ))) *
            (∏ i : Fin d, ((v i : ℝ) ^ (p.2 i) / ((p.2 i).factorial : ℝ))) := by
    have h1 :
        (∏ i : Fin d, (((u + v) i : ℤ) : ℝ) ^ (α i) / ((α i).factorial : ℝ)) =
          ∏ i : Fin d, ∑ kl ∈ Finset.antidiagonal (α i),
            ((u i : ℝ) ^ kl.1 / (kl.1.factorial : ℝ)) *
              ((v i : ℝ) ^ kl.2 / (kl.2.factorial : ℝ)) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [Pi.add_apply, Int.cast_add, add_pow_div_factorial]
    rw [h1, Finset.prod_univ_sum]
    refine Finset.sum_bij
      (fun (f : ∀ i : Fin d, ℕ × ℕ) _ ↦
        (Finsupp.equivFunOnFinite.symm fun i ↦ (f i).1,
         Finsupp.equivFunOnFinite.symm fun i ↦ (f i).2))
      ?_ ?_ ?_ ?_
    · intro f hf
      rw [Finset.mem_antidiagonal]
      ext i
      have hfi := Finset.mem_antidiagonal.mp (Fintype.mem_piFinset.mp hf i)
      simp only [Finsupp.coe_add, Pi.add_apply, equivFunOnFinite_symm_apply]
      exact hfi
    · intro f₁ _ f₂ _ h
      ext i
      · exact congr_arg (fun p ↦ p.1 i) h
      · exact congr_arg (fun p ↦ p.2 i) h
    · intro p hp
      have hp_sum : p.1 + p.2 = α := Finset.mem_antidiagonal.mp hp
      refine ⟨fun i ↦ (p.1 i, p.2 i), Fintype.mem_piFinset.mpr fun i ↦ ?_, ?_⟩
      · rw [Finset.mem_antidiagonal]
        exact DFunLike.congr_fun hp_sum i
      · ext <;> rfl
    · intro f _
      simp only [equivFunOnFinite_symm_apply, Finset.prod_mul_distrib]
  simp only [Finsupp.sum, hprod_expand, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun (v : Fin d → ℤ) _ ↦
    Finset.sum_comm (s := A.weights.support) (t := Finset.antidiagonal α)]
  rw [Finset.sum_comm (s := B.weights.support) (t := Finset.antidiagonal α)]
  refine Finset.sum_congr rfl fun (p : (Fin d →₀ ℕ) × (Fin d →₀ ℕ)) _ ↦ ?_
  rw [coeff_rawTaylorND, coeff_rawTaylorND, Finset.sum_mul]
  refine Finset.sum_congr rfl fun (v : Fin d → ℤ) _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun (u : Fin d → ℤ) _ ↦ by ring

/-- Multi-index consistency of `d`-dimensional stencils is preserved under composition. -/
theorem IsConsistentND.comp {d : ℕ} {B A : StencilND d}
    (hB : IsConsistentND B) (hA : IsConsistentND A) :
    IsConsistentND (compND B A) := by
  rw [isConsistentND_iff] at hB hA ⊢
  refine ⟨fun α ⟨i, hi⟩ ↦ ?_, ?_⟩
  · rw [compND_derivOrder, Pi.add_apply] at hi
    rw [rawTaylorND_comp, MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp_sum : p.1 + p.2 = α := Finset.mem_antidiagonal.mp hp
    have hip : p.1 i + p.2 i = α i := DFunLike.congr_fun hp_sum i
    rcases lt_or_ge (p.1 i) (B.derivOrder i) with h1 | h1
    · rw [hB.1 p.1 ⟨i, h1⟩, zero_mul]
    · have h2 : p.2 i < A.derivOrder i := by omega
      rw [hA.1 p.2 ⟨i, h2⟩, mul_zero]
  · let pB : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm B.derivOrder
    let pA : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm A.derivOrder
    have hpBA : Finsupp.equivFunOnFinite.symm (compND B A).derivOrder = pB + pA := by
      ext i
      simp [pB, pA]
    rw [hpBA, rawTaylorND_comp, MvPowerSeries.coeff_mul]
    rw [Finset.sum_eq_single (pB, pA)]
    · rw [hB.2, hA.2, mul_one]
    · intro p hp hne
      have hp_sum : p.1 + p.2 = pB + pA := Finset.mem_antidiagonal.mp hp
      by_cases h1 : ∃ i, p.1 i < B.derivOrder i
      · rw [hB.1 p.1 h1, zero_mul]
      · by_cases h2 : ∃ i, p.2 i < A.derivOrder i
        · rw [hA.1 p.2 h2, mul_zero]
        · exfalso
          push Not at h1 h2
          apply hne
          ext i
          · have hsum_i : p.1 i + p.2 i = B.derivOrder i + A.derivOrder i := by
              simpa [pB, pA, equivFunOnFinite_symm_apply] using DFunLike.congr_fun hp_sum i
            have hi1 := h1 i
            have hi2 := h2 i
            simp only [pB, equivFunOnFinite_symm_apply]
            omega
          · have hsum_i : p.1 i + p.2 i = B.derivOrder i + A.derivOrder i := by
              simpa [pB, pA, equivFunOnFinite_symm_apply] using DFunLike.congr_fun hp_sum i
            have hi1 := h1 i
            have hi2 := h2 i
            simp only [pA, equivFunOnFinite_symm_apply]
            omega
    · intro hmem
      exact absurd (Finset.mem_antidiagonal.mpr (rfl : pB + pA = _)) hmem

/-- For consistent `d`-dimensional stencils `A` and `B`, `taylorSeriesND (compND B A)` equals
the product `taylorSeriesND B * taylorSeriesND A`. -/
theorem taylorSeriesND_comp {d : ℕ} {B A : StencilND d}
    (hB : IsConsistentND B) (hA : IsConsistentND A) :
    taylorSeriesND (compND B A) = taylorSeriesND B * taylorSeriesND A := by
  rw [isConsistentND_iff] at hB hA
  ext α
  rw [coeff_taylorSeriesND, rawTaylorND_comp, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  let pB : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm B.derivOrder
  let pA : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm A.derivOrder
  have hpBA : Finsupp.equivFunOnFinite.symm (compND B A).derivOrder + α = pB + pA + α := by
    ext i
    simp [pB, pA]
  rw [hpBA]
  let emb : (Fin d →₀ ℕ) × (Fin d →₀ ℕ) ↪ (Fin d →₀ ℕ) × (Fin d →₀ ℕ) :=
    ⟨fun kl ↦ (pB + kl.1, pA + kl.2), fun kl₁ kl₂ h ↦ by
      simp only [Prod.mk.injEq, add_right_inj] at h
      exact Prod.ext h.1 h.2⟩
  have emb_apply (kl : (Fin d →₀ ℕ) × (Fin d →₀ ℕ)) : emb kl = (pB + kl.1, pA + kl.2) := rfl
  have hsub : (Finset.antidiagonal α).map emb ⊆ Finset.antidiagonal (pB + pA + α) := by
    intro p hp
    rcases Finset.mem_map.mp hp with ⟨kl, hkl, rfl⟩
    rw [Finset.mem_antidiagonal] at hkl ⊢
    rw [emb_apply, ← hkl]
    ext i
    simp only [Finsupp.coe_add, Pi.add_apply]
    ring
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun kl _ ↦ ?_
    rw [emb_apply]
    simp only [coeff_taylorSeriesND, pB, pA]
  · intro p hp hnotmem
    have hp_sum : p.1 + p.2 = pB + pA + α := Finset.mem_antidiagonal.mp hp
    by_cases h1 : ∃ i, p.1 i < B.derivOrder i
    · rw [hB.1 p.1 h1, zero_mul]
    · by_cases h2 : ∃ i, p.2 i < A.derivOrder i
      · rw [hA.1 p.2 h2, mul_zero]
      · exfalso
        push Not at h1 h2
        refine hnotmem (Finset.mem_map.mpr ⟨(p.1 - pB, p.2 - pA), ?_, ?_⟩)
        · rw [Finset.mem_antidiagonal]
          ext i
          have hsum_i : p.1 i + p.2 i = B.derivOrder i + A.derivOrder i + α i := by
            simpa [pB, pA, add_assoc, equivFunOnFinite_symm_apply] using
              DFunLike.congr_fun hp_sum i
          have hi1 := h1 i
          have hi2 := h2 i
          simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, pB, pA,
            equivFunOnFinite_symm_apply]
          omega
        · ext i
          · rw [emb_apply]
            have hi1 := h1 i
            simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, pB,
              equivFunOnFinite_symm_apply]
            omega
          · rw [emb_apply]
            have hi2 := h2 i
            simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, pA,
              equivFunOnFinite_symm_apply]
            omega

/-- The `(α 0, α 1)` coefficient of the raw 2D Taylor series of `outerProduct Sx Sy` is the
product of the `α 0` coefficient of `rawTaylor1D Sx` and the `α 1` coefficient of
`rawTaylor1D Sy` (`sec:2dcomp`, eq. (544)). -/
theorem coeff_rawTaylorND_outerProduct (Sx Sy : Stencil1D) (α : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff α (rawTaylorND (outerProduct Sx Sy)) =
      PowerSeries.coeff (α 0) (rawTaylor1D Sx) * PowerSeries.coeff (α 1) (rawTaylor1D Sy) := by
  classical
  rw [coeff_rawTaylorND, outerProduct_weights, coeff_rawTaylor1D, coeff_rawTaylor1D]
  have h0 : ∀ w : Fin 2 → ℤ,
      (0 : ℝ) * ∏ i : Fin 2, ((w i : ℝ) ^ (α i) / ((α i).factorial : ℝ)) = 0 :=
    fun _ ↦ zero_mul _
  have hadd : ∀ (w : Fin 2 → ℤ) (c₁ c₂ : ℝ),
      (c₁ + c₂) * ∏ i : Fin 2, ((w i : ℝ) ^ (α i) / ((α i).factorial : ℝ)) =
        c₁ * ∏ i : Fin 2, ((w i : ℝ) ^ (α i) / ((α i).factorial : ℝ)) +
          c₂ * ∏ i : Fin 2, ((w i : ℝ) ^ (α i) / ((α i).factorial : ℝ)) :=
    fun _ c₁ c₂ ↦ add_mul c₁ c₂ _
  change (Sx.weights.sum fun u wu ↦ Sy.weights.sum fun v wv ↦
    Finsupp.single (![u, v]) (wu * wv)).sum
      (fun w c ↦ c * ∏ i : Fin 2, ((w i : ℝ) ^ (α i) / ((α i).factorial : ℝ))) = _
  rw [Finsupp.sum_sum_index h0 hadd]
  have hinner : ∀ (u : ℤ) (wu : ℝ),
      ((Sy.weights.sum fun v wv ↦ Finsupp.single (![u, v]) (wu * wv)).sum
        fun w c ↦ c * ∏ i : Fin 2, ((w i : ℝ) ^ (α i) / ((α i).factorial : ℝ))) =
        (wu * ((u : ℝ) ^ (α 0) / ((α 0).factorial : ℝ))) *
          Sy.weights.sum fun v wv ↦ wv * ((v : ℝ) ^ (α 1) / ((α 1).factorial : ℝ)) := by
    intro u wu
    rw [Finsupp.sum_sum_index h0 hadd]
    have hsingle : ∀ (v : ℤ) (wv : ℝ),
        (Finsupp.single (![u, v]) (wu * wv)).sum
          (fun w c ↦ c * ∏ i : Fin 2, ((w i : ℝ) ^ (α i) / ((α i).factorial : ℝ))) =
          (wu * ((u : ℝ) ^ (α 0) / ((α 0).factorial : ℝ))) *
            (wv * ((v : ℝ) ^ (α 1) / ((α 1).factorial : ℝ))) := by
      intro v wv
      rw [Finsupp.sum_single_index (h0 _)]
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    simp_rw [hsingle]
    simp only [Finsupp.sum, ← Finset.mul_sum]
  simp_rw [hinner]
  simp only [Finsupp.sum, ← Finset.sum_mul]

/-- The `(α 0, α 1)` coefficient of the derivative-shifted 2D Taylor series of
`outerProduct Sx Sy` is the product of the corresponding 1D shifted Taylor coefficients
(`sec:2dcomp`, eq. (544)). -/
theorem coeff_taylorSeriesND_outerProduct (Sx Sy : Stencil1D) (α : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff α (taylorSeriesND (outerProduct Sx Sy)) =
      PowerSeries.coeff (α 0) (taylorSeries1D Sx) *
        PowerSeries.coeff (α 1) (taylorSeries1D Sy) := by
  rw [coeff_taylorSeriesND, coeff_rawTaylorND_outerProduct, coeff_taylorSeries1D,
    coeff_taylorSeries1D]
  simp [outerProduct_derivOrder]

/-! ### 3. Order of Accuracy and Leading Error Coefficient (`Lemma:Accuracy`, `Prop:CoeffAccuracy`)
-/

/-- Lemma (`\label{Lemma:Accuracy}`, lower bound): if `T_A` has order of accuracy `q_a` and `T_B`
has order of accuracy `q_b`, then `T_B * T_A` has constant coefficient `1` and vanishing
coefficients of orders `1 ≤ k < min q_a q_b`. -/
theorem hasAccuracyOrder1D_ge_mul {T_A T_B : PowerSeries ℝ} {q_a q_b : ℕ}
    (hA : HasAccuracyOrder1D T_A q_a) (hB : HasAccuracyOrder1D T_B q_b) :
    PowerSeries.coeff 0 (T_B * T_A) = 1 ∧
      ∀ k, 1 ≤ k → k < min q_a q_b → PowerSeries.coeff k (T_B * T_A) = 0 := by
  rw [hasAccuracyOrder1D_iff] at hA hB
  refine ⟨?_, fun k hk1 hkq ↦ ?_⟩
  · rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      ← congrFun PowerSeries.coeff_zero_eq_constantCoeff T_B,
      ← congrFun PowerSeries.coeff_zero_eq_constantCoeff T_A, hB.2.1, hA.2.1, mul_one]
  · rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ij hij ↦ ?_
    have hij_sum : ij.1 + ij.2 = k := Finset.mem_antidiagonal.mp hij
    rcases Nat.eq_zero_or_pos ij.1 with h0 | hpos
    · have hj1 : 1 ≤ ij.2 := by omega
      have hjq : ij.2 < q_a := by omega
      rw [hA.2.2.1 ij.2 hj1 hjq, mul_zero]
    · have hiq : ij.1 < q_b := by omega
      rw [hB.2.2.1 ij.1 hpos hiq, zero_mul]

/-- The `(min q_a q_b)`-th coefficient of `T_B * T_A` equals the sum of the `(min q_a q_b)`-th
coefficients of `T_A` and `T_B`. -/
theorem coeff_min_mul_eq_add {T_A T_B : PowerSeries ℝ} {q_a q_b : ℕ}
    (hA : HasAccuracyOrder1D T_A q_a) (hB : HasAccuracyOrder1D T_B q_b) :
    PowerSeries.coeff (min q_a q_b) (T_B * T_A) =
      leadingErrorCoeff1D T_A (min q_a q_b) + leadingErrorCoeff1D T_B (min q_a q_b) := by
  rw [hasAccuracyOrder1D_iff] at hA hB
  set q := min q_a q_b
  have hq1 : 1 ≤ q := le_min hA.1 hB.1
  have hne0 : (0, q) ≠ (q, 0) := by
    intro h
    have : 0 = q := congr_arg Prod.fst h
    omega
  rw [PowerSeries.coeff_mul, leadingErrorCoeff1D_apply, leadingErrorCoeff1D_apply]
  have hsub : ({(0, q), (q, 0)} : Finset (ℕ × ℕ)) ⊆ Finset.antidiagonal q := by
    intro ij hij
    simp only [Finset.mem_insert, Finset.mem_singleton] at hij
    rcases hij with rfl | rfl <;> simp [Finset.mem_antidiagonal]
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair hne0, hB.2.1, hA.2.1, one_mul, mul_one]
  · intro ij hij hnotmem
    have hij_sum : ij.1 + ij.2 = q := Finset.mem_antidiagonal.mp hij
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnotmem
    have hi1 : 1 ≤ ij.1 := by
      by_contra h0
      apply hnotmem.1
      ext <;> omega
    have hiq : ij.1 < q_b := by
      have hne_q : ij.1 ≠ q := by
        intro heq
        apply hnotmem.2
        ext <;> omega
      have hqb : q ≤ q_b := min_le_right q_a q_b
      omega
    rw [hB.2.2.1 ij.1 hi1 hiq, zero_mul]

/-- Proposition (`\label{Prop:CoeffAccuracy}`): piecewise formula for the `(min q_a q_b)`-th
error coefficient of `T_B * T_A`. -/
theorem leadingErrorCoeff1D_mul {T_A T_B : PowerSeries ℝ} {q_a q_b : ℕ}
    (hA : HasAccuracyOrder1D T_A q_a) (hB : HasAccuracyOrder1D T_B q_b) :
    leadingErrorCoeff1D (T_B * T_A) (min q_a q_b) =
      if q_a < q_b then leadingErrorCoeff1D T_A q_a
      else if q_b < q_a then leadingErrorCoeff1D T_B q_b
      else leadingErrorCoeff1D T_A q_a + leadingErrorCoeff1D T_B q_b := by
  have hsum := coeff_min_mul_eq_add hA hB
  rw [hasAccuracyOrder1D_iff] at hA hB
  rw [leadingErrorCoeff1D_apply] at hsum ⊢
  rw [hsum]
  split_ifs with hlt1 hlt2
  · have hmin : min q_a q_b = q_a := min_eq_left (le_of_lt hlt1)
    simp only [hmin, leadingErrorCoeff1D_apply, hB.2.2.1 q_a hA.1 hlt1, add_zero]
  · have hmin : min q_a q_b = q_b := min_eq_right (le_of_lt hlt2)
    simp only [hmin, leadingErrorCoeff1D_apply, hA.2.2.1 q_b hB.1 hlt2, zero_add]
  · have heq : q_a = q_b := by omega
    subst heq
    simp

/-- Lemma (`\label{Lemma:Accuracy}`) & Proposition (`\label{Prop:CoeffAccuracy}`): when the
leading error terms do not cancel (`q_a ≠ q_b ∨ t_{q_a} + t_{q_b} ≠ 0`), `T_B * T_A` has exact
order of accuracy `min q_a q_b`. -/
theorem hasAccuracyOrder1D_mul {T_A T_B : PowerSeries ℝ} {q_a q_b : ℕ}
    (hA : HasAccuracyOrder1D T_A q_a) (hB : HasAccuracyOrder1D T_B q_b)
    (hne : q_a ≠ q_b ∨ leadingErrorCoeff1D T_A q_a + leadingErrorCoeff1D T_B q_b ≠ 0) :
    HasAccuracyOrder1D (T_B * T_A) (min q_a q_b) := by
  have hge := hasAccuracyOrder1D_ge_mul hA hB
  have hlead := leadingErrorCoeff1D_mul hA hB
  rw [hasAccuracyOrder1D_iff] at hA hB ⊢
  refine ⟨le_min hA.1 hB.1, hge.1, hge.2, ?_⟩
  rw [← leadingErrorCoeff1D_apply, hlead]
  split_ifs with hlt1 hlt2
  · exact hA.2.2.2
  · exact hB.2.2.2
  · have heq : q_a = q_b := by omega
    rcases hne with hne' | hsum_ne
    · exact absurd heq hne'
    · exact hsum_ne

/-- Composing two consistent 1D stencils `A` and `B` of accuracy orders `q_a` and `q_b` yields a
composed stencil `comp1D B A` of accuracy order `min q_a q_b` under non-cancellation
`q_a ≠ q_b ∨ leadingErrorCoeff1D (taylorSeries1D A) q_a +`
`leadingErrorCoeff1D (taylorSeries1D B) q_b ≠ 0`. -/
theorem hasAccuracyOrder1D_comp {B A : Stencil1D} {q_a q_b : ℕ}
    (hconsA : IsConsistent1D A) (hconsB : IsConsistent1D B)
    (haccA : HasAccuracyOrder1D (taylorSeries1D A) q_a)
    (haccB : HasAccuracyOrder1D (taylorSeries1D B) q_b)
    (hne : q_a ≠ q_b ∨
      leadingErrorCoeff1D (taylorSeries1D A) q_a +
        leadingErrorCoeff1D (taylorSeries1D B) q_b ≠ 0) :
    HasAccuracyOrder1D (taylorSeries1D (comp1D B A)) (min q_a q_b) := by
  rw [taylorSeries1D_comp hconsB hconsA]
  exact hasAccuracyOrder1D_mul haccA haccB hne

/-- Higher-dimensional outer-product accuracy (`sec:2dcomp`, lines 575–596): the outer product of
two 1D stencils of accuracy orders `q_x` and `q_y` has total-degree order of accuracy
`min q_x q_y`. -/
theorem hasAccuracyOrderND_outerProduct {Sx Sy : Stencil1D} {q_x q_y : ℕ}
    (hx : HasAccuracyOrder1D (taylorSeries1D Sx) q_x)
    (hy : HasAccuracyOrder1D (taylorSeries1D Sy) q_y) :
    HasAccuracyOrderND (taylorSeriesND (outerProduct Sx Sy)) (min q_x q_y) := by
  rw [hasAccuracyOrder1D_iff] at hx hy
  rw [hasAccuracyOrderND_iff]
  refine ⟨le_min hx.1 hy.1, ?_, ?_, ?_⟩
  · rw [coeff_taylorSeriesND_outerProduct]
    simp [hx.2.1, hy.2.1]
  · intro α h1 hlt
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h1 hlt
    rw [coeff_taylorSeriesND_outerProduct]
    rcases Nat.eq_zero_or_pos (α 0) with h0 | hpos
    · have hy1 : 1 ≤ α 1 := by omega
      have hylt : α 1 < q_y := by omega
      rw [hy.2.2.1 (α 1) hy1 hylt, mul_zero]
    · have hxlt : α 0 < q_x := by omega
      rw [hx.2.2.1 (α 0) hpos hxlt, zero_mul]
  · have h10 : (1 : Fin 2) ≠ 0 := by decide
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    rcases le_or_gt q_x q_y with hle | hgt
    · refine ⟨Finsupp.single 0 q_x, ?_, ?_⟩
      · rw [Finsupp.sum_single_index rfl, min_eq_left hle]
      · rw [coeff_taylorSeriesND_outerProduct, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne h10, hy.2.1, mul_one]
        exact hx.2.2.2
    · refine ⟨Finsupp.single 1 q_y, ?_, ?_⟩
      · rw [Finsupp.sum_single_index rfl, min_eq_right (le_of_lt hgt)]
      · rw [coeff_taylorSeriesND_outerProduct, Finsupp.single_eq_of_ne h01,
          Finsupp.single_eq_same, hx.2.1, one_mul]
        exact hy.2.2.2

/-! ### 4. Analytic Truncation Error Bounds (`iteratedDeriv` + `Asymptotics.IsBigO`) -/

/-- Analytic truncation error bound for any consistent 1D stencil `S` whose shifted Taylor
coefficients vanish in orders `1 ≤ k < q`: `apply1D S h f x₀ - iteratedDeriv S.derivOrder f x₀`
is `O(h^q)` as `h → 0` (`h ≠ 0`). -/
theorem apply1D_sub_iteratedDeriv_isBigO_of_vanishing {S : Stencil1D} {q : ℕ} {f : ℝ → ℝ}
    (hq : 1 ≤ q) (hf : ContDiff ℝ (S.derivOrder + q) f) (hcons : IsConsistent1D S)
    (hvanish : ∀ k, 1 ≤ k → k < q → PowerSeries.coeff k (taylorSeries1D S) = 0) (x₀ : ℝ) :
    (fun h ↦ apply1D S h f x₀ - iteratedDeriv S.derivOrder f x₀) =O[𝓝[≠] 0]
      (fun h ↦ h ^ q) := by
  rw [isConsistent1D_iff] at hcons
  let p := S.derivOrder
  let N := p + q
  have htaylor : (fun x ↦ f x - taylorWithinEval f N Set.univ x₀ x) =O[𝓝 x₀]
      (fun x ↦ (x - x₀) ^ N) := by
    have h0 := (taylor_isLittleO convex_univ (Set.mem_univ x₀) hf.contDiffOn).isBigO
    rwa [nhdsWithin_univ] at h0
  have hrem_u : ∀ u : ℤ,
      (fun h ↦ f (x₀ + (u : ℝ) * h) -
        ∑ k ∈ Finset.range (N + 1),
          ((k.factorial : ℝ)⁻¹ * ((u : ℝ) * h) ^ k) * iteratedDeriv k f x₀) =O[𝓝[≠] 0]
        (fun h ↦ h ^ N) := by
    intro u
    have hcont : Continuous (fun h : ℝ ↦ x₀ + (u : ℝ) * h) := by fun_prop
    have htend : Filter.Tendsto (fun h : ℝ ↦ x₀ + (u : ℝ) * h) (𝓝[≠] 0) (𝓝 x₀) := by
      have h0 : x₀ + (u : ℝ) * (0 : ℝ) = x₀ := by ring
      simpa only [h0] using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    have hcomp := htaylor.comp_tendsto htend
    have hpow : (fun h : ℝ ↦ ((x₀ + (u : ℝ) * h) - x₀) ^ N) =O[𝓝[≠] 0] (fun h ↦ h ^ N) := by
      have h_eq : (fun h : ℝ ↦ ((x₀ + (u : ℝ) * h) - x₀) ^ N) =
          fun h : ℝ ↦ (u : ℝ) ^ N * h ^ N := by
        ext h
        rw [add_sub_cancel_left, mul_pow]
      rw [h_eq]
      exact (Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ N) (𝓝[≠] 0)).const_mul_left ((u : ℝ) ^ N)
    refine (hcomp.trans hpow).congr'
      (Filter.Eventually.of_forall fun h ↦ ?_) Filter.EventuallyEq.rfl
    dsimp only [Function.comp_def]
    rw [taylor_within_apply]
    simp [iteratedDerivWithin_univ]
  have hsum_rem :
      (fun h ↦ ∑ u ∈ S.weights.support, S.weights u *
        (f (x₀ + (u : ℝ) * h) -
          ∑ k ∈ Finset.range (N + 1),
            ((k.factorial : ℝ)⁻¹ * ((u : ℝ) * h) ^ k) * iteratedDeriv k f x₀)) =O[𝓝[≠] 0]
        (fun h ↦ h ^ N) := by
    convert Asymptotics.IsBigO.sum (s := S.weights.support) fun u _ ↦
      (hrem_u u).const_mul_left (S.weights u) using 1
    ext h
    simp
  have hlead :
      (fun h ↦ PowerSeries.coeff N (rawTaylor1D S) * iteratedDeriv N f x₀ * h ^ N) =O[𝓝[≠] 0]
        (fun h ↦ h ^ N) :=
    (Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ N) (𝓝[≠] 0)).const_mul_left _
  have hcomb :
      (fun h ↦ ∑ u ∈ S.weights.support, S.weights u * f (x₀ + (u : ℝ) * h) -
        iteratedDeriv p f x₀ * h ^ p) =O[𝓝[≠] 0] (fun h ↦ h ^ N) := by
    refine (hsum_rem.add hlead).congr' (Filter.Eventually.of_forall fun h ↦ ?_)
      Filter.EventuallyEq.rfl
    have hpoly :
        (∑ u ∈ S.weights.support, S.weights u *
          ∑ k ∈ Finset.range (N + 1),
            ((k.factorial : ℝ)⁻¹ * ((u : ℝ) * h) ^ k) * iteratedDeriv k f x₀) =
          ∑ k ∈ Finset.range (N + 1),
            PowerSeries.coeff k (rawTaylor1D S) * iteratedDeriv k f x₀ * h ^ k := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [coeff_rawTaylor1D, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [mul_pow, div_eq_mul_inv]
      ring
    have hcoeff_split :
        (∑ k ∈ Finset.range (N + 1),
          PowerSeries.coeff k (rawTaylor1D S) * iteratedDeriv k f x₀ * h ^ k) =
          iteratedDeriv p f x₀ * h ^ p +
            PowerSeries.coeff N (rawTaylor1D S) * iteratedDeriv N f x₀ * h ^ N := by
      rw [Finset.sum_range_succ]
      congr 1
      have hp_mem : p ∈ Finset.range N :=
        Finset.mem_range.mpr (Nat.lt_add_of_pos_right (by omega))
      rw [Finset.sum_eq_single p]
      · rw [hcons.2, one_mul]
      · intro k hk hkne
        have hlt : k < p + q := Finset.mem_range.mp hk
        rcases lt_or_gt_of_ne hkne with hltp | hgtp
        · rw [hcons.1 k hltp, zero_mul, zero_mul]
        · have hj1 : 1 ≤ k - p := Nat.sub_pos_of_lt hgtp
          have hjq : k - p < q := Nat.sub_lt_left_of_lt_add (le_of_lt hgtp) hlt
          have hceq : PowerSeries.coeff k (rawTaylor1D S) =
              PowerSeries.coeff (k - p) (taylorSeries1D S) := by
            rw [coeff_taylorSeries1D, Nat.add_sub_of_le (le_of_lt hgtp)]
          rw [hceq, hvanish (k - p) hj1 hjq, zero_mul, zero_mul]
      · intro hnotmem
        exact absurd hp_mem hnotmem
    simp only [mul_sub, Finset.sum_sub_distrib, hpoly, hcoeff_split]
    ring
  have hscale :
      (fun h : ℝ ↦ h ^ (-(p : ℤ)) *
        (∑ u ∈ S.weights.support, S.weights u * f (x₀ + (u : ℝ) * h) -
          iteratedDeriv p f x₀ * h ^ p)) =O[𝓝[≠] 0]
        (fun h : ℝ ↦ h ^ (-(p : ℤ)) * h ^ N) :=
    (Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ (-(p : ℤ))) (𝓝[≠] 0)).mul hcomb
  refine hscale.congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    rw [apply1D_def]
    change h ^ (-(p : ℤ)) *
      (∑ u ∈ S.weights.support, S.weights u * f (x₀ + (u : ℝ) * h) -
        iteratedDeriv p f x₀ * h ^ p) =
      h ^ (-(p : ℤ)) * ∑ u ∈ S.weights.support, S.weights u * f (x₀ + (u : ℝ) * h) -
        iteratedDeriv p f x₀
    rw [mul_sub, ← mul_assoc, mul_comm (h ^ (-(p : ℤ))) (iteratedDeriv p f x₀), mul_assoc,
      ← zpow_natCast h p, ← zpow_add₀ hh, neg_add_cancel, zpow_zero, mul_one]
  · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    change h ^ (-(p : ℤ)) * h ^ (p + q) = h ^ q
    rw [← zpow_natCast h (p + q), ← zpow_natCast h q, ← zpow_add₀ hh, Nat.cast_add]
    congr 1
    omega

/-- Analytic truncation error bound for a consistent 1D stencil `S` of order of accuracy `q`:
`apply1D S h f x₀ - iteratedDeriv S.derivOrder f x₀ = O(h^q)` as `h → 0` (`h ≠ 0`). -/
theorem apply1D_sub_iteratedDeriv_isBigO {S : Stencil1D} {q : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ (S.derivOrder + q) f) (hcons : IsConsistent1D S)
    (hacc : HasAccuracyOrder1D (taylorSeries1D S) q) (x₀ : ℝ) :
    (fun h ↦ apply1D S h f x₀ - iteratedDeriv S.derivOrder f x₀) =O[𝓝[≠] 0]
      (fun h ↦ h ^ q) :=
  apply1D_sub_iteratedDeriv_isBigO_of_vanishing ((hasAccuracyOrder1D_iff _ _).mp hacc).1 hf hcons
    ((hasAccuracyOrder1D_iff _ _).mp hacc).2.2.1 x₀

/-- Analytic truncation error bound for a composed 1D stencil `comp1D B A` of component accuracy
orders `q_a` and `q_b`:
`apply1D (comp1D B A) h f x₀ - iteratedDeriv (B.derivOrder + A.derivOrder) f x₀`
is `O(h ^ min q_a q_b)` as `h → 0` (`h ≠ 0`). -/
theorem apply1D_comp_sub_iteratedDeriv_isBigO {B A : Stencil1D} {q_a q_b : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ (B.derivOrder + A.derivOrder + min q_a q_b) f)
    (hconsA : IsConsistent1D A) (hconsB : IsConsistent1D B)
    (haccA : HasAccuracyOrder1D (taylorSeries1D A) q_a)
    (haccB : HasAccuracyOrder1D (taylorSeries1D B) q_b) (x₀ : ℝ) :
    (fun h ↦ apply1D (comp1D B A) h f x₀ - iteratedDeriv (B.derivOrder + A.derivOrder) f x₀)
      =O[𝓝[≠] 0] (fun h ↦ h ^ min q_a q_b) := by
  have hcons := hconsB.comp hconsA
  have hq : 1 ≤ min q_a q_b :=
    le_min ((hasAccuracyOrder1D_iff _ _).mp haccA).1 ((hasAccuracyOrder1D_iff _ _).mp haccB).1
  have hvanish : ∀ k, 1 ≤ k → k < min q_a q_b →
      PowerSeries.coeff k (taylorSeries1D (comp1D B A)) = 0 := by
    rw [taylorSeries1D_comp hconsB hconsA]
    exact (hasAccuracyOrder1D_ge_mul haccA haccB).2
  have hres := apply1D_sub_iteratedDeriv_isBigO_of_vanishing hq
    (by simpa [comp1D_derivOrder] using hf) hcons hvanish x₀
  simpa [comp1D_derivOrder] using hres

end Papers.arxiv_2205_03354
