module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepanshu Kush, Shubhangi Saraf, "Improved
   Low-Depth Set-Multilinear Circuit Lower Bounds", lipics-ccc-2022-38, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2022.38. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Matrix.Rank
public import PaperLib.Computability.Circuit.AlgebraicFormula.Defs

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-!
# Core Definitions for Low-Depth Set-Multilinear Formula Lower Bounds

This module defines the foundational objects of Kush and Saraf (LIPIcs CCC 2022):
set-multilinear polynomials and formulas over `PaperLib.AlgFormula`, the Nisan–Wigderson
design-based polynomials `NW_{n,d}` (Definition 4), real-valued words, partial derivative matrices,
and the relative rank measure `relrk_w` (Definitions 5 and 6), together with finite uniform
probability helpers for symmetric words `w ∈ {k, -k}^d`.
-/

public section

namespace Papers.lipics_ccc_2022_38

open PaperLib
open scoped BigOperators

section SetMultilinear

variable {F : Type*} [CommSemiring F] {n d : ℕ}

/-- Set-multilinear exponent vector selecting variable `(a j, j)` from each variable set
`X_j` (`j ∈ S`). -/
noncomputable def smMonomial (S : Finset (Fin d)) (a : S → Fin n) : (Fin n × Fin d) →₀ ℕ :=
  ∑ j : S, Finsupp.single (a j, j.1) 1

theorem smMonomial_apply (S : Finset (Fin d)) (a : S → Fin n) (i : Fin n) (j : Fin d) :
    smMonomial S a (i, j) = if h : j ∈ S then if a ⟨j, h⟩ = i then 1 else 0 else 0 := by
  unfold smMonomial
  change Finsupp.applyAddHom (i, j) (∑ b : S, Finsupp.single (a b, b.1) 1) = _
  rw [map_sum]
  by_cases hj : j ∈ S
  · simp only [hj, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp [Finsupp.single_apply]
    · intro b _ hb
      have hne : b.1 ≠ j := fun h => hb (Subtype.ext h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hj, ↓reduceDIte]
    refine Finset.sum_eq_zero fun b _ => ?_
    have hne : b.1 ≠ j := fun h => hj (h ▸ b.2)
    simp [hne]

theorem smMonomial_injective (S : Finset (Fin d)) :
    Function.Injective (smMonomial (n := n) S) := by
  intro a b hab
  funext j
  have h := congrArg (fun m => m (a j, j.1)) hab
  rw [smMonomial_apply, smMonomial_apply] at h
  simp only [j.2, ↓reduceDIte, ↓reduceIte] at h
  by_contra hne
  have hne' : b j ≠ a j := Ne.symm hne
  simp [hne'] at h

theorem smMonomial_sum_col (S : Finset (Fin d)) (a : S → Fin n) (j : Fin d) :
    (∑ i : Fin n, smMonomial S a (i, j)) = if j ∈ S then 1 else 0 := by
  by_cases hj : j ∈ S
  · simp only [hj, ↓reduceIte]
    calc
      ∑ i : Fin n, smMonomial S a (i, j)
          = ∑ i : Fin n, if a ⟨j, hj⟩ = i then 1 else 0 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              simp [smMonomial_apply, hj]
      _ = 1 := by simp
  · simp only [hj, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [smMonomial_apply, hj]

theorem smMonomial_add_disjoint {S T : Finset (Fin d)} (hST : Disjoint S T)
    (a : S → Fin n) (b : T → Fin n) :
    smMonomial S a + smMonomial T b =
      smMonomial (S ∪ T) (fun j =>
        if hj : j.1 ∈ S then a ⟨j.1, hj⟩
        else b ⟨j.1, (Finset.mem_union.mp j.2).resolve_left hj⟩) := by
  ext ⟨i, j⟩
  simp only [Finsupp.add_apply, smMonomial_apply]
  by_cases hjS : j ∈ S
  · have hjT : j ∉ T := Finset.disjoint_left.mp hST hjS
    have hjU : j ∈ S ∪ T := Finset.mem_union_left T hjS
    simp [hjS, hjT, hjU]
  · by_cases hjT : j ∈ T
    · have hjU : j ∈ S ∪ T := Finset.mem_union_right S hjT
      simp [hjS, hjT, hjU]
    · have hjU : j ∉ S ∪ T := by simp [hjS, hjT]
      simp [hjS, hjT, hjU]

theorem prod_X_eq_monomial_smMonomial (S : Finset (Fin d)) (a : S → Fin n) :
    (∏ j : S, MvPolynomial.X (R := F) (a j, j.1)) =
      MvPolynomial.monomial (smMonomial S a) 1 := by
  unfold smMonomial
  simp only [MvPolynomial.X]
  rw [MvPolynomial.monomial_sum_one]

/-- A polynomial `P ∈ F[X]` is set-multilinear with respect to the sub-partition `(X_j)_{j ∈ S}`
if every monomial in its support has degree `1` in each `X_j` for `j ∈ S` and degree `0` in each
`X_j` for `j ∉ S` (Section 1.2 and Definition 6). -/
@[expose] def IsSetMultilinear (S : Finset (Fin d)) (P : MvPolynomial (Fin n × Fin d) F) : Prop :=
  ∀ m ∈ P.support, ∀ j : Fin d, (∑ i : Fin n, m (i, j)) = if j ∈ S then 1 else 0

theorem isSetMultilinear_zero (S : Finset (Fin d)) :
    IsSetMultilinear S (0 : MvPolynomial (Fin n × Fin d) F) := by
  intro m hm
  simp at hm

theorem isSetMultilinear_add {S : Finset (Fin d)} {P Q : MvPolynomial (Fin n × Fin d) F}
    (hP : IsSetMultilinear S P) (hQ : IsSetMultilinear S Q) :
    IsSetMultilinear S (P + Q) := by
  intro m hm j
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
  · exact hP m h1 j
  · exact hQ m h2 j

theorem isSetMultilinear_smul {S : Finset (Fin d)} {P : MvPolynomial (Fin n × Fin d) F}
    (c : F) (hP : IsSetMultilinear S P) : IsSetMultilinear S (c • P) := by
  intro m hm j
  exact hP m (MvPolynomial.support_smul hm) j

theorem isSetMultilinear_sum {ι : Type*} (I : Finset ι) {S : Finset (Fin d)}
    (f : ι → MvPolynomial (Fin n × Fin d) F) (hf : ∀ i ∈ I, IsSetMultilinear S (f i)) :
    IsSetMultilinear S (∑ i ∈ I, f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using isSetMultilinear_zero (F := F) (n := n) S
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isSetMultilinear_add (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

theorem isSetMultilinear_one :
    IsSetMultilinear (∅ : Finset (Fin d)) (1 : MvPolynomial (Fin n × Fin d) F) := by
  intro m hm j
  have hm0 : m = 0 := by
    have hne : (1 : MvPolynomial (Fin n × Fin d) F).coeff m ≠ 0 :=
      MvPolynomial.mem_support_iff.mp hm
    by_contra h0
    apply hne
    rw [MvPolynomial.coeff_one]
    simp [Ne.symm h0]
  subst hm0
  simp

theorem isSetMultilinear_X (i : Fin n) (j : Fin d) :
    IsSetMultilinear ({j} : Finset (Fin d)) (MvPolynomial.X (R := F) (i, j)) := by
  intro m hm j'
  have hm0 : m = Finsupp.single (i, j) 1 := by
    have hsub := MvPolynomial.support_monomial_subset (s := Finsupp.single (i, j) 1) (a := (1 : F))
      hm
    simpa using hsub
  subst hm0
  by_cases hj : j' = j
  · subst hj
    simp [Finsupp.single_apply]
  · simp [hj]

theorem isSetMultilinear_monomial_smMonomial (S : Finset (Fin d)) (a : S → Fin n) (c : F) :
    IsSetMultilinear S (MvPolynomial.monomial (smMonomial S a) c) := by
  intro m hm j
  have hm0 : m = smMonomial S a := by
    have hsub := MvPolynomial.support_monomial_subset hm
    simpa using hsub
  subst hm0
  exact smMonomial_sum_col S a j

theorem isSetMultilinear_mul {S T : Finset (Fin d)} (hST : Disjoint S T)
    {P Q : MvPolynomial (Fin n × Fin d) F}
    (hP : IsSetMultilinear S P) (hQ : IsSetMultilinear T Q) :
    IsSetMultilinear (S ∪ T) (P * Q) := by
  intro m hm j
  rcases Finset.mem_add.mp (MvPolynomial.support_mul P Q hm) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
  simp only [Finsupp.add_apply, Finset.sum_add_distrib]
  rw [hP m₁ hm₁ j, hQ m₂ hm₂ j]
  by_cases hjS : j ∈ S
  · have hjT : j ∉ T := Finset.disjoint_left.mp hST hjS
    simp [hjS, hjT]
  · by_cases hjT : j ∈ T
    · simp [hjS, hjT]
    · simp [hjS, hjT]

theorem eq_of_isSetMultilinear_ne_zero {S T : Finset (Fin d)}
    {P : MvPolynomial (Fin n × Fin d) F} (hP0 : P ≠ 0)
    (hS : IsSetMultilinear S P) (hT : IsSetMultilinear T P) : S = T := by
  obtain ⟨m, hm⟩ : P.support.Nonempty := by
    rwa [Finset.nonempty_iff_ne_empty, ne_eq, MvPolynomial.support_eq_empty]
  ext j
  have h1 := hS m hm j
  have h2 := hT m hm j
  rw [h1] at h2
  by_cases hjS : j ∈ S <;> by_cases hjT : j ∈ T <;> simp [hjS, hjT] at h2 ⊢

theorem exists_smMonomial_of_mem_support {S : Finset (Fin d)}
    {P : MvPolynomial (Fin n × Fin d) F} (hP : IsSetMultilinear S P)
    {m : (Fin n × Fin d) →₀ ℕ} (hm : m ∈ P.support) :
    ∃ a : S → Fin n, m = smMonomial S a := by
  have hex : ∀ j : S, ∃ i : Fin n, m (i, j.1) = 1 ∧ ∀ i' : Fin n, i' ≠ i → m (i', j.1) = 0 := by
    intro j
    have hsum : (∑ i : Fin n, m (i, j.1)) = 1 := by
      simpa [j.2] using hP m hm j.1
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (by omega : (∑ i : Fin n, m (i, j.1)) ≠ 0)
    have hle : m (i, j.1) ≤ 1 := by
      have h1 := Finset.single_le_sum (f := fun i' : Fin n => m (i', j.1))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    have heq1 : m (i, j.1) = 1 := by omega
    refine ⟨i, heq1, fun i' hi' => ?_⟩
    have hsplit : m (i, j.1) + ∑ k ∈ Finset.univ.erase i, m (k, j.1) = 1 := by
      have h := Finset.add_sum_erase Finset.univ (fun k : Fin n => m (k, j.1)) (Finset.mem_univ i)
      omega
    have hrest : ∑ k ∈ Finset.univ.erase i, m (k, j.1) = 0 := by omega
    exact Finset.sum_eq_zero_iff.mp hrest i' (Finset.mem_erase.mpr ⟨hi', Finset.mem_univ _⟩)
  choose a ha1 ha0 using hex
  refine ⟨a, ?_⟩
  ext ⟨i, j⟩
  rw [smMonomial_apply]
  by_cases hj : j ∈ S
  · simp only [hj, ↓reduceDIte]
    by_cases hi : a ⟨j, hj⟩ = i
    · subst hi; simp [ha1]
    · simp only [hi, ↓reduceIte]; exact ha0 ⟨j, hj⟩ i (Ne.symm hi)
  · simp only [hj, ↓reduceDIte]
    have hsum : (∑ i' : Fin n, m (i', j)) = 0 := by
      simpa [hj] using hP m hm j
    exact Finset.sum_eq_zero_iff.mp hsum i (Finset.mem_univ i)

/-- Projection of a polynomial onto its `S`-set-multilinear component. -/
noncomputable def smProject (S : Finset (Fin d)) (P : MvPolynomial (Fin n × Fin d) F) :
    MvPolynomial (Fin n × Fin d) F :=
  ∑ a : S → Fin n, MvPolynomial.monomial (smMonomial S a) (P.coeff (smMonomial S a))

theorem smProject_coeff (S : Finset (Fin d)) (P : MvPolynomial (Fin n × Fin d) F)
    (m : (Fin n × Fin d) →₀ ℕ) :
    (smProject S P).coeff m =
      if ∃ a : S → Fin n, m = smMonomial S a then P.coeff m else 0 := by
  classical
  unfold smProject
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  split_ifs with h
  · rcases h with ⟨a, rfl⟩
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      have hne : smMonomial S b ≠ smMonomial S a := fun heq => hb (smMonomial_injective S heq)
      simp [hne]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · refine Finset.sum_eq_zero fun b _ => ?_
    have hne : smMonomial S b ≠ m := fun heq => h ⟨b, heq.symm⟩
    simp [hne]

theorem isSetMultilinear_smProject (S : Finset (Fin d)) (P : MvPolynomial (Fin n × Fin d) F) :
    IsSetMultilinear S (smProject S P) :=
  isSetMultilinear_sum _ _ fun a _ => isSetMultilinear_monomial_smMonomial S a _

theorem smProject_add (S : Finset (Fin d)) (P Q : MvPolynomial (Fin n × Fin d) F) :
    smProject S (P + Q) = smProject S P + smProject S Q := by
  ext m
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, smProject_coeff]
  split_ifs <;> simp

theorem smProject_smul (S : Finset (Fin d)) (c : F) (P : MvPolynomial (Fin n × Fin d) F) :
    smProject S (c • P) = c • smProject S P := by
  ext m
  simp only [MvPolynomial.coeff_smul, smul_eq_mul, smProject_coeff]
  split_ifs <;> simp

theorem smProject_eq_self {S : Finset (Fin d)} {P : MvPolynomial (Fin n × Fin d) F}
    (hP : IsSetMultilinear S P) : smProject S P = P := by
  ext m
  rw [smProject_coeff]
  split_ifs with h
  · rfl
  · by_contra hne
    have hm : m ∈ P.support := MvPolynomial.mem_support_iff.mpr (Ne.symm hne)
    exact h (exists_smMonomial_of_mem_support hP hm)

theorem smProject_eq_zero_of_ne {S T : Finset (Fin d)} (hne : S ≠ T)
    {P : MvPolynomial (Fin n × Fin d) F} (hP : IsSetMultilinear T P) :
    smProject S P = 0 := by
  ext m
  rw [smProject_coeff]
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  split_ifs with h
  · rcases h with ⟨a, rfl⟩
    by_contra hc
    have hm : smMonomial S a ∈ P.support := MvPolynomial.mem_support_iff.mpr hc
    have hST : S = T := by
      ext j
      have h1 := smMonomial_sum_col S a j
      have h2 := hP (smMonomial S a) hm j
      rw [h1] at h2
      by_cases hjS : j ∈ S <;> by_cases hjT : j ∈ T <;> simp [hjS, hjT] at h2 ⊢
    exact hne hST
  · rfl

/-- A formula is set-multilinear with respect to the variable sub-partition `(X_j)_{j ∈ S}` if
every subformula computes a set-multilinear polynomial with respect to some subset of `[d]` and
the root computes a polynomial set-multilinear with respect to `S` (Section 1.2). -/
@[expose] def IsSetMultilinearFormulaOn (S : Finset (Fin d))
    (Φ : AlgFormula F (Fin n × Fin d)) : Prop :=
  (∀ g, AlgFormula.Subformula g Φ → ∃ T : Finset (Fin d), IsSetMultilinear T g.evalComm) ∧
    IsSetMultilinear S Φ.evalComm

/-- A formula is set-multilinear with respect to `(X_1, ..., X_d)` (Section 1.2). -/
@[expose] def IsSetMultilinearFormula (Φ : AlgFormula F (Fin n × Fin d)) : Prop :=
  IsSetMultilinearFormulaOn Finset.univ Φ

end SetMultilinear

section FormulaNodeSize

/-- Total number of nodes (leaves plus internal gates) in an algebraic formula (Section 1.1). -/
@[expose] def formulaNodeSize {F ι : Type*} (Φ : AlgFormula F ι) : ℕ :=
  Φ.size + Φ.gateCount

theorem size_le_formulaNodeSize {F ι : Type*} (Φ : AlgFormula F ι) :
    Φ.size ≤ formulaNodeSize Φ :=
  Nat.le_add_right _ _

theorem one_le_formulaNodeSize {F ι : Type*} (Φ : AlgFormula F ι) :
    1 ≤ formulaNodeSize Φ := by
  unfold formulaNodeSize
  cases Φ with
  | constOne => simp
  | var _ => simp
  | sum cs => simp; omega
  | prod cs => simp; omega

end FormulaNodeSize

section NisanWigderson

/-- The univariate polynomial over `K` with coefficient vector `c : Fin m → K`. -/
noncomputable def polyOfCoeffs {K : Type*} [Semiring K] {m : ℕ} (c : Fin m → K) : Polynomial K :=
  ∑ r : Fin m, Polynomial.C (c r) * Polynomial.X ^ r.1

theorem eval_polyOfCoeffs {K : Type*} [CommSemiring K] {m : ℕ} (c : Fin m → K) (x : K) :
    (polyOfCoeffs c).eval x = ∑ r : Fin m, c r * x ^ r.1 := by
  unfold polyOfCoeffs
  change Polynomial.evalRingHom x (∑ r : Fin m, Polynomial.C (c r) * Polynomial.X ^ r.1) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp

theorem coeff_polyOfCoeffs {K : Type*} [Semiring K] {m : ℕ} (c : Fin m → K) (r : ℕ) :
    (polyOfCoeffs c).coeff r = if h : r < m then c ⟨r, h⟩ else 0 := by
  unfold polyOfCoeffs
  change Polynomial.lcoeff K r (∑ i : Fin m, Polynomial.C (c i) * Polynomial.X ^ i.1) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases h : r < m
  · simp only [h, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨r, h⟩]
    · simp
    · intro b _ hb
      have hne : r ≠ b.1 := fun heq => hb (Fin.ext heq.symm)
      simp [hne]
    · intro ha; exact absurd (Finset.mem_univ _) ha
  · simp only [h, ↓reduceDIte]
    refine Finset.sum_eq_zero fun b _ => ?_
    have hne : r ≠ b.1 := fun heq => h (heq ▸ b.2)
    simp [hne]

theorem polyOfCoeffs_injective {K : Type*} [Semiring K] {m : ℕ} :
    Function.Injective (polyOfCoeffs (K := K) (m := m)) := by
  intro c₁ c₂ h
  funext r
  have hc := congrArg (fun p : Polynomial K => p.coeff r.1) h
  simpa [coeff_polyOfCoeffs, r.2] using hc

theorem degree_polyOfCoeffs_lt {K : Type*} [Semiring K] {m : ℕ}
    (c : Fin m → K) : (polyOfCoeffs c).degree < (m : WithBot ℕ) := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro r hr
  rw [coeff_polyOfCoeffs]
  simp [not_lt.mpr hr]

/-- Definition 4 (Nisan–Wigderson Polynomials): for a finite field `K` of cardinality `n` with
bijection `e : Fin n ≃ K` and integer `d ≤ n`, `NW_{n, d}(X)` is the sum over all univariate
polynomials `f ∈ K[z]` with `deg(f) < d / 2` (equivalently `deg(f) < (d + 1) / 2`, i.e.,
coefficient tuples of length `(d + 1) / 2`) of `∏ j : Fin d, x_{f(j), j}` over any commutative
semiring `F`. -/
@[expose] noncomputable def nwPoly {F K : Type*} [CommSemiring F] [Field K] {n d : ℕ}
    (e : Fin n ≃ K) (hd : d ≤ n) : MvPolynomial (Fin n × Fin d) F :=
  ∑ c : Fin ((d + 1) / 2) → Fin n,
    ∏ j : Fin d,
      MvPolynomial.X (e.symm ((polyOfCoeffs (e ∘ c)).eval (e ⟨j.1, lt_of_lt_of_le j.2 hd⟩)), j)

theorem nwPoly_eq_sum_field {F K : Type*} [CommSemiring F] [Field K] [Fintype K] {n d : ℕ}
    (e : Fin n ≃ K) (hd : d ≤ n) :
    nwPoly (F := F) e hd =
      ∑ c : Fin ((d + 1) / 2) → K,
        ∏ j : Fin d,
          MvPolynomial.X (e.symm ((polyOfCoeffs c).eval (e ⟨j.1, lt_of_lt_of_le j.2 hd⟩)), j) := by
  unfold nwPoly
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) e) _ _ fun c => ?_
  rfl

theorem isSetMultilinear_nwPoly {F K : Type*} [CommSemiring F] [Field K] {n d : ℕ}
    (e : Fin n ≃ K) (hd : d ≤ n) :
    IsSetMultilinear Finset.univ (nwPoly (F := F) e hd) := by
  unfold nwPoly
  refine isSetMultilinear_sum _ _ fun c _ => ?_
  have hprod :
      (∏ j : Fin d,
        MvPolynomial.X (R := F)
          (e.symm ((polyOfCoeffs (e ∘ c)).eval (e ⟨j.1, lt_of_lt_of_le j.2 hd⟩)), j)) =
      MvPolynomial.monomial
        (smMonomial Finset.univ fun j : (Finset.univ : Finset (Fin d)) =>
          e.symm ((polyOfCoeffs (e ∘ c)).eval (e ⟨j.1.1, lt_of_lt_of_le j.1.2 hd⟩))) 1 := by
    rw [← prod_X_eq_monomial_smMonomial]
    exact (Finset.prod_coe_sort Finset.univ
      (fun j : Fin d =>
        MvPolynomial.X (R := F)
          (e.symm ((polyOfCoeffs (e ∘ c)).eval (e ⟨j.1, lt_of_lt_of_le j.2 hd⟩)), j))).symm
  rw [hprod]
  exact isSetMultilinear_monomial_smMonomial _ _ _

/-- Canonical bijection between `Fin (2 ^ k)` and the finite field `GaloisField 2 k` for `k ≥ 1`. -/
noncomputable def galoisEquiv (k : ℕ) (hk : 1 ≤ k) : Fin (2 ^ k) ≃ GaloisField 2 k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (Finite.equivFinOfCardEq (GaloisField.card 2 k (by omega))).symm

/-- The canonical Nisan–Wigderson polynomial `NW_{2^k, d}` over `F` using `GaloisField 2 k`. -/
@[expose] noncomputable def nwPolyTwoPow (F : Type*) [CommSemiring F] (k d : ℕ) (hk : 1 ≤ k)
    (hd : d ≤ 2 ^ k) : MvPolynomial (Fin (2 ^ k) × Fin d) F :=
  nwPoly (F := F) (galoisEquiv k hk) hd

theorem isSetMultilinear_nwPolyTwoPow (F : Type*) [CommSemiring F] (k d : ℕ) (hk : 1 ≤ k)
    (hd : d ≤ 2 ^ k) :
    IsSetMultilinear Finset.univ (nwPolyTwoPow F k d hk hd) :=
  isSetMultilinear_nwPoly (galoisEquiv k hk) hd

end NisanWigderson

section RelativeRankMeasure

/-- Definition 5 word specification over a subset `S ⊆ Fin d`: a tuple `val : S → ℝ` of non-zero
reals together with variable subsets `sub i ⊆ Fin n` of size `2 ^ |val i|`. -/
@[ext]
structure WordSpec (n : ℕ) {d : ℕ} (S : Finset (Fin d)) where
  /-- Real weight assigned to each variable set `X_i` (`i ∈ S`). -/
  val : S → ℝ
  /-- Every entry of the word is non-zero. -/
  ne_zero : ∀ i : S, val i ≠ 0
  /-- Chosen subset `X_i(w) ⊆ X_i` of size `2 ^ |w_i|`. -/
  sub : S → Finset (Fin n)
  /-- Cardinality constraint `|X_i(w)| = 2 ^ |w_i|`. -/
  card_eq : ∀ i : S, ((sub i).card : ℝ) = (2 : ℝ) ^ |val i|

/-- Positive index set `P_w = { i ∈ S | w_i > 0 }` (Definition 5). -/
noncomputable def posIdx {n d : ℕ} {S : Finset (Fin d)} (w : WordSpec n S) : Finset S := by
  classical exact Finset.univ.filter (fun i : S => 0 < w.val i)

/-- Negative index set `N_w = { i ∈ S | w_i < 0 }` (Definition 5). -/
noncomputable def negIdx {n d : ℕ} {S : Finset (Fin d)} (w : WordSpec n S) : Finset S := by
  classical exact Finset.univ.filter (fun i : S => w.val i < 0)

theorem mem_posIdx_iff {n d : ℕ} {S : Finset (Fin d)} (w : WordSpec n S) (i : S) :
    i ∈ posIdx w ↔ 0 < w.val i := by
  classical simp [posIdx]

theorem mem_negIdx_iff {n d : ℕ} {S : Finset (Fin d)} (w : WordSpec n S) (i : S) :
    i ∈ negIdx w ↔ w.val i < 0 := by
  classical simp [negIdx]

theorem disjoint_posIdx_negIdx {n d : ℕ} {S : Finset (Fin d)} (w : WordSpec n S) :
    Disjoint (posIdx w) (negIdx w) := by
  rw [Finset.disjoint_left]
  intro i h1 h2
  rw [mem_posIdx_iff] at h1
  rw [mem_negIdx_iff] at h2
  linarith

theorem posIdx_union_negIdx {n d : ℕ} {S : Finset (Fin d)} (w : WordSpec n S) :
    posIdx w ∪ negIdx w = Finset.univ := by
  ext i
  simp only [Finset.mem_union, mem_posIdx_iff, mem_negIdx_iff, Finset.mem_univ, iff_true]
  rcases lt_or_gt_of_ne (w.ne_zero i) with h | h
  · exact Or.inr h
  · exact Or.inl h

/-- Sum of entries `w_S = ∑_{i ∈ S} w_i` (Definition 6). -/
@[expose] def wordSum {n d : ℕ} {S : Finset (Fin d)} (w : WordSpec n S) : ℝ :=
  ∑ i : S, w.val i

/-- Sum of absolute entries `∑_{i ∈ S} |w_i|` (Definition 5). -/
@[expose] def wordAbsSum {n d : ℕ} {S : Finset (Fin d)} (w : WordSpec n S) : ℝ :=
  ∑ i : S, |w.val i|

/-- Restriction `w|_T` of a word specification to a subset `T ⊆ S` (Definition 6). -/
@[expose] def restrictWord {n d : ℕ} {S T : Finset (Fin d)} (w : WordSpec n S) (hT : T ⊆ S) :
    WordSpec n T where
  val i := w.val ⟨i.1, hT i.2⟩
  ne_zero i := w.ne_zero ⟨i.1, hT i.2⟩
  sub i := w.sub ⟨i.1, hT i.2⟩
  card_eq i := w.card_eq ⟨i.1, hT i.2⟩

/-- Row index type `M_w^P`: set-multilinear monomials over the positive variable sets. -/
abbrev PosMon {n d : ℕ} {S : Finset (Fin d)} (w : WordSpec n S) : Type :=
  (i : posIdx w) → { x : Fin n // x ∈ w.sub i.1 }

/-- Column index type `M_w^N`: set-multilinear monomials over the negative variable sets. -/
abbrev NegMon {n d : ℕ} {S : Finset (Fin d)} (w : WordSpec n S) : Type :=
  (i : negIdx w) → { x : Fin n // x ∈ w.sub i.1 }

/-- Product monomial `m₁ · m₂` associated to a row `m₁ ∈ M_w^P` and column `m₂ ∈ M_w^N`. -/
@[expose] noncomputable def combineMon {n d : ℕ} {S : Finset (Fin d)} (w : WordSpec n S)
    (m₁ : PosMon w) (m₂ : NegMon w) : (Fin n × Fin d) →₀ ℕ := by
  classical
  exact smMonomial S fun i : S =>
    if h : 0 < w.val i then
      (m₁ ⟨i, (mem_posIdx_iff w i).mpr h⟩).1
    else
      (m₂ ⟨i, (mem_negIdx_iff w i).mpr (lt_of_le_of_ne (not_lt.mp h) (w.ne_zero i))⟩).1

/-- Partial derivative matrix `M_w(f)` (Definition 5): entry `(m₁, m₂)` is the coefficient of
`m₁ · m₂` in `f`. -/
@[expose] noncomputable def partialDerivMatrix {F : Type*} [CommSemiring F] {n d : ℕ}
    {S : Finset (Fin d)} (w : WordSpec n S) (f : MvPolynomial (Fin n × Fin d) F) :
    Matrix (PosMon w) (NegMon w) F :=
  Matrix.of fun m₁ m₂ => f.coeff (combineMon w m₁ m₂)

theorem partialDerivMatrix_apply {F : Type*} [CommSemiring F] {n d : ℕ} {S : Finset (Fin d)}
    (w : WordSpec n S) (f : MvPolynomial (Fin n × Fin d) F) (m₁ : PosMon w) (m₂ : NegMon w) :
    partialDerivMatrix w f m₁ m₂ = f.coeff (combineMon w m₁ m₂) :=
  rfl

/-- Relative rank measure `relrk_w(f) = rank(M_w(f)) / 2^{(1/2) ∑ |w_i|}` (Definition 5). -/
@[expose] noncomputable def relrk {F : Type*} [Field F] {n d : ℕ} {S : Finset (Fin d)}
    (w : WordSpec n S) (f : MvPolynomial (Fin n × Fin d) F) : ℝ :=
  ((partialDerivMatrix w f).rank : ℝ) / (2 : ℝ) ^ (wordAbsSum w / 2)

theorem card_posMon {n d : ℕ} {S : Finset (Fin d)} (w : WordSpec n S) :
    (Fintype.card (PosMon w) : ℝ) = (2 : ℝ) ^ (∑ i ∈ posIdx w, |w.val i|) := by
  classical
  have h1 : Fintype.card (PosMon w) = ∏ i : posIdx w, (w.sub i.1).card := by
    simp [PosMon, Fintype.card_pi, Fintype.card_coe]
  rw [h1, Nat.cast_prod]
  have h2 : (∏ i : posIdx w, ((w.sub i.1).card : ℝ)) =
      ∏ i : posIdx w, (2 : ℝ) ^ |w.val i.1| :=
    Finset.prod_congr rfl fun i _ => w.card_eq i.1
  rw [h2, Finset.prod_coe_sort (posIdx w) (fun i => (2 : ℝ) ^ |w.val i|)]
  rw [← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem card_negMon {n d : ℕ} {S : Finset (Fin d)} (w : WordSpec n S) :
    (Fintype.card (NegMon w) : ℝ) = (2 : ℝ) ^ (∑ i ∈ negIdx w, |w.val i|) := by
  classical
  have h1 : Fintype.card (NegMon w) = ∏ i : negIdx w, (w.sub i.1).card := by
    simp [NegMon, Fintype.card_pi, Fintype.card_coe]
  rw [h1, Nat.cast_prod]
  have h2 : (∏ i : negIdx w, ((w.sub i.1).card : ℝ)) =
      ∏ i : negIdx w, (2 : ℝ) ^ |w.val i.1| :=
    Finset.prod_congr rfl fun i _ => w.card_eq i.1
  rw [h2, Finset.prod_coe_sort (negIdx w) (fun i => (2 : ℝ) ^ |w.val i|)]
  rw [← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem sqrt_card_posMon_mul_negMon {n d : ℕ} {S : Finset (Fin d)} (w : WordSpec n S) :
    Real.sqrt ((Fintype.card (PosMon w) : ℝ) * (Fintype.card (NegMon w) : ℝ)) =
      (2 : ℝ) ^ (wordAbsSum w / 2) := by
  rw [card_posMon, card_negMon, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  have hsum :
      (∑ i ∈ posIdx w, |w.val i|) + (∑ i ∈ negIdx w, |w.val i|) = wordAbsSum w := by
    rw [← Finset.sum_union (disjoint_posIdx_negIdx w), posIdx_union_negIdx]
    rfl
  rw [hsum, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  ring_nf

/-- Symmetric word `w ∈ {k, -k}^S` encoded by a Boolean sign vector `σ : S → Bool`, with full
variable sets `X_i(w) = X_i` of size `n = 2 ^ k`. -/
@[expose] def symWord (k : ℕ) (hk : 1 ≤ k) {d : ℕ} (S : Finset (Fin d)) (σ : S → Bool) :
    WordSpec (2 ^ k) S where
  val i := if σ i then (k : ℝ) else -(k : ℝ)
  ne_zero i := by
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    split_ifs <;> simp [hk0]
  sub _ := Finset.univ
  card_eq i := by
    simp only [Finset.card_univ, Fintype.card_fin]
    split_ifs
    · rw [abs_of_nonneg (Nat.cast_nonneg k), Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
    · rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg k), Real.rpow_natCast, Nat.cast_pow,
        Nat.cast_ofNat]

theorem symWord_wordAbsSum (k : ℕ) (hk : 1 ≤ k) {d : ℕ} (S : Finset (Fin d)) (σ : S → Bool) :
    wordAbsSum (symWord k hk S σ) = (S.card : ℝ) * (k : ℝ) := by
  unfold wordAbsSum symWord
  simp only
  have h1 : ∀ i : S, |if σ i then (k : ℝ) else -(k : ℝ)| = (k : ℝ) := by
    intro i
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    split_ifs
    · exact abs_of_nonneg hk0
    · rw [abs_neg, abs_of_nonneg hk0]
  simp [h1]

/-- Integer sign `±1` associated with a Boolean bit. -/
@[expose] def signVal (b : Bool) : ℤ :=
  if b then 1 else -1

@[simp] theorem signVal_true : signVal true = 1 := rfl

@[simp] theorem signVal_false : signVal false = -1 := rfl

/-- Sum `∑_{j ∈ T} w_j` for a `{-1, 1}`-valued word `σ : Fin d → Bool`. -/
@[expose] def signSum {d : ℕ} (σ : Fin d → Bool) (T : Finset (Fin d)) : ℤ :=
  ∑ j ∈ T, signVal (σ j)

@[simp] theorem signSum_empty {d : ℕ} (σ : Fin d → Bool) : signSum σ ∅ = 0 := by
  simp [signSum]

theorem signSum_union {d : ℕ} (σ : Fin d → Bool) {S T : Finset (Fin d)} (h : Disjoint S T) :
    signSum σ (S ∪ T) = signSum σ S + signSum σ T := by
  simp [signSum, Finset.sum_union h]

theorem symWord_wordSum_eq_mul_signSum (k : ℕ) (hk : 1 ≤ k) {d : ℕ} (S : Finset (Fin d))
    (σ : Fin d → Bool) :
    wordSum (symWord k hk S fun j => σ j.1) = (k : ℝ) * (signSum σ S : ℝ) := by
  unfold wordSum symWord signSum signVal
  simp only [Int.cast_sum]
  rw [Finset.mul_sum, ← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : σ j.1 = true
  · simp [h]
  · simp [h]

end RelativeRankMeasure

section UniformProbability

/-- Uniform probability of an event `P` over a finite sample space `α`. -/
noncomputable def unifProb {α : Type*} [Fintype α] (P : α → Prop) : ℝ :=
  ((@Finset.filter α P (Classical.decPred P) Finset.univ).card : ℝ) / (Fintype.card α : ℝ)

theorem unifProb_eq_card_div {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    unifProb P = ((Finset.univ.filter P).card : ℝ) / (Fintype.card α : ℝ) := by
  unfold unifProb
  congr 2
  exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

theorem unifProb_nonneg {α : Type*} [Fintype α] (P : α → Prop) :
    0 ≤ unifProb P := by
  unfold unifProb
  positivity

theorem unifProb_le_one {α : Type*} [Fintype α] (P : α → Prop) :
    unifProb P ≤ 1 := by
  classical
  rw [unifProb_eq_card_div]
  by_cases h0 : Fintype.card α = 0
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))]
    exact_mod_cast Finset.card_le_univ (Finset.univ.filter P)

theorem unifProb_mono {α : Type*} [Fintype α] {P Q : α → Prop} (h : ∀ x, P x → Q x) :
    unifProb P ≤ unifProb Q := by
  classical
  rw [unifProb_eq_card_div, unifProb_eq_card_div]
  gcongr with x
  exact h x

theorem unifProb_compl {α : Type*} [Fintype α] [Nonempty α] (P : α → Prop) :
    unifProb (fun x => ¬ P x) = 1 - unifProb P := by
  classical
  rw [unifProb_eq_card_div (fun x => ¬ P x), unifProb_eq_card_div P]
  have hpos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hdisj : Disjoint (Finset.univ.filter P) (Finset.univ.filter fun x => ¬ P x) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h2 h1
  have hunion : (Finset.univ.filter P) ∪ (Finset.univ.filter fun x => ¬ P x) = Finset.univ := by
    ext x
    simp [em]
  have hsum : (Finset.univ.filter P).card + (Finset.univ.filter fun x => ¬ P x).card =
      Fintype.card α := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hsumR : ((Finset.univ.filter P).card : ℝ) +
      ((Finset.univ.filter fun x => ¬ P x).card : ℝ) = (Fintype.card α : ℝ) := by
    exact_mod_cast hsum
  have hne : (Fintype.card α : ℝ) ≠ 0 := ne_of_gt hpos
  have h1 : (1 : ℝ) - ((Finset.univ.filter P).card : ℝ) / (Fintype.card α : ℝ) =
      ((Fintype.card α : ℝ) - ((Finset.univ.filter P).card : ℝ)) / (Fintype.card α : ℝ) := by
    field_simp [hne]
  rw [h1]
  congr 1
  linarith

theorem unifProb_union_le {α : Type*} [Fintype α] (P Q : α → Prop) :
    unifProb (fun x => P x ∨ Q x) ≤ unifProb P + unifProb Q := by
  classical
  rw [unifProb_eq_card_div (fun x => P x ∨ Q x), unifProb_eq_card_div P, unifProb_eq_card_div Q,
    ← add_div]
  have hsub : (Finset.univ.filter fun x => P x ∨ Q x) ⊆
      Finset.univ.filter P ∪ Finset.univ.filter Q := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
    exact hx
  have hcard : (Finset.univ.filter fun x => P x ∨ Q x).card ≤
      (Finset.univ.filter P).card + (Finset.univ.filter Q).card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hcardR : (((Finset.univ.filter fun x => P x ∨ Q x).card : ℕ) : ℝ) ≤
      ((Finset.univ.filter P).card : ℝ) + ((Finset.univ.filter Q).card : ℝ) := by
    exact_mod_cast hcard
  exact div_le_div_of_nonneg_right hcardR (Nat.cast_nonneg _)

theorem unifProb_exists_le {α ι : Type*} [Fintype α] (I : Finset ι) (P : ι → α → Prop) :
    unifProb (fun x => ∃ i ∈ I, P i x) ≤ ∑ i ∈ I, unifProb (P i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, unifProb_eq_card_div]
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    calc
      unifProb (fun x => ∃ i ∈ insert a s, P i x)
          ≤ unifProb (fun x => P a x ∨ ∃ i ∈ s, P i x) := by
              refine unifProb_mono fun x hx => ?_
              rcases hx with ⟨i, hi, hpi⟩
              rcases Finset.mem_insert.mp hi with rfl | his
              · exact Or.inl hpi
              · exact Or.inr ⟨i, his, hpi⟩
      _ ≤ unifProb (P a) + unifProb (fun x => ∃ i ∈ s, P i x) := unifProb_union_le _ _
      _ ≤ unifProb (P a) + ∑ i ∈ s, unifProb (P i) := by linarith

end UniformProbability

end Papers.lipics_ccc_2022_38
