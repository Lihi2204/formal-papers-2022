module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Hu, Dieter van Melkebeek, Andrew
   Morgan, "Polynomial Identity Testing via Evaluation of Rational Functions", arXiv:2211.01062,
   https://arxiv.org/abs/2211.01062, DOI: https://doi.org/10.4086/toc.2024.v020a001. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel

import CslibFrontier.Foundations.Data.MvPolynomial.SplitRank
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Data.Finset.Pi
import Mathlib.Data.NNRat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for RFE and SV Hitting Set Generators

This module defines the core mathematical objects of Hu, van Melkebeek, and Morgan's study of
Polynomial Identity Testing via Rational Function Evaluation (`arXiv:2211.01062`):

- Descending Vandermonde matrices (`descVandermonde`) matching the column convention of the paper.
- Multilinear polynomials (`IsMultilinear`) and cored polynomials (`IsCored`, Definition 5 /
  `def.sunform`).
- The Rational Function Evaluation generator (`rfeEval`, `IsValidRFESeed`, `rfeVanishingIdeal`,
  `RFEHits`, `rfeSymbolicIdeal`, `RFESymbolicHits`, Definition 1 / `def.rfegen`), together with
  the rational-function Schwartz–Zippel lemma (`rational_schwartz_zippel`, Lemma 39 / `lem.schwz`)
  and the equivalence between pointwise and symbolic vanishing ideals over infinite fields.
- The Shpilka–Volkovich generator (`svEval`, `svVanishingIdeal`, `SVHits`, `svSymbolicIdeal`,
  `SVSymbolicHits`, Definition 40 / `def.sv`).
- Elementary Vandermonde Circulations (`evcMatrix`, `evc`, equation `eq.def.gen`).
- Degree patterns, pattern coefficients, extremal degree patterns (`DegreePattern`,
  `matchesPattern`, `degreePatterns`, `patternCoeff`, `IsExtremal`, `dfn.degree-pattern` and
  `dfn.extremal`), partial-derivative/zero-substitution operators (`zeroSub`, `partialZero`),
  the Zoom Lemma test point (`rfeTestPoint`), and coefficient helpers (`mvCoeff_add`,
  `mvCoeff_zero`).
-/

public section

open scoped Polynomial BigOperators

namespace Papers.arxiv_2211_01062

open Finset MvPolynomial

/-! ### Descending Vandermonde matrices -/

section DescVandermonde

variable {R : Type*} [CommRing R]

/-- The descending-power Vandermonde matrix with `(i, j)` entry `v i ^ (m - 1 - j)`. -/
@[expose]
def descVandermonde {m : ℕ} (v : Fin m → R) : Matrix (Fin m) (Fin m) R :=
  Matrix.projVandermonde 1 v

/-- Entry formula for the descending Vandermonde matrix. -/
@[simp]
theorem descVandermonde_apply {m : ℕ} (v : Fin m → R) (i j : Fin m) :
    descVandermonde v i j = v i ^ j.rev.1 := by
  simp [descVandermonde, Matrix.projVandermonde_apply]

/-- Composing the evaluation vector with a permutation corresponds to permuting the rows of the
descending Vandermonde matrix. -/
theorem descVandermonde_comp {m : ℕ} (v : Fin m → R) (σ : Fin m → Fin m) :
    descVandermonde (v ∘ σ) = (descVandermonde v).submatrix σ id := by
  ext r c
  simp [descVandermonde_apply]

/-- Determinant formula for the descending Vandermonde matrix:
`∏ i < j, (v i - v j)`. -/
theorem det_descVandermonde {m : ℕ} (v : Fin m → R) :
    (descVandermonde v).det = ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (v i - v j) := by
  simp [descVandermonde, Matrix.det_projVandermonde]

/-- Over an integral domain, the descending Vandermonde determinant is nonzero iff `v` is
injective. -/
theorem det_descVandermonde_ne_zero_iff [IsDomain R] {m : ℕ} {v : Fin m → R} :
    (descVandermonde v).det ≠ 0 ↔ Function.Injective v := by
  rw [det_descVandermonde, Finset.prod_ne_zero_iff]
  constructor
  · intro h i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h0 := (Finset.prod_ne_zero_iff.mp (h i (Finset.mem_univ i))) j (Finset.mem_Ioi.mpr hlt)
      exact h0 (sub_eq_zero.mpr hij)
    · have h0 := (Finset.prod_ne_zero_iff.mp (h j (Finset.mem_univ j))) i (Finset.mem_Ioi.mpr hgt)
      exact h0 (sub_eq_zero.mpr hij.symm)
  · intro hinj i _
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    exact sub_ne_zero.mpr (fun heq => ne_of_lt (Finset.mem_Ioi.mp hj) (hinj heq))

end DescVandermonde

/-! ### Multilinear polynomials and cored polynomials -/

section MultilinearAndCored

variable {σ R : Type*} [CommSemiring R]

/-- A multivariate polynomial is *multilinear* if every variable appears with individual degree
at most `1`. -/
@[expose]
def IsMultilinear (p : MvPolynomial σ R) : Prop :=
  ∀ i : σ, p.degreeOf i ≤ 1

/-- Characterization of multilinearity in terms of the monomial support of `p`. -/
theorem isMultilinear_iff_support {p : MvPolynomial σ R} :
    IsMultilinear p ↔ ∀ m ∈ p.support, ∀ i : σ, m i ≤ 1 := by
  classical
  constructor
  · intro hp m hm i
    exact (MvPolynomial.degreeOf_eq_sup i p ▸ Finset.le_sup (f := fun s : σ →₀ ℕ => s i) hm).trans
      (hp i)
  · intro h i
    rw [MvPolynomial.degreeOf_eq_sup]
    exact Finset.sup_le fun m hm => h m hm i

/-- The zero polynomial is multilinear. -/
@[simp]
theorem isMultilinear_zero : IsMultilinear (0 : MvPolynomial σ R) := by
  intro i
  simp

/-- Every constant polynomial is multilinear. -/
@[simp]
theorem isMultilinear_C (r : R) : IsMultilinear (C r : MvPolynomial σ R) := by
  intro i
  simp

/-- Every single variable is multilinear. -/
@[simp]
theorem isMultilinear_X [Nontrivial R] (i : σ) : IsMultilinear (X i : MvPolynomial σ R) := by
  classical
  intro j
  rw [MvPolynomial.degreeOf_X]
  split_ifs <;> omega

/-- The sum of two multilinear polynomials is multilinear. -/
theorem IsMultilinear.add {p q : MvPolynomial σ R} (hp : IsMultilinear p) (hq : IsMultilinear q) :
    IsMultilinear (p + q) :=
  fun i => (MvPolynomial.degreeOf_add_le i p q).trans (max_le (hp i) (hq i))

/-- Scalar multiples of multilinear polynomials are multilinear. -/
theorem IsMultilinear.smul {p : MvPolynomial σ R} (r : R) (hp : IsMultilinear p) :
    IsMultilinear (r • p) := by
  rw [isMultilinear_iff_support] at hp ⊢
  intro m hm i
  exact hp m (MvPolynomial.support_smul hm) i

/-- Constant multiples of multilinear polynomials are multilinear. -/
theorem IsMultilinear.C_mul {p : MvPolynomial σ R} (r : R) (hp : IsMultilinear p) :
    IsMultilinear (C r * p) := by
  rw [← smul_eq_C_mul]
  exact hp.smul r

/-- Every homogeneous component of a multilinear polynomial is multilinear. -/
theorem IsMultilinear.homogeneousComponent {p : MvPolynomial σ R} (hp : IsMultilinear p) (d : ℕ) :
    IsMultilinear (MvPolynomial.homogeneousComponent d p) := by
  rw [isMultilinear_iff_support] at hp ⊢
  intro m hm i
  rw [MvPolynomial.support_homogeneousComponent, Finset.mem_filter] at hm
  exact hp m hm.1 i

/-- A finite sum of multilinear polynomials is multilinear. -/
theorem isMultilinear_sum {ι : Type*} (s : Finset ι) {f : ι → MvPolynomial σ R}
    (hf : ∀ x ∈ s, IsMultilinear (f x)) : IsMultilinear (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

/-- Product of two multilinear polynomials with disjoint variable sets is multilinear. -/
theorem IsMultilinear.mul_of_disjoint {p q : MvPolynomial σ R} (hp : IsMultilinear p)
    (hq : IsMultilinear q) (hdisj : ∀ m ∈ p.support, ∀ m' ∈ q.support, ∀ i, m i = 0 ∨ m' i = 0) :
    IsMultilinear (p * q) := by
  classical
  rw [isMultilinear_iff_support] at hp hq ⊢
  intro m hm i
  have hmem := MvPolynomial.support_mul p q hm
  rw [Finset.mem_add] at hmem
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := hmem
  rcases hdisj m₁ hm₁ m₂ hm₂ i with h1 | h2
  · rw [Finsupp.add_apply, h1, zero_add]
    exact hq m₂ hm₂ i
  · rw [Finsupp.add_apply, h2, add_zero]
    exact hp m₁ hm₁ i

/-- A polynomial `p` is `(c, t)`-cored with core `C` (`def.sunform`) if `|C| ≤ c` and every
monomial of `p` depends on at most `t` variables outside `C`. -/
@[expose]
def IsCoredWith [DecidableEq σ] (C : Finset σ) (c t : ℕ) (p : MvPolynomial σ R) : Prop :=
  C.card ≤ c ∧ ∀ m ∈ p.support, (m.support \ C).card ≤ t

/-- A polynomial `p` is `(c, t)`-cored (`def.sunform`) if there exists a core `C` of size at most
`c` such that every monomial of `p` depends on at most `t` variables outside `C`. -/
@[expose]
def IsCored [DecidableEq σ] (c t : ℕ) (p : MvPolynomial σ R) : Prop :=
  ∃ C : Finset σ, IsCoredWith C c t p

end MultilinearAndCored

section MultilinearRing

variable {σ R : Type*} [CommRing R]

/-- Negation preserves multilinearity. -/
theorem IsMultilinear.neg {p : MvPolynomial σ R} (hp : IsMultilinear p) :
    IsMultilinear (-p) := by
  simpa using hp.smul (-1 : R)

/-- Difference of multilinear polynomials is multilinear. -/
theorem IsMultilinear.sub {p q : MvPolynomial σ R} (hp : IsMultilinear p) (hq : IsMultilinear q) :
    IsMultilinear (p - q) := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg

end MultilinearRing

/-! ### Rational-function Schwartz–Zippel lemma (`lem.schwz`) -/

section RationalSchwartzZippel

variable {F : Type*} [Field F] [DecidableEq F]

/-- **Rational-function Schwartz–Zippel lemma** (`a.rfe-as-hsg.tex`, `lem.schwz`):
for nonzero multivariate polynomials `g, h ∈ F[τ_1, …, τ_l]` of total degree at most `d` and a
finite subset `S ⊆ F`, the fraction of points in `S ^ l` where `g/h` vanishes or is undefined
(`g(τ) = 0 ∨ h(τ) = 0`) is at most `2 d / |S|`. -/
theorem rational_schwartz_zippel {l d : ℕ} {g h : MvPolynomial (Fin l) F}
    (hg : g ≠ 0) (hh : h ≠ 0) (hgd : g.totalDegree ≤ d) (hhd : h.totalDegree ≤ d)
    (S : Finset F) :
    (#{f ∈ Fintype.piFinset (fun _ : Fin l => S) | eval f g = 0 ∨ eval f h = 0} : ℚ≥0) /
        (#S ^ l : ℚ≥0) ≤
      (2 * d : ℚ≥0) / (#S : ℚ≥0) := by
  have hgh : g * h ≠ 0 := mul_ne_zero hg hh
  have hdeg : (g * h).totalDegree ≤ 2 * d := by
    calc (g * h).totalDegree ≤ g.totalDegree + h.totalDegree := totalDegree_mul g h
      _ ≤ d + d := Nat.add_le_add hgd hhd
      _ = 2 * d := (two_mul d).symm
  have hfilt :
      {f ∈ Fintype.piFinset (fun _ : Fin l => S) | eval f g = 0 ∨ eval f h = 0} =
      {f ∈ Fintype.piFinset (fun _ : Fin l => S) | eval f (g * h) = 0} := by
    ext f
    simp [map_mul, mul_eq_zero]
  rw [hfilt]
  refine (MvPolynomial.schwartz_zippel_totalDegree hgh S).trans ?_
  gcongr
  exact_mod_cast hdeg

end RationalSchwartzZippel

/-! ### RFE Generator (`def.rfegen`) and symbolic vanishing ideal -/

section RFE

variable {F : Type*} [Field F] {n : ℕ}

/-- A valid seed `(g, h)` for `RFE^k_l` at abscissas `a`: `h ≠ 0`, `deg g ≤ k`, `deg h ≤ l`, and
`h(a_i) ≠ 0` for all `i` (`def.rfegen`). -/
@[expose]
def IsValidRFESeed (a : Fin n → F) (k l : ℕ) (g h : F[X]) : Prop :=
  h ≠ 0 ∧ g.natDegree ≤ k ∧ h.natDegree ≤ l ∧ ∀ i : Fin n, h.eval (a i) ≠ 0

/-- The substitution `x_i ↦ g(a_i) / h(a_i)` produced by the RFE generator (`def.rfegen`). -/
@[expose]
def rfeEval (a : Fin n → F) (g h : F[X]) : Fin n → F :=
  fun i => g.eval (a i) / h.eval (a i)

/-- The pointwise vanishing ideal of `RFE^k_l` over `F`: polynomials vanishing at every valid
seed `(g, h)` over `F` (`def.rfegen`). -/
@[expose]
def rfeVanishingIdeal (a : Fin n → F) (k l : ℕ) : Ideal (MvPolynomial (Fin n) F) where
  carrier := {p | ∀ g h : F[X], IsValidRFESeed a k l g h → eval (rfeEval a g h) p = 0}
  add_mem' {p q} hp hq g h hseed := by simp [hp g h hseed, hq g h hseed]
  zero_mem' g h _ := by simp
  smul_mem' c {p} hp g h hseed := by simp [hp g h hseed]

/-- Membership characterization for `rfeVanishingIdeal`. -/
theorem mem_rfeVanishingIdeal_iff {a : Fin n → F} {k l : ℕ} {p : MvPolynomial (Fin n) F} :
    p ∈ rfeVanishingIdeal a k l ↔
      ∀ g h : F[X], IsValidRFESeed a k l g h → eval (rfeEval a g h) p = 0 :=
  Iff.rfl

/-- `RFE^k_l` hits `p` (pointwise over `F`) if `p` is outside its vanishing ideal. -/
@[expose]
def RFEHits (a : Fin n → F) (k l : ℕ) (p : MvPolynomial (Fin n) F) : Prop :=
  p ∉ rfeVanishingIdeal a k l

/-- Characterization of `RFEHits`: there exists a valid seed where `p` evaluates to nonzero. -/
theorem rfeHits_iff {a : Fin n → F} {k l : ℕ} {p : MvPolynomial (Fin n) F} :
    RFEHits a k l p ↔ ∃ g h : F[X], IsValidRFESeed a k l g h ∧ eval (rfeEval a g h) p ≠ 0 := by
  simp [RFEHits, mem_rfeVanishingIdeal_iff]

/-- Parameter index type for the coefficient parametrization of `RFE^k_l`:
`Sum.inl r` indexes `g_r` (`0 ≤ r ≤ k`) and `Sum.inr s` indexes `h_s` (`0 ≤ s ≤ l`). -/
abbrev RFEParam (k l : ℕ) : Type := Fin (k + 1) ⊕ Fin (l + 1)

/-- Generic numerator evaluation `∑_{r=0}^k g_r a_i^r` in `F[g_0,…,g_k, h_0,…,h_l]`. -/
@[expose]
noncomputable def genericNum (a : Fin n → F) (k l : ℕ) (i : Fin n) :
    MvPolynomial (RFEParam k l) F :=
  ∑ r : Fin (k + 1), C (a i ^ (r : ℕ)) * X (Sum.inl r)

/-- Sum expansion of `genericNum`. -/
theorem genericNum_eq_sum (a : Fin n → F) (k l : ℕ) (i : Fin n) :
    genericNum a k l i = ∑ r : Fin (k + 1), C (a i ^ (r : ℕ)) * X (Sum.inl r) := rfl

/-- Generic denominator evaluation `∑_{s=0}^l h_s a_i^s` in `F[g_0,…,g_k, h_0,…,h_l]`. -/
@[expose]
noncomputable def genericDen (a : Fin n → F) (k l : ℕ) (i : Fin n) :
    MvPolynomial (RFEParam k l) F :=
  ∑ s : Fin (l + 1), C (a i ^ (s : ℕ)) * X (Sum.inr s)

/-- Sum expansion of `genericDen`. -/
theorem genericDen_eq_sum (a : Fin n → F) (k l : ℕ) (i : Fin n) :
    genericDen a k l i = ∑ s : Fin (l + 1), C (a i ^ (s : ℕ)) * X (Sum.inr s) := rfl

/-- `genericDen a k l i` is nonzero as a polynomial in the seed coefficients. -/
theorem genericDen_ne_zero (a : Fin n → F) (k l : ℕ) (i : Fin n) :
    genericDen a k l i ≠ 0 := by
  intro h0
  have hev := congrArg (eval (fun x : RFEParam k l => match x with
    | Sum.inl _ => (0 : F)
    | Sum.inr s => if s.1 = 0 then 1 else 0)) h0
  simp only [genericDen, map_sum, map_mul, eval_C, eval_X, map_zero] at hev
  rw [Finset.sum_eq_single (0 : Fin (l + 1))] at hev
  · simp at hev
  · intro s _ hs
    have hs0 : s.1 ≠ 0 := fun h => hs (Fin.ext h)
    simp [hs0]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Generic RFE substitution `x_i ↦ genericNum_i / genericDen_i` in the rational function field
`F(g_0,…,g_k, h_0,…,h_l)`. -/
@[expose]
noncomputable def genericRFE (a : Fin n → F) (k l : ℕ) :
    Fin n → FractionRing (MvPolynomial (RFEParam k l) F) :=
  fun i =>
    algebraMap (MvPolynomial (RFEParam k l) F) _ (genericNum a k l i) /
    algebraMap (MvPolynomial (RFEParam k l) F) _ (genericDen a k l i)

/-- Entry formula for `genericRFE`. -/
theorem genericRFE_apply (a : Fin n → F) (k l : ℕ) (i : Fin n) :
    genericRFE a k l i =
      algebraMap (MvPolynomial (RFEParam k l) F) _ (genericNum a k l i) /
      algebraMap (MvPolynomial (RFEParam k l) F) _ (genericDen a k l i) := rfl

/-- The symbolic vanishing ideal of `RFE^k_l`: the kernel of the generic RFE substitution into
`F(g_0,…,g_k, h_0,…,h_l)` (`a.rfe-as-hsg.tex`). -/
@[expose]
noncomputable def rfeSymbolicIdeal (a : Fin n → F) (k l : ℕ) :
    Ideal (MvPolynomial (Fin n) F) :=
  RingHom.ker
    (MvPolynomial.eval₂Hom
      (algebraMap F (FractionRing (MvPolynomial (RFEParam k l) F)))
      (genericRFE a k l))

/-- Membership characterization for `rfeSymbolicIdeal`. -/
theorem mem_rfeSymbolicIdeal_iff {a : Fin n → F} {k l : ℕ} {p : MvPolynomial (Fin n) F} :
    p ∈ rfeSymbolicIdeal a k l ↔
      MvPolynomial.eval₂
        (algebraMap F (FractionRing (MvPolynomial (RFEParam k l) F)))
        (genericRFE a k l) p = 0 :=
  Iff.rfl

/-- `RFE^k_l` symbolically hits `p` if `p` is outside `rfeSymbolicIdeal`. -/
@[expose]
def RFESymbolicHits (a : Fin n → F) (k l : ℕ) (p : MvPolynomial (Fin n) F) : Prop :=
  p ∉ rfeSymbolicIdeal a k l

/-- Characterization of `RFESymbolicHits` as non-membership in `rfeSymbolicIdeal`. -/
theorem rfeSymbolicHits_iff {a : Fin n → F} {k l : ℕ} {p : MvPolynomial (Fin n) F} :
    RFESymbolicHits a k l p ↔ p ∉ rfeSymbolicIdeal a k l :=
  Iff.rfl

/-- The cleared-denominator polynomial obtained by multiplying `p(genericRFE)` by
`∏ i, (genericDen i) ^ p.totalDegree`. -/
@[expose]
noncomputable def clearedRFEPoly (a : Fin n → F) (k l : ℕ) (p : MvPolynomial (Fin n) F) :
    MvPolynomial (RFEParam k l) F :=
  ∑ m ∈ p.support, C (p.coeff m) *
    ∏ i : Fin n, genericNum a k l i ^ (m i) * genericDen a k l i ^ (p.totalDegree - m i)

private theorem coord_le_totalDegree_of_mem_support {p : MvPolynomial (Fin n) F}
    {m : Fin n →₀ ℕ} (hm : m ∈ p.support) (i : Fin n) : m i ≤ p.totalDegree := by
  calc m i ≤ m.sum fun _ k => k := by
        by_cases hi : i ∈ m.support
        · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
        · simp [Finsupp.notMem_support_iff.mp hi]
    _ ≤ p.totalDegree := MvPolynomial.le_totalDegree hm

private theorem prod_cleared_eq_mul_div {K : Type*} [Field K] {m : Fin n →₀ ℕ} {D : ℕ}
    (hle : ∀ i, m i ≤ D) (num den : Fin n → K) (hden : ∀ i, den i ≠ 0) :
    (∏ i : Fin n, num i ^ m i * den i ^ (D - m i)) =
      (∏ i : Fin n, den i ^ D) * ∏ i : Fin n, (num i / den i) ^ m i := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [div_pow, mul_div_assoc', mul_comm (den i ^ D), mul_div_assoc]
  congr 1
  rw [eq_div_iff (pow_ne_zero (m i) (hden i)), ← pow_add, Nat.sub_add_cancel (hle i)]

/-- Clearing denominators relates `eval₂ (genericRFE) p` to `clearedRFEPoly`. -/
theorem algebraMap_clearedRFEPoly (a : Fin n → F) (k l : ℕ) (p : MvPolynomial (Fin n) F) :
    algebraMap (MvPolynomial (RFEParam k l) F) (FractionRing (MvPolynomial (RFEParam k l) F))
        (clearedRFEPoly a k l p) =
      algebraMap (MvPolynomial (RFEParam k l) F) _ (∏ i : Fin n, genericDen a k l i ^ p.totalDegree)
        * MvPolynomial.eval₂
            (algebraMap F (FractionRing (MvPolynomial (RFEParam k l) F)))
            (genericRFE a k l) p := by
  let ι := algebraMap (MvPolynomial (RFEParam k l) F) (FractionRing (MvPolynomial (RFEParam k l) F))
  change ι (clearedRFEPoly a k l p) =
    ι (∏ i : Fin n, genericDen a k l i ^ p.totalDegree) *
      MvPolynomial.eval₂ (algebraMap F _) (genericRFE a k l) p
  rw [MvPolynomial.eval₂_eq', Finset.mul_sum, clearedRFEPoly, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hC : ι (C (p.coeff m)) = algebraMap F _ (p.coeff m) := rfl
  rw [map_mul, hC, map_prod, map_prod, ← mul_assoc,
    mul_comm (∏ i : Fin n, ι (genericDen a k l i ^ p.totalDegree)), mul_assoc]
  congr 1
  simp only [map_mul, map_pow, genericRFE_apply]
  exact prod_cleared_eq_mul_div (coord_le_totalDegree_of_mem_support hm)
    (fun i => ι (genericNum a k l i)) (fun i => ι (genericDen a k l i))
    (fun i => (map_ne_zero_iff ι (IsFractionRing.injective _ _)).mpr (genericDen_ne_zero a k l i))

/-- `p` belongs to `rfeSymbolicIdeal` iff its cleared-denominator polynomial vanishes. -/
theorem mem_rfeSymbolicIdeal_iff_clearedRFEPoly_eq_zero {a : Fin n → F} {k l : ℕ}
    {p : MvPolynomial (Fin n) F} :
    p ∈ rfeSymbolicIdeal a k l ↔ clearedRFEPoly a k l p = 0 := by
  let ι := algebraMap (MvPolynomial (RFEParam k l) F) (FractionRing (MvPolynomial (RFEParam k l) F))
  have hinj := IsFractionRing.injective (MvPolynomial (RFEParam k l) F)
    (FractionRing (MvPolynomial (RFEParam k l) F))
  have hprod_ne : (∏ i : Fin n, genericDen a k l i ^ p.totalDegree) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (genericDen_ne_zero a k l i)
  have hι_prod : ι (∏ i : Fin n, genericDen a k l i ^ p.totalDegree) ≠ 0 :=
    (map_ne_zero_iff ι hinj).mpr hprod_ne
  rw [mem_rfeSymbolicIdeal_iff, ← map_eq_zero_iff ι hinj, algebraMap_clearedRFEPoly, mul_eq_zero]
  exact ⟨Or.inr, fun h => h.resolve_left hι_prod⟩

/-- Total degree bound on `clearedRFEPoly`: at most `n * p.totalDegree`. -/
theorem totalDegree_clearedRFEPoly_le (a : Fin n → F) (k l : ℕ) (p : MvPolynomial (Fin n) F) :
    (clearedRFEPoly a k l p).totalDegree ≤ n * p.totalDegree := by
  have hnum_deg : ∀ i, (genericNum a k l i).totalDegree ≤ 1 := fun i =>
    MvPolynomial.totalDegree_finsetSum_le fun r _ =>
      (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; simp [totalDegree_X])
  have hden_deg : ∀ i, (genericDen a k l i).totalDegree ≤ 1 := fun i =>
    MvPolynomial.totalDegree_finsetSum_le fun s _ =>
      (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; simp [totalDegree_X])
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm => ?_
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  have hterm : ∀ i : Fin n,
      (genericNum a k l i ^ m i * genericDen a k l i ^ (p.totalDegree - m i)).totalDegree ≤
        p.totalDegree := fun i => by
    have hle : m i ≤ p.totalDegree := by
      calc m i ≤ m.sum fun _ k => k := by
            by_cases hi : i ∈ m.support
            · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
            · simp [Finsupp.notMem_support_iff.mp hi]
        _ ≤ p.totalDegree := MvPolynomial.le_totalDegree hm
    calc
      (genericNum a k l i ^ m i * genericDen a k l i ^ (p.totalDegree - m i)).totalDegree
          ≤ (genericNum a k l i ^ m i).totalDegree +
              (genericDen a k l i ^ (p.totalDegree - m i)).totalDegree := totalDegree_mul _ _
      _ ≤ m i * (genericNum a k l i).totalDegree +
              (p.totalDegree - m i) * (genericDen a k l i).totalDegree :=
            Nat.add_le_add (totalDegree_pow _ _) (totalDegree_pow _ _)
      _ ≤ m i * 1 + (p.totalDegree - m i) * 1 :=
            Nat.add_le_add (Nat.mul_le_mul_left _ (hnum_deg i))
              (Nat.mul_le_mul_left _ (hden_deg i))
      _ = p.totalDegree := by omega
  calc
    ∑ i : Fin n,
        (genericNum a k l i ^ m i * genericDen a k l i ^ (p.totalDegree - m i)).totalDegree
      ≤ ∑ _i : Fin n, p.totalDegree := Finset.sum_le_sum fun i _ => hterm i
    _ = n * p.totalDegree := by simp

/-- Evaluating `genericNum` at the coefficients of a polynomial `g` of degree `≤ k` yields
`g.eval (algebraMap F K (a i))`. -/
theorem eval₂_genericNum {K : Type*} [CommRing K] [Algebra F K] (a : Fin n → F) {k l : ℕ}
    (g h : K[X]) (hg : g.natDegree ≤ k) (i : Fin n) :
    MvPolynomial.eval₂ (algebraMap F K)
        (fun x : RFEParam k l => Sum.elim (fun r => g.coeff r.1) (fun s => h.coeff s.1) x)
        (genericNum a k l i) =
      g.eval (algebraMap F K (a i)) := by
  simp only [genericNum, eval₂_sum, eval₂_mul, eval₂_C, eval₂_X, Sum.elim_inl]
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hg), ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_pow, mul_comm]

/-- Evaluating `genericDen` at the coefficients of a polynomial `h` of degree `≤ l` yields
`h.eval (algebraMap F K (a i))`. -/
theorem eval₂_genericDen {K : Type*} [CommRing K] [Algebra F K] (a : Fin n → F) {k l : ℕ}
    (g h : K[X]) (hh : h.natDegree ≤ l) (i : Fin n) :
    MvPolynomial.eval₂ (algebraMap F K)
        (fun x : RFEParam k l => Sum.elim (fun r => g.coeff r.1) (fun s => h.coeff s.1) x)
        (genericDen a k l i) =
      h.eval (algebraMap F K (a i)) := by
  simp only [genericDen, eval₂_sum, eval₂_mul, eval₂_C, eval₂_X, Sum.elim_inr]
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hh), ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_pow, mul_comm]

/-- **Universal specialization of `rfeSymbolicIdeal`**: if `p ∈ rfeSymbolicIdeal a k l`, then for
any extension field `K` of `F` and any `g, h ∈ K[X]` of degrees `≤ k, ≤ l` with `h(a_i) ≠ 0`,
evaluating `p` at `x_i ↦ g(a_i) / h(a_i)` gives `0`. -/
theorem eval₂_eq_zero_of_mem_rfeSymbolicIdeal {K : Type*} [Field K] [Algebra F K]
    {a : Fin n → F} {k l : ℕ} {p : MvPolynomial (Fin n) F} (hp : p ∈ rfeSymbolicIdeal a k l)
    (g h : K[X]) (hg : g.natDegree ≤ k) (hh : h.natDegree ≤ l)
    (hden : ∀ i : Fin n, h.eval (algebraMap F K (a i)) ≠ 0) :
    MvPolynomial.eval₂ (algebraMap F K)
      (fun i => g.eval (algebraMap F K (a i)) / h.eval (algebraMap F K (a i))) p = 0 := by
  have hclr : clearedRFEPoly a k l p = 0 :=
    mem_rfeSymbolicIdeal_iff_clearedRFEPoly_eq_zero.mp hp
  let vals : RFEParam k l → K := Sum.elim (fun r => g.coeff r.1) (fun s => h.coeff s.1)
  have hev := congrArg (MvPolynomial.eval₂ (algebraMap F K) vals) hclr
  rw [eval₂_zero, clearedRFEPoly, eval₂_sum] at hev
  have hprod_ne : (∏ i : Fin n, h.eval (algebraMap F K (a i)) ^ p.totalDegree) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hden i)
  suffices hmul :
      (∏ i : Fin n, h.eval (algebraMap F K (a i)) ^ p.totalDegree) *
        MvPolynomial.eval₂ (algebraMap F K)
          (fun i => g.eval (algebraMap F K (a i)) / h.eval (algebraMap F K (a i))) p = 0 from
    (mul_eq_zero.mp hmul).resolve_left hprod_ne
  rw [← hev, MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [eval₂_mul, eval₂_C, eval₂_prod, ← mul_assoc,
    mul_comm (∏ i : Fin n, h.eval (algebraMap F K (a i)) ^ p.totalDegree), mul_assoc]
  congr 1
  have hterm :
      (∏ i : Fin n, MvPolynomial.eval₂ (algebraMap F K) vals
        (genericNum a k l i ^ m i * genericDen a k l i ^ (p.totalDegree - m i))) =
      ∏ i : Fin n, g.eval (algebraMap F K (a i)) ^ m i *
        h.eval (algebraMap F K (a i)) ^ (p.totalDegree - m i) :=
    Finset.prod_congr rfl fun i _ => by
      rw [eval₂_mul, eval₂_pow, eval₂_pow, eval₂_genericNum a g h hg i, eval₂_genericDen a g h hh i]
  rw [hterm]
  exact (prod_cleared_eq_mul_div (coord_le_totalDegree_of_mem_support hm)
    (fun i => g.eval (algebraMap F K (a i))) (fun i => h.eval (algebraMap F K (a i))) hden).symm

/-- Monotonicity of `rfeSymbolicIdeal` in `(k, l)` (larger degrees yield smaller vanishing
ideals). -/
theorem rfeSymbolicIdeal_antitone {a : Fin n → F} {k₁ k₂ l₁ l₂ : ℕ}
    (hk : k₁ ≤ k₂) (hl : l₁ ≤ l₂) :
    rfeSymbolicIdeal a k₂ l₂ ≤ rfeSymbolicIdeal a k₁ l₁ := by
  intro p hp
  let K := FractionRing (MvPolynomial (RFEParam k₁ l₁) F)
  let ι : MvPolynomial (RFEParam k₁ l₁) F →+* K := algebraMap _ _
  let g : K[X] := ∑ r : Fin (k₁ + 1), Polynomial.C (ι (X (Sum.inl r))) * Polynomial.X ^ (r : ℕ)
  let h : K[X] := ∑ s : Fin (l₁ + 1), Polynomial.C (ι (X (Sum.inr s))) * Polynomial.X ^ (s : ℕ)
  have hg_deg : g.natDegree ≤ k₂ :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun r _ =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have hh_deg : h.natDegree ≤ l₂ :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun s _ =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have hgeval : ∀ i, g.eval (algebraMap F K (a i)) = ι (genericNum a k₁ l₁ i) := fun i => by
    simp only [g, genericNum, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, map_sum, map_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_comm, ← map_pow]
    rfl
  have hheval : ∀ i, h.eval (algebraMap F K (a i)) = ι (genericDen a k₁ l₁ i) := fun i => by
    simp only [h, genericDen, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, map_sum, map_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_comm, ← map_pow]
    rfl
  have hden : ∀ i, h.eval (algebraMap F K (a i)) ≠ 0 := fun i => by
    rw [hheval i]
    exact (map_ne_zero_iff ι (IsFractionRing.injective _ _)).mpr (genericDen_ne_zero a k₁ l₁ i)
  have hev := eval₂_eq_zero_of_mem_rfeSymbolicIdeal hp g h hg_deg hh_deg hden
  rw [mem_rfeSymbolicIdeal_iff]
  convert hev using 1
  have hfun : genericRFE a k₁ l₁ =
      fun i => g.eval (algebraMap F K (a i)) / h.eval (algebraMap F K (a i)) :=
    funext fun i => by simp only [genericRFE, hgeval, hheval, ι]; rfl
  rw [hfun]

/-- Monotonicity of `rfeVanishingIdeal` in `(k, l)`. -/
theorem rfeVanishingIdeal_antitone {a : Fin n → F} {k₁ k₂ l₁ l₂ : ℕ}
    (hk : k₁ ≤ k₂) (hl : l₁ ≤ l₂) :
    rfeVanishingIdeal a k₂ l₂ ≤ rfeVanishingIdeal a k₁ l₁ :=
  fun _ hp g h ⟨h0, hg, hh, hne⟩ => hp g h ⟨h0, hg.trans hk, hh.trans hl, hne⟩

/-- Over any field `F`, the symbolic vanishing ideal is contained in the pointwise vanishing
ideal. -/
theorem rfeSymbolicIdeal_le_rfeVanishingIdeal (a : Fin n → F) (k l : ℕ) :
    rfeSymbolicIdeal a k l ≤ rfeVanishingIdeal a k l := by
  intro p hp g h ⟨_, hg, hh, hden⟩
  simpa [rfeEval, MvPolynomial.eval_eq'] using
    eval₂_eq_zero_of_mem_rfeSymbolicIdeal (K := F) hp g h hg hh hden

/-- Quantitative finite-field hitting bridge (`a.rfe-as-hsg.tex`): if `p` is symbolically hit
by `RFE^k_l` and `S ⊆ F` is a finite set with `n * p.totalDegree + n + 1 < #S`, then there
exists a valid pointwise seed `(g, h)` over `F` hitting `p`. -/
theorem exists_validRFESeed_eval_ne_zero {a : Fin n → F} {k l : ℕ}
    {p : MvPolynomial (Fin n) F} (hp : RFESymbolicHits a k l p)
    {S : Finset F} (hS : n * p.totalDegree + n + 1 < S.card) :
    ∃ g h : F[X], IsValidRFESeed a k l g h ∧ eval (rfeEval a g h) p ≠ 0 := by
  have hclr : clearedRFEPoly a k l p ≠ 0 :=
    mt mem_rfeSymbolicIdeal_iff_clearedRFEPoly_eq_zero.mpr hp
  let Q : MvPolynomial (RFEParam k l) F :=
    clearedRFEPoly a k l p * (∏ i : Fin n, genericDen a k l i) * X (Sum.inr (0 : Fin (l + 1)))
  have hQ_ne : Q ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero hclr ?_) (X_ne_zero _)
    exact Finset.prod_ne_zero_iff.mpr fun i _ => genericDen_ne_zero a k l i
  have hden_deg : (∏ i : Fin n, genericDen a k l i).totalDegree ≤ n := by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc ∑ i : Fin n, (genericDen a k l i).totalDegree
        ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ =>
          MvPolynomial.totalDegree_finsetSum_le fun s _ =>
            (totalDegree_mul _ _).trans
              (by rw [totalDegree_C, zero_add]; simp [totalDegree_X])
      _ = n := by simp
  have hQ_deg : Q.totalDegree < S.card := by
    have h1 : Q.totalDegree ≤ n * p.totalDegree + n + 1 := by
      calc Q.totalDegree
          ≤ (clearedRFEPoly a k l p * ∏ i : Fin n, genericDen a k l i).totalDegree +
              (X (Sum.inr (0 : Fin (l + 1))) : MvPolynomial (RFEParam k l) F).totalDegree :=
            totalDegree_mul _ _
        _ ≤ (clearedRFEPoly a k l p).totalDegree +
              (∏ i : Fin n, genericDen a k l i).totalDegree + 1 := by
            gcongr
            · exact totalDegree_mul _ _
            · simp [totalDegree_X]
        _ ≤ n * p.totalDegree + n + 1 := by
            have := totalDegree_clearedRFEPoly_le a k l p
            omega
    exact lt_of_le_of_lt h1 hS
  obtain ⟨c, _, hcQ⟩ := MvPolynomial.exists_eval_ne_zero_of_totalDegree_lt_card hQ_ne hQ_deg
  simp only [Q, map_mul, map_prod, eval_X] at hcQ
  have hclr_ev : eval c (clearedRFEPoly a k l p) ≠ 0 :=
    left_ne_zero_of_mul (left_ne_zero_of_mul hcQ)
  have hden_ev : ∀ i : Fin n, eval c (genericDen a k l i) ≠ 0 := fun i =>
    (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul hcQ))) i
      (Finset.mem_univ i)
  have hc0 : c (Sum.inr (0 : Fin (l + 1))) ≠ 0 := right_ne_zero_of_mul hcQ
  let g : F[X] := ∑ r : Fin (k + 1), Polynomial.C (c (Sum.inl r)) * Polynomial.X ^ (r : ℕ)
  let h : F[X] := ∑ s : Fin (l + 1), Polynomial.C (c (Sum.inr s)) * Polynomial.X ^ (s : ℕ)
  have hg_coeff : ∀ r : Fin (k + 1), g.coeff r.1 = c (Sum.inl r) := fun r => by
    simp only [g, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single r]
    · simp
    · intro r' _ hr'
      have : r.1 ≠ r'.1 := fun heq => hr' (Fin.ext heq.symm)
      simp [this]
    · intro hmem; exact absurd (Finset.mem_univ r) hmem
  have hh_coeff : ∀ s : Fin (l + 1), h.coeff s.1 = c (Sum.inr s) := fun s => by
    simp only [h, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single s]
    · simp
    · intro s' _ hs'
      have : s.1 ≠ s'.1 := fun heq => hs' (Fin.ext heq.symm)
      simp [this]
    · intro hmem; exact absurd (Finset.mem_univ s) hmem
  have hg_deg : g.natDegree ≤ k :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun r _ =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have hh_deg : h.natDegree ≤ l :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun s _ =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have hh_ne : h ≠ 0 := by
    intro h0
    have := hh_coeff 0
    rw [h0, Polynomial.coeff_zero] at this
    exact hc0 this.symm
  have hgeval : ∀ i, g.eval (a i) = eval c (genericNum a k l i) := fun i => by
    simp only [g, genericNum, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, map_sum, map_mul, eval_C, eval_X]
    exact Finset.sum_congr rfl fun r _ => mul_comm _ _
  have hheval : ∀ i, h.eval (a i) = eval c (genericDen a k l i) := fun i => by
    simp only [h, genericDen, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, map_sum, map_mul, eval_C, eval_X]
    exact Finset.sum_congr rfl fun s _ => mul_comm _ _
  have hvalid : IsValidRFESeed a k l g h :=
    ⟨hh_ne, hg_deg, hh_deg, fun i => by rw [hheval i]; exact hden_ev i⟩
  refine ⟨g, h, hvalid, ?_⟩
  intro hpeval
  apply hclr_ev
  rw [clearedRFEPoly, map_sum]
  have hprod_mul :
      (∏ i : Fin n, h.eval (a i) ^ p.totalDegree) * eval (rfeEval a g h) p =
        ∑ m ∈ p.support, eval c (C (p.coeff m) *
          ∏ i : Fin n, genericNum a k l i ^ m i * genericDen a k l i ^ (p.totalDegree - m i)) := by
    rw [MvPolynomial.eval_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [map_mul, eval_C, map_prod, ← mul_assoc,
      mul_comm (∏ i : Fin n, h.eval (a i) ^ p.totalDegree), mul_assoc]
    congr 1
    have hterm :
        (∏ i : Fin n, eval c
          (genericNum a k l i ^ m i * genericDen a k l i ^ (p.totalDegree - m i))) =
        ∏ i : Fin n, g.eval (a i) ^ m i * h.eval (a i) ^ (p.totalDegree - m i) :=
      Finset.prod_congr rfl fun i _ => by
        rw [map_mul, map_pow, map_pow, ← hgeval i, ← hheval i]
    rw [hterm]
    exact (prod_cleared_eq_mul_div (coord_le_totalDegree_of_mem_support hm)
      (fun i => g.eval (a i)) (fun i => h.eval (a i)) hvalid.2.2.2).symm
  rw [← hprod_mul, hpeval, mul_zero]

/-- Over an infinite field `F`, the pointwise and symbolic RFE vanishing ideals coincide
(`a.rfe-as-hsg.tex`). -/
theorem rfeVanishingIdeal_eq_rfeSymbolicIdeal [Infinite F] (a : Fin n → F) (k l : ℕ) :
    rfeVanishingIdeal a k l = rfeSymbolicIdeal a k l := by
  refine le_antisymm ?_ (rfeSymbolicIdeal_le_rfeVanishingIdeal a k l)
  intro p hp
  by_contra hnot
  obtain ⟨S, hScard⟩ := Infinite.exists_subset_card_eq F (n * p.totalDegree + n + 2)
  obtain ⟨g, h, hvalid, hne⟩ :=
    exists_validRFESeed_eval_ne_zero hnot (S := S) (by omega)
  exact hne (hp g h hvalid)

/-- Over an infinite field `F`, pointwise hitting equals symbolic hitting. -/
theorem rfeHits_iff_rfeSymbolicHits [Infinite F] {a : Fin n → F} {k l : ℕ}
    {p : MvPolynomial (Fin n) F} :
    RFEHits a k l p ↔ RFESymbolicHits a k l p := by
  simp [RFEHits, RFESymbolicHits, rfeVanishingIdeal_eq_rfeSymbolicIdeal]

end RFE

/-! ### Shpilka–Volkovich Generator (`def.sv`) -/

section SV

variable {F : Type*} [Field F] {n : ℕ}

/-- The `i`-th Lagrange interpolant for the abscissas `a`, evaluated at `y`. -/
@[expose]
def svLagrange (a : Fin n → F) (i : Fin n) (y : F) : F :=
  ∏ j ∈ Finset.univ.erase i, (y - a j) / (a i - a j)

/-- The Shpilka–Volkovich substitution `SV^l(y, z)` (`def.sv`). -/
@[expose]
def svEval (a : Fin n → F) {l : ℕ} (y z : Fin l → F) : Fin n → F :=
  fun i => ∑ t : Fin l, z t * svLagrange a i (y t)

/-- The pointwise vanishing ideal of `SV^l` over `F` (`def.sv`). -/
@[expose]
def svVanishingIdeal (a : Fin n → F) (l : ℕ) : Ideal (MvPolynomial (Fin n) F) where
  carrier := {p | ∀ y z : Fin l → F, eval (svEval a y z) p = 0}
  add_mem' {p q} hp hq y z := by simp [hp y z, hq y z]
  zero_mem' y z := by simp
  smul_mem' c {p} hp y z := by simp [hp y z]

/-- Membership characterization for `svVanishingIdeal`. -/
theorem mem_svVanishingIdeal_iff {a : Fin n → F} {l : ℕ} {p : MvPolynomial (Fin n) F} :
    p ∈ svVanishingIdeal a l ↔ ∀ y z : Fin l → F, eval (svEval a y z) p = 0 :=
  Iff.rfl

/-- `SV^l` hits `p` (pointwise over `F`) if `p ∉ svVanishingIdeal a l`. -/
@[expose]
def SVHits (a : Fin n → F) (l : ℕ) (p : MvPolynomial (Fin n) F) : Prop :=
  p ∉ svVanishingIdeal a l

/-- Seed variable index type for `SV^l`: `Sum.inl t` indexes `y_t` and `Sum.inr t` indexes
`z_t`. -/
abbrev SVParam (l : ℕ) : Type := Fin l ⊕ Fin l

/-- Generic SV polynomial substitution `SV^l(y, z)_i ∈ F[y_1,…,y_l, z_1,…,z_l]`. -/
@[expose]
noncomputable def genericSV (a : Fin n → F) (l : ℕ) (i : Fin n) :
    MvPolynomial (SVParam l) F :=
  ∑ t : Fin l, X (Sum.inr t) *
    ∏ j ∈ Finset.univ.erase i, C ((a i - a j)⁻¹) * (X (Sum.inl t) - C (a j))

/-- Sum expansion of `genericSV`. -/
theorem genericSV_eq_sum (a : Fin n → F) (l : ℕ) (i : Fin n) :
    genericSV a l i =
      ∑ t : Fin l, X (Sum.inr t) *
        ∏ j ∈ Finset.univ.erase i, C ((a i - a j)⁻¹) * (X (Sum.inl t) - C (a j)) := rfl

/-- The symbolic vanishing ideal of `SV^l`: kernel of the polynomial substitution `genericSV`. -/
@[expose]
noncomputable def svSymbolicIdeal (a : Fin n → F) (l : ℕ) :
    Ideal (MvPolynomial (Fin n) F) :=
  RingHom.ker (MvPolynomial.eval₂Hom MvPolynomial.C (genericSV a l))

/-- Membership characterization for `svSymbolicIdeal`. -/
theorem mem_svSymbolicIdeal_iff {a : Fin n → F} {l : ℕ} {p : MvPolynomial (Fin n) F} :
    p ∈ svSymbolicIdeal a l ↔ MvPolynomial.eval₂ MvPolynomial.C (genericSV a l) p = 0 :=
  Iff.rfl

/-- `SV^l` symbolically hits `p` if `p ∉ svSymbolicIdeal a l`. -/
@[expose]
def SVSymbolicHits (a : Fin n → F) (l : ℕ) (p : MvPolynomial (Fin n) F) : Prop :=
  p ∉ svSymbolicIdeal a l

/-- Evaluating `genericSV` at `(y, z)` recovers `svEval a y z`. -/
theorem eval_genericSV (a : Fin n → F) {l : ℕ} (y z : Fin l → F) (i : Fin n) :
    eval (Sum.elim y z) (genericSV a l i) = svEval a y z i := by
  simp only [genericSV, svEval, svLagrange, map_sum, map_mul, map_prod, map_sub, eval_X, eval_C,
    Sum.elim_inl, Sum.elim_inr]
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [div_eq_inv_mul]

/-- Over any field `F`, `svSymbolicIdeal a l ≤ svVanishingIdeal a l`. -/
theorem svSymbolicIdeal_le_svVanishingIdeal (a : Fin n → F) (l : ℕ) :
    svSymbolicIdeal a l ≤ svVanishingIdeal a l := by
  intro p hp y z
  have hev := congrArg (eval (Sum.elim y z)) hp
  rw [map_zero] at hev
  rw [← hev]
  have hcomp :
      (eval (Sum.elim y z)).comp (MvPolynomial.eval₂Hom MvPolynomial.C (genericSV a l)) =
        eval (svEval a y z) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; simp [eval_genericSV]
  exact (RingHom.congr_fun hcomp p).symm

/-- Over an infinite field `F`, `svVanishingIdeal` and `svSymbolicIdeal` coincide. -/
theorem svVanishingIdeal_eq_svSymbolicIdeal [Infinite F] (a : Fin n → F) (l : ℕ) :
    svVanishingIdeal a l = svSymbolicIdeal a l := by
  refine le_antisymm ?_ (svSymbolicIdeal_le_svVanishingIdeal a l)
  intro p hp
  by_contra hnot
  let Q : MvPolynomial (SVParam l) F := MvPolynomial.eval₂ MvPolynomial.C (genericSV a l) p
  have hQ : Q ≠ 0 := hnot
  obtain ⟨S, hScard⟩ := Infinite.exists_subset_card_eq F (Q.totalDegree + 1)
  obtain ⟨c, _, hcQ⟩ :=
    MvPolynomial.exists_eval_ne_zero_of_totalDegree_lt_card hQ (S := S) (by omega)
  have hcomp :
      (eval c).comp (MvPolynomial.eval₂Hom MvPolynomial.C (genericSV a l)) =
        eval (svEval a (c ∘ Sum.inl) (c ∘ Sum.inr)) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i
      have hce : c = Sum.elim (c ∘ Sum.inl) (c ∘ Sum.inr) :=
        funext fun x => by cases x <;> rfl
      simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_X', eval_X]
      conv_lhs => rw [hce]
      exact eval_genericSV a (c ∘ Sum.inl) (c ∘ Sum.inr) i
  have heq : eval c Q = eval (svEval a (c ∘ Sum.inl) (c ∘ Sum.inr)) p :=
    RingHom.congr_fun hcomp p
  rw [heq] at hcQ
  exact hcQ (hp (c ∘ Sum.inl) (c ∘ Sum.inr))

/-- Over an infinite field `F`, pointwise SV hitting equals symbolic SV hitting. -/
theorem svHits_iff_svSymbolicHits [Infinite F] {a : Fin n → F} {l : ℕ}
    {p : MvPolynomial (Fin n) F} :
    SVHits a l p ↔ SVSymbolicHits a l p := by
  simp [SVHits, SVSymbolicHits, svVanishingIdeal_eq_svSymbolicIdeal]

end SV

/-! ### Elementary Vandermonde Circulations (`eq.def.gen`) -/

section EVC

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The `(k + l + 2) × (k + l + 2)` matrix defining `EVC^k_l[idx]` (`eq.def.gen`):
the first `l + 1` columns have entries `a_{idx j}^{l - c} x_{idx j}` and the last `k + 1`
columns have entries `a_{idx j}^{k - c}`. -/
@[expose]
noncomputable def evcMatrix (a : Fin n → R) (k l : ℕ) (idx : Fin (k + l + 2) → Fin n) :
    Matrix (Fin (k + l + 2)) (Fin (k + l + 2)) (MvPolynomial (Fin n) R) :=
  Matrix.of fun r c =>
    if (c : ℕ) < l + 1 then
      C (a (idx r) ^ (l - (c : ℕ))) * X (idx r)
    else
      C (a (idx r) ^ (k - ((c : ℕ) - (l + 1))))

/-- Entry formula for `evcMatrix`. -/
theorem evcMatrix_apply (a : Fin n → R) (k l : ℕ) (idx : Fin (k + l + 2) → Fin n)
    (r c : Fin (k + l + 2)) :
    evcMatrix a k l idx r c =
      if (c : ℕ) < l + 1 then
        C (a (idx r) ^ (l - (c : ℕ))) * X (idx r)
      else
        C (a (idx r) ^ (k - ((c : ℕ) - (l + 1)))) := rfl

/-- The Elementary Vandermonde Circulation polynomial `EVC^k_l[idx]` (`eq.def.gen`). -/
@[expose]
noncomputable def evc (a : Fin n → R) (k l : ℕ) (idx : Fin (k + l + 2) → Fin n) :
    MvPolynomial (Fin n) R :=
  (evcMatrix a k l idx).det

/-- Determinant expression for `evc`. -/
theorem evc_eq_det (a : Fin n → R) (k l : ℕ) (idx : Fin (k + l + 2) → Fin n) :
    evc a k l idx = (evcMatrix a k l idx).det := rfl

end EVC

/-! ### Degree patterns, extremality, partial derivatives and zero substitutions -/

section DegreePatterns

variable {σ R : Type*} [CommRing R]

/-- A degree pattern with domain `J ⊆ σ` is a function `J → ℕ` (`dfn.degree-pattern`). -/
abbrev DegreePattern (J : Finset σ) : Type _ := ↥J → ℕ

/-- A monomial `m : σ →₀ ℕ` matches a degree pattern `d` on `J` if `m j = d j` for all `j ∈ J`
(`dfn.degree-pattern`). -/
@[expose]
def matchesPattern {J : Finset σ} (d : DegreePattern J) (m : σ →₀ ℕ) : Prop :=
  ∀ j : ↥J, m j.1 = d j

/-- The set of degree patterns on `J` occurring in the support of `p` (`dfn.degree-pattern`). -/
@[expose]
def degreePatterns (J : Finset σ) (p : MvPolynomial σ R) : Set (DegreePattern J) :=
  {d | ∃ m ∈ p.support, matchesPattern d m}

/-- The coefficient polynomial `p_d` of a degree pattern `d` on `J` in `p`
(`dfn.degree-pattern`): the sum of `p.coeff m * ∏_{i ∉ J} X_i^{m i}` over monomials `m` of `p`
matching `d`. -/
@[expose]
noncomputable def patternCoeff {J : Finset σ} (d : DegreePattern J) (p : MvPolynomial σ R) :
    MvPolynomial σ R := by
  classical
  exact ∑ m ∈ p.support with matchesPattern d m,
    monomial (m.filter (· ∉ J)) (p.coeff m)

/-- Sum expansion of `patternCoeff d p` over matching monomials in `p.support`. -/
theorem patternCoeff_eq_sum {J : Finset σ} (d : DegreePattern J) (p : MvPolynomial σ R)
    [DecidableEq σ] [∀ m, Decidable (matchesPattern d m)] :
    patternCoeff d p =
      ∑ m ∈ p.support with matchesPattern d m,
        monomial (m.filter (· ∉ J)) (p.coeff m) := by
  classical
  simp only [patternCoeff]
  refine Finset.sum_congr (by ext m; simp) fun m _ =>
    congrArg (fun e => monomial e (p.coeff m))
      (by ext x; by_cases hx : x ∉ J <;> simp [hx])

/-- Coefficient formula for `patternCoeff d p` at a monomial `m'`. -/
theorem coeff_patternCoeff {J : Finset σ} (d : DegreePattern J)
    (p : MvPolynomial σ R) (m' : σ →₀ ℕ) :
    (patternCoeff d p).coeff m' =
      if ∀ j ∈ J, m' j = 0 then
        p.coeff (m' + ∑ j : ↥J, Finsupp.single j.1 (d j))
      else 0 := by
  classical
  let dF : σ →₀ ℕ := ∑ j : ↥J, Finsupp.single j.1 (d j)
  have hdF_apply : ∀ x : σ, dF x = if hx : x ∈ J then d ⟨x, hx⟩ else 0 := fun x => by
    change Finsupp.applyAddHom x dF = _
    rw [map_sum]
    by_cases hx : x ∈ J
    · simp only [hx, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨x, hx⟩]
      · simp
      · intro j _ hne
        have : j.1 ≠ x := fun h => hne (Subtype.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hx, ↓reduceDIte]
      refine Finset.sum_eq_zero fun j _ => ?_
      have : j.1 ≠ x := fun h => hx (h ▸ j.2)
      simp [this]
  simp only [patternCoeff, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  split_ifs with hzero
  · have hmatch : matchesPattern d (m' + dF) := fun j => by
      rw [Finsupp.add_apply, hzero j.1 j.2, zero_add, hdF_apply]
      simp [j.2]
    have hfilt : (m' + dF).filter (· ∉ J) = m' := by
      ext x
      rw [Finsupp.filter_apply]
      by_cases hx : x ∈ J
      · simp [hx, hzero x hx]
      · simp [hx, Finsupp.add_apply, hdF_apply]
    by_cases hmem : m' + dF ∈ p.support
    · rw [Finset.sum_eq_single (m' + dF)]
      · simp only [hfilt, ↓reduceIte]; rfl
      · intro m hm hne
        rw [Finset.mem_filter] at hm
        have hne' : m.filter (· ∉ J) ≠ m' := by
          intro heq
          apply hne
          ext x
          by_cases hx : x ∈ J
          · rw [Finsupp.add_apply, hzero x hx, zero_add, hdF_apply]
            simp only [hx, ↓reduceDIte]
            exact hm.2 ⟨x, hx⟩
          · have hx' := congrArg (fun f : σ →₀ ℕ => f x) heq
            rw [Finsupp.filter_apply] at hx'
            simp only [hx, not_false_eq_true, ↓reduceIte] at hx'
            rw [Finsupp.add_apply, hdF_apply]
            simp only [hx, ↓reduceDIte, add_zero, hx']
        simp only [hne', ↓reduceIte]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_filter.mpr ⟨hmem, hmatch⟩)
    · rw [MvPolynomial.notMem_support_iff.mp hmem]
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [Finset.mem_filter] at hm
      have hne' : m.filter (· ∉ J) ≠ m' := by
        intro heq
        apply hmem
        have hmeq : m = m' + dF := by
          ext x
          by_cases hx : x ∈ J
          · rw [Finsupp.add_apply, hzero x hx, zero_add, hdF_apply]
            simp only [hx, ↓reduceDIte]
            exact hm.2 ⟨x, hx⟩
          · have hx' := congrArg (fun f : σ →₀ ℕ => f x) heq
            rw [Finsupp.filter_apply] at hx'
            simp only [hx, not_false_eq_true, ↓reduceIte] at hx'
            rw [Finsupp.add_apply, hdF_apply]
            simp only [hx, ↓reduceDIte, add_zero, hx']
        exact hmeq ▸ hm.1
      simp only [hne', ↓reduceIte]
  · refine Finset.sum_eq_zero fun m _ => ?_
    have hne : m.filter (· ∉ J) ≠ m' := by
      intro heq
      apply hzero
      intro j hj
      have := congrArg (fun f : σ →₀ ℕ => f j) heq
      simpa [Finsupp.filter_apply, hj] using this.symm
    simp only [hne, ↓reduceIte]

/-- `patternCoeff d p` does not depend on any variable in `J`. -/
theorem patternCoeff_mem_supported {J : Finset σ} (d : DegreePattern J)
    (p : MvPolynomial σ R) :
    patternCoeff d p ∈ MvPolynomial.supported R {x | x ∉ J} := by
  classical
  rw [MvPolynomial.mem_supported]
  intro i hi
  rw [Finset.mem_coe, MvPolynomial.mem_vars_iff_mem_support] at hi
  obtain ⟨m', hm', him'⟩ := hi
  rw [MvPolynomial.mem_support_iff, coeff_patternCoeff] at hm'
  split_ifs at hm' with hzero
  · intro hiJ
    exact (Finsupp.mem_support_iff.mp him') (hzero i hiJ)
  · exact absurd rfl hm'

/-- `patternCoeff d` is additive in `p`. -/
theorem patternCoeff_add {J : Finset σ} (d : DegreePattern J) (p q : MvPolynomial σ R) :
    patternCoeff d (p + q) = patternCoeff d p + patternCoeff d q := by
  classical
  ext m'
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_patternCoeff, coeff_patternCoeff,
    coeff_patternCoeff]
  split_ifs
  · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  · simp

/-- `patternCoeff d 0 = 0`. -/
@[simp]
theorem patternCoeff_zero {J : Finset σ} (d : DegreePattern J) :
    patternCoeff d (0 : MvPolynomial σ R) = 0 := by
  classical
  ext m'
  simp [coeff_patternCoeff]

/-- `patternCoeff d p ≠ 0` iff `d ∈ degreePatterns J p`. -/
theorem patternCoeff_ne_zero_iff {J : Finset σ} (d : DegreePattern J) (p : MvPolynomial σ R) :
    patternCoeff d p ≠ 0 ↔ d ∈ degreePatterns J p := by
  classical
  constructor
  · intro hne
    obtain ⟨m', hm'⟩ := MvPolynomial.support_nonempty.mpr hne
    rw [MvPolynomial.mem_support_iff, coeff_patternCoeff] at hm'
    split_ifs at hm' with hzero
    · refine ⟨m' + ∑ j : ↥J, Finsupp.single j.1 (d j), MvPolynomial.mem_support_iff.mpr hm', ?_⟩
      intro j
      rw [Finsupp.add_apply, hzero j.1 j.2, zero_add]
      change Finsupp.applyAddHom j.1 (∑ i : ↥J, Finsupp.single i.1 (d i)) = d j
      rw [map_sum, Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'
        have : j'.1 ≠ j.1 := fun h => hj' (Subtype.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ j) h
    · exact absurd rfl hm'
  · rintro ⟨m, hm, hmatch⟩
    intro h0
    have hcoeff := congrArg (fun q : MvPolynomial σ R => q.coeff (m.filter (· ∉ J))) h0
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, coeff_patternCoeff] at hcoeff
    have hzero : ∀ j ∈ J, (m.filter (· ∉ J)) j = 0 := fun j hj => by simp [hj]
    split_ifs at hcoeff
    have hmeq : m.filter (· ∉ J) + ∑ j : ↥J, Finsupp.single j.1 (d j) = m := by
      ext x
      rw [Finsupp.add_apply, Finsupp.filter_apply]
      change (if x ∉ J then m x else 0) +
          Finsupp.applyAddHom x (∑ j : ↥J, Finsupp.single j.1 (d j)) = m x
      rw [map_sum]
      by_cases hx : x ∈ J
      · simp only [hx, not_true_eq_false, ↓reduceIte, zero_add]
        rw [Finset.sum_eq_single ⟨x, hx⟩]
        · simp [hmatch ⟨x, hx⟩]
        · intro j _ hj
          have : j.1 ≠ x := fun h => hj (Subtype.ext h)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hx, not_false_eq_true, ↓reduceIte]
        have hsum : ∑ j : ↥J, Finsupp.applyAddHom x (Finsupp.single j.1 (d j)) = 0 :=
          Finset.sum_eq_zero fun j _ => by
            have : j.1 ≠ x := fun h => hx (h ▸ j.2)
            simp [this]
        rw [hsum, add_zero]
    rw [hmeq] at hcoeff
    exact MvPolynomial.mem_support_iff.mp hm hcoeff

/-- Degree-pattern expansion of a polynomial:
`p = ∑ d, patternCoeff d p * ∏ j ∈ J, X j ^ (d j)`. -/
theorem eq_sum_patternCoeff (J : Finset σ) (p : MvPolynomial σ R) :
    p = ∑ d ∈ p.support.image (fun m => (fun j : ↥J => m j.1)),
      patternCoeff d p * ∏ j : ↥J, X j.1 ^ d j := by
  classical
  have hterm : ∀ d : DegreePattern J,
      patternCoeff d p * ∏ j : ↥J, X j.1 ^ d j =
        ∑ m ∈ p.support with matchesPattern d m, monomial m (p.coeff m) := fun d => by
    rw [patternCoeff, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_filter] at hm
    have hprod : (∏ j : ↥J, (X j.1 : MvPolynomial σ R) ^ d j) =
        monomial (∑ j : ↥J, Finsupp.single j.1 (d j)) 1 := by
      have haux : ∀ s : Finset ↥J,
          (∏ j ∈ s, (X j.1 : MvPolynomial σ R) ^ d j) =
            monomial (∑ j ∈ s, Finsupp.single j.1 (d j)) 1 := fun s => by
        induction s using Finset.induction_on with
        | empty => simp [MvPolynomial.monomial_zero']
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.monomial_mul_monomial, one_mul]
      exact haux Finset.univ
    rw [hprod, MvPolynomial.monomial_mul_monomial, mul_one]
    refine congrArg (fun e => monomial e (p.coeff m)) ?_
    ext x
    rw [Finsupp.add_apply, Finsupp.filter_apply]
    change (if x ∉ J then m x else 0) +
        Finsupp.applyAddHom x (∑ j : ↥J, Finsupp.single j.1 (d j)) = m x
    rw [map_sum]
    by_cases hx : x ∈ J
    · simp only [hx, not_true_eq_false, ↓reduceIte, zero_add]
      rw [Finset.sum_eq_single ⟨x, hx⟩]
      · simp [hm.2 ⟨x, hx⟩]
      · intro j _ hj
        have : j.1 ≠ x := fun h => hj (Subtype.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hx, not_false_eq_true, ↓reduceIte]
      have hsum : ∑ j : ↥J, Finsupp.applyAddHom x (Finsupp.single j.1 (d j)) = 0 :=
        Finset.sum_eq_zero fun j _ => by
          have : j.1 ≠ x := fun h => hx (h ▸ j.2)
          simp [this]
      rw [hsum, add_zero]
  simp_rw [hterm]
  conv_lhs => rw [p.as_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun m : σ →₀ ℕ => (fun j : ↥J => m j.1))
    (t := p.support.image (fun m => (fun j : ↥J => m j.1)))
    (fun m hm => Finset.mem_image_of_mem _ hm)]
  refine Finset.sum_congr rfl fun d _ => ?_
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext m
  simp [matchesPattern, funext_iff]

/-- A degree pattern `d*` on `K ∪ L` is `(K, L)`-extremal in `p` (`dfn.extremal`) if the only
degree pattern `d` in `p` satisfying `d j ≤ d* j` for all `j ∈ K` and `d* j ≤ d j` for all
`j ∈ L` is `d*` itself. -/
@[expose]
def IsExtremal [DecidableEq σ] (K L : Finset σ) (p : MvPolynomial σ R)
    (dStar : DegreePattern (K ∪ L)) : Prop :=
  ∀ d ∈ degreePatterns (K ∪ L) p,
    (∀ (j : σ) (hj : j ∈ K), d ⟨j, Finset.mem_union_left L hj⟩ ≤
      dStar ⟨j, Finset.mem_union_left L hj⟩) →
    (∀ (j : σ) (hj : j ∈ L), dStar ⟨j, Finset.mem_union_right K hj⟩ ≤
      d ⟨j, Finset.mem_union_right K hj⟩) →
    d = dStar

/-- Zero-substitution of all variables in `K` (`x_j ↦ 0` for `j ∈ K`, `x_i ↦ x_i` otherwise). -/
@[expose]
noncomputable def zeroSub [DecidableEq σ] (K : Finset σ) :
    MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  MvPolynomial.aeval (fun i => if i ∈ K then 0 else X i)

/-- Coefficient formula for `zeroSub K p`: retains monomials disjoint from `K`. -/
theorem coeff_zeroSub [DecidableEq σ] (K : Finset σ) (p : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (zeroSub K p).coeff m = if ∀ j ∈ K, m j = 0 then p.coeff m else 0 := by
  classical
  have h : zeroSub K p =
      MvPolynomial.aeval (fun i => if i ∈ ({x | x ∉ K} : Set σ) then X i else 0) p := by
    refine congrFun (congrArg DFunLike.coe ?_) p
    apply MvPolynomial.algHom_ext
    intro i
    by_cases hi : i ∈ K <;> simp [zeroSub, hi]
  rw [h, MvPolynomial.coeff_aeval_ite_mem_X_zero]
  have hiff : (∀ i ∈ m.support, i ∈ ({x | x ∉ K} : Set σ)) ↔ ∀ j ∈ K, m j = 0 := by
    constructor
    · intro h' j hj
      by_contra hmj
      exact h' j (Finsupp.mem_support_iff.mpr hmj) hj
    · intro h' i hi hiK
      exact (Finsupp.mem_support_iff.mp hi) (h' i hiK)
  exact if_congr hiff rfl rfl

private noncomputable def pderivEnd (i : σ) : Module.End R (MvPolynomial σ R) :=
  (MvPolynomial.pderiv i).toLinearMap

private theorem commute_pderivEnd (i j : σ) :
    Commute (pderivEnd (R := R) i) (pderivEnd j) :=
  LinearMap.ext fun p => MvPolynomial.pderiv_comm i j p

private theorem pairwise_commute_pderivEnd (L : Finset σ) :
    (L : Set σ).Pairwise (Function.onFun Commute (pderivEnd (R := R))) :=
  fun i _ j _ _ => commute_pderivEnd i j

/-- Iterated partial derivative with respect to all variables in a finite set `L`. -/
noncomputable def pderivFinset (L : Finset σ) : Module.End R (MvPolynomial σ R) :=
  L.noncommProd (pderivEnd (R := R)) (pairwise_commute_pderivEnd L)

private theorem pderivFinset_empty :
    pderivFinset (R := R) (∅ : Finset σ) = 1 :=
  Finset.noncommProd_empty _ _

private theorem pderivFinset_insert [DecidableEq σ] {i : σ} {L : Finset σ} (hi : i ∉ L) :
    pderivFinset (R := R) (insert i L) = pderivEnd i * pderivFinset L :=
  Finset.noncommProd_insert_of_notMem L i _ _ hi

/-- Partial derivative with respect to all variables in `L`, followed by setting all variables in
`K` to `0`, denoted `(∂ p / ∂ L)|_{K ← 0}` in the paper. -/
@[expose]
noncomputable def partialZero [DecidableEq σ] (L K : Finset σ) :
    MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  (zeroSub K).toLinearMap.comp (pderivFinset L)

/-- Linearity of `partialZero` on `0`. -/
@[simp]
theorem partialZero_zero [DecidableEq σ] (L K : Finset σ) :
    partialZero L K (0 : MvPolynomial σ R) = 0 :=
  map_zero _

/-- Additivity of `partialZero`. -/
theorem partialZero_add [DecidableEq σ] (L K : Finset σ) (p q : MvPolynomial σ R) :
    partialZero L K (p + q) = partialZero L K p + partialZero L K q :=
  map_add _ _ _

/-- `partialZero ∅ K p = zeroSub K p`. -/
@[simp]
theorem partialZero_empty [DecidableEq σ] (K : Finset σ) (p : MvPolynomial σ R) :
    partialZero ∅ K p = zeroSub K p := by
  simp [partialZero, pderivFinset_empty]

/-- Inserting an element into `L` composes `partialZero` with `pderiv i`. -/
theorem partialZero_insert [DecidableEq σ] {i : σ} {L K : Finset σ} (hi : i ∉ L)
    (p : MvPolynomial σ R) :
    partialZero (insert i L) K p = partialZero L K (MvPolynomial.pderiv i p) := by
  have hins : pderivFinset (R := R) (insert i L) = pderivFinset L * pderivEnd i := by
    rw [pderivFinset_insert hi]
    exact Commute.eq (Finset.noncommProd_commute L _ _ _ fun j _ => commute_pderivEnd i j)
  change zeroSub K (pderivFinset (insert i L) p) = zeroSub K (pderivFinset L (pderiv i p))
  rw [hins, mul_apply_eq_comp]
  rfl

/-- Iterated partial derivative along a finite set `L` on a multilinear polynomial computes the
exact coefficient shift by `∑ j ∈ L, single j 1`. -/
theorem coeff_pderivFinset_of_isMultilinear (L : Finset σ)
    {p : MvPolynomial σ R} (hp : IsMultilinear p) (m : σ →₀ ℕ) :
    (pderivFinset L p).coeff m =
      if ∀ j ∈ L, m j = 0 then p.coeff (m + ∑ j ∈ L, Finsupp.single j 1) else 0 := by
  classical
  induction L using Finset.induction_on generalizing m with
  | empty => simp [pderivFinset_empty]
  | insert i L hi ih =>
    have hstep : pderivFinset (insert i L) p = MvPolynomial.pderiv i (pderivFinset L p) := by
      rw [pderivFinset_insert hi, mul_apply_eq_comp]; rfl
    rw [hstep, MvPolynomial.coeff_pderiv, ih (m + Finsupp.single i 1)]
    have hL : (∀ j ∈ L, (m + Finsupp.single i (1 : ℕ)) j = 0) ↔ ∀ j ∈ L, m j = 0 := by
      refine forall₂_congr fun j hj => ?_
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      simp [hji.symm]
    by_cases hmL : ∀ j ∈ L, m j = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (hL.mpr hmL))]
      by_cases hmi : m i = 0
      · have hall : ∀ j ∈ insert i L, m j = 0 := fun j hj => by
          rcases Finset.mem_insert.mp hj with rfl | hjL
          · exact hmi
          · exact hmL j hjL
        rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]
        simp only [hmi, Nat.cast_zero, zero_add, mul_one, Finset.sum_insert hi]
        congr 1
        abel
      · have hnot : ¬ ∀ j ∈ insert i L, m j = 0 := fun h => hmi (h i (Finset.mem_insert_self i L))
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
        have hzero : p.coeff (m + Finsupp.single i 1 + ∑ j ∈ L, Finsupp.single j 1) = 0 := by
          by_contra hne
          have hle := (isMultilinear_iff_support.mp hp) _ (MvPolynomial.mem_support_iff.mpr hne) i
          have hge : 2 ≤ (m + Finsupp.single i 1 + ∑ j ∈ L, Finsupp.single j 1 : σ →₀ ℕ) i := by
            rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_same]
            omega
          omega
        rw [hzero, zero_mul]
    · have hnotL : ¬ ∀ j ∈ L, (m + Finsupp.single i (1 : ℕ)) j = 0 := mt hL.mp hmL
      have hnotAll : ¬ ∀ j ∈ insert i L, m j = 0 := fun h =>
        hmL fun j hj => h j (Finset.mem_insert_of_mem hj)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnotL),
        ite_eq_right_of_eq_false _ _ (eq_false hnotAll), zero_mul]

/-- For a multilinear polynomial `p` and disjoint sets `K, L`, `partialZero L K p` coincides with
`patternCoeff d* p` where `d*` is `0` on `K` and `1` on `L`. -/
theorem partialZero_eq_patternCoeff [DecidableEq σ] {K L : Finset σ} (_hdisj : Disjoint K L)
    {p : MvPolynomial σ R} (hp : IsMultilinear p) :
    partialZero L K p =
      patternCoeff (J := K ∪ L) (fun j => if j.1 ∈ L then 1 else 0) p := by
  classical
  ext m
  rw [partialZero, LinearMap.coe_comp, Function.comp_apply, AlgHom.coe_toLinearMap,
    coeff_zeroSub, coeff_pderivFinset_of_isMultilinear L hp, coeff_patternCoeff]
  have hsum :
      (∑ j : ↥(K ∪ L), Finsupp.single j.1 (if j.1 ∈ L then 1 else 0)) =
        ∑ j ∈ L, Finsupp.single j 1 := by
    ext x
    change Finsupp.applyAddHom x _ = Finsupp.applyAddHom x _
    simp only [map_sum, Finsupp.applyAddHom_apply, Finsupp.single_apply]
    by_cases hxL : x ∈ L
    · have hxKL : x ∈ K ∪ L := Finset.mem_union_right K hxL
      rw [Finset.sum_eq_single ⟨x, hxKL⟩, Finset.sum_eq_single x]
      · simp [hxL]
      · intro j _ hj; simp [hj]
      · intro h; exact absurd hxL h
      · intro j _ hj
        have : j.1 ≠ x := fun h => hj (Subtype.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
      · intro j hj
        have : j ≠ x := fun h => hxL (h ▸ hj)
        simp [this]
      · intro j _
        by_cases hj : j.1 = x
        · subst hj; simp [hxL]
        · simp [hj]
  rw [hsum]
  by_cases hK : ∀ j ∈ K, m j = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hK)]
    by_cases hL : ∀ j ∈ L, m j = 0
    · have hKL : ∀ j ∈ K ∪ L, m j = 0 := fun j hj => (Finset.mem_union.mp hj).elim (hK j) (hL j)
      rw [ite_eq_left_of_eq_true _ _ (eq_true hL), ite_eq_left_of_eq_true _ _ (eq_true hKL)]
    · have hKL : ¬ ∀ j ∈ K ∪ L, m j = 0 := fun h => hL fun j hj => h j (Finset.mem_union_right K hj)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hL), ite_eq_right_of_eq_false _ _ (eq_false hKL)]
  · have hKL : ¬ ∀ j ∈ K ∪ L, m j = 0 := fun h => hK fun j hj => h j (Finset.mem_union_left L hj)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hK), ite_eq_right_of_eq_false _ _ (eq_false hKL)]

/-- For a multilinear polynomial `p` and any `K, L` (possibly overlapping!), any pattern `d*` on
`K ∪ L` with `d* j = 0` on `K \ L` and `d* j = 1` on `L \ K` is automatically `(K, L)`-extremal
in `p` (`s.test.tex` L133-141, `s.constant-width-roabp.tex` L458). -/
theorem isExtremal_of_isMultilinear [DecidableEq σ] {K L : Finset σ} {p : MvPolynomial σ R}
    (hp : IsMultilinear p) {dStar : DegreePattern (K ∪ L)}
    (hK : ∀ (j : σ) (hj : j ∈ K), j ∉ L → dStar ⟨j, Finset.mem_union_left L hj⟩ = 0)
    (hL : ∀ (j : σ) (hj : j ∈ L), j ∉ K → dStar ⟨j, Finset.mem_union_right K hj⟩ = 1) :
    IsExtremal K L p dStar := by
  rintro d ⟨m, hm, hmatch⟩ hle hge
  ext ⟨j, hj⟩
  have hmle : m j ≤ 1 := isMultilinear_iff_support.mp hp m hm j
  rcases Finset.mem_union.mp hj with hjK | hjL
  · by_cases hjL : j ∈ L
    · have h1 := hle j hjK
      have h2 := hge j hjL
      exact le_antisymm h1 h2
    · have h1 := hle j hjK
      rw [hK j hjK hjL] at h1 ⊢
      omega
  · by_cases hjK : j ∈ K
    · have h1 := hle j hjK
      have h2 := hge j hjL
      exact le_antisymm h1 h2
    · have h2 := hge j hjL
      rw [hL j hjL hjK] at h2 ⊢
      have hdj : d ⟨j, Finset.mem_union_right K hjL⟩ = m j := (hmatch ⟨j, _⟩).symm
      omega

/-- The Zoom Lemma base evaluation point (`eq.multi-zsub-deriv.sub` with `z = 1`):
`x_i ↦ (∏_{j ∈ K \ L} (a_i - a_j)) / (∏_{j ∈ L \ K} (a_i - a_j))`. -/
@[expose]
def rfeTestPoint {F : Type*} [Field F] {n : ℕ} (a : Fin n → F) (K L : Finset (Fin n)) :
    Fin n → F :=
  fun i => (∏ j ∈ K \ L, (a i - a j)) / (∏ j ∈ L \ K, (a i - a j))

/-- Coordinate formula for `rfeTestPoint`. -/
theorem rfeTestPoint_apply {F : Type*} [Field F] {n : ℕ} (a : Fin n → F)
    (K L : Finset (Fin n)) (i : Fin n) :
    rfeTestPoint a K L i = (∏ j ∈ K \ L, (a i - a j)) / (∏ j ∈ L \ K, (a i - a j)) := rfl

/-- For injective `a` and `i ∉ K ∪ L`, `rfeTestPoint a K L i ≠ 0`. -/
theorem rfeTestPoint_ne_zero {F : Type*} [Field F] {n : ℕ} {a : Fin n → F}
    (ha : Function.Injective a) (K L : Finset (Fin n)) {i : Fin n} (hi : i ∉ K ∪ L) :
    rfeTestPoint a K L i ≠ 0 := by
  have hiK : i ∉ K := fun h => hi (Finset.mem_union_left L h)
  have hiL : i ∉ L := fun h => hi (Finset.mem_union_right K h)
  refine div_ne_zero ?_ ?_
  · refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    exact sub_ne_zero.mpr fun heq => hiK (ha heq ▸ (Finset.mem_sdiff.mp hj).1)
  · refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    exact sub_ne_zero.mpr fun heq => hiL (ha heq ▸ (Finset.mem_sdiff.mp hj).1)

end DegreePatterns

section CompatHelpers

/-- Evaluation of a finite sum of `Finsupp`s at a coordinate equals the sum of evaluations. -/
theorem finsupp_finset_sum_apply {α ι M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  change Finsupp.applyAddHom a (∑ i ∈ s, f i) = _
  rw [map_sum]
  rfl

/-- Every coordinate exponent of a monomial `m : σ →₀ ℕ` is bounded by `m.degree`. -/
theorem finsupp_le_degree {σ : Type*} (m : σ →₀ ℕ) (i : σ) : m i ≤ m.degree := by
  change m i ≤ m.sum fun _ k => k
  by_cases hi : i ∈ m.support
  · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
  · simp [Finsupp.notMem_support_iff.mp hi]

/-- Coefficient of a sum of multivariate polynomials. -/
theorem mvCoeff_add {σ R : Type*} [CommSemiring R] (p q : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (p + q).coeff m = p.coeff m + q.coeff m := by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

/-- Coefficient of the zero multivariate polynomial. -/
theorem mvCoeff_zero {σ R : Type*} [CommSemiring R] (m : σ →₀ ℕ) :
    (0 : MvPolynomial σ R).coeff m = 0 := by
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]

end CompatHelpers

end Papers.arxiv_2211_01062
