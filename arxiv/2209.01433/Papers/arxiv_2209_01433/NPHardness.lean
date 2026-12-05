module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andres Gomez, Weijun Xie, "A note on
   quadratic constraints with indicator variables: Convex hull description and perspective
   relaxation", arXiv:2209.01433, https://arxiv.org/abs/2209.01433. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.CookLevin.Reduction
public import Papers.arxiv_2209_01433.Projection

import PaperLib.Computability.Complexity.BinaryNat
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Section 2: Fixed-$z$ Lagrangian Duality, NP-Hardness, and Remark 1

Formalizes Section 2 of Gómez and Xie (`arXiv:2209.01433`), proving Lagrangian strong duality for
the fixed-$\bm{z}$ continuous subproblem `\eqref{eq:optDiagFixed}`, NP-hardness of Problem
`\eqref{eq:optDiag}` even for $Z = \{0, 1\}^n$ (Proposition 1) via a polynomial-time Karp
reduction from positive Partition, and the sorting optimality, sparse unit ball convex hull
identity $\mathrm{conv}(Y) = \mathrm{proj}_{\bm{x}}(R_{\mathrm{persp}})$, and non-ideality
counterexample for $\bm{c} \neq \bm{0}$ (Remark 1). All proofs use standard Lean axioms only.

## Main declarations

- **Indicator vectors and fixed-$z$ Lagrangian strong duality (`\eqref{eq:optDiagFixed}`)**:
  `indicatorVec`, `optDiagFixedLagrangian`, `optDiagFixedDual`,
  `isLeast_optDiagFixedLagrangian_of_pos`, `isGreatest_optDiagFixedDual`.
- **Decision problem, Karp reduction, and Proposition 1 (`prop:NP`)**:
  `OptDiagInstance`, `vecOfIntList`, `encodeInt`, `encodeIntList`, `encodeOptDiagInstance`,
  `encodeOptDiagInstance_injective`, `optDiagLanguage`, `mem_optDiagLanguage_iff_discrete`,
  `partitionToOptDiag`, `partitionToOptDiag_mem_iff`,
  `polyTimeManyOneReducible_posPartition_optDiag`, `prop_np_hard`,
  `optDiagLanguage_witness_separation`.
- **Remark 1 (`rem:polySolvable`)**:
  `topKSet`, `largestKSum_onesVec_eq_topKSet`, `isLeast_discreteObj_zero_cardEq`,
  `sparseUnitBall`, `convexHull_sparseUnitBall_eq_proj_perspRelax`,
  `remark_polySolvable_not_ideal_for_nonzero_c`.

## Source correspondence

- `main.tex` (`arXiv:2209.01433`):
  Section 2 (lines 92–140): `\eqref{eq:optDiag}`, Proposition 1 (`prop:NP`),
  `\eqref{eq:optDiagFixed}`, `\eqref{eq:discrete}`, and Remark 1 (`rem:polySolvable`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_01433

open Computability
open scoped InnerProductSpace BigOperators

/-! ### Section 2.1: Indicator vectors and fixed-$z$ Lagrangian strong duality -/

/-- Binary indicator vector $\mathbf{1}_S \in \{0, 1\}^n$ of a finite subset
$S \subseteq \mathrm{Fin}\,n$. -/
noncomputable def indicatorVec {n : ℕ} (S : Finset (Fin n)) : Euc n :=
  WithLp.toLp 2 (fun i : Fin n ↦ if i ∈ S then (1 : ℝ) else 0)

lemma indicatorVec_def {n : ℕ} (S : Finset (Fin n)) :
    indicatorVec S = WithLp.toLp 2 (fun i : Fin n ↦ if i ∈ S then (1 : ℝ) else 0) := by rfl

@[simp, grind =]
lemma indicatorVec_apply {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    indicatorVec S i = if i ∈ S then 1 else 0 := by rfl

/-- Every indicator vector lies in the binary hypercube $\{0, 1\}^n$. -/
theorem indicatorVec_mem_binaryCube {n : ℕ} (S : Finset (Fin n)) :
    indicatorVec S ∈ binaryCube n := by
  rw [mem_binaryCube_iff]
  intro i
  by_cases hi : i ∈ S <;> simp [hi]

/-- Evaluation of `discreteObj` on an indicator vector $\mathbf{1}_S$. -/
theorem discreteObj_indicatorVec {n : ℕ} (a c : Euc n) (S : Finset (Fin n)) :
    discreteObj a c (indicatorVec S) =
      ∑ i ∈ S, c i - Real.sqrt (∑ i ∈ S, (a i) ^ 2) := by
  rw [discreteObj_def]
  congr 1
  · simp [indicatorVec_apply]
  · congr 1; simp [indicatorVec_apply]

/-- Lagrangian function of the fixed-$\bm{z}$ subproblem `\eqref{eq:optDiagFixed}`
(`main.tex` line 119). -/
noncomputable def optDiagFixedLagrangian {n : ℕ} (a c : Euc n) (S : Finset (Fin n))
    (lam : ℝ) (x : Euc n) : ℝ :=
  ∑ i ∈ S, c i + ∑ i ∈ S, a i * x i + lam * ∑ i ∈ S, (x i) ^ 2 - lam

lemma optDiagFixedLagrangian_def {n : ℕ} (a c : Euc n) (S : Finset (Fin n))
    (lam : ℝ) (x : Euc n) :
    optDiagFixedLagrangian a c S lam x =
      ∑ i ∈ S, c i + ∑ i ∈ S, a i * x i + lam * ∑ i ∈ S, (x i) ^ 2 - lam := by rfl

/-- Extended-real Lagrangian dual objective of `\eqref{eq:optDiagFixed}` (`main.tex` line 120)
under the paper's extended division convention (`extDiv`). -/
noncomputable def optDiagFixedDual {n : ℕ} (a c : Euc n) (S : Finset (Fin n)) (lam : ℝ) : EReal :=
  ((∑ i ∈ S, c i : ℝ) : EReal) - extDiv (∑ i ∈ S, (a i) ^ 2) (4 * lam) - (lam : EReal)

lemma optDiagFixedDual_def {n : ℕ} (a c : Euc n) (S : Finset (Fin n)) (lam : ℝ) :
    optDiagFixedDual a c S lam =
      ((∑ i ∈ S, c i : ℝ) : EReal) - extDiv (∑ i ∈ S, (a i) ^ 2) (4 * lam) - (lam : EReal) := by
  rfl

/-- Inner minimization of the fixed-$\bm{z}$ Lagrangian (`main.tex` line 120): for any
$\lambda > 0$, $L_S(\cdot, \lambda)$ attains its global minimum at $x_i^* = -a_i / (2\lambda)$
($i \in S$) with value $\sum_{i \in S} c_i - \frac{1}{4\lambda}\sum_{i \in S} a_i^2 - \lambda$. -/
theorem isLeast_optDiagFixedLagrangian_of_pos {n : ℕ} (a c : Euc n) (S : Finset (Fin n))
    {lam : ℝ} (hlam : 0 < lam) :
    IsLeast (Set.range (optDiagFixedLagrangian a c S lam))
      (∑ i ∈ S, c i - (∑ i ∈ S, (a i) ^ 2) / (4 * lam) - lam) ∧
    (((∑ i ∈ S, c i - (∑ i ∈ S, (a i) ^ 2) / (4 * lam) - lam : ℝ) : EReal) =
      optDiagFixedDual a c S lam) := by
  have hlam0 : lam ≠ 0 := ne_of_gt hlam
  have h4lam : 4 * lam ≠ 0 := mul_ne_zero (by norm_num) hlam0
  have hsq_id : ∀ x : Euc n,
      optDiagFixedLagrangian a c S lam x -
        (∑ i ∈ S, c i - (∑ i ∈ S, (a i) ^ 2) / (4 * lam) - lam) =
        lam * ∑ i ∈ S, (x i + a i / (2 * lam)) ^ 2 := by
    intro x
    have h1 : ∀ i ∈ S,
        lam * (x i + a i / (2 * lam)) ^ 2 =
          a i * x i + lam * (x i) ^ 2 + (a i) ^ 2 / (4 * lam) := fun i _ ↦ by
      field_simp [hlam0]; ring
    have hsum : lam * ∑ i ∈ S, (x i + a i / (2 * lam)) ^ 2 =
        ∑ i ∈ S, a i * x i + lam * ∑ i ∈ S, (x i) ^ 2 + (∑ i ∈ S, (a i) ^ 2) / (4 * lam) := by
      rw [Finset.mul_sum, Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.sum_div]
    rw [optDiagFixedLagrangian_def]; linarith
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · let xStar : Euc n := WithLp.toLp 2 (fun i : Fin n ↦ if i ∈ S then -(a i / (2 * lam)) else 0)
    refine ⟨xStar, ?_⟩
    have hzero := hsq_id xStar
    have hsum0 : ∑ i ∈ S, (xStar i + a i / (2 * lam)) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        change ((if i ∈ S then -(a i / (2 * lam)) else 0) + a i / (2 * lam)) ^ 2 = 0; simp [hi]
    rw [hsum0, mul_zero] at hzero; linarith
  · rintro _ ⟨x, rfl⟩
    have hnn : 0 ≤ lam * ∑ i ∈ S, (x i + a i / (2 * lam)) ^ 2 :=
      mul_nonneg hlam.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith [hsq_id x]
  · rw [optDiagFixedDual_def, extDiv_of_ne_zero _ h4lam, ← EReal.coe_sub, ← EReal.coe_sub]

/-- Lagrangian strong duality for `\eqref{eq:optDiagFixed}` (`main.tex` lines 117–122):
the dual maximum over $\lambda \ge 0$ is attained at
$\lambda^* = \frac{1}{2}\sqrt{\sum_{i \in S} a_i^2}$ and equals
$\sum_{i \in S} c_i - \sqrt{\sum_{i \in S} a_i^2} = \mathrm{discreteObj}(\bm{a}, \bm{c},
\mathbf{1}_S)$. -/
theorem isGreatest_optDiagFixedDual {n : ℕ} (a c : Euc n) (S : Finset (Fin n)) :
    IsGreatest (optDiagFixedDual a c S '' Set.Ici (0 : ℝ))
      ((discreteObj a c (indicatorVec S) : ℝ) : EReal) := by
  rw [discreteObj_indicatorVec]
  set A : ℝ := ∑ i ∈ S, (a i) ^ 2 with hA_def
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  set s : ℝ := Real.sqrt A with hs_def
  have hs : 0 ≤ s := Real.sqrt_nonneg A
  have hs2 : s ^ 2 = A := Real.sq_sqrt hA
  refine ⟨⟨(1 / 2) * s, Set.mem_Ici.mpr (by positivity), ?_⟩, ?_⟩
  · rw [optDiagFixedDual_def, ← hA_def]
    rcases hs.eq_or_lt with hs0 | hspos
    · have hA0 : A = 0 := by rw [← hs2, ← hs0]; norm_num
      simp [← hs0, hA0]
    · have h4 : 4 * ((1 / 2) * s) ≠ 0 := by positivity
      rw [extDiv_of_ne_zero _ h4, ← EReal.coe_sub, ← EReal.coe_sub]
      congr 1; rw [← hs2]; field_simp [ne_of_gt hspos]; ring
  · rintro _ ⟨lam, hlam, rfl⟩
    rw [optDiagFixedDual_def, ← hA_def]
    rcases (Set.mem_Ici.mp hlam).eq_or_lt with rfl | hlam_pos
    · rcases hA.eq_or_lt with hA0 | hA_pos
      · have hs0 : s = 0 := by rw [hs_def, ← hA0, Real.sqrt_zero]
        simp [← hA0, hs0]
      · rw [mul_zero, extDiv_of_pos_zero hA_pos]
        change ((∑ i ∈ S, c i : ℝ) : EReal) - ⊤ - (0 : EReal) ≤ _
        simp
    · have h4 : 4 * lam ≠ 0 := by positivity
      rw [extDiv_of_ne_zero _ h4, ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      have hdiff : A / (4 * lam) + lam - s = (2 * lam - s) ^ 2 / (4 * lam) := by
        rw [← hs2]; field_simp [ne_of_gt hlam_pos]; ring
      have hnn : 0 ≤ (2 * lam - s) ^ 2 / (4 * lam) := div_nonneg (sq_nonneg _) (by positivity)
      linarith

/-! ### Section 2.2: Decision problem, binary square root, and Proposition 1 (`prop:NP`) -/

/-- An integer-coefficient decision instance of Problem `\eqref{eq:optDiag}` over
$Z = \{0, 1\}^n$, asking whether there exists $(\bm{x}, \bm{z}) \in X(\{0, 1\}^n)$ with
$\bm{a}'\bm{x} + \bm{c}'\bm{z} \le \tau$. -/
structure OptDiagInstance where
  /-- Continuous objective coefficients $\bm{a} \in \mathbb{Z}^n$. -/
  a : List ℤ
  /-- Indicator objective coefficients $\bm{c} \in \mathbb{Z}^n$. -/
  c : List ℤ
  /-- Decision threshold $\tau \in \mathbb{Z}$. -/
  tau : ℤ
  /-- Dimension compatibility $|\bm{a}| = |\bm{c}|$. -/
  len_eq : a.length = c.length

/-- Real Euclidean vector associated with an integer list `l : List ℤ`. -/
noncomputable def vecOfIntList (l : List ℤ) : Euc l.length :=
  WithLp.toLp 2 (fun i : Fin l.length ↦ (l[i] : ℝ))

lemma vecOfIntList_def (l : List ℤ) :
    vecOfIntList l = WithLp.toLp 2 (fun i : Fin l.length ↦ (l[i] : ℝ)) := by rfl

@[simp, grind =]
lemma vecOfIntList_apply (l : List ℤ) (i : Fin l.length) :
    vecOfIntList l i = (l[i] : ℝ) := by rfl

/-- Sign-magnitude binary encoding of an integer $z \in \mathbb{Z}$. -/
def encodeInt (z : ℤ) : List (Bool ⊕ Bool) :=
  encodeProdList encodeBool encodeBinaryNat (decide (z < 0), z.natAbs)

lemma encodeInt_def (z : ℤ) :
    encodeInt z = encodeProdList encodeBool encodeBinaryNat (decide (z < 0), z.natAbs) := by rfl

/-- Binary encoding of a list of integers via its magnitude and sign-bit lists. -/
def encodeIntList (xs : List ℤ) : List (Bool ⊕ Bool) :=
  encodeProdList encodeBinaryNatList encodeBinaryNatList
    (xs.map Int.natAbs, xs.map fun z ↦ if z < 0 then 1 else 0)

lemma encodeIntList_def (xs : List ℤ) :
    encodeIntList xs =
      encodeProdList encodeBinaryNatList encodeBinaryNatList
        (xs.map Int.natAbs, xs.map fun z ↦ if z < 0 then 1 else 0) := by rfl

/-- Canonical binary encoding of an `OptDiagInstance`. -/
def encodeOptDiagInstance (inst : OptDiagInstance) :
    List (((Bool ⊕ Bool) ⊕ (Bool ⊕ Bool)) ⊕ (Bool ⊕ Bool)) :=
  encodeProdList (encodeProdList encodeIntList encodeIntList) encodeInt
    ((inst.a, inst.c), inst.tau)

lemma encodeOptDiagInstance_def (inst : OptDiagInstance) :
    encodeOptDiagInstance inst =
      encodeProdList (encodeProdList encodeIntList encodeIntList) encodeInt
        ((inst.a, inst.c), inst.tau) := by rfl

private lemma encodeProdList_inj {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    (ha : Function.Injective ea) (hb : Function.Injective eb) :
    Function.Injective (encodeProdList ea eb) := by
  intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  rw [encodeProdList_apply, encodeProdList_apply] at h
  have h1 : ea a₁ = ea a₂ := by
    have := congrArg (List.filterMap fun s : αΓ ⊕ βΓ ↦
      match s with | Sum.inl x => some x | Sum.inr _ => none) h
    simpa [List.filterMap_append, List.filterMap_map] using this
  have h2 : eb b₁ = eb b₂ := by
    have := congrArg (List.filterMap fun s : αΓ ⊕ βΓ ↦
      match s with | Sum.inl _ => none | Sum.inr y => some y) h
    simpa [List.filterMap_append, List.filterMap_map] using this
  exact Prod.ext (ha h1) (hb h2)

/-- `encodeOptDiagInstance` is injective. -/
theorem encodeOptDiagInstance_injective : Function.Injective encodeOptDiagInstance := by
  have hbool : Function.Injective encodeBool := fun b₁ b₂ h ↦ by
    cases b₁ <;> cases b₂ <;> simp [encodeBool] at h ⊢
  have hnat : Function.Injective encodeBinaryNat := fun m n h ↦ by
    have := congrArg natOfBits h; simpa [natOfBits_encodeBinaryNat] using this
  have hint : Function.Injective encodeInt := fun x y h ↦ by
    have hp := encodeProdList_inj hbool hnat h
    have hs : (x < 0) ↔ (y < 0) := by
      have := congrArg Prod.fst hp; simpa [decide_eq_decide] using this
    have ha : x.natAbs = y.natAbs := congrArg Prod.snd hp
    omega
  have hlist : Function.Injective encodeIntList := fun xs ys h ↦ by
    have hp := encodeProdList_inj encodeBinaryNatList_injective encodeBinaryNatList_injective h
    have habs : xs.map Int.natAbs = ys.map Int.natAbs := congrArg Prod.fst hp
    have hsgn : (xs.map fun z ↦ if z < 0 then (1 : ℕ) else 0) =
        (ys.map fun z ↦ if z < 0 then (1 : ℕ) else 0) := congrArg Prod.snd hp
    have hlen : xs.length = ys.length := by simpa using congrArg List.length habs
    refine List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_
    have hi_abs : (xs[i]'hi₁).natAbs = (ys[i]'hi₂).natAbs := by
      have h1 := congrArg (fun l : List ℕ ↦ l[i]?) habs
      simpa only [List.getElem?_map, List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂,
        Option.map_some, Option.some.injEq] using h1
    have hi_sgn : (if xs[i]'hi₁ < 0 then (1 : ℕ) else 0) =
        (if ys[i]'hi₂ < 0 then (1 : ℕ) else 0) := by
      have h1 := congrArg (fun l : List ℕ ↦ l[i]?) hsgn
      simpa only [List.getElem?_map, List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂,
        Option.map_some, Option.some.injEq] using h1
    by_cases hx : xs[i]'hi₁ < 0 <;> by_cases hy : ys[i]'hi₂ < 0 <;>
      simp [hx, hy] at hi_sgn <;> omega
  intro ⟨a₁, c₁, tau₁, _⟩ ⟨a₂, c₂, tau₂, _⟩ h
  have hp := encodeProdList_inj (encodeProdList_inj hlist hlist) hint h
  dsimp only [Prod.mk.injEq] at hp
  rcases hp with ⟨⟨rfl, rfl⟩, rfl⟩; rfl

/-- Decision language of Problem `\eqref{eq:optDiag}` with $Z = \{0, 1\}^n$. -/
def optDiagLanguage : Set OptDiagInstance :=
  {inst | ∃ x z : Euc inst.a.length,
    (x, z) ∈ indicatorQuadSet (binaryCube inst.a.length) ∧
    linObj (vecOfIntList inst.a) (inst.len_eq ▸ vecOfIntList inst.c) (x, z) ≤ (inst.tau : ℝ)}

lemma optDiagLanguage_def :
    optDiagLanguage =
      {inst : OptDiagInstance | ∃ x z : Euc inst.a.length,
        (x, z) ∈ indicatorQuadSet (binaryCube inst.a.length) ∧
        linObj (vecOfIntList inst.a) (inst.len_eq ▸ vecOfIntList inst.c) (x, z) ≤
          (inst.tau : ℝ)} := by rfl

@[simp, grind =]
lemma mem_optDiagLanguage_iff (inst : OptDiagInstance) :
    inst ∈ optDiagLanguage ↔
      ∃ x z : Euc inst.a.length,
        (x, z) ∈ indicatorQuadSet (binaryCube inst.a.length) ∧
        linObj (vecOfIntList inst.a) (inst.len_eq ▸ vecOfIntList inst.c) (x, z) ≤
          (inst.tau : ℝ) := by rfl

/-- Reduction of `optDiagLanguage` membership to the discrete objective `\eqref{eq:discrete}`
(`main.tex` lines 125–128). -/
theorem mem_optDiagLanguage_iff_discrete (inst : OptDiagInstance) :
    inst ∈ optDiagLanguage ↔
      ∃ z ∈ binaryCube inst.a.length,
        discreteObj (vecOfIntList inst.a) (inst.len_eq ▸ vecOfIntList inst.c) z ≤
          (inst.tau : ℝ) := by
  constructor
  · rintro ⟨x, z, hxz, hle⟩
    exact ⟨z, (mem_indicatorQuadSet_iff.mp hxz).1,
      (discreteObj_le_linObj_of_mem_indicatorQuadSet (subset_refl _) _ _ hxz).trans hle⟩
  · rintro ⟨z, hz, hle⟩
    have hopt := optContinuousVec_mem_and_obj_binary (subset_refl _) (vecOfIntList inst.a)
      (inst.len_eq ▸ vecOfIntList inst.c) hz
    exact ⟨optContinuousVec (vecOfIntList inst.a) z, z, hopt.1, hopt.2.le.trans hle⟩

private lemma vecOfIntList_cast_apply {n : ℕ} {l : List ℤ} (h : n = l.length) (i : Fin n) :
    (h ▸ vecOfIntList l : Euc n) i = (l[i.1]'(h ▸ i.2) : ℝ) := by
  subst h; rfl

/-- Explicit Karp reduction mapping a positive Partition list `w : List ℕ` to an instance of
Problem `\eqref{eq:optDiag}` over $Z = \{0, 1\}^n$ (`main.tex` line 129). -/
def partitionToOptDiag (w : List ℕ) : OptDiagInstance :=
  if 2 ≤ w.length ∧ (∀ d ∈ w, 1 ≤ d) ∧ w.sum % 2 = 0 then
    let n := w.length
    let H := w.sum / 2
    let M := 100 * (n + 1) * H
    { a := (List.range n).map fun i ↦ (Nat.sqrt (4 * M ^ 2 * H * w.getD i 0) : ℤ)
      c := (List.range n).map fun i ↦ ((M * w.getD i 0 : ℕ) : ℤ)
      tau := -((M * H - 4 * n : ℕ) : ℤ)
      len_eq := by simp }
  else
    { a := [], c := [], tau := -1, len_eq := rfl }

lemma partitionToOptDiag_def (w : List ℕ) :
    partitionToOptDiag w =
      if 2 ≤ w.length ∧ (∀ d ∈ w, 1 ≤ d) ∧ w.sum % 2 = 0 then
        let n := w.length
        let H := w.sum / 2
        let M := 100 * (n + 1) * H
        { a := (List.range n).map fun i ↦ (Nat.sqrt (4 * M ^ 2 * H * w.getD i 0) : ℤ)
          c := (List.range n).map fun i ↦ ((M * w.getD i 0 : ℕ) : ℤ)
          tau := -((M * H - 4 * n : ℕ) : ℤ)
          len_eq := by simp }
      else
        { a := [], c := [], tau := -1, len_eq := rfl } := by rfl

private lemma list_sum_eq_fin_sum (w : List ℕ) : w.sum = ∑ i : Fin w.length, w[i] := by
  induction w with
  | nil => simp
  | cons x xs ih => rw [List.sum_cons, ih]; simp [Fin.sum_univ_succ]

private lemma sum_ge_length_of_pos {w : List ℕ} (hpos : ∀ d ∈ w, 1 ≤ d) : w.length ≤ w.sum := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    have hx := hpos x (List.mem_cons_self ..)
    have hxs := ih fun d hd ↦ hpos d (List.mem_cons_of_mem _ hd)
    simp only [List.length_cons, List.sum_cons]; omega

private lemma mem_partitionLanguage_iff_exists_finset_sum (w : List ℕ) (heven : w.sum % 2 = 0) :
    w ∈ partitionLanguage ↔ ∃ S : Finset (Fin w.length), ∑ i ∈ S, w[i] = w.sum / 2 := by
  rw [mem_partitionLanguage_iff_twoWayPartitionImb_eq_zero, Finset.twoWayPartitionImb_eq_zero_iff]
  constructor
  · rintro ⟨S, hS⟩
    have hSN : ∑ i ∈ S, w[i] = ∑ i ∈ Sᶜ, w[i] := by exact_mod_cast hS
    have htot : ∑ i ∈ S, w[i] + ∑ i ∈ Sᶜ, w[i] = w.sum := by
      rw [Finset.sum_add_sum_compl, list_sum_eq_fin_sum]
    exact ⟨S, by omega⟩
  · rintro ⟨S, hS⟩
    have htot : ∑ i ∈ S, w[i] + ∑ i ∈ Sᶜ, w[i] = w.sum := by
      rw [Finset.sum_add_sum_compl, list_sum_eq_fin_sum]
    exact ⟨S, by exact_mod_cast (by omega : ∑ i ∈ S, w[i] = ∑ i ∈ Sᶜ, w[i])⟩

/-- Correctness of the Karp reduction `partitionToOptDiag`: `partitionToOptDiag w` is a YES
instance of `optDiagLanguage` if and only if `w ∈ posPartitionLanguage`. -/
theorem partitionToOptDiag_mem_iff (w : List ℕ) :
    partitionToOptDiag w ∈ optDiagLanguage ↔ w ∈ posPartitionLanguage := by
  by_cases hcond : 2 ≤ w.length ∧ (∀ d ∈ w, 1 ≤ d) ∧ w.sum % 2 = 0
  · rcases hcond with ⟨hlen, hpos, heven⟩
    have hW_ge : 2 ≤ w.sum := hlen.trans (sum_ge_length_of_pos hpos)
    let H := w.sum / 2
    let M := 100 * (w.length + 1) * H
    have hH : 1 ≤ H := by omega
    have h2H : 2 * H = w.sum := by omega
    have hMH_gt : 4 * w.length < M * H := by
      have h1 : 100 * (w.length + 1) ≤ M := by dsimp only [M]; nlinarith
      nlinarith
    have htau_cast : ((-((M * H - 4 * w.length : ℕ) : ℤ) : ℤ) : ℝ) =
        4 * (w.length : ℝ) - (M : ℝ) * (H : ℝ) := by
      push_cast [Nat.cast_sub (le_of_lt hMH_gt)]; ring
    let aL : List ℤ := (List.range w.length).map fun i ↦
      (Nat.sqrt (4 * M ^ 2 * H * w.getD i 0) : ℤ)
    let cL : List ℤ := (List.range w.length).map fun i ↦ ((M * w.getD i 0 : ℕ) : ℤ)
    have haL_len : aL.length = w.length := by simp [aL]
    have hac_len : aL.length = cL.length := by simp [aL, cL]
    have hinst : partitionToOptDiag w =
        { a := aL, c := cL, tau := -((M * H - 4 * w.length : ℕ) : ℤ), len_eq := hac_len } := by
      rw [partitionToOptDiag_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hlen, hpos, heven⟩ h]
    rw [hinst, mem_optDiagLanguage_iff_discrete, mem_posPartitionLanguage_iff,
      mem_partitionLanguage_iff_exists_finset_sum w heven]
    have hcast_a : ∀ i : Fin aL.length,
        vecOfIntList aL i = (Nat.sqrt (4 * M ^ 2 * H * w[i.1]'(by omega)) : ℝ) := fun i ↦ by
      have hi : i.1 < w.length := by omega
      simp [vecOfIntList_apply, aL, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    have hcast_c : ∀ i : Fin aL.length,
        (hac_len ▸ vecOfIntList cL : Euc aL.length) i = (M : ℝ) * (w[i.1]'(by omega) : ℝ) :=
      fun i ↦ by
        have hi : i.1 < w.length := by omega
        rw [vecOfIntList_cast_apply hac_len]
        simp [cL, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    refine ⟨fun ⟨z, hz, hle⟩ ↦ ⟨hlen, hpos, ?_⟩, fun ⟨_, _, S, hS⟩ ↦ ?_⟩
    · let e : Fin w.length ≃ Fin aL.length := finCongr haL_len.symm
      let S : Finset (Fin w.length) := Finset.univ.filter fun i ↦ z (e i) = 1
      let t : ℕ := ∑ i ∈ S, w[i]
      have ht_le : t ≤ 2 * H := by
        calc t ≤ ∑ i : Fin w.length, w[i] :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
          _ = 2 * H := by rw [← list_sum_eq_fin_sum, h2H]
      have hc_sum : ∑ i : Fin aL.length,
          (hac_len ▸ vecOfIntList cL : Euc aL.length) i * z i = (M : ℝ) * (t : ℝ) := by
        rw [← Equiv.sum_comp e]
        have hterm : ∀ i : Fin w.length,
            (hac_len ▸ vecOfIntList cL : Euc aL.length) (e i) * z (e i) =
              if i ∈ S then (M : ℝ) * (w[i] : ℝ) else 0 := fun i ↦ by
          rw [hcast_c]
          rcases mem_binaryCube_iff.mp hz (e i) with h | h
          · simp [S, h]
          · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, h, mul_one, ↓reduceIte]
            rfl
        simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
        push_cast [t]; rfl
      have ha_sum_le : ∑ i : Fin aL.length, (vecOfIntList aL i) ^ 2 * z i ≤
          4 * (M : ℝ) ^ 2 * (H : ℝ) * (t : ℝ) := by
        rw [← Equiv.sum_comp e]
        have hterm : ∀ i : Fin w.length,
            (vecOfIntList aL (e i)) ^ 2 * z (e i) ≤
              if i ∈ S then 4 * (M : ℝ) ^ 2 * (H : ℝ) * (w[i] : ℝ) else 0 := fun i ↦ by
          rw [hcast_a]
          rcases mem_binaryCube_iff.mp hz (e i) with h | h
          · simp [S, h]
          · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, h, mul_one, ↓reduceIte]
            have hsq : (Nat.sqrt (4 * M ^ 2 * H * w[i])) ^ 2 ≤ 4 * M ^ 2 * H * w[i] := by
              rw [sq]; exact Nat.sqrt_le _
            exact_mod_cast hsq
        calc ∑ i : Fin w.length, (vecOfIntList aL (e i)) ^ 2 * z (e i)
            ≤ ∑ i : Fin w.length,
                if i ∈ S then 4 * (M : ℝ) ^ 2 * (H : ℝ) * (w[i] : ℝ) else 0 :=
              Finset.sum_le_sum fun i _ ↦ hterm i
          _ = 4 * (M : ℝ) ^ 2 * (H : ℝ) * (t : ℝ) := by
              simp [Finset.sum_ite_mem, ← Finset.mul_sum, t]
      have hsqrt_le : Real.sqrt (∑ i : Fin aL.length, (vecOfIntList aL i) ^ 2 * z i) ≤
          2 * (M : ℝ) * Real.sqrt ((H : ℝ) * (t : ℝ)) := by
        calc Real.sqrt (∑ i : Fin aL.length, (vecOfIntList aL i) ^ 2 * z i)
            ≤ Real.sqrt (4 * (M : ℝ) ^ 2 * (H : ℝ) * (t : ℝ)) := Real.sqrt_le_sqrt ha_sum_le
          _ = Real.sqrt ((2 * (M : ℝ)) ^ 2 * ((H : ℝ) * (t : ℝ))) := by ring_nf
          _ = 2 * (M : ℝ) * Real.sqrt ((H : ℝ) * (t : ℝ)) := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      rw [discreteObj_def, hc_sum, htau_cast] at hle
      have hquad : (M : ℝ) * ((Real.sqrt t - Real.sqrt H) ^ 2 - (H : ℝ)) ≤
          4 * (w.length : ℝ) - (M : ℝ) * (H : ℝ) := by
        have hst : (Real.sqrt t - Real.sqrt H) ^ 2 - (H : ℝ) =
            (t : ℝ) - 2 * Real.sqrt ((H : ℝ) * (t : ℝ)) := by
          rw [sub_sq, Real.sq_sqrt (Nat.cast_nonneg t), Real.sq_sqrt (Nat.cast_nonneg H),
            Real.sqrt_mul (Nat.cast_nonneg H)]; ring
        rw [hst]; linarith
      refine ⟨S, ?_⟩
      by_contra hne
      have habs_ge : (1 : ℝ) ≤ |(t : ℝ) - (H : ℝ)| := by
        have h1 : (1 : ℤ) ≤ |(t : ℤ) - (H : ℤ)| := Int.one_le_abs (by omega)
        exact_mod_cast h1
      have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
      have hsH_pos : 0 < Real.sqrt (H : ℝ) := Real.sqrt_pos.mpr hH_pos
      have hsum_sqrt_lt : Real.sqrt (t : ℝ) + Real.sqrt (H : ℝ) < 3 * Real.sqrt (H : ℝ) := by
        have hst_le : Real.sqrt (t : ℝ) ≤ Real.sqrt 2 * Real.sqrt (H : ℝ) := by
          calc Real.sqrt (t : ℝ) ≤ Real.sqrt (2 * (H : ℝ)) :=
                Real.sqrt_le_sqrt (by exact_mod_cast ht_le)
            _ = Real.sqrt 2 * Real.sqrt (H : ℝ) := Real.sqrt_mul (by norm_num) _
        have hs2_lt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
        nlinarith
      have hdiff_abs : |(t : ℝ) - (H : ℝ)| =
          |Real.sqrt (t : ℝ) - Real.sqrt (H : ℝ)| * (Real.sqrt (t : ℝ) + Real.sqrt (H : ℝ)) := by
        rw [← abs_of_pos (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hsH_pos), ← abs_mul,
          mul_comm, ← sq_sub_sq, Real.sq_sqrt (Nat.cast_nonneg t), Real.sq_sqrt (Nat.cast_nonneg H)]
      have hne0 : 0 < |Real.sqrt (t : ℝ) - Real.sqrt (H : ℝ)| := by
        by_contra h; push Not at h
        have h0 : |Real.sqrt (t : ℝ) - Real.sqrt (H : ℝ)| = 0 := le_antisymm h (abs_nonneg _)
        rw [h0, zero_mul] at hdiff_abs; linarith
      have hdiff_gt : 1 / (3 * Real.sqrt (H : ℝ)) < |Real.sqrt (t : ℝ) - Real.sqrt (H : ℝ)| := by
        rw [div_lt_iff₀ (by positivity)]; nlinarith
      have hsq_gt : 1 / (9 * (H : ℝ)) < (Real.sqrt (t : ℝ) - Real.sqrt (H : ℝ)) ^ 2 := by
        have hsq := sq_lt_sq' (by linarith [show 0 < 1 / (3 * Real.sqrt (H : ℝ)) by positivity])
          hdiff_gt
        rw [sq_abs] at hsq
        have hden : (1 / (3 * Real.sqrt (H : ℝ))) ^ 2 = 1 / (9 * (H : ℝ)) := by
          rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hH_pos.le]; ring
        rwa [hden] at hsq
      have hM_val : (M : ℝ) = 100 * ((w.length : ℝ) + 1) * (H : ℝ) := by push_cast [M]; ring
      have hmul_gt : (M : ℝ) * (1 / (9 * (H : ℝ))) <
          (M : ℝ) * (Real.sqrt (t : ℝ) - Real.sqrt (H : ℝ)) ^ 2 :=
        mul_lt_mul_of_pos_left hsq_gt (by positivity)
      have hratio : (M : ℝ) * (1 / (9 * (H : ℝ))) = 100 * ((w.length : ℝ) + 1) / 9 := by
        rw [hM_val]; field_simp [ne_of_gt hH_pos]
      linarith
    · let S' : Finset (Fin aL.length) := S.map (finCongr haL_len.symm).toEmbedding
      refine ⟨indicatorVec S', indicatorVec_mem_binaryCube S', ?_⟩
      rw [discreteObj_indicatorVec, htau_cast]
      have hc_sum : ∑ i ∈ S', (hac_len ▸ vecOfIntList cL : Euc aL.length) i =
          (M : ℝ) * (H : ℝ) := by
        rw [Finset.sum_map]
        have hterm : ∀ i ∈ S,
            (hac_len ▸ vecOfIntList cL : Euc aL.length) ((finCongr haL_len.symm).toEmbedding i) =
              (M : ℝ) * (w[i] : ℝ) := fun i _ ↦ hcast_c (finCongr haL_len.symm i)
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
        have hS' : ∑ i ∈ S, (w[i] : ℝ) = (H : ℝ) := by exact_mod_cast hS
        rw [hS']
      have ha_lb : 4 * (M : ℝ) ^ 2 * (H : ℝ) ^ 2 - 6 * (w.length : ℝ) * (M : ℝ) * (H : ℝ) ≤
          ∑ i ∈ S', (vecOfIntList aL i) ^ 2 := by
        rw [Finset.sum_map]
        have hterm : ∀ i ∈ S,
            4 * (M : ℝ) ^ 2 * (H : ℝ) * (w[i] : ℝ) - 6 * (M : ℝ) * (H : ℝ) ≤
              (vecOfIntList aL ((finCongr haL_len.symm).toEmbedding i)) ^ 2 := fun i _ ↦ by
          rw [hcast_a]
          have hwi_le : w[i] ≤ 2 * H := by
            calc w[i] ≤ ∑ j : Fin w.length, w[j] :=
                  Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
              _ = 2 * H := by rw [← list_sum_eq_fin_sum, h2H]
          set q := Nat.sqrt (4 * M ^ 2 * H * w[i])
          have hq_lt : q < 3 * M * H := by
            rw [Nat.sqrt_lt']
            have hMpos : 0 < M := by dsimp only [M]; positivity
            have h1 : 4 * M ^ 2 * H * w[i] ≤ 8 * M ^ 2 * H ^ 2 :=
              (Nat.mul_le_mul_left _ hwi_le).trans_eq (by ring)
            have h2 : 8 * M ^ 2 * H ^ 2 < (3 * M * H) ^ 2 := by
              have hMH2 : 0 < M ^ 2 * H ^ 2 := by positivity
              have h3 : (3 * M * H) ^ 2 = 9 * (M ^ 2 * H ^ 2) := by ring
              have h8 : 8 * M ^ 2 * H ^ 2 = 8 * (M ^ 2 * H ^ 2) := by ring
              omega
            exact lt_of_le_of_lt h1 h2
          have hsucc : 4 * M ^ 2 * H * w[i] < (q + 1) * (q + 1) := Nat.lt_succ_sqrt _
          have hgapN : 4 * M ^ 2 * H * w[i] ≤ q ^ 2 + 6 * M * H := by
            have hq2 : (q + 1) * (q + 1) = q ^ 2 + 2 * q + 1 := by ring
            have h6 : 6 * M * H = 2 * (3 * M * H) := by ring
            omega
          have hgap : (4 * M ^ 2 * H * w[i] : ℝ) ≤ (q : ℝ) ^ 2 + 6 * (M : ℝ) * (H : ℝ) := by
            exact_mod_cast hgapN
          change 4 * (M : ℝ) ^ 2 * (H : ℝ) * (w[i] : ℝ) - 6 * (M : ℝ) * (H : ℝ) ≤ (q : ℝ) ^ 2
          linarith
        have hsum := Finset.sum_le_sum hterm
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum
        have hS' : ∑ i ∈ S, (w[i] : ℝ) = (H : ℝ) := by exact_mod_cast hS
        have hcard : (S.card : ℝ) ≤ (w.length : ℝ) := by
          exact_mod_cast (Finset.card_le_univ S |>.trans (by simp))
        have hMH_nn : 0 ≤ 6 * (M : ℝ) * (H : ℝ) := by positivity
        have hcard_mul : (S.card : ℝ) * (6 * (M : ℝ) * (H : ℝ)) ≤
            (w.length : ℝ) * (6 * (M : ℝ) * (H : ℝ)) := mul_le_mul_of_nonneg_right hcard hMH_nn
        rw [hS'] at hsum
        have h4 : 4 * (M : ℝ) ^ 2 * (H : ℝ) * (H : ℝ) = 4 * (M : ℝ) ^ 2 * (H : ℝ) ^ 2 := by ring
        have h6 : (w.length : ℝ) * (6 * (M : ℝ) * (H : ℝ)) =
            6 * (w.length : ℝ) * (M : ℝ) * (H : ℝ) := by ring
        linarith
      rw [hc_sum]
      generalize hB_def : (∑ i ∈ S', (vecOfIntList aL i) ^ 2) = B at ha_lb ⊢
      have hB_nn : 0 ≤ B := by rw [← hB_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have h2MH_pos : (0 : ℝ) < 2 * (M : ℝ) * (H : ℝ) := by
        have hMpos : 0 < M := by dsimp only [M]; positivity
        positivity
      have hdiff_le : 2 * (M : ℝ) * (H : ℝ) - Real.sqrt B ≤ 3 * (w.length : ℝ) := by
        by_cases hsign : 2 * (M : ℝ) * (H : ℝ) - Real.sqrt B ≤ 0
        · exact hsign.trans (by positivity)
        · push Not at hsign
          have hsq_diff : (2 * (M : ℝ) * (H : ℝ) - Real.sqrt B) *
              (2 * (M : ℝ) * (H : ℝ) + Real.sqrt B) = 4 * (M : ℝ) ^ 2 * (H : ℝ) ^ 2 - B := by
            rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt hB_nn]; ring
          have h1 : (2 * (M : ℝ) * (H : ℝ) - Real.sqrt B) * (2 * (M : ℝ) * (H : ℝ)) ≤
              (2 * (M : ℝ) * (H : ℝ) - Real.sqrt B) * (2 * (M : ℝ) * (H : ℝ) + Real.sqrt B) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.sqrt_nonneg B)) hsign.le
          have h2 : (2 * (M : ℝ) * (H : ℝ) - Real.sqrt B) * (2 * (M : ℝ) * (H : ℝ)) ≤
              (3 * (w.length : ℝ)) * (2 * (M : ℝ) * (H : ℝ)) := by
            calc (2 * (M : ℝ) * (H : ℝ) - Real.sqrt B) * (2 * (M : ℝ) * (H : ℝ))
                ≤ 4 * (M : ℝ) ^ 2 * (H : ℝ) ^ 2 - B := h1.trans_eq hsq_diff
              _ ≤ 6 * (w.length : ℝ) * (M : ℝ) * (H : ℝ) := by linarith
              _ = (3 * (w.length : ℝ)) * (2 * (M : ℝ) * (H : ℝ)) := by ring
          exact le_of_mul_le_mul_right h2 h2MH_pos
      linarith
  · have hinst : partitionToOptDiag w = { a := [], c := [], tau := -1, len_eq := rfl } := by
      rw [partitionToOptDiag_def, ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
    rw [hinst, mem_optDiagLanguage_iff_discrete, mem_posPartitionLanguage_iff]
    constructor
    · rintro ⟨z, -, hle⟩; rw [discreteObj_def] at hle; norm_num at hle
    · rintro ⟨hlen, hpos, hpart⟩
      have heven : w.sum % 2 = 0 := by
        rw [mem_partitionLanguage_iff_twoWayPartitionImb_eq_zero,
          Finset.twoWayPartitionImb_eq_zero_iff] at hpart
        rcases hpart with ⟨S, hS⟩
        have hSN : ∑ i ∈ S, w[i] = ∑ i ∈ Sᶜ, w[i] := by exact_mod_cast hS
        have htot : ∑ i ∈ S, w[i] + ∑ i ∈ Sᶜ, w[i] = w.sum := by
          rw [Finset.sum_add_sum_compl, list_sum_eq_fin_sum]
        omega
      exact absurd ⟨hlen, hpos, heven⟩ hcond

/-! #### Polynomial-time computability of binary `Nat.sqrt` and `partitionToOptDiag` -/

private lemma natOfBitsPoly_local :
    ComputableInPolyTime (id : List Bool → List Bool) encodeBinaryNat natOfBits :=
  computableInPolyTime_stripTrailingFalse.reencode fun L ↦
    (stripTrailingFalse_eq_encodeBinaryNat L).symm

private lemma encBinPoly_local :
    ComputableInPolyTime encodeBinaryNat (id : List Bool → List Bool) encodeBinaryNat :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

private lemma encodeBinaryNat_len_le_of_lt {k n : ℕ} (h : n < 2 ^ k) :
    (encodeBinaryNat n).length ≤ k := by
  induction k generalizing n with
  | zero =>
    simp only [pow_zero] at h
    obtain rfl : n = 0 := by omega
    simp [encodeBinaryNat_def]
  | succ k ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp [encodeBinaryNat_def]
    · have hcons : encodeBinaryNat n = decide (n % 2 = 1) :: encodeBinaryNat (n / 2) := by
        rw [encodeBinaryNat_def, encodeBinaryNat_def]
        rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
        · rw [show 2 * m / 2 = m by omega, show (2 * m) % 2 = 0 by omega,
            Nat.bit0_bits m (by omega)]; rfl
        · rw [show (2 * m + 1) / 2 = m by omega, show (2 * m + 1) % 2 = 1 by omega,
            Nat.bit1_bits m]; rfl
      rw [hcons, List.length_cons]
      exact Nat.succ_le_succ (ih (by rw [pow_succ'] at h; omega))

private lemma computableInPolyTime_sqrt_binary :
    ComputableInPolyTime encodeBinaryNat encodeBinaryNat Nat.sqrt := by
  let encP := encodeProdList encodeBinaryNat unaryUnit
  let encQ := encodeProdList encP (id : List Bool → List Bool)
  let step : (ℕ × ℕ) × List Bool → List Bool := fun q ↦
    let cand := natOfBits q.2 + 1 * 2 ^ ((encodeBinaryNat q.1.1).length - 1 - q.1.2)
    if decide (cand * cand ≤ q.1.1) then encodeBinaryNat cand else q.2
  have hN : ComputableInPolyTime encQ encodeBinaryNat (fun q : (ℕ × ℕ) × List Bool ↦ q.1.1) :=
    (computableInPolyTime_fst encP id).comp (computableInPolyTime_fst encodeBinaryNat unaryUnit)
  have hj : ComputableInPolyTime encQ unaryUnit (fun q : (ℕ × ℕ) × List Bool ↦ q.1.2) :=
    (computableInPolyTime_fst encP id).comp (computableInPolyTime_snd encodeBinaryNat unaryUnit)
  have hshiftExp : ComputableInPolyTime encQ unaryUnit
      (fun q : (ℕ × ℕ) × List Bool ↦ (encodeBinaryNat q.1.1).length - 1 - q.1.2) :=
    ((((hN.comp computableInPolyTime_natBitLength_binary).prodMk
      (computableInPolyTime_const encQ unaryUnit 1)).comp computableInPolyTime_sub_unary).prodMk
      hj).comp computableInPolyTime_sub_unary
  have hcand : ComputableInPolyTime encQ encodeBinaryNat
      (fun q : (ℕ × ℕ) × List Bool ↦
        natOfBits q.2 + 1 * 2 ^ ((encodeBinaryNat q.1.1).length - 1 - q.1.2)) :=
    (((computableInPolyTime_snd encP id).comp natOfBitsPoly_local).prodMk
      (((computableInPolyTime_const encQ encodeBinaryNat 1).prodMk hshiftExp).comp
        computableInPolyTime_shiftLeft_binary)).comp computableInPolyTime_add_binary
  have hcmp : ComputableInPolyTime encQ encodeBool
      (fun q : (ℕ × ℕ) × List Bool ↦
        decide ((natOfBits q.2 + 1 * 2 ^ ((encodeBinaryNat q.1.1).length - 1 - q.1.2)) *
          (natOfBits q.2 + 1 * 2 ^ ((encodeBinaryNat q.1.1).length - 1 - q.1.2)) ≤ q.1.1)) :=
    (((hcand.prodMk hcand).comp computableInPolyTime_mul_binary).prodMk hN).comp
      computableInPolyTime_le_binary
  have hstep : ComputableInPolyTime encQ id step :=
    ComputableInPolyTime.ite hcmp (hcand.comp encBinPoly_local) (computableInPolyTime_snd encP id)
  have hinv : ∀ N k, k ≤ (encodeBinaryNat N).length →
      natOfBits (iterUnary step (fun _ ↦ []) N k) *
        natOfBits (iterUnary step (fun _ ↦ []) N k) ≤ N ∧
      N < (natOfBits (iterUnary step (fun _ ↦ []) N k) + 2 ^ ((encodeBinaryNat N).length - k)) *
        (natOfBits (iterUnary step (fun _ ↦ []) N k) + 2 ^ ((encodeBinaryNat N).length - k)) ∧
      (iterUnary step (fun _ ↦ []) N k).length ≤ (encodeBinaryNat N).length := by
    intro N k
    induction k with
    | zero =>
      intro _
      rw [iterUnary_zero, natOfBits_nil, Nat.sub_zero, zero_add]
      have hlt : N < 2 ^ (encodeBinaryNat N).length := by
        simpa [natOfBits_encodeBinaryNat] using natOfBits_lt_two_pow (encodeBinaryNat N)
      have hpos : 1 ≤ 2 ^ (encodeBinaryNat N).length := Nat.one_le_two_pow
      exact ⟨Nat.zero_le _, lt_of_lt_of_le hlt (by nlinarith), by simp⟩
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨hlo, hhi, hlen⟩
      rw [iterUnary_succ]
      set L := (encodeBinaryNat N).length
      set r := natOfBits (iterUnary step (fun _ ↦ []) N k)
      set b := 2 ^ (L - 1 - k)
      have h2b : 2 ^ (L - k) = b + b := by
        have hsub : L - k = (L - 1 - k) + 1 := by omega
        rw [hsub, pow_succ]; omega
      have hsub1 : L - (k + 1) = L - 1 - k := by omega
      dsimp only [step]
      rw [one_mul, hsub1]
      split_ifs with hle
      · rw [decide_eq_true_eq] at hle
        change (r + b) * (r + b) ≤ N at hle
        rw [natOfBits_encodeBinaryNat]
        have hlt_pow : r + b < 2 ^ L := by
          have hNlt : N < 2 ^ L := by
            simpa [natOfBits_encodeBinaryNat, L] using natOfBits_lt_two_pow (encodeBinaryNat N)
          have hrb_le : r + b ≤ (r + b) * (r + b) := Nat.le_mul_self _
          omega
        refine ⟨hle, ?_, encodeBinaryNat_len_le_of_lt hlt_pow⟩
        rw [h2b] at hhi; rwa [add_assoc]
      · rw [decide_eq_true_eq] at hle
        exact ⟨hlo, Nat.lt_of_not_ge hle, hlen⟩
  have hiter := computableInPolyTime_natBitLength_binary.iterate_unary
    (computableInPolyTime_const _ id []) hstep Polynomial.X fun N j hj ↦ by
      rw [Polynomial.eval_X]; exact (hinv N j hj).2.2
  refine (hiter.comp natOfBitsPoly_local).of_eq fun N ↦ ?_
  dsimp only [Function.comp_apply]
  rcases hinv N (encodeBinaryNat N).length le_rfl with ⟨hlo, hhi, -⟩
  rw [Nat.sub_self, pow_zero] at hhi
  exact Nat.eq_sqrt.mpr ⟨hlo, hhi⟩

private lemma computableInPolyTime_unaryToBinary :
    ComputableInPolyTime unaryUnit encodeBinaryNat id := by
  have hlist := (computableInPolyTime_id unaryUnit).build_binaryNatList
    (computableInPolyTime_const (encodeProdList unaryUnit unaryUnit) encodeBinaryNat 1)
  refine (hlist.comp computableInPolyTime_sum_binaryNatList).of_eq fun n ↦ ?_
  dsimp only [Function.comp_apply, id_eq]
  rw [List.map_const', List.length_range, List.sum_replicate, smul_eq_mul, mul_one]

private lemma computableInPolyTime_partitionToOptDiag :
    ComputableInPolyTime encodeBinaryNatList encodeOptDiagInstance partitionToOptDiag := by
  have hLenU := computableInPolyTime_length_binaryNatList
  have hLenB := hLenU.comp computableInPolyTime_unaryToBinary
  have hLen2 := ((computableInPolyTime_const _ unaryUnit 2).prodMk hLenU).comp
    computableInPolyTime_le_unary
  have hPos := hLenU.forall_lt
    (((computableInPolyTime_const _ encodeBinaryNat 1).prodMk
      computableInPolyTime_getD_binaryNatList).comp computableInPolyTime_le_binary)
  have hEven := (computableInPolyTime_sum_binaryNatList.comp computableInPolyTime_modTwo_binary).not
  let cond : List ℕ → Bool := fun w ↦
    decide (2 ≤ w.length) &&
    ((List.range w.length).all fun j ↦ decide (1 ≤ w.getD j 0)) &&
    !(decide (w.sum % 2 = 1))
  have hCond : ComputableInPolyTime encodeBinaryNatList encodeBool cond :=
    (hLen2.and hPos).and hEven
  have hCondIff : ∀ w, cond w = true ↔
      2 ≤ w.length ∧ (∀ d ∈ w, 1 ≤ d) ∧ w.sum % 2 = 0 := fun w ↦ by
    simp only [cond, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      Bool.not_eq_true', decide_eq_false_iff_not]
    have hposIff : (∀ j < w.length, 1 ≤ w.getD j 0) ↔ ∀ d ∈ w, 1 ≤ d :=
      ⟨fun h d hd ↦ by
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hd
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] using h j hj,
       fun h j hj ↦ by
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] using
          h (w[j]'hj) (List.getElem_mem hj)⟩
    have hevenIff : ¬w.sum % 2 = 1 ↔ w.sum % 2 = 0 := by omega
    rw [hposIff, hevenIff, and_assoc]
  have hH := computableInPolyTime_sum_binaryNatList.comp computableInPolyTime_divTwo_binary
  have hN1 := (hLenB.prodMk (computableInPolyTime_const _ encodeBinaryNat 1)).comp
    computableInPolyTime_add_binary
  have hM : ComputableInPolyTime encodeBinaryNatList encodeBinaryNat
      (fun w ↦ 100 * (w.length + 1) * (w.sum / 2)) :=
    ((((computableInPolyTime_const _ encodeBinaryNat 100).prodMk hN1).comp
      computableInPolyTime_mul_binary).prodMk hH).comp computableInPolyTime_mul_binary
  have h4M2H : ComputableInPolyTime encodeBinaryNatList encodeBinaryNat
      (fun w ↦ 4 * (100 * (w.length + 1) * (w.sum / 2)) ^ 2 * (w.sum / 2)) :=
    (((((computableInPolyTime_const _ encodeBinaryNat 4).prodMk
      ((hM.prodMk hM).comp computableInPolyTime_mul_binary)).comp
      computableInPolyTime_mul_binary).prodMk hH).comp computableInPolyTime_mul_binary).of_eq
      fun w ↦ by dsimp only [Function.comp_apply]; ring
  have hElemA := ((((computableInPolyTime_fst encodeBinaryNatList unaryUnit).comp h4M2H).prodMk
    computableInPolyTime_getD_binaryNatList).comp computableInPolyTime_mul_binary).comp
    computableInPolyTime_sqrt_binary
  have hElemC := (((computableInPolyTime_fst encodeBinaryNatList unaryUnit).comp hM).prodMk
    computableInPolyTime_getD_binaryNatList).comp computableInPolyTime_mul_binary
  have hZeroList := hLenU.build_binaryNatList (computableInPolyTime_const _ encodeBinaryNat 0)
  have hTauAbs := (((hM.prodMk hH).comp computableInPolyTime_mul_binary).prodMk
    (((computableInPolyTime_const _ encodeBinaryNat 4).prodMk hLenB).comp
      computableInPolyTime_mul_binary)).comp computableInPolyTime_sub_binary
  let encAll := encodeProdList
    (encodeProdList (encodeProdList encodeBinaryNatList encodeBinaryNatList)
      (encodeProdList encodeBinaryNatList encodeBinaryNatList))
    (encodeProdList encodeBool encodeBinaryNat)
  have hAll := ComputableInPolyTime.ite hCond
    ((((hLenU.build_binaryNatList hElemA).prodMk hZeroList).prodMk
      ((hLenU.build_binaryNatList hElemC).prodMk hZeroList)).prodMk
      ((computableInPolyTime_const encodeBinaryNatList encodeBool true).prodMk hTauAbs))
    (computableInPolyTime_const encodeBinaryNatList encAll ((([], []), ([], [])), (true, 1)))
  have hEq : ∀ w, encodeOptDiagInstance (partitionToOptDiag w) =
      encAll (if cond w = true then
        ((((List.range w.length).map fun i ↦
            Nat.sqrt (4 * (100 * (w.length + 1) * (w.sum / 2)) ^ 2 * (w.sum / 2) * w.getD i 0),
           (List.range w.length).map fun _ ↦ (0 : ℕ)),
          ((List.range w.length).map fun i ↦
            100 * (w.length + 1) * (w.sum / 2) * w.getD i 0,
           (List.range w.length).map fun _ ↦ (0 : ℕ))),
         (true, 100 * (w.length + 1) * (w.sum / 2) * (w.sum / 2) - 4 * w.length))
      else ((([], []), ([], [])), (true, 1))) := fun w ↦ by
    rw [encodeOptDiagInstance_def, partitionToOptDiag_def]
    split_ifs with hct hc hc
    · dsimp only [encodeIntList, encodeInt, encAll]
      have hW_ge : 2 ≤ w.sum := hct.1.trans (sum_ge_length_of_pos hct.2.1)
      have hH : 1 ≤ w.sum / 2 := by omega
      have hMH_gt : 4 * w.length < 100 * (w.length + 1) * (w.sum / 2) * (w.sum / 2) := by
        have h1 : 100 * (w.length + 1) ≤ 100 * (w.length + 1) * (w.sum / 2) := by nlinarith
        nlinarith
      have htau_neg : -((100 * (w.length + 1) * (w.sum / 2) * (w.sum / 2) -
          4 * w.length : ℕ) : ℤ) < 0 := by omega
      have hA_sgn : (((List.range w.length).map fun i ↦
          (Nat.sqrt (4 * (100 * (w.length + 1) * (w.sum / 2)) ^ 2 * (w.sum / 2) *
            w.getD i 0) : ℤ)).map fun z ↦ if z < 0 then (1 : ℕ) else 0) =
          (List.range w.length).map fun _ ↦ (0 : ℕ) := by
        rw [List.map_map]
        exact List.map_congr_left fun _ _ ↦ by
          dsimp only [Function.comp_def]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (Int.natCast_nonneg _))
      have hC_sgn : (((List.range w.length).map fun i ↦
          ((100 * (w.length + 1) * (w.sum / 2) * w.getD i 0 : ℕ) : ℤ)).map fun z ↦
            if z < 0 then (1 : ℕ) else 0) =
          (List.range w.length).map fun _ ↦ (0 : ℕ) := by
        rw [List.map_map]
        exact List.map_congr_left fun _ _ ↦ by
          dsimp only [Function.comp_def]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (Int.natCast_nonneg _))
      have hA_abs : (((List.range w.length).map fun i ↦
          (Nat.sqrt (4 * (100 * (w.length + 1) * (w.sum / 2)) ^ 2 * (w.sum / 2) *
            w.getD i 0) : ℤ)).map Int.natAbs) =
          (List.range w.length).map fun i ↦
            Nat.sqrt (4 * (100 * (w.length + 1) * (w.sum / 2)) ^ 2 * (w.sum / 2) * w.getD i 0) := by
        rw [List.map_map]; rfl
      have hC_abs : (((List.range w.length).map fun i ↦
          ((100 * (w.length + 1) * (w.sum / 2) * w.getD i 0 : ℕ) : ℤ)).map Int.natAbs) =
          (List.range w.length).map fun i ↦
            100 * (w.length + 1) * (w.sum / 2) * w.getD i 0 := by
        rw [List.map_map]; rfl
      have htau_abs : (-((100 * (w.length + 1) * (w.sum / 2) * (w.sum / 2) -
          4 * w.length : ℕ) : ℤ)).natAbs =
          100 * (w.length + 1) * (w.sum / 2) * (w.sum / 2) - 4 * w.length := by
        rw [Int.natAbs_neg, Int.natAbs_natCast]
      simp only [encodeProdList_apply, encodeIntList_def, encodeInt_def]
      rw [hA_abs, hA_sgn, hC_abs, hC_sgn, decide_eq_true htau_neg, htau_abs]
    · exact absurd ((hCondIff w).mpr hct) hc
    · exact absurd ((hCondIff w).mp hc) hct
    · simp [encodeIntList, encodeInt, encAll]
  rcases computableInPolyTime_iff.mp hAll with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time, outputsFun := fun w ↦ by rw [hEq w]; exact M.outputsFun w }⟩

/-- Polynomial-time many-one (Karp) reduction from `posPartitionLanguage` to `optDiagLanguage`. -/
theorem polyTimeManyOneReducible_posPartition_optDiag :
    PolyTimeManyOneReducible encodeBinaryNatList encodeOptDiagInstance
      posPartitionLanguage optDiagLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨partitionToOptDiag, computableInPolyTime_partitionToOptDiag,
     fun w ↦ (partitionToOptDiag_mem_iff w).symm⟩

/-- **Proposition 1 (`prop:NP`, `main.tex` lines 104–130)**:
Problem `\eqref{eq:optDiag}` is unconditionally NP-hard even when $Z = \{0, 1\}^n$. -/
theorem prop_np_hard : IsNPHard encodeOptDiagInstance optDiagLanguage :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_posPartition.trans
      polyTimeManyOneReducible_posPartition_optDiag)

/-- Non-vacuity witness separating YES and NO instances of `optDiagLanguage`. -/
theorem optDiagLanguage_witness_separation :
    ∃ I_yes I_no : OptDiagInstance, I_yes ∈ optDiagLanguage ∧ I_no ∉ optDiagLanguage := by
  refine ⟨⟨[1], [0], -1, rfl⟩, ⟨[], [], -1, rfl⟩, ?_, ?_⟩
  · rw [mem_optDiagLanguage_iff_discrete]
    refine ⟨onesVec 1, mem_binaryCube_iff.mpr fun _ ↦ Or.inr (onesVec_apply 1 _), ?_⟩
    rw [discreteObj_def]; simp [vecOfIntList_apply, onesVec_apply]
  · rw [mem_optDiagLanguage_iff_discrete]
    rintro ⟨z, -, hle⟩; rw [discreteObj_def] at hle; norm_num at hle

/-! ### Section 2.3: Remark 1 (`rem:polySolvable`, `main.tex` lines 132–140) -/

/-- The top-$k$ index subset $\{\sigma(0), \dots, \sigma(k-1)\}$ selected by a sorting
permutation $\sigma$. -/
def topKSet {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter fun j : Fin n ↦ j.1 < k).image σ

lemma topKSet_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    topKSet σ k = (Finset.univ.filter fun j : Fin n ↦ j.1 < k).image σ := by rfl

lemma card_topKSet {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    (topKSet σ k).card = min k n := by
  rw [topKSet_def, Finset.card_image_of_injective _ σ.injective]
  have hcard : (Finset.univ.filter fun j : Fin n ↦ j.1 < k).card = (Finset.range (min k n)).card :=
    Finset.card_bij (fun (j : Fin n) _ ↦ j.1)
      (fun j hj ↦ Finset.mem_range.mpr (lt_min (Finset.mem_filter.mp hj).2 j.2))
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ by
        have hm' := Finset.mem_range.mp hm
        exact ⟨⟨m, lt_of_lt_of_le hm' (Nat.min_le_right k n)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le hm' (Nat.min_le_left k n)⟩, rfl⟩)
  simpa using hcard

private lemma sum_sq_le_sum_topKSet {n : ℕ} (a : Euc n) {σ : Equiv.Perm (Fin n)}
    (hσ : IsDescRatioPerm (onesVec n) a σ) {k : ℕ} {S : Finset (Fin n)} (hS : S.card ≤ k) :
    ∑ i ∈ S, (a i) ^ 2 ≤ ∑ i ∈ topKSet σ k, (a i) ^ 2 := by
  classical
  have hanti : Antitone (fun j : Fin n ↦ (a (σ j)) ^ 2) := by
    simpa [isDescRatioPerm_iff, onesVec_apply] using hσ
  let T : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.1 < k
  let U : Finset (Fin n) := S.image σ.symm
  have hT_card : T.card = min k n := by
    have := card_topKSet σ k
    rwa [topKSet_def, Finset.card_image_of_injective _ σ.injective] at this
  have hU_card : U.card ≤ T.card := by
    rw [Finset.card_image_of_injective _ σ.symm.injective, hT_card]
    exact le_min hS (Finset.card_le_univ S |>.trans (by simp))
  have hsum_U : ∑ i ∈ S, (a i) ^ 2 = ∑ j ∈ U, (a (σ j)) ^ 2 := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ σ.symm.injective h)]
    exact Finset.sum_congr rfl fun i _ ↦ by simp
  have hsum_T : ∑ i ∈ topKSet σ k, (a i) ^ 2 = ∑ j ∈ T, (a (σ j)) ^ 2 := by
    rw [topKSet_def, Finset.sum_image (fun _ _ _ _ h ↦ σ.injective h)]
  have hsplitU : ∑ j ∈ U \ T, (a (σ j)) ^ 2 + ∑ j ∈ U ∩ T, (a (σ j)) ^ 2 =
      ∑ j ∈ U, (a (σ j)) ^ 2 := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter U T), Finset.sdiff_union_inter]
  have hsplitT : ∑ j ∈ T \ U, (a (σ j)) ^ 2 + ∑ j ∈ T ∩ U, (a (σ j)) ^ 2 =
      ∑ j ∈ T, (a (σ j)) ^ 2 := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter T U), Finset.sdiff_union_inter]
  have hdiff_card : (U \ T).card ≤ (T \ U).card := by
    have h1 := Finset.card_sdiff_add_card_inter U T
    have h2 := Finset.card_sdiff_add_card_inter T U
    rw [Finset.inter_comm T U] at h2; omega
  rw [hsum_U, hsum_T, ← hsplitU, ← hsplitT, Finset.inter_comm T U]
  suffices h : ∑ j ∈ U \ T, (a (σ j)) ^ 2 ≤ ∑ j ∈ T \ U, (a (σ j)) ^ 2 by linarith
  by_cases hne : (U \ T).Nonempty
  · obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_max_image (U \ T) (fun j ↦ (a (σ j)) ^ 2) hne
    have hj₀_ge : k ≤ j₀.1 := by
      have := (Finset.mem_sdiff.mp hj₀).2
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this; exact this
    have hle_j₀ : ∑ j ∈ U \ T, (a (σ j)) ^ 2 ≤ ((U \ T).card : ℝ) * (a (σ j₀)) ^ 2 :=
      (Finset.sum_le_sum fun j hj ↦ hmax j hj).trans (by simp)
    have hj₀_le : ((T \ U).card : ℝ) * (a (σ j₀)) ^ 2 ≤ ∑ j ∈ T \ U, (a (σ j)) ^ 2 := by
      calc ((T \ U).card : ℝ) * (a (σ j₀)) ^ 2 = ∑ _j ∈ T \ U, (a (σ j₀)) ^ 2 := by simp
        _ ≤ ∑ j ∈ T \ U, (a (σ j)) ^ 2 := Finset.sum_le_sum fun j hj ↦ hanti <|
            Fin.mk_le_mk.mpr <|
              le_trans (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2.le hj₀_ge
    exact hle_j₀.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast hdiff_card)
      (sq_nonneg _)).trans hj₀_le)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Characterization of `largestKSum (onesVec n) a k` via any descending sorting permutation. -/
theorem largestKSum_onesVec_eq_topKSet {n : ℕ} (a : Euc n) {σ : Equiv.Perm (Fin n)}
    (hσ : IsDescRatioPerm (onesVec n) a σ) (k : ℕ) :
    largestKSum (onesVec n) a k = ∑ i ∈ topKSet σ k, (a i) ^ 2 := by
  rw [largestKSum_def]
  apply le_antisymm
  · rw [Finset.max'_le_iff]
    rintro _ hmem
    rcases Finset.mem_image.mp hmem with ⟨S, hS, rfl⟩
    simpa [onesVec_apply] using sum_sq_le_sum_topKSet a hσ
      ((Finset.mem_powersetCard.mp hS).2.le.trans (Nat.min_le_left k n))
  · refine Finset.le_max' _ _ (Finset.mem_image.mpr ⟨topKSet σ k,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_topKSet σ k⟩,
      by simp [onesVec_apply]⟩)

/-- **Remark 1 (`rem:polySolvable`, `main.tex` line 133)**: when $\bm{c} = \bm{0}$ and
$Z = \{\bm{z} \in \{0, 1\}^n : \|\bm{z}\|_1 = k\}$ ($k \le n$), Problem `\eqref{eq:discrete}` is
solved by sorting $a_i^2$ in descending order and selecting the top $k$ coordinates. -/
theorem isLeast_discreteObj_zero_cardEq {n k : ℕ} (hk : k ≤ n) (a : Euc n)
    {σ : Equiv.Perm (Fin n)} (hσ : IsDescRatioPerm (onesVec n) a σ) :
    IsLeast (discreteObj a 0 '' cardEqBinarySet n k)
      (-Real.sqrt (largestKSum (onesVec n) a k)) ∧
    indicatorVec (topKSet σ k) ∈ cardEqBinarySet n k ∧
    discreteObj a 0 (indicatorVec (topKSet σ k)) =
      -Real.sqrt (largestKSum (onesVec n) a k) := by
  have hmem : indicatorVec (topKSet σ k) ∈ cardEqBinarySet n k := by
    rw [mem_cardEqBinarySet_iff]
    refine ⟨indicatorVec_mem_binaryCube _, ?_⟩
    have hsum : ∑ i : Fin n, |indicatorVec (topKSet σ k) i| = ((topKSet σ k).card : ℝ) := by
      have hterm : ∀ i : Fin n, |indicatorVec (topKSet σ k) i| =
          if i ∈ topKSet σ k then (1 : ℝ) else 0 := fun i ↦ by
        by_cases hi : i ∈ topKSet σ k <;> simp [hi]
      simp_rw [hterm]; simp
    rw [hsum, card_topKSet, Nat.min_eq_left hk]
  have hval : discreteObj a 0 (indicatorVec (topKSet σ k)) =
      -Real.sqrt (largestKSum (onesVec n) a k) := by
    rw [discreteObj_indicatorVec, largestKSum_onesVec_eq_topKSet a hσ k]; simp
  refine ⟨⟨⟨indicatorVec (topKSet σ k), hmem, hval⟩, ?_⟩, hmem, hval⟩
  rintro _ ⟨z, hz, rfl⟩
  rw [mem_cardEqBinarySet_iff] at hz
  rw [discreteObj_def]
  simp only [PiLp.zero_apply, zero_mul, Finset.sum_const_zero, zero_sub, neg_le_neg_iff]
  apply Real.sqrt_le_sqrt
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ z i = 1
  have hScard : S.card = k := by
    have hsum : ∑ i : Fin n, |z i| = (S.card : ℝ) := by
      have hterm : ∀ i : Fin n, |z i| = if i ∈ S then (1 : ℝ) else 0 := fun i ↦ by
        rcases mem_binaryCube_iff.mp hz.1 i with h | h <;> simp [S, h]
      simp_rw [hterm]; simp
    exact_mod_cast (hsum.symm.trans hz.2)
  have hsum_eq : ∑ i : Fin n, (a i) ^ 2 * z i = ∑ i ∈ S, (a i) ^ 2 := by
    have hterm : ∀ i : Fin n, (a i) ^ 2 * z i = if i ∈ S then (a i) ^ 2 else 0 := fun i ↦ by
      rcases mem_binaryCube_iff.mp hz.1 i with h | h <;> simp [S, h]
    simp_rw [hterm]; simp
  rw [hsum_eq, largestKSum_onesVec_eq_topKSet a hσ k]
  exact sum_sq_le_sum_topKSet a hσ hScard.le

/-- The sparse unit ball $Y = \{\bm{x} \in \mathbb{R}^n : \|\bm{x}\|_0 \le k,\;
\|\bm{x}\|_2^2 \le 1\}$ (`main.tex` line 136). -/
def sparseUnitBall (n k : ℕ) : Set (Euc n) :=
  {x | (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0).card ≤ k ∧ ‖x‖ ^ 2 ≤ 1}

lemma sparseUnitBall_def (n k : ℕ) :
    sparseUnitBall n k =
      {x : Euc n | (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0).card ≤ k ∧ ‖x‖ ^ 2 ≤ 1} := by
  rfl

@[simp, grind =]
lemma mem_sparseUnitBall_iff {n k : ℕ} {x : Euc n} :
    x ∈ sparseUnitBall n k ↔
      (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0).card ≤ k ∧ ‖x‖ ^ 2 ≤ 1 := by rfl

private lemma convex_perspRelaxSet {n : ℕ} {Z : Set (Euc n)} (hZ : Z ⊆ binaryCube n) :
    Convex ℝ (perspRelaxSet Z) := by
  rintro ⟨x₁, z₁⟩ h₁ ⟨x₂, z₂⟩ h₂ t₁ t₂ ht₁ ht₂ hsum
  rw [mem_perspRelaxSet_iff] at h₁ h₂ ⊢
  have hz_conv := convex_convexHull ℝ Z h₁.1 h₂.1 ht₁ ht₂ hsum
  have hz₁_nn : ∀ i : Fin n, 0 ≤ z₁ i := fun i ↦
    (mem_unitCube_iff.mp (convexHull_subset_unitCube hZ h₁.1) i).1
  have hz₂_nn : ∀ i : Fin n, 0 ≤ z₂ i := fun i ↦
    (mem_unitCube_iff.mp (convexHull_subset_unitCube hZ h₂.1) i).1
  have hz_nn : ∀ i : Fin n, 0 ≤ (t₁ • z₁ + t₂ • z₂) i := fun i ↦
    (mem_unitCube_iff.mp (convexHull_subset_unitCube hZ hz_conv) i).1
  have h1' := (sum_extDiv_sq_le_coe_iff hz₁_nn 1).mp h₁.2
  have h2' := (sum_extDiv_sq_le_coe_iff hz₂_nn 1).mp h₂.2
  refine ⟨hz_conv, (sum_extDiv_sq_le_coe_iff hz_nn 1).mpr ⟨?_, ?_⟩⟩
  · intro i hzi
    have hzi' : t₁ * z₁ i + t₂ * z₂ i = 0 := hzi
    have ht1x : t₁ * x₁ i = 0 := by
      rcases mul_eq_zero.mp (by nlinarith [hz₁_nn i, hz₂_nn i] : t₁ * z₁ i = 0) with h | h
      · simp [h]
      · simp [h1'.1 i h]
    have ht2x : t₂ * x₂ i = 0 := by
      rcases mul_eq_zero.mp (by nlinarith [hz₁_nn i, hz₂_nn i] : t₂ * z₂ i = 0) with h | h
      · simp [h]
      · simp [h2'.1 i h]
    change t₁ * x₁ i + t₂ * x₂ i = 0; linarith
  · have hterm : ∀ i : Fin n,
        ((t₁ • x₁ + t₂ • x₂) i) ^ 2 / (t₁ • z₁ + t₂ • z₂) i ≤
          t₁ * ((x₁ i) ^ 2 / z₁ i) + t₂ * ((x₂ i) ^ 2 / z₂ i) := fun i ↦ by
      change (t₁ * x₁ i + t₂ * x₂ i) ^ 2 / (t₁ * z₁ i + t₂ * z₂ i) ≤
        t₁ * ((x₁ i) ^ 2 / z₁ i) + t₂ * ((x₂ i) ^ 2 / z₂ i)
      have ha : 0 ≤ t₁ * z₁ i := mul_nonneg ht₁ (hz₁_nn i)
      have hb : 0 ≤ t₂ * z₂ i := mul_nonneg ht₂ (hz₂_nn i)
      rcases ha.eq_or_lt with ha0 | ha_pos
      · have htx1 : t₁ * x₁ i = 0 := by
          rcases mul_eq_zero.mp ha0.symm with h | h <;> simp [h, h1'.1 i]
        rw [← ha0, zero_add, htx1, zero_add]
        rcases hb.eq_or_lt with hb0 | hb_pos
        · rw [← hb0, div_zero]
          exact add_nonneg (mul_nonneg ht₁ (div_nonneg (sq_nonneg _) (hz₁_nn i)))
            (mul_nonneg ht₂ (div_nonneg (sq_nonneg _) (hz₂_nn i)))
        · have ht2_pos := pos_of_mul_pos_left hb_pos (hz₂_nn i)
          have hz2_pos := pos_of_mul_pos_right hb_pos ht₂
          have h1nn := mul_nonneg ht₁ (div_nonneg (sq_nonneg (x₁ i)) (hz₁_nn i))
          have heq : (t₂ * x₂ i) ^ 2 / (t₂ * z₂ i) = t₂ * ((x₂ i) ^ 2 / z₂ i) := by
            field_simp [ne_of_gt ht2_pos, ne_of_gt hz2_pos]
          linarith
      · rcases hb.eq_or_lt with hb0 | hb_pos
        · have htx2 : t₂ * x₂ i = 0 := by
            rcases mul_eq_zero.mp hb0.symm with h | h <;> simp [h, h2'.1 i]
          rw [← hb0, add_zero, htx2, add_zero]
          have ht1_pos := pos_of_mul_pos_left ha_pos (hz₁_nn i)
          have hz1_pos := pos_of_mul_pos_right ha_pos ht₁
          have h2nn := mul_nonneg ht₂ (div_nonneg (sq_nonneg (x₂ i)) (hz₂_nn i))
          have heq : (t₁ * x₁ i) ^ 2 / (t₁ * z₁ i) = t₁ * ((x₁ i) ^ 2 / z₁ i) := by
            field_simp [ne_of_gt ht1_pos, ne_of_gt hz1_pos]
          linarith
        · have ht1_pos := pos_of_mul_pos_left ha_pos (hz₁_nn i)
          have hz1_pos := pos_of_mul_pos_right ha_pos ht₁
          have ht2_pos := pos_of_mul_pos_left hb_pos (hz₂_nn i)
          have hz2_pos := pos_of_mul_pos_right hb_pos ht₂
          have hdiff :
              t₁ * ((x₁ i) ^ 2 / z₁ i) + t₂ * ((x₂ i) ^ 2 / z₂ i) -
                (t₁ * x₁ i + t₂ * x₂ i) ^ 2 / (t₁ * z₁ i + t₂ * z₂ i) =
              t₁ * t₂ * (x₁ i * z₂ i - x₂ i * z₁ i) ^ 2 /
                (z₁ i * z₂ i * (t₁ * z₁ i + t₂ * z₂ i)) := by
            field_simp [ne_of_gt hz1_pos, ne_of_gt hz2_pos, ne_of_gt (add_pos ha_pos hb_pos)]; ring
          have hnn : 0 ≤ t₁ * t₂ * (x₁ i * z₂ i - x₂ i * z₁ i) ^ 2 /
              (z₁ i * z₂ i * (t₁ * z₁ i + t₂ * z₂ i)) := by positivity
          linarith
    calc ∑ i : Fin n, ((t₁ • x₁ + t₂ • x₂) i) ^ 2 / (t₁ • z₁ + t₂ • z₂) i
        ≤ ∑ i : Fin n, (t₁ * ((x₁ i) ^ 2 / z₁ i) + t₂ * ((x₂ i) ^ 2 / z₂ i)) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = t₁ * ∑ i : Fin n, (x₁ i) ^ 2 / z₁ i + t₂ * ∑ i : Fin n, (x₂ i) ^ 2 / z₂ i := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ t₁ * 1 + t₂ * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left h1'.2 ht₁) (mul_le_mul_of_nonneg_left h2'.2 ht₂)
      _ = 1 := by linarith

private lemma isCompact_sparseUnitBall (n k : ℕ) : IsCompact (sparseUnitBall n k) := by
  classical
  have hunion : sparseUnitBall n k =
      ⋃ S ∈ Finset.univ.powersetCard (min k n),
        {x : Euc n | (∀ i : Fin n, i ∉ S → x i = 0) ∧ ‖x‖ ^ 2 ≤ 1} := by
    ext x
    simp only [mem_sparseUnitBall_iff, Set.mem_iUnion, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hcard, hnorm⟩
      let supp := Finset.univ.filter fun i : Fin n ↦ x i ≠ 0
      have hsupp_le : supp.card ≤ min k n :=
        le_min hcard ((Finset.card_le_univ supp).trans (by simp))
      obtain ⟨S, hsuppS, hScard⟩ := Finset.exists_superset_card_eq hsupp_le
        (by simp)
      exact ⟨S, hScard, fun i hi ↦ by
        by_contra hne; exact hi (hsuppS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)), hnorm⟩
    · rintro ⟨S, hScard, hzero, hnorm⟩
      refine ⟨?_, hnorm⟩
      have hsub : (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0) ⊆ S := fun i hi ↦ by
        by_contra hnot; exact (Finset.mem_filter.mp hi).2 (hzero i hnot)
      exact (Finset.card_le_card hsub).trans (hScard.le.trans (Nat.min_le_left k n))
  rw [hunion]
  refine (Finset.finite_toSet _).isCompact_biUnion fun S _ ↦ ?_
  have hsub : {x : Euc n | (∀ i : Fin n, i ∉ S → x i = 0) ∧ ‖x‖ ^ 2 ≤ 1} ⊆
      Metric.closedBall (0 : Euc n) 1 := fun x ⟨_, hnorm⟩ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; nlinarith [norm_nonneg x]
  refine (isCompact_closedBall (0 : Euc n) 1).of_isClosed_subset ?_ hsub
  have hclosed1 : IsClosed {x : Euc n | ∀ i : Fin n, i ∉ S → x i = 0} := by
    have heq : {x : Euc n | ∀ i : Fin n, i ∉ S → x i = 0} =
        ⋂ i : Fin n, ⋂ (_ : i ∉ S), {x : Euc n | x i = 0} := by ext x; simp
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
      isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i) continuous_const
  exact hclosed1.inter (isClosed_le (continuous_norm.pow 2) continuous_const)

/-- **Remark 1 (`rem:polySolvable`, `main.tex` lines 135–138)**:
the convex hull of the sparse unit ball $Y = \{\bm{x} \in \mathbb{R}^n : \|\bm{x}\|_0 \le k,\;
\|\bm{x}\|_2^2 \le 1\}$ coincides with the $\bm{x}$-projection of the perspective relaxation
$R_{\mathrm{persp}}$ for $Z = \{\bm{z} \in \{0, 1\}^n : \|\bm{z}\|_1 \le k\}$. -/
theorem convexHull_sparseUnitBall_eq_proj_perspRelax (n k : ℕ) :
    convexHull ℝ (sparseUnitBall n k) = Prod.fst '' perspRelaxSet (cardLeBinarySet n k) := by
  classical
  have hZsub : cardLeBinarySet n k ⊆ binaryCube n := fun _ hz ↦ (mem_cardLeBinarySet_iff.mp hz).1
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ ((convex_perspRelaxSet hZsub).linear_image (LinearMap.fst ℝ _ _))
    intro x hx
    rw [mem_sparseUnitBall_iff] at hx
    let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ x i ≠ 0
    refine ⟨(x, indicatorVec S), ?_, rfl⟩
    rw [mem_perspRelaxSet_iff]
    have hz_mem : indicatorVec S ∈ cardLeBinarySet n k := by
      rw [mem_cardLeBinarySet_iff]
      refine ⟨indicatorVec_mem_binaryCube S, ?_⟩
      have hsum : ∑ i : Fin n, |indicatorVec S i| = (S.card : ℝ) := by
        have hterm : ∀ i : Fin n, |indicatorVec S i| = if i ∈ S then (1 : ℝ) else 0 := fun i ↦ by
          by_cases hi : i ∈ S <;> simp [hi]
        simp_rw [hterm]; simp
      rw [hsum]; exact_mod_cast hx.1
    have hz_nn : ∀ i : Fin n, 0 ≤ indicatorVec S i := fun i ↦ by
      by_cases hi : i ∈ S <;> simp [hi]
    refine ⟨subset_convexHull ℝ _ hz_mem, (sum_extDiv_sq_le_coe_iff hz_nn 1).mpr ⟨?_, ?_⟩⟩
    · intro i hi; by_contra hne
      have : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      simp [this] at hi
    · have hsum_eq : ∑ i : Fin n, (x i) ^ 2 / indicatorVec S i = ∑ i : Fin n, (x i) ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by
          by_cases hxi : x i = 0
          · simp [hxi]
          · simp [show i ∈ S from Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi⟩]
      rw [hsum_eq, ← norm_sq_eq_sum]; exact hx.2
  · rintro x₀ ⟨⟨x₀', z₀⟩, hmem, rfl⟩
    by_contra hnot
    obtain ⟨f, u, hfx, hfb⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
      (isCompact_sparseUnitBall n k).convexHull.isClosed hnot
    let a : Euc n := WithLp.toLp 2 (fun i : Fin n ↦ -(f (EuclideanSpace.single i (1 : ℝ))))
    have hf_eq : ∀ y : Euc n, -f y = ⟪a, y⟫_ℝ := fun y ↦ by
      have hy : y = ∑ i : Fin n, y i • EuclideanSpace.single i (1 : ℝ) := by
        ext j; simp [Pi.single_apply]
      conv_lhs => rw [hy]
      rw [map_sum, inner_eq_sum]
      simp only [map_smul, smul_eq_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change -(y i * f (EuclideanSpace.single i 1)) = -(f (EuclideanSpace.single i 1)) * y i; ring
    rw [mem_perspRelaxSet_iff] at hmem
    have hz₀_nn : ∀ i : Fin n, 0 ≤ z₀ i := fun i ↦
      (mem_unitCube_iff.mp (convexHull_subset_unitCube hZsub hmem.1) i).1
    have hpersp := (sum_extDiv_sq_le_coe_iff hz₀_nn 1).mp hmem.2
    have hax₀ : ⟪a, x₀'⟫_ℝ ≤ Real.sqrt (∑ i : Fin n, (a i) ^ 2 * z₀ i) := by
      rw [inner_eq_sum]
      have hrew : ∑ i : Fin n, a i * x₀' i =
          ∑ i : Fin n, (a i * Real.sqrt (z₀ i)) * (x₀' i / Real.sqrt (z₀ i)) :=
        Finset.sum_congr rfl fun i _ ↦ by
          by_cases hzi : z₀ i = 0
          · simp [hzi, hpersp.1 i hzi]
          · have hsne : Real.sqrt (z₀ i) ≠ 0 :=
              ne_of_gt (Real.sqrt_pos.mpr (lt_of_le_of_ne (hz₀_nn i) (Ne.symm hzi)))
            field_simp [hsne]
      rw [hrew]
      calc ∑ i : Fin n, (a i * Real.sqrt (z₀ i)) * (x₀' i / Real.sqrt (z₀ i))
          ≤ ∑ i : Fin n, |a i * Real.sqrt (z₀ i)| * |x₀' i / Real.sqrt (z₀ i)| :=
            Finset.sum_le_sum fun i _ ↦ by rw [← abs_mul]; exact le_abs_self _
        _ ≤ Real.sqrt (∑ i : Fin n, |a i * Real.sqrt (z₀ i)| ^ 2) *
              Real.sqrt (∑ i : Fin n, |x₀' i / Real.sqrt (z₀ i)| ^ 2) :=
            Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
        _ = Real.sqrt (∑ i : Fin n, (a i) ^ 2 * z₀ i) *
              Real.sqrt (∑ i : Fin n, (x₀' i) ^ 2 / z₀ i) := by
            congr 2
            · exact Finset.sum_congr rfl fun i _ ↦ by rw [sq_abs, mul_pow, Real.sq_sqrt (hz₀_nn i)]
            · exact Finset.sum_congr rfl fun i _ ↦ by rw [sq_abs, div_pow, Real.sq_sqrt (hz₀_nn i)]
        _ ≤ Real.sqrt (∑ i : Fin n, (a i) ^ 2 * z₀ i) * 1 := by
            gcongr; exact Real.sqrt_le_one.mpr hpersp.2
        _ = Real.sqrt (∑ i : Fin n, (a i) ^ 2 * z₀ i) := mul_one _
    have hz₀_bound : ∑ i : Fin n, (a i) ^ 2 * z₀ i ≤ largestKSum (onesVec n) a k := by
      have hconv_half : Convex ℝ {z : Euc n | ∑ i : Fin n, (a i) ^ 2 * z i ≤
          largestKSum (onesVec n) a k} := fun z₁ hz₁ z₂ hz₂ t₁ t₂ ht₁ ht₂ hsum ↦ by
        simp only [Set.mem_ofPred_eq] at hz₁ hz₂ ⊢
        have hlin : ∑ i : Fin n, (a i) ^ 2 * (t₁ • z₁ + t₂ • z₂) i =
            t₁ * (∑ i : Fin n, (a i) ^ 2 * z₁ i) + t₂ * (∑ i : Fin n, (a i) ^ 2 * z₂ i) := by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hlin]
        calc t₁ * (∑ i : Fin n, (a i) ^ 2 * z₁ i) + t₂ * (∑ i : Fin n, (a i) ^ 2 * z₂ i)
            ≤ t₁ * largestKSum (onesVec n) a k + t₂ * largestKSum (onesVec n) a k :=
              add_le_add (mul_le_mul_of_nonneg_left hz₁ ht₁) (mul_le_mul_of_nonneg_left hz₂ ht₂)
          _ = largestKSum (onesVec n) a k := by rw [← add_mul, hsum, one_mul]
      have hsub_half : cardLeBinarySet n k ⊆ {z : Euc n | ∑ i : Fin n, (a i) ^ 2 * z i ≤
          largestKSum (onesVec n) a k} := fun z hz ↦ by
        simp only [Set.mem_ofPred_eq]
        rw [mem_cardLeBinarySet_iff] at hz
        let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ z i = 1
        have hScard : S.card ≤ min k n := by
          have hsum : ∑ i : Fin n, |z i| = (S.card : ℝ) := by
            have hterm : ∀ i : Fin n, |z i| = if i ∈ S then (1 : ℝ) else 0 := fun i ↦ by
              rcases mem_binaryCube_iff.mp hz.1 i with h | h <;> simp [S, h]
            simp_rw [hterm]; simp
          exact le_min (by exact_mod_cast (hsum ▸ hz.2)) ((Finset.card_le_univ S).trans (by simp))
        obtain ⟨S', hSS', hS'card⟩ := Finset.exists_superset_card_eq hScard
          (by simp)
        have hsum_eq : ∑ i : Fin n, (a i) ^ 2 * z i = ∑ i ∈ S, (a i) ^ 2 := by
          have hterm : ∀ i : Fin n, (a i) ^ 2 * z i = if i ∈ S then (a i) ^ 2 else 0 := fun i ↦ by
            rcases mem_binaryCube_iff.mp hz.1 i with h | h <;> simp [S, h]
          simp_rw [hterm]; simp
        rw [hsum_eq, largestKSum_def]
        exact (Finset.sum_le_sum_of_subset_of_nonneg hSS' fun _ _ _ ↦ sq_nonneg _).trans
          (Finset.le_max' _ _ (Finset.mem_image.mpr ⟨S',
            Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS'card⟩, by simp [onesVec_apply]⟩))
      exact convexHull_min hsub_half hconv_half hmem.1
    have hmax_mem := Finset.max'_mem
      ((Finset.univ.powersetCard (min k n)).image
        (fun S : Finset (Fin n) ↦ ∑ i ∈ S, (a i / onesVec n i) ^ 2))
      (by rw [Finset.image_nonempty, Finset.powersetCard_nonempty]
          exact (Nat.min_le_right k n).trans (by simp))
    rcases Finset.mem_image.mp hmax_mem with ⟨S, hS, hS_eq⟩
    have hS_sum : ∑ i ∈ S, (a i) ^ 2 = largestKSum (onesVec n) a k := by
      rw [largestKSum_def, ← hS_eq]; simp [onesVec_apply]
    let y : Euc n := -(optContinuousVec a (indicatorVec S))
    have hy_opt := optContinuousVec_mem_and_obj_binary (subset_refl _) a 0
      (indicatorVec_mem_binaryCube S)
    have hy_ball : y ∈ sparseUnitBall n k := by
      rw [mem_sparseUnitBall_iff]
      have hmemX := mem_indicatorQuadSet_iff.mp hy_opt.1
      refine ⟨?_, by simpa [y] using hmemX.2.1⟩
      have hsub : (Finset.univ.filter fun i : Fin n ↦ y i ≠ 0) ⊆ S := fun i hi ↦ by
        by_contra hnot
        have hcomp := hmemX.2.2 i
        simp only [indicatorVec_apply, hnot, ↓reduceIte, sub_zero, mul_one] at hcomp
        exact (Finset.mem_filter.mp hi).2 (by simp [y, hcomp])
      exact (Finset.card_le_card hsub).trans
        ((Finset.mem_powersetCard.mp hS).2.le.trans (Nat.min_le_left k n))
    have hay : ⟪a, y⟫_ℝ = Real.sqrt (largestKSum (onesVec n) a k) := by
      have hobj := hy_opt.2
      rw [linObj_apply, inner_zero_left, add_zero, discreteObj_indicatorVec] at hobj
      simp only [PiLp.zero_apply, Finset.sum_const_zero, zero_sub] at hobj
      rw [← hS_sum, show ⟪a, y⟫_ℝ = -⟪a, optContinuousVec a (indicatorVec S)⟫_ℝ from
        inner_neg_right _ _, hobj, neg_neg]
    have hfy_lt : -f y < -u := neg_lt_neg (hfb y (subset_convexHull ℝ _ hy_ball))
    have hfx_gt : -u < -f x₀' := neg_lt_neg hfx
    rw [hf_eq] at hfy_lt hfx_gt
    have hle_max : ⟪a, x₀'⟫_ℝ ≤ ⟪a, y⟫_ℝ := by
      rw [hay]; exact hax₀.trans (Real.sqrt_le_sqrt hz₀_bound)
    linarith

/-- **Remark 1 (`rem:polySolvable`, `main.tex` line 138)**: when $\bm{c} \neq \bm{0}$, the
perspective relaxation $R_{\mathrm{persp}}$ is not ideal for $X$: even for $n = 1, k = 1$,
$\bm{a} = (1), \bm{c} = (1)$, there exists a fractional point $(\bm{x}, \bm{z}) \in
R_{\mathrm{persp}}$ achieving a strictly smaller linear objective value than every point in
$X(Z)$. -/
theorem remark_polySolvable_not_ideal_for_nonzero_c :
    ∃ (a c x z : Euc 1), c ≠ 0 ∧
      (x, z) ∈ perspRelaxSet (cardLeBinarySet 1 1) ∧
      ∀ p ∈ indicatorQuadSet (cardLeBinarySet 1 1), linObj a c (x, z) < linObj a c p := by
  let a : Euc 1 := onesVec 1
  let c : Euc 1 := onesVec 1
  let x : Euc 1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ -(1 / 2 : ℝ))
  let z : Euc 1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 4 : ℝ))
  refine ⟨a, c, x, z, ?_, ?_, ?_⟩
  · intro hc; have h0 := congrArg (fun v : Euc 1 ↦ v 0) hc; simp [c, onesVec_apply] at h0
  · rw [mem_perspRelaxSet_iff]
    have h0_mem : (0 : Euc 1) ∈ cardLeBinarySet 1 1 :=
      mem_cardLeBinarySet_iff.mpr ⟨mem_binaryCube_iff.mpr fun _ ↦ Or.inl rfl, by simp⟩
    have h1_mem : onesVec 1 ∈ cardLeBinarySet 1 1 :=
      mem_cardLeBinarySet_iff.mpr ⟨mem_binaryCube_iff.mpr fun _ ↦ Or.inr (onesVec_apply 1 _),
        by simp⟩
    have hz_eq : z = (3 / 4 : ℝ) • (0 : Euc 1) + (1 / 4 : ℝ) • onesVec 1 := by
      ext i; fin_cases i; simp [z, onesVec_apply]
    have hz_conv : z ∈ convexHull ℝ (cardLeBinarySet 1 1) := by
      rw [hz_eq]
      exact convex_convexHull ℝ _ (subset_convexHull ℝ _ h0_mem) (subset_convexHull ℝ _ h1_mem)
        (by norm_num) (by norm_num) (by norm_num)
    refine ⟨hz_conv, ?_⟩
    rw [Fin.sum_univ_one]
    change extDiv ((-(1 / 2 : ℝ)) ^ 2) (1 / 4 : ℝ) ≤ (1 : EReal)
    rw [extDiv_of_ne_zero _ (by norm_num)]; norm_num
  · rintro ⟨px, pz⟩ hp
    have hlb : 0 ≤ linObj a c (px, pz) := by
      have hdisc := discreteObj_le_linObj_of_mem_indicatorQuadSet
        (fun _ hw ↦ (mem_cardLeBinarySet_iff.mp hw).1) a c hp
      have hpz : pz ∈ binaryCube 1 :=
        (mem_cardLeBinarySet_iff.mp (mem_indicatorQuadSet_iff.mp hp).1).1
      have hdisc_nn : 0 ≤ discreteObj a c pz := by
        rw [discreteObj_def, Fin.sum_univ_one, Fin.sum_univ_one]
        rcases mem_binaryCube_iff.mp hpz 0 with h | h <;> simp [a, c, onesVec_apply, h]
      exact hdisc_nn.trans hdisc
    have hval : linObj a c (x, z) = -(1 / 4 : ℝ) := by
      rw [linObj_apply, inner_eq_sum, inner_eq_sum, Fin.sum_univ_one, Fin.sum_univ_one]
      simp only [a, c, onesVec_apply]
      change (1 : ℝ) * (-(1 / 2 : ℝ)) + (1 : ℝ) * (1 / 4 : ℝ) = -(1 / 4 : ℝ)
      norm_num
    linarith

end Papers.arxiv_2209_01433
