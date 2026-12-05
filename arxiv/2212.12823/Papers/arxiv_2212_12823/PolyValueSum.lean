module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabor Somlai, "A new proof of R\'edei's
   theorem on the number of directions", arXiv:2212.12823 (v1),
   https://arxiv.org/abs/2212.12823. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.Fintype.Parity

import PaperLib.FieldTheory.Finite.PermutationPolynomial

/-!
# Polynomial Value Sums over Prime Fields

This module formalizes the foundational polynomial value-sum machinery and the one-third
degree bound from Gábor Somlai, *A new proof of Rédei's theorem on the number of directions*
(`main.tex`, `arXiv:2212.12823`), bounding the degree of a
polynomial $g \in \mathbb{F}_p[X]$ whose lifted residue sum in $\mathbb{N}$ equals $p$.

## Main declarations

- **Canonical value sums and constant-function predicate**:
  - `Papers.arxiv_2212_12823.polyValueSum`,
    `Papers.arxiv_2212_12823.polyValueSum_def`,
    `Papers.arxiv_2212_12823.polyPuncturedValueSum`,
    `Papers.arxiv_2212_12823.polyPuncturedValueSum_def`,
    `Papers.arxiv_2212_12823.IsConstPolyFun`,
    `Papers.arxiv_2212_12823.isConstPolyFun_def`,
    `Papers.arxiv_2212_12823.isConstPolyFun_iff`.
  - `Papers.arxiv_2212_12823.polyValueSum_eq_val_add_punctured`,
    `Papers.arxiv_2212_12823.polyPuncturedValueSum_eq_sum_Ico`,
    `Papers.arxiv_2212_12823.polyValueSum_comp_add_C`,
    `Papers.arxiv_2212_12823.isConstPolyFun_comp_add_C_iff`,
    `Papers.arxiv_2212_12823.cast_polyValueSum_eq_sum_eval`,
    `Papers.arxiv_2212_12823.cast_polyPuncturedValueSum_eq_sum`,
    `Papers.arxiv_2212_12823.monic_X_pow_sub_X_zmod`,
    `Papers.arxiv_2212_12823.deg_X_pow_sub_X_zmod`,
    `Papers.arxiv_2212_12823.modByMonic_X_pow_sub_X_eq_self`,
    `Papers.arxiv_2212_12823.isConstPolyFun_iff_natDegree_modByMonic_eq_zero`,
    `Papers.arxiv_2212_12823.sum_eval_eq_zero_of_natDegree_lt_sub_one`.
- **One-third degree bound**:
  - `Papers.arxiv_2212_12823.prop_polyValueSum_natDegree_ge`,
    `Papers.arxiv_2212_12823.prop_polyValueSum_natDegree_modByMonic_ge`,
    `Papers.arxiv_2212_12823.prop_polyValueSum_div_three`,
    `Papers.arxiv_2212_12823.polyValueSum_eq_of_punctured_eq`,
    `Papers.arxiv_2212_12823.prop_polyPuncturedValueSum_natDegree_ge`,
    `Papers.arxiv_2212_12823.prop_polyPuncturedValueSum_natDegree_modByMonic_ge`,
    `Papers.arxiv_2212_12823.prop_polyPuncturedValueSum_div_three`.

## Source correspondence

Corresponds to `main.tex`:
- Section 1 (`lines 261–263`):
  `Papers.arxiv_2212_12823.polyValueSum`,
  `Papers.arxiv_2212_12823.polyPuncturedValueSum`.
- Section 2 (`\label{prop}` at `lines 292–307`):
  `Papers.arxiv_2212_12823.prop_polyValueSum_natDegree_ge`,
  `Papers.arxiv_2212_12823.prop_polyValueSum_natDegree_modByMonic_ge`,
  `Papers.arxiv_2212_12823.prop_polyValueSum_div_three`,
  `Papers.arxiv_2212_12823.prop_polyPuncturedValueSum_natDegree_ge`,
  `Papers.arxiv_2212_12823.prop_polyPuncturedValueSum_natDegree_modByMonic_ge`,
  `Papers.arxiv_2212_12823.prop_polyPuncturedValueSum_div_three`.
- Section 3 (`lines 320–338`):
  `Papers.arxiv_2212_12823.sum_eval_eq_zero_of_natDegree_lt_sub_one`.

## Formalization notes

In `main.tex`, the statements of Theorem `\ref{thm:main}`
(`lines 274–276`) and Proposition `\ref{prop}` (`lines 292–294`) write the punctured sum
$\sum_{i=1}^{p-1} g(i) = p$ omitting $i = 0$, whereas the proofs (`lines 302`, `341–342`) and the
sharpness polynomial $q(x) = x^{(p-1)/2} + 1$ (`lines 264–272`) sum over all $x \in \mathbb{F}_p$.
Both the full-field sum and the literal punctured sum satisfy the one-third degree bound proved
here (`prop_polyValueSum_natDegree_ge` and `prop_polyPuncturedValueSum_natDegree_ge`).
-/

@[expose] public section

namespace Papers.arxiv_2212_12823

open Finset Polynomial
open FiniteField

section ValueSums

/-- The sum of the canonical integer representatives in $\{0, \dots, p - 1\}$ of the values
taken by a polynomial $g \in (\mathrm{ZMod}\, p)[X]$ over all $x \in \mathrm{ZMod}\, p$. -/
def polyValueSum (p : ℕ) [NeZero p] (g : Polynomial (ZMod p)) : ℕ :=
  ∑ x : ZMod p, (g.eval x).val

/-- Definitional unfolding of `Papers.arxiv_2212_12823.polyValueSum`. -/
theorem polyValueSum_def (p : ℕ) [NeZero p] (g : Polynomial (ZMod p)) :
    polyValueSum p g = ∑ x : ZMod p, (g.eval x).val :=
  rfl

/-- The punctured sum of the canonical integer representatives in $\{0, \dots, p - 1\}$ of the
values taken by $g \in (\mathrm{ZMod}\, p)[X]$ over all nonzero elements of $\mathrm{ZMod}\, p$. -/
def polyPuncturedValueSum (p : ℕ) [NeZero p] (g : Polynomial (ZMod p)) : ℕ :=
  ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, (g.eval x).val

/-- Definitional unfolding of `Papers.arxiv_2212_12823.polyPuncturedValueSum`. -/
theorem polyPuncturedValueSum_def (p : ℕ) [NeZero p] (g : Polynomial (ZMod p)) :
    polyPuncturedValueSum p g =
      ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, (g.eval x).val :=
  rfl

/-- Predicate stating that a polynomial $g \in F[X]$ induces a constant evaluation function
$F \to F$. -/
def IsConstPolyFun {F : Type*} [Field F] (g : Polynomial F) : Prop :=
  ∃ c : F, ∀ x : F, g.eval x = c

/-- Definitional unfolding of `Papers.arxiv_2212_12823.IsConstPolyFun`. -/
theorem isConstPolyFun_def {F : Type*} [Field F] (g : Polynomial F) :
    IsConstPolyFun g = ∃ c : F, ∀ x : F, g.eval x = c :=
  rfl

/-- Equivalence characterization of `Papers.arxiv_2212_12823.IsConstPolyFun`. -/
@[simp, grind =]
theorem isConstPolyFun_iff {F : Type*} [Field F] {g : Polynomial F} :
    IsConstPolyFun g ↔ ∃ c : F, ∀ x : F, g.eval x = c :=
  Iff.rfl

/-- Splitting `polyValueSum p g` at $0$ into `(g.eval 0).val` and `polyPuncturedValueSum p g`. -/
theorem polyValueSum_eq_val_add_punctured {p : ℕ} [NeZero p] (g : Polynomial (ZMod p)) :
    polyValueSum p g = (g.eval 0).val + polyPuncturedValueSum p g := by
  rw [polyValueSum_def, polyPuncturedValueSum_def,
    ← Finset.add_sum_erase Finset.univ (fun x : ZMod p ↦ (g.eval x).val) (Finset.mem_univ 0)]

/-- Reindexing `polyPuncturedValueSum p g` as the integer sum over $i \in \{1, \dots, p - 1\}$. -/
theorem polyPuncturedValueSum_eq_sum_Ico {p : ℕ} [NeZero p] (g : Polynomial (ZMod p)) :
    polyPuncturedValueSum p g = ∑ i ∈ Finset.Ico 1 p, (g.eval (i : ZMod p)).val := by
  rw [polyPuncturedValueSum_def]
  refine (Finset.sum_bij (fun (i : ℕ) _ ↦ (i : ZMod p)) ?_ ?_ ?_ ?_).symm
  · intro i hi
    rw [Finset.mem_Ico] at hi
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro h0
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi.2, ZMod.val_zero] at hv
    omega
  · intro i hi j hj hij
    rw [Finset.mem_Ico] at hi hj
    have hv := congrArg ZMod.val hij
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hi.2,
      Nat.mod_eq_of_lt hj.2] at hv
    exact hv
  · intro x hx
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
    refine ⟨x.val, Finset.mem_Ico.mpr ⟨?_, ZMod.val_lt x⟩, ZMod.natCast_zmod_val x⟩
    by_contra hlt
    have hv0 : x.val = 0 := by omega
    apply hx0
    rw [← ZMod.natCast_zmod_val x, hv0, Nat.cast_zero]
  · intro _ _
    rfl

/-- Translation invariance of `polyValueSum` under substituting $X + c$. -/
theorem polyValueSum_comp_add_C {p : ℕ} [NeZero p] (g : Polynomial (ZMod p)) (i : ZMod p) :
    polyValueSum p (g.comp (Polynomial.X + Polynomial.C i)) = polyValueSum p g := by
  rw [polyValueSum_def, polyValueSum_def]
  have hsum : ∑ x : ZMod p, ((g.comp (Polynomial.X + Polynomial.C i)).eval x).val =
      ∑ x : ZMod p, (g.eval (x + i)).val := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [Polynomial.eval_comp]
  rw [hsum]
  exact Equiv.sum_comp (Equiv.addRight i) (fun y : ZMod p ↦ (g.eval y).val)

/-- Translation invariance of `IsConstPolyFun` under substituting $X + c$. -/
theorem isConstPolyFun_comp_add_C_iff {F : Type*} [Field F] (g : Polynomial F) (i : F) :
    IsConstPolyFun (g.comp (Polynomial.X + Polynomial.C i)) ↔ IsConstPolyFun g := by
  rw [isConstPolyFun_iff, isConstPolyFun_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun x ↦ ?_⟩
    simpa [Polynomial.eval_comp] using hc (x - i)
  · rintro ⟨c, hc⟩
    refine ⟨c, fun x ↦ ?_⟩
    simpa [Polynomial.eval_comp] using hc (x + i)

/-- Casting `polyValueSum p g` back to $\mathrm{ZMod}\, p$ yields $\sum_{x} g(x)$. -/
theorem cast_polyValueSum_eq_sum_eval {p : ℕ} [NeZero p] (g : Polynomial (ZMod p)) :
    (polyValueSum p g : ZMod p) = ∑ x : ZMod p, g.eval x := by
  rw [polyValueSum_def, Nat.cast_sum]
  simp

/-- Casting `polyPuncturedValueSum p g` back to $\mathrm{ZMod}\, p$ yields
$\sum_{x \ne 0} g(x)$. -/
theorem cast_polyPuncturedValueSum_eq_sum {p : ℕ} [NeZero p] (g : Polynomial (ZMod p)) :
    (polyPuncturedValueSum p g : ZMod p) =
      ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, g.eval x := by
  rw [polyPuncturedValueSum_def, Nat.cast_sum]
  simp

/-- For a prime $p$, the polynomial $X^p - X \in (\mathrm{ZMod}\, p)[X]$ is monic. -/
theorem monic_X_pow_sub_X_zmod (p : ℕ) [hp : Fact p.Prime] :
    (Polynomial.X ^ p - Polynomial.X : Polynomial (ZMod p)).Monic :=
  Polynomial.monic_X_pow_sub (by
    rw [Polynomial.degree_X]
    exact_mod_cast hp.out.one_lt)

/-- For a prime $p$, the polynomial $X^p - X \in (\mathrm{ZMod}\, p)[X]$ has degree $p$. -/
theorem deg_X_pow_sub_X_zmod (p : ℕ) [hp : Fact p.Prime] :
    (Polynomial.X ^ p - Polynomial.X : Polynomial (ZMod p)).degree = p := by
  rw [Polynomial.degree_X_pow_sub_X hp.out.one_lt]

/-- For a prime $p$, any polynomial $g \in (\mathrm{ZMod}\, p)[X]$ with `g.natDegree < p` equals
its remainder modulo $X^p - X$. -/
theorem modByMonic_X_pow_sub_X_eq_self {p : ℕ} [hp : Fact p.Prime]
    {g : Polynomial (ZMod p)} (hdeg : g.natDegree < p) :
    g %ₘ (Polynomial.X ^ p - Polynomial.X) = g := by
  refine (Polynomial.modByMonic_eq_self_iff (monic_X_pow_sub_X_zmod p)).mpr ?_
  rw [deg_X_pow_sub_X_zmod p]
  by_cases hg0 : g = 0
  · subst hg0
    simp
  · rw [Polynomial.degree_eq_natDegree hg0]
    exact_mod_cast hdeg

/-- Over $\mathrm{ZMod}\, p$ for prime $p$, $g$ induces a constant function if and only if its
remainder modulo $X^p - X$ has `natDegree` zero. -/
theorem isConstPolyFun_iff_natDegree_modByMonic_eq_zero {p : ℕ} [hp : Fact p.Prime]
    {g : Polynomial (ZMod p)} :
    IsConstPolyFun g ↔ (g %ₘ (Polynomial.X ^ p - Polynomial.X)).natDegree = 0 := by
  rw [isConstPolyFun_iff]
  constructor
  · rintro ⟨c, hc⟩
    have hmod : g %ₘ (Polynomial.X ^ p - Polynomial.X) = Polynomial.C c := by
      have heq : ∀ x : ZMod p, g.eval x = (Polynomial.C c).eval x := fun x ↦ by
        simp [hc x]
      have hcard := FiniteField.eval_eq_iff_modByMonic_eq.mp heq
      rw [ZMod.card p] at hcard
      have hcdeg : (Polynomial.C c : Polynomial (ZMod p)).natDegree < p := by
        rw [Polynomial.natDegree_C]
        exact hp.out.pos
      rwa [modByMonic_X_pow_sub_X_eq_self hcdeg] at hcard
    rw [hmod, Polynomial.natDegree_C]
  · intro hdeg
    let r := g %ₘ (Polynomial.X ^ p - Polynomial.X)
    refine ⟨r.coeff 0, fun x ↦ ?_⟩
    have hrC : r = Polynomial.C (r.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
    have hr_lt : r.degree < (Polynomial.X ^ p - Polynomial.X : Polynomial (ZMod p)).degree :=
      Polynomial.degree_modByMonic_lt g (monic_X_pow_sub_X_zmod p)
    have hmod_r : r %ₘ (Polynomial.X ^ p - Polynomial.X) = r :=
      (Polynomial.modByMonic_eq_self_iff (monic_X_pow_sub_X_zmod p)).mpr hr_lt
    have heq := FiniteField.eval_eq_iff_modByMonic_eq.mpr
      (by rw [ZMod.card p]; exact hmod_r :
        r %ₘ (Polynomial.X ^ Fintype.card (ZMod p) - Polynomial.X) =
          g %ₘ (Polynomial.X ^ Fintype.card (ZMod p) - Polynomial.X))
    have hgx := (heq x).symm
    rw [show r = Polynomial.C (r.coeff 0) from hrC, Polynomial.eval_C] at hgx
    exact hgx

/-- For prime $p$, if `g.natDegree < p - 1`, then the sum of `g.eval x` over $\mathrm{ZMod}\, p$
vanishes in $\mathrm{ZMod}\, p$. -/
theorem sum_eval_eq_zero_of_natDegree_lt_sub_one {p : ℕ} [hp : Fact p.Prime]
    {g : Polynomial (ZMod p)} (hdeg : g.natDegree < p - 1) :
    ∑ x : ZMod p, g.eval x = 0 := by
  rw [FiniteField.sum_eval_eq_zero_iff_natDegree_modByMonic_le, ZMod.card p]
  have hltp : g.natDegree < p := lt_of_lt_of_le hdeg (Nat.sub_le p 1)
  rw [modByMonic_X_pow_sub_X_eq_self hltp]
  have hp2 : 2 ≤ p := hp.out.two_le
  omega

end ValueSums

section PropOneThird

private lemma card_filter_eval_eq_le_natDegree {p : ℕ} [Fact p.Prime]
    {g : Polynomial (ZMod p)} (hnc : ¬ IsConstPolyFun g) (c : ZMod p) :
    #(Finset.univ.filter fun x : ZMod p ↦ g.eval x = c) ≤ g.natDegree := by
  have hne : g - Polynomial.C c ≠ 0 := by
    intro h0
    apply hnc
    refine ⟨c, fun x ↦ ?_⟩
    have hx := congrArg (Polynomial.eval x) h0
    simpa [sub_eq_zero] using hx
  have hsub : #(Finset.univ.filter fun x : ZMod p ↦ g.eval x = c) ≤
      (g - Polynomial.C c).natDegree := by
    refine Polynomial.card_le_degree_of_subset_roots (p := g - Polynomial.C c) ?_
    intro x hx
    rw [Finset.mem_val, Finset.mem_filter] at hx
    rw [Polynomial.mem_roots hne, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C,
      sub_eq_zero]
    exact hx.2
  simpa [Polynomial.natDegree_sub_C] using hsub

private lemma eval_modByMonic_X_pow_sub_X {p : ℕ} [Fact p.Prime]
    (g : Polynomial (ZMod p)) (x : ZMod p) :
    (g %ₘ (Polynomial.X ^ p - Polynomial.X)).eval x = g.eval x := by
  have hdiv := congrArg (Polynomial.eval x)
    (Polynomial.modByMonic_add_div g (Polynomial.X ^ p - Polynomial.X))
  have hx : (Polynomial.X ^ p - Polynomial.X : Polynomial (ZMod p)).eval x = 0 := by
    simp [ZMod.pow_card]
  simpa [hx] using hdiv

/-- If the lifted value sum of $g \in (\mathrm{ZMod}\, p)[X]$ over $\mathrm{ZMod}\, p$ equals $p$
for an odd prime $p$, then either $p - 1 \le 3 \cdot \mathrm{natDegree}(g)$ or $g$ induces a
constant function. -/
theorem prop_polyValueSum_natDegree_ge {p : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p)
    {g : Polynomial (ZMod p)} (hsum : polyValueSum p g = p) :
    p - 1 ≤ 3 * g.natDegree ∨ IsConstPolyFun g := by
  classical
  by_cases hconst : IsConstPolyFun g
  · exact Or.inr hconst
  refine Or.inl ?_
  by_contra! hlt
  let S0 : Finset (ZMod p) := Finset.univ.filter fun x ↦ g.eval x = 0
  let S1 : Finset (ZMod p) := Finset.univ.filter fun x ↦ g.eval x = 1
  have hS0_le : #S0 ≤ g.natDegree := card_filter_eval_eq_le_natDegree hconst 0
  have hS1_le : #S1 ≤ g.natDegree := card_filter_eval_eq_le_natDegree hconst 1
  have hpt : ∀ x : ZMod p,
      (if x ∈ S0 then 0 else 1) + (if x ∈ S0 ∪ S1 then 0 else 1) ≤ (g.eval x).val := by
    intro x
    by_cases hx0 : g.eval x = 0
    · have hm0 : x ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx0⟩
      have hm01 : x ∈ S0 ∪ S1 := Finset.mem_union_left S1 hm0
      simp [hm0, hm01]
    · have hnm0 : x ∉ S0 := fun h ↦ hx0 (Finset.mem_filter.mp h).2
      have hval1 : 1 ≤ (g.eval x).val := by
        by_contra h0
        have hv0 : (g.eval x).val = 0 := by omega
        apply hx0
        rw [← ZMod.natCast_zmod_val (g.eval x), hv0, Nat.cast_zero]
      by_cases hx1 : g.eval x = 1
      · have hm1 : x ∈ S1 := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx1⟩
        have hm01 : x ∈ S0 ∪ S1 := Finset.mem_union_right S0 hm1
        simp [hnm0, hm01, hval1]
      · have hnm1 : x ∉ S1 := fun h ↦ hx1 (Finset.mem_filter.mp h).2
        have hnm01 : x ∉ S0 ∪ S1 := fun h ↦ by
          rcases Finset.mem_union.mp h with h0 | h1
          · exact hnm0 h0
          · exact hnm1 h1
        have hval2 : 2 ≤ (g.eval x).val := by
          by_contra hvlt
          have hcases : (g.eval x).val = 0 ∨ (g.eval x).val = 1 := by omega
          rcases hcases with hv0 | hv1
          · apply hx0
            rw [← ZMod.natCast_zmod_val (g.eval x), hv0, Nat.cast_zero]
          · apply hx1
            rw [← ZMod.natCast_zmod_val (g.eval x), hv1, Nat.cast_one]
        simp [hnm0, hnm01, hval2]
  have hsum_ge : ∑ x : ZMod p, ((if x ∈ S0 then 0 else 1) + (if x ∈ S0 ∪ S1 then 0 else 1)) ≤
      polyValueSum p g := by
    rw [polyValueSum_def]
    exact Finset.sum_le_sum fun x _ ↦ hpt x
  rw [Finset.sum_add_distrib] at hsum_ge
  have hcard : #(Finset.univ : Finset (ZMod p)) = p := ZMod.card p
  have hcompl : ∀ A : Finset (ZMod p), ∑ x : ZMod p, (if x ∈ A then 0 else 1) = p - #A := by
    intro A
    have hall : ∑ x : ZMod p, (if x ∈ A then (0 : ℕ) else 1) = ∑ _x ∈ Aᶜ, (1 : ℕ) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
      congr 1
      ext x
      simp
    rw [hall, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_compl, ZMod.card p]
  rw [hcompl S0, hcompl (S0 ∪ S1), hsum] at hsum_ge
  have hS01_le : #(S0 ∪ S1) ≤ 2 * g.natDegree :=
    (Finset.card_union_le S0 S1).trans (by omega)
  have hS0_le_p : #S0 ≤ p := (Finset.card_le_univ S0).trans_eq hcard
  have hS01_le_p : #(S0 ∪ S1) ≤ p := (Finset.card_le_univ (S0 ∪ S1)).trans_eq hcard
  omega

/-- Remainder version of `prop_polyValueSum_natDegree_ge`: if `polyValueSum p g = p` for an odd
prime $p$, then either $p - 1 \le 3 \cdot \mathrm{natDegree}(g \bmod (X^p - X))$ or $g$ induces a
constant function. -/
theorem prop_polyValueSum_natDegree_modByMonic_ge {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    {g : Polynomial (ZMod p)} (hsum : polyValueSum p g = p) :
    p - 1 ≤ 3 * (g %ₘ (Polynomial.X ^ p - Polynomial.X)).natDegree ∨ IsConstPolyFun g := by
  let r := g %ₘ (Polynomial.X ^ p - Polynomial.X)
  have heval_r : ∀ x : ZMod p, r.eval x = g.eval x := eval_modByMonic_X_pow_sub_X g
  have hsum_r : polyValueSum p r = p := by
    rw [polyValueSum_def]
    calc
      ∑ x : ZMod p, (r.eval x).val = ∑ x : ZMod p, (g.eval x).val :=
        Finset.sum_congr rfl fun x _ ↦ by rw [heval_r x]
      _ = polyValueSum p g := (polyValueSum_def p g).symm
      _ = p := hsum
  have hconst_iff : IsConstPolyFun r ↔ IsConstPolyFun g := by
    simp only [isConstPolyFun_iff, heval_r]
  rcases prop_polyValueSum_natDegree_ge hp2 hsum_r with hdeg | hconst
  · exact Or.inl hdeg
  · exact Or.inr (hconst_iff.mp hconst)

/-- Division form of `prop_polyValueSum_natDegree_ge`: if `polyValueSum p g = p` for an odd prime
$p$, then $(p - 1) / 3 \le \mathrm{natDegree}(g)$ or $g$ induces a constant function. -/
theorem prop_polyValueSum_div_three {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    {g : Polynomial (ZMod p)} (hsum : polyValueSum p g = p) :
    (p - 1) / 3 ≤ g.natDegree ∨ IsConstPolyFun g := by
  rcases prop_polyValueSum_natDegree_ge hp2 hsum with hdeg | hconst
  · exact Or.inl (Nat.div_le_of_le_mul hdeg)
  · exact Or.inr hconst

/-- If `polyPuncturedValueSum p g = p` and `g.natDegree < p - 1`, then `g.eval 0 = 0` and hence
`polyValueSum p g = p`. -/
theorem polyValueSum_eq_of_punctured_eq {p : ℕ} [Fact p.Prime]
    {g : Polynomial (ZMod p)} (hsum : polyPuncturedValueSum p g = p)
    (hdeg : g.natDegree < p - 1) :
    polyValueSum p g = p := by
  have hzero : ∑ x : ZMod p, g.eval x = 0 :=
    sum_eval_eq_zero_of_natDegree_lt_sub_one hdeg
  have hsplit : ∑ x : ZMod p, g.eval x =
      g.eval 0 + ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, g.eval x :=
    (Finset.add_sum_erase Finset.univ (fun x : ZMod p ↦ g.eval x) (Finset.mem_univ 0)).symm
  have hcast : (∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, g.eval x) = 0 := by
    rw [← cast_polyPuncturedValueSum_eq_sum, hsum, ZMod.natCast_self]
  have heval0 : g.eval 0 = 0 := by
    rw [hsplit, hcast, add_zero] at hzero
    exact hzero
  rw [polyValueSum_eq_val_add_punctured, heval0, ZMod.val_zero, zero_add, hsum]

/-- Punctured-sum version of `prop_polyValueSum_natDegree_ge`: if `polyPuncturedValueSum p g = p`
for an odd prime $p$, then $p - 1 \le 3 \cdot \mathrm{natDegree}(g)$ or $g$ induces a constant
function. -/
theorem prop_polyPuncturedValueSum_natDegree_ge {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    {g : Polynomial (ZMod p)} (hsum : polyPuncturedValueSum p g = p) :
    p - 1 ≤ 3 * g.natDegree ∨ IsConstPolyFun g := by
  by_cases hdeg : p - 1 ≤ 3 * g.natDegree
  · exact Or.inl hdeg
  · have hlt : g.natDegree < p - 1 := by omega
    exact prop_polyValueSum_natDegree_ge hp2 (polyValueSum_eq_of_punctured_eq hsum hlt)

/-- Remainder version of `prop_polyPuncturedValueSum_natDegree_ge`: if
`polyPuncturedValueSum p g = p` for an odd prime $p$, then either
$p - 1 \le 3 \cdot \mathrm{natDegree}(g \bmod (X^p - X))$ or $g$ induces a constant function. -/
theorem prop_polyPuncturedValueSum_natDegree_modByMonic_ge {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    {g : Polynomial (ZMod p)} (hsum : polyPuncturedValueSum p g = p) :
    p - 1 ≤ 3 * (g %ₘ (Polynomial.X ^ p - Polynomial.X)).natDegree ∨ IsConstPolyFun g := by
  let r := g %ₘ (Polynomial.X ^ p - Polynomial.X)
  have heval_r : ∀ x : ZMod p, r.eval x = g.eval x := eval_modByMonic_X_pow_sub_X g
  have hsum_r : polyPuncturedValueSum p r = p := by
    rw [polyPuncturedValueSum_def]
    calc
      ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, (r.eval x).val =
          ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, (g.eval x).val :=
        Finset.sum_congr rfl fun x _ ↦ by rw [heval_r x]
      _ = polyPuncturedValueSum p g := (polyPuncturedValueSum_def p g).symm
      _ = p := hsum
  have hconst_iff : IsConstPolyFun r ↔ IsConstPolyFun g := by
    simp only [isConstPolyFun_iff, heval_r]
  rcases prop_polyPuncturedValueSum_natDegree_ge hp2 hsum_r with hdeg | hconst
  · exact Or.inl hdeg
  · exact Or.inr (hconst_iff.mp hconst)

/-- Division form of `prop_polyPuncturedValueSum_natDegree_ge`. -/
theorem prop_polyPuncturedValueSum_div_three {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    {g : Polynomial (ZMod p)} (hsum : polyPuncturedValueSum p g = p) :
    (p - 1) / 3 ≤ g.natDegree ∨ IsConstPolyFun g := by
  rcases prop_polyPuncturedValueSum_natDegree_ge hp2 hsum with hdeg | hconst
  · exact Or.inl (Nat.div_le_of_le_mul hdeg)
  · exact Or.inr hconst

end PropOneThird

end Papers.arxiv_2212_12823
