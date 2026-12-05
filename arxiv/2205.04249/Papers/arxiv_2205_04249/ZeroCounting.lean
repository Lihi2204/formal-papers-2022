module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Gauss's proof of
   Descartes's rule of signs", arXiv:2205.04249 (v1), https://arxiv.org/abs/2205.04249. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import Mathlib.Basic.Real.Basic

import PaperLib.Algebra.Polynomial.RuleOfSigns
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Taylor
import TauCeti.Algebra.Polynomial.Roots
import TauCeti.Data.List.SignVariations

/-!
# Zero-Counting Functions for Real Polynomials

This module formalizes the zero-counting definitions and elementary identities from Section 2
(*Counting zeros*) of Melvyn B. Nathanson, *Gauss's proof of Descartes's rule of signs*
(`arXiv:2205.04249v1`, `main.tex`, lines 390–454).

All root-counting functions are built directly on Mathlib's canonical `Polynomial.roots` and
`Polynomial.rootMultiplicity` over `ℝ[X]`.

## Main declarations

* `Papers.arxiv_2205_04249.zeroCountIoo`, `Papers.arxiv_2205_04249.zeroCountIoc`,
  `Papers.arxiv_2205_04249.zeroCountIco`, `Papers.arxiv_2205_04249.zeroCountPos`,
  `Papers.arxiv_2205_04249.zeroCountNeg`, `Papers.arxiv_2205_04249.zeroCountGt`:
  multiplicity-weighted real root counts on `(a, b)`, `(a, b]`, `[a, b)`, `(0, ∞)`, `(-∞, 0)`,
  and `(a, ∞)`, together with their `Finset.sum` characterizations in terms of
  `Polynomial.rootMultiplicity`.
* `Papers.arxiv_2205_04249.zeroCountNeg_eq_zeroCountPos_comp_neg_X`: reflection identity
  `Z_f(-∞, 0) = Z_{f(-x)}(0, ∞)`.
* `Papers.arxiv_2205_04249.zeroCountIoc_add_zeroCountGt`,
  `Papers.arxiv_2205_04249.zeroCountIoc_eq_sub_zeroCountGt`: interval subtraction identity
  `Z_f(a, b] = Z_f(a, ∞) - Z_f(b, ∞)`.
* `Papers.arxiv_2205_04249.zeroCountGt_eq_zeroCountPos_comp_add_C`,
  `Papers.arxiv_2205_04249.zeroCountIoc_eq_sub_shifted`: shift identities
  `Z_f(a, ∞) = Z_{f(x+a)}(0, ∞)` and `Z_f(a, b] = Z_{f(x+a)}(0, ∞) - Z_{f(x+b)}(0, ∞)`.
* `Papers.arxiv_2205_04249.exists_X_pow_mul_eval_zero_ne_zero`: factoring out `X ^ μ_f(0)`
  reduces nonzero root counting to polynomials with nonzero constant term.

## Source correspondence

* `main.tex` (`arXiv:2205.04249v1`, Section 2, lines 390–454):
  - Lines 391–409: `zeroCountIoo`, `zeroCountIoc`, `zeroCountIco`, `zeroCountPos`,
    `zeroCountNeg`, `zeroCountGt` and their `*_eq_sum_rootMultiplicity` formulas.
  - Lines 411–416: `zeroCountNeg_eq_zeroCountPos_comp_neg_X`.
  - Lines 417–420: `zeroCountIoc_add_zeroCountGt`,
    `zeroCountIoc_eq_sub_zeroCountGt`, `zeroCountIoc_eq_sub_zeroCountGt_int`.
  - Lines 422–438: `zeroCountGt_eq_zeroCountPos_comp_add_C`,
    `zeroCountIoc_eq_sub_shifted`, `zeroCountIoc_eq_sub_shifted_int`.
  - Lines 445–453: `exists_X_pow_mul_eval_zero_ne_zero`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Theorem 2 in Section 2).
-/

public section

namespace Papers.arxiv_2205_04249

open Polynomial

/-! ### 1. Zero-Counting Functions and Multiplicity-Sum Characterizations -/

/-- Number of real roots of `f` (counted with multiplicity) in the open interval `(a, b)`,
written `Z_f(a, b)`. -/
noncomputable def zeroCountIoo (f : ℝ[X]) (a b : ℝ) : ℕ :=
  f.roots.countP (fun r ↦ a < r ∧ r < b)

/-- Definitional equality for `zeroCountIoo`. -/
theorem zeroCountIoo_def (f : ℝ[X]) (a b : ℝ) :
    zeroCountIoo f a b = f.roots.countP (fun r ↦ a < r ∧ r < b) := by
  rfl

/-- Number of real roots of `f` (counted with multiplicity) in the half-open interval `(a, b]`,
written `Z_f(a, b]`. -/
noncomputable def zeroCountIoc (f : ℝ[X]) (a b : ℝ) : ℕ :=
  f.roots.countP (fun r ↦ a < r ∧ r ≤ b)

/-- Definitional equality for `zeroCountIoc`. -/
theorem zeroCountIoc_def (f : ℝ[X]) (a b : ℝ) :
    zeroCountIoc f a b = f.roots.countP (fun r ↦ a < r ∧ r ≤ b) := by
  rfl

/-- Number of real roots of `f` (counted with multiplicity) in the half-open interval `[a, b)`,
written `Z_f[a, b)`. -/
noncomputable def zeroCountIco (f : ℝ[X]) (a b : ℝ) : ℕ :=
  f.roots.countP (fun r ↦ a ≤ r ∧ r < b)

/-- Definitional equality for `zeroCountIco`. -/
theorem zeroCountIco_def (f : ℝ[X]) (a b : ℝ) :
    zeroCountIco f a b = f.roots.countP (fun r ↦ a ≤ r ∧ r < b) := by
  rfl

/-- Number of strictly positive real roots of `f` (counted with multiplicity),
written `Z_f(0, ∞)`. -/
noncomputable def zeroCountPos (f : ℝ[X]) : ℕ :=
  f.roots.countP (0 < ·)

/-- Definitional equality for `zeroCountPos`. -/
theorem zeroCountPos_def (f : ℝ[X]) :
    zeroCountPos f = f.roots.countP (0 < ·) := by
  rfl

/-- Number of strictly negative real roots of `f` (counted with multiplicity),
written `Z_f(-∞, 0)`. -/
noncomputable def zeroCountNeg (f : ℝ[X]) : ℕ :=
  f.roots.countP (· < 0)

/-- Definitional equality for `zeroCountNeg`. -/
theorem zeroCountNeg_def (f : ℝ[X]) :
    zeroCountNeg f = f.roots.countP (· < 0) := by
  rfl

/-- Number of real roots of `f` strictly greater than `a` (counted with multiplicity),
written `Z_f(a, ∞)`. -/
noncomputable def zeroCountGt (f : ℝ[X]) (a : ℝ) : ℕ :=
  f.roots.countP (a < ·)

/-- Definitional equality for `zeroCountGt`. -/
theorem zeroCountGt_def (f : ℝ[X]) (a : ℝ) :
    zeroCountGt f a = f.roots.countP (a < ·) := by
  rfl

@[simp]
theorem zeroCountGt_zero (f : ℝ[X]) : zeroCountGt f 0 = zeroCountPos f := by
  rfl

@[simp]
theorem zeroCountPos_zero : zeroCountPos (0 : ℝ[X]) = 0 := by
  simp [zeroCountPos_def]

@[simp]
theorem zeroCountPos_C_mul (f : ℝ[X]) {c : ℝ} (hc : c ≠ 0) :
    zeroCountPos (C c * f) = zeroCountPos f := by
  simp [zeroCountPos_def, roots_C_mul f hc]

private lemma countP_roots_eq_sum_rootMultiplicity (f : ℝ[X]) (p : ℝ → Prop) [DecidablePred p] :
    f.roots.countP p = ∑ r ∈ f.roots.toFinset.filter p, f.rootMultiplicity r := by
  classical
  rw [Multiset.countP_eq_card_filter, ← Multiset.toFinset_sum_count_eq]
  have htoFinset : (f.roots.filter p).toFinset = f.roots.toFinset.filter p := by
    ext x
    simp
  rw [htoFinset]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_filter] at hr
  rw [Multiset.count_filter_of_pos hr.2, count_roots]

/-- `Z_f(a, b)` equals the sum of root multiplicities over the roots of `f` in `(a, b)`. -/
theorem zeroCountIoo_eq_sum_rootMultiplicity (f : ℝ[X]) (a b : ℝ) :
    zeroCountIoo f a b =
      ∑ r ∈ f.roots.toFinset.filter (fun r ↦ a < r ∧ r < b), f.rootMultiplicity r := by
  classical
  simpa [zeroCountIoo_def] using
    countP_roots_eq_sum_rootMultiplicity f (fun r ↦ a < r ∧ r < b)

/-- `Z_f(a, b]` equals the sum of root multiplicities over the roots of `f` in `(a, b]`. -/
theorem zeroCountIoc_eq_sum_rootMultiplicity (f : ℝ[X]) (a b : ℝ) :
    zeroCountIoc f a b =
      ∑ r ∈ f.roots.toFinset.filter (fun r ↦ a < r ∧ r ≤ b), f.rootMultiplicity r := by
  classical
  simpa [zeroCountIoc_def] using
    countP_roots_eq_sum_rootMultiplicity f (fun r ↦ a < r ∧ r ≤ b)

/-- `Z_f[a, b)` equals the sum of root multiplicities over the roots of `f` in `[a, b)`. -/
theorem zeroCountIco_eq_sum_rootMultiplicity (f : ℝ[X]) (a b : ℝ) :
    zeroCountIco f a b =
      ∑ r ∈ f.roots.toFinset.filter (fun r ↦ a ≤ r ∧ r < b), f.rootMultiplicity r := by
  classical
  simpa [zeroCountIco_def] using
    countP_roots_eq_sum_rootMultiplicity f (fun r ↦ a ≤ r ∧ r < b)

/-- `Z_f(0, ∞)` equals the sum of root multiplicities over the positive roots of `f`. -/
theorem zeroCountPos_eq_sum_rootMultiplicity (f : ℝ[X]) :
    zeroCountPos f = ∑ r ∈ f.roots.toFinset.filter (0 < ·), f.rootMultiplicity r := by
  classical
  simpa [zeroCountPos_def] using countP_roots_eq_sum_rootMultiplicity f (0 < ·)

/-- `Z_f(-∞, 0)` equals the sum of root multiplicities over the negative roots of `f`. -/
theorem zeroCountNeg_eq_sum_rootMultiplicity (f : ℝ[X]) :
    zeroCountNeg f = ∑ r ∈ f.roots.toFinset.filter (· < 0), f.rootMultiplicity r := by
  classical
  simpa [zeroCountNeg_def] using countP_roots_eq_sum_rootMultiplicity f (· < 0)

/-! ### 2. Reflection, Subtraction, Shift, and Reduction to Nonzero Constant Term -/

/-- Reflection identity: the negative roots of `f(x)` correspond with multiplicity to the
positive roots of `g(x) = f(-x)`. -/
theorem zeroCountNeg_eq_zeroCountPos_comp_neg_X (f : ℝ[X]) :
    zeroCountNeg f = zeroCountPos (f.comp (-X)) := by
  rw [zeroCountNeg_def, zeroCountPos_def]
  exact Polynomial.roots_countP_neg_eq_pos_comp_neg_X f

/-- Additive interval decomposition: for `a < b`, `Z_f(a, b] + Z_f(b, ∞) = Z_f(a, ∞)`. -/
theorem zeroCountIoc_add_zeroCountGt (f : ℝ[X]) {a b : ℝ} (hab : a < b) :
    zeroCountIoc f a b + zeroCountGt f b = zeroCountGt f a := by
  classical
  rw [zeroCountIoc_def, zeroCountGt_def, zeroCountGt_def,
    Multiset.countP_eq_card_filter, Multiset.countP_eq_card_filter,
    Multiset.countP_eq_card_filter, ← Multiset.card_add]
  congr 1
  have hpart :
      f.roots.filter (a < ·) =
        (f.roots.filter (a < ·)).filter (· ≤ b) +
          (f.roots.filter (a < ·)).filter (fun r ↦ ¬ r ≤ b) :=
    (Multiset.filter_add_not (· ≤ b) (f.roots.filter (a < ·))).symm
  rw [hpart, Multiset.filter_filter, Multiset.filter_filter]
  congr 1
  · exact Multiset.filter_congr fun r _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h2, h1⟩ ↦ ⟨h1, h2⟩⟩
  · exact Multiset.filter_congr fun r _ ↦
      ⟨fun hrb ↦ ⟨not_le.mpr hrb, hab.trans hrb⟩, fun ⟨hnb, _⟩ ↦ lt_of_not_ge hnb⟩

/-- Interval subtraction identity: for `a < b`, `Z_f(a, b] = Z_f(a, ∞) - Z_f(b, ∞)`. -/
theorem zeroCountIoc_eq_sub_zeroCountGt (f : ℝ[X]) {a b : ℝ} (hab : a < b) :
    zeroCountIoc f a b = zeroCountGt f a - zeroCountGt f b := by
  have h := zeroCountIoc_add_zeroCountGt f hab
  omega

/-- Integer form of the interval subtraction identity: for `a < b`,
`(Z_f(a, b] : ℤ) = (Z_f(a, ∞) : ℤ) - (Z_f(b, ∞) : ℤ)`. -/
theorem zeroCountIoc_eq_sub_zeroCountGt_int (f : ℝ[X]) {a b : ℝ} (hab : a < b) :
    (zeroCountIoc f a b : ℤ) = (zeroCountGt f a : ℤ) - (zeroCountGt f b : ℤ) := by
  have h := zeroCountIoc_add_zeroCountGt f hab
  omega

/-- Translation identity: setting `g(x) = f(x + a)` gives `Z_f(a, ∞) = Z_g(0, ∞)`. -/
theorem zeroCountGt_eq_zeroCountPos_comp_add_C (f : ℝ[X]) (a : ℝ) :
    zeroCountGt f a = zeroCountPos (f.comp (X + C a)) := by
  classical
  rw [zeroCountGt_def, zeroCountPos_def, ← taylor_apply, Polynomial.roots_taylor,
    Multiset.countP_map, ← Multiset.countP_eq_card_filter]
  exact Multiset.countP_congr rfl fun r _ ↦ propext sub_pos.symm

/-- Shifted interval identity: for `a < b`, setting `g(x) = f(x + a)` and `h(x) = f(x + b)`
yields `Z_f(a, b] = Z_g(0, ∞) - Z_h(0, ∞)`. -/
theorem zeroCountIoc_eq_sub_shifted (f : ℝ[X]) {a b : ℝ} (hab : a < b) :
    zeroCountIoc f a b =
      zeroCountPos (f.comp (X + C a)) - zeroCountPos (f.comp (X + C b)) := by
  rw [zeroCountIoc_eq_sub_zeroCountGt f hab,
    zeroCountGt_eq_zeroCountPos_comp_add_C f a,
    zeroCountGt_eq_zeroCountPos_comp_add_C f b]

/-- Integer form of the shifted interval identity: for `a < b`,
`(Z_f(a, b] : ℤ) = (Z_{f(x+a)}(0, ∞) : ℤ) - (Z_{f(x+b)}(0, ∞) : ℤ)`. -/
theorem zeroCountIoc_eq_sub_shifted_int (f : ℝ[X]) {a b : ℝ} (hab : a < b) :
    (zeroCountIoc f a b : ℤ) =
      (zeroCountPos (f.comp (X + C a)) : ℤ) - (zeroCountPos (f.comp (X + C b)) : ℤ) := by
  rw [zeroCountIoc_eq_sub_zeroCountGt_int f hab,
    zeroCountGt_eq_zeroCountPos_comp_add_C f a,
    zeroCountGt_eq_zeroCountPos_comp_add_C f b]

/-- Factoring out `X ^ μ` (where `μ = f.rootMultiplicity 0`) writes every nonzero polynomial
`f : ℝ[X]` as `X ^ μ * ℓ` with `ℓ.natDegree = f.natDegree - μ`, `ℓ.eval 0 ≠ 0`, identical
multiplicities at every nonzero point, identical positive/negative root counts, and identical
coefficient sign variations. -/
theorem exists_X_pow_mul_eval_zero_ne_zero {f : ℝ[X]} (hf : f ≠ 0) :
    let μ := f.rootMultiplicity 0
    ∃ ℓ : ℝ[X],
      f = X ^ μ * ℓ ∧
      ℓ.natDegree = f.natDegree - μ ∧
      ℓ.eval 0 ≠ 0 ∧
      (∀ r : ℝ, r ≠ 0 → f.rootMultiplicity r = ℓ.rootMultiplicity r) ∧
      zeroCountPos f = zeroCountPos ℓ ∧
      zeroCountNeg f = zeroCountNeg ℓ ∧
      f.signVariations = ℓ.signVariations := by
  intro μ
  set ℓ : ℝ[X] := f /ₘ (X - C (0 : ℝ)) ^ μ
  have hfac : f = X ^ μ * ℓ := by
    have h := pow_mul_divByMonic_rootMultiplicity_eq f 0
    simpa [ℓ, μ] using h.symm
  have hℓ_ne : ℓ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hfac
    exact hf hfac
  have hℓ0 : ℓ.eval 0 ≠ 0 := by
    intro h0
    have hdvd : (X - C (0 : ℝ)) ∣ ℓ := dvd_iff_isRoot.mpr h0
    rcases hdvd with ⟨q, hq⟩
    have hdvd' : (X - C (0 : ℝ)) ^ (μ + 1) ∣ f := by
      refine ⟨q, ?_⟩
      rw [hfac, hq]
      simp [pow_succ, mul_assoc]
    have hle := (le_rootMultiplicity_iff hf).mpr hdvd'
    omega
  have hdeg_add : f.natDegree = μ + ℓ.natDegree := by
    conv_lhs => rw [hfac]
    rw [natDegree_mul (pow_ne_zero μ X_ne_zero) hℓ_ne, natDegree_X_pow]
  have hdeg : ℓ.natDegree = f.natDegree - μ := by
    omega
  have hmult : ∀ r : ℝ, r ≠ 0 → f.rootMultiplicity r = ℓ.rootMultiplicity r := by
    intro r hr
    conv_lhs => rw [hfac]
    rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero μ X_ne_zero) hℓ_ne)]
    have hX : (X ^ μ : ℝ[X]).rootMultiplicity r = 0 := by
      apply rootMultiplicity_eq_zero
      simp [hr]
    rw [hX, zero_add]
  have hroots : f.roots = μ • {0} + ℓ.roots := by
    conv_lhs => rw [hfac]
    rw [roots_mul (mul_ne_zero (pow_ne_zero μ X_ne_zero) hℓ_ne), roots_X_pow]
  have hpos : zeroCountPos f = zeroCountPos ℓ := by
    rw [zeroCountPos_def, zeroCountPos_def, hroots, Multiset.countP_add, Multiset.countP_nsmul]
    have h0 : Multiset.countP (fun x : ℝ ↦ 0 < x) ({0} : Multiset ℝ) = 0 := by
      change Multiset.countP (fun x : ℝ ↦ 0 < x) ((0 : ℝ) ::ₘ 0) = 0
      rw [Multiset.countP_cons_of_neg _ (lt_irrefl 0), Multiset.countP_zero]
    rw [h0, mul_zero, zero_add]
  have hneg : zeroCountNeg f = zeroCountNeg ℓ := by
    rw [zeroCountNeg_def, zeroCountNeg_def, hroots, Multiset.countP_add, Multiset.countP_nsmul]
    have h0 : Multiset.countP (fun x : ℝ ↦ x < 0) ({0} : Multiset ℝ) = 0 := by
      change Multiset.countP (fun x : ℝ ↦ x < 0) ((0 : ℝ) ::ₘ 0) = 0
      rw [Multiset.countP_cons_of_neg (p := (· < 0)) _ (lt_irrefl 0), Multiset.countP_zero]
    rw [h0, mul_zero, zero_add]
  have hvar : f.signVariations = ℓ.signVariations := by
    rw [Polynomial.signVariations_eq_signVariations_map_coeff hf,
      Polynomial.signVariations_eq_signVariations_map_coeff hℓ_ne]
    have hlist :
        (List.range (f.natDegree + 1)).map f.coeff =
          List.replicate μ (0 : ℝ) ++ (List.range (ℓ.natDegree + 1)).map ℓ.coeff := by
      refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ ↦ ?_
      simp only [List.getElem_map, List.getElem_range]
      by_cases hiμ : i < μ
      · rw [List.getElem_append_left (by simpa using hiμ), List.getElem_replicate]
        rw [hfac, coeff_X_pow_mul']
        simp [Nat.not_le.mpr hiμ]
      · have hle : μ ≤ i := Nat.le_of_not_lt hiμ
        rw [List.getElem_append_right (by simpa using hle)]
        simp only [List.length_replicate, List.getElem_map, List.getElem_range]
        rw [hfac, coeff_X_pow_mul']
        simp [hle]
    have hzero : ∀ x ∈ List.replicate μ (0 : ℝ), x = 0 := fun _ hx ↦ List.eq_of_mem_replicate hx
    rw [hlist, List.signVariations_append, List.lastSign_eq_zero_iff.mpr hzero,
      List.signVariations_eq_zero_of_forall_eq_zero hzero]
    simp
  exact ⟨ℓ, hfac, hdeg, hℓ0, hmult, hpos, hneg, hvar⟩

end Papers.arxiv_2205_04249
