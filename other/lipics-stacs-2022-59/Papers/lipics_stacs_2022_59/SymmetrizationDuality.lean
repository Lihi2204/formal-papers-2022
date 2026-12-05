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

public import CslibFrontier.Computability.QueryComplexity.ApproximateDegree
public import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
public import Papers.lipics_stacs_2022_59.MonomialApprox
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetrization, LP Duality, and Properties of $p_w$

This module formalizes Section 6 and Appendix B of the paper:
- **Indistinguishability vs. low-degree polynomials** (`isIndistinguishable_iff_expect_lowDegree`).
- **Claim 12** (`claim12_lp_duality`, `claim12_lp_duality_strict`,
  `claim12_literal_counterexample`): LP duality between polynomial approximation error /
  approximate degree (`Cslib.QueryComplexity.approxDegree`) and $j$-wise indistinguishable
  distributions, proved algebraically via
  `CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming`.
- **Fact 13** (`fact13_symmWeightPoly`): Minsky–Papert symmetrization polynomial $p_w(t)$ of
  $Q_w(x|_S)$, its hypergeometric evaluation on $D_n^{\text{out}}$, and its root factorization
  (Equations (13)–(14)).
- **Corollary 14** (`corollary14_approx_error_lower`, `corollary14_approx_degree_lower`):
  univariate approximation hardness for $p_w$ implies multivariate approximate-degree hardness for
  $Q_w(x|_S)$.
- **Claim 15** (`claim15_leadingCoeff_abs`, `claim15_doubleFactorial_formula`): exact leading
  coefficient $|C_w|$ of $p_w$ and its double-factorial form when $n - k$ is even.
- **Lemma 16** (`lemma16_max_leadingCoeff`, `lemma16_even_formula`): $|C_w|$ is maximized at
  $w = \lfloor k / 2 \rfloor$.
-/

public section

namespace Papers.lipics_stacs_2022_59

open Finset Polynomial Matrix
open Cslib Cslib.BitString
open scoped BigOperators Cslib.Probability.PMF Nat NNReal

/-! ### Characterization of $j$-wise indistinguishability via `lowDegree` -/

private lemma restrictBits_indicator_mem_lowDegree {n : ℕ} (S : Finset (Fin n)) (u : S → Bool) :
    (fun x : BitString n => if restrictBits S x = u then (1 : ℝ) else 0) ∈
      lowDegree ℝ (Fin n) S.card := by
  have hprod :
      (fun x : BitString n => if restrictBits S x = u then (1 : ℝ) else 0) =
        ∏ i ∈ S.attach, fun x : BitString n =>
          if u i = true then bitVal ℝ (x i.1) else 1 - bitVal ℝ (x i.1) := by
    funext x
    rw [Finset.prod_apply]
    by_cases h : restrictBits S x = u
    · simp only [h, ↓reduceIte]
      symm
      refine Finset.prod_eq_one fun i _ => ?_
      have hi : x i.1 = u i := congr_fun h i
      cases hu : u i <;> simp [hi, hu, bitVal]
    · simp only [h, ↓reduceIte]
      have hex : ∃ i : S, x i.1 ≠ u i := by
        by_contra hall
        push Not at hall
        exact h (funext hall)
      obtain ⟨i, hi⟩ := hex
      symm
      refine Finset.prod_eq_zero (Finset.mem_attach S i) ?_
      cases hu : u i <;> cases hx : x i.1 <;> simp_all [bitVal]
  rw [hprod]
  have hcard : S.attach.card * 1 = S.card := by simp
  rw [← hcard]
  refine prod_mem_lowDegree (a := 1) S.attach fun i _ => ?_
  by_cases hu : u i = true
  · simp only [hu, ↓reduceIte]
    exact bitVal_mem_lowDegree i.1
  · simp only [hu]
    exact Submodule.sub_mem _ (one_mem_lowDegree 1) (bitVal_mem_lowDegree i.1)

/-- Two distributions `μ, ν` over `{0, 1}^n` are `j`-wise indistinguishable iff they agree in
expectation on every polynomial of degree at most `j`. -/
theorem isIndistinguishable_iff_expect_lowDegree {n j : ℕ} (μ ν : PMF (BitString n)) :
    IsIndistinguishable j μ ν ↔
      ∀ p ∈ lowDegree ℝ (Fin n) j, pmfExpect μ p = pmfExpect ν p := by
  constructor
  · intro hind p hp
    induction hp using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨S, hS, rfl⟩ := hf
      have hmar := hind S hS
      let g : (S → Bool) → ℝ := fun u => ∏ i : S, bitVal ℝ (u i)
      have hcomp : BitString.monomial ℝ S = g ∘ restrictBits S := by
        funext x
        simp only [BitString.monomial, g, Function.comp, restrictBits_apply]
        exact (Finset.prod_coe_sort S (fun i => bitVal ℝ (x i))).symm
      rw [hcomp, ← pmfExpect_map, ← pmfExpect_map]
      exact congrArg (fun m => pmfExpect m g) hmar
    | zero => simp [pmfExpect_eq_sum]
    | add f₁ f₂ _ _ h1 h2 =>
      change pmfExpect μ (fun x => f₁ x + f₂ x) = pmfExpect ν (fun x => f₁ x + f₂ x)
      rw [pmfExpect_add, pmfExpect_add, h1, h2]
    | smul a f _ hf =>
      change pmfExpect μ (fun x => a * f x) = pmfExpect ν (fun x => a * f x)
      rw [pmfExpect_const_mul, pmfExpect_const_mul, hf]
  · intro hexp S hS
    ext u
    have hmem : (fun x : BitString n => if restrictBits S x = u then (1 : ℝ) else 0) ∈
        lowDegree ℝ (Fin n) j :=
      lowDegree_mono hS (restrictBits_indicator_mem_lowDegree S u)
    have heq := hexp _ hmem
    have hμ : pmfExpect μ (fun x => if restrictBits S x = u then (1 : ℝ) else 0) =
        (marginal μ S u).toReal := by
      have hcomp : (fun x : BitString n => if restrictBits S x = u then (1 : ℝ) else 0) =
          (fun v : S → Bool => if v = u then (1 : ℝ) else 0) ∘ restrictBits S := rfl
      rw [hcomp, ← pmfExpect_map]
      simp only [pmfExpect_eq_sum, marginal_eq_map]
      rw [Finset.sum_eq_single u]
      · simp
      · intro v _ hvu; simp [hvu]
      · intro h; exact (h (Finset.mem_univ u)).elim
    have hν : pmfExpect ν (fun x => if restrictBits S x = u then (1 : ℝ) else 0) =
        (marginal ν S u).toReal := by
      have hcomp : (fun x : BitString n => if restrictBits S x = u then (1 : ℝ) else 0) =
          (fun v : S → Bool => if v = u then (1 : ℝ) else 0) ∘ restrictBits S := rfl
      rw [hcomp, ← pmfExpect_map]
      simp only [pmfExpect_eq_sum, marginal_eq_map]
      rw [Finset.sum_eq_single u]
      · simp
      · intro v _ hvu; simp [hvu]
      · intro h; exact (h (Finset.mem_univ u)).elim
    rw [hμ, hν] at heq
    exact (ENNReal.toReal_eq_toReal_iff' ((marginal μ S).apply_ne_top u)
      ((marginal ν S).apply_ne_top u)).mp heq

/-! ### Section 6: Claim 12 (LP duality between approximate degree and indistinguishability) -/

/-- Helper: construct a `PMF` on a finite type from a nonnegative real function summing to `1`. -/
private noncomputable def pmfOfNonnegSumOne {α : Type*} [Fintype α]
    (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (hsum : ∑ x : α, w x = 1) : PMF α :=
  PMF.ofFintype (fun x => ENNReal.ofReal (w x)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hw x), hsum, ENNReal.ofReal_one]

private lemma pmfOfNonnegSumOne_toReal {α : Type*} [Fintype α]
    (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (hsum : ∑ x : α, w x = 1) (x : α) :
    (pmfOfNonnegSumOne w hw hsum x).toReal = w x := by
  simp [pmfOfNonnegSumOne, ENNReal.toReal_ofReal (hw x)]

/-- Helper: a linear combination of monomials of degree `≤ j` lies in `lowDegree ℝ (Fin n) j`,
and conversely every element of `lowDegree ℝ (Fin n) j` is such a combination. -/
private lemma mem_lowDegree_iff_exists_coeffs {n j : ℕ} (p : BitString n → ℝ) :
    p ∈ lowDegree ℝ (Fin n) j ↔
      ∃ c : {S : Finset (Fin n) // S.card ≤ j} → ℝ,
        p = fun x =>
          ∑ S : {S : Finset (Fin n) // S.card ≤ j}, c S * BitString.monomial ℝ S.1 x := by
  constructor
  · intro hp
    induction hp using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨S, hS, rfl⟩ := hf
      classical
      refine ⟨fun T => if T = ⟨S, hS⟩ then 1 else 0, funext fun x => ?_⟩
      rw [Finset.sum_eq_single ⟨S, hS⟩]
      · simp
      · intro T _ hT; simp [hT]
      · intro h; exact (h (Finset.mem_univ _)).elim
    | zero => exact ⟨0, funext fun x => by simp⟩
    | add f₁ f₂ _ _ h1 h2 =>
      obtain ⟨c₁, rfl⟩ := h1
      obtain ⟨c₂, rfl⟩ := h2
      refine ⟨fun S => c₁ S + c₂ S, funext fun x => ?_⟩
      simp [add_mul, Finset.sum_add_distrib]
    | smul a f _ hf =>
      obtain ⟨c, rfl⟩ := hf
      refine ⟨fun S => a * c S, funext fun x => ?_⟩
      simp [Finset.mul_sum, mul_assoc]
  · rintro ⟨c, rfl⟩
    have hfun :
        (fun x => ∑ S : {S : Finset (Fin n) // S.card ≤ j}, c S * BitString.monomial ℝ S.1 x) =
          ∑ S : {S : Finset (Fin n) // S.card ≤ j}, c S • BitString.monomial ℝ S.1 := by
      funext x; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hfun]
    exact Submodule.sum_mem _ fun S _ => Submodule.smul_mem _ _ (monomial_mem_lowDegree S.2)

/-- **Claim 12 (non-strict LP duality)**: For any `f : BitString n → ℝ`, `j : ℕ`, and `ε : ℝ`,
every degree-`≤ j` polynomial approximation to `f` has error at least `ε / 2` if and only if
there exists a pair of perfectly `j`-wise indistinguishable distributions `μ, ν` over `{0, 1}^n`
such that `E_μ[f] - E_ν[f] ≥ ε`. -/
theorem claim12_lp_duality {n j : ℕ} (f : BitString n → ℝ) (ε : ℝ) :
    (∀ p ∈ lowDegree ℝ (Fin n) j, ∃ x : BitString n, ε / 2 ≤ |p x - f x|) ↔
      ∃ μ ν : PMF (BitString n), IsIndistinguishable j μ ν ∧ ε ≤ signedAdvantage μ ν f := by
  classical
  constructor
  · intro hlb
    let A : Matrix (BitString n ⊕ BitString n)
        ({S : Finset (Fin n) // S.card ≤ j} ⊕ Unit) ℝ := fun r v =>
      match r, v with
      | Sum.inl x, Sum.inl S => BitString.monomial ℝ S.1 x
      | Sum.inl _, Sum.inr () => -1
      | Sum.inr x, Sum.inl S => -BitString.monomial ℝ S.1 x
      | Sum.inr _, Sum.inr () => -1
    let b : (BitString n ⊕ BitString n) → ℝ := Sum.elim f (fun x => -f x)
    let cObj : ({S : Finset (Fin n) // S.card ≤ j} ⊕ Unit) → ℝ := Sum.elim 0 (fun () => -1)
    have hP : ∃ v : ({S : Finset (Fin n) // S.card ≤ j} ⊕ Unit) → ℝ, A *ᵥ v ≤ b := by
      let t₀ : ℝ := ∑ x : BitString n, |f x|
      refine ⟨Sum.elim 0 (fun () => t₀), fun r => ?_⟩
      cases r with
      | inl x =>
        simp only [A, b, mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
          Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add,
          neg_mul, one_mul]
        have hle : |f x| ≤ t₀ :=
          Finset.single_le_sum (fun y _ => abs_nonneg (f y)) (Finset.mem_univ x)
        linarith [neg_abs_le (f x)]
      | inr x =>
        simp only [A, b, mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
          Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add,
          neg_mul, one_mul]
        have hle : |f x| ≤ t₀ :=
          Finset.single_le_sum (fun y _ => abs_nonneg (f y)) (Finset.mem_univ x)
        linarith [le_abs_self (f x)]
    have hbound : ∀ v : ({S : Finset (Fin n) // S.card ≤ j} ⊕ Unit) → ℝ,
        A *ᵥ v ≤ b → cObj ⬝ᵥ v ≤ -(ε / 2) := by
      intro v hv
      let p : BitString n → ℝ := fun x =>
        ∑ S : {S : Finset (Fin n) // S.card ≤ j}, v (Sum.inl S) * BitString.monomial ℝ S.1 x
      have hp : p ∈ lowDegree ℝ (Fin n) j :=
        (mem_lowDegree_iff_exists_coeffs p).mpr ⟨fun S => v (Sum.inl S), rfl⟩
      obtain ⟨x, hx⟩ := hlb p hp
      have h1 : p x - v (Sum.inr ()) ≤ f x := by
        have h := hv (Sum.inl x)
        simp only [A, b, mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
          Sum.elim_inl, neg_mul, one_mul] at h
        have hcomm :
            ∑ S : {S : Finset (Fin n) // S.card ≤ j},
              BitString.monomial ℝ S.1 x * v (Sum.inl S) = p x :=
          Finset.sum_congr rfl fun S _ => mul_comm _ _
        linarith
      have h2 : -p x - v (Sum.inr ()) ≤ -f x := by
        have h := hv (Sum.inr x)
        simp only [A, b, mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
          Sum.elim_inr, neg_mul, one_mul, Finset.sum_neg_distrib] at h
        have hcomm :
            ∑ S : {S : Finset (Fin n) // S.card ≤ j},
              BitString.monomial ℝ S.1 x * v (Sum.inl S) = p x :=
          Finset.sum_congr rfl fun S _ => mul_comm _ _
        linarith
      have htv : |p x - f x| ≤ v (Sum.inr ()) := abs_le.mpr ⟨by linarith, by linarith⟩
      have hobj : cObj ⬝ᵥ v = -v (Sum.inr ()) := by
        simp [cObj, dotProduct, Fintype.sum_sum_type]
      rw [hobj]
      linarith
    obtain ⟨y, hy0, hyA, hyb⟩ := exists_dual_le_of_forall_le A b cObj (-(ε / 2)) hP hbound
    let y₁ : BitString n → ℝ := fun x => y (Sum.inl x)
    let y₂ : BitString n → ℝ := fun x => y (Sum.inr x)
    have hy₁ : ∀ x, 0 ≤ y₁ x := fun x => hy0 (Sum.inl x)
    have hy₂ : ∀ x, 0 ≤ y₂ x := fun x => hy0 (Sum.inr x)
    have hsum_tot : ∑ x : BitString n, y₁ x + ∑ x : BitString n, y₂ x = 1 := by
      have h := congr_fun hyA (Sum.inr ())
      simp only [vecMul, dotProduct, A, cObj, Fintype.sum_sum_type, Sum.elim_inr,
        mul_neg, mul_one, Finset.sum_neg_distrib] at h
      linarith
    have hortho : ∀ S : Finset (Fin n), S.card ≤ j →
        ∑ x : BitString n, y₁ x * BitString.monomial ℝ S x =
          ∑ x : BitString n, y₂ x * BitString.monomial ℝ S x := by
      intro S hS
      have h := congr_fun hyA (Sum.inl ⟨S, hS⟩)
      simp only [vecMul, dotProduct, A, cObj, Fintype.sum_sum_type, Sum.elim_inl,
        Pi.zero_apply, mul_neg, Finset.sum_neg_distrib] at h
      linarith
    have hsum_eq : ∑ x : BitString n, y₁ x = ∑ x : BitString n, y₂ x := by
      have h := hortho ∅ (Nat.zero_le j)
      simpa [monomial_empty] using h
    have hsum1 : ∑ x : BitString n, (2 * y₁ x) = 1 := by
      rw [← Finset.mul_sum]; linarith
    have hsum2 : ∑ x : BitString n, (2 * y₂ x) = 1 := by
      rw [← Finset.mul_sum]; linarith
    let μ : PMF (BitString n) :=
      pmfOfNonnegSumOne (fun x => 2 * y₂ x) (fun x => by linarith [hy₂ x]) hsum2
    let ν : PMF (BitString n) :=
      pmfOfNonnegSumOne (fun x => 2 * y₁ x) (fun x => by linarith [hy₁ x]) hsum1
    refine ⟨μ, ν, ?_, ?_⟩
    · rw [isIndistinguishable_iff_expect_lowDegree]
      intro p hp
      obtain ⟨c, rfl⟩ := (mem_lowDegree_iff_exists_coeffs p).mp hp
      simp only [pmfExpect_eq_sum, μ, ν, pmfOfNonnegSumOne_toReal, Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      have hS := hortho S.1 S.2
      calc
        ∑ x : BitString n, 2 * y₂ x * (c S * BitString.monomial ℝ S.1 x)
            = 2 * c S * ∑ x : BitString n, y₂ x * BitString.monomial ℝ S.1 x := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
        _ = 2 * c S * ∑ x : BitString n, y₁ x * BitString.monomial ℝ S.1 x := by rw [hS]
        _ = ∑ x : BitString n, 2 * y₁ x * (c S * BitString.monomial ℝ S.1 x) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
    · simp only [dotProduct, b, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        mul_neg, Finset.sum_neg_distrib] at hyb
      simp only [signedAdvantage_eq_sub, pmfExpect_eq_sum, μ, ν, pmfOfNonnegSumOne_toReal]
      have h1 : ∑ x : BitString n, 2 * y₂ x * f x = 2 * ∑ x : BitString n, y₂ x * f x := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
      have h2 : ∑ x : BitString n, 2 * y₁ x * f x = 2 * ∑ x : BitString n, y₁ x * f x := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
      linarith
  · rintro ⟨μ, ν, hind, hadv⟩ p hp
    by_contra hcontra
    push Not at hcontra
    have hpeq : pmfExpect μ p = pmfExpect ν p :=
      (isIndistinguishable_iff_expect_lowDegree μ ν).mp hind p hp
    have hdiff : signedAdvantage μ ν f =
        pmfExpect μ (fun x => f x - p x) - pmfExpect ν (fun x => f x - p x) := by
      rw [signedAdvantage_eq_sub, pmfExpect_sub, pmfExpect_sub, hpeq]
      ring
    have hμ_lt : pmfExpect μ (fun x => f x - p x) < ε / 2 := by
      have hsum1 : ∑ x : BitString n, (μ x).toReal = 1 := by
        rw [← ENNReal.toReal_one, ← μ.tsum_coe, tsum_fintype,
          ENNReal.toReal_sum fun a _ => μ.apply_ne_top a]
      have hne : ∃ x₀ : BitString n, 0 < (μ x₀).toReal := by
        by_contra hall
        push Not at hall
        have h0 : ∑ x : BitString n, (μ x).toReal = 0 :=
          Finset.sum_eq_zero fun x _ => le_antisymm (hall x) ENNReal.toReal_nonneg
        linarith
      obtain ⟨x₀, hx₀⟩ := hne
      have hlt : ∑ x : BitString n, (μ x).toReal * (f x - p x) <
          ∑ x : BitString n, (μ x).toReal * (ε / 2) := by
        refine Finset.sum_lt_sum (fun x _ => ?_) ⟨x₀, Finset.mem_univ x₀, ?_⟩
        · have hx := hcontra x
          have : f x - p x < ε / 2 := by linarith [(abs_lt.mp hx).1, (abs_lt.mp hx).2]
          exact mul_le_mul_of_nonneg_left this.le ENNReal.toReal_nonneg
        · have hx := hcontra x₀
          have : f x₀ - p x₀ < ε / 2 := by linarith [(abs_lt.mp hx).1, (abs_lt.mp hx).2]
          exact mul_lt_mul_of_pos_left this hx₀
      rw [← Finset.sum_mul, hsum1, one_mul] at hlt
      exact hlt
    have hν_gt : -(ε / 2) < pmfExpect ν (fun x => f x - p x) := by
      have hsum1 : ∑ x : BitString n, (ν x).toReal = 1 := by
        rw [← ENNReal.toReal_one, ← ν.tsum_coe, tsum_fintype,
          ENNReal.toReal_sum fun a _ => ν.apply_ne_top a]
      have hne : ∃ x₀ : BitString n, 0 < (ν x₀).toReal := by
        by_contra hall
        push Not at hall
        have h0 : ∑ x : BitString n, (ν x).toReal = 0 :=
          Finset.sum_eq_zero fun x _ => le_antisymm (hall x) ENNReal.toReal_nonneg
        linarith
      obtain ⟨x₀, hx₀⟩ := hne
      have hlt : ∑ x : BitString n, (ν x).toReal * (-(ε / 2)) <
          ∑ x : BitString n, (ν x).toReal * (f x - p x) := by
        refine Finset.sum_lt_sum (fun x _ => ?_) ⟨x₀, Finset.mem_univ x₀, ?_⟩
        · have hx := hcontra x
          have : -(ε / 2) < f x - p x := by linarith [(abs_lt.mp hx).1, (abs_lt.mp hx).2]
          exact mul_le_mul_of_nonneg_left this.le ENNReal.toReal_nonneg
        · have hx := hcontra x₀
          have : -(ε / 2) < f x₀ - p x₀ := by linarith [(abs_lt.mp hx).1, (abs_lt.mp hx).2]
          exact mul_lt_mul_of_pos_left this hx₀
      rw [← Finset.sum_mul, hsum1, one_mul] at hlt
      exact hlt
    linarith

/-- **Claim 12 (strict `approxDegree` form)**: For `1 ≤ k`, `ε : ℝ≥0`, and a Boolean function
`F : BooleanFunction n`, `approxDegree (ε / 2) F ≥ k` if and only if there exists a pair of
`(k - 1)`-wise indistinguishable distributions `μ, ν` with distinguishing advantage strictly
greater than `ε`. -/
theorem claim12_lp_duality_strict {n k : ℕ} (hk : 1 ≤ k) (ε : ℝ≥0) (F : BooleanFunction n) :
    k ≤ QueryComplexity.approxDegree (ε / 2) F ↔
      ∃ μ ν : PMF (BitString n), IsIndistinguishable (k - 1) μ ν ∧
        (ε : ℝ) < signedAdvantage μ ν (fun x => bitVal ℝ (F x)) := by
  classical
  let f : BitString n → ℝ := fun x => bitVal ℝ (F x)
  have hiff_approx :
      k ≤ QueryComplexity.approxDegree (ε / 2) F ↔
        ¬∃ p ∈ lowDegree ℝ (Fin n) (k - 1), ∀ x, |p x - f x| ≤ (ε : ℝ) / 2 := by
    constructor
    · rintro hle ⟨p, hp, hpf⟩
      have h := QueryComplexity.approxDegree_le_of_mem_lowDegree (ε := ε / 2) (f := F) hp
        (by simpa [f] using hpf)
      omega
    · intro hno
      by_contra hlt
      have hle : QueryComplexity.approxDegree (ε / 2) F ≤ k - 1 := by omega
      obtain ⟨p, hp, hpf⟩ :=
        QueryComplexity.exists_mem_lowDegree_approxDegree (ε := ε / 2) (f := F)
      exact hno ⟨p, lowDegree_mono hle hp, by simpa [f] using hpf⟩
  rw [hiff_approx]
  constructor
  · intro hno
    let A : Matrix (BitString n ⊕ BitString n) {S : Finset (Fin n) // S.card ≤ k - 1} ℝ :=
      fun r S =>
        match r with
        | Sum.inl x => BitString.monomial ℝ S.1 x
        | Sum.inr x => -BitString.monomial ℝ S.1 x
    let b : (BitString n ⊕ BitString n) → ℝ :=
      Sum.elim (fun x => f x + (ε : ℝ) / 2) (fun x => -f x + (ε : ℝ) / 2)
    have hinf : ¬∃ c : {S : Finset (Fin n) // S.card ≤ k - 1} → ℝ, A *ᵥ c ≤ b := by
      rintro ⟨c, hc⟩
      apply hno
      refine ⟨fun x => ∑ S : {S : Finset (Fin n) // S.card ≤ k - 1},
          c S * BitString.monomial ℝ S.1 x,
        (mem_lowDegree_iff_exists_coeffs _).mpr ⟨c, rfl⟩, fun x => ?_⟩
      have h1 := hc (Sum.inl x)
      have h2 := hc (Sum.inr x)
      simp only [A, b, mulVec, dotProduct, Sum.elim_inl, Sum.elim_inr, neg_mul,
        Finset.sum_neg_distrib] at h1 h2
      have hcomm :
          ∑ S : {S : Finset (Fin n) // S.card ≤ k - 1},
            BitString.monomial ℝ S.1 x * c S =
          ∑ S : {S : Finset (Fin n) // S.card ≤ k - 1},
            c S * BitString.monomial ℝ S.1 x :=
        Finset.sum_congr rfl fun S _ => mul_comm _ _
      rw [abs_le]
      constructor <;> linarith
    obtain ⟨y, hy0, hyA, hyb⟩ := (Matrix.not_exists_mulVec_le_iff A b).mp hinf
    let y₁ : BitString n → ℝ := fun x => y (Sum.inl x)
    let y₂ : BitString n → ℝ := fun x => y (Sum.inr x)
    have hy₁ : ∀ x, 0 ≤ y₁ x := fun x => hy0 (Sum.inl x)
    have hy₂ : ∀ x, 0 ≤ y₂ x := fun x => hy0 (Sum.inr x)
    have hortho : ∀ S : Finset (Fin n), S.card ≤ k - 1 →
        ∑ x : BitString n, y₁ x * BitString.monomial ℝ S x =
          ∑ x : BitString n, y₂ x * BitString.monomial ℝ S x := by
      intro S hS
      have h := congr_fun hyA ⟨S, hS⟩
      simp only [vecMul, dotProduct, A, Fintype.sum_sum_type, Pi.zero_apply, mul_neg,
        Finset.sum_neg_distrib] at h
      linarith
    have hsum_eq : ∑ x : BitString n, y₁ x = ∑ x : BitString n, y₂ x := by
      simpa [monomial_empty] using hortho ∅ (Nat.zero_le _)
    set M : ℝ := ∑ x : BitString n, y₁ x
    have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun x _ => hy₁ x
    have hM_pos : 0 < M := by
      rcases lt_or_eq_of_le hM_nonneg with hpos | hzero
      · exact hpos
      · exfalso
        have hy₁0 : ∀ x, y₁ x = 0 := fun x =>
          (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hy₁ a)).mp hzero.symm x (Finset.mem_univ x)
        have hy₂0 : ∀ x, y₂ x = 0 := fun x =>
          (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hy₂ a)).mp (hsum_eq.symm.trans hzero.symm)
            x (Finset.mem_univ x)
        have hdot0 : y ⬝ᵥ b = 0 := by
          simp only [dotProduct, Fintype.sum_sum_type]
          have h1 : ∑ x : BitString n, y₁ x * b (Sum.inl x) = 0 :=
            Finset.sum_eq_zero fun x _ => by simp [hy₁0 x]
          have h2 : ∑ x : BitString n, y₂ x * b (Sum.inr x) = 0 :=
            Finset.sum_eq_zero fun x _ => by simp [hy₂0 x]
          linarith
        linarith
    have hsum1 : ∑ x : BitString n, (y₁ x / M) = 1 := by
      rw [← Finset.sum_div, div_self hM_pos.ne']
    have hsum2 : ∑ x : BitString n, (y₂ x / M) = 1 := by
      rw [← Finset.sum_div, ← hsum_eq, div_self hM_pos.ne']
    let μ := pmfOfNonnegSumOne (fun x => y₂ x / M) (fun x => div_nonneg (hy₂ x) hM_pos.le) hsum2
    let ν := pmfOfNonnegSumOne (fun x => y₁ x / M) (fun x => div_nonneg (hy₁ x) hM_pos.le) hsum1
    refine ⟨μ, ν, ?_, ?_⟩
    · rw [isIndistinguishable_iff_expect_lowDegree]
      intro p hp
      obtain ⟨c, rfl⟩ := (mem_lowDegree_iff_exists_coeffs p).mp hp
      simp only [pmfExpect_eq_sum, μ, ν, pmfOfNonnegSumOne_toReal, Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      have hS := hortho S.1 S.2
      calc
        ∑ x : BitString n, (y₂ x / M) * (c S * BitString.monomial ℝ S.1 x)
            = (c S / M) * ∑ x : BitString n, y₂ x * BitString.monomial ℝ S.1 x := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
        _ = (c S / M) * ∑ x : BitString n, y₁ x * BitString.monomial ℝ S.1 x := by rw [hS]
        _ = ∑ x : BitString n, (y₁ x / M) * (c S * BitString.monomial ℝ S.1 x) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
    · simp only [dotProduct, b, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_add,
        mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul] at hyb
      simp only [signedAdvantage_eq_sub, pmfExpect_eq_sum, μ, ν, pmfOfNonnegSumOne_toReal]
      have h1 : ∑ x : BitString n, (y₂ x / M) * f x = (∑ x : BitString n, y₂ x * f x) / M := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun x _ => by ring
      have h2 : ∑ x : BitString n, (y₁ x / M) * f x = (∑ x : BitString n, y₁ x * f x) / M := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun x _ => by ring
      rw [h1, h2, ← sub_div, lt_div_iff₀ hM_pos]
      have hM1 : ∑ x : BitString n, y₁ x = M := rfl
      have hM2 : ∑ x : BitString n, y₂ x = M := hsum_eq.symm
      rw [hM1, hM2] at hyb
      linarith
  · rintro ⟨μ, ν, hind, hadv⟩ ⟨p, hp, hpf⟩
    have hpeq : pmfExpect μ p = pmfExpect ν p :=
      (isIndistinguishable_iff_expect_lowDegree μ ν).mp hind p hp
    have hdiff : signedAdvantage μ ν f =
        pmfExpect μ (fun x => f x - p x) - pmfExpect ν (fun x => f x - p x) := by
      rw [signedAdvantage_eq_sub, pmfExpect_sub, pmfExpect_sub, hpeq]
      ring
    have hμ_le : pmfExpect μ (fun x => f x - p x) ≤ (ε : ℝ) / 2 := by
      have hsum1 : ∑ x : BitString n, (μ x).toReal = 1 := by
        rw [← ENNReal.toReal_one, ← μ.tsum_coe, tsum_fintype,
          ENNReal.toReal_sum fun a _ => μ.apply_ne_top a]
      calc
        ∑ x : BitString n, (μ x).toReal * (f x - p x)
            ≤ ∑ x : BitString n, (μ x).toReal * ((ε : ℝ) / 2) :=
              Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
                (by linarith [(abs_le.mp (hpf x)).1]) ENNReal.toReal_nonneg
        _ = (ε : ℝ) / 2 := by rw [← Finset.sum_mul, hsum1, one_mul]
    have hν_ge : -((ε : ℝ) / 2) ≤ pmfExpect ν (fun x => f x - p x) := by
      have hsum1 : ∑ x : BitString n, (ν x).toReal = 1 := by
        rw [← ENNReal.toReal_one, ← ν.tsum_coe, tsum_fintype,
          ENNReal.toReal_sum fun a _ => ν.apply_ne_top a]
      calc
        -((ε : ℝ) / 2) = ∑ x : BitString n, (ν x).toReal * (-((ε : ℝ) / 2)) := by
              rw [← Finset.sum_mul, hsum1, one_mul]
        _ ≤ ∑ x : BitString n, (ν x).toReal * (f x - p x) :=
              Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
                (by linarith [(abs_le.mp (hpf x)).2]) ENNReal.toReal_nonneg
    linarith

/-- Witness for `## Formalization Notes` (Claim 12): on `n = 1` bit, the identity function
`F(x) = x 0` satisfies `approxDegree (1/4) F = 1 ≥ 1`, yet every `1`-wise indistinguishable pair
of distributions on `{0, 1}^1` is identical and has distinguishing advantage `0 < 1/2`. This
demonstrates that the `$k$-wise` on line 293 of the source paper must be `$(k-1)$-wise`. -/
theorem claim12_literal_counterexample :
    let F : BooleanFunction 1 := fun x => x 0
    1 ≤ QueryComplexity.approxDegree (1 / 4 : ℝ≥0) F ∧
      ∀ μ ν : PMF (BitString 1), IsIndistinguishable 1 μ ν →
        signedAdvantage μ ν (fun x => bitVal ℝ (F x)) = 0 := by
  intro F
  constructor
  · by_contra hlt
    have h0 : QueryComplexity.approxDegree (1 / 4 : ℝ≥0) F = 0 := by omega
    obtain ⟨p, hp, hpf⟩ :=
      QueryComplexity.exists_mem_lowDegree_approxDegree (ε := (1 / 4 : ℝ≥0)) (f := F)
    rw [h0] at hp
    obtain ⟨c, rfl⟩ := (mem_lowDegree_iff_exists_coeffs p).mp hp
    have h0x := hpf (fun _ => false)
    have h1x := hpf (fun _ => true)
    have hconst : ∀ x : BitString 1,
        (∑ S : {S : Finset (Fin 1) // S.card ≤ 0}, c S * BitString.monomial ℝ S.1 x) =
          c ⟨∅, le_refl 0⟩ := by
      intro x
      rw [Finset.sum_eq_single ⟨∅, le_refl 0⟩]
      · simp
      · intro S _ hS
        exfalso
        exact hS (Subtype.ext (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero S.2)))
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp only [hconst, F, bitVal, Bool.false_eq_true, ↓reduceIte, sub_zero,
      NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at h0x h1x
    rw [abs_le] at h0x h1x
    linarith
  · intro μ ν hind
    have heq : μ = ν := by
      let U : Finset (Fin 1) := Finset.univ
      have hmar := hind U (by simp [U])
      ext x
      have h1 := congrArg (fun m : PMF (U → Bool) => m (restrictBits U x)) hmar
      simp only [marginal_eq_map, PMF.map_apply, tsum_fintype] at h1
      have hinj : ∀ a : BitString 1, restrictBits U x = restrictBits U a → a = x := by
        intro a he
        funext i
        exact (congr_fun he ⟨i, Finset.mem_univ i⟩).symm
      rw [Finset.sum_eq_single x, Finset.sum_eq_single x] at h1
      · simpa using h1
      · intro a _ hax; split_ifs with h
        · exact (hax (hinj a h)).elim
        · rfl
      · intro h; exact (h (Finset.mem_univ x)).elim
      · intro a _ hax; split_ifs with h
        · exact (hax (hinj a h)).elim
        · rfl
      · intro h; exact (h (Finset.mem_univ x)).elim
    simp [signedAdvantage_eq_sub, heq]

/-! ### Section 6 & 6.1: Weight test $Q_w$, Fact 13, Corollary 14, Claim 15, Lemma 16 -/

/-- The Hamming-weight indicator $Q_w : \{0, 1\}^k \to \{0, 1\}$ accepting iff weight equals `w`. -/
@[expose] def weightTest (k w : ℕ) (z : BitString k) : Bool :=
  decide (weight z = w)

/-- The restricted Hamming-weight indicator $Q_w(x|_S) : \{0, 1\}^n \to \{0, 1\}$. -/
@[expose] def weightTestOn {n : ℕ} (S : Finset (Fin n)) (w : ℕ) (x : BitString n) : Bool :=
  decide (weight (restrictBits S x) = w)

lemma weightTestOn_apply {n : ℕ} (S : Finset (Fin n)) (w : ℕ) (x : BitString n) :
    weightTestOn S w x = decide (weight (restrictBits S x) = w) := rfl

/-- The explicit Minsky–Papert symmetrization polynomial $p_w(t)$ of $Q_w(x|_S)$ on
$D_n^{\text{out}}$ (Fact 13 and Section 6.1):
$$p_w(t) = \frac{1}{w!(k-w)!\binom{n}{k}}
  \left(\frac{n(1-t)}{2}\right)^{\underline{w}}
  \left(\frac{n(1+t)}{2}\right)^{\underline{k-w}}.$$ -/
noncomputable def symmWeightPoly (n k w : ℕ) : ℝ[X] :=
  C (((w ! * (k - w)! * n.choose k : ℕ) : ℝ)⁻¹) *
    ((descPochhammer ℝ w).comp (C ((n : ℝ) / 2) * (1 - X)) *
     (descPochhammer ℝ (k - w)).comp (C ((n : ℝ) / 2) * (1 + X)))

/-- Evaluation of `symmWeightPoly n k w` at $t = 1 - 2 h / n \in D_n^{\text{out}}$ gives the
hypergeometric probability $\frac{\binom{h}{w}\binom{n - h}{k - w}}{\binom{n}{k}}$. -/
theorem symmWeightPoly_eval_weightToGrid {n k w h : ℕ} (hn : 0 < n) (hk : k ≤ n) (hh : h ≤ n) :
    (symmWeightPoly n k w).eval (weightToGrid n h) =
      ((h.choose w : ℕ) : ℝ) * (((n - h).choose (k - w) : ℕ) : ℝ) / ((n.choose k : ℕ) : ℝ) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [symmWeightPoly, eval_mul, eval_C, eval_comp, eval_sub, eval_add, eval_one, eval_X,
    weightToGrid_apply]
  have h1 : (n : ℝ) / 2 * (1 - (1 - 2 * (h : ℝ) / (n : ℝ))) = (h : ℝ) := by field_simp; ring
  have h2 : (n : ℝ) / 2 * (1 + (1 - 2 * (h : ℝ) / (n : ℝ))) = ((n - h : ℕ) : ℝ) := by
    rw [Nat.cast_sub hh]; field_simp; ring
  rw [h1, h2, descPochhammer_eval_eq_descFactorial, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
  have hwf : (w ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hkwf : ((k - w)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hnk : ((n.choose k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  push_cast
  field_simp

/-- Counting identity: among `n`-bit strings of weight `h`, the number whose restriction to a
`k`-element set `S` has weight `w` is `k.choose w * (n - k).choose (h - w)` (when `w ≤ h`, and `0`
otherwise). -/
private lemma card_filter_weight_and_restrict {n : ℕ} (S : Finset (Fin n)) (w h : ℕ) :
    #{x : BitString n | weight x = h ∧ weight (restrictBits S x) = w} =
      if w ≤ h then S.card.choose w * (n - S.card).choose (h - w) else 0 := by
  classical
  let e : BitString n ≃ (S → Bool) × ((Sᶜ : Finset (Fin n)) → Bool) :=
    { toFun := fun x => (restrictBits S x, restrictBits Sᶜ x)
      invFun := fun p i => if hi : i ∈ S then p.1 ⟨i, hi⟩ else p.2 ⟨i, Finset.mem_compl.mpr hi⟩
      left_inv := fun x => by funext i; by_cases hi : i ∈ S <;> simp [restrictBits_apply, hi]
      right_inv := fun p => by
        ext ⟨i, hi⟩
        · simp [restrictBits_apply, hi]
        · have hni : i ∉ S := Finset.mem_compl.mp hi
          simp [restrictBits_apply, hni] }
  have hw_split : ∀ x : BitString n,
      weight x = weight (restrictBits S x) + weight (restrictBits Sᶜ x) := by
    intro x
    simp only [weight_eq_sum_toNat, restrictBits_apply]
    rw [← Finset.sum_add_sum_compl S (fun i => (x i).toNat)]
    congr 1
    · exact (Finset.sum_coe_sort S (fun i => (x i).toNat)).symm
    · exact (Finset.sum_coe_sort Sᶜ (fun i => (x i).toNat)).symm
  by_cases hwh : w ≤ h
  · simp only [hwh, ↓reduceIte]
    have hbij :
        #{x : BitString n | weight x = h ∧ weight (restrictBits S x) = w} =
          #(({u : S → Bool | weight u = w} : Finset (S → Bool)) ×ˢ
            ({v : (Sᶜ : Finset (Fin n)) → Bool | weight v = h - w} :
              Finset ((Sᶜ : Finset (Fin n)) → Bool))) := by
      refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
      · intro x hx
        obtain ⟨hxh, hxw⟩ := (Finset.mem_filter.mp hx).2
        have hw := hw_split x
        rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
        exact ⟨⟨Finset.mem_univ _, hxw⟩,
          ⟨Finset.mem_univ _, by change weight (restrictBits Sᶜ x) = h - w; omega⟩⟩
      · intro x _ y _ hxy; exact e.injective hxy
      · intro p hp
        rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp
        refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, e.apply_symm_apply p⟩
        · have hw := hw_split (e.symm p)
          have hr1 : restrictBits S (e.symm p) = p.1 := congrArg Prod.fst (e.apply_symm_apply p)
          have hr2 : restrictBits Sᶜ (e.symm p) = p.2 := congrArg Prod.snd (e.apply_symm_apply p)
          rw [hr1, hr2, hp.1.2, hp.2.2] at hw
          omega
        · have hr1 : restrictBits S (e.symm p) = p.1 := congrArg Prod.fst (e.apply_symm_apply p)
          rw [hr1, hp.1.2]
    rw [hbij, Finset.card_product, card_filter_weight_eq, card_filter_weight_eq,
      Fintype.card_coe, Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
  · simp only [hwh, ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ ⟨hxh, hxw⟩
    have hw := hw_split x
    omega

/-- Hypergeometric symmetry identity:
`k.choose w * (n - k).choose (h - w) * n.choose k =`
`h.choose w * (n - h).choose (k - w) * n.choose h` (when `w ≤ h`, `w ≤ k ≤ n`, `h ≤ n`). -/
private lemma choose_hypergeom_symm {n k w h : ℕ} (hk : k ≤ n) (hw : w ≤ k) (hh : h ≤ n)
    (hwh : w ≤ h) :
    k.choose w * (n - k).choose (h - w) * n.choose k =
      h.choose w * (n - h).choose (k - w) * n.choose h := by
  by_cases hbound : h - w ≤ n - k
  · have hkw : k - w ≤ n - h := by omega
    have h1 := Nat.choose_mul_factorial_mul_factorial hw
    have h2 := Nat.choose_mul_factorial_mul_factorial hbound
    have h3 := Nat.choose_mul_factorial_mul_factorial hk
    have h4 := Nat.choose_mul_factorial_mul_factorial hwh
    have h5 := Nat.choose_mul_factorial_mul_factorial hkw
    have h6 := Nat.choose_mul_factorial_mul_factorial hh
    have heq_sub : n - h - (k - w) = n - k - (h - w) := by omega
    rw [heq_sub] at h5
    set D : ℕ := w ! * (k - w)! * (h - w)! * (n - k - (h - w))! * k ! * (n - k)! * h ! * (n - h)!
    have hD : 0 < D := by
      dsimp only [D]
      positivity
    have hmul :
        (k.choose w * (n - k).choose (h - w) * n.choose k) * D =
          (h.choose w * (n - h).choose (k - w) * n.choose h) * D := by
      have hlhs :
          (k.choose w * (n - k).choose (h - w) * n.choose k) * D =
            (k.choose w * w ! * (k - w)!) *
            ((n - k).choose (h - w) * (h - w)! * (n - k - (h - w))!) *
            (n.choose k * k ! * (n - k)!) * (h ! * (n - h)!) := by
        dsimp only [D]; ring
      have hrhs :
          (h.choose w * (n - h).choose (k - w) * n.choose h) * D =
            (h.choose w * w ! * (h - w)!) *
            ((n - h).choose (k - w) * (k - w)! * (n - k - (h - w))!) *
            (n.choose h * h ! * (n - h)!) * (k ! * (n - k)!) := by
        dsimp only [D]; ring
      rw [hlhs, hrhs, h1, h2, h3, h4, h5, h6]
      ring
    exact Nat.eq_of_mul_eq_mul_right hD hmul
  · have hlt1 : n - k < h - w := by omega
    have hlt2 : n - h < k - w := by omega
    rw [Nat.choose_eq_zero_of_lt hlt1, Nat.choose_eq_zero_of_lt hlt2]
    simp

private lemma natDegree_linear' (a b : ℝ) (ha : a ≠ 0) : (C a * X + C b).natDegree = 1 := by
  have h1 : (C a * X : ℝ[X]).natDegree = 1 := natDegree_C_mul_X a ha
  have hlt : (C b : ℝ[X]).natDegree < (C a * X : ℝ[X]).natDegree := by
    rw [natDegree_C, h1]; exact zero_lt_one
  rw [natDegree_add_eq_left_of_natDegree_lt hlt, h1]

private lemma descPochhammer_monic' (d : ℕ) : (descPochhammer ℝ d).Monic := by
  induction d with
  | zero => simp [monic_one]
  | succ d ih =>
    rw [descPochhammer_succ_right]
    exact ih.mul (monic_X_sub_C _)

/-- **Fact 13**: For any subset `S : Finset (Fin n)` of size `k` and `w ≤ k`, the polynomial
`symmWeightPoly n k w` has degree `k` and satisfies
`p_w(1 - 2 h / n) = layerAverage (Q_w(·|_S)) h` for every Hamming weight `h ≤ n`. -/
theorem fact13_symmWeightPoly {n k w : ℕ} (hn : 0 < n) (hk : k ≤ n) (hw : w ≤ k)
    (S : Finset (Fin n)) (hS : S.card = k) :
    (symmWeightPoly n k w).natDegree = k ∧
      ∀ h ≤ n, (symmWeightPoly n k w).eval (weightToGrid n h) =
        layerAverage (fun x : BitString n => bitVal ℝ (weightTestOn S w x)) h := by
  have hlin1 : (C ((n : ℝ) / 2) * (1 - X) : ℝ[X]).natDegree = 1 := by
    have h : C ((n : ℝ) / 2) * (1 - X) = C (-((n : ℝ) / 2)) * X + C ((n : ℝ) / 2) := by
      simp [map_neg]; ring
    rw [h]
    exact natDegree_linear' _ _ (neg_ne_zero.mpr (by positivity))
  have hlin2 : (C ((n : ℝ) / 2) * (1 + X) : ℝ[X]).natDegree = 1 := by
    have h : C ((n : ℝ) / 2) * (1 + X) = C ((n : ℝ) / 2) * X + C ((n : ℝ) / 2) := by ring
    rw [h]
    exact natDegree_linear' _ _ (by positivity)
  constructor
  · have hc_ne : (((w ! * (k - w)! * n.choose k : ℕ) : ℝ)⁻¹) ≠ 0 := by
      have h1 : w ! ≠ 0 := Nat.factorial_ne_zero _
      have h2 : (k - w)! ≠ 0 := Nat.factorial_ne_zero _
      have h3 : n.choose k ≠ 0 := (Nat.choose_pos hk).ne'
      exact inv_ne_zero (Nat.cast_ne_zero.mpr (by positivity))
    have hp1_ne : (descPochhammer ℝ w).comp (C ((n : ℝ) / 2) * (1 - X)) ≠ 0 := by
      intro h0
      have hlc : ((descPochhammer ℝ w).comp (C ((n : ℝ) / 2) * (1 - X))).leadingCoeff ≠ 0 := by
        rw [leadingCoeff_comp (by omega), (descPochhammer_monic' w).leadingCoeff, one_mul,
          descPochhammer_natDegree]
        have hlc1 : (C ((n : ℝ) / 2) * (1 - X) : ℝ[X]).leadingCoeff = -((n : ℝ) / 2) := by
          have h : C ((n : ℝ) / 2) * (1 - X) = C (-((n : ℝ) / 2)) * X + C ((n : ℝ) / 2) := by
            simp [map_neg]; ring
          rw [h, leadingCoeff, natDegree_linear' _ _ (neg_ne_zero.mpr (by positivity)), coeff_add,
            coeff_C_mul_X, coeff_C]
          simp
        rw [hlc1]
        exact pow_ne_zero w (neg_ne_zero.mpr (by positivity))
      exact hlc (by simp [h0])
    have hp2_ne : (descPochhammer ℝ (k - w)).comp (C ((n : ℝ) / 2) * (1 + X)) ≠ 0 := by
      intro h0
      have hlc :
          ((descPochhammer ℝ (k - w)).comp (C ((n : ℝ) / 2) * (1 + X))).leadingCoeff ≠ 0 := by
        rw [leadingCoeff_comp (by omega), (descPochhammer_monic' (k - w)).leadingCoeff, one_mul,
          descPochhammer_natDegree]
        have hlc2 : (C ((n : ℝ) / 2) * (1 + X) : ℝ[X]).leadingCoeff = (n : ℝ) / 2 := by
          have h : C ((n : ℝ) / 2) * (1 + X) = C ((n : ℝ) / 2) * X + C ((n : ℝ) / 2) := by ring
          rw [h, leadingCoeff, natDegree_linear' _ _ (by positivity), coeff_add,
            coeff_C_mul_X, coeff_C]
          simp
        rw [hlc2]
        exact pow_ne_zero (k - w) (by positivity)
      exact hlc (by simp [h0])
    rw [symmWeightPoly, natDegree_C_mul hc_ne, natDegree_mul hp1_ne hp2_ne,
      natDegree_comp, descPochhammer_natDegree, hlin1, mul_one,
      natDegree_comp, descPochhammer_natDegree, hlin2, mul_one]
    omega
  · intro h hh
    rw [symmWeightPoly_eval_weightToGrid hn hk hh]
    rw [layerAverage, Finset.expect_eq_sum_div_card]
    have hsum :
        ∑ x ∈ Finset.univ.filter (fun x : BitString n => weight x = h),
          bitVal ℝ (weightTestOn S w x) =
        (#{x : BitString n | weight x = h ∧ weight (restrictBits S x) = w} : ℝ) := by
      rw [← Finset.filter_filter, Finset.natCast_card_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [weightTestOn, bitVal]
    rw [hsum, card_filter_weight_eq, Fintype.card_fin, card_filter_weight_and_restrict, hS]
    have hnh : ((n.choose h : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hh).ne'
    have hnk : ((n.choose k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
    by_cases hwh : w ≤ h
    · simp only [hwh, ↓reduceIte]
      rw [div_eq_div_iff hnk hnh]
      exact_mod_cast (choose_hypergeom_symm hk hw hh hwh).symm
    · simp only [hwh, ↓reduceIte, Nat.choose_eq_zero_of_lt (by omega : h < w)]
      simp

/-- Expectation of `Q_w(X|_S)` under a symmetric distribution `μ` equals `E_μ[p_w(φ(|X|))]`. -/
theorem pmfExpect_weightTestOn_eq_symmWeightPoly {n k w : ℕ} (hn : 0 < n) (hk : k ≤ n) (hw : w ≤ k)
    (S : Finset (Fin n)) (hS : S.card = k) {μ : PMF (BitString n)} (hμ : IsSymmetricPMF μ) :
    pmfExpect μ (fun x => bitVal ℝ (weightTestOn S w x)) =
      pmfExpect μ (fun x => (symmWeightPoly n k w).eval (weightToGrid n (weight x))) := by
  classical
  have hpart : ∀ g : BitString n → ℝ,
      pmfExpect μ g =
        ∑ h ∈ Finset.range (n + 1),
          ∑ x ∈ Finset.univ.filter (fun x : BitString n => weight x = h), (μ x).toReal * g x := by
    intro g
    rw [pmfExpect_eq_sum, ← Finset.sum_fiberwise_of_maps_to (g := weight)
      (fun x _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (weight_le_length x)))]
  rw [hpart, hpart]
  refine Finset.sum_congr rfl fun h hh => ?_
  have hhn : h ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
  have hlayer := (fact13_symmWeightPoly hn hk hw S hS).2 h hhn
  have hne : (Finset.univ.filter (fun x : BitString n => weight x = h)).Nonempty := by
    rw [← Finset.card_pos, card_filter_weight_eq, Fintype.card_fin]
    exact Nat.choose_pos hhn
  obtain ⟨x₀, hx₀⟩ := hne
  have hx₀w : weight x₀ = h := (Finset.mem_filter.mp hx₀).2
  have hconst : ∀ x ∈ Finset.univ.filter (fun x : BitString n => weight x = h),
      (μ x).toReal = (μ x₀).toReal := fun x hx =>
    congrArg ENNReal.toReal (hμ x x₀ ((Finset.mem_filter.mp hx).2.trans hx₀w.symm))
  have hlhs :
      ∑ x ∈ Finset.univ.filter (fun x : BitString n => weight x = h),
        (μ x).toReal * bitVal ℝ (weightTestOn S w x) =
      (μ x₀).toReal * ∑ x ∈ Finset.univ.filter (fun x : BitString n => weight x = h),
        bitVal ℝ (weightTestOn S w x) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x hx => by rw [hconst x hx]
  have hrhs :
      ∑ x ∈ Finset.univ.filter (fun x : BitString n => weight x = h),
        (μ x).toReal * (symmWeightPoly n k w).eval (weightToGrid n (weight x)) =
      (μ x₀).toReal *
        ((Finset.univ.filter (fun x : BitString n => weight x = h)).card : ℝ) *
        (symmWeightPoly n k w).eval (weightToGrid n h) := by
    have h1 :
        ∑ x ∈ Finset.univ.filter (fun x : BitString n => weight x = h),
          (μ x).toReal * (symmWeightPoly n k w).eval (weightToGrid n (weight x)) =
        ∑ _x ∈ Finset.univ.filter (fun x : BitString n => weight x = h),
          ((μ x₀).toReal * (symmWeightPoly n k w).eval (weightToGrid n h)) :=
      Finset.sum_congr rfl fun x hx => by
        rw [hconst x hx, (Finset.mem_filter.mp hx).2]
    rw [h1, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hlhs, hrhs, hlayer, layerAverage, Finset.expect_eq_sum_div_card]
  have hcard_ne : ((Finset.univ.filter (fun x : BitString n => weight x = h)).card : ℝ) ≠ 0 := by
    rw [card_filter_weight_eq, Fintype.card_fin]
    exact Nat.cast_ne_zero.mpr (Nat.choose_pos hhn).ne'
  field_simp

/-- **Corollary 14 (approximation error form)**: If every univariate polynomial `q` of degree `< k`
has error at least `ε` against `p_w` on $D_n^{\text{out}}$, then every multivariate polynomial `Q`
of degree `< k` on `{0, 1}^n` has error at least `ε` against `Q_w(·|_S)`. -/
theorem corollary14_approx_error_lower {n k w : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) (hw : w ≤ k)
    (S : Finset (Fin n)) (hS : S.card = k) {ε : ℝ}
    (huni : ∀ q : ℝ[X], q.natDegree < k →
      ∃ t ∈ gridOut n, ε ≤ |(symmWeightPoly n k w).eval t - q.eval t|) :
    ∀ Q ∈ lowDegree ℝ (Fin n) (k - 1),
      ∃ x : BitString n, ε ≤ |Q x - bitVal ℝ (weightTestOn S w x)| := by
  have hn : 0 < n := by omega
  intro Q hQ
  by_contra hcontra
  push Not at hcontra
  obtain ⟨r, hr_deg, hr_avg⟩ := exists_natDegree_le_eval_eq_layerAverage hQ
  let q : ℝ[X] := r.comp (C ((n : ℝ) / 2) * (1 - X))
  have hlin : (C ((n : ℝ) / 2) * (1 - X) : ℝ[X]).natDegree = 1 := by
    have h : C ((n : ℝ) / 2) * (1 - X) = C (-((n : ℝ) / 2)) * X + C ((n : ℝ) / 2) := by
      simp [map_neg]; ring
    rw [h]
    exact natDegree_linear' _ _ (neg_ne_zero.mpr (by positivity))
  have hq_deg : q.natDegree < k := by
    have hq_le : q.natDegree ≤ k - 1 := by
      rw [natDegree_comp, hlin, mul_one]; exact hr_deg
    omega
  obtain ⟨t, ht, hterr⟩ := huni q hq_deg
  rw [gridOut_eq_image, Finset.mem_image] at ht
  obtain ⟨i, hi, rfl⟩ := ht
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  let h := n - i
  have hhn : h ≤ n := Nat.sub_le n i
  have ht_eq : gridOutPt n i = weightToGrid n h := by
    rw [weightToGrid_eq_gridOutPt hn hhn, Nat.sub_sub_self hin]
  rw [ht_eq] at hterr
  have hp_eq := (fact13_symmWeightPoly hn hk hw S hS).2 h hhn
  have hq_eq : q.eval (weightToGrid n h) = layerAverage Q h := by
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have harg : (n : ℝ) / 2 * (1 - weightToGrid n h) = (h : ℝ) := by
      simp only [weightToGrid_apply]; field_simp; ring
    simp only [q, eval_comp, eval_mul, eval_C, eval_sub, eval_one, eval_X, harg]
    exact hr_avg h (by simpa using hhn)
  rw [hp_eq, hq_eq] at hterr
  have hne : (Finset.univ.filter (fun x : BitString n => weight x = h)).Nonempty := by
    rw [← Finset.card_pos, card_filter_weight_eq, Fintype.card_fin]
    exact Nat.choose_pos hhn
  have hdiff : layerAverage (fun x : BitString n => bitVal ℝ (weightTestOn S w x)) h -
      layerAverage Q h =
      Finset.expect (Finset.univ.filter (fun x : BitString n => weight x = h))
        (fun x => bitVal ℝ (weightTestOn S w x) - Q x) := by
    simp only [layerAverage, Finset.expect_sub_distrib]
  have habs_lt : |layerAverage (fun x : BitString n => bitVal ℝ (weightTestOn S w x)) h -
      layerAverage Q h| < ε := by
    rw [hdiff, Finset.expect_eq_sum_div_card, abs_div, Nat.abs_cast]
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hne.card_pos)]
    calc
      |∑ x ∈ Finset.univ.filter (fun x : BitString n => weight x = h),
          (bitVal ℝ (weightTestOn S w x) - Q x)|
        ≤ ∑ x ∈ Finset.univ.filter (fun x : BitString n => weight x = h),
            |bitVal ℝ (weightTestOn S w x) - Q x| := Finset.abs_sum_le_sum_abs _ _
      _ < ∑ _x ∈ Finset.univ.filter (fun x : BitString n => weight x = h), ε := by
            refine Finset.sum_lt_sum_of_nonempty hne fun x _ => ?_
            rw [abs_sub_comm]
            exact hcontra x
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  linarith

/-- **Corollary 14 (`approxDegree` form)**: Under the univariate hardness hypothesis on $p_w$
(for $1 \le k \le n$), for any `δ < ε` we have `k ≤ approxDegree δ (weightTestOn S w)` (and in
particular `k - 1 ≤ approxDegree δ (weightTestOn S w)`). -/
theorem corollary14_approx_degree_lower {n k w : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) (hw : w ≤ k)
    (S : Finset (Fin n)) (hS : S.card = k) {ε : ℝ} {δ : ℝ≥0} (hδε : (δ : ℝ) < ε)
    (huni : ∀ q : ℝ[X], q.natDegree < k →
      ∃ t ∈ gridOut n, ε ≤ |(symmWeightPoly n k w).eval t - q.eval t|) :
    k ≤ QueryComplexity.approxDegree δ (weightTestOn S w) := by
  by_contra hlt
  have hle : QueryComplexity.approxDegree δ (weightTestOn S w) ≤ k - 1 := by omega
  obtain ⟨Q, hQ, hQerr⟩ := QueryComplexity.exists_mem_lowDegree_approxDegree (ε := δ)
    (f := weightTestOn S w)
  obtain ⟨x, hx⟩ := corollary14_approx_error_lower hk1 hk hw S hS huni Q
    (lowDegree_mono hle hQ)
  linarith [hQerr x]

/-! ### Section 6.1 & Appendix B: Claim 15 and Lemma 16 (leading coefficient $C_w$ of $p_w$) -/

/-- Signed exact formula for the leading coefficient of $p_w$ (**Claim 15**):
$$C_w = (-1)^w \left(\frac{n}{2}\right)^k \frac{\binom{k}{w} (n - k)!}{n!}.$$ -/
theorem claim15_leadingCoeff {n k w : ℕ} (hn : 0 < n) (hk : k ≤ n) (hw : w ≤ k) :
    (symmWeightPoly n k w).leadingCoeff =
      (-1 : ℝ) ^ w * ((n : ℝ) / 2) ^ k * ((k.choose w : ℕ) : ℝ) * ((n - k)! : ℝ) / (n ! : ℝ) := by
  have hlin1_deg : (C ((n : ℝ) / 2) * (1 - X) : ℝ[X]).natDegree = 1 := by
    have h : C ((n : ℝ) / 2) * (1 - X) = C (-((n : ℝ) / 2)) * X + C ((n : ℝ) / 2) := by
      simp [map_neg]; ring
    rw [h]
    exact natDegree_linear' _ _ (neg_ne_zero.mpr (by positivity))
  have hlin2_deg : (C ((n : ℝ) / 2) * (1 + X) : ℝ[X]).natDegree = 1 := by
    have h : C ((n : ℝ) / 2) * (1 + X) = C ((n : ℝ) / 2) * X + C ((n : ℝ) / 2) := by ring
    rw [h]
    exact natDegree_linear' _ _ (by positivity)
  have hlin1_lc : (C ((n : ℝ) / 2) * (1 - X) : ℝ[X]).leadingCoeff = -((n : ℝ) / 2) := by
    have h : C ((n : ℝ) / 2) * (1 - X) = C (-((n : ℝ) / 2)) * X + C ((n : ℝ) / 2) := by
      simp [map_neg]; ring
    rw [h, leadingCoeff, natDegree_linear' _ _ (neg_ne_zero.mpr (by positivity)), coeff_add,
      coeff_C_mul_X, coeff_C]
    simp
  have hlin2_lc : (C ((n : ℝ) / 2) * (1 + X) : ℝ[X]).leadingCoeff = (n : ℝ) / 2 := by
    have h : C ((n : ℝ) / 2) * (1 + X) = C ((n : ℝ) / 2) * X + C ((n : ℝ) / 2) := by ring
    rw [h, leadingCoeff, natDegree_linear' _ _ (by positivity), coeff_add,
      coeff_C_mul_X, coeff_C]
    simp
  rw [symmWeightPoly, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_mul,
    leadingCoeff_comp (by omega), leadingCoeff_comp (by omega),
    (descPochhammer_monic' w).leadingCoeff, (descPochhammer_monic' (k - w)).leadingCoeff,
    descPochhammer_natDegree, descPochhammer_natDegree, hlin1_lc, hlin2_lc]
  simp only [one_mul]
  have hneg : (-((n : ℝ) / 2)) ^ w = (-1 : ℝ) ^ w * ((n : ℝ) / 2) ^ w := by
    rw [← mul_pow]; ring_nf
  have hpow : ((n : ℝ) / 2) ^ w * ((n : ℝ) / 2) ^ (k - w) = ((n : ℝ) / 2) ^ k := by
    rw [← pow_add, Nat.add_sub_of_le hw]
  have hch_k : ((k.choose w : ℕ) : ℝ) * (w ! : ℝ) * ((k - w)! : ℝ) = (k ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hw
  have hch_n : ((n.choose k : ℕ) : ℝ) * (k ! : ℝ) * ((n - k)! : ℝ) = (n ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hne1 : (w ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne2 : ((k - w)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne3 : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne4 : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne5 : ((n.choose k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  rw [hneg]
  push_cast
  calc
    ((w ! : ℝ) * ((k - w)! : ℝ) * ((n.choose k : ℕ) : ℝ))⁻¹ *
        ((-1 : ℝ) ^ w * ((n : ℝ) / 2) ^ w * ((n : ℝ) / 2) ^ (k - w))
      = (-1 : ℝ) ^ w * (((n : ℝ) / 2) ^ w * ((n : ℝ) / 2) ^ (k - w)) /
          ((w ! : ℝ) * ((k - w)! : ℝ) * ((n.choose k : ℕ) : ℝ)) := by ring
    _ = (-1 : ℝ) ^ w * ((n : ℝ) / 2) ^ k /
          ((w ! : ℝ) * ((k - w)! : ℝ) * ((n.choose k : ℕ) : ℝ)) := by rw [hpow]
    _ = _ := by
        field_simp
        rw [← hch_n, ← hch_k]
        ring

/-- Exact universal formula for the leading coefficient of $p_w$ (**Claim 15**):
$$|C_w| = \left(\frac{n}{2}\right)^k \frac{\binom{k}{w} (n - k)!}{n!}.$$ -/
theorem claim15_leadingCoeff_abs {n k w : ℕ} (hn : 0 < n) (hk : k ≤ n) (hw : w ≤ k) :
    |(symmWeightPoly n k w).leadingCoeff| =
      ((n : ℝ) / 2) ^ k * ((k.choose w : ℕ) : ℝ) * ((n - k)! : ℝ) / (n ! : ℝ) := by
  rw [claim15_leadingCoeff hn hk hw, abs_div, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg,
    abs_one, one_pow, one_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]

/-- **Claim 15 (double-factorial form)**: When `n - k` is even (`n - k = 2 * m`), `|C_w|` equals
the exact binomial/double-factorial expression of Claim 15. -/
theorem claim15_doubleFactorial_formula {n k w m : ℕ} (hn : 0 < n) (hk : k ≤ n) (hw : w ≤ k)
    (hm : n - k = 2 * m) :
    |(symmWeightPoly n k w).leadingCoeff| =
      (((k.choose w : ℕ) : ℝ) * (((n - k).choose m : ℕ) : ℝ) / ((n.choose (m + w) : ℕ) : ℝ)) *
        ((n : ℝ) ^ k * (((n - k)‼ : ℕ) : ℝ) ^ 2 /
          ((((n - k + 2 * w)‼ : ℕ) : ℝ) * (((n + k - 2 * w)‼ : ℕ) : ℝ))) := by
  rw [claim15_leadingCoeff_abs hn hk hw]
  have heq1 : n - k + 2 * w = 2 * (m + w) := by omega
  have heq2 : n + k - 2 * w = 2 * (m + (k - w)) := by omega
  have heq3 : n - (m + w) = m + (k - w) := by omega
  have hmw : m + w ≤ n := by omega
  rw [heq1, heq2, hm, Nat.doubleFactorial_two_mul, Nat.doubleFactorial_two_mul,
    Nat.doubleFactorial_two_mul]
  have hch_m : (((2 * m).choose m : ℕ) : ℝ) * (m ! : ℝ) * (m ! : ℝ) = ((2 * m)! : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
    have hs : 2 * m - m = m := by omega
    rw [hs] at h
    exact_mod_cast h
  have hch_n :
      ((n.choose (m + w) : ℕ) : ℝ) * ((m + w)! : ℝ) * ((m + (k - w))! : ℝ) = (n ! : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial hmw
    rw [heq3] at h
    exact_mod_cast h
  have hpow2 : (2 : ℝ) ^ (m + w) * (2 : ℝ) ^ (m + (k - w)) = (2 : ℝ) ^ k * ((2 : ℝ) ^ m) ^ 2 := by
    rw [← pow_add, ← pow_mul, ← pow_add]
    congr 1; omega
  have hne1 : ((n.choose (m + w) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hmw).ne'
  have hne2 : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne3 : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne4 : ((m + w)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne5 : ((m + (k - w))! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne6 : (2 : ℝ) ^ k ≠ 0 := by positivity
  have hne7 : (2 : ℝ) ^ (m + w) ≠ 0 := by positivity
  have hne8 : (2 : ℝ) ^ (m + (k - w)) ≠ 0 := by positivity
  rw [div_pow]
  push_cast
  have hch_m' : (((2 * m).choose m : ℕ) : ℝ) = ((2 * m)! : ℝ) / ((m ! : ℝ) * (m ! : ℝ)) := by
    rw [eq_div_iff (by positivity)]; linarith
  have hch_n' : ((n.choose (m + w) : ℕ) : ℝ) =
      (n ! : ℝ) / (((m + w)! : ℝ) * ((m + (k - w))! : ℝ)) := by
    rw [eq_div_iff (by positivity)]; linarith
  rw [hch_m', hch_n']
  field_simp
  linear_combination ((k.choose w : ℕ) : ℝ) * hpow2

/-- **Lemma 16**: For all `w ≤ k ≤ n` (`0 < n`), `|C_w|` is maximized at `w = k / 2`. -/
theorem lemma16_max_leadingCoeff {n k w : ℕ} (hn : 0 < n) (hk : k ≤ n) (hw : w ≤ k) :
    |(symmWeightPoly n k w).leadingCoeff| ≤
      |(symmWeightPoly n k (k / 2)).leadingCoeff| := by
  rw [claim15_leadingCoeff_abs hn hk hw,
    claim15_leadingCoeff_abs hn hk (Nat.div_le_self k 2)]
  gcongr
  exact_mod_cast Nat.choose_le_middle w k

/-- **Lemma 16 (even-parity formula)**: When `n` and `k` are both even (`n = 2a`, `k = 2b`),
`|C_{k/2}|` equals the exact display of Lemma 16. -/
theorem lemma16_even_formula {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    (heven_n : Even n) (heven_k : Even k) :
    |(symmWeightPoly n k (k / 2)).leadingCoeff| =
      (((k.choose (k / 2) : ℕ) : ℝ) * (((n - k).choose ((n - k) / 2) : ℕ) : ℝ) /
        ((n.choose (n / 2) : ℕ) : ℝ)) *
        ((n : ℝ) ^ k * (((n - k)‼ : ℕ) : ℝ) ^ 2 / (((n‼ : ℕ) : ℝ) ^ 2)) := by
  obtain ⟨a, ha⟩ := heven_n
  obtain ⟨b, hb⟩ := heven_k
  have hnk : n - k = 2 * (a - b) := by omega
  have h1 := claim15_doubleFactorial_formula hn hk (Nat.div_le_self k 2) hnk
  have hm1 : (n - k) / 2 = a - b := by omega
  have hm2 : n / 2 = a - b + k / 2 := by omega
  have hm3 : n - k + 2 * (k / 2) = n := by omega
  have hm4 : n + k - 2 * (k / 2) = n := by omega
  rw [hm3, hm4, ← sq] at h1
  rw [hm1, hm2]
  exact h1

end Papers.lipics_stacs_2022_59
