module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renat Gontsov, Irina Goryuchkina, Alberto
   Lastra, "Small divisors in the problem of the convergence of generalized power series
   solutions of $q$-difference equations", arXiv:2209.09365, https://arxiv.org/abs/2209.09365.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Order.Monoid.Prod
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finsupp.Order
public import Mathlib.RingTheory.HahnSeries.Multiplication
public import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.Arg
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# Core Definitions for Generalized Power Series Solutions of $q$-Difference Equations

This module defines the shared mathematical objects used throughout the formalization of
R. Gontsov, I. Goryuchkina, and A. Lastra, *Small divisors in the problem of the convergence
of generalized power series solutions of $q$-difference equations* (`arXiv:2209.09365`):

- `logBranch` and `qPow`: the branch of $\ln q$ with $0 \le \arg q < 2\pi$ and complex powers
  $q^\lambda = \exp(\lambda \ln q)$.
- `ExpKey`, `IsGFPS`, `dilatation`, `evalQDiffEq`, `HasLeadingLinearPart`: generalized formal
  power series modeled on Mathlib's `HahnSeries (Lex (ℝ × ℝ)) ℂ`, the dilatation operator
  $\sigma$, polynomial $q$-difference equations $F(z, y, \sigma y, \dots, \sigma^n y) = 0$,
  and the leading linear polynomial $L(\xi)$.
- `multiDeg`, `multiDot`, `qProd`, `sWeight`, `epsL`, `epsRoot`, `DiophantineCond`: multi-index
  quantities and the Diophantine small-divisor condition.
- `sector`, `sectorLog`, `sectorPow`: open sectors of opening $< 2\pi$ at the origin with
  holomorphic branches of $\log z$ and $z^\alpha$.
-/

namespace Papers.arxiv_2209_09365

open Complex Polynomial MvPolynomial Pointwise

/-- Lexicographic exponent key `Lex (ℝ × ℝ)` representing complex exponents by `(Re λ, Im λ)`. -/
public abbrev ExpKey : Type := Lex (ℝ × ℝ)

public section

/-! ### Logarithm Branch and Complex Powers $q^\lambda$ -/

/-- The argument of a complex number normalized into `[0, 2π)`. -/
noncomputable def argNonneg (q : ℂ) : ℝ :=
  if 0 ≤ q.arg then q.arg else q.arg + 2 * Real.pi

theorem argNonneg_def (q : ℂ) :
    argNonneg q = if 0 ≤ q.arg then q.arg else q.arg + 2 * Real.pi := by rfl

/-- The normalized argument satisfies `0 ≤ argNonneg q`. -/
theorem argNonneg_nonneg (q : ℂ) : 0 ≤ argNonneg q := by
  rw [argNonneg_def]
  split_ifs with h
  · exact h
  · linarith [Complex.neg_pi_lt_arg q]

/-- The normalized argument satisfies `argNonneg q < 2 * π`. -/
theorem argNonneg_lt_two_pi (q : ℂ) : argNonneg q < 2 * Real.pi := by
  rw [argNonneg_def]
  split_ifs with h
  · linarith [Complex.arg_le_pi q, Real.pi_pos]
  · linarith

/-- The branch of $\ln q$ fixed by $0 \le \arg q < 2\pi$ (Section 1, line 64). -/
noncomputable def logBranch (q : ℂ) : ℂ :=
  (Real.log ‖q‖ : ℂ) + (argNonneg q : ℂ) * I

theorem logBranch_def (q : ℂ) :
    logBranch q = (Real.log ‖q‖ : ℂ) + (argNonneg q : ℂ) * I := by rfl

@[simp]
theorem logBranch_re (q : ℂ) : (logBranch q).re = Real.log ‖q‖ := by
  simp [logBranch_def]

@[simp]
theorem logBranch_im (q : ℂ) : (logBranch q).im = argNonneg q := by
  simp [logBranch_def]

/-- The imaginary part of `logBranch q` lies in `[0, 2π)`. -/
theorem logBranch_im_mem_Ico (q : ℂ) :
    0 ≤ (logBranch q).im ∧ (logBranch q).im < 2 * Real.pi := by
  rw [logBranch_im]
  exact ⟨argNonneg_nonneg q, argNonneg_lt_two_pi q⟩

/-- For `q ≠ 0`, `exp (logBranch q) = q`. -/
theorem exp_logBranch {q : ℂ} (hq : q ≠ 0) : Complex.exp (logBranch q) = q := by
  rw [logBranch_def, argNonneg_def]
  split_ifs with h
  · have hlog : (Real.log ‖q‖ : ℂ) + (q.arg : ℂ) * I = Complex.log q := by
      rw [← Complex.re_add_im (Complex.log q), Complex.log_re, Complex.log_im]
    rw [hlog, Complex.exp_log hq]
  · have hlog : (Real.log ‖q‖ : ℂ) + ((q.arg + 2 * Real.pi : ℝ) : ℂ) * I =
        Complex.log q + 2 * Real.pi * I := by
      rw [← Complex.re_add_im (Complex.log q), Complex.log_re, Complex.log_im]
      push_cast
      ring
    rw [hlog, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, Complex.exp_log hq]

/-- Complex power $q^\lambda := \exp(\lambda \ln q)$ using the fixed branch `logBranch q`. -/
noncomputable def qPow (q lam : ℂ) : ℂ :=
  Complex.exp (lam * logBranch q)

theorem qPow_def (q lam : ℂ) : qPow q lam = Complex.exp (lam * logBranch q) := by rfl

@[simp]
theorem qPow_zero (q : ℂ) : qPow q 0 = 1 := by
  simp [qPow_def]

theorem qPow_one {q : ℂ} (hq : q ≠ 0) : qPow q 1 = q := by
  rw [qPow_def, one_mul, exp_logBranch hq]

theorem qPow_add (q lam μ : ℂ) : qPow q (lam + μ) = qPow q lam * qPow q μ := by
  rw [qPow_def, qPow_def, qPow_def, add_mul, Complex.exp_add]

theorem qPow_neg (q lam : ℂ) : qPow q (-lam) = (qPow q lam)⁻¹ := by
  rw [qPow_def, qPow_def, neg_mul, Complex.exp_neg]

theorem qPow_sub (q lam μ : ℂ) : qPow q (lam - μ) = qPow q lam * (qPow q μ)⁻¹ := by
  rw [sub_eq_add_neg, qPow_add, qPow_neg]

theorem qPow_ne_zero (q lam : ℂ) : qPow q lam ≠ 0 :=
  Complex.exp_ne_zero _

theorem qPow_nat_mul (q lam : ℂ) (k : ℕ) : qPow q ((k : ℂ) * lam) = qPow q lam ^ k := by
  rw [qPow_def, qPow_def, mul_assoc, ← Complex.exp_nat_mul]

theorem qPow_int_mul (q lam : ℂ) (k : ℤ) : qPow q ((k : ℂ) * lam) = qPow q lam ^ k := by
  rw [qPow_def, qPow_def, mul_assoc, ← Complex.exp_int_mul]

theorem norm_qPow (q lam : ℂ) : ‖qPow q lam‖ = Real.exp (lam * logBranch q).re := by
  rw [qPow_def, Complex.norm_exp]

/-! ### Exponent Keys and Generalized Formal Power Series -/

/-- Map a complex exponent `z` to its lexicographic key `(z.re, z.im)`. -/
def toExpKey (z : ℂ) : ExpKey := toLex (z.re, z.im)

/-- Recover a complex exponent from its lexicographic key. -/
def ofExpKey (e : ExpKey) : ℂ := ⟨(ofLex e).1, (ofLex e).2⟩

@[simp]
theorem ofExpKey_toExpKey (z : ℂ) : ofExpKey (toExpKey z) = z := by
  cases z; rfl

@[simp]
theorem toExpKey_ofExpKey (e : ExpKey) : toExpKey (ofExpKey e) = e := by
  cases e; rfl

@[simp]
theorem toExpKey_zero : toExpKey 0 = 0 := by rfl

@[simp]
theorem ofExpKey_zero : ofExpKey 0 = 0 := by rfl

@[simp]
theorem toExpKey_add (a b : ℂ) : toExpKey (a + b) = toExpKey a + toExpKey b := by rfl

@[simp]
theorem ofExpKey_add (a b : ExpKey) : ofExpKey (a + b) = ofExpKey a + ofExpKey b := by rfl

@[simp]
theorem toExpKey_neg (a : ℂ) : toExpKey (-a) = -toExpKey a := by rfl

@[simp]
theorem toExpKey_sub (a b : ℂ) : toExpKey (a - b) = toExpKey a - toExpKey b := by rfl

@[simp]
theorem ofExpKey_sub (a b : ExpKey) : ofExpKey (a - b) = ofExpKey a - ofExpKey b := by rfl

@[simp]
theorem ofExpKey_re (e : ExpKey) : (ofExpKey e).re = (ofLex e).1 := by rfl

@[simp]
theorem ofExpKey_im (e : ExpKey) : (ofExpKey e).im = (ofLex e).2 := by rfl

/-- `toExpKey` is injective. -/
theorem toExpKey_injective : Function.Injective toExpKey :=
  Function.LeftInverse.injective ofExpKey_toExpKey

/-- Additive equivalence `ℂ ≃+ ExpKey`. -/
def expKeyEquiv : ℂ ≃+ ExpKey where
  toFun := toExpKey
  invFun := ofExpKey
  left_inv := ofExpKey_toExpKey
  right_inv := toExpKey_ofExpKey
  map_add' := toExpKey_add

/-- A `HahnSeries ExpKey ℂ` is a generalized formal power series (GFPS) in the sense of
Section 1 (conditions (i)–(ii)) when for every real threshold `M`, only finitely many
support exponents have real part at most `M`. -/
def IsGFPS (φ : HahnSeries ExpKey ℂ) : Prop :=
  ∀ M : ℝ, {e ∈ φ.support | (ofLex e).1 ≤ M}.Finite

theorem isGFPS_iff (φ : HahnSeries ExpKey ℂ) :
    IsGFPS φ ↔ ∀ M : ℝ, {e ∈ φ.support | (ofLex e).1 ≤ M}.Finite := by rfl

/-- Any subset `S : Set ExpKey` with finitely many elements of real part `≤ M` for every `M`
is partially well-ordered (in fact well-founded) in `Lex (ℝ × ℝ)`. -/
theorem isPWO_of_finite_re_le {S : Set ExpKey}
    (hS : ∀ M : ℝ, {e ∈ S | (ofLex e).1 ≤ M}.Finite) : S.IsPWO := by
  rw [Set.isPWO_iff_isWF, Set.isWF_iff_no_descending_seq]
  intro f hf hmem_all
  have hmem : ∀ n, f n ∈ {e ∈ S | (ofLex e).1 ≤ (ofLex (f 0)).1} := by
    intro n
    refine ⟨hmem_all n, ?_⟩
    have hle : f n ≤ f 0 := by
      induction n with
      | zero => exact le_rfl
      | succ k ih => exact le_of_lt (lt_of_lt_of_le (hf (Nat.lt_succ_self k)) ih)
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq]
    · rw [Prod.Lex.lt_iff] at hlt
      rcases hlt with h1 | ⟨h1, _⟩
      · exact le_of_lt h1
      · exact le_of_eq h1
  have hfin := hS (ofLex (f 0)).1
  have hinj : Function.Injective f := hf.injective
  exact (Set.infinite_range_of_injective hinj) (hfin.subset (Set.range_subset_iff.mpr hmem))

/-- Construct a `HahnSeries ExpKey ℂ` directly from a coefficient function whose support has
finitely many exponents with real part `≤ M` for every `M`. -/
def mkGFPS (c : ℂ → ℂ)
    (hfin : ∀ M : ℝ, {e : ExpKey | c (ofExpKey e) ≠ 0 ∧ (ofLex e).1 ≤ M}.Finite) :
    HahnSeries ExpKey ℂ where
  coeff e := c (ofExpKey e)
  isPWO_support' := isPWO_of_finite_re_le (by
    intro M
    simpa [Function.mem_support] using hfin M)

@[simp]
theorem mkGFPS_coeff (c : ℂ → ℂ)
    (hfin : ∀ M : ℝ, {e : ExpKey | c (ofExpKey e) ≠ 0 ∧ (ofLex e).1 ≤ M}.Finite)
    (e : ExpKey) : (mkGFPS c hfin).coeff e = c (ofExpKey e) := by rfl

theorem isGFPS_mkGFPS (c : ℂ → ℂ)
    (hfin : ∀ M : ℝ, {e : ExpKey | c (ofExpKey e) ≠ 0 ∧ (ofLex e).1 ≤ M}.Finite) :
    IsGFPS (mkGFPS c hfin) := by
  intro M
  simpa [HahnSeries.mem_support] using hfin M

/-- `IsGFPS` for zero. -/
theorem isGFPS_zero : IsGFPS (0 : HahnSeries ExpKey ℂ) := by
  intro M
  simp

/-- `IsGFPS` for `HahnSeries.single`. -/
theorem isGFPS_single (e : ExpKey) (a : ℂ) : IsGFPS (HahnSeries.single e a) := by
  intro M
  exact (Set.finite_singleton e).subset fun x hx => by
    have hx' : x ∈ (HahnSeries.single e a).support := hx.1
    exact HahnSeries.support_single_subset hx'

/-- `IsGFPS` for `1`. -/
theorem isGFPS_one : IsGFPS (1 : HahnSeries ExpKey ℂ) := by
  rw [← HahnSeries.single_zero_one]
  exact isGFPS_single 0 1

/-- `IsGFPS` for scalar constants `HahnSeries.C a`. -/
theorem isGFPS_C (a : ℂ) : IsGFPS (HahnSeries.C a) :=
  isGFPS_single 0 a

/-- `IsGFPS` is closed under addition. -/
theorem isGFPS_add {φ ψ : HahnSeries ExpKey ℂ} (hφ : IsGFPS φ) (hψ : IsGFPS ψ) :
    IsGFPS (φ + ψ) := by
  intro M
  refine ((hφ M).union (hψ M)).subset fun e he => ?_
  rcases HahnSeries.support_add_subset (x := φ) (y := ψ) he.1 with h1 | h2
  · exact Or.inl ⟨h1, he.2⟩
  · exact Or.inr ⟨h2, he.2⟩

/-- `IsGFPS` is closed under negation. -/
theorem isGFPS_neg {φ : HahnSeries ExpKey ℂ} (hφ : IsGFPS φ) : IsGFPS (-φ) := by
  intro M
  simpa [HahnSeries.support_neg] using hφ M

/-- `IsGFPS` is closed under scalar multiplication. -/
theorem isGFPS_smul (a : ℂ) {φ : HahnSeries ExpKey ℂ} (hφ : IsGFPS φ) : IsGFPS (a • φ) := by
  intro M
  refine (hφ M).subset fun e he => ⟨?_, he.2⟩
  have h1 : (a • φ).coeff e ≠ 0 := he.1
  rw [HahnSeries.coeff_smul] at h1
  exact right_ne_zero_of_mul h1

private lemma exists_min_re_of_isGFPS {φ : HahnSeries ExpKey ℂ} (hφ : IsGFPS φ) :
    ∃ m : ℝ, ∀ e ∈ φ.support, m ≤ (ofLex e).1 := by
  by_cases hne : φ.support.Nonempty
  · obtain ⟨e₀, he₀⟩ := hne
    have hfin := hφ (ofLex e₀).1
    have hne' : {e ∈ φ.support | (ofLex e).1 ≤ (ofLex e₀).1}.Nonempty :=
      ⟨e₀, he₀, le_rfl⟩
    have himg : ((fun e : ExpKey => (ofLex e).1) ''
        {e ∈ φ.support | (ofLex e).1 ≤ (ofLex e₀).1}).Finite := hfin.image _
    obtain ⟨m, hm_mem, hm_min⟩ := Set.Finite.exists_minimal himg (hne'.image _)
    refine ⟨m, fun e he => ?_⟩
    by_cases hle : (ofLex e).1 ≤ (ofLex e₀).1
    · by_contra hlt
      push Not at hlt
      have := hm_min ⟨e, ⟨he, hle⟩, rfl⟩ (le_of_lt hlt)
      linarith
    · push Not at hle
      rcases hm_mem with ⟨e₁, ⟨_, he₁_le⟩, rfl⟩
      linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨0, fun e he => (hne ▸ he).elim⟩

/-- `IsGFPS` is closed under multiplication. -/
theorem isGFPS_mul {φ ψ : HahnSeries ExpKey ℂ} (hφ : IsGFPS φ) (hψ : IsGFPS ψ) :
    IsGFPS (φ * ψ) := by
  intro M
  obtain ⟨mφ, hmφ⟩ := exists_min_re_of_isGFPS hφ
  obtain ⟨mψ, hmψ⟩ := exists_min_re_of_isGFPS hψ
  let S₁ := {e ∈ φ.support | (ofLex e).1 ≤ M - mψ}
  let S₂ := {e ∈ ψ.support | (ofLex e).1 ≤ M - mφ}
  have hprod : ((fun p : ExpKey × ExpKey => p.1 + p.2) '' (S₁ ×ˢ S₂)).Finite :=
    ((hφ (M - mψ)).prod (hψ (M - mφ))).image _
  refine hprod.subset fun e he => ?_
  have hmem : e ∈ φ.support + ψ.support := HahnSeries.support_mul_subset he.1
  rcases Set.mem_add.mp hmem with ⟨a, ha, b, hb, rfl⟩
  have hre : (ofLex (a + b)).1 = (ofLex a).1 + (ofLex b).1 := rfl
  refine ⟨(a, b), ⟨⟨ha, ?_⟩, ⟨hb, ?_⟩⟩, rfl⟩
  · linarith [hmψ b hb, he.2]
  · linarith [hmφ a ha, he.2]

/-- The `ℂ`-subalgebra of generalized formal power series inside `HahnSeries ExpKey ℂ`. -/
def gfpsSubalgebra : Subalgebra ℂ (HahnSeries ExpKey ℂ) where
  carrier := {φ | IsGFPS φ}
  mul_mem' hφ hψ := isGFPS_mul hφ hψ
  one_mem' := isGFPS_one
  add_mem' hφ hψ := isGFPS_add hφ hψ
  zero_mem' := isGFPS_zero
  algebraMap_mem' a := by
    change IsGFPS (HahnSeries.C a)
    exact isGFPS_C a

/-- The formal monomial $z^\alpha$ in `HahnSeries ExpKey ℂ`. -/
noncomputable def zPow (α : ℂ) : HahnSeries ExpKey ℂ :=
  HahnSeries.single (toExpKey α) 1

theorem zPow_def (α : ℂ) : zPow α = HahnSeries.single (toExpKey α) 1 := by rfl

/-- The indeterminate $z = z^1$ in `HahnSeries ExpKey ℂ`. -/
noncomputable def zSeries : HahnSeries ExpKey ℂ := zPow 1

theorem zSeries_def : zSeries = zPow 1 := by rfl

theorem isGFPS_zPow (α : ℂ) : IsGFPS (zPow α) := isGFPS_single _ _

theorem isGFPS_zSeries : IsGFPS zSeries := isGFPS_zPow 1

@[simp]
theorem zPow_zero : zPow 0 = 1 := by
  rw [zPow_def, toExpKey_zero, HahnSeries.single_zero_one]

theorem zPow_add (α β : ℂ) : zPow (α + β) = zPow α * zPow β := by
  rw [zPow_def, zPow_def, zPow_def, HahnSeries.single_mul_single, one_mul, toExpKey_add]

theorem zPow_mul_coeff (α : ℂ) (φ : HahnSeries ExpKey ℂ) (e : ExpKey) :
    (zPow α * φ).coeff e = φ.coeff (e - toExpKey α) := by
  rw [zPow_def, HahnSeries.coeff_single_mul, one_mul]

/-- The dilatation operator $\sigma(y)(z) = y(qz)$ acting on `HahnSeries ExpKey ℂ`,
multiplying the coefficient of $z^\lambda$ by $q^\lambda$. -/
noncomputable def dilatation (q : ℂ) : HahnSeries ExpKey ℂ →ₐ[ℂ] HahnSeries ExpKey ℂ where
  toFun φ :=
    { coeff := fun e => qPow q (ofExpKey e) * φ.coeff e
      isPWO_support' := φ.isPWO_support.mono fun e he => by
        simp only [Function.mem_support, ne_eq] at he ⊢
        exact fun h => he (by simp [h]) }
  map_one' := by
    ext e
    change qPow q (ofExpKey e) * (1 : HahnSeries ExpKey ℂ).coeff e = _
    by_cases he : e = 0
    · subst he; simp [HahnSeries.coeff_one]
    · simp [HahnSeries.coeff_one, he]
  map_mul' φ ψ := by
    ext e
    change qPow q (ofExpKey e) * (φ * ψ).coeff e = _
    rw [HahnSeries.coeff_mul, HahnSeries.coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr ?_ fun p hp => ?_
    · ext p
      simp only [Finset.mem_antidiagonal, HahnSeries.mem_support, ne_eq]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨mul_ne_zero (qPow_ne_zero q _) h1, mul_ne_zero (qPow_ne_zero q _) h2, h3⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨right_ne_zero_of_mul h1, right_ne_zero_of_mul h2, h3⟩
    · rw [Finset.mem_antidiagonal] at hp
      have hadd : ofExpKey e = ofExpKey p.1 + ofExpKey p.2 := by
        rw [← hp.2.2, ofExpKey_add]
      rw [hadd, qPow_add]
      change qPow q (ofExpKey p.1) * qPow q (ofExpKey p.2) * (φ.coeff p.1 * ψ.coeff p.2) =
        (qPow q (ofExpKey p.1) * φ.coeff p.1) * (qPow q (ofExpKey p.2) * ψ.coeff p.2)
      ring
  map_zero' := by
    ext e; simp
  map_add' φ ψ := by
    ext e
    change qPow q (ofExpKey e) * (φ.coeff e + ψ.coeff e) =
      qPow q (ofExpKey e) * φ.coeff e + qPow q (ofExpKey e) * ψ.coeff e
    ring
  commutes' r := by
    ext e
    change qPow q (ofExpKey e) * (HahnSeries.C r).coeff e = (HahnSeries.C r).coeff e
    rw [HahnSeries.C_apply]
    by_cases he : e = 0
    · subst he; simp
    · simp [he]

@[simp]
theorem dilatation_coeff (q : ℂ) (φ : HahnSeries ExpKey ℂ) (e : ExpKey) :
    (dilatation q φ).coeff e = qPow q (ofExpKey e) * φ.coeff e := by rfl

/-- The `k`-fold iterate $\sigma^k$ of the dilatation operator. -/
noncomputable def dilatationPow (q : ℂ) (k : ℕ) :
    HahnSeries ExpKey ℂ →ₐ[ℂ] HahnSeries ExpKey ℂ :=
  Nat.rec (AlgHom.id ℂ _) (fun _ ih => (dilatation q).comp ih) k

@[simp]
theorem dilatationPow_zero (q : ℂ) (φ : HahnSeries ExpKey ℂ) :
    dilatationPow q 0 φ = φ := by rfl

@[simp]
theorem dilatationPow_succ (q : ℂ) (k : ℕ) (φ : HahnSeries ExpKey ℂ) :
    dilatationPow q (k + 1) φ = dilatation q (dilatationPow q k φ) := by rfl

@[simp]
theorem dilatationPow_coeff (q : ℂ) (k : ℕ) (φ : HahnSeries ExpKey ℂ) (e : ExpKey) :
    (dilatationPow q k φ).coeff e = qPow q (ofExpKey e) ^ k * φ.coeff e := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [dilatationPow_succ, dilatation_coeff, ih, pow_succ']
    ring

theorem isGFPS_dilatationPow (q : ℂ) (k : ℕ) {φ : HahnSeries ExpKey ℂ} (hφ : IsGFPS φ) :
    IsGFPS (dilatationPow q k φ) := by
  intro M
  refine (hφ M).subset fun e he => ⟨?_, he.2⟩
  have h1 : (dilatationPow q k φ).coeff e ≠ 0 := he.1
  rw [dilatationPow_coeff] at h1
  exact right_ne_zero_of_mul h1

theorem dilatationPow_zPow_mul (q lam : ℂ) (k : ℕ) (ψ : HahnSeries ExpKey ℂ) :
    dilatationPow q k (zPow lam * ψ) =
      HahnSeries.C (qPow q lam ^ k) * (zPow lam * dilatationPow q k ψ) := by
  ext e
  rw [dilatationPow_coeff, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul,
    zPow_mul_coeff, zPow_mul_coeff, dilatationPow_coeff]
  have hsub : ofExpKey e = lam + ofExpKey (e - toExpKey lam) := by
    rw [ofExpKey_sub, ofExpKey_toExpKey]; ring
  rw [hsub, qPow_add, mul_pow]
  ring

/-! ### Polynomial $q$-Difference Equations and Linearized Polynomial $L(\xi)$ -/

/-- Variable assignment for evaluating $F(z, y_0, \dots, y_n)$ at
$(z, \varphi, \sigma\varphi, \dots, \sigma^n\varphi)$. -/
noncomputable def qDiffArgs {n : ℕ} (q : ℂ) (φ : HahnSeries ExpKey ℂ) :
    Option (Fin (n + 1)) → HahnSeries ExpKey ℂ
  | none => zSeries
  | some k => dilatationPow q k.val φ

@[simp]
theorem qDiffArgs_none {n : ℕ} (q : ℂ) (φ : HahnSeries ExpKey ℂ) :
    qDiffArgs (n := n) q φ none = zSeries := by rfl

@[simp]
theorem qDiffArgs_some {n : ℕ} (q : ℂ) (φ : HahnSeries ExpKey ℂ) (k : Fin (n + 1)) :
    qDiffArgs q φ (some k) = dilatationPow q k.val φ := by rfl

/-- Evaluation of $F(z, y, \sigma y, \dots, \sigma^n y)$ on a formal series $\varphi$. -/
noncomputable def evalQDiffEq {n : ℕ} (F : MvPolynomial (Option (Fin (n + 1))) ℂ)
    (q : ℂ) (φ : HahnSeries ExpKey ℂ) : HahnSeries ExpKey ℂ :=
  MvPolynomial.aeval (qDiffArgs q φ) F

theorem evalQDiffEq_def {n : ℕ} (F : MvPolynomial (Option (Fin (n + 1))) ℂ)
    (q : ℂ) (φ : HahnSeries ExpKey ℂ) :
    evalQDiffEq F q φ = MvPolynomial.aeval (qDiffArgs q φ) F := by rfl

/-- `φ` is a generalized formal power series solution of $F(z, y, \sigma y, \dots, \sigma^n y) = 0$
(equation (1) in `main.tex`). -/
def IsFormalSolution {n : ℕ} (F : MvPolynomial (Option (Fin (n + 1))) ℂ)
    (q : ℂ) (φ : HahnSeries ExpKey ℂ) : Prop :=
  IsGFPS φ ∧ evalQDiffEq F q φ = 0

theorem isFormalSolution_iff {n : ℕ} (F : MvPolynomial (Option (Fin (n + 1))) ℂ)
    (q : ℂ) (φ : HahnSeries ExpKey ℂ) :
    IsFormalSolution F q φ ↔ IsGFPS φ ∧ evalQDiffEq F q φ = 0 := by rfl

/-- The linearized polynomial $L(\xi) = \sum_{k=0}^n A_k \xi^k$ associated to $F$ and $\varphi$
at leading exponent $\alpha \in \mathbb{C}$ (Section 1, lines 124–132):
for every $k \in \{0, \dots, n\}$,
$(\partial F / \partial y_k)(z, \varphi, \dots, \sigma^n\varphi) = A_k z^\alpha + \dots$
with all remaining exponents having real part strictly greater than $\mathrm{Re}\,\alpha$,
and $L \neq 0$ with $\deg L \le n$. -/
def HasLeadingLinearPart {n : ℕ} (F : MvPolynomial (Option (Fin (n + 1))) ℂ)
    (q : ℂ) (φ : HahnSeries ExpKey ℂ) (α : ℂ) (L : Polynomial ℂ) : Prop :=
  L ≠ 0 ∧ L.natDegree ≤ n ∧
    ∀ k : Fin (n + 1),
      (evalQDiffEq (MvPolynomial.pderiv (some k) F) q φ).coeff (toExpKey α) = L.coeff k.val ∧
      ∀ e ∈ (evalQDiffEq (MvPolynomial.pderiv (some k) F) q φ).support,
        e = toExpKey α ∨ α.re < (ofLex e).1

theorem hasLeadingLinearPart_iff {n : ℕ} (F : MvPolynomial (Option (Fin (n + 1))) ℂ)
    (q : ℂ) (φ : HahnSeries ExpKey ℂ) (α : ℂ) (L : Polynomial ℂ) :
    HasLeadingLinearPart F q φ α L ↔
      L ≠ 0 ∧ L.natDegree ≤ n ∧
        ∀ k : Fin (n + 1),
          (evalQDiffEq (MvPolynomial.pderiv (some k) F) q φ).coeff (toExpKey α) = L.coeff k.val ∧
          ∀ e ∈ (evalQDiffEq (MvPolynomial.pderiv (some k) F) q φ).support,
            e = toExpKey α ∨ α.re < (ofLex e).1 := by rfl

/-- Application of the linear $q$-difference operator $L(q^\lambda \sigma)$ to a GFPS $\psi$:
$L(q^\lambda \sigma)\psi = \sum_{k=0}^{\deg L} A_k q^{k\lambda} \sigma^k \psi$. -/
noncomputable def applyLinearOp (L : Polynomial ℂ) (q lam : ℂ) (ψ : HahnSeries ExpKey ℂ) :
    HahnSeries ExpKey ℂ :=
  L.sum fun k a => HahnSeries.C (a * qPow q lam ^ k) * dilatationPow q k ψ

theorem applyLinearOp_def (L : Polynomial ℂ) (q lam : ℂ) (ψ : HahnSeries ExpKey ℂ) :
    applyLinearOp L q lam ψ =
      L.sum fun k a => HahnSeries.C (a * qPow q lam ^ k) * dilatationPow q k ψ := by rfl

theorem applyLinearOp_coeff (L : Polynomial ℂ) (q lam : ℂ) (ψ : HahnSeries ExpKey ℂ)
    (e : ExpKey) :
    (applyLinearOp L q lam ψ).coeff e =
      L.eval (qPow q lam * qPow q (ofExpKey e)) * ψ.coeff e := by
  unfold applyLinearOp
  rw [Polynomial.sum_def, HahnSeries.coeff_sum]
  simp only [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul, dilatationPow_coeff]
  rw [Polynomial.eval_eq_sum_range]
  have hsub : L.support ⊆ Finset.range (L.natDegree + 1) := by
    intro k hk
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp k hk))
  rw [Finset.sum_mul, ← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow]; ring
  · intro k _ hk
    simp only [Polynomial.mem_support_iff, not_not] at hk
    simp [hk]

/-! ### Multi-Index Quantities and Diophantine Condition -/

/-- The degree $|{\bf m}| = m_1 + \dots + m_s$ of a multi-index `m : Fin s →₀ ℕ`. -/
def multiDeg {s : ℕ} (m : Fin s →₀ ℕ) : ℕ :=
  m.sum fun _ k => k

theorem multiDeg_def {s : ℕ} (m : Fin s →₀ ℕ) :
    multiDeg m = m.sum fun _ k => k := by rfl

@[simp]
theorem multiDeg_zero {s : ℕ} : multiDeg (0 : Fin s →₀ ℕ) = 0 := by
  simp [multiDeg_def]

@[simp]
theorem multiDeg_single {s : ℕ} (i : Fin s) (k : ℕ) :
    multiDeg (Finsupp.single i k) = k := by
  simp [multiDeg_def]

@[simp]
theorem multiDeg_add {s : ℕ} (m₁ m₂ : Fin s →₀ ℕ) :
    multiDeg (m₁ + m₂) = multiDeg m₁ + multiDeg m₂ := by
  simp only [multiDeg_def]
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

theorem multiDeg_eq_sum {s : ℕ} (m : Fin s →₀ ℕ) :
    multiDeg m = ∑ i : Fin s, m i := by
  rw [multiDeg_def, Finsupp.sum_fintype _ _ (fun _ => rfl)]

theorem multiDeg_pos_iff {s : ℕ} {m : Fin s →₀ ℕ} :
    0 < multiDeg m ↔ m ≠ 0 := by
  rw [multiDeg_eq_sum, Finset.sum_pos_iff]
  constructor
  · rintro ⟨i, _, hi⟩ h0
    simp [h0] at hi
  · intro hm
    have hex : ∃ i, m i ≠ 0 := by
      by_contra h
      push Not at h
      exact hm (Finsupp.ext h)
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, Finset.mem_univ i, Nat.pos_of_ne_zero hi⟩

theorem multiDeg_lt_of_lt {s : ℕ} {p m : Fin s →₀ ℕ} (h : p < m) :
    multiDeg p < multiDeg m := by
  rw [multiDeg_eq_sum, multiDeg_eq_sum]
  rw [lt_iff_le_and_ne] at h
  have hle : ∀ i ∈ Finset.univ, p i ≤ m i := fun i _ => h.1 i
  have hex : ∃ i ∈ Finset.univ, p i < m i := by
    by_contra hall
    push Not at hall
    apply h.2
    ext i
    exact le_antisymm (h.1 i) (hall i (Finset.mem_univ i))
  exact Finset.sum_lt_sum hle hex

theorem multiDeg_sub {s : ℕ} {p m : Fin s →₀ ℕ} (h : p ≤ m) :
    multiDeg (m - p) = multiDeg m - multiDeg p := by
  have hadd : (m - p) + p = m := tsub_add_cancel_of_le h
  have := congr_arg multiDeg hadd
  rw [multiDeg_add] at this
  omega

/-- The complex linear combination ${\bf m} \cdot \boldsymbol{\alpha} = \sum_i m_i \alpha_i$. -/
def multiDot {s : ℕ} (m : Fin s →₀ ℕ) (α : Fin s → ℂ) : ℂ :=
  m.sum fun i k => (k : ℂ) * α i

theorem multiDot_def {s : ℕ} (m : Fin s →₀ ℕ) (α : Fin s → ℂ) :
    multiDot m α = m.sum fun i k => (k : ℂ) * α i := by rfl

@[simp]
theorem multiDot_zero {s : ℕ} (α : Fin s → ℂ) : multiDot (0 : Fin s →₀ ℕ) α = 0 := by
  simp [multiDot_def]

@[simp]
theorem multiDot_single {s : ℕ} (i : Fin s) (k : ℕ) (α : Fin s → ℂ) :
    multiDot (Finsupp.single i k) α = (k : ℂ) * α i := by
  simp [multiDot_def]

@[simp]
theorem multiDot_add {s : ℕ} (m₁ m₂ : Fin s →₀ ℕ) (α : Fin s → ℂ) :
    multiDot (m₁ + m₂) α = multiDot m₁ α + multiDot m₂ α := by
  simp only [multiDot_def]
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring)

theorem multiDot_eq_sum {s : ℕ} (m : Fin s →₀ ℕ) (α : Fin s → ℂ) :
    multiDot m α = ∑ i : Fin s, (m i : ℂ) * α i := by
  rw [multiDot_def, Finsupp.sum_fintype _ _ (fun _ => by simp)]

/-- The product ${\bf q}^{\bf m} = q_1^{m_1} \dots q_s^{m_s}$ where $q_i = q^{\alpha_i}$. -/
noncomputable def qProd {s : ℕ} (q : ℂ) (α : Fin s → ℂ) (m : Fin s →₀ ℕ) : ℂ :=
  ∏ i : Fin s, qPow q (α i) ^ m i

theorem qProd_def {s : ℕ} (q : ℂ) (α : Fin s → ℂ) (m : Fin s →₀ ℕ) :
    qProd q α m = ∏ i : Fin s, qPow q (α i) ^ m i := by rfl

/-- `qProd q α m = qPow q (multiDot m α)`. -/
theorem qProd_eq_qPow {s : ℕ} (q : ℂ) (α : Fin s → ℂ) (m : Fin s →₀ ℕ) :
    qProd q α m = qPow q (multiDot m α) := by
  rw [qProd_def, multiDot_eq_sum, qPow_def, Finset.sum_mul, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← qPow_def, qPow_nat_mul]

@[simp]
theorem qProd_zero {s : ℕ} (q : ℂ) (α : Fin s → ℂ) : qProd q α 0 = 1 := by
  simp [qProd_def]

theorem qProd_add {s : ℕ} (q : ℂ) (α : Fin s → ℂ) (m₁ m₂ : Fin s →₀ ℕ) :
    qProd q α (m₁ + m₂) = qProd q α m₁ * qProd q α m₂ := by
  rw [qProd_eq_qPow, qProd_eq_qPow, qProd_eq_qPow, multiDot_add, qPow_add]

theorem qProd_ne_zero {s : ℕ} (q : ℂ) (α : Fin s → ℂ) (m : Fin s →₀ ℕ) :
    qProd q α m ≠ 0 := by
  rw [qProd_eq_qPow]
  exact qPow_ne_zero _ _

/-- The weight $s_{\bf m} = \max(1, |q_1|^{m_1} \dots |q_s|^{m_s})$ (Section 2.2, line 287). -/
noncomputable def sWeight {s : ℕ} (q : ℂ) (α : Fin s → ℂ) (m : Fin s →₀ ℕ) : ℝ :=
  max 1 ‖qProd q α m‖

theorem sWeight_def {s : ℕ} (q : ℂ) (α : Fin s → ℂ) (m : Fin s →₀ ℕ) :
    sWeight q α m = max 1 ‖qProd q α m‖ := by rfl

theorem one_le_sWeight {s : ℕ} (q : ℂ) (α : Fin s → ℂ) (m : Fin s →₀ ℕ) :
    1 ≤ sWeight q α m := le_max_left _ _

theorem sWeight_pos {s : ℕ} (q : ℂ) (α : Fin s → ℂ) (m : Fin s →₀ ℕ) :
    0 < sWeight q α m := lt_of_lt_of_le zero_lt_one (one_le_sWeight q α m)

theorem norm_qProd_le_sWeight {s : ℕ} (q : ℂ) (α : Fin s → ℂ) (m : Fin s →₀ ℕ) :
    ‖qProd q α m‖ ≤ sWeight q α m := le_max_right _ _

/-- $\epsilon_{\bf m} = |L(q^\lambda {\bf q}^{\bf m})|^{-1}$ (Section 2.2, line 287). -/
noncomputable def epsL {s : ℕ} (L : Polynomial ℂ) (q lam : ℂ) (α : Fin s → ℂ)
    (m : Fin s →₀ ℕ) : ℝ :=
  ‖L.eval (qPow q lam * qProd q α m)‖⁻¹

theorem epsL_def {s : ℕ} (L : Polynomial ℂ) (q lam : ℂ) (α : Fin s → ℂ) (m : Fin s →₀ ℕ) :
    epsL L q lam α m = ‖L.eval (qPow q lam * qProd q α m)‖⁻¹ := by rfl

/-- $\varepsilon_{\bf m}(a) = |q^\lambda {\bf q}^{\bf m} - a|^{-1}$ (Section 2.3, line 414). -/
noncomputable def epsRoot {s : ℕ} (q lam : ℂ) (α : Fin s → ℂ) (a : ℂ)
    (m : Fin s →₀ ℕ) : ℝ :=
  ‖qPow q lam * qProd q α m - a‖⁻¹

theorem epsRoot_def {s : ℕ} (q lam : ℂ) (α : Fin s → ℂ) (a : ℂ) (m : Fin s →₀ ℕ) :
    epsRoot q lam α a m = ‖qPow q lam * qProd q α m - a‖⁻¹ := by rfl

/-- The Diophantine condition \eqref{smalldiv+} of Theorem 1 for a complex number `a ≠ 0`
(with constants `c > 0`, `ν > 0`):
$|(\lambda + \sum_{i=1}^s m_i \alpha_i)\ln q - \ln a - 2\pi k i| > c |{\bf m}|^{-\nu}$
for all ${\bf m} \in \mathbb{Z}_+^s \setminus \{0\}$ and $k \in \mathbb{Z}$. -/
def DiophantineCond {s : ℕ} (q lam : ℂ) (α : Fin s → ℂ) (a : ℂ) (c ν : ℝ) : Prop :=
  0 < c ∧ 0 < ν ∧
    ∀ (m : Fin s →₀ ℕ), m ≠ 0 → ∀ k : ℤ,
      c * (multiDeg m : ℝ) ^ (-ν) <
        ‖(lam + multiDot m α) * logBranch q - logBranch a - 2 * Real.pi * (k : ℂ) * I‖

theorem diophantineCond_iff {s : ℕ} (q lam : ℂ) (α : Fin s → ℂ) (a : ℂ) (c ν : ℝ) :
    DiophantineCond q lam α a c ν ↔
      0 < c ∧ 0 < ν ∧
        ∀ (m : Fin s →₀ ℕ), m ≠ 0 → ∀ k : ℤ,
          c * (multiDeg m : ℝ) ^ (-ν) <
            ‖(lam + multiDot m α) * logBranch q - logBranch a - 2 * Real.pi * (k : ℂ) * I‖ := by
  rfl

/-- Note that `DiophantineCond` is invariant under replacing `logBranch a` by any other
logarithm `w` of `a` (since `w - logBranch a ∈ 2π i ℤ`). -/
theorem diophantineCond_of_exp_eq {s : ℕ} {q lam : ℂ} {α : Fin s → ℂ} {a w : ℂ} {c ν : ℝ}
    (ha : a ≠ 0) (hw : Complex.exp w = a) (hc : 0 < c) (hν : 0 < ν)
    (h : ∀ (m : Fin s →₀ ℕ), m ≠ 0 → ∀ k : ℤ,
      c * (multiDeg m : ℝ) ^ (-ν) <
        ‖(lam + multiDot m α) * logBranch q - w - 2 * Real.pi * (k : ℂ) * I‖) :
    DiophantineCond q lam α a c ν := by
  refine ⟨hc, hν, fun m hm k => ?_⟩
  have hexp : Complex.exp (w - logBranch a) = 1 := by
    rw [Complex.exp_sub, hw, exp_logBranch ha, div_self ha]
  obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.mp hexp
  have heq : (lam + multiDot m α) * logBranch q - logBranch a - 2 * Real.pi * (k : ℂ) * I =
      (lam + multiDot m α) * logBranch q - w - 2 * Real.pi * ((k - j : ℤ) : ℂ) * I := by
    push_cast
    linear_combination hj
  rw [heq]
  exact h m hm (k - j)

/-! ### Open Sectors and Holomorphic Branches of $z^\alpha$ -/

/-- Open sector of opening `< 2π` at the origin:
$S(\theta_1, \theta_2, \delta) = \{r e^{i\theta} : 0 < r < \delta,\ \theta_1 < \theta < \theta_2\}$.
Defined intrinsically via the rotated slit plane so openness and holomorphicity are immediate. -/
noncomputable def sector (θ₁ θ₂ δ : ℝ) : Set ℂ :=
  {z : ℂ | ‖z‖ < δ ∧
    z * Complex.exp (-(((θ₁ + θ₂) / 2 : ℝ) : ℂ) * I) ∈ Complex.slitPlane ∧
    |(z * Complex.exp (-(((θ₁ + θ₂) / 2 : ℝ) : ℂ) * I)).arg| < (θ₂ - θ₁) / 2}

theorem mem_sector_iff (θ₁ θ₂ δ : ℝ) (z : ℂ) :
    z ∈ sector θ₁ θ₂ δ ↔
      ‖z‖ < δ ∧
      z * Complex.exp (-(((θ₁ + θ₂) / 2 : ℝ) : ℂ) * I) ∈ Complex.slitPlane ∧
      |(z * Complex.exp (-(((θ₁ + θ₂) / 2 : ℝ) : ℂ) * I)).arg| < (θ₂ - θ₁) / 2 := by rfl

/-- Every point of `sector θ₁ θ₂ δ` is nonzero. -/
theorem sector_ne_zero {θ₁ θ₂ δ : ℝ} {z : ℂ} (hz : z ∈ sector θ₁ θ₂ δ) : z ≠ 0 := by
  intro h0
  have hsp := hz.2.1
  rw [h0, zero_mul] at hsp
  exact Complex.zero_notMem_slitPlane hsp

/-- The holomorphic branch of $\log z$ on `sector θ₁ θ₂ δ` centered at $(\theta_1 + \theta_2)/2$. -/
noncomputable def sectorLog (θ₁ θ₂ : ℝ) (z : ℂ) : ℂ :=
  Complex.log (z * Complex.exp (-(((θ₁ + θ₂) / 2 : ℝ) : ℂ) * I)) +
    (((θ₁ + θ₂) / 2 : ℝ) : ℂ) * I

theorem sectorLog_def (θ₁ θ₂ : ℝ) (z : ℂ) :
    sectorLog θ₁ θ₂ z =
      Complex.log (z * Complex.exp (-(((θ₁ + θ₂) / 2 : ℝ) : ℂ) * I)) +
        (((θ₁ + θ₂) / 2 : ℝ) : ℂ) * I := by rfl

/-- The holomorphic branch of $z^\alpha = \exp(\alpha \log z)$ on `sector θ₁ θ₂ δ`. -/
noncomputable def sectorPow (θ₁ θ₂ : ℝ) (α : ℂ) (z : ℂ) : ℂ :=
  Complex.exp (α * sectorLog θ₁ θ₂ z)

theorem sectorPow_def (θ₁ θ₂ : ℝ) (α : ℂ) (z : ℂ) :
    sectorPow θ₁ θ₂ α z = Complex.exp (α * sectorLog θ₁ θ₂ z) := by rfl

theorem sector_isOpen (θ₁ θ₂ δ : ℝ) : IsOpen (sector θ₁ θ₂ δ) := by
  let rot : ℂ → ℂ := fun z => z * Complex.exp (-(((θ₁ + θ₂) / 2 : ℝ) : ℂ) * I)
  have hrot_cont : Continuous rot := continuous_id.mul continuous_const
  have h1 : IsOpen {z : ℂ | ‖z‖ < δ} := isOpen_lt continuous_norm continuous_const
  have h2 : IsOpen {z : ℂ | rot z ∈ Complex.slitPlane} :=
    Complex.isOpen_slitPlane.preimage hrot_cont
  have h3 : IsOpen {z : ℂ | rot z ∈ Complex.slitPlane ∧ |(rot z).arg| < (θ₂ - θ₁) / 2} := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have hcont_at : ContinuousAt (fun w => |(rot w).arg|) z := by
      have harg : ContinuousAt Complex.arg (rot z) :=
        Complex.continuousAt_arg hz.1
      exact (harg.comp hrot_cont.continuousAt).abs
    have hlt_nhds : {w : ℂ | |(rot w).arg| < (θ₂ - θ₁) / 2} ∈ nhds z :=
      hcont_at.preimage_mem_nhds (Iio_mem_nhds hz.2)
    have hsp_nhds : {w : ℂ | rot w ∈ Complex.slitPlane} ∈ nhds z :=
      h2.mem_nhds hz.1
    exact Filter.inter_mem hsp_nhds hlt_nhds
  simpa [sector, rot, Set.ofPred_and, and_assoc] using h1.inter h3

theorem exp_sectorLog {θ₁ θ₂ δ : ℝ} {z : ℂ} (hz : z ∈ sector θ₁ θ₂ δ) :
    Complex.exp (sectorLog θ₁ θ₂ z) = z := by
  rw [sectorLog_def, Complex.exp_add]
  have hne : z * Complex.exp (-(((θ₁ + θ₂) / 2 : ℝ) : ℂ) * I) ≠ 0 :=
    Complex.slitPlane_ne_zero hz.2.1
  rw [Complex.exp_log hne, mul_assoc, ← Complex.exp_add]
  simp

theorem sectorLog_re {θ₁ θ₂ δ : ℝ} {z : ℂ} (_hz : z ∈ sector θ₁ θ₂ δ) :
    (sectorLog θ₁ θ₂ z).re = Real.log ‖z‖ := by
  rw [sectorLog_def]
  simp only [Complex.add_re, Complex.log_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
  rw [norm_mul, show -(((θ₁ + θ₂) / 2 : ℝ) : ℂ) * I = ((-(θ₁ + θ₂) / 2 : ℝ) : ℂ) * I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]

theorem sectorLog_im_mem_Ioo {θ₁ θ₂ δ : ℝ} {z : ℂ} (hz : z ∈ sector θ₁ θ₂ δ) :
    θ₁ < (sectorLog θ₁ θ₂ z).im ∧ (sectorLog θ₁ θ₂ z).im < θ₂ := by
  rw [sectorLog_def]
  simp only [Complex.add_im, Complex.log_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
    mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
  have hlt := abs_lt.mp hz.2.2
  constructor <;> linarith

/-- Polar coordinates characterization: for `0 < r < δ`, `θ₁ < θ < θ₂` with `θ₂ - θ₁ < 2π`,
the point `r * exp (θ * I)` belongs to `sector θ₁ θ₂ δ`. -/
theorem polar_mem_sector {θ₁ θ₂ δ r θ : ℝ} (hopen : θ₂ - θ₁ < 2 * Real.pi)
    (hr₀ : 0 < r) (hr : r < δ) (hθ₁ : θ₁ < θ) (hθ₂ : θ < θ₂) :
    (r : ℂ) * Complex.exp ((θ : ℂ) * I) ∈ sector θ₁ θ₂ δ := by
  set θ₀ : ℝ := (θ₁ + θ₂) / 2 with hθ₀
  have hdiff_abs : |θ - θ₀| < (θ₂ - θ₁) / 2 := by
    rw [abs_lt]; constructor <;> linarith [hθ₀]
  have hdiff_pi : |θ - θ₀| < Real.pi := by linarith
  have hrot : (r : ℂ) * Complex.exp ((θ : ℂ) * I) * Complex.exp (-(θ₀ : ℂ) * I) =
      (r : ℂ) * Complex.exp (((θ - θ₀ : ℝ) : ℂ) * I) := by
    rw [mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have harg : ((r : ℂ) * Complex.exp (((θ - θ₀ : ℝ) : ℂ) * I)).arg = θ - θ₀ := by
    rw [Complex.arg_real_mul _ hr₀, Complex.arg_exp_mul_I, toIocMod_eq_self]
    exact ⟨by linarith [(abs_lt.mp hdiff_pi).1], by linarith [(abs_lt.mp hdiff_pi).2]⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hr
  · rw [hrot, Complex.mem_slitPlane_iff_arg, harg]
    exact ⟨(abs_lt.mp hdiff_pi).2.ne,
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hr₀.ne') (Complex.exp_ne_zero _)⟩
  · rw [hrot, harg]
    exact hdiff_abs

theorem sectorPow_add (θ₁ θ₂ : ℝ) (α β z : ℂ) :
    sectorPow θ₁ θ₂ (α + β) z = sectorPow θ₁ θ₂ α z * sectorPow θ₁ θ₂ β z := by
  rw [sectorPow_def, sectorPow_def, sectorPow_def, add_mul, Complex.exp_add]

@[simp]
theorem sectorPow_zero (θ₁ θ₂ : ℝ) (z : ℂ) : sectorPow θ₁ θ₂ 0 z = 1 := by
  simp [sectorPow_def]

theorem sectorPow_nat_mul (θ₁ θ₂ : ℝ) (k : ℕ) (α z : ℂ) :
    sectorPow θ₁ θ₂ ((k : ℂ) * α) z = sectorPow θ₁ θ₂ α z ^ k := by
  rw [sectorPow_def, sectorPow_def, mul_assoc, ← Complex.exp_nat_mul]

/-- Norm bound for `sectorPow` on an open sector:
`|z^α| ≤ δ^(Re α) * exp(max(|θ₁|, |θ₂|) * |Im α|)` when `Re α > 0` and `z ∈ sector θ₁ θ₂ δ`. -/
theorem norm_sectorPow_le {θ₁ θ₂ δ : ℝ} {α z : ℂ} (hα : 0 < α.re)
    (hz : z ∈ sector θ₁ θ₂ δ) :
    ‖sectorPow θ₁ θ₂ α z‖ ≤
      δ ^ α.re * Real.exp (max |θ₁| |θ₂| * |α.im|) := by
  rw [sectorPow_def, Complex.norm_exp, Complex.mul_re, sectorLog_re hz]
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr (sector_ne_zero hz)
  have hδ_pos : 0 < δ := lt_trans hz_pos hz.1
  have him := sectorLog_im_mem_Ioo hz
  have him_abs : |(sectorLog θ₁ θ₂ z).im| ≤ max |θ₁| |θ₂| := by
    rw [abs_le]
    constructor
    · exact le_trans (neg_le_neg (le_max_left _ _)) (le_trans (neg_abs_le θ₁) him.1.le)
    · exact le_trans him.2.le (le_trans (le_abs_self θ₂) (le_max_right _ _))
  have h1 : α.re * Real.log ‖z‖ ≤ α.re * Real.log δ :=
    mul_le_mul_of_nonneg_left (Real.log_le_log hz_pos hz.1.le) hα.le
  have h2 : -(α.im * (sectorLog θ₁ θ₂ z).im) ≤ max |θ₁| |θ₂| * |α.im| := by
    calc -(α.im * (sectorLog θ₁ θ₂ z).im)
        ≤ |-(α.im * (sectorLog θ₁ θ₂ z).im)| := le_abs_self _
      _ = |α.im| * |(sectorLog θ₁ θ₂ z).im| := by rw [abs_neg, abs_mul]
      _ ≤ |α.im| * max |θ₁| |θ₂| :=
          mul_le_mul_of_nonneg_left him_abs (abs_nonneg _)
      _ = max |θ₁| |θ₂| * |α.im| := mul_comm _ _
  calc Real.exp (α.re * Real.log ‖z‖ - α.im * (sectorLog θ₁ θ₂ z).im)
      ≤ Real.exp (α.re * Real.log δ + max |θ₁| |θ₂| * |α.im|) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (α.re * Real.log δ) * Real.exp (max |θ₁| |θ₂| * |α.im|) := Real.exp_add _ _
    _ = δ ^ α.re * Real.exp (max |θ₁| |θ₂| * |α.im|) := by
        rw [Real.rpow_def_of_pos hδ_pos, mul_comm (Real.log δ) α.re]

/-- `sectorLog` is holomorphic on `sector θ₁ θ₂ δ`. -/
theorem differentiableOn_sectorLog (θ₁ θ₂ δ : ℝ) :
    DifferentiableOn ℂ (sectorLog θ₁ θ₂) (sector θ₁ θ₂ δ) := by
  intro z hz
  have hrot : DifferentiableAt ℂ
      (fun w => w * Complex.exp (-(((θ₁ + θ₂) / 2 : ℝ) : ℂ) * I)) z :=
    differentiableAt_id.mul (differentiableAt_const _)
  have hlog : DifferentiableAt ℂ Complex.log
      (z * Complex.exp (-(((θ₁ + θ₂) / 2 : ℝ) : ℂ) * I)) :=
    Complex.differentiableAt_log hz.2.1
  exact ((hlog.comp z hrot).add (differentiableAt_const _)).differentiableWithinAt

/-- `sectorPow θ₁ θ₂ α` is holomorphic on `sector θ₁ θ₂ δ`. -/
theorem differentiableOn_sectorPow (θ₁ θ₂ δ : ℝ) (α : ℂ) :
    DifferentiableOn ℂ (sectorPow θ₁ θ₂ α) (sector θ₁ θ₂ δ) := by
  intro z hz
  have h := (differentiableOn_sectorLog θ₁ θ₂ δ z hz).const_mul α
  exact h.cexp

end

end Papers.arxiv_2209_09365
