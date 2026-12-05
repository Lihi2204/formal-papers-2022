module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Movasati, "Computing the lines of a
   smooth cubic surface", arXiv:2210.13947, https://arxiv.org/abs/2210.13947, DOI:
   https://doi.org/10.4310/arkiv.2025.v63.n2.a7. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_13947.PeriodFunctional

import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Convergent Power-Series Evaluation Homomorphism

Formalization under standard Lean axioms of absolute summability (`IsAbsSummableAt`,
`PolyAbsSummableAt`) and complex evaluation (`seriesEval`, `polySeriesEval`) on `SeriesRing` and
`MvPolynomial σ SeriesRing`, with Cauchy-product, `pderiv`, `aeval`, and degree-`2`
`periodFunctional` compatibility on `Metric.ball 0 (1 / 20)`.

## Main declarations

- `Papers.«arxiv-2210.13947».seriesTerm`, `Papers.«arxiv-2210.13947».IsAbsSummableAt`,
  `Papers.«arxiv-2210.13947».seriesEval`, `Papers.«arxiv-2210.13947».IsAbsSummableAt.mul`,
  `Papers.«arxiv-2210.13947».seriesEval_mul`.
- `Papers.«arxiv-2210.13947».PolyAbsSummableAt`, `Papers.«arxiv-2210.13947».polySeriesEval`,
  `Papers.«arxiv-2210.13947».polySeriesEval_cubicSeriesPoly`,
  `Papers.«arxiv-2210.13947».polySeriesEval_pderiv`,
  `Papers.«arxiv-2210.13947».polySeriesEval_aeval`,
  `Papers.«arxiv-2210.13947».seriesEval_periodFunctional_of_isHomogeneous_two`.

## Source correspondence

In `main.tex` (Theorem `\ref{main}`, Section 2, lines 447--486):
analytic evaluation of formal series in `ℚ(ζ₆)[[t]]` near `t = 0`.
-/

@[expose] public section

namespace Papers.arxiv_2210_13947

section Generators
variable (t : CubicExponent → ℂ)

/-- Monomial summand `(coeff a f) · t^a` of `f : SeriesRing` at `t : CubicExponent → ℂ`. -/
noncomputable def seriesTerm (f : SeriesRing) (a : CubicExponent →₀ ℕ) : ℂ :=
  cyclotomic6ToComplex (MvPowerSeries.coeff a f) * a.prod fun α n ↦ t α ^ n
theorem seriesTerm_def (f : SeriesRing) (a : CubicExponent →₀ ℕ) :
    seriesTerm t f a =
      cyclotomic6ToComplex (MvPowerSeries.coeff a f) * a.prod fun α n ↦ t α ^ n := rfl
/-- Absolute summability of `f : SeriesRing` at `t : CubicExponent → ℂ`. -/
def IsAbsSummableAt (f : SeriesRing) : Prop :=
  Summable fun a : CubicExponent →₀ ℕ ↦ ‖seriesTerm t f a‖
theorem isAbsSummableAt_def (f : SeriesRing) :
    IsAbsSummableAt t f = Summable fun a : CubicExponent →₀ ℕ ↦ ‖seriesTerm t f a‖ := rfl
/-- Complex evaluation `f(t) = ∑' a, seriesTerm t f a` of `f : SeriesRing`. -/
noncomputable def seriesEval (f : SeriesRing) : ℂ := ∑' a : CubicExponent →₀ ℕ, seriesTerm t f a
theorem seriesEval_def (f : SeriesRing) : seriesEval t f = ∑' a, seriesTerm t f a := rfl
@[simp] theorem isAbsSummableAt_zero : IsAbsSummableAt t 0 := by simp [IsAbsSummableAt, seriesTerm]
@[simp] theorem seriesEval_zero : seriesEval t 0 = 0 := by simp [seriesEval, seriesTerm]
/-- Every constant series `MvPowerSeries.C c` is absolutely summable at `t`. -/
theorem isAbsSummableAt_C (c : CyclotomicField 6 ℚ) : IsAbsSummableAt t (MvPowerSeries.C c) :=
  summable_of_ne_finset_zero (s := {0}) fun a ha ↦ by
    rw [seriesTerm_def, MvPowerSeries.coeff_C_of_ne_zero (Finset.notMem_singleton.mp ha)]; simp
@[simp] theorem seriesEval_C (c : CyclotomicField 6 ℚ) :
    seriesEval t (MvPowerSeries.C c) = cyclotomic6ToComplex c := by
  rw [seriesEval_def, tsum_eq_single 0 fun a ha ↦ by
    rw [seriesTerm_def, MvPowerSeries.coeff_C_of_ne_zero ha]; simp]; simp [seriesTerm_def]
@[simp] theorem isAbsSummableAt_one : IsAbsSummableAt t 1 := isAbsSummableAt_C t 1
@[simp] theorem seriesEval_one : seriesEval t 1 = 1 := by simpa using seriesEval_C t 1
/-- Every coordinate series `MvPowerSeries.X α` is absolutely summable at `t`. -/
theorem isAbsSummableAt_X (α : CubicExponent) : IsAbsSummableAt t (MvPowerSeries.X α) :=
  summable_of_ne_finset_zero (s := {Finsupp.single α 1}) fun a ha ↦ by
    classical rw [Finset.mem_singleton] at ha; simp [seriesTerm_def, MvPowerSeries.coeff_X, ha]
@[simp] theorem seriesEval_X (α : CubicExponent) : seriesEval t (MvPowerSeries.X α) = t α := by
  classical
  rw [seriesEval_def, tsum_eq_single (Finsupp.single α 1) fun a ha ↦ by
    simp [seriesTerm_def, MvPowerSeries.coeff_X, ha]]
  simp [seriesTerm_def, MvPowerSeries.coeff_X, Finsupp.prod_single_index]
/-- Negation commutes with `seriesEval t`. -/
theorem seriesEval_neg (f : SeriesRing) : seriesEval t (-f) = -seriesEval t f := by
  simp_rw [seriesEval_def, seriesTerm_def, map_neg, neg_mul, tsum_neg]
end Generators

section Closure
variable {t : CubicExponent → ℂ} {f g : SeriesRing}

/-- Absolute summability implies unconditional summability of `seriesTerm t f`. -/
theorem IsAbsSummableAt.summable (hf : IsAbsSummableAt t f) : Summable (seriesTerm t f) :=
  Summable.of_norm hf
/-- `IsAbsSummableAt t` is closed under addition. -/
theorem IsAbsSummableAt.add (hf : IsAbsSummableAt t f) (hg : IsAbsSummableAt t g) :
    IsAbsSummableAt t (f + g) :=
  (Summable.add hf hg).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun a ↦ by
    simpa [seriesTerm_def, add_mul] using norm_add_le (seriesTerm t f a) (seriesTerm t g a)
/-- Additivity of `seriesEval t` on absolutely summable series. -/
theorem seriesEval_add (hf : IsAbsSummableAt t f) (hg : IsAbsSummableAt t g) :
    seriesEval t (f + g) = seriesEval t f + seriesEval t g := by
  simp_rw [seriesEval_def, seriesTerm_def, map_add, add_mul]; exact hf.summable.tsum_add hg.summable
/-- `IsAbsSummableAt t` is closed under negation. -/
theorem IsAbsSummableAt.neg (hf : IsAbsSummableAt t f) : IsAbsSummableAt t (-f) := by
  simpa [isAbsSummableAt_def, seriesTerm_def] using hf
/-- `IsAbsSummableAt t` is closed under subtraction. -/
theorem IsAbsSummableAt.sub (hf : IsAbsSummableAt t f) (hg : IsAbsSummableAt t g) :
    IsAbsSummableAt t (f - g) := by simpa [sub_eq_add_neg] using hf.add hg.neg
/-- Subtraction compatibility of `seriesEval t` on absolutely summable series. -/
theorem seriesEval_sub (hf : IsAbsSummableAt t f) (hg : IsAbsSummableAt t g) :
    seriesEval t (f - g) = seriesEval t f - seriesEval t g := by
  rw [sub_eq_add_neg, seriesEval_add hf hg.neg, seriesEval_neg, sub_eq_add_neg]
private lemma seriesTerm_mul (t : CubicExponent → ℂ) (f g : SeriesRing) (c : CubicExponent →₀ ℕ) :
    seriesTerm t (f * g) c =
      ∑ kl ∈ Finset.antidiagonal c, seriesTerm t f kl.1 * seriesTerm t g kl.2 := by
  rw [seriesTerm_def, MvPowerSeries.coeff_mul, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl hkl ↦ ?_
  rw [← Finset.mem_antidiagonal.mp hkl,
    Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _), map_mul]
  simp only [seriesTerm_def]; ring
/-- Cauchy product closure: `IsAbsSummableAt t` is closed under multiplication. -/
theorem IsAbsSummableAt.mul (hf : IsAbsSummableAt t f) (hg : IsAbsSummableAt t g) :
    IsAbsSummableAt t (f * g) :=
  (summable_sum_mul_antidiagonal_of_summable_mul
    (Summable.mul_of_nonneg hf hg (fun _ ↦ norm_nonneg _) fun _ ↦ norm_nonneg _)).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun c ↦ by
      rw [seriesTerm_mul]
      simpa only [norm_mul] using norm_sum_le (Finset.antidiagonal c)
        (fun kl ↦ seriesTerm t f kl.1 * seriesTerm t g kl.2)
/-- Multiplicativity of `seriesEval t` on absolutely summable series (Cauchy product). -/
theorem seriesEval_mul (hf : IsAbsSummableAt t f) (hg : IsAbsSummableAt t g) :
    seriesEval t (f * g) = seriesEval t f * seriesEval t g := by
  rw [seriesEval_def, seriesEval_def, seriesEval_def,
    hf.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal hg.summable
      (summable_mul_of_summable_norm hf hg)]; simp_rw [seriesTerm_mul]
/-- `IsAbsSummableAt t` is closed under natural powers. -/
theorem IsAbsSummableAt.pow (hf : IsAbsSummableAt t f) (n : ℕ) : IsAbsSummableAt t (f ^ n) := by
  induction n with | zero => simp | succ n ih => rw [pow_succ]; exact ih.mul hf
/-- Power compatibility of `seriesEval t` on absolutely summable series. -/
theorem seriesEval_pow (hf : IsAbsSummableAt t f) (n : ℕ) :
    seriesEval t (f ^ n) = seriesEval t f ^ n := by
  induction n with | zero => simp | succ n ih => simp [pow_succ, seriesEval_mul (hf.pow n) hf, ih]
end Closure

/-- `IsAbsSummableAt t` is closed under finite sums. -/
theorem IsAbsSummableAt.sum {ι : Type*} (s : Finset ι) {t : CubicExponent → ℂ} {f : ι → SeriesRing}
    (hf : ∀ i ∈ s, IsAbsSummableAt t (f i)) : IsAbsSummableAt t (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))
/-- Finite-sum linearity of `seriesEval t` on absolutely summable families. -/
theorem seriesEval_sum {ι : Type*} (s : Finset ι) {t : CubicExponent → ℂ} {f : ι → SeriesRing}
    (hf : ∀ i ∈ s, IsAbsSummableAt t (f i)) :
    seriesEval t (∑ i ∈ s, f i) = ∑ i ∈ s, seriesEval t (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, IsAbsSummableAt t (f j) := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      seriesEval_add (hf i (Finset.mem_insert_self i s)) (IsAbsSummableAt.sum s hs), ih hs]

/-- On `Metric.ball 0 (1 / 20)`, `pSeries k i j` is absolutely summable. -/
theorem isAbsSummableAt_pSeries (k : FermatLineIndex) (i j : Fin 4) {t : CubicExponent → ℂ}
    (ht : t ∈ Metric.ball 0 (1 / 20)) : IsAbsSummableAt t (pSeries k i j) := by
  simp_rw [isAbsSummableAt_def, seriesTerm_def, coeff_pSeries, mul_comm (cyclotomic6ToComplex _)]
  exact summable_norm_pEval k i j <|
    (pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1 / 20)).mp (by simpa using ht)
@[simp] theorem seriesEval_pSeries (k : FermatLineIndex) (i j : Fin 4) (t : CubicExponent → ℂ) :
    seriesEval t (pSeries k i j) = pEval k i j t := by
  simp_rw [seriesEval_def, pEval_def, seriesTerm_def, coeff_pSeries, pTerm_def, mul_comm]
/-- On `Metric.ball 0 (1 / 20)`, `cSeries k i₁ i₂ j₁ j₂` is absolutely summable. -/
theorem isAbsSummableAt_cSeries (k : FermatLineIndex) (i₁ i₂ j₁ j₂ : Fin 4)
    {t : CubicExponent → ℂ} (ht : t ∈ Metric.ball 0 (1 / 20)) :
    IsAbsSummableAt t (cSeries k i₁ i₂ j₁ j₂) :=
  ((isAbsSummableAt_pSeries k i₁ j₁ ht).mul (isAbsSummableAt_pSeries k i₂ j₂ ht)).sub
    ((isAbsSummableAt_pSeries k i₁ j₂ ht).mul (isAbsSummableAt_pSeries k i₂ j₁ ht))
/-- On `Metric.ball 0 (1 / 20)`, `seriesEval t (cSeries k i₁ i₂ j₁ j₂)` equals `cEval`. -/
theorem seriesEval_cSeries (k : FermatLineIndex) (i₁ i₂ j₁ j₂ : Fin 4)
    {t : CubicExponent → ℂ} (ht : t ∈ Metric.ball 0 (1 / 20)) :
    seriesEval t (cSeries k i₁ i₂ j₁ j₂) = cEval k i₁ i₂ j₁ j₂ t := by
  have hp := fun a b ↦ isAbsSummableAt_pSeries k a b ht
  rw [cSeries_def, cEval_def,
    seriesEval_sub ((hp i₁ j₁).mul (hp i₂ j₂)) ((hp i₁ j₂).mul (hp i₂ j₁)),
    seriesEval_mul (hp i₁ j₁) (hp i₂ j₂), seriesEval_mul (hp i₁ j₂) (hp i₂ j₁)]; simp

section PolyEval
variable {σ τ ι : Type*}

section PolyGen
variable (t : CubicExponent → ℂ)

/-- Coefficientwise absolute summability of `P : MvPolynomial σ SeriesRing` at `t`. -/
def PolyAbsSummableAt (P : MvPolynomial σ SeriesRing) : Prop :=
  ∀ m : σ →₀ ℕ, IsAbsSummableAt t (P.coeff m)
theorem polyAbsSummableAt_def (P : MvPolynomial σ SeriesRing) :
    PolyAbsSummableAt t P = ∀ m : σ →₀ ℕ, IsAbsSummableAt t (P.coeff m) := rfl
/-- Coefficientwise evaluation of `P : MvPolynomial σ SeriesRing` at `t : CubicExponent → ℂ`. -/
noncomputable def polySeriesEval (P : MvPolynomial σ SeriesRing) : MvPolynomial σ ℂ :=
  ∑ m ∈ P.support, MvPolynomial.monomial m (seriesEval t (P.coeff m))
theorem polySeriesEval_def (P : MvPolynomial σ SeriesRing) :
    polySeriesEval t P = ∑ m ∈ P.support, MvPolynomial.monomial m (seriesEval t (P.coeff m)) := rfl
@[simp] theorem coeff_polySeriesEval (P : MvPolynomial σ SeriesRing) (m : σ →₀ ℕ) :
    (polySeriesEval t P).coeff m = seriesEval t (P.coeff m) := by
  classical
  rw [polySeriesEval_def, MvPolynomial.coeff_sum, Finset.sum_eq_single m (fun d _ h ↦ by simp [h])
    (fun hm ↦ by simp [MvPolynomial.notMem_support_iff.mp hm])]; simp
@[simp] theorem polyAbsSummableAt_zero : PolyAbsSummableAt t (0 : MvPolynomial σ SeriesRing) :=
  fun _ ↦ by simp
@[simp] theorem polySeriesEval_zero : polySeriesEval t (0 : MvPolynomial σ SeriesRing) = 0 := by
  ext; simp
@[simp] theorem polySeriesEval_monomial (m : σ →₀ ℕ) (f : SeriesRing) :
    polySeriesEval t (MvPolynomial.monomial m f) = MvPolynomial.monomial m (seriesEval t f) := by
  classical ext d; simp [MvPolynomial.coeff_monomial]; split_ifs <;> simp
@[simp] theorem polySeriesEval_C (f : SeriesRing) :
    polySeriesEval t (MvPolynomial.C f : MvPolynomial σ SeriesRing) =
      MvPolynomial.C (seriesEval t f) := polySeriesEval_monomial t 0 f
@[simp] theorem polySeriesEval_one : polySeriesEval t (1 : MvPolynomial σ SeriesRing) = 1 := by
  simpa using polySeriesEval_C (σ := σ) t 1
@[simp] theorem polySeriesEval_X (s : σ) :
    polySeriesEval t (MvPolynomial.X s) = MvPolynomial.X s := by simp [MvPolynomial.X]
end PolyGen

/-- `PolyAbsSummableAt t` for a monomial. -/
theorem polyAbsSummableAt_monomial {t : CubicExponent → ℂ} (m : σ →₀ ℕ) {f : SeriesRing}
    (hf : IsAbsSummableAt t f) : PolyAbsSummableAt t (MvPolynomial.monomial m f) := fun d ↦ by
  classical rw [MvPolynomial.coeff_monomial]; split_ifs <;> [exact hf; exact isAbsSummableAt_zero t]
/-- `PolyAbsSummableAt t` for a constant polynomial `MvPolynomial.C f`. -/
theorem polyAbsSummableAt_C {t : CubicExponent → ℂ} {f : SeriesRing} (hf : IsAbsSummableAt t f) :
    PolyAbsSummableAt t (MvPolynomial.C f : MvPolynomial σ SeriesRing) :=
  polyAbsSummableAt_monomial 0 hf
@[simp] theorem polyAbsSummableAt_one (t : CubicExponent → ℂ) :
    PolyAbsSummableAt t (1 : MvPolynomial σ SeriesRing) :=
  polyAbsSummableAt_C (isAbsSummableAt_one t)
/-- `PolyAbsSummableAt t` for a coordinate polynomial `MvPolynomial.X s`. -/
theorem polyAbsSummableAt_X (t : CubicExponent → ℂ) (s : σ) :
    PolyAbsSummableAt t (MvPolynomial.X s) :=
  polyAbsSummableAt_monomial (Finsupp.single s 1) (isAbsSummableAt_one t)

section PolyClosure
variable {t : CubicExponent → ℂ} {P Q : MvPolynomial σ SeriesRing}

/-- `PolyAbsSummableAt t` is closed under addition. -/
theorem polyAbsSummableAt_add (hP : PolyAbsSummableAt t P) (hQ : PolyAbsSummableAt t Q) :
    PolyAbsSummableAt t (P + Q) := fun m ↦ by simpa using (hP m).add (hQ m)
/-- Additivity of `polySeriesEval t` on `PolyAbsSummableAt t` polynomials. -/
theorem polySeriesEval_add (hP : PolyAbsSummableAt t P) (hQ : PolyAbsSummableAt t Q) :
    polySeriesEval t (P + Q) = polySeriesEval t P + polySeriesEval t Q := by
  ext m; simp [seriesEval_add (hP m) (hQ m)]
/-- `PolyAbsSummableAt t` is closed under subtraction. -/
theorem polyAbsSummableAt_sub (hP : PolyAbsSummableAt t P) (hQ : PolyAbsSummableAt t Q) :
    PolyAbsSummableAt t (P - Q) := fun m ↦ by simpa using (hP m).sub (hQ m)
/-- Subtraction compatibility of `polySeriesEval t` on `PolyAbsSummableAt t` polynomials. -/
theorem polySeriesEval_sub (hP : PolyAbsSummableAt t P) (hQ : PolyAbsSummableAt t Q) :
    polySeriesEval t (P - Q) = polySeriesEval t P - polySeriesEval t Q := by
  ext m; simp [seriesEval_sub (hP m) (hQ m)]
/-- `PolyAbsSummableAt t` is closed under multiplication. -/
theorem polyAbsSummableAt_mul (hP : PolyAbsSummableAt t P) (hQ : PolyAbsSummableAt t Q) :
    PolyAbsSummableAt t (P * Q) := fun m ↦ by
  classical
  rw [MvPolynomial.coeff_mul]
  exact IsAbsSummableAt.sum (Finset.antidiagonal m) (f := fun kl ↦ P.coeff kl.1 * Q.coeff kl.2)
    fun kl _ ↦ (hP kl.1).mul (hQ kl.2)
/-- Multiplicativity of `polySeriesEval t` on `PolyAbsSummableAt t` polynomials. -/
theorem polySeriesEval_mul (hP : PolyAbsSummableAt t P) (hQ : PolyAbsSummableAt t Q) :
    polySeriesEval t (P * Q) = polySeriesEval t P * polySeriesEval t Q := by
  classical
  ext m
  rw [coeff_polySeriesEval, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul,
    seriesEval_sum (Finset.antidiagonal m) (f := fun kl ↦ P.coeff kl.1 * Q.coeff kl.2)
      (fun kl _ ↦ (hP kl.1).mul (hQ kl.2))]
  exact Finset.sum_congr rfl fun kl _ ↦ by
    rw [seriesEval_mul (hP kl.1) (hQ kl.2), coeff_polySeriesEval, coeff_polySeriesEval]
/-- `PolyAbsSummableAt t` is closed under natural powers. -/
theorem polyAbsSummableAt_pow (hP : PolyAbsSummableAt t P) (n : ℕ) :
    PolyAbsSummableAt t (P ^ n) := by
  induction n with
  | zero => exact polyAbsSummableAt_one t
  | succ n ih => rw [pow_succ]; exact polyAbsSummableAt_mul ih hP
/-- Power compatibility of `polySeriesEval t` on `PolyAbsSummableAt t` polynomials. -/
theorem polySeriesEval_pow (hP : PolyAbsSummableAt t P) (n : ℕ) :
    polySeriesEval t (P ^ n) = polySeriesEval t P ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, polySeriesEval_mul (polyAbsSummableAt_pow hP n) hP, ih]
end PolyClosure

/-- `PolyAbsSummableAt t` is closed under finite sums. -/
theorem polyAbsSummableAt_sum (s : Finset ι) {t : CubicExponent → ℂ}
    {f : ι → MvPolynomial σ SeriesRing} (hf : ∀ i ∈ s, PolyAbsSummableAt t (f i)) :
    PolyAbsSummableAt t (∑ i ∈ s, f i) := fun m ↦ by
  rw [MvPolynomial.coeff_sum]
  exact IsAbsSummableAt.sum s (f := fun i ↦ (f i).coeff m) fun i hi ↦ hf i hi m
/-- Finite-sum linearity of `polySeriesEval t` on `PolyAbsSummableAt t` families. -/
theorem polySeriesEval_sum (s : Finset ι) {t : CubicExponent → ℂ}
    {f : ι → MvPolynomial σ SeriesRing} (hf : ∀ i ∈ s, PolyAbsSummableAt t (f i)) :
    polySeriesEval t (∑ i ∈ s, f i) = ∑ i ∈ s, polySeriesEval t (f i) := by
  ext m; rw [coeff_polySeriesEval, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum,
    seriesEval_sum s (f := fun i ↦ (f i).coeff m) fun i hi ↦ hf i hi m]; simp

private lemma polyAbsSummableAt_prod (s : Finset ι) {t : CubicExponent → ℂ}
    {f : ι → MvPolynomial σ SeriesRing} (hf : ∀ i ∈ s, PolyAbsSummableAt t (f i)) :
    PolyAbsSummableAt t (∏ i ∈ s, f i) ∧
      polySeriesEval t (∏ i ∈ s, f i) = ∏ i ∈ s, polySeriesEval t (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    obtain ⟨hprod, heval⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hfi := hf i (Finset.mem_insert_self i s)
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact ⟨polyAbsSummableAt_mul hfi hprod, by rw [polySeriesEval_mul hfi hprod, heval]⟩

/-- `cubicSeriesPoly` is coefficientwise absolutely summable at every `t`. -/
theorem polyAbsSummableAt_cubicSeriesPoly (t : CubicExponent → ℂ) :
    PolyAbsSummableAt t cubicSeriesPoly := by
  rw [cubicSeriesPoly_def, cubicFamilyPoly_def, MvPolynomial.fermatPoly_def]
  simp_rw [MvPolynomial.C_mul_monomial, mul_one]
  exact polyAbsSummableAt_sub
    (polyAbsSummableAt_sum _ fun i _ ↦ polyAbsSummableAt_pow (polyAbsSummableAt_X t i) 3)
    (polyAbsSummableAt_sum _ fun α _ ↦ polyAbsSummableAt_monomial _ (isAbsSummableAt_X t α))
/-- Evaluating `cubicSeriesPoly` at `t` recovers `cubicFamilyPoly t`. -/
theorem polySeriesEval_cubicSeriesPoly (t : CubicExponent → ℂ) :
    polySeriesEval t cubicSeriesPoly = cubicFamilyPoly t := by
  have hf : ∀ i ∈ (Finset.univ : Finset (Fin 4)), PolyAbsSummableAt t (MvPolynomial.X i ^ 3) :=
    fun i _ ↦ polyAbsSummableAt_pow (polyAbsSummableAt_X t i) 3
  have hg : ∀ α ∈ (Finset.univ : Finset CubicExponent), PolyAbsSummableAt t
      (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α.1) (MvPowerSeries.X α)) :=
    fun α _ ↦ polyAbsSummableAt_monomial _ (isAbsSummableAt_X t α)
  rw [cubicSeriesPoly_def, cubicFamilyPoly_def, cubicFamilyPoly_def, MvPolynomial.fermatPoly_def,
    MvPolynomial.fermatPoly_def]; simp_rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [polySeriesEval_sub (polyAbsSummableAt_sum _ hf) (polyAbsSummableAt_sum _ hg),
    polySeriesEval_sum _ hf, polySeriesEval_sum _ hg]
  exact congrArg₂ _ (Finset.sum_congr rfl fun i _ ↦ by
    rw [polySeriesEval_pow (polyAbsSummableAt_X t i) 3, polySeriesEval_X])
    (Finset.sum_congr rfl fun α _ ↦ by rw [polySeriesEval_monomial, seriesEval_X])

/-- Partial differentiation `MvPolynomial.pderiv s` commutes with `polySeriesEval t`. -/
theorem polySeriesEval_pderiv (t : CubicExponent → ℂ) (s : σ)
    (P : MvPolynomial σ SeriesRing) (hP : PolyAbsSummableAt t P) :
    polySeriesEval t (MvPolynomial.pderiv s P) = MvPolynomial.pderiv s (polySeriesEval t P) := by
  classical
  have hnat (n : ℕ) : IsAbsSummableAt t (n : SeriesRing) ∧ seriesEval t (n : SeriesRing) = n := by
    rw [← map_natCast MvPowerSeries.C n]
    exact ⟨isAbsSummableAt_C t n, by rw [seriesEval_C, map_natCast]⟩
  conv_lhs => rw [P.as_sum, map_sum]
  conv_rhs => rw [polySeriesEval_def, map_sum]
  simp_rw [MvPolynomial.pderiv_monomial]
  rw [polySeriesEval_sum P.support
    (f := fun m ↦ MvPolynomial.monomial (m - Finsupp.single s 1) (P.coeff m * (m s : SeriesRing)))
    (fun m _ ↦ polyAbsSummableAt_monomial _ ((hP m).mul (hnat (m s)).1))]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [polySeriesEval_monomial, seriesEval_mul (hP m) (hnat (m s)).1, (hnat (m s)).2]

/-- `PolyAbsSummableAt t` is preserved under polynomial substitution `MvPolynomial.aeval g`. -/
theorem polyAbsSummableAt_aeval {t : CubicExponent → ℂ} {g : σ → MvPolynomial τ SeriesRing}
    (hg : ∀ s, PolyAbsSummableAt t (g s)) {P : MvPolynomial σ SeriesRing}
    (hP : PolyAbsSummableAt t P) : PolyAbsSummableAt t (MvPolynomial.aeval g P) := by
  rw [P.as_sum, map_sum]
  refine polyAbsSummableAt_sum P.support
    (f := fun m ↦ (MvPolynomial.aeval g) (MvPolynomial.monomial m (P.coeff m))) fun m _ ↦ ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  exact polyAbsSummableAt_mul (polyAbsSummableAt_C (hP m))
    (polyAbsSummableAt_prod m.support fun s _ ↦ polyAbsSummableAt_pow (hg s) (m s)).1
/-- Polynomial substitution `MvPolynomial.aeval` commutes with `polySeriesEval t`. -/
theorem polySeriesEval_aeval (t : CubicExponent → ℂ) (g : σ → MvPolynomial τ SeriesRing)
    (hg : ∀ s, PolyAbsSummableAt t (g s)) (P : MvPolynomial σ SeriesRing)
    (hP : PolyAbsSummableAt t P) :
    polySeriesEval t (MvPolynomial.aeval g P) =
      MvPolynomial.aeval (fun s ↦ polySeriesEval t (g s)) (polySeriesEval t P) := by
  conv_lhs => rw [P.as_sum, map_sum]
  conv_rhs => rw [polySeriesEval_def, map_sum]
  simp_rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  rw [polySeriesEval_sum P.support
    (f := fun m ↦ MvPolynomial.C (P.coeff m) * m.prod fun s k ↦ g s ^ k)
    (fun m _ ↦ polyAbsSummableAt_mul (polyAbsSummableAt_C (hP m))
      (polyAbsSummableAt_prod m.support fun s _ ↦ polyAbsSummableAt_pow (hg s) (m s)).1)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  obtain ⟨hprod, heval⟩ :=
    polyAbsSummableAt_prod m.support fun s _ ↦ polyAbsSummableAt_pow (hg s) (m s)
  rw [Finsupp.prod, Finsupp.prod, polySeriesEval_mul (polyAbsSummableAt_C (hP m)) hprod,
    polySeriesEval_C, heval]
  exact congrArg _ (Finset.prod_congr rfl fun s _ ↦ polySeriesEval_pow (hg s) (m s))

/-- `polySeriesEval t` preserves homogeneity degree. -/
theorem polySeriesEval_isHomogeneous (t : CubicExponent → ℂ) (P : MvPolynomial σ SeriesRing)
    {n : ℕ} (hP : P.IsHomogeneous n) : (polySeriesEval t P).IsHomogeneous n :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun _ hm ↦
    MvPolynomial.isHomogeneous_monomial _ <|
      Classical.not_not.mp fun hd ↦ MvPolynomial.mem_support_iff.mp hm (hP.coeff_eq_zero hd)

private lemma exists_single_add_single_of_degree_eq_two {e : Fin 4 →₀ ℕ} (he : e.degree = 2) :
    ∃ i j : Fin 4, e = Finsupp.single i 1 + Finsupp.single j 1 := by
  have hsum : e 0 + e 1 + e 2 + e 3 = 2 := by
    have h : ∑ s : Fin 4, e s = 2 := by
      rw [← Finset.sum_subset (Finset.subset_univ e.support)
        (fun s _ hs ↦ Finsupp.notMem_support_iff.mp hs), ← Finsupp.degree_apply, he]
    simpa [Fin.sum_univ_four] using h
  have hdec : ∀ a b c d : Fin 3, a.1 + b.1 + c.1 + d.1 = 2 → ∃ i j : Fin 4, ∀ s : Fin 4,
      (![a.1, b.1, c.1, d.1] s) = (if i = s then 1 else 0) + (if j = s then 1 else 0) := by decide
  obtain ⟨i, j, hij⟩ := hdec ⟨e 0, by omega⟩ ⟨e 1, by omega⟩ ⟨e 2, by omega⟩ ⟨e 3, by omega⟩ hsum
  exact ⟨i, j, Finsupp.ext fun s ↦ by
    have hs := hij s; fin_cases s <;> simpa [Finsupp.single_apply] using hs⟩

/-- Evaluating `periodFunctional k P` on `Metric.ball 0 (1 / 20)` for homogeneous degree-`2` `P`
agrees with any linear functional `Λ` taking `X i * X j` to `pEval k i j t`. -/
theorem seriesEval_periodFunctional_of_isHomogeneous_two (k : FermatLineIndex)
    {t : CubicExponent → ℂ} (ht : t ∈ Metric.ball 0 (1 / 20))
    (Λ : MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 2 →ₗ[ℂ] ℂ)
    (hΛ : ∀ i j : Fin 4,
      Λ ⟨MvPolynomial.X i * MvPolynomial.X j,
        (MvPolynomial.isHomogeneous_X ℂ i).mul (MvPolynomial.isHomogeneous_X ℂ j)⟩ =
        pEval k i j t)
    {P : MvPolynomial (Fin 4) SeriesRing} (hP2 : P.IsHomogeneous 2)
    (hPs : PolyAbsSummableAt t P) :
    seriesEval t (periodFunctional k P) =
      Λ ⟨polySeriesEval t P, polySeriesEval_isHomogeneous t P hP2⟩ := by
  have hdeg (e : Fin 4 →₀ ℕ) (he : e ∈ P.support) : e.degree = 2 :=
    Classical.not_not.mp fun hd ↦ MvPolynomial.mem_support_iff.mp he (hP2.coeff_eq_zero hd)
  have hbeta (i j : Fin 4) :
      ⇑(Finsupp.single i (1 : ℕ) + Finsupp.single j (1 : ℕ)) = betaMat i j :=
    funext fun s ↦ by simp [betaMat_def, Pi.single_apply, Finsupp.single_apply, eq_comm]
  have hpsi (e : Fin 4 →₀ ℕ) (he : e ∈ P.support) : IsAbsSummableAt t (psiSeries k e) := by
    obtain ⟨i, j, rfl⟩ := exists_single_add_single_of_degree_eq_two (hdeg e he)
    rw [hbeta, psiSeries_betaMat]; exact isAbsSummableAt_pSeries k i j ht
  change seriesEval t (∑ e ∈ P.support, P.coeff e * psiSeries k e) = _
  rw [seriesEval_sum P.support (f := fun e ↦ P.coeff e * psiSeries k e)
    (fun e he ↦ (hPs e).mul (hpsi e he)), ← Finset.sum_attach]
  have hsub : (⟨polySeriesEval t P, polySeriesEval_isHomogeneous t P hP2⟩ :
      MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 2) =
      ∑ x ∈ P.support.attach, ⟨MvPolynomial.monomial x.1 (seriesEval t (P.coeff x.1)),
        MvPolynomial.isHomogeneous_monomial _ (hdeg x.1 x.2)⟩ :=
    Subtype.ext <| ((Submodule.coe_sum _ _ _).trans
      (Finset.sum_attach P.support fun m ↦ MvPolynomial.monomial m (seriesEval t (P.coeff m)))).symm
  rw [hsub, map_sum]
  refine Finset.sum_congr rfl fun ⟨e, he⟩ _ ↦ ?_
  obtain ⟨i, j, rfl⟩ := exists_single_add_single_of_degree_eq_two (hdeg e he)
  set e₀ := Finsupp.single i (1 : ℕ) + Finsupp.single j (1 : ℕ)
  have hmon : (⟨MvPolynomial.monomial e₀ (seriesEval t (P.coeff e₀)),
      MvPolynomial.isHomogeneous_monomial _ (hdeg e₀ he)⟩ :
      MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 2) =
      seriesEval t (P.coeff e₀) • ⟨MvPolynomial.X i * MvPolynomial.X j,
        (MvPolynomial.isHomogeneous_X ℂ i).mul (MvPolynomial.isHomogeneous_X ℂ j)⟩ :=
    Subtype.ext <| by
      simp [e₀, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, MvPolynomial.smul_monomial]
  rw [seriesEval_mul (hPs e₀) (hpsi e₀ he), hbeta, psiSeries_betaMat, seriesEval_pSeries,
    hmon, map_smul, smul_eq_mul, hΛ]

end PolyEval

end Papers.arxiv_2210_13947
