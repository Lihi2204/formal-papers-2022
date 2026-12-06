module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pagdame Tiebekabe, Serge Adonsou, "On
   Pillai's problem involving two linear recurrent sequences : Padovan and Fibonacci",
   arXiv:2207.11331, https://arxiv.org/abs/2207.11331v1, DOI:
   https://doi.org/10.26637/mjm1003/003. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.DiophantineApproximation.MatveevLaurent
public import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Basic
public import TauCeti.NumberTheory.Height.Absolute

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.NumberTheory.NumberField.AdjoinPair

/-!
# Transcendental Number-Theoretic Tools for Padovan–Fibonacci Pillai Equations

This module develops the transcendental Diophantine approximation and height-calculus
infrastructure for Pagdame Tiebekabe and Serge Adonsou, *On Pillai's problem involving two linear
recurrent sequences : Padovan and Fibonacci* (`arXiv:2207.11331v1`).

All Mahler-measure height identities, algebraic height inequalities, Baker–Davenport continued
fraction reductions, Legendre convergent identifications, logarithmic Taylor enclosures, and
divide-and-conquer finite-range verifiers are proved under standard Lean axioms. The Matveev
linear-form-in-logarithms bounds (`matveev_lower_bound`, `matveev_lower_bound_strict`,
`matveev_log_lower_bound_in_field`, and `matveev_log_lower_bound_of_mem`) specialize
`PaperLib.Real.matveev_linearForm_log` (derived from the registered `PaperLib` megatheorem
`PaperLib.NumberField.matveev_reducedDegree_linearForm_log`).

## Main declarations

- `Papers.arxiv_2207_11331.absLogHeight_eq_mahler_formula`,
  `Papers.arxiv_2207_11331.absLogHeight_eq_of_aroots_norm_le_one`,
  `Papers.arxiv_2207_11331.absLogHeight_eq_log_div_natDegree`: Mahler's formula for the absolute
  logarithmic height $h(\gamma)$ of a nonzero real algebraic number $\gamma$ and specializations
  when conjugates lie in the closed unit disk.
- `Papers.arxiv_2207_11331.absLogHeight_mul_le`, `Papers.arxiv_2207_11331.absLogHeight_div_le`,
  `Papers.arxiv_2207_11331.absLogHeight_add_le`, `Papers.arxiv_2207_11331.absLogHeight_sub_le`,
  `Papers.arxiv_2207_11331.absLogHeight_neg`, `Papers.arxiv_2207_11331.absLogHeight_zpow`:
  absolute logarithmic height calculus on $\mathbb{R}$.
- `Papers.arxiv_2207_11331.matveevConst`, `Papers.arxiv_2207_11331.matveev_lower_bound`,
  `Papers.arxiv_2207_11331.matveev_log_lower_bound_in_field`,
  `Papers.arxiv_2207_11331.matveev_log_lower_bound_of_mem`: Matveev's explicit lower bound over
  $\mathbb{Q}(\gamma_1, \dots, \gamma_s)$ and over ambient real number fields $E \subseteq
  \mathbb{R}$.
- `Papers.arxiv_2207_11331.bakerDavenport_abs`, `Papers.arxiv_2207_11331.bakerDavenport_lemma`,
  `Papers.arxiv_2207_11331.exists_convergent_of_abs_sub_lt`: generalized Baker–Davenport
  continued-fraction reduction and Legendre's convergent identification.
- `Papers.arxiv_2207_11331.abs_lt_of_abs_exp_sub_one_lt_half`,
  `Papers.arxiv_2207_11331.abs_lt_of_abs_exp_sub_one_lt_tenth`,
  `Papers.arxiv_2207_11331.atanhTaylor`,
  `Papers.arxiv_2207_11331.abs_log_one_add_div_one_sub_sub_atanhTaylor_le`,
  `Papers.arxiv_2207_11331.checkRange`, `Papers.arxiv_2207_11331.checkRange_true`: certified
  logarithm linearization, hyperbolic arctangent Taylor bounds, and binary range verification.

## Source correspondence

- `main.tex`, Section 2.2, lines 188–194:
  `absLogHeight_eq_mahler_formula` and height calculus (`absLogHeight_mul_le`,
  `absLogHeight_div_le`, `absLogHeight_add_le`, `absLogHeight_sub_le`, `absLogHeight_neg`,
  `absLogHeight_zpow`).
- `main.tex`, Section 2.2, Lemma 2.1,
  lines 195–209: `matveevConst`, `matveev_lower_bound`, `matveev_lower_bound_strict`,
  `matveev_log_lower_bound_in_field`, `matveev_log_lower_bound_of_mem`.
- `main.tex`, Section 2.3, Lemma 2.2, lines 212–221: `bakerDavenport_abs`, `bakerDavenport_lemma`,
  `bakerDavenport_abs_of_le_eps`, `exists_convergent_of_abs_sub_lt`.
- `main.tex`, Section 3, lines 248 and 473–595:
  `abs_lt_of_abs_exp_sub_one_lt_half`, `abs_lt_of_abs_exp_sub_one_lt_tenth`, `atanhTaylor`,
  `abs_log_one_add_div_one_sub_sub_atanhTaylor_le`, `checkRange`, `checkRange_true`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_11331

/-! ### Mahler's Formula and Absolute Logarithmic Height Calculus -/

/-- For a nonzero real algebraic number $\gamma$ of degree $d = \deg_{\mathbb{Q}}(\gamma)$ whose
primitive minimal polynomial over $\mathbb{Z}$ has positive leading coefficient $a_0$, the absolute
logarithmic height equals
$h(\gamma) = \frac{1}{d}\bigl(\log a_0 + \sum_{z} \log \max(1, \|z\|)\bigr)$, summed over the
complex roots $z$ of $\mathrm{minpoly}_{\mathbb{Q}}(\gamma)$ counted with multiplicity. -/
theorem absLogHeight_eq_mahler_formula {γ : ℝ} (hγ : IsAlgebraic ℚ γ) (hγ0 : γ ≠ 0) :
    NumberField.absLogHeight₁ γ =
      (Real.log (TauCeti.primitiveMinpoly γ).leadingCoeff +
        (((minpoly ℚ γ).aroots ℂ).map fun z ↦ Real.log (max 1 ‖z‖)).sum) /
        (minpoly ℚ γ).natDegree := by
  have hdeg_pos : 0 < (minpoly ℚ γ).natDegree := minpoly.natDegree_pos hγ.isIntegral
  have hdeg_ne : ((minpoly ℚ γ).natDegree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdeg_pos.ne'
  have hlc_pos : (0 : ℝ) < (TauCeti.primitiveMinpoly γ).leadingCoeff := by
    exact_mod_cast TauCeti.leadingCoeff_primitiveMinpoly_pos γ
  have hc0 : (minpoly ℚ γ).coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hγ.isIntegral hγ0
  have hroot_ne : ∀ z ∈ (minpoly ℚ γ).aroots ℂ, z ≠ 0 := by
    intro z hz h0
    have haeval : Polynomial.aeval z (minpoly ℚ γ) = 0 := (Polynomial.mem_aroots.mp hz).2
    rw [h0, Polynomial.aeval_def, Polynomial.eval₂_at_zero] at haeval
    exact hc0 ((injective_iff_map_eq_zero (algebraMap ℚ ℂ)).mp (algebraMap ℚ ℂ).injective _ haeval)
  have hmap_ne : ∀ r ∈ ((minpoly ℚ γ).aroots ℂ).map (fun z ↦ max (1 : ℝ) ‖z‖), r ≠ 0 := by
    intro r hr
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hr
    exact ((norm_pos_iff.mpr (hroot_ne z hz)).trans_le (le_max_right 1 ‖z‖)).ne'
  have hprod_pos : 0 < (((minpoly ℚ γ).aroots ℂ).map (fun z ↦ max (1 : ℝ) ‖z‖)).prod := by
    have h1 : (1 : ℝ) ≤ (((minpoly ℚ γ).aroots ℂ).map (fun z ↦ max (1 : ℝ) ‖z‖)).prod :=
      Multiset.one_le_prod_map fun _ _ ↦ le_max_left 1 _
    linarith
  have hlog : Real.log (TauCeti.mahlerMeasure γ) =
      Real.log (TauCeti.primitiveMinpoly γ).leadingCoeff +
        (((minpoly ℚ γ).aroots ℂ).map fun z ↦ Real.log (max 1 ‖z‖)).sum := by
    rw [TauCeti.mahlerMeasure_eq_leadingCoeff_mul_prod, Real.log_mul hlc_pos.ne' hprod_pos.ne',
      Real.log_multiset_prod hmap_ne, Multiset.map_map]
    rfl
  have hmahler := TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁ γ
  rw [eq_div_iff hdeg_ne, mul_comm, ← hmahler, hlog]

/-- When all complex conjugates of an algebraic number $\gamma \in \mathbb{R}$ lie in the closed
unit disk $\|z\| \le 1$, its absolute logarithmic height equals
$\frac{\log a_0}{\deg_{\mathbb{Q}}(\gamma)}$, where $a_0$ is the positive leading coefficient of
`TauCeti.primitiveMinpoly γ`. -/
theorem absLogHeight_eq_of_aroots_norm_le_one {γ : ℝ} (hγ : IsAlgebraic ℚ γ)
    (hroots : ∀ z ∈ (minpoly ℚ γ).aroots ℂ, ‖z‖ ≤ 1) :
    NumberField.absLogHeight₁ γ =
      Real.log (TauCeti.primitiveMinpoly γ).leadingCoeff / (minpoly ℚ γ).natDegree := by
  rcases eq_or_ne γ 0 with rfl | hγ0
  · have hprim : TauCeti.primitiveMinpoly (0 : ℝ) = Polynomial.X := by
      simpa using TauCeti.primitiveMinpoly_ratCast (F := ℝ) 0
    simp [hprim]
  · rw [absLogHeight_eq_mahler_formula hγ hγ0]
    have hsum : (((minpoly ℚ γ).aroots ℂ).map fun z ↦ Real.log (max 1 ‖z‖)).sum = 0 := by
      refine Multiset.sum_eq_zero fun r hr ↦ ?_
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hr
      rw [max_eq_left (hroots z hz), Real.log_one]
    rw [hsum, add_zero]

/-- For a real algebraic integer $\gamma \ge 1$ whose remaining complex conjugates lie in the
closed unit disk (such as a Pisot unit), the absolute logarithmic height equals
$\frac{\log \gamma}{\deg_{\mathbb{Q}}(\gamma)}$. -/
theorem absLogHeight_eq_log_div_natDegree {γ : ℝ} (hγ_int : IsIntegral ℤ γ) (hγ1 : 1 ≤ γ)
    (hroots : ∀ z ∈ ((minpoly ℚ γ).aroots ℂ).erase (γ : ℂ), ‖z‖ ≤ 1) :
    NumberField.absLogHeight₁ γ = Real.log γ / (minpoly ℚ γ).natDegree := by
  have hγ_alg : IsAlgebraic ℚ γ := (IsIntegral.tower_top (R := ℤ) hγ_int).isAlgebraic
  have hγ0 : γ ≠ 0 := by linarith
  rw [absLogHeight_eq_mahler_formula hγ_alg hγ0]
  have hprim : TauCeti.primitiveMinpoly γ = minpoly ℤ γ :=
    TauCeti.primitiveMinpoly_eq_minpoly_int hγ_int
  have hlc : (TauCeti.primitiveMinpoly γ).leadingCoeff = 1 := by
    rw [hprim, (minpoly.monic hγ_int).leadingCoeff]
  have hmem : (γ : ℂ) ∈ (minpoly ℚ γ).aroots ℂ := by
    rw [Polynomial.mem_aroots]
    refine ⟨minpoly.ne_zero hγ_alg.isIntegral, ?_⟩
    have h := congrArg (Complex.ofRealHom.toRatAlgHom : ℝ →ₐ[ℚ] ℂ) (minpoly.aeval ℚ γ)
    rwa [← Polynomial.aeval_algHom_apply, map_zero] at h
  have herase_sum :
      ((((minpoly ℚ γ).aroots ℂ).erase (γ : ℂ)).map fun z ↦ Real.log (max 1 ‖z‖)).sum = 0 := by
    refine Multiset.sum_eq_zero fun r hr ↦ ?_
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hr
    rw [max_eq_left (hroots z hz), Real.log_one]
  have hnorm : ‖(γ : ℂ)‖ = γ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  rw [← Multiset.cons_erase hmem, Multiset.map_cons, Multiset.sum_cons, herase_sum, add_zero, hlc,
    Int.cast_one, Real.log_one, zero_add, hnorm, max_eq_right hγ1]

/-- Negation invariance $h(-x) = h(x)$ of the absolute logarithmic height on $\mathbb{R}$. -/
theorem absLogHeight_neg (x : ℝ) :
    NumberField.absLogHeight₁ (-x) = NumberField.absLogHeight₁ x := by
  by_cases hx : IsIntegral ℚ x
  · obtain ⟨K, _, a, _, rfl, -⟩ := TauCeti.exists_numberField_mem hx.isAlgebraic isAlgebraic_zero
    have hneg : NumberField.absLogHeight₁ (-(a : ℝ)) = NumberField.absLogHeight₁ (-a) := by
      simpa using NumberField.absLogHeight₁_map K.val.toRingHom (-a)
    have ha : NumberField.absLogHeight₁ (a : ℝ) = NumberField.absLogHeight₁ a :=
      NumberField.absLogHeight₁_map K.val.toRingHom a
    rw [hneg, ha, NumberField.absLogHeight₁_eq_div, NumberField.absLogHeight₁_eq_div,
      Height.logHeight₁_neg]
  · have hx' : ¬IsIntegral ℚ (-x) := fun h ↦ hx (by simpa using h.neg)
    simp [NumberField.absLogHeight₁, NumberField.absMulHeight₁, hx, hx']

/-- Integer-power scaling $h(x^n) = |n| \, h(x)$ of the absolute logarithmic height on
$\mathbb{R}$. -/
theorem absLogHeight_zpow (x : ℝ) (n : ℤ) :
    NumberField.absLogHeight₁ (x ^ n) = |(n : ℝ)| * NumberField.absLogHeight₁ x := by
  cases n with
  | ofNat m =>
    simp [NumberField.absLogHeight₁_pow]
  | negSucc m =>
    rw [zpow_negSucc, NumberField.absLogHeight₁_inv, NumberField.absLogHeight₁_pow]
    have hneg : (((Int.negSucc m : ℤ) : ℝ)) = -((m + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hneg, abs_neg, abs_of_nonneg (Nat.cast_nonneg (m + 1))]

/-- Subadditivity $h(x y) \le h(x) + h(y)$ of the absolute logarithmic height for real algebraic
numbers $x, y$. -/
theorem absLogHeight_mul_le {x y : ℝ} (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) :
    NumberField.absLogHeight₁ (x * y) ≤
      NumberField.absLogHeight₁ x + NumberField.absLogHeight₁ y := by
  obtain ⟨K, _, a, b, rfl, rfl⟩ := TauCeti.exists_numberField_mem hx hy
  have hmul : NumberField.absLogHeight₁ ((a : ℝ) * (b : ℝ)) =
      NumberField.absLogHeight₁ (a * b) := by
    simpa using NumberField.absLogHeight₁_map K.val.toRingHom (a * b)
  have ha : NumberField.absLogHeight₁ (a : ℝ) = NumberField.absLogHeight₁ a :=
    NumberField.absLogHeight₁_map K.val.toRingHom a
  have hb : NumberField.absLogHeight₁ (b : ℝ) = NumberField.absLogHeight₁ b :=
    NumberField.absLogHeight₁_map K.val.toRingHom b
  rw [hmul, ha, hb, NumberField.absLogHeight₁_eq_div, NumberField.absLogHeight₁_eq_div,
    NumberField.absLogHeight₁_eq_div, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le a b) (Nat.cast_nonneg _)

/-- Quotient height inequality $h(x / y) \le h(x) + h(y)$ for real algebraic numbers $x, y$. -/
theorem absLogHeight_div_le {x y : ℝ} (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) :
    NumberField.absLogHeight₁ (x / y) ≤
      NumberField.absLogHeight₁ x + NumberField.absLogHeight₁ y := by
  rw [div_eq_mul_inv, ← NumberField.absLogHeight₁_inv y]
  exact absLogHeight_mul_le hx hy.inv

/-- Archimedean sum height inequality $h(x + y) \le h(x) + h(y) + \log 2$ for real algebraic
numbers $x, y$. -/
theorem absLogHeight_add_le {x y : ℝ} (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) :
    NumberField.absLogHeight₁ (x + y) ≤
      NumberField.absLogHeight₁ x + NumberField.absLogHeight₁ y + Real.log 2 := by
  obtain ⟨K, _, a, b, rfl, rfl⟩ := TauCeti.exists_numberField_mem hx hy
  have hadd : NumberField.absLogHeight₁ ((a : ℝ) + (b : ℝ)) =
      NumberField.absLogHeight₁ (a + b) := by
    simpa using NumberField.absLogHeight₁_map K.val.toRingHom (a + b)
  have ha : NumberField.absLogHeight₁ (a : ℝ) = NumberField.absLogHeight₁ a :=
    NumberField.absLogHeight₁_map K.val.toRingHom a
  have hb : NumberField.absLogHeight₁ (b : ℝ) = NumberField.absLogHeight₁ b :=
    NumberField.absLogHeight₁_map K.val.toRingHom b
  have hd_pos : (0 : ℝ) < Module.finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  rw [hadd, ha, hb, NumberField.absLogHeight₁_eq_div, NumberField.absLogHeight₁_eq_div,
    NumberField.absLogHeight₁_eq_div]
  have hle := Height.logHeight₁_add_le a b
  rw [NumberField.totalWeight_eq_finrank K] at hle
  calc Height.logHeight₁ (a + b) / (Module.finrank ℚ K : ℝ)
      ≤ ((Module.finrank ℚ K : ℝ) * Real.log 2 + Height.logHeight₁ a + Height.logHeight₁ b) /
          (Module.finrank ℚ K : ℝ) := div_le_div_of_nonneg_right hle hd_pos.le
    _ = Height.logHeight₁ a / (Module.finrank ℚ K : ℝ) +
          Height.logHeight₁ b / (Module.finrank ℚ K : ℝ) + Real.log 2 := by
        have hd_ne : (Module.finrank ℚ K : ℝ) ≠ 0 := hd_pos.ne'
        field_simp
        ring

/-- Archimedean difference height inequality $h(x - y) \le h(x) + h(y) + \log 2$ for real
algebraic numbers $x, y$. -/
theorem absLogHeight_sub_le {x y : ℝ} (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) :
    NumberField.absLogHeight₁ (x - y) ≤
      NumberField.absLogHeight₁ x + NumberField.absLogHeight₁ y + Real.log 2 := by
  rw [sub_eq_add_neg, ← absLogHeight_neg y]
  exact absLogHeight_add_le hx hy.neg

/-! ### Matveev's Lower Bound for Linear Forms in Real Logarithms -/

/-- Explicit Matveev constant
$C(s, D) = 1.4 \cdot 30^{s+3} \cdot s^{4.5} \cdot D^2 (1 + \log D)$. -/
noncomputable def matveevConst (s D : ℕ) : ℝ :=
  1.4 * 30 ^ (s + 3) * (s : ℝ) ^ (4.5 : ℝ) * (D : ℝ) ^ 2 * (1 + Real.log D)

/-- Defining formula for `matveevConst`. -/
theorem matveevConst_def (s D : ℕ) :
    matveevConst s D =
      1.4 * 30 ^ (s + 3) * (s : ℝ) ^ (4.5 : ℝ) * (D : ℝ) ^ 2 * (1 + Real.log D) := by
  rfl

/-- At $s = 0$ terms, `matveevConst 0 D` vanishes. -/
@[simp, grind =]
theorem matveevConst_zero_left (D : ℕ) : matveevConst 0 D = 0 := by
  rw [matveevConst_def, Nat.cast_zero, Real.zero_rpow (by norm_num)]
  ring

/-- At degree $D = 0$, `matveevConst s 0` vanishes. -/
@[simp, grind =]
theorem matveevConst_zero_right (s : ℕ) : matveevConst s 0 = 0 := by
  simp [matveevConst_def]

/-- Positivity of `matveevConst s D` for $s \ge 1$ and $D \ge 1$. -/
theorem matveevConst_pos {s D : ℕ} (hs : 1 ≤ s) (hD : 1 ≤ D) : 0 < matveevConst s D := by
  rw [matveevConst_def]
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hlogD : 0 ≤ Real.log D := Real.log_nonneg (Nat.one_le_cast.mpr hD)
  positivity

/-- Exact bridge relating `matveevConst` to `PaperLib.Real.matveevLowerBoundRHS`. -/
theorem matveevConst_mul_eq_matveevLowerBoundRHS (s D : ℕ) (B : ℝ) (A : Fin s → ℝ) :
    matveevConst s D * (1 + Real.log B) * (∏ j, A j) =
      PaperLib.Real.matveevLowerBoundRHS s D B A := by
  rw [matveevConst_def, PaperLib.Real.matveevLowerBoundRHS_def]

/-- Strict Matveev lower bound over $\mathbb{Q}(\gamma_1, \dots, \gamma_s)$: for positive real
algebraic numbers $\gamma_1, \dots, \gamma_s$ and nonzero integer exponents $b_1, \dots, b_s$ with
$\prod_{j=1}^s \gamma_j^{b_j} \ne 1$,
$\exp\bigl(-C(s, D)(1 + \log B) \prod_{j=1}^s A_j\bigr) < \lvert \prod_{j=1}^s \gamma_j^{b_j} - 1
\rvert$, where $D = [\mathbb{Q}(\gamma_1, \dots, \gamma_s) : \mathbb{Q}]$. -/
theorem matveev_lower_bound_strict
    {s : ℕ} (γ : Fin s → ℝ) (hγ_alg : ∀ j, IsAlgebraic ℚ (γ j)) (hγ_pos : ∀ j, 0 < γ j)
    (b : Fin s → ℤ) (hb : ∀ j, b j ≠ 0) (B : ℝ) (hB : ∀ j, |(b j : ℝ)| ≤ B)
    (A : Fin s → ℝ)
    (hA : ∀ j,
      max ((Module.finrank ℚ (IntermediateField.adjoin ℚ (Set.range γ)) : ℝ) *
          NumberField.absLogHeight₁ (γ j))
        (max |Real.log (γ j)| 0.16) ≤ A j)
    (hne : (∏ j, γ j ^ b j) ≠ 1) :
    Real.exp (-matveevConst s (Module.finrank ℚ (IntermediateField.adjoin ℚ (Set.range γ))) *
        (1 + Real.log B) * ∏ j, A j) <
      |(∏ j, γ j ^ b j) - 1| := by
  have hs : 1 ≤ s := by
    by_contra hs0
    have rfl_s : s = 0 := by omega
    subst rfl_s
    exact hne (by simp)
  let E : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (Set.range γ)
  have : FiniteDimensional ℚ E :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨j, rfl⟩; exact (hγ_alg j).isIntegral)
  let γE : Fin s → E := fun j ↦ ⟨γ j, IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self j)⟩
  have hΛ : PaperLib.Real.mulLinearFormSubOne b (fun j ↦ (γE j : ℝ)) ≠ 0 := by
    rw [PaperLib.Real.mulLinearFormSubOne_def, sub_ne_zero]
    exact hne
  have hlog := PaperLib.Real.matveev_linearForm_log hs E γE b B A hγ_pos hb hΛ hB hA
  have hsub_ne : (∏ j, γ j ^ b j) - 1 ≠ 0 := sub_ne_zero.mpr hne
  rw [← Real.exp_log (abs_pos.mpr hsub_ne), Real.exp_lt_exp]
  have hrhs : -matveevConst s (Module.finrank ℚ E) * (1 + Real.log B) * (∏ j, A j) =
      -PaperLib.Real.matveevLowerBoundRHS s (Module.finrank ℚ E) B A := by
    rw [← matveevConst_mul_eq_matveevLowerBoundRHS]
    ring
  rw [hrhs]
  simpa [PaperLib.Real.mulLinearFormSubOne_def] using hlog

/-- Matveev's lower bound over $\mathbb{Q}(\gamma_1, \dots, \gamma_s)$: for positive real algebraic
numbers $\gamma_1, \dots, \gamma_s$ and nonzero integer exponents $b_1, \dots, b_s$ with
$\prod_{j=1}^s \gamma_j^{b_j} \ne 1$,
$\exp\bigl(-C(s, D)(1 + \log B) \prod_{j=1}^s A_j\bigr) \le
\lvert \prod_{j=1}^s \gamma_j^{b_j} - 1 \rvert$, where
$D = [\mathbb{Q}(\gamma_1, \dots, \gamma_s) : \mathbb{Q}]$. -/
theorem matveev_lower_bound
    {s : ℕ} (γ : Fin s → ℝ) (hγ_alg : ∀ j, IsAlgebraic ℚ (γ j)) (hγ_pos : ∀ j, 0 < γ j)
    (b : Fin s → ℤ) (hb : ∀ j, b j ≠ 0) (B : ℝ) (hB : ∀ j, |(b j : ℝ)| ≤ B)
    (A : Fin s → ℝ)
    (hA : ∀ j,
      max ((Module.finrank ℚ (IntermediateField.adjoin ℚ (Set.range γ)) : ℝ) *
          NumberField.absLogHeight₁ (γ j))
        (max |Real.log (γ j)| 0.16) ≤ A j)
    (hne : (∏ j, γ j ^ b j) ≠ 1) :
    Real.exp (-matveevConst s (Module.finrank ℚ (IntermediateField.adjoin ℚ (Set.range γ))) *
        (1 + Real.log B) * ∏ j, A j) ≤
      |(∏ j, γ j ^ b j) - 1| :=
  (matveev_lower_bound_strict γ hγ_alg hγ_pos b hb B hB A hA hne).le

/-- Logarithmic form of Matveev's lower bound over any explicit finite-dimensional intermediate
field $E \subseteq \mathbb{R}$ over $\mathbb{Q}$ (allowing zero entries in $b$ so long as
$\prod_{j=1}^s \gamma_j^{b_j} \ne 1$). -/
theorem matveev_log_lower_bound_in_field
    {s : ℕ} (E : IntermediateField ℚ ℝ) [FiniteDimensional ℚ E]
    (γ : Fin s → E) (b : Fin s → ℤ) (B : ℝ) (A : Fin s → ℝ)
    (hγ_pos : ∀ j : Fin s, 0 < (γ j : ℝ))
    (hne : (∏ j : Fin s, (γ j : ℝ) ^ b j) ≠ 1)
    (hB : ∀ j : Fin s, |(b j : ℝ)| ≤ B)
    (hA : ∀ j : Fin s,
      max ((Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ (γ j : ℝ))
        (max |Real.log (γ j : ℝ)| 0.16) ≤ A j) :
    -matveevConst s (Module.finrank ℚ E) * (1 + Real.log B) * (∏ j, A j) <
      Real.log |(∏ j, (γ j : ℝ) ^ b j) - 1| := by
  have hΛ : PaperLib.Real.mulLinearFormSubOne b (fun j ↦ (γ j : ℝ)) ≠ 0 := by
    rw [PaperLib.Real.mulLinearFormSubOne_def, sub_ne_zero]
    exact hne
  have hbound := (PaperLib.Real.satisfiesMatveevBound_iff _ _ _ _ _ _).mp
    (PaperLib.Real.satisfiesMatveevBound_of_ne_zero E hγ_pos hΛ hB hA)
  have hrhs : -matveevConst s (Module.finrank ℚ E) * (1 + Real.log B) * (∏ j, A j) =
      -PaperLib.Real.matveevLowerBoundRHS s (Module.finrank ℚ E) B A := by
    rw [← matveevConst_mul_eq_matveevLowerBoundRHS]
    ring
  rw [hrhs]
  simpa [PaperLib.Real.mulLinearFormSubOne_def] using hbound

/-- Logarithmic form of Matveev's lower bound for a real tuple $\gamma : \mathrm{Fin}\ s \to
\mathbb{R}$ whose entries belong to a finite-dimensional intermediate field $E \subseteq
\mathbb{R}$. -/
theorem matveev_log_lower_bound_of_mem
    {s : ℕ} (E : IntermediateField ℚ ℝ) [FiniteDimensional ℚ E]
    (γ : Fin s → ℝ) (hγ_mem : ∀ j : Fin s, γ j ∈ E)
    (b : Fin s → ℤ) (B : ℝ) (A : Fin s → ℝ)
    (hγ_pos : ∀ j : Fin s, 0 < γ j)
    (hne : (∏ j : Fin s, γ j ^ b j) ≠ 1)
    (hB : ∀ j : Fin s, |(b j : ℝ)| ≤ B)
    (hA : ∀ j : Fin s,
      max ((Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ (γ j))
        (max |Real.log (γ j)| 0.16) ≤ A j) :
    -matveevConst s (Module.finrank ℚ E) * (1 + Real.log B) * (∏ j, A j) <
      Real.log |(∏ j, γ j ^ b j) - 1| :=
  matveev_log_lower_bound_in_field E (fun j ↦ ⟨γ j, hγ_mem j⟩) b B A hγ_pos hne hB hA

/-! ### Generalized Baker–Davenport Reduction and Legendre Convergent Identification -/

private lemma distInt_eq_abs_sub_of_lt_half {x : ℝ} {p : ℤ} (h : |x - p| < 1 / 2) :
    Real.distInt x = |x - p| := by
  have hround : |x - round x| ≤ 1 / 2 := Real.distInt_def x ▸ Real.distInt_le_half x
  have hdiff : |((round x - p : ℤ) : ℝ)| < 1 := by
    calc |((round x - p : ℤ) : ℝ)|
        = |(x - p) - (x - round x)| := by push_cast; ring_nf
      _ ≤ |x - p| + |x - round x| := abs_sub _ _
      _ < 1 / 2 + 1 / 2 := add_lt_add_of_lt_of_le h hround
      _ = 1 := by norm_num
  have hp : round x = p := by
    by_contra hne
    have hge : (1 : ℤ) ≤ |round x - p| := Int.one_le_abs (sub_ne_zero.mpr hne)
    have hgeR : (1 : ℝ) ≤ |((round x - p : ℤ) : ℝ)| := by exact_mod_cast hge
    linarith
  rw [Real.distInt_def, hp]

/-- Lower bound on `Real.distInt x` when $x$ lies in $[z + \delta, z + 1 - \delta]$ for an integer
$z \in \mathbb{Z}$. -/
theorem distInt_ge_of_int_bounds {x δ : ℝ} (z : ℤ) (hlo : (z : ℝ) + δ ≤ x)
    (hhi : x ≤ (z : ℝ) + 1 - δ) :
    δ ≤ Real.distInt x := by
  rw [Real.distInt_def]
  rcases le_or_gt (round x) z with hw | hw
  · have hwR : (round x : ℝ) ≤ z := Int.cast_le.mpr hw
    have hsub : δ ≤ x - round x := by linarith
    exact hsub.trans (le_abs_self _)
  · have hw1 : z + 1 ≤ round x := hw
    have hwR : (z : ℝ) + 1 ≤ round x := by exact_mod_cast hw1
    have hsub : δ ≤ round x - x := by linarith
    have habs : round x - x ≤ |x - round x| := by
      rw [abs_sub_comm]
      exact le_abs_self (round x - x)
    exact hsub.trans habs

/-- Two-sided generalized Baker–Davenport reduction lemma: if $p/q$ is a continued-fraction
convergent of an irrational $\tau$ with $q > 6 M > 0$ and
$\varepsilon = \|\mu q\| - M \|\tau q\| > 0$, then every solution $(m, n, k) \in \mathbb{N} \times
\mathbb{Z} \times \mathbb{Z}$ of $|m \tau - n + \mu| < A B^{-k}$ ($A > 0$, $B > 1$, $m \le M$)
satisfies $k < \frac{\log(A q / \varepsilon)}{\log B}$. -/
theorem bakerDavenport_abs
    {τ μ A B : ℝ} {M idx : ℕ}
    (hτ : Irrational τ) (hM : 0 < M) (hq : 6 * M < (τ.convergent idx).den)
    (hA : 0 < A) (hB : 1 < B)
    (hε : 0 < Real.distInt (μ * (τ.convergent idx).den) -
      (M : ℝ) * Real.distInt (τ * (τ.convergent idx).den))
    {m : ℕ} (hm : m ≤ M) (n k : ℤ)
    (hineq : |(m : ℝ) * τ - (n : ℝ) + μ| < A * B ^ (-(k : ℝ))) :
    (k : ℝ) < Real.log (A * (τ.convergent idx).den /
      (Real.distInt (μ * (τ.convergent idx).den) -
        (M : ℝ) * Real.distInt (τ * (τ.convergent idx).den))) / Real.log B := by
  set r : ℚ := τ.convergent idx
  set p : ℤ := r.num
  set q : ℕ := r.den
  have h6q : 6 < q := by omega
  have hq_pos : (0 : ℝ) < q := by positivity
  have hq6_real : (6 : ℝ) < q := by exact_mod_cast h6q
  have hq_mono : (q : ℝ) ≤ (τ.convergent (idx + 1)).den := by
    exact_mod_cast Real.monotone_den_convergent τ (Nat.le_succ idx)
  have hconv_err : |τ - (p : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (q : ℝ)) := by
    have h1 := Real.abs_sub_convergent_le τ idx
    have hr_eq : (r : ℝ) = (p : ℝ) / (q : ℝ) := by exact_mod_cast Rat.num_div_den r |>.symm
    rw [← hr_eq]
    exact h1.trans (one_div_le_one_div_of_le (mul_pos hq_pos hq_pos)
      (mul_le_mul_of_nonneg_left hq_mono hq_pos.le))
  have hτq_le : |τ * (q : ℝ) - (p : ℝ)| ≤ 1 / (q : ℝ) := by
    have hmul : |τ * (q : ℝ) - (p : ℝ)| = |τ - (p : ℝ) / (q : ℝ)| * (q : ℝ) := by
      have hsub_eq : τ * (q : ℝ) - (p : ℝ) = (τ - (p : ℝ) / (q : ℝ)) * (q : ℝ) := by
        rw [sub_mul, div_mul_cancel₀ _ hq_pos.ne']
      rw [hsub_eq, abs_mul, abs_of_pos hq_pos]
    rw [hmul]
    calc |τ - (p : ℝ) / (q : ℝ)| * (q : ℝ)
        ≤ (1 / ((q : ℝ) * (q : ℝ))) * (q : ℝ) :=
          mul_le_mul_of_nonneg_right hconv_err hq_pos.le
      _ = 1 / (q : ℝ) := by field_simp
  have hτq_half : |τ * (q : ℝ) - (p : ℝ)| < 1 / 2 := by
    have hinv : 1 / (q : ℝ) < 1 / 6 := one_div_lt_one_div_of_lt (by norm_num) hq6_real
    linarith
  have hdist_eq : Real.distInt (τ * (q : ℝ)) = |τ * (q : ℝ) - (p : ℝ)| :=
    distInt_eq_abs_sub_of_lt_half hτq_half
  have hdist_pos : 0 < Real.distInt (τ * (q : ℝ)) := by
    refine (Real.distInt_nonneg _).lt_of_ne' fun h0 ↦ ?_
    obtain ⟨z, hz⟩ := Real.distInt_eq_zero_iff.mp h0
    exact (hτ.mul_natCast (by omega : q ≠ 0)).ne_int z hz
  let N : ℤ := n * (q : ℤ) - (m : ℤ) * p
  have hident : μ * (q : ℝ) - (N : ℝ) =
      ((m : ℝ) * τ - (n : ℝ) + μ) * (q : ℝ) - (m : ℝ) * (τ * (q : ℝ) - (p : ℝ)) := by
    push_cast [N]
    ring
  have hterm1 : |((m : ℝ) * τ - (n : ℝ) + μ) * (q : ℝ)| =
      |(m : ℝ) * τ - (n : ℝ) + μ| * (q : ℝ) := by
    rw [abs_mul, abs_of_pos hq_pos]
  have hterm2 : |(m : ℝ) * (τ * (q : ℝ) - (p : ℝ))| =
      (m : ℝ) * Real.distInt (τ * (q : ℝ)) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m), hdist_eq]
  have hμq_lt : Real.distInt (μ * (q : ℝ)) <
      A * (q : ℝ) * B ^ (-(k : ℝ)) + (M : ℝ) * Real.distInt (τ * (q : ℝ)) := by
    calc Real.distInt (μ * (q : ℝ))
        ≤ |μ * (q : ℝ) - (N : ℝ)| := Real.distInt_le_abs_sub_int _ N
      _ = |((m : ℝ) * τ - (n : ℝ) + μ) * (q : ℝ) - (m : ℝ) * (τ * (q : ℝ) - (p : ℝ))| := by
          rw [hident]
      _ ≤ |((m : ℝ) * τ - (n : ℝ) + μ) * (q : ℝ)| + |(m : ℝ) * (τ * (q : ℝ) - (p : ℝ))| :=
          abs_sub _ _
      _ = |(m : ℝ) * τ - (n : ℝ) + μ| * (q : ℝ) + (m : ℝ) * Real.distInt (τ * (q : ℝ)) := by
          rw [hterm1, hterm2]
      _ < (A * B ^ (-(k : ℝ))) * (q : ℝ) + (M : ℝ) * Real.distInt (τ * (q : ℝ)) := by
          refine add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_right hineq hq_pos) ?_
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hdist_pos.le
      _ = A * (q : ℝ) * B ^ (-(k : ℝ)) + (M : ℝ) * Real.distInt (τ * (q : ℝ)) := by ring
  set ε : ℝ := Real.distInt (μ * (q : ℝ)) - (M : ℝ) * Real.distInt (τ * (q : ℝ))
  have hε_lt : ε < A * (q : ℝ) * B ^ (-(k : ℝ)) := by linarith
  have hB_pos : 0 < B := zero_lt_one.trans hB
  have hBk_pos : 0 < B ^ (k : ℝ) := Real.rpow_pos_of_pos hB_pos (k : ℝ)
  have hBk_lt : B ^ (k : ℝ) < A * (q : ℝ) / ε := by
    rw [Real.rpow_neg hB_pos.le, ← div_eq_mul_inv, lt_div_iff₀ hBk_pos] at hε_lt
    rwa [lt_div_iff₀ hε, mul_comm]
  have hlog_lt : Real.log (B ^ (k : ℝ)) < Real.log (A * (q : ℝ) / ε) :=
    (Real.log_lt_log_iff hBk_pos (div_pos (mul_pos hA hq_pos) hε)).mpr hBk_lt
  rw [Real.log_rpow hB_pos] at hlog_lt
  exact (lt_div_iff₀ (Real.log_pos hB)).mpr hlog_lt

/-- Generalized Baker–Davenport reduction with an explicit positive lower bound
$0 < \varepsilon_0 \le \|\mu q\| - M \|\tau q\|$. -/
theorem bakerDavenport_abs_of_le_eps
    {τ μ A B ε₀ : ℝ} {M idx : ℕ}
    (hτ : Irrational τ) (hM : 0 < M) (hq : 6 * M < (τ.convergent idx).den)
    (hA : 0 < A) (hB : 1 < B) (hε₀ : 0 < ε₀)
    (hε_le : ε₀ ≤ Real.distInt (μ * (τ.convergent idx).den) -
      (M : ℝ) * Real.distInt (τ * (τ.convergent idx).den))
    {m : ℕ} (hm : m ≤ M) (n k : ℤ)
    (hineq : |(m : ℝ) * τ - (n : ℝ) + μ| < A * B ^ (-(k : ℝ))) :
    (k : ℝ) < Real.log (A * (τ.convergent idx).den / ε₀) / Real.log B := by
  have hε : 0 < Real.distInt (μ * (τ.convergent idx).den) -
      (M : ℝ) * Real.distInt (τ * (τ.convergent idx).den) := hε₀.trans_le hε_le
  have hk := bakerDavenport_abs hτ hM hq hA hB hε hm n k hineq
  have hq_pos : (0 : ℝ) < (τ.convergent idx).den :=
    Nat.cast_pos.mpr (τ.convergent idx).pos
  refine hk.trans_le ?_
  refine div_le_div_of_nonneg_right ?_ (Real.log_pos hB).le
  refine Real.log_le_log (div_pos (mul_pos hA hq_pos) hε) ?_
  exact div_le_div_of_nonneg_left (mul_pos hA hq_pos).le hε₀ hε_le

/-- Generalized Baker–Davenport nonexistence criterion: if $p/q$ is a convergent of the continued
fraction of an irrational $\tau$ with $q > 6 M > 0$, $A > 0$, $B > 1$, and
$\varepsilon = \|\mu q\| - M \|\tau q\| > 0$, then there do not exist positive integers
$m, n, k \in \mathbb{N}$ satisfying $m \le M$,
$k \ge \frac{\log(A q / \varepsilon)}{\log B}$, and $0 < m \tau - n + \mu < A B^{-k}$. -/
theorem bakerDavenport_lemma
    {τ μ A B : ℝ} {M idx : ℕ}
    (hτ : Irrational τ) (hM : 0 < M) (hq : 6 * M < (τ.convergent idx).den)
    (hA : 0 < A) (hB : 1 < B)
    (hε : 0 < Real.distInt (μ * (τ.convergent idx).den) -
      (M : ℝ) * Real.distInt (τ * (τ.convergent idx).den)) :
    ¬ ∃ m n k : ℕ, 0 < m ∧ 0 < n ∧ 0 < k ∧ m ≤ M ∧
      Real.log (A * (τ.convergent idx).den /
        (Real.distInt (μ * (τ.convergent idx).den) -
          (M : ℝ) * Real.distInt (τ * (τ.convergent idx).den))) / Real.log B ≤ (k : ℝ) ∧
      0 < (m : ℝ) * τ - (n : ℝ) + μ ∧
      (m : ℝ) * τ - (n : ℝ) + μ < A * B ^ (-(k : ℝ)) := by
  rintro ⟨m, n, k, -, -, -, hm, hk_ge, hpos, hlt⟩
  have habs : |(m : ℝ) * τ - ((n : ℤ) : ℝ) + μ| < A * B ^ (-((k : ℤ) : ℝ)) := by
    rw [Int.cast_natCast, Int.cast_natCast, abs_of_pos hpos]
    exact hlt
  have hk_lt := bakerDavenport_abs hτ hM hq hA hB hε hm (n : ℤ) (k : ℤ) habs
  rw [Int.cast_natCast] at hk_lt
  exact hk_lt.not_ge hk_ge

/-- Legendre's convergent identification: if $p \in \mathbb{Z}$ and $q \in \mathbb{N}$ satisfy
$q > 0$, $\gcd(|p|, q) = 1$, and $|\tau - p / q| < \frac{1}{2 q^2}$, then $p / q$ equals a
continued-fraction convergent `τ.convergent idx` with reduced denominator $q$ and numerator $p$. -/
theorem exists_convergent_of_abs_sub_lt
    {τ : ℝ} {p : ℤ} {q : ℕ} (hq : 0 < q) (hcop : Nat.Coprime p.natAbs q)
    (happrox : |τ - (p : ℝ) / (q : ℝ)| < 1 / (2 * (q : ℝ) ^ 2)) :
    ∃ idx : ℕ, τ.convergent idx = (p : ℚ) / (q : ℚ) ∧
      (τ.convergent idx).den = q ∧ (τ.convergent idx).num = p := by
  let r : ℚ := (p : ℚ) / ((q : ℤ) : ℚ)
  have hqZ : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr hq
  have hcopZ : Nat.Coprime p.natAbs (q : ℤ).natAbs := by simpa using hcop
  have hden : r.den = q := by
    simpa [r] using Rat.den_div_eq_of_coprime hqZ hcopZ
  have hnum : r.num = p := Rat.num_div_eq_of_coprime hqZ hcopZ
  have hr_real : (r : ℝ) = (p : ℝ) / (q : ℝ) := by
    simp [r]
  have hleg : |τ - (r : ℝ)| < 1 / (2 * (r.den : ℝ) ^ 2) := by
    rwa [hr_real, hden]
  obtain ⟨idx, hidx⟩ := Real.exists_rat_eq_convergent hleg
  refine ⟨idx, ?_, ?_, ?_⟩
  · simpa [r] using hidx.symm
  · rw [← hidx, hden]
  · rw [← hidx, hnum]

/-! ### Certified Logarithm Linearization, Hyperbolic Arctangent Taylor Bounds, and Range Check -/

private lemma neg_le_one_sub_exp_mul_inv (x : ℝ) :
    -x ≤ (1 - Real.exp x) * (Real.exp x)⁻¹ := by
  have hneg_le : 1 - x ≤ (Real.exp x)⁻¹ := by
    simpa [Real.exp_neg, sub_eq_neg_add] using Real.add_one_le_exp (-x)
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hprod : (1 - x) * Real.exp x ≤ 1 := by
    calc (1 - x) * Real.exp x ≤ (Real.exp x)⁻¹ * Real.exp x :=
          mul_le_mul_of_nonneg_right hneg_le hexp_pos.le
      _ = 1 := inv_mul_cancel₀ hexp_pos.ne'
  exact (le_div_iff₀ hexp_pos).mpr (by linarith)

/-- Strict linearization bound: for $x \ne 0$ and $c < 1$, $|e^x - 1| < c$ implies
$|x| < \frac{1}{1 - c} |e^x - 1|$. -/
theorem abs_lt_of_abs_exp_sub_one_lt {x c : ℝ} (hx : x ≠ 0) (hc : c < 1)
    (h : |Real.exp x - 1| < c) :
    |x| < (1 / (1 - c)) * |Real.exp x - 1| := by
  have hexp_ne : Real.exp x ≠ 1 := fun he ↦ hx (Real.exp_injective (he.trans Real.exp_zero.symm))
  have hc_pos : 0 < c := (abs_pos.mpr (sub_ne_zero.mpr hexp_ne)).trans h
  have h1c : 0 < 1 - c := sub_pos.mpr hc
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · have hexp_lt : Real.exp x < 1 := Real.exp_lt_one_iff.mpr hx_neg
    have habs : |Real.exp x - 1| = 1 - Real.exp x := by
      rw [abs_of_neg (sub_neg.mpr hexp_lt)]; ring
    have hinv_lt : (Real.exp x)⁻¹ < 1 / (1 - c) := by
      rw [one_div]; exact inv_strictAnti₀ h1c (by linarith [h, habs])
    rw [abs_of_neg hx_neg, habs]
    calc -x ≤ (1 - Real.exp x) * (Real.exp x)⁻¹ := neg_le_one_sub_exp_mul_inv x
      _ < (1 - Real.exp x) * (1 / (1 - c)) :=
          mul_lt_mul_of_pos_left hinv_lt (sub_pos.mpr hexp_lt)
      _ = (1 / (1 - c)) * (1 - Real.exp x) := mul_comm _ _
  · exact absurd rfl hx
  · have hexp_gt : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx_pos
    have hx_le : x ≤ Real.exp x - 1 := by linarith [Real.add_one_le_exp x]
    have h1_lt_inv : 1 < 1 / (1 - c) := by rw [lt_div_iff₀ h1c, one_mul]; linarith
    rw [abs_of_pos hx_pos, abs_of_pos (sub_pos.mpr hexp_gt)]
    calc x ≤ 1 * (Real.exp x - 1) := by linarith
      _ < (1 / (1 - c)) * (Real.exp x - 1) :=
          mul_lt_mul_of_pos_right h1_lt_inv (sub_pos.mpr hexp_gt)

/-- General linearization bound: whenever $c < 1$ and $|e^x - 1| \le c$, one has
$|x| \le \frac{1}{1 - c} |e^x - 1|$. -/
theorem abs_le_of_abs_exp_sub_one_le {x c : ℝ} (hc : c < 1) (h : |Real.exp x - 1| ≤ c) :
    |x| ≤ (1 / (1 - c)) * |Real.exp x - 1| := by
  have hc0 : 0 ≤ c := (abs_nonneg _).trans h
  have h1c : 0 < 1 - c := sub_pos.mpr hc
  rcases le_or_gt 0 x with hx | hx
  · have hexp_ge : 1 ≤ Real.exp x := Real.one_le_exp hx
    have hx_le : x ≤ Real.exp x - 1 := by linarith [Real.add_one_le_exp x]
    have h1_le_inv : 1 ≤ 1 / (1 - c) := by rw [le_div_iff₀ h1c, one_mul]; linarith
    rw [abs_of_nonneg hx, abs_of_nonneg (sub_nonneg.mpr hexp_ge)]
    calc x ≤ 1 * (Real.exp x - 1) := by linarith
      _ ≤ (1 / (1 - c)) * (Real.exp x - 1) :=
          mul_le_mul_of_nonneg_right h1_le_inv (sub_nonneg.mpr hexp_ge)
  · have hexp_lt : Real.exp x < 1 := Real.exp_lt_one_iff.mpr hx
    have habs : |Real.exp x - 1| = 1 - Real.exp x := by
      rw [abs_of_neg (sub_neg.mpr hexp_lt)]; ring
    have hinv_le : (Real.exp x)⁻¹ ≤ 1 / (1 - c) := by
      rw [one_div]; exact inv_anti₀ h1c (by linarith [h, habs])
    rw [abs_of_neg hx, habs]
    calc -x ≤ (1 - Real.exp x) * (Real.exp x)⁻¹ := neg_le_one_sub_exp_mul_inv x
      _ ≤ (1 - Real.exp x) * (1 / (1 - c)) :=
          mul_le_mul_of_nonneg_left hinv_le (sub_pos.mpr hexp_lt).le
      _ = (1 / (1 - c)) * (1 - Real.exp x) := mul_comm _ _

/-- Non-strict linearization bound $|x| \le 2 |e^x - 1|$ whenever $|e^x - 1| \le 1 / 2$. -/
theorem abs_le_of_abs_exp_sub_one_le_half {x : ℝ} (h : |Real.exp x - 1| ≤ 1 / 2) :
    |x| ≤ 2 * |Real.exp x - 1| := by
  have h1 := abs_le_of_abs_exp_sub_one_le (c := 1 / 2) (by norm_num) h
  norm_num at h1
  exact h1

/-- Non-strict linearization bound $|x| \le \frac{10}{9} |e^x - 1|$ whenever
$|e^x - 1| \le 1 / 10$. -/
theorem abs_le_of_abs_exp_sub_one_le_tenth {x : ℝ} (h : |Real.exp x - 1| ≤ 1 / 10) :
    |x| ≤ (10 / 9) * |Real.exp x - 1| := by
  have h1 := abs_le_of_abs_exp_sub_one_le (c := 1 / 10) (by norm_num) h
  norm_num at h1
  exact h1

/-- Strict linearization bound $|x| < 2 |e^x - 1|$ for $x \ne 0$ satisfying
$|e^x - 1| < 1 / 2$. -/
theorem abs_lt_of_abs_exp_sub_one_lt_half {x : ℝ} (hx : x ≠ 0) (h : |Real.exp x - 1| < 1 / 2) :
    |x| < 2 * |Real.exp x - 1| := by
  have h1 := abs_lt_of_abs_exp_sub_one_lt hx (c := 1 / 2) (by norm_num) h
  norm_num at h1
  exact h1

/-- Strict linearization bound $|x| < \frac{10}{9} |e^x - 1|$ for $x \ne 0$ satisfying
$|e^x - 1| < 1 / 10$. -/
theorem abs_lt_of_abs_exp_sub_one_lt_tenth {x : ℝ} (hx : x ≠ 0) (h : |Real.exp x - 1| < 1 / 10) :
    |x| < (10 / 9) * |Real.exp x - 1| := by
  have h1 := abs_lt_of_abs_exp_sub_one_lt hx (c := 1 / 10) (by norm_num) h
  norm_num at h1
  exact h1

/-- Upper-bound transfer: if $|e^x - 1| < M$ and $M \le 1 / 2$, then $|x| < 2 M$ (valid for all
$x \in \mathbb{R}$, including $x = 0$). -/
theorem abs_lt_two_mul_of_abs_exp_sub_one_lt {x M : ℝ} (hM : M ≤ 1 / 2)
    (h : |Real.exp x - 1| < M) :
    |x| < 2 * M := by
  have hle := abs_le_of_abs_exp_sub_one_le_half (h.le.trans hM)
  linarith

/-- Upper-bound transfer: if $|e^x - 1| < M$ and $M \le 1 / 10$, then $|x| < \frac{10}{9} M$
(valid for all $x \in \mathbb{R}$, including $x = 0$). -/
theorem abs_lt_ten_ninths_mul_of_abs_exp_sub_one_lt {x M : ℝ} (hM : M ≤ 1 / 10)
    (h : |Real.exp x - 1| < M) :
    |x| < (10 / 9) * M := by
  have hle := abs_le_of_abs_exp_sub_one_le_tenth (h.le.trans hM)
  linarith

/-- Degree-$(2N - 1)$ Taylor polynomial
$2 \sum_{j=0}^{N-1} \frac{u^{2j+1}}{2j+1}$ for $\log\bigl(\frac{1 + u}{1 - u}\bigr) =
2 \, \mathrm{atanh}(u)$. -/
noncomputable def atanhTaylor (u : ℝ) (N : ℕ) : ℝ :=
  2 * ∑ j ∈ Finset.range N, u ^ (2 * j + 1) / (2 * j + 1)

/-- Defining formula for `atanhTaylor`. -/
theorem atanhTaylor_def (u : ℝ) (N : ℕ) :
    atanhTaylor u N = 2 * ∑ j ∈ Finset.range N, u ^ (2 * j + 1) / (2 * j + 1) := by
  rfl

/-- At order $N = 0$, `atanhTaylor u 0` vanishes. -/
@[simp, grind =]
theorem atanhTaylor_zero_right (u : ℝ) : atanhTaylor u 0 = 0 := by
  simp [atanhTaylor_def]

/-- At $u = 0$, `atanhTaylor 0 N` vanishes. -/
@[simp, grind =]
theorem atanhTaylor_zero_left (N : ℕ) : atanhTaylor 0 N = 0 := by
  simp [atanhTaylor_def]

/-- Recurrence step for `atanhTaylor u (N + 1)`. -/
theorem atanhTaylor_succ (u : ℝ) (N : ℕ) :
    atanhTaylor u (N + 1) = atanhTaylor u N + 2 * (u ^ (2 * N + 1) / (2 * N + 1)) := by
  rw [atanhTaylor_def, atanhTaylor_def, Finset.sum_range_succ, mul_add]

/-- Odd symmetry $\mathrm{atanhTaylor}(-u, N) = -\mathrm{atanhTaylor}(u, N)$. -/
@[simp, grind =]
theorem atanhTaylor_neg (u : ℝ) (N : ℕ) : atanhTaylor (-u) N = -atanhTaylor u N := by
  rw [atanhTaylor_def, atanhTaylor_def]
  have hsum : (∑ j ∈ Finset.range N, (-u) ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) =
      -(∑ j ∈ Finset.range N, u ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Odd.neg_pow ⟨j, rfl⟩, neg_div]
  rw [hsum]
  ring

/-- Explicit remainder bound for the hyperbolic-arctangent Taylor series: for $|u| < 1$ and every
$N \in \mathbb{N}$,
$\bigl|\log\bigl(\frac{1 + u}{1 - u}\bigr) - \mathrm{atanhTaylor}(u, N)\bigr| \le
\frac{2 |u|^{2N + 1}}{(2N + 1)(1 - u^2)}$. -/
theorem abs_log_one_add_div_one_sub_sub_atanhTaylor_le {u : ℝ} (hu : |u| < 1) (N : ℕ) :
    |Real.log ((1 + u) / (1 - u)) - atanhTaylor u N| ≤
      2 * |u| ^ (2 * N + 1) / ((2 * N + 1) * (1 - u ^ 2)) := by
  obtain ⟨hu_lo, hu_hi⟩ := abs_lt.mp hu
  have h1u_pos : 0 < 1 + u := by linarith
  have h1mu_pos : 0 < 1 - u := by linarith
  have hu2_lt : u ^ 2 < 1 := by nlinarith
  let f : ℕ → ℝ := fun k ↦ 2 * (u ^ (2 * k + 1) / (2 * (k : ℝ) + 1))
  have hf_sum : HasSum f (Real.log ((1 + u) / (1 - u))) := by
    rw [Real.log_div h1u_pos.ne' h1mu_pos.ne']
    refine (Real.hasSum_log_sub_log_of_abs_lt_one hu).congr_fun fun k ↦ ?_
    ring
  have hpart : (∑ j ∈ Finset.range N, f j) = atanhTaylor u N := by
    rw [atanhTaylor_def, Finset.mul_sum]
  have htail : HasSum (fun k : ℕ ↦ f (k + N))
      (Real.log ((1 + u) / (1 - u)) - atanhTaylor u N) := by
    rw [← hpart]
    refine (hasSum_nat_add_iff N).mpr ?_
    rwa [sub_add_cancel]
  let C : ℝ := 2 * |u| ^ (2 * N + 1) / (2 * (N : ℝ) + 1)
  let g : ℕ → ℝ := fun k ↦ C * (u ^ 2) ^ k
  have hg_sum : HasSum g (2 * |u| ^ (2 * N + 1) / ((2 * N + 1) * (1 - u ^ 2))) := by
    have hgeom := (hasSum_geometric_of_lt_one (sq_nonneg u) hu2_lt).mul_left C
    have hrhs : C * (1 - u ^ 2)⁻¹ = 2 * |u| ^ (2 * N + 1) / ((2 * N + 1) * (1 - u ^ 2)) := by
      dsimp [C]
      rw [← div_eq_mul_inv, div_div]
    rwa [hrhs] at hgeom
  have hterm_abs : ∀ k : ℕ, |f (k + N)| ≤ g k := by
    intro k
    have hden_pos : (0 : ℝ) < 2 * ((k + N : ℕ) : ℝ) + 1 := by positivity
    have hden_N_pos : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
    have hden_le : 2 * (N : ℝ) + 1 ≤ 2 * ((k + N : ℕ) : ℝ) + 1 := by
      have hle : (N : ℝ) ≤ ((k + N : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_add_left N k)
      linarith
    have hpow_eq : |u| ^ (2 * (k + N) + 1) = |u| ^ (2 * N + 1) * (u ^ 2) ^ k := by
      have hexp : 2 * (k + N) + 1 = (2 * N + 1) + 2 * k := by omega
      rw [hexp, pow_add, pow_mul, sq_abs]
    calc |f (k + N)|
        = 2 * |u| ^ (2 * (k + N) + 1) / (2 * ((k + N : ℕ) : ℝ) + 1) := by
          dsimp [f]
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_div, abs_pow,
            abs_of_pos hden_pos, mul_div_assoc]
      _ ≤ 2 * |u| ^ (2 * (k + N) + 1) / (2 * (N : ℝ) + 1) :=
          div_le_div_of_nonneg_left (by positivity) hden_N_pos hden_le
      _ = g k := by
          dsimp [g, C]
          rw [hpow_eq]
          ring
  refine abs_le.mpr ⟨?_, ?_⟩
  · exact hasSum_le (fun k ↦ (abs_le.mp (hterm_abs k)).1) hg_sum.neg htail
  · exact hasSum_le (fun k ↦ (abs_le.mp (hterm_abs k)).2) htail hg_sum

/-- Direct logarithm enclosure for any $x > 0$ via $u = \frac{x - 1}{x + 1}$:
$\bigl|\log x - \mathrm{atanhTaylor}\bigl(\frac{x - 1}{x + 1}, N\bigr)\bigr| \le
\frac{2 |u|^{2N + 1}}{(2N + 1)(1 - u^2)}$. -/
theorem abs_log_sub_atanhTaylor_le {x : ℝ} (hx : 0 < x) (N : ℕ) :
    |Real.log x - atanhTaylor ((x - 1) / (x + 1)) N| ≤
      2 * |(x - 1) / (x + 1)| ^ (2 * N + 1) /
        ((2 * N + 1) * (1 - ((x - 1) / (x + 1)) ^ 2)) := by
  let u : ℝ := (x - 1) / (x + 1)
  have hx1_pos : 0 < x + 1 := by linarith
  have hu : |u| < 1 := by
    rw [abs_div, abs_of_pos hx1_pos, div_lt_one hx1_pos, abs_lt]
    constructor <;> linarith
  have hratio : (1 + u) / (1 - u) = x := by
    dsimp [u]
    field_simp
    ring
  simpa [u, hratio] using abs_log_one_add_div_one_sub_sub_atanhTaylor_le hu N

/-- Balanced binary divide-and-conquer boolean verifier over the half-open natural interval
$[lo, hi)$, splitting recursively to depth `d` and falling back to `(List.range' lo (hi - lo)).all`
if `hi - lo` exceeds $2^d$. -/
@[expose]
def checkRange (f : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, lo, hi =>
    if hi ≤ lo + 1 then f lo else (List.range' lo (hi - lo)).all f
  | d + 1, lo, hi =>
    if hi ≤ lo + 1 then f lo
    else
      let mid := (lo + hi) / 2
      checkRange f d lo mid && checkRange f d mid hi

/-- Soundness of `checkRange`: when `lo < hi` and `checkRange f d lo hi = true`, `f k = true` holds
for every `k` with `lo ≤ k` and `k < hi`. -/
theorem checkRange_true (f : ℕ → Bool) (d lo hi : ℕ) (hlt : lo < hi)
    (h : checkRange f d lo hi = true) :
    ∀ k, lo ≤ k → k < hi → f k = true := by
  induction d generalizing lo hi with
  | zero =>
    intro k hk_lo hk_hi
    simp only [checkRange] at h
    split_ifs at h with hle
    · have hhi : hi = lo + 1 := Nat.le_antisymm hle hlt
      rw [hhi, Nat.lt_succ_iff] at hk_hi
      obtain rfl : k = lo := Nat.le_antisymm hk_hi hk_lo
      exact h
    · rw [List.all_eq_true] at h
      exact h k (List.mem_range'.mpr ⟨k - lo, by omega, by omega⟩)
  | succ d ih =>
    intro k hk_lo hk_hi
    simp only [checkRange] at h
    split_ifs at h with hle
    · have hhi : hi = lo + 1 := Nat.le_antisymm hle hlt
      rw [hhi, Nat.lt_succ_iff] at hk_hi
      obtain rfl : k = lo := Nat.le_antisymm hk_hi hk_lo
      exact h
    · rw [Bool.and_eq_true] at h
      let mid := (lo + hi) / 2
      have hmid_lo : lo < mid := by omega
      have hmid_hi : mid < hi := by omega
      rcases lt_or_ge k mid with hk_mid | hk_mid
      · exact ih lo mid hmid_lo h.1 k hk_lo hk_mid
      · exact ih mid hi hmid_hi h.2 k hk_mid hk_hi

/-- Pointwise extraction from `checkRange f d lo hi = true` without pre-supplying `lo < hi`. -/
theorem checkRange_mem (f : ℕ → Bool) (d lo hi : ℕ) (h : checkRange f d lo hi = true)
    {k : ℕ} (hk_lo : lo ≤ k) (hk_hi : k < hi) :
    f k = true :=
  checkRange_true f d lo hi (lt_of_le_of_lt hk_lo hk_hi) h k hk_lo hk_hi

end Papers.arxiv_2207_11331
