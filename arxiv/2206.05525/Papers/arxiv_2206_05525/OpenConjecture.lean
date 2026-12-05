module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xue Zhang, "Periodic multivariate formal
   power series", arXiv:2206.05525 (v1), https://arxiv.org/abs/2206.05525. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.Abel
public import Mathlib.Analysis.Analytic.OfScalars
public import Papers.arxiv_2206_05525.PeriodicExamples

/-!
# Section 6 Open Problem: Quadratic `2`-Periodic Series and Zero Convergence Radius

Formalizes Section 6 (`An open problem`, `lines 532–543`) of
`main.tex` (`arXiv:2206.05525v1`) under standard Lean axioms. All
declarations live in `namespace Papers.arxiv_2206_05525`:

1. **The quadratic `2`-periodic family `f_a(x)`**: `Papers.arxiv_2206_05525.twoPeriodicQuadSeq`,
   `Papers.arxiv_2206_05525.twoPeriodicQuadCoeff`,
   `Papers.arxiv_2206_05525.twoPeriodicQuadAuto`, exact order `2`, scaling law `c_k a^{2k}` in
   characteristic zero, integrality `c_k ∈ ℤ`
   (`Papers.arxiv_2206_05525.twoPeriodicQuadCoeff_mem_int`), and verification of
   `c_1 = -1, c_2 = 2, c_3 = -13, c_4 = 145, c_5 = -2328, c_6 = 49784`.
2. **Zero radius of convergence on `Complex.monomialConvDomain`**:
   `Papers.arxiv_2206_05525.HasZeroConvRadius` with characterizations via emptiness of
   `monomialConvDomain`, nonexistence of an open summability ball around `0`, and
   `(ofScalars ℂ _).radius = 0` in dimension `1`.
3. **Open conjectures, conditional equivalence, and sharpness**:
   `Papers.arxiv_2206_05525.TwoPeriodicQuadSeriesDivergenceConjecture`,
   `Papers.arxiv_2206_05525.ComplexPeriodicZeroRadiusConjectureFor`,
   `Papers.arxiv_2206_05525.ComplexPeriodicZeroRadiusConjecture`, equivalence and conditional
   implication, joint non-vacuity check
   `Papers.arxiv_2206_05525.twoPeriodicQuadAuto_one_satisfies_conjecture_hyps`,
   and the convergent sharpness witness `-x / (1 - 2x)` when higher terms do not vanish.

## Main declarations (in `Papers.arxiv_2206_05525`)

- `Papers.arxiv_2206_05525.twoPeriodicQuadSeq`,
  `Papers.arxiv_2206_05525.twoPeriodicQuadCoeff`,
  `Papers.arxiv_2206_05525.twoPeriodicQuadAuto`,
  `Papers.arxiv_2206_05525.orderOf_twoPeriodicQuadAuto`,
  `Papers.arxiv_2206_05525.coeff1_twoPeriodicQuadAuto_odd`,
  `Papers.arxiv_2206_05525.twoPeriodicQuadCoeff_one_to_six`,
  `Papers.arxiv_2206_05525.twoPeriodicQuadCoeff_mem_int`.
- `Papers.arxiv_2206_05525.coeffFamily`, `Papers.arxiv_2206_05525.HasZeroConvRadius`,
  `Papers.arxiv_2206_05525.hasZeroConvRadius_finOne_iff_radius_eq_zero`.
- `Papers.arxiv_2206_05525.TwoPeriodicQuadSeriesDivergenceConjecture`,
  `Papers.arxiv_2206_05525.ComplexPeriodicZeroRadiusConjectureFor`,
  `Papers.arxiv_2206_05525.ComplexPeriodicZeroRadiusConjecture`,
  `Papers.arxiv_2206_05525.twoPeriodicQuadAuto_one_satisfies_conjecture_hyps`,
  `Papers.arxiv_2206_05525.twoPeriodicQuadSeriesDivergenceConjecture_iff_hasZeroConvRadius`,
  `Papers.arxiv_2206_05525.twoPeriodicQuadDivergence_of_zeroRadiusConjecture`,
  `Papers.arxiv_2206_05525.not_hasZeroConvRadius_conjugate_neg_x_sharpness`.

## Source correspondence

* `main.tex` (`arXiv:2206.05525v1`): Section 6 (`lines 532–543`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2206_05525

open MvPowerSeries MvPowerSeries.CoordAuto
open scoped NNReal

section Section6QuadFamily

private def f1Series : Series9 := [
  [],
  [(⟨0,0,0,0,0,0,0,0,0⟩,(-1,0))],
  [(⟨0,0,0,0,0,0,0,0,0⟩,(1,0))],
  [(⟨0,0,0,0,0,0,0,0,0⟩,(-1,0))],
  [],
  [(⟨0,0,0,0,0,0,0,0,0⟩,(2,0))],
  [],
  [(⟨0,0,0,0,0,0,0,0,0⟩,(-13,0))],
  [],
  [(⟨0,0,0,0,0,0,0,0,0⟩,(145,0))],
  [],
  [(⟨0,0,0,0,0,0,0,0,0⟩,(-2328,0))],
  []]

/-- Coefficient sequence of `f_a(x) = -x + a x^2 + ∑_{k=1}^∞ c_k a^{2k} x^{2k+1}` over any field
`K`. -/
noncomputable def twoPeriodicQuadSeq {K : Type*} [Field K] (a : K) : ℕ → K :=
  periodicScalarSeq 2 (-1 : K) (fun n ↦ if n = 2 then a else 0)

/-- The canonical coefficient sequence `c_k` (`k ≥ 1`) of `f_1(x)`. -/
noncomputable def twoPeriodicQuadCoeff (k : ℕ) : ℚ :=
  twoPeriodicQuadSeq (1 : ℚ) (2 * k + 1)

/-- Definitional formula for `twoPeriodicQuadCoeff`. -/
theorem twoPeriodicQuadCoeff_def (k : ℕ) :
    twoPeriodicQuadCoeff k = twoPeriodicQuadSeq (1 : ℚ) (2 * k + 1) := by
  rw [twoPeriodicQuadCoeff]

/-- The formal coordinate automorphism `f_a ∈ CoordAuto (Fin 1) K`, which is `2`-periodic whenever
`(2 : K) ≠ 0`. -/
noncomputable def twoPeriodicQuadAuto {K : Type*} [Field K] (a : K) : CoordAuto (Fin 1) K :=
  coordAutoOfSeq (twoPeriodicQuadSeq a) (by rw [twoPeriodicQuadSeq, periodicScalarSeq_zero])
    (by rw [twoPeriodicQuadSeq, periodicScalarSeq_one]; exact neg_ne_zero.mpr one_ne_zero)

@[simp]
theorem twoPeriodicQuadAuto_apply_zero {K : Type*} [Field K] (a : K) :
    ((twoPeriodicQuadAuto a : CoordAuto (Fin 1) K) 0) = seriesOfSeq (twoPeriodicQuadSeq a) := by
  rw [twoPeriodicQuadAuto, coordAutoOfSeq_apply]

/-- Coefficient of `X₀^n` in `twoPeriodicQuadAuto a 0`. -/
theorem coeff1_twoPeriodicQuadAuto {K : Type*} [Field K] (a : K) (n : ℕ) :
    coeff1 (twoPeriodicQuadAuto a 0) n = twoPeriodicQuadSeq a n := by
  rw [twoPeriodicQuadAuto_apply_zero, coeff1_seriesOfSeq]

/-- `jacobianHom (twoPeriodicQuadAuto a) = (-1) • 1`. -/
theorem jacobianHom_twoPeriodicQuadAuto {K : Type*} [Field K] (a : K) :
    (jacobianHom (twoPeriodicQuadAuto a) : Matrix (Fin 1) (Fin 1) K) =
      (-1 : K) • (1 : Matrix (Fin 1) (Fin 1) K) := by
  ext i j; obtain rfl : i = 0 := Fin.eq_zero i; obtain rfl : j = 0 := Fin.eq_zero j
  rw [jacobianHom_apply, originJacobian_eq_coeff_single, ← coeff1_def,
    coeff1_twoPeriodicQuadAuto, twoPeriodicQuadSeq, periodicScalarSeq_one]
  simp

/-- Every `twoPeriodicQuadAuto a` has exact order `2` whenever `(2 : K) ≠ 0`. -/
theorem orderOf_twoPeriodicQuadAuto {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (a : K) :
    orderOf (twoPeriodicQuadAuto a) = 2 := by
  rw [orderOf_eq_iff_coeff1_mul_succ h2 (isPrimitiveRoot_neg_one_field h2) _
    (jacobianHom_twoPeriodicQuadAuto a)]
  intro k hk
  simp only [coeff1_twoPeriodicQuadAuto, twoPeriodicQuadSeq]
  exact periodicScalarSeq_mul_succ zero_lt_two (-1) _ hk

/-- The quadratic coefficient of `twoPeriodicQuadAuto a` is `a`. -/
theorem coeff1_twoPeriodicQuadAuto_two {K : Type*} [Field K] (a : K) :
    coeff1 (twoPeriodicQuadAuto a 0) 2 = a := by
  rw [coeff1_twoPeriodicQuadAuto, twoPeriodicQuadSeq, periodicScalarSeq_free 2 (-1) _ le_rfl
    (by decide)]
  simp

/-- All even coefficients of `twoPeriodicQuadAuto a` of degree `> 2` vanish. -/
theorem coeff1_twoPeriodicQuadAuto_even_gt_two {K : Type*} [Field K] (a : K)
    {k : ℕ} (hk : 1 ≤ k) :
    coeff1 (twoPeriodicQuadAuto a 0) (2 * k + 2) = 0 := by
  rw [coeff1_twoPeriodicQuadAuto, twoPeriodicQuadSeq,
    periodicScalarSeq_free 2 (-1) _ (by omega) (by omega),
    ite_eq_right (by omega : 2 * k + 2 ≠ 2)]

/-- When `a ≠ 0`, `twoPeriodicQuadAuto a` is not linear (`≠ linearSection (jacobianHom _)`). -/
theorem twoPeriodicQuadAuto_ne_linearSection {K : Type*} [Field K] {a : K} (ha : a ≠ 0) :
    twoPeriodicQuadAuto a ≠ linearSection (jacobianHom (twoPeriodicQuadAuto a)) := by
  intro heq
  have hc := congrArg (fun γ : CoordAuto (Fin 1) K ↦ coeff1 (γ 0) 2) heq
  rw [coeff1_twoPeriodicQuadAuto_two, linearSection_apply, jacobianHom_twoPeriodicQuadAuto] at hc
  have hlin : coeff1 (linearFamily ((-1 : K) • (1 : Matrix (Fin 1) (Fin 1) K)) 0) 2 = 0 := by
    rw [linearFamily_apply, Fin.sum_univ_one, coeff1_def, coeff_C_mul,
      coeff_X, ite_eq_right (fun h ↦ by
        have hv := congrArg (fun d : Fin 1 →₀ ℕ ↦ d 0) h; simp at hv), mul_zero]
  rw [hlin] at hc
  exact ha hc

private lemma map_mulFun {R S : Type*} [Semiring R] [Semiring S] (α : R →+* S) (f g : ℕ → R)
    (d : ℕ) : α (mulFun f g d) = mulFun (α ∘ f) (α ∘ g) d := by
  simp only [mulFun_def, map_sum, map_mul, Function.comp_apply]

private lemma map_powFun {R S : Type*} [Semiring R] [Semiring S] (α : R →+* S) (f : ℕ → R)
    (r d : ℕ) : α (powFun f r d) = powFun (α ∘ f) r d := by
  induction r generalizing d with
  | zero => rw [powFun_zero, powFun_zero]; split_ifs <;> simp
  | succ r ih =>
    rw [powFun_succ, powFun_succ, map_mulFun]
    exact Finset.sum_congr rfl fun j _ ↦ congrArg (_ * ·) (ih (d - j))

private lemma map_compFun {R S : Type*} [Semiring R] [Semiring S] (α : R →+* S) (f g : ℕ → R)
    (d : ℕ) : α (compFun f g d) = compFun (α ∘ f) (α ∘ g) d := by
  simp only [compFun_def, map_sum, map_mul, Function.comp_apply, map_powFun]

private lemma map_iterFun {R S : Type*} [Semiring R] [Semiring S] (α : R →+* S) (f : ℕ → R)
    (p d : ℕ) : α (iterFun f p d) = iterFun (α ∘ f) p d := by
  induction p generalizing d with
  | zero => rw [iterFun_zero, iterFun_zero]; split_ifs <;> simp
  | succ p ih =>
    rw [iterFun_succ, iterFun_succ, map_compFun,
      show (α ∘ iterFun f p) = iterFun (α ∘ f) p from funext ih]

private lemma powFun_scale_shift {K : Type*} [CommRing K] {f₁ fₐ : ℕ → K} {a : K}
    (hf1 : f₁ 0 = 0) (hfa : fₐ 0 = 0) (hs : ∀ n, 1 ≤ n → fₐ n = f₁ n * a ^ (n - 1)) :
    ∀ r d, powFun fₐ r d = if r ≤ d then powFun f₁ r d * a ^ (d - r) else 0 := by
  intro r; induction r with
  | zero => intro d; rw [powFun_zero, powFun_zero,
    ite_eq_left (Nat.zero_le d)]; split_ifs with hd <;> [subst hd; skip] <;> simp
  | succ r ih =>
    intro d; split_ifs with hd
    · rw [powFun_succ, mulFun_def, powFun_succ, mulFun_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_range] at hj
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · simp [hf1, hfa]
      · rw [hs j hjpos, ih (d - j)]; split_ifs with hrd
        · calc f₁ j * a ^ (j - 1) * (powFun f₁ r (d - j) * a ^ (d - j - r))
              = f₁ j * powFun f₁ r (d - j) * (a ^ (j - 1) * a ^ (d - j - r)) := by ring
            _ = f₁ j * powFun f₁ r (d - j) * a ^ (d - (r + 1)) := by
                rw [← pow_add, show j - 1 + (d - j - r) = d - (r + 1) by omega]
        · rw [powFun_zero_of_lt hf1 (by omega)]; ring
    · exact powFun_zero_of_lt hfa (by omega)

private lemma iterFun_scale_shift {K : Type*} [CommRing K] {f₁ fₐ : ℕ → K} {a : K}
    (hf1 : f₁ 0 = 0) (hfa : fₐ 0 = 0) (hs : ∀ n, 1 ≤ n → fₐ n = f₁ n * a ^ (n - 1)) :
    ∀ p d, 1 ≤ d → iterFun fₐ p d = iterFun f₁ p d * a ^ (d - 1) := by
  intro p; induction p with
  | zero => intro d _; rw [iterFun_zero,
    iterFun_zero]; split_ifs with hd <;> [subst hd; skip] <;> simp
  | succ p ih =>
    intro d _; rw [iterFun_succ, iterFun_succ, compFun_def, compFun_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm ↦ ?_; rw [Finset.mem_range] at hm
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simp [hf1, hfa]
    · rw [hs m hmpos, powFun_scale_shift (iterFun_zero_eval hf1 p) (iterFun_zero_eval hfa p) ih m d]
      split_ifs with hmd
      · calc f₁ m * a ^ (m - 1) * (powFun (iterFun f₁ p) m d * a ^ (d - m))
            = f₁ m * powFun (iterFun f₁ p) m d * (a ^ (m - 1) * a ^ (d - m)) := by ring
          _ = f₁ m * powFun (iterFun f₁ p) m d * a ^ (d - 1) := by
              rw [← pow_add, show m - 1 + (d - m) = d - 1 by omega]
      · rw [powFun_zero_of_lt (iterFun_zero_eval hf1 p) (by omega)]; ring

/-- Scaling law: in any characteristic-zero field `K`,
`coeff1 (twoPeriodicQuadAuto a 0) (2 * k + 1) = (twoPeriodicQuadCoeff k : K) * a ^ (2 * k)`. -/
theorem coeff1_twoPeriodicQuadAuto_odd {K : Type*} [Field K] [CharZero K] (a : K) (k : ℕ) :
    coeff1 (twoPeriodicQuadAuto a 0) (2 * k + 1) =
      (twoPeriodicQuadCoeff k : K) * a ^ (2 * k) := by
  have hall : ∀ n, 1 ≤ n → twoPeriodicQuadSeq a n =
      ((twoPeriodicQuadSeq (1 : ℚ) n : ℚ) : K) * a ^ (n - 1) := by
    intro n hn; induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | _ | m; · omega
      · simp [twoPeriodicQuadSeq, periodicScalarSeq_one]
      · by_cases heven : Even (m + 2)
        · obtain ⟨r, hr⟩ := heven
          rcases Nat.eq_zero_or_pos r with rfl | hrpos
          · omega
          · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hrpos) with rfl | hr2
            · rw [show m + 2 = 2 by omega, twoPeriodicQuadSeq,
                periodicScalarSeq_free 2 (-1) _ le_rfl (by decide), twoPeriodicQuadSeq,
                periodicScalarSeq_free 2 (-1) _ le_rfl (by decide)]; simp
            · have hndvd : ¬ 2 ∣ (m + 2 - 1) := by omega
              rw [twoPeriodicQuadSeq, periodicScalarSeq_free 2 (-1) _ (by omega) hndvd,
                twoPeriodicQuadSeq, periodicScalarSeq_free 2 (-1) _ (by omega) hndvd,
                ite_eq_right (by omega : m + 2 ≠ 2), ite_eq_right (by omega : m + 2 ≠ 2)]; simp
        · obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.mp heven
          have hj1 : 1 ≤ j := by omega
          rw [hj, twoPeriodicQuadSeq, periodicScalarSeq_mul_succ zero_lt_two (-1) _ hj1,
            twoPeriodicQuadSeq, periodicScalarSeq_mul_succ zero_lt_two (-1) _ hj1]
          push_cast
          have hiter := map_iterFun (Rat.castHom K) (fun r ↦ if r ≤ 2 * j then
            periodicScalarSeq 2 (-1) (fun n ↦ if n = 2 then (1 : ℚ) else 0) r else 0) 2 (2 * j + 1)
          change -((-1 : K) / 2) * iterFun _ 2 (2 * j + 1) =
            (-((-1 : K) / 2) * (Rat.castHom K) (iterFun _ 2 (2 * j + 1))) * a ^ (2 * j + 1 - 1)
          rw [hiter]
          have hsc : iterFun (fun r ↦ if r ≤ 2 * j then twoPeriodicQuadSeq a r else 0) 2
                (2 * j + 1) =
              iterFun ((Rat.castHom K) ∘ fun r ↦ if r ≤ 2 * j then
                twoPeriodicQuadSeq (1 : ℚ) r else 0) 2 (2 * j + 1) * a ^ (2 * j + 1 - 1) := by
            refine iterFun_scale_shift (by simp [twoPeriodicQuadSeq])
              (by simp [twoPeriodicQuadSeq]) (fun r hr ↦ ?_) 2 (2 * j + 1) (by omega)
            by_cases hrle : r ≤ 2 * j
            · rw [ite_eq_left hrle, Function.comp_apply, ite_eq_left hrle]; exact ih r (by omega) hr
            · rw [ite_eq_right hrle, Function.comp_apply, ite_eq_right hrle, map_zero, zero_mul]
          dsimp only [twoPeriodicQuadSeq] at hsc; rw [hsc]; ring
  simpa [twoPeriodicQuadCoeff_def, coeff1_twoPeriodicQuadAuto] using hall (2 * k + 1) (by omega)

private lemma evalSeries9_f1Series {v : Fin 9 → ℚ} {n : ℕ} (hn : n ≤ 12) :
    evalSeries9 (-1 : ℚ) v f1Series n = match n with
      | 1 => -1 | 2 => 1 | 3 => -1 | 5 => 2 | 7 => -13 | 9 => 145 | 11 => -2328 | _ => 0 := by
  unfold f1Series
  interval_cases n <;> simp [evalSeries9_cons_succ, evalSeries9_cons_zero, evalPoly9_cons,
    evalPoly9_nil, evalMono9_zero, evalZExt_mk]

/-- First six coefficients `c_1 = -1, c_2 = 2, c_3 = -13, c_4 = 145, c_5 = -2328, c_6 = 49784`. -/
theorem twoPeriodicQuadCoeff_one_to_six :
    twoPeriodicQuadCoeff 1 = -1 ∧ twoPeriodicQuadCoeff 2 = 2 ∧
      twoPeriodicQuadCoeff 3 = -13 ∧ twoPeriodicQuadCoeff 4 = 145 ∧
      twoPeriodicQuadCoeff 5 = -2328 ∧ twoPeriodicQuadCoeff 6 = 49784 := by
  have h2q : (2 : ℚ) ≠ 0 := by norm_num
  let φ := twoPeriodicQuadAuto (1 : ℚ)
  have hJ : (jacobianHom φ : Matrix (Fin 1) (Fin 1) ℚ) =
      (-1 : ℚ) • (1 : Matrix (Fin 1) (Fin 1) ℚ) := jacobianHom_twoPeriodicQuadAuto 1
  have hord : orderOf φ = 2 := orderOf_twoPeriodicQuadAuto h2q 1
  obtain ⟨h3, h5, h7, h9, h11⟩ := periodic_two_coeff_rat_eq hJ hord
  have h2 : coeff1 (φ 0) 2 = 1 := coeff1_twoPeriodicQuadAuto_two 1
  have h4 : coeff1 (φ 0) 4 = 0 := coeff1_twoPeriodicQuadAuto_even_gt_two 1 (k := 1) le_rfl
  have h6 : coeff1 (φ 0) 6 = 0 := coeff1_twoPeriodicQuadAuto_even_gt_two 1 (k := 2) (by decide)
  have h8 : coeff1 (φ 0) 8 = 0 := coeff1_twoPeriodicQuadAuto_even_gt_two 1 (k := 3) (by decide)
  have h10 : coeff1 (φ 0) 10 = 0 := coeff1_twoPeriodicQuadAuto_even_gt_two 1 (k := 4) (by decide)
  have h2s : twoPeriodicQuadSeq (1 : ℚ) 2 = 1 := by simpa [φ] using h2
  have h4s : twoPeriodicQuadSeq (1 : ℚ) 4 = 0 := by simpa [φ] using h4
  have h6s : twoPeriodicQuadSeq (1 : ℚ) 6 = 0 := by simpa [φ] using h6
  have h8s : twoPeriodicQuadSeq (1 : ℚ) 8 = 0 := by simpa [φ] using h8
  have h10s : twoPeriodicQuadSeq (1 : ℚ) 10 = 0 := by simpa [φ] using h10
  have hc1 : twoPeriodicQuadCoeff 1 = -1 := by simpa [twoPeriodicQuadCoeff_def, φ, h2s] using h3
  have hc2 : twoPeriodicQuadCoeff 2 = 2 := by
    simpa [twoPeriodicQuadCoeff_def, φ, h2s, h4s] using h5
  have hc3 : twoPeriodicQuadCoeff 3 = -13 := by
    simpa [twoPeriodicQuadCoeff_def, φ, h2s, h4s, h6s] using h7
  have hc4 : twoPeriodicQuadCoeff 4 = 145 := by
    simpa [twoPeriodicQuadCoeff_def, φ, h2s, h4s, h6s, h8s] using h9
  have hc5 : twoPeriodicQuadCoeff 5 = -2328 := by
    simpa [twoPeriodicQuadCoeff_def, φ, h2s, h4s, h6s, h8s, h10s] using h11
  have hc6 : twoPeriodicQuadCoeff 6 = 49784 := by
    let v : Fin 9 → ℚ := fun _ ↦ 0
    have hsq : (-1 : ℚ) ^ 2 = ((1 : ℤ) : ℚ) + ((0 : ℤ) : ℚ) * (-1 : ℚ) := by norm_num
    have hz : -(2 : ℚ) * ((-1 : ℚ) / 2) = evalZExt (-1 : ℚ) (1, 0) := by
      rw [evalZExt_mk]; norm_num
    have hagree : ∀ n ≤ 2 * 6, coeff1 (φ 0) n = evalSeries9 (-1 : ℚ) v f1Series n := by
      intro n hn
      have ha0 : coeff1 (φ 0) 0 = 0 := by rw [coeff1_constantCoeff_eq, φ.constantCoeff_apply]
      have ha1 : coeff1 (φ 0) 1 = -1 := originJacobian_coeff1_one φ hJ
      have ha12 : coeff1 (φ 0) 12 = 0 :=
        coeff1_twoPeriodicQuadAuto_even_gt_two 1 (k := 5) (by decide)
      rw [evalSeries9_f1Series hn]
      interval_cases n <;> first
        | exact ha0 | exact ha1 | exact h2 | exact h4 | exact h6 | exact h8 | exact h10
        | exact ha12 | simpa [twoPeriodicQuadCoeff_def, φ] using hc1
        | simpa [twoPeriodicQuadCoeff_def, φ] using hc2
        | simpa [twoPeriodicQuadCoeff_def, φ] using hc3
        | simpa [twoPeriodicQuadCoeff_def, φ] using hc4
        | simpa [twoPeriodicQuadCoeff_def, φ] using hc5
    have h13 := scalar_check_one h2q (isPrimitiveRoot_neg_one_field h2q) hsq φ hJ hord v f1Series
      (evalSeries9_f1Series (Nat.zero_le _)) 6 13 (by decide) (by decide)
      [(⟨0,0,0,0,0,0,0,0,0⟩, (49784, 0))] (1, 0) hz (by decide) hagree
    rw [evalPoly9_cons, evalPoly9_nil, evalMono9_zero, evalZExt_mk] at h13
    simpa [twoPeriodicQuadCoeff_def, φ] using h13
  exact ⟨hc1, hc2, hc3, hc4, hc5, hc6⟩

private lemma powFun_diag {R : Type*} [Semiring R] {f : ℕ → R} (hf0 : f 0 = 0) (hf1 : f 1 = 1)
    (r : ℕ) : powFun f r r = 1 := by
  induction r with
  | zero => simp [powFun_zero]
  | succ r ih =>
    rw [powFun_succ, mulFun_def, Finset.sum_eq_single 1]
    · simp [hf1, ih]
    · intro j hj _; rw [Finset.mem_range] at hj
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · simp [hf0]
      · rw [powFun_zero_of_lt hf0 (by omega), mul_zero]
    · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1

private lemma powFun_diag_succ {R : Type*} [CommRing R] {f : ℕ → R} (hf0 : f 0 = 0)
    (hf1 : f 1 = 1) (r : ℕ) : powFun f r (r + 1) = (r : R) * f 2 := by
  induction r with
  | zero => simp [powFun_zero]
  | succ r ih =>
    rw [powFun_succ, mulFun_def, Finset.sum_range_succ', hf0, zero_mul, add_zero,
      Finset.sum_range_succ', hf1, one_mul, Finset.sum_range_succ',
      show r + 1 + 1 - (0 + 1 + 1) = r by omega, powFun_diag hf0 hf1 r, mul_one]
    have hrest : ∑ x ∈ Finset.range r,
        f (x + 1 + 1 + 1) * powFun f r (r + 1 + 1 - (x + 1 + 1 + 1)) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        rw [Finset.mem_range] at hx; rw [powFun_zero_of_lt hf0 (by omega), mul_zero]
    rw [hrest, zero_add, show r + 1 + 1 - (0 + 1) = r + 1 by omega, ih]; push_cast; ring

private lemma compFun_assoc {R : Type*} [CommRing R] {f g h : ℕ → R}
    (hg0 : g 0 = 0) (hh0 : h 0 = 0) (d : ℕ) :
    compFun (compFun f g) h d = compFun f (compFun g h) d := by
  have hsg0 : constantCoeff (seriesOfSeq g) = 0 := by simp [hg0]
  have hsh0 : constantCoeff (seriesOfSeq h) = 0 := by simp [hh0]
  have hsg : HasSubst (fun _ : Fin 1 ↦ seriesOfSeq g) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ hsg0
  have hsh : HasSubst (fun _ : Fin 1 ↦ seriesOfSeq h) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ hsh0
  have hseq : ∀ s : ℕ → R, coeff1 (seriesOfSeq s) = s := fun s ↦ funext (coeff1_seriesOfSeq s)
  have hgh0 : constantCoeff (subst (fun _ : Fin 1 ↦ seriesOfSeq h) (seriesOfSeq g)) = 0 := by
    rw [← coeff1_constantCoeff_eq, coeff1_subst hsh0, compFun_def, Finset.sum_range_one,
      coeff1_seriesOfSeq, hg0, zero_mul]
  have h1 : coeff1 (subst (fun _ : Fin 1 ↦ seriesOfSeq h)
      (subst (fun _ : Fin 1 ↦ seriesOfSeq g) (seriesOfSeq f))) d = compFun (compFun f g) h d := by
    rw [coeff1_subst hsh0, compFun_def, compFun_def]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [coeff1_subst hsg0]; simp only [hseq]
  have h2 : coeff1 (subst (fun _ : Fin 1 ↦ subst (fun _ : Fin 1 ↦ seriesOfSeq h) (seriesOfSeq g))
      (seriesOfSeq f)) d = compFun f (compFun g h) d := by
    rw [coeff1_subst hgh0, compFun_def, compFun_def]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [coeff1_seriesOfSeq]; congr 1
    refine powFun_congr (by rwa [coeff1_constantCoeff_eq]) (by simp [compFun_def, hg0])
      (fun j _ ↦ ?_) m d le_rfl
    rw [coeff1_subst hsh0]; simp only [hseq]
  have hassoc : subst (fun _ : Fin 1 ↦ seriesOfSeq h)
      (subst (fun _ : Fin 1 ↦ seriesOfSeq g) (seriesOfSeq f)) =
      subst (fun _ : Fin 1 ↦ subst (fun _ : Fin 1 ↦ seriesOfSeq h) (seriesOfSeq g))
        (seriesOfSeq f) := by
    rw [← substAlgHom_apply hsg, ← substAlgHom_apply hsh,
      substAlgHom_comp_substAlgHom_apply hsg hsh]
    simp only [substAlgHom_apply]
  rw [← h1, hassoc, h2]

private lemma powFun_eq_ite_of_vanish {R : Type*} [Semiring R] {h : ℕ → R}
    (hh0 : h 0 = 0) (hh1 : h 1 = 1) {K : ℕ} (hhK : ∀ j, 2 ≤ j → j ≤ K → h j = 0)
    {r d : ℕ} (hr : 1 ≤ r) (hd : d < K + r) :
    powFun h r d = if d = r then 1 else 0 := by
  induction r generalizing d with
  | zero => omega
  | succ r ih =>
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · rw [powFun_one]; split_ifs with hd1
      · subst hd1; exact hh1
      · rcases Nat.eq_zero_or_pos d with rfl | _ <;> [exact hh0; exact hhK d (by omega) (by omega)]
    · rcases Nat.eq_zero_or_pos d with rfl | _
      · rw [powFun_zero_of_lt hh0 (by omega), ite_eq_right (by omega)]
      · rw [powFun_succ, mulFun_def,
          Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega))]
        · rw [hh1, one_mul, ih hrpos (by omega)]; split_ifs with h1 h2 h2 <;> first | rfl | omega
        · intro j hj _; rw [Finset.mem_range] at hj
          rcases Nat.eq_zero_or_pos j with rfl | hjpos
          · simp [hh0]
          · by_cases hjK : j ≤ K
            · rw [hhK j (by omega) hjK, zero_mul]
            · rw [powFun_zero_of_lt hh0 (by omega), mul_zero]

private lemma zmod2_iterFun_odd_eq_zero {k : ℕ} (hk : 1 ≤ k) {f : ℕ → ZMod 2}
    (hf0 : f 0 = 0) (hf1 : f 1 = 1) (hf2 : f 2 = 1) (hf_gt : ∀ j, 2 * k < j → f j = 0)
    (hh_eq : ∀ j ≤ 2 * k, iterFun f 2 j = if j = 1 then 1 else 0) :
    iterFun f 2 (2 * k + 1) = 0 := by
  set h : ℕ → ZMod 2 := iterFun f 2
  have hh0 : h 0 = 0 := by simpa [h] using hh_eq 0 (Nat.zero_le _)
  have hh1 : h 1 = 1 := by simpa [h] using hh_eq 1 (by omega)
  have hh_mid : ∀ j, 2 ≤ j → j ≤ 2 * k → h j = 0 := fun j hj2 hjk ↦ by
    rw [hh_eq j hjk, ite_eq_right (by omega)]
  have hh_comp : h = compFun f f := by
    ext j; simp only [h, iterFun_succ, compFun_def]
    refine Finset.sum_congr rfl fun r _ ↦ congrArg (f r * ·) <|
      powFun_congr (iterFun_zero_eval hf0 1) hf0 (fun r _ ↦ ?_) r j le_rfl
    rw [iterFun_succ, compFun_def,
      show iterFun f 0 = fun i ↦ if i = 1 then 1 else 0 from funext (iterFun_zero f)]
    simp_rw [powFun_indicator_one]
    rw [Finset.sum_eq_single r (fun i _ hir ↦ by simp [hir])
      (fun hr ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self r)) hr)]
    simp
  have hlhs : compFun h f (2 * k + 2) = h (2 * k + 1) + h (2 * k + 2) := by
    rw [compFun_def, Finset.sum_range_succ, powFun_diag hf0 hf1 (2 * k + 2), mul_one,
      Finset.sum_range_succ, powFun_diag_succ hf0 hf1 (2 * k + 1), hf2, mul_one,
      show ((2 * k + 1 : ℕ) : ZMod 2) = 1 by
        push_cast; rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add],
      mul_one]
    have hlow : ∑ x ∈ Finset.range (2 * k + 1), h x * powFun f x (2 * k + 2) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_; rw [Finset.mem_range] at hx
      rcases Nat.eq_zero_or_pos x with rfl | hxpos
      · simp [hh0]
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hxpos) with rfl | hx2
        · rw [powFun_one, hf_gt (2 * k + 2) (by omega), mul_zero]
        · rw [hh_mid x (by omega) (by omega), zero_mul]
    rw [hlow, zero_add, add_comm]
  have hrhs : compFun f h (2 * k + 2) = h (2 * k + 2) := by
    rw [compFun_def, show 2 * k + 2 + 1 = (2 * k) + 3 by omega,
      Finset.sum_range_succ', hf0, zero_mul, add_zero,
      Finset.sum_range_succ', hf1, one_mul, powFun_one,
      Finset.sum_range_succ', hf2, one_mul]
    have hp2 : powFun h 2 (2 * k + 2) = 0 := by
      rw [powFun_succ, mulFun_def, Finset.sum_range_succ', hh0, zero_mul, add_zero,
        Finset.sum_range_succ', hh1, one_mul, powFun_one]
      have hmid2 : ∑ x ∈ Finset.range (2 * k + 1),
          h (x + 2) * powFun h 1 (2 * k + 2 - (x + 2)) = h (2 * k + 1) := by
        rw [Finset.sum_eq_single_of_mem (2 * k - 1) (Finset.mem_range.mpr (by omega))]
        · rw [show 2 * k - 1 + 2 = 2 * k + 1 by omega,
            show 2 * k + 2 - (2 * k + 1) = 1 by omega, powFun_one, hh1, mul_one]
        · intro x hx _; rw [Finset.mem_range] at hx
          by_cases hxk : x + 2 ≤ 2 * k
          · rw [hh_mid (x + 2) (by omega) hxk, zero_mul]
          · rw [show x + 2 = 2 * k + 2 by omega, Nat.sub_self, powFun_one, hh0, mul_zero]
      simp only [hmid2, show 2 * k + 2 - 1 = 2 * k + 1 by omega, CharTwo.add_self_eq_zero]
    have hhigh : ∑ x ∈ Finset.range (2 * k), f (x + 3) * powFun h (x + 3) (2 * k + 2) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_; rw [Finset.mem_range] at hx
      by_cases hxk : x + 3 ≤ 2 * k
      · rw [powFun_eq_ite_of_vanish hh0 hh1 hh_mid (by omega : 1 ≤ x + 3)
          (by omega : 2 * k + 2 < 2 * k + (x + 3)),
          ite_eq_right (by omega : 2 * k + 2 ≠ x + 3), mul_zero]
      · rw [hf_gt (x + 3) (by omega), zero_mul]
    simp only [hp2, hhigh]; ring
  have heq : compFun h f (2 * k + 2) = compFun f h (2 * k + 2) := by
    rw [hh_comp]; exact compFun_assoc hf0 hf0 (2 * k + 2)
  rw [hlhs, hrhs] at heq
  exact add_right_cancel (heq.trans (zero_add _).symm)

/-- Every coefficient `c_k = twoPeriodicQuadCoeff k` is an integer (`main.tex` line 535). -/
theorem twoPeriodicQuadCoeff_mem_int (k : ℕ) : ∃ z : ℤ, twoPeriodicQuadCoeff k = (z : ℚ) := by
  have hall : ∀ k : ℕ, ∀ n ≤ 2 * k + 1, ∃ z : ℤ, twoPeriodicQuadSeq (1 : ℚ) n = (z : ℚ) := by
    intro k; induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases k with _ | m
      · intro n hn
        rcases Nat.eq_zero_or_pos n with rfl | _
        · exact ⟨0, by simp [twoPeriodicQuadSeq]⟩
        · rw [show n = 1 by omega]; exact ⟨-1, by simp [twoPeriodicQuadSeq, periodicScalarSeq_one]⟩
      · set k := m + 1
        have hk : 1 ≤ k := Nat.le_add_left 1 m
        have hstep := periodicScalarSeq_mul_succ zero_lt_two (-1 : ℚ)
          (fun j ↦ if j = 2 then (1 : ℚ) else 0) hk
        have hprev : ∀ n ≤ 2 * k, ∃ z : ℤ, twoPeriodicQuadSeq (1 : ℚ) n = (z : ℚ) := by
          intro n hn
          by_cases hle : n ≤ 2 * m + 1
          · exact ih m (by omega) n hle
          · have hn2k : n = 2 * k := by omega
            subst hn2k
            rcases Nat.eq_zero_or_pos m with rfl | _
            · exact ⟨1, by
                rw [show 2 * k = 2 by omega, twoPeriodicQuadSeq,
                  periodicScalarSeq_free 2 (-1) _ le_rfl (by decide)]; simp⟩
            · exact ⟨0, by
                rw [twoPeriodicQuadSeq, periodicScalarSeq_free 2 (-1) _ (by omega) (by omega),
                  ite_eq_right (by omega : 2 * (m + 1) ≠ 2)]; simp⟩
        intro n hn
        by_cases hle : n ≤ 2 * k
        · exact hprev n hle
        · have hneq : n = 2 * k + 1 := by omega
          subst hneq; classical
          let g : ℕ → ℤ := fun j ↦ if hj : j ≤ 2 * k then Classical.choose (hprev j hj) else 0
          have hg_eq : ∀ j ≤ 2 * k, twoPeriodicQuadSeq (1 : ℚ) j = (g j : ℚ) := fun j hj ↦ by
            simp only [g, dite_eq_left hj]; exact Classical.choose_spec (hprev j hj)
          have hg_gt : ∀ j, 2 * k < j → g j = 0 := fun j hj ↦ by
            simp [g, show ¬ j ≤ 2 * k by omega]
          have hg0 : g 0 = 0 := Int.cast_eq_zero.mp
            ((hg_eq 0 (Nat.zero_le _)).symm.trans (by simp [twoPeriodicQuadSeq]))
          have hg1 : g 1 = -1 := Int.cast_inj.mp
            ((hg_eq 1 (by omega)).symm.trans (by simp [twoPeriodicQuadSeq, periodicScalarSeq_one]))
          have hg2 : g 2 = 1 := Int.cast_inj.mp ((hg_eq 2 (by omega)).symm.trans
            (by rw [twoPeriodicQuadSeq, periodicScalarSeq_free 2 (-1) _ le_rfl (by decide)]; simp))
          have hg_trunc : (Int.castRingHom ℚ) ∘ g =
              fun j ↦ if j ≤ 2 * k then twoPeriodicQuadSeq (1 : ℚ) j else 0 := by
            ext j; change (g j : ℚ) = if j ≤ 2 * k then twoPeriodicQuadSeq (1 : ℚ) j else 0
            split_ifs with hj
            · exact (hg_eq j hj).symm
            · rw [hg_gt j (by omega), Int.cast_zero]
          have hiter_q : ∀ j ≤ 2 * k, ((iterFun g 2 j : ℤ) : ℚ) = if j = 1 then 1 else 0 := by
            have hpow2 : (twoPeriodicQuadAuto (1 : ℚ)) ^ 2 = 1 := by
              rw [← orderOf_twoPeriodicQuadAuto (by norm_num : (2 : ℚ) ≠ 0) 1]
              exact pow_orderOf_eq_one _
            have hseq2 : ∀ j, iterFun (twoPeriodicQuadSeq (1 : ℚ)) 2 j =
                if j = 1 then 1 else 0 := fun j ↦ by
              have hiter_eq : iterFun (twoPeriodicQuadSeq (1 : ℚ)) 2 j =
                  iterFun (coeff1 ((twoPeriodicQuadAuto (1 : ℚ)) 0)) 2 j := by
                congr 1; ext r; exact (coeff1_twoPeriodicQuadAuto (1 : ℚ) r).symm
              have hcoe2 : ((twoPeriodicQuadAuto (1 : ℚ) ^ 2 : CoordAuto (Fin 1) ℚ) :
                  Fin 1 → MvPowerSeries (Fin 1) ℚ) =
                  substCompIter (twoPeriodicQuadAuto (1 : ℚ)) 2 := by
                rw [sq, coe_mul, substCompIter_succ, substCompIter_one]
              rw [hiter_eq,
                ← coeff1_substCompIter ((twoPeriodicQuadAuto (1 : ℚ)).constantCoeff_apply 0),
                ← hcoe2, hpow2, coe_one, coeff1_X]
            intro j hj
            have hm := map_iterFun (Int.castRingHom ℚ) g 2 j
            rw [hg_trunc] at hm; change ((iterFun g 2 j : ℤ) : ℚ) = _ at hm
            rw [hm, iterFun_congr_trunc (by simp [twoPeriodicQuadSeq])
              (by simp [twoPeriodicQuadSeq]) (fun r hr ↦ ite_eq_left hr) 2 j hj, hseq2 j]
          let f : ℕ → ZMod 2 := (Int.castRingHom (ZMod 2)) ∘ g
          have hh_eq : ∀ j ≤ 2 * k, iterFun f 2 j = if j = 1 then 1 else 0 := by
            intro j hj
            have hm := map_iterFun (Int.castRingHom (ZMod 2)) g 2 j
            change ((iterFun g 2 j : ℤ) : ZMod 2) = iterFun f 2 j at hm
            have hq := hiter_q j hj
            split_ifs at hq ⊢ with hj1
            · rw [← hm, (Int.cast_inj.mp (hq.trans Int.cast_one.symm) : iterFun g 2 j = 1)]; rfl
            · rw [← hm, (Int.cast_eq_zero.mp hq : iterFun g 2 j = 0)]; rfl
          have hh2k1 : iterFun f 2 (2 * k + 1) = 0 :=
            zmod2_iterFun_odd_eq_zero hk (by simp [f, hg0]) (by simp [f, hg1]) (by simp [f, hg2])
              (fun j hj ↦ by simp [f, hg_gt j hj]) hh_eq
          have hdvd2 : (2 : ℤ) ∣ iterFun g 2 (2 * k + 1) := by
            have hm := map_iterFun (Int.castRingHom (ZMod 2)) g 2 (2 * k + 1)
            change ((iterFun g 2 (2 * k + 1) : ℤ) : ZMod 2) = iterFun f 2 (2 * k + 1) at hm
            rw [hh2k1] at hm
            exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (iterFun g 2 (2 * k + 1)) 2).mp hm
          obtain ⟨z, hz⟩ := hdvd2
          refine ⟨z, ?_⟩
          have hm_q := map_iterFun (Int.castRingHom ℚ) g 2 (2 * k + 1)
          rw [hg_trunc] at hm_q; change ((iterFun g 2 (2 * k + 1) : ℤ) : ℚ) = _ at hm_q
          rw [twoPeriodicQuadSeq, hstep, ← twoPeriodicQuadSeq, ← hm_q, hz, Int.cast_mul,
            Int.cast_ofNat]; ring
  exact hall k (2 * k + 1) le_rfl

end Section6QuadFamily

section ZeroConvergenceRadius

/-- Monomial coefficient family `(σ → ℕ) → (σ → ℂ)` extracted from a complex formal power series
tuple `f : σ → MvPowerSeries σ ℂ`. -/
noncomputable def coeffFamily {σ : Type*} [Fintype σ] (f : σ → MvPowerSeries σ ℂ) :
    (σ → ℕ) → (σ → ℂ) :=
  fun α i ↦ coeff (Finsupp.equivFunOnFinite.symm α) (f i)

/-- Definitional formula for `coeffFamily`. -/
theorem coeffFamily_def {σ : Type*} [Fintype σ] (f : σ → MvPowerSeries σ ℂ) :
    coeffFamily f = fun α i ↦ coeff (Finsupp.equivFunOnFinite.symm α) (f i) := by
  ext α i; rw [coeffFamily]

@[simp, grind =]
theorem coeffFamily_apply {σ : Type*} [Fintype σ] (f : σ → MvPowerSeries σ ℂ)
    (α : σ → ℕ) (i : σ) :
    coeffFamily f α i = coeff (Finsupp.equivFunOnFinite.symm α) (f i) := by
  rw [coeffFamily]

/-- A complex formal power series tuple `f : σ → MvPowerSeries σ ℂ` has **zero radius of
convergence** when `0` does not lie in its open domain of absolute convergence
`Complex.monomialConvDomain (coeffFamily f)`. -/
def HasZeroConvRadius {σ : Type*} [Fintype σ] (f : σ → MvPowerSeries σ ℂ) : Prop :=
  (0 : σ → ℂ) ∉ Complex.monomialConvDomain (coeffFamily f)

/-- Definitional formula for `HasZeroConvRadius`. -/
theorem hasZeroConvRadius_def {σ : Type*} [Fintype σ] (f : σ → MvPowerSeries σ ℂ) :
    HasZeroConvRadius f = ((0 : σ → ℂ) ∉ Complex.monomialConvDomain (coeffFamily f)) := by
  rw [HasZeroConvRadius]

/-- `HasZeroConvRadius f` iff `Complex.monomialConvDomain (coeffFamily f) = ∅`. -/
theorem hasZeroConvRadius_iff_eq_empty {σ : Type*} [Fintype σ] (f : σ → MvPowerSeries σ ℂ) :
    HasZeroConvRadius f ↔ Complex.monomialConvDomain (coeffFamily f) = ∅ := by
  rw [hasZeroConvRadius_def]
  refine ⟨fun h0 ↦ Set.eq_empty_of_forall_notMem fun z hz ↦ ?_, fun he h0 ↦ ?_⟩
  · exact h0 ((Complex.isCompleteReinhardt_monomialConvDomain (coeffFamily f)).zero_mem ⟨z, hz⟩)
  · rw [he] at h0; exact h0

/-- `HasZeroConvRadius f` iff no open ball around `0 : σ → ℂ` admits absolute summability of the
monomial series. -/
theorem hasZeroConvRadius_iff_not_exists_ball {σ : Type*} [Fintype σ]
    (f : σ → MvPowerSeries σ ℂ) :
    HasZeroConvRadius f ↔
      ¬ ∃ r : ℝ, 0 < r ∧ ∀ z ∈ Metric.ball (0 : σ → ℂ) r,
        Summable fun α : σ → ℕ ↦ ‖(∏ i, z i ^ α i) • coeffFamily f α‖ := by
  rw [hasZeroConvRadius_def, Complex.monomialConvDomain_def, mem_interior_iff_mem_nhds,
    Metric.mem_nhds_iff]
  rfl

private def finOneNatEquiv : ℕ ≃ (Fin 1 → ℕ) where
  toFun n _ := n
  invFun α := α 0
  left_inv _ := rfl
  right_inv α := funext fun i ↦ by rw [Fin.eq_zero i]

private lemma finOne_monomial_term_norm (f : Fin 1 → MvPowerSeries (Fin 1) ℂ)
    (z : Fin 1 → ℂ) (n : ℕ) :
    ‖(∏ i : Fin 1, z i ^ finOneNatEquiv n i) • coeffFamily f (finOneNatEquiv n)‖ =
      ‖coeff1 (f 0) n‖ * ‖z 0‖ ^ n := by
  have hcoeff : coeffFamily f (finOneNatEquiv n) 0 = coeff1 (f 0) n := by
    rw [coeffFamily_apply, coeff1_def]
    exact congrArg (fun d ↦ coeff d (f 0))
      (Finsupp.ext fun i ↦ by obtain rfl : i = 0 := Fin.eq_zero i; simp [finOneNatEquiv])
  rw [norm_smul, Fin.prod_univ_one, norm_pow, Pi.norm_def,
    show Finset.univ.sup (fun i : Fin 1 ↦ ‖coeffFamily f (finOneNatEquiv n) i‖₊) =
      ‖coeffFamily f (finOneNatEquiv n) 0‖₊ from by simp,
    coe_nnNorm, hcoeff, mul_comm]
  rfl

/-- Equivalence in `Fin 1` between `HasZeroConvRadius f` and Mathlib's `FormalMultilinearSeries`
convergence radius `= 0`. -/
theorem hasZeroConvRadius_finOne_iff_radius_eq_zero (f : Fin 1 → MvPowerSeries (Fin 1) ℂ) :
    HasZeroConvRadius f ↔
      (FormalMultilinearSeries.ofScalars ℂ (coeff1 (f 0))).radius = 0 := by
  let p := FormalMultilinearSeries.ofScalars ℂ (coeff1 (f 0))
  have hterm : ∀ (z : Fin 1 → ℂ) (n : ℕ),
      ‖(∏ i : Fin 1, z i ^ finOneNatEquiv n i) • coeffFamily f (finOneNatEquiv n)‖ =
        ‖p n‖ * ‖z 0‖ ^ n := fun z n ↦ by
    rw [finOne_monomial_term_norm, FormalMultilinearSeries.ofScalars_norm]
  rw [hasZeroConvRadius_iff_not_exists_ball]
  constructor
  · intro hno; by_contra hpos
    have hlt : (0 : ENNReal) < p.radius := pos_iff_ne_zero.mpr hpos
    obtain ⟨r, hr0, hr_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
    have hr0' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (ENNReal.coe_pos.mp hr0)
    have hsum := p.summable_norm_mul_pow hr_lt
    apply hno; refine ⟨r, hr0', fun z hz ↦ ?_⟩
    rw [← finOneNatEquiv.summable_iff]; simp_rw [Function.comp_def, hterm]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hsum
    have hzn : ‖z 0‖ ≤ (r : ℝ) := by
      have hball : ‖z‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hz
      exact (norm_le_pi_norm z 0).trans hball.le
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hzn n) (norm_nonneg _)
  · intro hr0 ⟨r, hrpos, hball⟩
    let r₂ : ℝ≥0 := ⟨r / 2, by positivity⟩
    let z : Fin 1 → ℂ := fun _ ↦ (r₂ : ℂ)
    have hzmem : z ∈ Metric.ball (0 : Fin 1 → ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right, Pi.norm_def]
      have hnorm : ‖(r₂ : ℂ)‖ < r := by
        rw [Complex.norm_real, Real.norm_of_nonneg r₂.coe_nonneg]
        exact half_lt_self hrpos
      simpa [z] using hnorm
    have hsum := (finOneNatEquiv.summable_iff).mpr (hball z hzmem)
    simp_rw [Function.comp_def, hterm] at hsum
    have hlt : p.radius < ‖(r₂ : ℂ)‖₊ := by
      rw [hr0, ENNReal.coe_pos]
      change (0 : ℝ) < ‖(r₂ : ℂ)‖
      rw [Complex.norm_real, Real.norm_of_nonneg r₂.coe_nonneg]
      exact half_pos hrpos
    exact p.not_summable_norm_of_radius_lt_nnNorm hlt (by simpa [z, mul_comm] using hsum)

end ZeroConvergenceRadius

section Section6Conjectures

/-- Divergence conjecture for the canonical quadratic `2`-periodic series `∑_{k=1}^∞ c_k x^k`:
for every `x ≠ 0` in `ℂ`, the series `∑_{k=1}^∞ twoPeriodicQuadCoeff (k + 1) * x ^ (k + 1)`
does not converge. -/
def TwoPeriodicQuadSeriesDivergenceConjecture : Prop :=
  ∀ x : ℂ, x ≠ 0 → ¬ Summable (fun k : ℕ ↦ (twoPeriodicQuadCoeff (k + 1) : ℂ) * x ^ (k + 1))

/-- Definitional formula for `TwoPeriodicQuadSeriesDivergenceConjecture`. -/
theorem twoPeriodicQuadSeriesDivergenceConjecture_def :
    TwoPeriodicQuadSeriesDivergenceConjecture =
      ∀ x : ℂ, x ≠ 0 →
        ¬ Summable (fun k : ℕ ↦ (twoPeriodicQuadCoeff (k + 1) : ℂ) * x ^ (k + 1)) := by
  rw [TwoPeriodicQuadSeriesDivergenceConjecture]

/-- Fixed-dimension zero-radius conjecture: over `σ`, every non-linear `p`-periodic series
`φ ∈ CoordAuto σ ℂ` (`2 ≤ p`) with `φ₁ = exp(2πi/p) • id` and `φ_m = 0` whenever `p < m` and
`¬ p ∣ (m - 1)` has zero radius of convergence. -/
def ComplexPeriodicZeroRadiusConjectureFor (σ : Type*) [Fintype σ] [DecidableEq σ] : Prop :=
  ∀ (p : ℕ), 2 ≤ p →
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))
    ∀ φ : CoordAuto σ ℂ,
      (jacobianHom φ : Matrix σ σ ℂ) = ω • (1 : Matrix σ σ ℂ) →
      (∀ m : ℕ, p < m → ¬ p ∣ (m - 1) → homogCompFamily m (φ : σ → MvPowerSeries σ ℂ) = 0) →
      orderOf φ = p →
      φ ≠ linearSection (jacobianHom φ) →
      HasZeroConvRadius (φ : σ → MvPowerSeries σ ℂ)

/-- Global zero-radius conjecture across all finite dimensions `n : ℕ`. -/
def ComplexPeriodicZeroRadiusConjecture : Prop :=
  ∀ n : ℕ, ComplexPeriodicZeroRadiusConjectureFor (Fin n)

/-- Definitional formula for `ComplexPeriodicZeroRadiusConjectureFor`. -/
theorem complexPeriodicZeroRadiusConjectureFor_def (σ : Type*) [Fintype σ] [DecidableEq σ] :
    ComplexPeriodicZeroRadiusConjectureFor σ =
      ∀ (p : ℕ), 2 ≤ p →
        let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))
        ∀ φ : CoordAuto σ ℂ,
          (jacobianHom φ : Matrix σ σ ℂ) = ω • (1 : Matrix σ σ ℂ) →
          (∀ m : ℕ, p < m → ¬ p ∣ (m - 1) → homogCompFamily m (φ : σ → MvPowerSeries σ ℂ) = 0) →
          orderOf φ = p →
          φ ≠ linearSection (jacobianHom φ) →
          HasZeroConvRadius (φ : σ → MvPowerSeries σ ℂ) := by
  rw [ComplexPeriodicZeroRadiusConjectureFor]

/-- Definitional formula for `ComplexPeriodicZeroRadiusConjecture`. -/
theorem complexPeriodicZeroRadiusConjecture_def :
    ComplexPeriodicZeroRadiusConjecture =
      ∀ n : ℕ, ComplexPeriodicZeroRadiusConjectureFor (Fin n) := by
  rw [ComplexPeriodicZeroRadiusConjecture]

/-- Joint non-vacuity witness: `twoPeriodicQuadAuto 1` in `CoordAuto (Fin 1) ℂ` satisfies every
hypothesis of `ComplexPeriodicZeroRadiusConjectureFor (Fin 1)` for `p = 2`. -/
theorem twoPeriodicQuadAuto_one_satisfies_conjecture_hyps :
    let φ := twoPeriodicQuadAuto (1 : ℂ)
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((2 : ℕ) : ℂ))
    2 ≤ 2 ∧
      (jacobianHom φ : Matrix (Fin 1) (Fin 1) ℂ) = ω • (1 : Matrix (Fin 1) (Fin 1) ℂ) ∧
      (∀ m : ℕ, 2 < m → ¬ 2 ∣ (m - 1) →
        homogCompFamily m (φ : Fin 1 → MvPowerSeries (Fin 1) ℂ) = 0) ∧
      orderOf φ = 2 ∧
      φ ≠ linearSection (jacobianHom φ) := by
  intro φ ω
  have hω : ω = -1 := by
    dsimp [ω]; rw [show (2 : ℂ) * Real.pi * Complex.I / 2 = Real.pi * Complex.I by ring]
    exact Complex.exp_pi_mul_I
  refine ⟨le_rfl, ?_, fun m hm hndvd ↦ ?_, orderOf_twoPeriodicQuadAuto (by norm_num) 1,
    twoPeriodicQuadAuto_ne_linearSection one_ne_zero⟩
  · rw [hω]; exact jacobianHom_twoPeriodicQuadAuto 1
  · obtain ⟨k, hk1, hmk⟩ : ∃ k, 1 ≤ k ∧ m = 2 * k + 2 := ⟨(m - 2) / 2, by omega, by omega⟩
    subst hmk
    funext i; obtain rfl : i = 0 := Fin.eq_zero i
    ext d; rw [coeff_homogCompFamily, Pi.zero_apply, coeff_zero]
    split_ifs with hdeg
    · have hd_eq : d = Finsupp.single 0 (2 * k + 2) := Finsupp.ext fun j ↦ by
        obtain rfl : j = 0 := Fin.eq_zero j
        rw [Finsupp.single_eq_same, ← hdeg, Finsupp.degree_eq_weight_one, Finsupp.weight_apply,
          Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_one, smul_eq_mul, mul_one]
      rw [hd_eq, ← coeff1_def, coeff1_twoPeriodicQuadAuto_even_gt_two 1 hk1]
    · rfl

/-- Exact equivalence (under standard Lean axioms) between divergence of `∑_{k=1}^∞ c_k x^k` for
`x ≠ 0` and `HasZeroConvRadius (twoPeriodicQuadAuto 1)`. -/
theorem twoPeriodicQuadSeriesDivergenceConjecture_iff_hasZeroConvRadius :
    TwoPeriodicQuadSeriesDivergenceConjecture ↔
      HasZeroConvRadius (twoPeriodicQuadAuto (1 : ℂ) : Fin 1 → MvPowerSeries (Fin 1) ℂ) := by
  let f₁ := (twoPeriodicQuadAuto (1 : ℂ) : Fin 1 → MvPowerSeries (Fin 1) ℂ)
  let p₁ := FormalMultilinearSeries.ofScalars ℂ (coeff1 (f₁ 0))
  rw [hasZeroConvRadius_finOne_iff_radius_eq_zero]
  constructor
  · intro hdiv; by_contra hpos
    obtain ⟨r, hr0, hr_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (pos_iff_ne_zero.mpr hpos)
    have hrpos : (0 : ℝ) < r := by exact_mod_cast (ENNReal.coe_pos.mp hr0)
    have hsum : Summable fun n : ℕ ↦ coeff1 (f₁ 0) n * (r : ℂ) ^ n := by
      refine Summable.of_norm ?_
      simpa only [p₁, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg r.coe_nonneg,
        FormalMultilinearSeries.ofScalars_norm] using p₁.summable_norm_mul_pow hr_lt
    have hinj : Function.Injective (fun k : ℕ ↦ 2 * (k + 1) + 1) := fun a b h ↦ by
      dsimp only at h; omega
    have hsub := hsum.comp_injective hinj
    have hterm : (fun k : ℕ ↦ coeff1 (f₁ 0) (2 * (k + 1) + 1) * (r : ℂ) ^ (2 * (k + 1) + 1)) =
        fun k : ℕ ↦ (r : ℂ) * ((twoPeriodicQuadCoeff (k + 1) : ℂ) * ((r : ℂ) ^ 2) ^ (k + 1)) := by
      ext k; rw [coeff1_twoPeriodicQuadAuto_odd (1 : ℂ) (k + 1), one_pow, mul_one,
        pow_add, pow_one, pow_mul]; ring
    change Summable (fun k : ℕ ↦ coeff1 (f₁ 0) (2 * (k + 1) + 1) * (r : ℂ) ^ (2 * (k + 1) + 1))
      at hsub
    rw [hterm] at hsub
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrpos.ne'
    have hdiv_r := hdiv ((r : ℂ) ^ 2) (pow_ne_zero 2 hrc)
    exact hdiv_r (by simpa [mul_assoc, inv_mul_cancel_left₀ hrc] using hsub.mul_left (r : ℂ)⁻¹)
  · intro hrad x hx hsum
    obtain ⟨B, hB⟩ := (hsum.tendsto_cofinite_zero.norm).bddAbove_range_of_cofinite
    have hB' : ∀ k : ℕ, ‖(twoPeriodicQuadCoeff (k + 1) : ℂ) * x ^ (k + 1)‖ ≤ max B 1 := fun k ↦
      (hB ⟨k, rfl⟩).trans (le_max_left _ _)
    let r : ℝ := Real.sqrt ‖x‖ / 2
    have hrpos : 0 < r := half_pos (Real.sqrt_pos.mpr (norm_pos_iff.mpr hx))
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hnot : ¬ HasZeroConvRadius f₁ := by
      rw [hasZeroConvRadius_iff_not_exists_ball]; push Not
      refine ⟨r, hrpos, fun z hz ↦ ?_⟩
      rw [← finOneNatEquiv.summable_iff]; simp_rw [Function.comp_def, finOne_monomial_term_norm]
      rw [← summable_nat_add_iff 3]
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
        ((summable_geometric_of_lt_one (by positivity)
          (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (max B 1 * r))
      rcases Nat.even_or_odd (m + 3) with ⟨k, hk⟩ | ⟨k, hk⟩
      · obtain ⟨k', hk', hmk⟩ : ∃ k', 1 ≤ k' ∧ m + 3 = 2 * k' + 2 := ⟨k - 1, by omega, by omega⟩
        rw [hmk, coeff1_twoPeriodicQuadAuto_even_gt_two 1 hk', norm_zero, zero_mul]; positivity
      · obtain ⟨k', hmk⟩ : ∃ k', m + 3 = 2 * (k' + 1) + 1 := ⟨k - 1, by omega⟩
        have hz0 : ‖z 0‖ ≤ r :=
          (norm_le_pi_norm z 0).trans (by simpa [Metric.mem_ball,
            dist_zero_right] using hz : ‖z‖ < r).le
        have hq : ‖z 0‖ ^ 2 / ‖x‖ ≤ 1 / 4 := by
          rw [div_le_iff₀ hxpos]
          calc ‖z 0‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz0 2
            _ = 1 / 4 * ‖x‖ := by dsimp [r]; rw [div_pow, Real.sq_sqrt hxpos.le]; ring
        have hpow_le : (‖z 0‖ ^ 2 / ‖x‖) ^ (k' + 1) ≤ (1 / 2 : ℝ) ^ m := by
          calc (‖z 0‖ ^ 2 / ‖x‖) ^ (k' + 1) ≤ (1 / 4 : ℝ) ^ (k' + 1) :=
                pow_le_pow_left₀ (by positivity) hq _
            _ = (1 / 2 : ℝ) ^ (2 * (k' + 1)) := by
                rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, ← pow_mul]
            _ ≤ (1 / 2 : ℝ) ^ m := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        rw [hmk, coeff1_twoPeriodicQuadAuto_odd (1 : ℂ) (k' + 1), one_pow, mul_one,
          show ‖(twoPeriodicQuadCoeff (k' + 1) : ℂ)‖ * ‖z 0‖ ^ (2 * (k' + 1) + 1) =
              ‖(twoPeriodicQuadCoeff (k' + 1) : ℂ) * x ^ (k' + 1)‖ * ‖z 0‖ *
                (‖z 0‖ ^ 2 / ‖x‖) ^ (k' + 1) by
            rw [norm_mul, norm_pow, div_pow, ← pow_mul]; field_simp [hxpos.ne']; ring]
        exact mul_le_mul (mul_le_mul (hB' k') hz0 (norm_nonneg _) (by positivity))
          hpow_le (by positivity) (by positivity)
    exact hnot ((hasZeroConvRadius_finOne_iff_radius_eq_zero f₁).mpr hrad)

/-- Standard Lean axioms conditional implication: `ComplexPeriodicZeroRadiusConjecture` implies
`TwoPeriodicQuadSeriesDivergenceConjecture`. -/
theorem twoPeriodicQuadDivergence_of_zeroRadiusConjecture
    (hconj : ComplexPeriodicZeroRadiusConjecture) :
    TwoPeriodicQuadSeriesDivergenceConjecture := by
  obtain ⟨h2le, hJ, hvan, hord, hne⟩ := twoPeriodicQuadAuto_one_satisfies_conjecture_hyps
  exact twoPeriodicQuadSeriesDivergenceConjecture_iff_hasZeroConvRadius.mpr
    (hconj 1 2 h2le (twoPeriodicQuadAuto 1) hJ hvan hord hne)

/-- Sharpness of the vanishing condition `∀ m, p < m → ¬ p ∣ (m - 1) → φ_m = 0` in
`ComplexPeriodicZeroRadiusConjectureFor`: `-x / (1 - 2x) = -x - 2x^2 - 4x^3 - 8x^4 - ...`
in `CoordAuto (Fin 1) ℂ` has `orderOf φ = 2`, `jacobianHom φ = (-1) • 1`, `φ ≠ φ_1`, yet
converges on `ball 0 (1 / 4)` (`¬ HasZeroConvRadius φ`). -/
theorem not_hasZeroConvRadius_conjugate_neg_x_sharpness :
    ∃ φ : CoordAuto (Fin 1) ℂ,
      orderOf φ = 2 ∧
      (jacobianHom φ : Matrix (Fin 1) (Fin 1) ℂ) =
        Complex.exp (2 * Real.pi * Complex.I / 2) • (1 : Matrix (Fin 1) (Fin 1) ℂ) ∧
      φ ≠ linearSection (jacobianHom φ) ∧
      ¬ HasZeroConvRadius (φ : Fin 1 → MvPowerSeries (Fin 1) ℂ) := by
  let a : ℕ → ℂ := fun n ↦ if n = 0 then 0 else -((2 : ℂ) ^ (n - 1))
  let φ : CoordAuto (Fin 1) ℂ := coordAutoOfSeq a rfl (by simp [a])
  have hrel : (1 - C (2 : ℂ) * X 0) * seriesOfSeq a = -X 0 := by
    refine mvFinOne_ext fun d ↦ ?_
    rw [sub_mul, one_mul, coeff1_sub, coeff1_neg, coeff1_X, mul_assoc]
    simp_rw [coeff1_def]; rw [coeff_C_mul]; simp_rw [← coeff1_def]; rw [coeff1_mul, mulFun_def]
    rcases d with _ | _ | k
    · simp [a, coeff1_seriesOfSeq, coeff1_X]
    · simp [a, coeff1_seriesOfSeq, coeff1_X, Finset.sum_range_succ]
    · rw [ite_eq_right (by omega : k + 1 + 1 ≠ 1), neg_zero]
      have hx : ∀ j ∈ Finset.range (k + 3),
          coeff1 (X 0 : MvPowerSeries (Fin 1) ℂ) j * coeff1 (seriesOfSeq a) (k + 2 - j) =
            if j = 1 then a (k + 1) else 0 := fun j _ ↦ by
        rw [coeff1_X, coeff1_seriesOfSeq]
        split_ifs with hj1
        · subst hj1; simp [show k + 2 - 1 = k + 1 by omega]
        · simp
      rw [Finset.sum_congr rfl hx, Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_range.mpr (by omega)), coeff1_seriesOfSeq]
      dsimp only [a]; simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; ring
  have hsq : φ ^ 2 = 1 := by
    rw [sq]; refine DFunLike.ext _ _ fun i ↦ ?_; obtain rfl : i = 0 := Fin.eq_zero i
    rw [coe_mul, coe_one, substComp_apply, coordAutoOfSeq_apply]
    have hs : HasSubst (φ : Fin 1 → MvPowerSeries (Fin 1) ℂ) :=
      hasSubst_of_constantCoeff_zero φ.constantCoeff_apply
    have hsub := congrArg (substAlgHom hs) hrel
    rw [map_mul, map_sub, map_one, map_mul, map_neg] at hsub
    simp_rw [substAlgHom_apply hs, subst_C, subst_X hs] at hsub
    have hrhs : (1 - C (2 : ℂ) * φ 0) * X 0 = -φ 0 := by
      have h1 : (1 - C (2 : ℂ) * X 0) * φ 0 = -X 0 := hrel
      calc (1 - C (2 : ℂ) * φ 0) * X 0 = (1 - C 2 * X 0) * φ 0 + X 0 - φ 0 := by ring
        _ = -φ 0 := by rw [h1]; ring
    have hu : IsUnit (1 - C (2 : ℂ) * φ 0) :=
      isUnit_iff_constantCoeff.mpr (by simp [φ.constantCoeff_apply])
    exact hu.mul_left_cancel (by simpa only [coordAutoOfSeq_apply] using hsub.trans hrhs.symm)
  have hne1 : φ ≠ 1 := fun h1 ↦ by
    have hc := congrArg (fun γ : CoordAuto (Fin 1) ℂ ↦ coeff1 (γ 0) 2) h1
    rw [coordAutoOfSeq_apply, coeff1_seriesOfSeq, coe_one, coeff1_X] at hc; norm_num [a] at hc
  have hord : orderOf φ = 2 :=
    (Nat.Prime.eq_one_or_self_of_dvd Nat.prime_two (orderOf φ)
      (orderOf_dvd_of_pow_eq_one hsq)).resolve_left fun h1 ↦ hne1 (orderOf_eq_one_iff.mp h1)
  have hω : Complex.exp (2 * Real.pi * Complex.I / 2) = -1 := by
    rw [show 2 * Real.pi * Complex.I / 2 = Real.pi * Complex.I by ring, Complex.exp_pi_mul_I]
  have hJ : (jacobianHom φ : Matrix (Fin 1) (Fin 1) ℂ) =
      Complex.exp (2 * Real.pi * Complex.I / 2) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [hω]; simpa [a] using jacobianHom_coordAutoOfSeq_scalar (a := a) rfl (by simp [a])
  have hneL : φ ≠ linearSection (jacobianHom φ) := fun heq ↦ by
    have hc := congrArg (fun γ : CoordAuto (Fin 1) ℂ ↦ coeff1 (γ 0) 2) heq
    rw [coordAutoOfSeq_apply, coeff1_seriesOfSeq, linearSection_apply, hJ, hω, linearFamily_apply,
      Fin.sum_univ_one, Matrix.smul_apply, Matrix.one_apply_eq, coeff1_def, coeff_C_mul,
      coeff_X, ite_eq_right (fun h ↦ by
        have hv := congrArg (fun d : Fin 1 →₀ ℕ ↦ d 0) h; simp at hv), mul_zero] at hc
    norm_num [a] at hc
  refine ⟨φ, hord, hJ, hneL, ?_⟩
  rw [hasZeroConvRadius_iff_not_exists_ball]; push Not
  refine ⟨1 / 4, by norm_num, fun z hz ↦ ?_⟩
  rw [← finOneNatEquiv.summable_iff]
  have hterm : ∀ n, ‖(∏ i : Fin 1, z i ^ finOneNatEquiv n i) •
      coeffFamily (φ : Fin 1 → MvPowerSeries (Fin 1) ℂ) (finOneNatEquiv n)‖ ≤
      (1 / 2 : ℝ) ^ n := fun n ↦ by
    rw [finOne_monomial_term_norm, coordAutoOfSeq_apply, coeff1_seriesOfSeq]
    have hz0 : ‖z 0‖ ≤ (1 / 4 : ℝ) :=
      (norm_le_pi_norm z 0).trans (by simpa [Metric.mem_ball,
        dist_zero_right] using hz : ‖z‖ < 1 / 4).le
    rcases n with _ | k
    · simp [a]
    · dsimp only [a]; simp only [Nat.succ_ne_zero, ↓reduceIte, norm_neg, norm_pow,
        show ‖(2 : ℂ)‖ = 2 by norm_num, Nat.add_sub_cancel]
      calc (2 : ℝ) ^ k * ‖z 0‖ ^ (k + 1)
          ≤ (2 : ℝ) ^ (k + 1) * (1 / 4 : ℝ) ^ (k + 1) :=
            mul_le_mul (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ k))
              (pow_le_pow_left₀ (norm_nonneg _) hz0 _) (by positivity) (by positivity)
        _ = (1 / 2 : ℝ) ^ (k + 1) := by rw [← mul_pow]; norm_num
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

end Section6Conjectures

end Papers.arxiv_2206_05525
