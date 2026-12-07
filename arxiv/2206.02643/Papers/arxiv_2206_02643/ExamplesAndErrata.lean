module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ngoc Hoang Anh Mai, "A symbolic algorithm
   for exact polynomial optimization strengthened with Fritz John conditions", arXiv:2206.02643,
   https://arxiv.org/abs/2206.02643. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02643.Defs
public import Papers.arxiv_2206_02643.FinitenessAndMain
public import Papers.arxiv_2206_02643.SemialgebraicImage

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Worked Optimization Examples and Remark 8 Counterexample

Formalizes the worked polynomial optimization examples from Section 5.2 and analyzes Remark 8
(Section 3) of `arXiv:2206.02643v2` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2206_02643.ex1F`, `ex1G`, `ex1_feasible_eq_singleton`, `ex1_isOptimalSolution`,
  `ex1_popOptimalValue`, `ex1_not_satisfiesKKT`, `ex1_satisfiesFritzJohn`, `ex1_image_fjSet_eq`,
  `ex1_algDimSemiOpt_polyFJ`, `ex1_algDimSemiOpt_polyFJPlus`: Example 1 (`n = m = 2`, `f = x_2`,
  `g = (-x_1, x_1 - x_2^2)`), where the KKT conditions fail at the unique global minimizer
  `(0, 0)` while the Fritz John conditions hold and Algorithm 5 computes `f^* = 0`.
- `Papers.arxiv_2206_02643.ex2F`, `ex2G`, `ex2_isOptimalSolution`, `ex2_popOptimalValue`,
  `ex2_satisfiesKKT_opt`, `ex2_origin_fj_not_kkt`, `ex2_origin_not_isLocalMinOn`,
  `ex2_feasible_critical_eq`, `ex2_image_feasible_critical_eq`, `ex2_algDimSemi_polySing`,
  `ex2_algDimSemiOpt_polyKKT`, `ex2_algDimSemiOpt_polyKKTPlus`: Example 2 (`n = 2, m = 3`),
  where KKT holds at the unique global minimizer `(-2, 1)` with `f^* = -7`, Fritz John holds
  without KKT at `(0, 0)` (which is a singularity of `S(g)` rather than a local minimizer),
  `S(g) ∩ C(g) = {0}`, and Algorithms 4 and 5 recover `dim(f(S(g) ∩ C(g))) = 0` and `f^* = -7`.
- `Papers.arxiv_2206_02643.ex3F`, `ex3G`, `ex3_isOptimalSolution`, `ex3_popOptimalValue`,
  `ex3_algDimSemiOpt_polyFJ`: Example 3 (`n = 2, m = 5`), reformulated MPCC with `f^* = 0`
  attained at `(0, 0)` and recovered by Algorithm 5 on `h_FJ`.
- `Papers.arxiv_2206_02643.remark8_repaired_inclusion`, `remark8_counterexample`: proof of the
  valid Zariski-closure inclusion `Z(f(V(h))) ⊆ V(I(h, x_{n+1} - f) ∩ ℝ[x_{n+1}])` and explicit
  counterexample (`h = {x_1^2 + x_2^2}`, `f = x_1`) refuting the reverse inclusion stated in
  Remark 8.

## Source correspondence

Corresponds to `GradientIdeals4.tex` (`arXiv:2206.02643v2`):
- Section 3 (Remark 8): `remark8_repaired_inclusion`, `remark8_counterexample`.
- Section 5.2 (Examples 1–3): `ex1F`, `ex1G`, `ex2F`, `ex2G`, `ex3F`, `ex3G` and associated
  theorems.

## Formalization notes

- Remark 8 asserts `V(\hat h) \subset Z(f(V(h)))` when `\check h := (h, x_{n+1} - f)` is used in
  Step 1 of Algorithm 1 without taking the real radical. As shown in `remark8_repaired_inclusion`
  and `remark8_counterexample`, the true inclusion is `Z(f(V(h))) \subseteq V(\hat h)` and can be
  strict (`{0} \subsetneq ℝ` for `h = {x_1^2 + x_2^2}`, `f = x_1`).
- Example 2 (`GradientIdeals4.tex:941`) describes `(0, 0)` parenthetically as a local minimizer
  where Fritz John holds and KKT fails. As proved in `ex2_origin_not_isLocalMinOn`, `(0, 0)` is
  not a local minimizer (along `γ(t) = (-t, t^2)` for `t ∈ (0, 1)`, `γ(t) ∈ S(g)` and
  `f(γ(t)) = -t - 5t^2 < 0 = f(0, 0)`), while `ex2_origin_fj_not_kkt` confirms that Fritz John
  holds and KKT fails at `(0, 0)`.
-/

public section

namespace Papers.arxiv_2206_02643

open MvPolynomial Set Matrix

/-! ### Helper Lemmas for Polynomial Gradients and Critical Points -/

private lemma polyGrad_X {n : ℕ} (j i : Fin n) (x : Fin n → ℝ) :
    polyGrad (X j) x i = if i = j then 1 else 0 := by
  simp only [polyGrad_apply, pderiv_X]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

private lemma polyGrad_C {n : ℕ} (c : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    polyGrad (C c) x i = 0 := by
  simp only [polyGrad_apply, pderiv_C, map_zero]

private lemma pderiv_ofNat {n k : ℕ} [k.AtLeastTwo] (i : Fin n) :
    pderiv i (no_index (OfNat.ofNat k) : MvPolynomial (Fin n) ℝ) = 0 := by
  rw [← map_ofNat C k, pderiv_C]

private lemma polyGrad_ofNat {n k : ℕ} [k.AtLeastTwo] (x : Fin n → ℝ) (i : Fin n) :
    polyGrad (no_index (OfNat.ofNat k) : MvPolynomial (Fin n) ℝ) x i = 0 := by
  rw [polyGrad_apply, pderiv_ofNat, map_zero]

private lemma constantCoeff_ofNat {n k : ℕ} [k.AtLeastTwo] :
    constantCoeff (no_index (OfNat.ofNat k) : MvPolynomial (Fin n) ℝ) =
      (OfNat.ofNat k : ℝ) :=
  map_ofNat constantCoeff k

private lemma polyGrad_one {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    polyGrad (1 : MvPolynomial (Fin n) ℝ) x i = 0 := by
  simp only [polyGrad_apply, pderiv_one, map_zero]

private lemma polyGrad_add {n : ℕ} (p q : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) (i : Fin n) :
    polyGrad (p + q) x i = polyGrad p x i + polyGrad q x i := by
  simp only [polyGrad_apply, map_add]

private lemma polyGrad_sub {n : ℕ} (p q : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) (i : Fin n) :
    polyGrad (p - q) x i = polyGrad p x i - polyGrad q x i := by
  simp only [polyGrad_apply, map_sub]

private lemma polyGrad_neg {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) (i : Fin n) :
    polyGrad (-p) x i = -polyGrad p x i := by
  simp only [polyGrad_apply, map_neg]

private lemma polyGrad_mul {n : ℕ} (p q : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) (i : Fin n) :
    polyGrad (p * q) x i = polyGrad p x i * eval x q + eval x p * polyGrad q x i := by
  simp only [polyGrad_apply, pderiv_mul, map_add, map_mul, add_comm]

private lemma polyGrad_sq {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) (i : Fin n) :
    polyGrad (p ^ 2) x i = 2 * eval x p * polyGrad p x i := by
  rw [pow_two, polyGrad_mul]
  ring

attribute [local simp] pderiv_ofNat polyGrad_X polyGrad_C polyGrad_ofNat constantCoeff_ofNat
  polyGrad_one polyGrad_add polyGrad_sub polyGrad_neg polyGrad_mul polyGrad_sq

private lemma mem_criticalSet_iff_exists_mulVec_eq_zero {n m : ℕ}
    {g : Fin m → MvPolynomial (Fin n) ℝ} {x : Fin n → ℝ} :
    x ∈ criticalSet g ↔
      ∃ lam : Fin m → ℝ, lam ≠ 0 ∧
        (∀ i : Fin n, ∑ j : Fin m, polyGrad (g j) x i * lam j = 0) ∧
        (∀ j : Fin m, eval x (g j) * lam j = 0) := by
  let A := constraintJacobianMat g x
  have hrank : A.rank + Module.finrank ℝ (LinearMap.ker A.mulVecLin) = m := by
    have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    simpa [Matrix.rank, Module.finrank_fin_fun] using h
  have hAinl : ∀ i j, A (Sum.inl i) j = polyGrad (g j) x i := fun _ _ ↦ rfl
  have hAinr : ∀ k j, A (Sum.inr k) j = if k = j then eval x (g j) else 0 := fun _ _ ↦ rfl
  have hker_iff : ∀ lam : Fin m → ℝ, A *ᵥ lam = 0 ↔
      (∀ i : Fin n, ∑ j : Fin m, polyGrad (g j) x i * lam j = 0) ∧
      (∀ j : Fin m, eval x (g j) * lam j = 0) := by
    intro lam
    constructor
    · intro hker
      refine ⟨fun i ↦ ?_, fun k ↦ ?_⟩
      · have hi := congrFun hker (Sum.inl i)
        simpa [Matrix.mulVec, dotProduct, hAinl] using hi
      · have hk := congrFun hker (Sum.inr k)
        simpa [Matrix.mulVec, dotProduct, hAinr] using hk
    · rintro ⟨hgrad, hcomp⟩
      ext r
      rcases r with i | k
      · simpa [Matrix.mulVec, dotProduct, hAinl] using hgrad i
      · simpa [Matrix.mulVec, dotProduct, hAinr] using hcomp k
  change A.rank < m ↔ _
  constructor
  · intro hlt
    have hpos : 0 < Module.finrank ℝ (LinearMap.ker A.mulVecLin) := by omega
    have hnt : Nontrivial (LinearMap.ker A.mulVecLin) := Module.finrank_pos_iff.1 hpos
    obtain ⟨v, hv⟩ := (nontrivial_iff_exists_ne (0 : LinearMap.ker A.mulVecLin)).1 hnt
    have hvker := v.2
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hker_iff] at hvker
    exact ⟨v.1, fun h0 ↦ hv (Subtype.ext h0), hvker.1, hvker.2⟩
  · rintro ⟨lam, hne, hgrad, hcomp⟩
    have hmem : lam ∈ LinearMap.ker A.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hker_iff]
      exact ⟨hgrad, hcomp⟩
    have hnt : Nontrivial (LinearMap.ker A.mulVecLin) :=
      (nontrivial_iff_exists_ne (0 : LinearMap.ker A.mulVecLin)).2
        ⟨⟨lam, hmem⟩, fun h0 ↦ hne (congrArg Subtype.val h0)⟩
    have hpos : 0 < Module.finrank ℝ (LinearMap.ker A.mulVecLin) := Module.finrank_pos_iff.2 hnt
    omega

/-! ### 1. Example 1 (Section 5.2, `exam:opt`) -/

/-- Objective polynomial `f(x_1, x_2) = x_2` for Example 1 (`n = m = 2`). -/
noncomputable def ex1F : MvPolynomial (Fin 2) ℝ :=
  X 1

/-- Constraint polynomials `g(x_1, x_2) = (-x_1, x_1 - x_2^2)` for Example 1 (`n = m = 2`). -/
noncomputable def ex1G : Fin 2 → MvPolynomial (Fin 2) ℝ :=
  ![-X 0, X 0 - X 1 ^ 2]

/-- The basic semi-algebraic feasible set `S(g)` in Example 1 collapses to the singleton
`{(0, 0)}`. -/
theorem ex1_feasible_eq_singleton : basicSemialgebraicSet ex1G = {0} := by
  ext x
  simp only [mem_basicSemialgebraicSet_iff, mem_singleton_iff]
  constructor
  · intro hx
    have h0 : 0 ≤ -x 0 := by simpa [ex1G] using hx 0
    have h1 : 0 ≤ x 0 - x 1 ^ 2 := by simpa [ex1G] using hx 1
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 1)]
    have hx0 : x 0 = 0 := by nlinarith
    funext i
    fin_cases i <;> simp [hx0, hx1]
  · rintro rfl j
    fin_cases j <;> simp [ex1G]

/-- `(0, 0)` is a global optimal solution of Example 1. -/
theorem ex1_isOptimalSolution : IsOptimalSolution ex1F ex1G 0 := by
  rw [isOptimalSolution_iff, ex1_feasible_eq_singleton]
  refine ⟨mem_singleton 0, ?_⟩
  rintro x hx
  rw [mem_singleton_iff.1 hx]

/-- The global optimal value of Example 1 is `f^* = 0`. -/
theorem ex1_popOptimalValue : popOptimalValue ex1F ex1G = (0 : ℝ) := by
  rw [ex1_isOptimalSolution.popOptimalValue_eq]
  simp [ex1F]

/-- The Karush–Kuhn–Tucker conditions fail at the unique global minimizer `(0, 0)` of Example 1. -/
theorem ex1_not_satisfiesKKT : ¬ SatisfiesKKT ex1F ex1G 0 := by
  rintro ⟨_, lam, _, hgrad, _⟩
  have h1 := hgrad 1
  simp [ex1F, ex1G] at h1

/-- The Fritz John conditions hold at `(0, 0)` in Example 1 with multipliers
`λ = (0, 1/√2, 1/√2)`. -/
theorem ex1_satisfiesFritzJohn : SatisfiesFritzJohn ex1F ex1G 0 := by
  refine ⟨ex1_isOptimalSolution.1, ![0, 1 / Real.sqrt 2, 1 / Real.sqrt 2], ?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j <;> simp
  · intro i
    fin_cases i <;> simp [ex1F, ex1G]
  · intro j
    fin_cases j <;> simp [ex1G]
  · rw [Fin.sum_univ_three]
    simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num

/-- The projection of the lifted Fritz John set `W_1` under `f` in Example 1 is `{0}`. -/
theorem ex1_image_fjSet_eq :
    (fun z ↦ eval (z ∘ Sum.inl) ex1F) '' fjSet ex1F ex1G = {0} := by
  ext y
  simp only [mem_image, mem_singleton_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hx : z ∘ Sum.inl ∈ basicSemialgebraicSet ex1G := hz.1
    rw [ex1_feasible_eq_singleton, mem_singleton_iff] at hx
    simp [hx, ex1F]
  · rintro rfl
    refine ⟨Sum.elim 0 ![0, 1 / Real.sqrt 2, 1 / Real.sqrt 2], ?_, by simp [ex1F]⟩
    refine ⟨?_, mem_zeroLocus_polyFJ_iff.2 ⟨?_, ?_, ?_⟩⟩
    · rw [ex1_feasible_eq_singleton]
      exact mem_singleton 0
    · intro i
      fin_cases i <;> simp [ex1F, ex1G, Function.comp_def]
    · intro j
      fin_cases j <;> simp [ex1G, Function.comp_def]
    · rw [Fin.sum_univ_three]
      simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num

/-- Applying Theorem 1 (`algDimSemiOpt_polyFJ_eq_popOptimalValue`) to Example 1 with `h_FJ`
recovers the exact optimal value `f^* = 0`. -/
theorem ex1_algDimSemiOpt_polyFJ :
    algDimSemiOpt (rename finSumFinEquiv (liftX ex1F))
      (fun j ↦ rename finSumFinEquiv (liftX (ex1G j)))
      (rename finSumFinEquiv '' polyFJ ex1F ex1G) = (0 : ℝ) := by
  have hcrit :
      ((fun x ↦ eval x ex1F) '' (basicSemialgebraicSet ex1G ∩ criticalSet ex1G)).Finite := by
    rw [ex1_feasible_eq_singleton]
    exact ((Set.finite_singleton 0).inter_of_left _).image _
  rw [algDimSemiOpt_polyFJ_eq_popOptimalValue ⟨0, ex1_isOptimalSolution⟩ hcrit,
    ex1_popOptimalValue]

/-- Applying Theorem 1 (`algDimSemiOpt_polyFJPlus_eq_popOptimalValue`) to Example 1 with `h_FJ^+`
recovers the exact optimal value `f^* = 0`. -/
theorem ex1_algDimSemiOpt_polyFJPlus :
    algDimSemiOpt (rename finSumFinEquiv (liftX ex1F))
      (fun j ↦ rename finSumFinEquiv (liftX (ex1G j)))
      (rename finSumFinEquiv '' polyFJPlus ex1F ex1G) = (0 : ℝ) := by
  have hcrit :
      ((fun x ↦ eval x ex1F) '' (basicSemialgebraicSet ex1G ∩ posCriticalSet ex1G)).Finite := by
    rw [ex1_feasible_eq_singleton]
    exact ((Set.finite_singleton 0).inter_of_left _).image _
  rw [algDimSemiOpt_polyFJPlus_eq_popOptimalValue ⟨0, ex1_isOptimalSolution⟩ hcrit,
    ex1_popOptimalValue]

/-! ### 2. Example 2 (Section 5.2, `exam:compute.dim`) -/

/-- Objective polynomial `f(x_1, x_2) = x_1 - 5 x_2` for Example 2 (`n = 2, m = 3`). -/
noncomputable def ex2F : MvPolynomial (Fin 2) ℝ :=
  X 0 - 5 * X 1

/-- Constraint polynomials `g(x_1, x_2) = (x_1^2 - x_2, -x_1^2 + 4 x_2, -x_2 + 1)` for
Example 2 (`n = 2, m = 3`). -/
noncomputable def ex2G : Fin 3 → MvPolynomial (Fin 2) ℝ :=
  ![X 0 ^ 2 - X 1, -X 0 ^ 2 + 4 * X 1, -X 1 + 1]

/-- `(-2, 1)` is a global optimal solution of Example 2. -/
theorem ex2_isOptimalSolution : IsOptimalSolution ex2F ex2G ![-2, 1] := by
  rw [isOptimalSolution_iff, mem_basicSemialgebraicSet_iff]
  refine ⟨fun j ↦ ?_, fun x hx ↦ ?_⟩
  · fin_cases j <;> simp [ex2G]; norm_num
  · rw [mem_basicSemialgebraicSet_iff] at hx
    have h0 : 0 ≤ x 0 ^ 2 - x 1 := by simpa [ex2G] using hx 0
    have h1 : 0 ≤ -x 0 ^ 2 + 4 * x 1 := by simpa [ex2G] using hx 1
    have h2 : 0 ≤ -x 1 + 1 := by simpa [ex2G] using hx 2
    have hx0_sq : x 0 ^ 2 ≤ 4 := by linarith
    have hx0_lo : -2 ≤ x 0 := by nlinarith
    simp only [ex2F, map_sub, eval_X, map_mul, eval_ofNat,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith

/-- The global optimal value of Example 2 is `f^* = -7`. -/
theorem ex2_popOptimalValue : popOptimalValue ex2F ex2G = (-7 : ℝ) := by
  rw [ex2_isOptimalSolution.popOptimalValue_eq]
  have hev : eval ![-2, 1] ex2F = -7 := by
    simp [ex2F]
    norm_num
  rw [hev]

/-- The Karush–Kuhn–Tucker conditions hold at the global minimizer `(-2, 1)` of Example 2 with
multipliers `λ = (0, 1/4, 6)`. -/
theorem ex2_satisfiesKKT_opt : SatisfiesKKT ex2F ex2G ![-2, 1] := by
  refine ⟨ex2_isOptimalSolution.1, ![0, 1 / 4, 6], ?_, ?_, ?_⟩
  · intro j
    fin_cases j <;> simp
  · intro i
    fin_cases i <;> simp [ex2F, ex2G, Fin.sum_univ_three] <;> norm_num
  · intro j
    fin_cases j <;> simp [ex2G]; norm_num

/-- At `(0, 0)` in Example 2, the Fritz John conditions hold (with `λ = (0, 4/√17, 1/√17, 0)`)
whereas the Karush–Kuhn–Tucker conditions fail. -/
theorem ex2_origin_fj_not_kkt :
    SatisfiesFritzJohn ex2F ex2G 0 ∧ ¬ SatisfiesKKT ex2F ex2G 0 := by
  refine ⟨⟨?_, ![0, 4 / Real.sqrt 17, 1 / Real.sqrt 17, 0], ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [mem_basicSemialgebraicSet_iff]
    intro j
    fin_cases j <;> simp [ex2G]
  · intro j
    fin_cases j
    · exact le_rfl
    · exact div_nonneg (by norm_num) (Real.sqrt_nonneg _)
    · exact one_div_nonneg.2 (Real.sqrt_nonneg _)
    · exact le_rfl
  · intro i
    fin_cases i <;> simp [ex2F, ex2G, Fin.sum_univ_three]; ring
  · intro j
    fin_cases j <;> simp [ex2G]
  · rw [Fin.sum_univ_four]
    simp [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17)]
    norm_num
  · rintro ⟨_, lam, _, hgrad, _⟩
    have h0 := hgrad 0
    simp [ex2F, ex2G, Fin.sum_univ_three] at h0

/-- Counterexample showing `(0, 0)` is **not** a local minimizer in Example 2
(`GradientIdeals4.tex:941`): along `γ(t) = (-t, t^2)` for `t ∈ (0, 1)`, `γ(t) ∈ S(g)` and
`f(γ(t)) = -t - 5t^2 < 0 = f(0, 0)`. -/
theorem ex2_origin_not_isLocalMinOn :
    ¬ IsLocalMinOn (fun x ↦ eval x ex2F) (basicSemialgebraicSet ex2G) 0 := by
  intro hmin
  let γ : ℝ → (Fin 2 → ℝ) := fun t ↦ ![-t, t ^ 2]
  have hcont : ContinuousAt γ 0 := by
    refine continuousAt_pi.2 fun i ↦ ?_
    fin_cases i
    · exact continuousAt_id.neg
    · exact continuousAt_id.pow 2
  have hγ0 : γ 0 = 0 := by
    ext i
    fin_cases i <;> simp [γ]
  have hpos : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), (0 : ℝ) < t := self_mem_nhdsWithin
  have hlt1 : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), t < 1 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
  have hev_mem :
      ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), γ t ∈ basicSemialgebraicSet ex2G := by
    filter_upwards [hpos, hlt1] with t ht0 ht1
    rw [mem_basicSemialgebraicSet_iff]
    intro j
    fin_cases j <;> simp [ex2G, γ, abs_of_pos ht0] <;> nlinarith
  have hten :
      Filter.Tendsto γ (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (basicSemialgebraicSet ex2G)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [hγ0] using hcont.tendsto.mono_left nhdsWithin_le_nhds) hev_mem
  have hle : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), eval 0 ex2F ≤ eval (γ t) ex2F :=
    hten.eventually hmin
  have hlt : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), eval (γ t) ex2F < eval 0 ex2F := by
    filter_upwards [hpos] with t ht
    simp only [ex2F, γ, map_sub, eval_X, map_mul, eval_ofNat, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.zero_apply, mul_zero, sub_self]
    nlinarith
  obtain ⟨t, h1, h2⟩ := (hle.and hlt).exists
  exact absurd h1 (not_le_of_gt h2)

/-- The feasible critical point set `S(g) ∩ C(g)` in Example 2 is `{0}`. -/
theorem ex2_feasible_critical_eq : basicSemialgebraicSet ex2G ∩ criticalSet ex2G = {0} := by
  ext x
  simp only [mem_inter_iff, mem_basicSemialgebraicSet_iff,
    mem_criticalSet_iff_exists_mulVec_eq_zero, mem_singleton_iff]
  constructor
  · rintro ⟨hxS, lam, hne, hgrad, hcomp⟩
    have h0 : 0 ≤ x 0 ^ 2 - x 1 := by simpa [ex2G] using hxS 0
    have h1 : 0 ≤ -x 0 ^ 2 + 4 * x 1 := by simpa [ex2G] using hxS 1
    have r0 : 2 * x 0 * lam 0 + -(2 * x 0 * lam 1) = 0 := by
      have := hgrad 0
      simpa [ex2G, Fin.sum_univ_three] using this
    have r1 : -lam 0 + 4 * lam 1 + -lam 2 = 0 := by
      have := hgrad 1
      simpa [ex2G, Fin.sum_univ_three] using this
    have c0 : lam 0 * (x 0 ^ 2 - x 1) = 0 := by
      have := hcomp 0
      simpa [ex2G, mul_comm] using this
    have c1 : lam 1 * (-x 0 ^ 2 + 4 * x 1) = 0 := by
      have := hcomp 1
      simpa [ex2G, mul_comm] using this
    have c2 : lam 2 * (-x 1 + 1) = 0 := by
      have := hcomp 2
      simpa [ex2G, mul_comm] using this
    rcases mul_eq_zero.1 c2 with hlam2 | hx1_eq
    · have hlam0_eq : lam 0 = 4 * lam 1 := by linarith
      have hlam1_ne : lam 1 ≠ 0 := by
        intro hlam1
        apply hne
        funext j
        fin_cases j <;> simp [hlam0_eq, hlam1, hlam2]
      have hg0 : x 0 ^ 2 - x 1 = 0 :=
        (mul_eq_zero.1 c0).resolve_left (by simp [hlam0_eq, hlam1_ne])
      have hg1 : -x 0 ^ 2 + 4 * x 1 = 0 := (mul_eq_zero.1 c1).resolve_left hlam1_ne
      have hx1 : x 1 = 0 := by linarith
      have hx0 : x 0 = 0 := by nlinarith
      funext i
      fin_cases i <;> simp [hx0, hx1]
    · exfalso
      have hx1 : x 1 = 1 := by linarith
      have hx0_ne : x 0 ≠ 0 := by
        intro hx0
        rw [hx0, hx1] at h0
        norm_num at h0
      have hlam0_eq : lam 0 = lam 1 := by
        have hfac : 2 * x 0 * (lam 0 - lam 1) = 0 := by linarith
        have hsub : lam 0 - lam 1 = 0 :=
          (mul_eq_zero.1 hfac).resolve_left (mul_ne_zero two_ne_zero hx0_ne)
        linarith
      have hlam0 : lam 0 = 0 := by
        have hsum : 3 * lam 0 = 0 := by
          have c0' : lam 0 * (x 0 ^ 2 - 1) = 0 := by simpa [hx1] using c0
          have c1' : lam 0 * (-x 0 ^ 2 + 4) = 0 := by simpa [hx1, hlam0_eq] using c1
          linarith
        linarith
      have hlam1 : lam 1 = 0 := hlam0_eq.symm.trans hlam0
      have hlam2 : lam 2 = 0 := by linarith
      apply hne
      funext j
      fin_cases j <;> simp [hlam0, hlam1, hlam2]
  · rintro rfl
    refine ⟨fun j ↦ ?_, ![4, 1, 0], ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases j <;> simp [ex2G]
    · intro h0
      have := congrFun h0 1
      norm_num at this
    · fin_cases i <;> simp [ex2G, Fin.sum_univ_three]
    · fin_cases j <;> simp [ex2G]

/-- The critical value set `f(S(g) ∩ C(g))` in Example 2 is `{0}` (hence zero-dimensional). -/
theorem ex2_image_feasible_critical_eq :
    (fun x ↦ eval x ex2F) '' (basicSemialgebraicSet ex2G ∩ criticalSet ex2G) = {0} := by
  rw [ex2_feasible_critical_eq, image_singleton]
  simp [ex2F]

/-- Applying Theorem 2 (`algDimSemi_polySing_eq_dim_image_feasible_criticalSet`) to Example 2
computes `dim(f(S(g) ∩ C(g))) = 0`. -/
theorem ex2_algDimSemi_polySing :
    algDimSemi (rename finSumFinEquiv (liftX ex2F))
      (fun j ↦ rename finSumFinEquiv (liftX (ex2G j)))
      (rename finSumFinEquiv '' polySing ex2G) = 0 := by
  rw [algDimSemi_polySing_eq_dim_image_feasible_criticalSet, ex2_image_feasible_critical_eq,
    realSetDim_def, image_singleton]
  exact TauCeti.semialgebraicDim_eq_of_isOpenEmbedding (singleton_nonempty _)
    (Homeomorph.homeomorphOfUnique _ (Fin 0 → ℝ)).isOpenEmbedding

/-- Applying Theorem 1 (`algDimSemiOpt_polyKKT_eq_popOptimalValue`) to Example 2 with `h_KKT`
recovers the exact optimal value `f^* = -7`. -/
theorem ex2_algDimSemiOpt_polyKKT :
    algDimSemiOpt (rename finSumFinEquiv (liftX ex2F))
      (fun j ↦ rename finSumFinEquiv (liftX (ex2G j)))
      (rename finSumFinEquiv '' polyKKT ex2F ex2G) = (-7 : ℝ) := by
  rw [algDimSemiOpt_polyKKT_eq_popOptimalValue
    ⟨![-2, 1], ex2_isOptimalSolution, ex2_satisfiesKKT_opt⟩, ex2_popOptimalValue]

/-- Applying Theorem 1 (`algDimSemiOpt_polyKKTPlus_eq_popOptimalValue`) to Example 2 with `h_KKT^+`
recovers the exact optimal value `f^* = -7`. -/
theorem ex2_algDimSemiOpt_polyKKTPlus :
    algDimSemiOpt (rename finSumFinEquiv (liftX ex2F))
      (fun j ↦ rename finSumFinEquiv (liftX (ex2G j)))
      (rename finSumFinEquiv '' polyKKTPlus ex2F ex2G) = (-7 : ℝ) := by
  rw [algDimSemiOpt_polyKKTPlus_eq_popOptimalValue
    ⟨![-2, 1], ex2_isOptimalSolution, ex2_satisfiesKKT_opt⟩, ex2_popOptimalValue]

/-! ### 3. Example 3 (Section 5.2, `exam:MPCC`) -/

/-- Objective polynomial `f(x_1, x_2) = x_1 + x_2` for Example 3 (`n = 2, m = 5`). -/
noncomputable def ex3F : MvPolynomial (Fin 2) ℝ :=
  X 0 + X 1

/-- Constraint polynomials `g = (x_1, x_2, -2 x_1^2 - x_2^2 + 3, -x_1^2 - 4 x_2^2 + 5,
-(x_1^2(-2 x_1^2 - x_2^2 + 3) + x_2^2(-x_1^2 - 4 x_2^2 + 5)))` for Example 3 (`n = 2, m = 5`). -/
noncomputable def ex3G : Fin 5 → MvPolynomial (Fin 2) ℝ :=
  ![X 0,
    X 1,
    -2 * X 0 ^ 2 - X 1 ^ 2 + 3,
    -X 0 ^ 2 - 4 * X 1 ^ 2 + 5,
    -(X 0 ^ 2 * (-2 * X 0 ^ 2 - X 1 ^ 2 + 3) + X 1 ^ 2 * (-X 0 ^ 2 - 4 * X 1 ^ 2 + 5))]

/-- `(0, 0)` is a global optimal solution of Example 3. -/
theorem ex3_isOptimalSolution : IsOptimalSolution ex3F ex3G 0 := by
  rw [isOptimalSolution_iff, mem_basicSemialgebraicSet_iff]
  refine ⟨fun j ↦ ?_, fun x hx ↦ ?_⟩
  · fin_cases j <;> simp [ex3G]
  · rw [mem_basicSemialgebraicSet_iff] at hx
    have h0 : 0 ≤ x 0 := by simpa [ex3G] using hx 0
    have h1 : 0 ≤ x 1 := by simpa [ex3G] using hx 1
    simp only [ex3F, eval_add, eval_X, Pi.zero_apply, add_zero]
    linarith

/-- The global optimal value of Example 3 is `f^* = 0`. -/
theorem ex3_popOptimalValue : popOptimalValue ex3F ex3G = (0 : ℝ) := by
  rw [ex3_isOptimalSolution.popOptimalValue_eq]
  simp [ex3F]

private lemma eq_of_sq_eq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hsq : a ^ 2 = b ^ 2) :
    a = b := by
  nlinarith

private lemma ex3_feasible_finite : (basicSemialgebraicSet ex3G).Finite := by
  let S : Set (ℝ × ℝ) :=
    {(0, 0), (0, Real.sqrt 5 / 2), (Real.sqrt (3 / 2), 0), (1, 1)}
  have hS : S.Finite :=
    (((Set.finite_singleton _).insert _).insert _).insert _
  have hinj : Function.Injective (fun x : Fin 2 → ℝ ↦ (x 0, x 1)) := by
    intro x y h
    obtain ⟨h0, h1⟩ := Prod.mk.inj h
    funext i
    fin_cases i <;> simp [h0, h1]
  refine (hS.preimage hinj.injOn).subset ?_
  intro x hx
  rw [mem_basicSemialgebraicSet_iff] at hx
  have h0 : 0 ≤ x 0 := by simpa [ex3G] using hx 0
  have h1 : 0 ≤ x 1 := by simpa [ex3G] using hx 1
  have h2 : 0 ≤ -2 * x 0 ^ 2 - x 1 ^ 2 + 3 := by simpa [ex3G] using hx 2
  have h3 : 0 ≤ -x 0 ^ 2 - 4 * x 1 ^ 2 + 5 := by simpa [ex3G] using hx 3
  have h4 : 0 ≤ -(x 0 ^ 2 * (-2 * x 0 ^ 2 - x 1 ^ 2 + 3) +
      x 1 ^ 2 * (-x 0 ^ 2 - 4 * x 1 ^ 2 + 5)) := by
    simpa [ex3G] using hx 4
  have hp1 : 0 ≤ x 0 ^ 2 * (-2 * x 0 ^ 2 - x 1 ^ 2 + 3) := mul_nonneg (sq_nonneg _) h2
  have hp2 : 0 ≤ x 1 ^ 2 * (-x 0 ^ 2 - 4 * x 1 ^ 2 + 5) := mul_nonneg (sq_nonneg _) h3
  have hc1 : x 0 ^ 2 * (-2 * x 0 ^ 2 - x 1 ^ 2 + 3) = 0 := by linarith
  have hc2 : x 1 ^ 2 * (-x 0 ^ 2 - 4 * x 1 ^ 2 + 5) = 0 := by linarith
  simp only [S, mem_preimage, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
  rcases mul_eq_zero.1 hc1 with hx0_sq | heq1
  · have hx0 : x 0 = 0 := sq_eq_zero_iff.1 hx0_sq
    rcases mul_eq_zero.1 hc2 with hx1_sq | heq2
    · exact Or.inl ⟨hx0, sq_eq_zero_iff.1 hx1_sq⟩
    · refine Or.inr (Or.inl ⟨hx0, eq_of_sq_eq_of_nonneg h1
        (div_nonneg (Real.sqrt_nonneg _) (by norm_num)) ?_⟩)
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
      linarith
  · rcases mul_eq_zero.1 hc2 with hx1_sq | heq2
    · have hx1 : x 1 = 0 := sq_eq_zero_iff.1 hx1_sq
      refine Or.inr (Or.inr (Or.inl ⟨eq_of_sq_eq_of_nonneg h0 (Real.sqrt_nonneg _) ?_, hx1⟩))
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      linarith
    · refine Or.inr (Or.inr (Or.inr ⟨eq_of_sq_eq_of_nonneg h0 zero_le_one ?_,
        eq_of_sq_eq_of_nonneg h1 zero_le_one ?_⟩)) <;> linarith

/-- Applying Theorem 1 (`algDimSemiOpt_polyFJ_eq_popOptimalValue`) to Example 3 with `h_FJ`
recovers the exact optimal value `f^* = 0`. -/
theorem ex3_algDimSemiOpt_polyFJ :
    algDimSemiOpt (rename finSumFinEquiv (liftX ex3F))
      (fun j ↦ rename finSumFinEquiv (liftX (ex3G j)))
      (rename finSumFinEquiv '' polyFJ ex3F ex3G) = (0 : ℝ) := by
  have hcrit :
      ((fun x ↦ eval x ex3F) '' (basicSemialgebraicSet ex3G ∩ criticalSet ex3G)).Finite :=
    (ex3_feasible_finite.inter_of_left _).image _
  rw [algDimSemiOpt_polyFJ_eq_popOptimalValue ⟨0, ex3_isOptimalSolution⟩ hcrit,
    ex3_popOptimalValue]

/-! ### 4. Remark 8: Valid Inclusion and Counterexample to the Reverse Inclusion -/

/-- Repaired inclusion for Remark 8: when Step 1 of Algorithm 1 sets `\check h := (h, x_{n+1} - f)`
without taking the real radical, the Zariski closure `Z(f(V(h)))` is contained in the zero locus of
the eliminated univariate ideal `I(\check h) ∩ ℝ[x_{n+1}]`. -/
theorem remark8_repaired_inclusion {n : ℕ} (h : Set (MvPolynomial (Fin n) ℝ))
    (f : MvPolynomial (Fin n) ℝ) :
    let checkIdeal : Ideal (MvPolynomial (Fin n ⊕ Unit) ℝ) :=
      Ideal.span (rename Sum.inl '' h ∪ {X (Sum.inr ()) - rename Sum.inl f})
    zariskiClosure ℝ ((fun x (_ : Unit) ↦ eval x f) ''
      (zeroLocus ℝ (Ideal.span h) : Set (Fin n → ℝ))) ⊆
      (zeroLocus ℝ (checkIdeal.comap (rename Sum.inr)) : Set (Unit → ℝ)) := by
  intro checkIdeal y hy q hq
  rw [Ideal.mem_comap] at hq
  refine mem_zariskiClosure_iff.1 hy q ?_
  rintro _ ⟨x, hx, rfl⟩
  let z : Fin n ⊕ Unit → ℝ := Sum.elim x (fun _ ↦ eval x f)
  have hz : z ∈ zeroLocus ℝ checkIdeal := by
    rw [zeroLocus_span]
    rintro p (⟨g, hg, rfl⟩ | rfl)
    · rw [zeroLocus_span] at hx
      have hgx : aeval x g = 0 := hx g hg
      simpa [z, aeval_rename, Function.comp_def] using hgx
    · simp only [map_sub, aeval_X, aeval_rename]
      simp [z, Function.comp_def]
  have hzq : aeval z (rename Sum.inr q) = 0 := hz (rename Sum.inr q) hq
  simpa [z, aeval_rename, Function.comp_def] using hzq

/-- Counterexample refuting the inclusion `V(\hat h) \subset Z(f(V(h)))` stated in Remark 8: for
`n = 2`, `h = {x_1^2 + x_2^2}`, and `f = x_1`, we have `V(h) = {(0, 0)}` and `Z(f(V(h))) = {0}`,
whereas `I(h, x_3 - f) ∩ ℝ[x_3] = (0)`, so `V(\hat h) = ℝ ⊈ {0}`. -/
theorem remark8_counterexample :
    let h : Set (MvPolynomial (Fin 2) ℝ) := {X 0 ^ 2 + X 1 ^ 2}
    let f : MvPolynomial (Fin 2) ℝ := X 0
    let checkIdeal : Ideal (MvPolynomial (Fin 2 ⊕ Unit) ℝ) :=
      Ideal.span (rename Sum.inl '' h ∪ {X (Sum.inr ()) - rename Sum.inl f})
    (zeroLocus ℝ (Ideal.span h) : Set (Fin 2 → ℝ)) = {0} ∧
    zariskiClosure ℝ ((fun x (_ : Unit) ↦ eval x f) ''
      (zeroLocus ℝ (Ideal.span h) : Set (Fin 2 → ℝ))) = {0} ∧
    checkIdeal.comap (rename Sum.inr) = ⊥ ∧
    ¬ ((zeroLocus ℝ (checkIdeal.comap (rename Sum.inr)) : Set (Unit → ℝ)) ⊆
      zariskiClosure ℝ ((fun x (_ : Unit) ↦ eval x f) ''
        (zeroLocus ℝ (Ideal.span h) : Set (Fin 2 → ℝ)))) := by
  intro h f checkIdeal
  have hV : (zeroLocus ℝ (Ideal.span h) : Set (Fin 2 → ℝ)) = {0} := by
    ext x
    rw [zeroLocus_span]
    simp only [h, mem_singleton_iff, mem_ofPred_eq]
    constructor
    · intro hx
      have hxsq : x 0 ^ 2 + x 1 ^ 2 = 0 := by simpa using hx _ rfl
      have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      funext i
      fin_cases i <;> simp [hx0, hx1]
    · rintro rfl
      simp
  have hZ : zariskiClosure ℝ ((fun x (_ : Unit) ↦ eval x f) ''
      (zeroLocus ℝ (Ideal.span h) : Set (Fin 2 → ℝ))) = {0} := by
    rw [hV, image_singleton]
    have h0 : (fun (_ : Unit) ↦ eval (0 : Fin 2 → ℝ) f) = (0 : Unit → ℝ) := by
      ext u; simp [f]
    rw [h0]
    ext y
    rw [mem_zariskiClosure_iff, mem_singleton_iff]
    constructor
    · intro hy
      have hy0 : y () = 0 := by
        simpa using hy (X ()) (by rintro _ ⟨w, rfl, rfl⟩; simp)
      funext u
      cases u
      exact hy0
    · rintro rfl p hp
      exact hp 0 (mem_singleton 0)
  have hbot : checkIdeal.comap (rename Sum.inr) = ⊥ := by
    rw [eq_bot_iff]
    intro q hq
    rw [Ideal.mem_comap] at hq
    rw [Ideal.mem_bot]
    have hvanC : ∀ t : ℂ, aeval (fun _ : Unit ↦ t) q = 0 := by
      intro t
      let pt : Fin 2 ⊕ Unit → ℂ := fun s ↦ match s with
        | Sum.inl 0 => t
        | Sum.inl 1 => Complex.I * t
        | Sum.inr () => t
      have hgen : ∀ p ∈ rename Sum.inl '' h ∪ {X (Sum.inr ()) - rename Sum.inl f},
          aeval pt p = 0 := by
        rintro p (⟨g, hg, rfl⟩ | rfl)
        · rw [mem_singleton_iff] at hg
          subst hg
          simp only [aeval_rename, map_add, map_pow, aeval_X, Function.comp_def, pt, mul_pow,
            Complex.I_sq]
          ring
        · simp [f, pt]
      have hmem : aeval pt (rename Sum.inr q) = 0 := by
        have hle : checkIdeal ≤ RingHom.ker (aeval pt).toRingHom := Ideal.span_le.2 hgen
        exact hle hq
      simpa [aeval_rename, Function.comp_def, pt] using hmem
    have hmap : MvPolynomial.map (algebraMap ℝ ℂ) q = 0 := by
      apply MvPolynomial.funext
      intro z
      have hz : z = fun _ : Unit ↦ z () := by
        funext u; cases u; rfl
      rw [hz, eval_map, ← aeval_def]
      exact hvanC (z ())
    exact MvPolynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
      (by simpa using hmap)
  refine ⟨hV, hZ, hbot, ?_⟩
  rw [hZ, hbot, zeroLocus_bot, Set.top_eq_univ]
  intro hsub
  have h1 : (fun _ : Unit ↦ (1 : ℝ)) ∈ ({0} : Set (Unit → ℝ)) := hsub (mem_univ _)
  have := congrFun (mem_singleton_iff.1 h1) ()
  norm_num at this

end Papers.arxiv_2206_02643
