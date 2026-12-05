module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvise Sommariva, Marco Vianello,
   "TetraFreeQ: tetrahedra-free quadrature on polyhedral elements", arXiv:2211.16620 (v1),
   https://arxiv.org/abs/2211.16620. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ChebyshevIntegral
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.MvPolynomial.PolynomialSpace
public import TauCeti.RingTheory.MvPolynomial.Finrank

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Chebyshev Product Basis, Moments, and Trivariate Polynomial Antiderivatives

Formalizes the polynomial dimension identity Eq. `(dim)`, the scaled Chebyshev product basis
Eq. `(mc0)`, the corrected scaled Chebyshev antiderivative Eq. `(mc5)`, and the trivariate
polynomial antiderivative $f_\alpha$ used in the polyhedral moment-reduction step of *TetraFreeQ*
(`arXiv:2211.16620v1`, Sections 1 and 2.1), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2211.16620».finrank_restrictTotalDegree_fin_three`: exact dimension identity
  `Module.finrank ℝ (restrictTotalDegree (Fin 3) ℝ n) = (n + 1) * (n + 2) * (n + 3) / 6`
  and `Papers.«arxiv-2211.16620».finrank_polynomialsDegLE_fin_three`.
* `Papers.«arxiv-2211.16620».scaledChebyshevPoly`,
  `Papers.«arxiv-2211.16620».scaledChebyshevPoly_eval`,
  `Papers.«arxiv-2211.16620».natDegree_scaledChebyshevPoly_le`,
  `Papers.«arxiv-2211.16620».natDegree_scaledChebyshevPoly`.
* `Papers.«arxiv-2211.16620».prodChebyshevPoly`,
  `Papers.«arxiv-2211.16620».prodChebyshevPoly_mem_restrictTotalDegree`,
  `Papers.«arxiv-2211.16620».linearIndependent_prodChebyshevPoly`,
  `Papers.«arxiv-2211.16620».linearIndependent_prodChebyshevPoly_degLE`,
  `Papers.«arxiv-2211.16620».span_prodChebyshevPoly_eq_restrictTotalDegree`.
* `Papers.«arxiv-2211.16620».scaledChebyshevAntideriv`,
  `Papers.«arxiv-2211.16620».natDegree_scaledChebyshevAntideriv_le`,
  `Papers.«arxiv-2211.16620».derivative_scaledChebyshevAntideriv`,
  `Papers.«arxiv-2211.16620».hasDerivAt_eval_scaledChebyshevAntideriv`.
* `Papers.«arxiv-2211.16620».prodChebyshevAntideriv`,
  `Papers.«arxiv-2211.16620».totalDegree_prodChebyshevAntideriv_le`,
  `Papers.«arxiv-2211.16620».hasDerivAt_eval_prodChebyshevAntideriv_x`,
  `Papers.«arxiv-2211.16620».fderiv_eval_prodChebyshevAntideriv_e0`.

## Source correspondence

`polyhedra_APNUM.tex` (`arXiv:2211.16620v1`):
* Eq. `(dim)` (Section 1): `finrank_restrictTotalDegree_fin_three`.
* Eq. `(mc0)` (Section 2.1): `scaledChebyshevPoly`, `prodChebyshevPoly`,
  `linearIndependent_prodChebyshevPoly`, `span_prodChebyshevPoly_eq_restrictTotalDegree`.
* Eq. `(mc5)` (Section 2.1, sharp repaired prefactor `(b - a) / 4` for `m ≥ 2`):
  `scaledChebyshevAntideriv`, `derivative_scaledChebyshevAntideriv`,
  `natDegree_scaledChebyshevAntideriv_le`, `hasDerivAt_eval_scaledChebyshevAntideriv`.
* Function $f_\alpha$ prior to Eq. `(mc6)` (Section 2.1): `prodChebyshevAntideriv`,
  `totalDegree_prodChebyshevAntideriv_le`, `fderiv_eval_prodChebyshevAntideriv_e0`.

## Formalization notes

See `Papers/arxiv-2211.16620/README.md` (`## Formalization Notes`) and
`Papers/arxiv-2211.16620/Errata.lean` for the missing constant term in Eq. `(mc3)`
(`m = 3, x = 0`) and the reciprocal substitution factor in lines 261–270 (preceding Eq. `(mc5)`)
(`[a, b] = [0, 1], m = 2, x = 1`), where `(b - a) / 4` replaces `1 / (b - a)`.
-/

@[expose] public section

namespace Papers.arxiv_2211_16620

open MvPolynomial Polynomial
open scoped Polynomial

/-! ### Dimension identity Eq. `(dim)` for trivariate polynomials -/

section Dimension

/-- Exact dimension formula Eq. `(dim)` for the space of trivariate real polynomials of total
degree at most `n`: `dim (ℝ[X₀, X₁, X₂]_{≤ n}) = (n + 1)(n + 2)(n + 3) / 6`. -/
theorem finrank_restrictTotalDegree_fin_three (n : ℕ) :
    Module.finrank ℝ (restrictTotalDegree (Fin 3) ℝ n) = (n + 1) * (n + 2) * (n + 3) / 6 := by
  rw [TauCeti.finrank_restrictTotalDegree (Fin 3) ℝ n, Fintype.card_fin]
  have hchoose := Nat.descFactorial_eq_factorial_mul_choose (n + 3) 3
  have hdesc : (n + 3).descFactorial 3 = (n + 1) * (n + 2) * (n + 3) := by
    simp [Nat.descFactorial_succ, mul_comm, mul_assoc]
  rw [hdesc, show Nat.factorial 3 = 6 by decide] at hchoose
  omega

/-- The real polynomial function space `TauCeti.polynomialsDegLE (Fin 3) n` on
`EuclideanSpace ℝ (Fin 3)` has dimension `(n + 1)(n + 2)(n + 3) / 6`. -/
theorem finrank_polynomialsDegLE_fin_three (n : ℕ) :
    Module.finrank ℝ (TauCeti.polynomialsDegLE (Fin 3) n) =
      (n + 1) * (n + 2) * (n + 3) / 6 := by
  rw [TauCeti.finrank_polynomialsDegLE, Fintype.card_fin]
  have hchoose := Nat.descFactorial_eq_factorial_mul_choose (n + 3) 3
  have hdesc : (n + 3).descFactorial 3 = (n + 1) * (n + 2) * (n + 3) := by
    simp [Nat.descFactorial_succ, mul_comm, mul_assoc]
  rw [hdesc, show Nat.factorial 3 = 6 by decide] at hchoose
  omega

end Dimension

/-! ### Scaled Chebyshev polynomials Eq. `(mc0)` and product basis -/

section ScaledChebyshev

/-- The affine rescaling polynomial mapping `[a, b]` to `[-1, 1]`,
`t ↦ (2 / (b - a)) * (t - (a + b) / 2)`. -/
noncomputable def intervalRescalePoly (a b : ℝ) : ℝ[X] :=
  Polynomial.C (2 / (b - a)) * (Polynomial.X - Polynomial.C ((a + b) / 2))

lemma intervalRescalePoly_def (a b : ℝ) :
    intervalRescalePoly a b =
      Polynomial.C (2 / (b - a)) * (Polynomial.X - Polynomial.C ((a + b) / 2)) := rfl

@[simp, grind =]
lemma eval_intervalRescalePoly (a b t : ℝ) :
    (intervalRescalePoly a b).eval t = (2 / (b - a)) * (t - (a + b) / 2) := by
  simp [intervalRescalePoly_def]

lemma natDegree_intervalRescalePoly {a b : ℝ} (hab : a ≠ b) :
    (intervalRescalePoly a b).natDegree = 1 := by
  have hc : (2 / (b - a)) ≠ 0 := div_ne_zero two_ne_zero (sub_ne_zero.mpr hab.symm)
  rw [intervalRescalePoly_def, Polynomial.natDegree_C_mul hc, Polynomial.natDegree_X_sub_C]

lemma derivative_intervalRescalePoly (a b : ℝ) :
    (intervalRescalePoly a b).derivative = Polynomial.C (2 / (b - a)) := by
  simp [intervalRescalePoly_def]

/-- Inverse affine rescaling polynomial sending `s ∈ [-1, 1]` back to `t ∈ [a, b]`:
`s ↦ ((b - a) / 2) * s + (a + b) / 2`. -/
noncomputable def intervalUnscalePoly (a b : ℝ) : ℝ[X] :=
  Polynomial.C ((b - a) / 2) * Polynomial.X + Polynomial.C ((a + b) / 2)

lemma intervalRescalePoly_comp_unscale {a b : ℝ} (hab : a ≠ b) :
    (intervalRescalePoly a b).comp (intervalUnscalePoly a b) = Polynomial.X := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  apply Polynomial.funext
  intro s
  simp only [Polynomial.eval_comp, eval_intervalRescalePoly, intervalUnscalePoly,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  field_simp [hba]
  ring

private lemma natDegree_T_le_nat (m : ℕ) : (Polynomial.Chebyshev.T ℝ m).natDegree ≤ m := by
  simp [Polynomial.Chebyshev.natDegree_T]

private lemma natDegree_T_eq_nat (m : ℕ) : (Polynomial.Chebyshev.T ℝ m).natDegree = m := by
  simp [Polynomial.Chebyshev.natDegree_T]

/-- The scaled first-kind Chebyshev polynomial $\tilde{T}_m^{(a,b)}$ on `[a, b]` from Eq. `(mc0)`:
`T̃_m^{(a,b)}(t) := T_m((2 / (b - a)) * (t - (a + b) / 2))`. -/
noncomputable def scaledChebyshevPoly (a b : ℝ) (m : ℕ) : ℝ[X] :=
  (Polynomial.Chebyshev.T ℝ m).comp (intervalRescalePoly a b)

theorem scaledChebyshevPoly_def (a b : ℝ) (m : ℕ) :
    scaledChebyshevPoly a b m = (Polynomial.Chebyshev.T ℝ m).comp (intervalRescalePoly a b) := rfl

@[simp, grind =]
theorem scaledChebyshevPoly_eval (a b : ℝ) (m : ℕ) (t : ℝ) :
    (scaledChebyshevPoly a b m).eval t =
      (Polynomial.Chebyshev.T ℝ m).eval ((2 / (b - a)) * (t - (a + b) / 2)) := by
  simp [scaledChebyshevPoly_def]

@[simp, grind =]
theorem scaledChebyshevPoly_zero (a b : ℝ) : scaledChebyshevPoly a b 0 = 1 := by
  simp [scaledChebyshevPoly_def]

@[simp, grind =]
theorem scaledChebyshevPoly_one (a b : ℝ) :
    scaledChebyshevPoly a b 1 = intervalRescalePoly a b := by
  simp [scaledChebyshevPoly_def]

theorem natDegree_scaledChebyshevPoly_le (a b : ℝ) (m : ℕ) :
    (scaledChebyshevPoly a b m).natDegree ≤ m := by
  rw [scaledChebyshevPoly_def]
  have h1 : (intervalRescalePoly a b).natDegree ≤ 1 := by
    rw [intervalRescalePoly_def]
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_sub_le _ _).trans (by simp))
  exact Polynomial.natDegree_comp_le.trans
    ((Nat.mul_le_mul (natDegree_T_le_nat m) h1).trans (by simp))

theorem natDegree_scaledChebyshevPoly {a b : ℝ} (hab : a ≠ b) (m : ℕ) :
    (scaledChebyshevPoly a b m).natDegree = m := by
  rw [scaledChebyshevPoly_def, Polynomial.natDegree_comp,
    natDegree_T_eq_nat m, natDegree_intervalRescalePoly hab, mul_one]

theorem scaledChebyshevPoly_ne_zero {a b : ℝ} (hab : a ≠ b) (m : ℕ) :
    scaledChebyshevPoly a b m ≠ 0 := by
  intro h0
  have hcomp := congrArg (fun p : ℝ[X] ↦ p.comp (intervalUnscalePoly a b)) h0
  rw [scaledChebyshevPoly_def, Polynomial.comp_assoc, intervalRescalePoly_comp_unscale hab,
    Polynomial.comp_X, Polynomial.zero_comp] at hcomp
  have hval := congrArg (fun p : ℝ[X] ↦ p.eval 1) hcomp
  rw [Polynomial.Chebyshev.T_eval_one, Polynomial.eval_zero] at hval
  exact one_ne_zero hval

theorem coeff_scaledChebyshevPoly_top_ne_zero {a b : ℝ} (hab : a ≠ b) (m : ℕ) :
    (scaledChebyshevPoly a b m).coeff m ≠ 0 := by
  have hdeg := natDegree_scaledChebyshevPoly hab m
  have hne := Polynomial.leadingCoeff_ne_zero.mpr (scaledChebyshevPoly_ne_zero hab m)
  simpa [Polynomial.leadingCoeff, hdeg] using hne

/-- Bounded-degree multi-indices `α : Fin 3 → ℕ` with `α 0 + α 1 + α 2 ≤ n`. -/
abbrev MultiIndex3 (n : ℕ) : Type :=
  {α : Fin 3 → ℕ // α 0 + α 1 + α 2 ≤ n}

/-- Embed a univariate polynomial `p : ℝ[X]` into `MvPolynomial (Fin 3) ℝ` as `p(X_i)`. -/
noncomputable def polyInVar (i : Fin 3) (p : ℝ[X]) : MvPolynomial (Fin 3) ℝ :=
  Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin 3) ℝ) p

lemma polyInVar_def (i : Fin 3) (p : ℝ[X]) :
    polyInVar i p = Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin 3) ℝ) p := rfl

@[simp, grind =]
lemma eval_polyInVar (i : Fin 3) (p : ℝ[X]) (x : Fin 3 → ℝ) :
    MvPolynomial.eval x (polyInVar i p) = p.eval (x i) := by
  rw [polyInVar_def, Polynomial.aeval_def, Polynomial.eval_eq_sum_range,
    Polynomial.eval₂_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [MvPolynomial.eval_X]

/-- Product Chebyshev polynomial Eq. `(mc0)` on `Fin 3` relative to
`[a₀, b₀] × [a₁, b₁] × [a₂, b₂]`:
`(x₀, x₁, x₂) ↦ T̃_{α₀}^{(a₀,b₀)}(x₀) * T̃_{α₁}^{(a₁,b₁)}(x₁) * T̃_{α₂}^{(a₂,b₂)}(x₂)`. -/
noncomputable def prodChebyshevPoly (a b : Fin 3 → ℝ) (α : Fin 3 → ℕ) : MvPolynomial (Fin 3) ℝ :=
  ∏ i : Fin 3, polyInVar i (scaledChebyshevPoly (a i) (b i) (α i))

theorem prodChebyshevPoly_def (a b : Fin 3 → ℝ) (α : Fin 3 → ℕ) :
    prodChebyshevPoly a b α =
      ∏ i : Fin 3, polyInVar i (scaledChebyshevPoly (a i) (b i) (α i)) := rfl

@[simp, grind =]
theorem eval_prodChebyshevPoly (a b : Fin 3 → ℝ) (α : Fin 3 → ℕ) (x : Fin 3 → ℝ) :
    MvPolynomial.eval x (prodChebyshevPoly a b α) =
      (scaledChebyshevPoly (a 0) (b 0) (α 0)).eval (x 0) *
        (scaledChebyshevPoly (a 1) (b 1) (α 1)).eval (x 1) *
        (scaledChebyshevPoly (a 2) (b 2) (α 2)).eval (x 2) := by
  rw [prodChebyshevPoly_def, map_prod, Fin.prod_univ_three,
    eval_polyInVar, eval_polyInVar, eval_polyInVar]

private lemma totalDegree_polyInVar_le (p : ℝ[X]) (i : Fin 3) :
    (polyInVar i p).totalDegree ≤ p.natDegree := by
  rw [polyInVar_def, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  refine Finset.sup_le fun k hk ↦ ?_
  have hk_le : k ≤ p.natDegree := by
    rw [Finset.mem_range] at hk
    by_cases hp0 : p = 0
    · rw [hp0, Polynomial.natDegree_zero] at hk ⊢; omega
    · omega
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hC : ((algebraMap ℝ (MvPolynomial (Fin 3) ℝ)) (p.coeff k)).totalDegree = 0 := by
    change (MvPolynomial.C (p.coeff k)).totalDegree = 0
    exact MvPolynomial.totalDegree_C _
  rw [hC, zero_add]
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  simpa [MvPolynomial.totalDegree_X] using hk_le

theorem totalDegree_prodChebyshevPoly_le (a b : Fin 3 → ℝ) (α : Fin 3 → ℕ) :
    (prodChebyshevPoly a b α).totalDegree ≤ α 0 + α 1 + α 2 := by
  rw [prodChebyshevPoly_def]
  refine (MvPolynomial.totalDegree_finsetProd Finset.univ _).trans ?_
  rw [Fin.sum_univ_three]
  exact add_le_add
    (add_le_add
      ((totalDegree_polyInVar_le _ 0).trans (natDegree_scaledChebyshevPoly_le _ _ _))
      ((totalDegree_polyInVar_le _ 1).trans (natDegree_scaledChebyshevPoly_le _ _ _)))
    ((totalDegree_polyInVar_le _ 2).trans (natDegree_scaledChebyshevPoly_le _ _ _))

theorem prodChebyshevPoly_mem_restrictTotalDegree {a b : Fin 3 → ℝ} {n : ℕ}
    (α : MultiIndex3 n) :
    prodChebyshevPoly a b α.1 ∈ restrictTotalDegree (Fin 3) ℝ n :=
  mem_restrictTotalDegree _ _ _ |>.mpr ((totalDegree_prodChebyshevPoly_le a b α.1).trans α.2)

private lemma polyInVar_eq_sum_range (p : ℝ[X]) (i : Fin 3) {m : ℕ} (hm : p.natDegree ≤ m) :
    polyInVar i p = ∑ k ∈ Finset.range (m + 1),
      MvPolynomial.C (p.coeff k) * (MvPolynomial.X i) ^ k := by
  rw [polyInVar_def, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
  have hlt : p.natDegree + 1 ≤ m + 1 := Nat.add_le_add_right hm 1
  refine Finset.sum_subset (Finset.range_mono hlt) fun k _ hnot ↦ ?_
  have hkgt : p.natDegree < k := by
    rw [Finset.mem_range, not_lt] at hnot
    exact hnot
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hkgt]
  simp

private lemma coeff_polyInVar_of_le (d : Fin 3 →₀ ℕ) (p : ℝ[X]) (i : Fin 3) {m : ℕ}
    (hm : p.natDegree ≤ m) :
    (polyInVar i p).coeff d =
      if d = Finsupp.single i (d i) ∧ d i ≤ m then p.coeff (d i) else 0 := by
  rw [polyInVar_eq_sum_range p i hm, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow]
  split_ifs with h
  · rcases h with ⟨hd, hdm⟩
    rw [Finset.sum_eq_single (d i)]
    · simp [hd.symm]
    · intro k _ hkne
      have hne : Finsupp.single i k ≠ d := by
        intro heq; apply hkne; simpa using congrArg (fun f : Fin 3 →₀ ℕ ↦ f i) heq
      simp [hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hdm)) hnot
  · refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases heq : d = Finsupp.single i k
    · subst heq
      have hsame : (Finsupp.single i k) i ≤ m := by
        simpa only [Finsupp.single_eq_same] using hk_le
      exact absurd ⟨by simp, hsame⟩ h
    · simp [Ne.symm heq]

private lemma coeff_polyInVar (d : Fin 3 →₀ ℕ) (p : ℝ[X]) (i : Fin 3) :
    (polyInVar i p).coeff d =
      if d = Finsupp.single i (d i) then p.coeff (d i) else 0 := by
  rw [coeff_polyInVar_of_le d p i le_rfl]
  split_ifs with h1 h2 h3
  · rfl
  · exact absurd h1.1 h2
  · exact (Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_not_ge fun hle ↦ h1 ⟨h3, hle⟩)).symm
  · rfl

private lemma coeff_prod_polyInVar (p₀ p₁ p₂ : ℝ[X]) (d : Fin 3 →₀ ℕ) :
    (polyInVar 0 p₀ * polyInVar 1 p₁ * polyInVar 2 p₂).coeff d =
      p₀.coeff (d 0) * p₁.coeff (d 1) * p₂.coeff (d 2) := by
  let d₀ : Fin 3 →₀ ℕ := Finsupp.single 0 (d 0)
  let d₁ : Fin 3 →₀ ℕ := Finsupp.single 1 (d 1)
  let d₂ : Fin 3 →₀ ℕ := Finsupp.single 2 (d 2)
  have hsum : (d₀ + d₁) + d₂ = d := by
    ext i; fin_cases i <;> simp [d₀, d₁, d₂]
  rw [MvPolynomial.coeff_mul]
  rw [Finset.sum_eq_single (d₀ + d₁, d₂)]
  · rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (d₀, d₁)]
    · rw [coeff_polyInVar d₀ p₀ 0, coeff_polyInVar d₁ p₁ 1, coeff_polyInVar d₂ p₂ 2]
      simp only [d₀, d₁, d₂, Finsupp.single_eq_same, ↓reduceIte]
    · rintro ⟨u₀, u₁⟩ huv hne
      rcases Finset.mem_antidiagonal.mp huv with h01
      rw [coeff_polyInVar u₀ p₀ 0, coeff_polyInVar u₁ p₁ 1]
      split_ifs with h0 h1
      · have hu0 : u₀ 0 = d 0 := by
          have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h01
          rw [Finsupp.add_apply, h1, Finsupp.single_eq_of_ne (by decide), add_zero] at this
          simpa [d₀, d₁] using this
        have hu1 : u₁ 1 = d 1 := by
          have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) h01
          rw [Finsupp.add_apply, h0, Finsupp.single_eq_of_ne (by decide), zero_add] at this
          simpa [d₀, d₁] using this
        exact absurd (Prod.ext (by rw [h0, hu0]) (by rw [h1, hu1])) hne
      · simp
      · simp
      · simp
    · intro hnot
      exfalso; apply hnot
      rw [Finset.mem_antidiagonal]
  · rintro ⟨u₀₁, u₂⟩ hu_mem hne
    rcases Finset.mem_antidiagonal.mp hu_mem with h12
    rw [coeff_polyInVar u₂ p₂ 2]
    split_ifs with h2
    · rw [MvPolynomial.coeff_mul]
      have hterm0 : ∀ y ∈ Finset.antidiagonal u₀₁,
          (polyInVar 0 p₀).coeff y.1 * (polyInVar 1 p₁).coeff y.2 = 0 := by
        rintro ⟨u₀, u₁⟩ hu01
        rcases Finset.mem_antidiagonal.mp hu01 with h01
        rw [coeff_polyInVar u₀ p₀ 0, coeff_polyInVar u₁ p₁ 1]
        split_ifs with h0 h1
        · exfalso
          have hu01_2 : u₀₁ 2 = 0 := by
            rw [← h01, Finsupp.add_apply, h0, h1,
              Finsupp.single_eq_of_ne (by decide), Finsupp.single_eq_of_ne (by decide), zero_add]
          have hu2_2 : u₂ 2 = d 2 := by
            have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) h12
            rwa [Finsupp.add_apply, hu01_2, zero_add] at this
          have hu2_eq : u₂ = d₂ := by rw [h2, hu2_2]
          have hu01_eq : u₀₁ = d₀ + d₁ := add_right_cancel (h12.trans (hu2_eq ▸ hsum.symm))
          exact hne (Prod.ext hu01_eq hu2_eq)
        · simp
        · simp
        · simp
      rw [Finset.sum_eq_zero hterm0, zero_mul]
    · simp
  · intro hnot
    exfalso; apply hnot
    rw [Finset.mem_antidiagonal]
    exact hsum

private lemma coeff_prodChebyshevPoly (a b : Fin 3 → ℝ) (α : Fin 3 → ℕ) (d : Fin 3 →₀ ℕ) :
    (prodChebyshevPoly a b α).coeff d =
      (scaledChebyshevPoly (a 0) (b 0) (α 0)).coeff (d 0) *
        (scaledChebyshevPoly (a 1) (b 1) (α 1)).coeff (d 1) *
        (scaledChebyshevPoly (a 2) (b 2) (α 2)).coeff (d 2) := by
  rw [prodChebyshevPoly_def, Fin.prod_univ_three]
  exact coeff_prod_polyInVar _ _ _ d

private lemma coeff_prodChebyshevPoly_eq_zero_of_exists_lt (a b : Fin 3 → ℝ)
    (α : Fin 3 → ℕ) (d : Fin 3 →₀ ℕ) (hgt : ∃ i : Fin 3, α i < d i) :
    (prodChebyshevPoly a b α).coeff d = 0 := by
  rw [coeff_prodChebyshevPoly]
  rcases hgt with ⟨i, hi⟩
  have hlt : (scaledChebyshevPoly (a i) (b i) (α i)).natDegree < d i :=
    lt_of_le_of_lt (natDegree_scaledChebyshevPoly_le (a i) (b i) (α i)) hi
  have h0 := Polynomial.coeff_eq_zero_of_natDegree_lt hlt
  fin_cases i <;> dsimp at h0
  · rw [h0, zero_mul, zero_mul]
  · rw [h0, mul_zero, zero_mul]
  · rw [h0, mul_zero]

private lemma coeff_prodChebyshevPoly_self (a b : Fin 3 → ℝ) (α : Fin 3 → ℕ) :
    (prodChebyshevPoly a b α).coeff (Finsupp.equivFunOnFinite.symm α) =
      ∏ i : Fin 3, (scaledChebyshevPoly (a i) (b i) (α i)).coeff (α i) := by
  rw [coeff_prodChebyshevPoly, Fin.prod_univ_three]
  rfl

private lemma coeff_prodChebyshevPoly_eq_zero_of_sum_eq_and_ne (a b : Fin 3 → ℝ)
    (α β : Fin 3 → ℕ) (hsum : β 0 + β 1 + β 2 = α 0 + α 1 + α 2) (hne : α ≠ β) :
    (prodChebyshevPoly a b α).coeff (Finsupp.equivFunOnFinite.symm β) = 0 := by
  apply coeff_prodChebyshevPoly_eq_zero_of_exists_lt
  by_contra hle; push Not at hle
  have hle0 : β 0 ≤ α 0 := hle 0
  have hle1 : β 1 ≤ α 1 := hle 1
  have hle2 : β 2 ≤ α 2 := hle 2
  apply hne
  ext i
  fin_cases i <;> dsimp <;> omega

/-- Linear independence of the scaled Chebyshev product polynomials `{prodChebyshevPoly a b α}`
over all `α : Fin 3 → ℕ` on any nondegenerate 3D box `[a₀, b₀] × [a₁, b₁] × [a₂, b₂]`. -/
theorem linearIndependent_prodChebyshevPoly {a b : Fin 3 → ℝ} (hab : ∀ i, a i ≠ b i) :
    LinearIndependent ℝ (fun α : Fin 3 → ℕ ↦ prodChebyshevPoly a b α) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc α₀ hα₀
  by_contra hcα₀
  let t := s.filter fun α ↦ c α ≠ 0
  have ht_ne : t.Nonempty := ⟨α₀, Finset.mem_filter.mpr ⟨hα₀, hcα₀⟩⟩
  let deg : (Fin 3 → ℕ) → ℕ := fun α ↦ α 0 + α 1 + α 2
  obtain ⟨αmax, hαmax_mem, hαmax_max⟩ := t.exists_max_image deg ht_ne
  have hsum_t : ∑ α ∈ t, c α • prodChebyshevPoly a b α = 0 := by
    rw [← hc]
    refine Finset.sum_subset (Finset.filter_subset _ s) fun α _ hαt ↦ ?_
    have h0 : c α = 0 := by
      by_contra hne; exact hαt (Finset.mem_filter.mpr ⟨‹_›, hne⟩)
    simp [h0]
  have hcoeff := congrArg
    (fun P : MvPolynomial (Fin 3) ℝ ↦ P.coeff (Finsupp.equivFunOnFinite.symm αmax)) hsum_t
  rw [AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_sum] at hcoeff
  rw [Finset.sum_eq_single αmax] at hcoeff
  · simp only [MvPolynomial.coeff_smul, smul_eq_mul, coeff_prodChebyshevPoly_self] at hcoeff
    rcases mul_eq_zero.mp hcoeff with hc0 | hprod0
    · exact (Finset.mem_filter.mp hαmax_mem).2 hc0
    · rw [Finset.prod_eq_zero_iff] at hprod0
      rcases hprod0 with ⟨i, _, hi⟩
      exact coeff_scaledChebyshevPoly_top_ne_zero (hab i) (αmax i) hi
  · intro α hαt hne
    simp only [MvPolynomial.coeff_smul, smul_eq_mul]
    rcases (hαmax_max α hαt).lt_or_eq with hlt | heq
    · have hgt : ∃ i : Fin 3, α i < αmax i := by
        by_contra hle; push Not at hle
        have h0 := hle 0; have h1 := hle 1; have h2 := hle 2
        dsimp [deg] at hlt; omega
      rw [coeff_prodChebyshevPoly_eq_zero_of_exists_lt a b α _ hgt, mul_zero]
    · rw [coeff_prodChebyshevPoly_eq_zero_of_sum_eq_and_ne a b α αmax heq.symm hne, mul_zero]
  · intro hnot; exact absurd hαmax_mem hnot

/-- The `prodChebyshevPoly a b α` with `α 0 + α 1 + α 2 ≤ n` are linearly independent in
`restrictTotalDegree (Fin 3) ℝ n`. -/
theorem linearIndependent_prodChebyshevPoly_degLE {a b : Fin 3 → ℝ} (hab : ∀ i, a i ≠ b i)
    (n : ℕ) :
    LinearIndependent ℝ
      (fun α : MultiIndex3 n ↦
        (⟨prodChebyshevPoly a b α.1, prodChebyshevPoly_mem_restrictTotalDegree α⟩ :
          restrictTotalDegree (Fin 3) ℝ n)) := by
  have hinj : Function.Injective (Subtype.val : MultiIndex3 n → (Fin 3 → ℕ)) :=
    Subtype.val_injective
  have hlin := (linearIndependent_prodChebyshevPoly hab).comp _ hinj
  exact LinearIndependent.of_comp (restrictTotalDegree (Fin 3) ℝ n).subtype hlin

scoped instance instFiniteMultiIndex3 (n : ℕ) : Finite (MultiIndex3 n) := by
  have hinj : Function.Injective (fun α : MultiIndex3 n ↦
      (⟨(⟨α.1 0, Nat.lt_succ_of_le (by omega : α.1 0 ≤ n)⟩ : Fin (n + 1)),
       ⟨α.1 1, Nat.lt_succ_of_le (by omega : α.1 1 ≤ n)⟩,
       ⟨α.1 2, Nat.lt_succ_of_le (by omega : α.1 2 ≤ n)⟩⟩ :
        Fin (n + 1) × Fin (n + 1) × Fin (n + 1))) := by
    intro α β h
    ext i
    fin_cases i
    · simpa using congrArg (fun p : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) ↦ p.1.1) h
    · simpa using congrArg (fun p : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) ↦ p.2.1.1) h
    · simpa using congrArg (fun p : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) ↦ p.2.2.1) h
  exact Finite.of_injective _ hinj

private lemma card_multiIndex3_eq_finrank (n : ℕ) :
    Nat.card (MultiIndex3 n) = Module.finrank ℝ (restrictTotalDegree (Fin 3) ℝ n) := by
  classical
  have hfin : Module.finrank ℝ (restrictTotalDegree (Fin 3) ℝ n) =
      Nat.card ↑{d : Fin 3 →₀ ℕ | (d.sum fun _ e ↦ e) ≤ n} := by
    rw [restrictTotalDegree,
      Module.finrank_eq_nat_card_basis (MvPolynomial.basisRestrictSupport ℝ {d : Fin 3 →₀ ℕ |
        (d.sum fun _ e ↦ e) ≤ n})]
  let e : MultiIndex3 n ≃ ↑{d : Fin 3 →₀ ℕ | (d.sum fun _ e ↦ e) ≤ n} :=
    { toFun := fun α ↦ ⟨Finsupp.equivFunOnFinite.symm α.1, by
        change ((Finsupp.equivFunOnFinite.symm α.1).sum fun _ e ↦ e) ≤ n
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three]
        exact α.2⟩
      invFun := fun d ↦ ⟨d.1, by
        have hd : (d.1.sum fun _ e ↦ e) ≤ n := d.2
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three] at hd
        exact hd⟩
      left_inv := fun α ↦ Subtype.ext (by ext i; rfl)
      right_inv := fun d ↦ Subtype.ext (by ext i; rfl) }
  rw [hfin]
  exact Nat.card_congr e

/-- Spanning property of Eq. `(mc0)`: the scaled Chebyshev product polynomials of total degree
`≤ n` span `restrictTotalDegree (Fin 3) ℝ n` whenever `a i ≠ b i` for all `i : Fin 3`. -/
theorem span_prodChebyshevPoly_eq_restrictTotalDegree {a b : Fin 3 → ℝ} (hab : ∀ i, a i ≠ b i)
    (n : ℕ) :
    Submodule.span ℝ
        (Set.range fun α : MultiIndex3 n ↦
          (⟨prodChebyshevPoly a b α.1, prodChebyshevPoly_mem_restrictTotalDegree α⟩ :
            restrictTotalDegree (Fin 3) ℝ n)) = ⊤ := by
  classical
  have := Fintype.ofFinite (MultiIndex3 n)
  have : Nonempty (MultiIndex3 n) := ⟨⟨0, by simp⟩⟩
  have hlin := linearIndependent_prodChebyshevPoly_degLE hab n
  exact hlin.span_eq_top_of_card_eq_finrank
    (by rw [← Nat.card_eq_fintype_card, card_multiIndex3_eq_finrank n])

/-- Basis equivalence between `MultiIndex3 n` and `restrictTotalDegree (Fin 3) ℝ n`. -/
noncomputable def prodChebyshevBasis {a b : Fin 3 → ℝ} (hab : ∀ i, a i ≠ b i) (n : ℕ) :
    Module.Basis (MultiIndex3 n) ℝ (restrictTotalDegree (Fin 3) ℝ n) :=
  Module.Basis.mk (linearIndependent_prodChebyshevPoly_degLE hab n)
    (by rw [span_prodChebyshevPoly_eq_restrictTotalDegree hab n])

@[simp, grind =]
theorem coe_prodChebyshevBasis {a b : Fin 3 → ℝ} (hab : ∀ i, a i ≠ b i) (n : ℕ)
    (α : MultiIndex3 n) :
    (prodChebyshevBasis hab n α : MvPolynomial (Fin 3) ℝ) = prodChebyshevPoly a b α.1 := by
  simp [prodChebyshevBasis]

end ScaledChebyshev

/-! ### Corrected scaled Chebyshev antiderivative Eq. `(mc5)` and $f_\alpha$ -/

section Antiderivatives

/-- Repaired Eq. `(mc5)`: polynomial antiderivative $\mathcal{Z}_m^{(a,b)}$ of the scaled
Chebyshev polynomial $\tilde{T}_m^{(a,b)}$ on `[a, b]`:
* `m = 0`: `x - (a + b) / 2`
* `m = 1`: `(1 / (b - a)) * (x - (a + b) / 2)^2`
* `m ≥ 2`: `((b - a) / 4) * (T̃_{m+1}^{(a,b)}(x)/(m+1) - T̃_{m-1}^{(a,b)}(x)/(m-1))`.
(For `m ≥ 2`, the compiled source preprint wrote `1/(b - a)` instead of `(b - a)/4`; see
`Papers/arxiv-2211.16620/README.md` (`## Formalization Notes`) and
`Papers/arxiv-2211.16620/Errata.lean`.) -/
noncomputable def scaledChebyshevAntideriv (a b : ℝ) (m : ℕ) : ℝ[X] :=
  if m = 0 then Polynomial.X - Polynomial.C ((a + b) / 2)
  else if m = 1 then
    Polynomial.C (1 / (b - a)) * (Polynomial.X - Polynomial.C ((a + b) / 2)) ^ 2
  else Polynomial.C ((b - a) / 2) *
    ((Polynomial.Chebyshev.chebyshevTAntideriv m).comp (intervalRescalePoly a b))

theorem scaledChebyshevAntideriv_def (a b : ℝ) (m : ℕ) :
    scaledChebyshevAntideriv a b m =
      if m = 0 then Polynomial.X - Polynomial.C ((a + b) / 2)
      else if m = 1 then
        Polynomial.C (1 / (b - a)) * (Polynomial.X - Polynomial.C ((a + b) / 2)) ^ 2
      else Polynomial.C ((b - a) / 2) *
        ((Polynomial.Chebyshev.chebyshevTAntideriv m).comp (intervalRescalePoly a b)) := rfl

@[simp, grind =]
theorem scaledChebyshevAntideriv_zero (a b : ℝ) :
    scaledChebyshevAntideriv a b 0 = Polynomial.X - Polynomial.C ((a + b) / 2) := by
  simp [scaledChebyshevAntideriv_def]

@[simp, grind =]
theorem scaledChebyshevAntideriv_one (a b : ℝ) :
    scaledChebyshevAntideriv a b 1 =
      Polynomial.C (1 / (b - a)) * (Polynomial.X - Polynomial.C ((a + b) / 2)) ^ 2 := by
  simp [scaledChebyshevAntideriv_def]

/-- Explicit closed form of `scaledChebyshevAntideriv a b m` for `m ≥ 2` with repaired prefactor
`(b - a) / 4`:
`((b - a) / 4) * ((m + 1)⁻¹ • T̃_{m+1}^{(a,b)} - (m - 1)⁻¹ • T̃_{m-1}^{(a,b)})`. -/
theorem scaledChebyshevAntideriv_eq_of_two_le (a b : ℝ) {m : ℕ} (hm : 2 ≤ m) :
    scaledChebyshevAntideriv a b m =
      Polynomial.C ((b - a) / 4) *
        (Polynomial.C ((m + 1 : ℝ)⁻¹) * scaledChebyshevPoly a b (m + 1) -
          Polynomial.C ((m - 1 : ℝ)⁻¹) * scaledChebyshevPoly a b (m - 1)) := by
  have hm0 : m ≠ 0 := by omega
  have hm1 : m ≠ 1 := by omega
  rw [scaledChebyshevAntideriv_def, ite_eq_right hm0, ite_eq_right hm1,
    Polynomial.Chebyshev.chebyshevTAntideriv_def,
    ite_eq_right hm0, ite_eq_right hm1,
    Polynomial.C_mul_comp, Polynomial.sub_comp, Polynomial.C_mul_comp, Polynomial.C_mul_comp]
  have h4 : Polynomial.C ((b - a) / 2) * Polynomial.C (1 / 2 : ℝ) = Polynomial.C ((b - a) / 4) := by
    rw [← Polynomial.C_mul]; congr 1; ring
  rw [← mul_assoc, h4, scaledChebyshevPoly_def, scaledChebyshevPoly_def]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ m)]

theorem natDegree_scaledChebyshevAntideriv_le (a b : ℝ) (m : ℕ) :
    (scaledChebyshevAntideriv a b m).natDegree ≤ m + 1 := by
  rcases m with _ | _ | k
  · rw [scaledChebyshevAntideriv_zero]
    exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
  · rw [scaledChebyshevAntideriv_one]
    have hpow : ((Polynomial.X - Polynomial.C ((a + b) / 2)) ^ 2 : ℝ[X]).natDegree ≤ 2 := by
      refine Polynomial.natDegree_pow_le.trans ?_
      have hs : (Polynomial.X - Polynomial.C ((a + b) / 2) : ℝ[X]).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (by simp)
      omega
    exact (Polynomial.natDegree_C_mul_le _ _).trans hpow
  · rw [scaledChebyshevAntideriv_eq_of_two_le a b (by omega : 2 ≤ k + 2)]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    refine max_le ?_ ?_
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_scaledChebyshevPoly_le a b _)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans
        ((natDegree_scaledChebyshevPoly_le a b _).trans (by omega))

/-- Repaired Eq. `(mc5)`: formal polynomial derivative of `scaledChebyshevAntideriv a b m` equals
`scaledChebyshevPoly a b m` for every `m : ℕ` whenever `a ≠ b`. -/
@[simp]
theorem derivative_scaledChebyshevAntideriv {a b : ℝ} (hab : a ≠ b) (m : ℕ) :
    (scaledChebyshevAntideriv a b m).derivative = scaledChebyshevPoly a b m := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rcases m with _ | _ | k
  · simp [scaledChebyshevAntideriv_zero, scaledChebyshevPoly_zero]
  · rw [scaledChebyshevAntideriv_one, scaledChebyshevPoly_one, intervalRescalePoly_def]
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one]
    apply Polynomial.funext
    intro x
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X]
    field_simp [hba]
    ring
  · have hm0 : k + 2 ≠ 0 := by omega
    have hm1 : k + 2 ≠ 1 := by omega
    rw [scaledChebyshevAntideriv_def, ite_eq_right hm0, ite_eq_right hm1,
      Polynomial.derivative_C_mul, Polynomial.derivative_comp,
      Polynomial.Chebyshev.derivative_chebyshevTAntideriv, derivative_intervalRescalePoly,
      mul_left_comm, ← mul_assoc, ← Polynomial.C_mul,
      show (2 / (b - a)) * ((b - a) / 2) = 1 by field_simp [hba], Polynomial.C_1, one_mul,
      ← scaledChebyshevPoly_def]

/-- Pointwise real derivative identity for Eq. `(mc5)`:
`HasDerivAt (fun y ↦ (scaledChebyshevAntideriv a b m).eval y)`
`((scaledChebyshevPoly a b m).eval t) t`. -/
theorem hasDerivAt_eval_scaledChebyshevAntideriv {a b : ℝ} (hab : a ≠ b) (m : ℕ) (t : ℝ) :
    HasDerivAt (fun y ↦ (scaledChebyshevAntideriv a b m).eval y)
      ((scaledChebyshevPoly a b m).eval t) t := by
  simpa only [derivative_scaledChebyshevAntideriv hab m] using
    (scaledChebyshevAntideriv a b m).hasDerivAt t

/-- Trivariate polynomial $f_\alpha(x_0, x_1, x_2) :=
\mathcal{Z}_{\alpha_0}^{(a_0, b_0)}(x_0) \tilde{T}_{\alpha_1}^{(a_1, b_1)}(x_1)
\tilde{T}_{\alpha_2}^{(a_2, b_2)}(x_2)$ from Section 2.1 prior to Eq. `(mc6)`. -/
noncomputable def prodChebyshevAntideriv (a b : Fin 3 → ℝ) (α : Fin 3 → ℕ) :
    MvPolynomial (Fin 3) ℝ :=
  polyInVar 0 (scaledChebyshevAntideriv (a 0) (b 0) (α 0)) *
    polyInVar 1 (scaledChebyshevPoly (a 1) (b 1) (α 1)) *
    polyInVar 2 (scaledChebyshevPoly (a 2) (b 2) (α 2))

theorem prodChebyshevAntideriv_def (a b : Fin 3 → ℝ) (α : Fin 3 → ℕ) :
    prodChebyshevAntideriv a b α =
      polyInVar 0 (scaledChebyshevAntideriv (a 0) (b 0) (α 0)) *
        polyInVar 1 (scaledChebyshevPoly (a 1) (b 1) (α 1)) *
        polyInVar 2 (scaledChebyshevPoly (a 2) (b 2) (α 2)) := rfl

@[simp, grind =]
theorem eval_prodChebyshevAntideriv (a b : Fin 3 → ℝ) (α : Fin 3 → ℕ) (x : Fin 3 → ℝ) :
    MvPolynomial.eval x (prodChebyshevAntideriv a b α) =
      (scaledChebyshevAntideriv (a 0) (b 0) (α 0)).eval (x 0) *
        (scaledChebyshevPoly (a 1) (b 1) (α 1)).eval (x 1) *
        (scaledChebyshevPoly (a 2) (b 2) (α 2)).eval (x 2) := by
  rw [prodChebyshevAntideriv_def, map_mul, map_mul,
    eval_polyInVar, eval_polyInVar, eval_polyInVar]

theorem totalDegree_prodChebyshevAntideriv_le (a b : Fin 3 → ℝ) (α : Fin 3 → ℕ) :
    (prodChebyshevAntideriv a b α).totalDegree ≤ α 0 + α 1 + α 2 + 1 := by
  rw [prodChebyshevAntideriv_def]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h12 : (polyInVar 0 (scaledChebyshevAntideriv (a 0) (b 0) (α 0)) *
      polyInVar 1 (scaledChebyshevPoly (a 1) (b 1) (α 1))).totalDegree ≤ α 0 + 1 + α 1 :=
    (MvPolynomial.totalDegree_mul _ _).trans
      (add_le_add
        ((totalDegree_polyInVar_le _ 0).trans (natDegree_scaledChebyshevAntideriv_le _ _ _))
        ((totalDegree_polyInVar_le _ 1).trans (natDegree_scaledChebyshevPoly_le (a 1) (b 1) (α 1))))
  have h2 : (polyInVar 2 (scaledChebyshevPoly (a 2) (b 2) (α 2))).totalDegree ≤ α 2 :=
    (totalDegree_polyInVar_le _ 2).trans (natDegree_scaledChebyshevPoly_le (a 2) (b 2) (α 2))
  exact (add_le_add h12 h2).trans (by omega)

/-- Exact `x₀`-directional derivative of `prodChebyshevAntideriv a b α` evaluated on
`EuclideanSpace ℝ (Fin 3)` equals `prodChebyshevPoly a b α`. -/
theorem hasDerivAt_eval_prodChebyshevAntideriv_x (a b : Fin 3 → ℝ) (hab0 : a 0 ≠ b 0)
    (α : Fin 3 → ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt
      (fun t : ℝ ↦ MvPolynomial.eval
        (x + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)).ofLp
        (prodChebyshevAntideriv a b α))
      (MvPolynomial.eval x.ofLp (prodChebyshevPoly a b α)) 0 := by
  have heq : (fun t : ℝ ↦ MvPolynomial.eval
        (x + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)).ofLp
        (prodChebyshevAntideriv a b α)) =
      fun t : ℝ ↦ (scaledChebyshevAntideriv (a 0) (b 0) (α 0)).eval (x 0 + t) *
        ((scaledChebyshevPoly (a 1) (b 1) (α 1)).eval (x 1) *
          (scaledChebyshevPoly (a 2) (b 2) (α 2)).eval (x 2)) := by
    ext t
    rw [eval_prodChebyshevAntideriv]
    have hx0 : (x + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 = x 0 + t := by simp
    have hx1 : (x + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 1 = x 1 := by simp
    have hx2 : (x + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 2 = x 2 := by simp
    change (scaledChebyshevAntideriv (a 0) (b 0) (α 0)).eval
        ((x + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0) *
      (scaledChebyshevPoly (a 1) (b 1) (α 1)).eval
        ((x + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 1) *
      (scaledChebyshevPoly (a 2) (b 2) (α 2)).eval
        ((x + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 2) = _
    rw [hx0, hx1, hx2, mul_assoc]
  rw [heq]
  have hd : HasDerivAt (fun t : ℝ ↦ (scaledChebyshevAntideriv (a 0) (b 0) (α 0)).eval (x 0 + t))
      ((scaledChebyshevPoly (a 0) (b 0) (α 0)).eval (x 0)) 0 := by
    have hshift : HasDerivAt
        (fun t : ℝ ↦ (scaledChebyshevAntideriv (a 0) (b 0) (α 0)).eval (x 0 + t))
        ((scaledChebyshevPoly (a 0) (b 0) (α 0)).eval (x 0 + 0) * 1) 0 :=
      (hasDerivAt_eval_scaledChebyshevAntideriv hab0 (α 0) (x 0 + 0)).comp 0
        ((hasDerivAt_id (0 : ℝ)).const_add (x 0))
    simpa only [add_zero, mul_one] using hshift
  simpa [eval_prodChebyshevPoly, mul_assoc] using hd.mul_const
    ((scaledChebyshevPoly (a 1) (b 1) (α 1)).eval (x 1) *
      (scaledChebyshevPoly (a 2) (b 2) (α 2)).eval (x 2))

private lemma contDiff_eval_polynomial (p : ℝ[X]) :
    ContDiff ℝ 1 (fun t : ℝ ↦ p.eval t) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa [Polynomial.eval_add] using hp.add hq
  | monomial k a =>
    simpa [Polynomial.eval_monomial] using
      contDiff_const.mul ((contDiff_id (E := ℝ) (𝕜 := ℝ)).pow k)

theorem contDiff_eval_prodChebyshevAntideriv (a b : Fin 3 → ℝ) (α : Fin 3 → ℕ) :
    ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 3) ↦
      MvPolynomial.eval x.ofLp (prodChebyshevAntideriv a b α)) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin 3) ↦
      MvPolynomial.eval x.ofLp (prodChebyshevAntideriv a b α)) =
      fun x : EuclideanSpace ℝ (Fin 3) ↦
        (scaledChebyshevAntideriv (a 0) (b 0) (α 0)).eval (x 0) *
          (scaledChebyshevPoly (a 1) (b 1) (α 1)).eval (x 1) *
          (scaledChebyshevPoly (a 2) (b 2) (α 2)).eval (x 2) := by
    ext x; exact eval_prodChebyshevAntideriv a b α x.ofLp
  rw [heq]
  have hproj : ∀ i : Fin 3, ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i) := fun i ↦
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) i).contDiff
  exact ((contDiff_eval_polynomial _).comp (hproj 0)).mul
    ((contDiff_eval_polynomial _).comp (hproj 1)) |>.mul
    ((contDiff_eval_polynomial _).comp (hproj 2))

/-- Exact Fréchet directional derivative identity
`D(f_α)(x)(e₀) = T̃_{α₀}(x₀) T̃_{α₁}(x₁) T̃_{α₂}(x₂)`
used in the Gauss–Green divergence step Eq. `(mc6)`. -/
theorem fderiv_eval_prodChebyshevAntideriv_e0 (a b : Fin 3 → ℝ) (hab0 : a 0 ≠ b 0)
    (α : Fin 3 → ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦
        MvPolynomial.eval y.ofLp (prodChebyshevAntideriv a b α)) x
        (EuclideanSpace.single 0 (1 : ℝ)) =
      MvPolynomial.eval x.ofLp (prodChebyshevPoly a b α) := by
  have hdiff : DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin 3) ↦
        MvPolynomial.eval y.ofLp (prodChebyshevAntideriv a b α)) x :=
    (contDiff_eval_prodChebyshevAntideriv a b α).differentiable one_ne_zero x
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single 0 (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).const_add x
  have hcomp := (show HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 3) ↦
        MvPolynomial.eval y.ofLp (prodChebyshevAntideriv a b α))
      (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦
        MvPolynomial.eval y.ofLp (prodChebyshevAntideriv a b α)) x)
      (x + (0 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) by
        simpa using hdiff.hasFDerivAt).comp_hasDerivAt 0 hline
  exact (hasDerivAt_eval_prodChebyshevAntideriv_x a b hab0 α x).unique hcomp |>.symm

/-- `prodChebyshevAntideriv a b α` belongs to `TauCeti.polynomialsDegLE (Fin 3) (n + 1)` whenever
`α 0 + α 1 + α 2 ≤ n`, showing that the boundary integrand in Eq. `(mc6)` has total degree at most
`n + 1`. -/
theorem eval_prodChebyshevAntideriv_mem_polynomialsDegLE {a b : Fin 3 → ℝ} {n : ℕ}
    (α : MultiIndex3 n) :
    (fun x : EuclideanSpace ℝ (Fin 3) ↦ MvPolynomial.eval x.ofLp (prodChebyshevAntideriv a b α.1)) ∈
      TauCeti.polynomialsDegLE (Fin 3) (n + 1) := by
  rw [TauCeti.mem_polynomialsDegLE_iff]
  refine ⟨prodChebyshevAntideriv a b α.1,
    (totalDegree_prodChebyshevAntideriv_le a b α.1).trans (Nat.add_le_add_right α.2 1), ?_⟩
  ext x
  exact TauCeti.polynomialEvalₗ_apply (Fin 3) (prodChebyshevAntideriv a b α.1) x

end Antiderivatives

end Papers.arxiv_2211_16620

end
