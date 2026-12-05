module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Misha Feigin, Martin Vrabec, "Bispectrality
   of $AG_2$ Calogero-Moser-Sutherland system", arXiv:2204.03677 (v1),
   https://arxiv.org/abs/2204.03677, DOI: https://doi.org/10.1007/s11040-022-09440-7. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.RingTheory.Localization.NumDen
public import Papers.arxiv_2204_03677.FirstDualOperator
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# First Dual Difference Operator $\mathcal{D}_1$: Rational Evaluation and $\omega \to 0$ Limit

This module establishes, under standard Lean axioms, canonical evaluation `evalRatFunc` of
multivariate rational functions away from their reduced denominator locus, expresses
`applyEntire (diffOp S a) p z` explicitly on the non-singular locus, and proves the Section 4
limiting Proposition of Feigin and Vrabec relating $\mathcal{D}_1$ as $\omega \to 0$ to the
$G_2$ Calogero–Moser–Sutherland operator `ag2CMSLimit` (sharp scaling $36 \omega^2$), together with
non-vacuity and a counterexample on `MvPolynomial.normSq` to the source paper's factor-of-2 typo
`72 \omega^2`.

## Main declarations

* `evalRatFunc`, `evalRatFunc_div`, `evalRatFunc_mul`, `evalRatFunc_prod`,
  `evalRatFunc_ratLinFactor`, `applyEntire_diffOp_eq_sum_evalRatFunc`: canonical evaluation of
  `RatFuncn n` via reduced `IsFractionRing.num` / `IsFractionRing.den` and explicit evaluation of
  `applyEntire (diffOp S a) p z`.
* `ag2CMSLimit`, `tendsto_ag2FirstDualOp_limit_sum`, `tendsto_applyEntire_ag2FirstDualOp_div`:
  exact $\omega \to 0$ limit `(36 * ω ^ 2)⁻¹ * applyEntire (ag2FirstDualOp ω m) p z → ag2CMSLimit
  m p z` along `𝓝[≠] 0`.
* `tendsto_applyEntire_ag2FirstDualOp_div_72`, `eval_normSq_mem_ag2QuasiInvariantSubring`,
  `ag2CMSLimit_eval_normSq`, `tendsto_applyEntire_ag2FirstDualOp_div_normSq`,
  `firstDualLimit_72_counterexample`: half-limit under the unscaled `72 * ω ^ 2` denominator,
  non-vacuity via `MvPolynomial.normSq (Fin 2) ℂ`, and explicit refutation of the factor `72`.

## Source correspondence

In `AG2RationalBispectrality.tex` (`arXiv:2204.03677v1`),
Section 4 (, lines 873–904):

* Limiting Proposition (lines 878–904): `ag2CMSLimit`, `tendsto_ag2FirstDualOp_limit_sum`,
  `tendsto_applyEntire_ag2FirstDualOp_div`, `tendsto_applyEntire_ag2FirstDualOp_div_72`,
  `eval_normSq_mem_ag2QuasiInvariantSubring`, `ag2CMSLimit_eval_normSq`,
  `tendsto_applyEntire_ag2FirstDualOp_div_normSq`, `firstDualLimit_72_counterexample`.

## Formalization notes

In `AG2RationalBispectrality.tex` (`arXiv:2204.03677v1`),
the Section 4 limiting Proposition (lines 881, 891, 899–901) contains a factor-of-2 arithmetic
discrepancy: the paper writes $\lim_{\omega \to 0} \mathcal{D}_1 / (72 \omega^2) = H_{\mathrm{CMS}}$
by writing $12 \sum_{j=1}^3 \partial_{\widetilde{\beta}_j}^2 + 4 \sum_{j=1}^3
\partial_{\widetilde{\alpha}_j}^2 = 72\Delta$ and factoring $-12(3m+1)$ in the first-order terms.
In fact $\sum_{j=1}^3 \partial_{\widetilde{\beta}_j}^2 = \frac{3}{2}\Delta$ and $\sum_{j=1}^3
\partial_{\widetilde{\alpha}_j}^2 = \frac{9}{2}\Delta$, giving $18\Delta + 18\Delta = 36\Delta$,
and the first-order terms carry $-6(3m+1)$ rather than $-12(3m+1)$. Thus the true scaling is
`36 * ω ^ 2` (`tendsto_applyEntire_ag2FirstDualOp_div`), whereas dividing by `72 * ω ^ 2` gives
`(1 / 2) * ag2CMSLimit` (`tendsto_applyEntire_ag2FirstDualOp_div_72`, refuted at `72` on
`MvPolynomial.normSq` in `firstDualLimit_72_counterexample`).
-/

public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2204_03677

/-! ### 1. Canonical Evaluation of `RatFuncn n` and `diffOp` Action -/

section RatFuncEvaluation

/-- Canonical evaluation of `f : RatFuncn n` at `z : Fin n → ℂ` via its reduced fraction
representation `IsFractionRing.num / IsFractionRing.den`. -/
noncomputable def evalRatFunc {n : ℕ} (f : RatFuncn n) (z : Fin n → ℂ) : ℂ :=
  MvPolynomial.eval z (IsFractionRing.num (MvPolynomial (Fin n) ℂ) f) /
    MvPolynomial.eval z (IsFractionRing.den (MvPolynomial (Fin n) ℂ) f).1

/-- Definitional expansion of `evalRatFunc`. -/
theorem evalRatFunc_def {n : ℕ} (f : RatFuncn n) (z : Fin n → ℂ) :
    evalRatFunc f z =
      MvPolynomial.eval z (IsFractionRing.num (MvPolynomial (Fin n) ℂ) f) /
        MvPolynomial.eval z (IsFractionRing.den (MvPolynomial (Fin n) ℂ) f).1 := by rfl

private lemma num_mul_eq_mul_den {n : ℕ} {P Q : MvPolynomial (Fin n) ℂ} (hQ : Q ≠ 0) :
    let f := algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) P /
      algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) Q
    IsFractionRing.num (MvPolynomial (Fin n) ℂ) f * Q =
      P * (IsFractionRing.den (MvPolynomial (Fin n) ℂ) f).1 := by
  intro f
  have hD_ne : (IsFractionRing.den (MvPolynomial (Fin n) ℂ) f).1 ≠ 0 :=
    nonZeroDivisors.coe_ne_zero _
  have hND : algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n)
        (IsFractionRing.num (MvPolynomial (Fin n) ℂ) f) /
      algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n)
        (IsFractionRing.den (MvPolynomial (Fin n) ℂ) f).1 = f :=
    IsFractionRing.mk'_num_den' (MvPolynomial (Fin n) ℂ) f
  apply IsFractionRing.injective (MvPolynomial (Fin n) ℂ) (RatFuncn n)
  rw [map_mul, map_mul]
  exact (div_eq_div_iff ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hD_ne)
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hQ)).mp hND

/-- If `f = algebraMap P / algebraMap Q` with `Q ≠ 0` and `eval z Q ≠ 0`, then the reduced
denominator of `f` does not vanish at `z`. -/
theorem evalRatFunc_den_ne_zero_of_div {n : ℕ} {P Q : MvPolynomial (Fin n) ℂ} (hQ : Q ≠ 0)
    {z : Fin n → ℂ} (hz : MvPolynomial.eval z Q ≠ 0) :
    MvPolynomial.eval z (IsFractionRing.den (MvPolynomial (Fin n) ℂ)
      (algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) P /
        algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) Q)).1 ≠ 0 := by
  set f := algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) P /
    algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) Q
  obtain ⟨k, hk⟩ : (IsFractionRing.den (MvPolynomial (Fin n) ℂ) f).1 ∣ Q :=
    (IsFractionRing.num_den_reduced (MvPolynomial (Fin n) ℂ) f).symm.dvd_of_dvd_mul_left
      ⟨P, by rw [num_mul_eq_mul_den (P := P) hQ, mul_comm P]⟩
  intro hDz; apply hz; rw [hk, map_mul, hDz, zero_mul]

/-- Evaluation of a fraction `algebraMap P / algebraMap Q` whenever `Q ≠ 0` and `eval z Q ≠ 0`. -/
theorem evalRatFunc_div {n : ℕ} {P Q : MvPolynomial (Fin n) ℂ} (hQ : Q ≠ 0)
    {z : Fin n → ℂ} (hz : MvPolynomial.eval z Q ≠ 0) :
    evalRatFunc (algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) P /
        algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) Q) z =
      MvPolynomial.eval z P / MvPolynomial.eval z Q := by
  have hev := congrArg (MvPolynomial.eval z) (num_mul_eq_mul_den (P := P) hQ)
  simp only [map_mul] at hev
  rw [evalRatFunc_def, div_eq_div_iff (evalRatFunc_den_ne_zero_of_div hQ hz) hz]; exact hev

/-- Reduced denominator of an embedded polynomial never vanishes. -/
theorem evalRatFunc_den_ne_zero_algebraMap {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (z : Fin n → ℂ) :
    MvPolynomial.eval z (IsFractionRing.den (MvPolynomial (Fin n) ℂ)
      (algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) P)).1 ≠ 0 := by
  rw [show algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) P =
      algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) P /
        algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) 1 by simp]
  exact evalRatFunc_den_ne_zero_of_div one_ne_zero (by simp)

/-- Evaluation of an embedded polynomial `P`. -/
@[simp]
theorem evalRatFunc_algebraMap {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (z : Fin n → ℂ) :
    evalRatFunc (algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) P) z = MvPolynomial.eval z P := by
  rw [show algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) P =
      algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) P /
        algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) 1 by simp,
    evalRatFunc_div one_ne_zero (by simp)]; simp

/-- Reduced denominator of an embedded scalar `c : ℂ` never vanishes. -/
theorem evalRatFunc_den_ne_zero_algebraMap_C {n : ℕ} (c : ℂ) (z : Fin n → ℂ) :
    MvPolynomial.eval z
      (IsFractionRing.den (MvPolynomial (Fin n) ℂ) (algebraMap ℂ (RatFuncn n) c)).1 ≠ 0 := by
  rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin n) ℂ) (RatFuncn n)]
  exact evalRatFunc_den_ne_zero_algebraMap _ z

/-- Evaluation of an embedded scalar `c : ℂ`. -/
@[simp]
theorem evalRatFunc_algebraMap_C {n : ℕ} (c : ℂ) (z : Fin n → ℂ) :
    evalRatFunc (algebraMap ℂ (RatFuncn n) c) z = c := by
  rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin n) ℂ) (RatFuncn n),
    evalRatFunc_algebraMap, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C]

@[simp] theorem evalRatFunc_zero {n : ℕ} (z : Fin n → ℂ) : evalRatFunc (0 : RatFuncn n) z = 0 := by
  rw [← map_zero (algebraMap ℂ (RatFuncn n)), evalRatFunc_algebraMap_C]

@[simp] theorem evalRatFunc_one {n : ℕ} (z : Fin n → ℂ) : evalRatFunc (1 : RatFuncn n) z = 1 := by
  rw [← map_one (algebraMap ℂ (RatFuncn n)), evalRatFunc_algebraMap_C]

private lemma ratFunc_mul_eq_div {n : ℕ} (f g : RatFuncn n) : f * g =
    algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n)
        (IsFractionRing.num (MvPolynomial (Fin n) ℂ) f *
          IsFractionRing.num (MvPolynomial (Fin n) ℂ) g) /
      algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n)
        ((IsFractionRing.den (MvPolynomial (Fin n) ℂ) f).1 *
          (IsFractionRing.den (MvPolynomial (Fin n) ℂ) g).1) := by
  conv_lhs =>
    rw [← IsFractionRing.mk'_num_den' (MvPolynomial (Fin n) ℂ) f,
      ← IsFractionRing.mk'_num_den' (MvPolynomial (Fin n) ℂ) g]
  rw [div_mul_div_comm, map_mul, map_mul]

/-- Non-vanishing of reduced denominators is closed under multiplication in `RatFuncn n`. -/
theorem evalRatFunc_den_ne_zero_mul {n : ℕ} {f g : RatFuncn n} {z : Fin n → ℂ}
    (hf : MvPolynomial.eval z (IsFractionRing.den (MvPolynomial (Fin n) ℂ) f).1 ≠ 0)
    (hg : MvPolynomial.eval z (IsFractionRing.den (MvPolynomial (Fin n) ℂ) g).1 ≠ 0) :
    MvPolynomial.eval z (IsFractionRing.den (MvPolynomial (Fin n) ℂ) (f * g)).1 ≠ 0 := by
  rw [ratFunc_mul_eq_div]
  exact evalRatFunc_den_ne_zero_of_div
    (mul_ne_zero (nonZeroDivisors.coe_ne_zero _) (nonZeroDivisors.coe_ne_zero _))
    (by rw [map_mul]; exact mul_ne_zero hf hg)

/-- Multiplicativity of `evalRatFunc` when reduced denominators do not vanish at `z`. -/
theorem evalRatFunc_mul {n : ℕ} {f g : RatFuncn n} {z : Fin n → ℂ}
    (hf : MvPolynomial.eval z (IsFractionRing.den (MvPolynomial (Fin n) ℂ) f).1 ≠ 0)
    (hg : MvPolynomial.eval z (IsFractionRing.den (MvPolynomial (Fin n) ℂ) g).1 ≠ 0) :
    evalRatFunc (f * g) z = evalRatFunc f z * evalRatFunc g z := by
  rw [ratFunc_mul_eq_div, evalRatFunc_div
    (mul_ne_zero (nonZeroDivisors.coe_ne_zero _) (nonZeroDivisors.coe_ne_zero _))
    (by rw [map_mul]; exact mul_ne_zero hf hg)]
  simp only [map_mul, evalRatFunc_def]; rw [div_mul_div_comm]

/-- Non-vanishing of reduced denominators across finite products. -/
theorem evalRatFunc_den_ne_zero_prod {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → RatFuncn n)
    {z : Fin n → ℂ}
    (h : ∀ i ∈ s, MvPolynomial.eval z (IsFractionRing.den (MvPolynomial (Fin n) ℂ) (f i)).1 ≠ 0) :
    MvPolynomial.eval z (IsFractionRing.den (MvPolynomial (Fin n) ℂ) (∏ i ∈ s, f i)).1 ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty, ← map_one (algebraMap ℂ (RatFuncn n))] using
      evalRatFunc_den_ne_zero_algebraMap_C (n := n) 1 z
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact evalRatFunc_den_ne_zero_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Evaluation of a finite product in `RatFuncn n` when all factor denominators avoid `z`. -/
theorem evalRatFunc_prod {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → RatFuncn n) {z : Fin n → ℂ}
    (h : ∀ i ∈ s, MvPolynomial.eval z (IsFractionRing.den (MvPolynomial (Fin n) ℂ) (f i)).1 ≠ 0) :
    evalRatFunc (∏ i ∈ s, f i) z = ∏ i ∈ s, evalRatFunc (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      evalRatFunc_mul (h a (Finset.mem_insert_self a s))
        (evalRatFunc_den_ne_zero_prod s f fun i hi ↦ h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)]

/-- Non-vanishing of the reduced denominator of `ratLinFactor γ num pole` when `γ ≠ 0` and
`⟨γ, z⟩ - pole ≠ 0`. -/
theorem evalRatFunc_den_ne_zero_ratLinFactor {n : ℕ} {γ : Fin n → ℂ} (hγ : γ ≠ 0) (num pole : ℂ)
    {z : Fin n → ℂ} (hz : bilinPair γ z - pole ≠ 0) :
    MvPolynomial.eval z
      (IsFractionRing.den (MvPolynomial (Fin n) ℂ) (ratLinFactor γ num pole)).1 ≠ 0 := by
  rw [ratLinFactor_eq_div hγ]
  exact evalRatFunc_den_ne_zero_of_div (affineLinearForm_ne_zero hγ pole)
    (by rwa [eval_affineLinearForm])

/-- Evaluation of `ratLinFactor γ num pole` at `z` whenever `γ ≠ 0` and `⟨γ, z⟩ - pole ≠ 0`. -/
theorem evalRatFunc_ratLinFactor {n : ℕ} {γ : Fin n → ℂ} (hγ : γ ≠ 0) (num pole : ℂ)
    {z : Fin n → ℂ} (hz : bilinPair γ z - pole ≠ 0) :
    evalRatFunc (ratLinFactor γ num pole) z = 1 - num / (bilinPair γ z - pole) := by
  rw [ratLinFactor_eq_div hγ, evalRatFunc_div (affineLinearForm_ne_zero hγ pole)
    (by rwa [eval_affineLinearForm])]
  simp only [eval_affineLinearForm]; field_simp [hz]; ring

/-- Explicit pointwise formula for `applyEntire (diffOp S a) p z` whenever `0 ∉ S`,
`HasEntireApplication (diffOp S a) p`, and all coefficient denominators avoid `z`. -/
theorem applyEntire_diffOp_eq_sum_evalRatFunc {n : ℕ} {S : Finset (Fin n → ℂ)}
    (hS0 : (0 : Fin n → ℂ) ∉ S) {a : (Fin n → ℂ) → RatFuncn n}
    {p : (Fin n → ℂ) → ℂ} (hD : HasEntireApplication (diffOp S a) p) {z : Fin n → ℂ}
    (hz : ∀ τ ∈ S, MvPolynomial.eval z
      (IsFractionRing.den (MvPolynomial (Fin n) ℂ) (a τ)).1 ≠ 0) :
    applyEntire (diffOp S a) p z = ∑ τ ∈ S, evalRatFunc (a τ) z * (p (z + τ) - p z) := by
  classical
  let d := fun τ ↦ (IsFractionRing.den (MvPolynomial (Fin n) ℂ) (a τ)).1
  let m := fun τ ↦ IsFractionRing.num (MvPolynomial (Fin n) ℂ) (a τ)
  let Q := ∏ τ ∈ S, d τ
  have hd_ne : ∀ τ, d τ ≠ 0 := fun _ ↦ nonZeroDivisors.coe_ne_zero _
  have hQ_ne : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun τ _ ↦ hd_ne τ
  have hQz_ne : MvPolynomial.eval z Q ≠ 0 := by
    dsimp only [Q]; rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr hz
  let P : (Fin n → ℂ) → MvPolynomial (Fin n) ℂ := fun ν ↦
    if ν ∈ S then m ν * ∏ σ ∈ S.erase ν, d σ
    else if ν = 0 then -∑ σ ∈ S, m σ * ∏ ρ ∈ S.erase σ, d ρ else 0
  have ha_mul : ∀ σ ∈ S, a σ * algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) Q =
      algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (m σ * ∏ ρ ∈ S.erase σ, d ρ) := by
    intro σ hσ
    have hnd : algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (m σ) /
        algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (d σ) = a σ :=
      IsFractionRing.mk'_num_den' (MvPolynomial (Fin n) ℂ) (a σ)
    have hdm : algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (d σ) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (hd_ne σ)
    rw [show Q = d σ * ∏ ρ ∈ S.erase σ, d ρ from (Finset.mul_prod_erase S d hσ).symm,
      map_mul, ← mul_assoc, ← hnd, div_mul_cancel₀ _ hdm, map_mul]
  have hclear_all : ∀ ν ∈ insert (0 : Fin n → ℂ) S,
      (diffOp S a).coeff ν * algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) Q =
        algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (P ν) := by
    intro ν hν; rcases Finset.mem_insert.mp hν with rfl | hνS
    · rw [coeff_diffOp_zero hS0 a, neg_mul, Finset.sum_mul]
      simp only [P, hS0, ↓reduceIte, map_neg, map_sum]
      exact congrArg Neg.neg (Finset.sum_congr rfl fun σ hσ ↦ ha_mul σ hσ)
    · rw [coeff_diffOp_of_mem hS0 a hνS]; simp only [P, hνS, ↓reduceIte]; exact ha_mul ν hνS
  have hev := ((isEntireExtension_iff _ _ _).mp (applyEntire_spec hD)).2 Q P hQ_ne
    (fun ν hν ↦ hclear_all ν (support_diffOp_subset S a hν)) z
  have hsum_eq : ∑ ν ∈ (diffOp S a).support, MvPolynomial.eval z (P ν) * p (z + ν) =
      ∑ ν ∈ insert (0 : Fin n → ℂ) S, MvPolynomial.eval z (P ν) * p (z + ν) := by
    refine Finset.sum_subset (support_diffOp_subset S a) fun ν hν hnot ↦ ?_
    have hP0 : P ν = 0 := IsFractionRing.injective (MvPolynomial (Fin n) ℂ) (RatFuncn n) (by
      rw [← hclear_all ν hν, (diffOp S a).coeff_eq_zero_of_notMem_support hnot, zero_mul, map_zero])
    simp [hP0]
  rw [hsum_eq, Finset.sum_insert hS0, add_zero,
    show MvPolynomial.eval z (P 0) = -∑ σ ∈ S, MvPolynomial.eval z (m σ * ∏ ρ ∈ S.erase σ, d ρ)
      by simp [P, hS0],
    show ∑ τ ∈ S, MvPolynomial.eval z (P τ) * p (z + τ) =
      ∑ τ ∈ S, MvPolynomial.eval z (m τ * ∏ σ ∈ S.erase τ, d σ) * p (z + τ) from
      Finset.sum_congr rfl fun τ hτ ↦ by simp [P, hτ],
    neg_mul, Finset.sum_mul, add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib] at hev
  have hev' : MvPolynomial.eval z Q * applyEntire (diffOp S a) p z =
      MvPolynomial.eval z Q * ∑ τ ∈ S, evalRatFunc (a τ) z * (p (z + τ) - p z) := by
    rw [hev, Finset.mul_sum]; refine Finset.sum_congr rfl fun τ hτ ↦ ?_
    have hsplit : MvPolynomial.eval z Q =
        MvPolynomial.eval z (d τ) * MvPolynomial.eval z (∏ σ ∈ S.erase τ, d σ) := by
      dsimp only [Q]; rw [← Finset.mul_prod_erase S d hτ, map_mul]
    rw [map_mul, evalRatFunc_def, hsplit]
    change MvPolynomial.eval z (m τ) * MvPolynomial.eval z (∏ σ ∈ S.erase τ, d σ) * p (z + τ) -
        MvPolynomial.eval z (m τ) * MvPolynomial.eval z (∏ σ ∈ S.erase τ, d σ) * p z =
      MvPolynomial.eval z (d τ) * MvPolynomial.eval z (∏ σ ∈ S.erase τ, d σ) *
        (MvPolynomial.eval z (m τ) / MvPolynomial.eval z (d τ) * (p (z + τ) - p z))
    have hdτ : MvPolynomial.eval z (d τ) ≠ 0 := hz τ hτ; field_simp [hdτ]
  exact mul_left_cancel₀ hQz_ne hev'

end RatFuncEvaluation

/-! ### 2. Limiting Proposition as $\omega \to 0$ and $G_2$ CMS Operator -/

section LimitingProposition

/-- The $G_2$ rational Calogero–Moser–Sutherland operator with long-root multiplicity `m` and
short-root multiplicity `3 * m + 1` (using normalized roots $\widetilde{\gamma} \in G_{2,+}$ at
`ω = 1`), given by
$\Delta p(z) - \sum_{\gamma \in G_{2,+}} \frac{2(m_\gamma + m_{2\gamma})}{\langle \gamma, z
\rangle} \partial_\gamma p(z)$. -/
noncomputable def ag2CMSLimit (m : ℕ) (p : (Fin 2 → ℂ) → ℂ) (z : Fin 2 → ℂ) : ℂ :=
  (∑ i : Fin 2, TauCeti.partialDeriv i (TauCeti.partialDeriv i p) z) -
    ∑ γ ∈ g2PosRoots 1,
      (2 * ((ag2Mult 1 m γ + ag2Mult 1 m ((2 : ℂ) • γ) : ℕ) : ℂ) / bilinPair γ z) *
        fderiv ℂ p z γ

/-- Definitional expansion of `ag2CMSLimit`. -/
theorem ag2CMSLimit_def (m : ℕ) (p : (Fin 2 → ℂ) → ℂ) (z : Fin 2 → ℂ) :
    ag2CMSLimit m p z =
      (∑ i : Fin 2, TauCeti.partialDeriv i (TauCeti.partialDeriv i p) z) -
        ∑ γ ∈ g2PosRoots 1,
          (2 * ((ag2Mult 1 m γ + ag2Mult 1 m ((2 : ℂ) • γ) : ℕ) : ℂ) / bilinPair γ z) *
            fderiv ℂ p z γ := by rfl

private noncomputable def ag2LimKappa (u₀ : Fin 2 → ℂ) : ℂ := by
  classical exact if u₀ ∈ g2ShortRoots 1 then 3 else 1

private lemma ag2LimKappa_of_mem_g2ShortRoots {u₀ : Fin 2 → ℂ} (hu : u₀ ∈ g2ShortRoots 1) :
    ag2LimKappa u₀ = 3 := by classical simp [ag2LimKappa, hu]

private lemma ag2LimKappa_of_mem_g2LongRoots {u₀ : Fin 2 → ℂ} (hu : u₀ ∈ g2LongRoots 1) :
    ag2LimKappa u₀ = 1 := by
  classical
  simp [ag2LimKappa, Finset.disjoint_left.mp (disjoint_g2LongRoots_g2ShortRoots one_ne_zero) hu]

private lemma ag2LimKappa_neg (u₀ : Fin 2 → ℂ) : ag2LimKappa (-u₀) = ag2LimKappa u₀ := by
  classical
  have hiff : -u₀ ∈ g2ShortRoots 1 ↔ u₀ ∈ g2ShortRoots 1 := by
    simp only [mem_g2ShortRoots]
    constructor <;> rintro ⟨i, hi | hi⟩ <;> refine ⟨i, ?_⟩
    · exact Or.inr (by linear_combination -hi)
    · exact Or.inl (by linear_combination -hi)
    · exact Or.inr (by rw [hi])
    · exact Or.inl (by rw [hi, neg_neg])
  simp [ag2LimKappa, hiff]

private noncomputable def ratLinFun (γ z : Fin 2 → ℂ) (c k ω : ℂ) : ℂ :=
  1 - c * ω / (bilinPair γ z - k * ω)

private lemma ratLinFun_zero (γ z : Fin 2 → ℂ) (c k : ℂ) : ratLinFun γ z c k 0 = 1 := by
  simp [ratLinFun]

private lemma hasDerivAt_ratLinFun {γ z : Fin 2 → ℂ} (hz : bilinPair γ z ≠ 0) (c k : ℂ) :
    HasDerivAt (ratLinFun γ z c k) (-(c / bilinPair γ z)) 0 := by
  have hd1 : HasDerivAt (fun ω : ℂ ↦ c * ω) c 0 := by
    simpa using (hasDerivAt_id' (0 : ℂ)).const_mul c
  have hd2 : HasDerivAt (fun ω : ℂ ↦ bilinPair γ z - k * ω) (0 - k) 0 :=
    (hasDerivAt_const (0 : ℂ) (bilinPair γ z)).fun_sub
      (by simpa using (hasDerivAt_id' (0 : ℂ)).const_mul k)
  refine ((hd1.fun_div hd2 (by simpa using hz)).const_sub (1 : ℂ)).congr_deriv ?_
  simp only [mul_zero, sub_zero, zero_mul]
  field_simp [hz]

private noncomputable def ratLinFun2 (γ z : Fin 2 → ℂ) (a₁ a₂ k₁ k₂ ω : ℂ) : ℂ :=
  ratLinFun γ z (a₁ * bilinPair γ γ) (k₁ * bilinPair γ γ) ω *
    ratLinFun γ z (a₂ * bilinPair γ γ) (k₂ * bilinPair γ γ) ω

private noncomputable def ratLinFun3 (γ z : Fin 2 → ℂ) (a₁ a₂ a₃ k₁ k₂ k₃ ω : ℂ) : ℂ :=
  ratLinFun2 γ z a₁ a₂ k₁ k₂ ω * ratLinFun γ z (a₃ * bilinPair γ γ) (k₃ * bilinPair γ γ) ω

private lemma ratLinFun2_zero (γ z : Fin 2 → ℂ) (a₁ a₂ k₁ k₂ : ℂ) :
    ratLinFun2 γ z a₁ a₂ k₁ k₂ 0 = 1 := by simp [ratLinFun2, ratLinFun_zero]

private lemma ratLinFun3_zero (γ z : Fin 2 → ℂ) (a₁ a₂ a₃ k₁ k₂ k₃ : ℂ) :
    ratLinFun3 γ z a₁ a₂ a₃ k₁ k₂ k₃ 0 = 1 := by simp [ratLinFun3, ratLinFun2_zero, ratLinFun_zero]

private noncomputable def ag2FirstCoeffLimFun (m : ℕ) (z u₀ : Fin 2 → ℂ) (ω : ℂ) : ℂ := by
  classical
  exact if u₀ ∈ g2ShortRoots 1 then
    3 *
      (∏ γ ∈ (g2ShortRoots 1).filter
          (fun γ ↦ bilinPair ((2 : ℂ) • u₀) (coroot ((2 : ℂ) • γ)) = 1),
        ratLinFun3 γ z (3 * (m : ℂ) + 2) (-(3 * (m : ℂ))) (3 * (m : ℂ) - 1) 0 (-2) 1 ω) *
      (∏ γ ∈ (g2LongRoots 1).filter
          (fun γ ↦ bilinPair ((2 : ℂ) • u₀) (coroot ((2 : ℂ) • γ)) = 1),
        ratLinFun γ z ((m : ℂ) * bilinPair γ γ) 0 ω) *
      ratLinFun2 u₀ z (3 * (m : ℂ) + 2) (3 * (m : ℂ)) 0 (-1) ω
  else if u₀ ∈ g2LongRoots 1 then
    (∏ γ ∈ (g2ShortRoots 1).filter
        (fun γ ↦ bilinPair ((2 : ℂ) • u₀) (coroot ((2 : ℂ) • γ)) = 3),
      ratLinFun3 γ z (3 * (m : ℂ) + 2) (3 * (m : ℂ) + 1) (3 * (m : ℂ)) 0 (-1) (-2) ω) *
      (∏ γ ∈ (g2LongRoots 1).filter
          (fun γ ↦ bilinPair ((2 : ℂ) • u₀) (coroot ((2 : ℂ) • γ)) = 1),
        ratLinFun γ z ((m : ℂ) * bilinPair γ γ) 0 ω) *
      ratLinFun2 u₀ z (m : ℂ) (m : ℂ) 0 (-1) ω
  else 0

private lemma bilinPair_g2Roots_ne_zero {z : Fin 2 → ℂ}
    (hz : ∀ γ ∈ g2PosRoots 1, bilinPair γ z ≠ 0) {γ₀ : Fin 2 → ℂ} (hγ : γ₀ ∈ g2Roots 1) :
    bilinPair γ₀ z ≠ 0 := by
  rcases mem_g2Roots.mp hγ with hL | hS
  · rcases mem_g2LongRoots.mp hL with ⟨i, rfl | rfl⟩
    · exact hz _ (mem_g2PosRoots.mpr (Or.inl (mem_g2LongPosRoots.mpr ⟨i, rfl⟩)))
    · rw [bilinPair_neg_left, neg_ne_zero]
      exact hz _ (mem_g2PosRoots.mpr (Or.inl (mem_g2LongPosRoots.mpr ⟨i, rfl⟩)))
  · rcases mem_g2ShortRoots.mp hS with ⟨i, rfl | rfl⟩
    · exact hz _ (mem_g2PosRoots.mpr (Or.inr (mem_g2ShortPosRoots.mpr ⟨i, rfl⟩)))
    · rw [bilinPair_neg_left, neg_ne_zero]
      exact hz _ (mem_g2PosRoots.mpr (Or.inr (mem_g2ShortPosRoots.mpr ⟨i, rfl⟩)))

private lemma ne_zero_of_mem_g2Roots {γ₀ : Fin 2 → ℂ} (hγ : γ₀ ∈ g2Roots 1) : γ₀ ≠ 0 := by
  apply ne_zero_of_bilinPair_self_ne_zero
  rcases mem_g2Roots.mp hγ with hL | hS
  · rw [bilinPair_self_of_mem_g2LongRoots hL]; norm_num
  · rw [bilinPair_self_of_mem_g2ShortRoots hS]; norm_num

private lemma neg_mem_g2Roots {u₀ : Fin 2 → ℂ} (hu : u₀ ∈ g2Roots 1) : -u₀ ∈ g2Roots 1 := by
  rcases mem_g2Roots.mp hu with hL | hS
  · refine mem_g2Roots.mpr (Or.inl (mem_g2LongRoots.mpr ?_))
    obtain ⟨i, rfl | rfl⟩ := mem_g2LongRoots.mp hL <;>
      [exact ⟨i, Or.inr rfl⟩; exact ⟨i, Or.inl (neg_neg _)⟩]
  · refine mem_g2Roots.mpr (Or.inr (mem_g2ShortRoots.mpr ?_))
    obtain ⟨i, rfl | rfl⟩ := mem_g2ShortRoots.mp hS <;>
      [exact ⟨i, Or.inr rfl⟩; exact ⟨i, Or.inl (neg_neg _)⟩]

private lemma ag2FirstCoeffLimFun_zero (m : ℕ) (z : Fin 2 → ℂ) {u₀ : Fin 2 → ℂ}
    (hu : u₀ ∈ g2Roots 1) : ag2FirstCoeffLimFun m z u₀ 0 = ag2LimKappa u₀ := by
  classical
  rcases mem_g2Roots.mp hu with hL | hS
  · have hns : u₀ ∉ g2ShortRoots 1 :=
      Finset.disjoint_left.mp (disjoint_g2LongRoots_g2ShortRoots one_ne_zero) hL
    simp only [ag2FirstCoeffLimFun, hns, hL, ↓reduceIte, ratLinFun_zero, ratLinFun2_zero,
      ratLinFun3_zero, mul_one, Finset.prod_const_one]
    exact (ag2LimKappa_of_mem_g2LongRoots hL).symm
  · simp only [ag2FirstCoeffLimFun, hS, ↓reduceIte, ratLinFun_zero, ratLinFun2_zero,
      ratLinFun3_zero, mul_one, Finset.prod_const_one]
    exact (ag2LimKappa_of_mem_g2ShortRoots hS).symm

private lemma g2ShortRoots_eq_image_smul (ω : ℂ) :
    g2ShortRoots ω = (g2ShortRoots 1).image (ω • ·) := by
  classical
  ext v; simp only [mem_g2ShortRoots, Finset.mem_image]
  constructor
  · rintro ⟨i, rfl | rfl⟩
    · exact ⟨ag2Beta 1 i, ⟨i, Or.inl rfl⟩, by rw [← ag2Beta_smul, mul_one]⟩
    · exact ⟨-ag2Beta 1 i, ⟨i, Or.inr rfl⟩, by rw [smul_neg, ← ag2Beta_smul, mul_one]⟩
  · rintro ⟨u, ⟨i, rfl | rfl⟩, rfl⟩
    · exact ⟨i, Or.inl (by rw [← ag2Beta_smul, mul_one])⟩
    · exact ⟨i, Or.inr (by rw [smul_neg, ← ag2Beta_smul, mul_one])⟩

private lemma g2LongRoots_eq_image_smul (ω : ℂ) :
    g2LongRoots ω = (g2LongRoots 1).image (ω • ·) := by
  classical
  ext v; simp only [mem_g2LongRoots, Finset.mem_image]
  constructor
  · rintro ⟨i, rfl | rfl⟩
    · exact ⟨ag2Alpha 1 i, ⟨i, Or.inl rfl⟩, by rw [← ag2Alpha_smul, mul_one]⟩
    · exact ⟨-ag2Alpha 1 i, ⟨i, Or.inr rfl⟩, by rw [smul_neg, ← ag2Alpha_smul, mul_one]⟩
  · rintro ⟨u, ⟨i, rfl | rfl⟩, rfl⟩
    · exact ⟨i, Or.inl (by rw [← ag2Alpha_smul, mul_one])⟩
    · exact ⟨i, Or.inr (by rw [smul_neg, ← ag2Alpha_smul, mul_one])⟩

private lemma g2Roots_eq_image_smul (ω : ℂ) : g2Roots ω = (g2Roots 1).image (ω • ·) := by
  classical
  rw [g2Roots_def, g2Roots_def, g2LongRoots_eq_image_smul, g2ShortRoots_eq_image_smul,
    Finset.image_union]

private lemma twoG2Shifts_eq_image_smul (ω : ℂ) :
    twoG2Shifts ω = (g2Roots 1).image (fun u₀ ↦ (2 : ℂ) • (ω • u₀)) := by
  classical rw [twoG2Shifts_def, g2Roots_eq_image_smul, Finset.image_image]; rfl

private lemma zero_notMem_twoG2Shifts {ω : ℂ} (hω : ω ≠ 0) : (0 : Fin 2 → ℂ) ∉ twoG2Shifts ω := by
  intro h0; rw [twoG2Shifts_eq_image_smul] at h0
  obtain ⟨u₀, hu₀, hu0⟩ := Finset.mem_image.mp h0; rw [smul_smul] at hu0
  exact ne_zero_of_mem_g2Roots hu₀
    ((smul_eq_zero.mp hu0).resolve_left (mul_ne_zero (by norm_num) hω))

private lemma bilinPair_coroot_two_smul_scale {ω : ℂ} (hω : ω ≠ 0) (u₀ γ₀ : Fin 2 → ℂ) :
    bilinPair ((2 : ℂ) • (ω • u₀)) (coroot ((2 : ℂ) • (ω • γ₀))) =
      bilinPair ((2 : ℂ) • u₀) (coroot ((2 : ℂ) • γ₀)) := by
  rw [bilinPair_coroot_two_smul, bilinPair_coroot_two_smul, bilinPair_smul_left,
    bilinPair_smul_left, bilinPair_smul_left, bilinPair_smul_right, bilinPair_smul_right,
    bilinPair_smul_left]
  field_simp [hω]

private lemma prod_filter_image_smul {ω : ℂ} (hω : ω ≠ 0) (S₁ Sω : Finset (Fin 2 → ℂ))
    (himg : Sω = S₁.image (ω • ·)) (p q : (Fin 2 → ℂ) → Prop) [DecidablePred p]
    [DecidablePred q] (hpq : ∀ γ₀, q γ₀ ↔ p (ω • γ₀)) (F : (Fin 2 → ℂ) → RatFuncn 2) :
    ∏ γ ∈ Sω.filter p, F γ = ∏ γ₀ ∈ S₁.filter q, F (ω • γ₀) := by
  refine Finset.prod_nbij' (fun γ ↦ ω⁻¹ • γ) (fun γ₀ ↦ ω • γ₀) ?_ ?_
    (fun γ _ ↦ smul_inv_smul₀ hω γ) (fun γ₀ _ ↦ inv_smul_smul₀ hω γ₀)
    (fun γ _ ↦ by rw [smul_inv_smul₀ hω])
  · intro γ hγ; obtain ⟨hγS, hγp⟩ := Finset.mem_filter.mp hγ; rw [himg] at hγS
    obtain ⟨γ₀, hγ₀S, hγeq⟩ := Finset.mem_image.mp hγS; rw [← hγeq, inv_smul_smul₀ hω]
    exact Finset.mem_filter.mpr ⟨hγ₀S, (hpq γ₀).mpr (by rwa [hγeq])⟩
  · intro γ₀ hγ₀; obtain ⟨hγ₀S, hγ₀q⟩ := Finset.mem_filter.mp hγ₀
    exact Finset.mem_filter.mpr
      ⟨by rw [himg]; exact Finset.mem_image_of_mem _ hγ₀S, (hpq γ₀).mp hγ₀q⟩

private lemma eventually_evalRatFunc_ratLinFactor_scale {z : Fin 2 → ℂ}
    (hz : ∀ γ ∈ g2PosRoots 1, bilinPair γ z ≠ 0) (γ₀ : Fin 2 → ℂ) (hγ : γ₀ ∈ g2Roots 1)
    (num₀ pole₀ : ℂ) : ∀ᶠ ω in 𝓝[≠] 0, MvPolynomial.eval z
        (IsFractionRing.den (MvPolynomial (Fin 2) ℂ) (ratLinFactor (ω • γ₀)
          (num₀ * bilinPair (ω • γ₀) (ω • γ₀)) (pole₀ * bilinPair (ω • γ₀) (ω • γ₀)))).1 ≠ 0 ∧
      evalRatFunc (ratLinFactor (ω • γ₀) (num₀ * bilinPair (ω • γ₀) (ω • γ₀))
        (pole₀ * bilinPair (ω • γ₀) (ω • γ₀))) z =
      ratLinFun γ₀ z (num₀ * bilinPair γ₀ γ₀) (pole₀ * bilinPair γ₀ γ₀) ω := by
  have hγ₀ : γ₀ ≠ 0 := ne_zero_of_mem_g2Roots hγ
  have hev_ne : ∀ᶠ ω in 𝓝[≠] 0, bilinPair γ₀ z - pole₀ * bilinPair γ₀ γ₀ * ω ≠ 0 :=
    nhdsWithin_le_nhds ((continuous_const.sub (continuous_const.mul continuous_id)).continuousAt
      |>.eventually_ne (by simpa using bilinPair_g2Roots_ne_zero hz hγ))
  filter_upwards [self_mem_nhdsWithin, hev_ne] with ω (hω : ω ≠ 0) hden
  rw [show ratLinFactor (ω • γ₀) (num₀ * bilinPair (ω • γ₀) (ω • γ₀))
        (pole₀ * bilinPair (ω • γ₀) (ω • γ₀)) =
      ratLinFactor γ₀ (num₀ * bilinPair γ₀ γ₀ * ω) (pole₀ * bilinPair γ₀ γ₀ * ω) by
    rw [bilinPair_smul_left, bilinPair_smul_right,
      show num₀ * (ω * (ω * bilinPair γ₀ γ₀)) = ω * (num₀ * bilinPair γ₀ γ₀ * ω) by ring,
      show pole₀ * (ω * (ω * bilinPair γ₀ γ₀)) = ω * (pole₀ * bilinPair γ₀ γ₀ * ω) by ring,
      ratLinFactor_smul hω]]
  exact ⟨evalRatFunc_den_ne_zero_ratLinFactor hγ₀ _ _ hden, evalRatFunc_ratLinFactor hγ₀ _ _ hden⟩

private lemma eventually_ratLin_all {z : Fin 2 → ℂ}
    (hz : ∀ γ ∈ g2PosRoots 1, bilinPair γ z ≠ 0) (num₀ pole₀ : ℂ) :
    ∀ᶠ ω in 𝓝[≠] 0, ∀ γ₀ ∈ g2Roots 1, MvPolynomial.eval z
        (IsFractionRing.den (MvPolynomial (Fin 2) ℂ) (ratLinFactor (ω • γ₀)
          (num₀ * bilinPair (ω • γ₀) (ω • γ₀)) (pole₀ * bilinPair (ω • γ₀) (ω • γ₀)))).1 ≠ 0 ∧
      evalRatFunc (ratLinFactor (ω • γ₀) (num₀ * bilinPair (ω • γ₀) (ω • γ₀))
        (pole₀ * bilinPair (ω • γ₀) (ω • γ₀))) z =
      ratLinFun γ₀ z (num₀ * bilinPair γ₀ γ₀) (pole₀ * bilinPair γ₀ γ₀) ω := by
  rw [Finset.eventually_all]
  exact fun γ₀ hγ₀ ↦ eventually_evalRatFunc_ratLinFactor_scale hz γ₀ hγ₀ num₀ pole₀

private lemma evalRatFunc_mul2_eq {n : ℕ} {z : Fin n → ℂ} {f₁ f₂ : RatFuncn n} {v₁ v₂ : ℂ}
    (h₁ : MvPolynomial.eval z (IsFractionRing.den (MvPolynomial (Fin n) ℂ) f₁).1 ≠ 0 ∧
      evalRatFunc f₁ z = v₁)
    (h₂ : MvPolynomial.eval z (IsFractionRing.den (MvPolynomial (Fin n) ℂ) f₂).1 ≠ 0 ∧
      evalRatFunc f₂ z = v₂) :
    MvPolynomial.eval z (IsFractionRing.den (MvPolynomial (Fin n) ℂ) (f₁ * f₂)).1 ≠ 0 ∧
      evalRatFunc (f₁ * f₂) z = v₁ * v₂ :=
  ⟨evalRatFunc_den_ne_zero_mul h₁.1 h₂.1, by rw [evalRatFunc_mul h₁.1 h₂.1, h₁.2, h₂.2]⟩

private lemma evalRatFunc_mul3_eq {n : ℕ} {z : Fin n → ℂ} {f₁ f₂ f₃ : RatFuncn n} {v₁ v₂ v₃ : ℂ}
    (h₁ : MvPolynomial.eval z (IsFractionRing.den (MvPolynomial (Fin n) ℂ) f₁).1 ≠ 0 ∧
      evalRatFunc f₁ z = v₁)
    (h₂ : MvPolynomial.eval z (IsFractionRing.den (MvPolynomial (Fin n) ℂ) f₂).1 ≠ 0 ∧
      evalRatFunc f₂ z = v₂)
    (h₃ : MvPolynomial.eval z (IsFractionRing.den (MvPolynomial (Fin n) ℂ) f₃).1 ≠ 0 ∧
      evalRatFunc f₃ z = v₃) :
    MvPolynomial.eval z (IsFractionRing.den (MvPolynomial (Fin n) ℂ) (f₁ * f₂ * f₃)).1 ≠ 0 ∧
      evalRatFunc (f₁ * f₂ * f₃) z = v₁ * v₂ * v₃ :=
  evalRatFunc_mul2_eq (evalRatFunc_mul2_eq h₁ h₂) h₃

private lemma evalRatFunc_prod_eq {n : ℕ} {ι : Type*} (s : Finset ι) {z : Fin n → ℂ}
    (f : ι → RatFuncn n) (v : ι → ℂ) (h : ∀ i ∈ s,
      MvPolynomial.eval z (IsFractionRing.den (MvPolynomial (Fin n) ℂ) (f i)).1 ≠ 0 ∧
        evalRatFunc (f i) z = v i) :
    MvPolynomial.eval z (IsFractionRing.den (MvPolynomial (Fin n) ℂ) (∏ i ∈ s, f i)).1 ≠ 0 ∧
      evalRatFunc (∏ i ∈ s, f i) z = ∏ i ∈ s, v i :=
  ⟨evalRatFunc_den_ne_zero_prod s f fun i hi ↦ (h i hi).1, by
    rw [evalRatFunc_prod s f fun i hi ↦ (h i hi).1]
    exact Finset.prod_congr rfl fun i hi ↦ (h i hi).2⟩

private lemma eventually_evalRatFunc_ag2FirstCoeff_eq (m : ℕ) {z : Fin 2 → ℂ}
    (hz : ∀ γ ∈ g2PosRoots 1, bilinPair γ z ≠ 0) : ∀ᶠ ω in 𝓝[≠] 0, ∀ u₀ ∈ g2Roots 1,
      MvPolynomial.eval z (IsFractionRing.den (MvPolynomial (Fin 2) ℂ)
        (ag2FirstCoeff ω m ((2 : ℂ) • (ω • u₀)))).1 ≠ 0 ∧
      evalRatFunc (ag2FirstCoeff ω m ((2 : ℂ) • (ω • u₀))) z = ag2FirstCoeffLimFun m z u₀ ω := by
  classical
  filter_upwards [self_mem_nhdsWithin, eventually_ratLin_all hz (3 * (m : ℂ) + 2) 0,
    eventually_ratLin_all hz (-(3 * (m : ℂ))) (-2), eventually_ratLin_all hz (3 * (m : ℂ) - 1) 1,
    eventually_ratLin_all hz (3 * (m : ℂ) + 1) (-1), eventually_ratLin_all hz (3 * (m : ℂ)) (-2),
    eventually_ratLin_all hz (3 * (m : ℂ)) (-1), eventually_ratLin_all hz (m : ℂ) 0,
    eventually_ratLin_all hz (m : ℂ) (-1)] with
    ω (hω : ω ≠ 0) h1 h2 h3 h4 h5 h6 h7 h8 u₀ hu₀
  simp only [zero_mul, one_mul, neg_one_mul] at h1 h3 h4 h6 h7 h8
  have hpL := evalRatFunc_prod_eq
    ((g2LongRoots 1).filter (fun γ₀ ↦ bilinPair ((2 : ℂ) • u₀) (coroot ((2 : ℂ) • γ₀)) = 1))
    _ _ fun γ₀ hγ₀ ↦ h7 γ₀ (mem_g2Roots.mpr (Or.inl (Finset.mem_filter.mp hγ₀).1))
  rcases mem_g2Roots.mp hu₀ with huL | huS
  · have huLω : ω • u₀ ∈ g2LongRoots ω :=
      (g2LongRoots_eq_image_smul ω).symm ▸ Finset.mem_image_of_mem _ huL
    have hu_ns : u₀ ∉ g2ShortRoots 1 :=
      Finset.disjoint_left.mp (disjoint_g2LongRoots_g2ShortRoots one_ne_zero) huL
    rw [ag2FirstCoeff_of_mem_g2LongRoots hω m huLω,
      prod_filter_image_smul hω _ _ (g2ShortRoots_eq_image_smul ω) _ _
        (fun _ ↦ by rw [bilinPair_coroot_two_smul_scale hω]),
      prod_filter_image_smul hω _ _ (g2LongRoots_eq_image_smul ω) _ _
        (fun _ ↦ by rw [bilinPair_coroot_two_smul_scale hω])]
    simp only [ag2FirstCoeffLimFun, hu_ns, huL, ↓reduceIte, ratLinFun3, ratLinFun2,
      zero_mul, neg_one_mul]
    have hpS := evalRatFunc_prod_eq
      ((g2ShortRoots 1).filter (fun γ₀ ↦ bilinPair ((2 : ℂ) • u₀) (coroot ((2 : ℂ) • γ₀)) = 3))
      _ _ fun γ₀ hγ₀ ↦
        have hγ₀G := mem_g2Roots.mpr (Or.inr (Finset.mem_filter.mp hγ₀).1)
        evalRatFunc_mul3_eq (h1 γ₀ hγ₀G) (h4 γ₀ hγ₀G) (h5 γ₀ hγ₀G)
    exact evalRatFunc_mul3_eq hpS hpL (evalRatFunc_mul2_eq (h7 u₀ hu₀) (h8 u₀ hu₀))
  · have huSω : ω • u₀ ∈ g2ShortRoots ω :=
      (g2ShortRoots_eq_image_smul ω).symm ▸ Finset.mem_image_of_mem _ huS
    rw [ag2FirstCoeff_of_mem_g2ShortRoots m huSω,
      prod_filter_image_smul hω _ _ (g2ShortRoots_eq_image_smul ω) _ _
        (fun _ ↦ by rw [bilinPair_coroot_two_smul_scale hω]),
      prod_filter_image_smul hω _ _ (g2LongRoots_eq_image_smul ω) _ _
        (fun _ ↦ by rw [bilinPair_coroot_two_smul_scale hω])]
    simp only [ag2FirstCoeffLimFun, huS, ↓reduceIte, ratLinFun3, ratLinFun2,
      zero_mul, one_mul, neg_one_mul]
    have hpS := evalRatFunc_prod_eq
      ((g2ShortRoots 1).filter (fun γ₀ ↦ bilinPair ((2 : ℂ) • u₀) (coroot ((2 : ℂ) • γ₀)) = 1))
      _ _ fun γ₀ hγ₀ ↦
        have hγ₀G := mem_g2Roots.mpr (Or.inr (Finset.mem_filter.mp hγ₀).1)
        evalRatFunc_mul3_eq (h1 γ₀ hγ₀G) (h2 γ₀ hγ₀G) (h3 γ₀ hγ₀G)
    have h3c : MvPolynomial.eval z
          (IsFractionRing.den (MvPolynomial (Fin 2) ℂ) (algebraMap ℂ (RatFuncn 2) 3)).1 ≠ 0 ∧
        evalRatFunc (algebraMap ℂ (RatFuncn 2) 3) z = 3 :=
      ⟨evalRatFunc_den_ne_zero_algebraMap_C 3 z, evalRatFunc_algebraMap_C 3 z⟩
    exact evalRatFunc_mul2_eq (evalRatFunc_mul3_eq h3c hpS hpL)
      (evalRatFunc_mul2_eq (h1 u₀ hu₀) (h6 u₀ hu₀))

private lemma hasDerivAt_finset_prod_of_eq_one {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (f' : ι → ℂ) (hf0 : ∀ i ∈ s, f i 0 = 1) (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) 0) :
    (∏ i ∈ s, f i 0) = 1 ∧ HasDerivAt (fun ω ↦ ∏ i ∈ s, f i ω) (∑ i ∈ s, f' i) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hasDerivAt_const]
  | insert a s ha ih =>
    obtain ⟨hs0, hsd⟩ := ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have ha0 := hf0 a (Finset.mem_insert_self a s)
    refine ⟨by rw [Finset.prod_insert ha, ha0, hs0, mul_one], ?_⟩
    rw [show (fun ω ↦ ∏ i ∈ insert a s, f i ω) = fun ω ↦ f a ω * ∏ i ∈ s, f i ω from
      funext fun _ ↦ Finset.prod_insert ha, Finset.sum_insert ha]
    have hmul := (hf a (Finset.mem_insert_self a s)).mul hsd
    rwa [ha0, hs0, mul_one, one_mul] at hmul

private lemma hasDerivAt_mul_two_of_eq_one {f g : ℂ → ℂ} {f' g' : ℂ} (hf0 : f 0 = 1)
    (hg0 : g 0 = 1) (hf : HasDerivAt f f' 0) (hg : HasDerivAt g g' 0) :
    HasDerivAt (fun ω ↦ f ω * g ω) (f' + g') 0 := by
  have h := hf.mul hg; rwa [hf0, hg0, mul_one, one_mul] at h

private lemma hasDerivAt_ratLinFun2 {γ z : Fin 2 → ℂ} (hz : bilinPair γ z ≠ 0)
    (a₁ a₂ k₁ k₂ s : ℂ) (hs : a₁ + a₂ = s) :
    HasDerivAt (ratLinFun2 γ z a₁ a₂ k₁ k₂) (-(s * (bilinPair γ γ / bilinPair γ z))) 0 := by
  have h := hasDerivAt_mul_two_of_eq_one (ratLinFun_zero γ z _ _) (ratLinFun_zero γ z _ _)
    (hasDerivAt_ratLinFun hz (a₁ * bilinPair γ γ) (k₁ * bilinPair γ γ))
    (hasDerivAt_ratLinFun hz (a₂ * bilinPair γ γ) (k₂ * bilinPair γ γ))
  refine h.congr_deriv ?_; rw [← hs]; ring

private lemma hasDerivAt_ratLinFun3 {γ z : Fin 2 → ℂ} (hz : bilinPair γ z ≠ 0)
    (a₁ a₂ a₃ k₁ k₂ k₃ s : ℂ) (hs : a₁ + a₂ + a₃ = s) :
    HasDerivAt (ratLinFun3 γ z a₁ a₂ a₃ k₁ k₂ k₃)
      (-(s * (bilinPair γ γ / bilinPair γ z))) 0 := by
  have h := hasDerivAt_mul_two_of_eq_one (ratLinFun2_zero γ z _ _ _ _)
    (ratLinFun_zero γ z _ _) (hasDerivAt_ratLinFun2 hz a₁ a₂ k₁ k₂ (a₁ + a₂) rfl)
    (hasDerivAt_ratLinFun hz (a₃ * bilinPair γ γ) (k₃ * bilinPair γ γ))
  refine h.congr_deriv ?_; rw [← hs]; ring

private lemma sum_filter_pos_neg_pair (A : Finset (Fin 2 → ℂ))
    (hdisj : Disjoint A (A.image Neg.neg)) (P : (Fin 2 → ℂ) → Prop) [DecidablePred P]
    (g : (Fin 2 → ℂ) → ℂ) (hg : ∀ γ, g (-γ) = -g γ) :
    ∑ γ ∈ (A ∪ A.image Neg.neg).filter P, g γ =
      ∑ γ₀ ∈ A, ((if P γ₀ then 1 else 0) - (if P (-γ₀) then 1 else 0)) * g γ₀ := by
  classical
  rw [Finset.filter_union, Finset.sum_union
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
    Finset.sum_filter, Finset.sum_filter,
    Finset.sum_image (fun x _ y _ hxy ↦ neg_injective hxy), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun γ₀ _ ↦ ?_; rw [hg γ₀]; split_ifs <;> ring

private lemma g2ShortPosRoots_disjoint_neg :
    Disjoint (g2ShortPosRoots 1) ((g2ShortPosRoots 1).image Neg.neg) :=
  (disjoint_ag2PosRoots_neg one_ne_zero).mono
    (Finset.subset_union_right.trans Finset.subset_union_left)
    (Finset.image_subset_image (Finset.subset_union_right.trans Finset.subset_union_left))

private lemma g2LongPosRoots_disjoint_neg :
    Disjoint (g2LongPosRoots 1) ((g2LongPosRoots 1).image Neg.neg) :=
  (disjoint_ag2PosRoots_neg one_ne_zero).mono
    (Finset.subset_union_left.trans Finset.subset_union_left)
    (Finset.image_subset_image (Finset.subset_union_left.trans Finset.subset_union_left))

private lemma ne_neg_of_ne_zero {γ : Fin 2 → ℂ} (hγ : γ ≠ 0) : γ ≠ -γ := fun heq ↦ by
  apply hγ; ext k; have hk := congrFun heq k; simp only [Pi.neg_apply] at hk
  simpa using (by linear_combination hk / 2 : γ k = 0)

private lemma bilinPair_coroot_two_smul_eq (u₀ γ₀ : Fin 2 → ℂ) :
    bilinPair ((2 : ℂ) • u₀) (coroot ((2 : ℂ) • γ₀)) = 2 * bilinPair u₀ γ₀ / bilinPair γ₀ γ₀ := by
  rw [bilinPair_coroot_two_smul, bilinPair_smul_left]

private lemma bilinPair_coroot_two_smul_neg_eq (u₀ γ₀ : Fin 2 → ℂ) :
    bilinPair ((2 : ℂ) • u₀) (coroot ((2 : ℂ) • (-γ₀))) =
      -(2 * bilinPair u₀ γ₀ / bilinPair γ₀ γ₀) := by
  rw [bilinPair_coroot_two_smul_eq, bilinPair_neg_right, bilinPair_neg_left,
    bilinPair_neg_right, neg_neg, mul_neg, neg_div]

private lemma ratio_id_same_orbit {u₀ γ₀ : Fin 2 → ℂ} (hγ₀ : γ₀ ≠ 0)
    (hself : bilinPair γ₀ γ₀ ≠ 0)
    (h1 : (2 * bilinPair u₀ γ₀ / bilinPair γ₀ γ₀ = 1) ∨
      (2 * bilinPair u₀ γ₀ / bilinPair γ₀ γ₀ = -1) ∨ u₀ = γ₀ ∨ u₀ = -γ₀) :
    (by classical
      exact (if bilinPair ((2 : ℂ) • u₀) (coroot ((2 : ℂ) • γ₀)) = 1 then (1 : ℂ) else 0) -
        (if bilinPair ((2 : ℂ) • u₀) (coroot ((2 : ℂ) • (-γ₀))) = 1 then 1 else 0) +
        (if u₀ = γ₀ then 2 else 0) - (if u₀ = -γ₀ then 2 else 0)) =
      2 * bilinPair u₀ γ₀ / bilinPair γ₀ γ₀ := by
  classical
  have hcor := bilinPair_coroot_two_smul_eq u₀ γ₀
  have hcor_neg := bilinPair_coroot_two_smul_neg_eq u₀ γ₀
  have hneg : γ₀ ≠ -γ₀ := ne_neg_of_ne_zero hγ₀
  rcases h1 with h | h | rfl | rfl
  · have hne1 : u₀ ≠ γ₀ := by rintro rfl; rw [mul_div_cancel_right₀ _ hself] at h; norm_num at h
    have hne2 : u₀ ≠ -γ₀ := by
      rintro rfl; rw [bilinPair_neg_left, mul_neg, neg_div, mul_div_cancel_right₀ _ hself] at h
      norm_num at h
    rw [hcor, hcor_neg, h]; simp [hne1, hne2]; norm_num
  · have hne1 : u₀ ≠ γ₀ := by rintro rfl; rw [mul_div_cancel_right₀ _ hself] at h; norm_num at h
    have hne2 : u₀ ≠ -γ₀ := by
      rintro rfl; rw [bilinPair_neg_left, mul_neg, neg_div, mul_div_cancel_right₀ _ hself] at h
      norm_num at h
    rw [hcor, hcor_neg, h]; simp [hne1, hne2]; norm_num
  · rw [hcor, hcor_neg, mul_div_cancel_right₀ _ hself]; simp [hneg]; norm_num
  · rw [hcor, hcor_neg, bilinPair_neg_left, mul_neg, neg_div, mul_div_cancel_right₀ _ hself]
    simp [hneg.symm]; norm_num

private lemma ratio_id_cross_orbit {u₀ γ₀ : Fin 2 → ℂ} {k : ℂ} (hk : k ≠ 0) (hk2 : k + k ≠ 0)
    (h1 : (2 * bilinPair u₀ γ₀ / bilinPair γ₀ γ₀ = k) ∨
      (2 * bilinPair u₀ γ₀ / bilinPair γ₀ γ₀ = -k) ∨
      (2 * bilinPair u₀ γ₀ / bilinPair γ₀ γ₀ = 0)) :
    (by classical
      exact k * ((if bilinPair ((2 : ℂ) • u₀) (coroot ((2 : ℂ) • γ₀)) = k then (1 : ℂ) else 0) -
        (if bilinPair ((2 : ℂ) • u₀) (coroot ((2 : ℂ) • (-γ₀))) = k then 1 else 0))) =
      2 * bilinPair u₀ γ₀ / bilinPair γ₀ γ₀ := by
  classical
  have hnegk : -k ≠ k := fun h ↦ hk2 (by linear_combination -h)
  rw [bilinPair_coroot_two_smul_eq, bilinPair_coroot_two_smul_neg_eq]
  rcases h1 with h | h | h <;> rw [h]
  · simp [hnegk]
  · simp [hnegk]
  · simp [hk.symm]

private lemma ratio_neg_left_same {x γ₀ : Fin 2 → ℂ}
    (h : (2 * bilinPair x γ₀ / bilinPair γ₀ γ₀ = 1) ∨
      (2 * bilinPair x γ₀ / bilinPair γ₀ γ₀ = -1) ∨ x = γ₀ ∨ x = -γ₀) :
    (2 * bilinPair (-x) γ₀ / bilinPair γ₀ γ₀ = 1) ∨
      (2 * bilinPair (-x) γ₀ / bilinPair γ₀ γ₀ = -1) ∨ -x = γ₀ ∨ -x = -γ₀ := by
  rw [bilinPair_neg_left, mul_neg, neg_div]
  rcases h with h | h | rfl | rfl
  · exact Or.inr (Or.inl (by rw [h]))
  · exact Or.inl (by rw [h, neg_neg])
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact Or.inr (Or.inr (Or.inl (neg_neg _)))

private lemma ratio_neg_left_cross {x γ₀ : Fin 2 → ℂ} {k : ℂ}
    (h : (2 * bilinPair x γ₀ / bilinPair γ₀ γ₀ = k) ∨
      (2 * bilinPair x γ₀ / bilinPair γ₀ γ₀ = -k) ∨
      (2 * bilinPair x γ₀ / bilinPair γ₀ γ₀ = 0)) :
    (2 * bilinPair (-x) γ₀ / bilinPair γ₀ γ₀ = k) ∨
      (2 * bilinPair (-x) γ₀ / bilinPair γ₀ γ₀ = -k) ∨
      (2 * bilinPair (-x) γ₀ / bilinPair γ₀ γ₀ = 0) := by
  rw [bilinPair_neg_left, mul_neg, neg_div]
  rcases h with h | h | h
  · exact Or.inr (Or.inl (by rw [h]))
  · exact Or.inl (by rw [h, neg_neg])
  · exact Or.inr (Or.inr (by rw [h, neg_zero]))

private lemma g2Short_ratio_id {u₀ γ₀ : Fin 2 → ℂ} (hu : u₀ ∈ g2ShortRoots 1)
    (hγ : γ₀ ∈ g2ShortPosRoots 1) :
    (by classical
      exact (if bilinPair ((2 : ℂ) • u₀) (coroot ((2 : ℂ) • γ₀)) = 1 then (1 : ℂ) else 0) -
        (if bilinPair ((2 : ℂ) • u₀) (coroot ((2 : ℂ) • (-γ₀))) = 1 then 1 else 0) +
        (if u₀ = γ₀ then 2 else 0) - (if u₀ = -γ₀ then 2 else 0)) =
      2 * bilinPair u₀ γ₀ / bilinPair γ₀ γ₀ := by
  refine ratio_id_same_orbit (ne_zero_of_mem_g2Roots (mem_g2Roots.mpr (Or.inr
    (by rw [g2ShortRoots_def]; exact Finset.mem_union_left _ hγ)))) ?_ ?_
  · obtain ⟨j, rfl⟩ := mem_g2ShortPosRoots.mp hγ; simp
  · have hpos : ∀ i j : Fin 3, (2 * bilinPair (ag2Beta 1 i) (ag2Beta 1 j) /
        bilinPair (ag2Beta 1 j) (ag2Beta 1 j) = 1) ∨
        (2 * bilinPair (ag2Beta 1 i) (ag2Beta 1 j) /
          bilinPair (ag2Beta 1 j) (ag2Beta 1 j) = -1) ∨
        ag2Beta 1 i = ag2Beta 1 j ∨ ag2Beta 1 i = -ag2Beta 1 j := fun i j ↦ by
      by_cases hij : i = j
      · subst hij; exact Or.inr (Or.inr (Or.inl rfl))
      · fin_cases i <;> fin_cases j <;>
          simp_all only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, not_true_eq_false,
            bilinPair_ag2Beta_self, one_pow, div_one, bilinPair_ag2Beta_zero_one,
            bilinPair_ag2Beta_one_two, bilinPair_ag2Beta_zero_two] <;>
          (try (rw [bilinPair_comm]; simp only [bilinPair_ag2Beta_zero_one,
            bilinPair_ag2Beta_one_two, bilinPair_ag2Beta_zero_two])) <;>
          norm_num
    obtain ⟨i, rfl | rfl⟩ := mem_g2ShortRoots.mp hu <;> obtain ⟨j, rfl⟩ := mem_g2ShortPosRoots.mp hγ
    · exact hpos i j
    · exact ratio_neg_left_same (hpos i j)

private lemma g2Long_long_ratio_id {u₀ γ₀ : Fin 2 → ℂ} (hu : u₀ ∈ g2LongRoots 1)
    (hγ : γ₀ ∈ g2LongPosRoots 1) :
    (by classical
      exact (if bilinPair ((2 : ℂ) • u₀) (coroot ((2 : ℂ) • γ₀)) = 1 then (1 : ℂ) else 0) -
        (if bilinPair ((2 : ℂ) • u₀) (coroot ((2 : ℂ) • (-γ₀))) = 1 then 1 else 0) +
        (if u₀ = γ₀ then 2 else 0) - (if u₀ = -γ₀ then 2 else 0)) =
      2 * bilinPair u₀ γ₀ / bilinPair γ₀ γ₀ := by
  refine ratio_id_same_orbit (ne_zero_of_mem_g2Roots (mem_g2Roots.mpr (Or.inl
    (by rw [g2LongRoots_def]; exact Finset.mem_union_left _ hγ)))) ?_ ?_
  · obtain ⟨j, rfl⟩ := mem_g2LongPosRoots.mp hγ; simp
  · have hpos : ∀ i j : Fin 3, (2 * bilinPair (ag2Alpha 1 i) (ag2Alpha 1 j) /
        bilinPair (ag2Alpha 1 j) (ag2Alpha 1 j) = 1) ∨
        (2 * bilinPair (ag2Alpha 1 i) (ag2Alpha 1 j) /
          bilinPair (ag2Alpha 1 j) (ag2Alpha 1 j) = -1) ∨
        ag2Alpha 1 i = ag2Alpha 1 j ∨ ag2Alpha 1 i = -ag2Alpha 1 j := fun i j ↦ by
      by_cases hij : i = j
      · subst hij; exact Or.inr (Or.inr (Or.inl rfl))
      · fin_cases i <;> fin_cases j <;>
          simp_all only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, not_true_eq_false,
            bilinPair_ag2Alpha_self, one_pow, mul_one, bilinPair_ag2Alpha_zero_one,
            bilinPair_ag2Alpha_one_two, bilinPair_ag2Alpha_zero_two] <;>
          (try (rw [bilinPair_comm]; simp only [bilinPair_ag2Alpha_zero_one,
            bilinPair_ag2Alpha_one_two, bilinPair_ag2Alpha_zero_two])) <;>
          norm_num
    obtain ⟨i, rfl | rfl⟩ := mem_g2LongRoots.mp hu <;> obtain ⟨j, rfl⟩ := mem_g2LongPosRoots.mp hγ
    · exact hpos i j
    · exact ratio_neg_left_same (hpos i j)

private lemma g2Short_long_ratio_id {u₀ γ₀ : Fin 2 → ℂ} (hu : u₀ ∈ g2ShortRoots 1)
    (hγ : γ₀ ∈ g2LongPosRoots 1) :
    (by classical
      exact (if bilinPair ((2 : ℂ) • u₀) (coroot ((2 : ℂ) • γ₀)) = 1 then (1 : ℂ) else 0) -
        (if bilinPair ((2 : ℂ) • u₀) (coroot ((2 : ℂ) • (-γ₀))) = 1 then 1 else 0)) =
      2 * bilinPair u₀ γ₀ / bilinPair γ₀ γ₀ := by
  have hpos : ∀ i j : Fin 3,
      (2 * bilinPair (ag2Beta 1 i) (ag2Alpha 1 j) / bilinPair (ag2Alpha 1 j) (ag2Alpha 1 j) = 1) ∨
      (2 * bilinPair (ag2Beta 1 i) (ag2Alpha 1 j) /
        bilinPair (ag2Alpha 1 j) (ag2Alpha 1 j) = -1) ∨
      (2 * bilinPair (ag2Beta 1 i) (ag2Alpha 1 j) /
        bilinPair (ag2Alpha 1 j) (ag2Alpha 1 j) = 0) := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      bilinPair_ag2Alpha_self, one_pow, mul_one, bilinPair_ag2Beta_ag2Alpha_same] <;>
      (try (rw [bilinPair_comm]; simp only [bilinPair_ag2Alpha_zero_ag2Beta_one,
        bilinPair_ag2Alpha_zero_ag2Beta_two, bilinPair_ag2Alpha_one_ag2Beta_zero,
        bilinPair_ag2Alpha_one_ag2Beta_two, bilinPair_ag2Alpha_two_ag2Beta_zero,
        bilinPair_ag2Alpha_two_ag2Beta_one])) <;>
      norm_num
  simpa only [one_mul] using ratio_id_cross_orbit (k := 1) one_ne_zero (by norm_num) (by
    obtain ⟨i, rfl | rfl⟩ := mem_g2ShortRoots.mp hu <;> obtain ⟨j, rfl⟩ := mem_g2LongPosRoots.mp hγ
    · exact hpos i j
    · exact ratio_neg_left_cross (hpos i j))

private lemma g2Long_short_ratio_id {u₀ γ₀ : Fin 2 → ℂ} (hu : u₀ ∈ g2LongRoots 1)
    (hγ : γ₀ ∈ g2ShortPosRoots 1) :
    (by classical
      exact 3 * ((if bilinPair ((2 : ℂ) • u₀) (coroot ((2 : ℂ) • γ₀)) = 3 then (1 : ℂ) else 0) -
        (if bilinPair ((2 : ℂ) • u₀) (coroot ((2 : ℂ) • (-γ₀))) = 3 then 1 else 0))) =
      2 * bilinPair u₀ γ₀ / bilinPair γ₀ γ₀ := by
  have hpos : ∀ i j : Fin 3,
      (2 * bilinPair (ag2Alpha 1 i) (ag2Beta 1 j) / bilinPair (ag2Beta 1 j) (ag2Beta 1 j) = 3) ∨
      (2 * bilinPair (ag2Alpha 1 i) (ag2Beta 1 j) /
        bilinPair (ag2Beta 1 j) (ag2Beta 1 j) = -3) ∨
      (2 * bilinPair (ag2Alpha 1 i) (ag2Beta 1 j) /
        bilinPair (ag2Beta 1 j) (ag2Beta 1 j) = 0) := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      bilinPair_ag2Beta_self, one_pow, div_one, bilinPair_ag2Alpha_ag2Beta_same,
      bilinPair_ag2Alpha_zero_ag2Beta_one, bilinPair_ag2Alpha_zero_ag2Beta_two,
      bilinPair_ag2Alpha_one_ag2Beta_zero, bilinPair_ag2Alpha_one_ag2Beta_two,
      bilinPair_ag2Alpha_two_ag2Beta_zero, bilinPair_ag2Alpha_two_ag2Beta_one] <;>
      norm_num
  refine ratio_id_cross_orbit (k := 3) (by norm_num) (by norm_num) ?_
  obtain ⟨i, rfl | rfl⟩ := mem_g2LongRoots.mp hu <;> obtain ⟨j, rfl⟩ := mem_g2ShortPosRoots.mp hγ
  · exact hpos i j
  · exact ratio_neg_left_cross (hpos i j)

private lemma sum_self_pos_neg_pair (A : Finset (Fin 2 → ℂ))
    (hdisj : Disjoint A (A.image Neg.neg)) {u₀ : Fin 2 → ℂ} (hu_ne : u₀ ≠ -u₀)
    (hu_mem : u₀ ∈ A ∨ -u₀ ∈ A) (g : (Fin 2 → ℂ) → ℂ) (hg : ∀ γ, g (-γ) = -g γ) :
    2 * g u₀ =
      ∑ γ₀ ∈ A, ((if u₀ = γ₀ then (2 : ℂ) else 0) - (if u₀ = -γ₀ then 2 else 0)) * g γ₀ := by
  classical
  rcases hu_mem with hu_pos | hu_neg
  · rw [Finset.sum_eq_single u₀]
    · simp [hu_ne]
    · intro γ₀ hγ₀ hne
      have hne2 : u₀ ≠ -γ₀ := fun heq ↦
        Finset.disjoint_left.mp hdisj (heq ▸ hu_pos) (Finset.mem_image_of_mem _ hγ₀)
      simp [hne.symm, hne2]
    · intro h; exact (h hu_pos).elim
  · rw [Finset.sum_eq_single (-u₀)]
    · simp [hu_ne, neg_neg, hg]
    · intro γ₀ hγ₀ hne
      have hne1 : u₀ ≠ γ₀ := fun heq ↦ Finset.disjoint_left.mp hdisj
        (heq ▸ hγ₀) (Finset.mem_image.mpr ⟨-u₀, hu_neg, neg_neg _⟩)
      simp [hne1, show u₀ ≠ -γ₀ from fun heq ↦ hne (by rw [heq, neg_neg])]
    · intro h; exact (h hu_neg).elim

private lemma sum_filter_pos_neg_noSelf {z u₀ : Fin 2 → ℂ} (A : Finset (Fin 2 → ℂ))
    (hdisj : Disjoint A (A.image Neg.neg)) (P : (Fin 2 → ℂ) → Prop) [DecidablePred P]
    (hbil : ∀ γ ∈ A, bilinPair γ γ ≠ 0) (c k : ℂ) (M : (Fin 2 → ℂ) → ℂ)
    (hM : ∀ γ₀ ∈ A, M γ₀ = c)
    (hrat : ∀ γ₀ ∈ A, k * ((if P γ₀ then (1 : ℂ) else 0) - (if P (-γ₀) then 1 else 0)) =
      2 * bilinPair u₀ γ₀ / bilinPair γ₀ γ₀) :
    (∑ γ ∈ (A ∪ A.image Neg.neg).filter P, -(c * k * (bilinPair γ γ / bilinPair γ z))) =
      -2 * ∑ γ₀ ∈ A, M γ₀ * bilinPair u₀ γ₀ / bilinPair γ₀ z := by
  classical
  have hg_neg : ∀ γ : Fin 2 → ℂ, bilinPair (-γ) (-γ) / bilinPair (-γ) z =
      -(bilinPair γ γ / bilinPair γ z) := fun γ ↦ by simp [div_neg]
  rw [sum_filter_pos_neg_pair A hdisj P _ (fun γ ↦ by rw [hg_neg]; ring), Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ₀ hγ₀ ↦ ?_
  calc ((if P γ₀ then (1 : ℂ) else 0) - (if P (-γ₀) then 1 else 0)) *
        -(c * k * (bilinPair γ₀ γ₀ / bilinPair γ₀ z))
      = -c * (k * ((if P γ₀ then (1 : ℂ) else 0) - (if P (-γ₀) then 1 else 0))) *
          (bilinPair γ₀ γ₀ / bilinPair γ₀ z) := by ring
    _ = -2 * (M γ₀ * bilinPair u₀ γ₀ / bilinPair γ₀ z) := by
        rw [hrat γ₀ hγ₀, hM γ₀ hγ₀]; field_simp [hbil γ₀ hγ₀]

private lemma sum_filter_pos_neg_withSelf {z u₀ : Fin 2 → ℂ} (A : Finset (Fin 2 → ℂ))
    (hdisj : Disjoint A (A.image Neg.neg)) (P : (Fin 2 → ℂ) → Prop) [DecidablePred P]
    (hbil : ∀ γ ∈ A, bilinPair γ γ ≠ 0) (hu_ne : u₀ ≠ -u₀) (hu_mem : u₀ ∈ A ∨ -u₀ ∈ A)
    (c : ℂ) (M : (Fin 2 → ℂ) → ℂ) (hM : ∀ γ₀ ∈ A, M γ₀ = c)
    (hrat : ∀ γ₀ ∈ A, ((if P γ₀ then (1 : ℂ) else 0) - (if P (-γ₀) then 1 else 0) +
        (if u₀ = γ₀ then 2 else 0) - (if u₀ = -γ₀ then 2 else 0)) =
      2 * bilinPair u₀ γ₀ / bilinPair γ₀ γ₀) :
    (∑ γ ∈ (A ∪ A.image Neg.neg).filter P, -(c * (bilinPair γ γ / bilinPair γ z))) +
        -(2 * c * (bilinPair u₀ u₀ / bilinPair u₀ z)) =
      -2 * ∑ γ₀ ∈ A, M γ₀ * bilinPair u₀ γ₀ / bilinPair γ₀ z := by
  classical
  have hg_neg : ∀ γ : Fin 2 → ℂ, bilinPair (-γ) (-γ) / bilinPair (-γ) z =
      -(bilinPair γ γ / bilinPair γ z) := fun γ ↦ by simp [div_neg]
  have hself := sum_self_pos_neg_pair A hdisj hu_ne hu_mem
    (fun γ ↦ bilinPair γ γ / bilinPair γ z) hg_neg
  have hself' : -(2 * c * (bilinPair u₀ u₀ / bilinPair u₀ z)) = -c * ∑ γ₀ ∈ A,
      ((if u₀ = γ₀ then (2 : ℂ) else 0) - (if u₀ = -γ₀ then 2 else 0)) *
        (bilinPair γ₀ γ₀ / bilinPair γ₀ z) := by rw [← hself]; ring
  rw [sum_filter_pos_neg_pair A hdisj P _ (fun γ ↦ by rw [hg_neg]; ring), hself',
    show (∑ γ₀ ∈ A, ((if P γ₀ then (1 : ℂ) else 0) - (if P (-γ₀) then 1 else 0)) *
        -(c * (bilinPair γ₀ γ₀ / bilinPair γ₀ z))) =
      -c * ∑ γ₀ ∈ A, ((if P γ₀ then (1 : ℂ) else 0) - (if P (-γ₀) then 1 else 0)) *
        (bilinPair γ₀ γ₀ / bilinPair γ₀ z) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    ← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ₀ hγ₀ ↦ ?_
  calc -c * (((if P γ₀ then (1 : ℂ) else 0) - (if P (-γ₀) then 1 else 0)) *
          (bilinPair γ₀ γ₀ / bilinPair γ₀ z) +
        ((if u₀ = γ₀ then (2 : ℂ) else 0) - (if u₀ = -γ₀ then 2 else 0)) *
          (bilinPair γ₀ γ₀ / bilinPair γ₀ z))
      = -c * ((if P γ₀ then (1 : ℂ) else 0) - (if P (-γ₀) then 1 else 0) +
          (if u₀ = γ₀ then 2 else 0) - (if u₀ = -γ₀ then 2 else 0)) *
          (bilinPair γ₀ γ₀ / bilinPair γ₀ z) := by ring
    _ = -2 * (M γ₀ * bilinPair u₀ γ₀ / bilinPair γ₀ z) := by
        rw [hrat γ₀ hγ₀, hM γ₀ hγ₀]; field_simp [hbil γ₀ hγ₀]

private lemma hasDerivAt_ag2FirstCoeffLimFun (m : ℕ) {z u₀ : Fin 2 → ℂ}
    (hz : ∀ γ ∈ g2PosRoots 1, bilinPair γ z ≠ 0) (hu : u₀ ∈ g2Roots 1) :
    HasDerivAt (ag2FirstCoeffLimFun m z u₀)
      (-2 * ag2LimKappa u₀ * ∑ γ₀ ∈ g2PosRoots 1,
        ((ag2Mult 1 m γ₀ + ag2Mult 1 m ((2 : ℂ) • γ₀) : ℕ) : ℂ) *
          bilinPair u₀ γ₀ / bilinPair γ₀ z) 0 := by
  classical
  have hz_all : ∀ γ ∈ g2Roots 1, bilinPair γ z ≠ 0 := fun _ hγ ↦ bilinPair_g2Roots_ne_zero hz hγ
  have hdisjPos : Disjoint (g2LongPosRoots 1) (g2ShortPosRoots 1) :=
    (disjoint_g2LongRoots_g2ShortRoots one_ne_zero).mono
      (by rw [g2LongRoots_def]; exact Finset.subset_union_left)
      (by rw [g2ShortRoots_def]; exact Finset.subset_union_left)
  have hmult_S : ∀ γ₀ ∈ g2ShortPosRoots 1,
      ((ag2Mult 1 m γ₀ + ag2Mult 1 m ((2 : ℂ) • γ₀) : ℕ) : ℂ) = 3 * (m : ℂ) + 1 := fun _ h ↦ by
    obtain ⟨_, rfl⟩ := mem_g2ShortPosRoots.mp h
    rw [ag2Mult_ag2Beta one_ne_zero, ag2Mult_two_smul_ag2Beta one_ne_zero]; push_cast; ring
  have hmult_L : ∀ γ₀ ∈ g2LongPosRoots 1,
      ((ag2Mult 1 m γ₀ + ag2Mult 1 m ((2 : ℂ) • γ₀) : ℕ) : ℂ) = (m : ℂ) := fun _ h ↦ by
    obtain ⟨_, rfl⟩ := mem_g2LongPosRoots.mp h
    rw [ag2Mult_ag2Alpha, ag2Mult_two_smul_ag2Alpha one_ne_zero]; simp
  have hbilS_ne : ∀ γ₀ ∈ g2ShortPosRoots 1, bilinPair γ₀ γ₀ ≠ 0 := fun _ h ↦ by
    obtain ⟨_, rfl⟩ := mem_g2ShortPosRoots.mp h; simp
  have hbilL_ne : ∀ γ₀ ∈ g2LongPosRoots 1, bilinPair γ₀ γ₀ ≠ 0 := fun _ h ↦ by
    obtain ⟨_, rfl⟩ := mem_g2LongPosRoots.mp h; simp
  have hu_ne : u₀ ≠ -u₀ := ne_neg_of_ne_zero (ne_zero_of_mem_g2Roots hu)
  have hprodL := hasDerivAt_finset_prod_of_eq_one
    ((g2LongRoots 1).filter (fun γ ↦ bilinPair ((2 : ℂ) • u₀) (coroot ((2 : ℂ) • γ)) = 1))
    (fun γ ω ↦ ratLinFun γ z ((m : ℂ) * bilinPair γ γ) 0 ω)
    (fun γ ↦ -((m : ℂ) * (bilinPair γ γ / bilinPair γ z))) (fun _ _ ↦ ratLinFun_zero _ _ _ _)
    (fun γ hγ ↦ by
      have hγz := hz_all γ (mem_g2Roots.mpr (Or.inl (Finset.mem_filter.mp hγ).1))
      convert hasDerivAt_ratLinFun hγz ((m : ℂ) * bilinPair γ γ) 0 using 1; ring)
  rcases mem_g2Roots.mp hu with huL | huS
  · have hns : u₀ ∉ g2ShortRoots 1 :=
      Finset.disjoint_left.mp (disjoint_g2LongRoots_g2ShortRoots one_ne_zero) huL
    rw [show ag2FirstCoeffLimFun m z u₀ = fun ω ↦
        (∏ γ ∈ (g2ShortRoots 1).filter
            (fun γ ↦ bilinPair ((2 : ℂ) • u₀) (coroot ((2 : ℂ) • γ)) = 3),
          ratLinFun3 γ z (3 * (m : ℂ) + 2) (3 * (m : ℂ) + 1) (3 * (m : ℂ)) 0 (-1) (-2) ω) *
        (∏ γ ∈ (g2LongRoots 1).filter
            (fun γ ↦ bilinPair ((2 : ℂ) • u₀) (coroot ((2 : ℂ) • γ)) = 1),
          ratLinFun γ z ((m : ℂ) * bilinPair γ γ) 0 ω) *
        ratLinFun2 u₀ z (m : ℂ) (m : ℂ) 0 (-1) ω from funext fun _ ↦ by
      simp only [ag2FirstCoeffLimFun, hns, huL, ↓reduceIte]]
    have hprodS := hasDerivAt_finset_prod_of_eq_one
      ((g2ShortRoots 1).filter (fun γ ↦ bilinPair ((2 : ℂ) • u₀) (coroot ((2 : ℂ) • γ)) = 3))
      (fun γ ↦ ratLinFun3 γ z (3 * (m : ℂ) + 2) (3 * (m : ℂ) + 1) (3 * (m : ℂ)) 0 (-1) (-2))
      (fun γ ↦ -((3 * (m : ℂ) + 1) * 3 * (bilinPair γ γ / bilinPair γ z)))
      (fun _ _ ↦ ratLinFun3_zero _ _ _ _ _ _ _ _)
      (fun γ hγ ↦ hasDerivAt_ratLinFun3
        (hz_all γ (mem_g2Roots.mpr (Or.inr (Finset.mem_filter.mp hγ).1)))
        (3 * (m : ℂ) + 2) (3 * (m : ℂ) + 1) (3 * (m : ℂ)) 0 (-1) (-2)
        ((3 * (m : ℂ) + 1) * 3) (by ring))
    have hSL := hasDerivAt_mul_two_of_eq_one hprodS.1 hprodL.1 hprodS.2 hprodL.2
    have hprodSL := hSL.mul
      (hasDerivAt_ratLinFun2 (hz_all u₀ hu) (m : ℂ) (m : ℂ) 0 (-1) (2 * (m : ℂ)) (by ring))
    rw [hprodS.1, hprodL.1, mul_one, ratLinFun2_zero, one_mul, mul_one] at hprodSL
    convert hprodSL using 1
    rw [ag2LimKappa_of_mem_g2LongRoots huL, g2PosRoots_def, Finset.sum_union hdisjPos, mul_add]
    have hu_mem : u₀ ∈ g2LongPosRoots 1 ∨ -u₀ ∈ g2LongPosRoots 1 := by
      rcases mem_g2LongRoots.mp huL with ⟨i, rfl | rfl⟩ <;>
        [exact Or.inl (mem_g2LongPosRoots.mpr ⟨i, rfl⟩);
         exact Or.inr (by rw [neg_neg]; exact mem_g2LongPosRoots.mpr ⟨i, rfl⟩)]
    have hS_sum := sum_filter_pos_neg_noSelf (z := z) (u₀ := u₀) (g2ShortPosRoots 1)
      g2ShortPosRoots_disjoint_neg (fun γ ↦ bilinPair ((2 : ℂ) • u₀) (coroot ((2 : ℂ) • γ)) = 3)
      hbilS_ne (3 * (m : ℂ) + 1) 3 _ hmult_S (fun γ₀ hγ₀ ↦ g2Long_short_ratio_id huL hγ₀)
    have hL_sum := sum_filter_pos_neg_withSelf (z := z) (u₀ := u₀) (g2LongPosRoots 1)
      g2LongPosRoots_disjoint_neg (fun γ ↦ bilinPair ((2 : ℂ) • u₀) (coroot ((2 : ℂ) • γ)) = 1)
      hbilL_ne hu_ne hu_mem (m : ℂ) _ hmult_L (fun γ₀ hγ₀ ↦ g2Long_long_ratio_id huL hγ₀)
    rw [← g2ShortRoots_def] at hS_sum; rw [← g2LongRoots_def] at hL_sum
    linear_combination -(hS_sum + hL_sum)
  · rw [show ag2FirstCoeffLimFun m z u₀ = fun ω ↦ 3 *
        (∏ γ ∈ (g2ShortRoots 1).filter
            (fun γ ↦ bilinPair ((2 : ℂ) • u₀) (coroot ((2 : ℂ) • γ)) = 1),
          ratLinFun3 γ z (3 * (m : ℂ) + 2) (-(3 * (m : ℂ))) (3 * (m : ℂ) - 1) 0 (-2) 1 ω) *
        (∏ γ ∈ (g2LongRoots 1).filter
            (fun γ ↦ bilinPair ((2 : ℂ) • u₀) (coroot ((2 : ℂ) • γ)) = 1),
          ratLinFun γ z ((m : ℂ) * bilinPair γ γ) 0 ω) *
        ratLinFun2 u₀ z (3 * (m : ℂ) + 2) (3 * (m : ℂ)) 0 (-1) ω from funext fun _ ↦ by
      simp only [ag2FirstCoeffLimFun, huS, ↓reduceIte]]
    have hprodS := hasDerivAt_finset_prod_of_eq_one
      ((g2ShortRoots 1).filter (fun γ ↦ bilinPair ((2 : ℂ) • u₀) (coroot ((2 : ℂ) • γ)) = 1))
      (fun γ ↦ ratLinFun3 γ z (3 * (m : ℂ) + 2) (-(3 * (m : ℂ))) (3 * (m : ℂ) - 1) 0 (-2) 1)
      (fun γ ↦ -((3 * (m : ℂ) + 1) * (bilinPair γ γ / bilinPair γ z)))
      (fun _ _ ↦ ratLinFun3_zero _ _ _ _ _ _ _ _)
      (fun γ hγ ↦ hasDerivAt_ratLinFun3
        (hz_all γ (mem_g2Roots.mpr (Or.inr (Finset.mem_filter.mp hγ).1)))
        (3 * (m : ℂ) + 2) (-(3 * (m : ℂ))) (3 * (m : ℂ) - 1) 0 (-2) 1 (3 * (m : ℂ) + 1) (by ring))
    have hSL := hasDerivAt_mul_two_of_eq_one hprodS.1 hprodL.1 hprodS.2 hprodL.2
    have h3 := hSL.mul
      (hasDerivAt_ratLinFun2 (hz_all u₀ hu) (3 * (m : ℂ) + 2) (3 * (m : ℂ)) 0 (-1)
        (2 * (3 * (m : ℂ) + 1)) (by ring))
    rw [hprodS.1, hprodL.1, mul_one, ratLinFun2_zero, one_mul, mul_one] at h3
    refine ((h3.const_mul (3 : ℂ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ω ↦ by dsimp only [Pi.mul_apply]; ring)).congr_deriv ?_
    rw [ag2LimKappa_of_mem_g2ShortRoots huS, g2PosRoots_def, Finset.sum_union hdisjPos, mul_add]
    have hu_mem : u₀ ∈ g2ShortPosRoots 1 ∨ -u₀ ∈ g2ShortPosRoots 1 := by
      rcases mem_g2ShortRoots.mp huS with ⟨i, rfl | rfl⟩ <;>
        [exact Or.inl (mem_g2ShortPosRoots.mpr ⟨i, rfl⟩);
         exact Or.inr (by rw [neg_neg]; exact mem_g2ShortPosRoots.mpr ⟨i, rfl⟩)]
    have hS_sum := sum_filter_pos_neg_withSelf (z := z) (u₀ := u₀) (g2ShortPosRoots 1)
      g2ShortPosRoots_disjoint_neg (fun γ ↦ bilinPair ((2 : ℂ) • u₀) (coroot ((2 : ℂ) • γ)) = 1)
      hbilS_ne hu_ne hu_mem (3 * (m : ℂ) + 1) _ hmult_S (fun γ₀ hγ₀ ↦ g2Short_ratio_id huS hγ₀)
    have hL_sum := sum_filter_pos_neg_noSelf (z := z) (u₀ := u₀) (g2LongPosRoots 1)
      g2LongPosRoots_disjoint_neg (fun γ ↦ bilinPair ((2 : ℂ) • u₀) (coroot ((2 : ℂ) • γ)) = 1)
      hbilL_ne (m : ℂ) 1 _ hmult_L
      (fun γ₀ hγ₀ ↦ by rw [one_mul]; exact g2Short_long_ratio_id huS hγ₀)
    rw [← g2ShortRoots_def] at hS_sum; rw [← g2LongRoots_def] at hL_sum
    simp only [mul_one] at hL_sum; linear_combination 3 * (hS_sum + hL_sum)

private lemma hasDerivAt_dslope_shift {p : (Fin 2 → ℂ) → ℂ} {z u : Fin 2 → ℂ}
    (hp : AnalyticAt ℂ p z) :
    HasDerivAt (dslope (fun ω : ℂ ↦ p (z + (2 * ω) • u) - p z) 0)
      (2 * fderiv ℂ (fderiv ℂ p) z u u) 0 := by
  let φ : ℂ → (Fin 2 → ℂ) := fun ω ↦ z + (2 * ω) • u
  let g : ℂ → ℂ := fun ω ↦ p (φ ω) - p z
  have hφ0 : φ 0 = z := by simp [φ]
  have hφ_anal : AnalyticAt ℂ φ 0 :=
    analyticAt_const.add ((analyticAt_const.mul analyticAt_id).smul analyticAt_const)
  obtain ⟨q, ⟨_, hq⟩⟩ := (hp.comp_of_eq hφ_anal hφ0).sub analyticAt_const
  have hd : HasDerivAt (dslope g 0) (q.fslope 1 fun _ ↦ 1) 0 :=
    hq.hasFPowerSeriesAt.dslope_fslope.hasDerivAt
  have hcoeff : q.fslope 1 (fun _ ↦ 1) = q 2 (fun _ ↦ 1) :=
    FormalMultilinearSeries.coeff_fslope (p := q) (n := 1)
  have hfac : (2 : ℂ) * q 2 (fun _ ↦ 1) = deriv (deriv g) 0 := by
    have hs := hq.factorial_smul (1 : ℂ) 2
    rwa [Nat.factorial_two, nsmul_eq_mul, Nat.cast_ofNat, ← iteratedDeriv_eq_iteratedFDeriv,
      iteratedDeriv_succ, iteratedDeriv_one] at hs
  have hφ_deriv : ∀ ω : ℂ, HasDerivAt φ ((2 : ℂ) • u) ω := fun ω ↦
    ((((hasDerivAt_id' ω).const_mul (2 : ℂ)).smul_const u).const_add z).congr_deriv (by simp)
  obtain ⟨R, hR, hball⟩ := hp.exists_ball_analyticOnNhd
  have hev_ball : ∀ᶠ ω in 𝓝 (0 : ℂ), φ ω ∈ Metric.ball z R :=
    hφ_anal.continuousAt.tendsto.eventually (Metric.isOpen_ball.mem_nhds (by simp [φ, hR]))
  have hderiv_g_ev : deriv g =ᶠ[𝓝 0] fun ω ↦ 2 * fderiv ℂ p (φ ω) u := by
    filter_upwards [hev_ball] with ω hω
    have hgω : HasDerivAt g (fderiv ℂ p (φ ω) ((2 : ℂ) • u)) ω :=
      ((hball _ hω).differentiableAt.hasFDerivAt.comp_hasDerivAt ω (hφ_deriv ω)).sub_const (p z)
    rw [hgω.deriv, map_smul, smul_eq_mul]
  have hderiv2 : HasDerivAt (fun ω ↦ 2 * fderiv ℂ p (φ ω) u)
      (2 * (fderiv ℂ (fderiv ℂ p) z ((2 : ℂ) • u)) u) 0 := by
    let evu : ((Fin 2 → ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ u
    have hfd : HasFDerivAt (fun y ↦ fderiv ℂ p y u) (evu ∘L fderiv ℂ (fderiv ℂ p) z) (φ 0) := by
      rw [hφ0]; exact evu.hasFDerivAt.comp z hp.fderiv.differentiableAt.hasFDerivAt
    exact (hfd.comp_hasDerivAt 0 (hφ_deriv 0)).const_mul (2 : ℂ)
  have h2eq : deriv (deriv g) 0 = 4 * fderiv ℂ (fderiv ℂ p) z u u := by
    rw [hderiv_g_ev.deriv_eq, hderiv2.deriv, ContinuousLinearMap.map_smul, smul_apply, smul_eq_mul]
    ring
  rw [show q.fslope 1 (fun _ ↦ 1) = 2 * fderiv ℂ (fderiv ℂ p) z u u by
    rw [hcoeff]; linear_combination (hfac + h2eq) / 2] at hd
  exact hd

private lemma dslope_shift_zero {p : (Fin 2 → ℂ) → ℂ} {z u : Fin 2 → ℂ} (hp : AnalyticAt ℂ p z) :
    dslope (fun ω : ℂ ↦ p (z + (2 * ω) • u) - p z) 0 (0 : ℂ) = 2 * fderiv ℂ p z u := by
  let φ : ℂ → (Fin 2 → ℂ) := fun ω ↦ z + (2 * ω) • u
  have hφ0 : φ 0 = z := by simp [φ]
  have hφ : HasDerivAt φ ((2 : ℂ) • u) 0 :=
    ((((hasDerivAt_id' (0 : ℂ)).const_mul (2 : ℂ)).smul_const u).const_add z).congr_deriv
      (by simp)
  have hg : HasDerivAt (fun ω : ℂ ↦ p (φ ω) - p z) (fderiv ℂ p (φ 0) ((2 : ℂ) • u)) 0 :=
    ((hφ0 ▸ hp.differentiableAt).hasFDerivAt.comp_hasDerivAt 0 hφ).sub_const (p z)
  rw [dslope_same, hg.deriv, hφ0, map_smul, smul_eq_mul]

private lemma sum_g2Roots_kappa_mul_coord (k l : Fin 2) :
    ∑ u₀ ∈ g2Roots 1, ag2LimKappa u₀ * u₀ k * u₀ l = if k = l then (18 : ℂ) else 0 := by
  classical
  have hL_sum : ∑ u₀ ∈ g2LongRoots 1, ag2LimKappa u₀ * u₀ k * u₀ l =
      2 * ∑ i : Fin 3, ag2Alpha 1 i k * ag2Alpha 1 i l := by
    rw [g2LongRoots_def, Finset.sum_union g2LongPosRoots_disjoint_neg,
      Finset.sum_image (fun _ _ _ _ h ↦ neg_injective h), g2LongPosRoots_def,
      Finset.sum_image (fun _ _ _ _ h ↦ ag2Alpha_injective one_ne_zero h),
      Finset.sum_image (fun _ _ _ _ h ↦ ag2Alpha_injective one_ne_zero h),
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ag2LimKappa_neg, ag2LimKappa_of_mem_g2LongRoots (mem_g2LongRoots.mpr ⟨i, Or.inl rfl⟩)]
    simp; ring
  have hS_sum : ∑ u₀ ∈ g2ShortRoots 1, ag2LimKappa u₀ * u₀ k * u₀ l =
      6 * ∑ i : Fin 3, ag2Beta 1 i k * ag2Beta 1 i l := by
    rw [g2ShortRoots_def, Finset.sum_union g2ShortPosRoots_disjoint_neg,
      Finset.sum_image (fun _ _ _ _ h ↦ neg_injective h), g2ShortPosRoots_def,
      Finset.sum_image (fun _ _ _ _ h ↦ ag2Beta_injective one_ne_zero h),
      Finset.sum_image (fun _ _ _ _ h ↦ ag2Beta_injective one_ne_zero h),
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ag2LimKappa_neg, ag2LimKappa_of_mem_g2ShortRoots (mem_g2ShortRoots.mpr ⟨i, Or.inl rfl⟩)]
    simp; ring
  rw [g2Roots_def, Finset.sum_union (disjoint_g2LongRoots_g2ShortRoots one_ne_zero),
    hL_sum, hS_sum, Fin.sum_univ_three, Fin.sum_univ_three]
  fin_cases k <;> fin_cases l <;> simp
  all_goals ring_nf
  rw [sq_sqrt3C]; norm_num

private lemma sum_g2Roots_kappa_mul_bilin2 (b : Fin 2 → Fin 2 → ℂ) :
    ∑ u₀ ∈ g2Roots 1, ag2LimKappa u₀ * ∑ k : Fin 2, ∑ l : Fin 2, u₀ k * u₀ l * b k l =
      18 * ∑ k : Fin 2, b k k := by
  calc _ = ∑ u₀ ∈ g2Roots 1, ∑ k : Fin 2, ∑ l : Fin 2, (ag2LimKappa u₀ * u₀ k * u₀ l) * b k l :=
        Finset.sum_congr rfl fun _ _ ↦ by
          simp_rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ k : Fin 2, ∑ l : Fin 2, (∑ u₀ ∈ g2Roots 1, ag2LimKappa u₀ * u₀ k * u₀ l) * b k l := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_mul]
    _ = 18 * ∑ k : Fin 2, b k k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_eq_single k]
        · rw [sum_g2Roots_kappa_mul_coord]; simp
        · intro l _ hlk
          rw [sum_g2Roots_kappa_mul_coord, ite_eq_right_iff.mpr (fun heq ↦ absurd heq.symm hlk),
            zero_mul]
        · intro hk; exact (hk (Finset.mem_univ k)).elim

private lemma fin2_coord_decomp (v : Fin 2 → ℂ) :
    v = ∑ l : Fin 2, v l • Pi.single l (1 : ℂ) := by ext j; simp [Pi.single_apply]

private lemma sum_g2Roots_kappa_mul_bilin_fderiv {p : (Fin 2 → ℂ) → ℂ} {z : Fin 2 → ℂ}
    (γ₀ : Fin 2 → ℂ) :
    ∑ u₀ ∈ g2Roots 1, ag2LimKappa u₀ * bilinPair u₀ γ₀ * fderiv ℂ p z u₀ =
      18 * fderiv ℂ p z γ₀ := by
  have hfd : ∀ v : Fin 2 → ℂ, fderiv ℂ p z v =
      ∑ l : Fin 2, v l * fderiv ℂ p z (Pi.single l 1) := fun v ↦ by
    conv_lhs => rw [fin2_coord_decomp v, map_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [map_smul, smul_eq_mul]
  have hrew : ∀ u₀ : Fin 2 → ℂ, ag2LimKappa u₀ * bilinPair u₀ γ₀ * fderiv ℂ p z u₀ =
      ag2LimKappa u₀ * ∑ k : Fin 2, ∑ l : Fin 2,
        u₀ k * u₀ l * (γ₀ k * fderiv ℂ p z (Pi.single l 1)) := fun u₀ ↦ by
    rw [bilinPair_def, hfd u₀, mul_assoc]; refine congrArg (ag2LimKappa u₀ * ·) ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [Finset.sum_congr rfl (fun u₀ _ ↦ hrew u₀), sum_g2Roots_kappa_mul_bilin2, hfd γ₀]

private lemma sum_g2Roots_kappa_mul_second_fderiv {p : (Fin 2 → ℂ) → ℂ} {z : Fin 2 → ℂ}
    (hp : AnalyticAt ℂ p z) :
    ∑ u₀ ∈ g2Roots 1, ag2LimKappa u₀ * fderiv ℂ (fderiv ℂ p) z u₀ u₀ =
      18 * ∑ i : Fin 2, TauCeti.partialDeriv i (TauCeti.partialDeriv i p) z := by
  have hpd2 : ∀ k l : Fin 2, fderiv ℂ (fderiv ℂ p) z (Pi.single k 1) (Pi.single l 1) =
      TauCeti.partialDeriv k (TauCeti.partialDeriv l p) z := fun k l ↦ by
    let evl : ((Fin 2 → ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ (Pi.single l 1)
    have heq : TauCeti.partialDeriv l p = fun y ↦ evl (fderiv ℂ p y) := by
      ext y; simp [TauCeti.partialDeriv_apply, evl]
    have hfd_l : HasFDerivAt (TauCeti.partialDeriv l p) (evl ∘L fderiv ℂ (fderiv ℂ p) z) z := by
      rw [heq]; exact evl.hasFDerivAt.comp z hp.fderiv.differentiableAt.hasFDerivAt
    rw [TauCeti.partialDeriv_apply, hfd_l.fderiv]; rfl
  have hbil : ∀ u₀ : Fin 2 → ℂ, fderiv ℂ (fderiv ℂ p) z u₀ u₀ =
      ∑ k : Fin 2, ∑ l : Fin 2,
        u₀ k * u₀ l * TauCeti.partialDeriv k (TauCeti.partialDeriv l p) z := fun u₀ ↦ by
    conv_lhs => arg 1; rw [fin2_coord_decomp u₀, map_sum]
    rw [sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_apply, smul_eq_mul]
    conv_lhs => arg 2; rw [fin2_coord_decomp u₀, map_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_smul, smul_eq_mul, hpd2]; ring
  rw [Finset.sum_congr rfl (fun u₀ _ ↦ by rw [hbil u₀]), sum_g2Roots_kappa_mul_bilin2]

/-- Sharp $\omega \to 0$ limit of the rational-sum expansion of
`(36 * ω ^ 2)⁻¹ * ag2FirstDualOp ω m`: for any `m : ℕ`, any `z : Fin 2 → ℂ` avoiding the
`g2PosRoots 1` hyperplanes, and any `p` analytic at `z`, the normalized sum converges along
`𝓝[≠] 0` to `ag2CMSLimit m p z`. -/
theorem tendsto_ag2FirstDualOp_limit_sum (m : ℕ) {p : (Fin 2 → ℂ) → ℂ} {z : Fin 2 → ℂ}
    (hp : AnalyticAt ℂ p z) (hz : ∀ γ ∈ g2PosRoots 1, bilinPair γ z ≠ 0) :
    Tendsto (fun ω ↦ (36 * ω ^ 2)⁻¹ * ∑ τ ∈ twoG2Shifts ω,
        evalRatFunc (ag2FirstCoeff ω m τ) z * (p (z + τ) - p z))
      (𝓝[≠] 0) (𝓝 (ag2CMSLimit m p z)) := by
  let g : (Fin 2 → ℂ) → ℂ → ℂ := fun u₀ ω ↦ p (z + (2 * ω) • u₀) - p z
  let h₁ : (Fin 2 → ℂ) → ℂ → ℂ := fun u₀ ↦ dslope (g u₀) 0
  let H₁ : ℂ → ℂ := fun ω ↦ ∑ u₀ ∈ g2Roots 1, ag2FirstCoeffLimFun m z u₀ ω * h₁ u₀ ω
  have hg0 : ∀ u₀, g u₀ 0 = 0 := fun u₀ ↦ by simp [g]
  have hH₁_zero : H₁ 0 = 0 := by
    have hneg_sum : H₁ 0 = -H₁ 0 := by
      dsimp only [H₁, h₁, g]
      have heval : ∑ u₀ ∈ g2Roots 1, ag2FirstCoeffLimFun m z u₀ 0 *
            dslope (fun ω : ℂ ↦ p (z + (2 * ω) • u₀) - p z) 0 (0 : ℂ) =
          ∑ u₀ ∈ g2Roots 1, ag2LimKappa u₀ * (2 * fderiv ℂ p z u₀) :=
        Finset.sum_congr rfl fun u₀ hu₀ ↦ by
          rw [ag2FirstCoeffLimFun_zero m z hu₀, dslope_shift_zero hp]
      rw [heval, ← Finset.sum_neg_distrib]
      refine Finset.sum_nbij' Neg.neg Neg.neg (fun _ hu ↦ neg_mem_g2Roots hu)
        (fun _ hu ↦ neg_mem_g2Roots hu) (fun _ _ ↦ neg_neg _) (fun _ _ ↦ neg_neg _)
        (fun u₀ _ ↦ by rw [ag2LimKappa_neg, map_neg]; ring)
    linear_combination hneg_sum / 2
  have hH₁_deriv : HasDerivAt H₁ (36 * ag2CMSLimit m p z) 0 := by
    have hsum : HasDerivAt H₁ (∑ u₀ ∈ g2Roots 1,
        ((-2 * ag2LimKappa u₀ * ∑ γ₀ ∈ g2PosRoots 1,
            ((ag2Mult 1 m γ₀ + ag2Mult 1 m ((2 : ℂ) • γ₀) : ℕ) : ℂ) *
              bilinPair u₀ γ₀ / bilinPair γ₀ z) * (2 * fderiv ℂ p z u₀) +
          ag2LimKappa u₀ * (2 * fderiv ℂ (fderiv ℂ p) z u₀ u₀))) 0 := by
      refine HasDerivAt.fun_sum fun u₀ hu₀ ↦ ?_
      have hd := (hasDerivAt_ag2FirstCoeffLimFun m hz hu₀).mul
        (hasDerivAt_dslope_shift (u := u₀) hp)
      rwa [ag2FirstCoeffLimFun_zero m z hu₀, dslope_shift_zero hp] at hd
    convert hsum using 1
    rw [Finset.sum_add_distrib, ag2CMSLimit_def, mul_sub]
    have h1 : ∑ u₀ ∈ g2Roots 1, (-2 * ag2LimKappa u₀ * ∑ γ₀ ∈ g2PosRoots 1,
            ((ag2Mult 1 m γ₀ + ag2Mult 1 m ((2 : ℂ) • γ₀) : ℕ) : ℂ) *
              bilinPair u₀ γ₀ / bilinPair γ₀ z) * (2 * fderiv ℂ p z u₀) =
        -(36 * ∑ γ ∈ g2PosRoots 1, (2 * ((ag2Mult 1 m γ + ag2Mult 1 m ((2 : ℂ) • γ) : ℕ) : ℂ) /
            bilinPair γ z) * fderiv ℂ p z γ) := by
      calc _ = ∑ u₀ ∈ g2Roots 1, ∑ γ₀ ∈ g2PosRoots 1,
            (-4 * (((ag2Mult 1 m γ₀ + ag2Mult 1 m ((2 : ℂ) • γ₀) : ℕ) : ℂ) / bilinPair γ₀ z)) *
              (ag2LimKappa u₀ * bilinPair u₀ γ₀ * fderiv ℂ p z u₀) :=
            Finset.sum_congr rfl fun u₀ _ ↦ by
              simp_rw [Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun γ₀ _ ↦ by ring
        _ = ∑ γ₀ ∈ g2PosRoots 1,
            (-4 * (((ag2Mult 1 m γ₀ + ag2Mult 1 m ((2 : ℂ) • γ₀) : ℕ) : ℂ) / bilinPair γ₀ z)) *
              (18 * fderiv ℂ p z γ₀) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun γ₀ _ ↦ ?_
            rw [← Finset.mul_sum, sum_g2Roots_kappa_mul_bilin_fderiv]
        _ = _ := by
            rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun γ₀ _ ↦ by ring
    have h2 : ∑ u₀ ∈ g2Roots 1, ag2LimKappa u₀ * (2 * fderiv ℂ (fderiv ℂ p) z u₀ u₀) =
        36 * ∑ i : Fin 2, TauCeti.partialDeriv i (TauCeti.partialDeriv i p) z := by
      rw [show (∑ u₀ ∈ g2Roots 1, ag2LimKappa u₀ * (2 * fderiv ℂ (fderiv ℂ p) z u₀ u₀)) =
          2 * ∑ u₀ ∈ g2Roots 1, ag2LimKappa u₀ * fderiv ℂ (fderiv ℂ p) z u₀ u₀ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u₀ _ ↦ by ring,
        sum_g2Roots_kappa_mul_second_fderiv hp]; ring
    rw [h1, h2, add_comm, ← sub_eq_add_neg]
  have hslope : Tendsto (fun ω ↦ (36 : ℂ)⁻¹ * slope H₁ 0 ω) (𝓝[≠] 0)
      (𝓝 (ag2CMSLimit m p z)) := by
    have ht := (hasDerivAt_iff_tendsto_slope.mp hH₁_deriv).const_mul (36 : ℂ)⁻¹
    simpa only [show (36 : ℂ)⁻¹ * (36 * ag2CMSLimit m p z) = ag2CMSLimit m p z by field_simp]
      using ht
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin, eventually_evalRatFunc_ag2FirstCoeff_eq m hz] with
    ω (hω : ω ≠ 0) hfac
  have hinj : Function.Injective (fun u₀ : Fin 2 → ℂ ↦ (2 : ℂ) • (ω • u₀)) := fun u₁ u₂ heq ↦ by
    have h2ω : (2 * ω : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hω
    simpa only [smul_smul, inv_smul_smul₀ h2ω] using congrArg ((2 * ω : ℂ)⁻¹ • ·) heq
  have hsum_eq : ∑ τ ∈ twoG2Shifts ω, evalRatFunc (ag2FirstCoeff ω m τ) z * (p (z + τ) - p z) =
      ω * H₁ ω := by
    rw [twoG2Shifts_eq_image_smul, Finset.sum_image (fun u₁ _ u₂ _ h ↦ hinj h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun u₀ hu₀ ↦ ?_
    have hd_eq : p (z + (2 : ℂ) • (ω • u₀)) - p z = ω * h₁ u₀ ω := by
      have hs := sub_smul_dslope (g u₀) 0 ω
      rw [sub_zero, hg0, sub_zero, smul_eq_mul] at hs
      simpa only [h₁, g, smul_smul] using hs.symm
    rw [(hfac u₀ hu₀).2, hd_eq]; ring
  rw [hsum_eq, slope_def_field, hH₁_zero, sub_zero, sub_zero]; field_simp [hω]

/-- Section 4 limiting Proposition (sharp `36 * ω ^ 2` scaling): for any entire `p` with
`HasEntireApplication (ag2FirstDualOp ω m) p` near `ω = 0` and any `z` off the
`g2PosRoots 1` hyperplanes, `(36 * ω ^ 2)⁻¹ * applyEntire (ag2FirstDualOp ω m) p z` converges to
`ag2CMSLimit m p z` as `ω → 0`, `ω ≠ 0`. -/
theorem tendsto_applyEntire_ag2FirstDualOp_div (m : ℕ) {p : (Fin 2 → ℂ) → ℂ}
    (hp : AnalyticOnNhd ℂ p Set.univ)
    (happ : ∀ᶠ ω in 𝓝[≠] 0, HasEntireApplication (ag2FirstDualOp ω m) p)
    {z : Fin 2 → ℂ} (hz : ∀ γ ∈ g2PosRoots 1, bilinPair γ z ≠ 0) :
    Tendsto (fun ω ↦ (36 * ω ^ 2)⁻¹ * applyEntire (ag2FirstDualOp ω m) p z)
      (𝓝[≠] 0) (𝓝 (ag2CMSLimit m p z)) := by
  refine (tendsto_ag2FirstDualOp_limit_sum m (hp z (mem_univ z)) hz).congr' ?_
  filter_upwards [self_mem_nhdsWithin, happ, eventually_evalRatFunc_ag2FirstCoeff_eq m hz] with
    ω (hω : ω ≠ 0) happω hfac
  have hz_den : ∀ τ ∈ twoG2Shifts ω, MvPolynomial.eval z
      (IsFractionRing.den (MvPolynomial (Fin 2) ℂ) (ag2FirstCoeff ω m τ)).1 ≠ 0 :=
    fun τ hτ ↦ by
      rw [twoG2Shifts_eq_image_smul] at hτ
      obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.mp hτ
      exact (hfac u₀ hu₀).1
  rw [ag2FirstDualOp_def] at happω ⊢
  rw [applyEntire_diffOp_eq_sum_evalRatFunc (zero_notMem_twoG2Shifts hω) happω hz_den]

/-- Dividing by the source paper's literal `72 * ω ^ 2` factor yields `(1 / 2) * ag2CMSLimit`. -/
theorem tendsto_applyEntire_ag2FirstDualOp_div_72 (m : ℕ) {p : (Fin 2 → ℂ) → ℂ}
    (hp : AnalyticOnNhd ℂ p Set.univ)
    (happ : ∀ᶠ ω in 𝓝[≠] 0, HasEntireApplication (ag2FirstDualOp ω m) p)
    {z : Fin 2 → ℂ} (hz : ∀ γ ∈ g2PosRoots 1, bilinPair γ z ≠ 0) :
    Tendsto (fun ω ↦ (72 * ω ^ 2)⁻¹ * applyEntire (ag2FirstDualOp ω m) p z)
      (𝓝[≠] 0) (𝓝 ((1 / 2 : ℂ) * ag2CMSLimit m p z)) := by
  have ht := (tendsto_applyEntire_ag2FirstDualOp_div m hp happ hz).const_mul (1 / 2 : ℂ)
  refine ht.congr (fun ω ↦ ?_); ring

end LimitingProposition

/-! ### 3. Non-Vacuity Witness and Refutation of Literal `72 * ω ^ 2` Scaling -/

section NonVacuityAndDiscrepancy

/-- The quadratic invariant $z_1^2 + z_2^2$ (`MvPolynomial.normSq (Fin 2) ℂ`) belongs to
`ag2QuasiInvariantSubring ω m` for every `ω ≠ 0` and `1 ≤ m`. -/
theorem eval_normSq_mem_ag2QuasiInvariantSubring (ω : ℂ) (hω : ω ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    (fun z : Fin 2 → ℂ ↦ MvPolynomial.eval z (MvPolynomial.normSq (Fin 2) ℂ)) ∈
      ag2QuasiInvariantSubring ω m := by
  rw [ag2QuasiInvariantSubring_eq ω hω m hm, mem_quasiInvariantAnalyticSubring]
  refine ⟨fun z₀ _ ↦ ?_,
    (mem_quasiInvariantPolySubring).mp (normSq_mem_quasiInvariantPolySubring (ag2Config ω hω m hm))⟩
  let π₀ : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0
  let π₁ : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1
  rw [show (fun z : Fin 2 → ℂ ↦ MvPolynomial.eval z (MvPolynomial.normSq (Fin 2) ℂ)) =
      fun z ↦ π₀ z ^ 2 + π₁ z ^ 2 from funext fun z ↦ by
    rw [eval_normSq_eq_bilinPair, bilinPair_def, Fin.sum_univ_two]; simp [π₀, π₁, sq]]
  exact ((π₀.analyticAt z₀).pow 2).add ((π₁.analyticAt z₀).pow 2)

private lemma normSq_analytic_and_eventually_entire {m : ℕ} (hm : 1 ≤ m) :
    AnalyticOnNhd ℂ (fun y : Fin 2 → ℂ ↦ MvPolynomial.eval y (MvPolynomial.normSq (Fin 2) ℂ))
        Set.univ ∧
      ∀ᶠ ω in 𝓝[≠] 0, HasEntireApplication (ag2FirstDualOp ω m)
        (fun y : Fin 2 → ℂ ↦ MvPolynomial.eval y (MvPolynomial.normSq (Fin 2) ℂ)) :=
  ⟨(ag2QuasiInvariantSubring_eq 1 one_ne_zero m hm ▸
      eval_normSq_mem_ag2QuasiInvariantSubring 1 one_ne_zero m hm).1, by
    filter_upwards [self_mem_nhdsWithin] with ω (hω : ω ≠ 0)
    exact hasEntireApplication_ag2FirstDualOp hω m hm
      (eval_normSq_mem_ag2QuasiInvariantSubring ω hω m hm)⟩

/-- Explicit value of `ag2CMSLimit` on `MvPolynomial.normSq (Fin 2) ℂ`: `-48 * m - 8` at every
regular point `z` away from the `g2PosRoots 1` hyperplanes. -/
theorem ag2CMSLimit_eval_normSq (m : ℕ) {z : Fin 2 → ℂ}
    (hz : ∀ γ ∈ g2PosRoots 1, bilinPair γ z ≠ 0) :
    ag2CMSLimit m (fun y ↦ MvPolynomial.eval y (MvPolynomial.normSq (Fin 2) ℂ)) z =
      -48 * (m : ℂ) - 8 := by
  let p : (Fin 2 → ℂ) → ℂ := fun y ↦ MvPolynomial.eval y (MvPolynomial.normSq (Fin 2) ℂ)
  let π₀ : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0
  let π₁ : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1
  have hp_eq : p = fun y ↦ π₀ y ^ 2 + π₁ y ^ 2 := funext fun y ↦ by
    change MvPolynomial.eval y (MvPolynomial.normSq (Fin 2) ℂ) = y 0 ^ 2 + y 1 ^ 2
    rw [eval_normSq_eq_bilinPair, bilinPair_def, Fin.sum_univ_two]; simp [sq]
  have hp_fd : ∀ y : Fin 2 → ℂ, HasFDerivAt p ((2 * y 0) • π₀ + (2 * y 1) • π₁) y := fun y ↦ by
    rw [hp_eq]
    have h0 : HasFDerivAt (fun x ↦ π₀ x ^ 2) ((2 * y 0) • π₀) y := by
      simpa [π₀, mul_comm, smul_smul] using (π₀.hasFDerivAt (x := y)).pow 2
    have h1 : HasFDerivAt (fun x ↦ π₁ x ^ 2) ((2 * y 1) • π₁) y := by
      simpa [π₁, mul_comm, smul_smul] using (π₁.hasFDerivAt (x := y)).pow 2
    exact h0.add h1
  have hpd0 : TauCeti.partialDeriv 0 p = fun y ↦ 2 * π₀ y :=
    funext fun y ↦ by rw [TauCeti.partialDeriv_apply, (hp_fd y).fderiv]; simp [π₀, π₁]
  have hpd1 : TauCeti.partialDeriv 1 p = fun y ↦ 2 * π₁ y :=
    funext fun y ↦ by rw [TauCeti.partialDeriv_apply, (hp_fd y).fderiv]; simp [π₀, π₁]
  have hlap : ∑ i : Fin 2, TauCeti.partialDeriv i (TauCeti.partialDeriv i p) z = 4 := by
    rw [Fin.sum_univ_two, hpd0, hpd1, TauCeti.partialDeriv_apply, TauCeti.partialDeriv_apply,
      ((π₀.hasFDerivAt (x := z)).const_mul (2 : ℂ)).fderiv,
      ((π₁.hasFDerivAt (x := z)).const_mul (2 : ℂ)).fderiv]
    simp [π₀, π₁]; norm_num
  have hdir : ∀ γ : Fin 2 → ℂ, fderiv ℂ p z γ = 2 * bilinPair γ z := fun γ ↦ by
    rw [(hp_fd z).fderiv, bilinPair_def, Fin.sum_univ_two]; simp [π₀, π₁]; ring
  have hdisjPos : Disjoint (g2LongPosRoots 1) (g2ShortPosRoots 1) :=
    (disjoint_g2LongRoots_g2ShortRoots one_ne_zero).mono
      (by rw [g2LongRoots_def]; exact Finset.subset_union_left)
      (by rw [g2ShortRoots_def]; exact Finset.subset_union_left)
  have hpot : ∑ γ ∈ g2PosRoots 1,
        (2 * ((ag2Mult 1 m γ + ag2Mult 1 m ((2 : ℂ) • γ) : ℕ) : ℂ) / bilinPair γ z) *
          fderiv ℂ p z γ = 48 * (m : ℂ) + 12 := by
    have hcancel : ∀ γ ∈ g2PosRoots 1,
        (2 * ((ag2Mult 1 m γ + ag2Mult 1 m ((2 : ℂ) • γ) : ℕ) : ℂ) / bilinPair γ z) *
            fderiv ℂ p z γ = 4 * ((ag2Mult 1 m γ + ag2Mult 1 m ((2 : ℂ) • γ) : ℕ) : ℂ) :=
      fun γ hγ ↦ by rw [hdir γ]; field_simp [hz γ hγ]; ring
    rw [Finset.sum_congr rfl hcancel, ← Finset.mul_sum, g2PosRoots_def,
      Finset.sum_union hdisjPos, g2LongPosRoots_def, g2ShortPosRoots_def,
      Finset.sum_image (fun i _ j _ hij ↦ ag2Alpha_injective one_ne_zero hij),
      Finset.sum_image (fun i _ j _ hij ↦ ag2Beta_injective one_ne_zero hij)]
    simp only [ag2Mult_ag2Alpha, ag2Mult_two_smul_ag2Alpha one_ne_zero, ag2Mult_ag2Beta one_ne_zero,
      ag2Mult_two_smul_ag2Beta one_ne_zero, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    push_cast; ring
  rw [ag2CMSLimit_def, hlap, hpot]; ring

/-- Non-vacuous specialization of `tendsto_applyEntire_ag2FirstDualOp_div` on the concrete
quasi-invariant quadratic `MvPolynomial.normSq (Fin 2) ℂ` (`1 ≤ m`). -/
theorem tendsto_applyEntire_ag2FirstDualOp_div_normSq {m : ℕ} (hm : 1 ≤ m) {z : Fin 2 → ℂ}
    (hz : ∀ γ ∈ g2PosRoots 1, bilinPair γ z ≠ 0) :
    Tendsto (fun ω ↦ (36 * ω ^ 2)⁻¹ * applyEntire (ag2FirstDualOp ω m)
        (fun y ↦ MvPolynomial.eval y (MvPolynomial.normSq (Fin 2) ℂ)) z)
      (𝓝[≠] 0) (𝓝 (-48 * (m : ℂ) - 8)) := by
  obtain ⟨hp_anal, happ⟩ := normSq_analytic_and_eventually_entire hm
  simpa only [ag2CMSLimit_eval_normSq m hz] using
    tendsto_applyEntire_ag2FirstDualOp_div m hp_anal happ hz

private lemma sqrt3C_ne_rat_int (q : ℂ) (hq : q = 3 ∨ q = -3 ∨ q = 1 ∨ q = -1) :
    sqrt3C ≠ q := fun h ↦ by
  have hsq : sqrt3C ^ 2 = q ^ 2 := by rw [h]
  rw [sq_sqrt3C] at hsq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num at hsq

private lemma bilinPair_g2PosRoots_ne_zero_vecOnes :
    ∀ γ ∈ g2PosRoots 1, bilinPair γ ![1, 1] ≠ 0 := by
  intro γ hγ; rcases mem_g2PosRoots.mp hγ with hL | hS
  · obtain ⟨i, rfl⟩ := mem_g2LongPosRoots.mp hL
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      rw [bilinPair_def, Fin.sum_univ_two]
    · simp [sqrt3C_ne_zero]
    · simp only [ag2Alpha_one_zero, ag2Alpha_one_one, mul_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact fun h ↦ sqrt3C_ne_rat_int 3 (Or.inl rfl) (by linear_combination 2 * h)
    · simp only [ag2Alpha_two_zero, ag2Alpha_two_one, mul_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact fun h ↦ sqrt3C_ne_rat_int (-3) (Or.inr (Or.inl rfl)) (by linear_combination 2 * h)
  · obtain ⟨i, rfl⟩ := mem_g2ShortPosRoots.mp hS
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      rw [bilinPair_def, Fin.sum_univ_two]
    · simp
    · simp only [ag2Beta_one_zero, ag2Beta_one_one, mul_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact fun h ↦ sqrt3C_ne_rat_int (-1) (Or.inr (Or.inr (Or.inr rfl)))
        (by linear_combination 2 * h)
    · simp only [ag2Beta_two_zero, ag2Beta_two_one, mul_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact fun h ↦ sqrt3C_ne_rat_int 1 (Or.inr (Or.inr (Or.inl rfl)))
        (by linear_combination 2 * h)

/-- Explicit Case-1 counterexample on `MvPolynomial.normSq (Fin 2) ℂ` at `z = ![1, 1]` (`1 ≤ m`)
showing that dividing `ag2FirstDualOp ω m` by `72 * ω ^ 2` (as written in the source paper's
Section 4 limiting Proposition) does not converge to `ag2CMSLimit`. -/
theorem firstDualLimit_72_counterexample {m : ℕ} (hm : 1 ≤ m) :
    ¬ Tendsto
      (fun ω ↦ (72 * ω ^ 2)⁻¹ * applyEntire (ag2FirstDualOp ω m)
        (fun y ↦ MvPolynomial.eval y (MvPolynomial.normSq (Fin 2) ℂ)) ![1, 1])
      (𝓝[≠] 0)
      (𝓝 (ag2CMSLimit m
        (fun y ↦ MvPolynomial.eval y (MvPolynomial.normSq (Fin 2) ℂ)) ![1, 1])) := by
  intro ht72
  obtain ⟨hp_anal, happ⟩ := normSq_analytic_and_eventually_entire hm
  have heq := tendsto_nhds_unique ht72
    (tendsto_applyEntire_ag2FirstDualOp_div_72 m hp_anal happ bilinPair_g2PosRoots_ne_zero_vecOnes)
  rw [ag2CMSLimit_eval_normSq m bilinPair_g2PosRoots_ne_zero_vecOnes] at heq
  have h0 : ((48 * m + 8 : ℕ) : ℂ) = 0 := by push_cast; linear_combination -2 * heq
  exact Nat.cast_ne_zero.mpr (by omega) h0

end NonVacuityAndDiscrepancy

end Papers.arxiv_2204_03677
