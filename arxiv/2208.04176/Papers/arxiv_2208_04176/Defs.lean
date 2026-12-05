module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lloyd N. Trefethen, "Spectacularly large
   expansion coefficients in M\"untz's theorem", arXiv:2208.04176 (v1),
   https://arxiv.org/abs/2208.04176. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.Parity
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Definitions for Even-Power Müntz Approximation (`arXiv:2208.04176v1`)

Core definitions and basic API for Problem E, maximum coefficient magnitudes, minimal-degree
approximations, and Trefethen's conjectured sharper asymptotic bounds from Lloyd N. Trefethen,
*Spectacularly large expansion coefficients in Müntz's theorem* (`arXiv:2208.04176v1`).

## Main declarations

* `Papers.arxiv_2208_04176.evenMuntzPoly`: the even-degree polynomial
  $\sum_{k=0}^n c_k X^{2k} \in \mathbb{R}[X]$ for $c : \mathrm{Fin}(n + 1) \to \mathbb{R}$,
  together with parity (`isEven_evenMuntzPoly`) and degree (`evenMuntzPoly_mem_degreeLE`) lemmas.
* `Papers.arxiv_2208_04176.IsEvenMuntzApprox`: Problem E uniform approximation predicate
  $\forall x \in [0, 1], \lvert x - \sum_{k=0}^n c_k x^{2k}\rvert \le \varepsilon$.
* `Papers.arxiv_2208_04176.maxAbsCoeff`: maximum coefficient magnitude
  $\max_{0 \le k \le n} \lvert c_k\rvert$.
* `Papers.arxiv_2208_04176.IsMinimalEvenMuntzApprox`: minimal-degree Problem E solution predicate.
* `Papers.arxiv_2208_04176.TrefethenSharpDegreeBoundAt`,
  `Papers.arxiv_2208_04176.TrefethenSharpDegreeConjecture`,
  `Papers.arxiv_2208_04176.TrefethenSharpCoeffBoundAt`,
  `Papers.arxiv_2208_04176.TrefethenSharpCoeffConjecture`: open conjecture predicates for
  equations `(Nboundest)` and `(cboundest)`.
-/

public section

open scoped Polynomial Real

namespace Papers.arxiv_2208_04176

/-- The even-degree polynomial $\sum_{k=0}^n c_k X^{2k} \in \mathbb{R}[X]$ associated with a
coefficient tuple $c : \mathrm{Fin}(n + 1) \to \mathbb{R}$. -/
noncomputable def evenMuntzPoly {n : ℕ} (c : Fin (n + 1) → ℝ) : ℝ[X] :=
  ∑ k : Fin (n + 1), Polynomial.C (c k) * Polynomial.X ^ (2 * (k : ℕ))

/-- Definitional expansion of `evenMuntzPoly`. -/
theorem evenMuntzPoly_def {n : ℕ} (c : Fin (n + 1) → ℝ) :
    evenMuntzPoly c = ∑ k : Fin (n + 1), Polynomial.C (c k) * Polynomial.X ^ (2 * (k : ℕ)) := by
  rfl

@[simp]
theorem eval_evenMuntzPoly {n : ℕ} (c : Fin (n + 1) → ℝ) (x : ℝ) :
    (evenMuntzPoly c).eval x = ∑ k : Fin (n + 1), c k * x ^ (2 * (k : ℕ)) := by
  simp [evenMuntzPoly_def, Polynomial.eval_finsetSum]

/-- For every tuple $c : \mathrm{Fin}(n + 1) \to \mathbb{R}$, `evenMuntzPoly c` is an even
polynomial in the sense of `Polynomial.IsEven`. -/
theorem isEven_evenMuntzPoly {n : ℕ} (c : Fin (n + 1) → ℝ) :
    (evenMuntzPoly c).IsEven := by
  rw [evenMuntzPoly_def]
  refine Polynomial.IsEven.sum Finset.univ fun k _ ↦ ?_
  rw [← Polynomial.smul_eq_C_mul]
  exact (Polynomial.isEven_X_pow_of_even (even_two_mul (k : ℕ))).smul (c k)

/-- Every odd-degree coefficient of `evenMuntzPoly c` vanishes. -/
theorem coeff_evenMuntzPoly_odd {n : ℕ} (c : Fin (n + 1) → ℝ) (m : ℕ) :
    (evenMuntzPoly c).coeff (2 * m + 1) = 0 :=
  Polynomial.isEven_iff.mp (isEven_evenMuntzPoly c) (2 * m + 1) ⟨m, rfl⟩

/-- For $c : \mathrm{Fin}(n + 1) \to \mathbb{R}$, the polynomial `evenMuntzPoly c` has degree at
most $2n$. -/
theorem evenMuntzPoly_mem_degreeLE {n : ℕ} (c : Fin (n + 1) → ℝ) :
    evenMuntzPoly c ∈ Polynomial.degreeLE ℝ (2 * n) := by
  rw [evenMuntzPoly_def]
  refine Submodule.sum_mem _ fun k _ ↦ Polynomial.mem_degreeLE.mpr ?_
  refine (Polynomial.degree_C_mul_X_pow_le (2 * (k : ℕ)) (c k)).trans ?_
  exact Nat.cast_le.mpr (by omega : 2 * (k : ℕ) ≤ 2 * n)

/-- Uniform approximation of $x \mapsto x$ on $[0, 1]$ within $\varepsilon$ by the even-power sum
$\sum_{k=0}^n c_k x^{2k}$: for every $x \in [0, 1]$,
$\lvert x - \sum_{k=0}^n c_k x^{2k}\rvert \le \varepsilon$. -/
def IsEvenMuntzApprox (ε : ℝ) (n : ℕ) (c : Fin (n + 1) → ℝ) : Prop :=
  ∀ x ∈ Set.Icc (0 : ℝ) 1, |x - ∑ k : Fin (n + 1), c k * x ^ (2 * (k : ℕ))| ≤ ε

/-- Definitional unfolding of `IsEvenMuntzApprox`. -/
theorem isEvenMuntzApprox_def (ε : ℝ) (n : ℕ) (c : Fin (n + 1) → ℝ) :
    IsEvenMuntzApprox ε n c ↔
      ∀ x ∈ Set.Icc (0 : ℝ) 1, |x - ∑ k : Fin (n + 1), c k * x ^ (2 * (k : ℕ))| ≤ ε := by
  rfl

@[simp]
theorem isEvenMuntzApprox_iff {ε : ℝ} {n : ℕ} {c : Fin (n + 1) → ℝ} :
    IsEvenMuntzApprox ε n c ↔
      ∀ x ∈ Set.Icc (0 : ℝ) 1, |x - ∑ k : Fin (n + 1), c k * x ^ (2 * (k : ℕ))| ≤ ε := by
  rfl

/-- Reformulation of `IsEvenMuntzApprox` via polynomial evaluation of `evenMuntzPoly c` on
$[0, 1]$. -/
theorem isEvenMuntzApprox_iff_eval_evenMuntzPoly {ε : ℝ} {n : ℕ} {c : Fin (n + 1) → ℝ} :
    IsEvenMuntzApprox ε n c ↔
      ∀ x ∈ Set.Icc (0 : ℝ) 1, |x - (evenMuntzPoly c).eval x| ≤ ε := by simp

/-- Monotonicity of `IsEvenMuntzApprox` in the tolerance $\varepsilon$. -/
theorem isEvenMuntzApprox_mono {ε₁ ε₂ : ℝ} {n : ℕ} {c : Fin (n + 1) → ℝ}
    (hε : ε₁ ≤ ε₂) (hc : IsEvenMuntzApprox ε₁ n c) : IsEvenMuntzApprox ε₂ n c :=
  fun x hx ↦ (hc x hx).trans hε

/-- The maximum absolute coefficient $\max_{0 \le k \le n} \lvert c_k\rvert$ (`\cmax`) of a tuple
$c : \mathrm{Fin}(n + 1) \to \mathbb{R}$. -/
noncomputable def maxAbsCoeff {n : ℕ} (c : Fin (n + 1) → ℝ) : ℝ :=
  (Finset.univ.image fun k : Fin (n + 1) ↦ |c k|).max' (Finset.univ_nonempty.image _)

/-- Definitional unfolding of `maxAbsCoeff`. -/
theorem maxAbsCoeff_def {n : ℕ} (c : Fin (n + 1) → ℝ) :
    maxAbsCoeff c =
      (Finset.univ.image fun k : Fin (n + 1) ↦ |c k|).max' (Finset.univ_nonempty.image _) := by
  rfl

/-- Every individual coefficient magnitude $\lvert c_k\rvert$ is bounded above by
`maxAbsCoeff c`. -/
theorem abs_le_maxAbsCoeff {n : ℕ} (c : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    |c k| ≤ maxAbsCoeff c :=
  Finset.le_max' (Finset.univ.image fun j : Fin (n + 1) ↦ |c j|) |c k|
    (Finset.mem_image_of_mem (fun j : Fin (n + 1) ↦ |c j|) (Finset.mem_univ k))

@[simp]
theorem maxAbsCoeff_le_iff {n : ℕ} {c : Fin (n + 1) → ℝ} {M : ℝ} :
    maxAbsCoeff c ≤ M ↔ ∀ k : Fin (n + 1), |c k| ≤ M := by
  rw [maxAbsCoeff_def, Finset.max'_le_iff]
  simp

/-- A threshold $M$ is strictly below `maxAbsCoeff c` if and only if $M < \lvert c_k\rvert$ for
some index $k$. -/
theorem lt_maxAbsCoeff_iff {n : ℕ} {c : Fin (n + 1) → ℝ} {M : ℝ} :
    M < maxAbsCoeff c ↔ ∃ k : Fin (n + 1), M < |c k| := by
  rw [← not_le, maxAbsCoeff_le_iff]
  push Not
  rfl

/-- The maximum absolute coefficient `maxAbsCoeff c` is nonnegative. -/
theorem maxAbsCoeff_nonneg {n : ℕ} (c : Fin (n + 1) → ℝ) : 0 ≤ maxAbsCoeff c :=
  (abs_nonneg (c 0)).trans (abs_le_maxAbsCoeff c 0)

/-- Agreement of `maxAbsCoeff c` with the indexed supremum
$\sup_{k : \mathrm{Fin}(n + 1)} \lvert c_k\rvert$. -/
theorem maxAbsCoeff_eq_ciSup {n : ℕ} (c : Fin (n + 1) → ℝ) :
    maxAbsCoeff c = ⨆ k : Fin (n + 1), |c k| :=
  le_antisymm (maxAbsCoeff_le_iff.mpr (le_ciSup (Set.Finite.bddAbove (Set.finite_range _))))
    (ciSup_le (abs_le_maxAbsCoeff c))

/-- A tuple $c : \mathrm{Fin}(n + 1) \to \mathbb{R}$ is a minimal-degree even-power Müntz
approximation at accuracy $\varepsilon$ if it satisfies `IsEvenMuntzApprox ε n c` and no smaller
index $m < n$ admits a solution at accuracy $\varepsilon$. -/
def IsMinimalEvenMuntzApprox (ε : ℝ) (n : ℕ) (c : Fin (n + 1) → ℝ) : Prop :=
  IsEvenMuntzApprox ε n c ∧ ∀ ⦃m : ℕ⦄, m < n → ∀ d : Fin (m + 1) → ℝ, ¬ IsEvenMuntzApprox ε m d

/-- Definitional unfolding of `IsMinimalEvenMuntzApprox`. -/
theorem isMinimalEvenMuntzApprox_def (ε : ℝ) (n : ℕ) (c : Fin (n + 1) → ℝ) :
    IsMinimalEvenMuntzApprox ε n c ↔ IsEvenMuntzApprox ε n c ∧
      ∀ ⦃m : ℕ⦄, m < n → ∀ d : Fin (m + 1) → ℝ, ¬ IsEvenMuntzApprox ε m d := by
  rfl

/-- Pointwise form of Trefethen's conjectured sharper degree lower bound at
positive accuracy $\varepsilon > 0$: every even-power Müntz approximation within $\varepsilon$
satisfies $\frac{1}{8\varepsilon} < n$. -/
def TrefethenSharpDegreeBoundAt (ε : ℝ) : Prop :=
  0 < ε ∧ ∀ ⦃n : ℕ⦄ (c : Fin (n + 1) → ℝ), IsEvenMuntzApprox ε n c → 1 / (8 * ε) < (n : ℝ)

/-- Definitional unfolding of `TrefethenSharpDegreeBoundAt`. -/
theorem trefethenSharpDegreeBoundAt_def (ε : ℝ) :
    TrefethenSharpDegreeBoundAt ε ↔
      0 < ε ∧ ∀ ⦃n : ℕ⦄ (c : Fin (n + 1) → ℝ), IsEvenMuntzApprox ε n c →
        1 / (8 * ε) < (n : ℝ) := by
  rfl

/-- Trefethen's sharper degree conjecture in the small-$\varepsilon$ regime
$0 < \varepsilon < 1/8$: every solution of `IsEvenMuntzApprox ε n c` satisfies
$\frac{1}{8\varepsilon} < n$. -/
def TrefethenSharpDegreeConjecture : Prop :=
  ∀ ⦃ε : ℝ⦄, 0 < ε → ε < 1 / 8 → TrefethenSharpDegreeBoundAt ε

/-- Definitional unfolding of `TrefethenSharpDegreeConjecture`. -/
theorem trefethenSharpDegreeConjecture_def :
    TrefethenSharpDegreeConjecture ↔
      ∀ ⦃ε : ℝ⦄, 0 < ε → ε < 1 / 8 → TrefethenSharpDegreeBoundAt ε := by
  rfl

/-- Pointwise form of Trefethen's conjectured sharper coefficient lower bound
at positive accuracy $\varepsilon > 0$: every minimal-degree even-power Müntz approximation within
$\varepsilon$ has $1 \le n$ and satisfies
$\frac{(1 + \sqrt{2})^{2n}}{16 n^{3/2}} < \max_k \lvert c_k\rvert$. -/
def TrefethenSharpCoeffBoundAt (ε : ℝ) : Prop :=
  0 < ε ∧ ∀ ⦃n : ℕ⦄ (c : Fin (n + 1) → ℝ), IsMinimalEvenMuntzApprox ε n c →
    1 ≤ n ∧ (1 + √2) ^ (2 * n) / (16 * (n : ℝ) ^ (3 / 2 : ℝ)) < maxAbsCoeff c

/-- Definitional unfolding of `TrefethenSharpCoeffBoundAt`. -/
theorem trefethenSharpCoeffBoundAt_def (ε : ℝ) :
    TrefethenSharpCoeffBoundAt ε ↔ 0 < ε ∧ ∀ ⦃n : ℕ⦄ (c : Fin (n + 1) → ℝ),
      IsMinimalEvenMuntzApprox ε n c →
        1 ≤ n ∧ (1 + √2) ^ (2 * n) / (16 * (n : ℝ) ^ (3 / 2 : ℝ)) < maxAbsCoeff c := by
  rfl

/-- Trefethen's sharper coefficient conjecture in the small-$\varepsilon$
regime $0 < \varepsilon \le 1/8$: every minimal-degree even-power Müntz approximation within
$\varepsilon$ has $1 \le n$ and satisfies
$\frac{(1 + \sqrt{2})^{2n}}{16 n^{3/2}} < \max_k \lvert c_k\rvert$. -/
def TrefethenSharpCoeffConjecture : Prop :=
  ∀ ⦃ε : ℝ⦄, 0 < ε → ε ≤ 1 / 8 → TrefethenSharpCoeffBoundAt ε

/-- Definitional unfolding of `TrefethenSharpCoeffConjecture`. -/
theorem trefethenSharpCoeffConjecture_def :
    TrefethenSharpCoeffConjecture ↔
      ∀ ⦃ε : ℝ⦄, 0 < ε → ε ≤ 1 / 8 → TrefethenSharpCoeffBoundAt ε := by
  rfl

end Papers.arxiv_2208_04176

end
