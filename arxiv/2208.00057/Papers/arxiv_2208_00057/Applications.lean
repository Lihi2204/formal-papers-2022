module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes J. Brust, Zichao (Wendy) Di,
   Sven Leyffer, Cosmin G. Petra, "Compact representations of structured BFGS matrices",
   arXiv:2208.00057 (v1), https://arxiv.org/abs/2208.00057, DOI:
   https://doi.org/10.1007/s10589-021-00297-0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2208_00057.Algorithms

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Structured Optimization Applications, Performance Profiles, and Multi-Step Witness

This module formalizes under standard Lean axioms the benchmarking metrics and structured
optimization problem families studied in the numerical experiments and appendix of Brust, Di,
Leyffer, and Petra, connecting each structured objective decomposition directly to the compact
S-BFGS-M and S-BFGS-P representations.

## Main declarations

* **Performance profiles**: `perfRatio`, `extendedPerfProfile`, `classicalPerfRatio`,
  `classicalPerfProfile`, `extendedPerfProfile_nonneg`, `extendedPerfProfile_le_one`,
  `extendedPerfProfile_mono`, `extendedPerfProfile_eq_classicalPerfProfile_of_one_le`.
* **Structured quadratics**: `structuredQuadHessian`, `structuredQuadTerm`, `structuredQuadKnown`,
  `structuredQuadUnknown`, `isSymm_structuredQuadHessian`, `hasFDerivAt_structuredQuadKnown`,
  `hasFDerivAt_structuredQuadUnknown`, `structuredQuadHessian_mulVec_col`,
  `structuredQuadHessian_mulVec_of_ortho`, `card_le_of_transpose_mul_eq_one`,
  `finrank_ker_transpose_mulVecLin`, `posDef_structuredQuadHessian`.
* **Regularized $\ell_2$ logistic regression**: `logisticKnown`, `logisticUnknown`,
  `logisticUnknownGrad`, `logisticTotalGrad`, `one_lt_add_exp_logistic`,
  `hasFDerivAt_logisticKnown`, `hasFDerivAt_logisticUnknown`, `posDef_logisticKnownHessian`,
  `logisticTotalGrad_strong_monotone`, `logisticTotalGrad_secant_pos`.
* **PDE optimal control**: `pdeControlKnown`, `pdeControlState`, `pdeControlUnknown`,
  `mulVec_pdeControlState`, `hasFDerivAt_pdeControlKnown`, `hasFDerivAt_pdeControlKnownGrad`,
  `hasFDerivAt_pdeControlUnknown`, `transpose_mulVec_pdeControlAdjoint`.
* **Structured quartics**: `quarticKnown`, `quarticUnknown`, `quarticKnownGrad`,
  `quarticKnownHessian`, `hasFDerivAt_quarticKnown`, `hasFDerivAt_quarticUnknown`,
  `hasFDerivAt_quarticKnownGrad`, `posSemidef_quarticKnownHessian`, `posDef_quarticKnownHessian`.
* **Multi-step `Fin 3` (`n = 3`, `k = 2`) witness**: `exists_finThree_structured_witness`.

## Source correspondence

Anchored to `main_coap.tex` (`arXiv:2208.00057v1`):
* Section 4 preamble (lines 1405–1418): `perfRatio`, `extendedPerfProfile`,
  `classicalPerfRatio`, `classicalPerfProfile`, and
  `extendedPerfProfile_eq_classicalPerfProfile_of_one_le`.
* Section 4.1, Eq. (19) (lines 1421–1505) & Appendix A
  (lines 2286–2318): `structuredQuadHessian`, `structuredQuadKnown`, `structuredQuadUnknown`,
  `structuredQuadHessian_mulVec_col`, `structuredQuadHessian_mulVec_of_ortho`,
  `finrank_ker_transpose_mulVecLin`, and `posDef_structuredQuadHessian`.
* Section 4.3.1, Eq. (20) (lines 1804–1858): `logisticKnown`, `logisticUnknown`,
  `hasFDerivAt_logisticKnown`, `hasFDerivAt_logisticUnknown`, and `logisticTotalGrad_secant_pos`.
* Section 4.3.2, Eq. (21) (lines 1910–1958):
  `pdeControlKnown`, `pdeControlState`, `pdeControlUnknown`, `mulVec_pdeControlState`, and
  `hasFDerivAt_pdeControlUnknown`.
* Section 4.4, Eq. (22) (lines 1983–2041): `quarticKnown`,
  `quarticUnknown`, `quarticKnownGrad`, `quarticKnownHessian`, `posDef_quarticKnownHessian`, and
  `exists_finThree_structured_witness`.
-/

public section

open Matrix

namespace Papers.arxiv_2208_00057

/-! ### Continuous Linear Gradient and Hessian Operators on `ι → ℝ` -/

section CalculusHelpers

variable {ι : Type*} [Fintype ι]

private abbrev coordCLM (i : ι) : (ι → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i

private lemma dotProductCLM_add (g₁ g₂ : ι → ℝ) :
    dotProductCLM (g₁ + g₂) = dotProductCLM g₁ + dotProductCLM g₂ := by
  ext v; simp [add_dotProduct]

private lemma dotProductCLM_sum {α : Type*} (s : Finset α) (f : α → ι → ℝ) :
    dotProductCLM (∑ a ∈ s, f a) = ∑ a ∈ s, dotProductCLM (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext v; simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dotProductCLM_add, ih]

private lemma hasFDerivAt_dotProduct_const (g x : ι → ℝ) :
    HasFDerivAt (fun y : ι → ℝ ↦ y ⬝ᵥ g) (dotProductCLM g) x := by
  have heq : (fun y : ι → ℝ ↦ y ⬝ᵥ g) = fun y ↦ ∑ i : ι, y i * g i := rfl
  rw [heq, dotProductCLM_def]
  exact HasFDerivAt.fun_sum fun i _ ↦ (coordCLM i).hasFDerivAt.mul_const (g i)

private lemma hasFDerivAt_half_quad {H : Matrix ι ι ℝ} (hH : H.IsSymm) (x : ι → ℝ) :
    HasFDerivAt (fun y : ι → ℝ ↦ (1 / 2 : ℝ) * (y ⬝ᵥ (H *ᵥ y)))
      (dotProductCLM (H *ᵥ x)) x := by
  have hrow : ∀ i : ι,
      HasFDerivAt (fun y : ι → ℝ ↦ ∑ j : ι, H i j * y j) (dotProductCLM (H i)) x :=
    fun i ↦ HasFDerivAt.fun_sum fun j _ ↦ (coordCLM j).hasFDerivAt.const_mul (H i j)
  have hquad :
      HasFDerivAt (fun y : ι → ℝ ↦ ∑ i : ι, y i * ∑ j : ι, H i j * y j)
        (∑ i : ι, ((H *ᵥ x) i • coordCLM i + x i • dotProductCLM (H i))) x := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    refine ((coordCLM i).hasFDerivAt.mul (hrow i)).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, coordCLM, ContinuousLinearMap.proj_apply,
      dotProductCLM_apply, Matrix.mulVec, dotProduct, smul_eq_mul]
    ring
  refine (hquad.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext v
  have hsym : ∑ i : ι, x i * (H i ⬝ᵥ v) = (H *ᵥ x) ⬝ᵥ v := by
    calc ∑ i : ι, x i * (H i ⬝ᵥ v)
        = x ⬝ᵥ (H *ᵥ v) := rfl
      _ = (x ᵥ* H) ⬝ᵥ v := Matrix.dotProduct_mulVec x H v
      _ = (Hᵀ *ᵥ x) ⬝ᵥ v := by rw [← Matrix.mulVec_transpose]
      _ = (H *ᵥ x) ⬝ᵥ v := by rw [hH.eq]
  have hsum' :
      (∑ i : ι, ((H *ᵥ x) i • coordCLM i + x i • dotProductCLM (H i))) v =
        ((H *ᵥ x) ⬝ᵥ v) + ∑ i : ι, x i * (H i ⬝ᵥ v) := by
    simp [coordCLM, dotProduct, Finset.sum_add_distrib]
  simp only [smul_apply, dotProductCLM_apply, smul_eq_mul, hsum', hsym]
  ring

private lemma dotProduct_self_pos_of_ne_zero {v : ι → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (v j))
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

end CalculusHelpers

/-! ### Extended vs. Classical Performance Profiles -/

section PerformanceProfiles

/-- Extended performance ratio $\pi_{p, s} = t_{p, s} / \min_{i \neq s} t_{p, i}$, guarded by `0`
when no competing solver `i ≠ s` exists. -/
@[expose]
noncomputable def perfRatio {P S : Type*} [Fintype S] [DecidableEq S]
    (t : P → S → ℝ) (p : P) (s : S) : ℝ :=
  if h : (Finset.univ.erase s).Nonempty then
    t p s / (Finset.univ.erase s).inf' h (fun i ↦ t p i)
  else 0

/-- Definitional unfolding of `perfRatio`. -/
theorem perfRatio_def {P S : Type*} [Fintype S] [DecidableEq S]
    (t : P → S → ℝ) (p : P) (s : S) :
    perfRatio t p s =
      if h : (Finset.univ.erase s).Nonempty then
        t p s / (Finset.univ.erase s).inf' h (fun i ↦ t p i)
      else 0 := rfl

/-- Extended performance profile $\rho_s(\tau) = |\{p \in P \mid \pi_{p, s} \le \tau\}| / |P|$. -/
@[expose]
noncomputable def extendedPerfProfile {P S : Type*} [Fintype P] [Fintype S] [DecidableEq S]
    (t : P → S → ℝ) (s : S) (τ : ℝ) : ℝ :=
  ((Finset.univ.filter fun p : P ↦ perfRatio t p s ≤ τ).card : ℝ) / (Fintype.card P : ℝ)

/-- Definitional unfolding of `extendedPerfProfile`. -/
theorem extendedPerfProfile_def {P S : Type*} [Fintype P] [Fintype S] [DecidableEq S]
    (t : P → S → ℝ) (s : S) (τ : ℝ) :
    extendedPerfProfile t s τ =
      ((Finset.univ.filter fun p : P ↦ perfRatio t p s ≤ τ).card : ℝ) / (Fintype.card P : ℝ) :=
  rfl

/-- Classical Dolan–Moré performance ratio $r_{p, s} = t_{p, s} / \min_{i \in S} t_{p, i}$, guarded
by `0` when `S` is empty. -/
@[expose]
noncomputable def classicalPerfRatio {P S : Type*} [Fintype S]
    (t : P → S → ℝ) (p : P) (s : S) : ℝ :=
  if h : (Finset.univ : Finset S).Nonempty then
    t p s / Finset.univ.inf' h (fun i ↦ t p i)
  else 0

/-- Definitional unfolding of `classicalPerfRatio`. -/
theorem classicalPerfRatio_def {P S : Type*} [Fintype S]
    (t : P → S → ℝ) (p : P) (s : S) :
    classicalPerfRatio t p s =
      if h : (Finset.univ : Finset S).Nonempty then
        t p s / Finset.univ.inf' h (fun i ↦ t p i)
      else 0 := rfl

/-- Classical Dolan–Moré performance profile
$\rho_s^{\mathrm{DM}}(\tau) = |\{p \in P \mid r_{p, s} \le \tau\}| / |P|$. -/
@[expose]
noncomputable def classicalPerfProfile {P S : Type*} [Fintype P] [Fintype S]
    (t : P → S → ℝ) (s : S) (τ : ℝ) : ℝ :=
  ((Finset.univ.filter fun p : P ↦ classicalPerfRatio t p s ≤ τ).card : ℝ) / (Fintype.card P : ℝ)

/-- Definitional unfolding of `classicalPerfProfile`. -/
theorem classicalPerfProfile_def {P S : Type*} [Fintype P] [Fintype S]
    (t : P → S → ℝ) (s : S) (τ : ℝ) :
    classicalPerfProfile t s τ =
      ((Finset.univ.filter fun p : P ↦ classicalPerfRatio t p s ≤ τ).card : ℝ) /
        (Fintype.card P : ℝ) := rfl

/-- Strict positivity of `perfRatio t p s` when at least one competing solver `s' ≠ s` exists and
all solver metrics are strictly positive. -/
theorem perfRatio_pos {P S : Type*} [Fintype S] [DecidableEq S]
    {t : P → S → ℝ} {p : P} {s : S} (hs : ∃ s' : S, s' ≠ s) (ht : ∀ i : S, 0 < t p i) :
    0 < perfRatio t p s := by
  rcases hs with ⟨s', hs'⟩
  have hne : (Finset.univ.erase s).Nonempty :=
    ⟨s', Finset.mem_erase.mpr ⟨hs', Finset.mem_univ s'⟩⟩
  simp only [perfRatio_def, hne, ↓reduceDIte]
  exact div_pos (ht s) ((Finset.lt_inf'_iff hne).mpr fun i _ ↦ ht i)

/-- `extendedPerfProfile t s τ` is always nonnegative. -/
theorem extendedPerfProfile_nonneg {P S : Type*} [Fintype P] [Fintype S] [DecidableEq S]
    (t : P → S → ℝ) (s : S) (τ : ℝ) :
    0 ≤ extendedPerfProfile t s τ :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- On any nonempty test set `P`, `extendedPerfProfile t s τ ≤ 1`. -/
theorem extendedPerfProfile_le_one {P S : Type*} [Fintype P] [Nonempty P]
    [Fintype S] [DecidableEq S] (t : P → S → ℝ) (s : S) (τ : ℝ) :
    extendedPerfProfile t s τ ≤ 1 := by
  rw [extendedPerfProfile_def, div_le_one (Nat.cast_pos.mpr Fintype.card_pos)]
  exact Nat.cast_le.mpr (Finset.card_filter_le _ _)

/-- `extendedPerfProfile t s` is monotone nondecreasing in `τ`. -/
theorem extendedPerfProfile_mono {P S : Type*} [Fintype P] [Fintype S] [DecidableEq S]
    (t : P → S → ℝ) (s : S) :
    Monotone (extendedPerfProfile t s) := fun _ _ hτ ↦
  div_le_div_of_nonneg_right
    (Nat.cast_le.mpr <| Finset.card_le_card fun _ hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp.trans hτ)
    (Nat.cast_nonneg _)

/-- For `1 ≤ τ`, when at least one competing solver `s' ≠ s` exists and all solver metrics are
strictly positive, `perfRatio t p s ≤ τ ↔ classicalPerfRatio t p s ≤ τ`. -/
theorem perfRatio_le_iff_classicalPerfRatio_le_of_one_le {P S : Type*} [Fintype S] [DecidableEq S]
    {t : P → S → ℝ} {p : P} {s : S} {τ : ℝ}
    (hs : ∃ s' : S, s' ≠ s) (ht : ∀ i : S, 0 < t p i) (hτ : 1 ≤ τ) :
    perfRatio t p s ≤ τ ↔ classicalPerfRatio t p s ≤ τ := by
  rcases hs with ⟨s', hs'⟩
  have hne : (Finset.univ.erase s).Nonempty :=
    ⟨s', Finset.mem_erase.mpr ⟨hs', Finset.mem_univ s'⟩⟩
  have huniv : (Finset.univ : Finset S).Nonempty := ⟨s, Finset.mem_univ s⟩
  simp only [perfRatio_def, classicalPerfRatio_def, hne, huniv, ↓reduceDIte]
  set m' : ℝ := (Finset.univ.erase s).inf' hne (fun i ↦ t p i)
  have hm'_pos : 0 < m' := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ ht i
  have hmin_eq : Finset.univ.inf' huniv (fun i ↦ t p i) = min (t p s) m' := by
    refine le_antisymm
      (le_min (Finset.inf'_le _ (Finset.mem_univ s))
        (Finset.le_inf' hne _ fun i _ ↦ Finset.inf'_le _ (Finset.mem_univ i)))
      (Finset.le_inf' huniv _ fun i _ ↦ ?_)
    by_cases his : i = s
    · subst his; exact min_le_left _ _
    · exact (min_le_right _ _).trans
        (Finset.inf'_le _ (Finset.mem_erase.mpr ⟨his, Finset.mem_univ i⟩))
  rw [hmin_eq]
  rcases le_or_gt (t p s) m' with hle | hgt
  · rw [min_eq_left hle, div_self (ht s).ne']
    exact iff_of_true (((div_le_one hm'_pos).mpr hle).trans hτ) hτ
  · rw [min_eq_right hgt.le]

/-- **Equivalence of Extended and Classical Performance Profiles for `1 ≤ τ`**. -/
theorem extendedPerfProfile_eq_classicalPerfProfile_of_one_le {P S : Type*}
    [Fintype P] [Fintype S] [DecidableEq S] {t : P → S → ℝ} {s : S} {τ : ℝ}
    (hs : ∃ s' : S, s' ≠ s) (ht : ∀ p i, 0 < t p i) (hτ : 1 ≤ τ) :
    extendedPerfProfile t s τ = classicalPerfProfile t s τ := by
  have hfilt :
      (Finset.univ.filter fun p : P ↦ perfRatio t p s ≤ τ) =
        (Finset.univ.filter fun p : P ↦ classicalPerfRatio t p s ≤ τ) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact perfRatio_le_iff_classicalPerfRatio_le_of_one_le hs (ht p) hτ
  rw [extendedPerfProfile_def, classicalPerfProfile_def, hfilt]

end PerformanceProfiles

/-! ### Structured Quadratics and Eigenvalue Clustering -/

section StructuredQuadratics

/-- Structured quadratic Hessian matrix $\phi I + Q \mathrm{diag}(d) Q^T$. -/
@[expose]
def structuredQuadHessian {ι r : Type*} [DecidableEq ι] [Fintype r] [DecidableEq r]
    (φ : ℝ) (Q : Matrix ι r ℝ) (d : r → ℝ) : Matrix ι ι ℝ :=
  φ • 1 + Q * Matrix.diagonal d * Qᵀ

/-- Definitional unfolding of `structuredQuadHessian`. -/
theorem structuredQuadHessian_def {ι r : Type*} [DecidableEq ι] [Fintype r] [DecidableEq r]
    (φ : ℝ) (Q : Matrix ι r ℝ) (d : r → ℝ) :
    structuredQuadHessian φ Q d = φ • 1 + Q * Matrix.diagonal d * Qᵀ := rfl

/-- Homogeneous structured quadratic term
$Q(x; \phi, r) = \frac{1}{2} x^T (\phi I + Q \mathrm{diag}(d) Q^T) x$. -/
@[expose]
noncomputable def structuredQuadTerm {ι r : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype r] [DecidableEq r] (φ : ℝ) (Q : Matrix ι r ℝ) (d : r → ℝ) (x : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x ⬝ᵥ (structuredQuadHessian φ Q d *ᵥ x))

/-- Definitional unfolding of `structuredQuadTerm`. -/
theorem structuredQuadTerm_def {ι r : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype r] [DecidableEq r] (φ : ℝ) (Q : Matrix ι r ℝ) (d : r → ℝ) (x : ι → ℝ) :
    structuredQuadTerm φ Q d x = (1 / 2 : ℝ) * (x ⬝ᵥ (structuredQuadHessian φ Q d *ᵥ x)) := rfl

/-- Known component $\widehat{k}(x) = x^T g + Q_1(x; \phi, r)$ of a structured quadratic. -/
@[expose]
noncomputable def structuredQuadKnown {ι r : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype r] [DecidableEq r] (g : ι → ℝ) (φ : ℝ) (Q₁ : Matrix ι r ℝ) (d₁ : r → ℝ)
    (x : ι → ℝ) : ℝ :=
  x ⬝ᵥ g + structuredQuadTerm φ Q₁ d₁ x

/-- Definitional unfolding of `structuredQuadKnown`. -/
theorem structuredQuadKnown_def {ι r : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype r] [DecidableEq r] (g : ι → ℝ) (φ : ℝ) (Q₁ : Matrix ι r ℝ) (d₁ : r → ℝ)
    (x : ι → ℝ) :
    structuredQuadKnown g φ Q₁ d₁ x = x ⬝ᵥ g + structuredQuadTerm φ Q₁ d₁ x := rfl

/-- Unknown component $\widehat{u}(x) = Q_2(x; \phi, r)$ of a structured quadratic. -/
@[expose]
noncomputable def structuredQuadUnknown {ι r : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype r] [DecidableEq r] (φ : ℝ) (Q₂ : Matrix ι r ℝ) (d₂ : r → ℝ) (x : ι → ℝ) : ℝ :=
  structuredQuadTerm φ Q₂ d₂ x

/-- Definitional unfolding of `structuredQuadUnknown`. -/
theorem structuredQuadUnknown_def {ι r : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype r] [DecidableEq r] (φ : ℝ) (Q₂ : Matrix ι r ℝ) (d₂ : r → ℝ) (x : ι → ℝ) :
    structuredQuadUnknown φ Q₂ d₂ x = structuredQuadTerm φ Q₂ d₂ x := rfl

/-- `structuredQuadHessian φ Q d` is symmetric for every `φ`, `Q`, and `d`. -/
theorem isSymm_structuredQuadHessian {ι r : Type*} [DecidableEq ι] [Fintype r] [DecidableEq r]
    (φ : ℝ) (Q : Matrix ι r ℝ) (d : r → ℝ) :
    (structuredQuadHessian φ Q d).IsSymm := by
  rw [structuredQuadHessian_def]
  refine (Matrix.isSymm_one.smul φ).add ?_
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    (Matrix.isSymm_diagonal d).eq, Matrix.mul_assoc]

/-- Exact Fréchet derivative of `structuredQuadTerm φ Q d` at `x`. -/
theorem hasFDerivAt_structuredQuadTerm {ι r : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype r] [DecidableEq r] (φ : ℝ) (Q : Matrix ι r ℝ) (d : r → ℝ) (x : ι → ℝ) :
    HasFDerivAt (structuredQuadTerm φ Q d)
      (dotProductCLM (structuredQuadHessian φ Q d *ᵥ x)) x :=
  hasFDerivAt_half_quad (isSymm_structuredQuadHessian φ Q d) x

/-- Exact Fréchet derivative of `structuredQuadKnown g φ Q₁ d₁` at `x`. -/
theorem hasFDerivAt_structuredQuadKnown {ι r : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype r] [DecidableEq r] (g : ι → ℝ) (φ : ℝ) (Q₁ : Matrix ι r ℝ) (d₁ : r → ℝ)
    (x : ι → ℝ) :
    HasFDerivAt (structuredQuadKnown g φ Q₁ d₁)
      (dotProductCLM (g + structuredQuadHessian φ Q₁ d₁ *ᵥ x)) x := by
  rw [dotProductCLM_add]
  exact (hasFDerivAt_dotProduct_const g x).add (hasFDerivAt_structuredQuadTerm φ Q₁ d₁ x)

/-- Exact Fréchet derivative of `structuredQuadUnknown φ Q₂ d₂` at `x`. -/
theorem hasFDerivAt_structuredQuadUnknown {ι r : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype r] [DecidableEq r] (φ : ℝ) (Q₂ : Matrix ι r ℝ) (d₂ : r → ℝ) (x : ι → ℝ) :
    HasFDerivAt (structuredQuadUnknown φ Q₂ d₂)
      (dotProductCLM (structuredQuadHessian φ Q₂ d₂ *ᵥ x)) x :=
  hasFDerivAt_structuredQuadTerm φ Q₂ d₂ x

/-- **Orthonormal-column eigenvector formula**: when `Qᵀ * Q = 1`, column `j` of `Q` is an
eigenvector of `structuredQuadHessian φ Q d` with eigenvalue `φ + d j`. -/
theorem structuredQuadHessian_mulVec_col {ι r : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype r] [DecidableEq r] {Q : Matrix ι r ℝ} (hQ : Qᵀ * Q = 1)
    (φ : ℝ) (d : r → ℝ) (j : r) :
    structuredQuadHessian φ Q d *ᵥ (fun i ↦ Q i j) = (φ + d j) • (fun i ↦ Q i j) := by
  have hcol : (fun i ↦ Q i j) = Q *ᵥ Pi.single j 1 := by ext i; simp [Matrix.mulVec]
  have hsingle : Pi.single j (d j) = d j • Pi.single j (1 : ℝ) := by ext k; simp [Pi.single_apply]
  rw [hcol, structuredQuadHessian_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    ← Matrix.mulVec_mulVec (Q *ᵥ Pi.single j 1) (Q * Matrix.diagonal d) Qᵀ,
    Matrix.mulVec_mulVec (Pi.single j 1) Qᵀ Q, hQ, Matrix.one_mulVec,
    ← Matrix.mulVec_mulVec (Pi.single j 1) Q (Matrix.diagonal d),
    Matrix.diagonal_mulVec_single, mul_one, hsingle, Matrix.mulVec_smul, add_smul]

/-- **Orthogonal-complement eigenspace formula**: every `v` with `Qᵀ *ᵥ v = 0` satisfies
`structuredQuadHessian φ Q d *ᵥ v = φ • v`. -/
theorem structuredQuadHessian_mulVec_of_ortho {ι r : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype r] [DecidableEq r] (φ : ℝ) (Q : Matrix ι r ℝ) (d : r → ℝ)
    {v : ι → ℝ} (hv : Qᵀ *ᵥ v = 0) :
    structuredQuadHessian φ Q d *ᵥ v = φ • v := by
  rw [structuredQuadHessian_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero, add_zero]

private lemma finrank_ker_transpose_eq {ι r : Type*} [Fintype ι] [Fintype r] [DecidableEq r]
    {Q : Matrix ι r ℝ} (hQ : Qᵀ * Q = 1) :
    Fintype.card r + Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin Qᵀ)) = Fintype.card ι := by
  have hsurj : Function.Surjective (Matrix.mulVecLin Qᵀ) := fun w ↦
    ⟨Matrix.mulVecLin Q w, by
      change Qᵀ *ᵥ (Q *ᵥ w) = w
      rw [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin Qᵀ)
  rwa [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi, Module.finrank_pi] at hrn

/-- When `Q : Matrix ι r ℝ` has orthonormal columns (`Qᵀ * Q = 1`), `Fintype.card r ≤
Fintype.card ι`. -/
theorem card_le_of_transpose_mul_eq_one {ι r : Type*} [Fintype ι] [Fintype r] [DecidableEq r]
    {Q : Matrix ι r ℝ} (hQ : Qᵀ * Q = 1) :
    Fintype.card r ≤ Fintype.card ι := by
  have hrn := finrank_ker_transpose_eq hQ; omega

/-- **Dimension of the clustered `φ`-eigenspace**: when `Qᵀ * Q = 1`,
`Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin Qᵀ)) = Fintype.card ι - Fintype.card r`. -/
theorem finrank_ker_transpose_mulVecLin {ι r : Type*} [Fintype ι] [Fintype r] [DecidableEq r]
    {Q : Matrix ι r ℝ} (hQ : Qᵀ * Q = 1) :
    Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin Qᵀ)) =
      Fintype.card ι - Fintype.card r := by
  have hrn := finrank_ker_transpose_eq hQ; omega

/-- Orthogonal-projection Rayleigh decomposition of `structuredQuadHessian φ Q d` when
`Qᵀ * Q = 1`. -/
theorem dotProduct_structuredQuadHessian_mulVec_of_orthonormal {ι r : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype r] [DecidableEq r]
    {Q : Matrix ι r ℝ} (hQ : Qᵀ * Q = 1) (φ : ℝ) (d : r → ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (structuredQuadHessian φ Q d *ᵥ x) =
      (∑ j : r, (φ + d j) * ((Qᵀ *ᵥ x) j) ^ 2) +
        φ * ((x - Q *ᵥ (Qᵀ *ᵥ x)) ⬝ᵥ (x - Q *ᵥ (Qᵀ *ᵥ x))) := by
  set y : r → ℝ := Qᵀ *ᵥ x
  set z : ι → ℝ := x - Q *ᵥ y
  have hQz : Qᵀ *ᵥ z = 0 := by
    dsimp only [z]; rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec, sub_self]
  have hortho : (Q *ᵥ y) ⬝ᵥ z = 0 := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQz, zero_dotProduct]
  have hQy_norm : (Q *ᵥ y) ⬝ᵥ (Q *ᵥ y) = ∑ j : r, (y j) ^ 2 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hQ,
      Matrix.one_mulVec]
    exact Finset.sum_congr rfl fun j _ ↦ (sq (y j)).symm
  have hxx : x ⬝ᵥ x = (∑ j : r, (y j) ^ 2) + z ⬝ᵥ z := by
    have hx_eq : x = Q *ᵥ y + z := (add_sub_cancel (Q *ᵥ y) x).symm
    calc x ⬝ᵥ x
        = (Q *ᵥ y + z) ⬝ᵥ (Q *ᵥ y + z) := by rw [← hx_eq]
      _ = (Q *ᵥ y) ⬝ᵥ (Q *ᵥ y) + (Q *ᵥ y) ⬝ᵥ z + (z ⬝ᵥ (Q *ᵥ y) + z ⬝ᵥ z) := by
          rw [add_dotProduct, dotProduct_add, dotProduct_add]
      _ = (∑ j : r, (y j) ^ 2) + z ⬝ᵥ z := by
          rw [hQy_norm, hortho, dotProduct_comm z (Q *ᵥ y), hortho, add_zero, zero_add]
  have hQDQ : x ⬝ᵥ ((Q * Matrix.diagonal d * Qᵀ) *ᵥ x) = ∑ j : r, d j * (y j) ^ 2 := by
    rw [← Matrix.mulVec_mulVec x (Q * Matrix.diagonal d) Qᵀ,
      ← Matrix.mulVec_mulVec (Qᵀ *ᵥ x) Q (Matrix.diagonal d),
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    change y ⬝ᵥ (Matrix.diagonal d *ᵥ y) = ∑ j : r, d j * (y j) ^ 2
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [structuredQuadHessian_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul, hxx, hQDQ, mul_add, Finset.mul_sum,
    add_right_comm, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Positive definiteness of `structuredQuadHessian`** when `Qᵀ * Q = 1`, `0 < φ`, and
`0 < φ + d j` for all `j : r` (covering both `φ = 1, d j ∈ [0, 999]` and
`φ = 1000, d j ∈ [-999, 0]`). -/
theorem posDef_structuredQuadHessian {ι r : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype r] [DecidableEq r] {Q : Matrix ι r ℝ} {φ : ℝ} {d : r → ℝ}
    (hQ : Qᵀ * Q = 1) (hφ : 0 < φ) (hd : ∀ j : r, 0 < φ + d j) :
    (structuredQuadHessian φ Q d).PosDef := by
  have hHerm : (structuredQuadHessian φ Q d).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_structuredQuadHessian φ Q d)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  rw [star_trivial, dotProduct_structuredQuadHessian_mulVec_of_orthonormal hQ φ d x]
  set y : r → ℝ := Qᵀ *ᵥ x
  set z : ι → ℝ := x - Q *ᵥ y
  have hsum_nn : 0 ≤ ∑ j : r, (φ + d j) * (y j) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hd j).le (sq_nonneg _)
  have hz_nn : 0 ≤ φ * (z ⬝ᵥ z) :=
    mul_nonneg hφ.le (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (z i))
  by_cases hz : z = 0
  · have hy : y ≠ 0 := fun hy0 ↦ hx (by rw [sub_eq_zero.mp hz, hy0, Matrix.mulVec_zero])
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hy
    linarith [Finset.sum_pos' (fun j _ ↦ mul_nonneg (hd j).le (sq_nonneg _))
      ⟨j₀, Finset.mem_univ j₀, mul_pos (hd j₀) (sq_pos_of_ne_zero hj₀)⟩]
  · linarith [mul_pos hφ (dotProduct_self_pos_of_ne_zero hz)]

end StructuredQuadratics

/-! ### Regularized $\ell_2$ Logistic Regression -/

section LogisticRegression

/-- Regularization component $\widehat{k}(x) = \frac{\lambda}{2} \|x\|_2^2$. -/
@[expose]
noncomputable def logisticKnown {ι : Type*} [Fintype ι] (lam : ℝ) (x : ι → ℝ) : ℝ :=
  (lam / 2) * (x ⬝ᵥ x)

/-- Definitional unfolding of `logisticKnown`. -/
theorem logisticKnown_def {ι : Type*} [Fintype ι] (lam : ℝ) (x : ι → ℝ) :
    logisticKnown lam x = (lam / 2) * (x ⬝ᵥ x) := rfl

/-- Data-loss component $\widehat{u}(x) = \sum_{a \in D} \log(1 + \exp(-y_a \, x^T d_a))$. -/
@[expose]
noncomputable def logisticUnknown {ι D : Type*} [Fintype ι] [Fintype D]
    (d : D → ι → ℝ) (y : D → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ a : D, Real.log (1 + Real.exp (-y a * (x ⬝ᵥ d a)))

/-- Definitional unfolding of `logisticUnknown`. -/
theorem logisticUnknown_def {ι D : Type*} [Fintype ι] [Fintype D]
    (d : D → ι → ℝ) (y : D → ℝ) (x : ι → ℝ) :
    logisticUnknown d y x = ∑ a : D, Real.log (1 + Real.exp (-y a * (x ⬝ᵥ d a))) := rfl

/-- Gradient vector of `logisticUnknown`. -/
@[expose]
noncomputable def logisticUnknownGrad {ι D : Type*} [Fintype ι] [Fintype D]
    (d : D → ι → ℝ) (y : D → ℝ) (x : ι → ℝ) : ι → ℝ :=
  ∑ a : D, (-(y a * Real.exp (-y a * (x ⬝ᵥ d a)) / (1 + Real.exp (-y a * (x ⬝ᵥ d a))))) • d a

/-- Definitional unfolding of `logisticUnknownGrad`. -/
theorem logisticUnknownGrad_def {ι D : Type*} [Fintype ι] [Fintype D]
    (d : D → ι → ℝ) (y : D → ℝ) (x : ι → ℝ) :
    logisticUnknownGrad d y x =
      ∑ a : D,
        (-(y a * Real.exp (-y a * (x ⬝ᵥ d a)) / (1 + Real.exp (-y a * (x ⬝ᵥ d a))))) • d a := rfl

/-- Total gradient $\nabla f(x) = \lambda x + \nabla \widehat{u}(x)$ of regularized logistic
regression. -/
@[expose]
noncomputable def logisticTotalGrad {ι D : Type*} [Fintype ι] [Fintype D]
    (lam : ℝ) (d : D → ι → ℝ) (y : D → ℝ) (x : ι → ℝ) : ι → ℝ :=
  lam • x + logisticUnknownGrad d y x

/-- Definitional unfolding of `logisticTotalGrad`. -/
theorem logisticTotalGrad_def {ι D : Type*} [Fintype ι] [Fintype D]
    (lam : ℝ) (d : D → ι → ℝ) (y : D → ℝ) (x : ι → ℝ) :
    logisticTotalGrad lam d y x = lam • x + logisticUnknownGrad d y x := rfl

/-- Every logarithm argument `1 + Real.exp (-y a * (x ⬝ᵥ d a))` strictly exceeds `1`. -/
theorem one_lt_add_exp_logistic {ι D : Type*} [Fintype ι]
    (d : D → ι → ℝ) (y : D → ℝ) (x : ι → ℝ) (a : D) :
    1 < 1 + Real.exp (-y a * (x ⬝ᵥ d a)) :=
  lt_add_of_pos_right 1 (Real.exp_pos _)

/-- Nonnegativity of `logisticUnknown d y x`. -/
theorem logisticUnknown_nonneg {ι D : Type*} [Fintype ι] [Fintype D]
    (d : D → ι → ℝ) (y : D → ℝ) (x : ι → ℝ) :
    0 ≤ logisticUnknown d y x :=
  Finset.sum_nonneg fun a _ ↦ Real.log_nonneg (one_lt_add_exp_logistic d y x a).le

/-- Exact Fréchet derivative of `logisticKnown lam` at `x`, with gradient `lam • x`. -/
theorem hasFDerivAt_logisticKnown {ι : Type*} [Fintype ι] (lam : ℝ) (x : ι → ℝ) :
    HasFDerivAt (logisticKnown lam) (dotProductCLM (lam • x)) x := by
  classical
  have heq : logisticKnown lam = fun z : ι → ℝ ↦ (1 / 2 : ℝ) * (z ⬝ᵥ ((lam • 1) *ᵥ z)) := by
    ext z
    simp only [logisticKnown_def, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      smul_eq_mul]
    ring
  have hmul : (lam • (1 : Matrix ι ι ℝ)) *ᵥ x = lam • x := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [heq, ← hmul]
  exact hasFDerivAt_half_quad (Matrix.isSymm_one.smul lam) x

/-- Exact Fréchet derivative of `logisticUnknown d y` at `x`, with gradient
`logisticUnknownGrad d y x`. -/
theorem hasFDerivAt_logisticUnknown {ι D : Type*} [Fintype ι] [Fintype D]
    (d : D → ι → ℝ) (y : D → ℝ) (x : ι → ℝ) :
    HasFDerivAt (logisticUnknown d y) (dotProductCLM (logisticUnknownGrad d y x)) x := by
  have hterm : ∀ a : D,
      HasFDerivAt (fun z : ι → ℝ ↦ Real.log (1 + Real.exp (-y a * (z ⬝ᵥ d a))))
        (dotProductCLM
          ((-(y a * Real.exp (-y a * (x ⬝ᵥ d a)) / (1 + Real.exp (-y a * (x ⬝ᵥ d a))))) • d a))
        x := by
    intro a
    set t : ℝ := -y a * (x ⬝ᵥ d a)
    have hlin : HasFDerivAt (fun z : ι → ℝ ↦ -y a * (z ⬝ᵥ d a))
        ((-y a) • dotProductCLM (d a)) x :=
      (hasFDerivAt_dotProduct_const (d a) x).const_mul (-y a)
    have hexp := hlin.exp.const_add (1 : ℝ)
    have hpos : 1 + Real.exp t ≠ 0 := (zero_lt_one.trans (one_lt_add_exp_logistic d y x a)).ne'
    refine (hexp.log hpos).congr_fderiv ?_
    ext v
    simp only [smul_apply, dotProductCLM_apply, smul_dotProduct, smul_eq_mul]
    ring
  have hfn : logisticUnknown d y =
      fun z : ι → ℝ ↦ ∑ a : D, Real.log (1 + Real.exp (-y a * (z ⬝ᵥ d a))) := rfl
  rw [hfn, logisticUnknownGrad_def, dotProductCLM_sum]
  exact HasFDerivAt.fun_sum fun a _ ↦ hterm a

/-- Exact Fréchet derivative of `fun z ↦ logisticKnown lam z + logisticUnknown d y z`. -/
theorem hasFDerivAt_logisticTotal {ι D : Type*} [Fintype ι] [Fintype D]
    (lam : ℝ) (d : D → ι → ℝ) (y : D → ℝ) (x : ι → ℝ) :
    HasFDerivAt (fun z ↦ logisticKnown lam z + logisticUnknown d y z)
      (dotProductCLM (logisticTotalGrad lam d y x)) x := by
  rw [logisticTotalGrad_def, dotProductCLM_add]
  exact (hasFDerivAt_logisticKnown lam x).add (hasFDerivAt_logisticUnknown d y x)

/-- Exact second Fréchet derivative `lam • (1 : Matrix ι ι ℝ)` of `logisticKnown`. -/
theorem hasFDerivAt_logisticKnownGrad {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ℝ) (x : ι → ℝ) :
    HasFDerivAt (fun z : ι → ℝ ↦ lam • z) (mulVecCLM (lam • (1 : Matrix ι ι ℝ))) x := by
  change HasFDerivAt (fun z i ↦ lam * z i)
    (ContinuousLinearMap.pi fun i ↦ dotProductCLM ((lam • (1 : Matrix ι ι ℝ)) i)) x
  rw [hasFDerivAt_pi]
  intro i
  refine ((coordCLM i).hasFDerivAt.const_mul lam).congr_fderiv ?_
  ext v
  simp only [smul_apply, coordCLM, ContinuousLinearMap.proj_apply, dotProductCLM_apply, smul_eq_mul]
  change lam * v i = ((lam • (1 : Matrix ι ι ℝ)) *ᵥ v) i
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]

/-- For `0 < lam`, the constant known Hessian `lam • (1 : Matrix ι ι ℝ)` is positive definite. -/
theorem posDef_logisticKnownHessian {ι : Type*} [DecidableEq ι]
    {lam : ℝ} (hlam : 0 < lam) :
    (lam • (1 : Matrix ι ι ℝ)).PosDef :=
  Matrix.PosDef.one.smul hlam

/-- Monotonicity of `logisticUnknownGrad`: `(x₂ - x₁) ⬝ᵥ (∇û(x₂) - ∇û(x₁)) ≥ 0`. -/
theorem logisticUnknownGrad_monotone {ι D : Type*} [Fintype ι] [Fintype D]
    (d : D → ι → ℝ) (y : D → ℝ) (x₁ x₂ : ι → ℝ) :
    0 ≤ (x₂ - x₁) ⬝ᵥ (logisticUnknownGrad d y x₂ - logisticUnknownGrad d y x₁) := by
  rw [logisticUnknownGrad_def, logisticUnknownGrad_def, ← Finset.sum_sub_distrib, dotProduct_sum]
  refine Finset.sum_nonneg fun a _ ↦ ?_
  set t₁ : ℝ := -y a * (x₁ ⬝ᵥ d a)
  set t₂ : ℝ := -y a * (x₂ ⬝ᵥ d a)
  set e₁ : ℝ := Real.exp t₁
  set e₂ : ℝ := Real.exp t₂
  have hd₁ : 0 < 1 + e₁ := by linarith [Real.exp_pos t₁]
  have hd₂ : 0 < 1 + e₂ := by linarith [Real.exp_pos t₂]
  have hterm :
      (x₂ - x₁) ⬝ᵥ ((-(y a * e₂ / (1 + e₂))) • d a - (-(y a * e₁ / (1 + e₁))) • d a) =
        (t₂ - t₁) * (e₂ - e₁) / ((1 + e₂) * (1 + e₁)) := by
    rw [← sub_smul, dotProduct_smul, smul_eq_mul, sub_dotProduct]
    have ht_diff : t₂ - t₁ = -y a * (x₂ ⬝ᵥ d a - x₁ ⬝ᵥ d a) := by dsimp only [t₁, t₂]; ring
    field_simp [hd₁.ne', hd₂.ne']
    linear_combination (e₂ - e₁) * ht_diff.symm
  rw [hterm]
  refine div_nonneg ?_ (mul_pos hd₂ hd₁).le
  rcases le_total t₁ t₂ with hle | hle
  · exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr (Real.exp_le_exp.mpr hle))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
      (sub_nonpos.mpr (Real.exp_le_exp.mpr hle))

/-- **Strong monotonicity of `logisticTotalGrad`**:
`lam * ((x₂ - x₁) ⬝ᵥ (x₂ - x₁)) ≤ (x₂ - x₁) ⬝ᵥ (logisticTotalGrad lam d y x₂ -
logisticTotalGrad lam d y x₁)`. -/
theorem logisticTotalGrad_strong_monotone {ι D : Type*} [Fintype ι] [Fintype D]
    (lam : ℝ) (d : D → ι → ℝ) (y : D → ℝ) (x₁ x₂ : ι → ℝ) :
    lam * ((x₂ - x₁) ⬝ᵥ (x₂ - x₁)) ≤
      (x₂ - x₁) ⬝ᵥ (logisticTotalGrad lam d y x₂ - logisticTotalGrad lam d y x₁) := by
  have hsplit :
      logisticTotalGrad lam d y x₂ - logisticTotalGrad lam d y x₁ =
        lam • (x₂ - x₁) + (logisticUnknownGrad d y x₂ - logisticUnknownGrad d y x₁) := by
    ext i
    simp only [logisticTotalGrad_def, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hsplit, dotProduct_add, dotProduct_smul, smul_eq_mul]
  linarith [logisticUnknownGrad_monotone d y x₁ x₂]

/-- **Strict positive secant curvature for regularized $\ell_2$ logistic regression** when
`0 < lam` and `x₂ ≠ x₁`. -/
theorem logisticTotalGrad_secant_pos {ι D : Type*} [Fintype ι] [DecidableEq ι] [Fintype D]
    {lam : ℝ} (hlam : 0 < lam) (d : D → ι → ℝ) (y : D → ℝ)
    {x₁ x₂ : ι → ℝ} (hne : x₂ ≠ x₁) :
    sbfgsSecantVec (lam • (1 : Matrix ι ι ℝ)) (x₂ - x₁)
        (logisticUnknownGrad d y x₂ - logisticUnknownGrad d y x₁) =
      logisticTotalGrad lam d y x₂ - logisticTotalGrad lam d y x₁ ∧
      0 < lam * ((x₂ - x₁) ⬝ᵥ (x₂ - x₁)) ∧
      0 < (x₂ - x₁) ⬝ᵥ (logisticTotalGrad lam d y x₂ - logisticTotalGrad lam d y x₁) := by
  have hsec :
      sbfgsSecantVec (lam • (1 : Matrix ι ι ℝ)) (x₂ - x₁)
          (logisticUnknownGrad d y x₂ - logisticUnknownGrad d y x₁) =
        logisticTotalGrad lam d y x₂ - logisticTotalGrad lam d y x₁ := by
    ext i
    simp only [sbfgsSecantVec_apply, Matrix.smul_mulVec, Matrix.one_mulVec, logisticTotalGrad_def,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hpos_lam : 0 < lam * ((x₂ - x₁) ⬝ᵥ (x₂ - x₁)) :=
    mul_pos hlam (dotProduct_self_pos_of_ne_zero (sub_ne_zero.mpr hne))
  exact ⟨hsec, hpos_lam, hpos_lam.trans_le (logisticTotalGrad_strong_monotone lam d y x₁ x₂)⟩

end LogisticRegression

/-! ### PDE-Constrained Optimal Control -/

section PDEOptimalControl

/-- Regularization component $\widehat{k}(x) = \frac{1}{2} \|x\|_2^2$ of PDE optimal control. -/
@[expose]
noncomputable def pdeControlKnown {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x ⬝ᵥ x)

/-- Definitional unfolding of `pdeControlKnown`. -/
theorem pdeControlKnown_def {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    pdeControlKnown x = (1 / 2 : ℝ) * (x ⬝ᵥ x) := rfl

/-- Reduced state vector $y(x) = A^{-1}(x + g)$ solving the discretized PDE constraint. -/
@[expose]
noncomputable def pdeControlState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (g x : ι → ℝ) : ι → ℝ :=
  A⁻¹ *ᵥ (x + g)

/-- Definitional unfolding of `pdeControlState`. -/
theorem pdeControlState_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (g x : ι → ℝ) :
    pdeControlState A g x = A⁻¹ *ᵥ (x + g) := rfl

/-- State-tracking misfit component $\widehat{u}(x) = \frac{1}{2} \|y(x) - y^*\|_2^2$. -/
@[expose]
noncomputable def pdeControlUnknown {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (g yStar x : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((pdeControlState A g x - yStar) ⬝ᵥ (pdeControlState A g x - yStar))

/-- Definitional unfolding of `pdeControlUnknown`. -/
theorem pdeControlUnknown_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (g yStar x : ι → ℝ) :
    pdeControlUnknown A g yStar x =
      (1 / 2 : ℝ) * ((pdeControlState A g x - yStar) ⬝ᵥ (pdeControlState A g x - yStar)) := rfl

/-- When `IsUnit A`, `pdeControlState A g x` satisfies `A *ᵥ pdeControlState A g x = x + g`. -/
theorem mulVec_pdeControlState {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsUnit A) (g x : ι → ℝ) :
    A *ᵥ pdeControlState A g x = x + g := by
  rw [pdeControlState_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA), Matrix.one_mulVec]

/-- Exact Fréchet derivative of `pdeControlKnown` at `x`, with gradient `x`. -/
theorem hasFDerivAt_pdeControlKnown {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    HasFDerivAt pdeControlKnown (dotProductCLM x) x := by
  have heq : pdeControlKnown = logisticKnown (ι := ι) 1 := by
    ext z; simp [pdeControlKnown_def, logisticKnown_def]
  rw [heq]
  simpa using hasFDerivAt_logisticKnown 1 x

/-- Exact second Fréchet derivative `(1 : Matrix ι ι ℝ)` of `pdeControlKnown` and its positive
definiteness. -/
theorem hasFDerivAt_pdeControlKnownGrad {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) :
    HasFDerivAt (fun z : ι → ℝ ↦ z) (mulVecCLM (1 : Matrix ι ι ℝ)) x ∧
      (1 : Matrix ι ι ℝ).PosDef :=
  ⟨by simpa using hasFDerivAt_logisticKnownGrad (ι := ι) 1 x, Matrix.PosDef.one⟩

/-- Exact Fréchet derivative of `pdeControlUnknown A g yStar` at `x`, with adjoint gradient
`(A⁻¹)ᵀ *ᵥ (pdeControlState A g x - yStar)`. -/
theorem hasFDerivAt_pdeControlUnknown {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (g yStar x : ι → ℝ) :
    HasFDerivAt (pdeControlUnknown A g yStar)
      (dotProductCLM ((A⁻¹)ᵀ *ᵥ (pdeControlState A g x - yStar))) x := by
  set r : (ι → ℝ) → (ι → ℝ) := fun z ↦ pdeControlState A g z - yStar
  have hr : HasFDerivAt r (mulVecCLM A⁻¹) x := by
    have hrew : r = fun z ↦ (mulVecCLM A⁻¹) z + (A⁻¹ *ᵥ g - yStar) := by
      ext z i
      simp only [r, pdeControlState_def, mulVecCLM_apply, Matrix.mulVec_add, Pi.sub_apply,
        Pi.add_apply]
      ring
    rw [hrew]
    simpa using (mulVecCLM A⁻¹).hasFDerivAt.add_const (A⁻¹ *ᵥ g - yStar)
  have hcomp : HasFDerivAt (pdeControlUnknown A g yStar)
      ((dotProductCLM (r x)).comp (mulVecCLM A⁻¹)) x :=
    (hasFDerivAt_pdeControlKnown (r x)).comp x hr
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, mulVecCLM_apply, dotProductCLM_apply]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

/-- When `IsUnit A`, `p = (A⁻¹)ᵀ *ᵥ (pdeControlState A g x - yStar)` solves the discrete adjoint
equation `Aᵀ *ᵥ p = pdeControlState A g x - yStar`. -/
theorem transpose_mulVec_pdeControlAdjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsUnit A) (g yStar x : ι → ℝ) :
    Aᵀ *ᵥ ((A⁻¹)ᵀ *ᵥ (pdeControlState A g x - yStar)) = pdeControlState A g x - yStar := by
  have hmul : Aᵀ * (A⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul,
      Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA), Matrix.transpose_one]
  rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]

end PDEOptimalControl

/-! ### Structured Quartic Objectives -/

section StructuredQuartics

/-- Known quartic component $\widehat{k}(x) = \frac{1}{12} \sum_i (a_i^2 x_i^4 + 12 x_i g_i)$. -/
@[expose]
noncomputable def quarticKnown {ι : Type*} [Fintype ι] (a g x : ι → ℝ) : ℝ :=
  (1 / 12 : ℝ) * ∑ i : ι, ((a i) ^ 2 * (x i) ^ 4 + 12 * x i * g i)

/-- Definitional unfolding of `quarticKnown`. -/
theorem quarticKnown_def {ι : Type*} [Fintype ι] (a g x : ι → ℝ) :
    quarticKnown a g x = (1 / 12 : ℝ) * ∑ i : ι, ((a i) ^ 2 * (x i) ^ 4 + 12 * x i * g i) := rfl

/-- Unknown separable quadratic component $\widehat{u}(x) = \frac{1}{2} \sum_i q_i x_i^2$. -/
@[expose]
noncomputable def quarticUnknown {ι : Type*} [Fintype ι] (q x : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : ι, q i * (x i) ^ 2

/-- Definitional unfolding of `quarticUnknown`. -/
theorem quarticUnknown_def {ι : Type*} [Fintype ι] (q x : ι → ℝ) :
    quarticUnknown q x = (1 / 2 : ℝ) * ∑ i : ι, q i * (x i) ^ 2 := rfl

/-- Gradient vector $\nabla \widehat{k}(x)_i = \frac{1}{3} a_i^2 x_i^3 + g_i$ of `quarticKnown`. -/
@[expose]
noncomputable def quarticKnownGrad {ι : Type*} (a g x : ι → ℝ) : ι → ℝ :=
  fun i ↦ (1 / 3 : ℝ) * (a i) ^ 2 * (x i) ^ 3 + g i

/-- Definitional unfolding of `quarticKnownGrad`. -/
theorem quarticKnownGrad_def {ι : Type*} (a g x : ι → ℝ) :
    quarticKnownGrad a g x = fun i ↦ (1 / 3 : ℝ) * (a i) ^ 2 * (x i) ^ 3 + g i := rfl

@[simp, grind =]
theorem quarticKnownGrad_apply {ι : Type*} (a g x : ι → ℝ) (i : ι) :
    quarticKnownGrad a g x i = (1 / 3 : ℝ) * (a i) ^ 2 * (x i) ^ 3 + g i := rfl

/-- Exact diagonal known Hessian $\nabla^2 \widehat{k}(x) = \mathrm{diag}(a_i^2 x_i^2)$ of
`quarticKnown`. -/
@[expose]
def quarticKnownHessian {ι : Type*} [DecidableEq ι] (a x : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal fun i ↦ (a i) ^ 2 * (x i) ^ 2

/-- Definitional unfolding of `quarticKnownHessian`. -/
theorem quarticKnownHessian_def {ι : Type*} [DecidableEq ι] (a x : ι → ℝ) :
    quarticKnownHessian a x = Matrix.diagonal fun i ↦ (a i) ^ 2 * (x i) ^ 2 := rfl

@[simp, grind =]
theorem quarticKnownHessian_apply {ι : Type*} [DecidableEq ι] (a x : ι → ℝ) (i j : ι) :
    quarticKnownHessian a x i j = if i = j then (a i) ^ 2 * (x i) ^ 2 else 0 := by
  simp [quarticKnownHessian_def, Matrix.diagonal_apply]

/-- Exact Fréchet derivative of `quarticKnown a g` at `x`, with gradient `quarticKnownGrad a g x`.
-/
theorem hasFDerivAt_quarticKnown {ι : Type*} [Fintype ι] (a g x : ι → ℝ) :
    HasFDerivAt (quarticKnown a g) (dotProductCLM (quarticKnownGrad a g x)) x := by
  have hsum :
      HasFDerivAt (fun z : ι → ℝ ↦ ∑ i : ι, ((a i) ^ 2 * (z i) ^ 4 + 12 * z i * g i))
        (∑ i : ι, (4 * (a i) ^ 2 * (x i) ^ 3 + 12 * g i) • coordCLM i) x := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have hxi : HasFDerivAt (fun z : ι → ℝ ↦ z i) (coordCLM i) x := (coordCLM i).hasFDerivAt
    refine (((hxi.pow 4).const_mul ((a i) ^ 2)).add ((hxi.const_mul (12 : ℝ)).mul_const
      (g i))).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, coordCLM, ContinuousLinearMap.proj_apply, smul_eq_mul,
      nsmul_eq_mul]
    norm_num
    ring
  refine (hsum.const_mul (1 / 12 : ℝ)).congr_fderiv ?_
  ext v
  have hsum' :
      (∑ i : ι, (4 * (a i) ^ 2 * (x i) ^ 3 + 12 * g i) • coordCLM i) v =
        ∑ i : ι, (4 * (a i) ^ 2 * (x i) ^ 3 + 12 * g i) * v i := by simp [coordCLM]
  simp only [smul_apply, dotProductCLM_apply, smul_eq_mul, hsum', Finset.mul_sum, dotProduct,
    quarticKnownGrad_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Exact Fréchet derivative of `quarticUnknown q` at `x`, with gradient `fun i ↦ q i * x i`. -/
theorem hasFDerivAt_quarticUnknown {ι : Type*} [Fintype ι] (q x : ι → ℝ) :
    HasFDerivAt (quarticUnknown q) (dotProductCLM (fun i ↦ q i * x i)) x := by
  have hsum :
      HasFDerivAt (fun z : ι → ℝ ↦ ∑ i : ι, q i * (z i) ^ 2)
        (∑ i : ι, (2 * q i * x i) • coordCLM i) x := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have hxi : HasFDerivAt (fun z : ι → ℝ ↦ z i) (coordCLM i) x := (coordCLM i).hasFDerivAt
    refine ((hxi.pow 2).const_mul (q i)).congr_fderiv ?_
    ext v
    simp only [smul_apply, coordCLM, ContinuousLinearMap.proj_apply, smul_eq_mul, nsmul_eq_mul]
    norm_num
    ring
  refine (hsum.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext v
  have hsum' : (∑ i : ι, (2 * q i * x i) • coordCLM i) v = ∑ i : ι, (2 * q i * x i) * v i := by
    simp [coordCLM]
  simp only [smul_apply, dotProductCLM_apply, smul_eq_mul, hsum', Finset.mul_sum, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Exact Fréchet derivative of `quarticKnownGrad a g` at `x`, equal to
`mulVecCLM (quarticKnownHessian a x)`. -/
theorem hasFDerivAt_quarticKnownGrad {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a g x : ι → ℝ) :
    HasFDerivAt (quarticKnownGrad a g) (mulVecCLM (quarticKnownHessian a x)) x := by
  change HasFDerivAt (fun z i ↦ (1 / 3 : ℝ) * (a i) ^ 2 * (z i) ^ 3 + g i)
    (ContinuousLinearMap.pi fun i ↦ dotProductCLM (quarticKnownHessian a x i)) x
  rw [hasFDerivAt_pi]
  intro i
  have hxi : HasFDerivAt (fun z : ι → ℝ ↦ z i) (coordCLM i) x := (coordCLM i).hasFDerivAt
  refine (((hxi.pow 3).const_mul ((1 / 3 : ℝ) * (a i) ^ 2)).add_const (g i)).congr_fderiv ?_
  ext v
  simp only [smul_apply, coordCLM, ContinuousLinearMap.proj_apply, dotProductCLM_apply,
    smul_eq_mul, nsmul_eq_mul]
  change (1 / 3 : ℝ) * (a i) ^ 2 * ((3 : ℝ) * (x i) ^ (3 - 1) * v i) =
    (quarticKnownHessian a x *ᵥ v) i
  rw [quarticKnownHessian_def, Matrix.mulVec_diagonal]
  norm_num
  ring

/-- `quarticKnownHessian a x` is symmetric everywhere. -/
theorem isSymm_quarticKnownHessian {ι : Type*} [DecidableEq ι] (a x : ι → ℝ) :
    (quarticKnownHessian a x).IsSymm :=
  Matrix.isSymm_diagonal _

/-- `quarticKnownHessian a x` is positive semidefinite for all `a, x : ι → ℝ`. -/
theorem posSemidef_quarticKnownHessian {ι : Type*} [DecidableEq ι] (a x : ι → ℝ) :
    (quarticKnownHessian a x).PosSemidef := by
  rw [quarticKnownHessian_def, Matrix.posSemidef_diagonal_iff]
  exact fun i ↦ mul_nonneg (sq_nonneg (a i)) (sq_nonneg (x i))

/-- `quarticKnownHessian a x` is positive definite whenever `∀ i, a i ≠ 0` and `∀ i, x i ≠ 0`. -/
theorem posDef_quarticKnownHessian {ι : Type*} [DecidableEq ι]
    {a x : ι → ℝ} (ha : ∀ i, a i ≠ 0) (hx : ∀ i, x i ≠ 0) :
    (quarticKnownHessian a x).PosDef := by
  rw [quarticKnownHessian_def, Matrix.posDef_diagonal_iff]
  exact fun i ↦ mul_pos (sq_pos_of_ne_zero (ha i)) (sq_pos_of_ne_zero (hx i))

end StructuredQuartics

/-! ### Joint Multi-Step `Fin 3` (`n = 3`, `k = 2`) Intended-Domain Non-Vacuity Witness -/

section MultiStepWitness

/-- **Joint multi-step `Fin 3` (`n = 3`, `k = 2`) intended-domain non-vacuity witness**: a concrete
structured quartic `f = quarticKnown a g + quarticUnknown q` on `Fin 3 → ℝ` initialized at
`x 0 = ![1, 1, 1]` over `k = 2` steps with genuinely varying positive-definite known Hessians
`K i = quarticKnownHessian a (x i)` (`K 0 ≠ K 1`, `K 1 ≠ K 2`), exact structured secant vectors
`u i = sbfgsSecantVec (K (i + 1)) (s i) (gradU (x (i + 1)) - gradU (x i))`, and positive curvature
`0 < s i ⬝ᵥ u i`, simultaneously verifying `thrm_comp_csbfgsm`, `cor_comp_icsbfgsm`,
`thrm_comp_csbfgsp`, `isUnit_csbfgspMiddle_seq`, and `inv_add_csbfgspMatrix`. -/
theorem exists_finThree_structured_witness :
    ∃ (a g q : Fin 3 → ℝ) (x s u : ℕ → Fin 3 → ℝ)
      (A₀ : Matrix (Fin 3) (Fin 3) ℝ) (K : ℕ → Matrix (Fin 3) (Fin 3) ℝ),
      x 0 = ![1, 1, 1] ∧
      HasFDerivAt (fun z ↦ quarticKnown a g z + quarticUnknown q z)
        (dotProductCLM (quarticKnownGrad a g (x 0) + fun α ↦ q α * x 0 α)) (x 0) ∧
      (∀ i, K i = quarticKnownHessian a (x i)) ∧
      (∀ i, s i = x (i + 1) - x i) ∧
      (∀ i, u i = sbfgsSecantVec (K (i + 1)) (s i)
        ((fun α ↦ q α * x (i + 1) α) - (fun α ↦ q α * x i α))) ∧
      (∀ i ≤ 2, (K i).PosDef) ∧
      K 0 ≠ K 1 ∧ K 1 ≠ K 2 ∧
      (A₀ + K 0).PosDef ∧
      (∀ i < 2, 0 < s i ⬝ᵥ u i) ∧
      (sbfgsmSeq A₀ K s u 2 = csbfgsmSeq A₀ K s u 2 ∧
        IsUnit (cbfgsMiddle (A₀ + K 0) (colMatrix s 2) (colMatrix u 2)) ∧
        (K 2 + csbfgsmSeq A₀ K s u 2).PosDef) ∧
      ((K 2 + csbfgsmSeq A₀ K s u 2)⁻¹ = icsbfgsmSeq A₀ K s u 2 ∧
        (K 2 + sbfgsmSeq A₀ K s u 2)⁻¹ = icsbfgsmSeq A₀ K s u 2) ∧
      sbfgspSeq A₀ K s u 2 = csbfgspSeq A₀ K s u 2 ∧
      IsUnit (csbfgspMiddle A₀ (colMatrix s 2) (colMatrix u 2)
        (colMatrix (sbfgspHessColSeq K s) 2)) ∧
      (K 2 + csbfgspMatrix A₀ (colMatrix s 2) (colMatrix u 2)
          (colMatrix (sbfgspHessColSeq K s) 2))⁻¹ =
        (K 2 + A₀)⁻¹ *
          (1 + csbfgspFactors A₀ (colMatrix s 2) (colMatrix u 2)
                (colMatrix (sbfgspHessColSeq K s) 2) *
            (csbfgspMiddle A₀ (colMatrix s 2) (colMatrix u 2)
                (colMatrix (sbfgspHessColSeq K s) 2) -
              (csbfgspFactors A₀ (colMatrix s 2) (colMatrix u 2)
                  (colMatrix (sbfgspHessColSeq K s) 2))ᵀ * (K 2 + A₀)⁻¹ *
                csbfgspFactors A₀ (colMatrix s 2) (colMatrix u 2)
                  (colMatrix (sbfgspHessColSeq K s) 2))⁻¹ *
            (csbfgspFactors A₀ (colMatrix s 2) (colMatrix u 2)
                (colMatrix (sbfgspHessColSeq K s) 2))ᵀ * (K 2 + A₀)⁻¹) := by
  let a : Fin 3 → ℝ := ![1, 1, 1]
  let g : Fin 3 → ℝ := ![1, -1, 2]
  let q : Fin 3 → ℝ := ![1, 3, 2]
  let x : ℕ → Fin 3 → ℝ
    | 0 => ![1, 1, 1]
    | 1 => ![2, 1, 1]
    | _ + 2 => ![2, 2, 1]
  let A₀ : Matrix (Fin 3) (Fin 3) ℝ := (2 : ℝ) • 1
  let K : ℕ → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ quarticKnownHessian a (x i)
  let s : ℕ → Fin 3 → ℝ := fun i ↦ x (i + 1) - x i
  let u : ℕ → Fin 3 → ℝ := fun i ↦
    sbfgsSecantVec (K (i + 1)) (s i) ((fun α ↦ q α * x (i + 1) α) - (fun α ↦ q α * x i α))
  have hf_grad :
      HasFDerivAt (fun z ↦ quarticKnown a g z + quarticUnknown q z)
        (dotProductCLM (quarticKnownGrad a g (x 0) + fun α ↦ q α * x 0 α)) (x 0) := by
    rw [dotProductCLM_add]
    exact (hasFDerivAt_quarticKnown a g (x 0)).add (hasFDerivAt_quarticUnknown q (x 0))
  have ha_ne : ∀ α : Fin 3, a α ≠ 0 := fun α ↦ by fin_cases α <;> norm_num [a]
  have hK_pd : ∀ i ≤ 2, (K i).PosDef := fun i hi ↦
    posDef_quarticKnownHessian ha_ne fun α ↦ by
      interval_cases i <;> fin_cases α <;> norm_num [x]
  have hK0_eq : K 0 = Matrix.diagonal ![1, 1, 1] := by
    ext α β; fin_cases α <;> fin_cases β <;> norm_num [K, a, x, quarticKnownHessian_apply]
  have hK1_eq : K 1 = Matrix.diagonal ![4, 1, 1] := by
    ext α β; fin_cases α <;> fin_cases β <;> norm_num [K, a, x, quarticKnownHessian_apply]
  have hK2_eq : K 2 = Matrix.diagonal ![4, 4, 1] := by
    ext α β; fin_cases α <;> fin_cases β <;> norm_num [K, a, x, quarticKnownHessian_apply]
  have hK01 : K 0 ≠ K 1 := fun h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0; rw [hK0_eq, hK1_eq] at h00; norm_num at h00
  have hK12 : K 1 ≠ K 2 := fun h ↦ by
    have h11 := congr_fun (congr_fun h 1) 1; rw [hK1_eq, hK2_eq] at h11; norm_num at h11
  have hs0 : s 0 = ![1, 0, 0] := by ext α; fin_cases α <;> norm_num [s, x]
  have hs1 : s 1 = ![0, 1, 0] := by ext α; fin_cases α <;> norm_num [s, x]
  have hu0 : u 0 = ![5, 0, 0] := by
    ext α; fin_cases α <;>
      norm_num [u, hs0, hK1_eq, q, x, sbfgsSecantVec_apply, Matrix.mulVec_diagonal]
  have hu1 : u 1 = ![0, 7, 0] := by
    ext α; fin_cases α <;>
      norm_num [u, hs1, hK2_eq, q, x, sbfgsSecantVec_apply, Matrix.mulVec_diagonal]
  have hB₀ : (A₀ + K 0).PosDef := by
    have heq : A₀ + K 0 = (3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      ext α β; rw [Matrix.add_apply, hK0_eq]; fin_cases α <;> fin_cases β <;> norm_num [A₀]
    rw [heq]; exact Matrix.PosDef.one.smul (by norm_num)
  have hcurv : ∀ i < 2, 0 < s i ⬝ᵥ u i := fun i hi ↦ by
    interval_cases i <;> [rw [hs0, hu0]; rw [hs1, hu1]] <;>
      norm_num [dotProduct, Fin.sum_univ_three]
  have hA₀_symm : A₀.IsSymm := Matrix.isSymm_one.smul 2
  have hK_symm : ∀ i < 2, (K (i + 1)).IsSymm := fun i _ ↦ isSymm_quarticKnownHessian a (x (i + 1))
  have hA1_eq : sbfgspSeq A₀ K s u 1 = Matrix.diagonal ![1, 2, 2] := by
    rw [sbfgspSeq_succ, sbfgspSeq_zero]; ext α β
    rw [sbfgspStep_apply, hs0, hu0, hK1_eq]
    fin_cases α <;> fin_cases β <;>
      norm_num [A₀, Matrix.mulVec, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  have hHat0_eq : sbfgspHatSeq A₀ K s u 0 = Matrix.diagonal ![6, 3, 3] := by
    rw [sbfgspHatSeq_def, sbfgspSeq_zero, hK1_eq]; ext α β
    fin_cases α <;> fin_cases β <;> norm_num [A₀]
  have hHat1_eq : sbfgspHatSeq A₀ K s u 1 = Matrix.diagonal ![5, 6, 3] := by
    rw [sbfgspHatSeq_def, hA1_eq, hK2_eq]; ext α β
    fin_cases α <;> fin_cases β <;> norm_num
  have hs_hat : ∀ i < 2, s i ⬝ᵥ (sbfgspHatSeq A₀ K s u i *ᵥ s i) ≠ 0 := fun i hi ↦ by
    interval_cases i <;> [rw [hs0, hHat0_eq]; rw [hs1, hHat1_eq]] <;>
      norm_num [Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_three]
  have hsu_ne : ∀ i < 2, s i ⬝ᵥ u i ≠ 0 := fun i hi ↦ (hcurv i hi).ne'
  have hp_eq := thrm_comp_csbfgsp hA₀_symm hK_symm hs_hat hsu_ne
  have hp_mid := isUnit_csbfgspMiddle_seq hA₀_symm hK_symm hs_hat hsu_ne
  have hK2A₀_unit : IsUnit (K 2 + A₀) := by
    have hpd : (K 2 + A₀).PosDef := by
      have heq : K 2 + A₀ = Matrix.diagonal ![6, 6, 3] := by
        rw [hK2_eq]; ext α β; fin_cases α <;> fin_cases β <;> norm_num [A₀]
      rw [heq, Matrix.posDef_diagonal_iff]; intro α; fin_cases α <;> norm_num
    exact hpd.isUnit
  have hK2Ap_unit : IsUnit (K 2 + csbfgspMatrix A₀ (colMatrix s 2) (colMatrix u 2)
      (colMatrix (sbfgspHessColSeq K s) 2)) := by
    have hHat1_pd : (sbfgspHatSeq A₀ K s u 1).PosDef := by
      rw [hHat1_eq, Matrix.posDef_diagonal_iff]; intro α; fin_cases α <;> norm_num
    have hrew : K 2 + csbfgspMatrix A₀ (colMatrix s 2) (colMatrix u 2)
        (colMatrix (sbfgspHessColSeq K s) 2) = sbfgspFullSeq A₀ K s u 2 := by
      rw [← csbfgspSeq_def, ← hp_eq, add_comm, ← sbfgspFullSeq_def]
    rw [hrew]
    exact (posDef_sbfgspFullSeq_succ hHat1_pd (hcurv 1 (by omega))).isUnit
  have hsm := thrm_comp_csbfgsm hB₀ hcurv
  have hcor := cor_comp_icsbfgsm hB₀ hcurv
  have hwood := inv_add_csbfgspMatrix hK2A₀_unit hp_mid hK2Ap_unit
  exact ⟨a, g, q, x, s, u, A₀, K, rfl, hf_grad, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    hK_pd, hK01, hK12, hB₀, hcurv, hsm, hcor, hp_eq, hp_mid, hwood⟩

end MultiStepWitness

end Papers.arxiv_2208_00057
