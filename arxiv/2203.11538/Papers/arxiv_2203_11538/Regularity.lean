module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tadej Kanduc, "Isoparametric singularity
   extraction technique for 3D potential problems in BEM", arXiv:2203.11538,
   https://arxiv.org/abs/2203.11538, DOI: https://doi.org/10.1016/j.cma.2022.115271. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_11538.Defs
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.Analysis.Calculus.ContDiffZPow

/-!
# Regularity of Isoparametric BEM Basis Functions (Appendix A.1)

Formalization of Appendix A.1 of Kanduč (`arXiv:2203.11538`, `BEM3D_singExtraction.tex`,
lines 1839–1965): regularity parameter `ζ` on sums (`zetaList`), Proposition 9 (`pr:operations`)
with counterexample (`prop9_literal_n_plus_one_disproof`) and sharp polynomial repair
(`polyTerm`, `diffXPoly`, `diffYPoly`), Lemma 10 (`lem:lemma1`), Proposition 11 (`pr:bounded`),
Proposition 12 (`pr:cont`), uniform `iteratedFDeriv` growth bounds, and Proposition 13
(`pr:smooth`).
-/

public section

open scoped Topology

namespace Papers.arxiv_2203_11538

/-! ### 1. Regularity parameter on sums -/

/-- Regularity parameter `ζ(∑ c_ℓ R^{p_ℓ} x^{q_ℓ} y^{r_ℓ}) = min_ℓ ζ(R^{p_ℓ} x^{q_ℓ} y^{r_ℓ})`
over terms with `c_ℓ ≠ 0`, taking `⊤` on empty or all-zero sums. -/
noncomputable def zetaList : List (ℝ × ℤ × ℕ × ℕ) → WithTop ℤ
  | [] => ⊤
  | (c, p, q, r) :: rest =>
    if c = 0 then zetaList rest else min (zetaParam p q r : WithTop ℤ) (zetaList rest)

@[simp] lemma zetaList_nil : zetaList [] = ⊤ := by rfl

lemma zetaList_cons_zero (p : ℤ) (q r : ℕ) (rest : List (ℝ × ℤ × ℕ × ℕ)) :
    zetaList ((0, p, q, r) :: rest) = zetaList rest := by simp [zetaList]

lemma zetaList_cons_ne_zero {c : ℝ} (hc : c ≠ 0) (p : ℤ) (q r : ℕ)
    (rest : List (ℝ × ℤ × ℕ × ℕ)) :
    zetaList ((c, p, q, r) :: rest) = min (zetaParam p q r : WithTop ℤ) (zetaList rest) := by
  simp [zetaList, hc]

lemma zetaList_append (l₁ l₂ : List (ℝ × ℤ × ℕ × ℕ)) :
    zetaList (l₁ ++ l₂) = min (zetaList l₁) (zetaList l₂) := by
  induction l₁ with
  | nil => simp
  | cons t rest ih =>
    rcases t with ⟨c, p, q, r⟩
    by_cases hc : c = 0
    · subst hc; simp [zetaList_cons_zero, ih]
    · simp [zetaList_cons_ne_zero hc, ih, min_assoc]

lemma le_zetaList_iff {m : ℤ} {terms : List (ℝ × ℤ × ℕ × ℕ)} :
    (m : WithTop ℤ) ≤ zetaList terms ↔
      ∀ t ∈ terms, t.1 ≠ 0 → m ≤ zetaParam t.2.1 t.2.2.1 t.2.2.2 := by
  induction terms with
  | nil => simp
  | cons t rest ih =>
    rcases t with ⟨c, p, q, r⟩
    by_cases hc : c = 0
    · subst hc; simp [zetaList_cons_zero, ih]
    · simp only [zetaList_cons_ne_zero hc, le_min_iff, WithTop.coe_le_coe, ih,
        List.mem_cons, forall_eq_or_imp, hc, ne_eq, not_false_eq_true, forall_true_left]

/-- Evaluation of a formal linear combination `∑ c_ℓ R^{p_ℓ} x^{q_ℓ} y^{r_ℓ}` on `ℝ²`. -/
noncomputable def evalMonomialList (Q : TauCeti.BinaryQuadraticForm ℝ)
    (terms : List (ℝ × ℤ × ℕ × ℕ)) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (terms.map fun t ↦ t.1 * monomialTerm Q t.2.1 t.2.2.1 t.2.2.2 z).sum

lemma evalMonomialList_def (Q : TauCeti.BinaryQuadraticForm ℝ)
    (terms : List (ℝ × ℤ × ℕ × ℕ)) (z : EuclideanSpace ℝ (Fin 2)) :
    evalMonomialList Q terms z =
      (terms.map fun t ↦ t.1 * monomialTerm Q t.2.1 t.2.2.1 t.2.2.2 z).sum := by rfl

@[simp] lemma evalMonomialList_nil (Q : TauCeti.BinaryQuadraticForm ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : evalMonomialList Q [] z = 0 := by simp [evalMonomialList_def]

@[simp] lemma evalMonomialList_cons (Q : TauCeti.BinaryQuadraticForm ℝ) (c : ℝ) (p : ℤ)
    (q r : ℕ) (rest : List (ℝ × ℤ × ℕ × ℕ)) (z : EuclideanSpace ℝ (Fin 2)) :
    evalMonomialList Q ((c, p, q, r) :: rest) z =
      c * monomialTerm Q p q r z + evalMonomialList Q rest z := by simp [evalMonomialList_def]

/-! ### 2. Polynomial terms, differential operators, and smoothness on `{0}ᶜ` -/

/-- General polynomial basis term `R(z)^p P(z)` with `P ∈ ℝ[X₀, X₁]`. -/
noncomputable def polyTerm (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ)
    (P : MvPolynomial (Fin 2) ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  quadR Q z ^ p * MvPolynomial.eval (fun i ↦ z i) P

lemma polyTerm_def (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ) (P : MvPolynomial (Fin 2) ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    polyTerm Q p P z = quadR Q z ^ p * MvPolynomial.eval (fun i ↦ z i) P := by rfl

lemma polyTerm_X_pow (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ) (q r : ℕ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    polyTerm Q p (MvPolynomial.X (0 : Fin 2) ^ q * MvPolynomial.X (1 : Fin 2) ^ r) z =
      monomialTerm Q p q r z := by
  rw [polyTerm_def, monomialTerm_def, map_mul, map_pow, map_pow, MvPolynomial.eval_X,
    MvPolynomial.eval_X, mul_assoc]

lemma polyTerm_zero_point {Q : TauCeti.BinaryQuadraticForm ℝ} {p : ℤ} {d : ℕ}
    {P : MvPolynomial (Fin 2) ℝ} (hP : P.IsHomogeneous d) (hpos : 1 ≤ p + (d : ℤ)) :
    polyTerm Q p P 0 = 0 := by
  rw [polyTerm_def, quadR_zero]
  by_cases hp : p = 0
  · subst hp; rw [eval_isHomogeneous_zero hP (by omega), mul_zero]
  · rw [zero_zpow p hp, zero_mul]

/-- Exact `x`-derivative numerator polynomial `p/2 (2 a X₀ + b X₁) P + formPoly Q * ∂₀ P`. -/
noncomputable def diffXPoly (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ)
    (P : MvPolynomial (Fin 2) ℝ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C ((p : ℝ) / 2) *
      (MvPolynomial.C (2 * Q.a) * MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C Q.b * MvPolynomial.X (1 : Fin 2)) * P +
    formPoly Q * MvPolynomial.pderiv 0 P

lemma diffXPoly_def (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ) (P : MvPolynomial (Fin 2) ℝ) :
    diffXPoly Q p P = MvPolynomial.C ((p : ℝ) / 2) *
      (MvPolynomial.C (2 * Q.a) * MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C Q.b * MvPolynomial.X (1 : Fin 2)) * P +
      formPoly Q * MvPolynomial.pderiv 0 P := by rfl

/-- Exact `y`-derivative numerator polynomial `p/2 (b X₀ + 2 c X₁) P + formPoly Q * ∂₁ P`. -/
noncomputable def diffYPoly (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ)
    (P : MvPolynomial (Fin 2) ℝ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C ((p : ℝ) / 2) *
      (MvPolynomial.C Q.b * MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C (2 * Q.c) * MvPolynomial.X (1 : Fin 2)) * P +
    formPoly Q * MvPolynomial.pderiv 1 P

lemma diffYPoly_def (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ) (P : MvPolynomial (Fin 2) ℝ) :
    diffYPoly Q p P = MvPolynomial.C ((p : ℝ) / 2) *
      (MvPolynomial.C Q.b * MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C (2 * Q.c) * MvPolynomial.X (1 : Fin 2)) * P +
      formPoly Q * MvPolynomial.pderiv 1 P := by rfl

/-- Coordinate-indexed differential operator on `P`. -/
noncomputable def diffPoly (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ) (i : Fin 2)
    (P : MvPolynomial (Fin 2) ℝ) : MvPolynomial (Fin 2) ℝ :=
  if i = 0 then diffXPoly Q p P else diffYPoly Q p P

@[simp] lemma diffPoly_zero (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ)
    (P : MvPolynomial (Fin 2) ℝ) : diffPoly Q p 0 P = diffXPoly Q p P := by simp [diffPoly]

@[simp] lemma diffPoly_one (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ)
    (P : MvPolynomial (Fin 2) ℝ) : diffPoly Q p 1 P = diffYPoly Q p P := by simp [diffPoly]

/-- Iterated polynomial numerator obtained from differentiating `polyTerm Q p P` along `dirs`. -/
noncomputable def iterDiffPoly (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ)
    (P : MvPolynomial (Fin 2) ℝ) : List (Fin 2) → MvPolynomial (Fin 2) ℝ
  | [] => P
  | d :: ds => iterDiffPoly Q (p - 2) (diffPoly Q p d P) ds

@[simp] lemma iterDiffPoly_nil (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ)
    (P : MvPolynomial (Fin 2) ℝ) : iterDiffPoly Q p P [] = P := by simp [iterDiffPoly]

@[simp] lemma iterDiffPoly_cons (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ)
    (P : MvPolynomial (Fin 2) ℝ) (d : Fin 2) (ds : List (Fin 2)) :
    iterDiffPoly Q p P (d :: ds) = iterDiffPoly Q (p - 2) (diffPoly Q p d P) ds := by
  simp [iterDiffPoly]

/-- Iterated coordinate directional derivative of `f : ℝ² → ℝ` along `dirs : List (Fin 2)`. -/
noncomputable def iterPartial :
    List (Fin 2) → (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ
  | [], f, z => f z
  | d :: ds, f, z =>
    iterPartial ds (fun w ↦ deriv (fun t : ℝ ↦ f (w + t • EuclideanSpace.single d (1 : ℝ))) 0) z

@[simp] lemma iterPartial_nil (f : EuclideanSpace ℝ (Fin 2) → ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    iterPartial [] f z = f z := by simp [iterPartial]

@[simp] lemma iterPartial_cons (d : Fin 2) (ds : List (Fin 2))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    iterPartial (d :: ds) f z =
      iterPartial ds
        (fun w ↦ deriv (fun t : ℝ ↦ f (w + t • EuclideanSpace.single d (1 : ℝ))) 0) z := by
  simp [iterPartial]

private lemma hom_coords_sum {P : MvPolynomial (Fin 2) ℝ} {d : ℕ} (hP : P.IsHomogeneous d)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ P.support) : m 0 + m 1 = d := by
  have hdeg : m.degree = d := by
    by_contra hne
    exact (MvPolynomial.mem_support_iff.mp hm) (hP.coeff_eq_zero hne)
  rw [← hdeg, Finsupp.degree_apply]
  simpa [Fin.sum_univ_two] using (Finset.sum_subset (Finset.subset_univ m.support)
    (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi)).symm

private lemma isHomogeneous_diffAux (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ) (α β : ℝ)
    (i : Fin 2) {P : MvPolynomial (Fin 2) ℝ} {d : ℕ} (hP : P.IsHomogeneous d) :
    (MvPolynomial.C ((p : ℝ) / 2) * (MvPolynomial.C α * MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C β * MvPolynomial.X (1 : Fin 2)) * P +
      formPoly Q * MvPolynomial.pderiv i P).IsHomogeneous (d + 1) := by
  have hlin : (MvPolynomial.C α * MvPolynomial.X (0 : Fin 2) +
      MvPolynomial.C β * MvPolynomial.X (1 : Fin 2)).IsHomogeneous 1 :=
    (MvPolynomial.IsHomogeneous.C_mul (MvPolynomial.isHomogeneous_X (R := ℝ) 0) α).add
      (MvPolynomial.IsHomogeneous.C_mul (MvPolynomial.isHomogeneous_X (R := ℝ) 1) β)
  refine MvPolynomial.IsHomogeneous.add ?_ ?_
  · rw [add_comm d 1]; exact (MvPolynomial.IsHomogeneous.C_mul hlin _).mul hP
  · cases d with
    | zero =>
      have htot := (MvPolynomial.totalDegree_zero_iff_isHomogeneous (p := P)).mpr hP
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htot, MvPolynomial.pderiv_C, mul_zero]
      exact MvPolynomial.isHomogeneous_zero _ _ _
    | succ d' =>
      simpa [Nat.add_comm 2 d', Nat.add_assoc] using (isHomogeneous_formPoly Q).mul hP.pderiv

lemma isHomogeneous_diffXPoly (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ)
    {P : MvPolynomial (Fin 2) ℝ} {d : ℕ} (hP : P.IsHomogeneous d) :
    (diffXPoly Q p P).IsHomogeneous (d + 1) := by
  rw [diffXPoly_def]; exact isHomogeneous_diffAux Q p (2 * Q.a) Q.b 0 hP

lemma isHomogeneous_diffYPoly (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ)
    {P : MvPolynomial (Fin 2) ℝ} {d : ℕ} (hP : P.IsHomogeneous d) :
    (diffYPoly Q p P).IsHomogeneous (d + 1) := by
  rw [diffYPoly_def]; exact isHomogeneous_diffAux Q p Q.b (2 * Q.c) 1 hP

lemma isHomogeneous_diffPoly (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ) (i : Fin 2)
    {P : MvPolynomial (Fin 2) ℝ} {d : ℕ} (hP : P.IsHomogeneous d) :
    (diffPoly Q p i P).IsHomogeneous (d + 1) := by
  fin_cases i <;> [exact isHomogeneous_diffXPoly Q p hP; exact isHomogeneous_diffYPoly Q p hP]

lemma isHomogeneous_iterDiffPoly (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ)
    {P : MvPolynomial (Fin 2) ℝ} {d : ℕ} (hP : P.IsHomogeneous d) (dirs : List (Fin 2)) :
    (iterDiffPoly Q p P dirs).IsHomogeneous (d + dirs.length) := by
  induction dirs generalizing p d P with
  | nil => simpa using hP
  | cons dir ds ih =>
    simpa [iterDiffPoly_cons, Nat.add_assoc, Nat.add_comm 1 ds.length] using
      ih (p - 2) (isHomogeneous_diffPoly Q p dir hP)

lemma support_card_isHomogeneous_le {P : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    (hP : P.IsHomogeneous d) : P.support.card ≤ d + 1 := by
  have hsub : P.support.image (fun m : Fin 2 →₀ ℕ ↦ m 0) ⊆ Finset.range (d + 1) := by
    intro k hk; rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
    have := hom_coords_sum hP hm; rw [Finset.mem_range]; omega
  have hinj : Set.InjOn (fun m : Fin 2 →₀ ℕ ↦ m 0) (P.support : Set (Fin 2 →₀ ℕ)) := by
    intro m₁ hm₁ m₂ hm₂ h0; dsimp only at h0
    have hs₁ := hom_coords_sum hP hm₁; have hs₂ := hom_coords_sum hP hm₂
    ext i; fin_cases i <;> [exact h0; (change m₁ 1 = m₂ 1; omega)]
  calc P.support.card = (P.support.image (fun m : Fin 2 →₀ ℕ ↦ m 0)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (d + 1)).card := Finset.card_le_card hsub
    _ = d + 1 := Finset.card_range (d + 1)

lemma l1Norm_pderiv_le {P : MvPolynomial (Fin 2) ℝ} {d : ℕ} (hP : P.IsHomogeneous d)
    (i : Fin 2) : (MvPolynomial.pderiv i P).l1Norm ≤ (d : ℝ) * P.l1Norm := by
  have hsum : MvPolynomial.pderiv i P =
      ∑ m ∈ P.support, MvPolynomial.pderiv i (MvPolynomial.monomial m (P.coeff m)) := by
    conv_lhs => rw [P.as_sum, map_sum]
  rw [hsum]
  refine (MvPolynomial.l1Norm_sum_le P.support _).trans ?_
  rw [MvPolynomial.l1Norm_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm ↦ ?_
  rw [MvPolynomial.pderiv_monomial, MvPolynomial.l1Norm_monomial, Real.norm_eq_abs, abs_mul,
    Real.norm_eq_abs, Nat.abs_cast, mul_comm (d : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  norm_cast; have := hom_coords_sum hP hm
  fin_cases i <;> [change m 0 ≤ d; change m 1 ≤ d] <;> omega

private lemma l1Norm_C_mul_X (c : ℝ) (i : Fin 2) :
    (MvPolynomial.C c * MvPolynomial.X i : MvPolynomial (Fin 2) ℝ).l1Norm ≤ |c| :=
  (MvPolynomial.l1Norm_mul_le _ _).trans (by simp)

lemma l1Norm_formPoly_le (Q : TauCeti.BinaryQuadraticForm ℝ) :
    (formPoly Q).l1Norm ≤ |Q.a| + |Q.b| + |Q.c| := by
  rw [formPoly_def]
  have hx (i : Fin 2) : (MvPolynomial.X i ^ 2 : MvPolynomial (Fin 2) ℝ).l1Norm ≤ 1 := by
    rw [sq]; exact (MvPolynomial.l1Norm_mul_le _ _).trans (by simp)
  have ha : (MvPolynomial.C Q.a * MvPolynomial.X (0 : Fin 2) ^ 2 :
      MvPolynomial (Fin 2) ℝ).l1Norm ≤ |Q.a| :=
    (MvPolynomial.l1Norm_mul_le _ _).trans
      (by simpa [MvPolynomial.l1Norm_C] using mul_le_mul_of_nonneg_left (hx 0) (abs_nonneg Q.a))
  have hb : (MvPolynomial.C Q.b * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) :
      MvPolynomial (Fin 2) ℝ).l1Norm ≤ |Q.b| :=
    (MvPolynomial.l1Norm_mul_le _ _).trans
      (by rw [MvPolynomial.l1Norm_X, mul_one]; exact l1Norm_C_mul_X Q.b 0)
  have hc : (MvPolynomial.C Q.c * MvPolynomial.X (1 : Fin 2) ^ 2 :
      MvPolynomial (Fin 2) ℝ).l1Norm ≤ |Q.c| :=
    (MvPolynomial.l1Norm_mul_le _ _).trans
      (by simpa [MvPolynomial.l1Norm_C] using mul_le_mul_of_nonneg_left (hx 1) (abs_nonneg Q.c))
  have h1 := MvPolynomial.l1Norm_add_le
    (MvPolynomial.C Q.a * MvPolynomial.X (0 : Fin 2) ^ 2 +
      MvPolynomial.C Q.b * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2))
    (MvPolynomial.C Q.c * MvPolynomial.X (1 : Fin 2) ^ 2)
  have h2 := MvPolynomial.l1Norm_add_le (MvPolynomial.C Q.a * MvPolynomial.X (0 : Fin 2) ^ 2)
    (MvPolynomial.C Q.b * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2))
  linarith

private lemma l1Norm_diffAux (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ) (α β : ℝ) (i : Fin 2)
    {P : MvPolynomial (Fin 2) ℝ} {d : ℕ} (hP : P.IsHomogeneous d) :
    (MvPolynomial.C ((p : ℝ) / 2) * (MvPolynomial.C α * MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C β * MvPolynomial.X (1 : Fin 2)) * P +
      formPoly Q * MvPolynomial.pderiv i P).l1Norm ≤
      ((|(p : ℝ)| / 2) * (|α| + |β|) + (|Q.a| + |Q.b| + |Q.c|) * d) * P.l1Norm := by
  have hlin := (MvPolynomial.l1Norm_add_le _ _).trans
    (add_le_add (l1Norm_C_mul_X α 0) (l1Norm_C_mul_X β 1))
  have hC : (MvPolynomial.C ((p : ℝ) / 2) : MvPolynomial (Fin 2) ℝ).l1Norm = |(p : ℝ)| / 2 := by
    rw [MvPolynomial.l1Norm_C, Real.norm_eq_abs, abs_div]; norm_num
  have h1 : (MvPolynomial.C ((p : ℝ) / 2) * (MvPolynomial.C α * MvPolynomial.X (0 : Fin 2) +
      MvPolynomial.C β * MvPolynomial.X (1 : Fin 2)) * P).l1Norm ≤
      (|(p : ℝ)| / 2) * (|α| + |β|) * P.l1Norm := by
    refine (MvPolynomial.l1Norm_mul_le _ P).trans (mul_le_mul_of_nonneg_right ?_ P.l1Norm_nonneg)
    refine (MvPolynomial.l1Norm_mul_le _ _).trans ?_
    rw [hC]
    exact mul_le_mul_of_nonneg_left hlin (by positivity)
  have h2 := (MvPolynomial.l1Norm_mul_le (formPoly Q) (MvPolynomial.pderiv i P)).trans
    (mul_le_mul (l1Norm_formPoly_le Q) (l1Norm_pderiv_le hP i)
      (MvPolynomial.l1Norm_nonneg _) (by positivity))
  have hadd := MvPolynomial.l1Norm_add_le
    (MvPolynomial.C ((p : ℝ) / 2) * (MvPolynomial.C α * MvPolynomial.X (0 : Fin 2) +
      MvPolynomial.C β * MvPolynomial.X (1 : Fin 2)) * P) (formPoly Q * MvPolynomial.pderiv i P)
  rw [add_mul]; linarith

lemma l1Norm_diffXPoly_le (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ)
    {P : MvPolynomial (Fin 2) ℝ} {d : ℕ} (hP : P.IsHomogeneous d) :
    (diffXPoly Q p P).l1Norm ≤
      ((|(p : ℝ)| / 2) * (2 * |Q.a| + |Q.b|) + (|Q.a| + |Q.b| + |Q.c|) * d) * P.l1Norm := by
  rw [diffXPoly_def]
  simpa [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] using
    l1Norm_diffAux Q p (2 * Q.a) Q.b 0 hP

lemma l1Norm_diffYPoly_le (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ)
    {P : MvPolynomial (Fin 2) ℝ} {d : ℕ} (hP : P.IsHomogeneous d) :
    (diffYPoly Q p P).l1Norm ≤
      ((|(p : ℝ)| / 2) * (|Q.b| + 2 * |Q.c|) + (|Q.a| + |Q.b| + |Q.c|) * d) * P.l1Norm := by
  rw [diffYPoly_def]
  simpa [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] using
    l1Norm_diffAux Q p Q.b (2 * Q.c) 1 hP

private lemma hasFDerivAt_mvPolynomial_eval_euc (P : MvPolynomial (Fin 2) ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ MvPolynomial.eval (fun i ↦ w i) P)
      (MvPolynomial.eval (fun i ↦ z i) (MvPolynomial.pderiv 0 P) •
          EuclideanSpace.proj (𝕜 := ℝ) 0 +
        MvPolynomial.eval (fun i ↦ z i) (MvPolynomial.pderiv 1 P) •
          EuclideanSpace.proj (𝕜 := ℝ) 1) z := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa [MvPolynomial.pderiv_C] using hasFDerivAt_const a z
  | add P₁ P₂ ih₁ ih₂ =>
    have h := ih₁.fun_add ih₂
    have heq : (fun w : EuclideanSpace ℝ (Fin 2) ↦
        MvPolynomial.eval (fun i ↦ w i) (P₁ + P₂)) =
        fun w ↦ MvPolynomial.eval (fun i ↦ w i) P₁ + MvPolynomial.eval (fun i ↦ w i) P₂ := by
      ext w; simp [map_add]
    rw [heq]; refine h.congr_fderiv ?_; ext v; simp [map_add]; ring
  | mul_X P₁ j ih =>
    have hm := ih.mul (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
    have heq : (fun w : EuclideanSpace ℝ (Fin 2) ↦ MvPolynomial.eval (fun i ↦ w i)
        (P₁ * MvPolynomial.X j)) =
        (fun w ↦ MvPolynomial.eval (fun i ↦ w i) P₁) * fun w ↦ w j := by ext w; simp
    rw [heq]; refine hm.congr_fderiv ?_; ext v
    fin_cases j <;> (simp [PiLp.proj_apply]; ring)

lemma hasFDerivAt_polyTerm {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q)
    (p : ℤ) (P : MvPolynomial (Fin 2) ℝ) {z : EuclideanSpace ℝ (Fin 2)} (hz : z ≠ 0) :
    HasFDerivAt (polyTerm Q p P)
      (polyTerm Q (p - 2) (diffXPoly Q p P) z • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        polyTerm Q (p - 2) (diffYPoly Q p P) z • EuclideanSpace.proj (𝕜 := ℝ) 1) z := by
  let gx := 2 * Q.a * z 0 + Q.b * z 1
  let gy := Q.b * z 0 + 2 * Q.c * z 1
  have hfn : (fun w : EuclideanSpace ℝ (Fin 2) ↦ Q.eval (w 0) (w 1)) =
      fun w ↦ MvPolynomial.eval (fun i ↦ w i) (formPoly Q) := by ext w; rw [eval_formPoly]
  have hQ_deriv : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ Q.eval (w 0) (w 1))
      (gx • EuclideanSpace.proj (𝕜 := ℝ) 0 + gy • EuclideanSpace.proj (𝕜 := ℝ) 1) z := by
    rw [hfn]; refine (hasFDerivAt_mvPolynomial_eval_euc (formPoly Q) z).congr_fderiv ?_
    ext v; simp [gx, gy, formPoly_def, PiLp.proj_apply]; ring
  have hRfn : quadR Q = fun w ↦ √(Q.eval (w 0) (w 1)) := by ext w; rw [quadR_def, quadR2_def]
  have hR : HasFDerivAt (quadR Q) ((1 / (2 * quadR Q z)) •
      (gx • EuclideanSpace.proj (𝕜 := ℝ) 0 + gy • EuclideanSpace.proj (𝕜 := ℝ) 1)) z := by
    rw [hRfn]; simpa [quadR_def, quadR2_def] using
      hQ_deriv.sqrt (hQ.eval_pos ((ne_zero_iff_coords z).mp hz)).ne'
  have hRne := hQ.quadR_ne_zero hz
  have hmul := ((hasDerivAt_zpow p (quadR Q z) (Or.inl hRne)).comp_hasFDerivAt z hR).mul
    (hasFDerivAt_mvPolynomial_eval_euc P z)
  have hRp_eq : quadR Q z ^ p = quadR Q z ^ (p - 2) * Q.eval (z 0) (z 1) := by
    rw [← hQ.quadR_sq z, show quadR Q z ^ 2 = quadR Q z ^ (2 : ℤ) by norm_cast,
      ← zpow_add₀ hRne]; ring_nf
  have hcoeff : (p : ℝ) * quadR Q z ^ (p - 1) * (1 / (2 * quadR Q z)) =
      ((p : ℝ) / 2) * quadR Q z ^ (p - 2) := by
    rw [one_div, mul_inv, mul_comm (2 : ℝ)⁻¹, ← mul_assoc, mul_assoc (p : ℝ),
      show quadR Q z ^ (p - 1) * (quadR Q z)⁻¹ = quadR Q z ^ (p - 2) by
        rw [← zpow_neg_one, ← zpow_add₀ hRne]; ring_nf]
    ring
  change HasFDerivAt (fun w ↦ quadR Q w ^ p * MvPolynomial.eval (fun i ↦ w i) P) _ z at hmul
  rw [show (fun w ↦ quadR Q w ^ p * MvPolynomial.eval (fun i ↦ w i) P) = polyTerm Q p P from
    by ext w; rw [polyTerm_def]] at hmul
  refine hmul.congr_fderiv ?_; ext v
  simp only [add_apply, smul_apply, smul_eq_mul, Function.comp_apply, polyTerm_def,
    diffXPoly_def, diffYPoly_def, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    eval_formPoly, PiLp.proj_apply, one_div]
  have hmid : (p : ℝ) * (quadR Q z ^ (p - 1) * ((2 * quadR Q z)⁻¹ * (gx * v 0 + gy * v 1))) =
      quadR Q z ^ (p - 2) * ((p : ℝ) / 2 * (gx * v 0 + gy * v 1)) := by
    have hc := congrArg (· * (gx * v 0 + gy * v 1)) hcoeff
    simp only [one_div] at hc
    calc (p : ℝ) * (quadR Q z ^ (p - 1) * ((2 * quadR Q z)⁻¹ * (gx * v 0 + gy * v 1)))
        = (p : ℝ) * quadR Q z ^ (p - 1) * (2 * quadR Q z)⁻¹ * (gx * v 0 + gy * v 1) := by ring
      _ = (p : ℝ) / 2 * quadR Q z ^ (p - 2) * (gx * v 0 + gy * v 1) := hc
      _ = _ := by ring
  change quadR Q z ^ p * _ + _ * ((p : ℝ) * quadR Q z ^ (p - 1) *
      ((2 * quadR Q z)⁻¹ * (gx * v 0 + gy * v 1))) = _
  rw [hRp_eq, show (p : ℝ) * quadR Q z ^ (p - 1) * ((2 * quadR Q z)⁻¹ * (gx * v 0 + gy * v 1)) =
    (p : ℝ) * (quadR Q z ^ (p - 1) * ((2 * quadR Q z)⁻¹ * (gx * v 0 + gy * v 1))) by ring, hmid]
  dsimp [gx, gy]; ring

private lemma hasDerivAt_line (z : EuclideanSpace ℝ (Fin 2)) (d : Fin 2) :
    HasDerivAt (fun t : ℝ ↦ z + t • EuclideanSpace.single d (1 : ℝ))
      (EuclideanSpace.single d (1 : ℝ)) 0 :=
  (((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single d (1 : ℝ))).const_add
    z).congr_deriv (one_smul ℝ _)

lemma hasDerivAt_polyTerm_x {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q)
    (p : ℤ) (P : MvPolynomial (Fin 2) ℝ) {z : EuclideanSpace ℝ (Fin 2)} (hz : z ≠ 0) :
    HasDerivAt (fun x ↦ polyTerm Q p P (mkVec2 x (z 1)))
      (polyTerm Q (p - 2) (diffXPoly Q p P) z) (z 0) := by
  have hL : (fun x : ℝ ↦ mkVec2 x (z 1)) =
      fun x ↦ z + (x - z 0) • EuclideanSpace.single 0 (1 : ℝ) := by
    ext x i; fin_cases i <;> simp [mkVec2_apply_zero, mkVec2_apply_one, EuclideanSpace.single]
  have hline : HasDerivAt (fun x : ℝ ↦ mkVec2 x (z 1))
      (EuclideanSpace.single 0 (1 : ℝ)) (z 0) := by
    rw [hL]
    exact ((((hasDerivAt_id (z 0)).sub_const (z 0)).smul_const
      (EuclideanSpace.single 0 (1 : ℝ))).const_add z).congr_deriv (one_smul ℝ _)
  have hf := hasFDerivAt_polyTerm hQ p P hz; rw [← mkVec2_eta z] at hf
  refine (hf.comp_hasDerivAt (z 0) hline).congr_deriv ?_
  simp [mkVec2_eta, PiLp.proj_apply, EuclideanSpace.single]

lemma hasDerivAt_polyTerm_y {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q)
    (p : ℤ) (P : MvPolynomial (Fin 2) ℝ) {z : EuclideanSpace ℝ (Fin 2)} (hz : z ≠ 0) :
    HasDerivAt (fun y ↦ polyTerm Q p P (mkVec2 (z 0) y))
      (polyTerm Q (p - 2) (diffYPoly Q p P) z) (z 1) := by
  have hL : (fun y : ℝ ↦ mkVec2 (z 0) y) =
      fun y ↦ z + (y - z 1) • EuclideanSpace.single 1 (1 : ℝ) := by
    ext y i; fin_cases i <;> simp [mkVec2_apply_zero, mkVec2_apply_one, EuclideanSpace.single]
  have hline : HasDerivAt (fun y : ℝ ↦ mkVec2 (z 0) y)
      (EuclideanSpace.single 1 (1 : ℝ)) (z 1) := by
    rw [hL]
    exact ((((hasDerivAt_id (z 1)).sub_const (z 1)).smul_const
      (EuclideanSpace.single 1 (1 : ℝ))).const_add z).congr_deriv (one_smul ℝ _)
  have hf := hasFDerivAt_polyTerm hQ p P hz; rw [← mkVec2_eta z] at hf
  refine (hf.comp_hasDerivAt (z 1) hline).congr_deriv ?_
  simp [mkVec2_eta, PiLp.proj_apply, EuclideanSpace.single]

lemma deriv_polyTerm_dir {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q)
    (p : ℤ) (P : MvPolynomial (Fin 2) ℝ) (d : Fin 2)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ≠ 0) :
    deriv (fun t : ℝ ↦ polyTerm Q p P (z + t • EuclideanSpace.single d (1 : ℝ))) 0 =
      polyTerm Q (p - 2) (diffPoly Q p d P) z := by
  have hf := hasFDerivAt_polyTerm hQ p P hz
  rw [show z = z + (0 : ℝ) • EuclideanSpace.single d (1 : ℝ) by simp] at hf
  rw [show (fun t : ℝ ↦ polyTerm Q p P (z + t • EuclideanSpace.single d (1 : ℝ))) =
      polyTerm Q p P ∘ fun t : ℝ ↦ z + t • EuclideanSpace.single d (1 : ℝ) from rfl,
    (hf.comp_hasDerivAt 0 (hasDerivAt_line z d)).deriv]
  fin_cases d <;> simp [PiLp.proj_apply, EuclideanSpace.single]

private lemma iterPartial_congr_compl_zero (ds : List (Fin 2))
    (f g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hfg : Set.EqOn f g {(0 : EuclideanSpace ℝ (Fin 2))}ᶜ)
    {w : EuclideanSpace ℝ (Fin 2)} (hw : w ≠ 0) :
    iterPartial ds f w = iterPartial ds g w := by
  induction ds generalizing f g with
  | nil => simpa using hfg hw
  | cons d' ds' ih' =>
    refine ih' _ _ fun u hu ↦ ?_
    have hcont : ContinuousAt (fun t : ℝ ↦ u + t • EuclideanSpace.single d' (1 : ℝ)) 0 := by
      fun_prop
    have hx0 : u + (0 : ℝ) • EuclideanSpace.single d' (1 : ℝ) ∈
        ({(0 : EuclideanSpace ℝ (Fin 2))}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) := by
      simpa using hu
    have hnhds : (fun t : ℝ ↦ f (u + t • EuclideanSpace.single d' (1 : ℝ))) =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ ↦ g (u + t • EuclideanSpace.single d' (1 : ℝ)) := by
      filter_upwards [hcont.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hx0)] with t ht
      exact hfg ht
    exact hnhds.deriv_eq

lemma iterPartial_polyTerm_compl_zero {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q)
    (p : ℤ) (P : MvPolynomial (Fin 2) ℝ) (dirs : List (Fin 2))
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ≠ 0) :
    iterPartial dirs (polyTerm Q p P) z =
      polyTerm Q (p - 2 * (dirs.length : ℤ)) (iterDiffPoly Q p P dirs) z := by
  induction dirs generalizing p P z with
  | nil => simp
  | cons d ds ih =>
    simp only [iterPartial_cons, iterDiffPoly_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [iterPartial_congr_compl_zero ds _ _ (fun w hw ↦ deriv_polyTerm_dir hQ p P d hw) hz,
      ih (p - 2) (diffPoly Q p d P) hz]
    ring_nf

/-- Smoothness (`ContDiffOn ℝ ⊤`, analytic) of `polyTerm Q p P` on `ℝ² \ {0}`. -/
theorem contDiffOn_polyTerm_compl_zero {n : WithTop ℕ∞}
    {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q) (p : ℤ)
    (P : MvPolynomial (Fin 2) ℝ) :
    ContDiffOn ℝ n (polyTerm Q p P) {(0 : EuclideanSpace ℝ (Fin 2))}ᶜ := by
  have hcoord : ∀ j : Fin 2, ContDiff ℝ n (fun w : EuclideanSpace ℝ (Fin 2) ↦ w j) := fun j ↦ by
    simpa [PiLp.proj_apply] using ContinuousLinearMap.contDiff (EuclideanSpace.proj (𝕜 := ℝ) j)
  have heval : ContDiff ℝ n (fun w : EuclideanSpace ℝ (Fin 2) ↦ Q.eval (w 0) (w 1)) := by
    rw [show (fun w : EuclideanSpace ℝ (Fin 2) ↦ Q.eval (w 0) (w 1)) =
        fun w ↦ Q.a * w 0 ^ 2 + Q.b * w 0 * w 1 + Q.c * w 1 ^ 2 by
      ext w; rw [TauCeti.BinaryQuadraticForm.eval_def]]
    have h0 := hcoord 0; have h1 := hcoord 1; fun_prop
  have hsqrt : ContDiffOn ℝ n (quadR Q) {(0 : EuclideanSpace ℝ (Fin 2))}ᶜ := by
    rw [show quadR Q = fun w ↦ √(Q.eval (w 0) (w 1)) from by ext w; rw [quadR_def, quadR2_def]]
    exact heval.contDiffOn.sqrt fun w hw ↦ (hQ.eval_pos ((ne_zero_iff_coords w).mp hw)).ne'
  have hRp : ContDiffOn ℝ n (fun w ↦ quadR Q w ^ p) {(0 : EuclideanSpace ℝ (Fin 2))}ᶜ :=
    ContDiffOn.zpow hsqrt (Or.inl fun w hw ↦ hQ.quadR_ne_zero hw)
  have hP : ContDiff ℝ n (fun w : EuclideanSpace ℝ (Fin 2) ↦
      MvPolynomial.eval (fun i ↦ w i) P) := by
    induction P using MvPolynomial.induction_on with
    | C a => simpa using contDiff_const
    | add P₁ P₂ ih₁ ih₂ => simpa [map_add] using ih₁.add ih₂
    | mul_X P₁ j ih => simpa [map_mul, MvPolynomial.eval_X] using ih.mul (hcoord j)
  rw [show polyTerm Q p P = fun w ↦ quadR Q w ^ p * MvPolynomial.eval (fun i ↦ w i) P from
    by ext w; rw [polyTerm_def]]
  exact hRp.mul hP.contDiffOn

/-! ### 3. Proposition 9 (`pr:operations`), Counterexample, and Sharp Repair -/

/-- Multiplicativity of `monomialTerm` on `ℝ² \ {0}` (Proposition 9, bullet 1). -/
theorem monomialTerm_mul {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q)
    (p₁ p₂ : ℤ) (q₁ r₁ q₂ r₂ : ℕ) {z : EuclideanSpace ℝ (Fin 2)} (hz : z ≠ 0) :
    monomialTerm Q p₁ q₁ r₁ z * monomialTerm Q p₂ q₂ r₂ z =
      monomialTerm Q (p₁ + p₂) (q₁ + q₂) (r₁ + r₂) z := by
  rw [monomialTerm_def, monomialTerm_def, monomialTerm_def]
  calc quadR Q z ^ p₁ * z 0 ^ q₁ * z 1 ^ r₁ * (quadR Q z ^ p₂ * z 0 ^ q₂ * z 1 ^ r₂)
      = (quadR Q z ^ p₁ * quadR Q z ^ p₂) * (z 0 ^ q₁ * z 0 ^ q₂) * (z 1 ^ r₁ * z 1 ^ r₂) := by
        ring
    _ = quadR Q z ^ (p₁ + p₂) * z 0 ^ (q₁ + q₂) * z 1 ^ (r₁ + r₂) := by
        rw [← zpow_add₀ (hQ.quadR_ne_zero hz), ← pow_add, ← pow_add]

/-- Additivity of `zetaParam` under multiplication (Proposition 9, bullet 1). -/
theorem zetaParam_add (p₁ p₂ : ℤ) (q₁ r₁ q₂ r₂ : ℕ) :
    zetaParam (p₁ + p₂) (q₁ + q₂) (r₁ + r₂) = zetaParam p₁ q₁ r₁ + zetaParam p₂ q₂ r₂ := by
  rw [zetaParam_def, zetaParam_def, zetaParam_def]; push_cast; ring

lemma isPosDefForm_unitHexForm : IsPosDefForm ⟨1, 1, 1⟩ := by
  rw [isPosDefForm_iff, TauCeti.BinaryQuadraticForm.discrim_def, discrim]; norm_num

/-- **Counterexample**: Proposition 9 bullet 2 and eqs. (A.7)–(A.8) fail literally for
`n = 1` because differentiating `x^q` yields a third monomial `x^{q-1} y^{r+2}` in `R^{p-2}`
when `q ≥ 1`. No 2-term sum `c₀ R^{p₀} x^{q₀} y^{r₀} + c₁ R^{p₁} x^{q₁} y^{r₁}` can match
`∂/∂x (R(x,y)^{-3} x)` for `Q = ⟨1, 1, 1⟩`. -/
theorem prop9_literal_n_plus_one_disproof :
    ¬ ∃ (p₀ p₁ : ℤ) (q₀ r₀ q₁ r₁ : ℕ) (c₀ c₁ : ℝ),
      ∀ z : EuclideanSpace ℝ (Fin 2), z ≠ 0 →
        deriv (fun x ↦ monomialTerm ⟨1, 1, 1⟩ (-3) 1 0 (mkVec2 x (z 1))) (z 0) =
          c₀ * monomialTerm ⟨1, 1, 1⟩ p₀ q₀ r₀ z +
            c₁ * monomialTerm ⟨1, 1, 1⟩ p₁ q₁ r₁ z := by
  rintro ⟨p₀, p₁, q₀, r₀, q₁, r₁, c₀, c₁, h⟩
  let Q : TauCeti.BinaryQuadraticForm ℝ := ⟨1, 1, 1⟩
  have hQ : IsPosDefForm Q := isPosDefForm_unitHexForm
  have hderiv : ∀ z : EuclideanSpace ℝ (Fin 2), z ≠ 0 →
      -2 * (z 0) ^ 2 - (1 / 2) * (z 0) * (z 1) + (z 1) ^ 2 =
        quadR Q z ^ 5 * (c₀ * monomialTerm Q p₀ q₀ r₀ z + c₁ * monomialTerm Q p₁ q₁ r₁ z) := by
    intro z hz
    have hd := hasDerivAt_polyTerm_x hQ (-3) (MvPolynomial.X (0 : Fin 2)) hz
    have hmon : (fun x ↦ monomialTerm ⟨1, 1, 1⟩ (-3) 1 0 (mkVec2 x (z 1))) =
        fun x ↦ polyTerm Q (-3) (MvPolynomial.X (0 : Fin 2)) (mkVec2 x (z 1)) := by
      ext x; simp [Q, monomialTerm_def, polyTerm_def, MvPolynomial.eval_X]
    have hhz := h z hz; rw [hmon, hd.deriv] at hhz
    have h5 : quadR Q z ^ 5 * quadR Q z ^ (-5 : ℤ) = 1 := by
      rw [show quadR Q z ^ 5 = quadR Q z ^ (5 : ℤ) by norm_cast,
        ← zpow_add₀ (hQ.quadR_ne_zero hz)]
      norm_num
    have hdx : polyTerm Q (-3 - 2) (diffXPoly Q (-3) (MvPolynomial.X (0 : Fin 2))) z =
        quadR Q z ^ (-5 : ℤ) * (-2 * (z 0) ^ 2 - (1 / 2) * (z 0) * (z 1) + (z 1) ^ 2) := by
      rw [polyTerm_def, diffXPoly_def]
      have ha : Q.a = 1 := rfl; have hb : Q.b = 1 := rfl; have hc : Q.c = 1 := rfl
      simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, map_one,
        MvPolynomial.pderiv_X_self, eval_formPoly, TauCeti.BinaryQuadraticForm.eval_def,
        ha, hb, hc, show (-3 - 2 : ℤ) = (-5 : ℤ) by norm_num]
      congr 1; push_cast; ring
    have hmul := congrArg (quadR Q z ^ 5 * ·) hhz
    rw [hdx, ← mul_assoc, h5, one_mul] at hmul; exact hmul
  have heval_pt : ∀ x y : ℝ, x ^ 2 + x * y + y ^ 2 = 1 →
      -2 * x ^ 2 - (1 / 2) * x * y + y ^ 2 = c₀ * x ^ q₀ * y ^ r₀ + c₁ * x ^ q₁ * y ^ r₁ := by
    intro x y hxy; let z := mkVec2 x y
    have hq1 : Q.eval x y = 1 := by rw [TauCeti.BinaryQuadraticForm.eval_def]; simpa [Q] using hxy
    have hz : z ≠ 0 := fun hz0 ↦ by
      have h0 : x = 0 := by simpa [z] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hz0
      have h1 : y = 0 := by simpa [z] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hz0
      rw [h0, h1] at hxy; norm_num at hxy
    have hR1 : quadR Q z = 1 := by rw [quadR_mkVec2, quadR2_def, hq1, Real.sqrt_one]
    simpa [z, monomialTerm_def, hR1, mul_assoc] using hderiv z hz
  have h10 := heval_pt 1 0 (by norm_num)
  have h01 := heval_pt 0 1 (by norm_num)
  have h1m1 := heval_pt 1 (-1) (by norm_num)
  norm_num at h10 h01 h1m1
  have hzpow : ∀ n : ℕ, (0 : ℝ) ^ n = if n = 0 then 1 else 0 := fun n ↦ by cases n <;> simp
  simp only [hzpow] at h10 h01
  rcases neg_one_pow_eq_or ℝ r₀ with hr0p | hr0p <;>
  rcases neg_one_pow_eq_or ℝ r₁ with hr1p | hr1p <;>
  · simp only [hr0p, hr1p, mul_one, mul_neg] at h1m1; split_ifs at h10 h01 <;> linarith

private lemma support_diffPoly_bounds (Q : TauCeti.BinaryQuadraticForm ℝ) (p0 : ℤ) (d : Fin 2)
    (P : MvPolynomial (Fin 2) ℝ) (a b : ℤ)
    (hP : ∀ n ∈ P.support, a ≤ (n 0 : ℤ) ∧ b ≤ (n 1 : ℤ))
    {n : Fin 2 →₀ ℕ} (hn : n ∈ (diffPoly Q p0 d P).support) :
    (a - if d = 0 then 1 else 0) ≤ (n 0 : ℤ) ∧ (b - if d = 1 then 1 else 0) ≤ (n 1 : ℤ) := by
  have step : ∀ (i : Fin 2) (lin : MvPolynomial (Fin 2) ℝ),
      n ∈ (MvPolynomial.C ((p0 : ℝ) / 2) * lin * P +
        formPoly Q * MvPolynomial.pderiv i P).support →
      (a - if i = 0 then 1 else 0) ≤ (n 0 : ℤ) ∧ (b - if i = 1 then 1 else 0) ≤ (n 1 : ℤ) := by
    intro i lin hn'
    rcases Finset.mem_union.mp (MvPolynomial.support_add hn') with hn1 | hn2
    · obtain ⟨_, _, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hn1)
      have hv' := hP v hv; fin_cases i <;> simp <;> omega
    · obtain ⟨_, _, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hn2)
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hv
      have hvi : v + Finsupp.single i 1 ∈ P.support := by
        rw [MvPolynomial.mem_support_iff]; intro hc; apply hv; simp [hc]
      have hvb := hP _ hvi
      fin_cases i <;>
        (simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at hvb ⊢;
          norm_num at hvb ⊢; omega)
  fin_cases d
  · simp only [Fin.zero_eta, diffPoly_zero, diffXPoly_def] at hn ⊢; exact step 0 _ hn
  · simp only [Fin.mk_one, diffPoly_one, diffYPoly_def] at hn ⊢; exact step 1 _ hn

private lemma support_iterDiffPoly_monomial_bounds (Q : TauCeti.BinaryQuadraticForm ℝ)
    (p : ℤ) (q r : ℕ) (dirs : List (Fin 2)) (m : Fin 2 →₀ ℕ)
    (hm : m ∈ (iterDiffPoly Q p (MvPolynomial.X 0 ^ q * MvPolynomial.X 1 ^ r) dirs).support) :
    (q : ℤ) - (dirs.count 0 : ℤ) ≤ m 0 ∧ (r : ℤ) - (dirs.count 1 : ℤ) ≤ m 1 := by
  have hgen : ∀ (P : MvPolynomial (Fin 2) ℝ) (p0 a b : ℤ),
      (∀ n ∈ P.support, a ≤ (n 0 : ℤ) ∧ b ≤ (n 1 : ℤ)) →
      ∀ m ∈ (iterDiffPoly Q p0 P dirs).support,
        a - (dirs.count 0 : ℤ) ≤ m 0 ∧ b - (dirs.count 1 : ℤ) ≤ m 1 := by
    clear m hm
    induction dirs with
    | nil => intro P p0 a b hP m hm; simpa using hP m hm
    | cons d ds ih =>
      intro P p0 a b hP m hm; simp only [iterDiffPoly_cons] at hm
      have hres := ih (diffPoly Q p0 d P) (p0 - 2) _ _
        (fun n hn ↦ support_diffPoly_bounds Q p0 d P a b hP hn) m hm
      fin_cases d <;> simp_all <;> omega
  refine hgen _ p (q : ℤ) (r : ℤ) (fun n hn ↦ ?_) m hm
  have hsingle : (MvPolynomial.X (0 : Fin 2) ^ q * MvPolynomial.X (1 : Fin 2) ^ r :
      MvPolynomial (Fin 2) ℝ) =
      MvPolynomial.monomial (Finsupp.single 0 q + Finsupp.single 1 r) 1 := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul]
  rw [hsingle, MvPolynomial.support_monomial, ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero),
    Finset.mem_singleton] at hn
  subst hn; simp

/-- Sharp repair of Proposition 9 bullet 2: the `n`-th mixed partial derivative of
`monomialTerm Q p q r` along `dirs` (length `n`) equals `polyTerm Q (p - 2*n) H` on `{0}ᶜ`,
where `H` is homogeneous of degree `q + r + n`, has at most `2*n + 1` monomials (each with
regularity `ζ = zetaParam p q r - n`). -/
theorem iterPartial_monomialTerm_eq {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q)
    (p : ℤ) (q r : ℕ) (dirs : List (Fin 2)) {z : EuclideanSpace ℝ (Fin 2)} (hz : z ≠ 0) :
    let H := iterDiffPoly Q p (MvPolynomial.X 0 ^ q * MvPolynomial.X 1 ^ r) dirs
    iterPartial dirs (monomialTerm Q p q r) z = polyTerm Q (p - 2 * dirs.length) H z ∧
      H.IsHomogeneous (q + r + dirs.length) ∧
      H.support.card ≤ 2 * dirs.length + 1 ∧
      ∀ m ∈ H.support, zetaParam (p - 2 * dirs.length) (m 0) (m 1) =
        zetaParam p q r - dirs.length := by
  dsimp only
  have hP0 : (MvPolynomial.X (0 : Fin 2) ^ q * MvPolynomial.X (1 : Fin 2) ^ r :
      MvPolynomial (Fin 2) ℝ).IsHomogeneous (q + r) :=
    (MvPolynomial.isHomogeneous_X_pow (0 : Fin 2) q).mul
      (MvPolynomial.isHomogeneous_X_pow (1 : Fin 2) r)
  have hhom := isHomogeneous_iterDiffPoly Q p hP0 dirs
  have hfn : monomialTerm Q p q r =
      polyTerm Q p (MvPolynomial.X (0 : Fin 2) ^ q * MvPolynomial.X (1 : Fin 2) ^ r) := by
    ext w; exact (polyTerm_X_pow Q p q r w).symm
  refine ⟨by rw [hfn]; exact iterPartial_polyTerm_compl_zero hQ p _ dirs hz, hhom, ?_, ?_⟩
  · let H := iterDiffPoly Q p (MvPolynomial.X 0 ^ q * MvPolynomial.X 1 ^ r) dirs
    have hcnt : dirs.count 0 + dirs.count 1 = dirs.length := by
      clear hfn hhom H; induction dirs with
      | nil => simp
      | cons d ds ih => fin_cases d <;> simp <;> omega
    let emb : (Fin 2 →₀ ℕ) → ℕ := fun m ↦ ((m 0 : ℤ) + (dirs.count 0 : ℤ) - (q : ℤ)).toNat
    have hsub : H.support.image emb ⊆ Finset.range (2 * dirs.length + 1) := by
      intro k hk; rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
      have hbd := support_iterDiffPoly_monomial_bounds Q p q r dirs m hm
      have hmdeg := hom_coords_sum hhom hm
      rw [Finset.mem_range]; dsimp only [emb]; omega
    have hinj : Set.InjOn emb (H.support : Set (Fin 2 →₀ ℕ)) := by
      intro m₁ hm₁ m₂ hm₂ heq
      have hbd₁ := support_iterDiffPoly_monomial_bounds Q p q r dirs m₁ hm₁
      have hbd₂ := support_iterDiffPoly_monomial_bounds Q p q r dirs m₂ hm₂
      have hmdeg₁ := hom_coords_sum hhom hm₁; have hmdeg₂ := hom_coords_sum hhom hm₂
      dsimp only [emb] at heq
      have h0 : m₁ 0 = m₂ 0 := by omega
      ext j; fin_cases j <;> [exact h0; (change m₁ 1 = m₂ 1; omega)]
    calc H.support.card = (H.support.image emb).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (2 * dirs.length + 1)).card := Finset.card_le_card hsub
      _ = 2 * dirs.length + 1 := Finset.card_range _
  · intro m hm; have hmdeg := hom_coords_sum hhom hm
    rw [zetaParam_def, zetaParam_def]; omega

/-! ### 4. Lemma 10, Proposition 11, and Proposition 12 -/

lemma quadR2_one_zpow_eq_rpow {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q)
    (p : ℤ) (γ : ℝ) :
    quadR2 Q 1 γ ^ p = (Q.a + Q.b * γ + Q.c * γ ^ 2) ^ ((p : ℝ) / 2) := by
  have hev : Q.eval 1 γ = Q.a + Q.b * γ + Q.c * γ ^ 2 := by
    rw [TauCeti.BinaryQuadraticForm.eval_def]; ring
  have hnonneg : 0 ≤ Q.a + Q.b * γ + Q.c * γ ^ 2 := by rw [← hev]; exact hQ.eval_nonneg 1 γ
  rw [quadR2_def, hev, Real.sqrt_eq_rpow, ← Real.rpow_intCast _ p, ← Real.rpow_mul hnonneg]
  ring_nf

/-- **Lemma 10 (`lem:lemma1`)** in the quadratic ray formulation `quadR2 Q 1 γ ^ p`. -/
theorem lemma10_quadR2_bounds {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q) (p : ℤ) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ γ : ℝ, |γ| ≤ 1 → C₁ ≤ quadR2 Q 1 γ ^ p ∧ quadR2 Q 1 γ ^ p ≤ C₂ := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hbd⟩ := hQ.quadR_norm_bounds
  have hhi_pos : 0 < c₂ * √2 := by positivity
  refine ⟨min (c₁ ^ p) ((c₂ * √2) ^ p), max (c₁ ^ p) ((c₂ * √2) ^ p),
    lt_min (zpow_pos hc₁ p) (zpow_pos hhi_pos p), lt_max_of_lt_left (zpow_pos hc₁ p),
    fun γ hγ ↦ ?_⟩
  have h := hbd (mkVec2 1 γ)
  have hnorm_lo : 1 ≤ ‖mkVec2 1 γ‖ := by
    have hsq : 1 ≤ ‖mkVec2 1 γ‖ ^ 2 := by rw [norm_sq_eq_coords]; simp [sq_nonneg γ]
    nlinarith [norm_nonneg (mkVec2 1 γ)]
  have hnorm_hi : ‖mkVec2 1 γ‖ ≤ √2 := by
    refine Real.le_sqrt_of_sq_le ?_; rw [norm_sq_eq_coords]
    have hg2 : γ ^ 2 ≤ 1 := by nlinarith [abs_le.mp hγ]
    simp; linarith
  have hRlo : c₁ ≤ quadR2 Q 1 γ :=
    calc c₁ ≤ c₁ * ‖mkVec2 1 γ‖ := by nlinarith
      _ ≤ quadR Q (mkVec2 1 γ) := h.1
      _ = quadR2 Q 1 γ := quadR_mkVec2 Q 1 γ
  have hRhi : quadR2 Q 1 γ ≤ c₂ * √2 :=
    calc quadR2 Q 1 γ = quadR Q (mkVec2 1 γ) := (quadR_mkVec2 Q 1 γ).symm
      _ ≤ c₂ * ‖mkVec2 1 γ‖ := h.2
      _ ≤ c₂ * √2 := by nlinarith
  rcases le_or_gt 0 p with hp | hp
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hp; simp only [zpow_natCast]
    exact ⟨(min_le_left _ _).trans (pow_le_pow_left₀ hc₁.le hRlo n),
      (pow_le_pow_left₀ (quadR2_nonneg Q 1 γ) hRhi n).trans (le_max_right _ _)⟩
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -p)
    rw [show p = -(n : ℤ) by omega, zpow_neg, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast,
      zpow_natCast]
    have h1 := pow_le_pow_left₀ (inv_nonneg.mpr hhi_pos.le)
      (inv_anti₀ (lt_of_lt_of_le hc₁ hRlo) hRhi) n
    have h2 := pow_le_pow_left₀ (inv_nonneg.mpr (quadR2_nonneg Q 1 γ)) (inv_anti₀ hc₁ hRlo) n
    simp only [← inv_pow] at h1 h2 ⊢
    exact ⟨(min_le_right _ _).trans h1, h2.trans (le_max_left _ _)⟩

/-- **Lemma 10 (`lem:lemma1`)**: positive two-sided bounds on `(a + b γ + c γ^2)^{p/2}` for
`|γ| ≤ 1`. -/
theorem lemma10_ray_bounds {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q) (p : ℤ) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ γ : ℝ, |γ| ≤ 1 →
      C₁ ≤ (Q.a + Q.b * γ + Q.c * γ ^ 2) ^ ((p : ℝ) / 2) ∧
        (Q.a + Q.b * γ + Q.c * γ ^ 2) ^ ((p : ℝ) / 2) ≤ C₂ := by
  obtain ⟨C₁, C₂, hC₁, hC₂, h⟩ := lemma10_quadR2_bounds hQ p
  exact ⟨C₁, C₂, hC₁, hC₂, fun γ hγ ↦ by rw [← quadR2_one_zpow_eq_rpow hQ p γ]; exact h γ hγ⟩

/-- Quantitative homogeneous polynomial bound: if `P.IsHomogeneous d` and `z ≠ 0`,
`|polyTerm Q p P z| ≤ K_Q ^ p.natAbs * P.l1Norm * ‖z‖ ^ (p + d)`. -/
lemma abs_polyTerm_le {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q) :
    ∃ K_Q ≥ 1, ∀ (p : ℤ) (d : ℕ) (P : MvPolynomial (Fin 2) ℝ), P.IsHomogeneous d →
      ∀ z : EuclideanSpace ℝ (Fin 2), z ≠ 0 →
        |polyTerm Q p P z| ≤ K_Q ^ p.natAbs * P.l1Norm * ‖z‖ ^ (p + (d : ℤ)) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hbd⟩ := hQ.quadR_norm_bounds
  refine ⟨max (max c₂ c₁⁻¹) 1, le_max_right _ _, fun p d P hP z hz ↦ ?_⟩
  set K_Q := max (max c₂ c₁⁻¹) 1
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hRp : quadR Q z ^ p ≤ K_Q ^ p.natAbs * ‖z‖ ^ p := by
    rcases le_or_gt 0 p with hp | hp
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hp; simp only [Int.natAbs_natCast, zpow_natCast]
      have hR : quadR Q z ≤ K_Q * ‖z‖ := (hbd z).2.trans
        (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _)) hnorm_pos.le)
      simpa [mul_pow] using pow_le_pow_left₀ (quadR_nonneg Q z) hR n
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -p)
      rw [show p.natAbs = n by omega, show p = -(n : ℤ) by omega, zpow_neg, zpow_neg,
        zpow_natCast, zpow_natCast, ← inv_pow, ← inv_pow]
      have hinv : (quadR Q z)⁻¹ ≤ K_Q * ‖z‖⁻¹ :=
        calc (quadR Q z)⁻¹ ≤ (c₁ * ‖z‖)⁻¹ := inv_anti₀ (mul_pos hc₁ hnorm_pos) (hbd z).1
          _ = c₁⁻¹ * ‖z‖⁻¹ := mul_inv c₁ ‖z‖
          _ ≤ K_Q * ‖z‖⁻¹ := mul_le_mul_of_nonneg_right
            (le_trans (le_max_right _ _) (le_max_left _ _)) (by positivity)
      simpa [mul_pow] using pow_le_pow_left₀ (inv_nonneg.mpr (quadR_nonneg Q z)) hinv n
  rw [polyTerm_def, abs_mul, abs_of_nonneg (zpow_nonneg (quadR_nonneg Q z) p)]
  have h1 := mul_le_mul hRp (abs_eval_le_l1Norm hP z) (abs_nonneg _)
    (mul_nonneg (pow_nonneg (by linarith [le_max_right (max c₂ c₁⁻¹) (1 : ℝ)]) _)
      (zpow_nonneg hnorm_pos.le p))
  have hzpow : ‖z‖ ^ p * ‖z‖ ^ d = ‖z‖ ^ (p + (d : ℤ)) := by
    rw [show ‖z‖ ^ d = ‖z‖ ^ (d : ℤ) by norm_cast, ← zpow_add₀ (norm_ne_zero_iff.mpr hz)]
  calc quadR Q z ^ p * |MvPolynomial.eval (fun i ↦ z i) P|
      ≤ K_Q ^ p.natAbs * ‖z‖ ^ p * (P.l1Norm * ‖z‖ ^ d) := h1
    _ = K_Q ^ p.natAbs * P.l1Norm * ‖z‖ ^ (p + (d : ℤ)) := by rw [← hzpow]; ring

/-- Homogeneous polynomial version of Proposition 11 (`pr:bounded`): if `p + d = 0`, then
`|polyTerm Q p P z| ≤ K * P.l1Norm` with `K` depending only on `Q, p`. -/
theorem prop11_polyTerm_bounded {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q)
    (p : ℤ) :
    ∃ K > 0, ∀ (d : ℕ) (P : MvPolynomial (Fin 2) ℝ),
      P.IsHomogeneous d → p + (d : ℤ) = 0 → ∀ z, |polyTerm Q p P z| ≤ K * P.l1Norm := by
  obtain ⟨K_Q, hK, hbd⟩ := abs_polyTerm_le hQ
  refine ⟨K_Q ^ p.natAbs, pow_pos (by linarith) _, fun d P hP hzeta z ↦ ?_⟩
  by_cases hz : z = 0
  · subst hz; rw [polyTerm_def, quadR_zero]
    by_cases hp : p = 0
    · subst hp; obtain rfl : d = 0 := by omega
      simpa using abs_eval_le_l1Norm hP 0
    · rw [zero_zpow p hp, zero_mul, abs_zero]
      exact mul_nonneg (pow_nonneg (by linarith) _) P.l1Norm_nonneg
  · have h := hbd p d P hP z hz; rwa [hzeta, zpow_zero, mul_one] at h

/-- **Proposition 11 (`pr:bounded`)**: if `zetaParam p q r = 0`, then `monomialTerm Q p q r` is
uniformly bounded on `ℝ²`. -/
theorem prop11_bounded {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q)
    {p : ℤ} {q r : ℕ} (hzeta : zetaParam p q r = 0) :
    ∃ C > 0, ∀ z : EuclideanSpace ℝ (Fin 2), |monomialTerm Q p q r z| ≤ C := by
  obtain ⟨K, hK, hbd⟩ := prop11_polyTerm_bounded hQ p
  let P : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 ^ q * MvPolynomial.X 1 ^ r
  have hP : P.IsHomogeneous (q + r) :=
    (MvPolynomial.isHomogeneous_X_pow (0 : Fin 2) q).mul
      (MvPolynomial.isHomogeneous_X_pow (1 : Fin 2) r)
  refine ⟨K * (P.l1Norm + 1), mul_pos hK (by linarith [P.l1Norm_nonneg]), fun z ↦ ?_⟩
  rw [← polyTerm_X_pow]
  nlinarith [hbd (q + r) P hP (by rw [zetaParam_def] at hzeta; omega) z, hK, P.l1Norm_nonneg]

/-- Homogeneous polynomial version of Proposition 12 (`pr:cont`): if `1 ≤ p + d`, then
`polyTerm Q p P` is continuous on `ℝ²`, vanishes at `0`, and satisfies
`|polyTerm Q p P z| ≤ C * ‖z‖ ^ (p + d).toNat`. -/
theorem prop12_polyTerm_continuous {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q)
    {p : ℤ} {d : ℕ} {P : MvPolynomial (Fin 2) ℝ} (hP : P.IsHomogeneous d)
    (hzeta : 1 ≤ p + (d : ℤ)) :
    Continuous (polyTerm Q p P) ∧ polyTerm Q p P 0 = 0 ∧
      ∃ C > 0, ∀ z : EuclideanSpace ℝ (Fin 2),
        |polyTerm Q p P z| ≤ C * ‖z‖ ^ (p + (d : ℤ)).toNat := by
  obtain ⟨K_Q, hK, hbd⟩ := abs_polyTerm_le hQ
  have hz0 := polyTerm_zero_point (Q := Q) hP hzeta
  let C : ℝ := K_Q ^ p.natAbs * (P.l1Norm + 1)
  have hC : 0 < C := mul_pos (pow_pos (by linarith) _) (by linarith [P.l1Norm_nonneg])
  have hbound : ∀ z : EuclideanSpace ℝ (Fin 2),
      |polyTerm Q p P z| ≤ C * ‖z‖ ^ (p + (d : ℤ)).toNat := fun z ↦ by
    by_cases hz : z = 0
    · subst hz; rw [hz0, abs_zero, norm_zero, zero_pow (by omega), mul_zero]
    · have h := hbd p d P hP z hz
      have hzpow : ‖z‖ ^ (p + (d : ℤ)) = ‖z‖ ^ (p + (d : ℤ)).toNat := by
        conv_lhs => rw [show p + (d : ℤ) = (((p + (d : ℤ)).toNat : ℕ) : ℤ) by omega]
        norm_cast
      rw [hzpow] at h
      exact h.trans (mul_le_mul_of_nonneg_right
        (by dsimp [C]; nlinarith [pow_nonneg (by linarith : 0 ≤ K_Q) p.natAbs])
        (pow_nonneg (norm_nonneg z) _))
  have hcont : Continuous (polyTerm Q p P) := by
    rw [continuous_iff_continuousAt]; intro z
    by_cases hz : z = 0
    · subst hz; rw [ContinuousAt, hz0, Metric.tendsto_nhds]; intro ε hε
      have hpow_lim : Filter.Tendsto (fun w : EuclideanSpace ℝ (Fin 2) ↦
          C * ‖w‖ ^ (p + (d : ℤ)).toNat) (𝓝 0) (𝓝 0) := by
        have ht := Filter.Tendsto.const_mul C
          (((continuous_norm (E := EuclideanSpace ℝ (Fin 2))).continuousAt (x := 0)).tendsto.pow
            (p + (d : ℤ)).toNat)
        simpa [zero_pow (by omega : (p + (d : ℤ)).toNat ≠ 0)] using ht
      filter_upwards [(Metric.tendsto_nhds.mp hpow_lim) ε hε] with w hw
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg hC.le (pow_nonneg (norm_nonneg w) _))] at hw
      rw [Real.dist_eq, sub_zero]; exact lt_of_le_of_lt (hbound w) hw
    · exact ((contDiffOn_polyTerm_compl_zero hQ p P (n := 0)).continuousOn.continuousAt
        (isOpen_compl_singleton.mem_nhds hz))
  exact ⟨hcont, hz0, C, hC, hbound⟩

/-- **Proposition 12 (`pr:cont`)**: if `1 ≤ zetaParam p q r`, then `monomialTerm Q p q r` is
continuous on `ℝ²`, vanishes at `0`, and satisfies `|monomialTerm Q p q r z| ≤ C * ‖z‖ ^ ζ`. -/
theorem prop12_continuous {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q)
    {p : ℤ} {q r : ℕ} (hzeta : 1 ≤ zetaParam p q r) :
    Continuous (monomialTerm Q p q r) ∧ monomialTerm Q p q r 0 = 0 ∧
      ∃ C > 0, ∀ z : EuclideanSpace ℝ (Fin 2),
        |monomialTerm Q p q r z| ≤ C * ‖z‖ ^ (zetaParam p q r).toNat := by
  have hP : (MvPolynomial.X (0 : Fin 2) ^ q * MvPolynomial.X (1 : Fin 2) ^ r :
      MvPolynomial (Fin 2) ℝ).IsHomogeneous (q + r) :=
    (MvPolynomial.isHomogeneous_X_pow (0 : Fin 2) q).mul
      (MvPolynomial.isHomogeneous_X_pow (1 : Fin 2) r)
  have hres := prop12_polyTerm_continuous hQ (p := p) hP
    (by push_cast; rw [zetaParam_def] at hzeta; omega)
  rw [show (p + ((q + r : ℕ) : ℤ)).toNat = (zetaParam p q r).toNat by
    rw [zetaParam_def]; omega] at hres
  rw [show monomialTerm Q p q r = polyTerm Q p (MvPolynomial.X (0 : Fin 2) ^ q *
    MvPolynomial.X (1 : Fin 2) ^ r) from by ext w; exact (polyTerm_X_pow Q p q r w).symm]
  exact hres

theorem prop12_evalMonomialList_continuous {Q : TauCeti.BinaryQuadraticForm ℝ}
    (hQ : IsPosDefForm Q) {terms : List (ℝ × ℤ × ℕ × ℕ)}
    (hzeta : ((1 : ℤ) : WithTop ℤ) ≤ zetaList terms) :
    Continuous (evalMonomialList Q terms) ∧ evalMonomialList Q terms 0 = 0 := by
  rw [le_zetaList_iff] at hzeta
  induction terms with
  | nil => rw [show evalMonomialList Q [] = 0 from by ext z; simp]; exact ⟨continuous_const, rfl⟩
  | cons t rest ih =>
    rcases t with ⟨c, p, q, r⟩
    obtain ⟨hc_cont, hc0⟩ := ih fun u hu ↦ hzeta u (List.mem_cons_of_mem _ hu)
    by_cases hc : c = 0
    · subst hc; rw [show evalMonomialList Q ((0, p, q, r) :: rest) = evalMonomialList Q rest from
        by ext z; simp]; exact ⟨hc_cont, hc0⟩
    · obtain ⟨hcont_t, h0_t, _⟩ := prop12_continuous hQ (hzeta (c, p, q, r) List.mem_cons_self hc)
      rw [show evalMonomialList Q ((c, p, q, r) :: rest) =
        fun z ↦ c * monomialTerm Q p q r z + evalMonomialList Q rest z from by ext z; simp]
      exact ⟨(continuous_const.mul hcont_t).add hc_cont, by simp [h0_t, hc0]⟩

/-! ### 5. Quantitative `iteratedFDeriv` bounds and Proposition 13 (`pr:smooth`) -/

private lemma norm_iteratedFDeriv_smul_proj_le (g : EuclideanSpace ℝ (Fin 2) → ℝ) (i : Fin 2)
    (k : ℕ) (z : EuclideanSpace ℝ (Fin 2)) (hg : ContDiffAt ℝ k g z) :
    ‖iteratedFDeriv ℝ k (fun w ↦ g w • EuclideanSpace.proj (𝕜 := ℝ) i) z‖ ≤
      ‖iteratedFDeriv ℝ k g z‖ := by
  rw [iteratedFDeriv_smul_const_apply hg]
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
  have hproj : ‖EuclideanSpace.proj (𝕜 := ℝ) i‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
      rw [one_mul, PiLp.proj_apply, Real.norm_eq_abs]; exact PiLp.norm_apply_le w i
  have hsmul : ‖(ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.proj (𝕜 := ℝ) i)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t ↦ by
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, norm_smul,
        Real.norm_eq_abs, one_mul]
      exact mul_le_of_le_one_right (abs_nonneg t) hproj
  exact (mul_le_mul_of_nonneg_right hsmul (norm_nonneg _)).trans_eq (one_mul _)

/-- Explicit uniform derivative growth bound for `polyTerm Q p P` on `{0}ᶜ`. -/
theorem norm_iteratedFDeriv_polyTerm_le {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q)
    (k : ℕ) :
    ∃ C > 0, ∃ K_Q ≥ 1, ∀ (p : ℤ) (d : ℕ) (P : MvPolynomial (Fin 2) ℝ),
      P.IsHomogeneous d → ∀ z : EuclideanSpace ℝ (Fin 2), z ≠ 0 →
        ‖iteratedFDeriv ℝ k (polyTerm Q p P) z‖ ≤
          C * K_Q ^ (|p - 2 * (k : ℤ)|).toNat *
            (|(p : ℝ)| + (d : ℝ) + 2 * (k : ℝ) + 1) ^ k *
              P.l1Norm * ‖z‖ ^ (p + (d : ℤ) - (k : ℤ)) := by
  obtain ⟨K_Q, hK, hbase⟩ := abs_polyTerm_le hQ
  suffices hmain : ∀ k : ℕ, ∃ C > 0, ∀ (p : ℤ) (d : ℕ) (P : MvPolynomial (Fin 2) ℝ),
      P.IsHomogeneous d → ∀ z : EuclideanSpace ℝ (Fin 2), z ≠ 0 →
        ‖iteratedFDeriv ℝ k (polyTerm Q p P) z‖ ≤
          C * K_Q ^ (|p - 2 * (k : ℤ)|).toNat *
            (|(p : ℝ)| + (d : ℝ) + 2 * (k : ℝ) + 1) ^ k *
              P.l1Norm * ‖z‖ ^ (p + (d : ℤ) - (k : ℤ)) by
    obtain ⟨C, hC, h⟩ := hmain k; exact ⟨C, hC, K_Q, hK, h⟩
  clear k; intro k; induction k with
  | zero =>
    refine ⟨1, one_pos, fun p d P hP z hz ↦ ?_⟩
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.cast_zero, mul_zero, sub_zero,
      ← Int.natCast_natAbs, Int.toNat_natCast]
    simpa using hbase p d P hP z hz
  | succ k ih =>
    obtain ⟨C, hC, hIH⟩ := ih
    let M_Q : ℝ := |Q.a| + |Q.b| + |Q.c|
    have hMQ : 0 < M_Q := by
      dsimp [M_Q]; linarith [hQ.a_pos, abs_of_pos hQ.a_pos, abs_nonneg Q.b, abs_nonneg Q.c]
    refine ⟨C * (2 ^ k * (2 * M_Q)), by positivity, fun p d P hP z hz ↦ ?_⟩
    let g0 := polyTerm Q (p - 2) (diffXPoly Q p P)
    let g1 := polyTerm Q (p - 2) (diffYPoly Q p P)
    let G0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      fun w ↦ g0 w • EuclideanSpace.proj 0
    let G1 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      fun w ↦ g1 w • EuclideanSpace.proj 1
    have hnhds : fderiv ℝ (polyTerm Q p P) =ᶠ[𝓝 z] (G0 + G1) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hz] with w hw
      exact (hasFDerivAt_polyTerm hQ p P hw).fderiv
    have hg0_cd : ContDiffAt ℝ k g0 z :=
      (contDiffOn_polyTerm_compl_zero hQ (p - 2) (diffXPoly Q p P)).contDiffAt
        (isOpen_compl_singleton.mem_nhds hz)
    have hg1_cd : ContDiffAt ℝ k g1 z :=
      (contDiffOn_polyTerm_compl_zero hQ (p - 2) (diffYPoly Q p P)).contDiffAt
        (isOpen_compl_singleton.mem_nhds hz)
    have hsum_norm : ‖iteratedFDeriv ℝ (k + 1) (polyTerm Q p P) z‖ ≤
        ‖iteratedFDeriv ℝ k g0 z‖ + ‖iteratedFDeriv ℝ k g1 z‖ := by
      rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map,
        (hnhds.iteratedFDeriv ℝ k).eq_of_nhds,
        iteratedFDeriv_add_apply (f := G0) (g := G1)
          (hg0_cd.smul contDiffAt_const) (hg1_cd.smul contDiffAt_const)]
      exact (norm_add_le _ _).trans (add_le_add
        (norm_iteratedFDeriv_smul_proj_le g0 0 k z hg0_cd)
        (norm_iteratedFDeriv_smul_proj_le g1 1 k z hg1_cd))
    have hp_eq : (|p - 2 - 2 * (k : ℤ)|).toNat = (|p - 2 * ((k + 1 : ℕ) : ℤ)|).toNat := by
      congr 2; push_cast; ring
    have hpow_eq : (p - 2) + ((d + 1 : ℕ) : ℤ) - (k : ℤ) =
        p + (d : ℤ) - ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    let S := |(p : ℝ)| + (d : ℝ) + 2 * ((k + 1 : ℕ) : ℝ) + 1
    let S0 := |(↑(p - 2) : ℝ)| + (↑(d + 1) : ℝ) + 2 * (k : ℝ) + 1
    have hlin_bd : S0 ≤ 2 * S := by
      have habs : |(↑(p - 2) : ℝ)| ≤ |(p : ℝ)| + 2 := by
        rw [Int.cast_sub, Int.cast_ofNat]
        exact (abs_sub (p : ℝ) (2 : ℝ)).trans (by norm_num)
      dsimp [S0, S]; push_cast at habs ⊢; linarith [abs_nonneg (p : ℝ)]
    let W := C * K_Q ^ (|p - 2 * ((k + 1 : ℕ) : ℤ)|).toNat *
      ‖z‖ ^ (p + (d : ℤ) - ((k + 1 : ℕ) : ℤ))
    have hW : 0 ≤ W :=
      mul_nonneg (mul_nonneg hC.le (pow_nonneg (by linarith) _)) (zpow_nonneg (norm_nonneg z) _)
    have hstep : ∀ {P' : MvPolynomial (Fin 2) ℝ}, P'.IsHomogeneous (d + 1) →
        ‖iteratedFDeriv ℝ k (polyTerm Q (p - 2) P') z‖ ≤ W * (2 ^ k * S ^ k) * P'.l1Norm := by
      intro P' hP'; have hIH' := hIH (p - 2) (d + 1) P' hP' z hz; rw [hp_eq, hpow_eq] at hIH'
      refine hIH'.trans ?_
      change C * K_Q ^ (|p - 2 * ((k + 1 : ℕ) : ℤ)|).toNat * S0 ^ k * P'.l1Norm *
          ‖z‖ ^ (p + (d : ℤ) - ((k + 1 : ℕ) : ℤ)) ≤ W * (2 ^ k * S ^ k) * P'.l1Norm
      have h' : C * K_Q ^ (|p - 2 * ((k + 1 : ℕ) : ℤ)|).toNat * S0 ^ k * P'.l1Norm *
          ‖z‖ ^ (p + (d : ℤ) - ((k + 1 : ℕ) : ℤ)) ≤
          C * K_Q ^ (|p - 2 * ((k + 1 : ℕ) : ℤ)|).toNat * (2 ^ k * S ^ k) * P'.l1Norm *
            ‖z‖ ^ (p + (d : ℤ) - ((k + 1 : ℕ) : ℤ)) := by
        gcongr
        · exact P'.l1Norm_nonneg
        · simpa [mul_pow] using pow_le_pow_left₀ (by positivity) hlin_bd k
      simpa [W, mul_assoc, mul_left_comm, mul_comm] using h'
    have hl1_sum : (diffXPoly Q p P).l1Norm + (diffYPoly Q p P).l1Norm ≤
        (2 * M_Q) * S * P.l1Norm := by
      have hcoef : (|(p : ℝ)| / 2) * (2 * |Q.a| + |Q.b|) + (|Q.a| + |Q.b| + |Q.c|) * d +
          ((|(p : ℝ)| / 2) * (|Q.b| + 2 * |Q.c|) + (|Q.a| + |Q.b| + |Q.c|) * d) =
          M_Q * (|(p : ℝ)| + 2 * (d : ℝ)) := by dsimp [M_Q]; ring
      have hpd : |(p : ℝ)| + 2 * (d : ℝ) ≤ 2 * S := by
        dsimp [S]; push_cast; linarith [abs_nonneg (p : ℝ)]
      calc (diffXPoly Q p P).l1Norm + (diffYPoly Q p P).l1Norm
          ≤ M_Q * (|(p : ℝ)| + 2 * (d : ℝ)) * P.l1Norm := by
              nlinarith [l1Norm_diffXPoly_le Q p hP, l1Norm_diffYPoly_le Q p hP, hcoef]
        _ ≤ M_Q * (2 * S) * P.l1Norm := by gcongr; exact P.l1Norm_nonneg
        _ = (2 * M_Q) * S * P.l1Norm := by ring
    calc ‖iteratedFDeriv ℝ (k + 1) (polyTerm Q p P) z‖
        ≤ ‖iteratedFDeriv ℝ k g0 z‖ + ‖iteratedFDeriv ℝ k g1 z‖ := hsum_norm
      _ ≤ W * (2 ^ k * S ^ k) * ((diffXPoly Q p P).l1Norm + (diffYPoly Q p P).l1Norm) := by
          linarith [hstep (isHomogeneous_diffXPoly Q p hP),
            hstep (isHomogeneous_diffYPoly Q p hP)]
      _ ≤ W * (2 ^ k * S ^ k) * ((2 * M_Q) * S * P.l1Norm) :=
          mul_le_mul_of_nonneg_left hl1_sum (mul_nonneg hW (by positivity))
      _ = C * (2 ^ k * (2 * M_Q)) * K_Q ^ (|p - 2 * ((k + 1 : ℕ) : ℤ)|).toNat *
            S ^ (k + 1) * P.l1Norm * ‖z‖ ^ (p + (d : ℤ) - ((k + 1 : ℕ) : ℤ)) := by
          dsimp [W]; rw [pow_succ]; ring

private lemma hasFDerivAt_polyTerm_zero {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q)
    {p : ℤ} {d : ℕ} {P : MvPolynomial (Fin 2) ℝ} (hP : P.IsHomogeneous d)
    (hzeta : 2 ≤ p + (d : ℤ)) :
    HasFDerivAt (polyTerm Q p P) (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  obtain ⟨_, h0, C, hC, hbd⟩ := prop12_polyTerm_continuous hQ (p := p) hP (by omega)
  intro c hc
  have hlim : Filter.Tendsto (fun h : EuclideanSpace ℝ (Fin 2) ↦
      C * ‖h‖ ^ ((p + (d : ℤ)).toNat - 1)) (𝓝 0) (𝓝 0) := by
    have ht := Filter.Tendsto.const_mul C
      (((continuous_norm (E := EuclideanSpace ℝ (Fin 2))).continuousAt (x := 0)).tendsto.pow
        ((p + (d : ℤ)).toNat - 1))
    simpa [zero_pow (by omega : (p + (d : ℤ)).toNat - 1 ≠ 0)] using ht
  filter_upwards [(Metric.tendsto_nhds.mp hlim) c hc] with h hh
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg hC.le (pow_nonneg (norm_nonneg h) _))] at hh
  rw [show ‖polyTerm Q p P (0 + h) - polyTerm Q p P 0 -
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) h‖ = |polyTerm Q p P h| by simp [h0]]
  have hpow : ‖h‖ ^ (p + (d : ℤ)).toNat = ‖h‖ ^ ((p + (d : ℤ)).toNat - 1) * ‖h‖ := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ (p + (d : ℤ)).toNat), pow_succ]
  calc |polyTerm Q p P h| ≤ C * ‖h‖ ^ (p + (d : ℤ)).toNat := hbd h
    _ = C * ‖h‖ ^ ((p + (d : ℤ)).toNat - 1) * ‖h‖ := by rw [hpow]; ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)

private lemma iteratedFDeriv_smul_const_eq_zero {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → ℝ} {L : F}
    {k : ℕ} {x : E} (hg : ContDiffAt ℝ k g x) (h0 : iteratedFDeriv ℝ k g x = 0) :
    iteratedFDeriv ℝ k (fun y ↦ g y • L) x = 0 := by
  rw [iteratedFDeriv_smul_const_apply hg, h0]; ext m; simp

/-- Homogeneous polynomial version of Proposition 13 (`pr:smooth`): if `(n : ℤ) + 1 ≤ p + d`,
then `polyTerm Q p P` is `C^n` on all of `ℝ²` and all `iteratedFDeriv ℝ k` (`k ≤ n`) and
iterated partial derivatives of order `≤ n` vanish at `0`. -/
theorem prop13_polyTerm_smooth {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q) (n : ℕ) :
    ∀ (p : ℤ) (d : ℕ) (P : MvPolynomial (Fin 2) ℝ),
      P.IsHomogeneous d → (n : ℤ) + 1 ≤ p + (d : ℤ) →
        ContDiff ℝ n (polyTerm Q p P) ∧
          (∀ k ≤ n, iteratedFDeriv ℝ k (polyTerm Q p P) 0 = 0) ∧
          (∀ dirs : List (Fin 2), dirs.length ≤ n → iterPartial dirs (polyTerm Q p P) 0 = 0) := by
  induction n with
  | zero =>
    intro p d P hP hzeta
    obtain ⟨hcont, hz0, _⟩ := prop12_polyTerm_continuous hQ (p := p) hP (by simpa using hzeta)
    refine ⟨contDiff_zero.mpr hcont, fun k hk ↦ ?_, fun dirs hdirs ↦ ?_⟩
    · obtain rfl : k = 0 := by omega
      ext m; simp [hz0]
    · cases dirs with | nil => simp [hz0] | cons _ _ => simp at hdirs
  | succ n ih =>
    intro p d P hP hzeta; push_cast at hzeta
    have hx_hom := isHomogeneous_diffXPoly Q p hP
    have hy_hom := isHomogeneous_diffYPoly Q p hP
    have hx_zeta : (n : ℤ) + 1 ≤ (p - 2) + ((d + 1 : ℕ) : ℤ) := by push_cast; omega
    obtain ⟨hx_cd, hx_ifd, hx_ip⟩ := ih (p - 2) (d + 1) (diffXPoly Q p P) hx_hom hx_zeta
    obtain ⟨hy_cd, hy_ifd, hy_ip⟩ := ih (p - 2) (d + 1) (diffYPoly Q p P) hy_hom hx_zeta
    let gx := polyTerm Q (p - 2) (diffXPoly Q p P)
    let gy := polyTerm Q (p - 2) (diffYPoly Q p P)
    let L0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
    let L1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
    let F' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      fun w ↦ gx w • L0 + gy w • L1
    have hF'_deriv : ∀ w, HasFDerivAt (polyTerm Q p P) (F' w) w := fun w ↦ by
      by_cases hw : w = 0
      · subst hw
        have hx0 := polyTerm_zero_point (Q := Q) (p := p - 2) hx_hom (by push_cast; omega)
        have hy0 := polyTerm_zero_point (Q := Q) (p := p - 2) hy_hom (by push_cast; omega)
        have hF0 : F' 0 = 0 := by simp [F', gx, gy, hx0, hy0]
        rw [hF0]; exact hasFDerivAt_polyTerm_zero hQ hP (by omega)
      · exact hasFDerivAt_polyTerm hQ p P hw
    have hcd : ContDiff ℝ (n + 1 : ℕ) (polyTerm Q p P) := by
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_hasFDerivAt]
      exact ⟨F', (hx_cd.smul contDiff_const).add (hy_cd.smul contDiff_const), hF'_deriv⟩
    refine ⟨hcd, ?_, ?_⟩
    · intro k hk
      cases k with
      | zero =>
        have h0 := polyTerm_zero_point (Q := Q) (p := p) hP (by omega); ext m; simp [h0]
      | succ j =>
        have hj : j ≤ n := by omega
        have hfd : fderiv ℝ (polyTerm Q p P) = F' := by
          ext w v; exact congrArg (· v) (hF'_deriv w).fderiv
        rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, hfd]
        have hjn : (j : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) :=
          WithTop.coe_le_coe.mpr (Nat.cast_le.mpr hj)
        have hg0_cd := (hx_cd.of_le hjn).contDiffAt (x := 0)
        have hg1_cd := (hy_cd.of_le hjn).contDiffAt (x := 0)
        have heq_ifd : iteratedFDeriv ℝ j F' 0 = 0 := by
          rw [show F' = (fun w ↦ gx w • L0) + (fun w ↦ gy w • L1) from rfl,
            iteratedFDeriv_add_apply (f := fun w ↦ gx w • L0) (g := fun w ↦ gy w • L1)
              (hg0_cd.smul contDiffAt_const) (hg1_cd.smul contDiffAt_const),
            iteratedFDeriv_smul_const_eq_zero hg0_cd (hx_ifd j hj),
            iteratedFDeriv_smul_const_eq_zero hg1_cd (hy_ifd j hj), add_zero]
        rw [heq_ifd, map_zero]
    · intro dirs hdirs
      cases dirs with
      | nil => exact polyTerm_zero_point (Q := Q) (p := p) hP (by omega)
      | cons d ds =>
        simp only [List.length_cons] at hdirs
        have hstep : (fun w ↦ deriv (fun t : ℝ ↦ polyTerm Q p P
            (w + t • EuclideanSpace.single d (1 : ℝ))) 0) =
            polyTerm Q (p - 2) (diffPoly Q p d P) := by
          ext w
          have hf : HasFDerivAt (polyTerm Q p P) (F' w)
              (w + (0 : ℝ) • EuclideanSpace.single d (1 : ℝ)) := by
            simpa using hF'_deriv w
          rw [show (fun t : ℝ ↦ polyTerm Q p P (w + t • EuclideanSpace.single d (1 : ℝ))) =
              polyTerm Q p P ∘ fun t : ℝ ↦ w + t • EuclideanSpace.single d (1 : ℝ) from rfl,
            (hf.comp_hasDerivAt 0 (hasDerivAt_line w d)).deriv]
          fin_cases d <;> simp [F', gx, gy, L0, L1, PiLp.proj_apply, EuclideanSpace.single]
        rw [iterPartial_cons, hstep]
        fin_cases d <;> [exact hx_ip ds (by omega); exact hy_ip ds (by omega)]

/-- **Proposition 13 (`pr:smooth`)**: if `(n : ℤ) + 1 ≤ zetaParam p q r`, then
`monomialTerm Q p q r` is `C^n` on all of `ℝ²` and all `iteratedFDeriv ℝ k` (`k ≤ n`) as well as
all iterated partial derivatives of order `≤ n` vanish at `0`. -/
theorem prop13_smooth {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q)
    (n : ℕ) {p : ℤ} {q r : ℕ} (hzeta : (n : ℤ) + 1 ≤ zetaParam p q r) :
    ContDiff ℝ n (monomialTerm Q p q r) ∧
      (∀ k ≤ n, iteratedFDeriv ℝ k (monomialTerm Q p q r) 0 = 0) ∧
      (∀ dirs : List (Fin 2),
        dirs.length ≤ n → iterPartial dirs (monomialTerm Q p q r) 0 = 0) := by
  have hP : (MvPolynomial.X (0 : Fin 2) ^ q * MvPolynomial.X (1 : Fin 2) ^ r :
      MvPolynomial (Fin 2) ℝ).IsHomogeneous (q + r) :=
    (MvPolynomial.isHomogeneous_X_pow (0 : Fin 2) q).mul
      (MvPolynomial.isHomogeneous_X_pow (1 : Fin 2) r)
  rw [show monomialTerm Q p q r =
      polyTerm Q p (MvPolynomial.X (0 : Fin 2) ^ q * MvPolynomial.X (1 : Fin 2) ^ r) from
    by ext w; exact (polyTerm_X_pow Q p q r w).symm]
  exact prop13_polyTerm_smooth hQ n p (q + r) _ hP
    (by push_cast; rw [zetaParam_def] at hzeta; omega)

theorem prop13_evalMonomialList_smooth {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q)
    (n : ℕ) {terms : List (ℝ × ℤ × ℕ × ℕ)}
    (hzeta : (((n : ℤ) + 1 : ℤ) : WithTop ℤ) ≤ zetaList terms) :
    ContDiff ℝ n (evalMonomialList Q terms) ∧
      ∀ k ≤ n, iteratedFDeriv ℝ k (evalMonomialList Q terms) 0 = 0 := by
  rw [le_zetaList_iff] at hzeta
  induction terms with
  | nil =>
    rw [show evalMonomialList Q [] = 0 from by ext z; simp]
    refine ⟨contDiff_const, fun k _ ↦ ?_⟩
    cases k with | zero => ext m; simp | succ j => simp
  | cons t rest ih =>
    rcases t with ⟨c, p, q, r⟩
    obtain ⟨hcd_rest, h0_rest⟩ := ih fun u hu ↦ hzeta u (List.mem_cons_of_mem _ hu)
    by_cases hc : c = 0
    · subst hc; rw [show evalMonomialList Q ((0, p, q, r) :: rest) = evalMonomialList Q rest from
        by ext z; simp]; exact ⟨hcd_rest, h0_rest⟩
    · obtain ⟨hcd_t, h0_t, _⟩ := prop13_smooth hQ n (hzeta (c, p, q, r) List.mem_cons_self hc)
      rw [show evalMonomialList Q ((c, p, q, r) :: rest) =
        (fun z ↦ c * monomialTerm Q p q r z) + evalMonomialList Q rest from by ext z; simp]
      refine ⟨(contDiff_const.mul hcd_t).add hcd_rest, fun k hk ↦ ?_⟩
      have hkn : (k : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) :=
        WithTop.coe_le_coe.mpr (Nat.cast_le.mpr hk)
      have hcd1 := ((contDiff_const (c := c) |>.mul hcd_t).of_le hkn).contDiffAt (x := 0)
      have hcd2 := (hcd_rest.of_le hkn).contDiffAt (x := 0)
      rw [iteratedFDeriv_add_apply hcd1 hcd2, h0_rest k hk, add_zero]
      rw [show (fun z ↦ c * monomialTerm Q p q r z) = c • monomialTerm Q p q r from
          by ext z; simp [smul_eq_mul],
        iteratedFDeriv_const_smul_apply ((hcd_t.of_le hkn).contDiffAt),
        h0_t k hk, smul_zero]

end Papers.arxiv_2203_11538

end
