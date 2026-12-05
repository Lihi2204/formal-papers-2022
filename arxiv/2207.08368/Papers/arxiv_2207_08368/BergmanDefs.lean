/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun Xu, Shanli Ye, Zhihui Zhou, "A
   Derivative-Hilbert operator Acting on Dirichlet spaces", arXiv:2207.08368,
   https://arxiv.org/abs/2207.08368. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08368.BergmanBridge
public import Papers.arxiv_2207_08368.Defs

/-!
# Bergman Space Identification and Boundedness Predicate

Connects the $\alpha = 2$ Dirichlet space `DirichletSpace 2` to the classical Bergman space
`Complex.DiskBergmanSpace 2` via `weightedBergmanEquiv`, and defines the Bergman-space boundedness
predicate `IsBoundedDerivHilbertOnBergman` for the Derivative-Hilbert operator $\mathcal{DH}_\mu$,
together with its equivalence to `IsBoundedDerivHilbert μ 2 2`.

## Main declarations

* `Papers.arxiv_2207_08368.dirichletTwoEquivBergman`,
  `Papers.arxiv_2207_08368.dirichletTwoEquivBergman_apply_fun`,
  `Papers.arxiv_2207_08368.dirichletTwoEquivBergman_symm_apply_fun`,
  `Papers.arxiv_2207_08368.taylorCoeffCLM_dirichletTwoEquivBergman`,
  `Papers.arxiv_2207_08368.coeff_dirichletTwoEquivBergman_symm`: canonical linear isometric
  equivalence $\mathcal{D}_2 \simeq A^2$ with `Complex.DiskBergmanSpace 2` and pointwise /
  Taylor-coefficient compatibility lemmas.
* `Papers.arxiv_2207_08368.IsBoundedDerivHilbertOnBergman`,
  `Papers.arxiv_2207_08368.isBoundedDerivHilbertOnBergman_def`,
  `Papers.arxiv_2207_08368.isBoundedDerivHilbertOnBergman_iff_exists`,
  `Papers.arxiv_2207_08368.isBoundedDerivHilbertOnBergman_iff`: boundedness predicate for
  $\mathcal{DH}_\mu$ on $A^2$ and its equivalence with boundedness on $\mathcal{D}_2$.

## Source correspondence

In `main.tex` (`arXiv:2207.08368`):
- Section 1 (`main.tex:50-56`): identification $\mathcal{D}_2 = A^2(\mathbb{D})$ of the
  $\alpha = 2$ Dirichlet space with the classical Bergman space.
- Section 2 (`main.tex:248-251`, Corollary 2.1): boundedness of $\mathcal{DH}_\mu$ on
  $A^2 = \mathcal{D}_2$.

## References

* Y. Xu, S. Ye, and Z. Zhou, *A Derivative-Hilbert operator Acting on Dirichlet spaces*,
  arXiv:2207.08368.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2207_08368

local instance instFactOneLeTwoBergmanDefs : Fact (1 ≤ (2 : ℝ)) := ⟨one_le_two⟩

/-- Canonical linear isometric equivalence $\mathcal{D}_2 \simeq A^2$ with the Bergman space
`Complex.DiskBergmanSpace 2`. -/
def dirichletTwoEquivBergman : DirichletSpace 2 ≃ₗᵢ[ℂ] Complex.DiskBergmanSpace 2 :=
  weightedBergmanEquiv dirichletWeight_two

theorem dirichletTwoEquivBergman_apply_fun (f : DirichletSpace 2) (z : ℂ) :
    dirichletTwoEquivBergman f z = f z :=
  weightedBergmanEquiv_apply_fun dirichletWeight_two f z

theorem dirichletTwoEquivBergman_symm_apply_fun (f : Complex.DiskBergmanSpace 2) (z : ℂ) :
    dirichletTwoEquivBergman.symm f z = f z :=
  weightedBergmanEquiv_symm_apply_fun dirichletWeight_two f z

theorem taylorCoeffCLM_dirichletTwoEquivBergman (f : DirichletSpace 2) (n : ℕ) :
    Complex.DiskBergmanSpace.taylorCoeffCLM 2 n (dirichletTwoEquivBergman f) = f.coeff n :=
  taylorCoeffCLM_weightedBergmanEquiv dirichletWeight_two f n

theorem coeff_dirichletTwoEquivBergman_symm (f : Complex.DiskBergmanSpace 2) (n : ℕ) :
    (dirichletTwoEquivBergman.symm f).coeff n =
      Complex.DiskBergmanSpace.taylorCoeffCLM 2 n f :=
  coeff_weightedBergmanEquiv_symm dirichletWeight_two f n

/-- Boundedness of $\mathcal{DH}_\mu$ on the Bergman space
$A^2 = \mathrm{DiskBergmanSpace}\;2$. -/
def IsBoundedDerivHilbertOnBergman (μ : Measure ℝ) : Prop :=
  μ (Set.Ico (0 : ℝ) 1) < ⊤ ∧
    ∃ T : Complex.DiskBergmanSpace 2 →L[ℂ] Complex.DiskBergmanSpace 2,
      ∀ f : Complex.DiskBergmanSpace 2, ∀ z ∈ Metric.ball (0 : ℂ) 1,
        T f z = derivHilbertOpFun μ (fun n ↦ Complex.DiskBergmanSpace.taylorCoeffCLM 2 n f) z

theorem isBoundedDerivHilbertOnBergman_def (μ : Measure ℝ) :
    IsBoundedDerivHilbertOnBergman μ =
      (μ (Set.Ico (0 : ℝ) 1) < ⊤ ∧
        ∃ T : Complex.DiskBergmanSpace 2 →L[ℂ] Complex.DiskBergmanSpace 2,
          ∀ f : Complex.DiskBergmanSpace 2, ∀ z ∈ Metric.ball (0 : ℂ) 1,
            T f z = derivHilbertOpFun μ
              (fun n ↦ Complex.DiskBergmanSpace.taylorCoeffCLM 2 n f) z) := by
  rfl

theorem isBoundedDerivHilbertOnBergman_iff_exists {μ : Measure ℝ} [IsFiniteMeasure μ] :
    IsBoundedDerivHilbertOnBergman μ ↔
      ∃ T : Complex.DiskBergmanSpace 2 →L[ℂ] Complex.DiskBergmanSpace 2,
        ∀ f : Complex.DiskBergmanSpace 2, ∀ z ∈ Metric.ball (0 : ℂ) 1,
          T f z = derivHilbertOpFun μ
            (fun n ↦ Complex.DiskBergmanSpace.taylorCoeffCLM 2 n f) z := by
  rw [isBoundedDerivHilbertOnBergman_def]
  exact and_iff_right (measure_lt_top μ _)

/-- Boundedness of $\mathcal{DH}_\mu$ on $A^2$ is equivalent to boundedness on
$\mathcal{D}_2$. -/
theorem isBoundedDerivHilbertOnBergman_iff (μ : Measure ℝ) :
    IsBoundedDerivHilbertOnBergman μ ↔ IsBoundedDerivHilbert μ 2 2 := by
  rw [isBoundedDerivHilbertOnBergman_def, isBoundedDerivHilbert_def]
  constructor
  · rintro ⟨hμ, T, hT⟩
    refine ⟨hμ, dirichletTwoEquivBergman.symm.toLinearIsometry.toContinuousLinearMap.comp
      (T.comp dirichletTwoEquivBergman.toLinearIsometry.toContinuousLinearMap),
      fun f z hz ↦ ?_⟩
    change dirichletTwoEquivBergman.symm (T (dirichletTwoEquivBergman f)) z = _
    rw [dirichletTwoEquivBergman_symm_apply_fun, hT (dirichletTwoEquivBergman f) z hz]
    have hcoeff : (fun n ↦ Complex.DiskBergmanSpace.taylorCoeffCLM 2 n
        (dirichletTwoEquivBergman f)) = f.coeff :=
      funext (taylorCoeffCLM_dirichletTwoEquivBergman f)
    rw [hcoeff]
  · rintro ⟨hμ, T, hT⟩
    refine ⟨hμ, dirichletTwoEquivBergman.toLinearIsometry.toContinuousLinearMap.comp
      (T.comp dirichletTwoEquivBergman.symm.toLinearIsometry.toContinuousLinearMap),
      fun f z hz ↦ ?_⟩
    change dirichletTwoEquivBergman (T (dirichletTwoEquivBergman.symm f)) z = _
    rw [dirichletTwoEquivBergman_apply_fun, hT (dirichletTwoEquivBergman.symm f) z hz]
    have hcoeff : (dirichletTwoEquivBergman.symm f).coeff =
        fun n ↦ Complex.DiskBergmanSpace.taylorCoeffCLM 2 n f :=
      funext (coeff_dirichletTwoEquivBergman_symm f)
    rw [hcoeff]

end Papers.arxiv_2207_08368
