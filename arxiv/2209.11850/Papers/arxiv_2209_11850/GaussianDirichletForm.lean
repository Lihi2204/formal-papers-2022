module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ira Herbst, "Griffiths inequalities for
   non-interacting rotors", arXiv:2209.11850 (v1), https://arxiv.org/abs/2209.11850. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_11850.GaussianTrotter

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Gaussian Site Gradient, Dirichlet Form Positivity, and Polynomial Derivative Bounds

This module develops the differential calculus and Dirichlet form infrastructure on
`GaussianSpinConfig n N` needed for Section 3 (`Proposition 3.1`) of Ira Herbst,
*Griffiths inequalities for non-interacting rotors* (`arXiv:2209.11850v1`, lines 518–524):

1. **Gaussian site gradient and Dirichlet form**: defining $\nabla_i f(x) \in \mathbb{R}^n$
   (`gaussianSiteGrad`) and $\int \sum_{i=1}^N \langle \nabla_i f, \nabla_i g \rangle\, d\mu$
   (`gaussianDirichletForm`), we show that $f, g \in \mathcal{E}_{\mathrm{Gauss}}$ implies
   $\sum_{i=1}^N \langle \nabla_i f, \nabla_i g \rangle \in \mathcal{E}_{\mathrm{Gauss}}$, whence
   `griffiths_first_gaussian` gives `0 ≤ gaussianDirichletForm n N F f g`.
2. **Ornstein–Uhlenbeck differential operator and polynomial growth bounds**: defining
   $(A u)(x) = \Delta u(x) - \langle \widetilde{F} x, \nabla u(x) \rangle$ (`ouGeneratorApply`),
   we establish smoothness and polynomial growth of derivatives up to order 3
   (`HasPolyGrowthDeriv3`) for all elements of $\mathcal{E}_{\mathrm{Gauss}}$.

## Main declarations

- `gaussianSiteGrad`, `gaussianDirichletForm`, `gaussianDirichletForm_nonneg`: site gradient,
  Dirichlet form, and positivity on $\mathcal{E}_{\mathrm{Gauss}}$.
- `ouGeneratorApply`, `HasPolyGrowthDeriv3`, `hasPolyGrowthDeriv3_of_mem_gaussianCone`:
  Ornstein–Uhlenbeck differential operator and derivative growth bounds.

## Source correspondence

- `main.tex` (`arXiv:2209.11850v1`, Section 3, lines 518–524):
  - Gaussian Dirichlet form $\int \nabla f \cdot \nabla g\, e^{-Q}\, dx$ and positivity on
    $\mathcal{E}$: `gaussianSiteGrad`, `gaussianDirichletForm`, `gaussianDirichletForm_nonneg`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter Topology NormedSpace
open scoped ENNReal NNReal BigOperators RealInnerProductSpace Kronecker MatrixOrder Matrix

namespace Papers.arxiv_2209_11850

/-! ### 1. Gaussian Site Gradient and Dirichlet Form Positivity -/

section GaussianDirichletForm

private def coordCLM {n N : ℕ} (q : Fin N × Fin n) : GaussianSpinConfig n N →L[ℝ] ℝ :=
  (PiLp.proj (2 : ℝ≥0∞) (fun _ : Fin N × Fin n ↦ ℝ) q).toContinuousLinearMap

@[simp]
private lemma coordCLM_single {n N : ℕ} (p q : Fin N × Fin n) :
    coordCLM (n := n) (N := N) p (EuclideanSpace.single q (1 : ℝ)) = if p = q then 1 else 0 := by
  change (EuclideanSpace.single q (1 : ℝ)).ofLp p = _
  simp

private lemma differentiable_inner_spinAt (n N : ℕ) (r s : Fin N) :
    Differentiable ℝ (fun x : GaussianSpinConfig n N ↦ ⟪spinAt r x, spinAt s x⟫) := by
  have heq : (fun x : GaussianSpinConfig n N ↦ ⟪spinAt r x, spinAt s x⟫) =
      fun x ↦ ∑ a : Fin n, coordCLM (r, a) x * coordCLM (s, a) x := by
    ext x; exact inner_spinAt_eq_sum r s x
  rw [heq]; fun_prop

/-- Site gradient $\nabla_i f(x) \in \mathbb{R}^n$ of
$f : \mathrm{GaussianSpinConfig}\ n\ N \to \mathbb{R}$ at spin site $i \in \mathrm{Fin}\ N$. -/
def gaussianSiteGrad (n N : ℕ) (i : Fin N) (f : GaussianSpinConfig n N → ℝ)
    (x : GaussianSpinConfig n N) : GaussianSpinSite n :=
  WithLp.toLp 2 (fun a : Fin n ↦ fderiv ℝ f x (EuclideanSpace.single (i, a) 1))

/-- Definitional unfolding of `gaussianSiteGrad`. -/
theorem gaussianSiteGrad_def (n N : ℕ) (i : Fin N) (f : GaussianSpinConfig n N → ℝ)
    (x : GaussianSpinConfig n N) :
    gaussianSiteGrad n N i f x =
      WithLp.toLp 2 (fun a : Fin n ↦ fderiv ℝ f x (EuclideanSpace.single (i, a) 1)) := rfl

@[simp]
theorem gaussianSiteGrad_apply (n N : ℕ) (i : Fin N) (f : GaussianSpinConfig n N → ℝ)
    (x : GaussianSpinConfig n N) (a : Fin n) :
    (gaussianSiteGrad n N i f x).ofLp a = fderiv ℝ f x (EuclideanSpace.single (i, a) 1) := rfl

/-- Gaussian Dirichlet form $\int \sum_{i=1}^N \langle \nabla_i f(x), \nabla_i g(x) \rangle\,
d\mu(x)$ against `gaussianSpinMeasure n N F` (Herbst, Section 3, line 519). -/
def gaussianDirichletForm (n N : ℕ) (F : Matrix (Fin N) (Fin N) ℝ)
    (f g : GaussianSpinConfig n N → ℝ) : ℝ :=
  ∫ x, ∑ i : Fin N, ⟪gaussianSiteGrad n N i f x, gaussianSiteGrad n N i g x⟫
    ∂gaussianSpinMeasure n N F

/-- Definitional unfolding of `gaussianDirichletForm`. -/
theorem gaussianDirichletForm_def (n N : ℕ) (F : Matrix (Fin N) (Fin N) ℝ)
    (f g : GaussianSpinConfig n N → ℝ) :
    gaussianDirichletForm n N F f g =
      ∫ x, ∑ i : Fin N, ⟪gaussianSiteGrad n N i f x, gaussianSiteGrad n N i g x⟫
        ∂gaussianSpinMeasure n N F := rfl

private lemma gaussianSiteGrad_const (n N : ℕ) (i : Fin N) (c : ℝ)
    (x : GaussianSpinConfig n N) :
    gaussianSiteGrad n N i (fun _ ↦ c) x = 0 := by
  ext a
  simp [gaussianSiteGrad_apply]

private lemma gaussianSiteGrad_add (n N : ℕ) (i : Fin N) {f g : GaussianSpinConfig n N → ℝ}
    {x : GaussianSpinConfig n N} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gaussianSiteGrad n N i (f + g) x = gaussianSiteGrad n N i f x + gaussianSiteGrad n N i g x := by
  ext a
  simp [gaussianSiteGrad_apply, fderiv_add hf hg]

private lemma gaussianSiteGrad_smul (n N : ℕ) (i : Fin N) (c : ℝ)
    {f : GaussianSpinConfig n N → ℝ} {x : GaussianSpinConfig n N} (hf : DifferentiableAt ℝ f x) :
    gaussianSiteGrad n N i (c • f) x = c • gaussianSiteGrad n N i f x := by
  ext a
  simp [gaussianSiteGrad_apply, fderiv_const_smul hf]

private lemma gaussianSiteGrad_mul (n N : ℕ) (i : Fin N) {f g : GaussianSpinConfig n N → ℝ}
    {x : GaussianSpinConfig n N} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gaussianSiteGrad n N i (f * g) x =
      f x • gaussianSiteGrad n N i g x + g x • gaussianSiteGrad n N i f x := by
  ext a
  simp [gaussianSiteGrad_apply, fderiv_mul hf hg]

private lemma gaussianSiteGrad_inner_spinAt (n N : ℕ) (i r s : Fin N)
    (x : GaussianSpinConfig n N) :
    gaussianSiteGrad n N i (fun y ↦ ⟪spinAt r y, spinAt s y⟫) x =
      (if i = r then spinAt s x else 0) + (if i = s then spinAt r x else 0) := by
  have heq : (fun y : GaussianSpinConfig n N ↦ ⟪spinAt r y, spinAt s y⟫) =
      fun y ↦ ∑ b : Fin n, coordCLM (r, b) y * coordCLM (s, b) y := by
    ext y; exact inner_spinAt_eq_sum r s y
  have hd : HasFDerivAt (fun y : GaussianSpinConfig n N ↦ ⟪spinAt r y, spinAt s y⟫)
      (∑ b : Fin n,
        (x.ofLp (s, b) • coordCLM (r, b) + x.ofLp (r, b) • coordCLM (s, b))) x := by
    rw [heq]
    refine HasFDerivAt.fun_sum fun b _ ↦ ?_
    have h1 := (coordCLM (n := n) (N := N) (r, b)).hasFDerivAt (x := x)
    have h2 := (coordCLM (n := n) (N := N) (s, b)).hasFDerivAt (x := x)
    convert h1.fun_mul h2 using 1
    exact add_comm _ _
  ext a
  rw [gaussianSiteGrad_apply, hd.fderiv]
  simp only [sum_apply, add_apply, smul_apply, coordCLM_single, smul_eq_mul,
    WithLp.ofLp_add, Pi.add_apply]
  rw [Finset.sum_add_distrib]
  have hs1 : (∑ b : Fin n, x.ofLp (s, b) * (if (r, b) = (i, a) then (1 : ℝ) else 0)) =
      (if i = r then spinAt s x else 0).ofLp a := by
    rw [Finset.sum_eq_single a]
    · by_cases hir : i = r <;> simp [hir, eq_comm]
    · intro b _ hba
      have hne : ¬((r, b) = (i, a)) := fun h ↦ hba (Prod.mk.inj h).2
      simp [hne]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  have hs2 : (∑ b : Fin n, x.ofLp (r, b) * (if (s, b) = (i, a) then (1 : ℝ) else 0)) =
      (if i = s then spinAt r x else 0).ofLp a := by
    rw [Finset.sum_eq_single a]
    · by_cases his : i = s <;> simp [his, eq_comm]
    · intro b _ hba
      have hne : ¬((s, b) = (i, a)) := fun h ↦ hba (Prod.mk.inj h).2
      simp [hne]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  rw [hs1, hs2]

private lemma differentiable_finset_prod {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, Differentiable ℝ (f i)) :
    Differentiable ℝ (fun x : E ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have heq : (fun x : E ↦ ∏ i ∈ insert a t, f i x) =
        fun x ↦ f a x * ∏ i ∈ t, f i x := by
      ext x; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma differentiable_gaussianMonomial (n N : ℕ) (m : Fin N → Fin N → ℕ) :
    Differentiable ℝ (gaussianMonomial (n := n) m) := by
  have heq : gaussianMonomial (n := n) m =
      fun x : GaussianSpinConfig n N ↦
        ∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≤ p.2),
          ⟪spinAt p.1 x, spinAt p.2 x⟫ ^ m p.1 p.2 := by
    ext x; simp [gaussianMonomial_def]
  rw [heq]
  exact differentiable_finset_prod _ fun p _ ↦ (differentiable_inner_spinAt n N p.1 p.2).pow _

private lemma differentiable_of_mem_gaussianCone {n N : ℕ} {f : GaussianSpinConfig n N → ℝ}
    (hf : f ∈ GaussianCone n N) : Differentiable ℝ f := by
  obtain ⟨ι, _, c, m, _, hfeq⟩ := hf
  rw [funext hfeq]
  exact Differentiable.fun_sum fun k _ ↦
    (differentiable_gaussianMonomial n N (m k)).const_smul (c k)

private lemma exists_cone_grad_gaussianMonomial (n N : ℕ) (i : Fin N) (m : Fin N → Fin N → ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℝ) (r : ι → Fin N) (P : ι → GaussianSpinConfig n N → ℝ),
      (∀ k, 0 ≤ c k) ∧ (∀ k, P k ∈ GaussianCone n N) ∧
      ∀ x, gaussianSiteGrad n N i (gaussianMonomial m) x =
        ∑ k : ι, (c k * P k x) • spinAt (r k) x := by
  have hS : ∀ (S : Finset (Fin N × Fin N)),
      ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℝ) (r : ι → Fin N)
        (P : ι → GaussianSpinConfig n N → ℝ),
        (∀ k, 0 ≤ c k) ∧ (∀ k, P k ∈ GaussianCone n N) ∧
        ∀ x, gaussianSiteGrad n N i
          (fun y ↦ ∏ p ∈ S, if p.1 ≤ p.2 then ⟪spinAt p.1 y, spinAt p.2 y⟫ ^ m p.1 p.2 else 1) x =
          ∑ k : ι, (c k * P k x) • spinAt (r k) x := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨Empty, inferInstance, Empty.elim, Empty.elim, Empty.elim,
        fun k ↦ k.elim, fun k ↦ k.elim, fun x ↦ ?_⟩
      simp [gaussianSiteGrad_const]
    | insert a S ha ih =>
      obtain ⟨ι₀, _, c₀, r₀, P₀, hc₀, hP₀, hgrad₀⟩ := ih
      have hprod_eq : (fun y : GaussianSpinConfig n N ↦
          ∏ p ∈ insert a S, if p.1 ≤ p.2 then ⟪spinAt p.1 y, spinAt p.2 y⟫ ^ m p.1 p.2 else 1) =
          (fun y ↦ if a.1 ≤ a.2 then ⟪spinAt a.1 y, spinAt a.2 y⟫ ^ m a.1 a.2 else 1) *
          (fun y ↦ ∏ p ∈ S, if p.1 ≤ p.2 then ⟪spinAt p.1 y, spinAt p.2 y⟫ ^ m p.1 p.2 else 1) := by
        ext y; simp [Finset.prod_insert ha]
      have hdiff_tail : Differentiable ℝ (fun y : GaussianSpinConfig n N ↦
          ∏ p ∈ S, if p.1 ≤ p.2 then ⟪spinAt p.1 y, spinAt p.2 y⟫ ^ m p.1 p.2 else 1) := by
        refine differentiable_finset_prod S fun p _ ↦ ?_
        by_cases hp : p.1 ≤ p.2
        · simp only [hp, ↓reduceIte]
          exact (differentiable_inner_spinAt n N p.1 p.2).pow _
        · simp [hp]
      by_cases ha_le : a.1 ≤ a.2
      · have hdiff_head : Differentiable ℝ (fun y : GaussianSpinConfig n N ↦
            if a.1 ≤ a.2 then ⟪spinAt a.1 y, spinAt a.2 y⟫ ^ m a.1 a.2 else 1) := by
          simp only [ha_le, ↓reduceIte]
          exact (differentiable_inner_spinAt n N a.1 a.2).pow _
        have hhead_grad : ∀ d : ℕ, ∀ x : GaussianSpinConfig n N,
            gaussianSiteGrad n N i (fun y ↦ ⟪spinAt a.1 y, spinAt a.2 y⟫ ^ d) x =
              ((d : ℝ) * ⟪spinAt a.1 x, spinAt a.2 x⟫ ^ (d - 1)) •
                ((if i = a.1 then spinAt a.2 x else 0) +
                  (if i = a.2 then spinAt a.1 x else 0)) := by
          intro d
          induction d with
          | zero => intro x; simp [gaussianSiteGrad_const]
          | succ d ihd =>
            intro x
            have hpow : (fun y : GaussianSpinConfig n N ↦ ⟪spinAt a.1 y, spinAt a.2 y⟫ ^ (d + 1)) =
                (fun y ↦ ⟪spinAt a.1 y, spinAt a.2 y⟫) *
                (fun y ↦ ⟪spinAt a.1 y, spinAt a.2 y⟫ ^ d) := by
              ext y; rw [Pi.mul_apply, pow_succ']
            have hinner_diff := differentiable_inner_spinAt n N a.1 a.2
            have hd_diff : Differentiable ℝ (fun y : GaussianSpinConfig n N ↦
                ⟪spinAt a.1 y, spinAt a.2 y⟫ ^ d) := hinner_diff.pow d
            rw [hpow, gaussianSiteGrad_mul n N i (hinner_diff x) (hd_diff x),
              ihd x, gaussianSiteGrad_inner_spinAt]
            rcases d with _ | d'
            · simp
            · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
              rw [smul_smul, ← add_smul]
              congr 1
              rw [pow_succ']
              ring
        let tailFn : GaussianSpinConfig n N → ℝ :=
          fun y ↦ ∏ p ∈ S, if p.1 ≤ p.2 then ⟪spinAt p.1 y, spinAt p.2 y⟫ ^ m p.1 p.2 else 1
        have htail_mem : tailFn ∈ GaussianCone n N := by
          let mS : Fin N → Fin N → ℕ := fun u v ↦ if (u, v) ∈ S then m u v else 0
          have heqS : tailFn = gaussianMonomial mS := by
            ext y
            dsimp only [tailFn]
            rw [gaussianMonomial_def, Finset.prod_filter,
              ← Finset.prod_subset (Finset.subset_univ S)]
            · refine Finset.prod_congr rfl fun p hp ↦ ?_
              simp [mS, hp]
            · intro p _ hpS
              simp [mS, hpS]
          rw [heqS]
          exact gaussianMonomial_mem_gaussianCone mS
        have hpow_mem : ∀ d : ℕ,
            (fun y : GaussianSpinConfig n N ↦ ⟪spinAt a.1 y, spinAt a.2 y⟫ ^ d) ∈
              GaussianCone n N := by
          intro d
          have hp := inner_spinAt_mem_gaussianCone n N a.1 a.2
          induction d with
          | zero => exact one_mem_gaussianCone n N
          | succ k ihk =>
            have heq : (fun y : GaussianSpinConfig n N ↦ ⟪spinAt a.1 y, spinAt a.2 y⟫ ^ (k + 1)) =
                (fun y ↦ ⟪spinAt a.1 y, spinAt a.2 y⟫ ^ k) *
                (fun y ↦ ⟪spinAt a.1 y, spinAt a.2 y⟫) := by ext y; rw [Pi.mul_apply, pow_succ]
            rw [heq]; exact mul_mem_gaussianCone ihk hp
        let headFn : GaussianSpinConfig n N → ℝ :=
          fun y ↦ ⟪spinAt a.1 y, spinAt a.2 y⟫ ^ m a.1 a.2
        have hhead_mem : headFn ∈ GaussianCone n N := hpow_mem (m a.1 a.2)
        let headDerivPow : GaussianSpinConfig n N → ℝ :=
          fun y ↦ ⟪spinAt a.1 y, spinAt a.2 y⟫ ^ (m a.1 a.2 - 1)
        have hheadDerivPow_mem : headDerivPow ∈ GaussianCone n N := hpow_mem (m a.1 a.2 - 1)
        refine ⟨(Unit ⊕ Unit) ⊕ ι₀, inferInstance,
          fun k ↦ match k with
            | Sum.inl (Sum.inl ()) => if i = a.1 then (m a.1 a.2 : ℝ) else 0
            | Sum.inl (Sum.inr ()) => if i = a.2 then (m a.1 a.2 : ℝ) else 0
            | Sum.inr j => c₀ j,
          fun k ↦ match k with
            | Sum.inl (Sum.inl ()) => a.2
            | Sum.inl (Sum.inr ()) => a.1
            | Sum.inr j => r₀ j,
          fun k ↦ match k with
            | Sum.inl _ => headDerivPow * tailFn
            | Sum.inr j => headFn * P₀ j,
          ?_, ?_, ?_⟩
        · intro k
          rcases k with (⟨⟩ | ⟨⟩) | j
          · split_ifs <;> positivity
          · split_ifs <;> positivity
          · exact hc₀ j
        · intro k
          rcases k with (⟨⟩ | ⟨⟩) | j
          · exact mul_mem_gaussianCone hheadDerivPow_mem htail_mem
          · exact mul_mem_gaussianCone hheadDerivPow_mem htail_mem
          · exact mul_mem_gaussianCone hhead_mem (hP₀ j)
        · intro x
          rw [hprod_eq, gaussianSiteGrad_mul n N i (hdiff_head x) (hdiff_tail x)]
          have hh_eq : (fun y : GaussianSpinConfig n N ↦
              if a.1 ≤ a.2 then ⟪spinAt a.1 y, spinAt a.2 y⟫ ^ m a.1 a.2 else 1) = headFn := by
            ext y; simp [ha_le, headFn]
          rw [hh_eq, hhead_grad (m a.1 a.2) x, hgrad₀ x]
          simp only [ha_le, ↓reduceIte, Fintype.sum_sum_type, Finset.univ_unique,
            PUnit.default_eq_unit, Finset.sum_singleton, Pi.mul_apply]
          change headFn x • ∑ j : ι₀, (c₀ j * P₀ j x) • spinAt (r₀ j) x +
              tailFn x • (((m a.1 a.2 : ℝ) * headDerivPow x) •
                ((if i = a.1 then spinAt a.2 x else 0) +
                  (if i = a.2 then spinAt a.1 x else 0))) =
            ((if i = a.1 then (m a.1 a.2 : ℝ) else 0) * (headDerivPow x * tailFn x)) •
              spinAt a.2 x +
            ((if i = a.2 then (m a.1 a.2 : ℝ) else 0) * (headDerivPow x * tailFn x)) •
              spinAt a.1 x +
            ∑ j : ι₀, (c₀ j * (headFn x * P₀ j x)) • spinAt (r₀ j) x
          have hterm1 : headFn x • ∑ j : ι₀, (c₀ j * P₀ j x) • spinAt (r₀ j) x =
              ∑ j : ι₀, (c₀ j * (headFn x * P₀ j x)) • spinAt (r₀ j) x := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [smul_smul]; congr 1; ring
          have hterm2 : tailFn x • (((m a.1 a.2 : ℝ) * headDerivPow x) •
              ((if i = a.1 then spinAt a.2 x else 0) + (if i = a.2 then spinAt a.1 x else 0))) =
              ((if i = a.1 then (m a.1 a.2 : ℝ) else 0) * (headDerivPow x * tailFn x)) •
                spinAt a.2 x +
              ((if i = a.2 then (m a.1 a.2 : ℝ) else 0) * (headDerivPow x * tailFn x)) •
                spinAt a.1 x := by
            simp only [smul_add, smul_smul]
            congr 1
            · by_cases hi1 : i = a.1
              · simp only [hi1, ↓reduceIte]; congr 1; ring
              · simp [hi1]
            · by_cases hi2 : i = a.2
              · simp only [hi2, ↓reduceIte]; congr 1; ring
              · simp [hi2]
          rw [hterm1, hterm2]
          abel
      · refine ⟨ι₀, inferInstance, c₀, r₀, P₀, hc₀, hP₀, fun x ↦ ?_⟩
        have heq : (fun y : GaussianSpinConfig n N ↦
            ∏ p ∈ insert a S, if p.1 ≤ p.2 then ⟪spinAt p.1 y, spinAt p.2 y⟫ ^ m p.1 p.2 else 1) =
            fun y ↦ ∏ p ∈ S, if p.1 ≤ p.2 then ⟪spinAt p.1 y, spinAt p.2 y⟫ ^ m p.1 p.2 else 1 := by
          ext y; simp [Finset.prod_insert ha, ha_le]
        rw [heq, hgrad₀ x]
  obtain ⟨ι, _, c, r, P, hc, hP, hgrad⟩ := hS Finset.univ
  refine ⟨ι, inferInstance, c, r, P, hc, hP, fun x ↦ ?_⟩
  have heq : gaussianMonomial (n := n) m =
      fun y ↦ ∏ p : Fin N × Fin N,
        if p.1 ≤ p.2 then ⟪spinAt p.1 y, spinAt p.2 y⟫ ^ m p.1 p.2 else 1 := by
    ext y; rw [gaussianMonomial_def, Finset.prod_filter]
  rw [heq, hgrad x]

private lemma exists_cone_grad_of_mem_gaussianCone {n N : ℕ} (i : Fin N)
    {f : GaussianSpinConfig n N → ℝ} (hf : f ∈ GaussianCone n N) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℝ) (r : ι → Fin N) (P : ι → GaussianSpinConfig n N → ℝ),
      (∀ k, 0 ≤ c k) ∧ (∀ k, P k ∈ GaussianCone n N) ∧
      ∀ x, gaussianSiteGrad n N i f x = ∑ k : ι, (c k * P k x) • spinAt (r k) x := by
  obtain ⟨κ, _, w, m, hw, hfeq⟩ := hf
  have hterm : ∀ j : κ,
      ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℝ) (r : ι → Fin N) (P : ι → GaussianSpinConfig n N → ℝ),
        (∀ k, 0 ≤ c k) ∧ (∀ k, P k ∈ GaussianCone n N) ∧
        ∀ x, gaussianSiteGrad n N i (gaussianMonomial (m j)) x =
          ∑ k : ι, (c k * P k x) • spinAt (r k) x :=
    fun j ↦ exists_cone_grad_gaussianMonomial n N i (m j)
  choose ι instF c r P hc hP hgrad using hterm
  refine ⟨Σ j : κ, ι j, inferInstance, fun p ↦ w p.1 * c p.1 p.2, fun p ↦ r p.1 p.2,
    fun p ↦ P p.1 p.2, fun p ↦ mul_nonneg (hw p.1) (hc p.1 p.2), fun p ↦ hP p.1 p.2, fun x ↦ ?_⟩
  rw [funext hfeq]
  have hsum_grad : ∀ (s : Finset κ),
      gaussianSiteGrad n N i (fun y ↦ ∑ j ∈ s, w j * gaussianMonomial (m j) y) x =
        ∑ j ∈ s, w j • gaussianSiteGrad n N i (gaussianMonomial (m j)) x := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [gaussianSiteGrad_const]
    | insert a s ha ih =>
      have heq :
          (fun y : GaussianSpinConfig n N ↦ ∑ j ∈ insert a s, w j * gaussianMonomial (m j) y) =
          (w a • gaussianMonomial (m a)) +
          (fun y ↦ ∑ j ∈ s, w j * gaussianMonomial (m j) y) := by
        ext y; simp [Finset.sum_insert ha, smul_eq_mul]
      have hd1 : DifferentiableAt ℝ (w a • gaussianMonomial (m a)) x :=
        ((differentiable_gaussianMonomial n N (m a)).const_smul (w a)) x
      have hd2 : DifferentiableAt ℝ (fun y : GaussianSpinConfig n N ↦
          ∑ j ∈ s, w j * gaussianMonomial (m j) y) x :=
        (Differentiable.fun_sum fun j _ ↦
          (differentiable_gaussianMonomial n N (m j)).const_smul (w j)) x
      rw [heq, gaussianSiteGrad_add n N i hd1 hd2, gaussianSiteGrad_smul n N i (w a)
        (differentiable_gaussianMonomial n N (m a) x), ih, Finset.sum_insert ha]
  rw [hsum_grad Finset.univ, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hgrad j x, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_smul]
  congr 1
  ring

/-- **Positivity of the Gaussian Dirichlet form on $\mathcal{E}_{\mathrm{Gauss}}$**
(Herbst, Section 3, lines 518–524): for $f, g \in \mathcal{E}_{\mathrm{Gauss}}$,
$\sum_{i=1}^N \langle \nabla_i f, \nabla_i g \rangle \in \mathcal{E}_{\mathrm{Gauss}}$, hence
$\int \sum_{i=1}^N \langle \nabla_i f, \nabla_i g \rangle\, d\mu \ge 0$. -/
theorem gaussianDirichletForm_nonneg {n N : ℕ} {F : Matrix (Fin N) (Fin N) ℝ}
    (hF : IsFerromagneticCoupling F) {f g : GaussianSpinConfig n N → ℝ}
    (hf : f ∈ GaussianCone n N) (hg : g ∈ GaussianCone n N) :
    0 ≤ gaussianDirichletForm n N F f g := by
  rw [gaussianDirichletForm_def, ← gaussianSpinExpectation_def]
  refine griffiths_first_gaussian hF ?_
  have hsum_fn : (fun x : GaussianSpinConfig n N ↦
      ∑ i : Fin N, ⟪gaussianSiteGrad n N i f x, gaussianSiteGrad n N i g x⟫) =
      ∑ i : Fin N, fun x ↦ ⟪gaussianSiteGrad n N i f x, gaussianSiteGrad n N i g x⟫ := by
    ext x; simp [Finset.sum_apply]
  rw [hsum_fn]
  refine sum_mem_gaussianCone (Finset.univ : Finset (Fin N)) fun i _ ↦ ?_
  obtain ⟨ι₁, _, c₁, r₁, P₁, hc₁, hP₁, hgrad₁⟩ := exists_cone_grad_of_mem_gaussianCone i hf
  obtain ⟨ι₂, _, c₂, r₂, P₂, hc₂, hP₂, hgrad₂⟩ := exists_cone_grad_of_mem_gaussianCone i hg
  have heq : (fun x : GaussianSpinConfig n N ↦
      ⟪gaussianSiteGrad n N i f x, gaussianSiteGrad n N i g x⟫) =
      ∑ k : ι₁, ∑ l : ι₂, (c₁ k * c₂ l) •
        (P₁ k * P₂ l * fun x ↦ ⟪spinAt (r₁ k) x, spinAt (r₂ l) x⟫) := by
    ext x
    rw [hgrad₁ x, hgrad₂ x, sum_inner]
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    ring
  rw [heq]
  refine sum_mem_gaussianCone Finset.univ fun k _ ↦
    sum_mem_gaussianCone Finset.univ fun l _ ↦ ?_
  exact smul_mem_gaussianCone (mul_nonneg (hc₁ k) (hc₂ l))
    (mul_mem_gaussianCone (mul_mem_gaussianCone (hP₁ k) (hP₂ l))
      (inner_spinAt_mem_gaussianCone n N (r₁ k) (r₂ l)))

end GaussianDirichletForm

/-! ### 2. Ornstein–Uhlenbeck Generator $A = \Delta - \nabla Q \cdot \nabla$ and Gaussian IBP -/

section GeneratorAndIBP

open scoped Matrix.Norms.L2Operator

/-- Pointwise Ornstein–Uhlenbeck generator $(A u)(x) = \Delta u(x) - \langle \widetilde{F} x,
\nabla u(x) \rangle$ on `GaussianSpinConfig n N` (Herbst, Section 3, line 520). -/
def ouGeneratorApply (n N : ℕ) (F : Matrix (Fin N) (Fin N) ℝ)
    (u : GaussianSpinConfig n N → ℝ) (x : GaussianSpinConfig n N) : ℝ :=
  (∑ p : Fin N × Fin n,
      fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single p 1)) x (EuclideanSpace.single p 1)) -
    fderiv ℝ u x (Matrix.toEuclideanCLM (𝕜 := ℝ) (gaussianCouplingKronecker n N F) x)

/-- Definitional unfolding of `ouGeneratorApply`. -/
theorem ouGeneratorApply_def (n N : ℕ) (F : Matrix (Fin N) (Fin N) ℝ)
    (u : GaussianSpinConfig n N → ℝ) (x : GaussianSpinConfig n N) :
    ouGeneratorApply n N F u x =
      (∑ p : Fin N × Fin n,
          fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single p 1)) x
            (EuclideanSpace.single p 1)) -
        fderiv ℝ u x (Matrix.toEuclideanCLM (𝕜 := ℝ) (gaussianCouplingKronecker n N F) x) := rfl

/-- Smoothness ($C^\infty$) together with polynomial growth bounds on `u` and its Fréchet
derivatives up to order 3 on `GaussianSpinConfig n N`. -/
def HasPolyGrowthDeriv3 {n N : ℕ} (u : GaussianSpinConfig n N → ℝ) : Prop :=
  ContDiff ℝ ⊤ u ∧
  (∃ (C₀ : ℝ) (d₀ : ℕ), 0 ≤ C₀ ∧ ∀ x, |u x| ≤ C₀ * (1 + ‖x‖) ^ d₀) ∧
  (∃ (C₁ : ℝ) (d₁ : ℕ), 0 ≤ C₁ ∧ ∀ x, ‖fderiv ℝ u x‖ ≤ C₁ * (1 + ‖x‖) ^ d₁) ∧
  (∃ (C₂ : ℝ) (d₂ : ℕ), 0 ≤ C₂ ∧ ∀ x, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ C₂ * (1 + ‖x‖) ^ d₂) ∧
  (∃ (C₃ : ℝ) (d₃ : ℕ), 0 ≤ C₃ ∧
    ∀ x, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x‖ ≤ C₃ * (1 + ‖x‖) ^ d₃)

private lemma contDiff_top_differentiable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} (hg : ContDiff ℝ ⊤ g) :
    Differentiable ℝ g :=
  hg.differentiable (by simp)

private lemma contDiff_top_fderiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} (hg : ContDiff ℝ ⊤ g) :
    ContDiff ℝ ⊤ (fderiv ℝ g) :=
  hg.fderiv_right le_top

private lemma poly_bound_monotone {E : Type*} [SeminormedAddCommGroup E] (x : E) {d₁ d₂ : ℕ}
    (hd : d₁ ≤ d₂) : (1 + ‖x‖) ^ d₁ ≤ (1 + ‖x‖) ^ d₂ :=
  pow_le_pow_right₀ (by linarith [norm_nonneg x]) hd

private lemma hasPolyGrowthDeriv3_const {n N : ℕ} (c : ℝ) :
    HasPolyGrowthDeriv3 (fun _ : GaussianSpinConfig n N ↦ c) := by
  refine ⟨contDiff_const, ⟨|c|, 0, abs_nonneg _, fun _ ↦ by simp⟩,
    ⟨0, 0, le_rfl, fun _ ↦ by simp⟩, ⟨0, 0, le_rfl, fun _ ↦ by simp⟩,
    ⟨0, 0, le_rfl, fun _ ↦ by simp⟩⟩

private lemma hasFDerivAt_fun_smul_real {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {u : E → ℝ} {g : E → F} {x : E}
    (hu : DifferentiableAt ℝ u x) (hg : DifferentiableAt ℝ g x) :
    HasFDerivAt (fun y ↦ u y • g y)
      ((fderiv ℝ u x).smulRight (g x) + u x • fderiv ℝ g x) x := by
  rw [add_comm]
  exact hu.hasFDerivAt.fun_smul hg.hasFDerivAt

private lemma norm_smulRightL_le_one (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ‖ContinuousLinearMap.smulRightL ℝ E F‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L₁ ↦ ?_
  rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L₁) fun y ↦ ?_
  exact (ContinuousLinearMap.norm_smulRight_apply L₁ y).le

private lemma hasPolyGrowthDeriv3_smul {n N : ℕ} (c : ℝ) {u : GaussianSpinConfig n N → ℝ}
    (hu : HasPolyGrowthDeriv3 u) : HasPolyGrowthDeriv3 (c • u) := by
  obtain ⟨hcd, ⟨C₀, d₀, hC₀, hb₀⟩, ⟨C₁, d₁, hC₁, hb₁⟩, ⟨C₂, d₂, hC₂, hb₂⟩,
    ⟨C₃, d₃, hC₃, hb₃⟩⟩ := hu
  have hd1 : fderiv ℝ (c • u) = c • fderiv ℝ u :=
    funext fun x ↦ fderiv_const_smul (contDiff_top_differentiable hcd x) c
  have hd2 : fderiv ℝ (fderiv ℝ (c • u)) = c • fderiv ℝ (fderiv ℝ u) := by
    rw [hd1]
    exact funext fun x ↦
      fderiv_const_smul (contDiff_top_differentiable (contDiff_top_fderiv hcd) x) c
  have hd3 : fderiv ℝ (fderiv ℝ (fderiv ℝ (c • u))) = c • fderiv ℝ (fderiv ℝ (fderiv ℝ u)) := by
    rw [hd2]
    exact funext fun x ↦ fderiv_const_smul
      (contDiff_top_differentiable (contDiff_top_fderiv (contDiff_top_fderiv hcd)) x) c
  refine ⟨hcd.const_smul c,
    ⟨|c| * C₀, d₀, mul_nonneg (abs_nonneg _) hC₀, fun x ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
      exact (mul_le_mul_of_nonneg_left (hb₀ x) (abs_nonneg _)).trans_eq (by ring)⟩,
    ⟨|c| * C₁, d₁, mul_nonneg (abs_nonneg _) hC₁, fun x ↦ by
      rw [hd1, Pi.smul_apply, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (hb₁ x) (abs_nonneg _)).trans_eq (by ring)⟩,
    ⟨|c| * C₂, d₂, mul_nonneg (abs_nonneg _) hC₂, fun x ↦ by
      rw [hd2, Pi.smul_apply, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (hb₂ x) (abs_nonneg _)).trans_eq (by ring)⟩,
    ⟨|c| * C₃, d₃, mul_nonneg (abs_nonneg _) hC₃, fun x ↦ by
      rw [hd3, Pi.smul_apply, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (hb₃ x) (abs_nonneg _)).trans_eq (by ring)⟩⟩

private lemma hasPolyGrowthDeriv3_add {n N : ℕ} {u v : GaussianSpinConfig n N → ℝ}
    (hu : HasPolyGrowthDeriv3 u) (hv : HasPolyGrowthDeriv3 v) :
    HasPolyGrowthDeriv3 (u + v) := by
  obtain ⟨hcdu, ⟨C₀u, d₀u, hC₀u, hb₀u⟩, ⟨C₁u, d₁u, hC₁u, hb₁u⟩, ⟨C₂u, d₂u, hC₂u, hb₂u⟩,
    ⟨C₃u, d₃u, hC₃u, hb₃u⟩⟩ := hu
  obtain ⟨hcdv, ⟨C₀v, d₀v, hC₀v, hb₀v⟩, ⟨C₁v, d₁v, hC₁v, hb₁v⟩, ⟨C₂v, d₂v, hC₂v, hb₂v⟩,
    ⟨C₃v, d₃v, hC₃v, hb₃v⟩⟩ := hv
  have hd1 : fderiv ℝ (u + v) = fderiv ℝ u + fderiv ℝ v :=
    funext fun x ↦
      fderiv_add (contDiff_top_differentiable hcdu x) (contDiff_top_differentiable hcdv x)
  have hd2 : fderiv ℝ (fderiv ℝ (u + v)) = fderiv ℝ (fderiv ℝ u) + fderiv ℝ (fderiv ℝ v) := by
    rw [hd1]
    exact funext fun x ↦ fderiv_add (contDiff_top_differentiable (contDiff_top_fderiv hcdu) x)
      (contDiff_top_differentiable (contDiff_top_fderiv hcdv) x)
  have hd3 : fderiv ℝ (fderiv ℝ (fderiv ℝ (u + v))) =
      fderiv ℝ (fderiv ℝ (fderiv ℝ u)) + fderiv ℝ (fderiv ℝ (fderiv ℝ v)) := by
    rw [hd2]
    exact funext fun x ↦ fderiv_add
      (contDiff_top_differentiable (contDiff_top_fderiv (contDiff_top_fderiv hcdu)) x)
      (contDiff_top_differentiable (contDiff_top_fderiv (contDiff_top_fderiv hcdv)) x)
  refine ⟨hcdu.add hcdv,
    ⟨C₀u + C₀v, max d₀u d₀v, add_nonneg hC₀u hC₀v, fun x ↦ by
      simp only [Pi.add_apply]
      calc |u x + v x| ≤ |u x| + |v x| := abs_add_le _ _
        _ ≤ C₀u * (1 + ‖x‖) ^ max d₀u d₀v + C₀v * (1 + ‖x‖) ^ max d₀u d₀v := add_le_add
            ((hb₀u x).trans
              (mul_le_mul_of_nonneg_left (poly_bound_monotone x (le_max_left _ _)) hC₀u))
            ((hb₀v x).trans
              (mul_le_mul_of_nonneg_left (poly_bound_monotone x (le_max_right _ _)) hC₀v))
        _ = (C₀u + C₀v) * (1 + ‖x‖) ^ max d₀u d₀v := by ring⟩,
    ⟨C₁u + C₁v, max d₁u d₁v, add_nonneg hC₁u hC₁v, fun x ↦ by
      rw [hd1, Pi.add_apply]
      calc ‖fderiv ℝ u x + fderiv ℝ v x‖ ≤ ‖fderiv ℝ u x‖ + ‖fderiv ℝ v x‖ := norm_add_le _ _
        _ ≤ C₁u * (1 + ‖x‖) ^ max d₁u d₁v + C₁v * (1 + ‖x‖) ^ max d₁u d₁v := add_le_add
            ((hb₁u x).trans
              (mul_le_mul_of_nonneg_left (poly_bound_monotone x (le_max_left _ _)) hC₁u))
            ((hb₁v x).trans
              (mul_le_mul_of_nonneg_left (poly_bound_monotone x (le_max_right _ _)) hC₁v))
        _ = (C₁u + C₁v) * (1 + ‖x‖) ^ max d₁u d₁v := by ring⟩,
    ⟨C₂u + C₂v, max d₂u d₂v, add_nonneg hC₂u hC₂v, fun x ↦ by
      rw [hd2, Pi.add_apply]
      calc ‖fderiv ℝ (fderiv ℝ u) x + fderiv ℝ (fderiv ℝ v) x‖
          ≤ ‖fderiv ℝ (fderiv ℝ u) x‖ + ‖fderiv ℝ (fderiv ℝ v) x‖ := norm_add_le _ _
        _ ≤ C₂u * (1 + ‖x‖) ^ max d₂u d₂v + C₂v * (1 + ‖x‖) ^ max d₂u d₂v := add_le_add
            ((hb₂u x).trans
              (mul_le_mul_of_nonneg_left (poly_bound_monotone x (le_max_left _ _)) hC₂u))
            ((hb₂v x).trans
              (mul_le_mul_of_nonneg_left (poly_bound_monotone x (le_max_right _ _)) hC₂v))
        _ = (C₂u + C₂v) * (1 + ‖x‖) ^ max d₂u d₂v := by ring⟩,
    ⟨C₃u + C₃v, max d₃u d₃v, add_nonneg hC₃u hC₃v, fun x ↦ by
      rw [hd3, Pi.add_apply]
      calc ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x + fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x‖
          ≤ ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x‖ +
              ‖fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x‖ := norm_add_le _ _
        _ ≤ C₃u * (1 + ‖x‖) ^ max d₃u d₃v + C₃v * (1 + ‖x‖) ^ max d₃u d₃v := add_le_add
            ((hb₃u x).trans
              (mul_le_mul_of_nonneg_left (poly_bound_monotone x (le_max_left _ _)) hC₃u))
            ((hb₃v x).trans
              (mul_le_mul_of_nonneg_left (poly_bound_monotone x (le_max_right _ _)) hC₃v))
        _ = (C₃u + C₃v) * (1 + ‖x‖) ^ max d₃u d₃v := by ring⟩⟩

private lemma norm_fderiv3_mul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E → ℝ} (hcdu : ContDiff ℝ ⊤ u) (hcdv : ContDiff ℝ ⊤ v) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (u * v))) x‖ ≤
      |u x| * ‖fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x‖ +
      3 * ‖fderiv ℝ u x‖ * ‖fderiv ℝ (fderiv ℝ v) x‖ +
      3 * ‖fderiv ℝ (fderiv ℝ u) x‖ * ‖fderiv ℝ v x‖ +
      |v x| * ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x‖ := by
  let B1 : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] (E →L[ℝ] ℝ)) :=
    ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ)
  have h1 : ∀ y : E, fderiv ℝ (u * v) y = u y • fderiv ℝ v y + v y • fderiv ℝ u y :=
    fun y ↦ fderiv_mul (contDiff_top_differentiable hcdu y) (contDiff_top_differentiable hcdv y)
  have hsmul1 : ∀ y : E, fderiv ℝ (fun z ↦ u z • fderiv ℝ v z) y =
      B1 (fderiv ℝ u y) (fderiv ℝ v y) + u y • fderiv ℝ (fderiv ℝ v) y := fun y ↦
    (hasFDerivAt_fun_smul_real (contDiff_top_differentiable hcdu y)
      (contDiff_top_differentiable (contDiff_top_fderiv hcdv) y)).fderiv
  have hsmul2 : ∀ y : E, fderiv ℝ (fun z ↦ v z • fderiv ℝ u z) y =
      B1 (fderiv ℝ v y) (fderiv ℝ u y) + v y • fderiv ℝ (fderiv ℝ u) y := fun y ↦
    (hasFDerivAt_fun_smul_real (contDiff_top_differentiable hcdv y)
      (contDiff_top_differentiable (contDiff_top_fderiv hcdu) y)).fderiv
  have heq2 : fderiv ℝ (fderiv ℝ (u * v)) =
      ((fun y ↦ B1 (fderiv ℝ u y) (fderiv ℝ v y)) +
       (fun y ↦ u y • fderiv ℝ (fderiv ℝ v) y)) +
      ((fun y ↦ B1 (fderiv ℝ v y) (fderiv ℝ u y)) +
       (fun y ↦ v y • fderiv ℝ (fderiv ℝ u) y)) := by
    refine funext fun y ↦ ?_
    have heq1 : fderiv ℝ (u * v) =
        (fun z ↦ u z • fderiv ℝ v z) + (fun z ↦ v z • fderiv ℝ u z) := funext h1
    have hd_uv1 : DifferentiableAt ℝ (fun z ↦ u z • fderiv ℝ v z) y :=
      (hasFDerivAt_fun_smul_real (contDiff_top_differentiable hcdu y)
        (contDiff_top_differentiable (contDiff_top_fderiv hcdv) y)).differentiableAt
    have hd_uv2 : DifferentiableAt ℝ (fun z ↦ v z • fderiv ℝ u z) y :=
      (hasFDerivAt_fun_smul_real (contDiff_top_differentiable hcdv y)
        (contDiff_top_differentiable (contDiff_top_fderiv hcdu) y)).differentiableAt
    rw [heq1, fderiv_add hd_uv1 hd_uv2, hsmul1 y, hsmul2 y]
    rfl
  have hdB1 := B1.hasFDerivAt_of_bilinear
    (contDiff_top_differentiable (contDiff_top_fderiv hcdu) x).hasFDerivAt
    (contDiff_top_differentiable (contDiff_top_fderiv hcdv) x).hasFDerivAt
  have hdB2 := B1.hasFDerivAt_of_bilinear
    (contDiff_top_differentiable (contDiff_top_fderiv hcdv) x).hasFDerivAt
    (contDiff_top_differentiable (contDiff_top_fderiv hcdu) x).hasFDerivAt
  have hdS1 := hasFDerivAt_fun_smul_real (contDiff_top_differentiable hcdu x)
    (contDiff_top_differentiable (contDiff_top_fderiv (contDiff_top_fderiv hcdv)) x)
  have hdS2 := hasFDerivAt_fun_smul_real (contDiff_top_differentiable hcdv x)
    (contDiff_top_differentiable (contDiff_top_fderiv (contDiff_top_fderiv hcdu)) x)
  have hpart1 : HasFDerivAt
      ((fun y ↦ B1 (fderiv ℝ u y) (fderiv ℝ v y)) +
       (fun y ↦ u y • fderiv ℝ (fderiv ℝ v) y))
      ((B1.precompR E (fderiv ℝ u x) (fderiv ℝ (fderiv ℝ v) x) +
        B1.precompL E (fderiv ℝ (fderiv ℝ u) x) (fderiv ℝ v x)) +
       ((fderiv ℝ u x).smulRight (fderiv ℝ (fderiv ℝ v) x) +
        u x • fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x)) x :=
    hdB1.add hdS1
  have hpart2 : HasFDerivAt
      ((fun y ↦ B1 (fderiv ℝ v y) (fderiv ℝ u y)) +
       (fun y ↦ v y • fderiv ℝ (fderiv ℝ u) y))
      ((B1.precompR E (fderiv ℝ v x) (fderiv ℝ (fderiv ℝ u) x) +
        B1.precompL E (fderiv ℝ (fderiv ℝ v) x) (fderiv ℝ u x)) +
       ((fderiv ℝ v x).smulRight (fderiv ℝ (fderiv ℝ u) x) +
        v x • fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x)) x :=
    hdB2.add hdS2
  have hd_sum : fderiv ℝ (fderiv ℝ (fderiv ℝ (u * v))) x =
      ((B1.precompR E (fderiv ℝ u x) (fderiv ℝ (fderiv ℝ v) x) +
        B1.precompL E (fderiv ℝ (fderiv ℝ u) x) (fderiv ℝ v x)) +
       ((fderiv ℝ u x).smulRight (fderiv ℝ (fderiv ℝ v) x) +
        u x • fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x)) +
      ((B1.precompR E (fderiv ℝ v x) (fderiv ℝ (fderiv ℝ u) x) +
        B1.precompL E (fderiv ℝ (fderiv ℝ v) x) (fderiv ℝ u x)) +
       ((fderiv ℝ v x).smulRight (fderiv ℝ (fderiv ℝ u) x) +
        v x • fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x)) := by
    rw [heq2, (hpart1.add hpart2).fderiv]
  rw [hd_sum]
  have hb1 : ‖B1.precompR E (fderiv ℝ u x) (fderiv ℝ (fderiv ℝ v) x)‖ ≤
      ‖fderiv ℝ u x‖ * ‖fderiv ℝ (fderiv ℝ v) x‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
    change ‖B1 (fderiv ℝ u x) (fderiv ℝ (fderiv ℝ v) x y)‖ ≤ _
    calc ‖B1 (fderiv ℝ u x) (fderiv ℝ (fderiv ℝ v) x y)‖
        = ‖(fderiv ℝ u x).smulRight (fderiv ℝ (fderiv ℝ v) x y)‖ := rfl
      _ = ‖fderiv ℝ u x‖ * ‖fderiv ℝ (fderiv ℝ v) x y‖ :=
          ContinuousLinearMap.norm_smulRight_apply _ _
      _ ≤ ‖fderiv ℝ u x‖ * (‖fderiv ℝ (fderiv ℝ v) x‖ * ‖y‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖fderiv ℝ u x‖ * ‖fderiv ℝ (fderiv ℝ v) x‖ * ‖y‖ := by ring
  have hb2 : ‖B1.precompL E (fderiv ℝ (fderiv ℝ u) x) (fderiv ℝ v x)‖ ≤
      ‖fderiv ℝ (fderiv ℝ u) x‖ * ‖fderiv ℝ v x‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
    change ‖B1 (fderiv ℝ (fderiv ℝ u) x y) (fderiv ℝ v x)‖ ≤ _
    calc ‖B1 (fderiv ℝ (fderiv ℝ u) x y) (fderiv ℝ v x)‖
        = ‖(fderiv ℝ (fderiv ℝ u) x y).smulRight (fderiv ℝ v x)‖ := rfl
      _ = ‖fderiv ℝ (fderiv ℝ u) x y‖ * ‖fderiv ℝ v x‖ :=
          ContinuousLinearMap.norm_smulRight_apply _ _
      _ ≤ (‖fderiv ℝ (fderiv ℝ u) x‖ * ‖y‖) * ‖fderiv ℝ v x‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖fderiv ℝ (fderiv ℝ u) x‖ * ‖fderiv ℝ v x‖ * ‖y‖ := by ring
  have hb3 : ‖B1.precompR E (fderiv ℝ v x) (fderiv ℝ (fderiv ℝ u) x)‖ ≤
      ‖fderiv ℝ v x‖ * ‖fderiv ℝ (fderiv ℝ u) x‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
    change ‖B1 (fderiv ℝ v x) (fderiv ℝ (fderiv ℝ u) x y)‖ ≤ _
    calc ‖B1 (fderiv ℝ v x) (fderiv ℝ (fderiv ℝ u) x y)‖
        = ‖(fderiv ℝ v x).smulRight (fderiv ℝ (fderiv ℝ u) x y)‖ := rfl
      _ = ‖fderiv ℝ v x‖ * ‖fderiv ℝ (fderiv ℝ u) x y‖ :=
          ContinuousLinearMap.norm_smulRight_apply _ _
      _ ≤ ‖fderiv ℝ v x‖ * (‖fderiv ℝ (fderiv ℝ u) x‖ * ‖y‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖fderiv ℝ v x‖ * ‖fderiv ℝ (fderiv ℝ u) x‖ * ‖y‖ := by ring
  have hb4 : ‖B1.precompL E (fderiv ℝ (fderiv ℝ v) x) (fderiv ℝ u x)‖ ≤
      ‖fderiv ℝ (fderiv ℝ v) x‖ * ‖fderiv ℝ u x‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
    change ‖B1 (fderiv ℝ (fderiv ℝ v) x y) (fderiv ℝ u x)‖ ≤ _
    calc ‖B1 (fderiv ℝ (fderiv ℝ v) x y) (fderiv ℝ u x)‖
        = ‖(fderiv ℝ (fderiv ℝ v) x y).smulRight (fderiv ℝ u x)‖ := rfl
      _ = ‖fderiv ℝ (fderiv ℝ v) x y‖ * ‖fderiv ℝ u x‖ :=
          ContinuousLinearMap.norm_smulRight_apply _ _
      _ ≤ (‖fderiv ℝ (fderiv ℝ v) x‖ * ‖y‖) * ‖fderiv ℝ u x‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖fderiv ℝ (fderiv ℝ v) x‖ * ‖fderiv ℝ u x‖ * ‖y‖ := by ring
  have ht1 : ‖(B1.precompR E (fderiv ℝ u x) (fderiv ℝ (fderiv ℝ v) x) +
      B1.precompL E (fderiv ℝ (fderiv ℝ u) x) (fderiv ℝ v x)) +
      ((fderiv ℝ u x).smulRight (fderiv ℝ (fderiv ℝ v) x) +
      u x • fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x)‖ ≤
      2 * ‖fderiv ℝ u x‖ * ‖fderiv ℝ (fderiv ℝ v) x‖ +
      ‖fderiv ℝ (fderiv ℝ u) x‖ * ‖fderiv ℝ v x‖ +
      |u x| * ‖fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x‖ := by
    calc _ ≤ ‖B1.precompR E (fderiv ℝ u x) (fderiv ℝ (fderiv ℝ v) x) +
              B1.precompL E (fderiv ℝ (fderiv ℝ u) x) (fderiv ℝ v x)‖ +
            ‖(fderiv ℝ u x).smulRight (fderiv ℝ (fderiv ℝ v) x) +
              u x • fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x‖ := norm_add_le _ _
      _ ≤ (‖B1.precompR E (fderiv ℝ u x) (fderiv ℝ (fderiv ℝ v) x)‖ +
              ‖B1.precompL E (fderiv ℝ (fderiv ℝ u) x) (fderiv ℝ v x)‖) +
            (‖(fderiv ℝ u x).smulRight (fderiv ℝ (fderiv ℝ v) x)‖ +
              ‖u x • fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x‖) :=
          add_le_add (norm_add_le _ _) (norm_add_le _ _)
      _ ≤ (‖fderiv ℝ u x‖ * ‖fderiv ℝ (fderiv ℝ v) x‖ +
              ‖fderiv ℝ (fderiv ℝ u) x‖ * ‖fderiv ℝ v x‖) +
            (‖fderiv ℝ u x‖ * ‖fderiv ℝ (fderiv ℝ v) x‖ +
              |u x| * ‖fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x‖) := by
          gcongr
          · exact (ContinuousLinearMap.norm_smulRight_apply _ _).le
          · exact (norm_smul _ _).le
      _ = _ := by ring
  have ht2 : ‖(B1.precompR E (fderiv ℝ v x) (fderiv ℝ (fderiv ℝ u) x) +
      B1.precompL E (fderiv ℝ (fderiv ℝ v) x) (fderiv ℝ u x)) +
      ((fderiv ℝ v x).smulRight (fderiv ℝ (fderiv ℝ u) x) +
      v x • fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x)‖ ≤
      2 * ‖fderiv ℝ (fderiv ℝ u) x‖ * ‖fderiv ℝ v x‖ +
      ‖fderiv ℝ u x‖ * ‖fderiv ℝ (fderiv ℝ v) x‖ +
      |v x| * ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x‖ := by
    calc _ ≤ ‖B1.precompR E (fderiv ℝ v x) (fderiv ℝ (fderiv ℝ u) x) +
              B1.precompL E (fderiv ℝ (fderiv ℝ v) x) (fderiv ℝ u x)‖ +
            ‖(fderiv ℝ v x).smulRight (fderiv ℝ (fderiv ℝ u) x) +
              v x • fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x‖ := norm_add_le _ _
      _ ≤ (‖B1.precompR E (fderiv ℝ v x) (fderiv ℝ (fderiv ℝ u) x)‖ +
              ‖B1.precompL E (fderiv ℝ (fderiv ℝ v) x) (fderiv ℝ u x)‖) +
            (‖(fderiv ℝ v x).smulRight (fderiv ℝ (fderiv ℝ u) x)‖ +
              ‖v x • fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x‖) :=
          add_le_add (norm_add_le _ _) (norm_add_le _ _)
      _ ≤ (‖fderiv ℝ v x‖ * ‖fderiv ℝ (fderiv ℝ u) x‖ +
              ‖fderiv ℝ (fderiv ℝ v) x‖ * ‖fderiv ℝ u x‖) +
            (‖fderiv ℝ v x‖ * ‖fderiv ℝ (fderiv ℝ u) x‖ +
              |v x| * ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x‖) := by
          gcongr
          · exact (ContinuousLinearMap.norm_smulRight_apply _ _).le
          · exact (norm_smul _ _).le
      _ = _ := by ring
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ (2 * ‖fderiv ℝ u x‖ * ‖fderiv ℝ (fderiv ℝ v) x‖ +
          ‖fderiv ℝ (fderiv ℝ u) x‖ * ‖fderiv ℝ v x‖ +
          |u x| * ‖fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x‖) +
          (2 * ‖fderiv ℝ (fderiv ℝ u) x‖ * ‖fderiv ℝ v x‖ +
          ‖fderiv ℝ u x‖ * ‖fderiv ℝ (fderiv ℝ v) x‖ +
          |v x| * ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x‖) := add_le_add ht1 ht2
    _ = _ := by ring

private lemma hasPolyGrowthDeriv3_mul {n N : ℕ} {u v : GaussianSpinConfig n N → ℝ}
    (hu : HasPolyGrowthDeriv3 u) (hv : HasPolyGrowthDeriv3 v) :
    HasPolyGrowthDeriv3 (u * v) := by
  obtain ⟨hcdu, ⟨C₀u, d₀u, hC₀u, hb₀u⟩, ⟨C₁u, d₁u, hC₁u, hb₁u⟩, ⟨C₂u, d₂u, hC₂u, hb₂u⟩,
    ⟨C₃u, d₃u, hC₃u, hb₃u⟩⟩ := hu
  obtain ⟨hcdv, ⟨C₀v, d₀v, hC₀v, hb₀v⟩, ⟨C₁v, d₁v, hC₁v, hb₁v⟩, ⟨C₂v, d₂v, hC₂v, hb₂v⟩,
    ⟨C₃v, d₃v, hC₃v, hb₃v⟩⟩ := hv
  let E := GaussianSpinConfig n N
  have h1 : ∀ x : E, fderiv ℝ (u * v) x = u x • fderiv ℝ v x + v x • fderiv ℝ u x :=
    fun x ↦ fderiv_mul (contDiff_top_differentiable hcdu x) (contDiff_top_differentiable hcdv x)
  have h2_pt : ∀ x : E,
      ‖fderiv ℝ (fderiv ℝ (u * v)) x‖ ≤
        |u x| * ‖fderiv ℝ (fderiv ℝ v) x‖ + 2 * ‖fderiv ℝ u x‖ * ‖fderiv ℝ v x‖ +
          |v x| * ‖fderiv ℝ (fderiv ℝ u) x‖ := by
    intro x
    have hsmul1 := hasFDerivAt_fun_smul_real (contDiff_top_differentiable hcdu x)
      (contDiff_top_differentiable (contDiff_top_fderiv hcdv) x)
    have hsmul2 := hasFDerivAt_fun_smul_real (contDiff_top_differentiable hcdv x)
      (contDiff_top_differentiable (contDiff_top_fderiv hcdu) x)
    have heq : fderiv ℝ (u * v) = (fun y ↦ u y • fderiv ℝ v y) + (fun y ↦ v y • fderiv ℝ u y) :=
      funext h1
    rw [heq, (hsmul1.add hsmul2).fderiv]
    calc ‖((fderiv ℝ u x).smulRight (fderiv ℝ v x) + u x • fderiv ℝ (fderiv ℝ v) x) +
            ((fderiv ℝ v x).smulRight (fderiv ℝ u x) + v x • fderiv ℝ (fderiv ℝ u) x)‖
        ≤ (‖(fderiv ℝ u x).smulRight (fderiv ℝ v x)‖ + ‖u x • fderiv ℝ (fderiv ℝ v) x‖) +
            (‖(fderiv ℝ v x).smulRight (fderiv ℝ u x)‖ + ‖v x • fderiv ℝ (fderiv ℝ u) x‖) := by
          calc _ ≤ ‖(fderiv ℝ u x).smulRight (fderiv ℝ v x) + u x • fderiv ℝ (fderiv ℝ v) x‖ +
                    ‖(fderiv ℝ v x).smulRight (fderiv ℝ u x) +
                      v x • fderiv ℝ (fderiv ℝ u) x‖ := norm_add_le _ _
            _ ≤ _ := add_le_add (norm_add_le _ _) (norm_add_le _ _)
      _ ≤ (‖fderiv ℝ u x‖ * ‖fderiv ℝ v x‖ + |u x| * ‖fderiv ℝ (fderiv ℝ v) x‖) +
            (‖fderiv ℝ v x‖ * ‖fderiv ℝ u x‖ + |v x| * ‖fderiv ℝ (fderiv ℝ u) x‖) := by
          gcongr
          · exact (ContinuousLinearMap.norm_smulRight_apply _ _).le
          · exact (norm_smul _ _).le
          · exact (ContinuousLinearMap.norm_smulRight_apply _ _).le
          · exact (norm_smul _ _).le
      _ = _ := by ring
  let d1 : ℕ := max (d₀u + d₁v) (d₀v + d₁u)
  let d2 : ℕ := max (d₀u + d₂v) (max (d₁u + d₁v) (d₀v + d₂u))
  let d3 : ℕ := max (max (d₀u + d₃v) (d₁u + d₂v)) (max (d₂u + d₁v) (d₃u + d₀v))
  have h3_pt : ∀ x : E,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (u * v))) x‖ ≤
        |u x| * ‖fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x‖ +
        3 * ‖fderiv ℝ u x‖ * ‖fderiv ℝ (fderiv ℝ v) x‖ +
        3 * ‖fderiv ℝ (fderiv ℝ u) x‖ * ‖fderiv ℝ v x‖ +
        |v x| * ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x‖ :=
    fun x ↦ norm_fderiv3_mul_le hcdu hcdv x
  refine ⟨hcdu.mul hcdv,
    ⟨C₀u * C₀v, d₀u + d₀v, mul_nonneg hC₀u hC₀v, fun x ↦ by
      rw [Pi.mul_apply, abs_mul, pow_add]
      exact (mul_le_mul (hb₀u x) (hb₀v x) (abs_nonneg _) (by positivity)).trans_eq (by ring)⟩,
    ⟨C₀u * C₁v + C₀v * C₁u, d1, by positivity, fun x ↦ by
      rw [h1 x]
      calc ‖u x • fderiv ℝ v x + v x • fderiv ℝ u x‖
          ≤ ‖u x • fderiv ℝ v x‖ + ‖v x • fderiv ℝ u x‖ := norm_add_le _ _
        _ = |u x| * ‖fderiv ℝ v x‖ + |v x| * ‖fderiv ℝ u x‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ (C₀u * (1 + ‖x‖) ^ d₀u) * (C₁v * (1 + ‖x‖) ^ d₁v) +
              (C₀v * (1 + ‖x‖) ^ d₀v) * (C₁u * (1 + ‖x‖) ^ d₁u) :=
            add_le_add (mul_le_mul (hb₀u x) (hb₁v x) (norm_nonneg _) (by positivity))
              (mul_le_mul (hb₀v x) (hb₁u x) (norm_nonneg _) (by positivity))
        _ = C₀u * C₁v * (1 + ‖x‖) ^ (d₀u + d₁v) + C₀v * C₁u * (1 + ‖x‖) ^ (d₀v + d₁u) := by
            rw [pow_add, pow_add]; ring
        _ ≤ (C₀u * C₁v + C₀v * C₁u) * (1 + ‖x‖) ^ d1 := by
            have h1' := poly_bound_monotone x (le_max_left (d₀u + d₁v) (d₀v + d₁u))
            have h2' := poly_bound_monotone x (le_max_right (d₀u + d₁v) (d₀v + d₁u))
            nlinarith [mul_nonneg hC₀u hC₁v, mul_nonneg hC₀v hC₁u]⟩,
    ⟨C₀u * C₂v + 2 * C₁u * C₁v + C₀v * C₂u, d2, by positivity, fun x ↦ by
      have ha : |u x| * ‖fderiv ℝ (fderiv ℝ v) x‖ ≤ C₀u * C₂v * (1 + ‖x‖) ^ (d₀u + d₂v) := by
        rw [pow_add]
        nlinarith [hb₀u x, hb₂v x, abs_nonneg (u x), norm_nonneg (fderiv ℝ (fderiv ℝ v) x)]
      have hb : 2 * ‖fderiv ℝ u x‖ * ‖fderiv ℝ v x‖ ≤ 2 * C₁u * C₁v * (1 + ‖x‖) ^ (d₁u + d₁v) := by
        rw [pow_add]
        nlinarith [hb₁u x, hb₁v x, norm_nonneg (fderiv ℝ u x), norm_nonneg (fderiv ℝ v x)]
      have hc : |v x| * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ C₀v * C₂u * (1 + ‖x‖) ^ (d₀v + d₂u) := by
        rw [pow_add]
        nlinarith [hb₀v x, hb₂u x, abs_nonneg (v x), norm_nonneg (fderiv ℝ (fderiv ℝ u) x)]
      have hm1 := poly_bound_monotone x (le_max_left (d₀u + d₂v) (max (d₁u + d₁v) (d₀v + d₂u)))
      have hm2 := poly_bound_monotone x ((le_max_left (d₁u + d₁v) (d₀v + d₂u)).trans
        (le_max_right (d₀u + d₂v) _))
      have hm3 := poly_bound_monotone x ((le_max_right (d₁u + d₁v) (d₀v + d₂u)).trans
        (le_max_right (d₀u + d₂v) _))
      calc ‖fderiv ℝ (fderiv ℝ (u * v)) x‖
          ≤ |u x| * ‖fderiv ℝ (fderiv ℝ v) x‖ + 2 * ‖fderiv ℝ u x‖ * ‖fderiv ℝ v x‖ +
              |v x| * ‖fderiv ℝ (fderiv ℝ u) x‖ := h2_pt x
        _ ≤ _ := by
          nlinarith [mul_nonneg hC₀u hC₂v, mul_nonneg hC₁u hC₁v, mul_nonneg hC₀v hC₂u]⟩,
    ⟨C₀u * C₃v + 3 * C₁u * C₂v + 3 * C₂u * C₁v + C₀v * C₃u, d3, by positivity, fun x ↦ by
      have ha : |u x| * ‖fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x‖ ≤
          C₀u * C₃v * (1 + ‖x‖) ^ (d₀u + d₃v) := by
        rw [pow_add]; nlinarith [hb₀u x, hb₃v x, abs_nonneg (u x),
          norm_nonneg (fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x)]
      have hb : 3 * ‖fderiv ℝ u x‖ * ‖fderiv ℝ (fderiv ℝ v) x‖ ≤
          3 * C₁u * C₂v * (1 + ‖x‖) ^ (d₁u + d₂v) := by
        rw [pow_add]; nlinarith [hb₁u x, hb₂v x, norm_nonneg (fderiv ℝ u x),
          norm_nonneg (fderiv ℝ (fderiv ℝ v) x)]
      have hc : 3 * ‖fderiv ℝ (fderiv ℝ u) x‖ * ‖fderiv ℝ v x‖ ≤
          3 * C₂u * C₁v * (1 + ‖x‖) ^ (d₂u + d₁v) := by
        rw [pow_add]; nlinarith [hb₂u x, hb₁v x, norm_nonneg (fderiv ℝ (fderiv ℝ u) x),
          norm_nonneg (fderiv ℝ v x)]
      have hd : |v x| * ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x‖ ≤
          C₀v * C₃u * (1 + ‖x‖) ^ (d₃u + d₀v) := by
        rw [pow_add]; nlinarith [hb₀v x, hb₃u x, abs_nonneg (v x),
          norm_nonneg (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x)]
      have hm1 := poly_bound_monotone x ((le_max_left (d₀u + d₃v) (d₁u + d₂v)).trans
        (le_max_left _ (max (d₂u + d₁v) (d₃u + d₀v))))
      have hm2 := poly_bound_monotone x ((le_max_right (d₀u + d₃v) (d₁u + d₂v)).trans
        (le_max_left _ (max (d₂u + d₁v) (d₃u + d₀v))))
      have hm3 := poly_bound_monotone x ((le_max_left (d₂u + d₁v) (d₃u + d₀v)).trans
        (le_max_right (max (d₀u + d₃v) (d₁u + d₂v)) _))
      have hm4 := poly_bound_monotone x ((le_max_right (d₂u + d₁v) (d₃u + d₀v)).trans
        (le_max_right (max (d₀u + d₃v) (d₁u + d₂v)) _))
      calc ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (u * v))) x‖
          ≤ |u x| * ‖fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x‖ +
            3 * ‖fderiv ℝ u x‖ * ‖fderiv ℝ (fderiv ℝ v) x‖ +
            3 * ‖fderiv ℝ (fderiv ℝ u) x‖ * ‖fderiv ℝ v x‖ +
            |v x| * ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x‖ := h3_pt x
        _ ≤ _ := by
          nlinarith [mul_nonneg hC₀u hC₃v, mul_nonneg hC₁u hC₂v, mul_nonneg hC₂u hC₁v,
            mul_nonneg hC₀v hC₃u]⟩⟩

private lemma hasPolyGrowthDeriv3_inner_spinAt (n N : ℕ) (r s : Fin N) :
    HasPolyGrowthDeriv3 (fun x : GaussianSpinConfig n N ↦ ⟪spinAt r x, spinAt s x⟫) := by
  have heq : (fun x : GaussianSpinConfig n N ↦ ⟪spinAt r x, spinAt s x⟫) =
      ∑ a : Fin n,
        (fun x : GaussianSpinConfig n N ↦ x.ofLp (r, a)) *
        (fun x : GaussianSpinConfig n N ↦ x.ofLp (s, a)) := by
    ext x
    simp only [Finset.sum_apply, Pi.mul_apply]
    exact inner_spinAt_eq_sum r s x
  have hcoord : ∀ p : Fin N × Fin n,
      HasPolyGrowthDeriv3 (fun x : GaussianSpinConfig n N ↦ x.ofLp p) := fun p ↦ by
    let L : GaussianSpinConfig n N →L[ℝ] ℝ :=
      (PiLp.proj (2 : ℝ≥0∞) (fun _ : Fin N × Fin n ↦ ℝ) p).toContinuousLinearMap
    have hL : (fun x : GaussianSpinConfig n N ↦ x.ofLp p) = L := rfl
    have hd1 : fderiv ℝ L = fun _ ↦ L := funext fun _ ↦ L.hasFDerivAt.fderiv
    have hd2 : fderiv ℝ (fderiv ℝ L) = 0 := by rw [hd1]; ext _; simp
    have hd3 : fderiv ℝ (fderiv ℝ (fderiv ℝ L)) = 0 := by rw [hd2]; ext _; simp
    rw [hL]
    refine ⟨L.contDiff,
      ⟨‖L‖, 1, norm_nonneg _, fun x ↦ by
        rw [pow_one, ← Real.norm_eq_abs]
        exact (L.le_opNorm x).trans (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))⟩,
      ⟨‖L‖, 0, norm_nonneg _, fun x ↦ by rw [hd1, pow_zero, mul_one]⟩,
      ⟨0, 0, le_rfl, fun x ↦ by rw [hd2]; simp⟩,
      ⟨0, 0, le_rfl, fun x ↦ by rw [hd3]; simp⟩⟩
  rw [heq]
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact hasPolyGrowthDeriv3_const 0
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact hasPolyGrowthDeriv3_add (hasPolyGrowthDeriv3_mul (hcoord (r, a)) (hcoord (s, a))) ih

theorem hasPolyGrowthDeriv3_of_mem_gaussianCone {n N : ℕ}
    {f : GaussianSpinConfig n N → ℝ} (hf : f ∈ GaussianCone n N) :
    HasPolyGrowthDeriv3 f := by
  obtain ⟨ι, _, c, m, _, hfeq⟩ := hf
  rw [funext hfeq]
  have hmon : ∀ k : ι, HasPolyGrowthDeriv3 (gaussianMonomial (n := n) (m k)) := fun k ↦ by
    have hmeq : gaussianMonomial (n := n) (m k) =
        fun y ↦ ∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≤ p.2),
          ⟪spinAt p.1 y, spinAt p.2 y⟫ ^ m k p.1 p.2 :=
      funext (gaussianMonomial_def (m k))
    rw [hmeq]
    induction (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≤ p.2))
      using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact hasPolyGrowthDeriv3_const 1
    | insert a S ha ih =>
      have heq : (fun y : GaussianSpinConfig n N ↦
          ∏ p ∈ insert a S, ⟪spinAt p.1 y, spinAt p.2 y⟫ ^ m k p.1 p.2) =
          (fun y ↦ ⟪spinAt a.1 y, spinAt a.2 y⟫ ^ m k a.1 a.2) *
          (fun y ↦ ∏ p ∈ S, ⟪spinAt p.1 y, spinAt p.2 y⟫ ^ m k p.1 p.2) := by
        ext y; simp [Finset.prod_insert ha]
      rw [heq]
      refine hasPolyGrowthDeriv3_mul ?_ ih
      have hp := hasPolyGrowthDeriv3_inner_spinAt n N a.1 a.2
      clear *- hp
      induction (m k a.1 a.2) with
      | zero => simp only [pow_zero]; exact hasPolyGrowthDeriv3_const 1
      | succ d ihd =>
        have hpow : (fun y : GaussianSpinConfig n N ↦ ⟪spinAt a.1 y, spinAt a.2 y⟫ ^ (d + 1)) =
            (fun y ↦ ⟪spinAt a.1 y, spinAt a.2 y⟫ ^ d) *
            (fun y ↦ ⟪spinAt a.1 y, spinAt a.2 y⟫) := by ext y; rw [Pi.mul_apply, pow_succ]
        rw [hpow]; exact hasPolyGrowthDeriv3_mul ihd hp
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact hasPolyGrowthDeriv3_const 0
  | insert a S ha ih =>
    have heq : (fun y : GaussianSpinConfig n N ↦ ∑ k ∈ insert a S, c k * gaussianMonomial (m k) y) =
        (c a • gaussianMonomial (m a)) +
        (fun y ↦ ∑ k ∈ S, c k * gaussianMonomial (m k) y) := by
      ext y; simp [Finset.sum_insert ha, smul_eq_mul]
    rw [heq]
    exact hasPolyGrowthDeriv3_add (hasPolyGrowthDeriv3_smul (c a) (hmon a)) ih

private lemma integrable_sum_of_forall' {α κ : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset κ) {g : κ → α → ℝ} (hg : ∀ k ∈ s, Integrable (g k) μ) :
    Integrable (fun x ↦ ∑ k ∈ s, g k x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ k ∈ insert a s, g k x) = fun x ↦ g a x + ∑ k ∈ s, g k x := by
      ext x; rw [Finset.sum_insert ha]
    rw [hsum]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun k hk ↦ hg k (Finset.mem_insert_of_mem hk))

lemma integrable_poly_stdGaussian {n N : ℕ} (P : GaussianSpinConfig n N → ℝ)
    (hP_meas : Measurable P) {C : ℝ} {d : ℕ} (hP_bd : ∀ y, |P y| ≤ C * (1 + ‖y‖) ^ d) :
    Integrable P (stdGaussian (GaussianSpinConfig n N)) := by
  have hC : 0 ≤ C := by
    have h0 := hP_bd 0; simp only [norm_zero, add_zero, one_pow, mul_one] at h0
    exact (abs_nonneg _).trans h0
  have hcoord_pow : ∀ p : Fin N × Fin n,
      Integrable (fun y : GaussianSpinConfig n N ↦ (y.ofLp p) ^ (2 * d))
        (stdGaussian (GaussianSpinConfig n N)) := fun p ↦ by
    have hmeas : Measurable (WithLp.toLp 2 : (Fin N × Fin n → ℝ) → GaussianSpinConfig n N) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin N × Fin n ↦ ℝ)).measurable
    have hm_coord : Measurable (fun y : GaussianSpinConfig n N ↦ (y.ofLp p) ^ (2 * d)) := by
      fun_prop
    rw [stdGaussian_eq_map_pi,
      integrable_map_measure hm_coord.aestronglyMeasurable hmeas.aemeasurable]
    exact MeasureTheory.integrable_comp_eval (μ := fun _ : Fin N × Fin n ↦ gaussianReal 0 1)
      (TauCeti.integrable_pow_gaussianReal 0 1 (2 * d))
  have hsum_int : Integrable (fun y : GaussianSpinConfig n N ↦
      (1 : ℝ) + ∑ p : Fin N × Fin n, (y.ofLp p) ^ (2 * d))
      (stdGaussian (GaussianSpinConfig n N)) :=
    (integrable_const (1 : ℝ)).add
      (integrable_sum_of_forall' Finset.univ fun p _ ↦ hcoord_pow p)
  have hsum_pow : ∀ (S : Finset (Fin N × Fin n)) (f : Fin N × Fin n → ℝ),
      (∀ p, 0 ≤ f p) →
      (1 + ∑ p ∈ S, f p) ^ d ≤ 2 ^ (d * S.card) * (1 + ∑ p ∈ S, (f p) ^ d) := by
    intro S f hf
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
      have hA : 0 ≤ 1 + ∑ p ∈ S, f p := by
        have hS : 0 ≤ ∑ p ∈ S, f p := Finset.sum_nonneg fun p _ ↦ hf p
        linarith
      have hB : 0 ≤ f a := hf a
      have hab : (f a + (1 + ∑ p ∈ S, f p)) ^ d ≤
          2 ^ d * ((f a) ^ d + (1 + ∑ p ∈ S, f p) ^ d) := by
        rcases le_total (f a) (1 + ∑ p ∈ S, f p) with hle | hle
        · calc (f a + (1 + ∑ p ∈ S, f p)) ^ d
              ≤ (2 * (1 + ∑ p ∈ S, f p)) ^ d :=
                pow_le_pow_left₀ (by linarith) (by linarith) d
            _ = 2 ^ d * (1 + ∑ p ∈ S, f p) ^ d := mul_pow _ _ _
            _ ≤ 2 ^ d * ((f a) ^ d + (1 + ∑ p ∈ S, f p) ^ d) :=
                mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg hB d)) (by positivity)
        · calc (f a + (1 + ∑ p ∈ S, f p)) ^ d
              ≤ (2 * f a) ^ d := pow_le_pow_left₀ (by linarith) (by linarith) d
            _ = 2 ^ d * (f a) ^ d := mul_pow _ _ _
            _ ≤ 2 ^ d * ((f a) ^ d + (1 + ∑ p ∈ S, f p) ^ d) :=
                mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg hA d)) (by positivity)
      have h1pow : (1 : ℝ) ≤ 2 ^ (d * S.card) := one_le_pow₀ (by norm_num)
      have hsum_nn : 0 ≤ 1 + ∑ p ∈ S, (f p) ^ d := by
        have hS : 0 ≤ ∑ p ∈ S, (f p) ^ d := Finset.sum_nonneg fun p _ ↦ pow_nonneg (hf p) d
        linarith
      calc (1 + (f a + ∑ p ∈ S, f p)) ^ d
          = (f a + (1 + ∑ p ∈ S, f p)) ^ d := by ring_nf
        _ ≤ 2 ^ d * ((f a) ^ d + (1 + ∑ p ∈ S, f p) ^ d) := hab
        _ ≤ 2 ^ d * (2 ^ (d * S.card) * (f a) ^ d +
              2 ^ (d * S.card) * (1 + ∑ p ∈ S, (f p) ^ d)) := by
            gcongr
            exact le_mul_of_one_le_left (pow_nonneg hB d) h1pow
        _ = 2 ^ (d * (S.card + 1)) * (1 + (f a ^ d + ∑ p ∈ S, (f p) ^ d)) := by
            rw [Nat.mul_add, Nat.mul_one, pow_add]; ring
  let K : ℝ := C * 2 ^ d * 2 ^ (d * Fintype.card (Fin N × Fin n))
  refine (hsum_int.const_mul K).mono' hP_meas.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs]
  have hnorm1 : 1 + ‖y‖ ≤ 2 * (1 + ‖y‖ ^ 2) := by
    nlinarith [sq_nonneg (‖y‖ - 1), norm_nonneg y]
  have hnorm_sq : ‖y‖ ^ 2 = ∑ p : Fin N × Fin n, (y.ofLp p) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hsp := hsum_pow Finset.univ (fun p : Fin N × Fin n ↦ (y.ofLp p) ^ 2) (fun _ ↦ sq_nonneg _)
  simp only [Finset.card_univ] at hsp
  have hp2 : ∀ p : Fin N × Fin n, ((y.ofLp p) ^ 2) ^ d = (y.ofLp p) ^ (2 * d) := fun p ↦ by
    rw [← pow_mul]
  simp_rw [hp2] at hsp
  calc |P y| ≤ C * (1 + ‖y‖) ^ d := hP_bd y
    _ ≤ C * (2 * (1 + ‖y‖ ^ 2)) ^ d :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [norm_nonneg y]) hnorm1 d) hC
    _ = C * 2 ^ d * (1 + ∑ p : Fin N × Fin n, (y.ofLp p) ^ 2) ^ d := by
        rw [hnorm_sq, mul_pow]; ring
    _ ≤ C * 2 ^ d * (2 ^ (d * Fintype.card (Fin N × Fin n)) *
          (1 + ∑ p : Fin N × Fin n, (y.ofLp p) ^ (2 * d))) :=
        mul_le_mul_of_nonneg_left hsp (by positivity)
    _ = K * (1 + ∑ p : Fin N × Fin n, (y.ofLp p) ^ (2 * d)) := by dsimp only [K]; ring

private lemma map_stdGaussian_cfc_sqrt_gaussianSpinCov {n N : ℕ}
    {F : Matrix (Fin N) (Fin N) ℝ} (hF : IsFerromagneticCoupling F) :
    (stdGaussian (GaussianSpinConfig n N)).map
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (gaussianSpinCov n N F))) =
      gaussianSpinMeasure n N F := by
  let S := gaussianSpinCov n N F
  have hS : S.PosSemidef := (gaussianSpinCov_posDef hF).posSemidef
  let B := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  have hB_herm : (CFC.sqrt S).IsHermitian :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian
  have hB_sq : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self _ hS.nonneg
  apply Measure.ext_of_charFun
  ext ξ
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  have hsym : ∀ y : GaussianSpinConfig n N, ⟪B y, ξ⟫ = ⟪y, B ξ⟫ := fun y ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    have hT : Matrix.transpose (CFC.sqrt S) = CFC.sqrt S := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hB_herm.eq
    have hBy : ∀ p, (B y).ofLp p = ∑ q, CFC.sqrt S p q * y.ofLp q :=
      fun p ↦ by rw [Matrix.toEuclideanCLM_apply]; rfl
    have hBξ : ∀ p, (B ξ).ofLp p = ∑ q, CFC.sqrt S p q * ξ.ofLp q :=
      fun p ↦ by rw [Matrix.toEuclideanCLM_apply]; rfl
    simp_rw [hBy, hBξ, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    have hpq := congrFun (congrFun hT q) p
    dsimp only [Matrix.transpose_apply] at hpq
    rw [hpq]; ring
  have hsym_exp : ∀ y : GaussianSpinConfig n N,
      Complex.exp ((⟪B y, ξ⟫ : ℝ) * Complex.I) = Complex.exp ((⟪y, B ξ⟫ : ℝ) * Complex.I) :=
    fun y ↦ by rw [hsym y]
  change (∫ y : GaussianSpinConfig n N,
      Complex.exp ((⟪B y, ξ⟫ : ℝ) * Complex.I) ∂stdGaussian (GaussianSpinConfig n N)) = _
  simp_rw [hsym_exp]
  change charFun (stdGaussian (GaussianSpinConfig n N)) (B ξ) = _
  rw [charFun_stdGaussian, gaussianSpinMeasure_def, charFun_multivariateGaussian hS ξ]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul]
  congr 1
  have hnormR : ‖B ξ‖ ^ 2 = ξ.ofLp ⬝ᵥ Matrix.mulVec S ξ.ofLp := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsq : (∑ i : Fin N × Fin n, ‖(B ξ).ofLp i‖ ^ 2) =
        ∑ i : Fin N × Fin n, ((B ξ).ofLp i) ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
    rw [hsq]
    have hT : Matrix.transpose (CFC.sqrt S) = CFC.sqrt S := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hB_herm.eq
    have hB_ofLp : (B ξ).ofLp = Matrix.mulVec (CFC.sqrt S) ξ.ofLp := by
      rw [Matrix.toEuclideanCLM_apply]; rfl
    rw [hB_ofLp]
    conv_rhs => rw [← hB_sq, ← Matrix.mulVec_mulVec]
    simp only [dotProduct, Matrix.mulVec, sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    have hpq := congrFun (congrFun hT q) p
    dsimp only [Matrix.transpose_apply] at hpq
    rw [hpq]; refine Finset.sum_congr rfl fun r _ ↦ by ring
  have hnormC : (‖B ξ‖ : ℂ) ^ 2 = ((ξ.ofLp ⬝ᵥ Matrix.mulVec S ξ.ofLp : ℝ) : ℂ) := by
    exact_mod_cast hnormR
  rw [hnormC]; simp [mul_comm, div_eq_mul_inv]

theorem integral_coord_stdGaussian_eq_zero {n N : ℕ} (p : Fin N × Fin n) :
    ∫ y : GaussianSpinConfig n N, y.ofLp p ∂stdGaussian (GaussianSpinConfig n N) = 0 := by
  have hint1 : Integrable (fun y : GaussianSpinConfig n N ↦ y.ofLp p * (1 : ℝ))
      (stdGaussian (GaussianSpinConfig n N)) := by
    simpa using (integrable_poly_stdGaussian (fun y : GaussianSpinConfig n N ↦ y.ofLp p)
      (by change Measurable (coordCLM p); fun_prop) (C := 1) (d := 1) fun y ↦ by
        rw [pow_one, one_mul, ← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le _ _).trans (by linarith [norm_nonneg y]))
  have h := integral_coord_mul_eq_integral_fderiv_stdGaussian p (fun _ ↦ 1) contDiff_const hint1
    (by simp)
  simpa using h

theorem integral_coord_mul_coord_stdGaussian {n N : ℕ} (p q : Fin N × Fin n) :
    ∫ y : GaussianSpinConfig n N, y.ofLp p * y.ofLp q ∂stdGaussian (GaussianSpinConfig n N) =
      if q = p then 1 else 0 := by
  let L : GaussianSpinConfig n N →L[ℝ] ℝ := coordCLM q
  have hL : (fun y : GaussianSpinConfig n N ↦ y.ofLp q) = L := rfl
  have hint : Integrable (fun y : GaussianSpinConfig n N ↦ y.ofLp p * y.ofLp q)
      (stdGaussian (GaussianSpinConfig n N)) :=
    integrable_poly_stdGaussian _
      (by change Measurable fun y : GaussianSpinConfig n N ↦ coordCLM p y * L y; fun_prop)
      (C := 1) (d := 2) fun y ↦ by
      rw [one_mul, abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs, sq]
      exact mul_le_mul ((PiLp.norm_apply_le _ _).trans (by linarith [norm_nonneg y]))
        ((PiLp.norm_apply_le _ _).trans (by linarith [norm_nonneg y])) (norm_nonneg _)
        (by linarith [norm_nonneg y])
  have h := integral_coord_mul_eq_integral_fderiv_stdGaussian p (fun y ↦ y.ofLp q)
    L.contDiff hint (by simp [hL, L.hasFDerivAt.fderiv])
  rw [h]
  have hd : ∀ y : GaussianSpinConfig n N,
      fderiv ℝ (fun z : GaussianSpinConfig n N ↦ z.ofLp q) y (EuclideanSpace.single p 1) =
        if q = p then 1 else 0 := fun y ↦ by
    change fderiv ℝ L y (EuclideanSpace.single p 1) = _
    rw [L.hasFDerivAt.fderiv]
    change coordCLM q (EuclideanSpace.single p (1 : ℝ)) = _
    rw [coordCLM_single, eq_comm]
  simp_rw [hd, integral_const, probReal_univ, one_smul]

theorem integrable_poly_gaussianSpinMeasure {n N : ℕ} {F : Matrix (Fin N) (Fin N) ℝ}
    (hF : IsFerromagneticCoupling F) (g : GaussianSpinConfig n N → ℝ)
    (hg_meas : Measurable g) {C : ℝ} {d : ℕ} (hg_bd : ∀ x, |g x| ≤ C * (1 + ‖x‖) ^ d) :
    Integrable g (gaussianSpinMeasure n N F) := by
  let B0 := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (gaussianSpinCov n N F))
  rw [← map_stdGaussian_cfc_sqrt_gaussianSpinCov hF,
    integrable_map_measure hg_meas.aestronglyMeasurable (by fun_prop)]
  refine integrable_poly_stdGaussian (g ∘ B0) (hg_meas.comp (by fun_prop))
    (C := max C 0 * (‖B0‖ + 1) ^ d) (d := d) fun y ↦ ?_
  rw [Function.comp_apply]
  have hB : 1 + ‖B0 y‖ ≤ (‖B0‖ + 1) * (1 + ‖y‖) := by
    have hb := B0.le_opNorm y
    nlinarith [norm_nonneg B0, norm_nonneg y]
  calc |g (B0 y)| ≤ C * (1 + ‖B0 y‖) ^ d := hg_bd (B0 y)
    _ ≤ max C 0 * ((‖B0‖ + 1) * (1 + ‖y‖)) ^ d :=
        mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (by linarith [norm_nonneg (B0 y)]) hB d)
          (pow_nonneg (by linarith [norm_nonneg (B0 y)]) d) (le_max_right _ _)
    _ = max C 0 * (‖B0‖ + 1) ^ d * (1 + ‖y‖) ^ d := by rw [mul_pow]; ring

end GeneratorAndIBP

end Papers.arxiv_2209_11850
end
