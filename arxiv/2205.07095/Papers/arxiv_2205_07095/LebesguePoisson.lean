module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. L. Rebenko, "Virial Expansions for
   Correlation Functions in Canonical Ensemble", arXiv:2205.07095 (v1),
   https://arxiv.org/abs/2205.07095v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.PointProcess.EuclideanPointConfig
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Finite Configuration Spaces, Lebesgue–Poisson Calculus, and Ruelle Generating Functionals

Formalizes Section 2 ("On some mathematical concepts") of A. L. Rebenko, *Virial Expansions for
Correlation Functions in Canonical Ensemble* (`arXiv:2205.07095v1`), under standard Lean axioms:

- **Configuration bridge & atomless product measures**: embedding `PointConfig.ofFinset` of finite
  configurations `Finset S` into `ProbabilityTheory.PointConfig S`, `Measure.pi`-a.e. tuple
  injectivity (`ae_injective_pi`), and a.e. disjointness (`ae_disjoint_image_univ`,
  `ae_disjoint_prod_image_univ`) under an atomless sigma-finite measure `σ`.
- **Lebesgue–Poisson measure and integral**: `lebesguePoissonIntegral σ z F` and
  `windowLebesguePoissonIntegral σ z Λ F`, linearity, congruence, and measurable-window indicator.
- **Minlos / Lebesgue–Poisson product-sum identity**:
  `lebesguePoissonIntegral_minlos` equating the single Lebesgue–Poisson integral of
  `G γ * ∑ ξ ∈ γ.powerset, H ξ (γ \ ξ)` with the iterated integral of `G (ξ ∪ γ) * H ξ γ`.
- **Generating functionals & Ruelle convolution algebra**: `expProduct`, `generatingFunctional`,
  series expansion
  `generatingFunctional_eq_tsum_prod`, commutative unital Ruelle convolution `ruelleMul` /
  `ruelleOne`, and multiplicativity `generatingFunctional_mul` /
  `generatingFunctional_mul_of_integrable`.
- **Euclidean specialization (`EuclideanSpace ℝ (Fin d)`, `1 ≤ d`)**: atomlessness of Lebesgue
  `volume` and closed-form verification on `unitCube d`.

## Main declarations

- `Papers.arxiv_2205_07095.ae_injective_pi`, `Papers.arxiv_2205_07095.ae_disjoint_image_univ`
- `Papers.arxiv_2205_07095.lebesguePoissonIntegral`,
  `Papers.arxiv_2205_07095.windowLebesguePoissonIntegral`,
  `Papers.arxiv_2205_07095.lebesguePoissonIntegral_minlos`
- `Papers.arxiv_2205_07095.expProduct`, `Papers.arxiv_2205_07095.generatingFunctional`,
  `Papers.arxiv_2205_07095.generatingFunctional_eq_tsum_prod`,
  `Papers.arxiv_2205_07095.lebesguePoissonIntegral_expProduct`
- `Papers.arxiv_2205_07095.ruelleMul`, `Papers.arxiv_2205_07095.ruelleOne`,
  `Papers.arxiv_2205_07095.ruelleMul_comm`, `Papers.arxiv_2205_07095.ruelleMul_assoc`,
  `Papers.arxiv_2205_07095.generatingFunctional_mul`,
  `Papers.arxiv_2205_07095.generatingFunctional_mul_of_integrable`
- `Papers.arxiv_2205_07095.lebesguePoissonIntegral_euclidean_expProduct_unitCube`,
  `Papers.arxiv_2205_07095.generatingFunctional_mul_euclidean_unitCube`

## Source correspondence

- `main.tex` (`arXiv:2205.07095v1`), Section 2:
  Subsection 2.1 (`main.tex:205–268`): Eq. `\label{IL-P}`, Lemma 2.1; Subsection 2.2
  (`main.tex:272–306`): Eqs. `\label{GFf}`, `\label{odprodRu}`.
-/

public section
noncomputable section

namespace Papers.arxiv_2205_07095

open Bornology Filter Function MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal Topology

/-! ### 1. Finite-configuration bridge and atomless product-measure properties -/

/-- Restricting `PointConfig.ofFinset γ` to a window `Λ` containing `(γ : Set S)` leaves the
configuration unchanged. -/
theorem ofFinset_window_eq_self {S : Type*} [Bornology S] {γ : Finset S} {Λ : Set S}
    (hγ : (γ : Set S) ⊆ Λ) : (PointConfig.ofFinset γ).window Λ = PointConfig.ofFinset γ := by
  ext x; simp only [PointConfig.pts_window, PointConfig.pts_ofFinset, mem_inter_iff,
    Finset.mem_coe, and_iff_left_iff_imp]; exact fun hx ↦ hγ hx

/-- Under an atomless sigma-finite measure `σ` on a space with measurable diagonal,
`Measure.pi`-almost every tuple `x : Fin n → S` is injective. -/
theorem ae_injective_pi {S : Type*} [MeasurableSpace S] [MeasurableEq S]
    (σ : Measure S) [SigmaFinite σ] [NullSingletonClass σ] (n : ℕ) :
    ∀ᵐ x : Fin n → S ∂Measure.pi (fun _ : Fin n ↦ σ), Function.Injective x := by
  have hpair (i j : Fin n) (hij : i ≠ j) :
      ∀ᵐ x : Fin n → S ∂Measure.pi (fun _ : Fin n ↦ σ), x i ≠ x j := by
    rw [ae_iff]; simp only [not_not]
    let i₀ : {k : Fin n // k = i} := ⟨i, rfl⟩
    let j₀ : {k : Fin n // k ≠ i} := ⟨j, hij.symm⟩
    have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n ↦ σ) (· = i)
    let D : Set (({k : Fin n // k = i} → S) × ({k : Fin n // ¬ k = i} → S)) :=
      {p | p.1 i₀ = p.2 j₀}
    have hDm : MeasurableSet D :=
      measurableSet_eq_fun ((measurable_pi_apply i₀).comp measurable_fst)
        ((measurable_pi_apply j₀).comp measurable_snd)
    have hpre : {x : Fin n → S | x i = x j} =
        (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ S) (· = i)) ⁻¹' D := by
      ext x; simp [D, i₀, j₀]
    rw [hpre, hmp.measure_preimage hDm.nullMeasurableSet, Measure.prod_apply hDm]
    refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun u ↦ ?_)
    dsimp only [Pi.zero_apply]
    have hslice : Prod.mk u ⁻¹' D = {v : {k : Fin n // ¬ k = i} → S | v j₀ = u i₀} := by
      ext v; simp [D, eq_comm]
    rw [hslice]; exact Measure.pi_hyperplane (fun _ : {k : Fin n // ¬ k = i} ↦ σ) j₀ (u i₀)
  have hall : ∀ᵐ x : Fin n → S ∂Measure.pi (fun _ : Fin n ↦ σ),
      ∀ i j : Fin n, i ≠ j → x i ≠ x j := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
    exact if hij : i = j then Eventually.of_forall fun _ hne ↦ False.elim (hne hij)
      else (hpair i j hij).mono fun _ hx _ ↦ hx
  exact hall.mono fun _ hx i j hij ↦ by_contra fun hne ↦ hx i j hne hij

/-- Under an atomless sigma-finite measure `σ`, `Measure.pi`-almost every `n`-tuple avoids any
fixed finite configuration `ξ : Finset S`. -/
theorem ae_disjoint_image_univ {S : Type*} [MeasurableSpace S] [DecidableEq S]
    (σ : Measure S) [SigmaFinite σ] [NullSingletonClass σ] (ξ : Finset S) (n : ℕ) :
    ∀ᵐ x : Fin n → S ∂Measure.pi (fun _ : Fin n ↦ σ), Disjoint ξ (Finset.univ.image x) := by
  have hnull : σ (ξ : Set S) = 0 := ξ.finite_toSet.measure_zero σ
  have hcoord : ∀ᵐ x : Fin n → S ∂Measure.pi (fun _ : Fin n ↦ σ), ∀ i : Fin n, x i ∉ ξ := by
    rw [ae_all_iff]; intro i; rw [ae_iff]; simp only [not_not]
    change (Measure.pi fun _ : Fin n ↦ σ) (Function.eval i ⁻¹' (ξ : Set S)) = 0
    exact Measure.pi_eval_preimage_null (μ := fun _ : Fin n ↦ σ) (i := i) hnull
  refine hcoord.mono fun x hx ↦ Finset.disjoint_right.mpr ?_
  rintro y hy; rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩; exact hx i

/-- Under an atomless sigma-finite measure `σ` on a space with measurable diagonal, almost every
pair of tuples `(u, v)` on `(Fin k → S) × (Fin m → S)` has disjoint images. -/
theorem ae_disjoint_prod_image_univ {S : Type*} [MeasurableSpace S] [MeasurableEq S]
    [DecidableEq S] (σ : Measure S) [SigmaFinite σ] [NullSingletonClass σ] (k m : ℕ) :
    ∀ᵐ z : (Fin k → S) × (Fin m → S)
      ∂((Measure.pi fun _ : Fin k ↦ σ).prod (Measure.pi fun _ : Fin m ↦ σ)),
      Disjoint (Finset.univ.image z.1) (Finset.univ.image z.2) := by
  have hpair : ∀ᵐ z : (Fin k → S) × (Fin m → S)
      ∂((Measure.pi fun _ : Fin k ↦ σ).prod (Measure.pi fun _ : Fin m ↦ σ)),
      ∀ (i : Fin k) (j : Fin m), z.1 i ≠ z.2 j := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j; rw [ae_iff]; simp only [not_not]
    let D : Set ((Fin k → S) × (Fin m → S)) := {z | z.1 i = z.2 j}
    have hDm : MeasurableSet D :=
      measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst)
        ((measurable_pi_apply j).comp measurable_snd)
    change ((Measure.pi fun _ : Fin k ↦ σ).prod (Measure.pi fun _ : Fin m ↦ σ)) D = 0
    rw [Measure.prod_apply hDm]
    refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun u ↦ ?_)
    dsimp only [Pi.zero_apply]
    have hslice : Prod.mk u ⁻¹' D = {v : Fin m → S | v j = u i} := by ext v; simp [D, eq_comm]
    rw [hslice]; exact Measure.pi_hyperplane (fun _ : Fin m ↦ σ) j (u i)
  refine hpair.mono fun z hz ↦ Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_
  rcases Finset.mem_image.mp hy₁ with ⟨i, _, rfl⟩
  rcases Finset.mem_image.mp hy₂ with ⟨j, _, hji⟩; exact hz i j hji.symm

/-! ### 2. Lebesgue–Poisson integral on finite configuration space -/

section LebesguePoissonDefs
variable {S : Type*} [MeasurableSpace S] [DecidableEq S]

/-- The **Lebesgue–Poisson integral** of `F : Finset S → ℝ` with activity `z : ℝ` and reference
measure `σ : Measure S`: `∑_{n=0}^∞ (z^n / n!) ∫_{S^n} F({x₁, ..., xₙ}) dσ^n(x)`. -/
def lebesguePoissonIntegral (σ : Measure S) (z : ℝ) (F : Finset S → ℝ) : ℝ :=
  ∑' n : ℕ, (z ^ n / (n.factorial : ℝ)) *
    ∫ x : Fin n → S, F (Finset.univ.image x) ∂Measure.pi (fun _ : Fin n ↦ σ)

theorem lebesguePoissonIntegral_def (σ : Measure S) (z : ℝ) (F : Finset S → ℝ) :
    lebesguePoissonIntegral σ z F = ∑' n : ℕ, (z ^ n / (n.factorial : ℝ)) *
      ∫ x : Fin n → S, F (Finset.univ.image x) ∂Measure.pi (fun _ : Fin n ↦ σ) := by rfl

/-- At zero activity `z = 0`, only the vacuum sector `n = 0` contributes, yielding `F ∅`. -/
@[simp, grind =] theorem lebesguePoissonIntegral_zero_activity (σ : Measure S)
    (F : Finset S → ℝ) : lebesguePoissonIntegral σ 0 F = F ∅ := by
  rw [lebesguePoissonIntegral_def, tsum_eq_single 0]
  · simp [Measure.pi_of_empty (fun _ : Fin 0 ↦ σ) Fin.elim0]
  · intro n hn; simp [zero_pow hn]

/-- For the identically zero observable, the Lebesgue–Poisson integral vanishes. -/
@[simp, grind =] theorem lebesguePoissonIntegral_of_zero (σ : Measure S) (z : ℝ) :
    lebesguePoissonIntegral σ z (fun _ ↦ 0) = 0 := by simp [lebesguePoissonIntegral_def]

/-- Under the zero reference measure, only the `n = 0` vacuum sector survives, giving `F ∅`. -/
@[simp, grind =] theorem lebesguePoissonIntegral_zero_measure (z : ℝ) (F : Finset S → ℝ) :
    lebesguePoissonIntegral (0 : Measure S) z F = F ∅ := by
  rw [lebesguePoissonIntegral_def, tsum_eq_single 0]
  · simp [Measure.pi_of_empty (fun _ : Fin 0 ↦ (0 : Measure S)) Fin.elim0]
  · intro n hn; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have hpi0 : Measure.pi (fun _ : Fin (m + 1) ↦ (0 : Measure S)) = 0 := by
      rw [← Measure.measure_univ_eq_zero, Measure.pi_univ]; simp
    simp [hpi0]

/-- Pointwise congruence for `lebesguePoissonIntegral`. -/
theorem lebesguePoissonIntegral_congr {σ : Measure S} {z : ℝ} {F₁ F₂ : Finset S → ℝ}
    (h : ∀ γ, F₁ γ = F₂ γ) : lebesguePoissonIntegral σ z F₁ = lebesguePoissonIntegral σ z F₂ := by
  simp only [lebesguePoissonIntegral_def, h]

/-- Under an atomless sigma-finite measure `σ`, two observables agreeing on all finite
configurations disjoint from a fixed `ξ : Finset S` have equal Lebesgue–Poisson integrals. -/
theorem lebesguePoissonIntegral_congr_disjoint (σ : Measure S) [SigmaFinite σ]
    [NullSingletonClass σ] (z : ℝ) (ξ : Finset S) {F₁ F₂ : Finset S → ℝ}
    (h : ∀ γ : Finset S, Disjoint ξ γ → F₁ γ = F₂ γ) :
    lebesguePoissonIntegral σ z F₁ = lebesguePoissonIntegral σ z F₂ := by
  rw [lebesguePoissonIntegral_def, lebesguePoissonIntegral_def]
  exact tsum_congr fun n ↦ congrArg ((z ^ n / (n.factorial : ℝ)) * ·)
    (integral_congr_ae ((ae_disjoint_image_univ σ ξ n).mono fun _ hx ↦ h _ hx))

/-- Left and right scalar homogeneity of `lebesguePoissonIntegral`. -/
theorem lebesguePoissonIntegral_const_mul (σ : Measure S) (z c : ℝ) (F : Finset S → ℝ) :
    lebesguePoissonIntegral σ z (fun γ ↦ c * F γ) = c * lebesguePoissonIntegral σ z F := by
  rw [lebesguePoissonIntegral_def, lebesguePoissonIntegral_def, ← tsum_mul_left]
  exact tsum_congr fun n ↦ by rw [integral_const_mul]; ring

theorem lebesguePoissonIntegral_mul_const (σ : Measure S) (z c : ℝ) (F : Finset S → ℝ) :
    lebesguePoissonIntegral σ z (fun γ ↦ F γ * c) = lebesguePoissonIntegral σ z F * c := by
  rw [show (fun γ : Finset S ↦ F γ * c) = fun γ ↦ c * F γ by ext; ring,
    lebesguePoissonIntegral_const_mul, mul_comm]

/-- Additivity of `lebesguePoissonIntegral` for sectorwise integrable observables with summable
sector series. -/
theorem lebesguePoissonIntegral_add (σ : Measure S) (z : ℝ) {F₁ F₂ : Finset S → ℝ}
    (hint₁ : ∀ n : ℕ, Integrable (fun x : Fin n → S ↦ F₁ (Finset.univ.image x))
      (Measure.pi fun _ : Fin n ↦ σ))
    (hint₂ : ∀ n : ℕ, Integrable (fun x : Fin n → S ↦ F₂ (Finset.univ.image x))
      (Measure.pi fun _ : Fin n ↦ σ))
    (hsum₁ : Summable fun n : ℕ ↦ (z ^ n / (n.factorial : ℝ)) *
      ∫ x : Fin n → S, F₁ (Finset.univ.image x) ∂Measure.pi (fun _ : Fin n ↦ σ))
    (hsum₂ : Summable fun n : ℕ ↦ (z ^ n / (n.factorial : ℝ)) *
      ∫ x : Fin n → S, F₂ (Finset.univ.image x) ∂Measure.pi (fun _ : Fin n ↦ σ)) :
    lebesguePoissonIntegral σ z (fun γ ↦ F₁ γ + F₂ γ) =
      lebesguePoissonIntegral σ z F₁ + lebesguePoissonIntegral σ z F₂ := by
  rw [lebesguePoissonIntegral_def, lebesguePoissonIntegral_def, lebesguePoissonIntegral_def,
    ← hsum₁.tsum_add hsum₂]
  exact tsum_congr fun n ↦ by rw [integral_add (hint₁ n) (hint₂ n), mul_add]

/-- Linearity of `lebesguePoissonIntegral` over subtraction. -/
theorem lebesguePoissonIntegral_sub (σ : Measure S) (z : ℝ) {F₁ F₂ : Finset S → ℝ}
    (hint₁ : ∀ n : ℕ, Integrable (fun x : Fin n → S ↦ F₁ (Finset.univ.image x))
      (Measure.pi fun _ : Fin n ↦ σ))
    (hint₂ : ∀ n : ℕ, Integrable (fun x : Fin n → S ↦ F₂ (Finset.univ.image x))
      (Measure.pi fun _ : Fin n ↦ σ))
    (hsum₁ : Summable fun n : ℕ ↦ (z ^ n / (n.factorial : ℝ)) *
      ∫ x : Fin n → S, F₁ (Finset.univ.image x) ∂Measure.pi (fun _ : Fin n ↦ σ))
    (hsum₂ : Summable fun n : ℕ ↦ (z ^ n / (n.factorial : ℝ)) *
      ∫ x : Fin n → S, F₂ (Finset.univ.image x) ∂Measure.pi (fun _ : Fin n ↦ σ)) :
    lebesguePoissonIntegral σ z (fun γ ↦ F₁ γ - F₂ γ) =
      lebesguePoissonIntegral σ z F₁ - lebesguePoissonIntegral σ z F₂ := by
  simp_rw [sub_eq_add_neg]
  have hneg_eq : (fun n : ℕ ↦ (z ^ n / (n.factorial : ℝ)) *
      ∫ x : Fin n → S, -F₂ (Finset.univ.image x) ∂Measure.pi (fun _ : Fin n ↦ σ)) =
      fun n ↦ -((z ^ n / (n.factorial : ℝ)) *
        ∫ x : Fin n → S, F₂ (Finset.univ.image x) ∂Measure.pi (fun _ : Fin n ↦ σ)) := by
    ext n; rw [integral_neg, mul_neg]
  rw [lebesguePoissonIntegral_add σ z hint₁ (fun n ↦ (hint₂ n).neg) hsum₁ (hneg_eq ▸ hsum₂.neg),
    show (fun γ : Finset S ↦ -F₂ γ) = fun γ ↦ (-1 : ℝ) * F₂ γ by ext; ring,
    lebesguePoissonIntegral_const_mul]; ring

/-- The **window Lebesgue–Poisson integral** over configurations supported in `Λ : Set S`. -/
def windowLebesguePoissonIntegral (σ : Measure S) (z : ℝ) (Λ : Set S) (F : Finset S → ℝ) : ℝ :=
  lebesguePoissonIntegral (σ.restrict Λ) z F

theorem windowLebesguePoissonIntegral_def (σ : Measure S) (z : ℝ) (Λ : Set S) (F : Finset S → ℝ) :
    windowLebesguePoissonIntegral σ z Λ F = lebesguePoissonIntegral (σ.restrict Λ) z F := by rfl

@[simp, grind =] theorem windowLebesguePoissonIntegral_univ (σ : Measure S) (z : ℝ)
    (F : Finset S → ℝ) :
    windowLebesguePoissonIntegral σ z Set.univ F = lebesguePoissonIntegral σ z F := by
  rw [windowLebesguePoissonIntegral_def, Measure.restrict_univ]

@[simp, grind =] theorem windowLebesguePoissonIntegral_empty (σ : Measure S) (z : ℝ)
    (F : Finset S → ℝ) : windowLebesguePoissonIntegral σ z ∅ F = F ∅ := by
  rw [windowLebesguePoissonIntegral_def, Measure.restrict_empty,
    lebesguePoissonIntegral_zero_measure]

/-- On a measurable window `Λ`, `windowLebesguePoissonIntegral σ z Λ F` equals the full-space
Lebesgue–Poisson integral of `γ ↦ if (γ : Set S) ⊆ Λ then F γ else 0`. -/
theorem windowLebesguePoissonIntegral_eq_lebesguePoissonIntegral_ite (σ : Measure S)
    [SigmaFinite σ] (z : ℝ) {Λ : Set S} (hΛ : MeasurableSet Λ) (F : Finset S → ℝ) :
    windowLebesguePoissonIntegral σ z Λ F = lebesguePoissonIntegral σ z
      (fun γ ↦ by classical exact if (γ : Set S) ⊆ Λ then F γ else 0) := by
  classical
  rw [windowLebesguePoissonIntegral_def, lebesguePoissonIntegral_def, lebesguePoissonIntegral_def]
  refine tsum_congr fun n ↦ congrArg ((z ^ n / (n.factorial : ℝ)) * ·) ?_
  rw [← Measure.restrict_pi_pi (fun _ : Fin n ↦ σ) (fun _ ↦ Λ),
    ← integral_indicator (MeasurableSet.univ_pi fun _ : Fin n ↦ hΛ)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
  have hmem : x ∈ Set.univ.pi (fun _ : Fin n ↦ Λ) ↔ (Finset.univ.image x : Set S) ⊆ Λ := by
    simp [Set.subset_def]
  split_ifs with hsub
  · exact indicator_of_mem (hmem.mpr hsub) _
  · exact indicator_of_notMem (mt hmem.mp hsub) _

end LebesguePoissonDefs

/-! ### 3. Minlos / Lebesgue–Poisson product-sum identity -/

private lemma sum_powerset_image_of_injective {S : Type*} [DecidableEq S] {n : ℕ}
    {x : Fin n → S} (hx : Function.Injective x) (H : Finset S → Finset S → ℝ) :
    ∑ ξ ∈ (Finset.univ.image x).powerset, H ξ ((Finset.univ.image x) \ ξ) =
      ∑ I ∈ (Finset.univ : Finset (Fin n)).powerset, H (I.image x) (Iᶜ.image x) := by
  symm
  refine Finset.sum_nbij' (fun I ↦ I.image x) (fun ξ ↦ Finset.univ.filter fun a ↦ x a ∈ ξ)
    (fun I _ ↦ Finset.mem_powerset.mpr (Finset.image_subset_image (Finset.subset_univ I)))
    (fun _ _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ _))
    (fun I _ ↦ by ext a; simp [hx.eq_iff]) ?_ ?_
  · intro ξ hξ; ext y
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨a, ha, hxa⟩ ↦ hxa ▸ ha, fun hy ↦ ?_⟩
    rcases Finset.mem_image.mp (Finset.mem_powerset.mp hξ hy) with ⟨a, _, hxa⟩
    exact ⟨a, hxa.symm ▸ hy, hxa⟩
  · intro I _; congr 1; ext y
    simp only [Finset.mem_image, Finset.mem_compl, Finset.mem_sdiff, Finset.mem_univ, true_and]
    refine ⟨fun ⟨a, haI, hxa⟩ ↦ ⟨⟨a, hxa⟩, fun ⟨b, hbI, hbx⟩ ↦ haI (hx (hbx.trans hxa.symm) ▸ hbI)⟩,
      fun ⟨⟨a, hxa⟩, hnot⟩ ↦ ⟨a, fun haI ↦ hnot ⟨a, haI, hxa⟩, hxa⟩⟩

private def splitIndexEquiv {n k m : ℕ} (I : Finset (Fin n)) (hk : I.card = k)
    (hm : Iᶜ.card = m) : Fin k ⊕ Fin m ≃ Fin n :=
  ((I.orderIsoOfFin hk).toEquiv.sumCongr
    ((Iᶜ.orderIsoOfFin hm).toEquiv.trans
      (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl))).trans
    (Equiv.Set.sumCompl (I : Set (Fin n)))

private lemma image_inl_splitIndexEquiv {n k m : ℕ} (I : Finset (Fin n)) (hk : I.card = k)
    (hm : Iᶜ.card = m) :
    Finset.univ.image (fun a : Fin k ↦ splitIndexEquiv I hk hm (Sum.inl a)) = I := by
  have hval (a : Fin k) : splitIndexEquiv I hk hm (Sum.inl a) = ((I.orderIsoOfFin hk) a).1 := rfl
  ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, hval]
  exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ ((I.orderIsoOfFin hk) a).2, fun hi ↦
    ⟨(I.orderIsoOfFin hk).symm ⟨i, hi⟩,
      congrArg Subtype.val ((I.orderIsoOfFin hk).apply_symm_apply ⟨i, hi⟩)⟩⟩

private lemma image_inr_splitIndexEquiv {n k m : ℕ} (I : Finset (Fin n)) (hk : I.card = k)
    (hm : Iᶜ.card = m) :
    Finset.univ.image (fun b : Fin m ↦ splitIndexEquiv I hk hm (Sum.inr b)) = Iᶜ := by
  have hval (b : Fin m) : splitIndexEquiv I hk hm (Sum.inr b) = ((Iᶜ.orderIsoOfFin hm) b).1 := rfl
  ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, hval]
  exact ⟨fun ⟨b, hb⟩ ↦ hb ▸ ((Iᶜ.orderIsoOfFin hm) b).2, fun hi ↦
    ⟨(Iᶜ.orderIsoOfFin hm).symm ⟨i, hi⟩,
      congrArg Subtype.val ((Iᶜ.orderIsoOfFin hm).apply_symm_apply ⟨i, hi⟩)⟩⟩

private def splitTupleMeasEquiv (S : Type*) [MeasurableSpace S] {n k m : ℕ} (I : Finset (Fin n))
    (hk : I.card = k) (hm : Iᶜ.card = m) : (Fin n → S) ≃ᵐ (Fin k → S) × (Fin m → S) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ S) (splitIndexEquiv I hk hm)).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin m ↦ S))

private lemma measurePreserving_splitTupleMeasEquiv {S : Type*} [MeasurableSpace S]
    (σ : Measure S) [SigmaFinite σ] {n k m : ℕ} (I : Finset (Fin n)) (hk : I.card = k)
    (hm : Iᶜ.card = m) :
    MeasurePreserving (splitTupleMeasEquiv S I hk hm) (Measure.pi fun _ : Fin n ↦ σ)
      ((Measure.pi fun _ : Fin k ↦ σ).prod (Measure.pi fun _ : Fin m ↦ σ)) :=
  (measurePreserving_sumPiEquivProdPi (fun _ : Fin k ⊕ Fin m ↦ σ)).comp
    (measurePreserving_piCongrLeft (fun _ : Fin n ↦ σ) (splitIndexEquiv I hk hm)).symm

private lemma image_fst_splitTupleMeasEquiv {S : Type*} [MeasurableSpace S] [DecidableEq S]
    {n k m : ℕ} (I : Finset (Fin n)) (hk : I.card = k) (hm : Iᶜ.card = m) (x : Fin n → S) :
    Finset.univ.image (splitTupleMeasEquiv S I hk hm x).1 = I.image x := by
  have hfst : (splitTupleMeasEquiv S I hk hm x).1 =
      x ∘ (fun a : Fin k ↦ splitIndexEquiv I hk hm (Sum.inl a)) := rfl
  rw [hfst, ← Finset.image_image, image_inl_splitIndexEquiv]

private lemma image_snd_splitTupleMeasEquiv {S : Type*} [MeasurableSpace S] [DecidableEq S]
    {n k m : ℕ} (I : Finset (Fin n)) (hk : I.card = k) (hm : Iᶜ.card = m) (x : Fin n → S) :
    Finset.univ.image (splitTupleMeasEquiv S I hk hm x).2 = Iᶜ.image x := by
  have hsnd : (splitTupleMeasEquiv S I hk hm x).2 =
      x ∘ (fun b : Fin m ↦ splitIndexEquiv I hk hm (Sum.inr b)) := rfl
  rw [hsnd, ← Finset.image_image, image_inr_splitIndexEquiv]

/-- **Minlos / Lebesgue–Poisson product-sum identity**: under an atomless sigma-finite reference
measure `σ` on a measurable space with measurable diagonal, if `(ξ, γ) ↦ G (ξ ∪ γ) * H ξ γ` is
sectorwise integrable and its double factorial `L¹`-norm series is summable, then the single
Lebesgue–Poisson integral of `G γ * ∑ ξ ∈ γ.powerset, H ξ (γ \ ξ)` equals the iterated
Lebesgue–Poisson integral of `G (ξ ∪ γ) * H ξ γ`. -/
theorem lebesguePoissonIntegral_minlos {S : Type*} [MeasurableSpace S] [MeasurableEq S]
    [DecidableEq S] (σ : Measure S) [SigmaFinite σ] [NullSingletonClass σ]
    (G : Finset S → ℝ) (H : Finset S → Finset S → ℝ)
    (hint : ∀ k m : ℕ, Integrable
      (fun z : (Fin k → S) × (Fin m → S) ↦
        G (Finset.univ.image z.1 ∪ Finset.univ.image z.2) *
          H (Finset.univ.image z.1) (Finset.univ.image z.2))
      ((Measure.pi fun _ : Fin k ↦ σ).prod (Measure.pi fun _ : Fin m ↦ σ)))
    (hsum : Summable fun p : ℕ × ℕ ↦
      (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
        ∫ z : (Fin p.1 → S) × (Fin p.2 → S),
          |G (Finset.univ.image z.1 ∪ Finset.univ.image z.2) *
            H (Finset.univ.image z.1) (Finset.univ.image z.2)|
          ∂((Measure.pi fun _ : Fin p.1 ↦ σ).prod (Measure.pi fun _ : Fin p.2 ↦ σ))) :
    lebesguePoissonIntegral σ 1 (fun γ ↦ G γ * ∑ ξ ∈ γ.powerset, H ξ (γ \ ξ)) =
      lebesguePoissonIntegral σ 1
        (fun ξ ↦ lebesguePoissonIntegral σ 1 (fun γ ↦ G (ξ ∪ γ) * H ξ γ)) := by
  let g (k m : ℕ) (z : (Fin k → S) × (Fin m → S)) : ℝ :=
    G (Finset.univ.image z.1 ∪ Finset.univ.image z.2) *
      H (Finset.univ.image z.1) (Finset.univ.image z.2)
  let J (k m : ℕ) : ℝ := ∫ z : (Fin k → S) × (Fin m → S), g k m z
    ∂((Measure.pi fun _ : Fin k ↦ σ).prod (Measure.pi fun _ : Fin m ↦ σ))
  let F (p : ℕ × ℕ) : ℝ := (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) * J p.1 p.2
  have hF_sum : Summable F := hsum.of_norm_bounded fun p ↦ by
    have hpos : 0 ≤ (1 : ℝ) / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ)) := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpos]
    exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs hpos
  have hlhs_sector (n : ℕ) :
      (1 ^ n / (n.factorial : ℝ)) *
        ∫ x : Fin n → S, (G (Finset.univ.image x) *
          ∑ ξ ∈ (Finset.univ.image x).powerset, H ξ ((Finset.univ.image x) \ ξ))
          ∂Measure.pi (fun _ : Fin n ↦ σ) =
      ∑ k ∈ Finset.range (n + 1), F (k, n - k) := by
    have hae : (fun x : Fin n → S ↦ G (Finset.univ.image x) *
          ∑ ξ ∈ (Finset.univ.image x).powerset, H ξ ((Finset.univ.image x) \ ξ)) =ᵐ[
        Measure.pi fun _ : Fin n ↦ σ] fun x : Fin n → S ↦
          ∑ I ∈ (Finset.univ : Finset (Fin n)).powerset,
            G (Finset.univ.image x) * H (I.image x) (Iᶜ.image x) :=
      (ae_injective_pi σ n).mono fun x hx ↦ by
        dsimp only; rw [sum_powerset_image_of_injective hx H, Finset.mul_sum]
    have hterm_eq (I : Finset (Fin n)) :
        Integrable (fun x : Fin n → S ↦ G (Finset.univ.image x) * H (I.image x) (Iᶜ.image x))
          (Measure.pi fun _ : Fin n ↦ σ) ∧
        ∫ x : Fin n → S, G (Finset.univ.image x) * H (I.image x) (Iᶜ.image x)
          ∂Measure.pi (fun _ : Fin n ↦ σ) = J I.card Iᶜ.card := by
      let Φ := splitTupleMeasEquiv S I rfl rfl
      have hmp := measurePreserving_splitTupleMeasEquiv σ I rfl rfl
      have hfun : (fun x : Fin n → S ↦ G (Finset.univ.image x) * H (I.image x) (Iᶜ.image x)) =
          g I.card Iᶜ.card ∘ Φ := by
        ext x; simp only [Function.comp_apply, g, Φ, image_fst_splitTupleMeasEquiv,
          image_snd_splitTupleMeasEquiv, ← Finset.image_union, Finset.union_compl]
      rw [hfun]
      exact ⟨(hmp.integrable_comp_emb Φ.measurableEmbedding).mpr (hint I.card Iᶜ.card),
        hmp.integral_comp Φ.measurableEmbedding (g I.card Iᶜ.card)⟩
    rw [one_pow, integral_congr_ae hae, integral_finsetSum _ fun I _ ↦ (hterm_eq I).1]
    have hpow_part : (Finset.univ : Finset (Fin n)).powerset =
        (Finset.range (n + 1)).biUnion
          (fun k ↦ (Finset.univ : Finset (Fin n)).powersetCard k) := by
      ext I; simp only [Finset.mem_powerset, Finset.subset_univ, true_iff, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard, true_and]
      exact ⟨I.card, Nat.lt_succ_of_le (I.card_le_univ.trans_eq (Fintype.card_fin n)), rfl⟩
    have hdisj : Set.PairwiseDisjoint (Finset.range (n + 1) : Set ℕ)
        (fun k ↦ (Finset.univ : Finset (Fin n)).powersetCard k) := fun _ _ _ _ hne ↦
      Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
        hne ((Finset.mem_powersetCard.mp h₁).2.symm.trans (Finset.mem_powersetCard.mp h₂).2)
    rw [hpow_part, Finset.sum_biUnion hdisj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hcard_compl (I : Finset (Fin n)) (hI : I ∈ (Finset.univ : Finset (Fin n)).powersetCard k) :
        ∫ x : Fin n → S, G (Finset.univ.image x) * H (I.image x) (Iᶜ.image x)
          ∂Measure.pi (fun _ : Fin n ↦ σ) = J k (n - k) := by
      have hkI : I.card = k := (Finset.mem_powersetCard.mp hI).2
      rw [(hterm_eq I).2, hkI, Finset.card_compl, Fintype.card_fin, hkI]
    rw [Finset.sum_congr rfl hcard_compl, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hchoose : ((n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ)) =
        (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkle
    have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hm_ne : ((n - k).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    dsimp only [F]; field_simp
    calc (n.choose k : ℝ) * J k (n - k) * (k.factorial : ℝ) * ((n - k).factorial : ℝ)
        = ((n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ)) * J k (n - k) := by ring
      _ = (n.factorial : ℝ) * J k (n - k) := by rw [hchoose]
  have hlhs : lebesguePoissonIntegral σ 1 (fun γ ↦ G γ * ∑ ξ ∈ γ.powerset, H ξ (γ \ ξ)) =
      ∑' p : ℕ × ℕ, F p := by
    rw [lebesguePoissonIntegral_def, funext hlhs_sector]
    have hanti (n : ℕ) : ∑ k ∈ Finset.range (n + 1), F (k, n - k) =
        ∑' kl : Finset.antidiagonal n, F kl.1 := by
      rw [tsum_fintype, Finset.sum_coe_sort (Finset.antidiagonal n) F,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun k m ↦ F (k, m)]
    rw [funext hanti]
    have hsig : Summable fun x : Σ n : ℕ, Finset.antidiagonal n ↦ F x.2.1 :=
      Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.mpr hF_sum
    rw [← hsig.tsum_sigma]
    exact Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq F
  have hrhs_sector (k : ℕ) :
      (1 ^ k / (k.factorial : ℝ)) *
        ∫ u : Fin k → S, lebesguePoissonIntegral σ 1
          (fun γ ↦ G (Finset.univ.image u ∪ γ) * H (Finset.univ.image u) γ)
          ∂Measure.pi (fun _ : Fin k ↦ σ) =
      ∑' m : ℕ, F (k, m) := by
    let Φk (m : ℕ) (u : Fin k → S) : ℝ :=
      (1 ^ m / (m.factorial : ℝ)) * ∫ v : Fin m → S, g k m (u, v) ∂Measure.pi (fun _ : Fin m ↦ σ)
    have hΦ_int (m : ℕ) : Integrable (Φk m) (Measure.pi fun _ : Fin k ↦ σ) :=
      (hint k m).integral_prod_left.const_mul _
    have hΦ_norm_sum : Summable fun m : ℕ ↦
        ∫ u : Fin k → S, ‖Φk m u‖ ∂Measure.pi (fun _ : Fin k ↦ σ) := by
      have hfactor : Summable fun m : ℕ ↦ (1 / (m.factorial : ℝ)) *
          ∫ z : (Fin k → S) × (Fin m → S), |g k m z|
            ∂((Measure.pi fun _ : Fin k ↦ σ).prod (Measure.pi fun _ : Fin m ↦ σ)) := by
        have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        convert (hsum.prod_factor k).mul_left (k.factorial : ℝ) using 1
        ext m; dsimp only [g]; field_simp
      refine Summable.of_nonneg_of_le (fun m ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun m ↦ ?_) hfactor
      have h1m : 0 ≤ (1 : ℝ) / (m.factorial : ℝ) := by positivity
      calc ∫ u : Fin k → S, ‖Φk m u‖ ∂Measure.pi (fun _ : Fin k ↦ σ)
          ≤ ∫ u : Fin k → S, (1 / (m.factorial : ℝ)) *
              (∫ v : Fin m → S, |g k m (u, v)| ∂Measure.pi (fun _ : Fin m ↦ σ))
              ∂Measure.pi (fun _ : Fin k ↦ σ) := by
            refine integral_mono (hΦ_int m).norm
              ((hint k m).norm.integral_prod_left.const_mul _) fun u ↦ ?_
            dsimp only [Φk]; rw [one_pow, Real.norm_eq_abs, abs_mul, abs_of_nonneg h1m]
            exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs h1m
        _ = (1 / (m.factorial : ℝ)) * ∫ z : (Fin k → S) × (Fin m → S), |g k m z|
              ∂((Measure.pi fun _ : Fin k ↦ σ).prod (Measure.pi fun _ : Fin m ↦ σ)) := by
            rw [integral_const_mul, ← integral_prod _ (hint k m).abs]
    simp_rw [lebesguePoissonIntegral_def]
    change (1 ^ k / (k.factorial : ℝ)) *
        ∫ u : Fin k → S, (∑' m : ℕ, Φk m u) ∂Measure.pi (fun _ : Fin k ↦ σ) = ∑' m : ℕ, F (k, m)
    rw [← integral_tsum_of_summable_integral_norm hΦ_int hΦ_norm_sum, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    dsimp only [Φk, F, J]; rw [one_pow, one_pow, integral_const_mul, ← integral_prod _ (hint k m)]
    ring
  rw [hlhs, hF_sum.tsum_prod, lebesguePoissonIntegral_def, funext hrhs_sector]

/-! ### 4. Multiplicative functional `expProduct` and generating functionals -/

/-- The multiplicative functional `e(j; γ) = ∏_{x ∈ γ} j(x)` on finite configurations `γ`. -/
def expProduct {S : Type*} (j : S → ℝ) (γ : Finset S) : ℝ := ∏ x ∈ γ, j x

theorem expProduct_def {S : Type*} (j : S → ℝ) (γ : Finset S) :
    expProduct j γ = ∏ x ∈ γ, j x := by rfl

/-- Piecewise characterization matching `e(j; ∅) = 1` and `e(j; γ) = ∏_{x ∈ γ} j(x)` for `γ ≠ ∅`. -/
theorem expProduct_eq_ite {S : Type*} (j : S → ℝ) (γ : Finset S) :
    expProduct j γ = by classical exact if γ = ∅ then 1 else ∏ x ∈ γ, j x := by
  classical split_ifs with h <;> simp [expProduct_def, h]

@[simp, grind =] theorem expProduct_empty {S : Type*} (j : S → ℝ) :
    expProduct j (∅ : Finset S) = 1 := by simp [expProduct_def]

@[simp, grind =] theorem expProduct_singleton {S : Type*} (j : S → ℝ) (x : S) :
    expProduct j {x} = j x := by simp [expProduct_def]

theorem expProduct_insert {S : Type*} [DecidableEq S] (j : S → ℝ) {x : S} {γ : Finset S}
    (hx : x ∉ γ) : expProduct j (insert x γ) = j x * expProduct j γ := by
  simp [expProduct_def, Finset.prod_insert hx]

/-- On disjoint finite configurations, `expProduct j` factors multiplicatively. -/
theorem expProduct_union_of_disjoint {S : Type*} [DecidableEq S] (j : S → ℝ)
    {γ₁ γ₂ : Finset S} (h : Disjoint γ₁ γ₂) :
    expProduct j (γ₁ ∪ γ₂) = expProduct j γ₁ * expProduct j γ₂ := by
  simp [expProduct_def, Finset.prod_union h]

@[simp, grind =] theorem expProduct_one {S : Type*} (γ : Finset S) :
    expProduct (fun _ : S ↦ (1 : ℝ)) γ = 1 := by simp [expProduct_def]

theorem expProduct_const {S : Type*} (c : ℝ) (γ : Finset S) :
    expProduct (fun _ : S ↦ c) γ = c ^ γ.card := by simp [expProduct_def]

theorem expProduct_mul {S : Type*} (j₁ j₂ : S → ℝ) (γ : Finset S) :
    expProduct (fun x ↦ j₁ x * j₂ x) γ = expProduct j₁ γ * expProduct j₂ γ := by
  simp [expProduct_def, Finset.prod_mul_distrib]

theorem expProduct_nonneg {S : Type*} {j : S → ℝ} {γ : Finset S} (hj : ∀ x ∈ γ, 0 ≤ j x) :
    0 ≤ expProduct j γ := Finset.prod_nonneg hj

/-- Closed-form exponential identity for the Lebesgue–Poisson integral of `expProduct j` under an
atomless sigma-finite measure `σ` on a space with measurable diagonal. -/
theorem lebesguePoissonIntegral_expProduct {S : Type*} [MeasurableSpace S] [MeasurableEq S]
    [DecidableEq S] (σ : Measure S) [SigmaFinite σ] [NullSingletonClass σ] (z : ℝ) (j : S → ℝ) :
    lebesguePoissonIntegral σ z (expProduct j) = Real.exp (z * ∫ x, j x ∂σ) := by
  rw [lebesguePoissonIntegral_def, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  refine tsum_congr fun n ↦ ?_
  have hae : (fun x : Fin n → S ↦ expProduct j (Finset.univ.image x)) =ᵐ[
      Measure.pi fun _ : Fin n ↦ σ] fun x : Fin n → S ↦ ∏ i : Fin n, j (x i) :=
    (ae_injective_pi σ n).mono fun x hx ↦ by
      dsimp only; rw [expProduct_def, Finset.prod_image fun a _ b _ hab ↦ hx hab]
  rw [integral_congr_ae hae, integral_fintype_prod_eq_pow, Fintype.card_fin, mul_pow]; ring

section GeneratingFunctionalDefs
variable {S : Type*} [MeasurableSpace S] [DecidableEq S]

/-- The **generating functional** `F̃_ψ(j) = ∫_{Γ₀} e(j; γ) ψ(γ) dλ_σ(γ)` of an observable
`ψ : Finset S → ℝ` evaluated at test function `j : S → ℝ`. -/
def generatingFunctional (σ : Measure S) (ψ : Finset S → ℝ) (j : S → ℝ) : ℝ :=
  lebesguePoissonIntegral σ 1 (fun γ ↦ expProduct j γ * ψ γ)

theorem generatingFunctional_def (σ : Measure S) (ψ : Finset S → ℝ) (j : S → ℝ) :
    generatingFunctional σ ψ j =
      lebesguePoissonIntegral σ 1 (fun γ ↦ expProduct j γ * ψ γ) := by rfl

/-- Coordinate-product series expansion of `generatingFunctional` under an atomless sigma-finite
measure `σ` on a space with measurable diagonal. -/
theorem generatingFunctional_eq_tsum_prod [MeasurableEq S] (σ : Measure S) [SigmaFinite σ]
    [NullSingletonClass σ] (ψ : Finset S → ℝ) (j : S → ℝ) :
    generatingFunctional σ ψ j = ∑' N : ℕ, (1 / (N.factorial : ℝ)) *
      ∫ x : Fin N → S, (∏ i : Fin N, j (x i)) * ψ (Finset.univ.image x)
        ∂Measure.pi (fun _ : Fin N ↦ σ) := by
  rw [generatingFunctional_def, lebesguePoissonIntegral_def]
  refine tsum_congr fun N ↦ ?_; rw [one_pow]; congr 1
  exact integral_congr_ae ((ae_injective_pi σ N).mono fun x hx ↦ by
    dsimp only; rw [expProduct_def, Finset.prod_image fun a _ b _ hab ↦ hx hab])

/-- Evaluating `generatingFunctional σ ψ` at `j ≡ 1` recovers `lebesguePoissonIntegral σ 1 ψ`. -/
@[simp, grind =] theorem generatingFunctional_one (σ : Measure S) (ψ : Finset S → ℝ) :
    generatingFunctional σ ψ (fun _ ↦ 1) = lebesguePoissonIntegral σ 1 ψ := by
  simp [generatingFunctional_def]

/-- Evaluating `generatingFunctional σ ψ` at `j ≡ 0` isolates the vacuum value `ψ ∅`. -/
@[simp, grind =] theorem generatingFunctional_zero (σ : Measure S) (ψ : Finset S → ℝ) :
    generatingFunctional σ ψ (fun _ ↦ 0) = ψ ∅ := by
  rw [generatingFunctional_def, lebesguePoissonIntegral_def, tsum_eq_single 0]
  · simp [Measure.pi_of_empty (fun _ : Fin 0 ↦ σ) Fin.elim0]
  · intro n hn; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have hzero (x : Fin (m + 1) → S) :
        expProduct (fun _ : S ↦ (0 : ℝ)) (Finset.univ.image x) = 0 := by
      rw [expProduct_const, zero_pow]
      exact Finset.card_ne_zero.mpr ⟨x 0, Finset.mem_image_of_mem x (Finset.mem_univ 0)⟩
    simp [hzero]

/-- Scalar homogeneity of `generatingFunctional` in `ψ`. -/
theorem generatingFunctional_const_mul (σ : Measure S) (c : ℝ) (ψ : Finset S → ℝ) (j : S → ℝ) :
    generatingFunctional σ (fun γ ↦ c * ψ γ) j = c * generatingFunctional σ ψ j := by
  rw [generatingFunctional_def, generatingFunctional_def,
    show (fun γ : Finset S ↦ expProduct j γ * (c * ψ γ)) =
      fun γ ↦ c * (expProduct j γ * ψ γ) by ext; ring, lebesguePoissonIntegral_const_mul]

end GeneratingFunctionalDefs

/-! ### 5. Ruelle convolution algebra and multiplicativity of generating functionals -/

/-- Unit element of Ruelle's convolution algebra (`1` on `∅` and `0` on nonempty configurations). -/
def ruelleOne {S : Type*} (γ : Finset S) : ℝ := if γ.card = 0 then 1 else 0

theorem ruelleOne_def {S : Type*} (γ : Finset S) :
    ruelleOne γ = if γ.card = 0 then 1 else 0 := by rfl

@[simp, grind =] theorem ruelleOne_empty {S : Type*} : ruelleOne (∅ : Finset S) = 1 := by
  simp [ruelleOne_def]

theorem ruelleOne_of_ne_empty {S : Type*} {γ : Finset S} (hγ : γ ≠ ∅) : ruelleOne γ = 0 := by
  rw [ruelleOne_def, ite_eq_right_iff]; exact fun hc ↦ False.elim (hγ (Finset.card_eq_zero.mp hc))

section RuelleAlgebra
variable {S : Type*} [DecidableEq S]

/-- **Ruelle convolution product** `(ψ₁ * ψ₂)(γ) = ∑_{ξ ⊆ γ} ψ₁(ξ) ψ₂(γ \ ξ)` on the algebra of
finite-configuration observables. -/
def ruelleMul (ψ₁ ψ₂ : Finset S → ℝ) (γ : Finset S) : ℝ := ∑ ξ ∈ γ.powerset, ψ₁ ξ * ψ₂ (γ \ ξ)

theorem ruelleMul_def (ψ₁ ψ₂ : Finset S → ℝ) :
    ruelleMul ψ₁ ψ₂ = fun γ ↦ ∑ ξ ∈ γ.powerset, ψ₁ ξ * ψ₂ (γ \ ξ) := by rfl

@[simp, grind =] theorem ruelleMul_apply (ψ₁ ψ₂ : Finset S → ℝ) (γ : Finset S) :
    ruelleMul ψ₁ ψ₂ γ = ∑ ξ ∈ γ.powerset, ψ₁ ξ * ψ₂ (γ \ ξ) := by rfl

theorem ruelleMul_empty (ψ₁ ψ₂ : Finset S → ℝ) :
    ruelleMul ψ₁ ψ₂ (∅ : Finset S) = ψ₁ ∅ * ψ₂ ∅ := by simp [ruelleMul_apply]

/-- Commutativity of Ruelle's convolution product: `ψ₁ * ψ₂ = ψ₂ * ψ₁`. -/
theorem ruelleMul_comm (ψ₁ ψ₂ : Finset S → ℝ) : ruelleMul ψ₁ ψ₂ = ruelleMul ψ₂ ψ₁ := by
  ext γ; rw [ruelleMul_apply, ruelleMul_apply]
  exact Finset.sum_nbij' (fun ξ ↦ γ \ ξ) (fun ξ ↦ γ \ ξ)
    (fun _ _ ↦ Finset.mem_powerset.mpr Finset.sdiff_subset)
    (fun _ _ ↦ Finset.mem_powerset.mpr Finset.sdiff_subset)
    (fun _ hξ ↦ Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hξ))
    (fun _ hξ ↦ Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hξ))
    fun _ hξ ↦ by rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hξ), mul_comm]

/-- Associativity of Ruelle's convolution product: `(ψ₁ * ψ₂) * ψ₃ = ψ₁ * (ψ₂ * ψ₃)`. -/
theorem ruelleMul_assoc (ψ₁ ψ₂ ψ₃ : Finset S → ℝ) :
    ruelleMul (ruelleMul ψ₁ ψ₂) ψ₃ = ruelleMul ψ₁ (ruelleMul ψ₂ ψ₃) := by
  ext γ; simp only [ruelleMul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p : (Σ _ : Finset S, Finset S) ↦ ⟨p.2, p.1 \ p.2⟩)
    (fun q : (Σ _ : Finset S, Finset S) ↦ ⟨q.1 ∪ q.2, q.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨η, ξ⟩ hp; rcases Finset.mem_sigma.mp hp with ⟨hη, hξ⟩
    exact Finset.mem_sigma.mpr ⟨Finset.mem_powerset.mpr
      ((Finset.mem_powerset.mp hξ).trans (Finset.mem_powerset.mp hη)),
      Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp hη) Subset.rfl)⟩
  · rintro ⟨ξ₁, ξ₂⟩ hq; rcases Finset.mem_sigma.mp hq with ⟨h₁, h₂⟩
    exact Finset.mem_sigma.mpr ⟨Finset.mem_powerset.mpr
      (Finset.union_subset (Finset.mem_powerset.mp h₁)
        ((Finset.mem_powerset.mp h₂).trans Finset.sdiff_subset)),
      Finset.mem_powerset.mpr Finset.subset_union_left⟩
  · rintro ⟨η, ξ⟩ hp; rcases Finset.mem_sigma.mp hp with ⟨_, hξ⟩
    exact congrArg (fun s ↦ (⟨s, ξ⟩ : Σ _ : Finset S, Finset S))
      (Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hξ))
  · rintro ⟨ξ₁, ξ₂⟩ hq; rcases Finset.mem_sigma.mp hq with ⟨_, h₂⟩
    exact congrArg (Sigma.mk ξ₁) (Finset.union_sdiff_cancel_left
      (Disjoint.mono_right (Finset.mem_powerset.mp h₂) disjoint_sdiff_self_right))
  · rintro ⟨η, ξ⟩ hp; rcases Finset.mem_sigma.mp hp with ⟨_, hξ⟩
    have hξ_sub := Finset.mem_powerset.mp hξ
    have hsdiff : (γ \ ξ) \ (η \ ξ) = γ \ η := by
      ext x; simp only [Finset.mem_sdiff]
      exact ⟨fun ⟨⟨hxγ, hxξ⟩, hnot⟩ ↦ ⟨hxγ, fun hxη ↦ hnot ⟨hxη, hxξ⟩⟩,
        fun ⟨hxγ, hxη⟩ ↦ ⟨⟨hxγ, fun hxξ ↦ hxη (hξ_sub hxξ)⟩, fun ⟨hxη', _⟩ ↦ hxη hxη'⟩⟩
    dsimp only; rw [hsdiff, mul_assoc]

/-- Left and right identity laws for `ruelleOne` under `ruelleMul`. -/
@[simp, grind =] theorem ruelleOne_mul (ψ : Finset S → ℝ) : ruelleMul ruelleOne ψ = ψ := by
  ext γ; rw [ruelleMul_apply, Finset.sum_eq_single ∅]
  · simp
  · intro ξ _ hne; rw [ruelleOne_of_ne_empty hne, zero_mul]
  · intro hnot; exact False.elim (hnot (Finset.empty_mem_powerset γ))

@[simp, grind =] theorem mul_ruelleOne (ψ : Finset S → ℝ) : ruelleMul ψ ruelleOne = ψ := by
  rw [ruelleMul_comm, ruelleOne_mul]

/-- Right and left distributivity of `ruelleMul` over addition. -/
theorem ruelleMul_add (ψ ψ₁ ψ₂ : Finset S → ℝ) :
    ruelleMul ψ (fun γ ↦ ψ₁ γ + ψ₂ γ) = fun γ ↦ ruelleMul ψ ψ₁ γ + ruelleMul ψ ψ₂ γ := by
  ext γ; simp [ruelleMul_apply, mul_add, Finset.sum_add_distrib]

theorem add_ruelleMul (ψ₁ ψ₂ ψ : Finset S → ℝ) :
    ruelleMul (fun γ ↦ ψ₁ γ + ψ₂ γ) ψ = fun γ ↦ ruelleMul ψ₁ ψ γ + ruelleMul ψ₂ ψ γ := by
  ext γ; simp [ruelleMul_apply, add_mul, Finset.sum_add_distrib]

/-- Splitting off the `ξ = ∅` term from a Ruelle convolution sum. -/
theorem ruelleMul_eq_empty_add_erase (ψ₁ ψ₂ : Finset S → ℝ) (γ : Finset S) :
    ruelleMul ψ₁ ψ₂ γ = ψ₁ ∅ * ψ₂ γ + ∑ ξ ∈ γ.powerset.erase ∅, ψ₁ ξ * ψ₂ (γ \ ξ) := by
  rw [ruelleMul_apply, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset γ),
    Finset.sdiff_empty]

end RuelleAlgebra

/-- The Lebesgue–Poisson integral of `ruelleOne` is `1` for every reference measure and activity. -/
@[simp, grind =] theorem lebesguePoissonIntegral_ruelleOne {S : Type*} [MeasurableSpace S]
    [DecidableEq S] (σ : Measure S) (z : ℝ) : lebesguePoissonIntegral σ z ruelleOne = 1 := by
  rw [lebesguePoissonIntegral_def, tsum_eq_single 0]
  · simp [Measure.pi_of_empty (fun _ : Fin 0 ↦ σ) Fin.elim0]
  · intro n hn; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have hne (x : Fin (m + 1) → S) : Finset.univ.image x ≠ ∅ :=
      Finset.nonempty_iff_ne_empty.mp ⟨x 0, Finset.mem_image_of_mem x (Finset.mem_univ 0)⟩
    simp [fun x ↦ ruelleOne_of_ne_empty (hne x)]

/-- The generating functional of `ruelleOne` is identically `1`. -/
@[simp, grind =] theorem generatingFunctional_ruelleOne {S : Type*} [MeasurableSpace S]
    [DecidableEq S] (σ : Measure S) (j : S → ℝ) : generatingFunctional σ ruelleOne j = 1 := by
  have heq : (fun γ : Finset S ↦ expProduct j γ * ruelleOne γ) = ruelleOne := by
    ext γ; by_cases h : γ = ∅ <;> [subst h; skip] <;> simp [ruelleOne_of_ne_empty, *]
  rw [generatingFunctional_def, heq, lebesguePoissonIntegral_ruelleOne]

/-- **Multiplicativity of generating functionals under Ruelle convolution**: under an atomless
sigma-finite reference measure `σ` on a space with measurable diagonal, if
`(ξ, γ) ↦ expProduct j (ξ ∪ γ) * (ψ₁ ξ * ψ₂ γ)` satisfies the two-variable Lebesgue–Poisson
integrability hypotheses, then `generatingFunctional σ ψ₁ j * generatingFunctional σ ψ₂ j =
  generatingFunctional σ (ruelleMul ψ₁ ψ₂) j`. -/
theorem generatingFunctional_mul {S : Type*} [MeasurableSpace S] [MeasurableEq S]
    [DecidableEq S] (σ : Measure S) [SigmaFinite σ] [NullSingletonClass σ]
    (ψ₁ ψ₂ : Finset S → ℝ) (j : S → ℝ)
    (hint : ∀ k m : ℕ, Integrable
      (fun z : (Fin k → S) × (Fin m → S) ↦
        expProduct j (Finset.univ.image z.1 ∪ Finset.univ.image z.2) *
          (ψ₁ (Finset.univ.image z.1) * ψ₂ (Finset.univ.image z.2)))
      ((Measure.pi fun _ : Fin k ↦ σ).prod (Measure.pi fun _ : Fin m ↦ σ)))
    (hsum : Summable fun p : ℕ × ℕ ↦ (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
      ∫ z : (Fin p.1 → S) × (Fin p.2 → S),
        |expProduct j (Finset.univ.image z.1 ∪ Finset.univ.image z.2) *
          (ψ₁ (Finset.univ.image z.1) * ψ₂ (Finset.univ.image z.2))|
        ∂((Measure.pi fun _ : Fin p.1 ↦ σ).prod (Measure.pi fun _ : Fin p.2 ↦ σ))) :
    generatingFunctional σ ψ₁ j * generatingFunctional σ ψ₂ j =
      generatingFunctional σ (ruelleMul ψ₁ ψ₂) j := by
  rw [generatingFunctional_def σ (ruelleMul ψ₁ ψ₂) j]; simp_rw [ruelleMul_apply]
  rw [lebesguePoissonIntegral_minlos σ (expProduct j) (fun ξ γ ↦ ψ₁ ξ * ψ₂ γ) hint hsum]
  have hinner (ξ : Finset S) :
      lebesguePoissonIntegral σ 1 (fun γ ↦ expProduct j (ξ ∪ γ) * (ψ₁ ξ * ψ₂ γ)) =
        (expProduct j ξ * ψ₁ ξ) * generatingFunctional σ ψ₂ j := by
    rw [lebesguePoissonIntegral_congr_disjoint σ 1 ξ
      (F₂ := fun γ ↦ (expProduct j ξ * ψ₁ ξ) * (expProduct j γ * ψ₂ γ)) fun γ hdisj ↦ by
        rw [expProduct_union_of_disjoint j hdisj]; ring]
    rw [lebesguePoissonIntegral_const_mul, generatingFunctional_def]
  rw [lebesguePoissonIntegral_congr hinner, lebesguePoissonIntegral_mul_const,
    generatingFunctional_def]

/-- **Multiplicativity of generating functionals from separate `L¹` summability**: if both
`expProduct j * ψ₁` and `expProduct j * ψ₂` are sectorwise integrable with summable factorial
`L¹`-norm series, then `generatingFunctional σ ψ₁ j * generatingFunctional σ ψ₂ j =
  generatingFunctional σ (ruelleMul ψ₁ ψ₂) j`. -/
theorem generatingFunctional_mul_of_integrable {S : Type*} [MeasurableSpace S] [MeasurableEq S]
    [DecidableEq S] (σ : Measure S) [SigmaFinite σ] [NullSingletonClass σ]
    (ψ₁ ψ₂ : Finset S → ℝ) (j : S → ℝ)
    (hint₁ : ∀ k : ℕ, Integrable
      (fun u : Fin k → S ↦ expProduct j (Finset.univ.image u) * ψ₁ (Finset.univ.image u))
      (Measure.pi fun _ : Fin k ↦ σ))
    (hsum₁ : Summable fun k : ℕ ↦ (1 / (k.factorial : ℝ)) *
      ∫ u : Fin k → S, |expProduct j (Finset.univ.image u) * ψ₁ (Finset.univ.image u)|
        ∂Measure.pi (fun _ : Fin k ↦ σ))
    (hint₂ : ∀ m : ℕ, Integrable
      (fun v : Fin m → S ↦ expProduct j (Finset.univ.image v) * ψ₂ (Finset.univ.image v))
      (Measure.pi fun _ : Fin m ↦ σ))
    (hsum₂ : Summable fun m : ℕ ↦ (1 / (m.factorial : ℝ)) *
      ∫ v : Fin m → S, |expProduct j (Finset.univ.image v) * ψ₂ (Finset.univ.image v)|
        ∂Measure.pi (fun _ : Fin m ↦ σ)) :
    generatingFunctional σ ψ₁ j * generatingFunctional σ ψ₂ j =
      generatingFunctional σ (ruelleMul ψ₁ ψ₂) j := by
  have hae_eq (k m : ℕ) : (fun z : (Fin k → S) × (Fin m → S) ↦
        (expProduct j (Finset.univ.image z.1) * ψ₁ (Finset.univ.image z.1)) *
          (expProduct j (Finset.univ.image z.2) * ψ₂ (Finset.univ.image z.2))) =ᵐ[
        (Measure.pi fun _ : Fin k ↦ σ).prod (Measure.pi fun _ : Fin m ↦ σ)]
      fun z ↦ expProduct j (Finset.univ.image z.1 ∪ Finset.univ.image z.2) *
        (ψ₁ (Finset.univ.image z.1) * ψ₂ (Finset.univ.image z.2)) :=
    (ae_disjoint_prod_image_univ σ k m).mono fun z hz ↦ by
      dsimp only; rw [expProduct_union_of_disjoint j hz]; ring
  refine generatingFunctional_mul σ ψ₁ ψ₂ j
    (fun k m ↦ ((hint₁ k).mul_prod (hint₂ m)).congr (hae_eq k m)) ?_
  let a₁ (k : ℕ) : ℝ := (1 / (k.factorial : ℝ)) *
    ∫ u : Fin k → S, |expProduct j (Finset.univ.image u) * ψ₁ (Finset.univ.image u)|
      ∂Measure.pi (fun _ : Fin k ↦ σ)
  let a₂ (m : ℕ) : ℝ := (1 / (m.factorial : ℝ)) *
    ∫ v : Fin m → S, |expProduct j (Finset.univ.image v) * ψ₂ (Finset.univ.image v)|
      ∂Measure.pi (fun _ : Fin m ↦ σ)
  have hprod_sum : Summable fun p : ℕ × ℕ ↦ a₁ p.1 * a₂ p.2 :=
    summable_mul_of_summable_norm (f := a₁) (g := a₂)
      (by convert hsum₁ using 1; ext k; exact Real.norm_of_nonneg
            (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ abs_nonneg _)))
      (by convert hsum₂ using 1; ext m; exact Real.norm_of_nonneg
            (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ abs_nonneg _)))
  convert hprod_sum using 1; ext ⟨k, m⟩; dsimp only [a₁, a₂]
  have habs_ae : (fun z : (Fin k → S) × (Fin m → S) ↦
        |expProduct j (Finset.univ.image z.1 ∪ Finset.univ.image z.2) *
          (ψ₁ (Finset.univ.image z.1) * ψ₂ (Finset.univ.image z.2))|) =ᵐ[
        (Measure.pi fun _ : Fin k ↦ σ).prod (Measure.pi fun _ : Fin m ↦ σ)]
      fun z ↦ |expProduct j (Finset.univ.image z.1) * ψ₁ (Finset.univ.image z.1)| *
        |expProduct j (Finset.univ.image z.2) * ψ₂ (Finset.univ.image z.2)| :=
    (hae_eq k m).symm.mono fun z hz ↦ by dsimp only at hz ⊢; rw [hz, abs_mul]
  rw [integral_congr_ae habs_ae, integral_prod_mul
    (fun u : Fin k → S ↦ |expProduct j (Finset.univ.image u) * ψ₁ (Finset.univ.image u)|)
    (fun v : Fin m → S ↦ |expProduct j (Finset.univ.image v) * ψ₂ (Finset.univ.image v)|)]; ring

/-! ### 6. Euclidean specialization and closed-form non-vacuity witnesses -/

/-- On `EuclideanSpace ℝ (Fin d)` with `1 ≤ d`, Lebesgue `volume` has no atoms
(`NullSingletonClass volume`). -/
theorem nullSingletonClass_euclidean_volume {d : ℕ} (hd : 1 ≤ d) :
    NullSingletonClass (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨⟨0, toLp 2 fun _ ↦ 1, fun h ↦ by
      simpa using congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, hd⟩) h⟩⟩
  infer_instance

/-- Closed-form Euclidean Lebesgue–Poisson evaluation on `EuclideanSpace ℝ (Fin d)` (`1 ≤ d`):
`lebesguePoissonIntegral volume z (expProduct ((unitCube d).indicator (fun _ ↦ c))) =
  Real.exp (z * c)`. -/
theorem lebesguePoissonIntegral_euclidean_expProduct_unitCube {d : ℕ}
    [DecidableEq (EuclideanSpace ℝ (Fin d))] (hd : 1 ≤ d) (z c : ℝ) :
    lebesguePoissonIntegral (volume : Measure (EuclideanSpace ℝ (Fin d))) z
        (expProduct ((unitCube d).indicator fun _ ↦ c)) = Real.exp (z * c) := by
  have := nullSingletonClass_euclidean_volume hd
  rw [lebesguePoissonIntegral_expProduct volume z]; congr 2
  rw [integral_indicator (measurableSet_unitCube d), setIntegral_const, measureReal_def,
    volume_unitCube d, ENNReal.toReal_one, smul_eq_mul, one_mul]

/-- Explicit Euclidean non-vacuity and closed-form verification of `generatingFunctional_mul` on
`EuclideanSpace ℝ (Fin d)` (`1 ≤ d`) with `σ = volume`, `j = 1_{[0, 1]^d}`, `ψ₁(γ) = c₁^{|γ|}`,
and `ψ₂(γ) = c₂^{|γ|}`, evaluating both sides to `Real.exp (c₁ + c₂)`. -/
theorem generatingFunctional_mul_euclidean_unitCube {d : ℕ}
    [DecidableEq (EuclideanSpace ℝ (Fin d))] (hd : 1 ≤ d) (c₁ c₂ : ℝ) :
    let j : EuclideanSpace ℝ (Fin d) → ℝ := (unitCube d).indicator fun _ ↦ 1
    let ψ₁ : Finset (EuclideanSpace ℝ (Fin d)) → ℝ := fun γ ↦ c₁ ^ γ.card
    let ψ₂ : Finset (EuclideanSpace ℝ (Fin d)) → ℝ := fun γ ↦ c₂ ^ γ.card
    generatingFunctional volume ψ₁ j * generatingFunctional volume ψ₂ j =
        generatingFunctional volume (ruelleMul ψ₁ ψ₂) j ∧
      generatingFunctional volume (ruelleMul ψ₁ ψ₂) j = Real.exp (c₁ + c₂) := by
  have := nullSingletonClass_euclidean_volume hd
  intro j ψ₁ ψ₂
  have hj_int (c : ℝ) :
      Integrable ((unitCube d).indicator fun _ : EuclideanSpace ℝ (Fin d) ↦ c)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (integrable_indicator_iff (measurableSet_unitCube d)).mpr
      (integrableOn_const (by rw [volume_unitCube]; exact ENNReal.one_ne_top))
  have hprod_eq (c : ℝ) (γ : Finset (EuclideanSpace ℝ (Fin d))) :
      expProduct j γ * c ^ γ.card = expProduct ((unitCube d).indicator fun _ ↦ c) γ := by
    rw [← expProduct_const c γ, ← expProduct_mul, expProduct_def, expProduct_def]
    refine Finset.prod_congr rfl fun x _ ↦ ?_; by_cases hx : x ∈ unitCube d <;> simp [j, hx]
  have hsec_int (c : ℝ) (k : ℕ) : Integrable (fun u : Fin k → EuclideanSpace ℝ (Fin d) ↦
      expProduct j (Finset.univ.image u) * c ^ (Finset.univ.image u).card)
      (Measure.pi fun _ : Fin k ↦ volume) := by
    simp_rw [hprod_eq c]
    exact (Integrable.fintype_prod fun _ : Fin k ↦ hj_int c).congr
      ((ae_injective_pi volume k).mono fun u hu ↦ by
        dsimp only; rw [expProduct_def, Finset.prod_image fun a _ b _ hab ↦ hu hab])
  have hsec_sum (c : ℝ) : Summable fun k : ℕ ↦ (1 / (k.factorial : ℝ)) *
      ∫ u : Fin k → EuclideanSpace ℝ (Fin d),
        |expProduct j (Finset.univ.image u) * c ^ (Finset.univ.image u).card|
        ∂Measure.pi (fun _ : Fin k ↦ volume) := by
    have heq (k : ℕ) : (1 / (k.factorial : ℝ)) *
        ∫ u : Fin k → EuclideanSpace ℝ (Fin d),
          |expProduct j (Finset.univ.image u) * c ^ (Finset.univ.image u).card|
          ∂Measure.pi (fun _ : Fin k ↦ volume) = |c| ^ k / (k.factorial : ℝ) := by
      have hae : (fun u : Fin k → EuclideanSpace ℝ (Fin d) ↦
          |expProduct j (Finset.univ.image u) * c ^ (Finset.univ.image u).card|) =ᵐ[
          Measure.pi fun _ : Fin k ↦ volume] fun u : Fin k → EuclideanSpace ℝ (Fin d) ↦
            ∏ i : Fin k, (unitCube d).indicator (fun _ ↦ |c|) (u i) :=
        (ae_injective_pi volume k).mono fun u hu ↦ by
          dsimp only; rw [hprod_eq c, expProduct_def, Finset.abs_prod,
            Finset.prod_image fun a _ b _ hab ↦ hu hab]
          refine Finset.prod_congr rfl fun i _ ↦ ?_; by_cases hx : u i ∈ unitCube d <;> simp [hx]
      rw [integral_congr_ae hae, integral_fintype_prod_eq_pow, Fintype.card_fin,
        integral_indicator (measurableSet_unitCube d), setIntegral_const, measureReal_def,
        volume_unitCube d, ENNReal.toReal_one, smul_eq_mul, one_mul]; ring
    simp_rw [heq]; exact Real.summable_pow_div_factorial |c|
  have hmul := generatingFunctional_mul_of_integrable volume ψ₁ ψ₂ j
    (hsec_int c₁) (hsec_sum c₁) (hsec_int c₂) (hsec_sum c₂)
  refine ⟨hmul, ?_⟩
  rw [← hmul, generatingFunctional_def, generatingFunctional_def,
    lebesguePoissonIntegral_congr fun γ ↦ hprod_eq c₁ γ,
    lebesguePoissonIntegral_congr fun γ ↦ hprod_eq c₂ γ,
    lebesguePoissonIntegral_euclidean_expProduct_unitCube hd 1 c₁,
    lebesguePoissonIntegral_euclidean_expProduct_unitCube hd 1 c₂, one_mul, one_mul, ← Real.exp_add]

end Papers.arxiv_2205_07095
