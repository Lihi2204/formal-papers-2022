module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. A. R. Horsley, "Tutorial: Topology,
   waves, and the refractive index", arXiv:2202.08643 (v1), https://arxiv.org/abs/2202.08643,
   DOI: https://doi.org/10.1007/s10773-023-05368-y. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2202_08643.Defs
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Four-Dimensional Box Boundary Fluxes, Iterated Integrals, and Divergence Theorem

Formalization of the four-dimensional box boundary fluxes (`boxFace0`–`boxFace3`, `boxFlux4D`),
dominated-convergence and splitting lemmas for iterated interval integrals, and the 4D
Fundamental-Theorem-of-Calculus divergence theorem (`boxFlux4D_eq_zero_of_div_eq_zero`) from
Section VI of S. A. R. Horsley, *Tutorial: Topology, waves,
and the refractive index* (`arXiv:2202.08643v1`), under standard Lean axioms.

## Main declarations

* `boxFace0`, `boxFace1`, `boxFace2`, `boxFace3`, `boxFlux4D` (with `*_apply` unfolding lemmas).
* `continuousOn_intervalIntegral_box`, `integrableOn_uIoc_prod`, `integral3_sub`,
  `integral3_split1`, `integral3_split2`, `integral3_split3`, `integral3_split2_1`,
  `integral3_split2_2`, `integral3_split2_3`.
* `boxFlux4D_eq_zero_of_div_eq_zero`.

## Source correspondence

Corresponds to `topology-book.tex` (`arXiv:2202.08643v1`),
Section VI:
* , :
  `boxFace0`, `boxFace1`, `boxFace2`, `boxFace3`, `boxFlux4D`,
  `boxFlux4D_eq_zero_of_div_eq_zero`.
-/

public section

namespace Papers.arxiv_2202_08643

open MeasureTheory Filter

/-! ### Four-Dimensional Box Boundary Fluxes and Iterated Integral Helpers -/

/-- Outward coordinate-$0$ ($\lambda$) flux across the faces $x_0 = b_0$ and $x_0 = a_0$. -/
noncomputable def boxFace0 (J : Fin 4 → Vec4R → ℝ) (a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) : ℝ :=
  (∫ x₁ in a₁..b₁, ∫ x₂ in a₂..b₂, ∫ x₃ in a₃..b₃, J 0 ![b₀, x₁, x₂, x₃]) -
    (∫ x₁ in a₁..b₁, ∫ x₂ in a₂..b₂, ∫ x₃ in a₃..b₃, J 0 ![a₀, x₁, x₂, x₃])

lemma boxFace0_apply (J : Fin 4 → Vec4R → ℝ) (a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) :
    boxFace0 J a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ =
      (∫ x₁ in a₁..b₁, ∫ x₂ in a₂..b₂, ∫ x₃ in a₃..b₃, J 0 ![b₀, x₁, x₂, x₃]) -
        (∫ x₁ in a₁..b₁, ∫ x₂ in a₂..b₂, ∫ x₃ in a₃..b₃, J 0 ![a₀, x₁, x₂, x₃]) := by
  rfl

/-- Outward coordinate-$1$ ($X$) flux across the faces $x_1 = b_1$ and $x_1 = a_1$. -/
noncomputable def boxFace1 (J : Fin 4 → Vec4R → ℝ) (a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) : ℝ :=
  (∫ x₀ in a₀..b₀, ∫ x₂ in a₂..b₂, ∫ x₃ in a₃..b₃, J 1 ![x₀, b₁, x₂, x₃]) -
    (∫ x₀ in a₀..b₀, ∫ x₂ in a₂..b₂, ∫ x₃ in a₃..b₃, J 1 ![x₀, a₁, x₂, x₃])

lemma boxFace1_apply (J : Fin 4 → Vec4R → ℝ) (a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) :
    boxFace1 J a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ =
      (∫ x₀ in a₀..b₀, ∫ x₂ in a₂..b₂, ∫ x₃ in a₃..b₃, J 1 ![x₀, b₁, x₂, x₃]) -
        (∫ x₀ in a₀..b₀, ∫ x₂ in a₂..b₂, ∫ x₃ in a₃..b₃, J 1 ![x₀, a₁, x₂, x₃]) := by
  rfl

/-- Outward coordinate-$2$ ($k_x$) flux across the faces $x_2 = b_2$ and $x_2 = a_2$. -/
noncomputable def boxFace2 (J : Fin 4 → Vec4R → ℝ) (a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) : ℝ :=
  (∫ x₀ in a₀..b₀, ∫ x₁ in a₁..b₁, ∫ x₃ in a₃..b₃, J 2 ![x₀, x₁, b₂, x₃]) -
    (∫ x₀ in a₀..b₀, ∫ x₁ in a₁..b₁, ∫ x₃ in a₃..b₃, J 2 ![x₀, x₁, a₂, x₃])

lemma boxFace2_apply (J : Fin 4 → Vec4R → ℝ) (a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) :
    boxFace2 J a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ =
      (∫ x₀ in a₀..b₀, ∫ x₁ in a₁..b₁, ∫ x₃ in a₃..b₃, J 2 ![x₀, x₁, b₂, x₃]) -
        (∫ x₀ in a₀..b₀, ∫ x₁ in a₁..b₁, ∫ x₃ in a₃..b₃, J 2 ![x₀, x₁, a₂, x₃]) := by
  rfl

/-- Outward coordinate-$3$ ($k$) flux across the faces $x_3 = b_3$ and $x_3 = a_3$. -/
noncomputable def boxFace3 (J : Fin 4 → Vec4R → ℝ) (a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) : ℝ :=
  (∫ x₀ in a₀..b₀, ∫ x₁ in a₁..b₁, ∫ x₂ in a₂..b₂, J 3 ![x₀, x₁, x₂, b₃]) -
    (∫ x₀ in a₀..b₀, ∫ x₁ in a₁..b₁, ∫ x₂ in a₂..b₂, J 3 ![x₀, x₁, x₂, a₃])

lemma boxFace3_apply (J : Fin 4 → Vec4R → ℝ) (a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) :
    boxFace3 J a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ =
      (∫ x₀ in a₀..b₀, ∫ x₁ in a₁..b₁, ∫ x₂ in a₂..b₂, J 3 ![x₀, x₁, x₂, b₃]) -
        (∫ x₀ in a₀..b₀, ∫ x₁ in a₁..b₁, ∫ x₂ in a₂..b₂, J 3 ![x₀, x₁, x₂, a₃]) := by
  rfl

/-- Total outward boundary flux of a $4$-vector field `J` over
$[a_0, b_0] \times [a_1, b_1] \times [a_2, b_2] \times [a_3, b_3]$. -/
noncomputable def boxFlux4D (J : Fin 4 → Vec4R → ℝ) (a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) : ℝ :=
  boxFace0 J a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ + boxFace1 J a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ +
    boxFace2 J a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ + boxFace3 J a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃

lemma boxFlux4D_apply (J : Fin 4 → Vec4R → ℝ) (a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) :
    boxFlux4D J a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ =
      boxFace0 J a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ + boxFace1 J a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ +
        boxFace2 J a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ + boxFace3 J a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ := by
  rfl

lemma continuousOn_intervalIntegral_box {α : Type*} [TopologicalSpace α]
    [FirstCountableTopology α] {K : Set α} (hK : IsCompact K) {a b : ℝ} {f : α → ℝ → ℝ}
    (hf : ContinuousOn (fun p : α × ℝ ↦ f p.1 p.2) (K ×ˢ Set.uIcc a b)) :
    ContinuousOn (fun x ↦ ∫ t in a..b, f x t) K := by
  obtain ⟨C, hC⟩ := (hK.prod isCompact_uIcc).exists_bound_of_continuousOn hf
  intro x₀ hx₀
  refine intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ ↦ C) ?_ ?_
    intervalIntegrable_const ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hf.comp ((continuous_const (y := x)).prodMk continuous_id).continuousOn
      fun t ht ↦ ⟨hx, Set.uIoc_subset_uIcc ht⟩).aestronglyMeasurable measurableSet_uIoc
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact Filter.Eventually.of_forall fun t ht ↦ hC (x, t) ⟨hx, Set.uIoc_subset_uIcc ht⟩
  · refine Filter.Eventually.of_forall fun t ht ↦ ?_
    have hf' : ContinuousWithinAt (fun p : α × ℝ ↦ f p.1 p.2) (K ×ˢ Set.uIcc a b)
        ((fun y : α ↦ (y, t)) x₀) := hf (x₀, t) ⟨hx₀, Set.uIoc_subset_uIcc ht⟩
    have hg : ContinuousWithinAt (fun y : α ↦ (y, t)) K x₀ :=
      continuousWithinAt_id.prodMk continuousWithinAt_const
    exact ContinuousWithinAt.comp (f := fun y : α ↦ (y, t)) hf' hg
      fun y hy ↦ ⟨hy, Set.uIoc_subset_uIcc ht⟩

lemma integrableOn_uIoc_prod {a b c d : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Set.uIcc a b ×ˢ Set.uIcc c d)) :
    IntegrableOn (Function.uncurry f) (Set.uIoc a b ×ˢ Set.uIoc c d) :=
  (hf.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)

private lemma continuousOn_box_outer2 {a b c d e f : ℝ} {g : ℝ → ℝ → ℝ → ℝ}
    (h : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ g p.1.1 p.1.2 p.2)
      ((Set.uIcc a b ×ˢ Set.uIcc c d) ×ˢ Set.uIcc e f)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ z in e..f, g p.1 p.2 z)
      (Set.uIcc a b ×ˢ Set.uIcc c d) :=
  continuousOn_intervalIntegral_box (isCompact_uIcc.prod isCompact_uIcc) h

private lemma intervalIntegrable_box_inner3 {a b c d e f : ℝ} {g : ℝ → ℝ → ℝ → ℝ}
    (h : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ g p.1.1 p.1.2 p.2)
      ((Set.uIcc a b ×ˢ Set.uIcc c d) ×ˢ Set.uIcc e f))
    {x y : ℝ} (hx : x ∈ Set.uIcc a b) (hy : y ∈ Set.uIcc c d) :
    IntervalIntegrable (fun z ↦ g x y z) volume e f := by
  have hc : ContinuousOn (fun z ↦ g x y z) (Set.uIcc e f) :=
    h.comp ((continuous_const (y := (x, y))).prodMk continuous_id).continuousOn
      fun z hz ↦ ⟨⟨hx, hy⟩, hz⟩
  exact hc.intervalIntegrable

private lemma intervalIntegrable_box_mid {a b c d e f : ℝ} {g : ℝ → ℝ → ℝ → ℝ}
    (h : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ g p.1.1 p.1.2 p.2)
      ((Set.uIcc a b ×ˢ Set.uIcc c d) ×ˢ Set.uIcc e f))
    {x : ℝ} (hx : x ∈ Set.uIcc a b) :
    IntervalIntegrable (fun y ↦ ∫ z in e..f, g x y z) volume c d := by
  have hc : ContinuousOn (fun y ↦ ∫ z in e..f, g x y z) (Set.uIcc c d) :=
    (continuousOn_box_outer2 h).comp
      ((continuous_const (y := x)).prodMk continuous_id).continuousOn fun y hy ↦ ⟨hx, hy⟩
  exact hc.intervalIntegrable

private lemma intervalIntegrable_box_outer1 {a b c d e f : ℝ} {g : ℝ → ℝ → ℝ → ℝ}
    (h : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ g p.1.1 p.1.2 p.2)
      ((Set.uIcc a b ×ˢ Set.uIcc c d) ×ˢ Set.uIcc e f)) :
    IntervalIntegrable (fun x ↦ ∫ y in c..d, ∫ z in e..f, g x y z) volume a b :=
  (continuousOn_intervalIntegral_box isCompact_uIcc (continuousOn_box_outer2 h)).intervalIntegrable

lemma integral3_sub {a b c d e f : ℝ} {g h : ℝ → ℝ → ℝ → ℝ}
    (hg : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ g p.1.1 p.1.2 p.2)
      ((Set.uIcc a b ×ˢ Set.uIcc c d) ×ˢ Set.uIcc e f))
    (hh : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ h p.1.1 p.1.2 p.2)
      ((Set.uIcc a b ×ˢ Set.uIcc c d) ×ˢ Set.uIcc e f)) :
    (∫ x in a..b, ∫ y in c..d, ∫ z in e..f, g x y z) -
      (∫ x in a..b, ∫ y in c..d, ∫ z in e..f, h x y z) =
    ∫ x in a..b, ∫ y in c..d, ∫ z in e..f, g x y z - h x y z := by
  rw [← intervalIntegral.integral_sub
    (intervalIntegrable_box_outer1 hg) (intervalIntegrable_box_outer1 hh)]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [← intervalIntegral.integral_sub
    (intervalIntegrable_box_mid hg hx) (intervalIntegrable_box_mid hh hx)]
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  exact (intervalIntegral.integral_sub
    (intervalIntegrable_box_inner3 hg hx hy)
    (intervalIntegrable_box_inner3 hh hx hy)).symm

lemma integral3_split1 {a m b c d e f : ℝ} {g : ℝ → ℝ → ℝ → ℝ}
    (h1 : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ g p.1.1 p.1.2 p.2)
      ((Set.uIcc a m ×ˢ Set.uIcc c d) ×ˢ Set.uIcc e f))
    (h2 : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ g p.1.1 p.1.2 p.2)
      ((Set.uIcc m b ×ˢ Set.uIcc c d) ×ˢ Set.uIcc e f)) :
    (∫ x in a..b, ∫ y in c..d, ∫ z in e..f, g x y z) =
      (∫ x in a..m, ∫ y in c..d, ∫ z in e..f, g x y z) +
      (∫ x in m..b, ∫ y in c..d, ∫ z in e..f, g x y z) :=
  (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_box_outer1 h1) (intervalIntegrable_box_outer1 h2)).symm

lemma integral3_split2 {a b c m d e f : ℝ} {g : ℝ → ℝ → ℝ → ℝ}
    (h1 : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ g p.1.1 p.1.2 p.2)
      ((Set.uIcc a b ×ˢ Set.uIcc c m) ×ˢ Set.uIcc e f))
    (h2 : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ g p.1.1 p.1.2 p.2)
      ((Set.uIcc a b ×ˢ Set.uIcc m d) ×ˢ Set.uIcc e f)) :
    (∫ x in a..b, ∫ y in c..d, ∫ z in e..f, g x y z) =
      (∫ x in a..b, ∫ y in c..m, ∫ z in e..f, g x y z) +
      (∫ x in a..b, ∫ y in m..d, ∫ z in e..f, g x y z) := by
  rw [intervalIntegral.integral_congr fun x hx ↦
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_box_mid h1 hx) (intervalIntegrable_box_mid h2 hx)).symm]
  exact intervalIntegral.integral_add
    (intervalIntegrable_box_outer1 h1) (intervalIntegrable_box_outer1 h2)

lemma integral3_split3 {a b c d e m f : ℝ} {g : ℝ → ℝ → ℝ → ℝ}
    (h1 : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ g p.1.1 p.1.2 p.2)
      ((Set.uIcc a b ×ˢ Set.uIcc c d) ×ˢ Set.uIcc e m))
    (h2 : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ g p.1.1 p.1.2 p.2)
      ((Set.uIcc a b ×ˢ Set.uIcc c d) ×ˢ Set.uIcc m f)) :
    (∫ x in a..b, ∫ y in c..d, ∫ z in e..f, g x y z) =
      (∫ x in a..b, ∫ y in c..d, ∫ z in e..m, g x y z) +
      (∫ x in a..b, ∫ y in c..d, ∫ z in m..f, g x y z) := by
  rw [intervalIntegral.integral_congr fun x hx ↦ intervalIntegral.integral_congr fun y hy ↦
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_box_inner3 h1 hx hy) (intervalIntegrable_box_inner3 h2 hx hy)).symm]
  rw [intervalIntegral.integral_congr fun x hx ↦
    intervalIntegral.integral_add
      (intervalIntegrable_box_mid h1 hx) (intervalIntegrable_box_mid h2 hx)]
  exact intervalIntegral.integral_add
    (intervalIntegrable_box_outer1 h1) (intervalIntegrable_box_outer1 h2)

lemma integral3_split2_1 {a m₁ m₂ b c d e f : ℝ} {g : ℝ → ℝ → ℝ → ℝ}
    (h1 : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ g p.1.1 p.1.2 p.2)
      ((Set.uIcc a m₁ ×ˢ Set.uIcc c d) ×ˢ Set.uIcc e f))
    (h2 : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ g p.1.1 p.1.2 p.2)
      ((Set.uIcc m₁ m₂ ×ˢ Set.uIcc c d) ×ˢ Set.uIcc e f))
    (h3 : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ g p.1.1 p.1.2 p.2)
      ((Set.uIcc m₂ b ×ˢ Set.uIcc c d) ×ˢ Set.uIcc e f)) :
    (∫ x in a..b, ∫ y in c..d, ∫ z in e..f, g x y z) =
      (∫ x in a..m₁, ∫ y in c..d, ∫ z in e..f, g x y z) +
      (∫ x in m₁..m₂, ∫ y in c..d, ∫ z in e..f, g x y z) +
      (∫ x in m₂..b, ∫ y in c..d, ∫ z in e..f, g x y z) := by
  have i1 := intervalIntegrable_box_outer1 h1
  have i2 := intervalIntegrable_box_outer1 h2
  have i3 := intervalIntegrable_box_outer1 h3
  rw [intervalIntegral.integral_add_adjacent_intervals i1 i2,
    intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3]

lemma integral3_split2_2 {a b c m₁ m₂ d e f : ℝ} {g : ℝ → ℝ → ℝ → ℝ}
    (h1 : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ g p.1.1 p.1.2 p.2)
      ((Set.uIcc a b ×ˢ Set.uIcc c m₁) ×ˢ Set.uIcc e f))
    (h2 : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ g p.1.1 p.1.2 p.2)
      ((Set.uIcc a b ×ˢ Set.uIcc m₁ m₂) ×ˢ Set.uIcc e f))
    (h3 : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ g p.1.1 p.1.2 p.2)
      ((Set.uIcc a b ×ˢ Set.uIcc m₂ d) ×ˢ Set.uIcc e f)) :
    (∫ x in a..b, ∫ y in c..d, ∫ z in e..f, g x y z) =
      (∫ x in a..b, ∫ y in c..m₁, ∫ z in e..f, g x y z) +
      (∫ x in a..b, ∫ y in m₁..m₂, ∫ z in e..f, g x y z) +
      (∫ x in a..b, ∫ y in m₂..d, ∫ z in e..f, g x y z) := by
  have hinner : ∀ x ∈ Set.uIcc a b,
      (∫ y in c..d, ∫ z in e..f, g x y z) =
        (∫ y in c..m₁, ∫ z in e..f, g x y z) +
        (∫ y in m₁..m₂, ∫ z in e..f, g x y z) +
        (∫ y in m₂..d, ∫ z in e..f, g x y z) := fun x hx ↦ by
    have s1 := intervalIntegrable_box_mid h1 hx
    have s2 := intervalIntegrable_box_mid h2 hx
    have s3 := intervalIntegrable_box_mid h3 hx
    rw [intervalIntegral.integral_add_adjacent_intervals s1 s2,
      intervalIntegral.integral_add_adjacent_intervals (s1.trans s2) s3]
  have h1' := intervalIntegrable_box_outer1 h1
  have h2' := intervalIntegrable_box_outer1 h2
  have h3' := intervalIntegrable_box_outer1 h3
  rw [intervalIntegral.integral_congr hinner,
    intervalIntegral.integral_add (h1'.add h2') h3',
    intervalIntegral.integral_add h1' h2']

lemma integral3_split2_3 {a b c d e m₁ m₂ f : ℝ} {g : ℝ → ℝ → ℝ → ℝ}
    (h1 : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ g p.1.1 p.1.2 p.2)
      ((Set.uIcc a b ×ˢ Set.uIcc c d) ×ˢ Set.uIcc e m₁))
    (h2 : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ g p.1.1 p.1.2 p.2)
      ((Set.uIcc a b ×ˢ Set.uIcc c d) ×ˢ Set.uIcc m₁ m₂))
    (h3 : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ g p.1.1 p.1.2 p.2)
      ((Set.uIcc a b ×ˢ Set.uIcc c d) ×ˢ Set.uIcc m₂ f)) :
    (∫ x in a..b, ∫ y in c..d, ∫ z in e..f, g x y z) =
      (∫ x in a..b, ∫ y in c..d, ∫ z in e..m₁, g x y z) +
      (∫ x in a..b, ∫ y in c..d, ∫ z in m₁..m₂, g x y z) +
      (∫ x in a..b, ∫ y in c..d, ∫ z in m₂..f, g x y z) := by
  have hinner : ∀ x ∈ Set.uIcc a b, ∀ y ∈ Set.uIcc c d,
      (∫ z in e..f, g x y z) =
        (∫ z in e..m₁, g x y z) + (∫ z in m₁..m₂, g x y z) + (∫ z in m₂..f, g x y z) :=
    fun x hx y hy ↦ by
      have s1 := intervalIntegrable_box_inner3 h1 hx hy
      have s2 := intervalIntegrable_box_inner3 h2 hx hy
      have s3 := intervalIntegrable_box_inner3 h3 hx hy
      rw [intervalIntegral.integral_add_adjacent_intervals s1 s2,
        intervalIntegral.integral_add_adjacent_intervals (s1.trans s2) s3]
  have hmid : ∀ x ∈ Set.uIcc a b,
      (∫ y in c..d, ∫ z in e..f, g x y z) =
        (∫ y in c..d, ∫ z in e..m₁, g x y z) +
        (∫ y in c..d, ∫ z in m₁..m₂, g x y z) +
        (∫ y in c..d, ∫ z in m₂..f, g x y z) := fun x hx ↦ by
    have m1 := intervalIntegrable_box_mid h1 hx
    have m2 := intervalIntegrable_box_mid h2 hx
    have m3 := intervalIntegrable_box_mid h3 hx
    rw [intervalIntegral.integral_congr fun y hy ↦ hinner x hx y hy,
      intervalIntegral.integral_add (m1.add m2) m3,
      intervalIntegral.integral_add m1 m2]
  have o1 := intervalIntegrable_box_outer1 h1
  have o2 := intervalIntegrable_box_outer1 h2
  have o3 := intervalIntegrable_box_outer1 h3
  rw [intervalIntegral.integral_congr hmid,
    intervalIntegral.integral_add (o1.add o2) o3,
    intervalIntegral.integral_add o1 o2]

/-! ### Four-Dimensional Box Divergence Theorem -/

private lemma boxFlux_line_ftc {J : Vec4R → ℝ} {B : Set Vec4R} {i : Fin 4}
    (hJ : ∀ x ∈ B, ContDiffAt ℝ 1 J x) (hc : ContinuousOn (coordDeriv i J) B)
    (x : Vec4R) (a b : ℝ) (hu : ∀ t ∈ Set.uIcc a b, Function.update x i t ∈ B) :
    (∫ t in a..b, coordDeriv i J (Function.update x i t)) =
      J (Function.update x i b) - J (Function.update x i a) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t ↦ J (Function.update x i t))
      (f' := fun t ↦ coordDeriv i J (Function.update x i t)) (fun t ht ↦ ?_) ?_
  · have htB := hu t ht
    have hline : HasDerivAt (fun s : ℝ ↦ Function.update x i t + (s - t) • stdBasis i)
        (stdBasis i) t := by
      simpa using ((hasDerivAt_id t).sub_const t).smul_const (stdBasis i) |>.const_add
        (Function.update x i t)
    have hupd : ∀ s : ℝ, Function.update x i s =
        Function.update x i t + (s - t) • stdBasis i := fun s ↦ by
      ext j; by_cases hij : j = i <;> simp [stdBasis_apply, hij]
    have hfn : (fun s : ℝ ↦ J (Function.update x i s)) =
        fun s ↦ J (Function.update x i t + (s - t) • stdBasis i) :=
      funext fun s ↦ congrArg J (hupd s)
    rw [hfn, coordDeriv_apply]
    change HasDerivAt (fun s ↦ J (Function.update x i t + (s - t) • stdBasis i))
      (fderiv ℝ J (Function.update x i t) (stdBasis i)) t
    have hfd : HasFDerivAt J (fderiv ℝ J (Function.update x i t))
        (Function.update x i t + (t - t) • stdBasis i) := by
      simpa using (hJ _ htB).differentiableAt one_ne_zero |>.hasFDerivAt
    exact hfd.comp_hasDerivAt t hline
  · exact (hc.comp (continuous_const.update i continuous_id).continuousOn
      fun t ht ↦ hu t ht).intervalIntegrable

private lemma boxFace0_eq_integral4 (J : Fin 4 → Vec4R → ℝ) (a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ)
    (hJ : ∀ x : Vec4R, x 0 ∈ Set.uIcc a₀ b₀ → x 1 ∈ Set.uIcc a₁ b₁ →
      x 2 ∈ Set.uIcc a₂ b₂ → x 3 ∈ Set.uIcc a₃ b₃ → ContDiffAt ℝ 1 (J 0) x)
    (hc4 : ContinuousOn
      (fun p : ((ℝ × ℝ) × ℝ) × ℝ ↦ coordDeriv 0 (J 0) ![p.1.1.1, p.1.1.2, p.1.2, p.2])
      (((Set.uIcc a₀ b₀ ×ˢ Set.uIcc a₁ b₁) ×ˢ Set.uIcc a₂ b₂) ×ˢ Set.uIcc a₃ b₃))
    (hftc : ∀ x : Vec4R, (∀ t ∈ Set.uIcc a₀ b₀,
        Function.update x 0 t 0 ∈ Set.uIcc a₀ b₀ ∧
        Function.update x 0 t 1 ∈ Set.uIcc a₁ b₁ ∧
        Function.update x 0 t 2 ∈ Set.uIcc a₂ b₂ ∧
        Function.update x 0 t 3 ∈ Set.uIcc a₃ b₃) →
      (∫ t in a₀..b₀, coordDeriv 0 (J 0) (Function.update x 0 t)) =
        J 0 (Function.update x 0 b₀) - J 0 (Function.update x 0 a₀)) :
    boxFace0 J a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ =
      ∫ x₀ in a₀..b₀, ∫ x₁ in a₁..b₁, ∫ x₂ in a₂..b₂, ∫ x₃ in a₃..b₃,
        coordDeriv 0 (J 0) ![x₀, x₁, x₂, x₃] := by
  have hK012 : IsCompact ((Set.uIcc a₀ b₀ ×ˢ Set.uIcc a₁ b₁) ×ˢ Set.uIcc a₂ b₂) :=
    (isCompact_uIcc.prod isCompact_uIcc).prod isCompact_uIcc
  have hI3 : ContinuousOn
      (fun p : (ℝ × ℝ) × ℝ ↦ ∫ x₃ in a₃..b₃, coordDeriv 0 (J 0) ![p.1.1, p.1.2, p.2, x₃])
      ((Set.uIcc a₀ b₀ ×ˢ Set.uIcc a₁ b₁) ×ˢ Set.uIcc a₂ b₂) :=
    continuousOn_intervalIntegral_box hK012 hc4
  have hI23 : ContinuousOn
      (fun p : ℝ × ℝ ↦ ∫ x₂ in a₂..b₂, ∫ x₃ in a₃..b₃, coordDeriv 0 (J 0) ![p.1, p.2, x₂, x₃])
      (Set.uIcc a₀ b₀ ×ˢ Set.uIcc a₁ b₁) :=
    continuousOn_intervalIntegral_box (isCompact_uIcc.prod isCompact_uIcc) hI3
  have hs1 : ∀ p ∈ Set.uIcc a₁ b₁ ×ˢ Set.uIcc a₂ b₂,
      (∫ x₃ in a₃..b₃, J 0 ![b₀, p.1, p.2, x₃] - J 0 ![a₀, p.1, p.2, x₃]) =
        ∫ x₀ in a₀..b₀, ∫ x₃ in a₃..b₃, coordDeriv 0 (J 0) ![x₀, p.1, p.2, x₃] :=
    fun p hp ↦ by
      rw [intervalIntegral.integral_congr fun x₃ h3 ↦ by
        have hupd : ∀ t, Function.update ![0, p.1, p.2, x₃] 0 t = ![t, p.1, p.2, x₃] :=
          fun t ↦ by ext m; fin_cases m <;> rfl
        have hf := hftc ![0, p.1, p.2, x₃] fun t ht ↦ by
          rw [hupd t]; exact ⟨ht, hp.1, hp.2, h3⟩
        simpa only [hupd] using hf.symm,
        intervalIntegral_intervalIntegral_swap]
      have hmap : ContinuousOn (fun q : ℝ × ℝ ↦ (((q.2, p.1), p.2), q.1))
          (Set.uIcc a₃ b₃ ×ˢ Set.uIcc a₀ b₀) :=
        (((continuous_snd.prodMk continuous_const).prodMk continuous_const).prodMk
          continuous_fst).continuousOn
      exact integrableOn_uIoc_prod
        (f := fun x₃ x₀ ↦ coordDeriv 0 (J 0) ![x₀, p.1, p.2, x₃])
        (hc4.comp hmap fun q hq ↦ ⟨⟨⟨hq.2, hp.1⟩, hp.2⟩, hq.1⟩)
  have hs2 : ∀ x₁ ∈ Set.uIcc a₁ b₁,
      (∫ x₂ in a₂..b₂, ∫ x₃ in a₃..b₃, J 0 ![b₀, x₁, x₂, x₃] - J 0 ![a₀, x₁, x₂, x₃]) =
        ∫ x₀ in a₀..b₀, ∫ x₂ in a₂..b₂, ∫ x₃ in a₃..b₃,
          coordDeriv 0 (J 0) ![x₀, x₁, x₂, x₃] := fun x₁ h1 ↦ by
    rw [intervalIntegral.integral_congr fun x₂ h2 ↦ hs1 (x₁, x₂) ⟨h1, h2⟩,
      intervalIntegral_intervalIntegral_swap]
    have hmap : ContinuousOn (fun q : ℝ × ℝ ↦ ((q.2, x₁), q.1))
        (Set.uIcc a₂ b₂ ×ˢ Set.uIcc a₀ b₀) :=
      ((continuous_snd.prodMk continuous_const).prodMk continuous_fst).continuousOn
    exact integrableOn_uIoc_prod
      (f := fun x₂ x₀ ↦ ∫ x₃ in a₃..b₃, coordDeriv 0 (J 0) ![x₀, x₁, x₂, x₃])
      (hI3.comp hmap fun q hq ↦ ⟨⟨hq.2, h1⟩, hq.1⟩)
  have hcJ : ∀ c ∈ Set.uIcc a₀ b₀,
      ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ J 0 ![c, p.1.1, p.1.2, p.2])
        ((Set.uIcc a₁ b₁ ×ˢ Set.uIcc a₂ b₂) ×ˢ Set.uIcc a₃ b₃) := fun c hc p hp ↦ by
    have hm : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ ![c, q.1.1, q.1.2, q.2]) :=
      continuous_pi fun m ↦ by
        fin_cases m
        · exact continuous_const
        · exact continuous_fst.fst
        · exact continuous_fst.snd
        · exact continuous_snd
    exact (ContinuousAt.comp (f := fun q : (ℝ × ℝ) × ℝ ↦ ![c, q.1.1, q.1.2, q.2])
      (hJ ![c, p.1.1, p.1.2, p.2] hc hp.1.1 hp.1.2 hp.2).continuousAt
      hm.continuousAt).continuousWithinAt
  rw [boxFace0, integral3_sub (hcJ b₀ Set.right_mem_uIcc) (hcJ a₀ Set.left_mem_uIcc),
    intervalIntegral.integral_congr hs2, intervalIntegral_intervalIntegral_swap]
  exact integrableOn_uIoc_prod
    (f := fun x₁ x₀ ↦ ∫ x₂ in a₂..b₂, ∫ x₃ in a₃..b₃, coordDeriv 0 (J 0) ![x₀, x₁, x₂, x₃])
    (hI23.comp (continuous_snd.prodMk continuous_fst).continuousOn fun q hq ↦ ⟨hq.2, hq.1⟩)

private lemma boxFace1_eq_integral4 (J : Fin 4 → Vec4R → ℝ) (a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ)
    (hJ : ∀ x : Vec4R, x 0 ∈ Set.uIcc a₀ b₀ → x 1 ∈ Set.uIcc a₁ b₁ →
      x 2 ∈ Set.uIcc a₂ b₂ → x 3 ∈ Set.uIcc a₃ b₃ → ContDiffAt ℝ 1 (J 1) x)
    (hc4 : ContinuousOn
      (fun p : ((ℝ × ℝ) × ℝ) × ℝ ↦ coordDeriv 1 (J 1) ![p.1.1.1, p.1.1.2, p.1.2, p.2])
      (((Set.uIcc a₀ b₀ ×ˢ Set.uIcc a₁ b₁) ×ˢ Set.uIcc a₂ b₂) ×ˢ Set.uIcc a₃ b₃))
    (hftc : ∀ x : Vec4R, (∀ t ∈ Set.uIcc a₁ b₁,
        Function.update x 1 t 0 ∈ Set.uIcc a₀ b₀ ∧
        Function.update x 1 t 1 ∈ Set.uIcc a₁ b₁ ∧
        Function.update x 1 t 2 ∈ Set.uIcc a₂ b₂ ∧
        Function.update x 1 t 3 ∈ Set.uIcc a₃ b₃) →
      (∫ t in a₁..b₁, coordDeriv 1 (J 1) (Function.update x 1 t)) =
        J 1 (Function.update x 1 b₁) - J 1 (Function.update x 1 a₁)) :
    boxFace1 J a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ =
      ∫ x₀ in a₀..b₀, ∫ x₁ in a₁..b₁, ∫ x₂ in a₂..b₂, ∫ x₃ in a₃..b₃,
        coordDeriv 1 (J 1) ![x₀, x₁, x₂, x₃] := by
  have hI3 : ContinuousOn
      (fun p : (ℝ × ℝ) × ℝ ↦ ∫ x₃ in a₃..b₃, coordDeriv 1 (J 1) ![p.1.1, p.1.2, p.2, x₃])
      ((Set.uIcc a₀ b₀ ×ˢ Set.uIcc a₁ b₁) ×ˢ Set.uIcc a₂ b₂) :=
    continuousOn_intervalIntegral_box
      ((isCompact_uIcc.prod isCompact_uIcc).prod isCompact_uIcc) hc4
  have hs1 : ∀ p ∈ Set.uIcc a₀ b₀ ×ˢ Set.uIcc a₂ b₂,
      (∫ x₃ in a₃..b₃, J 1 ![p.1, b₁, p.2, x₃] - J 1 ![p.1, a₁, p.2, x₃]) =
        ∫ x₁ in a₁..b₁, ∫ x₃ in a₃..b₃, coordDeriv 1 (J 1) ![p.1, x₁, p.2, x₃] :=
    fun p hp ↦ by
      rw [intervalIntegral.integral_congr fun x₃ h3 ↦ by
        have hupd : ∀ t, Function.update ![p.1, 0, p.2, x₃] 1 t = ![p.1, t, p.2, x₃] :=
          fun t ↦ by ext m; fin_cases m <;> rfl
        have hf := hftc ![p.1, 0, p.2, x₃] fun t ht ↦ by
          rw [hupd t]; exact ⟨hp.1, ht, hp.2, h3⟩
        simpa only [hupd] using hf.symm,
        intervalIntegral_intervalIntegral_swap]
      have hmap : ContinuousOn (fun q : ℝ × ℝ ↦ (((p.1, q.2), p.2), q.1))
          (Set.uIcc a₃ b₃ ×ˢ Set.uIcc a₁ b₁) :=
        (((continuous_const.prodMk continuous_snd).prodMk continuous_const).prodMk
          continuous_fst).continuousOn
      exact integrableOn_uIoc_prod
        (f := fun x₃ x₁ ↦ coordDeriv 1 (J 1) ![p.1, x₁, p.2, x₃])
        (hc4.comp hmap fun q hq ↦ ⟨⟨⟨hp.1, hq.2⟩, hp.2⟩, hq.1⟩)
  have hcJ : ∀ c ∈ Set.uIcc a₁ b₁,
      ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ J 1 ![p.1.1, c, p.1.2, p.2])
        ((Set.uIcc a₀ b₀ ×ˢ Set.uIcc a₂ b₂) ×ˢ Set.uIcc a₃ b₃) := fun c hc p hp ↦ by
    have hm : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ ![q.1.1, c, q.1.2, q.2]) :=
      continuous_pi fun m ↦ by
        fin_cases m
        · exact continuous_fst.fst
        · exact continuous_const
        · exact continuous_fst.snd
        · exact continuous_snd
    exact (ContinuousAt.comp (f := fun q : (ℝ × ℝ) × ℝ ↦ ![q.1.1, c, q.1.2, q.2])
      (hJ ![p.1.1, c, p.1.2, p.2] hp.1.1 hc hp.1.2 hp.2).continuousAt
      hm.continuousAt).continuousWithinAt
  rw [boxFace1, integral3_sub (hcJ b₁ Set.right_mem_uIcc) (hcJ a₁ Set.left_mem_uIcc)]
  refine intervalIntegral.integral_congr fun x₀ h0 ↦ ?_
  rw [intervalIntegral.integral_congr fun x₂ h2 ↦ hs1 (x₀, x₂) ⟨h0, h2⟩,
    intervalIntegral_intervalIntegral_swap]
  have hmap : ContinuousOn (fun q : ℝ × ℝ ↦ ((x₀, q.2), q.1))
      (Set.uIcc a₂ b₂ ×ˢ Set.uIcc a₁ b₁) :=
    ((continuous_const.prodMk continuous_snd).prodMk continuous_fst).continuousOn
  exact integrableOn_uIoc_prod
    (f := fun x₂ x₁ ↦ ∫ x₃ in a₃..b₃, coordDeriv 1 (J 1) ![x₀, x₁, x₂, x₃])
    (hI3.comp hmap fun q hq ↦ ⟨⟨h0, hq.2⟩, hq.1⟩)

private lemma boxFace2_eq_integral4 (J : Fin 4 → Vec4R → ℝ) (a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ)
    (hJ : ∀ x : Vec4R, x 0 ∈ Set.uIcc a₀ b₀ → x 1 ∈ Set.uIcc a₁ b₁ →
      x 2 ∈ Set.uIcc a₂ b₂ → x 3 ∈ Set.uIcc a₃ b₃ → ContDiffAt ℝ 1 (J 2) x)
    (hc4 : ContinuousOn
      (fun p : ((ℝ × ℝ) × ℝ) × ℝ ↦ coordDeriv 2 (J 2) ![p.1.1.1, p.1.1.2, p.1.2, p.2])
      (((Set.uIcc a₀ b₀ ×ˢ Set.uIcc a₁ b₁) ×ˢ Set.uIcc a₂ b₂) ×ˢ Set.uIcc a₃ b₃))
    (hftc : ∀ x : Vec4R, (∀ t ∈ Set.uIcc a₂ b₂,
        Function.update x 2 t 0 ∈ Set.uIcc a₀ b₀ ∧
        Function.update x 2 t 1 ∈ Set.uIcc a₁ b₁ ∧
        Function.update x 2 t 2 ∈ Set.uIcc a₂ b₂ ∧
        Function.update x 2 t 3 ∈ Set.uIcc a₃ b₃) →
      (∫ t in a₂..b₂, coordDeriv 2 (J 2) (Function.update x 2 t)) =
        J 2 (Function.update x 2 b₂) - J 2 (Function.update x 2 a₂)) :
    boxFace2 J a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ =
      ∫ x₀ in a₀..b₀, ∫ x₁ in a₁..b₁, ∫ x₂ in a₂..b₂, ∫ x₃ in a₃..b₃,
        coordDeriv 2 (J 2) ![x₀, x₁, x₂, x₃] := by
  have hcJ : ∀ c ∈ Set.uIcc a₂ b₂,
      ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ J 2 ![p.1.1, p.1.2, c, p.2])
        ((Set.uIcc a₀ b₀ ×ˢ Set.uIcc a₁ b₁) ×ˢ Set.uIcc a₃ b₃) := fun c hc p hp ↦ by
    have hm : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ ![q.1.1, q.1.2, c, q.2]) :=
      continuous_pi fun m ↦ by
        fin_cases m
        · exact continuous_fst.fst
        · exact continuous_fst.snd
        · exact continuous_const
        · exact continuous_snd
    exact (ContinuousAt.comp (f := fun q : (ℝ × ℝ) × ℝ ↦ ![q.1.1, q.1.2, c, q.2])
      (hJ ![p.1.1, p.1.2, c, p.2] hp.1.1 hp.1.2 hc hp.2).continuousAt
      hm.continuousAt).continuousWithinAt
  rw [boxFace2, integral3_sub (hcJ b₂ Set.right_mem_uIcc) (hcJ a₂ Set.left_mem_uIcc)]
  refine intervalIntegral.integral_congr fun x₀ h0 ↦
    intervalIntegral.integral_congr fun x₁ h1 ↦ ?_
  rw [intervalIntegral.integral_congr fun x₃ h3 ↦ by
    have hupd : ∀ t, Function.update ![x₀, x₁, 0, x₃] 2 t = ![x₀, x₁, t, x₃] :=
      fun t ↦ by ext m; fin_cases m <;> rfl
    have hf := hftc ![x₀, x₁, 0, x₃] fun t ht ↦ by
      rw [hupd t]; exact ⟨h0, h1, ht, h3⟩
    simpa only [hupd] using hf.symm,
    intervalIntegral_intervalIntegral_swap]
  have hmap : ContinuousOn (fun q : ℝ × ℝ ↦ (((x₀, x₁), q.2), q.1))
      (Set.uIcc a₃ b₃ ×ˢ Set.uIcc a₂ b₂) :=
    ((continuous_const.prodMk continuous_snd).prodMk continuous_fst).continuousOn
  exact integrableOn_uIoc_prod
    (f := fun x₃ x₂ ↦ coordDeriv 2 (J 2) ![x₀, x₁, x₂, x₃])
    (hc4.comp hmap fun q hq ↦ ⟨⟨⟨h0, h1⟩, hq.2⟩, hq.1⟩)

private lemma boxFace3_eq_integral4 (J : Fin 4 → Vec4R → ℝ) (a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ)
    (hJ : ∀ x : Vec4R, x 0 ∈ Set.uIcc a₀ b₀ → x 1 ∈ Set.uIcc a₁ b₁ →
      x 2 ∈ Set.uIcc a₂ b₂ → x 3 ∈ Set.uIcc a₃ b₃ → ContDiffAt ℝ 1 (J 3) x)
    (hftc : ∀ x : Vec4R, (∀ t ∈ Set.uIcc a₃ b₃,
        Function.update x 3 t 0 ∈ Set.uIcc a₀ b₀ ∧
        Function.update x 3 t 1 ∈ Set.uIcc a₁ b₁ ∧
        Function.update x 3 t 2 ∈ Set.uIcc a₂ b₂ ∧
        Function.update x 3 t 3 ∈ Set.uIcc a₃ b₃) →
      (∫ t in a₃..b₃, coordDeriv 3 (J 3) (Function.update x 3 t)) =
        J 3 (Function.update x 3 b₃) - J 3 (Function.update x 3 a₃)) :
    boxFace3 J a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ =
      ∫ x₀ in a₀..b₀, ∫ x₁ in a₁..b₁, ∫ x₂ in a₂..b₂, ∫ x₃ in a₃..b₃,
        coordDeriv 3 (J 3) ![x₀, x₁, x₂, x₃] := by
  have hcJ : ∀ c ∈ Set.uIcc a₃ b₃,
      ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ J 3 ![p.1.1, p.1.2, p.2, c])
        ((Set.uIcc a₀ b₀ ×ˢ Set.uIcc a₁ b₁) ×ˢ Set.uIcc a₂ b₂) := fun c hc p hp ↦ by
    have hm : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ ![q.1.1, q.1.2, q.2, c]) :=
      continuous_pi fun m ↦ by
        fin_cases m <;> [exact continuous_fst.fst; exact continuous_fst.snd;
          exact continuous_snd; exact continuous_const]
    exact (ContinuousAt.comp (f := fun q : (ℝ × ℝ) × ℝ ↦ ![q.1.1, q.1.2, q.2, c])
      (hJ ![p.1.1, p.1.2, p.2, c] hp.1.1 hp.1.2 hp.2 hc).continuousAt
      hm.continuousAt).continuousWithinAt
  rw [boxFace3, integral3_sub (hcJ b₃ Set.right_mem_uIcc) (hcJ a₃ Set.left_mem_uIcc)]
  exact intervalIntegral.integral_congr fun x₀ h0 ↦ intervalIntegral.integral_congr fun x₁ h1 ↦
    intervalIntegral.integral_congr fun x₂ h2 ↦ by
      have hupd : ∀ t, Function.update ![x₀, x₁, x₂, 0] 3 t = ![x₀, x₁, x₂, t] :=
        fun t ↦ by ext m; fin_cases m <;> rfl
      have hf := hftc ![x₀, x₁, x₂, 0] fun t ht ↦ by
        rw [hupd t]; exact ⟨h0, h1, h2, ht⟩
      simpa only [hupd] using hf.symm

private lemma integral4_add {a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ} (F G : Vec4R → ℝ)
    (hF : ContinuousOn (fun p : ((ℝ × ℝ) × ℝ) × ℝ ↦ F ![p.1.1.1, p.1.1.2, p.1.2, p.2])
      (((Set.uIcc a₀ b₀ ×ˢ Set.uIcc a₁ b₁) ×ˢ Set.uIcc a₂ b₂) ×ˢ Set.uIcc a₃ b₃))
    (hG : ContinuousOn (fun p : ((ℝ × ℝ) × ℝ) × ℝ ↦ G ![p.1.1.1, p.1.1.2, p.1.2, p.2])
      (((Set.uIcc a₀ b₀ ×ˢ Set.uIcc a₁ b₁) ×ˢ Set.uIcc a₂ b₂) ×ˢ Set.uIcc a₃ b₃)) :
    (∫ x₀ in a₀..b₀, ∫ x₁ in a₁..b₁, ∫ x₂ in a₂..b₂, ∫ x₃ in a₃..b₃, F ![x₀, x₁, x₂, x₃]) +
      (∫ x₀ in a₀..b₀, ∫ x₁ in a₁..b₁, ∫ x₂ in a₂..b₂, ∫ x₃ in a₃..b₃, G ![x₀, x₁, x₂, x₃]) =
    ∫ x₀ in a₀..b₀, ∫ x₁ in a₁..b₁, ∫ x₂ in a₂..b₂, ∫ x₃ in a₃..b₃,
      F ![x₀, x₁, x₂, x₃] + G ![x₀, x₁, x₂, x₃] := by
  have hK01 : IsCompact (Set.uIcc a₀ b₀ ×ˢ Set.uIcc a₁ b₁) := isCompact_uIcc.prod isCompact_uIcc
  have hK012 : IsCompact ((Set.uIcc a₀ b₀ ×ˢ Set.uIcc a₁ b₁) ×ˢ Set.uIcc a₂ b₂) :=
    hK01.prod isCompact_uIcc
  have hF3 := continuousOn_intervalIntegral_box hK012 (a := a₃) (b := b₃)
    (f := fun p x₃ ↦ F ![p.1.1, p.1.2, p.2, x₃]) hF
  have hG3 := continuousOn_intervalIntegral_box hK012 (a := a₃) (b := b₃)
    (f := fun p x₃ ↦ G ![p.1.1, p.1.2, p.2, x₃]) hG
  have hF2 := continuousOn_intervalIntegral_box hK01 (a := a₂) (b := b₂)
    (f := fun p x₂ ↦ ∫ x₃ in a₃..b₃, F ![p.1, p.2, x₂, x₃]) hF3
  have hG2 := continuousOn_intervalIntegral_box hK01 (a := a₂) (b := b₂)
    (f := fun p x₂ ↦ ∫ x₃ in a₃..b₃, G ![p.1, p.2, x₂, x₃]) hG3
  rw [← intervalIntegral.integral_add
    (continuousOn_intervalIntegral_box isCompact_uIcc hF2).intervalIntegrable
    (continuousOn_intervalIntegral_box isCompact_uIcc hG2).intervalIntegrable]
  refine intervalIntegral.integral_congr fun x₀ h0 ↦ ?_
  have h01 : ContinuousOn (fun x₁ : ℝ ↦ (x₀, x₁)) (Set.uIcc a₁ b₁) :=
    ((continuous_const (y := x₀)).prodMk continuous_id).continuousOn
  have hF01 : ContinuousOn
      (fun x₁ ↦ ∫ x₂ in a₂..b₂, ∫ x₃ in a₃..b₃, F ![x₀, x₁, x₂, x₃]) (Set.uIcc a₁ b₁) :=
    hF2.comp h01 fun x₁ h1 ↦ ⟨h0, h1⟩
  have hG01 : ContinuousOn
      (fun x₁ ↦ ∫ x₂ in a₂..b₂, ∫ x₃ in a₃..b₃, G ![x₀, x₁, x₂, x₃]) (Set.uIcc a₁ b₁) :=
    hG2.comp h01 fun x₁ h1 ↦ ⟨h0, h1⟩
  rw [← intervalIntegral.integral_add hF01.intervalIntegrable hG01.intervalIntegrable]
  refine intervalIntegral.integral_congr fun x₁ h1 ↦ ?_
  have h012 : ContinuousOn (fun x₂ : ℝ ↦ ((x₀, x₁), x₂)) (Set.uIcc a₂ b₂) :=
    ((continuous_const (y := (x₀, x₁))).prodMk continuous_id).continuousOn
  have hF012 : ContinuousOn
      (fun x₂ ↦ ∫ x₃ in a₃..b₃, F ![x₀, x₁, x₂, x₃]) (Set.uIcc a₂ b₂) :=
    hF3.comp h012 fun x₂ h2 ↦ ⟨⟨h0, h1⟩, h2⟩
  have hG012 : ContinuousOn
      (fun x₂ ↦ ∫ x₃ in a₃..b₃, G ![x₀, x₁, x₂, x₃]) (Set.uIcc a₂ b₂) :=
    hG3.comp h012 fun x₂ h2 ↦ ⟨⟨h0, h1⟩, h2⟩
  rw [← intervalIntegral.integral_add hF012.intervalIntegrable hG012.intervalIntegrable]
  refine intervalIntegral.integral_congr fun x₂ h2 ↦ ?_
  have h0123 : ContinuousOn (fun x₃ : ℝ ↦ (((x₀, x₁), x₂), x₃)) (Set.uIcc a₃ b₃) :=
    ((continuous_const (y := ((x₀, x₁), x₂))).prodMk continuous_id).continuousOn
  have hF0123 : ContinuousOn (fun x₃ ↦ F ![x₀, x₁, x₂, x₃]) (Set.uIcc a₃ b₃) :=
    hF.comp h0123 fun x₃ h3 ↦ ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
  have hG0123 : ContinuousOn (fun x₃ ↦ G ![x₀, x₁, x₂, x₃]) (Set.uIcc a₃ b₃) :=
    hG.comp h0123 fun x₃ h3 ↦ ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
  exact (intervalIntegral.integral_add hF0123.intervalIntegrable
    hG0123.intervalIntegrable).symm

/-- Four-dimensional divergence theorem on a box via 1D Fundamental Theorem of Calculus and
Fubini swaps: if `J` is $C^1$ and divergence-free on $[a_0, b_0]\times\cdots\times[a_3, b_3]$,
then `boxFlux4D J a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ = 0`. -/
theorem boxFlux4D_eq_zero_of_div_eq_zero (J : Fin 4 → Vec4R → ℝ) (a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ)
    (hJ : ∀ i : Fin 4, ∀ x : Vec4R,
      x 0 ∈ Set.uIcc a₀ b₀ → x 1 ∈ Set.uIcc a₁ b₁ →
      x 2 ∈ Set.uIcc a₂ b₂ → x 3 ∈ Set.uIcc a₃ b₃ → ContDiffAt ℝ 1 (J i) x)
    (hdiv : ∀ x : Vec4R,
      x 0 ∈ Set.uIcc a₀ b₀ → x 1 ∈ Set.uIcc a₁ b₁ →
      x 2 ∈ Set.uIcc a₂ b₂ → x 3 ∈ Set.uIcc a₃ b₃ →
      ∑ i : Fin 4, coordDeriv i (J i) x = 0) :
    boxFlux4D J a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ = 0 := by
  let B : Set Vec4R :=
    Set.univ.pi ![Set.uIcc a₀ b₀, Set.uIcc a₁ b₁, Set.uIcc a₂ b₂, Set.uIcc a₃ b₃]
  have hJB : ∀ i : Fin 4, ∀ x ∈ B, ContDiffAt ℝ 1 (J i) x :=
    fun i x hx ↦ hJ i x (hx 0 trivial) (hx 1 trivial) (hx 2 trivial) (hx 3 trivial)
  have hdJ_cont : ∀ i : Fin 4, ContinuousOn (coordDeriv i (J i)) B := fun i x hx ↦ by
    have hc := (hJB i x hx).continuousAt_fderiv one_ne_zero
    rw [funext (coordDeriv_apply i (J i))]
    exact ((ContinuousLinearMap.apply ℝ ℝ
      (stdBasis i)).continuous.continuousAt.comp hc).continuousWithinAt
  have hto4 : Continuous (fun p : ((ℝ × ℝ) × ℝ) × ℝ ↦ ![p.1.1.1, p.1.1.2, p.1.2, p.2]) :=
    continuous_pi fun m ↦ by
      fin_cases m <;> [exact continuous_fst.fst.fst; exact continuous_fst.fst.snd;
        exact continuous_fst.snd; exact continuous_snd]
  have hc4 : ∀ i : Fin 4, ContinuousOn
      (fun p : ((ℝ × ℝ) × ℝ) × ℝ ↦ coordDeriv i (J i) ![p.1.1.1, p.1.1.2, p.1.2, p.2])
      (((Set.uIcc a₀ b₀ ×ˢ Set.uIcc a₁ b₁) ×ˢ Set.uIcc a₂ b₂) ×ˢ Set.uIcc a₃ b₃) := fun i ↦
    (hdJ_cont i).comp hto4.continuousOn fun p hp m _ ↦ by
      fin_cases m <;> simp [hp.1.1.1, hp.1.1.2, hp.1.2, hp.2]
  have hftc : ∀ (i : Fin 4) (a b : ℝ) (x : Vec4R),
      (∀ t ∈ Set.uIcc a b,
        Function.update x i t 0 ∈ Set.uIcc a₀ b₀ ∧
        Function.update x i t 1 ∈ Set.uIcc a₁ b₁ ∧
        Function.update x i t 2 ∈ Set.uIcc a₂ b₂ ∧
        Function.update x i t 3 ∈ Set.uIcc a₃ b₃) →
      (∫ t in a..b, coordDeriv i (J i) (Function.update x i t)) =
        J i (Function.update x i b) - J i (Function.update x i a) := fun i a b x hx ↦
    boxFlux_line_ftc (hJB i) (hdJ_cont i) x a b fun t ht m _ ↦ by
      rcases hx t ht with ⟨h0, h1, h2, h3⟩; fin_cases m <;> assumption
  have hf0 := boxFace0_eq_integral4 J a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ (hJ 0) (hc4 0) (hftc 0 a₀ b₀)
  have hf1 := boxFace1_eq_integral4 J a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ (hJ 1) (hc4 1) (hftc 1 a₁ b₁)
  have hf2 := boxFace2_eq_integral4 J a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ (hJ 2) (hc4 2) (hftc 2 a₂ b₂)
  have hf3 := boxFace3_eq_integral4 J a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ (hJ 3) (hftc 3 a₃ b₃)
  rw [boxFlux4D, hf0, hf1, hf2, hf3,
    integral4_add (coordDeriv 0 (J 0)) (coordDeriv 1 (J 1)) (hc4 0) (hc4 1),
    integral4_add (fun x ↦ coordDeriv 0 (J 0) x + coordDeriv 1 (J 1) x) (coordDeriv 2 (J 2))
      ((hc4 0).add (hc4 1)) (hc4 2),
    integral4_add
      (fun x ↦ (coordDeriv 0 (J 0) x + coordDeriv 1 (J 1) x) + coordDeriv 2 (J 2) x)
      (coordDeriv 3 (J 3)) (((hc4 0).add (hc4 1)).add (hc4 2)) (hc4 3)]
  have hzero : ∀ x₀ ∈ Set.uIcc a₀ b₀, ∀ x₁ ∈ Set.uIcc a₁ b₁, ∀ x₂ ∈ Set.uIcc a₂ b₂,
      (∫ x₃ in a₃..b₃,
        ((coordDeriv 0 (J 0) ![x₀, x₁, x₂, x₃] + coordDeriv 1 (J 1) ![x₀, x₁, x₂, x₃]) +
          coordDeriv 2 (J 2) ![x₀, x₁, x₂, x₃]) +
          coordDeriv 3 (J 3) ![x₀, x₁, x₂, x₃]) = 0 := fun x₀ h0 x₁ h1 x₂ h2 ↦ by
    have hint : ∀ x₃ ∈ Set.uIcc a₃ b₃,
        ((coordDeriv 0 (J 0) ![x₀, x₁, x₂, x₃] + coordDeriv 1 (J 1) ![x₀, x₁, x₂, x₃]) +
          coordDeriv 2 (J 2) ![x₀, x₁, x₂, x₃]) +
          coordDeriv 3 (J 3) ![x₀, x₁, x₂, x₃] = 0 := fun x₃ h3 ↦ by
      simpa only [Fin.sum_univ_four] using hdiv ![x₀, x₁, x₂, x₃] h0 h1 h2 h3
    rw [intervalIntegral.integral_congr hint, intervalIntegral.integral_zero]
  rw [intervalIntegral.integral_congr fun x₀ h0 ↦ intervalIntegral.integral_congr fun x₁ h1 ↦
    intervalIntegral.integral_congr fun x₂ h2 ↦ hzero x₀ h0 x₁ h1 x₂ h2]
  simp only [intervalIntegral.integral_zero]

end Papers.arxiv_2202_08643
