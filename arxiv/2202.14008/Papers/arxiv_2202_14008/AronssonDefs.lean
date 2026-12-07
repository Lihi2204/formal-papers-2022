module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrea Pinamonti, Simone Verzellesi, and Changyou Wang, "The Aronsson Equation for Absolute
Minimizers of Supremal Functionals in Carnot-Carathéodory Spaces", arXiv:2202.14008,
https://arxiv.org/abs/2202.14008 (DOI: https://doi.org/10.1112/blms.12773). Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2202_14008.CarnotDefs
public import Papers.arxiv_2202_14008.ConvexSubgradientLemmas

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Shift
import TauCeti.Analysis.Calculus.Gradient

/-!
# Supremal Functionals, Absolute Minimizers, and the Aronsson Equation

Foundational definitions and structural lemmas for the Hamiltonian conditions `(f1)` and `(f2)`,
supremal functionals, absolute minimizers, horizontal ellipticity, the Carnot–Carathéodory
Aronsson operator `A_f`, and viscosity subsolutions, supersolutions, and solutions, following
Sections 1 and 2.4 of Pinamonti, Verzellesi, and Wang (`arXiv:2202.14008`).

## Main declarations

- **Hamiltonian assumptions and reflection**: `ConditionF1`, `ConditionF2`,
  `reflectHamiltonian`.
- **Supremal functional and absolute minimizers**: `supremalFunctionalWith`,
  `supremalFunctional`, `IsAbsoluteMinimizer`.
- **Hamiltonian derivatives, horizontal ellipticity, and the Aronsson operator**:
  `partialX`, `partialS`, `partialP`, `horizGradX`,
  `IsHorizontallyElliptic`, `aronssonOp`, `aronssonEval`,
  `isHorizontallyElliptic_aronssonOp`, `continuousOn_aronssonOp`,
  `aronssonEval_eq_neg_inner_classicalXGrad`, `aronssonEval_reflect_neg`.
- **Viscosity solutions**: `TouchesFromAboveAt`, `TouchesFromBelowAt`,
  `IsViscositySubsolution`, `IsViscositySupersolution`,
  `IsViscositySolution`, `isViscositySupersolution_iff_neg_subsolution_reflect`.

## Source correspondence

- Section 1 (lines 179–185): conditions `(f1)` and `(f2)`.
- Section 2.4 (lines 653–691): supremal functional `F(u, V)`, absolute minimizers, horizontal
  ellipticity, the Aronsson operator `A_f`, expanded form `A_f[\phi](x)`, and viscosity
  subsolutions, supersolutions, and solutions.

## Formalization notes

- In Section 2.4 (line 691), the preprint defines `u` to be a viscosity supersolution if `-u` is a
  viscosity subsolution of the same equation `A_f[-u] = 0`, omitting the Hamiltonian reflection
  `(x, s, p) ↦ f(x, -s, -p)` needed when `f` depends on `s` or lacks evenness in `p`. Here
  `IsViscositySupersolution` uses the standard Crandall–Ishii–Lions test-from-below
  condition `0 ≤ aronssonEval X f φ x₀`, and
  `isViscositySupersolution_iff_neg_subsolution_reflect` proves equivalence with `-u`
  being a viscosity subsolution for `reflectHamiltonian f`.
- In Section 2.4 (lines 655–663), the preprint assumes `V ∈ 𝒜` and `v ∈ W_X^{1,∞}(V)` with
  `v|_{\partial V} = u|_{\partial V}`, identifying functions in `W^{1,\infty}_{X,loc}(U)` with
  their continuous representatives (cf. line 252). Here `IsAbsoluteMinimizer` states the
  regularity explicitly via `ContinuousOn u U`, `MemWX1p X U ⊤ u`, `ContinuousOn v (closure V)`,
  `MemWX1p X V ⊤ v`, and `Set.EqOn v u (frontier V)`.
-/

public section

open scoped ENNReal InnerProductSpace Matrix Topology
open MeasureTheory Set Filter

namespace Papers.arxiv_2202_14008

variable {m n : ℕ}

/-! ### Hamiltonian Conditions `(f1)`, `(f2)` and Reflection -/

section HamiltonianConditions

variable {U V : Set (EuclideanSpace ℝ (Fin n))}
variable {f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ}

/-- Condition `(f1)`: `f` is `C²` on `U × ℝ × ℝᵐ` and everywhere nonnegative there. -/
@[expose] def ConditionF1 (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ) : Prop :=
  ContDiffOn ℝ 2 f (U ×ˢ (Set.univ ×ˢ Set.univ)) ∧
    ∀ x ∈ U, ∀ s : ℝ, ∀ p : EuclideanSpace ℝ (Fin m), 0 ≤ f (x, s, p)

lemma conditionF1_def (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ) :
    ConditionF1 U f =
      (ContDiffOn ℝ 2 f (U ×ˢ (Set.univ ×ˢ Set.univ)) ∧
        ∀ x ∈ U, ∀ s : ℝ, ∀ p : EuclideanSpace ℝ (Fin m), 0 ≤ f (x, s, p)) := rfl

@[simp, grind =]
lemma conditionF1_iff (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ) :
    ConditionF1 U f ↔
      ContDiffOn ℝ 2 f (U ×ˢ (Set.univ ×ˢ Set.univ)) ∧
        ∀ x ∈ U, ∀ s : ℝ, ∀ p : EuclideanSpace ℝ (Fin m), 0 ≤ f (x, s, p) := Iff.rfl

/-- Under `(f1)`, `f` is continuous on `U × ℝ × ℝᵐ`. -/
lemma ConditionF1.continuousOn (hf : ConditionF1 U f) :
    ContinuousOn f (U ×ˢ (Set.univ ×ˢ Set.univ)) :=
  hf.1.continuousOn

/-- Under `(f1)`, `f` is `C¹` on `U × ℝ × ℝᵐ`. -/
lemma ConditionF1.contDiffOn_one (hf : ConditionF1 U f) :
    ContDiffOn ℝ 1 f (U ×ˢ (Set.univ ×ˢ Set.univ)) :=
  hf.1.of_le one_le_two

/-- Under `(f1)`, `f` is nonnegative on `U × ℝ × ℝᵐ`. -/
lemma ConditionF1.nonneg (hf : ConditionF1 U f) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U)
    (s : ℝ) (p : EuclideanSpace ℝ (Fin m)) : 0 ≤ f (x, s, p) :=
  hf.2 x hx s p

/-- Condition `(f1)` restricts to any subset `V ⊆ U`. -/
lemma ConditionF1.mono_domain (hf : ConditionF1 U f) (hVU : V ⊆ U) : ConditionF1 V f :=
  ⟨hf.1.mono (prod_mono hVU Subset.rfl), fun x hx ↦ hf.2 x (hVU hx)⟩

/-- Condition `(f2)`: `p ↦ f (x, s, p)` is quasiconvex on `ℝᵐ` for all `x ∈ U` and `s : ℝ`. -/
@[expose] def ConditionF2 (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ) : Prop :=
  ∀ x ∈ U, ∀ s : ℝ, IsQuasiconvex (fun p ↦ f (x, s, p))

lemma conditionF2_def (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ) :
    ConditionF2 U f = ∀ x ∈ U, ∀ s : ℝ, IsQuasiconvex (fun p ↦ f (x, s, p)) := rfl

@[simp, grind =]
lemma conditionF2_iff (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ) :
    ConditionF2 U f ↔ ∀ x ∈ U, ∀ s : ℝ, IsQuasiconvex (fun p ↦ f (x, s, p)) := Iff.rfl

/-- Condition `(f2)` restricts to any subset `V ⊆ U`. -/
lemma ConditionF2.mono_domain (hf : ConditionF2 U f) (hVU : V ⊆ U) : ConditionF2 V f :=
  fun x hx ↦ hf x (hVU hx)

/-- Reflected Hamiltonian `(x, s, p) ↦ f (x, -s, -p)` used for the supersolution symmetry. -/
@[expose] def reflectHamiltonian (f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ)
    (q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m)) : ℝ :=
  f (q.1, -q.2.1, -q.2.2)

lemma reflectHamiltonian_def (f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ)
    (q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m)) :
    reflectHamiltonian f q = f (q.1, -q.2.1, -q.2.2) := rfl

@[simp, grind =]
lemma reflectHamiltonian_apply (f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) (p : EuclideanSpace ℝ (Fin m)) :
    reflectHamiltonian f (x, s, p) = f (x, -s, -p) := rfl

/-- Reflecting a Hamiltonian satisfying `(f1)` preserves `(f1)`. -/
lemma ConditionF1.reflect (hf : ConditionF1 U f) :
    ConditionF1 U (reflectHamiltonian f) := by
  refine ⟨?_, fun x hx s p ↦ hf.2 x hx (-s) (-p)⟩
  have hmap : ContDiff ℝ 2
      (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) ↦
        (q.1, -q.2.1, -q.2.2)) :=
    contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).neg.prodMk
      (contDiff_snd.comp contDiff_snd).neg)
  exact hf.1.comp hmap.contDiffOn fun q hq ↦ ⟨hq.1, mem_univ _, mem_univ _⟩

/-- Reflecting a Hamiltonian satisfying `(f2)` preserves `(f2)`. -/
lemma ConditionF2.reflect (hf : ConditionF2 U f) :
    ConditionF2 U (reflectHamiltonian f) := fun x hx s ↦ by
  simpa only [reflectHamiltonian_apply, zero_add, neg_one_smul] using
    (hf x hx (-s)).comp_affine (-1) 0

end HamiltonianConditions

/-! ### Supremal Functionals and Absolute Minimizers -/

section SupremalFunctional

variable {X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
variable {f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ}
variable {u v : EuclideanSpace ℝ (Fin n) → ℝ}
variable {g g' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {U V : Set (EuclideanSpace ℝ (Fin n))}

/-- The `L^∞(V)` supremal functional evaluated using an explicit candidate weak `X`-gradient
`g` of `u`: `‖x ↦ f (x, u x, g x)‖_{L^∞(V)}`. -/
@[expose] noncomputable def supremalFunctionalWith
    (f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (V : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  eLpNormEssSup (fun x ↦ f (x, u x, g x)) (volume.restrict V)

lemma supremalFunctionalWith_def
    (f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (V : Set (EuclideanSpace ℝ (Fin n))) :
    supremalFunctionalWith f u g V =
      eLpNormEssSup (fun x ↦ f (x, u x, g x)) (volume.restrict V) := rfl

/-- Almost everywhere equal functions and gradients on `V` give equal `supremalFunctionalWith`. -/
lemma supremalFunctionalWith_congr_ae (hu : u =ᵐ[volume.restrict V] v)
    (hg : g =ᵐ[volume.restrict V] g') :
    supremalFunctionalWith f u g V = supremalFunctionalWith f v g' V := by
  refine eLpNormEssSup_congr_ae ?_
  filter_upwards [hu, hg] with x hux hgx
  simp [hux, hgx]

/-- If `f (x, u x, g x) ≤ C` almost everywhere on `V` and `0 ≤ f (x, u x, g x)` a.e. on `V`,
then `supremalFunctionalWith f u g V ≤ ENNReal.ofReal C`. -/
lemma supremalFunctionalWith_le_of_ae_le {C : ℝ}
    (hnonneg : ∀ᵐ x ∂volume.restrict V, 0 ≤ f (x, u x, g x))
    (hle : ∀ᵐ x ∂volume.restrict V, f (x, u x, g x) ≤ C) :
    supremalFunctionalWith f u g V ≤ ENNReal.ofReal C := by
  refine eLpNormEssSup_le_of_ae_bound ?_
  filter_upwards [hnonneg, hle] with x hn hl
  rwa [Real.norm_of_nonneg hn]

/-- When `supremalFunctionalWith f u g V` is finite and `f ≥ 0` a.e. on `V`, `f (x, u x, g x)` is
bounded a.e. on `V` by `(supremalFunctionalWith f u g V).toReal`. -/
lemma ae_le_supremalFunctionalWith_toReal
    (hfin : supremalFunctionalWith f u g V ≠ ⊤)
    (hnonneg : ∀ᵐ x ∂volume.restrict V, 0 ≤ f (x, u x, g x)) :
    ∀ᵐ x ∂volume.restrict V, f (x, u x, g x) ≤ (supremalFunctionalWith f u g V).toReal := by
  filter_upwards [eNorm_ae_le_eLpNormEssSup (fun x ↦ f (x, u x, g x)) (volume.restrict V),
    hnonneg] with x hx hn
  rw [Real.eNorm_eq_ofReal hn] at hx
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hx

/-- The supremal functional `F(u, V) = ‖f(x, u(x), Xu(x))‖_{L^∞(V)}`, defined as the infimum of
`supremalFunctionalWith f u g V` over all weak horizontal gradients `g` of `u` on `V`. -/
@[expose] noncomputable def supremalFunctional
    (X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (V : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  ⨅ (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (_ : HasWeakXGradOn X V u g), supremalFunctionalWith f u g V

lemma supremalFunctional_def
    (X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (V : Set (EuclideanSpace ℝ (Fin n))) :
    supremalFunctional X f u V =
      ⨅ (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
        (_ : HasWeakXGradOn X V u g), supremalFunctionalWith f u g V := rfl

/-- Any weak `X`-gradient `g` of `u` on `V` gives an upper bound on `supremalFunctional`. -/
lemma supremalFunctional_le_of_hasWeakXGradOn (hg : HasWeakXGradOn X V u g) :
    supremalFunctional X f u V ≤ supremalFunctionalWith f u g V := by
  rw [supremalFunctional_def]
  exact iInf₂_le g hg

/-- Whenever the weak `X`-gradient of `u` on `V` is a.e. unique, `supremalFunctional X f u V`
equals `supremalFunctionalWith f u g V`. -/
lemma supremalFunctional_eq_of_unique_ae (hg : HasWeakXGradOn X V u g)
    (huniq : ∀ g', HasWeakXGradOn X V u g' → g' =ᵐ[volume.restrict V] g) :
    supremalFunctional X f u V = supremalFunctionalWith f u g V := by
  refine le_antisymm (supremalFunctional_le_of_hasWeakXGradOn hg) ?_
  rw [supremalFunctional_def]
  refine le_iInf₂ fun g' hg' ↦ ?_
  exact (supremalFunctionalWith_congr_ae EventuallyEq.rfl (huniq g' hg')).ge

/-- Negating `u` and reflecting `f` preserves `supremalFunctional`. -/
lemma supremalFunctional_reflect_neg :
    supremalFunctional X (reflectHamiltonian f) (-u) V = supremalFunctional X f u V := by
  have hle : ∀ (f₀ : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ)
      (u₀ : EuclideanSpace ℝ (Fin n) → ℝ),
      supremalFunctional X (reflectHamiltonian f₀) (-u₀) V ≤ supremalFunctional X f₀ u₀ V := by
    intro f₀ u₀
    rw [supremalFunctional_def, supremalFunctional_def]
    refine le_iInf₂ fun g hg ↦ ?_
    refine iInf₂_le_of_le (-g) hg.neg ?_
    exact le_of_eq (by simp [supremalFunctionalWith_def])
  refine le_antisymm (hle f u) ?_
  have hinv : reflectHamiltonian (reflectHamiltonian f) = f := by
    ext ⟨x, s, p⟩
    simp [reflectHamiltonian_apply]
  simpa only [hinv, neg_neg] using hle (reflectHamiltonian f) (-u)

/-- `u` is an absolute minimizer of the supremal functional associated with `(X, f)` on `U` if
`u ∈ C(U) ∩ W^{1,∞}_X(U)` and `F(u, V) ≤ F(v, V)` for every `V ⋐ U` and every competitor
`v ∈ C(closure V) ∩ W^{1,∞}_X(V)` agreeing with `u` on `frontier V`. -/
@[expose] def IsAbsoluteMinimizer
    (X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContinuousOn u U ∧ MemWX1p X U ⊤ u ∧
    ∀ V, CompactlyContained V U → ∀ v, ContinuousOn v (closure V) → MemWX1p X V ⊤ v →
      Set.EqOn v u (frontier V) → supremalFunctional X f u V ≤ supremalFunctional X f v V

lemma isAbsoluteMinimizer_def
    (X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsAbsoluteMinimizer X U f u =
      (ContinuousOn u U ∧ MemWX1p X U ⊤ u ∧
        ∀ V, CompactlyContained V U → ∀ v, ContinuousOn v (closure V) → MemWX1p X V ⊤ v →
          Set.EqOn v u (frontier V) → supremalFunctional X f u V ≤ supremalFunctional X f v V) :=
  rfl

@[simp, grind =]
lemma isAbsoluteMinimizer_iff
    (X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsAbsoluteMinimizer X U f u ↔
      ContinuousOn u U ∧ MemWX1p X U ⊤ u ∧
        ∀ V, CompactlyContained V U → ∀ v, ContinuousOn v (closure V) → MemWX1p X V ⊤ v →
          Set.EqOn v u (frontier V) → supremalFunctional X f u V ≤ supremalFunctional X f v V :=
  Iff.rfl

/-- If `u` is an absolute minimizer for `f` on `U`, then `-u` is an absolute minimizer for
`reflectHamiltonian f` on `U`. -/
lemma IsAbsoluteMinimizer.neg_reflect (hu : IsAbsoluteMinimizer X U f u) :
    IsAbsoluteMinimizer X U (reflectHamiltonian f) (-u) := by
  refine ⟨hu.1.neg, hu.2.1.neg, fun V hV v hv_cont hv_mem hbd ↦ ?_⟩
  have hbd_neg : Set.EqOn (-v) u (frontier V) := fun x hx ↦ by
    have := congrArg Neg.neg (hbd hx)
    simpa using this
  have hmin := hu.2.2 V hV (-v) hv_cont.neg hv_mem.neg hbd_neg
  have hinv : reflectHamiltonian (reflectHamiltonian f) = f := by
    ext ⟨x, s, p⟩
    simp [reflectHamiltonian_apply]
  have h_eq : supremalFunctional X (reflectHamiltonian f) v V =
      supremalFunctional X f (-v) V := by
    have h := supremalFunctional_reflect_neg (X := X) (f := f) (u := -v) (V := V)
    rwa [neg_neg] at h
  rw [supremalFunctional_reflect_neg, h_eq]
  exact hmin

/-- An absolute minimizer on `U` restricts to an absolute minimizer on any subset `V ⊆ U`. -/
lemma IsAbsoluteMinimizer.restrict_open (hu : IsAbsoluteMinimizer X U f u) (hVU : V ⊆ U) :
    IsAbsoluteMinimizer X V f u :=
  ⟨hu.1.mono hVU, hu.2.1.mono_open hVU, fun W hW ↦ hu.2.2 W (hW.mono_right hVU)⟩

end SupremalFunctional

/-! ### Partial Derivatives, Horizontal Ellipticity, and the Aronsson Operator -/

section AronssonOperator

variable {X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
variable {f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ}
variable {U : Set (EuclideanSpace ℝ (Fin n))}

/-- Spatial partial gradient `D_x f(x, s, p)` in `ℝⁿ`. -/
@[expose] noncomputable def partialX
    (f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ)
    (q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  gradient (fun y ↦ f (y, q.2.1, q.2.2)) q.1

lemma partialX_def (f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ)
    (q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m)) :
    partialX f q = gradient (fun y ↦ f (y, q.2.1, q.2.2)) q.1 := rfl

@[simp, grind =]
lemma partialX_apply (f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) (p : EuclideanSpace ℝ (Fin m)) :
    partialX f (x, s, p) = gradient (fun y ↦ f (y, s, p)) x := rfl

/-- Scalar partial derivative `D_s f(x, s, p)` in `ℝ`. -/
@[expose] noncomputable def partialS
    (f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ)
    (q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m)) : ℝ :=
  deriv (fun t ↦ f (q.1, t, q.2.2)) q.2.1

lemma partialS_def (f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ)
    (q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m)) :
    partialS f q = deriv (fun t ↦ f (q.1, t, q.2.2)) q.2.1 := rfl

@[simp, grind =]
lemma partialS_apply (f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) (p : EuclideanSpace ℝ (Fin m)) :
    partialS f (x, s, p) = deriv (fun t ↦ f (x, t, p)) s := rfl

/-- Momentum partial gradient `D_p f(x, s, p)` in `ℝᵐ`. -/
@[expose] noncomputable def partialP
    (f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ)
    (q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  gradient (fun r ↦ f (q.1, q.2.1, r)) q.2.2

lemma partialP_def (f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ)
    (q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m)) :
    partialP f q = gradient (fun r ↦ f (q.1, q.2.1, r)) q.2.2 := rfl

@[simp, grind =]
lemma partialP_apply (f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) (p : EuclideanSpace ℝ (Fin m)) :
    partialP f (x, s, p) = gradient (fun r ↦ f (x, s, r)) p := rfl

/-- Horizontal spatial gradient `X f(x, s, p) = (X₁ f(·, s, p)(x), ..., Xₘ f(·, s, p)(x))`. -/
@[expose] noncomputable def horizGradX
    (f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  classicalXGrad X (fun y ↦ f (y, q.2.1, q.2.2)) q.1

lemma horizGradX_def (f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m)) :
    horizGradX f X q = classicalXGrad X (fun y ↦ f (y, q.2.1, q.2.2)) q.1 := rfl

@[simp, grind =]
lemma horizGradX_apply (f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) (p : EuclideanSpace ℝ (Fin m)) :
    horizGradX f X (x, s, p) = classicalXGrad X (fun y ↦ f (y, s, p)) x := rfl

private lemma fderiv_hamiltonian_apply
    {f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ}
    {q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m)}
    (hf : DifferentiableAt ℝ f q)
    (w : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ f q w =
      ⟪partialX f q, w.1⟫_ℝ + partialS f q * w.2.1 + ⟪partialP f q, w.2.2⟫_ℝ := by
  have h1 : fderiv ℝ f q (w.1, 0, 0) = ⟪partialX f q, w.1⟫_ℝ := by
    have hcomp : HasFDerivAt (fun y ↦ f (y, q.2.1, q.2.2))
        ((fderiv ℝ f q).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (ℝ × EuclideanSpace ℝ (Fin m))))
        q.1 :=
      hf.hasFDerivAt.comp q.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) q.1 (q.2.1, q.2.2))
    rw [partialX_def, ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), toDual_gradient,
      hcomp.fderiv]
    rfl
  have h2 : fderiv ℝ f q (0, w.2.1, 0) = partialS f q * w.2.1 := by
    have hcomp : HasDerivAt (fun t ↦ f (q.1, t, q.2.2)) (fderiv ℝ f q (0, 1, 0)) q.2.1 :=
      hf.hasFDerivAt.comp_hasDerivAt q.2.1
        ((hasDerivAt_const q.2.1 q.1).prodMk
          ((hasDerivAt_id q.2.1).prodMk (hasDerivAt_const q.2.1 q.2.2)))
    rw [partialS_def, hcomp.deriv]
    have hsmul : (0, w.2.1, (0 : EuclideanSpace ℝ (Fin m))) =
        w.2.1 • ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ), (0 : EuclideanSpace ℝ (Fin m))) := by
      ext <;> simp
    rw [hsmul, map_smul, smul_eq_mul, mul_comm]
  have h3 : fderiv ℝ f q (0, 0, w.2.2) = ⟪partialP f q, w.2.2⟫_ℝ := by
    let ι : EuclideanSpace ℝ (Fin m) →L[ℝ]
        EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) :=
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n))
        (ℝ × EuclideanSpace ℝ (Fin m))).comp
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin m)))
    have hmap : HasFDerivAt (fun r : EuclideanSpace ℝ (Fin m) ↦ (q.1, q.2.1, r)) ι q.2.2 :=
      ((hasFDerivAt_const (𝕜 := ℝ) q.1 q.2.2).prodMk
        ((hasFDerivAt_const (𝕜 := ℝ) q.2.1 q.2.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) q.2.2))
        ).congr_fderiv (by ext v <;> simp [ι])
    have hcomp : HasFDerivAt (fun r ↦ f (q.1, q.2.1, r)) ((fderiv ℝ f q).comp ι) q.2.2 :=
      hf.hasFDerivAt.comp q.2.2 hmap
    rw [partialP_def, ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), toDual_gradient,
      hcomp.fderiv]
    simp [ι]
  have hdecomp : w = (w.1, 0, 0) + (0, w.2.1, 0) + (0, 0, w.2.2) := by ext <;> simp
  conv_lhs => rw [hdecomp]
  rw [map_add, map_add, h1, h2, h3]

/-- Continuity of `partialX`, `partialS`, and `partialP` on `U × ℝ × ℝᵐ` for `C¹` Hamiltonians on
an open set `U`. -/
lemma continuousOn_partials (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f (U ×ˢ (Set.univ ×ˢ Set.univ))) :
    ContinuousOn (partialX f) (U ×ˢ (Set.univ ×ˢ Set.univ)) ∧
    ContinuousOn (partialS f) (U ×ˢ (Set.univ ×ˢ Set.univ)) ∧
    ContinuousOn (partialP f) (U ×ˢ (Set.univ ×ˢ Set.univ)) := by
  have hOpen :
      IsOpen (U ×ˢ ((Set.univ : Set ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin m))))) :=
    hU.prod (isOpen_univ.prod isOpen_univ)
  have hDf : ContinuousOn (fderiv ℝ f) (U ×ˢ (Set.univ ×ˢ Set.univ)) :=
    hf.continuousOn_fderiv_of_isOpen hOpen le_rfl
  have hX : ContinuousOn (partialX f) (U ×ˢ (Set.univ ×ˢ Set.univ)) := by
    let ι : EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) :=
      ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (ℝ × EuclideanSpace ℝ (Fin m))
    let dualX :=
      (InnerProductSpace.toDual ℝ
        (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearEquiv.toContinuousLinearMap
    let L : (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) →L[ℝ]
        EuclideanSpace ℝ (Fin n) :=
      dualX.comp (ι.precomp ℝ)
    refine (L.continuous.comp_continuousOn hDf).congr fun q hq ↦ ?_
    have hqf := (hf.differentiableOn one_ne_zero q hq).differentiableAt (hOpen.mem_nhds hq)
    have hcomp : HasFDerivAt (fun y ↦ f (y, q.2.1, q.2.2)) ((fderiv ℝ f q).comp ι) q.1 :=
      hqf.hasFDerivAt.comp q.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) q.1 (q.2.1, q.2.2))
    simp [L, dualX, ι, partialX_def, gradient, hcomp.fderiv]
  have hS : ContinuousOn (partialS f) (U ×ˢ (Set.univ ×ˢ Set.univ)) := by
    let L : (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ
        ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ), (0 : EuclideanSpace ℝ (Fin m)))
    refine (L.continuous.comp_continuousOn hDf).congr fun q hq ↦ ?_
    have hqf := (hf.differentiableOn one_ne_zero q hq).differentiableAt (hOpen.mem_nhds hq)
    have hcomp : HasDerivAt (fun t ↦ f (q.1, t, q.2.2)) (fderiv ℝ f q (0, 1, 0)) q.2.1 :=
      hqf.hasFDerivAt.comp_hasDerivAt q.2.1
        ((hasDerivAt_const q.2.1 q.1).prodMk
          ((hasDerivAt_id q.2.1).prodMk (hasDerivAt_const q.2.1 q.2.2)))
    simp [L, partialS_def, hcomp.deriv]
  have hP : ContinuousOn (partialP f) (U ×ˢ (Set.univ ×ˢ Set.univ)) := by
    let ι : EuclideanSpace ℝ (Fin m) →L[ℝ]
        EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) :=
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n))
        (ℝ × EuclideanSpace ℝ (Fin m))).comp
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin m)))
    let dualP :=
      (InnerProductSpace.toDual ℝ
        (EuclideanSpace ℝ (Fin m))).symm.toContinuousLinearEquiv.toContinuousLinearMap
    let L : (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) →L[ℝ]
        EuclideanSpace ℝ (Fin m) :=
      dualP.comp (ι.precomp ℝ)
    refine (L.continuous.comp_continuousOn hDf).congr fun q hq ↦ ?_
    have hqf := (hf.differentiableOn one_ne_zero q hq).differentiableAt (hOpen.mem_nhds hq)
    have hmap : HasFDerivAt (fun r : EuclideanSpace ℝ (Fin m) ↦ (q.1, q.2.1, r)) ι q.2.2 :=
      ((hasFDerivAt_const (𝕜 := ℝ) q.1 q.2.2).prodMk
        ((hasFDerivAt_const (𝕜 := ℝ) q.2.1 q.2.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) q.2.2))
        ).congr_fderiv (by ext v <;> simp [ι])
    have hcomp : HasFDerivAt (fun r ↦ f (q.1, q.2.1, r)) ((fderiv ℝ f q).comp ι) q.2.2 :=
      hqf.hasFDerivAt.comp q.2.2 hmap
    simp [L, dualP, ι, partialP_def, gradient, hcomp.fderiv]
  exact ⟨hX, hS, hP⟩

/-- Continuity of `horizGradX f X` on `U × ℝ × ℝᵐ` when `U` is open, `X` is continuous on `U`,
and `f` is `C¹` on `U × ℝ × ℝᵐ`. -/
lemma continuousOn_horizGradX (hU : IsOpen U) (hX : ∀ j, ContinuousOn (X j) U)
    (hf : ContDiffOn ℝ 1 f (U ×ˢ (Set.univ ×ˢ Set.univ))) :
    ContinuousOn (horizGradX f X) (U ×ˢ (Set.univ ×ˢ Set.univ)) := by
  have hOpen :
      IsOpen (U ×ˢ ((Set.univ : Set ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin m))))) :=
    hU.prod (isOpen_univ.prod isOpen_univ)
  have hDf : ContinuousOn (fderiv ℝ f) (U ×ˢ (Set.univ ×ˢ Set.univ)) :=
    hf.continuousOn_fderiv_of_isOpen hOpen le_rfl
  have hcoord : ∀ j : Fin m, ContinuousOn (fun q ↦ horizGradX f X q j)
      (U ×ˢ (Set.univ ×ˢ Set.univ)) := fun j ↦ by
    have hterm : ContinuousOn
        (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) ↦
          fderiv ℝ f q (X j q.1, 0, 0)) (U ×ˢ (Set.univ ×ˢ Set.univ)) := by
      have hfst : ContinuousOn
          (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) ↦ X j q.1)
          (U ×ˢ (Set.univ ×ˢ Set.univ)) :=
        (hX j).comp (continuous_fst.continuousOn (s := U ×ˢ (Set.univ ×ˢ Set.univ)))
          fun _ hq ↦ hq.1
      have harg : ContinuousOn
          (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) ↦
            (X j q.1, (0 : ℝ), (0 : EuclideanSpace ℝ (Fin m))))
          (U ×ˢ (Set.univ ×ˢ Set.univ)) :=
        hfst.prodMk (continuousOn_const.prodMk continuousOn_const)
      exact hDf.clm_apply harg
    refine hterm.congr fun q hq ↦ ?_
    have hqf := (hf.differentiableOn one_ne_zero q hq).differentiableAt (hOpen.mem_nhds hq)
    have hcomp : HasFDerivAt (fun y ↦ f (y, q.2.1, q.2.2))
        ((fderiv ℝ f q).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (ℝ × EuclideanSpace ℝ (Fin m))))
        q.1 :=
      hqf.hasFDerivAt.comp q.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) q.1 (q.2.1, q.2.2))
    simp only [horizGradX_def, classicalXGrad_apply, hcomp.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply]
    rfl
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.continuous.comp_continuousOn
    (continuousOn_pi.mpr hcoord))

/-- Partial derivatives of `reflectHamiltonian f`. -/
lemma partialX_reflect
    (f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) (p : EuclideanSpace ℝ (Fin m)) :
    partialX (reflectHamiltonian f) (x, s, p) = partialX f (x, -s, -p) := rfl

lemma partialS_reflect
    (f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) (p : EuclideanSpace ℝ (Fin m)) :
    partialS (reflectHamiltonian f) (x, s, p) = -partialS f (x, -s, -p) := by
  simpa [partialS_apply, reflectHamiltonian_apply] using
    deriv_comp_neg (fun t ↦ f (x, t, -p)) s

lemma partialP_reflect
    (f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) (p : EuclideanSpace ℝ (Fin m)) :
    partialP (reflectHamiltonian f) (x, s, p) = -partialP f (x, -s, -p) := by
  rw [partialP_apply, partialP_apply]
  let negL : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
    LinearIsometryEquiv.neg ℝ
  have h := TauCeti.gradient_comp_linearIsometryEquiv_right negL (fun r ↦ f (x, -s, r)) p
  simpa [negL, reflectHamiltonian_apply, Function.comp_def] using h

lemma horizGradX_reflect
    (f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) (p : EuclideanSpace ℝ (Fin m)) :
    horizGradX (reflectHamiltonian f) X (x, s, p) = horizGradX f X (x, -s, -p) := rfl

/-- Total directional derivative `X_i (x ↦ f (x, φ x, Xφ x))` at `x` for `U` open, `X ∈ C¹(U)`,
`f ∈ C¹(U × ℝ × ℝᵐ)`, and `φ ∈ C²(U)`. -/
lemma classicalXGrad_comp_hamiltonian (hU : IsOpen U) (hX : ∀ j, ContDiffOn ℝ 1 (X j) U)
    (hf : ContDiffOn ℝ 1 f (U ×ˢ (Set.univ ×ˢ Set.univ)))
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiffOn ℝ 2 φ U)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (i : Fin m) :
    classicalXGrad X (fun y ↦ f (y, φ y, classicalXGrad X φ y)) x i =
      horizGradX f X (x, φ x, classicalXGrad X φ x) i +
        partialS f (x, φ x, classicalXGrad X φ x) * classicalXGrad X φ x i +
        ∑ j : Fin m, partialP f (x, φ x, classicalXGrad X φ x) j *
          fderiv ℝ (fun y ↦ fderiv ℝ φ y (X j y)) x (X i x) := by
  have hOpen :
      IsOpen (U ×ˢ ((Set.univ : Set ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin m))))) :=
    hU.prod (isOpen_univ.prod isOpen_univ)
  have hφ1 : ContDiffOn ℝ 1 φ U := hφ.of_le one_le_two
  have hφ_diff : DifferentiableAt ℝ φ x :=
    (hφ1.differentiableOn one_ne_zero x hx).differentiableAt (hU.mem_nhds hx)
  have hDφ_cd : ContDiffOn ℝ 1 (fderiv ℝ φ) U := hφ.fderiv_of_isOpen hU (by norm_num)
  have hXφ_cd : ContDiffOn ℝ 1 (classicalXGrad X φ) U := by
    have hcoord : ∀ j : Fin m, ContDiffOn ℝ 1 (fun y ↦ classicalXGrad X φ y j) U := fun j ↦ by
      simpa [classicalXGrad_apply] using hDφ_cd.clm_apply (hX j)
    exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr hcoord))
  have hXφ_diff : DifferentiableAt ℝ (classicalXGrad X φ) x :=
    (hXφ_cd.differentiableOn one_ne_zero x hx).differentiableAt (hU.mem_nhds hx)
  have hq : (x, φ x, classicalXGrad X φ x) ∈
      U ×ˢ ((Set.univ : Set ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin m)))) :=
    ⟨hx, mem_univ _, mem_univ _⟩
  have hfq_diff : DifferentiableAt ℝ f (x, φ x, classicalXGrad X φ x) :=
    (hf.differentiableOn one_ne_zero _ hq).differentiableAt (hOpen.mem_nhds hq)
  have hmap : HasFDerivAt (fun y ↦ (y, φ y, classicalXGrad X φ y))
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod
        ((fderiv ℝ φ x).prod (fderiv ℝ (classicalXGrad X φ) x))) x :=
    (hasFDerivAt_id x).prodMk (hφ_diff.hasFDerivAt.prodMk hXφ_diff.hasFDerivAt)
  have hcomp := hfq_diff.hasFDerivAt.comp x hmap
  have hcomp_eq : (f ∘ fun y ↦ (y, φ y, classicalXGrad X φ y)) =
      fun y ↦ f (y, φ y, classicalXGrad X φ y) := rfl
  rw [classicalXGrad_apply, ← hcomp_eq, hcomp.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.prod_apply]
  rw [fderiv_hamiltonian_apply hfq_diff]
  have hx_term : ⟪partialX f (x, φ x, classicalXGrad X φ x), X i x⟫_ℝ =
      horizGradX f X (x, φ x, classicalXGrad X φ x) i := by
    have hslice : HasFDerivAt (fun y ↦ f (y, φ x, classicalXGrad X φ x))
        ((fderiv ℝ f (x, φ x, classicalXGrad X φ x)).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (ℝ × EuclideanSpace ℝ (Fin m))))
        x :=
      hfq_diff.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x (φ x, classicalXGrad X φ x))
    rw [horizGradX_apply, classicalXGrad_apply, hslice.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply, fderiv_hamiltonian_apply hfq_diff]
    simp
  have hp_term : ⟪partialP f (x, φ x, classicalXGrad X φ x),
      fderiv ℝ (classicalXGrad X φ) x (X i x)⟫_ℝ =
      ∑ j : Fin m, partialP f (x, φ x, classicalXGrad X φ x) j *
        fderiv ℝ (fun y ↦ fderiv ℝ φ y (X j y)) x (X i x) := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let projJ : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
      (PiLp.proj 2 (fun _ : Fin m ↦ ℝ) j).toContinuousLinearMap
    have hproj : HasFDerivAt (fun y ↦ projJ (classicalXGrad X φ y))
        (projJ.comp (fderiv ℝ (classicalXGrad X φ) x)) x :=
      projJ.hasFDerivAt.comp x hXφ_diff.hasFDerivAt
    have hfj : fderiv ℝ (classicalXGrad X φ) x (X i x) j =
        fderiv ℝ (fun y ↦ fderiv ℝ φ y (X j y)) x (X i x) := by
      have heq : (fun y ↦ projJ (classicalXGrad X φ y)) = fun y ↦ fderiv ℝ φ y (X j y) := rfl
      rw [← heq, hproj.fderiv]
      rfl
    rw [hfj, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hx_term, hp_term]
  rfl

/-- An operator `A(x, s, p, Z)` is horizontally elliptic on `U` if `A(x, s, p, Z) ≤ A(x, s, p, Y)`
whenever `Y, Z` are symmetric `m × m` matrices with `Z - Y` positive semidefinite. -/
@[expose] def IsHorizontallyElliptic (U : Set (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) ×
      Matrix (Fin m) (Fin m) ℝ → ℝ) : Prop :=
  ∀ x ∈ U, ∀ s p, ∀ Y Z : Matrix (Fin m) (Fin m) ℝ,
    Y.IsSymm → Z.IsSymm → Matrix.PosSemidef (Z - Y) → A (x, s, p, Z) ≤ A (x, s, p, Y)

lemma isHorizontallyElliptic_def (U : Set (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) ×
      Matrix (Fin m) (Fin m) ℝ → ℝ) :
    IsHorizontallyElliptic U A =
      (∀ x ∈ U, ∀ s p, ∀ Y Z : Matrix (Fin m) (Fin m) ℝ,
        Y.IsSymm → Z.IsSymm → Matrix.PosSemidef (Z - Y) →
          A (x, s, p, Z) ≤ A (x, s, p, Y)) := rfl

@[simp, grind =]
lemma isHorizontallyElliptic_iff (U : Set (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) ×
      Matrix (Fin m) (Fin m) ℝ → ℝ) :
    IsHorizontallyElliptic U A ↔
      ∀ x ∈ U, ∀ s p, ∀ Y Z : Matrix (Fin m) (Fin m) ℝ,
        Y.IsSymm → Z.IsSymm → Matrix.PosSemidef (Z - Y) →
          A (x, s, p, Z) ≤ A (x, s, p, Y) := Iff.rfl

/-- The Carnot–Carathéodory Aronsson operator
`A_f(x, s, p, Z) = -(⟪Xf(x, s, p), D_p f⟫ + D_s f · ⟪p, D_p f⟫ + D_p f · Z · D_p fᵀ)`. -/
@[expose] noncomputable def aronssonOp
    (X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ)
    (q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) ×
      Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  -(⟪horizGradX f X (q.1, q.2.1, q.2.2.1), partialP f (q.1, q.2.1, q.2.2.1)⟫_ℝ +
    partialS f (q.1, q.2.1, q.2.2.1) *
      ⟪q.2.2.1, partialP f (q.1, q.2.1, q.2.2.1)⟫_ℝ +
    dotProduct (partialP f (q.1, q.2.1, q.2.2.1)).ofLp
      (q.2.2.2.mulVec (partialP f (q.1, q.2.1, q.2.2.1)).ofLp))

lemma aronssonOp_def
    (X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ)
    (q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) ×
      Matrix (Fin m) (Fin m) ℝ) :
    aronssonOp X f q =
      -(⟪horizGradX f X (q.1, q.2.1, q.2.2.1), partialP f (q.1, q.2.1, q.2.2.1)⟫_ℝ +
        partialS f (q.1, q.2.1, q.2.2.1) *
          ⟪q.2.2.1, partialP f (q.1, q.2.1, q.2.2.1)⟫_ℝ +
        dotProduct (partialP f (q.1, q.2.1, q.2.2.1)).ofLp
          (q.2.2.2.mulVec (partialP f (q.1, q.2.1, q.2.2.1)).ofLp)) := rfl

@[simp, grind =]
lemma aronssonOp_apply
    (X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) (p : EuclideanSpace ℝ (Fin m))
    (Z : Matrix (Fin m) (Fin m) ℝ) :
    aronssonOp X f (x, s, p, Z) =
      -(⟪horizGradX f X (x, s, p), partialP f (x, s, p)⟫_ℝ +
        partialS f (x, s, p) * ⟪p, partialP f (x, s, p)⟫_ℝ +
        dotProduct (partialP f (x, s, p)).ofLp
          (Z.mulVec (partialP f (x, s, p)).ofLp)) := rfl

/-- The Aronsson operator evaluated on a test function `φ` at `x`:
`A_f[φ](x) = A_f(x, φ(x), Xφ(x), X²φ(x))`. -/
@[expose] noncomputable def aronssonEval
    (X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  aronssonOp X f (x, φ x, classicalXGrad X φ x, horizHessian X φ x)

lemma aronssonEval_def
    (X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    aronssonEval X f φ x =
      aronssonOp X f (x, φ x, classicalXGrad X φ x, horizHessian X φ x) := rfl

/-- The Aronsson operator `aronssonOp X f` is horizontally elliptic on any `U`. -/
lemma isHorizontallyElliptic_aronssonOp
    (X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) :
    IsHorizontallyElliptic U (aronssonOp X f) := by
  intro x _ s p Y Z _ _ hZY
  simp only [aronssonOp_apply, neg_le_neg_iff, add_le_add_iff_left]
  have hnonneg : 0 ≤ dotProduct (partialP f (x, s, p)).ofLp
      ((Z - Y).mulVec (partialP f (x, s, p)).ofLp) := by
    simpa [star_trivial] using hZY.dotProduct_mulVec_nonneg (partialP f (x, s, p)).ofLp
  rw [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hnonneg
  exact hnonneg

/-- Continuity of `aronssonOp X f` on `U × ℝ × ℝᵐ × ℝ^{m × m}` when `U` is open, `X` is
continuous on `U`, and `f` is `C¹` on `U × ℝ × ℝᵐ`. -/
lemma continuousOn_aronssonOp (hU : IsOpen U) (hX : ∀ j, ContinuousOn (X j) U)
    (hf : ContDiffOn ℝ 1 f (U ×ˢ (Set.univ ×ˢ Set.univ))) :
    ContinuousOn (aronssonOp X f) (U ×ˢ (Set.univ ×ˢ (Set.univ ×ˢ Set.univ))) := by
  obtain ⟨_, hS, hP⟩ := continuousOn_partials hU hf
  have hHX := continuousOn_horizGradX hU hX hf
  let proj : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) × Matrix (Fin m) (Fin m) ℝ →
      EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) :=
    fun q ↦ (q.1, q.2.1, q.2.2.1)
  have hproj_cont : Continuous proj :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd |>.prodMk
      (continuous_fst.comp (continuous_snd.comp continuous_snd)))
  have hmaps : MapsTo proj (U ×ˢ (Set.univ ×ˢ (Set.univ ×ˢ Set.univ)))
      (U ×ˢ (Set.univ ×ˢ Set.univ)) := fun q hq ↦ ⟨hq.1, mem_univ _, mem_univ _⟩
  have hHX' := hHX.comp hproj_cont.continuousOn hmaps
  have hS' := hS.comp hproj_cont.continuousOn hmaps
  have hP' := hP.comp hproj_cont.continuousOn hmaps
  have hp_cont : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) ×
          Matrix (Fin m) (Fin m) ℝ ↦ q.2.2.1)
      (U ×ˢ (Set.univ ×ˢ (Set.univ ×ˢ Set.univ))) :=
    (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousOn
  have hZ_cont : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) ×
          Matrix (Fin m) (Fin m) ℝ ↦ q.2.2.2)
      (U ×ˢ (Set.univ ×ˢ (Set.univ ×ˢ Set.univ))) :=
    (continuous_snd.comp (continuous_snd.comp continuous_snd)).continuousOn
  have hquad : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) ×
          Matrix (Fin m) (Fin m) ℝ ↦
        dotProduct (partialP f (proj q)).ofLp (q.2.2.2.mulVec (partialP f (proj q)).ofLp))
      (U ×ˢ (Set.univ ×ˢ (Set.univ ×ˢ Set.univ))) := by
    have hPi : ∀ i : Fin m, ContinuousOn (fun q ↦ (partialP f (proj q)).ofLp i)
        (U ×ˢ (Set.univ ×ˢ (Set.univ ×ˢ Set.univ))) := fun i ↦
      ((continuous_apply i).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).continuous).comp_continuousOn hP'
    have hZij : ∀ i j : Fin m, ContinuousOn
        (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) ×
            Matrix (Fin m) (Fin m) ℝ ↦ q.2.2.2 i j)
        (U ×ˢ (Set.univ ×ˢ (Set.univ ×ˢ Set.univ))) := fun i j ↦
      ((continuous_apply j).comp
        (continuous_apply i :
          Continuous fun M : Matrix (Fin m) (Fin m) ℝ ↦ M i)).comp_continuousOn hZ_cont
    have hsum : ∀ s : Finset (Fin m), ContinuousOn
        (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) ×
            Matrix (Fin m) (Fin m) ℝ ↦
          ∑ i ∈ s, (partialP f (proj q)).ofLp i *
            ∑ j : Fin m, q.2.2.2 i j * (partialP f (proj q)).ofLp j)
        (U ×ˢ (Set.univ ×ˢ (Set.univ ×ˢ Set.univ))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [continuousOn_const]
      | insert i s hi hs =>
          have hmul : ∀ t : Finset (Fin m), ContinuousOn
              (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) ×
                  Matrix (Fin m) (Fin m) ℝ ↦
                ∑ j ∈ t, q.2.2.2 i j * (partialP f (proj q)).ofLp j)
              (U ×ˢ (Set.univ ×ˢ (Set.univ ×ˢ Set.univ))) := by
            intro t
            induction t using Finset.induction_on with
            | empty => simp [continuousOn_const]
            | insert j t hj ht =>
                simp_rw [Finset.sum_insert hj]
                exact ((hZij i j).mul (hPi j)).add ht
          simp_rw [Finset.sum_insert hi]
          exact ((hPi i).mul (hmul Finset.univ)).add hs
    simpa [dotProduct, Matrix.mulVec] using hsum Finset.univ
  have hfull : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) ×
          Matrix (Fin m) (Fin m) ℝ ↦
        -(⟪horizGradX f X (proj q), partialP f (proj q)⟫_ℝ +
          partialS f (proj q) * ⟪q.2.2.1, partialP f (proj q)⟫_ℝ +
          dotProduct (partialP f (proj q)).ofLp (q.2.2.2.mulVec (partialP f (proj q)).ofLp)))
      (U ×ˢ (Set.univ ×ˢ (Set.univ ×ˢ Set.univ))) :=
    (((hHX'.inner hP').add (hS'.mul (hp_cont.inner hP'))).add hquad).neg
  exact hfull.congr fun q _ ↦ rfl

/-- Expanded formula for the Aronsson operator evaluated on `φ ∈ C²(U)`:
`A_f[φ](x) = -⟪X(y ↦ f(y, φ y, Xφ y))(x), D_p f(x, φ x, Xφ x)⟫`. -/
lemma aronssonEval_eq_neg_inner_classicalXGrad (hU : IsOpen U) (hX : ∀ j, ContDiffOn ℝ 1 (X j) U)
    (hf : ContDiffOn ℝ 1 f (U ×ˢ (Set.univ ×ˢ Set.univ)))
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiffOn ℝ 2 φ U)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    aronssonEval X f φ x =
      -⟪classicalXGrad X (fun y ↦ f (y, φ y, classicalXGrad X φ y)) x,
        partialP f (x, φ x, classicalXGrad X φ x)⟫_ℝ := by
  rw [aronssonEval_def, aronssonOp_apply]
  congr 1
  set p := classicalXGrad X φ x
  set dp := partialP f (x, φ x, p)
  have hquad : dotProduct dp.ofLp ((horizHessian X φ x).mulVec dp.ofLp) =
      ∑ i : Fin m, ∑ j : Fin m, dp i * dp j * fderiv ℝ (fun y ↦ fderiv ℝ φ y (X j y)) x (X i x) :=
    horizHessian_quadratic X φ x dp.ofLp
  rw [hquad]
  have hinner : ⟪classicalXGrad X (fun y ↦ f (y, φ y, classicalXGrad X φ y)) x, dp⟫_ℝ =
      ∑ i : Fin m,
        (horizGradX f X (x, φ x, p) i + partialS f (x, φ x, p) * p i +
          ∑ j : Fin m, dp j * fderiv ℝ (fun y ↦ fderiv ℝ φ y (X j y)) x (X i x)) * dp i := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [classicalXGrad_comp_hamiltonian hU hX hf hφ hx i, RCLike.inner_apply', conj_trivial]
  rw [hinner]
  simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  rw [PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [RCLike.inner_apply', conj_trivial]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [RCLike.inner_apply', conj_trivial]
      ring
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Negation-reflection symmetry of `aronssonEval`:
`aronssonEval X (reflectHamiltonian f) (-φ) x = -aronssonEval X f φ x`. -/
lemma aronssonEval_reflect_neg (hU : IsOpen U) (hX : ∀ j, ContDiffOn ℝ 1 (X j) U)
    (hf : ContDiffOn ℝ 1 f (U ×ˢ (Set.univ ×ˢ Set.univ)))
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiffOn ℝ 2 φ U)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    aronssonEval X (reflectHamiltonian f) (-φ) x = -aronssonEval X f φ x := by
  have hf' : ContDiffOn ℝ 1 (reflectHamiltonian f) (U ×ˢ (Set.univ ×ˢ Set.univ)) := by
    have hmap : ContDiff ℝ 1
        (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) ↦
          (q.1, -q.2.1, -q.2.2)) :=
      contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).neg.prodMk
        (contDiff_snd.comp contDiff_snd).neg)
    exact hf.comp hmap.contDiffOn fun q hq ↦ ⟨hq.1, mem_univ _, mem_univ _⟩
  have h1 := aronssonEval_eq_neg_inner_classicalXGrad hU hX hf' hφ.neg hx
  have h2 := aronssonEval_eq_neg_inner_classicalXGrad hU hX hf hφ hx
  have hcomp : (fun y ↦ reflectHamiltonian f (y, -φ y, classicalXGrad X (fun x ↦ -φ x) y)) =
      fun y ↦ f (y, φ y, classicalXGrad X φ y) := by
    ext y
    have hneg : classicalXGrad X (fun x ↦ -φ x) y = -classicalXGrad X φ y :=
      classicalXGrad_neg X φ y
    simp [reflectHamiltonian_apply, hneg]
  rw [hcomp] at h1
  have hnegx : classicalXGrad X (fun x ↦ -φ x) x = -classicalXGrad X φ x :=
    classicalXGrad_neg X φ x
  rw [hnegx, partialP_reflect, neg_neg, neg_neg, inner_neg_right] at h1
  change aronssonEval X (reflectHamiltonian f) (fun x ↦ -φ x) x = _
  linarith

end AronssonOperator

/-! ### Viscosity Subsolutions, Supersolutions, and Solutions -/

section ViscositySolutions

variable {X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
variable {f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ}
variable {U : Set (EuclideanSpace ℝ (Fin n))}
variable {u φ : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}

/-- `φ` touches `u` from above at `x₀` if `φ x₀ = u x₀` and `u x ≤ φ x` on a neighborhood
of `x₀`. -/
@[expose] def TouchesFromAboveAt (_U : Set (EuclideanSpace ℝ (Fin n)))
    (u φ : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) : Prop :=
  φ x₀ = u x₀ ∧ ∀ᶠ x in 𝓝 x₀, u x ≤ φ x

lemma touchesFromAboveAt_def (U : Set (EuclideanSpace ℝ (Fin n)))
    (u φ : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    TouchesFromAboveAt U u φ x₀ = (φ x₀ = u x₀ ∧ ∀ᶠ x in 𝓝 x₀, u x ≤ φ x) := rfl

@[simp, grind =]
lemma touchesFromAboveAt_iff (U : Set (EuclideanSpace ℝ (Fin n)))
    (u φ : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    TouchesFromAboveAt U u φ x₀ ↔ φ x₀ = u x₀ ∧ ∀ᶠ x in 𝓝 x₀, u x ≤ φ x := Iff.rfl

/-- `φ` touches `u` from below at `x₀` if `φ x₀ = u x₀` and `φ x ≤ u x` on a neighborhood
of `x₀`. -/
@[expose] def TouchesFromBelowAt (_U : Set (EuclideanSpace ℝ (Fin n)))
    (u φ : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) : Prop :=
  φ x₀ = u x₀ ∧ ∀ᶠ x in 𝓝 x₀, φ x ≤ u x

lemma touchesFromBelowAt_def (U : Set (EuclideanSpace ℝ (Fin n)))
    (u φ : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    TouchesFromBelowAt U u φ x₀ = (φ x₀ = u x₀ ∧ ∀ᶠ x in 𝓝 x₀, φ x ≤ u x) := rfl

@[simp, grind =]
lemma touchesFromBelowAt_iff (U : Set (EuclideanSpace ℝ (Fin n)))
    (u φ : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    TouchesFromBelowAt U u φ x₀ ↔ φ x₀ = u x₀ ∧ ∀ᶠ x in 𝓝 x₀, φ x ≤ u x := Iff.rfl

/-- Negation duality between `TouchesFromBelowAt` and `TouchesFromAboveAt`. -/
lemma touchesFromBelowAt_iff_neg :
    TouchesFromBelowAt U u φ x₀ ↔ TouchesFromAboveAt U (-u) (-φ) x₀ := by
  simp only [touchesFromBelowAt_iff, touchesFromAboveAt_iff, Pi.neg_apply, neg_inj,
    neg_le_neg_iff]

/-- `u` is a viscosity subsolution to the Aronsson equation `A_f[u] = 0` on `U` if `u` is
continuous on `U` and `A_f[φ](x₀) ≤ 0` whenever `φ ∈ C²(U)` touches `u` from above at
`x₀ ∈ U`. -/
@[expose] def IsViscositySubsolution
    (X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContinuousOn u U ∧ ∀ x₀ ∈ U, ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ,
    ContDiffOn ℝ 2 φ U → TouchesFromAboveAt U u φ x₀ → aronssonEval X f φ x₀ ≤ 0

lemma isViscositySubsolution_def
    (X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsViscositySubsolution X U f u =
      (ContinuousOn u U ∧ ∀ x₀ ∈ U, ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ 2 φ U → TouchesFromAboveAt U u φ x₀ → aronssonEval X f φ x₀ ≤ 0) := rfl

@[simp, grind =]
lemma isViscositySubsolution_iff
    (X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsViscositySubsolution X U f u ↔
      ContinuousOn u U ∧ ∀ x₀ ∈ U, ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ 2 φ U → TouchesFromAboveAt U u φ x₀ → aronssonEval X f φ x₀ ≤ 0 := Iff.rfl

/-- `u` is a viscosity supersolution to the Aronsson equation `A_f[u] = 0` on `U` if `u` is
continuous on `U` and `0 ≤ A_f[φ](x₀)` whenever `φ ∈ C²(U)` touches `u` from below at
`x₀ ∈ U`. -/
@[expose] def IsViscositySupersolution
    (X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContinuousOn u U ∧ ∀ x₀ ∈ U, ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ,
    ContDiffOn ℝ 2 φ U → TouchesFromBelowAt U u φ x₀ → 0 ≤ aronssonEval X f φ x₀

lemma isViscositySupersolution_def
    (X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsViscositySupersolution X U f u =
      (ContinuousOn u U ∧ ∀ x₀ ∈ U, ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ 2 φ U → TouchesFromBelowAt U u φ x₀ → 0 ≤ aronssonEval X f φ x₀) := rfl

@[simp, grind =]
lemma isViscositySupersolution_iff
    (X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsViscositySupersolution X U f u ↔
      ContinuousOn u U ∧ ∀ x₀ ∈ U, ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ 2 φ U → TouchesFromBelowAt U u φ x₀ → 0 ≤ aronssonEval X f φ x₀ := Iff.rfl

/-- `u` is a viscosity solution to the Aronsson equation `A_f[u] = 0` on `U` if it is both a
viscosity subsolution and a viscosity supersolution. -/
@[expose] def IsViscositySolution
    (X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsViscositySubsolution X U f u ∧ IsViscositySupersolution X U f u

lemma isViscositySolution_def
    (X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsViscositySolution X U f u =
      (IsViscositySubsolution X U f u ∧ IsViscositySupersolution X U f u) := rfl

@[simp, grind =]
lemma isViscositySolution_iff
    (X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsViscositySolution X U f u ↔
      IsViscositySubsolution X U f u ∧ IsViscositySupersolution X U f u := Iff.rfl

/-- Symmetry equivalence for viscosity supersolutions: `u` is a viscosity supersolution for `f` iff
`-u` is a viscosity subsolution for `reflectHamiltonian f`. -/
lemma isViscositySupersolution_iff_neg_subsolution_reflect
    (hU : IsOpen U) (hX : ∀ j, ContDiffOn ℝ 1 (X j) U)
    (hf : ContDiffOn ℝ 1 f (U ×ˢ (Set.univ ×ˢ Set.univ))) :
    IsViscositySupersolution X U f u ↔
      IsViscositySubsolution X U (reflectHamiltonian f) (-u) := by
  constructor
  · rintro ⟨hu_cont, hsup⟩
    refine ⟨hu_cont.neg, fun x₀ hx₀ ψ hψ htouch ↦ ?_⟩
    have hψ_neg : ContDiffOn ℝ 2 (-ψ) U := hψ.neg
    have htouch_below : TouchesFromBelowAt U u (-ψ) x₀ := by
      rw [touchesFromBelowAt_iff_neg, neg_neg]
      exact htouch
    have hge := hsup x₀ hx₀ (-ψ) hψ_neg htouch_below
    have hsym := aronssonEval_reflect_neg hU hX hf hψ_neg hx₀
    rw [neg_neg] at hsym
    linarith
  · rintro ⟨hu_cont, hsub⟩
    refine ⟨by simpa using hu_cont.neg, fun x₀ hx₀ φ hφ htouch ↦ ?_⟩
    have hφ_neg : ContDiffOn ℝ 2 (-φ) U := hφ.neg
    have htouch_above : TouchesFromAboveAt U (-u) (-φ) x₀ :=
      touchesFromBelowAt_iff_neg.mp htouch
    have hle := hsub x₀ hx₀ (-φ) hφ_neg htouch_above
    have hsym := aronssonEval_reflect_neg hU hX hf hφ hx₀
    linarith

end ViscositySolutions

end Papers.arxiv_2202_14008
