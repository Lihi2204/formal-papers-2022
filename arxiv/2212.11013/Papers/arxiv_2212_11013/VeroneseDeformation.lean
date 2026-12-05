module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wojciech Kryński, "Deformations of
   dispersionless Lax systems", arXiv:2212.11013 (v1), https://arxiv.org/abs/2212.11013.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11013.Hirota
public import Papers.arxiv_2212_11013.TwistorDeformation
public import Papers.arxiv_2212_11013.VeroneseWeb
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Deformed Hirota Equation and Twistor Coordinate Deformations

This module formalizes the deformed dispersionless Hirota equation with non-constant spectral
functions $\Lambda_i(x^i)$, its Nijenhuis point-transformation reduction, the twistor coordinate
deformation theorems for higher-dimensional Veronese webs and the deformed Hirota equation, the
induced-coordinates bridge to the Veronese parameter 1-form kernel condition, and global 3D
realization and singular Nijenhuis witnesses from Wojciech Kryński, *Deformations of
dispersionless Lax systems* (`arXiv:2212.11013v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_11013.deformedHirotaResidual`,
  `Papers.arxiv_2212_11013.IsDeformedHirotaSolutionOn`,
  `Papers.arxiv_2212_11013.deformedHirotaLaxPair`,
  `Papers.arxiv_2212_11013.deformedHirotaLaxOperator`,
  `Papers.arxiv_2212_11013.isLocalLaxOperator_deformedHirotaLaxOperator`,
  `Papers.arxiv_2212_11013.lieBracket_deformedHirotaLaxPair`,
  `Papers.arxiv_2212_11013.isDeformedHirotaSolutionOn_iff_lieBracket_mem_span`,
  `Papers.arxiv_2212_11013.isDeformedHirotaSolutionOn_iff_isLaxSolutionOn`,
  `Papers.arxiv_2212_11013.deformedHirotaResidual_comp_diag`: deformed Hirota PDE, Lax pair,
  Lie-bracket and `IsLaxSolutionOn` equivalences (including singular Nijenhuis points
  $\Lambda_i' = 0$), and Nijenhuis point-transformation identity.
* `Papers.arxiv_2212_11013.veroneseOneForm_pullback_eq`,
  `Papers.arxiv_2212_11013.veroneseOneForm_ker_of_isInducedCoordinates`,
  `Papers.arxiv_2212_11013.veroneseWeb_twistor_deformation`,
  `Papers.arxiv_2212_11013.veroneseWeb_twistor_deformation_of_isInducedCoordinates`,
  `Papers.arxiv_2212_11013.deformedHirota_twistor_deformation`: twistor coordinate deformation
  for higher-dimensional Veronese webs and the deformed Hirota equation, plus the bridge from
  `IsInducedCoordinates`.
* `Papers.arxiv_2212_11013.isDeformation_veroneseLinearLax`,
  `Papers.arxiv_2212_11013.exists_smooth_deformedHirota_singular_nijenhuis`: global 3D
  realization of `IsDeformation` and global smooth witness with singular Nijenhuis points.

## Source correspondence

* `deformations.tex`, lines 225–244 (§3.1, deformed Hirota
  equation, Nijenhuis point transformation, and singular points $\lambda_i' = 0$).
* `deformations.tex`, lines 271–281 (§3.2, deformed Veronese
  webs and coordinate deformations).

## Formalization notes

None for the deformed Hirota equation and twistor coordinate deformation statements beyond the
repeated-index transcription discrepancy in the higher-dimensional Veronese web PDE (§3.2,
lines 250 and 273) resolved by `veroneseWebResidual` in `VeroneseWeb.lean`; see
`Papers/arxiv_2212_11013/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2212_11013

open Filter Function Module Set Topology
open scoped ContDiff Manifold Topology

/-! ### Deformed Hirota equation and Nijenhuis point transformation -/

section DeformedHirota

/-- Deformed dispersionless Hirota equation residual:
`(Λ_2(x^2) - Λ_3(x^3)) u_1 u_{23} + (Λ_3(x^3) - Λ_1(x^1)) u_2 u_{13} +
 (Λ_1(x^1) - Λ_2(x^2)) u_3 u_{12}`. -/
noncomputable def deformedHirotaResidual (Λ : Fin 3 → ℝ → ℝ) (u : (Fin 3 → ℝ) → ℝ)
    (x : Fin 3 → ℝ) : ℝ :=
  (Λ 1 (x 1) - Λ 2 (x 2)) * coordDeriv 0 u x * coordDeriv2 1 2 u x +
    (Λ 2 (x 2) - Λ 0 (x 0)) * coordDeriv 1 u x * coordDeriv2 0 2 u x +
    (Λ 0 (x 0) - Λ 1 (x 1)) * coordDeriv 2 u x * coordDeriv2 0 1 u x

/-- Unapplied definitional equation for `deformedHirotaResidual`. -/
theorem deformedHirotaResidual_def (Λ : Fin 3 → ℝ → ℝ) (u : (Fin 3 → ℝ) → ℝ) :
    deformedHirotaResidual Λ u = fun x ↦
      (Λ 1 (x 1) - Λ 2 (x 2)) * coordDeriv 0 u x * coordDeriv2 1 2 u x +
        (Λ 2 (x 2) - Λ 0 (x 0)) * coordDeriv 1 u x * coordDeriv2 0 2 u x +
        (Λ 0 (x 0) - Λ 1 (x 1)) * coordDeriv 2 u x * coordDeriv2 0 1 u x := by
  rfl

/-- Pointwise evaluation formula for `deformedHirotaResidual`. -/
@[simp]
theorem deformedHirotaResidual_apply (Λ : Fin 3 → ℝ → ℝ) (u : (Fin 3 → ℝ) → ℝ)
    (x : Fin 3 → ℝ) :
    deformedHirotaResidual Λ u x =
      (Λ 1 (x 1) - Λ 2 (x 2)) * coordDeriv 0 u x * coordDeriv2 1 2 u x +
        (Λ 2 (x 2) - Λ 0 (x 0)) * coordDeriv 1 u x * coordDeriv2 0 2 u x +
        (Λ 0 (x 0) - Λ 1 (x 1)) * coordDeriv 2 u x * coordDeriv2 0 1 u x := by
  rfl

/-- `deformedHirotaResidual` coincides with the `(0, 1, 2)` component of
`veroneseWebResidual`. -/
theorem deformedHirotaResidual_eq_veronese (Λ : Fin 3 → ℝ → ℝ) (u : (Fin 3 → ℝ) → ℝ)
    (x : Fin 3 → ℝ) :
    deformedHirotaResidual Λ u x = veroneseWebResidual Λ u 0 1 2 x := by
  simp only [deformedHirotaResidual_apply, veroneseWebResidual_apply]; ring

/-- `u` solves the deformed Hirota equation with spectral functions `Λ` on `U ⊆ ℝ^3`. -/
def IsDeformedHirotaSolutionOn (Λ : Fin 3 → ℝ → ℝ) (U : Set (Fin 3 → ℝ))
    (u : (Fin 3 → ℝ) → ℝ) : Prop :=
  ∀ x ∈ U, deformedHirotaResidual Λ u x = 0

/-- Definitional equivalence for `IsDeformedHirotaSolutionOn`. -/
theorem isDeformedHirotaSolutionOn_def (Λ : Fin 3 → ℝ → ℝ) (U : Set (Fin 3 → ℝ))
    (u : (Fin 3 → ℝ) → ℝ) :
    IsDeformedHirotaSolutionOn Λ U u ↔ ∀ x ∈ U, deformedHirotaResidual Λ u x = 0 := by
  rfl

/-- Characterization of `IsDeformedHirotaSolutionOn` as pointwise vanishing of
`deformedHirotaResidual`. -/
@[simp]
theorem isDeformedHirotaSolutionOn_iff (Λ : Fin 3 → ℝ → ℝ) (U : Set (Fin 3 → ℝ))
    (u : (Fin 3 → ℝ) → ℝ) :
    IsDeformedHirotaSolutionOn Λ U u ↔ ∀ x ∈ U, deformedHirotaResidual Λ u x = 0 := by
  rfl

/-- Lax pair `(L_0, L_1)` for the deformed Hirota equation with spectral functions `Λ_i(x^i)`. -/
noncomputable def deformedHirotaLaxPair (Λ : Fin 3 → ℝ → ℝ) (u : (Fin 3 → ℝ) → ℝ) :
    Fin 2 → ((Fin 3 → ℝ) × ℝ) → ((Fin 3 → ℝ) × ℝ)
  | 0 => veroneseLaxOperator Λ u 2
  | 1 => veroneseLaxOperator Λ u 1

/-- Unapplied definitional equation for `deformedHirotaLaxPair`. -/
theorem deformedHirotaLaxPair_def (Λ : Fin 3 → ℝ → ℝ) (u : (Fin 3 → ℝ) → ℝ) :
    deformedHirotaLaxPair Λ u = fun i ↦
      if i = 0 then veroneseLaxOperator Λ u 2 else veroneseLaxOperator Λ u 1 := by
  ext i p : 2
  fin_cases i <;> rfl

/-- First generator of `deformedHirotaLaxPair`. -/
@[simp]
theorem deformedHirotaLaxPair_zero (Λ : Fin 3 → ℝ → ℝ) (u : (Fin 3 → ℝ) → ℝ) :
    deformedHirotaLaxPair Λ u 0 = veroneseLaxOperator Λ u 2 := by
  rfl

/-- Second generator of `deformedHirotaLaxPair`. -/
@[simp]
theorem deformedHirotaLaxPair_one (Λ : Fin 3 → ℝ → ℝ) (u : (Fin 3 → ℝ) → ℝ) :
    deformedHirotaLaxPair Λ u 1 = veroneseLaxOperator Λ u 1 := by
  rfl

/-- The spectral-parameter component of `deformedHirotaLaxPair` vanishes identically. -/
@[simp]
theorem deformedHirotaLaxPair_snd (Λ : Fin 3 → ℝ → ℝ) (u : (Fin 3 → ℝ) → ℝ) (i : Fin 2)
    (p : (Fin 3 → ℝ) × ℝ) :
    (deformedHirotaLaxPair Λ u i p).2 = 0 := by
  fin_cases i <;> exact veroneseLaxOperator_snd Λ u _ p

/-- Bundle-section Lax operator for the deformed Hirota equation on `(Fin 3 → ℝ) × ℝ`. -/
noncomputable def deformedHirotaLaxOperator (Λ : Fin 3 → ℝ → ℝ) (i : Fin 2)
    (s : ((Fin 3 → ℝ) × ℝ) → ℝ) :
    ∀ p : (Fin 3 → ℝ) × ℝ, TangentSpace 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) p :=
  fun p ↦ deformedHirotaLaxPair Λ (fun y ↦ s (y, p.2)) i p

/-- Unapplied definitional equation for `deformedHirotaLaxOperator`. -/
theorem deformedHirotaLaxOperator_def (Λ : Fin 3 → ℝ → ℝ) (i : Fin 2)
    (s : ((Fin 3 → ℝ) × ℝ) → ℝ) :
    deformedHirotaLaxOperator Λ i s = fun p : (Fin 3 → ℝ) × ℝ ↦
      (deformedHirotaLaxPair Λ (fun y ↦ s (y, p.2)) i p :
        TangentSpace 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) p) := by
  rfl

/-- Pointwise evaluation formula for `deformedHirotaLaxOperator`. -/
@[simp]
theorem deformedHirotaLaxOperator_apply (Λ : Fin 3 → ℝ → ℝ) (i : Fin 2)
    (s : ((Fin 3 → ℝ) × ℝ) → ℝ) (p : (Fin 3 → ℝ) × ℝ) :
    deformedHirotaLaxOperator Λ i s p =
      (deformedHirotaLaxPair Λ (fun y ↦ s (y, p.2)) i p :
        TangentSpace 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) p) := by
  rfl

/-- Evaluating `deformedHirotaLaxOperator` on a pullback section recovers
`deformedHirotaLaxPair`. -/
@[simp]
theorem deformedHirotaLaxOperator_pullbackBundleSection (Λ : Fin 3 → ℝ → ℝ) (i : Fin 2)
    (u : (Fin 3 → ℝ) → ℝ) :
    deformedHirotaLaxOperator Λ i (pullbackBundleSection Prod.fst u) =
      deformedHirotaLaxPair Λ u i := by
  ext p : 1
  dsimp only [deformedHirotaLaxOperator]
  simp only [pullbackBundleSection_apply]
  rfl

/-- Locality of `deformedHirotaLaxOperator`. -/
theorem isLocalLaxOperator_deformedHirotaLaxOperator (Λ : Fin 3 → ℝ → ℝ) (i : Fin 2) :
    IsLocalLaxOperator (IB := 𝓘(ℝ, (Fin 3 → ℝ) × ℝ)) (deformedHirotaLaxOperator Λ i) := by
  rw [isLocalLaxOperator_def]
  intro s₁ s₂ p hs
  have hloc : ∀ k : Fin 3,
      veroneseBundleLaxOperator Λ k s₁ p = veroneseBundleLaxOperator Λ k s₂ p :=
    fun k ↦ (isLocalLaxOperator_def _).mp (isLocalLaxOperator_veroneseBundleLaxOperator Λ k) hs
  simp only [veroneseBundleLaxOperator_apply] at hloc
  fin_cases i
  · exact hloc 2
  · exact hloc 1

/-- Exact Lie bracket formula for `deformedHirotaLaxPair`, valid for arbitrary `C^1` functions
`Λ_i` including singular Nijenhuis points `Λ_i'(x^i) = 0`. -/
theorem lieBracket_deformedHirotaLaxPair {Λ : Fin 3 → ℝ → ℝ} {u : (Fin 3 → ℝ) → ℝ}
    {x : Fin 3 → ℝ} (hu : ContDiffAt ℝ 2 u x) (hu0 : coordDeriv 0 u x ≠ 0)
    (hΛ : ∀ k, DifferentiableAt ℝ (Λ k) (x k)) (μ : ℝ) :
    VectorField.lieBracket ℝ (deformedHirotaLaxPair Λ u 0)
        (deformedHirotaLaxPair Λ u 1) (x, μ) =
      ((-(((μ - Λ 0 (x 0)) / (coordDeriv 0 u x) ^ 2) *
        deformedHirotaResidual Λ u x)) • stdBasisVec 0, 0) := by
  rw [deformedHirotaLaxPair_zero, deformedHirotaLaxPair_one,
    lieBracket_veroneseLaxOperator hu hu0 hΛ 2 1 μ]
  congr 2
  rw [veroneseWebResidual_apply, deformedHirotaResidual_apply,
    coordDeriv2_comm 2 1 hu (le_refl 2)]
  ring

private theorem deformedHirotaLaxPair_span_eq_veronese {Λ : Fin 3 → ℝ → ℝ}
    {u : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} (hu0 : coordDeriv 0 u x ≠ 0) (μ : ℝ) :
    Submodule.span ℝ (Set.range fun i ↦ deformedHirotaLaxPair Λ u i (x, μ)) =
      Submodule.span ℝ (Set.range fun k ↦ veroneseLaxOperator Λ u k (x, μ)) := by
  apply le_antisymm
  · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
    fin_cases i <;> [exact Submodule.subset_span ⟨2, rfl⟩; exact Submodule.subset_span ⟨1, rfl⟩]
  · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; fin_cases k
    · simp only [Fin.zero_eta]
      have h0 : veroneseLaxOperator Λ u 0 (x, μ) = 0 := by
        ext r : 2 <;> simp [veroneseLaxOperator_apply, div_self hu0]
      rw [h0]; exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨1, rfl⟩
    · exact Submodule.subset_span ⟨0, rfl⟩

/-- On any set `U ⊆ ℝ^3` where `u` is `C^2` with `u_1 ≠ 0` and `Λ_i` are `C^1` (allowing
Nijenhuis singular points `Λ_i'(x^i) = 0`), `IsDeformedHirotaSolutionOn Λ U u` holds iff
`[L_0(u), L_1(u)] ∈ span {L_0(u), L_1(u)}` on `U × ℝ`. -/
theorem isDeformedHirotaSolutionOn_iff_lieBracket_mem_span {Λ : Fin 3 → ℝ → ℝ}
    {U : Set (Fin 3 → ℝ)} {u : (Fin 3 → ℝ) → ℝ}
    (hu : ∀ x ∈ U, ContDiffAt ℝ 2 u x) (hu0 : ∀ x ∈ U, coordDeriv 0 u x ≠ 0)
    (hΛ : ∀ x ∈ U, ∀ k, DifferentiableAt ℝ (Λ k) (x k)) :
    IsDeformedHirotaSolutionOn Λ U u ↔
      ∀ x ∈ U, ∀ μ : ℝ,
        VectorField.lieBracket ℝ (deformedHirotaLaxPair Λ u 0)
          (deformedHirotaLaxPair Λ u 1) (x, μ) ∈
          Submodule.span ℝ (Set.range fun i ↦ deformedHirotaLaxPair Λ u i (x, μ)) := by
  constructor
  · intro hsol x hx μ
    rw [lieBracket_deformedHirotaLaxPair (hu x hx) (hu0 x hx) (hΛ x hx) μ, hsol x hx]
    simp only [mul_zero, neg_zero, zero_smul]; exact Submodule.zero_mem _
  · intro hbr x hx
    rcases exists_gt_sum_abs (fun m ↦ Λ m (x m)) with ⟨μ, hμ_ne⟩
    have hmem := hbr x hx μ
    rw [deformedHirotaLaxPair_span_eq_veronese (hu0 x hx) μ,
      lieBracket_deformedHirotaLaxPair (hu x hx) (hu0 x hx) (hΛ x hx) μ] at hmem
    have hr := e0_mem_veroneseLaxOperator_span_eq_zero (hu0 x hx) (fun m ↦ hμ_ne m.succ) hmem
    exact (mul_eq_zero.mp (neg_eq_zero.mp hr)).resolve_left
      (div_ne_zero (hμ_ne 0) (pow_ne_zero 2 (hu0 x hx)))

private theorem isDeformedHirotaSolutionOn_iff_veroneseWebResidual_zero {Λ : Fin 3 → ℝ → ℝ}
    {U : Set (Fin 3 → ℝ)} (hU : IsOpen U) {u : (Fin 3 → ℝ) → ℝ}
    (hu : ContDiffOn ℝ 2 u U) :
    IsDeformedHirotaSolutionOn Λ U u ↔
      ∀ x ∈ U, ∀ i j k : Fin 3, veroneseWebResidual Λ u i j k x = 0 := by
  constructor
  · intro hsol x hx i j k
    have h012 : veroneseWebResidual Λ u 0 1 2 x = 0 := by
      rw [← deformedHirotaResidual_eq_veronese]; exact hsol x hx
    have hcd : ContDiffAt ℝ 2 u x := hu.contDiffAt (hU.mem_nhds hx)
    have h10 := coordDeriv2_comm 1 0 hcd (le_refl 2)
    have h20 := coordDeriv2_comm 2 0 hcd (le_refl 2)
    have h21 := coordDeriv2_comm 2 1 hcd (le_refl 2)
    rw [veroneseWebResidual_apply] at h012 ⊢
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, h10, h20, h21,
        sub_self, zero_mul, add_zero, zero_add] at h012 ⊢ <;>
      linarith
  · intro hres x hx
    rw [deformedHirotaResidual_eq_veronese]
    exact hres x hx 0 1 2

/-- Equivalence between `IsDeformedHirotaSolutionOn Λ U u` on an open set `U ⊆ ℝ^3` and
`IsLaxSolutionOn` for `deformedHirotaLaxOperator Λ` away from the spectral poles
`μ = Λ_{m+1}(x^{m+1})`. -/
theorem isDeformedHirotaSolutionOn_iff_isLaxSolutionOn {Λ : Fin 3 → ℝ → ℝ}
    {U : Set (Fin 3 → ℝ)} (hU : IsOpen U) {u : (Fin 3 → ℝ) → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (hu0 : ∀ x ∈ U, coordDeriv 0 u x ≠ 0)
    (hΛ : ∀ m, Differentiable ℝ (Λ m)) :
    IsDeformedHirotaSolutionOn Λ U u ↔
      IsLaxSolutionOn 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) Prod.fst (U := fun _ ↦ ℝ)
        (deformedHirotaLaxOperator Λ) u
        {p : (Fin 3 → ℝ) × ℝ |
          p.1 ∈ U ∧ ∀ m : Fin 2, p.2 - Λ m.succ (p.1 m.succ) ≠ 0} := by
  let S : Set ((Fin 3 → ℝ) × ℝ) :=
    {p : (Fin 3 → ℝ) × ℝ | p.1 ∈ U ∧ ∀ m : Fin 2, p.2 - Λ m.succ (p.1 m.succ) ≠ 0}
  have hdist_eq : ∀ p ∈ S,
      laxDistribution 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) Prod.fst (U := fun _ ↦ ℝ)
          (deformedHirotaLaxOperator Λ) u p =
        laxDistribution 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) Prod.fst (U := fun _ ↦ ℝ)
          (fun i s ↦ veroneseBundleLaxOperator Λ i s) u p := by
    intro p hp
    ext v
    rw [laxDistribution_def 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) Prod.fst (U := fun _ ↦ ℝ)
        (deformedHirotaLaxOperator Λ) u p,
      laxDistribution_def 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) Prod.fst (U := fun _ ↦ ℝ)
        (fun i s ↦ veroneseBundleLaxOperator Λ i s) u p]
    have hL₁ : (Set.range fun i : Fin 2 ↦
          deformedHirotaLaxOperator Λ i (pullbackBundleSection Prod.fst u) p) =
        Set.range fun i : Fin 2 ↦ (deformedHirotaLaxPair Λ u i p :
          TangentSpace 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) p) :=
      congrArg Set.range <| funext fun i ↦
        congrFun (deformedHirotaLaxOperator_pullbackBundleSection Λ i u) p
    have hL₂ : (Set.range fun i : Fin 3 ↦
          veroneseBundleLaxOperator Λ i (pullbackBundleSection Prod.fst u) p) =
        Set.range fun i : Fin 3 ↦ (veroneseLaxOperator Λ u i p :
          TangentSpace 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) p) :=
      congrArg Set.range <| funext fun i ↦
        congrFun (veroneseBundleLaxOperator_pullback Λ i u) p
    rw [hL₁, hL₂]
    have hsp : Submodule.span ℝ (Set.range fun i : Fin 2 ↦ deformedHirotaLaxPair Λ u i p) =
        Submodule.span ℝ (Set.range fun i : Fin 3 ↦ veroneseLaxOperator Λ u i p) := by
      simpa only [Prod.mk.eta] using deformedHirotaLaxPair_span_eq_veronese (hu0 p.1 hp.1) p.2
    exact Eq.to_iff (congrArg (fun S : Submodule ℝ ((Fin 3 → ℝ) × ℝ) ↦
      (v : (Fin 3 → ℝ) × ℝ) ∈ S) hsp)
  have hinv_iff :
      TauCeti.IsInvolutiveDistributionOn 𝓘(ℝ, (Fin 3 → ℝ) × ℝ)
          (laxDistribution 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) Prod.fst (U := fun _ ↦ ℝ)
            (deformedHirotaLaxOperator Λ) u) S ↔
        TauCeti.IsInvolutiveDistributionOn 𝓘(ℝ, (Fin 3 → ℝ) × ℝ)
          (laxDistribution 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) Prod.fst (U := fun _ ↦ ℝ)
            (fun i s ↦ veroneseBundleLaxOperator Λ i s) u) S := by
    simp only [TauCeti.isInvolutiveDistributionOn_iff]
    refine ⟨fun h V hVo hVS X Y hX hY hXD hYD p hp ↦ ?_,
        fun h V hVo hVS X Y hX hY hXD hYD p hp ↦ ?_⟩
    · have hX' : ∀ x ∈ V, X x ∈ laxDistribution 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) Prod.fst (U := fun _ ↦ ℝ)
          (deformedHirotaLaxOperator Λ) u x := fun q hq ↦ (hdist_eq q (hVS hq)).symm ▸ hXD q hq
      have hY' : ∀ x ∈ V, Y x ∈ laxDistribution 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) Prod.fst (U := fun _ ↦ ℝ)
          (deformedHirotaLaxOperator Λ) u x := fun q hq ↦ (hdist_eq q (hVS hq)).symm ▸ hYD q hq
      have hres := h hVo hVS hX hY hX' hY' p hp
      rwa [hdist_eq p (hVS hp)] at hres
    · have hX' : ∀ x ∈ V, X x ∈ laxDistribution 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) Prod.fst (U := fun _ ↦ ℝ)
          (fun i s ↦ veroneseBundleLaxOperator Λ i s) u x := fun q hq ↦
        hdist_eq q (hVS hq) ▸ hXD q hq
      have hY' : ∀ x ∈ V, Y x ∈ laxDistribution 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) Prod.fst (U := fun _ ↦ ℝ)
          (fun i s ↦ veroneseBundleLaxOperator Λ i s) u x := fun q hq ↦
        hdist_eq q (hVS hq) ▸ hYD q hq
      have hres := h hVo hVS hX hY hX' hY' p hp
      rwa [← hdist_eq p (hVS hp)] at hres
  rw [isDeformedHirotaSolutionOn_iff_veroneseWebResidual_zero hU hu]
  have hver := isLaxSolutionOn_veroneseBundleLaxOperator_iff (n := 2) hU hu hu0 hΛ
  rw [isLaxSolutionOn_def 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) Prod.fst (U := fun _ ↦ ℝ)
    (fun i s ↦ veroneseBundleLaxOperator Λ i s) u S] at hver
  rw [isLaxSolutionOn_def 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) Prod.fst (U := fun _ ↦ ℝ)
    (deformedHirotaLaxOperator Λ) u S]
  exact (hinv_iff.trans hver).symm

/-- Nijenhuis point-transformation reduction for the deformed Hirota equation: pulling `v` back
along `x ↦ (Λ_1(x^1), Λ_2(x^2), Λ_3(x^3))` scales `deformedHirotaResidual` by
`Λ_1'(x^1) Λ_2'(x^2) Λ_3'(x^3)`, reducing to `Λ_i(t) = t` wherever `Λ_i' ≠ 0`. -/
theorem deformedHirotaResidual_comp_diag {Λ : Fin 3 → ℝ → ℝ} {v : (Fin 3 → ℝ) → ℝ}
    {x : Fin 3 → ℝ} (hv : ContDiffAt ℝ 2 v (fun m ↦ Λ m (x m)))
    (hΛ : ∀ m, ContDiffAt ℝ 2 (Λ m) (x m)) :
    deformedHirotaResidual Λ (fun y ↦ v (fun m ↦ Λ m (y m))) x =
      deriv (Λ 0) (x 0) * deriv (Λ 1) (x 1) * deriv (Λ 2) (x 2) *
        deformedHirotaResidual (fun _ t ↦ t) v (fun m ↦ Λ m (x m)) := by
  rw [deformedHirotaResidual_eq_veronese, deformedHirotaResidual_eq_veronese]
  exact veroneseWebResidual_comp_diag hv hΛ 0 1 2

end DeformedHirota

/-! ### Twistor coordinate deformations for Veronese webs and the Hirota equation -/

section TwistorDeformation

private theorem differentiableAt_veroneseOneForm {n : ℕ} {Λ : Fin n → ℝ → ℝ}
    {u : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (hu : ContDiffAt ℝ 2 u x)
    (hΛ : ∀ i, DifferentiableAt ℝ (Λ i) (x i)) (μ : ℝ) :
    DifferentiableAt ℝ (veroneseOneForm Λ u μ) x := by
  rw [veroneseOneForm_def]
  exact DifferentiableAt.fun_sum fun i _ ↦
    ((differentiableAt_finset_prod _ fun j _ ↦
      (differentiableAt_const μ).sub (differentiableAt_comp_coord j (hΛ j))).mul
      (differentiableAt_coordDeriv i hu)).smul_const _

/-- Pointwise pullback identity for the Veronese 1-form under a diffeomorphism
`ϕ : ℝ^n ≃ₘ^∞ ℝ^n` whose coordinate differentials annihilate `ker(ω_{Λ̃_k(y^k)}(x))` at
`x = ϕ⁻¹(y)`: when `k ↦ Λ̃_k(y^k)` is injective, `(ϕ⁻¹)^* ω_μ(y)` coincides with `ω̃_μ(y)` for
`u_* = u ∘ ϕ⁻¹`. -/
theorem veroneseOneForm_pullback_eq {n : ℕ} {Λ Λ' : Fin n → ℝ → ℝ} {u : (Fin n → ℝ) → ℝ}
    (ϕ : (Fin n → ℝ) ≃ₘ^∞⟮𝓘(ℝ, Fin n → ℝ), 𝓘(ℝ, Fin n → ℝ)⟯ (Fin n → ℝ))
    {y : Fin n → ℝ} (hu : DifferentiableAt ℝ u (ϕ.symm y))
    (hker : ∀ (k : Fin n) (v : Fin n → ℝ),
      fderiv ℝ (fun z ↦ ϕ z k) (ϕ.symm y) v = 0 →
        veroneseOneForm Λ u (Λ' k (y k)) (ϕ.symm y) ![v] = 0)
    (hinj : Function.Injective (fun k : Fin n ↦ Λ' k (y k))) (μ : ℝ) :
    (veroneseOneForm Λ u μ (ϕ.symm y)).compContinuousLinearMap (fderiv ℝ ϕ.symm y) =
      veroneseOneForm Λ' (pulledBackSection ϕ u) μ y := by
  let x : Fin n → ℝ := ϕ.symm y
  have hϕ_diff : DifferentiableAt ℝ (fun z ↦ ϕ z) x :=
    (contMDiff_iff_contDiff.mp ϕ.contMDiff).differentiable (by simp) x
  have hϕs_diff : DifferentiableAt ℝ (fun z ↦ ϕ.symm z) y :=
    (contMDiff_iff_contDiff.mp ϕ.symm.contMDiff).differentiable (by simp) y
  have hbasis : ∀ i : Fin n,
      ((veroneseOneForm Λ u μ x).compContinuousLinearMap (fderiv ℝ ϕ.symm y))
          ![stdBasisVec i] =
        veroneseOneForm Λ' (pulledBackSection ϕ u) μ y ![stdBasisVec i] := by
    intro i
    let w : Fin n → ℝ := fderiv ℝ ϕ.symm y (stdBasisVec i)
    let P : Polynomial ℝ := ∑ m : Fin n, Polynomial.C (coordDeriv m u x * w m) *
      ∏ j ∈ Finset.univ.erase m, (Polynomial.X - Polynomial.C (Λ j (x j)))
    let Q : Polynomial ℝ := Polynomial.C (coordDeriv i (pulledBackSection ϕ u) y) *
      ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (Λ' j (y j)))
    have hprod_monic : ∀ (f : Fin n → ℝ) (m : Fin n),
        (∏ j ∈ Finset.univ.erase m, (Polynomial.X - Polynomial.C (f j))).Monic := fun f m ↦
      Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (f j)
    have hprod_deg : ∀ (f : Fin n → ℝ) (m : Fin n),
        (∏ j ∈ Finset.univ.erase m, (Polynomial.X - Polynomial.C (f j))).natDegree = n - 1 :=
      fun f m ↦ by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (f j)]
        simp
    have hchain : ∑ m : Fin n, coordDeriv m u x * w m =
        coordDeriv i (pulledBackSection ϕ u) y := by
      rw [pulledBackSection_def,
        coordDeriv_of_hasFDerivAt i (hu.hasFDerivAt.comp y hϕs_diff.hasFDerivAt),
        ContinuousLinearMap.comp_apply, fderiv_eq_sum_coordDeriv]
      exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
    have hcoeff_ge : ∀ d : ℕ, n - 1 ≤ d → (P - Q).coeff d = 0 := fun d hd ↦ by
      have hP : P.coeff d = ∑ m : Fin n, (coordDeriv m u x * w m) *
          (∏ j ∈ Finset.univ.erase m, (Polynomial.X - Polynomial.C (Λ j (x j)))).coeff d := by
        rw [← Polynomial.lcoeff_apply, map_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
      rw [Polynomial.coeff_sub, hP, Polynomial.coeff_C_mul]
      rcases eq_or_lt_of_le hd with rfl | hlt
      · have h1 : ∀ (f : Fin n → ℝ) (m : Fin n),
            (∏ j ∈ Finset.univ.erase m,
              (Polynomial.X - Polynomial.C (f j))).coeff (n - 1) = 1 :=
          fun f m ↦ by rw [← hprod_deg f m]; exact (hprod_monic f m).coeff_natDegree
        simp only [h1, mul_one, hchain, sub_self]
      · have h0 : ∀ (f : Fin n → ℝ) (m : Fin n),
            (∏ j ∈ Finset.univ.erase m, (Polynomial.X - Polynomial.C (f j))).coeff d = 0 :=
          fun f m ↦ Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hprod_deg f m]; exact hlt)
        simp only [h0, mul_zero, Finset.sum_const_zero, sub_self]
    have hPQ_zero : P - Q = 0 := by
      by_contra hne
      have hdeg_lt : (P - Q).natDegree < n - 1 := by
        by_contra hge
        push Not at hge
        have hlc := hcoeff_ge (P - Q).natDegree hge
        rw [Polynomial.coeff_natDegree] at hlc
        exact (Polynomial.leadingCoeff_ne_zero.mpr hne) hlc
      have heval_P : ∀ r : ℝ, P.eval r = veroneseOneForm Λ u r x ![w] := fun r ↦ by
        rw [← Polynomial.coe_evalRingHom, map_sum, veroneseOneForm_apply]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_prod]
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]; ring
      have heval_Q : ∀ r : ℝ, Q.eval r =
          (∏ j ∈ Finset.univ.erase i, (r - Λ' j (y j))) *
            coordDeriv i (pulledBackSection ϕ u) y := fun r ↦ by
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]; ring
      have hcomp_id : ∀ k : Fin n, fderiv ℝ (fun z ↦ ϕ z k) x w = stdBasisVec i k := fun k ↦ by
        have hfk : HasFDerivAt (fun z ↦ ϕ z k) ((coordProj k).comp (fderiv ℝ ϕ x)) x :=
          (coordProj k).hasFDerivAt.comp x hϕ_diff.hasFDerivAt
        have hid : (fun z ↦ ϕ (ϕ.symm z) k) = fun z ↦ z k := funext fun z ↦ by simp
        have hcomp := hfk.comp y hϕs_diff.hasFDerivAt
        have hid' : HasFDerivAt (fun z : Fin n → ℝ ↦ z k) (coordProj k) y :=
          (coordProj k).hasFDerivAt
        have heq := (show HasFDerivAt (fun z ↦ z k)
          (((coordProj k).comp (fderiv ℝ ϕ x)).comp (fderiv ℝ ϕ.symm y)) y from
            hid ▸ hcomp).unique hid'
        have hval := congr_arg (fun L : (Fin n → ℝ) →L[ℝ] ℝ ↦ L (stdBasisVec i)) heq
        simpa [hfk.fderiv, w] using hval
      let s : Finset ℝ := (Finset.univ.erase i).image (fun k : Fin n ↦ Λ' k (y k))
      have hs_card : s.card = n - 1 := by
        rw [Finset.card_image_of_injective _ hinj,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      have hs_eval : ∀ r ∈ s, (P - Q).eval r = 0 := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨k, hk, rfl⟩
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        rw [Polynomial.eval_sub, heval_P, heval_Q,
          hker k w (by rw [hcomp_id k, stdBasisVec_apply_ne hki]),
          Finset.prod_eq_zero hk (sub_self _), zero_mul, sub_zero]
      exact hne (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (P - Q) s hs_eval
        (hs_card.symm ▸ hdeg_lt))
    have hPQ : P = Q := sub_eq_zero.mp hPQ_zero
    have hev := congr_arg (Polynomial.eval μ) hPQ
    have hL : P.eval μ =
        ((veroneseOneForm Λ u μ x).compContinuousLinearMap (fderiv ℝ ϕ.symm y))
          ![stdBasisVec i] := by
      rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
        show (fderiv ℝ ϕ.symm y ∘ ![stdBasisVec i] : Fin 1 → Fin n → ℝ) = ![w] from by
          ext a; fin_cases a; rfl,
        ← Polynomial.coe_evalRingHom, map_sum, veroneseOneForm_apply]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_prod]
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]; ring
    have hR : Q.eval μ =
        veroneseOneForm Λ' (pulledBackSection ϕ u) μ y ![stdBasisVec i] := by
      rw [veroneseOneForm_apply, stdBasisVec_def]
      simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      ring
    rw [← hL, ← hR, hev]
  ext v
  have hv : v = ![v 0] := by ext a; fin_cases a; rfl
  rw [hv, eq_sum_stdBasisVec (v 0)]
  have hsum : ∀ (A : (Fin n → ℝ) [⋀^Fin 1]→L[ℝ] ℝ),
      A ![∑ i : Fin n, v 0 i • stdBasisVec i] =
        ∑ i : Fin n, v 0 i * A ![stdBasisVec i] := by
    intro A
    have hcons : ∀ z : Fin n → ℝ, Matrix.vecCons z (0 : Fin 0 → Fin n → ℝ) = ![z] := fun z ↦ by
      ext a; fin_cases a; rfl
    have hlin : (A.curryLeft (∑ i : Fin n, v 0 i • stdBasisVec i)) 0 =
        ∑ i : Fin n, v 0 i * (A.curryLeft (stdBasisVec i)) 0 := by
      simp [map_sum, map_smul, smul_eq_mul]
    simp only [ContinuousAlternatingMap.curryLeft_apply_apply, hcons] at hlin
    exact hlin
  rw [hsum, hsum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hbasis i]

/-- Bridge from `IsInducedCoordinates` to the Veronese 1-form kernel condition: when
`ϕ` is induced by a transversal system `T` whose `(sel k).1`-th slice contains
`π_T (ϕ.symm y, Λ̃ k (y k))`, any tangent vector `v` annihilated by `d(ϕ^k)` at `ϕ.symm y`
is annihilated by `veroneseOneForm Λ u (Λ̃ k (y k)) (ϕ.symm y)`. -/
theorem veroneseOneForm_ker_of_isInducedCoordinates {n : ℕ}
    {ET HT Tw : Type*} [NormedAddCommGroup ET] [NormedSpace ℝ ET] [TopologicalSpace HT]
    {IT : ModelWithCorners ℝ ET HT} [TopologicalSpace Tw] [ChartedSpace HT Tw]
    {Λ Λ' : Fin (n + 1) → ℝ → ℝ} {u : (Fin (n + 1) → ℝ) → ℝ}
    {π_T : (Fin (n + 1) → ℝ) × ℝ → Tw} {m d : ℕ} {T : Fin m → Set Tw}
    {coords : Fin m → Tw → Fin d → ℝ} {sel : Fin (n + 1) → Fin m × Fin d}
    {ϕ : (Fin (n + 1) → ℝ) ≃ₘ^∞⟮𝓘(ℝ, Fin (n + 1) → ℝ), 𝓘(ℝ, Fin (n + 1) → ℝ)⟯
      (Fin (n + 1) → ℝ)}
    (hCoord : IsInducedCoordinates 𝓘(ℝ, Fin (n + 1) → ℝ) 𝓘(ℝ, (Fin (n + 1) → ℝ) × ℝ) IT
      𝓘(ℝ, Fin (n + 1) → ℝ) Prod.fst π_T
      (trivialLaxDistribution 𝓘(ℝ, (Fin (n + 1) → ℝ) × ℝ) Prod.fst
        (fun i s ↦ veroneseBundleLaxOperator Λ i s) u)
      T coords sel id ϕ)
    {y : Fin (n + 1) → ℝ} {k : Fin (n + 1)}
    (hslice : π_T (ϕ.symm y, Λ' k (y k)) ∈ T (sel k).1)
    (hu : ∀ i : Fin (n + 1), coordDeriv i u (ϕ.symm y) ≠ 0)
    (hΛ : Function.Injective (fun r : Fin (n + 1) ↦ Λ r (ϕ.symm y r)))
    {v : Fin (n + 1) → ℝ}
    (hv : fderiv ℝ (fun z ↦ ϕ z k) (ϕ.symm y) v = 0) :
    veroneseOneForm Λ u (Λ' k (y k)) (ϕ.symm y) ![v] = 0 := by
  let x : Fin (n + 1) → ℝ := ϕ.symm y
  let μ : ℝ := Λ' k (y k)
  let b : (Fin (n + 1) → ℝ) × ℝ := (x, μ)
  let D : ∀ q : (Fin (n + 1) → ℝ) × ℝ,
      Submodule ℝ (TangentSpace 𝓘(ℝ, (Fin (n + 1) → ℝ) × ℝ) q) :=
    trivialLaxDistribution 𝓘(ℝ, (Fin (n + 1) → ℝ) × ℝ) Prod.fst
      (fun i s ↦ veroneseBundleLaxOperator Λ i s) u
  let S_span : Submodule ℝ (Fin (n + 1) → ℝ) :=
    Submodule.span ℝ (Set.range fun i : Fin (n + 1) ↦ (veroneseLaxOperator Λ u i b).1)
  let inlT : (Fin (n + 1) → ℝ) →ₗ[ℝ] TangentSpace 𝓘(ℝ, (Fin (n + 1) → ℝ) × ℝ) b :=
    LinearMap.inl ℝ (Fin (n + 1) → ℝ) ℝ
  have hDb_eq : D b = Submodule.map inlT S_span := by
    have hD_span : D b = Submodule.span ℝ (Set.range fun i : Fin (n + 1) ↦
        (veroneseBundleLaxOperator Λ i (pullbackBundleSection Prod.fst u) b :
          TangentSpace 𝓘(ℝ, (Fin (n + 1) → ℝ) × ℝ) b)) :=
      laxDistribution_def 𝓘(ℝ, (Fin (n + 1) → ℝ) × ℝ) Prod.fst (U := fun _ ↦ ℝ)
        (fun i s ↦ veroneseBundleLaxOperator Λ i s) u b
    rw [hD_span, LinearMap.map_span]
    refine congrArg (Submodule.span ℝ :
        Set (TangentSpace 𝓘(ℝ, (Fin (n + 1) → ℝ) × ℝ) b) →
          Submodule ℝ (TangentSpace 𝓘(ℝ, (Fin (n + 1) → ℝ) × ℝ) b)) ?_
    rw [← Set.range_comp]
    refine congrArg Set.range (funext fun i ↦ ?_)
    have hpi : veroneseBundleLaxOperator Λ i (pullbackBundleSection Prod.fst u) b =
        veroneseLaxOperator Λ u i b := congrFun (veroneseBundleLaxOperator_pullback Λ i u) b
    change veroneseBundleLaxOperator Λ i (pullbackBundleSection Prod.fst u) b =
      inlT (veroneseLaxOperator Λ u i b).1
    rw [hpi]
    change veroneseLaxOperator Λ u i b = ((veroneseLaxOperator Λ u i b).1, (0 : ℝ))
    exact Prod.ext rfl (veroneseLaxOperator_snd Λ u i b)
  let ωlin : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦ veroneseOneForm Λ u μ x ![w]
      map_add' := fun w₁ w₂ ↦ by
        simp only [veroneseOneForm_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c w ↦ by
        simp only [veroneseOneForm_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp; ring }
  have hS_eq_ker : S_span = LinearMap.ker ωlin := by
    ext w
    rw [LinearMap.mem_ker]
    exact mem_span_veroneseLaxOperator_iff_veroneseOneForm hu hΛ μ w
  have hω_ne : ∃ m₀ : Fin (n + 1), ωlin (stdBasisVec m₀) ≠ 0 := by
    by_cases hspec : ∃ m₀ : Fin (n + 1), μ = Λ m₀ (x m₀)
    · rcases hspec with ⟨m₀, hm₀⟩
      refine ⟨m₀, fun h0 ↦ ?_⟩
      change veroneseOneForm Λ u μ x ![stdBasisVec m₀] = 0 at h0
      rw [hm₀] at h0
      have h1 := (ker_veroneseOneForm_at_spectral hu hΛ m₀ (stdBasisVec m₀)).mp h0
      rw [stdBasisVec_apply_self] at h1
      exact one_ne_zero h1
    · push Not at hspec
      refine ⟨0, ?_⟩
      change veroneseOneForm Λ u μ x ![stdBasisVec 0] ≠ 0
      rw [veroneseOneForm_apply, Finset.sum_eq_single (0 : Fin (n + 1)) (fun j _ hj ↦ by
          rw [stdBasisVec_apply_ne hj, mul_zero]) (fun h0 ↦ (h0 (Finset.mem_univ 0)).elim),
        stdBasisVec_apply_self, mul_one]
      have hprod : ∏ j ∈ Finset.univ.erase (0 : Fin (n + 1)), (μ - Λ j (x j)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (hspec j)
      exact mul_ne_zero hprod (hu 0)
  have hrng : LinearMap.range ωlin = ⊤ := by
    rcases hω_ne with ⟨m₀, hm₀⟩
    rw [LinearMap.range_eq_top]
    intro r
    refine ⟨(r / ωlin (stdBasisVec m₀)) • stdBasisVec m₀, ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hm₀]
  have hrn := LinearMap.finrank_range_add_finrank_ker ωlin
  rw [hrng, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrn
  have hinl_inj : Function.Injective inlT := fun a b hab ↦ congrArg Prod.fst hab
  have hfin_Db : Module.finrank ℝ (D b) = n := by
    rw [hDb_eq, (S_span.equivMapOfInjective inlT hinl_inj).symm.finrank_eq, hS_eq_ker]
    omega
  have hdim : Module.finrank ℝ (Fin (n + 1) → ℝ) = Module.finrank ℝ (D b) + 1 := by
    rw [Module.finrank_fin_fun, hfin_Db]
  have hmap := map_distribution_eq_ker_mfderiv_inducedCoord_euclidean hCoord k hslice hdim
  have hv_mem : (v : TangentSpace 𝓘(ℝ, Fin (n + 1) → ℝ) b.1) ∈ LinearMap.ker
      (mfderiv 𝓘(ℝ, Fin (n + 1) → ℝ) 𝓘(ℝ, ℝ) (fun z ↦ ϕ z k) b.1).toLinearMap := by
    change (mfderiv 𝓘(ℝ, Fin (n + 1) → ℝ) 𝓘(ℝ, ℝ) (fun z ↦ ϕ z k) b.1) v = 0
    rw [mfderiv_eq_fderiv]
    exact hv
  have hv_map : (v : TangentSpace 𝓘(ℝ, Fin (n + 1) → ℝ) b.1) ∈
      Submodule.map (mfderiv 𝓘(ℝ, (Fin (n + 1) → ℝ) × ℝ) 𝓘(ℝ, Fin (n + 1) → ℝ)
        Prod.fst b).toLinearMap (D b) := by
    rw [hmap]
    exact hv_mem
  rcases hv_map with ⟨w, hwD, hwv⟩
  have hfst : mfderiv 𝓘(ℝ, (Fin (n + 1) → ℝ) × ℝ) 𝓘(ℝ, Fin (n + 1) → ℝ) Prod.fst b =
      ContinuousLinearMap.fst ℝ (Fin (n + 1) → ℝ) ℝ :=
    ((ContinuousLinearMap.fst ℝ (Fin (n + 1) → ℝ) ℝ).hasFDerivAt (x := b)).hasMFDerivAt.mfderiv
  have hwv' : (mfderiv 𝓘(ℝ, (Fin (n + 1) → ℝ) × ℝ) 𝓘(ℝ, Fin (n + 1) → ℝ) Prod.fst b) w = v := hwv
  rw [hfst] at hwv'
  have hw1 : (w : (Fin (n + 1) → ℝ) × ℝ).1 = v := hwv'
  change w ∈ D b at hwD
  rw [hDb_eq] at hwD
  rcases hwD with ⟨v', hv'S, hv'w⟩
  have hv'_eq : v' = v := by
    rw [← hw1, ← hv'w]
    rfl
  rw [hS_eq_ker, SetLike.mem_coe, LinearMap.mem_ker, hv'_eq] at hv'S
  exact hv'S

/-- Twistor coordinate deformation theorem for higher-dimensional Veronese webs (under standard
Lean axioms): if `u` solves the Veronese web PDE with spectral functions `Λ` on an open set
`U`, and `ϕ : ℝ^n ≃ₘ^∞ ℝ^n` is a diffeomorphism whose coordinate differentials annihilate
`ker(ω_{Λ̃_k(ϕ(x)^k)}(x))` with pairwise distinct `k ↦ Λ̃_k(y^k)` on `ϕ '' U`, then
`u_* = u ∘ ϕ⁻¹` solves the deformed Veronese web PDE with spectral functions `Λ̃` on `ϕ '' U`. -/
theorem veroneseWeb_twistor_deformation {n : ℕ} {Λ Λ' : Fin n → ℝ → ℝ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) {u : (Fin n → ℝ) → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (hΛ : ∀ x ∈ U, ∀ r, DifferentiableAt ℝ (Λ r) (x r))
    (ϕ : (Fin n → ℝ) ≃ₘ^∞⟮𝓘(ℝ, Fin n → ℝ), 𝓘(ℝ, Fin n → ℝ)⟯ (Fin n → ℝ))
    (hΛ' : ∀ y ∈ ϕ '' U, ∀ r, DifferentiableAt ℝ (Λ' r) (y r))
    (hker : ∀ y ∈ ϕ '' U, ∀ (k : Fin n) (v : Fin n → ℝ),
      fderiv ℝ (fun z ↦ ϕ z k) (ϕ.symm y) v = 0 →
        veroneseOneForm Λ u (Λ' k (y k)) (ϕ.symm y) ![v] = 0)
    (hinj : ∀ y ∈ ϕ '' U, Function.Injective (fun k : Fin n ↦ Λ' k (y k)))
    (hsol : ∀ x ∈ U, ∀ i j k : Fin n, veroneseWebResidual Λ u i j k x = 0) :
    ∀ y ∈ ϕ '' U, ∀ i j k : Fin n,
      veroneseWebResidual Λ' (pulledBackSection ϕ u) i j k y = 0 := by
  have hϕs_cd : ContDiff ℝ ∞ ϕ.symm := contMDiff_iff_contDiff.mp ϕ.symm.contMDiff
  have hV_open : IsOpen (ϕ '' U) := by
    rw [show ϕ '' U = ϕ.symm ⁻¹' U from by
      ext y
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (by simpa using hx), fun hy ↦ ⟨ϕ.symm y, hy, by simp⟩⟩]
    exact hU.preimage hϕs_cd.continuous
  intro y hy
  have hxU : ϕ.symm y ∈ U := by rcases hy with ⟨x, hx, rfl⟩; simpa using hx
  have hu_at : ContDiffAt ℝ 2 u (ϕ.symm y) := hu.contDiffAt (hU.mem_nhds hxU)
  have hu_star : ContDiffAt ℝ 2 (pulledBackSection ϕ u) y := by
    rw [pulledBackSection_def]
    exact hu_at.comp y (hϕs_cd.contDiffAt.of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞))
  refine (veroneseOneForm_integrable_iff hu_star (hΛ' y hy)).mp fun μ ↦ ?_
  have hev : veroneseOneForm Λ' (pulledBackSection ϕ u) μ =ᶠ[𝓝 y]
      fun z ↦ (veroneseOneForm Λ u μ (ϕ.symm z)).compContinuousLinearMap
        (fderiv ℝ ϕ.symm z) := by
    filter_upwards [hV_open.mem_nhds hy] with z hz
    have hzx : ϕ.symm z ∈ U := by rcases hz with ⟨x, hx, rfl⟩; simpa using hx
    exact (veroneseOneForm_pullback_eq ϕ
      ((hu.contDiffAt (hU.mem_nhds hzx)).differentiableAt two_ne_zero)
      (hker z hz) (hinj z hz) μ).symm
  have hd_eq := hev.extDeriv_eq
  rw [hd_eq, extDeriv_pullback (differentiableAt_veroneseOneForm hu_at (hΛ (ϕ.symm y) hxU) μ)
      (hϕs_cd.contDiffAt (x := y)) (by simp [minSmoothness_of_isRCLikeNormedField]),
    ← veroneseOneForm_pullback_eq ϕ (hu_at.differentiableAt two_ne_zero)
      (hker y hy) (hinj y hy) μ,
    ContinuousAlternatingMap.wedge_compContinuousLinearMap,
    (veroneseOneForm_integrable_iff hu_at (hΛ (ϕ.symm y) hxU)).mpr (hsol (ϕ.symm y) hxU) μ]
  ext v; simp

/-- Twistor coordinate deformation theorem for higher-dimensional Veronese webs derived directly
from `IsInducedCoordinates` on a twistor leaf space `Tw`. -/
theorem veroneseWeb_twistor_deformation_of_isInducedCoordinates {n : ℕ}
    {ET HT Tw : Type*} [NormedAddCommGroup ET] [NormedSpace ℝ ET] [TopologicalSpace HT]
    {IT : ModelWithCorners ℝ ET HT} [TopologicalSpace Tw] [ChartedSpace HT Tw]
    {Λ Λ' : Fin (n + 1) → ℝ → ℝ} {U : Set (Fin (n + 1) → ℝ)} (hU : IsOpen U)
    {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ContDiffOn ℝ 2 u U)
    (hu_ne : ∀ x ∈ U, ∀ i : Fin (n + 1), coordDeriv i u x ≠ 0)
    (hΛ : ∀ x ∈ U, ∀ r, DifferentiableAt ℝ (Λ r) (x r))
    (hΛ_inj : ∀ x ∈ U, Function.Injective (fun r : Fin (n + 1) ↦ Λ r (x r)))
    {π_T : (Fin (n + 1) → ℝ) × ℝ → Tw} {m d : ℕ} {T : Fin m → Set Tw}
    {coords : Fin m → Tw → Fin d → ℝ} {sel : Fin (n + 1) → Fin m × Fin d}
    (ϕ : (Fin (n + 1) → ℝ) ≃ₘ^∞⟮𝓘(ℝ, Fin (n + 1) → ℝ), 𝓘(ℝ, Fin (n + 1) → ℝ)⟯
      (Fin (n + 1) → ℝ))
    (hCoord : IsInducedCoordinates 𝓘(ℝ, Fin (n + 1) → ℝ) 𝓘(ℝ, (Fin (n + 1) → ℝ) × ℝ) IT
      𝓘(ℝ, Fin (n + 1) → ℝ) Prod.fst π_T
      (trivialLaxDistribution 𝓘(ℝ, (Fin (n + 1) → ℝ) × ℝ) Prod.fst
        (fun i s ↦ veroneseBundleLaxOperator Λ i s) u)
      T coords sel id ϕ)
    (hslice : ∀ y ∈ ϕ '' U, ∀ k : Fin (n + 1), π_T (ϕ.symm y, Λ' k (y k)) ∈ T (sel k).1)
    (hΛ' : ∀ y ∈ ϕ '' U, ∀ r, DifferentiableAt ℝ (Λ' r) (y r))
    (hΛ'_inj : ∀ y ∈ ϕ '' U, Function.Injective (fun k : Fin (n + 1) ↦ Λ' k (y k)))
    (hsol : ∀ x ∈ U, ∀ i j k : Fin (n + 1), veroneseWebResidual Λ u i j k x = 0) :
    ∀ y ∈ ϕ '' U, ∀ i j k : Fin (n + 1),
      veroneseWebResidual Λ' (pulledBackSection ϕ u) i j k y = 0 := by
  refine veroneseWeb_twistor_deformation hU hu hΛ ϕ hΛ' ?_ hΛ'_inj hsol
  intro y hy k v hv
  have hxU : ϕ.symm y ∈ U := by rcases hy with ⟨x, hx, rfl⟩; simpa using hx
  exact veroneseOneForm_ker_of_isInducedCoordinates hCoord (hslice y hy k)
    (hu_ne (ϕ.symm y) hxU) (hΛ_inj (ϕ.symm y) hxU) hv

/-- Three-dimensional specialization of `veroneseWeb_twistor_deformation`: twistor coordinate
deformation maps any solution of the dispersionless Hirota equation with spectral functions `Λ`
to a solution of the deformed Hirota equation `IsDeformedHirotaSolutionOn Λ̃ (ϕ '' U) u_*`. -/
theorem deformedHirota_twistor_deformation {Λ Λ' : Fin 3 → ℝ → ℝ} {U : Set (Fin 3 → ℝ)}
    (hU : IsOpen U) {u : (Fin 3 → ℝ) → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (hΛ : ∀ x ∈ U, ∀ r, DifferentiableAt ℝ (Λ r) (x r))
    (ϕ : (Fin 3 → ℝ) ≃ₘ^∞⟮𝓘(ℝ, Fin 3 → ℝ), 𝓘(ℝ, Fin 3 → ℝ)⟯ (Fin 3 → ℝ))
    (hΛ' : ∀ y ∈ ϕ '' U, ∀ r, DifferentiableAt ℝ (Λ' r) (y r))
    (hker : ∀ y ∈ ϕ '' U, ∀ (k : Fin 3) (v : Fin 3 → ℝ),
      fderiv ℝ (fun z ↦ ϕ z k) (ϕ.symm y) v = 0 →
        veroneseOneForm Λ u (Λ' k (y k)) (ϕ.symm y) ![v] = 0)
    (hinj : ∀ y ∈ ϕ '' U, Function.Injective (fun k : Fin 3 ↦ Λ' k (y k)))
    (hsol : IsDeformedHirotaSolutionOn Λ U u) :
    IsDeformedHirotaSolutionOn Λ' (ϕ '' U) (pulledBackSection ϕ u) := by
  have hres3 := (isDeformedHirotaSolutionOn_iff_veroneseWebResidual_zero hU hu).mp hsol
  intro y hy
  rw [deformedHirotaResidual_eq_veronese]
  exact veroneseWeb_twistor_deformation hU hu hΛ ϕ hΛ' hker hinj hres3 y hy 0 1 2

end TwistorDeformation

/-! ### Global deformation realization and singular Nijenhuis witness -/

section GlobalRealizationAndWitness

/-- Global 3D realization of `IsDeformation` between the linear Veronese Lax pairs
`veroneseLinearLax ![1, 2, 3]` and `veroneseLinearLax ![4, 5, 6]` via the non-identity induced
coordinate diffeomorphism `veroneseInducedDiffeomorph`. -/
theorem isDeformation_veroneseLinearLax :
    IsDeformation 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) 𝓘(ℝ, Fin 3 → ℝ)
      𝓘(ℝ, (Fin 3 → ℝ) × ℝ) Prod.fst Prod.fst
      (veroneseLinearLax ![1, 2, 3]) (veroneseLinearLax ![4, 5, 6]) id id
      (fun _ ↦ veroneseInducedDiffeomorph) (fun _ ↦ veroneseInducedDiffeomorph.symm) := by
  refine
    { weak_forward :=
        { induced_coords := fun u _ ↦ hasTwistorInducedCoordinates_mk
            (global_threeDim_inducedCoordinates_and_pullback_nonvacuous u u).1
          maps_solutions := fun u _ ↦
            (global_threeDim_inducedCoordinates_and_pullback_nonvacuous u u).2.2.1 }
      weak_backward :=
        { induced_coords := fun u' _ ↦ hasTwistorInducedCoordinates_mk
            (global_threeDim_inducedCoordinates_and_pullback_nonvacuous u' u').2.1
          maps_solutions := fun u' _ ↦
            (global_threeDim_inducedCoordinates_and_pullback_nonvacuous u' u').2.2.2.1 }
      left_inv_on_solutions := fun u _ ↦
        pulledBackSection_symm_cancel veroneseInducedDiffeomorph u
      right_inv_on_solutions := fun u' _ ↦
        pulledBackSection_symm_cancel veroneseInducedDiffeomorph.symm u' }

/-- Smooth global non-vacuity witness `(Λ, u)` for the deformed Hirota equation and its Lax
operator `deformedHirotaLaxOperator Λ`, where every `Λ m` is smooth, non-constant, and has a
singular Nijenhuis point `deriv (Λ m) 0 = 0`, while `u_1 ≠ 0` everywhere. -/
theorem exists_smooth_deformedHirota_singular_nijenhuis :
    ∃ (Λ : Fin 3 → ℝ → ℝ) (u : (Fin 3 → ℝ) → ℝ),
      ContDiff ℝ ∞ u ∧
        (∀ m : Fin 3, ContDiff ℝ ∞ (Λ m)) ∧
        (∀ m : Fin 3, ∃ t₁ t₂ : ℝ, Λ m t₁ ≠ Λ m t₂) ∧
        (∀ m : Fin 3, deriv (Λ m) 0 = 0) ∧
        (∀ x : Fin 3 → ℝ, coordDeriv 0 u x ≠ 0) ∧
        IsDeformedHirotaSolutionOn Λ Set.univ u ∧
        IsLaxSolutionOn 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) Prod.fst (U := fun _ ↦ ℝ)
          (deformedHirotaLaxOperator Λ) u
          {p : (Fin 3 → ℝ) × ℝ |
            p.1 ∈ Set.univ ∧ ∀ m : Fin 2, p.2 - Λ m.succ (p.1 m.succ) ≠ 0} := by
  let Λ : Fin 3 → ℝ → ℝ := ![fun t ↦ t ^ 2, fun t ↦ 1 + t ^ 2, fun t ↦ 2 + t ^ 2]
  let u : (Fin 3 → ℝ) → ℝ := fun x ↦ Real.exp (x 0 + x 1 + x 2)
  let L : (Fin 3 → ℝ) →L[ℝ] ℝ := coordProj 0 + coordProj 1 + coordProj 2
  have hc : ∀ i : Fin 3, L (stdBasisVec i) = 1 := fun i ↦ by
    fin_cases i <;> simp [L, stdBasisVec_def]
  have hu_eq : u = Real.exp ∘ L := by ext y; simp [u, L]
  have hd1 : ∀ (i : Fin 3) (x : Fin 3 → ℝ), coordDeriv i u x = 1 * Real.exp (L x) :=
    fun i x ↦ by
      rw [hu_eq, coordDeriv_of_hasFDerivAt i
        ((Real.hasDerivAt_exp (L x)).comp_hasFDerivAt x L.hasFDerivAt),
        smul_apply, smul_eq_mul, hc i, mul_comm]
  have hd2 : ∀ (i j : Fin 3) (x : Fin 3 → ℝ), coordDeriv2 i j u x = 1 * Real.exp (L x) :=
    fun i j x ↦ by
      rw [coordDeriv2_def,
        show coordDeriv i u = fun y ↦ 1 * Real.exp (L y) from funext (hd1 i)]
      have hfd : HasFDerivAt (fun y ↦ 1 * Real.exp (L y))
          ((1 * Real.exp (L x)) • L) x := by
        simpa [smul_smul, mul_assoc] using
          ((Real.hasDerivAt_exp (L x)).comp_hasFDerivAt x L.hasFDerivAt).const_mul (1 : ℝ)
      rw [coordDeriv_of_hasFDerivAt j hfd, smul_apply, smul_eq_mul, hc j, mul_comm]; ring
  have hu_smooth : ContDiff ℝ ∞ u := by dsimp [u]; fun_prop
  have hΛ_smooth : ∀ m : Fin 3, ContDiff ℝ ∞ (Λ m) := fun m ↦ by
    fin_cases m <;> { dsimp [Λ]; fun_prop }
  have hΛ_nonconst : ∀ m : Fin 3, ∃ t₁ t₂ : ℝ, Λ m t₁ ≠ Λ m t₂ := fun m ↦ by
    refine ⟨0, 1, ?_⟩
    fin_cases m <;> norm_num [Λ]
  have hderiv_sq : deriv (fun t : ℝ ↦ t ^ 2) 0 = 0 := by
    have hmul : HasDerivAt (fun t : ℝ ↦ t * t) (1 * 0 + 0 * 1) 0 :=
      (hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) 0 0 := by
      simpa only [sq, mul_zero, zero_mul, add_zero] using hmul
    exact hsq.deriv
  have hΛ_sing : ∀ m : Fin 3, deriv (Λ m) 0 = 0 := fun m ↦ by
    fin_cases m
    · exact hderiv_sq
    · simpa [Λ, deriv_const_add] using hderiv_sq
    · simpa [Λ, deriv_const_add] using hderiv_sq
  have hu0 : ∀ x : Fin 3 → ℝ, coordDeriv 0 u x ≠ 0 := fun x ↦ by
    rw [hd1 0 x]
    exact (mul_pos one_pos (Real.exp_pos _)).ne'
  have hsol : IsDeformedHirotaSolutionOn Λ Set.univ u := fun x _ ↦ by
    rw [deformedHirotaResidual_apply, hd1, hd1, hd1, hd2, hd2, hd2]
    ring
  refine ⟨Λ, u, hu_smooth, hΛ_smooth, hΛ_nonconst, hΛ_sing, hu0, hsol, ?_⟩
  exact (isDeformedHirotaSolutionOn_iff_isLaxSolutionOn isOpen_univ
    (hu_smooth.of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞)).contDiffOn
    (fun x _ ↦ hu0 x) (fun m ↦ (hΛ_smooth m).differentiable (by simp))).mp hsol

end GlobalRealizationAndWitness

end Papers.arxiv_2212_11013
