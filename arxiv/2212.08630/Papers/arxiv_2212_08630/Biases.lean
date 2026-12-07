module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward Pearce-Crump, "Brauer's Group
   Equivariant Neural Networks", arXiv:2212.08630 (v2), https://arxiv.org/abs/2212.08630.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RepresentationTheory.Invariants
public import Papers.arxiv_2212_08630.Features
public import Papers.arxiv_2212_08630.SpanningOrthogonal
public import Papers.arxiv_2212_08630.SpanningSymplectic
public import Papers.arxiv_2212_08630.SpanningSpecialOrthogonal

/-!
# Equivariant Biases for Tensor-Power Neural Network Layers

This module formalizes Section 7.2 (Eq. (39)) of Edward Pearce-Crump, *"Brauer's Group
Equivariant Neural Networks"* (`arXiv:2212.08630v2`), characterizing constant-bias equivariance,
layer evaluation with invariant biases, the $k = 0$ invariant identification
`invariantsEquivIntertwiningZero`, and diagram spanning/basis/vanishing results on invariant
biases for $O(n)$, $Sp(2m)$, and $SO(n)$.

## Main declarations

* `Papers.arxiv_2212_08630.isEquivariantMap_const_iff`,
  `Papers.arxiv_2212_08630.isEquivariantMap_const_iff_mem_invariants`,
  `Papers.arxiv_2212_08630.EquivariantLayer.isEquivariantMap_eval_add_bias`: characterization of
  $G$-equivariant constant bias maps and preservation of equivariance under bias addition.
* `Papers.arxiv_2212_08630.invariantsEquivIntertwiningTrivial`,
  `Papers.arxiv_2212_08630.invariantsEquivIntertwiningZero`,
  `Papers.arxiv_2212_08630.invariantsCongr`,
  `Papers.arxiv_2212_08630.span_biasVector_eq_of_surjective`: canonical identifications
  `σ.invariants ≃ₗ[ℝ] Hom_G(ℝ, W)` and `(ρ.tensorPower l).invariants ≃ₗ[ℝ] Hom_G(V^{⊗ 0}, V^{⊗ l})`.
* `Papers.arxiv_2212_08630.orthogonalBiasSpanningMap`,
  `Papers.arxiv_2212_08630.span_orthogonalBiasVector_eq`,
  `Papers.arxiv_2212_08630.symplecticBiasSpanningMap`,
  `Papers.arxiv_2212_08630.span_symplecticBiasVector_eq`,
  `Papers.arxiv_2212_08630.specialOrthogonalBiasSpanningMap`,
  `Papers.arxiv_2212_08630.span_specialOrthogonalBiasVector_eq`: $k = 0$ diagram spanning,
  Lehrer–Zhang bijectivity, odd vanishing, and dimension formulas for invariant biases.

## Source correspondence

* Section 7.2 (Eq. (39)) of `arXiv:2212.08630v2`:
  `isEquivariantMap_const_iff`, `EquivariantLayer.isEquivariantMap_eval_add_bias`,
  `invariantsEquivIntertwiningZero`, `span_orthogonalBiasVector_eq`,
  `span_symplecticBiasVector_eq`, `span_specialOrthogonalBiasVector_eq`.
-/

public section

namespace Papers.arxiv_2212_08630

open Matrix Module
open scoped TensorProduct

/-- **Bias equivariance characterization (Section 7.2, Eq. (39))**: a constant map `fun _ : V ↦ c`
from `(V, ρV)` to `(W, ρW)` is `$G$-equivariant` iff `ρW g c = c` for all `g : G`. -/
theorem isEquivariantMap_const_iff {G V W : Type*} [Monoid G]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (ρV : Representation ℝ G V) (ρW : Representation ℝ G W) (c : W) :
    IsEquivariantMap ρV ρW (fun _ : V ↦ c) ↔ ∀ g : G, ρW g c = c := by
  rw [isEquivariantMap_iff]; exact ⟨fun h g ↦ (h g 0).symm, fun h g _ ↦ (h g).symm⟩

/-- For a group `G`, a constant map `fun _ : V ↦ c` is `$G$-equivariant` iff `c ∈ ρW.invariants`. -/
theorem isEquivariantMap_const_iff_mem_invariants {G V W : Type*} [Group G]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (ρV : Representation ℝ G V) (ρW : Representation ℝ G W) (c : W) :
    IsEquivariantMap ρV ρW (fun _ : V ↦ c) ↔ c ∈ ρW.invariants := by
  rw [isEquivariantMap_const_iff, Representation.mem_invariants]

theorem IsEquivariantMap.add {G V W : Type*} [Monoid G]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {ρV : Representation ℝ G V} {ρW : Representation ℝ G W} {φ ψ : V → W}
    (hφ : IsEquivariantMap ρV ρW φ) (hψ : IsEquivariantMap ρV ρW ψ) :
    IsEquivariantMap ρV ρW (fun v ↦ φ v + ψ v) := by
  rw [isEquivariantMap_iff] at hφ hψ ⊢; intro g v; rw [hφ g v, hψ g v, map_add]

theorem IsEquivariantMap.add_const {G V W : Type*} [Monoid G]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {ρV : Representation ℝ G V} {ρW : Representation ℝ G W} {φ : V → W} {c : W}
    (hφ : IsEquivariantMap ρV ρW φ) (hc : ∀ g : G, ρW g c = c) :
    IsEquivariantMap ρV ρW (fun v ↦ φ v + c) :=
  hφ.add ((isEquivariantMap_const_iff ρV ρW c).mpr hc)

/-- Adding an invariant constant bias `c` before the activation of an `EquivariantLayer` preserves
`$G$-equivariance`. -/
theorem EquivariantLayer.isEquivariantMap_eval_add_bias {G V W ι : Type*} [Monoid G]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {ρV : Representation ℝ G V} {ρW : Representation ℝ G W} [Finite ι]
    (layer : EquivariantLayer ρV ρW ι) (c : W) (hc : ∀ g : G, ρW g c = c) :
    IsEquivariantMap ρV ρW (fun v ↦ layer.activation (layer.linearMap v + c)) := by
  simp_rw [EquivariantLayer.activation_apply]
  exact layer.activation_equivariant.comp
    ((isEquivariantMap_coe_intertwiningMap layer.linearMap).add_const hc)

theorem EquivariantLayer.isEquivariantMap_eval_add_bias_of_mem_invariants {G V W ι : Type*}
    [Group G] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {ρV : Representation ℝ G V} {ρW : Representation ℝ G W} [Finite ι]
    (layer : EquivariantLayer ρV ρW ι) (c : W) (hc : c ∈ ρW.invariants) :
    IsEquivariantMap ρV ρW (fun v ↦ layer.activation (layer.linearMap v + c)) :=
  layer.isEquivariantMap_eval_add_bias c ((Representation.mem_invariants _ _).mp hc)

/-- Canonical `ℝ`-linear isomorphism `σ.invariants ≃ₗ[ℝ] Hom_G(ℝ, W)`. -/
def invariantsEquivIntertwiningTrivial {G W : Type*} [Group G]
    [AddCommGroup W] [Module ℝ W] (σ : Representation ℝ G W) :
    σ.invariants ≃ₗ[ℝ] Representation.IntertwiningMap (Representation.trivial ℝ G ℝ) σ where
  toFun c := LinearMap.intertwiningMap_of_isIntertwiningMap
    (Representation.trivial ℝ G ℝ) σ (LinearMap.toSpanSingleton ℝ W c.1) fun g r ↦ by
      simp only [Representation.trivial_apply, LinearMap.toSpanSingleton_apply, map_smul]
      rw [(Representation.mem_invariants _ _).mp c.2 g]
  invFun f := ⟨f 1, (Representation.mem_invariants _ _).mpr fun g ↦ by
    simpa [Representation.trivial_apply] using
      (Representation.IntertwiningMap.isIntertwining _ _ f g 1).symm⟩
  left_inv c := by ext; simp
  right_inv f := by apply Representation.IntertwiningMap.ext; ext; simp
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp]
theorem invariantsEquivIntertwiningTrivial_apply {G W : Type*} [Group G]
    [AddCommGroup W] [Module ℝ W] (σ : Representation ℝ G W) (c : σ.invariants) (r : ℝ) :
    invariantsEquivIntertwiningTrivial σ c r = r • c.1 := by rfl

@[simp]
theorem invariantsEquivIntertwiningTrivial_symm_coe {G W : Type*} [Group G]
    [AddCommGroup W] [Module ℝ W] (σ : Representation ℝ G W)
    (f : Representation.IntertwiningMap (Representation.trivial ℝ G ℝ) σ) :
    ((invariantsEquivIntertwiningTrivial σ).symm f : W) = f 1 := by rfl

/-- Canonical `ℝ`-linear isomorphism
`(ρ.tensorPower l).invariants ≃ₗ[ℝ] Hom_G(V^{⊗ 0}, V^{⊗ l})`. -/
noncomputable def invariantsEquivIntertwiningZero {G V : Type*} [Group G]
    [AddCommGroup V] [Module ℝ V] (ρ : Representation ℝ G V) (l : ℕ) :
    (ρ.tensorPower l).invariants ≃ₗ[ℝ]
      Representation.IntertwiningMap (ρ.tensorPower 0) (ρ.tensorPower l) :=
  (invariantsEquivIntertwiningTrivial (ρ.tensorPower l)).trans
    { toFun := fun f ↦ f.comp (tensorPowerZeroEquiv ρ).toIntertwiningMap
      invFun := fun g ↦ g.comp (tensorPowerZeroEquiv ρ).symm.toIntertwiningMap
      left_inv := fun f ↦ by apply Representation.IntertwiningMap.ext; ext; simp
      right_inv := fun g ↦ by
        apply Representation.IntertwiningMap.ext; apply PiTensorProduct.ext; ext x
        have hx : (tensorPowerZeroEquiv ρ).symm 1 = PiTensorProduct.tprod ℝ x := by
          apply (tensorPowerZeroEquiv ρ).toLinearEquiv.injective
          change (tensorPowerZeroEquiv ρ).toLinearEquiv
            ((tensorPowerZeroEquiv ρ).toLinearEquiv.symm 1) =
            tensorPowerZeroEquiv ρ (PiTensorProduct.tprod ℝ x)
          rw [LinearEquiv.apply_symm_apply, tensorPowerZeroEquiv_apply,
            PiTensorProduct.isEmptyEquiv_apply_tprod]
        change (g.comp (tensorPowerZeroEquiv ρ).symm.toIntertwiningMap)
          (tensorPowerZeroEquiv ρ (PiTensorProduct.tprod ℝ x)) = g (PiTensorProduct.tprod ℝ x)
        rw [tensorPowerZeroEquiv_apply, PiTensorProduct.isEmptyEquiv_apply_tprod]
        exact congrArg g hx
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }

@[simp]
theorem invariantsEquivIntertwiningZero_apply {G V : Type*} [Group G]
    [AddCommGroup V] [Module ℝ V] (ρ : Representation ℝ G V) (l : ℕ)
    (c : (ρ.tensorPower l).invariants) (x : ⨂[ℝ]^0 V) :
    invariantsEquivIntertwiningZero ρ l c x = PiTensorProduct.isEmptyEquiv (Fin 0) x • c.1 := by
  change (tensorPowerZeroEquiv ρ x) • c.1 = _; rw [tensorPowerZeroEquiv_apply]

@[simp]
theorem invariantsEquivIntertwiningZero_symm_coe {G V : Type*} [Group G]
    [AddCommGroup V] [Module ℝ V] (ρ : Representation ℝ G V) (l : ℕ)
    (f : Representation.IntertwiningMap (ρ.tensorPower 0) (ρ.tensorPower l)) :
    ((invariantsEquivIntertwiningZero ρ l).symm f : ⨂[ℝ]^l V) =
      f (PiTensorProduct.tprod ℝ isEmptyElim) := by
  change f ((tensorPowerZeroEquiv ρ).symm 1) = _
  congr 1; apply (tensorPowerZeroEquiv ρ).toLinearEquiv.injective
  change (tensorPowerZeroEquiv ρ).toLinearEquiv ((tensorPowerZeroEquiv ρ).toLinearEquiv.symm 1) =
    tensorPowerZeroEquiv ρ (PiTensorProduct.tprod ℝ isEmptyElim)
  rw [LinearEquiv.apply_symm_apply, tensorPowerZeroEquiv_apply,
    PiTensorProduct.isEmptyEquiv_apply_tprod]

/-- Linear equivalence transporting `Representation.invariants` along `σ₁ = σ₂`. -/
noncomputable def invariantsCongr {G W : Type*} [Group G] [AddCommGroup W] [Module ℝ W]
    {σ₁ σ₂ : Representation ℝ G W} (h : σ₁ = σ₂) : σ₁.invariants ≃ₗ[ℝ] σ₂.invariants :=
  LinearEquiv.ofEq _ _ (congrArg Representation.invariants h)

/-- Lift a `k = 0` intertwining spanning family to a spanning family of
`(ρ.tensorPower l).invariants` evaluated at the empty tensor `PiTensorProduct.tprod ℝ isEmptyElim`.
-/
theorem span_biasVector_eq_of_surjective {G V D : Type*} [Group G]
    [AddCommGroup V] [Module ℝ V] {ρ : Representation ℝ G V} {l : ℕ}
    {ρ0 : Representation ℝ G (⨂[ℝ]^0 V)} {ρl : Representation ℝ G (⨂[ℝ]^l V)}
    (h0 : ρ0 = ρ.tensorPower 0) (hl : ρl = ρ.tensorPower l)
    (homs : D → Representation.IntertwiningMap ρ0 ρl)
    (hspan : Submodule.span ℝ (Set.range homs) = ⊤) :
    Submodule.span ℝ (Set.range fun d ↦ homs d (PiTensorProduct.tprod ℝ isEmptyElim)) =
      ρl.invariants := by
  apply le_antisymm
  · rw [Submodule.span_le]; rintro _ ⟨d, rfl⟩
    rw [SetLike.mem_coe, Representation.mem_invariants]; intro g
    have hg := Representation.IntertwiningMap.isIntertwining ρ0 ρl (homs d) g
      (PiTensorProduct.tprod ℝ isEmptyElim)
    have hfix : ρ0 g (PiTensorProduct.tprod ℝ isEmptyElim) =
        PiTensorProduct.tprod ℝ isEmptyElim := by
      rw [h0, Representation.tensorPower_apply, PiTensorProduct.map_tprod]
      congr 1; exact funext fun r ↦ Fin.elim0 r
    rw [hfix] at hg; exact hg.symm
  · intro c hc
    let f := (intertwiningMapCongr h0.symm hl.symm)
      (invariantsEquivIntertwiningZero ρ l ⟨c, hl ▸ hc⟩)
    have hf : f ∈ Submodule.span ℝ (Set.range homs) := hspan ▸ trivial
    have hval : f (PiTensorProduct.tprod ℝ isEmptyElim) = c := by
      have hlin : f.toLinearMap =
          (invariantsEquivIntertwiningZero ρ l ⟨c, hl ▸ hc⟩).toLinearMap :=
        toLinearMap_intertwiningMapCongr _ _ _
      rw [← Representation.IntertwiningMap.toLinearMap_apply, hlin,
        Representation.IntertwiningMap.toLinearMap_apply]
      simp [invariantsEquivIntertwiningZero_apply]
    rw [← hval]
    refine Submodule.span_induction ?_ (by simp)
      (fun x₁ x₂ _ _ ha hb ↦ by
        change (x₁ + x₂) _ ∈ _; rw [Representation.IntertwiningMap.coe_add, Pi.add_apply]
        exact Submodule.add_mem _ ha hb)
      (fun a _ _ ha ↦ by
        rw [Representation.IntertwiningMap.smul_apply]; exact Submodule.smul_mem _ a ha) hf
    rintro _ ⟨d, rfl⟩; exact Submodule.subset_span ⟨d, rfl⟩

/-- Linear spanning map `B_0^l(n) →ₗ[ℝ] (orthogonalTensorRep n l).invariants` for `O(n)`
biases. -/
noncomputable def orthogonalBiasSpanningMap (n l : ℕ) :
    BrauerSpace 0 l n →ₗ[ℝ] (orthogonalTensorRep n l).invariants :=
  (invariantsCongr (orthogonalTensorRep_def n l).symm).toLinearMap ∘ₗ
    (invariantsEquivIntertwiningZero (TauCeti.stdOrthogonalRep ℝ n) l).symm.toLinearMap ∘ₗ
      (intertwiningMapCongr (orthogonalTensorRep_def n 0)
        (orthogonalTensorRep_def n l)).toLinearMap ∘ₗ orthogonalSpanningMap n 0 l

/-- Bias basis vector in `(ℝ^n)^{⊗ l}` associated with `β : BrauerDiagramKL 0 l`. -/
noncomputable def orthogonalBiasVector (n l : ℕ) (β : BrauerDiagramKL 0 l) :
    ⨂[ℝ]^l (Fin n → ℝ) :=
  orthogonalDiagramHom n 0 l β (PiTensorProduct.tprod ℝ isEmptyElim)

theorem orthogonalBiasSpanningMap_surjective (n l : ℕ) :
    Function.Surjective (orthogonalBiasSpanningMap n l) :=
  (invariantsCongr (orthogonalTensorRep_def n l).symm).surjective.comp <|
    (invariantsEquivIntertwiningZero _ l).symm.surjective.comp <|
      (intertwiningMapCongr (orthogonalTensorRep_def n 0)
        (orthogonalTensorRep_def n l)).surjective.comp (orthogonalSpanningMap_surjective n 0 l)

/-- **Section 7.2 bias spanning theorem for $O(n)$ (`k = 0`)**:
`{ orthogonalBiasVector n l β | β : BrauerDiagramKL 0 l }` spans
`(orthogonalTensorRep n l).invariants`. -/
theorem span_orthogonalBiasVector_eq (n l : ℕ) :
    Submodule.span ℝ (Set.range (orthogonalBiasVector n l)) =
      (orthogonalTensorRep n l).invariants :=
  span_biasVector_eq_of_surjective (orthogonalTensorRep_def n 0) (orthogonalTensorRep_def n l)
    (orthogonalDiagramHom n 0 l) (span_orthogonalDiagramHom_eq_top n 0 l)

theorem orthogonalBiasSpanningMap_bijective {n l : ℕ} (hle : l ≤ 2 * n) :
    Function.Bijective (orthogonalBiasSpanningMap n l) :=
  (invariantsCongr (orthogonalTensorRep_def n l).symm).bijective.comp <|
    (invariantsEquivIntertwiningZero _ l).symm.bijective.comp <|
      (intertwiningMapCongr (orthogonalTensorRep_def n 0)
        (orthogonalTensorRep_def n l)).bijective.comp (orthogonalSpanningMap_bijective (by omega))

theorem orthogonalInvariants_eq_bot_of_odd {n l : ℕ} (hodd : Odd l) :
    (orthogonalTensorRep n l).invariants = ⊥ := by
  have := isEmpty_brauerDiagramKL_of_odd (k := 0) (by simpa using hodd)
  rw [← span_orthogonalBiasVector_eq, Set.range_eq_empty, Submodule.span_empty]

theorem finrank_orthogonalInvariants_of_even {n l : ℕ} (hle : l ≤ 2 * n) (heven : Even l) :
    Module.finrank ℝ (orthogonalTensorRep n l).invariants = (l - 1).doubleFactorial := by
  rw [(invariantsCongr (orthogonalTensorRep_def n l)).finrank_eq,
    (invariantsEquivIntertwiningZero (TauCeti.stdOrthogonalRep ℝ n) l).finrank_eq,
    (intertwiningMapCongr (orthogonalTensorRep_def n 0).symm
      (orthogonalTensorRep_def n l).symm).finrank_eq]
  simpa using finrank_intertwiningMap_orthogonal_of_even (k := 0) (by omega) (by simpa using heven)

/-- Linear spanning map `B_0^l(2m) →ₗ[ℝ] (symplecticTensorRep m l).invariants` for `Sp(2m)`
biases. -/
noncomputable def symplecticBiasSpanningMap (m l : ℕ) :
    BrauerSpace 0 l (2 * m) →ₗ[ℝ] (symplecticTensorRep m l).invariants :=
  (invariantsCongr (symplecticTensorRep_def m l).symm).toLinearMap ∘ₗ
    (invariantsEquivIntertwiningZero (TauCeti.stdSymplecticRep ℝ m) l).symm.toLinearMap ∘ₗ
      (intertwiningMapCongr (symplecticTensorRep_def m 0)
        (symplecticTensorRep_def m l)).toLinearMap ∘ₗ symplecticSpanningMap m 0 l

/-- Bias basis vector in `(ℝ^{2m})^{⊗ l}` associated with `β : BrauerDiagramKL 0 l`. -/
noncomputable def symplecticBiasVector (m l : ℕ) (β : BrauerDiagramKL 0 l) :
    ⨂[ℝ]^l ((Fin m ⊕ Fin m) → ℝ) :=
  symplecticDiagramHom m 0 l β (PiTensorProduct.tprod ℝ isEmptyElim)

theorem symplecticBiasSpanningMap_surjective (m l : ℕ) :
    Function.Surjective (symplecticBiasSpanningMap m l) :=
  (invariantsCongr (symplecticTensorRep_def m l).symm).surjective.comp <|
    (invariantsEquivIntertwiningZero _ l).symm.surjective.comp <|
      (intertwiningMapCongr (symplecticTensorRep_def m 0)
        (symplecticTensorRep_def m l)).surjective.comp (symplecticSpanningMap_surjective m 0 l)

/-- **Section 7.2 bias spanning theorem for $Sp(2m)$ (`k = 0`)**:
`{ symplecticBiasVector m l β | β : BrauerDiagramKL 0 l }` spans
`(symplecticTensorRep m l).invariants`. -/
theorem span_symplecticBiasVector_eq (m l : ℕ) :
    Submodule.span ℝ (Set.range (symplecticBiasVector m l)) =
      (symplecticTensorRep m l).invariants :=
  span_biasVector_eq_of_surjective (symplecticTensorRep_def m 0) (symplecticTensorRep_def m l)
    (symplecticDiagramHom m 0 l) (span_range_symplecticDiagramHom m 0 l)

theorem symplecticBiasSpanningMap_bijective {m l : ℕ} (hle : l ≤ 2 * m) :
    Function.Bijective (symplecticBiasSpanningMap m l) :=
  (invariantsCongr (symplecticTensorRep_def m l).symm).bijective.comp <|
    (invariantsEquivIntertwiningZero _ l).symm.bijective.comp <|
      (intertwiningMapCongr (symplecticTensorRep_def m 0)
        (symplecticTensorRep_def m l)).bijective.comp (symplecticSpanningMap_bijective (by omega))

theorem symplecticInvariants_eq_bot_of_odd {m l : ℕ} (hodd : Odd l) :
    (symplecticTensorRep m l).invariants = ⊥ := by
  have := isEmpty_brauerDiagramKL_of_odd (k := 0) (by simpa using hodd)
  rw [← span_symplecticBiasVector_eq, Set.range_eq_empty, Submodule.span_empty]

theorem finrank_symplecticInvariants_of_even {m l : ℕ} (hle : l ≤ 2 * m) (heven : Even l) :
    Module.finrank ℝ (symplecticTensorRep m l).invariants = (l - 1).doubleFactorial := by
  rw [(invariantsCongr (symplecticTensorRep_def m l)).finrank_eq,
    (invariantsEquivIntertwiningZero (TauCeti.stdSymplecticRep ℝ m) l).finrank_eq,
    (intertwiningMapCongr (symplecticTensorRep_def m 0).symm
      (symplecticTensorRep_def m l).symm).finrank_eq]
  simpa using finrank_intertwiningMap_symplectic_of_even (k := 0) (by omega) (by simpa using heven)

/-- Linear spanning map `D_0^l(n) →ₗ[ℝ] (specialOrthogonalTensorRep n l).invariants` for `SO(n)`
biases. -/
noncomputable def specialOrthogonalBiasSpanningMap (n l : ℕ) :
    BrauerGroodSpace 0 l n →ₗ[ℝ] (specialOrthogonalTensorRep n l).invariants :=
  (invariantsCongr (specialOrthogonalTensorRep_def n l).symm).toLinearMap ∘ₗ
    (invariantsEquivIntertwiningZero (stdSpecialOrthogonalRep n) l).symm.toLinearMap ∘ₗ
      (intertwiningMapCongr (specialOrthogonalTensorRep_def n 0)
        (specialOrthogonalTensorRep_def n l)).toLinearMap ∘ₗ specialOrthogonalSpanningMap n 0 l

/-- Bias basis vector in `(ℝ^n)^{⊗ l}` associated with `β : BrauerDiagramKL 0 l` for `SO(n)`. -/
noncomputable def specialOrthogonalBrauerBiasVector (n l : ℕ) (β : BrauerDiagramKL 0 l) :
    ⨂[ℝ]^l (Fin n → ℝ) :=
  specialOrthogonalBrauerHom n 0 l β (PiTensorProduct.tprod ℝ isEmptyElim)

/-- Bias basis vector in `(ℝ^n)^{⊗ l}` associated with `α : BrauerGroodDiagram 0 l n` for
`SO(n)`. -/
noncomputable def groodBiasVector (n l : ℕ) (α : BrauerGroodDiagram 0 l n) :
    ⨂[ℝ]^l (Fin n → ℝ) :=
  groodDiagramHom n 0 l α (PiTensorProduct.tprod ℝ isEmptyElim)

theorem specialOrthogonalBiasSpanningMap_surjective (n l : ℕ) :
    Function.Surjective (specialOrthogonalBiasSpanningMap n l) :=
  (invariantsCongr (specialOrthogonalTensorRep_def n l).symm).surjective.comp <|
    (invariantsEquivIntertwiningZero _ l).symm.surjective.comp <|
      (intertwiningMapCongr (specialOrthogonalTensorRep_def n 0)
        (specialOrthogonalTensorRep_def n l)).surjective.comp
        (specialOrthogonalSpanningMap_surjective n 0 l)

/-- **Section 7.2 bias spanning theorem for $SO(n)$ (`k = 0`)**:
`{ specialOrthogonalBrauerBiasVector n l β } ∪ { groodBiasVector n l α }` spans
`(specialOrthogonalTensorRep n l).invariants`. -/
theorem span_specialOrthogonalBiasVector_eq (n l : ℕ) :
    Submodule.span ℝ (Set.range (specialOrthogonalBrauerBiasVector n l) ∪
        Set.range (groodBiasVector n l)) =
      (specialOrthogonalTensorRep n l).invariants := by
  have hsum : Submodule.span ℝ (Set.range fun d : BrauerDiagramKL 0 l ⊕ BrauerGroodDiagram 0 l n ↦
      Sum.elim (specialOrthogonalBrauerHom n 0 l) (groodDiagramHom n 0 l) d) = ⊤ := by
    rw [Set.Sum.elim_range]; exact span_specialOrthogonalDiagramHom_eq_top n 0 l
  rw [← Set.Sum.elim_range]
  have hfn : Set.range (Sum.elim (specialOrthogonalBrauerBiasVector n l) (groodBiasVector n l)) =
      Set.range fun d ↦ Sum.elim (specialOrthogonalBrauerHom n 0 l) (groodDiagramHom n 0 l) d
        (PiTensorProduct.tprod ℝ isEmptyElim) := by
    congr 1; ext d; cases d <;> rfl
  rw [hfn]
  exact span_biasVector_eq_of_surjective (specialOrthogonalTensorRep_def n 0)
    (specialOrthogonalTensorRep_def n l) _ hsum

theorem specialOrthogonalInvariants_eq_bot_of_odd_or {n l : ℕ}
    (hodd : Odd l) (h : l < n ∨ Even n) :
    (specialOrthogonalTensorRep n l).invariants = ⊥ := by
  have := isEmpty_brauerDiagramKL_of_odd (k := 0) (by simpa using hodd)
  have := h.elim (fun hlt ↦ isEmpty_brauerGroodDiagram_of_lt (k := 0) (l := l) (by simpa using hlt))
    fun hev ↦ isEmpty_brauerGroodDiagram_of_parity (k := 0) (l := l) fun hpar ↦
      (Nat.not_even_iff_odd.mpr (by simpa using hodd)) (hpar.mp hev)
  rw [← span_specialOrthogonalBiasVector_eq, Set.range_eq_empty, Set.range_eq_empty,
    Set.empty_union, Submodule.span_empty]

end Papers.arxiv_2212_08630
