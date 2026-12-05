module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olgun Durmaz, Aydin Gezer, "Conjugate
   Connections and their Applications on Pure Metallic Metric Geometries", arXiv:2206.00957,
   https://arxiv.org/abs/2206.00957. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import TauCeti.Geometry.Manifold.VectorBundle.Hom

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Metallic Structures, Nijenhuis Tensor, and $J$-Conjugate Connections

This module formalizes Sections 1 and 2 of *Conjugate Connections and their Applications on Pure
Metallic Metric Geometries* by Olgun Durmaz and Aydin Gezer (`arXiv:2206.00957`).

A metallic structure on a smooth real manifold $M$ is a smooth tangent bundle automorphism $J$
satisfying the quadratic polynomial identity $J^2 = p J + q I$ for real constants
$p, q \in \mathbb{R}$. We develop the pointwise inverse $J^{-1}$, the Nijenhuis tensor $N_A$ for
smooth tangent bundle endomorphisms, integrability, $J$-connections (parallel endomorphisms),
Codazzi-coupled pairs $(\nabla, J)$, and the $J$-conjugate connection
$\nabla^J_X Y = J^{-1}(\nabla_X(JY))$.

## Main declarations

- `MetallicStructure`: smooth tangent bundle automorphisms satisfying $J^2 = p J + q I$, with
  triviality predicate `MetallicStructure.IsTrivial` ($p = 0$) and inverse `MetallicStructure.inv`.
- `nijenhuisTensor`, `IsIntegrable`: the Nijenhuis $(1,2)$-tensor of a smooth endomorphism section
  and its vanishing condition, together with the model-space derivative formula
  `nijenhuisTensor_eq_fderiv`.
- `IsParallelEndo`, `IsCodazziEndo`: parallel endomorphisms ($\nabla J = 0$) and Codazzi-coupled
  pairs ($(\nabla_X J)Y = (\nabla_Y J)X$).
- `jConjugateConnection`: the $J$-conjugate connection $\nabla^J_X Y = J^{-1}(\nabla_X(JY))$ and
  its smoothness instance `instContMDiffCovariantDerivativeJConjugate`.
- `tfae_isCodazziEndo_jConjugateConnection`: equivalence of Codazzi coupling of $(\nabla, J)$,
  equality of torsions $T^{\nabla^J} = T^\nabla$, and Codazzi coupling of $(\nabla^J, J^{-1})$.
- `jConjugateConnection_jConjugateConnection_eq_of_isTrivial` and
  `difference_jConjugateConnection_jConjugateConnection_eq_zero_of_isTrivial`: involutivity of
  $J$-conjugation for trivial metallic structures ($p = 0$).
- `isCodazziEndo_jConjugateConnection_iff`: $(\nabla^J, J)$ is Codazzi-coupled if and only if
  $(\nabla, J)$ is Codazzi-coupled, for every metallic structure.
- `IsCodazziEndo.nijenhuisTensor_apply_eq` and `IsCodazziEndo.isIntegrable_of_isTorsionFree`:
  formula for $N_J$ under Codazzi coupling and integrability from torsion-freeness.

## Source correspondence

All declarations live in `Papers.arxiv_2206_00957` and correspond to
`main.tex`:

- Lines 137–138, 144–154 (Definition 1): `MetallicStructure`, `MetallicStructure.IsTrivial`,
  `MetallicStructure.inv`.
- Lines 158–168 (Definition 2): `nijenhuisTensor`, `IsIntegrable`.
- Lines 170–173 (Definition 3): `IsParallelEndo`.
- Lines 235–239: `jConjugateConnection`.
- Lines 249–255: `IsCodazziEndo`.
- Lines 262–303 (Proposition 2; Eqs. (2.1) and (2.2)): `hom_sub_swap_eq_apply_torsion_sub`,
  `hom_jConjugateConnection_inv_sub_swap`, `tfae_isCodazziEndo_jConjugateConnection`.
- Lines 310–332 (Proposition 3): `jConjugateConnection_jConjugateConnection_apply`,
  `jConjugateConnection_jConjugateConnection_eq_of_isTrivial`,
  `difference_jConjugateConnection_jConjugateConnection_eq_zero_of_isTrivial`.
- Lines 348–377 (Proposition 4 and converse remark): `hom_jConjugateConnection_sub_swap`,
  `IsCodazziEndo.jConjugateConnection`, `isCodazziEndo_jConjugateConnection_iff`.
- Lines 379–399 (Lemma 1 and Proposition 5): `IsCodazziEndo.nijenhuisTensor_apply_eq`,
  `IsCodazziEndo.isIntegrable_of_isTorsionFree`.
-/

public section

open Bundle FiberBundle VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2206_00957

section MetallicStructure

/-- A metallic structure on a smooth manifold `M`: a smooth tangent bundle automorphism `J`
satisfying the quadratic polynomial identity `J² = p J + q I` for real constants `p` and `q`. -/
@[ext]
structure MetallicStructure {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] where
  /-- The underlying smooth section of the tangent endomorphism bundle. -/
  toContMDiffSection :
    Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯
  /-- Every fibre endomorphism is bijective. -/
  bijective : ∀ x : M, Function.Bijective (toContMDiffSection x)
  /-- The linear coefficient `p` in `J² = p J + q I`. -/
  p : ℝ
  /-- The scalar coefficient `q` in `J² = p J + q I`. -/
  q : ℝ
  /-- The defining quadratic relation `J² = p J + q I` on every tangent space. -/
  sq_eq : ∀ (x : M) (v : TangentSpace I x),
    toContMDiffSection x (toContMDiffSection x v) = p • toContMDiffSection x v + q • v

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace MetallicStructure

/-- A metallic structure applies to a point and a tangent vector as `J x v`. -/
instance : CoeFun (MetallicStructure I M)
    fun _ ↦ (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x :=
  ⟨fun J ↦ J.toContMDiffSection⟩

/-- Coercion from a metallic structure to its underlying smooth endomorphism section. -/
instance : CoeOut (MetallicStructure I M)
    Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯ :=
  ⟨MetallicStructure.toContMDiffSection⟩

@[simp]
theorem toContMDiffSection_apply (J : MetallicStructure I M) (x : M) :
    J.toContMDiffSection x = J x := rfl

theorem coe_def (J : MetallicStructure I M) :
    (J : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x) = J.toContMDiffSection := rfl

/-- The underlying endomorphism section of a metallic structure is smooth. -/
theorem contMDiff (J : MetallicStructure I M) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x (J x)) :=
  J.toContMDiffSection.contMDiff

/-- The underlying endomorphism section of a metallic structure is differentiable at every point. -/
theorem mdifferentiableAt (J : MetallicStructure I M) (x : M) :
    MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (J y)) x :=
  J.contMDiff.mdifferentiableAt (by simp)

/-- Applying a metallic structure preserves vector fields differentiable at `x`. -/
theorem mdifferentiableAt_apply (J : MetallicStructure I M)
    {X : Π x : M, TangentSpace I x} {x : M} (hX : MDiffAt (T% X) x) :
    MDiffAt (T% fun y ↦ J y (X y)) x :=
  (J.mdifferentiableAt x).clm_bundle_apply hX

/-- Applying a metallic structure preserves `C^n` vector fields for `n ≤ ∞`. -/
theorem contMDiff_apply {n : ℕ∞ω} [ENat.LEInfty n] (J : MetallicStructure I M)
    {X : Π x : M, TangentSpace I x} (hX : CMDiff n (T% X)) :
    CMDiff n (T% fun y ↦ J y (X y)) :=
  (J.contMDiff.of_le ENat.LEInfty.out).clm_bundle_apply hX

/-- Applying a metallic structure twice satisfies `J x (J x v) = J.p • J x v + J.q • v`. -/
@[simp]
theorem apply_apply (J : MetallicStructure I M) (x : M) (v : TangentSpace I x) :
    J x (J x v) = J.p • J x v + J.q • v :=
  J.sq_eq x v

/-- Operator identity `(J x).comp (J x) = J.p • J x + J.q • id` on each tangent space. -/
theorem sq_comp_eq (J : MetallicStructure I M) (x : M) :
    (J x).comp (J x) = J.p • J x + J.q • ContinuousLinearMap.id ℝ (TangentSpace I x) := by
  ext v
  simp

/-- A metallic structure is trivial when its linear coefficient `p` vanishes (`J² = q I`). -/
def IsTrivial (J : MetallicStructure I M) : Prop :=
  J.p = 0

/-- Characterization of trivial metallic structures. -/
theorem isTrivial_iff (J : MetallicStructure I M) : J.IsTrivial ↔ J.p = 0 :=
  Iff.rfl

/-- When `q = 0`, bijectivity forces `J x v = J.p • v` everywhere. -/
@[simp]
theorem apply_eq_p_smul_of_q_eq_zero (J : MetallicStructure I M) (hq : J.q = 0)
    (x : M) (v : TangentSpace I x) : J x v = J.p • v := by
  obtain ⟨w, hw⟩ := (J.bijective x).surjective v
  have hsq := J.apply_apply x w
  rw [hw, hq, zero_smul, add_zero] at hsq
  exact hsq

end MetallicStructure

section FiniteDimensional

variable [FiniteDimensional ℝ E]

namespace MetallicStructure

/-- On a finite-dimensional manifold, every fibre map of a metallic structure is an invertible
continuous linear map. -/
theorem isInvertible (J : MetallicStructure I M) (x : M) : (J x).IsInvertible := by
  let _ : T2Space (TangentSpace I x) := FiberBundle.t2Space E (TangentSpace I) x
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  exact ⟨(LinearEquiv.ofBijective (J x).toLinearMap (J.bijective x)).toContinuousLinearEquiv,
    rfl⟩

/-- The pointwise inverse of a metallic structure on a finite-dimensional manifold, again as a
metallic structure. When `J.q ≠ 0`, `J⁻¹ = q⁻¹ (J - p I)` has parameters `(-p / q, q⁻¹)`; when
`J.q = 0`, `J = p I` and `J⁻¹ = p⁻¹ I` has parameters `(p⁻¹, 0)`. -/
def inv (J : MetallicStructure I M) : MetallicStructure I M where
  toContMDiffSection :=
    ⟨fun x ↦ (J x).inverse, by
      have := FiniteDimensional.completeSpace ℝ E
      exact J.contMDiff.clm_bundle_inverse J.isInvertible⟩
  bijective x := (J.isInvertible x).inverse.bijective
  p := if J.q = 0 then J.p⁻¹ else -J.p / J.q
  q := if J.q = 0 then 0 else J.q⁻¹
  sq_eq x v := by
    simp only [ContMDiffSection.coeFn_mk]
    by_cases hq : J.q = 0
    · simp only [hq, ↓reduceIte, zero_smul, add_zero]
      by_cases hv : v = 0
      · simp [hv]
      · have hp : J.p ≠ 0 := by
          intro hp0
          have h0 : J x v = J x 0 := by
            rw [J.apply_eq_p_smul_of_q_eq_zero hq x v, hp0, zero_smul, map_zero]
          exact hv ((J.bijective x).injective h0)
        have hinv_eq (u : TangentSpace I x) : (J x).inverse u = J.p⁻¹ • u := by
          rw [(J.isInvertible x).inverse_apply_eq, map_smul,
            J.apply_eq_p_smul_of_q_eq_zero hq, smul_smul, inv_mul_cancel₀ hp, one_smul]
        rw [hinv_eq, hinv_eq]
    · simp only [hq, ↓reduceIte]
      have hinv_eq (u : TangentSpace I x) :
          (J x).inverse u = J.q⁻¹ • (J x u - J.p • u) := by
        rw [(J.isInvertible x).inverse_apply_eq, map_smul, map_sub, map_smul,
          J.apply_apply]
        simp only [smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hq, one_smul]
        module
      rw [hinv_eq ((J x).inverse v), (J.isInvertible x).self_apply_inverse]
      rw [smul_sub, ← smul_assoc, smul_eq_mul, neg_div, div_eq_mul_inv, mul_comm J.p J.q⁻¹]
      module

/-- Pointwise operator formula for `MetallicStructure.inv` via `ContinuousLinearMap.inverse`. -/
theorem inv_apply (J : MetallicStructure I M) (x : M) : J.inv x = (J x).inverse := by
  rw [inv]
  rfl

@[simp]
theorem apply_inv_apply (J : MetallicStructure I M) (x : M) (v : TangentSpace I x) :
    J x (J.inv x v) = v := by
  rw [inv_apply]
  exact (J.isInvertible x).self_apply_inverse v

@[simp]
theorem inv_apply_self (J : MetallicStructure I M) (x : M) (v : TangentSpace I x) :
    J.inv x (J x v) = v := by
  rw [inv_apply]
  exact (J.isInvertible x).inverse_apply_self v

@[simp]
theorem inv_inv_apply (J : MetallicStructure I M) (x : M) (v : TangentSpace I x) :
    J.inv.inv x v = J x v := by
  rw [inv_apply, inv_apply, (J.isInvertible x).inverse_inverse]

@[simp]
theorem inv_p_of_ne_zero (J : MetallicStructure I M) (hq : J.q ≠ 0) :
    J.inv.p = -J.p / J.q := by
  simp [inv, hq]

@[simp]
theorem inv_q_of_ne_zero (J : MetallicStructure I M) (hq : J.q ≠ 0) :
    J.inv.q = J.q⁻¹ := by
  simp [inv, hq]

@[simp]
theorem inv_apply_of_q_ne_zero (J : MetallicStructure I M) (hq : J.q ≠ 0)
    (x : M) (v : TangentSpace I x) :
    J.inv x v = J.q⁻¹ • (J x v - J.p • v) := by
  rw [inv_apply, (J.isInvertible x).inverse_apply_eq, map_smul, map_sub, map_smul,
    J.apply_apply]
  simp only [smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hq, one_smul]
  module

@[simp]
theorem inv_p_of_eq_zero (J : MetallicStructure I M) (hq : J.q = 0) :
    J.inv.p = J.p⁻¹ := by
  simp [inv, hq]

@[simp]
theorem inv_q_of_eq_zero (J : MetallicStructure I M) (hq : J.q = 0) :
    J.inv.q = 0 := by
  simp [inv, hq]

/-- When `J.q = 0`, `J.inv` acts as scalar multiplication by `J.p⁻¹`. -/
theorem inv_apply_of_q_eq_zero (J : MetallicStructure I M) (hq : J.q = 0)
    (x : M) (v : TangentSpace I x) :
    J.inv x v = J.p⁻¹ • v := by
  by_cases hv : v = 0
  · simp [hv]
  · have hp : J.p ≠ 0 := by
      intro hp0
      have h0 : J x v = J x 0 := by
        rw [J.apply_eq_p_smul_of_q_eq_zero hq x v, hp0, zero_smul, map_zero]
      exact hv ((J.bijective x).injective h0)
    rw [inv_apply, (J.isInvertible x).inverse_apply_eq, map_smul,
      J.apply_eq_p_smul_of_q_eq_zero hq, smul_smul, inv_mul_cancel₀ hp, one_smul]

/-- Taking the inverse of a metallic structure twice recovers the original metallic structure. -/
theorem inv_inv (J : MetallicStructure I M) : J.inv.inv = J := by
  ext x v
  · exact J.inv_inv_apply x v
  · by_cases hq : J.q = 0
    · simp [hq]
    · simp only [inv_p_of_ne_zero, inv_q_of_ne_zero, hq, inv_ne_zero, ne_eq, not_false_eq_true]
      field_simp [hq]
  · by_cases hq : J.q = 0
    · simp [hq]
    · simp [hq]

end MetallicStructure

end FiniteDimensional

end MetallicStructure

section Nijenhuis

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

private lemma mdifferentiableAt_endoSection_apply
    (A : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    {X : Π x : M, TangentSpace I x} {x : M} (hX : MDiffAt (T% X) x) :
    MDiffAt (T% fun y ↦ A y (X y)) x :=
  (A.contMDiff.mdifferentiableAt (by simp)).clm_bundle_apply hX

private def nijenhuisAux
    (A : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    (X Y : Π x : M, TangentSpace I x) (x : M) :
    TangentSpace I x :=
  mlieBracket I (fun y ↦ A y (X y)) (fun y ↦ A y (Y y)) x -
    A x (mlieBracket I (fun y ↦ A y (X y)) Y x) -
    A x (mlieBracket I X (fun y ↦ A y (Y y)) x) +
    A x (A x (mlieBracket I X Y x))

private lemma nijenhuisAux_swap
    (A : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    (X Y : Π x : M, TangentSpace I x) (x : M) :
    nijenhuisAux A X Y x = -nijenhuisAux A Y X x := by
  simp only [nijenhuisAux]
  rw [mlieBracket_swap_apply (V := fun y ↦ A y (X y)),
    mlieBracket_swap_apply (V := fun y ↦ A y (X y)) (W := Y),
    mlieBracket_swap_apply (V := X) (W := fun y ↦ A y (Y y)),
    mlieBracket_swap_apply (V := X) (W := Y)]
  simp only [map_neg]
  abel

section FiniteDimensional

variable [FiniteDimensional ℝ E]

private theorem nijenhuisAux_tensorial₁
    (A : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    (Y : Π x : M, TangentSpace I x) (x : M) :
    TensorialAt I E (nijenhuisAux A · Y x) x where
  smul {f X} hf hX := by
    have := FiniteDimensional.completeSpace ℝ E
    have hAX := mdifferentiableAt_endoSection_apply A hX
    have hAfX : (fun y ↦ A y ((f • X) y)) = f • fun y ↦ A y (X y) := by
      ext y
      simp
    simp only [nijenhuisAux, hAfX, mlieBracket_smul_left hf hX, mlieBracket_smul_left hf hAX,
      map_add, map_smul]
    module
  add {X X'} hX hX' := by
    have := FiniteDimensional.completeSpace ℝ E
    have hAX := mdifferentiableAt_endoSection_apply A hX
    have hAX' := mdifferentiableAt_endoSection_apply A hX'
    have hAXX' : (fun y ↦ A y ((X + X') y)) =
        (fun y ↦ A y (X y)) + fun y ↦ A y (X' y) := by
      ext y
      simp
    simp only [nijenhuisAux, hAXX', mlieBracket_add_left hX hX',
      mlieBracket_add_left hAX hAX', map_add]
    abel

private theorem nijenhuisAux_tensorial₂
    (A : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    (X : Π x : M, TangentSpace I x) (x : M) :
    TensorialAt I E (nijenhuisAux A X · x) x where
  smul {f Y} hf hY := by
    rw [nijenhuisAux_swap, (nijenhuisAux_tensorial₁ A X x).smul hf hY,
      nijenhuisAux_swap A Y X]
    simp
  add {Y Y'} hY hY' := by
    rw [nijenhuisAux_swap, (nijenhuisAux_tensorial₁ A X x).add hY hY',
      nijenhuisAux_swap A Y X, nijenhuisAux_swap A Y' X]
    abel

/-- The Nijenhuis tensor of a smooth tangent bundle endomorphism `A` at `x`: the continuous
bilinear map whose value on differentiable vector fields `X` and `Y` is
`[AX, AY] - A[AX, Y] - A[X, AY] + A²[X, Y]` at `x`. -/
def nijenhuisTensor
    (A : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  have := FiniteDimensional.completeSpace ℝ E
  TensorialAt.mkHom₂ (nijenhuisAux A · · x) x
    (fun Y _ ↦ nijenhuisAux_tensorial₁ A Y x) (fun X _ ↦ nijenhuisAux_tensorial₂ A X x)

/-- On vector fields differentiable at `x`, the Nijenhuis tensor evaluates as
`[AX, AY] - A[AX, Y] - A[X, AY] + A²[X, Y]`. -/
theorem nijenhuisTensor_apply
    (A : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    {X Y : Π x : M, TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    nijenhuisTensor A x (X x) (Y x) =
      mlieBracket I (fun y ↦ A y (X y)) (fun y ↦ A y (Y y)) x -
        A x (mlieBracket I (fun y ↦ A y (X y)) Y x) -
        A x (mlieBracket I X (fun y ↦ A y (Y y)) x) +
        A x (A x (mlieBracket I X Y x)) :=
  have := FiniteDimensional.completeSpace ℝ E
  TensorialAt.mkHom₂_apply _ _ hX hY

/-- Evaluation of the Nijenhuis tensor at `x` through local extensions of tangent vectors. -/
theorem nijenhuisTensor_apply_eq_extend
    (A : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    (x : M) (v w : TangentSpace I x) :
    nijenhuisTensor A x v w =
      mlieBracket I (fun y ↦ A y (extend E v y)) (fun y ↦ A y (extend E w y)) x -
        A x (mlieBracket I (fun y ↦ A y (extend E v y)) (extend E w) x) -
        A x (mlieBracket I (extend E v) (fun y ↦ A y (extend E w y)) x) +
        A x (A x (mlieBracket I (extend E v) (extend E w) x)) := by
  have := FiniteDimensional.completeSpace ℝ E
  exact TensorialAt.mkHom₂_apply_eq_extend _ _ v w

/-- The Nijenhuis tensor is skew-symmetric in its two tangent vector arguments. -/
theorem nijenhuisTensor_antisymm
    (A : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    (x : M) (v w : TangentSpace I x) :
    nijenhuisTensor A x v w = -nijenhuisTensor A x w v := by
  have := FiniteDimensional.completeSpace ℝ E
  have h : nijenhuisTensor A x v w = nijenhuisAux A (extend E v) (extend E w) x :=
    TensorialAt.mkHom₂_apply_eq_extend _ _ v w
  have h' : nijenhuisTensor A x w v = nijenhuisAux A (extend E w) (extend E v) x :=
    TensorialAt.mkHom₂_apply_eq_extend _ _ w v
  rw [h, h', nijenhuisAux_swap]

/-- The Nijenhuis tensor vanishes on repeated arguments. -/
@[simp]
theorem nijenhuisTensor_self
    (A : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    (x : M) (v : TangentSpace I x) :
    nijenhuisTensor A x v v = 0 := by
  linear_combination (norm := module) (2⁻¹ : ℝ) • nijenhuisTensor_antisymm A x v v

/-- Vanishing of the Nijenhuis tensor characterized on differentiable vector fields. -/
theorem nijenhuisTensor_eq_zero_iff
    (A : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) :
    nijenhuisTensor A = 0 ↔ ∀ {X Y : Π x : M, TangentSpace I x} {x : M},
      MDiffAt (T% X) x → MDiffAt (T% Y) x →
        mlieBracket I (fun y ↦ A y (X y)) (fun y ↦ A y (Y y)) x +
          A x (A x (mlieBracket I X Y x)) =
          A x (mlieBracket I (fun y ↦ A y (X y)) Y x) +
            A x (mlieBracket I X (fun y ↦ A y (Y y)) x) := by
  constructor
  · intro h X Y x hX hY
    have h' := nijenhuisTensor_apply A hX hY
    rw [h] at h'
    simp only [Pi.zero_apply, zero_apply] at h'
    rw [← sub_eq_zero]
    calc mlieBracket I (fun y ↦ A y (X y)) (fun y ↦ A y (Y y)) x +
            A x (A x (mlieBracket I X Y x)) -
            (A x (mlieBracket I (fun y ↦ A y (X y)) Y x) +
              A x (mlieBracket I X (fun y ↦ A y (Y y)) x))
        = mlieBracket I (fun y ↦ A y (X y)) (fun y ↦ A y (Y y)) x -
            A x (mlieBracket I (fun y ↦ A y (X y)) Y x) -
            A x (mlieBracket I X (fun y ↦ A y (Y y)) x) +
            A x (A x (mlieBracket I X Y x)) := by abel
      _ = 0 := h'.symm
  · intro h
    ext x v w
    rw [nijenhuisTensor_apply_eq_extend]
    have h' := h (X := extend E v) (Y := extend E w)
      (mdifferentiableAt_extend ..) (mdifferentiableAt_extend ..)
    simp only [Pi.zero_apply, zero_apply]
    calc mlieBracket I (fun y ↦ A y (extend E v y)) (fun y ↦ A y (extend E w y)) x -
            A x (mlieBracket I (fun y ↦ A y (extend E v y)) (extend E w) x) -
            A x (mlieBracket I (extend E v) (fun y ↦ A y (extend E w y)) x) +
            A x (A x (mlieBracket I (extend E v) (extend E w) x))
        = (mlieBracket I (fun y ↦ A y (extend E v y)) (fun y ↦ A y (extend E w y)) x +
              A x (A x (mlieBracket I (extend E v) (extend E w) x))) -
            (A x (mlieBracket I (fun y ↦ A y (extend E v y)) (extend E w) x) +
              A x (mlieBracket I (extend E v) (fun y ↦ A y (extend E w y)) x)) := by abel
      _ = 0 := sub_eq_zero.mpr h'

/-- A smooth tangent bundle endomorphism is integrable when its Nijenhuis tensor vanishes
identically. -/
def IsIntegrable
    (A : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) : Prop :=
  ∀ x : M, nijenhuisTensor A x = 0

/-- Pointwise definition of integrability. -/
theorem isIntegrable_def
    (A : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) :
    IsIntegrable A ↔ ∀ x : M, nijenhuisTensor A x = 0 :=
  Iff.rfl

/-- Integrability is equivalent to vanishing of the Nijenhuis tensor section. -/
theorem isIntegrable_iff
    (A : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) :
    IsIntegrable A ↔ nijenhuisTensor A = 0 :=
  funext_iff.symm

end FiniteDimensional

end Nijenhuis

section ModelSpace

/-- On a finite-dimensional real normed vector space, compute the Nijenhuis tensor from a local
formula `B` for `A` via Fréchet derivatives. -/
theorem nijenhuisTensor_eq_fderiv
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (A : Cₛ^∞⟮𝓘(ℝ, V); V →L[ℝ] V,
      fun x : V ↦ TangentSpace 𝓘(ℝ, V) x →L[ℝ] TangentSpace 𝓘(ℝ, V) x⟯)
    (B : V → V →L[ℝ] V) (x : V)
    (hB : (fun y ↦ (A y : V →L[ℝ] V)) =ᶠ[𝓝 x] B) (v w : V) :
    nijenhuisTensor A x v w =
      fderiv ℝ (fun y ↦ B y w) x (B x v) -
        fderiv ℝ (fun y ↦ B y v) x (B x w) +
        B x (fderiv ℝ (fun y ↦ B y v) x w) -
        B x (fderiv ℝ (fun y ↦ B y w) x v) := by
  have := FiniteDimensional.completeSpace ℝ V
  have hconst (u : V) :=
    (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt
      (𝕜 := ℝ) (V := fun _ : V ↦ u) (x := x)).mpr (differentiableAt_const (c := u))
  have h := nijenhuisTensor_apply A (hconst v) (hconst w)
  rw [mlieBracket_const_model_space, mlieBracket_eq_lieBracket,
    mlieBracket_eq_lieBracket (V := fun y ↦ A y v) (W := fun _ : V ↦ w),
    mlieBracket_eq_lieBracket (V := fun _ : V ↦ v) (W := fun y ↦ A y w)] at h
  let K : V → V →L[ℝ] V := fun y ↦ A y
  have hBx : K x = B x := hB.self_of_nhds
  have hd (u : V) : fderiv ℝ (fun y ↦ K y u) x = fderiv ℝ (fun y ↦ B y u) x := by
    have heq : (fun y ↦ K y u) =ᶠ[𝓝 x] (fun y ↦ B y u) :=
      hB.mono fun y hy ↦ congrArg (fun D : V →L[ℝ] V ↦ D u) hy
    exact heq.fderiv_eq
  have hmodel : (nijenhuisTensor A x v w : V) =
      VectorField.lieBracket ℝ (fun y ↦ K y v) (fun y ↦ K y w) x -
        K x (VectorField.lieBracket ℝ (fun y ↦ K y v) (fun _ ↦ w) x) -
        K x (VectorField.lieBracket ℝ (fun _ ↦ v) (fun y ↦ K y w) x) +
        K x (K x (0 : V)) := h
  simpa only [VectorField.lieBracket, hd, hBx, fderiv_const_apply,
    zero_apply, sub_zero, zero_sub, map_zero, add_zero, map_neg,
    sub_neg_eq_add] using hmodel

end ModelSpace

section ConnectionsAndCodazzi

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A smooth tangent bundle endomorphism `A` is parallel for `cov` (so `cov` is an
`A`-connection) when `cov.hom cov A` vanishes identically. -/
def IsParallelEndo (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (A : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) : Prop :=
  ∀ x : M, cov.hom cov A x = 0

/-- Unfolding lemma for `IsParallelEndo`. -/
theorem isParallelEndo_def (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (A : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) :
    IsParallelEndo cov A ↔ ∀ x : M, cov.hom cov A x = 0 :=
  Iff.rfl

/-- A smooth endomorphism `A` is parallel for `cov` iff `cov` commutes with applying `A` to
differentiable vector fields. -/
theorem isParallelEndo_iff_forall (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (A : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) :
    IsParallelEndo cov A ↔
      ∀ ⦃x : M⦄ ⦃Y : Π y : M, TangentSpace I y⦄, MDiffAt (T% Y) x →
        ∀ v : TangentSpace I x, cov (fun y ↦ A y (Y y)) x v = A x (cov Y x v) := by
  have := FiniteDimensional.completeSpace ℝ E
  have hA (x : M) : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (A y)) x :=
    A.contMDiff.mdifferentiableAt (by simp)
  constructor
  · intro h x Y hY v
    have h0 := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x ↦
      L v (Y x)) (h x)
    rw [cov.hom_apply cov (hA x) hY v] at h0
    exact sub_eq_zero.mp h0
  · intro h x
    ext v u
    rw [cov.hom_apply_eq_extend cov (hA x) v u,
      h (mdifferentiableAt_extend ..) v, sub_self,
      zero_apply, zero_apply]

/-- A parallel endomorphism commutes with covariant differentiation along differentiable vector
fields. -/
theorem IsParallelEndo.apply_eq
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {A : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯}
    (h : IsParallelEndo cov A) {x : M} {Y : Π y : M, TangentSpace I y}
    (hY : MDiffAt (T% Y) x) (v : TangentSpace I x) :
    cov (fun y ↦ A y (Y y)) x v = A x (cov Y x v) :=
  (isParallelEndo_iff_forall cov A).mp h hY v

/-- At any point, the induced Hom covariant derivative of a parallel endomorphism is zero. -/
theorem IsParallelEndo.hom_eq_zero
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {A : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯}
    (h : IsParallelEndo cov A) (x : M) : cov.hom cov A x = 0 :=
  h x

/-- A connection `cov` and a smooth endomorphism `A` are Codazzi-coupled when
`(∇_u A) v = (∇_v A) u` for all tangent vectors `u` and `v`. -/
def IsCodazziEndo (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (A : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) : Prop :=
  ∀ (x : M) (u v : TangentSpace I x), cov.hom cov A x u v = cov.hom cov A x v u

/-- Pointwise definition of Codazzi coupling between a connection and a smooth endomorphism. -/
theorem isCodazziEndo_def (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (A : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) :
    IsCodazziEndo cov A ↔
      ∀ (x : M) (u v : TangentSpace I x), cov.hom cov A x u v = cov.hom cov A x v u :=
  Iff.rfl

/-- Vector-field characterization of Codazzi coupling for a smooth endomorphism. -/
theorem isCodazziEndo_iff (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (A : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) :
    IsCodazziEndo cov A ↔
      ∀ ⦃x : M⦄ ⦃X Y : Π y : M, TangentSpace I y⦄,
        MDiffAt (T% X) x → MDiffAt (T% Y) x →
          cov (fun y ↦ A y (Y y)) x (X x) - A x (cov Y x (X x)) =
            cov (fun y ↦ A y (X y)) x (Y x) - A x (cov X x (Y x)) := by
  have := FiniteDimensional.completeSpace ℝ E
  have hA (x : M) : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (A y)) x :=
    A.contMDiff.mdifferentiableAt (by simp)
  constructor
  · intro h x X Y hX hY
    rw [← cov.hom_apply cov (hA x) hY (X x), ← cov.hom_apply cov (hA x) hX (Y x)]
    exact h x (X x) (Y x)
  · intro h x u v
    rw [cov.hom_apply_eq_extend cov (hA x) u v, cov.hom_apply_eq_extend cov (hA x) v u]
    simpa only [extend_apply_self] using
      h (mdifferentiableAt_extend ..) (mdifferentiableAt_extend ..)

/-- Every parallel endomorphism is Codazzi-coupled with its connection. -/
theorem IsCodazziEndo.of_isParallelEndo
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {A : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯}
    (h : IsParallelEndo cov A) : IsCodazziEndo cov A := by
  intro x u v
  simp [h x]

/-- Symmetry of the covariant derivative of a Codazzi-coupled endomorphism. -/
theorem IsCodazziEndo.hom_comm
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {A : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯}
    (h : IsCodazziEndo cov A) (x : M) (u v : TangentSpace I x) :
    cov.hom cov A x u v = cov.hom cov A x v u :=
  h x u v

/-- For any metallic structure `J` and connection `cov`,
`(∇_v J)(J u) + J((∇_v J) u) = J.p • (∇_v J) u`. -/
theorem hom_apply_add_apply_hom (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (J : MetallicStructure I M) (x : M) (v u : TangentSpace I x) :
    cov.hom cov J x v (J x u) + J x (cov.hom cov J x v u) = J.p • cov.hom cov J x v u := by
  have := FiniteDimensional.completeSpace ℝ E
  let Y : Π y : M, TangentSpace I y := extend E u
  have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend ..
  have hJY : MDiffAt (T% fun y ↦ J y (Y y)) x := J.mdifferentiableAt_apply hY
  have hJsq : (fun y ↦ J y (J y (Y y))) = J.p • (fun y ↦ J y (Y y)) + J.q • Y := by
    ext y
    simp
  have h1 : cov.hom cov J x v (J x u) =
      cov (fun y ↦ J y (J y (Y y))) x v - J x (cov (fun y ↦ J y (Y y)) x v) := by
    have ha := cov.hom_apply cov (J.mdifferentiableAt x) hJY v
    simpa [Y] using ha
  have h2 : cov (fun y ↦ J y (J y (Y y))) x v =
      J.p • cov (fun y ↦ J y (Y y)) x v + J.q • cov Y x v := by
    rw [hJsq, cov.isCovariantDerivativeOnUniv.add
        (hJY.smul_const_section) (hY.smul_const_section),
      add_apply,
      cov.isCovariantDerivativeOnUniv.smul_const J.p hJY,
      cov.isCovariantDerivativeOnUniv.smul_const J.q hY]
    simp
  have h3 : cov.hom cov J x v u = cov (fun y ↦ J y (Y y)) x v - J x (cov Y x v) := by
    have ha := cov.hom_apply cov (J.mdifferentiableAt x) hY v
    simpa [Y] using ha
  rw [h1, h2, h3]
  simp only [map_sub, J.apply_apply, smul_sub]
  module

/-- Operator identity `(∇_v J) ∘ J + J ∘ (∇_v J) = J.p • (∇_v J)` for any metallic
structure `J`. -/
theorem hom_comp_add_hom_comp (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (J : MetallicStructure I M) (x : M) (v : TangentSpace I x) :
    (cov.hom cov J x v).comp (J x) + (J x).comp (cov.hom cov J x v) = J.p • cov.hom cov J x v := by
  ext u
  exact hom_apply_add_apply_hom cov J x v u

/-- Rearranged form `J ((∇_v J) u) = J.p • (∇_v J) u - (∇_v J)(J u)`. -/
theorem apply_hom_eq_of_isMetallic (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (J : MetallicStructure I M) (x : M) (v u : TangentSpace I x) :
    J x (cov.hom cov J x v u) = J.p • cov.hom cov J x v u - cov.hom cov J x v (J x u) :=
  eq_sub_of_add_eq' (hom_apply_add_apply_hom cov J x v u)

/-- When `J.q = 0`, `J` acts as `J.p • id` everywhere, so `cov.hom cov J` vanishes identically. -/
theorem hom_eq_zero_of_q_eq_zero (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (J : MetallicStructure I M) (hq : J.q = 0) (x : M) :
    cov.hom cov J x = 0 := by
  have := FiniteDimensional.completeSpace ℝ E
  ext v u
  rw [cov.hom_apply_eq_extend cov (J.mdifferentiableAt x) v u]
  have hsec : (fun y ↦ J y (extend E u y)) = J.p • extend E u := by
    ext y
    exact J.apply_eq_p_smul_of_q_eq_zero hq y (extend E u y)
  rw [hsec, cov.isCovariantDerivativeOnUniv.smul_const J.p (mdifferentiableAt_extend ..),
    smul_apply, J.apply_eq_p_smul_of_q_eq_zero hq, sub_self,
    zero_apply, zero_apply]

/-- The `J`-conjugate connection `∇^J_X Y = J⁻¹(∇_X(JY))` associated to a connection `cov` and a
metallic structure `J`. -/
def jConjugateConnection (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (J : MetallicStructure I M) : CovariantDerivative I E (TangentSpace I : M → Type _) where
  toFun Y x := (J.inv x).comp (cov (fun y ↦ J y (Y y)) x)
  isCovariantDerivativeOnUniv := {
    add := by
      intro Y Y' x hY hY' _
      have hadd : (fun y ↦ J y ((Y + Y') y)) =
          (fun y ↦ J y (Y y)) + fun y ↦ J y (Y' y) := by
        ext y
        simp
      rw [hadd, cov.isCovariantDerivativeOnUniv.add
          (J.mdifferentiableAt_apply hY) (J.mdifferentiableAt_apply hY'),
        ContinuousLinearMap.comp_add]
    leibniz := by
      intro Y f x hY hf _
      have hsmul : (fun y ↦ J y ((f • Y) y)) = f • fun y ↦ J y (Y y) := by
        ext y
        simp
      rw [hsmul, cov.isCovariantDerivativeOnUniv.leibniz (J.mdifferentiableAt_apply hY) hf,
        ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul]
      congr 1
      ext v
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.smulRight_apply]
      rw [map_smul, J.inv_apply_self] }

/-- Defining formula for `jConjugateConnection` as a `ContinuousLinearMap`. -/
theorem jConjugateConnection_def (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (J : MetallicStructure I M) (Y : Π x : M, TangentSpace I x) (x : M) :
    (jConjugateConnection cov J).toFun Y x = (J.inv x).comp (cov (fun y ↦ J y (Y y)) x) := by
  rw [jConjugateConnection]

/-- Evaluation of the `J`-conjugate connection: `(∇^J_v Y)_x = J_x⁻¹ (∇_v (JY)_x)`. -/
@[simp]
theorem jConjugateConnection_apply (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (J : MetallicStructure I M) (Y : Π x : M, TangentSpace I x) (x : M)
    (v : TangentSpace I x) :
    jConjugateConnection cov J Y x v = J.inv x (cov (fun y ↦ J y (Y y)) x v) := by
  rw [jConjugateConnection_def, ContinuousLinearMap.comp_apply]

/-- Smoothness of the `J`-conjugate connection when `cov` is `C^∞`. -/
instance instContMDiffCovariantDerivativeJConjugate
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (J : MetallicStructure I M)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] :
    CovariantDerivative.ContMDiffCovariantDerivative (jConjugateConnection cov J) ∞ where
  contMDiff.contMDiff {Y} hY := by
    rw [contMDiffOn_univ] at hY ⊢
    have hJY : CMDiff ∞ (T% fun y ↦ J y (Y y)) := J.contMDiff_apply (hY.of_le (by simp))
    have hcov : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x
          (cov (fun y ↦ J y (Y y)) x)) :=
      contMDiffOn_univ.mp
        (CovariantDerivative.ContMDiffCovariantDerivative.contMDiff.contMDiff hJY.contMDiffOn)
    exact (J.inv.contMDiff.clm_bundle_comp hcov).congr fun x ↦ by
      simp [jConjugateConnection]

private lemma mlieBracket_eq_covariantDerivative_sub_torsion
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {X Y : Π x : M, TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    mlieBracket I X Y x = cov Y x (X x) - cov X x (Y x) - cov.torsion x (X x) (Y x) := by
  have := FiniteDimensional.completeSpace ℝ E
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  rw [cov.torsion_apply hX hY]
  abel

/-- Relation between `(∇_u J) v - (∇_v J) u` and the difference of torsions of `∇^J` and `∇`. -/
theorem hom_sub_swap_eq_apply_torsion_sub
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (J : MetallicStructure I M)
    (x : M) (u v : TangentSpace I x) :
    cov.hom cov J x u v - cov.hom cov J x v u =
      J x ((jConjugateConnection cov J).torsion x u v - cov.torsion x u v) := by
  have := FiniteDimensional.completeSpace ℝ E
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let X : Π y : M, TangentSpace I y := extend E u
  let Y : Π y : M, TangentSpace I y := extend E v
  have hX : MDiffAt (T% X) x := mdifferentiableAt_extend ..
  have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend ..
  rw [cov.hom_apply_eq_extend cov (J.mdifferentiableAt x) u v,
    cov.hom_apply_eq_extend cov (J.mdifferentiableAt x) v u]
  have htJ := (jConjugateConnection cov J).torsion_apply hX hY
  have ht := cov.torsion_apply hX hY
  simp only [X, Y, extend_apply_self, jConjugateConnection_apply] at htJ ht
  rw [htJ, ht]
  simp only [map_sub, J.apply_inv_apply]
  abel

/-- Equivalent `J⁻¹`-form of `hom_sub_swap_eq_apply_torsion_sub`. -/
theorem inv_hom_sub_swap (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (J : MetallicStructure I M) (x : M) (u v : TangentSpace I x) :
    J.inv x (cov.hom cov J x u v - cov.hom cov J x v u) =
      (jConjugateConnection cov J).torsion x u v - cov.torsion x u v := by
  rw [hom_sub_swap_eq_apply_torsion_sub, J.inv_apply_self]

/-- Relation between `J ((∇^J_u J⁻¹) v - (∇^J_v J⁻¹) u)` and `T^∇(u, v) - T^{∇^J}(u, v)`. -/
theorem hom_jConjugateConnection_inv_sub_swap
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (J : MetallicStructure I M)
    (x : M) (u v : TangentSpace I x) :
    J x ((jConjugateConnection cov J).hom (jConjugateConnection cov J) J.inv x u v -
        (jConjugateConnection cov J).hom (jConjugateConnection cov J) J.inv x v u) =
      cov.torsion x u v - (jConjugateConnection cov J).torsion x u v := by
  have := FiniteDimensional.completeSpace ℝ E
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let covJ := jConjugateConnection cov J
  let X : Π y : M, TangentSpace I y := extend E u
  let Y : Π y : M, TangentSpace I y := extend E v
  have hX : MDiffAt (T% X) x := mdifferentiableAt_extend ..
  have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend ..
  rw [covJ.hom_apply_eq_extend covJ (J.inv.mdifferentiableAt x) u v,
    covJ.hom_apply_eq_extend covJ (J.inv.mdifferentiableAt x) v u]
  have htJ := covJ.torsion_apply hX hY
  have ht := cov.torsion_apply hX hY
  simp only [X, Y, extend_apply_self] at htJ ht
  rw [ht, htJ]
  simp only [covJ, jConjugateConnection_apply, map_sub, J.apply_inv_apply]
  abel

/-- Three-way equivalence for a connection `cov` and metallic structure `J`:
(1) `(cov, J)` is Codazzi-coupled;
(2) `cov` and `jConjugateConnection cov J` have the same torsion tensor;
(3) `(jConjugateConnection cov J, J⁻¹)` is Codazzi-coupled. -/
theorem tfae_isCodazziEndo_jConjugateConnection
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (J : MetallicStructure I M) :
    List.TFAE
      [IsCodazziEndo cov J,
       (jConjugateConnection cov J).torsion = cov.torsion,
       IsCodazziEndo (jConjugateConnection cov J) J.inv] := by
  tfae_have 1 → 2 := by
    intro h
    ext x u v
    have h0 := hom_sub_swap_eq_apply_torsion_sub cov J x u v
    rw [h.hom_comm x u v, sub_self] at h0
    have hinj : (jConjugateConnection cov J).torsion x u v - cov.torsion x u v = 0 :=
      (J.bijective x).injective (h0.symm.trans (map_zero (J x)).symm)
    exact sub_eq_zero.mp hinj
  tfae_have 2 → 3 := by
    intro h x u v
    have h0 := hom_jConjugateConnection_inv_sub_swap cov J x u v
    rw [h, sub_self] at h0
    have hinj : (jConjugateConnection cov J).hom (jConjugateConnection cov J) J.inv x u v -
        (jConjugateConnection cov J).hom (jConjugateConnection cov J) J.inv x v u = 0 :=
      (J.bijective x).injective (h0.trans (map_zero (J x)).symm)
    exact sub_eq_zero.mp hinj
  tfae_have 3 → 1 := by
    intro h x u v
    have h0 := hom_jConjugateConnection_inv_sub_swap cov J x u v
    rw [h.hom_comm x u v, sub_self, map_zero] at h0
    have ht : (jConjugateConnection cov J).torsion x u v - cov.torsion x u v = 0 := by
      rw [← neg_eq_zero, neg_sub]
      exact h0.symm
    have h1 := hom_sub_swap_eq_apply_torsion_sub cov J x u v
    rw [ht, map_zero] at h1
    exact sub_eq_zero.mp h1
  tfae_finish

/-- `(cov, J)` is Codazzi-coupled iff `jConjugateConnection cov J` and `cov` have equal torsion. -/
theorem isCodazziEndo_iff_torsion_jConjugateConnection
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (J : MetallicStructure I M) :
    IsCodazziEndo cov J ↔ (jConjugateConnection cov J).torsion = cov.torsion :=
  (tfae_isCodazziEndo_jConjugateConnection cov J).out 1 2

/-- `(cov, J)` is Codazzi-coupled iff `(jConjugateConnection cov J, J⁻¹)` is Codazzi-coupled. -/
theorem isCodazziEndo_iff_isCodazziEndo_jConjugateConnection_inv
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (J : MetallicStructure I M) :
    IsCodazziEndo cov J ↔ IsCodazziEndo (jConjugateConnection cov J) J.inv :=
  (tfae_isCodazziEndo_jConjugateConnection cov J).out 1 3

private lemma q_smul_inv_inv_eq_sub (J : MetallicStructure I M) (x : M)
    (w : TangentSpace I x) :
    J.q • J.inv x (J.inv x w) = w - J.p • J.inv x w := by
  have hsq : J x (J x w) = J.p • J x w + J.q • w := J.apply_apply x w
  have hinv := congrArg (fun z ↦ J.inv x (J.inv x z)) hsq
  simp only [map_add, map_smul, J.inv_apply_self] at hinv
  exact eq_sub_of_add_eq' hinv.symm

private lemma q_smul_inv_eq_sub (J : MetallicStructure I M) (x : M)
    (w : TangentSpace I x) :
    J.q • J.inv x w = J x w - J.p • w := by
  have hsq : J x (J x w) = J.p • J x w + J.q • w := J.apply_apply x w
  have hinv := congrArg (J.inv x) hsq
  simp only [map_add, map_smul, J.inv_apply_self] at hinv
  exact eq_sub_of_add_eq' hinv.symm

/-- General identity for applying `J`-conjugation twice:
`(∇^J)^J_v Y = ∇_v Y + p J⁻² ((∇_v J) Y)`. -/
theorem jConjugateConnection_jConjugateConnection_apply
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (J : MetallicStructure I M)
    {Y : Π x : M, TangentSpace I x} {x : M} (hY : MDiffAt (T% Y) x) (v : TangentSpace I x) :
    jConjugateConnection (jConjugateConnection cov J) J Y x v =
      cov Y x v + J.p • J.inv x (J.inv x (cov.hom cov J x v (Y x))) := by
  have := FiniteDimensional.completeSpace ℝ E
  have hJY : MDiffAt (T% fun y ↦ J y (Y y)) x := J.mdifferentiableAt_apply hY
  have hJsq : (fun y ↦ J y (J y (Y y))) = J.p • (fun y ↦ J y (Y y)) + J.q • Y := by
    ext y
    simp
  have hcov : cov (fun y ↦ J y (J y (Y y))) x v =
      J.p • cov (fun y ↦ J y (Y y)) x v + J.q • cov Y x v := by
    rw [hJsq, cov.isCovariantDerivativeOnUniv.add
        (hJY.smul_const_section) (hY.smul_const_section),
      add_apply,
      cov.isCovariantDerivativeOnUniv.smul_const J.p hJY,
      cov.isCovariantDerivativeOnUniv.smul_const J.q hY]
    simp
  simp only [jConjugateConnection_apply, hcov, map_add, map_smul,
    cov.hom_apply cov (J.mdifferentiableAt x) hY v, map_sub, J.inv_apply_self,
    q_smul_inv_inv_eq_sub]
  module

/-- When `J` is a trivial metallic structure (`J.p = 0`), `J`-conjugation is involutive on
differentiable vector fields. -/
theorem jConjugateConnection_jConjugateConnection_eq_of_isTrivial
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) {J : MetallicStructure I M}
    (hJ : J.IsTrivial) {Y : Π x : M, TangentSpace I x} {x : M}
    (hY : MDiffAt (T% Y) x) (v : TangentSpace I x) :
    jConjugateConnection (jConjugateConnection cov J) J Y x v = cov Y x v := by
  rw [jConjugateConnection_jConjugateConnection_apply cov J hY v, hJ]
  simp

/-- When `J` is a trivial metallic structure (`J.p = 0`), the connection difference between
`(∇^J)^J` and `∇` vanishes identically. -/
theorem difference_jConjugateConnection_jConjugateConnection_eq_zero_of_isTrivial
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) {J : MetallicStructure I M}
    (hJ : J.IsTrivial) :
    (jConjugateConnection (jConjugateConnection cov J) J).difference cov = 0 := by
  have := FiniteDimensional.completeSpace ℝ E
  ext x w v
  rw [CovariantDerivative.difference_apply_eq_extend,
    sub_apply,
    jConjugateConnection_jConjugateConnection_eq_of_isTrivial cov hJ
      (mdifferentiableAt_extend ..) v,
    sub_self, Pi.zero_apply, zero_apply, zero_apply]

/-- Exact formula for `(∇^J_u J) v` in terms of `(∇_u J) v`:
`(∇^J_u J) v = J.p • J⁻¹ ((∇_u J) v) - (∇_u J) v`. -/
theorem hom_jConjugateConnection_apply
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (J : MetallicStructure I M)
    (x : M) (u v : TangentSpace I x) :
    (jConjugateConnection cov J).hom (jConjugateConnection cov J) J x u v =
      J.p • J.inv x (cov.hom cov J x u v) - cov.hom cov J x u v := by
  have := FiniteDimensional.completeSpace ℝ E
  let covJ := jConjugateConnection cov J
  let Y : Π y : M, TangentSpace I y := extend E v
  have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend ..
  have hJY : MDiffAt (T% fun y ↦ J y (Y y)) x := J.mdifferentiableAt_apply hY
  have hJsq : (fun y ↦ J y (J y (Y y))) = J.p • (fun y ↦ J y (Y y)) + J.q • Y := by
    ext y
    simp
  have hcov : cov (fun y ↦ J y (J y (Y y))) x u =
      J.p • cov (fun y ↦ J y (Y y)) x u + J.q • cov Y x u := by
    rw [hJsq, cov.isCovariantDerivativeOnUniv.add
        (hJY.smul_const_section) (hY.smul_const_section),
      add_apply,
      cov.isCovariantDerivativeOnUniv.smul_const J.p hJY,
      cov.isCovariantDerivativeOnUniv.smul_const J.q hY]
    simp
  have hLHS : covJ.hom covJ J x u v =
      J.inv x (cov (fun y ↦ J y (J y (Y y))) x u) -
        J x (J.inv x (cov (fun y ↦ J y (Y y)) x u)) := by
    have ha := covJ.hom_apply covJ (J.mdifferentiableAt x) hY u
    have hYx : Y x = v := extend_apply_self ..
    rw [hYx] at ha
    simpa only [covJ, jConjugateConnection_apply] using ha
  have hRHS : cov.hom cov J x u v = cov (fun y ↦ J y (Y y)) x u - J x (cov Y x u) := by
    have ha := cov.hom_apply cov (J.mdifferentiableAt x) hY u
    have hYx : Y x = v := extend_apply_self ..
    rwa [hYx] at ha
  have hinv1 :
      J.inv x (J.p • cov (fun y ↦ J y (Y y)) x u + J.q • cov Y x u) =
        J.p • J.inv x (cov (fun y ↦ J y (Y y)) x u) + J.q • J.inv x (cov Y x u) := by
    rw [map_add, map_smul, map_smul]
  have hinv2 :
      J.inv x (cov (fun y ↦ J y (Y y)) x u - J x (cov Y x u)) =
        J.inv x (cov (fun y ↦ J y (Y y)) x u) - cov Y x u := by
    rw [map_sub, J.inv_apply_self]
  rw [hLHS, hcov, hRHS]
  change J.inv x (J.p • cov (fun y ↦ J y (Y y)) x u + J.q • cov Y x u) -
      J x (J.inv x (cov (fun y ↦ J y (Y y)) x u)) =
    J.p • J.inv x (cov (fun y ↦ J y (Y y)) x u - J x (cov Y x u)) -
      (cov (fun y ↦ J y (Y y)) x u - J x (cov Y x u))
  rw [hinv1, hinv2, J.apply_inv_apply, q_smul_inv_eq_sub]
  module

/-- Exact difference identity for Codazzi coupling of `∇^J` with `J`:
`(∇^J_u J) v - (∇^J_v J) u = p J⁻¹((∇_u J) v - (∇_v J) u) - ((∇_u J) v - (∇_v J) u)`. -/
theorem hom_jConjugateConnection_sub_swap
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (J : MetallicStructure I M)
    (x : M) (u v : TangentSpace I x) :
    (jConjugateConnection cov J).hom (jConjugateConnection cov J) J x u v -
        (jConjugateConnection cov J).hom (jConjugateConnection cov J) J x v u =
      J.p • J.inv x (cov.hom cov J x u v - cov.hom cov J x v u) -
        (cov.hom cov J x u v - cov.hom cov J x v u) := by
  rw [hom_jConjugateConnection_apply, hom_jConjugateConnection_apply, map_sub, smul_sub]
  module

/-- If `(cov, J)` is Codazzi-coupled, then `(jConjugateConnection cov J, J)` is Codazzi-coupled. -/
theorem IsCodazziEndo.jConjugateConnection
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} {J : MetallicStructure I M}
    (h : IsCodazziEndo cov J) :
    IsCodazziEndo (jConjugateConnection cov J) J := by
  intro x u v
  rw [← sub_eq_zero, hom_jConjugateConnection_sub_swap, h.hom_comm x u v, sub_self,
    map_zero, smul_zero, sub_zero]

/-- `(jConjugateConnection cov J, J)` is Codazzi-coupled if and only if `(cov, J)` is
Codazzi-coupled, for every metallic structure `J`. -/
theorem isCodazziEndo_jConjugateConnection_iff
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (J : MetallicStructure I M) :
    IsCodazziEndo (jConjugateConnection cov J) J ↔ IsCodazziEndo cov J := by
  refine ⟨fun h x u v ↦ ?_, fun h ↦ h.jConjugateConnection⟩
  by_cases hq : J.q = 0
  · simp [hom_eq_zero_of_q_eq_zero cov J hq x]
  · set w : TangentSpace I x := cov.hom cov J x u v - cov.hom cov J x v u
    have h0 : J.p • J.inv x w - w = 0 := by
      rw [← hom_jConjugateConnection_sub_swap, h.hom_comm x u v, sub_self]
    have hpw : J.p • J.inv x w = w := sub_eq_zero.mp h0
    have hJw : J.p • w = J x w := by
      have h' := congrArg (J x) hpw
      rwa [map_smul, J.apply_inv_apply] at h'
    have hJ2w : J.p • J x w = J.p • J x w + J.q • w := by
      calc J.p • J x w = J x (J.p • w) := (map_smul (J x) J.p w).symm
        _ = J x (J x w) := by rw [hJw]
        _ = J.p • J x w + J.q • w := J.apply_apply x w
    have hqw : J.q • w = 0 := by
      have h' := congrArg (fun z ↦ z - J.p • J x w) hJ2w
      simpa using h'.symm
    have hw : w = 0 := (smul_eq_zero.mp hqw).resolve_left hq
    exact sub_eq_zero.mp hw

/-- General identity expressing the Nijenhuis tensor of a smooth endomorphism `A` in terms of
`cov.hom cov A` and `cov.torsion` for any connection `cov`. -/
theorem nijenhuisTensor_apply_eq_of_covariantDerivative
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (A : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    (x : M) (u v : TangentSpace I x) :
    nijenhuisTensor A x u v =
      cov.hom cov A x (A x u) v - cov.hom cov A x (A x v) u +
        A x (cov.hom cov A x v u) - A x (cov.hom cov A x u v) -
        A x (A x (cov.torsion x u v)) + A x (cov.torsion x u (A x v)) +
        A x (cov.torsion x (A x u) v) - cov.torsion x (A x u) (A x v) := by
  have := FiniteDimensional.completeSpace ℝ E
  let X : Π y : M, TangentSpace I y := extend E u
  let Y : Π y : M, TangentSpace I y := extend E v
  have hX : MDiffAt (T% X) x := mdifferentiableAt_extend ..
  have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend ..
  have hAX : MDiffAt (T% fun y ↦ A y (X y)) x := mdifferentiableAt_endoSection_apply A hX
  have hAY : MDiffAt (T% fun y ↦ A y (Y y)) x := mdifferentiableAt_endoSection_apply A hY
  have hA : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (A y)) x :=
    A.contMDiff.mdifferentiableAt (by simp)
  have hN := nijenhuisTensor_apply A hX hY
  simp only [X, Y, extend_apply_self] at hN
  rw [hN,
    mlieBracket_eq_covariantDerivative_sub_torsion cov hAX hAY,
    mlieBracket_eq_covariantDerivative_sub_torsion cov hAX hY,
    mlieBracket_eq_covariantDerivative_sub_torsion cov hX hAY,
    mlieBracket_eq_covariantDerivative_sub_torsion cov hX hY]
  have hhomAX_AY : cov (fun y ↦ A y (Y y)) x (A x u) =
      cov.hom cov A x (A x u) v + A x (cov Y x (A x u)) := by
    have h1 := cov.hom_apply cov hA hY (A x u)
    simp only [Y, extend_apply_self] at h1
    exact eq_add_of_sub_eq h1.symm
  have hhomAY_AX : cov (fun y ↦ A y (X y)) x (A x v) =
      cov.hom cov A x (A x v) u + A x (cov X x (A x v)) := by
    have h1 := cov.hom_apply cov hA hX (A x v)
    simp only [X, extend_apply_self] at h1
    exact eq_add_of_sub_eq h1.symm
  have hhomAX_Y : cov (fun y ↦ A y (X y)) x v =
      cov.hom cov A x v u + A x (cov X x v) := by
    have h1 := cov.hom_apply cov hA hX v
    simp only [X, extend_apply_self] at h1
    exact eq_add_of_sub_eq h1.symm
  have hhomX_AY : cov (fun y ↦ A y (Y y)) x u =
      cov.hom cov A x u v + A x (cov Y x u) := by
    have h1 := cov.hom_apply cov hA hY u
    simp only [Y, extend_apply_self] at h1
    exact eq_add_of_sub_eq h1.symm
  simp only [X, Y, extend_apply_self] at hhomAX_AY hhomAY_AX hhomAX_Y hhomX_AY ⊢
  rw [hhomAX_AY, hhomAY_AX, hhomAX_Y, hhomX_AY]
  simp only [map_add, map_sub]
  abel

/-- If `(cov, J)` is Codazzi-coupled, the Nijenhuis tensor of `J` is given purely in terms of
`cov.torsion` by
`N_J(u, v) = -J²(T(u, v)) + J(T(u, J v)) + J(T(J u, v)) - T(J u, J v)`. -/
theorem IsCodazziEndo.nijenhuisTensor_apply_eq
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} {J : MetallicStructure I M}
    (h : IsCodazziEndo cov J) (x : M) (u v : TangentSpace I x) :
    nijenhuisTensor J x u v =
      -J x (J x (cov.torsion x u v)) + J x (cov.torsion x u (J x v)) +
        J x (cov.torsion x (J x u) v) - cov.torsion x (J x u) (J x v) := by
  rw [nijenhuisTensor_apply_eq_of_covariantDerivative cov J x u v]
  have h1 : cov.hom cov J x v u = cov.hom cov J x u v := h.hom_comm x v u
  have h2 : cov.hom cov J x (J x u) v = cov.hom cov J x (J x v) u := by
    calc cov.hom cov J x (J x u) v = cov.hom cov J x v (J x u) := h.hom_comm x (J x u) v
      _ = J.p • cov.hom cov J x v u - J x (cov.hom cov J x v u) :=
        eq_sub_of_add_eq (hom_apply_add_apply_hom cov J x v u)
      _ = J.p • cov.hom cov J x u v - J x (cov.hom cov J x u v) := by rw [h1]
      _ = cov.hom cov J x u (J x v) :=
        (eq_sub_of_add_eq (hom_apply_add_apply_hom cov J x u v)).symm
      _ = cov.hom cov J x (J x v) u := h.hom_comm x u (J x v)
  simp only [MetallicStructure.toContMDiffSection_apply] at h1 h2 ⊢
  rw [h1, h2]
  abel

/-- If `(cov, J)` is Codazzi-coupled and `cov.torsion = 0`, then `J` is integrable. -/
theorem IsCodazziEndo.isIntegrable_of_torsion_eq_zero
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} {J : MetallicStructure I M}
    (h : IsCodazziEndo cov J) (ht : cov.torsion = 0) :
    IsIntegrable J.toContMDiffSection := by
  intro x
  ext u v
  rw [h.nijenhuisTensor_apply_eq x u v, ht]
  simp

/-- If `(cov, J)` is Codazzi-coupled and `cov` is torsion-free, then `J` is integrable. -/
theorem IsCodazziEndo.isIntegrable_of_isTorsionFree
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} {J : MetallicStructure I M}
    (h : IsCodazziEndo cov J) (ht : cov.IsTorsionFree) :
    IsIntegrable J.toContMDiffSection := by
  have := FiniteDimensional.completeSpace ℝ E
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  exact h.isIntegrable_of_torsion_eq_zero
    ((CovariantDerivative.isTorsionFree_iff_torsion_eq_zero cov).mp ht)

end ConnectionsAndCodazzi

end Papers.arxiv_2206_00957

end
