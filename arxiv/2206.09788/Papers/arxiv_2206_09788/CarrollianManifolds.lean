module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marián Fecko, "Galilean and Carrollian
   Hodge star operators", arXiv:2206.09788 (v1), https://arxiv.org/abs/2206.09788, DOI:
   https://doi.org/10.1016/S0034-4877(24)00007-7. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09788.Manifolds

/-!
# Oriented Carrollian Manifolds, Adapted Frames, and Canonical Volume Tensors

This module recalls the shared Carrollian differential-geometric infrastructure from
`PaperLib.Geometry.Manifold.CarrollianStructure` (via `Papers.arxiv_2206_09788.Manifolds`)
for Appendix A.1 of Fecko (2024),
and proves the adapted-frame matrix rank identities (`\eqref{Carrollmatrixtildeh}`,
`\eqref{Carrollmatrixtildek}`):

1. **Oriented Carrollian manifolds** `(M, ξ̃, h̃, o)` of dimension `1 + n`:
   nowhere-vanishing smooth vector field `ξ̃ ∈ Γ(TM)` and smooth symmetric type-`(0, 2)` spatial
   metric `h̃` with `h̃(ξ̃, ·) = 0`, admitting right-handed adapted frames `(e₀, e₁, …, eₙ)`
   (`e₀ = ξ̃`, `h̃(eₐ, e_b) = diag(0, Iₙ)`).
2. **Homogeneous Carroll group characterization**: two adapted bases at `x` are related by a
   change-of-basis matrix in `Carr(n)` (`\eqref{Carrollchange-of-basismatrix}`, `\eqref{detA=1}`).
3. **Canonical global volume form `ω`, top-degree polyvector `ω̃`, and rank-1 tensor
   `k̃ = ξ̃ ⊗ ξ̃`**: frame-invariance across adapted right-handed frames, smoothness of
   `ω ∈ Ω^{1+n}(M)` and `k̃`, and adapted-frame matrix ranks `rank(h̃) = n` and `rank(k̃) = 1`.
-/

public section

noncomputable section

open Bundle Module Set TauCeti
open scoped ContDiff Manifold Matrix Topology exteriorPower

namespace Papers.arxiv_2206_09788

/-! ### Oriented Carrollian Manifolds -/

section Carrollian

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [FiniteDimensional ℝ E]

/-- A basis `e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)` is adapted to the oriented Carrollian
structure `(ξ̃, h̃, o)` at `x` if it is positively oriented (`e.orientation = o.orientationAt x`),
`e₀ = ξ̃_x`, and `h̃_x(eₐ, e_b) = diag(0, Iₙ)`. -/
public abbrev IsCarrollianAdaptedBasisAt := @DifferentialGeometry.IsCarrollianAdaptedBasisAt

/-- An oriented `(1 + n)`-dimensional Carrollian manifold `(M, ξ̃, h̃, o)`. -/
public abbrev CarrollianManifold := @DifferentialGeometry.CarrollianManifold

variable {M : Type*} {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Between any two bases `e` and `eHat` at `x` with `e` Carrollian-adapted, `eHat` is
Carrollian-adapted if and only if the change-of-basis matrix `e.toMatrix eHat` lies in the
homogeneous Carroll group `Carr(n)`. -/
theorem isCarrollianAdaptedBasisAt_iff_changeOfBasis {n : ℕ}
    {xiTilde : ∀ x : M, TangentSpace I x}
    {hTilde : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {o : Manifold.Orientation I M (Fin (n + 1))} {x : M}
    {e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsCarrollianAdaptedBasisAt xiTilde hTilde o x e)
    (eHat : Basis (Fin (n + 1)) ℝ (TangentSpace I x)) :
    IsCarrollianAdaptedBasisAt xiTilde hTilde o x eHat ↔
      IsCarrollianGroupMatrix (e.toMatrix eHat) :=
  DifferentialGeometry.isCarrollianAdaptedBasisAt_iff_changeOfBasis he eHat

namespace CarrollianManifold

/-- In any Carrollian-adapted basis `(e₀, e₁, …, eₙ)`, `h̃(eₐ, e_b) = diag(0, Iₙ)`. -/
theorem hTilde_adapted {n : ℕ} {o : Manifold.Orientation I M (Fin (n + 1))}
    (C : CarrollianManifold I M o) {x : M}
    {e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsCarrollianAdaptedBasisAt C.xiTilde C.hTilde o x e) (a b : Fin (n + 1)) :
    C.hTilde x (e a) (e b) = if a = b ∧ a ≠ 0 then 1 else 0 :=
  DifferentialGeometry.CarrollianManifold.hTilde_adapted C he a b

/-- Construct an oriented Carrollian manifold `(M, ξ̃, h̃, o)` from a positive-semidefinite
spatial metric on a complement of `ℝ ∙ ξ̃`. -/
public abbrev ofPosSemidef := @DifferentialGeometry.CarrollianManifold.ofPosSemidef

variable {n : ℕ} {o : Manifold.Orientation I M (Fin (n + 1))} (C : CarrollianManifold I M o)

/-- The canonical top-degree alternating form `ω_x = e⁰ ∧ e¹ ∧ ⋯ ∧ eⁿ` at `x ∈ M`, defined via
any right-handed adapted basis `e` at `x`. -/
public abbrev volumeFormAt (x : M) : TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] ℝ :=
  DifferentialGeometry.CarrollianManifold.volumeFormAt C x

/-- `volumeFormAt` is independent of the choice of right-handed adapted basis at `x`. -/
theorem volumeFormAt_eq_of_adapted {x : M} {e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsCarrollianAdaptedBasisAt C.xiTilde C.hTilde o x e) :
    CarrollianManifold.volumeFormAt C x = frameVolumeForm e :=
  DifferentialGeometry.CarrollianManifold.volumeFormAt_eq_of_adapted C he

/-- `volumeFormAt` vanishes nowhere on `M`. -/
theorem volumeFormAt_ne_zero (x : M) : CarrollianManifold.volumeFormAt C x ≠ 0 :=
  DifferentialGeometry.CarrollianManifold.volumeFormAt_ne_zero C x

/-- The canonical dual top-degree alternating form representing the top polyvector
`ω̃_x = e₀ ∧ e₁ ∧ ⋯ ∧ eⁿ` at `x ∈ M`. -/
public abbrev dualTopFormAt (x : M) : (TangentSpace I x →L[ℝ] ℝ) [⋀^Fin (n + 1)]→L[ℝ] ℝ :=
  DifferentialGeometry.CarrollianManifold.dualTopFormAt C x

/-- `dualTopFormAt` is independent of the choice of right-handed adapted basis at `x`. -/
theorem dualTopFormAt_eq_of_adapted {x : M} {e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsCarrollianAdaptedBasisAt C.xiTilde C.hTilde o x e) :
    CarrollianManifold.dualTopFormAt C x = frameDualTopForm e :=
  DifferentialGeometry.CarrollianManifold.dualTopFormAt_eq_of_adapted C he

/-- The canonical top-degree polyvector `ω̃_x = e₀ ∧ e₁ ∧ ⋯ ∧ eⁿ` in `⋀[ℝ]^{n+1} T_x M`. -/
public abbrev topPolyvectorAt (x : M) : ⋀[ℝ]^(n + 1) (TangentSpace I x) :=
  DifferentialGeometry.CarrollianManifold.topPolyvectorAt C x

/-- `topPolyvectorAt` is independent of the choice of right-handed adapted basis at `x`. -/
theorem topPolyvectorAt_eq_of_adapted {x : M} {e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsCarrollianAdaptedBasisAt C.xiTilde C.hTilde o x e) :
    CarrollianManifold.topPolyvectorAt C x = frameTopPolyvector e :=
  DifferentialGeometry.CarrollianManifold.topPolyvectorAt_eq_of_adapted C he

/-- Smoothness of the canonical Carrollian top-degree form `volumeFormAt`. -/
theorem isSmoothForm_volumeFormAt : IsSmoothForm I ∞ (CarrollianManifold.volumeFormAt C) :=
  DifferentialGeometry.CarrollianManifold.isSmoothForm_volumeFormAt C

/-- The canonical global volume `(n + 1)`-form `ω` of the oriented Carrollian manifold
`(M, ξ̃, h̃, o)`. -/
public abbrev volumeForm : SmoothForm I M ℝ (n + 1) :=
  DifferentialGeometry.CarrollianManifold.volumeForm C

/-- Coercion of `CarrollianManifold.volumeForm C` to a rough form equals `volumeFormAt C`. -/
theorem coe_volumeForm :
    (CarrollianManifold.volumeForm C : RoughForm I M ℝ (n + 1)) =
      CarrollianManifold.volumeFormAt C :=
  DifferentialGeometry.CarrollianManifold.coe_volumeForm C

/-- The orientation induced by the nowhere-vanishing canonical Carrollian volume form `ω` agrees
with `o`. -/
theorem orientation_ofTopForm_volumeForm :
    Manifold.Orientation.ofTopForm (o.card_eq.symm.trans (Fintype.card_fin (n + 1)))
      (CarrollianManifold.volumeFormAt C)
      ((CarrollianManifold.isSmoothForm_volumeFormAt C).of_le (by simp))
      (CarrollianManifold.volumeFormAt_ne_zero C) = o :=
  DifferentialGeometry.CarrollianManifold.orientation_ofTopForm_volumeForm C

/-- The derived canonical type-`(2, 0)` tensor field `k̃ := ξ̃ ⊗ ξ̃` on a Carrollian manifold. -/
public abbrev kTildeTensor (x : M) (α β : TangentSpace I x →L[ℝ] ℝ) : ℝ :=
  DifferentialGeometry.CarrollianManifold.kTildeTensor C x α β

/-- In any Carrollian-adapted basis `(e₀, e₁, …, eₙ)`, `k̃(eᵃ, eᵇ) = diag(1, 0, …, 0)`. -/
theorem kTildeTensor_adapted {x : M} {e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsCarrollianAdaptedBasisAt C.xiTilde C.hTilde o x e) (a b : Fin (n + 1)) :
    CarrollianManifold.kTildeTensor C x (continuousDualBasis e a) (continuousDualBasis e b) =
      if a = 0 ∧ b = 0 then 1 else 0 :=
  DifferentialGeometry.CarrollianManifold.kTildeTensor_adapted C he a b

/-- Smoothness of `k̃ = ξ̃ ⊗ ξ̃` in local tangent trivializations. -/
theorem kTildeTensor_smooth (x₀ : M) (b : Basis (Fin (n + 1)) ℝ E) (i j : Fin (n + 1)) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun y ↦ @dite ℝ (y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
        (Classical.propDecidable _)
        (fun hy ↦ CarrollianManifold.kTildeTensor C y
          (continuousDualBasis ((trivializationAt E (TangentSpace I) x₀).basisAt b hy) i)
          (continuousDualBasis ((trivializationAt E (TangentSpace I) x₀).basisAt b hy) j))
        (fun _ ↦ 0)) x₀ :=
  DifferentialGeometry.CarrollianManifold.kTildeTensor_smooth C x₀ b i j

/-- In any Carrollian-adapted basis `(e₀, e₁, …, eₙ)`, the matrix of `h̃_x` has rank `n`
(`\eqref{Carrollmatrixtildeh}`). -/
theorem hTilde_matrix_rank {x : M} {e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsCarrollianAdaptedBasisAt C.xiTilde C.hTilde o x e) :
    Matrix.rank (Matrix.of fun a b : Fin (n + 1) ↦ C.hTilde x (e a) (e b)) = n := by
  classical
  let d : Fin (n + 1) → ℝ := fun a ↦ if a = 0 then 0 else 1
  have hmat : (Matrix.of fun a b : Fin (n + 1) ↦ C.hTilde x (e a) (e b)) =
      Matrix.diagonal d := by
    ext a b
    rw [Matrix.of_apply, CarrollianManifold.hTilde_adapted C he a b, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab; by_cases ha : a = 0 <;> simp [d, ha]
    · simp [hab]
  rw [hmat, Matrix.rank_diagonal]
  refine (Fintype.card_congr ?_).trans (Fintype.card_fin n)
  exact
    ⟨fun ⟨a, ha⟩ ↦ Fin.pred a (fun h0 ↦ ha (by simp [d, h0])),
      fun k ↦ ⟨k.succ, by simp [d, Fin.succ_ne_zero]⟩,
      fun ⟨a, ha⟩ ↦ Subtype.ext (Fin.succ_pred a (fun h0 ↦ ha (by simp [d, h0]))),
      fun k ↦ Fin.pred_succ k⟩

/-- In any Carrollian-adapted basis `(e₀, e₁, …, eₙ)`, the matrix of `k̃_x = (ξ̃ ⊗ ξ̃)_x` has
rank `1` (`\eqref{Carrollmatrixtildek}`). -/
theorem kTildeTensor_matrix_rank {x : M} {e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsCarrollianAdaptedBasisAt C.xiTilde C.hTilde o x e) :
    Matrix.rank (Matrix.of fun a b : Fin (n + 1) ↦
      CarrollianManifold.kTildeTensor C x (continuousDualBasis e a)
        (continuousDualBasis e b)) = 1 := by
  classical
  let d : Fin (n + 1) → ℝ := fun a ↦ if a = 0 then 1 else 0
  have hmat : (Matrix.of fun a b : Fin (n + 1) ↦
      CarrollianManifold.kTildeTensor C x (continuousDualBasis e a)
        (continuousDualBasis e b)) = Matrix.diagonal d := by
    ext a b
    rw [Matrix.of_apply, CarrollianManifold.kTildeTensor_adapted C he a b,
      Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab; by_cases ha : a = 0 <;> simp [d, ha]
    · have h0 : ¬(a = 0 ∧ b = 0) := fun ⟨ha, hb⟩ ↦ hab (ha.trans hb.symm)
      simp [hab, h0]
  rw [hmat, Matrix.rank_diagonal]
  have : Unique {a : Fin (n + 1) // d a ≠ 0} :=
    { default := ⟨0, by simp [d]⟩
      uniq := fun ⟨a, ha⟩ ↦ Subtype.ext (by_contra fun h0 ↦ ha (by simp [d, h0])) }
  exact Fintype.card_unique

end CarrollianManifold

end Carrollian

end Papers.arxiv_2206_09788
