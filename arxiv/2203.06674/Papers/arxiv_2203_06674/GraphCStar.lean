module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yanhui Wang and Dazhi Meng, "Quasi-semilattices on networks", arXiv:2203.06674 (v1),
https://arxiv.org/abs/2203.06674. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.StarAlgebra.CStarSeminorm
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.Projection
public import Papers.arxiv_2203_06674.LeavittPath

import Mathlib.Tactic.FinCases

/-!
# Cuntz–Krieger Tensor Graph `C^*`-Algebras `C^*(T(\Gamma))` (`arXiv:2203.06674v1`)

Formalization of the `⋆`-algebra involution, `C^*`-boundedness, enveloping Cuntz–Krieger graph
`C^*`-algebra `C^*(T(\Gamma))`, relation `(TCK2)`, and concrete nontriviality and counterexample
witnesses from Section 5 (lines 599–613) of Yanhui Wang and Dazhi Meng,
*Quasi-semilattices on networks* (`arXiv:2203.06674v1`), over `(V : Type u) [Quiver.{v} V]`:

1. **Involution, `C^*`-boundedness, `TensorGraphCStarAlgebra V`, and `(TCK2)`**:
   `StarRing`/`StarModule ℂ` on `TensorLeavittPathAlgebra ℂ V`, `StarAlgebra.IsCStarBounded` via
   `p (ofSemigroup ℂ m) ≤ 1`, `TensorGraphCStarAlgebra V`, `liftNonUnitalEquiv`, `liftEquiv`, and
   `(TCK2)` (`proj_le_source`, `cstarEdge_mul_cstarInvEdge_le_cstarVertex`).
2. **Nontriviality and unbounded-norm counterexample**: nontriviality on `OneLoopQuiver` and
   `OrientedA2` (norm `1`), plus `Matrix (Fin 2) (Fin 2) ℂ` shear matrices showing `(I1)`–`(I4)` +
   `(CK1)` + `(CK2)` without `star (p v) = p v` and `star (s e) = t e` fail `C^*`-boundedness.

## Main declarations

- `Papers.arxiv_2203_06674.TensorLeavittPathAlgebra.instIsCStarBounded`,
  `TensorGraphCStarAlgebra`, `TensorGraphCStarAlgebra.cstarVertex`,
  `TensorGraphCStarAlgebra.cstarEdge`, `TensorGraphCStarAlgebra.cstarInvEdge`,
  `TensorGraphCStarAlgebra.isSelfAdjointTensorCKFamily_cstarUniversal`,
  `TensorGraphCStarAlgebra.liftNonUnitalEquiv`, `TensorGraphCStarAlgebra.liftEquiv`,
  `IsSelfAdjointTensorCKFamily.proj_le_source`,
  `TensorGraphCStarAlgebra.cstarEdge_mul_cstarInvEdge_le_cstarVertex`.
- `Papers.arxiv_2203_06674.TensorLeavittPathAlgebra.instNontrivial`,
  `OneLoopQuiver.instNontrivialTensorGraphCStarAlgebra`,
  `OrientedA2.instNontrivialTensorGraphCStarAlgebra`,
  `OneLoopQuiver.isTensorCKFamily_unbounded`, `OneLoopQuiver.norm_unboundedEdge_ge`,
  `OneLoopQuiver.not_isSelfAdjointTensorCKFamily_unbounded`,
  `OneLoopQuiver.exists_isTensorCKFamily_norm_gt`,
  `OneLoopQuiver.exists_isTensorCKFamily_ck2_norm_gt`.

## Source correspondence

- `main.tex` (Section 5, lines 599–613):
  `TensorLeavittPathAlgebra.instIsCStarBounded`, `TensorGraphCStarAlgebra`,
  `TensorGraphCStarAlgebra.liftNonUnitalEquiv`, `TensorGraphCStarAlgebra.liftEquiv`,
  `IsSelfAdjointTensorCKFamily.proj_le_source`,
  `TensorGraphCStarAlgebra.cstarEdge_mul_cstarInvEdge_le_cstarVertex`.

## Formalization Notes

- Formalization notes on `main.tex` (Section 5, lines 599–611):
  - **Omitted `C^*`-involution conditions**: lines 599 and 606–610 omit `star (p v) = p v` and
    `star (s e) = t e`. On `OneLoopQuiver` in `Matrix (Fin 2) (Fin 2) ℂ`, `p _ := 1`,
    `s _ := shearMat n`, `t _ := shearMat (-n)` satisfy `(I1)`–`(I4)` + `(CK1)` with
    `‖s loopE‖ ≥ n` (`isTensorCKFamily_unbounded`, `norm_unboundedEdge_ge`).
  - **Projection order vs path reachability in `(CK2)`**: line 603 defines `u ≤ v` via path
    reachability, whereas `(CK2)` (`e e^* ≤ s(e)`) in `C^*(\Gamma)` is the `C^*`-algebra
    projection order `s(e) (e e^*) = e e^*`, automatic from `(I1)`, `(I4)`, and self-adjointness
    (`IsSelfAdjointTensorCKFamily.proj_le_source`).
-/

public section

universe u v w w'

namespace Papers.arxiv_2203_06674

open Quiver (IsRegularVertex OrientedA2)

/-! ### 3. Involution, `C^*`-boundedness, `TensorGraphCStarAlgebra`, and `(TCK2)` -/

section MonoidAlgebraStar
variable {F : Type w} [CommRing F] [StarRing F] {V : Type u} [Quiver.{v} V]
/-- Canonical involution on `MonoidAlgebra F (TensorPathSemigroup V)`. -/
noncomputable instance instStarMonoidAlgebraTensorPathSemigroup :
    Star (MonoidAlgebra F (TensorPathSemigroup V)) where
  star x := x.coeff.sum fun m c ↦ MonoidAlgebra.single (star m) (star c)
@[simp, grind =] theorem monoidAlgebra_star_single (m : TensorPathSemigroup V) (c : F) :
    star (MonoidAlgebra.single m c : MonoidAlgebra F (TensorPathSemigroup V)) =
      MonoidAlgebra.single (star m) (star c) := Finsupp.sum_single_index (by simp)
private theorem monoidAlgebra_star_zero :
    star (0 : MonoidAlgebra F (TensorPathSemigroup V)) = 0 := by
  change (0 : MonoidAlgebra F (TensorPathSemigroup V)).coeff.sum _ = _
  rw [MonoidAlgebra.coeff_zero, Finsupp.sum_zero_index]
private theorem monoidAlgebra_star_add (a b : MonoidAlgebra F (TensorPathSemigroup V)) :
    star (a + b) = star a + star b := by
  change (a + b).coeff.sum _ = _; rw [MonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp)
/-- `StarRing` structure on `MonoidAlgebra F (TensorPathSemigroup V)`. -/
noncomputable instance instStarRingMonoidAlgebraTensorPathSemigroup :
    StarRing (MonoidAlgebra F (TensorPathSemigroup V)) where
  star_involutive x := by induction x using MonoidAlgebra.induction_linear with
    | zero => rw [monoidAlgebra_star_zero, monoidAlgebra_star_zero]
    | add _ _ ihx ihy => rw [monoidAlgebra_star_add, monoidAlgebra_star_add, ihx, ihy]
    | single _ _ => simp only [monoidAlgebra_star_single, star_star]
  star_add a b := by exact monoidAlgebra_star_add a b
  star_mul x y := by induction x using MonoidAlgebra.induction_linear with
    | zero => rw [zero_mul, monoidAlgebra_star_zero, mul_zero]
    | add _ _ ih₁ ih₂ => simp only [add_mul, monoidAlgebra_star_add, mul_add, ih₁, ih₂]
    | single _ _ => induction y using MonoidAlgebra.induction_linear with
      | zero => rw [mul_zero, monoidAlgebra_star_zero, zero_mul]
      | add _ _ ih₁ ih₂ => simp only [mul_add, monoidAlgebra_star_add, add_mul, ih₁, ih₂]
      | single _ _ => rw [MonoidAlgebra.single_mul_single, monoidAlgebra_star_single,
          monoidAlgebra_star_single, monoidAlgebra_star_single, MonoidAlgebra.single_mul_single,
          star_mul, star_mul]
/-- `StarModule F` structure on `MonoidAlgebra F (TensorPathSemigroup V)`. -/
noncomputable instance instStarModuleMonoidAlgebraTensorPathSemigroup :
    StarModule F (MonoidAlgebra F (TensorPathSemigroup V)) where
  star_smul r x := by induction x using MonoidAlgebra.induction_linear with
    | zero => rw [smul_zero, star_zero, smul_zero]
    | add x y ihx ihy => rw [smul_add, star_add, star_add, smul_add, ihx, ihy]
    | single m c => rw [MonoidAlgebra.smul_single, smul_eq_mul, monoidAlgebra_star_single,
        monoidAlgebra_star_single, MonoidAlgebra.smul_single, smul_eq_mul, star_mul, mul_comm]
end MonoidAlgebraStar

namespace TensorLeavittPathAlgebra
section StarStructure
variable {F : Type w} [CommRing F] [StarRing F] {V : Type u} [Quiver.{v} V]

/-- `tensorIdeal F V` is closed under `star` when `[StarRing F]`. -/
theorem star_mem_tensorIdeal {x : MonoidAlgebra F (TensorPathSemigroup V)}
    (hx : x ∈ tensorIdeal F V) : star x ∈ tensorIdeal F V := by
  induction hx using TwoSidedIdeal.span_induction with
  | mem y hy =>
    rcases (mem_tensorRelators_iff F V).mp hy with ⟨c, rfl⟩ | ⟨c, v, hv, rfl⟩
    · rw [star_smul, monoidAlgebra_star_single, TensorPathSemigroup.star_zero, star_one]
      exact TwoSidedIdeal.subset_span (Or.inl ⟨star c, rfl⟩)
    · have hself : star (MonoidAlgebra.single (TensorPathSemigroup.gen (some (.vertex v)))
          (1 : F) - ∑ᶠ x : Quiver.Star v, MonoidAlgebra.single (TensorPathSemigroup.gen
            (some (.edge x.2)) * TensorPathSemigroup.gen (some (.invEdge x.2))) (1 : F)) =
          MonoidAlgebra.single (TensorPathSemigroup.gen (some (.vertex v))) (1 : F) -
            ∑ᶠ x : Quiver.Star v, MonoidAlgebra.single (TensorPathSemigroup.gen (some (.edge x.2)) *
              TensorPathSemigroup.gen (some (.invEdge x.2))) (1 : F) := by
        have _ : Finite (Quiver.Star v) := (Quiver.isRegularVertex_iff_nonempty_star.mp hv).2
        let _ := Fintype.ofFinite (Quiver.Star v)
        rw [finsum_eq_sum_of_fintype, star_sub, star_sum, monoidAlgebra_star_single, star_one,
          show star (TensorPathSemigroup.gen (some (.vertex v))) = TensorPathSemigroup.gen
            (some (.vertex v)) from by
            rw [TensorPathSemigroup.gen_vertex, TensorPathSemigroup.star_pair]]
        congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [monoidAlgebra_star_single, star_one, star_mul,
          show star (TensorPathSemigroup.gen (some (.invEdge x.2))) = TensorPathSemigroup.gen
            (some (.edge x.2)) from by
            rw [TensorPathSemigroup.gen_invEdge, TensorPathSemigroup.gen_edge,
              TensorPathSemigroup.star_pair],
          show star (TensorPathSemigroup.gen (some (.edge x.2))) = TensorPathSemigroup.gen
            (some (.invEdge x.2)) from by
            rw [TensorPathSemigroup.gen_edge, TensorPathSemigroup.gen_invEdge,
              TensorPathSemigroup.star_pair]]
      rw [star_smul, hself]; exact TwoSidedIdeal.subset_span (Or.inr ⟨star c, v, hv, rfl⟩)
  | zero => rw [star_zero]; exact TwoSidedIdeal.zero_mem _
  | add x y _ _ ihx ihy => rw [star_add]; exact TwoSidedIdeal.add_mem _ ihx ihy
  | neg x _ ihx => rw [star_neg]; exact TwoSidedIdeal.neg_mem _ ihx
  | left_absorb a x _ ihx => rw [star_mul]; exact TwoSidedIdeal.mul_mem_right _ _ _ ihx
  | right_absorb b x _ ihx => rw [star_mul]; exact TwoSidedIdeal.mul_mem_left _ _ _ ihx
/-- Involution `star` on `TensorLeavittPathAlgebra F V`. -/
noncomputable instance instStar : Star (TensorLeavittPathAlgebra F V) where
  star x := Quotient.liftOn (s := (tensorIdeal F V).ringCon.toSetoid) x
    (fun a ↦ mk F V (star a)) fun a b (hab : (tensorIdeal F V).ringCon a b) ↦ Quotient.sound (by
      change (tensorIdeal F V).ringCon (star a) (star b)
      rw [(tensorIdeal F V).rel_iff] at hab ⊢; rw [← star_sub]; exact star_mem_tensorIdeal hab)
@[simp, grind =] theorem mk_star (a : MonoidAlgebra F (TensorPathSemigroup V)) :
    mk F V (star a) = star (mk F V a) := rfl
/-- `StarRing` structure on `TensorLeavittPathAlgebra F V`. -/
noncomputable instance instStarRing : StarRing (TensorLeavittPathAlgebra F V) where
  star_involutive x := Quotient.inductionOn' x fun a ↦ congrArg (mk F V) (star_star a)
  star_add x y := Quotient.inductionOn₂' x y fun a b ↦ congrArg (mk F V) (star_add a b)
  star_mul x y := Quotient.inductionOn₂' x y fun a b ↦ congrArg (mk F V) (star_mul a b)
/-- `StarModule F` structure on `TensorLeavittPathAlgebra F V`. -/
noncomputable instance instStarModule : StarModule F (TensorLeavittPathAlgebra F V) where
  star_smul c x := Quotient.inductionOn' x fun a ↦ congrArg (mk F V) (star_smul c a)
@[simp, grind =] theorem star_ofSemigroup (m : TensorPathSemigroup V) :
    star (ofSemigroup F m) = ofSemigroup F (star m) := by
  rw [ofSemigroup_def, ← mk_star, monoidAlgebra_star_single, star_one, ofSemigroup_def]
@[simp, grind =] theorem star_vertex (v : V) : star (vertex F v) = vertex F v := by
  rw [vertex_def, star_ofSemigroup, TensorPathSemigroup.gen_vertex, TensorPathSemigroup.star_pair]
@[simp, grind =] theorem star_edge {u w : V} (e : u ⟶ w) : star (edge F e) = invEdge F e := by
  rw [edge_def, invEdge_def, star_ofSemigroup, TensorPathSemigroup.gen_edge,
    TensorPathSemigroup.gen_invEdge, TensorPathSemigroup.star_pair]
@[simp, grind =] theorem star_invEdge {u w : V} (e : u ⟶ w) : star (invEdge F e) = edge F e := by
  rw [← star_edge (F := F) e, star_star]
variable (F V) in
/-- The canonical generators form an `IsSelfAdjointTensorCKFamily`. -/
theorem isSelfAdjointTensorCKFamily_universal :
    IsSelfAdjointTensorCKFamily (vertex F (V := V)) (edge F) (invEdge F) :=
  ⟨isTensorCKFamily_universal F V, star_vertex, fun _ _ e ↦ star_edge e⟩
variable (F V) in
/-- When `V` is finite, the canonical generators form an `IsUnitalSelfAdjointTensorCKFamily`. -/
theorem isUnitalSelfAdjointTensorCKFamily_universal [Finite V] :
    IsUnitalSelfAdjointTensorCKFamily (vertex F (V := V)) (edge F) (invEdge F) :=
  isUnitalSelfAdjointTensorCKFamily_iff.mpr
    ⟨isSelfAdjointTensorCKFamily_universal F V, finsum_vertex_eq_one F V⟩
variable (F)
/-- **Non-unital `⋆`-algebra universal property of `TensorLeavittPathAlgebra F V`**. -/
noncomputable def liftNonUnitalStar {A : Type*} [NonUnitalRing A] [StarRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] [StarModule F A]
    (p : V → A) (s t : ∀ ⦃u w : V⦄, (u ⟶ w) → A) (hF : IsSelfAdjointTensorCKFamily p s t) :
    TensorLeavittPathAlgebra F V →⋆ₙₐ[F] A :=
  let φ := liftNonUnital F p s t hF.isTensorCKFamily
  have hstar : ∀ x : TensorLeavittPathAlgebra F V, φ (star x) = star (φ x) := by
    let ψ : TensorLeavittPathAlgebra F V →ₙₐ[F] A :=
      { toFun := fun x ↦ star (φ (star x)), map_zero' := by simp, map_add' := fun _ _ ↦ by simp,
        map_mul' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
    have hEq : ψ = φ := hom_ext (fun v ↦ by simp [ψ, φ, hF.star_vertex v])
      (fun _ _ e ↦ by simp [ψ, φ, hF.star_invEdge e]) (fun _ _ e ↦ by simp [ψ, φ, hF.star_edge e])
    intro x; have hx := DFunLike.congr_fun hEq (star x)
    simpa only [ψ, NonUnitalAlgHom.coe_mk, star_star] using hx.symm
  { φ with map_star' := hstar }
@[simp, grind =] theorem liftNonUnitalStar_vertex {A : Type*} [NonUnitalRing A] [StarRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] [StarModule F A]
    (p : V → A) (s t : ∀ ⦃u w : V⦄, (u ⟶ w) → A) (hF : IsSelfAdjointTensorCKFamily p s t)
    (v : V) : liftNonUnitalStar F p s t hF (vertex F v) = p v :=
  liftNonUnital_vertex F p s t hF.isTensorCKFamily v
@[simp, grind =] theorem liftNonUnitalStar_edge {A : Type*} [NonUnitalRing A] [StarRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] [StarModule F A]
    (p : V → A) (s t : ∀ ⦃u w : V⦄, (u ⟶ w) → A) (hF : IsSelfAdjointTensorCKFamily p s t)
    {u w : V} (e : u ⟶ w) : liftNonUnitalStar F p s t hF (edge F e) = s e :=
  liftNonUnital_edge F p s t hF.isTensorCKFamily e
@[simp, grind =] theorem liftNonUnitalStar_invEdge {A : Type*} [NonUnitalRing A] [StarRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] [StarModule F A]
    (p : V → A) (s t : ∀ ⦃u w : V⦄, (u ⟶ w) → A) (hF : IsSelfAdjointTensorCKFamily p s t)
    {u w : V} (e : u ⟶ w) : liftNonUnitalStar F p s t hF (invEdge F e) = t e :=
  liftNonUnital_invEdge F p s t hF.isTensorCKFamily e
/-- **Unital `⋆`-algebra universal property of `TensorLeavittPathAlgebra F V`** (`[Finite V]`). -/
noncomputable def liftStarAlgHom [Finite V] {A : Type*} [Ring A] [StarRing A] [Algebra F A]
    [StarModule F A] (p : V → A) (s t : ∀ ⦃u w : V⦄, (u ⟶ w) → A)
    (hF : IsUnitalSelfAdjointTensorCKFamily p s t) : TensorLeavittPathAlgebra F V →⋆ₐ[F] A :=
  let φ := liftNonUnitalStar F p s t hF.1
  have h1 : φ 1 = 1 := by
    let _ := Fintype.ofFinite V; rw [isUnitalSelfAdjointTensorCKFamily_iff_sum] at hF
    rw [one_def, map_sum]; simpa only [φ, liftNonUnitalStar_vertex] using hF.2
  { φ with
    map_one' := h1, commutes' := fun c ↦ by
      change φ (algebraMap F (TensorLeavittPathAlgebra F V) c) = algebraMap F A c
      rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, Algebra.algebraMap_eq_smul_one] }
@[simp, grind =] theorem liftStarAlgHom_vertex [Finite V] {A : Type*} [Ring A] [StarRing A]
    [Algebra F A] [StarModule F A] (p : V → A) (s t : ∀ ⦃u w : V⦄, (u ⟶ w) → A)
    (hF : IsUnitalSelfAdjointTensorCKFamily p s t) (v : V) :
    liftStarAlgHom F p s t hF (vertex F v) = p v := liftNonUnitalStar_vertex F p s t hF.1 v
@[simp, grind =] theorem liftStarAlgHom_edge [Finite V] {A : Type*} [Ring A] [StarRing A]
    [Algebra F A] [StarModule F A] (p : V → A) (s t : ∀ ⦃u w : V⦄, (u ⟶ w) → A)
    (hF : IsUnitalSelfAdjointTensorCKFamily p s t) {u w : V} (e : u ⟶ w) :
    liftStarAlgHom F p s t hF (edge F e) = s e := liftNonUnitalStar_edge F p s t hF.1 e
@[simp, grind =] theorem liftStarAlgHom_invEdge [Finite V] {A : Type*} [Ring A] [StarRing A]
    [Algebra F A] [StarModule F A] (p : V → A) (s t : ∀ ⦃u w : V⦄, (u ⟶ w) → A)
    (hF : IsUnitalSelfAdjointTensorCKFamily p s t) {u w : V} (e : u ⟶ w) :
    liftStarAlgHom F p s t hF (invEdge F e) = t e := liftNonUnitalStar_invEdge F p s t hF.1 e
end StarStructure
section CStarBounded
variable {V : Type u} [Quiver.{v} V]
/-- Every C⋆-seminorm on `TensorLeavittPathAlgebra ℂ V` is bounded by `1` on `ofSemigroup ℂ m`.
-/
theorem cstarSeminorm_ofSemigroup_le_one (p : CStarSeminorm (TensorLeavittPathAlgebra ℂ V))
    (m : TensorPathSemigroup V) : p (ofSemigroup ℂ m) ≤ 1 := by
  let x : TensorLeavittPathAlgebra ℂ V := ofSemigroup ℂ m
  let y : TensorLeavittPathAlgebra ℂ V := star x * x
  have hy_idem : y * y = y := by
    change (star (ofSemigroup ℂ m) * ofSemigroup ℂ m) *
      (star (ofSemigroup ℂ m) * ofSemigroup ℂ m) = star (ofSemigroup ℂ m) * ofSemigroup ℂ m
    rw [star_ofSemigroup, ← map_mul, ← map_mul, mul_assoc, ← mul_assoc m,
      InverseSemigroup.mul_star_mul_self]
  have hy_sq : p y * p y = p y := by
    rw [← p.map_star_mul_self y, show star y = y from by simp [y], hy_idem]
  have hy_le : p y ≤ 1 := by
    by_cases h0 : p y = 0
    · linarith
    · linarith [mul_left_cancel₀ h0 (hy_sq.trans (mul_one (p y)).symm)]
  have hx_sq : p x * p x ≤ 1 := by rw [← p.map_star_mul_self x]; exact hy_le
  nlinarith [p.apply_nonneg x]
/-- Every C⋆-seminorm on `TensorLeavittPathAlgebra ℂ V` satisfies `p (vertex ℂ v) ≤ 1`. -/
theorem cstarSeminorm_vertex_le_one (p : CStarSeminorm (TensorLeavittPathAlgebra ℂ V)) (v : V) :
    p (vertex ℂ v) ≤ 1 :=
  cstarSeminorm_ofSemigroup_le_one p (TensorPathSemigroup.gen (some (.vertex v)))
/-- Every C⋆-seminorm on `TensorLeavittPathAlgebra ℂ V` satisfies `p (edge ℂ e) ≤ 1`. -/
theorem cstarSeminorm_edge_le_one (p : CStarSeminorm (TensorLeavittPathAlgebra ℂ V))
    {u w : V} (e : u ⟶ w) : p (edge ℂ e) ≤ 1 :=
  cstarSeminorm_ofSemigroup_le_one p (TensorPathSemigroup.gen (some (.edge e)))
/-- Every C⋆-seminorm on `TensorLeavittPathAlgebra ℂ V` satisfies `p (invEdge ℂ e) ≤ 1`. -/
theorem cstarSeminorm_invEdge_le_one (p : CStarSeminorm (TensorLeavittPathAlgebra ℂ V))
    {u w : V} (e : u ⟶ w) : p (invEdge ℂ e) ≤ 1 :=
  cstarSeminorm_ofSemigroup_le_one p (TensorPathSemigroup.gen (some (.invEdge e)))
/-- `TensorLeavittPathAlgebra ℂ V` is C⋆-bounded (`StarAlgebra.IsCStarBounded`). -/
noncomputable instance instIsCStarBounded :
    StarAlgebra.IsCStarBounded (TensorLeavittPathAlgebra ℂ V) := by
  let liftRep : TensorLeavittPathAlgebra ℂ V → MonoidAlgebra ℂ (TensorPathSemigroup V) :=
    fun a ↦ Classical.choose (mk_surjective ℂ V a)
  let bound : TensorLeavittPathAlgebra ℂ V → ℝ :=
    fun a ↦ ∑ m ∈ (liftRep a).coeff.support, ‖(liftRep a).coeff m‖
  refine StarAlgebra.IsCStarBounded.of_le bound fun p a ↦ ?_
  have hrep : mk ℂ V (liftRep a) = a := Classical.choose_spec (mk_surjective ℂ V a)
  have hsum : liftRep a =
      ∑ m ∈ (liftRep a).coeff.support, MonoidAlgebra.single m ((liftRep a).coeff m) :=
    (MonoidAlgebra.sum_coeff_single (liftRep a)).symm
  have hdecomp : a = ∑ m ∈ (liftRep a).coeff.support, (liftRep a).coeff m • ofSemigroup ℂ m := by
    conv_lhs => rw [← hrep, hsum]
    rw [map_sum]; exact Finset.sum_congr rfl fun m _ ↦ mk_single ℂ m ((liftRep a).coeff m)
  conv_lhs => rw [hdecomp]
  classical
  have htri : ∀ (s : Finset (TensorPathSemigroup V)) (f : TensorPathSemigroup V → ℂ),
      p (∑ m ∈ s, f m • ofSemigroup ℂ m) ≤ ∑ m ∈ s, ‖f m‖ := fun s f ↦ by
    induction s using Finset.induction with
    | empty => simp [p.map_zero]
    | @insert m s hm ih =>
      rw [Finset.sum_insert hm, Finset.sum_insert hm]
      refine (p.map_add_le_add _ _).trans (add_le_add ?_ ih)
      rw [p.map_smul_eq_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (cstarSeminorm_ofSemigroup_le_one p m)
  exact htri _ _
end CStarBounded
end TensorLeavittPathAlgebra
/-- The **Cuntz–Krieger tensor graph `C^*`-algebra** `C^*(T(\Gamma))` of an arbitrary quiver `V`.
-/
noncomputable abbrev TensorGraphCStarAlgebra (V : Type u) [Quiver.{v} V] : Type (max u v) :=
  StarAlgebra.EnvelopingCStarAlgebra (TensorLeavittPathAlgebra ℂ V)
namespace TensorGraphCStarAlgebra
section GeneratorsAndUniversal
variable (V : Type u) [Quiver.{v} V]
/-- Canonical vertex projection in `TensorGraphCStarAlgebra V`. -/
@[expose] noncomputable def cstarVertex (v : V) : TensorGraphCStarAlgebra V :=
  StarAlgebra.toEnvelopingNonUnital _ (TensorLeavittPathAlgebra.vertex ℂ v)
theorem cstarVertex_def (v : V) : cstarVertex V v =
    StarAlgebra.toEnvelopingNonUnital _ (TensorLeavittPathAlgebra.vertex ℂ v) := rfl
variable {V}
/-- Canonical forward edge partial isometry in `TensorGraphCStarAlgebra V`. -/
@[expose] noncomputable def cstarEdge ⦃u w : V⦄ (e : u ⟶ w) : TensorGraphCStarAlgebra V :=
  StarAlgebra.toEnvelopingNonUnital _ (TensorLeavittPathAlgebra.edge ℂ e)
theorem cstarEdge_def ⦃u w : V⦄ (e : u ⟶ w) :
    cstarEdge e = StarAlgebra.toEnvelopingNonUnital _ (TensorLeavittPathAlgebra.edge ℂ e) := rfl
/-- Canonical inverse edge partial isometry in `TensorGraphCStarAlgebra V`. -/
@[expose] noncomputable def cstarInvEdge ⦃u w : V⦄ (e : u ⟶ w) : TensorGraphCStarAlgebra V :=
  StarAlgebra.toEnvelopingNonUnital _ (TensorLeavittPathAlgebra.invEdge ℂ e)
theorem cstarInvEdge_def ⦃u w : V⦄ (e : u ⟶ w) : cstarInvEdge e =
    StarAlgebra.toEnvelopingNonUnital _ (TensorLeavittPathAlgebra.invEdge ℂ e) := rfl
variable (V)
/-- Universal generators form a self-adjoint Cuntz–Krieger tensor family. -/
theorem isSelfAdjointTensorCKFamily_cstarUniversal : IsSelfAdjointTensorCKFamily
    (cstarVertex V) (cstarEdge (V := V)) (cstarInvEdge (V := V)) :=
  (TensorLeavittPathAlgebra.isSelfAdjointTensorCKFamily_universal ℂ V).map
    (StarAlgebra.toEnvelopingNonUnital _)
/-- When `V` is finite, universal generators form a unital self-adjoint tensor family. -/
theorem isUnitalSelfAdjointTensorCKFamily_cstarUniversal [Finite V] :
    IsUnitalSelfAdjointTensorCKFamily (cstarVertex V) (cstarEdge (V := V))
      (cstarInvEdge (V := V)) :=
  (TensorLeavittPathAlgebra.isUnitalSelfAdjointTensorCKFamily_universal ℂ V).map
    (StarAlgebra.toEnveloping _)
variable {V}
/-- Extensionality for non-unital `⋆`-homomorphisms out of `TensorGraphCStarAlgebra V`. -/
@[ext] theorem hom_ext {B : Type*} [NonUnitalCStarAlgebra B]
    {φ ψ : TensorGraphCStarAlgebra V →⋆ₙₐ[ℂ] B}
    (hv : ∀ v : V, φ (cstarVertex V v) = ψ (cstarVertex V v))
    (hs : ∀ ⦃u w : V⦄ (e : u ⟶ w), φ (cstarEdge e) = ψ (cstarEdge e))
    (ht : ∀ ⦃u w : V⦄ (e : u ⟶ w), φ (cstarInvEdge e) = ψ (cstarInvEdge e)) : φ = ψ := by
  apply StarAlgebra.envelopingNonUnital_hom_ext
  have hna : φ.toNonUnitalAlgHom.comp (StarAlgebra.toEnvelopingNonUnital _).toNonUnitalAlgHom =
      ψ.toNonUnitalAlgHom.comp (StarAlgebra.toEnvelopingNonUnital _).toNonUnitalAlgHom :=
    TensorLeavittPathAlgebra.hom_ext hv hs ht
  exact NonUnitalStarAlgHom.ext fun x ↦ DFunLike.congr_fun hna x
/-- Non-unital `C^*`-algebra lift of a self-adjoint Cuntz–Krieger tensor family into `B`. -/
noncomputable def liftNonUnital {B : Type*} [NonUnitalCStarAlgebra B]
    (p : V → B) (s t : ∀ ⦃u w : V⦄, (u ⟶ w) → B) (hF : IsSelfAdjointTensorCKFamily p s t) :
    TensorGraphCStarAlgebra V →⋆ₙₐ[ℂ] B :=
  StarAlgebra.envelopingNonUnitalLiftEquiv.symm
    (TensorLeavittPathAlgebra.liftNonUnitalStar ℂ p s t hF)
@[simp, grind =] theorem liftNonUnital_cstarVertex {B : Type*} [NonUnitalCStarAlgebra B]
    (p : V → B) (s t : ∀ ⦃u w : V⦄, (u ⟶ w) → B) (hF : IsSelfAdjointTensorCKFamily p s t)
    (v : V) : liftNonUnital p s t hF (cstarVertex V v) = p v := by
  rw [liftNonUnital, cstarVertex_def, StarAlgebra.envelopingNonUnitalLiftEquiv_symm_apply,
    TensorLeavittPathAlgebra.liftNonUnitalStar_vertex]
@[simp, grind =] theorem liftNonUnital_cstarEdge {B : Type*} [NonUnitalCStarAlgebra B]
    (p : V → B) (s t : ∀ ⦃u w : V⦄, (u ⟶ w) → B) (hF : IsSelfAdjointTensorCKFamily p s t)
    {u w : V} (e : u ⟶ w) : liftNonUnital p s t hF (cstarEdge e) = s e := by
  rw [liftNonUnital, cstarEdge_def, StarAlgebra.envelopingNonUnitalLiftEquiv_symm_apply,
    TensorLeavittPathAlgebra.liftNonUnitalStar_edge]
@[simp, grind =] theorem liftNonUnital_cstarInvEdge {B : Type*} [NonUnitalCStarAlgebra B]
    (p : V → B) (s t : ∀ ⦃u w : V⦄, (u ⟶ w) → B) (hF : IsSelfAdjointTensorCKFamily p s t)
    {u w : V} (e : u ⟶ w) : liftNonUnital p s t hF (cstarInvEdge e) = t e := by
  rw [liftNonUnital, cstarInvEdge_def, StarAlgebra.envelopingNonUnitalLiftEquiv_symm_apply,
    TensorLeavittPathAlgebra.liftNonUnitalStar_invEdge]
variable (V) in
/-- **Universal non-unital `C^*`-algebra equivalence of `TensorGraphCStarAlgebra V`**. -/
noncomputable def liftNonUnitalEquiv (B : Type w') [NonUnitalCStarAlgebra B] :
    (TensorGraphCStarAlgebra V →⋆ₙₐ[ℂ] B) ≃
      {G : (V → B) × (∀ ⦃u w : V⦄, (u ⟶ w) → B) × (∀ ⦃u w : V⦄, (u ⟶ w) → B) //
        IsSelfAdjointTensorCKFamily G.1 G.2.1 G.2.2} where
  toFun φ := ⟨(fun v ↦ φ (cstarVertex V v), fun _ _ e ↦ φ (cstarEdge e),
      fun _ _ e ↦ φ (cstarInvEdge e)), (isSelfAdjointTensorCKFamily_cstarUniversal V).map φ⟩
  invFun G := liftNonUnital G.1.1 G.1.2.1 G.1.2.2 G.2
  left_inv φ := hom_ext (fun v ↦ by simp) (fun _ _ e ↦ by simp) (fun _ _ e ↦ by simp)
  right_inv G := Subtype.ext <| Prod.ext (funext fun v ↦ liftNonUnital_cstarVertex _ _ _ G.2 v) <|
    Prod.ext (funext fun _ ↦ funext fun _ ↦ funext fun e ↦ liftNonUnital_cstarEdge _ _ _ G.2 e)
      (funext fun _ ↦ funext fun _ ↦ funext fun e ↦ liftNonUnital_cstarInvEdge _ _ _ G.2 e)
/-- Extensionality for unital `⋆`-homomorphisms out of `TensorGraphCStarAlgebra V` (`[Finite V]`).
-/
@[ext high] theorem starAlgHom_ext [Finite V] {B : Type*} [CStarAlgebra B]
    {φ ψ : TensorGraphCStarAlgebra V →⋆ₐ[ℂ] B}
    (hv : ∀ v : V, φ (cstarVertex V v) = ψ (cstarVertex V v))
    (hs : ∀ ⦃u w : V⦄ (e : u ⟶ w), φ (cstarEdge e) = ψ (cstarEdge e))
    (ht : ∀ ⦃u w : V⦄ (e : u ⟶ w), φ (cstarInvEdge e) = ψ (cstarInvEdge e)) : φ = ψ :=
  StarAlgHom.ext fun x ↦ DFunLike.congr_fun
    (hom_ext (φ := φ.toNonUnitalStarAlgHom) (ψ := ψ.toNonUnitalStarAlgHom) hv hs ht) x
/-- Unital `C^*`-algebra lift of a unital self-adjoint Cuntz–Krieger tensor family into `B`. -/
noncomputable def lift [Finite V] {B : Type*} [CStarAlgebra B]
    (p : V → B) (s t : ∀ ⦃u w : V⦄, (u ⟶ w) → B)
    (hF : IsUnitalSelfAdjointTensorCKFamily p s t) : TensorGraphCStarAlgebra V →⋆ₐ[ℂ] B :=
  StarAlgebra.envelopingLiftEquiv.symm (TensorLeavittPathAlgebra.liftStarAlgHom ℂ p s t hF)
@[simp, grind =] theorem lift_cstarVertex [Finite V] {B : Type*} [CStarAlgebra B]
    (p : V → B) (s t : ∀ ⦃u w : V⦄, (u ⟶ w) → B)
    (hF : IsUnitalSelfAdjointTensorCKFamily p s t) (v : V) :
    lift p s t hF (cstarVertex V v) = p v := by
  change lift p s t hF (StarAlgebra.toEnveloping _ (TensorLeavittPathAlgebra.vertex ℂ v)) = p v
  rw [lift, StarAlgebra.envelopingLiftEquiv_symm_apply,
    TensorLeavittPathAlgebra.liftStarAlgHom_vertex]
@[simp, grind =] theorem lift_cstarEdge [Finite V] {B : Type*} [CStarAlgebra B]
    (p : V → B) (s t : ∀ ⦃u w : V⦄, (u ⟶ w) → B)
    (hF : IsUnitalSelfAdjointTensorCKFamily p s t) {u w : V} (e : u ⟶ w) :
    lift p s t hF (cstarEdge e) = s e := by
  change lift p s t hF (StarAlgebra.toEnveloping _ (TensorLeavittPathAlgebra.edge ℂ e)) = s e
  rw [lift, StarAlgebra.envelopingLiftEquiv_symm_apply,
    TensorLeavittPathAlgebra.liftStarAlgHom_edge]
@[simp, grind =] theorem lift_cstarInvEdge [Finite V] {B : Type*} [CStarAlgebra B]
    (p : V → B) (s t : ∀ ⦃u w : V⦄, (u ⟶ w) → B)
    (hF : IsUnitalSelfAdjointTensorCKFamily p s t) {u w : V} (e : u ⟶ w) :
    lift p s t hF (cstarInvEdge e) = t e := by
  change lift p s t hF (StarAlgebra.toEnveloping _ (TensorLeavittPathAlgebra.invEdge ℂ e)) = t e
  rw [lift, StarAlgebra.envelopingLiftEquiv_symm_apply,
    TensorLeavittPathAlgebra.liftStarAlgHom_invEdge]
variable (V) in
/-- **Universal unital `C^*`-algebra equivalence of `TensorGraphCStarAlgebra V`**. -/
noncomputable def liftEquiv [Finite V] (B : Type w') [CStarAlgebra B] :
    (TensorGraphCStarAlgebra V →⋆ₐ[ℂ] B) ≃
      {G : (V → B) × (∀ ⦃u w : V⦄, (u ⟶ w) → B) × (∀ ⦃u w : V⦄, (u ⟶ w) → B) //
        IsUnitalSelfAdjointTensorCKFamily G.1 G.2.1 G.2.2} where
  toFun φ := ⟨(fun v ↦ φ (cstarVertex V v), fun _ _ e ↦ φ (cstarEdge e),
      fun _ _ e ↦ φ (cstarInvEdge e)), (isUnitalSelfAdjointTensorCKFamily_cstarUniversal V).map φ⟩
  invFun G := lift G.1.1 G.1.2.1 G.1.2.2 G.2
  left_inv φ := starAlgHom_ext (fun v ↦ by simp) (fun _ _ e ↦ by simp) (fun _ _ e ↦ by simp)
  right_inv G := Subtype.ext <| Prod.ext (funext fun v ↦ lift_cstarVertex _ _ _ G.2 v) <|
    Prod.ext (funext fun _ ↦ funext fun _ ↦ funext fun e ↦ lift_cstarEdge _ _ _ G.2 e)
      (funext fun _ ↦ funext fun _ ↦ funext fun e ↦ lift_cstarInvEdge _ _ _ G.2 e)
end GeneratorsAndUniversal
end TensorGraphCStarAlgebra

section TCK2
variable {V : Type u} [Quiver.{v} V]
namespace IsSelfAdjointTensorCKFamily
variable {B : Type*} [NonUnitalRing B] [StarRing B]
  {p : V → B} {s t : ∀ ⦃u w : V⦄, (u ⟶ w) → B}
/-- Each vertex idempotent `p v` is a star projection. -/
theorem isStarProjection_vertex (hF : IsSelfAdjointTensorCKFamily p s t) (v : V) :
    IsStarProjection (p v) where
  isIdempotentElem := hF.isTensorCKFamily.vertex_mul_self v; isSelfAdjoint := hF.star_vertex v
/-- Each range `s e * t e` is a star projection. -/
theorem isStarProjection_edge_mul_invEdge (hF : IsSelfAdjointTensorCKFamily p s t)
    {u w : V} (e : u ⟶ w) : IsStarProjection (s e * t e) where
  isIdempotentElem := by
    calc (s e * t e) * (s e * t e) = (s e * (t e * s e)) * t e := by simp only [mul_assoc]
      _ = (s e * p w) * t e := by rw [hF.isTensorCKFamily.invEdge_mul_edge_self]
      _ = s e * t e := by rw [hF.isTensorCKFamily.edge_mul_vertex]
  isSelfAdjoint := by rw [IsSelfAdjoint, star_mul, hF.star_edge, hF.star_invEdge]
/-- Absorption `p u * (s e * t e) = s e * t e`. -/
theorem vertex_mul_edge_mul_invEdge (hF : IsSelfAdjointTensorCKFamily p s t)
    {u w : V} (e : u ⟶ w) : p u * (s e * t e) = s e * t e := by
  rw [← mul_assoc, hF.isTensorCKFamily.vertex_mul_edge]
/-- **Relation `(TCK2)` in any non-unital `C^*`-algebra**: `s e * t e ≤ p u` in
`CStarAlgebra.spectralOrder C`. -/
theorem proj_le_source {C : Type*} [NonUnitalCStarAlgebra C]
    {p : V → C} {s t : ∀ ⦃u w : V⦄, (u ⟶ w) → C}
    (hF : IsSelfAdjointTensorCKFamily p s t) {u w : V} (e : u ⟶ w) :
    let _ := CStarAlgebra.spectralOrder C
    s e * t e ≤ p u := by
  let _ := CStarAlgebra.spectralOrder C; have _ := CStarAlgebra.spectralOrderedRing C
  exact ((hF.isStarProjection_edge_mul_invEdge e).le_iff_mul_eq_right
    (hF.isStarProjection_vertex u)).mpr (hF.vertex_mul_edge_mul_invEdge e)
end IsSelfAdjointTensorCKFamily
namespace TensorGraphCStarAlgebra
/-- `cstarEdge e * cstarInvEdge e` is a star projection. -/
theorem isStarProjection_cstarEdge_mul_cstarInvEdge {u w : V} (e : u ⟶ w) :
    IsStarProjection (cstarEdge e * cstarInvEdge e) :=
  (isSelfAdjointTensorCKFamily_cstarUniversal V).isStarProjection_edge_mul_invEdge e
/-- Projection absorption `cstarVertex V u * (cstarEdge e * cstarInvEdge e) = ...`. -/
theorem cstarVertex_mul_cstarEdge_mul_cstarInvEdge {u w : V} (e : u ⟶ w) :
    cstarVertex V u * (cstarEdge e * cstarInvEdge e) = cstarEdge e * cstarInvEdge e :=
  (isSelfAdjointTensorCKFamily_cstarUniversal V).vertex_mul_edge_mul_invEdge e
variable (V) in
/-- **Relation `(TCK2)` in `TensorGraphCStarAlgebra V`**. -/
theorem cstarEdge_mul_cstarInvEdge_le_cstarVertex {u w : V} (e : u ⟶ w) :
    let _ := CStarAlgebra.spectralOrder (TensorGraphCStarAlgebra V)
    cstarEdge e * cstarInvEdge e ≤ cstarVertex V u :=
  (isSelfAdjointTensorCKFamily_cstarUniversal V).proj_le_source e
end TensorGraphCStarAlgebra
end TCK2

/-! ### 4. Nontriviality witnesses and the `OneLoopQuiver` unbounded-norm counterexample -/

section Witnesses
namespace TensorLeavittPathAlgebra
variable (F : Type w) [CommRing F] [Nontrivial F] {V : Type u} [Quiver.{v} V] [Finite V]
@[simp] theorem vertex_ne_zero (v : V) : vertex F v ≠ 0 := by
  intro h0; have h1 := congrArg (tensorLeavittEquivOp F V) h0
  rw [tensorLeavittEquivOp_vertex, map_zero, ← MulOpposite.op_zero] at h1
  exact Quiver.LeavittPathAlgebra.vertex_ne_zero F v (MulOpposite.op_injective h1)
@[simp] theorem edge_ne_zero {u w : V} (e : u ⟶ w) : edge F e ≠ 0 :=
  fun h0 ↦ vertex_ne_zero F w (by rw [← invEdge_mul_edge_self F e, h0, mul_zero])
@[simp] theorem invEdge_ne_zero {u w : V} (e : u ⟶ w) : invEdge F e ≠ 0 :=
  fun h0 ↦ vertex_ne_zero F w (by rw [← invEdge_mul_edge_self F e, h0, zero_mul])
/-- `TensorLeavittPathAlgebra F V` is nontrivial whenever `V` is finite nonempty and `F` is
nontrivial. -/
instance instNontrivial [Nonempty V] : Nontrivial (TensorLeavittPathAlgebra F V) :=
  let ⟨u⟩ := ‹Nonempty V›; ⟨⟨vertex F u, 0, vertex_ne_zero F u⟩⟩
end TensorLeavittPathAlgebra
open scoped Matrix.Norms.L2Operator in
private theorem l2_opNorm_entry_le (M : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    ‖M i j‖ ≤ ‖M‖ := by
  let x : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single j (1 : ℂ)
  have hx : ‖x‖ = 1 := by simp [x, PiLp.norm_single]
  have hmul : ((EuclideanSpace.equiv (Fin 2) ℂ).symm (Matrix.mulVec M x.ofLp)).ofLp i = M i j := by
    simp [x]
  calc ‖M i j‖
    _ = ‖((EuclideanSpace.equiv (Fin 2) ℂ).symm (Matrix.mulVec M x.ofLp)).ofLp i‖ := by rw [hmul]
    _ ≤ ‖(EuclideanSpace.equiv (Fin 2) ℂ).symm (Matrix.mulVec M x.ofLp)‖ := PiLp.norm_apply_le _ i
    _ ≤ ‖M‖ * ‖x‖ := Matrix.l2_opNorm_mulVec M x
    _ = ‖M‖ := by rw [hx, mul_one]
namespace OneLoopQuiver
/-- `OneLoopQuiver` has unique vertex `.pt`. -/
instance instUniqueOneLoopQuiver : Unique OneLoopQuiver where
  default := .pt; uniq x := by cases x; rfl
/-- `OneLoopQuiver.pt ⟶ OneLoopQuiver.pt` has unique arrow `loopE`. -/
instance instUniqueOneLoopHom : Unique (OneLoopQuiver.pt ⟶ OneLoopQuiver.pt) where
  default := loopE; uniq e := by cases e; rfl
/-- `Star OneLoopQuiver.pt` has unique outgoing arrow. -/
instance instUniqueStarOneLoop : Unique (Quiver.Star OneLoopQuiver.pt) where
  default := ⟨.pt, loopE⟩; uniq x := by rcases x with ⟨v, e⟩; cases v; cases e; rfl
/-- `TensorLeavittPathAlgebra F OneLoopQuiver` is nontrivial over any nontrivial ring `F`. -/
theorem nontrivial_tensorLeavittPathAlgebra (F : Type w) [CommRing F] [Nontrivial F] :
    Nontrivial (TensorLeavittPathAlgebra F OneLoopQuiver) := inferInstance
private theorem isUnitalSelfAdjointTensorCKFamily_complex : IsUnitalSelfAdjointTensorCKFamily
    (fun _ : OneLoopQuiver ↦ (1 : ℂ)) (fun _ _ _ ↦ (1 : ℂ)) (fun _ _ _ ↦ (1 : ℂ)) := by
  rw [isUnitalSelfAdjointTensorCKFamily_iff_sum]
  refine ⟨⟨⟨fun _ ↦ mul_one 1, fun _ ↦ ⟨mul_one 1, mul_one 1, mul_one 1, mul_one 1⟩,
    fun h ↦ absurd (Subsingleton.elim _ _) h, fun e f h ↦ by cases e; cases f; exact absurd rfl h,
    fun _ ↦ mul_one 1, fun v _ ↦ by
      cases v; rw [finsum_eq_sum_of_fintype, Finset.univ_unique, Finset.sum_singleton, mul_one]⟩,
    fun _ ↦ star_one ℂ, fun _ _ _ ↦ star_one ℂ⟩, by rw [Finset.univ_unique, Finset.sum_singleton]⟩
/-- `TensorGraphCStarAlgebra OneLoopQuiver` is nontrivial (witnessed by `ℂ`). -/
instance instNontrivialTensorGraphCStarAlgebra :
    Nontrivial (TensorGraphCStarAlgebra OneLoopQuiver) := by
  let ρ : TensorGraphCStarAlgebra OneLoopQuiver →⋆ₐ[ℂ] ℂ :=
    TensorGraphCStarAlgebra.lift (fun _ ↦ 1) (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 1)
      isUnitalSelfAdjointTensorCKFamily_complex
  exact ⟨⟨(1 : TensorGraphCStarAlgebra OneLoopQuiver), 0, fun h ↦
    one_ne_zero (by simpa only [map_one, map_zero] using congrArg ρ h)⟩⟩
/-- Upper-triangular shear matrix `[[1, z], [0, 1]]` in `Matrix (Fin 2) (Fin 2) ℂ`. -/
@[expose] def shearMat (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 0, 1 => z | 1, 0 => 0 | 1, 1 => 1
theorem shearMat_def (z : ℂ) : shearMat z = Matrix.of fun i j ↦
    match i, j with | 0, 0 => 1 | 0, 1 => z | 1, 0 => 0 | 1, 1 => 1 := rfl
@[simp, grind =] theorem shearMat_zero : shearMat 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [shearMat_def]
@[simp, grind =] theorem shearMat_mul (z w : ℂ) : shearMat z * shearMat w = shearMat (z + w) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [shearMat_def, Matrix.mul_apply, Fin.sum_univ_two,
    add_comm]
/-- Identity vertex projection `pt ↦ I_2` in `Matrix (Fin 2) (Fin 2) ℂ`. -/
@[expose] def unboundedVertex (_ : OneLoopQuiver) : Matrix (Fin 2) (Fin 2) ℂ := 1
theorem unboundedVertex_def (v : OneLoopQuiver) : unboundedVertex v = 1 := rfl
/-- Unbounded forward edge `loopE ↦ shearMat n` in `Matrix (Fin 2) (Fin 2) ℂ`. -/
@[expose] def unboundedEdge (n : ℕ) ⦃u w : OneLoopQuiver⦄ (_ : u ⟶ w) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  shearMat (n : ℂ)
theorem unboundedEdge_def (n : ℕ) ⦃u w : OneLoopQuiver⦄ (e : u ⟶ w) :
    unboundedEdge n e = shearMat (n : ℂ) := rfl
/-- Unbounded inverse edge `loopE ↦ shearMat (-n)` in `Matrix (Fin 2) (Fin 2) ℂ`. -/
@[expose] def unboundedInvEdge (n : ℕ) ⦃u w : OneLoopQuiver⦄ (_ : u ⟶ w) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  shearMat (-(n : ℂ))
theorem unboundedInvEdge_def (n : ℕ) ⦃u w : OneLoopQuiver⦄ (e : u ⟶ w) :
    unboundedInvEdge n e = shearMat (-(n : ℂ)) := rfl
/-- `(unboundedVertex, unboundedEdge n, unboundedInvEdge n)` satisfies `IsTensorCKFamily`. -/
theorem isTensorCKFamily_unbounded (n : ℕ) :
    IsTensorCKFamily unboundedVertex (unboundedEdge n) (unboundedInvEdge n) := by
  refine ⟨fun _ ↦ mul_one 1, fun _ ↦ ⟨one_mul _, mul_one _, one_mul _, mul_one _⟩,
    fun h ↦ absurd (Subsingleton.elim _ _) h,
    fun e f h ↦ by cases e; cases f; exact absurd rfl h, fun _ ↦ ?_, fun v _ ↦ ?_⟩
  · rw [unboundedInvEdge_def, unboundedEdge_def, shearMat_mul, neg_add_cancel, shearMat_zero]; rfl
  · cases v; rw [finsum_eq_sum_of_fintype, Finset.univ_unique, Finset.sum_singleton,
      unboundedVertex_def, unboundedEdge_def, unboundedInvEdge_def, shearMat_mul,
      add_neg_cancel, shearMat_zero]
open scoped Matrix.Norms.L2Operator in
/-- In `Matrix (Fin 2) (Fin 2) ℂ`, `‖unboundedEdge n loopE‖ ≥ n`. -/
theorem norm_unboundedEdge_ge (n : ℕ) : (n : ℝ) ≤ ‖unboundedEdge n loopE‖ := by
  simpa [unboundedEdge_def, shearMat_def] using l2_opNorm_entry_le (unboundedEdge n loopE) 0 1
/-- For `n ≠ 0`, the shear family fails `IsSelfAdjointTensorCKFamily`. -/
theorem not_isSelfAdjointTensorCKFamily_unbounded {n : ℕ} (hn : n ≠ 0) :
    ¬ IsSelfAdjointTensorCKFamily unboundedVertex (unboundedEdge n) (unboundedInvEdge n) := by
  intro h; have hstar := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) (h.star_edge loopE)
  simp only [Matrix.star_apply, unboundedEdge_def, unboundedInvEdge_def, shearMat_def,
    Matrix.of_apply, star_natCast] at hstar
  exact hn (Nat.cast_injective (R := ℂ) (by simpa using hstar))
open scoped Matrix.Norms.L2Operator in
/-- Without the `C^*`-involution conditions, `IsTensorCKFamily` in `Matrix (Fin 2) (Fin 2) ℂ` has
unbounded operator norm. -/
theorem exists_isTensorCKFamily_norm_gt (C : ℝ) :
    ∃ (p : OneLoopQuiver → Matrix (Fin 2) (Fin 2) ℂ)
      (s t : ∀ ⦃u w : OneLoopQuiver⦄, (u ⟶ w) → Matrix (Fin 2) (Fin 2) ℂ),
      IsTensorCKFamily p s t ∧ C < ‖s loopE‖ := by
  obtain ⟨n, hn⟩ := exists_nat_gt C
  exact ⟨unboundedVertex, unboundedEdge n, unboundedInvEdge n,
    isTensorCKFamily_unbounded n, hn.trans_le (norm_unboundedEdge_ge n)⟩

open scoped Matrix.Norms.L2Operator in
/-- The shear-matrix family on `OneLoopQuiver` also satisfies `(TCK2)` (`s e * t e ≤ p u` in
`CStarAlgebra.spectralOrder`) while still having unbounded operator norm `C < ‖s loopE‖`. -/
theorem exists_isTensorCKFamily_ck2_norm_gt (C : ℝ) :
    ∃ (p : OneLoopQuiver → Matrix (Fin 2) (Fin 2) ℂ)
      (s t : ∀ ⦃u w : OneLoopQuiver⦄, (u ⟶ w) → Matrix (Fin 2) (Fin 2) ℂ),
      IsTensorCKFamily p s t ∧
        (let _ := CStarAlgebra.spectralOrder (Matrix (Fin 2) (Fin 2) ℂ)
         ∀ ⦃u w : OneLoopQuiver⦄ (e : u ⟶ w), s e * t e ≤ p u) ∧
        C < ‖s loopE‖ := by
  obtain ⟨n, hn⟩ := exists_nat_gt C
  refine ⟨unboundedVertex, unboundedEdge n, unboundedInvEdge n,
    isTensorCKFamily_unbounded n, fun u w e ↦ ?_, hn.trans_le (norm_unboundedEdge_ge n)⟩
  let _ := CStarAlgebra.spectralOrder (Matrix (Fin 2) (Fin 2) ℂ)
  cases u; cases w; cases e
  rw [unboundedEdge_def, unboundedInvEdge_def, unboundedVertex_def, shearMat_mul,
    add_neg_cancel, shearMat_zero]
end OneLoopQuiver

namespace OrientedA2
open Quiver.OrientedA2
/-- Matrix unit `E_{0,0}` at `v₀` and `E_{1,1}` at `v₁` in `Matrix (Fin 2) (Fin 2) ℂ`. -/
def tensorMatVertex (u : OrientedA2) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.single (toFin u) (toFin u) 1
/-- Matrix unit `E_{0,1}` for `edge : v₀ ⟶ v₁`. -/
def tensorMatEdge ⦃u w : OrientedA2⦄ (_ : u ⟶ w) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
/-- Matrix unit `E_{1,0}` for `edge^*`. -/
def tensorMatInvEdge ⦃u w : OrientedA2⦄ (_ : u ⟶ w) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.single 1 0 1
/-- `(tensorMatVertex, tensorMatEdge, tensorMatInvEdge)` is a unital self-adjoint Cuntz–Krieger
tensor family for `OrientedA2` in `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem isUnitalSelfAdjointTensorCKFamily_mat :
    IsUnitalSelfAdjointTensorCKFamily tensorMatVertex tensorMatEdge tensorMatInvEdge := by
  rw [isUnitalSelfAdjointTensorCKFamily_iff_sum]
  refine ⟨⟨⟨fun u ↦ ?_, fun {u w} e ↦ ?_, fun {u w} h ↦ ?_, fun {u₁ w₁ u₂ w₂} e f h ↦ ?_,
    fun {u w} e ↦ ?_, fun u hu ↦ ?_⟩, fun u ↦ ?_, fun {u w} e ↦ ?_⟩, ?_⟩
  · rw [tensorMatVertex, Matrix.single_mul_single_same, mul_one]
  · cases e; refine ⟨
      by rw [tensorMatVertex, toFin_v₀, tensorMatEdge, Matrix.single_mul_single_same, mul_one],
      by rw [tensorMatEdge, tensorMatVertex, toFin_v₁, Matrix.single_mul_single_same, mul_one],
      by rw [tensorMatVertex, toFin_v₁, tensorMatInvEdge, Matrix.single_mul_single_same, mul_one],
      by rw [tensorMatInvEdge, tensorMatVertex, toFin_v₀, Matrix.single_mul_single_same, mul_one]⟩
  · exact Matrix.single_mul_single_of_ne (1 : ℂ) (toFin u) (toFin u) (toFin w)
      (toFin.injective.ne h) (1 : ℂ)
  · cases e; cases f; exact absurd rfl h
  · cases e; rw [tensorMatInvEdge, tensorMatEdge, tensorMatVertex, toFin_v₁,
      Matrix.single_mul_single_same, mul_one]
  · have hu' : u = v₀ ∨ u = v₁ := by fin_cases u <;> [exact Or.inl rfl; exact Or.inr rfl]
    rcases hu' with rfl | rfl
    · rw [finsum_eq_sum_of_fintype, Finset.univ_unique, Finset.sum_singleton, tensorMatVertex,
        toFin_v₀, tensorMatEdge, tensorMatInvEdge, Matrix.single_mul_single_same, mul_one]
    · exact absurd hu not_isRegularVertex_v₁
  · have hu' : u = v₀ ∨ u = v₁ := by fin_cases u <;> [exact Or.inl rfl; exact Or.inr rfl]
    rcases hu' with rfl | rfl <;>
      · ext i j; fin_cases i <;> fin_cases j <;> simp [tensorMatVertex, Matrix.star_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [tensorMatEdge, tensorMatInvEdge,
      Matrix.star_apply]
  · have hsum : (∑ u : OrientedA2, tensorMatVertex u) =
        ∑ x : Fin 2, tensorMatVertex (toFin.symm x) := Fintype.sum_equiv toFin _ _ fun _ ↦ rfl
    rw [hsum, Fin.sum_univ_two]; ext i j; fin_cases i <;> fin_cases j <;> simp [tensorMatVertex]

open scoped Matrix.Norms.L2Operator in
/-- In `TensorGraphCStarAlgebra OrientedA2`, `cstarVertex v₀` and `cstarEdge edge` have exact
`C^*`-norm `1`. -/
theorem cstarGenerators_norm_eq_one :
    ‖TensorGraphCStarAlgebra.cstarVertex OrientedA2 v₀‖ = 1 ∧
      ‖TensorGraphCStarAlgebra.cstarEdge edge‖ = 1 := by
  let ρ : TensorGraphCStarAlgebra OrientedA2 →⋆ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    TensorGraphCStarAlgebra.lift tensorMatVertex tensorMatEdge tensorMatInvEdge
      isUnitalSelfAdjointTensorCKFamily_mat
  have hle : ∀ (a : TensorLeavittPathAlgebra ℂ OrientedA2),
      ‖ρ (StarAlgebra.toEnvelopingNonUnital _ a)‖ ≤
        ‖StarAlgebra.toEnvelopingNonUnital (TensorLeavittPathAlgebra ℂ OrientedA2) a‖ := fun a ↦ by
    rw [StarAlgebra.norm_toEnvelopingNonUnital]
    exact StarAlgebra.norm_starHom_le_envelopingSeminorm
      (ρ.toNonUnitalStarAlgHom.comp (StarAlgebra.toEnvelopingNonUnital _)) a
  have hv0_le : ‖TensorGraphCStarAlgebra.cstarVertex OrientedA2 v₀‖ ≤ 1 := by
    rw [TensorGraphCStarAlgebra.cstarVertex_def, StarAlgebra.norm_toEnvelopingNonUnital,
      StarAlgebra.envelopingSeminorm_le_iff]
    exact fun p ↦ TensorLeavittPathAlgebra.cstarSeminorm_vertex_le_one p v₀
  have he_le : ‖TensorGraphCStarAlgebra.cstarEdge edge‖ ≤ 1 := by
    rw [TensorGraphCStarAlgebra.cstarEdge_def, StarAlgebra.norm_toEnvelopingNonUnital,
      StarAlgebra.envelopingSeminorm_le_iff]
    exact fun p ↦ TensorLeavittPathAlgebra.cstarSeminorm_edge_le_one p edge
  have hle_v0 : (1 : ℝ) ≤ ‖TensorGraphCStarAlgebra.cstarVertex OrientedA2 v₀‖ := by
    have h0 := hle (TensorLeavittPathAlgebra.vertex ℂ v₀); dsimp only [ρ] at h0
    rw [← TensorGraphCStarAlgebra.cstarVertex_def, TensorGraphCStarAlgebra.lift_cstarVertex] at h0
    have h1 : (1 : ℝ) ≤ ‖tensorMatVertex v₀‖ := by
      simpa [tensorMatVertex] using l2_opNorm_entry_le (tensorMatVertex v₀) 0 0
    exact h1.trans h0
  have hle_e : (1 : ℝ) ≤ ‖TensorGraphCStarAlgebra.cstarEdge edge‖ := by
    have h0 := hle (TensorLeavittPathAlgebra.edge ℂ edge); dsimp only [ρ] at h0
    rw [← TensorGraphCStarAlgebra.cstarEdge_def, TensorGraphCStarAlgebra.lift_cstarEdge] at h0
    have h1 : (1 : ℝ) ≤ ‖tensorMatEdge edge‖ := by
      simpa [tensorMatEdge] using l2_opNorm_entry_le (tensorMatEdge edge) 0 1
    exact h1.trans h0
  exact ⟨le_antisymm hv0_le hle_v0, le_antisymm he_le hle_e⟩
/-- `TensorGraphCStarAlgebra OrientedA2` is nontrivial. -/
instance instNontrivialTensorGraphCStarAlgebra : Nontrivial (TensorGraphCStarAlgebra OrientedA2) :=
  ⟨⟨TensorGraphCStarAlgebra.cstarVertex OrientedA2 v₀, 0, fun h ↦ by
    have hn := cstarGenerators_norm_eq_one.1; rw [h, norm_zero] at hn; exact zero_ne_one hn⟩⟩
end OrientedA2
end Witnesses

end Papers.arxiv_2203_06674
