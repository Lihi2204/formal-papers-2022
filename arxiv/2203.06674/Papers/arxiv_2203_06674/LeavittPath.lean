module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yanhui Wang and Dazhi Meng, "Quasi-semilattices on networks", arXiv:2203.06674 (v1),
https://arxiv.org/abs/2203.06674. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Algebra.GraphAlgebra.LeavittPathAlgebra
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import Papers.arxiv_2203_06674.TensorPathSemigroup

/-!
# Tensor Leavitt Path Algebras `L_F(T(\Gamma))` (`arXiv:2203.06674v1`)

Formalization of the left-to-right Cuntz–Krieger tensor families and the tensor Leavitt path
algebra `L_F(T(\Gamma))` from Section 5 (lines 595–598 and 606–608) of Yanhui
Wang and Dazhi Meng, *Quasi-semilattices on networks* (`arXiv:2203.06674v1`), over an arbitrary
quiver `(V : Type u) [Quiver.{v} V]`:

1. **Left-to-right Cuntz–Krieger tensor families**: `IsTensorCKFamily`, unital and self-adjoint
   refinements (`IsUnitalTensorCKFamily`, `IsSelfAdjointTensorCKFamily`,
   `IsUnitalSelfAdjointTensorCKFamily`), and opposite-ring correspondence
   `isTensorCKFamily_iff_isCuntzKriegerFamily_op` (`Aᵐᵒᵖ`).
2. **Contracted tensor semigroup algebra and `TensorLeavittPathAlgebra F V`**: the two-sided
   relator ideal `(tensorIdeal F V).ringCon.Quotient`, universal lifts `liftNonUnital` and
   `liftAlgHom`, extensionality `hom_ext` / `algHom_ext`, and the explicit `F`-algebra isomorphism
   `tensorLeavittEquivOp : TensorLeavittPathAlgebra F V ≃ₐ[F] (Quiver.LeavittPathAlgebra F V)ᵐᵒᵖ`.

## Main declarations

- `Papers.arxiv_2203_06674.IsTensorCKFamily`, `IsUnitalTensorCKFamily`,
  `IsSelfAdjointTensorCKFamily`, `IsUnitalSelfAdjointTensorCKFamily`,
  `isTensorCKFamily_iff_isCuntzKriegerFamily_op`.
- `Papers.arxiv_2203_06674.tensorRelators`, `tensorIdeal`, `TensorLeavittPathAlgebra`,
  `TensorLeavittPathAlgebra.mk`, `TensorLeavittPathAlgebra.ofSemigroup`,
  `TensorLeavittPathAlgebra.vertex`, `TensorLeavittPathAlgebra.edge`,
  `TensorLeavittPathAlgebra.invEdge`, `TensorLeavittPathAlgebra.isTensorCKFamily_universal`,
  `TensorLeavittPathAlgebra.hom_ext`, `TensorLeavittPathAlgebra.liftNonUnital`,
  `TensorLeavittPathAlgebra.liftAlgHom`, `TensorLeavittPathAlgebra.tensorLeavittEquivOp`.

## Source correspondence

- `main.tex` (Section 5, lines 595–598 and 606–608):
  `IsTensorCKFamily`, `tensorRelators`, `tensorIdeal`, `TensorLeavittPathAlgebra`,
  `TensorLeavittPathAlgebra.liftNonUnital`, `TensorLeavittPathAlgebra.liftAlgHom`,
  `TensorLeavittPathAlgebra.tensorLeavittEquivOp`.

## Formalization Notes

- Formalization notes on `main.tex` (Section 5, lines 595–608):
  - Lines 595–608 assume global finite out-degree and countability; the formalization holds for
    arbitrary quivers via `Quiver.IsRegularVertex v` and contracting `0 = ∅` in `tensorIdeal`.
-/

public section

universe u v w w'

namespace Papers.arxiv_2203_06674

open Quiver

/-! ### 1. Left-to-right Cuntz–Krieger tensor families -/

section TensorCKFamily

variable {V : Type u} [Quiver.{v} V]

/-- A left-to-right **Cuntz–Krieger tensor family** `(p, s, t)` for `V` in `A` satisfies
`(I1)`–`(I4)` and `(CK1)/(TCK1)` (`p v = ∑ᶠ x : Star v, s x.2 * t x.2` when `IsRegularVertex v`).
-/
@[expose] def IsTensorCKFamily {A : Type*} [NonUnitalRing A] (p : V → A)
    (s t : ∀ ⦃u w : V⦄, (u ⟶ w) → A) : Prop :=
  (∀ u : V, p u * p u = p u) ∧
  (∀ {u w : V} (e : u ⟶ w),
    p u * s e = s e ∧ s e * p w = s e ∧ p w * t e = t e ∧ t e * p u = t e) ∧
  (∀ {u w : V}, u ≠ w → p u * p w = 0) ∧
  (∀ {u₁ w₁ u₂ w₂ : V} (e : u₁ ⟶ w₁) (f : u₂ ⟶ w₂),
    (⟨u₁, w₁, e⟩ : Σ a b, a ⟶ b) ≠ ⟨u₂, w₂, f⟩ → t e * s f = 0) ∧
  (∀ {u w : V} (e : u ⟶ w), t e * s e = p w) ∧
  (∀ v : V, IsRegularVertex v → p v = ∑ᶠ x : Star v, s x.2 * t x.2)

/-- Definitional unfolding of `IsTensorCKFamily`. -/
theorem isTensorCKFamily_def {A : Type*} [NonUnitalRing A] (p : V → A)
    (s t : ∀ ⦃u w : V⦄, (u ⟶ w) → A) : IsTensorCKFamily p s t =
      ((∀ u : V, p u * p u = p u) ∧ (∀ {u w : V} (e : u ⟶ w),
        p u * s e = s e ∧ s e * p w = s e ∧ p w * t e = t e ∧ t e * p u = t e) ∧
      (∀ {u w : V}, u ≠ w → p u * p w = 0) ∧ (∀ {u₁ w₁ u₂ w₂ : V} (e : u₁ ⟶ w₁) (f : u₂ ⟶ w₂),
        (⟨u₁, w₁, e⟩ : Σ a b, a ⟶ b) ≠ ⟨u₂, w₂, f⟩ → t e * s f = 0) ∧
      (∀ {u w : V} (e : u ⟶ w), t e * s e = p w) ∧
      (∀ v : V, IsRegularVertex v → p v = ∑ᶠ x : Star v, s x.2 * t x.2)) := rfl

@[simp, grind =] theorem isTensorCKFamily_iff {A : Type*} [NonUnitalRing A] {p : V → A}
    {s t : ∀ ⦃u w : V⦄, (u ⟶ w) → A} : IsTensorCKFamily p s t ↔ (∀ u : V, p u * p u = p u) ∧
      (∀ {u w : V} (e : u ⟶ w),
        p u * s e = s e ∧ s e * p w = s e ∧ p w * t e = t e ∧ t e * p u = t e) ∧
      (∀ {u w : V}, u ≠ w → p u * p w = 0) ∧ (∀ {u₁ w₁ u₂ w₂ : V} (e : u₁ ⟶ w₁) (f : u₂ ⟶ w₂),
        (⟨u₁, w₁, e⟩ : Σ a b, a ⟶ b) ≠ ⟨u₂, w₂, f⟩ → t e * s f = 0) ∧
      (∀ {u w : V} (e : u ⟶ w), t e * s e = p w) ∧
      (∀ v : V, IsRegularVertex v → p v = ∑ᶠ x : Star v, s x.2 * t x.2) := Iff.rfl

namespace IsTensorCKFamily
variable {A : Type*} [NonUnitalRing A] {p : V → A} {s t : ∀ ⦃u w : V⦄, (u ⟶ w) → A}
theorem vertex_mul_self (hF : IsTensorCKFamily p s t) (u : V) : p u * p u = p u := hF.1 u
theorem vertex_mul_edge (hF : IsTensorCKFamily p s t) {u w : V} (e : u ⟶ w) :
    p u * s e = s e := (hF.2.1 e).1
theorem edge_mul_vertex (hF : IsTensorCKFamily p s t) {u w : V} (e : u ⟶ w) :
    s e * p w = s e := (hF.2.1 e).2.1
theorem vertex_mul_invEdge (hF : IsTensorCKFamily p s t) {u w : V} (e : u ⟶ w) :
    p w * t e = t e := (hF.2.1 e).2.2.1
theorem invEdge_mul_vertex (hF : IsTensorCKFamily p s t) {u w : V} (e : u ⟶ w) :
    t e * p u = t e := (hF.2.1 e).2.2.2
theorem vertex_mul_of_ne (hF : IsTensorCKFamily p s t) {u w : V} (h : u ≠ w) :
    p u * p w = 0 := hF.2.2.1 h
theorem invEdge_mul_edge_of_ne (hF : IsTensorCKFamily p s t) {u₁ w₁ u₂ w₂ : V}
    (e : u₁ ⟶ w₁) (f : u₂ ⟶ w₂) (h : (⟨u₁, w₁, e⟩ : Σ a b, a ⟶ b) ≠ ⟨u₂, w₂, f⟩) :
    t e * s f = 0 := hF.2.2.2.1 e f h
theorem invEdge_mul_edge_self (hF : IsTensorCKFamily p s t) {u w : V} (e : u ⟶ w) :
    t e * s e = p w := hF.2.2.2.2.1 e
theorem vertex_eq_finsum_star (hF : IsTensorCKFamily p s t) {v : V} (hv : IsRegularVertex v) :
    p v = ∑ᶠ x : Star v, s x.2 * t x.2 := hF.2.2.2.2.2 v hv
theorem vertex_eq_sum_star (hF : IsTensorCKFamily p s t) {v : V} [Fintype (Star v)]
    (hv : IsRegularVertex v) : p v = ∑ x : Star v, s x.2 * t x.2 := by
  rw [hF.vertex_eq_finsum_star hv, finsum_eq_sum_of_fintype]

/-- Pushforward of a Cuntz–Krieger tensor family along any non-unital ring homomorphism. -/
theorem map {B G : Type*} [NonUnitalRing B] [FunLike G A B] [NonUnitalRingHomClass G A B]
    (hF : IsTensorCKFamily p s t) (φ : G) :
    IsTensorCKFamily (fun v ↦ φ (p v)) (fun _ _ e ↦ φ (s e)) (fun _ _ e ↦ φ (t e)) := by
  refine ⟨fun u ↦ by rw [← map_mul, hF.vertex_mul_self],
    fun e ↦ ⟨by rw [← map_mul, hF.vertex_mul_edge], by rw [← map_mul, hF.edge_mul_vertex],
      by rw [← map_mul, hF.vertex_mul_invEdge], by rw [← map_mul, hF.invEdge_mul_vertex]⟩,
    fun h ↦ by rw [← map_mul, hF.vertex_mul_of_ne h, map_zero],
    fun e f h ↦ by rw [← map_mul, hF.invEdge_mul_edge_of_ne e f h, map_zero],
    fun e ↦ by rw [← map_mul, hF.invEdge_mul_edge_self], fun v hv ↦ ?_⟩
  have _ : Finite (Star v) := (isRegularVertex_iff_nonempty_star.mp hv).2
  let _ := Fintype.ofFinite (Star v)
  change φ (p v) = ∑ᶠ x : Star v, φ (s x.2) * φ (t x.2)
  rw [hF.vertex_eq_sum_star hv, finsum_eq_sum_of_fintype, map_sum]
  exact Finset.sum_congr rfl fun x _ ↦ map_mul φ (s x.2) (t x.2)
end IsTensorCKFamily

/-- A family `(p, s, t)` in a ring `A` is a left-to-right Cuntz–Krieger tensor family iff
`(op ∘ p, op ∘ s, op ∘ t)` is a `Quiver.IsCuntzKriegerFamily` in `Aᵐᵒᵖ`. -/
theorem isTensorCKFamily_iff_isCuntzKriegerFamily_op {A : Type*} [Ring A]
    {p : V → A} {s t : ∀ ⦃u w : V⦄, (u ⟶ w) → A} :
    IsTensorCKFamily p s t ↔
      IsCuntzKriegerFamily (fun v ↦ MulOpposite.op (p v))
        (fun _ _ e ↦ MulOpposite.op (s e)) (fun _ _ e ↦ MulOpposite.op (t e)) := by
  rw [isTensorCKFamily_iff, isCuntzKriegerFamily_iff]; constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨fun u ↦ by rw [← MulOpposite.op_mul, h1 u],
      fun h ↦ by rw [← MulOpposite.op_mul, h3 h.symm, MulOpposite.op_zero],
      fun e ↦ ⟨by rw [← MulOpposite.op_mul, (h2 e).2.1], by rw [← MulOpposite.op_mul, (h2 e).1],
        by rw [← MulOpposite.op_mul, (h2 e).2.2.2], by rw [← MulOpposite.op_mul, (h2 e).2.2.1]⟩,
      fun e ↦ by rw [← MulOpposite.op_mul, h5 e], fun {u w₁ w₂} e f h ↦ ?_, fun v hv ↦ ?_⟩
    · have hne : (⟨u, w₂, f⟩ : Σ a b, a ⟶ b) ≠ ⟨u, w₁, e⟩ := fun heq ↦ h <| by
        obtain ⟨_, h'⟩ := Sigma.mk.inj heq
        obtain ⟨rfl, hf⟩ := Sigma.mk.inj (eq_of_heq h'); obtain rfl := eq_of_heq hf; rfl
      rw [← MulOpposite.op_mul, h4 f e hne, MulOpposite.op_zero]
    · have _ : Finite (Star v) := (isRegularVertex_iff_nonempty_star.mp hv).2
      let _ := Fintype.ofFinite (Star v)
      rw [finsum_eq_sum_of_fintype, h6 v hv, finsum_eq_sum_of_fintype]
      have hop := map_sum (MulOpposite.opAddEquiv : A ≃+ Aᵐᵒᵖ) (fun x : Star v ↦ s x.2 * t x.2)
        Finset.univ
      simpa only [MulOpposite.opAddEquiv_apply, MulOpposite.op_mul] using hop
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    have mop : ∀ x y : A, MulOpposite.op x = MulOpposite.op y → x = y := fun _ _ h ↦
      MulOpposite.op_injective h
    refine ⟨fun u ↦ mop _ _ (by simpa only [MulOpposite.op_mul] using h1 u),
      fun e ↦ ⟨mop _ _ (by simpa only [MulOpposite.op_mul] using (h3 e).2.1),
        mop _ _ (by simpa only [MulOpposite.op_mul] using (h3 e).1),
        mop _ _ (by simpa only [MulOpposite.op_mul] using (h3 e).2.2.2),
        mop _ _ (by simpa only [MulOpposite.op_mul] using (h3 e).2.2.1)⟩,
      fun h ↦ mop _ _ (by simpa only [MulOpposite.op_mul, MulOpposite.op_zero] using h2 h.symm),
      fun {u₁ w₁ u₂ w₂} e f h ↦ ?_,
      fun e ↦ mop _ _ (by simpa only [MulOpposite.op_mul] using h4 e), fun v hv ↦ ?_⟩
    · by_cases hu : u₁ = u₂
      · subst hu
        have hstar : (⟨w₂, f⟩ : Star u₁) ≠ ⟨w₁, e⟩ := fun heq ↦ h <| by
          obtain ⟨rfl, hf⟩ := Sigma.mk.inj heq; obtain rfl := eq_of_heq hf; rfl
        exact mop _ _ (by simpa only [MulOpposite.op_mul, MulOpposite.op_zero] using h5 f e hstar)
      · have hpu₁ : t e * p u₁ = t e :=
          mop _ _ (by simpa only [MulOpposite.op_mul] using (h3 e).2.2.1)
        have hpu₂ : p u₂ * s f = s f :=
          mop _ _ (by simpa only [MulOpposite.op_mul] using (h3 f).2.1)
        have hu₁₂ : p u₁ * p u₂ = 0 := mop _ _ (by
          simpa only [MulOpposite.op_mul, MulOpposite.op_zero] using h2 (Ne.symm hu))
        calc t e * s f = (t e * p u₁) * (p u₂ * s f) := by rw [hpu₁, hpu₂]
          _ = t e * (p u₁ * p u₂) * s f := by simp only [mul_assoc]
          _ = 0 := by rw [hu₁₂, mul_zero, zero_mul]
    · have _ : Finite (Star v) := (isRegularVertex_iff_nonempty_star.mp hv).2
      let _ := Fintype.ofFinite (Star v)
      have hv' := h6 v hv; rw [finsum_eq_sum_of_fintype] at hv'
      have hop := map_sum (MulOpposite.opAddEquiv : A ≃+ Aᵐᵒᵖ) (fun x : Star v ↦ s x.2 * t x.2)
        Finset.univ
      rw [finsum_eq_sum_of_fintype]
      exact mop _ _ (hv'.trans (by
        simpa only [MulOpposite.opAddEquiv_apply, MulOpposite.op_mul] using hop.symm))

/-- A `Quiver.IsCuntzKriegerFamily` `(p, s, t)` in `A` induces `IsTensorCKFamily` in `Aᵐᵒᵖ`. -/
theorem IsCuntzKriegerFamily.toTensorCKFamily_op {A : Type*} [Ring A]
    {p : V → A} {s t : ∀ ⦃u w : V⦄, (u ⟶ w) → A} (hF : IsCuntzKriegerFamily p s t) :
    IsTensorCKFamily (fun v ↦ MulOpposite.op (p v))
      (fun _ _ e ↦ MulOpposite.op (s e)) (fun _ _ e ↦ MulOpposite.op (t e)) :=
  isTensorCKFamily_iff_isCuntzKriegerFamily_op.mpr (hF.map
    ({ toFun := fun a ↦ MulOpposite.op (MulOpposite.op a)
       map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl,
       map_add' := fun _ _ ↦ rfl } : A →+* (Aᵐᵒᵖ)ᵐᵒᵖ))

/-- Unital left-to-right Cuntz–Krieger tensor family when `V` is finite. -/
@[expose] def IsUnitalTensorCKFamily [Finite V] {A : Type*} [Ring A] (p : V → A)
    (s t : ∀ ⦃u w : V⦄, (u ⟶ w) → A) : Prop :=
  let _ := Fintype.ofFinite V
  IsTensorCKFamily p s t ∧ ∑ v : V, p v = 1

/-- Definitional unfolding of `IsUnitalTensorCKFamily`. -/
theorem isUnitalTensorCKFamily_def [Finite V] {A : Type*} [Ring A] (p : V → A)
    (s t : ∀ ⦃u w : V⦄, (u ⟶ w) → A) :
    IsUnitalTensorCKFamily p s t = (IsTensorCKFamily p s t ∧ ∑ᶠ v : V, p v = 1) := by
  let _ := Fintype.ofFinite V
  exact propext (and_congr_right' ⟨fun h ↦ by rwa [finsum_eq_sum_of_fintype],
    fun h ↦ by rwa [← finsum_eq_sum_of_fintype]⟩)

@[simp, grind =] theorem isUnitalTensorCKFamily_iff [Finite V] {A : Type*} [Ring A] {p : V → A}
    {s t : ∀ ⦃u w : V⦄, (u ⟶ w) → A} :
    IsUnitalTensorCKFamily p s t ↔ IsTensorCKFamily p s t ∧ ∑ᶠ v : V, p v = 1 :=
  (isUnitalTensorCKFamily_def p s t).to_iff

theorem isUnitalTensorCKFamily_iff_sum [Fintype V] {A : Type*} [Ring A] {p : V → A}
    {s t : ∀ ⦃u w : V⦄, (u ⟶ w) → A} :
    IsUnitalTensorCKFamily p s t ↔ IsTensorCKFamily p s t ∧ ∑ v : V, p v = 1 := by
  rw [isUnitalTensorCKFamily_iff, finsum_eq_sum_of_fintype]

/-- Pushforward of a unital Cuntz–Krieger tensor family along any unital ring homomorphism. -/
theorem IsUnitalTensorCKFamily.map [Finite V] {A B G : Type*} [Ring A] [Ring B] [FunLike G A B]
    [RingHomClass G A B] {p : V → A} {s t : ∀ ⦃u w : V⦄, (u ⟶ w) → A}
    (hF : IsUnitalTensorCKFamily p s t) (φ : G) :
    IsUnitalTensorCKFamily (fun v ↦ φ (p v)) (fun _ _ e ↦ φ (s e)) (fun _ _ e ↦ φ (t e)) := by
  let _ := Fintype.ofFinite V; rw [isUnitalTensorCKFamily_iff_sum] at hF ⊢
  exact ⟨hF.1.map φ, by rw [← map_sum, hF.2, map_one]⟩

/-- Opposite-ring equivalence between unital tensor and Cuntz–Krieger families. -/
theorem isUnitalTensorCKFamily_iff_isUnitalCuntzKriegerFamily_op [Finite V] {A : Type*} [Ring A]
    {p : V → A} {s t : ∀ ⦃u w : V⦄, (u ⟶ w) → A} : IsUnitalTensorCKFamily p s t ↔
      IsUnitalCuntzKriegerFamily (fun v ↦ MulOpposite.op (p v))
        (fun _ _ e ↦ MulOpposite.op (s e)) (fun _ _ e ↦ MulOpposite.op (t e)) := by
  let _ := Fintype.ofFinite V
  rw [isUnitalTensorCKFamily_iff_sum, isUnitalCuntzKriegerFamily_iff_sum,
    isTensorCKFamily_iff_isCuntzKriegerFamily_op]
  have hop := map_sum (MulOpposite.opAddEquiv : A ≃+ Aᵐᵒᵖ) p Finset.univ
  exact and_congr_right' ⟨fun h ↦ by
      simpa only [MulOpposite.opAddEquiv_apply, h, MulOpposite.op_one] using hop.symm,
    fun h ↦ MulOpposite.op_injective (by
      simpa only [MulOpposite.opAddEquiv_apply, MulOpposite.op_one] using hop.trans h)⟩

/-- A `Quiver.IsUnitalCuntzKriegerFamily` in `A` induces a unital tensor family in `Aᵐᵒᵖ`. -/
theorem IsUnitalCuntzKriegerFamily.toTensorCKFamily_op [Finite V] {A : Type*} [Ring A]
    {p : V → A} {s t : ∀ ⦃u w : V⦄, (u ⟶ w) → A} (hF : IsUnitalCuntzKriegerFamily p s t) :
    IsUnitalTensorCKFamily (fun v ↦ MulOpposite.op (p v))
      (fun _ _ e ↦ MulOpposite.op (s e)) (fun _ _ e ↦ MulOpposite.op (t e)) := by
  let _ := Fintype.ofFinite V; rw [isUnitalTensorCKFamily_iff_sum]
  have hop := (map_sum (MulOpposite.opAddEquiv : A ≃+ Aᵐᵒᵖ) p Finset.univ).symm
  exact ⟨IsCuntzKriegerFamily.toTensorCKFamily_op hF.1, by
    simpa only [MulOpposite.opAddEquiv_apply, hF.2, MulOpposite.op_one] using hop⟩

/-- A **self-adjoint Cuntz–Krieger tensor family** in a non-unital `⋆`-ring `A` satisfies
`IsTensorCKFamily p s t`, `star (p v) = p v`, and `star (s e) = t e`. -/
@[expose] def IsSelfAdjointTensorCKFamily {A : Type*} [NonUnitalRing A] [StarRing A] (p : V → A)
    (s t : ∀ ⦃u w : V⦄, (u ⟶ w) → A) : Prop :=
  IsTensorCKFamily p s t ∧ (∀ v : V, star (p v) = p v) ∧
    (∀ ⦃u w : V⦄ (e : u ⟶ w), star (s e) = t e)

theorem isSelfAdjointTensorCKFamily_def {A : Type*} [NonUnitalRing A] [StarRing A] (p : V → A)
    (s t : ∀ ⦃u w : V⦄, (u ⟶ w) → A) : IsSelfAdjointTensorCKFamily p s t = (IsTensorCKFamily p s t ∧
      (∀ v : V, star (p v) = p v) ∧ (∀ ⦃u w : V⦄ (e : u ⟶ w), star (s e) = t e)) := rfl

@[simp, grind =] theorem isSelfAdjointTensorCKFamily_iff {A : Type*} [NonUnitalRing A] [StarRing A]
    {p : V → A} {s t : ∀ ⦃u w : V⦄, (u ⟶ w) → A} : IsSelfAdjointTensorCKFamily p s t ↔
      IsTensorCKFamily p s t ∧ (∀ v : V, star (p v) = p v) ∧
        (∀ ⦃u w : V⦄ (e : u ⟶ w), star (s e) = t e) := Iff.rfl

namespace IsSelfAdjointTensorCKFamily
variable {A : Type*} [NonUnitalRing A] [StarRing A] {p : V → A} {s t : ∀ ⦃u w : V⦄, (u ⟶ w) → A}
theorem isTensorCKFamily (hF : IsSelfAdjointTensorCKFamily p s t) : IsTensorCKFamily p s t := hF.1
theorem star_vertex (hF : IsSelfAdjointTensorCKFamily p s t) (v : V) : star (p v) = p v := hF.2.1 v
theorem star_edge (hF : IsSelfAdjointTensorCKFamily p s t) {u w : V} (e : u ⟶ w) :
    star (s e) = t e := hF.2.2 e
theorem star_invEdge (hF : IsSelfAdjointTensorCKFamily p s t) {u w : V} (e : u ⟶ w) :
    star (t e) = s e := by rw [← hF.star_edge e, star_star]

/-- Pushforward of a self-adjoint Cuntz–Krieger tensor family along a `⋆`-homomorphism. -/
theorem map {B G : Type*} [NonUnitalRing B] [StarRing B] [FunLike G A B]
    [NonUnitalRingHomClass G A B] [StarHomClass G A B]
    (hF : IsSelfAdjointTensorCKFamily p s t) (φ : G) :
    IsSelfAdjointTensorCKFamily (fun v ↦ φ (p v)) (fun _ _ e ↦ φ (s e))
      (fun _ _ e ↦ φ (t e)) :=
  ⟨hF.1.map φ, fun v ↦ by rw [← map_star, hF.star_vertex],
    fun _ _ e ↦ by rw [← map_star, hF.star_edge]⟩
end IsSelfAdjointTensorCKFamily

/-- Unital self-adjoint Cuntz–Krieger tensor family when `V` is finite. -/
@[expose] def IsUnitalSelfAdjointTensorCKFamily [Finite V] {A : Type*} [Ring A]
    [StarRing A] (p : V → A) (s t : ∀ ⦃u w : V⦄, (u ⟶ w) → A) : Prop :=
  let _ := Fintype.ofFinite V
  IsSelfAdjointTensorCKFamily p s t ∧ ∑ v : V, p v = 1

/-- Definitional unfolding of `IsUnitalSelfAdjointTensorCKFamily`. -/
theorem isUnitalSelfAdjointTensorCKFamily_def [Finite V] {A : Type*} [Ring A] [StarRing A]
    (p : V → A) (s t : ∀ ⦃u w : V⦄, (u ⟶ w) → A) : IsUnitalSelfAdjointTensorCKFamily p s t =
      (IsSelfAdjointTensorCKFamily p s t ∧ ∑ᶠ v : V, p v = 1) := by
  let _ := Fintype.ofFinite V
  exact propext (and_congr_right' ⟨fun h ↦ by rwa [finsum_eq_sum_of_fintype],
    fun h ↦ by rwa [← finsum_eq_sum_of_fintype]⟩)

@[simp, grind =] theorem isUnitalSelfAdjointTensorCKFamily_iff [Finite V] {A : Type*} [Ring A]
    [StarRing A] {p : V → A} {s t : ∀ ⦃u w : V⦄, (u ⟶ w) → A} :
    IsUnitalSelfAdjointTensorCKFamily p s t ↔
      IsSelfAdjointTensorCKFamily p s t ∧ ∑ᶠ v : V, p v = 1 :=
  (isUnitalSelfAdjointTensorCKFamily_def p s t).to_iff

theorem isUnitalSelfAdjointTensorCKFamily_iff_sum [Fintype V] {A : Type*} [Ring A] [StarRing A]
    {p : V → A} {s t : ∀ ⦃u w : V⦄, (u ⟶ w) → A} : IsUnitalSelfAdjointTensorCKFamily p s t ↔
      IsSelfAdjointTensorCKFamily p s t ∧ ∑ v : V, p v = 1 := by
  rw [isUnitalSelfAdjointTensorCKFamily_iff, finsum_eq_sum_of_fintype]

/-- Pushforward of a unital self-adjoint tensor family along a unital `⋆`-ring homomorphism. -/
theorem IsUnitalSelfAdjointTensorCKFamily.map [Finite V] {A B G : Type*} [Ring A] [StarRing A]
    [Ring B] [StarRing B] [FunLike G A B] [RingHomClass G A B] [StarHomClass G A B]
    {p : V → A} {s t : ∀ ⦃u w : V⦄, (u ⟶ w) → A}
    (hF : IsUnitalSelfAdjointTensorCKFamily p s t) (φ : G) :
    IsUnitalSelfAdjointTensorCKFamily (fun v ↦ φ (p v)) (fun _ _ e ↦ φ (s e))
      (fun _ _ e ↦ φ (t e)) := by
  let _ := Fintype.ofFinite V; rw [isUnitalSelfAdjointTensorCKFamily_iff_sum] at hF ⊢
  exact ⟨hF.1.map φ, by rw [← map_sum, hF.2, map_one]⟩

end TensorCKFamily

/-! ### 2. Contracted tensor semigroup algebra and `TensorLeavittPathAlgebra` -/

section TensorLeavittIdeal

variable (F : Type w) [CommRing F] (V : Type u) [Quiver.{v} V]

/-- Defining relator set in `MonoidAlgebra F (TensorPathSemigroup V)` generating the contracted
tensor Leavitt path algebra ideal. -/
@[expose] def tensorRelators : Set (MonoidAlgebra F (TensorPathSemigroup V)) :=
  {r | (∃ c : F, r = c • MonoidAlgebra.single (0 : TensorPathSemigroup V) (1 : F)) ∨
      (∃ (c : F) (v : V), IsRegularVertex v ∧
        r = c • (MonoidAlgebra.single (TensorPathSemigroup.gen (some (.vertex v))) (1 : F) -
          ∑ᶠ x : Star v, MonoidAlgebra.single (TensorPathSemigroup.gen (some (.edge x.2)) *
            TensorPathSemigroup.gen (some (.invEdge x.2))) (1 : F)))}

theorem tensorRelators_def : tensorRelators F V =
    {r | (∃ c : F, r = c • MonoidAlgebra.single (0 : TensorPathSemigroup V) (1 : F)) ∨
        (∃ (c : F) (v : V), IsRegularVertex v ∧
          r = c • (MonoidAlgebra.single (TensorPathSemigroup.gen (some (.vertex v))) (1 : F) -
            ∑ᶠ x : Star v, MonoidAlgebra.single (TensorPathSemigroup.gen (some (.edge x.2)) *
              TensorPathSemigroup.gen (some (.invEdge x.2))) (1 : F)))} := rfl

@[simp, grind =] theorem mem_tensorRelators_iff {r : MonoidAlgebra F (TensorPathSemigroup V)} :
    r ∈ tensorRelators F V ↔
      (∃ c : F, r = c • MonoidAlgebra.single (0 : TensorPathSemigroup V) (1 : F)) ∨
      (∃ (c : F) (v : V), IsRegularVertex v ∧
        r = c • (MonoidAlgebra.single (TensorPathSemigroup.gen (some (.vertex v))) (1 : F) -
          ∑ᶠ x : Star v, MonoidAlgebra.single (TensorPathSemigroup.gen (some (.edge x.2)) *
            TensorPathSemigroup.gen (some (.invEdge x.2))) (1 : F))) := Iff.rfl

theorem tensorRelators_subset_iff {S : Set (MonoidAlgebra F (TensorPathSemigroup V))} :
    tensorRelators F V ⊆ S ↔
      (∀ c : F, c • MonoidAlgebra.single (0 : TensorPathSemigroup V) (1 : F) ∈ S) ∧
      (∀ (c : F) (v : V), IsRegularVertex v →
        c • (MonoidAlgebra.single (TensorPathSemigroup.gen (some (.vertex v))) (1 : F) -
          ∑ᶠ x : Star v, MonoidAlgebra.single (TensorPathSemigroup.gen (some (.edge x.2)) *
            TensorPathSemigroup.gen (some (.invEdge x.2))) (1 : F)) ∈ S) :=
  ⟨fun h ↦ ⟨fun c ↦ h (Or.inl ⟨c, rfl⟩), fun c v hv ↦ h (Or.inr ⟨c, v, hv, rfl⟩)⟩,
    fun ⟨h0, hreg⟩ _ h ↦ h.elim (fun ⟨c, hc⟩ ↦ hc ▸ h0 c) fun ⟨c, v, hv, hr⟩ ↦ hr ▸ hreg c v hv⟩

/-- The two-sided ideal of `MonoidAlgebra F (TensorPathSemigroup V)` generated by
`tensorRelators F V`. -/
@[expose] noncomputable def tensorIdeal : TwoSidedIdeal (MonoidAlgebra F (TensorPathSemigroup V)) :=
  TwoSidedIdeal.span (tensorRelators F V)

theorem tensorIdeal_eq_span : tensorIdeal F V = TwoSidedIdeal.span (tensorRelators F V) := rfl

variable {F V}

theorem zero_single_mem_tensorIdeal :
    MonoidAlgebra.single (0 : TensorPathSemigroup V) (1 : F) ∈ tensorIdeal F V :=
  TwoSidedIdeal.subset_span (Or.inl ⟨1, (one_smul F _).symm⟩)

theorem regularVertex_sub_mem_tensorIdeal {v : V} (hv : IsRegularVertex v) :
    MonoidAlgebra.single (TensorPathSemigroup.gen (some (.vertex v))) (1 : F) -
      ∑ᶠ x : Star v, MonoidAlgebra.single (TensorPathSemigroup.gen (some (.edge x.2)) *
        TensorPathSemigroup.gen (some (.invEdge x.2))) (1 : F) ∈ tensorIdeal F V :=
  TwoSidedIdeal.subset_span (Or.inr ⟨1, v, hv, (one_smul F _).symm⟩)

/-- `tensorIdeal F V` is closed under scalar multiplication by `F`. -/
theorem smul_mem_tensorIdeal (c : F) {x : MonoidAlgebra F (TensorPathSemigroup V)}
    (hx : x ∈ tensorIdeal F V) : c • x ∈ tensorIdeal F V := by
  induction hx using TwoSidedIdeal.span_induction with
  | mem y hy =>
    rcases (mem_tensorRelators_iff F V).mp hy with ⟨c₀, rfl⟩ | ⟨c₀, v, hv, rfl⟩
    · rw [smul_smul]; exact TwoSidedIdeal.subset_span (Or.inl ⟨c * c₀, rfl⟩)
    · rw [smul_smul]; exact TwoSidedIdeal.subset_span (Or.inr ⟨c * c₀, v, hv, rfl⟩)
  | zero => rw [smul_zero]; exact TwoSidedIdeal.zero_mem _
  | add x y _ _ ihx ihy => rw [smul_add]; exact TwoSidedIdeal.add_mem _ ihx ihy
  | neg x _ ihx => rw [smul_neg]; exact TwoSidedIdeal.neg_mem _ ihx
  | left_absorb a x _ ihx => rw [← mul_smul_comm]; exact TwoSidedIdeal.mul_mem_left _ _ _ ihx
  | right_absorb b x _ ihx => rw [← smul_mul_assoc]; exact TwoSidedIdeal.mul_mem_right _ _ _ ihx

end TensorLeavittIdeal

/-- The **tensor Leavitt path algebra** `L_F(T(\Gamma))` of an arbitrary quiver `V` over a
commutative ring `F`, constructed as `(tensorIdeal F V).ringCon.Quotient`. -/
@[expose] def TensorLeavittPathAlgebra (F : Type w) [CommRing F] (V : Type u) [Quiver.{v} V] :
    Type (max u v w) := (tensorIdeal F V).ringCon.Quotient

namespace TensorLeavittPathAlgebra

section NonUnitalAlgebra

variable (F : Type w) [CommRing F] (V : Type u) [Quiver.{v} V]

/-- Non-unital ring structure on `TensorLeavittPathAlgebra F V`. -/
noncomputable instance instNonUnitalRing : NonUnitalRing (TensorLeavittPathAlgebra F V) :=
  inferInstanceAs (NonUnitalRing (tensorIdeal F V).ringCon.Quotient)

/-- `TensorLeavittPathAlgebra F V` is inhabited by `0`. -/
noncomputable instance instInhabited : Inhabited (TensorLeavittPathAlgebra F V) := ⟨0⟩

/-- Scalar multiplication by `F` on `TensorLeavittPathAlgebra F V`. -/
noncomputable instance instSMul : SMul F (TensorLeavittPathAlgebra F V) where
  smul c x := Quotient.liftOn (s := (tensorIdeal F V).ringCon.toSetoid) x
    (fun a : MonoidAlgebra F (TensorPathSemigroup V) ↦
      (RingCon.toQuotient (c • a) : (tensorIdeal F V).ringCon.Quotient))
    fun a b (hab : (tensorIdeal F V).ringCon a b) ↦ Quotient.sound (by
      change (tensorIdeal F V).ringCon (c • a) (c • b)
      rw [(tensorIdeal F V).rel_iff] at hab ⊢; rw [← smul_sub]
      exact smul_mem_tensorIdeal c hab)

/-- `F`-module structure on `TensorLeavittPathAlgebra F V`. -/
noncomputable instance instModule : Module F (TensorLeavittPathAlgebra F V) :=
  let mkAdd : MonoidAlgebra F (TensorPathSemigroup V) →+ TensorLeavittPathAlgebra F V :=
    { toFun := fun a ↦ (RingCon.toQuotient a : (tensorIdeal F V).ringCon.Quotient)
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  Function.Surjective.module F mkAdd (fun y ↦ Quotient.inductionOn' y fun a ↦ ⟨a, rfl⟩)
    fun _ _ ↦ rfl

/-- Left scalar associativity `IsScalarTower F` on `TensorLeavittPathAlgebra F V`. -/
noncomputable instance instIsScalarTower :
    IsScalarTower F (TensorLeavittPathAlgebra F V) (TensorLeavittPathAlgebra F V) where
  smul_assoc c x y := Quotient.inductionOn₂' x y fun a b ↦
    congrArg (fun z : MonoidAlgebra F (TensorPathSemigroup V) ↦
      (RingCon.toQuotient z : (tensorIdeal F V).ringCon.Quotient)) (smul_mul_assoc c a b)

/-- Right scalar commutativity `SMulCommClass F` on `TensorLeavittPathAlgebra F V`. -/
noncomputable instance instSMulCommClass :
    SMulCommClass F (TensorLeavittPathAlgebra F V) (TensorLeavittPathAlgebra F V) where
  smul_comm c x y := Quotient.inductionOn₂' x y fun a b ↦
    congrArg (fun z : MonoidAlgebra F (TensorPathSemigroup V) ↦
      (RingCon.toQuotient z : (tensorIdeal F V).ringCon.Quotient)) (mul_smul_comm c a b).symm

/-- Canonical quotient non-unital `F`-algebra homomorphism
`MonoidAlgebra F (TensorPathSemigroup V) →ₙₐ[F] TensorLeavittPathAlgebra F V`. -/
@[expose] noncomputable def mk :
    MonoidAlgebra F (TensorPathSemigroup V) →ₙₐ[F] TensorLeavittPathAlgebra F V where
  toFun a := (RingCon.toQuotient a : (tensorIdeal F V).ringCon.Quotient)
  map_zero' := rfl; map_add' _ _ := rfl; map_mul' _ _ := rfl; map_smul' _ _ := rfl

theorem mk_def (a : MonoidAlgebra F (TensorPathSemigroup V)) :
    mk F V a = (RingCon.toQuotient a : (tensorIdeal F V).ringCon.Quotient) := rfl

theorem mk_surjective : Function.Surjective (mk F V) := fun y ↦
  Quotient.inductionOn' y fun a ↦ ⟨a, rfl⟩

@[elab_as_elim] theorem induction_on {P : TensorLeavittPathAlgebra F V → Prop}
    (x : TensorLeavittPathAlgebra F V)
    (h : ∀ a : MonoidAlgebra F (TensorPathSemigroup V), P (mk F V a)) : P x :=
  Quotient.inductionOn' x h

@[simp, grind =] theorem mk_eq_zero_iff {a : MonoidAlgebra F (TensorPathSemigroup V)} :
    mk F V a = 0 ↔ a ∈ tensorIdeal F V := by
  change (RingCon.toQuotient a : (tensorIdeal F V).ringCon.Quotient) =
      (RingCon.toQuotient 0 : (tensorIdeal F V).ringCon.Quotient) ↔ _
  rw [RingCon.eq, (tensorIdeal F V).mem_iff]

variable {V}

/-- Canonical semigroup embedding `T(\Gamma) →ₙ* TensorLeavittPathAlgebra F V`. -/
@[expose] noncomputable def ofSemigroup :
    TensorPathSemigroup V →ₙ* TensorLeavittPathAlgebra F V where
  toFun m := mk F V (MonoidAlgebra.single m 1)
  map_mul' m₁ m₂ := by
    change mk F V (MonoidAlgebra.single (m₁ * m₂) 1) =
      mk F V (MonoidAlgebra.single m₁ 1) * mk F V (MonoidAlgebra.single m₂ 1)
    rw [← map_mul, MonoidAlgebra.single_mul_single, mul_one]

theorem ofSemigroup_def (m : TensorPathSemigroup V) :
    ofSemigroup F m = mk F V (MonoidAlgebra.single m 1) := rfl

@[simp, grind =] theorem ofSemigroup_zero : ofSemigroup F (0 : TensorPathSemigroup V) = 0 := by
  rw [ofSemigroup_def, mk_eq_zero_iff]; exact zero_single_mem_tensorIdeal

@[simp, grind =] theorem mk_single (m : TensorPathSemigroup V) (c : F) :
    mk F V (MonoidAlgebra.single m c) = c • ofSemigroup F m := by
  rw [ofSemigroup_def, ← map_smul, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

/-- Canonical vertex idempotent `v` in `TensorLeavittPathAlgebra F V`. -/
@[expose] noncomputable def vertex (v : V) : TensorLeavittPathAlgebra F V :=
  ofSemigroup F (TensorPathSemigroup.gen (some (.vertex v)))

theorem vertex_def (v : V) :
    vertex F v = ofSemigroup F (TensorPathSemigroup.gen (some (.vertex v))) := rfl

/-- Canonical forward edge generator `e` in `TensorLeavittPathAlgebra F V` for `e : u ⟶ w`. -/
@[expose] noncomputable def edge ⦃u w : V⦄ (e : u ⟶ w) : TensorLeavittPathAlgebra F V :=
  ofSemigroup F (TensorPathSemigroup.gen (some (.edge e)))

theorem edge_def ⦃u w : V⦄ (e : u ⟶ w) :
    edge F e = ofSemigroup F (TensorPathSemigroup.gen (some (.edge e))) := rfl

/-- Canonical inverse edge generator `e^*` in `TensorLeavittPathAlgebra F V` for `e : u ⟶ w`. -/
@[expose] noncomputable def invEdge ⦃u w : V⦄ (e : u ⟶ w) : TensorLeavittPathAlgebra F V :=
  ofSemigroup F (TensorPathSemigroup.gen (some (.invEdge e)))

theorem invEdge_def ⦃u w : V⦄ (e : u ⟶ w) :
    invEdge F e = ofSemigroup F (TensorPathSemigroup.gen (some (.invEdge e))) := rfl

theorem ofSemigroup_gen_vertex (v : V) :
    ofSemigroup F (TensorPathSemigroup.gen (some (.vertex v))) = vertex F v := rfl
theorem ofSemigroup_gen_edge {u w : V} (e : u ⟶ w) :
    ofSemigroup F (TensorPathSemigroup.gen (some (.edge e))) = edge F e := rfl
theorem ofSemigroup_gen_invEdge {u w : V} (e : u ⟶ w) :
    ofSemigroup F (TensorPathSemigroup.gen (some (.invEdge e))) = invEdge F e := rfl

variable (V) in
/-- Canonical generators form an `IsTensorCKFamily` in `TensorLeavittPathAlgebra F V`. -/
theorem isTensorCKFamily_universal : IsTensorCKFamily (vertex F (V := V)) (edge F) (invEdge F) := by
  refine ⟨fun u ↦ ?_, fun {u w} e ↦ ⟨?_, ?_, ?_, ?_⟩, fun {u w} h ↦ ?_,
    fun {u₁ w₁ u₂ w₂} e f h ↦ ?_, fun {u w} e ↦ ?_, fun v hv ↦ ?_⟩
  · rw [vertex_def, ← map_mul, ← GraphInvSemigroup.theta_ofVertex, ← map_mul]; simp
  · rw [vertex_def, edge_def, ← map_mul, ← GraphInvSemigroup.theta_ofVertex,
      ← GraphInvSemigroup.theta_ofEdge, ← map_mul]; simp
  · rw [edge_def, vertex_def, ← map_mul, ← GraphInvSemigroup.theta_ofEdge,
      ← GraphInvSemigroup.theta_ofVertex, ← map_mul]; simp
  · rw [vertex_def, invEdge_def, ← map_mul, ← GraphInvSemigroup.theta_ofVertex,
      ← GraphInvSemigroup.theta_ofInvEdge, ← map_mul]; simp
  · rw [invEdge_def, vertex_def, ← map_mul, ← GraphInvSemigroup.theta_ofInvEdge,
      ← GraphInvSemigroup.theta_ofVertex, ← map_mul]; simp
  · rw [vertex_def, vertex_def, ← map_mul, ← GraphInvSemigroup.theta_ofVertex,
      ← GraphInvSemigroup.theta_ofVertex, ← map_mul, GraphInvSemigroup.ofVertex_mul_ofVertex_ne h,
      GraphInvSemigroup.theta_zero, ofSemigroup_zero]
  · rw [invEdge_def, edge_def, ← map_mul, ← GraphInvSemigroup.theta_ofInvEdge,
      ← GraphInvSemigroup.theta_ofEdge, ← map_mul, GraphInvSemigroup.ofInvEdge_mul_ofEdge_ne e f h,
      GraphInvSemigroup.theta_zero, ofSemigroup_zero]
  · rw [invEdge_def, edge_def, ← map_mul, ← GraphInvSemigroup.theta_ofInvEdge,
      ← GraphInvSemigroup.theta_ofEdge, ← map_mul]; simp [vertex_def]
  · have _ : Finite (Star v) := (isRegularVertex_iff_nonempty_star.mp hv).2
    let _ := Fintype.ofFinite (Star v)
    have hmem := regularVertex_sub_mem_tensorIdeal (F := F) hv
    rw [finsum_eq_sum_of_fintype, ← mk_eq_zero_iff, map_sub, sub_eq_zero, map_sum] at hmem
    rw [finsum_eq_sum_of_fintype, vertex_def, ofSemigroup_def, hmem]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [edge_def, invEdge_def, ofSemigroup_def, ofSemigroup_def, ← map_mul,
        MonoidAlgebra.single_mul_single, mul_one]

@[simp, grind =] theorem vertex_mul_self (v : V) : vertex F v * vertex F v = vertex F v :=
  (isTensorCKFamily_universal F V).vertex_mul_self v
@[simp, grind =] theorem vertex_mul_edge {u w : V} (e : u ⟶ w) :
    vertex F u * edge F e = edge F e := (isTensorCKFamily_universal F V).vertex_mul_edge e
@[simp, grind =] theorem edge_mul_vertex {u w : V} (e : u ⟶ w) :
    edge F e * vertex F w = edge F e := (isTensorCKFamily_universal F V).edge_mul_vertex e
@[simp, grind =] theorem vertex_mul_invEdge {u w : V} (e : u ⟶ w) :
    vertex F w * invEdge F e = invEdge F e := (isTensorCKFamily_universal F V).vertex_mul_invEdge e
@[simp, grind =] theorem invEdge_mul_vertex {u w : V} (e : u ⟶ w) :
    invEdge F e * vertex F u = invEdge F e := (isTensorCKFamily_universal F V).invEdge_mul_vertex e
@[simp, grind =] theorem vertex_mul_of_ne {u w : V} (h : u ≠ w) :
    vertex F u * vertex F w = 0 := (isTensorCKFamily_universal F V).vertex_mul_of_ne h
theorem invEdge_mul_edge_of_ne {u₁ w₁ u₂ w₂ : V} (e : u₁ ⟶ w₁) (f : u₂ ⟶ w₂)
    (h : (⟨u₁, w₁, e⟩ : Σ a b, a ⟶ b) ≠ ⟨u₂, w₂, f⟩) : invEdge F e * edge F f = 0 :=
  (isTensorCKFamily_universal F V).invEdge_mul_edge_of_ne e f h
@[simp, grind =] theorem invEdge_mul_edge_self {u w : V} (e : u ⟶ w) :
    invEdge F e * edge F e = vertex F w := (isTensorCKFamily_universal F V).invEdge_mul_edge_self e
theorem vertex_eq_finsum_star {v : V} (hv : IsRegularVertex v) :
    vertex F v = ∑ᶠ x : Star v, edge F x.2 * invEdge F x.2 :=
  (isTensorCKFamily_universal F V).vertex_eq_finsum_star hv

private theorem map_ofPath_eq {A : Type*} [NonUnitalSemiring A] [Module F A]
    {φ ψ : TensorLeavittPathAlgebra F V →ₙₐ[F] A} (hv : ∀ v : V, φ (vertex F v) = ψ (vertex F v))
    (hs : ∀ ⦃u w : V⦄ (e : u ⟶ w), φ (edge F e) = ψ (edge F e)) {a b : V} (p : Path a b) :
    φ (ofSemigroup F (GraphInvSemigroup.theta V (GraphInvSemigroup.ofPath p))) =
      ψ (ofSemigroup F (GraphInvSemigroup.theta V (GraphInvSemigroup.ofPath p))) := by
  induction p with
  | nil => rw [GraphInvSemigroup.ofPath_nil, GraphInvSemigroup.theta_ofVertex,
      ofSemigroup_gen_vertex]; exact hv a
  | cons _ _ ih => rw [GraphInvSemigroup.ofPath_cons, map_mul, map_mul,
      GraphInvSemigroup.theta_ofEdge, ofSemigroup_gen_edge, map_mul, map_mul, ih, hs _]

private theorem map_ofInvPath_eq {A : Type*} [NonUnitalSemiring A] [Module F A]
    {φ ψ : TensorLeavittPathAlgebra F V →ₙₐ[F] A} (hv : ∀ v : V, φ (vertex F v) = ψ (vertex F v))
    (ht : ∀ ⦃u w : V⦄ (e : u ⟶ w), φ (invEdge F e) = ψ (invEdge F e)) {a b : V} (p : Path a b) :
    φ (ofSemigroup F (GraphInvSemigroup.theta V (GraphInvSemigroup.ofInvPath p))) =
      ψ (ofSemigroup F (GraphInvSemigroup.theta V (GraphInvSemigroup.ofInvPath p))) := by
  induction p with
  | nil => rw [GraphInvSemigroup.ofInvPath_nil, GraphInvSemigroup.theta_ofVertex,
      ofSemigroup_gen_vertex]; exact hv a
  | cons _ _ ih => rw [GraphInvSemigroup.ofInvPath_cons, map_mul, map_mul,
      GraphInvSemigroup.theta_ofInvEdge, ofSemigroup_gen_invEdge, map_mul, map_mul, ih, ht _]

variable {F} in
/-- Two non-unital `F`-algebra homomorphisms out of `TensorLeavittPathAlgebra F V` agree iff they
agree on all vertex, forward edge, and inverse edge generators. -/
@[ext] theorem hom_ext {A : Type*} [NonUnitalSemiring A] [Module F A]
    {φ ψ : TensorLeavittPathAlgebra F V →ₙₐ[F] A}
    (hv : ∀ v : V, φ (vertex F v) = ψ (vertex F v))
    (hs : ∀ ⦃u w : V⦄ (e : u ⟶ w), φ (edge F e) = ψ (edge F e))
    (ht : ∀ ⦃u w : V⦄ (e : u ⟶ w), φ (invEdge F e) = ψ (invEdge F e)) : φ = ψ := by
  have hcomp : φ.comp (mk F V) = ψ.comp (mk F V) := by
    apply MonoidAlgebra.nonUnitalAlgHom_ext F; intro m
    change φ (ofSemigroup F m) = ψ (ofSemigroup F m)
    cases m with
    | empty => rw [TensorPathSemigroup.empty_eq_zero, ofSemigroup_zero, map_zero, map_zero]
    | @pair _ _ _ p q =>
      have hpair : TensorPathSemigroup.pair p q =
          GraphInvSemigroup.theta V (GraphInvSemigroup.ofPath p) *
            GraphInvSemigroup.theta V (GraphInvSemigroup.ofInvPath q) := by
        rw [← map_mul, ← GraphInvSemigroup.theta_symm_pair p q, MulEquiv.apply_symm_apply]
      rw [hpair, map_mul, map_mul, map_mul, map_ofPath_eq F hv hs p, map_ofInvPath_eq F hv ht q]
  refine NonUnitalAlgHom.ext fun x ↦ ?_
  obtain ⟨a, rfl⟩ := mk_surjective F V x; exact DFunLike.congr_fun hcomp a

section UniversalNonUnital

variable {A : Type*} [NonUnitalRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
  (p : V → A) (s t : ∀ ⦃u w : V⦄, (u ⟶ w) → A) (hF : IsTensorCKFamily p s t)

/-- **Non-unital universal property of `TensorLeavittPathAlgebra F V`**: any `IsTensorCKFamily`
`(p, s, t)` in a non-unital `F`-algebra `A` lifts uniquely to
`TensorLeavittPathAlgebra F V →ₙₐ[F] A`. -/
noncomputable def liftNonUnital : TensorLeavittPathAlgebra F V →ₙₐ[F] A :=
  let f : NetworkTensor V → A | .vertex v => p v | .edge e => s e | .invEdge e => t e
  let hI1l : ∀ x : NetworkTensor V, f (.vertex x.cov) * f x = f x := fun x ↦ by cases x with
    | vertex v => exact hF.vertex_mul_self v | edge e => exact hF.vertex_mul_edge e
    | invEdge e => exact hF.vertex_mul_invEdge e
  let hI1r : ∀ x : NetworkTensor V, f x * f (.vertex x.contra) = f x := fun x ↦ by cases x with
    | vertex v => exact hF.vertex_mul_self v | edge e => exact hF.edge_mul_vertex e
    | invEdge e => exact hF.invEdge_mul_vertex e
  let φ_S : TensorPathSemigroup V →ₙ* A :=
    (GraphInvSemigroup.liftHom f zero_mul mul_zero hI1l hI1r (fun h ↦ hF.vertex_mul_of_ne h)
      (fun e f' h ↦ hF.invEdge_mul_edge_of_ne e f' h)
      (fun e ↦ hF.invEdge_mul_edge_self e)).comp (GraphInvSemigroup.theta V).symm.toMulHom
  let φ : MonoidAlgebra F (TensorPathSemigroup V) →ₙₐ[F] A := MonoidAlgebra.liftMagma F φ_S
  have hsingle : ∀ m : TensorPathSemigroup V, φ (MonoidAlgebra.single m 1) = φ_S m := fun m ↦ by
    simp [φ]
  have hker : tensorIdeal F V ≤ TwoSidedIdeal.ker φ := by
    rw [tensorIdeal_eq_span, TwoSidedIdeal.span_le, tensorRelators_subset_iff]
    refine ⟨fun c ↦ ?_, fun c v hv ↦ ?_⟩
    · rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker, map_smul, hsingle]
      have h0 : φ_S 0 = 0 := by simp [φ_S]
      rw [h0, smul_zero]
    · rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker, map_smul, map_sub]
      have _ : Finite (Star v) := (isRegularVertex_iff_nonempty_star.mp hv).2
      let _ := Fintype.ofFinite (Star v)
      rw [finsum_eq_sum_of_fintype, map_sum, hsingle]
      have hv0 : φ_S (TensorPathSemigroup.gen (some (.vertex v))) = p v := by simp [φ_S, f]
      have hsum : (∑ x : Star v, φ (MonoidAlgebra.single (TensorPathSemigroup.gen
          (some (.edge x.2)) * TensorPathSemigroup.gen (some (.invEdge x.2))) 1)) =
          ∑ x : Star v, s x.2 * t x.2 := Finset.sum_congr rfl fun x _ ↦ by
        rw [hsingle]; simp [φ_S, f]
      rw [hv0, hsum, hF.vertex_eq_sum_star hv, sub_self, smul_zero]
  { toFun := fun x ↦ Quotient.liftOn (s := (tensorIdeal F V).ringCon.toSetoid) x φ
      fun a b (hab : (tensorIdeal F V).ringCon a b) ↦ sub_eq_zero.mp
        ((map_sub φ a b).symm.trans (hker ((tensorIdeal F V).rel_iff a b |>.mp hab)))
    map_zero' := map_zero φ, map_add' := fun x y ↦ Quotient.inductionOn₂' x y (map_add φ),
    map_mul' := fun x y ↦ Quotient.inductionOn₂' x y (map_mul φ),
    map_smul' := fun c x ↦ Quotient.inductionOn' x (map_smul φ c) }

@[simp, grind =] theorem liftNonUnital_vertex (v : V) :
    liftNonUnital F p s t hF (vertex F v) = p v := by
  change (MonoidAlgebra.liftMagma F _) (MonoidAlgebra.single _ 1) = p v; simp

@[simp, grind =] theorem liftNonUnital_edge {u w : V} (e : u ⟶ w) :
    liftNonUnital F p s t hF (edge F e) = s e := by
  change (MonoidAlgebra.liftMagma F _) (MonoidAlgebra.single _ 1) = s e; simp

@[simp, grind =] theorem liftNonUnital_invEdge {u w : V} (e : u ⟶ w) :
    liftNonUnital F p s t hF (invEdge F e) = t e := by
  change (MonoidAlgebra.liftMagma F _) (MonoidAlgebra.single _ 1) = t e; simp

/-- Uniqueness of `liftNonUnital`. -/
theorem liftNonUnital_unique (φ : TensorLeavittPathAlgebra F V →ₙₐ[F] A)
    (hv : ∀ v : V, φ (vertex F v) = p v) (hs : ∀ ⦃u w : V⦄ (e : u ⟶ w), φ (edge F e) = s e)
    (ht : ∀ ⦃u w : V⦄ (e : u ⟶ w), φ (invEdge F e) = t e) : φ = liftNonUnital F p s t hF :=
  hom_ext (fun v ↦ by simp [hv v]) (fun _ _ e ↦ by simp [hs e]) (fun _ _ e ↦ by simp [ht e])

end UniversalNonUnital

variable (V) in
/-- **Non-unital universal equivalence of `TensorLeavittPathAlgebra F V`**. -/
noncomputable def nonUnitalAlgHomEquiv (A : Type w') [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] : (TensorLeavittPathAlgebra F V →ₙₐ[F] A) ≃
      {G : (V → A) × (∀ ⦃u w : V⦄, (u ⟶ w) → A) × (∀ ⦃u w : V⦄, (u ⟶ w) → A) //
        IsTensorCKFamily G.1 G.2.1 G.2.2} where
  toFun φ := ⟨(fun v ↦ φ (vertex F v), fun _ _ e ↦ φ (edge F e), fun _ _ e ↦ φ (invEdge F e)),
    (isTensorCKFamily_universal F V).map φ⟩
  invFun G := liftNonUnital F G.1.1 G.1.2.1 G.1.2.2 G.2
  left_inv φ := hom_ext (fun v ↦ by simp) (fun _ _ e ↦ by simp) (fun _ _ e ↦ by simp)
  right_inv G := Subtype.ext <| Prod.ext (funext fun v ↦ liftNonUnital_vertex F _ _ _ G.2 v) <|
    Prod.ext (funext fun _ ↦ funext fun _ ↦ funext fun e ↦ liftNonUnital_edge F _ _ _ G.2 e)
      (funext fun _ ↦ funext fun _ ↦ funext fun e ↦ liftNonUnital_invEdge F _ _ _ G.2 e)

end NonUnitalAlgebra

/-! #### Unital structure when `[Finite V]` and equivalence with `Quiver.LeavittPathAlgebra` -/

section UnitalAlgebra

variable (F : Type w) [CommRing F] (V : Type u) [Quiver.{v} V]

section
variable [Finite V]

/-- Unital ring structure on `TensorLeavittPathAlgebra F V` when `V` is finite, with identity
`∑ v : V, vertex F v`. -/
noncomputable instance instRing : Ring (TensorLeavittPathAlgebra F V) :=
  let _ := Fintype.ofFinite V
  let e : TensorLeavittPathAlgebra F V := ∑ v : V, vertex F v
  have hl : ∀ m : TensorPathSemigroup V, e * ofSemigroup F m = ofSemigroup F m := fun m ↦ by
    cases m with
    | empty => simp [TensorPathSemigroup.empty_eq_zero]
    | @pair u _ _ p q =>
      rw [Finset.sum_mul, Finset.sum_eq_single u]
      · rw [vertex_def, ← map_mul, TensorPathSemigroup.gen_vertex,
          TensorPathSemigroup.pair_mul_pair_of_comp (.nil : Path u u) .nil p q p
            (Path.nil_comp p), Path.nil_comp]
      · exact fun v _ hvu ↦ by rw [vertex_def, ← map_mul, TensorPathSemigroup.gen_vertex,
          TensorPathSemigroup.pair_mul_pair_eq_zero (.nil : Path v v) .nil p q
            (fun hp ↦ hvu (TensorPathSemigroup.totalPath_isPrefix_iff.mp hp).1)
            (fun hp ↦ hvu (TensorPathSemigroup.totalPath_isPrefix_iff.mp hp).1.symm),
          ofSemigroup_zero]
      · exact fun hu ↦ absurd (Finset.mem_univ u) hu
  have hr : ∀ m : TensorPathSemigroup V, ofSemigroup F m * e = ofSemigroup F m := fun m ↦ by
    cases m with
    | empty => simp [TensorPathSemigroup.empty_eq_zero]
    | @pair _ w _ p q =>
      rw [Finset.mul_sum, Finset.sum_eq_single w]
      · rw [vertex_def, ← map_mul, TensorPathSemigroup.gen_vertex,
          TensorPathSemigroup.pair_mul_pair_of_comp' p q (.nil : Path w w) .nil q
            (Path.nil_comp q), Path.nil_comp]
      · exact fun v _ hvw ↦ by rw [vertex_def, ← map_mul, TensorPathSemigroup.gen_vertex,
          TensorPathSemigroup.pair_mul_pair_eq_zero p q (.nil : Path v v) .nil
            (fun hp ↦ hvw (TensorPathSemigroup.totalPath_isPrefix_iff.mp hp).1.symm)
            (fun hp ↦ hvw (TensorPathSemigroup.totalPath_isPrefix_iff.mp hp).1),
          ofSemigroup_zero]
      · exact fun hw ↦ absurd (Finset.mem_univ w) hw
  { __ := instNonUnitalRing F V, one := e
    one_mul := fun x ↦ by induction x using induction_on with
      | h a => induction a using MonoidAlgebra.induction_linear with
        | zero => simp | add _ _ iha ihb => rw [map_add, mul_add, iha, ihb]
        | single m c => rw [mk_single, mul_smul_comm]; exact congrArg (c • ·) (hl m)
    mul_one := fun x ↦ by induction x using induction_on with
      | h a => induction a using MonoidAlgebra.induction_linear with
        | zero => simp | add _ _ iha ihb => rw [map_add, add_mul, iha, ihb]
        | single m c => rw [mk_single, smul_mul_assoc]; exact congrArg (c • ·) (hr m) }

/-- `F`-algebra structure on `TensorLeavittPathAlgebra F V` when `V` is finite. -/
noncomputable instance instAlgebra : Algebra F (TensorLeavittPathAlgebra F V) :=
  Algebra.ofModule smul_mul_assoc mul_smul_comm

end

/-- The identity in `TensorLeavittPathAlgebra F V` (`[Fintype V]`) equals `∑ v, vertex F v`. -/
theorem one_def [Fintype V] : (1 : TensorLeavittPathAlgebra F V) = ∑ v : V, vertex F v := by
  have h : Fintype.ofFinite V = ‹Fintype V› := Subsingleton.elim _ _
  change (@Finset.univ V (Fintype.ofFinite V)).sum (vertex F) =
    (@Finset.univ V ‹Fintype V›).sum (vertex F)
  rw [h]

variable [Finite V]

/-- In `TensorLeavittPathAlgebra F V` (`[Finite V]`), the vertex idempotents sum to `1`. -/
theorem finsum_vertex_eq_one : ∑ᶠ v : V, vertex F v = 1 := by
  let _ := Fintype.ofFinite V; rw [finsum_eq_sum_of_fintype, one_def]

/-- The canonical generators form a unital `IsUnitalTensorCKFamily`. -/
theorem isUnitalTensorCKFamily_universal :
    IsUnitalTensorCKFamily (vertex F (V := V)) (edge F) (invEdge F) :=
  isUnitalTensorCKFamily_iff.mpr ⟨isTensorCKFamily_universal F V, finsum_vertex_eq_one F V⟩

variable {F V}

/-- Two unital `F`-algebra homomorphisms out of `TensorLeavittPathAlgebra F V` agree iff they
agree on all vertex, forward edge, and inverse edge generators. -/
@[ext high] theorem algHom_ext {A : Type*} [Semiring A] [Algebra F A]
    {φ ψ : TensorLeavittPathAlgebra F V →ₐ[F] A}
    (hv : ∀ v : V, φ (vertex F v) = ψ (vertex F v))
    (hs : ∀ ⦃u w : V⦄ (e : u ⟶ w), φ (edge F e) = ψ (edge F e))
    (ht : ∀ ⦃u w : V⦄ (e : u ⟶ w), φ (invEdge F e) = ψ (invEdge F e)) : φ = ψ :=
  AlgHom.ext fun x ↦ DFunLike.congr_fun
    (hom_ext (φ := φ.toNonUnitalAlgHom) (ψ := ψ.toNonUnitalAlgHom) hv hs ht) x

variable (F)

/-- **Unital universal property of `TensorLeavittPathAlgebra F V`**. -/
noncomputable def liftAlgHom {A : Type*} [Ring A] [Algebra F A]
    (p : V → A) (s t : ∀ ⦃u w : V⦄, (u ⟶ w) → A) (hF : IsUnitalTensorCKFamily p s t) :
    TensorLeavittPathAlgebra F V →ₐ[F] A :=
  let φ := liftNonUnital F p s t hF.1
  have h1 : φ 1 = 1 := by
    let _ := Fintype.ofFinite V; rw [isUnitalTensorCKFamily_iff_sum] at hF
    rw [one_def, map_sum]; simpa only [φ, liftNonUnital_vertex] using hF.2
  { φ with
    map_one' := h1, commutes' := fun c ↦ by
      change φ (algebraMap F (TensorLeavittPathAlgebra F V) c) = algebraMap F A c
      rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, Algebra.algebraMap_eq_smul_one] }

@[simp, grind =] theorem liftAlgHom_vertex {A : Type*} [Ring A] [Algebra F A]
    (p : V → A) (s t : ∀ ⦃u w : V⦄, (u ⟶ w) → A) (hF : IsUnitalTensorCKFamily p s t) (v : V) :
    liftAlgHom F p s t hF (vertex F v) = p v := liftNonUnital_vertex F p s t hF.1 v

@[simp, grind =] theorem liftAlgHom_edge {A : Type*} [Ring A] [Algebra F A]
    (p : V → A) (s t : ∀ ⦃u w : V⦄, (u ⟶ w) → A) (hF : IsUnitalTensorCKFamily p s t)
    {u w : V} (e : u ⟶ w) : liftAlgHom F p s t hF (edge F e) = s e :=
  liftNonUnital_edge F p s t hF.1 e

@[simp, grind =] theorem liftAlgHom_invEdge {A : Type*} [Ring A] [Algebra F A]
    (p : V → A) (s t : ∀ ⦃u w : V⦄, (u ⟶ w) → A) (hF : IsUnitalTensorCKFamily p s t)
    {u w : V} (e : u ⟶ w) : liftAlgHom F p s t hF (invEdge F e) = t e :=
  liftNonUnital_invEdge F p s t hF.1 e

variable (V) in
/-- **Unital universal equivalence of `TensorLeavittPathAlgebra F V`**. -/
noncomputable def algHomEquiv (A : Type w') [Ring A] [Algebra F A] :
    (TensorLeavittPathAlgebra F V →ₐ[F] A) ≃
      {G : (V → A) × (∀ ⦃u w : V⦄, (u ⟶ w) → A) × (∀ ⦃u w : V⦄, (u ⟶ w) → A) //
        IsUnitalTensorCKFamily G.1 G.2.1 G.2.2} where
  toFun φ := ⟨(fun v ↦ φ (vertex F v), fun _ _ e ↦ φ (edge F e), fun _ _ e ↦ φ (invEdge F e)),
    (isUnitalTensorCKFamily_universal F V).map φ⟩
  invFun G := liftAlgHom F G.1.1 G.1.2.1 G.1.2.2 G.2
  left_inv φ := algHom_ext (fun v ↦ by simp) (fun _ _ e ↦ by simp) (fun _ _ e ↦ by simp)
  right_inv G := Subtype.ext <| Prod.ext (funext fun v ↦ liftAlgHom_vertex F _ _ _ G.2 v) <|
    Prod.ext (funext fun _ ↦ funext fun _ ↦ funext fun e ↦ liftAlgHom_edge F _ _ _ G.2 e)
      (funext fun _ ↦ funext fun _ ↦ funext fun e ↦ liftAlgHom_invEdge F _ _ _ G.2 e)

variable (V) in
/-- Explicit `F`-algebra isomorphism
`TensorLeavittPathAlgebra F V ≃ₐ[F] (Quiver.LeavittPathAlgebra F V)ᵐᵒᵖ`. -/
noncomputable def tensorLeavittEquivOp :
    TensorLeavittPathAlgebra F V ≃ₐ[F] (Quiver.LeavittPathAlgebra F V)ᵐᵒᵖ :=
  let toOp := liftAlgHom F (fun v ↦ MulOpposite.op (Quiver.LeavittPathAlgebra.vertex F v))
    (fun _ _ e ↦ MulOpposite.op (Quiver.LeavittPathAlgebra.arrow F e))
    (fun _ _ e ↦ MulOpposite.op (Quiver.LeavittPathAlgebra.ghostArrow F e))
    (IsUnitalCuntzKriegerFamily.toTensorCKFamily_op
      (Quiver.LeavittPathAlgebra.isUnitalCuntzKriegerFamily_universal F V))
  let backBase := Quiver.LeavittPathAlgebra.liftAlgHom F
    (fun v ↦ MulOpposite.op (vertex F v)) (fun _ _ e ↦ MulOpposite.op (edge F e))
    (fun _ _ e ↦ MulOpposite.op (invEdge F e))
    (isUnitalTensorCKFamily_iff_isUnitalCuntzKriegerFamily_op.mp
      (isUnitalTensorCKFamily_universal F V))
  let fromOp : (Quiver.LeavittPathAlgebra F V)ᵐᵒᵖ →ₐ[F] TensorLeavittPathAlgebra F V :=
    { toFun := fun y ↦ (backBase y.unop).unop
      map_one' := by simp, map_mul' := fun _ _ ↦ by simp only [MulOpposite.unop_mul, map_mul],
      map_zero' := by simp, map_add' := fun _ _ ↦ by simp,
      commutes' := fun c ↦ by
        change (backBase (algebraMap F (Quiver.LeavittPathAlgebra F V) c)).unop =
          algebraMap F (TensorLeavittPathAlgebra F V) c
        rw [AlgHom.commutes, MulOpposite.algebraMap_apply, MulOpposite.unop_op] }
  AlgEquiv.ofAlgHom toOp fromOp
    (AlgHom.ext fun y ↦ MulOpposite.unop_injective (by
      let rt : Quiver.LeavittPathAlgebra F V →ₐ[F] Quiver.LeavittPathAlgebra F V :=
        { toFun := fun x ↦ (toOp (fromOp (MulOpposite.op x))).unop
          map_one' := by simp [fromOp], map_zero' := by simp [fromOp],
          map_add' := fun _ _ ↦ by simp [fromOp],
          map_mul' := fun _ _ ↦ by simp only [MulOpposite.op_mul, map_mul, MulOpposite.unop_mul],
          commutes' := fun c ↦ by
            rw [← MulOpposite.algebraMap_apply, AlgHom.commutes, AlgHom.commutes,
              MulOpposite.algebraMap_apply, MulOpposite.unop_op] }
      have hrt : rt = AlgHom.id F (Quiver.LeavittPathAlgebra F V) := by
        apply Quiver.LeavittPathAlgebra.algHom_ext
        · intro v; change (toOp (backBase (Quiver.LeavittPathAlgebra.vertex F v)).unop).unop = _
          simp only [backBase, toOp, Quiver.LeavittPathAlgebra.liftAlgHom_vertex,
            MulOpposite.unop_op, liftAlgHom_vertex]; rfl
        · intro _ _ e; change (toOp (backBase (Quiver.LeavittPathAlgebra.arrow F e)).unop).unop = _
          simp only [backBase, toOp, Quiver.LeavittPathAlgebra.liftAlgHom_arrow,
            MulOpposite.unop_op, liftAlgHom_edge]; rfl
        · intro _ _ e
          change (toOp (backBase (Quiver.LeavittPathAlgebra.ghostArrow F e)).unop).unop = _
          simp only [backBase, toOp, Quiver.LeavittPathAlgebra.liftAlgHom_ghostArrow,
            MulOpposite.unop_op, liftAlgHom_invEdge]; rfl
      have hy := DFunLike.congr_fun hrt y.unop
      change (toOp (fromOp (MulOpposite.op y.unop))).unop = y.unop at hy
      rw [MulOpposite.op_unop] at hy; exact hy))
    (algHom_ext
      (fun v ↦ by change (backBase (toOp (vertex F v)).unop).unop = vertex F v
                  simp only [toOp, backBase, liftAlgHom_vertex, MulOpposite.unop_op,
                    Quiver.LeavittPathAlgebra.liftAlgHom_vertex])
      (fun _ _ e ↦ by change (backBase (toOp (edge F e)).unop).unop = edge F e
                      simp only [toOp, backBase, liftAlgHom_edge, MulOpposite.unop_op,
                        Quiver.LeavittPathAlgebra.liftAlgHom_arrow])
      (fun _ _ e ↦ by change (backBase (toOp (invEdge F e)).unop).unop = invEdge F e
                      simp only [toOp, backBase, liftAlgHom_invEdge, MulOpposite.unop_op,
                        Quiver.LeavittPathAlgebra.liftAlgHom_ghostArrow]))

@[simp, grind =] theorem tensorLeavittEquivOp_vertex (v : V) : tensorLeavittEquivOp F V
    (vertex F v) = MulOpposite.op (Quiver.LeavittPathAlgebra.vertex F v) :=
  liftAlgHom_vertex F _ _ _ (IsUnitalCuntzKriegerFamily.toTensorCKFamily_op
    (Quiver.LeavittPathAlgebra.isUnitalCuntzKriegerFamily_universal F V)) v

@[simp, grind =] theorem tensorLeavittEquivOp_edge {u w : V} (e : u ⟶ w) : tensorLeavittEquivOp F V
    (edge F e) = MulOpposite.op (Quiver.LeavittPathAlgebra.arrow F e) :=
  liftAlgHom_edge F _ _ _ (IsUnitalCuntzKriegerFamily.toTensorCKFamily_op
    (Quiver.LeavittPathAlgebra.isUnitalCuntzKriegerFamily_universal F V)) e

@[simp, grind =] theorem tensorLeavittEquivOp_invEdge {u w : V} (e : u ⟶ w) : tensorLeavittEquivOp F
    V (invEdge F e) = MulOpposite.op (Quiver.LeavittPathAlgebra.ghostArrow F e) :=
  liftAlgHom_invEdge F _ _ _ (IsUnitalCuntzKriegerFamily.toTensorCKFamily_op
    (Quiver.LeavittPathAlgebra.isUnitalCuntzKriegerFamily_universal F V)) e

@[simp, grind =] theorem tensorLeavittEquivOp_symm_vertex (v : V) : (tensorLeavittEquivOp F V).symm
    (MulOpposite.op (Quiver.LeavittPathAlgebra.vertex F v)) = vertex F v :=
  (tensorLeavittEquivOp F V).symm_apply_eq.mpr (tensorLeavittEquivOp_vertex F v).symm

@[simp, grind =] theorem tensorLeavittEquivOp_symm_arrow {u w : V} (e : u ⟶ w) :
    (tensorLeavittEquivOp F V).symm (MulOpposite.op (Quiver.LeavittPathAlgebra.arrow F e)) =
      edge F e := (tensorLeavittEquivOp F V).symm_apply_eq.mpr (tensorLeavittEquivOp_edge F e).symm

@[simp, grind =] theorem tensorLeavittEquivOp_symm_ghostArrow {u w : V} (e : u ⟶ w) :
    (tensorLeavittEquivOp F V).symm (MulOpposite.op (Quiver.LeavittPathAlgebra.ghostArrow F e)) =
      invEdge F e :=
  (tensorLeavittEquivOp F V).symm_apply_eq.mpr (tensorLeavittEquivOp_invEdge F e).symm

end UnitalAlgebra

end TensorLeavittPathAlgebra

end Papers.arxiv_2203_06674
