module

/- Source paper attribution (adapted work):
Marat Nasrutdinov and Serge Tronin, "RSA cryptosystem for rings with commuting ideals",
arXiv:2206.14775 (v1, 2022-06-29), https://arxiv.org/abs/2206.14775 (DOI:
10.1134/S1995080222150227). Copyright (c) 2022 Marat Nasrutdinov and Serge Tronin.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
no endorsement by the original authors or licensors is implied.
See README.md. -/

public import PaperLib.Algebra.WeightedGraphAlgebra.Basic
public import PaperLib.RingTheory.TwoSidedIdeal.Commuting

import PaperLib.Algebra.WeightedGraphAlgebra.IdealLattice

/-!
# Finite-Support Reduction for Commuting Ideals in Arbitrary Leavitt Path Algebras

This auxiliary module extends `Quiver.RowFiniteLeavittPathAlgebra.twoSidedIdeal_mul_comm` (proved in
`PaperLib.Algebra.WeightedGraphAlgebra.IdealLattice` for row-finite quivers) to arbitrary directed
graphs `V` over any field `k`, supporting Section 2 Example 3 of Marat Nasrutdinov and Serge Tronin,
*RSA cryptosystem for rings with commuting ideals* (`arXiv:2206.14775v1`).

## Proof strategy

Given arbitrary elements `a ∈ A` and `b ∈ B` in two-sided ideals `A, B` of
`RowFiniteLeavittPathAlgebra k V`:
1. Express `a` and `b` using finitely many vertex idempotents `V₀` and arrows `E₀`.
2. Form a finite, row-finite truncated quiver `TruncVertex V₀ E₀` with sink satellites for
   vertices in `V₀` that are not fully emitting all their `V`-arrows inside `E₀`.
3. Lift `RowFiniteLeavittPathAlgebra k (TruncVertex V₀ E₀)` into
   `Matrix (Fin 2) (Fin 2) (RowFiniteLeavittPathAlgebra k V)` via the orthogonal projections
   `qProj k E₀ u = vertex u - ∑ e ∈ E₀(u), e e*`.
4. Restrict the `(0, 0)`-entry map to the idempotent corner `eF.Corner` (`eF = ∑_{u ∈ V₀} u`),
   which is a CI-ring because `RowFiniteLeavittPathAlgebra k (TruncVertex V₀ E₀)` is unital and
   row-finite, and pull back `a * b ∈ B * A` along the corner homomorphism.
-/

public section

namespace Papers.arxiv_2206_14775

open Quiver Ring

/-! ### 1. Unital ring structure on finite-vertex unweighted Leavitt path algebras -/

section FiniteVertexRing

private noncomputable def approxRowFiniteOne (k : Type*) [CommRing k] (V : Type*) [Quiver V]
    [Fintype V] : RowFiniteLeavittPathAlgebra k V :=
  RowFiniteLeavittPathAlgebra.finsetVertexSum Finset.univ

private lemma approxRowFiniteOne_mul_finsetVertexSum {k : Type*} [CommRing k] {V : Type*}
    [Quiver V] [Fintype V] (F : Finset V) :
    approxRowFiniteOne k V * RowFiniteLeavittPathAlgebra.finsetVertexSum F =
      RowFiniteLeavittPathAlgebra.finsetVertexSum F := by
  rw [approxRowFiniteOne, RowFiniteLeavittPathAlgebra.finsetVertexSum_def, Finset.sum_mul,
    RowFiniteLeavittPathAlgebra.finsetVertexSum_def,
    ← Finset.sum_subset (Finset.subset_univ F)]
  · refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single u]
    · exact RowFiniteLeavittPathAlgebra.vertex_mul_self u
    · intro v _ hvu
      exact RowFiniteLeavittPathAlgebra.vertex_mul_vertex_of_ne hvu.symm
    · intro hnot
      exact False.elim (hnot hu)
  · intro u _ huF
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    exact RowFiniteLeavittPathAlgebra.vertex_mul_vertex_of_ne (fun huv ↦ huF (huv ▸ hv))

private lemma finsetVertexSum_mul_approxRowFiniteOne {k : Type*} [CommRing k] {V : Type*}
    [Quiver V] [Fintype V] (F : Finset V) :
    RowFiniteLeavittPathAlgebra.finsetVertexSum F * approxRowFiniteOne k V =
      RowFiniteLeavittPathAlgebra.finsetVertexSum F := by
  rw [approxRowFiniteOne, RowFiniteLeavittPathAlgebra.finsetVertexSum_def, Finset.sum_mul,
    RowFiniteLeavittPathAlgebra.finsetVertexSum_def]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_eq_single u]
  · exact RowFiniteLeavittPathAlgebra.vertex_mul_self u
  · intro v _ hvu
    exact RowFiniteLeavittPathAlgebra.vertex_mul_vertex_of_ne hvu.symm
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ u))

private lemma approxRowFiniteOne_mul {k : Type*} [CommRing k] {V : Type*} [Quiver V] [Fintype V]
    (x : RowFiniteLeavittPathAlgebra k V) : approxRowFiniteOne k V * x = x := by
  obtain ⟨F, hFx, _⟩ :=
    RowFiniteLeavittPathAlgebra.exists_finsetVertexSum_mul_eq (k := k) (V := V) x
  calc approxRowFiniteOne k V * x
    _ = approxRowFiniteOne k V * (RowFiniteLeavittPathAlgebra.finsetVertexSum F * x) := by
        rw [hFx]
    _ = (approxRowFiniteOne k V * RowFiniteLeavittPathAlgebra.finsetVertexSum F) * x :=
        (_root_.mul_assoc _ _ _).symm
    _ = RowFiniteLeavittPathAlgebra.finsetVertexSum F * x := by
        rw [approxRowFiniteOne_mul_finsetVertexSum]
    _ = x := hFx

private lemma mul_approxRowFiniteOne {k : Type*} [CommRing k] {V : Type*} [Quiver V] [Fintype V]
    (x : RowFiniteLeavittPathAlgebra k V) : x * approxRowFiniteOne k V = x := by
  obtain ⟨F, _, hxF⟩ :=
    RowFiniteLeavittPathAlgebra.exists_finsetVertexSum_mul_eq (k := k) (V := V) x
  calc x * approxRowFiniteOne k V
    _ = (x * RowFiniteLeavittPathAlgebra.finsetVertexSum F) * approxRowFiniteOne k V := by
        rw [hxF]
    _ = x * (RowFiniteLeavittPathAlgebra.finsetVertexSum F * approxRowFiniteOne k V) :=
        _root_.mul_assoc _ _ _
    _ = x * RowFiniteLeavittPathAlgebra.finsetVertexSum F := by
        rw [finsetVertexSum_mul_approxRowFiniteOne]
    _ = x := hxF

@[instance_reducible]
private noncomputable def approxRowFiniteRing (k : Type*) [CommRing k] (V : Type*) [Quiver V]
    [Fintype V] : Ring (RowFiniteLeavittPathAlgebra k V) :=
  { (inferInstance : NonUnitalRing (RowFiniteLeavittPathAlgebra k V)) with
    one := approxRowFiniteOne k V
    one_mul := approxRowFiniteOne_mul
    mul_one := mul_approxRowFiniteOne
    natCast := fun n ↦ (n : k) • approxRowFiniteOne k V
    natCast_zero := by simp
    natCast_succ := fun n ↦ by
      rw [Nat.cast_succ, add_smul, one_smul]
      rfl
    intCast := fun z ↦ (z : k) • approxRowFiniteOne k V
    intCast_ofNat := fun n ↦ by simp; rfl
    intCast_negSucc := fun n ↦ by
      rw [Int.cast_negSucc]
      exact neg_smul _ _ }

end FiniteVertexRing

/-! ### 2. Block `2 × 2` matrix units and finite-support inductive characterization -/

section BlockMatrices

private noncomputable def m00 {R : Type*} [NonUnitalRing R] (x : R) :
    Matrix (Fin 2) (Fin 2) R :=
  fun i j ↦ if i = 0 ∧ j = 0 then x else 0

private noncomputable def m01 {R : Type*} [NonUnitalRing R] (x : R) :
    Matrix (Fin 2) (Fin 2) R :=
  fun i j ↦ if i = 0 ∧ j = 1 then x else 0

private noncomputable def m10 {R : Type*} [NonUnitalRing R] (x : R) :
    Matrix (Fin 2) (Fin 2) R :=
  fun i j ↦ if i = 1 ∧ j = 0 then x else 0

private noncomputable def m11 {R : Type*} [NonUnitalRing R] (x : R) :
    Matrix (Fin 2) (Fin 2) R :=
  fun i j ↦ if i = 1 ∧ j = 1 then x else 0

variable {R : Type*} [NonUnitalRing R]

@[simp] private lemma m00_zero : m00 (0 : R) = 0 := by ext i j; simp [m00]
@[simp] private lemma m01_zero : m01 (0 : R) = 0 := by ext i j; simp [m01]
@[simp] private lemma m10_zero : m10 (0 : R) = 0 := by ext i j; simp [m10]
@[simp] private lemma m11_zero : m11 (0 : R) = 0 := by ext i j; simp [m11]

private lemma m00_mul_m00 (x y : R) : m00 x * m00 y = m00 (x * y) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [m00, Matrix.mul_apply]

private lemma m00_mul_m01 (x y : R) : m00 x * m01 y = m01 (x * y) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [m00, m01, Matrix.mul_apply]

private lemma m00_mul_m11 (x y : R) : m00 x * m11 y = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [m00, m11, Matrix.mul_apply]

private lemma m01_mul_m10 (x y : R) : m01 x * m10 y = m00 (x * y) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [m01, m10, m00, Matrix.mul_apply]

private lemma m01_mul_m11 (x y : R) : m01 x * m11 y = m01 (x * y) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [m01, m11, Matrix.mul_apply]

private lemma m10_mul_m00 (x y : R) : m10 x * m00 y = m10 (x * y) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [m10, m00, Matrix.mul_apply]

private lemma m10_mul_m01 (x y : R) : m10 x * m01 y = m11 (x * y) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [m10, m01, m11, Matrix.mul_apply]

private lemma m11_mul_m00 (x y : R) : m11 x * m00 y = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [m11, m00, Matrix.mul_apply]

private lemma m11_mul_m10 (x y : R) : m11 x * m10 y = m10 (x * y) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [m11, m10, Matrix.mul_apply]

private lemma m11_mul_m11 (x y : R) : m11 x * m11 y = m11 (x * y) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [m11, Matrix.mul_apply]

private lemma m00_add (x y : R) : m00 (x + y) = m00 x + m00 y := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [m00]

private lemma m00_sum {ι : Type*} (s : Finset ι) (f : ι → R) :
    (∑ i ∈ s, m00 (f i)) = m00 (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.sum_cons, ih, Finset.sum_cons, ← m00_add]

end BlockMatrices

section FiniteSupport

variable (k : Type*) [CommRing k] {V : Type*} [Quiver V]

private inductive InGenSpan (V₀ : Finset V) (E₀ : Finset (Σ u v : V, u ⟶ v)) :
    RowFiniteLeavittPathAlgebra k V → Prop
  | vertex {u : V} (hu : u ∈ V₀) : InGenSpan V₀ E₀ (RowFiniteLeavittPathAlgebra.vertex u)
  | arrow {a b : V} {e : a ⟶ b} (he : ⟨a, b, e⟩ ∈ E₀) :
      InGenSpan V₀ E₀ (RowFiniteLeavittPathAlgebra.arrow e)
  | ghost {a b : V} {e : a ⟶ b} (he : ⟨a, b, e⟩ ∈ E₀) :
      InGenSpan V₀ E₀ (RowFiniteLeavittPathAlgebra.ghost e)
  | zero : InGenSpan V₀ E₀ 0
  | add {x y} : InGenSpan V₀ E₀ x → InGenSpan V₀ E₀ y → InGenSpan V₀ E₀ (x + y)
  | smul (c : k) {x} : InGenSpan V₀ E₀ x → InGenSpan V₀ E₀ (c • x)
  | mul {x y} : InGenSpan V₀ E₀ x → InGenSpan V₀ E₀ y → InGenSpan V₀ E₀ (x * y)

private lemma inGenSpan_mono {V₀ V₁ : Finset V} {E₀ E₁ : Finset (Σ u v : V, u ⟶ v)}
    (hV : V₀ ⊆ V₁) (hE : E₀ ⊆ E₁) {x : RowFiniteLeavittPathAlgebra k V}
    (hx : InGenSpan k V₀ E₀ x) : InGenSpan k V₁ E₁ x := by
  induction hx with
  | vertex hu => exact .vertex (hV hu)
  | arrow he => exact .arrow (hE he)
  | ghost he => exact .ghost (hE he)
  | zero => exact .zero
  | add _ _ ihx ihy => exact .add ihx ihy
  | smul c _ ih => exact .smul c ih
  | mul _ _ ihx ihy => exact .mul ihx ihy

private noncomputable def finSpanSubalg :
    NonUnitalSubalgebra k (RowFiniteLeavittPathAlgebra k V) where
  carrier := {x | ∃ V₀ E₀, InGenSpan k V₀ E₀ x}
  zero_mem' := ⟨∅, ∅, .zero⟩
  add_mem' := fun ⟨V₁, E₁, h₁⟩ ⟨V₂, E₂, h₂⟩ ↦ by
    classical
    exact ⟨V₁ ∪ V₂, E₁ ∪ E₂, .add
      (inGenSpan_mono k Finset.subset_union_left Finset.subset_union_left h₁)
      (inGenSpan_mono k Finset.subset_union_right Finset.subset_union_right h₂)⟩
  mul_mem' := fun ⟨V₁, E₁, h₁⟩ ⟨V₂, E₂, h₂⟩ ↦ by
    classical
    exact ⟨V₁ ∪ V₂, E₁ ∪ E₂, .mul
      (inGenSpan_mono k Finset.subset_union_left Finset.subset_union_left h₁)
      (inGenSpan_mono k Finset.subset_union_right Finset.subset_union_right h₂)⟩
  smul_mem' := fun c _ ⟨V₀, E₀, h⟩ ↦ ⟨V₀, E₀, .smul c h⟩

private lemma exists_finset_support_one (x : RowFiniteLeavittPathAlgebra k V) :
    ∃ (V₀ : Finset V) (E₀ : Finset (Σ u v : V, u ⟶ v)), InGenSpan k V₀ E₀ x := by
  classical
  let S := finSpanSubalg k (V := V)
  let vp : V → S := fun u ↦ ⟨RowFiniteLeavittPathAlgebra.vertex u,
    ⟨{u}, ∅, .vertex (Finset.mem_singleton_self u)⟩⟩
  let ep : ∀ ⦃a b : V⦄, (a ⟶ b) → S := fun _ _ e ↦ ⟨RowFiniteLeavittPathAlgebra.arrow e,
    ⟨∅, {⟨_, _, e⟩}, .arrow (Finset.mem_singleton_self _)⟩⟩
  let gp : ∀ ⦃a b : V⦄, (a ⟶ b) → S := fun _ _ e ↦ ⟨RowFiniteLeavittPathAlgebra.ghost e,
    ⟨∅, {⟨_, _, e⟩}, .ghost (Finset.mem_singleton_self _)⟩⟩
  let ι : RowFiniteLeavittPathAlgebra k V →ₙₐ[k] S :=
    RowFiniteLeavittPathAlgebra.lift vp ep gp
      (fun u ↦ Subtype.ext (RowFiniteLeavittPathAlgebra.vertex_mul_self u))
      (fun _ _ h ↦ Subtype.ext (RowFiniteLeavittPathAlgebra.vertex_mul_vertex_of_ne h))
      (fun _ _ e ↦ Subtype.ext (RowFiniteLeavittPathAlgebra.vertex_mul_arrow e))
      (fun _ _ e ↦ Subtype.ext (RowFiniteLeavittPathAlgebra.arrow_mul_vertex e))
      (fun _ _ e ↦ Subtype.ext (RowFiniteLeavittPathAlgebra.vertex_mul_ghost e))
      (fun _ _ e ↦ Subtype.ext (RowFiniteLeavittPathAlgebra.ghost_mul_vertex e))
      (fun _ _ e ↦ Subtype.ext (RowFiniteLeavittPathAlgebra.ghost_mul_arrow_self e))
      (fun _ _ _ h ↦ Subtype.ext (RowFiniteLeavittPathAlgebra.ghost_mul_arrow_of_ne h))
      (fun u hu ↦ Subtype.ext <| by
        simpa [S] using RowFiniteLeavittPathAlgebra.sum_arrow_mul_ghost (k := k) hu)
  let valHom : S →ₙₐ[k] RowFiniteLeavittPathAlgebra k V :=
    { toFun := Subtype.val
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hcomp : valHom.comp ι = NonUnitalAlgHom.id k (RowFiniteLeavittPathAlgebra k V) := by
    apply RowFiniteLeavittPathAlgebra.hom_ext
    · intro u; simp [valHom, ι, vp]
    · intro _ _ e; simp [valHom, ι, ep]
    · intro _ _ e; simp [valHom, ι, gp]
  have hx : x = (ι x).1 := (DFunLike.congr_fun hcomp x).symm
  rw [hx]
  exact (ι x).2

end FiniteSupport

/-! ### 3. Truncated finite row-finite quiver and complement projections -/

section TruncQuiver

variable (k : Type*) [CommRing k] {V : Type*} [Quiver V]

private def FullReg (E₀ : Finset (Σ u v : V, u ⟶ v)) (u : V) : Prop :=
  IsRegularVertex u ∧ ∀ x : Star u, ⟨u, x.1, x.2⟩ ∈ E₀

private noncomputable def outStars (E₀ : Finset (Σ u v : V, u ⟶ v)) (u : V) :
    Finset (Star u) := by
  classical
  exact (E₀.filter (fun p ↦ p.1 = u)).attach.image
    (fun p ↦ match h : p.1 with
      | ⟨a, b, e⟩ => ⟨b, by
        have hp : a = u := by
          have hf := (Finset.mem_filter.mp p.2).2
          rw [h] at hf
          exact hf
        exact hp ▸ e⟩)

private lemma mem_outStars_iff (E₀ : Finset (Σ u v : V, u ⟶ v)) (u : V) (x : Star u) :
    x ∈ outStars E₀ u ↔ ⟨u, x.1, x.2⟩ ∈ E₀ := by
  classical
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨⟨⟨a, b, e⟩, hp⟩, _, hxeq⟩
    have ha : a = u := (Finset.mem_filter.mp hp).2
    have hmem : ⟨a, b, e⟩ ∈ E₀ := (Finset.mem_filter.mp hp).1
    subst ha
    dsimp only at hxeq
    cases hxeq
    exact hmem
  · intro hx
    refine Finset.mem_image.mpr ⟨⟨⟨u, x.1, x.2⟩, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩,
      Finset.mem_attach _ _, rfl⟩

private noncomputable def sSum (E₀ : Finset (Σ u v : V, u ⟶ v)) (u : V) :
    RowFiniteLeavittPathAlgebra k V :=
  ∑ x ∈ outStars E₀ u,
    RowFiniteLeavittPathAlgebra.arrow (k := k) x.2 * RowFiniteLeavittPathAlgebra.ghost x.2

private noncomputable def qProj (E₀ : Finset (Σ u v : V, u ⟶ v)) (u : V) :
    RowFiniteLeavittPathAlgebra k V :=
  RowFiniteLeavittPathAlgebra.vertex u - sSum k E₀ u

private lemma vertex_mul_sSum (E₀ : Finset (Σ u v : V, u ⟶ v)) (u : V) :
    RowFiniteLeavittPathAlgebra.vertex (k := k) u * sSum k E₀ u = sSum k E₀ u := by
  rw [sSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← _root_.mul_assoc, RowFiniteLeavittPathAlgebra.vertex_mul_arrow]

private lemma sSum_mul_vertex (E₀ : Finset (Σ u v : V, u ⟶ v)) (u : V) :
    sSum k E₀ u * RowFiniteLeavittPathAlgebra.vertex (k := k) u = sSum k E₀ u := by
  rw [sSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [_root_.mul_assoc, RowFiniteLeavittPathAlgebra.ghost_mul_vertex]

private lemma sSum_mul_sSum (E₀ : Finset (Σ u v : V, u ⟶ v)) (u : V) :
    sSum k E₀ u * sSum k E₀ u = sSum k E₀ u := by
  classical
  conv_lhs => arg 1; rw [sSum]
  rw [Finset.sum_mul]
  conv_rhs => rw [sSum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [sSum, Finset.mul_sum, Finset.sum_eq_single x]
  · calc (RowFiniteLeavittPathAlgebra.arrow (k := k) x.2 *
            RowFiniteLeavittPathAlgebra.ghost x.2) *
          (RowFiniteLeavittPathAlgebra.arrow x.2 * RowFiniteLeavittPathAlgebra.ghost x.2)
      _ = RowFiniteLeavittPathAlgebra.arrow x.2 *
            ((RowFiniteLeavittPathAlgebra.ghost x.2 * RowFiniteLeavittPathAlgebra.arrow x.2) *
              RowFiniteLeavittPathAlgebra.ghost x.2) := by simp only [_root_.mul_assoc]
      _ = RowFiniteLeavittPathAlgebra.arrow x.2 * RowFiniteLeavittPathAlgebra.ghost x.2 := by
        rw [RowFiniteLeavittPathAlgebra.ghost_mul_arrow_self,
          RowFiniteLeavittPathAlgebra.vertex_mul_ghost]
  · intro y _ hyx
    calc (RowFiniteLeavittPathAlgebra.arrow (k := k) x.2 *
            RowFiniteLeavittPathAlgebra.ghost x.2) *
          (RowFiniteLeavittPathAlgebra.arrow y.2 * RowFiniteLeavittPathAlgebra.ghost y.2)
      _ = RowFiniteLeavittPathAlgebra.arrow x.2 *
            ((RowFiniteLeavittPathAlgebra.ghost x.2 * RowFiniteLeavittPathAlgebra.arrow y.2) *
              RowFiniteLeavittPathAlgebra.ghost y.2) := by simp only [_root_.mul_assoc]
      _ = 0 := by
        rw [RowFiniteLeavittPathAlgebra.ghost_mul_arrow_of_ne hyx.symm, zero_mul, mul_zero]
  · intro hnot; exact False.elim (hnot hx)

private lemma vertex_mul_qProj (E₀ : Finset (Σ u v : V, u ⟶ v)) (u : V) :
    RowFiniteLeavittPathAlgebra.vertex (k := k) u * qProj k E₀ u = qProj k E₀ u := by
  rw [qProj, mul_sub, RowFiniteLeavittPathAlgebra.vertex_mul_self, vertex_mul_sSum]

private lemma qProj_mul_vertex (E₀ : Finset (Σ u v : V, u ⟶ v)) (u : V) :
    qProj k E₀ u * RowFiniteLeavittPathAlgebra.vertex (k := k) u = qProj k E₀ u := by
  rw [qProj, sub_mul, RowFiniteLeavittPathAlgebra.vertex_mul_self, sSum_mul_vertex]

private lemma qProj_mul_self (E₀ : Finset (Σ u v : V, u ⟶ v)) (u : V) :
    qProj k E₀ u * qProj k E₀ u = qProj k E₀ u := by
  rw [qProj, mul_sub, sub_mul, sub_mul, RowFiniteLeavittPathAlgebra.vertex_mul_self,
    vertex_mul_sSum, sSum_mul_vertex, sSum_mul_sSum]
  abel

private lemma qProj_mul_qProj_of_ne (E₀ : Finset (Σ u v : V, u ⟶ v)) {u v : V} (h : u ≠ v) :
    qProj k E₀ u * qProj k E₀ v = 0 := by
  calc qProj k E₀ u * qProj k E₀ v
    _ = (qProj k E₀ u * RowFiniteLeavittPathAlgebra.vertex u) *
          (RowFiniteLeavittPathAlgebra.vertex v * qProj k E₀ v) := by
        rw [qProj_mul_vertex, vertex_mul_qProj]
    _ = qProj k E₀ u *
          ((RowFiniteLeavittPathAlgebra.vertex u * RowFiniteLeavittPathAlgebra.vertex v) *
            qProj k E₀ v) := by simp only [_root_.mul_assoc]
    _ = 0 := by
        rw [RowFiniteLeavittPathAlgebra.vertex_mul_vertex_of_ne h, zero_mul, mul_zero]

private lemma ghost_mul_qProj (E₀ : Finset (Σ u v : V, u ⟶ v)) {u w : V} {e : u ⟶ w}
    (he : ⟨u, w, e⟩ ∈ E₀) :
    RowFiniteLeavittPathAlgebra.ghost (k := k) e * qProj k E₀ u = 0 := by
  classical
  have hmem : (⟨w, e⟩ : Star u) ∈ outStars E₀ u := (mem_outStars_iff E₀ u ⟨w, e⟩).mpr he
  have hgs : RowFiniteLeavittPathAlgebra.ghost (k := k) e * sSum k E₀ u =
      RowFiniteLeavittPathAlgebra.ghost e := by
    rw [sSum, Finset.mul_sum, Finset.sum_eq_single (⟨w, e⟩ : Star u)]
    · rw [← _root_.mul_assoc, RowFiniteLeavittPathAlgebra.ghost_mul_arrow_self,
        RowFiniteLeavittPathAlgebra.vertex_mul_ghost]
    · intro y _ hy
      rw [← _root_.mul_assoc, RowFiniteLeavittPathAlgebra.ghost_mul_arrow_of_ne hy.symm, zero_mul]
    · intro hnot; exact False.elim (hnot hmem)
  rw [qProj, mul_sub, RowFiniteLeavittPathAlgebra.ghost_mul_vertex, hgs, sub_self]

private lemma qProj_mul_arrow (E₀ : Finset (Σ u v : V, u ⟶ v)) {u w : V} {e : u ⟶ w}
    (he : ⟨u, w, e⟩ ∈ E₀) :
    qProj k E₀ u * RowFiniteLeavittPathAlgebra.arrow (k := k) e = 0 := by
  classical
  have hmem : (⟨w, e⟩ : Star u) ∈ outStars E₀ u := (mem_outStars_iff E₀ u ⟨w, e⟩).mpr he
  have hsa : sSum k E₀ u * RowFiniteLeavittPathAlgebra.arrow (k := k) e =
      RowFiniteLeavittPathAlgebra.arrow e := by
    rw [sSum, Finset.sum_mul, Finset.sum_eq_single (⟨w, e⟩ : Star u)]
    · rw [_root_.mul_assoc, RowFiniteLeavittPathAlgebra.ghost_mul_arrow_self,
        RowFiniteLeavittPathAlgebra.arrow_mul_vertex]
    · intro y _ hy
      rw [_root_.mul_assoc, RowFiniteLeavittPathAlgebra.ghost_mul_arrow_of_ne hy, mul_zero]
    · intro hnot; exact False.elim (hnot hmem)
  rw [qProj, sub_mul, RowFiniteLeavittPathAlgebra.vertex_mul_arrow, hsa, sub_self]

private lemma sSum_eq_vertex_of_fullReg (E₀ : Finset (Σ u v : V, u ⟶ v)) {u : V}
    (hu : FullReg E₀ u) : sSum k E₀ u = RowFiniteLeavittPathAlgebra.vertex u := by
  classical
  rw [sSum, ← RowFiniteLeavittPathAlgebra.sum_arrow_mul_ghost (k := k) hu.1]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext x
  simp [mem_outStars_iff, hu.2 x]

end TruncQuiver

section TruncQuiverDef

variable {V : Type*} [Quiver V]

private inductive TruncVertex (V₀ : Finset V) (E₀ : Finset (Σ u v : V, u ⟶ v)) : Type _
  | inl (u : V₀)
  | inr (w : {u : V₀ // ¬ FullReg E₀ u.1})

private instance instQuiverTruncVertex (V₀ : Finset V) (E₀ : Finset (Σ u v : V, u ⟶ v)) :
    Quiver (TruncVertex V₀ E₀) where
  Hom a b := match a, b with
    | .inl u, .inl v => {e : u.1 ⟶ v.1 // ⟨u.1, v.1, e⟩ ∈ E₀}
    | .inl u, .inr w => ULift (PLift (u = w.1))
    | .inr _, _ => PEmpty

private lemma truncVertex_finite (V₀ : Finset V) (E₀ : Finset (Σ u v : V, u ⟶ v)) :
    Finite (TruncVertex V₀ E₀) := by
  classical
  let _ : Fintype V₀ := inferInstance
  let _ : Fintype {u : V₀ // ¬ FullReg E₀ u.1} := inferInstance
  let _ : Finite (V₀ ⊕ {u : V₀ // ¬ FullReg E₀ u.1}) :=
    Finite.of_fintype (V₀ ⊕ {u : V₀ // ¬ FullReg E₀ u.1})
  exact Finite.of_equiv (V₀ ⊕ {u : V₀ // ¬ FullReg E₀ u.1})
    { toFun := fun x ↦ match x with | .inl u => .inl u | .inr w => .inr w
      invFun := fun x ↦ match x with | .inl u => .inl u | .inr w => .inr w
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }

private lemma truncVertex_isRowFinite (V₀ : Finset V) (E₀ : Finset (Σ u v : V, u ⟶ v)) :
    Quiver.IsRowFinite (TruncVertex V₀ E₀) := by
  classical
  intro a
  rcases a with u | w
  · let inj : Star (TruncVertex.inl u : TruncVertex V₀ E₀) → Option E₀ := fun x ↦
      match x with
      | ⟨.inl v, e⟩ => some ⟨⟨u.1, v.1, e.1⟩, e.2⟩
      | ⟨.inr _, _⟩ => none
    have hinj : Function.Injective inj := by
      rintro ⟨b₁, e₁⟩ ⟨b₂, e₂⟩ h
      cases b₁ with
      | inl v₁ =>
        cases b₂ with
        | inl v₂ =>
          simp only [inj, Option.some.injEq, Subtype.mk.injEq] at h
          obtain ⟨_, h2⟩ := Sigma.ext_iff.mp h
          obtain ⟨hv, he⟩ := Sigma.ext_iff.mp (eq_of_heq h2)
          have hv' : v₁ = v₂ := Subtype.ext hv
          subst hv'
          congr 1
          exact Subtype.ext (eq_of_heq he)
        | inr _ => simp [inj] at h
      | inr w₁ =>
        cases b₂ with
        | inl _ => simp [inj] at h
        | inr w₂ =>
          rcases e₁ with ⟨⟨h₁⟩⟩
          rcases e₂ with ⟨⟨h₂⟩⟩
          have hw : w₁ = w₂ := Subtype.ext (h₁.symm.trans h₂)
          subst hw
          rfl
    exact Finite.of_injective inj hinj
  · have : IsEmpty (Star (TruncVertex.inr w : TruncVertex V₀ E₀)) :=
      ⟨fun ⟨b, e⟩ ↦ by cases b <;> exact PEmpty.elim e⟩
    exact inferInstance

private lemma truncVertex_inr_ne_inr {V₀ : Finset V} {E₀ : Finset (Σ u v : V, u ⟶ v)}
    {u v : {u : V₀ // ¬ FullReg E₀ u.1}}
    (h : (TruncVertex.inr u : TruncVertex V₀ E₀) ≠ .inr v) : u.1.1 ≠ v.1.1 :=
  fun huv ↦ h (congrArg TruncVertex.inr (Subtype.ext (Subtype.ext huv)))

private lemma mem_corner_of_inl_mul_eq {k : Type*} [CommRing k] {V₀ : Finset V}
    {E₀ : Finset (Σ u v : V, u ⟶ v)} {F : Finset (TruncVertex V₀ E₀)}
    {eF c₀ : RowFiniteLeavittPathAlgebra k (TruncVertex V₀ E₀)}
    (heF : eF = RowFiniteLeavittPathAlgebra.finsetVertexSum F)
    {ua ub : V₀} (hFa : .inl ua ∈ F) (hFb : .inl ub ∈ F)
    (hL : RowFiniteLeavittPathAlgebra.vertex (.inl ua : TruncVertex V₀ E₀) * c₀ = c₀)
    (hR : c₀ * RowFiniteLeavittPathAlgebra.vertex (.inl ub : TruncVertex V₀ E₀) = c₀) :
    eF * c₀ = c₀ ∧ c₀ * eF = c₀ := by
  classical
  constructor
  · rw [heF, RowFiniteLeavittPathAlgebra.finsetVertexSum_def, Finset.sum_mul,
      Finset.sum_eq_single (TruncVertex.inl ua : TruncVertex V₀ E₀)]
    · exact hL
    · intro q _ hq
      calc RowFiniteLeavittPathAlgebra.vertex (k := k) q * c₀
        _ = (RowFiniteLeavittPathAlgebra.vertex q *
              RowFiniteLeavittPathAlgebra.vertex (.inl ua)) * c₀ := by
            rw [_root_.mul_assoc, hL]
        _ = 0 := by rw [RowFiniteLeavittPathAlgebra.vertex_mul_vertex_of_ne hq, zero_mul]
    · intro hnot; exact False.elim (hnot hFa)
  · rw [heF, RowFiniteLeavittPathAlgebra.finsetVertexSum_def, Finset.mul_sum,
      Finset.sum_eq_single (TruncVertex.inl ub : TruncVertex V₀ E₀)]
    · exact hR
    · intro q _ hq
      calc c₀ * RowFiniteLeavittPathAlgebra.vertex (k := k) q
        _ = c₀ * (RowFiniteLeavittPathAlgebra.vertex (.inl ub) *
              RowFiniteLeavittPathAlgebra.vertex q) := by
            rw [← _root_.mul_assoc, hR]
        _ = 0 := by rw [RowFiniteLeavittPathAlgebra.vertex_mul_vertex_of_ne hq.symm, mul_zero]
    · intro hnot; exact False.elim (hnot hFb)

end TruncQuiverDef

/-! ### 4. Main ideal-commutativity theorem for arbitrary directed graphs -/

/-- For any field `k` and any directed graph `V` (without row-finiteness or vertex-finiteness
assumptions), two-sided ideals of `RowFiniteLeavittPathAlgebra k V` commute under ideal
multiplication. -/
theorem rowFiniteLeavittPathAlgebra_twoSidedIdeal_mul_comm (k : Type*) [Field k] {V : Type*}
    [Quiver V] (A B : TwoSidedIdeal (RowFiniteLeavittPathAlgebra k V)) : A * B = B * A := by
  classical
  suffices hle : ∀ (A B : TwoSidedIdeal (RowFiniteLeavittPathAlgebra k V)), A * B ≤ B * A from
    le_antisymm (hle A B) (hle B A)
  intro A B
  rw [TwoSidedIdeal.mul_le]
  intro a ha b hb
  obtain ⟨V₁, E₁, ha₁⟩ := exists_finset_support_one k a
  obtain ⟨V₂, E₂, hb₂⟩ := exists_finset_support_one k b
  let E₀ : Finset (Σ u v : V, u ⟶ v) := E₁ ∪ E₂
  let V₀ : Finset V := V₁ ∪ V₂ ∪ E₀.image Sigma.fst ∪ E₀.image (fun p ↦ p.2.1)
  have hEV : ∀ p ∈ E₀, p.1 ∈ V₀ ∧ p.2.1 ∈ V₀ := fun p hp ↦
    ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)),
     Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)⟩
  have ha₀ : InGenSpan k V₀ E₀ a := inGenSpan_mono k
    (Finset.Subset.trans Finset.subset_union_left
      (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left))
    Finset.subset_union_left ha₁
  have hb₀ : InGenSpan k V₀ E₀ b := inGenSpan_mono k
    (Finset.Subset.trans Finset.subset_union_right
      (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left))
    Finset.subset_union_right hb₂
  let vp : TruncVertex V₀ E₀ → Matrix (Fin 2) (Fin 2) (RowFiniteLeavittPathAlgebra k V)
    | .inl u => m00 (RowFiniteLeavittPathAlgebra.vertex u.1)
    | .inr w => m11 (qProj k E₀ w.1.1)
  let ep : ∀ ⦃a b : TruncVertex V₀ E₀⦄, (a ⟶ b) →
      Matrix (Fin 2) (Fin 2) (RowFiniteLeavittPathAlgebra k V)
    | .inl _, .inl _, e => m00 (RowFiniteLeavittPathAlgebra.arrow e.1)
    | .inl u, .inr _, _ => m01 (qProj k E₀ u.1)
    | .inr _, _, e => PEmpty.elim e
  let gp : ∀ ⦃a b : TruncVertex V₀ E₀⦄, (a ⟶ b) →
      Matrix (Fin 2) (Fin 2) (RowFiniteLeavittPathAlgebra k V)
    | .inl _, .inl _, e => m00 (RowFiniteLeavittPathAlgebra.ghost e.1)
    | .inl u, .inr _, _ => m10 (qProj k E₀ u.1)
    | .inr _, _, e => PEmpty.elim e
  have h_idem : ∀ u, vp u * vp u = vp u := fun u ↦ by
    cases u with
    | inl u => simp [vp, m00_mul_m00]
    | inr w => simp [vp, m11_mul_m11, qProj_mul_self]
  have h_orth : ∀ ⦃u v : TruncVertex V₀ E₀⦄, u ≠ v → vp u * vp v = 0 := by
    intro u v huv
    cases u with
    | inl u =>
      cases v with
      | inl v =>
        simp [vp, m00_mul_m00, RowFiniteLeavittPathAlgebra.vertex_mul_vertex_of_ne
          (fun h ↦ huv (congrArg TruncVertex.inl (Subtype.ext h)))]
      | inr w => simp [vp, m00_mul_m11]
    | inr w =>
      cases v with
      | inl v => simp [vp, m11_mul_m00]
      | inr w' => simp [vp, m11_mul_m11, qProj_mul_qProj_of_ne k E₀ (truncVertex_inr_ne_inr huv)]
  have h_ve : ∀ ⦃a b : TruncVertex V₀ E₀⦄ (e : a ⟶ b), vp a * ep e = ep e := fun a b e ↦ by
    cases a with
    | inl u => cases b with
      | inl v => simp [vp, ep, m00_mul_m00]
      | inr w => simp [vp, ep, m00_mul_m01, vertex_mul_qProj]
    | inr _ => exact PEmpty.elim e
  have h_ev : ∀ ⦃a b : TruncVertex V₀ E₀⦄ (e : a ⟶ b), ep e * vp b = ep e := fun a b e ↦ by
    cases a with
    | inl u => cases b with
      | inl v => simp [vp, ep, m00_mul_m00]
      | inr w =>
        rcases e with ⟨⟨h⟩⟩
        have h' : u.1 = w.1.1 := congrArg Subtype.val h
        simp [vp, ep, m01_mul_m11, h', qProj_mul_self]
    | inr _ => exact PEmpty.elim e
  have h_vg : ∀ ⦃a b : TruncVertex V₀ E₀⦄ (e : a ⟶ b), vp b * gp e = gp e := fun a b e ↦ by
    cases a with
    | inl u => cases b with
      | inl v => simp [vp, gp, m00_mul_m00]
      | inr w =>
        rcases e with ⟨⟨h⟩⟩
        have h' : u.1 = w.1.1 := congrArg Subtype.val h
        simp [vp, gp, m11_mul_m10, h', qProj_mul_self]
    | inr _ => exact PEmpty.elim e
  have h_gv : ∀ ⦃a b : TruncVertex V₀ E₀⦄ (e : a ⟶ b), gp e * vp a = gp e := fun a b e ↦ by
    cases a with
    | inl u => cases b with
      | inl v => simp [vp, gp, m00_mul_m00]
      | inr w => simp [vp, gp, m10_mul_m00, qProj_mul_vertex]
    | inr _ => exact PEmpty.elim e
  have h_ck1_diag : ∀ ⦃a b : TruncVertex V₀ E₀⦄ (e : a ⟶ b), gp e * ep e = vp b := fun a b e ↦ by
    cases a with
    | inl u => cases b with
      | inl v => simp [vp, ep, gp, m00_mul_m00]
      | inr w =>
        rcases e with ⟨⟨h⟩⟩
        have h' : u.1 = w.1.1 := congrArg Subtype.val h
        simp [vp, ep, gp, m10_mul_m01, h', qProj_mul_self]
    | inr _ => exact PEmpty.elim e
  have h_ck1_off : ∀ ⦃u : TruncVertex V₀ E₀⦄ (x y : Star u), x ≠ y → gp x.2 * ep y.2 = 0 := by
    intro a x y hxy
    cases a with
    | inl u =>
      rcases x with ⟨b₁ | w₁, e₁⟩ <;> rcases y with ⟨b₂ | w₂, e₂⟩
      · have hne : (⟨b₁.1, e₁.1⟩ : Star u.1) ≠ ⟨b₂.1, e₂.1⟩ := by
          intro h
          apply hxy
          obtain ⟨hb, he⟩ := Sigma.ext_iff.mp h
          have hb' : b₁ = b₂ := Subtype.ext hb
          subst hb'
          congr 1
          exact Subtype.ext (eq_of_heq he)
        simp [ep, gp, m00_mul_m00, RowFiniteLeavittPathAlgebra.ghost_mul_arrow_of_ne hne]
      · simp [ep, gp, m00_mul_m01, ghost_mul_qProj k E₀ e₁.2]
      · simp [ep, gp, m10_mul_m00, qProj_mul_arrow k E₀ e₂.2]
      · exfalso
        apply hxy
        rcases e₁ with ⟨⟨h₁⟩⟩
        rcases e₂ with ⟨⟨h₂⟩⟩
        have hw : w₁ = w₂ := Subtype.ext (h₁.symm.trans h₂)
        subst hw
        rfl
    | inr _ => exact PEmpty.elim x.2
  have h_ck2 : ∀ ⦃u : TruncVertex V₀ E₀⦄ (hu : IsRegularVertex u),
      (∑ x ∈ (@Set.finite_univ (Star u) (isRegularVertex_iff_nonempty_star.mp hu).2).toFinset,
        ep x.2 * gp x.2) = vp u := by
    intro a ha
    cases a with
    | inr w =>
      exfalso
      rcases (isRegularVertex_iff_nonempty_star.mp ha).1 with ⟨⟨b, e⟩⟩
      cases b <;> exact PEmpty.elim e
    | inl u =>
      let _ : Fintype (Star (TruncVertex.inl u : TruncVertex V₀ E₀)) :=
        @Fintype.ofFinite _ (isRegularVertex_iff_nonempty_star.mp ha).2
      rw [Finset.sum_congr (by ext; simp : (@Set.finite_univ
        (Star (TruncVertex.inl u : TruncVertex V₀ E₀))
        (isRegularVertex_iff_nonempty_star.mp ha).2).toFinset = Finset.univ) (fun _ _ ↦ rfl)]
      by_cases hreg : FullReg E₀ u.1
      · let eqv : Star (TruncVertex.inl u : TruncVertex V₀ E₀) ≃ outStars E₀ u.1 :=
          { toFun := fun x ↦ match x with
              | ⟨.inl b, e⟩ => ⟨⟨b.1, e.1⟩, (mem_outStars_iff E₀ u.1 ⟨b.1, e.1⟩).mpr e.2⟩
              | ⟨.inr w, ⟨⟨h⟩⟩⟩ => False.elim (w.2 (congrArg Subtype.val h ▸ hreg))
            invFun := fun x ↦ ⟨.inl ⟨x.1.1, (hEV _ ((mem_outStars_iff E₀ u.1 x.1).mp x.2)).2⟩,
              ⟨x.1.2, (mem_outStars_iff E₀ u.1 x.1).mp x.2⟩⟩
            left_inv := fun x ↦ by
              rcases x with ⟨b | w, e⟩
              · rfl
              · rcases e with ⟨⟨h⟩⟩
                exact False.elim (w.2 (congrArg Subtype.val h ▸ hreg))
            right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
        rw [Fintype.sum_equiv eqv _ (fun x ↦ m00 (RowFiniteLeavittPathAlgebra.arrow x.1.2 *
          RowFiniteLeavittPathAlgebra.ghost x.1.2)) (fun x ↦ by
            rcases x with ⟨b | w, e⟩
            · simp [eqv, ep, gp, m00_mul_m00]
            · rcases e with ⟨⟨h⟩⟩
              exact False.elim (w.2 (congrArg Subtype.val h ▸ hreg)))]
        rw [Finset.univ_eq_attach, Finset.sum_attach (outStars E₀ u.1)
          (fun x ↦ m00 (RowFiniteLeavittPathAlgebra.arrow x.2 *
            RowFiniteLeavittPathAlgebra.ghost x.2)),
          m00_sum, ← sSum, sSum_eq_vertex_of_fullReg k E₀ hreg]
      · let w₀ : {w : V₀ // ¬ FullReg E₀ w.1} := ⟨u, hreg⟩
        let eqv : Star (TruncVertex.inl u : TruncVertex V₀ E₀) ≃ outStars E₀ u.1 ⊕ Unit :=
          { toFun := fun x ↦ match x with
              | ⟨.inl b, e⟩ => .inl ⟨⟨b.1, e.1⟩, (mem_outStars_iff E₀ u.1 ⟨b.1, e.1⟩).mpr e.2⟩
              | ⟨.inr _, _⟩ => .inr ()
            invFun := fun x ↦ match x with
              | .inl x => ⟨.inl ⟨x.1.1, (hEV _ ((mem_outStars_iff E₀ u.1 x.1).mp x.2)).2⟩,
                  ⟨x.1.2, (mem_outStars_iff E₀ u.1 x.1).mp x.2⟩⟩
              | .inr _ => ⟨.inr w₀, ⟨⟨rfl⟩⟩⟩
            left_inv := fun x ↦ by
              rcases x with ⟨b | w, e⟩
              · rfl
              · rcases e with ⟨⟨h⟩⟩
                have hw : w = w₀ := Subtype.ext h.symm
                subst hw
                rfl
            right_inv := fun x ↦ by rcases x with ⟨⟨_, _⟩, _⟩ | ⟨⟩ <;> rfl }
        rw [Fintype.sum_equiv eqv _ (fun y ↦ match y with
            | .inl x => m00 (RowFiniteLeavittPathAlgebra.arrow x.1.2 *
                RowFiniteLeavittPathAlgebra.ghost x.1.2)
            | .inr _ => m00 (qProj k E₀ u.1)) (fun x ↦ by
            rcases x with ⟨b | w, e⟩
            · simp [eqv, ep, gp, m00_mul_m00]
            · simp [eqv, ep, gp, m01_mul_m10, qProj_mul_self])]
        rw [Fintype.sum_sum_type, Finset.univ_eq_attach, Finset.sum_attach (outStars E₀ u.1)
          (fun x ↦ m00 (RowFiniteLeavittPathAlgebra.arrow x.2 *
            RowFiniteLeavittPathAlgebra.ghost x.2)),
          m00_sum, Fintype.sum_unique, PUnit.default_eq_unit, ← sSum, ← m00_add, qProj,
          add_sub_cancel]
  let Φ : RowFiniteLeavittPathAlgebra k (TruncVertex V₀ E₀) →ₙₐ[k]
      Matrix (Fin 2) (Fin 2) (RowFiniteLeavittPathAlgebra k V) :=
    RowFiniteLeavittPathAlgebra.lift vp ep gp h_idem h_orth h_ve h_ev h_vg h_gv
      h_ck1_diag h_ck1_off h_ck2
  have _ := truncVertex_finite V₀ E₀
  let _ : Fintype (TruncVertex V₀ E₀) := Fintype.ofFinite _
  let _ : Ring (RowFiniteLeavittPathAlgebra k (TruncVertex V₀ E₀)) :=
    approxRowFiniteRing k (TruncVertex V₀ E₀)
  have _ : IsCommutingIdealRing (RowFiniteLeavittPathAlgebra k (TruncVertex V₀ E₀)) :=
    ⟨RowFiniteLeavittPathAlgebra.twoSidedIdeal_mul_comm (truncVertex_isRowFinite V₀ E₀)⟩
  let _ : Fintype V₀ := inferInstance
  let F : Finset (TruncVertex V₀ E₀) := Finset.univ.image TruncVertex.inl
  let eF : RowFiniteLeavittPathAlgebra k (TruncVertex V₀ E₀) :=
    RowFiniteLeavittPathAlgebra.finsetVertexSum F
  have heF : IsIdempotentElem eF := by
    rw [isIdempotentElem_iff]
    dsimp only [eF]
    rw [RowFiniteLeavittPathAlgebra.finsetVertexSum_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single p]
    · exact RowFiniteLeavittPathAlgebra.vertex_mul_self p
    · intro q _ hqp; exact RowFiniteLeavittPathAlgebra.vertex_mul_vertex_of_ne hqp.symm
    · intro hnot; exact False.elim (hnot hp)
  have _ : IsCommutingIdealRing heF.Corner := IsIdempotentElem.Corner.instIsCommutingIdealRing heF
  let ψ : heF.Corner →ₙ+* RowFiniteLeavittPathAlgebra k V :=
    { toFun := fun x ↦ (Φ x.1) 0 0
      map_zero' := by simp
      map_add' := fun x y ↦ by simp
      map_mul' := fun x y ↦ by
        have hΦx : ∀ i j, i ≠ 0 ∨ j ≠ 0 → (Φ x.1) i j = 0 := by
          have hx_eF : Φ x.1 = Φ x.1 * Φ eF := by rw [← map_mul, heF.corner_val_mul x]
          have hx_lF : Φ x.1 = Φ eF * Φ x.1 := by rw [← map_mul, heF.mul_corner_val x]
          have hΦeF : Φ eF = m00 (RowFiniteLeavittPathAlgebra.finsetVertexSum V₀) := by
            dsimp only [eF, F]
            rw [RowFiniteLeavittPathAlgebra.finsetVertexSum_def, map_sum,
              Finset.sum_image (fun u _ v _ h ↦ TruncVertex.inl.inj h)]
            simp_rw [Φ, RowFiniteLeavittPathAlgebra.lift_vertex]
            change (∑ u : V₀, m00 (RowFiniteLeavittPathAlgebra.vertex u.1)) =
              m00 (RowFiniteLeavittPathAlgebra.finsetVertexSum V₀)
            rw [m00_sum, RowFiniteLeavittPathAlgebra.finsetVertexSum_def, Finset.univ_eq_attach,
              Finset.sum_attach V₀ (fun v ↦ RowFiniteLeavittPathAlgebra.vertex v)]
          intro i j hij
          rcases hij with hi | hj
          · rw [hx_lF, hΦeF, Matrix.mul_apply, Finset.sum_eq_zero]
            intro r _; simp [m00, hi]
          · rw [hx_eF, hΦeF, Matrix.mul_apply, Finset.sum_eq_zero]
            intro r _; simp [m00, hj]
        have h01 : (Φ x.1) 0 1 = 0 := hΦx 0 1 (Or.inr one_ne_zero)
        rw [IsIdempotentElem.Corner.val_mul, map_mul, Matrix.mul_apply, Fin.sum_univ_two, h01,
          zero_mul, add_zero] }
  have hrange : ∀ x, InGenSpan k V₀ E₀ x → ∃ c : heF.Corner, ψ c = x := by
    intro x hx
    induction hx with
    | @vertex u hu =>
      let u₀ : V₀ := ⟨u, hu⟩
      let c₀ := RowFiniteLeavittPathAlgebra.vertex (k := k)
        (TruncVertex.inl u₀ : TruncVertex V₀ E₀)
      refine ⟨⟨c₀, (Subsemigroup.mem_corner_iff heF).2 (mem_corner_of_inl_mul_eq (k := k)
        (V₀ := V₀) (E₀ := E₀) rfl (Finset.mem_image_of_mem _ (Finset.mem_univ u₀))
        (Finset.mem_image_of_mem _ (Finset.mem_univ u₀))
        (RowFiniteLeavittPathAlgebra.vertex_mul_self _)
        (RowFiniteLeavittPathAlgebra.vertex_mul_self _))⟩, ?_⟩
      change (Φ c₀) 0 0 = _; simp [c₀, Φ, vp, m00, u₀]
    | @arrow a' b' e' he' =>
      let ua : V₀ := ⟨a', (hEV _ he').1⟩
      let ub : V₀ := ⟨b', (hEV _ he').2⟩
      let e'' : (TruncVertex.inl ua : TruncVertex V₀ E₀) ⟶ .inl ub := ⟨e', he'⟩
      let c₀ := RowFiniteLeavittPathAlgebra.arrow (k := k) e''
      refine ⟨⟨c₀, (Subsemigroup.mem_corner_iff heF).2 (mem_corner_of_inl_mul_eq (k := k)
        (V₀ := V₀) (E₀ := E₀) rfl (Finset.mem_image_of_mem _ (Finset.mem_univ ua))
        (Finset.mem_image_of_mem _ (Finset.mem_univ ub))
        (RowFiniteLeavittPathAlgebra.vertex_mul_arrow e'')
        (RowFiniteLeavittPathAlgebra.arrow_mul_vertex e''))⟩, ?_⟩
      change (Φ c₀) 0 0 = _; simp [c₀, Φ, ep, e'', m00]
    | @ghost a' b' e' he' =>
      let ua : V₀ := ⟨a', (hEV _ he').1⟩
      let ub : V₀ := ⟨b', (hEV _ he').2⟩
      let e'' : (TruncVertex.inl ua : TruncVertex V₀ E₀) ⟶ .inl ub := ⟨e', he'⟩
      let c₀ := RowFiniteLeavittPathAlgebra.ghost (k := k) e''
      refine ⟨⟨c₀, (Subsemigroup.mem_corner_iff heF).2 (mem_corner_of_inl_mul_eq (k := k)
        (V₀ := V₀) (E₀ := E₀) rfl (Finset.mem_image_of_mem _ (Finset.mem_univ ub))
        (Finset.mem_image_of_mem _ (Finset.mem_univ ua))
        (RowFiniteLeavittPathAlgebra.vertex_mul_ghost e'')
        (RowFiniteLeavittPathAlgebra.ghost_mul_vertex e''))⟩, ?_⟩
      change (Φ c₀) 0 0 = _; simp [c₀, Φ, gp, e'', m00]
    | zero => exact ⟨0, map_zero ψ⟩
    | add _ _ ihx ihy =>
      obtain ⟨cx, hcx⟩ := ihx; obtain ⟨cy, hcy⟩ := ihy
      exact ⟨cx + cy, by rw [map_add, hcx, hcy]⟩
    | smul c _ ihx =>
      obtain ⟨cx, hcx⟩ := ihx
      refine ⟨⟨c • cx.1, (Subsemigroup.mem_corner_iff heF).2
        ⟨by rw [mul_smul_comm, heF.mul_corner_val],
          by rw [smul_mul_assoc, heF.corner_val_mul]⟩⟩, ?_⟩
      change (Φ (c • cx.1)) 0 0 = _; rw [map_smul]; exact congrArg (c • ·) hcx
    | mul _ _ ihx ihy =>
      obtain ⟨cx, hcx⟩ := ihx; obtain ⟨cy, hcy⟩ := ihy
      exact ⟨cx * cy, by rw [map_mul, hcx, hcy]⟩
  obtain ⟨ca, hca⟩ := hrange a ha₀
  obtain ⟨cb, hcb⟩ := hrange b hb₀
  have hca_mem : ca ∈ A.comap ψ := by
    simpa [TwoSidedIdeal.comap, TwoSidedIdeal.mem_iff, hca] using ha
  have hcb_mem : cb ∈ B.comap ψ := by
    simpa [TwoSidedIdeal.comap, TwoSidedIdeal.mem_iff, hcb] using hb
  have hmul_comap : ca * cb ∈ (B.comap ψ) * (A.comap ψ) := by
    rw [← TwoSidedIdeal.mul_comm_of_isCommutingIdealRing (A.comap ψ) (B.comap ψ)]
    exact TwoSidedIdeal.mul_mem_mul hca_mem hcb_mem
  have hmap_mem : ∀ z ∈ (B.comap ψ) * (A.comap ψ), ψ z ∈ B * A := fun z hz ↦ by
    refine TwoSidedIdeal.mul_induction_on hz (fun u hu v hv ↦ ?_) ?_ ?_ ?_
    · rw [map_mul]
      exact TwoSidedIdeal.mul_mem_mul
        (by simpa [TwoSidedIdeal.comap, TwoSidedIdeal.mem_iff] using hu)
        (by simpa [TwoSidedIdeal.comap, TwoSidedIdeal.mem_iff] using hv)
    · rw [map_zero]; exact (B * A).zero_mem
    · intro x y hx hy; rw [map_add]; exact (B * A).add_mem hx hy
    · intro x hx; rw [map_neg]; exact (B * A).neg_mem hx
  rw [← hca, ← hcb, ← map_mul]
  exact hmap_mem (ca * cb) hmul_comap

end Papers.arxiv_2206_14775
