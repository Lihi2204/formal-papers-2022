module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kentaro Mikami, Tadayoshi Mizutani, Hajime
   Sato, "Application of superalgebra homology groups to distinguish Engel-like structures",
   arXiv:2212.14495, https://arxiv.org/abs/2212.14495. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# Core Definitions for Engel-Like Four-Dimensional Lie Algebras

This module defines Engel-like structures on 4-dimensional Lie algebras over a field `K`
(`engel-like-w3.tex`, Section 1), characteristic subspaces (Section 5), unimodularity, Lie algebra
isomorphism invariance of derived series dimensions, center dimension, unimodularity, and
Engel-like structures, the coordinate 4-dimensional Lie algebra carrier `Lie4`, and the existence
of an adapted basis `(y₁, y₂, y₃, y₄)` with `[y₁, y₂] = y₃` and `[y₁, y₃] = y₄`.
-/

public section

namespace Papers.arxiv_2212_14495

section GeneralLie

variable (K : Type*) {L L₁ L₂ : Type*} [Field K]
variable [LieRing L] [LieAlgebra K L]
variable [LieRing L₁] [LieAlgebra K L₁]
variable [LieRing L₂] [LieAlgebra K L₂]

/-- The `K`-linear span `[D, E]` of all Lie brackets `⁅x, y⁆` with `x ∈ D` and `y ∈ E`. -/
def bracketSpan (D E : Submodule K L) : Submodule K L :=
  Submodule.span K {z : L | ∃ x ∈ D, ∃ y ∈ E, ⁅x, y⁆ = z}

lemma bracketSpan_def (D E : Submodule K L) :
    bracketSpan K D E = Submodule.span K {z : L | ∃ x ∈ D, ∃ y ∈ E, ⁅x, y⁆ = z} := by
  unfold bracketSpan; rfl

lemma bracket_mem_bracketSpan {D E : Submodule K L} {x y : L} (hx : x ∈ D) (hy : y ∈ E) :
    ⁅x, y⁆ ∈ bracketSpan K D E :=
  Submodule.subset_span ⟨x, hx, y, hy, rfl⟩

lemma bracketSpan_le_iff {D E F : Submodule K L} :
    bracketSpan K D E ≤ F ↔ ∀ x ∈ D, ∀ y ∈ E, ⁅x, y⁆ ∈ F := by
  rw [bracketSpan, Submodule.span_le]
  constructor
  · intro h x hx y hy
    exact h ⟨x, hx, y, hy, rfl⟩
  · rintro h _ ⟨x, hx, y, hy, rfl⟩
    exact h x hx y hy

/-- One step of the derived flag of a subspace: `D[2] := D + [D, D]`. -/
def derivedStep (D : Submodule K L) : Submodule K L :=
  D ⊔ bracketSpan K D D

lemma derivedStep_def (D : Submodule K L) :
    derivedStep K D = D ⊔ bracketSpan K D D := by
  unfold derivedStep; rfl

lemma le_derivedStep (D : Submodule K L) : D ≤ derivedStep K D := le_sup_left

lemma bracketSpan_le_derivedStep (D : Submodule K L) :
    bracketSpan K D D ≤ derivedStep K D := le_sup_right

/-- A pair `(L, D)` is an Engel-like (Engel-type) structure on a 4-dimensional Lie algebra `L` if
`dim D = 2`, `dim D[2] = 3` where `D[2] = D + [D, D]`, and `dim D[3] = 4` where
`D[3] = D[2] + [D[2], D[2]]` (`engel-like-w3.tex:260-263`). -/
def IsEngelLike (D : Submodule K L) : Prop :=
  Module.finrank K L = 4 ∧
  Module.finrank K D = 2 ∧
  Module.finrank K (derivedStep K D) = 3 ∧
  Module.finrank K (derivedStep K (derivedStep K D)) = 4

lemma isEngelLike_def (D : Submodule K L) :
    IsEngelLike K D =
      (Module.finrank K L = 4 ∧
       Module.finrank K D = 2 ∧
       Module.finrank K (derivedStep K D) = 3 ∧
       Module.finrank K (derivedStep K (derivedStep K D)) = 4) := by
  unfold IsEngelLike; rfl

/-- The characteristic subspace (characteristic foliation) of a distribution `D ≤ L`:
`Char(D) = {x ∈ D | [x, D[2]] ⊆ D[2]}` (`engel-like-w3.tex:1496-1501`). -/
def charSubspace (D : Submodule K L) : Submodule K L where
  carrier := {x : L | x ∈ D ∧ ∀ y ∈ derivedStep K D, ⁅x, y⁆ ∈ derivedStep K D}
  add_mem' := by
    rintro x y ⟨hxD, hx⟩ ⟨hyD, hy⟩
    refine ⟨D.add_mem hxD hyD, fun z hz ↦ ?_⟩
    rw [add_lie]
    exact (derivedStep K D).add_mem (hx z hz) (hy z hz)
  zero_mem' := ⟨D.zero_mem, fun _ _ ↦ by rw [zero_lie]; exact (derivedStep K D).zero_mem⟩
  smul_mem' := by
    rintro c x ⟨hxD, hx⟩
    refine ⟨D.smul_mem c hxD, fun z hz ↦ ?_⟩
    rw [smul_lie]
    exact (derivedStep K D).smul_mem c (hx z hz)

@[simp]
lemma mem_charSubspace_iff {D : Submodule K L} {x : L} :
    x ∈ charSubspace K D ↔ x ∈ D ∧ ∀ y ∈ derivedStep K D, ⁅x, y⁆ ∈ derivedStep K D := by
  unfold charSubspace; rfl

end GeneralLie

section Unimodular

variable (K : Type*) [Field K]

/-- A finite-dimensional Lie algebra `L` over `K` is unimodular if `tr(ad x) = 0` for all `x`. -/
def IsUnimodular (L : Type*) [LieRing L] [LieAlgebra K L] : Prop :=
  ∀ x : L, LinearMap.trace K L (LieAlgebra.ad K L x) = 0

lemma isUnimodular_def (L : Type*) [LieRing L] [LieAlgebra K L] :
    IsUnimodular K L = (∀ x : L, LinearMap.trace K L (LieAlgebra.ad K L x) = 0) := by
  unfold IsUnimodular; rfl

end Unimodular

section GeneralLieEquiv

variable (K : Type*) {L L₁ L₂ : Type*} [Field K]
variable [LieRing L] [LieAlgebra K L]
variable [LieRing L₁] [LieAlgebra K L₁]
variable [LieRing L₂] [LieAlgebra K L₂]

/-- `bracketSpan` commutes with Lie algebra isomorphisms. -/
lemma map_bracketSpan (e : L₁ ≃ₗ⁅K⁆ L₂) (D E : Submodule K L₁) :
    (bracketSpan K D E).map (e : L₁ →ₗ[K] L₂) =
      bracketSpan K (D.map (e : L₁ →ₗ[K] L₂)) (E.map (e : L₁ →ₗ[K] L₂)) := by
  simp only [bracketSpan, Submodule.map_span]
  congr 1
  ext w
  constructor
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨e x, ⟨x, hx, rfl⟩, e y, ⟨y, hy, rfl⟩, (e.map_lie x y).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨⁅x, y⁆, ⟨x, hx, y, hy, rfl⟩, e.map_lie x y⟩

/-- `derivedStep` commutes with Lie algebra isomorphisms. -/
lemma map_derivedStep (e : L₁ ≃ₗ⁅K⁆ L₂) (D : Submodule K L₁) :
    (derivedStep K D).map (e : L₁ →ₗ[K] L₂) = derivedStep K (D.map (e : L₁ →ₗ[K] L₂)) := by
  simp only [derivedStep, Submodule.map_sup, map_bracketSpan]

/-- Engel-like structures are preserved by Lie algebra isomorphisms. -/
theorem map_isEngelLike (e : L₁ ≃ₗ⁅K⁆ L₂) {D : Submodule K L₁} (hD : IsEngelLike K D) :
    IsEngelLike K (D.map (e : L₁ →ₗ[K] L₂)) := by
  rcases hD with ⟨hL, hD1, hD2, hD3⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← e.toLinearEquiv.finrank_eq]; exact hL
  · rw [← (e.toLinearEquiv.submoduleMap D).finrank_eq]; exact hD1
  · rw [← map_derivedStep, ← (e.toLinearEquiv.submoduleMap (derivedStep K D)).finrank_eq]
    exact hD2
  · rw [← map_derivedStep, ← map_derivedStep,
      ← (e.toLinearEquiv.submoduleMap (derivedStep K (derivedStep K D))).finrank_eq]
    exact hD3

/-- Characteristic subspaces commute with Lie algebra isomorphisms. -/
theorem map_charSubspace (e : L₁ ≃ₗ⁅K⁆ L₂) (D : Submodule K L₁) :
    (charSubspace K D).map (e : L₁ →ₗ[K] L₂) = charSubspace K (D.map (e : L₁ →ₗ[K] L₂)) := by
  ext w
  simp only [Submodule.mem_map, mem_charSubspace_iff]
  constructor
  · rintro ⟨x, ⟨hxD, hx⟩, rfl⟩
    refine ⟨⟨x, hxD, rfl⟩, fun y hy ↦ ?_⟩
    rw [← map_derivedStep] at hy ⊢
    rcases hy with ⟨z, hz, rfl⟩
    exact ⟨⁅x, z⁆, hx z hz, e.map_lie x z⟩
  · rintro ⟨⟨x, hxD, rfl⟩, hw⟩
    refine ⟨x, ⟨hxD, fun z hz ↦ ?_⟩, rfl⟩
    have hz' : e z ∈ derivedStep K (D.map (e : L₁ →ₗ[K] L₂)) := by
      rw [← map_derivedStep]; exact ⟨z, hz, rfl⟩
    have hbr := hw (e z) hz'
    change ⁅e x, e z⁆ ∈ derivedStep K (D.map (e : L₁ →ₗ[K] L₂)) at hbr
    rw [← e.map_lie, ← map_derivedStep] at hbr
    rcases hbr with ⟨u, hu, hu_eq⟩
    exact e.injective hu_eq ▸ hu

/-- Derived series ideals correspond under Lie algebra isomorphisms. -/
lemma map_derivedSeries (e : L₁ ≃ₗ⁅K⁆ L₂) (n : ℕ) :
    (LieAlgebra.derivedSeries K L₁ n : Submodule K L₁).map (e : L₁ →ₗ[K] L₂) =
      (LieAlgebra.derivedSeries K L₂ n : Submodule K L₂) := by
  have h1 := LieIdeal.derivedSeries_map_eq n (f := (e : L₁ →ₗ⁅K⁆ L₂)) e.surjective
  have h2 := LieIdeal.derivedSeries_map_eq n (f := (e.symm : L₂ →ₗ⁅K⁆ L₁)) e.symm.surjective
  ext y
  change (∃ x ∈ LieAlgebra.derivedSeries K L₁ n, e x = y) ↔ y ∈ LieAlgebra.derivedSeries K L₂ n
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [← h1]
    exact LieIdeal.mem_map hx
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    rw [← h2]
    exact LieIdeal.mem_map hy

/-- Derived series dimensions are Lie algebra isomorphism invariants. -/
theorem finrank_derivedSeries_eq (e : L₁ ≃ₗ⁅K⁆ L₂) (n : ℕ) :
    Module.finrank K (LieAlgebra.derivedSeries K L₁ n : Submodule K L₁) =
      Module.finrank K (LieAlgebra.derivedSeries K L₂ n : Submodule K L₂) := by
  have h1 := (e.toLinearEquiv.submoduleMap
    (LieAlgebra.derivedSeries K L₁ n : Submodule K L₁)).finrank_eq
  rw [map_derivedSeries] at h1
  exact h1

/-- The center corresponds under Lie algebra isomorphisms. -/
lemma map_center (e : L₁ ≃ₗ⁅K⁆ L₂) :
    (LieAlgebra.center K L₁ : Submodule K L₁).map (e : L₁ →ₗ[K] L₂) =
      (LieAlgebra.center K L₂ : Submodule K L₂) := by
  ext y
  change (∃ x ∈ LieAlgebra.center K L₁, e x = y) ↔ y ∈ LieAlgebra.center K L₂
  simp only [LieAlgebra.center, LieModule.mem_maxTrivSubmodule]
  constructor
  · rintro ⟨x, hx, rfl⟩ z
    obtain ⟨w, rfl⟩ := e.surjective z
    change ⁅e w, e x⁆ = 0
    rw [← e.map_lie, hx w, map_zero]
  · intro hy
    obtain ⟨x, rfl⟩ := e.surjective y
    refine ⟨x, fun w ↦ ?_, rfl⟩
    apply e.injective
    change e ⁅w, x⁆ = e 0
    rw [e.map_lie, map_zero]
    exact hy (e w)

/-- The dimension of the center is a Lie algebra isomorphism invariant. -/
theorem finrank_center_eq (e : L₁ ≃ₗ⁅K⁆ L₂) :
    Module.finrank K (LieAlgebra.center K L₁ : Submodule K L₁) =
      Module.finrank K (LieAlgebra.center K L₂ : Submodule K L₂) := by
  have h1 := (e.toLinearEquiv.submoduleMap (LieAlgebra.center K L₁ : Submodule K L₁)).finrank_eq
  rw [map_center] at h1
  exact h1

/-- Adjoint operators are conjugate under a Lie algebra isomorphism. -/
lemma ad_conj (e : L₁ ≃ₗ⁅K⁆ L₂) (x : L₁) :
    LieAlgebra.ad K L₂ (e x) =
      e.toLinearEquiv.toLinearMap ∘ₗ LieAlgebra.ad K L₁ x ∘ₗ
        e.symm.toLinearEquiv.toLinearMap := by
  ext y
  simp only [LinearMap.comp_apply, LieAlgebra.ad_apply]
  change ⁅e x, y⁆ = e ⁅x, e.symm y⁆
  rw [e.map_lie, e.apply_symm_apply]

/-- Unimodularity is a Lie algebra isomorphism invariant. -/
theorem isUnimodular_iff (e : L₁ ≃ₗ⁅K⁆ L₂) :
    IsUnimodular K L₁ ↔ IsUnimodular K L₂ := by
  have htr : ∀ x : L₁, LinearMap.trace K L₂ (LieAlgebra.ad K L₂ (e x)) =
      LinearMap.trace K L₁ (LieAlgebra.ad K L₁ x) := by
    intro x
    rw [ad_conj]
    exact LinearMap.trace_conj' (LieAlgebra.ad K L₁ x) e.toLinearEquiv
  constructor
  · intro h y
    obtain ⟨x, rfl⟩ := e.surjective y
    change LinearMap.trace K L₂ (LieAlgebra.ad K L₂ (e x)) = 0
    rw [htr x]
    exact h x
  · intro h x
    rw [← htr x]
    exact h (e x)

/-- Adapted basis existence (`engel-like-w3.tex:264-267`): every Engel-like pair `(L, D)` admits
vectors `y₁, y₂ ∈ D` such that `y₁, y₂, y₃ := ⁅y₁, y₂⁆, y₄ := ⁅y₁, y₃⁆` are linearly independent
(hence form a basis of `L`). -/
theorem exists_adapted_vectors_of_isEngelLike [Module.Finite K L] {D : Submodule K L}
    (hD : IsEngelLike K D) :
    ∃ y₁ ∈ D, ∃ y₂ ∈ D,
      LinearIndependent K ![y₁, y₂, ⁅y₁, y₂⁆, ⁅y₁, ⁅y₁, y₂⁆⁆] := by
  rcases hD with ⟨hL, hD1, hD2, hD3⟩
  let bD : Module.Basis (Fin 2) K D :=
    (Module.finBasis K D).reindex (finCongr hD1)
  let u : L := (bD 0).1
  let v : L := (bD 1).1
  have huD : u ∈ D := (bD 0).2
  have hvD : v ∈ D := (bD 1).2
  have hspanD : Submodule.span K ({u, v} : Set L) = D := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro x (rfl | rfl) <;> assumption
    · intro x hx
      have hrepr := bD.sum_repr ⟨x, hx⟩
      rw [Fin.sum_univ_two] at hrepr
      have hx' : x = bD.repr ⟨x, hx⟩ 0 • u + bD.repr ⟨x, hx⟩ 1 • v :=
        congrArg Subtype.val hrepr.symm
      rw [hx']
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hbrD : bracketSpan K D D ≤ Submodule.span K ({⁅u, v⁆} : Set L) := by
    rw [bracketSpan_le_iff]
    intro x hx y hy
    rw [← hspanD, Submodule.mem_span_pair] at hx hy
    rcases hx with ⟨a₁, a₂, rfl⟩
    rcases hy with ⟨b₁, b₂, rfl⟩
    have hcalc : ⁅a₁ • u + a₂ • v, b₁ • u + b₂ • v⁆ = (a₁ * b₂ - a₂ * b₁) • ⁅u, v⁆ := by
      simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero, zero_add, add_zero]
      rw [← lie_skew u v]
      module
    rw [hcalc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  let w : L := ⁅u, v⁆
  have hD2_eq : derivedStep K D = Submodule.span K ({u, v, w} : Set L) := by
    apply le_antisymm
    · rw [derivedStep, sup_le_iff]
      refine ⟨?_, hbrD.trans (Submodule.span_mono (fun x hx ↦ by simp_all [w]))⟩
      rw [← hspanD]
      exact Submodule.span_mono (fun x hx ↦ by rcases hx with rfl | rfl <;> simp)
    · rw [Submodule.span_le]
      rintro x (rfl | rfl | rfl)
      · exact le_derivedStep K D huD
      · exact le_derivedStep K D hvD
      · exact bracketSpan_le_derivedStep K D (bracket_mem_bracketSpan K huD hvD)
  have hw_not_mem : w ∉ D := by
    intro hw
    have hle : derivedStep K D ≤ D := by
      rw [hD2_eq, Submodule.span_le]
      rintro x (rfl | rfl | rfl) <;> assumption
    have hle_dim := Submodule.finrank_mono hle
    omega
  have huv_li : LinearIndependent K ![u, v] := by
    have hli0 := bD.linearIndependent
    have hcomp : ((Subtype.val : D → L) ∘ (bD : Fin 2 → D)) = ![u, v] := by
      ext i; fin_cases i <;> rfl
    rw [← hcomp]
    exact hli0.map' D.subtype (Submodule.ker_subtype D)
  have huvw_li : LinearIndependent K ![u, v, w] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_three] at hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at hc
    have hc2 : c 2 = 0 := by
      by_contra h2
      have hw_eq : w = (-(c 2)⁻¹ * c 0) • u + (-(c 2)⁻¹ * c 1) • v := by
        have h1 : c 2 • w = -(c 0 • u + c 1 • v) := eq_neg_of_add_eq_zero_right hc
        have h2' := congrArg ((c 2)⁻¹ • ·) h1
        simp only [inv_smul_smul₀ h2] at h2'
        rw [h2']
        module
      apply hw_not_mem
      rw [hw_eq]
      exact D.add_mem (D.smul_mem _ huD) (D.smul_mem _ hvD)
    rw [hc2, zero_smul, add_zero] at hc
    have h01 := Fintype.linearIndependent_iff.mp huv_li ![c 0, c 1]
      (by simpa [Fin.sum_univ_two] using hc)
    intro i; fin_cases i
    · exact h01 0
    · exact h01 1
    · exact hc2
  have hex : ⁅u, w⁆ ∉ derivedStep K D ∨ ⁅v, w⁆ ∉ derivedStep K D := by
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨huw, hvw⟩
    have hle : bracketSpan K (derivedStep K D) (derivedStep K D) ≤ derivedStep K D := by
      rw [bracketSpan_le_iff]
      intro x hx y hy
      rw [hD2_eq] at hx hy
      have hmem : ∀ z ∈ Submodule.span K ({u, v, w} : Set L),
          ∃ a b c : K, z = a • u + b • v + c • w := by
        intro z hz
        rw [Submodule.mem_span_insert] at hz
        rcases hz with ⟨a, z', hz', rfl⟩
        rw [Submodule.mem_span_pair] at hz'
        rcases hz' with ⟨b, c, rfl⟩
        exact ⟨a, b, c, by abel⟩
      rcases hmem x hx with ⟨a₁, b₁, c₁, rfl⟩
      rcases hmem y hy with ⟨a₂, b₂, c₂, rfl⟩
      have hwu : ⁅w, u⁆ ∈ derivedStep K D := by
        rw [← lie_skew]; exact (derivedStep K D).neg_mem huw
      have hwv : ⁅w, v⁆ ∈ derivedStep K D := by
        rw [← lie_skew]; exact (derivedStep K D).neg_mem hvw
      have hvu : ⁅v, u⁆ ∈ derivedStep K D := by
        rw [← lie_skew]; exact (derivedStep K D).neg_mem (bracketSpan_le_derivedStep K D
          (bracket_mem_bracketSpan K huD hvD))
      have huv_m : ⁅u, v⁆ ∈ derivedStep K D :=
        bracketSpan_le_derivedStep K D (bracket_mem_bracketSpan K huD hvD)
      simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero]
      repeat first
        | apply Submodule.add_mem
        | apply Submodule.smul_mem
        | exact (derivedStep K D).zero_mem
        | assumption
    have hD3_le : derivedStep K (derivedStep K D) ≤ derivedStep K D := sup_le le_rfl hle
    have hdim := Submodule.finrank_mono hD3_le
    omega
  have mk_li : ∀ (a b c d : L), LinearIndependent K ![a, b, c] →
      Submodule.span K ({a, b, c} : Set L) = derivedStep K D →
      d ∉ derivedStep K D → LinearIndependent K ![a, b, c, d] := by
    intro a b c d h3 hsp hd
    rw [Fintype.linearIndependent_iff]
    intro f hf
    rw [Fin.sum_univ_four] at hf
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at hf
    have hf3 : f 3 = 0 := by
      by_contra h3z
      have hd_eq : d = (-(f 3)⁻¹ * f 0) • a + (-(f 3)⁻¹ * f 1) • b + (-(f 3)⁻¹ * f 2) • c := by
        have h1 : f 3 • d = -(f 0 • a + f 1 • b + f 2 • c) := eq_neg_of_add_eq_zero_right hf
        have h2 := congrArg ((f 3)⁻¹ • ·) h1
        simp only [inv_smul_smul₀ h3z] at h2
        rw [h2]
        module
      apply hd
      rw [← hsp, hd_eq]
      exact Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    rw [hf3, zero_smul, add_zero] at hf
    have h012 := Fintype.linearIndependent_iff.mp h3 ![f 0, f 1, f 2]
      (by simpa [Fin.sum_univ_three] using hf)
    intro i; fin_cases i
    · exact h012 0
    · exact h012 1
    · exact h012 2
    · exact hf3
  rcases hex with huw | hvw
  · exact ⟨u, huD, v, hvD, mk_li u v w ⁅u, w⁆ huvw_li hD2_eq.symm huw⟩
  · have hvu_eq : ⁅v, u⁆ = -w := by rw [← lie_skew]
    have hli3 : LinearIndependent K ![v, u, -w] := by
      rw [Fintype.linearIndependent_iff]
      intro f hf
      rw [Fin.sum_univ_three] at hf
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, smul_neg] at hf
      have hf' : f 1 • u + f 0 • v + (-f 2) • w = 0 := by
        rw [neg_smul]; convert hf using 1; abel
      have h012 := Fintype.linearIndependent_iff.mp huvw_li ![f 1, f 0, -f 2]
        (by simpa [Fin.sum_univ_three] using hf')
      intro i; fin_cases i
      · exact h012 1
      · exact h012 0
      · exact neg_eq_zero.mp (h012 2)
    have hsp3 : Submodule.span K ({v, u, -w} : Set L) = derivedStep K D := by
      rw [hD2_eq]
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro x (rfl | rfl | rfl)
        · exact Submodule.subset_span (by simp)
        · exact Submodule.subset_span (by simp)
        · exact Submodule.neg_mem _ (Submodule.subset_span (by simp))
      · rw [Submodule.span_le]
        rintro x (rfl | rfl | rfl)
        · exact Submodule.subset_span (by simp)
        · exact Submodule.subset_span (by simp)
        · have : w = -(-w) := (neg_neg w).symm
          rw [this]
          exact Submodule.neg_mem _ (Submodule.subset_span (by simp))
    have hneg_vw : -⁅v, w⁆ ∉ derivedStep K D :=
      fun h ↦ hvw (neg_neg ⁅v, w⁆ ▸ (derivedStep K D).neg_mem h)
    refine ⟨v, hvD, u, huD, ?_⟩
    rw [hvu_eq, lie_neg]
    exact mk_li v u (-w) (-⁅v, w⁆) hli3 hsp3 hneg_vw

end GeneralLieEquiv

/-! ### Coordinate 4-Dimensional Lie Algebra Carrier (`Lie4`) -/

section CoordinateLie4

variable {K : Type*} [CommRing K]

/-- Structure constants for a skew-symmetric bilinear bracket on `K⁴`, indexed by the 6 unordered
basis pairs `(1,2), (1,3), (1,4), (2,3), (2,4), (3,4)` (0-indexed: `(0,1)..(2,3)`). -/
structure StructConst4 (K : Type*) where
  /-- Bracket `[y₁, y₂]`. -/
  c12 : Fin 4 → K
  /-- Bracket `[y₁, y₃]`. -/
  c13 : Fin 4 → K
  /-- Bracket `[y₁, y₄]`. -/
  c14 : Fin 4 → K
  /-- Bracket `[y₂, y₃]`. -/
  c23 : Fin 4 → K
  /-- Bracket `[y₂, y₄]`. -/
  c24 : Fin 4 → K
  /-- Bracket `[y₃, y₄]`. -/
  c34 : Fin 4 → K

/-- Pairwise bracket of standard basis vectors `e_i, e_j` in `K⁴` for structure constants `c`. -/
@[expose] def StructConst4.basisBracket (c : StructConst4 K) (i j : Fin 4) : Fin 4 → K :=
  match i.1, j.1 with
  | 0, 1 => c.c12
  | 1, 0 => -c.c12
  | 0, 2 => c.c13
  | 2, 0 => -c.c13
  | 0, 3 => c.c14
  | 3, 0 => -c.c14
  | 1, 2 => c.c23
  | 2, 1 => -c.c23
  | 1, 3 => c.c24
  | 3, 1 => -c.c24
  | 2, 3 => c.c34
  | 3, 2 => -c.c34
  | _, _ => 0

lemma StructConst4.basisBracket_self (c : StructConst4 K) (i : Fin 4) :
    c.basisBracket i i = 0 := by
  fin_cases i <;> rfl

lemma StructConst4.basisBracket_skew (c : StructConst4 K) (i j : Fin 4) :
    c.basisBracket j i = -c.basisBracket i j := by
  fin_cases i <;> fin_cases j <;> simp [StructConst4.basisBracket]

/-- Bilinear bracket on `Fin 4 → K` defined by `StructConst4 K`. -/
@[expose] def StructConst4.bracket (c : StructConst4 K) (x y : Fin 4 → K) : Fin 4 → K :=
  fun k ↦
    (x 0 * y 1 - x 1 * y 0) * c.c12 k +
    (x 0 * y 2 - x 2 * y 0) * c.c13 k +
    (x 0 * y 3 - x 3 * y 0) * c.c14 k +
    (x 1 * y 2 - x 2 * y 1) * c.c23 k +
    (x 1 * y 3 - x 3 * y 1) * c.c24 k +
    (x 2 * y 3 - x 3 * y 2) * c.c34 k

lemma StructConst4.bracket_apply (c : StructConst4 K) (x y : Fin 4 → K) (k : Fin 4) :
    c.bracket x y k =
      (x 0 * y 1 - x 1 * y 0) * c.c12 k +
      (x 0 * y 2 - x 2 * y 0) * c.c13 k +
      (x 0 * y 3 - x 3 * y 0) * c.c14 k +
      (x 1 * y 2 - x 2 * y 1) * c.c23 k +
      (x 1 * y 3 - x 3 * y 1) * c.c24 k +
      (x 2 * y 3 - x 3 * y 2) * c.c34 k := rfl

lemma StructConst4.bracket_self (c : StructConst4 K) (x : Fin 4 → K) :
    c.bracket x x = 0 := by
  ext k; simp only [StructConst4.bracket_apply, Pi.zero_apply]; ring

lemma StructConst4.bracket_add_left (c : StructConst4 K) (x y z : Fin 4 → K) :
    c.bracket (x + y) z = c.bracket x z + c.bracket y z := by
  ext k; simp only [StructConst4.bracket_apply, Pi.add_apply]; ring

lemma StructConst4.bracket_add_right (c : StructConst4 K) (x y z : Fin 4 → K) :
    c.bracket x (y + z) = c.bracket x y + c.bracket x z := by
  ext k; simp only [StructConst4.bracket_apply, Pi.add_apply]; ring

lemma StructConst4.bracket_smul_left (c : StructConst4 K) (a : K) (x y : Fin 4 → K) :
    c.bracket (a • x) y = a • c.bracket x y := by
  ext k; simp only [StructConst4.bracket_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma StructConst4.bracket_smul_right (c : StructConst4 K) (a : K) (x y : Fin 4 → K) :
    c.bracket x (a • y) = a • c.bracket x y := by
  ext k; simp only [StructConst4.bracket_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma StructConst4.bracket_neg_left (c : StructConst4 K) (x y : Fin 4 → K) :
    c.bracket (-x) y = -c.bracket x y := by
  ext k; simp only [StructConst4.bracket_apply, Pi.neg_apply]; ring

lemma StructConst4.bracket_zero_left (c : StructConst4 K) (y : Fin 4 → K) :
    c.bracket 0 y = 0 := by
  ext k; simp only [StructConst4.bracket_apply, Pi.zero_apply]; ring

lemma StructConst4.bracket_skew (c : StructConst4 K) (x y : Fin 4 → K) :
    c.bracket y x = -c.bracket x y := by
  ext k; simp only [StructConst4.bracket_apply, Pi.neg_apply]; ring

/-- Standard basis vector `e_i` of `Fin 4 → K`. -/
@[expose] def stdVec (i : Fin 4) : Fin 4 → K := Pi.single i 1

@[simp] lemma stdVec_apply (i j : Fin 4) :
    (stdVec i : Fin 4 → K) j = if j = i then 1 else 0 :=
  Pi.single_apply ..

lemma StructConst4.bracket_stdVec (c : StructConst4 K) (i j : Fin 4) :
    c.bracket (stdVec i) (stdVec j) = c.basisBracket i j := by
  fin_cases i <;> fin_cases j <;>
    (ext k; simp [StructConst4.bracket_apply, StructConst4.basisBracket, stdVec])

/-- The Jacobi identity for `StructConst4 K` (on the 4 triples `(0,1,2), (0,1,3), (0,2,3),
(1,2,3)`). -/
def StructConst4.IsJacobi (c : StructConst4 K) : Prop :=
  (∀ k : Fin 4,
    (c.bracket c.c12 (stdVec 2) + c.bracket c.c23 (stdVec 0) +
      c.bracket (-c.c13) (stdVec 1)) k = 0) ∧
  (∀ k : Fin 4,
    (c.bracket c.c12 (stdVec 3) + c.bracket c.c24 (stdVec 0) +
      c.bracket (-c.c14) (stdVec 1)) k = 0) ∧
  (∀ k : Fin 4,
    (c.bracket c.c13 (stdVec 3) + c.bracket c.c34 (stdVec 0) +
      c.bracket (-c.c14) (stdVec 2)) k = 0) ∧
  (∀ k : Fin 4,
    (c.bracket c.c23 (stdVec 3) + c.bracket c.c34 (stdVec 1) +
      c.bracket (-c.c24) (stdVec 2)) k = 0)

lemma StructConst4.isJacobi_def (c : StructConst4 K) :
    c.IsJacobi =
      ((∀ k : Fin 4,
          (c.bracket c.c12 (stdVec 2) + c.bracket c.c23 (stdVec 0) +
            c.bracket (-c.c13) (stdVec 1)) k = 0) ∧
       (∀ k : Fin 4,
          (c.bracket c.c12 (stdVec 3) + c.bracket c.c24 (stdVec 0) +
            c.bracket (-c.c14) (stdVec 1)) k = 0) ∧
       (∀ k : Fin 4,
          (c.bracket c.c13 (stdVec 3) + c.bracket c.c34 (stdVec 0) +
            c.bracket (-c.c14) (stdVec 2)) k = 0) ∧
       (∀ k : Fin 4,
          (c.bracket c.c23 (stdVec 3) + c.bracket c.c34 (stdVec 1) +
            c.bracket (-c.c24) (stdVec 2)) k = 0)) := by
  unfold StructConst4.IsJacobi; rfl

private def jacobiExpr (c : StructConst4 K) (x y z : Fin 4 → K) : Fin 4 → K :=
  c.bracket (c.bracket x y) z + c.bracket (c.bracket y z) x + c.bracket (c.bracket z x) y

private lemma jacobiExpr_cycle (c : StructConst4 K) (x y z : Fin 4 → K) :
    jacobiExpr c y z x = jacobiExpr c x y z := by
  simp only [jacobiExpr]; abel

private lemma jacobiExpr_swap12 (c : StructConst4 K) (x y z : Fin 4 → K) :
    jacobiExpr c y x z = -jacobiExpr c x y z := by
  simp only [jacobiExpr]
  rw [c.bracket_skew x y, c.bracket_neg_left, c.bracket_skew z y, c.bracket_neg_left,
    c.bracket_skew x z, c.bracket_neg_left]
  abel

private lemma jacobiExpr_self12 (c : StructConst4 K) (x z : Fin 4 → K) :
    jacobiExpr c x x z = 0 := by
  simp only [jacobiExpr, c.bracket_self, c.bracket_zero_left, zero_add]
  rw [c.bracket_skew x z, c.bracket_neg_left, add_neg_cancel]

lemma StructConst4.jacobi_stdVec {c : StructConst4 K} (hc : c.IsJacobi) (i j l : Fin 4) :
    c.bracket (c.bracket (stdVec i) (stdVec j)) (stdVec l) +
    c.bracket (c.bracket (stdVec j) (stdVec l)) (stdVec i) +
    c.bracket (c.bracket (stdVec l) (stdVec i)) (stdVec j) = 0 := by
  change jacobiExpr c (stdVec i) (stdVec j) (stdVec l) = 0
  rcases hc with ⟨h012, h013, h023, h123⟩
  have h012' : jacobiExpr c (stdVec 0) (stdVec 1) (stdVec 2) = 0 := by
    simp only [jacobiExpr, StructConst4.bracket_stdVec, StructConst4.basisBracket]
    exact funext h012
  have h013' : jacobiExpr c (stdVec 0) (stdVec 1) (stdVec 3) = 0 := by
    simp only [jacobiExpr, StructConst4.bracket_stdVec, StructConst4.basisBracket]
    exact funext h013
  have h023' : jacobiExpr c (stdVec 0) (stdVec 2) (stdVec 3) = 0 := by
    simp only [jacobiExpr, StructConst4.bracket_stdVec, StructConst4.basisBracket]
    exact funext h023
  have h123' : jacobiExpr c (stdVec 1) (stdVec 2) (stdVec 3) = 0 := by
    simp only [jacobiExpr, StructConst4.bracket_stdVec, StructConst4.basisBracket]
    exact funext h123
  have hord : ∀ a b d : Fin 4, a < b → b < d →
      jacobiExpr c (stdVec a) (stdVec b) (stdVec d) = 0 := by
    intro a b d hab hbd
    fin_cases a <;> fin_cases b <;> fin_cases d <;> simp_all
  have hdistinct : ∀ a b d : Fin 4, a ≠ b → b ≠ d → a ≠ d →
      jacobiExpr c (stdVec a) (stdVec b) (stdVec d) = 0 := by
    intro a b d hab hbd had
    have hsort : ∀ x y z : Fin 4, x < y → y ≠ z → x ≠ z →
        jacobiExpr c (stdVec x) (stdVec y) (stdVec z) = 0 := by
      intro x y z hxy hyz hxz
      rcases lt_or_gt_of_ne hyz with hyz' | hyz'
      · exact hord x y z hxy hyz'
      · rcases lt_or_gt_of_ne hxz with hxz' | hxz'
        · rw [← jacobiExpr_cycle, jacobiExpr_swap12, jacobiExpr_cycle, hord x z y hxz' hyz',
            neg_zero]
        · rw [← jacobiExpr_cycle, ← jacobiExpr_cycle, hord z x y hxz' hxy]
    rcases lt_or_gt_of_ne hab with hab' | hab'
    · exact hsort a b d hab' hbd had
    · rw [jacobiExpr_swap12, hsort b a d hab' had hbd, neg_zero]
  by_cases hij : i = j
  · subst hij; exact jacobiExpr_self12 c _ _
  by_cases hjl : j = l
  · subst hjl; rw [← jacobiExpr_cycle, jacobiExpr_self12]
  by_cases hil : i = l
  · subst hil; rw [jacobiExpr_cycle, jacobiExpr_self12]
  exact hdistinct i j l hij hjl hil

/-- Full trilinear Jacobi identity from `StructConst4.IsJacobi`. -/
lemma StructConst4.jacobi {c : StructConst4 K} (hc : c.IsJacobi) (x y z : Fin 4 → K) :
    c.bracket x (c.bracket y z) = c.bracket (c.bracket x y) z + c.bracket y (c.bracket x z) := by
  have hbasis : ∀ i j l : Fin 4,
      c.bracket (stdVec i) (c.bracket (stdVec j) (stdVec l)) =
      c.bracket (c.bracket (stdVec i) (stdVec j)) (stdVec l) +
      c.bracket (stdVec j) (c.bracket (stdVec i) (stdVec l)) := by
    intro i j l
    have hj := StructConst4.jacobi_stdVec hc i j l
    have h1 : c.bracket (c.bracket (stdVec j) (stdVec l)) (stdVec i) =
        -c.bracket (stdVec i) (c.bracket (stdVec j) (stdVec l)) := c.bracket_skew _ _
    have h2 : c.bracket (c.bracket (stdVec l) (stdVec i)) (stdVec j) =
        c.bracket (stdVec j) (c.bracket (stdVec i) (stdVec l)) := by
      rw [c.bracket_skew (stdVec i) (stdVec l), c.bracket_neg_left, c.bracket_skew, neg_neg]
    rw [h1, h2] at hj
    ext k
    have hjk := congrFun hj k
    simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hjk ⊢
    linear_combination -hjk
  have hsum : ∀ v : Fin 4 → K, v = ∑ i : Fin 4, v i • stdVec i := by
    intro v; ext k; simp [stdVec, Pi.single_apply]
  have hbr_sum_l : ∀ (f : Fin 4 → Fin 4 → K) (v : Fin 4 → K),
      c.bracket (∑ i, f i) v = ∑ i, c.bracket (f i) v := by
    intro f v; simp only [Fin.sum_univ_four, c.bracket_add_left]
  have hbr_sum_r : ∀ (v : Fin 4 → K) (f : Fin 4 → Fin 4 → K),
      c.bracket v (∑ i, f i) = ∑ i, c.bracket v (f i) := by
    intro v f; simp only [Fin.sum_univ_four, c.bracket_add_right]
  conv_lhs => rw [hsum x, hsum y, hsum z]
  conv_rhs => rw [hsum x, hsum y, hsum z]
  simp only [hbr_sum_l, hbr_sum_r, c.bracket_smul_left, c.bracket_smul_right]
  have hswap :
      (∑ j : Fin 4, ∑ i : Fin 4, ∑ l : Fin 4,
        y j • x i • z l • c.bracket (stdVec j) (c.bracket (stdVec i) (stdVec l))) =
      ∑ i : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
        x i • y j • z l • c.bracket (stdVec j) (c.bracket (stdVec i) (stdVec l)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun l _ ↦ ?_
    rw [smul_comm]
  calc
    ∑ i : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
        x i • y j • z l • c.bracket (stdVec i) (c.bracket (stdVec j) (stdVec l))
      = ∑ i : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
          (x i • y j • z l • c.bracket (c.bracket (stdVec i) (stdVec j)) (stdVec l) +
           x i • y j • z l • c.bracket (stdVec j) (c.bracket (stdVec i) (stdVec l))) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun l _ ↦ ?_
        rw [hbasis i j l, smul_add, smul_add, smul_add]
    _ = (∑ i : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
          x i • y j • z l • c.bracket (c.bracket (stdVec i) (stdVec j)) (stdVec l)) +
        (∑ i : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
          x i • y j • z l • c.bracket (stdVec j) (c.bracket (stdVec i) (stdVec l))) := by
        simp only [Finset.sum_add_distrib]
    _ = (∑ i : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
          x i • y j • z l • c.bracket (c.bracket (stdVec i) (stdVec j)) (stdVec l)) +
        (∑ j : Fin 4, ∑ i : Fin 4, ∑ l : Fin 4,
          y j • x i • z l • c.bracket (stdVec j) (c.bracket (stdVec i) (stdVec l))) := by
        rw [hswap]

/-- The 4-dimensional Lie algebra on `Fin 4 → K` determined by structure constants `c` satisfying
`hc : c.IsJacobi`. -/
@[ext]
structure Lie4 (c : StructConst4 K) (hc : c.IsJacobi) where
  /-- Coordinate vector in `Fin 4 → K`. -/
  val : Fin 4 → K

instance (c : StructConst4 K) (hc : c.IsJacobi) : AddCommGroup (Lie4 c hc) where
  add x y := ⟨x.val + y.val⟩
  add_assoc x y z := by ext k; exact add_assoc (x.val k) (y.val k) (z.val k)
  zero := ⟨0⟩
  zero_add x := by ext k; exact zero_add (x.val k)
  add_zero x := by ext k; exact add_zero (x.val k)
  nsmul n x := ⟨n • x.val⟩
  nsmul_zero x := by ext k; exact zero_nsmul (x.val k)
  nsmul_succ n x := by ext k; exact succ_nsmul (x.val k) n
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  sub_eq_add_neg x y := by ext k; exact sub_eq_add_neg (x.val k) (y.val k)
  zsmul n x := ⟨n • x.val⟩
  zsmul_zero' x := by ext k; exact zero_zsmul (x.val k)
  zsmul_succ' n x := by ext k; exact SubNegMonoid.zsmul_succ' n (x.val k)
  zsmul_neg' n x := by ext k; exact SubNegMonoid.zsmul_neg' n (x.val k)
  neg_add_cancel x := by ext k; exact neg_add_cancel (x.val k)
  add_comm x y := by ext k; exact add_comm (x.val k) (y.val k)

instance (c : StructConst4 K) (hc : c.IsJacobi) : Module K (Lie4 c hc) where
  smul a x := ⟨a • x.val⟩
  one_smul x := by ext k; exact one_mul (x.val k)
  mul_smul a b x := by ext k; exact mul_assoc a b (x.val k)
  smul_zero a := by ext k; exact mul_zero a
  smul_add a x y := by ext k; exact mul_add a (x.val k) (y.val k)
  add_smul a b x := by ext k; exact add_mul a b (x.val k)
  zero_smul x := by ext k; exact zero_mul (x.val k)

instance (c : StructConst4 K) (hc : c.IsJacobi) : LieRing (Lie4 c hc) where
  bracket x y := ⟨c.bracket x.val y.val⟩
  add_lie x y z := by ext k; exact congrFun (c.bracket_add_left x.val y.val z.val) k
  lie_add x y z := by ext k; exact congrFun (c.bracket_add_right x.val y.val z.val) k
  lie_self x := by ext k; exact congrFun (c.bracket_self x.val) k
  leibniz_lie x y z := by ext k; exact congrFun (StructConst4.jacobi hc x.val y.val z.val) k

instance (c : StructConst4 K) (hc : c.IsJacobi) : LieAlgebra K (Lie4 c hc) where
  lie_smul a x y := by ext k; exact congrFun (c.bracket_smul_right a x.val y.val) k

@[simp] lemma Lie4.val_zero {c : StructConst4 K} {hc : c.IsJacobi} :
    (0 : Lie4 c hc).val = 0 := rfl
@[simp] lemma Lie4.val_add {c : StructConst4 K} {hc : c.IsJacobi} (x y : Lie4 c hc) :
    (x + y).val = x.val + y.val := rfl
@[simp] lemma Lie4.val_neg {c : StructConst4 K} {hc : c.IsJacobi} (x : Lie4 c hc) :
    (-x).val = -x.val := rfl
@[simp] lemma Lie4.val_sub {c : StructConst4 K} {hc : c.IsJacobi} (x y : Lie4 c hc) :
    (x - y).val = x.val - y.val := rfl
@[simp] lemma Lie4.val_smul {c : StructConst4 K} {hc : c.IsJacobi} (a : K) (x : Lie4 c hc) :
    (a • x).val = a • x.val := rfl
@[simp] lemma Lie4.val_lie {c : StructConst4 K} {hc : c.IsJacobi} (x y : Lie4 c hc) :
    ⁅x, y⁆.val = c.bracket x.val y.val := rfl

/-- Linear equivalence between `Lie4 c hc` and `Fin 4 → K`. -/
@[expose] def Lie4.toPiEquiv (c : StructConst4 K) (hc : c.IsJacobi) :
    Lie4 c hc ≃ₗ[K] (Fin 4 → K) where
  toFun := Lie4.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨v⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The standard basis `(y₁, y₂, y₃, y₄)` of `Lie4 c hc`. -/
noncomputable def Lie4.basis (c : StructConst4 K) (hc : c.IsJacobi) :
    Module.Basis (Fin 4) K (Lie4 c hc) :=
  (Pi.basisFun K (Fin 4)).map (Lie4.toPiEquiv c hc).symm

@[simp]
lemma Lie4.basis_val (c : StructConst4 K) (hc : c.IsJacobi) (i : Fin 4) :
    (Lie4.basis c hc i).val = stdVec i := by
  unfold Lie4.basis
  simp [Lie4.toPiEquiv, stdVec]

end CoordinateLie4

section CoordinateLie4Field

variable {K : Type*} [Field K]

lemma Lie4.finrank (c : StructConst4 K) (hc : c.IsJacobi) :
    Module.finrank K (Lie4 c hc) = 4 := by
  rw [(Lie4.toPiEquiv c hc).finrank_eq, Module.finrank_fin_fun]

instance (c : StructConst4 K) (hc : c.IsJacobi) :
    Module.Finite K (Lie4 c hc) :=
  Module.Finite.equiv (Lie4.toPiEquiv c hc).symm

/-- The canonical 2-plane `D = span {y₁, y₂}` in `Lie4 c hc`. -/
noncomputable def Lie4.canonicalD (c : StructConst4 K) (hc : c.IsJacobi) :
    Submodule K (Lie4 c hc) :=
  Submodule.span K {Lie4.basis c hc 0, Lie4.basis c hc 1}

lemma Lie4.canonicalD_def (c : StructConst4 K) (hc : c.IsJacobi) :
    Lie4.canonicalD c hc = Submodule.span K {Lie4.basis c hc 0, Lie4.basis c hc 1} := by
  unfold Lie4.canonicalD; rfl

/-- Any adapted `StructConst4 K` (with `[y₁, y₂] = y₃` and `[y₁, y₃] = y₄`) makes
`(Lie4 c hc, canonicalD)` an Engel-like structure. -/
theorem Lie4.isEngelLike_canonicalD {c : StructConst4 K} (hc : c.IsJacobi)
    (h12 : c.c12 = stdVec 2) (h13 : c.c13 = stdVec 3) :
    IsEngelLike K (Lie4.canonicalD c hc) := by
  let b := Lie4.basis c hc
  have hb01 : ⁅b 0, b 1⁆ = b 2 := by
    ext k; simp [b, StructConst4.bracket_stdVec, StructConst4.basisBracket, h12]
  have hb02 : ⁅b 0, b 2⁆ = b 3 := by
    ext k; simp [b, StructConst4.bracket_stdVec, StructConst4.basisBracket, h13]
  have hD : Lie4.canonicalD c hc = Submodule.span K (Set.range ![b 0, b 1]) := by
    unfold Lie4.canonicalD
    congr 1; ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, b]
    tauto
  have hD_dim : Module.finrank K (Lie4.canonicalD c hc) = 2 := by
    rw [hD]
    have hli : LinearIndependent K ![b 0, b 1] := by
      have hcomp : (b : Fin 4 → Lie4 c hc) ∘ (![0, 1] : Fin 2 → Fin 4) = ![b 0, b 1] := by
        ext i; fin_cases i <;> rfl
      rw [← hcomp]
      exact b.linearIndependent.comp _ (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hD2_eq : derivedStep K (Lie4.canonicalD c hc) =
      Submodule.span K (Set.range ![b 0, b 1, b 2]) := by
    apply le_antisymm
    · rw [derivedStep, sup_le_iff]
      refine ⟨?_, ?_⟩
      · rw [Lie4.canonicalD, Submodule.span_le]
        rintro x (rfl | rfl)
        · exact Submodule.subset_span ⟨0, rfl⟩
        · exact Submodule.subset_span ⟨1, rfl⟩
      · rw [bracketSpan_le_iff]
        intro x hx y hy
        rw [Lie4.canonicalD, Submodule.mem_span_pair] at hx hy
        rcases hx with ⟨a₁, a₂, rfl⟩
        rcases hy with ⟨b₁, b₂, rfl⟩
        have hbr : ⁅a₁ • b 0 + a₂ • b 1, b₁ • b 0 + b₂ • b 1⁆ =
            (a₁ * b₂ - a₂ * b₁) • b 2 := by
          simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero, zero_add, add_zero]
          rw [← lie_skew (b 1) (b 0), hb01]
          module
        rw [hbr]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact le_derivedStep K _ (Submodule.subset_span (by simp [b]))
      · exact le_derivedStep K _ (Submodule.subset_span (by simp [b]))
      · rw [← hb01]
        exact bracketSpan_le_derivedStep K _
          (bracket_mem_bracketSpan K (Submodule.subset_span (by simp [b]))
            (Submodule.subset_span (by simp [b])))
  have hD2_dim : Module.finrank K (derivedStep K (Lie4.canonicalD c hc)) = 3 := by
    rw [hD2_eq]
    have hli : LinearIndependent K ![b 0, b 1, b 2] := by
      have hcomp : (b : Fin 4 → Lie4 c hc) ∘ (![0, 1, 2] : Fin 3 → Fin 4) = ![b 0, b 1, b 2] := by
        ext i; fin_cases i <;> rfl
      rw [← hcomp]
      exact b.linearIndependent.comp _ (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hD3_eq : derivedStep K (derivedStep K (Lie4.canonicalD c hc)) = ⊤ := by
    rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact le_derivedStep K _ (le_derivedStep K _ (Submodule.subset_span (by simp [b])))
    · exact le_derivedStep K _ (le_derivedStep K _ (Submodule.subset_span (by simp [b])))
    · exact le_derivedStep K _ (by rw [hD2_eq]; exact Submodule.subset_span ⟨2, rfl⟩)
    · change b 3 ∈ derivedStep K (derivedStep K (Lie4.canonicalD c hc))
      rw [← hb02]
      exact bracketSpan_le_derivedStep K _
        (bracket_mem_bracketSpan K (by rw [hD2_eq]; exact Submodule.subset_span ⟨0, rfl⟩)
          (by rw [hD2_eq]; exact Submodule.subset_span ⟨2, rfl⟩))
  refine ⟨Lie4.finrank c hc, hD_dim, hD2_dim, ?_⟩
  rw [hD3_eq, finrank_top, Lie4.finrank]

/-- Construct a `LieEquiv` between two `Lie4` algebras from an invertible `4×4` matrix `M`
(where column `j` is the image of basis vector `y_j`) preserving all 6 basis brackets. -/
noncomputable def Lie4.equivOfMatrix
    {c₁ c₂ : StructConst4 K} (hc₁ : c₁.IsJacobi) (hc₂ : c₂.IsJacobi)
    (M : Matrix (Fin 4) (Fin 4) K) (hdet : IsUnit M.det)
    (hbr : ∀ i j : Fin 4, i < j →
      c₂.bracket (M.mulVec (stdVec i)) (M.mulVec (stdVec j)) =
        M.mulVec (c₁.basisBracket i j)) :
    Lie4 c₁ hc₁ ≃ₗ⁅K⁆ Lie4 c₂ hc₂ := by
  have hbr_all : ∀ i j : Fin 4,
      c₂.bracket (M.mulVec (stdVec i)) (M.mulVec (stdVec j)) =
        M.mulVec (c₁.basisBracket i j) := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact hbr i j hij
    · rw [c₂.bracket_self, c₁.basisBracket_self, Matrix.mulVec_zero]
    · rw [c₂.bracket_skew, hbr j i hij, c₁.basisBracket_skew, Matrix.mulVec_neg, neg_neg]
  exact
    { toFun := fun x ↦ ⟨M.mulVec x.val⟩
      invFun := fun y ↦ ⟨M⁻¹.mulVec y.val⟩
      map_add' := fun x y ↦ by ext k; exact congrFun (Matrix.mulVec_add M x.val y.val) k
      map_smul' := fun a x ↦ by ext k; exact congrFun (Matrix.mulVec_smul M a x.val) k
      left_inv := fun x ↦ by
        ext k
        simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]
      right_inv := fun y ↦ by
        ext k
        simp only [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]
      map_lie' := by
        intro x y
        ext k
        simp only [Lie4.val_lie]
        have hsum : ∀ v : Fin 4 → K, v = ∑ i : Fin 4, v i • stdVec i := by
          intro v; ext m; simp [stdVec, Pi.single_apply]
        have h1 : c₂.bracket (M.mulVec x.val) (M.mulVec y.val) =
            M.mulVec (c₁.bracket x.val y.val) := by
          conv_lhs => rw [hsum x.val, hsum y.val]
          conv_rhs => rw [hsum x.val, hsum y.val]
          have hml : ∀ (f : Fin 4 → Fin 4 → K),
              M.mulVec (∑ i, f i) = ∑ i, M.mulVec (f i) := by
            intro f; simp [Fin.sum_univ_four, Matrix.mulVec_add]
          have hbl : ∀ (f : Fin 4 → Fin 4 → K) (v : Fin 4 → K),
              c₂.bracket (∑ i, f i) v = ∑ i, c₂.bracket (f i) v := by
            intro f v; simp [Fin.sum_univ_four, c₂.bracket_add_left]
          have hbr' : ∀ (v : Fin 4 → K) (f : Fin 4 → Fin 4 → K),
              c₂.bracket v (∑ i, f i) = ∑ i, c₂.bracket v (f i) := by
            intro v f; simp [Fin.sum_univ_four, c₂.bracket_add_right]
          have hbl1 : ∀ (f : Fin 4 → Fin 4 → K) (v : Fin 4 → K),
              c₁.bracket (∑ i, f i) v = ∑ i, c₁.bracket (f i) v := by
            intro f v; simp [Fin.sum_univ_four, c₁.bracket_add_left]
          have hbr1 : ∀ (v : Fin 4 → K) (f : Fin 4 → Fin 4 → K),
              c₁.bracket v (∑ i, f i) = ∑ i, c₁.bracket v (f i) := by
            intro v f; simp [Fin.sum_univ_four, c₁.bracket_add_right]
          simp only [hml, hbl, hbr', hbl1, hbr1, Matrix.mulVec_smul,
            c₂.bracket_smul_left, c₂.bracket_smul_right,
            c₁.bracket_smul_left, c₁.bracket_smul_right]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [c₁.bracket_stdVec, hbr_all i j]
        exact congrFun h1.symm k }

/-- Trace of `ad x` on `Lie4 c hc` in terms of `c.bracket`. -/
lemma Lie4.trace_ad {c : StructConst4 K} (hc : c.IsJacobi)
    (x : Lie4 c hc) :
    LinearMap.trace K (Lie4 c hc) (LieAlgebra.ad K (Lie4 c hc) x) =
      ∑ j : Fin 4, c.bracket x.val (stdVec j) j := by
  let e := Lie4.toPiEquiv c hc
  rw [← LinearMap.trace_conj' (LieAlgebra.ad K (Lie4 c hc) x) e]
  rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K (Fin 4)), Matrix.trace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr,
    LinearEquiv.conj_apply, LinearMap.comp_apply, LieAlgebra.ad_apply]
  rfl

end CoordinateLie4Field

end Papers.arxiv_2212_14495
