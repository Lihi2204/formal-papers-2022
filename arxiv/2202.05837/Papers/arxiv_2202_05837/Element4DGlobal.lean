module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shangyou Zhang, "The nodal basis of
   $C^m$-$P_{k}^{(3)}$ and $C^m$-$P_{k}^{(4)}$ finite elements on tetrahedral and 4D simplicial
   grids", arXiv:2202.05837, https://arxiv.org/abs/2202.05837. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2202_05837.Element4DLocal
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import PaperLib.NumericalAnalysis.FiniteElement.PolynomialInverse
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.AffineSpace.Combination
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Global 4D $C^m$-$P_k^{(4)}$ Finite Element Space, $C^m(\Omega)$ Conformity, and $L^2(\Omega)$

Formalizes Section 3 global results of `main.tex`:
equivariant global compatibility `IsDofCompatible4D` of local 4D $C^m$-$P_k^{(4)}$ degrees of
freedom across shared vertices, edges, face-triangles, and face-tetrahedra; nodal basis expansion
`poly_eq_sum_dof4DLM_nodalBasis4D`; the global finite element space `feSpace4D`; gluing of
compatible polynomial pieces (`gluedGridFun_mem_feSpace4D`); Theorem 3.2 (`theorem3_2_contDiffOn`,
`theorem3_2_memLp_of_isBounded`, and `theorem3_2_memLp`) under standard Lean axioms; and a
non-polynomial `witnessSimplex4D` element.

## Main declarations

* `Papers.arxiv_2202_05837.IsDofCompatible4D`: equivariant 4D DOF compatibility across all shared
  sub-simplices (`0`, `1`, `2`, `3`-faces).
* `Papers.arxiv_2202_05837.poly_eq_sum_dof4DLM_nodalBasis4D`, `feSpace4D`,
  `gluedGridFun_mem_feSpace4D`: nodal expansion, global space `feSpace4D`, and gluing.
* `Papers.arxiv_2202_05837.theorem3_2_contDiffOn`, `theorem3_2_memLp_of_isBounded`,
  `theorem3_2_memLp`: Theorem 3.2 establishing $V_h \subset C^m(\Omega)$ and
  $V_h \subset L^2(\Omega)$.
* `Papers.arxiv_2202_05837.witnessPoly4D`, `witnessFeFun4D`, `exists_nonpoly_mem_feSpace4D`:
  non-polynomial global $C^m$-$P_k^{(4)}$ element on `witnessSimplex4D`.

## Source correspondence

* `main.tex`: Section 3, Theorem 3.2 (lines 571--579).

## Formalization Notes
See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2202_05837

open Filter Function MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace Topology

private lemma natCast_le_infty4G (n : ℕ) : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω) :=
  WithTop.coe_le_coe.mpr le_top

/-! ### 1. Global 4D DOF Compatibility, Nodal Basis Expansion, and `feSpace4D` -/

/-- Equivariant compatibility of local 4D $C^m$-$P_k^{(4)}$ polynomial pieces across shared
vertices (`8m+1`), edges (`4m+1`), face-triangles (`2m+1`), and face-tetrahedra (`m+1`). -/
@[nolint defsWithUnderscore]
def IsDofCompatible4D {ι : Type*} (T : ι → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 4)
    (m k : ℕ) (p : ι → Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 4)) k) : Prop :=
  ∀ t₁ t₂ : ι,
    (∀ (v₁ v₂ : Fin 5), (T t₁).points v₁ = (T t₂).points v₂ →
      ∀ α : VertexJetMulti 4 (8 * m + 1),
        dof4DLM (T t₁) m k (Sum.inl ⟨v₁, α⟩) (p t₁).1 =
          dof4DLM (T t₂) m k (Sum.inl ⟨v₂, α⟩) (p t₂).1) ∧
    (∀ (e₁ e₂ : SimplexEdge 4)
      (hpts : (T t₁).points '' (e₁.1 : Set (Fin 5)) = (T t₂).points '' (e₂.1 : Set (Fin 5)))
      (j' : Fin (4 * m + 1)) (β : SimplexBaryIndex 2 j')
      (a₁ a₂ : EdgeInteriorIdx (Int.toNat ((k : ℤ) - 16 * m - 1 + j'))),
      a₁.1 = a₂.1 ∘ (sharedFacePerm e₁.2 e₂.2 hpts).symm →
        dof4DLM (T t₁) m k (Sum.inr (Sum.inl ⟨e₁, j', β, a₁⟩)) (p t₁).1 =
          dof4DLM (T t₂) m k (Sum.inr (Sum.inl ⟨e₂, j', β, a₂⟩)) (p t₂).1) ∧
    (∀ (F₁ F₂ : SimplexFaceTri4D)
      (hpts : (T t₁).points '' (F₁.1 : Set (Fin 5)) = (T t₂).points '' (F₂.1 : Set (Fin 5)))
      (i : Fin (2 * m + 1)) (β : SimplexBaryIndex 1 i.1)
      (a₁ a₂ : TruncSet2D (k - 12 * m - 3 + 2 * i) (i - 1)),
      a₁.1 = a₂.1 ∘ (sharedFacePerm F₁.2 F₂.2 hpts).symm →
        dof4DLM (T t₁) m k (Sum.inr (Sum.inr (Sum.inl ⟨F₁, i, β, a₁⟩))) (p t₁).1 =
          dof4DLM (T t₂) m k (Sum.inr (Sum.inr (Sum.inl ⟨F₂, i, β, a₂⟩))) (p t₂).1) ∧
    (∀ (S₁ S₂ : SimplexFaceTet4D)
      (hpts : (T t₁).points '' (S₁.1 : Set (Fin 5)) = (T t₂).points '' (S₂.1 : Set (Fin 5)))
      (i : Fin (m + 1))
      (a₁ a₂ : TruncSet3D (k - 8 * m - 4 + 3 * i) (2 * m + 2 * i - 2) (i - 1)),
      a₁.1 = a₂.1 ∘ (sharedFacePerm S₁.2 S₂.2 hpts).symm →
        dof4DLM (T t₁) m k (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨S₁, i, a₁⟩)))) (p t₁).1 =
          dof4DLM (T t₂) m k (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨S₂, i, a₂⟩)))) (p t₂).1)

theorem isDofCompatible4D_def {ι : Type*}
    (T : ι → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 4) (m k : ℕ)
    (p : ι → Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 4)) k) :
    IsDofCompatible4D T m k p =
      (∀ t₁ t₂ : ι,
        (∀ (v₁ v₂ : Fin 5), (T t₁).points v₁ = (T t₂).points v₂ →
          ∀ α : VertexJetMulti 4 (8 * m + 1),
            dof4DLM (T t₁) m k (Sum.inl ⟨v₁, α⟩) (p t₁).1 =
              dof4DLM (T t₂) m k (Sum.inl ⟨v₂, α⟩) (p t₂).1) ∧
        (∀ (e₁ e₂ : SimplexEdge 4)
          (hpts : (T t₁).points '' (e₁.1 : Set (Fin 5)) = (T t₂).points '' (e₂.1 : Set (Fin 5)))
          (j' : Fin (4 * m + 1)) (β : SimplexBaryIndex 2 j')
          (a₁ a₂ : EdgeInteriorIdx (Int.toNat ((k : ℤ) - 16 * m - 1 + j'))),
          a₁.1 = a₂.1 ∘ (sharedFacePerm e₁.2 e₂.2 hpts).symm →
            dof4DLM (T t₁) m k (Sum.inr (Sum.inl ⟨e₁, j', β, a₁⟩)) (p t₁).1 =
              dof4DLM (T t₂) m k (Sum.inr (Sum.inl ⟨e₂, j', β, a₂⟩)) (p t₂).1) ∧
        (∀ (F₁ F₂ : SimplexFaceTri4D)
          (hpts : (T t₁).points '' (F₁.1 : Set (Fin 5)) = (T t₂).points '' (F₂.1 : Set (Fin 5)))
          (i : Fin (2 * m + 1)) (β : SimplexBaryIndex 1 i.1)
          (a₁ a₂ : TruncSet2D (k - 12 * m - 3 + 2 * i) (i - 1)),
          a₁.1 = a₂.1 ∘ (sharedFacePerm F₁.2 F₂.2 hpts).symm →
            dof4DLM (T t₁) m k (Sum.inr (Sum.inr (Sum.inl ⟨F₁, i, β, a₁⟩))) (p t₁).1 =
              dof4DLM (T t₂) m k (Sum.inr (Sum.inr (Sum.inl ⟨F₂, i, β, a₂⟩))) (p t₂).1) ∧
        (∀ (S₁ S₂ : SimplexFaceTet4D)
          (hpts : (T t₁).points '' (S₁.1 : Set (Fin 5)) = (T t₂).points '' (S₂.1 : Set (Fin 5)))
          (i : Fin (m + 1))
          (a₁ a₂ : TruncSet3D (k - 8 * m - 4 + 3 * i) (2 * m + 2 * i - 2) (i - 1)),
          a₁.1 = a₂.1 ∘ (sharedFacePerm S₁.2 S₂.2 hpts).symm →
            dof4DLM (T t₁) m k (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨S₁, i, a₁⟩)))) (p t₁).1 =
              dof4DLM (T t₂) m k (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨S₂, i, a₂⟩))))
                (p t₂).1)) := by
  rfl

/-- Dual nodal basis expansion of any polynomial `p ∈ P_k^{(4)}` on a 4-simplex `S`. -/
theorem poly_eq_sum_dof4DLM_nodalBasis4D (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 4)
    {m k : ℕ} (hm : 1 ≤ m) (hk : 16 * m + 1 ≤ k) {p : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hp : p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 4)) k) :
    p = ∑ idx : DofIdx4D m k, dof4DLM S m k idx p • (nodalBasis4D S hm hk idx).1 := by
  have h := (theorem3_1_isUnisolvent_4D S hm hk).nodalInterpolant_of_mem hp
  rw [Submodule.IsUnisolvent.nodalInterpolant_def] at h
  simp_rw [← nodalBasis4D_def S hm hk] at h
  exact h.symm

/-- Global 4D $C^m$-$P_k^{(4)}$ finite element space `feSpace4D Ω T m k hm hk` on a domain `Ω`
and 4D simplicial family `T` (`1 ≤ m`, `16 * m + 1 ≤ k`). -/
@[nolint defsWithUnderscore]
def feSpace4D (Ω : Set (EuclideanSpace ℝ (Fin 4))) {ι : Type*}
    (T : ι → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 4) (m k : ℕ)
    (hm : 1 ≤ m) (hk : 16 * m + 1 ≤ k) :
    Submodule ℝ (EuclideanSpace ℝ (Fin 4) → ℝ) where
  carrier := {v | ∃ p : ι → Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 4)) k,
    IsDofCompatible4D T m k p ∧ ∀ t : ι, ∀ x ∈ (T t).closedInterior ∩ Ω,
      v x = ∑ idx : DofIdx4D m k,
        dof4DLM (T t) m k idx (p t).1 * (nodalBasis4D (T t) hm hk idx).1 x}
  zero_mem' := ⟨0, fun _ _ ↦ ⟨fun _ _ _ _ ↦ by simp, fun _ _ _ _ _ _ _ _ ↦ by simp,
    fun _ _ _ _ _ _ _ _ ↦ by simp, fun _ _ _ _ _ _ _ ↦ by simp⟩,
    fun _ _ _ ↦ by simp⟩
  add_mem' := by
    rintro v₁ v₂ ⟨p₁, hc₁, hv₁⟩ ⟨p₂, hc₂, hv₂⟩
    refine ⟨fun t ↦ p₁ t + p₂ t, fun t₁ t₂ ↦ ?_, fun t x hx ↦ ?_⟩
    · refine ⟨fun v₁' v₂' hv α ↦ ?_, fun e₁ e₂ he j' β a₁ a₂ ha ↦ ?_,
        fun F₁ F₂ hF i β a₁ a₂ ha ↦ ?_, fun S₁ S₂ hS i a₁ a₂ ha ↦ ?_⟩
      · simpa only [Submodule.coe_add, Pi.add_apply, map_add] using
          congrArg₂ (· + ·) ((hc₁ t₁ t₂).1 v₁' v₂' hv α) ((hc₂ t₁ t₂).1 v₁' v₂' hv α)
      · simpa only [Submodule.coe_add, Pi.add_apply, map_add] using
          congrArg₂ (· + ·) ((hc₁ t₁ t₂).2.1 e₁ e₂ he j' β a₁ a₂ ha)
            ((hc₂ t₁ t₂).2.1 e₁ e₂ he j' β a₁ a₂ ha)
      · simpa only [Submodule.coe_add, Pi.add_apply, map_add] using
          congrArg₂ (· + ·) ((hc₁ t₁ t₂).2.2.1 F₁ F₂ hF i β a₁ a₂ ha)
            ((hc₂ t₁ t₂).2.2.1 F₁ F₂ hF i β a₁ a₂ ha)
      · simpa only [Submodule.coe_add, Pi.add_apply, map_add] using
          congrArg₂ (· + ·) ((hc₁ t₁ t₂).2.2.2 S₁ S₂ hS i a₁ a₂ ha)
            ((hc₂ t₁ t₂).2.2.2 S₁ S₂ hS i a₁ a₂ ha)
    · rw [Pi.add_apply, hv₁ t x hx, hv₂ t x hx, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      change _ = dof4DLM (T t) m k idx ((p₁ t).1 + (p₂ t).1) * _
      rw [map_add, add_mul]
  smul_mem' := by
    rintro c v ⟨p, hc, hv⟩
    refine ⟨fun t ↦ c • p t, fun t₁ t₂ ↦ ?_, fun t x hx ↦ ?_⟩
    · refine ⟨fun v₁ v₂ hv' α ↦ ?_, fun e₁ e₂ he j' β a₁ a₂ ha ↦ ?_,
        fun F₁ F₂ hF i β a₁ a₂ ha ↦ ?_, fun S₁ S₂ hS i a₁ a₂ ha ↦ ?_⟩
      · simpa only [SetLike.val_smul, Pi.smul_apply, map_smul, smul_eq_mul] using
          congrArg (c * ·) ((hc t₁ t₂).1 v₁ v₂ hv' α)
      · simpa only [SetLike.val_smul, Pi.smul_apply, map_smul, smul_eq_mul] using
          congrArg (c * ·) ((hc t₁ t₂).2.1 e₁ e₂ he j' β a₁ a₂ ha)
      · simpa only [SetLike.val_smul, Pi.smul_apply, map_smul, smul_eq_mul] using
          congrArg (c * ·) ((hc t₁ t₂).2.2.1 F₁ F₂ hF i β a₁ a₂ ha)
      · simpa only [SetLike.val_smul, Pi.smul_apply, map_smul, smul_eq_mul] using
          congrArg (c * ·) ((hc t₁ t₂).2.2.2 S₁ S₂ hS i a₁ a₂ ha)
    · rw [Pi.smul_apply, smul_eq_mul, hv t x hx, Finset.mul_sum]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      change _ = dof4DLM (T t) m k idx (c • (p t).1) * _
      rw [map_smul, smul_eq_mul, mul_assoc]

theorem feSpace4D_def (Ω : Set (EuclideanSpace ℝ (Fin 4))) {ι : Type*}
    (T : ι → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 4) (m k : ℕ)
    (hm : 1 ≤ m) (hk : 16 * m + 1 ≤ k) :
    (feSpace4D Ω T m k hm hk : Set (EuclideanSpace ℝ (Fin 4) → ℝ)) =
      {v | ∃ p : ι → Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 4)) k,
        IsDofCompatible4D T m k p ∧ ∀ t : ι, ∀ x ∈ (T t).closedInterior ∩ Ω,
          v x = ∑ idx : DofIdx4D m k,
            dof4DLM (T t) m k idx (p t).1 * (nodalBasis4D (T t) hm hk idx).1 x} := by
  rfl

@[simp, grind =]
theorem mem_feSpace4D_iff {Ω : Set (EuclideanSpace ℝ (Fin 4))} {ι : Type*}
    {T : ι → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 4} {m k : ℕ}
    {hm : 1 ≤ m} {hk : 16 * m + 1 ≤ k} {v : EuclideanSpace ℝ (Fin 4) → ℝ} :
    v ∈ feSpace4D Ω T m k hm hk ↔
      ∃ p : ι → Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 4)) k,
        IsDofCompatible4D T m k p ∧ ∀ t : ι, ∀ x ∈ (T t).closedInterior ∩ Ω,
          v x = ∑ idx : DofIdx4D m k,
            dof4DLM (T t) m k idx (p t).1 * (nodalBasis4D (T t) hm hk idx).1 x := by
  rfl

/-! ### 2. Equivariant Index Transport and Shared-Face Jet Vanishing -/

private lemma sum_erase_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (a : Fin n → ℕ) (v : Fin n) :
    ∑ u ∈ Finset.univ.erase v, a (σ u) = ∑ w ∈ Finset.univ.erase (σ v), a w :=
  Finset.sum_bij (fun u _ ↦ σ u)
    (fun u hu ↦ Finset.mem_erase.mpr ⟨σ.injective.ne (Finset.mem_erase.mp hu).1,
      Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ σ.injective h)
    (fun w hw ↦ ⟨σ.symm w, Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp hw).1 (by rw [← h, σ.apply_symm_apply]),
        Finset.mem_univ _⟩, σ.apply_symm_apply w⟩)
    (fun _ _ ↦ rfl)

private def permTruncSet2D {d c : ℕ} (σ : Equiv.Perm (Fin 3)) (a : TruncSet2D d c) :
    TruncSet2D d c :=
  ⟨a.1 ∘ σ, (Equiv.sum_comp σ a.1).trans a.2.1, fun v ↦ by
    change ∑ u ∈ Finset.univ.erase v, a.1 (σ u) ≥ c
    rw [sum_erase_perm σ a.1 v]; exact a.2.2 (σ v)⟩

private def permTruncSet3D {d c w : ℕ} (σ : Equiv.Perm (Fin 4)) (a : TruncSet3D d c w) :
    TruncSet3D d c w :=
  ⟨a.1 ∘ σ, (Equiv.sum_comp σ a.1).trans a.2.1,
    fun v ↦ by
      change ∑ u ∈ Finset.univ.erase v, a.1 (σ u) ≥ c
      rw [sum_erase_perm σ a.1 v]; exact a.2.2.1 (σ v),
    fun e he ↦ by
      have hbij : ∑ u ∈ eᶜ, a.1 (σ u) = ∑ z ∈ (e.map σ.toEmbedding)ᶜ, a.1 z :=
        Finset.sum_bij (fun u _ ↦ σ u)
          (fun u hu ↦ Finset.mem_compl.mpr fun hm ↦ by
            obtain ⟨x, hx, hxu⟩ := Finset.mem_map.mp hm
            exact (Finset.mem_compl.mp hu) (σ.injective hxu ▸ hx))
          (fun _ _ _ _ h ↦ σ.injective h)
          (fun z hz ↦ ⟨σ.symm z, Finset.mem_compl.mpr fun hm ↦
            (Finset.mem_compl.mp hz) (Finset.mem_map.mpr ⟨σ.symm z, hm, σ.apply_symm_apply z⟩),
            σ.apply_symm_apply z⟩)
          (fun _ _ ↦ rfl)
      change ∑ u ∈ eᶜ, a.1 (σ u) ≥ w
      rw [hbij]; exact a.2.2.2 (e.map σ.toEmbedding) (by simp [he])⟩

private lemma exists_subsimplex_of_points_image_eq
    {K₁ K₂ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 4} {I₁ I₂ : Finset (Fin 5)}
    (hpts : K₁.points '' (I₁ : Set (Fin 5)) = K₂.points '' (I₂ : Set (Fin 5)))
    {s₁ : Finset (Fin 5)} (hs₁ : s₁ ⊆ I₁) :
    ∃ s₂ : Finset (Fin 5), s₂ ⊆ I₂ ∧ s₂.card = s₁.card ∧
      K₁.points '' (s₁ : Set (Fin 5)) = K₂.points '' (s₂ : Set (Fin 5)) := by
  classical
  let g : Fin 5 → Fin 5 := fun v ↦
    if h : K₁.points v ∈ K₂.points '' (I₂ : Set (Fin 5)) then h.choose else 0
  have hg_mem : ∀ v ∈ I₁, g v ∈ I₂ ∧ K₂.points (g v) = K₁.points v := fun v hv ↦ by
    have hmem : K₁.points v ∈ K₂.points '' (I₂ : Set (Fin 5)) := hpts ▸ ⟨v, hv, rfl⟩
    dsimp only [g]; rw [dite_eq_left hmem]; exact hmem.choose_spec
  let s₂ := s₁.image g
  refine ⟨s₂, fun w hw ↦ ?_, Finset.card_image_of_injOn fun v₁ hv₁ v₂ hv₂ heq ↦ ?_, ?_⟩
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw; exact (hg_mem v (hs₁ hv)).1
  · exact K₁.independent.injective <|
      (hg_mem v₁ (hs₁ hv₁)).2.symm.trans (by rw [heq, (hg_mem v₂ (hs₁ hv₂)).2])
  · ext y; simp only [Set.mem_image, Finset.mem_coe, s₂, Finset.mem_image]
    exact ⟨fun ⟨v, hv, hy⟩ ↦ ⟨g v, ⟨v, hv, rfl⟩, ((hg_mem v (hs₁ hv)).2).trans hy⟩,
      fun ⟨_, ⟨v, hv, rfl⟩, hy⟩ ↦ ⟨v, hv, ((hg_mem v (hs₁ hv)).2).symm.trans hy⟩⟩

private lemma simplexParamMap_stdSimplexPts {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m' : ℕ} (F : Affine.Simplex ℝ E m') (j : Fin (m' + 1)) :
    simplexParamMap F (stdSimplexPts m' j) = F.points j := by
  cases j using Fin.lastCases with
  | last => simp [stdSimplexPts_last, simplexParamMap_apply]
  | cast t =>
    rw [stdSimplexPts_castSucc, simplexParamMap_apply]
    simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    abel

private lemma orderEmbOfFin_map4G {n m' k' : ℕ} {F : Finset (Fin (n + 1))} (hF : F.card = m' + 1)
    {s : Finset (Fin (m' + 1))} (hs : s.card = k')
    (hmap : (s.map (F.orderEmbOfFin hF).toEmbedding).card = k') (i : Fin k') :
    (s.map (F.orderEmbOfFin hF).toEmbedding).orderEmbOfFin hmap i =
      F.orderEmbOfFin hF (s.orderEmbOfFin hs i) := by
  let φ : Fin k' ↪o Fin (n + 1) := (s.orderEmbOfFin hs).trans (F.orderEmbOfFin hF)
  have hmem : ∀ t : Fin k', φ t ∈ s.map (F.orderEmbOfFin hF).toEmbedding := fun t ↦
    Finset.mem_map.mpr ⟨s.orderEmbOfFin hs t, Finset.orderEmbOfFin_mem s hs t, rfl⟩
  exact (DFunLike.congr_fun (Finset.orderEmbOfFin_unique' hmap hmem) i).symm

private lemma truncWeights2D_congr4G {d₁ d₂ c₁ c₂ : ℕ} (hd : d₁ = d₂) (hc : c₁ = c₂)
    (a : Fin 3 → ℕ) : truncWeights2D d₁ c₁ a = truncWeights2D d₂ c₂ a := by
  subst hd hc; rfl

private lemma mem_range_simplexParamMap_of_mem_affineSpan {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m' : ℕ} (F : Affine.Simplex ℝ E m') {y : E}
    (hy : y ∈ affineSpan ℝ (Set.range F.points)) :
    ∃ y' : Fin m' → ℝ, simplexParamMap F y' = y := by
  obtain ⟨w, hw1, rfl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hy
  refine ⟨fun j ↦ w (Fin.castSucc j), ?_⟩
  rw [Finset.univ.affineCombination_eq_linear_combination _ _ hw1, simplexParamMap_apply]
  have hwlast : w (Fin.last m') = 1 - ∑ j : Fin m', w (Fin.castSucc j) := by
    rw [Fin.sum_univ_castSucc] at hw1; linarith
  rw [Fin.sum_univ_castSucc, hwlast]
  simp only [sub_smul, one_smul, Finset.sum_smul, smul_sub, Finset.sum_sub_distrib]
  abel

private lemma face_closedInterior_subset_affineSpan {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {d m' : ℕ} (K : Affine.Simplex ℝ E d)
    {I : Finset (Fin (d + 1))} (hI : I.card = m' + 1) :
    ((K.face hI).closedInterior : Set E) ⊆
      (affineSpan ℝ (K.points '' (I : Set (Fin (d + 1)))) : Set E) := by
  rintro x ⟨w, hw1, _, rfl⟩
  rw [← range_face_points K hI]
  exact affineCombination_mem_affineSpan hw1 (K.face hI).points

private lemma vertex_diff_dof4D_eq_zero {ι : Type*}
    {T : ι → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 4} {m k : ℕ}
    {p : ι → Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 4)) k}
    (hp : IsDofCompatible4D T m k p) {t₁ t₂ : ι} {I₁ I₂ : Finset (Fin 5)}
    (hpts : (T t₁).points '' (I₁ : Set (Fin 5)) = (T t₂).points '' (I₂ : Set (Fin 5)))
    {u : Fin 5} (hu : u ∈ I₁) (α : VertexJetMulti 4 (8 * m + 1)) :
    dof4DLM (T t₁) m k (Sum.inl ⟨u, α⟩) (p t₁ - p t₂).1 = 0 := by
  obtain ⟨u', _, hu'⟩ := show (T t₁).points u ∈ (T t₂).points '' (I₂ : Set (Fin 5)) from
    hpts ▸ ⟨u, hu, rfl⟩
  have hc := (hp t₁ t₂).1 u u' hu'.symm α
  have hp₂ : dof4DLM (T t₁) m k (Sum.inl ⟨u, α⟩) (p t₂).1 =
      dof4DLM (T t₂) m k (Sum.inl ⟨u', α⟩) (p t₂).1 := by
    rw [dof4DLM_apply_of_mem_polyFunSubmodule _ m k _ (p t₂).2,
      dof4DLM_apply_of_mem_polyFunSubmodule _ m k _ (p t₂).2, dof4DNode_vertex, dof4DNode_vertex,
      dof4DDirs_vertex, dof4DDirs_vertex, hu']
  change dof4DLM (T t₁) m k _ ((p t₁).1 - (p t₂).1) = 0
  rw [map_sub, hc, hp₂, sub_self]

private lemma vertex_diff_fullJet_eq_zero {ι : Type*}
    {T : ι → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 4} {m k : ℕ}
    {p : ι → Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 4)) k}
    (hp : IsDofCompatible4D T m k p) {t₁ t₂ : ι} {I₁ I₂ : Finset (Fin 5)}
    (hpts : (T t₁).points '' (I₁ : Set (Fin 5)) = (T t₂).points '' (I₂ : Set (Fin 5)))
    {u : Fin 5} (hu : u ∈ I₁) (vs : List (EuclideanSpace ℝ (Fin 4)))
    (hlen : vs.length < 8 * m + 1) :
    TauCeti.iteratedFDerivAlong ℝ vs (p t₁ - p t₂).1 ((T t₁).points u) = 0 := by
  have hf_cd : ContDiff ℝ (∞ : ℕ∞ω) (p t₁ - p t₂).1 :=
    contDiff_of_mem_polyFunSubmodule (p t₁ - p t₂).2 ∞
  let bas := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hzero : ∀ ws : List (EuclideanSpace ℝ (Fin 4)), ws.length = vs.length →
      (∀ w ∈ ws, w ∈ Set.range bas) →
      TauCeti.iteratedFDerivAlong ℝ ws (p t₁ - p t₂).1 ((T t₁).points u) = 0 :=
    fun ws hwslen hws ↦ by
      obtain ⟨α, hα⟩ := exists_perm_axisDirList bas ws hws
      have hsum : ∑ j : Fin 4, α j < 8 * m + 1 := by
        rw [← length_axisDirList bas α, ← hα.length_eq, hwslen]; exact hlen
      rw [hα.iteratedFDerivAlong_eq hf_cd (natCast_le_infty4G _)]
      have hdof := vertex_diff_dof4D_eq_zero hp hpts hu ⟨α, hsum⟩
      rw [dof4DLM_apply_of_mem_polyFunSubmodule _ m k _ (p t₁ - p t₂).2,
        dof4DNode_vertex, dof4DDirs_vertex] at hdof
      exact hdof
  have hfull := iteratedFDeriv_eq_zero_of_forall_iteratedFDerivAlong_span hf_cd
    (natCast_le_infty4G vs.length) bas.span_eq hzero
  rw [← (List.ext_getElem (by simp) fun _ _ _ ↦ by simp :
      List.ofFn (fun i : Fin vs.length ↦ vs[i]) = vs),
    TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv
      (hf_cd.of_le (natCast_le_infty4G vs.length)) _ ((T t₁).points u), hfull]
  simp

private lemma edge_diff_dof4D_eq_zero {ι : Type*}
    {T : ι → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 4} {m k : ℕ} (hk : 16 * m + 1 ≤ k)
    {p : ι → Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 4)) k}
    (hp : IsDofCompatible4D T m k p) {t₁ t₂ : ι} {I₁ I₂ : Finset (Fin 5)}
    (hpts : (T t₁).points '' (I₁ : Set (Fin 5)) = (T t₂).points '' (I₂ : Set (Fin 5)))
    (e₁ : SimplexEdge 4) (he₁ : e₁.1 ⊆ I₁)
    (j' : Fin (4 * m + 1)) (β : SimplexBaryIndex 2 j')
    (a₁ : EdgeInteriorIdx (Int.toNat ((k : ℤ) - 16 * m - 1 + j'))) :
    dof4DLM (T t₁) m k (Sum.inr (Sum.inl ⟨e₁, j', β, a₁⟩)) (p t₁ - p t₂).1 = 0 := by
  have _ := hk
  obtain ⟨s₂, _, hs₂_card, hpts_e⟩ := exists_subsimplex_of_points_image_eq hpts he₁
  let e₂ : SimplexEdge 4 := ⟨s₂, hs₂_card.trans e₁.2⟩
  let σ := sharedFacePerm e₁.2 e₂.2 hpts_e
  let a₂ := EdgeInteriorIdx.perm σ a₁
  have ha : a₁.1 = a₂.1 ∘ σ.symm := funext fun t ↦ by simp [a₂]
  have hc := (hp t₁ t₂).2.1 e₁ e₂ hpts_e j' β a₁ a₂ ha
  have hnode : dof4DNode (T t₁) m k (Sum.inr (Sum.inl ⟨e₁, j', β, a₁⟩)) =
      dof4DNode (T t₂) m k (Sum.inr (Sum.inl ⟨e₂, j', β, a₂⟩)) := by
    simp only [dof4DNode_edge]
    have hbp := baryPoint_face_sharedFacePerm e₁.2 e₂.2 hpts_e
      (edgeInteriorWeights _) (edgeInteriorWeights_perm _) (sum_edgeInteriorWeights a₂)
    rwa [← ha] at hbp
  have hdirs : dof4DDirs (T t₁) m k (Sum.inr (Sum.inl ⟨e₁, j', β, a₁⟩)) =
      dof4DDirs (T t₂) m k (Sum.inr (Sum.inl ⟨e₂, j', β, a₂⟩)) := by
    simp only [dof4DDirs_edge]; dsimp only [e₂]; rw [hpts_e]
  have hp₂ : dof4DLM (T t₁) m k (Sum.inr (Sum.inl ⟨e₁, j', β, a₁⟩)) (p t₂).1 =
      dof4DLM (T t₂) m k (Sum.inr (Sum.inl ⟨e₂, j', β, a₂⟩)) (p t₂).1 := by
    rw [dof4DLM_apply_of_mem_polyFunSubmodule _ m k _ (p t₂).2,
      dof4DLM_apply_of_mem_polyFunSubmodule _ m k _ (p t₂).2, hnode, hdirs]
  change dof4DLM (T t₁) m k _ ((p t₁).1 - (p t₂).1) = 0
  rw [map_sub, hc, hp₂, sub_self]

private lemma faceTri_diff_dof4D_eq_zero {ι : Type*}
    {T : ι → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 4} {m k : ℕ}
    (_hm : 1 ≤ m) (_hk : 16 * m + 1 ≤ k)
    {p : ι → Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 4)) k}
    (hp : IsDofCompatible4D T m k p) {t₁ t₂ : ι} {I₁ I₂ : Finset (Fin 5)}
    (hpts : (T t₁).points '' (I₁ : Set (Fin 5)) = (T t₂).points '' (I₂ : Set (Fin 5)))
    (F₁ : SimplexFaceTri4D) (hF₁ : F₁.1 ⊆ I₁)
    (i : Fin (2 * m + 1)) (β : SimplexBaryIndex 1 i.1)
    (a₁ : TruncSet2D (k - 12 * m - 3 + 2 * i) (i - 1)) :
    dof4DLM (T t₁) m k (Sum.inr (Sum.inr (Sum.inl ⟨F₁, i, β, a₁⟩))) (p t₁ - p t₂).1 = 0 := by
  obtain ⟨s₂, _, hs₂_card, hpts_F⟩ := exists_subsimplex_of_points_image_eq hpts hF₁
  let F₂ : SimplexFaceTri4D := ⟨s₂, hs₂_card.trans F₁.2⟩
  let σ := sharedFacePerm F₁.2 F₂.2 hpts_F
  let a₂ := permTruncSet2D σ a₁
  have ha : a₁.1 = a₂.1 ∘ σ.symm := funext fun t ↦ by simp [a₂, permTruncSet2D]
  have hc := (hp t₁ t₂).2.2.1 F₁ F₂ hpts_F i β a₁ a₂ ha
  have h2c : 2 * (i.1 - 1) ≤ (k - 12 * m - 3 + 2 * i.1) + 1 := by omega
  have hnode : dof4DNode (T t₁) m k (Sum.inr (Sum.inr (Sum.inl ⟨F₁, i, β, a₁⟩))) =
      dof4DNode (T t₂) m k (Sum.inr (Sum.inr (Sum.inl ⟨F₂, i, β, a₂⟩))) := by
    simp only [dof4DNode_faceTri]
    have hbp := baryPoint_face_sharedFacePerm F₁.2 F₂.2 hpts_F
      (truncWeights2D (k - 12 * m - 3 + 2 * i) (i - 1))
      (truncWeights2D_perm _ _) (sum_truncWeights2D h2c a₂)
    rwa [← ha] at hbp
  have hdirs : dof4DDirs (T t₁) m k (Sum.inr (Sum.inr (Sum.inl ⟨F₁, i, β, a₁⟩))) =
      dof4DDirs (T t₂) m k (Sum.inr (Sum.inr (Sum.inl ⟨F₂, i, β, a₂⟩))) := by
    simp only [dof4DDirs_faceTri]; dsimp only [F₂]; rw [hpts_F]
  have hp₂ : dof4DLM (T t₁) m k (Sum.inr (Sum.inr (Sum.inl ⟨F₁, i, β, a₁⟩))) (p t₂).1 =
      dof4DLM (T t₂) m k (Sum.inr (Sum.inr (Sum.inl ⟨F₂, i, β, a₂⟩))) (p t₂).1 := by
    rw [dof4DLM_apply_of_mem_polyFunSubmodule _ m k _ (p t₂).2,
      dof4DLM_apply_of_mem_polyFunSubmodule _ m k _ (p t₂).2, hnode, hdirs]
  change dof4DLM (T t₁) m k _ ((p t₁).1 - (p t₂).1) = 0
  rw [map_sub, hc, hp₂, sub_self]

private lemma faceTet_diff_dof4D_eq_zero {ι : Type*}
    {T : ι → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 4} {m k : ℕ}
    (_hm : 1 ≤ m) (_hk : 16 * m + 1 ≤ k)
    {p : ι → Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 4)) k}
    (hp : IsDofCompatible4D T m k p) {t₁ t₂ : ι} {I₁ I₂ : Finset (Fin 5)}
    (hpts : (T t₁).points '' (I₁ : Set (Fin 5)) = (T t₂).points '' (I₂ : Set (Fin 5)))
    (S₁ : SimplexFaceTet4D) (hS₁ : S₁.1 ⊆ I₁) (i : Fin (m + 1))
    (a₁ : TruncSet3D (k - 8 * m - 4 + 3 * i) (2 * m + 2 * i - 2) (i - 1)) :
    dof4DLM (T t₁) m k (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨S₁, i, a₁⟩)))) (p t₁ - p t₂).1 = 0 := by
  obtain ⟨s₂, _, hs₂_card, hpts_S⟩ := exists_subsimplex_of_points_image_eq hpts hS₁
  let S₂ : SimplexFaceTet4D := ⟨s₂, hs₂_card.trans S₁.2⟩
  let σ := sharedFacePerm S₁.2 S₂.2 hpts_S
  let a₂ := permTruncSet3D σ a₁
  have ha : a₁.1 = a₂.1 ∘ σ.symm := funext fun t ↦ by simp [a₂, permTruncSet3D]
  have hc := (hp t₁ t₂).2.2.2 S₁ S₂ hpts_S i a₁ a₂ ha
  have hi_le : i.1 ≤ m := Nat.lt_succ_iff.mp i.isLt
  have hwc : i.1 - 1 ≤ 2 * m + 2 * i.1 - 2 := by omega
  have hcw : 2 * (i.1 - 1) ≤ (2 * m + 2 * i.1 - 2) + 1 := by omega
  have hcd : 2 * (2 * m + 2 * i.1 - 2) ≤ (k - 8 * m - 4 + 3 * i.1) + 1 := by omega
  have hnode : dof4DNode (T t₁) m k (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨S₁, i, a₁⟩)))) =
      dof4DNode (T t₂) m k (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨S₂, i, a₂⟩)))) := by
    simp only [dof4DNode_faceTet]
    have hbp := baryPoint_face_sharedFacePerm S₁.2 S₂.2 hpts_S
      (truncWeights3D (k - 8 * m - 4 + 3 * i) (2 * m + 2 * i - 2) (i - 1))
      (truncWeights3D_perm _ _ _) (sum_truncWeights3D hwc hcw hcd a₂)
    rwa [← ha] at hbp
  have hdirs : dof4DDirs (T t₁) m k (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨S₁, i, a₁⟩)))) =
      dof4DDirs (T t₂) m k (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨S₂, i, a₂⟩)))) := by
    simp only [dof4DDirs_faceTet]; dsimp only [S₂]; rw [hpts_S]
  have hp₂ : dof4DLM (T t₁) m k (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨S₁, i, a₁⟩)))) (p t₂).1 =
      dof4DLM (T t₂) m k (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨S₂, i, a₂⟩)))) (p t₂).1 := by
    rw [dof4DLM_apply_of_mem_polyFunSubmodule _ m k _ (p t₂).2,
      dof4DLM_apply_of_mem_polyFunSubmodule _ m k _ (p t₂).2, hnode, hdirs]
  change dof4DLM (T t₁) m k _ ((p t₁).1 - (p t₂).1) = 0
  rw [map_sub, hc, hp₂, sub_self]

private lemma faceTri_iteratedFDeriv_diff_eq_zero {ι : Type*}
    {T : ι → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 4} {m k : ℕ}
    (hm : 1 ≤ m) (hk : 16 * m + 1 ≤ k)
    {p : ι → Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 4)) k}
    (hp : IsDofCompatible4D T m k p) {t₁ t₂ : ι} {I₁ I₂ : Finset (Fin 5)} (h₁ : I₁.card = 2 + 1)
    (hpts : (T t₁).points '' (I₁ : Set (Fin 5)) = (T t₂).points '' (I₂ : Set (Fin 5))) :
    ∀ r ≤ m, ∀ x ∈ ((T t₁).face h₁).closedInterior,
      iteratedFDeriv ℝ r (p t₁ - p t₂).1 x = 0 := by
  have hf_cd : ContDiff ℝ (∞ : ℕ∞ω) (p t₁ - p t₂).1 :=
    contDiff_of_mem_polyFunSubmodule (p t₁ - p t₂).2 ∞
  let F₁ : SimplexFaceTri4D := ⟨I₁, h₁⟩
  let S_F : Set (EuclideanSpace ℝ (Fin 4)) := (T t₁).points '' (I₁ : Set (Fin 5))
  let B_F : (Fin 2 → ℝ) →ᴬ[ℝ] EuclideanSpace ℝ (Fin 4) := simplexParamMap ((T t₁).face h₁)
  have hfin_F : Module.finrank ℝ (subsimplexNormalSubspace 4 S_F) = 1 + 1 := by
    rw [finrank_subsimplexNormalSubspace_face (T t₁) (m' := 2) h₁]
  have hsplit : (affineSpan ℝ S_F).direction ⊔
      Submodule.span ℝ (subsimplexNormalSubspace 4 S_F : Set (EuclideanSpace ℝ (Fin 4))) = ⊤ := by
    rw [direction_affineSpan, Submodule.span_coe_eq_restrictScalars, Submodule.restrictScalars_self]
    exact vectorSpan_sup_subsimplexNormalSubspace_eq_top 4 S_F
  have hnorm : ∀ us : List (EuclideanSpace ℝ (Fin 4)), us.length ≤ m →
      (∀ u ∈ us, u ∈ subsimplexNormalSubspace 4 S_F) →
      ∀ y ∈ affineSpan ℝ S_F, TauCeti.iteratedFDerivAlong ℝ us (p t₁ - p t₂).1 y = 0 := by
    intro us hus_len hus_mem y hy
    let r := us.length
    have hus_cd : ContDiff ℝ (∞ : ℕ∞ω) (TauCeti.iteratedFDerivAlong ℝ us (p t₁ - p t₂).1) :=
      hf_cd.iteratedFDerivAlong us (by simp)
    have hus_poly : TauCeti.iteratedFDerivAlong ℝ us (p t₁ - p t₂).1 ∈
        Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 4)) (k - r) :=
      (iteratedFDerivAlong_mem_polyFunSubmodule (p t₁ - p t₂).2 us).1
    let q_F : Module.polyFunSubmodule (Fin 2 → ℝ) (k - r) :=
      ⟨fun z ↦ TauCeti.iteratedFDerivAlong ℝ us (p t₁ - p t₂).1 (B_F z),
        comp_simplexParamMap_mem_polyFunSubmodule ((T t₁).face h₁) hus_poly⟩
    have hq_ker : q_F ∈ LinearMap.ker
        (simplexJetLM 2 (by decide) (k - r) (8 * m + 1 - r) (4 * m + 1 - r)) := by
      rw [mem_ker_simplexJetLM_iff (by decide), vanishesAtVertices_iff]
      refine ⟨fun j vs hvs ↦ ?_, fun e₂ j' s ws hwslen _ ↦ ?_⟩
      · let u := I₁.orderEmbOfFin h₁ j
        have hu : u ∈ I₁ := Finset.orderEmbOfFin_mem I₁ h₁ j
        have hB_j : B_F (stdSimplexPts 2 j) = (T t₁).points u :=
          (simplexParamMap_stdSimplexPts ((T t₁).face h₁) j).trans
            (Affine.Simplex.face_points (T t₁) h₁ j)
        change TauCeti.iteratedFDerivAlong ℝ vs
          (fun z ↦ TauCeti.iteratedFDerivAlong ℝ us (p t₁ - p t₂).1 (B_F z))
          ((stdSimplex 2).points j) = 0
        rw [stdSimplex_points, TauCeti.iteratedFDerivAlong_comp_of_hasFDerivAt
          (fun _ ↦ B_F.hasFDerivAt) hus_cd vs (natCast_le_infty4G _), hB_j,
          ← TauCeti.iteratedFDerivAlong_append]
        exact vertex_diff_fullJet_eq_zero hp hpts hu _ (by simp; omega)
      · let e₄ : SimplexEdge 4 := ⟨e₂.1.map (I₁.orderEmbOfFin h₁).toEmbedding, by simp [e₂.2]⟩
        have he₄I : e₄.1 ⊆ I₁ := fun z hz ↦ by
          obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hz; exact Finset.orderEmbOfFin_mem I₁ h₁ j
        have he0 : e₄.endpoints.1 = I₁.orderEmbOfFin h₁ e₂.endpoints.1 := by
          rw [SimplexEdge.endpoints_fst, SimplexEdge.endpoints_fst]
          exact orderEmbOfFin_map4G h₁ e₂.2 e₄.2 0
        have he1 : e₄.endpoints.2 = I₁.orderEmbOfFin h₁ e₂.endpoints.2 := by
          rw [SimplexEdge.endpoints_snd, SimplexEdge.endpoints_snd]
          exact orderEmbOfFin_map4G h₁ e₂.2 e₄.2 1
        let N₂ := Int.toNat (((k - r : ℕ) : ℤ) - 2 * ↑(8 * m + 1 - r) + 1 + j'.1)
        let t : ℝ := ((s : ℝ) + 1) / ((N₂ : ℝ) + 1)
        have hB_node : B_F (edgeNodePoint 2 e₂ N₂ s) =
            (1 - t) • (T t₁).points e₄.endpoints.1 + t • (T t₁).points e₄.endpoints.2 := by
          have hl : edgeNodePoint 2 e₂ N₂ s = AffineMap.lineMap
              (stdSimplexPts 2 e₂.endpoints.1) (stdSimplexPts 2 e₂.endpoints.2) t := by
            rw [AffineMap.lineMap_apply_module, edgeNodePoint_def]
          change B_F.toAffineMap (edgeNodePoint 2 e₂ N₂ s) = _
          rw [hl, B_F.toAffineMap.apply_lineMap]
          change AffineMap.lineMap (B_F (stdSimplexPts 2 e₂.endpoints.1))
            (B_F (stdSimplexPts 2 e₂.endpoints.2)) t = _
          rw [simplexParamMap_stdSimplexPts, simplexParamMap_stdSimplexPts,
            Affine.Simplex.face_points, Affine.Simplex.face_points, ← he0, ← he1,
            AffineMap.lineMap_apply_module]
        have hed := (single_edge_fullJet_vanish_of_euclidean_jets (d := 4) (k := k)
          (c := 8 * m + 1) (w := 4 * m + 1) (by decide) (by omega) (by omega) (T t₁) e₄
          (fun u hu α ↦ by
            have h := vertex_diff_dof4D_eq_zero hp hpts (he₄I hu) α
            rw [dof4DLM_apply_of_mem_polyFunSubmodule _ m k _ (p t₁ - p t₂).2, dof4DNode_vertex,
              dof4DDirs_vertex] at h
            rw [polyDirJetLM_apply]; exact h)
          (fun j'' β a ↦ by
            have hN : Int.toNat ((k : ℤ) - 2 * ↑(8 * m + 1) + 1 + j''.1) =
                Int.toNat ((k : ℤ) - 16 * m - 1 + j''.1) := congrArg Int.toNat (by push_cast; ring)
            let a' : EdgeInteriorIdx (Int.toNat ((k : ℤ) - 16 * m - 1 + j''.1)) :=
              ⟨a.1, hN ▸ a.2.1, a.2.2⟩
            have h := edge_diff_dof4D_eq_zero hk hp hpts e₄ he₄I j'' β a'
            rw [dof4DLM_apply_of_mem_polyFunSubmodule _ m k _ (p t₁ - p t₂).2, dof4DNode_edge,
              dof4DDirs_edge] at h
            have hwt : edgeInteriorWeights (Int.toNat ((k : ℤ) - 2 * ↑(8 * m + 1) + 1 + j''.1))
                a.1 = edgeInteriorWeights (Int.toNat ((k : ℤ) - 16 * m - 1 + j''.1)) a'.1 := by
              change edgeInteriorWeights (Int.toNat ((k : ℤ) - 2 * ↑(8 * m + 1) + 1 + j''.1))
                a.1 = edgeInteriorWeights (Int.toNat ((k : ℤ) - 16 * m - 1 + j''.1)) a.1
              congr 1
            rw [polyDirJetLM_apply, hwt]; exact h)).1
        change TauCeti.iteratedFDerivAlong ℝ ws
          (fun z ↦ TauCeti.iteratedFDerivAlong ℝ us (p t₁ - p t₂).1 (B_F z))
          (edgeNodePoint 2 e₂ N₂ s) = 0
        rw [TauCeti.iteratedFDerivAlong_comp_of_hasFDerivAt (fun _ ↦ B_F.hasFDerivAt) hus_cd ws
          (natCast_le_infty4G _), hB_node, ← TauCeti.iteratedFDerivAlong_append]
        exact hed (ws.map B_F.contLinear ++ us) (by
          simp only [List.length_append, List.length_map, hwslen]
          have := j'.isLt; omega) t
    have huni := isUnisolvent_ker2D_edge (d := k - r) (c := 8 * m + 1 - r) (w := 4 * m + 1 - r)
      (by omega) (by omega) (by omega) (by omega)
    have hq0 : q_F = 0 := by
      refine (Submodule.isUnisolvent_iff_forall_eq_zero _ huni.finrank_eq).mp huni
        q_F hq_ker fun a ↦ ?_
      have hd2 : (k - r) - 3 * (4 * m + 1 - r) = k - 12 * m - 3 + 2 * r := by omega
      have hc2 : (8 * m + 1 - r) - 2 * (4 * m + 1 - r) = r - 1 := by omega
      let a' : TruncSet2D (k - 12 * m - 3 + 2 * r) (r - 1) :=
        ⟨a.1, hd2 ▸ a.2.1, hc2 ▸ a.2.2⟩
      let wt₂ := truncWeights2D ((k - r) - 3 * (4 * m + 1 - r))
        ((8 * m + 1 - r) - 2 * (4 * m + 1 - r)) a.1
      have hB_wt : B_F (baryPoint (stdSimplex 2) wt₂) = baryPoint ((T t₁).face h₁) wt₂ :=
        simplexParamMap_baryPoint ((T t₁).face h₁) (sum_truncWeights2D (by omega) a)
      change TauCeti.iteratedFDerivAlong ℝ us (p t₁ - p t₂).1
        (B_F (baryPoint (stdSimplex 2) wt₂)) = 0
      rw [hB_wt]
      refine iteratedFDerivAlong_eq_zero_of_subsimplexNormalBasis hfin_F hf_cd (r := r)
        (fun β ↦ ?_) rfl hus_mem
      have hft := faceTri_diff_dof4D_eq_zero hm hk hp hpts F₁ Subset.rfl ⟨r, by omega⟩ β a'
      rw [dof4DLM_apply_of_mem_polyFunSubmodule _ m k _ (p t₁ - p t₂).2, dof4DNode_faceTri,
        dof4DDirs_faceTri] at hft
      have hwt_eq : truncWeights2D (k - 12 * m - 3 + 2 * r) (r - 1) a'.1 = wt₂ :=
        truncWeights2D_congr4G hd2.symm hc2.symm a.1
      simpa only [hwt_eq] using hft
    obtain ⟨z, rfl⟩ := mem_range_simplexParamMap_of_mem_affineSpan ((T t₁).face h₁)
      (by rw [range_face_points (T t₁) h₁]; exact hy)
    exact congrFun (congrArg Subtype.val hq0) z
  intro r hr x hx
  exact iteratedFDeriv_eq_zero_on_affineSubspace_of_normal (affineSpan ℝ S_F) hsplit hf_cd
    (natCast_le_infty4G m) hnorm r hr x (face_closedInterior_subset_affineSpan (T t₁) h₁ hx)

private lemma face_iteratedFDeriv_diff_eq_zero {ι : Type*}
    {T : ι → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 4} {m k : ℕ}
    (hm : 1 ≤ m) (hk : 16 * m + 1 ≤ k)
    {p : ι → Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 4)) k}
    (hp : IsDofCompatible4D T m k p) {t₁ t₂ : ι}
    {m' : ℕ} (hm' : m' < 4) {I₁ I₂ : Finset (Fin 5)}
    (h₁ : I₁.card = m' + 1) (_h₂ : I₂.card = m' + 1)
    (hpts : (T t₁).points '' (I₁ : Set (Fin 5)) = (T t₂).points '' (I₂ : Set (Fin 5))) :
    ∀ r ≤ m, ∀ x ∈ ((T t₁).face h₁).closedInterior,
      iteratedFDeriv ℝ r (p t₁ - p t₂).1 x = 0 := by
  have hf_cd : ContDiff ℝ (∞ : ℕ∞ω) (p t₁ - p t₂).1 :=
    contDiff_of_mem_polyFunSubmodule (p t₁ - p t₂).2 ∞
  obtain rfl | rfl | rfl | rfl : m' = 0 ∨ m' = 1 ∨ m' = 2 ∨ m' = 3 := by omega
  · intro r hr x hx
    let u := I₁.orderEmbOfFin h₁ 0
    have hu : u ∈ I₁ := Finset.orderEmbOfFin_mem I₁ h₁ 0
    rcases hx with ⟨w, hw1, _, rfl⟩
    have hw0 : w 0 = 1 := by simpa using hw1
    have hx_eq : Finset.univ.affineCombination ℝ ((T t₁).face h₁).points w = (T t₁).points u := by
      rw [Finset.univ.affineCombination_eq_linear_combination _ _ hw1, Fin.sum_univ_one, hw0,
        one_smul, Affine.Simplex.face_points]
    rw [hx_eq]
    exact iteratedFDeriv_eq_zero_of_forall_iteratedFDerivAlong_span hf_cd (natCast_le_infty4G r)
      Submodule.span_univ fun vs hlen _ ↦ vertex_diff_fullJet_eq_zero hp hpts hu vs (by omega)
  · intro r hr x hx
    let e₁ : SimplexEdge 4 := ⟨I₁, h₁⟩
    have hed := (single_edge_fullJet_vanish_of_euclidean_jets (d := 4) (k := k) (c := 8 * m + 1)
      (w := 4 * m + 1) (by decide) (by omega) (by omega) (T t₁) e₁
      (fun u hu α ↦ by
        have h := vertex_diff_dof4D_eq_zero hp hpts hu α
        rw [dof4DLM_apply_of_mem_polyFunSubmodule _ m k _ (p t₁ - p t₂).2, dof4DNode_vertex,
          dof4DDirs_vertex] at h
        rw [polyDirJetLM_apply]; exact h)
      (fun j' β a ↦ by
        have hN : Int.toNat ((k : ℤ) - 2 * ↑(8 * m + 1) + 1 + j'.1) =
            Int.toNat ((k : ℤ) - 16 * m - 1 + j'.1) := congrArg Int.toNat (by push_cast; ring)
        let a' : EdgeInteriorIdx (Int.toNat ((k : ℤ) - 16 * m - 1 + j'.1)) :=
          ⟨a.1, hN ▸ a.2.1, a.2.2⟩
        have h := edge_diff_dof4D_eq_zero hk hp hpts e₁ Subset.rfl j' β a'
        rw [dof4DLM_apply_of_mem_polyFunSubmodule _ m k _ (p t₁ - p t₂).2, dof4DNode_edge,
          dof4DDirs_edge] at h
        have hwt : edgeInteriorWeights (Int.toNat ((k : ℤ) - 2 * ↑(8 * m + 1) + 1 + j'.1)) a.1 =
            edgeInteriorWeights (Int.toNat ((k : ℤ) - 16 * m - 1 + j'.1)) a'.1 := by
          change edgeInteriorWeights (Int.toNat ((k : ℤ) - 2 * ↑(8 * m + 1) + 1 + j'.1)) a.1 =
            edgeInteriorWeights (Int.toNat ((k : ℤ) - 16 * m - 1 + j'.1)) a.1
          congr 1
        rw [polyDirJetLM_apply, hwt]; exact h)).2.2
    exact hed r (by omega) (by omega) x hx
  · exact faceTri_iteratedFDeriv_diff_eq_zero hm hk hp h₁ hpts
  · have hc_card : (I₁ᶜ : Finset (Fin 5)).card = 1 := by
      rw [Finset.card_compl, Fintype.card_fin, h₁]
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hc_card
    have hI₁_eq : I₁ = ({v}ᶜ : Finset (Fin 5)) := by rw [← hv, compl_compl]
    have hclosed : ((T t₁).face h₁).closedInterior = ((T t₁).faceOpposite v).closedInterior :=
      closedInterior_face_eq_of_points_image_eq h₁ _
        (congrArg (fun s : Finset (Fin 5) ↦ (T t₁).points '' (s : Set (Fin 5))) hI₁_eq)
    have hfac := (facet_bubble_factor_of_dof4D_face_zero (T t₁) hm hk (p := p t₁ - p t₂) v
      (fun u hu α ↦ vertex_diff_dof4D_eq_zero hp hpts (hI₁_eq ▸ hu) α)
      (fun e he j' β a ↦ edge_diff_dof4D_eq_zero hk hp hpts e (hI₁_eq ▸ he) j' β a)
      (fun F hF i β a ↦ faceTri_diff_dof4D_eq_zero hm hk hp hpts F (hI₁_eq ▸ hF) i β a)
      (fun S hS i a ↦ faceTet_diff_dof4D_eq_zero hm hk hp hpts S
        (le_of_eq (hS.trans hI₁_eq.symm)) i a)).2
    intro r hr x hx; rw [hclosed] at hx; exact hfac r hr x hx

/-! ### 3. Gluing and Theorem 3.2 ($C^m(\Omega)$ Conformity and $L^2(\Omega)$ Membership) -/

/-- If `p` is 4D DOF-compatible on a conforming grid `T`, then `gluedGridFun T (fun t ↦ (p t).1)`
agrees with `(p t).1` on every `(T t).closedInterior` and lies in `feSpace4D Ω T m k hm hk`. -/
theorem gluedGridFun_mem_feSpace4D {Ω : Set (EuclideanSpace ℝ (Fin 4))} {ι : Type*}
    {T : ι → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 4} (hgrid : IsSimplicialGrid Ω T)
    {m k : ℕ} (hm : 1 ≤ m) (hk : 16 * m + 1 ≤ k)
    {p : ι → Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 4)) k}
    (hp : IsDofCompatible4D T m k p) :
    (∀ t : ι, ∀ x ∈ (T t).closedInterior,
      gluedGridFun T (fun s ↦ (p s).1) x = (p t).1 x) ∧
      gluedGridFun T (fun s ↦ (p s).1) ∈ feSpace4D Ω T m k hm hk := by
  have hagree : ∀ t₁ t₂ : ι, ∀ x ∈ (T t₁).closedInterior ∩ (T t₂).closedInterior,
      (p t₁).1 x = (p t₂).1 x := fun t₁ t₂ x ⟨hx₁, hx₂⟩ ↦ by
    by_cases hne : t₁ = t₂
    · subst hne; rfl
    · rcases hgrid.conforming t₁ t₂ hne with hemp | ⟨m', hm', I₁, I₂, h₁, h₂, hpts, hinter⟩
      · exact absurd (hemp ▸ ⟨hx₁, hx₂⟩ : x ∈ (∅ : Set _)) (Set.notMem_empty x)
      · have h0 := face_iteratedFDeriv_diff_eq_zero hm hk hp hm' h₁ h₂ hpts 0
          (Nat.zero_le m) x (hinter ▸ ⟨hx₁, hx₂⟩)
        have hval := congrArg (fun M ↦ M (0 : Fin 0 → _)) h0
        simpa [iteratedFDeriv_zero_apply, sub_eq_zero] using hval
  have hglued : ∀ t : ι, ∀ x ∈ (T t).closedInterior,
      gluedGridFun T (fun s ↦ (p s).1) x = (p t).1 x := fun t _ hx ↦
    gluedGridFun_eq_of_agree T (fun s ↦ (p s).1) hagree t hx
  refine ⟨hglued, p, hp, fun t x hx ↦ ?_⟩
  rw [hglued t x hx.1]
  have hexp := congrFun (poly_eq_sum_dof4DLM_nodalBasis4D (T t) hm hk (p t).2) x
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hexp

/-- **Theorem 3.2 (Part 1 — $C^m$ conformity)**: every element of `feSpace4D Ω T m k hm hk`
on a conforming 4D simplicial grid belongs to `C^m(Ω)`. -/
theorem theorem3_2_contDiffOn {Ω : Set (EuclideanSpace ℝ (Fin 4))} {ι : Type*}
    {T : ι → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 4} (hgrid : IsSimplicialGrid Ω T)
    {m k : ℕ} (hm : 1 ≤ m) (hk : 16 * m + 1 ≤ k)
    {v : EuclideanSpace ℝ (Fin 4) → ℝ} (hv : v ∈ feSpace4D Ω T m k hm hk) :
    ContDiffOn ℝ (m : ℕ∞ω) v Ω := by
  obtain ⟨p, hp, hv_eq⟩ := mem_feSpace4D_iff.mp hv
  refine hgrid.contDiffOn_of_face_iteratedFDeriv_eq (fun t ↦ (p t).1)
    (fun t ↦ (contDiff_of_mem_polyFunSubmodule (p t).2 ∞).of_le (natCast_le_infty4G m))
    (fun t x hx ↦ by
      rw [hv_eq t x hx]
      have hexp := congrFun (poly_eq_sum_dof4DLM_nodalBasis4D (T t) hm hk (p t).2) x
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hexp.symm)
    (fun t₁ t₂ _ m' hm' I₁ I₂ h₁ h₂ hpts _ r hr x hx ↦ ?_)
  have hdiff := face_iteratedFDeriv_diff_eq_zero hm hk hp hm' h₁ h₂ hpts r hr x hx
  have hp1 : ContDiff ℝ r (p t₁).1 :=
    (contDiff_of_mem_polyFunSubmodule (p t₁).2 ∞).of_le (natCast_le_infty4G r)
  have hp2 : ContDiff ℝ r (p t₂).1 :=
    (contDiff_of_mem_polyFunSubmodule (p t₂).2 ∞).of_le (natCast_le_infty4G r)
  have hsub := iteratedFDeriv_sub_apply hp1.contDiffAt hp2.contDiffAt (x := x)
  change iteratedFDeriv ℝ r ((p t₁).1 - (p t₂).1) x = 0 at hdiff
  rw [hsub, sub_eq_zero] at hdiff
  exact hdiff

/-- **Theorem 3.2 (Part 2 — $L^2(\Omega)$ membership on bounded domains)**: on any locally finite
conforming 4D simplicial grid over a bounded domain `Ω`, every element of `feSpace4D Ω T m k hm hk`
belongs to `L^2(Ω)`. -/
theorem theorem3_2_memLp_of_isBounded {Ω : Set (EuclideanSpace ℝ (Fin 4))} {ι : Type*}
    {T : ι → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 4} (hgrid : IsSimplicialGrid Ω T)
    (hΩ : Bornology.IsBounded Ω) {m k : ℕ} (hm : 1 ≤ m) (hk : 16 * m + 1 ≤ k)
    {v : EuclideanSpace ℝ (Fin 4) → ℝ} (hv : v ∈ feSpace4D Ω T m k hm hk) :
    MeasureTheory.MemLp v 2 (MeasureTheory.volume.restrict Ω) := by
  have hcd := theorem3_2_contDiffOn hgrid hm hk hv
  obtain ⟨p, _, hv_eq⟩ := mem_feSpace4D_iff.mp hv
  exact hgrid.memLp_of_contDiffOn_of_isBounded MeasureTheory.volume hΩ (fun t ↦ (p t).1)
    (fun t ↦ (contDiff_of_mem_polyFunSubmodule (p t).2 ∞).continuous)
    (fun t x hx ↦ by
      rw [hv_eq t x hx]
      have hexp := congrFun (poly_eq_sum_dof4DLM_nodalBasis4D (T t) hm hk (p t).2) x
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hexp.symm)
    hcd 2

/-- **Theorem 3.2 (Part 2 — $L^2(\Omega)$ membership)**: on a finite conforming 4D simplicial
grid, every element of `feSpace4D Ω T m k hm hk` belongs to `L^2(Ω)`. -/
theorem theorem3_2_memLp {Ω : Set (EuclideanSpace ℝ (Fin 4))} {ι : Type*} [Finite ι]
    {T : ι → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 4} (hgrid : IsSimplicialGrid Ω T)
    {m k : ℕ} (hm : 1 ≤ m) (hk : 16 * m + 1 ≤ k)
    {v : EuclideanSpace ℝ (Fin 4) → ℝ} (hv : v ∈ feSpace4D Ω T m k hm hk) :
    MeasureTheory.MemLp v 2 (MeasureTheory.volume.restrict Ω) :=
  theorem3_2_memLp_of_isBounded hgrid hgrid.isBounded_of_finite hm hk hv

/-! ### 4. Non-Polynomial Global 4D Witness on `witnessSimplex4D` -/

private lemma coord3_pow_mem_polyFunSubmodule4D (m k : ℕ) (hk : 16 * m + 1 ≤ k) :
    (fun x : EuclideanSpace ℝ (Fin 4) ↦ (x 3) ^ (8 * m + 1)) ∈
      Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 4)) k := by
  rw [Module.mem_polyFunSubmodule_euclidean_iff]
  refine ⟨(MvPolynomial.X (3 : Fin 4)) ^ (8 * m + 1), ?_, fun x ↦ by simp⟩
  rw [MvPolynomial.mem_restrictTotalDegree]
  exact (MvPolynomial.totalDegree_X_pow (3 : Fin 4) (8 * m + 1)).le.trans (by omega)

/-- Piece-wise polynomial family `(x 3) ^ (8 * m + 1)` on `witnessSimplex4D true` and `0` on
`witnessSimplex4D false`. -/
@[nolint defsWithUnderscore]
noncomputable def witnessPoly4D (m k : ℕ) (hk : 16 * m + 1 ≤ k) :
    Bool → Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 4)) k
  | true => ⟨fun x ↦ (x 3) ^ (8 * m + 1), coord3_pow_mem_polyFunSubmodule4D m k hk⟩
  | false => 0

/-- Glued global non-polynomial finite element function in `feSpace4D` on `witnessSimplex4D`. -/
@[nolint defsWithUnderscore]
noncomputable def witnessFeFun4D (m k : ℕ) (hk : 16 * m + 1 ≤ k) :
    EuclideanSpace ℝ (Fin 4) → ℝ :=
  gluedGridFun witnessSimplex4D (fun b ↦ (witnessPoly4D m k hk b).1)

private lemma witnessSimplex4D_coord3_eq_zero_of_ne_four (b : Bool) {v : Fin 5} (hv : v ≠ 4) :
    (witnessSimplex4D b).points v 3 = 0 := by
  fin_cases v <;> [simp; simp; simp; simp; exact absurd rfl hv]

private lemma witnessSimplex4D_not_four_of_shared {b₁ b₂ : Bool} (hne : b₁ ≠ b₂)
    {I₁ I₂ : Finset (Fin 5)}
    (hpts : (witnessSimplex4D b₁).points '' (I₁ : Set (Fin 5)) =
      (witnessSimplex4D b₂).points '' (I₂ : Set (Fin 5))) :
    (4 : Fin 5) ∉ I₁ := by
  intro h4
  obtain ⟨v, _, hv⟩ := show (witnessSimplex4D b₁).points 4 ∈
      (witnessSimplex4D b₂).points '' (I₂ : Set (Fin 5)) from hpts ▸ ⟨4, h4, rfl⟩
  have hv3 := congrArg (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 3) hv
  by_cases hv4 : v = 4
  · subst hv4; cases b₁ <;> cases b₂ <;> simp at hne hv3 <;> norm_num at hv3
  · rw [witnessSimplex4D_coord3_eq_zero_of_ne_four b₂ hv4, witnessSimplex4D_points_four] at hv3
    cases b₁ <;> simp [EuclideanSpace.single] at hv3

private lemma witnessSimplex4D_baryPoint_coord3_eq_zero {b : Bool} {m' : ℕ}
    {I : Finset (Fin 5)} (hI : I.card = m' + 1) (h4 : (4 : Fin 5) ∉ I)
    {w : Fin (m' + 1) → ℝ} (hw : ∑ j : Fin (m' + 1), w j = 1) :
    baryPoint ((witnessSimplex4D b).face hI) w 3 = 0 := by
  rw [baryPoint_eq_sum_smul _ w hw]
  have hcomp : ∀ j : Fin (m' + 1), ((witnessSimplex4D b).face hI).points j 3 = 0 := fun j ↦ by
    rw [Affine.Simplex.face_points]
    exact witnessSimplex4D_coord3_eq_zero_of_ne_four b
      fun h ↦ h4 (h ▸ Finset.orderEmbOfFin_mem I hI j)
  change (∑ j : Fin (m' + 1), w j • ((witnessSimplex4D b).face hI).points j) 3 = 0
  simp [hcomp]

private lemma witnessPoly4D_true_iteratedFDerivAlong_eq_zero (m : ℕ)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : x 3 = 0)
    (vs : List (EuclideanSpace ℝ (Fin 4))) (hlen : vs.length < 8 * m + 1) :
    TauCeti.iteratedFDerivAlong ℝ vs
      (fun y : EuclideanSpace ℝ (Fin 4) ↦ (y 3) ^ (8 * m + 1)) x = 0 := by
  let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj 3
  let ℓ : EuclideanSpace ℝ (Fin 4) →ᴬ[ℝ] ℝ := L.toContinuousAffineMap
  have hfn : (fun y : EuclideanSpace ℝ (Fin 4) ↦ (y 3) ^ (8 * m + 1)) =
      fun y ↦ (ℓ y) ^ (8 * m + 1) * (1 : ℝ) := by ext y; simp [ℓ, L]
  have hfull := iteratedFDeriv_pow_mul_eq_zero_of_eq_zero ℓ (by simpa [ℓ, L] using hx) hlen
    (contDiffAt_const (c := (1 : ℝ)))
  rw [← hfn] at hfull
  have hcd : ContDiff ℝ (vs.length : ℕ∞ω)
      (fun y : EuclideanSpace ℝ (Fin 4) ↦ (y 3) ^ (8 * m + 1)) := L.contDiff.pow (8 * m + 1)
  rw [← (List.ext_getElem (by simp) fun _ _ _ ↦ by simp :
      List.ofFn (fun i : Fin vs.length ↦ vs[i]) = vs),
    TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hcd _ x, hfull]
  simp

/-- `witnessPoly4D m k hk` is globally DOF-compatible on `witnessSimplex4D`. -/
theorem witnessPoly4D_isDofCompatible4D {m k : ℕ} (hk : 16 * m + 1 ≤ k) :
    IsDofCompatible4D witnessSimplex4D m k (witnessPoly4D m k hk) := by
  intro b₁ b₂
  by_cases hne : b₁ = b₂
  · subst hne
    refine ⟨fun v₁ v₂ hv α ↦ ?_, fun e₁ e₂ he j' β a₁ a₂ ha ↦ ?_,
      fun F₁ F₂ hF i β a₁ a₂ ha ↦ ?_, fun S₁ S₂ hS i a₁ a₂ ha ↦ ?_⟩
    · have hveq := (witnessSimplex4D b₁).independent.injective hv; subst hveq; rfl
    · have heeq : e₁ = e₂ := Subtype.ext <| Finset.coe_injective <|
        (Set.image_injective.mpr (witnessSimplex4D b₁).independent.injective) he
      subst heeq
      have hσ : sharedFacePerm e₁.2 e₁.2 he = Equiv.refl _ := Equiv.ext fun j ↦
        ((witnessSimplex4D b₁).face e₁.2).independent.injective
          (face_points_sharedFacePerm e₁.2 e₁.2 he j)
      have haeq : a₁ = a₂ := Subtype.ext
        (by rw [hσ, Equiv.refl_symm, Equiv.coe_refl, Function.comp_id] at ha; exact ha)
      subst haeq; rfl
    · have hFeq : F₁ = F₂ := Subtype.ext <| Finset.coe_injective <|
        (Set.image_injective.mpr (witnessSimplex4D b₁).independent.injective) hF
      subst hFeq
      have hσ : sharedFacePerm F₁.2 F₁.2 hF = Equiv.refl _ := Equiv.ext fun j ↦
        ((witnessSimplex4D b₁).face F₁.2).independent.injective
          (face_points_sharedFacePerm F₁.2 F₁.2 hF j)
      have haeq : a₁ = a₂ := Subtype.ext
        (by rw [hσ, Equiv.refl_symm, Equiv.coe_refl, Function.comp_id] at ha; exact ha)
      subst haeq; rfl
    · have hSeq : S₁ = S₂ := Subtype.ext <| Finset.coe_injective <|
        (Set.image_injective.mpr (witnessSimplex4D b₁).independent.injective) hS
      subst hSeq
      have hσ : sharedFacePerm S₁.2 S₁.2 hS = Equiv.refl _ := Equiv.ext fun j ↦
        ((witnessSimplex4D b₁).face S₁.2).independent.injective
          (face_points_sharedFacePerm S₁.2 S₁.2 hS j)
      have haeq : a₁ = a₂ := Subtype.ext
        (by rw [hσ, Equiv.refl_symm, Equiv.coe_refl, Function.comp_id] at ha; exact ha)
      subst haeq; rfl
  · have hzero : ∀ b (idx : DofIdx4D m k),
        dof4DNode (witnessSimplex4D b) m k idx 3 = 0 →
        (dof4DDirs (witnessSimplex4D b) m k idx).length < 8 * m + 1 →
        dof4DLM (witnessSimplex4D b) m k idx (witnessPoly4D m k hk b).1 = 0 :=
      fun b idx hn hl ↦ by
        cases b
        · change dof4DLM (witnessSimplex4D false) m k idx 0 = 0; simp
        · rw [dof4DLM_apply_of_mem_polyFunSubmodule _ m k _ (witnessPoly4D m k hk true).2]
          exact witnessPoly4D_true_iteratedFDerivAlong_eq_zero m hn _ hl
    refine ⟨fun v₁ v₂ hv α ↦ ?_, fun e₁ e₂ he j' β a₁ a₂ _ ↦ ?_,
      fun F₁ F₂ hF i β a₁ a₂ _ ↦ ?_, fun S₁ S₂ hS i a₁ a₂ _ ↦ ?_⟩
    · have hv₁ : v₁ ≠ 4 := fun h ↦ by
        subst h; have h3 := congrArg (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 3) hv
        by_cases hv2 : v₂ = 4
        · subst hv2; cases b₁ <;> cases b₂ <;> simp at hne h3 <;> norm_num at h3
        · rw [witnessSimplex4D_points_four, witnessSimplex4D_coord3_eq_zero_of_ne_four b₂ hv2]
            at h3
          cases b₁ <;> simp [EuclideanSpace.single] at h3
      have hv₂ : v₂ ≠ 4 := fun h ↦ by
        subst h; have h3 := congrArg (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 3) hv
        rw [witnessSimplex4D_coord3_eq_zero_of_ne_four b₁ hv₁, witnessSimplex4D_points_four] at h3
        cases b₂ <;> simp [EuclideanSpace.single] at h3
      rw [hzero b₁ (Sum.inl ⟨v₁, α⟩)
          (by rw [dof4DNode_vertex]; exact witnessSimplex4D_coord3_eq_zero_of_ne_four b₁ hv₁)
          (by rw [dof4DDirs_vertex, length_axisDirList]; exact α.2),
        hzero b₂ (Sum.inl ⟨v₂, α⟩)
          (by rw [dof4DNode_vertex]; exact witnessSimplex4D_coord3_eq_zero_of_ne_four b₂ hv₂)
          (by rw [dof4DDirs_vertex, length_axisDirList]; exact α.2)]
    · have h4₁ := witnessSimplex4D_not_four_of_shared hne he
      have h4₂ := witnessSimplex4D_not_four_of_shared (Ne.symm hne) he.symm
      rw [hzero b₁ (Sum.inr (Sum.inl ⟨e₁, j', β, a₁⟩))
          (by rw [dof4DNode_edge]
              exact witnessSimplex4D_baryPoint_coord3_eq_zero e₁.2 h4₁ (sum_edgeInteriorWeights a₁))
          (by rw [dof4DDirs_edge, length_axisDirList, β.2]; have := j'.isLt; omega),
        hzero b₂ (Sum.inr (Sum.inl ⟨e₂, j', β, a₂⟩))
          (by rw [dof4DNode_edge]
              exact witnessSimplex4D_baryPoint_coord3_eq_zero e₂.2 h4₂ (sum_edgeInteriorWeights a₂))
          (by rw [dof4DDirs_edge, length_axisDirList, β.2]; have := j'.isLt; omega)]
    · have h4₁ := witnessSimplex4D_not_four_of_shared hne hF
      have h4₂ := witnessSimplex4D_not_four_of_shared (Ne.symm hne) hF.symm
      have h2c : 2 * (i.1 - 1) ≤ (k - 12 * m - 3 + 2 * i.1) + 1 := by omega
      rw [hzero b₁ (Sum.inr (Sum.inr (Sum.inl ⟨F₁, i, β, a₁⟩)))
          (by rw [dof4DNode_faceTri]
              exact witnessSimplex4D_baryPoint_coord3_eq_zero F₁.2 h4₁ (sum_truncWeights2D h2c a₁))
          (by rw [dof4DDirs_faceTri, length_axisDirList, β.2]; have := i.isLt; omega),
        hzero b₂ (Sum.inr (Sum.inr (Sum.inl ⟨F₂, i, β, a₂⟩)))
          (by rw [dof4DNode_faceTri]
              exact witnessSimplex4D_baryPoint_coord3_eq_zero F₂.2 h4₂ (sum_truncWeights2D h2c a₂))
          (by rw [dof4DDirs_faceTri, length_axisDirList, β.2]; have := i.isLt; omega)]
    · have h4₁ := witnessSimplex4D_not_four_of_shared hne hS
      have h4₂ := witnessSimplex4D_not_four_of_shared (Ne.symm hne) hS.symm
      have hi : i.1 ≤ m := Nat.lt_succ_iff.mp i.isLt
      have hwc : i.1 - 1 ≤ 2 * m + 2 * i.1 - 2 := by omega
      have hcw : 2 * (i.1 - 1) ≤ (2 * m + 2 * i.1 - 2) + 1 := by omega
      have hcd : 2 * (2 * m + 2 * i.1 - 2) ≤ (k - 8 * m - 4 + 3 * i.1) + 1 := by omega
      rw [hzero b₁ (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨S₁, i, a₁⟩))))
          (by rw [dof4DNode_faceTet]
              exact witnessSimplex4D_baryPoint_coord3_eq_zero S₁.2 h4₁
                (sum_truncWeights3D hwc hcw hcd a₁))
          (by rw [dof4DDirs_faceTet, List.length_replicate]; omega),
        hzero b₂ (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨S₂, i, a₂⟩))))
          (by rw [dof4DNode_faceTet]
              exact witnessSimplex4D_baryPoint_coord3_eq_zero S₂.2 h4₂
                (sum_truncWeights3D hwc hcw hcd a₂))
          (by rw [dof4DDirs_faceTet, List.length_replicate]; omega)]

/-- `witnessFeFun4D m k hk` belongs to `feSpace4D` on `witnessSimplex4D`. -/
theorem witnessFeFun4D_mem_feSpace4D {m k : ℕ} (hm : 1 ≤ m) (hk : 16 * m + 1 ≤ k) :
    witnessFeFun4D m k hk ∈
      feSpace4D
        (interior
          ((witnessSimplex4D true).closedInterior ∪ (witnessSimplex4D false).closedInterior))
        witnessSimplex4D m k hm hk :=
  (gluedGridFun_mem_feSpace4D witnessSimplex4D_isSimplicialGrid hm hk
    (witnessPoly4D_isDofCompatible4D hk)).2

/-- `witnessFeFun4D m k hk` is not the restriction of any global polynomial on the open
two-simplex grid domain of `witnessSimplex4D`. -/
theorem witnessFeFun4D_not_poly {m k : ℕ} (hk : 16 * m + 1 ≤ k) :
    ¬ ∃ (d : ℕ) (q : EuclideanSpace ℝ (Fin 4) → ℝ),
      q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 4)) d ∧
        ∀ x ∈ interior
          ((witnessSimplex4D true).closedInterior ∪ (witnessSimplex4D false).closedInterior),
          witnessFeFun4D m k hk x = q x := by
  rintro ⟨d, q, hq_mem, hq_eq⟩
  have hagree : ∀ b₁ b₂ : Bool,
      ∀ x ∈ (witnessSimplex4D b₁).closedInterior ∩ (witnessSimplex4D b₂).closedInterior,
      (witnessPoly4D m k hk b₁).1 x = (witnessPoly4D m k hk b₂).1 x :=
    fun b₁ b₂ x ⟨hx₁, hx₂⟩ ↦ by
      cases b₁ <;> cases b₂
      · rfl
      · have hx3 : x 3 = 0 := le_antisymm
          (by simpa using (mem_witnessSimplex4D_closedInterior_iff.mp hx₁).2.2.2.1)
          (by simpa using (mem_witnessSimplex4D_closedInterior_iff.mp hx₂).2.2.2.1)
        change (0 : ℝ) = (x 3) ^ (8 * m + 1); simp [hx3]
      · have hx3 : x 3 = 0 := le_antisymm
          (by simpa using (mem_witnessSimplex4D_closedInterior_iff.mp hx₂).2.2.2.1)
          (by simpa using (mem_witnessSimplex4D_closedInterior_iff.mp hx₁).2.2.2.1)
        change (x 3) ^ (8 * m + 1) = (0 : ℝ); simp [hx3]
      · rfl
  let x₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![(1 : ℝ) / 8, 1 / 8, 1 / 8, 0]
  let xneg : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![(1 : ℝ) / 8, 1 / 8, 1 / 8, -(1 / 32)]
  let xpos : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![(1 : ℝ) / 8, 1 / 8, 1 / 8, 1 / 32]
  let U := Metric.ball x₀ (1 / 16) ∩ {y : EuclideanSpace ℝ (Fin 4) | y 3 < 0}
  have hU_open : IsOpen U :=
    Metric.isOpen_ball.inter
      (isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 3) continuous_const)
  have hxneg_U : xneg ∈ U := by
    refine ⟨?_, by change xneg 3 < 0; simp [xneg]⟩
    rw [Metric.mem_ball, dist_eq_norm, PiLp.norm_eq_of_L2]
    have hsum : (∑ i : Fin 4, ‖(xneg - x₀) i‖ ^ 2) = (1 / 32 : ℝ) ^ 2 := by
      rw [Fin.sum_univ_four]; simp [xneg, x₀]
    rw [hsum, Real.sqrt_sq (by norm_num)]; norm_num
  have hq_zero_U : ∀ y ∈ U, q y = 0 := fun y ⟨hy_ball, hy3⟩ ↦ by
    have hy3' : y 3 < 0 := hy3
    have hy_neg : y ∈ (witnessSimplex4D false).closedInterior := by
      have hd : ∀ i : Fin 4, |y i - x₀ i| < 1 / 16 := fun i ↦
        (PiLp.norm_apply_le (y - x₀) i).trans_lt (by rwa [Metric.mem_ball, dist_eq_norm] at hy_ball)
      obtain ⟨_, _⟩ := abs_lt.mp (by simpa [x₀] using hd 0)
      obtain ⟨_, _⟩ := abs_lt.mp (by simpa [x₀] using hd 1)
      obtain ⟨_, _⟩ := abs_lt.mp (by simpa [x₀] using hd 2)
      obtain ⟨_, _⟩ := abs_lt.mp (by simpa [x₀] using hd 3)
      exact mem_witnessSimplex4D_closedInterior_iff.mpr
        ⟨by linarith, by linarith, by linarith, by simp; linarith, by simp; linarith⟩
    have hy_dom := witnessSimplex4D_ball_subset_interior hy_ball
    rw [← hq_eq y hy_dom, witnessFeFun4D,
      gluedGridFun_eq_of_agree witnessSimplex4D _ hagree false hy_neg]
    rfl
  have hq0 : q = 0 := FiniteElement.polyFunSubmodule_eq_zero_of_eqOn_zero
    ⟨xneg, mem_interior_iff_mem_nhds.mpr (hU_open.mem_nhds hxneg_U)⟩ hq_mem hq_zero_U
  have hxpos_ball : xpos ∈ Metric.ball x₀ (1 / 16) := by
    rw [Metric.mem_ball, dist_eq_norm, PiLp.norm_eq_of_L2]
    have hsum : (∑ i : Fin 4, ‖(xpos - x₀) i‖ ^ 2) = (1 / 32 : ℝ) ^ 2 := by
      rw [Fin.sum_univ_four]; simp [xpos, x₀]
    rw [hsum, Real.sqrt_sq (by norm_num)]; norm_num
  have hxpos_true : xpos ∈ (witnessSimplex4D true).closedInterior :=
    mem_witnessSimplex4D_closedInterior_iff.mpr (by simp [xpos]; norm_num)
  have hval := hq_eq xpos (witnessSimplex4D_ball_subset_interior hxpos_ball)
  rw [witnessFeFun4D, gluedGridFun_eq_of_agree witnessSimplex4D _ hagree true hxpos_true,
    hq0, Pi.zero_apply] at hval
  change (xpos 3) ^ (8 * m + 1) = 0 at hval
  have hpos3 : (0 : ℝ) < xpos 3 := by simp [xpos]
  exact (pow_ne_zero (8 * m + 1) hpos3.ne') hval

/-- **Non-vacuity & non-polynomial witness**: there exists a nonempty open 4D domain `Ω`, a
conforming 4D two-simplex grid `witnessSimplex4D`, and a genuine non-polynomial function in
`feSpace4D Ω witnessSimplex4D m k hm hk` satisfying `ContDiffOn ℝ (m : ℕ∞ω) v Ω` and
`MeasureTheory.MemLp v 2 (MeasureTheory.volume.restrict Ω)`. -/
theorem exists_nonpoly_mem_feSpace4D {m k : ℕ} (hm : 1 ≤ m) (hk : 16 * m + 1 ≤ k) :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 4)))
      (T : Bool → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 4)
      (v : EuclideanSpace ℝ (Fin 4) → ℝ),
      Ω.Nonempty ∧ IsSimplicialGrid Ω T ∧ v ∈ feSpace4D Ω T m k hm hk ∧
        ContDiffOn ℝ (m : ℕ∞ω) v Ω ∧
        MeasureTheory.MemLp v 2 (MeasureTheory.volume.restrict Ω) ∧
        ¬ ∃ (d : ℕ) (q : EuclideanSpace ℝ (Fin 4) → ℝ),
          q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 4)) d ∧ ∀ x ∈ Ω, v x = q x :=
  ⟨_, witnessSimplex4D, witnessFeFun4D m k hk, witnessSimplex4D_nonempty,
    witnessSimplex4D_isSimplicialGrid, witnessFeFun4D_mem_feSpace4D hm hk,
    theorem3_2_contDiffOn witnessSimplex4D_isSimplicialGrid hm hk
      (witnessFeFun4D_mem_feSpace4D hm hk),
    theorem3_2_memLp witnessSimplex4D_isSimplicialGrid hm hk
      (witnessFeFun4D_mem_feSpace4D hm hk),
    witnessFeFun4D_not_poly hk⟩

end Papers.arxiv_2202_05837

end
