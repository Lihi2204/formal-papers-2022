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

public import Papers.arxiv_2202_05837.Element3DLocal
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import PaperLib.NumericalAnalysis.FiniteElement.PolynomialInverse
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 3D $C^m$-$P_k^{(3)}$ Global Finite Element Space and $C^m(\Omega)$ Conformity (Theorem 2.2)

Formalizes Section 2 global finite-element theory from `main.tex` under standard Lean axioms:
inter-element DOF compatibility `IsDofCompatible3D`, dual nodal basis expansion
`poly_eq_sum_dof3DLM_nodalBasis3D`, the global finite element space `feSpace3D`, canonical
simplicial gluing `gluedGridFun_mem_feSpace3D`, Theorem 2.2 of `main.tex` (named `theorem2_3_*`
here: `theorem2_3_contDiffOn`, `theorem2_3_memLp_of_isBounded`, `theorem2_3_memLp`), and an
explicit non-polynomial witness `exists_nonpoly_mem_feSpace3D` on `witnessTet`.

## Main declarations

* `Papers.arxiv_2202_05837.IsDofCompatible3D`: shared vertex, edge, and face-triangle DOF
  compatibility across simplices in a 3D simplicial family.
* `Papers.arxiv_2202_05837.poly_eq_sum_dof3DLM_nodalBasis3D`,
  `poly_apply_eq_sum_dof3DLM_nodalBasis3D`: local expansion in the dual nodal basis `nodalBasis3D`.
* `Papers.arxiv_2202_05837.feSpace3D`, `mem_feSpace3D_iff`, `mem_feSpace3D_iff_poly`:
  global 3D $C^m$-$P_k^{(3)}$ finite element space `Submodule ℝ (EuclideanSpace ℝ (Fin 3) → ℝ)`.
* `Papers.arxiv_2202_05837.gluedGridFun_mem_feSpace3D`, `theorem2_3_contDiffOn`,
  `theorem2_3_memLp_of_isBounded`, `theorem2_3_memLp`: Theorem 2.2 of `main.tex` ($C^m(\Omega)$
  regularity and $L^2(\Omega)$ membership).
* `Papers.arxiv_2202_05837.witnessFePoly3D`, `witnessFeFun3D`,
  `exists_nonpoly_mem_feSpace3D`: non-polynomial $C^m(\Omega) \cap L^2(\Omega)$ witness on
  `witnessTet`.

## Formalization Notes
See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2202_05837

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology

/-! ### 1. Inter-Element DOF Compatibility, Nodal Expansion, and Global Space `feSpace3D` -/

section GlobalSpace3D

/-- Compatibility of local 3D $C^m$-$P_k^{(3)}$ polynomial families across shared vertices
(`4m + 1`), edges (`2m + 1`, equivariant under `sharedFacePerm`), and face-triangles (`m + 1`,
equivariant under `sharedFacePerm`). -/
@[nolint defsWithUnderscore]
def IsDofCompatible3D {ι : Type*}
    (T : ι → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (m k : ℕ)
    (p : ι → Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 3)) k) : Prop :=
  (∀ (t₁ t₂ : ι) (v₁ v₂ : Fin 4), (T t₁).points v₁ = (T t₂).points v₂ →
    ∀ α : VertexJetMulti 3 (4 * m + 1),
      dof3DLM (T t₁) m k (.vertex v₁ α) (p t₁).1 =
        dof3DLM (T t₂) m k (.vertex v₂ α) (p t₂).1) ∧
  (∀ (t₁ t₂ : ι) (e₁ e₂ : SimplexEdge 3)
    (hpts : (T t₁).points '' (e₁.1 : Set (Fin 4)) =
      (T t₂).points '' (e₂.1 : Set (Fin 4)))
    (j' : Fin (2 * m + 1)) (β : SimplexBaryIndex 1 j'.1)
    (a₁ a₂ : EdgeInteriorIdx (Int.toNat ((k : ℤ) - 8 * m - 1 + j'.1))),
      a₁.1 = a₂.1 ∘ (sharedFacePerm e₁.2 e₂.2 hpts).symm →
      dof3DLM (T t₁) m k (.edge e₁ j' β a₁) (p t₁).1 =
        dof3DLM (T t₂) m k (.edge e₂ j' β a₂) (p t₂).1) ∧
  (∀ (t₁ t₂ : ι) (F₁ F₂ : SimplexFace2D 3)
    (hpts : (T t₁).points '' (F₁.1 : Set (Fin 4)) =
      (T t₂).points '' (F₂.1 : Set (Fin 4)))
    (i : Fin (m + 1)) (a₁ a₂ : TruncSet2D (k - 6 * m - 3 + 2 * i.1) (i.1 - 1)),
      a₁.1 = a₂.1 ∘ (sharedFacePerm F₁.2 F₂.2 hpts).symm →
      dof3DLM (T t₁) m k (.face F₁ i a₁) (p t₁).1 =
        dof3DLM (T t₂) m k (.face F₂ i a₂) (p t₂).1)

theorem isDofCompatible3D_def {ι : Type*}
    (T : ι → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (m k : ℕ)
    (p : ι → Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 3)) k) :
    IsDofCompatible3D T m k p =
      ((∀ (t₁ t₂ : ι) (v₁ v₂ : Fin 4), (T t₁).points v₁ = (T t₂).points v₂ →
        ∀ α : VertexJetMulti 3 (4 * m + 1),
          dof3DLM (T t₁) m k (.vertex v₁ α) (p t₁).1 =
            dof3DLM (T t₂) m k (.vertex v₂ α) (p t₂).1) ∧
      (∀ (t₁ t₂ : ι) (e₁ e₂ : SimplexEdge 3)
        (hpts : (T t₁).points '' (e₁.1 : Set (Fin 4)) =
          (T t₂).points '' (e₂.1 : Set (Fin 4)))
        (j' : Fin (2 * m + 1)) (β : SimplexBaryIndex 1 j'.1)
        (a₁ a₂ : EdgeInteriorIdx (Int.toNat ((k : ℤ) - 8 * m - 1 + j'.1))),
          a₁.1 = a₂.1 ∘ (sharedFacePerm e₁.2 e₂.2 hpts).symm →
          dof3DLM (T t₁) m k (.edge e₁ j' β a₁) (p t₁).1 =
            dof3DLM (T t₂) m k (.edge e₂ j' β a₂) (p t₂).1) ∧
      (∀ (t₁ t₂ : ι) (F₁ F₂ : SimplexFace2D 3)
        (hpts : (T t₁).points '' (F₁.1 : Set (Fin 4)) =
          (T t₂).points '' (F₂.1 : Set (Fin 4)))
        (i : Fin (m + 1)) (a₁ a₂ : TruncSet2D (k - 6 * m - 3 + 2 * i.1) (i.1 - 1)),
          a₁.1 = a₂.1 ∘ (sharedFacePerm F₁.2 F₂.2 hpts).symm →
          dof3DLM (T t₁) m k (.face F₁ i a₁) (p t₁).1 =
            dof3DLM (T t₂) m k (.face F₂ i a₂) (p t₂).1)) := by
  rfl

theorem isDofCompatible3D_zero {ι : Type*}
    (T : ι → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (m k : ℕ) :
    IsDofCompatible3D T m k 0 := by
  refine ⟨fun _ _ _ _ _ _ ↦ by simp, fun _ _ _ _ _ _ _ _ _ _ ↦ by simp,
    fun _ _ _ _ _ _ _ _ _ ↦ by simp⟩

theorem isDofCompatible3D_add {ι : Type*}
    {T : ι → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3} {m k : ℕ}
    {p q : ι → Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 3)) k}
    (hp : IsDofCompatible3D T m k p) (hq : IsDofCompatible3D T m k q) :
    IsDofCompatible3D T m k (p + q) := by
  refine ⟨fun t₁ t₂ v₁ v₂ hv α ↦ ?_, fun t₁ t₂ e₁ e₂ hpts j' β a₁ a₂ ha ↦ ?_,
    fun t₁ t₂ F₁ F₂ hpts i a₁ a₂ ha ↦ ?_⟩
  · simp only [Pi.add_apply, Submodule.coe_add, map_add]
    rw [hp.1 t₁ t₂ v₁ v₂ hv α, hq.1 t₁ t₂ v₁ v₂ hv α]
  · simp only [Pi.add_apply, Submodule.coe_add, map_add]
    rw [hp.2.1 t₁ t₂ e₁ e₂ hpts j' β a₁ a₂ ha, hq.2.1 t₁ t₂ e₁ e₂ hpts j' β a₁ a₂ ha]
  · simp only [Pi.add_apply, Submodule.coe_add, map_add]
    rw [hp.2.2 t₁ t₂ F₁ F₂ hpts i a₁ a₂ ha, hq.2.2 t₁ t₂ F₁ F₂ hpts i a₁ a₂ ha]

theorem isDofCompatible3D_smul {ι : Type*}
    {T : ι → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3} {m k : ℕ} (c : ℝ)
    {p : ι → Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 3)) k}
    (hp : IsDofCompatible3D T m k p) : IsDofCompatible3D T m k (c • p) := by
  refine ⟨fun t₁ t₂ v₁ v₂ hv α ↦ ?_, fun t₁ t₂ e₁ e₂ hpts j' β a₁ a₂ ha ↦ ?_,
    fun t₁ t₂ F₁ F₂ hpts i a₁ a₂ ha ↦ ?_⟩
  · simp only [Pi.smul_apply, SetLike.val_smul, map_smul, hp.1 t₁ t₂ v₁ v₂ hv α]
  · simp only [Pi.smul_apply, SetLike.val_smul, map_smul, hp.2.1 t₁ t₂ e₁ e₂ hpts j' β a₁ a₂ ha]
  · simp only [Pi.smul_apply, SetLike.val_smul, map_smul, hp.2.2 t₁ t₂ F₁ F₂ hpts i a₁ a₂ ha]

/-- Local dual nodal basis expansion on each 3-simplex `T t`. -/
theorem poly_eq_sum_dof3DLM_nodalBasis3D {ι : Type*}
    (T : ι → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    {m k : ℕ} (hm : 1 ≤ m) (hk : 8 * m + 1 ≤ k)
    (p : ι → Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 3)) k) (t : ι) :
    (p t).1 = ∑ idx : DofIdx3D m k,
      dof3DLM (T t) m k idx (p t).1 • (nodalBasis3D (T t) hm hk idx).1 := by
  have hval := congrArg Subtype.val ((nodalBasis3D (T t) hm hk).sum_repr (p t))
  rw [Submodule.coe_sum] at hval
  refine hval.symm.trans (Finset.sum_congr rfl fun idx _ ↦ ?_)
  rw [SetLike.val_smul, nodalBasis3D_def, Submodule.IsUnisolvent.nodalBasis_repr_apply]

/-- Pointwise dual nodal basis expansion on each 3-simplex `T t`. -/
theorem poly_apply_eq_sum_dof3DLM_nodalBasis3D {ι : Type*}
    (T : ι → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    {m k : ℕ} (hm : 1 ≤ m) (hk : 8 * m + 1 ≤ k)
    (p : ι → Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 3)) k)
    (t : ι) (x : EuclideanSpace ℝ (Fin 3)) :
    (p t).1 x = ∑ idx : DofIdx3D m k,
      dof3DLM (T t) m k idx (p t).1 * (nodalBasis3D (T t) hm hk idx).1 x := by
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
    congrFun (poly_eq_sum_dof3DLM_nodalBasis3D T hm hk p t) x

/-- The global 3D $C^m$-$P_k^{(3)}$ finite element space `V_h` on a simplicial family `T` over
`Ω`, matching Theorem 2.2 in `main.tex`. -/
@[nolint defsWithUnderscore]
noncomputable def feSpace3D (Ω : Set (EuclideanSpace ℝ (Fin 3))) {ι : Type*}
    (T : ι → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (m k : ℕ)
    (hm : 1 ≤ m) (hk : 8 * m + 1 ≤ k) : Submodule ℝ (EuclideanSpace ℝ (Fin 3) → ℝ) where
  carrier := {v | ∃ p : ι → Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 3)) k,
    IsDofCompatible3D T m k p ∧
    ∀ (t : ι) (x : EuclideanSpace ℝ (Fin 3)), x ∈ (T t).closedInterior ∩ Ω →
      v x = ∑ idx : DofIdx3D m k,
        dof3DLM (T t) m k idx (p t).1 * (nodalBasis3D (T t) hm hk idx).1 x}
  zero_mem' := ⟨0, isDofCompatible3D_zero T m k, fun _ _ _ ↦ by
    simp only [Pi.zero_apply, Submodule.coe_zero, map_zero, zero_mul, Finset.sum_const_zero]⟩
  add_mem' := by
    rintro v₁ v₂ ⟨p₁, hp₁, hv₁⟩ ⟨p₂, hp₂, hv₂⟩
    refine ⟨p₁ + p₂, isDofCompatible3D_add hp₁ hp₂, fun t x hx ↦ ?_⟩
    simp only [Pi.add_apply, Submodule.coe_add, map_add, add_mul, Finset.sum_add_distrib]
    rw [hv₁ t x hx, hv₂ t x hx]
  smul_mem' := by
    rintro c v ⟨p, hp, hv⟩
    refine ⟨c • p, isDofCompatible3D_smul c hp, fun t x hx ↦ ?_⟩
    simp only [Pi.smul_apply, SetLike.val_smul, map_smul, smul_eq_mul, mul_assoc,
      ← Finset.mul_sum]
    rw [hv t x hx]

theorem mem_feSpace3D_iff {Ω : Set (EuclideanSpace ℝ (Fin 3))} {ι : Type*}
    {T : ι → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3} {m k : ℕ}
    {hm : 1 ≤ m} {hk : 8 * m + 1 ≤ k} {v : EuclideanSpace ℝ (Fin 3) → ℝ} :
    v ∈ feSpace3D Ω T m k hm hk ↔
      ∃ p : ι → Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 3)) k,
        IsDofCompatible3D T m k p ∧
        ∀ (t : ι) (x : EuclideanSpace ℝ (Fin 3)), x ∈ (T t).closedInterior ∩ Ω →
          v x = ∑ idx : DofIdx3D m k,
            dof3DLM (T t) m k idx (p t).1 * (nodalBasis3D (T t) hm hk idx).1 x :=
  Iff.rfl

theorem mem_feSpace3D_iff_poly {Ω : Set (EuclideanSpace ℝ (Fin 3))} {ι : Type*}
    {T : ι → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3} {m k : ℕ}
    {hm : 1 ≤ m} {hk : 8 * m + 1 ≤ k} {v : EuclideanSpace ℝ (Fin 3) → ℝ} :
    v ∈ feSpace3D Ω T m k hm hk ↔
      ∃ p : ι → Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 3)) k,
        IsDofCompatible3D T m k p ∧
        ∀ (t : ι) (x : EuclideanSpace ℝ (Fin 3)),
          x ∈ (T t).closedInterior ∩ Ω → v x = (p t).1 x := by
  simp_rw [mem_feSpace3D_iff, ← poly_apply_eq_sum_dof3DLM_nodalBasis3D T hm hk]

end GlobalSpace3D

/-! ### 2. Shared Sub-Simplex Jet Vanishing and Theorem 2.2 (`theorem2_3_*`) -/

section Theorem23Conformity

private def truncSet2DPerm {d c : ℕ} (σ : Equiv.Perm (Fin 3)) (a : TruncSet2D d c) :
    TruncSet2D d c :=
  ⟨a.1 ∘ σ, (Equiv.sum_comp σ a.1).trans a.2.1, fun v ↦ by
    have h1 : (a.1 ∘ σ) v + ∑ u ∈ Finset.univ.erase v, (a.1 ∘ σ) u = d :=
      (Finset.add_sum_erase Finset.univ (a.1 ∘ σ) (Finset.mem_univ v)).trans
        ((Equiv.sum_comp σ a.1).trans a.2.1)
    have h2 : a.1 (σ v) + ∑ u ∈ Finset.univ.erase (σ v), a.1 u = d :=
      (Finset.add_sum_erase Finset.univ a.1 (Finset.mem_univ (σ v))).trans a.2.1
    have hc := a.2.2 (σ v)
    change c ≤ ∑ u ∈ Finset.univ.erase v, (a.1 ∘ σ) u
    change a.1 (σ v) + _ = d at h1
    omega⟩

private lemma exists_shared_subface_of_subset
    {K₁ K₂ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3}
    {I₁ I₂ : Finset (Fin 4)}
    (hpts : K₁.points '' (I₁ : Set (Fin 4)) = K₂.points '' (I₂ : Set (Fin 4)))
    {J₁ : Finset (Fin 4)} (hJ₁ : J₁ ⊆ I₁) :
    ∃ J₂ : Finset (Fin 4), J₂ ⊆ I₂ ∧ J₂.card = J₁.card ∧
      K₁.points '' (J₁ : Set (Fin 4)) = K₂.points '' (J₂ : Set (Fin 4)) := by
  classical
  let J₂ : Finset (Fin 4) := I₂.filter fun w ↦ K₂.points w ∈ K₁.points '' (J₁ : Set (Fin 4))
  have himg : K₁.points '' (J₁ : Set (Fin 4)) = K₂.points '' (J₂ : Set (Fin 4)) := by
    ext x; constructor
    · rintro ⟨v, hv, rfl⟩
      have hx : K₁.points v ∈ K₂.points '' (I₂ : Set (Fin 4)) :=
        hpts ▸ ⟨v, hJ₁ hv, rfl⟩
      obtain ⟨w, hwI₂, hweq⟩ := hx
      exact ⟨w, Finset.mem_filter.mpr ⟨hwI₂, hweq ▸ ⟨v, hv, rfl⟩⟩, hweq⟩
    · rintro ⟨w, hw, rfl⟩
      exact (Finset.mem_filter.mp hw).2
  have hfin_eq : J₁.image K₁.points = J₂.image K₂.points := by
    rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_image]
    exact himg
  have hcard : J₂.card = J₁.card := by
    rw [← Finset.card_image_of_injective J₂ K₂.independent.injective, ← hfin_eq,
      Finset.card_image_of_injective J₁ K₁.independent.injective]
  exact ⟨J₂, Finset.filter_subset _ _, hcard, himg⟩

private lemma edgeInteriorWeights_congr {N₁ N₂ : ℕ} (h : N₁ = N₂) (a : Fin 2 → ℕ) :
    edgeInteriorWeights N₁ a = edgeInteriorWeights N₂ a := by subst h; rfl

private lemma dof3DLM_edge_eq_of_shared
    {K₁ K₂ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3}
    {m k : ℕ} {e₁ e₂ : SimplexEdge 3}
    (hpts : K₁.points '' (e₁.1 : Set (Fin 4)) = K₂.points '' (e₂.1 : Set (Fin 4)))
    (j' : Fin (2 * m + 1)) (β : SimplexBaryIndex 1 j'.1)
    {a₁ a₂ : EdgeInteriorIdx (Int.toNat ((k : ℤ) - 8 * m - 1 + j'.1))}
    (ha : a₁.1 = a₂.1 ∘ (sharedFacePerm e₁.2 e₂.2 hpts).symm) :
    dof3DLM K₁ m k (.edge e₁ j' β a₁) = dof3DLM K₂ m k (.edge e₂ j' β a₂) := by
  rw [dof3DLM_edge, dof3DLM_edge, hpts]
  have hpt : baryPoint (K₁.face e₁.2)
      (edgeInteriorWeights (Int.toNat ((k : ℤ) - 8 * m - 1 + j'.1)) a₁.1) =
      baryPoint (K₂.face e₂.2)
        (edgeInteriorWeights (Int.toNat ((k : ℤ) - 8 * m - 1 + j'.1)) a₂.1) := by
    rw [ha]
    exact baryPoint_face_sharedFacePerm e₁.2 e₂.2 hpts _
      (edgeInteriorWeights_perm _) (sum_edgeInteriorWeights a₂)
  rw [hpt]

private lemma dof3DLM_face_eq_of_shared
    {K₁ K₂ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3}
    {m k : ℕ} {F₁ F₂ : SimplexFace2D 3}
    (hpts : K₁.points '' (F₁.1 : Set (Fin 4)) = K₂.points '' (F₂.1 : Set (Fin 4)))
    (i : Fin (m + 1))
    {a₁ a₂ : TruncSet2D (k - 6 * m - 3 + 2 * i.1) (i.1 - 1)}
    (ha : a₁.1 = a₂.1 ∘ (sharedFacePerm F₁.2 F₂.2 hpts).symm) :
    dof3DLM K₁ m k (.face F₁ i a₁) = dof3DLM K₂ m k (.face F₂ i a₂) := by
  rw [dof3DLM_face, dof3DLM_face, hpts]
  have hpt : baryPoint (K₁.face F₁.2)
      (truncWeights2D (k - 6 * m - 3 + 2 * i.1) (i.1 - 1) a₁.1) =
      baryPoint (K₂.face F₂.2)
        (truncWeights2D (k - 6 * m - 3 + 2 * i.1) (i.1 - 1) a₂.1) := by
    rw [ha]
    exact baryPoint_face_sharedFacePerm F₁.2 F₂.2 hpts _
      (truncWeights2D_perm _ _) (sum_truncWeights2D (by have := i.isLt; omega) a₂)
  rw [hpt]

private lemma iteratedFDeriv_sub_eq_zero_of_shared_subsimplex
    {ι : Type*} {T : ι → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3}
    {m k : ℕ} (hm : 1 ≤ m) (hk : 8 * m + 1 ≤ k)
    {p : ι → Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 3)) k}
    (hp : IsDofCompatible3D T m k p)
    {t₁ t₂ : ι} {m' : ℕ} (hm' : m' < 3) {I₁ I₂ : Finset (Fin 4)}
    (h₁ : I₁.card = m' + 1) (h₂ : I₂.card = m' + 1)
    (hpts : (T t₁).points '' (I₁ : Set (Fin 4)) = (T t₂).points '' (I₂ : Set (Fin 4))) :
    ∀ r ≤ m, ∀ x ∈ ((T t₁).face h₁).closedInterior,
      iteratedFDeriv ℝ r (p t₁).1 x = iteratedFDeriv ℝ r (p t₂).1 x := by
  let q : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 3)) k := p t₁ - p t₂
  have hq_val : q.1 = (p t₁).1 - (p t₂).1 := rfl
  have hvert_q : ∀ v₁ ∈ I₁, ∀ α : VertexJetMulti 3 (4 * m + 1),
      dof3DLM (T t₁) m k (.vertex v₁ α) q.1 = 0 := fun v₁ hv₁ α ↦ by
    have hv_img : (T t₁).points v₁ ∈ (T t₂).points '' (I₂ : Set (Fin 4)) :=
      hpts ▸ ⟨v₁, hv₁, rfl⟩
    obtain ⟨v₂, _, hv_eq⟩ := hv_img
    have hdlm : dof3DLM (T t₁) m k (.vertex v₁ α) = dof3DLM (T t₂) m k (.vertex v₂ α) := by
      rw [dof3DLM_vertex, dof3DLM_vertex, hv_eq]
    rw [hq_val, map_sub, hp.1 t₁ t₂ v₁ v₂ hv_eq.symm α, hdlm, sub_self]
  have hedge_q : ∀ e₁ : SimplexEdge 3, e₁.1 ⊆ I₁ →
      ∀ (j' : Fin (2 * m + 1)) (β : SimplexBaryIndex 1 j'.1)
        (a₁ : EdgeInteriorIdx (Int.toNat ((k : ℤ) - 8 * m - 1 + j'.1))),
        dof3DLM (T t₁) m k (.edge e₁ j' β a₁) q.1 = 0 := fun e₁ he₁ j' β a₁ ↦ by
    obtain ⟨e₂_set, _, he₂_card, hpts_e⟩ := exists_shared_subface_of_subset hpts he₁
    let e₂ : SimplexEdge 3 := ⟨e₂_set, e₁.2 ▸ he₂_card⟩
    let σ := sharedFacePerm e₁.2 e₂.2 hpts_e
    let a₂ := EdgeInteriorIdx.perm σ a₁
    have ha_eq : a₁.1 = a₂.1 ∘ σ.symm := by
      ext j; rw [Function.comp_apply, EdgeInteriorIdx.coe_perm, Function.comp_apply,
        Equiv.apply_symm_apply]
    have hdlm := dof3DLM_edge_eq_of_shared hpts_e j' β ha_eq (k := k) (m := m)
    rw [hq_val, map_sub, hp.2.1 t₁ t₂ e₁ e₂ hpts_e j' β a₁ a₂ ha_eq, hdlm, sub_self]
  have hsub_eq : ∀ r ≤ m, ∀ x ∈ ((T t₁).face h₁).closedInterior,
      iteratedFDeriv ℝ r q.1 x = 0 →
      iteratedFDeriv ℝ r (p t₁).1 x = iteratedFDeriv ℝ r (p t₂).1 x := fun r _ x _ h0 ↦ by
    have hcd1 : ContDiff ℝ r (p t₁).1 :=
      (contDiff_of_mem_polyFunSubmodule (p t₁).2 ∞).of_le (WithTop.coe_le_coe.mpr le_top)
    have hcd2 : ContDiff ℝ r (p t₂).1 :=
      (contDiff_of_mem_polyFunSubmodule (p t₂).2 ∞).of_le (WithTop.coe_le_coe.mpr le_top)
    have hsub := congrFun (iteratedFDeriv_sub hcd1 hcd2) x
    rw [Pi.sub_apply, ← hq_val, h0] at hsub
    exact sub_eq_zero.mp hsub.symm
  rcases (by omega : m' = 0 ∨ m' = 1 ∨ m' = 2) with rfl | rfl | rfl
  · obtain ⟨v₁, rfl⟩ := Finset.card_eq_one.mp h₁
    intro r hr x hx
    refine hsub_eq r hr x hx ?_
    rcases hx with ⟨w, hw1, _, rfl⟩
    have hw0 : w 0 = 1 := by simpa using hw1
    have hpt0 : ((T t₁).face h₁).points 0 = (T t₁).points v₁ := by
      have hm0 := Finset.orderEmbOfFin_mem ({v₁} : Finset (Fin 4)) h₁ 0
      rw [Finset.mem_singleton] at hm0
      rw [Affine.Simplex.face_points, hm0]
    rw [Finset.univ.affineCombination_eq_linear_combination _ _ hw1, Fin.sum_univ_one, hw0,
      one_smul, hpt0]
    have hq_cd : ContDiff ℝ (∞ : ℕ∞ω) q.1 := contDiff_of_mem_polyFunSubmodule q.2 ∞
    let bas := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    refine iteratedFDeriv_eq_zero_of_forall_iteratedFDerivAlong_span hq_cd
      (WithTop.coe_le_coe.mpr le_top) bas.span_eq fun ws hwslen hws ↦ ?_
    obtain ⟨β, hβ⟩ := exists_perm_axisDirList bas ws hws
    have hsum_β : ∑ j : Fin 3, β j < 4 * m + 1 := by
      rw [← length_axisDirList bas β, ← hβ.length_eq, hwslen]; omega
    rw [hβ.iteratedFDerivAlong_eq hq_cd (WithTop.coe_le_coe.mpr le_top)]
    simpa only [bas, OrthonormalBasis.coe_toBasis, dof3DLM_vertex,
      smoothDirJetLM_apply_poly, polyDirJetLM_apply] using
      hvert_q v₁ (Finset.mem_singleton_self v₁) ⟨β, hsum_β⟩
  · let e₁ : SimplexEdge 3 := ⟨I₁, h₁⟩
    have hvan := (single_edge_fullJet_vanish_of_euclidean_jets (d := 3) (k := k)
      (c := 4 * m + 1) (w := 2 * m + 1) (by decide) (by omega) (by omega) (T t₁) (p := q) e₁
      (fun v hv α ↦ by
        simpa only [dof3DLM_vertex, smoothDirJetLM_apply_poly] using hvert_q v hv α)
      (fun j' β a ↦ by
        have hN : Int.toNat ((k : ℤ) - 2 * ↑(4 * m + 1) + 1 + j'.1) =
            Int.toNat ((k : ℤ) - 8 * m - 1 + j'.1) := congrArg Int.toNat (by push_cast; ring)
        let a' : EdgeInteriorIdx (Int.toNat ((k : ℤ) - 8 * m - 1 + j'.1)) :=
          ⟨a.1, hN ▸ a.2.1, a.2.2⟩
        have he := hedge_q e₁ Subset.rfl j' β a'
        rw [edgeInteriorWeights_congr hN a.1]
        simpa only [dof3DLM_edge, smoothDirJetLM_apply_poly] using he)).2.2
    exact fun r hr x hx ↦ hsub_eq r hr x hx (hvan r (by omega) (by omega) x hx)
  · have hc_compl : I₁ᶜ.card = 1 := by
      rw [Finset.card_compl, Fintype.card_fin, h₁]
    obtain ⟨v, hv_compl⟩ := Finset.card_eq_one.mp hc_compl
    have hI₁_eq : I₁ = {v}ᶜ := by rw [← hv_compl, compl_compl]
    subst hI₁_eq
    let F₂ : SimplexFace2D 3 := ⟨I₂, h₂⟩
    have hface_q := (facet_bubble_factor_of_dof3D_face_zero (T t₁) v hm hk q.2
      (fun u hu α ↦ hvert_q u hu α) (fun e he j' β a ↦ hedge_q e he j' β a)
      fun hF i a₁ ↦ by
        let F₁ : SimplexFace2D 3 := ⟨{v}ᶜ, hF⟩
        let σ := sharedFacePerm F₁.2 F₂.2 hpts
        let a₂ := truncSet2DPerm σ a₁
        have ha_eq : a₁.1 = a₂.1 ∘ σ.symm := by
          ext j; change a₁.1 j = a₁.1 (σ (σ.symm j)); rw [Equiv.apply_symm_apply]
        have hdlm := dof3DLM_face_eq_of_shared (F₁ := F₁) (F₂ := F₂) hpts i ha_eq
        rw [hq_val, map_sub, hp.2.2 t₁ t₂ F₁ F₂ hpts i a₁ a₂ ha_eq, hdlm, sub_self]).2
    exact fun r hr x hx ↦ hsub_eq r hr x hx (hface_q r hr x hx)

/-- On any conforming 3D grid `hgrid`, a DOF-compatible polynomial family `p` glues to a function
`gluedGridFun T (fun t ↦ (p t).1)` agreeing with `(p t).1` on `(T t).closedInterior` and lying
in `feSpace3D Ω T m k hm hk`. -/
theorem gluedGridFun_mem_feSpace3D {ι : Type*} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {T : ι → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3}
    (hgrid : IsSimplicialGrid Ω T) {m k : ℕ} (hm : 1 ≤ m) (hk : 8 * m + 1 ≤ k)
    {p : ι → Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 3)) k}
    (hp : IsDofCompatible3D T m k p) :
    (∀ (t : ι) (x : EuclideanSpace ℝ (Fin 3)),
      x ∈ (T t).closedInterior → gluedGridFun T (fun s ↦ (p s).1) x = (p t).1 x) ∧
      gluedGridFun T (fun s ↦ (p s).1) ∈ feSpace3D Ω T m k hm hk := by
  have hagree : ∀ (t₁ t₂ : ι) (x : EuclideanSpace ℝ (Fin 3)),
      x ∈ (T t₁).closedInterior ∩ (T t₂).closedInterior → (p t₁).1 x = (p t₂).1 x := by
    intro t₁ t₂ x hx
    by_cases heq : t₁ = t₂
    · subst heq; rfl
    · rcases hgrid.conforming t₁ t₂ heq with hemp | ⟨m', hm', I₁, I₂, h₁, h₂, hpts, hinter⟩
      · exact absurd (hemp ▸ hx : x ∈ (∅ : Set (EuclideanSpace ℝ (Fin 3)))) (Set.notMem_empty x)
      · have h0 := iteratedFDeriv_sub_eq_zero_of_shared_subsimplex hm hk hp hm' h₁ h₂ hpts
          0 (Nat.zero_le m) x (hinter ▸ hx)
        simpa only [iteratedFDeriv_zero_apply] using congrArg (fun M ↦ M Fin.elim0) h0
  have hglue : ∀ (t : ι) (x : EuclideanSpace ℝ (Fin 3)),
      x ∈ (T t).closedInterior → gluedGridFun T (fun s ↦ (p s).1) x = (p t).1 x :=
    fun t x hx ↦ gluedGridFun_eq_of_agree T (fun s ↦ (p s).1) hagree t hx
  refine ⟨hglue, mem_feSpace3D_iff_poly.mpr ⟨p, hp, fun t x hx ↦ hglue t x hx.1⟩⟩

/-- **Theorem 2.2 of `main.tex` (`theorem2_3_contDiffOn`, $C^m(\Omega)$ regularity)**: every
`v ∈ feSpace3D Ω T m k hm hk` on a conforming 3D simplicial grid `hgrid` belongs to `C^m(Ω)`. -/
theorem theorem2_3_contDiffOn {ι : Type*} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {T : ι → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3}
    (hgrid : IsSimplicialGrid Ω T) {m k : ℕ} (hm : 1 ≤ m) (hk : 8 * m + 1 ≤ k)
    {v : EuclideanSpace ℝ (Fin 3) → ℝ} (hv : v ∈ feSpace3D Ω T m k hm hk) :
    ContDiffOn ℝ (m : ℕ∞ω) v Ω := by
  obtain ⟨p, hp, hv_eq⟩ := mem_feSpace3D_iff_poly.mp hv
  exact hgrid.contDiffOn_of_face_iteratedFDeriv_eq (fun t ↦ (p t).1)
    (fun t ↦ contDiff_of_mem_polyFunSubmodule (p t).2 (m : ℕ∞ω)) hv_eq
    fun t₁ t₂ _ m' hm' I₁ I₂ h₁ h₂ hpts _ r hr x hx ↦
      iteratedFDeriv_sub_eq_zero_of_shared_subsimplex hm hk hp hm' h₁ h₂ hpts r hr x hx

/-- **Theorem 2.2 of `main.tex` (`theorem2_3_memLp_of_isBounded`, $L^2(\Omega)$ membership)**:
on any locally finite conforming 3D simplicial grid `hgrid` over a bounded domain `Ω`, every
`v ∈ feSpace3D Ω T m k hm hk` belongs to `L^2(Ω)`. -/
theorem theorem2_3_memLp_of_isBounded {ι : Type*} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {T : ι → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3}
    (hgrid : IsSimplicialGrid Ω T) (hΩ : Bornology.IsBounded Ω)
    {m k : ℕ} (hm : 1 ≤ m) (hk : 8 * m + 1 ≤ k)
    {v : EuclideanSpace ℝ (Fin 3) → ℝ} (hv : v ∈ feSpace3D Ω T m k hm hk) :
    MeasureTheory.MemLp v 2 (MeasureTheory.volume.restrict Ω) := by
  obtain ⟨p, _, hv_eq⟩ := mem_feSpace3D_iff_poly.mp hv
  exact hgrid.memLp_of_contDiffOn_of_isBounded MeasureTheory.volume hΩ (fun t ↦ (p t).1)
    (fun t ↦ (contDiff_of_mem_polyFunSubmodule (p t).2 (m : ℕ∞ω)).continuous)
    hv_eq (theorem2_3_contDiffOn hgrid hm hk hv) 2

/-- **Theorem 2.2 of `main.tex` (`theorem2_3_memLp`, $L^2(\Omega)$ membership)**: on a finite
conforming 3D simplicial grid `hgrid`, every `v ∈ feSpace3D Ω T m k hm hk` belongs to `L^2(Ω)`. -/
theorem theorem2_3_memLp {ι : Type*} [Finite ι] {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {T : ι → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3}
    (hgrid : IsSimplicialGrid Ω T) {m k : ℕ} (hm : 1 ≤ m) (hk : 8 * m + 1 ≤ k)
    {v : EuclideanSpace ℝ (Fin 3) → ℝ} (hv : v ∈ feSpace3D Ω T m k hm hk) :
    MeasureTheory.MemLp v 2 (MeasureTheory.volume.restrict Ω) :=
  theorem2_3_memLp_of_isBounded hgrid hgrid.isBounded_of_finite hm hk hv

end Theorem23Conformity

/-! ### 3. Non-Polynomial Witness on `witnessTet` -/

section NonPolyWitness3D

private lemma witnessTet_true_points_zero : (witnessTet true).points 0 = 0 :=
  witnessTet_points_zero true
private lemma witnessTet_true_points_one :
    (witnessTet true).points 1 = EuclideanSpace.single 0 (1 : ℝ) :=
  witnessTet_points_one true
private lemma witnessTet_true_points_two :
    (witnessTet true).points 2 = EuclideanSpace.single 1 (1 : ℝ) :=
  witnessTet_points_two true
private lemma witnessTet_true_points_three :
    (witnessTet true).points 3 = EuclideanSpace.single 2 (1 : ℝ) := by
  simpa using witnessTet_points_three true
private lemma witnessTet_false_points_zero : (witnessTet false).points 0 = 0 :=
  witnessTet_points_zero false
private lemma witnessTet_false_points_one :
    (witnessTet false).points 1 = EuclideanSpace.single 0 (1 : ℝ) :=
  witnessTet_points_one false
private lemma witnessTet_false_points_two :
    (witnessTet false).points 2 = EuclideanSpace.single 1 (1 : ℝ) :=
  witnessTet_points_two false
private lemma witnessTet_false_points_three :
    (witnessTet false).points 3 = EuclideanSpace.single 2 (-1 : ℝ) := by
  simpa using witnessTet_points_three false

private lemma witnessTet_points_coord2 (b : Bool) (v : Fin 4) :
    ((witnessTet b).points v) 2 = if v = 3 then (if b then 1 else -1) else 0 := by
  cases b <;> fin_cases v <;> simp [witnessTet_true_points_zero, witnessTet_true_points_one,
    witnessTet_true_points_two, witnessTet_true_points_three, witnessTet_false_points_zero,
    witnessTet_false_points_one, witnessTet_false_points_two, witnessTet_false_points_three,
    EuclideanSpace.single]

private lemma witnessTet_coord2_zero_of_shared {b₁ b₂ : Bool} (hne : b₁ ≠ b₂)
    {v₁ v₂ : Fin 4} (hpt : (witnessTet b₁).points v₁ = (witnessTet b₂).points v₂) :
    ((witnessTet b₁).points v₁) 2 = 0 := by
  have hc := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 2) hpt
  rw [witnessTet_points_coord2 b₁ v₁, witnessTet_points_coord2 b₂ v₂] at hc
  rw [witnessTet_points_coord2 b₁ v₁]
  by_cases hv₁ : v₁ = 3
  · subst hv₁
    exfalso
    cases b₁ <;> cases b₂
    · exact absurd rfl hne
    · (by_cases hv₂ : v₂ = 3 <;> simp [hv₂] at hc); norm_num at hc
    · (by_cases hv₂ : v₂ = 3 <;> simp [hv₂] at hc); norm_num at hc
    · exact absurd rfl hne
  · simp [hv₁]

private lemma baryPoint_face_coord2_zero {K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3}
    {m' : ℕ} {I : Finset (Fin 4)} (hI : I.card = m' + 1)
    (hzero : ∀ v ∈ I, (K.points v) 2 = 0) {w : Fin (m' + 1) → ℝ}
    (hw : ∑ j : Fin (m' + 1), w j = 1) : (baryPoint (K.face hI) w) 2 = 0 := by
  rw [baryPoint_eq_sum_smul (K.face hI) w hw, WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Affine.Simplex.face_points,
    hzero _ (Finset.orderEmbOfFin_mem I hI j), mul_zero]

private lemma witnessCoord2Pow_mem_polyFunSubmodule {d k : ℕ} (hd : d ≤ k) :
    (fun x : EuclideanSpace ℝ (Fin 3) ↦ (x 2) ^ d) ∈
      Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 3)) k := by
  refine Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨(MvPolynomial.X 2) ^ d, ?_, fun x ↦ ?_⟩
  · rw [MvPolynomial.mem_restrictTotalDegree]
    have hX : (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_X (2 : Fin 3)).le
    exact (MvPolynomial.totalDegree_pow _ _).trans
      ((Nat.mul_le_mul_left d hX).trans (by omega))
  · simp

private lemma witnessCoord2Pow_dirJet_eq_zero {d : ℕ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x 2 = 0) {vs : List (EuclideanSpace ℝ (Fin 3))} (hlen : vs.length < d) :
    smoothDirJetLM x vs (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y 2) ^ d) = 0 := by
  have hf_cd : ContDiff ℝ (∞ : ℕ∞ω) (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y 2) ^ d) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff).pow d
  rw [smoothDirJetLM_apply_of_contDiff x vs hf_cd]
  let ell : EuclideanSpace ℝ (Fin 3) →ᴬ[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).toContinuousAffineMap
  have heq : (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y 2) ^ d) = fun y ↦ (ell y) ^ d * 1 := by
    ext y; simp [ell]
  have hfd : iteratedFDeriv ℝ vs.length (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y 2) ^ d) x = 0 := by
    rw [heq]
    exact iteratedFDeriv_pow_mul_eq_zero_of_eq_zero ell hx hlen contDiff_const.contDiffAt
  rw [← (List.ext_getElem (by simp) fun _ _ _ ↦ by simp :
      List.ofFn (fun t : Fin vs.length ↦ vs[t]) = vs),
    TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv
      (hf_cd.of_le (WithTop.coe_le_coe.mpr le_top)) _ x, hfd]
  rfl

/-- Local polynomial family on `witnessTet`: `(x 2) ^ (4m + 1)` on `true` and `0` on `false`. -/
@[nolint defsWithUnderscore]
noncomputable def witnessFePoly3D (m k : ℕ) (hk : 8 * m + 1 ≤ k) :
    Bool → Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 3)) k
  | true => ⟨fun x ↦ (x 2) ^ (4 * m + 1), witnessCoord2Pow_mem_polyFunSubmodule (by omega)⟩
  | false => 0

@[simp] theorem witnessFePoly3D_false {m k : ℕ} (hk : 8 * m + 1 ≤ k) :
    witnessFePoly3D m k hk false = 0 := by
  unfold witnessFePoly3D; rfl

@[simp] theorem witnessFePoly3D_true_apply {m k : ℕ} (hk : 8 * m + 1 ≤ k)
    (x : EuclideanSpace ℝ (Fin 3)) :
    (witnessFePoly3D m k hk true).1 x = (x 2) ^ (4 * m + 1) := by
  unfold witnessFePoly3D; rfl

theorem witnessFePoly3D_false_apply {m k : ℕ} (hk : 8 * m + 1 ≤ k)
    (x : EuclideanSpace ℝ (Fin 3)) :
    (witnessFePoly3D m k hk false).1 x = 0 := by
  rw [witnessFePoly3D_false]; rfl

/-- `witnessFePoly3D m k hk` satisfies `IsDofCompatible3D witnessTet m k`. -/
theorem isDofCompatible3D_witnessFePoly3D {m k : ℕ} (hk : 8 * m + 1 ≤ k) :
    IsDofCompatible3D witnessTet m k (witnessFePoly3D m k hk) := by
  have hvan_b : ∀ (b₁ b₂ : Bool), b₁ ≠ b₂ →
      ∀ {x : EuclideanSpace ℝ (Fin 3)} {vs : List (EuclideanSpace ℝ (Fin 3))},
        x 2 = 0 → vs.length < 4 * m + 1 →
        smoothDirJetLM x vs (witnessFePoly3D m k hk b₁).1 = 0 := by
    intro b₁ _ _ x vs hx hlen
    cases b₁
    · rw [witnessFePoly3D_false, Submodule.coe_zero, map_zero]
    · exact witnessCoord2Pow_dirJet_eq_zero hx hlen
  refine ⟨fun b₁ b₂ v₁ v₂ hpt α ↦ ?_, fun b₁ b₂ e₁ e₂ hpts j' β a₁ a₂ ha ↦ ?_,
    fun b₁ b₂ F₁ F₂ hpts i a₁ a₂ ha ↦ ?_⟩
  · by_cases heq : b₁ = b₂
    · subst heq
      rw [(witnessTet b₁).independent.injective hpt]
    · have hc1 : ((witnessTet b₁).points v₁) 2 = 0 :=
        witnessTet_coord2_zero_of_shared heq hpt
      have hc2 : ((witnessTet b₂).points v₂) 2 = 0 :=
        witnessTet_coord2_zero_of_shared (Ne.symm heq) hpt.symm
      rw [dof3DLM_vertex, dof3DLM_vertex,
        hvan_b b₁ b₂ heq hc1 (by rw [length_axisDirList]; exact α.2),
        hvan_b b₂ b₁ (Ne.symm heq) hc2 (by rw [length_axisDirList]; exact α.2)]
  · by_cases heq : b₁ = b₂
    · subst heq
      rw [dof3DLM_edge_eq_of_shared hpts j' β ha]
    · have hz₁ : ∀ v ∈ e₁.1, ((witnessTet b₁).points v) 2 = 0 := fun v hv ↦ by
        obtain ⟨w, _, hw⟩ := (hpts ▸ ⟨v, hv, rfl⟩ :
          (witnessTet b₁).points v ∈ (witnessTet b₂).points '' (e₂.1 : Set (Fin 4)))
        exact witnessTet_coord2_zero_of_shared heq hw.symm
      have hz₂ : ∀ v ∈ e₂.1, ((witnessTet b₂).points v) 2 = 0 := fun v hv ↦ by
        obtain ⟨w, _, hw⟩ := (hpts.symm ▸ ⟨v, hv, rfl⟩ :
          (witnessTet b₂).points v ∈ (witnessTet b₁).points '' (e₁.1 : Set (Fin 4)))
        exact witnessTet_coord2_zero_of_shared (Ne.symm heq) hw.symm
      have hc1 := baryPoint_face_coord2_zero e₁.2 hz₁ (sum_edgeInteriorWeights a₁)
      have hc2 := baryPoint_face_coord2_zero e₂.2 hz₂ (sum_edgeInteriorWeights a₂)
      have hlen : (axisDirList (subsimplexNormalBasis 3 2
          ((witnessTet b₁).points '' (e₁.1 : Set (Fin 4)))) β.1).length < 4 * m + 1 := by
        rw [length_axisDirList, β.2]; omega
      have hlen2 : (axisDirList (subsimplexNormalBasis 3 2
          ((witnessTet b₂).points '' (e₂.1 : Set (Fin 4)))) β.1).length < 4 * m + 1 := by
        rw [length_axisDirList, β.2]; omega
      rw [dof3DLM_edge, dof3DLM_edge, hvan_b b₁ b₂ heq hc1 hlen,
        hvan_b b₂ b₁ (Ne.symm heq) hc2 hlen2]
  · by_cases heq : b₁ = b₂
    · subst heq
      have hcd : 2 * (i.1 - 1) ≤ (k - 6 * m - 3 + 2 * i.1) + 1 := by
        have := i.isLt; omega
      have hpt : baryPoint ((witnessTet b₁).face F₁.2)
          (truncWeights2D (k - 6 * m - 3 + 2 * i.1) (i.1 - 1) a₁.1) =
          baryPoint ((witnessTet b₁).face F₂.2)
            (truncWeights2D (k - 6 * m - 3 + 2 * i.1) (i.1 - 1) a₂.1) := by
        rw [ha]
        exact baryPoint_face_sharedFacePerm F₁.2 F₂.2 hpts _ (truncWeights2D_perm _ _)
          (sum_truncWeights2D hcd a₂)
      rw [dof3DLM_face, dof3DLM_face, hpts, hpt]
    · have hz₁ : ∀ v ∈ F₁.1, ((witnessTet b₁).points v) 2 = 0 := fun v hv ↦ by
        obtain ⟨w, _, hw⟩ := (hpts ▸ ⟨v, hv, rfl⟩ :
          (witnessTet b₁).points v ∈ (witnessTet b₂).points '' (F₂.1 : Set (Fin 4)))
        exact witnessTet_coord2_zero_of_shared heq hw.symm
      have hz₂ : ∀ v ∈ F₂.1, ((witnessTet b₂).points v) 2 = 0 := fun v hv ↦ by
        obtain ⟨w, _, hw⟩ := (hpts.symm ▸ ⟨v, hv, rfl⟩ :
          (witnessTet b₂).points v ∈ (witnessTet b₁).points '' (F₁.1 : Set (Fin 4)))
        exact witnessTet_coord2_zero_of_shared (Ne.symm heq) hw.symm
      have hcd : 2 * (i.1 - 1) ≤ (k - 6 * m - 3 + 2 * i.1) + 1 := by
        have := i.isLt; omega
      have hc1 := baryPoint_face_coord2_zero F₁.2 hz₁ (sum_truncWeights2D hcd a₁)
      have hc2 := baryPoint_face_coord2_zero F₂.2 hz₂ (sum_truncWeights2D hcd a₂)
      have hlen : (List.replicate i.1 (subsimplexNormalBasis 3 1
          ((witnessTet b₁).points '' (F₁.1 : Set (Fin 4))) 0)).length < 4 * m + 1 := by
        rw [List.length_replicate]; have := i.isLt; omega
      have hlen2 : (List.replicate i.1 (subsimplexNormalBasis 3 1
          ((witnessTet b₂).points '' (F₂.1 : Set (Fin 4))) 0)).length < 4 * m + 1 := by
        rw [List.length_replicate]; have := i.isLt; omega
      rw [dof3DLM_face, dof3DLM_face, hvan_b b₁ b₂ heq hc1 hlen,
        hvan_b b₂ b₁ (Ne.symm heq) hc2 hlen2]

/-- Canonical glued global piecewise-polynomial spline on `witnessTet`. -/
@[nolint defsWithUnderscore]
noncomputable def witnessFeFun3D (m k : ℕ) (hk : 8 * m + 1 ≤ k) :
    EuclideanSpace ℝ (Fin 3) → ℝ :=
  gluedGridFun witnessTet fun b ↦ (witnessFePoly3D m k hk b).1

theorem witnessFeFun3D_def (m k : ℕ) (hk : 8 * m + 1 ≤ k) :
    witnessFeFun3D m k hk = gluedGridFun witnessTet fun b ↦ (witnessFePoly3D m k hk b).1 := by
  unfold witnessFeFun3D; rfl

private lemma mem_witnessTet_closedInterior_of_coords {b : Bool} {y : EuclideanSpace ℝ (Fin 3)}
    (h0 : 0 ≤ y 0) (h1 : 0 ≤ y 1) (h2 : if b then 0 ≤ y 2 else y 2 ≤ 0)
    (hs : y 0 + y 1 + (if b then y 2 else -y 2) ≤ 1) : y ∈ (witnessTet b).closedInterior := by
  let z : ℝ := if b then y 2 else -y 2
  let w : Fin 4 → ℝ := ![1 - y 0 - y 1 - z, y 0, y 1, z]
  have hz : 0 ≤ z := by cases b <;> simp [z] at h2 ⊢ <;> linarith
  have hzs : y 0 + y 1 + z ≤ 1 := by cases b <;> simp [z] at hs ⊢ <;> linarith
  have hw1 : ∑ i : Fin 4, w i = 1 := by simp [w, Fin.sum_univ_four]; ring
  refine ⟨w, hw1, fun i ↦ by fin_cases i <;> simp [w] <;> constructor <;> linarith, ?_⟩
  rw [Finset.univ.affineCombination_eq_linear_combination (w := w) _ hw1]; ext i
  cases b
  · fin_cases i <;> simp [w, z, Fin.sum_univ_four, witnessTet_false_points_zero,
      witnessTet_false_points_one, witnessTet_false_points_two, witnessTet_false_points_three,
      EuclideanSpace.single]
  · fin_cases i <;> simp [w, z, Fin.sum_univ_four, witnessTet_true_points_zero,
      witnessTet_true_points_one, witnessTet_true_points_two, witnessTet_true_points_three,
      EuclideanSpace.single]

private lemma witnessTet_ball_subset_closedInterior (b : Bool) :
    let x₀ : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 ![1 / 8, 1 / 8, if b then 1 / 8 else -(1 / 8)]
    Metric.ball x₀ (1 / 16) ⊆ (witnessTet b).closedInterior := by
  intro x₀ y hy
  have hd : ∀ i : Fin 3, |y i - x₀ i| < 1 / 16 := fun i ↦
    (PiLp.norm_apply_le (y - x₀) i).trans_lt (by rwa [Metric.mem_ball, dist_eq_norm] at hy)
  obtain ⟨_, _⟩ := abs_lt.mp (by simpa [x₀] using hd 0)
  obtain ⟨_, _⟩ := abs_lt.mp (by simpa [x₀] using hd 1)
  cases b
  · obtain ⟨_, _⟩ := abs_lt.mp (by simpa [x₀] using hd 2)
    exact mem_witnessTet_closedInterior_of_coords (by linarith) (by linarith)
      (by simp; linarith) (by simp; linarith)
  · obtain ⟨_, _⟩ := abs_lt.mp (by simpa [x₀] using hd 2)
    exact mem_witnessTet_closedInterior_of_coords (by linarith) (by linarith)
      (by simp; linarith) (by simp; linarith)

/-- `witnessFeFun3D` lies in `feSpace3D _ witnessTet m k hm hk` and agrees with
`witnessFePoly3D` on each tetrahedron. -/
theorem witnessFeFun3D_mem_feSpace3D {m k : ℕ} (hm : 1 ≤ m) (hk : 8 * m + 1 ≤ k) :
    (∀ (b : Bool) (x : EuclideanSpace ℝ (Fin 3)),
      x ∈ (witnessTet b).closedInterior →
        witnessFeFun3D m k hk x = (witnessFePoly3D m k hk b).1 x) ∧
    witnessFeFun3D m k hk ∈
      feSpace3D (interior ((witnessTet true).closedInterior ∪ (witnessTet false).closedInterior))
        witnessTet m k hm hk :=
  gluedGridFun_mem_feSpace3D witnessTet_isSimplicialGrid hm hk
    (isDofCompatible3D_witnessFePoly3D hk)

/-- **Non-polynomial finite-element witness**: on `witnessTet`, `witnessFeFun3D m k hk` belongs
to `feSpace3D`, `C^m(Ω)`, and `L^2(Ω)`, is nonzero on `Ω`, and agrees on `Ω` with no global
polynomial. -/
theorem exists_nonpoly_mem_feSpace3D {m k : ℕ} (hm : 1 ≤ m) (hk : 8 * m + 1 ≤ k) :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 3)))
      (T : Bool → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
      (v : EuclideanSpace ℝ (Fin 3) → ℝ),
      IsSimplicialGrid Ω T ∧ Ω.Nonempty ∧
        v ∈ feSpace3D Ω T m k hm hk ∧
        ContDiffOn ℝ (m : ℕ∞ω) v Ω ∧
        MeasureTheory.MemLp v 2 (MeasureTheory.volume.restrict Ω) ∧
        (∃ x ∈ Ω, v x ≠ 0) ∧
        ¬ ∃ (d : ℕ), ∃ q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 3)) d,
          ∀ x ∈ Ω, v x = q x := by
  let Ω := interior ((witnessTet true).closedInterior ∪ (witnessTet false).closedInterior)
  let v := witnessFeFun3D m k hk
  obtain ⟨hv_eq, hv_mem⟩ := witnessFeFun3D_mem_feSpace3D hm hk
  let x_pos : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(1 : ℝ) / 8, 1 / 8, 1 / 8]
  let x_neg : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(1 : ℝ) / 8, 1 / 8, -(1 / 8)]
  have hball_pos : Metric.ball x_pos (1 / 16) ⊆ Ω :=
    interior_maximal ((witnessTet_ball_subset_closedInterior true).trans Set.subset_union_left)
      Metric.isOpen_ball
  have hball_neg : Metric.ball x_neg (1 / 16) ⊆ Ω :=
    interior_maximal ((witnessTet_ball_subset_closedInterior false).trans Set.subset_union_right)
      Metric.isOpen_ball
  have hx_pos_tet : x_pos ∈ (witnessTet true).closedInterior :=
    witnessTet_ball_subset_closedInterior true (Metric.mem_ball_self (by norm_num))
  have hx_pos_Ω : x_pos ∈ Ω := hball_pos (Metric.mem_ball_self (by norm_num))
  have hv_pos : v x_pos ≠ 0 := by
    dsimp only [v]
    rw [hv_eq true x_pos hx_pos_tet, witnessFePoly3D_true_apply]
    have hx2 : x_pos 2 = (1 : ℝ) / 8 := rfl
    rw [hx2]; positivity
  refine ⟨Ω, witnessTet, v, witnessTet_isSimplicialGrid, ⟨x_pos, hx_pos_Ω⟩, hv_mem,
    theorem2_3_contDiffOn witnessTet_isSimplicialGrid hm hk hv_mem,
    theorem2_3_memLp witnessTet_isSimplicialGrid hm hk hv_mem, ⟨x_pos, hx_pos_Ω, hv_pos⟩, ?_⟩
  rintro ⟨d, q, hq_mem, hq_eq⟩
  have hq_zero : q = 0 := FiniteElement.polyFunSubmodule_eq_zero_of_eqOn_zero
    ⟨x_neg, mem_interior_iff_mem_nhds.mpr
      (Metric.ball_mem_nhds x_neg (by norm_num : (0 : ℝ) < 1 / 16))⟩
    hq_mem fun y hy ↦ by
      rw [← hq_eq y (hball_neg hy)]
      dsimp only [v]
      rw [hv_eq false y (witnessTet_ball_subset_closedInterior false hy),
        witnessFePoly3D_false_apply]
  have hcontr := hq_eq x_pos hx_pos_Ω
  rw [hq_zero, Pi.zero_apply] at hcontr
  exact hv_pos hcontr

end NonPolyWitness3D

end Papers.arxiv_2202_05837

end
