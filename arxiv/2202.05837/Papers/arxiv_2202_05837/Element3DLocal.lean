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

public import Papers.arxiv_2202_05837.TruncatedLattice3D
public import Papers.arxiv_2202_05837.EuclideanSubsimplex

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 2D Lemma 2.1, 3D $C^m$-$P_k^{(3)}$ Degrees of Freedom, Bubble Factorization, and Unisolvency

Formalizes Section 1--2 local finite-element unisolvency for `main.tex` under standard Lean
axioms: 2D $C^r$-$P_k^{(2)}$ unisolvency (`isUnisolvent_dof2D`), Lemma 2.1 (`(2.1)`--`(2.3)`
restricted to a face, `lemma2_1_isUnisolvent_face2D`, `lemma2_1_face2D_vanish`), 3D
$C^m$-$P_k^{(3)}$ DOFs (`(2.1)`--`(2.4)`) and exact counts, single-facet and full bubble
factorization (`(2.7)`), and Theorem 2.1 of `main.tex` (named `theorem2_2_isUnisolvent_3D` here)
with dual nodal basis `nodalBasis3D`.

## Formalization Notes
See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2202_05837

open Filter Function Metric Set
open scoped ContDiff Topology

/-! ### 1. Smooth Directional Jet Linear Functionals -/

/-- Linear projection from `E → ℝ` onto `SmoothFun E`, acting as the identity on smooth
functions. -/
@[nolint defsWithUnderscore]
noncomputable def smoothFunProjLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (E → ℝ) →ₗ[ℝ] SmoothFun E :=
  let hcomp := (smoothFunSubmodule E).exists_isCompl
  (smoothFunSubmodule E).projectionOnto hcomp.choose hcomp.choose_spec

theorem smoothFunProjLM_apply_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : f ∈ smoothFunSubmodule E) :
    (smoothFunProjLM E f : E → ℝ) = f :=
  congrArg Subtype.val ((smoothFunSubmodule E).projectionOnto_apply_left
    (smoothFunSubmodule E).exists_isCompl.choose_spec ⟨f, hf⟩)

/-- Linear functional `(E → ℝ) →ₗ[ℝ] ℝ` extending `dirJetLM x vs` from `SmoothFun E` to `E → ℝ`
(matching `LinearMap.proj x` when `vs = []`). -/
@[nolint defsWithUnderscore]
noncomputable def smoothDirJetLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (vs : List E) : (E → ℝ) →ₗ[ℝ] ℝ :=
  if vs = [] then LinearMap.proj x else (dirJetLM x vs).comp (smoothFunProjLM E)

theorem smoothDirJetLM_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (vs : List E) :
    smoothDirJetLM x vs =
      if vs = [] then LinearMap.proj x else (dirJetLM x vs).comp (smoothFunProjLM E) := by rfl

@[simp, grind =] theorem smoothDirJetLM_nil {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (f : E → ℝ) : smoothDirJetLM x [] f = f x := by
  rw [smoothDirJetLM_def]; simp

@[simp, grind =] theorem smoothDirJetLM_apply_of_contDiff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (x : E) (vs : List E) {f : E → ℝ} (hf : ContDiff ℝ (∞ : ℕ∞ω) f) :
    smoothDirJetLM x vs f = TauCeti.iteratedFDerivAlong ℝ vs f x := by
  rw [smoothDirJetLM_def]; split_ifs with hnil
  · subst hnil; simp [TauCeti.iteratedFDerivAlong_nil]
  · rw [LinearMap.comp_apply, dirJetLM_apply]
    exact congrFun (congrArg (TauCeti.iteratedFDerivAlong ℝ vs)
      (smoothFunProjLM_apply_mem (mem_smoothFunSubmodule_iff.mpr hf))) x

@[simp] theorem smoothDirJetLM_apply_poly {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {k : ℕ} (x : E) (vs : List E) (p : Module.polyFunSubmodule E k) :
    smoothDirJetLM x vs p.1 = polyDirJetLM k x vs p := by
  rw [smoothDirJetLM_apply_of_contDiff x vs (contDiff_of_mem_polyFunSubmodule p.2 ∞),
    polyDirJetLM_apply]

theorem smoothDirJetLM_apply_mem_poly {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ} (x : E) (vs : List E)
    {p : E → ℝ} (hp : p ∈ Module.polyFunSubmodule E k) :
    smoothDirJetLM x vs p = TauCeti.iteratedFDerivAlong ℝ vs p x :=
  smoothDirJetLM_apply_of_contDiff x vs (contDiff_of_mem_polyFunSubmodule hp ∞)

private lemma card_subFinset_eq_choose (d m' : ℕ) :
    Fintype.card {s : Finset (Fin (d + 1)) // s.card = m'} = (d + 1).choose m' := by
  let S := (Finset.univ : Finset (Fin (d + 1))).powersetCard m'
  have heq : Fintype.card {s : Finset (Fin (d + 1)) // s.card = m'} = Fintype.card S :=
    Fintype.card_congr
      { toFun := fun ⟨s, h⟩ ↦ ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, h⟩⟩
        invFun := fun ⟨s, h⟩ ↦ ⟨s, (Finset.mem_powersetCard.mp h).2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [heq, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-! ### 2. 2D $C^r$-$P_k^{(2)}$ DOFs, Counting, Unisolvency, and Lemma 2.1 -/

section Element2D

/-- Degree-of-freedom index type for 2D $C^r$-$P_k^{(2)}$ finite elements. -/
inductive DofIdx2D (r k : ℕ) : Type
  | vertex : Fin 3 → VertexJetMulti 2 (2 * r + 1) → DofIdx2D r k
  | edge : SimplexEdge 2 → (j' : Fin (r + 1)) →
      EdgeInteriorIdx (Int.toNat ((k : ℤ) - 4 * r - 1 + j'.1)) → DofIdx2D r k
  | tri : 3 * r + 3 ≤ k → TruncSet2D (k - 3 * r - 3) 0 → DofIdx2D r k

/-- Sum-type equivalence for `DofIdx2D r k`. -/
@[nolint defsWithUnderscore]
def dofIdx2DEquiv (r k : ℕ) : DofIdx2D r k ≃
    (Fin 3 × VertexJetMulti 2 (2 * r + 1)) ⊕
    (Σ (_e : SimplexEdge 2) (j' : Fin (r + 1)),
      EdgeInteriorIdx (Int.toNat ((k : ℤ) - 4 * r - 1 + j'.1))) ⊕
    {_b : TruncSet2D (k - 3 * r - 3) 0 // 3 * r + 3 ≤ k} where
  toFun
    | .vertex v α => Sum.inl (v, α)
    | .edge e j' a => Sum.inr (Sum.inl ⟨e, j', a⟩)
    | .tri h b => Sum.inr (Sum.inr ⟨b, h⟩)
  invFun
    | Sum.inl (v, α) => .vertex v α
    | Sum.inr (Sum.inl ⟨e, j', a⟩) => .edge e j' a
    | Sum.inr (Sum.inr ⟨b, h⟩) => .tri h b
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ <;> rfl

@[nolint defsWithUnderscore]
instance instFintypeDofIdx2D (r k : ℕ) : Fintype (DofIdx2D r k) :=
  Fintype.ofEquiv _ (dofIdx2DEquiv r k).symm

/-- Canonical point in `EuclideanSpace ℝ (Fin 2)` attached to a 2D DOF index. -/
@[nolint defsWithUnderscore]
noncomputable def dof2DPoint (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2) (r k : ℕ) :
    DofIdx2D r k → EuclideanSpace ℝ (Fin 2)
  | .vertex v _ => T.points v
  | .edge e j' a => baryPoint (T.face e.2)
      (edgeInteriorWeights (Int.toNat ((k : ℤ) - 4 * r - 1 + j'.1)) a.1)
  | .tri _ b => baryPoint T (truncWeights2D (k - 3 * r - 3) 0 b.1)

/-- Canonical directional derivative list attached to a 2D DOF index. -/
@[nolint defsWithUnderscore]
noncomputable def dof2DDirs (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2) (r k : ℕ) :
    DofIdx2D r k → List (EuclideanSpace ℝ (Fin 2))
  | .vertex _ α => axisDirList (EuclideanSpace.basisFun (Fin 2) ℝ) α.1
  | .edge e j' _ =>
      List.replicate j'.1 (subsimplexNormalBasis 2 1 (T.points '' (e.1 : Set (Fin 3))) 0)
  | .tri _ _ => []

/-- 2D $C^r$-$P_k^{(2)}$ degree-of-freedom linear functional family. -/
@[nolint defsWithUnderscore]
noncomputable def dof2DLM (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2) (r k : ℕ) :
    DofIdx2D r k → ((EuclideanSpace ℝ (Fin 2) → ℝ) →ₗ[ℝ] ℝ) :=
  fun idx ↦ smoothDirJetLM (dof2DPoint T r k idx) (dof2DDirs T r k idx)

theorem dof2DLM_def (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2) (r k : ℕ)
    (idx : DofIdx2D r k) :
    dof2DLM T r k idx = smoothDirJetLM (dof2DPoint T r k idx) (dof2DDirs T r k idx) := by rfl

@[simp, grind =] theorem dof2DLM_vertex
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2) (r k : ℕ)
    (v : Fin 3) (α : VertexJetMulti 2 (2 * r + 1)) :
    dof2DLM T r k (.vertex v α) =
      smoothDirJetLM (T.points v) (axisDirList (EuclideanSpace.basisFun (Fin 2) ℝ) α.1) := by rfl

@[simp, grind =] theorem dof2DLM_edge
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2) (r k : ℕ)
    (e : SimplexEdge 2) (j' : Fin (r + 1))
    (a : EdgeInteriorIdx (Int.toNat ((k : ℤ) - 4 * r - 1 + j'.1))) :
    dof2DLM T r k (.edge e j' a) = smoothDirJetLM
      (baryPoint (T.face e.2)
        (edgeInteriorWeights (Int.toNat ((k : ℤ) - 4 * r - 1 + j'.1)) a.1))
      (List.replicate j'.1 (subsimplexNormalBasis 2 1 (T.points '' (e.1 : Set (Fin 3))) 0)) := by
  rfl

@[simp, grind =] theorem dof2DLM_tri
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2) (r k : ℕ)
    (hk3 : 3 * r + 3 ≤ k) (b : TruncSet2D (k - 3 * r - 3) 0) :
    dof2DLM T r k (.tri hk3 b) =
      smoothDirJetLM (baryPoint T (truncWeights2D (k - 3 * r - 3) 0 b.1)) [] := by rfl

theorem card_dofIdx2D_eq_dof2Total {r k : ℕ} (hk : 4 * r + 1 ≤ k) :
    Fintype.card (DofIdx2D r k) = dof2Total r k := by
  rw [Fintype.card_congr (dofIdx2DEquiv r k), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_fin, card_vertexJetMulti]
  have hv : 3 * dimPoly 2 (((2 * r + 1 : ℕ) : ℤ) - 1) = 3 * dof2Vertex r := by
    rw [show ((2 * r + 1 : ℕ) : ℤ) - 1 = (2 * r : ℤ) by push_cast; ring, dof2Vertex_def]
  have he : Fintype.card (Σ (_e : SimplexEdge 2) (j' : Fin (r + 1)),
      EdgeInteriorIdx (Int.toNat ((k : ℤ) - 4 * r - 1 + j'.1))) = 3 * dof2Edge r k := by
    rw [Fintype.card_sigma]
    have hconst : ∀ _e : SimplexEdge 2, Fintype.card (Σ j' : Fin (r + 1),
        EdgeInteriorIdx (Int.toNat ((k : ℤ) - 4 * r - 1 + j'.1))) = dof2Edge r k := fun _ ↦ by
      rw [Fintype.card_sigma]; simp_rw [card_edgeInteriorIdx]
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ Int.toNat ((k : ℤ) - 4 * r - 1 + i)) (r + 1),
        dof2Edge_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have := dimPoly_one_eq (d := (k : ℤ) - 4 * r - 2 + i) (by omega); omega
    rw [Finset.sum_congr rfl fun e _ ↦ hconst e, Finset.sum_const, Finset.card_univ,
      card_subFinset_eq_choose 2 2, show (2 + 1 : ℕ).choose 2 = 3 by decide, smul_eq_mul]
  have ht : Fintype.card {_b : TruncSet2D (k - 3 * r - 3) 0 // 3 * r + 3 ≤ k} = dof2Tri r k := by
    by_cases h3 : 3 * r + 3 ≤ k
    · have hc : Fintype.card {_b : TruncSet2D (k - 3 * r - 3) 0 // 3 * r + 3 ≤ k} =
          Fintype.card (TruncSet2D (k - 3 * r - 3) 0) :=
        Fintype.card_congr
          { toFun := Subtype.val, invFun := fun b ↦ ⟨b, h3⟩,
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      have hsub := card_truncSet2D_add_jetIdx (d := k - 3 * r - 3) (c := 0) (by omega)
      rw [show Fintype.card (SimplexJetIdx 2 (k - 3 * r - 3) 0 0) = 0 by
        rw [card_simplexJetIdx]; simp, add_zero] at hsub
      rw [hc, hsub, dof2Tri_def]
      congr 1; omega
    · have : IsEmpty {_b : TruncSet2D (k - 3 * r - 3) 0 // 3 * r + 3 ≤ k} := ⟨fun b ↦ h3 b.2⟩
      rw [Fintype.card_eq_zero, dof2Tri_def, dimPoly_of_neg (by omega)]
  rw [hv, he, ht, ← add_assoc, dof2Total_def]

theorem card_dofIdx2D_eq_dimPoly {r k : ℕ} (hk : 4 * r + 1 ≤ k) :
    Fintype.card (DofIdx2D r k) = dimPoly 2 k :=
  (card_dofIdx2D_eq_dof2Total hk).trans (dof2Total_eq_dimPoly hk)

private lemma axisDirList_fin_one_bary {E : Type*} (v : Fin 1 → E) (j : ℕ)
    (β : SimplexBaryIndex 0 j) : axisDirList v β.1 = List.replicate j (v 0) :=
  axisDirList_fin_one v j β.1 β.2

private lemma truncWeights2D_congr {d₁ d₂ c₁ c₂ : ℕ} (hd : d₁ = d₂) (hc : c₁ = c₂)
    (b : Fin 3 → ℕ) : truncWeights2D d₁ c₁ b = truncWeights2D d₂ c₂ b := by subst hd hc; rfl

private lemma edgeInteriorWeights_congr2D {N₁ N₂ : ℕ} (h : N₁ = N₂) (a : Fin 2 → ℕ) :
    edgeInteriorWeights N₁ a = edgeInteriorWeights N₂ a := by subst h; rfl

/-- **2D $C^r$-$P_k^{(2)}$ unisolvency** ($k \ge 4r + 1$, Bramble--Zlámal / Ženíšek). -/
theorem isUnisolvent_dof2D (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)
    {r k : ℕ} (hk : 4 * r + 1 ≤ k) :
    (Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) k).IsUnisolvent (dof2DLM T r k) := by
  have hdim : Module.finrank ℝ (Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) k) =
      Fintype.card (DofIdx2D r k) := by
    rw [finrank_polyFunSubmodule_eq_dimPoly, card_dofIdx2D_eq_dimPoly hk]
  rw [Submodule.isUnisolvent_iff_forall_eq_zero _ hdim]
  intro p hp hzero
  let A := T.refAffineEquiv finrank_euclideanSpace_fin
  let p_std : Module.polyFunSubmodule (Fin 2 → ℝ) k :=
    ⟨fun y ↦ p (A y), comp_refAffineEquiv_mem_polyFunSubmodule T finrank_euclideanSpace_fin hp⟩
  have hp_ker : p_std ∈ LinearMap.ker (simplexJetLM 2 (by decide) k (2 * r + 1) (r + 1)) := by
    refine pullback_mem_ker_simplexJetLM_of_euclidean_jets (by decide) (by omega) (by omega) T
      (p := ⟨p, hp⟩) (fun v α ↦ ?_) (fun e j' β a ↦ ?_)
    · simpa only [dof2DLM_vertex, smoothDirJetLM_apply_mem_poly _ _ hp,
        polyDirJetLM_apply] using hzero (.vertex v α)
    · have hN : Int.toNat ((k : ℤ) - 2 * ↑(2 * r + 1) + 1 + j'.1) =
          Int.toNat ((k : ℤ) - 4 * r - 1 + j'.1) := congrArg Int.toNat (by push_cast; ring)
      let a' : EdgeInteriorIdx (Int.toNat ((k : ℤ) - 4 * r - 1 + j'.1)) :=
        ⟨a.1, hN ▸ a.2.1, a.2.2⟩
      have he := hzero (.edge e j' a')
      rw [edgeInteriorWeights_congr2D hN a.1]
      simp only [dof2DLM_edge, smoothDirJetLM_apply_mem_poly _ _ hp,
        polyDirJetLM_apply] at he ⊢
      rw [axisDirList_fin_one_bary _ j'.1 β]; exact he
  have hp_std0 : p_std = 0 := by
    by_cases hk3 : 3 * r + 3 ≤ k
    · have huni := isUnisolvent_ker2D_edge (d := k) (c := 2 * r + 1) (w := r + 1)
        (by omega) (by omega) (by omega) (by omega)
      refine (Submodule.isUnisolvent_iff_forall_eq_zero _ huni.finrank_eq).mp huni
        p_std hp_ker fun b ↦ ?_
      have hsub1 : k - 3 * (r + 1) = k - 3 * r - 3 := by omega
      have hsub2 : 2 * r + 1 - 2 * (r + 1) = 0 := by omega
      let b' : TruncSet2D (k - 3 * r - 3) 0 :=
        ⟨b.1, by rw [← hsub1]; exact b.2.1, fun _ ↦ by simp⟩
      have hsum_b := sum_truncWeights2D (d := k - 3 * r - 3) (c := 0) (by omega) b'
      change p (A (baryPoint (stdSimplex 2) _)) = 0
      rw [truncWeights2D_congr hsub1 hsub2 b.1,
        refAffineEquiv_baryPoint T finrank_euclideanSpace_fin hsum_b]
      simpa only [dof2DLM_tri, smoothDirJetLM_nil] using hzero (.tri hk3 b')
    · rw [ker_simplexJetLM_two_eq_bot_of_lt (d := k) (c := 2 * r + 1) (w := r + 1)
        (by omega) (by omega) (by omega)] at hp_ker
      exact hp_ker
  ext x; have hAx := congrFun (congrArg Subtype.val hp_std0) (A.symm x); simpa [p_std] using hAx

/-- **Lemma 2.1**: 2D $C^{2m}$-$P_k^{(2)}$ unisolvency ($1 \le m$,
$8m + 1 \le k$). -/
theorem lemma2_1_isUnisolvent_face2D (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)
    {m k : ℕ} (_hm : 1 ≤ m) (hk : 8 * m + 1 ≤ k) :
    (Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) k).IsUnisolvent (dof2DLM T (2 * m) k) :=
  isUnisolvent_dof2D T (by omega)

end Element2D

/-! ### 3. 3D $C^m$-$P_k^{(3)}$ DOFs (`(2.1)`--`(2.4)`) and Counts -/

section Element3DDefs

/-- 2-dimensional face-triangle subsets of a `d`-simplex (`3`-element subsets of `Fin (d + 1)`).
-/
@[nolint defsWithUnderscore]
abbrev SimplexFace2D (d : ℕ) : Type := {F : Finset (Fin (d + 1)) // F.card = 3}

theorem card_simplexFace2D (d : ℕ) : Fintype.card (SimplexFace2D d) = (d + 1).choose 3 :=
  card_subFinset_eq_choose d 3

/-- Degree-of-freedom index type for 3D $C^m$-$P_k^{(3)}$ finite elements
(`(2.1)`--`(2.4)`). -/
inductive DofIdx3D (m k : ℕ) : Type
  | vertex : Fin 4 → VertexJetMulti 3 (4 * m + 1) → DofIdx3D m k
  | edge : (e : SimplexEdge 3) → (j' : Fin (2 * m + 1)) →
      SimplexBaryIndex 1 j'.1 → EdgeInteriorIdx (Int.toNat ((k : ℤ) - 8 * m - 1 + j'.1)) →
      DofIdx3D m k
  | face : SimplexFace2D 3 → (i : Fin (m + 1)) →
      TruncSet2D (k - 6 * m - 3 + 2 * i.1) (i.1 - 1) → DofIdx3D m k
  | tet : TruncSet3D (k - 4 * m - 4) (m - 2) 0 → DofIdx3D m k

/-- Sum-type equivalence for `DofIdx3D m k`. -/
@[nolint defsWithUnderscore]
def dofIdx3DEquiv (m k : ℕ) : DofIdx3D m k ≃
    (Fin 4 × VertexJetMulti 3 (4 * m + 1)) ⊕
    (Σ (_e : SimplexEdge 3) (j' : Fin (2 * m + 1)),
      SimplexBaryIndex 1 j'.1 × EdgeInteriorIdx (Int.toNat ((k : ℤ) - 8 * m - 1 + j'.1))) ⊕
    (SimplexFace2D 3 × Σ (i : Fin (m + 1)),
      TruncSet2D (k - 6 * m - 3 + 2 * i.1) (i.1 - 1)) ⊕
    TruncSet3D (k - 4 * m - 4) (m - 2) 0 where
  toFun
    | .vertex v α => Sum.inl (v, α)
    | .edge e j' β a => Sum.inr (Sum.inl ⟨e, j', β, a⟩)
    | .face F i a => Sum.inr (Sum.inr (Sum.inl (F, ⟨i, a⟩)))
    | .tet b => Sum.inr (Sum.inr (Sum.inr b))
  invFun
    | Sum.inl (v, α) => .vertex v α
    | Sum.inr (Sum.inl ⟨e, j', β, a⟩) => .edge e j' β a
    | Sum.inr (Sum.inr (Sum.inl (F, ⟨i, a⟩))) => .face F i a
    | Sum.inr (Sum.inr (Sum.inr b)) => .tet b
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨_, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _⟩ | _ <;> rfl

@[nolint defsWithUnderscore]
instance instFintypeDofIdx3D (m k : ℕ) : Fintype (DofIdx3D m k) :=
  Fintype.ofEquiv _ (dofIdx3DEquiv m k).symm

/-- Canonical point in `EuclideanSpace ℝ (Fin 3)` attached to a 3D DOF index. -/
@[nolint defsWithUnderscore]
noncomputable def dof3DPoint (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (m k : ℕ) :
    DofIdx3D m k → EuclideanSpace ℝ (Fin 3)
  | .vertex v _ => K.points v
  | .edge e j' _ a => baryPoint (K.face e.2)
      (edgeInteriorWeights (Int.toNat ((k : ℤ) - 8 * m - 1 + j'.1)) a.1)
  | .face F i a =>
      baryPoint (K.face F.2) (truncWeights2D (k - 6 * m - 3 + 2 * i.1) (i.1 - 1) a.1)
  | .tet b => baryPoint K (truncWeights3D (k - 4 * m - 4) (m - 2) 0 b.1)

/-- Canonical directional derivative list attached to a 3D DOF index. -/
@[nolint defsWithUnderscore]
noncomputable def dof3DDirs (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (m k : ℕ) :
    DofIdx3D m k → List (EuclideanSpace ℝ (Fin 3))
  | .vertex _ α => axisDirList (EuclideanSpace.basisFun (Fin 3) ℝ) α.1
  | .edge e _ β _ =>
      axisDirList (subsimplexNormalBasis 3 2 (K.points '' (e.1 : Set (Fin 4)))) β.1
  | .face F i _ =>
      List.replicate i.1 (subsimplexNormalBasis 3 1 (K.points '' (F.1 : Set (Fin 4))) 0)
  | .tet _ => []

/-- 3D $C^m$-$P_k^{(3)}$ degree-of-freedom linear functional family. -/
@[nolint defsWithUnderscore]
noncomputable def dof3DLM (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (m k : ℕ) :
    DofIdx3D m k → ((EuclideanSpace ℝ (Fin 3) → ℝ) →ₗ[ℝ] ℝ) :=
  fun idx ↦ smoothDirJetLM (dof3DPoint K m k idx) (dof3DDirs K m k idx)

theorem dof3DLM_def (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (m k : ℕ)
    (idx : DofIdx3D m k) :
    dof3DLM K m k idx = smoothDirJetLM (dof3DPoint K m k idx) (dof3DDirs K m k idx) := by rfl

@[simp, grind =] theorem dof3DLM_vertex
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (m k : ℕ)
    (v : Fin 4) (α : VertexJetMulti 3 (4 * m + 1)) :
    dof3DLM K m k (.vertex v α) =
      smoothDirJetLM (K.points v) (axisDirList (EuclideanSpace.basisFun (Fin 3) ℝ) α.1) := by rfl

@[simp, grind =] theorem dof3DLM_edge
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (m k : ℕ)
    (e : SimplexEdge 3) (j' : Fin (2 * m + 1)) (β : SimplexBaryIndex 1 j'.1)
    (a : EdgeInteriorIdx (Int.toNat ((k : ℤ) - 8 * m - 1 + j'.1))) :
    dof3DLM K m k (.edge e j' β a) =
      smoothDirJetLM
        (baryPoint (K.face e.2)
          (edgeInteriorWeights (Int.toNat ((k : ℤ) - 8 * m - 1 + j'.1)) a.1))
        (axisDirList (subsimplexNormalBasis 3 2 (K.points '' (e.1 : Set (Fin 4)))) β.1) := by rfl

@[simp, grind =] theorem dof3DLM_face
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (m k : ℕ)
    (F : SimplexFace2D 3) (i : Fin (m + 1))
    (a : TruncSet2D (k - 6 * m - 3 + 2 * i.1) (i.1 - 1)) :
    dof3DLM K m k (.face F i a) =
      smoothDirJetLM
        (baryPoint (K.face F.2) (truncWeights2D (k - 6 * m - 3 + 2 * i.1) (i.1 - 1) a.1))
        (List.replicate i.1 (subsimplexNormalBasis 3 1 (K.points '' (F.1 : Set (Fin 4))) 0)) := by
  rfl

@[simp, grind =] theorem dof3DLM_tet
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (m k : ℕ)
    (b : TruncSet3D (k - 4 * m - 4) (m - 2) 0) :
    dof3DLM K m k (.tet b) =
      smoothDirJetLM (baryPoint K (truncWeights3D (k - 4 * m - 4) (m - 2) 0 b.1)) [] := by rfl

theorem card_dof3D_vertex (m : ℕ) :
    Fintype.card (Fin 4 × VertexJetMulti 3 (4 * m + 1)) = 4 * dof3Vertex m := by
  rw [Fintype.card_prod, Fintype.card_fin, card_vertexJetMulti, dof3Vertex_eq_dimPoly]
  congr 1; push_cast; ring_nf

theorem card_dof3D_edge {m k : ℕ} (hk : 8 * m + 1 ≤ k) :
    Fintype.card (Σ (_e : SimplexEdge 3) (j' : Fin (2 * m + 1)),
      SimplexBaryIndex 1 j'.1 × EdgeInteriorIdx (Int.toNat ((k : ℤ) - 8 * m - 1 + j'.1))) =
      6 * dof3Edge m k := by
  rw [Fintype.card_sigma]
  have hconst : ∀ _e : SimplexEdge 3, Fintype.card (Σ j' : Fin (2 * m + 1),
      SimplexBaryIndex 1 j'.1 × EdgeInteriorIdx (Int.toNat ((k : ℤ) - 8 * m - 1 + j'.1))) =
      dof3Edge m k := fun _ ↦ by
    rw [Fintype.card_sigma]
    have hterm : ∀ j' : Fin (2 * m + 1),
        Fintype.card (SimplexBaryIndex 1 j'.1 ×
          EdgeInteriorIdx (Int.toNat ((k : ℤ) - 8 * m - 1 + j'.1))) =
          (1 + j'.1) * dimPoly 1 ((k : ℤ) - 8 * m - 2 + j'.1) := fun j' ↦ by
      rw [Fintype.card_prod, card_simplexBaryIndex, card_edgeInteriorIdx, dimPoly_one_nat]
      have := dimPoly_one_eq (d := (k : ℤ) - 8 * m - 2 + j'.1) (by omega)
      rw [show Int.toNat ((k : ℤ) - 8 * m - 1 + j'.1) = dimPoly 1 ((k : ℤ) - 8 * m - 2 + j'.1)
        by omega, add_comm j'.1 1]
    rw [Finset.sum_congr rfl fun j' _ ↦ hterm j', Fin.sum_univ_eq_sum_range
      (fun i ↦ (1 + i) * dimPoly 1 ((k : ℤ) - 8 * m - 2 + i)) (2 * m + 1), ← dof3Edge_def]
  rw [Finset.sum_congr rfl fun e _ ↦ hconst e, Finset.sum_const, Finset.card_univ,
    card_subFinset_eq_choose 3 2, show (3 + 1 : ℕ).choose 2 = 6 by decide, smul_eq_mul]

theorem card_dof3D_face {m k : ℕ} (hm : 1 ≤ m) (hk : 8 * m + 1 ≤ k) :
    Fintype.card (SimplexFace2D 3 × Σ (i : Fin (m + 1)),
      TruncSet2D (k - 6 * m - 3 + 2 * i.1) (i.1 - 1)) = 4 * dof3FaceNat m k := by
  rw [Fintype.card_prod, card_simplexFace2D, show (3 + 1 : ℕ).choose 3 = 4 by decide]
  congr 1
  have hcast : (Fintype.card (Σ (i : Fin (m + 1)),
      TruncSet2D (k - 6 * m - 3 + 2 * i.1) (i.1 - 1)) : ℤ) = dof3Face m k := by
    rw [Fintype.card_sigma, Nat.cast_sum]
    have hterm : ∀ i : Fin (m + 1),
        (Fintype.card (TruncSet2D (k - 6 * m - 3 + 2 * i.1) (i.1 - 1)) : ℤ) =
          (dimPoly 2 ((k : ℤ) - 6 * m - 3 + 2 * i.1) : ℤ) -
            3 * (dimPoly 2 (((i.1 - 1 : ℕ) : ℤ) - 1) : ℤ) := fun i ↦ by
      have hsub := card_truncSet2D_add_jetIdx (d := k - 6 * m - 3 + 2 * i.1) (c := i.1 - 1)
        (by have := i.isLt; omega)
      rw [show Fintype.card (SimplexJetIdx 2 (k - 6 * m - 3 + 2 * i.1) (i.1 - 1) 0) =
        3 * dimPoly 2 (((i.1 - 1 : ℕ) : ℤ) - 1) by rw [card_simplexJetIdx]; simp] at hsub
      have hz : ((Fintype.card (TruncSet2D (k - 6 * m - 3 + 2 * i.1) (i.1 - 1)) : ℕ) : ℤ) +
          3 * (dimPoly 2 (((i.1 - 1 : ℕ) : ℤ) - 1) : ℤ) =
          (dimPoly 2 ((k : ℤ) - 6 * m - 3 + 2 * i.1) : ℤ) := by
        rw [← show ((k - 6 * m - 3 + 2 * i.1 : ℕ) : ℤ) = (k : ℤ) - 6 * m - 3 + 2 * i.1 by omega,
          dimPoly_natCast]
        rw [dimPoly_natCast] at hsub
        exact_mod_cast hsub
      linarith
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Fin.sum_univ_eq_sum_range (fun i ↦
      (dimPoly 2 ((k : ℤ) - 6 * m - 3 + 2 * i) : ℤ) -
        3 * (dimPoly 2 (((i - 1 : ℕ) : ℤ) - 1) : ℤ)) (m + 1),
      Finset.sum_sub_distrib, ← Finset.mul_sum, dof3Face_def]
    congr 1
    rcases (show m = 1 ∨ 2 ≤ m by omega) with rfl | hm2
    · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      have hneg : (dimPoly 2 (-1 : ℤ) : ℤ) = 0 := by rw [dimPoly_of_neg (by omega)]; rfl
      simp
    · obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hm2
      rw [show 2 + m' + 1 = (m' + 1) + 1 + 1 by ring, Finset.sum_range_succ',
        Finset.sum_range_succ']
      have hneg : (dimPoly 2 (-1 : ℤ) : ℤ) = 0 := by rw [dimPoly_of_neg (by omega)]; rfl
      have hcongr : ∑ i ∈ Finset.range (m' + 1),
          (dimPoly 2 (((i + 1 + 1 - 1 : ℕ) : ℤ) - 1) : ℤ) =
          ∑ i ∈ Finset.range (m' + 1), (dimPoly 2 (i : ℕ) : ℤ) :=
        Finset.sum_congr rfl fun i _ ↦ by congr 2; omega
      rw [hcongr, ← Nat.cast_sum, sum_range_dimPoly_natCast 2 m']
      simp only [Nat.zero_sub, Nat.cast_zero, zero_sub, Nat.add_sub_cancel, hneg, add_zero]
      congr 1; push_cast; ring_nf
  exact_mod_cast hcast.trans (dof3FaceNat_cast hk).symm

theorem card_dof3D_tet {m k : ℕ} (hm : 1 ≤ m) (hk : 8 * m + 1 ≤ k) :
    Fintype.card (TruncSet3D (k - 4 * m - 4) (m - 2) 0) = dof3TetNat m k := by
  have hsub := card_truncSet3D_add_jetIdx (d := k - 4 * m - 4) (c := m - 2) (w := 0)
    (by omega) (by omega)
  have hdim_eq : dimPoly 3 (((m - 2 : ℕ) : ℤ) - 1) = dimPoly 3 ((m : ℤ) - 3) := by
    rcases (show m = 1 ∨ m = 2 ∨ 3 ≤ m by omega) with rfl | rfl | hm3
    · rw [dimPoly_of_neg (by omega), dimPoly_of_neg (by omega)]
    · rw [dimPoly_of_neg (by omega), dimPoly_of_neg (by omega)]
    · congr 1; omega
  have hjet : Fintype.card (SimplexJetIdx 3 (k - 4 * m - 4) (m - 2) 0) =
      4 * dimPoly 3 ((m : ℤ) - 3) := by
    rw [card_simplexJetIdx]; simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
    exact congrArg (4 * ·) hdim_eq
  rw [hjet] at hsub
  have hcast : (Fintype.card (TruncSet3D (k - 4 * m - 4) (m - 2) 0) : ℤ) = dof3Tet m k := by
    have hz : ((Fintype.card (TruncSet3D (k - 4 * m - 4) (m - 2) 0) : ℕ) : ℤ) +
        4 * (dimPoly 3 ((m : ℤ) - 3) : ℤ) = (dimPoly 3 ((k : ℤ) - 4 * m - 4) : ℤ) := by
      rw [← show ((k - 4 * m - 4 : ℕ) : ℤ) = (k : ℤ) - 4 * m - 4 by omega, dimPoly_natCast]
      rw [dimPoly_natCast] at hsub
      exact_mod_cast hsub
    rw [dof3Tet_def]; linarith
  exact_mod_cast hcast.trans (dof3TetNat_cast hk).symm

theorem card_dofIdx3D_eq_dof3Total {m k : ℕ} (hm : 1 ≤ m) (hk : 8 * m + 1 ≤ k) :
    Fintype.card (DofIdx3D m k) = dof3Total m k := by
  rw [Fintype.card_congr (dofIdx3DEquiv m k), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_sum, card_dof3D_vertex m, card_dof3D_edge hk, card_dof3D_face hm hk,
    card_dof3D_tet hm hk, dof3Total_def]
  ring

theorem card_dofIdx3D_eq_dimPoly {m k : ℕ} (hm : 1 ≤ m) (hk : 8 * m + 1 ≤ k) :
    Fintype.card (DofIdx3D m k) = dimPoly 3 k :=
  (card_dofIdx3D_eq_dof3Total hm hk).trans (dof3Total_eq_dimPoly hk)

end Element3DDefs

/-! ### 4. Face Vanishing (Lemma 2.1), Bubble Factorization, and Theorem 2.1 -/

section Element3DUnisolvency

private lemma simplexParamMap_stdSimplex_pts {n m' : ℕ} {F : Finset (Fin (n + 1))}
    (hF : F.card = m' + 1) (u : Fin (m' + 1)) :
    simplexParamMap ((stdSimplex n).face hF) (stdSimplexPts m' u) =
      stdSimplexPts n (F.orderEmbOfFin hF u) := by
  cases u using Fin.lastCases with
  | last =>
    rw [stdSimplexPts_last, simplexParamMap_apply, Affine.Simplex.face_points, stdSimplex_points]
    simp
  | cast t =>
    simp only [stdSimplexPts_castSucc, simplexParamMap_apply, Affine.Simplex.face_points,
      stdSimplex_points, Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    abel

private lemma refAffineEquiv_simplexParamMap_face {d m' : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {F : Finset (Fin (d + 1))} (hF : F.card = m' + 1) (y : Fin m' → ℝ) :
    K.refAffineEquiv finrank_euclideanSpace_fin (simplexParamMap ((stdSimplex d).face hF) y) =
      simplexParamMap (K.face hF) y := by
  let A := K.refAffineEquiv finrank_euclideanSpace_fin
  have hpts : ∀ j : Fin (m' + 1),
      A (((stdSimplex d).face hF).points j) = (K.face hF).points j := fun j ↦ by
    rw [Affine.Simplex.face_points, Affine.Simplex.face_points, stdSimplex_points]
    exact refAffineEquiv_stdSimplexPts K finrank_euclideanSpace_fin (F.orderEmbOfFin hF j)
  rw [simplexParamMap_apply, simplexParamMap_apply, add_comm, ← vadd_eq_add, A.map_vadd,
    vadd_eq_add, add_comm, hpts (Fin.last m'), map_sum]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, ← vsub_eq_sub]
  change y j • A.toAffineMap.linear (((stdSimplex d).face hF).points j.castSucc -ᵥ
    ((stdSimplex d).face hF).points (Fin.last m')) = _
  rw [A.toAffineMap.linear_apply_vsub, vsub_eq_sub]
  change y j • (A (((stdSimplex d).face hF).points j.castSucc) -
    A (((stdSimplex d).face hF).points (Fin.last m'))) = _
  rw [hpts, hpts]

private lemma baryCoord_refAffineEquiv {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1)) (y : Fin d → ℝ) :
    baryCoord K finrank_euclideanSpace_fin i (K.refAffineEquiv finrank_euclideanSpace_fin y) =
      baryCoord (stdSimplex d) (Module.finrank_fin_fun ℝ) i y := by
  let w := fun v ↦ baryCoord (stdSimplex d) (Module.finrank_fin_fun ℝ) v y
  have hw := sum_baryCoord (stdSimplex d) (Module.finrank_fin_fun ℝ) y
  have hy : y = baryPoint (stdSimplex d) w := by
    rw [baryPoint_def]; exact (affineCombination_baryCoord_eq_self (stdSimplex d) _ y).symm
  conv_lhs => rw [hy, refAffineEquiv_baryPoint K finrank_euclideanSpace_fin hw]
  rw [baryCoord_baryPoint K finrank_euclideanSpace_fin hw i]

private lemma baryCoord_faceOpposite_simplexParamMap {d m' : ℕ}
    {F : Finset (Fin (d + 1))} (hF : F.card = m' + 1) {i : Fin (d + 1)} (hi : i ∉ F)
    (y : Fin m' → ℝ) :
    baryCoord (stdSimplex d) (Module.finrank_fin_fun ℝ) i
      (simplexParamMap ((stdSimplex d).face hF) y) = 0 := by
  let ell := baryCoord (stdSimplex d) (Module.finrank_fin_fun ℝ) i
  have hv0 : ∀ j : Fin (m' + 1), ell (((stdSimplex d).face hF).points j) = 0 := fun j ↦ by
    have hne : i ≠ F.orderEmbOfFin hF j := fun h ↦ hi (h ▸ Finset.orderEmbOfFin_mem F hF j)
    change baryCoord (stdSimplex d) _ i ((stdSimplex d).points (F.orderEmbOfFin hF j)) = 0
    simp [hne]
  rw [simplexParamMap_apply, add_comm, ← vadd_eq_add, ell.map_vadd, vadd_eq_add,
    hv0 (Fin.last m'), add_zero, map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [map_smul, ← vsub_eq_sub, ell.linear_apply_vsub, vsub_eq_sub, hv0, hv0, sub_self, smul_zero]

private lemma baryCoord_faceOpposite_linear_simplexParamMap {d m' : ℕ}
    {F : Finset (Fin (d + 1))} (hF : F.card = m' + 1) {i : Fin (d + 1)} (hi : i ∉ F)
    (w : Fin m' → ℝ) :
    (baryCoord (stdSimplex d) (Module.finrank_fin_fun ℝ) i).linear
      ((simplexParamMap ((stdSimplex d).face hF)).contLinear w) = 0 := by
  let S := simplexParamMap ((stdSimplex d).face hF)
  let ell := baryCoord (stdSimplex d) (Module.finrank_fin_fun ℝ) i
  have hmap := ell.map_vadd (S 0) (S.contLinear w)
  have hSw : S.contLinear w +ᵥ S 0 = S w := by
    change S.toAffineMap.linear w +ᵥ S.toAffineMap 0 = S.toAffineMap w
    rw [← S.toAffineMap.map_vadd 0 w, vadd_eq_add, add_zero]
  rw [hSw, baryCoord_faceOpposite_simplexParamMap hF hi w,
    baryCoord_faceOpposite_simplexParamMap hF hi 0, vadd_eq_add] at hmap
  linarith

private lemma orderEmbOfFin_map_orderEmbOfFin_loc {n m' k' : ℕ} {F : Finset (Fin (n + 1))}
    (hF : F.card = m' + 1) {s : Finset (Fin (m' + 1))} (hs : s.card = k')
    (hmap : (s.map (F.orderEmbOfFin hF).toEmbedding).card = k') (i : Fin k') :
    (s.map (F.orderEmbOfFin hF).toEmbedding).orderEmbOfFin hmap i =
      F.orderEmbOfFin hF (s.orderEmbOfFin hs i) := by
  let φ : Fin k' ↪o Fin (n + 1) := (s.orderEmbOfFin hs).trans (F.orderEmbOfFin hF)
  have hmem : ∀ t : Fin k', φ t ∈ s.map (F.orderEmbOfFin hF).toEmbedding := fun t ↦
    Finset.mem_map.mpr ⟨s.orderEmbOfFin hs t, Finset.orderEmbOfFin_mem s hs t, rfl⟩
  exact (DFunLike.congr_fun (Finset.orderEmbOfFin_unique' hmap hmem) i).symm

private lemma edgeInteriorWeights_congr {N₁ N₂ : ℕ} (h : N₁ = N₂) (a : Fin 2 → ℕ) :
    edgeInteriorWeights N₁ a = edgeInteriorWeights N₂ a := by subst h; rfl

private lemma face_vertex_edge_std_jets
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (F : Finset (Fin 4))
    {m k : ℕ} (hm : 1 ≤ m) (hk : 8 * m + 1 ≤ k) {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hp : p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 3)) k)
    (hvert : ∀ v ∈ F, ∀ α : VertexJetMulti 3 (4 * m + 1),
      dof3DLM K m k (.vertex v α) p = 0)
    (hedge : ∀ e : SimplexEdge 3, e.1 ⊆ F →
      ∀ (j' : Fin (2 * m + 1)) (β : SimplexBaryIndex 1 j'.1)
        (a : EdgeInteriorIdx (Int.toNat ((k : ℤ) - 8 * m - 1 + j'.1))),
        dof3DLM K m k (.edge e j' β a) p = 0) :
    let A := K.refAffineEquiv finrank_euclideanSpace_fin
    let p_std : (Fin 3 → ℝ) → ℝ := fun y ↦ p (A y)
    (∀ v ∈ F, ∀ vs : List (Fin 3 → ℝ), vs.length < 4 * m + 1 →
      TauCeti.iteratedFDerivAlong ℝ vs p_std (stdSimplexPts 3 v) = 0) ∧
    (∀ e : SimplexEdge 3, e.1 ⊆ F → ∀ ws : List (Fin 3 → ℝ), ws.length < 2 * m + 1 → ∀ t : ℝ,
      TauCeti.iteratedFDerivAlong ℝ ws p_std
        ((1 - t) • stdSimplexPts 3 e.endpoints.1 + t • stdSimplexPts 3 e.endpoints.2) = 0) := by
  let A := K.refAffineEquiv finrank_euclideanSpace_fin
  let Ac : (Fin 3 → ℝ) →ᴬ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ⟨A.toAffineMap, A.continuous_of_finiteDimensional⟩
  have hp_cd : ContDiff ℝ (∞ : ℕ∞ω) p := contDiff_of_mem_polyFunSubmodule hp ∞
  refine ⟨fun v hv vs hlen ↦ ?_, fun e heF ws hlen t ↦ ?_⟩
  · change TauCeti.iteratedFDerivAlong ℝ vs (fun y ↦ p (Ac y)) (stdSimplexPts 3 v) = 0
    rw [TauCeti.iteratedFDerivAlong_comp_of_hasFDerivAt (fun _ ↦ Ac.hasFDerivAt) hp_cd vs
      (WithTop.coe_le_coe.mpr le_top)]
    change TauCeti.iteratedFDerivAlong ℝ (vs.map Ac.contLinear) p (A (stdSimplexPts 3 v)) = 0
    rw [refAffineEquiv_stdSimplexPts K finrank_euclideanSpace_fin v]
    let bas := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    have hfull := iteratedFDeriv_eq_zero_of_forall_iteratedFDerivAlong_span hp_cd
      (r := (vs.map Ac.contLinear).length) (WithTop.coe_le_coe.mpr le_top) bas.span_eq
      fun ws hwslen hws ↦ by
        obtain ⟨β, hβ⟩ := exists_perm_axisDirList bas ws hws
        have hsum_β : ∑ j : Fin 3, β j < 4 * m + 1 := by
          rw [← length_axisDirList bas β, ← hβ.length_eq, hwslen, List.length_map]; exact hlen
        rw [hβ.iteratedFDerivAlong_eq hp_cd (WithTop.coe_le_coe.mpr le_top)]
        simpa only [bas, OrthonormalBasis.coe_toBasis, dof3DLM_vertex,
          smoothDirJetLM_apply_mem_poly _ _ hp] using hvert v hv ⟨β, hsum_β⟩
    rw [← (List.ext_getElem (by simp) fun _ _ _ ↦ by simp :
        List.ofFn (fun t : Fin (vs.map Ac.contLinear).length ↦ (vs.map Ac.contLinear)[t]) =
          vs.map Ac.contLinear),
      TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv
        (hp_cd.of_le (WithTop.coe_le_coe.mpr le_top)) _ (K.points v), hfull]
    rfl
  · have hline : ∀ ws : List (EuclideanSpace ℝ (Fin 3)), ws.length < 2 * m + 1 → ∀ t : ℝ,
        TauCeti.iteratedFDerivAlong ℝ ws p
          ((1 - t) • K.points e.endpoints.1 + t • K.points e.endpoints.2) = 0 :=
      (single_edge_fullJet_vanish_of_euclidean_jets (d := 3) (k := k) (c := 4 * m + 1)
        (w := 2 * m + 1) (by decide) (by omega) (by omega) K (p := ⟨p, hp⟩) e
        (fun v hv α ↦ by
          simpa only [dof3DLM_vertex, smoothDirJetLM_apply_mem_poly _ _ hp,
            polyDirJetLM_apply] using hvert v (heF hv) α)
        (fun j' β a ↦ by
          have hN : Int.toNat ((k : ℤ) - 2 * ↑(4 * m + 1) + 1 + j'.1) =
              Int.toNat ((k : ℤ) - 8 * m - 1 + j'.1) := congrArg Int.toNat (by push_cast; ring)
          let a' : EdgeInteriorIdx (Int.toNat ((k : ℤ) - 8 * m - 1 + j'.1)) :=
            ⟨a.1, hN ▸ a.2.1, a.2.2⟩
          have he := hedge e heF j' β a'
          rw [edgeInteriorWeights_congr hN a.1]
          simpa only [dof3DLM_edge, smoothDirJetLM_apply_mem_poly _ _ hp,
            polyDirJetLM_apply] using he)).1
    have hApt : Ac ((1 - t) • stdSimplexPts 3 e.endpoints.1 + t • stdSimplexPts 3 e.endpoints.2) =
        (1 - t) • K.points e.endpoints.1 + t • K.points e.endpoints.2 := by
      have hl : (1 - t) • stdSimplexPts 3 e.endpoints.1 + t • stdSimplexPts 3 e.endpoints.2 =
          AffineMap.lineMap (stdSimplexPts 3 e.endpoints.1) (stdSimplexPts 3 e.endpoints.2) t := by
        rw [AffineMap.lineMap_apply_module]
      change A _ = _; rw [hl, AffineEquiv.apply_lineMap, refAffineEquiv_stdSimplexPts,
        refAffineEquiv_stdSimplexPts, AffineMap.lineMap_apply_module]
    change TauCeti.iteratedFDerivAlong ℝ ws (fun y ↦ p (Ac y)) _ = 0
    rw [TauCeti.iteratedFDerivAlong_comp_of_hasFDerivAt (fun _ ↦ Ac.hasFDerivAt) hp_cd ws
      (WithTop.coe_le_coe.mpr le_top), hApt]
    exact hline (ws.map Ac.contLinear) (by simpa using hlen) t

private lemma peel_step_ker2D {F : Finset (Fin 4)} (hF : F.card = 3) {i : Fin 4} (hi : i ∉ F)
    {k m r : ℕ} (_hm : 1 ≤ m) (_hk : 8 * m + 1 ≤ k) (_hr : r ≤ m) {p_std g : (Fin 3 → ℝ) → ℝ}
    (hg_mem : g ∈ Module.polyFunSubmodule (Fin 3 → ℝ) (k - r)) {v_F : Fin 3 → ℝ}
    (hlam_vF : (baryCoord (stdSimplex 3) (Module.finrank_fin_fun ℝ) i).linear v_F ≠ 0)
    (hpg : ∀ y : Fin 3 → ℝ,
      p_std y = (baryCoord (stdSimplex 3) (Module.finrank_fin_fun ℝ) i y) ^ r * g y)
    (hvert_std : ∀ v ∈ F, ∀ vs : List (Fin 3 → ℝ), vs.length < 4 * m + 1 →
      TauCeti.iteratedFDerivAlong ℝ vs p_std (stdSimplexPts 3 v) = 0)
    (hedge_std : ∀ e : SimplexEdge 3, e.1 ⊆ F → ∀ ws : List (Fin 3 → ℝ), ws.length < 2 * m + 1 →
      ∀ t : ℝ, TauCeti.iteratedFDerivAlong ℝ ws p_std
        ((1 - t) • stdSimplexPts 3 e.endpoints.1 + t • stdSimplexPts 3 e.endpoints.2) = 0) :
    (⟨fun z ↦ g (simplexParamMap ((stdSimplex 3).face hF) z),
      comp_simplexParamMap_mem_polyFunSubmodule ((stdSimplex 3).face hF) hg_mem⟩ :
        Module.polyFunSubmodule (Fin 2 → ℝ) (k - r)) ∈
      LinearMap.ker (simplexJetLM 2 (by decide) (k - r) (4 * m + 1 - r) (2 * m + 1 - r)) := by
  let S_F := simplexParamMap ((stdSimplex 3).face hF)
  let lam : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ := baryCoord (stdSimplex 3) (Module.finrank_fin_fun ℝ) i
  let lam_c : (Fin 3 → ℝ) →ᴬ[ℝ] ℝ := ⟨lam, lam.continuous_of_finiteDimensional⟩
  have hg_cd : ContDiff ℝ (∞ : ℕ∞ω) g := contDiff_of_mem_polyFunSubmodule hg_mem ∞
  have hfac_ne : (r.factorial : ℝ) * (lam.linear v_F) ^ r ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)) (pow_ne_zero r hlam_vF)
  have hp_eq_fn : (fun y ↦ (lam_c y) ^ r * g y) = p_std := funext fun y ↦ (hpg y).symm
  rw [mem_ker_simplexJetLM_iff (by decide), vanishesAtVertices_iff]
  refine ⟨fun u vs hlen ↦ ?_, fun e₂ j' s ws hwslen _ ↦ ?_⟩
  · have hpow := iteratedFDerivAlong_pow_mul_eq lam_c r hg_cd (v := v_F)
      (baryCoord_faceOpposite_simplexParamMap hF hi (stdSimplexPts 2 u)) rfl
      (vs.map S_F.contLinear) (by simp) fun w hw ↦ by
        obtain ⟨z, _, rfl⟩ := List.mem_map.mp hw
        exact baryCoord_faceOpposite_linear_simplexParamMap hF hi z
    rw [simplexParamMap_stdSimplex_pts hF u, hp_eq_fn,
      hvert_std _ (Finset.orderEmbOfFin_mem F hF u) _ (by simp; omega)] at hpow
    change TauCeti.iteratedFDerivAlong ℝ vs (fun z ↦ g (S_F z)) ((stdSimplex 2).points u) = 0
    rw [stdSimplex_points, TauCeti.iteratedFDerivAlong_comp_of_hasFDerivAt (fun _ ↦ S_F.hasFDerivAt)
      hg_cd vs (WithTop.coe_le_coe.mpr le_top), simplexParamMap_stdSimplex_pts hF u]
    exact (mul_eq_zero.mp hpow.symm).resolve_left hfac_ne
  · let e₃ : SimplexEdge 3 := ⟨e₂.1.map (F.orderEmbOfFin hF).toEmbedding, by simp [e₂.2]⟩
    let N' := Int.toNat (((k - r : ℕ) : ℤ) - 2 * (4 * m + 1 - r : ℕ) + 1 + j'.1)
    let t : ℝ := ((s.1 : ℝ) + 1) / ((N' : ℝ) + 1)
    have hS_node : S_F (edgeNodePoint 2 e₂ N' s) =
        (1 - t) • stdSimplexPts 3 e₃.endpoints.1 + t • stdSimplexPts 3 e₃.endpoints.2 := by
      have hl : edgeNodePoint 2 e₂ N' s = AffineMap.lineMap (stdSimplexPts 2 e₂.endpoints.1)
          (stdSimplexPts 2 e₂.endpoints.2) t := by
        rw [AffineMap.lineMap_apply_module, edgeNodePoint_def]
      change S_F.toAffineMap (edgeNodePoint 2 e₂ N' s) = _
      rw [hl, AffineMap.apply_lineMap]
      change AffineMap.lineMap (simplexParamMap ((stdSimplex 3).face hF)
          (stdSimplexPts 2 e₂.endpoints.1))
          (simplexParamMap ((stdSimplex 3).face hF) (stdSimplexPts 2 e₂.endpoints.2)) t = _
      have he0 : e₃.endpoints.1 = F.orderEmbOfFin hF e₂.endpoints.1 := by
        rw [SimplexEdge.endpoints_fst, SimplexEdge.endpoints_fst]
        exact orderEmbOfFin_map_orderEmbOfFin_loc hF e₂.2 e₃.2 0
      have he1 : e₃.endpoints.2 = F.orderEmbOfFin hF e₂.endpoints.2 := by
        rw [SimplexEdge.endpoints_snd, SimplexEdge.endpoints_snd]
        exact orderEmbOfFin_map_orderEmbOfFin_loc hF e₂.2 e₃.2 1
      rw [simplexParamMap_stdSimplex_pts, simplexParamMap_stdSimplex_pts,
        ← he0, ← he1, AffineMap.lineMap_apply_module]
    have hpow := iteratedFDerivAlong_pow_mul_eq lam_c r hg_cd
      (x := S_F (edgeNodePoint 2 e₂ N' s)) (v := v_F)
      (baryCoord_faceOpposite_simplexParamMap hF hi (edgeNodePoint 2 e₂ N' s)) rfl
      (ws.map S_F.contLinear) (by simp) fun w hw ↦ by
        obtain ⟨z, _, rfl⟩ := List.mem_map.mp hw
        exact baryCoord_faceOpposite_linear_simplexParamMap hF hi z
    have he₃_sub : e₃.1 ⊆ F := fun x hx ↦ by
      obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hx; exact Finset.orderEmbOfFin_mem F hF q
    have hvan_p := hedge_std e₃ he₃_sub (List.replicate r v_F ++ ws.map S_F.contLinear)
      (by simp only [List.length_append, List.length_replicate, List.length_map, hwslen]
          have := j'.isLt; omega) t
    rw [← hS_node] at hvan_p; rw [hp_eq_fn, hvan_p] at hpow
    change TauCeti.iteratedFDerivAlong ℝ ws (fun z ↦ g (S_F z)) _ = 0
    rw [TauCeti.iteratedFDerivAlong_comp_of_hasFDerivAt (fun _ ↦ S_F.hasFDerivAt) hg_cd ws
      (WithTop.coe_le_coe.mpr le_top)]
    exact (mul_eq_zero.mp hpow.symm).resolve_left hfac_ne

/-- **Lemma 2.1 on any 2D face of a 3-simplex**: vanishing of vertex, edge, and
order-`0` face DOFs on `F : SimplexFace2D 3` forces `p` to vanish identically on
`simplexParamMap (K.face F.2)` and on `(K.face F.2).closedInterior`. -/
theorem lemma2_1_face2D_vanish
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (F : SimplexFace2D 3)
    {m k : ℕ} (hm : 1 ≤ m) (hk : 8 * m + 1 ≤ k) {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hp : p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 3)) k)
    (hvert : ∀ v ∈ F.1, ∀ α : VertexJetMulti 3 (4 * m + 1), dof3DLM K m k (.vertex v α) p = 0)
    (hedge : ∀ e : SimplexEdge 3, e.1 ⊆ F.1 →
      ∀ (j' : Fin (2 * m + 1)) (β : SimplexBaryIndex 1 j'.1)
        (a : EdgeInteriorIdx (Int.toNat ((k : ℤ) - 8 * m - 1 + j'.1))),
        dof3DLM K m k (.edge e j' β a) p = 0)
    (hface0 : ∀ a : TruncSet2D (k - 6 * m - 3 + 2 * 0) (0 - 1),
      dof3DLM K m k (.face F ⟨0, Nat.succ_pos m⟩ a) p = 0) :
    (∀ z : Fin 2 → ℝ, p (simplexParamMap (K.face F.2) z) = 0) ∧
      (∀ x ∈ (K.face F.2).closedInterior, p x = 0) := by
  have ⟨i, hi⟩ : ∃ i : Fin 4, i ∉ F.1 := by
    by_contra! hall
    have : Finset.univ.card ≤ F.1.card := Finset.card_le_card fun x _ ↦ hall x
    rw [Finset.card_univ, Fintype.card_fin, F.2] at this; omega
  let A := K.refAffineEquiv finrank_euclideanSpace_fin
  let p_std : Module.polyFunSubmodule (Fin 3 → ℝ) k :=
    ⟨fun y ↦ p (A y), comp_refAffineEquiv_mem_polyFunSubmodule K finrank_euclideanSpace_fin hp⟩
  obtain ⟨hvert_std, hedge_std⟩ := face_vertex_edge_std_jets K F.1 hm hk hp hvert hedge
  let j₀ := F.1.orderEmbOfFin F.2 0
  have hji : j₀ ≠ i := fun h ↦ hi (h ▸ Finset.orderEmbOfFin_mem F.1 F.2 0)
  have hv0 : (baryCoord (stdSimplex 3) (Module.finrank_fin_fun ℝ) i).linear
      (stdSimplexPts 3 i - stdSimplexPts 3 j₀) ≠ 0 := by
    have h := (baryCoord (stdSimplex 3) (Module.finrank_fin_fun ℝ) i).linear_apply_vsub
      (stdSimplexPts 3 i) (stdSimplexPts 3 j₀)
    rw [vsub_eq_sub] at h; rw [h, ← stdSimplex_points 3]
    simp [vsub_eq_sub, hji.symm]
  have hp_F_ker := peel_step_ker2D F.2 hi hm hk (Nat.zero_le m) p_std.2 hv0
    (fun y ↦ by rw [pow_zero, one_mul]) hvert_std hedge_std
  have huni := isUnisolvent_ker2D_edge (d := k - 0) (c := 4 * m + 1 - 0) (w := 2 * m + 1 - 0)
    (by omega) (by omega) (by omega) (by omega)
  have hp_F0 : (⟨fun z ↦ p_std.1 (simplexParamMap ((stdSimplex 3).face F.2) z),
      comp_simplexParamMap_mem_polyFunSubmodule _ p_std.2⟩ :
        Module.polyFunSubmodule (Fin 2 → ℝ) (k - 0)) = 0 := by
    refine (Submodule.isUnisolvent_iff_forall_eq_zero _ huni.finrank_eq).mp huni _ hp_F_ker
      fun a ↦ ?_
    have hd_eq : (k - 0) - 3 * (2 * m + 1 - 0) = k - 6 * m - 3 + 2 * 0 := by omega
    have hc_eq : (4 * m + 1 - 0) - 2 * (2 * m + 1 - 0) = 0 - 1 := by omega
    let a' : TruncSet2D (k - 6 * m - 3 + 2 * 0) (0 - 1) :=
      ⟨a.1, hd_eq ▸ a.2.1, fun v ↦ hc_eq ▸ a.2.2 v⟩
    have hsum_w := sum_truncWeights2D (d := k - 6 * m - 3 + 2 * 0) (c := 0 - 1) (by omega) a'
    have hf0 := hface0 a'
    rw [dof3DLM_face, smoothDirJetLM_apply_mem_poly _ _ hp] at hf0
    simp only [List.replicate_zero, TauCeti.iteratedFDerivAlong_nil] at hf0
    change p (A (simplexParamMap ((stdSimplex 3).face F.2) (baryPoint (stdSimplex 2) _))) = 0
    rw [truncWeights2D_congr hd_eq hc_eq a.1, refAffineEquiv_simplexParamMap_face,
      simplexParamMap_baryPoint (K.face F.2) hsum_w, hf0]
  have hp_param : ∀ z : Fin 2 → ℝ, p (simplexParamMap (K.face F.2) z) = 0 := fun z ↦ by
    have h0 := congrFun (congrArg Subtype.val hp_F0) z
    change p (A (simplexParamMap ((stdSimplex 3).face F.2) z)) = 0 at h0
    rwa [refAffineEquiv_simplexParamMap_face] at h0
  refine ⟨hp_param, fun x hx ↦ ?_⟩
  rcases hx with ⟨w, hw1, _, rfl⟩
  let z : Fin 2 → ℝ := fun t ↦ w (Fin.castSucc t)
  have hsnoc : Fin.snoc z (1 - ∑ t : Fin 2, z t) = w := by
    ext j; cases j using Fin.lastCases with
    | last => rw [Fin.snoc_last]; rw [Fin.sum_univ_castSucc] at hw1; linarith
    | cast t => simp [z]
  have hcomb : Finset.univ.affineCombination ℝ (K.face F.2).points w =
      simplexParamMap (K.face F.2) z := by
    rw [Finset.univ.affineCombination_eq_linear_combination _ _ hw1, ← hsnoc,
      Fin.sum_univ_castSucc, simplexParamMap_apply]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, sub_smul, one_smul, Finset.sum_smul, smul_sub,
      Finset.sum_sub_distrib]
    abel
  rw [hcomb]; exact hp_param z

/-- **Single-facet 3D bubble factorization**: vanishing of vertex, edge, and face-triangle DOFs on
a single facet `F = {i}ᶜ` factors out `(baryCoord K _ i) ^ (m + 1)` and forces all Fréchet jets
of order `≤ m` to vanish on `(K.faceOpposite i).closedInterior`. -/
theorem facet_bubble_factor_of_dof3D_face_zero
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (i : Fin 4)
    {m k : ℕ} (hm : 1 ≤ m) (hk : 8 * m + 1 ≤ k) {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hp : p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 3)) k)
    (hvert : ∀ v ∈ ({i}ᶜ : Finset (Fin 4)), ∀ α : VertexJetMulti 3 (4 * m + 1),
      dof3DLM K m k (.vertex v α) p = 0)
    (hedge : ∀ e : SimplexEdge 3, e.1 ⊆ ({i}ᶜ : Finset (Fin 4)) →
      ∀ (j' : Fin (2 * m + 1)) (β : SimplexBaryIndex 1 j'.1)
        (a : EdgeInteriorIdx (Int.toNat ((k : ℤ) - 8 * m - 1 + j'.1))),
        dof3DLM K m k (.edge e j' β a) p = 0)
    (hface : ∀ (hF : ({i}ᶜ : Finset (Fin 4)).card = 3) (j : Fin (m + 1))
      (a : TruncSet2D (k - 6 * m - 3 + 2 * j.1) (j.1 - 1)),
      dof3DLM K m k (.face ⟨{i}ᶜ, hF⟩ j a) p = 0) :
    (∃ q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 3)) (k - (m + 1)),
      ∀ x : EuclideanSpace ℝ (Fin 3),
        p x = (baryCoord K finrank_euclideanSpace_fin i x) ^ (m + 1) * q x) ∧
    (∀ r ≤ m, ∀ x ∈ (K.faceOpposite i).closedInterior, iteratedFDeriv ℝ r p x = 0) := by
  let F : Finset (Fin 4) := {i}ᶜ
  have hF : F.card = 3 := by rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton]
  have hi_not_F : i ∉ F := by simp [F]
  let A := K.refAffineEquiv finrank_euclideanSpace_fin
  let Ac : (Fin 3 → ℝ) →ᴬ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ⟨A.toAffineMap, A.continuous_of_finiteDimensional⟩
  let p_std : Module.polyFunSubmodule (Fin 3 → ℝ) k :=
    ⟨fun y ↦ p (A y), comp_refAffineEquiv_mem_polyFunSubmodule K finrank_euclideanSpace_fin hp⟩
  have hp_cd : ContDiff ℝ (∞ : ℕ∞ω) p := contDiff_of_mem_polyFunSubmodule hp ∞
  obtain ⟨hvert_std, hedge_std⟩ := face_vertex_edge_std_jets K F hm hk hp hvert hedge
  let n_F : EuclideanSpace ℝ (Fin 3) :=
    subsimplexNormalBasis 3 1 (K.points '' (F : Set (Fin 4))) 0
  let v_F : Fin 3 → ℝ := A.linear.symm n_F
  let lam : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ := baryCoord (stdSimplex 3) (Module.finrank_fin_fun ℝ) i
  let lam_c : (Fin 3 → ℝ) →ᴬ[ℝ] ℝ := ⟨lam, lam.continuous_of_finiteDimensional⟩
  have hlam_vF : lam.linear v_F ≠ 0 := by
    have hlin : lam.linear v_F = (baryCoord K finrank_euclideanSpace_fin i).linear n_F := by
      have hm1 := (baryCoord K finrank_euclideanSpace_fin i).map_vadd (A 0) n_F
      have hm2 := lam.map_vadd 0 v_F
      have hAn : n_F +ᵥ A 0 = A v_F := by
        rw [← A.linear.apply_symm_apply n_F, ← A.map_vadd 0 v_F, vadd_eq_add, add_zero]
      rw [hAn, baryCoord_refAffineEquiv, baryCoord_refAffineEquiv, vadd_eq_add] at hm1
      rw [vadd_eq_add, vadd_eq_add, add_zero] at hm2; linarith
    rw [hlin]; exact baryCoord_linear_subsimplexNormalBasis_faceOpposite_ne_zero K i
  have hface_std : ∀ (j : Fin (m + 1)) (a : TruncSet2D (k - 6 * m - 3 + 2 * j.1) (j.1 - 1)),
      TauCeti.iteratedFDerivAlong ℝ (List.replicate j.1 v_F) p_std.1
        (simplexParamMap ((stdSimplex 3).face hF)
          (baryPoint (stdSimplex 2) (truncWeights2D (k - 6 * m - 3 + 2 * j.1) (j.1 - 1) a.1))) =
        0 := fun j a ↦ by
    have hsum_w := sum_truncWeights2D (d := k - 6 * m - 3 + 2 * j.1) (c := j.1 - 1)
      (by have := j.isLt; omega) a
    have hpt2 := simplexParamMap_baryPoint (K.face hF) hsum_w
    have hmap_rep : (List.replicate j.1 v_F).map Ac.contLinear = List.replicate j.1 n_F := by
      rw [List.map_replicate]; congr 1; exact A.linear.apply_symm_apply n_F
    have hAc : ∀ y, Ac y = A y := fun _ ↦ rfl
    change TauCeti.iteratedFDerivAlong ℝ (List.replicate j.1 v_F) (fun y ↦ p (Ac y)) _ = 0
    rw [TauCeti.iteratedFDerivAlong_comp_of_hasFDerivAt (fun _ ↦ Ac.hasFDerivAt) hp_cd
      (List.replicate j.1 v_F) (WithTop.coe_le_coe.mpr le_top), hAc,
      refAffineEquiv_simplexParamMap_face K hF, hpt2, hmap_rep]
    simpa only [dof3DLM_face, smoothDirJetLM_apply_mem_poly _ _ hp] using hface hF j a
  have hind : ∀ r : ℕ, r ≤ m + 1 → ∃ g ∈ Module.polyFunSubmodule (Fin 3 → ℝ) (k - r),
      ∀ y : Fin 3 → ℝ, p_std.1 y = (lam y) ^ r * g y := fun r ↦ by
    induction r with
    | zero => intro _; exact ⟨p_std.1, by simp [p_std.2], fun y ↦ by simp⟩
    | succ r ihr =>
      intro hr1; obtain ⟨g, hg_mem, hpg⟩ := ihr (by omega)
      have hg_cd : ContDiff ℝ (∞ : ℕ∞ω) g := contDiff_of_mem_polyFunSubmodule hg_mem ∞
      let S_F := simplexParamMap ((stdSimplex 3).face hF)
      have hg_F_ker := peel_step_ker2D hF hi_not_F hm hk (by omega) hg_mem hlam_vF hpg
        hvert_std hedge_std
      have huni := isUnisolvent_ker2D_edge (d := k - r) (c := 4 * m + 1 - r) (w := 2 * m + 1 - r)
        (by omega) (by omega) (by omega) (by omega)
      have hfac_ne : (r.factorial : ℝ) * (lam.linear v_F) ^ r ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)) (pow_ne_zero r hlam_vF)
      have hg_F0 : (⟨fun z ↦ g (S_F z), comp_simplexParamMap_mem_polyFunSubmodule _ hg_mem⟩ :
          Module.polyFunSubmodule (Fin 2 → ℝ) (k - r)) = 0 := by
        refine (Submodule.isUnisolvent_iff_forall_eq_zero _ huni.finrank_eq).mp huni _ hg_F_ker
          fun a ↦ ?_
        have hd_eq : (k - r) - 3 * (2 * m + 1 - r) = k - 6 * m - 3 + 2 * r := by omega
        have hc_eq : (4 * m + 1 - r) - 2 * (2 * m + 1 - r) = r - 1 := by omega
        let a' : TruncSet2D (k - 6 * m - 3 + 2 * r) (r - 1) :=
          ⟨a.1, hd_eq ▸ a.2.1, fun v ↦ hc_eq ▸ a.2.2 v⟩
        let z_a := baryPoint (stdSimplex 2) (truncWeights2D (k - 6 * m - 3 + 2 * r) (r - 1) a'.1)
        have hpow := iteratedFDerivAlong_pow_mul_eq lam_c r hg_cd (v := v_F)
          (baryCoord_faceOpposite_simplexParamMap hF hi_not_F z_a) rfl []
          (by simp) (fun _ h ↦ by simp at h)
        have hf0 := hface_std ⟨r, by omega⟩ a'
        change TauCeti.iteratedFDerivAlong ℝ (List.replicate r v_F) p_std.1 (S_F z_a) = 0 at hf0
        rw [show (fun y ↦ (lam_c y) ^ r * g y) = p_std.1 from funext fun y ↦ (hpg y).symm,
          List.append_nil, TauCeti.iteratedFDerivAlong_nil, hf0] at hpow
        change g (S_F (baryPoint (stdSimplex 2) _)) = 0
        rw [truncWeights2D_congr hd_eq hc_eq a.1]
        exact (mul_eq_zero.mp hpow.symm).resolve_left hfac_ne
      obtain ⟨⟨g', hg'mem, hgg'⟩, _⟩ := exists_polyFunSubmodule_pow_mul_baryCoord_of_faceOpposite
        (r := 1) (stdSimplex 3) (Module.finrank_fin_fun ℝ) i hg_mem hlam_vF
        fun j hj y hy ↦ by
          obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
          simpa using eq_zero_on_faceOpposite_of_comp_simplexParamMap i hF
            (fun z ↦ congrFun (congrArg Subtype.val hg_F0) z) y hy
      refine ⟨g', by rwa [show (k - r) - 1 = k - (r + 1) by omega] at hg'mem, fun y ↦ ?_⟩
      rw [hpg y, hgg' y, pow_one, pow_succ]; ring
  obtain ⟨g_std, hg_std_mem, hp_std_fac⟩ := hind (m + 1) le_rfl
  let q : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ g_std (A.symm x)
  have hq_mem : q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 3)) (k - (m + 1)) := by
    obtain ⟨P, hP, hgP⟩ := (Module.mem_polyFunSubmodule_iff_of_affineEquiv
      (AffineEquiv.refl ℝ (Fin 3 → ℝ))).mp hg_std_mem
    exact (Module.mem_polyFunSubmodule_iff_of_affineEquiv A.symm).mpr
      ⟨P, hP, fun x ↦ by simpa [q] using hgP (A.symm x)⟩
  have hfac : ∀ x : EuclideanSpace ℝ (Fin 3),
      p x = (baryCoord K finrank_euclideanSpace_fin i x) ^ (m + 1) * q x := fun x ↦ by
    have hpx := hp_std_fac (A.symm x); have hAx : A (A.symm x) = x := A.apply_symm_apply x
    have hlamx := baryCoord_refAffineEquiv K i (A.symm x); rw [hAx] at hlamx
    change p (A (A.symm x)) = _ at hpx; rw [hAx, ← hlamx] at hpx; exact hpx
  refine ⟨⟨q, hq_mem, hfac⟩, fun r hr x hx ↦ ?_⟩
  let ell : EuclideanSpace ℝ (Fin 3) →ᴬ[ℝ] ℝ :=
    ⟨baryCoord K finrank_euclideanSpace_fin i,
      (baryCoord K finrank_euclideanSpace_fin i).continuous_of_finiteDimensional⟩
  rw [show p = fun y ↦ (ell y) ^ (m + 1) * q y from funext hfac]
  exact iteratedFDeriv_pow_mul_eq_zero_of_eq_zero ell
    (baryCoord_eq_zero_of_mem_faceOpposite K finrank_euclideanSpace_fin i hx) (by omega)
    ((contDiff_of_mem_polyFunSubmodule hq_mem ∞).of_le
      (WithTop.coe_le_coe.mpr le_top)).contDiffAt

/-- **Full 3D bubble factorization (`(2.7)`)**: vanishing of vertex, edge, and face-triangle
DOFs on `K` factors out `∏ i : Fin 4, (baryCoord K _ i) ^ (m + 1)` from `p ∈ P_k^{(3)}`. -/
theorem bubble_factor_of_dof3D_boundary_zero
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    {m k : ℕ} (hm : 1 ≤ m) (hk : 8 * m + 1 ≤ k) {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hp : p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 3)) k)
    (hvert : ∀ (v : Fin 4) (α : VertexJetMulti 3 (4 * m + 1)),
      dof3DLM K m k (.vertex v α) p = 0)
    (hedge : ∀ (e : SimplexEdge 3) (j' : Fin (2 * m + 1)) (β : SimplexBaryIndex 1 j'.1)
      (a : EdgeInteriorIdx (Int.toNat ((k : ℤ) - 8 * m - 1 + j'.1))),
      dof3DLM K m k (.edge e j' β a) p = 0)
    (hface : ∀ (F : SimplexFace2D 3) (j : Fin (m + 1))
      (a : TruncSet2D (k - 6 * m - 3 + 2 * j.1) (j.1 - 1)),
      dof3DLM K m k (.face F j a) p = 0) :
    (∃ g ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 3)) (k - 4 * m - 4),
      ∀ x : EuclideanSpace ℝ (Fin 3),
        p x = (∏ i : Fin 4, (baryCoord K finrank_euclideanSpace_fin i x) ^ (m + 1)) * g x) ∧
    (∀ (i : Fin 4) (r : ℕ), r ≤ m → ∀ x ∈ (K.faceOpposite i).closedInterior,
      iteratedFDeriv ℝ r p x = 0) := by
  have hfacets : ∀ (i : Fin 4) (r : ℕ), r ≤ m →
      ∀ x ∈ (K.faceOpposite i).closedInterior, iteratedFDeriv ℝ r p x = 0 := fun i ↦
    (facet_bubble_factor_of_dof3D_face_zero K i hm hk hp
      (fun v _ α ↦ hvert v α) (fun e _ j' β a ↦ hedge e j' β a)
      (fun hF j a ↦ hface ⟨{i}ᶜ, hF⟩ j a)).2
  let v : Fin 4 → EuclideanSpace ℝ (Fin 3) := fun i ↦
    subsimplexNormalBasis 3 1 (K.points '' (({i}ᶜ : Finset (Fin 4)) : Set (Fin 4))) 0
  obtain ⟨⟨g, hg_mem, hfg⟩, _⟩ := exists_polyFunSubmodule_bubble_mul_of_faceOpposite
    (r := m + 1) K finrank_euclideanSpace_fin hp v
    (fun i ↦ baryCoord_linear_subsimplexNormalBasis_faceOpposite_ne_zero K i)
    (fun i j hj x hx ↦ by
      have hfd := hfacets i j (Nat.lt_succ_iff.mp hj) x hx
      rw [← (List.ext_getElem (by simp) fun _ _ _ ↦ by simp :
          List.ofFn (fun _ : Fin (List.replicate j (v i)).length ↦ v i) = List.replicate j (v i)),
        TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv
          ((contDiff_of_mem_polyFunSubmodule hp ∞).of_le (WithTop.coe_le_coe.mpr le_top)),
        List.length_replicate, hfd]
      rfl)
  exact ⟨⟨g, by rwa [show k - (3 + 1) * (m + 1) = k - 4 * m - 4 by omega] at hg_mem, hfg⟩,
    hfacets⟩

private lemma mem_ker_simplexJetLM_congr {n d₁ d₂ c₁ c₂ w₁ w₂ : ℕ} (hn : 2 ≤ n)
    (hd : d₁ = d₂) (hc : c₁ = c₂) (hw : w₁ = w₂)
    {f₁ : Module.polyFunSubmodule (Fin n → ℝ) d₁} {f₂ : Module.polyFunSubmodule (Fin n → ℝ) d₂}
    (hf : (f₁ : (Fin n → ℝ) → ℝ) = f₂)
    (hmem : f₁ ∈ LinearMap.ker (simplexJetLM n hn d₁ c₁ w₁)) :
    f₂ ∈ LinearMap.ker (simplexJetLM n hn d₂ c₂ w₂) := by
  subst hd hc hw; rw [show f₂ = f₁ from Subtype.ext hf.symm]; exact hmem

/-- **Theorem 2.1 of `main.tex` (named `theorem2_2_isUnisolvent_3D` here)**: unisolvency of the 3D
$C^m$-$P_k^{(3)}$ degrees of freedom on `Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 3)) k`
($1 \le m$, $8m + 1 \le k$). -/
theorem theorem2_2_isUnisolvent_3D (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    {m k : ℕ} (hm : 1 ≤ m) (hk : 8 * m + 1 ≤ k) :
    (Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 3)) k).IsUnisolvent (dof3DLM K m k) := by
  have hdim : Module.finrank ℝ (Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 3)) k) =
      Fintype.card (DofIdx3D m k) := by
    rw [finrank_polyFunSubmodule_eq_dimPoly, card_dofIdx3D_eq_dimPoly hm hk]
  rw [Submodule.isUnisolvent_iff_forall_eq_zero _ hdim]
  intro p hp hzero
  obtain ⟨⟨g, hg_mem, hpg⟩, _⟩ := bubble_factor_of_dof3D_boundary_zero K hm hk hp
    (fun v α ↦ hzero (.vertex v α)) (fun e j' β a ↦ hzero (.edge e j' β a))
    (fun F j a ↦ hzero (.face F j a))
  let A := K.refAffineEquiv finrank_euclideanSpace_fin
  let p_std : Module.polyFunSubmodule (Fin 3 → ℝ) k :=
    ⟨fun y ↦ p (A y), comp_refAffineEquiv_mem_polyFunSubmodule K finrank_euclideanSpace_fin hp⟩
  let g_std : Module.polyFunSubmodule (Fin 3 → ℝ) (k - 4 * m - 4) :=
    ⟨fun y ↦ g (A y), comp_refAffineEquiv_mem_polyFunSubmodule K finrank_euclideanSpace_fin hg_mem⟩
  have hp_ker : p_std ∈ LinearMap.ker (simplexJetLM 3 (by decide) k (4 * m + 1) (2 * m + 1)) := by
    refine pullback_mem_ker_simplexJetLM_of_euclidean_jets (by decide) (by omega) (by omega) K
      (p := ⟨p, hp⟩) (fun v α ↦ ?_) (fun e j' β a ↦ ?_)
    · simpa only [dof3DLM_vertex, smoothDirJetLM_apply_mem_poly _ _ hp,
        polyDirJetLM_apply] using hzero (.vertex v α)
    · have hN : Int.toNat ((k : ℤ) - 2 * ↑(4 * m + 1) + 1 + j'.1) =
          Int.toNat ((k : ℤ) - 8 * m - 1 + j'.1) := congrArg Int.toNat (by push_cast; ring)
      let a' : EdgeInteriorIdx (Int.toNat ((k : ℤ) - 8 * m - 1 + j'.1)) :=
        ⟨a.1, hN ▸ a.2.1, a.2.2⟩
      have he := hzero (.edge e j' β a')
      rw [edgeInteriorWeights_congr hN a.1]
      simpa only [dof3DLM_edge, smoothDirJetLM_apply_mem_poly _ _ hp, polyDirJetLM_apply] using he
  have hp_std_fac : ∀ y : Fin 3 → ℝ, p_std.1 y = (∏ i : Fin 4,
      (baryCoord (stdSimplex 3) (Module.finrank_fin_fun ℝ) i y) ^ (m + 1)) * g_std.1 y := by
    intro y; change p (A y) = _; rw [hpg (A y)]
    refine congrArg (· * g_std.1 y) (Finset.prod_congr rfl fun i _ ↦ ?_)
    rw [baryCoord_refAffineEquiv]
  have hsub1 : k - (3 + 1) * (m + 1) = k - 4 * m - 4 := by omega
  have hsub2 : 4 * m + 1 - 3 * (m + 1) = m - 2 := by omega
  have hsub3 : 2 * m + 1 - (3 - 1) * (m + 1) = 0 := by omega
  have hg_mem' : g_std.1 ∈ Module.polyFunSubmodule (Fin 3 → ℝ) (k - (3 + 1) * (m + 1)) := by
    rw [hsub1]; exact g_std.2
  have hg_ker := bubble_mem_ker_simplexJetLM (n := 3) (r := m + 1) (by decide) ⟨by omega, by omega⟩
    hp_ker hg_mem' (fun _ ↦ by omega) (fun _ ↦ by omega) hp_std_fac
  have hg_std_ker := mem_ker_simplexJetLM_congr (by decide) hsub1 hsub2 hsub3 rfl hg_ker
  have huni := isUnisolvent_ker3D_truncWeights3D (d := k - 4 * m - 4) (c := m - 2) (w := 0)
    (by omega) (by omega) (by omega)
  have hg_std0 : g_std = 0 := by
    refine (Submodule.isUnisolvent_iff_forall_eq_zero _ huni.finrank_eq).mp huni g_std hg_std_ker
      fun b ↦ ?_
    have hsum_b := sum_truncWeights3D (d := k - 4 * m - 4) (c := m - 2) (w := 0)
      (by omega) (by omega) (by omega) b
    have hpos_b := truncWeights3D_pos (d := k - 4 * m - 4) (c := m - 2) (w := 0)
      (by omega) (by omega) (by omega) b
    let y_b := baryPoint (stdSimplex 3) (truncWeights3D (k - 4 * m - 4) (m - 2) 0 b.1)
    have hp0 : p_std.1 y_b = 0 := by
      change p (A y_b) = 0
      rw [refAffineEquiv_baryPoint K finrank_euclideanSpace_fin hsum_b]
      simpa only [dof3DLM_tet, smoothDirJetLM_nil] using hzero (.tet b)
    rw [hp_std_fac y_b] at hp0
    have hprod_ne : (∏ i : Fin 4,
        (baryCoord (stdSimplex 3) (Module.finrank_fin_fun ℝ) i y_b) ^ (m + 1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦
        pow_ne_zero (m + 1) (by rw [baryCoord_baryPoint _ _ hsum_b i]; exact (hpos_b i).ne')
    exact (mul_eq_zero.mp hp0).resolve_left hprod_ne
  ext x
  have hgx := congrFun (congrArg Subtype.val hg_std0) (A.symm x)
  have hgx0 : g x = 0 := by simpa [g_std] using hgx
  change p x = 0; rw [hpg x, hgx0, mul_zero]

/-- Dual nodal basis of the 3D $C^m$-$P_k^{(3)}$ element on `K` (`1 ≤ m`, `8m + 1 ≤ k`). -/
@[nolint defsWithUnderscore]
noncomputable def nodalBasis3D (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    {m k : ℕ} (hm : 1 ≤ m) (hk : 8 * m + 1 ≤ k) :
    Module.Basis (DofIdx3D m k) ℝ (Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 3)) k) :=
  (theorem2_2_isUnisolvent_3D K hm hk).nodalBasis

theorem nodalBasis3D_def (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    {m k : ℕ} (hm : 1 ≤ m) (hk : 8 * m + 1 ≤ k) :
    nodalBasis3D K hm hk = (theorem2_2_isUnisolvent_3D K hm hk).nodalBasis := by rfl

end Element3DUnisolvency

end Papers.arxiv_2202_05837

end
