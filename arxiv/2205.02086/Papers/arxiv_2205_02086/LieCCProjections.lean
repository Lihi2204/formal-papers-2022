module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniela Di Donato, Enrico Le Donne,
   "Intrinsically Lipschitz sections and applications to metric groups", arXiv:2205.02086v2,
   https://arxiv.org/abs/2205.02086v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.SubRiemannian.HorizontalDistribution
public import TauCeti.Geometry.Lie.AutomaticSmoothness
public import TauCeti.Geometry.Lie.Functor
public import TauCeti.Geometry.Manifold.Riemannian.LieGroup.LeftInvariant

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Lipschitz Projections for Carnot–Carathéodory Distances on Lie Groups

Formalization of Section 6.3 of Daniela Di Donato and Enrico Le Donne, *Intrinsically Lipschitz
sections and applications to metric groups* (`arXiv:2205.02086`, `2023_10_02-DD_LD.tex`), under
standard Lean axioms.

## Main declarations

- `exists_adapted_basis_of_idempotent`, `exists_adapted_basis_of_idempotent_of_map_le`,
  `lieGroup_adapted_basis_of_projection`, `lieGroup_adapted_basis_of_projection_of_map_le`,
  `lieGroup_adapted_basis_of_continuous_projection`: adapted basis of a subspace `Δ` under an
  idempotent projection `π_h` (`\label{propLip.0}`).
- `leftInvariantDist`, `leftInvariantDist_def`, `mem_leftInvariantDist_iff`,
  `leftInvariantDist_one`, `mulInvariantVectorField_mem_leftInvariantDist`,
  `isContinuousRiemannianBundle_of_leftInvariant`: left-invariant tangent distributions and
  continuity of left-invariant Riemannian bundles.
- `propLip_23_forward`, `propLip_23_converse`, `propLip_23`,
  `propLip_23_of_continuousMonoidHom`, `propLip_23_lipschitzWith_of_ne_top`: equivalence between
  `dπ_H(Δ) ⊆ Δ` and Lipschitzness of `π_H` for Carnot–Carathéodory distances (`\label{propLip.23}`).
-/

public section

open Filter MeasureTheory Set
open scoped Bundle ContDiff ENNReal Manifold NNReal Topology

noncomputable section

namespace Papers.arxiv_2205_02086

/-! ### Part 1: Adapted Basis under an Idempotent Projection -/

section AdaptedBasis

variable {𝕜 : Type*} [Field 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]

/-- Rank-nullity identity for the restriction of `π_h` to a finite-dimensional subspace `Δ`. -/
theorem finrank_map_add_finrank_ker_domRestrict
    (π_h : V →ₗ[𝕜] V) (Δ : Submodule 𝕜 V) [FiniteDimensional 𝕜 Δ] :
    Module.finrank 𝕜 (Δ.map π_h) + Module.finrank 𝕜 (LinearMap.ker (π_h.domRestrict Δ)) =
      Module.finrank 𝕜 Δ := by
  have hrange : LinearMap.range (π_h.domRestrict Δ) = Δ.map π_h := by
    ext x; simp [Submodule.mem_map]
  rw [← hrange]; exact LinearMap.finrank_range_add_finrank_ker (π_h.domRestrict Δ)

/-- The dimension of `Δ.map π_h` is at most the dimension of `Δ`. -/
theorem finrank_map_le_finrank (π_h : V →ₗ[𝕜] V) (Δ : Submodule 𝕜 V) [FiniteDimensional 𝕜 Δ] :
    Module.finrank 𝕜 (Δ.map π_h) ≤ Module.finrank 𝕜 Δ := by
  have := finrank_map_add_finrank_ker_domRestrict π_h Δ; omega

private lemma finiteDimensional_map (π_h : V →ₗ[𝕜] V) (Δ : Submodule 𝕜 V)
    [FiniteDimensional 𝕜 Δ] : FiniteDimensional 𝕜 (Δ.map π_h) := by
  have hrange : LinearMap.range (π_h.domRestrict Δ) = Δ.map π_h := by
    ext x; simp [Submodule.mem_map]
  rw [← hrange]; infer_instance

private theorem exists_basis_of_lift
    (π_h : V →ₗ[𝕜] V) (Δ : Submodule 𝕜 V) [FiniteDimensional 𝕜 Δ]
    (bh : Module.Basis (Fin (Module.finrank 𝕜 (Δ.map π_h))) 𝕜 (Δ.map π_h))
    (u : Fin (Module.finrank 𝕜 (Δ.map π_h)) → Δ) (hu : ∀ i, π_h (u i : V) = (bh i : V)) :
    let k := Module.finrank 𝕜 Δ; let m := Module.finrank 𝕜 (Δ.map π_h)
    ∃ (bn : Module.Basis (Fin (k - m)) 𝕜 (LinearMap.ker (π_h.domRestrict Δ)))
      (b : Module.Basis (Fin k) 𝕜 Δ),
      ∀ i : Fin k, b i =
        if hi : i.val < m then u ⟨i.val, hi⟩ else (bn ⟨i.val - m, by omega⟩ : Δ) := by
  intro k m
  have hsum := finrank_map_add_finrank_ker_domRestrict π_h Δ
  have hmk : m + (k - m) = k := by omega
  have hker_dim : Module.finrank 𝕜 (LinearMap.ker (π_h.domRestrict Δ)) = k - m := by omega
  let bn := (Module.finBasis 𝕜 (LinearMap.ker (π_h.domRestrict Δ))).reindex (finCongr hker_dim)
  let e : Fin m ⊕ Fin (k - m) ≃ Fin k := finSumFinEquiv.trans (finCongr hmk)
  let w : Fin m ⊕ Fin (k - m) → Δ := Sum.elim u (fun j ↦ (bn j : Δ))
  have hw_ind : LinearIndependent 𝕜 w := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    rw [Fintype.sum_sum_type] at hc; simp only [w, Sum.elim_inl, Sum.elim_inr] at hc
    have hbn0 : ∀ j : Fin (k - m), π_h ((bn j : Δ) : V) = 0 := fun j ↦ LinearMap.mem_ker.mp (bn j).2
    have hproj : ∑ j : Fin m, c (Sum.inl j) • (bh j : V) = 0 := by
      have hc' : π_h (((∑ j : Fin m, c (Sum.inl j) • u j +
          ∑ j : Fin (k - m), c (Sum.inr j) • (bn j : Δ) : Δ) : V)) = 0 := by rw [hc]; simp
      simp only [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul_of_tower, map_add,
        map_sum, map_smul, hu, hbn0, smul_zero, Finset.sum_const_zero, add_zero] at hc'
      exact hc'
    have hc_l : ∀ j : Fin m, c (Sum.inl j) = 0 := Fintype.linearIndependent_iff.mp
      (bh.linearIndependent.map' (Δ.map π_h).subtype (Submodule.ker_subtype _)) _ hproj
    have hc_r : ∀ j : Fin (k - m), c (Sum.inr j) = 0 := Fintype.linearIndependent_iff.mp
      (bn.linearIndependent.map' (LinearMap.ker (π_h.domRestrict Δ)).subtype
        (Submodule.ker_subtype _)) _ (by simpa [hc_l] using hc)
    rintro (j | j)
    · exact hc_l j
    · exact hc_r j
  refine ⟨bn, basisOfLinearIndependentOfCardEqFinrank' (w ∘ e.symm)
    (hw_ind.comp e.symm e.symm.injective) (by simp [k]), fun i ↦ ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank']; change w (e.symm i) = _
  split_ifs with hi
  · rw [e.symm_apply_eq.mpr (show i = e (Sum.inl ⟨i.val, hi⟩) by ext; simp [e])]; rfl
  · rw [e.symm_apply_eq.mpr
      (show i = e (Sum.inr ⟨i.val - m, by omega⟩) by ext; simp [e]; omega)]
    rfl

/-- **Adapted basis under an idempotent linear projection.** For a finite-dimensional subspace `Δ`
of dimension `k` and an idempotent projection `π_h` with `m = dim(π_h(Δ))`, there exist
`Xh : Fin m → range π_h` and `Xn : Fin k → ker π_h` such that
`Xh 0 + Xn 0, ..., Xh (m-1) + Xn (m-1), Xn m, ..., Xn (k-1)` forms a basis of `Δ`. -/
theorem exists_adapted_basis_of_idempotent
    (π_h : V →ₗ[𝕜] V) (hidem : π_h.comp π_h = π_h)
    (Δ : Submodule 𝕜 V) [FiniteDimensional 𝕜 Δ] :
    let k := Module.finrank 𝕜 Δ; let m := Module.finrank 𝕜 (Δ.map π_h)
    m ≤ k ∧
    ∃ (Xh : Fin m → V) (Xn : Fin k → V) (b : Module.Basis (Fin k) 𝕜 Δ),
      (∀ i, Xh i ∈ LinearMap.range π_h) ∧ (∀ i, Xn i ∈ LinearMap.ker π_h) ∧
      (∀ i : Fin k, (b i : V) = if hi : i.val < m then Xh ⟨i.val, hi⟩ + Xn i else Xn i) := by
  intro k m
  have : FiniteDimensional 𝕜 (Δ.map π_h) := finiteDimensional_map π_h Δ
  let bh := Module.finBasis 𝕜 (Δ.map π_h)
  have hlift : ∀ i : Fin m, ∃ u : Δ, π_h (u : V) = (bh i : V) := fun i ↦ by
    obtain ⟨x, hx, hπx⟩ := Submodule.mem_map.mp (bh i).2; exact ⟨⟨x, hx⟩, hπx⟩
  let u : Fin m → Δ := fun i ↦ (hlift i).choose
  have hu : ∀ i, π_h (u i : V) = (bh i : V) := fun i ↦ (hlift i).choose_spec
  obtain ⟨bn, b, hb⟩ := exists_basis_of_lift π_h Δ bh u hu
  let Xh : Fin m → V := fun i ↦ (bh i : V)
  let Xn : Fin k → V := fun i ↦
    if hi : i.val < m then (u ⟨i.val, hi⟩ : V) - Xh ⟨i.val, hi⟩
    else ((bn ⟨i.val - m, by omega⟩ : Δ) : V)
  refine ⟨finrank_map_le_finrank π_h Δ, Xh, Xn, b, fun i ↦ ⟨u i, hu i⟩, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [LinearMap.mem_ker]; simp only [Xn]; split_ifs with hi
    · have hcomp := LinearMap.congr_fun hidem (u ⟨i.val, hi⟩ : V)
      simp only [map_sub, Xh, ← hu ⟨i.val, hi⟩]
      simpa [LinearMap.comp_apply] using sub_eq_zero.mpr hcomp.symm
    · exact LinearMap.mem_ker.mp (bn ⟨i.val - m, by omega⟩).2
  · rw [hb i]; split_ifs with hi <;> simp only [m, hi, ↓reduceDIte, Xn, add_sub_cancel]

/-- **Split adapted basis when `π_h(Δ) ⊆ Δ`.** Under the invariance assumption `Δ.map π_h ≤ Δ`,
one may choose `Xn i = 0` for all `i < m`, yielding a basis
`Xh 0, ..., Xh (m-1), Xn m, ..., Xn (k-1)` of `Δ` split between `range π_h` and `ker π_h`. -/
theorem exists_adapted_basis_of_idempotent_of_map_le
    (π_h : V →ₗ[𝕜] V) (hidem : π_h.comp π_h = π_h)
    (Δ : Submodule 𝕜 V) [FiniteDimensional 𝕜 Δ] (hΔ : Δ.map π_h ≤ Δ) :
    let k := Module.finrank 𝕜 Δ; let m := Module.finrank 𝕜 (Δ.map π_h)
    m ≤ k ∧
    ∃ (Xh : Fin m → V) (Xn : Fin k → V) (b : Module.Basis (Fin k) 𝕜 Δ),
      (∀ i, Xh i ∈ LinearMap.range π_h) ∧ (∀ i, Xn i ∈ LinearMap.ker π_h) ∧
      (∀ i : Fin k, i.val < m → Xn i = 0) ∧
      (∀ i : Fin k, (b i : V) = if hi : i.val < m then Xh ⟨i.val, hi⟩ else Xn i) := by
  intro k m
  have : FiniteDimensional 𝕜 (Δ.map π_h) := finiteDimensional_map π_h Δ
  let bh := Module.finBasis 𝕜 (Δ.map π_h)
  let u : Fin m → Δ := fun i ↦ ⟨(bh i : V), hΔ (bh i).2⟩
  have hu : ∀ i, π_h (u i : V) = (bh i : V) := fun i ↦ by
    obtain ⟨x, -, hx⟩ := Submodule.mem_map.mp (bh i).2
    have hcomp := LinearMap.congr_fun hidem x; simp only [LinearMap.comp_apply] at hcomp
    change π_h (bh i : V) = (bh i : V); rw [← hx, hcomp]
  obtain ⟨bn, b, hb⟩ := exists_basis_of_lift π_h Δ bh u hu
  let Xh : Fin m → V := fun i ↦ (bh i : V)
  let Xn : Fin k → V := fun i ↦
    if hi : i.val < m then 0 else ((bn ⟨i.val - m, by omega⟩ : Δ) : V)
  refine ⟨finrank_map_le_finrank π_h Δ, Xh, Xn, b, fun i ↦ ⟨u i, hu i⟩, fun i ↦ ?_,
    fun i hi ↦ by simp [Xn, hi], fun i ↦ ?_⟩
  · rw [LinearMap.mem_ker]; simp only [Xn]; split_ifs with hi
    · exact map_zero π_h
    · exact LinearMap.mem_ker.mp (bn ⟨i.val - m, by omega⟩).2
  · rw [hb i]; split_ifs with hi <;> simp only [m, hi, ↓reduceDIte, u, Xh, Xn]

end AdaptedBasis

/-! ### Part 2: Lie Group Specialization, Left-Invariant Distributions, and Metrics -/

section LeftInvariantDistBasic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G]

/-- The left-invariant tangent distribution on a Lie group `G` generated by a Lie algebra subspace
`Δ ⊆ GroupLieAlgebra 𝓘(ℝ, E) G`. -/
def leftInvariantDist (Δ : Submodule ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)) (g : G) :
    Submodule ℝ (TangentSpace 𝓘(ℝ, E) g) :=
  Δ.map (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g * ·) (1 : G)).toLinearMap

/-- Definitional unfolding of `leftInvariantDist`. -/
lemma leftInvariantDist_def (Δ : Submodule ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)) (g : G) :
    leftInvariantDist Δ g = Δ.map (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g * ·) (1 : G)).toLinearMap := by rfl

/-- Left-invariant vector fields generated by elements of `Δ` belong to `leftInvariantDist Δ`. -/
lemma mulInvariantVectorField_mem_leftInvariantDist
    {Δ : Submodule ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)} {w : GroupLieAlgebra 𝓘(ℝ, E) G}
    (hw : w ∈ Δ) (g : G) :
    mulInvariantVectorField (I := 𝓘(ℝ, E)) w g ∈ leftInvariantDist Δ g := by
  rw [leftInvariantDist_def]
  exact ⟨w, hw, (GroupLieAlgebra.mulInvariantVectorField_apply (I := 𝓘(ℝ, E)) w g).symm⟩

/-- The differential at the identity of an idempotent smooth group endomorphism is idempotent. -/
theorem mfderiv_idem_of_idem (π_H : ContMDiffMonoidMorphism 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ G G)
    (hidem : ∀ g, π_H (π_H g) = π_H g) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) π_H 1).toLinearMap.comp
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) π_H 1).toLinearMap =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) π_H 1).toLinearMap := by
  ext v
  have hd : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) (π_H : G → G) :=
    π_H.contMDiff_toFun.mdifferentiable (by simp)
  have hcomp := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E))
    (1 : G) (hd 1) (hd 1) (map_one π_H) v
  change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) π_H 1) ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) π_H 1) v) = _
  rw [← hcomp]
  exact congrArg (fun L : E →L[ℝ] E ↦ L v)
    (mfderiv_congr (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (x := (1 : G)) (funext hidem))

private theorem exists_leftInvariantInnerForm [FiniteDimensional ℝ E] :
    ∃ b : TangentSpace 𝓘(ℝ, E) (1 : G) →L[ℝ] TangentSpace 𝓘(ℝ, E) (1 : G) →L[ℝ] ℝ,
      (∀ v w, b v w = b w v) ∧ (∀ v, v ≠ 0 → 0 < b v v) := by
  let e : TangentSpace 𝓘(ℝ, E) (1 : G) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (Module.finBasis ℝ E).equivFun.trans
      (WithLp.linearEquiv 2 ℝ (Fin (Module.finrank ℝ E) → ℝ)).symm
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) (1 : G)) :=
    inferInstanceAs (FiniteDimensional ℝ E)
  let eL := e.toLinearMap.toContinuousLinearMap
  let b : TangentSpace 𝓘(ℝ, E) (1 : G) →L[ℝ] TangentSpace 𝓘(ℝ, E) (1 : G) →L[ℝ] ℝ :=
    (ContinuousLinearMap.precomp ℝ eL).comp ((innerSL ℝ).comp eL)
  refine ⟨b, fun v w ↦ real_inner_comm (e w) (e v), fun v hv ↦ ?_⟩
  exact real_inner_self_pos.mpr fun h0 ↦ hv (e.injective (h0.trans e.map_zero.symm))

/-- Membership in `leftInvariantDist Δ g` is equivalent to membership of the left-translate to
the identity in `Δ`. -/
@[simp] lemma mem_leftInvariantDist_iff [LieGroup 𝓘(ℝ, E) ∞ G]
    {Δ : Submodule ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)} {g : G} {v : TangentSpace 𝓘(ℝ, E) g} :
    v ∈ leftInvariantDist Δ g ↔ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g⁻¹ * ·) g v ∈ Δ := by
  have := ContMDiffMul.of_le (I := 𝓘(ℝ, E)) (G := G) (n := ∞) (m := 1) (by simp)
  constructor
  · rintro ⟨w, hw, rfl⟩
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g⁻¹ * ·) g (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g * ·) (1 : G) w) ∈ Δ
    rw [← GroupLieAlgebra.mulInvariantVectorField_apply,
      TauCeti.mfderiv_inv_mul_mulInvariantVectorField]; exact hw
  · intro hv; rw [← TauCeti.mulInvariantVectorField_mfderiv_inv_mul (I := 𝓘(ℝ, E)) v]
    exact mulInvariantVectorField_mem_leftInvariantDist hv g

/-- At the identity `1`, `leftInvariantDist Δ 1` equals `Δ`. -/
@[simp] lemma leftInvariantDist_one [LieGroup 𝓘(ℝ, E) ∞ G]
    (Δ : Submodule ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)) : leftInvariantDist Δ (1 : G) = Δ := by
  ext v; rw [mem_leftInvariantDist_iff]
  rw [show (fun x : G ↦ (1 : G)⁻¹ * x) = id by funext x; simp, mfderiv_id]; rfl

private lemma mfderiv_monoidMorphism_mulInvariantVectorField [LieGroup 𝓘(ℝ, E) ∞ G]
    (φ : ContMDiffMonoidMorphism 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ G G) (g : G) (X : GroupLieAlgebra 𝓘(ℝ, E) G) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ g (mulInvariantVectorField (I := 𝓘(ℝ, E)) X g) =
      mulInvariantVectorField (I := 𝓘(ℝ, E)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ 1 X) (φ g) := by
  have := ContMDiffMul.of_le (I := 𝓘(ℝ, E)) (G := G) (n := ∞) (m := 1) (by simp)
  simp only [mulInvariantVectorField]
  have hd : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) (φ : G → G) :=
    φ.contMDiff_toFun.mdifferentiable (by simp)
  have h := congrArg (fun L : E →L[ℝ] E ↦ L X)
    (mfderiv_congr (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (x := (1 : G))
      (show (φ : G → G) ∘ (fun y : G ↦ g * y) = (fun z : G ↦ φ g * z) ∘ φ by funext y; simp))
  have hl := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E)) (x := (1 : G))
    (g := (φ : G → G)) (f := fun y : G ↦ g * y) (hd (g * 1)) (mdifferentiableAt_mul_left (a := g))
  have hr := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E)) (x := (1 : G))
    (g := fun z : G ↦ φ g * z) (f := (φ : G → G)) (mdifferentiableAt_mul_left (a := φ g)) (hd 1)
  rw [hl, hr, mul_one, map_one] at h; exact h

omit [Group G] in
private lemma mfderivWithin_comp_Icc {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] {f : G → M'} {γ : ℝ → G} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E') f (γ t))
    (hγ : CMDiff[Icc 0 1] 1 γ) :
    mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E') (f ∘ γ) (Icc 0 1) t 1 =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f (γ t) (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc 0 1) t 1) := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc 0 1) t :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr (uniqueDiffOn_Icc zero_lt_one t ht)
  rw [mfderiv_comp_mfderivWithin t hf ((hγ.mdifferentiableOn one_ne_zero) t ht) hu]; rfl

private lemma mfderiv_mulInvariantIntegralCurve_one [FiniteDimensional ℝ E] [T2Space G]
    [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G] (w : GroupLieAlgebra 𝓘(ℝ, E) G) (s : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (mulInvariantIntegralCurve (I := 𝓘(ℝ, E)) (G := G) w 1) s 1 =
      mulInvariantVectorField (I := 𝓘(ℝ, E)) w
        (mulInvariantIntegralCurve (I := 𝓘(ℝ, E)) (G := G) w 1 s) := by
  have hic := (isMIntegralCurve_mulInvariantIntegralCurve (I := 𝓘(ℝ, E)) (G := G) w 1 s).mfderiv
  have h1 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
      (mulInvariantIntegralCurve (I := 𝓘(ℝ, E)) (G := G) w 1) s) (1 : ℝ) =
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (mulInvariantVectorField (I := 𝓘(ℝ, E)) w
          (mulInvariantIntegralCurve (I := 𝓘(ℝ, E)) (G := G) w 1 s) : E)) (1 : ℝ) :=
    congrArg (fun L : ℝ →L[ℝ] E ↦ L (1 : ℝ)) hic
  exact h1.trans (by rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul])

omit [Group G] in
private lemma enorm_tangentSpace_congr
    [Bundle.RiemannianBundle (fun x : G ↦ TangentSpace 𝓘(ℝ, E) x)] {x y : G} :
    x = y → ∀ v : TangentSpace 𝓘(ℝ, E) x,
      (let v' : TangentSpace 𝓘(ℝ, E) y := v; ‖v'‖ₑ) = ‖v‖ₑ := by rintro rfl _; rfl

private lemma enorm_mulInvariantVectorField_eq
    [Bundle.RiemannianBundle (fun x : G ↦ TangentSpace 𝓘(ℝ, E) x)]
    (hL : ∀ (x : G) (a c : TangentSpace 𝓘(ℝ, E) (1 : G)),
      inner ℝ (mulInvariantVectorField (I := 𝓘(ℝ, E)) a x)
        (mulInvariantVectorField (I := 𝓘(ℝ, E)) c x) = inner ℝ a c)
    (a : TangentSpace 𝓘(ℝ, E) (1 : G)) (x : G) :
    ‖mulInvariantVectorField (I := 𝓘(ℝ, E)) a x‖ₑ = ‖a‖ₑ := by
  simp only [ENorm.eNorm, NNNorm.nnNorm, norm_eq_sqrt_real_inner, hL]

/-- Every left-invariant Riemannian bundle on a smooth Lie group is a continuous Riemannian
bundle. -/
theorem isContinuousRiemannianBundle_of_leftInvariant [LieGroup 𝓘(ℝ, E) ∞ G]
    [Bundle.RiemannianBundle (fun x : G ↦ TangentSpace 𝓘(ℝ, E) x)]
    (hL : ∀ (x : G) (a c : TangentSpace 𝓘(ℝ, E) (1 : G)),
      inner ℝ (mulInvariantVectorField (I := 𝓘(ℝ, E)) a x)
        (mulInvariantVectorField (I := 𝓘(ℝ, E)) c x) = inner ℝ a c) :
    IsContinuousRiemannianBundle E (fun x : G ↦ TangentSpace 𝓘(ℝ, E) x) := by
  have := ContMDiffMul.of_le (I := 𝓘(ℝ, E)) (G := G) (n := ∞) (m := 1) (by simp)
  let b : TangentSpace 𝓘(ℝ, E) (1 : G) →L[ℝ] TangentSpace 𝓘(ℝ, E) (1 : G) →L[ℝ] ℝ := innerSL ℝ
  refine ⟨TauCeti.leftInvariantBilinearForm (I := 𝓘(ℝ, E)) b,
    (TauCeti.contMDiff_leftInvariantBilinearForm (I := 𝓘(ℝ, E)) (m := 0) (n := ∞)
      (by simp) b).continuous, fun x v w ↦ ?_⟩
  obtain ⟨a, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq (I := 𝓘(ℝ, E)) v
  obtain ⟨c, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq (I := 𝓘(ℝ, E)) w
  rw [TauCeti.leftInvariantBilinearForm_apply, TauCeti.mfderiv_inv_mul_mulInvariantVectorField,
    TauCeti.mfderiv_inv_mul_mulInvariantVectorField, hL]; rfl

end LeftInvariantDistBasic

section LieGroupBasis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G]

/-- Lie-group specialization of `exists_adapted_basis_of_idempotent` on `GroupLieAlgebra 𝓘(ℝ, E) G`
for an idempotent smooth group endomorphism `π_H`. -/
theorem lieGroup_adapted_basis_of_projection
    (π_H : ContMDiffMonoidMorphism 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ G G) (hidem : ∀ g, π_H (π_H g) = π_H g)
    (Δ : Submodule ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)) :
    let π_h := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) π_H 1).toLinearMap
    let k := Module.finrank ℝ Δ; let m := Module.finrank ℝ (Δ.map π_h)
    m ≤ k ∧
    ∃ (Xh : Fin m → GroupLieAlgebra 𝓘(ℝ, E) G) (Xn : Fin k → GroupLieAlgebra 𝓘(ℝ, E) G)
      (b : Module.Basis (Fin k) ℝ Δ),
      (∀ i, Xh i ∈ LinearMap.range π_h) ∧ (∀ i, Xn i ∈ LinearMap.ker π_h) ∧
      (∀ i : Fin k, (b i : GroupLieAlgebra 𝓘(ℝ, E) G) =
        if hi : i.val < m then Xh ⟨i.val, hi⟩ + Xn i else Xn i) := by
  have : FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) := inferInstanceAs (FiniteDimensional ℝ E)
  exact exists_adapted_basis_of_idempotent _ (mfderiv_idem_of_idem π_H hidem) Δ

/-- Split Lie-group adapted basis when `dπ_H(Δ) ⊆ Δ`. -/
theorem lieGroup_adapted_basis_of_projection_of_map_le
    (π_H : ContMDiffMonoidMorphism 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ G G) (hidem : ∀ g, π_H (π_H g) = π_H g)
    (Δ : Submodule ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    (hΔ : Δ.map (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) π_H 1).toLinearMap ≤ Δ) :
    let π_h := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) π_H 1).toLinearMap
    Module.finrank ℝ (Δ.map π_h) ≤ Module.finrank ℝ Δ ∧
    ∃ (Xh : Fin (Module.finrank ℝ (Δ.map π_h)) → GroupLieAlgebra 𝓘(ℝ, E) G)
      (Xn : Fin (Module.finrank ℝ Δ) → GroupLieAlgebra 𝓘(ℝ, E) G)
      (b : Module.Basis (Fin (Module.finrank ℝ Δ)) ℝ Δ),
      (∀ i, Xh i ∈ LinearMap.range π_h) ∧ (∀ i, Xn i ∈ LinearMap.ker π_h) ∧
      (∀ i, i.val < Module.finrank ℝ (Δ.map π_h) → Xn i = 0) ∧
      (∀ i, (b i : GroupLieAlgebra 𝓘(ℝ, E) G) =
        if hi : i.val < Module.finrank ℝ (Δ.map π_h) then Xh ⟨i.val, hi⟩ else Xn i) := by
  have : FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) := inferInstanceAs (FiniteDimensional ℝ E)
  exact exists_adapted_basis_of_idempotent_of_map_le _ (mfderiv_idem_of_idem π_H hidem) Δ hΔ

/-- Adapted basis for an idempotent continuous group endomorphism `π_H : G →ₜ* G`, obtained via
automatic smoothness (`ContinuousMonoidHom.toContMDiffMonoidMorphism`). -/
theorem lieGroup_adapted_basis_of_continuous_projection [LieGroup 𝓘(ℝ, E) ∞ G]
    (π_H : G →ₜ* G) (hidem : ∀ g, π_H (π_H g) = π_H g)
    (Δ : Submodule ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)) :
    let π_h := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) π_H 1).toLinearMap
    let k := Module.finrank ℝ Δ; let m := Module.finrank ℝ (Δ.map π_h)
    m ≤ k ∧
    ∃ (Xh : Fin m → GroupLieAlgebra 𝓘(ℝ, E) G) (Xn : Fin k → GroupLieAlgebra 𝓘(ℝ, E) G)
      (b : Module.Basis (Fin k) ℝ Δ),
      (∀ i, Xh i ∈ LinearMap.range π_h) ∧ (∀ i, Xn i ∈ LinearMap.ker π_h) ∧
      (∀ i : Fin k, (b i : GroupLieAlgebra 𝓘(ℝ, E) G) =
        if hi : i.val < m then Xh ⟨i.val, hi⟩ + Xn i else Xn i) := by
  let φ := π_H.toContMDiffMonoidMorphism 𝓘(ℝ, E) 𝓘(ℝ, E)
  have hcoe : (φ : G → G) = (π_H : G → G) :=
    ContinuousMonoidHom.coe_toContMDiffMonoidMorphism (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) π_H
  have hres := lieGroup_adapted_basis_of_projection φ (fun g ↦ by simpa [hcoe] using hidem g) Δ
  rw [hcoe] at hres; exact hres

end LieGroupBasis

/-! ### Part 3: Lipschitz Projections for Carnot–Carathéodory Distances -/

section PropLip23

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G] [T2Space G]

section ForwardDirection

omit [FiniteDimensional ℝ E] [T2Space G] in
/-- If `dπ_H(Δ) ⊆ Δ`, then `π_H` maps horizontal `C¹` curves on `[0, 1]` to horizontal curves. -/
lemma isHorizontalCurveOn_comp_monoidMorphism
    (π_H : ContMDiffMonoidMorphism 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ G G)
    (Δ : Submodule ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    (hΔ : Δ.map (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) π_H 1).toLinearMap ≤ Δ) {γ : ℝ → G}
    (hγ : CMDiff[Icc 0 1] 1 γ)
    (hhor : Manifold.IsHorizontalCurveOn 𝓘(ℝ, E) (leftInvariantDist Δ) γ (Icc 0 1)) :
    Manifold.IsHorizontalCurveOn 𝓘(ℝ, E) (leftInvariantDist Δ) (π_H ∘ γ) (Icc 0 1) := by
  have := ContMDiffMul.of_le (I := 𝓘(ℝ, E)) (G := G) (n := ∞) (m := 1) (by simp)
  rw [Manifold.isHorizontalCurveOn_iff] at hhor ⊢; intro t ht
  have hd_π : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (π_H : G → G) (γ t) :=
    (π_H.contMDiff_toFun.mdifferentiable (by simp)) (γ t)
  rw [mem_leftInvariantDist_iff, Function.comp_apply, mfderivWithin_comp_Icc ht hd_π hγ]
  let X : GroupLieAlgebra 𝓘(ℝ, E) G :=
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((γ t)⁻¹ * ·) (γ t)
      (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc 0 1) t 1)
  have hpush : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) π_H (γ t)
      (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc 0 1) t 1) =
      mulInvariantVectorField (I := 𝓘(ℝ, E))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) π_H 1 X) (π_H (γ t)) := by
    rw [← TauCeti.mulInvariantVectorField_mfderiv_inv_mul (I := 𝓘(ℝ, E))
      (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc 0 1) t 1)]
    exact mfderiv_monoidMorphism_mulInvariantVectorField π_H (γ t) X
  have hinv : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((π_H (γ t))⁻¹ * ·) (π_H (γ t))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) π_H (γ t)
        (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc 0 1) t 1)) :
      GroupLieAlgebra 𝓘(ℝ, E) G) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) π_H 1 X :=
    (congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((π_H (γ t))⁻¹ * ·) (π_H (γ t))) hpush).trans
      (TauCeti.mfderiv_inv_mul_mulInvariantVectorField (I := 𝓘(ℝ, E))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) π_H 1 X) (π_H (γ t)))
  change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((π_H (γ t))⁻¹ * ·) (π_H (γ t))
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) π_H (γ t)
      (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc 0 1) t 1)) :
    GroupLieAlgebra 𝓘(ℝ, E) G) ∈ Δ
  rw [hinv]
  exact hΔ (Submodule.mem_map_of_mem (mem_leftInvariantDist_iff.mp (hhor t ht)))

variable [Bundle.RiemannianBundle (fun x : G ↦ TangentSpace 𝓘(ℝ, E) x)]

omit [FiniteDimensional ℝ E] [T2Space G] in
/-- Length contraction estimate for pushing a `C¹` curve forward by a smooth group endomorphism
under a left-invariant Riemannian metric. -/
lemma pathELength_comp_monoidMorphism_le
    (hL : ∀ (x : G) (a c : TangentSpace 𝓘(ℝ, E) (1 : G)),
      inner ℝ (mulInvariantVectorField (I := 𝓘(ℝ, E)) a x)
        (mulInvariantVectorField (I := 𝓘(ℝ, E)) c x) = inner ℝ a c)
    (π_H : ContMDiffMonoidMorphism 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ G G) {γ : ℝ → G}
    (hγ : CMDiff[Icc 0 1] 1 γ) :
    Manifold.pathELength 𝓘(ℝ, E) (π_H ∘ γ) 0 1 ≤
      ‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) π_H 1‖₊ * Manifold.pathELength 𝓘(ℝ, E) γ 0 1 := by
  have := ContMDiffMul.of_le (I := 𝓘(ℝ, E)) (G := G) (n := ∞) (m := 1) (by simp)
  let P := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) π_H 1
  rw [Manifold.pathELength_eq_lintegral_mfderivWithin_Icc,
    Manifold.pathELength_eq_lintegral_mfderivWithin_Icc,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine setLIntegral_mono' measurableSet_Icc fun t ht ↦ ?_
  have hd_π : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (π_H : G → G) (γ t) :=
    (π_H.contMDiff_toFun.mdifferentiable (by simp)) (γ t)
  let u : TangentSpace 𝓘(ℝ, E) (1 : G) :=
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((γ t)⁻¹ * ·) (γ t) (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc 0 1) t 1)
  have hu_eq : mulInvariantVectorField (I := 𝓘(ℝ, E)) u (γ t) =
      mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc 0 1) t 1 :=
    TauCeti.mulInvariantVectorField_mfderiv_inv_mul (I := 𝓘(ℝ, E)) _
  let w₀ : TangentSpace 𝓘(ℝ, E) (1 : G) := P u
  have hpush : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (π_H ∘ γ) (Icc 0 1) t 1 =
      mulInvariantVectorField (I := 𝓘(ℝ, E)) w₀ (π_H (γ t)) := by
    rw [mfderivWithin_comp_Icc ht hd_π hγ, ← hu_eq]
    exact mfderiv_monoidMorphism_mulInvariantVectorField π_H (γ t) u
  calc ‖mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (π_H ∘ γ) (Icc 0 1) t 1‖ₑ
    _ = ‖mulInvariantVectorField (I := 𝓘(ℝ, E)) w₀ (π_H (γ t))‖ₑ := by rw [hpush]
    _ = ‖P u‖ₑ := (enorm_mulInvariantVectorField_eq hL w₀ (π_H (γ t))).trans
        (enorm_tangentSpace_congr (map_one π_H) (P u))
    _ ≤ ‖P‖ₑ * ‖u‖ₑ := ContinuousLinearMap.le_opENorm P u
    _ = ↑‖P‖₊ * ‖mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc 0 1) t 1‖ₑ := by
      rw [← hu_eq, enorm_mulInvariantVectorField_eq hL u (γ t)]; rfl

omit [FiniteDimensional ℝ E] [T2Space G] in
/-- Sharp operator-norm bound `d_CC(π_H x, π_H y) ≤ ‖dπ_H|_1‖₊ * d_CC(x, y)` whenever `x` and `y`
lie at finite Carnot–Carathéodory distance. -/
theorem carnotCaratheodoryEDist_monoidMorphism_le_of_ne_top
    (hL : ∀ (x : G) (a c : TangentSpace 𝓘(ℝ, E) (1 : G)),
      inner ℝ (mulInvariantVectorField (I := 𝓘(ℝ, E)) a x)
        (mulInvariantVectorField (I := 𝓘(ℝ, E)) c x) = inner ℝ a c)
    (π_H : ContMDiffMonoidMorphism 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ G G)
    (Δ : Submodule ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    (hΔ : Δ.map (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) π_H 1).toLinearMap ≤ Δ)
    {x y : G} (hfin : Manifold.carnotCaratheodoryEDist 𝓘(ℝ, E) (leftInvariantDist Δ) x y ≠ ⊤) :
    Manifold.carnotCaratheodoryEDist 𝓘(ℝ, E) (leftInvariantDist Δ) (π_H x) (π_H y) ≤
      ‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) π_H 1‖₊ *
        Manifold.carnotCaratheodoryEDist 𝓘(ℝ, E) (leftInvariantDist Δ) x y := by
  let P := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) π_H 1
  have hstep : ∀ {γ : ℝ → G}, γ 0 = x → γ 1 = y → CMDiff[Icc 0 1] 1 γ →
      Manifold.IsHorizontalCurveOn 𝓘(ℝ, E) (leftInvariantDist Δ) γ (Icc 0 1) →
      Manifold.carnotCaratheodoryEDist 𝓘(ℝ, E) (leftInvariantDist Δ) (π_H x) (π_H y) ≤
        ‖P‖₊ * Manifold.pathELength 𝓘(ℝ, E) γ 0 1 := fun {γ} h0 h1 hγ hhor ↦ by
    have hπγ : CMDiff[Icc 0 1] 1 (π_H ∘ γ) :=
      (π_H.contMDiff_toFun.of_le (by simp)).comp_contMDiffOn hγ
    exact (Manifold.carnotCaratheodoryEDist_le_pathELength (x := π_H x) (y := π_H y) hπγ
      (isHorizontalCurveOn_comp_monoidMorphism π_H Δ hΔ hγ hhor)
      (by simp [h0]) (by simp [h1]) zero_le_one).trans
      (pathELength_comp_monoidMorphism_le hL π_H hγ)
  by_cases hP : (‖P‖₊ : ℝ≥0∞) = 0
  · obtain ⟨γ, h0, h1, hγ, hhor, _⟩ :=
      Manifold.exists_lt_of_carnotCaratheodoryEDist_lt hfin.lt_top
    exact (hstep h0 h1 hγ hhor).trans (by rw [hP, zero_mul]; exact bot_le)
  · rw [← ENNReal.div_le_iff' hP ENNReal.coe_ne_top]
    refine Manifold.le_carnotCaratheodoryEDist_of_forall_le_pathELength fun γ h0 h1 hγ hhor ↦ ?_
    rw [ENNReal.div_le_iff' hP ENNReal.coe_ne_top]; exact hstep h0 h1 hγ hhor

omit [FiniteDimensional ℝ E] [T2Space G] in
/-- **Forward direction of the Lipschitz projection criterion**: if `dπ_H(Δ) ⊆ Δ`, then for every
left-invariant Riemannian metric on `G`, `π_H` is Lipschitz for `carnotCaratheodoryEDist`. -/
theorem propLip_23_forward
    (hL : ∀ (x : G) (a c : TangentSpace 𝓘(ℝ, E) (1 : G)),
      inner ℝ (mulInvariantVectorField (I := 𝓘(ℝ, E)) a x)
        (mulInvariantVectorField (I := 𝓘(ℝ, E)) c x) = inner ℝ a c)
    (π_H : ContMDiffMonoidMorphism 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ G G)
    (Δ : Submodule ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    (hΔ : Δ.map (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) π_H 1).toLinearMap ≤ Δ) :
    ∃ C : ℝ≥0, ∀ x y : G,
      Manifold.carnotCaratheodoryEDist 𝓘(ℝ, E) (leftInvariantDist Δ) (π_H x) (π_H y) ≤
        C * Manifold.carnotCaratheodoryEDist 𝓘(ℝ, E) (leftInvariantDist Δ) x y := by
  let C : ℝ≥0 := max ‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) π_H 1‖₊ 1
  have hC0 : (C : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (lt_of_lt_of_le zero_lt_one (le_max_right _ _ : (1 : ℝ≥0) ≤ C)).ne'
  refine ⟨C, fun x y ↦ ?_⟩
  by_cases hfin : Manifold.carnotCaratheodoryEDist 𝓘(ℝ, E) (leftInvariantDist Δ) x y = ⊤
  · rw [hfin, ENNReal.mul_top hC0]; exact le_top
  · refine (carnotCaratheodoryEDist_monoidMorphism_le_of_ne_top hL π_H Δ hΔ hfin).trans ?_
    gcongr; exact_mod_cast le_max_left ‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) π_H 1‖₊ 1

end ForwardDirection

section ConverseDirection

private lemma exists_linearFunctional_vanishing_on
    {V : Type*} [AddCommGroup V] [Module ℝ V] (Δ : Submodule ℝ V) {w₁ : V} (hw₁ : w₁ ∉ Δ) :
    ∃ ℓ : V →ₗ[ℝ] ℝ, (∀ v ∈ Δ, ℓ v = 0) ∧ ℓ w₁ = 1 := by
  let q : V ⧸ Δ := Submodule.mkQ Δ w₁
  have hq : q ≠ 0 := fun h0 ↦ hw₁ ((Submodule.Quotient.mk_eq_zero Δ).mp h0)
  let j := LinearMap.toSpanSingleton ℝ (V ⧸ Δ) q
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective j
    (LinearMap.ker_eq_bot.mpr fun _ _ hab ↦ smul_left_injective ℝ hq hab)
  exact ⟨p.comp (Submodule.mkQ Δ),
    fun v hv ↦ by simp [LinearMap.comp_apply, (Submodule.Quotient.mk_eq_zero Δ).mpr hv],
    by simpa [j, q] using LinearMap.congr_fun hp 1⟩

private lemma monoidMorphism_comp_mulInvariantIntegralCurve
    [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G] (π_H : ContMDiffMonoidMorphism 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ G G)
    (w : GroupLieAlgebra 𝓘(ℝ, E) G) (t : ℝ) :
    π_H (mulInvariantIntegralCurve (I := 𝓘(ℝ, E)) (G := G) w 1 t) =
      mulInvariantIntegralCurve (I := 𝓘(ℝ, E)) (G := G)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) π_H 1 w) 1 t := by
  let w₁ : GroupLieAlgebra 𝓘(ℝ, E) G := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) π_H 1 w
  let α := mulInvariantIntegralCurve (I := 𝓘(ℝ, E)) (G := G) w 1
  have hcurve : IsMIntegralCurve (π_H ∘ α) (mulInvariantVectorField (I := 𝓘(ℝ, E)) w₁) := by
    rw [isMIntegralCurve_iff_isMIntegralCurveOn]
    exact IsMIntegralCurveOn.map_of_mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (f := (π_H : G → G))
      (V := mulInvariantVectorField (I := 𝓘(ℝ, E)) w)
      (W := mulInvariantVectorField (I := 𝓘(ℝ, E)) w₁) (γ := α) (s := univ)
      (fun s _ ↦ (π_H.contMDiff_toFun.mdifferentiable (by simp)) (α s))
      (fun s _ ↦ mfderiv_monoidMorphism_mulInvariantVectorField π_H (α s) w)
      ((isMIntegralCurve_mulInvariantIntegralCurve (I := 𝓘(ℝ, E)) (G := G) w 1).isMIntegralCurveOn
        univ)
  exact congrFun (eq_mulInvariantIntegralCurve (I := 𝓘(ℝ, E)) (G := G) w₁ 1
    (by simp [α, mulInvariantIntegralCurve_zero]) hcurve) t

variable [Bundle.RiemannianBundle (fun x : G ↦ TangentSpace 𝓘(ℝ, E) x)]

private lemma carnotCaratheodoryEDist_one_mulInvariantIntegralCurve_le
    [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G]
    (hL : ∀ (x : G) (a c : TangentSpace 𝓘(ℝ, E) (1 : G)),
      inner ℝ (mulInvariantVectorField (I := 𝓘(ℝ, E)) a x)
        (mulInvariantVectorField (I := 𝓘(ℝ, E)) c x) = inner ℝ a c)
    {Δ : Submodule ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)} {w : TangentSpace 𝓘(ℝ, E) (1 : G)}
    (hw : w ∈ Δ) {t : ℝ} (ht : 0 ≤ t) :
    Manifold.carnotCaratheodoryEDist 𝓘(ℝ, E) (leftInvariantDist Δ) 1
        (mulInvariantIntegralCurve (I := 𝓘(ℝ, E)) (G := G) w 1 t) ≤
      ‖w‖ₑ * ENNReal.ofReal t := by
  let α := mulInvariantIntegralCurve (I := 𝓘(ℝ, E)) (G := G) w 1
  have hα_smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ α := contMDiff_mulInvariantIntegralCurve w 1
  have hα_deriv := mfderiv_mulInvariantIntegralCurve_one (E := E) (G := G) w
  have hα_hor : Manifold.IsHorizontalCurve 𝓘(ℝ, E) (leftInvariantDist Δ) α := by
    rw [Manifold.isHorizontalCurve_iff]
    exact fun s ↦ hα_deriv s ▸ mulInvariantVectorField_mem_leftInvariantDist hw (α s)
  refine (Manifold.carnotCaratheodoryEDist_le_pathELength (I := 𝓘(ℝ, E)) (D := leftInvariantDist Δ)
    (hα_smooth.of_le (by simp)).contMDiffOn
    (hα_hor.isHorizontalCurveOn (hα_smooth.mdifferentiable (by simp)) (Icc 0 t))
    (mulInvariantIntegralCurve_zero w 1) rfl ht).trans_eq ?_
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
  rw [setLIntegral_congr_fun (g := fun _ ↦ ‖w‖ₑ) measurableSet_Icc fun s _ ↦ by
    dsimp only [α]
    rw [hα_deriv s, enorm_mulInvariantVectorField_eq hL]]
  rw [setLIntegral_const, Real.volume_Icc, sub_zero]

/-- **Converse direction of the Lipschitz projection criterion**: if `π_H` is Lipschitz for
`carnotCaratheodoryEDist` under some left-invariant Riemannian metric on `G`, then `dπ_H(Δ) ⊆ Δ`. -/
theorem propLip_23_converse
    (hL : ∀ (x : G) (a c : TangentSpace 𝓘(ℝ, E) (1 : G)),
      inner ℝ (mulInvariantVectorField (I := 𝓘(ℝ, E)) a x)
        (mulInvariantVectorField (I := 𝓘(ℝ, E)) c x) = inner ℝ a c)
    (π_H : ContMDiffMonoidMorphism 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ G G)
    (Δ : Submodule ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)) (L : ℝ≥0)
    (hLip : ∀ x y : G,
      Manifold.carnotCaratheodoryEDist 𝓘(ℝ, E) (leftInvariantDist Δ) (π_H x) (π_H y) ≤
        L * Manifold.carnotCaratheodoryEDist 𝓘(ℝ, E) (leftInvariantDist Δ) x y) :
    Δ.map (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) π_H 1).toLinearMap ≤ Δ := by
  have : LieGroup 𝓘(ℝ, E) 3 G := LieGroup.of_le
    (show ((3 : ℕ∞) : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) from WithTop.coe_le_coe.mpr le_top)
  have : LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G := LieGroup.minSmoothness_of_isRCLikeNormedField
  have := ContMDiffMul.of_le (I := 𝓘(ℝ, E)) (G := G) (n := ∞) (m := 1) (by simp)
  have : IsContinuousRiemannianBundle E (fun x : G ↦ TangentSpace 𝓘(ℝ, E) x) :=
    isContinuousRiemannianBundle_of_leftInvariant hL
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  by_contra hnot
  obtain ⟨w, hw, hw₁_not⟩ :
      ∃ w : TangentSpace 𝓘(ℝ, E) (1 : G), w ∈ Δ ∧ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) π_H 1 w ∉ Δ := by
    by_contra hall; push Not at hall; exact hnot (by rintro _ ⟨w, hw, rfl⟩; exact hall w hw)
  let w₁ : TangentSpace 𝓘(ℝ, E) (1 : G) := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) π_H 1 w
  obtain ⟨ℓ₀, hℓ₀_Δ, hℓ₀_w₁⟩ := exists_linearFunctional_vanishing_on Δ hw₁_not
  let ℓ : E →L[ℝ] ℝ := (ℓ₀ : E →ₗ[ℝ] ℝ).toContinuousLinearMap
  have hℓ_Δ : ∀ v ∈ Δ, ℓ v = 0 := hℓ₀_Δ
  have hℓ_w₁ : ℓ w₁ = 1 := hℓ₀_w₁
  let e := extChartAt 𝓘(ℝ, E) (1 : G)
  let η : G → ℝ := fun g ↦ ℓ (e g)
  have hη_smoothOn : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ η e.source := by
    have he : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e (chartAt E (1 : G)).source := contMDiffOn_extChartAt
    rw [← extChartAt_source 𝓘(ℝ, E) (1 : G)] at he; exact ℓ.contDiff.contMDiff.comp_contMDiffOn he
  have hη_at_one : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ η 1 :=
    hη_smoothOn.contMDiffAt (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (1 : G))
  let φ : GroupLieAlgebra 𝓘(ℝ, E) G → G → ℝ := fun v g ↦
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) η g (mulInvariantVectorField (I := 𝓘(ℝ, E)) v g)
  have hφ_one : ∀ v : GroupLieAlgebra 𝓘(ℝ, E) G, φ v 1 = ℓ v := fun v ↦ by
    let γv := mulInvariantIntegralCurve (I := 𝓘(ℝ, E)) (G := G) v 1
    have hγv_d : HasDerivAt (η ∘ γv) (ℓ v) 0 := ℓ.hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_extChartAt_mulInvariantIntegralCurve_zero (I := 𝓘(ℝ, E)) (G := G) v)
    have hγv_0 : γv 0 = 1 := mulInvariantIntegralCurve_zero v 1
    have hγv_mfd : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γv 0 1 : E) = v :=
      (congrArg (fun x : TangentSpace 𝓘(ℝ, E) (γv 0) ↦ (x : E))
        (mfderiv_mulInvariantIntegralCurve_one v 0)).trans
        ((congrArg (fun g : G ↦ (mulInvariantVectorField (I := 𝓘(ℝ, E)) v g : E)) hγv_0).trans
          (mulInvariantVectorField_one v))
    have hcomp := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, ℝ))
      (f := γv) (g := η) (0 : ℝ) (hη_at_one.mdifferentiableAt (by simp))
      (isMIntegralCurve_mulInvariantIntegralCurve (I := 𝓘(ℝ, E)) (G := G) v 1 0).mdifferentiableAt
      hγv_0 (1 : ℝ)
    have h1 : φ v 1 = (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) η 1 : E →L[ℝ] ℝ) v := by
      simp only [φ, mulInvariantVectorField_one]; rfl
    have h2 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) η 1 : E →L[ℝ] ℝ) v =
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (η ∘ γv) 0 1 : ℝ) :=
      (congrArg (fun x : E ↦ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) η 1 : E →L[ℝ] ℝ) x) hγv_mfd.symm).trans
        hcomp.symm
    have h3 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (η ∘ γv) 0 1 : ℝ) = deriv (η ∘ γv) 0 := by
      rw [mfderiv_eq_fderiv]; rfl
    exact h1.trans (h2.trans (h3.trans hγv_d.deriv))
  have hφ_cont : ∀ v : GroupLieAlgebra 𝓘(ℝ, E) G, ContinuousAt (φ v) 1 := fun v ↦
    (continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous).continuousAt.comp
      ((hη_at_one.contMDiffAt_tangentMap (m := 0) (by simp)).continuousAt.comp
        (contMDiff_mulInvariantVectorField_infty (I := 𝓘(ℝ, E)) (G := G) v).continuous.continuousAt)
  let M : ℝ := (L : ℝ) * ‖w‖ + 1; have hM_pos : 0 < M := by positivity
  let ε : ℝ := 1 / (4 * M); have hε_pos : 0 < ε := by positivity
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) (1 : G)) :=
    inferInstanceAs (FiniteDimensional ℝ E)
  let Δ₁ : Submodule ℝ (TangentSpace 𝓘(ℝ, E) (1 : G)) := Δ; let k := Module.finrank ℝ Δ₁
  let u : OrthonormalBasis (Fin k) ℝ Δ₁ := stdOrthonormalBasis ℝ Δ₁
  let ui (i : Fin k) : TangentSpace 𝓘(ℝ, E) (1 : G) := u i
  let s : Set G := e.source ∩ ⋂ i : Fin k, {g : G | |φ (ui i) g| < ε / (k + 1)}
  have hs_mem : s ∈ 𝓝 (1 : G) := Filter.inter_mem
    (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (1 : G))
    (Filter.iInter_mem.mpr fun i ↦ (hφ_cont (ui i)).preimage_mem_nhds
      ((isOpen_lt continuous_abs continuous_const).mem_nhds <| by
        rw [Set.mem_ofPred_eq, hφ_one, hℓ_Δ _ (u i).2, abs_zero]; positivity))
  have hη_bound : ∀ g ∈ s, ∀ v ∈ leftInvariantDist Δ g,
      ‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) η g v‖ₑ ≤ ENNReal.ofReal ε * ‖v‖ₑ := fun g hg v hv ↦ by
    let v₀ : TangentSpace 𝓘(ℝ, E) (1 : G) := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g⁻¹ * ·) g v
    have hv₀_mem : v₀ ∈ Δ₁ := mem_leftInvariantDist_iff.mp hv
    have hv_eq : v = mulInvariantVectorField (I := 𝓘(ℝ, E)) v₀ g :=
      (TauCeti.mulInvariantVectorField_mfderiv_inv_mul (I := 𝓘(ℝ, E)) v).symm
    have hv₀_exp : v₀ = ∑ i : Fin k, inner ℝ (u i) ⟨v₀, hv₀_mem⟩ • ui i := by
      simpa [OrthonormalBasis.repr_apply_apply, ui] using
        congrArg Subtype.val (u.sum_repr ⟨v₀, hv₀_mem⟩).symm
    have hφ_exp : φ v₀ g = ∑ i : Fin k, inner ℝ (u i) ⟨v₀, hv₀_mem⟩ * φ (ui i) g := by
      conv_lhs => rw [hv₀_exp]
      have hvf : mulInvariantVectorField (I := 𝓘(ℝ, E))
          (∑ i : Fin k, inner ℝ (u i) ⟨v₀, hv₀_mem⟩ • ui i) g =
          ∑ i : Fin k, inner ℝ (u i) ⟨v₀, hv₀_mem⟩ •
            mulInvariantVectorField (I := 𝓘(ℝ, E)) (ui i) g := by
        simp only [GroupLieAlgebra.mulInvariantVectorField_apply, map_sum, map_smul]; rfl
      simp only [φ, hvf, map_sum, map_smul]; rfl
    have habs_le : |φ v₀ g| ≤ ε * ‖v₀‖ := by
      rw [hφ_exp]
      calc |∑ i : Fin k, inner ℝ (u i) ⟨v₀, hv₀_mem⟩ * φ (ui i) g|
        _ ≤ ∑ i : Fin k, |inner ℝ (u i) ⟨v₀, hv₀_mem⟩| * |φ (ui i) g| := by
          simpa [abs_mul] using Finset.abs_sum_le_sum_abs
            (fun i : Fin k ↦ inner ℝ (u i) ⟨v₀, hv₀_mem⟩ * φ (ui i) g) Finset.univ
        _ ≤ ∑ _i : Fin k, ‖v₀‖ * (ε / (k + 1)) := Finset.sum_le_sum fun i _ ↦
          mul_le_mul (by simpa [u.orthonormal.1 i] using abs_real_inner_le_norm (u i) ⟨v₀, hv₀_mem⟩)
            (Set.mem_iInter.mp hg.2 i).le (abs_nonneg _) (norm_nonneg _)
        _ = ((k : ℝ) / (k + 1)) * (ε * ‖v₀‖) := by simp; ring
        _ ≤ ε * ‖v₀‖ := mul_le_of_le_one_left (by positivity)
          ((div_le_one (by positivity)).mpr (by linarith))
    have hfrom : NormedSpace.fromTangentSpace (η g) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) η g v) = φ v₀ g := by
      rw [hv_eq]; rfl
    rw [← (by rw [hv_eq, enorm_mulInvariantVectorField_eq hL] : ‖v₀‖ₑ = ‖v‖ₑ),
      eNorm_tangentSpace_vectorSpace, hfrom, Real.eNorm_eq_ofReal_abs, ← ofReal_norm,
      ← ENNReal.ofReal_mul hε_pos.le]
    exact ENNReal.ofReal_le_ofReal habs_le
  obtain ⟨c, hc_pos, hc_sub⟩ := setOfPred_riemannianEDist_lt_subset_nhds (I := 𝓘(ℝ, E)) hs_mem
  have hcurve_bound : ∀ γ : ℝ → G, γ 0 = 1 → CMDiff[Icc 0 1] 1 γ →
      Manifold.IsHorizontalCurveOn 𝓘(ℝ, E) (leftInvariantDist Δ) γ (Icc 0 1) →
      Manifold.pathELength 𝓘(ℝ, E) γ 0 1 < c →
      ‖η (γ 1) - η 1‖ₑ ≤ ENNReal.ofReal ε * Manifold.pathELength 𝓘(ℝ, E) γ 0 1 := by
    intro γ hγ0 hγ_c1 hγ_hor hγ_len
    have hγ_mem : ∀ τ ∈ Icc (0 : ℝ) 1, γ τ ∈ s := fun τ hτ ↦ hc_sub <|
      ((Manifold.riemannianEDist_le_pathELength (hγ_c1.mono (Icc_subset_Icc le_rfl hτ.2))
        hγ0 rfl hτ.1).trans (Manifold.pathELength_mono le_rfl hτ.2)).trans_lt hγ_len
    have hηγ_c1 : ContDiffOn ℝ 1 (η ∘ γ) (Icc 0 1) := contMDiffOn_iff_contDiffOn.mp <|
      (hη_smoothOn.of_le (by simp)).comp hγ_c1 (fun τ hτ ↦ (hγ_mem τ hτ).1)
    rw [← hγ0]
    calc ‖η (γ 1) - η (γ 0)‖ₑ
      _ ≤ ∫⁻ τ in Icc 0 1, ‖derivWithin (η ∘ γ) (Icc 0 1) τ‖ₑ :=
        eNorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hηγ_c1 zero_le_one
      _ = ∫⁻ τ in Icc 0 1, ‖mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (η ∘ γ) (Icc 0 1) τ 1‖ₑ :=
        setLIntegral_congr_fun measurableSet_Icc fun τ _ ↦ by
          rw [eNorm_tangentSpace_vectorSpace, mfderivWithin_eq_fderivWithin,
            ← fderivWithin_derivWithin]; rfl
      _ ≤ ∫⁻ τ in Icc 0 1, ENNReal.ofReal ε * ‖mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc 0 1) τ 1‖ₑ := by
        refine setLIntegral_mono' measurableSet_Icc fun τ hτ ↦ ?_
        have hη_md := (hη_smoothOn.contMDiffAt ((isOpen_extChartAt_source (1 : G)).mem_nhds
          (hγ_mem τ hτ).1)).mdifferentiableAt (by simp)
        rw [mfderivWithin_comp_Icc hτ hη_md hγ_c1]
        exact hη_bound (γ τ) (hγ_mem τ hτ) _ ((Manifold.isHorizontalCurveOn_iff.mp hγ_hor) τ hτ)
      _ = ENNReal.ofReal ε * Manifold.pathELength 𝓘(ℝ, E) γ 0 1 := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          Manifold.pathELength_eq_lintegral_mfderivWithin_Icc]
  let α := mulInvariantIntegralCurve (I := 𝓘(ℝ, E)) (G := G) w 1
  let β := mulInvariantIntegralCurve (I := 𝓘(ℝ, E)) (G := G) w₁ 1
  have hηβ_deriv : HasDerivAt (η ∘ β) 1 0 := by
    have h := ℓ.hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_extChartAt_mulInvariantIntegralCurve_zero (I := 𝓘(ℝ, E)) (G := G) w₁)
    rw [hℓ_w₁] at h; exact h
  have hslope : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ * (η (β t) - η 1)) (𝓝[≠] 0) (𝓝 1) := by
    have h0 : β 0 = 1 := mulInvariantIntegralCurve_zero w₁ 1
    simpa [Function.comp_apply, slope_def_field, h0, div_eq_inv_mul] using
      hasDerivAt_iff_tendsto_slope_zero.mp hηβ_deriv
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhdsWithin_iff.mp
    (hslope.eventually (Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)))
  let t : ℝ := min (δ₁ / 2) ((c : ℝ) / (2 * M))
  have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
  have ht_bound : M * t < (c : ℝ) := by
    have hmul : M * t ≤ (c : ℝ) / 2 := (mul_le_mul_of_nonneg_left (min_le_right _ _)
      hM_pos.le).trans_eq (by field_simp [hM_pos.ne'])
    have hc_real : (0 : ℝ) < (c : ℝ) := hc_pos; linarith
  have hlower_real : t / 2 ≤ |η (β t) - η 1| := by
    have ht_mem : (1 / 2 : ℝ) < t⁻¹ * (η (β t) - η 1) := hδ₁
      ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
          exact (min_le_left _ _).trans_lt (by linarith), ht_pos.ne'⟩
    have hmul := mul_lt_mul_of_pos_left ht_mem ht_pos
    rw [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul] at hmul
    exact (by linarith : t / 2 ≤ η (β t) - η 1).trans (le_abs_self _)
  have hcc_lt : Manifold.carnotCaratheodoryEDist 𝓘(ℝ, E) (leftInvariantDist Δ) 1 (β t) <
      ENNReal.ofReal (M * t) := by
    calc Manifold.carnotCaratheodoryEDist 𝓘(ℝ, E) (leftInvariantDist Δ) 1 (β t)
      _ = Manifold.carnotCaratheodoryEDist 𝓘(ℝ, E) (leftInvariantDist Δ) (π_H 1) (π_H (α t)) := by
        rw [map_one π_H, monoidMorphism_comp_mulInvariantIntegralCurve]
      _ ≤ L * Manifold.carnotCaratheodoryEDist 𝓘(ℝ, E) (leftInvariantDist Δ) 1 (α t) := hLip 1 (α t)
      _ ≤ L * (‖w‖ₑ * ENNReal.ofReal t) := mul_le_mul_right
        (carnotCaratheodoryEDist_one_mulInvariantIntegralCurve_le hL hw ht_pos.le) _
      _ = ENNReal.ofReal ((L : ℝ) * ‖w‖ * t) := by
        rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (norm_nonneg w),
          ← ENNReal.ofReal_mul (NNReal.coe_nonneg L), mul_assoc]
      _ < ENNReal.ofReal (M * t) := (ENNReal.ofReal_lt_ofReal_iff (mul_pos hM_pos ht_pos)).mpr
        (by dsimp only [M]; nlinarith)
  obtain ⟨γ, hγ0, hγ1, hγ_c1, hγ_hor, hγ_len⟩ :=
    Manifold.exists_lt_of_carnotCaratheodoryEDist_lt hcc_lt
  have hγ_lt_c : Manifold.pathELength 𝓘(ℝ, E) γ 0 1 < c := hγ_len.trans <| by
    rw [← ENNReal.ofReal_coe_nnreal]; exact (ENNReal.ofReal_lt_ofReal_iff hc_pos).mpr ht_bound
  have hcontra : ENNReal.ofReal (t / 2) ≤ ENNReal.ofReal (t / 4) := by
    calc ENNReal.ofReal (t / 2)
      _ ≤ ‖η (β t) - η 1‖ₑ := by
        rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal hlower_real
      _ = ‖η (γ 1) - η 1‖ₑ := by rw [hγ1]
      _ ≤ ENNReal.ofReal ε * Manifold.pathELength 𝓘(ℝ, E) γ 0 1 :=
        hcurve_bound γ hγ0 hγ_c1 hγ_hor hγ_lt_c
      _ ≤ ENNReal.ofReal ε * ENNReal.ofReal (M * t) := mul_le_mul_right hγ_len.le _
      _ = ENNReal.ofReal (t / 4) := by
        rw [← ENNReal.ofReal_mul hε_pos.le]; congr 1; dsimp only [ε]; field_simp [hM_pos.ne']
  have hreal : t / 2 ≤ t / 4 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcontra; linarith

end ConverseDirection

/-- **Lipschitz projection criterion**: for a smooth group endomorphism `π_H` of a
finite-dimensional Lie group `G` and a Lie algebra subspace `Δ`, invariance `dπ_H(Δ) ⊆ Δ` is
equivalent to `π_H` being Lipschitz with respect to every Carnot–Carathéodory extended distance
induced by `leftInvariantDist Δ` and a left-invariant Riemannian metric on `G`. -/
theorem propLip_23 (π_H : ContMDiffMonoidMorphism 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ G G)
    (Δ : Submodule ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)) :
    Δ.map (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) π_H 1).toLinearMap ≤ Δ ↔
      ∀ (b : TangentSpace 𝓘(ℝ, E) (1 : G) →L[ℝ] TangentSpace 𝓘(ℝ, E) (1 : G) →L[ℝ] ℝ)
        (hsymm : ∀ v w, b v w = b w v) (hpos : ∀ v, v ≠ 0 → 0 < b v v),
        let _ : Bundle.RiemannianBundle (fun x : G ↦ TangentSpace 𝓘(ℝ, E) x) :=
          ⟨(TauCeti.leftInvariantMetric (I := 𝓘(ℝ, E)) (m := ∞) (n := ∞) (by simp)
            b hsymm hpos).toRiemannianMetric⟩
        ∃ C : ℝ≥0, ∀ x y : G,
          Manifold.carnotCaratheodoryEDist 𝓘(ℝ, E) (leftInvariantDist Δ) (π_H x) (π_H y) ≤
            C * Manifold.carnotCaratheodoryEDist 𝓘(ℝ, E) (leftInvariantDist Δ) x y := by
  constructor
  · intro hΔ b hsymm hpos
    let _ : Bundle.RiemannianBundle (fun x : G ↦ TangentSpace 𝓘(ℝ, E) x) :=
      ⟨(TauCeti.leftInvariantMetric (I := 𝓘(ℝ, E)) (m := ∞) (n := ∞) (by simp)
        b hsymm hpos).toRiemannianMetric⟩
    exact propLip_23_forward (TauCeti.inner_mulInvariantVectorField_leftInvariantMetric
      (I := 𝓘(ℝ, E)) (m := ∞) (n := ∞) (by simp) b hsymm hpos) π_H Δ hΔ
  · intro hall
    obtain ⟨b, hsymm, hpos⟩ := exists_leftInvariantInnerForm (E := E) (G := G)
    let _ : Bundle.RiemannianBundle (fun x : G ↦ TangentSpace 𝓘(ℝ, E) x) :=
      ⟨(TauCeti.leftInvariantMetric (I := 𝓘(ℝ, E)) (m := ∞) (n := ∞) (by simp)
        b hsymm hpos).toRiemannianMetric⟩
    obtain ⟨L, hLip⟩ := hall b hsymm hpos
    exact propLip_23_converse (TauCeti.inner_mulInvariantVectorField_leftInvariantMetric
      (I := 𝓘(ℝ, E)) (m := ∞) (n := ∞) (by simp) b hsymm hpos) π_H Δ L hLip

/-- Automatic-smoothness corollary of `propLip_23` for an arbitrary continuous group endomorphism
`π_H : G →ₜ* G`. -/
theorem propLip_23_of_continuousMonoidHom (π_H : G →ₜ* G)
    (Δ : Submodule ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)) :
    Δ.map (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) π_H 1).toLinearMap ≤ Δ ↔
      ∀ (b : TangentSpace 𝓘(ℝ, E) (1 : G) →L[ℝ] TangentSpace 𝓘(ℝ, E) (1 : G) →L[ℝ] ℝ)
        (hsymm : ∀ v w, b v w = b w v) (hpos : ∀ v, v ≠ 0 → 0 < b v v),
        let _ : Bundle.RiemannianBundle (fun x : G ↦ TangentSpace 𝓘(ℝ, E) x) :=
          ⟨(TauCeti.leftInvariantMetric (I := 𝓘(ℝ, E)) (m := ∞) (n := ∞) (by simp)
            b hsymm hpos).toRiemannianMetric⟩
        ∃ C : ℝ≥0, ∀ x y : G,
          Manifold.carnotCaratheodoryEDist 𝓘(ℝ, E) (leftInvariantDist Δ) (π_H x) (π_H y) ≤
            C * Manifold.carnotCaratheodoryEDist 𝓘(ℝ, E) (leftInvariantDist Δ) x y := by
  let φ := π_H.toContMDiffMonoidMorphism 𝓘(ℝ, E) 𝓘(ℝ, E)
  have hcoe : (φ : G → G) = (π_H : G → G) :=
    ContinuousMonoidHom.coe_toContMDiffMonoidMorphism (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) π_H
  have hres := propLip_23 φ Δ; rw [hcoe] at hres; exact hres

/-- Finite metric-space corollary of `propLip_23`: when the Carnot–Carathéodory extended distance
induced by a left-invariant Riemannian metric is everywhere finite, `dπ_H(Δ) ⊆ Δ` is equivalent
to `π_H` being `LipschitzWith` on `Manifold.WithCarnotCaratheodory 𝓘(ℝ, E) G (leftInvariantDist Δ)`.
-/
theorem propLip_23_lipschitzWith_of_ne_top
    [Bundle.RiemannianBundle (fun x : G ↦ TangentSpace 𝓘(ℝ, E) x)]
    (hL : ∀ (x : G) (a c : TangentSpace 𝓘(ℝ, E) (1 : G)),
      inner ℝ (mulInvariantVectorField (I := 𝓘(ℝ, E)) a x)
        (mulInvariantVectorField (I := 𝓘(ℝ, E)) c x) = inner ℝ a c)
    (π_H : ContMDiffMonoidMorphism 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ G G)
    (Δ : Submodule ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    (hfin : ∀ x y : G,
      Manifold.carnotCaratheodoryEDist 𝓘(ℝ, E) (leftInvariantDist Δ) x y ≠ ⊤) :
    have : IsContinuousRiemannianBundle E (fun x : G ↦ TangentSpace 𝓘(ℝ, E) x) :=
      isContinuousRiemannianBundle_of_leftInvariant hL
    have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
    let _ : EMetricSpace G := EMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) G
    let _ : MetricSpace (Manifold.WithCarnotCaratheodory 𝓘(ℝ, E) G (leftInvariantDist Δ)) :=
      Manifold.WithCarnotCaratheodory.metricSpaceOfNeTop hfin
    Δ.map (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) π_H 1).toLinearMap ≤ Δ ↔
      ∃ C : ℝ≥0, LipschitzWith C
        (fun x : Manifold.WithCarnotCaratheodory 𝓘(ℝ, E) G (leftInvariantDist Δ) ↦
          (Manifold.WithCarnotCaratheodory.toCC (π_H x.ofCC) :
            Manifold.WithCarnotCaratheodory 𝓘(ℝ, E) G (leftInvariantDist Δ))) := by
  have : IsContinuousRiemannianBundle E (fun x : G ↦ TangentSpace 𝓘(ℝ, E) x) :=
    isContinuousRiemannianBundle_of_leftInvariant hL
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let _ : EMetricSpace G := EMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) G
  let _ : MetricSpace (Manifold.WithCarnotCaratheodory 𝓘(ℝ, E) G (leftInvariantDist Δ)) :=
    Manifold.WithCarnotCaratheodory.metricSpaceOfNeTop hfin
  constructor
  · intro hΔ; refine ⟨‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) π_H 1‖₊, fun x y ↦ ?_⟩
    simpa only [Manifold.WithCarnotCaratheodory.edist_eq,
      Manifold.WithCarnotCaratheodory.ofCC_toCC] using
      carnotCaratheodoryEDist_monoidMorphism_le_of_ne_top hL π_H Δ hΔ (hfin x.ofCC y.ofCC)
  · rintro ⟨C, hC⟩; refine propLip_23_converse hL π_H Δ C fun x y ↦ ?_
    simpa only [Manifold.WithCarnotCaratheodory.edist_toCC] using
      hC (Manifold.WithCarnotCaratheodory.toCC x) (Manifold.WithCarnotCaratheodory.toCC y)

end PropLip23

end Papers.arxiv_2205_02086
