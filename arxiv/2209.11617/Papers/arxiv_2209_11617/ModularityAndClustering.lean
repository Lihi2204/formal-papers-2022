module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Jokić, Piet Van Mieghem, "Linear
   Clustering Process on Networks", arXiv:2209.11617 (v1), https://arxiv.org/abs/2209.11617.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_11617.Defs
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Bernoulli

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Modularity, SSBM, Spectral Relabeling, and Clustering Algorithms

Formalization of Sections 2.1, 2.2, 4, and Appendix A.1–A.2 of `arXiv:2209.11617v1` (with
repaired conjugation `R * M * Rᵀ` and repaired split modularity `p_r + q_{r+1}` in Algorithm 1).
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory SimpleGraph
open scoped Topology

namespace Papers.arxiv_2209_11617

private lemma sum_perm_prod {V : Type*} [Fintype V] (σ : Equiv.Perm V) (f : V → V → ℝ) :
    ∑ i : V, ∑ j : V, f (σ i) (σ j) = ∑ i : V, ∑ j : V, f i j := by
  rw [Equiv.sum_comp σ (fun i ↦ ∑ j : V, f i (σ j))]
  exact Finset.sum_congr rfl fun i _ ↦ Equiv.sum_comp σ (fun j ↦ f i j)

private lemma sum_filter_prod {V : Type*} [Fintype V] (f : V → V → ℝ)
    (p q : V → Prop) [DecidablePred p] [DecidablePred q] :
    ∑ i : V, ∑ j : V, f i j * (if p i ∧ q j then 1 else 0) =
      ∑ i ∈ Finset.univ.filter p, ∑ j ∈ Finset.univ.filter q, f i j := by
  rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : p i <;> simp [hi, Finset.sum_filter]

section NetworkModularity

/-- Cluster co-membership matrix `C` from `\eqref{Modularity_matrix_C}`. -/
def modularityMatrixC {V C : Type*} [DecidableEq C] (c : V → C) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ if c i = c j then 1 else 0
theorem modularityMatrixC_def {V C : Type*} [DecidableEq C] (c : V → C) :
    modularityMatrixC c = Matrix.of fun i j ↦ if c i = c j then 1 else 0 := by rfl
@[simp] theorem modularityMatrixC_apply {V C : Type*} [DecidableEq C] (c : V → C) (i j : V) :
    modularityMatrixC c i j = if c i = c j then 1 else 0 := by rfl
theorem isSymm_modularityMatrixC {V C : Type*} [DecidableEq C] (c : V → C) :
    (modularityMatrixC c).IsSymm := by ext i j; simp [eq_comm]

variable {V C : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The `N × N` modularity matrix `M = A - (2L)⁻¹ d dᵀ` of `G`. -/
noncomputable def modularityMatrix : Matrix V V ℝ :=
  G.adjMatrix ℝ - (2 * (G.edgeFinset.card : ℝ))⁻¹ •
    Matrix.vecMulVec (fun i ↦ (G.degree i : ℝ)) (fun i ↦ (G.degree i : ℝ))
theorem modularityMatrix_def :
    modularityMatrix G = G.adjMatrix ℝ - (2 * (G.edgeFinset.card : ℝ))⁻¹ •
      Matrix.vecMulVec (fun i ↦ (G.degree i : ℝ)) (fun i ↦ (G.degree i : ℝ)) := by rfl
@[simp] theorem modularityMatrix_apply (i j : V) :
    modularityMatrix G i j = G.adjMatrix ℝ i j -
      (G.degree i : ℝ) * (G.degree j : ℝ) / (2 * (G.edgeFinset.card : ℝ)) := by
  simp only [modularityMatrix_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply, div_eq_mul_inv]; ring
theorem isSymm_modularityMatrix : (modularityMatrix G).IsSymm := by
  ext i j; simp [modularityMatrix_apply, G.adj_comm, mul_comm]
theorem isHermitian_modularityMatrix : (modularityMatrix G).IsHermitian :=
  isSymm_modularityMatrix G

@[simp] theorem modularityMatrix_mulVec_one : modularityMatrix G *ᵥ (1 : V → ℝ) = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, modularityMatrix_apply,
    Pi.zero_apply, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div]
  have hdeg : ∑ j : V, G.adjMatrix ℝ i j = (G.degree i : ℝ) := by
    simpa [Matrix.mulVec, dotProduct] using
      G.adjMatrix_mulVec_const_apply (α := ℝ) (a := (1 : ℝ)) (v := i)
  have hsum : ∑ v : V, (G.degree v : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [hdeg, hsum]
  by_cases hL : G.edgeFinset.card = 0
  · have hz : ∑ w : V, G.degree w = 0 := by rw [G.sum_degrees_eq_twice_card_edges, hL, mul_zero]
    simp [Finset.sum_eq_zero_iff.mp hz i (Finset.mem_univ i), hL]
  · field_simp [mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hL)]; ring

theorem sum_modularityMatrix : ∑ i : V, ∑ j : V, modularityMatrix G i j = 0 := by
  have h : ∑ i : V, (modularityMatrix G *ᵥ (1 : V → ℝ)) i = 0 := by simp
  simpa [Matrix.mulVec, dotProduct] using h

/-- Newman–Girvan network modularity `\eqref{Eq_modularity}` for cluster map `c : V → C`. -/
noncomputable def modularity [DecidableEq C] (c : V → C) : ℝ :=
  (2 * (G.edgeFinset.card : ℝ))⁻¹ * ∑ i : V, ∑ j : V,
    (G.adjMatrix ℝ i j -
      (G.degree i : ℝ) * (G.degree j : ℝ) / (2 * (G.edgeFinset.card : ℝ))) *
      (if c i = c j then 1 else 0)
theorem modularity_def [DecidableEq C] (c : V → C) :
    modularity G c = (2 * (G.edgeFinset.card : ℝ))⁻¹ * ∑ i : V, ∑ j : V,
      (G.adjMatrix ℝ i j -
        (G.degree i : ℝ) * (G.degree j : ℝ) / (2 * (G.edgeFinset.card : ℝ))) *
        (if c i = c j then 1 else 0) := by rfl
theorem modularity_eq_sum_modularityMatrix [DecidableEq C] (c : V → C) :
    modularity G c = (2 * (G.edgeFinset.card : ℝ))⁻¹ *
      ∑ i : V, ∑ j : V, modularityMatrix G i j * (if c i = c j then 1 else 0) := by
  simp [modularity_def, modularityMatrix_apply]

/-- Quadratic Hadamard form `\eqref{Eq_modularity_m_using_C}` for `modularity`. -/
theorem modularity_eq_hadamard [DecidableEq C] (c : V → C) :
    modularity G c = (2 * (G.edgeFinset.card : ℝ))⁻¹ * ((1 : V → ℝ) ⬝ᵥ
      ((G.adjMatrix ℝ ⊙ modularityMatrixC c - (2 * (G.edgeFinset.card : ℝ))⁻¹ •
        (Matrix.vecMulVec (fun i ↦ (G.degree i : ℝ)) (fun i ↦ (G.degree i : ℝ)) ⊙
          modularityMatrixC c)) *ᵥ (1 : V → ℝ))) := by
  rw [modularity_eq_sum_modularityMatrix]; congr 1
  simp only [dotProduct, Matrix.mulVec, Pi.one_apply, one_mul, mul_one, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.hadamard_apply, modularityMatrixC_apply,
    Matrix.vecMulVec_apply, modularityMatrix_apply, div_eq_mul_inv]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Trace-Hadamard form of `modularity`. -/
theorem modularity_eq_trace [DecidableEq C] (c : V → C) :
    modularity G c = (2 * (G.edgeFinset.card : ℝ))⁻¹ *
      (modularityMatrix G * (modularityMatrixC c)ᵀ).trace := by
  rw [modularity_eq_sum_modularityMatrix]
  congr 1

/-- Vector of cluster cardinalities `n` from `\eqref{Eq:Cluster_Size}`. -/
def clusterSizes [DecidableEq C] (c : V → C) (h : C) : ℕ :=
  (Finset.univ.filter fun v : V ↦ c v = h).card
theorem clusterSizes_def [DecidableEq C] (c : V → C) (h : C) :
    clusterSizes c h = (Finset.univ.filter fun v : V ↦ c v = h).card := by rfl
theorem sum_clusterSizes_eq_card [Fintype C] [DecidableEq C] (c : V → C) :
    ∑ h : C, clusterSizes c h = Fintype.card V := by
  simpa [clusterSizes_def] using (Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.univ)
    (t := (Finset.univ : Finset C)) (fun _ _ ↦ Finset.mem_univ _)).symm

private lemma modularity_sub {C₁ C₂ : Type*} [DecidableEq C₁] [DecidableEq C₂]
    (c₁ : V → C₁) (c₂ : V → C₂) :
    modularity G c₁ - modularity G c₂ = (2 * (G.edgeFinset.card : ℝ))⁻¹ * ∑ i : V, ∑ j : V,
      modularityMatrix G i j * ((if c₁ i = c₁ j then (1 : ℝ) else 0) -
        (if c₂ i = c₂ j then 1 else 0)) := by
  rw [modularity_eq_sum_modularityMatrix, modularity_eq_sum_modularityMatrix, ← mul_sub,
    ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]

end NetworkModularity

section StochasticBlockModel

/-- Undirected non-loop vertex pairs `{e : Sym2 (Fin N) // ¬e.IsDiag}` on `Fin N`. -/
abbrev SSBMEdge (N : ℕ) : Type := {e : Sym2 (Fin N) // ¬e.IsDiag}

/-- Boolean indicator of whether the endpoints of `e` lie in the same block of size `k`. -/
def ssbmSameBlock (k : ℕ) {N : ℕ} (e : SSBMEdge N) : Bool :=
  Sym2.lift ⟨fun i j : Fin N ↦ decide ((i : ℕ) / k = (j : ℕ) / k),
    fun _ _ ↦ by simp [eq_comm]⟩ e.1
theorem ssbmSameBlock_def (k : ℕ) {N : ℕ} (e : SSBMEdge N) :
    ssbmSameBlock k e = Sym2.lift ⟨fun i j : Fin N ↦ decide ((i : ℕ) / k = (j : ℕ) / k),
      fun _ _ ↦ by simp [eq_comm]⟩ e.1 := by rfl
@[simp] theorem ssbmSameBlock_mk (k : ℕ) {N : ℕ} {i j : Fin N}
    (hij : ¬(s(i, j) : Sym2 (Fin N)).IsDiag) :
    ssbmSameBlock k ⟨s(i, j), hij⟩ = decide ((i : ℕ) / k = (j : ℕ) / k) := by rfl

/-- Independent Bernoulli edge measure on a single edge `e` in the SSBM. -/
noncomputable def ssbmEdgeMeasure (k c : ℕ) (pIn pOut : Set.Icc (0 : ℝ) 1)
    (e : SSBMEdge (k * c)) : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false (if ssbmSameBlock k e then pIn else pOut)
theorem ssbmEdgeMeasure_def (k c : ℕ) (pIn pOut : Set.Icc (0 : ℝ) 1) (e : SSBMEdge (k * c)) :
    ssbmEdgeMeasure k c pIn pOut e = ProbabilityTheory.bernoulliMeasure true false
      (if ssbmSameBlock k e then pIn else pOut) := by rfl
private instance instIsProbabilityMeasureSSBMEdge (k c : ℕ) (pIn pOut : Set.Icc (0 : ℝ) 1)
    (e : SSBMEdge (k * c)) : IsProbabilityMeasure (ssbmEdgeMeasure k c pIn pOut e) := by
  rw [ssbmEdgeMeasure_def]; infer_instance

/-- Product probability measure `Measure.pi` for the symmetric stochastic block model. -/
noncomputable def ssbmMeasure (k c : ℕ) (pIn pOut : Set.Icc (0 : ℝ) 1) :
    Measure (SSBMEdge (k * c) → Bool) :=
  MeasureTheory.Measure.pi (ssbmEdgeMeasure k c pIn pOut)
theorem ssbmMeasure_def (k c : ℕ) (pIn pOut : Set.Icc (0 : ℝ) 1) :
    ssbmMeasure k c pIn pOut = MeasureTheory.Measure.pi (ssbmEdgeMeasure k c pIn pOut) := by rfl
private instance instIsProbabilityMeasureSSBM (k c : ℕ) (pIn pOut : Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (ssbmMeasure k c pIn pOut) := by
  rw [ssbmMeasure_def]; infer_instance

/-- Simple graph determined by a Boolean edge realization `ω : SSBMEdge N → Bool`. -/
def ssbmGraph {N : ℕ} (ω : SSBMEdge N → Bool) : SimpleGraph (Fin N) where
  Adj u v := ∃ h : u ≠ v, ω ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ = true
  symm := ⟨fun _ _ ⟨h, hω⟩ ↦ ⟨h.symm, by simpa only [Sym2.eq_swap] using hω⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩
theorem ssbmGraph_adj {N : ℕ} (ω : SSBMEdge N → Bool) (u v : Fin N) :
    (ssbmGraph ω).Adj u v ↔ ∃ h : u ≠ v, ω ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ = true := by
  rfl
instance instDecidableRelSSBMGraphAdj {N : ℕ} (ω : SSBMEdge N → Bool) :
    DecidableRel (ssbmGraph ω).Adj := fun u v ↦
  if h : u = v then isFalse fun h' ↦ (ssbmGraph_adj ω u v |>.mp h').1 h
  else decidable_of_iff (ω ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ = true)
    ⟨fun hω ↦ (ssbmGraph_adj ω u v).mpr ⟨h, hω⟩, fun h' ↦ (ssbmGraph_adj ω u v |>.mp h').2⟩

/-- Degree of vertex `v` in the SSBM realization `ω`. -/
def ssbmDegree {N : ℕ} (ω : SSBMEdge N → Bool) (v : Fin N) : ℕ := (ssbmGraph ω).degree v
theorem ssbmDegree_def {N : ℕ} (ω : SSBMEdge N → Bool) (v : Fin N) :
    ssbmDegree ω v = (ssbmGraph ω).degree v := by rfl

private lemma ssbmDegree_cast_eq {N : ℕ} (ω : SSBMEdge N → Bool) (v : Fin N) :
    (ssbmDegree ω v : ℝ) = ∑ w : {w : Fin N // w ≠ v},
      if ω ⟨s(v, w.1), Sym2.mk_isDiag_iff.not.mpr w.2.symm⟩ then (1 : ℝ) else 0 := by
  rw [ssbmDegree_def, SimpleGraph.degree_eq_sum_if_adj,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)]
  simp only [SimpleGraph.irrefl, ↓reduceIte, zero_add]
  rw [Finset.sum_subtype (Finset.univ.erase v) (p := fun w ↦ w ≠ v) (fun _ ↦ by simp)]
  exact Finset.sum_congr rfl fun w _ ↦ by
    simp only [ssbmGraph_adj, w.2.symm, ne_eq, not_false_eq_true, exists_true_left]

private lemma card_sameBlock_eq {k c : ℕ} (hk : 0 < k) (v : Fin (k * c)) :
    (Finset.univ.filter fun u : Fin (k * c) ↦ (u : ℕ) / k = (v : ℕ) / k).card = k := by
  have hb : (v : ℕ) / k < c := Nat.div_lt_of_lt_mul v.isLt
  let eqv : Fin k ≃ {u : Fin (k * c) // (u : ℕ) / k = (v : ℕ) / k} :=
    { toFun := fun r ↦ ⟨⟨k * ((v : ℕ) / k) + r.1, by nlinarith [r.isLt, hb]⟩,
        by dsimp; rw [Nat.mul_add_div hk, Nat.div_eq_of_lt r.isLt, add_zero]⟩
      invFun := fun u ↦ ⟨(u.1 : ℕ) % k, Nat.mod_lt _ hk⟩
      left_inv := fun r ↦ Fin.ext (by simp [Nat.mod_eq_of_lt r.isLt])
      right_inv := fun u ↦ Subtype.ext (Fin.ext (by
        dsimp; exact (congrArg (k * · + (u.1 : ℕ) % k) u.2.symm).trans
          (Nat.div_add_mod (u.1 : ℕ) k))) }
  rw [← Fintype.card_subtype]; exact (Fintype.card_congr eqv.symm).trans (Fintype.card_fin k)

/-- Exact finite-`N` expected degree in the SSBM, independent of node `v`. -/
theorem integral_ssbmDegree {k c : ℕ} (hk : 0 < k) (hc : 0 < c)
    (pIn pOut : Set.Icc (0 : ℝ) 1) (v : Fin (k * c)) :
    (∫ ω, (ssbmDegree ω v : ℝ) ∂(ssbmMeasure k c pIn pOut)) =
      ((k : ℝ) - 1) * (pIn : ℝ) + (((c : ℝ) - 1) * (k : ℝ)) * (pOut : ℝ) := by
  let eOf : {w : Fin (k * c) // w ≠ v} → SSBMEdge (k * c) :=
    fun w ↦ ⟨s(v, w.1), Sym2.mk_isDiag_iff.not.mpr w.2.symm⟩
  have hintg : ∀ w : {w : Fin (k * c) // w ≠ v},
      Integrable (fun ω : SSBMEdge (k * c) → Bool ↦ if ω (eOf w) then (1 : ℝ) else 0)
        (ssbmMeasure k c pIn pOut) := fun w ↦
    Integrable.of_bound
      ((measurable_from_top (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
        (measurable_pi_apply (eOf w))).aestronglyMeasurable
      1 (Eventually.of_forall fun _ ↦ by split_ifs <;> norm_num)
  have heval : ∀ e : SSBMEdge (k * c),
      (∫ ω, (if ω e then (1 : ℝ) else 0) ∂(ssbmMeasure k c pIn pOut)) =
        if ssbmSameBlock k e then (pIn : ℝ) else (pOut : ℝ) := fun e ↦ by
    have hmp := MeasureTheory.measurePreserving_eval (ssbmEdgeMeasure k c pIn pOut) e
    have hint : (∫ ω, (if ω e then (1 : ℝ) else 0) ∂(ssbmMeasure k c pIn pOut)) =
        ∫ b, (if b then (1 : ℝ) else 0) ∂(ssbmEdgeMeasure k c pIn pOut e) := by
      rw [ssbmMeasure_def, ← hmp.map_eq]
      symm
      refine MeasureTheory.integral_map (measurable_pi_apply e).aemeasurable ?_
      exact (measurable_of_finite _).aestronglyMeasurable
    rw [hint, ssbmEdgeMeasure_def, ProbabilityTheory.integral_bernoulliMeasure]
    by_cases h : ssbmSameBlock k e = true <;> simp [h]
  simp_rw [ssbmDegree_cast_eq]
  rw [MeasureTheory.integral_finsetSum _ fun w _ ↦ hintg w]; simp_rw [heval]
  have hsame : (Finset.univ.filter fun w : {w : Fin (k * c) // w ≠ v} ↦
      ssbmSameBlock k (eOf w) = true).card = k - 1 := by
    have hbij : (Finset.univ.filter fun w : {w : Fin (k * c) // w ≠ v} ↦
          ssbmSameBlock k (eOf w) = true).card =
        ((Finset.univ.filter fun u : Fin (k * c) ↦ (u : ℕ) / k = (v : ℕ) / k).erase v).card :=
      Finset.card_bij (fun w _ ↦ w.1)
        (fun w hw ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, eOf, ssbmSameBlock_mk,
            decide_eq_true_eq] at hw
          simp [Finset.mem_erase, w.2, hw.symm])
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun u hu ↦ by
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hu
          exact ⟨⟨u, hu.1⟩, by simp [eOf, ssbmSameBlock_mk, hu.2], rfl⟩)
    rw [hbij, Finset.card_erase_of_mem (by simp), card_sameBlock_eq hk v]
  have hdiff : (Finset.univ.filter fun w : {w : Fin (k * c) // w ≠ v} ↦
      ¬ssbmSameBlock k (eOf w) = true).card = (c - 1) * k := by
    have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun w : {w : Fin (k * c) // w ≠ v} ↦ ssbmSameBlock k (eOf w) = true)
    have hcard : Fintype.card {w : Fin (k * c) // w ≠ v} = k * c - 1 := by
      rw [Fintype.card_subtype_compl]; simp
    rw [Finset.card_univ, hsame, hcard] at hsum
    have := Nat.le_mul_of_pos_right k hc
    have : (c - 1) * k = k * c - k := by rw [Nat.sub_mul, one_mul, Nat.mul_comm c k]
    omega
  have hsplit := Finset.sum_ite (s := Finset.univ)
    (p := fun w : {w : Fin (k * c) // w ≠ v} ↦ ssbmSameBlock k (eOf w) = true)
    (fun _ ↦ (pIn : ℝ)) (fun _ ↦ (pOut : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul] at hsplit; rw [hsame, hdiff] at hsplit
  simpa [Nat.cast_sub hk, Nat.cast_sub hc] using hsplit

/-- Sparse SSBM measure with probabilities `b_in / N` and `b_out / N` clamped to `[0, 1]`. -/
noncomputable def ssbmSparseMeasure (k c : ℕ) (bIn bOut : ℝ) :
    Measure (SSBMEdge (k * c) → Bool) :=
  ssbmMeasure k c (Set.projIcc 0 1 zero_le_one (bIn / ((k * c : ℕ) : ℝ)))
    (Set.projIcc 0 1 zero_le_one (bOut / ((k * c : ℕ) : ℝ)))
theorem ssbmSparseMeasure_def (k c : ℕ) (bIn bOut : ℝ) :
    ssbmSparseMeasure k c bIn bOut = ssbmMeasure k c
      (Set.projIcc 0 1 zero_le_one (bIn / ((k * c : ℕ) : ℝ)))
      (Set.projIcc 0 1 zero_le_one (bOut / ((k * c : ℕ) : ℝ))) := by rfl

/-- Finite-`N` expected degree formula in the sparse SSBM. -/
theorem integral_ssbmDegree_sparse {k c : ℕ} (hk : 0 < k) (hc : 0 < c)
    {bIn bOut : ℝ} (hbIn0 : 0 ≤ bIn) (hbIn1 : bIn ≤ ((k * c : ℕ) : ℝ))
    (hbOut0 : 0 ≤ bOut) (hbOut1 : bOut ≤ ((k * c : ℕ) : ℝ)) (v : Fin (k * c)) :
    (∫ ω, (ssbmDegree ω v : ℝ) ∂(ssbmSparseMeasure k c bIn bOut)) =
      ((k : ℝ) - 1) * (bIn / ((k * c : ℕ) : ℝ)) +
        (((c : ℝ) - 1) * (k : ℝ)) * (bOut / ((k * c : ℕ) : ℝ)) := by
  have hN0 : (0 : ℝ) < ((k * c : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hk hc)
  have hp : ∀ {b : ℝ}, 0 ≤ b → b ≤ ((k * c : ℕ) : ℝ) →
      (Set.projIcc 0 1 zero_le_one (b / ((k * c : ℕ) : ℝ)) : ℝ) = b / ((k * c : ℕ) : ℝ) :=
    fun hb0 hb1 ↦ congrArg Subtype.val
      (Set.projIcc_of_mem zero_le_one ⟨div_nonneg hb0 hN0.le, (div_le_one hN0).mpr hb1⟩)
  rw [ssbmSparseMeasure_def, integral_ssbmDegree hk hc, hp hbIn0 hbIn1, hp hbOut0 hbOut1]

/-- Asymptotic expected degree formula `\eqref{Eq:Expected_Degree}` as cluster size `k → ∞`. -/
theorem tendsto_integral_ssbmDegree_sparse {c : ℕ} (hc : 0 < c) {bIn bOut : ℝ}
    (hbIn : 0 ≤ bIn) (hbOut : 0 ≤ bOut) (v : ∀ k : ℕ, Fin ((k + 1) * c)) :
    Tendsto (fun k : ℕ ↦ ∫ ω, (ssbmDegree ω (v k) : ℝ) ∂(ssbmSparseMeasure (k + 1) c bIn bOut))
      atTop (𝓝 ((bIn + ((c : ℝ) - 1) * bOut) / (c : ℝ))) := by
  have h_ev :
      (fun k : ℕ ↦
        ∫ ω, (ssbmDegree ω (v k) : ℝ) ∂(ssbmSparseMeasure (k + 1) c bIn bOut)) =ᶠ[atTop]
        fun k : ℕ ↦ ((k : ℝ) / ((k : ℝ) + 1)) * (bIn / (c : ℝ)) +
          (((c : ℝ) - 1) * bOut) / (c : ℝ) := by
    obtain ⟨K, hK⟩ := exists_nat_ge (max bIn bOut)
    rw [EventuallyEq, eventually_atTop]; refine ⟨K, fun k hk ↦ ?_⟩
    have hmul : max bIn bOut ≤ (((k + 1) * c : ℕ) : ℝ) := by
      have : (K : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.le_trans hk (Nat.le_succ k)
      have : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
      push_cast; nlinarith
    rw [integral_ssbmDegree_sparse (Nat.succ_pos k) hc hbIn (le_trans (le_max_left _ _) hmul)
      hbOut (le_trans (le_max_right _ _) hmul) (v k)]
    push_cast; field_simp [Nat.cast_ne_zero.mpr hc.ne', show ((k : ℝ) + 1) ≠ 0 by positivity]
    ring
  refine Tendsto.congr' h_ev.symm ?_
  convert ((tendsto_natCast_div_add_atTop (1 : ℝ)).mul_const (bIn / (c : ℝ))).add
    (tendsto_const_nhds (x := (((c : ℝ) - 1) * bOut) / (c : ℝ))) using 2; ring

/-- Asymptotic expected degree `E[D]` from `\eqref{Eq:Expected_Degree}`. -/
noncomputable def ssbmExpectedDegree (c : ℕ) (bIn bOut : ℝ) : ℝ :=
  (bIn + ((c : ℝ) - 1) * bOut) / (c : ℝ)
theorem ssbmExpectedDegree_def (c : ℕ) (bIn bOut : ℝ) :
    ssbmExpectedDegree c bIn bOut = (bIn + ((c : ℝ) - 1) * bOut) / (c : ℝ) := by rfl

/-- Decelle et al. detectability threshold condition `\eqref{Eq:SBM_treshold}`. -/
def ssbmAboveDetectabilityThreshold (c : ℕ) (bIn bOut : ℝ) : Prop :=
  (c : ℝ) * Real.sqrt (ssbmExpectedDegree c bIn bOut) < bIn - bOut
theorem ssbmAboveDetectabilityThreshold_def (c : ℕ) (bIn bOut : ℝ) :
    ssbmAboveDetectabilityThreshold c bIn bOut =
      ((c : ℝ) * Real.sqrt (ssbmExpectedDegree c bIn bOut) < bIn - bOut) := by rfl
theorem ssbmAboveDetectabilityThreshold_iff {c : ℕ} (hc : 0 < c) {bIn bOut : ℝ}
    (hbIn : 0 ≤ bIn) (hbOut : 0 ≤ bOut) (hdiff : bOut ≤ bIn) :
    ssbmAboveDetectabilityThreshold c bIn bOut ↔
      (c : ℝ) * (bIn + ((c : ℝ) - 1) * bOut) < (bIn - bOut) ^ 2 := by
  have hE0 : 0 ≤ ssbmExpectedDegree c bIn bOut := by
    rw [ssbmExpectedDegree_def]; have : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    positivity
  rw [ssbmAboveDetectabilityThreshold_def,
    ← sq_lt_sq₀ (by positivity) (sub_nonneg.mpr hdiff), mul_pow, Real.sq_sqrt hE0,
    ssbmExpectedDegree_def, show (c : ℝ) ^ 2 * ((bIn + ((c : ℝ) - 1) * bOut) / (c : ℝ)) =
      (c : ℝ) * (bIn + ((c : ℝ) - 1) * bOut) by field_simp [Nat.cast_ne_zero.mpr hc.ne']]

end StochasticBlockModel

section SortingAndRelabeling

/-- Permutation sorting a vector `y : Fin N → ℝ` in nondecreasing order. -/
noncomputable def sortingPerm {N : ℕ} (y : Fin N → ℝ) : Equiv.Perm (Fin N) := Tuple.sort y
theorem sortingPerm_def {N : ℕ} (y : Fin N → ℝ) : sortingPerm y = Tuple.sort y := by rfl
theorem monotone_comp_sortingPerm {N : ℕ} (y : Fin N → ℝ) :
    Monotone (y ∘ sortingPerm y) := Tuple.monotone_sort y

/-- Permutation matrix `R` associated to relabeling `σ : Equiv.Perm V`. -/
def permMatrixOfRelabel {V : Type*} [DecidableEq V]
    (σ : Equiv.Perm V) : Matrix V V ℝ := σ.permMatrix ℝ
theorem permMatrixOfRelabel_def {V : Type*} [DecidableEq V]
    (σ : Equiv.Perm V) : permMatrixOfRelabel σ = σ.permMatrix ℝ := by rfl
@[simp] theorem permMatrixOfRelabel_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) (v : V → ℝ) : permMatrixOfRelabel σ *ᵥ v = v ∘ σ := by
  rw [permMatrixOfRelabel_def, Matrix.permMatrix_mulVec]

/-- Repaired conjugation `(R * M * Rᵀ) i j = M (σ i) (σ j)` matching `R *ᵥ d` and `R *ᵥ y₂`. -/
@[simp] theorem permMatrixOfRelabel_conj {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) (M : Matrix V V ℝ) (i j : V) :
    (permMatrixOfRelabel σ * M * (permMatrixOfRelabel σ)ᵀ) i j = M (σ i) (σ j) := by
  have hcol : ((permMatrixOfRelabel σ * M * (permMatrixOfRelabel σ)ᵀ) *ᵥ Pi.single j (1 : ℝ)) i =
      (permMatrixOfRelabel σ * M * (permMatrixOfRelabel σ)ᵀ) i j := by simp
  rw [← hcol, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hR_T : (permMatrixOfRelabel σ)ᵀ *ᵥ Pi.single j (1 : ℝ) = Pi.single (σ j) (1 : ℝ) := by
    rw [permMatrixOfRelabel_def, Matrix.transpose_permMatrix, Matrix.permMatrix_mulVec]
    ext k; simp [Pi.single_apply, Equiv.symm_apply_eq]
  rw [hR_T, show M *ᵥ Pi.single (σ j) (1 : ℝ) = fun k ↦ M k (σ j) by ext k; simp,
    permMatrixOfRelabel_mulVec]; rfl

theorem monotone_permMatrix_mulVec_sortingPerm {N : ℕ} (y : Fin N → ℝ) :
    Monotone (permMatrixOfRelabel (sortingPerm y) *ᵥ y) := by
  rw [permMatrixOfRelabel_mulVec]; exact monotone_comp_sortingPerm y
theorem permMatrixOfRelabel_ranking {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    (permMatrixOfRelabel σ *ᵥ (fun k : Fin N ↦ (k : ℝ) + 1)) i = ((σ i : ℕ) : ℝ) + 1 := by
  rw [permMatrixOfRelabel_mulVec]; rfl
theorem permMatrixOfRelabel_conj_deg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : Equiv.Perm V) :
    (permMatrixOfRelabel σ * G.adjMatrix ℝ * (permMatrixOfRelabel σ)ᵀ) *ᵥ (1 : V → ℝ) =
      permMatrixOfRelabel σ *ᵥ (fun i ↦ (G.degree i : ℝ)) := by
  ext i; rw [permMatrixOfRelabel_mulVec]
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, permMatrixOfRelabel_conj,
    Function.comp_apply]
  rw [Equiv.sum_comp σ (fun y ↦ G.adjMatrix ℝ (σ i) y)]
  simpa [Matrix.mulVec, dotProduct] using
    G.adjMatrix_mulVec_const_apply (α := ℝ) (a := (1 : ℝ)) (v := σ i)

/-- Repaired relabeled modularity formula `\eqref{Eq_modularity_2}`. -/
theorem modularity_eq_relabeled {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → C) (σ : Equiv.Perm V) :
    modularity G c = (2 * (G.edgeFinset.card : ℝ))⁻¹ * ((1 : V → ℝ) ⬝ᵥ
      (((permMatrixOfRelabel σ * G.adjMatrix ℝ * (permMatrixOfRelabel σ)ᵀ) ⊙
          (permMatrixOfRelabel σ * modularityMatrixC c * (permMatrixOfRelabel σ)ᵀ) -
        (2 * (G.edgeFinset.card : ℝ))⁻¹ •
          (Matrix.vecMulVec (permMatrixOfRelabel σ *ᵥ (fun i ↦ (G.degree i : ℝ)))
              (permMatrixOfRelabel σ *ᵥ (fun i ↦ (G.degree i : ℝ))) ⊙
            (permMatrixOfRelabel σ * modularityMatrixC c * (permMatrixOfRelabel σ)ᵀ))) *ᵥ
        (1 : V → ℝ))) := by
  rw [modularity_eq_sum_modularityMatrix]; congr 1
  simp only [dotProduct, Matrix.mulVec, Pi.one_apply, one_mul, mul_one, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.hadamard_apply, permMatrixOfRelabel_conj,
    Matrix.vecMulVec_apply, permMatrixOfRelabel_mulVec, Function.comp_apply,
    modularityMatrixC_apply]
  have hcongr : ∀ i j : V, (G.adjMatrix ℝ (σ i) (σ j) * (if c (σ i) = c (σ j) then 1 else 0) -
      (2 * (G.edgeFinset.card : ℝ))⁻¹ * ((G.degree (σ i) : ℝ) * (G.degree (σ j) : ℝ) *
        (if c (σ i) = c (σ j) then 1 else 0))) =
      modularityMatrix G (σ i) (σ j) * (if c (σ i) = c (σ j) then 1 else 0) := fun i j ↦ by
    simp only [modularityMatrix_apply, div_eq_mul_inv]; ring
  rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hcongr i j]
  exact (sum_perm_prod σ (fun i j ↦ modularityMatrix G i j * (if c i = c j then 1 else 0))).symm

/-- Cluster indicator vector `e_g` (`1` on nodes in cluster `g`, `0` elsewhere). -/
def clusterIndicatorVec {V C : Type*} [DecidableEq C] (c : V → C) (g : C) : V → ℝ :=
  fun i ↦ if c i = g then 1 else 0
theorem clusterIndicatorVec_def {V C : Type*} [DecidableEq C] (c : V → C) (g : C) :
    clusterIndicatorVec c g = fun i ↦ if c i = g then 1 else 0 := by rfl
@[simp] theorem clusterIndicatorVec_apply {V C : Type*} [DecidableEq C] (c : V → C) (g : C)
    (i : V) : clusterIndicatorVec c g i = if c i = g then 1 else 0 := by rfl
theorem modularityMatrixC_eq_sum_vecMulVec {V C : Type*} [Fintype C] [DecidableEq C]
    (c : V → C) : modularityMatrixC c =
      ∑ g : C, Matrix.vecMulVec (clusterIndicatorVec c g) (clusterIndicatorVec c g) := by
  ext i j; simp only [modularityMatrixC_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
    clusterIndicatorVec_apply]
  by_cases h : c i = c j <;> simp [h]
theorem permMatrix_conj_modularityMatrixC {V C : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] (σ : Equiv.Perm V) (c : V → C) :
    permMatrixOfRelabel σ * modularityMatrixC c * (permMatrixOfRelabel σ)ᵀ = ∑ g : C,
      Matrix.vecMulVec (clusterIndicatorVec (c ∘ σ) g) (clusterIndicatorVec (c ∘ σ) g) := by
  rw [← modularityMatrixC_eq_sum_vecMulVec (c ∘ σ)]; ext i j; simp

/-- Modularity expressed via cluster indicator vectors `\eqref{Eq_Modulaity_m_with_E_vectors}`. -/
theorem modularity_eq_sum_clusterIndicatorVec {V C : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → C) (σ : Equiv.Perm V) :
    modularity G c = (2 * (G.edgeFinset.card : ℝ))⁻¹ * ∑ g : C,
      clusterIndicatorVec (c ∘ σ) g ⬝ᵥ
        ((permMatrixOfRelabel σ * G.adjMatrix ℝ * (permMatrixOfRelabel σ)ᵀ -
          (2 * (G.edgeFinset.card : ℝ))⁻¹ •
            Matrix.vecMulVec (permMatrixOfRelabel σ *ᵥ (fun i ↦ (G.degree i : ℝ)))
              (permMatrixOfRelabel σ *ᵥ (fun i ↦ (G.degree i : ℝ)))) *ᵥ
          clusterIndicatorVec (c ∘ σ) g) := by
  rw [modularity_eq_sum_modularityMatrix]; congr 1
  set Mhat : Matrix V V ℝ := permMatrixOfRelabel σ * G.adjMatrix ℝ * (permMatrixOfRelabel σ)ᵀ -
    (2 * (G.edgeFinset.card : ℝ))⁻¹ • Matrix.vecMulVec
      (permMatrixOfRelabel σ *ᵥ (fun i ↦ (G.degree i : ℝ)))
      (permMatrixOfRelabel σ *ᵥ (fun i ↦ (G.degree i : ℝ)))
  have hMhat : ∀ i j : V, Mhat i j = modularityMatrix G (σ i) (σ j) := fun i j ↦ by
    simp only [Mhat, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, permMatrixOfRelabel_conj,
      Matrix.vecMulVec_apply, permMatrixOfRelabel_mulVec, Function.comp_apply,
      modularityMatrix_apply, div_eq_mul_inv]; ring
  have hq : ∀ g : C, clusterIndicatorVec (c ∘ σ) g ⬝ᵥ (Mhat *ᵥ clusterIndicatorVec (c ∘ σ) g) =
      ∑ i : V, ∑ j : V, Mhat i j *
        (clusterIndicatorVec (c ∘ σ) g i * clusterIndicatorVec (c ∘ σ) g j) := fun g ↦ by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hrhs : ∑ g : C, clusterIndicatorVec (c ∘ σ) g ⬝ᵥ (Mhat *ᵥ clusterIndicatorVec (c ∘ σ) g) =
      ∑ i : V, ∑ j : V, modularityMatrix G (σ i) (σ j) *
        (if c (σ i) = c (σ j) then 1 else 0) := by
    simp_rw [hq]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hC := congrFun (congrFun (modularityMatrixC_eq_sum_vecMulVec (c ∘ σ)) i) j
    simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, modularityMatrixC_apply,
      Function.comp_apply] at hC
    rw [← Finset.mul_sum, ← hC, hMhat]
  rw [hrhs]
  exact (sum_perm_prod σ (fun i j ↦ modularityMatrix G i j * (if c i = c j then 1 else 0))).symm

/-- Cluster assignment obtained by splitting sorted `y_hat` wherever adjacent gap `≥ θ`. -/
noncomputable def thresholdCluster {N : ℕ} (y : Fin N → ℝ) (θ : ℝ) (v : Fin N) : ℕ :=
  (Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < ((sortingPerm y).symm v : ℕ) ∧
    ∃ h : (j : ℕ) + 1 < N,
      θ ≤ (y ∘ sortingPerm y) ⟨j.1 + 1, h⟩ - (y ∘ sortingPerm y) j).card
theorem thresholdCluster_def {N : ℕ} (y : Fin N → ℝ) (θ : ℝ) (v : Fin N) :
    thresholdCluster y θ v = (Finset.univ.filter fun j : Fin N ↦
      (j : ℕ) < ((sortingPerm y).symm v : ℕ) ∧ ∃ h : (j : ℕ) + 1 < N,
        θ ≤ (y ∘ sortingPerm y) ⟨j.1 + 1, h⟩ - (y ∘ sortingPerm y) j).card := by rfl

/-- Adjacent rank boundary equation `\eqref{Eq:Modularity_matrix_C:position}`. -/
theorem modularityMatrixC_thresholdCluster_adj {N : ℕ} (y : Fin N → ℝ) (θ : ℝ)
    (i : ℕ) (hi : i + 1 < N) :
    modularityMatrixC (thresholdCluster y θ)
        (sortingPerm y ⟨i + 1, hi⟩) (sortingPerm y ⟨i, Nat.lt_of_succ_lt hi⟩) =
      if (permMatrixOfRelabel (sortingPerm y) *ᵥ y) ⟨i + 1, hi⟩ -
          (permMatrixOfRelabel (sortingPerm y) *ᵥ y) ⟨i, Nat.lt_of_succ_lt hi⟩ < θ
        then 1 else 0 := by
  rw [modularityMatrixC_apply, permMatrixOfRelabel_mulVec]
  let i0 : Fin N := ⟨i, Nat.lt_of_succ_lt hi⟩; let i1 : Fin N := ⟨i + 1, hi⟩
  let P := fun j : Fin N ↦ ∃ h : (j : ℕ) + 1 < N,
    θ ≤ (y ∘ sortingPerm y) ⟨j.1 + 1, h⟩ - (y ∘ sortingPerm y) j
  let S0 := Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < i ∧ P j
  let S1 := Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < i + 1 ∧ P j
  rw [show thresholdCluster y θ (sortingPerm y i0) = S0.card by
      simp [thresholdCluster_def, i0, P, S0],
    show thresholdCluster y θ (sortingPerm y i1) = S1.card by
      simp [thresholdCluster_def, i1, P, S1]]
  by_cases hgap : (y ∘ sortingPerm y) i1 - (y ∘ sortingPerm y) i0 < θ
  · have hEq : S1 = S0 := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S0, S1]
      refine ⟨fun ⟨hj, hP⟩ ↦ ⟨(Nat.lt_succ_iff_lt_or_eq.mp hj).resolve_right fun heq ↦ ?_, hP⟩,
        fun ⟨hj, hP⟩ ↦ ⟨Nat.lt_succ_of_lt hj, hP⟩⟩
      rcases hP with ⟨w, hle⟩
      rw [congrArg (y ∘ sortingPerm y) (Fin.ext heq : j = i0),
        congrArg (y ∘ sortingPerm y) (Fin.ext (by dsimp [i1]; omega) :
          (⟨(j : ℕ) + 1, w⟩ : Fin N) = i1)] at hle; linarith
    rw [hEq, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h hgap).elim)]
  · have hS1_eq : S1 = insert i0 S0 := by
      ext j; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, S0, S1]
      exact ⟨fun ⟨hj, hP⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (fun h ↦ Or.inr ⟨h, hP⟩)
          (fun h ↦ Or.inl (Fin.ext h)),
        fun h ↦ h.elim (fun h ↦ h ▸ ⟨Nat.lt_succ_self i, hi, by
          simpa [i0, i1] using not_lt.mp hgap⟩) fun ⟨hlt, hP⟩ ↦ ⟨Nat.lt_succ_of_lt hlt, hP⟩⟩
    have hne : S1.card ≠ S0.card := by
      rw [hS1_eq, Finset.card_insert_of_notMem (by simp [S0, i0])]; omega
    rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), ite_eq_right_iff.mpr (fun h ↦ (hgap h).elim)]

end SortingAndRelabeling

section Algorithm1AndAggregatedModularity

private lemma iic_zero {N : ℕ} (h0 : 0 < N) : Finset.Iic (⟨0, h0⟩ : Fin N) = {⟨0, h0⟩} := by
  ext j; simp [Fin.le_def, Fin.ext_iff]
private lemma iic_succ {N k : ℕ} (hk : k + 1 < N) :
    Finset.Iic (⟨k + 1, hk⟩ : Fin N) =
      insert ⟨k + 1, hk⟩ (Finset.Iic (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin N)) := by
  ext j; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff]; omega
private lemma ici_last {N : ℕ} (hN : 0 < N) :
    Finset.Ici (⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ : Fin N) =
      {⟨N - 1, Nat.sub_lt hN zero_lt_one⟩} := by
  ext j; simp only [Finset.mem_Ici, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]; omega
private lemma ici_pred {N k : ℕ} (hk : k + 1 < N) :
    Finset.Ici (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin N) =
      insert ⟨k, Nat.lt_of_succ_lt hk⟩ (Finset.Ici (⟨k + 1, hk⟩ : Fin N)) := by
  ext j; simp only [Finset.mem_Ici, Finset.mem_insert, Fin.le_def, Fin.ext_iff]; omega

private def algForwardDegAux {N : ℕ} (dHat : Fin N → ℝ) (hN : 0 < N) : ∀ k : ℕ, k < N → ℝ
  | 0, _ => dHat ⟨0, hN⟩
  | k + 1, hk => algForwardDegAux dHat hN k (Nat.lt_of_succ_lt hk) + dHat ⟨k + 1, hk⟩
/-- Forward cumulative degree `(d_f)_r` from Algorithm 1 lines 3 and 9. -/
def algForwardDeg {N : ℕ} (dHat : Fin N → ℝ) (r : Fin N) : ℝ :=
  algForwardDegAux dHat (Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt) r.1 r.isLt
theorem algForwardDeg_zero {N : ℕ} (dHat : Fin N → ℝ) (hN : 0 < N) :
    algForwardDeg dHat ⟨0, hN⟩ = dHat ⟨0, hN⟩ := by rfl
theorem algForwardDeg_succ {N : ℕ} (dHat : Fin N → ℝ) {k : ℕ} (hk : k + 1 < N) :
    algForwardDeg dHat ⟨k + 1, hk⟩ =
      algForwardDeg dHat ⟨k, Nat.lt_of_succ_lt hk⟩ + dHat ⟨k + 1, hk⟩ := by rfl

private lemma algForwardDegAux_eq {N : ℕ} (dHat : Fin N → ℝ) (hN : 0 < N) :
    ∀ (k : ℕ) (hk : k < N),
      algForwardDegAux dHat hN k hk = ∑ j ∈ Finset.Iic (⟨k, hk⟩ : Fin N), dHat j
  | 0, hk => by rw [algForwardDegAux, iic_zero hk, Finset.sum_singleton]
  | k + 1, hk => by
    rw [algForwardDegAux, algForwardDegAux_eq dHat hN k (Nat.lt_of_succ_lt hk), iic_succ hk,
      Finset.sum_insert (by simp [Fin.le_def]), add_comm]
theorem algForwardDeg_eq {N : ℕ} (dHat : Fin N → ℝ) (r : Fin N) :
    algForwardDeg dHat r = ∑ j ∈ Finset.Iic r, dHat j := algForwardDegAux_eq dHat _ r.1 r.isLt

private def algBackwardDegAux {N : ℕ} (dHat : Fin N → ℝ) : ∀ d : ℕ, d < N → ℝ
  | 0, _ => dHat ⟨N - 1, by omega⟩
  | d + 1, hd => algBackwardDegAux dHat d (by omega) + dHat ⟨N - 1 - (d + 1), by omega⟩
/-- Backward cumulative degree `(d_b)_r` from Algorithm 1 lines 4 and 10. -/
def algBackwardDeg {N : ℕ} (dHat : Fin N → ℝ) (r : Fin N) : ℝ :=
  algBackwardDegAux dHat (N - 1 - r.1) (by omega)

private lemma algBackwardDegAux_eq {N : ℕ} (dHat : Fin N → ℝ) :
    ∀ (d : ℕ) (hd : d < N),
      algBackwardDegAux dHat d hd = ∑ j ∈ Finset.Ici (⟨N - 1 - d, by omega⟩ : Fin N), dHat j
  | 0, hd => by
    have h0 : (⟨N - 1 - 0, by omega⟩ : Fin N) = ⟨N - 1, Nat.sub_lt hd zero_lt_one⟩ := Fin.ext rfl
    rw [algBackwardDegAux, h0, ici_last hd, Finset.sum_singleton]
  | d + 1, hd => by
    have hd1 : (N - 1 - (d + 1)) + 1 < N := by omega
    have hr : (⟨(N - 1 - (d + 1)) + 1, hd1⟩ : Fin N) = ⟨N - 1 - d, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [algBackwardDegAux, algBackwardDegAux_eq dHat d (Nat.lt_of_succ_lt hd), ici_pred hd1, hr,
      Finset.sum_insert (by simp only [Finset.mem_Ici, Fin.le_def]; omega), add_comm]
theorem algBackwardDeg_eq {N : ℕ} (dHat : Fin N → ℝ) (r : Fin N) :
    algBackwardDeg dHat r = ∑ j ∈ Finset.Ici r, dHat j := by
  rw [algBackwardDeg, algBackwardDegAux_eq dHat (N - 1 - r.1) (by omega),
    show (⟨N - 1 - (N - 1 - r.1), by omega⟩ : Fin N) = r from Fin.ext (by dsimp; omega)]
theorem algBackwardDeg_last {N : ℕ} (dHat : Fin N → ℝ) (hN : 0 < N) :
    algBackwardDeg dHat ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ =
      dHat ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ := by simp [algBackwardDeg, algBackwardDegAux]
theorem algBackwardDeg_pred {N : ℕ} (dHat : Fin N → ℝ) {k : ℕ} (hk : k + 1 < N) :
    algBackwardDeg dHat ⟨k, Nat.lt_of_succ_lt hk⟩ =
      algBackwardDeg dHat ⟨k + 1, hk⟩ + dHat ⟨k, Nat.lt_of_succ_lt hk⟩ := by
  rw [algBackwardDeg_eq, algBackwardDeg_eq, ici_pred hk,
    Finset.sum_insert (by simp [Fin.le_def]), add_comm]

private noncomputable def algPrefixModAux {N : ℕ} (AHat : Matrix (Fin N) (Fin N) ℝ)
    (dHat : Fin N → ℝ) (L : ℝ) (hN : 0 < N) : ∀ k : ℕ, k < N → ℝ
  | 0, _ => -(dHat ⟨0, hN⟩ ^ 2) / (2 * L) ^ 2
  | k + 1, hk =>
    let hk' : k < N := Nat.lt_of_succ_lt hk; let r : Fin N := ⟨k + 1, hk⟩
    algPrefixModAux AHat dHat L hN k hk' + ((∑ j ∈ Finset.Iic r, AHat r j) / L -
      (2 * dHat r * algForwardDeg dHat ⟨k, hk'⟩ + dHat r ^ 2) / (2 * L) ^ 2)
/-- Prefix modularity recurrence `p_r` from Algorithm 1 lines 5, 11, and 13. -/
noncomputable def algPrefixMod {N : ℕ} (AHat : Matrix (Fin N) (Fin N) ℝ) (dHat : Fin N → ℝ)
    (L : ℝ) (r : Fin N) : ℝ :=
  algPrefixModAux AHat dHat L (Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt) r.1 r.isLt
theorem algPrefixMod_zero {N : ℕ} (AHat : Matrix (Fin N) (Fin N) ℝ) (dHat : Fin N → ℝ)
    (L : ℝ) (hN : 0 < N) :
    algPrefixMod AHat dHat L ⟨0, hN⟩ = -(dHat ⟨0, hN⟩ ^ 2) / (2 * L) ^ 2 := by rfl
theorem algPrefixMod_succ {N : ℕ} (AHat : Matrix (Fin N) (Fin N) ℝ) (dHat : Fin N → ℝ)
    (L : ℝ) {k : ℕ} (hk : k + 1 < N) :
    let r : Fin N := ⟨k + 1, hk⟩
    algPrefixMod AHat dHat L r = algPrefixMod AHat dHat L ⟨k, Nat.lt_of_succ_lt hk⟩ +
      ((∑ j ∈ Finset.Iic r, AHat r j) / L -
        (2 * dHat r * algForwardDeg dHat ⟨k, Nat.lt_of_succ_lt hk⟩ + dHat r ^ 2) /
          (2 * L) ^ 2) := by rfl

private lemma algPrefixModAux_eq {N : ℕ} (AHat : Matrix (Fin N) (Fin N) ℝ)
    (dHat : Fin N → ℝ) (L : ℝ) (hSymm : AHat.IsSymm) (hDiag : ∀ i, AHat i i = 0)
    (hN : 0 < N) : ∀ (k : ℕ) (hk : k < N), algPrefixModAux AHat dHat L hN k hk =
      (2 * L)⁻¹ * ∑ i ∈ Finset.Iic (⟨k, hk⟩ : Fin N),
        ∑ j ∈ Finset.Iic (⟨k, hk⟩ : Fin N), (AHat i j - dHat i * dHat j / (2 * L))
  | 0, hk => by
    rw [algPrefixModAux, iic_zero hk, Finset.sum_singleton, Finset.sum_singleton, hDiag]; ring
  | k + 1, hk => by
    have hk' : k < N := Nat.lt_of_succ_lt hk
    rw [algPrefixModAux, algPrefixModAux_eq AHat dHat L hSymm hDiag hN k hk']
    set r0 : Fin N := ⟨k, hk'⟩; set r1 : Fin N := ⟨k + 1, hk⟩
    have hIic : Finset.Iic r1 = insert r1 (Finset.Iic r0) := iic_succ hk
    have hnot : r1 ∉ Finset.Iic r0 := by simp [Fin.le_def, r0, r1]
    rw [hIic, Finset.sum_insert hnot]; simp_rw [Finset.sum_insert hnot, Finset.sum_add_distrib]
    have hsym : ∑ j ∈ Finset.Iic r0, (AHat j r1 - dHat j * dHat r1 / (2 * L)) =
        ∑ j ∈ Finset.Iic r0, (AHat r1 j - dHat r1 * dHat j / (2 * L)) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [show AHat j r1 = AHat r1 j by simpa using congrFun (congrFun hSymm.eq r1) j,
          mul_comm (dHat j) (dHat r1)]
    rw [hsym, hDiag r1, zero_add, algForwardDeg_eq]
    simp only [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul]; ring

/-- Closed-form invariant for `algPrefixMod`. -/
theorem algPrefixMod_eq {N : ℕ} (AHat : Matrix (Fin N) (Fin N) ℝ) (dHat : Fin N → ℝ)
    (L : ℝ) (hSymm : AHat.IsSymm) (hDiag : ∀ i, AHat i i = 0) (r : Fin N) :
    algPrefixMod AHat dHat L r = (2 * L)⁻¹ * ∑ i ∈ Finset.Iic r, ∑ j ∈ Finset.Iic r,
      (AHat i j - dHat i * dHat j / (2 * L)) :=
  algPrefixModAux_eq AHat dHat L hSymm hDiag _ r.1 r.isLt

private noncomputable def algSuffixModAux {N : ℕ} (AHat : Matrix (Fin N) (Fin N) ℝ)
    (dHat : Fin N → ℝ) (L : ℝ) : ∀ d : ℕ, d < N → ℝ
  | 0, _ => -(dHat ⟨N - 1, by omega⟩ ^ 2) / (2 * L) ^ 2
  | d + 1, hd =>
    let r : Fin N := ⟨N - 1 - (d + 1), by omega⟩; let rNext : Fin N := ⟨N - 1 - d, by omega⟩
    algSuffixModAux AHat dHat L d (by omega) + ((∑ j ∈ Finset.Ici r, AHat j r) / L -
      (2 * dHat r * algBackwardDeg dHat rNext + dHat r ^ 2) / (2 * L) ^ 2)
/-- Suffix modularity recurrence `q_r` from Algorithm 1 lines 6, 12, and 14. -/
noncomputable def algSuffixMod {N : ℕ} (AHat : Matrix (Fin N) (Fin N) ℝ) (dHat : Fin N → ℝ)
    (L : ℝ) (r : Fin N) : ℝ := algSuffixModAux AHat dHat L (N - 1 - r.1) (by omega)

private lemma algSuffixModAux_eq {N : ℕ} (AHat : Matrix (Fin N) (Fin N) ℝ)
    (dHat : Fin N → ℝ) (L : ℝ) (hSymm : AHat.IsSymm) (hDiag : ∀ i, AHat i i = 0) :
    ∀ (d : ℕ) (hd : d < N), algSuffixModAux AHat dHat L d hd =
      (2 * L)⁻¹ * ∑ i ∈ Finset.Ici (⟨N - 1 - d, by omega⟩ : Fin N),
        ∑ j ∈ Finset.Ici (⟨N - 1 - d, by omega⟩ : Fin N), (AHat i j - dHat i * dHat j / (2 * L))
  | 0, hd => by
    rw [algSuffixModAux]
    have h0 : (⟨N - 1 - 0, by omega⟩ : Fin N) = ⟨N - 1, Nat.sub_lt hd zero_lt_one⟩ := Fin.ext rfl
    rw [h0, ici_last hd, Finset.sum_singleton, Finset.sum_singleton, hDiag]; ring
  | d + 1, hd => by
    rw [algSuffixModAux, algSuffixModAux_eq AHat dHat L hSymm hDiag d (Nat.lt_of_succ_lt hd)]
    set r0 : Fin N := ⟨N - 1 - (d + 1), by omega⟩; set r1 : Fin N := ⟨N - 1 - d, by omega⟩
    have hd1 : (N - 1 - (d + 1)) + 1 < N := by omega
    have hIci : Finset.Ici r0 = insert r0 (Finset.Ici r1) := by
      rw [ici_pred hd1]; congr 2; exact Fin.ext (by dsimp [r1]; omega)
    have hnot : r0 ∉ Finset.Ici r1 := by simp only [Finset.mem_Ici, Fin.le_def, r0, r1]; omega
    rw [hIci, Finset.sum_insert hnot]; simp_rw [Finset.sum_insert hnot, Finset.sum_add_distrib]
    have hsym : ∑ j ∈ Finset.Ici r1, (AHat r0 j - dHat r0 * dHat j / (2 * L)) =
        ∑ j ∈ Finset.Ici r1, (AHat j r0 - dHat r0 * dHat j / (2 * L)) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [show AHat r0 j = AHat j r0 by simpa using congrFun (congrFun hSymm.eq j) r0]
    rw [hsym, hDiag r0, zero_add, algBackwardDeg_eq]
    simp only [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul]; ring

/-- Closed-form invariant for `algSuffixMod`. -/
theorem algSuffixMod_eq {N : ℕ} (AHat : Matrix (Fin N) (Fin N) ℝ) (dHat : Fin N → ℝ)
    (L : ℝ) (hSymm : AHat.IsSymm) (hDiag : ∀ i, AHat i i = 0) (r : Fin N) :
    algSuffixMod AHat dHat L r = (2 * L)⁻¹ * ∑ i ∈ Finset.Ici r, ∑ j ∈ Finset.Ici r,
      (AHat i j - dHat i * dHat j / (2 * L)) := by
  rw [algSuffixMod, algSuffixModAux_eq AHat dHat L hSymm hDiag (N - 1 - r.1) (by omega),
    show (⟨N - 1 - (N - 1 - r.1), by omega⟩ : Fin N) = r from Fin.ext (by dsimp; omega)]
theorem algSuffixMod_last {N : ℕ} (AHat : Matrix (Fin N) (Fin N) ℝ) (dHat : Fin N → ℝ)
    (L : ℝ) (hN : 0 < N) : let r : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
    algSuffixMod AHat dHat L r = -(dHat r ^ 2) / (2 * L) ^ 2 := by
  simp [algSuffixMod, algSuffixModAux]
theorem algSuffixMod_pred {N : ℕ} (AHat : Matrix (Fin N) (Fin N) ℝ) (dHat : Fin N → ℝ)
    (L : ℝ) {k : ℕ} (hk : k + 1 < N) :
    let r : Fin N := ⟨k, Nat.lt_of_succ_lt hk⟩; let rNext : Fin N := ⟨k + 1, hk⟩
    algSuffixMod AHat dHat L r = algSuffixMod AHat dHat L rNext +
      ((∑ j ∈ Finset.Ici r, AHat j r) / L -
        (2 * dHat r * algBackwardDeg dHat rNext + dHat r ^ 2) / (2 * L) ^ 2) := by
  have heq : N - 1 - k = (N - 1 - (k + 1)) + 1 := by omega
  have hr : (⟨N - 1 - (N - 1 - (k + 1) + 1), by omega⟩ : Fin N) = ⟨k, Nat.lt_of_succ_lt hk⟩ :=
    Fin.ext (by dsimp; omega)
  have hrN : (⟨N - 1 - (N - 1 - (k + 1)), by omega⟩ : Fin N) = ⟨k + 1, hk⟩ :=
    Fin.ext (by dsimp; omega)
  simp only [algSuffixMod, heq, algSuffixModAux, hr, hrN]

private lemma sum_split_bool {N : ℕ} (f : Fin N → Fin N → ℝ) (r : Fin N) (hr : (r : ℕ) + 1 < N) :
    ∑ i : Fin N, ∑ j : Fin N,
      f i j * (if decide ((i : ℕ) ≤ r.1) = decide ((j : ℕ) ≤ r.1) then 1 else 0) =
      ∑ i ∈ Finset.Iic r, ∑ j ∈ Finset.Iic r, f i j +
        ∑ i ∈ Finset.Ici ⟨r.1 + 1, hr⟩, ∑ j ∈ Finset.Ici ⟨r.1 + 1, hr⟩, f i j := by
  have hid : ∀ i j : Fin N,
      (if decide ((i : ℕ) ≤ r.1) = decide ((j : ℕ) ≤ r.1) then (1 : ℝ) else 0) =
        (if (i : ℕ) ≤ r.1 ∧ (j : ℕ) ≤ r.1 then 1 else 0) +
          (if ¬(i : ℕ) ≤ r.1 ∧ ¬(j : ℕ) ≤ r.1 then 1 else 0) := fun i j ↦ by
    by_cases hi : (i : ℕ) ≤ r.1 <;> by_cases hj : (j : ℕ) ≤ r.1 <;> simp [hi, hj]
  simp_rw [hid, mul_add, Finset.sum_add_distrib,
    sum_filter_prod f (fun i : Fin N ↦ (i : ℕ) ≤ r.1) (fun j : Fin N ↦ (j : ℕ) ≤ r.1),
    sum_filter_prod f (fun i : Fin N ↦ ¬(i : ℕ) ≤ r.1) (fun j : Fin N ↦ ¬(j : ℕ) ≤ r.1)]
  rw [show Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) ≤ r.1) = Finset.Iic r by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, Fin.le_def],
    show Finset.univ.filter (fun i : Fin N ↦ ¬(i : ℕ) ≤ r.1) = Finset.Ici ⟨r.1 + 1, hr⟩ by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici, Fin.le_def]
      omega]

/-- Repaired split modularity: splitting `{0..r}` and `{r+1..N-1}` yields `p_r + q_{r+1}`. -/
theorem modularity_split_eq_prefix_add_suffix {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (σ : Equiv.Perm (Fin N)) (r : Fin N) (hr : (r : ℕ) + 1 < N) :
    let R := permMatrixOfRelabel σ; let AHat := R * G.adjMatrix ℝ * Rᵀ
    let dHat := R *ᵥ (fun i ↦ (G.degree i : ℝ)); let L := (G.edgeFinset.card : ℝ)
    modularity G (fun v ↦ decide ((σ.symm v : ℕ) ≤ (r : ℕ))) =
      algPrefixMod AHat dHat L r + algSuffixMod AHat dHat L ⟨r.1 + 1, hr⟩ := by
  intro R AHat dHat L
  have hSymm : AHat.IsSymm := by ext i j; simp [AHat, R, G.adj_comm]
  have hDiag : ∀ i, AHat i i = 0 := fun i ↦ by simp [AHat, R]
  rw [algPrefixMod_eq AHat dHat L hSymm hDiag r,
    algSuffixMod_eq AHat dHat L hSymm hDiag ⟨r.1 + 1, hr⟩,
    ← mul_add, modularity_eq_sum_modularityMatrix]
  congr 1
  have hre := sum_perm_prod σ (fun i j ↦ modularityMatrix G i j *
    (if decide ((σ.symm i : ℕ) ≤ r.1) = decide ((σ.symm j : ℕ) ≤ r.1) then 1 else 0))
  simp only [Equiv.symm_apply_apply] at hre
  have hcongr : ∑ i : Fin N, ∑ j : Fin N, modularityMatrix G (σ i) (σ j) *
        (if decide ((i : ℕ) ≤ r.1) = decide ((j : ℕ) ≤ r.1) then 1 else 0) =
      ∑ i : Fin N, ∑ j : Fin N, (AHat i j - dHat i * dHat j / (2 * L)) *
        (if decide ((i : ℕ) ≤ r.1) = decide ((j : ℕ) ≤ r.1) then 1 else 0) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp only [AHat, dHat, R, permMatrixOfRelabel_conj, permMatrixOfRelabel_mulVec,
        Function.comp_apply, modularityMatrix_apply, L]
  rw [← hre, hcongr]
  exact sum_split_bool (fun i j ↦ AHat i j - dHat i * dHat j / (2 * L)) r hr

private noncomputable def argmaxSplit {M : ℕ} (hM : 0 < M) (score : Fin M → ℝ) : Fin M :=
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  Classical.choose (Finset.exists_max_image Finset.univ score Finset.univ_nonempty)

/-- Recursive border-finding clustering routine. -/
noncomputable def estimateClusters :
    {N : ℕ} → Matrix (Fin N) (Fin N) ℝ → (Fin N → ℝ) → ℝ → ℝ → List ℕ
  | N, AHat, dHat, L, θ =>
    if hN : N ≤ 1 then []
    else
      let p := algPrefixMod AHat dHat L; let q := algSuffixMod AHat dHat L
      let score : Fin (N - 1) → ℝ := fun k ↦ p ⟨k.1, by omega⟩ + q ⟨k.1 + 1, by omega⟩
      let r := argmaxSplit (by omega) score
      if score r > θ then
        let n₁ := (r : ℕ) + 1; let n₂ := N - n₁
        let A₁ := AHat.submatrix (fun i : Fin n₁ ↦ ⟨i.1, by omega⟩) fun j : Fin n₁ ↦ ⟨j.1, by omega⟩
        let d₁ : Fin n₁ → ℝ := fun i ↦ dHat ⟨i.1, by omega⟩
        let A₂ := AHat.submatrix (fun i : Fin n₂ ↦ ⟨n₁ + i.1, by omega⟩)
          fun j : Fin n₂ ↦ ⟨n₁ + j.1, by omega⟩
        let d₂ : Fin n₂ → ℝ := fun i ↦ dHat ⟨n₁ + i.1, by omega⟩
        estimateClusters A₁ d₁ L (p ⟨r.1, by omega⟩) ++ [(r : ℕ)] ++
          (estimateClusters A₂ d₂ L (q ⟨r.1 + 1, by omega⟩)).map (· + n₁)
      else []
termination_by N _ _ _ _ => N
decreasing_by
  · exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right r.isLt 1) (by omega)
  · omega

theorem estimateClusters_mem_lt {N : ℕ} (AHat : Matrix (Fin N) (Fin N) ℝ)
    (dHat : Fin N → ℝ) (L θ : ℝ) {b : ℕ} (hb : b ∈ estimateClusters AHat dHat L θ) :
    b + 1 < N := by
  induction N using Nat.strong_induction_on generalizing L θ b with
  | _ N ih =>
    rw [estimateClusters] at hb; dsimp only at hb
    split_ifs at hb with hN hgt
    · simp at hb
    · simp only [List.mem_append, List.mem_singleton, List.mem_map] at hb
      rcases hb with (hb1 | rfl) | ⟨b2, hb2, rfl⟩
      · have := ih _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_right (argmaxSplit _ _).isLt 1)
          (by omega)) _ _ L _ hb1; omega
      · exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right (argmaxSplit _ _).isLt 1) (by omega)
      · have := ih _ (by omega) _ _ L _ hb2; omega
    · simp at hb

theorem estimateClusters_sorted {N : ℕ} (AHat : Matrix (Fin N) (Fin N) ℝ)
    (dHat : Fin N → ℝ) (L θ : ℝ) :
    (estimateClusters AHat dHat L θ).Pairwise (· < ·) := by
  induction N using Nat.strong_induction_on generalizing L θ with
  | _ N ih =>
    rw [estimateClusters]; dsimp only
    split_ifs with hN hgt
    · exact List.Pairwise.nil
    · rw [List.pairwise_append, List.pairwise_append]
      refine ⟨⟨ih _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_right (argmaxSplit _ _).isLt 1)
          (by omega)) _ _ L _, List.pairwise_singleton _ _, fun x hx y hy ↦ ?_⟩,
        List.pairwise_map.mpr ((ih _ (by omega) _ _ L _).imp fun h ↦ by omega),
        fun x hx y hy ↦ ?_⟩
      · simp only [List.mem_singleton] at hy; subst hy
        have := estimateClusters_mem_lt _ _ L _ hx; omega
      · simp only [List.mem_map] at hy; rcases hy with ⟨b2, _, rfl⟩
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx1 | rfl
        · have := estimateClusters_mem_lt _ _ L _ hx1; omega
        · omega
    · exact List.Pairwise.nil

/-- Aggregated modularity matrix `M_c` from `\eqref{Eq_Modularity_Matrix_M_c}`. -/
noncomputable def aggregatedModularityMatrix {V C : Type*} [Fintype V] [DecidableEq C]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → C) : Matrix C C ℝ :=
  Matrix.of fun g h ↦ ∑ i ∈ Finset.univ.filter (fun v ↦ c v = g),
    ∑ j ∈ Finset.univ.filter (fun v ↦ c v = h), modularityMatrix G i j
theorem aggregatedModularityMatrix_def {V C : Type*} [Fintype V] [DecidableEq C]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → C) :
    aggregatedModularityMatrix G c = Matrix.of fun g h ↦
      ∑ i ∈ Finset.univ.filter (fun v ↦ c v = g),
        ∑ j ∈ Finset.univ.filter (fun v ↦ c v = h), modularityMatrix G i j := by rfl
theorem isSymm_aggregatedModularityMatrix {V C : Type*} [Fintype V] [DecidableEq C]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → C) :
    (aggregatedModularityMatrix G c).IsSymm := by
  ext g h; simp only [Matrix.transpose_apply, aggregatedModularityMatrix_def, Matrix.of_apply]
  rw [Finset.sum_comm (f := fun j i ↦ modularityMatrix G j i)]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
    congrFun (congrFun (isSymm_modularityMatrix G).eq j) i

/-- Merging distinct clusters `g ≠ h` changes modularity by `(M_c)_{gh} / L`. -/
theorem modularity_merge_clusters {V C : Type*} [Fintype V] [DecidableEq C]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → C) {g h : C} (hgh : g ≠ h) :
    modularity G (fun v ↦ if c v = h then g else c v) - modularity G c =
      aggregatedModularityMatrix G c g h / (G.edgeFinset.card : ℝ) := by
  rw [modularity_sub]; have hdiff : ∀ i j : V,
      (if (if c i = h then g else c i) = (if c j = h then g else c j) then (1 : ℝ) else 0) -
        (if c i = c j then 1 else 0) =
      (if c i = g ∧ c j = h then 1 else 0) + (if c i = h ∧ c j = g then 1 else 0) := by
    intro i j; by_cases h1 : c i = h <;> by_cases h2 : c j = h
    · simp [h1, h2, hgh.symm]
    · by_cases h4 : c j = g
      · simp [h1, h4, hgh, hgh.symm]
      · simp [h1, h2, h4, Ne.symm h2, Ne.symm h4]
    · by_cases h3 : c i = g
      · simp [h2, h3, hgh, hgh.symm]
      · simp [h1, h2, h3]
    · simp [h1, h2]
  simp_rw [hdiff, mul_add, Finset.sum_add_distrib]
  rw [sum_filter_prod (modularityMatrix G) (fun v ↦ c v = g) (fun v ↦ c v = h),
    sum_filter_prod (modularityMatrix G) (fun v ↦ c v = h) (fun v ↦ c v = g)]
  have hsym := congrFun (congrFun (isSymm_aggregatedModularityMatrix G c).eq g) h
  have h1 : aggregatedModularityMatrix G c g h = ∑ i ∈ Finset.univ.filter (fun v ↦ c v = g),
      ∑ j ∈ Finset.univ.filter (fun v ↦ c v = h), modularityMatrix G i j := rfl
  have h2 : aggregatedModularityMatrix G c h g = ∑ i ∈ Finset.univ.filter (fun v ↦ c v = h),
      ∑ j ∈ Finset.univ.filter (fun v ↦ c v = g), modularityMatrix G i j := rfl
  rw [← h1, ← h2, ← hsym, Matrix.transpose_apply]; ring

/-- Merging adjacent clusters `g` and `g + 1` changes modularity by `(M_c)_{g, g+1} / L`. -/
theorem modularity_merge_adjacent {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ} (c : V → Fin (m + 1)) (g : Fin m) :
    modularity G (fun v ↦ if c v = g.succ then g.castSucc else c v) - modularity G c =
      aggregatedModularityMatrix G c g.castSucc g.succ / (G.edgeFinset.card : ℝ) :=
  modularity_merge_clusters G c (Fin.ne_of_lt g.castSucc_lt_succ)

end Algorithm1AndAggregatedModularity

section AppendixALouvainAndNewman

private lemma sum_col_filter_eq {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
    (f : V → V → ℝ) (c : V → C) (i : V) (h : C) :
    ∑ a : V, ∑ b : V, f a b * (if c a = h ∧ b = i then 1 else 0) =
      ∑ l ∈ Finset.univ.filter (fun v ↦ c v = h), f l i := by
  rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : c a = h <;> simp [ha]

/-- Louvain modularity gain identity `\eqref{Eq:Louvain_Def}` for moving an isolated node `i`
from its singleton cluster `{i}` into cluster `h`. -/
theorem louvain_modularity_gain {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → C) (i : V) (h : C)
    (h_iso : ∀ l : V, c l = c i → l = i) (hne : c i ≠ h) :
    let L := (G.edgeFinset.card : ℝ)
    let sumIn := ∑ a ∈ Finset.univ.filter (fun v ↦ c v = h),
      ∑ b ∈ Finset.univ.filter (fun v ↦ c v = h), G.adjMatrix ℝ a b
    let sumTot := ∑ a ∈ Finset.univ.filter (fun v ↦ c v = h), (G.degree a : ℝ)
    let kIn := ∑ l ∈ Finset.univ.filter (fun v ↦ c v = h), G.adjMatrix ℝ i l
    let dI := (G.degree i : ℝ)
    modularity G (Function.update c i h) - modularity G c =
      ((sumIn + 2 * kIn) / (2 * L) - ((sumTot + dI) / (2 * L)) ^ 2) -
        (sumIn / (2 * L) - (sumTot / (2 * L)) ^ 2 - (dI / (2 * L)) ^ 2) := by
  intro L sumIn sumTot kIn dI; rw [modularity_sub]
  have hdiff : ∀ a b : V,
      (if Function.update c i h a = Function.update c i h b then (1 : ℝ) else 0) -
        (if c a = c b then 1 else 0) =
      (if a = i ∧ c b = h then 1 else 0) + (if c a = h ∧ b = i then 1 else 0) := by
    intro a b; by_cases ha : a = i <;> by_cases hb : b = i
    · subst ha hb; simp [hne]
    · subst ha; have hcb : c b ≠ c a := fun eq ↦ hb (h_iso b eq)
      by_cases hbh : c b = h <;> simp_all [Function.update, eq_comm]
    · subst hb; have hca : c a ≠ c b := fun eq ↦ ha (h_iso a eq)
      by_cases hah : c a = h <;> simp_all [Function.update, eq_comm]
    · simp [Function.update, ha, hb]
  simp_rw [hdiff, mul_add, Finset.sum_add_distrib]
  rw [sum_filter_prod (modularityMatrix G) (fun a ↦ a = i) (fun b ↦ c b = h),
    Finset.filter_eq' Finset.univ i, ite_eq_left_iff.mpr (fun h ↦ (h (Finset.mem_univ i)).elim),
    Finset.sum_singleton, sum_col_filter_eq (modularityMatrix G) c i h]
  have hsym : ∑ l ∈ Finset.univ.filter (fun v ↦ c v = h), modularityMatrix G l i =
      ∑ l ∈ Finset.univ.filter (fun v ↦ c v = h), modularityMatrix G i l :=
    Finset.sum_congr rfl fun l _ ↦ congrFun (congrFun (isSymm_modularityMatrix G).eq i) l
  have hM : ∑ l ∈ Finset.univ.filter (fun v ↦ c v = h), modularityMatrix G i l =
      kIn - dI * sumTot / (2 * L) := by
    simp only [modularityMatrix_apply, Finset.sum_sub_distrib, kIn, dI, sumTot, L]
    rw [← Finset.sum_div, ← Finset.mul_sum]
  rw [hsym, hM]; ring

/-- `±1` spin vector `y` for graph bisection `c : V → Bool` (`\eqref{Eq:Newman_modularity}`). -/
def bisectionSpinVec {V : Type*} (c : V → Bool) : V → ℝ := fun i ↦ if c i then 1 else -1
theorem bisectionSpinVec_def {V : Type*} (c : V → Bool) :
    bisectionSpinVec c = fun i ↦ if c i then 1 else -1 := by rfl
@[simp] theorem bisectionSpinVec_apply {V : Type*} (c : V → Bool) (i : V) :
    bisectionSpinVec c i = if c i then 1 else -1 := by rfl

/-- Newman's quadratic form `\eqref{Eq:Newman_modularity}`: `m = (4L)⁻¹ yᵀ M y`. -/
theorem modularity_eq_newman_quadForm {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) :
    modularity G c = (4 * (G.edgeFinset.card : ℝ))⁻¹ *
      (bisectionSpinVec c ⬝ᵥ (modularityMatrix G *ᵥ bisectionSpinVec c)) := by
  rw [modularity_eq_sum_modularityMatrix]
  have hquad : bisectionSpinVec c ⬝ᵥ (modularityMatrix G *ᵥ bisectionSpinVec c) =
      2 * ∑ i : V, ∑ j : V, modularityMatrix G i j * (if c i = c j then 1 else 0) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    have hrew : ∀ i j : V,
        bisectionSpinVec c i * (modularityMatrix G i j * bisectionSpinVec c j) =
          2 * (modularityMatrix G i j * (if c i = c j then 1 else 0)) -
            modularityMatrix G i j := fun i j ↦ by
      simp only [bisectionSpinVec_apply]; cases c i <;> cases c j <;> simp <;> ring
    simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_modularityMatrix, sub_zero]
  rw [hquad]; ring

/-- Spectral decomposition of `modularityMatrix G` (`\eqref{Eq:Newman_Eig_Dec}`). -/
theorem modularityMatrix_eq_sum_eigenvectors {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    let hM := isHermitian_modularityMatrix G
    modularityMatrix G = ∑ i : V, (hM.eigenvalues i) •
      Matrix.vecMulVec (⇑(hM.eigenvectorBasis i)) (⇑(hM.eigenvectorBasis i)) := by
  intro hM; ext a b; rw [congrFun (congrFun hM.spectral_theorem a) b]
  simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    RCLike.ofReal_real_eq_id, Function.comp_apply, id_eq, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.star_apply,
    star_trivial, Matrix.IsHermitian.eigenvectorUnitary_apply,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Newman's spectral modularity expansion `\eqref{Eq:Newman_Mod_2}`. -/
theorem modularity_eq_newman_eigen_expansion {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) :
    let hM := isHermitian_modularityMatrix G; let y := bisectionSpinVec c
    modularity G c = (4 * (G.edgeFinset.card : ℝ))⁻¹ *
      ∑ i : V, hM.eigenvalues i * (⇑(hM.eigenvectorBasis i) ⬝ᵥ y) ^ 2 := by
  intro hM y; rw [modularity_eq_newman_quadForm]; congr 1
  conv_lhs => rw [modularityMatrix_eq_sum_eigenvectors G]
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
    Matrix.vecMulVec_mulVec, op_smul_eq_mul, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [dotProduct_comm y (⇑(hM.eigenvectorBasis i))]; ring

/-- Updated cluster modularity matrix `M_g` from `\eqref{Eq:Newman_Updating_M}` on `S`. -/
noncomputable def newmanUpdatedModularityMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Matrix S S ℝ :=
  Matrix.of fun i j ↦
    modularityMatrix G i.1 j.1 - (if i = j then ∑ k ∈ S, modularityMatrix G i.1 k else 0)
theorem newmanUpdatedModularityMatrix_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    newmanUpdatedModularityMatrix G S = Matrix.of fun i j ↦
      modularityMatrix G i.1 j.1 - (if i = j then ∑ k ∈ S, modularityMatrix G i.1 k else 0) := by
  rfl
theorem isSymm_newmanUpdatedModularityMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (newmanUpdatedModularityMatrix G S).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, newmanUpdatedModularityMatrix_def, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hsym := congrFun (congrFun (isSymm_modularityMatrix G).eq i.1) j.1
    simp only [Matrix.transpose_apply] at hsym
    rw [ite_eq_right_iff.mpr (fun h ↦ (hij h.symm).elim),
      ite_eq_right_iff.mpr (fun h ↦ (hij h).elim), sub_zero, sub_zero, hsym]
theorem sum_row_newmanUpdatedModularityMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (i : S) :
    ∑ j : S, newmanUpdatedModularityMatrix G S i j = 0 := by
  simp only [newmanUpdatedModularityMatrix_def, Matrix.of_apply, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_coe_sort S (fun k ↦ modularityMatrix G i.1 k), sub_self]
@[simp] theorem newmanUpdatedModularityMatrix_mulVec_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    newmanUpdatedModularityMatrix G S *ᵥ (1 : S → ℝ) = 0 := by
  ext i; simpa [Matrix.mulVec, dotProduct] using sum_row_newmanUpdatedModularityMatrix G S i

end AppendixALouvainAndNewman

end Papers.arxiv_2209_11617
