module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Abigail Hickok, "Persistence Diagram Bundles: A
Multidimensional Generalization of Vineyards", arXiv:2210.05124 (v2),
https://arxiv.org/abs/2210.05124. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2210_05124.Defs
public import Papers.arxiv_2210_05124.LocalFlattening
public import Papers.arxiv_2210_05124.SubmanifoldTransversality

import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Compactness.SigmaCompact
import TauCeti.Geometry.Manifold.IsManifold.Pi
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# Perturbed Filtrations, Reduced Coincidence Intersections, and Generic Tangent Intersections

Generic smooth perturbation setup, reduced coincidence-locus families, vector-valued Sard
transversality, and tangent-space intersection theorems of Hickok (`arXiv:2210.05124v2`, Section
4.2 and Appendix A.2), proved under standard Lean axioms.

## Main declarations & source correspondence (`theory.tex`)
- `\label{sec:generic}`, `\label{eq:Ek_reduced}` (lines 422–469):
  `Papers.arxiv_2210_05124.perturbedFiltration`, `Papers.arxiv_2210_05124.simplexGraph`,
  `Papers.arxiv_2210_05124.perturbedSimplexGraph`,
  `Papers.arxiv_2210_05124.perturbedCoincidenceLocus`,
  `Papers.arxiv_2210_05124.pairIntersections`,
  `Papers.arxiv_2210_05124.boundedPairIntersections`,
  `Papers.arxiv_2210_05124.IsMReducedTuple`, `Papers.arxiv_2210_05124.reducedIntersections`,
  `Papers.arxiv_2210_05124.boundedReducedIntersections`.
- `\label{lem:reduced_form}` (lines 470–495), `\label{lem:stratum}` (lines 541–545):
  `Papers.arxiv_2210_05124.mem_boundedReducedIntersections_le`,
  `Papers.arxiv_2210_05124.mem_reducedIntersections_le`,
  `Papers.arxiv_2210_05124.inter_mem_reducedIntersections_gt`.
- `\label{lem:manifolds}` (lines 497–527), `\label{lem:tangent_spaces}` (lines 562–589),
  `\label{lem:manifold_transverse}` (lines 993–1010), `\label{lem:open_cover}` (lines 1012–1037),
  `\label{lem:inter_component}` (lines 1053–1139), `\label{lem:intra_component}` (lines
  1141–1178): `Papers.arxiv_2210_05124.exists_openCover_lift_perturbedGraphs`,
  `Papers.arxiv_2210_05124.ae_manifolds_and_transverse_graphs`,
  `Papers.arxiv_2210_05124.ae_submanifoldTangentSubspace_iInter_graphs`,
  `Papers.arxiv_2210_05124.ae_tangent_spaces_inter_coincidenceLocus`,
  `Papers.arxiv_2210_05124.ae_inter_component`, `Papers.arxiv_2210_05124.ae_intra_component`.

## Formalization notes
None.
-/

public section
namespace Papers.arxiv_2210_05124
open Filter Function MeasureTheory Module Set Topology
open scoped ContDiff Manifold MeasureTheory Topology

/-! ### 1. Perturbed filtrations, simplex graphs, coincidence loci, and reduced families -/

section BaseSimplexGraph
variable {V B : Type*} {N : ℕ} {K : PreAbstractSimplicialComplex V}
  (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) (f : Finset V → B → ℝ)
/-- Base simplex graph `M_k = {(p, f(σ_k, p)) | p ∈ B} ⊆ B × ℝ`. -/
@[expose] def simplexGraph (k : Fin N) : Set (B × ℝ) := functionGraph (f (idx₀.symm k).1)
@[simp, grind =] theorem mem_simplexGraph_iff {k : Fin N} {q : B × ℝ} :
    q ∈ simplexGraph idx₀ f k ↔ q.2 = f (idx₀.symm k).1 q.1 := Iff.rfl
end BaseSimplexGraph

section PerturbedSetFamilies
variable {V B : Type*} {N : ℕ} {K : PreAbstractSimplicialComplex V}
  (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) (f : Finset V → B → ℝ) (a : Fin N → ℝ)

/-- Perturbed filtration `f_a(σ, p) = f(σ, p) + a_{idx₀(σ)}` on `K`. -/
@[expose] noncomputable def perturbedFiltration (σ : Finset V) (p : B) : ℝ := by
  classical exact if hσ : σ ∈ K then f σ p + a (idx₀ ⟨σ, hσ⟩) else f σ p
theorem perturbedFiltration_of_mem {σ : Finset V} (hσ : σ ∈ K) (p : B) :
    perturbedFiltration idx₀ f a σ p = f σ p + a (idx₀ ⟨σ, hσ⟩) := by
  classical simp [perturbedFiltration, hσ]
@[simp, grind =] theorem perturbedFiltration_face_apply (σ : TauCeti.SetLike.Face K) (p : B) :
    perturbedFiltration idx₀ f a σ.1 p = f σ.1 p + a (idx₀ σ) :=
  perturbedFiltration_of_mem idx₀ f a σ.2 p
@[grind =] theorem perturbedFiltration_symm_apply (k : Fin N) (p : B) :
    perturbedFiltration idx₀ f a (idx₀.symm k).1 p = f (idx₀.symm k).1 p + a k := by
  rw [perturbedFiltration_face_apply, Equiv.apply_symm_apply]

/-- Perturbed simplex graph `M_{a, k} = {(p, f_a(σ_k, p)) | p ∈ B}`. -/
@[expose] noncomputable def perturbedSimplexGraph (k : Fin N) : Set (B × ℝ) :=
  functionGraph (perturbedFiltration idx₀ f a (idx₀.symm k).1)
theorem perturbedSimplexGraph_def (k : Fin N) :
    perturbedSimplexGraph idx₀ f a k =
      functionGraph (perturbedFiltration idx₀ f a (idx₀.symm k).1) := rfl
@[simp, grind =] theorem mem_perturbedSimplexGraph_iff {k : Fin N} {q : B × ℝ} :
    q ∈ perturbedSimplexGraph idx₀ f a k ↔
      q.2 = perturbedFiltration idx₀ f a (idx₀.symm k).1 q.1 := Iff.rfl

/-- Perturbed coincidence locus `I_a(σ_i, σ_j) = {p ∈ B | f_a(σ_i, p) = f_a(σ_j, p)}`. -/
@[expose] noncomputable def perturbedCoincidenceLocus (i j : Fin N) : Set B :=
  {p | perturbedFiltration idx₀ f a (idx₀.symm i).1 p =
    perturbedFiltration idx₀ f a (idx₀.symm j).1 p}
@[simp, grind =] theorem mem_perturbedCoincidenceLocus_iff {i j : Fin N} {p : B} :
    p ∈ perturbedCoincidenceLocus idx₀ f a i j ↔
      perturbedFiltration idx₀ f a (idx₀.symm i).1 p =
        perturbedFiltration idx₀ f a (idx₀.symm j).1 p := Iff.rfl
theorem perturbedCoincidenceLocus_comm (i j : Fin N) :
    perturbedCoincidenceLocus idx₀ f a i j = perturbedCoincidenceLocus idx₀ f a j i :=
  Set.ext fun _ ↦ eq_comm
@[simp] theorem perturbedCoincidenceLocus_self (i : Fin N) :
    perturbedCoincidenceLocus idx₀ f a i i = Set.univ := Set.ext fun _ ↦ iff_of_true rfl trivial

/-- Level-set description `I_a(σ_i, σ_j) = (f(σ_i, ·) - f(σ_j, ·)) ⁻¹' {a_j - a_i}`. -/
theorem perturbedCoincidenceLocus_eq_preimage (i j : Fin N) :
    perturbedCoincidenceLocus idx₀ f a i j =
      (fun p ↦ f (idx₀.symm i).1 p - f (idx₀.symm j).1 p) ⁻¹' {a j - a i} := by
  ext p; simp only [mem_perturbedCoincidenceLocus_iff, perturbedFiltration_symm_apply,
    mem_preimage, mem_singleton_iff]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Projection identity `π(M_{a, i} ∩ M_{a, j}) = I_a(σ_i, σ_j)` onto `B`. -/
theorem fst_image_inter_perturbedSimplexGraph (i j : Fin N) :
    Prod.fst '' (perturbedSimplexGraph idx₀ f a i ∩ perturbedSimplexGraph idx₀ f a j) =
      perturbedCoincidenceLocus idx₀ f a i j := by
  ext p; refine ⟨?_, fun h ↦ ⟨(p, perturbedFiltration idx₀ f a (idx₀.symm i).1 p), ⟨rfl, h⟩, rfl⟩⟩
  rintro ⟨⟨_, _⟩, ⟨h₁, h₂⟩, rfl⟩; exact h₁.symm.trans h₂

/-- Family `E^m_a` of `m`-way distinct-simplex coincidence intersections. -/
@[expose] noncomputable def pairIntersections (m : ℕ) : Set (Set B) :=
  {S | ∃ i j : Fin m → Fin N, (∀ r, i r ≠ j r) ∧
    S = ⋂ r, perturbedCoincidenceLocus idx₀ f a (i r) (j r)}

/-- Family `E^{m, k}_a` of `m`-way coincidence intersections on `< k`. -/
@[expose] noncomputable def boundedPairIntersections (m k : ℕ) : Set (Set B) :=
  {S | ∃ i j : Fin m → Fin N, (∀ r, i r ≠ j r) ∧ (∀ r, (i r).1 < k ∧ (j r).1 < k) ∧
    S = ⋂ r, perturbedCoincidenceLocus idx₀ f a (i r) (j r)}
@[simp] theorem boundedPairIntersections_self (m : ℕ) :
    boundedPairIntersections idx₀ f a m N = pairIntersections idx₀ f a m := by
  ext S; simp only [boundedPairIntersections, pairIntersections, mem_ofPred_eq]
  exact exists_congr fun i ↦ exists_congr fun j ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ h.2, fun h ↦ ⟨fun r ↦ ⟨(i r).2, (j r).2⟩, h⟩⟩
end PerturbedSetFamilies

section ZeroPerturbation
variable {V B : Type*} {N : ℕ} {K : PreAbstractSimplicialComplex V}
  (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) (f : Finset V → B → ℝ)
@[simp] theorem perturbedFiltration_zero : perturbedFiltration idx₀ f 0 = f := by
  ext σ p; classical by_cases hσ : σ ∈ K <;> simp [perturbedFiltration, hσ]
@[simp] theorem perturbedSimplexGraph_zero (k : Fin N) :
    perturbedSimplexGraph idx₀ f 0 k = simplexGraph idx₀ f k := by
  simp [perturbedSimplexGraph, simplexGraph]
end ZeroPerturbation

/-- Predicate for `m`-reduced index pairs. -/
@[expose] def IsMReducedTuple {N m : ℕ} (i j : Fin m → Fin N) : Prop :=
  StrictAnti i ∧ ∀ r : Fin m, j r < i r
theorem isMReducedTuple_def {N m : ℕ} (i j : Fin m → Fin N) :
    IsMReducedTuple i j ↔ StrictAnti i ∧ ∀ r : Fin m, j r < i r := Iff.rfl
@[simp, grind =] theorem isMReducedTuple_iff {N m : ℕ} {i j : Fin m → Fin N} :
    IsMReducedTuple i j ↔ StrictAnti i ∧ ∀ r : Fin m, j r < i r := Iff.rfl

/-- Any `m`-reduced tuple with `1 ≤ m` and `(i r).1 < k` satisfies `m + 1 ≤ k`. -/
theorem IsMReducedTuple.add_one_le_of_lt {N m k : ℕ} {i j : Fin m → Fin N} (hm : 1 ≤ m)
    (h : IsMReducedTuple i j) (hk : ∀ r : Fin m, (i r).1 < k) : m + 1 ≤ k := by
  have hstep : ∀ t < m, t + 1 ≤ (i ⟨m - 1 - t, by omega⟩).1 := fun t ↦ by
    induction t with
    | zero => exact fun _ ↦ Nat.succ_le_of_lt (Nat.zero_le _ |>.trans_lt (h.2 ⟨m - 1, by omega⟩))
    | succ t ih =>
      intro ht; have := ih (by omega)
      have := @h.1 ⟨m - 1 - (t + 1), by omega⟩ ⟨m - 1 - t, by omega⟩ (Fin.mk_lt_mk.2 (by omega))
      omega
  have := hstep (m - 1) (by omega); have := hk ⟨m - 1 - (m - 1), by omega⟩; omega

/-- Any `m`-reduced tuple in `Fin N` with `1 ≤ m` satisfies `m + 1 ≤ N`. -/
theorem IsMReducedTuple.add_one_le {N m : ℕ} {i j : Fin m → Fin N} (hm : 1 ≤ m)
    (h : IsMReducedTuple i j) : m + 1 ≤ N := h.add_one_le_of_lt hm fun r ↦ (i r).2

section ReducedSetFamilies
variable {V B : Type*} {N : ℕ} {K : PreAbstractSimplicialComplex V}
  (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) (f : Finset V → B → ℝ) (a : Fin N → ℝ)

/-- Family `\overline{E^m_a}` of `m`-reduced coincidence loci. -/
@[expose] noncomputable def reducedIntersections (m : ℕ) : Set (Set B) :=
  {S | ∃ i j : Fin m → Fin N, IsMReducedTuple i j ∧
    S = ⋂ r, perturbedCoincidenceLocus idx₀ f a (i r) (j r)}

theorem reducedIntersections_def (m : ℕ) :
    reducedIntersections idx₀ f a m =
      {S | ∃ i j : Fin m → Fin N, IsMReducedTuple i j ∧
        S = ⋂ r, perturbedCoincidenceLocus idx₀ f a (i r) (j r)} := rfl

theorem mem_reducedIntersections_iff {m : ℕ} {S : Set B} :
    S ∈ reducedIntersections idx₀ f a m ↔
      ∃ i j : Fin m → Fin N, IsMReducedTuple i j ∧
        S = ⋂ r, perturbedCoincidenceLocus idx₀ f a (i r) (j r) := Iff.rfl

/-- Family `\overline{E^{m, k}_a}` of `m`-reduced loci on `< k`. -/
@[expose] noncomputable def boundedReducedIntersections (m k : ℕ) : Set (Set B) :=
  {S | ∃ i j : Fin m → Fin N, IsMReducedTuple i j ∧ (∀ r, (i r).1 < k) ∧
    S = ⋂ r, perturbedCoincidenceLocus idx₀ f a (i r) (j r)}
@[simp] theorem boundedReducedIntersections_self (m : ℕ) :
    boundedReducedIntersections idx₀ f a m N = reducedIntersections idx₀ f a m := by
  ext S; simp only [boundedReducedIntersections, reducedIntersections, mem_ofPred_eq]
  exact exists_congr fun i ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ h.2, fun h ↦ ⟨fun r ↦ (i r).2, h⟩⟩
theorem boundedReducedIntersections_mono_right (m : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    boundedReducedIntersections idx₀ f a m k₁ ⊆ boundedReducedIntersections idx₀ f a m k₂ :=
  fun _ ⟨i, j, hred, hlt, hS⟩ ↦ ⟨i, j, hred, fun r ↦ (hlt r).trans_le hk, hS⟩
theorem boundedReducedIntersections_subset_boundedPairIntersections (m k : ℕ) :
    boundedReducedIntersections idx₀ f a m k ⊆ boundedPairIntersections idx₀ f a m k :=
  fun _ ⟨i, j, hred, hlt, hS⟩ ↦
    ⟨i, j, fun r ↦ (hred.2 r).ne', fun r ↦ ⟨hlt r, Nat.lt_trans (hred.2 r) (hlt r)⟩, hS⟩
theorem reducedIntersections_subset_pairIntersections (m : ℕ) :
    reducedIntersections idx₀ f a m ⊆ pairIntersections idx₀ f a m := by
  rw [← boundedReducedIntersections_self, ← boundedPairIntersections_self]
  exact boundedReducedIntersections_subset_boundedPairIntersections idx₀ f a m N

/-- Whenever `1 ≤ m` and `k ≤ m`, `boundedReducedIntersections idx₀ f a m k = ∅`. -/
theorem boundedReducedIntersections_eq_empty_of_le {m k : ℕ} (hm : 1 ≤ m) (hk : k ≤ m) :
    boundedReducedIntersections idx₀ f a m k = ∅ := by
  rw [eq_empty_iff_forall_notMem]; rintro _ ⟨_, _, hred, hlt, -⟩
  have := hred.add_one_le_of_lt hm hlt; omega

/-- Whenever `1 ≤ m` and `N ≤ m`, `reducedIntersections idx₀ f a m = ∅`. -/
theorem reducedIntersections_eq_empty_of_le {m : ℕ} (hm : 1 ≤ m) (hN : N ≤ m) :
    reducedIntersections idx₀ f a m = ∅ := by
  rw [← boundedReducedIntersections_self]
  exact boundedReducedIntersections_eq_empty_of_le idx₀ f a hm hN

/-- Finiteness of `pairIntersections idx₀ f a m`. -/
theorem finite_pairIntersections (m : ℕ) : (pairIntersections idx₀ f a m).Finite :=
  (Set.finite_range (fun ij : (Fin m → Fin N) × (Fin m → Fin N) ↦
    ⋂ r, perturbedCoincidenceLocus idx₀ f a (ij.1 r) (ij.2 r))).subset
    fun _ ⟨i, j, _, hS⟩ ↦ ⟨(i, j), hS.symm⟩
theorem finite_boundedPairIntersections (m k : ℕ) :
    (boundedPairIntersections idx₀ f a m k).Finite :=
  (finite_pairIntersections idx₀ f a m).subset fun _ ⟨i, j, hij, _, hS⟩ ↦ ⟨i, j, hij, hS⟩

/-- Finiteness of `reducedIntersections idx₀ f a m`. -/
theorem finite_reducedIntersections (m : ℕ) : (reducedIntersections idx₀ f a m).Finite :=
  (finite_pairIntersections idx₀ f a m).subset
    (reducedIntersections_subset_pairIntersections idx₀ f a m)
theorem finite_boundedReducedIntersections (m k : ℕ) :
    (boundedReducedIntersections idx₀ f a m k).Finite :=
  (finite_boundedPairIntersections idx₀ f a m k).subset
    (boundedReducedIntersections_subset_boundedPairIntersections idx₀ f a m k)
end ReducedSetFamilies

section FiltrationRegularity
variable {V B : Type*} {N : ℕ} {K : PreAbstractSimplicialComplex V}

/-- Face-monotonicity of `perturbedFiltration` on `perturbationCone N`. -/
theorem isFaceMonotone_perturbedFiltration {idx₀ : TauCeti.SetLike.Face K ≃ Fin N}
    (hidx₀ : IsFaceCompatibleOrder K idx₀) {f : Finset V → B → ℝ} {p : B}
    (hf : K.IsFaceMonotone (fun σ ↦ f σ p)) {a : Fin N → ℝ} (ha : a ∈ perturbationCone N) :
    K.IsFaceMonotone (fun σ ↦ perturbedFiltration idx₀ f a σ p) := by
  rw [PreAbstractSimplicialComplex.isFaceMonotone_iff]; intro σ τ hσ hτ hτσ
  have hτK : τ ∈ K := (K.isRelLowerSet_faces hσ).2 hτσ hτ
  rw [perturbedFiltration_of_mem idx₀ f a hτK p, perturbedFiltration_of_mem idx₀ f a hσ p]
  refine add_le_add (hf hσ hτ hτσ) ?_; rcases eq_or_ssubset_of_subset hτσ with rfl | hss
  exacts [le_rfl, mem_perturbationCone_iff.1 ha _ _ (le_of_lt (hidx₀ ⟨τ, hτK⟩ ⟨σ, hσ⟩ hss))]

/-- Continuity of `perturbedFiltration` when `f` is continuous on `B`. -/
theorem isContinuousFiltration_perturbedFiltration [TopologicalSpace B]
    (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) {f : Finset V → B → ℝ}
    (hf : IsContinuousFiltration K f) (a : Fin N → ℝ) :
    IsContinuousFiltration K (perturbedFiltration idx₀ f a) := fun σ hσ ↦ by
  rw [funext (perturbedFiltration_of_mem idx₀ f a hσ)]; exact (hf σ hσ).add continuous_const

/-- Smoothness (`C^∞`) of `perturbedFiltration` when `f` is smooth on `(B, I)`. -/
theorem isSmoothFiltration_perturbedFiltration {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace B]
    [ChartedSpace H B] (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) {f : Finset V → B → ℝ}
    (hf : IsSmoothFiltration I K f) (a : Fin N → ℝ) :
    IsSmoothFiltration I K (perturbedFiltration idx₀ f a) := fun σ hσ ↦ by
  rw [funext (perturbedFiltration_of_mem idx₀ f a hσ)]
  exact (contDiff_fst.add contDiff_snd).contMDiff.comp ((hf σ hσ).prodMk_space contMDiff_const)

/-- Closedness of `perturbedCoincidenceLocus` when `f` is continuous on `B`. -/
theorem isClosed_perturbedCoincidenceLocus [TopologicalSpace B]
    (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) {f : Finset V → B → ℝ}
    (hf : IsContinuousFiltration K f) (a : Fin N → ℝ) (i j : Fin N) :
    IsClosed (perturbedCoincidenceLocus idx₀ f a i j) :=
  have hc := isContinuousFiltration_perturbedFiltration idx₀ hf a
  isClosed_eq (hc (idx₀.symm i).1 (idx₀.symm i).2) (hc (idx₀.symm j).1 (idx₀.symm j).2)

/-- Every set in `pairIntersections idx₀ f a m` is closed when `f` is continuous on `B`. -/
theorem isClosed_of_mem_pairIntersections [TopologicalSpace B]
    (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) {f : Finset V → B → ℝ}
    (hf : IsContinuousFiltration K f) {a : Fin N → ℝ} {m : ℕ} {S : Set B}
    (hS : S ∈ pairIntersections idx₀ f a m) : IsClosed S := by
  obtain ⟨i, j, -, rfl⟩ := hS
  exact isClosed_iInter fun r ↦ isClosed_perturbedCoincidenceLocus idx₀ hf a (i r) (j r)

/-- Every set in `reducedIntersections idx₀ f a m` is closed when `f` is continuous on `B`. -/
theorem isClosed_of_mem_reducedIntersections [TopologicalSpace B]
    (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) {f : Finset V → B → ℝ}
    (hf : IsContinuousFiltration K f) {a : Fin N → ℝ} {m : ℕ} {S : Set B}
    (hS : S ∈ reducedIntersections idx₀ f a m) : IsClosed S :=
  isClosed_of_mem_pairIntersections idx₀ hf
    (reducedIntersections_subset_pairIntersections idx₀ f a m hS)
end FiltrationRegularity

/-! ### 2. Reduction to `m`-reduced form and codimension increase -/

private theorem forall_equiv_subtype_iff {α : Type*} {n : ℕ} {S : Finset α} (e : Fin n ≃ S)
    (P : α → Prop) : (∀ t : Fin n, P (e t).1) ↔ ∀ x ∈ S, P x :=
  ⟨fun h x hx ↦ by
    have heq : (e (e.symm ⟨x, hx⟩)).1 = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
    simpa only [heq] using h (e.symm ⟨x, hx⟩), fun h t ↦ h (e t).1 (e t).2⟩

section ReducedForm
variable {V B : Type*} {N : ℕ} {K : PreAbstractSimplicialComplex V}

private theorem mem_ker_pairDiffLinearMap_iff {m : ℕ} {i j : Fin m → Fin N} {x : Fin N → ℝ} :
    x ∈ LinearMap.ker (pairDiffLinearMap i j) ↔ ∀ r : Fin m, x (i r) = x (j r) := by
  simp only [LinearMap.mem_ker, funext_iff, pairDiffLinearMap_apply, Pi.zero_apply, sub_eq_zero]
  exact forall_congr' fun _ ↦ eq_comm

private theorem exists_isMReducedTuple_ker_eq :
    ∀ (k m : ℕ) (i j : Fin m → Fin N), (∀ r, i r ≠ j r) →
      (∀ r, (i r).1 < k ∧ (j r).1 < k) → ∃ (m' : ℕ) (i' j' : Fin m' → Fin N),
        m' ≤ m ∧ IsMReducedTuple i' j' ∧ (∀ s, (i' s).1 < k) ∧
        LinearMap.ker (pairDiffLinearMap i' j') = LinearMap.ker (pairDiffLinearMap i j) := by
  intro k; induction k with
  | zero =>
    intro m i j _ hlt; rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨0, i, j, le_rfl, ⟨fun ⦃r⦄ _ _ ↦ r.elim0, fun r ↦ r.elim0⟩, fun s ↦ s.elim0, rfl⟩
    · exact (Nat.not_lt_zero _ (hlt ⟨0, hm⟩).1).elim
  | succ k ih =>
    intro m i j hij hlt
    let u : Fin m → Fin N := fun r ↦ max (i r) (j r)
    let v : Fin m → Fin N := fun r ↦ min (i r) (j r)
    have hvu : ∀ r, v r < u r := fun r ↦ min_lt_max.2 (hij r)
    have hu_lt : ∀ r, (u r).1 < k + 1 := fun r ↦ max_lt_iff.2 ⟨(hlt r).1, (hlt r).2⟩
    have hv_lt_k : ∀ r, (v r).1 < k := fun r ↦
      Nat.lt_of_lt_of_le (hvu r) (Nat.le_of_lt_succ (hu_lt r))
    have hker_uv : LinearMap.ker (pairDiffLinearMap u v) =
        LinearMap.ker (pairDiffLinearMap i j) := by
      ext x; simp only [mem_ker_pairDiffLinearMap_iff, u, v]; refine forall_congr' fun r ↦ ?_
      rcases le_total (i r) (j r) with hle | hle <;>
        [simp [max_eq_right hle, min_eq_left hle, eq_comm];
         simp [max_eq_left hle, min_eq_right hle]]
    by_cases hex : ∃ r₀, (u r₀).1 = k
    · obtain ⟨r₀, hr₀⟩ := hex; classical
      let S : Finset (Fin m) := (Finset.univ.erase r₀).filter fun r ↦ ¬ (u r = u r₀ ∧ v r = v r₀)
      have hScard : S.card ≤ m - 1 :=
        (Finset.card_filter_le _ _).trans (by simp [Finset.card_erase_of_mem])
      let uS : Fin m → Fin N := fun r ↦ if u r = u r₀ then v r₀ else u r
      have huS_ne : ∀ r ∈ S, uS r ≠ v r := fun r hr ↦ by
        have hnot := (Finset.mem_filter.1 hr).2; dsimp only [uS]; split_ifs with hur
        exacts [fun heq ↦ hnot ⟨hur, heq.symm⟩, (hvu r).ne']
      have huS_lt : ∀ r ∈ S, (uS r).1 < k ∧ (v r).1 < k := fun r _ ↦ by
        refine ⟨?_, hv_lt_k r⟩; dsimp only [uS]; split_ifs with hur
        · exact hv_lt_k r₀
        · have : (u r).1 ≠ k := fun hval ↦ hur (Fin.ext (hval.trans hr₀.symm))
          have := hu_lt r; omega
      have heq_sys : ∀ x : Fin N → ℝ, (∀ r, x (u r) = x (v r)) ↔
          x (u r₀) = x (v r₀) ∧ ∀ r ∈ S, x (uS r) = x (v r) := fun x ↦ by
        refine ⟨fun hx ↦ ⟨hx r₀, fun r _ ↦ ?_⟩, fun ⟨hx₀, hxS⟩ r ↦ ?_⟩
        · dsimp only [uS]; split_ifs with hur <;> [rw [← hx r₀, ← hur, hx r]; exact hx r]
        · by_cases hrr₀ : r = r₀
          · subst hrr₀; exact hx₀
          · by_cases hdup : u r = u r₀ ∧ v r = v r₀
            · rw [hdup.1, hdup.2, hx₀]
            · have hSr := hxS r
                (Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hrr₀, Finset.mem_univ r⟩, hdup⟩)
              dsimp only [uS] at hSr; split_ifs at hSr with hur
              exacts [by rw [hur, hx₀, hSr], hSr]
      let e : Fin S.card ≃ S := S.equivFin.symm
      obtain ⟨m'', i'', j'', hm''le, hred'', hlt'', hker''⟩ :=
        ih S.card (fun t ↦ uS (e t).1) (fun t ↦ v (e t).1)
          (fun t ↦ huS_ne (e t).1 (e t).2) (fun t ↦ huS_lt (e t).1 (e t).2)
      let i' : Fin (m'' + 1) → Fin N := Fin.cons (u r₀) i''
      let j' : Fin (m'' + 1) → Fin N := Fin.cons (v r₀) j''
      have hred' : IsMReducedTuple i' j' := by
        refine ⟨?_, fun s ↦ Fin.cases (hvu r₀) (fun t ↦ hred''.2 t) s⟩
        intro a b; refine Fin.cases ?_ (fun a' ↦ ?_) a <;> refine Fin.cases ?_ (fun b' ↦ ?_) b
        · exact fun hab ↦ (lt_irrefl _ hab).elim
        · intro _; simp only [i', Fin.cons_zero, Fin.cons_succ]
          rw [Fin.lt_def, hr₀]; exact hlt'' b'
        · exact fun hab ↦ (Nat.not_lt_zero _ hab).elim
        · intro hab; simp only [i', Fin.cons_succ]; exact hred''.1 (Fin.succ_lt_succ_iff.1 hab)
      have hlt' : ∀ s, (i' s).1 < k + 1 := fun s ↦
        Fin.cases (by simp only [i', Fin.cons_zero, hr₀]; exact Nat.lt_succ_self k)
          (fun t ↦ Nat.lt_succ_of_lt (hlt'' t)) s
      refine ⟨m'' + 1, i', j', by have := r₀.2; omega, hred', hlt', ?_⟩; rw [← hker_uv]; ext x
      rw [mem_ker_pairDiffLinearMap_iff, mem_ker_pairDiffLinearMap_iff, heq_sys,
        Fin.forall_iff_succ]; simp only [i', j', Fin.cons_zero, Fin.cons_succ]
      have hker_x := SetLike.ext_iff.1 hker'' x
      rw [mem_ker_pairDiffLinearMap_iff, mem_ker_pairDiffLinearMap_iff,
        forall_equiv_subtype_iff e (fun r ↦ x (uS r) = x (v r))] at hker_x
      exact and_congr_right fun _ ↦ hker_x
    · push Not at hex
      obtain ⟨m', i', j', hm'le, hred', hlt', hker'⟩ := ih m u v (fun r ↦ (hvu r).ne')
        fun r ↦ ⟨by have := hu_lt r; have := hex r; omega, hv_lt_k r⟩
      exact ⟨m', i', j', hm'le, hred', fun s ↦ Nat.lt_succ_of_lt (hlt' s), hker'.trans hker_uv⟩

/-- For any `m`-reduced tuple `(i, j : Fin m → Fin N)`, `m ≤ N` and
`finrank ℝ (ker (pairDiffLinearMap i j)) = N - m`. -/
theorem finrank_ker_pairDiffLinearMap_of_isMReducedTuple {m : ℕ} {i j : Fin m → Fin N}
    (h : IsMReducedTuple i j) :
    m ≤ N ∧ Module.finrank ℝ (LinearMap.ker (pairDiffLinearMap i j)) = N - m := by
  have hrange : Module.finrank ℝ (LinearMap.range (pairDiffLinearMap i j)) = m := by
    rw [LinearMap.range_eq_top.2 (surjective_reducedDiffLinearMap h.1 h.2), finrank_top,
      Module.finrank_fin_fun]
  have hrn := LinearMap.finrank_range_add_finrank_ker (pairDiffLinearMap i j)
  rw [hrange, Module.finrank_fin_fun] at hrn; omega

private theorem iInter_perturbedCoincidenceLocus_eq_preimage_ker
    (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) (f : Finset V → B → ℝ) (a : Fin N → ℝ)
    {m : ℕ} (i j : Fin m → Fin N) :
    (⋂ r, perturbedCoincidenceLocus idx₀ f a (i r) (j r)) =
      (fun p k ↦ perturbedFiltration idx₀ f a (idx₀.symm k).1 p) ⁻¹'
        (LinearMap.ker (pairDiffLinearMap i j) : Set (Fin N → ℝ)) := by
  ext p; simp only [mem_iInter, mem_perturbedCoincidenceLocus_iff, mem_preimage, SetLike.mem_coe,
    mem_ker_pairDiffLinearMap_iff]

/-- **Reduction to `m`-Reduced Form.** Every
`S ∈ boundedPairIntersections idx₀ f a m k` (`1 ≤ m`) belongs to
`boundedReducedIntersections idx₀ f a m' k` for some `1 ≤ m' ≤ m`. -/
theorem mem_boundedReducedIntersections_le (idx₀ : TauCeti.SetLike.Face K ≃ Fin N)
    (f : Finset V → B → ℝ) (a : Fin N → ℝ) {m : ℕ} (hm : 1 ≤ m) (k : ℕ)
    {S : Set B} (hS : S ∈ boundedPairIntersections idx₀ f a m k) :
    ∃ m' : ℕ, 1 ≤ m' ∧ m' ≤ m ∧ S ∈ boundedReducedIntersections idx₀ f a m' k := by
  obtain ⟨i, j, hij, hlt, rfl⟩ := hS
  obtain ⟨m', i', j', hm'le, hred', hlt', hker'⟩ := exists_isMReducedTuple_ker_eq k m i j hij hlt
  have hm'1 : 1 ≤ m' := by
    by_contra hm'0; obtain rfl : m' = 0 := by omega
    have hmem : (fun t : Fin N ↦ (t.1 : ℝ)) ∈ LinearMap.ker (pairDiffLinearMap i' j') :=
      mem_ker_pairDiffLinearMap_iff.2 fun r ↦ r.elim0
    rw [hker', mem_ker_pairDiffLinearMap_iff] at hmem
    exact hij ⟨0, hm⟩ (Fin.ext (Nat.cast_injective (R := ℝ) (hmem ⟨0, hm⟩)))
  refine ⟨m', hm'1, hm'le, i', j', hred', hlt', ?_⟩
  rw [iInter_perturbedCoincidenceLocus_eq_preimage_ker,
    iInter_perturbedCoincidenceLocus_eq_preimage_ker, hker']

/-- **Unbounded Reduction to `m`-Reduced Form (`\label{lem:reduced_form}`, `k = N`).** Every
`S ∈ pairIntersections idx₀ f a m` (`1 ≤ m`) belongs to `reducedIntersections idx₀ f a m'` for
some `1 ≤ m' ≤ m`. -/
theorem mem_reducedIntersections_le (idx₀ : TauCeti.SetLike.Face K ≃ Fin N)
    (f : Finset V → B → ℝ) (a : Fin N → ℝ) {m : ℕ} (hm : 1 ≤ m)
    {S : Set B} (hS : S ∈ pairIntersections idx₀ f a m) :
    ∃ m' : ℕ, 1 ≤ m' ∧ m' ≤ m ∧ S ∈ reducedIntersections idx₀ f a m' := by
  rw [← boundedPairIntersections_self] at hS
  obtain ⟨m', hm'1, hm'le, hmem⟩ := mem_boundedReducedIntersections_le idx₀ f a hm N hS
  exact ⟨m', hm'1, hm'le, (boundedReducedIntersections_self idx₀ f a m') ▸ hmem⟩

/-- **Strict Codimension Increase of Distinct Reduced Intersections.**
If `S₁` and `S₂` are distinct elements of `reducedIntersections idx₀ f a m`, then `S₁ ∩ S₂` lies
in `reducedIntersections idx₀ f a m'` for some `m' > m`. -/
theorem inter_mem_reducedIntersections_gt (idx₀ : TauCeti.SetLike.Face K ≃ Fin N)
    (f : Finset V → B → ℝ) (a : Fin N → ℝ) {m : ℕ}
    {S₁ S₂ : Set B} (hS₁ : S₁ ∈ reducedIntersections idx₀ f a m)
    (hS₂ : S₂ ∈ reducedIntersections idx₀ f a m) (hne : S₁ ≠ S₂) :
    ∃ m' : ℕ, m < m' ∧ S₁ ∩ S₂ ∈ reducedIntersections idx₀ f a m' := by
  obtain ⟨i₁, j₁, hred₁, rfl⟩ := hS₁; obtain ⟨i₂, j₂, hred₂, rfl⟩ := hS₂
  let W₁ := LinearMap.ker (pairDiffLinearMap i₁ j₁)
  let W₂ := LinearMap.ker (pairDiffLinearMap i₂ j₂)
  have ⟨hmN, hd₁⟩ := finrank_ker_pairDiffLinearMap_of_isMReducedTuple hred₁
  have ⟨_, hd₂⟩ := finrank_ker_pairDiffLinearMap_of_isMReducedTuple hred₂
  have hW_ne : W₁ ≠ W₂ := fun hEq ↦ hne <| by
    rw [iInter_perturbedCoincidenceLocus_eq_preimage_ker,
      iInter_perturbedCoincidenceLocus_eq_preimage_ker]
    exact congrArg _ (congrArg SetLike.coe hEq)
  have hnotle : ¬ W₁ ≤ W₂ := fun hle ↦
    hW_ne (Submodule.eq_of_le_of_finrank_eq hle (hd₁.trans hd₂.symm))
  have hdim_inf : Module.finrank ℝ ↥(W₁ ⊓ W₂) < N - m :=
    hd₁ ▸ Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne inf_le_left fun heq ↦ hnotle (inf_eq_left.1 heq))
  let i₁₂ : Fin (m + m) → Fin N := Fin.addCases i₁ i₂
  let j₁₂ : Fin (m + m) → Fin N := Fin.addCases j₁ j₂
  have hij₁₂ : ∀ r, i₁₂ r ≠ j₁₂ r := fun r ↦
    Fin.addCases (motive := fun r ↦ i₁₂ r ≠ j₁₂ r)
      (fun s ↦ by simp only [i₁₂, j₁₂, Fin.addCases_left]; exact (hred₁.2 s).ne')
      (fun s ↦ by simp only [i₁₂, j₁₂, Fin.addCases_right]; exact (hred₂.2 s).ne') r
  have hker₁₂ : LinearMap.ker (pairDiffLinearMap i₁₂ j₁₂) = W₁ ⊓ W₂ := by
    ext x; rw [mem_ker_pairDiffLinearMap_iff, Submodule.mem_inf, mem_ker_pairDiffLinearMap_iff,
      mem_ker_pairDiffLinearMap_iff]
    exact ⟨fun h ↦ ⟨fun r ↦ by simpa only [i₁₂, j₁₂, Fin.addCases_left] using h (Fin.castAdd m r),
        fun r ↦ by simpa only [i₁₂, j₁₂, Fin.addCases_right] using h (Fin.natAdd m r)⟩,
      fun ⟨h₁, h₂⟩ r ↦ Fin.addCases (motive := fun r ↦ x (i₁₂ r) = x (j₁₂ r))
        (fun s ↦ by simpa only [i₁₂, j₁₂, Fin.addCases_left] using h₁ s)
        (fun s ↦ by simpa only [i₁₂, j₁₂, Fin.addCases_right] using h₂ s) r⟩
  obtain ⟨m', i', j', _, hred', _, hker'⟩ :=
    exists_isMReducedTuple_ker_eq (N := N) N (m + m) i₁₂ j₁₂ hij₁₂ fun r ↦ ⟨(i₁₂ r).2, (j₁₂ r).2⟩
  have ⟨_, hd'⟩ := finrank_ker_pairDiffLinearMap_of_isMReducedTuple hred'
  have hdim_eq : Module.finrank ℝ ↥(W₁ ⊓ W₂) = N - m' := by rw [← hker₁₂, ← hker', hd']
  refine ⟨m', by omega, i', j', hred', ?_⟩
  have hW_cap : (W₁ : Set (Fin N → ℝ)) ∩ (W₂ : Set (Fin N → ℝ)) =
      ((W₁ ⊓ W₂ : Submodule ℝ (Fin N → ℝ)) : Set (Fin N → ℝ)) := rfl
  rw [iInter_perturbedCoincidenceLocus_eq_preimage_ker,
    iInter_perturbedCoincidenceLocus_eq_preimage_ker,
    iInter_perturbedCoincidenceLocus_eq_preimage_ker, ← preimage_inter, hW_cap, ← hker₁₂, ← hker']
end ReducedForm

/-! ### 3. Open-cover lifting, generic submanifolds, and tangent-space intersections -/

/-- **Finite Open Cover Graph-Component Lifting.** Every topological
space `B` admits a finite open cover `{U k}` and vertex-disjoint block partitions `P k` of
`Finset.univ : Finset (Fin m)` lifting `(⋂ r ∈ S, I_a(σ_{i r}, σ_{j r})) ∩ U k` to
`π(⋂ r ∈ S, (M_{a, i r} ∩ M_{a, j r})) ∩ U k`. -/
theorem exists_openCover_lift_perturbedGraphs {V B : Type*} [TopologicalSpace B] {N m : ℕ}
    {K : PreAbstractSimplicialComplex V} (idx₀ : TauCeti.SetLike.Face K ≃ Fin N)
    (f : Finset V → B → ℝ) (a : Fin N → ℝ) (i j : Fin m → Fin N) :
    ∃ (numU : ℕ) (U : Fin numU → Set B) (P : Fin numU → Finset (Finset (Fin m))),
      0 < numU ∧ (∀ k, IsOpen (U k)) ∧ (⋃ k, U k) = Set.univ ∧ (∀ k, ∀ S ∈ P k, S.Nonempty) ∧
      (∀ k, ((P k : Set (Finset (Fin m)))).PairwiseDisjoint id) ∧
      (∀ k, (P k).sup id = Finset.univ) ∧
      (∀ k, ∀ S₁ ∈ P k, ∀ S₂ ∈ P k, S₁ ≠ S₂ →
        Disjoint (S₁.biUnion fun r ↦ ({i r, j r} : Finset (Fin N)))
          (S₂.biUnion fun r ↦ ({i r, j r} : Finset (Fin N)))) ∧
      (∀ k, ∀ S ∈ P k, (Prod.fst '' (⋂ r ∈ S,
        (perturbedSimplexGraph idx₀ f a (i r) ∩ perturbedSimplexGraph idx₀ f a (j r)))) ∩ U k =
          (⋂ r ∈ S, perturbedCoincidenceLocus idx₀ f a (i r) (j r)) ∩ U k) := by
  obtain ⟨P₀, hne, hdisj, hsup, hvdisj, hproj⟩ :=
    exists_vertexDisjoint_partition_proj_inter_graphs
      (fun k : Fin N ↦ perturbedFiltration idx₀ f a (idx₀.symm k).1) i j
  exact ⟨1, fun _ ↦ Set.univ, fun _ ↦ P₀, zero_lt_one, fun _ ↦ isOpen_univ,
    iUnion_const Set.univ, fun _ ↦ hne, fun _ ↦ hdisj, fun _ ↦ hsup, fun _ ↦ hvdisj,
    fun _ S hS ↦ by rw [inter_univ, inter_univ]; exact hproj S hS⟩

private def baseDiffMap {V B : Type*} {N m : ℕ} {K : PreAbstractSimplicialComplex V}
    (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) (f : Finset V → B → ℝ)
    (i j : Fin m → Fin N) (p : B) (r : Fin m) : ℝ :=
  f (idx₀.symm (i r)).1 p - f (idx₀.symm (j r)).1 p

private theorem preimage_baseDiffMap_eq_iInter {V B : Type*} {N m : ℕ}
    {K : PreAbstractSimplicialComplex V} (idx₀ : TauCeti.SetLike.Face K ≃ Fin N)
    (f : Finset V → B → ℝ) (a : Fin N → ℝ) (i j : Fin m → Fin N) :
    baseDiffMap idx₀ f i j ⁻¹' {pairDiffLinearMap i j a} =
      ⋂ r, perturbedCoincidenceLocus idx₀ f a (i r) (j r) := by
  ext p; simp only [mem_preimage, mem_singleton_iff, funext_iff, baseDiffMap,
    pairDiffLinearMap_apply, mem_iInter, mem_perturbedCoincidenceLocus_iff,
    perturbedFiltration_symm_apply]
  exact forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

section GenericManifoldsAndTangentSpaces
variable {E H B V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B]
  {N : ℕ} {K : PreAbstractSimplicialComplex V}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ B] in
private theorem contMDiff_baseDiffMap (idx₀ : TauCeti.SetLike.Face K ≃ Fin N)
    {f : Finset V → B → ℝ} (hf : IsSmoothFiltration I K f) {m : ℕ} (i j : Fin m → Fin N) :
    ContMDiff I 𝓘(ℝ, Fin m → ℝ) ∞ (baseDiffMap idx₀ f i j) :=
  contMDiff_pi_module_iff.2 fun r ↦ (contDiff_fst.sub contDiff_snd).contMDiff.comp
    ((hf (idx₀.symm (i r)).1 (idx₀.symm (i r)).2).prodMk_space
      (hf (idx₀.symm (j r)).1 (idx₀.symm (j r)).2))

private def IsAllReducedPerturbationRegular (I : ModelWithCorners ℝ E H)
    (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) (f : Finset V → B → ℝ) (a : Fin N → ℝ) : Prop :=
  ∀ (m : ℕ) (i j : Fin m → Fin N), IsMReducedTuple i j →
    TauCeti.IsRegularValue I 𝓘(ℝ, Fin m → ℝ) (baseDiffMap idx₀ f i j) (pairDiffLinearMap i j a)

private theorem ae_isAllReducedPerturbationRegular [CompactSpace B]
    (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) {f : Finset V → B → ℝ}
    (hf : IsSmoothFiltration I K f) :
    ∀ᵐ a ∂(MeasureTheory.volume : Measure (Fin N → ℝ)),
      IsAllReducedPerturbationRegular I idx₀ f a := by
  let Idx := Σ m : Fin (N + 1), {ij : (Fin m.1 → Fin N) × (Fin m.1 → Fin N) //
    IsMReducedTuple ij.1 ij.2}
  exact (eventually_all.2 fun x : Idx ↦ ae_isRegularValue_comp_surjective_linearMap
    (contMDiff_baseDiffMap idx₀ hf x.2.1.1 x.2.1.2) (pairDiffLinearMap x.2.1.1 x.2.1.2)
    (surjective_reducedDiffLinearMap x.2.2.1 x.2.2.2)).mono fun a ha m i j hred ↦
    ha ⟨⟨m, Nat.lt_succ_of_le (finrank_ker_pairDiffLinearMap_of_isMReducedTuple hred).1⟩,
      ⟨(i, j), hred⟩⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ B] in
private theorem isRegularPoint_real_iff_mvfderiv {E' H' M' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M'] [ChartedSpace H' M'] {g : M' → ℝ} {p : M'} :
    TauCeti.IsRegularPoint I' 𝓘(ℝ) g p ↔ ∀ r : ℝ, ∃ v, mvfderiv I' g p v = r := by
  rw [TauCeti.isRegularPoint_iff]; refine ⟨fun hsurj r ↦ ?_, fun hsurj w ↦ ?_⟩
  · obtain ⟨v, hv⟩ := hsurj ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (g p)).symm r)
    exact ⟨v, by rw [mvfderiv_apply_eq_mfderiv_apply, hv]; rfl⟩
  · obtain ⟨v, hv⟩ := hsurj (NormedSpace.fromTangentSpace (𝕜 := ℝ) (g p) w)
    exact ⟨v, (NormedSpace.fromTangentSpace (𝕜 := ℝ) (g p)).injective
      (by rw [NormedSpace.fromTangentSpace_apply, ← mvfderiv_apply_eq_mfderiv_apply, hv])⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ B] in
private theorem mvfderiv_sub_apply_real {g₁ g₂ : B → ℝ} (hg₁ : ContMDiff I 𝓘(ℝ) ∞ g₁)
    (hg₂ : ContMDiff I 𝓘(ℝ) ∞ g₂) (p : B) (v : TangentSpace I p) :
    mvfderiv I (fun q ↦ g₁ q - g₂ q) p v = mvfderiv I g₁ p v - mvfderiv I g₂ p v := by
  change mvfderiv I (g₁ - g₂) p v = _
  rw [mvfderiv_sub ((hg₁ p).mdifferentiableAt (by simp)) ((hg₂ p).mdifferentiableAt (by simp)),
    sub_apply]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ B] in
private theorem mvfderiv_perturbed_sub_apply (idx₀ : TauCeti.SetLike.Face K ≃ Fin N)
    {f : Finset V → B → ℝ} (hf : IsSmoothFiltration I K f) (a : Fin N → ℝ)
    (u w : Fin N) (p : B) (v : TangentSpace I p) :
    mvfderiv I (fun q ↦ perturbedFiltration idx₀ f a (idx₀.symm u).1 q -
      perturbedFiltration idx₀ f a (idx₀.symm w).1 q) p v =
      mvfderiv I (f (idx₀.symm u).1) p v - mvfderiv I (f (idx₀.symm w).1) p v := by
  have hconst : ∀ k, mvfderiv I (perturbedFiltration idx₀ f a (idx₀.symm k).1) p v =
      mvfderiv I (f (idx₀.symm k).1) p v := fun k ↦ by
    have hfun : perturbedFiltration idx₀ f a (idx₀.symm k).1 = f (idx₀.symm k).1 + fun _ ↦ a k :=
      funext (perturbedFiltration_symm_apply idx₀ f a k)
    have hc0 : mvfderiv I (fun _ : B ↦ a k) p v = 0 := by
      rw [mvfderiv_apply_eq_mfderiv_apply, mfderiv_const, zero_apply]; rfl
    rw [hfun, mvfderiv_add (((hf (idx₀.symm k).1 (idx₀.symm k).2) p).mdifferentiableAt (by simp))
      mdifferentiableAt_const, add_apply, hc0, add_zero]
  have hf_a := isSmoothFiltration_perturbedFiltration idx₀ hf a
  rw [mvfderiv_sub_apply_real (hf_a (idx₀.symm u).1 (idx₀.symm u).2)
    (hf_a (idx₀.symm w).1 (idx₀.symm w).2), hconst u, hconst w]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ B] in
private theorem isRegularValue_scalar_diff_of_allReducedRegular
    (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) {f : Finset V → B → ℝ}
    (hf : IsSmoothFiltration I K f) {a : Fin N → ℝ}
    (ha : IsAllReducedPerturbationRegular I idx₀ f a) {u w : Fin N} (huw : u ≠ w) :
    TauCeti.IsRegularValue I 𝓘(ℝ)
      (fun p ↦ perturbedFiltration idx₀ f a (idx₀.symm u).1 p -
        perturbedFiltration idx₀ f a (idx₀.symm w).1 p) 0 := by
  have hsingle : ∀ {x y : Fin N}, y < x → TauCeti.IsRegularValue I 𝓘(ℝ)
      (fun p ↦ f (idx₀.symm x).1 p - f (idx₀.symm y).1 p) (a y - a x) := fun {x y} hyx ↦
    (isRegularValue_fin_one_iff (contMDiff_baseDiffMap idx₀ hf (fun _ ↦ x) (fun _ ↦ y))).1
      (ha 1 (fun _ ↦ x) (fun _ ↦ y)
        ⟨fun r s hrs ↦ (lt_irrefl _ (Subsingleton.elim r s ▸ hrs)).elim, fun _ ↦ hyx⟩)
  have hfu := hf (idx₀.symm u).1 (idx₀.symm u).2; have hfw := hf (idx₀.symm w).1 (idx₀.symm w).2
  rw [TauCeti.isRegularValue_iff]; intro p hp0; rw [isRegularPoint_real_iff_mvfderiv]; intro r
  simp only [perturbedFiltration_symm_apply] at hp0
  rcases lt_or_gt_of_ne huw with hlt | hgt
  · obtain ⟨v, hv⟩ := (isRegularPoint_real_iff_mvfderiv.1
      ((TauCeti.isRegularValue_iff.1 (hsingle hlt)) p (by linarith))) (-r)
    exact ⟨v, by linarith [mvfderiv_perturbed_sub_apply idx₀ hf a u w p v, hv,
      mvfderiv_sub_apply_real hfw hfu p v]⟩
  · obtain ⟨v, hv⟩ := (isRegularPoint_real_iff_mvfderiv.1
      ((TauCeti.isRegularValue_iff.1 (hsingle hgt)) p (by linarith))) r
    exact ⟨v, by linarith [mvfderiv_perturbed_sub_apply idx₀ hf a u w p v, hv,
      mvfderiv_sub_apply_real hfu hfw p v]⟩

/-- **Generic Smooth Submanifolds and Transverse Simplex Graphs.** For
almost every `a` in `perturbationCone N`, distinct perturbed simplex graphs intersect transversely
in `B × ℝ`, every `S ∈ reducedIntersections idx₀ f a m` (`1 ≤ m ≤ finrank ℝ E`) is a smooth
`(finrank ℝ E - m)`-dimensional embedded submanifold of `B`, and every `S` with `m > finrank ℝ E`
is empty. -/
theorem ae_manifolds_and_transverse_graphs [CompactSpace B]
    (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) {f : Finset V → B → ℝ}
    (hf : IsSmoothFiltration I K f) :
    ∀ᵐ a ∂(MeasureTheory.volume.restrict (perturbationCone N)),
      (∀ i j : Fin N, i ≠ j → IsTransverseSubmanifolds (I.prod 𝓘(ℝ))
        (perturbedSimplexGraph idx₀ f a i) (perturbedSimplexGraph idx₀ f a j)) ∧
      (∀ m : ℕ, 1 ≤ m → m ≤ Module.finrank ℝ E → ∀ S ∈ reducedIntersections idx₀ f a m,
        Manifold.IsEmbeddedSubmanifold I ∞ (Module.finrank ℝ E - m) S) ∧
      (∀ m : ℕ, Module.finrank ℝ E < m → ∀ S ∈ reducedIntersections idx₀ f a m, S = ∅) := by
  refine ae_restrict_perturbationCone_of_ae
    ((ae_isAllReducedPerturbationRegular idx₀ hf).mono fun a ha ↦ ⟨?_, ?_, ?_⟩)
  · intro i j hij; have hf_a := isSmoothFiltration_perturbedFiltration idx₀ hf a
    rw [perturbedSimplexGraph, perturbedSimplexGraph, isTransverseSubmanifolds_functionGraph_iff
      (hf_a (idx₀.symm i).1 (idx₀.symm i).2) (hf_a (idx₀.symm j).1 (idx₀.symm j).2)]
    exact isRegularValue_scalar_diff_of_allReducedRegular idx₀ hf ha hij
  · rintro m _ hm S ⟨i, j, hred, rfl⟩; rw [← preimage_baseDiffMap_eq_iInter]
    exact isEmbeddedSubmanifold_preimage_of_isRegularValue
      (contMDiff_baseDiffMap idx₀ hf i j) (ha m i j hred) hm
  · rintro m hm S ⟨i, j, hred, rfl⟩; rw [← preimage_baseDiffMap_eq_iInter]
    exact preimage_eq_empty_of_isRegularValue_of_finrank_lt (ha m i j hred) hm

/-- **Generic Tangent Spaces of Intersected Simplex Graphs.**
For almost every `a` in `perturbationCone N` and every `J : Finset (Fin N)`,
`⋂ j ∈ J, perturbedSimplexGraph idx₀ f a j` is a smooth embedded submanifold of `B × ℝ` whose
tangent subspace equals `⨅ j ∈ J, T_q(M_{a, j})` at every point `q` in the intersection. -/
theorem ae_submanifoldTangentSubspace_iInter_graphs [CompactSpace B]
    (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) {f : Finset V → B → ℝ}
    (hf : IsSmoothFiltration I K f) :
    ∀ᵐ a ∂(MeasureTheory.volume.restrict (perturbationCone N)), ∀ J : Finset (Fin N),
      (∃ d ≤ Module.finrank ℝ (E × ℝ), Manifold.IsEmbeddedSubmanifold (I.prod 𝓘(ℝ)) ∞ d
        (⋂ j ∈ J, perturbedSimplexGraph idx₀ f a j)) ∧
      ∀ q ∈ ⋂ j ∈ J, perturbedSimplexGraph idx₀ f a j,
        Manifold.submanifoldTangentSubspace (I.prod 𝓘(ℝ))
            (⋂ j ∈ J, perturbedSimplexGraph idx₀ f a j) q =
          ⨅ j ∈ J, Manifold.submanifoldTangentSubspace (I.prod 𝓘(ℝ))
            (perturbedSimplexGraph idx₀ f a j) q := by
  refine ae_restrict_perturbationCone_of_ae (eventually_all.2 fun J ↦ ?_)
  by_cases hJ : J.Nonempty
  · classical
    let e : Fin J.card ≃ J := J.equivFin.symm
    let G : B × ℝ → (Fin J.card → ℝ) := fun q r ↦ q.2 - f (idx₀.symm (e r).1).1 q.1
    have hG : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ, Fin J.card → ℝ) ∞ G :=
      contMDiff_pi_module_iff.2 fun r ↦ (contDiff_fst.sub contDiff_snd).contMDiff.comp
        (contMDiff_snd.prodMk_space
          ((hf (idx₀.symm (e r).1).1 (idx₀.symm (e r).1).2).comp contMDiff_fst))
    let L : (Fin N → ℝ) →ₗ[ℝ] (Fin J.card → ℝ) :=
      { toFun := fun a r ↦ a (e r).1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hL_surj : Surjective L := fun y ↦
      ⟨fun x ↦ if hx : x ∈ J then y (e.symm ⟨x, hx⟩) else 0, funext fun r ↦ by simp [L, (e r).2]⟩
    refine (ae_isRegularValue_comp_surjective_linearMap hG L hL_surj).mono fun a hreg ↦ ?_
    have hpre_coord : ∀ r, (fun q ↦ G q r) ⁻¹' {L a r} = perturbedSimplexGraph idx₀ f a (e r).1 :=
      fun r ↦ by ext q; simp only [mem_preimage, mem_singleton_iff, G, L, LinearMap.coe_mk,
        AddHom.coe_mk, mem_perturbedSimplexGraph_iff, perturbedFiltration_symm_apply]; constructor
        <;> (intros; linarith)
    have hpre_all : G ⁻¹' {L a} = ⋂ j ∈ J, perturbedSimplexGraph idx₀ f a j := by
      ext q; simp only [mem_preimage, mem_singleton_iff, funext_iff, mem_iInter]
      exact (forall_congr' fun r ↦ Set.ext_iff.1 (hpre_coord r) q).trans
        (forall_equiv_subtype_iff e fun j ↦ q ∈ perturbedSimplexGraph idx₀ f a j)
    have hreg_coord : ∀ r, TauCeti.IsRegularValue (I.prod 𝓘(ℝ)) 𝓘(ℝ) (fun q ↦ G q r) (L a r) :=
      fun r ↦ by
        rw [TauCeti.isRegularValue_iff]; intro q _; rw [isRegularPoint_real_iff_mvfderiv]; intro t
        let v : TangentSpace (I.prod 𝓘(ℝ)) q := ((0 : E), t)
        have h2 : MDifferentiableAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) (f (idx₀.symm (e r).1).1 ∘ Prod.fst) q :=
          (((hf (idx₀.symm (e r).1).1 (idx₀.symm (e r).1).2) q.1).mdifferentiableAt
            (by simp)).comp q mdifferentiableAt_fst
        refine ⟨v, ?_⟩
        change mvfderiv (I.prod 𝓘(ℝ)) (Prod.snd - f (idx₀.symm (e r).1).1 ∘ Prod.fst) q v = t
        rw [mvfderiv_sub mdifferentiableAt_snd h2, sub_apply, mvfderiv_apply_eq_mfderiv_apply,
          TauCeti.mfderiv_snd_apply, TauCeti.mvfderiv_comp_fst_apply]
        change t - mvfderiv I (f (idx₀.symm (e r).1).1) q.1 (0 : TangentSpace I q.1) = t
        rw [map_zero, sub_zero]
    refine ⟨?_, fun q hq ↦ ?_⟩
    · rw [← hpre_all]; by_cases hk : J.card ≤ Module.finrank ℝ (E × ℝ)
      · exact ⟨Module.finrank ℝ (E × ℝ) - J.card, Nat.sub_le _ _,
          isEmbeddedSubmanifold_preimage_of_isRegularValue hG hreg hk⟩
      · rw [preimage_eq_empty_of_isRegularValue_of_finrank_lt hreg (not_le.1 hk)]
        exact ⟨0, Nat.zero_le _, Manifold.isEmbeddedSubmanifold_empty _ _ (Nat.zero_le _)⟩
    · rw [← hpre_all,
        submanifoldTangentSubspace_preimage_eq_iInf_coord hG hreg hreg_coord (hpre_all.symm ▸ hq)]
      simp_rw [hpre_coord]; ext v; simp only [Submodule.mem_iInf]
      exact forall_equiv_subtype_iff e fun j ↦
        v ∈ Manifold.submanifoldTangentSubspace (I.prod 𝓘(ℝ)) (perturbedSimplexGraph idx₀ f a j) q
  · rw [Finset.not_nonempty_iff_eq_empty] at hJ; subst hJ
    refine Filter.Eventually.of_forall fun _ ↦ ⟨?_, fun q _ ↦ ?_⟩
    · simp only [Finset.notMem_empty, iInter_of_empty, iInter_univ]
      exact ⟨Module.finrank ℝ (E × ℝ), le_rfl,
        Manifold.isEmbeddedSubmanifold_univ (I.prod 𝓘(ℝ)) ∞⟩
    · simp only [Finset.notMem_empty, iInter_of_empty, iInter_univ, iInf_of_empty, iInf_top]
      exact Manifold.submanifoldTangentSubspace_of_isOpen isOpen_univ (mem_univ q)

private theorem mem_submanifoldTangentSubspace_coincidenceLocus_iff
    (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) {f : Finset V → B → ℝ}
    (hf : IsSmoothFiltration I K f) {a : Fin N → ℝ}
    (ha : IsAllReducedPerturbationRegular I idx₀ f a) {u w : Fin N}
    {p : B} (hp : p ∈ perturbedCoincidenceLocus idx₀ f a u w) (v : TangentSpace I p) :
    v ∈ Manifold.submanifoldTangentSubspace I (perturbedCoincidenceLocus idx₀ f a u w) p ↔
      mvfderiv I (f (idx₀.symm u).1) p v = mvfderiv I (f (idx₀.symm w).1) p v := by
  by_cases huw : u = w
  · subst huw; rw [perturbedCoincidenceLocus_self,
      Manifold.submanifoldTangentSubspace_of_isOpen isOpen_univ (mem_univ p)]
    exact iff_of_true Submodule.mem_top rfl
  · let h : B → ℝ := fun q ↦ perturbedFiltration idx₀ f a (idx₀.symm u).1 q -
      perturbedFiltration idx₀ f a (idx₀.symm w).1 q
    have hf_a := isSmoothFiltration_perturbedFiltration idx₀ hf a
    have hh : ContMDiff I 𝓘(ℝ) ∞ h := (contDiff_fst.sub contDiff_snd).contMDiff.comp
      ((hf_a (idx₀.symm u).1 (idx₀.symm u).2).prodMk_space (hf_a (idx₀.symm w).1 (idx₀.symm w).2))
    have hpre : h ⁻¹' {(0 : ℝ)} = perturbedCoincidenceLocus idx₀ f a u w := by
      ext q; simp [h, sub_eq_zero]
    rw [← hpre, Manifold.submanifoldTangentSubspace_preimage_regularValue
      (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp) hh BoundarylessManifold.isInteriorPoint
      (isRegularValue_scalar_diff_of_allReducedRegular idx₀ hf ha huw) (hpre ▸ hp),
      LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      ← (NormedSpace.fromTangentSpace (𝕜 := ℝ) (h p)).map_eq_zero_iff,
      NormedSpace.fromTangentSpace_apply, ← mvfderiv_apply_eq_mfderiv_apply,
      mvfderiv_perturbed_sub_apply idx₀ hf a u w p v, sub_eq_zero]

private theorem isEmbeddedSubmanifold_and_tangent_iInter_of_allReducedRegular
    (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) {f : Finset V → B → ℝ}
    (hf : IsSmoothFiltration I K f) {a : Fin N → ℝ}
    (ha : IsAllReducedPerturbationRegular I idx₀ f a)
    {ι : Type*} [Finite ι] (u w : ι → Fin N) :
    (∃ d ≤ Module.finrank ℝ E, Manifold.IsEmbeddedSubmanifold I ∞ d
      (⋂ r : ι, perturbedCoincidenceLocus idx₀ f a (u r) (w r))) ∧
    ∀ p ∈ ⋂ r : ι, perturbedCoincidenceLocus idx₀ f a (u r) (w r),
      Manifold.submanifoldTangentSubspace I
          (⋂ r : ι, perturbedCoincidenceLocus idx₀ f a (u r) (w r)) p =
        ⨅ r : ι, Manifold.submanifoldTangentSubspace I
          (perturbedCoincidenceLocus idx₀ f a (u r) (w r)) p := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let S : Finset ι := Finset.univ.filter fun r ↦ u r ≠ w r
  let e : Fin S.card ≃ S := S.equivFin.symm
  obtain ⟨m', i', j', _, hred', _, hker'⟩ :=
    exists_isMReducedTuple_ker_eq (N := N) N S.card (fun t ↦ u (e t).1) (fun t ↦ w (e t).1)
      (fun t ↦ (Finset.mem_filter.1 (e t).2).2) fun t ↦ ⟨(u (e t).1).2, (w (e t).1).2⟩
  have hvec_iff : ∀ x : Fin N → ℝ, (∀ r, x (u r) = x (w r)) ↔ ∀ s, x (i' s) = x (j' s) :=
    fun x ↦ by
      have hker_x := SetLike.ext_iff.1 hker'.symm x
      rw [mem_ker_pairDiffLinearMap_iff, mem_ker_pairDiffLinearMap_iff,
        forall_equiv_subtype_iff e (fun r ↦ x (u r) = x (w r))] at hker_x; rw [← hker_x]
      exact ⟨fun hx r _ ↦ hx r, fun hx r ↦ if hne : u r = w r then by rw [hne]
        else hx r (Finset.mem_filter.2 ⟨Finset.mem_univ r, hne⟩)⟩
  have hset_eq : (⋂ r, perturbedCoincidenceLocus idx₀ f a (u r) (w r)) =
      baseDiffMap idx₀ f i' j' ⁻¹' {pairDiffLinearMap i' j' a} := by
    rw [preimage_baseDiffMap_eq_iInter]; ext p
    simp only [mem_iInter, mem_perturbedCoincidenceLocus_iff]
    exact hvec_iff (fun k ↦ perturbedFiltration idx₀ f a (idx₀.symm k).1 p)
  have hG := contMDiff_baseDiffMap idx₀ hf i' j'; have hreg := ha m' i' j' hred'
  refine ⟨?_, fun p hp ↦ ?_⟩
  · rw [hset_eq]; by_cases hm' : m' ≤ Module.finrank ℝ E
    · exact ⟨Module.finrank ℝ E - m', Nat.sub_le _ _,
        isEmbeddedSubmanifold_preimage_of_isRegularValue hG hreg hm'⟩
    · rw [preimage_eq_empty_of_isRegularValue_of_finrank_lt hreg (not_le.1 hm')]
      exact ⟨0, Nat.zero_le _, Manifold.isEmbeddedSubmanifold_empty I ∞ (Nat.zero_le _)⟩
  · rw [hset_eq, submanifoldTangentSubspace_preimage_of_isRegularValue hG hreg (hset_eq ▸ hp)]
    ext v; simp only [Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    have hcoord : ∀ s, mfderiv I 𝓘(ℝ) (fun q ↦ baseDiffMap idx₀ f i' j' q s) p v = 0 ↔
        mvfderiv I (f (idx₀.symm (i' s)).1) p v =
          mvfderiv I (f (idx₀.symm (j' s)).1) p v := fun s ↦ by
      rw [← (NormedSpace.fromTangentSpace (𝕜 := ℝ)
          (baseDiffMap idx₀ f i' j' p s)).map_eq_zero_iff,
        NormedSpace.fromTangentSpace_apply, ← mvfderiv_apply_eq_mfderiv_apply]
      dsimp only [baseDiffMap]
      rw [mvfderiv_sub_apply_real (hf (idx₀.symm (i' s)).1 (idx₀.symm (i' s)).2)
        (hf (idx₀.symm (j' s)).1 (idx₀.symm (j' s)).2) p v, sub_eq_zero]
    simp_rw [hcoord]; rw [← hvec_iff (fun k ↦ mvfderiv I (f (idx₀.symm k).1) p v)]
    exact forall_congr' fun r ↦ (mem_submanifoldTangentSubspace_coincidenceLocus_iff idx₀ hf ha
      (mem_iInter.1 hp r) v).symm

private theorem submanifold_and_biInter_tangent_of_allReducedRegular
    (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) {f : Finset V → B → ℝ}
    (hf : IsSmoothFiltration I K f) {a : Fin N → ℝ}
    (ha : IsAllReducedPerturbationRegular I idx₀ f a) {m : ℕ} (i j : Fin m → Fin N)
    (J' : Finset (Fin m)) :
    (∃ d ≤ Module.finrank ℝ E, Manifold.IsEmbeddedSubmanifold I ∞ d
      (⋂ r ∈ J', perturbedCoincidenceLocus idx₀ f a (i r) (j r))) ∧
    ∀ y ∈ ⋂ r ∈ J', perturbedCoincidenceLocus idx₀ f a (i r) (j r),
      Manifold.submanifoldTangentSubspace I
          (⋂ r ∈ J', perturbedCoincidenceLocus idx₀ f a (i r) (j r)) y =
        ⨅ r ∈ J', Manifold.submanifoldTangentSubspace I
          (perturbedCoincidenceLocus idx₀ f a (i r) (j r)) y := by
  have hset : (⋂ r ∈ J', perturbedCoincidenceLocus idx₀ f a (i r) (j r)) =
      ⋂ r : J', perturbedCoincidenceLocus idx₀ f a (i r.1) (j r.1) := by ext p; simp
  obtain ⟨hsub, htan⟩ := isEmbeddedSubmanifold_and_tangent_iInter_of_allReducedRegular idx₀ hf ha
    (fun r : J' ↦ i r.1) (fun r : J' ↦ j r.1)
  refine ⟨hset ▸ hsub, fun y hy ↦ ?_⟩; rw [hset, htan y (hset ▸ hy)]
  ext v; simp only [Submodule.mem_iInf]; exact Subtype.forall

/-- **Generic Tangent Spaces of Coincidence-Locus Intersections.**
For almost every `a` in `perturbationCone N`, every `⋂ r, I_a(σ_{i r}, σ_{j r})` is a smooth
embedded submanifold of `B` with tangent space `⨅ r, T_p(I_a(σ_{i r}, σ_{j r}))`. -/
theorem ae_tangent_spaces_inter_coincidenceLocus [CompactSpace B]
    (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) {f : Finset V → B → ℝ}
    (hf : IsSmoothFiltration I K f) :
    ∀ᵐ a ∂(MeasureTheory.volume.restrict (perturbationCone N)), ∀ (m : ℕ) (i j : Fin m → Fin N),
      (∃ d ≤ Module.finrank ℝ E, Manifold.IsEmbeddedSubmanifold I ∞ d
        (⋂ r, perturbedCoincidenceLocus idx₀ f a (i r) (j r))) ∧
      ∀ p ∈ ⋂ r, perturbedCoincidenceLocus idx₀ f a (i r) (j r),
        Manifold.submanifoldTangentSubspace I
            (⋂ r, perturbedCoincidenceLocus idx₀ f a (i r) (j r)) p =
          ⨅ r, Manifold.submanifoldTangentSubspace I
            (perturbedCoincidenceLocus idx₀ f a (i r) (j r)) p :=
  ae_restrict_perturbationCone_of_ae ((ae_isAllReducedPerturbationRegular idx₀ hf).mono
    fun _ ha _ i j ↦ isEmbeddedSubmanifold_and_tangent_iInter_of_allReducedRegular idx₀ hf ha i j)

/-- **Inter-Component Tangent-Space Intersection.** For almost
every `a` in `perturbationCone N`, over any vertex-disjoint partition `{J l}` of `Finset.univ` and
open `U ⊆ B` lifting each block to simplex graphs, every `⋂ r ∈ J', I_a` is a submanifold and
`T_y(⋂ l, ⋂ r ∈ J l, I_a) = ⨅ l, T_y(⋂ r ∈ J l, I_a)` on `(⋂ r, I_a) ∩ U`. -/
theorem ae_inter_component [CompactSpace B]
    (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) {f : Finset V → B → ℝ}
    (hf : IsSmoothFiltration I K f) {m : ℕ} (i j : Fin m → Fin N) :
    ∀ᵐ a ∂(MeasureTheory.volume.restrict (perturbationCone N)),
      ∀ {L : ℕ} (J : Fin L → Finset (Fin m)) (U : Set B),
        Pairwise (fun l₁ l₂ ↦ Disjoint (J l₁) (J l₂)) → Finset.univ.biUnion J = Finset.univ →
        (∀ l₁ l₂ : Fin L, l₁ ≠ l₂ →
          Disjoint ((J l₁).biUnion fun r ↦ ({i r, j r} : Finset (Fin N)))
            ((J l₂).biUnion fun r ↦ ({i r, j r} : Finset (Fin N)))) → IsOpen U →
        (∀ l, (Prod.fst '' (⋂ r ∈ J l,
          (perturbedSimplexGraph idx₀ f a (i r) ∩ perturbedSimplexGraph idx₀ f a (j r)))) ∩ U =
            (⋂ r ∈ J l, perturbedCoincidenceLocus idx₀ f a (i r) (j r)) ∩ U) →
        (∀ J' : Finset (Fin m), ∃ d ≤ Module.finrank ℝ E, Manifold.IsEmbeddedSubmanifold I ∞ d
          (⋂ r ∈ J', perturbedCoincidenceLocus idx₀ f a (i r) (j r))) ∧
        ∀ y ∈ (⋂ r, perturbedCoincidenceLocus idx₀ f a (i r) (j r)) ∩ U,
          Manifold.submanifoldTangentSubspace I
              (⋂ l, ⋂ r ∈ J l, perturbedCoincidenceLocus idx₀ f a (i r) (j r)) y =
            ⨅ l, Manifold.submanifoldTangentSubspace I
              (⋂ r ∈ J l, perturbedCoincidenceLocus idx₀ f a (i r) (j r)) y := by
  refine ae_restrict_perturbationCone_of_ae ((ae_isAllReducedPerturbationRegular idx₀ hf).mono
    fun a ha L J U _ hcov _ _ _ ↦
      ⟨fun J' ↦ (submanifold_and_biInter_tangent_of_allReducedRegular idx₀ hf ha i j J').1,
        fun y hy ↦ ?_⟩)
  have hset_all : (⋂ l, ⋂ r ∈ J l, perturbedCoincidenceLocus idx₀ f a (i r) (j r)) =
      ⋂ r, perturbedCoincidenceLocus idx₀ f a (i r) (j r) := by
    ext p; simp only [mem_iInter]; refine ⟨fun hp r ↦ ?_, fun hp l r _ ↦ hp r⟩
    obtain ⟨l, _, hrl⟩ := Finset.mem_biUnion.1 (hcov.symm ▸ Finset.mem_univ r); exact hp l r hrl
  have hblock : ∀ l, Manifold.submanifoldTangentSubspace I
      (⋂ r ∈ J l, perturbedCoincidenceLocus idx₀ f a (i r) (j r)) y =
      ⨅ r ∈ J l, Manifold.submanifoldTangentSubspace I
        (perturbedCoincidenceLocus idx₀ f a (i r) (j r)) y := fun l ↦
    (submanifold_and_biInter_tangent_of_allReducedRegular idx₀ hf ha i j (J l)).2 y
      (mem_iInter₂.2 fun r _ ↦ mem_iInter.1 hy.1 r)
  rw [hset_all, (isEmbeddedSubmanifold_and_tangent_iInter_of_allReducedRegular idx₀ hf ha i j).2
    y hy.1]; simp_rw [hblock]
  refine le_antisymm (le_iInf fun l ↦ le_iInf₂ fun r _ ↦ iInf_le _ r) (le_iInf fun r ↦ ?_)
  obtain ⟨l, _, hrl⟩ := Finset.mem_biUnion.1 (hcov.symm ▸ Finset.mem_univ r)
  exact iInf_le_of_le l (iInf₂_le r hrl)

/-- **Intra-Component Tangent-Space Intersection.** For almost
every `a` in `perturbationCone N`, over any open `U ⊆ B` lifting `(⋂ r, I_a) ∩ U` to simplex
graphs, every `⋂ r ∈ J', I_a` is a submanifold and `T_y(⋂ r, I_a) = ⨅ r, T_y(I_a)` on
`(⋂ r, I_a) ∩ U`. -/
theorem ae_intra_component [CompactSpace B]
    (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) {f : Finset V → B → ℝ}
    (hf : IsSmoothFiltration I K f) {m : ℕ} (i j : Fin m → Fin N) :
    ∀ᵐ a ∂(MeasureTheory.volume.restrict (perturbationCone N)), ∀ U : Set B, IsOpen U →
      (Prod.fst '' (⋂ r,
        (perturbedSimplexGraph idx₀ f a (i r) ∩ perturbedSimplexGraph idx₀ f a (j r)))) ∩ U =
        (⋂ r, perturbedCoincidenceLocus idx₀ f a (i r) (j r)) ∩ U →
      (∀ J' : Finset (Fin m), ∃ d ≤ Module.finrank ℝ E, Manifold.IsEmbeddedSubmanifold I ∞ d
        (⋂ r ∈ J', perturbedCoincidenceLocus idx₀ f a (i r) (j r))) ∧
      ∀ y ∈ (⋂ r, perturbedCoincidenceLocus idx₀ f a (i r) (j r)) ∩ U,
        Manifold.submanifoldTangentSubspace I
            (⋂ r, perturbedCoincidenceLocus idx₀ f a (i r) (j r)) y =
          ⨅ r, Manifold.submanifoldTangentSubspace I
            (perturbedCoincidenceLocus idx₀ f a (i r) (j r)) y :=
  ae_restrict_perturbationCone_of_ae ((ae_isAllReducedPerturbationRegular idx₀ hf).mono
    fun _ ha _ _ _ ↦
      ⟨fun J' ↦ (submanifold_and_biInter_tangent_of_allReducedRegular idx₀ hf ha i j J').1,
        fun y hy ↦ (isEmbeddedSubmanifold_and_tangent_iInter_of_allReducedRegular idx₀ hf ha
          i j).2 y hy.1⟩)
end GenericManifoldsAndTangentSpaces
end Papers.arxiv_2210_05124
