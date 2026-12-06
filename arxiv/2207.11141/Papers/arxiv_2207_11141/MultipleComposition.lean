module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Celledoni, Helge Glöckner, Jørgen
   Riseth, Alexander Schmeding, "Deep neural networks on diffeomorphism groups for optimal shape
   reparameterization", arXiv:2207.11141 (v2), https://arxiv.org/abs/2207.11141, DOI:
   https://doi.org/10.1007/s10543-023-00989-5. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_11141.IteratedComposition
public import Papers.arxiv_2207_11141.BoundaryDiffeos
public import Papers.arxiv_2207_11141.CubeChart
public import Papers.arxiv_2207_11141.CurveBasis

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Multiset.Sort

/-!
# Multiple-Composition Estimates, Schröder Constants, Local $\mu$-Convexity, and Appendix B

Section 4 multiple-composition estimates (Proposition 4.1, Remarks 4.3–4.5), Schröder
fourth-problem constants `M_k` and decreasing-tuple formula, Remark A.1 explicit local
$\mu$-convexity seminorm characterizations, and Appendix B norm-sum rescaling with a concrete
two-layer 1D curve witness (`arXiv:2207.11141v2`, §4 lines 636–749, Appendix A lines 1337–1376,
and Appendix B lines 1378–1418). Formalization notes: None.
-/

public noncomputable section

open Combinatorics Filter Function LocallyConvex LocallyConvex.CompactContDiffMap
open LocallyConvex.CompactDiffeomorph Real Set Topology
open scoped ContDiff NNReal

namespace Papers.arxiv_2207_11141

/-! ### 1. Cube Displacement Closure, Proposition 4.1, and Remarks 4.3–4.4 -/

section MultipleCompositionBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every displacement `f ∈ κ(Diff^{C^m}(cubeSet e)_0)` leaves `cubeSet e` invariant. -/
theorem mapsTo_id_add_of_mem_kappa_cubeConnected {m : ℕ∞} {d : ℕ} {e : E ≃L[ℝ] (Fin d → ℝ)}
    {f : CompactContDiffMap m (cubeSet e) E}
    (hf : ∃ φ ∈ cubeConnectedComponentOfOne m e, kappa φ = f) :
    MapsTo (fun x ↦ x + f.extend x) (cubeSet e) (cubeSet e) := by
  rcases hf with ⟨φ, _, rfl⟩; exact mapsTo_id_add_kappa φ

/-- Every displacement `f ∈ κ(Diff^{C^m}(cubeSet e)_0)` (`1 ≤ m`) is stratified. -/
theorem mem_stratified_of_mem_kappa_cubeConnected {m : ℕ∞} {d : ℕ} {e : E ≃L[ℝ] (Fin d → ℝ)}
    (h1m : (1 : ℕ∞) ≤ m) {f : CompactContDiffMap m (cubeSet e) E}
    (hf : ∃ φ ∈ cubeConnectedComponentOfOne m e, kappa φ = f) :
    f ∈ cubeStratifiedSubmodule m e := by
  rcases hf with ⟨φ, hφ, rfl⟩
  exact kappa_mem_cubeStratifiedSubmodule_of_mem_connectedComponentOfOne e h1m hφ

/-- Closure of `κ(Diff^{C^m}(cubeSet e)_0)` under finite `compPerturbFin`. -/
theorem compPerturbFin_mem_kappa_cubeConnected {m : ℕ∞} {d : ℕ} {e : E ≃L[ℝ] (Fin d → ℝ)}
    {L : ℕ} {f : Fin L → CompactContDiffMap m (cubeSet e) E}
    (hf : ∀ j, ∃ φ ∈ cubeConnectedComponentOfOne m e, kappa φ = f j) :
    ∃ ψ ∈ cubeConnectedComponentOfOne m e,
      kappa ψ = compPerturbFin f (fun j ↦ mapsTo_id_add_of_mem_kappa_cubeConnected (hf j)) := by
  refine ⟨(List.ofFn fun j ↦ (hf j).choose).reverse.prod,
    Subgroup.list_prod_mem _ fun g hg ↦ ?_, (kappa_prod_eq_compPerturbFin _).trans
      (compPerturbFin_congr (funext fun j ↦ (hf j).choose_spec.2) _ _)⟩
  rw [List.mem_reverse, List.mem_ofFn] at hg; rcases hg with ⟨j, rfl⟩; exact (hf j).choose_spec.1

/-- Unconditional binary `C^k` composition estimate and closure in `κ(Diff_∂^{C^m}(Ω))`. -/
theorem binaryComposition_ckNorm_le {m : ℕ∞} {Ω : Set E} (hΩc : IsCompact Ω) (hΩv : Convex ℝ Ω)
    (hΩne : Ω.Nonempty) (hΩd : closure (interior Ω) = Ω) {k : ℕ} (hkm : (k : ℕ∞) ≤ m)
    {f g : CompactContDiffMap m Ω E}
    (hf : ∃ φ ∈ CompactBoundaryFixingDiff m Ω, kappa φ = f)
    (hg : ∃ ψ ∈ CompactBoundaryFixingDiff m Ω, kappa ψ = g) :
    (∃ χ ∈ CompactBoundaryFixingDiff m Ω,
        kappa χ = compPerturb f g (mapsTo_id_add_of_mem_kappa_boundaryFixing hg)) ∧
      ckNorm k (compPerturb f g (mapsTo_id_add_of_mem_kappa_boundaryFixing hg)) ≤
        (schroderFourth k : ℝ) * Real.exp ((k : ℝ) * (ckNorm k f + ckNorm k g)) *
          (ckNorm k f + ckNorm k g) :=
  ⟨compPerturb_mem_kappa_boundaryFixing hf hg,
    ckNorm_compPerturb_le hΩc (uniqueDiffOn_of_denseInterior hΩc hΩv hΩne hΩd) hkm f g _⟩

/-- Multiple-composition `C^k` displacement bound for a product in `CompactBoundaryFixingDiff`. -/
theorem kappa_prod_ckNorm_le {m : ℕ∞} {Ω : Set E} (hΩc : IsCompact Ω) (hΩv : Convex ℝ Ω)
    (hΩne : Ω.Nonempty) (hΩd : closure (interior Ω) = Ω) {k : ℕ} (hkm : (k : ℕ∞) ≤ m) {L : ℕ}
    (φ : Fin L → CompactBoundaryFixingDiff m Ω)
    (hsum : ∑ j : Fin L, ckNorm k (kappa (φ j).1) ≤ 1) :
    ckNorm k (kappa ((List.ofFn φ).reverse.prod).1) ≤ (schroderFourth k : ℝ) *
      Real.exp ((k : ℝ) * ∑ j : Fin L, ckNorm k (kappa (φ j).1)) *
      ∑ j : Fin L, ckNorm k (kappa (φ j).1) := by
  have hprod : ((List.ofFn φ).reverse.prod).1 =
      (List.ofFn fun j : Fin L ↦ (φ j).1).reverse.prod := by
    rw [SubmonoidClass.coe_list_prod, List.map_reverse, List.map_ofFn]; rfl
  rw [hprod]
  exact ckNorm_kappa_prod_le hΩc (uniqueDiffOn_of_denseInterior hΩc hΩv hΩne hΩd) hkm _ hsum

/-- Uniform exponential multiple-composition `C^k` bound for `CompactBoundaryFixingDiff m Ω`. -/
theorem kappa_prod_ckNorm_le_exp {m : ℕ∞} {Ω : Set E} (hΩc : IsCompact Ω) (hΩv : Convex ℝ Ω)
    (hΩne : Ω.Nonempty) (hΩd : closure (interior Ω) = Ω) {k : ℕ} (hkm : (k : ℕ∞) ≤ m) {L : ℕ}
    (φ : Fin L → CompactBoundaryFixingDiff m Ω)
    (hsum : ∑ j : Fin L, ckNorm k (kappa (φ j).1) ≤ 1) :
    ckNorm k (kappa ((List.ofFn φ).reverse.prod).1) ≤
      (schroderFourth k : ℝ) * Real.exp (k : ℝ) * ∑ j : Fin L, ckNorm k (kappa (φ j).1) := by
  refine (kappa_prod_ckNorm_le hΩc hΩv hΩne hΩd hkm φ hsum).trans ?_
  have hk_mul : (k : ℝ) * ∑ j : Fin L, ckNorm k (kappa (φ j).1) ≤ (k : ℝ) :=
    (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg k)).trans_eq (mul_one _)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hk_mul)
    (schroderFourth_cast_pos k).le) (Finset.sum_nonneg fun j _ ↦ ckNorm_nonneg k _)

/-- Finite-regularity multiple-composition `C^k` estimate (`main.tex`, Remark 4.3). -/
theorem multipleCompositionCm_ckNorm_le {m : ℕ∞} {Ω : Set E} (hΩc : IsCompact Ω) (hΩv : Convex ℝ Ω)
    (hΩne : Ω.Nonempty) (hΩd : closure (interior Ω) = Ω) {k : ℕ} (hkm : (k : ℕ∞) ≤ m) {L : ℕ}
    (f : Fin L → CompactContDiffMap m Ω E)
    (hf : ∀ j : Fin L, ∃ φ ∈ CompactBoundaryFixingDiff m Ω, kappa φ = f j)
    (hsum : ∑ j : Fin L, ckNorm k (f j) ≤ 1) :
    ckNorm k (compPerturbFin f (fun j ↦ mapsTo_id_add_of_mem_kappa_boundaryFixing (hf j))) ≤
      (schroderFourth k : ℝ) * Real.exp ((k : ℝ) * ∑ j : Fin L, ckNorm k (f j)) *
        ∑ j : Fin L, ckNorm k (f j) :=
  ckNorm_compPerturbFin_le hΩc (uniqueDiffOn_of_denseInterior hΩc hΩv hΩne hΩd) hkm f _ hsum

/-- Uniform exponential finite-regularity multiple-composition `C^k` estimate (Remark 4.3). -/
theorem multipleCompositionCm_ckNorm_le_exp {m : ℕ∞} {Ω : Set E} (hΩc : IsCompact Ω)
    (hΩv : Convex ℝ Ω) (hΩne : Ω.Nonempty) (hΩd : closure (interior Ω) = Ω) {k : ℕ}
    (hkm : (k : ℕ∞) ≤ m) {L : ℕ} (f : Fin L → CompactContDiffMap m Ω E)
    (hf : ∀ j : Fin L, ∃ φ ∈ CompactBoundaryFixingDiff m Ω, kappa φ = f j)
    (hsum : ∑ j : Fin L, ckNorm k (f j) ≤ 1) :
    ckNorm k (compPerturbFin f (fun j ↦ mapsTo_id_add_of_mem_kappa_boundaryFixing (hf j))) ≤
      (schroderFourth k : ℝ) * Real.exp (k : ℝ) * ∑ j : Fin L, ckNorm k (f j) :=
  ckNorm_compPerturbFin_le_exp hΩc (uniqueDiffOn_of_denseInterior hΩc hΩv hΩne hΩd) hkm f _ hsum

/-- Smooth multiple-composition `C^k` estimate (`main.tex`, Proposition 4.1, eq. (4.1)). -/
theorem multipleComposition_ckNorm_le {Ω : Set E} (hΩc : IsCompact Ω) (hΩv : Convex ℝ Ω)
    (hΩne : Ω.Nonempty) (hΩd : closure (interior Ω) = Ω) (k : ℕ) {L : ℕ}
    (f : Fin L → CompactSmoothMap Ω E)
    (hf : ∀ j : Fin L, ∃ φ ∈ CompactBoundaryFixingDiff (⊤ : ℕ∞) Ω, kappa φ = f j)
    (hsum : ∑ j : Fin L, ckNorm k (f j) ≤ 1) :
    ckNorm k (compPerturbFin f (fun j ↦ mapsTo_id_add_of_mem_kappa_boundaryFixing (hf j))) ≤
      (schroderFourth k : ℝ) * Real.exp ((k : ℝ) * ∑ j : Fin L, ckNorm k (f j)) *
        ∑ j : Fin L, ckNorm k (f j) :=
  multipleCompositionCm_ckNorm_le hΩc hΩv hΩne hΩd le_top f hf hsum

/-- Uniform exponential smooth multiple-composition `C^k` estimate (Prop. 4.1, eq. (4.2)). -/
theorem multipleComposition_ckNorm_le_exp {Ω : Set E} (hΩc : IsCompact Ω) (hΩv : Convex ℝ Ω)
    (hΩne : Ω.Nonempty) (hΩd : closure (interior Ω) = Ω) (k : ℕ) {L : ℕ}
    (f : Fin L → CompactSmoothMap Ω E)
    (hf : ∀ j : Fin L, ∃ φ ∈ CompactBoundaryFixingDiff (⊤ : ℕ∞) Ω, kappa φ = f j)
    (hsum : ∑ j : Fin L, ckNorm k (f j) ≤ 1) :
    ckNorm k (compPerturbFin f (fun j ↦ mapsTo_id_add_of_mem_kappa_boundaryFixing (hf j))) ≤
      (schroderFourth k : ℝ) * Real.exp (k : ℝ) * ∑ j : Fin L, ckNorm k (f j) :=
  multipleCompositionCm_ckNorm_le_exp hΩc hΩv hΩne hΩd le_top f hf hsum

/-- Normalized `C^k` ratio bound (`main.tex`, eq. (4.17), line 923; Appendix B, eq. (B.1),
line 1380). -/
theorem multipleComposition_normalized_ratio_le {Ω : Set E} (hΩc : IsCompact Ω) (hΩv : Convex ℝ Ω)
    (hΩne : Ω.Nonempty) (hΩd : closure (interior Ω) = Ω) (k : ℕ) {L : ℕ}
    (f : Fin L → CompactSmoothMap Ω E)
    (hf : ∀ j : Fin L, ∃ φ ∈ CompactBoundaryFixingDiff (⊤ : ℕ∞) Ω, kappa φ = f j)
    (hpos : 0 < ∑ j : Fin L, ckNorm k (f j)) (hsum : ∑ j : Fin L, ckNorm k (f j) ≤ 1) :
    ckNorm k (compPerturbFin f (fun j ↦ mapsTo_id_add_of_mem_kappa_boundaryFixing (hf j))) /
        ((∑ j : Fin L, ckNorm k (f j)) * Real.exp ((k : ℝ) * ∑ j : Fin L, ckNorm k (f j))) ≤
      (schroderFourth k : ℝ) := by
  rw [div_le_iff₀ (mul_pos hpos (Real.exp_pos _))]
  exact (multipleComposition_ckNorm_le hΩc hΩv hΩne hΩd k f hf hsum).trans_eq (by ring)

/-- Identification `lipConst f = sSup {‖fderivWithin ℝ f.extend Ω x‖ | x ∈ Ω}` (`1 ≤ m`). -/
theorem lipConst_eq_sSup_fderivWithin {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ∞} {Ω : Set E} (hΩc : IsCompact Ω) (hΩv : Convex ℝ Ω) (hΩd : closure (interior Ω) = Ω)
    (h1m : (1 : ℕ∞) ≤ m) (f : CompactContDiffMap m Ω F) :
    lipConst f = sSup ((fun x ↦ ‖fderivWithin ℝ f.extend Ω x‖) '' Ω) :=
  (lipConst_eq_derivNorm_one_of_dense_interior hΩc hΩv hΩd h1m f).trans
    (derivNorm_one_eq_sSup_fderivWithin (uniqueDiffOn_of_convex_closure_interior hΩv hΩd) f)

/-- Unconditional `C^0` supremum-norm composition bound (`main.tex`, Remark 4.4, eq. (4.4)). -/
theorem multipleComposition_supNorm_le {m : ℕ∞} {Ω : Set E} (hΩc : IsCompact Ω) {L : ℕ}
    (f : Fin L → CompactContDiffMap m Ω E)
    (hf : ∀ j : Fin L, ∃ φ ∈ CompactBoundaryFixingDiff m Ω, kappa φ = f j) :
    derivNorm 0 (compPerturbFin f (fun j ↦ mapsTo_id_add_of_mem_kappa_boundaryFixing (hf j))) ≤
      ∑ j : Fin L, derivNorm 0 (f j) :=
  derivNorm_zero_compPerturbFin_le hΩc f _

/-- Unconditional optimal Lipschitz inequality chain (`main.tex`, Remark 4.4, eqs. (4.6)–(4.8),
lines 712–745). -/
theorem multipleComposition_lipConst_chain {m : ℕ∞} {Ω : Set E} (hΩc : IsCompact Ω)
    (hΩv : Convex ℝ Ω) (hΩne : Ω.Nonempty) (hΩd : closure (interior Ω) = Ω)
    (h1m : (1 : ℕ∞) ≤ m) {L : ℕ} (f : Fin L → CompactContDiffMap m Ω E)
    (hf : ∀ j : Fin L, ∃ φ ∈ CompactBoundaryFixingDiff m Ω, kappa φ = f j) :
    let g := compPerturbFin f (fun j ↦ mapsTo_id_add_of_mem_kappa_boundaryFixing (hf j))
    lipConst g ≤ (∏ j : Fin L, (1 + lipConst (f j))) - 1 ∧
      (∏ j : Fin L, (1 + lipConst (f j))) - 1 ≤ Real.exp (∑ j : Fin L, lipConst (f j)) - 1 ∧
      Real.exp (∑ j : Fin L, lipConst (f j)) - 1 ≤
        Real.exp (∑ j : Fin L, lipConst (f j)) * ∑ j : Fin L, lipConst (f j) :=
  lipConst_compPerturbFin_chain hΩc hΩv
    ((denseInterior_iff_interior_nonempty hΩc hΩv).mp ⟨hΩne, hΩd⟩) h1m f _

/-- Unconditional `C^1` inequality chain (`main.tex`, Remark 4.4 and Proof of Proposition 4.1). -/
theorem multipleComposition_ckNorm_one_chain {m : ℕ∞} {Ω : Set E} (hΩc : IsCompact Ω)
    (hΩv : Convex ℝ Ω) (hΩne : Ω.Nonempty) (hΩd : closure (interior Ω) = Ω)
    (h1m : (1 : ℕ∞) ≤ m) {L : ℕ} (f : Fin L → CompactContDiffMap m Ω E)
    (hf : ∀ j : Fin L, ∃ φ ∈ CompactBoundaryFixingDiff m Ω, kappa φ = f j) :
    let g := compPerturbFin f (fun j ↦ mapsTo_id_add_of_mem_kappa_boundaryFixing (hf j))
    ckNorm 1 g ≤ (∏ j : Fin L, (1 + ckNorm 1 (f j))) - 1 ∧
      (∏ j : Fin L, (1 + ckNorm 1 (f j))) - 1 ≤ Real.exp (∑ j : Fin L, ckNorm 1 (f j)) - 1 ∧
      Real.exp (∑ j : Fin L, ckNorm 1 (f j)) - 1 ≤
        Real.exp (∑ j : Fin L, ckNorm 1 (f j)) * ∑ j : Fin L, ckNorm 1 (f j) :=
  ckNorm_one_compPerturbFin_chain hΩc (uniqueDiffOn_of_denseInterior hΩc hΩv hΩne hΩd) h1m f _

end MultipleCompositionBounds

/-! ### 2. Schröder Constants Table and Decreasing-Tuple Formula -/

section SchroderConstants

/-- Base values `M_0 = M_1 = 1` and block-count stratified set-partition recurrence (eq. (4.3)). -/
theorem schroderFourth_base_and_partition_sum :
    schroderFourth 0 = 1 ∧ schroderFourth 1 = 1 ∧
      ∀ {k : ℕ}, 2 ≤ k → schroderFourth k = ∑ j ∈ Finset.Icc 2 k,
        ∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin k)) ↦
          P.parts.card = j), ∏ I ∈ P.parts, schroderFourth I.card :=
  ⟨schroderFourth_zero, schroderFourth_one, fun hk ↦ schroderFourth_eq_sum_Icc_finpartition hk⟩

/-- Set `P(n_1, ..., n_j)` of set partitions of `Fin k` with block sizes `(t : Multiset ℕ)`. -/
def partitionsOfBlockSizes (k : ℕ) (t : List ℕ) :
    Finset (Finpartition (Finset.univ : Finset (Fin k))) :=
  Finset.univ.filter fun P ↦ P.parts.val.map Finset.card = (t : Multiset ℕ)
theorem partitionsOfBlockSizes_def (k : ℕ) (t : List ℕ) :
    partitionsOfBlockSizes k t = Finset.univ.filter
      fun P : Finpartition (Finset.univ : Finset (Fin k)) ↦
        P.parts.val.map Finset.card = (t : Multiset ℕ) := by rfl
@[simp, grind =] theorem mem_partitionsOfBlockSizes_iff {k : ℕ} {t : List ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin k))} :
    P ∈ partitionsOfBlockSizes k t ↔ P.parts.val.map Finset.card = (t : Multiset ℕ) := by
  simp [partitionsOfBlockSizes_def]

/-- Nonincreasing positive integer tuples `(n_1, ..., n_j)` of length `j` summing to `k`. -/
def decreasingBlockTuples (k j : ℕ) : Finset (List ℕ) :=
  ((Finset.univ : Finset (Nat.Partition k)).filter fun μ ↦ μ.parts.card = j).image
    fun μ ↦ (μ.parts.sort (· ≤ ·)).reverse
theorem decreasingBlockTuples_def (k j : ℕ) :
    decreasingBlockTuples k j = ((Finset.univ : Finset (Nat.Partition k)).filter
      fun μ ↦ μ.parts.card = j).image fun μ ↦ (μ.parts.sort (· ≤ ·)).reverse := by rfl

private lemma sortedGE_rev_sort (s : Multiset ℕ) : (s.sort (· ≤ ·)).reverse.SortedGE :=
  List.sortedGE_reverse.mpr (Multiset.pairwise_sort s (· ≤ ·)).sortedLE

@[simp, grind =] theorem mem_decreasingBlockTuples_iff {k j : ℕ} {t : List ℕ} :
    t ∈ decreasingBlockTuples k j ↔
      t.length = j ∧ t.Pairwise (· ≥ ·) ∧ (∀ n ∈ t, 1 ≤ n) ∧ t.sum = k := by
  rw [decreasingBlockTuples_def, Finset.mem_image]; constructor
  · rintro ⟨μ, hμ, rfl⟩; rw [Finset.mem_filter] at hμ
    refine ⟨by simp [hμ.2], (sortedGE_rev_sort μ.parts).pairwise, fun n hn ↦ ?_, ?_⟩
    · rw [List.mem_reverse, Multiset.mem_sort] at hn; exact μ.parts_pos hn
    · rw [List.sum_reverse, ← Multiset.sum_coe, Multiset.sort_eq, μ.parts_sum]
  · rintro ⟨hlen, hpair, hpos, hsum⟩
    let μ : Nat.Partition k :=
      { parts := (t : Multiset ℕ)
        parts_pos := fun h ↦ hpos _ (Multiset.mem_coe.mp h)
        parts_sum := by simpa using hsum }
    refine ⟨μ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [μ] using hlen⟩, ?_⟩
    exact (Multiset.coe_eq_coe.mp (by rw [Multiset.coe_reverse, Multiset.sort_eq])).eq_of_sortedGE
      (sortedGE_rev_sort μ.parts) hpair.sortedGE

/-- Decreasing-tuple formula (`main.tex`, line 676):
`M_k = ∑_{j=2}^k ∑_{n_1+⋯+n_j=k} |P(n_1, ..., n_j)| * M_{n_1} * ⋯ * M_{n_j}`. -/
theorem schroderFourth_eq_sum_decreasingBlockTuples {k : ℕ} (hk : 2 ≤ k) :
    schroderFourth k = ∑ j ∈ Finset.Icc 2 k, ∑ t ∈ decreasingBlockTuples k j,
        (partitionsOfBlockSizes k t).card * (t.map schroderFourth).prod := by
  rw [schroderFourth_eq_sum_Icc_partition hk]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [decreasingBlockTuples_def, Finset.sum_image]
  · refine Finset.sum_congr rfl fun μ _ ↦ ?_
    have hcoe : ((μ.parts.sort (· ≤ ·)).reverse : Multiset ℕ) = μ.parts := by
      rw [Multiset.coe_reverse, Multiset.sort_eq]
    have hcard : Finset.univ.filter
        (fun P : Finpartition (Finset.univ : Finset (Fin k)) ↦ P.shape.parts = μ.parts) =
        partitionsOfBlockSizes k (μ.parts.sort (· ≤ ·)).reverse := by
      ext P; rw [Finset.mem_filter, mem_partitionsOfBlockSizes_iff, Finpartition.shape_parts, hcoe]
      exact and_iff_right (Finset.mem_univ P)
    have hprod : (((μ.parts.sort (· ≤ ·)).reverse).map schroderFourth).prod =
        (μ.parts.map schroderFourth).prod := by rw [← Multiset.prod_coe, ← Multiset.map_coe, hcoe]
    rw [hcard, hprod]
  · intro μ₁ _ μ₂ _ hEq
    have hcoe : (μ₁.parts.sort (· ≤ ·) : Multiset ℕ) = (μ₂.parts.sort (· ≤ ·) : Multiset ℕ) :=
      congrArg (fun l : List ℕ ↦ (l : Multiset ℕ)) (List.reverse_injective hEq)
    rw [Multiset.sort_eq, Multiset.sort_eq] at hcoe; exact Nat.Partition.ext hcoe

/-- Exact values of `M_k = schroderFourth k` for `1 ≤ k ≤ 10` (`main.tex`, lines 688–692). -/
theorem schroderFourth_table_one_to_ten :
    schroderFourth 1 = 1 ∧ schroderFourth 2 = 1 ∧ schroderFourth 3 = 4 ∧ schroderFourth 4 = 26 ∧
      schroderFourth 5 = 236 ∧ schroderFourth 6 = 2752 ∧ schroderFourth 7 = 39208 ∧
      schroderFourth 8 = 660032 ∧ schroderFourth 9 = 12818912 ∧ schroderFourth 10 = 282137824 :=
  ⟨schroderFourth_one, schroderFourth_two, schroderFourth_three, schroderFourth_four,
    schroderFourth_five, schroderFourth_six, schroderFourth_seven, schroderFourth_eight,
    schroderFourth_nine, schroderFourth_ten⟩

/-- Singleton-complement lower bound and monotonicity for `k ≥ 3` (`main.tex`, lines 694–695). -/
theorem schroderFourth_singleton_partition_lower_bound {k : ℕ} (hk : 3 ≤ k) :
    k * schroderFourth 1 * schroderFourth (k - 1) ≤ schroderFourth k ∧
      schroderFourth (k - 1) ≤ schroderFourth k :=
  ⟨by simpa [schroderFourth_one] using mul_schroderFourth_pred_le hk,
    monotone_schroderFourth (Nat.sub_le k 1)⟩

end SchroderConstants

/-! ### 3. Unit-Cube Specialization (`main.tex`, Remark 4.5) -/

section CubeSpecialization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Finite-regularity multiple-composition `C^k` estimate on `cubeSet e` (Remark 4.5). -/
theorem cubeMultipleCompositionCm_ckNorm_le {m : ℕ∞} {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ))
    {k : ℕ} (hkm : (k : ℕ∞) ≤ m) {L : ℕ} (f : Fin L → CompactContDiffMap m (cubeSet e) E)
    (hf : ∀ j : Fin L, ∃ φ ∈ cubeConnectedComponentOfOne m e, kappa φ = f j)
    (hsum : ∑ j : Fin L, ckNorm k (f j) ≤ 1) :
    ckNorm k (compPerturbFin f (fun j ↦ mapsTo_id_add_of_mem_kappa_cubeConnected (hf j))) ≤
      (schroderFourth k : ℝ) * Real.exp ((k : ℝ) * ∑ j : Fin L, ckNorm k (f j)) *
        ∑ j : Fin L, ckNorm k (f j) :=
  ckNorm_compPerturbFin_le (isCompact_cubeSet e) (uniqueDiffOn_cubeSet e) hkm f _ hsum

/-- Smooth multiple-composition `C^k` estimate on `cubeSet e` (`main.tex`, Remark 4.5). -/
theorem cubeMultipleComposition_ckNorm_le {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) (k : ℕ) {L : ℕ}
    (f : Fin L → CompactSmoothMap (cubeSet e) E)
    (hf : ∀ j : Fin L, ∃ φ ∈ cubeConnectedComponent e, kappa φ = f j)
    (hsum : ∑ j : Fin L, ckNorm k (f j) ≤ 1) :
    ckNorm k (compPerturbFin f (fun j ↦ mapsTo_id_add_of_mem_kappa_cubeConnected (hf j))) ≤
      (schroderFourth k : ℝ) * Real.exp ((k : ℝ) * ∑ j : Fin L, ckNorm k (f j)) *
        ∑ j : Fin L, ckNorm k (f j) :=
  cubeMultipleCompositionCm_ckNorm_le e le_top f hf hsum

/-- Uniform exponential multiple-composition `C^k` estimate on `cubeSet e` (Remark 4.5). -/
theorem cubeMultipleComposition_ckNorm_le_exp {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) (k : ℕ) {L : ℕ}
    (f : Fin L → CompactSmoothMap (cubeSet e) E)
    (hf : ∀ j : Fin L, ∃ φ ∈ cubeConnectedComponent e, kappa φ = f j)
    (hsum : ∑ j : Fin L, ckNorm k (f j) ≤ 1) :
    ckNorm k (compPerturbFin f (fun j ↦ mapsTo_id_add_of_mem_kappa_cubeConnected (hf j))) ≤
      (schroderFourth k : ℝ) * Real.exp (k : ℝ) * ∑ j : Fin L, ckNorm k (f j) :=
  ckNorm_compPerturbFin_le_exp (isCompact_cubeSet e) (uniqueDiffOn_cubeSet e) le_top f _ hsum

/-- Unconditional `C^0` supremum-norm composition bound on `cubeSet e` (Remark 4.5). -/
theorem cubeMultipleComposition_supNorm_le {m : ℕ∞} {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ)) {L : ℕ}
    (f : Fin L → CompactContDiffMap m (cubeSet e) E)
    (hf : ∀ j : Fin L, ∃ φ ∈ cubeConnectedComponentOfOne m e, kappa φ = f j) :
    derivNorm 0 (compPerturbFin f (fun j ↦ mapsTo_id_add_of_mem_kappa_cubeConnected (hf j))) ≤
      ∑ j : Fin L, derivNorm 0 (f j) :=
  derivNorm_zero_compPerturbFin_le (isCompact_cubeSet e) f _

/-- Unconditional Lipschitz inequality chain on `cubeSet e` (Remark 4.5). -/
theorem cubeMultipleComposition_lipConst_chain {m : ℕ∞} {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ))
    (h1m : (1 : ℕ∞) ≤ m) {L : ℕ} (f : Fin L → CompactContDiffMap m (cubeSet e) E)
    (hf : ∀ j : Fin L, ∃ φ ∈ cubeConnectedComponentOfOne m e, kappa φ = f j) :
    let g := compPerturbFin f (fun j ↦ mapsTo_id_add_of_mem_kappa_cubeConnected (hf j))
    lipConst g ≤ (∏ j : Fin L, (1 + lipConst (f j))) - 1 ∧
      (∏ j : Fin L, (1 + lipConst (f j))) - 1 ≤ Real.exp (∑ j : Fin L, lipConst (f j)) - 1 ∧
      Real.exp (∑ j : Fin L, lipConst (f j)) - 1 ≤
        Real.exp (∑ j : Fin L, lipConst (f j)) * ∑ j : Fin L, lipConst (f j) :=
  lipConst_compPerturbFin_chain (isCompact_cubeSet e) (convex_cubeSet e)
    (interior_cubeSet_nonempty e) h1m f _

/-- Unconditional `C^1` inequality chain on `cubeSet e` (Remark 4.5). -/
theorem cubeMultipleComposition_ckNorm_one_chain {m : ℕ∞} {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ))
    (h1m : (1 : ℕ∞) ≤ m) {L : ℕ} (f : Fin L → CompactContDiffMap m (cubeSet e) E)
    (hf : ∀ j : Fin L, ∃ φ ∈ cubeConnectedComponentOfOne m e, kappa φ = f j) :
    let g := compPerturbFin f (fun j ↦ mapsTo_id_add_of_mem_kappa_cubeConnected (hf j))
    ckNorm 1 g ≤ (∏ j : Fin L, (1 + ckNorm 1 (f j))) - 1 ∧
      (∏ j : Fin L, (1 + ckNorm 1 (f j))) - 1 ≤ Real.exp (∑ j : Fin L, ckNorm 1 (f j)) - 1 ∧
      Real.exp (∑ j : Fin L, ckNorm 1 (f j)) - 1 ≤
        Real.exp (∑ j : Fin L, ckNorm 1 (f j)) * ∑ j : Fin L, ckNorm 1 (f j) :=
  ckNorm_one_compPerturbFin_chain (isCompact_cubeSet e) (uniqueDiffOn_cubeSet e) h1m f _

/-- End-to-end multiple-composition `C^k` bound and closure on `cubeSet e` for
`f j ∈ cubeUnitLip m e` (`1 ≤ m`, `k ≤ m`, `∑ j, ‖f j‖_{C^k} ≤ 1`). -/
theorem cubeStratifiedUnitLip_multipleComposition_ckNorm_le {m : ℕ∞} {d : ℕ}
    (e : E ≃L[ℝ] (Fin d → ℝ)) (h1m : (1 : ℕ∞) ≤ m) {k : ℕ} (hkm : (k : ℕ∞) ≤ m) {L : ℕ}
    (f : Fin L → CompactContDiffMap m (cubeSet e) E) (hf : ∀ j : Fin L, f j ∈ cubeUnitLip m e)
    (hsum : ∑ j : Fin L, ckNorm k (f j) ≤ 1) :
    have hκ : ∀ j : Fin L, ∃ φ ∈ cubeConnectedComponentOfOne m e, kappa φ = f j :=
      fun j ↦ cubeUnitLip_subset_image_kappa_connectedComponentOfOne e h1m (hf j)
    let g := compPerturbFin f (fun j ↦ mapsTo_id_add_of_mem_kappa_cubeConnected (hκ j))
    (∃ ψ ∈ cubeConnectedComponentOfOne m e, kappa ψ = g) ∧ g ∈ cubeStratifiedSubmodule m e ∧
      ckNorm k g ≤ (schroderFourth k : ℝ) * Real.exp ((k : ℝ) * ∑ j : Fin L, ckNorm k (f j)) *
        ∑ j : Fin L, ckNorm k (f j) := by
  have hκ : ∀ j : Fin L, ∃ φ ∈ cubeConnectedComponentOfOne m e, kappa φ = f j :=
    fun j ↦ cubeUnitLip_subset_image_kappa_connectedComponentOfOne e h1m (hf j)
  have hcomp := compPerturbFin_mem_kappa_cubeConnected hκ
  exact ⟨hcomp, mem_stratified_of_mem_kappa_cubeConnected h1m hcomp,
    cubeMultipleCompositionCm_ckNorm_le e hkm f hκ hsum⟩

end CubeSpecialization

/-! ### 4. Remark A.1 — Explicit Local $\mu$-Convexity Seminorm Characterization -/

section LocalMuConvexity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma locallyMuConvex_ckSeminorm_core {Ω : Set E} (hΩc : IsCompact Ω)
    (hΩu : UniqueDiffOn ℝ Ω) (k : ℕ) :
    let q := ckSeminorm (m := (⊤ : ℕ∞)) (F := E) k hΩc hΩu le_top
    let p := Real.toNNReal ((schroderFourth k : ℝ) * Real.exp (k : ℝ)) • q
    (@Continuous _ _ (CompactContDiffMap.topology hΩc hΩu) _ q ∧
        @Continuous _ _ (CompactContDiffMap.topology hΩc hΩu) _ p) ∧
      ∀ (L : ℕ) (φ : Fin L → CompactSmoothDiffeomorph Ω), (∑ j : Fin L, p (kappa (φ j))) ≤ 1 →
        q (kappa (List.ofFn φ).reverse.prod) ≤ ∑ j : Fin L, p (kappa (φ j)) := by
  intro q p
  let _ : TopologicalSpace (CompactSmoothMap Ω E) := CompactContDiffMap.topology hΩc hΩu
  have hr0 : 0 ≤ (schroderFourth k : ℝ) * Real.exp (k : ℝ) :=
    mul_nonneg (schroderFourth_cast_pos k).le (Real.exp_nonneg _)
  have hr_ge1 : 1 ≤ (schroderFourth k : ℝ) * Real.exp (k : ℝ) :=
    one_le_mul_of_one_le_of_one_le (one_le_schroderFourth_cast k)
      (Real.one_le_exp (Nat.cast_nonneg k))
  have hq_cont : Continuous q := (continuous_ckNorm hΩc hΩu le_top).congr
    fun f ↦ (ckSeminorm_apply k hΩc hΩu le_top f).symm
  have hp_eq : ∀ f : CompactSmoothMap Ω E, p f = (schroderFourth k : ℝ) * Real.exp (k : ℝ) * q f :=
    fun f ↦ by change (Real.toNNReal _ : ℝ) * q f = _; rw [Real.coe_toNNReal _ hr0]
  have hp_cont : Continuous p := (continuous_const.mul hq_cont).congr fun f ↦ (hp_eq f).symm
  refine ⟨⟨hq_cont, hp_cont⟩, fun L φ hsum_p ↦ ?_⟩
  have hqp : ∀ f : CompactSmoothMap Ω E, ckNorm k f ≤ p f := fun f ↦ by
    rw [hp_eq, ckSeminorm_apply]; exact le_mul_of_one_le_left (ckNorm_nonneg k f) hr_ge1
  have hsum_q : ∑ j : Fin L, ckNorm k (kappa (φ j)) ≤ 1 :=
    (Finset.sum_le_sum fun j _ ↦ hqp (kappa (φ j))).trans hsum_p
  have hk_mul : (k : ℝ) * ∑ j : Fin L, ckNorm k (kappa (φ j)) ≤ (k : ℝ) :=
    (mul_le_mul_of_nonneg_left hsum_q (Nat.cast_nonneg k)).trans_eq (mul_one _)
  have hbound := (ckNorm_kappa_prod_le hΩc hΩu le_top φ hsum_q).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hk_mul)
      (schroderFourth_cast_pos k).le) (Finset.sum_nonneg fun j _ ↦ ckNorm_nonneg k _))
  rw [ckSeminorm_apply]; refine hbound.trans_eq ?_; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hp_eq, ckSeminorm_apply]

/-- Explicit local $\mu$-convexity seminorm estimate for `CompactBoundaryFixingDiff ⊤ Ω`
(`main.tex`, Appendix A, Remark A.1, lines 1337–1376). -/
theorem boundaryFixing_locallyMuConvex_ckSeminorm {Ω : Set E} (hΩc : IsCompact Ω)
    (hΩv : Convex ℝ Ω) (hΩne : Ω.Nonempty) (hΩd : closure (interior Ω) = Ω) (k : ℕ) :
    let hΩu := uniqueDiffOn_of_denseInterior hΩc hΩv hΩne hΩd
    let q : Seminorm ℝ (CompactSmoothMap Ω E) := ckSeminorm k hΩc hΩu le_top
    let p : Seminorm ℝ (CompactSmoothMap Ω E) :=
      Real.toNNReal ((schroderFourth k : ℝ) * Real.exp (k : ℝ)) • q
    (@Continuous _ _ (CompactContDiffMap.topology hΩc hΩu) _ q ∧
        @Continuous _ _ (CompactContDiffMap.topology hΩc hΩu) _ p) ∧
      ∀ (L : ℕ) (g : Fin L → CompactBoundaryFixingDiff (⊤ : ℕ∞) Ω),
        (∑ j : Fin L, p (kappa (g j).1)) ≤ 1 →
        kappa ((List.ofFn g).reverse.prod).1 ∈ boundaryVanishingSubmodule (⊤ : ℕ∞) Ω E ∧
          (List.ofFn fun j : Fin L ↦ (g j).1).reverse.prod ∈ boundaryFixingSubgroup (⊤ : ℕ∞) Ω ∧
          q (kappa ((List.ofFn g).reverse.prod).1) ≤ ∑ j : Fin L, p (kappa (g j).1) := by
  intro hΩu q p; obtain ⟨hcont, hcore⟩ := locallyMuConvex_ckSeminorm_core (E := E) hΩc hΩu k
  refine ⟨hcont, fun L g hsum_p ↦ ?_⟩
  have hprod : ((List.ofFn g).reverse.prod).1 =
      (List.ofFn fun j : Fin L ↦ (g j).1).reverse.prod := by
    rw [SubmonoidClass.coe_list_prod, List.map_reverse, List.map_ofFn]; rfl
  exact ⟨kappa_mem_boundaryVanishing_iff.mpr ((List.ofFn g).reverse.prod).2,
    hprod ▸ ((List.ofFn g).reverse.prod).2, by rw [hprod]; exact hcore L (fun j ↦ (g j).1) hsum_p⟩

/-- Explicit local $\mu$-convexity seminorm estimate for `cubeConnectedComponent e` and
`cubeStratifiedSmooth e` (`main.tex`, Remarks 4.5 and A.1). -/
theorem cubeConnectedComponent_locallyMuConvex_ckSeminorm {d : ℕ} (e : E ≃L[ℝ] (Fin d → ℝ))
    (k : ℕ) :
    let hΩc := isCompact_cubeSet e
    let hΩu := uniqueDiffOn_cubeSet e
    let q : Seminorm ℝ (CompactSmoothMap (cubeSet e) E) := ckSeminorm k hΩc hΩu le_top
    let p : Seminorm ℝ (CompactSmoothMap (cubeSet e) E) :=
      Real.toNNReal ((schroderFourth k : ℝ) * Real.exp (k : ℝ)) • q
    (@Continuous _ _ (CompactContDiffMap.topology hΩc hΩu) _ q ∧
        @Continuous _ _ (CompactContDiffMap.topology hΩc hΩu) _ p) ∧
      ∀ (L : ℕ) (g : Fin L → cubeConnectedComponent e),
        (∑ j : Fin L, p (kappa (g j).1)) ≤ 1 →
        kappa ((List.ofFn g).reverse.prod).1 ∈ cubeStratifiedSmooth e ∧
          (List.ofFn fun j : Fin L ↦ (g j).1).reverse.prod ∈ cubeConnectedComponent e ∧
          q (kappa ((List.ofFn g).reverse.prod).1) ≤ ∑ j : Fin L, p (kappa (g j).1) := by
  intro hΩc hΩu q p; obtain ⟨hcont, hcore⟩ := locallyMuConvex_ckSeminorm_core (E := E) hΩc hΩu k
  refine ⟨hcont, fun L g hsum_p ↦ ?_⟩
  have hprod : ((List.ofFn g).reverse.prod).1 =
      (List.ofFn fun j : Fin L ↦ (g j).1).reverse.prod := by
    rw [SubmonoidClass.coe_list_prod, List.map_reverse, List.map_ofFn]; rfl
  exact ⟨kappa_mem_cubeStratifiedSubmodule_of_mem_connectedComponentOfOne e le_top
      ((List.ofFn g).reverse.prod).2, hprod ▸ ((List.ofFn g).reverse.prod).2,
    by rw [hprod]; exact hcore L (fun j ↦ (g j).1) hsum_p⟩

end LocalMuConvexity

/-! ### 5. Appendix B — Rescaling and 1D Curve Multi-Layer Witness -/

section AppendixB

/-- Linearity of `curveResidual` under scalar multiplication of weights. -/
theorem curveResidual_smul {M : ℕ} (c : ℝ) (w : Fin M → ℝ) :
    curveResidual (c • w) = c • curveResidual w := by
  ext t; change curveResidual (c • w) t = c * curveResidual w t; simp [Finset.mul_sum, mul_assoc]

/-- On `unitIntervalSet = [0, 1]`, any nonzero `C^m` (`2 ≤ m`) map vanishing at `{0, 1}` satisfies
`derivNorm 1 f < derivNorm 2 f`. -/
theorem derivNorm_one_lt_derivNorm_two_unitInterval {m : ℕ∞} (h2m : (2 : ℕ∞) ≤ m)
    {f : CompactContDiffMap m unitIntervalSet ℝ}
    (hf_bdry : f ∈ boundaryVanishingSubmodule m unitIntervalSet ℝ) (hf_ne : f ≠ 0) :
    derivNorm 1 f < derivNorm 2 f := by
  let g : ℝ → ℝ := f.extend
  have hg_cd : ContDiffOn ℝ 2 g unitIntervalSet :=
    f.contDiffOn_extend.of_le (by simpa using (WithTop.coe_le_coe.mpr h2m : ((2 : ℕ∞) : ℕ∞ω) ≤ m))
  have hg0 : g 0 = 0 := by
    simpa [g, f.extend_apply_of_mem zero_mem_unitIntervalSet] using
      hf_bdry ⟨0, zero_mem_unitIntervalSet⟩ (by rw [frontier_unitIntervalSet]; simp)
  have hg1 : g 1 = 0 := by
    simpa [g, f.extend_apply_of_mem one_mem_unitIntervalSet] using
      hf_bdry ⟨1, one_mem_unitIntervalSet⟩ (by rw [frontier_unitIntervalSet]; simp)
  have hIoo_sub : Ioo (0 : ℝ) 1 ⊆ unitIntervalSet := unitIntervalSet_def.symm ▸ Ioo_subset_Icc_self
  obtain ⟨c, hc, hc_deriv⟩ := exists_deriv_eq_slope g zero_lt_one
    (hg_cd.continuousOn.mono unitIntervalSet_def.symm.le)
    ((hg_cd.differentiableOn (by simp)).mono hIoo_sub)
  let g' : ℝ → ℝ := derivWithin g unitIntervalSet
  have hg'_eq : g' = iteratedDerivWithin 1 g unitIntervalSet := iteratedDerivWithin_one.symm
  have hg'c : g' c = 0 := by
    rw [show g' c = deriv g c from derivWithin_of_mem_nhds
      (unitIntervalSet_def.symm ▸ Icc_mem_nhds hc.1 hc.2), hc_deriv, hg0, hg1]; simp
  have hg''_le : ∀ z ∈ Ioo (0 : ℝ) 1, |deriv g' z| ≤ derivNorm 2 f := fun z hz ↦ by
    have hd_eq : deriv g' z = iteratedDerivWithin 2 g unitIntervalSet z := by
      rw [← derivWithin_of_mem_nhds (unitIntervalSet_def.symm ▸ Icc_mem_nhds hz.1 hz.2),
        hg'_eq, ← iteratedDerivWithin_succ]
    rw [hd_eq, ← Real.norm_eq_abs, ← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
    exact norm_iteratedFDerivWithin_le_derivNorm isCompact_unitIntervalSet
      uniqueDiffOn_unitIntervalSet h2m f (hIoo_sub hz)
  have hmvt : ∀ a b : ℝ, a ∈ unitIntervalSet → b ∈ unitIntervalSet → a < b →
      |g' b - g' a| ≤ derivNorm 2 f * (b - a) := fun a b ha hb hab ↦ by
    have ha' := mem_unitIntervalSet_iff.mp ha; have hb' := mem_unitIntervalSet_iff.mp hb
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope g' hab
      ((hg'_eq ▸ hg_cd.continuousOn_iteratedDerivWithin (by simp) uniqueDiffOn_unitIntervalSet).mono
        (unitIntervalSet_def.symm ▸ Icc_subset_Icc ha'.1 hb'.2))
      ((hg'_eq ▸
        hg_cd.differentiableOn_iteratedDerivWithin (by simp) uniqueDiffOn_unitIntervalSet).mono
        ((Ioo_subset_Ioo ha'.1 hb'.2).trans hIoo_sub))
    rw [eq_div_iff (sub_pos.mpr hab).ne'] at hξ_eq
    rw [← hξ_eq, abs_mul, abs_of_pos (sub_pos.mpr hab)]
    exact mul_le_mul_of_nonneg_right
      (hg''_le ξ (Ioo_subset_Ioo ha'.1 hb'.2 hξ)) (sub_pos.mpr hab).le
  have hg'_bound : ∀ x ∈ unitIntervalSet, |g' x| ≤ derivNorm 2 f * |x - c| := fun x hx ↦ by
    rcases lt_trichotomy c x with hcx | rfl | hxc
    · have h := hmvt c x (hIoo_sub hc) hx hcx
      rwa [hg'c, sub_zero, ← abs_of_pos (sub_pos.mpr hcx)] at h
    · simp [hg'c]
    · have h := hmvt x c hx (hIoo_sub hc) hxc
      rwa [hg'c, zero_sub, abs_neg, ← abs_of_pos (sub_pos.mpr hxc),
        ← abs_neg (c - x), neg_sub] at h
  have hd2_pos : 0 < derivNorm 2 f := by
    refine lt_of_le_of_ne (derivNorm_nonneg 2 f) fun hd2_0 ↦ hf_ne ?_
    ext t; have ht := mem_unitIntervalSet_iff.mp t.2
    have hgt : g t.1 = 0 := by
      rcases eq_or_lt_of_le ht.1 with ht0 | ht0
      · rw [← ht0, hg0]
      · obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope g ht0
          (hg_cd.continuousOn.mono fun x hx ↦ mem_unitIntervalSet_iff.mpr ⟨hx.1, hx.2.trans ht.2⟩)
          ((hg_cd.differentiableOn (by simp)).mono ((Ioo_subset_Ioo le_rfl ht.2).trans hIoo_sub))
        have hξ_mem := Ioo_subset_Ioo le_rfl ht.2 hξ
        have hξ0 : deriv g ξ = 0 := by
          have hb := hg'_bound ξ (hIoo_sub hξ_mem)
          rw [← hd2_0, zero_mul, abs_nonpos_iff] at hb
          rwa [← derivWithin_of_mem_nhds
            (unitIntervalSet_def.symm ▸ Icc_mem_nhds hξ_mem.1 hξ_mem.2)]
        rw [hξ0, hg0, sub_zero, eq_comm, div_eq_zero_iff] at hξ_eq
        exact hξ_eq.resolve_right (sub_pos.mpr ht0).ne'
    simpa [g, f.extend_coe] using hgt
  let r : ℝ := max c (1 - c)
  have h1_le : derivNorm 1 f ≤ derivNorm 2 f * r := by
    refine derivNorm_le_of_forall_le f
      (mul_nonneg hd2_pos.le (le_trans hc.1.le (le_max_left _ _))) fun x hx ↦ ?_
    have hx' := mem_unitIntervalSet_iff.mp hx
    rw [norm_iteratedFDerivWithin_one g (uniqueDiffOn_unitIntervalSet x hx),
      ← norm_derivWithin_eq_norm_fderivWithin, Real.norm_eq_abs]
    exact (hg'_bound x hx).trans (mul_le_mul_of_nonneg_left (abs_le.mpr
      ⟨by linarith [hx'.1, le_max_left c (1 - c)], by linarith [hx'.2, le_max_right c (1 - c)]⟩)
      hd2_pos.le)
  exact h1_le.trans_lt ((mul_lt_mul_of_pos_left (max_lt hc.2 (sub_lt_self 1 hc.1)) hd2_pos).trans_eq
    (mul_one _))

private lemma ckNorm_two_curveBasis_le {n : ℕ} (hn : 1 ≤ n) :
    ckNorm 2 (curveBasis n) ≤ (n : ℝ) * π := by
  have hnπ_pos : 0 < (n : ℝ) * π :=
    mul_pos (by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn) Real.pi_pos
  have hnpi1 : (1 : ℝ) ≤ (n : ℝ) * π :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn) (le_trans (by norm_num) Real.two_le_pi)
  rw [ckNorm_le_iff]; intro j hj
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
  · refine derivNorm_le_of_forall_le _ hnπ_pos.le fun x hx ↦ ?_
    rw [norm_iteratedFDerivWithin_zero, (curveBasis n).extend_apply_of_mem hx, curveBasis_apply,
      curveBasisFun_def, Real.norm_eq_abs, abs_div, abs_of_pos hnπ_pos]
    exact ((div_le_one hnπ_pos).mpr ((Real.abs_sin_le_one _).trans hnpi1)).trans hnpi1
  · simpa only [derivNorm_one_curveBasis hn] using hnpi1
  · refine derivNorm_le_of_forall_le _ hnπ_pos.le fun x hx ↦ ?_
    rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin, iteratedDerivWithin_succ,
      iteratedDerivWithin_one]
    have hEq : EqOn (derivWithin (curveBasis n).extend unitIntervalSet)
        (fun y ↦ Real.cos ((n : ℝ) * π * y)) unitIntervalSet := fun _ hy ↦
      derivWithin_curveBasis_extend hn hy
    have hlin : HasDerivAt (fun t : ℝ ↦ (n : ℝ) * π * t) ((n : ℝ) * π) x := by
      simpa using (hasDerivAt_id x).const_mul ((n : ℝ) * π)
    have hd : derivWithin (derivWithin (curveBasis n).extend unitIntervalSet) unitIntervalSet x =
        -Real.sin ((n : ℝ) * π * x) * ((n : ℝ) * π) :=
      (((Real.hasDerivAt_cos ((n : ℝ) * π * x)).comp x hlin).hasDerivWithinAt.congr hEq
        (hEq hx)).derivWithin (uniqueDiffOn_unitIntervalSet x hx)
    rw [hd, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hnπ_pos.le]
    exact (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) hnπ_pos.le).trans_eq (one_mul _)

/-- `C^2` norm bound `ckNorm 2 (curveResidual w) ≤ ∑ i, |w i| * ((i.1 + 1) * π)`
(`main.tex`, Appendix B, eq. (B.3), lines 1407–1413). -/
theorem ckNorm_two_curveResidual_le {M : ℕ} (w : Fin M → ℝ) :
    ckNorm 2 (curveResidual w) ≤ ∑ i : Fin M, |w i| * (((i.1 + 1 : ℕ) : ℝ) * π) := by
  rw [curveResidual_def]
  have hsum : ∀ s : Finset (Fin M), ckNorm 2 (∑ i ∈ s, w i • curveBasis (i.1 + 1)) ≤
        ∑ i ∈ s, |w i| * (((i.1 + 1 : ℕ) : ℝ) * π) := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      have hadd := ckNorm_add_le isCompact_unitIntervalSet uniqueDiffOn_unitIntervalSet (k := 2)
        le_top (w a • curveBasis (a.1 + 1)) (∑ i ∈ s, w i • curveBasis (i.1 + 1))
      have hsmul := ckNorm_smul_le isCompact_unitIntervalSet uniqueDiffOn_unitIntervalSet (k := 2)
        le_top (w a) (curveBasis (a.1 + 1))
      rw [Real.norm_eq_abs] at hsmul
      exact hadd.trans (add_le_add (hsmul.trans (mul_le_mul_of_nonneg_left
        (ckNorm_two_curveBasis_le (Nat.le_add_left 1 a.1)) (abs_nonneg _))) ih)
  exact hsum Finset.univ

private lemma exists_boundaryFixing_kappa_curveResidual {M : ℕ} (w : Fin M → ℝ)
    (hw : derivNorm 1 (curveResidual w) < 1) :
    ∃ φ ∈ CompactBoundaryFixingDiff (⊤ : ℕ∞) unitIntervalSet, kappa φ = curveResidual w :=
  have hint := (denseInterior_iff_interior_nonempty isCompact_unitIntervalSet
    convex_unitIntervalSet).mp denseInterior_unitIntervalSet
  ⟨ofBoundaryVanishingDerivNormLtOne isCompact_unitIntervalSet convex_unitIntervalSet hint le_top
      (curveResidual_mem_boundaryVanishingSubmodule w) hw,
    ofBoundaryVanishingDerivNormLtOne_mem_boundaryFixing isCompact_unitIntervalSet
      convex_unitIntervalSet hint le_top _ hw,
    kappa_ofBoundaryVanishingDerivNormLtOne isCompact_unitIntervalSet convex_unitIntervalSet
      hint le_top _ hw⟩

/-- Domain invariance `MapsTo (id + (curveResidual w).extend) [0, 1] [0, 1]` when
`derivNorm 1 (curveResidual w) < 1`. -/
theorem mapsTo_id_add_curveResidual_of_derivNorm_lt_one {M : ℕ} {w : Fin M → ℝ}
    (hw : derivNorm 1 (curveResidual w) < 1) :
    MapsTo (fun x ↦ x + (curveResidual w).extend x) unitIntervalSet unitIntervalSet :=
  mapsTo_id_add_of_mem_kappa_boundaryFixing (exists_boundaryFixing_kappa_curveResidual w hw)

private lemma sum_ckNorm_unitNormSumScale_le_one {L M : ℕ} (k : ℕ) (W : Fin L → Fin M → ℝ) :
    let α := unitNormSumScale (fun j ↦ ckNorm k (curveResidual (W j)))
    ∑ ℓ : Fin L, ckNorm k (curveResidual (α • W ℓ)) ≤ 1 := by
  intro α
  have hnorms : ∀ j : Fin L, 0 ≤ ckNorm k (curveResidual (W j)) := fun j ↦ ckNorm_nonneg k _
  have hα0 : 0 ≤ α := unitNormSumScale_nonneg hnorms
  have hck_eq : ∀ ℓ : Fin L, ckNorm k (curveResidual (α • W ℓ)) =
      α * ckNorm k (curveResidual (W ℓ)) := fun ℓ ↦ by
    rw [curveResidual_smul]
    have hsm := map_smul_eq_mul (ckSeminorm k isCompact_unitIntervalSet
      uniqueDiffOn_unitIntervalSet le_top) α (curveResidual (W ℓ))
    simpa [ckSeminorm_apply, Real.norm_eq_abs, abs_of_nonneg hα0] using hsm
  simp_rw [hck_eq]; exact sum_mul_unitNormSumScale_le_one hnorms

/-- Appendix B rescaled multiple-composition `C^k` estimate when each rescaled layer has
`derivNorm 1 < 1` (`main.tex`, Appendix B, eq. (B.4),
lines 1407–1417). -/
theorem curveResidual_unitNormSumScale_multipleComposition_of_derivNorm_lt {L M : ℕ} (k : ℕ)
    (W : Fin L → Fin M → ℝ)
    (hderiv : ∀ ℓ : Fin L,
      derivNorm 1 (curveResidual (unitNormSumScale (fun j ↦ ckNorm k (curveResidual (W j))) •
        W ℓ)) < 1) :
    let norms : Fin L → ℝ := fun j ↦ ckNorm k (curveResidual (W j))
    let α : ℝ := unitNormSumScale norms
    let rescaled : Fin L → CompactSmoothMap unitIntervalSet ℝ := fun ℓ ↦ curveResidual (α • W ℓ)
    let hmaps :
        ∀ ℓ : Fin L, MapsTo (fun x ↦ x + (rescaled ℓ).extend x) unitIntervalSet unitIntervalSet :=
      fun ℓ ↦ mapsTo_id_add_curveResidual_of_derivNorm_lt_one (hderiv ℓ)
    (∑ ℓ : Fin L, ckNorm k (rescaled ℓ) ≤ 1) ∧
      (∃ ψ ∈ CompactBoundaryFixingDiff (⊤ : ℕ∞) unitIntervalSet,
        kappa ψ = compPerturbFin rescaled hmaps) ∧
      ckNorm k (compPerturbFin rescaled hmaps) ≤ (schroderFourth k : ℝ) *
        Real.exp ((k : ℝ) * ∑ ℓ : Fin L, ckNorm k (rescaled ℓ)) *
        ∑ ℓ : Fin L, ckNorm k (rescaled ℓ) ∧
      ckNorm k (compPerturbFin rescaled hmaps) ≤
        (schroderFourth k : ℝ) * Real.exp (k : ℝ) * ∑ ℓ : Fin L, ckNorm k (rescaled ℓ) := by
  intro norms α rescaled hmaps
  have hsum := sum_ckNorm_unitNormSumScale_le_one k W
  have hκ : ∀ ℓ : Fin L, ∃ φ ∈ CompactBoundaryFixingDiff (⊤ : ℕ∞) unitIntervalSet,
      kappa φ = rescaled ℓ := fun ℓ ↦ exists_boundaryFixing_kappa_curveResidual _ (hderiv ℓ)
  obtain ⟨ψ, hψ_mem, hψ_eq⟩ := compPerturbFin_mem_kappa_boundaryFixing hκ
  have hcomp_eq : compPerturbFin rescaled hmaps =
      compPerturbFin rescaled (fun ℓ ↦ mapsTo_id_add_of_mem_kappa_boundaryFixing (hκ ℓ)) :=
    compPerturbFin_congr rfl _ _
  refine ⟨hsum, ⟨ψ, hψ_mem, hψ_eq.trans hcomp_eq.symm⟩, ?_, ?_⟩
  · rw [hcomp_eq]; exact multipleComposition_ckNorm_le isCompact_unitIntervalSet
      convex_unitIntervalSet denseInterior_unitIntervalSet.1 denseInterior_unitIntervalSet.2 k
      rescaled hκ hsum
  · rw [hcomp_eq]; exact multipleComposition_ckNorm_le_exp isCompact_unitIntervalSet
      convex_unitIntervalSet denseInterior_unitIntervalSet.1 denseInterior_unitIntervalSet.2 k
      rescaled hκ hsum

/-- Unconditional Appendix B rescaled multiple-composition `C^k` estimate for `2 ≤ k`: Rolle's
theorem guarantees `derivNorm 1 (rescaled ℓ) < 1` (`main.tex`, Appendix B, lines 1407–1417). -/
theorem curveResidual_unitNormSumScale_multipleComposition_of_two_le {L M k : ℕ} (hk : 2 ≤ k)
    (W : Fin L → Fin M → ℝ) :
    let norms : Fin L → ℝ := fun j ↦ ckNorm k (curveResidual (W j))
    let α : ℝ := unitNormSumScale norms
    let rescaled : Fin L → CompactSmoothMap unitIntervalSet ℝ := fun ℓ ↦ curveResidual (α • W ℓ)
    ∀ (hmaps :
        ∀ ℓ : Fin L, MapsTo (fun x ↦ x + (rescaled ℓ).extend x) unitIntervalSet unitIntervalSet),
      (∀ ℓ : Fin L, derivNorm 1 (rescaled ℓ) < 1) ∧
      (∑ ℓ : Fin L, ckNorm k (rescaled ℓ) ≤ 1) ∧
      (∃ ψ ∈ CompactBoundaryFixingDiff (⊤ : ℕ∞) unitIntervalSet,
        kappa ψ = compPerturbFin rescaled hmaps) ∧
      ckNorm k (compPerturbFin rescaled hmaps) ≤ (schroderFourth k : ℝ) *
        Real.exp ((k : ℝ) * ∑ ℓ : Fin L, ckNorm k (rescaled ℓ)) *
        ∑ ℓ : Fin L, ckNorm k (rescaled ℓ) ∧
      ckNorm k (compPerturbFin rescaled hmaps) ≤
        (schroderFourth k : ℝ) * Real.exp (k : ℝ) * ∑ ℓ : Fin L, ckNorm k (rescaled ℓ) := by
  intro norms α rescaled hmaps
  have hsum := sum_ckNorm_unitNormSumScale_le_one k W
  have hderiv : ∀ ℓ : Fin L, derivNorm 1 (rescaled ℓ) < 1 := fun ℓ ↦ by
    by_cases h0 : rescaled ℓ = 0
    · simp [h0]
    · have hlt := derivNorm_one_lt_derivNorm_two_unitInterval le_top
        (curveResidual_mem_boundaryVanishingSubmodule (α • W ℓ)) h0
      have h2_le := (derivNorm_le_ckNorm hk (rescaled ℓ)).trans (Finset.single_le_sum
        (f := fun j ↦ ckNorm k (rescaled j)) (fun j _ ↦ ckNorm_nonneg k _) (Finset.mem_univ ℓ))
      exact hlt.trans_le (h2_le.trans hsum)
  have hres := curveResidual_unitNormSumScale_multipleComposition_of_derivNorm_lt k W hderiv
  have hcongr : compPerturbFin rescaled hmaps =
      compPerturbFin rescaled
        (fun ℓ ↦ mapsTo_id_add_curveResidual_of_derivNorm_lt_one (hderiv ℓ)) :=
    compPerturbFin_congr rfl _ _
  refine ⟨hderiv, hres.1, ?_, ?_, ?_⟩ <;> [simpa [← hcongr] using hres.2.1;
    simpa [← hcongr] using hres.2.2.1; simpa [← hcongr] using hres.2.2.2]

/-- Concrete two-layer 1D Fourier curve residual family `Fin 2 → CompactSmoothMap [0, 1] ℝ`
(`main.tex`, Appendix B, eq. (B.3), lines 1393–1399):
`f 0 = curveResidual ![1 / 16, 0]` and `f 1 = curveResidual ![0, 1 / 32]`. -/
def twoLayerCurveWitness : Fin 2 → CompactSmoothMap unitIntervalSet ℝ :=
  ![curveResidual ![(1 / 16 : ℝ), 0], curveResidual ![0, (1 / 32 : ℝ)]]
theorem twoLayerCurveWitness_def :
    twoLayerCurveWitness =
      ![curveResidual ![(1 / 16 : ℝ), 0], curveResidual ![0, (1 / 32 : ℝ)]] := by rfl
@[simp, grind =] theorem twoLayerCurveWitness_zero :
    twoLayerCurveWitness 0 = curveResidual ![(1 / 16 : ℝ), 0] := by rfl
@[simp, grind =] theorem twoLayerCurveWitness_one :
    twoLayerCurveWitness 1 = curveResidual ![0, (1 / 32 : ℝ)] := by rfl

/-- Domain invariance for both layers of `twoLayerCurveWitness`. -/
theorem twoLayerCurveWitness_mapsTo (j : Fin 2) :
    MapsTo (fun x ↦ x + (twoLayerCurveWitness j).extend x) unitIntervalSet unitIntervalSet := by
  fin_cases j
  · exact mapsTo_id_add_curveResidual_of_derivNorm_lt_one
      ((derivNorm_one_curveResidual_le ![(1 / 16 : ℝ), 0]).trans_lt (by norm_num))
  · exact mapsTo_id_add_curveResidual_of_derivNorm_lt_one
      ((derivNorm_one_curveResidual_le ![0, (1 / 32 : ℝ)]).trans_lt (by norm_num))

/-- Non-vacuity verification on `twoLayerCurveWitness` for Proposition 4.1 (`k = 2`) and
Appendix B: distinct nonzero layers, `0 < S ≤ 1 / 2`, nonzero composite, and explicit `C^2` and
normalized-ratio bounds with `M_2 = 1`. -/
theorem twoLayerCurveWitness_multipleComposition :
    let f := twoLayerCurveWitness
    let S : ℝ := ∑ j : Fin 2, ckNorm 2 (f j)
    let comp := compPerturbFin f twoLayerCurveWitness_mapsTo
    f 0 ≠ 0 ∧ f 1 ≠ 0 ∧ f 0 ≠ f 1 ∧ 0 < S ∧ S ≤ 1 / 2 ∧ comp ≠ 0 ∧
      ckNorm 2 comp ≤ Real.exp (2 * S) * S ∧ ckNorm 2 comp ≤ Real.exp 2 * S ∧
      ckNorm 2 comp / (S * Real.exp (2 * S)) ≤ 1 := by
  intro f S comp
  have hx_half : (1 / 2 : ℝ) ∈ unitIntervalSet :=
    mem_unitIntervalSet_iff.mpr ⟨by norm_num, by norm_num⟩
  have hx_qtr : (1 / 4 : ℝ) ∈ unitIntervalSet :=
    mem_unitIntervalSet_iff.mpr ⟨by norm_num, by norm_num⟩
  have hf0_val : f 0 ⟨1 / 2, hx_half⟩ = 1 / (16 * π) := by
    simp only [f, twoLayerCurveWitness_zero, curveResidual_apply, Fin.sum_univ_two, Fin.val_zero,
      Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one, curveBasisFun_def]
    norm_num [show π * (1 / 2 : ℝ) = π / 2 by ring, Real.sin_pi_div_two]; ring
  have hf1_at_half : f 1 ⟨1 / 2, hx_half⟩ = 0 := by
    simp only [f, twoLayerCurveWitness_one, curveResidual_apply, Fin.sum_univ_two, Fin.val_zero,
      Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one, curveBasisFun_def]
    norm_num [show (2 : ℝ) * π * (1 / 2) = π by ring, Real.sin_pi]
  have hf1_at_qtr : f 1 ⟨1 / 4, hx_qtr⟩ = 1 / (64 * π) := by
    simp only [f, twoLayerCurveWitness_one, curveResidual_apply, Fin.sum_univ_two, Fin.val_zero,
      Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one, curveBasisFun_def]
    norm_num [show (2 : ℝ) * π * (1 / 4) = π / 2 by ring, Real.sin_pi_div_two]; ring
  have hf0_ne : f 0 ≠ 0 := fun h0 ↦ (by positivity : (0 : ℝ) < 1 / (16 * π)).ne' <|
    hf0_val.symm.trans
      (congrArg (fun u : CompactSmoothMap unitIntervalSet ℝ ↦ u ⟨1 / 2, hx_half⟩) h0)
  have hf1_ne : f 1 ≠ 0 := fun h0 ↦ (by positivity : (0 : ℝ) < 1 / (64 * π)).ne' <|
    hf1_at_qtr.symm.trans
      (congrArg (fun u : CompactSmoothMap unitIntervalSet ℝ ↦ u ⟨1 / 4, hx_qtr⟩) h0)
  have hf01_ne : f 0 ≠ f 1 := fun heq ↦ (by positivity : (0 : ℝ) < 1 / (16 * π)).ne' <|
    (hf0_val.symm.trans (congrArg (fun u : CompactSmoothMap unitIntervalSet ℝ ↦
      u ⟨1 / 2, hx_half⟩) heq)).trans hf1_at_half
  have hS_pos : 0 < S := by
    have hf0_pos : 0 < ‖f 0 ⟨1 / 2, hx_half⟩‖ := by
      rw [hf0_val, Real.norm_eq_abs, abs_of_pos (by positivity)]; positivity
    have h0 := hf0_pos.trans_le ((norm_apply_le_derivNorm_zero isCompact_unitIntervalSet
      uniqueDiffOn_unitIntervalSet (f 0) ⟨1 / 2, hx_half⟩).trans
      (derivNorm_le_ckNorm (j := 0) (k := 2) (by omega) (f 0)))
    simpa [S, Fin.sum_univ_two] using add_pos_of_pos_of_nonneg h0 (ckNorm_nonneg 2 (f 1))
  have hS_le : S ≤ 1 / 2 := by
    have h0 : ckNorm 2 (f 0) ≤ π / 16 :=
      (ckNorm_two_curveResidual_le ![(1 / 16 : ℝ), 0]).trans_eq (by norm_num; ring)
    have h1 : ckNorm 2 (f 1) ≤ π / 16 :=
      (ckNorm_two_curveResidual_le ![0, (1 / 32 : ℝ)]).trans_eq (by norm_num; ring)
    linarith [Real.pi_lt_four, Fin.sum_univ_two (fun j ↦ ckNorm 2 (f j))]
  have hcomp_ne : comp ≠ 0 := by
    intro h0
    have hval := congrArg (fun u : CompactSmoothMap unitIntervalSet ℝ ↦ u ⟨1 / 2, hx_half⟩) h0
    have hmaps0 : (1 / 2 : ℝ) + f 0 ⟨1 / 2, hx_half⟩ ∈ unitIntervalSet := by
      have h := twoLayerCurveWitness_mapsTo 0 hx_half; dsimp only at h
      rwa [CompactContDiffMap.extend_coe (f 0) ⟨1 / 2, hx_half⟩] at h
    have hcomp_eq : comp ⟨1 / 2, hx_half⟩ =
        f 0 ⟨1 / 2, hx_half⟩ + f 1 ⟨(1 / 2 : ℝ) + f 0 ⟨1 / 2, hx_half⟩, hmaps0⟩ := by
      change compPerturbFin f twoLayerCurveWitness_mapsTo ⟨1 / 2, hx_half⟩ = _
      rw [compPerturbFin_two, compPerturb_apply]
    have hf1_abs : |f 1 ⟨(1 / 2 : ℝ) + f 0 ⟨1 / 2, hx_half⟩, hmaps0⟩| ≤ 1 / (64 * π) := by
      simp only [f, twoLayerCurveWitness_one, curveResidual_apply, Fin.sum_univ_two, Fin.val_zero,
        Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one, curveBasisFun_def,
        zero_mul, zero_add]
      norm_num [abs_mul, abs_div]
      exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Real.abs_sin_le_one _)
        (by positivity)) (by norm_num)).trans_eq (by ring)
    have hf1_bound := (abs_le.mp hf1_abs).1
    have hgap : (0 : ℝ) < 1 / (16 * π) - 1 / (64 * π) := by
      rw [show (1 : ℝ) / (16 * π) - 1 / (64 * π) = 3 / (64 * π) by ring]; positivity
    have hcomp_pos : 0 < comp ⟨1 / 2, hx_half⟩ := by linarith [hcomp_eq, hf0_val, hf1_bound]
    exact hcomp_pos.ne' (by simpa using hval)
  have hκ : ∀ j : Fin 2, ∃ φ ∈ CompactBoundaryFixingDiff (⊤ : ℕ∞) unitIntervalSet,
      kappa φ = f j := fun j ↦ by
    fin_cases j
    · exact exists_boundaryFixing_kappa_curveResidual _
        ((derivNorm_one_curveResidual_le ![(1 / 16 : ℝ), 0]).trans_lt (by norm_num))
    · exact exists_boundaryFixing_kappa_curveResidual _
        ((derivNorm_one_curveResidual_le ![0, (1 / 32 : ℝ)]).trans_lt (by norm_num))
  have hcomp_congr : comp =
      compPerturbFin f (fun j ↦ mapsTo_id_add_of_mem_kappa_boundaryFixing (hκ j)) :=
    compPerturbFin_congr rfl _ _
  have hbound : ckNorm 2 comp ≤ Real.exp (2 * S) * S := by
    rw [hcomp_congr]
    refine (multipleComposition_ckNorm_le isCompact_unitIntervalSet convex_unitIntervalSet
      denseInterior_unitIntervalSet.1 denseInterior_unitIntervalSet.2 2 f hκ
      (hS_le.trans (by norm_num))).trans_eq ?_
    simp [S, schroderFourth_two]
  have hbound_exp : ckNorm 2 comp ≤ Real.exp 2 * S :=
    hbound.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hS_pos.le)
  have hratio : ckNorm 2 comp / (S * Real.exp (2 * S)) ≤ 1 := by
    rw [div_le_one (mul_pos hS_pos (Real.exp_pos _)), mul_comm S]; exact hbound
  exact ⟨hf0_ne, hf1_ne, hf01_ne, hS_pos, hS_le, hcomp_ne, hbound, hbound_exp, hratio⟩

end AppendixB

end Papers.arxiv_2207_11141
