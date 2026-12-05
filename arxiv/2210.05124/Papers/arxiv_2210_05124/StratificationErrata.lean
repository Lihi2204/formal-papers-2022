module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abigail Hickok, "Persistence Diagram
   Bundles: A Multidimensional Generalization of Vineyards", arXiv:2210.05124,
   https://arxiv.org/abs/2210.05124. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Papers.arxiv_2210_05124.StratificationExamples

import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Boundary Codimension Counterexamples (`Circle`, Statement Refinements 1A and 1B)

Explicit, compiling counterexamples on the compact 1-manifold `Circle` demonstrating that the two
codimension-boundary hypotheses omitted from `theory.tex`
(`arXiv:2210.05124v2`) are mathematically necessary for the compiled statements in Section 4.2 and
Appendix A.2, proved under standard Lean axioms (the `S²` strict-weak-order counterexample lives
in `StratificationErrataTwo`):

1. **Refinement 1A (`erratum1A_counterexample`)**: `ℓ = 0` omitted from the manifold hypothesis in
   `\label{lem:stratum}`, and `\label{lem:Zboundary}` (`theory.tex:534`,
   `616`, `1245`).
2. **Refinement 1B (`erratum1B_counterexample`)**: `m > n` emptiness omitted in
   `\label{lem:stratum}`, and `\label{lem:Zboundary}` (`theory.tex:534`,
   `616`, `1245`, `1268`).

## Main declarations
- `Papers.arxiv_2210_05124.erratum1AFiltration`,
  `Papers.arxiv_2210_05124.erratum1A_counterexample`.
- `Papers.arxiv_2210_05124.erratum1BFiltration`,
  `Papers.arxiv_2210_05124.erratum1BPrec₀`,
  `Papers.arxiv_2210_05124.erratum1BPrec₁`,
  `Papers.arxiv_2210_05124.erratum1B_counterexample`.

## Source correspondence
- `theory.tex` (`arXiv:2210.05124v2`):
  `\label{lem:stratum}` (lines 529–546), `\label{lem:frontier}` (lines 613–621), and
  `\label{lem:Zboundary}` (lines 1236–1288).

## Formalization notes
See `Papers/arxiv_2210_05124/README.md` (`## Formalization Notes`, Section 1: 1A and 1B).
-/

public section

namespace Papers.arxiv_2210_05124

open Function Module Set Topology
open scoped ContDiff Manifold RealInnerProductSpace Topology

private lemma fin7_cases (u : Fin 7) :
    u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 := by omega

/-! ### 1. Refinement 1A: Necessity of `ℓ = 0` -/

section RefinementOneA

/-- Smooth filtration on `(witnessComplex, Circle)`: `{0} ↦ 0`, `{1} ↦ 0`, `{0, 1} ↦ 2 + z.re`. -/
def erratum1AFiltration (σ : Finset (Fin 2)) (z : Circle) : ℝ :=
  if σ = {0, 1} then 2 + (z : ℂ).re else 0

/-- Unfolding definition of `erratum1AFiltration`. -/
theorem erratum1AFiltration_def (σ : Finset (Fin 2)) (z : Circle) :
    erratum1AFiltration σ z = if σ = {0, 1} then 2 + (z : ℂ).re else 0 := by rfl

@[simp] theorem erratum1AFiltration_zero (z : Circle) :
    erratum1AFiltration {0} z = 0 := by rw [erratum1AFiltration_def, ite_eq_right (by decide)]

@[simp] theorem erratum1AFiltration_one (z : Circle) :
    erratum1AFiltration {1} z = 0 := by rw [erratum1AFiltration_def, ite_eq_right (by decide)]

@[simp] theorem erratum1AFiltration_zero_one (z : Circle) :
    erratum1AFiltration {0, 1} z = 2 + (z : ℂ).re := by
  rw [erratum1AFiltration_def, ite_eq_left rfl]

/-- **Refinement 1A counterexample (`\label{lem:stratum}`, `theory.tex:529-546`):**
`erratum1AFiltration` on `(witnessComplex, Circle)` satisfies smoothness, face monotonicity,
`0 ∈ perturbationCone 3`, and the `ℓ ∈ {1, ..., n}` manifold hypothesis on
`reducedIntersections`, yet `diffSkeleton (genericSkeleton witnessIdx₀ erratum1AFiltration 0 1) 0`
equals `Set.univ` and is not a `0`-dimensional embedded submanifold of `Circle`. -/
theorem erratum1A_counterexample :
    IsSmoothFiltration (𝓡 1) witnessComplex erratum1AFiltration ∧
    (∀ z : Circle, witnessComplex.IsFaceMonotone (fun σ ↦ erratum1AFiltration σ z)) ∧
    (0 : Fin 3 → ℝ) ∈ perturbationCone 3 ∧
    (∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ 1 →
      ∀ S ∈ reducedIntersections witnessIdx₀ erratum1AFiltration 0 (1 - ℓ),
        S = ∅ ∨ Manifold.IsEmbeddedSubmanifold (𝓡 1) ∞ ℓ S) ∧
    diffSkeleton (genericSkeleton witnessIdx₀ erratum1AFiltration 0 1) 0 = Set.univ ∧
    ¬ Manifold.IsEmbeddedSubmanifold (𝓡 1) ∞ 0
      (diffSkeleton (genericSkeleton witnessIdx₀ erratum1AFiltration 0 1) 0) := by
  have hsmooth : IsSmoothFiltration (𝓡 1) witnessComplex erratum1AFiltration := by
    intro σ hσ
    rw [witnessComplex_def, PreAbstractSimplicialComplex.mem_simplex] at hσ
    have hcases : ∀ s : Finset (Fin 2), s.Nonempty → s ⊆ ({0, 1} : Finset (Fin 2)) →
        s = {0} ∨ s = {1} ∨ s = {0, 1} := by decide
    rcases hcases σ hσ.1 hσ.2 with rfl | rfl | rfl
    · simp only [erratum1AFiltration_zero]; exact contMDiff_const
    · simp only [erratum1AFiltration_one]; exact contMDiff_const
    · simp only [erratum1AFiltration_zero_one]
      simpa only [Complex.reCLM_apply] using contMDiff_circle_const_add_clm 2 Complex.reCLM
  have hmono : ∀ z : Circle, witnessComplex.IsFaceMonotone (fun σ ↦ erratum1AFiltration σ z) := by
    intro z
    rw [PreAbstractSimplicialComplex.isFaceMonotone_iff]
    intro σ τ hσ hτ hτσ
    rw [witnessComplex_def, PreAbstractSimplicialComplex.mem_simplex] at hσ
    have hnonneg : 0 ≤ 2 + (z : ℂ).re := by linarith [(abs_le.1 (circle_abs_re_le_one z)).1]
    have hcases : ∀ s t : Finset (Fin 2), s.Nonempty → s ⊆ ({0, 1} : Finset (Fin 2)) →
        t.Nonempty → t ⊆ s → (s = {0} ∧ t = {0}) ∨ (s = {1} ∧ t = {1}) ∨
          (s = {0, 1} ∧ (t = {0} ∨ t = {1} ∨ t = {0, 1})) := by decide
    rcases hcases σ τ hσ.1 hσ.2 hτ hτσ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩
    all_goals simp [hnonneg]
  have hcond : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ 1 →
      ∀ S ∈ reducedIntersections witnessIdx₀ erratum1AFiltration 0 (1 - ℓ),
        S = ∅ ∨ Manifold.IsEmbeddedSubmanifold (𝓡 1) ∞ ℓ S := by
    intro ℓ h1 hle S hS
    have hℓ1 : ℓ = 1 := by omega
    subst hℓ1
    rw [Nat.sub_self] at hS
    simp only [mem_reducedIntersections_iff] at hS
    rcases hS with ⟨_, _, _, rfl⟩
    right
    rw [Set.iInter_of_empty]
    simpa only [finrank_euclideanSpace_fin] using Manifold.isEmbeddedSubmanifold_univ (𝓡 1) ∞
  have hdiff : diffSkeleton (genericSkeleton witnessIdx₀ erratum1AFiltration 0 1) 0 = Set.univ := by
    rw [diffSkeleton_zero, genericSkeleton_of_lt _ _ _ (Fin.lt_def.2 (by norm_num : (0 : ℕ) < 1))]
    refine Set.eq_univ_iff_forall.2 fun z ↦ mem_iUnion.2 ⟨0, mem_iUnion.2 ⟨le_rfl,
      mem_iUnion.2 ⟨Set.univ, mem_iUnion.2 ⟨⟨fun _ ↦ 1, fun _ ↦ 0,
        ⟨fun a b hab ↦ False.elim (by
          have ha := a.2; have hb := b.2; change a.1 < b.1 at hab; omega),
          fun _ ↦ by exact (by decide : (0 : Fin 3) < 1)⟩,
        by ext w; simp [mem_perturbedCoincidenceLocus_iff]⟩,
      Set.mem_univ z⟩⟩⟩⟩
  refine ⟨hsmooth, hmono, fun _ _ _ ↦ le_rfl, hcond, hdiff, fun hsub ↦ ?_⟩
  rw [hdiff] at hsub
  have hfin0 := hsub.finrank_submanifoldTangentSubspace (by simp) (Set.mem_univ (1 : Circle))
  rw [Manifold.submanifoldTangentSubspace_of_isOpen isOpen_univ (Set.mem_univ (1 : Circle)),
    finrank_top] at hfin0
  change Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 0 at hfin0
  rw [finrank_euclideanSpace_fin] at hfin0
  omega

end RefinementOneA

/-! ### 2. Refinement 1B: Necessity of `m > n` Emptiness -/

section RefinementOneB

/-- Smooth filtration on `(simplex2Complex, Circle)`:
`{0} ↦ 0`, `{1} ↦ z.im`, `{2} ↦ 2 * z.im + (1 - z.re)`, higher faces `↦ 10, 11, 12, 13`. -/
def erratum1BFiltration (σ : Finset (Fin 3)) (z : Circle) : ℝ :=
  if σ = {0} then 0 else if σ = {1} then (z : ℂ).im
  else if σ = {2} then 2 * (z : ℂ).im + (1 - (z : ℂ).re)
  else if σ = {0, 1} then 10 else if σ = {0, 2} then 11
  else if σ = {1, 2} then 12 else if σ = {0, 1, 2} then 13 else 0

theorem erratum1BFiltration_def (σ : Finset (Fin 3)) (z : Circle) :
    erratum1BFiltration σ z =
      if σ = {0} then 0 else if σ = {1} then (z : ℂ).im
      else if σ = {2} then 2 * (z : ℂ).im + (1 - (z : ℂ).re)
      else if σ = {0, 1} then 10 else if σ = {0, 2} then 11
      else if σ = {1, 2} then 12 else if σ = {0, 1, 2} then 13 else 0 := by rfl

@[simp] theorem erratum1B_0 (z : Circle) : erratum1BFiltration {0} z = 0 := by
  rw [erratum1BFiltration_def, ite_eq_left rfl]
@[simp] theorem erratum1B_1 (z : Circle) : erratum1BFiltration {1} z = (z : ℂ).im := by
  rw [erratum1BFiltration_def, ite_eq_right (by decide), ite_eq_left rfl]
@[simp] theorem erratum1B_2 (z : Circle) :
    erratum1BFiltration {2} z = 2 * (z : ℂ).im + (1 - (z : ℂ).re) := by
  rw [erratum1BFiltration_def, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
@[simp] theorem erratum1B_01 (z : Circle) : erratum1BFiltration {0, 1} z = 10 := by
  rw [erratum1BFiltration_def, ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_left rfl]
@[simp] theorem erratum1B_02 (z : Circle) : erratum1BFiltration {0, 2} z = 11 := by
  rw [erratum1BFiltration_def, ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
@[simp] theorem erratum1B_12 (z : Circle) : erratum1BFiltration {1, 2} z = 12 := by
  rw [erratum1BFiltration_def, ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
@[simp] theorem erratum1B_012 (z : Circle) : erratum1BFiltration {0, 1, 2} z = 13 := by
  rw [erratum1BFiltration_def, ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_left rfl]

private lemma erratum1B_val (k : Fin 7) (z : Circle) :
    perturbedFiltration simplex2Idx₀ erratum1BFiltration 0 (simplex2Idx₀.symm k).1 z =
      if k = 0 then 0 else if k = 1 then (z : ℂ).im
      else if k = 2 then 2 * (z : ℂ).im + (1 - (z : ℂ).re)
      else if k = 3 then 10 else if k = 4 then 11 else if k = 5 then 12 else 13 := by
  rw [perturbedFiltration_symm_apply]
  rcases fin7_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private def erratum1BSet10 : Set Circle := {z : Circle | (z : ℂ).im = 0}
private def erratum1BSet20 : Set Circle := {z : Circle | 1 + (2 * (z : ℂ).im - (z : ℂ).re) = 0}
private def erratum1BSet21 : Set Circle := {z : Circle | 1 + ((z : ℂ).im - (z : ℂ).re) = 0}

private lemma erratum1BSet10_sub : Manifold.IsEmbeddedSubmanifold (𝓡 1) ∞ 0 erratum1BSet10 := by
  have hpre : (fun z : Circle ↦ 0 + Complex.imCLM (z : ℂ)) ⁻¹' {0} = erratum1BSet10 := by
    ext z; simp [erratum1BSet10]
  have hs := contMDiff_circle_const_add_clm 0 Complex.imCLM
  have hreg := isRegularValue_circle_const_add_clm 0 Complex.imCLM 0 fun z hz ↦ by
    simp only [zero_add, Complex.imCLM_apply, Complex.I_mul_im] at hz ⊢
    intro hre
    have hsq := circle_re_im_sq z
    rw [hre, hz] at hsq
    norm_num at hsq
  have hsub := Manifold.isEmbeddedSubmanifold_preimage_regularValue (by simp : (1 : ℕ∞ω) ≤ ∞)
    hs BoundarylessManifold.isInteriorPoint hreg
    (by simp : Module.finrank ℝ ℝ ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)))
  rwa [hpre, finrank_euclideanSpace_fin, Module.finrank_self] at hsub

private lemma erratum1BSet20_sub : Manifold.IsEmbeddedSubmanifold (𝓡 1) ∞ 0 erratum1BSet20 := by
  let L : ℂ →L[ℝ] ℝ := (2 : ℝ) • Complex.imCLM - Complex.reCLM
  have hpre : (fun z : Circle ↦ 1 + L (z : ℂ)) ⁻¹' {0} = erratum1BSet20 := by
    ext z; simp [erratum1BSet20, L]
  have hs := contMDiff_circle_const_add_clm 1 L
  have hreg := isRegularValue_circle_const_add_clm 1 L 0 fun z hz ↦ by
    simp only [L, sub_apply, smul_apply, smul_eq_mul,
      Complex.imCLM_apply, Complex.reCLM_apply, Complex.I_mul_im, Complex.I_mul_re] at hz ⊢
    intro h0
    have hsq := circle_re_im_sq z
    nlinarith
  have hsub := Manifold.isEmbeddedSubmanifold_preimage_regularValue (by simp : (1 : ℕ∞ω) ≤ ∞)
    hs BoundarylessManifold.isInteriorPoint hreg
    (by simp : Module.finrank ℝ ℝ ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)))
  rwa [hpre, finrank_euclideanSpace_fin, Module.finrank_self] at hsub

private lemma erratum1BSet21_sub : Manifold.IsEmbeddedSubmanifold (𝓡 1) ∞ 0 erratum1BSet21 := by
  let L : ℂ →L[ℝ] ℝ := Complex.imCLM - Complex.reCLM
  have hpre : (fun z : Circle ↦ 1 + L (z : ℂ)) ⁻¹' {0} = erratum1BSet21 := by
    ext z; simp [erratum1BSet21, L]
  have hs := contMDiff_circle_const_add_clm 1 L
  have hreg := isRegularValue_circle_const_add_clm 1 L 0 fun z hz ↦ by
    simp only [L, sub_apply, Complex.imCLM_apply, Complex.reCLM_apply,
      Complex.I_mul_im, Complex.I_mul_re] at hz ⊢
    intro h0
    have hsq := circle_re_im_sq z
    nlinarith
  have hsub := Manifold.isEmbeddedSubmanifold_preimage_regularValue (by simp : (1 : ℕ∞ω) ≤ ∞)
    hs BoundarylessManifold.isInteriorPoint hreg
    (by simp : Module.finrank ℝ ℝ ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)))
  rwa [hpre, finrank_euclideanSpace_fin, Module.finrank_self] at hsub

private lemma erratum1B_locus_cases (i j : Fin 7) (hij : i ≠ j) :
    perturbedCoincidenceLocus simplex2Idx₀ erratum1BFiltration 0 i j = ∅ ∨
    perturbedCoincidenceLocus simplex2Idx₀ erratum1BFiltration 0 i j = erratum1BSet10 ∨
    perturbedCoincidenceLocus simplex2Idx₀ erratum1BFiltration 0 i j = erratum1BSet20 ∨
    perturbedCoincidenceLocus simplex2Idx₀ erratum1BFiltration 0 i j = erratum1BSet21 := by
  by_cases hi : i.1 < 3 <;> by_cases hj : j.1 < 3
  · have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by
      rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by
      rcases fin7_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hi_cases with rfl | rfl | rfl <;> rcases hj_cases with rfl | rfl | rfl
    · exact (hij rfl).elim
    · refine Or.inr (Or.inl (Set.ext fun z ↦ ?_))
      simp only [mem_perturbedCoincidenceLocus_iff, erratum1B_val, Fin.reduceEq, ↓reduceIte,
        erratum1BSet10, mem_ofPred_eq]
      exact eq_comm
    · refine Or.inr (Or.inr (Or.inl (Set.ext fun z ↦ ?_)))
      simp only [mem_perturbedCoincidenceLocus_iff, erratum1B_val, Fin.reduceEq, ↓reduceIte,
        erratum1BSet20, mem_ofPred_eq]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    · refine Or.inr (Or.inl (Set.ext fun z ↦ ?_))
      simp only [mem_perturbedCoincidenceLocus_iff, erratum1B_val, Fin.reduceEq, ↓reduceIte,
        erratum1BSet10, mem_ofPred_eq]
    · exact (hij rfl).elim
    · refine Or.inr (Or.inr (Or.inr (Set.ext fun z ↦ ?_)))
      simp only [mem_perturbedCoincidenceLocus_iff, erratum1B_val, Fin.reduceEq, ↓reduceIte,
        erratum1BSet21, mem_ofPred_eq]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    · refine Or.inr (Or.inr (Or.inl (Set.ext fun z ↦ ?_)))
      simp only [mem_perturbedCoincidenceLocus_iff, erratum1B_val, Fin.reduceEq, ↓reduceIte,
        erratum1BSet20, mem_ofPred_eq]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    · refine Or.inr (Or.inr (Or.inr (Set.ext fun z ↦ ?_)))
      simp only [mem_perturbedCoincidenceLocus_iff, erratum1B_val, Fin.reduceEq, ↓reduceIte,
        erratum1BSet21, mem_ofPred_eq]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    · exact (hij rfl).elim
  all_goals
    refine Or.inl (Set.eq_empty_iff_forall_notMem.2 fun z hz ↦ ?_)
    rw [mem_perturbedCoincidenceLocus_iff, erratum1B_val, erratum1B_val] at hz
    have him := abs_le.1 (circle_abs_im_le_one z)
    have hre := abs_le.1 (circle_abs_re_le_one z)
    rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases fin7_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact hij rfl | omega | (simp only [Fin.reduceEq, ↓reduceIte] at hz; linarith)

private lemma erratum1B_one_eq_inter {S₁ S₂ : Set Circle}
    (h₁ : S₁ = erratum1BSet10 ∨ S₁ = erratum1BSet20 ∨ S₁ = erratum1BSet21)
    (h₂ : S₂ = erratum1BSet10 ∨ S₂ = erratum1BSet20 ∨ S₂ = erratum1BSet21)
    (hne : S₁ ≠ S₂) : S₁ ∩ S₂ = {(1 : Circle)} := by
  ext z
  have hz1 : z ∈ erratum1BSet10 → z ∈ erratum1BSet20 → z = 1 := fun h1 h2 ↦ by
    simp only [erratum1BSet10, erratum1BSet20, mem_ofPred_eq] at h1 h2
    exact Subtype.ext (Complex.ext (by simp; linarith) (by simp; linarith))
  have hz2 : z ∈ erratum1BSet10 → z ∈ erratum1BSet21 → z = 1 := fun h1 h2 ↦ by
    simp only [erratum1BSet10, erratum1BSet21, mem_ofPred_eq] at h1 h2
    exact Subtype.ext (Complex.ext (by simp; linarith) (by simp; linarith))
  have hz3 : z ∈ erratum1BSet20 → z ∈ erratum1BSet21 → z = 1 := fun h1 h2 ↦ by
    simp only [erratum1BSet20, erratum1BSet21, mem_ofPred_eq] at h1 h2
    exact Subtype.ext (Complex.ext (by simp; linarith) (by simp; linarith))
  rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl
  all_goals try exact (hne rfl).elim
  · exact ⟨fun ⟨a, b⟩ ↦ hz1 a b, fun h ↦ by subst h; simp [erratum1BSet10, erratum1BSet20]⟩
  · exact ⟨fun ⟨a, b⟩ ↦ hz2 a b, fun h ↦ by subst h; simp [erratum1BSet10, erratum1BSet21]⟩
  · exact ⟨fun ⟨a, b⟩ ↦ hz1 b a, fun h ↦ by subst h; simp [erratum1BSet10, erratum1BSet20]⟩
  · exact ⟨fun ⟨a, b⟩ ↦ hz3 a b, fun h ↦ by subst h; simp [erratum1BSet20, erratum1BSet21]⟩
  · exact ⟨fun ⟨a, b⟩ ↦ hz2 b a, fun h ↦ by subst h; simp [erratum1BSet10, erratum1BSet21]⟩
  · exact ⟨fun ⟨a, b⟩ ↦ hz3 b a, fun h ↦ by subst h; simp [erratum1BSet20, erratum1BSet21]⟩

private lemma erratum1B_iInter_cases {m : ℕ} (i j : Fin m → Fin 7) :
    (⋂ r, perturbedCoincidenceLocus simplex2Idx₀ erratum1BFiltration 0 (i r) (j r)) = ∅ ∨
    (∀ r, i r = j r) ∨
    (∃ S, (S = erratum1BSet10 ∨ S = erratum1BSet20 ∨ S = erratum1BSet21) ∧
      (⋂ r, perturbedCoincidenceLocus simplex2Idx₀ erratum1BFiltration 0 (i r) (j r)) = S ∧
      ∀ r, i r ≠ j r →
        perturbedCoincidenceLocus simplex2Idx₀ erratum1BFiltration 0 (i r) (j r) = S) ∨
    ((⋂ r, perturbedCoincidenceLocus simplex2Idx₀ erratum1BFiltration 0 (i r) (j r)) =
        {(1 : Circle)} ∧
      ∃ r₀, i r₀ ≠ j r₀ ∧
        Manifold.IsEmbeddedSubmanifold (𝓡 1) ∞ 0
          (perturbedCoincidenceLocus simplex2Idx₀ erratum1BFiltration 0 (i r₀) (j r₀))) := by
  by_cases hempty : ∃ r,
      perturbedCoincidenceLocus simplex2Idx₀ erratum1BFiltration 0 (i r) (j r) = ∅
  · rcases hempty with ⟨r, hr⟩
    exact Or.inl (Set.eq_empty_of_subset_empty ((Set.iInter_subset _ r).trans_eq hr))
  · push Not at hempty
    by_cases hall : ∀ r, i r = j r
    · exact Or.inr (Or.inl hall)
    · push Not at hall
      rcases hall with ⟨r₀, hr₀⟩
      have h0 :
          perturbedCoincidenceLocus simplex2Idx₀ erratum1BFiltration 0 (i r₀) (j r₀) =
            erratum1BSet10 ∨
          perturbedCoincidenceLocus simplex2Idx₀ erratum1BFiltration 0 (i r₀) (j r₀) =
            erratum1BSet20 ∨
          perturbedCoincidenceLocus simplex2Idx₀ erratum1BFiltration 0 (i r₀) (j r₀) =
            erratum1BSet21 :=
        (erratum1B_locus_cases (i r₀) (j r₀) hr₀).resolve_left (hempty r₀).ne_empty
      by_cases hsame : ∀ r, i r ≠ j r →
          perturbedCoincidenceLocus simplex2Idx₀ erratum1BFiltration 0 (i r) (j r) =
            perturbedCoincidenceLocus simplex2Idx₀ erratum1BFiltration 0 (i r₀) (j r₀)
      · refine Or.inr (Or.inr (Or.inl ⟨_, h0, Set.Subset.antisymm (Set.iInter_subset _ r₀)
          fun z hz ↦ Set.mem_iInter.2 fun r ↦ ?_, hsame⟩))
        by_cases hr : i r = j r
        · rw [hr, perturbedCoincidenceLocus_self]; trivial
        · rw [hsame r hr]; exact hz
      · push Not at hsame
        rcases hsame with ⟨r₁, hr₁, hne⟩
        have h1 :
            perturbedCoincidenceLocus simplex2Idx₀ erratum1BFiltration 0 (i r₁) (j r₁) =
              erratum1BSet10 ∨
            perturbedCoincidenceLocus simplex2Idx₀ erratum1BFiltration 0 (i r₁) (j r₁) =
              erratum1BSet20 ∨
            perturbedCoincidenceLocus simplex2Idx₀ erratum1BFiltration 0 (i r₁) (j r₁) =
              erratum1BSet21 :=
          (erratum1B_locus_cases (i r₁) (j r₁) hr₁).resolve_left (hempty r₁).ne_empty
        have hinter := erratum1B_one_eq_inter h1 h0 hne
        have heq_one :
            (⋂ r, perturbedCoincidenceLocus simplex2Idx₀ erratum1BFiltration 0 (i r) (j r)) =
              {(1 : Circle)} := by
          refine Set.Subset.antisymm (Set.Subset.trans (Set.subset_inter (Set.iInter_subset _ r₁)
            (Set.iInter_subset _ r₀)) hinter.le) ?_
          intro z hz
          rw [mem_singleton_iff] at hz
          subst hz
          refine Set.mem_iInter.2 fun r ↦ ?_
          by_cases hr : i r = j r
          · rw [hr, perturbedCoincidenceLocus_self]; trivial
          · rcases (erratum1B_locus_cases (i r) (j r) hr).resolve_left
                (hempty r).ne_empty with h | h | h
            all_goals rw [h]; simp [erratum1BSet10, erratum1BSet20, erratum1BSet21]
        have hsub0 : Manifold.IsEmbeddedSubmanifold (𝓡 1) ∞ 0
            (perturbedCoincidenceLocus simplex2Idx₀ erratum1BFiltration 0 (i r₀) (j r₀)) := by
          rcases h0 with h | h | h <;> rw [h]
          exacts [erratum1BSet10_sub, erratum1BSet20_sub, erratum1BSet21_sub]
        exact Or.inr (Or.inr (Or.inr ⟨heq_one, r₀, hr₀, hsub0⟩))

/-- Strict weak order on `Face simplex2Complex` induced by `erratum1BFiltration` at `-1 ∈ Circle`:
`{0} = {1} < {2} < {0, 1} < {0, 2} < {1, 2} < {0, 1, 2}`. -/
def erratum1BPrec₀ :
    TauCeti.SetLike.Face simplex2Complex → TauCeti.SetLike.Face simplex2Complex → Prop :=
  simplexOrder simplex2Complex (fun σ ↦ erratum1BFiltration σ (-1 : Circle))

/-- Strict order at `1 ∈ Circle`: `{0} = {1} = {2} < {0, 1} < {0, 2} < {1, 2} < {0, 1, 2}`. -/
def erratum1BPrec₁ :
    TauCeti.SetLike.Face simplex2Complex → TauCeti.SetLike.Face simplex2Complex → Prop :=
  simplexOrder simplex2Complex (fun σ ↦ erratum1BFiltration σ (1 : Circle))

/-- **Refinement 1B counterexample (`\label{lem:Zboundary}`, `theory.tex:534, 616, 1236-1288`):**
`erratum1BFiltration` on `(simplex2Complex, Circle)` satisfies smoothness, face monotonicity,
`0 ∈ perturbationCone 7`, all `ℓ ≤ 1` manifold conditions (`ℓ ∈ {0, 1}`), pairwise graph
transversality, arbitrary-intersection submanifold structure, and tangent-space intersection
identities, yet `reducedIntersections ... 2` is nonempty (`1 ∈ I_0(2,1) ∩ I_0(1,0)`) and the
boundary identity of `\label{lem:Zboundary}` fails at the strict weak order `erratum1BPrec₀`. -/
theorem erratum1B_counterexample :
    IsSmoothFiltration (𝓡 1) simplex2Complex erratum1BFiltration ∧
    (∀ z : Circle, simplex2Complex.IsFaceMonotone (fun σ ↦ erratum1BFiltration σ z)) ∧
    (0 : Fin 7 → ℝ) ∈ perturbationCone 7 ∧
    (∀ ℓ : ℕ, ℓ ≤ 1 → ∀ S ∈ reducedIntersections simplex2Idx₀ erratum1BFiltration 0 (1 - ℓ),
      Manifold.IsEmbeddedSubmanifold (𝓡 1) ∞ ℓ S) ∧
    (∀ i j : Fin 7, i ≠ j → IsTransverseSubmanifolds ((𝓡 1).prod 𝓘(ℝ))
      (perturbedSimplexGraph simplex2Idx₀ erratum1BFiltration 0 i)
      (perturbedSimplexGraph simplex2Idx₀ erratum1BFiltration 0 j)) ∧
    (∀ (m : ℕ) (i j : Fin m → Fin 7), ∃ d ≤ 1, Manifold.IsEmbeddedSubmanifold (𝓡 1) ∞ d
      (⋂ r, perturbedCoincidenceLocus simplex2Idx₀ erratum1BFiltration 0 (i r) (j r))) ∧
    (∀ (m : ℕ) (i j : Fin m → Fin 7) (p : Circle),
      p ∈ (⋂ r, perturbedCoincidenceLocus simplex2Idx₀ erratum1BFiltration 0 (i r) (j r)) →
      Manifold.submanifoldTangentSubspace (𝓡 1)
        (⋂ r, perturbedCoincidenceLocus simplex2Idx₀ erratum1BFiltration 0 (i r) (j r)) p =
        ⨅ r, Manifold.submanifoldTangentSubspace (𝓡 1)
          (perturbedCoincidenceLocus simplex2Idx₀ erratum1BFiltration 0 (i r) (j r)) p) ∧
    (∃ S ∈ reducedIntersections simplex2Idx₀ erratum1BFiltration 0 2, S.Nonempty) ∧
    IsStrictWeakOrder (TauCeti.SetLike.Face simplex2Complex) erratum1BPrec₀ ∧
    erratum1BPrec₁ ∈ boundaryOrders simplex2Complex erratum1BPrec₀ ∧
    (1 : Circle) ∈ (⋃ prec ∈ boundaryOrders simplex2Complex erratum1BPrec₀,
      orderLocus simplex2Idx₀ erratum1BFiltration 0 prec) ∧
    closure (orderLocus simplex2Idx₀ erratum1BFiltration 0 erratum1BPrec₀) \
      orderLocus simplex2Idx₀ erratum1BFiltration 0 erratum1BPrec₀ = ∅ := by
  have hsmooth : IsSmoothFiltration (𝓡 1) simplex2Complex erratum1BFiltration := by
    intro σ hσ
    rw [simplex2Complex_def, PreAbstractSimplicialComplex.mem_simplex] at hσ
    have hcases : ∀ s : Finset (Fin 3), s.Nonempty → s ⊆ ({0, 1, 2} : Finset (Fin 3)) →
        s = {0} ∨ s = {1} ∨ s = {2} ∨ s = {0, 1} ∨ s = {0, 2} ∨ s = {1, 2} ∨
          s = {0, 1, 2} := by decide
    rcases hcases σ hσ.1 hσ.2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [erratum1B_0]; exact contMDiff_const
    · simp only [erratum1B_1]
      simpa only [zero_add, Complex.imCLM_apply] using
        contMDiff_circle_const_add_clm 0 Complex.imCLM
    · simp only [erratum1B_2]
      let L : ℂ →L[ℝ] ℝ := (2 : ℝ) • Complex.imCLM - Complex.reCLM
      have heq : (fun z : Circle ↦ 2 * (z : ℂ).im + (1 - (z : ℂ).re)) =
          fun z : Circle ↦ 1 + L (z : ℂ) := funext fun z ↦ by
        simp only [L, sub_apply, smul_apply, smul_eq_mul,
          Complex.imCLM_apply, Complex.reCLM_apply]; ring
      rw [heq]; exact contMDiff_circle_const_add_clm 1 L
    all_goals
      simp only [erratum1B_01, erratum1B_02, erratum1B_12, erratum1B_012]
      exact contMDiff_const
  have hfa_s : ∀ k : Fin 7, ContMDiff (𝓡 1) 𝓘(ℝ) ∞
      (fun p ↦ perturbedFiltration simplex2Idx₀ erratum1BFiltration 0 (simplex2Idx₀.symm k).1 p) :=
    fun k ↦ isSmoothFiltration_perturbedFiltration simplex2Idx₀ hsmooth 0 _ (simplex2Idx₀.symm k).2
  have hmono : ∀ z : Circle, simplex2Complex.IsFaceMonotone (fun σ ↦ erratum1BFiltration σ z) := by
    intro z
    rw [PreAbstractSimplicialComplex.isFaceMonotone_iff]
    intro σ τ hσ hτ hτσ
    rw [simplex2Complex_def, PreAbstractSimplicialComplex.mem_simplex] at hσ
    have hb1 := abs_le.1 (circle_abs_im_le_one z)
    have hb2 := abs_le.1 (circle_abs_re_le_one z)
    have hcases : ∀ s t : Finset (Fin 3), s.Nonempty → s ⊆ ({0, 1, 2} : Finset (Fin 3)) →
        t.Nonempty → t ⊆ s →
        s = t ∨
        (s = {0, 1} ∧ (t = {0} ∨ t = {1})) ∨
        (s = {0, 2} ∧ (t = {0} ∨ t = {2})) ∨
        (s = {1, 2} ∧ (t = {1} ∨ t = {2})) ∨
        (s = {0, 1, 2} ∧
          (t = {0} ∨ t = {1} ∨ t = {2} ∨ t = {0, 1} ∨ t = {0, 2} ∨ t = {1, 2})) := by decide
    rcases hcases σ τ hσ.1 hσ.2 hτ hτσ with rfl | hrest
    · exact le_rfl
    · rcases hrest with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ |
        ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl | rfl | rfl | rfl⟩
      all_goals
        simp only [erratum1B_0, erratum1B_1, erratum1B_2, erratum1B_01, erratum1B_02,
          erratum1B_12, erratum1B_012]
        linarith [hb1.1, hb1.2, hb2.1, hb2.2]
  have hsub_all : ∀ (m : ℕ) (i j : Fin m → Fin 7),
      ∃ d ≤ 1, Manifold.IsEmbeddedSubmanifold (𝓡 1) ∞ d
        (⋂ r, perturbedCoincidenceLocus simplex2Idx₀ erratum1BFiltration 0 (i r) (j r)) := by
    intro m i j
    rcases erratum1B_iInter_cases i j with heq | hall | ⟨S, hS0, heq, _⟩ | ⟨heq, _, _, _⟩
    · exact ⟨0, by simp, heq ▸ Manifold.isEmbeddedSubmanifold_empty (𝓡 1) ∞ (by simp)⟩
    · rw [Set.iInter_eq_univ.2 fun r ↦ by rw [hall r, perturbedCoincidenceLocus_self]]
      exact ⟨1, le_rfl, by
        simpa only [finrank_euclideanSpace_fin] using Manifold.isEmbeddedSubmanifold_univ (𝓡 1) ∞⟩
    · rw [heq]; refine ⟨0, by simp, ?_⟩
      rcases hS0 with rfl | rfl | rfl
      exacts [erratum1BSet10_sub, erratum1BSet20_sub, erratum1BSet21_sub]
    · rw [heq]; exact ⟨0, by simp, Manifold.isEmbeddedSubmanifold_singleton (1 : Circle)⟩
  have hcond_le : ∀ ℓ : ℕ, ℓ ≤ 1 →
      ∀ S ∈ reducedIntersections simplex2Idx₀ erratum1BFiltration 0 (1 - ℓ),
        Manifold.IsEmbeddedSubmanifold (𝓡 1) ∞ ℓ S := by
    intro ℓ hle S hS
    rcases Nat.eq_zero_or_pos ℓ with rfl | hpos
    · rcases hS with ⟨i, j, hred, rfl⟩
      rcases erratum1B_iInter_cases i j with heq | hall | ⟨S', hS0, heq, _⟩ | ⟨heq, _, _, _⟩
      · exact heq ▸ Manifold.isEmbeddedSubmanifold_empty (𝓡 1) ∞ (by simp)
      · exact absurd (hall 0) (hred.2 0).ne'
      · rw [heq]
        rcases hS0 with rfl | rfl | rfl
        exacts [erratum1BSet10_sub, erratum1BSet20_sub, erratum1BSet21_sub]
      · rw [heq]; exact Manifold.isEmbeddedSubmanifold_singleton (1 : Circle)
    · have hℓ1 : ℓ = 1 := by omega
      subst hℓ1
      simp only [mem_reducedIntersections_iff] at hS
      rcases hS with ⟨_, _, _, rfl⟩
      rw [Set.iInter_eq_univ.2 fun r ↦ absurd r.2 (by simp)]
      simpa only [finrank_euclideanSpace_fin] using Manifold.isEmbeddedSubmanifold_univ (𝓡 1) ∞
  have htr : ∀ i j : Fin 7, i ≠ j → IsTransverseSubmanifolds ((𝓡 1).prod 𝓘(ℝ))
      (perturbedSimplexGraph simplex2Idx₀ erratum1BFiltration 0 i)
      (perturbedSimplexGraph simplex2Idx₀ erratum1BFiltration 0 j) := by
    intro i j hij
    rw [perturbedSimplexGraph_def, perturbedSimplexGraph_def,
      isTransverseSubmanifolds_functionGraph_iff (hfa_s i) (hfa_s j)]
    have hfun : (fun p : Circle ↦
        perturbedFiltration simplex2Idx₀ erratum1BFiltration 0 (simplex2Idx₀.symm i).1 p -
        perturbedFiltration simplex2Idx₀ erratum1BFiltration 0 (simplex2Idx₀.symm j).1 p) =
        fun z : Circle ↦
          (if i = 0 then (0 : ℝ) else if i = 1 then (z : ℂ).im
            else if i = 2 then 2 * (z : ℂ).im + (1 - (z : ℂ).re)
            else if i = 3 then 10 else if i = 4 then 11 else if i = 5 then 12 else 13) -
          (if j = 0 then (0 : ℝ) else if j = 1 then (z : ℂ).im
            else if j = 2 then 2 * (z : ℂ).im + (1 - (z : ℂ).re)
            else if j = 3 then 10 else if j = 4 then 11 else if j = 5 then 12 else 13) :=
      funext fun z ↦ by rw [erratum1B_val, erratum1B_val]
    rw [hfun]
    have hreg_pos (c : ℝ) (L : ℂ →L[ℝ] ℝ)
        (h : ∀ z : Circle, c + L (z : ℂ) = 0 → L (Complex.I * (z : ℂ)) ≠ 0) :
        TauCeti.IsRegularValue (𝓡 1) 𝓘(ℝ) (fun z : Circle ↦ c + L (z : ℂ)) 0 :=
      isRegularValue_circle_const_add_clm c L 0 h
    have h10 : ∀ z : Circle, 0 + Complex.imCLM (z : ℂ) = 0 →
        Complex.imCLM (Complex.I * (z : ℂ)) ≠ 0 := fun z hz h0 ↦ by
      simp only [zero_add, Complex.imCLM_apply, Complex.I_mul_im] at hz h0
      have hsq := circle_re_im_sq z; rw [hz, h0] at hsq; norm_num at hsq
    have h20 : ∀ z : Circle, 1 + ((2 : ℝ) • Complex.imCLM - Complex.reCLM) (z : ℂ) = 0 →
        ((2 : ℝ) • Complex.imCLM - Complex.reCLM) (Complex.I * (z : ℂ)) ≠ 0 := fun z hz h0 ↦ by
      simp only [sub_apply, smul_apply, smul_eq_mul,
        Complex.imCLM_apply, Complex.reCLM_apply, Complex.I_mul_im, Complex.I_mul_re] at hz h0
      have hsq := circle_re_im_sq z; nlinarith
    have h21 : ∀ z : Circle, 1 + (Complex.imCLM - Complex.reCLM) (z : ℂ) = 0 →
        (Complex.imCLM - Complex.reCLM) (Complex.I * (z : ℂ)) ≠ 0 := fun z hz h0 ↦ by
      simp only [sub_apply, Complex.imCLM_apply, Complex.reCLM_apply,
        Complex.I_mul_im, Complex.I_mul_re] at hz h0
      have hsq := circle_re_im_sq z; nlinarith
    have hr01 : TauCeti.IsRegularValue (𝓡 1) 𝓘(ℝ) (fun z : Circle ↦ (0 : ℝ) - (z : ℂ).im) 0 := by
      rw [show (fun z : Circle ↦ (0 : ℝ) - (z : ℂ).im) =
          fun z : Circle ↦ 0 + (-Complex.imCLM) (z : ℂ) from funext fun z ↦ by simp]
      exact hreg_pos 0 (-Complex.imCLM) fun z hz ↦ by
        simp only [neg_apply, Complex.imCLM_apply] at hz ⊢
        simpa using h10 z (by simpa using hz)
    have hr02 : TauCeti.IsRegularValue (𝓡 1) 𝓘(ℝ)
        (fun z : Circle ↦ (0 : ℝ) - (2 * (z : ℂ).im + (1 - (z : ℂ).re))) 0 := by
      let L := -((2 : ℝ) • Complex.imCLM - Complex.reCLM)
      rw [show (fun z : Circle ↦ (0 : ℝ) - (2 * (z : ℂ).im + (1 - (z : ℂ).re))) =
          fun z : Circle ↦ (-1) + L (z : ℂ) from funext fun z ↦ by simp [L]; ring]
      exact hreg_pos (-1) L fun z hz ↦ by
        simp only [L, neg_apply] at hz ⊢
        exact neg_ne_zero.2 (h20 z (by linarith))
    have hr10 : TauCeti.IsRegularValue (𝓡 1) 𝓘(ℝ) (fun z : Circle ↦ (z : ℂ).im - (0 : ℝ)) 0 := by
      rw [show (fun z : Circle ↦ (z : ℂ).im - (0 : ℝ)) =
          fun z : Circle ↦ 0 + Complex.imCLM (z : ℂ) from funext fun z ↦ by simp]
      exact hreg_pos 0 Complex.imCLM h10
    have hr12 : TauCeti.IsRegularValue (𝓡 1) 𝓘(ℝ)
        (fun z : Circle ↦ (z : ℂ).im - (2 * (z : ℂ).im + (1 - (z : ℂ).re))) 0 := by
      let L := -(Complex.imCLM - Complex.reCLM)
      rw [show (fun z : Circle ↦ (z : ℂ).im - (2 * (z : ℂ).im + (1 - (z : ℂ).re))) =
          fun z : Circle ↦ (-1) + L (z : ℂ) from funext fun z ↦ by simp [L]; ring]
      exact hreg_pos (-1) L fun z hz ↦ by
        simp only [L, neg_apply] at hz ⊢
        exact neg_ne_zero.2 (h21 z (by linarith))
    have hr20 : TauCeti.IsRegularValue (𝓡 1) 𝓘(ℝ)
        (fun z : Circle ↦ 2 * (z : ℂ).im + (1 - (z : ℂ).re) - (0 : ℝ)) 0 := by
      let L := (2 : ℝ) • Complex.imCLM - Complex.reCLM
      rw [show (fun z : Circle ↦ 2 * (z : ℂ).im + (1 - (z : ℂ).re) - (0 : ℝ)) =
          fun z : Circle ↦ 1 + L (z : ℂ) from funext fun z ↦ by simp [L]; ring]
      exact hreg_pos 1 L h20
    have hr21 : TauCeti.IsRegularValue (𝓡 1) 𝓘(ℝ)
        (fun z : Circle ↦ 2 * (z : ℂ).im + (1 - (z : ℂ).re) - (z : ℂ).im) 0 := by
      let L := Complex.imCLM - Complex.reCLM
      rw [show (fun z : Circle ↦ 2 * (z : ℂ).im + (1 - (z : ℂ).re) - (z : ℂ).im) =
          fun z : Circle ↦ 1 + L (z : ℂ) from funext fun z ↦ by simp [L]; ring]
      exact hreg_pos 1 L h21
    rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases fin7_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try exact (hij rfl).elim
    all_goals simp only [Fin.reduceEq, ↓reduceIte]
    all_goals first
      | exact hr01 | exact hr02 | exact hr10 | exact hr12 | exact hr20 | exact hr21
      | exact TauCeti.isRegularValue_of_notMem_range fun ⟨z, hz⟩ ↦ by
          dsimp only at hz
          have hi := abs_le.1 (circle_abs_im_le_one z)
          have hr := abs_le.1 (circle_abs_re_le_one z)
          linarith
  have htan : ∀ (m : ℕ) (i j : Fin m → Fin 7) (p : Circle),
      p ∈ (⋂ r, perturbedCoincidenceLocus simplex2Idx₀ erratum1BFiltration 0 (i r) (j r)) →
      Manifold.submanifoldTangentSubspace (𝓡 1)
        (⋂ r, perturbedCoincidenceLocus simplex2Idx₀ erratum1BFiltration 0 (i r) (j r)) p =
        ⨅ r, Manifold.submanifoldTangentSubspace (𝓡 1)
          (perturbedCoincidenceLocus simplex2Idx₀ erratum1BFiltration 0 (i r) (j r)) p := by
    intro m i j p hp
    rcases erratum1B_iInter_cases i j with heq | hall | ⟨S, hS0, heq, hsame⟩ |
        ⟨heq, r₀, _, hsub0⟩
    · rw [heq] at hp; exact hp.elim
    · have huniv : (⋂ r, perturbedCoincidenceLocus simplex2Idx₀ erratum1BFiltration 0
          (i r) (j r)) = Set.univ :=
        Set.iInter_eq_univ.2 fun r ↦ by rw [hall r, perturbedCoincidenceLocus_self]
      rw [huniv, Manifold.submanifoldTangentSubspace_of_isOpen isOpen_univ (Set.mem_univ p)]
      symm; rw [iInf_eq_top]; intro r
      rw [hall r, perturbedCoincidenceLocus_self,
        Manifold.submanifoldTangentSubspace_of_isOpen isOpen_univ (Set.mem_univ p)]
    · have hSsub : Manifold.IsEmbeddedSubmanifold (𝓡 1) ∞ 0 S := by
        rcases hS0 with rfl | rfl | rfl
        exacts [erratum1BSet10_sub, erratum1BSet20_sub, erratum1BSet21_sub]
      have hpS : p ∈ S := heq ▸ hp
      rw [heq, submanifoldTangentSubspace_eq_bot_of_dim_zero hSsub hpS]
      have ⟨r₀, hr₀⟩ : ∃ r₀, i r₀ ≠ j r₀ := by
        by_contra hnone; push Not at hnone
        have huniv : S = Set.univ := heq.symm.trans
          (Set.iInter_eq_univ.2 fun r ↦ by rw [hnone r, perturbedCoincidenceLocus_self])
        have hfin0 := hSsub.finrank_submanifoldTangentSubspace (by simp) hpS
        rw [huniv, Manifold.submanifoldTangentSubspace_of_isOpen isOpen_univ (Set.mem_univ p),
          finrank_top] at hfin0
        change Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 0 at hfin0
        rw [finrank_euclideanSpace_fin] at hfin0
        omega
      symm; rw [eq_bot_iff]; refine iInf_le_of_le r₀ ?_
      rw [hsame r₀ hr₀, submanifoldTangentSubspace_eq_bot_of_dim_zero hSsub hpS]
    · rw [heq] at hp ⊢
      rw [submanifoldTangentSubspace_eq_bot_of_dim_zero
        (Manifold.isEmbeddedSubmanifold_singleton (1 : Circle)) hp]
      symm; rw [eq_bot_iff]; refine iInf_le_of_le r₀ ?_
      rw [submanifoldTangentSubspace_eq_bot_of_dim_zero hsub0
        ((mem_iInter.1 (heq ▸ hp)) r₀)]
  have hnonempty2 : ∃ S ∈ reducedIntersections simplex2Idx₀ erratum1BFiltration 0 2,
      S.Nonempty := by
    refine ⟨⋂ r : Fin 2, perturbedCoincidenceLocus simplex2Idx₀ erratum1BFiltration 0
        (![2, 1] r) (![1, 0] r),
      ⟨![2, 1], ![1, 0], ⟨fun a b hab ↦ by
          fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | decide,
        fun r ↦ by fin_cases r <;> decide⟩, rfl⟩,
      1, mem_iInter.2 fun r ↦ ?_⟩
    fin_cases r <;> simp [mem_perturbedCoincidenceLocus_iff]
  have hprec0_strict : IsStrictWeakOrder (TauCeti.SetLike.Face simplex2Complex) erratum1BPrec₀ :=
    isStrictWeakOrder_simplexOrder simplex2Complex _
  have hmem_bdry : erratum1BPrec₁ ∈ boundaryOrders simplex2Complex erratum1BPrec₀ := by
    rw [mem_boundaryOrders_iff]
    refine ⟨(isStrictWeakOrder_simplexOrder simplex2Complex _).toIsStrictOrder, ?_, ?_, ?_⟩
    · intro σ τ _ h0
      simp only [erratum1BPrec₀, erratum1BPrec₁, simplexOrder_iff] at h0 ⊢
      have hsub1 : ∀ s t : Finset (Fin 3), s.Nonempty → s ⊆ ({0, 1, 2} : Finset (Fin 3)) →
          t.Nonempty → t ⊆ ({0, 1, 2} : Finset (Fin 3)) →
          erratum1BFiltration s (-1 : Circle) < erratum1BFiltration t (-1 : Circle) →
          erratum1BFiltration s (1 : Circle) < erratum1BFiltration t (1 : Circle) ∨
            (¬ erratum1BFiltration s (1 : Circle) < erratum1BFiltration t (1 : Circle) ∧
              ¬ erratum1BFiltration t (1 : Circle) < erratum1BFiltration s (1 : Circle)) := by
        intro s t hs hss ht htt hlt
        have hc : ∀ u : Finset (Fin 3), u.Nonempty → u ⊆ ({0, 1, 2} : Finset (Fin 3)) →
            u = {0} ∨ u = {1} ∨ u = {2} ∨ u = {0, 1} ∨ u = {0, 2} ∨ u = {1, 2} ∨
              u = {0, 1, 2} := by decide
        rcases hc s hs hss with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hc t ht htt with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [erratum1B_0, erratum1B_1, erratum1B_2, erratum1B_01, erratum1B_02,
            erratum1B_12, erratum1B_012, Circle.coe_one, Complex.one_re, Complex.one_im,
            Circle.coe_neg, Complex.neg_re, Complex.neg_im] at hlt ⊢ <;>
            norm_num at hlt <;> norm_num
      have hσ : σ.1.Nonempty ∧ σ.1 ⊆ ({0, 1, 2} : Finset (Fin 3)) := by
        simpa only [simplex2Complex_def, PreAbstractSimplicialComplex.mem_simplex] using σ.2
      have hτ : τ.1.Nonempty ∧ τ.1 ⊆ ({0, 1, 2} : Finset (Fin 3)) := by
        simpa only [simplex2Complex_def, PreAbstractSimplicialComplex.mem_simplex] using τ.2
      exact hsub1 σ.1 τ.1 hσ.1 hσ.2 hτ.1 hτ.2 h0
    · intro σ τ h1 h2
      simp only [erratum1BPrec₀, erratum1BPrec₁, simplexOrder_iff, not_lt] at h1 h2 ⊢
      have hsub2 : ∀ s t : Finset (Fin 3), s.Nonempty → s ⊆ ({0, 1, 2} : Finset (Fin 3)) →
          t.Nonempty → t ⊆ ({0, 1, 2} : Finset (Fin 3)) →
          erratum1BFiltration t (-1 : Circle) ≤ erratum1BFiltration s (-1 : Circle) →
          erratum1BFiltration s (-1 : Circle) ≤ erratum1BFiltration t (-1 : Circle) →
          erratum1BFiltration t (1 : Circle) ≤ erratum1BFiltration s (1 : Circle) ∧
            erratum1BFiltration s (1 : Circle) ≤ erratum1BFiltration t (1 : Circle) := by
        intro s t hs hss ht htt hle1 hle2
        have hc : ∀ u : Finset (Fin 3), u.Nonempty → u ⊆ ({0, 1, 2} : Finset (Fin 3)) →
            u = {0} ∨ u = {1} ∨ u = {2} ∨ u = {0, 1} ∨ u = {0, 2} ∨ u = {1, 2} ∨
              u = {0, 1, 2} := by decide
        rcases hc s hs hss with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hc t ht htt with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [erratum1B_0, erratum1B_1, erratum1B_2, erratum1B_01, erratum1B_02,
            erratum1B_12, erratum1B_012, Circle.coe_one, Complex.one_re, Complex.one_im,
            Circle.coe_neg, Complex.neg_re, Complex.neg_im] at hle1 hle2 ⊢ <;>
            norm_num at hle1 <;> norm_num at hle2 <;> norm_num
      have hσ : σ.1.Nonempty ∧ σ.1 ⊆ ({0, 1, 2} : Finset (Fin 3)) := by
        simpa only [simplex2Complex_def, PreAbstractSimplicialComplex.mem_simplex] using σ.2
      have hτ : τ.1.Nonempty ∧ τ.1 ⊆ ({0, 1, 2} : Finset (Fin 3)) := by
        simpa only [simplex2Complex_def, PreAbstractSimplicialComplex.mem_simplex] using τ.2
      exact hsub2 σ.1 τ.1 hσ.1 hσ.2 hτ.1 hτ.2 h1 h2
    · intro hEq
      have h02 := congrFun (congrFun hEq (simplex2Idx₀.symm 0)) (simplex2Idx₀.symm 2)
      simp only [erratum1BPrec₀, erratum1BPrec₁, simplexOrder_iff, simplex2Idx₀_symm_zero,
        simplex2Idx₀_symm_two, erratum1B_0, erratum1B_2] at h02
      norm_num at h02
  have h1_mem_bdry : (1 : Circle) ∈ ⋃ prec ∈ boundaryOrders simplex2Complex erratum1BPrec₀,
      orderLocus simplex2Idx₀ erratum1BFiltration 0 prec :=
    mem_biUnion hmem_bdry <| by
      rw [mem_orderLocus_iff]
      ext σ τ
      simp only [erratum1BPrec₁, simplexOrder_iff, perturbedFiltration_face_apply, Pi.zero_apply,
        add_zero]
  have hlocus0 :
      orderLocus simplex2Idx₀ erratum1BFiltration 0 erratum1BPrec₀ = {(-1 : Circle)} := by
    ext z
    rw [mem_orderLocus_iff, mem_singleton_iff]
    refine ⟨fun hord ↦ ?_, fun hz ↦ ?_⟩
    · have h01 := congrFun (congrFun hord (simplex2Idx₀.symm 0)) (simplex2Idx₀.symm 1)
      have h10 := congrFun (congrFun hord (simplex2Idx₀.symm 1)) (simplex2Idx₀.symm 0)
      have h02 := congrFun (congrFun hord (simplex2Idx₀.symm 0)) (simplex2Idx₀.symm 2)
      simp only [erratum1BPrec₀, simplexOrder_iff, perturbedFiltration_zero,
        simplex2Idx₀_symm_zero, simplex2Idx₀_symm_one, simplex2Idx₀_symm_two,
        erratum1B_0, erratum1B_1, erratum1B_2, Circle.coe_neg, Circle.coe_one,
        Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im, neg_zero] at h01 h10 h02
      have him : (z : ℂ).im = 0 := by
        have h01' : ¬ (z : ℂ).im < 0 := by rw [h10]; norm_num
        have h10' : ¬ 0 < (z : ℂ).im := by rw [h01]; norm_num
        linarith
      have hlt2 : 0 < 2 * (z : ℂ).im + (1 - (z : ℂ).re) := by rw [h02]; norm_num
      have hsq := circle_re_im_sq z
      rw [him] at hsq hlt2
      have hre : (z : ℂ).re = -1 := by
        rcases sq_eq_one_iff.1 (by nlinarith : (z : ℂ).re ^ 2 = 1) with h | h
        · exfalso; linarith
        · exact h
      exact Subtype.ext (Complex.ext (by simp [hre]) (by simp [him]))
    · subst hz
      ext σ τ
      simp only [erratum1BPrec₀, simplexOrder_iff, perturbedFiltration_face_apply, Pi.zero_apply,
        add_zero]
  have hsdiff : closure (orderLocus simplex2Idx₀ erratum1BFiltration 0 erratum1BPrec₀) \
      orderLocus simplex2Idx₀ erratum1BFiltration 0 erratum1BPrec₀ = ∅ := by
    rw [hlocus0, isClosed_singleton.closure_eq, Set.sdiff_self]
  exact ⟨hsmooth, hmono, fun _ _ _ ↦ le_rfl, hcond_le, htr, hsub_all, htan, hnonempty2,
    hprec0_strict, hmem_bdry, h1_mem_bdry, hsdiff⟩

end RefinementOneB

end Papers.arxiv_2210_05124

end
