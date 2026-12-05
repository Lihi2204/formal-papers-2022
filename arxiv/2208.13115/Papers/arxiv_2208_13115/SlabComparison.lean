module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Holmes, Thomas S. Salisbury,
   "Percolation of terraces, and enhancements for the orthant model", arXiv:2208.13115,
   https://arxiv.org/abs/2208.13115, DOI: https://doi.org/10.1090/btran/220. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_13115.Enhancement
public import Papers.arxiv_2208_13115.TerraceCluster

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Two-Layer Slab Boundary Terraces, Slab Comparison, and Strict Dimension Monotonicity

Formalizes Subsection 3.3 (`\label{slabs}`) and the main theorem (`\label{thm:p_c}`) of Holmes and
Salisbury, *Percolation of terraces, and enhancements for the orthant model* (`arXiv:2208.13115`),
*Trans. Amer. Math. Soc. Ser. B* (2025).

## Main declarations

- `Papers.«arxiv-2208.13115».snocLayer`, `Papers.«arxiv-2208.13115».dropLastCoord`,
  `Papers.«arxiv-2208.13115».upperClosureZ_snocLayer_inter_slabLayer`: layer embeddings
  $\mathbb{Z}^d \to S^{\{i\}} \subset \mathbb{Z}^{d+1}$ and the upper-closure slicing identity
  (`\label{+d+}`).
- `Papers.«arxiv-2208.13115».slabStepWindow`,
  `Papers.«arxiv-2208.13115».ae_slabBoundary_terraces`: Lemma `lem:slabboundary` (boundary
  $d$-terraces $\Lambda^1 \subset S^{\{1\}}$, $\Lambda^2 \subset S^{\{2\}}$ for
  $\mathcal{C}_x^{\{1, 2\}}(p)$ when $p \in (p_c^{\{1, 2\}}(d), 1)$).
- `Papers.«arxiv-2208.13115».slabEnhancement`, `Papers.«arxiv-2208.13115».slabEta`,
  `Papers.«arxiv-2208.13115».slabZeta`,
  `Papers.«arxiv-2208.13115».map_slabZeta_halfOrthantProb`: the enhancement function
  $f(p) = p(1 - (1 - p)^{d+1})$ and coupled $f$-disturbed orthant environment $\boldsymbol{\zeta}$
  pushing `halfOrthantProb (d + 1) p` forward to `disturbedProb d p (slabEnhancement d p)`.
- `Papers.«arxiv-2208.13115».disturbedPc_slabEnhancement_le_slabPc`: Proposition
  `slabstrictinequality`, $p_c(f, d) \le p_c^{\{1, 2\}}(d)$.
- `Papers.«arxiv-2208.13115».halfOrthantPc_one_eq_zero`,
  `Papers.«arxiv-2208.13115».halfOrthantPc_lt_succ`,
  `Papers.«arxiv-2208.13115».orthantPc_lt_succ`,
  `Papers.«arxiv-2208.13115».halfOrthantPc_strictMono`,
  `Papers.«arxiv-2208.13115».orthantPc_strictMono`: Theorem `thm:p_c`, strict monotonicity
  $p_c(d) < p_c(d + 1)$ for both the half-orthant and orthant models.
- `Papers.«arxiv-2208.13115».slabComparison_witness_fin2`: concrete non-vacuity and
  enhancement-coupling witness on $\mathbb{Z}^2$ / $S^{\{1, 2\}} \subset \mathbb{Z}^3$.

## Source correspondence

- `Enhancements_Final.tex` (`arXiv:2208.13115`):
  - `\label{+d+}`: `upperClosureZ_snocLayer_inter_slabLayer`.
  - `\label{lem:slabboundary}`: `slabStepWindow`, `ae_slabBoundary_terraces`.
  - `\label{eta}`, `\label{zeta}`, `\label{slabstrictinequality}`: `slabEnhancement`, `slabEta`,
    `slabZeta`, `map_slabZeta_halfOrthantProb`, `disturbedPc_slabEnhancement_le_slabPc`.
  - `\label{thm:p_c}`: `halfOrthantPc_lt_succ`, `orthantPc_lt_succ`,
    `halfOrthantPc_strictMono`, `orthantPc_strictMono`.
-/

@[expose] public section

namespace Papers.arxiv_2208_13115

open Combinatorics.Grid MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal

/-! ### Layer Embeddings and the Upper-Closure Identity (`+d+`) -/

section SlabLayerGeometry

/-- Embed $\mathbb{Z}^d$ into layer $S^{\{i\}} = \mathbb{Z}^d \times \{i\} \subset
\mathbb{Z}^{d+1}$ by appending coordinate $i$ at `Fin.last d`. -/
def snocLayer (d : ℕ) (i : ℤ) (z : Fin d → ℤ) : Fin (d + 1) → ℤ := Fin.snoc z i

theorem snocLayer_def (d : ℕ) (i : ℤ) (z : Fin d → ℤ) : snocLayer d i z = Fin.snoc z i := rfl

@[simp, grind =]
theorem snocLayer_castSucc {d : ℕ} (i : ℤ) (z : Fin d → ℤ) (j : Fin d) :
    snocLayer d i z j.castSucc = z j := by simp [snocLayer_def]

@[simp, grind =]
theorem snocLayer_last (d : ℕ) (i : ℤ) (z : Fin d → ℤ) :
    snocLayer d i z (Fin.last d) = i := by simp [snocLayer_def]

theorem snocLayer_mem_slabLayer (d : ℕ) (i : ℤ) (z : Fin d → ℤ) :
    snocLayer d i z ∈ slabLayer d i := snocLayer_last d i z

theorem snocLayer_injective (d : ℕ) (i : ℤ) : Function.Injective (snocLayer d i) :=
  fun _ _ h ↦ funext fun j ↦ by
    have := congr_fun h j.castSucc
    simpa only [snocLayer_castSucc] using this

theorem snocLayer_le_iff {d : ℕ} (i : ℤ) {z₁ z₂ : Fin d → ℤ} :
    snocLayer d i z₁ ≤ snocLayer d i z₂ ↔ z₁ ≤ z₂ := by
  refine ⟨fun h j ↦ by simpa only [snocLayer_castSucc] using h j.castSucc, fun h ↦ ?_⟩
  refine Fin.lastCases (by simp [snocLayer_last]) (fun j ↦ ?_)
  simpa only [snocLayer_castSucc] using h j

theorem snocLayer_add_stdBasis (d : ℕ) (i : ℤ) (z : Fin d → ℤ) (j : Fin d) :
    snocLayer d i (z + stdBasis j) = snocLayer d i z + stdBasis j.castSucc := by
  ext r; refine Fin.lastCases ?_ (fun k ↦ ?_) r
  · simp [(Fin.castSucc_ne_last j).symm]
  · by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj, Fin.castSucc_inj.ne.mpr hkj]

theorem snocLayer_sub_stdBasis (d : ℕ) (i : ℤ) (z : Fin d → ℤ) (j : Fin d) :
    snocLayer d i (z - stdBasis j) = snocLayer d i z - stdBasis j.castSucc := by
  ext r; refine Fin.lastCases ?_ (fun k ↦ ?_) r
  · simp [(Fin.castSucc_ne_last j).symm]
  · by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj, Fin.castSucc_inj.ne.mpr hkj]

theorem snocLayer_add_smul_stdBasis (d : ℕ) (i : ℤ) (z : Fin d → ℤ) (k : ℤ) (j : Fin d) :
    snocLayer d i (z + k • stdBasis j) = snocLayer d i z + k • stdBasis j.castSucc := by
  ext r; refine Fin.lastCases ?_ (fun m ↦ ?_) r
  · simp [(Fin.castSucc_ne_last j).symm]
  · by_cases hmj : m = j
    · subst hmj; simp
    · simp [hmj, Fin.castSucc_inj.ne.mpr hmj]

theorem snocLayer_one_add_last (d : ℕ) (z : Fin d → ℤ) :
    snocLayer d 1 z + stdBasis (Fin.last d) = snocLayer d 2 z := by
  ext r; refine Fin.lastCases ?_ (fun k ↦ ?_) r
  · simp
  · simp [Fin.castSucc_ne_last]

theorem snocLayer_two_sub_last (d : ℕ) (z : Fin d → ℤ) :
    snocLayer d 2 z - stdBasis (Fin.last d) = snocLayer d 1 z := by
  rw [← snocLayer_one_add_last, add_sub_cancel_right]

/-- Project a site $x \in \mathbb{Z}^{d+1}$ to $\mathbb{Z}^d$ by forgetting coordinate
`Fin.last d`. -/
def dropLastCoord (d : ℕ) (x : Fin (d + 1) → ℤ) : Fin d → ℤ := fun j ↦ x j.castSucc

theorem dropLastCoord_def (d : ℕ) (x : Fin (d + 1) → ℤ) :
    dropLastCoord d x = fun j ↦ x j.castSucc := rfl

@[simp, grind =]
theorem dropLastCoord_apply (d : ℕ) (x : Fin (d + 1) → ℤ) (j : Fin d) :
    dropLastCoord d x j = x j.castSucc := rfl

@[simp, grind =]
theorem dropLastCoord_snocLayer (d : ℕ) (i : ℤ) (z : Fin d → ℤ) :
    dropLastCoord d (snocLayer d i z) = z := by ext j; simp

theorem snocLayer_dropLastCoord_of_mem {d : ℕ} {i : ℤ} {x : Fin (d + 1) → ℤ}
    (hx : x ∈ slabLayer d i) : snocLayer d i (dropLastCoord d x) = x := by
  ext r; refine Fin.lastCases ?_ (fun j ↦ ?_) r
  · simpa [snocLayer_last] using hx.symm
  · simp

/-- **Equation `+d+`**: for any $A \subseteq \mathbb{Z}^d$ and layer index $i \in \mathbb{Z}$,
the slice of $(\mathrm{snoc}_i(A))_+$ in layer $S^{\{i\}}$ equals $\mathrm{snoc}_i(A_+)$. -/
theorem upperClosureZ_snocLayer_inter_slabLayer (d : ℕ) (i : ℤ) (A : Set (Fin d → ℤ)) :
    upperClosureZ (snocLayer d i '' A) ∩ slabLayer d i = snocLayer d i '' upperClosureZ A := by
  ext y; refine ⟨fun ⟨⟨w, ⟨z, hzA, hzw⟩, hwy⟩, hyL⟩ ↦ ?_, fun ⟨z, ⟨u, huA, huz⟩, hzy⟩ ↦ ?_⟩
  · subst hzw
    refine ⟨dropLastCoord d y, ⟨z, hzA, fun j ↦ ?_⟩, snocLayer_dropLastCoord_of_mem hyL⟩
    simpa only [snocLayer_castSucc, dropLastCoord_apply] using hwy j.castSucc
  · subst hzy
    exact ⟨⟨snocLayer d i u, ⟨u, huA, rfl⟩, (snocLayer_le_iff i).mpr huz⟩,
      snocLayer_mem_slabLayer d i z⟩

end SlabLayerGeometry

/-! ### Slab Boundary Terraces (`lem:slabboundary`) -/

section SlabBoundary

/-- Step window $W = e_{d+1} + (\{o\} \cup \mathcal{E}_-(d)) \subset \mathbb{Z}^{d+1}$ used in
`lem:slabboundary` (vi) and in defining the coupled enhancement environment $\boldsymbol{\eta}$.
-/
def slabStepWindow (d : ℕ) : Set (Fin (d + 1) → ℤ) :=
  {stdBasis (Fin.last d)} ∪ {stdBasis (Fin.last d) - stdBasis j.castSucc | j : Fin d}

theorem slabStepWindow_def (d : ℕ) :
    slabStepWindow d =
      {stdBasis (Fin.last d)} ∪ {stdBasis (Fin.last d) - stdBasis j.castSucc | j : Fin d} :=
  rfl

theorem mem_slabStepWindow_iff {d : ℕ} {w : Fin (d + 1) → ℤ} :
    w ∈ slabStepWindow d ↔
      w = stdBasis (Fin.last d) ∨ ∃ j : Fin d, w = stdBasis (Fin.last d) - stdBasis j.castSucc := by
  simp only [slabStepWindow, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, eq_comm]

theorem snocLayer_one_add_slabStepWindow (d : ℕ) (u : Fin d → ℤ) :
    (fun w ↦ snocLayer d 1 u + w) '' slabStepWindow d = snocLayer d 2 '' slabWindow u := by
  ext y; constructor
  · rintro ⟨w, hw, rfl⟩
    rw [mem_slabStepWindow_iff] at hw
    rcases hw with rfl | ⟨j, rfl⟩
    · exact ⟨u, self_mem_slabWindow u, (snocLayer_one_add_last d u).symm⟩
    · refine ⟨u - Pi.single j 1, sub_single_mem_slabWindow u j, ?_⟩
      rw [← stdBasis_def, snocLayer_sub_stdBasis, ← snocLayer_one_add_last, add_sub_assoc]
  · rintro ⟨z, hz, hzy⟩; subst hzy
    rw [mem_slabWindow_iff] at hz
    rcases hz with hzu | ⟨j, rfl⟩
    · exact ⟨stdBasis (Fin.last d), mem_slabStepWindow_iff.mpr (Or.inl rfl),
        by rw [hzu]; exact snocLayer_one_add_last d u⟩
    · refine ⟨stdBasis (Fin.last d) - stdBasis j.castSucc,
        mem_slabStepWindow_iff.mpr (Or.inr ⟨j, rfl⟩), ?_⟩
      rw [← stdBasis_def, snocLayer_sub_stdBasis, ← snocLayer_one_add_last, add_sub_assoc]

private lemma all_false_mem_halfOrthantFullEvent (d : ℕ) :
    (fun _ : Fin d → ℤ ↦ false) ∈ halfOrthantFullEvent d 0 := by
  rw [mem_halfOrthantFullEvent, Set.eq_univ_iff_forall]; intro y
  suffices ∀ n : ℕ, ∀ z : Fin d → ℤ, intL1Norm z = n →
      z ∈ halfOrthantCluster (fun _ ↦ false) 0 from this (intL1Norm y) y rfl
  intro n; induction n with
  | zero =>
    intro z hz; rw [intL1Norm_eq_zero_iff] at hz; subst hz
    exact self_mem_halfOrthantCluster _ 0
  | succ n ih =>
    intro z hz
    have hne : (0 : Fin d → ℤ) ≠ z := fun h ↦ by rw [← h, intL1Norm_zero] at hz; omega
    obtain ⟨j, hj⟩ : ∃ j : Fin d, (0 : Fin d → ℤ) j ≠ z j := by by_contra! h; exact hne (funext h)
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · have hdist : intL1Norm (z - stdBasis j) = n := by
        have h1 := intL1Dist_sub_stdBasis_step (y := 0) hlt
        simp [intL1Dist_zero_left] at h1; omega
      have hs := halfOrthantStep_add_single (fun _ : Fin d → ℤ ↦ false) (z - stdBasis j) j
      rw [← stdBasis_def, sub_add_cancel] at hs
      exact Relation.ReflTransGen.tail (ih _ hdist) hs
    · have hdist : intL1Norm (z + stdBasis j) = n := by
        have h1 := intL1Dist_add_stdBasis_step (y := 0) hgt
        simp [intL1Dist_zero_left] at h1; omega
      have hs := halfOrthantStep_sub_single (ω := fun _ : Fin d → ℤ ↦ false)
        (y := z + stdBasis j) rfl j
      rw [← stdBasis_def, add_sub_cancel_right] at hs
      exact Relation.ReflTransGen.tail (ih _ hdist) hs

/-- The slab critical value $p_c^{\{1, 2\}}(d)$ is non-negative for every $d$. -/
theorem slabPc_nonneg (d : ℕ) : 0 ≤ slabPc d := by
  have hmem0 : (fun _ : Fin (d + 1) → ℤ ↦ false) ∈ slabFullEvent d (slabOrigin d) := by
    rw [mem_slabFullEvent]
    refine Set.Subset.antisymm (envClusterIn_subset_region (slabOrigin_mem_slabSet d)) ?_
    intro y hy
    have hlayer1 : ∀ z : Fin d → ℤ,
        snocLayer d 1 z ∈ slabCluster d (fun _ ↦ false) (slabOrigin d) := by
      intro z
      suffices ∀ n : ℕ, ∀ w : Fin d → ℤ, intL1Norm w = n →
          snocLayer d 1 w ∈ slabCluster d (fun _ ↦ false) (slabOrigin d) from
        this (intL1Norm z) z rfl
      intro n; induction n with
      | zero =>
        intro w hw; rw [intL1Norm_eq_zero_iff] at hw; subst hw
        have h0 : snocLayer d 1 0 = slabOrigin d := by
          ext r; refine Fin.lastCases (by simp [slabOrigin_def]) (fun j ↦ by
            simp [slabOrigin_def, Fin.castSucc_ne_last]) r
        rw [h0]; exact self_mem_halfOrthantClusterIn _ _ _
      | succ n ih =>
        intro w hw
        have hne : (0 : Fin d → ℤ) ≠ w := fun h ↦ by rw [← h, intL1Norm_zero] at hw; omega
        obtain ⟨j, hj⟩ : ∃ j : Fin d, (0 : Fin d → ℤ) j ≠ w j := by
          by_contra! h; exact hne (funext h)
        rcases lt_or_gt_of_ne hj with hlt | hgt
        · have hdist : intL1Norm (w - stdBasis j) = n := by
            have h1 := intL1Dist_sub_stdBasis_step (y := 0) hlt
            simp [intL1Dist_zero_left] at h1; omega
          have hstep : halfOrthantStepIn (slabSet d) (fun _ ↦ false)
              (snocLayer d 1 (w - stdBasis j)) (snocLayer d 1 w) := by
            refine ⟨Or.inl (snocLayer_mem_slabLayer d 1 _), Or.inl (snocLayer_mem_slabLayer d 1 _),
              ?_⟩
            have hs := halfOrthantStep_add_single (fun _ : Fin (d + 1) → ℤ ↦ false)
              (snocLayer d 1 (w - stdBasis j)) j.castSucc
            rwa [← stdBasis_def, ← snocLayer_add_stdBasis, sub_add_cancel] at hs
          exact Relation.ReflTransGen.tail (ih _ hdist) hstep
        · have hdist : intL1Norm (w + stdBasis j) = n := by
            have h1 := intL1Dist_add_stdBasis_step (y := 0) hgt
            simp [intL1Dist_zero_left] at h1; omega
          have hstep : halfOrthantStepIn (slabSet d) (fun _ ↦ false)
              (snocLayer d 1 (w + stdBasis j)) (snocLayer d 1 w) := by
            refine ⟨Or.inl (snocLayer_mem_slabLayer d 1 _), Or.inl (snocLayer_mem_slabLayer d 1 _),
              ?_⟩
            have hs := halfOrthantStep_sub_single (ω := fun _ : Fin (d + 1) → ℤ ↦ false)
              (y := snocLayer d 1 (w + stdBasis j)) rfl j.castSucc
            rwa [← stdBasis_def, ← snocLayer_sub_stdBasis, add_sub_cancel_right] at hs
          exact Relation.ReflTransGen.tail (ih _ hdist) hstep
    rcases mem_slabSet.mp hy with hy1 | hy2
    · rw [← snocLayer_dropLastCoord_of_mem hy1]; exact hlayer1 _
    · have hy1_mem : snocLayer d 1 (dropLastCoord d y) ∈
          slabCluster d (fun _ ↦ false) (slabOrigin d) := hlayer1 _
      have hy_eq : snocLayer d 1 (dropLastCoord d y) + stdBasis (Fin.last d) = y := by
        rw [snocLayer_one_add_last]; exact snocLayer_dropLastCoord_of_mem hy2
      have hstep : halfOrthantStepIn (slabSet d) (fun _ ↦ false)
          (snocLayer d 1 (dropLastCoord d y)) y := by
        refine ⟨Or.inl (snocLayer_mem_slabLayer d 1 _), hy, ?_⟩
        have hs := halfOrthantStep_add_single (fun _ : Fin (d + 1) → ℤ ↦ false)
          (snocLayer d 1 (dropLastCoord d y)) (Fin.last d)
        rwa [← stdBasis_def, hy_eq] at hs
      exact hy1_mem.tail hstep
  have hprob : halfOrthantProb (d + 1) 0 (slabFullEvent d (slabOrigin d)) = 1 := by
    rw [halfOrthantProb_def, bernoulliHomMeasure_zero,
      Measure.dirac_apply' _ (measurableSet_slabFullEvent d (slabOrigin d))]
    simp [Set.indicator_of_mem hmem0]
  have hpos : 0 < (halfOrthantProb (d + 1) 0).real (slabFullEvent d (slabOrigin d)) := by
    rw [measureReal_def, hprob]; simp
  exact le_csSup ⟨1, fun _ ⟨hq, _⟩ ↦ hq.2⟩ ⟨(0 : unitInterval).2, hpos⟩

/-- For $p > p_c^{\{1, 2\}}(d)$ and every $x \in S^{\{1, 2\}}$,
$\mathbb{P}_p(\mathcal{C}_x^{\{1, 2\}} = S^{\{1, 2\}}) = 0$. -/
theorem halfOrthantProb_slabFullEvent_eq_zero_of_pc_lt {d : ℕ} {p : unitInterval}
    (hp : slabPc d < (p : ℝ)) {x : Fin (d + 1) → ℤ} (hx : x ∈ slabSet d) :
    halfOrthantProb (d + 1) p (slabFullEvent d x) = 0 := by
  have horigin : halfOrthantProb (d + 1) p (slabFullEvent d (slabOrigin d)) = 0 := by
    have hreal0 : (halfOrthantProb (d + 1) p).real (slabFullEvent d (slabOrigin d)) = 0 := by
      refine le_antisymm ?_ measureReal_nonneg
      by_contra! hpos
      have hle : (p : ℝ) ≤ slabPc d :=
        le_csSup ⟨1, fun _ ⟨hq, _⟩ ↦ hq.2⟩ ⟨p.2, hpos⟩
      linarith
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hreal0
    exact hreal0.resolve_right (measure_ne_top _ _)
  have hlayer1 : ∀ {y : Fin (d + 1) → ℤ}, y ∈ slabLayer d 1 →
      halfOrthantProb (d + 1) p (slabFullEvent d y) = 0 := fun {y} hy ↦ by
    let t : Fin (d + 1) → ℤ := y - slabOrigin d
    have ht_last : t (Fin.last d) = 0 := by
      have h1 : y (Fin.last d) = 1 := hy
      have h2 : slabOrigin d (Fin.last d) = 1 := by simp [slabOrigin_def]
      simp [t, h1, h2]
    have ht_slab : ∀ z, z + t ∈ slabSet d ↔ z ∈ slabSet d := fun z ↦ by
      simp [mem_slabSet, ht_last]
    have hpre : siteShift t ⁻¹' slabFullEvent d (slabOrigin d) = slabFullEvent d y := by
      ext ω; simp only [Set.mem_preimage, mem_slabFullEvent]
      have hshift : ∀ a b, b ∈ slabCluster d (siteShift t ω) a ↔
          b + t ∈ slabCluster d ω (a + t) := fun a b ↦ by
        constructor
        · intro h; induction h with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hs ih =>
            exact ih.tail ⟨(ht_slab _).mpr hs.1, (ht_slab _).mpr hs.2.1,
              (envStep_translate _ _ ω t _ _).mp hs.2.2⟩
        · intro h
          suffices ∀ u v, v ∈ slabCluster d ω u →
              v - t ∈ slabCluster d (siteShift t ω) (u - t) from by
            simpa [add_sub_cancel_right] using this (a + t) (b + t) h
          intro u v huv; induction huv with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hs ih =>
            refine ih.tail ⟨?_, ?_, ?_⟩
            · exact (ht_slab _).mp (by simpa [sub_add_cancel] using hs.1)
            · exact (ht_slab _).mp (by simpa [sub_add_cancel] using hs.2.1)
            · rw [siteShift_def, envStep_translate, sub_add_cancel, sub_add_cancel]; exact hs.2.2
      have h0t : slabOrigin d + t = y := by simp [t]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · refine Set.Subset.antisymm (envClusterIn_subset_region (Or.inl hy)) fun w hw ↦ ?_
        have hmem : w - t ∈ slabCluster d (siteShift t ω) (slabOrigin d) := by
          rw [h]; exact (ht_slab _).mp (by simpa [sub_add_cancel] using hw)
        have htr := (hshift (slabOrigin d) (w - t)).mp hmem
        rwa [sub_add_cancel, h0t] at htr
      · refine Set.Subset.antisymm (envClusterIn_subset_region (slabOrigin_mem_slabSet d))
            fun w hw ↦ ?_
        refine (hshift (slabOrigin d) w).mpr ?_
        rw [h0t, h]; exact (ht_slab w).mpr hw
    rw [← hpre, halfOrthantProb_def, bernoulliHomMeasure_def,
      (measurePreserving_siteShift (v := t) (fun _ ↦ rfl)).measure_preimage
        (measurableSet_slabFullEvent d (slabOrigin d)).nullMeasurableSet]
    exact horigin
  rcases mem_slabSet.mp hx with hx1 | hx2
  · exact hlayer1 hx1
  · let x₁ : Fin (d + 1) → ℤ := x - stdBasis (Fin.last d)
    have hx₁ : x₁ ∈ slabLayer d 1 := by
      have h2 : x (Fin.last d) = 2 := hx2
      simp [x₁, mem_slabLayer, h2]
    have hsub : slabFullEvent d x ⊆ slabFullEvent d x₁ := fun ω hω ↦ by
      rw [mem_slabFullEvent] at hω ⊢
      have hstep : halfOrthantStepIn (slabSet d) ω x₁ x :=
        ⟨Or.inl hx₁, hx, by
          rw [show x = x₁ + stdBasis (Fin.last d) by simp [x₁]]
          exact halfOrthantStep_add_single ω x₁ (Fin.last d)⟩
      exact Set.Subset.antisymm (envClusterIn_subset_region (Or.inl hx₁))
        (hω ▸ fun _ hy ↦ envClusterIn_trans (Relation.ReflTransGen.single hstep) hy)
    exact le_antisymm ((measure_mono hsub).trans_eq (hlayer1 hx₁)) bot_le

private lemma slabLayer_cluster_slice_mem {d : ℕ} {ω : SiteConfig (d + 1)}
    {x : Fin (d + 1) → ℤ} (i : ℤ) (hi : i = 1 ∨ i = 2)
    {u v : Fin d → ℤ} (hu : snocLayer d i u ∈ slabCluster d ω x)
    (hv : v ∈ halfOrthantCluster (fun z ↦ ω (snocLayer d i z)) u) :
    snocLayer d i v ∈ slabCluster d ω x := by
  have hiS : ∀ z : Fin d → ℤ, snocLayer d i z ∈ slabSet d := fun z ↦ by
    rcases hi with rfl | rfl <;> [exact Or.inl (snocLayer_mem_slabLayer d 1 z);
      exact Or.inr (snocLayer_mem_slabLayer d 2 z)]
  refine envClusterIn_trans hu ?_
  induction hv with
  | refl => exact Relation.ReflTransGen.refl
  | @tail a b _ hstep ih =>
    refine ih.tail ⟨hiS a, hiS b, ?_⟩
    have hstep' : halfOrthantStep (fun z ↦ ω (snocLayer d i z)) a b := hstep
    rw [halfOrthantStep_def, envStep_def] at hstep'
    rw [envStep_def]
    cases hωa : ω (snocLayer d i a)
    · rw [hωa] at hstep'
      simp only [Bool.false_eq_true, ↓reduceIte, mem_allDirs, mem_posDirs, mem_negDirs] at hstep' ⊢
      rcases hstep' with ⟨j, hj⟩ | ⟨j, hj⟩
      · left; refine ⟨j.castSucc, ?_⟩
        have hb : b = a + stdBasis j := by rw [← sub_add_cancel b a, hj, add_comm, ← stdBasis_def]
        rw [hb, snocLayer_add_stdBasis, add_sub_cancel_left, stdBasis_def]
      · right; refine ⟨j.castSucc, ?_⟩
        have hb : b = a - stdBasis j := by
          rw [← sub_add_cancel b a, hj, neg_add_eq_sub, ← stdBasis_def]
        rw [hb, snocLayer_sub_stdBasis, sub_sub_cancel_left, stdBasis_def]
    · rw [hωa] at hstep'
      simp only [↓reduceIte, mem_posDirs] at hstep' ⊢
      rcases hstep' with ⟨j, hj⟩
      refine ⟨j.castSucc, ?_⟩
      have hb : b = a + stdBasis j := by rw [← sub_add_cancel b a, hj, add_comm, ← stdBasis_def]
      rw [hb, snocLayer_add_stdBasis, add_sub_cancel_left, stdBasis_def]

/-- **Lemma `lem:slabboundary`**: for $d \ge 1$ and $p \in (p_c^{\{1, 2\}}(d), 1)$, almost surely
under $\mathbb{P}_p$ on $\mathbb{Z}^{d+1}$, for every $x \in S^{\{1, 2\}}$ there exist
$d$-terraces $T^1, T^2 \subseteq \mathbb{Z}^d$ whose embeddings
$\Lambda^i = \mathrm{snoc}_i(T^i) \subset S^{\{i\}}$ satisfy properties (i)–(vi) for
$\mathcal{C}_x^{\{1, 2\}}(\omega)$. -/
theorem ae_slabBoundary_terraces {d : ℕ} (hd : 1 ≤ d) {p : unitInterval}
    (hp_pc : slabPc d < (p : ℝ)) (hp_lt : (p : ℝ) < 1) :
    ∀ᵐ ω ∂halfOrthantProb (d + 1) p, ∀ x ∈ slabSet d,
      ∃ T₁ T₂ : Set (Fin d → ℤ), IsTerrace T₁ ∧ IsTerrace T₂ ∧
        let Λ₁ := snocLayer d 1 '' T₁
        let Λ₂ := snocLayer d 2 '' T₂
        Λ₁ ∪ Λ₂ ⊆ slabCluster d ω x ∧
        Λ₁ ∪ Λ₂ ⊆ omega1 ω ∧
        upperClosureZ Λ₁ ∩ slabLayer d 1 = slabCluster d ω x ∩ slabLayer d 1 ∧
        upperClosureZ Λ₂ ∩ slabLayer d 2 = slabCluster d ω x ∩ slabLayer d 2 ∧
        upperClosureZ Λ₁ ∩ slabLayer d 2 ⊆ upperClosureZ Λ₂ ∧
        ((upperClosureZ Λ₂ ∩ slabLayer d 2) \ (upperClosureZ Λ₁ ∩ slabLayer d 2)) ⊆ omega1 ω ∧
        (∀ z ∈ Λ₁, ((fun w ↦ z + w) '' slabStepWindow d ∩ omega1 ω).Nonempty) := by
  have : NeZero d := ⟨by omega⟩
  have hp_pos : 0 < (p : ℝ) := lt_of_le_of_lt (slabPc_nonneg d) hp_pc
  have hae_slab : ∀ᵐ ω ∂halfOrthantProb (d + 1) p,
      ∀ x : ↥(slabSet d),
        (slabCluster d ω x.1 = slabSet d ↔ ¬ IsBddBelowZ (slabCluster d ω x.1)) ∧
          ω ∉ slabFullEvent d x.1 := by
    rw [ae_all_iff]; intro ⟨x, hx⟩
    refine (ae_slabCluster_eq_slabSet_iff_not_isBddBelowZ hd hp_lt hx).and ?_
    rw [ae_iff]; simp only [not_not]
    exact halfOrthantProb_slabFullEvent_eq_zero_of_pc_lt hp_pc hx
  filter_upwards [ae_exists_upward_ray_false hp_lt, ae_exists_downward_ray_true hp_pos,
    hae_slab] with ω hup hdown hslab x hx
  obtain ⟨hiff, hnotfull⟩ := hslab ⟨x, hx⟩
  have hbdd_slab : IsBddBelowZ (slabCluster d ω x) := by
    by_contra hunbdd
    exact hnotfull (mem_slabFullEvent.mpr (hiff.mpr hunbdd))
  have hex_slice : ∀ i : ℤ, i = 1 ∨ i = 2 →
      ∃ u : Fin d → ℤ, snocLayer d i u ∈ slabCluster d ω x := by
    intro i hi
    rcases mem_slabSet.mp hx with hx1 | hx2
    · rcases hi with rfl | rfl
      · exact ⟨dropLastCoord d x,
          by rw [snocLayer_dropLastCoord_of_mem hx1]; exact self_mem_halfOrthantClusterIn _ ω x⟩
      · have hstep : halfOrthantStepIn (slabSet d) ω x (x + stdBasis (Fin.last d)) :=
          ⟨hx, Or.inr (by simp [mem_slabLayer, show x (Fin.last d) = 1 from hx1]),
            halfOrthantStep_add_single ω x (Fin.last d)⟩
        refine ⟨dropLastCoord d x, ?_⟩
        rw [← snocLayer_one_add_last, snocLayer_dropLastCoord_of_mem hx1]
        exact Relation.ReflTransGen.single hstep
    · rcases hi with rfl | rfl
      · let i₀ : Fin (d + 1) := ⟨0, by omega⟩
        have hi₀_ne : i₀ ≠ Fin.last d := fun h ↦ by
          have := congrArg Fin.val h; simp [i₀] at this; omega
        obtain ⟨m, hm_f⟩ := hup x i₀
        let y : Fin (d + 1) → ℤ := x + (m : ℤ) • stdBasis i₀
        have hy2 : y ∈ slabLayer d 2 := by
          simpa [y, mem_slabLayer, hi₀_ne.symm] using hx2
        have hxy : x ≤ y := by
          simpa [y] using add_smul_stdBasis_le_of_le x i₀ (Int.natCast_nonneg m)
        have hy_mem : y ∈ slabCluster d ω x :=
          slabCluster_solidAbove ω hx (self_mem_halfOrthantClusterIn _ ω x) (Or.inr hy2) hxy
        have hsub1 : y - stdBasis (Fin.last d) ∈ slabLayer d 1 := by
          have h2 : y (Fin.last d) = 2 := hy2
          simp [mem_slabLayer, h2]
        have hstep : halfOrthantStepIn (slabSet d) ω y (y - stdBasis (Fin.last d)) :=
          ⟨Or.inr hy2, Or.inl hsub1, halfOrthantStep_sub_single hm_f (Fin.last d)⟩
        exact ⟨dropLastCoord d (y - stdBasis (Fin.last d)),
          by rw [snocLayer_dropLastCoord_of_mem hsub1]; exact hy_mem.tail hstep⟩
      · exact ⟨dropLastCoord d x,
          by rw [snocLayer_dropLastCoord_of_mem hx2]; exact self_mem_halfOrthantClusterIn _ ω x⟩
  let C : ℤ → Set (Fin d → ℤ) := fun i ↦ {z : Fin d → ℤ | snocLayer d i z ∈ slabCluster d ω x}
  have hC_good : ∀ i : ℤ, i = 1 ∨ i = 2 → IsGoodSet (C i) := fun i hi ↦ by
    have hiS : ∀ z : Fin d → ℤ, snocLayer d i z ∈ slabSet d := fun z ↦ by
      rcases hi with rfl | rfl <;> [exact Or.inl (snocLayer_mem_slabLayer d 1 z);
        exact Or.inr (snocLayer_mem_slabLayer d 2 z)]
    obtain ⟨u, hu⟩ := hex_slice i hi
    have hsat : IsSaturated (C i) := fun y j ↦ by
      have hup_i : ∀ (z : Fin d → ℤ) (r : Fin d),
          ∃ m : ℕ, ω (snocLayer d i (z + (m : ℤ) • Pi.single r 1)) = false := fun z r ↦ by
        obtain ⟨m, hm⟩ := hup (snocLayer d i z) r.castSucc
        refine ⟨m, ?_⟩
        rw [← stdBasis_def, snocLayer_add_smul_stdBasis, stdBasis_def]; exact hm
      have hdown_i : ∀ (z : Fin d → ℤ) (r : Fin d),
          ∃ m : ℕ, ω (snocLayer d i (z - (m : ℤ) • Pi.single r 1)) = true := fun z r ↦ by
        obtain ⟨m, hm⟩ := hdown (snocLayer d i z) r.castSucc
        refine ⟨m, ?_⟩
        rw [sub_eq_add_neg, ← neg_smul, ← stdBasis_def, snocLayer_add_smul_stdBasis, neg_smul,
          ← sub_eq_add_neg, stdBasis_def]
        exact hm
      obtain ⟨k, hk, _⟩ := exists_add_axis_mem_orthantCluster_of_rays
        (ω := fun z ↦ ω (snocLayer d i z)) hup_i hdown_i u y j
      exact ⟨k, slabLayer_cluster_slice_mem i hi hu
        (orthantCluster_subset_halfOrthantCluster _ u hk)⟩
    have hsolid : IsSolidAbove (C i) := isSolidAbove_iff.mpr fun z hz w hzw ↦
      slabCluster_solidAbove ω hx hz (hiS w) ((snocLayer_le_iff i).mpr hzw)
    have hbdd : IsBddBelowZ (C i) := fun j y ↦ by
      obtain ⟨b, hb⟩ := hbdd_slab j.castSucc (snocLayer d i y)
      exact ⟨b, fun k hk ↦ hb (show snocLayer d i y + k • stdBasis j.castSucc ∈ slabCluster d ω x
        by rw [← snocLayer_add_smul_stdBasis]; exact hk)⟩
    exact ⟨hsat, hsolid, hbdd⟩
  let T₁ := terraceOf (C 1)
  let T₂ := terraceOf (C 2)
  have hG1 : IsGoodSet (C 1) := hC_good 1 (Or.inl rfl)
  have hG2 : IsGoodSet (C 2) := hC_good 2 (Or.inr rfl)
  have hT1 : IsTerrace T₁ := ⟨C 1, hG1, rfl⟩
  have hT2 : IsTerrace T₂ := ⟨C 2, hG2, rfl⟩
  have hUC1 : upperClosureZ T₁ = C 1 := (IsTerrace.eq_upperClosureZ_of_eq_terraceOf hG1 rfl).symm
  have hUC2 : upperClosureZ T₂ = C 2 := (IsTerrace.eq_upperClosureZ_of_eq_terraceOf hG2 rfl).symm
  let Λ₁ := snocLayer d 1 '' T₁
  let Λ₂ := snocLayer d 2 '' T₂
  have hiii1 : upperClosureZ Λ₁ ∩ slabLayer d 1 = slabCluster d ω x ∩ slabLayer d 1 := by
    rw [upperClosureZ_snocLayer_inter_slabLayer, hUC1]
    ext y; refine ⟨?_, fun ⟨hyC, hy1⟩ ↦ ?_⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨hz, snocLayer_mem_slabLayer d 1 z⟩
    · exact ⟨dropLastCoord d y,
        show snocLayer d 1 (dropLastCoord d y) ∈ slabCluster d ω x by
          rwa [snocLayer_dropLastCoord_of_mem hy1],
        snocLayer_dropLastCoord_of_mem hy1⟩
  have hiii2 : upperClosureZ Λ₂ ∩ slabLayer d 2 = slabCluster d ω x ∩ slabLayer d 2 := by
    rw [upperClosureZ_snocLayer_inter_slabLayer, hUC2]
    ext y; refine ⟨?_, fun ⟨hyC, hy2⟩ ↦ ?_⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨hz, snocLayer_mem_slabLayer d 2 z⟩
    · exact ⟨dropLastCoord d y,
        show snocLayer d 2 (dropLastCoord d y) ∈ slabCluster d ω x by
          rwa [snocLayer_dropLastCoord_of_mem hy2],
        snocLayer_dropLastCoord_of_mem hy2⟩
  have hi : Λ₁ ∪ Λ₂ ⊆ slabCluster d ω x := by
    rintro y (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    · exact terraceOf_subset_of_isGoodSet hG1 hz
    · exact terraceOf_subset_of_isGoodSet hG2 hz
  have hii : Λ₁ ∪ Λ₂ ⊆ omega1 ω := by
    rintro y (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    · obtain ⟨j, hj⟩ := hT1.exists_sub_stdBasis_notMem_upperClosureZ hz
      rw [hUC1] at hj
      have hzC : snocLayer d 1 z ∈ slabCluster d ω x := terraceOf_subset_of_isGoodSet hG1 hz
      rw [mem_omega1]; by_contra hnot
      have hf : ω (snocLayer d 1 z) = false := by cases h : ω (snocLayer d 1 z) <;> simp_all
      have hstep : halfOrthantStepIn (slabSet d) ω (snocLayer d 1 z)
          (snocLayer d 1 (z - stdBasis j)) := by
        refine ⟨Or.inl (snocLayer_mem_slabLayer d 1 z),
          Or.inl (snocLayer_mem_slabLayer d 1 _), ?_⟩
        rw [snocLayer_sub_stdBasis]; exact halfOrthantStep_sub_single hf j.castSucc
      exact hj (hzC.tail hstep)
    · obtain ⟨j, hj⟩ := hT2.exists_sub_stdBasis_notMem_upperClosureZ hz
      rw [hUC2] at hj
      have hzC : snocLayer d 2 z ∈ slabCluster d ω x := terraceOf_subset_of_isGoodSet hG2 hz
      rw [mem_omega1]; by_contra hnot
      have hf : ω (snocLayer d 2 z) = false := by cases h : ω (snocLayer d 2 z) <;> simp_all
      have hstep : halfOrthantStepIn (slabSet d) ω (snocLayer d 2 z)
          (snocLayer d 2 (z - stdBasis j)) := by
        refine ⟨Or.inr (snocLayer_mem_slabLayer d 2 z),
          Or.inr (snocLayer_mem_slabLayer d 2 _), ?_⟩
        rw [snocLayer_sub_stdBasis]; exact halfOrthantStep_sub_single hf j.castSucc
      exact hj (hzC.tail hstep)
  have hiv : upperClosureZ Λ₁ ∩ slabLayer d 2 ⊆ upperClosureZ Λ₂ := fun y ⟨hy1, hy2⟩ ↦ by
    rcases hy1 with ⟨w, hw1, hwy⟩
    have hyC : y ∈ slabCluster d ω x :=
      slabCluster_solidAbove ω hx (hi (Or.inl hw1)) (Or.inr hy2) hwy
    exact (by rw [hiii2]; exact ⟨hyC, hy2⟩ : y ∈ upperClosureZ Λ₂ ∩ slabLayer d 2).1
  have hv : ((upperClosureZ Λ₂ ∩ slabLayer d 2) \ (upperClosureZ Λ₁ ∩ slabLayer d 2)) ⊆
      omega1 ω := fun y ⟨hy2, hynot1⟩ ↦ by
    have hyC : y ∈ slabCluster d ω x :=
      (by rw [← hiii2]; exact hy2 : y ∈ slabCluster d ω x ∩ slabLayer d 2).1
    have hy1_not : y - stdBasis (Fin.last d) ∉ slabCluster d ω x := fun hsub ↦ by
      have hsubL : y - stdBasis (Fin.last d) ∈ slabLayer d 1 := by
        have h2 : y (Fin.last d) = 2 := hy2.2
        simp [mem_slabLayer, h2]
      have hsubU : y - stdBasis (Fin.last d) ∈ upperClosureZ Λ₁ :=
        (by rw [hiii1]; exact ⟨hsub, hsubL⟩ :
          y - stdBasis (Fin.last d) ∈ upperClosureZ Λ₁ ∩ slabLayer d 1).1
      exact hynot1 ⟨isSolidAbove_iff.mp (isSolidAbove_upperClosureZ Λ₁) _ hsubU y
        (sub_stdBasis_le y (Fin.last d)), hy2.2⟩
    rw [mem_omega1]; by_contra hnot
    have hf : ω y = false := by cases h : ω y <;> simp_all
    have hsubL : y - stdBasis (Fin.last d) ∈ slabLayer d 1 := by
      have h2 : y (Fin.last d) = 2 := hy2.2
      simp [mem_slabLayer, h2]
    exact hy1_not (hyC.tail
      ⟨Or.inr hy2.2, Or.inl hsubL, halfOrthantStep_sub_single hf (Fin.last d)⟩)
  refine ⟨T₁, T₂, hT1, hT2, hi, hii, hiii1, hiii2, hiv, hv, ?_⟩
  intro z ⟨u, hu1, hzu⟩; subst hzu
  rw [snocLayer_one_add_slabStepWindow]
  by_cases hu2 : u ∈ T₂
  · exact ⟨snocLayer d 2 u, ⟨u, self_mem_slabWindow u, rfl⟩, hii (Or.inr ⟨u, hu2, rfl⟩)⟩
  · have hu_uc2 : snocLayer d 2 u ∈ upperClosureZ Λ₂ ∩ slabLayer d 2 := by
      refine ⟨hiv ⟨⟨snocLayer d 1 u, ⟨u, hu1, rfl⟩, ?_⟩, snocLayer_mem_slabLayer d 2 u⟩,
        snocLayer_mem_slabLayer d 2 u⟩
      rw [← snocLayer_one_add_last]; exact le_add_stdBasis _ (Fin.last d)
    have huC2 : u ∈ upperClosureZ T₂ := by
      rw [hiii2] at hu_uc2
      exact hUC2.symm ▸ hu_uc2.1
    obtain ⟨k, hk⟩ := hT1.exists_sub_stdBasis_notMem_upperClosureZ hu1
    have huk_uc2 : u - stdBasis k ∈ upperClosureZ T₂ := by
      by_contra hnot
      exact hu2 (hT2.mem_iff_mem_upperClosureZ_and_exists_sub_notMem.mpr ⟨huC2, k, hnot⟩)
    let w : Fin (d + 1) → ℤ := snocLayer d 2 (u - stdBasis k)
    have hw_uc2 : w ∈ upperClosureZ Λ₂ ∩ slabLayer d 2 := by
      rw [hiii2]
      refine ⟨?_, snocLayer_mem_slabLayer d 2 _⟩
      change u - stdBasis k ∈ C 2
      rw [← hUC2]; exact huk_uc2
    have hw_not1 : w ∉ upperClosureZ Λ₁ ∩ slabLayer d 2 := by
      rintro ⟨⟨v, ⟨v₀, hv₀, hvv⟩, hvw⟩, _⟩; subst hvv
      exact hk ⟨v₀, hv₀, fun j ↦ by simpa only [w, snocLayer_castSucc] using hvw j.castSucc⟩
    exact ⟨w, ⟨u - Pi.single k 1, sub_single_mem_slabWindow u k, by rw [← stdBasis_def]⟩,
      hv ⟨hw_uc2, hw_not1⟩⟩

end SlabBoundary

/-! ### Coupled Slab Environment and Proposition `slabstrictinequality` -/

section SlabCouplingAndStrictInequality

/-- The two-layer slab enhancement function $f(p) = p(1 - (1 - p)^{d+1})$ on `[0, 1]`. -/
def slabEnhancement (d : ℕ) (p : unitInterval) : unitInterval :=
  ⟨(p : ℝ) * (1 - (1 - (p : ℝ)) ^ (d + 1)), by
    have hp0 : 0 ≤ (p : ℝ) := p.2.1
    have hp1 : (p : ℝ) ≤ 1 := p.2.2
    have h10 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr hp1
    have h11 : 1 - (p : ℝ) ≤ 1 := sub_le_self 1 hp0
    have hpow0 : 0 ≤ (1 - (p : ℝ)) ^ (d + 1) := pow_nonneg h10 _
    have hpow1 : (1 - (p : ℝ)) ^ (d + 1) ≤ 1 := pow_le_one₀ h10 h11
    exact ⟨mul_nonneg hp0 (sub_nonneg.mpr hpow1),
      (mul_le_of_le_one_right hp0 (sub_le_self 1 hpow0)).trans hp1⟩⟩

theorem slabEnhancement_def (d : ℕ) (p : unitInterval) :
    slabEnhancement d p =
      ⟨(p : ℝ) * (1 - (1 - (p : ℝ)) ^ (d + 1)), (slabEnhancement d p).2⟩ := rfl

@[simp, grind =]
theorem slabEnhancement_coe (d : ℕ) (p : unitInterval) :
    (slabEnhancement d p : ℝ) = (p : ℝ) * (1 - (1 - (p : ℝ)) ^ (d + 1)) := rfl

theorem continuous_slabEnhancement (d : ℕ) : Continuous (slabEnhancement d) :=
  Continuous.subtype_mk
    (continuous_subtype_val.mul
      (continuous_const.sub ((continuous_const.sub continuous_subtype_val).pow (d + 1)))) _

theorem monotone_slabEnhancement (d : ℕ) : Monotone (slabEnhancement d) := fun p q hpq ↦ by
  change (p : ℝ) * (1 - (1 - (p : ℝ)) ^ (d + 1)) ≤ (q : ℝ) * (1 - (1 - (q : ℝ)) ^ (d + 1))
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have h1p : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have h1q : 0 ≤ 1 - (q : ℝ) := sub_nonneg.mpr q.2.2
  have hpq_r : (p : ℝ) ≤ (q : ℝ) := hpq
  have hpow : (1 - (q : ℝ)) ^ (d + 1) ≤ (1 - (p : ℝ)) ^ (d + 1) :=
    pow_le_pow_left₀ h1q (sub_le_sub_left hpq_r 1) (d + 1)
  have hfac : 0 ≤ 1 - (1 - (p : ℝ)) ^ (d + 1) :=
    sub_nonneg.mpr (pow_le_one₀ h1p (sub_le_self 1 hp0))
  exact mul_le_mul hpq_r (sub_le_sub_left hpow 1) hfac q.2.1

@[simp]
theorem slabEnhancement_zero (d : ℕ) : slabEnhancement d 0 = 0 := Subtype.ext (by simp)

@[simp]
theorem slabEnhancement_one (d : ℕ) : slabEnhancement d 1 = 1 := Subtype.ext (by simp)

theorem slabEnhancement_lt (d : ℕ) {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    (slabEnhancement d p : ℝ) < (p : ℝ) := by
  rw [slabEnhancement_coe]
  have hpow : 0 < (1 - (p : ℝ)) ^ (d + 1) := pow_pos (sub_pos.mpr hp1) _
  nlinarith

/-- Coupled environment $\boldsymbol{\eta}(\omega)$ on $\mathbb{Z}^d$ (`\label{eta}`):
$x \in \Omega_1(\boldsymbol{\eta})$ iff $\omega(x, 1) = \mathrm{true}$ and at least one site of
$(x, 1) + W = \{(y, 2) : y \in \mathrm{slabWindow}(x)\}$ is $\mathrm{true}$. -/
def slabEta (d : ℕ) (ω : SiteConfig (d + 1)) : SiteConfig d := fun x ↦
  ω (Fin.snoc x 1) && decide (∃ y ∈ slabWindowFinset x, ω (Fin.snoc y 2) = true)

theorem slabEta_def (d : ℕ) (ω : SiteConfig (d + 1)) (x : Fin d → ℤ) :
    slabEta d ω x =
      (ω (Fin.snoc x 1) && decide (∃ y ∈ slabWindowFinset x, ω (Fin.snoc y 2) = true)) := rfl

@[simp, grind =]
theorem slabEta_eq_true_iff (d : ℕ) (ω : SiteConfig (d + 1)) (x : Fin d → ℤ) :
    slabEta d ω x = true ↔
      ω (Fin.snoc x 1) = true ∧ ∃ y ∈ slabWindow x, ω (Fin.snoc y 2) = true := by
  simp only [slabEta_def, Bool.and_eq_true, decide_eq_true_eq, ← Finset.mem_coe,
    coe_slabWindowFinset]

/-- Coupled $f$-disturbed environment $\boldsymbol{\zeta}(\omega)$ on $\mathbb{Z}^d$
(`\label{zeta}`): equals `slabEta d ω x` on $V_d$ and $\omega(x, 1)$ off $V_d$. -/
noncomputable def slabZeta (d : ℕ) (ω : SiteConfig (d + 1)) : SiteConfig d := fun x ↦
  if x ∈ sublatticeVd d then slabEta d ω x else ω (Fin.snoc x 1)

theorem slabZeta_def (d : ℕ) (ω : SiteConfig (d + 1)) (x : Fin d → ℤ) :
    slabZeta d ω x =
      if x ∈ sublatticeVd d then slabEta d ω x else ω (Fin.snoc x 1) := rfl

@[simp]
theorem slabZeta_of_mem (d : ℕ) (ω : SiteConfig (d + 1)) {x : Fin d → ℤ}
    (hx : x ∈ sublatticeVd d) : slabZeta d ω x = slabEta d ω x := by
  rw [slabZeta_def]; split_ifs; rfl

@[simp]
theorem slabZeta_of_notMem (d : ℕ) (ω : SiteConfig (d + 1)) {x : Fin d → ℤ}
    (hx : x ∉ sublatticeVd d) : slabZeta d ω x = ω (Fin.snoc x 1) := by
  rw [slabZeta_def]; split_ifs; rfl

theorem slabEta_le_slabZeta (d : ℕ) (ω : SiteConfig (d + 1)) : slabEta d ω ≤ slabZeta d ω := by
  intro x
  by_cases hx : x ∈ sublatticeVd d
  · rw [slabZeta_of_mem d ω hx]
  · rw [slabZeta_of_notMem d ω hx, slabEta_def]
    cases ω (Fin.snoc x 1) <;> simp

private lemma measurable_bool_of_preimage_true {α : Type*} [MeasurableSpace α] {f : α → Bool}
    (hf : MeasurableSet (f ⁻¹' {true})) : Measurable f := fun s _ ↦ by
  have hcompl : f ⁻¹' {false} = (f ⁻¹' {true})ᶜ := by ext a; cases f a <;> simp
  by_cases hT : true ∈ s <;> by_cases hF : false ∈ s
  · rw [show f ⁻¹' s = Set.univ by
      ext a; simp only [Set.mem_preimage, Set.mem_univ, iff_true]
      cases ha : f a <;> [exact hF; exact hT]]
    exact MeasurableSet.univ
  · rw [show f ⁻¹' s = f ⁻¹' {true} by
      ext a; simp only [Set.mem_preimage, Set.mem_singleton_iff]
      cases ha : f a
      · simp [hF]
      · simp [hT]]
    exact hf
  · rw [show f ⁻¹' s = f ⁻¹' {false} by
      ext a; simp only [Set.mem_preimage, Set.mem_singleton_iff]
      cases ha : f a
      · simp [hF]
      · simp [hT], hcompl]
    exact hf.compl
  · rw [show f ⁻¹' s = ∅ by
      ext a; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      cases ha : f a
      · exact hF
      · exact hT]
    exact MeasurableSet.empty

theorem measurable_slabZeta (d : ℕ) : Measurable (slabZeta d) := by
  refine Measurable.of_eval fun x ↦ measurable_bool_of_preimage_true ?_
  by_cases hx : x ∈ sublatticeVd d
  · have heq : (fun ω : SiteConfig (d + 1) ↦ slabZeta d ω x) ⁻¹' {true} =
        {ω | ω (Fin.snoc x 1) = true} ∩
          ⋃ y ∈ slabWindowFinset x, {ω | ω (Fin.snoc y 2) = true} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, slabZeta_of_mem d ω hx,
        slabEta_eq_true_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion,
        exists_prop, ← Finset.mem_coe, coe_slabWindowFinset]
    rw [heq]
    exact ((measurableSet_singleton true).preimage (measurable_pi_apply _)).inter
      (Finset.measurableSet_biUnion _ fun y _ ↦
        (measurableSet_singleton true).preimage (measurable_pi_apply _))
  · have heq : (fun ω : SiteConfig (d + 1) ↦ slabZeta d ω x) ⁻¹' {true} =
        {ω | ω (Fin.snoc x 1) = true} := by
      ext ω; simp [slabZeta_of_notMem d ω hx]
    rw [heq]; exact (measurableSet_singleton true).preimage (measurable_pi_apply _)

private noncomputable def slabDepFinset (d : ℕ) (x : Fin d → ℤ) : Finset (Fin (d + 1) → ℤ) :=
  if x ∈ sublatticeVd d then
    insert (Fin.snoc x 1) ((slabWindowFinset x).image (fun y ↦ Fin.snoc y 2))
  else {Fin.snoc x 1}

private lemma disjoint_slabDepFinset {d : ℕ} {x x' : Fin d → ℤ} (hne : x ≠ x') :
    Disjoint (slabDepFinset d x : Set (Fin (d + 1) → ℤ)) (slabDepFinset d x') := by
  have h12 : ∀ a b : Fin d → ℤ, (Fin.snoc a (1 : ℤ) : Fin (d + 1) → ℤ) ≠ Fin.snoc b 2 :=
    fun a b h ↦ by
      have hlast := congr_fun h (Fin.last d)
      simp only [Fin.snoc_last] at hlast
      omega
  have h11 : ∀ {a b : Fin d → ℤ}, (Fin.snoc a (1 : ℤ) : Fin (d + 1) → ℤ) = Fin.snoc b 1 → a = b :=
    fun {a b} h ↦ by ext j; have := congr_fun h j.castSucc; simpa using this
  have h22 : ∀ {a b : Fin d → ℤ}, (Fin.snoc a (2 : ℤ) : Fin (d + 1) → ℤ) = Fin.snoc b 2 → a = b :=
    fun {a b} h ↦ by ext j; have := congr_fun h j.castSucc; simpa using this
  rw [Set.disjoint_left]; intro z hzx hzx'
  by_cases hx : x ∈ sublatticeVd d <;> by_cases hx' : x' ∈ sublatticeVd d
  · simp only [slabDepFinset, ite_eq_left_of_eq_true _ _ (eq_true hx),
      ite_eq_left_of_eq_true _ _ (eq_true hx'), Finset.coe_insert, Finset.coe_image,
      coe_slabWindowFinset, Set.mem_insert_iff, Set.mem_image] at hzx hzx'
    rcases hzx with rfl | ⟨y, hy, rfl⟩ <;> rcases hzx' with hEq | ⟨y', hy', hEq⟩
    · exact hne (h11 hEq)
    · exact h12 x y' hEq.symm
    · exact h12 x' y hEq.symm
    · have hyy' : y = y' := h22 hEq.symm
      exact Set.disjoint_left.mp (disjoint_slabWindow_of_mem_sublatticeVd hx hx' hne)
        hy (hyy' ▸ hy')
  · simp only [slabDepFinset, ite_eq_left_of_eq_true _ _ (eq_true hx),
      ite_eq_right_of_eq_false _ _ (eq_false hx'), Finset.coe_insert, Finset.coe_image,
      Finset.coe_singleton, Set.mem_insert_iff, Set.mem_image, Set.mem_singleton_iff] at hzx hzx'
    subst hzx'; rcases hzx with hEq | ⟨y, _, hEq⟩
    · exact hne (h11 hEq.symm)
    · exact h12 x' y hEq.symm
  · simp only [slabDepFinset, ite_eq_right_of_eq_false _ _ (eq_false hx),
      ite_eq_left_of_eq_true _ _ (eq_true hx'), Finset.coe_singleton, Finset.coe_insert,
      Finset.coe_image, Set.mem_singleton_iff, Set.mem_insert_iff, Set.mem_image] at hzx hzx'
    subst hzx; rcases hzx' with hEq | ⟨y', _, hEq⟩
    · exact hne (h11 hEq)
    · exact h12 x y' hEq.symm
  · simp only [slabDepFinset, ite_eq_right_of_eq_false _ _ (eq_false hx),
      ite_eq_right_of_eq_false _ _ (eq_false hx'), Finset.coe_singleton,
      Set.mem_singleton_iff] at hzx hzx'
    exact hne (h11 (hzx.symm.trans hzx'))

private lemma slabZeta_dependsOn_slabDepFinset (d : ℕ) (x : Fin d → ℤ) :
    ∀ {ω₁ ω₂ : SiteConfig (d + 1)},
      (∀ z ∈ slabDepFinset d x, ω₁ z = ω₂ z) → slabZeta d ω₁ x = slabZeta d ω₂ x := by
  intro ω₁ ω₂ h
  by_cases hx : x ∈ sublatticeVd d
  · rw [slabZeta_of_mem d ω₁ hx, slabZeta_of_mem d ω₂ hx, slabEta_def, slabEta_def]
    have h1 : ω₁ (Fin.snoc x 1) = ω₂ (Fin.snoc x 1) := by
      refine h _ ?_; simp [slabDepFinset, hx]
    have h2 : (∃ y ∈ slabWindowFinset x, ω₁ (Fin.snoc y 2) = true) ↔
        (∃ y ∈ slabWindowFinset x, ω₂ (Fin.snoc y 2) = true) :=
      exists_congr fun y ↦ and_congr_right fun hy ↦ by
        have hy2 : ω₁ (Fin.snoc y 2) = ω₂ (Fin.snoc y 2) :=
          h _ (by simp [slabDepFinset, hx, hy])
        rw [hy2]
    rw [h1, show decide (∃ y ∈ slabWindowFinset x, ω₁ (Fin.snoc y 2) = true) =
        decide (∃ y ∈ slabWindowFinset x, ω₂ (Fin.snoc y 2) = true) from decide_eq_decide.mpr h2]
  · rw [slabZeta_of_notMem d ω₁ hx, slabZeta_of_notMem d ω₂ hx]
    exact h _ (by simp [slabDepFinset, hx])

private lemma dependsOn_eq_preimage_domRestrict {ι : Type*} {E : Set (ι → Bool)}
    {U : Set ι} (hdep : ∀ ω₁ ω₂ : ι → Bool, (∀ z ∈ U, ω₁ z = ω₂ z) → (ω₁ ∈ E ↔ ω₂ ∈ E)) :
    ∃ B : Set (U → Bool), (MeasurableSet E → MeasurableSet B) ∧ E = U.domRestrict ⁻¹' B := by
  classical
  let lift : (U → Bool) → (ι → Bool) := fun ξ z ↦ if hz : z ∈ U then ξ ⟨z, hz⟩ else false
  have hmeas : Measurable lift := by
    refine Measurable.of_eval fun z ↦ ?_
    by_cases hz : z ∈ U
    · have heq : (fun ξ : U → Bool ↦ lift ξ z) = fun ξ ↦ ξ ⟨z, hz⟩ :=
        funext fun ξ ↦ by simp [lift, hz]
      rw [heq]; exact measurable_pi_apply _
    · have heq : (fun ξ : U → Bool ↦ lift ξ z) = fun _ ↦ false :=
        funext fun ξ ↦ by simp [lift, hz]
      rw [heq]; exact measurable_const
  refine ⟨lift ⁻¹' E, fun hE ↦ hmeas hE, ?_⟩
  ext ω; exact hdep ω (lift (U.domRestrict ω)) fun z hz ↦ by simp [lift, hz]

private lemma singleSite_slabZeta_true (d : ℕ) (p : unitInterval) (x : Fin d → ℤ) :
    halfOrthantProb (d + 1) p {ω | slabZeta d ω x = true} =
      (toNNReal (disturbedProfile d p (slabEnhancement d p) x) : ℝ≥0∞) := by
  by_cases hx : x ∈ sublatticeVd d
  · rw [disturbedProfile_of_mem d p (slabEnhancement d p) hx]
    let E₁ : Set (SiteConfig (d + 1)) := {ω | ω (Fin.snoc x 1) = true}
    let E₂ : Set (SiteConfig (d + 1)) := {ω | ∃ y ∈ slabWindowFinset x, ω (Fin.snoc y 2) = true}
    have hEq : {ω : SiteConfig (d + 1) | slabZeta d ω x = true} = E₁ ∩ E₂ := by
      ext ω; simp only [Set.mem_ofPred_eq, slabZeta_of_mem d ω hx, slabEta_eq_true_iff, E₁, E₂,
        Set.mem_inter_iff, ← Finset.mem_coe, coe_slabWindowFinset]
    have hm1 : MeasurableSet E₁ := (measurableSet_singleton true).preimage (measurable_pi_apply _)
    have hm2 : MeasurableSet E₂ := by
      rw [show E₂ = ⋃ y ∈ slabWindowFinset x, {ω : SiteConfig (d + 1) | ω (Fin.snoc y 2) = true} by
        ext ω; simp [E₂]]
      exact Finset.measurableSet_biUnion _ fun y _ ↦
        (measurableSet_singleton true).preimage (measurable_pi_apply _)
    let U₁ : Set (Fin (d + 1) → ℤ) := {Fin.snoc x 1}
    let U₂ : Set (Fin (d + 1) → ℤ) := (Fin.snoc · 2) '' slabWindow x
    have hdisj : Disjoint U₁ U₂ := Set.disjoint_left.mpr fun z hz1 hz2 ↦ by
      rcases hz1 with rfl; rcases hz2 with ⟨y, _, hy⟩
      have hlast := congr_fun hy (Fin.last d)
      change snocLayer d 2 y (Fin.last d) = snocLayer d 1 x (Fin.last d) at hlast
      simp only [snocLayer_last] at hlast
      omega
    obtain ⟨B₁, hBm1, hpre1⟩ := dependsOn_eq_preimage_domRestrict (E := E₁) (U := U₁)
      fun ω₁ ω₂ h ↦ by simp only [E₁, Set.mem_ofPred_eq, h _ (Set.mem_singleton _)]
    obtain ⟨B₂, hBm2, hpre2⟩ := dependsOn_eq_preimage_domRestrict (E := E₂) (U := U₂)
      fun ω₁ ω₂ h ↦ by
        simp only [E₂, Set.mem_ofPred_eq]
        exact exists_congr fun y ↦ and_congr_right fun hy ↦ by
          rw [h _ ⟨y, (coe_slabWindowFinset x) ▸ hy, rfl⟩]
    have hmul : halfOrthantProb (d + 1) p (E₁ ∩ E₂) =
        halfOrthantProb (d + 1) p E₁ * halfOrthantProb (d + 1) p E₂ := by
      rw [hpre1, hpre2, halfOrthantProb_def, bernoulliHomMeasure_def]
      exact (indepFun_domRestrict_bernoulliProdMeasure _ hdisj).measure_inter_preimage_eq_mul
        B₁ B₂ (hBm1 hm1) (hBm2 hm2)
    have hE₁ : halfOrthantProb (d + 1) p E₁ = (toNNReal p : ℝ≥0∞) := by
      rw [halfOrthantProb_def, bernoulliHomMeasure_def]; exact bernoulliProdMeasure_eval_true _ _
    have hE₂_compl : halfOrthantProb (d + 1) p (E₂ᶜ) =
        (toNNReal (unitInterval.symm p) : ℝ≥0∞) ^ (d + 1) := by
      have heq_c : E₂ᶜ =
          {ω : SiteConfig (d + 1) | ∀ y ∈ slabWindowFinset x, ω (Fin.snoc y 2) = false} := by
        ext ω; simp [E₂]
      let e := (Equiv.cast (congrArg Fin (card_slabWindowFinset x).symm)).trans
        (slabWindowFinset x).equivFin.symm
      let f : Fin (d + 1) → Fin (d + 1) → ℤ := fun j ↦ Fin.snoc (e j).1 2
      have hf : Function.Injective f := fun j₁ j₂ h ↦ e.injective <| Subtype.ext <| by
        ext r; have := congr_fun h r.castSucc; simpa [f] using this
      have hset : E₂ᶜ = {ω : SiteConfig (d + 1) | ∀ j : Fin (d + 1), ω (f j) = false} := by
        rw [heq_c]; ext ω; simp only [Set.mem_ofPred_eq]
        refine ⟨fun h j ↦ h _ (e j).2, fun h y hy ↦ ?_⟩
        obtain ⟨j, hj⟩ := e.surjective ⟨y, hy⟩
        simpa [f, hj] using h j
      rw [hset]; exact bernoulliHomMeasure_all_false_fin p f hf
    have hreal : (halfOrthantProb (d + 1) p).real (E₁ ∩ E₂) = (slabEnhancement d p : ℝ) := by
      have h1 : (halfOrthantProb (d + 1) p).real E₁ = (p : ℝ) := by
        rw [measureReal_def, hE₁]; simp
      have h2 : (halfOrthantProb (d + 1) p).real E₂ = 1 - (1 - (p : ℝ)) ^ (d + 1) := by
        have hcompl := probReal_compl_eq_one_sub (μ := halfOrthantProb (d + 1) p) hm2
        have hcr : (halfOrthantProb (d + 1) p).real (E₂ᶜ) = (1 - (p : ℝ)) ^ (d + 1) := by
          rw [measureReal_def, hE₂_compl, ENNReal.toReal_pow]; simp
        linarith
      rw [measureReal_def, hmul, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, h1, h2,
        slabEnhancement_coe]
    rw [hEq, ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.coe_ne_top,
      ← measureReal_def, hreal, ENNReal.coe_toReal, coe_toNNReal]
  · rw [disturbedProfile_of_notMem d p (slabEnhancement d p) hx]
    have hEq : {ω : SiteConfig (d + 1) | slabZeta d ω x = true} =
        {ω : SiteConfig (d + 1) | ω (Fin.snoc x 1) = true} := by
      ext ω; simp [slabZeta_of_notMem d ω hx]
    rw [hEq, halfOrthantProb_def, bernoulliHomMeasure_def]
    exact bernoulliProdMeasure_eval_true _ _

private lemma singleSite_slabZeta_law (d : ℕ) (p : unitInterval) (x : Fin d → ℤ) (A : Set Bool) :
    halfOrthantProb (d + 1) p {ω | slabZeta d ω x ∈ A} =
      bernoulliMeasure true false (disturbedProfile d p (slabEnhancement d p) x) A := by
  let q := disturbedProfile d p (slabEnhancement d p) x
  have hT : halfOrthantProb (d + 1) p {ω | slabZeta d ω x = true} = (toNNReal q : ℝ≥0∞) :=
    singleSite_slabZeta_true d p x
  have hmT : MeasurableSet {ω : SiteConfig (d + 1) | slabZeta d ω x = true} :=
    (measurableSet_singleton true).preimage ((measurable_pi_apply x).comp (measurable_slabZeta d))
  have hF : halfOrthantProb (d + 1) p {ω | slabZeta d ω x = false} =
      (toNNReal (unitInterval.symm q) : ℝ≥0∞) := by
    have hcompl : {ω : SiteConfig (d + 1) | slabZeta d ω x = false} =
        {ω : SiteConfig (d + 1) | slabZeta d ω x = true}ᶜ := by
      ext ω; cases slabZeta d ω x <;> simp
    have hcr := probReal_compl_eq_one_sub (μ := halfOrthantProb (d + 1) p) hmT
    rw [← hcompl] at hcr
    have hTr : (halfOrthantProb (d + 1) p).real {ω | slabZeta d ω x = true} = (q : ℝ) := by
      rw [measureReal_def, hT]; simp
    have hFr : (halfOrthantProb (d + 1) p).real {ω | slabZeta d ω x = false} = 1 - (q : ℝ) := by
      linarith
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.coe_ne_top,
      ← measureReal_def, hFr, ENNReal.coe_toReal, coe_toNNReal, unitInterval.coe_symm_eq]
  by_cases hA_t : true ∈ A <;> by_cases hA_f : false ∈ A
  · have h1 : {ω : SiteConfig (d + 1) | slabZeta d ω x ∈ A} = Set.univ := by
      ext ω; cases h : slabZeta d ω x <;> simp [h, hA_t, hA_f]
    rw [h1, measure_univ,
      bernoulliMeasure_apply_of_mem_of_mem q (MeasurableSet.of_discrete) hA_t hA_f]
  · have h1 : {ω : SiteConfig (d + 1) | slabZeta d ω x ∈ A} =
        {ω : SiteConfig (d + 1) | slabZeta d ω x = true} := by
      ext ω; cases h : slabZeta d ω x <;> simp [h, hA_t, hA_f]
    rw [h1, hT, bernoulliMeasure_apply_of_mem_of_notMem q (MeasurableSet.of_discrete) hA_t hA_f]
  · have h1 : {ω : SiteConfig (d + 1) | slabZeta d ω x ∈ A} =
        {ω : SiteConfig (d + 1) | slabZeta d ω x = false} := by
      ext ω; cases h : slabZeta d ω x <;> simp [h, hA_t, hA_f]
    rw [h1, hF, bernoulliMeasure_apply_of_notMem_of_mem q (MeasurableSet.of_discrete) hA_t hA_f]
  · have h1 : {ω : SiteConfig (d + 1) | slabZeta d ω x ∈ A} = ∅ := by
      ext ω; cases h : slabZeta d ω x <;> simp [h, hA_t, hA_f]
    rw [h1, measure_empty,
      bernoulliMeasure_apply_of_notMem_of_notMem q (MeasurableSet.of_discrete) hA_t hA_f]

/-- Pushing `halfOrthantProb (d + 1) p` forward along `slabZeta d` yields the disturbed
Bernoulli product measure `disturbedProb d p (slabEnhancement d p)`. -/
theorem map_slabZeta_halfOrthantProb (d : ℕ) (p : unitInterval) :
    (halfOrthantProb (d + 1) p).map (slabZeta d) =
      disturbedProb d p (slabEnhancement d p) := by
  rw [disturbedProb_def, bernoulliProdMeasure_def]
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  rw [Measure.map_apply (measurable_slabZeta d)
    (MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i)]
  change (halfOrthantProb (d + 1) p) {ω : SiteConfig (d + 1) | ∀ x ∈ s, slabZeta d ω x ∈ t x} =
    ∏ i ∈ s, bernoulliMeasure true false (disturbedProfile d p (slabEnhancement d p) i) (t i)
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hxs ih =>
    have hsplit : {ω : SiteConfig (d + 1) | ∀ y ∈ insert x s, slabZeta d ω y ∈ t y} =
        {ω : SiteConfig (d + 1) | slabZeta d ω x ∈ t x} ∩
          {ω : SiteConfig (d + 1) | ∀ y ∈ s, slabZeta d ω y ∈ t y} := by
      ext ω; simp
    have hm1 : MeasurableSet {ω : SiteConfig (d + 1) | slabZeta d ω x ∈ t x} :=
      (ht x).preimage ((measurable_pi_apply x).comp (measurable_slabZeta d))
    have hm2 : MeasurableSet {ω : SiteConfig (d + 1) | ∀ y ∈ s, slabZeta d ω y ∈ t y} := by
      rw [show {ω : SiteConfig (d + 1) | ∀ y ∈ s, slabZeta d ω y ∈ t y} =
          ⋂ y ∈ s, {ω : SiteConfig (d + 1) | slabZeta d ω y ∈ t y} by ext ω; simp]
      exact Finset.measurableSet_biInter s fun y _ ↦
        (ht y).preimage ((measurable_pi_apply y).comp (measurable_slabZeta d))
    let U₁ : Set (Fin (d + 1) → ℤ) := (slabDepFinset d x : Set (Fin (d + 1) → ℤ))
    let U₂ : Set (Fin (d + 1) → ℤ) := (s.biUnion (slabDepFinset d) : Set (Fin (d + 1) → ℤ))
    have hdisj : Disjoint U₁ U₂ := by
      rw [Set.disjoint_left]; intro z hz1 hz2
      simp only [U₂, Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe] at hz2
      rcases hz2 with ⟨y, hys, hzy⟩
      have hxy : x ≠ y := fun h ↦ hxs (h ▸ hys)
      exact Set.disjoint_left.mp (disjoint_slabDepFinset hxy) hz1 hzy
    obtain ⟨B₁, hBm1, hpre1⟩ := dependsOn_eq_preimage_domRestrict
      (E := {ω : SiteConfig (d + 1) | slabZeta d ω x ∈ t x}) (U := U₁) fun ω₁ ω₂ h ↦ by
        simp only [Set.mem_ofPred_eq]
        rw [slabZeta_dependsOn_slabDepFinset d x fun z hz ↦ h z (Finset.mem_coe.mpr hz)]
    obtain ⟨B₂, hBm2, hpre2⟩ := dependsOn_eq_preimage_domRestrict
      (E := {ω : SiteConfig (d + 1) | ∀ y ∈ s, slabZeta d ω y ∈ t y}) (U := U₂)
      fun ω₁ ω₂ h ↦ by
        simp only [Set.mem_ofPred_eq]
        refine forall₂_congr fun y hy ↦ ?_
        rw [slabZeta_dependsOn_slabDepFinset d y fun z hz ↦
          h z (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨y, hy, hz⟩))]
    have hmul : halfOrthantProb (d + 1) p
        ({ω | slabZeta d ω x ∈ t x} ∩ {ω | ∀ y ∈ s, slabZeta d ω y ∈ t y}) =
        halfOrthantProb (d + 1) p {ω | slabZeta d ω x ∈ t x} *
          halfOrthantProb (d + 1) p {ω | ∀ y ∈ s, slabZeta d ω y ∈ t y} := by
      rw [hpre1, hpre2, halfOrthantProb_def, bernoulliHomMeasure_def]
      exact (indepFun_domRestrict_bernoulliProdMeasure _ hdisj).measure_inter_preimage_eq_mul
        B₁ B₂ (hBm1 hm1) (hBm2 hm2)
    rw [hsplit, hmul, ih, singleSite_slabZeta_law, Finset.prod_insert hxs]

/-- **Proposition `slabstrictinequality`**: for $d \ge 1$ and $f(p) = p(1 - (1 - p)^{d+1})$,
$p_c(f, d) \le p_c^{\{1, 2\}}(d)$. -/
theorem disturbedPc_slabEnhancement_le_slabPc {d : ℕ} (hd : 1 ≤ d) :
    disturbedPc d (slabEnhancement d) ≤ slabPc d := by
  have : NeZero d := ⟨by omega⟩
  rw [disturbedPc_def]
  refine csSup_le ⟨0, (0 : unitInterval).2, ?_⟩ ?_
  · have hpos0 : (disturbedProb d 0 (slabEnhancement d 0)).real (halfOrthantFullEvent d 0) = 1 := by
      have h0 : disturbedProb d 0 (slabEnhancement d 0) = halfOrthantProb d 0 := by
        rw [slabEnhancement_zero, disturbedProb_diag]
      rw [h0, halfOrthantProb_def, bernoulliHomMeasure_zero, measureReal_def,
        Measure.dirac_apply' _ (measurableSet_halfOrthantFullEvent d 0)]
      simp [Set.indicator_of_mem (all_false_mem_halfOrthantFullEvent d)]
    change 0 < (disturbedProb d 0 (slabEnhancement d 0)).real (halfOrthantFullEvent d 0)
    linarith [hpos0]
  · rintro p ⟨hp, hpos⟩
    by_contra! hpc_lt
    let pu : unitInterval := ⟨p, hp⟩
    rcases lt_or_eq_of_le hp.2 with hp1 | rfl
    · have hae := ae_slabBoundary_terraces hd (p := pu) hpc_lt hp1
      have hnull : halfOrthantProb (d + 1) pu (slabZeta d ⁻¹' halfOrthantFullEvent d 0) = 0 := by
        rw [show slabZeta d ⁻¹' halfOrthantFullEvent d 0 =
            {ω : SiteConfig (d + 1) | ¬ (slabZeta d ω ∉ halfOrthantFullEvent d 0)} by
          ext ω; simp, ← ae_iff]
        filter_upwards [hae] with ω hω
        obtain ⟨T₁, _, hT₁, _, hi, hii, hiii1, _, _, _, hvi⟩ := hω (slabOrigin d)
          (slabOrigin_mem_slabSet d)
        have hT1_sub : T₁ ⊆ omega1 (slabZeta d ω) := fun u hu ↦ by
          have h1 : ω (Fin.snoc u 1) = true := hii (Or.inl ⟨u, hu, rfl⟩)
          have hvi' := hvi (snocLayer d 1 u) ⟨u, hu, rfl⟩
          rw [snocLayer_one_add_slabStepWindow] at hvi'
          obtain ⟨_, ⟨v, hv, rfl⟩, hy1⟩ := hvi'
          rw [snocLayer_def] at hy1
          have heta : slabEta d ω u = true :=
            (slabEta_eq_true_iff d ω u).mpr ⟨h1, v, hv, hy1⟩
          have hle := slabEta_le_slabZeta d ω u
          rw [heta] at hle
          rw [mem_omega1]
          cases hzu : slabZeta d ω u
          · rw [hzu] at hle; exact Bool.le_iff_imp.mp hle rfl
          · rfl
        have h0_uc : (0 : Fin d → ℤ) ∈ upperClosureZ T₁ := by
          have h0_slab : slabOrigin d ∈ upperClosureZ (snocLayer d 1 '' T₁) ∩ slabLayer d 1 := by
            rw [hiii1]
            exact ⟨self_mem_halfOrthantClusterIn _ ω _, slabOrigin_mem_slabLayer_one d⟩
          rw [upperClosureZ_snocLayer_inter_slabLayer] at h0_slab
          rcases h0_slab with ⟨z, hz, hz0⟩
          have hz_eq : z = 0 := by
            ext j; have := congr_fun hz0 j.castSucc
            simpa [snocLayer_castSucc, slabOrigin_def, Fin.castSucc_ne_last] using this
          rwa [← hz_eq]
        have hcl_sub := halfOrthantCluster_subset_upperClosureZ_of_terrace hT₁ hT1_sub h0_uc
        intro hfull
        obtain ⟨k, hk⟩ := hT₁.isSaturated 0 (0 : Fin d)
        obtain ⟨j, hj⟩ := hT₁.exists_sub_stdBasis_notMem_upperClosureZ hk
        exact hj (hcl_sub (by rw [mem_halfOrthantFullEvent.mp hfull]; trivial))
      have hth0 : disturbedTheta d pu (slabEnhancement d pu) = 0 := by
        rw [disturbedTheta_def, ← map_slabZeta_halfOrthantProb, measureReal_def,
          Measure.map_apply (measurable_slabZeta d) (measurableSet_halfOrthantFullEvent d 0),
          hnull, ENNReal.toReal_zero]
      change 0 < disturbedTheta d pu (slabEnhancement d pu) at hpos
      linarith
    · have h0 : disturbedTheta d 1 (slabEnhancement d 1) = 0 := by
        have hprob1 : disturbedProb d 1 (slabEnhancement d 1) = halfOrthantProb d 1 := by
          rw [slabEnhancement_one, disturbedProb_diag]
        have hnot : (fun _ : Fin d → ℤ ↦ true) ∉ halfOrthantFullEvent d 0 := by
          intro hfull
          have hge0 :
              ∀ y ∈ halfOrthantCluster (fun _ : Fin d → ℤ ↦ true) 0, (0 : Fin d → ℤ) ≤ y := by
            intro y hy; induction hy with
            | refl => exact le_rfl
            | @tail u v _ hstep ih =>
              have hs := hstep; rw [envStep_def] at hs
              simp only [↓reduceIte, mem_posDirs] at hs
              rcases hs with ⟨j, hj⟩
              have hv : v = u + stdBasis j := by
                rw [← sub_add_cancel v u, hj, add_comm, ← stdBasis_def]
              exact ih.trans (hv ▸ le_add_stdBasis u j)
          have hmem : -stdBasis (0 : Fin d) ∈ halfOrthantCluster (fun _ ↦ true) 0 := by
            rw [mem_halfOrthantFullEvent.mp hfull]; trivial
          have hle := hge0 _ hmem (0 : Fin d)
          simp only [Pi.zero_apply, Pi.neg_apply, stdBasis_apply, ↓reduceIte] at hle
          omega
        rw [disturbedTheta_def, hprob1, halfOrthantProb_def, bernoulliHomMeasure_one,
          measureReal_def, Measure.dirac_apply' _ (measurableSet_halfOrthantFullEvent d 0)]
        simp [Set.indicator_of_notMem hnot]
      change 0 < disturbedTheta d 1 (slabEnhancement d 1) at hpos
      linarith

end SlabCouplingAndStrictInequality

/-! ### Main Theorem: Strict Dimension Monotonicity (`thm:p_c`) -/

section MainTheorem

/-- In dimension $d = 1$, the critical value satisfies $p_c(1) = 0$. -/
theorem halfOrthantPc_one_eq_zero : halfOrthantPc 1 = 0 := by
  have hfull0 : halfOrthantProb 1 0 (halfOrthantFullEvent 1 0) = 1 := by
    rw [halfOrthantProb_def, bernoulliHomMeasure_zero,
      Measure.dirac_apply' _ (measurableSet_halfOrthantFullEvent 1 0)]
    simp [Set.indicator_of_mem (all_false_mem_halfOrthantFullEvent 1)]
  have hpos0 : 0 < (halfOrthantProb 1 0).real (halfOrthantFullEvent 1 0) := by
    rw [measureReal_def, hfull0]; simp
  have hnonneg : 0 ≤ halfOrthantPc 1 :=
    le_csSup ⟨1, fun _ ⟨hq, _⟩ ↦ hq.2⟩ ⟨(0 : unitInterval).2, hpos0⟩
  have hle0 : halfOrthantPc 1 ≤ 0 := by
    rw [halfOrthantPc_def]; refine csSup_le ⟨0, (0 : unitInterval).2, hpos0⟩ ?_
    rintro p ⟨hp, hpos⟩; by_contra! hgt
    let pu : unitInterval := ⟨p, hp⟩
    have hsub : halfOrthantFullEvent 1 0 ⊆ {ω : SiteConfig 1 | ω 0 = false} := by
      intro ω hfull
      by_contra hnot
      have ht : ω 0 = true := by cases h : ω 0 <;> simp_all
      have hnonneg_cl : ∀ y ∈ halfOrthantCluster ω 0, 0 ≤ y 0 := by
        intro y hy; induction hy with
        | refl => exact le_rfl
        | @tail u v _ hstep ih =>
          have hs := hstep; rw [envStep_def] at hs
          by_cases hu0 : u = 0
          · subst hu0; rw [ht] at hs; simp only [↓reduceIte, mem_posDirs] at hs
            rcases hs with ⟨j, hj⟩; fin_cases j
            have := congr_fun hj 0; simp at this; omega
          · have hu_pos : 1 ≤ u 0 := by
              have hne0 : u 0 ≠ 0 := fun h ↦ hu0 (funext fun j ↦ by fin_cases j; exact h)
              omega
            cases hωu : ω u <;> rw [hωu] at hs
            · simp only [Bool.false_eq_true, ↓reduceIte, mem_allDirs, mem_posDirs,
                mem_negDirs] at hs
              rcases hs with ⟨j, hj⟩ | ⟨j, hj⟩ <;> fin_cases j <;>
                (have := congr_fun hj 0; simp at this; omega)
            · simp only [↓reduceIte, mem_posDirs] at hs
              rcases hs with ⟨j, hj⟩; fin_cases j
              have := congr_fun hj 0; simp at this; omega
      have hmem : -stdBasis (0 : Fin 1) ∈ halfOrthantCluster ω 0 := by
        rw [mem_halfOrthantFullEvent.mp hfull]; trivial
      have h0 := hnonneg_cl _ hmem
      simp only [Pi.neg_apply, stdBasis_apply, ↓reduceIte] at h0
      omega
    have hle : halfOrthantProb 1 pu (halfOrthantFullEvent 1 0) ≤
        halfOrthantProb 1 pu {ω : SiteConfig 1 | ω 0 = false} := measure_mono hsub
    have hnot1 : halfOrthantProb 1 pu (halfOrthantFullEvent 1 0) ≠ 1 := fun h1 ↦ by
      rw [h1, halfOrthantProb_def, bernoulliHomMeasure_def, bernoulliProdMeasure_eval_false] at hle
      have hle_r : (1 : ℝ) ≤ 1 - p := by
        have := ENNReal.toReal_mono ENNReal.coe_ne_top hle
        simpa [unitInterval.coe_symm_eq] using this
      linarith
    have h0 := (halfOrthantProb_fullEvent_eq_zero_or_one (d := 1) le_rfl pu 0).resolve_right hnot1
    have h0r : (halfOrthantProb 1 pu).real (halfOrthantFullEvent 1 0) = 0 := by
      rw [measureReal_def, h0, ENNReal.toReal_zero]
    change 0 < (halfOrthantProb 1 pu).real (halfOrthantFullEvent 1 0) at hpos
    linarith
  exact le_antisymm hle0 hnonneg

/-- **Theorem `thm:p_c` (half-orthant model)**: for every $d \ge 1$ (generalizing $d \ge 2$),
$p_c(d) < p_c(d + 1)$. -/
theorem halfOrthantPc_lt_succ {d : ℕ} (hd : 1 ≤ d) :
    halfOrthantPc d < halfOrthantPc (d + 1) := by
  by_cases hd2 : 2 ≤ d
  · exact lt_of_lt_of_le
      (halfOrthantPc_lt_disturbedPc hd2 (continuous_slabEnhancement d)
        (fun _ hp0 hp1 ↦ slabEnhancement_lt d hp0 hp1))
      ((disturbedPc_slabEnhancement_le_slabPc hd).trans (slabPc_le_halfOrthantPc_succ hd))
  · have hd1 : d = 1 := by omega
    subst hd1
    rw [halfOrthantPc_one_eq_zero]
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 12) one_twelfth_le_halfOrthantPc_two

/-- **Theorem `thm:p_c` (orthant model)**: for every $d \ge 1$ (generalizing $d \ge 2$),
$p_c^{\mathrm{orthant}}(d) < p_c^{\mathrm{orthant}}(d + 1)$. -/
theorem orthantPc_lt_succ {d : ℕ} (hd : 1 ≤ d) : orthantPc d < orthantPc (d + 1) := by
  rw [orthantPc_eq_halfOrthantPc, orthantPc_eq_halfOrthantPc]
  exact halfOrthantPc_lt_succ hd

/-- Strict dimension monotonicity across arbitrary dimensions $1 \le d_1 < d_2$ for the
half-orthant model. -/
theorem halfOrthantPc_strictMono {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hlt : d₁ < d₂) :
    halfOrthantPc d₁ < halfOrthantPc d₂ := by
  induction d₂ with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hk | rfl
    · exact (ih hk).trans (halfOrthantPc_lt_succ (by omega))
    · exact halfOrthantPc_lt_succ hd₁

/-- Strict dimension monotonicity across arbitrary dimensions $1 \le d_1 < d_2$ for the orthant
model. -/
theorem orthantPc_strictMono {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hlt : d₁ < d₂) :
    orthantPc d₁ < orthantPc d₂ := by
  rw [orthantPc_eq_halfOrthantPc, orthantPc_eq_halfOrthantPc]
  exact halfOrthantPc_strictMono hd₁ hlt

end MainTheorem

/-! ### Concrete Non-Vacuity Witness on $\mathbb{Z}^2$ / $S^{\{1, 2\}} \subset \mathbb{Z}^3$ -/

section ConcreteWitness

/-- Concrete intended-domain witness in dimension $2$: verifies `slabEnhancement 2` at $1/2$ and
the full strict inequality chain $0 < p_c(2) < p_c(f, 2) \le p_c^{\{1, 2\}}(2) \le p_c(3) < 1$ and
$p_c^{\mathrm{orthant}}(2) < p_c^{\mathrm{orthant}}(3)$. -/
theorem slabComparison_witness_fin2 :
    let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    (slabEnhancement 2 half : ℝ) = 7 / 16 ∧
      (slabEnhancement 2 half : ℝ) < (half : ℝ) ∧
      0 < halfOrthantPc 2 ∧
      halfOrthantPc 2 < disturbedPc 2 (slabEnhancement 2) ∧
      disturbedPc 2 (slabEnhancement 2) ≤ slabPc 2 ∧
      slabPc 2 ≤ halfOrthantPc 3 ∧
      halfOrthantPc 3 < 1 ∧
      orthantPc 2 < orthantPc 3 := by
  intro half
  refine ⟨by norm_num [half, slabEnhancement_coe], slabEnhancement_lt 2 (by norm_num) (by norm_num),
    halfOrthantPc_pos le_rfl,
    halfOrthantPc_lt_disturbedPc le_rfl (continuous_slabEnhancement 2)
      (fun _ hp0 hp1 ↦ slabEnhancement_lt 2 hp0 hp1),
    disturbedPc_slabEnhancement_le_slabPc (by omega),
    slabPc_le_halfOrthantPc_succ (by omega),
    halfOrthantPc_lt_one (by omega),
    orthantPc_lt_succ (by omega)⟩

end ConcreteWitness

end Papers.arxiv_2208_13115
