module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander O. Ivanov and Alexey A. Tuzhilin, "Calculating Gromov-Hausdorff Distance by means of
Borsuk Number", arXiv:2203.04030 (https://arxiv.org/abs/2203.04030, 2022). Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Geometry.Metric.GromovHausdorffCloud.Basic
public import PaperLib.Geometry.Metric.GromovHausdorffCloud.Cloud
public import PaperLib.Geometry.Metric.GromovHausdorffCloud.HausdorffGeodesic
public import Mathlib.Order.Setoid.Partition
public import Mathlib.Topology.EMetricSpace.Weak

/-!
# Partition Diameters, Block-Correspondence Distortion, Dilations, and Gromov–Hausdorff Bounds

This module formalizes indexed-partition diameters, set-to-set infimum and supremum distances,
the exact distortion formula for block-product correspondences associated with pairs of indexed
partitions, metric dilations $\lambda X$ for $\lambda \ge 0$ (collapsing to a singleton space at
$\lambda = 0$), and fundamental exact formulas, diameter bounds, geodesic-variation identities, and
homothety scaling laws for the realization Gromov–Hausdorff distance.

## Main declarations

- `Papers.arxiv_2203_04030.partitionEDiam`, `Papers.arxiv_2203_04030.partitionDiam`,
  `Papers.arxiv_2203_04030.partitionDiam_eq_iSup_diam`: extended and real supremum of block
  diameters of an indexed family of subsets.
- `Papers.arxiv_2203_04030.setInfEDist`, `Papers.arxiv_2203_04030.setInfDist`,
  `Papers.arxiv_2203_04030.setSupEDist`, `Papers.arxiv_2203_04030.setSupDist`: extended and real
  infimum $|AB|$ and supremum $|AB|'$ distances between subsets of a pseudometric space, with
  self-distance, diameter, `sInf`, and `sSup` characterizations.
- `Papers.arxiv_2203_04030.isCorrespondence_iUnion_prod_of_indexedPartition`,
  `Papers.arxiv_2203_04030.edistortion_iUnion_prod_eq`,
  `Papers.arxiv_2203_04030.edistortion_iUnion_prod_eq_max_offDiag`,
  `Papers.arxiv_2203_04030.distortion_iUnion_prod_eq`,
  `Papers.arxiv_2203_04030.distortion_iUnion_prod_eq_max_offDiag`: exact extended and real
  distortion formulas and block-diameter lower bounds for correspondences
  $\bigcup_{i \in I} X_i \times Y_i$.
- `Papers.arxiv_2203_04030.DilatedSpace`, `Papers.arxiv_2203_04030.DilatedSpace.mkOf`,
  `Papers.arxiv_2203_04030.DilatedSpace.isometryEquivScaledMetric`,
  `Papers.arxiv_2203_04030.DilatedSpace.equiv`,
  `Papers.arxiv_2203_04030.DilatedSpace.card_eq`,
  `Papers.arxiv_2203_04030.DilatedSpace.isometryEquivPUnit`,
  `Papers.arxiv_2203_04030.DilatedSpace.ediam_univ`,
  `Papers.arxiv_2203_04030.DilatedSpace.diam_univ`: metric space $\lambda X$ obtained by
  multiplying distances by $\lambda > 0$ and collapsing to a singleton at $\lambda = 0$.
- `Papers.arxiv_2203_04030.realizationEGHDist_punit_left`,
  `Papers.arxiv_2203_04030.edist_ediam_div_two_le_realizationEGHDist`,
  `Papers.arxiv_2203_04030.realizationEGHDist_le_half_max_ediam`,
  `Papers.arxiv_2203_04030.realizationEGHDist_lt_top_of_boundedSpace`,
  `Papers.arxiv_2203_04030.realizationEGHDist_dilatedSpace_self`,
  `Papers.arxiv_2203_04030.eVariationOn_homothety_Icc`,
  `Papers.arxiv_2203_04030.realizationEGHDist_dilatedSpace_mul`,
  `Papers.arxiv_2203_04030.exists_ofReal_realizationEGHDist_dilatedSpace_mul`: exact
  Gromov–Hausdorff distance to a singleton, diameter bounds, dilation self-distance and
  shortest-curve variation, and scaling.

## Source correspondence

- `main.tex` lines 367–374 (partition diameter and $|AB|$, $|AB|'$):
  `partitionEDiam`, `partitionDiam`, `partitionDiam_eq_iSup_diam`, `setInfEDist`, `setInfDist`,
  `setSupEDist`, `setSupDist`, `setInfDist_eq_sInf`, `setSupDist_eq_sSup`,
  `setInfEDist_self_of_nonempty`, `setInfDist_self_of_nonempty`, `setSupEDist_self_eq_ediam`,
  `setSupDist_self_eq_diam`, `partitionEDiam_eq_iSup_setSupEDist`,
  `partitionDiam_eq_iSup_setSupDist`
- : `isCorrespondence_iUnion_prod_of_indexedPartition`,
  `partitionEDiam_left_le_edistortion_iUnion_prod`,
  `partitionEDiam_right_le_edistortion_iUnion_prod`,
  `partitionDiam_left_le_distortion_iUnion_prod`,
  `partitionDiam_right_le_distortion_iUnion_prod`, `edistortion_iUnion_prod_eq`,
  `edistortion_iUnion_prod_eq_max_offDiag`, `distortion_iUnion_prod_eq`,
  `distortion_iUnion_prod_eq_max_offDiag`
- : `realizationEGHDist_punit_left`, `realizationEGHDist_punit_right`,
  `realizationEGHDist_punit_left_toReal`, `realizationEGHDist_punit_right_toReal`
- : `edist_ediam_div_two_le_realizationEGHDist`,
  `abs_diam_sub_div_two_le_realizationEGHDist_toReal`
- : `realizationEGHDist_le_half_max_ediam`,
  `realizationEGHDist_toReal_le_half_max_diam`, `realizationEGHDist_lt_top_of_boundedSpace`
- `main.tex` line 415 (metric dilation $\lambda X$): `DilatedSpace`,
  `DilatedSpace.mkOf`, `DilatedSpace.dist_mkOf`, `DilatedSpace.surjective_mkOf`,
  `DilatedSpace.isometryEquivScaledMetric`, `DilatedSpace.equiv`, `DilatedSpace.card_eq`,
  `DilatedSpace.isometryEquivPUnit`, `DilatedSpace.ediam_univ`, `DilatedSpace.diam_univ`,
  `correspondenceEGHDist_dilatedSpace_left`, `correspondenceEGHDist_dilatedSpace_right`
- : `realizationEGHDist_dilatedSpace_self`,
  `realizationEGHDist_dilatedSpace_self_toReal`, `eVariationOn_homothety_Icc`,
  `boundedGHCloudMkOfBounded`, `eVariationOn_boundedGHCloudMkOfBounded_dilatedSpace_Icc`
- : `realizationEGHDist_dilatedSpace_mul`,
  `exists_ofReal_realizationEGHDist_dilatedSpace_mul`, `realizationEGHDist_dilatedSpace_toReal_mul`

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open scoped Cardinal ENNReal NNReal

universe u v

namespace Papers.arxiv_2203_04030

open Metric

/-! ### Partition Diameters and Set-to-Set Infimum/Supremum Distances -/

section PartitionAndSetDistances
variable {I : Type*} {X : Type*} [PseudoMetricSpace X]

/-- Extended diameter $\sup_{i \in I} \mathrm{ediam}(D_i) \in [0, \infty]$ of an indexed family
of subsets $D : I \to \mathcal{P}(X)$. -/
def partitionEDiam (D : I → Set X) : ℝ≥0∞ := ⨆ i, ediam (D i)
/-- Equational unfolding of `partitionEDiam`. -/
theorem partitionEDiam_def (D : I → Set X) : partitionEDiam D = ⨆ i, ediam (D i) := rfl

/-- Real diameter $\mathrm{diam}(D) = (\mathrm{partitionEDiam}(D)).\mathrm{toReal} \in \mathbb{R}$
of an indexed family of subsets $D : I \to \mathcal{P}(X)$. -/
def partitionDiam (D : I → Set X) : ℝ := (partitionEDiam D).toReal
/-- Equational unfolding of `partitionDiam`. -/
theorem partitionDiam_def (D : I → Set X) : partitionDiam D = (partitionEDiam D).toReal := rfl

/-- Every block of an indexed family has extended diameter at most `partitionEDiam D`. -/
theorem ediam_le_partitionEDiam (D : I → Set X) (i : I) : ediam (D i) ≤ partitionEDiam D :=
  le_iSup (fun j ↦ ediam (D j)) i

/-- `partitionEDiam D` never exceeds `ediam Set.univ`. -/
theorem partitionEDiam_le_ediam_univ (D : I → Set X) :
    partitionEDiam D ≤ ediam (Set.univ : Set X) :=
  iSup_le fun i ↦ ediam_mono (Set.subset_univ (D i))

/-- `partitionDiam D` is always nonnegative. -/
theorem partitionDiam_nonneg (D : I → Set X) : 0 ≤ partitionDiam D := ENNReal.toReal_nonneg

/-- Extended infimum distance $|AB| = \inf_{a \in A, b \in B} \mathrm{edist}(a, b) \in [0, \infty]$
between $A, B \subseteq X$. -/
def setInfEDist (A B : Set X) : ℝ≥0∞ := ⨅ a ∈ A, ⨅ b ∈ B, edist a b
/-- Equational unfolding of `setInfEDist`. -/
theorem setInfEDist_def (A B : Set X) : setInfEDist A B = ⨅ a ∈ A, ⨅ b ∈ B, edist a b := rfl

/-- Real infimum distance $|AB| = (\mathrm{setInfEDist}(A, B)).\mathrm{toReal} \in \mathbb{R}$
between $A, B \subseteq X$. -/
def setInfDist (A B : Set X) : ℝ := (setInfEDist A B).toReal
/-- Equational unfolding of `setInfDist`. -/
theorem setInfDist_def (A B : Set X) : setInfDist A B = (setInfEDist A B).toReal := rfl

/-- Extended supremum distance
$|AB|' = \sup_{a \in A, b \in B} \mathrm{edist}(a, b) \in [0, \infty]$ between $A, B \subseteq X$.
-/
def setSupEDist (A B : Set X) : ℝ≥0∞ := ⨆ a ∈ A, ⨆ b ∈ B, edist a b
/-- Equational unfolding of `setSupEDist`. -/
theorem setSupEDist_def (A B : Set X) : setSupEDist A B = ⨆ a ∈ A, ⨆ b ∈ B, edist a b := rfl

/-- Real supremum distance $|AB|' = (\mathrm{setSupEDist}(A, B)).\mathrm{toReal} \in \mathbb{R}$
between $A, B \subseteq X$. -/
def setSupDist (A B : Set X) : ℝ := (setSupEDist A B).toReal
/-- Equational unfolding of `setSupDist`. -/
theorem setSupDist_def (A B : Set X) : setSupDist A B = (setSupEDist A B).toReal := rfl

/-- Symmetry of `setInfEDist`. -/
theorem setInfEDist_comm (A B : Set X) : setInfEDist A B = setInfEDist B A := by
  simp only [setInfEDist_def]; rw [iInf₂_comm]
  exact iInf_congr fun _ ↦ iInf_congr fun _ ↦ iInf_congr fun _ ↦ iInf_congr fun _ ↦ edist_comm _ _

/-- Symmetry of `setInfDist`. -/
theorem setInfDist_comm (A B : Set X) : setInfDist A B = setInfDist B A := by
  rw [setInfDist_def, setInfDist_def, setInfEDist_comm]

/-- Symmetry of `setSupEDist`. -/
theorem setSupEDist_comm (A B : Set X) : setSupEDist A B = setSupEDist B A := by
  simp only [setSupEDist_def]; rw [iSup₂_comm]
  exact iSup_congr fun _ ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ edist_comm _ _

/-- Symmetry of `setSupDist`. -/
theorem setSupDist_comm (A B : Set X) : setSupDist A B = setSupDist B A := by
  rw [setSupDist_def, setSupDist_def, setSupEDist_comm]

/-- `setInfDist A B` is always nonnegative. -/
theorem setInfDist_nonneg (A B : Set X) : 0 ≤ setInfDist A B := ENNReal.toReal_nonneg
/-- `setSupDist A B` is always nonnegative. -/
theorem setSupDist_nonneg (A B : Set X) : 0 ≤ setSupDist A B := ENNReal.toReal_nonneg

/-- `setInfEDist A B` is bounded above by `edist a b` for any $a \in A$ and $b \in B$. -/
theorem setInfEDist_le_edist {A B : Set X} {a b : X} (ha : a ∈ A) (hb : b ∈ B) :
    setInfEDist A B ≤ edist a b := iInf₂_le_of_le a ha (iInf₂_le b hb)

/-- `edist a b` is bounded above by `setSupEDist A B` for any $a \in A$ and $b \in B$. -/
theorem edist_le_setSupEDist {A B : Set X} {a b : X} (ha : a ∈ A) (hb : b ∈ B) :
    edist a b ≤ setSupEDist A B := le_iSup₂_of_le a ha (le_iSup₂_of_le b hb le_rfl)

/-- `setInfDist A B` is bounded above by `dist a b` for any $a \in A$ and $b \in B$. -/
theorem setInfDist_le_dist {A B : Set X} {a b : X} (ha : a ∈ A) (hb : b ∈ B) :
    setInfDist A B ≤ dist a b := by
  rw [setInfDist_def, dist_edist]
  exact ENNReal.toReal_mono (edist_ne_top a b) (setInfEDist_le_edist ha hb)

/-- For nonempty subsets $A, B \subseteq X$ of a pseudometric space, `setInfEDist A B` is finite. -/
theorem setInfEDist_ne_top {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty) :
    setInfEDist A B ≠ ⊤ :=
  let ⟨a, ha⟩ := hA; let ⟨b, hb⟩ := hB
  ne_top_of_le_ne_top (edist_ne_top a b) (setInfEDist_le_edist ha hb)

/-- For nonempty $A, B \subseteq X$, `ENNReal.ofReal (setInfDist A B)` recovers `setInfEDist A B`.
-/
theorem ofReal_setInfDist {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty) :
    ENNReal.ofReal (setInfDist A B) = setInfEDist A B :=
  ENNReal.ofReal_toReal (setInfEDist_ne_top hA hB)

/-- For nonempty $A, B \subseteq X$, `setInfDist A B` equals
$\inf\{\mathrm{dist}(a, b) : a \in A,\, b \in B\}$. -/
theorem setInfDist_eq_sInf {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty) :
    setInfDist A B = sInf {r : ℝ | ∃ a ∈ A, ∃ b ∈ B, dist a b = r} := by
  set S : Set ℝ := {r : ℝ | ∃ a ∈ A, ∃ b ∈ B, dist a b = r}
  obtain ⟨a₀, ha₀⟩ := hA; obtain ⟨b₀, hb₀⟩ := hB
  have hS_ne : S.Nonempty := ⟨dist a₀ b₀, a₀, ha₀, b₀, hb₀, rfl⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ ⟨_, _, _, _, hr⟩ ↦ hr ▸ dist_nonneg⟩
  refine le_antisymm
    (le_csInf hS_ne fun _ ⟨_, ha, _, hb, hr⟩ ↦ hr ▸ setInfDist_le_dist ha hb) ?_
  have hsInf_nn : 0 ≤ sInf S := le_csInf hS_ne fun _ ⟨_, _, _, _, hr⟩ ↦ hr ▸ dist_nonneg
  have hle : ENNReal.ofReal (sInf S) ≤ setInfEDist A B :=
    le_iInf₂ fun a ha ↦ le_iInf₂ fun b hb ↦ by
      rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (csInf_le hS_bdd ⟨a, ha, b, hb, rfl⟩)
  simpa only [ENNReal.toReal_ofReal hsInf_nn, ← setInfDist_def] using
    ENNReal.toReal_mono (setInfEDist_ne_top ⟨a₀, ha₀⟩ ⟨b₀, hb₀⟩) hle

/-- For nonempty subsets $A, B \subseteq X$, `setInfEDist A B ≤ setSupEDist A B`. -/
theorem setInfEDist_le_setSupEDist {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty) :
    setInfEDist A B ≤ setSupEDist A B :=
  let ⟨_, ha⟩ := hA; let ⟨_, hb⟩ := hB
  (setInfEDist_le_edist ha hb).trans (edist_le_setSupEDist ha hb)

/-- For any nonempty subset $A \subseteq X$, `setInfEDist A A = 0`. -/
theorem setInfEDist_self_of_nonempty {A : Set X} (hA : A.Nonempty) : setInfEDist A A = 0 :=
  let ⟨a, ha⟩ := hA
  nonpos_iff_eq_zero.mp ((setInfEDist_le_edist ha ha).trans_eq (edist_self a))

/-- For any nonempty subset $A \subseteq X$, `setInfDist A A = 0`. -/
theorem setInfDist_self_of_nonempty {A : Set X} (hA : A.Nonempty) : setInfDist A A = 0 := by
  rw [setInfDist_def, setInfEDist_self_of_nonempty hA, ENNReal.toReal_zero]

@[simp, grind =] theorem setSupEDist_self_eq_ediam (A : Set X) : setSupEDist A A = ediam A :=
  le_antisymm (iSup₂_le fun _ ha ↦ iSup₂_le fun _ hb ↦ edist_le_ediam_of_mem ha hb)
    (ediam_le fun _ ha _ hb ↦ edist_le_setSupEDist ha hb)

@[simp, grind =] theorem setSupDist_self_eq_diam (A : Set X) : setSupDist A A = diam A := by
  rw [setSupDist_def, setSupEDist_self_eq_ediam, diam]

/-- `partitionEDiam D` equals $\sup_{i \in I} |D_i D_i|'$ in $[0, \infty]$. -/
theorem partitionEDiam_eq_iSup_setSupEDist (D : I → Set X) :
    partitionEDiam D = ⨆ i, setSupEDist (D i) (D i) := by
  simp_rw [setSupEDist_self_eq_ediam, partitionEDiam_def]

/-- `setSupEDist A B` is bounded above by `ediam Set.univ`. -/
theorem setSupEDist_le_ediam_univ (A B : Set X) : setSupEDist A B ≤ ediam (Set.univ : Set X) :=
  iSup₂_le fun a _ ↦ iSup₂_le fun b _ ↦ edist_le_ediam_of_mem (Set.mem_univ a) (Set.mem_univ b)

end PartitionAndSetDistances

section BoundedPartitionAndSetDistances
variable {I : Type*} {X : Type*} [PseudoMetricSpace X] [BoundedSpace X]

/-- In a bounded pseudometric space, `partitionEDiam D` is finite. -/
theorem partitionEDiam_ne_top (D : I → Set X) : partitionEDiam D ≠ ⊤ :=
  ne_top_of_le_ne_top (isBounded_iff_ediam_ne_top.mp BoundedSpace.bounded_univ)
    (partitionEDiam_le_ediam_univ D)

/-- In a bounded pseudometric space, `ENNReal.ofReal (partitionDiam D)` recovers
`partitionEDiam D`. -/
theorem ofReal_partitionDiam (D : I → Set X) :
    ENNReal.ofReal (partitionDiam D) = partitionEDiam D :=
  ENNReal.ofReal_toReal (partitionEDiam_ne_top D)

/-- In a bounded pseudometric space, every block diameter `diam (D i)` is at most
`partitionDiam D`. -/
theorem diam_le_partitionDiam (D : I → Set X) (i : I) : diam (D i) ≤ partitionDiam D :=
  ENNReal.toReal_mono (partitionEDiam_ne_top D) (ediam_le_partitionEDiam D i)

/-- Universal upper-bound property of `partitionDiam D` for nonnegative real bounds in a bounded
pseudometric space. -/
theorem partitionDiam_le_iff {D : I → Set X} {r : ℝ} (hr : 0 ≤ r) :
    partitionDiam D ≤ r ↔ ∀ i, diam (D i) ≤ r := by
  refine ⟨fun h i ↦ (diam_le_partitionDiam D i).trans h, fun h ↦ ?_⟩
  have hed : partitionEDiam D ≤ ENNReal.ofReal r := iSup_le fun i ↦ by
    have hi := ne_top_of_le_ne_top (partitionEDiam_ne_top D) (ediam_le_partitionEDiam D i)
    rw [← ENNReal.ofReal_toReal hi, ← diam]; exact ENNReal.ofReal_le_ofReal (h i)
  simpa only [ENNReal.toReal_ofReal hr, ← partitionDiam_def] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hed

/-- In a bounded pseudometric space, `partitionDiam D` never exceeds `diam Set.univ`. -/
theorem partitionDiam_le_diam_univ (D : I → Set X) : partitionDiam D ≤ diam (Set.univ : Set X) :=
  ENNReal.toReal_mono (isBounded_iff_ediam_ne_top.mp BoundedSpace.bounded_univ)
    (partitionEDiam_le_ediam_univ D)

/-- For nonempty `I` and bounded `X`, `partitionDiam D` equals $\sup_{i \in I} \mathrm{diam}(D_i)$.
-/
theorem partitionDiam_eq_iSup_diam [Nonempty I] (D : I → Set X) :
    partitionDiam D = ⨆ i, diam (D i) := by
  have hbdd : BddAbove (Set.range fun i ↦ diam (D i)) :=
    ⟨partitionDiam D, Set.forall_mem_range.mpr (diam_le_partitionDiam D)⟩
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have hsup_nn : 0 ≤ ⨆ i, diam (D i) := diam_nonneg.trans (le_ciSup hbdd i₀)
  exact le_antisymm ((partitionDiam_le_iff hsup_nn).mpr (le_ciSup hbdd))
    (ciSup_le (diam_le_partitionDiam D))

/-- In a bounded pseudometric space, `setSupEDist A B` is finite. -/
theorem setSupEDist_ne_top (A B : Set X) : setSupEDist A B ≠ ⊤ :=
  ne_top_of_le_ne_top (isBounded_iff_ediam_ne_top.mp BoundedSpace.bounded_univ)
    (setSupEDist_le_ediam_univ A B)

/-- In a bounded pseudometric space, `ENNReal.ofReal (setSupDist A B)` recovers `setSupEDist A B`.
-/
theorem ofReal_setSupDist (A B : Set X) : ENNReal.ofReal (setSupDist A B) = setSupEDist A B :=
  ENNReal.ofReal_toReal (setSupEDist_ne_top A B)

/-- In a bounded pseudometric space, `dist a b ≤ setSupDist A B` for $a \in A$ and $b \in B$. -/
theorem dist_le_setSupDist {A B : Set X} {a b : X} (ha : a ∈ A) (hb : b ∈ B) :
    dist a b ≤ setSupDist A B := by
  rw [dist_edist, setSupDist_def]
  exact ENNReal.toReal_mono (setSupEDist_ne_top A B) (edist_le_setSupEDist ha hb)

/-- In a bounded pseudometric space, `setSupDist A B ≤ diam Set.univ`. -/
theorem setSupDist_le_diam_univ (A B : Set X) : setSupDist A B ≤ diam (Set.univ : Set X) :=
  ENNReal.toReal_mono (isBounded_iff_ediam_ne_top.mp BoundedSpace.bounded_univ)
    (setSupEDist_le_ediam_univ A B)

/-- For nonempty $A, B \subseteq X$ in a bounded pseudometric space, `setSupDist A B` equals
$\sup\{\mathrm{dist}(a, b) : a \in A,\, b \in B\}$. -/
theorem setSupDist_eq_sSup {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty) :
    setSupDist A B = sSup {r : ℝ | ∃ a ∈ A, ∃ b ∈ B, dist a b = r} := by
  set S : Set ℝ := {r : ℝ | ∃ a ∈ A, ∃ b ∈ B, dist a b = r}
  obtain ⟨a₀, ha₀⟩ := hA; obtain ⟨b₀, hb₀⟩ := hB
  have hS_ne : S.Nonempty := ⟨dist a₀ b₀, a₀, ha₀, b₀, hb₀, rfl⟩
  have hS_bdd : BddAbove S :=
    ⟨setSupDist A B, fun _ ⟨_, ha, _, hb, hr⟩ ↦ hr ▸ dist_le_setSupDist ha hb⟩
  have hsSup_nn : 0 ≤ sSup S :=
    (dist_nonneg (x := a₀) (y := b₀)).trans (le_csSup hS_bdd ⟨a₀, ha₀, b₀, hb₀, rfl⟩)
  refine le_antisymm ?_ (csSup_le hS_ne fun _ ⟨_, ha, _, hb, hr⟩ ↦ hr ▸ dist_le_setSupDist ha hb)
  have hle : setSupEDist A B ≤ ENNReal.ofReal (sSup S) :=
    iSup₂_le fun a ha ↦ iSup₂_le fun b hb ↦ by
      rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (le_csSup hS_bdd ⟨a, ha, b, hb, rfl⟩)
  simpa only [ENNReal.toReal_ofReal hsSup_nn, ← setSupDist_def] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

/-- For nonempty $A, B \subseteq X$ in a bounded space, `setInfDist A B ≤ setSupDist A B`. -/
theorem setInfDist_le_setSupDist {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty) :
    setInfDist A B ≤ setSupDist A B :=
  ENNReal.toReal_mono (setSupEDist_ne_top A B) (setInfEDist_le_setSupEDist hA hB)

/-- For nonempty `I` and bounded `X`, `partitionDiam D` equals $\sup_{i \in I} |D_i D_i|'$. -/
theorem partitionDiam_eq_iSup_setSupDist [Nonempty I] (D : I → Set X) :
    partitionDiam D = ⨆ i, setSupDist (D i) (D i) := by
  simp_rw [setSupDist_self_eq_diam]; exact partitionDiam_eq_iSup_diam D

end BoundedPartitionAndSetDistances

/-! ### Distortion of Indexed-Partition Block Correspondences -/

section PartitionCorrespondence

/-- Given indexed partitions `DX` of `X` and `DY` of `Y` over `I`,
$\bigcup_{i \in I} DX_i \times DY_i$ is a metric correspondence between `X` and `Y`. -/
theorem isCorrespondence_iUnion_prod_of_indexedPartition {I X Y : Type*}
    {DX : I → Set X} {DY : I → Set Y} (hDX : IndexedPartition DX) (hDY : IndexedPartition DY) :
    IsCorrespondence (⋃ i, DX i ×ˢ DY i) := by
  rw [isCorrespondence_iff]
  exact ⟨fun x ↦ ⟨hDY.some (hDX.index x),
      Set.mem_iUnion.mpr ⟨hDX.index x, hDX.mem_index x, hDY.some_mem _⟩⟩,
    fun y ↦ ⟨hDX.some (hDY.index y),
      Set.mem_iUnion.mpr ⟨hDY.index y, hDX.some_mem _, hDY.mem_index y⟩⟩⟩

private lemma setSupEDist_sub_setInfEDist_le_edistortion_left {I X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (DX : I → Set X) {DY : I → Set Y}
    (hDY : IndexedPartition DY) (i j : I) :
    setSupEDist (DX i) (DX j) - setInfEDist (DY i) (DY j) ≤ edistortion (⋃ k, DX k ×ˢ DY k) := by
  rw [tsub_le_iff_right]; refine iSup₂_le fun x hxi ↦ iSup₂_le fun x' hxj ↦ ?_
  let SY := {p : Y × Y // p.1 ∈ DY i ∧ p.2 ∈ DY j}
  let _ : Nonempty SY := ⟨⟨(hDY.some i, hDY.some j), hDY.some_mem i, hDY.some_mem j⟩⟩
  have hIY : setInfEDist (DY i) (DY j) = ⨅ p : SY, edist p.1.1 p.1.2 :=
    le_antisymm (le_iInf fun p ↦ setInfEDist_le_edist p.2.1 p.2.2)
      (le_iInf₂ fun y hyi ↦ le_iInf₂ fun y' hyj ↦
        iInf_le (fun p : SY ↦ edist p.1.1 p.1.2) ⟨(y, y'), hyi, hyj⟩)
  rw [hIY, ENNReal.add_iInf]; refine le_iInf fun p ↦ ?_
  have hpR : (x, p.1.1) ∈ ⋃ k, DX k ×ˢ DY k := Set.mem_iUnion.mpr ⟨i, hxi, p.2.1⟩
  have hqR : (x', p.1.2) ∈ ⋃ k, DX k ×ˢ DY k := Set.mem_iUnion.mpr ⟨j, hxj, p.2.2⟩
  have htri : edist x x' ≤ edist (dist x x') (dist p.1.1 p.1.2) + edist p.1.1 p.1.2 := by
    rw [edist_dist x x', edist_dist p.1.1 p.1.2, edist_dist, Real.dist_eq,
      ← ENNReal.ofReal_add (abs_nonneg _) dist_nonneg]
    exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (dist x x' - dist p.1.1 p.1.2)])
  exact htri.trans (add_le_add (edist_dist_le_edistortion hpR hqR) le_rfl)

private lemma edistortion_iUnion_prod_eq_pseudo {I X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {DX : I → Set X} {DY : I → Set Y}
    (hDX : IndexedPartition DX) (hDY : IndexedPartition DY) :
    edistortion (⋃ i, DX i ×ˢ DY i) = ⨆ (i : I) (j : I),
      max (setSupEDist (DX i) (DX j) - setInfEDist (DY i) (DY j))
        (setSupEDist (DY i) (DY j) - setInfEDist (DX i) (DX j)) := by
  refine le_antisymm ?_ (iSup₂_le fun i j ↦ max_le
    (setSupEDist_sub_setInfEDist_le_edistortion_left DX hDY i j) ?_)
  · rw [edistortion_le_iff]; rintro ⟨x, y⟩ hp ⟨x', y'⟩ hq
    obtain ⟨i, hxi, hyi⟩ := Set.mem_iUnion.mp hp; obtain ⟨j, hxj, hyj⟩ := Set.mem_iUnion.mp hq
    refine le_iSup₂_of_le i j ?_; rw [edist_dist, Real.dist_eq]
    rcases le_total (dist y y') (dist x x') with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle), ENNReal.ofReal_sub _ dist_nonneg,
        ← edist_dist, ← edist_dist]
      exact (tsub_le_tsub (edist_le_setSupEDist hxi hxj) (setInfEDist_le_edist hyi hyj)).trans
        (le_max_left _ _)
    · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, ENNReal.ofReal_sub _ dist_nonneg,
        ← edist_dist, ← edist_dist]
      exact (tsub_le_tsub (edist_le_setSupEDist hyi hyj) (setInfEDist_le_edist hxi hxj)).trans
        (le_max_right _ _)
  · have hinv : SetRel.inv (⋃ k, DX k ×ˢ DY k) = ⋃ k, DY k ×ˢ DX k := by
      ext ⟨y, x⟩; simp [SetRel.inv, and_comm]
    rw [← edistortion_inv, hinv]
    exact setSupEDist_sub_setInfEDist_le_edistortion_left DY hDX i j

/-- Left block-diameter lower bound: `partitionEDiam DX ≤ edistortion (⋃ i, DX i ×ˢ DY i)`. -/
theorem partitionEDiam_left_le_edistortion_iUnion_prod {I X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {DX : I → Set X} {DY : I → Set Y}
    (hDX : IndexedPartition DX) (hDY : IndexedPartition DY) :
    partitionEDiam DX ≤ edistortion (⋃ i, DX i ×ˢ DY i) := by
  rw [edistortion_iUnion_prod_eq_pseudo hDX hDY, partitionEDiam_def]
  refine iSup_le fun i ↦ le_iSup₂_of_le i i ?_
  rw [setSupEDist_self_eq_ediam, setInfEDist_self_of_nonempty ⟨hDY.some i, hDY.some_mem i⟩,
    tsub_zero]
  exact le_max_left _ _

/-- Right block-diameter lower bound: `partitionEDiam DY ≤ edistortion (⋃ i, DX i ×ˢ DY i)`. -/
theorem partitionEDiam_right_le_edistortion_iUnion_prod {I X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {DX : I → Set X} {DY : I → Set Y}
    (hDX : IndexedPartition DX) (hDY : IndexedPartition DY) :
    partitionEDiam DY ≤ edistortion (⋃ i, DX i ×ˢ DY i) := by
  rw [edistortion_iUnion_prod_eq_pseudo hDX hDY, partitionEDiam_def]
  refine iSup_le fun i ↦ le_iSup₂_of_le i i ?_
  rw [setSupEDist_self_eq_ediam, setInfEDist_self_of_nonempty ⟨hDX.some i, hDX.some_mem i⟩,
    tsub_zero]
  exact le_max_right _ _

/-- Real left block-diameter lower bound between bounded pseudometric spaces:
`partitionDiam DX ≤ distortion (⋃ i, DX i ×ˢ DY i)`. -/
theorem partitionDiam_left_le_distortion_iUnion_prod {I X Y : Type*}
    [PseudoMetricSpace X] [BoundedSpace X] [PseudoMetricSpace Y] [BoundedSpace Y]
    {DX : I → Set X} {DY : I → Set Y} (hDX : IndexedPartition DX) (hDY : IndexedPartition DY) :
    partitionDiam DX ≤ distortion (⋃ i, DX i ×ˢ DY i) :=
  ENNReal.toReal_mono (edistortion_ne_top_of_boundedSpace _)
    (partitionEDiam_left_le_edistortion_iUnion_prod hDX hDY)

/-- Real right block-diameter lower bound between bounded pseudometric spaces:
`partitionDiam DY ≤ distortion (⋃ i, DX i ×ˢ DY i)`. -/
theorem partitionDiam_right_le_distortion_iUnion_prod {I X Y : Type*}
    [PseudoMetricSpace X] [BoundedSpace X] [PseudoMetricSpace Y] [BoundedSpace Y]
    {DX : I → Set X} {DY : I → Set Y} (hDX : IndexedPartition DX) (hDY : IndexedPartition DY) :
    partitionDiam DY ≤ distortion (⋃ i, DX i ×ˢ DY i) :=
  ENNReal.toReal_mono (edistortion_ne_top_of_boundedSpace _)
    (partitionEDiam_right_le_edistortion_iUnion_prod hDX hDY)

/-- Exact extended distortion of a block-product correspondence $\bigcup_{i \in I} DX_i \times DY_i$
between arbitrary metric spaces `X` and `Y`. -/
theorem edistortion_iUnion_prod_eq {I X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {DX : I → Set X} {DY : I → Set Y} (hDX : IndexedPartition DX) (hDY : IndexedPartition DY) :
    edistortion (⋃ i, DX i ×ˢ DY i) = ⨆ (i : I) (j : I),
      max (setSupEDist (DX i) (DX j) - setInfEDist (DY i) (DY j))
        (setSupEDist (DY i) (DY j) - setInfEDist (DX i) (DX j)) :=
  edistortion_iUnion_prod_eq_pseudo hDX hDY

/-- Diagonal-versus-off-diagonal decomposition of `edistortion (⋃ i, DX i ×ˢ DY i)` between
arbitrary metric spaces `X` and `Y`. -/
theorem edistortion_iUnion_prod_eq_max_offDiag {I X Y : Type*}
    [MetricSpace X] [MetricSpace Y] {DX : I → Set X} {DY : I → Set Y}
    (hDX : IndexedPartition DX) (hDY : IndexedPartition DY) :
    edistortion (⋃ i, DX i ×ˢ DY i) =
      max (max (partitionEDiam DX) (partitionEDiam DY))
        (⨆ (i : I) (j : I) (_ : i ≠ j),
          max (setSupEDist (DX i) (DX j) - setInfEDist (DY i) (DY j))
            (setSupEDist (DY i) (DY j) - setInfEDist (DX i) (DX j))) := by
  refine le_antisymm ?_ ?_
  · rw [edistortion_iUnion_prod_eq hDX hDY]; refine iSup₂_le fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      rw [setSupEDist_self_eq_ediam, setSupEDist_self_eq_ediam,
        setInfEDist_self_of_nonempty ⟨hDY.some i, hDY.some_mem i⟩,
        setInfEDist_self_of_nonempty ⟨hDX.some i, hDX.some_mem i⟩, tsub_zero, tsub_zero]
      exact (max_le_max (ediam_le_partitionEDiam DX i) (ediam_le_partitionEDiam DY i)).trans
        (le_max_left _ _)
    · exact le_max_of_le_right (le_iSup₂_of_le i j (le_iSup_of_le hij le_rfl))
  · refine max_le (max_le (partitionEDiam_left_le_edistortion_iUnion_prod hDX hDY)
      (partitionEDiam_right_le_edistortion_iUnion_prod hDX hDY)) ?_
    rw [edistortion_iUnion_prod_eq hDX hDY]
    exact iSup₂_le fun i j ↦ iSup_le fun _ ↦ le_iSup₂_of_le i j le_rfl

private lemma nonneg_max_setSupDist_sub_setInfDist {I X Y : Type*}
    [PseudoMetricSpace X] [BoundedSpace X] [PseudoMetricSpace Y] [BoundedSpace Y]
    {DX : I → Set X} {DY : I → Set Y}
    (hDX : IndexedPartition DX) (hDY : IndexedPartition DY) (i j : I) :
    0 ≤ max (setSupDist (DX i) (DX j) - setInfDist (DY i) (DY j))
      (setSupDist (DY i) (DY j) - setInfDist (DX i) (DX j)) := by
  have hX := setInfDist_le_setSupDist ⟨hDX.some i, hDX.some_mem i⟩ ⟨hDX.some j, hDX.some_mem j⟩
  have hY := setInfDist_le_setSupDist ⟨hDY.some i, hDY.some_mem i⟩ ⟨hDY.some j, hDY.some_mem j⟩
  linarith [le_max_left (setSupDist (DX i) (DX j) - setInfDist (DY i) (DY j))
      (setSupDist (DY i) (DY j) - setInfDist (DX i) (DX j)),
    le_max_right (setSupDist (DX i) (DX j) - setInfDist (DY i) (DY j))
      (setSupDist (DY i) (DY j) - setInfDist (DX i) (DX j))]

private lemma ofReal_max_setSupDist_sub_setInfDist {I X Y : Type*}
    [PseudoMetricSpace X] [BoundedSpace X] [PseudoMetricSpace Y] [BoundedSpace Y]
    {DX : I → Set X} {DY : I → Set Y}
    (hDX : IndexedPartition DX) (hDY : IndexedPartition DY) (i j : I) :
    ENNReal.ofReal (max (setSupDist (DX i) (DX j) - setInfDist (DY i) (DY j))
        (setSupDist (DY i) (DY j) - setInfDist (DX i) (DX j))) =
      max (setSupEDist (DX i) (DX j) - setInfEDist (DY i) (DY j))
        (setSupEDist (DY i) (DY j) - setInfEDist (DX i) (DX j)) := by
  rw [Monotone.map_max fun _ _ h ↦ ENNReal.ofReal_le_ofReal h,
    ENNReal.ofReal_sub _ (setInfDist_nonneg _ _), ENNReal.ofReal_sub _ (setInfDist_nonneg _ _),
    ofReal_setSupDist, ofReal_setSupDist,
    ofReal_setInfDist ⟨hDY.some i, hDY.some_mem i⟩ ⟨hDY.some j, hDY.some_mem j⟩,
    ofReal_setInfDist ⟨hDX.some i, hDX.some_mem i⟩ ⟨hDX.some j, hDX.some_mem j⟩]

private lemma bddAbove_setSupDist_sub_setInfDist {I X Y : Type*}
    [PseudoMetricSpace X] [BoundedSpace X] [PseudoMetricSpace Y] [BoundedSpace Y]
    (DX : I → Set X) (DY : I → Set Y) :
    BddAbove {v : ℝ | ∃ i j : I,
      v = setSupDist (DX i) (DX j) - setInfDist (DY i) (DY j) ∨
      v = setSupDist (DY i) (DY j) - setInfDist (DX i) (DX j)} := by
  refine ⟨max (diam (Set.univ : Set X)) (diam (Set.univ : Set Y)), fun v ⟨i, j, hv⟩ ↦ ?_⟩
  rcases hv with rfl | rfl
  · exact (sub_le_self _ (setInfDist_nonneg _ _)).trans
      ((setSupDist_le_diam_univ _ _).trans (le_max_left _ _))
  · exact (sub_le_self _ (setInfDist_nonneg _ _)).trans
      ((setSupDist_le_diam_univ _ _).trans (le_max_right _ _))

/-- Exact real distortion of a block-product correspondence $\bigcup_{i \in I} DX_i \times DY_i$
between bounded metric spaces `X` and `Y`. -/
theorem distortion_iUnion_prod_eq {I X Y : Type*}
    [MetricSpace X] [BoundedSpace X] [MetricSpace Y] [BoundedSpace Y]
    {DX : I → Set X} {DY : I → Set Y} (hDX : IndexedPartition DX) (hDY : IndexedPartition DY) :
    distortion (⋃ i, DX i ×ˢ DY i) = sSup {v : ℝ | ∃ i j : I,
      v = setSupDist (DX i) (DX j) - setInfDist (DY i) (DY j) ∨
      v = setSupDist (DY i) (DY j) - setInfDist (DX i) (DX j)} := by
  set S : Set ℝ := {v : ℝ | ∃ i j : I,
    v = setSupDist (DX i) (DX j) - setInfDist (DY i) (DY j) ∨
    v = setSupDist (DY i) (DY j) - setInfDist (DX i) (DX j)}
  rcases isEmpty_or_nonempty I with hI | hne
  · have hR : (⋃ i, DX i ×ˢ DY i) = ∅ := Set.iUnion_eq_empty.mpr fun i ↦ (hI.false i).elim
    have hS : S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨i, _⟩ ↦ hI.false i
    rw [hR, distortion_empty, hS, Real.sSup_empty]
  obtain ⟨i₀⟩ := hne
  have hbdd : BddAbove S := bddAbove_setSupDist_sub_setInfDist DX DY
  have hmax_le (i j : I) : max (setSupDist (DX i) (DX j) - setInfDist (DY i) (DY j))
      (setSupDist (DY i) (DY j) - setInfDist (DX i) (DX j)) ≤ sSup S :=
    max_le (le_csSup hbdd ⟨i, j, Or.inl rfl⟩) (le_csSup hbdd ⟨i, j, Or.inr rfl⟩)
  have hsSup_nn : 0 ≤ sSup S :=
    (nonneg_max_setSupDist_sub_setInfDist hDX hDY i₀ i₀).trans (hmax_le i₀ i₀)
  refine le_antisymm ?_ ?_
  · have hed : edistortion (⋃ i, DX i ×ˢ DY i) ≤ ENNReal.ofReal (sSup S) := by
      rw [edistortion_iUnion_prod_eq hDX hDY]; refine iSup₂_le fun i j ↦ ?_
      rw [← ofReal_max_setSupDist_sub_setInfDist hDX hDY i j]
      exact ENNReal.ofReal_le_ofReal (hmax_le i j)
    simpa only [ENNReal.toReal_ofReal hsSup_nn, ← distortion_def] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hed
  · refine csSup_le ⟨_, i₀, i₀, Or.inl rfl⟩ fun v ⟨i, j, hv⟩ ↦ ?_
    have hv_max : v ≤ max (setSupDist (DX i) (DX j) - setInfDist (DY i) (DY j))
        (setSupDist (DY i) (DY j) - setInfDist (DX i) (DX j)) :=
      hv.elim (fun h ↦ h ▸ le_max_left _ _) (fun h ↦ h ▸ le_max_right _ _)
    have hed : ENNReal.ofReal (max (setSupDist (DX i) (DX j) - setInfDist (DY i) (DY j))
        (setSupDist (DY i) (DY j) - setInfDist (DX i) (DX j))) ≤
        edistortion (⋃ k, DX k ×ˢ DY k) := by
      rw [ofReal_max_setSupDist_sub_setInfDist hDX hDY i j, edistortion_iUnion_prod_eq hDX hDY]
      exact le_iSup₂_of_le i j le_rfl
    have hle := ENNReal.toReal_mono (edistortion_ne_top_of_boundedSpace _) hed
    rw [ENNReal.toReal_ofReal (nonneg_max_setSupDist_sub_setInfDist hDX hDY i j),
      ← distortion_def] at hle
    exact hv_max.trans hle

/-- Diagonal-versus-off-diagonal real `sSup` formula for `distortion (⋃ i, DX i ×ˢ DY i)` when
`X` and `Y` are bounded metric spaces and `I` has at least two elements. -/
theorem distortion_iUnion_prod_eq_max_offDiag {I X Y : Type*} [Nontrivial I]
    [MetricSpace X] [BoundedSpace X] [MetricSpace Y] [BoundedSpace Y]
    {DX : I → Set X} {DY : I → Set Y} (hDX : IndexedPartition DX) (hDY : IndexedPartition DY) :
    distortion (⋃ i, DX i ×ˢ DY i) =
      max (max (partitionDiam DX) (partitionDiam DY))
        (sSup {v : ℝ | ∃ i j : I, i ≠ j ∧
          (v = setSupDist (DX i) (DX j) - setInfDist (DY i) (DY j) ∨
           v = setSupDist (DY i) (DY j) - setInfDist (DX i) (DX j))}) := by
  set Soff : Set ℝ := {v : ℝ | ∃ i j : I, i ≠ j ∧
    (v = setSupDist (DX i) (DX j) - setInfDist (DY i) (DY j) ∨
     v = setSupDist (DY i) (DY j) - setInfDist (DX i) (DX j))}
  obtain ⟨i₀, j₀, hij₀⟩ := exists_pair_ne I
  have hSoff_ne : Soff.Nonempty := ⟨_, i₀, j₀, hij₀, Or.inl rfl⟩
  have hSall_bdd := bddAbove_setSupDist_sub_setInfDist DX DY
  have hsub : Soff ⊆ {v : ℝ | ∃ i j : I,
      v = setSupDist (DX i) (DX j) - setInfDist (DY i) (DY j) ∨
      v = setSupDist (DY i) (DY j) - setInfDist (DX i) (DX j)} := fun _ ⟨i, j, _, hv⟩ ↦ ⟨i, j, hv⟩
  have hSoff_bdd : BddAbove Soff := hSall_bdd.mono hsub
  refine le_antisymm ?_ ?_
  · rw [distortion_iUnion_prod_eq hDX hDY]
    refine csSup_le ⟨_, i₀, i₀, Or.inl rfl⟩ fun v ⟨i, j, hv⟩ ↦ ?_
    by_cases hij : i = j
    · subst hij; rcases hv with rfl | rfl
      · rw [setSupDist_self_eq_diam, setInfDist_self_of_nonempty ⟨hDY.some i, hDY.some_mem i⟩,
          sub_zero]
        exact (diam_le_partitionDiam DX i).trans (le_max_of_le_left (le_max_left _ _))
      · rw [setSupDist_self_eq_diam, setInfDist_self_of_nonempty ⟨hDX.some i, hDX.some_mem i⟩,
          sub_zero]
        exact (diam_le_partitionDiam DY i).trans (le_max_of_le_left (le_max_right _ _))
    · exact (le_csSup hSoff_bdd ⟨i, j, hij, hv⟩).trans (le_max_right _ _)
  · refine max_le (max_le (partitionDiam_left_le_distortion_iUnion_prod hDX hDY)
      (partitionDiam_right_le_distortion_iUnion_prod hDX hDY)) ?_
    rw [distortion_iUnion_prod_eq hDX hDY]; exact csSup_le_csSup hSall_bdd hSoff_ne hsub

end PartitionCorrespondence

/-! ### Dilated Metric Space $\lambda X$ -/

/-- Metric dilation $\lambda X$ of a pseudometric space `X` by $r \in \mathbb{R}_{\ge 0}$, defined
as `SeparationQuotient (ScaledMetric r X)` so that `DilatedSpace r X` is a genuine `MetricSpace`
for all $r \ge 0$ and collapses to a one-point space at $r = 0$. -/
def DilatedSpace (r : ℝ≥0) (X : Type u) [PseudoMetricSpace X] : Type u :=
  SeparationQuotient (ScaledMetric r X)

namespace DilatedSpace

/-- Metric space structure on `DilatedSpace r X` for every $r \in \mathbb{R}_{\ge 0}$. -/
instance instMetricSpace {r : ℝ≥0} {X : Type u} [PseudoMetricSpace X] :
    MetricSpace (DilatedSpace r X) :=
  inferInstanceAs (MetricSpace (SeparationQuotient (ScaledMetric r X)))

/-- `DilatedSpace r X` is bounded whenever `X` is bounded. -/
instance instBoundedSpace {r : ℝ≥0} {X : Type u} [PseudoMetricSpace X] [BoundedSpace X] :
    BoundedSpace (DilatedSpace r X) :=
  inferInstanceAs (BoundedSpace (SeparationQuotient (ScaledMetric r X)))

/-- Canonical quotient map sending $x \in X$ to its image in `DilatedSpace r X`. -/
def mkOf (r : ℝ≥0) {X : Type u} [PseudoMetricSpace X] (x : X) : DilatedSpace r X :=
  SeparationQuotient.mk ⟨x⟩

/-- `DilatedSpace r X` inherits nonemptiness from `X`. -/
instance instNonempty {r : ℝ≥0} {X : Type u} [PseudoMetricSpace X] [Nonempty X] :
    Nonempty (DilatedSpace r X) := ⟨mkOf r (Classical.arbitrary X)⟩
/-- `DilatedSpace r X` inherits a default element from `X`. -/
instance instInhabited {r : ℝ≥0} {X : Type u} [PseudoMetricSpace X] [Inhabited X] :
    Inhabited (DilatedSpace r X) := ⟨mkOf r default⟩

@[simp, grind =] theorem dist_mkOf (r : ℝ≥0) {X : Type u} [PseudoMetricSpace X] (x y : X) :
    dist (mkOf r x) (mkOf r y) = (r : ℝ) * dist x y := by
  change dist (SeparationQuotient.mk (⟨x⟩ : ScaledMetric r X)) (SeparationQuotient.mk ⟨y⟩) = _
  rw [SeparationQuotient.dist_mk, ScaledMetric.dist_mk]

@[simp, grind =] theorem edist_mkOf (r : ℝ≥0) {X : Type u} [PseudoMetricSpace X] (x y : X) :
    edist (mkOf r x) (mkOf r y) = (r : ℝ≥0∞) * edist x y := by
  rw [edist_dist, dist_mkOf, edist_dist, ENNReal.ofReal_mul r.coe_nonneg,
    ENNReal.ofReal_coe_nnreal]

/-- Surjectivity of `DilatedSpace.mkOf r : X → DilatedSpace r X`. -/
theorem surjective_mkOf (r : ℝ≥0) (X : Type u) [PseudoMetricSpace X] :
    Function.Surjective (mkOf r : X → DilatedSpace r X) := fun q ↦ by
  let q' : SeparationQuotient (ScaledMetric r X) := q
  obtain ⟨⟨x⟩, hx⟩ := SeparationQuotient.surjective_mk q'; exact ⟨x, hx⟩

/-- Continuity of `DilatedSpace.mkOf r : X → DilatedSpace r X` for all $r \ge 0$. -/
theorem continuous_mkOf (r : ℝ≥0) (X : Type u) [PseudoMetricSpace X] :
    Continuous (mkOf r : X → DilatedSpace r X) :=
  (LipschitzWith.of_dist_le_mul (K := r) fun x y ↦ (dist_mkOf r x y).le).continuous

/-- `DilatedSpace r X` is finite whenever `X` is finite. -/
instance instFinite {r : ℝ≥0} {X : Type u} [PseudoMetricSpace X] [Finite X] :
    Finite (DilatedSpace r X) := Finite.of_surjective (mkOf r) (surjective_mkOf r X)

/-- `DilatedSpace r X` is compact whenever `X` is compact. -/
instance instCompactSpace {r : ℝ≥0} {X : Type u} [PseudoMetricSpace X] [CompactSpace X] :
    CompactSpace (DilatedSpace r X) where
  isCompact_univ := by
    rw [← (surjective_mkOf r X).range_eq]; exact isCompact_range (continuous_mkOf r X)

/-- When $r \ne 0$ and `X` is a metric space, `DilatedSpace r X` is isometric to
`ScaledMetric r X`. -/
def isometryEquivScaledMetric (r : ℝ≥0) (X : Type u) [MetricSpace X] [NeZero r] :
    DilatedSpace r X ≃ᵢ ScaledMetric r X := separationQuotientScaledMetricIsometryEquiv r X

@[simp] theorem isometryEquivScaledMetric_mkOf (r : ℝ≥0) {X : Type u} [MetricSpace X] [NeZero r]
    (x : X) : isometryEquivScaledMetric r X (mkOf r x) = ScaledMetric.ofVal r x := rfl
@[simp] theorem isometryEquivScaledMetric_symm_apply (r : ℝ≥0) {X : Type u} [MetricSpace X]
    [NeZero r] (x : ScaledMetric r X) :
    (isometryEquivScaledMetric r X).symm x = mkOf r x.val := rfl

/-- Canonical bijection between `DilatedSpace r X` and `X` when $r \ne 0$ and `X` is a metric
space. -/
def equiv (r : ℝ≥0) (X : Type u) [MetricSpace X] [NeZero r] : DilatedSpace r X ≃ X :=
  (isometryEquivScaledMetric r X).toEquiv.trans (ScaledMetric.equivVal r X)

@[simp, grind =] theorem equiv_mkOf (r : ℝ≥0) {X : Type u} [MetricSpace X] [NeZero r] (x : X) :
    equiv r X (mkOf r x) = x := rfl
@[simp, grind =] theorem equiv_symm_apply (r : ℝ≥0) {X : Type u} [MetricSpace X] [NeZero r]
    (x : X) : (equiv r X).symm x = mkOf r x := rfl
@[simp] theorem mkOf_inj {r : ℝ≥0} {X : Type u} [MetricSpace X] [NeZero r] {x y : X} :
    mkOf r x = mkOf r y ↔ x = y :=
  ⟨fun h ↦ by simpa only [equiv_mkOf] using congrArg (equiv r X) h, congrArg (mkOf r)⟩

/-- When $r \ne 0$ and `X` is a metric space, `DilatedSpace r X` has the same cardinality as `X`. -/
theorem card_eq (r : ℝ≥0) (X : Type u) [MetricSpace X] [NeZero r] : #(DilatedSpace r X) = #X :=
  Cardinal.mk_congr (equiv r X)

/-- At scale $r = 0$, `DilatedSpace 0 X` is isometric to `PUnit` whenever `X` is nonempty. -/
def isometryEquivPUnit (X : Type u) [PseudoMetricSpace X] [Nonempty X] :
    DilatedSpace 0 X ≃ᵢ PUnit.{v + 1} := separationQuotientScaledMetricZeroIsometryEquiv X

@[simp] theorem isometryEquivPUnit_apply {X : Type u} [PseudoMetricSpace X] [Nonempty X]
    (q : DilatedSpace 0 X) :
    (isometryEquivPUnit X : DilatedSpace 0 X ≃ᵢ PUnit.{v + 1}) q = PUnit.unit := rfl

/-- Extended diameter $\mathrm{ediam}(\lambda X) = \lambda \cdot \mathrm{ediam}(X)$. -/
@[simp] theorem ediam_univ (r : ℝ≥0) (X : Type u) [PseudoMetricSpace X] :
    ediam (Set.univ : Set (DilatedSpace r X)) = (r : ℝ≥0∞) * ediam (Set.univ : Set X) := by
  change ediam (Set.univ : Set (SeparationQuotient (ScaledMetric r X))) = _
  rw [← SeparationQuotient.surjective_mk.range_eq,
    (Isometry.of_dist_eq (SeparationQuotient.dist_mk (α := ScaledMetric r X))).ediam_range,
    ScaledMetric.ediam_univ]

/-- Real diameter $\mathrm{diam}(\lambda X) = \lambda \cdot \mathrm{diam}(X)$. -/
@[simp] theorem diam_univ (r : ℝ≥0) (X : Type u) [PseudoMetricSpace X] :
    diam (Set.univ : Set (DilatedSpace r X)) = (r : ℝ) * diam (Set.univ : Set X) := by
  change diam (Set.univ : Set (SeparationQuotient (ScaledMetric r X))) = _
  rw [diam_univ_separationQuotient, ScaledMetric.diam_univ]

end DilatedSpace

/-- Left identification of `correspondenceEGHDist` on `DilatedSpace r X` with `ScaledMetric r X`. -/
@[simp] theorem correspondenceEGHDist_dilatedSpace_left (r : ℝ≥0) (X : Type u) [PseudoMetricSpace X]
    (Y : Type v) [PseudoMetricSpace Y] :
    correspondenceEGHDist (DilatedSpace r X) Y = correspondenceEGHDist (ScaledMetric r X) Y :=
  correspondenceEGHDist_eq_of_zero_left
    (correspondenceEGHDist_separationQuotient (ScaledMetric r X))

/-- Right identification of `correspondenceEGHDist` on `DilatedSpace r Y` with `ScaledMetric r Y`.
-/
@[simp] theorem correspondenceEGHDist_dilatedSpace_right (X : Type u) [PseudoMetricSpace X]
    (r : ℝ≥0) (Y : Type v) [PseudoMetricSpace Y] :
    correspondenceEGHDist X (DilatedSpace r Y) = correspondenceEGHDist X (ScaledMetric r Y) :=
  correspondenceEGHDist_eq_of_zero_right
    (correspondenceEGHDist_separationQuotient (ScaledMetric r Y))

/-! ### Exact Gromov–Hausdorff Calculations, Diameter Bounds, and Homotheties -/

section GromovHausdorffExamples

/-- The realization Gromov–Hausdorff distance from `PUnit` to a nonempty metric space `X` equals
half the extended diameter of `X`. -/
theorem realizationEGHDist_punit_left (X : Type u) [MetricSpace X] [Nonempty X] :
    realizationEGHDist PUnit.{v + 1} X = ediam (Set.univ : Set X) / 2 := by
  rw [realizationEGHDist_eq_correspondenceEGHDist, correspondenceEGHDist_comm,
    correspondenceEGHDist_punit_eq_ediam_div_two]

/-- The realization Gromov–Hausdorff distance from a nonempty metric space `X` to `PUnit` equals
half the extended diameter of `X`. -/
theorem realizationEGHDist_punit_right (X : Type u) [MetricSpace X] [Nonempty X] :
    realizationEGHDist X PUnit.{v + 1} = ediam (Set.univ : Set X) / 2 := by
  rw [realizationEGHDist_eq_correspondenceEGHDist, correspondenceEGHDist_punit_eq_ediam_div_two]

/-- Real-valued Gromov–Hausdorff distance from `PUnit` to a nonempty bounded metric space `X`. -/
theorem realizationEGHDist_punit_left_toReal (X : Type u) [MetricSpace X] [BoundedSpace X]
    [Nonempty X] : (realizationEGHDist PUnit.{v + 1} X).toReal = diam (Set.univ : Set X) / 2 := by
  rw [realizationEGHDist_eq_correspondenceEGHDist, correspondenceEGHDist_comm,
    correspondenceEGHDist_punit_eq, ENNReal.toReal_ofReal (div_nonneg diam_nonneg zero_le_two)]

/-- Real-valued Gromov–Hausdorff distance from a nonempty bounded metric space `X` to `PUnit`. -/
theorem realizationEGHDist_punit_right_toReal (X : Type u) [MetricSpace X] [BoundedSpace X]
    [Nonempty X] : (realizationEGHDist X PUnit.{v + 1}).toReal = diam (Set.univ : Set X) / 2 := by
  rw [realizationEGHDist_eq_correspondenceEGHDist, correspondenceEGHDist_punit_eq,
    ENNReal.toReal_ofReal (div_nonneg diam_nonneg zero_le_two)]

private lemma edist_ediam_div_two_le_correspondenceEGHDist_of_left_ne_top
    {X : Type u} {Y : Type v} [PseudoMetricSpace X] [Nonempty X] [PseudoMetricSpace Y] [Nonempty Y]
    (hX : ediam (Set.univ : Set X) ≠ ⊤) :
    edist (ediam (Set.univ : Set X)) (ediam (Set.univ : Set Y)) / 2 ≤
      correspondenceEGHDist X Y := by
  by_cases hY : ediam (Set.univ : Set Y) = ⊤
  · have hXP : correspondenceEGHDist X (PUnit : Type) < ⊤ :=
      correspondenceEGHDist_punit_eq_ediam_div_two X ▸ ENNReal.div_lt_top hX two_ne_zero
    have hYP : correspondenceEGHDist Y (PUnit : Type) = ⊤ := by
      rw [correspondenceEGHDist_punit_eq_ediam_div_two, hY,
        ENNReal.top_div_of_ne_top ENNReal.ofNat_ne_top]
    have hXY_top : correspondenceEGHDist X Y = ⊤ := by
      by_contra hXY
      exact ((correspondenceEGHDist_triangle Y X (PUnit : Type)).trans_lt
        (ENNReal.add_lt_top.mpr ⟨correspondenceEGHDist_comm X Y ▸ lt_top_iff_ne_top.mpr hXY, hXP⟩)
        ).ne hYP
    rw [hXY_top]; exact le_top
  · let _ : BoundedSpace X := ⟨isBounded_iff_ediam_ne_top.mpr hX⟩
    let _ : BoundedSpace Y := ⟨isBounded_iff_ediam_ne_top.mpr hY⟩
    have habs : max (diam (Set.univ : Set X) - diam (Set.univ : Set Y))
        (diam (Set.univ : Set Y) - diam (Set.univ : Set X)) =
        |diam (Set.univ : Set X) - diam (Set.univ : Set Y)| := by rw [abs_eq_max_neg, neg_sub]
    have hed : edist (ediam (Set.univ : Set X)) (ediam (Set.univ : Set Y)) / 2 =
        ENNReal.ofReal (|diam (Set.univ : Set X) - diam (Set.univ : Set Y)| / 2) := by
      rw [← ENNReal.ofReal_toReal hX, ← ENNReal.ofReal_toReal hY, ← diam, ← diam,
        ENNReal.edist_eq_max, ← ENNReal.ofReal_sub _ diam_nonneg,
        ← ENNReal.ofReal_sub _ diam_nonneg,
        ← Monotone.map_max fun _ _ h ↦ ENNReal.ofReal_le_ofReal h, habs,
        ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    rw [hed]; exact ofReal_abs_diam_sub_div_two_le_correspondenceEGHDist

/-- Diameter difference lower bound for `realizationEGHDist X Y` between nonempty metric spaces
whenever at least one of `X` and `Y` has finite extended diameter. -/
theorem edist_ediam_div_two_le_realizationEGHDist {X : Type u} {Y : Type v}
    [MetricSpace X] [Nonempty X] [MetricSpace Y] [Nonempty Y]
    (hfin : ediam (Set.univ : Set X) ≠ ⊤ ∨ ediam (Set.univ : Set Y) ≠ ⊤) :
    edist (ediam (Set.univ : Set X)) (ediam (Set.univ : Set Y)) / 2 ≤
      realizationEGHDist X Y := by
  rw [realizationEGHDist_eq_correspondenceEGHDist]
  rcases hfin with hX | hY
  · exact edist_ediam_div_two_le_correspondenceEGHDist_of_left_ne_top hX
  · rw [edist_comm, correspondenceEGHDist_comm]
    exact edist_ediam_div_two_le_correspondenceEGHDist_of_left_ne_top hY

/-- Maximum-diameter upper bound for `realizationEGHDist X Y` between nonempty metric spaces:
$d_{\mathrm{GH}}(X, Y) \le \frac{1}{2} \max\{\mathrm{ediam}(X), \mathrm{ediam}(Y)\}$. -/
theorem realizationEGHDist_le_half_max_ediam (X : Type u) (Y : Type v)
    [MetricSpace X] [Nonempty X] [MetricSpace Y] [Nonempty Y] :
    realizationEGHDist X Y ≤ max (ediam (Set.univ : Set X)) (ediam (Set.univ : Set Y)) / 2 := by
  rw [realizationEGHDist_eq_correspondenceEGHDist]
  refine correspondenceEGHDist_le_max_punit.{u, v, 0, 0}.trans_eq ?_
  rw [correspondenceEGHDist_punit_eq_ediam_div_two, correspondenceEGHDist_punit_eq_ediam_div_two,
    ← Monotone.map_max fun _ _ h ↦ ENNReal.div_le_div_right h 2]

/-- Any two nonempty bounded metric spaces lie at finite realization Gromov–Hausdorff distance. -/
theorem realizationEGHDist_lt_top_of_boundedSpace (X : Type u) (Y : Type v)
    [MetricSpace X] [BoundedSpace X] [Nonempty X] [MetricSpace Y] [BoundedSpace Y] [Nonempty Y] :
    realizationEGHDist X Y < ⊤ :=
  (realizationEGHDist_le_half_max_ediam X Y).trans_lt <| ENNReal.div_lt_top
    (max_lt_iff.mpr ⟨(isBounded_iff_ediam_ne_top.mp BoundedSpace.bounded_univ).lt_top,
      (isBounded_iff_ediam_ne_top.mp BoundedSpace.bounded_univ).lt_top⟩).ne two_ne_zero

/-- Real diameter-difference lower bound $\frac{1}{2}|\mathrm{diam}(X) - \mathrm{diam}(Y)| \le
(d_{\mathrm{GH}}(X, Y)).\mathrm{toReal}$ between nonempty bounded metric spaces. -/
theorem abs_diam_sub_div_two_le_realizationEGHDist_toReal {X : Type u} {Y : Type v}
    [MetricSpace X] [BoundedSpace X] [Nonempty X] [MetricSpace Y] [BoundedSpace Y] [Nonempty Y] :
    |diam (Set.univ : Set X) - diam (Set.univ : Set Y)| / 2 ≤
      (realizationEGHDist X Y).toReal := by
  have hle : ENNReal.ofReal (|diam (Set.univ : Set X) - diam (Set.univ : Set Y)| / 2) ≤
      realizationEGHDist X Y :=
    realizationEGHDist_eq_correspondenceEGHDist X Y ▸
      ofReal_abs_diam_sub_div_two_le_correspondenceEGHDist
  simpa only [ENNReal.toReal_ofReal (div_nonneg (abs_nonneg _) zero_le_two)] using
    ENNReal.toReal_mono (realizationEGHDist_lt_top_of_boundedSpace X Y).ne hle

/-- Real maximum-diameter upper bound
$(d_{\mathrm{GH}}(X, Y)).\mathrm{toReal} \le \frac{1}{2} \max\{\mathrm{diam}(X), \mathrm{diam}(Y)\}$
between nonempty bounded metric spaces. -/
theorem realizationEGHDist_toReal_le_half_max_diam (X : Type u) (Y : Type v)
    [MetricSpace X] [BoundedSpace X] [Nonempty X] [MetricSpace Y] [BoundedSpace Y] [Nonempty Y] :
    (realizationEGHDist X Y).toReal ≤
      max (diam (Set.univ : Set X)) (diam (Set.univ : Set Y)) / 2 := by
  have hle : realizationEGHDist X Y ≤
      ENNReal.ofReal (max (diam (Set.univ : Set X)) (diam (Set.univ : Set Y)) / 2) := by
    rw [realizationEGHDist_eq_correspondenceEGHDist,
      ← max_correspondenceEGHDist_punit_eq.{u, v, 0, 0}]
    exact correspondenceEGHDist_le_max_punit.{u, v, 0, 0}
  have hnn : 0 ≤ max (diam (Set.univ : Set X)) (diam (Set.univ : Set Y)) / 2 :=
    div_nonneg (diam_nonneg.trans (le_max_left _ _)) zero_le_two
  simpa only [ENNReal.toReal_ofReal hnn] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

/-- Exact Gromov–Hausdorff distance between dilations $r X$ and $s X$ of a bounded metric space
`X`: $d_{\mathrm{GH}}(r X, s X) = \frac{1}{2} |r - s| \mathrm{diam}(X)$. -/
theorem realizationEGHDist_dilatedSpace_self (X : Type u) [MetricSpace X] [BoundedSpace X]
    (r s : ℝ≥0) :
    realizationEGHDist (DilatedSpace r X) (DilatedSpace s X) =
      ENNReal.ofReal (|(r : ℝ) - (s : ℝ)| * diam (Set.univ : Set X) / 2) := by
  rw [realizationEGHDist_eq_correspondenceEGHDist, correspondenceEGHDist_dilatedSpace_left,
    correspondenceEGHDist_dilatedSpace_right, correspondenceEGHDist_scaledMetric_self]

/-- Real-valued Gromov–Hausdorff distance between dilations $r X$ and $s X$ of a bounded metric
space `X`. -/
theorem realizationEGHDist_dilatedSpace_self_toReal (X : Type u) [MetricSpace X] [BoundedSpace X]
    (r s : ℝ≥0) :
    (realizationEGHDist (DilatedSpace r X) (DilatedSpace s X)).toReal =
      |(r : ℝ) - (s : ℝ)| * diam (Set.univ : Set X) / 2 := by
  have hD : 0 ≤ diam (Set.univ : Set X) := diam_nonneg
  rw [realizationEGHDist_dilatedSpace_self, ENNReal.toReal_ofReal (by positivity)]

/-- Shortest-curve variation identity in `BoundedGHCloud.{u}`: for any $0 \le a < b$ and
$A \in \mathrm{BoundedGHCloud}$, the dilation ray $\gamma(t) = \Phi(A, t)$ has total variation on
$[a, b]$ equal to the endpoint distance $\mathrm{edist}(\gamma(a), \gamma(b))$. -/
theorem eVariationOn_homothety_Icc (A : BoundedGHCloud.{u}) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) :
    eVariationOn (fun t : ℝ ↦ BoundedGHCloud.homothety (A, t.toNNReal)) (Set.Icc a b) =
      edist (BoundedGHCloud.homothety (A, a.toNNReal))
        (BoundedGHCloud.homothety (A, b.toNNReal)) := by
  set γ : ℝ → BoundedGHCloud.{u} := fun t ↦ BoundedGHCloud.homothety (A, t.toNNReal)
  refine le_antisymm ?_
    (eVariationOn.edist_le γ (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le))
  rw [eVariationOn]; refine iSup_le fun ⟨n, u, hu, us⟩ ↦ ?_
  have hterm (i : ℕ) : edist (γ (u (i + 1))) (γ (u i)) =
      ENNReal.ofReal ((u (i + 1) - u i) * dist A GHCloud.basepoint) := by
    rw [edist_dist, BoundedGHCloud.dist_homothety_eq, Real.coe_toNNReal _ (ha.trans (us (i + 1)).1),
      Real.coe_toNNReal _ (ha.trans (us i).1),
      abs_of_nonneg (sub_nonneg.mpr (hu (Nat.le_succ i)))]
  have hsum : (∑ i ∈ Finset.range n, edist (γ (u (i + 1))) (γ (u i))) =
      ENNReal.ofReal ((u n - u 0) * dist A GHCloud.basepoint) := by
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
        mul_nonneg (sub_nonneg.mpr (hu (Nat.le_succ i))) dist_nonneg,
      ← Finset.sum_mul, Finset.sum_range_sub]
  rw [hsum, edist_dist, BoundedGHCloud.dist_homothety_eq, Real.coe_toNNReal _ ha,
    Real.coe_toNNReal _ (ha.trans hab.le), abs_sub_comm, abs_of_pos (sub_pos.mpr hab)]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (sub_le_sub (us n).2 (us 0).1) dist_nonneg)

/-- Canonical element of `BoundedGHCloud.{u}` associated with a nonempty bounded metric space
`X : Type u`. -/
def boundedGHCloudMkOfBounded (X : Type u) [MetricSpace X] [BoundedSpace X] [Nonempty X] :
    BoundedGHCloud.{u} :=
  GHCloud.mkOfFinite X (by
    rw [correspondenceEGHDist_ulift_right, correspondenceEGHDist_punit_lt_top_iff]; infer_instance)

/-- `BoundedGHCloud.homothety` sends `boundedGHCloudMkOfBounded X` at scale `r` to
`boundedGHCloudMkOfBounded (DilatedSpace r X)`. -/
@[simp] theorem homothety_boundedGHCloudMkOfBounded (X : Type u) [MetricSpace X] [BoundedSpace X]
    [Nonempty X] (r : ℝ≥0) :
    BoundedGHCloud.homothety (boundedGHCloudMkOfBounded X, r) =
      boundedGHCloudMkOfBounded (DilatedSpace r X) := rfl

/-- For any nonempty bounded metric space `X` and $0 \le a < b$, the curve $t \mapsto [t X]$ in
`BoundedGHCloud.{u}` has total variation on $[a, b]$ equal to the Gromov–Hausdorff distance between
$a X$ and $b X$. -/
theorem eVariationOn_boundedGHCloudMkOfBounded_dilatedSpace_Icc (X : Type u) [MetricSpace X]
    [BoundedSpace X] [Nonempty X] {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    eVariationOn (fun t : ℝ ↦ boundedGHCloudMkOfBounded (DilatedSpace t.toNNReal X))
        (Set.Icc a b) =
      realizationEGHDist (DilatedSpace a.toNNReal X) (DilatedSpace b.toNNReal X) := by
  simp_rw [← homothety_boundedGHCloudMkOfBounded]
  rw [eVariationOn_homothety_Icc (boundedGHCloudMkOfBounded X) ha hab,
    homothety_boundedGHCloudMkOfBounded, homothety_boundedGHCloudMkOfBounded,
    boundedGHCloudMkOfBounded, boundedGHCloudMkOfBounded, GHCloud.edist_mkOfFinite,
    realizationEGHDist_eq_correspondenceEGHDist]

/-- Positive-scale homogeneity of `realizationEGHDist` under `DilatedSpace`: for $r \ne 0$,
$d_{\mathrm{GH}}(r X, r Y) = r \cdot d_{\mathrm{GH}}(X, Y)$. -/
theorem realizationEGHDist_dilatedSpace_mul (X : Type u) (Y : Type v)
    [MetricSpace X] [Nonempty X] [MetricSpace Y] [Nonempty Y] (r : ℝ≥0) [NeZero r] :
    realizationEGHDist (DilatedSpace r X) (DilatedSpace r Y) =
      (r : ℝ≥0∞) * realizationEGHDist X Y := by
  rw [realizationEGHDist_eq_correspondenceEGHDist, realizationEGHDist_eq_correspondenceEGHDist,
    correspondenceEGHDist_isometryEquiv_left (DilatedSpace.isometryEquivScaledMetric r X),
    correspondenceEGHDist_isometryEquiv_right (DilatedSpace.isometryEquivScaledMetric r Y),
    correspondenceEGHDist_scaledMetric]

/-- When `realizationEGHDist X Y < ⊤`, there exists a finite nonnegative real distance $d \ge 0$
such that $d_{\mathrm{GH}}(X, Y) = d$ and $d_{\mathrm{GH}}(r X, r Y) = r d$ for every $r \ge 0$
(including $r = 0$). -/
theorem exists_ofReal_realizationEGHDist_dilatedSpace_mul {X : Type u} {Y : Type v}
    [MetricSpace X] [Nonempty X] [MetricSpace Y] [Nonempty Y]
    (hfin : realizationEGHDist X Y < ⊤) (r : ℝ≥0) :
    ∃ d : ℝ, 0 ≤ d ∧ realizationEGHDist X Y = ENNReal.ofReal d ∧
      realizationEGHDist (DilatedSpace r X) (DilatedSpace r Y) =
        ENNReal.ofReal ((r : ℝ) * d) := by
  refine ⟨(realizationEGHDist X Y).toReal, ENNReal.toReal_nonneg,
    (ENNReal.ofReal_toReal hfin.ne).symm, ?_⟩
  rw [realizationEGHDist_eq_correspondenceEGHDist, correspondenceEGHDist_dilatedSpace_left,
    correspondenceEGHDist_dilatedSpace_right, correspondenceEGHDist_scaledMetric,
    ← realizationEGHDist_eq_correspondenceEGHDist,
    ENNReal.ofReal_mul r.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_toReal hfin.ne]

/-- When `realizationEGHDist X Y < ⊤`, the real Gromov–Hausdorff distance scales as
$(d_{\mathrm{GH}}(r X, r Y)).\mathrm{toReal} = r \cdot (d_{\mathrm{GH}}(X, Y)).\mathrm{toReal}$
for every $r \ge 0$. -/
theorem realizationEGHDist_dilatedSpace_toReal_mul {X : Type u} {Y : Type v}
    [MetricSpace X] [Nonempty X] [MetricSpace Y] [Nonempty Y]
    (hfin : realizationEGHDist X Y < ⊤) (r : ℝ≥0) :
    (realizationEGHDist (DilatedSpace r X) (DilatedSpace r Y)).toReal =
      (r : ℝ) * (realizationEGHDist X Y).toReal := by
  obtain ⟨d, hd0, hdXY, hdr⟩ := exists_ofReal_realizationEGHDist_dilatedSpace_mul hfin r
  rw [hdXY, hdr, ENNReal.toReal_ofReal hd0, ENNReal.toReal_ofReal (mul_nonneg r.coe_nonneg hd0)]

end GromovHausdorffExamples

end Papers.arxiv_2203_04030
