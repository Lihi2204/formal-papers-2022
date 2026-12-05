module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Talant Talipov, "Gromov-Hausdorff distance
   between vertex sets of regular polygons inscribed in a given circle", arXiv:2210.09971 (v1),
   https://arxiv.org/abs/2210.09971, DOI: https://doi.org/10.3103/S0027132223030075. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Metric.GromovHausdorffCloud.Basic
public import Mathlib.Order.Setoid.Partition
public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.Topology.MetricSpace.Ultra.Basic

import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Metric Preliminaries: Realizations, Correspondences, Ultrametric Quotients, and Simplexes

This module formalizes the metric-geometry preliminaries from Section 2 of Talant Talipov,
*Gromov–Hausdorff distance between vertex sets of regular polygons inscribed in a given circle*
(`arXiv:2210.09971v1`), under standard Lean axioms:

1. Point-set and Hausdorff distance formulas via infima and suprema, together with the real-valued
   isometric-realization Gromov–Hausdorff distance `realizationGHDist` and its agreement with
   `GromovHausdorff.ghDist` on nonempty compact metric spaces.
2. Correspondence distortion as a supremum of pairwise distance discrepancies and the
   Burago–Burago–Ivanov correspondence formula for `realizationGHDist` and `GromovHausdorff.ghDist`.
3. Mémoli's chain pseudo-ultrametric $u_X$ (`ultrametricChainDist`), its metric separation quotient
   $\mathbf{U}(X)$ (`UltrametricQuotient`), and the contraction inequality
   $d_{\mathrm{GH}}(\mathbf{U}(X), \mathbf{U}(Y)) \le d_{\mathrm{GH}}(X, Y)$.
4. Metric simplexes $\lambda \Delta_m$ (`IsMetricSimplex`, `MetricSimplexOn`, `MetricSimplex`),
   cardinal partitions $\mathcal{D}_m(X)$ (`cardPartitions`, `finPartitions`), partition functionals
   $\mathrm{diam}(D)$ and $\alpha(D)$ (`partitionDiam`, `partitionAlpha`), and the
   Grigor'ev–Ivanov–Tuzhilin formula for $2 d_{\mathrm{GH}}(\lambda \Delta_m, X)$ across arbitrary
   cardinals $2 \le m \le \#X$.

## Main declarations

- `Papers.arxiv_2210_09971.infDist_eq_sInf_dist`,
  `Papers.arxiv_2210_09971.hausdorffDist_eq_max_sSup_infDist`: point-to-set and Hausdorff distance
  supremum-infimum representations for nonempty bounded sets.
- `Papers.arxiv_2210_09971.realizationGHDist`,
  `Papers.arxiv_2210_09971.realizationGHDist_eq_sInf_hausdorffDist`,
  `Papers.arxiv_2210_09971.realizationGHDist_eq_ghDist`: real-valued realization Gromov–Hausdorff
  distance and its compact specialization to `GromovHausdorff.ghDist`.
- `Papers.arxiv_2210_09971.distortion_eq_sSup_abs_dist_sub`,
  `Papers.arxiv_2210_09971.realizationGHDist_eq_half_sInf_distortion`,
  `Papers.arxiv_2210_09971.ghDist_eq_half_sInf_distortion`: correspondence distortion supremum
  characterization and the Burago–Burago–Ivanov correspondence identity.
- `Papers.arxiv_2210_09971.chainMaxStep`,
  `Papers.arxiv_2210_09971.ultrametricChainDist`,
  `Papers.arxiv_2210_09971.ChainPseudoUltrametric`,
  `Papers.arxiv_2210_09971.UltrametricQuotient`,
  `Papers.arxiv_2210_09971.realizationGHDist_ultrametricQuotient_le`,
  `Papers.arxiv_2210_09971.ghDist_ultrametricQuotient_le`: chain pseudo-ultrametric $u_X$,
  quotient ultrametric space $\mathbf{U}(X)$, and Mémoli's Gromov–Hausdorff contraction theorem.
- `Papers.arxiv_2210_09971.IsMetricSimplex`,
  `Papers.arxiv_2210_09971.MetricSimplexOn`,
  `Papers.arxiv_2210_09971.MetricSimplex`,
  `Papers.arxiv_2210_09971.setPairDist`,
  `Papers.arxiv_2210_09971.cardPartitions`,
  `Papers.arxiv_2210_09971.finPartitions`,
  `Papers.arxiv_2210_09971.partitionDiam`,
  `Papers.arxiv_2210_09971.partitionAlpha`,
  `Papers.arxiv_2210_09971.two_mul_realizationGHDist_metricSimplex`,
  `Papers.arxiv_2210_09971.two_mul_ghDist_metricSimplexOn_fin`: metric simplexes $\lambda\Delta_m$
  and the Grigor'ev–Ivanov–Tuzhilin partition formula for distances to metric simplexes.

## Source correspondence

- Section 2, Hausdorff distance and realization Gromov–Hausdorff distance:
  `infDist_eq_sInf_dist`, `hausdorffDist_eq_max_sSup_infDist`, `realizationGHDist`,
  `realizationGHDist_eq_sInf_hausdorffDist`, `realizationGHDist_eq_ghDist`.
- Section 2, Definition 2.1 and Theorem 2.1 (Burago–Burago–Ivanov):
  `distortion_eq_sSup_abs_dist_sub`, `realizationGHDist_eq_half_sInf_distortion`,
  `ghDist_eq_half_sInf_distortion`, `realizationGHDist_le_of_isCorrespondence`,
  `ghDist_le_of_isCorrespondence`.
- Section 2, Theorem 2.2 (`\label{MemoliTh}`, Mémoli):
  `chainMaxStep`, `ultrametricChainDist`, `ChainPseudoUltrametric`, `UltrametricQuotient`,
  `ultrametricQuotientMk`, `realizationGHDist_ultrametricQuotient_le`,
  `ghDist_ultrametricQuotient_le`.
- Section 2, Definition 2.2 and Theorem 2.3 (`\label{SimplexTh}`, Grigor'ev–Ivanov–Tuzhilin):
  `IsMetricSimplex`, `MetricSimplexOn`, `MetricSimplex`, `setPairDist`, `cardPartitions`,
  `finPartitions`, `partitionDiam`, `partitionAlpha`, `two_mul_realizationGHDist_metricSimplex`,
  `two_mul_ghDist_metricSimplexOn_fin`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open scoped ENNReal NNReal Cardinal

universe u v

namespace Papers.arxiv_2210_09971

/-! ### 1. Hausdorff Distance, Realizations, and Gromov–Hausdorff Distance -/

/-- For any nonempty subset $B$ of a pseudometric space $X$, the point-to-set distance
$\mathrm{infDist}(a, B)$ coincides with $\inf_{b \in B} d(a, b)$. -/
theorem infDist_eq_sInf_dist {X : Type*} [PseudoMetricSpace X] (a : X) {B : Set X}
    (hB : B.Nonempty) :
    Metric.infDist a B = sInf ((fun b ↦ dist a b) '' B) := by
  have hbdd : BddBelow ((fun b ↦ dist a b) '' B) :=
    ⟨0, by rintro _ ⟨b, -, rfl⟩; exact dist_nonneg⟩
  refine le_antisymm (le_csInf (hB.image _) ?_)
    ((Metric.le_infDist hB).mpr fun b hb ↦ csInf_le hbdd ⟨b, hb, rfl⟩)
  rintro _ ⟨b, hb, rfl⟩
  exact Metric.infDist_le_dist_of_mem hb

/-- For nonempty bounded subsets $A, B \subseteq X$ of a pseudometric space, the Hausdorff distance
equals $\max\{\sup_{a \in A} \inf_{b \in B} d(a, b), \sup_{b \in B} \inf_{a \in A} d(a, b)\}$. -/
theorem hausdorffDist_eq_max_sSup_infDist {X : Type*} [PseudoMetricSpace X] {A B : Set X}
    (hA : A.Nonempty) (hB : B.Nonempty) (hAb : Bornology.IsBounded A)
    (hBb : Bornology.IsBounded B) :
    Metric.hausdorffDist A B =
      max (sSup ((fun a ↦ Metric.infDist a B) '' A))
        (sSup ((fun b ↦ Metric.infDist b A) '' B)) := by
  have hfin : Metric.hausdorffEDist A B ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hA hB hAb hBb
  have hfin' : Metric.hausdorffEDist B A ≠ ⊤ :=
    Metric.hausdorffEDist_comm (s := A) (t := B) ▸ hfin
  have hbddA : BddAbove ((fun a ↦ Metric.infDist a B) '' A) := ⟨Metric.hausdorffDist A B, by
    rintro _ ⟨a, ha, rfl⟩
    exact Metric.infDist_le_hausdorffDist_of_mem ha hfin⟩
  have hbddB : BddAbove ((fun b ↦ Metric.infDist b A) '' B) := ⟨Metric.hausdorffDist A B, by
    rintro _ ⟨b, hb, rfl⟩
    rw [Metric.hausdorffDist_comm]
    exact Metric.infDist_le_hausdorffDist_of_mem hb hfin'⟩
  refine le_antisymm ?_ (max_le
    (csSup_le (hA.image _) fun _ ⟨a, ha, hr⟩ ↦
      hr ▸ Metric.infDist_le_hausdorffDist_of_mem ha hfin)
    (csSup_le (hB.image _) fun _ ⟨b, hb, hr⟩ ↦ by
      rw [← hr, Metric.hausdorffDist_comm]
      exact Metric.infDist_le_hausdorffDist_of_mem hb hfin'))
  obtain ⟨a₀, ha₀⟩ := hA
  have hM_nonneg : 0 ≤ max (sSup ((fun a ↦ Metric.infDist a B) '' A))
      (sSup ((fun b ↦ Metric.infDist b A) '' B)) :=
    Metric.infDist_nonneg.trans
      ((le_csSup hbddA ⟨a₀, ha₀, rfl⟩).trans (le_max_left _ _))
  exact Metric.hausdorffDist_le_of_infDist hM_nonneg
    (fun a ha ↦ (le_csSup hbddA ⟨a, ha, rfl⟩).trans (le_max_left _ _))
    (fun b hb ↦ (le_csSup hbddB ⟨b, hb, rfl⟩).trans (le_max_right _ _))

/-- Real-valued isometric-realization Gromov–Hausdorff distance between metric spaces $X$ and $Y$,
defined as the infimum of $r \ge 0$ admitting an isometric realization $(X', Y', Z)$ with
extended Hausdorff distance at most $r$. -/
noncomputable def realizationGHDist (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y] :
    ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧
    ∃ M : Metric.GHRealization X Y, Metric.hausdorffEDist M.X' M.Y' ≤ ENNReal.ofReal r}

/-- Equational unfolding of `realizationGHDist`. -/
theorem realizationGHDist_def (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y] :
    realizationGHDist X Y =
      sInf {r : ℝ | 0 ≤ r ∧
        ∃ M : Metric.GHRealization X Y, Metric.hausdorffEDist M.X' M.Y' ≤ ENNReal.ofReal r} :=
  rfl

/-- `realizationGHDist X Y` is always nonnegative. -/
theorem realizationGHDist_nonneg (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y] :
    0 ≤ realizationGHDist X Y :=
  Real.sInf_nonneg fun _ hr ↦ hr.1

private lemma isCorrespondence_univ {X Y : Type*} [Nonempty X] [Nonempty Y] :
    Metric.IsCorrespondence (Set.univ : Set (X × Y)) :=
  Metric.isCorrespondence_iff.mpr
    ⟨fun _ ↦ ⟨Classical.arbitrary Y, trivial⟩, fun _ ↦ ⟨Classical.arbitrary X, trivial⟩⟩

/-- Between nonempty bounded metric spaces, the extended realization Gromov–Hausdorff distance is
finite. -/
theorem realizationEGHDist_ne_top (X : Type u) (Y : Type v)
    [MetricSpace X] [Nonempty X] [BoundedSpace X]
    [MetricSpace Y] [Nonempty Y] [BoundedSpace Y] :
    Metric.realizationEGHDist X Y ≠ ⊤ := by
  rw [Metric.realizationEGHDist_eq_correspondenceEGHDist, Metric.correspondenceEGHDist_def]
  have hle : (⨅ (R : Set (X × Y)) (_ : Metric.IsCorrespondence R), Metric.edistortion R) / 2 ≤
      Metric.edistortion (Set.univ : Set (X × Y)) / 2 := by
    gcongr
    exact iInf₂_le Set.univ isCorrespondence_univ
  exact ne_top_of_le_ne_top
    (ENNReal.div_ne_top (Metric.edistortion_ne_top_of_boundedSpace _) two_ne_zero) hle

/-- On nonempty bounded metric spaces, `realizationGHDist X Y` coincides with the `.toReal`
projection of `Metric.realizationEGHDist X Y`. -/
theorem realizationGHDist_eq_toReal_realizationEGHDist (X : Type u) (Y : Type v)
    [MetricSpace X] [Nonempty X] [BoundedSpace X]
    [MetricSpace Y] [Nonempty Y] [BoundedSpace Y] :
    realizationGHDist X Y = (Metric.realizationEGHDist X Y).toReal := by
  set S : Set ℝ := {r : ℝ | 0 ≤ r ∧
    ∃ M : Metric.GHRealization X Y, Metric.hausdorffEDist M.X' M.Y' ≤ ENNReal.ofReal r}
  have htop : Metric.realizationEGHDist X Y ≠ ⊤ := realizationEGHDist_ne_top X Y
  have hlt_top : Metric.realizationEGHDist X Y < ⊤ := htop.lt_top
  rw [Metric.realizationEGHDist_eq_iInf_hausdorffEDist] at hlt_top
  obtain ⟨M₀, hM₀⟩ := iInf_lt_iff.mp hlt_top
  have hS_ne : S.Nonempty :=
    ⟨(Metric.hausdorffEDist M₀.X' M₀.Y').toReal, ENNReal.toReal_nonneg,
      M₀, (ENNReal.ofReal_toReal hM₀.ne).ge⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hr ↦ hr.1⟩
  rw [realizationGHDist_def]
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set d := (Metric.realizationEGHDist X Y).toReal
    have hd_pos : 0 < d + ε := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hε
    have hd_lt : Metric.realizationEGHDist X Y < ENNReal.ofReal (d + ε) := by
      rw [← ENNReal.ofReal_toReal htop]
      exact (ENNReal.ofReal_lt_ofReal_iff hd_pos).mpr (by linarith)
    rw [Metric.realizationEGHDist_def] at hd_lt
    simp only [iInf_lt_iff, exists_prop] at hd_lt
    obtain ⟨r, hr0, hM, hr_lt⟩ := hd_lt
    have hr_le : r ≤ d + ε := ((ENNReal.ofReal_lt_ofReal_iff hd_pos).mp hr_lt).le
    exact (csInf_le hS_bdd ⟨hr0, hM⟩).trans hr_le
  · refine le_csInf hS_ne fun r ⟨hr0, M, hM⟩ ↦ ?_
    have hle : Metric.realizationEGHDist X Y ≤ ENNReal.ofReal r := by
      rw [Metric.realizationEGHDist_def]
      exact iInf₂_le_of_le r hr0 (iInf_le _ ⟨M, hM⟩)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hr0)

private lemma hausdorffEDist_realization_ne_top {X : Type u} {Y : Type v}
    [MetricSpace X] [Nonempty X] [BoundedSpace X]
    [MetricSpace Y] [Nonempty Y] [BoundedSpace Y]
    (M : Metric.GHRealization X Y) :
    Metric.hausdorffEDist M.X' M.Y' ≠ ⊤ := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  have hX'_ne : M.X'.Nonempty := ⟨(M.isoX x₀).1, (M.isoX x₀).2⟩
  have hY'_ne : M.Y'.Nonempty := ⟨(M.isoY y₀).1, (M.isoY y₀).2⟩
  obtain ⟨CX, hCX⟩ := Metric.isBounded_iff.mp (BoundedSpace.bounded_univ (α := X))
  obtain ⟨CY, hCY⟩ := Metric.isBounded_iff.mp (BoundedSpace.bounded_univ (α := Y))
  have hX'_bdd : Bornology.IsBounded M.X' := Metric.isBounded_iff.mpr ⟨CX, fun a ha b hb ↦ by
    have hd := M.isoX.symm.dist_eq ⟨a, ha⟩ ⟨b, hb⟩
    rw [Subtype.dist_eq] at hd
    exact hd.symm.trans_le (hCX trivial trivial)⟩
  have hY'_bdd : Bornology.IsBounded M.Y' := Metric.isBounded_iff.mpr ⟨CY, fun a ha b hb ↦ by
    have hd := M.isoY.symm.dist_eq ⟨a, ha⟩ ⟨b, hb⟩
    rw [Subtype.dist_eq] at hd
    exact hd.symm.trans_le (hCY trivial trivial)⟩
  exact Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hX'_ne hY'_ne hX'_bdd hY'_bdd

/-- On nonempty bounded metric spaces, `realizationGHDist X Y` equals the infimum of $r \ge 0$
over isometric realizations $(X', Y', Z)$ satisfying $\mathrm{hausdorffDist}(X', Y') \le r$. -/
theorem realizationGHDist_eq_sInf_hausdorffDist (X : Type u) (Y : Type v)
    [MetricSpace X] [Nonempty X] [BoundedSpace X]
    [MetricSpace Y] [Nonempty Y] [BoundedSpace Y] :
    realizationGHDist X Y =
      sInf {r : ℝ | 0 ≤ r ∧
        ∃ M : Metric.GHRealization X Y, Metric.hausdorffDist M.X' M.Y' ≤ r} := by
  rw [realizationGHDist_def]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun hr0 ↦ exists_congr fun M ↦ ?_
  rw [Metric.hausdorffDist,
    ← ENNReal.le_ofReal_iff_toReal_le (hausdorffEDist_realization_ne_top M) hr0]

/-- Left invariance of `realizationGHDist` under isometric equivalence on nonempty bounded metric
spaces. -/
theorem realizationGHDist_isometryEquiv_left {X X' : Type*} {Y : Type*}
    [MetricSpace X] [Nonempty X] [BoundedSpace X]
    [MetricSpace X'] [Nonempty X'] [BoundedSpace X']
    [MetricSpace Y] [Nonempty Y] [BoundedSpace Y]
    (e : X ≃ᵢ X') :
    realizationGHDist X Y = realizationGHDist X' Y := by
  rw [realizationGHDist_eq_toReal_realizationEGHDist,
    realizationGHDist_eq_toReal_realizationEGHDist,
    Metric.realizationEGHDist_eq_correspondenceEGHDist,
    Metric.realizationEGHDist_eq_correspondenceEGHDist,
    Metric.correspondenceEGHDist_isometryEquiv_left e]

/-- On nonempty compact metric spaces, `realizationGHDist X Y` agrees with Mathlib's
`GromovHausdorff.ghDist X Y`. -/
theorem realizationGHDist_eq_ghDist (X : Type u) (Y : Type v)
    [MetricSpace X] [Nonempty X] [CompactSpace X]
    [MetricSpace Y] [Nonempty Y] [CompactSpace Y] :
    realizationGHDist X Y = GromovHausdorff.ghDist X Y := by
  have : BoundedSpace X := Bornology.isBounded_univ.mp Metric.isBounded_of_compactSpace
  have : BoundedSpace Y := Bornology.isBounded_univ.mp Metric.isBounded_of_compactSpace
  rw [realizationGHDist_eq_toReal_realizationEGHDist,
    Metric.realizationEGHDist_eq_correspondenceEGHDist,
    GromovHausdorff.ghDist_eq_toReal_correspondenceEGHDist]

/-! ### 2. Correspondences and the Burago–Burago–Ivanov Distortion Formula -/

/-- For any nonempty relation $R \subseteq X \times Y$ between bounded pseudometric spaces,
`Metric.distortion R` equals $\sup_{(p, q) \in R \times R} |d(p_1, q_1) - d(p_2, q_2)|$. -/
theorem distortion_eq_sSup_abs_dist_sub {X Y : Type*}
    [PseudoMetricSpace X] [BoundedSpace X] [PseudoMetricSpace Y] [BoundedSpace Y]
    {R : Set (X × Y)} (hR : R.Nonempty) :
    Metric.distortion R =
      sSup ((fun pq : (X × Y) × (X × Y) ↦ |dist pq.1.1 pq.2.1 - dist pq.1.2 pq.2.2|) ''
        (R ×ˢ R)) := by
  have hfin : Metric.edistortion R ≠ ⊤ := Metric.edistortion_ne_top_of_boundedSpace R
  set S : Set ℝ :=
    (fun pq : (X × Y) × (X × Y) ↦ |dist pq.1.1 pq.2.1 - dist pq.1.2 pq.2.2|) '' (R ×ˢ R)
  have hS_ne : S.Nonempty := (hR.prod hR).image _
  have hS_bdd : BddAbove S := ⟨Metric.distortion R, by
    rintro _ ⟨⟨p, q⟩, ⟨hp, hq⟩, rfl⟩
    exact Metric.abs_dist_sub_le_distortion hfin hp hq⟩
  refine le_antisymm ?_ (csSup_le hS_ne fun _ ⟨⟨p, q⟩, ⟨hp, hq⟩, hr⟩ ↦
    hr ▸ Metric.abs_dist_sub_le_distortion hfin hp hq)
  obtain ⟨p₀, hp₀⟩ := hR
  have h0 : 0 ≤ sSup S := le_csSup hS_bdd ⟨(p₀, p₀), ⟨hp₀, hp₀⟩, by simp⟩
  rw [Metric.distortion_def]
  refine ENNReal.toReal_le_of_le_ofReal h0 (Metric.edistortion_le_iff.mpr fun p hp q hq ↦ ?_)
  rw [edist_dist, Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal (le_csSup hS_bdd ⟨(p, q), ⟨hp, hq⟩, rfl⟩)

/-- Burago–Burago–Ivanov correspondence formula on nonempty bounded metric spaces:
`realizationGHDist X Y` equals half the infimum of `Metric.distortion R` over correspondences
$R \subseteq X \times Y$. -/
theorem realizationGHDist_eq_half_sInf_distortion (X : Type u) (Y : Type v)
    [MetricSpace X] [Nonempty X] [BoundedSpace X]
    [MetricSpace Y] [Nonempty Y] [BoundedSpace Y] :
    realizationGHDist X Y =
      (1 / 2) * sInf (Metric.distortion '' {R : Set (X × Y) | Metric.IsCorrespondence R}) := by
  set C : Set (Set (X × Y)) := {R : Set (X × Y) | Metric.IsCorrespondence R}
  have hC_ne : (Metric.distortion '' C).Nonempty :=
    ⟨Metric.distortion (Set.univ : Set (X × Y)), Set.univ, isCorrespondence_univ, rfl⟩
  have hC_bdd : BddBelow (Metric.distortion '' C) :=
    ⟨0, by rintro _ ⟨R, -, rfl⟩; exact Metric.distortion_nonneg R⟩
  have htop : Metric.realizationEGHDist X Y ≠ ⊤ := realizationEGHDist_ne_top X Y
  have hI_eq : ⨅ (R : Set (X × Y)) (_ : Metric.IsCorrespondence R), Metric.edistortion R =
      2 * Metric.realizationEGHDist X Y :=
    (Metric.two_mul_realizationEGHDist_eq_iInf_edistortion X Y).symm
  have hI_ne_top :
      (⨅ (R : Set (X × Y)) (_ : Metric.IsCorrespondence R), Metric.edistortion R) ≠ ⊤ := by
    rw [hI_eq]
    exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top htop
  have htwo : 2 * realizationGHDist X Y = sInf (Metric.distortion '' C) := by
    have hlhs : 2 * realizationGHDist X Y =
        (⨅ (R : Set (X × Y)) (_ : Metric.IsCorrespondence R), Metric.edistortion R).toReal := by
      rw [hI_eq, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
        realizationGHDist_eq_toReal_realizationEGHDist]
    rw [hlhs]
    refine le_antisymm ?_ ?_
    · refine le_csInf hC_ne ?_
      rintro _ ⟨R, hR, rfl⟩
      rw [Metric.distortion_def]
      exact ENNReal.toReal_mono (Metric.edistortion_ne_top_of_boundedSpace R) (iInf₂_le R hR)
    · have h0 : 0 ≤ sInf (Metric.distortion '' C) :=
        le_csInf hC_ne fun _ ⟨R, _, hr⟩ ↦ hr ▸ Metric.distortion_nonneg R
      have hle : ENNReal.ofReal (sInf (Metric.distortion '' C)) ≤
          ⨅ (R : Set (X × Y)) (_ : Metric.IsCorrespondence R), Metric.edistortion R := by
        refine le_iInf₂ fun R hR ↦ ?_
        rw [← Metric.ofReal_distortion (Metric.edistortion_ne_top_of_boundedSpace R)]
        exact ENNReal.ofReal_le_ofReal (csInf_le hC_bdd ⟨R, hR, rfl⟩)
      simpa only [ENNReal.toReal_ofReal h0] using ENNReal.toReal_mono hI_ne_top hle
  linarith

/-- Upper bound on `realizationGHDist X Y` from a correspondence $R \subseteq X \times Y$. -/
theorem realizationGHDist_le_of_isCorrespondence {X : Type u} {Y : Type v}
    [MetricSpace X] [Nonempty X] [BoundedSpace X]
    [MetricSpace Y] [Nonempty Y] [BoundedSpace Y]
    {R : Set (X × Y)} (hR : Metric.IsCorrespondence R) :
    realizationGHDist X Y ≤ (1 / 2) * Metric.distortion R := by
  rw [realizationGHDist_eq_half_sInf_distortion]
  have hbdd : BddBelow (Metric.distortion '' {S : Set (X × Y) | Metric.IsCorrespondence S}) :=
    ⟨0, by rintro _ ⟨S, -, rfl⟩; exact Metric.distortion_nonneg S⟩
  gcongr
  exact csInf_le hbdd ⟨R, hR, rfl⟩

/-- Burago–Burago–Ivanov correspondence formula on nonempty compact metric spaces for
`GromovHausdorff.ghDist`. -/
theorem ghDist_eq_half_sInf_distortion (X : Type u) (Y : Type v)
    [MetricSpace X] [Nonempty X] [CompactSpace X]
    [MetricSpace Y] [Nonempty Y] [CompactSpace Y] :
    GromovHausdorff.ghDist X Y =
      (1 / 2) * sInf (Metric.distortion '' {R : Set (X × Y) | Metric.IsCorrespondence R}) := by
  have : BoundedSpace X := Bornology.isBounded_univ.mp Metric.isBounded_of_compactSpace
  have : BoundedSpace Y := Bornology.isBounded_univ.mp Metric.isBounded_of_compactSpace
  rw [← realizationGHDist_eq_ghDist, realizationGHDist_eq_half_sInf_distortion]

/-- Upper bound on `GromovHausdorff.ghDist X Y` from a correspondence $R \subseteq X \times Y$. -/
theorem ghDist_le_of_isCorrespondence {X : Type u} {Y : Type v}
    [MetricSpace X] [Nonempty X] [CompactSpace X]
    [MetricSpace Y] [Nonempty Y] [CompactSpace Y]
    {R : Set (X × Y)} (hR : Metric.IsCorrespondence R) :
    GromovHausdorff.ghDist X Y ≤ (1 / 2) * Metric.distortion R := by
  have : BoundedSpace X := Bornology.isBounded_univ.mp Metric.isBounded_of_compactSpace
  have : BoundedSpace Y := Bornology.isBounded_univ.mp Metric.isBounded_of_compactSpace
  rw [← realizationGHDist_eq_ghDist]
  exact realizationGHDist_le_of_isCorrespondence hR

/-! ### 3. Chain Pseudo-Ultrametric, Ultrametric Quotient, and Mémoli's Theorem -/

/-- Maximum step length $\max_{0 \le i \le n} d(c_i, c_{i+1})$ of a finite chain
$c : \mathrm{Fin}(n + 2) \to X$ in a pseudometric space. -/
noncomputable def chainMaxStep {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (c : Fin (n + 2) → X) : ℝ :=
  (Finset.univ.image fun i : Fin (n + 1) ↦ dist (c i.castSucc) (c i.succ)).max' (by simp)

/-- Equational unfolding of `chainMaxStep`. -/
theorem chainMaxStep_def {X : Type*} [PseudoMetricSpace X] {n : ℕ} (c : Fin (n + 2) → X) :
    chainMaxStep c =
      (Finset.univ.image fun i : Fin (n + 1) ↦ dist (c i.castSucc) (c i.succ)).max'
        (by simp) :=
  rfl

/-- Every consecutive step of a chain is bounded by `chainMaxStep c`. -/
theorem dist_step_le_chainMaxStep {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (c : Fin (n + 2) → X) (i : Fin (n + 1)) :
    dist (c i.castSucc) (c i.succ) ≤ chainMaxStep c := by
  rw [chainMaxStep_def]
  exact Finset.le_max' _ _
    (Finset.mem_image_of_mem (fun j : Fin (n + 1) ↦ dist (c j.castSucc) (c j.succ))
      (Finset.mem_univ i))

/-- `chainMaxStep c ≤ r` if and only if every consecutive step has length at most `r`. -/
@[simp, grind =]
theorem chainMaxStep_le_iff {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    {c : Fin (n + 2) → X} {r : ℝ} :
    chainMaxStep c ≤ r ↔ ∀ i : Fin (n + 1), dist (c i.castSucc) (c i.succ) ≤ r := by
  simp [chainMaxStep_def]

/-- `chainMaxStep c` is nonnegative. -/
theorem chainMaxStep_nonneg {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (c : Fin (n + 2) → X) : 0 ≤ chainMaxStep c :=
  dist_nonneg.trans (dist_step_le_chainMaxStep c 0)

/-- Mémoli's chain pseudo-ultrametric $u_X(x, y) = \inf\{\max_i d(x_i, x_{i+1})\}$ over all finite
chains $x = x_0, \dots, x_{n+1} = y$ in $X$. -/
noncomputable def ultrametricChainDist {X : Type*} [PseudoMetricSpace X] (x y : X) : ℝ :=
  sInf {r : ℝ | ∃ (n : ℕ) (c : Fin (n + 2) → X),
    c 0 = x ∧ c (Fin.last (n + 1)) = y ∧ chainMaxStep c = r}

/-- Equational unfolding of `ultrametricChainDist`. -/
theorem ultrametricChainDist_def {X : Type*} [PseudoMetricSpace X] (x y : X) :
    ultrametricChainDist x y =
      sInf {r : ℝ | ∃ (n : ℕ) (c : Fin (n + 2) → X),
        c 0 = x ∧ c (Fin.last (n + 1)) = y ∧ chainMaxStep c = r} :=
  rfl

private lemma chainSet_bddBelow {X : Type*} [PseudoMetricSpace X] (x y : X) :
    BddBelow {r : ℝ | ∃ (n : ℕ) (c : Fin (n + 2) → X),
      c 0 = x ∧ c (Fin.last (n + 1)) = y ∧ chainMaxStep c = r} :=
  ⟨0, by rintro _ ⟨n, c, -, -, rfl⟩; exact chainMaxStep_nonneg c⟩

private lemma twoPointChain_maxStep {X : Type*} [PseudoMetricSpace X] (x y : X) :
    chainMaxStep (fun k : Fin 2 ↦ if k = 0 then x else y) = dist x y := by
  refine le_antisymm ?_ ?_
  · rw [chainMaxStep_le_iff]
    intro i
    fin_cases i
    simp
  · simpa using dist_step_le_chainMaxStep (fun k : Fin 2 ↦ if k = 0 then x else y) 0

private lemma chainSet_nonempty {X : Type*} [PseudoMetricSpace X] (x y : X) :
    {r : ℝ | ∃ (n : ℕ) (c : Fin (n + 2) → X),
      c 0 = x ∧ c (Fin.last (n + 1)) = y ∧ chainMaxStep c = r}.Nonempty :=
  ⟨dist x y, 0, fun k : Fin 2 ↦ if k = 0 then x else y, rfl, by simp,
    twoPointChain_maxStep x y⟩

/-- For any chain $c$ from $x$ to $y$, `ultrametricChainDist x y ≤ chainMaxStep c`. -/
theorem ultrametricChainDist_le_chainMaxStep {X : Type*} [PseudoMetricSpace X]
    {x y : X} {n : ℕ} (c : Fin (n + 2) → X) (hx : c 0 = x) (hy : c (Fin.last (n + 1)) = y) :
    ultrametricChainDist x y ≤ chainMaxStep c :=
  csInf_le (chainSet_bddBelow x y) ⟨n, c, hx, hy, rfl⟩

/-- Greatest-lower-bound characterization of `ultrametricChainDist x y`. -/
theorem le_ultrametricChainDist_iff {X : Type*} [PseudoMetricSpace X] {x y : X} {b : ℝ} :
    b ≤ ultrametricChainDist x y ↔
      ∀ (n : ℕ) (c : Fin (n + 2) → X), c 0 = x → c (Fin.last (n + 1)) = y →
        b ≤ chainMaxStep c := by
  rw [ultrametricChainDist_def, le_csInf_iff (chainSet_bddBelow x y) (chainSet_nonempty x y)]
  exact ⟨fun h n c hx hy ↦ h (chainMaxStep c) ⟨n, c, hx, hy, rfl⟩,
    by rintro h _ ⟨n, c, hx, hy, rfl⟩; exact h n c hx hy⟩

/-- `ultrametricChainDist` is nonnegative. -/
theorem ultrametricChainDist_nonneg {X : Type*} [PseudoMetricSpace X] (x y : X) :
    0 ≤ ultrametricChainDist x y :=
  le_ultrametricChainDist_iff.mpr fun _ c _ _ ↦ chainMaxStep_nonneg c

/-- `ultrametricChainDist x y` is bounded above by the ambient distance `dist x y`. -/
theorem ultrametricChainDist_le_dist {X : Type*} [PseudoMetricSpace X] (x y : X) :
    ultrametricChainDist x y ≤ dist x y := by
  have h := ultrametricChainDist_le_chainMaxStep (x := x) (y := y) (n := 0)
    (fun k : Fin 2 ↦ if k = 0 then x else y) rfl (by simp)
  rwa [twoPointChain_maxStep] at h

/-- Self-distance vanishes under `ultrametricChainDist`. -/
@[simp, grind =]
theorem ultrametricChainDist_self {X : Type*} [PseudoMetricSpace X] (x : X) :
    ultrametricChainDist x x = 0 :=
  le_antisymm ((ultrametricChainDist_le_dist x x).trans_eq (dist_self x))
    (ultrametricChainDist_nonneg x x)

private lemma ultrametricChainDist_comm_le {X : Type*} [PseudoMetricSpace X] (x y : X) :
    ultrametricChainDist y x ≤ ultrametricChainDist x y := by
  refine le_ultrametricChainDist_iff.mpr fun n c hx hy ↦ ?_
  let c' : Fin (n + 2) → X := fun k ↦ c k.rev
  have hc'0 : c' 0 = y := by simp [c', hy]
  have hc'last : c' (Fin.last (n + 1)) = x := by simp [c', hx]
  refine (ultrametricChainDist_le_chainMaxStep c' hc'0 hc'last).trans ?_
  rw [chainMaxStep_le_iff]
  intro i
  have hcast : i.castSucc.rev = i.rev.succ := by ext; simp; omega
  have hsucc : i.succ.rev = i.rev.castSucc := by ext; simp
  change dist (c i.castSucc.rev) (c i.succ.rev) ≤ chainMaxStep c
  rw [hcast, hsucc, dist_comm]
  exact dist_step_le_chainMaxStep c i.rev

/-- Symmetry of `ultrametricChainDist`. -/
theorem ultrametricChainDist_comm {X : Type*} [PseudoMetricSpace X] (x y : X) :
    ultrametricChainDist x y = ultrametricChainDist y x :=
  le_antisymm (ultrametricChainDist_comm_le y x) (ultrametricChainDist_comm_le x y)

/-- Ultrametric strong triangle inequality for `ultrametricChainDist`:
$u_X(x, z) \le \max\{u_X(x, y), u_X(y, z)\}$. -/
theorem ultrametricChainDist_triangle_max {X : Type*} [PseudoMetricSpace X] (x y z : X) :
    ultrametricChainDist x z ≤ max (ultrametricChainDist x y) (ultrametricChainDist y z) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlt₁ : ultrametricChainDist x y < ultrametricChainDist x y + ε := by linarith
  have hlt₂ : ultrametricChainDist y z < ultrametricChainDist y z + ε := by linarith
  rw [ultrametricChainDist_def, csInf_lt_iff (chainSet_bddBelow x y) (chainSet_nonempty x y)]
    at hlt₁
  rw [ultrametricChainDist_def, csInf_lt_iff (chainSet_bddBelow y z) (chainSet_nonempty y z)]
    at hlt₂
  obtain ⟨_, ⟨n₁, c₁, hc₁0, hc₁l, rfl⟩, hc₁_lt⟩ := hlt₁
  obtain ⟨_, ⟨n₂, c₂, hc₂0, hc₂l, rfl⟩, hc₂_lt⟩ := hlt₂
  let c : Fin ((n₁ + n₂ + 1) + 2) → X := fun k ↦
    if hk : k.val ≤ n₁ + 1 then c₁ ⟨k.val, by omega⟩
    else c₂ ⟨k.val - (n₁ + 1), by omega⟩
  have hc0 : c 0 = x := by simp [c, hc₁0]
  have hcl : c (Fin.last (n₁ + n₂ + 2)) = z := by
    dsimp only [c]
    split_ifs with hk
    · simp only [Fin.val_last] at hk; omega
    · refine Eq.trans (congrArg c₂ ?_) hc₂l
      ext; simp; omega
  refine (ultrametricChainDist_le_chainMaxStep c hc0 hcl).trans ?_
  rw [chainMaxStep_le_iff]
  intro i
  by_cases hi₁ : i.val ≤ n₁
  · let j : Fin (n₁ + 1) := ⟨i.val, by omega⟩
    have heq₁ : c i.castSucc = c₁ j.castSucc := by
      dsimp only [c]; split_ifs with hk
      · rfl
      · simp only [Fin.val_castSucc] at hk; omega
    have heq₂ : c i.succ = c₁ j.succ := by
      dsimp only [c]; split_ifs with hk
      · rfl
      · simp only [Fin.val_succ] at hk; omega
    rw [heq₁, heq₂]
    exact (dist_step_le_chainMaxStep c₁ j).trans
      (hc₁_lt.le.trans (add_le_add_left (le_max_left _ _) _))
  · by_cases hi₂ : i.val = n₁ + 1
    · have heq₁ : c i.castSucc = c₂ (0 : Fin (n₂ + 1)).castSucc := by
        dsimp only [c]; split_ifs with hk
        · have hlast : (⟨i.castSucc.val, by omega⟩ : Fin (n₁ + 2)) = Fin.last (n₁ + 1) := by
            ext; simp [Fin.val_castSucc, hi₂]
          rw [hlast, hc₁l, ← hc₂0]; rfl
        · simp only [Fin.val_castSucc, hi₂, le_refl, not_true_eq_false] at hk
      have heq₂ : c i.succ = c₂ (0 : Fin (n₂ + 1)).succ := by
        dsimp only [c]; split_ifs with hk
        · simp only [Fin.val_succ, hi₂] at hk; omega
        · congr 1; ext; simp [Fin.val_succ, hi₂]
      rw [heq₁, heq₂]
      exact (dist_step_le_chainMaxStep c₂ 0).trans
        (hc₂_lt.le.trans (add_le_add_left (le_max_right _ _) _))
    · let j : Fin (n₂ + 1) := ⟨i.val - (n₁ + 1), by omega⟩
      have heq₁ : c i.castSucc = c₂ j.castSucc := by
        dsimp only [c]; split_ifs with hk
        · simp only [Fin.val_castSucc] at hk; omega
        · congr 1
      have heq₂ : c i.succ = c₂ j.succ := by
        dsimp only [c]; split_ifs with hk
        · simp only [Fin.val_succ] at hk; omega
        · congr 1; ext; simp [Fin.val_succ, j]; omega
      rw [heq₁, heq₂]
      exact (dist_step_le_chainMaxStep c₂ j).trans
        (hc₂_lt.le.trans (add_le_add_left (le_max_right _ _) _))

/-- Type copy of $X$ endowed with Mémoli's chain pseudo-ultrametric $u_X$. -/
@[ext]
structure ChainPseudoUltrametric (X : Type u) : Type u where
  /-- Underlying point of $X$. -/
  val : X

namespace ChainPseudoUltrametric

/-- Canonical map sending $x \in X$ to `ChainPseudoUltrametric X`. -/
def ofVal {X : Type*} (x : X) : ChainPseudoUltrametric X := ⟨x⟩

/-- Equational unfolding of `ChainPseudoUltrametric.ofVal`. -/
theorem ofVal_def {X : Type*} (x : X) : ofVal x = ⟨x⟩ := rfl

@[simp, grind =]
theorem ofVal_val {X : Type*} (x : X) : (ofVal x).val = x := rfl

@[simp, grind =]
theorem val_ofVal {X : Type*} (x : ChainPseudoUltrametric X) : ofVal x.val = x := rfl

/-- Canonical equivalence between `ChainPseudoUltrametric X` and `X`. -/
def equivVal (X : Type*) : ChainPseudoUltrametric X ≃ X :=
  ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =]
theorem equivVal_apply {X : Type*} (x : ChainPseudoUltrametric X) : equivVal X x = x.val := rfl

@[simp, grind =]
theorem equivVal_symm_apply {X : Type*} (x : X) : (equivVal X).symm x = ofVal x := rfl

instance instNonempty {X : Type*} [Nonempty X] : Nonempty (ChainPseudoUltrametric X) :=
  (equivVal X).nonempty

instance instInhabited {X : Type*} [Inhabited X] : Inhabited (ChainPseudoUltrametric X) :=
  ⟨⟨default⟩⟩

/-- Pseudo-ultrametric space structure on `ChainPseudoUltrametric X` with distance
`ultrametricChainDist`. -/
noncomputable instance instPseudoMetricSpace {X : Type*} [PseudoMetricSpace X] :
    PseudoMetricSpace (ChainPseudoUltrametric X) where
  dist x y := ultrametricChainDist x.val y.val
  dist_self x := ultrametricChainDist_self x.val
  dist_comm x y := ultrametricChainDist_comm x.val y.val
  dist_triangle x y z :=
    (ultrametricChainDist_triangle_max x.val y.val z.val).trans
      (max_le_add_of_nonneg (ultrametricChainDist_nonneg _ _) (ultrametricChainDist_nonneg _ _))

@[simp, grind =]
theorem dist_eq {X : Type*} [PseudoMetricSpace X] (x y : ChainPseudoUltrametric X) :
    dist x y = ultrametricChainDist x.val y.val :=
  rfl

/-- `ChainPseudoUltrametric X` satisfies the ultrametric triangle inequality. -/
instance instIsUltrametricDist {X : Type*} [PseudoMetricSpace X] :
    IsUltrametricDist (ChainPseudoUltrametric X) :=
  ⟨fun x y z ↦ ultrametricChainDist_triangle_max x.val y.val z.val⟩

/-- `ofVal : X → ChainPseudoUltrametric X` is $1$-Lipschitz. -/
theorem lipschitzWith_ofVal {X : Type*} [PseudoMetricSpace X] :
    LipschitzWith 1 (ofVal : X → ChainPseudoUltrametric X) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa only [NNReal.coe_one, one_mul, dist_eq, ofVal_val] using ultrametricChainDist_le_dist x y

/-- `ofVal : X → ChainPseudoUltrametric X` is continuous. -/
theorem continuous_ofVal {X : Type*} [PseudoMetricSpace X] :
    Continuous (ofVal : X → ChainPseudoUltrametric X) :=
  lipschitzWith_ofVal.continuous

instance instBoundedSpace {X : Type*} [PseudoMetricSpace X] [BoundedSpace X] :
    BoundedSpace (ChainPseudoUltrametric X) where
  bounded_univ := by
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp (BoundedSpace.bounded_univ (α := X))
    exact Metric.isBounded_iff.mpr ⟨C, fun x _ y _ ↦
      (ultrametricChainDist_le_dist x.val y.val).trans (hC trivial trivial)⟩

instance instCompactSpace {X : Type*} [PseudoMetricSpace X] [CompactSpace X] :
    CompactSpace (ChainPseudoUltrametric X) where
  isCompact_univ := by
    rw [← (equivVal X).symm.surjective.range_eq]
    exact isCompact_range continuous_ofVal

end ChainPseudoUltrametric

/-- Mémoli's ultrametric quotient $\mathbf{U}(X)$, defined as the metric separation quotient of
$(X, u_X)$. -/
abbrev UltrametricQuotient (X : Type u) [PseudoMetricSpace X] : Type u :=
  SeparationQuotient (ChainPseudoUltrametric X)

/-- Canonical quotient map $X \to \mathbf{U}(X)$. -/
def ultrametricQuotientMk {X : Type*} [PseudoMetricSpace X] (x : X) : UltrametricQuotient X :=
  SeparationQuotient.mk ⟨x⟩

/-- Equational unfolding of `ultrametricQuotientMk`. -/
theorem ultrametricQuotientMk_def {X : Type*} [PseudoMetricSpace X] (x : X) :
    ultrametricQuotientMk x = SeparationQuotient.mk ⟨x⟩ :=
  rfl

/-- Surjectivity of `ultrametricQuotientMk : X → UltrametricQuotient X`. -/
theorem ultrametricQuotientMk_surjective {X : Type*} [PseudoMetricSpace X] :
    Function.Surjective (ultrametricQuotientMk (X := X)) := fun q ↦ by
  obtain ⟨⟨x⟩, rfl⟩ := SeparationQuotient.surjective_mk q
  exact ⟨x, rfl⟩

/-- Distance in `UltrametricQuotient X` recovers `ultrametricChainDist`. -/
@[simp, grind =]
theorem dist_ultrametricQuotientMk {X : Type*} [PseudoMetricSpace X] (x y : X) :
    dist (ultrametricQuotientMk x) (ultrametricQuotientMk y) = ultrametricChainDist x y :=
  SeparationQuotient.dist_mk (⟨x⟩ : ChainPseudoUltrametric X) (⟨y⟩ : ChainPseudoUltrametric X)

/-- Two points identify in `UltrametricQuotient X` if and only if their chain pseudo-ultrametric
distance vanishes. -/
theorem ultrametricQuotientMk_eq_iff {X : Type*} [PseudoMetricSpace X] (x y : X) :
    ultrametricQuotientMk x = ultrametricQuotientMk y ↔ ultrametricChainDist x y = 0 := by
  rw [← dist_eq_zero, dist_ultrametricQuotientMk]

/-- `UltrametricQuotient X` is an ultrametric space. -/
instance instIsUltrametricDistUltrametricQuotient {X : Type*} [PseudoMetricSpace X] :
    IsUltrametricDist (UltrametricQuotient X) where
  dist_triangle_max q₁ q₂ q₃ := by
    obtain ⟨x₁, rfl⟩ := ultrametricQuotientMk_surjective q₁
    obtain ⟨x₂, rfl⟩ := ultrametricQuotientMk_surjective q₂
    obtain ⟨x₃, rfl⟩ := ultrametricQuotientMk_surjective q₃
    simpa only [dist_ultrametricQuotientMk] using ultrametricChainDist_triangle_max x₁ x₂ x₃

/-- `UltrametricQuotient X` is bounded whenever `X` is bounded. -/
theorem boundedSpace_ultrametricQuotient (X : Type*) [PseudoMetricSpace X] [BoundedSpace X] :
    BoundedSpace (UltrametricQuotient X) :=
  inferInstance

/-- `UltrametricQuotient X` is compact whenever `X` is compact. -/
instance instCompactSpaceUltrametricQuotient {X : Type*} [PseudoMetricSpace X] [CompactSpace X] :
    CompactSpace (UltrametricQuotient X) where
  isCompact_univ := by
    rw [← SeparationQuotient.surjective_mk.range_eq]
    exact isCompact_range SeparationQuotient.continuous_mk

/-- `UltrametricQuotient X` is compact whenever `X` is compact. -/
theorem compactSpace_ultrametricQuotient (X : Type*) [PseudoMetricSpace X] [CompactSpace X] :
    CompactSpace (UltrametricQuotient X) :=
  inferInstance

private lemma ultrametricChainDist_sub_le_distortion {X Y : Type*}
    [PseudoMetricSpace X] [BoundedSpace X] [PseudoMetricSpace Y] [BoundedSpace Y]
    {R : Set (X × Y)} (hR : Metric.IsCorrespondence R)
    {x x' : X} {y y' : Y} (hxy : (x, y) ∈ R) (hx'y' : (x', y') ∈ R) :
    ultrametricChainDist y y' - ultrametricChainDist x x' ≤ Metric.distortion R := by
  have hfin : Metric.edistortion R ≠ ⊤ := Metric.edistortion_ne_top_of_boundedSpace R
  have hbound : ultrametricChainDist y y' - Metric.distortion R ≤ ultrametricChainDist x x' := by
    refine le_ultrametricChainDist_iff.mpr fun n c hx hx' ↦ ?_
    classical
    let d : Fin (n + 2) → Y := fun k ↦
      if k = 0 then y else if k = Fin.last (n + 1) then y' else (hR.1 (c k)).choose
    have hd_mem : ∀ k : Fin (n + 2), (c k, d k) ∈ R := fun k ↦ by
      dsimp only [d]; split_ifs with h0 hlast
      · subst h0; rwa [hx]
      · subst hlast; rwa [hx']
      · exact (hR.1 (c k)).choose_spec
    have hd0 : d 0 = y := by simp [d]
    have hdl : d (Fin.last (n + 1)) = y' := by simp [d, Fin.last_pos.ne']
    have hstep : chainMaxStep d ≤ chainMaxStep c + Metric.distortion R :=
      chainMaxStep_le_iff.mpr fun i ↦ by
        have habs := Metric.abs_dist_sub_le_distortion hfin (hd_mem i.castSucc) (hd_mem i.succ)
        linarith [(abs_sub_le_iff.mp habs).2, dist_step_le_chainMaxStep c i]
    linarith [ultrametricChainDist_le_chainMaxStep d hd0 hdl]
  linarith

/-- Mémoli's Gromov–Hausdorff contraction theorem on nonempty bounded metric spaces:
$d_{\mathrm{GH}}(\mathbf{U}(X), \mathbf{U}(Y)) \le d_{\mathrm{GH}}(X, Y)$. -/
theorem realizationGHDist_ultrametricQuotient_le (X : Type u) (Y : Type v)
    [MetricSpace X] [Nonempty X] [BoundedSpace X]
    [MetricSpace Y] [Nonempty Y] [BoundedSpace Y] :
    realizationGHDist (UltrametricQuotient X) (UltrametricQuotient Y) ≤
      realizationGHDist X Y := by
  have htwo_rhs : 2 * realizationGHDist X Y =
      sInf (Metric.distortion '' {R : Set (X × Y) | Metric.IsCorrespondence R}) := by
    rw [realizationGHDist_eq_half_sInf_distortion X Y]
    ring
  have hC_ne :
      (Metric.distortion '' {R : Set (X × Y) | Metric.IsCorrespondence R}).Nonempty :=
    ⟨Metric.distortion (Set.univ : Set (X × Y)), Set.univ, isCorrespondence_univ, rfl⟩
  suffices hmul : 2 * realizationGHDist (UltrametricQuotient X) (UltrametricQuotient Y) ≤
      2 * realizationGHDist X Y by linarith
  rw [htwo_rhs]
  refine le_csInf hC_ne ?_
  rintro _ ⟨R, hR, rfl⟩
  let R' : Set (UltrametricQuotient X × UltrametricQuotient Y) :=
    Prod.map ultrametricQuotientMk ultrametricQuotientMk '' R
  have hR' : Metric.IsCorrespondence R' := by
    refine ⟨fun qx ↦ ?_, fun qy ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := ultrametricQuotientMk_surjective qx
      obtain ⟨y, hxy⟩ := hR.1 x
      exact ⟨ultrametricQuotientMk y, (x, y), hxy, rfl⟩
    · obtain ⟨y, rfl⟩ := ultrametricQuotientMk_surjective qy
      obtain ⟨x, hxy⟩ := hR.2 y
      exact ⟨ultrametricQuotientMk x, (x, y), hxy, rfl⟩
  have hle_R' := realizationGHDist_le_of_isCorrespondence hR'
  have hdis_R' : Metric.distortion R' ≤ Metric.distortion R := by
    rw [Metric.distortion_def]
    refine ENNReal.toReal_le_of_le_ofReal (Metric.distortion_nonneg R)
      (Metric.edistortion_le_iff.mpr ?_)
    rintro _ ⟨⟨x, y⟩, hxy, rfl⟩ _ ⟨⟨x', y'⟩, hx'y', rfl⟩
    simp only [Prod.map_apply, edist_dist, Real.dist_eq, dist_ultrametricQuotientMk]
    refine ENNReal.ofReal_le_ofReal (abs_sub_le_iff.mpr ⟨?_, ?_⟩)
    · have hsym := ultrametricChainDist_sub_le_distortion hR.inv
        (x := y) (x' := y') (y := x) (y' := x') hxy hx'y'
      rwa [Metric.distortion_inv] at hsym
    · exact ultrametricChainDist_sub_le_distortion hR hxy hx'y'
  linarith

/-- Mémoli's Gromov–Hausdorff contraction theorem on nonempty compact metric spaces for
`GromovHausdorff.ghDist`. -/
theorem ghDist_ultrametricQuotient_le (X : Type u) (Y : Type v)
    [MetricSpace X] [Nonempty X] [CompactSpace X]
    [MetricSpace Y] [Nonempty Y] [CompactSpace Y] :
    GromovHausdorff.ghDist (UltrametricQuotient X) (UltrametricQuotient Y) ≤
      GromovHausdorff.ghDist X Y := by
  have : BoundedSpace X := Bornology.isBounded_univ.mp Metric.isBounded_of_compactSpace
  have : BoundedSpace Y := Bornology.isBounded_univ.mp Metric.isBounded_of_compactSpace
  rw [← realizationGHDist_eq_ghDist, ← realizationGHDist_eq_ghDist]
  exact realizationGHDist_ultrametricQuotient_le X Y

/-! ### 4. Metric Simplexes, Partitions, and the Simplex Distance Theorem -/

/-- A metric space $X$ is a metric simplex if all pairs of distinct points have equal distance. -/
def IsMetricSimplex (X : Type*) [MetricSpace X] : Prop :=
  ∀ x₁ y₁ x₂ y₂ : X, x₁ ≠ y₁ → x₂ ≠ y₂ → dist x₁ y₁ = dist x₂ y₂

/-- Equational unfolding of `IsMetricSimplex`. -/
theorem isMetricSimplex_def (X : Type*) [MetricSpace X] :
    IsMetricSimplex X = (∀ x₁ y₁ x₂ y₂ : X, x₁ ≠ y₁ → x₂ ≠ y₂ → dist x₁ y₁ = dist x₂ y₂) :=
  rfl

/-- Logical characterization of `IsMetricSimplex`. -/
@[simp, grind =]
theorem isMetricSimplex_iff {X : Type*} [MetricSpace X] :
    IsMetricSimplex X ↔ ∀ x₁ y₁ x₂ y₂ : X, x₁ ≠ y₁ → x₂ ≠ y₂ → dist x₁ y₁ = dist x₂ y₂ :=
  Iff.rfl

/-- Metric simplex on index type `I` with edge length $r \in \mathbb{R}_{\ge 0}$, assigning
distance $0$ on the diagonal and $r$ to all distinct pairs. -/
@[ext]
structure MetricSimplexOn (r : ℝ≥0) (I : Type u) : Type u where
  /-- Underlying index in `I`. -/
  val : I

namespace MetricSimplexOn

/-- Canonical wrapper sending $i \in I$ to `MetricSimplexOn r I`. -/
def ofVal (r : ℝ≥0) {I : Type u} (i : I) : MetricSimplexOn r I := ⟨i⟩

/-- Equational unfolding of `MetricSimplexOn.ofVal`. -/
theorem ofVal_def (r : ℝ≥0) {I : Type u} (i : I) : ofVal r i = ⟨i⟩ := rfl

@[simp, grind =]
theorem ofVal_val (r : ℝ≥0) {I : Type u} (i : I) : (ofVal r i).val = i := rfl

@[simp, grind =]
theorem val_ofVal {r : ℝ≥0} {I : Type u} (x : MetricSimplexOn r I) : ofVal r x.val = x := rfl

/-- Canonical equivalence between `MetricSimplexOn r I` and `I`. -/
def equivVal (r : ℝ≥0) (I : Type u) : MetricSimplexOn r I ≃ I :=
  ⟨val, ofVal r, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =]
theorem equivVal_apply {r : ℝ≥0} {I : Type u} (x : MetricSimplexOn r I) :
    equivVal r I x = x.val := rfl

@[simp, grind =]
theorem equivVal_symm_apply {r : ℝ≥0} {I : Type u} (i : I) :
    (equivVal r I).symm i = ofVal r i := rfl

instance instNonempty {r : ℝ≥0} {I : Type u} [Nonempty I] : Nonempty (MetricSimplexOn r I) :=
  (equivVal r I).nonempty

instance instNontrivial {r : ℝ≥0} {I : Type u} [Nontrivial I] :
    Nontrivial (MetricSimplexOn r I) :=
  (equivVal r I).nontrivial

instance instFinite {r : ℝ≥0} {I : Type u} [Finite I] : Finite (MetricSimplexOn r I) :=
  Finite.of_equiv I (equivVal r I).symm

noncomputable instance instFintype {r : ℝ≥0} {I : Type u} [Fintype I] :
    Fintype (MetricSimplexOn r I) :=
  Fintype.ofEquiv I (equivVal r I).symm

/-- Pseudometric space structure on `MetricSimplexOn r I` with off-diagonal distance $r$. -/
noncomputable instance instPseudoMetricSpace {r : ℝ≥0} {I : Type u} :
    PseudoMetricSpace (MetricSimplexOn r I) where
  dist x y := @ite ℝ (x.val = y.val) (Classical.propDecidable _) 0 (r : ℝ)
  dist_self x := by simp
  dist_comm x y := by
    split_ifs <;> first | rfl | (exfalso; rename_i h₁ h₂; exact h₁ h₂.symm) |
      (exfalso; rename_i h₁ h₂; exact h₂ h₁.symm)
  dist_triangle x y z := by
    have hr : 0 ≤ (r : ℝ) := r.coe_nonneg
    split_ifs <;> first | linarith | (exfalso; rename_i hxz hxy hyz; exact hxz (hxy.trans hyz))

/-- Equational unfolding of distance in `MetricSimplexOn r I`. -/
theorem dist_def {r : ℝ≥0} {I : Type u} (x y : MetricSimplexOn r I) :
    dist x y = @ite ℝ (x.val = y.val) (Classical.propDecidable _) 0 (r : ℝ) := rfl

/-- Metric space structure on `MetricSimplexOn r I` when $r \ne 0$. -/
noncomputable instance instMetricSpace {r : ℝ≥0} [NeZero r] {I : Type u} :
    MetricSpace (MetricSimplexOn r I) where
  toPseudoMetricSpace := instPseudoMetricSpace
  eq_of_dist_eq_zero {x y} h := by
    rw [dist_def] at h
    split_ifs at h with hxy
    · exact MetricSimplexOn.ext hxy
    · exact False.elim ((NNReal.coe_ne_zero.mpr (NeZero.ne r)) h)

/-- Distance from a constructor point to itself vanishes. -/
@[grind =]
theorem dist_mk_same (r : ℝ≥0) {I : Type u} (i : I) :
    dist (⟨i⟩ : MetricSimplexOn r I) ⟨i⟩ = 0 :=
  dist_self (⟨i⟩ : MetricSimplexOn r I)

/-- Distinct points in `MetricSimplexOn r I` have distance $r$. -/
theorem dist_eq_of_ne {r : ℝ≥0} {I : Type u} {x y : MetricSimplexOn r I} (h : x ≠ y) :
    dist x y = (r : ℝ) := by
  have hval : x.val ≠ y.val := fun hval ↦ h (MetricSimplexOn.ext hval)
  rw [dist_def]; simp [hval]

/-- Every pair of points in `MetricSimplexOn r I` has distance at most $r$. -/
theorem dist_le (r : ℝ≥0) {I : Type u} (x y : MetricSimplexOn r I) : dist x y ≤ (r : ℝ) := by
  rw [dist_def]; split_ifs <;> [exact r.coe_nonneg; exact le_rfl]

instance instIsUltrametricDist {r : ℝ≥0} {I : Type u} :
    IsUltrametricDist (MetricSimplexOn r I) where
  dist_triangle_max x y z := by
    have hr : 0 ≤ (r : ℝ) := r.coe_nonneg
    have h₁ : 0 ≤ max (0 : ℝ) (r : ℝ) := le_max_of_le_right hr
    have h₂ : 0 ≤ max (r : ℝ) 0 := le_max_of_le_left hr
    have h₃ : (r : ℝ) ≤ max (0 : ℝ) (r : ℝ) := le_max_right _ _
    have h₄ : (r : ℝ) ≤ max (r : ℝ) 0 := le_max_left _ _
    have h₅ : (r : ℝ) ≤ max (r : ℝ) (r : ℝ) := le_max_left _ _
    have h₀ : (0 : ℝ) ≤ max (0 : ℝ) 0 := le_max_left _ _
    rw [dist_def, dist_def, dist_def]
    split_ifs <;> first | linarith | (exfalso; rename_i hxz hxy hyz; exact hxz (hxy.trans hyz))

instance instBoundedSpace {r : ℝ≥0} {I : Type u} : BoundedSpace (MetricSimplexOn r I) where
  bounded_univ := Metric.isBounded_iff.mpr ⟨(r : ℝ), fun x _ y _ ↦ dist_le r x y⟩

instance instCompactSpace {r : ℝ≥0} {I : Type u} [Finite I] :
    CompactSpace (MetricSimplexOn r I) := Finite.compactSpace

end MetricSimplexOn

/-- When $r \ne 0$, `MetricSimplexOn r I` satisfies `IsMetricSimplex`. -/
theorem isMetricSimplex_metricSimplexOn (r : ℝ≥0) [NeZero r] (I : Type u) :
    IsMetricSimplex (MetricSimplexOn r I) := fun _ _ _ _ h₁ h₂ ↦ by
  rw [MetricSimplexOn.dist_eq_of_ne h₁, MetricSimplexOn.dist_eq_of_ne h₂]

/-- On any nontrivial index type `I`, the diameter of `MetricSimplexOn r I` equals $r$. -/
@[simp]
theorem diam_univ_metricSimplexOn (r : ℝ≥0) (I : Type u) [Nontrivial I] :
    Metric.diam (Set.univ : Set (MetricSimplexOn r I)) = (r : ℝ) := by
  refine le_antisymm
    (Metric.diam_le_of_forall_dist_le r.coe_nonneg fun x _ y _ ↦ MetricSimplexOn.dist_le r x y) ?_
  obtain ⟨x, y, hne⟩ := exists_pair_ne (MetricSimplexOn r I)
  rw [← MetricSimplexOn.dist_eq_of_ne hne]
  exact Metric.dist_le_diam_of_mem BoundedSpace.bounded_univ trivial trivial

/-- Cardinality of `MetricSimplexOn r I`. -/
@[simp]
theorem mk_metricSimplexOn (r : ℝ≥0) (I : Type u) : #(MetricSimplexOn r I) = #I :=
  Cardinal.mk_congr (MetricSimplexOn.equivVal r I)

/-- Canonical metric simplex $r \Delta_m$ of cardinality $m$ and edge length $r$. -/
abbrev MetricSimplex (r : ℝ≥0) (m : Cardinal.{u}) : Type u :=
  MetricSimplexOn r m.out

/-- Cardinality of `MetricSimplex r m` equals $m$. -/
theorem mk_metricSimplex (r : ℝ≥0) (m : Cardinal.{u}) : #(MetricSimplex r m) = m :=
  (mk_metricSimplexOn r m.out).trans (Cardinal.mk_out m)

/-- `MetricSimplex r m` is nonempty whenever $1 \le m$. -/
theorem nonempty_metricSimplex_of_one_le (r : ℝ≥0) {m : Cardinal.{u}} (hm : 1 ≤ m) :
    Nonempty (MetricSimplex r m) := by
  have hne : #(m.out) ≠ 0 := (Cardinal.mk_out m).trans_ne (zero_lt_one.trans_le hm).ne'
  have : Nonempty m.out := Cardinal.mk_ne_zero_iff.mp hne
  exact inferInstance

/-- `MetricSimplex r m` is nontrivial whenever $2 \le m$. -/
theorem nontrivial_metricSimplex_of_two_le (r : ℝ≥0) {m : Cardinal.{u}} (hm : 2 ≤ m) :
    Nontrivial (MetricSimplex r m) := by
  have hlt : 1 < #(m.out) := (Cardinal.mk_out m).symm ▸ lt_of_lt_of_le (by norm_num) hm
  have : Nontrivial m.out := Cardinal.one_lt_iff_nontrivial.mp hlt
  exact inferInstance

/-- `MetricSimplex r m` is nonempty whenever $2 \le m$. -/
theorem nonempty_metricSimplex_of_two_le (r : ℝ≥0) {m : Cardinal.{u}} (hm : 2 ≤ m) :
    Nonempty (MetricSimplex r m) :=
  nonempty_metricSimplex_of_one_le r (le_trans (by norm_num) hm)

/-- Any equivalence $I \simeq J$ induces an isometric equivalence between `MetricSimplexOn r I`
and `MetricSimplexOn r J`. -/
noncomputable def metricSimplexOnCongr (r : ℝ≥0) {I : Type u} {J : Type v} (e : I ≃ J) :
    MetricSimplexOn r I ≃ᵢ MetricSimplexOn r J where
  toFun x := ⟨e x.val⟩
  invFun y := ⟨e.symm y.val⟩
  left_inv x := by ext; simp
  right_inv y := by ext; simp
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    rw [MetricSimplexOn.dist_def, MetricSimplexOn.dist_def]
    split_ifs <;> first | rfl | (exfalso; rename_i h₁ h₂; exact h₂ (e.injective h₁)) |
      (exfalso; rename_i h₁ h₂; exact h₁ (congrArg e h₂))

/-- Isometric equivalence between `MetricSimplexOn r I` and `MetricSimplex r (#I)`. -/
noncomputable def metricSimplexOnIsometryEquiv (r : ℝ≥0) (I : Type u) :
    MetricSimplexOn r I ≃ᵢ MetricSimplex r (#I) :=
  metricSimplexOnCongr r Cardinal.outMkEquiv.symm

/-! #### Set-Pair Distance, Cardinal Partitions, and Partition Functionals -/

/-- Infimum distance $|AB| = \inf\{d(a, b) : a \in A, b \in B\}$ between subsets $A, B \subseteq X$
of a pseudometric space. -/
noncomputable def setPairDist {X : Type*} [PseudoMetricSpace X] (A B : Set X) : ℝ :=
  sInf {d : ℝ | ∃ a ∈ A, ∃ b ∈ B, dist a b = d}

/-- Equational unfolding of `setPairDist`. -/
theorem setPairDist_def {X : Type*} [PseudoMetricSpace X] (A B : Set X) :
    setPairDist A B = sInf {d : ℝ | ∃ a ∈ A, ∃ b ∈ B, dist a b = d} :=
  rfl

/-- `setPairDist A B` is nonnegative. -/
theorem setPairDist_nonneg {X : Type*} [PseudoMetricSpace X] (A B : Set X) :
    0 ≤ setPairDist A B :=
  Real.sInf_nonneg (by rintro _ ⟨a, -, b, -, rfl⟩; exact dist_nonneg)

/-- For $a \in A$ and $b \in B$, `setPairDist A B ≤ dist a b`. -/
theorem setPairDist_le_dist {X : Type*} [PseudoMetricSpace X] {A B : Set X} {a b : X}
    (ha : a ∈ A) (hb : b ∈ B) :
    setPairDist A B ≤ dist a b :=
  csInf_le ⟨0, by rintro _ ⟨x, -, y, -, rfl⟩; exact dist_nonneg⟩ ⟨a, ha, b, hb, rfl⟩

/-- Greatest-lower-bound characterization of `setPairDist A B` for nonempty $A$ and $B$. -/
theorem le_setPairDist_iff {X : Type*} [PseudoMetricSpace X] {A B : Set X}
    (hA : A.Nonempty) (hB : B.Nonempty) {c : ℝ} :
    c ≤ setPairDist A B ↔ ∀ a ∈ A, ∀ b ∈ B, c ≤ dist a b := by
  obtain ⟨a₀, ha₀⟩ := hA
  obtain ⟨b₀, hb₀⟩ := hB
  have hbdd : BddBelow {d : ℝ | ∃ a ∈ A, ∃ b ∈ B, dist a b = d} :=
    ⟨0, by rintro _ ⟨x, -, y, -, rfl⟩; exact dist_nonneg⟩
  have hne : {d : ℝ | ∃ a ∈ A, ∃ b ∈ B, dist a b = d}.Nonempty :=
    ⟨dist a₀ b₀, a₀, ha₀, b₀, hb₀, rfl⟩
  rw [setPairDist_def, le_csInf_iff hbdd hne]
  exact ⟨fun h a ha b hb ↦ h (dist a b) ⟨a, ha, b, hb, rfl⟩,
    by rintro h _ ⟨a, ha, b, hb, rfl⟩; exact h a ha b hb⟩

/-- Family $\mathcal{D}_m(X)$ of partitions of $X$ into $m$ nonempty pairwise-disjoint subsets. -/
def cardPartitions (m : Cardinal.{u}) (X : Type u) : Set (Set (Set X)) :=
  {D : Set (Set X) | Setoid.IsPartition D ∧ #D = m}

/-- Equational unfolding of `cardPartitions`. -/
theorem cardPartitions_def (m : Cardinal.{u}) (X : Type u) :
    cardPartitions m X = {D : Set (Set X) | Setoid.IsPartition D ∧ #D = m} :=
  rfl

/-- Membership characterization for `cardPartitions`. -/
@[simp, grind =]
theorem mem_cardPartitions_iff {m : Cardinal.{u}} {X : Type u} {D : Set (Set X)} :
    D ∈ cardPartitions m X ↔ Setoid.IsPartition D ∧ #D = m :=
  Iff.rfl

/-- Family $\mathcal{D}_n(X)$ of partitions of $X$ into $n \in \mathbb{N}$ nonempty subsets. -/
abbrev finPartitions (n : ℕ) (X : Type u) : Set (Set (Set X)) :=
  cardPartitions (n : Cardinal.{u}) X

/-- Diameter $\mathrm{diam}(D) = \sup_{A \in D} \mathrm{diam}(A)$ of a family of subsets $D$. -/
noncomputable def partitionDiam {X : Type*} [PseudoMetricSpace X] (D : Set (Set X)) : ℝ :=
  sSup (Metric.diam '' D)

/-- Equational unfolding of `partitionDiam`. -/
theorem partitionDiam_def {X : Type*} [PseudoMetricSpace X] (D : Set (Set X)) :
    partitionDiam D = sSup (Metric.diam '' D) :=
  rfl

/-- `partitionDiam D` is nonnegative. -/
theorem partitionDiam_nonneg {X : Type*} [PseudoMetricSpace X] (D : Set (Set X)) :
    0 ≤ partitionDiam D :=
  Real.sSup_nonneg (by rintro _ ⟨A, -, rfl⟩; exact Metric.diam_nonneg)

private lemma bddAbove_diam_image {X : Type*} [PseudoMetricSpace X] [BoundedSpace X]
    (D : Set (Set X)) : BddAbove (Metric.diam '' D) :=
  ⟨Metric.diam (Set.univ : Set X), by
    rintro _ ⟨A, -, rfl⟩
    exact Metric.diam_mono (Set.subset_univ A) BoundedSpace.bounded_univ⟩

/-- In a bounded space, every $A \in D$ has diameter at most `partitionDiam D`. -/
theorem diam_le_partitionDiam {X : Type*} [PseudoMetricSpace X] [BoundedSpace X]
    {D : Set (Set X)} {A : Set X} (hA : A ∈ D) :
    Metric.diam A ≤ partitionDiam D :=
  le_csSup (bddAbove_diam_image D) ⟨A, hA, rfl⟩

/-- Least-upper-bound characterization of `partitionDiam D` for nonempty $D$ in a bounded space. -/
theorem partitionDiam_le_iff {X : Type*} [PseudoMetricSpace X] [BoundedSpace X]
    {D : Set (Set X)} (hD : D.Nonempty) {c : ℝ} :
    partitionDiam D ≤ c ↔ ∀ A ∈ D, Metric.diam A ≤ c := by
  rw [partitionDiam_def, csSup_le_iff (bddAbove_diam_image D) (hD.image _)]
  exact ⟨fun h A hA ↦ h (Metric.diam A) ⟨A, hA, rfl⟩,
    by rintro h _ ⟨A, hA, rfl⟩; exact h A hA⟩

/-- Minimum inter-part distance $\alpha(D) = \inf\{|AB| : A, B \in D, A \ne B\}$ of a family $D$. -/
noncomputable def partitionAlpha {X : Type*} [PseudoMetricSpace X] (D : Set (Set X)) : ℝ :=
  sInf {d : ℝ | ∃ A ∈ D, ∃ B ∈ D, A ≠ B ∧ setPairDist A B = d}

/-- Equational unfolding of `partitionAlpha`. -/
theorem partitionAlpha_def {X : Type*} [PseudoMetricSpace X] (D : Set (Set X)) :
    partitionAlpha D = sInf {d : ℝ | ∃ A ∈ D, ∃ B ∈ D, A ≠ B ∧ setPairDist A B = d} :=
  rfl

/-- `partitionAlpha D` is nonnegative. -/
theorem partitionAlpha_nonneg {X : Type*} [PseudoMetricSpace X] (D : Set (Set X)) :
    0 ≤ partitionAlpha D :=
  Real.sInf_nonneg (by rintro _ ⟨A, -, B, -, -, rfl⟩; exact setPairDist_nonneg A B)

/-- For distinct $A, B \in D$, `partitionAlpha D ≤ setPairDist A B`. -/
theorem partitionAlpha_le_setPairDist {X : Type*} [PseudoMetricSpace X] {D : Set (Set X)}
    {A B : Set X} (hA : A ∈ D) (hB : B ∈ D) (hne : A ≠ B) :
    partitionAlpha D ≤ setPairDist A B :=
  csInf_le ⟨0, by rintro _ ⟨A', -, B', -, -, rfl⟩; exact setPairDist_nonneg A' B'⟩
    ⟨A, hA, B, hB, hne, rfl⟩

/-- Greatest-lower-bound characterization of `partitionAlpha D` when $D$ has at least two distinct
members. -/
theorem le_partitionAlpha_iff {X : Type*} [PseudoMetricSpace X] {D : Set (Set X)}
    (hD : ∃ A ∈ D, ∃ B ∈ D, A ≠ B) {c : ℝ} :
    c ≤ partitionAlpha D ↔ ∀ A ∈ D, ∀ B ∈ D, A ≠ B → c ≤ setPairDist A B := by
  obtain ⟨A₀, hA₀, B₀, hB₀, hne₀⟩ := hD
  have hbdd : BddBelow {d : ℝ | ∃ A ∈ D, ∃ B ∈ D, A ≠ B ∧ setPairDist A B = d} :=
    ⟨0, by rintro _ ⟨A', -, B', -, -, rfl⟩; exact setPairDist_nonneg A' B'⟩
  have hne : {d : ℝ | ∃ A ∈ D, ∃ B ∈ D, A ≠ B ∧ setPairDist A B = d}.Nonempty :=
    ⟨setPairDist A₀ B₀, A₀, hA₀, B₀, hB₀, hne₀, rfl⟩
  rw [partitionAlpha_def, le_csInf_iff hbdd hne]
  exact ⟨fun h A hA B hB hne ↦ h (setPairDist A B) ⟨A, hA, B, hB, hne, rfl⟩,
    by rintro h _ ⟨A, hA, B, hB, hne, rfl⟩; exact h A hA B hB hne⟩

/-! #### Cardinal Partition Refinement and Simplex Distance Proof -/

private lemma exists_subset_compl_add_card {X : Type u} {R : Set X} {m : Cardinal.{u}}
    (hR_lt : #R < m) (hm_X : m ≤ #X) :
    ∃ T : Set X, T ⊆ Rᶜ ∧ #R + #T = m := by
  have hcompl : #R + #(Rᶜ : Set X) = #X := Cardinal.mk_sum_compl R
  rcases le_or_gt ℵ₀ m with hm_inf | hm_fin
  · have hm_compl : m ≤ #(Rᶜ : Set X) := by
      have hX_le : #X ≤ #(Rᶜ : Set X) := by
        by_contra hlt
        push Not at hlt
        have hadd := Cardinal.add_lt_of_lt (hm_inf.trans hm_X) (hR_lt.trans_le hm_X) hlt
        exact hadd.ne hcompl
      exact hm_X.trans hX_le
    obtain ⟨T₀, hT₀⟩ := Cardinal.le_mk_iff_exists_set.mp hm_compl
    refine ⟨Subtype.val '' T₀, ?_, ?_⟩
    · rintro _ ⟨x, -, rfl⟩; exact x.2
    · have hcard : #(Subtype.val '' T₀ : Set X) = m :=
        (Cardinal.mk_image_eq Subtype.val_injective).trans hT₀
      rw [hcard, Cardinal.add_eq_max' hm_inf, max_eq_right hR_lt.le]
  · obtain ⟨k, hk⟩ := Cardinal.lt_aleph0.mp (hR_lt.trans hm_fin)
    obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.mp hm_fin
    have hkn : k < n := Nat.cast_lt.mp (hk ▸ hR_lt)
    have hsub_le : ((n - k : ℕ) : Cardinal.{u}) ≤ #(Rᶜ : Set X) := by
      by_contra hlt
      push Not at hlt
      obtain ⟨j, hj⟩ := Cardinal.lt_aleph0.mp (hlt.trans Cardinal.natCast_lt_aleph0)
      have hjn : j < n - k := Nat.cast_lt.mp (hj ▸ hlt)
      have hn_le : (n : Cardinal.{u}) ≤ ((k + j : ℕ) : Cardinal.{u}) := by
        calc
          (n : Cardinal.{u}) ≤ #X := hm_X
          _ = #R + #(Rᶜ : Set X) := hcompl.symm
          _ = ((k + j : ℕ) : Cardinal.{u}) := by rw [hk, hj, Nat.cast_add]
      have hle_nat : n ≤ k + j := Nat.cast_le.mp hn_le
      omega
    obtain ⟨T₀, hT₀⟩ := Cardinal.le_mk_iff_exists_set.mp hsub_le
    refine ⟨Subtype.val '' T₀, ?_, ?_⟩
    · rintro _ ⟨x, -, rfl⟩; exact x.2
    · have hcard : #(Subtype.val '' T₀ : Set X) = ((n - k : ℕ) : Cardinal.{u}) :=
        (Cardinal.mk_image_eq Subtype.val_injective).trans hT₀
      rw [hk, hcard, ← Nat.cast_add, Nat.add_sub_of_le hkn.le]

private lemma exists_cardPartition_refining {X : Type u} {m : Cardinal.{u}}
    {P₀ : Set (Set X)} (hP₀ : Setoid.IsPartition P₀) (hm_lo : #P₀ ≤ m) (hm_hi : m ≤ #X) :
    ∃ D ∈ cardPartitions m X, ∀ Z ∈ D, ∃ A ∈ P₀, Z ⊆ A := by
  rcases hm_lo.eq_or_lt with rfl | hm_lt
  · exact ⟨P₀, ⟨hP₀, rfl⟩, fun Z hZ ↦ ⟨Z, hZ, Set.Subset.rfl⟩⟩
  let rep : P₀ → X := fun A ↦ (Setoid.nonempty_of_mem_partition hP₀ A.2).some
  have hrep_mem : ∀ A : P₀, rep A ∈ A.1 := fun A ↦
    (Setoid.nonempty_of_mem_partition hP₀ A.2).some_mem
  have hrep_inj : Function.Injective rep := fun A B hAB ↦ by
    obtain ⟨C, -, huniq⟩ := hP₀.2 (rep A)
    have hAC : A.1 = C := huniq A.1 ⟨A.2, hrep_mem A⟩
    have hBC : B.1 = C := huniq B.1 ⟨B.2, hAB ▸ hrep_mem B⟩
    exact Subtype.ext (hAC.trans hBC.symm)
  have hR_card : #(Set.range rep) = #P₀ := Cardinal.mk_range_eq rep hrep_inj
  obtain ⟨T, hT_compl, hT_sum⟩ := exists_subset_compl_add_card (hR_card.trans_lt hm_lt) hm_hi
  rw [hR_card] at hT_sum
  have hrep_notMem : ∀ A : P₀, rep A ∉ T := fun A hmem ↦ hT_compl hmem ⟨A, rfl⟩
  let f : P₀ → Set X := fun A ↦ A.1 \ T
  let g : T → Set X := fun t ↦ {t.1}
  let D : Set (Set X) := Set.range f ∪ Set.range g
  have hf_inj : Function.Injective f := fun A B hAB ↦ by
    have hmemA : rep A ∈ f A := ⟨hrep_mem A, hrep_notMem A⟩
    rw [hAB] at hmemA
    obtain ⟨C, -, huniq⟩ := hP₀.2 (rep A)
    exact Subtype.ext ((huniq A.1 ⟨A.2, hrep_mem A⟩).trans (huniq B.1 ⟨B.2, hmemA.1⟩).symm)
  have hg_inj : Function.Injective g := fun t₁ t₂ h ↦
    Subtype.ext (Set.singleton_eq_singleton_iff.mp h)
  have hdisj : ∀ (A : P₀) (t : T), f A ≠ g t := fun A t h ↦ by
    have ht_mem : t.1 ∈ f A := by rw [h]; exact Set.mem_singleton t.1
    exact ht_mem.2 t.2
  have hD_part : Setoid.IsPartition D := by
    refine ⟨?_, fun x ↦ ?_⟩
    · rintro (⟨A, hA⟩ | ⟨t, ht⟩)
      · exact Set.notMem_empty (rep A) (hA ▸ ⟨hrep_mem A, hrep_notMem A⟩)
      · exact Set.notMem_empty t.1 (ht ▸ Set.mem_singleton t.1)
    · classical
      by_cases hxT : x ∈ T
      · refine ⟨{x}, ⟨Or.inr ⟨⟨x, hxT⟩, rfl⟩, Set.mem_singleton x⟩, ?_⟩
        rintro Z ⟨⟨A, rfl⟩ | ⟨t, rfl⟩, hxZ⟩
        · exact False.elim (hxZ.2 hxT)
        · rw [Set.mem_singleton_iff.mp hxZ]
      · obtain ⟨B, ⟨hBP₀, hxB⟩, hBuniq⟩ := hP₀.2 x
        refine ⟨B \ T, ⟨Or.inl ⟨⟨B, hBP₀⟩, rfl⟩, ⟨hxB, hxT⟩⟩, ?_⟩
        rintro Z ⟨⟨A, rfl⟩ | ⟨t, rfl⟩, hxZ⟩
        · dsimp only [f]
          rw [hBuniq A.1 ⟨A.2, hxZ.1⟩]
        · exact False.elim (hxT ((Set.mem_singleton_iff.mp hxZ) ▸ t.2))
  have hD_card : #D = m := by
    let φ : P₀ ⊕ T → D := Sum.elim
      (fun A ↦ ⟨f A, Or.inl ⟨A, rfl⟩⟩)
      (fun t ↦ ⟨g t, Or.inr ⟨t, rfl⟩⟩)
    have hbij : Function.Bijective φ := by
      refine ⟨?_, ?_⟩
      · rintro (A₁ | t₁) (A₂ | t₂) h
        · exact congrArg Sum.inl (hf_inj (Subtype.ext_iff.mp h))
        · exact False.elim (hdisj A₁ t₂ (Subtype.ext_iff.mp h))
        · exact False.elim (hdisj A₂ t₁ (Subtype.ext_iff.mp h).symm)
        · exact congrArg Sum.inr (hg_inj (Subtype.ext_iff.mp h))
      · rintro ⟨Z, ⟨A, rfl⟩ | ⟨t, rfl⟩⟩
        · exact ⟨Sum.inl A, rfl⟩
        · exact ⟨Sum.inr t, rfl⟩
    have hsum : #(P₀ ⊕ T) = #D := Cardinal.mk_congr (Equiv.ofBijective φ hbij)
    rw [← hsum, Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, hT_sum]
  refine ⟨D, ⟨hD_part, hD_card⟩, ?_⟩
  rintro Z (⟨A, rfl⟩ | ⟨t, rfl⟩)
  · exact ⟨A.1, A.2, Set.sdiff_subset⟩
  · obtain ⟨B, ⟨hB, htB⟩, -⟩ := hP₀.2 t.1
    exact ⟨B, hB, Set.singleton_subset_iff.mpr htB⟩

/-- Whenever $2 \le m \le \#X$, the family `cardPartitions m X` of $m$-part partitions of $X$ is
nonempty. -/
theorem cardPartitions_nonempty {X : Type u} {m : Cardinal.{u}} (hm_two : 2 ≤ m)
    (hm_card : m ≤ #X) : (cardPartitions m X).Nonempty := by
  have : Nonempty X := by
    rw [← Cardinal.mk_ne_zero_iff]
    exact (lt_of_lt_of_le (by norm_num) (hm_two.trans hm_card)).ne'
  have huniv_part : Setoid.IsPartition ({Set.univ} : Set (Set X)) := by
    refine ⟨fun h ↦ Set.univ_nonempty.ne_empty (Set.mem_singleton_iff.mp h).symm, fun x ↦ ?_⟩
    refine ⟨Set.univ, ⟨Set.mem_singleton _, trivial⟩, ?_⟩
    rintro B ⟨hB, -⟩
    exact Set.mem_singleton_iff.mp hB
  have huniv_card : #({Set.univ} : Set (Set X)) ≤ m := by
    rw [Cardinal.mk_singleton]
    exact le_trans (by norm_num) hm_two
  obtain ⟨D, hD, -⟩ := exists_cardPartition_refining huniv_part huniv_card hm_card
  exact ⟨D, hD⟩

private theorem two_mul_realizationGHDist_metricSimplexOn
    {I X : Type u} [MetricSpace X] [BoundedSpace X]
    {m : Cardinal.{u}} (hI : #I = m) (hm_two : 2 ≤ m) (hm_card : m ≤ #X)
    (r : ℝ≥0) [NeZero r] :
    2 * realizationGHDist (MetricSimplexOn r I) X =
      sInf ((fun D : Set (Set X) ↦
        max (partitionDiam D)
          (max ((r : ℝ) - partitionAlpha D)
            (Metric.diam (Set.univ : Set X) - (r : ℝ)))) '' cardPartitions m X) := by
  have : Nontrivial I :=
    Cardinal.one_lt_iff_nontrivial.mp (lt_of_lt_of_le (by norm_num) (hI.symm ▸ hm_two))
  have : Nonempty I := inferInstance
  have : Nontrivial X :=
    Cardinal.one_lt_iff_nontrivial.mp (lt_of_lt_of_le (by norm_num) (hm_two.trans hm_card))
  have : Nonempty X := inferInstance
  let Φ : Set (Set X) → ℝ := fun D ↦
    max (partitionDiam D)
      (max ((r : ℝ) - partitionAlpha D) (Metric.diam (Set.univ : Set X) - (r : ℝ)))
  have hΦ_nonneg : ∀ D : Set (Set X), 0 ≤ Φ D := fun D ↦
    (partitionDiam_nonneg D).trans (le_max_left _ _)
  have hS_ne : (Φ '' cardPartitions m X).Nonempty :=
    (cardPartitions_nonempty hm_two hm_card).image Φ
  have hS_bdd : BddBelow (Φ '' cardPartitions m X) :=
    ⟨0, by rintro _ ⟨D, -, rfl⟩; exact hΦ_nonneg D⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hS_ne ?_
    rintro _ ⟨D, ⟨hD_part, hD_card⟩, rfl⟩
    have heq_card : #(MetricSimplexOn r I) = #D :=
      (mk_metricSimplexOn r I).trans (hI.trans hD_card.symm)
    let e : MetricSimplexOn r I ≃ D := Classical.choice (Cardinal.eq.mp heq_card)
    let R : Set (MetricSimplexOn r I × X) := {p | p.2 ∈ (e p.1).1}
    have hR : Metric.IsCorrespondence R := by
      refine ⟨fun i ↦ ?_, fun x ↦ ?_⟩
      · obtain ⟨x, hx⟩ := Setoid.nonempty_of_mem_partition hD_part (e i).2
        exact ⟨x, hx⟩
      · obtain ⟨A, ⟨hA, hxA⟩, -⟩ := hD_part.2 x
        refine ⟨e.symm ⟨A, hA⟩, ?_⟩
        simpa [R] using hxA
    have hle := realizationGHDist_le_of_isCorrespondence hR
    have hdis_le : Metric.distortion R ≤ Φ D := by
      rw [Metric.distortion_def]
      refine ENNReal.toReal_le_of_le_ofReal (hΦ_nonneg D) (Metric.edistortion_le_iff.mpr ?_)
      rintro ⟨i, x⟩ (hx : x ∈ (e i).1) ⟨j, y⟩ (hy : y ∈ (e j).1)
      rw [edist_dist, Real.dist_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hij : i = j
      · subst hij
        rw [dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg]
        have hxy : dist x y ≤ Metric.diam (e i).1 :=
          Metric.dist_le_diam_of_mem
            (BoundedSpace.bounded_univ.subset (Set.subset_univ _)) hx hy
        exact hxy.trans ((diam_le_partitionDiam (e i).2).trans (le_max_left _ _))
      · rw [MetricSimplexOn.dist_eq_of_ne hij]
        have hne_set : (e i).1 ≠ (e j).1 := Subtype.coe_ne_coe.mpr (e.injective.ne hij)
        have halpha : partitionAlpha D ≤ dist x y :=
          (partitionAlpha_le_setPairDist (e i).2 (e j).2 hne_set).trans (setPairDist_le_dist hx hy)
        have hdiam : dist x y ≤ Metric.diam (Set.univ : Set X) :=
          Metric.dist_le_diam_of_mem BoundedSpace.bounded_univ trivial trivial
        refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
        · exact (sub_le_sub_left halpha (r : ℝ)).trans
            (le_max_of_le_right (le_max_left _ _))
        · exact (sub_le_sub_right hdiam (r : ℝ)).trans
            (le_max_of_le_right (le_max_right _ _))
    linarith
  · have hrhs : 2 * realizationGHDist (MetricSimplexOn r I) X =
        sInf (Metric.distortion ''
          {R : Set (MetricSimplexOn r I × X) | Metric.IsCorrespondence R}) := by
      rw [realizationGHDist_eq_half_sInf_distortion (MetricSimplexOn r I) X]
      ring
    rw [hrhs]
    have hC_ne :
        (Metric.distortion ''
          {R : Set (MetricSimplexOn r I × X) | Metric.IsCorrespondence R}).Nonempty :=
      ⟨Metric.distortion (Set.univ : Set (MetricSimplexOn r I × X)), Set.univ,
        isCorrespondence_univ, rfl⟩
    refine le_csInf hC_ne ?_
    rintro _ ⟨R, hR, rfl⟩
    set δ := Metric.distortion R
    have hfin : Metric.edistortion R ≠ ⊤ := Metric.edistortion_ne_top_of_boundedSpace R
    have hδ_nonneg : 0 ≤ δ := Metric.distortion_nonneg R
    have hdiam_sub : Metric.diam (Set.univ : Set X) - (r : ℝ) ≤ δ := by
      rw [sub_le_iff_le_add']
      refine Metric.diam_le_of_forall_dist_le (add_nonneg r.coe_nonneg hδ_nonneg)
        fun x _ y _ ↦ ?_
      obtain ⟨i, hix⟩ := hR.2 x
      obtain ⟨j, hjy⟩ := hR.2 y
      have habs := Metric.abs_dist_sub_le_distortion hfin hix hjy
      have hij_le : dist i j ≤ (r : ℝ) := MetricSimplexOn.dist_le r i j
      linarith [(abs_sub_le_iff.mp habs).2]
    by_cases hoverlap :
        ∃ i₁ i₂ : MetricSimplexOn r I, i₁ ≠ i₂ ∧ ∃ x₀ : X, (i₁, x₀) ∈ R ∧ (i₂, x₀) ∈ R
    · obtain ⟨i₁, i₂, hne12, x₀, hx₁, hx₂⟩ := hoverlap
      have hr_le : (r : ℝ) ≤ δ := by
        have habs := Metric.abs_dist_sub_le_distortion hfin hx₁ hx₂
        rw [MetricSimplexOn.dist_eq_of_ne hne12, dist_self, sub_zero,
          abs_of_nonneg r.coe_nonneg] at habs
        exact habs
      let g : X → MetricSimplexOn r I := fun x ↦ (hR.2 x).choose
      have hg : ∀ x : X, (g x, x) ∈ R := fun x ↦ (hR.2 x).choose_spec
      let P₀ : Set (Set X) := {A : Set X | A.Nonempty ∧ ∃ i : MetricSimplexOn r I, g ⁻¹' {i} = A}
      have hP₀_part : Setoid.IsPartition P₀ := by
        refine ⟨fun ⟨hne, _⟩ ↦ hne.ne_empty rfl, fun x ↦ ?_⟩
        refine ⟨g ⁻¹' {g x}, ⟨⟨⟨x, rfl⟩, g x, rfl⟩, rfl⟩, ?_⟩
        rintro A ⟨⟨-, i, rfl⟩, hxA⟩
        rw [Set.mem_preimage, Set.mem_singleton_iff] at hxA
        rw [hxA]
      have hP₀_card : #P₀ ≤ m := by
        let ψ : P₀ → MetricSimplexOn r I := fun A ↦ A.2.2.choose
        have hψ_inj : Function.Injective ψ := fun A B hAB ↦ by
          have hA : g ⁻¹' {ψ A} = A.1 := A.2.2.choose_spec
          have hB : g ⁻¹' {ψ B} = B.1 := B.2.2.choose_spec
          exact Subtype.ext (hA.symm.trans (by rw [hAB, hB]))
        exact (Cardinal.mk_le_of_injective hψ_inj).trans_eq ((mk_metricSimplexOn r I).trans hI)
      obtain ⟨D, hD_mem, hD_ref⟩ := exists_cardPartition_refining hP₀_part hP₀_card hm_card
      have hD_ne : D.Nonempty := by
        obtain ⟨x₁⟩ := ‹Nonempty X›
        obtain ⟨Z, ⟨hZ, -⟩, -⟩ := hD_mem.1.2 x₁
        exact ⟨Z, hZ⟩
      have hpdiam : partitionDiam D ≤ δ := by
        rw [partitionDiam_le_iff hD_ne]
        intro Z hZ
        obtain ⟨A, ⟨-, i, rfl⟩, hZA⟩ := hD_ref Z hZ
        refine Metric.diam_le_of_forall_dist_le hδ_nonneg fun x hx y hy ↦ ?_
        have hxR : (i, x) ∈ R := (hZA hx : g x = i) ▸ hg x
        have hyR : (i, y) ∈ R := (hZA hy : g y = i) ▸ hg y
        have habs := Metric.abs_dist_sub_le_distortion hfin hxR hyR
        rw [dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg] at habs
        exact habs
      have halpha_sub : (r : ℝ) - partitionAlpha D ≤ δ := by
        linarith [partitionAlpha_nonneg D]
      exact (csInf_le hS_bdd ⟨D, hD_mem, rfl⟩).trans
        (max_le hpdiam (max_le halpha_sub hdiam_sub))
    · have huniq_idx : ∀ {i₁ i₂ : MetricSimplexOn r I} {x : X},
          (i₁, x) ∈ R → (i₂, x) ∈ R → i₁ = i₂ := by
        intro i₁ i₂ x h₁ h₂
        by_contra hne
        exact hoverlap ⟨i₁, i₂, hne, x, h₁, h₂⟩
      let F : MetricSimplexOn r I → Set X := fun i ↦ {x : X | (i, x) ∈ R}
      have hF_ne : ∀ i : MetricSimplexOn r I, (F i).Nonempty := fun i ↦ hR.1 i
      have hF_inj : Function.Injective F := fun i₁ i₂ hF ↦ by
        obtain ⟨x, hx⟩ := hF_ne i₁
        have hx₂ : x ∈ F i₂ := by rwa [← hF]
        exact huniq_idx hx hx₂
      let D : Set (Set X) := Set.range F
      have hD_part : Setoid.IsPartition D := by
        refine ⟨?_, fun x ↦ ?_⟩
        · rintro ⟨i, hi⟩
          exact (hF_ne i).ne_empty hi
        · obtain ⟨i, hix⟩ := hR.2 x
          refine ⟨F i, ⟨⟨i, rfl⟩, hix⟩, ?_⟩
          rintro _ ⟨⟨j, rfl⟩, hjx⟩
          rw [huniq_idx hjx hix]
      have hD_card : #D = m :=
        (Cardinal.mk_range_eq F hF_inj).trans ((mk_metricSimplexOn r I).trans hI)
      have hD_mem : D ∈ cardPartitions m X := ⟨hD_part, hD_card⟩
      have hD_ne : D.Nonempty := ⟨F (Classical.arbitrary _), _, rfl⟩
      have hpdiam : partitionDiam D ≤ δ := by
        rw [partitionDiam_le_iff hD_ne]
        rintro _ ⟨i, rfl⟩
        refine Metric.diam_le_of_forall_dist_le hδ_nonneg fun x hx y hy ↦ ?_
        have habs := Metric.abs_dist_sub_le_distortion hfin hx hy
        rw [dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg] at habs
        exact habs
      obtain ⟨i₁, i₂, hne12⟩ := exists_pair_ne (MetricSimplexOn r I)
      have hD_pair : ∃ A ∈ D, ∃ B ∈ D, A ≠ B :=
        ⟨F i₁, ⟨i₁, rfl⟩, F i₂, ⟨i₂, rfl⟩, hF_inj.ne hne12⟩
      have halpha_sub : (r : ℝ) - partitionAlpha D ≤ δ := by
        rw [sub_le_comm, le_partitionAlpha_iff hD_pair]
        rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hneF
        have hij : i ≠ j := fun h ↦ hneF (congrArg F h)
        rw [le_setPairDist_iff (hF_ne i) (hF_ne j)]
        intro x hx y hy
        have habs := Metric.abs_dist_sub_le_distortion hfin hx hy
        rw [MetricSimplexOn.dist_eq_of_ne hij] at habs
        linarith [(abs_sub_le_iff.mp habs).1]
      exact (csInf_le hS_bdd ⟨D, hD_mem, rfl⟩).trans
        (max_le hpdiam (max_le halpha_sub hdiam_sub))

/-- Grigor'ev–Ivanov–Tuzhilin simplex distance theorem: for any bounded metric space $X$, any
cardinal $2 \le m \le \#X$, and any $r > 0$,
$2 d_{\mathrm{GH}}(r \Delta_m, X) = \inf_{D \in \mathcal{D}_m(X)}
\max\{\mathrm{diam}(D), r - \alpha(D), \mathrm{diam}(X) - r\}$. -/
theorem two_mul_realizationGHDist_metricSimplex
    {X : Type u} [MetricSpace X] [BoundedSpace X]
    {m : Cardinal.{u}} (hm_two : 2 ≤ m) (hm_card : m ≤ #X)
    (r : ℝ≥0) [NeZero r] :
    2 * realizationGHDist (MetricSimplex r m) X =
      sInf ((fun D : Set (Set X) ↦
        max (partitionDiam D)
          (max ((r : ℝ) - partitionAlpha D)
            (Metric.diam (Set.univ : Set X) - (r : ℝ)))) '' cardPartitions m X) :=
  two_mul_realizationGHDist_metricSimplexOn (Cardinal.mk_out m) hm_two hm_card r

/-- Finite-simplex specialization of the Grigor'ev–Ivanov–Tuzhilin formula on nonempty compact
metric spaces for `GromovHausdorff.ghDist`. -/
theorem two_mul_ghDist_metricSimplexOn_fin
    {X : Type u} [MetricSpace X] [Nonempty X] [CompactSpace X]
    {n : ℕ} [Nonempty (Fin n)] (hn_two : 2 ≤ n) (hn_card : (n : Cardinal.{u}) ≤ #X)
    (r : ℝ≥0) [NeZero r] :
    2 * GromovHausdorff.ghDist (MetricSimplexOn r (Fin n)) X =
      sInf ((fun D : Set (Set X) ↦
        max (partitionDiam D)
          (max ((r : ℝ) - partitionAlpha D)
            (Metric.diam (Set.univ : Set X) - (r : ℝ)))) '' finPartitions n X) := by
  have hm_two : (2 : Cardinal.{u}) ≤ (n : Cardinal.{u}) := Nat.cast_le.mpr hn_two
  have : BoundedSpace X := Bornology.isBounded_univ.mp Metric.isBounded_of_compactSpace
  have hcard_ulift : #(ULift.{u} (Fin n)) = (n : Cardinal.{u}) := by
    rw [Cardinal.mk_uLift, Cardinal.lift_mk_fin]
  let e_iso : MetricSimplexOn r (Fin n) ≃ᵢ MetricSimplexOn r (ULift.{u} (Fin n)) :=
    metricSimplexOnCongr r Equiv.ulift.symm
  rw [← realizationGHDist_eq_ghDist, realizationGHDist_isometryEquiv_left e_iso]
  exact two_mul_realizationGHDist_metricSimplexOn hcard_ulift hm_two hn_card r

/-- Finite-simplex specialization on `Fin (n + 2)` (synthesizing `Nonempty (Fin (n + 2))`
automatically). -/
theorem two_mul_ghDist_metricSimplexOn_fin_add_two
    {X : Type u} [MetricSpace X] [Nonempty X] [CompactSpace X]
    (n : ℕ) (hn_card : ((n + 2 : ℕ) : Cardinal.{u}) ≤ #X)
    (r : ℝ≥0) [NeZero r] :
    2 * GromovHausdorff.ghDist (MetricSimplexOn r (Fin (n + 2))) X =
      sInf ((fun D : Set (Set X) ↦
        max (partitionDiam D)
          (max ((r : ℝ) - partitionAlpha D)
            (Metric.diam (Set.univ : Set X) - (r : ℝ)))) '' finPartitions (n + 2) X) :=
  two_mul_ghDist_metricSimplexOn_fin (by omega) hn_card r

end Papers.arxiv_2210_09971
