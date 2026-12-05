module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lai Jiang, Huo-Jun Ruan, "Box dimension of
   generalized affine fractal interpolation functions", arXiv:2208.04126,
   https://arxiv.org/abs/2208.04126, DOI: https://doi.org/10.4171/jfg/136. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2208_04126.Defs
public import PaperLib.Topology.MetricSpace.BoxDimension
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import PaperLib.Topology.Maps.ClosedCover
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Data.Fin.Basic

/-!
# Coordinate-Square Box Dimension Equivalence and Graph Lower Bound

Establishes the equivalence between $\varepsilon$-coordinate-square box dimensions
(`coordUpperBoxDim`, `coordLowerBoxDim`), metric box dimensions (`Metric.upperBoxDim`,
`Metric.lowerBoxDim`), and discrete $N$-adic scale box dimensions (`seqUpperBoxDim`,
`seqLowerBoxDim`), together with
Falconer's lower bound $1 \le \underline{\dim}_B \Gamma g$ for continuous functions on
non-degenerate closed intervals.

## Main declarations

- `Papers.arxiv_2208_04126.ofReal_coordUpperBoxDim_eq`,
  `Papers.arxiv_2208_04126.ofReal_coordLowerBoxDim_eq`,
  `Papers.arxiv_2208_04126.coordLowerBoxDim_le_coordUpperBoxDim`,
  `Papers.arxiv_2208_04126.coordUpperBoxDim_eq_seqUpperBoxDim`,
  `Papers.arxiv_2208_04126.coordLowerBoxDim_eq_seqLowerBoxDim`,
  `Papers.arxiv_2208_04126.one_le_coordLowerBoxDim_graphOn`.

## Source correspondence

- `FIF-JR.tex` (Section 2.1, lines 290–307):
  `ofReal_coordUpperBoxDim_eq`, `ofReal_coordLowerBoxDim_eq`,
  `coordLowerBoxDim_le_coordUpperBoxDim`, `coordUpperBoxDim_eq_seqUpperBoxDim`,
  `coordLowerBoxDim_eq_seqLowerBoxDim`, `one_le_coordLowerBoxDim_graphOn`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_04126

open Bornology Filter Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

/-! ### Box Dimension Bridges, Discrete Scale Equivalence, and Lower Bound -/

section BoxDimensionBridges

private lemma ediam_coordSquare_le {ε : ℝ} (_hε : 0 < ε) (p : ℤ × ℤ) :
    Metric.ediam (coordSquare ε p) ≤ ((Real.toNNReal ε : ℝ≥0) : ℝ≥0∞) := by
  refine Metric.ediam_le_of_forall_dist_le fun a ha b hb ↦ ?_
  rw [coordSquare_def, mem_prod, mem_Icc, mem_Icc] at ha hb
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_le (abs_sub_le_iff.mpr ⟨by linarith [ha.1.2, hb.1.1], by linarith [ha.1.1, hb.1.2]⟩)
    (abs_sub_le_iff.mpr ⟨by linarith [ha.2.2, hb.2.1], by linarith [ha.2.1, hb.2.2]⟩)

private lemma coordSquare_subset_Icc_box {E : Set (ℝ × ℝ)} {R : ℝ}
    (hR : E ⊆ Metric.closedBall (0 : ℝ × ℝ) R) {ε : ℝ} (hε : 0 < ε) :
    let B : ℤ := ⌈(|R| + 1) / ε⌉ + 1
    {p : ℤ × ℤ | (coordSquare ε p ∩ E).Nonempty} ⊆
      ((Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
  intro B
  rintro ⟨k₁, k₂⟩ ⟨⟨a, b⟩, hmem, hEab⟩
  have hball := hR hEab
  rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hball
  dsimp at hball
  rw [sub_zero, sub_zero] at hball
  have habR : |a| ≤ |R| ∧ |b| ≤ |R| :=
    ⟨(le_max_left _ _).trans (hball.trans (le_abs_self R)),
     (le_max_right _ _).trans (hball.trans (le_abs_self R))⟩
  rw [coordSquare_def, mem_prod, mem_Icc, mem_Icc] at hmem
  have hbound : ∀ {z : ℝ} {k : ℤ}, |z| ≤ |R| → (k : ℝ) * ε ≤ z → z ≤ ((k : ℝ) + 1) * ε →
      -B ≤ k ∧ k ≤ B := by
    intro z k hz hlo hhi
    have hceil : (|R| + 1) / ε ≤ (⌈(|R| + 1) / ε⌉ : ℝ) := Int.le_ceil _
    have hlow : (-(|R| + 1)) / ε < (k : ℝ) + 1 := by
      rw [div_lt_iff₀ hε]; have := (abs_le.mp hz).1; linarith
    have hhigh : (k : ℝ) ≤ (|R| + 1) / ε := by
      rw [le_div_iff₀ hε]; have := abs_le.mp hz; nlinarith
    have hdiv_lo : -(B : ℝ) ≤ (k : ℝ) := by
      have : -(|R| + 1) / ε = -((|R| + 1) / ε) := by ring
      dsimp [B]; push_cast; linarith
    have hdiv_hi : (k : ℝ) ≤ (B : ℝ) := by dsimp [B]; push_cast; linarith
    exact ⟨Int.cast_le.mp (by simpa using hdiv_lo), Int.cast_le.mp hdiv_hi⟩
  have hk₁ := hbound habR.1 hmem.1.1 hmem.1.2
  have hk₂ := hbound habR.2 hmem.2.1 hmem.2.2
  simp [hk₁, hk₂]

private lemma coordSquare_finite_intersect {E : Set (ℝ × ℝ)} (hE : Bornology.IsBounded E)
    {ε : ℝ} (hε : 0 < ε) :
    {p : ℤ × ℤ | (coordSquare ε p ∩ E).Nonempty}.Finite := by
  rcases hE.subset_closedBall (0 : ℝ × ℝ) with ⟨R, hR⟩
  exact (Finset.finite_toSet _).subset (coordSquare_subset_Icc_box hR hε)

private lemma coveringNumber_le_coordSquareCount {E : Set (ℝ × ℝ)} (hE : Bornology.IsBounded E)
    {ε : ℝ} (hε : 0 < ε) :
    Metric.coveringNumber (Real.toNNReal ε) E ≤ coordSquareCount ε E := by
  classical
  let S := {p : ℤ × ℤ | (coordSquare ε p ∩ E).Nonempty}
  have hSfin : S.Finite := coordSquare_finite_intersect hE hε
  choose f hf_sq hf_E using fun p : S ↦ p.2
  let C : Set (ℝ × ℝ) := range f
  have hCE : C ⊆ E := range_subset_iff.mpr hf_E
  have hcov : Metric.IsCover (Real.toNNReal ε) E C := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall]
    intro z hzE
    let k₁ : ℤ := ⌊z.1 / ε⌋
    let k₂ : ℤ := ⌊z.2 / ε⌋
    have hz_sq : z ∈ coordSquare ε (k₁, k₂) := by
      rw [coordSquare_def, mem_prod, mem_Icc, mem_Icc]
      refine ⟨⟨(le_div_iff₀ hε).mp (Int.floor_le _),
          (div_lt_iff₀ hε).mp (Int.lt_floor_add_one _) |>.le⟩,
        ⟨(le_div_iff₀ hε).mp (Int.floor_le _),
          (div_lt_iff₀ hε).mp (Int.lt_floor_add_one _) |>.le⟩⟩
    have hpS : (k₁, k₂) ∈ S := ⟨z, hz_sq, hzE⟩
    refine mem_iUnion₂.mpr ⟨f ⟨(k₁, k₂), hpS⟩, mem_range_self _, ?_⟩
    rw [Metric.mem_closedBall, Real.coe_toNNReal _ hε.le]
    have hdiam : Metric.ediam (coordSquare ε (k₁, k₂)) ≤ ((Real.toNNReal ε : ℝ≥0) : ℝ≥0∞) :=
      ediam_coordSquare_le hε (k₁, k₂)
    have hed : edist z (f ⟨(k₁, k₂), hpS⟩) ≤ ((Real.toNNReal ε : ℝ≥0) : ℝ≥0∞) :=
      (Metric.edist_le_ediam_of_mem hz_sq (hf_sq ⟨(k₁, k₂), hpS⟩)).trans hdiam
    rwa [edist_dist, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg _), Real.coe_toNNReal _ hε.le] at hed
  have henc : C.encard ≤ S.encard := by
    have himg : C = f '' univ := image_univ.symm
    rw [himg]
    exact (Set.encard_image_le f univ).trans_eq (by rw [Set.encard_univ, ENat.card_coe_set_eq])
  rw [coordSquareCount_def, hSfin.cast_ncard_eq]
  exact (hcov.coveringNumber_le_encard hCE).trans henc

private lemma coordSquareCount_le_sixteen_mul_coveringNumber {E : Set (ℝ × ℝ)}
    (hE : Bornology.IsBounded E) {ε : ℝ} (hε : 0 < ε) :
    coordSquareCount ε E ≤ 16 * Metric.coveringNumber (Real.toNNReal (ε / 2)) E := by
  have hε2_pos : 0 < ε / 2 := half_pos hε
  let δ : ℝ≥0 := Real.toNNReal (ε / 2)
  by_cases hcov_top : Metric.coveringNumber δ E = ⊤
  · rw [hcov_top]; simp
  obtain ⟨C, _, hCfin, hCcov, hCcard⟩ := Metric.exists_set_encard_eq_coveringNumber hcov_top
  rw [Metric.isCover_iff_subset_iUnion_closedBall] at hCcov
  let boxFin : ℝ × ℝ → Finset (ℤ × ℤ) := fun c ↦
    Finset.Icc (⌊(c.1 - ε / 2) / ε⌋ - 1) (⌈(c.1 + ε / 2) / ε⌉) ×ˢ
      Finset.Icc (⌊(c.2 - ε / 2) / ε⌋ - 1) (⌈(c.2 + ε / 2) / ε⌉)
  let box : ℝ × ℝ → Set (ℤ × ℤ) := fun c ↦ (boxFin c : Set (ℤ × ℤ))
  have hsub : {p : ℤ × ℤ | (coordSquare ε p ∩ E).Nonempty} ⊆ ⋃ c ∈ C, box c := by
    intro p ⟨z, hz_sq, hzE⟩
    rcases mem_iUnion₂.mp (hCcov hzE) with ⟨c, hcC, hzc⟩
    rw [Metric.mem_closedBall, Prod.dist_eq, Real.coe_toNNReal _ hε2_pos.le, max_le_iff,
      Real.dist_eq, Real.dist_eq] at hzc
    rw [coordSquare_def, mem_prod, mem_Icc, mem_Icc] at hz_sq
    refine mem_iUnion₂.mpr ⟨c, hcC, ?_⟩
    have h1d_mem : ∀ {x c₁ : ℝ} {k : ℤ}, |x - c₁| ≤ ε / 2 →
        (k : ℝ) * ε ≤ x → x ≤ ((k : ℝ) + 1) * ε →
        ⌊(c₁ - ε / 2) / ε⌋ - 1 ≤ k ∧ k ≤ ⌈(c₁ + ε / 2) / ε⌉ := by
      intro x c₁ k hxc hlo hhi
      refine ⟨?_, ?_⟩
      · rw [← Int.cast_le (R := ℝ), Int.cast_sub, Int.cast_one]
        have h1 : c₁ - 3 * (ε / 2) ≤ (k : ℝ) * ε := by linarith [(abs_le.mp hxc).1]
        have h2 : (⌊(c₁ - ε / 2) / ε⌋ : ℝ) ≤ (c₁ - ε / 2) / ε := Int.floor_le _
        have h3 : (c₁ - 3 * (ε / 2)) / ε ≤ (k : ℝ) := (div_le_iff₀ hε).mpr h1
        have h4 : (c₁ - ε / 2) / ε - 1 = (c₁ - 3 * (ε / 2)) / ε := by
          field_simp [hε.ne']; ring
        linarith
      · rw [← Int.cast_le (R := ℝ)]
        have h1 : (k : ℝ) * ε ≤ c₁ + ε / 2 := by linarith [(abs_le.mp hxc).2]
        exact ((le_div_iff₀ hε).mpr h1).trans (Int.le_ceil _)
    obtain ⟨h1_lo, h1_hi⟩ := h1d_mem hzc.1 hz_sq.1.1 hz_sq.1.2
    obtain ⟨h2_lo, h2_hi⟩ := h1d_mem hzc.2 hz_sq.2.1 hz_sq.2.2
    simp only [box, boxFin, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨h1_lo, h1_hi⟩, ⟨h2_lo, h2_hi⟩⟩
  have hbox_card : ∀ c : ℝ × ℝ, (box c).encard ≤ 16 := fun c ↦ by
    have h1d : ∀ a : ℝ,
        (Finset.Icc (⌊(a - ε / 2) / ε⌋ - 1) (⌈(a + ε / 2) / ε⌉)).card ≤ 4 := fun a ↦ by
      have hgap : (⌈(a + ε / 2) / ε⌉ : ℝ) - (⌊(a - ε / 2) / ε⌋ - 1 : ℝ) < 4 := by
        have hlt1 : (⌈(a + ε / 2) / ε⌉ : ℝ) < (a + ε / 2) / ε + 1 := Int.ceil_lt_add_one _
        have hlt2 : (a - ε / 2) / ε - 1 < (⌊(a - ε / 2) / ε⌋ : ℝ) := Int.sub_one_lt_floor _
        have hdiff : (a + ε / 2) / ε - (a - ε / 2) / ε = 1 := by
          field_simp [hε.ne']; ring
        linarith
      have hlt_int : ⌈(a + ε / 2) / ε⌉ - (⌊(a - ε / 2) / ε⌋ - 1) < (4 : ℤ) := by
        rw [← Int.cast_lt (R := ℝ)]; push_cast; exact hgap
      have hgap_int : ⌈(a + ε / 2) / ε⌉ + 1 - (⌊(a - ε / 2) / ε⌋ - 1) ≤ (4 : ℕ) := by
        have := Int.le_of_lt_add_one (show ⌈(a + ε / 2) / ε⌉ - (⌊(a - ε / 2) / ε⌋ - 1) < 3 + 1 by
          linarith)
        push_cast; linarith
      rw [Int.card_Icc]
      exact Int.toNat_le.mpr hgap_int
    have hcard_prod : (boxFin c).card ≤ 16 := by
      dsimp [boxFin]
      rw [Finset.card_product]
      exact (Nat.mul_le_mul (h1d c.1) (h1d c.2)).trans (by norm_num)
    calc (box c).encard = ((boxFin c).card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
      _ ≤ (16 : ℕ) := Nat.cast_le.mpr hcard_prod
      _ = 16 := Nat.cast_ofNat
  have hSfin : {p : ℤ × ℤ | (coordSquare ε p ∩ E).Nonempty}.Finite :=
    coordSquare_finite_intersect hE hε
  have hCeq : (⋃ c ∈ C, box c) = ⋃ c ∈ hCfin.toFinset, box c := by
    ext p; simp
  have henc : ({p : ℤ × ℤ | (coordSquare ε p ∩ E).Nonempty}).encard ≤
      16 * Metric.coveringNumber δ E := by
    calc ({p : ℤ × ℤ | (coordSquare ε p ∩ E).Nonempty}).encard
        ≤ (⋃ c ∈ C, box c).encard := Set.encard_le_encard hsub
      _ = (⋃ c ∈ hCfin.toFinset, box c).encard := by rw [hCeq]
      _ ≤ ∑ c ∈ hCfin.toFinset, (box c).encard := Finset.set_encard_biUnion_le hCfin.toFinset box
      _ ≤ ∑ _c ∈ hCfin.toFinset, (16 : ℕ∞) := Finset.sum_le_sum fun c _ ↦ hbox_card c
      _ = hCfin.toFinset.card * (16 : ℕ∞) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = 16 * (hCfin.toFinset.card : ℕ∞) := mul_comm _ _
      _ = 16 * C.encard := by rw [hCfin.encard_eq_coe_toFinset_card]
      _ = 16 * Metric.coveringNumber δ E := by rw [hCcard]
  rw [coordSquareCount_def, hSfin.cast_ncard_eq]
  exact henc

private noncomputable def covCount (E : Set (ℝ × ℝ)) (ε : ℝ) : ℕ :=
  (Metric.coveringNumber (Real.toNNReal ε) E).toNat

private lemma coveringNumber_ne_top_of_isBounded {E : Set (ℝ × ℝ)} (hE : Bornology.IsBounded E)
    {ε : ℝ} (hε : 0 < ε) : Metric.coveringNumber (Real.toNNReal ε) E ≠ ⊤ :=
  ne_top_of_le_ne_top (ENat.natCast_ne_top _) (coveringNumber_le_coordSquareCount hE hε)

private lemma coe_covCount_eq {E : Set (ℝ × ℝ)} (hE : Bornology.IsBounded E)
    {ε : ℝ} (hε : 0 < ε) :
    (covCount E ε : ℕ∞) = Metric.coveringNumber (Real.toNNReal ε) E :=
  ENat.natCast_toNat (coveringNumber_ne_top_of_isBounded hE hε)

private lemma covCount_anti {E : Set (ℝ × ℝ)} (hE : Bornology.IsBounded E)
    {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₁₂ : ρ₁ ≤ ρ₂) :
    covCount E ρ₂ ≤ covCount E ρ₁ := by
  have hle : (covCount E ρ₂ : ℕ∞) ≤ (covCount E ρ₁ : ℕ∞) := by
    rw [coe_covCount_eq hE (hρ₁.trans_le hρ₁₂), coe_covCount_eq hE hρ₁]
    exact Metric.coveringNumber_anti (Real.toNNReal_mono hρ₁₂)
  exact Nat.cast_le.mp hle

private lemma covCount_le_coordSquareCount {E : Set (ℝ × ℝ)} (hE : Bornology.IsBounded E)
    {ε : ℝ} (hε : 0 < ε) :
    covCount E ε ≤ coordSquareCount ε E := by
  have hle : (covCount E ε : ℕ∞) ≤ (coordSquareCount ε E : ℕ∞) := by
    rw [coe_covCount_eq hE hε]
    exact coveringNumber_le_coordSquareCount hE hε
  exact Nat.cast_le.mp hle

private lemma coordSquareCount_le_sixteen_mul_covCount {E : Set (ℝ × ℝ)}
    (hE : Bornology.IsBounded E) {ε : ℝ} (hε : 0 < ε) :
    coordSquareCount ε E ≤ 16 * covCount E (ε / 2) := by
  have hle : (coordSquareCount ε E : ℕ∞) ≤ ((16 * covCount E (ε / 2) : ℕ) : ℕ∞) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, coe_covCount_eq hE (half_pos hε)]
    exact coordSquareCount_le_sixteen_mul_coveringNumber hE hε
  exact Nat.cast_le.mp hle

private lemma covCount_pos_of_nonempty {E : Set (ℝ × ℝ)} (hE : Bornology.IsBounded E)
    (hE_ne : E.Nonempty) {ε : ℝ} (hε : 0 < ε) : 1 ≤ covCount E ε := by
  by_contra h0
  push Not at h0
  have hcov0 : Metric.coveringNumber (Real.toNNReal ε) E = 0 := by
    rw [← coe_covCount_eq hE hε]
    exact Nat.cast_eq_zero.mpr (by omega)
  exact hE_ne.ne_empty (Metric.coveringNumber_eq_zero.mp hcov0)

private lemma coordSquareCount_pos_of_nonempty {E : Set (ℝ × ℝ)} (hE : Bornology.IsBounded E)
    (hE_ne : E.Nonempty) {ε : ℝ} (hε : 0 < ε) : 1 ≤ coordSquareCount ε E :=
  (covCount_pos_of_nonempty hE hE_ne hε).trans (covCount_le_coordSquareCount hE hε)

private lemma ofReal_limsup_eq {α : Type*} {l : Filter α} [NeBot l] {f : α → ℝ} {M : ℝ}
    (hf : ∀ᶠ x in l, 0 ≤ f x ∧ f x ≤ M) :
    ENNReal.ofReal (limsup f l) = limsup (fun x ↦ ENNReal.ofReal (f x)) l := by
  have hbdd_le : IsBoundedUnder (· ≤ ·) l f := ⟨M, hf.mono fun _ h ↦ h.2⟩
  have hcobdd_le : IsCoboundedUnder (· ≤ ·) l f :=
    IsBoundedUnder.isCoboundedUnder_le ⟨0, hf.mono fun _ h ↦ h.1⟩
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt fun b hb ↦ ?_
    rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hb with ⟨t, hlt, htb⟩
    have hev : ∀ᶠ x in l, f x ≤ (t : ℝ) := by
      filter_upwards [eventually_lt_of_limsup_lt hlt (by isBoundedDefault)] with x hx
      by_contra! hgt
      have hle : (t : ℝ≥0∞) ≤ ENNReal.ofReal (f x) := by
        simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hgt.le
      exact hx.not_ge hle
    exact (ENNReal.ofReal_le_ofReal (limsup_le_of_le hcobdd_le hev)).trans_lt
      (by simpa only [ENNReal.ofReal_coe_nnreal] using htb)
  · have hnonneg : 0 ≤ limsup f l := by
      refine le_limsup_of_le hbdd_le fun b hb ↦ ?_
      obtain ⟨x, hx1, hx2⟩ := ((hf.mono fun _ h ↦ h.1).and hb).exists
      exact hx1.trans hx2
    refine le_of_forall_gt fun b hb ↦ ?_
    rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hb with ⟨t, hlt, htb⟩
    have hlt_real : limsup f l < (t : ℝ) := by
      by_contra! hge
      have hle : (t : ℝ≥0∞) ≤ ENNReal.ofReal (limsup f l) := by
        simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hge
      exact hlt.not_ge hle
    have hev : ∀ᶠ x in l, ENNReal.ofReal (f x) ≤ (t : ℝ≥0∞) := by
      filter_upwards [eventually_lt_of_limsup_lt hlt_real hbdd_le] with x hx
      simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hx.le
    exact (limsup_le_of_le (by isBoundedDefault) hev).trans_lt htb

private lemma ofReal_liminf_eq {α : Type*} {l : Filter α} [NeBot l] {f : α → ℝ} {M : ℝ}
    (hf : ∀ᶠ x in l, 0 ≤ f x ∧ f x ≤ M) :
    ENNReal.ofReal (liminf f l) = liminf (fun x ↦ ENNReal.ofReal (f x)) l := by
  have hbdd_le : IsBoundedUnder (· ≤ ·) l f := ⟨M, hf.mono fun _ h ↦ h.2⟩
  have hbdd_ge : IsBoundedUnder (· ≥ ·) l f := ⟨0, hf.mono fun _ h ↦ h.1⟩
  have hcobdd_ge : IsCoboundedUnder (· ≥ ·) l f :=
    IsBoundedUnder.isCoboundedUnder_ge ⟨M, hf.mono fun _ h ↦ h.2⟩
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt fun b hb ↦ ?_
    rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hb with ⟨t, hlt, htb⟩
    have hfreq : ∃ᶠ x in l, f x ≤ (t : ℝ) := by
      refine (frequently_lt_of_liminf_lt (by isBoundedDefault) hlt).mono fun x hx ↦ ?_
      by_contra! hgt
      have hle : (t : ℝ≥0∞) ≤ ENNReal.ofReal (f x) := by
        simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hgt.le
      exact hx.not_ge hle
    have hlim_le : liminf f l ≤ (t : ℝ) := liminf_le_of_frequently_le hfreq
    calc ENNReal.ofReal (liminf f l)
        ≤ ENNReal.ofReal (t : ℝ) := ENNReal.ofReal_le_ofReal hlim_le
      _ = (t : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
      _ < b := htb
  · have hnonneg : 0 ≤ liminf f l := le_liminf_of_le hcobdd_ge (hf.mono fun _ h ↦ h.1)
    refine le_of_forall_gt fun b hb ↦ ?_
    rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hb with ⟨t, hlt, htb⟩
    have hlt_real : liminf f l < (t : ℝ) := by
      by_contra! hle
      have hle' : (t : ℝ≥0∞) ≤ ENNReal.ofReal (liminf f l) := by
        simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hle
      exact hlt.not_ge hle'
    have hfreq : ∃ᶠ x in l, ENNReal.ofReal (f x) ≤ (t : ℝ≥0∞) := by
      refine (frequently_lt_of_liminf_lt (by isBoundedDefault) hlt_real).mono fun x hx ↦ ?_
      simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hx.le
    exact (liminf_le_of_frequently_le hfreq).trans_lt htb

private lemma log_coordSquareCount_div_eventually_bounded {E : Set (ℝ × ℝ)}
    (hE : Bornology.IsBounded E) :
    ∀ᶠ ε in 𝓝[>] 0,
      0 ≤ Real.log (coordSquareCount ε E : ℝ) / (-Real.log ε) ∧
        Real.log (coordSquareCount ε E : ℝ) / (-Real.log ε) ≤ 4 := by
  rcases hE.subset_closedBall (0 : ℝ × ℝ) with ⟨R, hR⟩
  let C : ℝ := 2 * (|R| + 1) + 5
  have hCpos : 0 < C := by positivity
  let δ₀ : ℝ := min (1 / 2) (1 / C)
  have hδ₀ : 0 < δ₀ := lt_min (by norm_num) (one_div_pos.mpr hCpos)
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with ε hε
  have hε0 : 0 < ε := hε.1
  have hε_half : ε < 1 / 2 := hε.2.trans_le (min_le_left _ _)
  have hε_one : ε < 1 := hε_half.trans (by norm_num)
  have hneg_log : 0 < -Real.log ε := neg_pos.mpr (Real.log_neg hε0 hε_one)
  have hlog_nonneg : 0 ≤ Real.log (coordSquareCount ε E : ℝ) := by
    rcases Nat.eq_zero_or_pos (coordSquareCount ε E) with h0 | hpos
    · simp [h0]
    · exact Real.log_nonneg (by exact_mod_cast hpos)
  refine ⟨div_nonneg hlog_nonneg hneg_log.le, ?_⟩
  let B : ℤ := ⌈(|R| + 1) / ε⌉ + 1
  have hcard_le : coordSquareCount ε E ≤ (Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B).card := by
    rw [coordSquareCount_def, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (coordSquare_subset_Icc_box hR hε0) (Finset.finite_toSet _)
  have h1d_real : ((Finset.Icc (-B) B).card : ℝ) ≤ C / ε := by
    have hB_nonneg : (0 : ℝ) ≤ (B : ℝ) := by
      have : (0 : ℝ) ≤ (|R| + 1) / ε := by positivity
      have : (0 : ℝ) ≤ (⌈(|R| + 1) / ε⌉ : ℝ) := this.trans (Int.le_ceil _)
      dsimp [B]; push_cast; linarith
    have hcard_eq : ((Finset.Icc (-B) B).card : ℝ) = 2 * (B : ℝ) + 1 := by
      rw [Int.card_Icc]
      have hnonneg_int : 0 ≤ B + 1 - -B := by
        rw [← Int.cast_le (R := ℝ)]; push_cast; linarith
      norm_cast
      rw [Int.toNat_of_nonneg hnonneg_int]
      ring
    have hceil_lt : (⌈(|R| + 1) / ε⌉ : ℝ) < (|R| + 1) / ε + 1 := Int.ceil_lt_add_one _
    have h1_le_inv : 1 ≤ 1 / ε := (one_le_div hε0).mpr hε_one.le
    rw [hcard_eq]; dsimp [B, C]; push_cast
    have hadd : (2 * (|R| + 1) + 5) / ε = 2 * ((|R| + 1) / ε) + 5 * (1 / ε) := by ring
    linarith
  have hcount_real : (coordSquareCount ε E : ℝ) ≤ (ε⁻¹) ^ 4 := by
    have h1 : (coordSquareCount ε E : ℝ) ≤ (C / ε) ^ 2 := by
      have hcast : (coordSquareCount ε E : ℝ) ≤
          ((Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B).card : ℝ) := Nat.cast_le.mpr hcard_le
      rw [Finset.card_product, Nat.cast_mul, ← sq] at hcast
      exact hcast.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) h1d_real 2)
    have hC_le_inv : C ≤ ε⁻¹ := by
      have hle : ε ≤ 1 / C := (hε.2.trans_le (min_le_right _ _)).le
      rw [one_div] at hle
      exact (le_inv_comm₀ hε0 hCpos).mp hle
    have h2 : C / ε ≤ (ε⁻¹) ^ 2 := by
      rw [div_eq_mul_inv, sq]
      exact mul_le_mul_of_nonneg_right hC_le_inv (inv_nonneg.mpr hε0.le)
    exact h1.trans ((pow_le_pow_left₀ (by positivity) h2 2).trans_eq (by ring))
  rcases Nat.eq_zero_or_pos (coordSquareCount ε E) with h0 | hpos
  · simp [h0]
  · rw [div_le_iff₀ hneg_log]
    have hlog_le : Real.log (coordSquareCount ε E : ℝ) ≤ Real.log ((ε⁻¹) ^ 4) :=
      Real.log_le_log (Nat.cast_pos.mpr hpos) hcount_real
    rw [Real.log_pow, Real.log_inv] at hlog_le
    push_cast at hlog_le; linarith

private lemma tendsto_half_nhdsGT_zero :
    Tendsto (fun ε : ℝ ↦ ε / 2) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa using ((continuous_id.div_const 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun _ hε ↦ half_pos hε)

private lemma tendsto_two_mul_nhdsGT_zero :
    Tendsto (fun ε : ℝ ↦ ε * 2) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa using ((continuous_id.mul_const 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun _ hε ↦ mul_pos hε zero_lt_two)

private lemma tendsto_neg_log_nhdsGT_zero :
    Tendsto (fun ε : ℝ ↦ -Real.log ε) (𝓝[>] 0) atTop :=
  Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero

private lemma tendsto_const_div_neg_log (c : ℝ) :
    Tendsto (fun ε : ℝ ↦ c / (-Real.log ε)) (𝓝[>] 0) (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_neg_log_nhdsGT_zero

private lemma tendsto_neg_log_half_div_neg_log :
    Tendsto (fun ε : ℝ ↦ (-Real.log (ε / 2)) / (-Real.log ε)) (𝓝[>] 0) (𝓝 1) := by
  have h1 : Tendsto (fun ε : ℝ ↦ (1 : ℝ) + Real.log 2 / (-Real.log ε)) (𝓝[>] 0) (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add (tendsto_const_div_neg_log (Real.log 2))
  refine h1.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  have hlog_ne : Real.log ε ≠ 0 := (Real.log_neg hε.1 hε.2).ne
  rw [Real.log_div hε.1.ne' two_ne_zero]
  field_simp [hlog_ne]
  ring

private lemma ofReal_log_coordSquareCount_div_le {E : Set (ℝ × ℝ)}
    (hE : Bornology.IsBounded E) (hE_ne : E.Nonempty) {ε₁ ε₂ : ℝ}
    (hε₁ : 0 < ε₁) (hε₁_lt : ε₁ < 1) (hε₂ : 0 < ε₂) (hε₂_lt : ε₂ < 1)
    (hε₂_le : ε₂ ≤ ε₁ / 2) {s t : ℝ≥0}
    (hcov : ENNReal.ofReal (Real.log (covCount E ε₂ : ℝ) / (-Real.log ε₂)) < s)
    (hsmall : Real.log 16 / (-Real.log ε₁) +
      ((-Real.log ε₂) / (-Real.log ε₁)) * (s : ℝ) < (t : ℝ)) :
    ENNReal.ofReal (Real.log (coordSquareCount ε₁ E : ℝ) / (-Real.log ε₁)) ≤ t := by
  have hneg1 : 0 < -Real.log ε₁ := neg_pos.mpr (Real.log_neg hε₁ hε₁_lt)
  have hneg2 : 0 < -Real.log ε₂ := neg_pos.mpr (Real.log_neg hε₂ hε₂_lt)
  have hlog1_ne : Real.log ε₁ ≠ 0 := (Real.log_neg hε₁ hε₁_lt).ne
  have hcov_le_s : Real.log (covCount E ε₂ : ℝ) / (-Real.log ε₂) ≤ (s : ℝ) := by
    by_contra! hgt
    exact hcov.not_ge
      (by simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hgt.le)
  have hcov_pos : (0 : ℝ) < (covCount E ε₂ : ℝ) :=
    Nat.cast_pos.mpr (covCount_pos_of_nonempty hE hE_ne hε₂)
  have hsq_pos : (0 : ℝ) < (coordSquareCount ε₁ E : ℝ) :=
    Nat.cast_pos.mpr (coordSquareCount_pos_of_nonempty hE hE_ne hε₁)
  have hcount_le : (coordSquareCount ε₁ E : ℝ) ≤ 16 * (covCount E ε₂ : ℝ) := by
    have h1 := coordSquareCount_le_sixteen_mul_covCount hE hε₁
    have h2 := covCount_anti hE hε₂ hε₂_le
    exact_mod_cast h1.trans (Nat.mul_le_mul_left 16 h2)
  have hlog_sq : Real.log (coordSquareCount ε₁ E : ℝ) ≤
      Real.log 16 + Real.log (covCount E ε₂ : ℝ) := by
    calc Real.log (coordSquareCount ε₁ E : ℝ)
        ≤ Real.log (16 * (covCount E ε₂ : ℝ)) := Real.log_le_log hsq_pos hcount_le
      _ = Real.log 16 + Real.log (covCount E ε₂ : ℝ) :=
          Real.log_mul (by norm_num) hcov_pos.ne'
  have h1 : Real.log (covCount E ε₂ : ℝ) ≤ (s : ℝ) * (-Real.log ε₂) :=
    (div_le_iff₀ hneg2).mp hcov_le_s
  have h2 : Real.log (coordSquareCount ε₁ E : ℝ) / (-Real.log ε₁) ≤
      Real.log 16 / (-Real.log ε₁) + ((-Real.log ε₂) / (-Real.log ε₁)) * (s : ℝ) := by
    rw [div_le_iff₀ hneg1]
    have hmul : (Real.log 16 / (-Real.log ε₁) +
        ((-Real.log ε₂) / (-Real.log ε₁)) * (s : ℝ)) * (-Real.log ε₁) =
        Real.log 16 + (s : ℝ) * (-Real.log ε₂) := by
      field_simp [hlog1_ne]; ring
    linarith
  simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal (h2.trans hsmall.le)

private lemma limsup_coordSquareCount_eq_upperBoxDim {E : Set (ℝ × ℝ)}
    (hE : Bornology.IsBounded E) (hE_ne : E.Nonempty) :
    limsup (fun ε : ℝ ↦ ENNReal.ofReal (Real.log (coordSquareCount ε E : ℝ) / (-Real.log ε)))
      (𝓝[>] 0) = Metric.upperBoxDim E := by
  set f_sq : ℝ → ℝ≥0∞ :=
    fun ε ↦ ENNReal.ofReal (Real.log (coordSquareCount ε E : ℝ) / (-Real.log ε))
  set f_cov : ℝ → ℝ≥0∞ :=
    fun ε ↦ ENNReal.ofReal (Real.log (covCount E ε : ℝ) / (-Real.log ε))
  have hcov_eq : limsup f_cov (𝓝[>] 0) = Metric.upperBoxDim E := by
    refine (Metric.upperBoxDim_eq_limsup_log_div_neg_log hE zero_lt_one zero_lt_one zero_lt_one
      (fun ρ hρ ↦ ?_) (fun ρ hρ ↦ ?_)).symm
    · rw [one_mul, coe_covCount_eq hE hρ.1]
    · rw [one_mul, coe_covCount_eq hE hρ.1]
      exact Metric.coveringNumber_le_packingNumber _ E
  rw [← hcov_eq]
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt fun b hb ↦ ?_
    rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hb with ⟨t, hlt, htb⟩
    rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hlt with ⟨s, hls, hst⟩
    have hhalf_lt : limsup (f_cov ∘ fun ε ↦ ε / 2) (𝓝[>] 0) < s :=
      tendsto_half_nhdsGT_zero.limsup_comp_le_limsup.trans_lt hls
    have htend : Tendsto
        (fun ε : ℝ ↦ Real.log 16 / (-Real.log ε) +
          ((-Real.log (ε / 2)) / (-Real.log ε)) * (s : ℝ))
        (𝓝[>] 0) (𝓝 (s : ℝ)) := by
      simpa only [zero_add, one_mul] using
        (tendsto_const_div_neg_log (Real.log 16)).add
          (tendsto_neg_log_half_div_neg_log.mul_const (s : ℝ))
    have hev_bound : ∀ᶠ ε in 𝓝[>] 0, f_sq ε ≤ (t : ℝ≥0∞) := by
      filter_upwards [eventually_lt_of_limsup_lt hhalf_lt (by isBoundedDefault),
        Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2),
        (tendsto_order.1 htend).2 (t : ℝ) (NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hst))]
        with ε hε_half hε_Ioo hε_small
      exact ofReal_log_coordSquareCount_div_le hE hE_ne hε_Ioo.1 (by linarith [hε_Ioo.2])
        (half_pos hε_Ioo.1) (by linarith [hε_Ioo.2]) le_rfl hε_half hε_small
    exact (limsup_le_of_le (by isBoundedDefault) hev_bound).trans_lt htb
  · refine limsup_le_limsup ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    have hneg : 0 < -Real.log ε := neg_pos.mpr (Real.log_neg hε.1 hε.2)
    have h1 : (1 : ℝ) ≤ (covCount E ε : ℝ) :=
      Nat.one_le_cast.mpr (covCount_pos_of_nonempty hE hE_ne hε.1)
    have hle : (covCount E ε : ℝ) ≤ (coordSquareCount ε E : ℝ) :=
      Nat.cast_le.mpr (covCount_le_coordSquareCount hE hε.1)
    exact ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hle) hneg.le)

private lemma liminf_coordSquareCount_eq_lowerBoxDim {E : Set (ℝ × ℝ)}
    (hE : Bornology.IsBounded E) (hE_ne : E.Nonempty) :
    liminf (fun ε : ℝ ↦ ENNReal.ofReal (Real.log (coordSquareCount ε E : ℝ) / (-Real.log ε)))
      (𝓝[>] 0) = Metric.lowerBoxDim E := by
  set f_sq : ℝ → ℝ≥0∞ :=
    fun ε ↦ ENNReal.ofReal (Real.log (coordSquareCount ε E : ℝ) / (-Real.log ε))
  set f_cov : ℝ → ℝ≥0∞ :=
    fun ε ↦ ENNReal.ofReal (Real.log (covCount E ε : ℝ) / (-Real.log ε))
  have hcov_eq : liminf f_cov (𝓝[>] 0) = Metric.lowerBoxDim E := by
    refine (Metric.lowerBoxDim_eq_liminf_log_div_neg_log hE zero_lt_one zero_lt_one zero_lt_one
      (fun ρ hρ ↦ ?_) (fun ρ hρ ↦ ?_)).symm
    · rw [one_mul, coe_covCount_eq hE hρ.1]
    · rw [one_mul, coe_covCount_eq hE hρ.1]
      exact Metric.coveringNumber_le_packingNumber _ E
  rw [← hcov_eq]
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt fun b hb ↦ ?_
    rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hb with ⟨t, hlt, htb⟩
    rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hlt with ⟨s, hls, hst⟩
    have hcomp_eq : (f_cov ∘ fun ε ↦ ε / 2) ∘ (fun ε ↦ ε * 2) = f_cov := by ext ε; simp
    have hhalf_lt : liminf (f_cov ∘ fun ε ↦ ε / 2) (𝓝[>] 0) < s := by
      calc liminf (f_cov ∘ fun ε ↦ ε / 2) (𝓝[>] 0)
          ≤ liminf ((f_cov ∘ fun ε ↦ ε / 2) ∘ (fun ε ↦ ε * 2)) (𝓝[>] 0) :=
            tendsto_two_mul_nhdsGT_zero.liminf_le_liminf_comp
        _ = liminf f_cov (𝓝[>] 0) := by rw [hcomp_eq]
        _ < s := hls
    have htend : Tendsto
        (fun ε : ℝ ↦ Real.log 16 / (-Real.log ε) +
          ((-Real.log (ε / 2)) / (-Real.log ε)) * (s : ℝ))
        (𝓝[>] 0) (𝓝 (s : ℝ)) := by
      simpa only [zero_add, one_mul] using
        (tendsto_const_div_neg_log (Real.log 16)).add
          (tendsto_neg_log_half_div_neg_log.mul_const (s : ℝ))
    have hfreq_bound : ∃ᶠ ε in 𝓝[>] 0, f_sq ε ≤ (t : ℝ≥0∞) := by
      refine ((frequently_lt_of_liminf_lt (by isBoundedDefault) hhalf_lt).and_eventually
        (Filter.inter_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))
          ((tendsto_order.1 htend).2 (t : ℝ)
            (NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hst))))).mono
          fun ε ⟨hε_half, hε_Ioo, hε_small⟩ ↦ ?_
      exact ofReal_log_coordSquareCount_div_le hE hE_ne hε_Ioo.1 (by linarith [hε_Ioo.2])
        (half_pos hε_Ioo.1) (by linarith [hε_Ioo.2]) le_rfl hε_half hε_small
    exact (liminf_le_of_frequently_le hfreq_bound).trans_lt htb
  · refine liminf_le_liminf ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    have hneg : 0 < -Real.log ε := neg_pos.mpr (Real.log_neg hε.1 hε.2)
    have h1 : (1 : ℝ) ≤ (covCount E ε : ℝ) :=
      Nat.one_le_cast.mpr (covCount_pos_of_nonempty hE hE_ne hε.1)
    have hle : (covCount E ε : ℝ) ≤ (coordSquareCount ε E : ℝ) :=
      Nat.cast_le.mpr (covCount_le_coordSquareCount hE hε.1)
    exact ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hle) hneg.le)

/-- Equivalence between `coordUpperBoxDim E` (defined via $\varepsilon$-coordinate squares)
and `Metric.upperBoxDim E` in $[0, \infty]$. -/
theorem ofReal_coordUpperBoxDim_eq {E : Set (ℝ × ℝ)} (hE : Bornology.IsBounded E) :
    ENNReal.ofReal (coordUpperBoxDim E) = Metric.upperBoxDim E := by
  by_cases hE_ne : E.Nonempty
  · rw [coordUpperBoxDim_def, ofReal_limsup_eq (by
      filter_upwards [log_coordSquareCount_div_eventually_bounded hE, Ioo_mem_nhdsGT zero_lt_one]
        with ε hb hε
      rwa [one_div, Real.log_inv])]
    have hcongr :
        (fun ε : ℝ ↦ ENNReal.ofReal (Real.log (coordSquareCount ε E : ℝ) / Real.log (1 / ε)))
          =ᶠ[𝓝[>] 0]
        (fun ε : ℝ ↦ ENNReal.ofReal (Real.log (coordSquareCount ε E : ℝ) / (-Real.log ε))) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε _
      rw [one_div, Real.log_inv]
    rw [limsup_congr hcongr]
    exact limsup_coordSquareCount_eq_upperBoxDim hE hE_ne
  · rw [Set.not_nonempty_iff_eq_empty.mp hE_ne, Metric.upperBoxDim_empty, coordUpperBoxDim_def]
    have hzero : ∀ ε : ℝ, coordSquareCount ε (∅ : Set (ℝ × ℝ)) = 0 := fun ε ↦ by
      simp [coordSquareCount_def]
    simp [hzero]

/-- Equivalence between `coordLowerBoxDim E` (defined via $\varepsilon$-coordinate squares)
and `Metric.lowerBoxDim E` in $[0, \infty]$. -/
theorem ofReal_coordLowerBoxDim_eq {E : Set (ℝ × ℝ)} (hE : Bornology.IsBounded E) :
    ENNReal.ofReal (coordLowerBoxDim E) = Metric.lowerBoxDim E := by
  by_cases hE_ne : E.Nonempty
  · rw [coordLowerBoxDim_def, ofReal_liminf_eq (by
      filter_upwards [log_coordSquareCount_div_eventually_bounded hE, Ioo_mem_nhdsGT zero_lt_one]
        with ε hb hε
      rwa [one_div, Real.log_inv])]
    have hcongr :
        (fun ε : ℝ ↦ ENNReal.ofReal (Real.log (coordSquareCount ε E : ℝ) / Real.log (1 / ε)))
          =ᶠ[𝓝[>] 0]
        (fun ε : ℝ ↦ ENNReal.ofReal (Real.log (coordSquareCount ε E : ℝ) / (-Real.log ε))) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε _
      rw [one_div, Real.log_inv]
    rw [liminf_congr hcongr]
    exact liminf_coordSquareCount_eq_lowerBoxDim hE hE_ne
  · rw [Set.not_nonempty_iff_eq_empty.mp hE_ne, Metric.lowerBoxDim_empty, coordLowerBoxDim_def]
    have hzero : ∀ ε : ℝ, coordSquareCount ε (∅ : Set (ℝ × ℝ)) = 0 := fun ε ↦ by
      simp [coordSquareCount_def]
    simp [hzero]

theorem coordLowerBoxDim_nonneg {E : Set (ℝ × ℝ)} (hE : Bornology.IsBounded E) :
    0 ≤ coordLowerBoxDim E := by
  rw [coordLowerBoxDim_def]
  have hf : ∀ᶠ ε in 𝓝[>] 0, 0 ≤ Real.log (coordSquareCount ε E : ℝ) / Real.log (1 / ε) := by
    filter_upwards [log_coordSquareCount_div_eventually_bounded hE, Ioo_mem_nhdsGT zero_lt_one]
      with ε hb _
    rw [one_div, Real.log_inv]; exact hb.1
  have hf_le : ∀ᶠ ε in 𝓝[>] 0, Real.log (coordSquareCount ε E : ℝ) / Real.log (1 / ε) ≤ 4 := by
    filter_upwards [log_coordSquareCount_div_eventually_bounded hE, Ioo_mem_nhdsGT zero_lt_one]
      with ε hb _
    rw [one_div, Real.log_inv]; exact hb.2
  have hcobdd : IsCoboundedUnder (· ≥ ·) (𝓝[>] 0)
      (fun ε : ℝ ↦ Real.log (coordSquareCount ε E : ℝ) / Real.log (1 / ε)) :=
    IsBoundedUnder.isCoboundedUnder_ge ⟨4, hf_le⟩
  exact le_liminf_of_le hcobdd hf

theorem coordUpperBoxDim_nonneg {E : Set (ℝ × ℝ)} (hE : Bornology.IsBounded E) :
    0 ≤ coordUpperBoxDim E := by
  rw [coordUpperBoxDim_def]
  have hf : ∀ᶠ ε in 𝓝[>] 0, 0 ≤ Real.log (coordSquareCount ε E : ℝ) / Real.log (1 / ε) := by
    filter_upwards [log_coordSquareCount_div_eventually_bounded hE, Ioo_mem_nhdsGT zero_lt_one]
      with ε hb _
    rw [one_div, Real.log_inv]; exact hb.1
  have hf_le : ∀ᶠ ε in 𝓝[>] 0, Real.log (coordSquareCount ε E : ℝ) / Real.log (1 / ε) ≤ 4 := by
    filter_upwards [log_coordSquareCount_div_eventually_bounded hE, Ioo_mem_nhdsGT zero_lt_one]
      with ε hb _
    rw [one_div, Real.log_inv]; exact hb.2
  refine le_limsup_of_le ⟨4, hf_le⟩ fun b hb ↦ ?_
  obtain ⟨ε, hε0, hεb⟩ := (hf.and hb).exists
  exact hε0.trans hεb

/-- Lower box dimension is at most upper box dimension for bounded sets. -/
theorem coordLowerBoxDim_le_coordUpperBoxDim {E : Set (ℝ × ℝ)} (hE : Bornology.IsBounded E)
    (_hE_ne : E.Nonempty) : coordLowerBoxDim E ≤ coordUpperBoxDim E := by
  rw [← ENNReal.ofReal_le_ofReal_iff (coordUpperBoxDim_nonneg hE),
    ofReal_coordLowerBoxDim_eq hE, ofReal_coordUpperBoxDim_eq hE]
  exact Metric.lowerBoxDim_le_upperBoxDim E

private lemma log_seq_coordSquareCount_div_eventually_bounded {N : ℕ} (hN : 2 ≤ N)
    {E : Set (ℝ × ℝ)} (hE : Bornology.IsBounded E) :
    ∀ᶠ k : ℕ in atTop,
      0 ≤ Real.log (coordSquareCount ((N : ℝ) ^ (-(k : ℤ))) E : ℝ) / ((k : ℝ) * Real.log N) ∧
        Real.log (coordSquareCount ((N : ℝ) ^ (-(k : ℤ))) E : ℝ) / ((k : ℝ) * Real.log N) ≤ 4 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNgt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hr0 : 0 < (N : ℝ)⁻¹ := inv_pos.mpr hNpos
  have hr1 : (N : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hNgt1
  have htend : Tendsto (fun k : ℕ ↦ ((N : ℝ)⁻¹) ^ k) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1)
      (Eventually.of_forall fun k ↦ pow_pos hr0 k)
  filter_upwards [htend.eventually (log_coordSquareCount_div_eventually_bounded hE)] with k hk
  have hpow_eq : ((N : ℝ)⁻¹) ^ k = (N : ℝ) ^ (-(k : ℤ)) := by
    rw [zpow_neg, zpow_natCast, inv_pow]
  have hden : -Real.log ((N : ℝ) ^ (-(k : ℤ))) = (k : ℝ) * Real.log (N : ℝ) := by
    rw [← hpow_eq, Real.log_pow, Real.log_inv]; ring
  rwa [hpow_eq, hden] at hk

private lemma tendsto_seq_scale_ratio {N : ℕ} (hN : 2 ≤ N) (s : ℝ) :
    Tendsto
      (fun k : ℕ ↦ Real.log 16 / ((k : ℝ) * Real.log N) +
        (((k + 1 : ℕ) : ℝ) / (k : ℝ)) * s)
      atTop (𝓝 s) := by
  have hNgt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have htend1 : Tendsto (fun k : ℕ ↦ Real.log 16 / ((k : ℝ) * Real.log N)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_mul_const (Real.log_pos hNgt1))
  have htend2 : Tendsto (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) / (k : ℝ))) atTop (𝓝 1) := by
    have hsub : Tendsto (fun k : ℕ ↦ (1 : ℝ) + 1 / (k : ℝ)) atTop (𝓝 1) := by
      simpa only [add_zero] using
        tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hk_ne]
  simpa only [zero_add, one_mul] using htend1.add (htend2.mul_const s)

private lemma ofReal_seqUpperBoxDim_eq {N : ℕ} (hN : 2 ≤ N) {E : Set (ℝ × ℝ)}
    (hE : Bornology.IsBounded E) (hE_ne : E.Nonempty) :
    ENNReal.ofReal (seqUpperBoxDim N E) = Metric.upperBoxDim E := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNgt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  let r : ℝ := (N : ℝ)⁻¹
  have hr0 : 0 < r := inv_pos.mpr hNpos
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hNgt1
  have hlog_r : -Real.log r = Real.log (N : ℝ) := by simp [r]
  have hpow_eq : ∀ k : ℕ, r ^ k = (N : ℝ) ^ (-(k : ℤ)) := fun k ↦ by
    dsimp [r]; rw [zpow_neg, zpow_natCast, inv_pow]
  rw [seqUpperBoxDim_def, ofReal_limsup_eq (log_seq_coordSquareCount_div_eventually_bounded hN hE)]
  set g_sq : ℕ → ℝ≥0∞ :=
    fun k ↦ ENNReal.ofReal (Real.log (coordSquareCount (r ^ k) E : ℝ) / (-Real.log (r ^ k)))
  set g_cov : ℕ → ℝ≥0∞ :=
    fun k ↦ ENNReal.ofReal (Real.log (covCount E (r ^ k) : ℝ) / (-Real.log (r ^ k)))
  have hseq_eq :
      (fun k : ℕ ↦ ENNReal.ofReal (Real.log (coordSquareCount ((N : ℝ) ^ (-(k : ℤ))) E : ℝ) /
        ((k : ℝ) * Real.log N))) = g_sq := by
    ext k
    dsimp only [g_sq]
    rw [← hpow_eq, Real.log_pow, ← mul_neg, hlog_r]
  rw [hseq_eq]
  have hcov_eq : limsup g_cov atTop = Metric.upperBoxDim E := by
    have h1 := Metric.upperBoxDim_eq_limsup_log_div_neg_log hE zero_lt_one zero_lt_one zero_lt_one
      (fun ρ hρ ↦ by rw [one_mul, coe_covCount_eq hE hρ.1])
      (fun ρ hρ ↦ by
        rw [one_mul, coe_covCount_eq hE hρ.1]; exact Metric.coveringNumber_le_packingNumber _ E)
    have h2 := Metric.limsup_log_div_neg_log_eq_limsup_pow (N := covCount E) hr0 hr1
      (fun _ _ h1' h12 _ ↦ covCount_anti hE h1' h12)
    rw [h1, h2]
    congr 1; ext k; simp [g_cov, Real.log_pow]
  rw [← hcov_eq]
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt fun b hb ↦ ?_
    rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hb with ⟨t, hlt, htb⟩
    rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hlt with ⟨s, hls, hst⟩
    have hshift_lt : limsup (fun k : ℕ ↦ g_cov (k + 1)) atTop < s :=
      ((tendsto_add_atTop_nat 1).limsup_comp_le_limsup).trans_lt hls
    have hev_bound : ∀ᶠ k : ℕ in atTop, g_sq k ≤ (t : ℝ≥0∞) := by
      filter_upwards [eventually_lt_of_limsup_lt hshift_lt (by isBoundedDefault),
        eventually_ge_atTop 1,
        (tendsto_order.1 (tendsto_seq_scale_ratio hN (s : ℝ))).2 (t : ℝ)
          (NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hst))]
        with k hk_cov hk1 hk_small
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hNgt1
      have hrk1_le : r ^ (k + 1) ≤ r ^ k / 2 := by
        rw [pow_succ, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left
          (inv_anti₀ zero_lt_two (by exact_mod_cast hN)) (pow_nonneg hr0.le k)
      have hsmall' : Real.log 16 / (-Real.log (r ^ k)) +
          ((-Real.log (r ^ (k + 1))) / (-Real.log (r ^ k))) * (s : ℝ) < (t : ℝ) := by
        have h1 : -Real.log (r ^ k) = (k : ℝ) * Real.log N := by
          rw [Real.log_pow, ← mul_neg, hlog_r]
        have h2 : -Real.log (r ^ (k + 1)) = ((k + 1 : ℕ) : ℝ) * Real.log N := by
          rw [Real.log_pow, ← mul_neg, hlog_r]
        rw [h1, h2]
        have hdiv : (((k + 1 : ℕ) : ℝ) * Real.log N) / ((k : ℝ) * Real.log N) =
            ((k + 1 : ℕ) : ℝ) / (k : ℝ) := by
          push_cast; field_simp [hk_pos.ne', hlogN_pos.ne']
        rwa [hdiv]
      exact ofReal_log_coordSquareCount_div_le hE hE_ne (pow_pos hr0 k)
        (pow_lt_one₀ hr0.le hr1 (by omega)) (pow_pos hr0 (k + 1))
        (pow_lt_one₀ hr0.le hr1 (by omega)) hrk1_le hk_cov hsmall'
    exact (limsup_le_of_le (by isBoundedDefault) hev_bound).trans_lt htb
  · refine limsup_le_limsup ?_
    filter_upwards [eventually_ge_atTop 1] with k hk1
    have hden : 0 < -Real.log (r ^ k) := by
      rw [Real.log_pow, ← mul_neg, hlog_r]
      exact mul_pos (Nat.cast_pos.mpr (by omega)) (Real.log_pos hNgt1)
    have h1 : (1 : ℝ) ≤ (covCount E (r ^ k) : ℝ) :=
      Nat.one_le_cast.mpr (covCount_pos_of_nonempty hE hE_ne (pow_pos hr0 k))
    have hle : (covCount E (r ^ k) : ℝ) ≤ (coordSquareCount (r ^ k) E : ℝ) :=
      Nat.cast_le.mpr (covCount_le_coordSquareCount hE (pow_pos hr0 k))
    exact ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hle) hden.le)

private lemma ofReal_seqLowerBoxDim_eq {N : ℕ} (hN : 2 ≤ N) {E : Set (ℝ × ℝ)}
    (hE : Bornology.IsBounded E) (hE_ne : E.Nonempty) :
    ENNReal.ofReal (seqLowerBoxDim N E) = Metric.lowerBoxDim E := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNgt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  let r : ℝ := (N : ℝ)⁻¹
  have hr0 : 0 < r := inv_pos.mpr hNpos
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hNgt1
  have hlog_r : -Real.log r = Real.log (N : ℝ) := by simp [r]
  have hpow_eq : ∀ k : ℕ, r ^ k = (N : ℝ) ^ (-(k : ℤ)) := fun k ↦ by
    dsimp [r]; rw [zpow_neg, zpow_natCast, inv_pow]
  rw [seqLowerBoxDim_def, ofReal_liminf_eq (log_seq_coordSquareCount_div_eventually_bounded hN hE)]
  set g_sq : ℕ → ℝ≥0∞ :=
    fun k ↦ ENNReal.ofReal (Real.log (coordSquareCount (r ^ k) E : ℝ) / (-Real.log (r ^ k)))
  set g_cov : ℕ → ℝ≥0∞ :=
    fun k ↦ ENNReal.ofReal (Real.log (covCount E (r ^ k) : ℝ) / (-Real.log (r ^ k)))
  have hseq_eq :
      (fun k : ℕ ↦ ENNReal.ofReal (Real.log (coordSquareCount ((N : ℝ) ^ (-(k : ℤ))) E : ℝ) /
        ((k : ℝ) * Real.log N))) = g_sq := by
    ext k
    dsimp only [g_sq]
    rw [← hpow_eq, Real.log_pow, ← mul_neg, hlog_r]
  rw [hseq_eq]
  have hcov_eq : liminf g_cov atTop = Metric.lowerBoxDim E := by
    have h1 := Metric.lowerBoxDim_eq_liminf_log_div_neg_log hE zero_lt_one zero_lt_one zero_lt_one
      (fun ρ hρ ↦ by rw [one_mul, coe_covCount_eq hE hρ.1])
      (fun ρ hρ ↦ by
        rw [one_mul, coe_covCount_eq hE hρ.1]; exact Metric.coveringNumber_le_packingNumber _ E)
    have h2 := Metric.liminf_log_div_neg_log_eq_liminf_pow (N := covCount E) hr0 hr1
      (fun _ _ h1' h12 _ ↦ covCount_anti hE h1' h12)
    rw [h1, h2]
    congr 1; ext k; simp [g_cov, Real.log_pow]
  rw [← hcov_eq]
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt fun b hb ↦ ?_
    rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hb with ⟨t, hlt, htb⟩
    rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hlt with ⟨s, hls, hst⟩
    have htend_sub : Tendsto (fun k : ℕ ↦ k - 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b' ↦ ⟨b' + 1, fun k hk ↦ by omega⟩
    have hcongr_shift : ((fun k : ℕ ↦ g_cov (k + 1)) ∘ (fun k : ℕ ↦ k - 1)) =ᶠ[atTop] g_cov := by
      filter_upwards [eventually_ge_atTop 1] with k hk
      simp [Nat.sub_add_cancel hk]
    have hshift_lt : liminf (fun k : ℕ ↦ g_cov (k + 1)) atTop < s := by
      calc liminf (fun k : ℕ ↦ g_cov (k + 1)) atTop
          ≤ liminf ((fun k : ℕ ↦ g_cov (k + 1)) ∘ (fun k : ℕ ↦ k - 1)) atTop :=
            htend_sub.liminf_le_liminf_comp
        _ = liminf g_cov atTop := liminf_congr hcongr_shift
        _ < s := hls
    have hfreq_bound : ∃ᶠ k : ℕ in atTop, g_sq k ≤ (t : ℝ≥0∞) := by
      refine ((frequently_lt_of_liminf_lt (by isBoundedDefault) hshift_lt).and_eventually
        (Filter.inter_mem (eventually_ge_atTop 1)
          ((tendsto_order.1 (tendsto_seq_scale_ratio hN (s : ℝ))).2 (t : ℝ)
            (NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hst))))).mono
          fun k ⟨hk_cov, hk1, hk_small⟩ ↦ ?_
      change 1 ≤ k at hk1
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hNgt1
      have hrk1_le : r ^ (k + 1) ≤ r ^ k / 2 := by
        rw [pow_succ, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left
          (inv_anti₀ zero_lt_two (by exact_mod_cast hN)) (pow_nonneg hr0.le k)
      have hsmall' : Real.log 16 / (-Real.log (r ^ k)) +
          ((-Real.log (r ^ (k + 1))) / (-Real.log (r ^ k))) * (s : ℝ) < (t : ℝ) := by
        have h1 : -Real.log (r ^ k) = (k : ℝ) * Real.log N := by
          rw [Real.log_pow, ← mul_neg, hlog_r]
        have h2 : -Real.log (r ^ (k + 1)) = ((k + 1 : ℕ) : ℝ) * Real.log N := by
          rw [Real.log_pow, ← mul_neg, hlog_r]
        rw [h1, h2]
        have hdiv : (((k + 1 : ℕ) : ℝ) * Real.log N) / ((k : ℝ) * Real.log N) =
            ((k + 1 : ℕ) : ℝ) / (k : ℝ) := by
          push_cast; field_simp [hk_pos.ne', hlogN_pos.ne']
        rwa [hdiv]
      exact ofReal_log_coordSquareCount_div_le hE hE_ne (pow_pos hr0 k)
        (pow_lt_one₀ hr0.le hr1 (by omega)) (pow_pos hr0 (k + 1))
        (pow_lt_one₀ hr0.le hr1 (by omega)) hrk1_le hk_cov hsmall'
    exact (liminf_le_of_frequently_le hfreq_bound).trans_lt htb
  · refine liminf_le_liminf ?_
    filter_upwards [eventually_ge_atTop 1] with k hk1
    have hden : 0 < -Real.log (r ^ k) := by
      rw [Real.log_pow, ← mul_neg, hlog_r]
      exact mul_pos (Nat.cast_pos.mpr (by omega)) (Real.log_pos hNgt1)
    have h1 : (1 : ℝ) ≤ (covCount E (r ^ k) : ℝ) :=
      Nat.one_le_cast.mpr (covCount_pos_of_nonempty hE hE_ne (pow_pos hr0 k))
    have hle : (covCount E (r ^ k) : ℝ) ≤ (coordSquareCount (r ^ k) E : ℝ) :=
      Nat.cast_le.mpr (covCount_le_coordSquareCount hE (pow_pos hr0 k))
    exact ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hle) hden.le)

/-- Discrete $N$-adic scale equivalence for upper box dimension. -/
theorem coordUpperBoxDim_eq_seqUpperBoxDim {N : ℕ} (hN : 2 ≤ N) {E : Set (ℝ × ℝ)}
    (hE : Bornology.IsBounded E) (hE_ne : E.Nonempty) :
    coordUpperBoxDim E = seqUpperBoxDim N E := by
  have h1 := (ofReal_coordUpperBoxDim_eq hE).trans (ofReal_seqUpperBoxDim_eq hN hE hE_ne).symm
  have hnn2 : 0 ≤ seqUpperBoxDim N E := by
    rw [seqUpperBoxDim_def]
    have hf := log_seq_coordSquareCount_div_eventually_bounded hN hE
    refine le_limsup_of_le ⟨4, hf.mono fun _ h ↦ h.2⟩ fun b hb ↦ ?_
    obtain ⟨k, hk0, hkb⟩ := ((hf.mono fun _ h ↦ h.1).and hb).exists
    exact hk0.trans hkb
  exact (ENNReal.ofReal_eq_ofReal_iff (coordUpperBoxDim_nonneg hE) hnn2).mp h1

/-- Discrete $N$-adic scale equivalence for lower box dimension. -/
theorem coordLowerBoxDim_eq_seqLowerBoxDim {N : ℕ} (hN : 2 ≤ N) {E : Set (ℝ × ℝ)}
    (hE : Bornology.IsBounded E) (hE_ne : E.Nonempty) :
    coordLowerBoxDim E = seqLowerBoxDim N E := by
  have h1 := (ofReal_coordLowerBoxDim_eq hE).trans (ofReal_seqLowerBoxDim_eq hN hE hE_ne).symm
  have hnn2 : 0 ≤ seqLowerBoxDim N E := by
    rw [seqLowerBoxDim_def]
    have hf := log_seq_coordSquareCount_div_eventually_bounded hN hE
    exact le_liminf_of_le (IsBoundedUnder.isCoboundedUnder_ge ⟨4, hf.mono fun _ h ↦ h.2⟩)
      (hf.mono fun _ h ↦ h.1)
  exact (ENNReal.ofReal_eq_ofReal_iff (coordLowerBoxDim_nonneg hE) hnn2).mp h1

/-- Falconer's lower bound $1 \le \underline{\dim}_B \Gamma g$ for any continuous function $g$ on
a non-degenerate closed interval $[a, b]$ ($a < b$). -/
theorem one_le_coordLowerBoxDim_graphOn {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) : 1 ≤ coordLowerBoxDim (graphOn a b g) := by
  have hbdd : Bornology.IsBounded (graphOn a b g) :=
    (isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk hg)).isBounded
  rw [← ENNReal.ofReal_le_ofReal_iff (coordLowerBoxDim_nonneg hbdd), ENNReal.ofReal_one,
    ofReal_coordLowerBoxDim_eq hbdd]
  have hproj_img : Prod.fst '' graphOn a b g = Icc a b := by
    ext x; simp [graphOn_def]
  let L : ℝ := b - a
  have hL : 0 < L := sub_pos.mpr hab
  let ψ : ℝ → ℝ := fun x ↦ (x - a) / L
  have hψ_img : ψ '' Icc a b = Icc (0 : ℝ) 1 := by
    ext t
    simp only [mem_image, mem_Icc, ψ]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, ⟨hxa, hxb⟩, rfl⟩
      exact ⟨div_nonneg (sub_nonneg.mpr hxa) hL.le, (div_le_one hL).mpr (by linarith)⟩
    · intro ht
      refine ⟨a + t * L, ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩, ?_⟩
      field_simp [hL.ne']; ring
  have hψ_lip : LipschitzWith (Real.toNNReal L⁻¹) ψ := by
    refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (inv_nonneg.mpr hL.le)]
    have hdiff : ψ x₁ - ψ x₂ = L⁻¹ * (x₁ - x₂) := by dsimp [ψ]; ring
    rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hL)]
  calc (1 : ℝ≥0∞)
      = dimH (segment ℝ (0 : ℝ) 1) := (Real.dimH_segment zero_ne_one).symm
    _ = dimH (Icc (0 : ℝ) 1) := by rw [segment_eq_Icc zero_le_one]
    _ = dimH (ψ '' Icc a b) := by rw [hψ_img]
    _ ≤ dimH (Icc a b) := hψ_lip.dimH_image_le _
    _ = dimH (Prod.fst '' graphOn a b g) := by rw [hproj_img]
    _ ≤ dimH (graphOn a b g) := LipschitzWith.prod_fst.dimH_image_le _
    _ ≤ Metric.lowerBoxDim (graphOn a b g) := Metric.dimH_le_lowerBoxDim _

end BoxDimensionBridges

end Papers.arxiv_2208_04126
