module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Ingebretson, "The Hausdorff and
   packing measure of some digital expansions", arXiv:2204.04725,
   https://arxiv.org/abs/2204.04725, DOI: https://doi.org/10.4064/aa220124-25-11. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_04725.Basic
public import PaperLib.MeasureTheory.Geometric.HausdorffConvexDensity
public import PaperLib.MeasureTheory.Geometric.PackingDensity
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-!
# Self-Similar Hausdorff and Packing Density Relations

General Hausdorff and packing measure density identities for finite contracting similarity IFSs on
$[0, 1]$ satisfying the open set condition with open set $(0, 1)$, specialized to $C(n, l)$ and
$\mu$, following Section 2 of Daniel Ingebretson, *The Hausdorff and packing measure of some
digital expansions* (`arXiv:2204.04725`), verified under standard Lean axioms.

## Main declarations

* **General self-similar Hausdorff and packing formulas**: `hausdorffMeasure_attractor_le_one`,
  `hausdorffMeasure_attractor_pos`, `hausdorffMeasure_image_similarity`,
  `hausdorffMeasure_inter_eq_zero`, `naturalSelfSimilarMeasure_eq_inv_hausdorffMeasure_restrict`,
  `naturalSelfSimilarMeasure_image_wordMap`, `ae_frequently_mem_wordMap_image_Icc`,
  `ae_upperClosedIntervalDensity_eq_inv_hausdorffMeasure`,
  `ae_upperClosedIntervalDensity_eq_iSup_subinterval`,
  `hausdorffMeasure_attractor_eq_inv_maximalDensity`,
  `packingMeasure_attractor_eq_inv_minimalCenteredDensity`.
* **Specializations to $C(n, l)$ and $\mu$**: `hausdorffMeasure_digitCantorSet_pos`,
  `hausdorffMeasure_digitCantorSet_ne_top`, `digitMeasure_eq_inv_hausdorffMeasure_restrict`,
  `bddAbove_subinterval_digitDensity`, `maximalIntervalDensity_pos`,
  `hausdorffMeasure_digitCantorSet_eq_inv_maximalIntervalDensity`, `monotone_maxBasicDensity`,
  `maximalIntervalDensity_eq_iSup_maxBasicDensity`,
  `tendsto_maxBasicDensity_maximalIntervalDensity`, `minimalCenteredDensity_pos`,
  `packingMeasure_digitCantorSet_eq_inv_minimalCenteredDensity`, `dimH_digitCantorSet`,
  `packingDim_digitCantorSet`, `volume_digitCantorSet`.

## Source correspondence

* `main.tex` (`arXiv:2204.04725`): Intro (lines 68–69) and
  Section 2 , , , ,
  ,  (lines 98–215).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_04725

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

/-! ### Part A: General Contracting Similarity IFS on $[0, 1]$ -/

section GeneralSelfSimilar

variable {ι : Type*}

private lemma satisfiesOSC_of_disjoint_Ioo {r : ι → ℝ} {S : ι → ℝ → ℝ}
    (hsim : ∀ i, Dynamics.IsContractingSimilarity (r i) (S i))
    (hmap : ∀ i, Set.MapsTo (S i) (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1))
    (hdisj : Pairwise fun i j ↦ Disjoint (S i '' Set.Ioo (0 : ℝ) 1) (S j '' Set.Ioo (0 : ℝ) 1)) :
    Dynamics.SatisfiesOSC S := by
  refine ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo, Metric.isBounded_Ioo 0 1,
    nonempty_Ioo.mpr zero_lt_one, fun i ↦ ?_, hdisj⟩
  have hopen : IsOpen (S i '' Set.Ioo (0 : ℝ) 1) := by
    simpa [Dynamics.wordMap_singleton] using
      Dynamics.IsContractingSimilarity.isOpen_wordMap_image hsim [i] isOpen_Ioo
  have hsub : S i '' Set.Ioo (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 :=
    (Set.image_mono Set.Ioo_subset_Icc_self).trans (hmap i).image_subset
  simpa [interior_Icc] using interior_maximal hsub hopen

private lemma attractor_subset_Icc [Fintype ι] [Nonempty ι] {r : ι → ℝ} {S : ι → ℝ → ℝ}
    (hsim : ∀ i, Dynamics.IsContractingSimilarity (r i) (S i))
    (hmap : ∀ i, Set.MapsTo (S i) (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)) :
    ((Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ) ⊆
      Set.Icc (0 : ℝ) 1 := by
  rw [Dynamics.IsHyperbolicIFSWith.attractor_eq]
  exact Dynamics.attractor_subset_of_mapsTo
    (Dynamics.isHyperbolicIFS_of_isContractingSimilarity hsim)
    isClosed_Icc (nonempty_Icc.mpr zero_le_one) hmap

private lemma attractor_eq_iUnion [Fintype ι] [Nonempty ι] {r : ι → ℝ} {S : ι → ℝ → ℝ}
    (hsim : ∀ i, Dynamics.IsContractingSimilarity (r i) (S i)) :
    ((Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ) =
      ⋃ i : ι, S i ''
        ((Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ) :=
  (Dynamics.isCodingMap_simCodingMap hsim).attractor_eq_iUnion

private lemma attractor_subset_iUnion_wordsOfLength [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    {S : ι → ℝ → ℝ} (hsim : ∀ i, Dynamics.IsContractingSimilarity (r i) (S i)) (k : ℕ) :
    ((Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ) ⊆
      ⋃ w ∈ Dynamics.wordsOfLengthFinset ι k, Dynamics.wordMap S w ''
        ((Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ) := by
  intro x hx; rw [← Dynamics.range_simCodingMap_eq_attractor hsim] at hx; obtain ⟨ω, rfl⟩ := hx
  refine Set.mem_biUnion
    (Dynamics.mem_wordsOfLengthFinset_iff.mpr (Dynamics.length_seqRestrict ω k))
    ⟨Dynamics.simCodingMap S (Dynamics.seqShift^[k] ω),
      by rw [← Dynamics.range_simCodingMap_eq_attractor hsim]; exact ⟨_, rfl⟩, ?_⟩
  rw [← Dynamics.simCodingMap_seqAppendWord hsim, Dynamics.seqAppendWord_seqRestrict_seqShift]

private lemma sum_wordsOfLengthFinset_rpow [Fintype ι] {r : ι → ℝ} (hr0 : ∀ i, 0 ≤ r i)
    {s : ℝ} (hdim : ∑ i : ι, (r i) ^ s = 1) (k : ℕ) :
    ∑ w ∈ Dynamics.wordsOfLengthFinset ι k, (Dynamics.wordProd r w) ^ s = 1 := by
  simp_rw [Dynamics.wordProd_rpow hr0 s]
  rw [Dynamics.sum_wordsOfLengthFinset_wordProd, hdim, one_pow]

private lemma ediam_wordMap_image_Icc_le {r : ι → ℝ} {S : ι → ℝ → ℝ}
    (hsim : ∀ i, Dynamics.IsContractingSimilarity (r i) (S i)) (w : Dynamics.Word ι) :
    Metric.ediam (Dynamics.wordMap S w '' Set.Icc (0 : ℝ) 1) ≤
      ENNReal.ofReal (Dynamics.wordProd r w) := by
  refine Metric.ediam_le fun a ha b hb ↦ ?_
  obtain ⟨x, hx, rfl⟩ := ha; obtain ⟨y, hy, rfl⟩ := hb
  rw [edist_dist, Dynamics.IsContractingSimilarity.dist_wordMap hsim]
  have hxy : dist x y ≤ 1 := by
    rw [Real.dist_eq, abs_le]; exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hxy
    (Dynamics.wordProd_nonneg (fun i ↦ (hsim i).pos.le) w)).trans_eq (mul_one _))

private lemma exists_word_ball_subset [Fintype ι] [Nonempty ι] {r : ι → ℝ} {S : ι → ℝ → ℝ}
    (hsim : ∀ i, Dynamics.IsContractingSimilarity (r i) (S i))
    (hmap : ∀ i, Set.MapsTo (S i) (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)) {x₀ : ℝ}
    (hx₀ : x₀ ∈ ((Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ v : Dynamics.Word ι, Dynamics.wordMap S v '' Set.Icc (0 : ℝ) 1 ⊆ Metric.ball x₀ δ := by
  rw [← Dynamics.range_simCodingMap_eq_attractor hsim] at hx₀; obtain ⟨ω, rfl⟩ := hx₀
  let ρ : ℝ := Finset.univ.sup' Finset.univ_nonempty r
  have hρ0 : 0 ≤ ρ :=
    (hsim (Classical.arbitrary ι)).pos.le.trans (Finset.le_sup' r (Finset.mem_univ _))
  obtain ⟨m, hm⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0
    (Dynamics.sup_r_lt_one fun i ↦ (hsim i).lt_one)).eventually (gt_mem_nhds hδ)).exists
  let v : Dynamics.Word ι := Dynamics.seqRestrict ω m
  refine ⟨v, fun z hz ↦ ?_⟩
  have hx₀_v : Dynamics.simCodingMap S ω ∈ Dynamics.wordMap S v '' Set.Icc (0 : ℝ) 1 := by
    refine ⟨Dynamics.simCodingMap S (Dynamics.seqShift^[m] ω), attractor_subset_Icc hsim hmap
      (by rw [← Dynamics.range_simCodingMap_eq_attractor hsim]; exact ⟨_, rfl⟩), ?_⟩
    rw [← Dynamics.simCodingMap_seqAppendWord hsim, Dynamics.seqAppendWord_seqRestrict_seqShift]
  obtain ⟨t1, ht1, rfl⟩ := hz; obtain ⟨t2, ht2, h2⟩ := hx₀_v
  rw [Metric.mem_ball, ← h2, Dynamics.IsContractingSimilarity.dist_wordMap hsim]
  have h12 : dist t1 t2 ≤ 1 := by
    rw [Real.dist_eq, abs_le]; exact ⟨by linarith [ht1.1, ht2.2], by linarith [ht1.2, ht2.1]⟩
  calc Dynamics.wordProd r v * dist t1 t2
      ≤ Dynamics.wordProd r v * 1 :=
        mul_le_mul_of_nonneg_left h12 (Dynamics.wordProd_nonneg (fun i ↦ (hsim i).pos.le) v)
    _ = Dynamics.wordProd r v := mul_one _
    _ ≤ ρ ^ m := by
        simpa [v, Dynamics.length_seqRestrict] using
          Dynamics.wordProd_le_pow_sup (fun i ↦ (hsim i).pos.le) v
    _ < δ := hm

private lemma naturalSelfSimilarMeasure_attractor_eq_one [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    {S : ι → ℝ → ℝ} (hsim : ∀ i, Dynamics.IsContractingSimilarity (r i) (S i)) {s : ℝ}
    (hdim : ∑ i : ι, (r i) ^ s = 1) :
    Dynamics.naturalSelfSimilarMeasure S r s
      ((Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ) = 1 := by
  have _ := Dynamics.isProbabilityMeasure_naturalSelfSimilarMeasure hsim hdim
  have hK_cl : IsClosed
      ((Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ) :=
    (Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor.isCompact.isClosed
  have hsum := measure_add_measure_compl hK_cl.measurableSet
    (μ := Dynamics.naturalSelfSimilarMeasure S r s)
  rw [measure_univ, Dynamics.naturalSelfSimilarMeasure_attractor_compl hsim s, add_zero] at hsum
  exact hsum

/-- Upper bound $\mathcal{H}^s(K) \le 1$ for the attractor $K \subseteq [0, 1]$ of a contracting
similarity IFS at the similarity dimension $s > 0$. -/
theorem hausdorffMeasure_attractor_le_one [Fintype ι] [Nonempty ι] {r : ι → ℝ} {S : ι → ℝ → ℝ}
    (hsim : ∀ i, Dynamics.IsContractingSimilarity (r i) (S i))
    (hmap : ∀ i, Set.MapsTo (S i) (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1))
    {s : ℝ} (hs0 : 0 < s) (hdim : ∑ i : ι, (r i) ^ s = 1) :
    μH[s] ((Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ) ≤
      1 := by
  let K : Set ℝ := (Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor
  have hK_sub : K ⊆ Set.Icc (0 : ℝ) 1 := attractor_subset_Icc hsim hmap
  let ρ : ℝ := Finset.univ.sup' Finset.univ_nonempty r
  have hρ0 : 0 ≤ ρ :=
    (hsim (Classical.arbitrary ι)).pos.le.trans (Finset.le_sup' r (Finset.mem_univ _))
  have hρ1 : ρ < 1 := Dynamics.sup_r_lt_one fun i ↦ (hsim i).lt_one
  rw [Measure.hausdorffMeasure_apply]; refine iSup₂_le fun δ hδ ↦ ?_
  have hk_ex : ∃ k : ℕ, ENNReal.ofReal (ρ ^ k) ≤ δ := by
    by_cases htop : δ = ⊤
    · exact ⟨0, htop ▸ le_top⟩
    · obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).eventually
        (gt_mem_nhds (ENNReal.toReal_pos hδ.ne' htop))).exists
      exact ⟨k, (ENNReal.ofReal_le_ofReal hk.le).trans_eq (ENNReal.ofReal_toReal htop)⟩
  obtain ⟨k, hk⟩ := hk_ex; classical
  let W := Dynamics.wordsOfLengthFinset ι k; let e : Fin W.card ≃ W := W.equivFin.symm
  let t : ℕ → Set ℝ := fun n ↦
    if h : n < W.card then Dynamics.wordMap S (e ⟨n, h⟩).1 '' Set.Icc (0 : ℝ) 1 else ∅
  have hcov : K ⊆ ⋃ n : ℕ, t n := fun x hx ↦ by
    obtain ⟨w, hw, y, hyK, rfl⟩ :=
      Set.mem_iUnion₂.mp (attractor_subset_iUnion_wordsOfLength hsim k hx)
    refine Set.mem_iUnion.mpr ⟨(e.symm ⟨w, hw⟩).1, ?_⟩
    have heq : e ⟨(e.symm ⟨w, hw⟩).1, (e.symm ⟨w, hw⟩).2⟩ = ⟨w, hw⟩ := by simp
    simp only [t, (e.symm ⟨w, hw⟩).2, ↓reduceDIte, heq]; exact ⟨y, hK_sub hyK, rfl⟩
  have hdiam : ∀ n : ℕ, Metric.ediam (t n) ≤ δ := fun n ↦ by
    by_cases h : n < W.card
    · simp only [t, h, ↓reduceDIte]
      have hlen : (e ⟨n, h⟩).1.length = k := Dynamics.mem_wordsOfLengthFinset_iff.mp (e ⟨n, h⟩).2
      exact (ediam_wordMap_image_Icc_le hsim _).trans ((ENNReal.ofReal_le_ofReal
        (hlen ▸ Dynamics.wordProd_le_pow_sup (fun i ↦ (hsim i).pos.le) _)).trans hk)
    · simp [t, h]
  refine iInf₂_le_of_le t hcov (iInf_le_of_le hdiam ?_)
  have htsum : (∑' n : ℕ, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ s) =
      ∑ i : Fin W.card, ⨆ _ : (t i.1).Nonempty, Metric.ediam (t i.1) ^ s := by
    rw [tsum_eq_sum (s := Finset.range W.card) fun n hn ↦ by
      have hge : ¬ n < W.card := by simpa [Finset.mem_range] using hn
      simp [t, hge]]
    exact (Fin.sum_univ_eq_sum_range (fun n ↦ ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ s) _).symm
  rw [htsum]
  calc ∑ i : Fin W.card, ⨆ _ : (t i.1).Nonempty, Metric.ediam (t i.1) ^ s
      ≤ ∑ i : Fin W.card, ENNReal.ofReal ((Dynamics.wordProd r (e i).1) ^ s) :=
        Finset.sum_le_sum fun i _ ↦ iSup_le fun _ ↦ by
          simp only [t, i.2, ↓reduceDIte]
          exact (ENNReal.rpow_le_rpow (ediam_wordMap_image_Icc_le hsim _) hs0.le).trans_eq
            (ENNReal.ofReal_rpow_of_pos (Dynamics.wordProd_pos (fun j ↦ (hsim j).pos) _))
    _ = ∑ w ∈ W, ENNReal.ofReal ((Dynamics.wordProd r w) ^ s) := by
        rw [← Finset.sum_coe_sort W (fun w ↦ ENNReal.ofReal ((Dynamics.wordProd r w) ^ s))]
        exact Equiv.sum_comp e fun w : W ↦ ENNReal.ofReal ((Dynamics.wordProd r w.1) ^ s)
    _ = 1 := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun w _ ↦
          Real.rpow_nonneg (Dynamics.wordProd_nonneg (fun i ↦ (hsim i).pos.le) w) s,
          sum_wordsOfLengthFinset_rpow (fun i ↦ (hsim i).pos.le) hdim k, ENNReal.ofReal_one]

/-- Strict positivity $0 < \mathcal{H}^s(K)$ under disjoint basic-interval interiors. -/
theorem hausdorffMeasure_attractor_pos [Fintype ι] [Nonempty ι] {r : ι → ℝ} {S : ι → ℝ → ℝ}
    (hsim : ∀ i, Dynamics.IsContractingSimilarity (r i) (S i))
    (hmap : ∀ i, Set.MapsTo (S i) (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1))
    (hdisj : Pairwise fun i j ↦ Disjoint (S i '' Set.Ioo (0 : ℝ) 1) (S j '' Set.Ioo (0 : ℝ) 1))
    {s : ℝ} (hs0 : 0 < s) (hdim : ∑ i : ι, (r i) ^ s = 1) :
    0 < μH[s] ((Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
      Set ℝ) := by
  let K : Set ℝ := (Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor
  obtain ⟨A, _, hreg⟩ := Dynamics.isUpperAhlforsRegularWith_naturalSelfSimilarMeasure hsim hmap hs0
    hdim (satisfiesOSC_of_disjoint_Ioo hsim hmap hdisj)
  have hle : (1 : ℝ≥0∞) ≤ (A : ℝ≥0∞) * μH[s] K :=
    (naturalSelfSimilarMeasure_attractor_eq_one hsim hdim) ▸ hreg.measure_le_mul_hausdorffMeasure K
  refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
  rw [h0, mul_zero] at hle; exact not_le_of_gt zero_lt_one hle

/-- Exact Hausdorff measure scaling under a contracting similarity on $\mathbb{R}$:
$\mathcal{H}^s(f(A)) = \rho^s \mathcal{H}^s(A)$. -/
theorem hausdorffMeasure_image_similarity {ρ : ℝ} {f : ℝ → ℝ}
    (hf : Dynamics.IsContractingSimilarity ρ f) {s : ℝ} (hs : 0 ≤ s) (A : Set ℝ) :
    μH[s] (f '' A) = ENNReal.ofReal (ρ ^ s) * μH[s] A := by
  obtain ⟨ε, hε, haff⟩ := hf.eq_affine_real
  have hρ_pos : 0 < ρ := hf.pos
  have hε_abs : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
  have hε_sq : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hup : μH[s] (f '' A) ≤ ENNReal.ofReal (ρ ^ s) * μH[s] A := by
    have h1 := hf.lipschitzWith.hausdorffMeasure_image_le hs A
    have hcoe : (ρ.toNNReal : ℝ≥0∞) ^ s = ENNReal.ofReal (ρ ^ s) := by
      change ENNReal.ofReal ρ ^ s = ENNReal.ofReal (ρ ^ s)
      exact ENNReal.ofReal_rpow_of_pos hρ_pos
    rwa [hcoe] at h1
  let g : ℝ → ℝ := fun y ↦ ε * ρ⁻¹ * (y - f 0)
  have hgf : ∀ x : ℝ, g (f x) = x := fun x ↦ by
    simp only [g, haff x, add_sub_cancel_left]
    calc ε * ρ⁻¹ * (ε * ρ * x) = (ε * ε) * (ρ⁻¹ * ρ) * x := by ring
      _ = x := by rw [hε_sq, inv_mul_cancel₀ hρ_pos.ne', one_mul, one_mul]
  have hglip : LipschitzWith (ρ⁻¹).toNNReal g := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simp only [g, Real.dist_eq, show ε * ρ⁻¹ * (x - f 0) - ε * ρ⁻¹ * (y - f 0) =
      ε * ρ⁻¹ * (x - y) by ring, abs_mul, hε_abs, one_mul, abs_of_pos (inv_pos.mpr hρ_pos),
      Real.coe_toNNReal _ (inv_nonneg.mpr hρ_pos.le)]; rfl
  have hlow_raw : μH[s] A ≤ (ENNReal.ofReal (ρ ^ s))⁻¹ * μH[s] (f '' A) := by
    have hA_eq : A = g '' (f '' A) := by
      ext x; simp only [Set.mem_image, exists_exists_and_eq_and, hgf, exists_eq_right]
    conv_lhs => rw [hA_eq]
    have h1 := hglip.hausdorffMeasure_image_le hs (f '' A)
    have hcoe : ((ρ⁻¹).toNNReal : ℝ≥0∞) ^ s = (ENNReal.ofReal (ρ ^ s))⁻¹ := by
      change ENNReal.ofReal ρ⁻¹ ^ s = (ENNReal.ofReal (ρ ^ s))⁻¹
      rw [ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hρ_pos), Real.inv_rpow hρ_pos.le,
        ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hρ_pos s)]
    rwa [hcoe] at h1
  refine le_antisymm hup ((mul_le_mul_right hlow_raw _).trans_eq ?_)
  rw [← mul_assoc, ENNReal.mul_inv_cancel
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hρ_pos s)).ne' ENNReal.ofReal_ne_top, one_mul]

/-- Pairwise distinct attractor pieces have $\mathcal{H}^s$-null intersection. -/
theorem hausdorffMeasure_inter_eq_zero [Fintype ι] [Nonempty ι] {r : ι → ℝ} {S : ι → ℝ → ℝ}
    (hsim : ∀ i, Dynamics.IsContractingSimilarity (r i) (S i))
    (hmap : ∀ i, Set.MapsTo (S i) (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1))
    {s : ℝ} (hs0 : 0 < s) (hdim : ∑ i : ι, (r i) ^ s = 1) {i j : ι} (hij : i ≠ j) :
    μH[s] (S i ''
        ((Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ) ∩
      S j ''
        ((Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ)) =
      0 := by
  classical
  let K : Set ℝ := (Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor
  have hK_fin : μH[s] K ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (hausdorffMeasure_attractor_le_one hsim hmap hs0 hdim)
  have hK_comp : IsCompact K :=
    (Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor.isCompact
  have hK_eq : K = ⋃ k : ι, S k '' K := attractor_eq_iUnion hsim
  let R : Finset ι := (Finset.univ.erase i).erase j
  have hK_cov : K ⊆ (S i '' K ∪ S j '' K) ∪ ⋃ k ∈ R, S k '' K := fun x hx ↦ by
    rw [hK_eq] at hx; obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
    by_cases hki : k = i
    · exact Or.inl (Or.inl (hki ▸ hk))
    · by_cases hkj : k = j
      · exact Or.inl (Or.inr (hkj ▸ hk))
      · exact Or.inr (Set.mem_biUnion
          (Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩) hk)
  have hsum_all : μH[s] (S i '' K) + μH[s] (S j '' K) + ∑ k ∈ R, μH[s] (S k '' K) = μH[s] K := by
    have hjR : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    have hsplit : ∑ k : ι, μH[s] (S k '' K) =
        μH[s] (S i '' K) + μH[s] (S j '' K) + ∑ k ∈ R, μH[s] (S k '' K) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ hjR, add_assoc]
    rw [← hsplit]
    simp_rw [hausdorffMeasure_image_similarity (hsim _) hs0.le K, ← Finset.sum_mul,
      ← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ Real.rpow_nonneg (hsim k).pos.le s), hdim,
      ENNReal.ofReal_one, one_mul]
  have hineq : μH[s] K + μH[s] (S i '' K ∩ S j '' K) ≤ μH[s] K := calc
    μH[s] K + μH[s] (S i '' K ∩ S j '' K)
      ≤ (μH[s] (S i '' K ∪ S j '' K) + ∑ k ∈ R, μH[s] (S k '' K)) + μH[s] (S i '' K ∩ S j '' K) :=
        add_le_add_left ((measure_mono hK_cov).trans ((measure_union_le _ _).trans
          (add_le_add_right (measure_biUnion_finset_le R _) _))) _
    _ = (μH[s] (S i '' K ∪ S j '' K) + μH[s] (S i '' K ∩ S j '' K)) +
          ∑ k ∈ R, μH[s] (S k '' K) := by ring
    _ = μH[s] K := by
        rw [measure_union_add_inter (S i '' K)
          (hK_comp.image (hsim j).continuous).isClosed.measurableSet, hsum_all]
  have hle0 : μH[s] (S i '' K ∩ S j '' K) ≤ 0 :=
    (ENNReal.add_le_add_iff_left hK_fin).mp (by simpa using hineq)
  exact le_antisymm hle0 zero_le

private lemma measure_biUnion_finset_of_pairwise_inter_null {α β : Type*} [MeasurableSpace β]
    (m : Measure β) (F : Finset α) (E : α → Set β) (hmeas : ∀ i ∈ F, MeasurableSet (E i))
    (hnull : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → m (E i ∩ E j) = 0) :
    m (⋃ i ∈ F, E i) = ∑ i ∈ F, m (E i) := by
  classical
  induction F using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hinter : m (E a ∩ ⋃ i ∈ s, E i) = 0 := by
      rw [Set.inter_iUnion₂]
      refine le_antisymm ((measure_biUnion_finset_le s _).trans ?_) zero_le
      rw [Finset.sum_eq_zero fun i hi ↦ hnull a (Finset.mem_insert_self a s) i
        (Finset.mem_insert_of_mem hi) (fun h ↦ ha (h ▸ hi))]
    have hadd := measure_union_add_inter (μ := m) (E a)
      (s.measurableSet_biUnion fun i hi ↦ hmeas i (Finset.mem_insert_of_mem hi))
    rw [hinter, add_zero] at hadd
    rw [hadd, ih (fun i hi ↦ hmeas i (Finset.mem_insert_of_mem hi))
      (fun i hi j hj hij ↦
        hnull i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)]

/-- Normalized Hausdorff measure identity $\mu = \mathcal{H}^s(K)^{-1} \mathcal{H}^s|_K$. -/
theorem naturalSelfSimilarMeasure_eq_inv_hausdorffMeasure_restrict [Fintype ι] [Nonempty ι]
    {r : ι → ℝ} {S : ι → ℝ → ℝ} (hsim : ∀ i, Dynamics.IsContractingSimilarity (r i) (S i))
    (hmap : ∀ i, Set.MapsTo (S i) (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1))
    (hdisj : Pairwise fun i j ↦ Disjoint (S i '' Set.Ioo (0 : ℝ) 1) (S j '' Set.Ioo (0 : ℝ) 1))
    {s : ℝ} (hs0 : 0 < s) (hdim : ∑ i : ι, (r i) ^ s = 1) :
    Dynamics.naturalSelfSimilarMeasure S r s =
      (μH[s] ((Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ))⁻¹ •
        μH[s].restrict
          ((Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ) := by
  let K : Set ℝ := (Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor
  have hK_pos : 0 < μH[s] K := hausdorffMeasure_attractor_pos hsim hmap hdisj hs0 hdim
  have hK_fin : μH[s] K ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (hausdorffMeasure_attractor_le_one hsim hmap hs0 hdim)
  have hK_comp : IsCompact K :=
    (Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor.isCompact
  have hK_eq : K = ⋃ i : ι, S i '' K := attractor_eq_iUnion hsim
  let ν : Measure ℝ := (μH[s] K)⁻¹ • μH[s].restrict K
  have _ : IsProbabilityMeasure ν := ⟨by simp [ν, ENNReal.inv_mul_cancel hK_pos.ne' hK_fin]⟩
  symm; change ν = _
  refine Dynamics.eq_naturalSelfSimilarMeasure_of_eq_sum_map hsim hdim ?_
  ext B hB; rw [Dynamics.finset_sum_measure_apply]
  have hH_split : μH[s] (B ∩ K) = ∑ i : ι, μH[s] (B ∩ S i '' K) := by
    have hBK : B ∩ K = ⋃ i ∈ (Finset.univ : Finset ι), (B ∩ S i '' K) := by
      conv_lhs => rw [hK_eq]
      simp [Set.inter_iUnion]
    rw [hBK]
    exact measure_biUnion_finset_of_pairwise_inter_null μH[s] Finset.univ (fun i ↦ B ∩ S i '' K)
      (fun i _ ↦ hB.inter (hK_comp.image (hsim i).continuous).isClosed.measurableSet)
      (fun i _ j _ hij ↦ measure_mono_null (t := S i '' K ∩ S j '' K)
        (fun _ hx ↦ ⟨hx.1.2, hx.2.2⟩) (hausdorffMeasure_inter_eq_zero hsim hmap hs0 hdim hij))
  have hterm : ∀ i : ι, μH[s] (B ∩ S i '' K) =
      ENNReal.ofReal ((r i) ^ s) * μH[s] (S i ⁻¹' B ∩ K) := fun i ↦ by
    have heq : B ∩ S i '' K = S i '' (S i ⁻¹' B ∩ K) := by
      ext y; constructor
      · rintro ⟨hyB, x, hxK, rfl⟩; exact ⟨x, ⟨hyB, hxK⟩, rfl⟩
      · rintro ⟨x, ⟨hxB, hxK⟩, rfl⟩; exact ⟨hxB, x, hxK, rfl⟩
    rw [heq, hausdorffMeasure_image_similarity (hsim i) hs0.le]
  simp only [ν, smul_apply, smul_eq_mul, Measure.restrict_apply hB, hH_split, hterm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Measure.map_apply (hsim i).continuous.measurable hB, smul_apply, smul_eq_mul,
    Measure.restrict_apply ((hsim i).continuous.measurable hB)]; ring

private noncomputable def similarityHomeomorph {ρ : ℝ} {f : ℝ → ℝ}
    (hf : Dynamics.IsContractingSimilarity ρ f) : ℝ ≃ₜ ℝ := by
  classical
  let ε : ℝ := (hf.eq_affine_real).choose; have hε := (hf.eq_affine_real).choose_spec
  have hε_sq : ε * ε = 1 := by
    rcases hε.1 with h | h
    · change ε = 1 at h; rw [h, mul_one]
    · change ε = -1 at h; rw [h]; norm_num
  have haff : ∀ x : ℝ, f x = f 0 + ε * ρ * x := hε.2
  exact
    { toFun := f, invFun := fun y ↦ ε * ρ⁻¹ * (y - f 0)
      left_inv := fun x ↦ by
        dsimp only; rw [haff x, add_sub_cancel_left]
        calc ε * ρ⁻¹ * (ε * ρ * x) = (ε * ε) * (ρ⁻¹ * ρ) * x := by ring
          _ = x := by rw [hε_sq, inv_mul_cancel₀ hf.pos.ne', one_mul, one_mul]
      right_inv := fun y ↦ by
        dsimp only; rw [haff (ε * ρ⁻¹ * (y - f 0))]
        calc f 0 + ε * ρ * (ε * ρ⁻¹ * (y - f 0))
            = f 0 + (ε * ε) * (ρ * ρ⁻¹) * (y - f 0) := by ring
          _ = y := by rw [hε_sq, mul_inv_cancel₀ hf.pos.ne', one_mul, one_mul]; ring
      continuous_toFun := hf.continuous
      continuous_invFun := continuous_const.mul (continuous_id.sub continuous_const) }

private lemma naturalSelfSimilarMeasure_image_single [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    {S : ι → ℝ → ℝ} (hsim : ∀ i, Dynamics.IsContractingSimilarity (r i) (S i))
    (hmap : ∀ i, Set.MapsTo (S i) (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1))
    (hdisj : Pairwise fun i j ↦ Disjoint (S i '' Set.Ioo (0 : ℝ) 1) (S j '' Set.Ioo (0 : ℝ) 1))
    {s : ℝ} (hs0 : 0 < s) (hdim : ∑ i : ι, (r i) ^ s = 1) (i : ι) {A : Set ℝ}
    (hA : A ⊆ Set.Icc (0 : ℝ) 1) :
    Dynamics.naturalSelfSimilarMeasure S r s (S i '' A) =
      ENNReal.ofReal ((r i) ^ s) * Dynamics.naturalSelfSimilarMeasure S r s A := by
  let μ := Dynamics.naturalSelfSimilarMeasure S r s
  have _ := Dynamics.nullSingletonClass_naturalSelfSimilarMeasure hsim hmap hs0 hdim
    (satisfiesOSC_of_disjoint_Ioo hsim hmap hdisj)
  have heval : μ (S i '' A) =
      ∑ j : ι, ENNReal.ofReal ((r j) ^ s) * (μ.map (S j)) (S i '' A) := by
    change Dynamics.naturalSelfSimilarMeasure S r s (S i '' A) = _
    conv_lhs => rw [Dynamics.naturalSelfSimilarMeasure_eq_sum_map hsim hdim]
    rw [Dynamics.finset_sum_measure_apply]; simp only [smul_apply, smul_eq_mul]; rfl
  rw [heval]
  refine (Finset.sum_eq_single i (fun j _ hji ↦ ?_)
    (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans ?_
  · let e := similarityHomeomorph (hsim j)
    rw [show S j = e.toMeasurableEquiv from rfl, e.toMeasurableEquiv.measurableEmbedding.map_apply]
    have hsub : e.toMeasurableEquiv ⁻¹' (S i '' A) ⊆
        ({0, 1, e.symm (S i 0), e.symm (S i 1)} : Set ℝ) ∪ (Set.Icc (0 : ℝ) 1)ᶜ := fun y hy ↦ by
      by_cases hyIcc : y ∈ Set.Icc (0 : ℝ) 1
      · left
        by_cases hy0 : y = 0
        · exact Or.inl hy0
        · by_cases hy1 : y = 1
          · exact Or.inr (Or.inl hy1)
          · obtain ⟨x, hxA, hxy⟩ := hy; have hxIcc := hA hxA
            by_cases hx0 : x = 0
            · right; right; left; have : e y = S i 0 := by simpa [hx0] using hxy.symm
              simp [← this]
            · by_cases hx1 : x = 1
              · right; right; right; have : e y = S i 1 := by simpa [hx1] using hxy.symm
                simp [← this]
              · exact absurd (Set.disjoint_left.mp (hdisj hji)
                  ⟨y, ⟨lt_of_le_of_ne hyIcc.1 (Ne.symm hy0), lt_of_le_of_ne hyIcc.2 hy1⟩, rfl⟩
                  ⟨x, ⟨lt_of_le_of_ne hxIcc.1 (Ne.symm hx0), lt_of_le_of_ne hxIcc.2 hx1⟩, hxy⟩) id
      · exact Or.inr hyIcc
    have hnull : μ (({0, 1, e.symm (S i 0), e.symm (S i 1)} : Set ℝ) ∪
        (Set.Icc (0 : ℝ) 1)ᶜ) = 0 :=
      measure_union_null (measure_union_null (measure_singleton _)
        (measure_union_null (measure_singleton _)
          (measure_union_null (measure_singleton _) (measure_singleton _))))
        (Dynamics.naturalSelfSimilarMeasure_Icc_compl hsim hmap s)
    rw [measure_mono_null hsub hnull, mul_zero]
  · let e := similarityHomeomorph (hsim i)
    rw [show S i = e.toMeasurableEquiv from rfl, e.toMeasurableEquiv.measurableEmbedding.map_apply]
    change ENNReal.ofReal ((r i) ^ s) * μ (e ⁻¹' (e '' A)) = _; rw [e.preimage_image]

/-- Finite-word measure scaling $\mu(S_w(A)) = r_w^s \mu(A)$ for $A \subseteq [0, 1]$. -/
theorem naturalSelfSimilarMeasure_image_wordMap [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    {S : ι → ℝ → ℝ} (hsim : ∀ i, Dynamics.IsContractingSimilarity (r i) (S i))
    (hmap : ∀ i, Set.MapsTo (S i) (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1))
    (hdisj : Pairwise fun i j ↦ Disjoint (S i '' Set.Ioo (0 : ℝ) 1) (S j '' Set.Ioo (0 : ℝ) 1))
    {s : ℝ} (hs0 : 0 < s) (hdim : ∑ i : ι, (r i) ^ s = 1) (w : Dynamics.Word ι) {A : Set ℝ}
    (hA : A ⊆ Set.Icc (0 : ℝ) 1) :
    Dynamics.naturalSelfSimilarMeasure S r s (Dynamics.wordMap S w '' A) =
      ENNReal.ofReal ((Dynamics.wordProd r w) ^ s) *
        Dynamics.naturalSelfSimilarMeasure S r s A := by
  induction w with
  | nil => simp
  | cons i u ih =>
    have hu_sub : Dynamics.wordMap S u '' A ⊆ Set.Icc (0 : ℝ) 1 :=
      (Set.image_mono hA).trans
        (Dynamics.wordMap_image_subset_of_maps (fun j ↦ (hmap j).image_subset) u)
    rw [Dynamics.wordMap_cons, Set.image_comp,
      naturalSelfSimilarMeasure_image_single hsim hmap hdisj hs0 hdim i hu_sub, ih,
      Dynamics.wordProd_cons,
      Real.mul_rpow (hsim i).pos.le (Dynamics.wordProd_nonneg (fun j ↦ (hsim j).pos.le) u),
      ENNReal.ofReal_mul (Real.rpow_nonneg (hsim i).pos.le s), mul_assoc]

/-- Avoiding-subword recurrence lemma: for any finite word $v$, $\mu$-almost every $x$ lies in
$S_{w \cdot v}([0, 1])$ for arbitrarily long words $w$. -/
theorem ae_frequently_mem_wordMap_image_Icc [Fintype ι] [Nonempty ι] {r : ι → ℝ} {S : ι → ℝ → ℝ}
    (hsim : ∀ i, Dynamics.IsContractingSimilarity (r i) (S i))
    (hmap : ∀ i, Set.MapsTo (S i) (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1))
    (hdisj : Pairwise fun i j ↦ Disjoint (S i '' Set.Ioo (0 : ℝ) 1) (S j '' Set.Ioo (0 : ℝ) 1))
    {s : ℝ} (hs0 : 0 < s) (hdim : ∑ i : ι, (r i) ^ s = 1) (v : Dynamics.Word ι) :
    ∀ᵐ x ∂(Dynamics.naturalSelfSimilarMeasure S r s),
      ∀ M : ℕ, ∃ w : Dynamics.Word ι,
        M ≤ w.length ∧ x ∈ Dynamics.wordMap S (w ++ v) '' Set.Icc (0 : ℝ) 1 := by
  classical
  let K : Set ℝ := (Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor
  let μ := Dynamics.naturalSelfSimilarMeasure S r s
  have _ := Dynamics.isProbabilityMeasure_naturalSelfSimilarMeasure hsim hdim
  let Wv : Finset (Dynamics.Word ι) := (Dynamics.wordsOfLengthFinset ι v.length).erase v
  let F : ℕ → Set ℝ := Nat.rec (Set.Icc (0 : ℝ) 1)
    fun _ prev ↦ ⋃ u ∈ Wv, Dynamics.wordMap S u '' prev
  have hF_sub : ∀ j : ℕ, F j ⊆ Set.Icc (0 : ℝ) 1 := fun j ↦ by
    induction j with
    | zero => exact Set.Subset.rfl
    | succ j ih =>
      exact Set.iUnion₂_subset fun u _ ↦ (Set.image_mono ih).trans
        (Dynamics.wordMap_image_subset_of_maps (fun i ↦ (hmap i).image_subset) u)
  let q : ℝ := 1 - (Dynamics.wordProd r v) ^ s
  have hsum_Wv : ∑ u ∈ Wv, (Dynamics.wordProd r u) ^ s = q := by
    have hsum := sum_wordsOfLengthFinset_rpow (fun i ↦ (hsim i).pos.le) hdim v.length
    have hadd := Finset.add_sum_erase (Dynamics.wordsOfLengthFinset ι v.length)
      (fun u ↦ (Dynamics.wordProd r u) ^ s) (Dynamics.mem_wordsOfLengthFinset_iff.mpr rfl)
    linarith
  have hq0 : 0 ≤ q := hsum_Wv ▸ Finset.sum_nonneg fun u _ ↦
    Real.rpow_nonneg (Dynamics.wordProd_nonneg (fun i ↦ (hsim i).pos.le) u) s
  have hq1 : q < 1 := by
    linarith [Real.rpow_pos_of_pos (Dynamics.wordProd_pos (fun i ↦ (hsim i).pos) v) s]
  have hF_meas : ∀ j : ℕ, μ (F j) ≤ ENNReal.ofReal (q ^ j) := fun j ↦ by
    induction j with
    | zero => simpa [F] using (measure_mono (Set.subset_univ _)).trans_eq (measure_univ (μ := μ))
    | succ j ih =>
      calc μ (F (j + 1))
          ≤ ∑ u ∈ Wv, μ (Dynamics.wordMap S u '' F j) := measure_biUnion_finset_le Wv _
        _ = ∑ u ∈ Wv, ENNReal.ofReal ((Dynamics.wordProd r u) ^ s) * μ (F j) :=
            Finset.sum_congr rfl fun u _ ↦
              naturalSelfSimilarMeasure_image_wordMap hsim hmap hdisj hs0 hdim u (hF_sub j)
        _ = ENNReal.ofReal q * μ (F j) := by
            rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun u _ ↦
              Real.rpow_nonneg (Dynamics.wordProd_nonneg (fun i ↦ (hsim i).pos.le) u) s), hsum_Wv]
        _ ≤ ENNReal.ofReal (q ^ (j + 1)) := by
            rw [pow_succ', ENNReal.ofReal_mul hq0]; exact mul_le_mul_right ih _
  let N : Set ℝ := ⋂ j : ℕ, F j
  have hN_sub : N ⊆ Set.Icc (0 : ℝ) 1 := (Set.iInter_subset F 0).trans (hF_sub 0)
  have hN_null : μ N = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
    rw [zero_add]
    have htend : Tendsto (fun j : ℕ ↦ ENNReal.ofReal (q ^ j)) atTop (𝓝 0) := by
      have h := (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)
      rwa [ENNReal.ofReal_zero] at h
    obtain ⟨j, hj⟩ := (htend.eventually (gt_mem_nhds (ENNReal.coe_pos.mpr hε))).exists
    exact ((measure_mono (Set.iInter_subset F j)).trans (hF_meas j)).trans hj.le
  have hhit : ∀ j : ℕ, ∀ y ∈ K, y ∉ F j →
      ∃ t : Dynamics.Word ι, y ∈ Dynamics.wordMap S (t ++ v) '' Set.Icc (0 : ℝ) 1 := fun j ↦ by
    induction j with
    | zero => intro y hyK hyF; exact absurd (attractor_subset_Icc hsim hmap hyK) hyF
    | succ j ih =>
      intro y hyK hyF
      obtain ⟨u, hu, z, hzK, rfl⟩ :=
        Set.mem_iUnion₂.mp (attractor_subset_iUnion_wordsOfLength hsim v.length hyK)
      by_cases huv : u = v
      · exact ⟨[], by simpa [huv] using ⟨z, attractor_subset_Icc hsim hmap hzK, rfl⟩⟩
      · obtain ⟨t, ht⟩ := ih z hzK fun hz ↦
          hyF (Set.mem_biUnion (Finset.mem_erase.mpr ⟨huv, hu⟩) ⟨z, hz, rfl⟩)
        refine ⟨u ++ t, ?_⟩; rw [List.append_assoc, Dynamics.wordMap_append, Set.image_comp]
        exact Set.mem_image_of_mem _ ht
  let E : Set ℝ := Kᶜ ∪ ⋃ M : ℕ, ⋃ w ∈ Dynamics.wordsOfLengthFinset ι M, Dynamics.wordMap S w '' N
  have hE_null : μ E = 0 := by
    refine measure_union_null (Dynamics.naturalSelfSimilarMeasure_attractor_compl hsim s)
      (measure_iUnion_null fun M ↦ le_antisymm ((measure_biUnion_finset_le _ _).trans ?_) zero_le)
    rw [Finset.sum_eq_zero fun w _ ↦ by
      rw [naturalSelfSimilarMeasure_image_wordMap hsim hmap hdisj hs0 hdim w hN_sub, hN_null,
        mul_zero]]
  filter_upwards [compl_mem_ae_iff.mpr hE_null] with x hx M
  have hxK : x ∈ K := by by_contra hnot; exact hx (Or.inl hnot)
  obtain ⟨w₀, hw₀, y, hyK, rfl⟩ :=
    Set.mem_iUnion₂.mp (attractor_subset_iUnion_wordsOfLength hsim M hxK)
  have hyN : y ∉ N := fun hy ↦
    hx (Or.inr (Set.mem_iUnion.mpr ⟨M, Set.mem_biUnion hw₀ ⟨y, hy, rfl⟩⟩))
  obtain ⟨j, hj⟩ := by simpa [N] using hyN
  obtain ⟨t, ht⟩ := hhit j y hyK hj
  refine ⟨w₀ ++ t, by simp [Dynamics.mem_wordsOfLengthFinset_iff.mp hw₀], ?_⟩
  rw [List.append_assoc, Dynamics.wordMap_append, Set.image_comp]; exact Set.mem_image_of_mem _ ht

/-- Pointwise Hausdorff density identity:
$\mathcal{H}^s(K) D^{*s}(\mu, [0, 1], x) = 1$ for $\mu$-almost every $x$. -/
theorem ae_upperClosedIntervalDensity_eq_inv_hausdorffMeasure [Fintype ι] [Nonempty ι]
    {r : ι → ℝ} {S : ι → ℝ → ℝ} (hsim : ∀ i, Dynamics.IsContractingSimilarity (r i) (S i))
    (hmap : ∀ i, Set.MapsTo (S i) (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1))
    (hdisj : Pairwise fun i j ↦ Disjoint (S i '' Set.Ioo (0 : ℝ) 1) (S j '' Set.Ioo (0 : ℝ) 1))
    {s : ℝ} (hs0 : 0 < s) (hdim : ∑ i : ι, (r i) ^ s = 1) :
    ∀ᵐ x ∂(Dynamics.naturalSelfSimilarMeasure S r s),
      μH[s] ((Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ) *
        Measure.upperClosedIntervalDensity (Dynamics.naturalSelfSimilarMeasure S r s) s
          (Set.Icc (0 : ℝ) 1) x = 1 := by
  let K : Set ℝ := (Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor
  have hK_pos : 0 < μH[s] K := hausdorffMeasure_attractor_pos hsim hmap hdisj hs0 hdim
  have hK_fin : μH[s] K ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (hausdorffMeasure_attractor_le_one hsim hmap hs0 hdim)
  have hae := Measure.ae_upperClosedIntervalDensity_restrict_hausdorffMeasure_eq_one hs0.le
    zero_lt_one (attractor_subset_Icc hsim hmap) hK_fin
  rw [naturalSelfSimilarMeasure_eq_inv_hausdorffMeasure_restrict hsim hmap hdisj hs0 hdim]
  have hae_smul : ∀ᵐ x ∂((μH[s] K)⁻¹ • μH[s].restrict K),
      Measure.upperClosedIntervalDensity (μH[s].restrict K) s (Set.Icc (0 : ℝ) 1) x = 1 := by
    rw [ae_iff] at hae ⊢; rw [smul_apply, smul_eq_mul, hae, mul_zero]
  filter_upwards [hae_smul] with x hx
  rw [Measure.upperClosedIntervalDensity_smul _ (ENNReal.inv_ne_top.mpr hK_pos.ne'), hx, mul_one,
    ENNReal.mul_inv_cancel hK_pos.ne' hK_fin]

private lemma wordMap_image_Icc_eq {r : ι → ℝ} {S : ι → ℝ → ℝ}
    (hsim : ∀ i, Dynamics.IsContractingSimilarity (r i) (S i)) (w : Dynamics.Word ι) (a b : ℝ) :
    ∃ a' b' : ℝ,
      Dynamics.wordMap S w '' Set.Icc a b = Set.Icc a' b' ∧
      b' - a' = Dynamics.wordProd r w * (b - a) := by
  obtain ⟨ε, hε, haff⟩ := Dynamics.IsContractingSimilarity.wordMap_eq_affine_real hsim w
  have hw_pos : 0 < Dynamics.wordProd r w := Dynamics.wordProd_pos (fun i ↦ (hsim i).pos) w
  let c : ℝ := Dynamics.wordMap S w 0
  have haff' : ∀ x, Dynamics.wordMap S w x = c + ε * Dynamics.wordProd r w * x := haff
  rcases hε with rfl | rfl
  · refine ⟨c + Dynamics.wordProd r w * a, c + Dynamics.wordProd r w * b, ?_, by ring⟩
    ext y; constructor
    · rintro ⟨x, ⟨hxa, hxb⟩, rfl⟩; rw [haff' x, one_mul]; exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨hy1, hy2⟩
      refine ⟨(y - c) / Dynamics.wordProd r w,
        ⟨(le_div_iff₀ hw_pos).mpr (by linarith), (div_le_iff₀ hw_pos).mpr (by linarith)⟩, ?_⟩
      rw [haff', one_mul, mul_div_cancel₀ _ hw_pos.ne']; ring
  · refine ⟨c - Dynamics.wordProd r w * b, c - Dynamics.wordProd r w * a, ?_, by ring⟩
    ext y; constructor
    · rintro ⟨x, ⟨hxa, hxb⟩, rfl⟩; rw [haff' x]; exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨hy1, hy2⟩
      refine ⟨(c - y) / Dynamics.wordProd r w,
        ⟨(le_div_iff₀ hw_pos).mpr (by linarith), (div_le_iff₀ hw_pos).mpr (by linarith)⟩, ?_⟩
      rw [haff', neg_one_mul, neg_mul, mul_div_cancel₀ _ hw_pos.ne']; ring

/-- Almost-everywhere equality between the upper closed-interval density and the global maximal
subinterval density. -/
theorem ae_upperClosedIntervalDensity_eq_iSup_subinterval [Fintype ι] [Nonempty ι]
    {r : ι → ℝ} {S : ι → ℝ → ℝ} (hsim : ∀ i, Dynamics.IsContractingSimilarity (r i) (S i))
    (hmap : ∀ i, Set.MapsTo (S i) (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1))
    (hdisj : Pairwise fun i j ↦ Disjoint (S i '' Set.Ioo (0 : ℝ) 1) (S j '' Set.Ioo (0 : ℝ) 1))
    {s : ℝ} (hs0 : 0 < s) (hdim : ∑ i : ι, (r i) ^ s = 1) :
    ∀ᵐ x ∂(Dynamics.naturalSelfSimilarMeasure S r s),
      Measure.upperClosedIntervalDensity (Dynamics.naturalSelfSimilarMeasure S r s) s
          (Set.Icc (0 : ℝ) 1) x =
        ⨆ (a : ℝ) (b : ℝ) (_ : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 ∧ a < b),
          Dynamics.naturalSelfSimilarMeasure S r s (Set.Icc a b) /
            ENNReal.ofReal (b - a) ^ s := by
  let K : Set ℝ := (Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor
  let μ := Dynamics.naturalSelfSimilarMeasure S r s
  have _ := Dynamics.isProbabilityMeasure_naturalSelfSimilarMeasure hsim hdim
  have _ := Dynamics.nullSingletonClass_naturalSelfSimilarMeasure hsim hmap hs0 hdim
    (satisfiesOSC_of_disjoint_Ioo hsim hmap hdisj)
  let D : ℝ≥0∞ := ⨆ (a : ℝ) (b : ℝ) (_ : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 ∧ a < b),
    μ (Set.Icc a b) / ENNReal.ofReal (b - a) ^ s
  have hle_D : ∀ x : ℝ, Measure.upperClosedIntervalDensity μ s (Set.Icc (0 : ℝ) 1) x ≤ D := by
    intro x; rw [Measure.upperClosedIntervalDensity_eq_iInf]
    refine iInf₂_le_of_le (1 : ℝ) zero_lt_one (iSup_le fun a ↦ iSup_le fun b ↦ iSup_le fun h ↦ ?_)
    exact le_iSup_of_le a (le_iSup_of_le b (le_iSup_of_le ⟨h.1, h.2.2.1⟩ le_rfl))
  have hsingle : ∀ a b : ℝ, Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 → a < b →
      ∀ᵐ x ∂μ, μ (Set.Icc a b) / ENNReal.ofReal (b - a) ^ s ≤
        Measure.upperClosedIntervalDensity μ s (Set.Icc (0 : ℝ) 1) x := by
    intro a b hI hab
    by_cases h0 : μ (Set.Icc a b) = 0
    · exact Filter.Eventually.of_forall fun x ↦ by simp [h0]
    · have hIoo_pos : 0 < μ (Set.Ioo a b ∩ K) := by
        refine pos_iff_ne_zero.mpr fun hnull ↦ h0 (le_antisymm ?_ zero_le)
        have hcov : Set.Icc a b ⊆ (Set.Ioo a b ∩ K) ∪ ({a, b} ∪ Kᶜ) := fun y hy ↦ by
          by_cases hya : y = a
          · exact Or.inr (Or.inl (Or.inl hya))
          · by_cases hyb : y = b
            · exact Or.inr (Or.inl (Or.inr hyb))
            · by_cases hyK : y ∈ K
              · exact Or.inl ⟨⟨lt_of_le_of_ne hy.1 (Ne.symm hya), lt_of_le_of_ne hy.2 hyb⟩, hyK⟩
              · exact Or.inr (Or.inr hyK)
        exact (measure_mono hcov).trans_eq (measure_union_null hnull (measure_union_null
          (measure_union_null (measure_singleton a) (measure_singleton b))
          (Dynamics.naturalSelfSimilarMeasure_attractor_compl hsim s)))
      obtain ⟨y, hyIoo, hyK⟩ := nonempty_of_measure_ne_zero hIoo_pos.ne'
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_Ioo y hyIoo
      obtain ⟨v, hv_ball⟩ := exists_word_ball_subset hsim hmap hyK hε
      have hv_sub : Dynamics.wordMap S v '' Set.Icc (0 : ℝ) 1 ⊆ Set.Icc a b :=
        hv_ball.trans (hball.trans Set.Ioo_subset_Icc_self)
      let ρ : ℝ := Finset.univ.sup' Finset.univ_nonempty r
      have hρ0 : 0 ≤ ρ :=
        (hsim (Classical.arbitrary ι)).pos.le.trans (Finset.le_sup' r (Finset.mem_univ _))
      have hρ1 : ρ < 1 := Dynamics.sup_r_lt_one fun i ↦ (hsim i).lt_one
      filter_upwards [ae_frequently_mem_wordMap_image_Icc hsim hmap hdisj hs0 hdim v] with x hx
      rw [Measure.upperClosedIntervalDensity_eq_iInf]
      refine le_iInf₂ fun rad hrad ↦ ?_
      have hba_pos : 0 < b - a := sub_pos.mpr hab
      obtain ⟨M, hM⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).eventually
        (gt_mem_nhds (div_pos hrad hba_pos))).exists
      obtain ⟨w, hwM, hxw⟩ := hx M
      have hxw_ab : x ∈ Dynamics.wordMap S w '' Set.Icc a b := by
        rw [Dynamics.wordMap_append, Set.image_comp] at hxw; exact Set.image_mono hv_sub hxw
      obtain ⟨a', b', himg, hlen⟩ := wordMap_image_Icc_eq hsim w a b
      have hsub' : Set.Icc a' b' ⊆ Set.Icc (0 : ℝ) 1 := by
        rw [← himg]
        exact (Set.image_mono hI).trans
          (Dynamics.wordMap_image_subset_of_maps (fun i ↦ (hmap i).image_subset) w)
      have hw_pos : 0 < Dynamics.wordProd r w := Dynamics.wordProd_pos (fun i ↦ (hsim i).pos) w
      have hle_rad : b' - a' ≤ rad := by
        rw [hlen]
        have hpw : Dynamics.wordProd r w ≤ ρ ^ M :=
          (Dynamics.wordProd_le_pow_sup (fun i ↦ (hsim i).pos.le) w).trans
            (pow_le_pow_of_le_one hρ0 hρ1.le hwM)
        exact (mul_le_mul_of_nonneg_right hpw hba_pos.le).trans ((le_div_iff₀ hba_pos).mp hM.le)
      refine le_iSup_of_le a' (le_iSup_of_le b'
        (le_iSup_of_le ⟨hsub', himg ▸ hxw_ab, sub_pos.mp (hlen.symm ▸ mul_pos hw_pos hba_pos),
          hle_rad⟩ ?_))
      rw [← himg, naturalSelfSimilarMeasure_image_wordMap hsim hmap hdisj hs0 hdim w hI, hlen,
        ENNReal.ofReal_mul hw_pos.le, ENNReal.mul_rpow_of_nonneg _ _ hs0.le,
        ENNReal.ofReal_rpow_of_pos hw_pos, ENNReal.mul_div_mul_left _ _
          (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hw_pos s)).ne' ENNReal.ofReal_ne_top]
  let S_val : Set ℝ≥0∞ :=
    {z | ∃ a b : ℝ, (Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 ∧ a < b) ∧
      z = μ (Set.Icc a b) / ENNReal.ofReal (b - a) ^ s}
  have hS_ne : S_val.Nonempty := ⟨_, 0, 1, ⟨Set.Subset.rfl, zero_lt_one⟩, rfl⟩
  have hD_sSup : D = sSup S_val := le_antisymm
    (iSup_le fun a ↦ iSup_le fun b ↦ iSup_le fun h ↦ le_sSup ⟨a, b, h, rfl⟩)
    (sSup_le fun _ ⟨a, b, h, hEq⟩ ↦
      hEq ▸ le_iSup_of_le a (le_iSup_of_le b (le_iSup_of_le h le_rfl)))
  obtain ⟨u, _, hu_tend, hu_mem⟩ := exists_seq_tendsto_sSup hS_ne ⟨⊤, fun _ _ ↦ le_top⟩
  choose a b hab hu_eq using hu_mem
  have hae_all : ∀ᵐ x ∂μ, ∀ k : ℕ, u k ≤ Measure.upperClosedIntervalDensity μ s (Set.Icc 0 1) x :=
    ae_all_iff.mpr fun k ↦ by rw [hu_eq k]; exact hsingle (a k) (b k) (hab k).1 (hab k).2
  filter_upwards [hae_all] with x hx
  have hD_le : D ≤ Measure.upperClosedIntervalDensity μ s (Set.Icc 0 1) x := by
    rw [hD_sSup]; exact le_of_tendsto hu_tend (Filter.Eventually.of_forall hx)
  exact le_antisymm (hle_D x) hD_le

/-- Hausdorff measure reciprocal-density formula: $\mathcal{H}^s(K) = d_{\max}^{-1}$. -/
theorem hausdorffMeasure_attractor_eq_inv_maximalDensity [Fintype ι] [Nonempty ι]
    {r : ι → ℝ} {S : ι → ℝ → ℝ} (hsim : ∀ i, Dynamics.IsContractingSimilarity (r i) (S i))
    (hmap : ∀ i, Set.MapsTo (S i) (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1))
    (hdisj : Pairwise fun i j ↦ Disjoint (S i '' Set.Ioo (0 : ℝ) 1) (S j '' Set.Ioo (0 : ℝ) 1))
    {s : ℝ} (hs0 : 0 < s) (hdim : ∑ i : ι, (r i) ^ s = 1) :
    μH[s] ((Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ) =
      (⨆ (a : ℝ) (b : ℝ) (_ : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 ∧ a < b),
        Dynamics.naturalSelfSimilarMeasure S r s (Set.Icc a b) /
          ENNReal.ofReal (b - a) ^ s)⁻¹ := by
  let K : Set ℝ := (Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor
  let μ := Dynamics.naturalSelfSimilarMeasure S r s
  have _ := Dynamics.isProbabilityMeasure_naturalSelfSimilarMeasure hsim hdim
  have hK_pos : 0 < μH[s] K := hausdorffMeasure_attractor_pos hsim hmap hdisj hs0 hdim
  let D : ℝ≥0∞ := ⨆ (a : ℝ) (b : ℝ) (_ : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 ∧ a < b),
    μ (Set.Icc a b) / ENNReal.ofReal (b - a) ^ s
  have hmul : μH[s] K * D = 1 := by
    have hae : ∀ᵐ x ∂μ, μH[s] K * D = 1 := by
      filter_upwards
        [ae_upperClosedIntervalDensity_eq_inv_hausdorffMeasure hsim hmap hdisj hs0 hdim,
         ae_upperClosedIntervalDensity_eq_iSup_subinterval hsim hmap hdisj hs0 hdim] with x h1 h2
      rwa [h2] at h1
    exact hae.exists.choose_spec
  have hD0 : D ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hmul; exact zero_ne_one hmul
  have hDtop : D ≠ ⊤ := fun htop ↦ by
    rw [htop, ENNReal.mul_top hK_pos.ne'] at hmul; exact ENNReal.top_ne_one hmul
  calc μH[s] K = μH[s] K * (D * D⁻¹) := by rw [ENNReal.mul_inv_cancel hD0 hDtop, mul_one]
    _ = (μH[s] K * D) * D⁻¹ := by rw [mul_assoc]
    _ = D⁻¹ := by rw [hmul, one_mul]

private lemma minimalCenteredDensity_ennreal_pos [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    {S : ι → ℝ → ℝ} (hsim : ∀ i, Dynamics.IsContractingSimilarity (r i) (S i))
    (hmap : ∀ i, Set.MapsTo (S i) (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1))
    {s : ℝ} (hs0 : 0 < s) (hdim : ∑ i : ι, (r i) ^ s = 1) :
    0 < ⨅ (a : ℝ) (b : ℝ) (_ : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 ∧ a < b ∧
          (a + b) / 2 ∈ ((Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
            Set ℝ)),
        Dynamics.naturalSelfSimilarMeasure S r s (Set.Icc a b) / ENNReal.ofReal (b - a) ^ s := by
  let μ := Dynamics.naturalSelfSimilarMeasure S r s
  have _ := Dynamics.isProbabilityMeasure_naturalSelfSimilarMeasure hsim hdim
  obtain ⟨c, hc_pos, hlow⟩ :=
    Dynamics.exists_lower_ahlfors_bound_of_naturalSelfSimilarMeasure hsim hmap hs0 hdim
  refine (ENNReal.ofReal_pos.mpr (div_pos hc_pos (Real.rpow_pos_of_pos two_pos s))).trans_le ?_
  refine le_iInf fun a ↦ le_iInf fun b ↦ le_iInf fun ⟨hI, hab, hmid⟩ ↦ ?_
  let r₀ : ℝ := (b - a) / 2; have hr₀_pos : 0 < r₀ := half_pos (sub_pos.mpr hab)
  have ha0 : 0 ≤ a := (hI (Set.left_mem_Icc.mpr hab.le)).1
  have hb1 : b ≤ 1 := (hI (Set.right_mem_Icc.mpr hab.le)).2
  have hball_sub : Metric.ball ((a + b) / 2) r₀ ⊆ Set.Icc a b := fun x hx ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
    exact ⟨by dsimp [r₀] at hx; linarith, by dsimp [r₀] at hx; linarith⟩
  have hμ_ge : c * r₀ ^ s ≤ μ.real (Set.Icc a b) :=
    (hlow ((a + b) / 2) hmid r₀ ⟨hr₀_pos, by dsimp [r₀]; linarith⟩).trans
      (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hball_sub))
  have hdiv_le : c / (2 : ℝ) ^ s ≤ μ.real (Set.Icc a b) / (b - a) ^ s := by
    rw [show b - a = 2 * r₀ by dsimp [r₀]; ring, Real.mul_rpow two_pos.le hr₀_pos.le,
      div_le_div_iff₀ (Real.rpow_pos_of_pos two_pos s)
        (mul_pos (Real.rpow_pos_of_pos two_pos s) (Real.rpow_pos_of_pos hr₀_pos s))]
    nlinarith [Real.rpow_pos_of_pos two_pos s]
  calc ENNReal.ofReal (c / (2 : ℝ) ^ s)
      ≤ ENNReal.ofReal (μ.real (Set.Icc a b) / (b - a) ^ s) := ENNReal.ofReal_le_ofReal hdiv_le
    _ = μ (Set.Icc a b) / ENNReal.ofReal (b - a) ^ s := by
        rw [ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hab) s),
          Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top μ _),
          ENNReal.ofReal_rpow_of_pos (sub_pos.mpr hab)]

/-- Packing measure reciprocal minimal-centered-density formula:
$\mathcal{P}^s(K) = d_{\mathrm{mc}}^{-1}$. -/
theorem packingMeasure_attractor_eq_inv_minimalCenteredDensity [Fintype ι] [Nonempty ι]
    {r : ι → ℝ} {S : ι → ℝ → ℝ} (hsim : ∀ i, Dynamics.IsContractingSimilarity (r i) (S i))
    (hmap : ∀ i, Set.MapsTo (S i) (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1))
    (hdisj : Pairwise fun i j ↦ Disjoint (S i '' Set.Ioo (0 : ℝ) 1) (S j '' Set.Ioo (0 : ℝ) 1))
    {s : ℝ} (hs0 : 0 < s) (hdim : ∑ i : ι, (r i) ^ s = 1) :
    packingMeasure s
        ((Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ) =
      (⨅ (a : ℝ) (b : ℝ) (_ : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 ∧ a < b ∧
            (a + b) / 2 ∈
              ((Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ)),
        Dynamics.naturalSelfSimilarMeasure S r s (Set.Icc a b) / ENNReal.ofReal (b - a) ^ s)⁻¹ := by
  let K : Set ℝ := (Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor
  let μ := Dynamics.naturalSelfSimilarMeasure S r s
  have _ := Dynamics.isProbabilityMeasure_naturalSelfSimilarMeasure hsim hdim
  have _ := Dynamics.nullSingletonClass_naturalSelfSimilarMeasure hsim hmap hs0 hdim
    (satisfiesOSC_of_disjoint_Ioo hsim hmap hdisj)
  let d_mc : ℝ≥0∞ := ⨅ (a : ℝ) (b : ℝ) (_ : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 ∧ a < b ∧
      (a + b) / 2 ∈ K), μ (Set.Icc a b) / ENNReal.ofReal (b - a) ^ s
  have hdmc_pos : 0 < d_mc := minimalCenteredDensity_ennreal_pos hsim hmap hs0 hdim
  have hsub01 : K ⊆ (K \ ({0, 1} : Set ℝ)) ∪ ({0, 1} : Set ℝ) := fun x hx ↦
    if h : x ∈ ({0, 1} : Set ℝ) then Or.inr h else Or.inl ⟨hx, h⟩
  have hK_Ioo_ne : (K \ ({0, 1} : Set ℝ)).Nonempty := by
    have hμK : μ K = 1 := naturalSelfSimilarMeasure_attractor_eq_one hsim hdim
    have h01 : μ ({0, 1} : Set ℝ) = 0 :=
      measure_union_null (measure_singleton 0) (measure_singleton 1)
    have hle := (measure_mono (μ := μ) hsub01).trans (measure_union_le _ _)
    rw [hμK, h01, add_zero] at hle
    exact nonempty_of_measure_ne_zero (ne_zero_of_lt (zero_lt_one.trans_le hle))
  obtain ⟨x_in, hx_inK, hx_in01⟩ := hK_Ioo_ne
  have hx_inIcc := attractor_subset_Icc hsim hmap hx_inK
  let δ_in := min x_in (1 - x_in)
  have hδ_in : 0 < δ_in := lt_min (lt_of_le_of_ne hx_inIcc.1 fun h ↦ hx_in01 (Or.inl h.symm))
    (sub_pos.mpr (lt_of_le_of_ne hx_inIcc.2 fun h ↦ hx_in01 (Or.inr h)))
  have hsub_in : Set.Icc (x_in - δ_in) (x_in + δ_in) ⊆ Set.Icc (0 : ℝ) 1 :=
    Set.Icc_subset_Icc (by linarith [min_le_left x_in (1 - x_in)])
      (by linarith [min_le_right x_in (1 - x_in)])
  have hmid_in : (x_in - δ_in + (x_in + δ_in)) / 2 ∈ K := by
    rw [show (x_in - δ_in + (x_in + δ_in)) / 2 = x_in by ring]; exact hx_inK
  have hdmc_top : d_mc ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.div_ne_top (measure_ne_top μ _)
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by linarith)) ENNReal.ofReal_ne_top).ne')
    (iInf_le_of_le (x_in - δ_in) (iInf_le_of_le (x_in + δ_in)
      (iInf_le_of_le ⟨hsub_in, by linarith, hmid_in⟩ le_rfl)))
  have hupper : d_mc * packingMeasure s K ≤ 1 := by
    have hP_eq : packingMeasure s K = packingMeasure s (K \ ({0, 1} : Set ℝ)) := by
      refine le_antisymm ?_ (measure_mono Set.sdiff_subset)
      have h01 : packingMeasure s ({0, 1} : Set ℝ) = 0 :=
        measure_union_null (packingMeasure_singleton hs0 (0 : ℝ))
          (packingMeasure_singleton hs0 (1 : ℝ))
      calc packingMeasure s K
          ≤ packingMeasure s (K \ ({0, 1} : Set ℝ)) + packingMeasure s ({0, 1} : Set ℝ) :=
            (measure_mono hsub01).trans (measure_union_le _ _)
        _ = packingMeasure s (K \ ({0, 1} : Set ℝ)) := by rw [h01, add_zero]
    rw [hP_eq]
    refine (Measure.mul_packingMeasure_le_measure μ fun x hx ↦ ?_).trans
      ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
    have hxIcc := attractor_subset_Icc hsim hmap hx.1
    filter_upwards [Ioo_mem_nhdsGT (lt_min
      (lt_of_le_of_ne hxIcc.1 fun h ↦ hx.2 (Or.inl h.symm))
      (sub_pos.mpr (lt_of_le_of_ne hxIcc.2 fun h ↦ hx.2 (Or.inr h))))] with rad ⟨hrad0, hradδ⟩
    have hsub : Set.Icc (x - rad) (x + rad) ⊆ Set.Icc (0 : ℝ) 1 :=
      Set.Icc_subset_Icc (by linarith [min_le_left x (1 - x)])
        (by linarith [min_le_right x (1 - x)])
    have hdmc_le : d_mc ≤ μ (Set.Icc (x - rad) (x + rad)) /
        ENNReal.ofReal ((x + rad) - (x - rad)) ^ s :=
      iInf_le_of_le (x - rad) (iInf_le_of_le (x + rad) (iInf_le_of_le
        ⟨hsub, by linarith, by rw [show (x - rad + (x + rad)) / 2 = x by ring]; exact hx.1⟩ le_rfl))
    rw [show (x + rad) - (x - rad) = 2 * rad by ring, ← Real.closedBall_eq_Icc] at hdmc_le
    exact (ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by linarith)) ENNReal.ofReal_ne_top).ne')
      (Or.inl (ENNReal.rpow_ne_top_of_nonneg hs0.le ENNReal.ofReal_ne_top))).mp hdmc_le
  have hP_top : packingMeasure s K ≠ ⊤ := fun htop ↦
    not_le_of_gt ENNReal.one_lt_top ((ENNReal.mul_top hdmc_pos.ne') ▸ htop ▸ hupper)
  have hlower : 1 ≤ d_mc * packingMeasure s K := by
    have hsingle : ∀ a b : ℝ, Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 → a < b → (a + b) / 2 ∈ K →
        1 ≤ (μ (Set.Icc a b) / ENNReal.ofReal (b - a) ^ s) * packingMeasure s K := by
      intro a b hI hab hmid
      let x₀ : ℝ := (a + b) / 2; let r₀ : ℝ := (b - a) / 2
      have hr₀ : 0 < r₀ := half_pos (sub_pos.mpr hab)
      have hba_eq : b - a = 2 * r₀ := by dsimp [r₀]; ring
      have hIcc_ball : Metric.closedBall x₀ r₀ = Set.Icc a b := by
        rw [Real.closedBall_eq_Icc]; congr 1 <;> dsimp [x₀, r₀] <;> ring
      have hδ_bound : ∀ δ : ℝ, 0 < δ → δ < r₀ →
          1 ≤ (μ (Set.Icc a b) / ENNReal.ofReal (b - a) ^ s) *
            ENNReal.ofReal ((r₀ / (r₀ - δ)) ^ s) * packingMeasure s K := by
        intro δ hδ hδr; classical
        obtain ⟨v, hv_ball⟩ := exists_word_ball_subset hsim hmap hmid hδ
        let ρ : ℝ := Finset.univ.sup' Finset.univ_nonempty r
        have hρ0 : 0 ≤ ρ :=
          (hsim (Classical.arbitrary ι)).pos.le.trans (Finset.le_sup' r (Finset.mem_univ _))
        have hρ1 : ρ < 1 := Dynamics.sup_r_lt_one fun i ↦ (hsim i).lt_one
        let A : Set ℝ := {x ∈ K | ∀ M : ℕ, ∃ w : Dynamics.Word ι,
          M ≤ w.length ∧ x ∈ Dynamics.wordMap S (w ++ v) '' Set.Icc (0 : ℝ) 1}
        have hμA : μ A = 1 := by
          have hA_compl : μ Aᶜ = 0 := by
            have hsub_c : Aᶜ ⊆ Kᶜ ∪ {x : ℝ | ¬ ∀ M : ℕ, ∃ w : Dynamics.Word ι,
                M ≤ w.length ∧ x ∈ Dynamics.wordMap S (w ++ v) '' Set.Icc (0 : ℝ) 1} := by
              intro x hx; simp only [A, Set.mem_compl_iff, Set.mem_sep_iff, not_and] at hx
              exact if hxK : x ∈ K then Or.inr (hx hxK) else Or.inl hxK
            exact measure_mono_null hsub_c (measure_union_null
              (Dynamics.naturalSelfSimilarMeasure_attractor_compl hsim s)
              (ae_iff.mp (ae_frequently_mem_wordMap_image_Icc hsim hmap hdisj hs0 hdim v)))
          have hle := (measure_mono (μ := μ) (by rw [Set.union_compl_self])).trans
            (measure_union_le A Aᶜ)
          rw [measure_univ, hA_compl, add_zero] at hle
          exact le_antisymm ((measure_mono (Set.subset_univ _)).trans_eq measure_univ) hle
        let c : ℝ≥0∞ := (μ (Set.Icc a b) / ENNReal.ofReal (b - a) ^ s) *
          ENNReal.ofReal ((r₀ / (r₀ - δ)) ^ s)
        have hc_top : c ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.div_ne_top (measure_ne_top μ _)
          (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab))
            ENNReal.ofReal_ne_top).ne') ENNReal.ofReal_ne_top
        have hfreq : ∀ x ∈ A, ∃ᶠ rad in 𝓝[>] (0 : ℝ),
            μ (Metric.closedBall x rad) ≤ c * ENNReal.ofReal (2 * rad) ^ s := by
          intro x hx; rw [Filter.frequently_iff]; intro U hU
          obtain ⟨ε, hε, hεU⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hU
          have hrd_pos : 0 < r₀ - δ := sub_pos.mpr hδr
          obtain ⟨M, hM⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).eventually
            (gt_mem_nhds (div_pos hε hrd_pos))).exists
          obtain ⟨w, hwM, hxw⟩ := hx.2 M
          rw [Dynamics.wordMap_append, Set.image_comp] at hxw; obtain ⟨y, hy_v, rfl⟩ := hxw
          have hy_ball : dist y x₀ < δ := Metric.mem_ball.mp (hv_ball hy_v)
          have hw_pos : 0 < Dynamics.wordProd r w :=
            Dynamics.wordProd_pos (fun i ↦ (hsim i).pos) w
          let rad : ℝ := Dynamics.wordProd r w * (r₀ - δ)
          have hrad_pos : 0 < rad := mul_pos hw_pos hrd_pos
          have hrad_lt : rad < ε :=
            (mul_le_mul_of_nonneg_right
              ((Dynamics.wordProd_le_pow_sup (fun i ↦ (hsim i).pos.le) w).trans
                (pow_le_pow_of_le_one hρ0 hρ1.le hwM)) hrd_pos.le).trans_lt
              ((lt_div_iff₀ hrd_pos).mp hM)
          refine ⟨rad, hεU ⟨hrad_pos, hrad_lt⟩, ?_⟩
          have hball_sub : Metric.closedBall (Dynamics.wordMap S w y) rad ⊆
              Dynamics.wordMap S w '' Set.Icc a b := fun z hz ↦ by
            obtain ⟨t, rfl⟩ := Dynamics.IsContractingSimilarity.surjective_wordMap hsim w z
            refine ⟨t, ?_, rfl⟩; rw [← hIcc_ball, Metric.mem_closedBall]
            rw [Metric.mem_closedBall, Dynamics.IsContractingSimilarity.dist_wordMap hsim] at hz
            exact (dist_triangle t y x₀).trans (by linarith [le_of_mul_le_mul_left hz hw_pos])
          have hrhs_eq : c * ENNReal.ofReal (2 * rad) ^ s =
              ENNReal.ofReal ((Dynamics.wordProd r w) ^ s) * μ (Set.Icc a b) := by
            have hmul_real : (2 * rad) ^ s =
                (Dynamics.wordProd r w) ^ s * (b - a) ^ s * ((r₀ - δ) / r₀) ^ s := by
              rw [← Real.mul_rpow hw_pos.le (sub_pos.mpr hab).le,
                ← Real.mul_rpow (mul_nonneg hw_pos.le (sub_pos.mpr hab).le)
                  (div_nonneg hrd_pos.le hr₀.le)]
              congr 1; dsimp [rad]; rw [hba_eq]; field_simp [hr₀.ne']
            have hprod_inv : ENNReal.ofReal ((r₀ / (r₀ - δ)) ^ s) *
                ENNReal.ofReal (((r₀ - δ) / r₀) ^ s) = 1 := by
              rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg hr₀.le hrd_pos.le) s),
                ← Real.mul_rpow (div_nonneg hr₀.le hrd_pos.le) (div_nonneg hrd_pos.le hr₀.le),
                show (r₀ / (r₀ - δ)) * ((r₀ - δ) / r₀) = 1 by field_simp [hr₀.ne', hrd_pos.ne'],
                Real.one_rpow, ENNReal.ofReal_one]
            rw [ENNReal.ofReal_rpow_of_pos (mul_pos two_pos hrad_pos), hmul_real,
              ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hw_pos.le s)
                (Real.rpow_nonneg (sub_pos.mpr hab).le s)),
              ENNReal.ofReal_mul (Real.rpow_nonneg hw_pos.le s),
              ← ENNReal.ofReal_rpow_of_pos (sub_pos.mpr hab)]
            dsimp [c]
            calc μ (Set.Icc a b) / ENNReal.ofReal (b - a) ^ s *
                    ENNReal.ofReal ((r₀ / (r₀ - δ)) ^ s) *
                    (ENNReal.ofReal ((Dynamics.wordProd r w) ^ s) * ENNReal.ofReal (b - a) ^ s *
                      ENNReal.ofReal (((r₀ - δ) / r₀) ^ s))
                = ENNReal.ofReal ((Dynamics.wordProd r w) ^ s) *
                    (μ (Set.Icc a b) / ENNReal.ofReal (b - a) ^ s * ENNReal.ofReal (b - a) ^ s) *
                    (ENNReal.ofReal ((r₀ / (r₀ - δ)) ^ s) *
                      ENNReal.ofReal (((r₀ - δ) / r₀) ^ s)) := by ring
              _ = ENNReal.ofReal ((Dynamics.wordProd r w) ^ s) * μ (Set.Icc a b) := by
                    rw [ENNReal.div_mul_cancel
                      (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab))
                        ENNReal.ofReal_ne_top).ne'
                      (ENNReal.rpow_ne_top_of_nonneg hs0.le ENNReal.ofReal_ne_top),
                      hprod_inv, mul_one]
          calc μ (Metric.closedBall (Dynamics.wordMap S w y) rad)
              ≤ μ (Dynamics.wordMap S w '' Set.Icc a b) := measure_mono hball_sub
            _ = c * ENNReal.ofReal (2 * rad) ^ s :=
                (naturalSelfSimilarMeasure_image_wordMap hsim hmap hdisj hs0 hdim w hI).trans
                  hrhs_eq.symm
        calc (1 : ℝ≥0∞) = μ A := hμA.symm
          _ ≤ c * packingMeasure s A := Measure.measure_le_mul_packingMeasure μ hc_top hfreq
          _ ≤ c * packingMeasure s K :=
              mul_le_mul_right (measure_mono (fun _ (hx : _ ∈ A) ↦ hx.1)) c
      have htend_fac : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal ((r₀ / (r₀ - δ)) ^ s))
          (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        have hsub : Tendsto (fun δ : ℝ ↦ r₀ - δ) (𝓝[>] (0 : ℝ)) (𝓝 r₀) := by
          simpa using (tendsto_const_nhds (x := r₀)).sub
            (continuousWithinAt_id (s := Set.Ioi (0 : ℝ)) (x := (0 : ℝ)))
        have hdiv : Tendsto (fun δ : ℝ ↦ r₀ / (r₀ - δ)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
          have h := (tendsto_const_nhds (x := r₀)).div hsub hr₀.ne'
          rwa [div_self hr₀.ne'] at h
        have h1 : Tendsto (fun δ : ℝ ↦ (r₀ / (r₀ - δ)) ^ s) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
          have h := (Real.continuousAt_rpow_const 1 s (Or.inl one_ne_zero)).tendsto.comp hdiv
          rwa [Real.one_rpow] at h
        have h2 := (ENNReal.continuous_ofReal.tendsto 1).comp h1
        rwa [ENNReal.ofReal_one] at h2
      have hq_top : μ (Set.Icc a b) / ENNReal.ofReal (b - a) ^ s ≠ ⊤ :=
        ENNReal.div_ne_top (measure_ne_top μ _)
          (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)) ENNReal.ofReal_ne_top).ne'
      have htend_all : Tendsto (fun δ : ℝ ↦
          (μ (Set.Icc a b) / ENNReal.ofReal (b - a) ^ s) *
            ENNReal.ofReal ((r₀ / (r₀ - δ)) ^ s) * packingMeasure s K)
          (𝓝[>] (0 : ℝ))
          (𝓝 ((μ (Set.Icc a b) / ENNReal.ofReal (b - a) ^ s) * packingMeasure s K)) := by
        have hmul1 := ENNReal.Tendsto.const_mul htend_fac (Or.inr hq_top)
        rw [mul_one] at hmul1; exact ENNReal.Tendsto.mul_const hmul1 (Or.inr hP_top)
      exact ge_of_tendsto htend_all
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT hr₀) fun δ hδ ↦ hδ_bound δ hδ.1 hδ.2)
    have hP_pos : packingMeasure s K ≠ 0 := fun h0 ↦ by
      have h1 := hsingle (x_in - δ_in) (x_in + δ_in) hsub_in (by linarith) hmid_in
      rw [h0, mul_zero] at h1; exact not_le_of_gt zero_lt_one h1
    dsimp only [d_mc]; simp_rw [ENNReal.iInf_mul_of_ne hP_pos hP_top]
    exact le_iInf fun a ↦ le_iInf fun b ↦ le_iInf fun ⟨hI, hab, hmid⟩ ↦ hsingle a b hI hab hmid
  have hprod : d_mc * packingMeasure s K = 1 := le_antisymm hupper hlower
  calc packingMeasure s K
      = (d_mc⁻¹ * d_mc) * packingMeasure s K := by
          rw [ENNReal.inv_mul_cancel hdmc_pos.ne' hdmc_top, one_mul]
    _ = d_mc⁻¹ := by rw [mul_assoc, hprod, mul_one]

end GeneralSelfSimilar

/-! ### Part B: Specializations to $C(n, l)$ and `digitMeasure n l` -/

section DigitCantorSpecialization

private lemma pairwise_disjoint_digitIFS_Ioo {n l : ℕ} (hl : n ≤ l) :
    Pairwise fun i j : Fin n ↦
      Disjoint (digitIFS n l i '' Set.Ioo (0 : ℝ) 1) (digitIFS n l j '' Set.Ioo (0 : ℝ) 1) := by
  intro i j hij; rw [Set.disjoint_left]; rintro y ⟨x, hx, hxy1⟩ ⟨z, hz, hxy2⟩
  have hl_pos : (0 : ℝ) < l :=
    by exact_mod_cast lt_of_lt_of_le (Nat.succ_pos _) (Nat.le_trans i.isLt hl)
  have hxy := hxy1.trans hxy2.symm
  rw [digitIFS_apply, digitIFS_apply, div_eq_div_iff hl_pos.ne' hl_pos.ne'] at hxy
  have hsum : x + i = z + j := mul_right_cancel₀ hl_pos.ne' hxy
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · linarith [hx.2, hz.1, show (i : ℝ) + 1 ≤ j by exact_mod_cast Nat.succ_le_of_lt hlt]
  · linarith [hx.1, hz.2, show (j : ℝ) + 1 ≤ i by exact_mod_cast Nat.succ_le_of_lt hgt]

/-- Positivity $0 < \mathcal{H}^{s(n, l)}(C(n, l))$ for $2 \le n < l$. -/
theorem hausdorffMeasure_digitCantorSet_pos {n l : ℕ} (hn : 2 ≤ n) (hl : n < l) :
    0 < μH[digitDim n l] (digitCantorSet n l) := by
  have hn0 : 0 < n := by omega
  have hl1 : 1 < l := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩; have : NeZero n := ⟨hn0.ne'⟩
  rw [digitCantorSet_eq_attractor hl1 hl.le]
  exact hausdorffMeasure_attractor_pos (isContractingSimilarity_digitIFS hl1)
    (mapsTo_digitIFS_Icc hl.le) (pairwise_disjoint_digitIFS_Ioo hl.le)
    (digitDim_pos hn hl1) (sum_rpow_digitDim_eq_one hn0 hl1)

/-- Finiteness $\mathcal{H}^{s(n, l)}(C(n, l)) \ne \infty$ for $2 \le n < l$. -/
theorem hausdorffMeasure_digitCantorSet_ne_top {n l : ℕ} (hn : 2 ≤ n) (hl : n < l) :
    μH[digitDim n l] (digitCantorSet n l) ≠ ⊤ := by
  have hn0 : 0 < n := by omega
  have hl1 : 1 < l := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩; have : NeZero n := ⟨hn0.ne'⟩
  rw [digitCantorSet_eq_attractor hl1 hl.le]
  exact ne_top_of_le_ne_top ENNReal.one_ne_top
    (hausdorffMeasure_attractor_le_one (isContractingSimilarity_digitIFS hl1)
      (mapsTo_digitIFS_Icc hl.le) (digitDim_pos hn hl1) (sum_rpow_digitDim_eq_one hn0 hl1))

/-- Exact identity $\mu = \mathcal{H}^{s(n, l)}(C(n, l))^{-1} \mathcal{H}^{s(n, l)}|_{C(n, l)}$. -/
theorem digitMeasure_eq_inv_hausdorffMeasure_restrict {n l : ℕ} (hn : 2 ≤ n) (hl : n < l) :
    digitMeasure n l =
      (μH[digitDim n l] (digitCantorSet n l))⁻¹ •
        μH[digitDim n l].restrict (digitCantorSet n l) := by
  have hn0 : 0 < n := by omega
  have hl1 : 1 < l := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩; have : NeZero n := ⟨hn0.ne'⟩
  rw [digitMeasure_def, digitCantorSet_eq_attractor hl1 hl.le]
  exact naturalSelfSimilarMeasure_eq_inv_hausdorffMeasure_restrict
    (isContractingSimilarity_digitIFS hl1) (mapsTo_digitIFS_Icc hl.le)
    (pairwise_disjoint_digitIFS_Ioo hl.le) (digitDim_pos hn hl1)
    (sum_rpow_digitDim_eq_one hn0 hl1)

private lemma digitDensity_Icc_eq_toReal {n l : ℕ} (hn : 2 ≤ n) (hl : n < l)
    {a b : ℝ} (hab : a < b) :
    ENNReal.ofReal (digitDensity n l (Set.Icc a b)) =
      digitMeasure n l (Set.Icc a b) / ENNReal.ofReal (b - a) ^ digitDim n l := by
  have _ := isProbabilityMeasure_digitMeasure (n := n) (l := l) (by omega) (by omega)
  rw [digitDensity_def, Real.diam_Icc hab.le,
    ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hab) _),
    ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_rpow_of_pos (sub_pos.mpr hab)]

private lemma hausdorffMeasure_digitCantorSet_eq_inv_iSup {n l : ℕ} (hn : 2 ≤ n) (hl : n < l) :
    μH[digitDim n l] (digitCantorSet n l) =
      (⨆ (a : ℝ) (b : ℝ) (_ : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 ∧ a < b),
        digitMeasure n l (Set.Icc a b) / ENNReal.ofReal (b - a) ^ digitDim n l)⁻¹ := by
  have hn0 : 0 < n := by omega
  have hl1 : 1 < l := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩; have : NeZero n := ⟨hn0.ne'⟩
  have h := hausdorffMeasure_attractor_eq_inv_maximalDensity
    (isContractingSimilarity_digitIFS (n := n) hl1) (mapsTo_digitIFS_Icc hl.le)
    (pairwise_disjoint_digitIFS_Ioo hl.le) (digitDim_pos hn hl1)
    (sum_rpow_digitDim_eq_one hn0 hl1)
  rwa [← digitCantorSet_eq_attractor hl1 hl.le, ← digitMeasure_def] at h

/-- Upper boundedness of closed-subinterval densities `{d(U) : IsSubintervalIcc U}`. -/
theorem bddAbove_subinterval_digitDensity {n l : ℕ} (hn : 2 ≤ n) (hl : n < l) :
    BddAbove (digitDensity n l '' {U : Set ℝ | IsSubintervalIcc U}) := by
  let D : ℝ≥0∞ := ⨆ (a : ℝ) (b : ℝ) (_ : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 ∧ a < b),
    digitMeasure n l (Set.Icc a b) / ENNReal.ofReal (b - a) ^ digitDim n l
  have hH_D : μH[digitDim n l] (digitCantorSet n l) = D⁻¹ :=
    hausdorffMeasure_digitCantorSet_eq_inv_iSup hn hl
  have hD_top : D ≠ ⊤ := fun htop ↦
    (hausdorffMeasure_digitCantorSet_pos hn hl).ne' (by rw [hH_D, htop, ENNReal.inv_top])
  refine ⟨D.toReal, ?_⟩; rintro _ ⟨U, hU, rfl⟩
  obtain ⟨a, b, ha, hab, hb, rfl⟩ := isSubintervalIcc_iff.mp hU
  have hto := ENNReal.toReal_mono hD_top ((digitDensity_Icc_eq_toReal hn hl hab).trans_le
    (le_iSup_of_le a (le_iSup_of_le b (le_iSup_of_le ⟨Set.Icc_subset_Icc ha hb, hab⟩ le_rfl))))
  rwa [ENNReal.toReal_ofReal (digitDensity_nonneg n l _)] at hto

/-- Positivity $0 < d_{\max}$ of the maximal subinterval density for $2 \le n < l$. -/
theorem maximalIntervalDensity_pos {n l : ℕ} (hn : 2 ≤ n) (hl : n < l) :
    0 < maximalIntervalDensity n l := by
  have hn0 : 0 < n := by omega
  have hl1 : 1 < l := by omega
  have _ := isProbabilityMeasure_digitMeasure hn0 hl1
  have hμ1 : digitMeasure n l (Set.Icc (0 : ℝ) 1) = 1 := by
    have hsum := measure_add_measure_compl (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
      (μ := digitMeasure n l)
    rw [measure_univ, digitMeasure_Icc_zero_one_compl hn0 hl1 hl.le, add_zero] at hsum; exact hsum
  have hd1 : digitDensity n l (Set.Icc (0 : ℝ) 1) = 1 := by
    rw [digitDensity_def, hμ1, ENNReal.toReal_one, Real.diam_Icc zero_le_one, sub_zero,
      Real.one_rpow, div_one]
  rw [maximalIntervalDensity_def]
  linarith [le_csSup (bddAbove_subinterval_digitDensity hn hl)
    ⟨Set.Icc (0 : ℝ) 1, isSubintervalIcc_zero_one, hd1⟩]

/-- Hausdorff measure formula $\mathcal{H}^{s(n, l)}(C(n, l)) = d_{\max}^{-1}$ for $2 \le n < l$. -/
theorem hausdorffMeasure_digitCantorSet_eq_inv_maximalIntervalDensity {n l : ℕ} (hn : 2 ≤ n)
    (hl : n < l) :
    μH[digitDim n l] (digitCantorSet n l) = ENNReal.ofReal (maximalIntervalDensity n l)⁻¹ := by
  let D : ℝ≥0∞ := ⨆ (a : ℝ) (b : ℝ) (_ : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 ∧ a < b),
    digitMeasure n l (Set.Icc a b) / ENNReal.ofReal (b - a) ^ digitDim n l
  have hH_D : μH[digitDim n l] (digitCantorSet n l) = D⁻¹ :=
    hausdorffMeasure_digitCantorSet_eq_inv_iSup hn hl
  have hD_top : D ≠ ⊤ := fun htop ↦
    (hausdorffMeasure_digitCantorSet_pos hn hl).ne' (by rw [hH_D, htop, ENNReal.inv_top])
  have hD_eq : D = ENNReal.ofReal (maximalIntervalDensity n l) := by
    refine le_antisymm ?_ ?_
    · refine iSup_le fun a ↦ iSup_le fun b ↦ iSup_le fun ⟨hI, hab⟩ ↦ ?_
      rw [← digitDensity_Icc_eq_toReal hn hl hab]; refine ENNReal.ofReal_le_ofReal ?_
      rw [maximalIntervalDensity_def]
      exact le_csSup (bddAbove_subinterval_digitDensity hn hl) ⟨Set.Icc a b,
        isSubintervalIcc_iff.mpr ⟨a, b, (hI (Set.left_mem_Icc.mpr hab.le)).1, hab,
          (hI (Set.right_mem_Icc.mpr hab.le)).2, rfl⟩, rfl⟩
    · rw [← ENNReal.ofReal_toReal hD_top]; refine ENNReal.ofReal_le_ofReal ?_
      rw [maximalIntervalDensity_def]
      refine csSup_le
        ⟨digitDensity n l (Set.Icc 0 1), ⟨Set.Icc 0 1, isSubintervalIcc_zero_one, rfl⟩⟩ ?_
      rintro _ ⟨U, hU, rfl⟩; obtain ⟨a, b, ha, hab, hb, rfl⟩ := isSubintervalIcc_iff.mp hU
      have hto := ENNReal.toReal_mono hD_top ((digitDensity_Icc_eq_toReal hn hl hab).trans_le
        (le_iSup_of_le a (le_iSup_of_le b (le_iSup_of_le ⟨Set.Icc_subset_Icc ha hb, hab⟩ le_rfl))))
      rwa [ENNReal.toReal_ofReal (digitDensity_nonneg n l _)] at hto
  rw [hH_D, hD_eq, ENNReal.ofReal_inv_of_pos (maximalIntervalDensity_pos hn hl)]

/-- Monotonicity of $k \mapsto \max \{ d(U) : U \in \mathfrak{B}_k \}$ by the blow-up principle. -/
theorem monotone_maxBasicDensity {n l : ℕ} (hn : 2 ≤ n) (hl : n < l) :
    Monotone (maxBasicDensity n l) := by
  have hn0 : 0 < n := by omega
  have hl1 : 1 < l := by omega
  refine monotone_nat_of_le_succ fun k ↦ ?_
  obtain ⟨U, hU, hU_eq⟩ := (isGreatest_maxBasicDensity (l := l) hn0 k).1
  obtain ⟨S, hSne, hSsub, rfl⟩ := mem_basicUnionSet_iff.mp hU
  let i₀ : Fin n := ⟨0, hn0⟩
  have hU_sub : basicUnion n l S ⊆ Set.Icc (0 : ℝ) 1 := by
    rw [basicUnion_def]; exact Set.iUnion₂_subset fun w _ ↦ basicInterval_subset_Icc hl.le w
  have himg_eq : digitIFS n l i₀ '' basicUnion n l S =
      basicUnion n l (S.image (List.cons i₀)) := by
    ext x; simp only [Set.mem_image, mem_basicUnion_iff, Finset.mem_image]
    exact ⟨fun ⟨y, ⟨w, hw, hyw⟩, h⟩ ↦ ⟨i₀ :: w, ⟨w, hw, rfl⟩,
      by rw [basicInterval_cons]; exact ⟨y, hyw, h⟩⟩,
      fun ⟨_, ⟨w, hw, rfl⟩, hxu⟩ ↦ by
        rw [basicInterval_cons] at hxu; obtain ⟨y, hyw, rfl⟩ := hxu; exact ⟨y, ⟨w, hw, hyw⟩, rfl⟩⟩
  have himg_mem : digitIFS n l i₀ '' basicUnion n l S ∈ basicUnionSet n l (k + 1) := by
    rw [himg_eq, mem_basicUnionSet_iff]
    refine ⟨S.image (List.cons i₀), hSne.image _, fun u hu ↦ ?_, rfl⟩
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
    exact Dynamics.mem_wordsOfLengthFinset_iff.mpr
      (by simp [Dynamics.mem_wordsOfLengthFinset_iff.mp (hSsub hw)])
  rw [← hU_eq, ← digitDensity_image_digitIFS hn0 hl1 hl.le i₀ hU_sub]
  exact (isGreatest_maxBasicDensity (l := l) hn0 (k + 1)).2 ⟨_, himg_mem, rfl⟩

private lemma maxBasicDensity_le_maximalIntervalDensity {n l : ℕ} (hn : 2 ≤ n) (hl : n < l)
    (k : ℕ) : maxBasicDensity n l k ≤ maximalIntervalDensity n l := by
  have hn0 : 0 < n := by omega
  have hl1 : 1 < l := by omega
  have _ := isProbabilityMeasure_digitMeasure hn0 hl1
  obtain ⟨U, hU, hU_eq⟩ := (isGreatest_maxBasicDensity (l := l) hn0 k).1
  obtain ⟨S, hSne, _, rfl⟩ := mem_basicUnionSet_iff.mp hU
  have hcomp : IsCompact (basicUnion n l S) := by
    rw [basicUnion_def]
    exact S.isCompact_biUnion fun w _ ↦ by rw [basicInterval_eq_Icc]; exact isCompact_Icc
  obtain ⟨w₀, hw₀⟩ := hSne
  have hne : (basicUnion n l S).Nonempty := ⟨digitWordVal l w₀, mem_basicUnion_iff.mpr ⟨w₀, hw₀, by
    rw [basicInterval_eq_Icc]
    exact Set.left_mem_Icc.mpr (by linarith [show (0 : ℝ) ≤ (l : ℝ)⁻¹ ^ w₀.length by positivity])⟩⟩
  have hsub : basicUnion n l S ⊆ Set.Icc (0 : ℝ) 1 := by
    rw [basicUnion_def]; exact Set.iUnion₂_subset fun w _ ↦ basicInterval_subset_Icc hl.le w
  let a := sInf (basicUnion n l S); let b := sSup (basicUnion n l S)
  have ha_mem : a ∈ basicUnion n l S := hcomp.sInf_mem hne
  have hb_mem : b ∈ basicUnion n l S := hcomp.sSup_mem hne
  have hU_Icc : basicUnion n l S ⊆ Set.Icc a b :=
    fun x hx ↦ ⟨csInf_le hcomp.bddBelow hx, le_csSup hcomp.bddAbove hx⟩
  have hdiam_eq : Metric.diam (basicUnion n l S) = b - a := by
    have hab : a ≤ b := csInf_le hcomp.bddBelow hb_mem
    refine le_antisymm
      ((Metric.diam_mono hU_Icc (Metric.isBounded_Icc a b)).trans_eq (Real.diam_Icc hab)) ?_
    calc b - a = dist a b := by
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
      _ ≤ Metric.diam (basicUnion n l S) :=
          Metric.dist_le_diam_of_mem hcomp.isBounded ha_mem hb_mem
  have hdiam_pos : 0 < Metric.diam (basicUnion n l S) :=
    (diam_basicInterval n l w₀ ▸ (by positivity : (0 : ℝ) < (l : ℝ)⁻¹ ^ w₀.length)).trans_le
      (Metric.diam_mono (fun x hx ↦ mem_basicUnion_iff.mpr ⟨w₀, hw₀, hx⟩) hcomp.isBounded)
  have hab : a < b := sub_pos.mp (hdiam_eq ▸ hdiam_pos)
  rw [← hU_eq]
  calc digitDensity n l (basicUnion n l S)
      ≤ digitDensity n l (Set.Icc a b) := by
        rw [digitDensity_def, digitDensity_def, hdiam_eq, Real.diam_Icc hab.le]
        exact div_le_div_of_nonneg_right
          (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hU_Icc))
          (Real.rpow_nonneg (sub_nonneg.mpr hab.le) _)
    _ ≤ maximalIntervalDensity n l := by
        rw [maximalIntervalDensity_def]
        exact le_csSup (bddAbove_subinterval_digitDensity hn hl) ⟨Set.Icc a b,
          isSubintervalIcc_iff.mpr ⟨a, b, (hsub ha_mem).1, hab, (hsub hb_mem).2, rfl⟩, rfl⟩

/-- Marion's theorem for $C(n, l)$:
$d_{\max} = \sup_{k \ge 1} \max \{d(U) : U \in \mathfrak{B}_k\}$. -/
theorem maximalIntervalDensity_eq_iSup_maxBasicDensity {n l : ℕ} (hn : 2 ≤ n) (hl : n < l) :
    maximalIntervalDensity n l = ⨆ k : ℕ, maxBasicDensity n l (k + 1) := by
  have hn0 : 0 < n := by omega
  have hl1 : 1 < l := by omega
  have _ := isProbabilityMeasure_digitMeasure hn0 hl1
  have hbdd_sup : BddAbove (Set.range fun k : ℕ ↦ maxBasicDensity n l (k + 1)) :=
    ⟨maximalIntervalDensity n l, by
      rintro _ ⟨k, rfl⟩; exact maxBasicDensity_le_maximalIntervalDensity hn hl (k + 1)⟩
  refine le_antisymm ?_ (ciSup_le fun k ↦ maxBasicDensity_le_maximalIntervalDensity hn hl (k + 1))
  rw [maximalIntervalDensity_def]
  refine csSup_le
    ⟨digitDensity n l (Set.Icc 0 1), ⟨Set.Icc 0 1, isSubintervalIcc_zero_one, rfl⟩⟩ ?_
  rintro _ ⟨U, hU, rfl⟩; obtain ⟨a, b, ha, hab, hb, rfl⟩ := isSubintervalIcc_iff.mp hU
  let M : ℝ := ⨆ k : ℕ, maxBasicDensity n l (k + 1)
  by_cases h0 : digitMeasure n l (Set.Icc a b) = 0
  · rw [digitDensity_def, h0, ENNReal.toReal_zero, zero_div]
    obtain ⟨V, _, hV⟩ := (isGreatest_maxBasicDensity (l := l) hn0 1).1
    exact (hV ▸ digitDensity_nonneg n l V).trans (le_ciSup hbdd_sup 0)
  · have hstep : ∀ k : ℕ,
        (digitMeasure n l (Set.Icc a b)).toReal /
          ((b - a) + 2 * (l : ℝ)⁻¹ ^ (k + 1)) ^ digitDim n l ≤ M := fun k ↦ by
      classical
      let S : Finset (Dynamics.Word (Fin n)) :=
        (Dynamics.wordsOfLengthFinset (Fin n) (k + 1)).filter fun w ↦
          (basicInterval n l w ∩ Set.Icc a b).Nonempty
      have hcov : Set.Icc a b ∩ digitCantorSet n l ⊆ basicUnion n l S := by
        rintro x ⟨hxab, hxC⟩
        obtain ⟨w, hwlen, hxw⟩ :=
          mem_levelUnion_iff.mp (digitCantorSet_subset_levelUnion hl1 hl.le (k + 1) hxC)
        exact mem_basicUnion_iff.mpr ⟨w, Finset.mem_filter.mpr
          ⟨Dynamics.mem_wordsOfLengthFinset_iff.mpr hwlen, ⟨x, hxw, hxab⟩⟩, hxw⟩
      have hμ_le : digitMeasure n l (Set.Icc a b) ≤ digitMeasure n l (basicUnion n l S) := by
        have hsub' : Set.Icc a b ⊆ basicUnion n l S ∪ (digitCantorSet n l)ᶜ := fun x hx ↦
          if hxC : x ∈ digitCantorSet n l then Or.inl (hcov ⟨hx, hxC⟩) else Or.inr hxC
        exact ((measure_mono hsub').trans (measure_union_le _ _)).trans_eq
          (by rw [digitMeasure_digitCantorSet_compl hn0 hl1 hl.le, add_zero])
      have hSne : S.Nonempty := by
        by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hbu : basicUnion n l S = ∅ := by simp [basicUnion_def, hempty]
        rw [hbu, measure_empty] at hμ_le; exact h0 (le_antisymm hμ_le zero_le)
      have hmem : basicUnion n l S ∈ basicUnionSet n l (k + 1) :=
        mem_basicUnionSet_iff.mpr ⟨S, hSne, Finset.filter_subset _ _, rfl⟩
      have hdiam_le : Metric.diam (basicUnion n l S) ≤ (b - a) + 2 * (l : ℝ)⁻¹ ^ (k + 1) := by
        have hU_sub : basicUnion n l S ⊆
            Set.Icc (a - (l : ℝ)⁻¹ ^ (k + 1)) (b + (l : ℝ)⁻¹ ^ (k + 1)) := fun x hx ↦ by
          obtain ⟨w, hw, hxw⟩ := mem_basicUnion_iff.mp hx
          have hwlen := Dynamics.mem_wordsOfLengthFinset_iff.mp (Finset.mem_filter.mp hw).1
          obtain ⟨z, hzw, hzab⟩ := (Finset.mem_filter.mp hw).2
          have hbd : Bornology.IsBounded (basicInterval n l w) := by
            rw [basicInterval_eq_Icc]; exact Metric.isBounded_Icc _ _
          have hxz : dist x z ≤ (l : ℝ)⁻¹ ^ (k + 1) :=
            (Metric.dist_le_diam_of_mem hbd hxw hzw).trans_eq (by rw [diam_basicInterval, hwlen])
          rw [Real.dist_eq, abs_le] at hxz; exact ⟨by linarith [hzab.1], by linarith [hzab.2]⟩
        refine (Metric.diam_mono hU_sub (Metric.isBounded_Icc _ _)).trans_eq ?_
        rw [Real.diam_Icc (by linarith [show (0 : ℝ) ≤ (l : ℝ)⁻¹ ^ (k + 1) by positivity])]; ring
      obtain ⟨w₀, hw₀⟩ := hSne
      have hcomp : IsCompact (basicUnion n l S) := by
        rw [basicUnion_def]
        exact S.isCompact_biUnion fun w _ ↦ by rw [basicInterval_eq_Icc]; exact isCompact_Icc
      have hdiam_pos : 0 < Metric.diam (basicUnion n l S) :=
        (diam_basicInterval n l w₀ ▸ (by positivity : (0 : ℝ) < (l : ℝ)⁻¹ ^ w₀.length)).trans_le
          (Metric.diam_mono (fun x hx ↦ mem_basicUnion_iff.mpr ⟨w₀, hw₀, hx⟩) hcomp.isBounded)
      calc (digitMeasure n l (Set.Icc a b)).toReal /
              ((b - a) + 2 * (l : ℝ)⁻¹ ^ (k + 1)) ^ digitDim n l
          ≤ digitDensity n l (basicUnion n l S) := by
            rw [digitDensity_def]
            exact div_le_div₀ ENNReal.toReal_nonneg (ENNReal.toReal_mono (measure_ne_top _ _) hμ_le)
              (Real.rpow_pos_of_pos hdiam_pos _)
              (Real.rpow_le_rpow hdiam_pos.le hdiam_le (digitDim_pos hn hl1).le)
        _ ≤ M := ((isGreatest_maxBasicDensity (l := l) hn0 (k + 1)).2 ⟨_, hmem, rfl⟩).trans
            (le_ciSup hbdd_sup k)
    have htend : Tendsto (fun k : ℕ ↦ (digitMeasure n l (Set.Icc a b)).toReal /
        ((b - a) + 2 * (l : ℝ)⁻¹ ^ (k + 1)) ^ digitDim n l) atTop
        (𝓝 (digitDensity n l (Set.Icc a b))) := by
      have hpow0 : Tendsto (fun k : ℕ ↦ (l : ℝ)⁻¹ ^ (k + 1)) atTop (𝓝 (0 : ℝ)) := by
        have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ (l : ℝ)⁻¹)
          (inv_lt_one_of_one_lt₀ (by exact_mod_cast hl1 : (1 : ℝ) < l))).const_mul (l : ℝ)⁻¹
        rw [mul_zero] at h; exact h.congr fun k ↦ by rw [pow_succ', mul_comm]
      have hden : Tendsto (fun k : ℕ ↦ ((b - a) + 2 * (l : ℝ)⁻¹ ^ (k + 1)) ^ digitDim n l)
          atTop (𝓝 ((b - a) ^ digitDim n l)) :=
        (Real.continuousAt_rpow_const (b - a) (digitDim n l)
          (Or.inl (sub_pos.mpr hab).ne')).tendsto.comp
          (by simpa using tendsto_const_nhds.add (hpow0.const_mul 2))
      rw [digitDensity_def, Real.diam_Icc hab.le]
      exact tendsto_const_nhds.div hden (Real.rpow_pos_of_pos (sub_pos.mpr hab) _).ne'
    exact le_of_tendsto htend (Filter.Eventually.of_forall hstep)

/-- Limit characterization of maximal closed-interval density:
$\max \{d(U) : U \in \mathfrak{B}_k\} \to d_{\max}$ as $k \to \infty$. -/
theorem tendsto_maxBasicDensity_maximalIntervalDensity {n l : ℕ} (hn : 2 ≤ n) (hl : n < l) :
    Tendsto (maxBasicDensity n l) atTop (𝓝 (maximalIntervalDensity n l)) := by
  have hmono := monotone_maxBasicDensity hn hl
  have hbdd_all : BddAbove (Set.range (maxBasicDensity n l)) :=
    ⟨maximalIntervalDensity n l, by
      rintro _ ⟨k, rfl⟩; exact maxBasicDensity_le_maximalIntervalDensity hn hl k⟩
  have hbdd_shift : BddAbove (Set.range fun k : ℕ ↦ maxBasicDensity n l (k + 1)) :=
    ⟨maximalIntervalDensity n l, by
      rintro _ ⟨k, rfl⟩; exact maxBasicDensity_le_maximalIntervalDensity hn hl (k + 1)⟩
  have hsup_eq : (⨆ k : ℕ, maxBasicDensity n l k) = maximalIntervalDensity n l := by
    rw [maximalIntervalDensity_eq_iSup_maxBasicDensity hn hl]
    exact le_antisymm (ciSup_le fun k ↦ (hmono (Nat.le_succ k)).trans (le_ciSup hbdd_shift k))
      (ciSup_le fun k ↦ le_ciSup hbdd_all (k + 1))
  rw [← hsup_eq]; exact tendsto_atTop_ciSup hmono hbdd_all

private lemma minimalCenteredDensity_ennreal_eq_digit {n l : ℕ} (hn : 2 ≤ n) (hl : n < l) :
    ENNReal.ofReal (minimalCenteredDensity n l) =
      ⨅ (a : ℝ) (b : ℝ) (_ : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 ∧ a < b ∧
            (a + b) / 2 ∈ digitCantorSet n l),
        digitMeasure n l (Set.Icc a b) / ENNReal.ofReal (b - a) ^ digitDim n l := by
  have hn0 : 0 < n := by omega
  have hl1 : 1 < l := by omega
  let d_mc : ℝ≥0∞ := ⨅ (a : ℝ) (b : ℝ) (_ : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 ∧ a < b ∧
      (a + b) / 2 ∈ digitCantorSet n l),
    digitMeasure n l (Set.Icc a b) / ENNReal.ofReal (b - a) ^ digitDim n l
  have hcen_ne :
      (digitDensity n l ''
        {U : Set ℝ | IsCenteredSubinterval (digitCantorSet n l) U}).Nonempty := by
    let x₀ := digitSup n l; let δ := min x₀ (1 - x₀)
    have hδ : 0 < δ := lt_min (digitSup_pos hn hl1) (sub_pos.mpr (digitSup_lt_one hl1 hl))
    exact ⟨digitDensity n l (Set.Icc (x₀ - δ) (x₀ + δ)), Set.Icc (x₀ - δ) (x₀ + δ),
      isCenteredSubinterval_iff.mpr ⟨x₀ - δ, x₀ + δ, by linarith [min_le_left x₀ (1 - x₀)],
        by linarith, by linarith [min_le_right x₀ (1 - x₀)],
        by rw [show (x₀ - δ + (x₀ + δ)) / 2 = x₀ by ring]
           exact digitSup_mem_digitCantorSet hn0 hl1 hl.le, rfl⟩, rfl⟩
  have hdmc_top : d_mc ≠ ⊤ := by
    obtain ⟨_, U, hU, rfl⟩ := hcen_ne
    obtain ⟨a, b, ha, hab, hb, hmid, rfl⟩ := isCenteredSubinterval_iff.mp hU
    have _ := isProbabilityMeasure_digitMeasure hn0 hl1
    have hle : d_mc ≤ digitMeasure n l (Set.Icc a b) / ENNReal.ofReal (b - a) ^ digitDim n l :=
      iInf_le_of_le a (iInf_le_of_le b (iInf_le_of_le ⟨Set.Icc_subset_Icc ha hb, hab, hmid⟩ le_rfl))
    exact ne_top_of_le_ne_top (ENNReal.div_ne_top (measure_ne_top _ _)
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)) ENNReal.ofReal_ne_top).ne') hle
  change ENNReal.ofReal (minimalCenteredDensity n l) = d_mc
  refine le_antisymm ?_ ?_
  · refine le_iInf fun a ↦ le_iInf fun b ↦ le_iInf fun ⟨hI, hab, hmid⟩ ↦ ?_
    rw [← digitDensity_Icc_eq_toReal hn hl hab]; refine ENNReal.ofReal_le_ofReal ?_
    rw [minimalCenteredDensity_def]
    exact csInf_le (bddBelow_centeredSubinterval_digitDensity n l) ⟨Set.Icc a b,
      isCenteredSubinterval_iff.mpr ⟨a, b, (hI (Set.left_mem_Icc.mpr hab.le)).1, hab,
        (hI (Set.right_mem_Icc.mpr hab.le)).2, hmid, rfl⟩, rfl⟩
  · rw [← ENNReal.ofReal_toReal hdmc_top]; refine ENNReal.ofReal_le_ofReal ?_
    rw [minimalCenteredDensity_def]; refine le_csInf hcen_ne ?_
    rintro _ ⟨U, hU, rfl⟩; obtain ⟨a, b, ha, hab, hb, hmid, rfl⟩ := isCenteredSubinterval_iff.mp hU
    have hle : d_mc ≤ ENNReal.ofReal (digitDensity n l (Set.Icc a b)) := by
      rw [digitDensity_Icc_eq_toReal hn hl hab]
      exact iInf_le_of_le a (iInf_le_of_le b
        (iInf_le_of_le ⟨Set.Icc_subset_Icc ha hb, hab, hmid⟩ le_rfl))
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal (digitDensity_nonneg n l _)] at hto

/-- Positivity $0 < d_{\mathrm{mc}}$ of the minimal centered density for $2 \le n < l$. -/
theorem minimalCenteredDensity_pos {n l : ℕ} (hn : 2 ≤ n) (hl : n < l) :
    0 < minimalCenteredDensity n l := by
  have hn0 : 0 < n := by omega
  have hl1 : 1 < l := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩; have : NeZero n := ⟨hn0.ne'⟩
  have hpos := minimalCenteredDensity_ennreal_pos
    (isContractingSimilarity_digitIFS (n := n) hl1) (mapsTo_digitIFS_Icc hl.le)
    (digitDim_pos hn hl1) (sum_rpow_digitDim_eq_one hn0 hl1)
  rw [← digitCantorSet_eq_attractor hl1 hl.le] at hpos; simp_rw [← digitMeasure_def] at hpos
  rw [← minimalCenteredDensity_ennreal_eq_digit hn hl] at hpos; exact ENNReal.ofReal_pos.mp hpos

/-- Packing measure formula $\mathcal{P}^{s(n, l)}(C(n, l)) = d_{\mathrm{mc}}^{-1}$ for
$2 \le n < l$. -/
theorem packingMeasure_digitCantorSet_eq_inv_minimalCenteredDensity {n l : ℕ} (hn : 2 ≤ n)
    (hl : n < l) :
    packingMeasure (digitDim n l) (digitCantorSet n l) =
      ENNReal.ofReal (minimalCenteredDensity n l)⁻¹ := by
  have hn0 : 0 < n := by omega
  have hl1 : 1 < l := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩; have : NeZero n := ⟨hn0.ne'⟩
  have hP := packingMeasure_attractor_eq_inv_minimalCenteredDensity
    (isContractingSimilarity_digitIFS (n := n) hl1) (mapsTo_digitIFS_Icc hl.le)
    (pairwise_disjoint_digitIFS_Ioo hl.le) (digitDim_pos hn hl1)
    (sum_rpow_digitDim_eq_one hn0 hl1)
  rw [← digitCantorSet_eq_attractor hl1 hl.le] at hP; simp_rw [← digitMeasure_def] at hP
  rw [hP, ← minimalCenteredDensity_ennreal_eq_digit hn hl,
    ENNReal.ofReal_inv_of_pos (minimalCenteredDensity_pos hn hl)]

/-- Hausdorff dimension $\dim_H C(n, l) = s(n, l)$ for $2 \le n < l$. -/
theorem dimH_digitCantorSet {n l : ℕ} (hn : 2 ≤ n) (hl : n < l) :
    dimH (digitCantorSet n l) = ENNReal.ofReal (digitDim n l) := by
  let s₀ : ℝ≥0 := ⟨digitDim n l, (digitDim_pos hn (by omega)).le⟩
  have hs_coe : (s₀ : ℝ) = digitDim n l := rfl
  rw [← (ENNReal.ofReal_eq_coe_nnreal (digitDim_pos hn (by omega)).le).symm]
  exact le_antisymm
    (dimH_le_of_hausdorffMeasure_ne_top
      (hs_coe.symm ▸ hausdorffMeasure_digitCantorSet_ne_top hn hl))
    (le_dimH_of_hausdorffMeasure_ne_zero
      (hs_coe.symm ▸ (hausdorffMeasure_digitCantorSet_pos hn hl).ne'))

/-- Packing dimension $\dim_P C(n, l) = s(n, l)$ for $2 \le n < l$. -/
theorem packingDim_digitCantorSet {n l : ℕ} (hn : 2 ≤ n) (hl : n < l) :
    Metric.packingDim (digitCantorSet n l) = ENNReal.ofReal (digitDim n l) := by
  let s₀ : ℝ≥0 := ⟨digitDim n l, (digitDim_pos hn (by omega)).le⟩
  have hs_coe : (s₀ : ℝ) = digitDim n l := rfl
  have hP := packingMeasure_digitCantorSet_eq_inv_minimalCenteredDensity hn hl
  rw [packingMeasure_apply, ← hs_coe] at hP
  rw [← (ENNReal.ofReal_eq_coe_nnreal (digitDim_pos hn (by omega)).le).symm]
  exact Metric.packingDim_of_packingOuterMeasure_ne_zero_ne_top
    (hP ▸ (ENNReal.ofReal_pos.mpr (inv_pos.mpr (minimalCenteredDensity_pos hn hl))).ne')
    (hP ▸ ENNReal.ofReal_ne_top)

/-- Zero Lebesgue measure $\mathrm{vol}(C(n, l)) = 0$ for $2 \le n < l$. -/
theorem volume_digitCantorSet {n l : ℕ} (hn : 2 ≤ n) (hl : n < l) :
    volume (digitCantorSet n l) = 0 := by
  have hlt : dimH (digitCantorSet n l) < ((1 : ℝ≥0) : ℝ≥0∞) := by
    rw [dimH_digitCantorSet hn hl, ENNReal.coe_one, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (digitDim_lt_one (by omega) hl)
  have hH1 : μH[((1 : ℝ≥0) : ℝ)] (digitCantorSet n l) = 0 := hausdorffMeasure_of_dimH_lt hlt
  rwa [NNReal.coe_one, hausdorffMeasure_real] at hH1

end DigitCantorSpecialization

end Papers.arxiv_2204_04725

end
