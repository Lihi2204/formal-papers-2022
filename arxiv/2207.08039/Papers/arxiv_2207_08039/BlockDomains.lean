module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shusen Ding, Dylan Helliwell, Gavin Pandya,
   Arya Yae, "Further Study on Domains and Quasihyperbolic Distances", arXiv:2207.08039v1,
   https://arxiv.org/abs/2207.08039. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08039.BlockDomainsDefs
public import Papers.arxiv_2207_08039.EssentialTubesCore

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2207_08039.UnitCubeWhitney

/-!
# Critical $L^s$-Averaging Threshold for Triadic Block Domains (`arXiv:2207.08039v1`)

Formalization of Section 6 (, `domains.tex`
lines 751–866) of Shusen Ding, Dylan Helliwell, Gavin Pandya, and Arya Yae (*Further Study on
Domains and Quasihyperbolic Distances*, `arXiv:2207.08039v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2207_08039.bridgeSide`,
  `Papers.arxiv_2207_08039.quasihyperbolicDist_blockCenter_succ_le`: bridge half-width and
  uniform step bound `k_Ω(c_m, c_{m+1}) ≤ 8` between consecutive block centers.
* `Papers.arxiv_2207_08039.blockMap`, `Papers.arxiv_2207_08039.isLsAveraging_blockDomain`:
  similarity pullback to `unitCube n` and sufficiency of `s < n log₂ 3 - 1`.
* `Papers.arxiv_2207_08039.blockTube`, `Papers.arxiv_2207_08039.blockTube_isEssentialTube`,
  `Papers.arxiv_2207_08039.not_isLsAveraging_blockDomain`: pairwise-disjoint essential tubes on
  the `2^j`-cube blocks and necessity of `s < n log₂ 3 - 1`.
* `Papers.arxiv_2207_08039.isLsAveraging_blockDomain_iff`: exact characterization
  `IsLsAveraging volume (blockDomain n) s ↔ s < n * (Real.log 3 / Real.log 2) - 1`.

## Source correspondence

* Section 6 (, `domains.tex` lines
  777–866), main block-domain threshold theorem: `quasihyperbolicDist_blockCenter_succ_le`,
  `isLsAveraging_blockDomain`, `blockTube`, `blockTube_isEssentialTube`,
  `not_isLsAveraging_blockDomain`, `isLsAveraging_blockDomain_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Module Set TauCeti Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2207_08039

/-! ### 1. Consecutive Block Center Chain -/

section BridgeCubes

/-- Side length `blockSide (m + 1) / 2` of the connector buffer between `blockCube n m` and
`blockCube n (m + 1)`. -/
noncomputable def bridgeSide (m : ℕ) : ℝ := blockSide (m + 1) / 2

theorem bridgeSide_def (m : ℕ) : bridgeSide m = blockSide (m + 1) / 2 := rfl

theorem bridgeSide_pos (m : ℕ) : 0 < bridgeSide m := half_pos (blockSide_pos (m + 1))

private lemma dist_blockCenter_succ_le {n m : ℕ} (hm : 1 ≤ m) :
    dist (blockCenter n m) (blockCenter n (m + 1)) ≤ 2 * blockSide (m + 1) := by
  rw [EuclideanSpace.dist_eq]
  by_cases hn0 : 0 < n
  · let i₀ : Fin n := ⟨0, hn0⟩
    have hsum : ∑ i : Fin n, dist (blockCenter n m i) (blockCenter n (m + 1) i) ^ 2 =
        (blockSide m / 2 + blockSide (m + 1) / 2) ^ 2 := by
      rw [Finset.sum_eq_single i₀ (fun i _ hne ↦ by
        simp [blockCenter_apply, show i.1 ≠ 0 from fun h ↦ hne (Fin.ext h)])
        (fun h ↦ absurd (Finset.mem_univ i₀) h)]
      simp only [i₀, blockCenter_apply, ↓reduceIte, Real.dist_eq, sq_abs, blockHeight_succ hm]
      ring
    rw [hsum, Real.sqrt_sq (add_nonneg (half_pos (blockSide_pos m)).le
      (half_pos (blockSide_pos (m + 1))).le)]
    have hle : blockSide m ≤ 3 * blockSide (m + 1) := by
      rcases blockLevel_succ_eq_or hm with heq | hsucc
      · rw [blockSide_succ_of_eq heq]; linarith [blockSide_pos m]
      · rw [blockSide_succ_of_succ hsucc]; linarith
    linarith
  · rw [Finset.sum_eq_zero fun i _ ↦ absurd (Nat.zero_lt_of_lt i.isLt) hn0, Real.sqrt_zero]
    exact mul_nonneg zero_le_two (blockSide_pos (m + 1)).le

/-- Quasihyperbolic distance between consecutive block centers is uniformly bounded by `8`. -/
theorem quasihyperbolicDist_blockCenter_succ_le {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    quasihyperbolicDist (blockDomain n) (blockCenter n m) (blockCenter n (m + 1)) ≤ 8 := by
  let δ : ℝ := bridgeSide m / 2; have hδ : 0 < δ := half_pos (bridgeSide_pos m)
  have h1 := blockHeight_succ hm; have h2 := blockHeight_succ (Nat.le_succ_of_le hm)
  have hs := blockSide_succ_le m
  have hcoord : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (w : EuclideanSpace ℝ (Fin n)) (i : Fin n),
      |w i - ((1 - t) • blockCenter n m + t • blockCenter n (m + 1)) i| < δ →
        (i.1 = 0 → blockHeight m < w i ∧ w i < blockHeight (m + 2)) ∧
        (i.1 ≠ 0 → 1 / 2 - blockSide (m + 1) / 2 < w i ∧
          w i < 1 / 2 + blockSide (m + 1) / 2) := by
    intro t ht w i hc; rw [abs_lt] at hc; dsimp [δ] at hc; rw [bridgeSide_def] at hc
    change _ < w i - ((1 - t) * blockCenter n m i + t * blockCenter n (m + 1) i) ∧ _ at hc
    simp only [blockCenter_apply] at hc
    by_cases hi : i.1 = 0
    · simp only [hi, ↓reduceIte] at hc
      have ha : blockHeight m + blockSide m / 2 <
          blockHeight (m + 1) + blockSide (m + 1) / 2 := by
        linarith [blockSide_pos m, blockSide_pos (m + 1)]
      have hlo : blockHeight m + blockSide m / 2 ≤ (1 - t) * (blockHeight m + blockSide m / 2) +
          t * (blockHeight (m + 1) + blockSide (m + 1) / 2) := by nlinarith [ht.1]
      have hhi : (1 - t) * (blockHeight m + blockSide m / 2) +
          t * (blockHeight (m + 1) + blockSide (m + 1) / 2) ≤
          blockHeight (m + 1) + blockSide (m + 1) / 2 := by nlinarith [ht.2]
      exact ⟨fun _ ↦ ⟨by linarith [blockSide_pos m], by linarith [blockSide_pos (m + 1)]⟩,
        fun hne ↦ absurd hi hne⟩
    · simp only [hi, ↓reduceIte] at hc
      rw [show (1 - t) * (1 / 2 : ℝ) + t * (1 / 2) = 1 / 2 by ring] at hc
      exact ⟨fun h0 ↦ absurd h0 hi, fun _ ↦ ⟨by linarith, by linarith⟩⟩
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • blockCenter n m + t • blockCenter n (m + 1) ∈ blockDomain n := fun t ht ↦
    blockConnector_subset_blockDomain hm (mem_blockConnector.mpr fun i ↦
      hcoord t ht _ i (by simpa [sub_self, abs_zero] using hδ))
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1, δ ≤ boundaryDist (blockDomain n)
      ((1 - t) • blockCenter n m + t • blockCenter n (m + 1)) := by
    intro t ht; rw [boundaryDist_def, Metric.le_infDist (blockDomain_compl_nonempty hn)]
    intro w hw; by_contra! hlt
    refine hw (blockConnector_subset_blockDomain hm (mem_blockConnector.mpr fun i ↦ ?_))
    have hle : |w i - ((1 - t) • blockCenter n m + t • blockCenter n (m + 1)) i| ≤
        dist w ((1 - t) • blockCenter n m + t • blockCenter n (m + 1)) := by
      rw [dist_eq_norm]; simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
        PiLp.norm_apply_le (w - ((1 - t) • blockCenter n m + t • blockCenter n (m + 1))) i
    rw [dist_comm] at hlt; exact hcoord t ht w i (hle.trans_lt hlt)
  refine (quasihyperbolicDist_segment_le (isOpen_blockDomain n)
    (blockDomain_compl_nonempty hn) hδ hseg hbd).trans ?_
  refine (div_le_div_of_nonneg_right (dist_blockCenter_succ_le hm) hδ.le).trans_eq ?_
  have hpos : blockSide (m + 1) ≠ 0 := (blockSide_pos (m + 1)).ne'
  dsimp [δ]; rw [bridgeSide_def]; field_simp; ring

theorem quasihyperbolicDist_blockCenter_basepoint_le {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    quasihyperbolicDist (blockDomain n) (blockCenter n m) (blockBasepoint n) ≤ 8 * (m : ℝ) := by
  induction m with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hm with heq | hlt
    · rw [show k + 1 = 1 from heq.symm, ← blockBasepoint_def, Metric.quasihyperbolicDist_self]
      positivity
    · have hk1 : 1 ≤ k := by omega
      have htri := Metric.quasihyperbolicDist_triangle (isOpen_blockDomain n)
        (isConnected_blockDomain hn) (blockDomain_compl_nonempty hn)
        (blockCenter_mem_blockDomain hm) (blockCenter_mem_blockDomain hk1)
        (blockBasepoint_mem_blockDomain n)
      have hstep := quasihyperbolicDist_blockCenter_succ_le hn hk1
      rw [Metric.quasihyperbolicDist_comm] at hstep; have hih := ih hk1; push_cast; linarith

end BridgeCubes

/-! ### 2. Similarity Pullback and Sufficiency -/

section BlockSufficiency

/-- Similarity `w ↦ blockLower n m + blockSide m • w` mapping `unitCube n` onto
`interior (blockCube n m)`. -/
noncomputable def blockMap (n m : ℕ) (w : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (blockLower n m) + blockSide m • w

theorem blockMap_def (n m : ℕ) (w : EuclideanSpace ℝ (Fin n)) :
    blockMap n m w = WithLp.toLp 2 (blockLower n m) + blockSide m • w := rfl

@[simp, grind =]
theorem blockMap_apply (n m : ℕ) (w : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    blockMap n m w i = blockLower n m i + blockSide m * w i := rfl

private lemma blockMap_image_unitCube (n m : ℕ) :
    blockMap n m '' unitCube n = interior (blockCube n m) := by
  ext z; rw [interior_blockCube_eq, mem_blockInteriorCube]; have hs := blockSide_pos m
  constructor
  · rintro ⟨w, hw, rfl⟩ i; have hwi := mem_unitCube.mp hw i
    by_cases hi : i.1 = 0
    · exact ⟨fun _ ↦ by
        simp only [blockMap_apply, blockLower_apply, hi, ↓reduceIte]; constructor <;> nlinarith,
        fun hne ↦ absurd hi hne⟩
    · exact ⟨fun h0 ↦ absurd h0 hi, fun _ ↦ by
        simp only [blockMap_apply, blockLower_apply, hi, ↓reduceIte]; constructor <;> nlinarith⟩
  · intro hz
    refine ⟨WithLp.toLp 2 (fun i ↦ (z i - blockLower n m i) / blockSide m), fun i ↦ ?_,
      by ext i; simp [mul_div_cancel₀ _ hs.ne']⟩
    by_cases hi : i.1 = 0
    · have hzi := (hz i).1 hi; simp only [blockLower_apply, hi, ↓reduceIte]
      exact ⟨div_pos (sub_pos.mpr hzi.1) hs, (div_lt_one hs).mpr (by linarith)⟩
    · have hzi := (hz i).2 hi; simp only [blockLower_apply, hi, ↓reduceIte]
      exact ⟨div_pos (sub_pos.mpr hzi.1) hs, (div_lt_one hs).mpr (by linarith)⟩

private lemma blockMap_unitCubeCenter (n m : ℕ) :
    blockMap n m (unitCubeCenter n) = blockCenter n m := by
  ext i; by_cases hi : i.1 = 0 <;>
    simp only [blockMap_apply, blockLower_apply, unitCubeCenter_apply, blockCenter_apply,
      hi, ↓reduceIte] <;> ring

private lemma quasihyperbolicDist_blockMap_le {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ unitCube n) :
    quasihyperbolicDist (blockDomain n) (blockMap n m w) (blockCenter n m) ≤
      quasihyperbolicDist (unitCube n) w (unitCubeCenter n) := by
  have hmono := Metric.quasihyperbolicDist_mono_of_subset_of_isConnected
    isOpen_interior (isConnected_interior_blockCube n m) (isOpen_blockDomain n)
    (blockDomain_compl_nonempty hn) (interior_blockCube_subset_blockDomain hm)
    (blockMap_image_unitCube n m ▸ mem_image_of_mem _ hw) (blockCenter_mem_interior_blockCube n m)
  have hsim := Metric.quasihyperbolicDist_similarity (WithLp.toLp 2 (blockLower n m))
    (blockSide_pos m) (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)))
    (unitCube n) w (unitCubeCenter n)
  rw [show (fun z ↦ WithLp.toLp 2 (blockLower n m) + blockSide m •
      (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))) z) '' unitCube n =
      interior (blockCube n m) by rw [← blockMap_image_unitCube n m]; ext z; simp [blockMap_def],
    ← blockMap_def, ← blockMap_def] at hsim
  simp only [LinearIsometryEquiv.coe_refl, id_eq, blockMap_unitCubeCenter] at hsim
  exact hmono.trans_eq hsim

private lemma lintegral_blockMap_image (n m : ℕ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    ∫⁻ z in blockMap n m '' U, f z ∂volume =
      ENNReal.ofReal (blockSide m ^ n) * ∫⁻ w in U, f (blockMap n m w) ∂volume := by
  have hs := blockSide_pos m
  let eh : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    (Homeomorph.smulOfNeZero (blockSide m) hs.ne').trans
      (Homeomorph.addLeft (WithLp.toLp 2 (blockLower n m)))
  let e : EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin n) :=
    { toEquiv := eh.toEquiv, measurable_toFun := eh.continuous.measurable,
      measurable_invFun := eh.symm.continuous.measurable }
  have hmap1 : Measure.map (fun x : EuclideanSpace ℝ (Fin n) ↦ blockSide m • x) volume =
      ENNReal.ofReal ((blockSide m ^ n)⁻¹) • volume := by
    rw [Measure.map_addHaar_smul (volume : Measure (EuclideanSpace ℝ (Fin n))) hs.ne',
      finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hs n))]
  have hmap : Measure.map e (volume : Measure (EuclideanSpace ℝ (Fin n))) =
      ENNReal.ofReal ((blockSide m ^ n)⁻¹) • volume := by
    change Measure.map ((fun x ↦ WithLp.toLp 2 (blockLower n m) + x) ∘
      (fun x ↦ blockSide m • x)) volume = _
    rw [← Measure.map_map (measurable_const_add _) (measurable_const_smul _), hmap1,
      Measure.map_smul, (measurePreserving_add_left
        (volume : Measure (EuclideanSpace ℝ (Fin n))) _).map_eq]
    exact (measurable_const_add _).aemeasurable
  have hemb := e.measurableEmbedding
  have hrm : Measure.map e (volume.restrict U) = (Measure.map e volume).restrict (e '' U) := by
    rw [hemb.restrict_map volume (e '' U), e.preimage_image]
  have hlin := hemb.lintegral_map f (μ := volume.restrict U)
  rw [hrm, show e '' U = blockMap n m '' U from rfl, hmap, Measure.restrict_smul,
    lintegral_smul_measure, smul_eq_mul] at hlin
  change ENNReal.ofReal ((blockSide m ^ n)⁻¹) * ∫⁻ z in blockMap n m '' U, f z ∂volume =
    ∫⁻ w in U, f (blockMap n m w) ∂volume at hlin
  rw [← hlin, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hs.le n),
    mul_inv_cancel₀ (pow_pos hs n).ne', ENNReal.ofReal_one, one_mul]

private lemma lintegral_interior_blockCube_le {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {s : ℝ} (hs : 1 ≤ s) :
    ∫⁻ z in interior (blockCube n m),
        ENNReal.ofReal (quasihyperbolicDist (blockDomain n) z (blockBasepoint n)) ^ s ∂volume ≤
      ENNReal.ofReal ((2 : ℝ) ^ s * ((8 * (m : ℝ)) ^ s + (4 * √n) ^ s * n *
        ∑' j : ℕ, (j + 1 : ℝ) ^ s * (1 / 3 : ℝ) ^ j) * blockSide m ^ n) := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  rw [← blockMap_image_unitCube n m, lintegral_blockMap_image]
  have hpt : ∀ w ∈ unitCube n,
      ENNReal.ofReal (quasihyperbolicDist (blockDomain n) (blockMap n m w)
        (blockBasepoint n)) ^ s ≤
      (2 : ℝ≥0∞) ^ s * (ENNReal.ofReal (8 * (m : ℝ)) ^ s +
        ENNReal.ofReal (quasihyperbolicDist (unitCube n) w (unitCubeCenter n)) ^ s) := by
    intro w hw
    have htri := Metric.quasihyperbolicDist_triangle (isOpen_blockDomain n)
      (isConnected_blockDomain hn) (blockDomain_compl_nonempty hn)
      (interior_blockCube_subset_blockDomain hm
        (blockMap_image_unitCube n m ▸ mem_image_of_mem _ hw))
      (blockCenter_mem_blockDomain hm) (blockBasepoint_mem_blockDomain n)
    have h1 := quasihyperbolicDist_blockMap_le hn hm hw
    have h2 := quasihyperbolicDist_blockCenter_basepoint_le hn hm
    have hsum : ENNReal.ofReal (quasihyperbolicDist (blockDomain n) (blockMap n m w)
        (blockBasepoint n)) ≤ ENNReal.ofReal (8 * (m : ℝ)) +
        ENNReal.ofReal (quasihyperbolicDist (unitCube n) w (unitCubeCenter n)) := by
      rw [← ENNReal.ofReal_add (by positivity)
        (Metric.quasihyperbolicDist_nonneg (unitCube n) w (unitCubeCenter n))]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    exact (ENNReal.rpow_le_rpow hsum hs0.le).trans
      (ennreal_add_rpow_le_two_rpow_mul_of_nonneg hs0.le)
  have hunit := integral_quasihyperbolicDist_unitCube_le hn hs0
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
    (summable_nat_add_one_rpow_mul_pow (by norm_num) (by norm_num)),
    ← ENNReal.ofReal_mul (by positivity)] at hunit
  have hint_le : ∫⁻ w in unitCube n,
      ENNReal.ofReal (quasihyperbolicDist (blockDomain n) (blockMap n m w)
        (blockBasepoint n)) ^ s ∂volume ≤
      (2 : ℝ≥0∞) ^ s * (ENNReal.ofReal (8 * (m : ℝ)) ^ s + ENNReal.ofReal ((4 * √n) ^ s * n *
        ∑' j : ℕ, (j + 1 : ℝ) ^ s * (1 / 3 : ℝ) ^ j)) := by
    refine (setLIntegral_mono' (isOpen_unitCube n).measurableSet hpt).trans ?_
    rw [lintegral_const_mul' _ _
      (ENNReal.rpow_lt_top_of_nonneg hs0.le ENNReal.ofNat_ne_top).ne,
      lintegral_add_left measurable_const, setLIntegral_const, volume_unitCube, mul_one]
    gcongr
  refine (mul_le_mul_right hint_le _).trans_eq ?_
  have h4n : 0 ≤ (4 * √n) ^ s * n * ∑' j : ℕ, (j + 1 : ℝ) ^ s * (1 / 3 : ℝ) ^ j :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Nat.cast_nonneg n))
      (tsum_nonneg fun _ ↦ by positivity)
  rw [show (2 : ℝ≥0∞) ^ s = ENNReal.ofReal ((2 : ℝ) ^ s) by
      rw [← ENNReal.ofReal_ofNat, ENNReal.ofReal_rpow_of_pos zero_lt_two],
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hs0.le,
    ← ENNReal.ofReal_add (Real.rpow_nonneg (by positivity) _) h4n,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _),
    ← ENNReal.ofReal_mul (pow_nonneg (blockSide_pos m).le n), mul_comm]

private lemma blockSide_rpow_le {n k : ℕ} (hk : 1 ≤ k) :
    blockSide k ^ n ≤ 3 ^ n * ((k : ℝ) ^ ((n : ℝ) * (Real.log 3 / Real.log 2)))⁻¹ := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hlog_pos : 0 < Real.log 3 / Real.log 2 :=
    div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
  have hlt : (k : ℝ) < (2 : ℝ) ^ ((blockLevel k : ℝ) + 1) := by
    have hnat : (k : ℝ) < ((2 ^ (blockLevel k + 1) : ℕ) : ℝ) :=
      Nat.cast_lt.mpr (lt_two_pow_blockLevel_succ k)
    rwa [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Nat.cast_add, Nat.cast_one] at hnat
  have hrpow_le : (k : ℝ) ^ (Real.log 3 / Real.log 2) ≤ 3 * (3 : ℝ) ^ blockLevel k := by
    calc (k : ℝ) ^ (Real.log 3 / Real.log 2)
      _ ≤ ((2 : ℝ) ^ ((blockLevel k : ℝ) + 1)) ^ (Real.log 3 / Real.log 2) :=
          Real.rpow_le_rpow hk_pos.le hlt.le hlog_pos.le
      _ = ((2 : ℝ) ^ (Real.log 3 / Real.log 2)) ^ ((blockLevel k : ℝ) + 1) := by
          rw [← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two, mul_comm]
      _ = 3 * (3 : ℝ) ^ blockLevel k := by
          rw [← Real.logb, Real.rpow_logb zero_lt_two (by norm_num) (by norm_num),
            Real.rpow_add zero_lt_three, Real.rpow_one, Real.rpow_natCast, mul_comm]
  have hside_le : blockSide k ≤ 3 * ((k : ℝ) ^ (Real.log 3 / Real.log 2))⁻¹ := by
    rw [blockSide_def, one_div_pow, inv_eq_one_div, mul_one_div,
      div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hk_pos _), one_mul]; linarith
  calc blockSide k ^ n
    _ ≤ (3 * ((k : ℝ) ^ (Real.log 3 / Real.log 2))⁻¹) ^ n :=
        pow_le_pow_left₀ (blockSide_pos k).le hside_le n
    _ = 3 ^ n * ((k : ℝ) ^ ((n : ℝ) * (Real.log 3 / Real.log 2)))⁻¹ := by
        rw [mul_pow, inv_pow, ← Real.rpow_natCast ((k : ℝ) ^ (Real.log 3 / Real.log 2)) n,
          ← Real.rpow_mul hk_pos.le, mul_comm (Real.log 3 / Real.log 2) (n : ℝ)]

/-- For `2 ≤ n` and `1 ≤ s < n log₂ 3 - 1`, `blockDomain n` is an `L^s`-averaging domain. -/
theorem isLsAveraging_blockDomain {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 1 ≤ s)
    (hs_lt : s < (n : ℝ) * (Real.log 3 / Real.log 2) - 1) :
    IsLsAveraging (volume : Measure (EuclideanSpace ℝ (Fin n))) (blockDomain n) s := by
  have hn1 : 1 ≤ n := by omega
  refine (isLsAveraging_iff_lintegral_quasihyperbolicDist_lt_top_haar volume hs
    (isOpen_blockDomain n) (isConnected_blockDomain hn1) (isBounded_blockDomain n)
    (blockDomain_compl_nonempty hn1) (blockBasepoint_mem_blockDomain n)).mpr ?_
  let U := ⋃ m ≥ 1, interior (blockCube n m); let N := blockDomain n \ U
  have hsub : U ⊆ blockDomain n :=
    iUnion₂_subset fun _ hm ↦ interior_blockCube_subset_blockDomain hm
  have hsplit : ∫⁻ z in blockDomain n,
      ENNReal.ofReal (quasihyperbolicDist (blockDomain n) z (blockBasepoint n)) ^ s ∂volume ≤
      ∫⁻ z in U, ENNReal.ofReal
        (quasihyperbolicDist (blockDomain n) z (blockBasepoint n)) ^ s ∂volume := by
    have hrest : volume.restrict (blockDomain n) ≤ volume.restrict U + volume.restrict N := by
      rw [show blockDomain n = U ∪ N from (union_sdiff_cancel hsub).symm]
      exact Measure.restrict_union_le U N
    refine (lintegral_mono' hrest le_rfl).trans_eq ?_
    rw [lintegral_add_measure,
      Measure.restrict_eq_zero.mpr (volume_blockDomain_sdiff_interior_eq_zero hn1),
      lintegral_zero_measure, add_zero]
  have hunion : U = ⋃ m : ℕ, interior (blockCube n (m + 1)) := by
    ext z; simp only [U, mem_iUnion]
    exact ⟨fun ⟨m, hm, hz⟩ ↦ ⟨m - 1, by rwa [Nat.sub_add_cancel hm]⟩,
      fun ⟨m, hz⟩ ↦ ⟨m + 1, by omega, hz⟩⟩
  let C₁ : ℝ := (2 : ℝ) ^ s * 8 ^ s * 3 ^ n
  let C₂ : ℝ := (2 : ℝ) ^ s * ((4 * √n) ^ s * n *
    ∑' j : ℕ, (j + 1 : ℝ) ^ s * (1 / 3 : ℝ) ^ j) * 3 ^ n
  let α : ℝ := (n : ℝ) * (Real.log 3 / Real.log 2)
  have hsum1 : Summable (fun m : ℕ ↦ ((m + 1 : ℝ) ^ (α - s))⁻¹) :=
    ((summable_nat_add_iff 1).2 ((Real.summable_nat_rpow_inv (p := α - s)).mpr
      (by dsimp [α]; linarith))).congr fun m ↦ by push_cast; rfl
  have hsum2 : Summable (fun m : ℕ ↦ ((m + 1 : ℝ) ^ α)⁻¹) :=
    ((summable_nat_add_iff 1).2 ((Real.summable_nat_rpow_inv (p := α)).mpr
      (by dsimp [α]; linarith))).congr fun m ↦ by push_cast; rfl
  have hterm : ∀ m : ℕ,
      ∫⁻ z in interior (blockCube n (m + 1)),
        ENNReal.ofReal (quasihyperbolicDist (blockDomain n) z (blockBasepoint n)) ^ s ∂volume ≤
      ENNReal.ofReal (C₁ * ((m + 1 : ℝ) ^ (α - s))⁻¹ + C₂ * ((m + 1 : ℝ) ^ α)⁻¹) := by
    intro m
    refine (lintegral_interior_blockCube_le hn1 (by omega) hs).trans (ENNReal.ofReal_le_ofReal ?_)
    have hm1_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    have hside_b := blockSide_rpow_le (n := n) (k := m + 1) (by omega)
    have hrpow_split : (8 * ((m + 1 : ℕ) : ℝ)) ^ s = 8 ^ s * (m + 1 : ℝ) ^ s := by
      push_cast; exact Real.mul_rpow (by norm_num) hm1_pos.le
    have hα_sub : (m + 1 : ℝ) ^ s * ((m + 1 : ℝ) ^ α)⁻¹ = ((m + 1 : ℝ) ^ (α - s))⁻¹ := by
      rw [Real.rpow_sub hm1_pos, div_eq_mul_inv, mul_inv, inv_inv, mul_comm]
    calc (2 : ℝ) ^ s * ((8 * ((m + 1 : ℕ) : ℝ)) ^ s + (4 * √n) ^ s * n *
          ∑' j : ℕ, (j + 1 : ℝ) ^ s * (1 / 3 : ℝ) ^ j) * blockSide (m + 1) ^ n
      _ ≤ (2 : ℝ) ^ s * ((8 * ((m + 1 : ℕ) : ℝ)) ^ s + (4 * √n) ^ s * n *
            ∑' j : ℕ, (j + 1 : ℝ) ^ s * (1 / 3 : ℝ) ^ j) *
          (3 ^ n * (((m + 1 : ℕ) : ℝ) ^ α)⁻¹) := by gcongr
      _ = C₁ * ((m + 1 : ℝ) ^ (α - s))⁻¹ + C₂ * ((m + 1 : ℝ) ^ α)⁻¹ := by
          rw [← hα_sub, hrpow_split]; push_cast; dsimp [C₁, C₂]; ring
  refine hsplit.trans_lt ?_
  rw [hunion, lintegral_iUnion (fun _ ↦ isOpen_interior.measurableSet)
    (fun i j hij ↦ disjoint_interior_blockCube hn1 (by omega) (by omega) (by omega))]
  exact (tsum_le_tsum hterm).trans_lt (by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      ((hsum1.mul_left C₁).add (hsum2.mul_left C₂))]
    exact ENNReal.ofReal_lt_top)

end BlockSufficiency

/-! ### 3. Essential Tubes and Critical Threshold Characterization -/

section BlockNecessity

/-- Essential tube `T_k` spanning the `2^(k+1)` same-size cubes
`Ω_{2^(k+1)}, ..., Ω_{2^(k+2)-1}`. -/
noncomputable def blockTube (m k : ℕ) : Tube m where
  l := ((2 ^ (k + 1) : ℕ) - 1 / 2) * (1 / 3 : ℝ) ^ (k + 1)
  r := √(m + 1) * (1 / 3 : ℝ) ^ (k + 1)
  hl := mul_pos (by
    have : (1 : ℝ) ≤ (2 ^ (k + 1) : ℕ) := Nat.one_le_cast.mpr (Nat.one_le_pow _ 2 (by decide))
    linarith) (by positivity)
  hr := by positivity
  origin := WithLp.toLp 2 (fun i : Fin (m + 1) ↦
    if i.1 = 0 then blockHeight (2 ^ (k + 1)) + (1 / 3 : ℝ) ^ (k + 1) / 4 else 1 / 2)
  orient := LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin (m + 1)))

/-- Cross-sectional volume constant `(unitBallVol m * (√(m + 1))^m)⁻¹` for `blockTube m k`. -/
noncomputable def blockTubeConst (m : ℕ) : ℝ := (unitBallVol m * (√(m + 1)) ^ m)⁻¹

/-- Connected component `(blockTube m k).toSet ∩ blockDomain (m + 1)` inside the `k`-th tube. -/
noncomputable def blockTubeSet (m k : ℕ) : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  (blockTube m k).toSet ∩ blockDomain (m + 1)

private lemma blockTube_localCoord_fst (m k : ℕ) (z : EuclideanSpace ℝ (Fin (m + 1))) :
    ((blockTube m k).localCoord z).1 =
      z 0 - (blockHeight (2 ^ (k + 1)) + (1 / 3 : ℝ) ^ (k + 1) / 4) := by
  rw [Tube.localCoord_apply, splitFirstEquiv_symm_fst]; dsimp [blockTube]; rfl

private lemma blockTube_localCoord_snd (m k : ℕ) (z : EuclideanSpace ℝ (Fin (m + 1)))
    (j : Fin m) : ((blockTube m k).localCoord z).2 j = z j.succ - 1 / 2 := by
  rw [Tube.localCoord_apply, splitFirstEquiv_symm_snd]; dsimp [blockTube]; rfl

private lemma blockHeight_two_pow_diff (k : ℕ) :
    blockHeight (2 ^ (k + 2)) - blockHeight (2 ^ (k + 1)) =
      (2 ^ (k + 1) : ℕ) * (1 / 3 : ℝ) ^ (k + 1) := by
  rw [blockHeight_two_pow, blockHeight_two_pow, show k + 2 = (k + 1) + 1 by omega,
    pow_succ' (2 / 3 : ℝ) (k + 1), Nat.cast_pow, Nat.cast_ofNat, ← mul_pow,
    show (2 : ℝ) * (1 / 3) = 2 / 3 by norm_num]; ring

private lemma blockTube_transverse_norm_lt {m : ℕ} {s : ℝ} (hs : 0 < s)
    {z : EuclideanSpace ℝ (Fin (m + 1))}
    (hzj : ∀ j : Fin m, 1 / 2 - s / 2 < z j.succ ∧ z j.succ < 1 / 2 + s / 2) :
    √(∑ j : Fin m, ‖z j.succ - 1 / 2‖ ^ 2) < √(m + 1) * s := by
  have hsum : ∑ j : Fin m, ‖z j.succ - 1 / 2‖ ^ 2 ≤ m * (s / 2) ^ 2 := by
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
    rw [Real.norm_eq_abs, sq_abs]; have hj := hzj j
    exact sq_le_sq' (by linarith [abs_nonneg (z j.succ - 1 / 2)]) (by linarith)
  calc √(∑ j : Fin m, ‖z j.succ - 1 / 2‖ ^ 2)
    _ ≤ √(m * (s / 2) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = √m * (s / 2) := by rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq (by positivity)]
    _ < √(m + 1) * s := by
        have hle : √(m : ℝ) ≤ √(m + 1) := Real.sqrt_le_sqrt (by linarith)
        have hpos : 0 < √(m + 1) := Real.sqrt_pos.mpr (by positivity); nlinarith

private lemma mem_blockTubeSet_iff (m k : ℕ) {z : EuclideanSpace ℝ (Fin (m + 1))} :
    z ∈ blockTubeSet m k ↔
      (blockHeight (2 ^ (k + 1)) + (1 / 3 : ℝ) ^ (k + 1) / 4 ≤ z 0 ∧
        z 0 ≤ blockHeight (2 ^ (k + 2)) - (1 / 3 : ℝ) ^ (k + 1) / 4) ∧
      ∀ j : Fin m,
        1 / 2 - (1 / 3 : ℝ) ^ (k + 1) / 2 < z j.succ ∧
        z j.succ < 1 / 2 + (1 / 3 : ℝ) ^ (k + 1) / 2 := by
  let s : ℝ := (1 / 3 : ℝ) ^ (k + 1); have hs_pos : 0 < s := by positivity
  have hspan : blockHeight (2 ^ (k + 2)) - blockHeight (2 ^ (k + 1)) =
      (2 ^ (k + 1) : ℕ) * s := blockHeight_two_pow_diff k
  have hend : blockHeight (2 ^ (k + 1)) + s / 4 + (blockTube m k).l =
      blockHeight (2 ^ (k + 2)) - s / 4 := by
    change blockHeight (2 ^ (k + 1)) + s / 4 + ((2 ^ (k + 1) : ℕ) - 1 / 2) * s = _; linarith
  constructor
  · rintro ⟨hzT, hzΩ⟩
    rw [Tube.mem_toSet, mem_Icc, blockTube_localCoord_fst] at hzT
    refine ⟨⟨by linarith [hzT.1.1], by linarith [hzT.1.2]⟩, fun j ↦ ?_⟩
    obtain ⟨U, hU_sub, hU_open, hzU⟩ := mem_interior.mp hzΩ
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open z hzU
    let δ : ℝ := min (r / 2) (s / 4); have hδ_pos : 0 < δ := lt_min (half_pos hr) (by positivity)
    have hpert : ∀ sgn ∈ ({(-1 : ℝ), 1} : Set ℝ),
        1 / 2 - s / 2 ≤ (z + (sgn * δ) • EuclideanSpace.single j.succ (1 : ℝ)) j.succ ∧
        (z + (sgn * δ) • EuclideanSpace.single j.succ (1 : ℝ)) j.succ ≤ 1 / 2 + s / 2 := by
      intro sgn hsgn; let w := z + (sgn * δ) • EuclideanSpace.single j.succ (1 : ℝ)
      have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
      have hw_ball : w ∈ ball z r := by
        rw [mem_ball, dist_eq_norm, show w - z = (sgn * δ) • EuclideanSpace.single j.succ 1 by
          dsimp [w]; module, norm_smul, Real.norm_eq_abs, abs_mul, hsgn_abs, one_mul,
          abs_of_pos hδ_pos, EuclideanSpace.norm_eq,
          Finset.sum_eq_single j.succ (fun t _ ht ↦ by simp [ht]) (by simp)]
        simp only [PiLp.single_apply, ite_true, norm_one, one_pow, Real.sqrt_one, mul_one]
        exact (min_le_left _ _).trans_lt (half_lt_self hr)
      obtain ⟨q, hq1, hwq⟩ := mem_iUnion₂.mp (hU_sub (hball hw_ball))
      have hw0 : w 0 = z 0 := by simp [w, PiLp.add_apply, PiLp.smul_apply]
      have hq_lo : blockHeight q ≤ z 0 := by
        rw [← hw0]; exact ((mem_blockCube.mp hwq 0).1 rfl).1
      have hq_hi : z 0 ≤ blockHeight (q + 1) := by
        rw [← hw0, blockHeight_succ hq1]; exact ((mem_blockCube.mp hwq 0).1 rfl).2
      have hq_ge : 2 ^ (k + 1) ≤ q := by
        by_contra! hlt
        have := (blockHeight_mono (hlt : q + 1 ≤ 2 ^ (k + 1))).trans' hq_hi; linarith
      have hq_lt : q < 2 ^ (k + 2) := by
        by_contra! hge; have := (blockHeight_mono hge).trans hq_lo; linarith
      have hwj := (mem_blockCube.mp hwq j.succ).2 (Nat.succ_ne_zero j.1)
      rwa [show blockSide q = s by simp [blockSide_def, blockLevel_eq_of_two_pow hq_ge hq_lt, s]]
        at hwj
    have hm1 := (hpert (-1) (Or.inl rfl)).1; have hp1 := (hpert 1 (Or.inr rfl)).2
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ite_true,
      mul_one, neg_mul, one_mul] at hm1 hp1
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hz0, hzj⟩
    have hT : z ∈ (blockTube m k).toSet := by
      rw [Tube.mem_toSet, mem_Icc, blockTube_localCoord_fst]
      refine ⟨⟨by linarith [hz0.1], by linarith [hz0.2]⟩, ?_⟩
      rw [mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
      simp_rw [blockTube_localCoord_snd]; exact (blockTube_transverse_norm_lt hs_pos hzj).le
    refine ⟨hT, ?_⟩
    let U : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
      openBox (fun i ↦ if i.1 = 0 then blockHeight (2 ^ (k + 1)) else 1 / 2 - s / 2)
        (fun i ↦ if i.1 = 0 then blockHeight (2 ^ (k + 2)) else 1 / 2 + s / 2)
    have hzU : z ∈ U := by
      rw [mem_openBox]; intro i; refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp only [Fin.val_zero, ↓reduceIte]; exact ⟨by linarith [hz0.1], by linarith [hz0.2]⟩
      · simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]; exact hzj j
    have hU_sub : U ⊆ ⋃ q ≥ 1, blockCube (m + 1) q := by
      intro w hw; rw [mem_openBox] at hw
      have hw0 := hw 0; simp only [Fin.val_zero, ↓reduceIte] at hw0
      have hp_le : 2 ^ (k + 1) ≤ 2 ^ (k + 2) - 1 := by
        have := Nat.one_le_pow (k + 1) 2 (by decide)
        rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]; omega
      have hex : ∃ q : ℕ, 2 ^ (k + 1) ≤ q ∧ w 0 < blockHeight (q + 1) :=
        ⟨2 ^ (k + 2) - 1, hp_le, by
          rw [Nat.sub_add_cancel (Nat.one_le_pow _ 2 (by decide))]; exact hw0.2⟩
      classical
      let q : ℕ := Nat.find hex
      have hq_spec : 2 ^ (k + 1) ≤ q ∧ w 0 < blockHeight (q + 1) := Nat.find_spec hex
      have hq1 : 1 ≤ q := (Nat.one_le_pow (k + 1) 2 (by decide)).trans hq_spec.1
      have hq_lo : blockHeight q ≤ w 0 := by
        rcases hq_spec.1.eq_or_lt with heq | hgt
        · rw [← heq]; exact hw0.1.le
        · by_contra! hlt
          exact Nat.find_min hex (Nat.sub_lt (by omega) zero_lt_one)
            ⟨by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩
      have hq_lt : q < 2 ^ (k + 2) := by
        by_contra! hge; have := (blockHeight_mono hge).trans hq_lo; linarith
      have hlev : blockLevel q = k + 1 := blockLevel_eq_of_two_pow hq_spec.1 hq_lt
      refine mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨hq1, mem_blockCube.mpr fun i ↦ ?_⟩⟩
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact ⟨fun _ ↦ ⟨hq_lo, by rw [← blockHeight_succ hq1]; exact hq_spec.2.le⟩,
          fun hne ↦ absurd rfl hne⟩
      · have hwj := hw j.succ; simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte] at hwj
        refine ⟨fun h0 ↦ absurd h0 (Nat.succ_ne_zero j.1), fun _ ↦ ?_⟩
        rw [blockSide_def, hlev]; exact ⟨hwj.1.le, hwj.2.le⟩
    exact mem_interior.mpr ⟨U, hU_sub, isOpen_openBox _ _, hzU⟩

/-- `blockTube m k` is an essential tube for `blockDomain (m + 1)` with constant
`blockTubeConst m`. -/
theorem blockTube_isEssentialTube {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    IsEssentialTube (blockDomain (m + 1)) (blockTube m k) (blockTubeSet m k)
      (blockTubeConst m) := by
  let s : ℝ := (1 / 3 : ℝ) ^ (k + 1); have hs_pos : 0 < s := by positivity
  have hspan : blockHeight (2 ^ (k + 2)) - blockHeight (2 ^ (k + 1)) =
      (2 ^ (k + 1) : ℕ) * s := blockHeight_two_pow_diff k
  have hconv : Convex ℝ (blockTubeSet m k) := by
    intro x hx y hy a b ha hb hab; rw [mem_blockTubeSet_iff] at hx hy ⊢
    have hcomb : ∀ c : ℝ, c = a * c + b * c := fun c ↦ by linear_combination -c * hab
    have hlo0 := hcomb (blockHeight (2 ^ (k + 1)) + s / 4)
    have hhi0 := hcomb (blockHeight (2 ^ (k + 2)) - s / 4)
    refine ⟨⟨?_, ?_⟩, fun j ↦ ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith [hx.1.1, hy.1.1]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith [hx.1.2, hy.1.2]
    · rcases eq_or_lt_of_le ha with rfl | hap
      · simp only [zero_add] at hab; subst hab; simpa using hy.2 j
      · rcases eq_or_lt_of_le hb with rfl | hbp
        · simp only [add_zero] at hab; subst hab; simpa using hx.2 j
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          have hlo_eq := hcomb (1 / 2 - s / 2); have hhi_eq := hcomb (1 / 2 + s / 2)
          exact ⟨by nlinarith [(hx.2 j).1, (hy.2 j).1], by nlinarith [(hx.2 j).2, (hy.2 j).2]⟩
  have h2_ge : (1 : ℝ) ≤ (2 ^ (k + 1) : ℕ) :=
    Nat.one_le_cast.mpr (Nat.one_le_pow _ 2 (by decide))
  have hne_set : (blockTubeSet m k).Nonempty :=
    ⟨(blockTube m k).origin, (mem_blockTubeSet_iff m k).mpr
      ⟨⟨le_rfl, by dsimp [blockTube]; nlinarith⟩,
        fun j ↦ by dsimp [blockTube]; constructor <;> linarith⟩⟩
  refine ⟨Subset.rfl, (hconv.isPathConnected hne_set).isConnected,
    fun C hC _ hsub ↦ Subset.antisymm hC hsub, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]; intro z hz hw; rw [Tube.mem_wall, mem_sphere, dist_zero_right] at hw
    have hnorm_lt : ‖((blockTube m k).localCoord z).2‖ < (blockTube m k).r := by
      rw [EuclideanSpace.norm_eq]; simp_rw [blockTube_localCoord_snd]
      exact blockTube_transverse_norm_lt hs_pos ((mem_blockTubeSet_iff m k).mp hz).2
    exact hnorm_lt.ne hw.2
  · dsimp [blockTubeConst]
    exact inv_pos.mpr
      (mul_pos (unitBallVol_pos m) (pow_pos (Real.sqrt_pos.mpr (by positivity)) m))
  · intro t ht
    have hslice_eq : (blockTube m k).slice (blockTubeSet m k) t =
        openBox (fun _ : Fin m ↦ -(s / 2)) (fun _ : Fin m ↦ s / 2) := by
      ext y; rw [Tube.mem_slice, mem_blockTubeSet_iff, mem_openBox]
      have heval0 : ((blockTube m k).localCoord.symm (t, y)) 0 =
          blockHeight (2 ^ (k + 1)) + s / 4 + t := by
        simp [blockTube, Tube.localCoord_symm_apply, s]
      have hevalj : ∀ j : Fin m, ((blockTube m k).localCoord.symm (t, y)) j.succ = 1 / 2 + y j :=
        fun j ↦ by simp [blockTube, Tube.localCoord_symm_apply]
      rw [heval0]; simp_rw [hevalj]; have ht2 : t ≤ ((2 ^ (k + 1) : ℕ) - 1 / 2) * s := ht.2
      exact ⟨fun h j ↦ ⟨by linarith [(h.2 j).1], by linarith [(h.2 j).2]⟩,
        fun hy ↦ ⟨⟨by linarith [ht.1], by linarith⟩,
          fun j ↦ ⟨by linarith [(hy j).1], by linarith [(hy j).2]⟩⟩⟩
    rw [hslice_eq, volume_openBox]
    have hterm : s / 2 - -(s / 2) = s := by ring
    simp only [hterm, Finset.prod_const, Finset.card_fin, ← ENNReal.ofReal_pow hs_pos.le m]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have hpos : unitBallVol m * (√(m + 1)) ^ m ≠ 0 :=
      (mul_pos (unitBallVol_pos m) (pow_pos (Real.sqrt_pos.mpr (by positivity)) m)).ne'
    dsimp [blockTubeConst, blockTube, s]
    rw [mul_pow, ← mul_assoc, mul_assoc (unitBallVol m * (√(m + 1)) ^ m)⁻¹
      (unitBallVol m) ((√(m + 1)) ^ m), inv_mul_cancel₀ hpos, one_mul]

/-- When `s ≥ (m + 1) log₂ 3 - 1`, `blockDomain (m + 1)` is not `L^s`-averaging. -/
theorem not_isLsAveraging_blockDomain {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs : 1 ≤ s)
    (hs_ge : ((m + 1 : ℕ) : ℝ) * (Real.log 3 / Real.log 2) - 1 ≤ s) :
    ¬ IsLsAveraging (volume : Measure (EuclideanSpace ℝ (Fin (m + 1))))
      (blockDomain (m + 1)) s := by
  have hdisj : Pairwise fun k₁ k₂ ↦ Disjoint (blockTubeSet m k₁) (blockTubeSet m k₂) := by
    intro k₁ k₂ hne; rw [Set.disjoint_left]; intro z hz1 hz2
    have h1 := ((mem_blockTubeSet_iff m k₁).mp hz1).1
    have h2 := ((mem_blockTubeSet_iff m k₂).mp hz2).1
    have hp1 : (0 : ℝ) < (1 / 3 : ℝ) ^ (k₁ + 1) := by positivity
    have hp2 : (0 : ℝ) < (1 / 3 : ℝ) ^ (k₂ + 1) := by positivity
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := blockHeight_mono
        (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : k₁ + 2 ≤ k₂ + 1)); linarith
    · have := blockHeight_mono
        (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : k₂ + 2 ≤ k₁ + 1)); linarith
  refine not_isLsAveraging_of_essentialTubes hm (isOpen_blockDomain (m + 1))
    (isConnected_blockDomain (by omega)) (isBounded_blockDomain (m + 1))
    (blockDomain_compl_nonempty (by omega)) hs (blockTube m) (blockTubeSet m)
    (fun _ ↦ blockTubeConst m) (blockTube_isEssentialTube hm) hdisj ?_
  intro hsum
  have hsq_pos : 0 < √(m + 1) := Real.sqrt_pos.mpr (by positivity)
  have hc_pos : 0 < blockTubeConst m :=
    inv_pos.mpr (mul_pos (unitBallVol_pos m) (pow_pos hsq_pos m))
  let C_low : ℝ := blockTubeConst m * (√(m + 1)) ^ (m + 1) * (3 / (4 * √(m + 1))) ^ (s + 1)
  have hC_pos : 0 < C_low :=
    mul_pos (mul_pos hc_pos (pow_pos hsq_pos (m + 1))) (Real.rpow_pos_of_pos (by positivity) _)
  have hbase_ge : (1 : ℝ) ≤ 2 ^ (s + 1) / 3 ^ (m + 1) := by
    rw [one_le_div (by positivity : (0 : ℝ) < 3 ^ (m + 1))]
    calc (3 : ℝ) ^ (m + 1)
      _ = ((2 : ℝ) ^ (Real.log 3 / Real.log 2)) ^ ((m + 1 : ℕ) : ℝ) := by
          rw [← Real.logb, Real.rpow_logb zero_lt_two (by norm_num) (by norm_num),
            Real.rpow_natCast]
      _ = (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (Real.log 3 / Real.log 2)) := by
          rw [← Real.rpow_mul zero_le_two, mul_comm]
      _ ≤ (2 : ℝ) ^ (s + 1) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have hterm_ge : ∀ k : ℕ, C_low ≤
      blockTubeConst m * (blockTube m k).r ^ (m + 1) *
        ((blockTube m k).l / (blockTube m k).r) ^ (s + 1) := by
    intro k; have h3_pos : (0 : ℝ) < (1 / 3 : ℝ) ^ (k + 1) := by positivity
    have hl_ge : (3 / 4 : ℝ) * (2 / 3 : ℝ) ^ (k + 1) ≤ (blockTube m k).l := by
      dsimp [blockTube]
      have h2k : (2 : ℝ) ≤ (2 ^ (k + 1) : ℕ) := by
        exact_mod_cast (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ k + 1))
      calc (3 / 4 : ℝ) * (2 / 3 : ℝ) ^ (k + 1)
        _ = ((3 / 4 : ℝ) * (2 ^ (k + 1) : ℕ)) * (1 / 3 : ℝ) ^ (k + 1) := by
            rw [Nat.cast_pow, Nat.cast_ofNat, mul_assoc, ← mul_pow]; norm_num
        _ ≤ ((2 ^ (k + 1) : ℕ) - 1 / 2) * (1 / 3 : ℝ) ^ (k + 1) :=
            mul_le_mul_of_nonneg_right (by linarith) h3_pos.le
    have hratio : (3 / (4 * √(m + 1))) * (2 : ℝ) ^ (k + 1) ≤
        (blockTube m k).l / (blockTube m k).r := by
      rw [le_div_iff₀ (blockTube m k).hr]; refine hl_ge.trans' (le_of_eq ?_); dsimp [blockTube]
      rw [show (2 / 3 : ℝ) ^ (k + 1) = (2 : ℝ) ^ (k + 1) * (1 / 3 : ℝ) ^ (k + 1) by
        rw [← mul_pow]; norm_num]; field_simp
    have hrpow_ratio : (3 / (4 * √(m + 1))) ^ (s + 1) * ((2 : ℝ) ^ (s + 1)) ^ (k + 1) ≤
        ((blockTube m k).l / (blockTube m k).r) ^ (s + 1) := by
      calc (3 / (4 * √(m + 1))) ^ (s + 1) * ((2 : ℝ) ^ (s + 1)) ^ (k + 1)
        _ = (3 / (4 * √(m + 1))) ^ (s + 1) * ((2 : ℝ) ^ (k + 1)) ^ (s + 1) := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ (s + 1)) (k + 1), ← Real.rpow_mul zero_le_two,
              ← Real.rpow_natCast (2 : ℝ) (k + 1), ← Real.rpow_mul zero_le_two]; congr 2; ring
        _ = ((3 / (4 * √(m + 1))) * (2 : ℝ) ^ (k + 1)) ^ (s + 1) :=
            (Real.mul_rpow (by positivity) (by positivity)).symm
        _ ≤ ((blockTube m k).l / (blockTube m k).r) ^ (s + 1) :=
            Real.rpow_le_rpow (by positivity) hratio (by linarith)
    have hr_pow : (blockTube m k).r ^ (m + 1) =
        (√(m + 1)) ^ (m + 1) * ((1 / 3 : ℝ) ^ (m + 1)) ^ (k + 1) := by
      dsimp [blockTube]; rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (k + 1) (m + 1)]
    calc C_low
      _ ≤ C_low * ((2 : ℝ) ^ (s + 1) / 3 ^ (m + 1)) ^ (k + 1) :=
          le_mul_of_one_le_right hC_pos.le (one_le_pow₀ hbase_ge)
      _ = blockTubeConst m * ((√(m + 1)) ^ (m + 1) * ((1 / 3 : ℝ) ^ (m + 1)) ^ (k + 1)) *
            ((3 / (4 * √(m + 1))) ^ (s + 1) * ((2 : ℝ) ^ (s + 1)) ^ (k + 1)) := by
          dsimp [C_low]
          rw [show ((1 / 3 : ℝ) ^ (m + 1)) = ((3 : ℝ) ^ (m + 1))⁻¹ by rw [one_div_pow, one_div]]
          generalize (3 : ℝ) ^ (m + 1) = u; simp only [div_eq_mul_inv, inv_pow]; ring
      _ ≤ blockTubeConst m * (blockTube m k).r ^ (m + 1) *
            ((blockTube m k).l / (blockTube m k).r) ^ (s + 1) := by rw [hr_pow]; gcongr
  obtain ⟨k, hk⟩ := (hsum.tendsto_atTop_zero.eventually (gt_mem_nhds hC_pos)).exists
  linarith [hterm_ge k]

/-- For every dimension `n ≥ 2` and exponent `s ≥ 1`, the triadic block tower domain
`blockDomain n` is `L^s`-averaging if and only if `s < n log₂ 3 - 1`. -/
theorem isLsAveraging_blockDomain_iff {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 1 ≤ s) :
    IsLsAveraging (volume : Measure (EuclideanSpace ℝ (Fin n))) (blockDomain n) s ↔
      s < (n : ℝ) * (Real.log 3 / Real.log 2) - 1 := by
  refine ⟨fun havg ↦ ?_, isLsAveraging_blockDomain hn hs⟩
  by_contra! hge
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact not_isLsAveraging_blockDomain (by omega) hs hge havg

end BlockNecessity

end Papers.arxiv_2207_08039

end
