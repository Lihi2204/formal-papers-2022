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

public import Papers.arxiv_2207_08039.Basic

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Triadic Block Tower Geometry for `arXiv:2207.08039v1`

Definition and basic geometric, topological, and measure-theoretic properties of the triadic
block tower domain `blockDomain n` in `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`), formalized under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2207_08039.blockLevel`, `Papers.arxiv_2207_08039.blockSide`,
  `Papers.arxiv_2207_08039.blockHeight`: level `⌊log₂ m⌋`, side length `3 ^ (-blockLevel m)`,
  and base vertical coordinate `blockHeight m < 3` of the `m`-th block.
* `Papers.arxiv_2207_08039.blockCube`, `Papers.arxiv_2207_08039.blockInteriorCube`,
  `Papers.arxiv_2207_08039.blockCenter`, `Papers.arxiv_2207_08039.blockBasepoint`,
  `Papers.arxiv_2207_08039.blockConnector`, `Papers.arxiv_2207_08039.blockDomain`:
  closed and open tower blocks, centers, inter-block connectors, and the block domain `Ω`.
* `Papers.arxiv_2207_08039.isOpen_blockDomain`,
  `Papers.arxiv_2207_08039.isBounded_blockDomain`,
  `Papers.arxiv_2207_08039.blockDomain_compl_nonempty`,
  `Papers.arxiv_2207_08039.isConnected_blockDomain`,
  `Papers.arxiv_2207_08039.volume_blockDomain_sdiff_interior_eq_zero`:
  domain properties and null-measure decomposition into block interiors.

## Source correspondence

* Section 6 (, `domains.tex` lines
  751–776, 825): construction of the block tower domain $\Omega$ and null-measure interface.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Module Set TauCeti Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2207_08039

/-! ### 1. Triadic Tower Parameters -/

section TriadicTowerParameters

/-- Binary logarithm level `⌊log₂ m⌋` of the `m`-th block (`2^j ≤ m < 2^(j+1)` for `m ≥ 1`). -/
def blockLevel (m : ℕ) : ℕ := Nat.log 2 m

/-- Definitional unfolding of `blockLevel`. -/
theorem blockLevel_def (m : ℕ) : blockLevel m = Nat.log 2 m := rfl

@[simp, grind =]
theorem blockLevel_one : blockLevel 1 = 0 := by simp [blockLevel]

@[simp, grind =]
theorem blockLevel_two_pow (j : ℕ) : blockLevel (2 ^ j) = j := by simp [blockLevel]

theorem blockLevel_mono {a b : ℕ} (h : a ≤ b) : blockLevel a ≤ blockLevel b :=
  Nat.log_mono_right h

theorem two_pow_blockLevel_le {m : ℕ} (hm : 1 ≤ m) : 2 ^ blockLevel m ≤ m :=
  Nat.pow_log_le_self 2 (by omega)

theorem lt_two_pow_blockLevel_succ (m : ℕ) : m < 2 ^ (blockLevel m + 1) :=
  Nat.lt_pow_succ_log_self (by decide) m

theorem blockLevel_eq_of_two_pow {j m : ℕ} (hlo : 2 ^ j ≤ m) (hhi : m < 2 ^ (j + 1)) :
    blockLevel m = j := by
  have hm : m ≠ 0 := by have := Nat.pow_pos (by decide : 0 < 2) (n := j); omega
  exact le_antisymm (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow hm hhi))
    (Nat.le_log_of_pow_le (by decide) hlo)

theorem blockLevel_succ_eq_or {m : ℕ} (hm : 1 ≤ m) :
    blockLevel (m + 1) = blockLevel m ∨ blockLevel (m + 1) = blockLevel m + 1 := by
  have hlo : 2 ^ blockLevel m ≤ m + 1 := (two_pow_blockLevel_le hm).trans (Nat.le_succ m)
  rcases Nat.lt_or_eq_of_le (lt_two_pow_blockLevel_succ m) with hlt | heq
  · exact Or.inl (blockLevel_eq_of_two_pow hlo hlt)
  · rw [Nat.succ_eq_add_one] at heq
    exact Or.inr (by rw [heq, blockLevel_two_pow])

/-- Side length `3 ^ (-blockLevel m)` of the `m`-th block. -/
noncomputable def blockSide (m : ℕ) : ℝ := (1 / 3 : ℝ) ^ blockLevel m

/-- Definitional unfolding of `blockSide`. -/
theorem blockSide_def (m : ℕ) : blockSide m = (1 / 3 : ℝ) ^ blockLevel m := rfl

theorem blockSide_pos (m : ℕ) : 0 < blockSide m := by rw [blockSide_def]; positivity

theorem blockSide_le_one (m : ℕ) : blockSide m ≤ 1 := by
  rw [blockSide_def]; exact pow_le_one₀ (by norm_num) (by norm_num)

@[simp, grind =]
theorem blockSide_one : blockSide 1 = 1 := by simp [blockSide]

@[simp, grind =]
theorem blockSide_two_pow (j : ℕ) : blockSide (2 ^ j) = (1 / 3 : ℝ) ^ j := by simp [blockSide]

theorem blockSide_antitone {a b : ℕ} (h : a ≤ b) : blockSide b ≤ blockSide a := by
  rw [blockSide_def, blockSide_def]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (blockLevel_mono h)

theorem blockSide_succ_le (m : ℕ) : blockSide (m + 1) ≤ blockSide m :=
  blockSide_antitone (Nat.le_succ m)

theorem blockSide_succ_of_eq {m : ℕ} (h : blockLevel (m + 1) = blockLevel m) :
    blockSide (m + 1) = blockSide m := by simp [blockSide_def, h]

theorem blockSide_succ_of_succ {m : ℕ} (h : blockLevel (m + 1) = blockLevel m + 1) :
    blockSide (m + 1) = blockSide m / 3 := by
  rw [blockSide_def, blockSide_def, h, pow_succ]; ring

/-- Base vertical coordinate `∑ k ∈ Ico 1 m, blockSide k` of the `m`-th block. -/
noncomputable def blockHeight (m : ℕ) : ℝ := ∑ k ∈ Finset.Ico 1 m, blockSide k

/-- Definitional unfolding of `blockHeight`. -/
theorem blockHeight_def (m : ℕ) : blockHeight m = ∑ k ∈ Finset.Ico 1 m, blockSide k := rfl

@[simp, grind =]
theorem blockHeight_zero : blockHeight 0 = 0 := by simp [blockHeight]

@[simp, grind =]
theorem blockHeight_one : blockHeight 1 = 0 := by simp [blockHeight]

theorem blockHeight_succ {m : ℕ} (hm : 1 ≤ m) :
    blockHeight (m + 1) = blockHeight m + blockSide m := by
  rw [blockHeight_def, blockHeight_def, Finset.sum_Ico_succ_top hm]

theorem blockHeight_nonneg (m : ℕ) : 0 ≤ blockHeight m :=
  Finset.sum_nonneg fun k _ ↦ (blockSide_pos k).le

theorem blockHeight_mono {a b : ℕ} (h : a ≤ b) : blockHeight a ≤ blockHeight b := by
  rw [blockHeight_def, blockHeight_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right h)
    fun k _ _ ↦ (blockSide_pos k).le

theorem blockHeight_strictMono {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    blockHeight a < blockHeight b := by
  have hstep : blockHeight a < blockHeight (a + 1) := by
    rw [blockHeight_succ ha]; linarith [blockSide_pos a]
  exact hstep.trans_le (blockHeight_mono hab)

/-- Exact closed form `blockHeight (2 ^ j) = 3 * (1 - (2 / 3 : ℝ) ^ j)` for `j : ℕ`. -/
theorem blockHeight_two_pow (j : ℕ) : blockHeight (2 ^ j) = 3 * (1 - (2 / 3 : ℝ) ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
    have h2 : 2 ^ j ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ j)
    rw [blockHeight_def, ← Finset.sum_Ico_consecutive _ h1 h2, ← blockHeight_def, ih]
    have hcongr : ∑ k ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), blockSide k =
        ∑ _k ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (1 / 3 : ℝ) ^ j :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [Finset.mem_Ico] at hk
        rw [blockSide_def, blockLevel_eq_of_two_pow hk.1 hk.2]
    rw [hcongr, Finset.sum_const, Nat.card_Ico, show 2 ^ (j + 1) - 2 ^ j = 2 ^ j by
      rw [pow_succ]; omega, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow,
      show (2 : ℝ) * (1 / 3) = 2 / 3 by norm_num, pow_succ (2 / 3 : ℝ) j]
    ring

theorem blockHeight_lt_three (m : ℕ) : blockHeight m < 3 := by
  have hle := blockHeight_mono (lt_two_pow_blockLevel_succ m).le
  rw [blockHeight_two_pow] at hle
  have hp : (0 : ℝ) < (2 / 3 : ℝ) ^ (blockLevel m + 1) := by positivity
  linarith

theorem exists_blockHeight_gt {y : ℝ} (hy : y < 3) : ∃ m ≥ 1, y < blockHeight m := by
  have hpow :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 / 3 : ℝ)) (by norm_num) (by norm_num)
  have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).const_mul 3
  rw [sub_zero, mul_one] at hlim
  obtain ⟨j, hj⟩ := ((hlim.congr fun j ↦ (blockHeight_two_pow j).symm).eventually
    (lt_mem_nhds hy)).exists
  exact ⟨2 ^ j, Nat.one_le_pow j 2 (by decide), hj⟩

end TriadicTowerParameters

/-! ### 2. Block Cubes, Connectors, and Domain Properties -/

section BlockDomainGeometry

private lemma convex_openBox {n : ℕ} (a b : Fin n → ℝ) : Convex ℝ (openBox a b) := by
  intro x hx y hy c d hc hd hcd i
  rcases eq_or_lt_of_le hc with rfl | hcp
  · simp only [zero_add] at hcd; subst hcd; simpa using hy i
  · rcases eq_or_lt_of_le hd with rfl | hdp
    · simp only [add_zero] at hcd; subst hcd; simpa using hx i
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have ha : a i = c * a i + d * a i := by linear_combination -(a i) * hcd
      have hb : b i = c * b i + d * b i := by linear_combination -(b i) * hcd
      exact ⟨by
          linarith [mul_lt_mul_of_pos_left (hx i).1 hcp, mul_lt_mul_of_pos_left (hy i).1 hdp],
        by linarith [mul_lt_mul_of_pos_left (hx i).2 hcp, mul_lt_mul_of_pos_left (hy i).2 hdp]⟩

private lemma interior_closedBox {n : ℕ} (a b : Fin n → ℝ) :
    interior (closedBox a b) = openBox a b := by
  refine Subset.antisymm ?_ (interior_maximal (openBox_subset_closedBox a b) (isOpen_openBox a b))
  intro z hz i
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  have he_norm : ∀ v : ℝ, ‖v • (EuclideanSpace.single i (1 : ℝ))‖ = |v| := fun v ↦ by
    rw [norm_smul, Real.norm_eq_abs, EuclideanSpace.norm_eq]
    have hs : ∑ k : Fin n, ‖(EuclideanSpace.single i (1 : ℝ)) k‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk]) (by simp)]; simp
    rw [hs, Real.sqrt_one, mul_one]
  have hp := (mem_closedBox.mp (interior_subset (hball (by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, he_norm, abs_of_pos (half_pos hr)]
    exact half_lt_self hr)))) i
  have hm := (mem_closedBox.mp (interior_subset (hball (by
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, he_norm, abs_of_pos (half_pos hr)]
    exact half_lt_self hr)))) i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.single_apply, ite_true, mul_one] at hp hm
  exact ⟨by linarith, by linarith⟩

/-- Lower endpoint function of the `m`-th block cube in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def blockLower (n m : ℕ) : Fin n → ℝ :=
  fun i ↦ if i.1 = 0 then blockHeight m else 1 / 2 - blockSide m / 2

@[simp, grind =]
theorem blockLower_apply (n m : ℕ) (i : Fin n) :
    blockLower n m i = if i.1 = 0 then blockHeight m else 1 / 2 - blockSide m / 2 := rfl

/-- Upper endpoint function of the `m`-th block cube in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def blockUpper (n m : ℕ) : Fin n → ℝ :=
  fun i ↦ if i.1 = 0 then blockHeight m + blockSide m else 1 / 2 + blockSide m / 2

@[simp, grind =]
theorem blockUpper_apply (n m : ℕ) (i : Fin n) :
    blockUpper n m i = if i.1 = 0 then blockHeight m + blockSide m else 1 / 2 + blockSide m / 2 :=
  rfl

private lemma mem_axisBox_iff {n : ℕ} (a₀ b₀ a₁ b₁ : ℝ) {z : EuclideanSpace ℝ (Fin n)} :
    (∀ i : Fin n, (if i.1 = 0 then a₀ else a₁) ≤ z i ∧
        z i ≤ (if i.1 = 0 then b₀ else b₁)) ↔
      ∀ i : Fin n, (i.1 = 0 → a₀ ≤ z i ∧ z i ≤ b₀) ∧ (i.1 ≠ 0 → a₁ ≤ z i ∧ z i ≤ b₁) :=
  forall_congr' fun i ↦ by by_cases hi : i.1 = 0 <;> simp [hi]

private lemma mem_openAxisBox_iff {n : ℕ} (a₀ b₀ a₁ b₁ : ℝ) {z : EuclideanSpace ℝ (Fin n)} :
    (∀ i : Fin n, (if i.1 = 0 then a₀ else a₁) < z i ∧
        z i < (if i.1 = 0 then b₀ else b₁)) ↔
      ∀ i : Fin n, (i.1 = 0 → a₀ < z i ∧ z i < b₀) ∧ (i.1 ≠ 0 → a₁ < z i ∧ z i < b₁) :=
  forall_congr' fun i ↦ by by_cases hi : i.1 = 0 <;> simp [hi]

/-- Closed `m`-th block cube in the triadic tower (`m ≥ 1`). -/
noncomputable def blockCube (n m : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  closedBox (blockLower n m) (blockUpper n m)

/-- Definitional unfolding of `blockCube`. -/
theorem blockCube_def (n m : ℕ) :
    blockCube n m = closedBox (blockLower n m) (blockUpper n m) := rfl

@[simp, grind =]
theorem mem_blockCube {n m : ℕ} {z : EuclideanSpace ℝ (Fin n)} :
    z ∈ blockCube n m ↔ ∀ i : Fin n,
      (i.1 = 0 → blockHeight m ≤ z i ∧ z i ≤ blockHeight m + blockSide m) ∧
      (i.1 ≠ 0 → 1 / 2 - blockSide m / 2 ≤ z i ∧ z i ≤ 1 / 2 + blockSide m / 2) :=
  (mem_closedBox (a := blockLower n m) (b := blockUpper n m)).trans (mem_axisBox_iff _ _ _ _)

theorem isClosed_blockCube (n m : ℕ) : IsClosed (blockCube n m) := isClosed_closedBox _ _

/-- Open `m`-th block cube in the triadic tower (`m ≥ 1`). -/
noncomputable def blockInteriorCube (n m : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  openBox (blockLower n m) (blockUpper n m)

/-- Definitional unfolding of `blockInteriorCube`. -/
theorem blockInteriorCube_def (n m : ℕ) :
    blockInteriorCube n m = openBox (blockLower n m) (blockUpper n m) := rfl

@[simp, grind =]
theorem mem_blockInteriorCube {n m : ℕ} {z : EuclideanSpace ℝ (Fin n)} :
    z ∈ blockInteriorCube n m ↔ ∀ i : Fin n,
      (i.1 = 0 → blockHeight m < z i ∧ z i < blockHeight m + blockSide m) ∧
      (i.1 ≠ 0 → 1 / 2 - blockSide m / 2 < z i ∧ z i < 1 / 2 + blockSide m / 2) :=
  (mem_openBox (a := blockLower n m) (b := blockUpper n m)).trans (mem_openAxisBox_iff _ _ _ _)

theorem interior_blockCube_eq (n m : ℕ) : interior (blockCube n m) = blockInteriorCube n m :=
  interior_closedBox (blockLower n m) (blockUpper n m)

theorem isOpen_blockInteriorCube (n m : ℕ) : IsOpen (blockInteriorCube n m) :=
  isOpen_openBox _ _

theorem volume_interior_blockCube (n m : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))) (interior (blockCube n m)) =
      ENNReal.ofReal (blockSide m ^ n) := by
  rw [interior_blockCube_eq, blockInteriorCube_def, volume_openBox]
  have hterm : ∀ i : Fin n, blockUpper n m i - blockLower n m i = blockSide m := fun i ↦ by
    dsimp [blockLower, blockUpper]; split_ifs <;> ring
  simp_rw [hterm, Finset.prod_const, Finset.card_fin]
  exact (ENNReal.ofReal_pow (blockSide_pos m).le n).symm

/-- Center point of the `m`-th block cube `blockCube n m`. -/
noncomputable def blockCenter (n m : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ if i.1 = 0 then blockHeight m + blockSide m / 2 else 1 / 2)

/-- Definitional unfolding of `blockCenter`. -/
theorem blockCenter_def (n m : ℕ) : blockCenter n m =
    WithLp.toLp 2 (fun i ↦ if i.1 = 0 then blockHeight m + blockSide m / 2 else 1 / 2) := rfl

@[simp, grind =]
theorem blockCenter_apply (n m : ℕ) (i : Fin n) :
    blockCenter n m i = if i.1 = 0 then blockHeight m + blockSide m / 2 else 1 / 2 := rfl

theorem blockCenter_mem_interior_blockCube (n m : ℕ) :
    blockCenter n m ∈ interior (blockCube n m) := by
  rw [interior_blockCube_eq, mem_blockInteriorCube]; intro i; have hs := blockSide_pos m
  exact ⟨fun hi ↦ by simp only [blockCenter_apply, hi, ↓reduceIte]; constructor <;> linarith,
    fun hi ↦ by simp only [blockCenter_apply, hi, ↓reduceIte]; constructor <;> linarith⟩

theorem isConnected_interior_blockCube (n m : ℕ) : IsConnected (interior (blockCube n m)) := by
  rw [interior_blockCube_eq, blockInteriorCube_def]
  refine ((convex_openBox _ _).isPathConnected ⟨blockCenter n m, ?_⟩).isConnected
  rw [← blockInteriorCube_def, ← interior_blockCube_eq]
  exact blockCenter_mem_interior_blockCube n m

/-- Basepoint `blockCenter n 1 = (1/2, ..., 1/2)` in the first block cube. -/
noncomputable def blockBasepoint (n : ℕ) : EuclideanSpace ℝ (Fin n) := blockCenter n 1

/-- Definitional unfolding of `blockBasepoint`. -/
theorem blockBasepoint_def (n : ℕ) : blockBasepoint n = blockCenter n 1 := rfl

@[simp, grind =]
theorem blockBasepoint_apply (n : ℕ) (i : Fin n) : blockBasepoint n i = 1 / 2 := by
  rw [blockBasepoint_def, blockCenter_apply]; split_ifs <;> simp

/-- The triadic block tower domain `Ω = interior (⋃ m ≥ 1, blockCube n m)`. -/
noncomputable def blockDomain (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  interior (⋃ m ≥ 1, blockCube n m)

/-- Definitional unfolding of `blockDomain`. -/
theorem blockDomain_def (n : ℕ) : blockDomain n = interior (⋃ m ≥ 1, blockCube n m) := rfl

/-- `blockDomain n` is open. -/
theorem isOpen_blockDomain (n : ℕ) : IsOpen (blockDomain n) := isOpen_interior

theorem interior_blockCube_subset_blockDomain {n m : ℕ} (hm : 1 ≤ m) :
    interior (blockCube n m) ⊆ blockDomain n :=
  interior_mono (subset_iUnion_of_subset m (subset_iUnion_of_subset hm Subset.rfl))

theorem blockCenter_mem_blockDomain {n m : ℕ} (hm : 1 ≤ m) :
    blockCenter n m ∈ blockDomain n :=
  interior_blockCube_subset_blockDomain hm (blockCenter_mem_interior_blockCube n m)

/-- `blockBasepoint n` belongs to `blockDomain n`. -/
theorem blockBasepoint_mem_blockDomain (n : ℕ) : blockBasepoint n ∈ blockDomain n :=
  blockCenter_mem_blockDomain le_rfl

/-- `blockDomain n` is nonempty. -/
theorem blockDomain_nonempty (n : ℕ) : (blockDomain n).Nonempty :=
  ⟨blockBasepoint n, blockBasepoint_mem_blockDomain n⟩

theorem blockDomain_subset_boundingBox (n : ℕ) :
    blockDomain n ⊆ openBox (fun _ ↦ 0) (fun i ↦ if i.1 = 0 then 3 else 1) := by
  have hsub : (⋃ m ≥ 1, blockCube n m) ⊆
      closedBox (fun _ ↦ 0) (fun i ↦ if i.1 = 0 then 3 else 1) :=
    iUnion₂_subset fun m hm z hz i ↦ by
      have hzi := mem_blockCube.mp hz i
      by_cases hi : i.1 = 0
      · simp only [hi, ↓reduceIte]; have h1 := hzi.1 hi
        have hlt := blockHeight_lt_three (m + 1); rw [blockHeight_succ hm] at hlt
        exact ⟨(blockHeight_nonneg m).trans h1.1, h1.2.trans hlt.le⟩
      · simp only [hi, ↓reduceIte]; have h2 := hzi.2 hi; have hs1 := blockSide_le_one m
        exact ⟨by linarith, by linarith⟩
  simpa only [← blockDomain_def, interior_closedBox] using interior_mono hsub

/-- `blockDomain n` is bounded (contained in `[0, 3] × [0, 1]^(n-1)`). -/
theorem isBounded_blockDomain (n : ℕ) : Bornology.IsBounded (blockDomain n) := by
  refine isBounded_iff_forall_norm_le.2 ⟨3 * √n, fun z hz ↦ ?_⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈
      closedBox (fun _ : Fin n ↦ (0 : ℝ)) (fun i ↦ if i.1 = 0 then 3 else 1) := fun i ↦ by
    simp only [PiLp.zero_apply]; split_ifs <;> norm_num
  have hdist := dist_le_of_mem_closedBox (L := 3) (by norm_num)
    (fun i ↦ by split_ifs <;> norm_num)
    (openBox_subset_closedBox _ _ (blockDomain_subset_boundingBox n hz)) h0
  simpa only [dist_zero_right, mul_comm (√n) 3] using hdist

/-- For `1 ≤ n`, `(blockDomain n)ᶜ` is nonempty. -/
theorem blockDomain_compl_nonempty {n : ℕ} (hn : 1 ≤ n) : (blockDomain n)ᶜ.Nonempty := by
  refine ⟨0, fun h ↦ ?_⟩
  have hmem := mem_openBox.mp (blockDomain_subset_boundingBox n h) ⟨0, hn⟩
  simp only [PiLp.zero_apply] at hmem; exact lt_irrefl 0 hmem.1

/-- Open connector box bridging `interior (blockCube n m)` and `interior (blockCube n (m + 1))`.
-/
noncomputable def blockConnector (n m : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  openBox (fun i ↦ if i.1 = 0 then blockHeight m else 1 / 2 - blockSide (m + 1) / 2)
    (fun i ↦ if i.1 = 0 then blockHeight (m + 2) else 1 / 2 + blockSide (m + 1) / 2)

/-- Definitional unfolding of `blockConnector`. -/
theorem blockConnector_def (n m : ℕ) :
    blockConnector n m =
      openBox (fun i ↦ if i.1 = 0 then blockHeight m else 1 / 2 - blockSide (m + 1) / 2)
        (fun i ↦ if i.1 = 0 then blockHeight (m + 2) else 1 / 2 + blockSide (m + 1) / 2) :=
  rfl

@[simp, grind =]
theorem mem_blockConnector {n m : ℕ} {z : EuclideanSpace ℝ (Fin n)} :
    z ∈ blockConnector n m ↔
      ∀ i : Fin n,
        (i.1 = 0 → blockHeight m < z i ∧ z i < blockHeight (m + 2)) ∧
        (i.1 ≠ 0 →
          1 / 2 - blockSide (m + 1) / 2 < z i ∧ z i < 1 / 2 + blockSide (m + 1) / 2) :=
  (mem_openBox (a := fun i ↦ if i.1 = 0 then blockHeight m else 1 / 2 - blockSide (m + 1) / 2)
    (b := fun i ↦ if i.1 = 0 then blockHeight (m + 2) else 1 / 2 + blockSide (m + 1) / 2)).trans
    (mem_openAxisBox_iff _ _ _ _)

theorem blockConnector_subset_blockDomain {n m : ℕ} (hm : 1 ≤ m) :
    blockConnector n m ⊆ blockDomain n := by
  refine interior_maximal (fun z hz ↦ ?_) (isOpen_openBox _ _)
  rw [mem_blockConnector] at hz
  by_cases hle : ∃ i : Fin n, i.1 = 0 ∧ z i ≤ blockHeight (m + 1)
  · refine mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨hm, mem_blockCube.mpr fun i ↦ ⟨fun hi ↦ ?_, ?_⟩⟩⟩
    · obtain ⟨i₀, hi₀, hle₀⟩ := hle
      have hi_eq : i = i₀ := Fin.ext (hi.trans hi₀.symm)
      rw [← blockHeight_succ hm, hi_eq]; exact ⟨(hi_eq ▸ ((hz i).1 hi).1).le, hle₀⟩
    · intro hi; have := blockSide_succ_le m
      exact ⟨by linarith [((hz i).2 hi).1], by linarith [((hz i).2 hi).2]⟩
  · refine mem_iUnion.mpr ⟨m + 1, mem_iUnion.mpr ⟨Nat.le_succ_of_le hm, mem_blockCube.mpr
      fun i ↦ ⟨fun hi ↦ ?_, fun hi ↦ ⟨((hz i).2 hi).1.le, ((hz i).2 hi).2.le⟩⟩⟩⟩
    push Not at hle; rw [← blockHeight_succ (Nat.le_succ_of_le hm)]
    exact ⟨(hle i hi).le, ((hz i).1 hi).2.le⟩

theorem blockCenter_mem_blockConnector {n m : ℕ} (hm : 1 ≤ m) :
    blockCenter n m ∈ blockConnector n m := by
  rw [mem_blockConnector]; intro i
  have hs := blockSide_pos m; have hs1 := blockSide_pos (m + 1)
  have h1 := blockHeight_succ hm; have h2 := blockHeight_succ (Nat.le_succ_of_le hm)
  exact ⟨fun hi ↦ by simp only [blockCenter_apply, hi, ↓reduceIte]; constructor <;> linarith,
    fun hi ↦ by simp only [blockCenter_apply, hi, ↓reduceIte]; constructor <;> linarith⟩

theorem blockCenter_succ_mem_blockConnector {n m : ℕ} (hm : 1 ≤ m) :
    blockCenter n (m + 1) ∈ blockConnector n m := by
  rw [mem_blockConnector]; intro i
  have hs := blockSide_pos m; have hs1 := blockSide_pos (m + 1)
  have h1 := blockHeight_succ hm; have h2 := blockHeight_succ (Nat.le_succ_of_le hm)
  exact ⟨fun hi ↦ by simp only [blockCenter_apply, hi, ↓reduceIte]; constructor <;> linarith,
    fun hi ↦ by simp only [blockCenter_apply, hi, ↓reduceIte]; constructor <;> linarith⟩

private lemma eq_of_mem_blockCube_between {n q m : ℕ} {hn : 1 ≤ n} {w : EuclideanSpace ℝ (Fin n)}
    (hq1 : 1 ≤ q) (hwq : w ∈ blockCube n q) (hlo : blockHeight m < w ⟨0, hn⟩)
    (hhi : w ⟨0, hn⟩ < blockHeight (m + 1)) : q = m := by
  have hq_lo : blockHeight q ≤ w ⟨0, hn⟩ := ((mem_blockCube.mp hwq ⟨0, hn⟩).1 rfl).1
  have hq_hi : w ⟨0, hn⟩ ≤ blockHeight (q + 1) := by
    rw [blockHeight_succ hq1]; exact ((mem_blockCube.mp hwq ⟨0, hn⟩).1 rfl).2
  have hge : m ≤ q := by by_contra! hlt; linarith [blockHeight_mono (hlt : q + 1 ≤ m)]
  have hle : q ≤ m := by by_contra! hlt; linarith [blockHeight_mono (hlt : m + 1 ≤ q)]
  exact le_antisymm hle hge

private lemma blockDomain_subset_union_interior_and_connectors {n : ℕ} (hn : 1 ≤ n) :
    blockDomain n ⊆ (⋃ m ≥ 1, interior (blockCube n m)) ∪ (⋃ m ≥ 1, blockConnector n m) := by
  classical
  intro z hz
  let i₀ : Fin n := ⟨0, hn⟩
  have hbox := mem_openBox.mp (blockDomain_subset_boundingBox n hz) i₀
  simp only [show i₀.1 = 0 from rfl, ↓reduceIte] at hbox
  obtain ⟨k₀, hk₀_ge, hk₀_gt⟩ := exists_blockHeight_gt hbox.2
  have hex : ∃ k : ℕ, 1 ≤ k ∧ z i₀ < blockHeight k := ⟨k₀, hk₀_ge, hk₀_gt⟩
  let k : ℕ := Nat.find hex
  have hk_spec : 1 ≤ k ∧ z i₀ < blockHeight k := Nat.find_spec hex
  have hk2 : 2 ≤ k := by
    by_contra! hlt; have hk1 : k = 1 := by omega
    have hlt0 := hk_spec.2; rw [hk1, blockHeight_one] at hlt0; linarith [hbox.1]
  let m : ℕ := k - 1; have hm1 : 1 ≤ m := by omega
  have hm_le : blockHeight m ≤ z i₀ := by
    by_contra! hlt; exact Nat.find_min hex (by omega : m < k) ⟨hm1, hlt⟩
  have hm_lt : z i₀ < blockHeight (m + 1) := (show k = m + 1 by omega) ▸ hk_spec.2
  rw [blockDomain_def, mem_interior] at hz
  obtain ⟨U, hU_sub, hU_open, hzU⟩ := hz
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open z hzU
  rcases hm_le.eq_or_lt with h_eq | h_gt
  · have hm2 : 2 ≤ m := by
      by_contra! hlt; have hm1' : m = 1 := by omega
      rw [hm1', blockHeight_one] at h_eq; linarith [hbox.1]
    let p : ℕ := m - 1; have hp1 : 1 ≤ p := by omega
    have hz_eq : z i₀ = blockHeight (p + 1) := by rw [show p + 1 = m by omega, h_eq]
    right
    refine mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨hp1, mem_blockConnector.mpr fun i ↦ ?_⟩⟩
    refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
    · rw [(Fin.ext hi : i = i₀), hz_eq, blockHeight_succ (Nat.le_succ_of_le hp1)]
      exact ⟨by rw [blockHeight_succ hp1]; linarith [blockSide_pos p],
        by linarith [blockSide_pos (p + 1)]⟩
    · have hi_ne : i ≠ i₀ := fun h ↦ hi (congrArg Fin.val h)
      let δ : ℝ := min (r / 2) (blockSide (p + 1) / 2)
      have hδ_pos : 0 < δ := lt_min (half_pos hr) (half_pos (blockSide_pos (p + 1)))
      have hnorm_e : ∀ j : Fin n, ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := fun j ↦ by
        rw [EuclideanSpace.norm_eq, Finset.sum_eq_single j (fun t _ ht ↦ by simp [ht]) (by simp)]
        simp
      have hpert : ∀ sgn ∈ ({(-1 : ℝ), 1} : Set ℝ),
          z + (δ / 2) • EuclideanSpace.single i₀ (1 : ℝ) +
            (sgn * (δ / 2)) • EuclideanSpace.single i (1 : ℝ) ∈ blockCube n (p + 1) := by
        intro sgn hsgn
        let w : EuclideanSpace ℝ (Fin n) := z + (δ / 2) • EuclideanSpace.single i₀ (1 : ℝ) +
          (sgn * (δ / 2)) • EuclideanSpace.single i (1 : ℝ)
        have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
        have hw_ball : w ∈ ball z r := by
          rw [mem_ball, dist_eq_norm]
          have hdiff : w - z = (δ / 2) • EuclideanSpace.single i₀ (1 : ℝ) +
              (sgn * (δ / 2)) • EuclideanSpace.single i (1 : ℝ) := by dsimp [w]; module
          have hle : ‖w - z‖ ≤ δ := by
            rw [hdiff]; refine (norm_add_le _ _).trans_eq ?_
            simp only [norm_smul, Real.norm_eq_abs, hnorm_e, mul_one, abs_mul, hsgn_abs,
              one_mul, abs_of_pos (half_pos hδ_pos)]; ring
          exact hle.trans_lt (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr))
        obtain ⟨q, hq1, hwq⟩ := mem_iUnion₂.mp (hU_sub (hball hw_ball))
        have hwi₀ : w i₀ = blockHeight (p + 1) + δ / 2 := by
          simp only [w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
            ↓reduceIte, hi_ne.symm, mul_one, mul_zero, add_zero]; linarith [hz_eq]
        have hδ_lt : δ / 2 < blockSide (p + 1) := by
          linarith [min_le_right (r / 2) (blockSide (p + 1) / 2)]
        have hlo : blockHeight (p + 1) < w i₀ := by linarith
        have hhi : w i₀ < blockHeight (p + 2) := by
          rw [blockHeight_succ (Nat.le_succ_of_le hp1)]; linarith
        exact (eq_of_mem_blockCube_between (hn := hn) hq1 hwq hlo hhi) ▸ hwq
      have hp_m := ((mem_blockCube.mp (hpert (-1) (Or.inl rfl)) i).2 hi).1
      have hp_p := ((mem_blockCube.mp (hpert 1 (Or.inr rfl)) i).2 hi).2
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, hi_ne,
        ↓reduceIte, mul_zero, add_zero, mul_one, neg_mul, one_mul] at hp_m hp_p
      exact ⟨by linarith, by linarith⟩
  · left; refine mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨hm1, ?_⟩⟩
    let δ : ℝ := min r (min (z i₀ - blockHeight m) (blockHeight (m + 1) - z i₀))
    have hδ_pos : 0 < δ := lt_min hr (lt_min (sub_pos.mpr h_gt) (sub_pos.mpr hm_lt))
    refine mem_interior.mpr ⟨ball z δ, fun w hw ↦ ?_, isOpen_ball, mem_ball_self hδ_pos⟩
    obtain ⟨q, hq1, hwq⟩ := mem_iUnion₂.mp
      (hU_sub (hball (ball_subset_ball (min_le_left _ _) hw)))
    have hdist_i₀ : |w i₀ - z i₀| < δ := by
      rw [mem_ball, dist_eq_norm] at hw
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
        (PiLp.norm_apply_le (w - z) i₀).trans_lt hw
    rw [abs_lt] at hdist_i₀
    have hδ1 : δ ≤ z i₀ - blockHeight m := (min_le_right _ _).trans (min_le_left _ _)
    have hδ2 : δ ≤ blockHeight (m + 1) - z i₀ := (min_le_right _ _).trans (min_le_right _ _)
    exact (eq_of_mem_blockCube_between (hn := hn) hq1 hwq
      (by change blockHeight m < w i₀; linarith)
      (by change w i₀ < blockHeight (m + 1); linarith)) ▸ hwq

/-- `blockDomain n` is connected for `1 ≤ n`. -/
theorem isConnected_blockDomain {n : ℕ} (hn : 1 ≤ n) : IsConnected (blockDomain n) := by
  have hjoin : ∀ m ≥ 1, JoinedIn (blockDomain n) (blockBasepoint n) (blockCenter n m) := by
    intro m hm; induction m with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hm with heq | hlt
      · rw [show k + 1 = 1 from heq.symm, ← blockBasepoint_def]
        exact JoinedIn.refl (blockBasepoint_mem_blockDomain n)
      · have hk1 : 1 ≤ k := by omega
        exact (ih hk1).trans ((((convex_openBox _ _).isPathConnected
          ⟨_, blockCenter_mem_blockConnector hk1⟩).joinedIn (blockCenter n k)
          (blockCenter_mem_blockConnector hk1) (blockCenter n (k + 1))
          (blockCenter_succ_mem_blockConnector hk1)).mono (blockConnector_subset_blockDomain hk1))
  refine IsPathConnected.isConnected ⟨blockBasepoint n, blockBasepoint_mem_blockDomain n, ?_⟩
  intro z hz
  rcases blockDomain_subset_union_interior_and_connectors hn hz with hI | hC
  · obtain ⟨m, hm, hzm⟩ := mem_iUnion₂.mp hI; rw [interior_blockCube_eq] at hzm
    have hc : blockCenter n m ∈ blockInteriorCube n m := by
      rw [← interior_blockCube_eq]; exact blockCenter_mem_interior_blockCube n m
    have hseg := ((convex_openBox _ _).isPathConnected ⟨_, hc⟩).joinedIn
      (blockCenter n m) hc z hzm
    rw [← blockInteriorCube_def, ← interior_blockCube_eq] at hseg
    exact (hjoin m hm).trans (hseg.mono (interior_blockCube_subset_blockDomain hm))
  · obtain ⟨m, hm, hzm⟩ := mem_iUnion₂.mp hC
    exact (hjoin m hm).trans ((((convex_openBox _ _).isPathConnected
      ⟨_, blockCenter_mem_blockConnector hm⟩).joinedIn (blockCenter n m)
      (blockCenter_mem_blockConnector hm) z hzm).mono (blockConnector_subset_blockDomain hm))

/-- Distinct block cube interiors are disjoint for `1 ≤ n`. -/
theorem disjoint_interior_blockCube {n m₁ m₂ : ℕ} (hn : 1 ≤ n) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hne : m₁ ≠ m₂) :
    Disjoint (interior (blockCube n m₁)) (interior (blockCube n m₂)) := by
  rw [Set.disjoint_left]; intro z hz1 hz2
  rw [interior_blockCube_eq, mem_blockInteriorCube] at hz1 hz2
  let i₀ : Fin n := ⟨0, hn⟩
  have h1 := (hz1 i₀).1 rfl; have h2 := (hz2 i₀).1 rfl
  rw [← blockHeight_succ hm₁] at h1; rw [← blockHeight_succ hm₂] at h2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [blockHeight_mono (hlt : m₁ + 1 ≤ m₂)]
  · linarith [blockHeight_mono (hgt : m₂ + 1 ≤ m₁)]

theorem blockDomain_sdiff_iUnion_interior_subset {n : ℕ} (hn : 1 ≤ n) :
    blockDomain n \ (⋃ m ≥ 1, interior (blockCube n m)) ⊆
      {z | ∃ m ≥ 1, z ⟨0, hn⟩ = blockHeight m} := by
  intro z ⟨hzΩ, hz_not⟩
  rcases blockDomain_subset_union_interior_and_connectors hn hzΩ with hI | hC
  · exact absurd hI hz_not
  · obtain ⟨m, hm, hzm⟩ := mem_iUnion₂.mp hC
    rw [mem_blockConnector] at hzm
    let i₀ : Fin n := ⟨0, hn⟩
    have hi₀ := (hzm i₀).1 rfl
    rcases lt_trichotomy (z i₀) (blockHeight (m + 1)) with hlt | heq | hgt
    · refine absurd (mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨hm, ?_⟩⟩) hz_not
      rw [interior_blockCube_eq, mem_blockInteriorCube]
      exact fun i ↦ ⟨fun hi ↦ by
        rw [(Fin.ext hi : i = i₀), ← blockHeight_succ hm]; exact ⟨hi₀.1, hlt⟩,
        fun hi ↦ by have := blockSide_succ_le m; exact ⟨by linarith [((hzm i).2 hi).1],
          by linarith [((hzm i).2 hi).2]⟩⟩
    · exact ⟨m + 1, Nat.le_succ_of_le hm, heq⟩
    · refine absurd (mem_iUnion.mpr ⟨m + 1, mem_iUnion.mpr ⟨Nat.le_succ_of_le hm, ?_⟩⟩) hz_not
      rw [interior_blockCube_eq, mem_blockInteriorCube]
      exact fun i ↦ ⟨fun hi ↦ by
        rw [(Fin.ext hi : i = i₀), ← blockHeight_succ (Nat.le_succ_of_le hm)]; exact ⟨hgt, hi₀.2⟩,
        fun hi ↦ (hzm i).2 hi⟩

private lemma volume_coordSlice_eq_zero {n : ℕ} (i₀ : Fin n) (c₀ : ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))) {z | z i₀ = c₀} = 0 := by
  let H : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    LinearMap.ker (EuclideanSpace.projₗ (𝕜 := ℝ) i₀)
  have hH : H ≠ ⊤ := fun htop ↦ by
    have he : EuclideanSpace.single i₀ (1 : ℝ) ∈ H := htop.symm ▸ Submodule.mem_top
    have hval : (EuclideanSpace.projₗ (𝕜 := ℝ) i₀) (EuclideanSpace.single i₀ (1 : ℝ)) = 0 := he
    change (EuclideanSpace.single i₀ (1 : ℝ)) i₀ = 0 at hval
    simp only [PiLp.single_apply, ite_true] at hval; exact one_ne_zero hval
  let v₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ c₀
  have hsub : {z : EuclideanSpace ℝ (Fin n) | z i₀ = c₀} ⊆ (v₀ + ·) '' (H : Set _) := by
    intro z hz; refine ⟨z - v₀, ?_, add_sub_cancel v₀ z⟩
    change z i₀ - v₀ i₀ = 0; have hv : v₀ i₀ = c₀ := by simp [v₀]
    rw [hz, hv, sub_self]
  refine measure_mono_null hsub ?_
  rw [image_add_left, measure_preimage_add]; exact Measure.addHaar_submodule volume H hH

/-- Points of `blockDomain n` outside `⋃ m ≥ 1, interior (blockCube n m)` have measure zero. -/
theorem volume_blockDomain_sdiff_interior_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    (volume : Measure (EuclideanSpace ℝ (Fin n)))
      (blockDomain n \ (⋃ m ≥ 1, interior (blockCube n m))) = 0 := by
  refine measure_mono_null (blockDomain_sdiff_iUnion_interior_subset hn) ?_
  have heq : {z : EuclideanSpace ℝ (Fin n) | ∃ m ≥ 1, z ⟨0, hn⟩ = blockHeight m} =
      ⋃ m : ℕ, {z : EuclideanSpace ℝ (Fin n) | z ⟨0, hn⟩ = blockHeight (m + 1)} := by
    ext z; simp only [mem_ofPred_eq, mem_iUnion]
    exact ⟨fun ⟨m, hm, hzm⟩ ↦ ⟨m - 1, by rwa [Nat.sub_add_cancel hm]⟩,
      fun ⟨m, hzm⟩ ↦ ⟨m + 1, by omega, hzm⟩⟩
  rw [heq]
  exact measure_iUnion_null fun m ↦ volume_coordSlice_eq_zero ⟨0, hn⟩ (blockHeight (m + 1))

end BlockDomainGeometry

end Papers.arxiv_2207_08039

end
