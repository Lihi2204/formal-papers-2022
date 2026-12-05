module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Levin, "The near exact bin covering
   problem", arXiv:2202.10904, https://arxiv.org/abs/2202.10904, DOI:
   https://doi.org/10.1007/s00453-024-01224-5. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_10904.LinearGroupingI1
public import PaperLib.Optimization.LinearProgramming.StandardForm
public import PaperLib.Optimization.LinearProgramming.DantzigWolfe.BasicFeasible

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximating Subproblem $I_1$ via the Configuration LP (`arXiv:2202.10904v1`, §4.2)

Formalizes the distinct rounded-up sizes `distinctSizesI1`, bin configurations `BinConfigI1` and
the polynomial configuration count bound (`allConfigsI1_card_le`, Lemma 4), the configuration LP
(`lpMatrixI1`, `lpRHS_I1`, `lpObjI1`), basic optimal LP solution existence, Lemma 5 (`lemopt_I1`),
constructive integer-vector packing (`packConfigsI1`), and the final $I_1$ algorithm and
approximation guarantee (`solveSubproblemI1`, `subproblemI1_approx`, Lemma 6). All results are
proved under standard Lean axioms.

## Main declarations

- `distinctSizesI1`, `sizeTypeI1`, `itemMultI1`: distinct rounded-up item sizes and multiplicities.
- `BinConfigI1`, `fintypeBinConfigI1`, `allConfigsI1_card_le`: bin configurations and Lemma 4.
- `lpMatrixI1`, `lpRHS_I1`, `lpObjI1`, `exists_basicOptimal_configLPI1`: configuration LP and
  polynomial-sparsity basic optimal solution.
- `lemopt_I1`: Lemma 5 (`rewardI1 Δ k s' P' ≤ ∑ c ∈ unitConfigs, xStar c`).
- `packConfigsI1`, `rewardI1_packConfigsI1_ge`: constructive packing of an integer configuration
  vector into `Finpartition U₁`.
- `solveSubproblemI1`, `subproblemI1_approx`: Lemma 6 (`(1 - ε) * rewardI1 Δ k s P - 1/(ε²δ⁴) ≤
  nebcRewardOnU1 Δ s (solveSubproblemI1 ...)`).

## Source correspondence

- `GRBC_arxiv.tex` (`arXiv:2202.10904v1`):
  Section 4.2, Lemmas 4–6 (lines 248–295, including ).
-/

public section

namespace Papers.arxiv_2202_10904

open scoped Matrix
open PaperLib

section DistinctSizesI1

/-- Finset of distinct rounded-up item sizes occurring in $I_1$. -/
noncomputable def distinctSizesI1 (invEps k : ℕ) {n : ℕ} (s : Fin n → ℝ)
    (cert : CertificateVec k) : Finset ℝ := by
  classical exact (subproblemI1Set k s cert).image (roundUpSizeI1 invEps k s fun ψ ↦ (cert ψ).1)

theorem distinctSizesI1_def (invEps k : ℕ) {n : ℕ} (s : Fin n → ℝ) (cert : CertificateVec k) :
    distinctSizesI1 invEps k s cert =
      (subproblemI1Set k s cert).image (roundUpSizeI1 invEps k s fun ψ ↦ (cert ψ).1) := by rfl

@[simp]
theorem mem_distinctSizesI1_iff {invEps k n : ℕ} {s : Fin n → ℝ} {cert : CertificateVec k}
    {r : ℝ} : r ∈ distinctSizesI1 invEps k s cert ↔
      ∃ j ∈ subproblemI1Set k s cert, roundUpSizeI1 invEps k s (fun ψ ↦ (cert ψ).1) j = r := by
  classical simp [distinctSizesI1_def]

theorem card_distinctSizesI1_le {invEps k n : ℕ} (he : 0 < invEps) (hk : 1 ≤ k)
    (s : Fin n → ℝ) (cert : CertificateVec k) :
    (distinctSizesI1 invEps k s cert).card ≤ hugeClassCount k * linearGroupCount invEps k := by
  rw [distinctSizesI1_def]; exact card_image_roundUpSizeI1_le he hk s cert

theorem card_distinctSizesI1_le_poly {invEps k n : ℕ} (he : 0 < invEps) (hk : 1 ≤ k)
    (s : Fin n → ℝ) (cert : CertificateVec k) :
    (distinctSizesI1 invEps k s cert).card ≤ invEps ^ 2 * k ^ 4 := by
  have h1 :=
    (card_distinctSizesI1_le he hk s cert).trans (hugeClassCount_mul_linearGroupCount_le hk)
  have h2 : k ^ 3 * linearGroupCount invEps k = invEps ^ 2 * k ^ 4 := by
    rw [linearGroupCount_def]; ring
  exact h1.trans_eq h2

/-- Indexed size type vector `Fin m → ℝ` extracted from an equivalence
`eσ : Fin m ≃ distinctSizesI1 invEps k s cert`. -/
noncomputable def sizeTypeI1 {invEps k n m : ℕ} {s : Fin n → ℝ} {cert : CertificateVec k}
    (eσ : Fin m ≃ distinctSizesI1 invEps k s cert) (i : Fin m) : ℝ := (eσ i).1

theorem sizeTypeI1_def {invEps k n m : ℕ} {s : Fin n → ℝ} {cert : CertificateVec k}
    (eσ : Fin m ≃ distinctSizesI1 invEps k s cert) : sizeTypeI1 eσ = fun i ↦ (eσ i).1 := by rfl

@[simp]
theorem sizeTypeI1_apply {invEps k n m : ℕ} {s : Fin n → ℝ} {cert : CertificateVec k}
    (eσ : Fin m ≃ distinctSizesI1 invEps k s cert) (i : Fin m) :
    sizeTypeI1 eσ i = (eσ i).1 := by rfl

theorem sizeTypeI1_injective {invEps k n m : ℕ} {s : Fin n → ℝ} {cert : CertificateVec k}
    (eσ : Fin m ≃ distinctSizesI1 invEps k s cert) : Function.Injective (sizeTypeI1 eσ) :=
  fun _ _ h ↦ eσ.injective (Subtype.ext h)

theorem sizeTypeI1_bounds {invEps k n m : ℕ} {s : Fin n → ℝ} (hs : IsValidSizes s)
    {cert : CertificateVec k} (eσ : Fin m ≃ distinctSizesI1 invEps k s cert) (i : Fin m) :
    1 / (k : ℝ) ≤ sizeTypeI1 eσ i ∧ sizeTypeI1 eσ i ≤ 1 := by
  obtain ⟨j, hjU, hj_eq⟩ := mem_distinctSizesI1_iff.mp (eσ i).2
  rw [sizeTypeI1_apply, ← hj_eq]; exact roundUpSizeI1_bounds_of_mem hs hjU

/-- Multiplicity `ν_i` of size `sType i` among items of `subproblemI1Set k s cert`. -/
noncomputable def itemMultI1 (invEps k : ℕ) {n m : ℕ} (s : Fin n → ℝ)
    (cert : CertificateVec k) (sType : Fin m → ℝ) (i : Fin m) : ℕ := by
  classical
  exact ((subproblemI1Set k s cert).filter fun j ↦
    roundUpSizeI1 invEps k s (fun ψ ↦ (cert ψ).1) j = sType i).card

theorem itemMultI1_def (invEps k : ℕ) {n m : ℕ} (s : Fin n → ℝ) (cert : CertificateVec k)
    (sType : Fin m → ℝ) (i : Fin m) :
    itemMultI1 invEps k s cert sType i =
      (@Finset.filter (Fin n)
        (fun j ↦ roundUpSizeI1 invEps k s (fun ψ ↦ (cert ψ).1) j = sType i)
        (Classical.decPred _) (subproblemI1Set k s cert)).card := by rfl

theorem itemMultI1_eq_card_filter (invEps k : ℕ) {n m : ℕ} (s : Fin n → ℝ)
    (cert : CertificateVec k) (sType : Fin m → ℝ) (i : Fin m)
    [DecidablePred fun j ↦ roundUpSizeI1 invEps k s (fun ψ ↦ (cert ψ).1) j = sType i] :
    itemMultI1 invEps k s cert sType i =
      ((subproblemI1Set k s cert).filter fun j ↦
        roundUpSizeI1 invEps k s (fun ψ ↦ (cert ψ).1) j = sType i).card := by
  classical rw [itemMultI1_def]; congr 1; ext j; simp

theorem sum_itemMultI1_eq_card {invEps k n m : ℕ} (s : Fin n → ℝ)
    (cert : CertificateVec k) (eσ : Fin m ≃ distinctSizesI1 invEps k s cert) :
    ∑ i : Fin m, itemMultI1 invEps k s cert (sizeTypeI1 eσ) i =
      (subproblemI1Set k s cert).card := by
  classical
  let s' := roundUpSizeI1 invEps k s fun ψ ↦ (cert ψ).1
  let bucket : Fin m → Finset (Fin n) :=
    fun i ↦ (subproblemI1Set k s cert).filter fun j ↦ s' j = sizeTypeI1 eσ i
  have hsum : ∑ i : Fin m, itemMultI1 invEps k s cert (sizeTypeI1 eσ) i =
      ∑ i : Fin m, (bucket i).card :=
    Finset.sum_congr rfl fun i _ ↦ itemMultI1_eq_card_filter invEps k s cert (sizeTypeI1 eσ) i
  rw [hsum, ← Finset.card_biUnion]
  · congr 1; ext j
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, bucket, Finset.mem_filter]
    refine ⟨fun ⟨_, hjU, _⟩ ↦ hjU, fun hjU ↦ ?_⟩
    have hr : s' j ∈ distinctSizesI1 invEps k s cert := mem_distinctSizesI1_iff.mpr ⟨j, hjU, rfl⟩
    exact ⟨eσ.symm ⟨s' j, hr⟩, hjU, by simp [sizeTypeI1_apply]⟩
  · intro i₁ _ i₂ _ hne
    refine Finset.disjoint_left.mpr fun j h1 h2 ↦ ?_
    simp only [bucket, Finset.mem_filter] at h1 h2
    exact hne (sizeTypeI1_injective eσ (h1.2.symm.trans h2.2))

end DistinctSizesI1

section BinConfigsI1

/-- A valid bin configuration for $I_1$: a multiset of size counts whose total rounded-up size
is strictly less than `1 + Δ`. -/
@[ext]
structure BinConfigI1 {m : ℕ} (sType : Fin m → ℝ) (Δ : ℝ) where
  /-- Multiplicity of item size type `i` in this bin configuration. -/
  counts : Fin m → ℕ
  itemSum_lt : (∑ i : Fin m, (counts i : ℝ) * sType i) < 1 + Δ

/-- Total rounded-up item size in configuration `c`. -/
def BinConfigI1.totalSize {m : ℕ} {sType : Fin m → ℝ} {Δ : ℝ} (c : BinConfigI1 sType Δ) : ℝ :=
  ∑ i : Fin m, (c.counts i : ℝ) * sType i

theorem BinConfigI1.totalSize_def {m : ℕ} {sType : Fin m → ℝ} {Δ : ℝ}
    (c : BinConfigI1 sType Δ) : c.totalSize = ∑ i : Fin m, (c.counts i : ℝ) * sType i := by rfl

theorem BinConfigI1.totalSize_lt {m : ℕ} {sType : Fin m → ℝ} {Δ : ℝ}
    (c : BinConfigI1 sType Δ) : c.totalSize < 1 + Δ := c.itemSum_lt

/-- A configuration has unit reward for $I_1$ if its total size is at least `1 + δ`. -/
def BinConfigI1.isUnitReward {m : ℕ} {sType : Fin m → ℝ} {Δ : ℝ} (δ : ℝ)
    (c : BinConfigI1 sType Δ) : Prop := 1 + δ ≤ c.totalSize

theorem BinConfigI1.isUnitReward_def {m : ℕ} {sType : Fin m → ℝ} {Δ : ℝ} (δ : ℝ)
    (c : BinConfigI1 sType Δ) : c.isUnitReward δ = (1 + δ ≤ c.totalSize) := by rfl

@[simp]
theorem BinConfigI1.isUnitReward_iff {m : ℕ} {sType : Fin m → ℝ} {Δ : ℝ} {δ : ℝ}
    {c : BinConfigI1 sType Δ} : c.isUnitReward δ ↔ 1 + δ ≤ c.totalSize := Iff.rfl

/-- Singleton bin configuration containing a single item of type `i`. -/
def BinConfigI1.singleton {m : ℕ} {sType : Fin m → ℝ} {Δ : ℝ}
    (hΔ : ∀ j : Fin m, sType j < 1 + Δ) (i : Fin m) : BinConfigI1 sType Δ where
  counts := fun j ↦ if j = i then 1 else 0
  itemSum_lt := by simp [hΔ i]

@[simp]
theorem BinConfigI1.singleton_counts_apply {m : ℕ} {sType : Fin m → ℝ} {Δ : ℝ}
    (hΔ : ∀ j : Fin m, sType j < 1 + Δ) (i j : Fin m) :
    (BinConfigI1.singleton hΔ i).counts j = if j = i then 1 else 0 := by rfl

theorem BinConfigI1.singleton_injective {m : ℕ} {sType : Fin m → ℝ} {Δ : ℝ}
    (hΔ : ∀ j : Fin m, sType j < 1 + Δ) : Function.Injective (BinConfigI1.singleton hΔ) := by
  intro i₁ i₂ h
  have h1 := congrArg (fun c : BinConfigI1 sType Δ ↦ c.counts i₁) h
  simp only [BinConfigI1.singleton_counts_apply, ↓reduceIte] at h1
  by_contra hne; rw [ite_eq_right hne] at h1; omega

theorem BinConfigI1.sum_counts_lt {m k : ℕ} {sType : Fin m → ℝ} {Δ : ℝ}
    (hk : 1 ≤ k) (hΔ : Δ ≤ 1) (hlo : ∀ i : Fin m, 1 / (k : ℝ) ≤ sType i)
    (c : BinConfigI1 sType Δ) : ∑ i : Fin m, c.counts i < 2 * k := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hsum_lo : (∑ i : Fin m, (c.counts i : ℝ)) * (1 / (k : ℝ)) ≤ c.totalSize := by
    rw [BinConfigI1.totalSize_def, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hlo i) (Nat.cast_nonneg _)
  have hlt : (∑ i : Fin m, (c.counts i : ℝ)) * (1 / (k : ℝ)) < 2 := by linarith [c.totalSize_lt]
  have hlt2 : (∑ i : Fin m, (c.counts i : ℝ)) < 2 * (k : ℝ) := by
    rwa [mul_one_div, div_lt_iff₀ hkpos] at hlt
  exact_mod_cast hlt2

private def configSeq {m : ℕ} {sType : Fin m → ℝ} {Δ : ℝ}
    (c : BinConfigI1 sType Δ) : List (Fin m) :=
  (List.finRange m).flatMap fun i ↦ List.replicate (c.counts i) i

private lemma sum_map_finRange {m : ℕ} (f : Fin m → ℕ) :
    ((List.finRange m).map f).sum = ∑ i : Fin m, f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
    simp only [Function.comp_def, ih]

private lemma length_configSeq {m : ℕ} {sType : Fin m → ℝ} {Δ : ℝ}
    (c : BinConfigI1 sType Δ) : (configSeq c).length = ∑ i : Fin m, c.counts i := by
  rw [configSeq, List.length_flatMap]; simp only [List.length_replicate]; exact sum_map_finRange _

private lemma count_flatMap_replicate {α : Type*} [DecidableEq α] (f : α → ℕ)
    {l : List α} (hnd : l.Nodup) {a : α} (ha : a ∈ l) :
    (l.flatMap fun x ↦ List.replicate (f x) x).count a = f a := by
  induction l with
  | nil => simp at ha
  | cons x t ih =>
    rw [List.nodup_cons] at hnd; rw [List.flatMap_cons, List.count_append]
    rcases List.mem_cons.mp ha with rfl | ha_t
    · have hc0 : (t.flatMap fun y ↦ List.replicate (f y) y).count a = 0 := by
        rw [List.count_eq_zero, List.mem_flatMap]
        rintro ⟨y, hy, hyr⟩; exact hnd.1 ((List.mem_replicate.mp hyr).2 ▸ hy)
      simp [hc0]
    · have hne : x ≠ a := fun h ↦ hnd.1 (h ▸ ha_t)
      have hc0 : (List.replicate (f x) x).count a = 0 :=
        List.count_eq_zero.mpr fun h ↦ hne (List.mem_replicate.mp h).2.symm
      rw [hc0, zero_add, ih hnd.2 ha_t]

private lemma count_configSeq {m : ℕ} {sType : Fin m → ℝ} {Δ : ℝ}
    (c : BinConfigI1 sType Δ) (i : Fin m) : (configSeq c).count i = c.counts i :=
  count_flatMap_replicate c.counts (List.nodup_finRange m) (List.mem_finRange i)

private def configPosMap {m : ℕ} {sType : Fin m → ℝ} {Δ : ℝ} (k : ℕ)
    (c : BinConfigI1 sType Δ) (t : Fin (2 * k)) : Option (Fin m) := (configSeq c)[t.1]?

private lemma configPosMap_injective {m k : ℕ} {sType : Fin m → ℝ} {Δ : ℝ}
    (hk : 1 ≤ k) (hΔ : Δ ≤ 1) (hlo : ∀ i : Fin m, 1 / (k : ℝ) ≤ sType i) :
    Function.Injective (configPosMap (sType := sType) (Δ := Δ) k) := by
  intro c₁ c₂ h
  have hseq : configSeq c₁ = configSeq c₂ := by
    refine List.ext_getElem? fun t ↦ ?_
    by_cases ht : t < 2 * k
    · exact congrFun h ⟨t, ht⟩
    · have h1 : (configSeq c₁).length ≤ t := by
        have := (length_configSeq c₁).trans_lt (c₁.sum_counts_lt hk hΔ hlo); omega
      have h2 : (configSeq c₂).length ≤ t := by
        have := (length_configSeq c₂).trans_lt (c₂.sum_counts_lt hk hΔ hlo); omega
      rw [List.getElem?_eq_none h1, List.getElem?_eq_none h2]
  ext i; rw [← count_configSeq c₁ i, ← count_configSeq c₂ i, hseq]

/-- Finite-type witness for `BinConfigI1 sType Δ` when all item sizes are at least `1 / k`
(`1 ≤ k`, `Δ ≤ 1`). -/
@[instance_reducible]
noncomputable def fintypeBinConfigI1 {m k : ℕ} {sType : Fin m → ℝ} {Δ : ℝ}
    (hk : 1 ≤ k) (hΔ : Δ ≤ 1) (hlo : ∀ i : Fin m, 1 / (k : ℝ) ≤ sType i) :
    Fintype (BinConfigI1 sType Δ) :=
  Fintype.ofInjective (configPosMap k) (configPosMap_injective hk hΔ hlo)

/-- **Lemma 4 (`GRBC_arxiv.tex` lines 254–259)**: there are at most `(m + 1) ^ (2 * k)` bin
configurations when every item type has size at least `1 / k`. -/
theorem allConfigsI1_card_le {m k : ℕ} {sType : Fin m → ℝ} {Δ : ℝ}
    [Fintype (BinConfigI1 sType Δ)] (hk : 1 ≤ k) (hΔ : Δ ≤ 1)
    (hlo : ∀ i : Fin m, 1 / (k : ℝ) ≤ sType i) :
    Fintype.card (BinConfigI1 sType Δ) ≤ (m + 1) ^ (2 * k) := by
  have hle := Fintype.card_le_of_injective (configPosMap (sType := sType) (Δ := Δ) k)
    (configPosMap_injective hk hΔ hlo)
  simpa [Fintype.card_fun, Fintype.card_option, Fintype.card_fin] using hle

/-- **Lemma 4, polynomial form (`GRBC_arxiv.tex` line 255)**: when `m ≤ invEps ^ 2 * k ^ 4`,
the number of bin configurations is at most `(invEps ^ 2 * k ^ 4 + 1) ^ (2 * k)`. -/
theorem allConfigsI1_card_le_poly {invEps m k : ℕ} {sType : Fin m → ℝ} {Δ : ℝ}
    [Fintype (BinConfigI1 sType Δ)] (hk : 1 ≤ k) (hΔ : Δ ≤ 1)
    (hm : m ≤ invEps ^ 2 * k ^ 4) (hlo : ∀ i : Fin m, 1 / (k : ℝ) ≤ sType i) :
    Fintype.card (BinConfigI1 sType Δ) ≤ (invEps ^ 2 * k ^ 4 + 1) ^ (2 * k) :=
  (allConfigsI1_card_le hk hΔ hlo).trans (Nat.pow_le_pow_left (by omega) _)

end BinConfigsI1

section SubPartitionHelpers

private noncomputable def subPartitionOfColor {n : ℕ} {κ : Type*} (U : Finset (Fin n))
    (c : Fin n → κ) : Finpartition U := by
  classical exact Finpartition.ofSetSetoid (Setoid.ker c) U

private lemma mem_parts_subPartitionOfColor_iff {n : ℕ} {κ : Type*} {U : Finset (Fin n)}
    {c : Fin n → κ} {B : Finset (Fin n)} :
    B ∈ (subPartitionOfColor U c).parts ↔
      B.Nonempty ∧ B ⊆ U ∧ ∃ k : κ, ∀ j : Fin n, j ∈ B ↔ j ∈ U ∧ c j = k := by
  classical
  dsimp only [subPartitionOfColor]
  constructor
  · intro hB
    obtain ⟨a, haB⟩ := Finset.nonempty_iff_ne_empty.mpr
      ((Finpartition.ofSetSetoid (Setoid.ker c) U).ne_bot hB)
    have haU : a ∈ U := (Finpartition.ofSetSetoid (Setoid.ker c) U).le hB haB
    have hpart := ((Finpartition.ofSetSetoid (Setoid.ker c) U).part_eq_of_mem hB haB).symm
    refine ⟨⟨a, haB⟩, (Finpartition.ofSetSetoid (Setoid.ker c) U).le hB, c a, fun j ↦ ?_⟩
    rw [hpart, Finpartition.mem_part_ofSetSetoid_iff_rel]
    exact ⟨fun ⟨_, hjU, hrel⟩ ↦ ⟨hjU, hrel.symm⟩, fun ⟨hjU, heq⟩ ↦ ⟨haU, hjU, heq.symm⟩⟩
  · rintro ⟨⟨a, haB⟩, hBU, k, hk⟩
    have haU : a ∈ U := hBU haB
    have hca : c a = k := ((hk a).mp haB).2
    have hmem := (Finpartition.ofSetSetoid (Setoid.ker c) U).part_mem.mpr haU
    have heq : B = (Finpartition.ofSetSetoid (Setoid.ker c) U).part a := by
      ext j; rw [hk j, Finpartition.mem_part_ofSetSetoid_iff_rel]
      exact ⟨fun ⟨hjU, hcj⟩ ↦ ⟨haU, hjU, hca.trans hcj.symm⟩,
        fun ⟨_, hjU, hrel⟩ ↦ ⟨hjU, hrel.symm.trans hca⟩⟩
    rwa [heq]

private lemma sum_card_filter_eq_filter_card {α β : Type*} [Fintype α] [DecidableEq α]
    (S : Finset β) (f : β → α) (p : α → Prop) [DecidablePred p] :
    ∑ c ∈ Finset.univ.filter p, (S.filter fun b ↦ f b = c).card =
      (S.filter fun b ↦ p (f b)).card := by
  rw [Finset.card_filter]; simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hb : p (f b)
  · have hmem : f b ∈ Finset.univ.filter p := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
    rw [Finset.sum_eq_single (f b)]
    · rw [ite_eq_left rfl, ite_eq_left hb]
    · intro c _ hne; exact ite_eq_right (Ne.symm hne)
    · intro h; exact absurd hmem h
  · rw [Finset.sum_eq_zero, ite_eq_right hb]
    intro c hc; rw [ite_eq_right]; intro heq; exact hb (heq ▸ (Finset.mem_filter.mp hc).2)

end SubPartitionHelpers

section ConfigLPI1

/-- Constraint matrix `lpMatrixI1 i c = c.counts i` of the $I_1$ configuration LP. -/
def lpMatrixI1 {m : ℕ} (sType : Fin m → ℝ) (Δ : ℝ) : Matrix (Fin m) (BinConfigI1 sType Δ) ℝ :=
  Matrix.of fun i c ↦ (c.counts i : ℝ)

theorem lpMatrixI1_def {m : ℕ} (sType : Fin m → ℝ) (Δ : ℝ) :
    lpMatrixI1 sType Δ = Matrix.of fun i c ↦ (c.counts i : ℝ) := by rfl

@[simp]
theorem lpMatrixI1_apply {m : ℕ} (sType : Fin m → ℝ) (Δ : ℝ) (i : Fin m)
    (c : BinConfigI1 sType Δ) : lpMatrixI1 sType Δ i c = (c.counts i : ℝ) := by rfl

/-- Right-hand side vector `ν_i` (as reals) of the $I_1$ configuration LP. -/
def lpRHS_I1 {m : ℕ} (ν : Fin m → ℕ) : Fin m → ℝ := fun i ↦ (ν i : ℝ)

theorem lpRHS_I1_def {m : ℕ} (ν : Fin m → ℕ) : lpRHS_I1 ν = fun i ↦ (ν i : ℝ) := by rfl

@[simp]
theorem lpRHS_I1_apply {m : ℕ} (ν : Fin m → ℕ) (i : Fin m) : lpRHS_I1 ν i = (ν i : ℝ) := by rfl

/-- Standard-form minimization objective of the $I_1$ configuration LP (`-1` on unit-reward
configurations, `0` otherwise). -/
noncomputable def lpObjI1 {m : ℕ} (sType : Fin m → ℝ) (Δ δ : ℝ) : BinConfigI1 sType Δ → ℝ := by
  classical exact fun c ↦ if c.isUnitReward δ then (-1 : ℝ) else 0

theorem lpObjI1_def {m : ℕ} (sType : Fin m → ℝ) (Δ δ : ℝ) (c : BinConfigI1 sType Δ) :
    lpObjI1 sType Δ δ c =
      @ite ℝ (c.isUnitReward δ) (Classical.propDecidable _) (-1 : ℝ) 0 := by rfl

theorem lpObjI1_apply_pos {m : ℕ} {sType : Fin m → ℝ} {Δ δ : ℝ} {c : BinConfigI1 sType Δ}
    (hc : c.isUnitReward δ) : lpObjI1 sType Δ δ c = -1 := by
  classical rw [lpObjI1_def, ite_eq_left hc]

theorem lpObjI1_apply_neg {m : ℕ} {sType : Fin m → ℝ} {Δ δ : ℝ} {c : BinConfigI1 sType Δ}
    (hc : ¬ c.isUnitReward δ) : lpObjI1 sType Δ δ c = 0 := by
  classical rw [lpObjI1_def, ite_eq_right hc]

theorem lpObjI1_dotProduct_eq {m : ℕ} {sType : Fin m → ℝ} {Δ δ : ℝ}
    (x : BinConfigI1 sType Δ → ℝ) [Fintype (BinConfigI1 sType Δ)]
    [DecidablePred (BinConfigI1.isUnitReward (sType := sType) (Δ := Δ) δ)] :
    lpObjI1 sType Δ δ ⬝ᵥ x = - ∑ c ∈ Finset.univ.filter (BinConfigI1.isUnitReward δ), x c := by
  classical
  rw [dotProduct, Finset.sum_filter, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hc : c.isUnitReward δ
  · rw [lpObjI1_apply_pos hc, ite_eq_left hc]; ring
  · rw [lpObjI1_apply_neg hc, ite_eq_right hc]; ring

/-- Primal feasible solution formed by packing every item in its singleton configuration. -/
noncomputable def singletonSolI1 {m : ℕ} {sType : Fin m → ℝ} {Δ : ℝ} (ν : Fin m → ℕ)
    (hΔ : ∀ j : Fin m, sType j < 1 + Δ) (c : BinConfigI1 sType Δ) : ℝ := by
  classical exact ∑ j : Fin m, if c = BinConfigI1.singleton hΔ j then (ν j : ℝ) else 0

theorem singletonSolI1_def {m : ℕ} {sType : Fin m → ℝ} {Δ : ℝ} (ν : Fin m → ℕ)
    (hΔ : ∀ j : Fin m, sType j < 1 + Δ) (c : BinConfigI1 sType Δ) :
    singletonSolI1 ν hΔ c =
      ∑ j : Fin m, @ite ℝ (c = BinConfigI1.singleton hΔ j) (Classical.propDecidable _)
        (ν j : ℝ) 0 := by rfl

theorem singletonSolI1_isPrimalFeasible {m : ℕ} {sType : Fin m → ℝ} {Δ : ℝ}
    [Fintype (BinConfigI1 sType Δ)] (ν : Fin m → ℕ) (hΔ : ∀ j : Fin m, sType j < 1 + Δ) :
    LinearProgramming.IsPrimalFeasible (lpMatrixI1 sType Δ) (lpRHS_I1 ν)
      (singletonSolI1 ν hΔ) := by
  classical
  rw [LinearProgramming.isPrimalFeasible_iff]
  refine ⟨funext fun i ↦ ?_, fun c ↦ ?_⟩
  · simp only [Matrix.mulVec, dotProduct, lpMatrixI1_apply, singletonSolI1_def, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner (j : Fin m) : ∑ c : BinConfigI1 sType Δ, (c.counts i : ℝ) *
        (@ite ℝ (c = BinConfigI1.singleton hΔ j) (Classical.propDecidable _) (ν j : ℝ) 0) =
        ((BinConfigI1.singleton hΔ j).counts i : ℝ) * (ν j : ℝ) := by
      rw [Finset.sum_eq_single (BinConfigI1.singleton hΔ j)]
      · rw [ite_eq_left rfl]
      · exact fun c _ hne ↦ by rw [ite_eq_right hne, mul_zero]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    simp_rw [hinner, BinConfigI1.singleton_counts_apply]; simp [lpRHS_I1_apply]
  · rw [singletonSolI1_def]; exact Finset.sum_nonneg fun j _ ↦ by split_ifs <;> positivity

theorem lpObjI1_bddBelow {m : ℕ} {sType : Fin m → ℝ} {Δ δ : ℝ}
    [Fintype (BinConfigI1 sType Δ)] (ν : Fin m → ℕ)
    (hδ : 0 ≤ δ) (hhi : ∀ i : Fin m, sType i ≤ 1) {x : BinConfigI1 sType Δ → ℝ}
    (hx : LinearProgramming.IsPrimalFeasible (lpMatrixI1 sType Δ) (lpRHS_I1 ν) x) :
    - ∑ i : Fin m, (ν i : ℝ) ≤ lpObjI1 sType Δ δ ⬝ᵥ x := by
  classical
  rw [lpObjI1_dotProduct_eq]; refine neg_le_neg ?_
  have h1 : ∀ c : BinConfigI1 sType Δ, c.isUnitReward δ →
      (1 : ℝ) ≤ ∑ i : Fin m, (c.counts i : ℝ) := fun c hc ↦ by
    have hle : c.totalSize ≤ ∑ i : Fin m, (c.counts i : ℝ) := by
      rw [BinConfigI1.totalSize_def]
      exact Finset.sum_le_sum fun i _ ↦ by
        simpa using mul_le_mul_of_nonneg_left (hhi i) (Nat.cast_nonneg (c.counts i))
    linarith [BinConfigI1.isUnitReward_iff.mp hc]
  calc ∑ c ∈ Finset.univ.filter (BinConfigI1.isUnitReward δ), x c
      ≤ ∑ c ∈ Finset.univ.filter (BinConfigI1.isUnitReward δ),
          (∑ i : Fin m, (c.counts i : ℝ)) * x c := Finset.sum_le_sum fun c hc ↦ by
          simpa using mul_le_mul_of_nonneg_right (h1 c (Finset.mem_filter.mp hc).2) (hx.nonneg c)
    _ ≤ ∑ c : BinConfigI1 sType Δ, (∑ i : Fin m, (c.counts i : ℝ)) * x c :=
        Finset.sum_le_univ_sum_of_nonneg fun c ↦
          mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (hx.nonneg c)
    _ = ∑ c : BinConfigI1 sType Δ, ∑ i : Fin m, (c.counts i : ℝ) * x c :=
        Finset.sum_congr rfl fun c _ ↦ Finset.sum_mul _ _ _
    _ = ∑ i : Fin m, ∑ c : BinConfigI1 sType Δ, (c.counts i : ℝ) * x c := Finset.sum_comm
    _ = ∑ i : Fin m, (ν i : ℝ) := Finset.sum_congr rfl fun i _ ↦ by
        simpa [Matrix.mulVec, dotProduct] using congrFun hx.mulVec_eq i

/-- Existence of a basic optimal solution `xStar` to the configuration LP with at most `m`
positive coordinates (`(posCoords xStar).card ≤ m`). -/
theorem exists_basicOptimal_configLPI1 {m : ℕ} {sType : Fin m → ℝ} {Δ δ : ℝ}
    [Fintype (BinConfigI1 sType Δ)] (ν : Fin m → ℕ)
    (hδ : 0 ≤ δ) (hΔ : ∀ j : Fin m, sType j < 1 + Δ) (hhi : ∀ i : Fin m, sType i ≤ 1) :
    ∃ xStar : BinConfigI1 sType Δ → ℝ,
      LinearProgramming.IsBasicOptimal (lpMatrixI1 sType Δ) (lpRHS_I1 ν)
        (lpObjI1 sType Δ δ) xStar ∧
      (LinearProgramming.posCoords xStar).card ≤ m := by
  obtain ⟨xStar, hxStar⟩ := LinearProgramming.exists_isBasicOptimal_of_bddBelow
    (singletonSolI1_isPrimalFeasible ν hΔ)
    ⟨- ∑ i : Fin m, (ν i : ℝ), fun x' hx' ↦ lpObjI1_bddBelow ν hδ hhi hx'⟩
  exact ⟨xStar, hxStar, by simpa using hxStar.isBasicFeasible.card_posCoords_le⟩

/-- **Lemma 5 (`GRBC_arxiv.tex` lines 275–280, )**: the optimal objective value
of the $I_1$ configuration LP is at least the good-bin reward `rewardI1 Δ k s' P'` of any
partition `P'` of `U₁`. -/
theorem lemopt_I1 {invEps k n m : ℕ} {Δ : ℝ} (hΔpos : 0 < Δ)
    {s : Fin n → ℝ} (hs : IsValidSizes s) (cert : CertificateVec k)
    (eσ : Fin m ≃ distinctSizesI1 invEps k s cert)
    [Fintype (BinConfigI1 (sizeTypeI1 eσ) Δ)]
    [DecidablePred (BinConfigI1.isUnitReward (sType := sizeTypeI1 eσ) (Δ := Δ) (1 / (k : ℝ)))]
    (P' : Finpartition (subproblemI1Set k s cert))
    {xStar : BinConfigI1 (sizeTypeI1 eσ) Δ → ℝ}
    (hxStar : LinearProgramming.IsPrimalOptimal (lpMatrixI1 (sizeTypeI1 eσ) Δ)
      (lpRHS_I1 (itemMultI1 invEps k s cert (sizeTypeI1 eσ)))
      (lpObjI1 (sizeTypeI1 eσ) Δ (1 / (k : ℝ))) xStar) :
    (rewardI1 Δ k (roundUpSizeI1 invEps k s fun ψ ↦ (cert ψ).1) P' : ℝ) ≤
      ∑ c ∈ Finset.univ.filter (BinConfigI1.isUnitReward (1 / (k : ℝ))), xStar c := by
  classical
  let s' := roundUpSizeI1 invEps k s fun ψ ↦ (cert ψ).1
  let U₁ := subproblemI1Set k s cert
  let sType := sizeTypeI1 eσ
  let δ : ℝ := 1 / (k : ℝ)
  let ν := itemMultI1 invEps k s cert sType
  let color : Fin n → Finset (Fin n) ⊕ Fin n := fun j ↦
    if binSize s' (P'.part j) < 1 + Δ then Sum.inl (P'.part j) else Sum.inr j
  let Q' : Finpartition U₁ := subPartitionOfColor U₁ color
  have hkeep_good : ∀ B ∈ P'.parts, binSize s' B < 1 + Δ → B ∈ Q'.parts := by
    intro B hBP hBlt
    rw [mem_parts_subPartitionOfColor_iff]
    refine ⟨Finset.nonempty_iff_ne_empty.mpr (P'.ne_bot hBP), P'.le hBP, Sum.inl B, fun j ↦ ?_⟩
    refine ⟨fun hjB ↦ ⟨P'.le hBP hjB, by
      dsimp only [color]; rw [P'.part_eq_of_mem hBP hjB, ite_eq_left hBlt]⟩, fun ⟨hjU, hcol⟩ ↦ ?_⟩
    dsimp only [color] at hcol
    by_cases hjlt : binSize s' (P'.part j) < 1 + Δ
    · rw [ite_eq_left hjlt, Sum.inl.injEq] at hcol; exact hcol ▸ P'.mem_part hjU
    · rw [ite_eq_right hjlt] at hcol; simp at hcol
  have hP'_le_Q' : rewardI1 Δ k s' P' ≤ rewardI1 Δ k s' Q' := by
    rw [rewardI1_eq_card_filter, rewardI1_eq_card_filter]
    refine Finset.card_le_card fun B hB ↦ ?_
    rw [Finset.mem_filter] at hB ⊢
    exact ⟨hkeep_good B hB.1 (isGoodBinI1_iff.mp hB.2).2, hB.2⟩
  have hQ'_lt : ∀ B ∈ Q'.parts, binSize s' B < 1 + Δ := by
    intro B hBQ
    rw [mem_parts_subPartitionOfColor_iff] at hBQ
    rcases hBQ with ⟨⟨a, haB⟩, hBU, k₀, hk⟩
    have haU : a ∈ U₁ := hBU haB
    have hca : color a = k₀ := ((hk a).mp haB).2
    have hs0 : ∀ j, 0 ≤ s' j := fun j ↦
      le_trans (isValidSizes_iff.mp hs j).1.le (le_roundUpSizeI1 invEps k s _ j)
    cases k₀ with
    | inl B₀ =>
      have halt : binSize s' (P'.part a) < 1 + Δ := by
        by_contra h; dsimp only [color] at hca; rw [ite_eq_right h] at hca; cases hca
      dsimp only [color] at hca; rw [ite_eq_left halt, Sum.inl.injEq] at hca
      have hsub : B ⊆ P'.part a := fun j hjB ↦ by
        have hcj := ((hk j).mp hjB).2; have hjU := ((hk j).mp hjB).1
        dsimp only [color] at hcj
        by_cases hjlt : binSize s' (P'.part j) < 1 + Δ
        · rw [ite_eq_left hjlt, ← hca, Sum.inl.injEq] at hcj; exact hcj ▸ P'.mem_part hjU
        · rw [ite_eq_right hjlt] at hcj; cases hcj
      exact lt_of_le_of_lt (binSize_mono hs0 hsub) halt
    | inr j₀ =>
      have hsub : B ⊆ {a} := fun j hjB ↦ by
        have hcj := ((hk j).mp hjB).2; dsimp only [color] at hca hcj
        by_cases halt : binSize s' (P'.part a) < 1 + Δ
        · rw [ite_eq_left halt] at hca; cases hca
        · rw [ite_eq_right halt, Sum.inr.injEq] at hca
          by_cases hjlt : binSize s' (P'.part j) < 1 + Δ
          · rw [ite_eq_left hjlt] at hcj; cases hcj
          · rw [ite_eq_right hjlt, Sum.inr.injEq] at hcj
            exact Finset.mem_singleton.mpr (hcj.trans hca.symm)
      have hle : binSize s' B ≤ binSize s' {a} := binSize_mono hs0 hsub
      rw [binSize_singleton] at hle
      linarith [(roundUpSizeI1_bounds_of_mem (invEps := invEps) hs haU).2]
  have hbin_sum : ∀ B ⊆ U₁, binSize s' B =
      ∑ i : Fin m, ((B.filter fun j ↦ s' j = sType i).card : ℝ) * sType i := by
    intro B hBU
    calc binSize s' B = ∑ j ∈ B, s' j := binSize_def s' B
      _ = ∑ j ∈ B, ∑ i : Fin m, if s' j = sType i then sType i else 0 :=
          Finset.sum_congr rfl fun j hj ↦ by
            obtain ⟨i, hi⟩ := eσ.surjective ⟨s' j, mem_distinctSizesI1_iff.mpr ⟨j, hBU hj, rfl⟩⟩
            have hsi : s' j = sType i := by dsimp only [sType]; rw [sizeTypeI1_apply, hi]
            rw [Finset.sum_eq_single i]
            · simp [hsi]
            · intro i' _ hne
              exact ite_eq_right fun heq ↦ hne (sizeTypeI1_injective eσ (heq.symm.trans hsi))
            · intro hmem; exact False.elim (hmem (Finset.mem_univ i))
      _ = ∑ i : Fin m, ∑ j ∈ B, if s' j = sType i then sType i else 0 := Finset.sum_comm
      _ = ∑ i : Fin m, ((B.filter fun j ↦ s' j = sType i).card : ℝ) * sType i :=
          Finset.sum_congr rfl fun i _ ↦ by
            simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  let fallbackCfg : BinConfigI1 sType Δ := ⟨fun _ ↦ 0, by simpa using by linarith⟩
  let cfgOfBin : Finset (Fin n) → BinConfigI1 sType Δ := fun B ↦
    if h : B ∈ Q'.parts then
      ⟨fun i ↦ (B.filter fun j ↦ s' j = sType i).card,
        by rw [← hbin_sum B (Q'.le h)]; exact hQ'_lt B h⟩
    else fallbackCfg
  have hcfg_counts : ∀ B ∈ Q'.parts, ∀ i : Fin m,
      (cfgOfBin B).counts i = (B.filter fun j ↦ s' j = sType i).card := fun B hB i ↦ by
    dsimp only [cfgOfBin]; rw [dite_eq_left hB]
  have hcfg_total : ∀ B ∈ Q'.parts, (cfgOfBin B).totalSize = binSize s' B := fun B hB ↦ by
    rw [BinConfigI1.totalSize_def, hbin_sum B (Q'.le hB)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hcfg_counts B hB i]
  let x0 : BinConfigI1 sType Δ → ℝ := fun c ↦ ((Q'.parts.filter fun B ↦ cfgOfBin B = c).card : ℝ)
  have hx0_feas : LinearProgramming.IsPrimalFeasible (lpMatrixI1 sType Δ) (lpRHS_I1 ν) x0 := by
    rw [LinearProgramming.isPrimalFeasible_iff]
    refine ⟨funext fun i ↦ ?_, fun _ ↦ Nat.cast_nonneg _⟩
    simp only [Matrix.mulVec, dotProduct, lpMatrixI1_apply, lpRHS_I1_apply, x0]
    have hnat : ∑ c : BinConfigI1 sType Δ,
        c.counts i * (Q'.parts.filter fun B ↦ cfgOfBin B = c).card = ν i := by
      have h1 (c : BinConfigI1 sType Δ) :
          c.counts i * (Q'.parts.filter fun B ↦ cfgOfBin B = c).card =
          ∑ B ∈ Q'.parts, if cfgOfBin B = c then (cfgOfBin B).counts i else 0 := by
        rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
        exact (Finset.sum_congr rfl fun B hB ↦ by rw [(Finset.mem_filter.mp hB).2]).trans
          (Finset.sum_filter _ _)
      simp_rw [h1]; rw [Finset.sum_comm]
      have h2 : ∑ B ∈ Q'.parts, ∑ c : BinConfigI1 sType Δ,
          (if cfgOfBin B = c then (cfgOfBin B).counts i else 0) =
          ∑ B ∈ Q'.parts, (B.filter fun j ↦ s' j = sType i).card :=
        Finset.sum_congr rfl fun B hB ↦ by
          rw [Finset.sum_eq_single (cfgOfBin B)]
          · rw [ite_eq_left rfl, hcfg_counts B hB i]
          · exact fun c _ hne ↦ ite_eq_right (Ne.symm hne)
          · exact fun h ↦ absurd (Finset.mem_univ _) h
      rw [h2, ← Finset.card_biUnion]
      · rw [show ν i = (U₁.filter fun j ↦ s' j = sType i).card from
            itemMultI1_eq_card_filter invEps k s cert sType i]
        congr 1; ext j; simp only [Finset.mem_biUnion, Finset.mem_filter]
        refine ⟨fun ⟨B, hBQ, hjB, hsj⟩ ↦ ⟨Q'.le hBQ hjB, hsj⟩, fun ⟨hjU, hsj⟩ ↦ ?_⟩
        obtain ⟨B, hBQ, hjB⟩ := Finset.mem_biUnion.mp (by rwa [Q'.biUnion_parts])
        exact ⟨B, hBQ, hjB, hsj⟩
      · exact fun B₁ h1 B₂ h2 hne ↦ Disjoint.mono
          (Finset.filter_subset _ _) (Finset.filter_subset _ _) (Q'.disjoint h1 h2 hne)
    exact_mod_cast hnat
  have hQ'_unit_le : (rewardI1 Δ k s' Q' : ℝ) ≤
      ∑ c ∈ Finset.univ.filter (BinConfigI1.isUnitReward δ), x0 c := by
    have hsplit : ∑ c ∈ Finset.univ.filter (BinConfigI1.isUnitReward δ), x0 c =
        ((Q'.parts.filter fun B ↦ (cfgOfBin B).isUnitReward δ).card : ℝ) := by
      dsimp only [x0]
      exact_mod_cast sum_card_filter_eq_filter_card Q'.parts cfgOfBin (BinConfigI1.isUnitReward δ)
    rw [hsplit, rewardI1_eq_card_filter]
    refine Nat.cast_le.mpr (Finset.card_le_card fun B hB ↦ ?_)
    rw [Finset.mem_filter] at hB ⊢
    exact ⟨hB.1, by
      rw [BinConfigI1.isUnitReward_iff, hcfg_total B hB.1]; exact (isGoodBinI1_iff.mp hB.2).1⟩
  have hopt := hxStar.le_dotProduct hx0_feas
  rw [lpObjI1_dotProduct_eq, lpObjI1_dotProduct_eq] at hopt
  exact (show (rewardI1 Δ k s' P' : ℝ) ≤ (rewardI1 Δ k s' Q' : ℝ) by
    exact_mod_cast hP'_le_Q').trans (hQ'_unit_le.trans (by linarith))

theorem lpRowsI1_le_poly {invEps k n : ℕ} (he : 0 < invEps) (hk : 1 ≤ k) (s : Fin n → ℝ)
    (cert : CertificateVec k) : (distinctSizesI1 invEps k s cert).card ≤ invEps ^ 2 * k ^ 4 :=
  card_distinctSizesI1_le_poly he hk s cert

theorem lpColsI1_le_poly {invEps k n m : ℕ} (he : 0 < invEps) (hk : 1 ≤ k) {Δ : ℝ}
    (hΔle : Δ ≤ 1) {s : Fin n → ℝ} (hs : IsValidSizes s) (cert : CertificateVec k)
    (eσ : Fin m ≃ distinctSizesI1 invEps k s cert) [Fintype (BinConfigI1 (sizeTypeI1 eσ) Δ)] :
    Fintype.card (BinConfigI1 (sizeTypeI1 eσ) Δ) ≤ (invEps ^ 2 * k ^ 4 + 1) ^ (2 * k) := by
  have hm : m ≤ invEps ^ 2 * k ^ 4 := by
    rw [← Fintype.card_fin m, Fintype.card_congr eσ, Fintype.card_coe]
    exact card_distinctSizesI1_le_poly he hk s cert
  exact allConfigsI1_card_le_poly hk hΔle hm fun i ↦ (sizeTypeI1_bounds hs eσ i).1

theorem lpMatrixI1_entry_bounds {m k : ℕ} {sType : Fin m → ℝ} {Δ : ℝ}
    (hk : 1 ≤ k) (hΔ : Δ ≤ 1) (hlo : ∀ i : Fin m, 1 / (k : ℝ) ≤ sType i)
    (i : Fin m) (c : BinConfigI1 sType Δ) :
    0 ≤ lpMatrixI1 sType Δ i c ∧ lpMatrixI1 sType Δ i c < (2 * k : ℝ) := by
  rw [lpMatrixI1_apply]
  have hle := Finset.single_le_sum (f := fun j ↦ c.counts j) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ i)
  exact ⟨Nat.cast_nonneg _, by exact_mod_cast lt_of_le_of_lt hle (c.sum_counts_lt hk hΔ hlo)⟩

theorem lpRHS_I1_le_card {invEps k n m : ℕ} (s : Fin n → ℝ) (cert : CertificateVec k)
    (sType : Fin m → ℝ) (i : Fin m) :
    lpRHS_I1 (itemMultI1 invEps k s cert sType) i ≤ (n : ℝ) := by
  classical rw [lpRHS_I1_apply, itemMultI1_eq_card_filter]
  exact_mod_cast (Finset.card_filter_le _ _).trans
    ((Finset.card_le_univ _).trans_eq (Finset.card_fin n))

end ConfigLPI1

section ConstructivePackingI1

private abbrev PackBinSlot {m : ℕ} {sType : Fin m → ℝ} {Δ : ℝ}
    (xInt : BinConfigI1 sType Δ → ℕ) := Σ c : BinConfigI1 sType Δ, Fin (xInt c)

private abbrev PackDemand {m : ℕ} {sType : Fin m → ℝ} {Δ : ℝ}
    (xInt : BinConfigI1 sType Δ → ℕ) (i : Fin m) :=
  Σ b : PackBinSlot xInt, Fin (b.1.counts i)

private noncomputable def packBucket (invEps k : ℕ) {n m : ℕ} (s : Fin n → ℝ)
    (cert : CertificateVec k) (sType : Fin m → ℝ) (i : Fin m) : Finset (Fin n) := by
  classical exact (subproblemI1Set k s cert).filter fun j ↦
    roundUpSizeI1 invEps k s (fun ψ ↦ (cert ψ).1) j = sType i

private lemma card_packBucket (invEps k : ℕ) {n m : ℕ} (s : Fin n → ℝ)
    (cert : CertificateVec k) (sType : Fin m → ℝ) (i : Fin m) :
    (packBucket invEps k s cert sType i).card = itemMultI1 invEps k s cert sType i := by
  classical simpa [packBucket] using (itemMultI1_eq_card_filter invEps k s cert sType i).symm

private lemma card_packDemand {m : ℕ} {sType : Fin m → ℝ} {Δ : ℝ}
    [Fintype (BinConfigI1 sType Δ)] (xInt : BinConfigI1 sType Δ → ℕ) (i : Fin m) :
    Fintype.card (PackDemand xInt i) = ∑ c : BinConfigI1 sType Δ, c.counts i * xInt c := by
  classical
  simp only [PackDemand, PackBinSlot, Fintype.card_sigma, Fintype.card_fin]
  rw [Fintype.sum_sigma]; exact Finset.sum_congr rfl fun c _ ↦ by simp [mul_comm]

private noncomputable def packAssign {invEps k n m : ℕ} {s : Fin n → ℝ} {cert : CertificateVec k}
    {sType : Fin m → ℝ} {Δ : ℝ} [Fintype (BinConfigI1 sType Δ)] (xInt : BinConfigI1 sType Δ → ℕ)
    (hxInt : ∀ i : Fin m, ∑ c, c.counts i * xInt c ≤ itemMultI1 invEps k s cert sType i)
    (i : Fin m) (d : PackDemand xInt i) : Fin n := by
  classical
  have hlt : (Fintype.equivFin (PackDemand xInt i) d).1 <
      (packBucket invEps k s cert sType i).card := by
    rw [card_packBucket]
    exact lt_of_lt_of_le (Fintype.equivFin (PackDemand xInt i) d).2
      (by rw [card_packDemand xInt i]; exact hxInt i)
  exact ((packBucket invEps k s cert sType i).equivFin.symm
    ⟨(Fintype.equivFin (PackDemand xInt i) d).1, hlt⟩).1

private lemma packAssign_mem_bucket {invEps k n m : ℕ} {s : Fin n → ℝ} {cert : CertificateVec k}
    {sType : Fin m → ℝ} {Δ : ℝ} [Fintype (BinConfigI1 sType Δ)] (xInt : BinConfigI1 sType Δ → ℕ)
    (hxInt : ∀ i : Fin m, ∑ c, c.counts i * xInt c ≤ itemMultI1 invEps k s cert sType i)
    (i : Fin m) (d : PackDemand xInt i) :
    packAssign xInt hxInt i d ∈ packBucket invEps k s cert sType i := by
  classical dsimp only [packAssign]; exact ((packBucket invEps k s cert sType i).equivFin.symm _).2

private lemma packAssign_inj {invEps k n m : ℕ} {s : Fin n → ℝ} {cert : CertificateVec k}
    {sType : Fin m → ℝ} {Δ : ℝ} [Fintype (BinConfigI1 sType Δ)] (xInt : BinConfigI1 sType Δ → ℕ)
    (hxInt : ∀ i : Fin m, ∑ c, c.counts i * xInt c ≤ itemMultI1 invEps k s cert sType i)
    (i : Fin m) : Function.Injective (packAssign xInt hxInt i) := by
  classical
  intro d₁ d₂ h; dsimp only [packAssign] at h
  have h1 := congrArg Fin.val
    ((packBucket invEps k s cert sType i).equivFin.symm.injective (Subtype.ext h))
  exact (Fintype.equivFin (PackDemand xInt i)).injective (Fin.ext h1)

private noncomputable def packItem {invEps k n m : ℕ} {s : Fin n → ℝ} {cert : CertificateVec k}
    {sType : Fin m → ℝ} {Δ : ℝ} [Fintype (BinConfigI1 sType Δ)] (xInt : BinConfigI1 sType Δ → ℕ)
    (hxInt : ∀ i : Fin m, ∑ c, c.counts i * xInt c ≤ itemMultI1 invEps k s cert sType i)
    (p : Σ i : Fin m, PackDemand xInt i) : Fin n := packAssign xInt hxInt p.1 p.2

private lemma packItem_injective {invEps k n m : ℕ} {s : Fin n → ℝ} {cert : CertificateVec k}
    (eσ : Fin m ≃ distinctSizesI1 invEps k s cert) {Δ : ℝ}
    [Fintype (BinConfigI1 (sizeTypeI1 eσ) Δ)] (xInt : BinConfigI1 (sizeTypeI1 eσ) Δ → ℕ)
    (hxInt : ∀ i : Fin m,
      ∑ c, c.counts i * xInt c ≤ itemMultI1 invEps k s cert (sizeTypeI1 eσ) i) :
    Function.Injective (packItem xInt hxInt) := by
  classical
  rintro ⟨i₁, d₁⟩ ⟨i₂, d₂⟩ h; dsimp only [packItem] at h
  have hm1 := packAssign_mem_bucket xInt hxInt i₁ d₁
  have hm2 := packAssign_mem_bucket xInt hxInt i₂ d₂
  simp only [packBucket, Finset.mem_filter] at hm1 hm2
  have hi_eq : i₁ = i₂ := sizeTypeI1_injective eσ (hm1.2.symm.trans (by rw [h, hm2.2]))
  subst hi_eq; exact congrArg (Sigma.mk i₁) (packAssign_inj xInt hxInt i₁ h)

private lemma packAssign_slot_inj {invEps k n m : ℕ} {s : Fin n → ℝ} {cert : CertificateVec k}
    (eσ : Fin m ≃ distinctSizesI1 invEps k s cert) {Δ : ℝ}
    [Fintype (BinConfigI1 (sizeTypeI1 eσ) Δ)] (xInt : BinConfigI1 (sizeTypeI1 eσ) Δ → ℕ)
    (hxInt : ∀ i : Fin m,
      ∑ c, c.counts i * xInt c ≤ itemMultI1 invEps k s cert (sizeTypeI1 eσ) i)
    (b : PackBinSlot xInt) {i₁ i₂ : Fin m} {r₁ : Fin (b.1.counts i₁)} {r₂ : Fin (b.1.counts i₂)}
    (heq : packAssign xInt hxInt i₁ ⟨b, r₁⟩ = packAssign xInt hxInt i₂ ⟨b, r₂⟩) :
    (⟨i₁, r₁⟩ : Σ i : Fin m, Fin (b.1.counts i)) = ⟨i₂, r₂⟩ := by
  have hitem : packItem xInt hxInt ⟨i₁, ⟨b, r₁⟩⟩ = packItem xInt hxInt ⟨i₂, ⟨b, r₂⟩⟩ := heq
  have hi : i₁ = i₂ := congrArg Sigma.fst (packItem_injective eσ xInt hxInt hitem)
  subst hi
  have hd : (⟨b, r₁⟩ : PackDemand xInt i₁) = ⟨b, r₂⟩ := packAssign_inj xInt hxInt i₁ heq
  have hr : r₁ = r₂ := eq_of_heq (Sigma.ext_iff.mp hd).2; subst hr; rfl

private noncomputable def packOwner {invEps k n m : ℕ} {s : Fin n → ℝ} {cert : CertificateVec k}
    {sType : Fin m → ℝ} {Δ : ℝ} [Fintype (BinConfigI1 sType Δ)] (xInt : BinConfigI1 sType Δ → ℕ)
    (hxInt : ∀ i : Fin m, ∑ c, c.counts i * xInt c ≤ itemMultI1 invEps k s cert sType i)
    (j : Fin n) : Option (PackBinSlot xInt) := by
  classical exact if h : ∃ p, packItem xInt hxInt p = j then some h.choose.2.1 else none

private noncomputable def packColor {invEps k n m : ℕ} {s : Fin n → ℝ} {cert : CertificateVec k}
    {sType : Fin m → ℝ} {Δ : ℝ} [Fintype (BinConfigI1 sType Δ)] (xInt : BinConfigI1 sType Δ → ℕ)
    (hxInt : ∀ i : Fin m, ∑ c, c.counts i * xInt c ≤ itemMultI1 invEps k s cert sType i)
    (j : Fin n) : PackBinSlot xInt ⊕ Fin n :=
  match packOwner xInt hxInt j with | some b => Sum.inl b | none => Sum.inr j

private lemma packOwner_assign_eq {invEps k n m : ℕ} {s : Fin n → ℝ} {cert : CertificateVec k}
    (eσ : Fin m ≃ distinctSizesI1 invEps k s cert) {Δ : ℝ}
    [Fintype (BinConfigI1 (sizeTypeI1 eσ) Δ)] (xInt : BinConfigI1 (sizeTypeI1 eσ) Δ → ℕ)
    (hxInt : ∀ i : Fin m,
      ∑ c, c.counts i * xInt c ≤ itemMultI1 invEps k s cert (sizeTypeI1 eσ) i)
    (b : PackBinSlot xInt) (i : Fin m) (r : Fin (b.1.counts i)) :
    packOwner xInt hxInt (packAssign xInt hxInt i ⟨b, r⟩) = some b := by
  have hex : ∃ p, packItem xInt hxInt p = packItem xInt hxInt ⟨i, ⟨b, r⟩⟩ :=
    ⟨⟨i, ⟨b, r⟩⟩, rfl⟩
  have hch : hex.choose = ⟨i, ⟨b, r⟩⟩ := packItem_injective eσ xInt hxInt hex.choose_spec
  change packOwner xInt hxInt (packItem xInt hxInt ⟨i, ⟨b, r⟩⟩) = some b
  rw [packOwner, dite_eq_left hex, hch]

private lemma packOwner_eq_some {invEps k n m : ℕ} {s : Fin n → ℝ} {cert : CertificateVec k}
    {sType : Fin m → ℝ} {Δ : ℝ} [Fintype (BinConfigI1 sType Δ)] (xInt : BinConfigI1 sType Δ → ℕ)
    (hxInt : ∀ i : Fin m, ∑ c, c.counts i * xInt c ≤ itemMultI1 invEps k s cert sType i)
    {j : Fin n} {b : PackBinSlot xInt} (ho : packOwner xInt hxInt j = some b) :
    j ∈ subproblemI1Set k s cert ∧ ∃ (i : Fin m) (r : Fin (b.1.counts i)),
      packAssign xInt hxInt i ⟨b, r⟩ = j := by
  rw [packOwner] at ho
  by_cases hex : ∃ p, packItem xInt hxInt p = j
  · rw [dite_eq_left hex, Option.some.injEq] at ho
    have hspec : packItem xInt hxInt hex.choose = j := hex.choose_spec
    rcases hch : hex.choose with ⟨i, ⟨b', r⟩⟩
    rw [hch] at ho hspec; subst ho; dsimp only [packItem] at hspec
    have hm := packAssign_mem_bucket xInt hxInt i ⟨b', r⟩
    simp only [packBucket, Finset.mem_filter] at hm; rw [hspec] at hm
    exact ⟨hm.1, i, r, hspec⟩
  · rw [dite_eq_right hex] at ho; cases ho

/-- Constructive packing of an integer configuration vector `xInt` (satisfying
`∑ c, c.counts i * xInt c ≤ ν i` for all item types `i`) into a `Finpartition` of
`subproblemI1Set k s cert`, placing leftover items in dedicated singleton bins. -/
noncomputable def packConfigsI1 {invEps k n m : ℕ} {s : Fin n → ℝ}
    {cert : CertificateVec k} (eσ : Fin m ≃ distinctSizesI1 invEps k s cert) {Δ : ℝ}
    [Fintype (BinConfigI1 (sizeTypeI1 eσ) Δ)] (xInt : BinConfigI1 (sizeTypeI1 eσ) Δ → ℕ)
    (hxInt : ∀ i : Fin m,
      ∑ c, c.counts i * xInt c ≤ itemMultI1 invEps k s cert (sizeTypeI1 eσ) i) :
    Finpartition (subproblemI1Set k s cert) :=
  subPartitionOfColor (subproblemI1Set k s cert) (packColor xInt hxInt)

theorem rewardI1_packConfigsI1_ge {invEps k n m : ℕ} {s : Fin n → ℝ}
    (hs : IsValidSizes s) {cert : CertificateVec k}
    (eσ : Fin m ≃ distinctSizesI1 invEps k s cert) {Δ : ℝ}
    [Fintype (BinConfigI1 (sizeTypeI1 eσ) Δ)]
    [DecidablePred (BinConfigI1.isUnitReward (sType := sizeTypeI1 eσ) (Δ := Δ) (1 / (k : ℝ)))]
    (xInt : BinConfigI1 (sizeTypeI1 eσ) Δ → ℕ)
    (hxInt : ∀ i : Fin m,
      ∑ c, c.counts i * xInt c ≤ itemMultI1 invEps k s cert (sizeTypeI1 eσ) i) :
    ∑ c ∈ Finset.univ.filter (BinConfigI1.isUnitReward (1 / (k : ℝ))), xInt c ≤
      rewardI1 Δ k (roundUpSizeI1 invEps k s fun ψ ↦ (cert ψ).1)
        (packConfigsI1 eσ xInt hxInt) := by
  classical
  let s' := roundUpSizeI1 invEps k s fun ψ ↦ (cert ψ).1
  let δ : ℝ := 1 / (k : ℝ)
  let P_out := packConfigsI1 eσ xInt hxInt
  let packedBin : PackBinSlot xInt → Finset (Fin n) := fun b ↦
    (Finset.univ : Finset (Σ i : Fin m, Fin (b.1.counts i))).image
      fun p ↦ packAssign xInt hxInt p.1 ⟨b, p.2⟩
  let unitSlots : Finset (PackBinSlot xInt) := Finset.univ.filter fun b ↦ b.1.isUnitReward δ
  have hunit_nonempty : ∀ b ∈ unitSlots, ∃ i : Fin m, 0 < b.1.counts i := fun b hb ↦ by
    have hlo : 1 + δ ≤ b.1.totalSize := (Finset.mem_filter.mp hb).2
    have hδ0 : 0 ≤ δ := by positivity
    have hle : b.1.totalSize ≤ ∑ i : Fin m, (b.1.counts i : ℝ) := by
      rw [BinConfigI1.totalSize_def]
      exact Finset.sum_le_sum fun i _ ↦ by
        simpa using mul_le_mul_of_nonneg_left (sizeTypeI1_bounds hs eσ i).2 (Nat.cast_nonneg _)
    by_contra! hzero
    have hsum0 : ∑ i : Fin m, (b.1.counts i : ℝ) = 0 := by
      simp [Nat.eq_zero_of_le_zero (hzero _)]
    linarith
  have hpacked_props : ∀ b ∈ unitSlots, packedBin b ∈ P_out.parts ∧
      IsGoodBinI1 Δ δ s' (packedBin b) := fun b hb ↦ by
    obtain ⟨i₀, hi0⟩ := hunit_nonempty b hb
    have hmemP : packedBin b ∈ P_out.parts := by
      dsimp only [P_out, packConfigsI1]; rw [mem_parts_subPartitionOfColor_iff]
      refine ⟨⟨packAssign xInt hxInt i₀ ⟨b, ⟨0, hi0⟩⟩,
          Finset.mem_image.mpr ⟨⟨i₀, ⟨0, hi0⟩⟩, Finset.mem_univ _, rfl⟩⟩, ?_, Sum.inl b, fun j ↦ ?_⟩
      · intro j hj; rcases Finset.mem_image.mp hj with ⟨⟨i, r⟩, _, rfl⟩
        exact (Finset.mem_filter.mp (packAssign_mem_bucket xInt hxInt i ⟨b, r⟩)).1
      · constructor
        · intro hj; rcases Finset.mem_image.mp hj with ⟨⟨i, r⟩, _, rfl⟩
          exact ⟨(Finset.mem_filter.mp (packAssign_mem_bucket xInt hxInt i ⟨b, r⟩)).1,
            by dsimp only [packColor]; rw [packOwner_assign_eq eσ xInt hxInt b i r]⟩
        · rintro ⟨_, hcol⟩; dsimp only [packColor] at hcol
          cases ho : packOwner xInt hxInt j with
          | none => rw [ho] at hcol; simp at hcol
          | some b' =>
            rw [ho, Sum.inl.injEq] at hcol; subst hcol
            obtain ⟨_, i, r, rfl⟩ := packOwner_eq_some xInt hxInt ho
            exact Finset.mem_image.mpr ⟨⟨i, r⟩, Finset.mem_univ _, rfl⟩
    have hbin_size : binSize s' (packedBin b) = b.1.totalSize := by
      rw [binSize_def, Finset.sum_image fun ⟨_, _⟩ _ ⟨_, _⟩ _ heq ↦
          packAssign_slot_inj eσ xInt hxInt b heq, Fintype.sum_sigma, BinConfigI1.totalSize_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hconst : ∀ r : Fin (b.1.counts i),
          s' (packAssign xInt hxInt i ⟨b, r⟩) = sizeTypeI1 eσ i :=
        fun r ↦ (Finset.mem_filter.mp (packAssign_mem_bucket xInt hxInt i ⟨b, r⟩)).2
      simp_rw [hconst, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hunit : 1 + δ ≤ b.1.totalSize :=
      BinConfigI1.isUnitReward_iff.mp (Finset.mem_filter.mp hb).2
    exact ⟨hmemP, isGoodBinI1_iff.mpr ⟨by linarith, by linarith [b.1.totalSize_lt]⟩⟩
  have hcard_le : unitSlots.card ≤ rewardI1 Δ k s' P_out := by
    rw [rewardI1_eq_card_filter]
    refine Finset.card_le_card_of_injOn packedBin
      (fun b hb ↦ by rw [Finset.mem_coe, Finset.mem_filter]; exact hpacked_props b hb)
      fun b₁ hb₁ b₂ hb₂ heq ↦ ?_
    obtain ⟨i₁, hi1⟩ := hunit_nonempty b₁ (Finset.mem_coe.mp hb₁)
    have hj2 : packAssign xInt hxInt i₁ ⟨b₁, ⟨0, hi1⟩⟩ ∈ packedBin b₂ :=
      heq ▸ Finset.mem_image.mpr ⟨⟨i₁, ⟨0, hi1⟩⟩, Finset.mem_univ _, rfl⟩
    rcases Finset.mem_image.mp hj2 with ⟨⟨i₂, r₂⟩, _, hj_eq⟩
    have ho2 := packOwner_assign_eq eσ xInt hxInt b₂ i₂ r₂
    rw [hj_eq] at ho2
    exact Option.some.inj ((packOwner_assign_eq eσ xInt hxInt b₁ i₁ ⟨0, hi1⟩).symm.trans ho2)
  have hunit_card : unitSlots.card =
      ∑ c ∈ Finset.univ.filter (BinConfigI1.isUnitReward δ), xInt c := by
    rw [Finset.card_filter, Fintype.sum_sigma, Finset.sum_filter]
    exact Finset.sum_congr rfl fun c _ ↦ by split_ifs <;> simp
  exact hunit_card ▸ hcard_le

private noncomputable def chosenConfigSolI1 {invEps k n m : ℕ} {Δ : ℝ} (hΔpos : 0 < Δ)
    {s : Fin n → ℝ} (hs : IsValidSizes s) (cert : CertificateVec k)
    (eσ : Fin m ≃ distinctSizesI1 invEps k s cert)
    [Fintype (BinConfigI1 (sizeTypeI1 eσ) Δ)] : BinConfigI1 (sizeTypeI1 eσ) Δ → ℝ :=
  (exists_basicOptimal_configLPI1 (itemMultI1 invEps k s cert (sizeTypeI1 eσ))
    (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
    (fun i ↦ by linarith [(sizeTypeI1_bounds hs eσ i).2])
    (fun i ↦ (sizeTypeI1_bounds hs eσ i).2)).choose

private lemma chosenConfigSolI1_spec {invEps k n m : ℕ} {Δ : ℝ} (hΔpos : 0 < Δ)
    {s : Fin n → ℝ} (hs : IsValidSizes s) (cert : CertificateVec k)
    (eσ : Fin m ≃ distinctSizesI1 invEps k s cert) [Fintype (BinConfigI1 (sizeTypeI1 eσ) Δ)] :
    LinearProgramming.IsBasicOptimal (lpMatrixI1 (sizeTypeI1 eσ) Δ)
      (lpRHS_I1 (itemMultI1 invEps k s cert (sizeTypeI1 eσ)))
      (lpObjI1 (sizeTypeI1 eσ) Δ (1 / (k : ℝ))) (chosenConfigSolI1 hΔpos hs cert eσ) ∧
    (LinearProgramming.posCoords (chosenConfigSolI1 hΔpos hs cert eσ)).card ≤ m :=
  (exists_basicOptimal_configLPI1 (itemMultI1 invEps k s cert (sizeTypeI1 eσ))
    (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
    (fun i ↦ by linarith [(sizeTypeI1_bounds hs eσ i).2])
    (fun i ↦ (sizeTypeI1_bounds hs eσ i).2)).choose_spec

private lemma floor_chosenConfigSolI1_le {invEps k n m : ℕ} {Δ : ℝ} (hΔpos : 0 < Δ)
    {s : Fin n → ℝ} (hs : IsValidSizes s) (cert : CertificateVec k)
    (eσ : Fin m ≃ distinctSizesI1 invEps k s cert) [Fintype (BinConfigI1 (sizeTypeI1 eσ) Δ)]
    (i : Fin m) :
    ∑ c : BinConfigI1 (sizeTypeI1 eσ) Δ,
      c.counts i * Nat.floor (chosenConfigSolI1 hΔpos hs cert eσ c) ≤
      itemMultI1 invEps k s cert (sizeTypeI1 eσ) i := by
  classical
  have hfeas := (chosenConfigSolI1_spec hΔpos hs cert eσ).1.isPrimalFeasible
  have hle_real : ((∑ c : BinConfigI1 (sizeTypeI1 eσ) Δ,
      c.counts i * Nat.floor (chosenConfigSolI1 hΔpos hs cert eσ c) : ℕ) : ℝ) ≤
      (itemMultI1 invEps k s cert (sizeTypeI1 eσ) i : ℝ) := by
    push_cast
    calc ∑ c : BinConfigI1 (sizeTypeI1 eσ) Δ,
          (c.counts i : ℝ) * (Nat.floor (chosenConfigSolI1 hΔpos hs cert eσ c) : ℝ)
        ≤ ∑ c : BinConfigI1 (sizeTypeI1 eσ) Δ,
            (c.counts i : ℝ) * chosenConfigSolI1 hΔpos hs cert eσ c :=
          Finset.sum_le_sum fun c _ ↦
            mul_le_mul_of_nonneg_left (Nat.floor_le (hfeas.nonneg c)) (Nat.cast_nonneg _)
      _ = (lpMatrixI1 (sizeTypeI1 eσ) Δ *ᵥ chosenConfigSolI1 hΔpos hs cert eσ) i := rfl
      _ = (itemMultI1 invEps k s cert (sizeTypeI1 eσ) i : ℝ) := congrFun hfeas.mulVec_eq i
  exact Nat.cast_le.mp hle_real

/-- Constructive AFPTAS output partition for subproblem $I_1$ obtained by rounding down a basic
optimal solution `xStar` of the $I_1$ configuration LP and packing `⌊xStar c⌋` bins per
configuration. -/
noncomputable def solveSubproblemI1 (invEps : ℕ) {n : ℕ} {Δ : ℝ} (hΔpos : 0 < Δ) (hΔle : Δ ≤ 1)
    {s : Fin n → ℝ} (hs : IsValidSizes s) (cert : CertificateVec (invDeltaNat Δ)) :
    Finpartition (subproblemI1Set (invDeltaNat Δ) s cert) := by
  classical
  let k := invDeltaNat Δ
  have hk : 1 ≤ k := by have := four_le_invDeltaNat hΔpos hΔle; omega
  let eσ := (distinctSizesI1 invEps k s cert).equivFin.symm
  let := fintypeBinConfigI1 hk hΔle fun i ↦ (sizeTypeI1_bounds hs eσ i).1
  exact packConfigsI1 eσ (fun c ↦ Nat.floor (chosenConfigSolI1 hΔpos hs cert eσ c))
    (floor_chosenConfigSolI1_le hΔpos hs cert eσ)

theorem solveSubproblemI1_rewardI1_ge {invEps n : ℕ} {Δ : ℝ} (hΔpos : 0 < Δ) (hΔle : Δ ≤ 1)
    (he : 0 < invEps) {s : Fin n → ℝ} (hs : IsValidSizes s)
    (cert : CertificateVec (invDeltaNat Δ))
    (P' : Finpartition (subproblemI1Set (invDeltaNat Δ) s cert)) :
    (rewardI1 Δ (invDeltaNat Δ)
        (roundUpSizeI1 invEps (invDeltaNat Δ) s fun ψ ↦ (cert ψ).1) P' : ℝ) -
      (invEps ^ 2 * invDeltaNat Δ ^ 4 : ℝ) ≤
      (rewardI1 Δ (invDeltaNat Δ)
        (roundUpSizeI1 invEps (invDeltaNat Δ) s fun ψ ↦ (cert ψ).1)
        (solveSubproblemI1 invEps hΔpos hΔle hs cert) : ℝ) := by
  classical
  let k := invDeltaNat Δ
  have hk : 1 ≤ k := by have := four_le_invDeltaNat hΔpos hΔle; omega
  let eσ := (distinctSizesI1 invEps k s cert).equivFin.symm
  let := fintypeBinConfigI1 hk hΔle fun i ↦ (sizeTypeI1_bounds hs eσ i).1
  let xStar := chosenConfigSolI1 hΔpos hs cert eσ
  obtain ⟨hxOpt, hxCard⟩ := chosenConfigSolI1_spec hΔpos hs cert eσ
  let xFloor : BinConfigI1 (sizeTypeI1 eσ) Δ → ℕ := fun c ↦ Nat.floor (xStar c)
  have hlem5 := lemopt_I1 hΔpos hs cert eσ P' hxOpt.isPrimalOptimal
  have hpack_r : (∑ c ∈ Finset.univ.filter (BinConfigI1.isUnitReward (1 / (k : ℝ))),
      (xFloor c : ℝ)) ≤ (rewardI1 Δ k (roundUpSizeI1 invEps k s fun ψ ↦ (cert ψ).1)
        (solveSubproblemI1 invEps hΔpos hΔle hs cert) : ℝ) := by
    exact_mod_cast rewardI1_packConfigsI1_ge hs eσ xFloor
      (floor_chosenConfigSolI1_le hΔpos hs cert eσ)
  let S₁ := Finset.univ.filter (BinConfigI1.isUnitReward (sType := sizeTypeI1 eσ) (Δ := Δ)
    (1 / (k : ℝ)))
  have hgap : ∑ c ∈ S₁, xStar c - ∑ c ∈ S₁, (xFloor c : ℝ) ≤ (invEps ^ 2 * k ^ 4 : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ c ∈ S₁, xStar c - (xFloor c : ℝ) ≤
        if c ∈ LinearProgramming.posCoords xStar then (1 : ℝ) else 0 := fun c _ ↦ by
      by_cases hc : c ∈ LinearProgramming.posCoords xStar
      · rw [ite_eq_left hc]; linarith [Nat.lt_floor_add_one (xStar c)]
      · rw [ite_eq_right hc]
        have hx0 : xStar c = 0 := (LinearProgramming.notMem_posCoords_iff_eq_zero_of_nonneg
          hxOpt.isPrimalFeasible.nonneg).mp hc
        simp [xFloor, hx0]
    calc ∑ c ∈ S₁, (xStar c - (xFloor c : ℝ))
        ≤ ∑ c ∈ S₁, (if c ∈ LinearProgramming.posCoords xStar then (1 : ℝ) else 0) :=
          Finset.sum_le_sum hterm
      _ = ((S₁.filter fun c ↦ c ∈ LinearProgramming.posCoords xStar).card : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ((LinearProgramming.posCoords xStar).card : ℝ) := by
          exact_mod_cast Finset.card_le_card fun c hc ↦ (Finset.mem_filter.mp hc).2
      _ ≤ ((distinctSizesI1 invEps k s cert).card : ℝ) := by exact_mod_cast hxCard
      _ ≤ (invEps ^ 2 * k ^ 4 : ℝ) := by exact_mod_cast card_distinctSizesI1_le_poly he hk s cert
  linarith

/-- **Lemma 6 (`GRBC_arxiv.tex` lines 283–294)**: for any partition `P` of `U₁` satisfying
`HasCertHalfI1`, the constructive partition `solveSubproblemI1 invEps hΔpos hΔle hs cert` achieves
near-exact reward at least `(1 - 1 / invEps) * rewardI1 Δ k s P - invEps ^ 2 * k ^ 4`. -/
theorem subproblemI1_approx {invEps n : ℕ} {Δ : ℝ} (hΔpos : 0 < Δ) (hΔle : Δ ≤ 1)
    (he : 12 ≤ invEps) {s : Fin n → ℝ} (hs : IsValidSizes s)
    (cert : CertificateVec (invDeltaNat Δ))
    (hcert : IsValidCert Δ (1 / (invEps : ℝ)) s cert)
    (P : Finpartition (subproblemI1Set (invDeltaNat Δ) s cert))
    (hP : HasCertHalfI1 Δ (invDeltaNat Δ) s cert P) :
    (1 - 1 / (invEps : ℝ)) * (rewardI1 Δ (invDeltaNat Δ) s P : ℝ) -
        (invEps ^ 2 * invDeltaNat Δ ^ 4 : ℝ) ≤
      (nebcRewardOnU1 Δ s (solveSubproblemI1 invEps hΔpos hΔle hs cert) : ℝ) := by
  obtain ⟨P', hP'⟩ := lingroup1_roundup_ge hΔpos hΔle he hs cert hcert P hP
  have h1 := solveSubproblemI1_rewardI1_ge hΔpos hΔle (by omega : 0 < invEps) hs cert P'
  have h2 := (Nat.cast_le (α := ℝ)).mpr
    (lingroup1_sound (invEps := invEps) hΔpos hΔle hs cert
      (solveSubproblemI1 invEps hΔpos hΔle hs cert))
  linarith

end ConstructivePackingI1

end Papers.arxiv_2202_10904
