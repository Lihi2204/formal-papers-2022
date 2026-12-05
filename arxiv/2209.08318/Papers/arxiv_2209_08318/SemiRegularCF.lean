module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuto Nakajima, Hiroki Takahasi, "Hausdorff
   dimension of sets with restricted, slowly growing partial quotients in semi-regular continued
   fractions", arXiv:2209.08318, https://arxiv.org/abs/2209.08318. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.PSeries
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Semi-Regular Continued Fractions and Exponent of Convergence

Foundational semi-regular continued fraction (SRCF) machinery from Sections 1 and 2.1 (Lemma `IFS`
and equation `normal`) of Nakajima and Takahasi (`arXiv:2209.08318`). All results live in
`namespace Papers.arxiv_2209_08318` under the standard Lean axioms.
-/

namespace Papers.arxiv_2209_08318
open Filter Topology
public section

/-! ### Unit Irrationals and Sign Sequences -/

/-- The set `𝕀 = (0, 1) \ ℚ` of irrational numbers in `(0, 1)`. -/
def irrationalUnit : Set ℝ := {x : ℝ | 0 < x ∧ x < 1 ∧ Irrational x}
theorem irrationalUnit_def : irrationalUnit = {x : ℝ | 0 < x ∧ x < 1 ∧ Irrational x} := by rfl
@[simp] theorem mem_irrationalUnit_iff (x : ℝ) :
    x ∈ irrationalUnit ↔ 0 < x ∧ x < 1 ∧ Irrational x := by rfl
theorem irrationalUnit_subset_Ioo : irrationalUnit ⊆ Set.Ioo 0 1 := fun _ h ↦ ⟨h.1, h.2.1⟩
theorem irrationalUnit_subset_Icc : irrationalUnit ⊆ Set.Icc 0 1 := fun _ h ↦ ⟨h.1.le, h.2.1.le⟩

/-- A sign sequence `σ : ℕ → ℤ` taking values in `{-1, 1}`. -/
def IsSignSeq (σ : ℕ → ℤ) : Prop := ∀ n : ℕ, σ n = 1 ∨ σ n = -1
theorem isSignSeq_def : IsSignSeq = fun σ : ℕ → ℤ ↦ ∀ n : ℕ, σ n = 1 ∨ σ n = -1 := by rfl
@[simp] theorem isSignSeq_iff (σ : ℕ → ℤ) : IsSignSeq σ ↔ ∀ n, σ n = 1 ∨ σ n = -1 := by rfl
theorem IsSignSeq.abs_eq_one {σ : ℕ → ℤ} (hσ : IsSignSeq σ) (n : ℕ) : |σ n| = 1 := by
  rcases hσ n with h | h <;> simp [h]
theorem IsSignSeq.shift {σ : ℕ → ℤ} (hσ : IsSignSeq σ) : IsSignSeq (fun n ↦ σ (n + 1)) :=
  fun n ↦ hσ (n + 1)
theorem IsSignSeq.drop {σ : ℕ → ℤ} (hσ : IsSignSeq σ) (k : ℕ) :
    IsSignSeq (fun n ↦ σ (n + k)) := fun n ↦ hσ (n + k)

/-! ### SRCF Branches and Admissibility -/

/-- Inverse branch map `φ_{s, i}(x) = 1 / (i + s * x)` of the SRCF IFS. -/
noncomputable def srcfBranch (s : ℤ) (i : ℕ) (x : ℝ) : ℝ := 1 / ((i : ℝ) + (s : ℝ) * x)
theorem srcfBranch_def :
    srcfBranch = fun (s : ℤ) (i : ℕ) (x : ℝ) ↦ 1 / ((i : ℝ) + (s : ℝ) * x) := by rfl
@[simp] theorem srcfBranch_apply (s : ℤ) (i : ℕ) (x : ℝ) :
    srcfBranch s i x = ((i : ℝ) + (s : ℝ) * x)⁻¹ := by rw [srcfBranch_def]; exact one_div _
theorem srcfBranch_eq_one_div (s : ℤ) (i : ℕ) (x : ℝ) :
    srcfBranch s i x = 1 / ((i : ℝ) + (s : ℝ) * x) := by rfl

/-- Admissibility condition for a single partial quotient `i ≥ 1` with sign `s`. -/
def IsAdmissibleStep (s : ℤ) (i : ℕ) : Prop := 1 ≤ i ∧ (1 : ℤ) ≤ s + i
theorem isAdmissibleStep_def :
    IsAdmissibleStep = fun (s : ℤ) (i : ℕ) ↦ 1 ≤ i ∧ (1 : ℤ) ≤ s + i := by rfl
@[simp] theorem isAdmissibleStep_iff (s : ℤ) (i : ℕ) :
    IsAdmissibleStep s i ↔ 1 ≤ i ∧ (1 : ℤ) ≤ s + i := by rfl
theorem isAdmissibleStep_one_iff (i : ℕ) : IsAdmissibleStep 1 i ↔ 1 ≤ i := by simp
theorem isAdmissibleStep_neg_one_iff (i : ℕ) : IsAdmissibleStep (-1) i ↔ 2 ≤ i := by simp; omega

/-- Admissibility of a partial quotient sequence `a : ℕ → ℕ` relative to `σ`. -/
def IsAdmissibleSeq (σ : ℕ → ℤ) (a : ℕ → ℕ) : Prop := ∀ n : ℕ, IsAdmissibleStep (σ n) (a n)
theorem isAdmissibleSeq_def : IsAdmissibleSeq =
    fun (σ : ℕ → ℤ) (a : ℕ → ℕ) ↦ ∀ n : ℕ, IsAdmissibleStep (σ n) (a n) := by rfl
@[simp] theorem isAdmissibleSeq_iff (σ : ℕ → ℤ) (a : ℕ → ℕ) :
    IsAdmissibleSeq σ a ↔ ∀ n : ℕ, IsAdmissibleStep (σ n) (a n) := by rfl
theorem IsAdmissibleSeq.shift {σ : ℕ → ℤ} {a : ℕ → ℕ} (ha : IsAdmissibleSeq σ a) :
    IsAdmissibleSeq (fun n ↦ σ (n + 1)) (fun n ↦ a (n + 1)) := fun n ↦ ha (n + 1)
theorem IsAdmissibleSeq.drop {σ : ℕ → ℤ} {a : ℕ → ℕ} (ha : IsAdmissibleSeq σ a) (k : ℕ) :
    IsAdmissibleSeq (fun n ↦ σ (n + k)) (fun n ↦ a (n + k)) := fun n ↦ ha (n + k)

private lemma one_le_denom_of_mem_Icc {s : ℤ} {i : ℕ} {x : ℝ}
    (hs : s = 1 ∨ s = -1) (hi : IsAdmissibleStep s i) (hx : x ∈ Set.Icc 0 1) :
    1 ≤ (i : ℝ) + (s : ℝ) * x := by
  rcases hs with rfl | rfl
  · have := Nat.one_le_cast (α := ℝ).2 hi.1; simp; linarith [hx.1]
  · have : (2 : ℝ) ≤ i := mod_cast (isAdmissibleStep_neg_one_iff i).1 hi; simp; linarith [hx.2]

theorem srcfBranch_strictAntiOn (i : ℕ) (hi : 1 ≤ i) :
    StrictAntiOn (srcfBranch 1 i) (Set.Icc 0 1) := fun _ hx _ _ hxy ↦
  one_div_lt_one_div_of_lt (by have := Nat.one_le_cast (α := ℝ).2 hi; simp; linarith [hx.1])
    (by norm_num; linarith)
theorem srcfBranch_strictMonoOn (i : ℕ) (hi : 2 ≤ i) :
    StrictMonoOn (srcfBranch (-1) i) (Set.Icc 0 1) := fun _ _ _ hy hxy ↦
  one_div_lt_one_div_of_lt (by have : (2 : ℝ) ≤ i := mod_cast hi; simp; linarith [hy.2])
    (by norm_num; linarith)
theorem srcfBranch_injOn_Icc {s : ℤ} {i : ℕ} (hs : s = 1 ∨ s = -1) (hi : IsAdmissibleStep s i) :
    Set.InjOn (srcfBranch s i) (Set.Icc 0 1) := by
  rcases hs with rfl | rfl
  · exact (srcfBranch_strictAntiOn i ((isAdmissibleStep_one_iff i).1 hi)).injOn
  · exact (srcfBranch_strictMonoOn i ((isAdmissibleStep_neg_one_iff i).1 hi)).injOn

private lemma srcfBranch_continuousOn {s : ℤ} {i : ℕ} (hs : s = 1 ∨ s = -1)
    (hi : IsAdmissibleStep s i) : ContinuousOn (srcfBranch s i) (Set.Icc 0 1) := by
  rw [srcfBranch_def]; exact ContinuousOn.div continuousOn_const
    (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
    fun _ hx ↦ by linarith [one_le_denom_of_mem_Icc hs hi hx]

theorem srcfBranch_one_image_Icc {i : ℕ} (hi : 1 ≤ i) :
    srcfBranch 1 i '' Set.Icc 0 1 = Set.Icc (1 / (1 + (i : ℝ))) (1 / (i : ℝ)) := by
  have h01 : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
  have ha := (srcfBranch_strictAntiOn i hi).antitoneOn
  have him := (h01 ▸ srcfBranch_continuousOn (Or.inl rfl)
    ((isAdmissibleStep_one_iff i).2 hi)).image_uIcc_of_antitoneOn (h01 ▸ ha)
  rw [h01, Set.uIcc_comm, Set.uIcc_of_le (ha ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    zero_le_one)] at him
  simpa [srcfBranch_eq_one_div, add_comm (i : ℝ) 1] using him
theorem srcfBranch_neg_one_image_Icc {i : ℕ} (hi : 2 ≤ i) :
    srcfBranch (-1) i '' Set.Icc 0 1 = Set.Icc (1 / (i : ℝ)) (1 / ((i : ℝ) - 1)) := by
  have h01 : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
  have hm := (srcfBranch_strictMonoOn i hi).monotoneOn
  have him := (h01 ▸ srcfBranch_continuousOn (Or.inr rfl)
    ((isAdmissibleStep_neg_one_iff i).2 hi)).image_uIcc_of_monotoneOn (h01 ▸ hm)
  rw [h01, Set.uIcc_of_le (hm ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one)] at him
  simpa [srcfBranch_eq_one_div, ← sub_eq_add_neg] using him
theorem srcfBranch_one_image_Ioo {i : ℕ} (hi : 1 ≤ i) :
    srcfBranch 1 i '' Set.Ioo 0 1 = Set.Ioo (1 / (1 + (i : ℝ))) (1 / (i : ℝ)) := by
  simpa [srcfBranch_eq_one_div, add_comm (i : ℝ) 1] using (srcfBranch_continuousOn (Or.inl rfl)
    ((isAdmissibleStep_one_iff i).2 hi)).image_Ioo_of_strictAntiOn zero_le_one
    (srcfBranch_strictAntiOn i hi)
theorem srcfBranch_neg_one_image_Ioo {i : ℕ} (hi : 2 ≤ i) :
    srcfBranch (-1) i '' Set.Ioo 0 1 = Set.Ioo (1 / (i : ℝ)) (1 / ((i : ℝ) - 1)) := by
  simpa [srcfBranch_eq_one_div, ← sub_eq_add_neg] using (srcfBranch_continuousOn (Or.inr rfl)
    ((isAdmissibleStep_neg_one_iff i).2 hi)).image_Ioo_of_strictMonoOn zero_le_one
    (srcfBranch_strictMonoOn i hi)
theorem srcfBranch_mapsTo_Icc {s : ℤ} {i : ℕ} (hs : s = 1 ∨ s = -1) (hi : IsAdmissibleStep s i) :
    Set.MapsTo (srcfBranch s i) (Set.Icc 0 1) (Set.Icc 0 1) := fun _ hx ↦ by
  have h1 := one_le_denom_of_mem_Icc hs hi hx; rw [Set.mem_Icc, srcfBranch_eq_one_div]
  exact ⟨by positivity, div_le_one_of_le₀ h1 (by positivity)⟩
theorem srcfBranch_mapsTo_Ioo {s : ℤ} {i : ℕ} (hs : s = 1 ∨ s = -1) (hi : IsAdmissibleStep s i) :
    Set.MapsTo (srcfBranch s i) (Set.Ioo 0 1) (Set.Ioo 0 1) := fun x hx ↦ by
  have h1 : 1 < (i : ℝ) + (s : ℝ) * x := by
    rcases hs with rfl | rfl
    · have := Nat.one_le_cast (α := ℝ).2 hi.1; simp; linarith [hx.1]
    · have : (2 : ℝ) ≤ i := mod_cast (isAdmissibleStep_neg_one_iff i).1 hi; simp; linarith [hx.2]
  rw [Set.mem_Ioo, srcfBranch_eq_one_div]
  exact ⟨by positivity, (div_lt_one (by linarith)).2 h1⟩
theorem srcfBranch_pairwise_disjoint_Ioo {s : ℤ} {i j : ℕ} (hs : s = 1 ∨ s = -1)
    (hi : IsAdmissibleStep s i) (hj : IsAdmissibleStep s j) (hne : i ≠ j) :
    Disjoint (srcfBranch s i '' Set.Ioo 0 1) (srcfBranch s j '' Set.Ioo 0 1) := by
  wlog hij : i < j
  · exact (this hs hj hi hne.symm ((lt_or_gt_of_ne hne).resolve_left hij)).symm
  rcases hs with rfl | rfl
  · rw [srcfBranch_one_image_Ioo ((isAdmissibleStep_one_iff i).1 hi),
      srcfBranch_one_image_Ioo ((isAdmissibleStep_one_iff j).1 hj)]
    have : 1 / (j : ℝ) ≤ 1 / (1 + (i : ℝ)) := one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast (by omega : 1 + i ≤ j))
    exact Set.disjoint_left.2 fun _ h1 h2 ↦ by linarith [h1.1, h2.2]
  · rw [srcfBranch_neg_one_image_Ioo ((isAdmissibleStep_neg_one_iff i).1 hi),
      srcfBranch_neg_one_image_Ioo ((isAdmissibleStep_neg_one_iff j).1 hj)]
    have hi2 : (2 : ℝ) ≤ i := by exact_mod_cast (isAdmissibleStep_neg_one_iff i).1 hi
    have hle : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hij
    have : 1 / ((j : ℝ) - 1) ≤ 1 / (i : ℝ) := one_div_le_one_div_of_le (by linarith) (by linarith)
    exact Set.disjoint_left.2 fun _ h1 h2 ↦ by linarith [h1.1, h2.2]

theorem irrational_srcfBranch_iff {s : ℤ} {i : ℕ} {x : ℝ} (hs : s = 1 ∨ s = -1) :
    Irrational (srcfBranch s i x) ↔ Irrational x := by
  rcases hs with rfl | rfl
  · simp [srcfBranch_apply, irrational_inv_iff, irrational_natCast_add_iff]
  · simp only [srcfBranch_apply, Int.cast_neg, Int.cast_one, neg_mul, one_mul, irrational_inv_iff]
    rw [← sub_eq_add_neg, irrational_natCast_sub_iff]
theorem srcfBranch_mem_irrationalUnit_iff {s : ℤ} {i : ℕ} {x : ℝ}
    (hs : s = 1 ∨ s = -1) (hi : IsAdmissibleStep s i) (hx : x ∈ Set.Icc 0 1) :
    srcfBranch s i x ∈ irrationalUnit ↔ x ∈ irrationalUnit :=
  ⟨fun h ↦ let hi := (irrational_srcfBranch_iff hs).1 h.2.2
    ⟨lt_of_le_of_ne hx.1 fun h0 ↦ hi.ne_nat 0 (by simpa using h0.symm),
      lt_of_le_of_ne hx.2 fun h1 ↦ hi.ne_nat 1 (by simpa using h1), hi⟩,
   fun hxI ↦ let h := srcfBranch_mapsTo_Ioo hs hi (irrationalUnit_subset_Ioo hxI)
    ⟨h.1, h.2, (irrational_srcfBranch_iff hs).2 hxI.2.2⟩⟩

/-! ### Cylinder Maps, Fundamental Intervals, and Finite Continued Fractions -/

/-- Composition `φ_{σ 0, a 0} ∘ ⋯ ∘ φ_{σ (n - 1), a (n - 1)}` of the first `n` SRCF branches. -/
noncomputable def srcfWordMap (σ : ℕ → ℤ) (a : ℕ → ℕ) : ℕ → ℝ → ℝ
  | 0, x => x | n + 1, x => srcfWordMap σ a n (srcfBranch (σ n) (a n) x)
@[simp] theorem srcfWordMap_zero (σ : ℕ → ℤ) (a : ℕ → ℕ) (x : ℝ) :
    srcfWordMap σ a 0 x = x := by rfl
theorem srcfWordMap_succ (σ : ℕ → ℤ) (a : ℕ → ℕ) (n : ℕ) (x : ℝ) :
    srcfWordMap σ a (n + 1) x = srcfWordMap σ a n (srcfBranch (σ n) (a n) x) := by rfl
theorem srcfWordMap_succ_left (σ : ℕ → ℤ) (a : ℕ → ℕ) (n : ℕ) (x : ℝ) :
    srcfWordMap σ a (n + 1) x =
      srcfBranch (σ 0) (a 0) (srcfWordMap (fun k ↦ σ (k + 1)) (fun k ↦ a (k + 1)) n x) :=
  Nat.rec (fun _ ↦ rfl) (fun _ ih x ↦ by rw [srcfWordMap_succ, ih]; rfl) n x
theorem srcfWordMap_add (σ : ℕ → ℤ) (a : ℕ → ℕ) (m n : ℕ) (x : ℝ) :
    srcfWordMap σ a (m + n) x =
      srcfWordMap σ a m (srcfWordMap (fun k ↦ σ (k + m)) (fun k ↦ a (k + m)) n x) := by
  induction n generalizing x <;> [simp; next n ih =>
    rw [← Nat.add_assoc, srcfWordMap_succ, srcfWordMap_succ, ih, Nat.add_comm n m]]
theorem srcfWordMap_mapsTo_Icc {σ : ℕ → ℤ} {a : ℕ → ℕ}
    (hσ : IsSignSeq σ) (ha : IsAdmissibleSeq σ a) (n : ℕ) :
    Set.MapsTo (srcfWordMap σ a n) (Set.Icc 0 1) (Set.Icc 0 1) :=
  Nat.rec (fun _ h ↦ h) (fun n ih _ h ↦ ih (srcfBranch_mapsTo_Icc (hσ n) (ha n) h)) n
theorem srcfWordMap_injOn_Icc {σ : ℕ → ℤ} {a : ℕ → ℕ}
    (hσ : IsSignSeq σ) (ha : IsAdmissibleSeq σ a) (n : ℕ) :
    Set.InjOn (srcfWordMap σ a n) (Set.Icc 0 1) :=
  Nat.rec (Set.injOn_id _) (fun n ih ↦ ih.comp (srcfBranch_injOn_Icc (hσ n) (ha n))
    (srcfBranch_mapsTo_Icc (hσ n) (ha n))) n

/-- The `n`-th fundamental interval `[a_1, …, a_n]_σ`. -/
noncomputable def fundamentalInterval (σ : ℕ → ℤ) (a : ℕ → ℕ) (n : ℕ) : Set ℝ :=
  srcfWordMap σ a n '' Set.Icc 0 1
theorem fundamentalInterval_def :
    fundamentalInterval = fun σ a n ↦ srcfWordMap σ a n '' Set.Icc 0 1 := by rfl
@[simp] theorem fundamentalInterval_apply (σ : ℕ → ℤ) (a : ℕ → ℕ) (n : ℕ) :
    fundamentalInterval σ a n = srcfWordMap σ a n '' Set.Icc 0 1 := by rfl
theorem fundamentalInterval_zero (σ : ℕ → ℤ) (a : ℕ → ℕ) :
    fundamentalInterval σ a 0 = Set.Icc 0 1 := by simp
theorem fundamentalInterval_nonempty (σ : ℕ → ℤ) (a : ℕ → ℕ) (n : ℕ) :
    (fundamentalInterval σ a n).Nonempty := ⟨srcfWordMap σ a n 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
theorem fundamentalInterval_antitone {σ : ℕ → ℤ} {a : ℕ → ℕ}
    (hσ : IsSignSeq σ) (ha : IsAdmissibleSeq σ a) : Antitone (fundamentalInterval σ a) :=
  antitone_nat_of_succ_le fun n _ ⟨x, hx, hxy⟩ ↦
    ⟨srcfBranch (σ n) (a n) x, srcfBranch_mapsTo_Icc (hσ n) (ha n) hx, hxy⟩

/-- Finite continued fraction tail `1 / (a_k + σ_k / (a_{k+1} + … + σ_{k+n-1} * x))`. -/
noncomputable def srcfTail (σ : ℕ → ℤ) (a : ℕ → ℕ) : ℕ → ℕ → ℝ → ℝ
  | _, 0, x => x | k, n + 1, x => 1 / ((a k : ℝ) + (σ k : ℝ) * srcfTail σ a (k + 1) n x)
@[simp] theorem srcfTail_zero (σ : ℕ → ℤ) (a : ℕ → ℕ) (k : ℕ) (x : ℝ) :
    srcfTail σ a k 0 x = x := by rfl
theorem srcfTail_succ (σ : ℕ → ℤ) (a : ℕ → ℕ) (k n : ℕ) (x : ℝ) :
    srcfTail σ a k (n + 1) x = 1 / ((a k : ℝ) + (σ k : ℝ) * srcfTail σ a (k + 1) n x) := by rfl
theorem srcfTail_shift (σ : ℕ → ℤ) (a : ℕ → ℕ) (k n : ℕ) (x : ℝ) :
    srcfTail (fun m ↦ σ (m + k)) (fun m ↦ a (m + k)) 0 n x = srcfTail σ a k n x :=
  (Nat.rec (fun _ ↦ rfl) (fun _ ih j ↦ by
    rw [srcfTail_succ, srcfTail_succ, ih (j + 1)]; simp only [Nat.add_right_comm]) n 0 :
      srcfTail (fun m ↦ σ (m + k)) (fun m ↦ a (m + k)) 0 n x = srcfTail σ a (0 + k) n x).trans
    (by simp)
theorem srcfWordMap_eq_srcfTail (σ : ℕ → ℤ) (a : ℕ → ℕ) (n : ℕ) (x : ℝ) :
    srcfWordMap σ a n x = srcfTail σ a 0 n x := by
  induction n generalizing σ a <;> [rfl; (next n ih =>
    rw [srcfWordMap_succ_left, srcfBranch_eq_one_div, ih, srcfTail_succ, srcfTail_shift,
      zero_add])]

/-- Finite `n`-th truncation `1 / (a_0 + σ_0 / (a_1 + … + σ_{n-2} / a_{n-1}))`. -/
noncomputable def srcfTrunc (σ : ℕ → ℤ) (a : ℕ → ℕ) (n : ℕ) : ℝ := srcfTail σ a 0 n 0
theorem srcfTrunc_def : srcfTrunc = fun σ a n ↦ srcfTail σ a 0 n 0 := by rfl
@[simp] theorem srcfTrunc_apply (σ : ℕ → ℤ) (a : ℕ → ℕ) (n : ℕ) :
    srcfTrunc σ a n = srcfTail σ a 0 n 0 := by rfl
theorem srcfTrunc_eq_srcfWordMap_zero (σ : ℕ → ℤ) (a : ℕ → ℕ) (n : ℕ) :
    srcfTrunc σ a n = srcfWordMap σ a n 0 := (srcfWordMap_eq_srcfTail σ a n 0).symm

/-! ### Continuants, Möbius Representation, Cassini Identity, and Diameters -/

/-- Numerator continuant `p_n` (`p_0 = 0`, `p_1 = 1`, `p_{n+2} = a_{n+1} p_{n+1} + σ_n p_n`). -/
def srcfNum (σ : ℕ → ℤ) (a : ℕ → ℕ) : ℕ → ℤ
  | 0 => 0 | 1 => 1 | n + 2 => (a (n + 1) : ℤ) * srcfNum σ a (n + 1) + σ n * srcfNum σ a n
@[simp] theorem srcfNum_zero (σ : ℕ → ℤ) (a : ℕ → ℕ) : srcfNum σ a 0 = 0 := by rfl
@[simp] theorem srcfNum_one (σ : ℕ → ℤ) (a : ℕ → ℕ) : srcfNum σ a 1 = 1 := by rfl
theorem srcfNum_add_two (σ : ℕ → ℤ) (a : ℕ → ℕ) (n : ℕ) :
    srcfNum σ a (n + 2) = (a (n + 1) : ℤ) * srcfNum σ a (n + 1) + σ n * srcfNum σ a n := by rfl

/-- Denominator continuant `q_n` (`q_0 = 1`, `q_1 = a_0`, `q_{n+2} = a_{n+1} q_{n+1} + ...`). -/
def srcfDen (σ : ℕ → ℤ) (a : ℕ → ℕ) : ℕ → ℤ
  | 0 => 1 | 1 => (a 0 : ℤ)
  | n + 2 => (a (n + 1) : ℤ) * srcfDen σ a (n + 1) + σ n * srcfDen σ a n
@[simp] theorem srcfDen_zero (σ : ℕ → ℤ) (a : ℕ → ℕ) : srcfDen σ a 0 = 1 := by rfl
@[simp] theorem srcfDen_one (σ : ℕ → ℤ) (a : ℕ → ℕ) : srcfDen σ a 1 = (a 0 : ℤ) := by rfl
theorem srcfDen_add_two (σ : ℕ → ℤ) (a : ℕ → ℕ) (n : ℕ) :
    srcfDen σ a (n + 2) = (a (n + 1) : ℤ) * srcfDen σ a (n + 1) + σ n * srcfDen σ a n := by rfl

/-- Auxiliary denominator `Q_n = q_n + σ_{n-1} * q_{n-1}` for `n ≥ 1`, with `Q_0 = 1`. -/
def srcfAuxDen (σ : ℕ → ℤ) (a : ℕ → ℕ) : ℕ → ℤ
  | 0 => 1 | n + 1 => srcfDen σ a (n + 1) + σ n * srcfDen σ a n
@[simp] theorem srcfAuxDen_zero (σ : ℕ → ℤ) (a : ℕ → ℕ) : srcfAuxDen σ a 0 = 1 := by rfl
theorem srcfAuxDen_succ (σ : ℕ → ℤ) (a : ℕ → ℕ) (n : ℕ) :
    srcfAuxDen σ a (n + 1) = srcfDen σ a (n + 1) + σ n * srcfDen σ a n := by rfl

theorem srcfDen_succ_eq (σ : ℕ → ℤ) (a : ℕ → ℕ) (n : ℕ) :
    srcfDen σ a (n + 1) = ((a n : ℤ) - 1) * srcfDen σ a n + srcfAuxDen σ a n := by
  cases n <;> simp [srcfDen, srcfAuxDen]; ring
theorem srcfAuxDen_succ_eq (σ : ℕ → ℤ) (a : ℕ → ℕ) (n : ℕ) :
    srcfAuxDen σ a (n + 1) = srcfAuxDen σ a n + (σ n + (a n : ℤ) - 1) * srcfDen σ a n := by
  rw [srcfAuxDen_succ, srcfDen_succ_eq]; ring

private lemma one_le_srcfDen_and_auxDen {σ : ℕ → ℤ} {a : ℕ → ℕ}
    (ha : IsAdmissibleSeq σ a) (n : ℕ) : (1 : ℤ) ≤ srcfDen σ a n ∧ (1 : ℤ) ≤ srcfAuxDen σ a n :=
  Nat.rec (by simp) (fun n ih ↦ by
    have := (ha n).1; have := (ha n).2
    rw [srcfDen_succ_eq, srcfAuxDen_succ_eq]; exact ⟨by nlinarith, by nlinarith⟩) n
theorem one_le_srcfDen {σ : ℕ → ℤ} {a : ℕ → ℕ} (ha : IsAdmissibleSeq σ a) (n : ℕ) :
    (1 : ℤ) ≤ srcfDen σ a n := (one_le_srcfDen_and_auxDen ha n).1
theorem one_le_srcfAuxDen {σ : ℕ → ℤ} {a : ℕ → ℕ} (ha : IsAdmissibleSeq σ a) (n : ℕ) :
    (1 : ℤ) ≤ srcfAuxDen σ a n := (one_le_srcfDen_and_auxDen ha n).2
theorem srcfAuxDen_mono {σ : ℕ → ℤ} {a : ℕ → ℕ} (ha : IsAdmissibleSeq σ a) :
    Monotone (srcfAuxDen σ a) := monotone_nat_of_le_succ fun n ↦ by
  have := (ha n).2; have := one_le_srcfDen ha n; rw [srcfAuxDen_succ_eq]; nlinarith
theorem srcfAuxDen_add_one_le_succ {σ : ℕ → ℤ} {a : ℕ → ℕ}
    (ha : IsAdmissibleSeq σ a) {n : ℕ} (hn : (2 : ℤ) ≤ σ n + (a n : ℤ)) :
    srcfAuxDen σ a n + 1 ≤ srcfAuxDen σ a (n + 1) := by
  rw [srcfAuxDen_succ_eq]; have := one_le_srcfDen ha n; nlinarith
theorem srcfDen_add_auxDen_le_succ {σ : ℕ → ℤ} {a : ℕ → ℕ} {n : ℕ} (h : σ n = -1 ∧ a n = 2) :
    srcfDen σ a n + srcfAuxDen σ a n ≤ srcfDen σ a (n + 1) := by
  rw [srcfDen_succ_eq, h.2]; norm_num
theorem srcfDen_mul_auxDen_lt_succ {σ : ℕ → ℤ} {a : ℕ → ℕ}
    (hσ : IsSignSeq σ) (ha : IsAdmissibleSeq σ a) (n : ℕ) :
    srcfDen σ a n * srcfAuxDen σ a n + 1 ≤ srcfDen σ a (n + 1) * srcfAuxDen σ a (n + 1) := by
  have hq := one_le_srcfDen ha n; have hQ := one_le_srcfAuxDen ha n
  have hm : srcfAuxDen σ a n ≤ srcfAuxDen σ a (n + 1) := srcfAuxDen_mono ha (Nat.le_succ n)
  rcases Nat.eq_or_lt_of_le (ha n).1 with ha1 | ha2
  · have hs1 : σ n = 1 := (hσ n).resolve_right fun h ↦ by have := (ha n).2; omega
    rw [srcfDen_succ_eq, srcfAuxDen_succ_eq, hs1, ← ha1]; simp; nlinarith
  · rw [srcfDen_succ_eq]; nlinarith [mul_le_mul_of_nonneg_right
      (by omega : (1 : ℤ) ≤ (a n : ℤ) - 1) (by omega : (0 : ℤ) ≤ srcfDen σ a n)]
theorem le_srcfDen_mul_auxDen {σ : ℕ → ℤ} {a : ℕ → ℕ}
    (hσ : IsSignSeq σ) (ha : IsAdmissibleSeq σ a) (n : ℕ) :
    (n + 1 : ℤ) ≤ srcfDen σ a n * srcfAuxDen σ a n := by
  induction n <;> [simp; next n ih => have := srcfDen_mul_auxDen_lt_succ hσ ha n; omega]
theorem srcf_cassini_abs (σ : ℕ → ℤ) (a : ℕ → ℕ) (hσ : IsSignSeq σ) (n : ℕ) :
    |srcfNum σ a n * srcfDen σ a (n + 1) - srcfDen σ a n * srcfNum σ a (n + 1)| = 1 :=
  Nat.rec (by simp) (fun n ih ↦ by
    rw [show srcfNum σ a (n + 1) * srcfDen σ a (n + 2) - srcfDen σ a (n + 1) *
        srcfNum σ a (n + 2) = -(σ n) * (srcfNum σ a n * srcfDen σ a (n + 1) - srcfDen σ a n *
          srcfNum σ a (n + 1)) by simp only [srcfNum_add_two, srcfDen_add_two]; ring,
      abs_mul, abs_neg, hσ.abs_eq_one n, one_mul, ih]) n
theorem srcfWordMap_eq_mobius {σ : ℕ → ℤ} {a : ℕ → ℕ}
    (hσ : IsSignSeq σ) (ha : IsAdmissibleSeq σ a) (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    srcfWordMap σ a (n + 1) x = ((srcfNum σ a (n + 1) : ℝ) + (σ n : ℝ) * srcfNum σ a n * x) /
      ((srcfDen σ a (n + 1) : ℝ) + (σ n : ℝ) * srcfDen σ a n * x) := by
  induction n generalizing x <;> [simp [srcfWordMap, srcfNum, srcfDen]; next n ih =>
    rw [srcfWordMap_succ, ih (srcfBranch_mapsTo_Icc (hσ (n + 1)) (ha (n + 1)) hx),
      srcfBranch_eq_one_div]
    have hd1 : (a (n + 1) : ℝ) + (σ (n + 1) : ℝ) * x ≠ 0 := by
      linarith [one_le_denom_of_mem_Icc (hσ (n + 1)) (ha (n + 1)) hx]
    simp only [mul_one_div, add_div' _ _ _ hd1, div_div_div_cancel_right₀ hd1, srcfNum_add_two,
      srcfDen_add_two, Int.cast_add, Int.cast_mul, Int.cast_natCast]; congr 1 <;> ring]
theorem srcfTrunc_eq_div {σ : ℕ → ℤ} {a : ℕ → ℕ}
    (hσ : IsSignSeq σ) (ha : IsAdmissibleSeq σ a) (n : ℕ) :
    srcfTrunc σ a n = (srcfNum σ a n : ℝ) / (srcfDen σ a n : ℝ) := by
  rw [srcfTrunc_eq_srcfWordMap_zero]; cases n <;>
    [simp; (rw [srcfWordMap_eq_mobius hσ ha _ ⟨le_rfl, zero_le_one⟩]; simp)]
theorem fundamentalInterval_eq_uIcc {σ : ℕ → ℤ} {a : ℕ → ℕ}
    (hσ : IsSignSeq σ) (ha : IsAdmissibleSeq σ a) (n : ℕ) :
    fundamentalInterval σ a n = Set.uIcc (srcfWordMap σ a n 0) (srcfWordMap σ a n 1) := by
  induction n generalizing σ a <;> [simp; next n ih =>
    have hm := srcfWordMap_mapsTo_Icc hσ.shift ha.shift n
    have hsub := Set.uIcc_subset_Icc (hm ⟨le_rfl, zero_le_one⟩) (hm ⟨zero_le_one, le_rfl⟩)
    rw [fundamentalInterval_apply, show srcfWordMap σ a (n + 1) = srcfBranch (σ 0) (a 0) ∘
        srcfWordMap (fun k ↦ σ (k + 1)) (fun k ↦ a (k + 1)) n from
        funext (srcfWordMap_succ_left σ a n), Set.image_comp, ← fundamentalInterval_apply,
      ih hσ.shift ha.shift]
    have hc := (srcfBranch_continuousOn (hσ 0) (ha 0)).mono hsub
    rcases hσ 0 with hn | hn
    · exact hc.image_uIcc_of_antitoneOn ((hn ▸ (srcfBranch_strictAntiOn _
        ((isAdmissibleStep_one_iff _).1 (hn ▸ ha 0))).antitoneOn).mono hsub)
    · exact hc.image_uIcc_of_monotoneOn ((hn ▸ (srcfBranch_strictMonoOn _
        ((isAdmissibleStep_neg_one_iff _).1 (hn ▸ ha 0))).monotoneOn).mono hsub)]
theorem abs_srcfWordMap_one_sub_zero {σ : ℕ → ℤ} {a : ℕ → ℕ}
    (hσ : IsSignSeq σ) (ha : IsAdmissibleSeq σ a) (n : ℕ) :
    |srcfWordMap σ a n 1 - srcfWordMap σ a n 0| =
      1 / ((srcfDen σ a n : ℝ) * (srcfAuxDen σ a n : ℝ)) := by
  cases n <;> [simp; next n =>
    have hq : (1 : ℝ) ≤ srcfDen σ a (n + 1) := by exact_mod_cast one_le_srcfDen ha (n + 1)
    have hQ : (1 : ℝ) ≤ srcfAuxDen σ a (n + 1) := by exact_mod_cast one_le_srcfAuxDen ha (n + 1)
    have hQe : (srcfDen σ a (n + 1) : ℝ) + (σ n : ℝ) * srcfDen σ a n = srcfAuxDen σ a (n + 1) :=
      by simp [srcfAuxDen_succ]
    simp only [srcfWordMap_eq_mobius hσ ha n ⟨zero_le_one, le_rfl⟩,
      srcfWordMap_eq_mobius hσ ha n ⟨le_rfl, zero_le_one⟩, mul_one, mul_zero, add_zero]
    rw [div_sub_div _ _ (by rw [hQe]; linarith) (by linarith), hQe, abs_div,
      abs_of_pos (mul_pos (by linarith : (0 : ℝ) < srcfAuxDen σ a (n + 1)) (by linarith)),
      mul_comm (srcfAuxDen σ a (n + 1) : ℝ) (srcfDen σ a (n + 1) : ℝ)]
    congr 1; rw [show ((srcfNum σ a (n + 1) : ℝ) + (σ n : ℝ) * srcfNum σ a n) *
        srcfDen σ a (n + 1) - (srcfAuxDen σ a (n + 1) : ℝ) * srcfNum σ a (n + 1) = (σ n : ℝ) *
        (srcfNum σ a n * srcfDen σ a (n + 1) - (srcfDen σ a n : ℝ) * srcfNum σ a (n + 1))
      by rw [← hQe]; ring, abs_mul]
    exact_mod_cast (by rw [hσ.abs_eq_one n, one_mul, srcf_cassini_abs σ a hσ n])]
theorem tendsto_fundamentalInterval_diam {σ : ℕ → ℤ} {a : ℕ → ℕ}
    (hσ : IsSignSeq σ) (ha : IsAdmissibleSeq σ a) :
    Tendsto (fun n ↦ |srcfWordMap σ a n 1 - srcfWordMap σ a n 0|) atTop (𝓝 0) := by
  simp_rw [abs_srcfWordMap_one_sub_zero hσ ha]
  exact squeeze_zero
    (fun n ↦ by have := one_le_srcfDen ha n; have := one_le_srcfAuxDen ha n; positivity)
    (fun n ↦ one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast le_srcfDen_mul_auxDen hσ ha n)) tendsto_one_div_add_atTop_nhds_zero_nat

/-! ### Convergence, Limit Set, and Irrationality (Lemma `\label{IFS}`) -/

private lemma abs_sub_le_of_mem_fundamentalInterval {σ : ℕ → ℤ} {a : ℕ → ℕ}
    (hσ : IsSignSeq σ) (ha : IsAdmissibleSeq σ a) {n : ℕ} {x y : ℝ}
    (hx : x ∈ fundamentalInterval σ a n) (hy : y ∈ fundamentalInterval σ a n) :
    |x - y| ≤ |srcfWordMap σ a n 1 - srcfWordMap σ a n 0| := by
  rw [fundamentalInterval_eq_uIcc hσ ha n] at hx hy
  rcases le_total (srcfWordMap σ a n 0) (srcfWordMap σ a n 1) with h | h <;>
    [rw [Set.uIcc_of_le h] at hx hy; rw [Set.uIcc_of_ge h] at hx hy] <;> rw [abs_le] <;>
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2,
      le_abs_self (srcfWordMap σ a n 1 - srcfWordMap σ a n 0),
      neg_le_abs (srcfWordMap σ a n 1 - srcfWordMap σ a n 0)]
theorem existsUnique_mem_iInter_fundamentalInterval {σ : ℕ → ℤ} {a : ℕ → ℕ}
    (hσ : IsSignSeq σ) (ha : IsAdmissibleSeq σ a) :
    ∃! x : ℝ, x ∈ ⋂ n : ℕ, fundamentalInterval σ a n := by
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fundamentalInterval σ a) (fun i ↦ fundamentalInterval_antitone hσ ha (Nat.le_succ i))
    (fundamentalInterval_nonempty σ a) (by rw [fundamentalInterval_zero]; exact isCompact_Icc)
    fun i ↦ by rw [fundamentalInterval_eq_uIcc hσ ha i]; exact isClosed_Icc
  exact ⟨x, hx, fun y hy ↦ sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm
    (le_of_tendsto_of_tendsto' tendsto_const_nhds (tendsto_fundamentalInterval_diam hσ ha) fun n ↦
      abs_sub_le_of_mem_fundamentalInterval hσ ha (Set.mem_iInter.1 hy n) (Set.mem_iInter.1 hx n))
    (abs_nonneg _)))⟩
theorem iInter_fundamentalInterval_eq_singleton {σ : ℕ → ℤ} {a : ℕ → ℕ} {x : ℝ}
    (hσ : IsSignSeq σ) (ha : IsAdmissibleSeq σ a) (hx : x ∈ ⋂ n : ℕ, fundamentalInterval σ a n) :
    (⋂ n : ℕ, fundamentalInterval σ a n) = {x} := by
  ext y; refine ⟨fun hy ↦ ?_, fun hy ↦ Set.mem_singleton_iff.1 hy ▸ hx⟩
  obtain ⟨_, _, hz⟩ := existsUnique_mem_iInter_fundamentalInterval hσ ha
  rw [hz y hy, hz x hx, Set.mem_singleton_iff]
theorem tendsto_srcfTrunc_of_admissible {σ : ℕ → ℤ} {a : ℕ → ℕ} {x : ℝ}
    (hσ : IsSignSeq σ) (ha : IsAdmissibleSeq σ a) (hx : x ∈ ⋂ n : ℕ, fundamentalInterval σ a n) :
    Tendsto (srcfTrunc σ a) atTop (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ by
    simpa [Real.norm_eq_abs] using abs_sub_le_of_mem_fundamentalInterval hσ ha
      ⟨0, ⟨le_rfl, zero_le_one⟩, (srcfTrunc_eq_srcfWordMap_zero σ a n).symm⟩
      (Set.mem_iInter.1 hx n)) (tendsto_fundamentalInterval_diam hσ ha)
theorem irrational_srcfLimit_iff {σ : ℕ → ℤ} {a : ℕ → ℕ} {x : ℝ} (hσ : IsSignSeq σ)
    (ha : IsAdmissibleSeq σ a) (hx : x ∈ ⋂ n : ℕ, fundamentalInterval σ a n) :
    Irrational x ↔ ∀ N : ℕ, ∃ n ≥ N, (2 : ℤ) ≤ σ n + (a n : ℤ) := by
  refine ⟨fun hirr ↦ ?_, fun hinf ↦ ?_⟩
  · by_contra hnot; push Not at hnot; obtain ⟨N, hN⟩ := hnot
    have ht {n : ℕ} (hn : N ≤ n) : σ n = -1 ∧ a n = 2 := by
      have := (ha n).1; have := (ha n).2; have := hN n hn; rcases hσ n with h | h <;> omega
    have h1 : ∀ k : ℕ, srcfWordMap (fun m ↦ σ (m + N)) (fun m ↦ a (m + N)) k 1 = 1 :=
      Nat.rec rfl fun k ih ↦ by
        obtain ⟨hs, ha2⟩ := ht (Nat.le_add_left N k)
        rw [srcfWordMap_succ, show srcfBranch (σ (k + N)) (a (k + N)) 1 = 1 by
          rw [hs, ha2, srcfBranch_eq_one_div]; norm_num, ih]
    obtain ⟨_, _, hz⟩ := existsUnique_mem_iInter_fundamentalInterval hσ ha
    rw [hz x hx, ← hz (srcfWordMap σ a N 1) (Set.mem_iInter.2 fun n ↦
      fundamentalInterval_antitone hσ ha (Nat.le_add_left n N) ⟨1, ⟨zero_le_one, le_rfl⟩,
        by rw [srcfWordMap_add]; exact congrArg _ (h1 n)⟩)] at hirr
    cases N <;> [exact (irrational_iff_ne_rational _).1 hirr 1 1 one_ne_zero (by simp); next m =>
      rw [srcfWordMap_eq_mobius hσ ha m ⟨zero_le_one, le_rfl⟩, mul_one, mul_one] at hirr
      have := one_le_srcfAuxDen ha (m + 1); rw [srcfAuxDen_succ] at this
      exact (irrational_iff_ne_rational _).1 hirr (srcfNum σ a (m + 1) + σ m * srcfNum σ a m)
        (srcfDen σ a (m + 1) + σ m * srcfDen σ a m) (by omega) (by push_cast; rfl)]
  · rw [irrational_iff_ne_rational]; intro r s hs0 hrs
    wlog hspos : 0 < s generalizing r s
    · exact this (-r) (-s) (neg_ne_zero.2 hs0) (by push_cast; rw [neg_div_neg_eq]; exact hrs)
        (by omega)
    have hbound (n : ℕ) : srcfAuxDen σ a n ≤ s := by
      obtain ⟨z, hz, hzx⟩ := Set.mem_iInter.1 hx (n + 1)
      have hq1 : (1 : ℝ) ≤ srcfDen σ a n := by exact_mod_cast one_le_srcfDen ha n
      have hQ1 : (1 : ℝ) ≤ srcfAuxDen σ a n := by exact_mod_cast one_le_srcfAuxDen ha n
      have hs' : (0 : ℝ) < s := by exact_mod_cast hspos
      have htr := srcfTrunc_eq_srcfWordMap_zero σ a n ▸ srcfTrunc_eq_div hσ ha n
      have hd : r * srcfDen σ a n - srcfNum σ a n * s ≠ 0 := fun h0 ↦ by
        have := one_le_denom_of_mem_Icc (hσ n) (ha n) hz
        have : 0 < srcfBranch (σ n) (a n) z := by rw [srcfBranch_eq_one_div]; positivity
        linarith [srcfWordMap_injOn_Icc hσ ha n (srcfBranch_mapsTo_Icc (hσ n) (ha n) hz)
          ⟨le_rfl, zero_le_one⟩ (by rw [← srcfWordMap_succ, hzx, hrs, htr,
            div_eq_div_iff hs'.ne' (by linarith)]; exact_mod_cast sub_eq_zero.1 h0)]
      have hle : 1 / ((s : ℝ) * srcfDen σ a n) ≤
          1 / ((srcfDen σ a n : ℝ) * srcfAuxDen σ a n) := by
        refine le_trans ?_ (abs_srcfWordMap_one_sub_zero hσ ha n ▸
          abs_sub_le_of_mem_fundamentalInterval hσ ha (Set.mem_iInter.1 hx n)
            ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
        rw [hrs, htr, div_sub_div _ _ hs'.ne' (by linarith), abs_div,
          abs_of_pos (mul_pos hs' (by linarith))]
        exact div_le_div_of_nonneg_right (by exact_mod_cast (by
          simpa [mul_comm (srcfNum σ a n) s] using Int.one_le_abs hd)) (by positivity)
      have := (one_div_le_one_div (by positivity) (by positivity)).1 hle
      exact_mod_cast (by nlinarith : (srcfAuxDen σ a n : ℝ) ≤ s)
    have hunb : ∀ k : ℕ, ∃ n, (k : ℤ) + 1 ≤ srcfAuxDen σ a n := Nat.rec ⟨0, by simp⟩
      fun _ ⟨N, hN⟩ ↦ let ⟨n, hnN, hn2⟩ := hinf N; ⟨n + 1, by
        have := srcfAuxDen_mono ha hnN; have := srcfAuxDen_add_one_le_succ ha hn2; omega⟩
    obtain ⟨n, hn⟩ := hunb s.toNat; have := hbound n; omega

/-! ### Gauss/Rényi-like Orbit and Partial Quotient Sequence `srcfDigit` -/

private noncomputable def srcfDigitStep (s : ℤ) (x : ℝ) : ℕ :=
  if s = 1 then Nat.floor (1 / x) else Nat.floor (1 / x) + 1
private noncomputable def srcfMap (s : ℤ) (x : ℝ) : ℝ :=
  if s = 1 then 1 / x - Nat.floor (1 / x) else Nat.floor (1 / x) + 1 - 1 / x
private noncomputable def srcfOrbit (σ : ℕ → ℤ) (x : ℝ) : ℕ → ℝ
  | 0 => x | n + 1 => srcfMap (σ n) (srcfOrbit σ x n)
/-- The `n`-th SRCF partial quotient `a_{σ, n}(x)` for `x ∈ (0, 1) \ ℚ` and `σ`. -/
noncomputable def srcfDigit (σ : ℕ → ℤ) (x : ℝ) (n : ℕ) : ℕ := by
  classical
  exact if x ∈ irrationalUnit ∧ IsSignSeq σ then srcfDigitStep (σ n) (srcfOrbit σ x n) else 0
private lemma srcfDigit_eq_step {σ : ℕ → ℤ} {x : ℝ} (hσ : IsSignSeq σ) (hx : x ∈ irrationalUnit)
    (n : ℕ) : srcfDigit σ x n = srcfDigitStep (σ n) (srcfOrbit σ x n) := by
  rw [srcfDigit]; split_ifs with h <;> [rfl; exact absurd ⟨hx, hσ⟩ h]
private lemma srcfStep_spec {s : ℤ} {x : ℝ} (hs : s = 1 ∨ s = -1) (hx : x ∈ irrationalUnit) :
    IsAdmissibleStep s (srcfDigitStep s x) ∧ srcfMap s x ∈ irrationalUnit ∧
      srcfBranch s (srcfDigitStep s x) (srcfMap s x) = x := by
  have hirr : Irrational (1 / x) := by simpa [one_div] using irrational_inv_iff.2 hx.2.2
  set k := Nat.floor (1 / x)
  have hk1 : 1 ≤ k := (Nat.one_le_floor_iff (1 / x)).2 ((one_lt_div hx.1).2 hx.2.1).le
  have hk_lt : (k : ℝ) < 1 / x :=
    lt_of_le_of_ne (Nat.floor_le (div_nonneg zero_le_one hx.1.le)) fun h ↦ hirr.ne_nat k h.symm
  have hlt : 1 / x < (k : ℝ) + 1 := Nat.lt_floor_add_one (1 / x)
  rcases hs with rfl | rfl
  · have hm : srcfMap 1 x = 1 / x - k := by simp [srcfMap, k]
    have hd : srcfDigitStep 1 x = k := by simp [srcfDigitStep, k]
    exact ⟨(isAdmissibleStep_one_iff _).2 (hd ▸ hk1), ⟨by linarith, by linarith,
      by simpa [hm] using (irrational_sub_natCast_iff (n := k)).2 hirr⟩,
      by rw [hd, hm, srcfBranch_eq_one_div]; simp⟩
  · have hm : srcfMap (-1) x = k + 1 - 1 / x := by simp [srcfMap, k]
    have hd : srcfDigitStep (-1) x = k + 1 := by simp [srcfDigitStep, k]
    exact ⟨by rw [hd, isAdmissibleStep_neg_one_iff]; omega, ⟨by linarith, by linarith, by
      have := (irrational_natCast_sub_iff (n := k + 1) (x := 1 / x)).2 hirr
      push_cast at this; rwa [hm]⟩, by
      rw [hd, hm, srcfBranch_eq_one_div,
        show ((k + 1 : ℕ) : ℝ) + (-1 : ℤ) * ((k : ℝ) + 1 - 1 / x) = 1 / x by push_cast; ring,
        one_div_one_div]⟩
private lemma srcfOrbit_mem_irrationalUnit {σ : ℕ → ℤ} {x : ℝ}
    (hσ : IsSignSeq σ) (hx : x ∈ irrationalUnit) (n : ℕ) : srcfOrbit σ x n ∈ irrationalUnit :=
  Nat.rec hx (fun n ih ↦ (srcfStep_spec (hσ n) ih).2.1) n
theorem srcfDigit_admissible {σ : ℕ → ℤ} {x : ℝ} (hσ : IsSignSeq σ) (hx : x ∈ irrationalUnit) :
    IsAdmissibleSeq σ (srcfDigit σ x) := fun n ↦ (srcfDigit_eq_step hσ hx n).symm ▸
  (srcfStep_spec (hσ n) (srcfOrbit_mem_irrationalUnit hσ hx n)).1
theorem srcfDigit_mem_fundamentalInterval {σ : ℕ → ℤ} {x : ℝ}
    (hσ : IsSignSeq σ) (hx : x ∈ irrationalUnit) (n : ℕ) :
    x ∈ fundamentalInterval σ (srcfDigit σ x) n :=
  ⟨srcfOrbit σ x n, irrationalUnit_subset_Icc (srcfOrbit_mem_irrationalUnit hσ hx n),
    Nat.rec rfl (fun n ih ↦ by rw [srcfWordMap_succ, srcfOrbit, srcfDigit_eq_step hσ hx n,
      (srcfStep_spec (hσ n) (srcfOrbit_mem_irrationalUnit hσ hx n)).2.2, ih]) n⟩
theorem srcfDigit_spec {σ : ℕ → ℤ} {x : ℝ} (hσ : IsSignSeq σ) (hx : x ∈ irrationalUnit) :
    IsAdmissibleSeq σ (srcfDigit σ x) ∧ x ∈ ⋂ n : ℕ, fundamentalInterval σ (srcfDigit σ x) n :=
  ⟨srcfDigit_admissible hσ hx, Set.mem_iInter.2 (srcfDigit_mem_fundamentalInterval hσ hx)⟩
private lemma eq_srcfDigitStep_of_mem_branch {s : ℤ} {i : ℕ} {x y : ℝ}
    (hs : s = 1 ∨ s = -1) (hx : x ∈ irrationalUnit) (hi : IsAdmissibleStep s i)
    (hy : y ∈ Set.Icc 0 1) (hxy : srcfBranch s i y = x) :
    i = srcfDigitStep s x ∧ y = srcfMap s x := by
  have hstep := srcfStep_spec hs hx
  have hij : i = srcfDigitStep s x := by
    by_contra hne; exact Set.disjoint_left.1 (srcfBranch_pairwise_disjoint_Ioo hs hi hstep.1 hne)
      ⟨y, irrationalUnit_subset_Ioo ((srcfBranch_mem_irrationalUnit_iff hs hi hy).1 (hxy ▸ hx)),
        hxy⟩ ⟨srcfMap s x, irrationalUnit_subset_Ioo hstep.2.1, hstep.2.2⟩
  exact ⟨hij, srcfBranch_injOn_Icc hs hi hy (irrationalUnit_subset_Icc hstep.2.1)
    (by rw [hxy, hij, hstep.2.2])⟩
theorem srcfDigit_eq_of_mem_iInter {σ : ℕ → ℤ} {a : ℕ → ℕ} {x : ℝ}
    (hσ : IsSignSeq σ) (hx : x ∈ irrationalUnit) (ha : IsAdmissibleSeq σ a)
    (hmem : x ∈ ⋂ n : ℕ, fundamentalInterval σ a n) : srcfDigit σ x = a := by
  have step (n : ℕ) (ih : srcfWordMap σ a n (srcfOrbit σ x n) = x) :
      a n = srcfDigitStep (σ n) (srcfOrbit σ x n) ∧
        srcfWordMap σ a (n + 1) (srcfOrbit σ x (n + 1)) = x := by
    obtain ⟨z, hz, hzx⟩ := Set.mem_iInter.1 hmem (n + 1)
    have heq := eq_srcfDigitStep_of_mem_branch (hσ n) (srcfOrbit_mem_irrationalUnit hσ hx n)
      (ha n) hz (srcfWordMap_injOn_Icc hσ ha n (srcfBranch_mapsTo_Icc (hσ n) (ha n) hz)
        (irrationalUnit_subset_Icc (srcfOrbit_mem_irrationalUnit hσ hx n))
        (by rw [← srcfWordMap_succ, hzx, ih]))
    exact ⟨heq.1, by rw [srcfWordMap_succ, srcfOrbit, ← heq.2, ← srcfWordMap_succ, hzx]⟩
  ext n; rw [srcfDigit_eq_step hσ hx n]
  exact (step n (Nat.rec rfl (fun k ih ↦ (step k ih).2) n)).1.symm
theorem existsUnique_seq_mem_iInter_fundamentalInterval {σ : ℕ → ℤ} {x : ℝ}
    (hσ : IsSignSeq σ) (hx : x ∈ irrationalUnit) :
    ∃! a : ℕ → ℕ, IsAdmissibleSeq σ a ∧ x ∈ ⋂ n : ℕ, fundamentalInterval σ a n :=
  ⟨srcfDigit σ x, srcfDigit_spec hσ hx,
    fun _ ⟨ha, hmem⟩ ↦ (srcfDigit_eq_of_mem_iInter hσ hx ha hmem).symm⟩
theorem srcfDigit_shift {σ : ℕ → ℤ} {a0 : ℕ} {y : ℝ}
    (hσ : IsSignSeq σ) (ha0 : IsAdmissibleStep (σ 0) a0) (hy : y ∈ irrationalUnit) (n : ℕ) :
    srcfDigit σ (srcfBranch (σ 0) a0 y) (n + 1) = srcfDigit (fun k ↦ σ (k + 1)) y n := by
  have hx := (srcfBranch_mem_irrationalUnit_iff (hσ 0) ha0 (irrationalUnit_subset_Icc hy)).2 hy
  let b : ℕ → ℕ | 0 => a0 | k + 1 => srcfDigit (fun m ↦ σ (m + 1)) y k
  exact congrFun (srcfDigit_eq_of_mem_iInter hσ hx
    (fun | 0 => ha0 | k + 1 => srcfDigit_admissible hσ.shift hy k) (Set.mem_iInter.2 fun
      | 0 => fundamentalInterval_zero σ b ▸ irrationalUnit_subset_Icc hx
      | k + 1 => let ⟨z, hz, hzy⟩ := srcfDigit_mem_fundamentalInterval hσ.shift hy k
        ⟨z, hz, by rw [srcfWordMap_succ_left]; exact congrArg _ hzy⟩)) (n + 1)

/-! ### Restricted Sets, Slowly Growing Sets, and Exponent of Convergence -/

/-- The set `E_σ(B)` of irrationals in `(0, 1)` with `σ`-SRCF digits in `B` diverging to `∞`. -/
noncomputable def srcfRestrictedSet (σ : ℕ → ℤ) (B : Set ℕ) : Set ℝ :=
  {x ∈ irrationalUnit | (∀ n : ℕ, srcfDigit σ x n ∈ B) ∧ Tendsto (srcfDigit σ x) atTop atTop}
theorem srcfRestrictedSet_def : srcfRestrictedSet = fun σ B ↦ {x ∈ irrationalUnit |
    (∀ n : ℕ, srcfDigit σ x n ∈ B) ∧ Tendsto (srcfDigit σ x) atTop atTop} := by rfl
@[simp] theorem mem_srcfRestrictedSet_iff (σ : ℕ → ℤ) (B : Set ℕ) (x : ℝ) :
    x ∈ srcfRestrictedSet σ B ↔ x ∈ irrationalUnit ∧ (∀ n : ℕ, srcfDigit σ x n ∈ B) ∧
      Tendsto (srcfDigit σ x) atTop atTop := by rfl
/-- The set `G_σ(B, f)` of points in `E_σ(B)` with `a_{σ, n}(x) ≤ f n` for all `n`. -/
noncomputable def srcfSlowGrowthSet (σ : ℕ → ℤ) (B : Set ℕ) (f : ℕ → ℝ) : Set ℝ :=
  {x ∈ srcfRestrictedSet σ B | ∀ n : ℕ, (srcfDigit σ x n : ℝ) ≤ f n}
theorem srcfSlowGrowthSet_def : srcfSlowGrowthSet = fun σ B f ↦
    {x ∈ srcfRestrictedSet σ B | ∀ n : ℕ, (srcfDigit σ x n : ℝ) ≤ f n} := by rfl
@[simp] theorem mem_srcfSlowGrowthSet_iff (σ : ℕ → ℤ) (B : Set ℕ) (f : ℕ → ℝ) (x : ℝ) :
    x ∈ srcfSlowGrowthSet σ B f ↔
      x ∈ srcfRestrictedSet σ B ∧ ∀ n : ℕ, (srcfDigit σ x n : ℝ) ≤ f n := by rfl
theorem srcfSlowGrowthSet_subset_srcfRestrictedSet (σ : ℕ → ℤ) (B : Set ℕ) (f : ℕ → ℝ) :
    srcfSlowGrowthSet σ B f ⊆ srcfRestrictedSet σ B := fun _ hx ↦ hx.1
/-- Exponent of convergence `τ(B) = inf {s ≥ 0 | ∑_{k ∈ B} k^{-s} < ∞}`. -/
noncomputable def exponentOfConvergence (B : Set ℕ) : ℝ :=
  sInf {s : ℝ | 0 ≤ s ∧ Summable (fun k : B ↦ (k.1 : ℝ) ^ (-s))}
theorem exponentOfConvergence_def : exponentOfConvergence = fun (B : Set ℕ) ↦
    sInf {s : ℝ | 0 ≤ s ∧ Summable (fun k : B ↦ (k.1 : ℝ) ^ (-s))} := by rfl
private lemma summable_rpow_neg_of_one_lt (B : Set ℕ) {s : ℝ} (hs : 1 < s) :
    Summable (fun k : B ↦ (k.1 : ℝ) ^ (-s)) :=
  ((funext fun n : ℕ ↦ Real.rpow_neg (Nat.cast_nonneg n) s :
    (fun n : ℕ ↦ (n : ℝ) ^ (-s)) = fun n : ℕ ↦ ((n : ℝ) ^ s)⁻¹) ▸
    Real.summable_nat_rpow_inv.2 hs).subtype _
private lemma nonempty_exponentSet (B : Set ℕ) :
    {s : ℝ | 0 ≤ s ∧ Summable (fun k : B ↦ (k.1 : ℝ) ^ (-s))}.Nonempty :=
  ⟨2, by norm_num, summable_rpow_neg_of_one_lt B (by norm_num)⟩
theorem exponentOfConvergence_nonneg (B : Set ℕ) : 0 ≤ exponentOfConvergence B :=
  le_csInf (nonempty_exponentSet B) fun _ h ↦ h.1
theorem exponentOfConvergence_le_one (B : Set ℕ) : exponentOfConvergence B ≤ 1 :=
  le_of_forall_pos_le_add fun _ _ ↦ csInf_le ⟨0, fun _ h ↦ h.1⟩
    ⟨by linarith, summable_rpow_neg_of_one_lt B (by linarith)⟩
theorem summable_rpow_of_gt_exponentOfConvergence {B : Set ℕ} {s : ℝ}
    (hs : exponentOfConvergence B < s) : Summable (fun k : B ↦ (k.1 : ℝ) ^ (-s)) := by
  rcases exists_lt_of_csInf_lt (nonempty_exponentSet B) hs with ⟨t, ⟨_, htsum⟩, hts⟩
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) htsum
  rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
  · rw [hk0, Nat.cast_zero, Real.zero_rpow (by linarith)]; positivity
  · exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hkpos) (by linarith)
theorem not_summable_rpow_of_lt_exponentOfConvergence {B : Set ℕ} (hB : B.Infinite) {s : ℝ}
    (hs : s < exponentOfConvergence B) : ¬ Summable (fun k : B ↦ (k.1 : ℝ) ^ (-s)) := by
  intro hsum; rcases le_or_gt 0 s with hs0 | hs0
  · exact not_le_of_gt hs (csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hs0, hsum⟩)
  · have : Infinite B := hB.to_subtype
    have h0 : ∀ᶠ k : B in cofinite, k.1 ≠ 0 := eventually_cofinite.2
      (((Set.finite_singleton (0 : ℕ)).preimage Subtype.coe_injective.injOn).subset
        fun _ h ↦ not_not.1 h)
    obtain ⟨k, hk0, hk1⟩ := (h0.and (hsum.tendsto_cofinite_zero (Iio_mem_nhds one_pos))).exists
    have := Real.one_le_rpow (by exact_mod_cast Nat.pos_of_ne_zero hk0 : (1 : ℝ) ≤ k.1)
      (by linarith : 0 ≤ -s)
    linarith [Set.mem_Iio.1 hk1]
theorem exponentOfConvergence_Ici_one : exponentOfConvergence (Set.Ici 1) = 1 := by
  refine le_antisymm (exponentOfConvergence_le_one _) (le_csInf (nonempty_exponentSet _) ?_)
  rintro s ⟨_, hsum⟩; by_contra hlt; push Not at hlt
  have h1 : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ s)⁻¹) := by
    simpa [Function.comp_def, Real.rpow_neg (Nat.cast_nonneg _)] using hsum.comp_injective
      (i := fun n : ℕ ↦ (⟨n + 1, Nat.succ_pos n⟩ : Set.Ici 1))
      fun _ _ h ↦ Nat.succ.inj (Subtype.ext_iff.1 h)
  exact absurd (Real.summable_nat_rpow_inv.1 ((summable_nat_add_iff 1).1 h1)) (not_lt_of_gt hlt)

end
end Papers.arxiv_2209_08318
