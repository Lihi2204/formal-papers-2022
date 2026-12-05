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

public import PaperLib.Dynamics.ConformalIFS.NonAutonomous.Basic
public import PaperLib.Dynamics.ConformalIFS.NonAutonomous.Pressure
public import Papers.arxiv_2209_08318.Distortion
public import Papers.arxiv_2209_08318.SemiRegularCF

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Non-Autonomous CIFS Construction for the Lower Bound

Constructs the block-structured non-autonomous conformal iterated function system (NCIFS) from
Section 3.1 (Proposition `lower`, Lemma `contained`, and Lemma `subexp`) of Nakajima and Takahasi
(`arXiv:2209.08318`), under the repaired pointwise admissibility condition ensuring every prefix
coordinate admits at least one `σ`-admissible partial quotient in `B` below `f n`. All
declarations live in `namespace Papers.arxiv_2209_08318` under the standard Lean axioms.
-/

namespace Papers.arxiv_2209_08318
open Filter Topology Dynamics
public section

/-! ### Private Helper Lemmas for Finite Products, Derivatives, and Word Congruence -/

private lemma srcfWordMap_congr_lt {σ : ℕ → ℤ} {a b : ℕ → ℕ} {n : ℕ}
    (hab : ∀ k < n, a k = b k) : srcfWordMap σ a n = srcfWordMap σ b n := by
  induction n with
  | zero => ext x; rw [srcfWordMap_zero, srcfWordMap_zero]
  | succ n ih =>
    ext x
    rw [srcfWordMap_succ, srcfWordMap_succ, hab n (Nat.lt_succ_self n)]
    exact congrFun (ih fun k hk ↦ hab k (Nat.lt_succ_of_lt hk)) _

private lemma admissible_of_three_le {s : ℤ} {i : ℕ} (hs : s = 1 ∨ s = -1) (hi : 3 ≤ i) :
    IsAdmissibleStep s i := by
  rcases hs with rfl | rfl
  · exact (isAdmissibleStep_one_iff i).2 (by omega)
  · exact (isAdmissibleStep_neg_one_iff i).2 (by omega)

private lemma prod_ge_one {ι : Type*} (s : Finset ι) {g : ι → ℝ} (hg : ∀ i ∈ s, 1 ≤ g i) :
    1 ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (hg a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma prod_le_prod_of_subset_ge_one {ι : Type*} {s t : Finset ι} (hst : s ⊆ t)
    {g : ι → ℝ} (hg : ∀ i ∈ t, 1 ≤ g i) : ∏ i ∈ s, g i ≤ ∏ i ∈ t, g i := by
  classical
  have hdisj : Disjoint s (t \ s) := Finset.disjoint_sdiff
  have hun : s ∪ (t \ s) = t := Finset.union_sdiff_of_subset hst
  calc ∏ i ∈ s, g i = (∏ i ∈ s, g i) * 1 := (mul_one _).symm
    _ ≤ (∏ i ∈ s, g i) * (∏ i ∈ t \ s, g i) :=
        mul_le_mul_of_nonneg_left (prod_ge_one (t \ s) fun i hi ↦ hg i (Finset.sdiff_subset hi))
          (zero_le_one.trans (prod_ge_one s fun i hi ↦ hg i (hst hi)))
    _ = ∏ i ∈ t, g i := by rw [← Finset.prod_union hdisj, hun]

private lemma norm_fderiv_eq_abs_deriv {g : ℝ → ℝ} {x : ℝ} (hg : DifferentiableAt ℝ g x) :
    ‖fderiv ℝ g x‖ = |deriv g x| := by
  rw [hg.hasDerivAt.hasFDerivAt.fderiv, ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs]

/-! ### Block Boundary Sequence `{b_m}` and Tail Blocks -/

private lemma exists_block_sum_ge_one {B : Set ℕ} (hB : B.Infinite) {α : ℝ}
    (hα : α < exponentOfConvergence B) (M : ℕ) :
    ∃ r : ℕ, r ∈ B ∧ M < r ∧
      1 ≤ ∑ k ∈ Finset.Ico M r, B.indicator (fun j : ℕ ↦ (j : ℝ) ^ (-α)) k := by
  classical
  let B₃ : Set ℕ := B ∩ Set.Ici 3
  have hB₃_inf : B₃.Infinite := by
    have hdiff : B₃ = B \ Set.Iic 2 := by
      ext k; simp only [B₃, Set.mem_inter_iff, Set.mem_Ici, Set.mem_sdiff, Set.mem_Iic]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    rw [hdiff]; exact hB.sdiff (Set.finite_Iic 2)
  have hnsum_B : ¬ Summable (B.indicator fun k : ℕ ↦ (k : ℝ) ^ (-α)) := fun hsum ↦
    not_summable_rpow_of_lt_exponentOfConvergence hB hα (summable_subtype_iff_indicator.2 hsum)
  have hbound : ∃ R : ℕ,
      1 ≤ ∑ k ∈ Finset.Ico M R, B.indicator (fun j : ℕ ↦ (j : ℝ) ^ (-α)) k := by
    by_contra hlt; push Not at hlt
    let g : ℕ → ℝ := B.indicator fun j : ℕ ↦ (j : ℝ) ^ (-α)
    have hg_nn : ∀ k : ℕ, 0 ≤ g k := fun k ↦ by
      dsimp only [g, Set.indicator]; split_ifs <;> positivity
    let C : ℝ := 1 + ∑ k ∈ Finset.range M, g k
    have hsum_le : ∀ s : Finset ℕ, ∑ k ∈ s, g k ≤ C := fun s ↦ by
      let N := max M (s.sup id + 1)
      have hsub : s ⊆ Finset.range M ∪ Finset.Ico M N := fun k hk ↦ by
        rcases lt_or_ge k M with hkM | hkM
        · exact Finset.mem_union_left _ (Finset.mem_range.2 hkM)
        · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨hkM,
            (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)).trans_le (le_max_right _ _)⟩)
      have hdisj : Disjoint (Finset.range M) (Finset.Ico M N) :=
        Finset.disjoint_left.2 fun _ h1 h2 ↦ by
          rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
      have hsplit : ∑ k ∈ s, g k ≤ ∑ k ∈ Finset.range M, g k + ∑ k ∈ Finset.Ico M N, g k :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hg_nn _).trans_eq
          (Finset.sum_union hdisj)
      linarith [hlt N]
    exact hnsum_B (summable_of_sum_le hg_nn hsum_le)
  obtain ⟨R, hR⟩ := hbound
  obtain ⟨r, hrB, hrm⟩ := hB₃_inf.exists_gt (max M R)
  refine ⟨r, hrB.1, (le_max_left M R).trans_lt hrm, hR.trans ?_⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Ico_subset_Ico_right ((le_max_right M R).trans hrm.le))
    fun _ _ _ ↦ by dsimp [Set.indicator]; split_ifs <;> positivity

/-- Minimal admissible digit in `B` below `f n` for prefix step `n`. -/
noncomputable def srcfLowerPrefixDigit (σ : ℕ → ℤ) (B : Set ℕ) (f : ℕ → ℝ) (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, k ∈ B ∧ IsAdmissibleStep (σ n) k ∧ (k : ℝ) ≤ f n then
    Nat.find h else 3

theorem srcfLowerPrefixDigit_spec {σ : ℕ → ℤ} {B : Set ℕ} {f : ℕ → ℝ}
    (hf : ∀ n : ℕ, ∃ k ∈ B, IsAdmissibleStep (σ n) k ∧ (k : ℝ) ≤ f n) (n : ℕ) :
    srcfLowerPrefixDigit σ B f n ∈ B ∧
      IsAdmissibleStep (σ n) (srcfLowerPrefixDigit σ B f n) ∧
      (srcfLowerPrefixDigit σ B f n : ℝ) ≤ f n := by
  classical
  dsimp only [srcfLowerPrefixDigit]
  split_ifs with h
  · exact Nat.find_spec h
  · exact absurd (hf n) h

/-- Strictly increasing sequence `b_m ∈ B ∩ [3, ∞)` dividing `B ∩ [3, ∞)` into blocks of
`k ^ (-α)` mass at least `1`. -/
noncomputable def srcfLowerBoundSeq (B : Set ℕ) (α : ℝ) : ℕ → ℕ
  | 0 => by
      classical
      exact if h : ∃ k : ℕ, k ∈ B ∧ 3 ≤ k then Nat.find h else 3
  | m + 1 => by
      classical
      exact if h : ∃ r : ℕ, r ∈ B ∧ srcfLowerBoundSeq B α m < r ∧
          1 ≤ ∑ k ∈ Finset.Ico (srcfLowerBoundSeq B α m) r,
            B.indicator (fun j : ℕ ↦ (j : ℝ) ^ (-α)) k then
        Nat.find h else srcfLowerBoundSeq B α m + 1

private lemma srcfLowerBoundSeq_zero (B : Set ℕ) (α : ℝ) : srcfLowerBoundSeq B α 0 =
    by classical exact if h : ∃ k : ℕ, k ∈ B ∧ 3 ≤ k then Nat.find h else 3 := rfl

private lemma srcfLowerBoundSeq_succ (B : Set ℕ) (α : ℝ) (m : ℕ) :
    srcfLowerBoundSeq B α (m + 1) = by
      classical
      exact if h : ∃ r : ℕ, r ∈ B ∧ srcfLowerBoundSeq B α m < r ∧
          1 ≤ ∑ k ∈ Finset.Ico (srcfLowerBoundSeq B α m) r,
            B.indicator (fun j : ℕ ↦ (j : ℝ) ^ (-α)) k then
        Nat.find h else srcfLowerBoundSeq B α m + 1 := rfl

theorem srcfLowerBoundSeq_strictMono (B : Set ℕ) (α : ℝ) :
    StrictMono (srcfLowerBoundSeq B α) := by
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  classical
  rw [srcfLowerBoundSeq_succ]
  split_ifs with h
  · exact (Nat.find_spec h).2.1
  · exact Nat.lt_succ_self _

theorem three_le_srcfLowerBoundSeq (B : Set ℕ) (α : ℝ) (m : ℕ) :
    3 ≤ srcfLowerBoundSeq B α m := by
  have h0 : 3 ≤ srcfLowerBoundSeq B α 0 := by
    classical
    rw [srcfLowerBoundSeq_zero]
    split_ifs with h
    · exact (Nat.find_spec h).2
    · exact le_rfl
  exact h0.trans ((srcfLowerBoundSeq_strictMono B α).monotone (Nat.zero_le m))

theorem srcfLowerBoundSeq_mem {B : Set ℕ} (hB : B.Infinite) {α : ℝ}
    (hα : α < exponentOfConvergence B) (m : ℕ) : srcfLowerBoundSeq B α m ∈ B := by
  classical
  cases m with
  | zero =>
    have hex : ∃ k : ℕ, k ∈ B ∧ 3 ≤ k := by
      obtain ⟨k, hkB, _⟩ := hB.exists_gt 2
      exact ⟨k, hkB, by omega⟩
    rw [srcfLowerBoundSeq_zero]; split_ifs
    exact (Nat.find_spec hex).1
  | succ m =>
    have hex := exists_block_sum_ge_one hB hα (srcfLowerBoundSeq B α m)
    rw [srcfLowerBoundSeq_succ]; split_ifs
    exact (Nat.find_spec hex).1

/-- The `m`-th tail digit block `B_m = B ∩ [b_m, b_{m+1})` (contained in `[3, ∞)`). -/
noncomputable def srcfLowerBlock (B : Set ℕ) (α : ℝ) (m : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico (srcfLowerBoundSeq B α m) (srcfLowerBoundSeq B α (m + 1))).filter (· ∈ B)

theorem one_le_sum_srcfLowerBlock {B : Set ℕ} (hB : B.Infinite) {α : ℝ}
    (hα : α < exponentOfConvergence B) (m : ℕ) :
    1 ≤ ∑ k ∈ srcfLowerBlock B α m, (k : ℝ) ^ (-α) := by
  classical
  have hex := exists_block_sum_ge_one hB hα (srcfLowerBoundSeq B α m)
  have hsum : 1 ≤ ∑ k ∈ Finset.Ico (srcfLowerBoundSeq B α m)
      (srcfLowerBoundSeq B α (m + 1)), B.indicator (fun j : ℕ ↦ (j : ℝ) ^ (-α)) k := by
    rw [srcfLowerBoundSeq_succ]; split_ifs
    exact (Nat.find_spec hex).2.2
  refine hsum.trans_eq ?_
  rw [srcfLowerBlock, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k ∈ B <;> simp [Set.indicator, hk]

theorem srcfLowerBlock_nonempty {B : Set ℕ} (hB : B.Infinite) {α : ℝ}
    (hα : α < exponentOfConvergence B) (m : ℕ) : (srcfLowerBlock B α m).Nonempty := by
  classical
  refine ⟨srcfLowerBoundSeq B α m, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨le_rfl, ?_⟩, ?_⟩⟩
  · exact (srcfLowerBoundSeq_strictMono B α) (Nat.lt_succ_self m)
  · exact srcfLowerBoundSeq_mem hB hα m

theorem mem_srcfLowerBlock_iff {B : Set ℕ} {α : ℝ} {m k : ℕ} :
    k ∈ srcfLowerBlock B α m ↔
      srcfLowerBoundSeq B α m ≤ k ∧ k < srcfLowerBoundSeq B α (m + 1) ∧ k ∈ B := by
  classical
  simp [srcfLowerBlock, Finset.mem_filter, Finset.mem_Ico, and_assoc]

/-! ### Cumulative Block Cutoffs `{u_m}` and Level Alphabets -/

/-- Cumulative cutoff sequence `u_m` ensuring `b_{m+1} ≤ f n` on `[u_m, u_{m+1})` and
`log (#B_m) / u_m ≤ 1 / (m + 1)`. -/
noncomputable def srcfLowerCutoffSeq (B : Set ℕ) (f : ℕ → ℝ) (α : ℝ) : ℕ → ℕ
  | 0 => by
      classical
      exact if h : ∃ N₀ : ℕ, ∀ n ≥ N₀, (srcfLowerBoundSeq B α 1 : ℝ) ≤ f n then
        max 1 (Nat.find h) else 1
  | m + 1 => by
      classical
      exact if h : ∃ N₁ : ℕ, ∀ n ≥ N₁, (srcfLowerBoundSeq B α (m + 2) : ℝ) ≤ f n then
        max (srcfLowerCutoffSeq B f α m + 1) (max (Nat.find h)
          (Nat.ceil (((m : ℝ) + 2) * Real.log ((srcfLowerBlock B α (m + 1)).card : ℝ))))
      else srcfLowerCutoffSeq B f α m + 1

private lemma srcfLowerCutoffSeq_zero (B : Set ℕ) (f : ℕ → ℝ) (α : ℝ) :
    srcfLowerCutoffSeq B f α 0 = by
      classical
      exact if h : ∃ N₀ : ℕ, ∀ n ≥ N₀, (srcfLowerBoundSeq B α 1 : ℝ) ≤ f n then
        max 1 (Nat.find h) else 1 := rfl

private lemma srcfLowerCutoffSeq_succ (B : Set ℕ) (f : ℕ → ℝ) (α : ℝ) (m : ℕ) :
    srcfLowerCutoffSeq B f α (m + 1) = by
      classical
      exact if h : ∃ N₁ : ℕ, ∀ n ≥ N₁, (srcfLowerBoundSeq B α (m + 2) : ℝ) ≤ f n then
        max (srcfLowerCutoffSeq B f α m + 1) (max (Nat.find h)
          (Nat.ceil (((m : ℝ) + 2) * Real.log ((srcfLowerBlock B α (m + 1)).card : ℝ))))
      else srcfLowerCutoffSeq B f α m + 1 := rfl

theorem srcfLowerCutoffSeq_strictMono (B : Set ℕ) (f : ℕ → ℝ) (α : ℝ) :
    StrictMono (srcfLowerCutoffSeq B f α) := by
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  classical
  rw [srcfLowerCutoffSeq_succ]
  split_ifs
  · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  · exact Nat.lt_succ_self _

theorem one_le_srcfLowerCutoffSeq_zero (B : Set ℕ) (f : ℕ → ℝ) (α : ℝ) :
    1 ≤ srcfLowerCutoffSeq B f α 0 := by
  classical
  rw [srcfLowerCutoffSeq_zero]
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

theorem srcfLowerCutoffSeq_le_f {B : Set ℕ} {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) (α : ℝ)
    (m : ℕ) {n : ℕ} (hn : srcfLowerCutoffSeq B f α m ≤ n) :
    (srcfLowerBoundSeq B α (m + 1) : ℝ) ≤ f n := by
  classical
  cases m with
  | zero =>
    have hex : ∃ N₀ : ℕ, ∀ r ≥ N₀, (srcfLowerBoundSeq B α 1 : ℝ) ≤ f r :=
      eventually_atTop.1 (hf.eventually (Ici_mem_atTop _))
    rw [srcfLowerCutoffSeq_zero] at hn
    split_ifs at hn
    exact (Nat.find_spec hex) n ((le_max_right 1 _).trans hn)
  | succ m =>
    have hex : ∃ N₁ : ℕ, ∀ r ≥ N₁, (srcfLowerBoundSeq B α (m + 2) : ℝ) ≤ f r :=
      eventually_atTop.1 (hf.eventually (Ici_mem_atTop _))
    rw [srcfLowerCutoffSeq_succ] at hn
    split_ifs at hn
    exact (Nat.find_spec hex) n (((le_max_left _ _).trans (le_max_right _ _)).trans hn)

theorem log_card_div_cutoff_le {B : Set ℕ} {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) (α : ℝ)
    (m : ℕ) :
    Real.log ((srcfLowerBlock B α (m + 1)).card : ℝ) /
        (srcfLowerCutoffSeq B f α (m + 1) : ℝ) ≤
      1 / ((m : ℝ) + 2) := by
  classical
  have hex : ∃ N₁ : ℕ, ∀ r ≥ N₁, (srcfLowerBoundSeq B α (m + 2) : ℝ) ≤ f r :=
    eventually_atTop.1 (hf.eventually (Ici_mem_atTop _))
  have hceil :
      Nat.ceil (((m : ℝ) + 2) * Real.log ((srcfLowerBlock B α (m + 1)).card : ℝ)) ≤
        srcfLowerCutoffSeq B f α (m + 1) := by
    rw [srcfLowerCutoffSeq_succ]; split_ifs
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hmul : ((m : ℝ) + 2) * Real.log ((srcfLowerBlock B α (m + 1)).card : ℝ) ≤
      srcfLowerCutoffSeq B f α (m + 1) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  have hu_pos : (0 : ℝ) < srcfLowerCutoffSeq B f α (m + 1) := by
    exact_mod_cast Nat.pos_of_ne_zero (by
      have := (one_le_srcfLowerCutoffSeq_zero B f α).trans
        ((srcfLowerCutoffSeq_strictMono B f α).monotone (Nat.zero_le (m + 1)))
      omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  rw [div_le_div_iff₀ hu_pos hm_pos, one_mul, mul_comm]
  exact hmul

/-- Block index `m` such that `u m ≤ n < u (m + 1)` whenever `u 0 ≤ n`. -/
noncomputable def srcfLowerBlockIdx (B : Set ℕ) (f : ℕ → ℝ) (α : ℝ) (n : ℕ) : ℕ := by
  classical
  exact Nat.find (⟨n, (Nat.lt_succ_self n).trans_le
    ((srcfLowerCutoffSeq_strictMono B f α).id_le (n + 1))⟩ :
    ∃ m : ℕ, n < srcfLowerCutoffSeq B f α (m + 1))

theorem lt_srcfLowerCutoffSeq_blockIdx_succ (B : Set ℕ) (f : ℕ → ℝ) (α : ℝ) (n : ℕ) :
    n < srcfLowerCutoffSeq B f α (srcfLowerBlockIdx B f α n + 1) := by
  classical
  exact Nat.find_spec (⟨n, (Nat.lt_succ_self n).trans_le
    ((srcfLowerCutoffSeq_strictMono B f α).id_le (n + 1))⟩ :
    ∃ m : ℕ, n < srcfLowerCutoffSeq B f α (m + 1))

theorem srcfLowerCutoffSeq_blockIdx_le {B : Set ℕ} {f : ℕ → ℝ} {α : ℝ} {n : ℕ}
    (hn : srcfLowerCutoffSeq B f α 0 ≤ n) :
    srcfLowerCutoffSeq B f α (srcfLowerBlockIdx B f α n) ≤ n := by
  classical
  have hex : ∃ m : ℕ, n < srcfLowerCutoffSeq B f α (m + 1) :=
    ⟨n, (Nat.lt_succ_self n).trans_le ((srcfLowerCutoffSeq_strictMono B f α).id_le (n + 1))⟩
  have hmin : ∀ k < srcfLowerBlockIdx B f α n, ¬ n < srcfLowerCutoffSeq B f α (k + 1) :=
    fun k hk ↦ Nat.find_min hex (by simpa [srcfLowerBlockIdx] using hk)
  cases hidx : srcfLowerBlockIdx B f α n with
  | zero => exact hn
  | succ m => exact not_lt.1 (hmin m (hidx ▸ Nat.lt_succ_self m))

theorem le_srcfLowerBlockIdx_of_cutoff_le {B : Set ℕ} {f : ℕ → ℝ} {α : ℝ} {m n : ℕ}
    (hmn : srcfLowerCutoffSeq B f α m ≤ n) : m ≤ srcfLowerBlockIdx B f α n := by
  have hlt := hmn.trans_lt (lt_srcfLowerCutoffSeq_blockIdx_succ B f α n)
  exact Nat.lt_succ_iff.1 ((srcfLowerCutoffSeq_strictMono B f α).lt_iff_lt.1 hlt)

theorem tendsto_srcfLowerBlockIdx (B : Set ℕ) (f : ℕ → ℝ) (α : ℝ) :
    Tendsto (srcfLowerBlockIdx B f α) atTop atTop :=
  tendsto_atTop.2 fun M ↦ eventually_atTop.2
    ⟨srcfLowerCutoffSeq B f α M, fun _ hn ↦ le_srcfLowerBlockIdx_of_cutoff_le hn⟩

/-- Level-`n` finite digit alphabet `I^(n)` for the lower-bound NCIFS. -/
noncomputable def srcfLowerLevel (σ : ℕ → ℤ) (B : Set ℕ) (f : ℕ → ℝ) (α : ℝ) (n : ℕ) :
    Finset ℕ :=
  if n < srcfLowerCutoffSeq B f α 0 then {srcfLowerPrefixDigit σ B f n}
  else srcfLowerBlock B α (srcfLowerBlockIdx B f α n)

/-- Level-`n` alphabet type `{k : ℕ // k ∈ srcfLowerLevel σ B f α n}`. -/
@[expose] noncomputable def srcfLowerAlphabet
    (σ : ℕ → ℤ) (B : Set ℕ) (f : ℕ → ℝ) (α : ℝ) (n : ℕ) : Type :=
  {k : ℕ // k ∈ srcfLowerLevel σ B f α n}

instance instFiniteSrcfLowerAlphabet (σ : ℕ → ℤ) (B : Set ℕ) (f : ℕ → ℝ) (α : ℝ) (n : ℕ) :
    Finite (srcfLowerAlphabet σ B f α n) := by
  dsimp only [srcfLowerAlphabet]; infer_instance

noncomputable instance instFintypeSrcfLowerAlphabet
    (σ : ℕ → ℤ) (B : Set ℕ) (f : ℕ → ℝ) (α : ℝ) (n : ℕ) :
    Fintype (srcfLowerAlphabet σ B f α n) := by
  dsimp only [srcfLowerAlphabet]; infer_instance

theorem srcfLowerLevel_lt (σ : ℕ → ℤ) (B : Set ℕ) (f : ℕ → ℝ) (α : ℝ) {n : ℕ}
    (hn : n < srcfLowerCutoffSeq B f α 0) :
    srcfLowerLevel σ B f α n = {srcfLowerPrefixDigit σ B f n} := by
  rw [srcfLowerLevel, ite_eq_left_iff.2 fun h ↦ absurd hn h]

theorem srcfLowerLevel_ge (σ : ℕ → ℤ) (B : Set ℕ) (f : ℕ → ℝ) (α : ℝ) {n : ℕ}
    (hn : srcfLowerCutoffSeq B f α 0 ≤ n) :
    srcfLowerLevel σ B f α n = srcfLowerBlock B α (srcfLowerBlockIdx B f α n) := by
  rw [srcfLowerLevel, ite_eq_right_iff.2 fun h ↦ absurd h (not_lt.2 hn)]

theorem three_le_of_mem_srcfLowerLevel {σ : ℕ → ℤ} {B : Set ℕ} {f : ℕ → ℝ} {α : ℝ}
    {n k : ℕ} (hn : srcfLowerCutoffSeq B f α 0 ≤ n) (hk : k ∈ srcfLowerLevel σ B f α n) :
    3 ≤ k := by
  rw [srcfLowerLevel_ge σ B f α hn, mem_srcfLowerBlock_iff] at hk
  exact (three_le_srcfLowerBoundSeq B α _).trans hk.1

theorem mem_srcfLowerLevel_spec {σ : ℕ → ℤ} {B : Set ℕ} {f : ℕ → ℝ} {α : ℝ}
    (hσ : IsSignSeq σ) (hf_adm : ∀ n : ℕ, ∃ k ∈ B, IsAdmissibleStep (σ n) k ∧ (k : ℝ) ≤ f n)
    (hf_tend : Tendsto f atTop atTop) {n k : ℕ} (hk : k ∈ srcfLowerLevel σ B f α n) :
    k ∈ B ∧ IsAdmissibleStep (σ n) k ∧ (k : ℝ) ≤ f n := by
  by_cases hn : n < srcfLowerCutoffSeq B f α 0
  · rw [srcfLowerLevel, ite_eq_left_iff.2 fun h ↦ absurd hn h, Finset.mem_singleton] at hk
    subst hk; exact srcfLowerPrefixDigit_spec hf_adm n
  · have hn' : srcfLowerCutoffSeq B f α 0 ≤ n := not_lt.1 hn
    rw [srcfLowerLevel, ite_eq_right_iff.2 fun h ↦ absurd h hn, mem_srcfLowerBlock_iff] at hk
    have h3 : 3 ≤ k := (three_le_srcfLowerBoundSeq B α _).trans hk.1
    refine ⟨hk.2.2, admissible_of_three_le ((isSignSeq_iff σ).1 hσ n) h3, ?_⟩
    exact (Nat.cast_lt (α := ℝ).2 hk.2.1).le.trans
      (srcfLowerCutoffSeq_le_f hf_tend α _ (srcfLowerCutoffSeq_blockIdx_le hn'))

/-- Extended SRCF branch map family on `srcfLowerAlphabet`. -/
noncomputable def srcfLowerMaps (σ : ℕ → ℤ) (B : Set ℕ) (f : ℕ → ℝ) (α : ℝ) (n : ℕ)
    (i : srcfLowerAlphabet σ B f α n) (x : ℝ) : ℝ :=
  srcfExtBranch (σ n) i.1 x

@[simp] theorem srcfLowerMaps_apply (σ : ℕ → ℤ) (B : Set ℕ) (f : ℕ → ℝ) (α : ℝ) (n : ℕ)
    (i : srcfLowerAlphabet σ B f α n) (x : ℝ) :
    srcfLowerMaps σ B f α n i x = srcfExtBranch (σ n) i.1 x := by rfl

/-! ### NCIFS Verification, Lemma `\ref{contained}`, and Lemma `\ref{subexp}` -/

private def segWordPad {σ : ℕ → ℤ} {B : Set ℕ} {f : ℕ → ℝ} {α : ℝ} {m len : ℕ}
    (w : SegWord (srcfLowerAlphabet σ B f α) m len) (k : ℕ) : ℕ :=
  if hk : m ≤ k ∧ k - m < len then (w ⟨k - m, hk.2⟩).1 else 3

private lemma segWordPad_add {σ : ℕ → ℤ} {B : Set ℕ} {f : ℕ → ℝ} {α : ℝ} {m len : ℕ}
    (w : SegWord (srcfLowerAlphabet σ B f α) m len) {j : ℕ} (hj : j < len) :
    segWordPad w (m + j) = (w ⟨j, hj⟩).1 := by
  dsimp only [segWordPad]
  split_ifs with h
  · exact congrArg (fun idx : Fin len ↦ (w idx).1) (Fin.ext (by simp))
  · exact absurd ⟨Nat.le_add_right m j, by simpa using hj⟩ h

private lemma three_le_segWordPad {σ : ℕ → ℤ} {B : Set ℕ} {f : ℕ → ℝ} {α : ℝ} {m len : ℕ}
    (hm : srcfLowerCutoffSeq B f α 0 ≤ m) (w : SegWord (srcfLowerAlphabet σ B f α) m len)
    {j : ℕ} (hj : j < len) : 3 ≤ segWordPad w (m + j) := by
  rw [segWordPad_add w hj]
  exact three_le_of_mem_srcfLowerLevel (hm.trans (Nat.le_add_right m j)) (w ⟨j, hj⟩).2

private lemma segWordMap_srcfLowerMaps_eq_srcfWordMap_ge {σ : ℕ → ℤ} {B : Set ℕ} {f : ℕ → ℝ}
    {α : ℝ} {m len : ℕ} (hm : srcfLowerCutoffSeq B f α 0 ≤ m)
    (w : SegWord (srcfLowerAlphabet σ B f α) m len) :
    segWordMap (srcfLowerMaps σ B f α) w =
      srcfWordMap (fun j ↦ σ (m + j)) (fun j ↦ segWordPad w (m + j)) len := by
  have hind : ∀ (k : ℕ) (hk : k ≤ len) (u : SegWord (srcfLowerAlphabet σ B f α) m k),
      (∀ j : Fin k, (u j).1 = (w ⟨j.1, j.2.trans_le hk⟩).1) →
      segWordMap (srcfLowerMaps σ B f α) u =
        srcfWordMap (fun j ↦ σ (m + j)) (fun j ↦ segWordPad w (m + j)) k := by
    intro k; induction k with
    | zero => intro _ _ _; ext x; rw [segWordMap_zero, srcfWordMap_zero]
    | succ k ih =>
      intro hk u hu
      ext x
      rw [segWordMap_succ, srcfWordMap_succ]
      have hlast_eq : (u (Fin.last k)).1 = segWordPad w (m + k) := by
        have hklen : k < len := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk
        rw [segWordPad_add w hklen]
        exact (hu (Fin.last k)).trans (congrArg (fun j : Fin len ↦ (w j).1) (Fin.ext (by simp)))
      have hlast3 : 3 ≤ (u (Fin.last k)).1 := three_le_of_mem_srcfLowerLevel
        (hm.trans (Nat.le_add_right m k)) (u (Fin.last k)).2
      have hinit : segWordMap (srcfLowerMaps σ B f α) u.init =
          srcfWordMap (fun j ↦ σ (m + j)) (fun j ↦ segWordPad w (m + j)) k :=
        ih (Nat.le_of_succ_le hk) u.init fun j ↦ by simpa [SegWord.init_apply] using hu j.castSucc
      rw [hinit, srcfLowerMaps_apply, hlast_eq,
        srcfExtBranch_eq_srcfBranch_of_ne (fun h ↦ by omega)]
  exact hind len le_rfl w fun _ ↦ rfl

private lemma srcfLowerMaps_differentiableAt_extDomain {σ : ℕ → ℤ} {B : Set ℕ} {f : ℕ → ℝ}
    {α : ℝ} (hσ : IsSignSeq σ) (hf_adm : ∀ n, ∃ k ∈ B, IsAdmissibleStep (σ n) k ∧ (k : ℝ) ≤ f n)
    (hf_tend : Tendsto f atTop atTop) (n : ℕ) (i : srcfLowerAlphabet σ B f α n) {x : ℝ}
    (hx : x ∈ extDomain) : DifferentiableAt ℝ (srcfLowerMaps σ B f α n i) x := by
  have hsn := (isSignSeq_iff σ).1 hσ n
  have hadm := (mem_srcfLowerLevel_spec hσ hf_adm hf_tend i.2).2.1
  exact ((srcfExtBranch_contDiffOn_two hsn hadm).differentiableOn (by norm_num) x
    hx).differentiableAt (isOpen_extDomain.mem_nhds hx)

private lemma segWordMap_srcfLowerMaps_mapsTo_extDomain {σ : ℕ → ℤ} {B : Set ℕ} {f : ℕ → ℝ}
    {α : ℝ} (hσ : IsSignSeq σ) (hf_adm : ∀ n, ∃ k ∈ B, IsAdmissibleStep (σ n) k ∧ (k : ℝ) ≤ f n)
    (hf_tend : Tendsto f atTop atTop) {m len : ℕ}
    (w : SegWord (srcfLowerAlphabet σ B f α) m len) :
    Set.MapsTo (segWordMap (srcfLowerMaps σ B f α) w) extDomain extDomain := by
  induction len generalizing m with
  | zero => intro x hx; rw [segWordMap_zero]; exact hx
  | succ len ih =>
    intro x hx; rw [segWordMap_succ_left]
    exact srcfExtBranch_mapsTo_extDomain ((isSignSeq_iff σ).1 hσ m)
      (mem_srcfLowerLevel_spec hσ hf_adm hf_tend (w 0).2).2.1 (ih w.tail hx)

private lemma segWordMap_srcfLowerMaps_differentiableAt {σ : ℕ → ℤ} {B : Set ℕ} {f : ℕ → ℝ}
    {α : ℝ} (hσ : IsSignSeq σ) (hf_adm : ∀ n, ∃ k ∈ B, IsAdmissibleStep (σ n) k ∧ (k : ℝ) ≤ f n)
    (hf_tend : Tendsto f atTop atTop) {m len : ℕ}
    (w : SegWord (srcfLowerAlphabet σ B f α) m len) {x : ℝ} (hx : x ∈ extDomain) :
    DifferentiableAt ℝ (segWordMap (srcfLowerMaps σ B f α) w) x := by
  induction len generalizing m with
  | zero => rw [segWordMap_zero']; exact differentiableAt_id
  | succ len ih =>
    have hcomp : segWordMap (srcfLowerMaps σ B f α) w =
        srcfLowerMaps σ B f α m (w 0) ∘ segWordMap (srcfLowerMaps σ B f α) w.tail :=
      funext (segWordMap_succ_left _ w)
    rw [hcomp]
    exact (srcfLowerMaps_differentiableAt_extDomain hσ hf_adm hf_tend m (w 0)
      (segWordMap_srcfLowerMaps_mapsTo_extDomain hσ hf_adm hf_tend w.tail hx)).comp x
      (ih w.tail)

private lemma bdp_prefix_segment {σ : ℕ → ℤ} {B : Set ℕ} {f : ℕ → ℝ} {α : ℝ}
    (hσ : IsSignSeq σ) (hf_adm : ∀ n, ∃ k ∈ B, IsAdmissibleStep (σ n) k ∧ (k : ℝ) ≤ f n)
    (hf_tend : Tendsto f atTop atTop) :
    ∃ C_pref : ℝ, 1 ≤ C_pref ∧ ∀ {m len : ℕ}, m + len ≤ srcfLowerCutoffSeq B f α 0 →
      ∀ (w : SegWord (srcfLowerAlphabet σ B f α) m len), ∀ x ∈ extDomain, ∀ y ∈ extDomain,
        ‖fderiv ℝ (segWordMap (srcfLowerMaps σ B f α) w) y‖ ≤
          C_pref * ‖fderiv ℝ (segWordMap (srcfLowerMaps σ B f α) w) x‖ := by
  classical
  let t₀ := srcfLowerCutoffSeq B f α 0
  have hstep : ∀ k : Fin t₀, ∃ c M : ℝ, 0 < c ∧
      ∀ z ∈ extDomain,
        c ≤ |deriv (srcfExtBranch (σ k.1) (srcfLowerPrefixDigit σ B f k.1)) z| ∧
        |deriv (srcfExtBranch (σ k.1) (srcfLowerPrefixDigit σ B f k.1)) z| ≤ M := fun k ↦
    srcfExtBranch_deriv_pos_bound ((isSignSeq_iff σ).1 hσ k.1)
      (srcfLowerPrefixDigit_spec hf_adm k.1).2.1
  choose c M hc_pos hbounds using hstep
  let R : ℕ → ℝ := fun k ↦ if hk : k < t₀ then max 1 (M ⟨k, hk⟩ / c ⟨k, hk⟩) else 1
  have hR_ge1 : ∀ k : ℕ, 1 ≤ R k := fun k ↦ by
    dsimp only [R]; split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  let C_pref : ℝ := ∏ k ∈ Finset.range t₀, R k
  have hC_ge1 : 1 ≤ C_pref := prod_ge_one (Finset.range t₀) fun k _ ↦ hR_ge1 k
  have hbd_prod : ∀ {m len : ℕ}, m + len ≤ t₀ →
      ∀ (w : SegWord (srcfLowerAlphabet σ B f α) m len), ∀ x ∈ extDomain, ∀ y ∈ extDomain,
        ‖fderiv ℝ (segWordMap (srcfLowerMaps σ B f α) w) y‖ ≤
          (∏ k ∈ Finset.Ico m (m + len), R k) *
            ‖fderiv ℝ (segWordMap (srcfLowerMaps σ B f α) w) x‖ := by
    intro m len hm w x hx y hy
    induction len generalizing x y with
    | zero =>
      simp only [Nat.add_zero, Finset.Ico_self, Finset.prod_empty, one_mul, segWordMap_zero']
      simp
    | succ len ih =>
      have hmlt : m + len < t₀ := by omega
      have hlast_eq : (w (Fin.last len)).1 = srcfLowerPrefixDigit σ B f (m + len) := by
        have hmem : (w (Fin.last len)).1 ∈ srcfLowerLevel σ B f α (m + len) :=
          by simpa [Fin.val_last] using (w (Fin.last len)).2
        rw [srcfLowerLevel, ite_eq_left_iff.2 fun h ↦ absurd hmlt h, Finset.mem_singleton] at hmem
        exact hmem
      have hcomp : segWordMap (srcfLowerMaps σ B f α) w =
          segWordMap (srcfLowerMaps σ B f α) w.init ∘
            srcfLowerMaps σ B f α (m + len) (w (Fin.last len)) :=
        funext (segWordMap_succ _ w)
      have hmx : srcfLowerMaps σ B f α (m + len) (w (Fin.last len)) x ∈ extDomain :=
        srcfExtBranch_mapsTo_extDomain ((isSignSeq_iff σ).1 hσ (m + len))
          (mem_srcfLowerLevel_spec hσ hf_adm hf_tend (w (Fin.last len)).2).2.1 hx
      have hmy : srcfLowerMaps σ B f α (m + len) (w (Fin.last len)) y ∈ extDomain :=
        srcfExtBranch_mapsTo_extDomain ((isSignSeq_iff σ).1 hσ (m + len))
          (mem_srcfLowerLevel_spec hσ hf_adm hf_tend (w (Fin.last len)).2).2.1 hy
      have hdx_i := segWordMap_srcfLowerMaps_differentiableAt hσ hf_adm hf_tend w.init hmx
      have hdx_l := srcfLowerMaps_differentiableAt_extDomain hσ hf_adm hf_tend (m + len)
        (w (Fin.last len)) hx
      have hdy_i := segWordMap_srcfLowerMaps_differentiableAt hσ hf_adm hf_tend w.init hmy
      have hdy_l := srcfLowerMaps_differentiableAt_extDomain hσ hf_adm hf_tend (m + len)
        (w (Fin.last len)) hy
      have hnorm_x : ‖fderiv ℝ (segWordMap (srcfLowerMaps σ B f α) w) x‖ =
          ‖fderiv ℝ (segWordMap (srcfLowerMaps σ B f α) w.init)
              (srcfLowerMaps σ B f α (m + len) (w (Fin.last len)) x)‖ *
            ‖fderiv ℝ (srcfLowerMaps σ B f α (m + len) (w (Fin.last len))) x‖ := by
        rw [hcomp, norm_fderiv_eq_abs_deriv (hdx_i.comp x hdx_l), deriv_comp x hdx_i hdx_l,
          abs_mul, norm_fderiv_eq_abs_deriv hdx_i, norm_fderiv_eq_abs_deriv hdx_l]
      have hnorm_y : ‖fderiv ℝ (segWordMap (srcfLowerMaps σ B f α) w) y‖ =
          ‖fderiv ℝ (segWordMap (srcfLowerMaps σ B f α) w.init)
              (srcfLowerMaps σ B f α (m + len) (w (Fin.last len)) y)‖ *
            ‖fderiv ℝ (srcfLowerMaps σ B f α (m + len) (w (Fin.last len))) y‖ := by
        rw [hcomp, norm_fderiv_eq_abs_deriv (hdy_i.comp y hdy_l), deriv_comp y hdy_i hdy_l,
          abs_mul, norm_fderiv_eq_abs_deriv hdy_i, norm_fderiv_eq_abs_deriv hdy_l]
      rw [hnorm_x, hnorm_y]
      have ih' := ih (by omega) w.init _ hmx _ hmy
      have hsingle : ‖fderiv ℝ (srcfLowerMaps σ B f α (m + len) (w (Fin.last len))) y‖ ≤
          R (m + len) * ‖fderiv ℝ (srcfLowerMaps σ B f α (m + len) (w (Fin.last len))) x‖ := by
        rw [norm_fderiv_eq_abs_deriv hdx_l, norm_fderiv_eq_abs_deriv hdy_l,
          show srcfLowerMaps σ B f α (m + len) (w (Fin.last len)) =
            srcfExtBranch (σ (m + len)) (srcfLowerPrefixDigit σ B f (m + len)) from
              funext fun z ↦ by rw [srcfLowerMaps_apply, hlast_eq]]
        have hby := hbounds ⟨m + len, hmlt⟩ y hy
        have hbx := hbounds ⟨m + len, hmlt⟩ x hx
        have hc := hc_pos ⟨m + len, hmlt⟩
        have hratio : M ⟨m + len, hmlt⟩ / c ⟨m + len, hmlt⟩ ≤ R (m + len) := by
          dsimp only [R]; rw [dite_eq_left hmlt]; exact le_max_right _ _
        calc
          |deriv (srcfExtBranch (σ (m + len)) (srcfLowerPrefixDigit σ B f (m + len))) y| ≤
              M ⟨m + len, hmlt⟩ := hby.2
          _ = (M ⟨m + len, hmlt⟩ / c ⟨m + len, hmlt⟩) * c ⟨m + len, hmlt⟩ := by
              field_simp [hc.ne']
          _ ≤ R (m + len) * |deriv (srcfExtBranch (σ (m + len))
                (srcfLowerPrefixDigit σ B f (m + len))) x| :=
              mul_le_mul hratio hbx.1 hc.le (zero_le_one.trans (hR_ge1 _))
      have hico : ∏ k ∈ Finset.Ico m (m + (len + 1)), R k =
          (∏ k ∈ Finset.Ico m (m + len), R k) * R (m + len) := by
        rw [← Nat.add_assoc, Finset.prod_Ico_succ_top (by omega)]
      rw [hico]
      have hnn1 : 0 ≤ (∏ k ∈ Finset.Ico m (m + len), R k) *
          ‖fderiv ℝ (segWordMap (srcfLowerMaps σ B f α) w.init)
            (srcfLowerMaps σ B f α (m + len) (w (Fin.last len)) x)‖ :=
        mul_nonneg (zero_le_one.trans (prod_ge_one _ fun k _ ↦ hR_ge1 k)) (norm_nonneg _)
      calc
        ‖fderiv ℝ (segWordMap (srcfLowerMaps σ B f α) w.init)
              (srcfLowerMaps σ B f α (m + len) (w (Fin.last len)) y)‖ *
            ‖fderiv ℝ (srcfLowerMaps σ B f α (m + len) (w (Fin.last len))) y‖ ≤
          ((∏ k ∈ Finset.Ico m (m + len), R k) *
              ‖fderiv ℝ (segWordMap (srcfLowerMaps σ B f α) w.init)
                (srcfLowerMaps σ B f α (m + len) (w (Fin.last len)) x)‖) *
            (R (m + len) * ‖fderiv ℝ (srcfLowerMaps σ B f α (m + len) (w (Fin.last len))) x‖) :=
          mul_le_mul ih' hsingle (norm_nonneg _) hnn1
        _ = (∏ k ∈ Finset.Ico m (m + len), R k) * R (m + len) *
            (‖fderiv ℝ (segWordMap (srcfLowerMaps σ B f α) w.init)
                (srcfLowerMaps σ B f α (m + len) (w (Fin.last len)) x)‖ *
              ‖fderiv ℝ (srcfLowerMaps σ B f α (m + len) (w (Fin.last len))) x‖) := by ring
  refine ⟨C_pref, hC_ge1, fun {m len} hm w x hx y hy ↦ ?_⟩
  refine (hbd_prod hm w x hx y hy).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact prod_le_prod_of_subset_ge_one
    (fun k hk ↦ Finset.mem_range.2 ((Finset.mem_Ico.1 hk).2.trans_le hm))
    fun k _ ↦ hR_ge1 k

private lemma srcfLower_bdp {σ : ℕ → ℤ} {B : Set ℕ} {f : ℕ → ℝ} {α : ℝ}
    (hσ : IsSignSeq σ) (hf_adm : ∀ n, ∃ k ∈ B, IsAdmissibleStep (σ n) k ∧ (k : ℝ) ≤ f n)
    (hf_tend : Tendsto f atTop atTop) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (m len : ℕ) (w : SegWord (srcfLowerAlphabet σ B f α) m len),
      ∀ x ∈ extDomain, ∀ y ∈ extDomain,
        ‖fderiv ℝ (segWordMap (srcfLowerMaps σ B f α) w) y‖ ≤
          C * ‖fderiv ℝ (segWordMap (srcfLowerMaps σ B f α) w) x‖ := by
  obtain ⟨C_pref, hCp, hbdp_pref⟩ := bdp_prefix_segment hσ hf_adm hf_tend
  refine ⟨C_pref * bdpConst, one_le_mul_of_one_le_of_one_le hCp one_le_bdpConst, ?_⟩
  intro m len w x hx y hy
  by_cases hm : srcfLowerCutoffSeq B f α 0 ≤ m
  · rw [segWordMap_srcfLowerMaps_eq_srcfWordMap_ge hm w]
    have hseg := bdp_segment_fderiv (a := segWordPad w) hσ m len
      (fun j hj ↦ three_le_segWordPad hm w hj) hy hx
    exact (hseg.trans (le_mul_of_one_le_left
      (mul_nonneg (zero_le_one.trans one_le_bdpConst) (norm_nonneg _)) hCp)).trans_eq (by ring)
  · have hm_lt : m < srcfLowerCutoffSeq B f α 0 := not_le.1 hm
    let len₁ : ℕ := min len (srcfLowerCutoffSeq B f α 0 - m)
    let len₂ : ℕ := len - len₁
    have hlen : len = len₁ + len₂ := by dsimp [len₁, len₂]; omega
    let sp := segWordSplit (w.castLen hlen)
    have hcast_eq (z : ℝ) :
        segWordMap (srcfLowerMaps σ B f α) w z =
          segWordMap (srcfLowerMaps σ B f α) sp.1
            (segWordMap (srcfLowerMaps σ B f α) sp.2 z) := by
      have hrec : segWordAppend sp.1 sp.2 = w.castLen hlen := by
        dsimp only [sp]
        rw [← segWordAddEquiv_apply m len₁ len₂, ← segWordAddEquiv_symm_apply m len₁ len₂,
          Equiv.symm_apply_apply]
      rw [← segWordMap_castLen _ hlen w z, ← hrec, segWordMap_append]
    have hcomp_eq : segWordMap (srcfLowerMaps σ B f α) w =
        segWordMap (srcfLowerMaps σ B f α) sp.1 ∘
          segWordMap (srcfLowerMaps σ B f α) sp.2 := funext hcast_eq
    have hsp2_x := segWordMap_srcfLowerMaps_mapsTo_extDomain hσ hf_adm hf_tend sp.2 hx
    have hsp2_y := segWordMap_srcfLowerMaps_mapsTo_extDomain hσ hf_adm hf_tend sp.2 hy
    have hdx_1 := segWordMap_srcfLowerMaps_differentiableAt hσ hf_adm hf_tend sp.1 hsp2_x
    have hdx_2 := segWordMap_srcfLowerMaps_differentiableAt hσ hf_adm hf_tend sp.2 hx
    have hdy_1 := segWordMap_srcfLowerMaps_differentiableAt hσ hf_adm hf_tend sp.1 hsp2_y
    have hdy_2 := segWordMap_srcfLowerMaps_differentiableAt hσ hf_adm hf_tend sp.2 hy
    rw [hcomp_eq, norm_fderiv_eq_abs_deriv (hdx_1.comp x hdx_2), deriv_comp x hdx_1 hdx_2,
      norm_fderiv_eq_abs_deriv (hdy_1.comp y hdy_2), deriv_comp y hdy_1 hdy_2, abs_mul, abs_mul,
      ← norm_fderiv_eq_abs_deriv hdx_1, ← norm_fderiv_eq_abs_deriv hdx_2,
      ← norm_fderiv_eq_abs_deriv hdy_1, ← norm_fderiv_eq_abs_deriv hdy_2]
    have h1 := hbdp_pref (by dsimp [len₁]; omega) sp.1 _ hsp2_x _ hsp2_y
    have h2 : ‖fderiv ℝ (segWordMap (srcfLowerMaps σ B f α) sp.2) y‖ ≤
        bdpConst * ‖fderiv ℝ (segWordMap (srcfLowerMaps σ B f α) sp.2) x‖ := by
      rcases Nat.eq_zero_or_pos len₂ with hlen₂ | hlen₂_pos
      · have hsp2_eq : segWordMap (srcfLowerMaps σ B f α) sp.2 = id := funext fun z ↦ by
          rw [← segWordMap_castLen _ hlen₂ sp.2 z, segWordMap_zero]; rfl
        simp only [hsp2_eq, fderiv_id, ContinuousLinearMap.norm_id]
        exact le_mul_of_one_le_left zero_le_one one_le_bdpConst
      · have hm2 : srcfLowerCutoffSeq B f α 0 ≤ m + len₁ := by
          dsimp [len₁, len₂] at hlen₂_pos ⊢; omega
        rw [segWordMap_srcfLowerMaps_eq_srcfWordMap_ge hm2 sp.2]
        exact bdp_segment_fderiv (a := segWordPad sp.2) hσ (m + len₁) len₂
          (fun j hj ↦ three_le_segWordPad hm2 sp.2 hj) hy hx
    have hnn_p : 0 ≤ C_pref * ‖fderiv ℝ (segWordMap (srcfLowerMaps σ B f α) sp.1)
        (segWordMap (srcfLowerMaps σ B f α) sp.2 x)‖ :=
      mul_nonneg (zero_le_one.trans hCp) (norm_nonneg _)
    calc
      ‖fderiv ℝ (segWordMap (srcfLowerMaps σ B f α) sp.1)
            (segWordMap (srcfLowerMaps σ B f α) sp.2 y)‖ *
          ‖fderiv ℝ (segWordMap (srcfLowerMaps σ B f α) sp.2) y‖ ≤
        (C_pref * ‖fderiv ℝ (segWordMap (srcfLowerMaps σ B f α) sp.1)
            (segWordMap (srcfLowerMaps σ B f α) sp.2 x)‖) *
          (bdpConst * ‖fderiv ℝ (segWordMap (srcfLowerMaps σ B f α) sp.2) x‖) :=
        mul_le_mul h1 h2 (norm_nonneg _) hnn_p
      _ = (C_pref * bdpConst) *
          (‖fderiv ℝ (segWordMap (srcfLowerMaps σ B f α) sp.1)
              (segWordMap (srcfLowerMaps σ B f α) sp.2 x)‖ *
            ‖fderiv ℝ (segWordMap (srcfLowerMaps σ B f α) sp.2) x‖) := by ring

private lemma srcfLower_contraction_pt {σ : ℕ → ℤ} {B : Set ℕ} {f : ℕ → ℝ} {α : ℝ}
    (hσ : IsSignSeq σ) (hf_adm : ∀ n, ∃ k ∈ B, IsAdmissibleStep (σ n) k ∧ (k : ℝ) ≤ f n)
    (hf_tend : Tendsto f atTop atTop) (m : ℕ) :
    ∀ (k : ℕ) (u : SegWord (srcfLowerAlphabet σ B f α) m k) (x : ℝ),
      x ∈ Set.Icc (0 : ℝ) 1 →
      ‖fderiv ℝ (segWordMap (srcfLowerMaps σ B f α) u) x‖ ≤
        (1 / 4 : ℝ) ^ ((Finset.range k).filter
          fun j ↦ srcfLowerCutoffSeq B f α 0 ≤ m + j).card := by
  classical
  intro k u x hx
  induction k generalizing x with
  | zero => simp [segWordMap_zero']
  | succ k ih =>
    have hcomp : segWordMap (srcfLowerMaps σ B f α) u =
        segWordMap (srcfLowerMaps σ B f α) u.init ∘
          srcfLowerMaps σ B f α (m + k) (u (Fin.last k)) := funext (segWordMap_succ _ u)
    have hux : srcfLowerMaps σ B f α (m + k) (u (Fin.last k)) x ∈ Set.Icc (0 : ℝ) 1 := by
      rw [srcfLowerMaps_apply, srcfExtBranch_eqOn_Icc (σ (m + k)) _ hx]
      exact srcfBranch_mapsTo_Icc ((isSignSeq_iff σ).1 hσ (m + k))
        (mem_srcfLowerLevel_spec hσ hf_adm hf_tend (u (Fin.last k)).2).2.1 hx
    have hdi := segWordMap_srcfLowerMaps_differentiableAt hσ hf_adm hf_tend u.init
      (Icc_subset_extDomain hux)
    have hdl := srcfLowerMaps_differentiableAt_extDomain hσ hf_adm hf_tend (m + k)
      (u (Fin.last k)) (Icc_subset_extDomain hx)
    rw [hcomp, norm_fderiv_eq_abs_deriv (hdi.comp x hdl), deriv_comp x hdi hdl, abs_mul,
      ← norm_fderiv_eq_abs_deriv hdi]
    have ih' := ih u.init _ hux
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases hmk : srcfLowerCutoffSeq B f α 0 ≤ m + k
    · rw [ite_eq_left_iff.2 fun h ↦ absurd hmk h, Finset.card_insert_of_notMem (by simp),
        pow_succ]
      have h3 : 3 ≤ (u (Fin.last k)).1 := three_le_of_mem_srcfLowerLevel hmk (u (Fin.last k)).2
      have hq : |deriv (srcfLowerMaps σ B f α (m + k) (u (Fin.last k))) x| ≤ 1 / 4 :=
        abs_deriv_srcfExtBranch_Icc_le_quarter ((isSignSeq_iff σ).1 hσ (m + k)) h3 hx
      exact mul_le_mul ih' hq (abs_nonneg _) (by positivity)
    · rw [ite_eq_right_iff.2 fun h ↦ absurd h hmk]
      have h1 : |deriv (srcfLowerMaps σ B f α (m + k) (u (Fin.last k))) x| ≤ 1 :=
        abs_deriv_srcfExtBranch_Icc_le_one ((isSignSeq_iff σ).1 hσ (m + k))
          (mem_srcfLowerLevel_spec hσ hf_adm hf_tend (u (Fin.last k)).2).2.1 hx
      exact (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans (by simpa using ih')

/-- The constructed NCIFS `IsNonAutonomousCIFS (srcfLowerMaps σ B f α) (Set.Icc 0 1) extDomain`
for the lower bound of Proposition `\ref{lower}`. -/
theorem srcfLower_isNonAutonomousCIFS {σ : ℕ → ℤ} {B : Set ℕ} {f : ℕ → ℝ} {α : ℝ}
    (hσ : IsSignSeq σ) (hB : B.Infinite)
    (hf_adm : ∀ n : ℕ, ∃ k ∈ B, IsAdmissibleStep (σ n) k ∧ (k : ℝ) ≤ f n)
    (hf_tend : Tendsto f atTop atTop) (hα : α < exponentOfConvergence B) :
    IsNonAutonomousCIFS (srcfLowerMaps σ B f α) (Set.Icc (0 : ℝ) 1) extDomain := by
  refine IsNonAutonomousCIFS.of_convex (fun n ↦ inferInstance) (fun n ↦ ?_) isCompact_Icc
    (convex_Icc 0 1) (by rw [interior_Icc]; exact ⟨1 / 2, by norm_num, by norm_num⟩)
    (fun n i x hx ↦ ?_) (fun n i j hij ↦ ?_) isOpen_extDomain isBounded_extDomain
    isConnected_extDomain Icc_subset_extDomain
    (fun n i ↦ srcfExtBranch_mapsTo_extDomain ((isSignSeq_iff σ).1 hσ n)
      (mem_srcfLowerLevel_spec hσ hf_adm hf_tend i.2).2.1)
    (fun n i ↦ srcfExtBranch_injOn_extDomain ((isSignSeq_iff σ).1 hσ n)
      (mem_srcfLowerLevel_spec hσ hf_adm hf_tend i.2).2.1)
    (fun n i ↦ (srcfExtBranch_contDiffOn_two ((isSignSeq_iff σ).1 hσ n)
      (mem_srcfLowerLevel_spec hσ hf_adm hf_tend i.2).2.1).of_le one_le_two)
    (fun n i x hx ↦ srcfExtBranch_conformalAt_extDomain ((isSignSeq_iff σ).1 hσ n)
      (mem_srcfLowerLevel_spec hσ hf_adm hf_tend i.2).2.1 hx)
    (srcfLower_bdp hσ hf_adm hf_tend) ?_
  · by_cases hn : n < srcfLowerCutoffSeq B f α 0
    · exact ⟨⟨srcfLowerPrefixDigit σ B f n, by simp [srcfLowerLevel, hn]⟩⟩
    · obtain ⟨k, hk⟩ := srcfLowerBlock_nonempty hB hα (srcfLowerBlockIdx B f α n)
      exact ⟨⟨k, by rw [srcfLowerLevel, ite_eq_right_iff.2 fun h ↦ absurd h hn]; exact hk⟩⟩
  · rw [srcfLowerMaps_apply, srcfExtBranch_eqOn_Icc (σ n) i.1 hx]
    exact srcfBranch_mapsTo_Icc ((isSignSeq_iff σ).1 hσ n)
      (mem_srcfLowerLevel_spec hσ hf_adm hf_tend i.2).2.1 hx
  · have hne : i.1 ≠ j.1 := fun heq ↦ hij (Subtype.ext heq)
    have hdisj := srcfBranch_pairwise_disjoint_Ioo ((isSignSeq_iff σ).1 hσ n)
      (mem_srcfLowerLevel_spec hσ hf_adm hf_tend i.2).2.1
      (mem_srcfLowerLevel_spec hσ hf_adm hf_tend j.2).2.1 hne
    rw [interior_Icc]
    have him (u : srcfLowerAlphabet σ B f α n) :
        srcfLowerMaps σ B f α n u '' Set.Ioo 0 1 = srcfBranch (σ n) u.1 '' Set.Ioo 0 1 := by
      ext y; constructor <;> rintro ⟨x, hx, rfl⟩ <;> refine ⟨x, hx, ?_⟩
      · exact (srcfExtBranch_eqOn_Icc (σ n) u.1 ⟨hx.1.le, hx.2.le⟩).symm
      · exact srcfExtBranch_eqOn_Icc (σ n) u.1 ⟨hx.1.le, hx.2.le⟩
    dsimp only; rw [him i, him j]; exact hdisj
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, 2 * srcfLowerCutoffSeq B f α 0,
        fun m len hlen w ↦ ?_⟩
    classical
    have hcount : len - srcfLowerCutoffSeq B f α 0 ≤
        ((Finset.range len).filter fun j ↦ srcfLowerCutoffSeq B f α 0 ≤ m + j).card := by
      let t₀ := srcfLowerCutoffSeq B f α 0
      let S₁ := (Finset.range len).filter fun j ↦ t₀ ≤ m + j
      let S₂ := (Finset.range len).filter fun j ↦ ¬ (t₀ ≤ m + j)
      have hdisj : Disjoint S₁ S₂ :=
        Finset.disjoint_left.2 fun _ h1 h2 ↦
          (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2
      have hun : S₁ ∪ S₂ = Finset.range len := by
        ext j; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
        tauto
      have hcard_sum : S₁.card + S₂.card = len := by
        rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_range]
      have hS₂_le : S₂.card ≤ t₀ :=
        (Finset.card_le_card_of_injOn (fun j ↦ m + j)
          (fun j hj ↦ Finset.mem_range.2 (not_le.1 (Finset.mem_filter.1 hj).2))
          (fun _ _ _ _ h ↦ Nat.add_left_cancel h)).trans (by simp)
      have hS₁_ge : len - t₀ ≤ S₁.card := by omega
      exact hS₁_ge
    have hpow_le : (1 / 4 : ℝ) ^ ((Finset.range len).filter
          fun j ↦ srcfLowerCutoffSeq B f α 0 ≤ m + j).card ≤ (1 / 2 : ℝ) ^ len := by
      have h1 : (1 / 4 : ℝ) ^ ((Finset.range len).filter
            fun j ↦ srcfLowerCutoffSeq B f α 0 ≤ m + j).card ≤
          (1 / 4 : ℝ) ^ (len - srcfLowerCutoffSeq B f α 0) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hcount
      have h2 : (1 / 4 : ℝ) ^ (len - srcfLowerCutoffSeq B f α 0) =
          (1 / 2 : ℝ) ^ (2 * (len - srcfLowerCutoffSeq B f α 0)) := by
        rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, ← pow_mul]
      have h3 : (1 / 2 : ℝ) ^ (2 * (len - srcfLowerCutoffSeq B f α 0)) ≤ (1 / 2 : ℝ) ^ len :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      exact h1.trans (h2 ▸ h3)
    have _ : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, le_rfl, zero_le_one⟩⟩
    rw [ncifsDerivSupNorm_def]
    exact ciSup_le fun x ↦
      (srcfLower_contraction_pt hσ hf_adm hf_tend m len w x.1 x.2).trans hpow_le

/-- Lemma `\ref{contained}` of Nakajima–Takahasi: the limit set of the constructed NCIFS is
contained in `G_σ(B, f)`. -/
theorem srcfLower_limitSet_subset {σ : ℕ → ℤ} {B : Set ℕ} {f : ℕ → ℝ} {α : ℝ}
    (hσ : IsSignSeq σ) (hB : B.Infinite)
    (hf_adm : ∀ n : ℕ, ∃ k ∈ B, IsAdmissibleStep (σ n) k ∧ (k : ℝ) ≤ f n)
    (hf_tend : Tendsto f atTop atTop) (hα : α < exponentOfConvergence B) :
    (srcfLower_isNonAutonomousCIFS hσ hB hf_adm hf_tend hα).limitSet ⊆
      srcfSlowGrowthSet σ B f := by
  intro y hy
  rw [IsNonAutonomousCIFS.limitSet_def] at hy
  rcases hy with ⟨ω, rfl⟩
  let h := srcfLower_isNonAutonomousCIFS hσ hB hf_adm hf_tend hα
  let a : ℕ → ℕ := fun n ↦ (ω n).1
  have ha_spec : ∀ n : ℕ, a n ∈ B ∧ IsAdmissibleStep (σ n) (a n) ∧ (a n : ℝ) ≤ f n := fun n ↦
    mem_srcfLowerLevel_spec hσ hf_adm hf_tend (ω n).2
  have ha_adm : IsAdmissibleSeq σ a := (isAdmissibleSeq_iff σ a).2 fun n ↦ (ha_spec n).2.1
  have hseg_eq : ∀ (n : ℕ) {x : ℝ}, x ∈ Set.Icc (0 : ℝ) 1 →
      segWordMap (srcfLowerMaps σ B f α) (segRestrict ω 0 n) x = srcfWordMap σ a n x := by
    intro n; induction n with
    | zero => intro x _; simp [segWordMap_zero, srcfWordMap_zero]
    | succ n ih =>
      intro x hx
      rw [← snoc_segRestrict ω 0 n, segWordMap_snoc, srcfWordMap_succ, Nat.zero_add,
        srcfLowerMaps_apply, srcfExtBranch_eqOn_Icc (σ n) (a n) hx]
      exact ih (srcfBranch_mapsTo_Icc ((isSignSeq_iff σ).1 hσ n)
        ((isAdmissibleSeq_iff σ a).1 ha_adm n) hx)
  have hy_iInter : h.codingMap ω ∈ ⋂ n : ℕ, fundamentalInterval σ a n := by
    refine Set.mem_iInter.2 fun n ↦ ?_
    obtain ⟨x, hx, hxy⟩ := h.codingMap_mem_segWordMap_image ω n
    rw [fundamentalInterval_apply]
    exact ⟨x, hx, by rw [← hseg_eq n hx, hxy]⟩
  have ha_ge : ∀ n : ℕ, srcfLowerCutoffSeq B f α 0 ≤ n →
      srcfLowerBoundSeq B α (srcfLowerBlockIdx B f α n) ≤ a n := fun n hn ↦ by
    have hmem : a n ∈ srcfLowerLevel σ B f α n := (ω n).2
    rw [srcfLowerLevel, ite_eq_right_iff.2 fun h ↦ absurd h (not_lt.2 hn),
      mem_srcfLowerBlock_iff] at hmem
    exact hmem.1
  have ha_tend : Tendsto a atTop atTop := by
    have hb_tend : Tendsto (fun n ↦ srcfLowerBoundSeq B α (srcfLowerBlockIdx B f α n))
        atTop atTop :=
      (srcfLowerBoundSeq_strictMono B α).tendsto_atTop.comp (tendsto_srcfLowerBlockIdx B f α)
    refine tendsto_atTop.2 fun M ↦ ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hb_tend.eventually (eventually_ge_atTop M))
    exact eventually_atTop.2 ⟨max N (srcfLowerCutoffSeq B f α 0), fun n hn ↦
      (hN n ((le_max_left _ _).trans hn)).trans
        (ha_ge n ((le_max_right _ _).trans hn))⟩
  have hy_irr : Irrational (h.codingMap ω) := by
    refine (irrational_srcfLimit_iff hσ ha_adm hy_iInter).2 fun N ↦ ?_
    refine ⟨max N (srcfLowerCutoffSeq B f α 0), le_max_left _ _, ?_⟩
    have hmem := (ω (max N (srcfLowerCutoffSeq B f α 0))).2
    have h3 : 3 ≤ a (max N (srcfLowerCutoffSeq B f α 0)) :=
      three_le_of_mem_srcfLowerLevel (le_max_right _ _) hmem
    rcases (isSignSeq_iff σ).1 hσ (max N (srcfLowerCutoffSeq B f α 0)) with hs | hs <;>
      [rw [hs]; rw [hs]] <;> omega
  have hy_Icc : h.codingMap ω ∈ Set.Icc (0 : ℝ) 1 := by
    simpa [fundamentalInterval_zero] using Set.mem_iInter.1 hy_iInter 0
  have hy_unit : h.codingMap ω ∈ irrationalUnit := by
    rw [mem_irrationalUnit_iff]
    exact ⟨lt_of_le_of_ne hy_Icc.1 fun h0 ↦ hy_irr.ne_nat 0 (by simpa using h0.symm),
      lt_of_le_of_ne hy_Icc.2 fun h1 ↦ hy_irr.ne_nat 1 (by simpa using h1), hy_irr⟩
  have hy_dig : srcfDigit σ (h.codingMap ω) = a :=
    srcfDigit_eq_of_mem_iInter hσ hy_unit ha_adm hy_iInter
  rw [mem_srcfSlowGrowthSet_iff, mem_srcfRestrictedSet_iff, hy_dig]
  exact ⟨⟨hy_unit, fun n ↦ (ha_spec n).1, ha_tend⟩, fun n ↦ (ha_spec n).2.2⟩

/-- Lemma `\ref{subexp}` of Nakajima–Takahasi: the constructed NCIFS has subexponentially bounded
alphabets. -/
theorem srcfLower_subexponentiallyBounded (σ : ℕ → ℤ) {B : Set ℕ} (hB : B.Infinite)
    (f : ℕ → ℝ) (hf_tend : Tendsto f atTop atTop) {α : ℝ}
    (hα : α < exponentOfConvergence B) :
    IsSubexponentiallyBounded (srcfLowerAlphabet σ B f α) := by
  rw [isSubexponentiallyBounded_iff]
  refine ⟨fun _ ↦ inferInstance, ?_⟩
  have htend_rhs :
      Tendsto (fun n : ℕ ↦ 1 / ((srcfLowerBlockIdx B f α n : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      ((tendsto_natCast_atTop_atTop.comp (tendsto_srcfLowerBlockIdx B f α)).atTop_add
        tendsto_const_nhds)
  refine squeeze_zero' ?_ ?_ htend_rhs
  · refine eventually_atTop.2 ⟨srcfLowerCutoffSeq B f α 1, fun n hn ↦ ?_⟩
    have hn0 : srcfLowerCutoffSeq B f α 0 ≤ n :=
      (srcfLowerCutoffSeq_strictMono B f α Nat.zero_lt_one).le.trans hn
    have hn_ne : ¬ n < srcfLowerCutoffSeq B f α 0 := not_lt.2 hn0
    have hcard_pos : (1 : ℝ) ≤ (Nat.card (srcfLowerAlphabet σ B f α n) : ℝ) := by
      dsimp only [srcfLowerAlphabet]
      rw [Nat.card_eq_fintype_card, Fintype.card_coe, srcfLowerLevel,
        ite_eq_right_iff.2 fun h ↦ absurd h hn_ne]
      exact_mod_cast Finset.card_pos.2 (srcfLowerBlock_nonempty hB hα _)
    exact div_nonneg (Real.log_nonneg hcard_pos) (Nat.cast_nonneg n)
  · refine eventually_atTop.2 ⟨srcfLowerCutoffSeq B f α 1, fun n hn ↦ ?_⟩
    have hn0 : srcfLowerCutoffSeq B f α 0 ≤ n :=
      (srcfLowerCutoffSeq_strictMono B f α Nat.zero_lt_one).le.trans hn
    have hn_ne : ¬ n < srcfLowerCutoffSeq B f α 0 := not_lt.2 hn0
    have hidx1 : 1 ≤ srcfLowerBlockIdx B f α n := le_srcfLowerBlockIdx_of_cutoff_le hn
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hidx1)
    have hcard_eq : (Nat.card (srcfLowerAlphabet σ B f α n) : ℝ) =
        ((srcfLowerBlock B α (m + 1)).card : ℝ) := by
      dsimp only [srcfLowerAlphabet]
      rw [Nat.card_eq_fintype_card, Fintype.card_coe, srcfLowerLevel,
        ite_eq_right_iff.2 fun h ↦ absurd h hn_ne, hm]
    have hcard_pos : (1 : ℝ) ≤ ((srcfLowerBlock B α (m + 1)).card : ℝ) := by
      exact_mod_cast Finset.card_pos.2 (srcfLowerBlock_nonempty hB hα (m + 1))
    have hun : (0 : ℝ) < srcfLowerCutoffSeq B f α (m + 1) := by
      exact_mod_cast Nat.pos_of_ne_zero (by
        have := (one_le_srcfLowerCutoffSeq_zero B f α).trans
          ((srcfLowerCutoffSeq_strictMono B f α).monotone (Nat.zero_le (m + 1)))
        omega)
    have hle_n : (srcfLowerCutoffSeq B f α (m + 1) : ℝ) ≤ n := by
      exact_mod_cast hm ▸ srcfLowerCutoffSeq_blockIdx_le hn0
    have hdiv_le : Real.log ((srcfLowerBlock B α (m + 1)).card : ℝ) / (n : ℝ) ≤
        Real.log ((srcfLowerBlock B α (m + 1)).card : ℝ) /
          (srcfLowerCutoffSeq B f α (m + 1) : ℝ) :=
      div_le_div_of_nonneg_left (Real.log_nonneg hcard_pos) hun hle_n
    have hcut := log_card_div_cutoff_le (B := B) hf_tend α m
    have hm_rhs : (1 : ℝ) / ((m : ℝ) + 2) = 1 / ((srcfLowerBlockIdx B f α n : ℝ) + 1) := by
      rw [hm]; push_cast; ring
    rw [hcard_eq]
    exact hdiv_le.trans (hcut.trans_eq hm_rhs)

end
end Papers.arxiv_2209_08318
