module

public import Papers.arxiv_2204_04331.CalderonZygmund

import Mathlib.Analysis.PSeries

/-!
# Variable-Exponent Calderón–Zygmund Template Inequality and Sharpness Witnesses

Variable-exponent dyadic Calderón–Zygmund partition cells, template inequality for `1 ≤ t`, and
sharpness counterexamples / critical endpoint witnesses for `arXiv:2204.04331`
(`main.tex`), building on
`Papers.arxiv_2204_04331.CalderonZygmund`.

## Main declarations

* Deterministic disjoint dyadic partition cells: `Papers.arxiv_2204_04331.czPartitionSet`,
  with characterization `Papers.arxiv_2204_04331.mem_czPartitionSet_iff`, doubled-interval
  containment `Papers.arxiv_2204_04331.czPartitionSet_subset_discreteDyadicDouble`, level-shell
  bounds `Papers.arxiv_2204_04331.mem_czPartitionSet_bounds`, pairwise disjointness
  `Papers.arxiv_2204_04331.czPartitionSet_pairwiseDisjoint`, and exhaustive covering for `1 ≤ t`
  `Papers.arxiv_2204_04331.exists_mem_czPartitionSet`.
* Variable-exponent Calderón–Zygmund template inequality:
  `Papers.arxiv_2204_04331.calderon_zygmund_template`.
* Sharpness counterexamples and endpoint witness:
  - `Papers.arxiv_2204_04331.cd_general_counterexample_alpha_p`: `α * p > 1` counterexample to
    `Papers.arxiv_2204_04331.calderon_zygmund_seq` (`α = 1/2`, `p = 3`, `t = 1`).
  - `Papers.arxiv_2204_04331.calderon_zygmund_seq_endpoint_half_two`: critical `α * p = 1`
    endpoint witness (`α = 1/2`, `p = 2`, `t = 1/2`).
  - `Papers.arxiv_2204_04331.cd_template_counterexample_small_t`: `0 < t < 1 / 9` counterexample
    showing that level-set shells can be empty on every doubled stopping-time interval when
    `A = 9 * t < 1`.

## Source correspondence

* `main.tex` (up to `\end{document}` at line 1150), Section 4
  (lines 663–775):
  - Theorem 4.1 (, lines 664–671) sharpness and endpoint witnesses:
    `Papers.arxiv_2204_04331.cd_general_counterexample_alpha_p`,
    `Papers.arxiv_2204_04331.calderon_zygmund_seq_endpoint_half_two`.
  - Lemma 4.3 (, lines 734–738):
    `Papers.arxiv_2204_04331.czPartitionSet`,
    `Papers.arxiv_2204_04331.calderon_zygmund_template`,
    `Papers.arxiv_2204_04331.cd_template_counterexample_small_t`.

## Formalization Notes

* Theorem 4.1 (, `main.tex` lines 664–671) omits the sharp integrability
  condition `α * p ≤ 1` (`p ≤ 1 / α` when `α > 0`);
  `Papers.arxiv_2204_04331.cd_general_counterexample_alpha_p` exhibits `α = 1/2`, `p = 3`,
  `t = 1`, and `a n = 10 * (1 + |n|)^{-1/2} ∈ ℓ^3(ℤ)` violating conclusions (i)–(ii), while
  `Papers.arxiv_2204_04331.calderon_zygmund_seq_endpoint_half_two` witnesses non-vacuity at the
  critical endpoint `α * p = 1`.
* Lemma 4.3 (, `main.tex` lines 734–738) is stated for `0 < t < 1 / 9`
  (`A = 9t < 1`) with `Ω_k = {M_α a > A^k}`, where `Ω_{k+1} \ Ω_k` is disjoint from `Ω_k` and
  need not be covered by `⋃_j 2 I_j^k`
  (`Papers.arxiv_2204_04331.cd_template_counterexample_small_t` shows all `E_j^k` are empty for
  `α = 0`, `t = 1 / 18`, `a = Pi.single 0 1`, `q ≡ 2` while the left-hand side is at least `1`).
  Taking `1 ≤ t` (`A = 9t ≥ 9 > 1`) reverses the nesting so `Ω_k \ Ω_{k+1} ⊆ Ω_k` and gives
  `Papers.arxiv_2204_04331.calderon_zygmund_template` with prefactor
  `(A ^ 2 * 2 ^ (1 - α)) ^ varExpSup q`.
-/

public section

namespace Papers.arxiv_2204_04331

open MeasureTheory Filter Finset Set Topology
open scoped BigOperators ENNReal

/-! ### 5. Variable-Exponent Calderón–Zygmund Template Inequality -/

/-- Deterministic finite disjoint partition cell at dyadic level `k : ℤ` and pair `u : ℕ × ℤ`,
collecting those `i ∈ 2 I_u` (for `u ∈ czDyadicFinset α a (A ^ (k - 1))`) with
`A ^ k < M_α a(i) ≤ A ^ (k + 1)` that do not belong to `2 I_v` for any lexicographically earlier
pair `v ∈ czDyadicFinset α a (A ^ (k - 1))`. -/
noncomputable def czPartitionSet (α : ℝ) (a : ℤ → ℝ) (A : ℝ) (k : ℤ) (u : ℕ × ℤ) :
    Finset ℤ :=
  @ite _ (u ∈ czDyadicFinset α a (A ^ (k - 1))) (Classical.propDecidable _)
    (@Finset.filter ℤ
      (fun i ↦
        A ^ k < discreteFracMaximal α a i ∧
        discreteFracMaximal α a i ≤ A ^ (k + 1) ∧
        ∀ v ∈ czDyadicFinset α a (A ^ (k - 1)),
          (v.1 < u.1 ∨ (v.1 = u.1 ∧ v.2 < u.2)) → i ∉ discreteDyadicDouble v.1 v.2)
      (Classical.decPred _) (discreteDyadicDouble u.1 u.2))
    ∅

theorem czPartitionSet_def (α : ℝ) (a : ℤ → ℝ) (A : ℝ) (k : ℤ) (u : ℕ × ℤ) :
    czPartitionSet α a A k u =
      @ite _ (u ∈ czDyadicFinset α a (A ^ (k - 1))) (Classical.propDecidable _)
        (@Finset.filter ℤ
          (fun i ↦
            A ^ k < discreteFracMaximal α a i ∧
            discreteFracMaximal α a i ≤ A ^ (k + 1) ∧
            ∀ v ∈ czDyadicFinset α a (A ^ (k - 1)),
              (v.1 < u.1 ∨ (v.1 = u.1 ∧ v.2 < u.2)) → i ∉ discreteDyadicDouble v.1 v.2)
          (Classical.decPred _) (discreteDyadicDouble u.1 u.2))
        ∅ := by rfl

theorem mem_czPartitionSet_iff {α : ℝ} {a : ℤ → ℝ} {A : ℝ} {k : ℤ} {u : ℕ × ℤ} {i : ℤ} :
    i ∈ czPartitionSet α a A k u ↔
      u ∈ czDyadicFinset α a (A ^ (k - 1)) ∧
      i ∈ discreteDyadicDouble u.1 u.2 ∧
      A ^ k < discreteFracMaximal α a i ∧
      discreteFracMaximal α a i ≤ A ^ (k + 1) ∧
      ∀ v ∈ czDyadicFinset α a (A ^ (k - 1)),
        (v.1 < u.1 ∨ (v.1 = u.1 ∧ v.2 < u.2)) → i ∉ discreteDyadicDouble v.1 v.2 := by
  classical
  rw [czPartitionSet_def]
  split_ifs with hu
  · simp only [Finset.mem_filter, hu, true_and]
  · simp [hu]

/-- Every partition cell `czPartitionSet α a A k u` is contained in
`discreteDyadicDouble u.1 u.2`. -/
theorem czPartitionSet_subset_discreteDyadicDouble (α : ℝ) (a : ℤ → ℝ) (A : ℝ) (k : ℤ)
    (u : ℕ × ℤ) :
    czPartitionSet α a A k u ⊆ discreteDyadicDouble u.1 u.2 := fun _ hi ↦
  (mem_czPartitionSet_iff.mp hi).2.1

/-- Elements of `czPartitionSet α a A k u` lie in the level shell `(A ^ k, A ^ (k + 1)]`. -/
theorem mem_czPartitionSet_bounds {α : ℝ} {a : ℤ → ℝ} {A : ℝ} {k : ℤ} {u : ℕ × ℤ} {i : ℤ}
    (hi : i ∈ czPartitionSet α a A k u) :
    A ^ k < discreteFracMaximal α a i ∧ discreteFracMaximal α a i ≤ A ^ (k + 1) :=
  ⟨(mem_czPartitionSet_iff.mp hi).2.2.1, (mem_czPartitionSet_iff.mp hi).2.2.2.1⟩

/-- For `1 < A`, the cells `czPartitionSet α a A k u` are pairwise disjoint across `(k, u)`. -/
theorem czPartitionSet_pairwiseDisjoint {α : ℝ} {a : ℤ → ℝ} {A : ℝ} (hA : 1 < A) :
    (Set.univ : Set (ℤ × ℕ × ℤ)).PairwiseDisjoint
      (fun p ↦ czPartitionSet α a A p.1 p.2) := by
  intro p₁ _ p₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  have h1 := mem_czPartitionSet_iff.mp hi₁
  have h2 := mem_czPartitionSet_iff.mp hi₂
  by_cases hk : p₁.1 = p₂.1
  · have hu : p₁.2 ≠ p₂.2 := fun h ↦ hne (Prod.ext hk h)
    have hlt_or :
        (p₁.2.1 < p₂.2.1 ∨ (p₁.2.1 = p₂.2.1 ∧ p₁.2.2 < p₂.2.2)) ∨
        (p₂.2.1 < p₁.2.1 ∨ (p₂.2.1 = p₁.2.1 ∧ p₂.2.2 < p₁.2.2)) := by
      rcases lt_trichotomy p₁.2.1 p₂.2.1 with hlt | heq | hgt
      · exact Or.inl (Or.inl hlt)
      · rcases lt_trichotomy p₁.2.2 p₂.2.2 with hlt2 | heq2 | hgt2
        · exact Or.inl (Or.inr ⟨heq, hlt2⟩)
        · exact absurd (Prod.ext heq heq2) hu
        · exact Or.inr (Or.inr ⟨heq.symm, hgt2⟩)
      · exact Or.inr (Or.inl hgt)
    rcases hlt_or with h12 | h21
    · exact h2.2.2.2.2 p₁.2 (hk ▸ h1.1) h12 h1.2.1
    · exact h1.2.2.2.2 p₂.2 (hk ▸ h2.1) h21 h2.2.1
  · rcases lt_or_gt_of_ne hk with h12 | h21
    · have hle : A ^ (p₁.1 + 1) ≤ A ^ p₂.1 := zpow_le_zpow_right₀ hA.le (by omega)
      linarith [h1.2.2.2.1, h2.2.2.1]
    · have hle : A ^ (p₂.1 + 1) ≤ A ^ p₁.1 := zpow_le_zpow_right₀ hA.le (by omega)
      linarith [h2.2.2.2.1, h1.2.2.1]

/-- For `0 ≤ α < 1`, `1 ≤ p`, `α * p ≤ 1`, `a ∈ ℓ^p(ℤ)`, `1 ≤ t`, and `A = 9 * t`, every index `i`
with `0 < discreteFracMaximal α a i` lies in `czPartitionSet α a A k u` for some `k : ℤ` and
`u ∈ czDyadicFinset α a (A ^ (k - 1))`. -/
theorem exists_mem_czPartitionSet {α p : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) (hp : 1 ≤ p)
    (hαp : α * p ≤ 1) {a : ℤ → ℝ} (ha : Summable (fun k : ℤ ↦ |a k| ^ p)) {t : ℝ}
    (ht : 1 ≤ t) {i : ℤ} (hi : 0 < discreteFracMaximal α a i) :
    let A : ℝ := 9 * t
    ∃ k : ℤ, ∃ u ∈ czDyadicFinset α a (A ^ (k - 1)), i ∈ czPartitionSet α a A k u := by
  intro A
  have hA : 1 < A := by dsimp only [A]; linarith
  have hA_pos : 0 < A := zero_lt_one.trans hA
  have hlogA_pos : 0 < Real.log A := Real.log_pos hA
  set M : ℝ := discreteFracMaximal α a i
  set k : ℤ := ⌈Real.log M / Real.log A⌉ - 1
  have hceil_lt : (k : ℝ) < Real.log M / Real.log A := by
    have h := Int.ceil_lt_add_one (Real.log M / Real.log A)
    dsimp only [k]; push_cast; linarith
  have hle_ceil : Real.log M / Real.log A ≤ ((k + 1 : ℤ) : ℝ) := by
    have h := Int.le_ceil (Real.log M / Real.log A)
    dsimp only [k]; push_cast; linarith
  have hAk_lt : A ^ k < M := by
    have hmul : (k : ℝ) * Real.log A < Real.log M := (lt_div_iff₀ hlogA_pos).mp hceil_lt
    have hexp : Real.exp (Real.log A * (k : ℝ)) < Real.exp (Real.log M) :=
      Real.exp_lt_exp.mpr (by linarith)
    rwa [Real.exp_log hi, ← Real.rpow_def_of_pos hA_pos, Real.rpow_intCast] at hexp
  have hM_le : M ≤ A ^ (k + 1) := by
    have hmul : Real.log M ≤ ((k + 1 : ℤ) : ℝ) * Real.log A := (div_le_iff₀ hlogA_pos).mp hle_ceil
    have hexp : Real.exp (Real.log M) ≤ Real.exp (Real.log A * ((k + 1 : ℤ) : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    rwa [Real.exp_log hi, ← Real.rpow_def_of_pos hA_pos, Real.rpow_intCast] at hexp
  have ht'_pos : 0 < A ^ (k - 1) := zpow_pos hA_pos _
  have hcov_hyp : 9 * A ^ (k - 1) < M := by
    have h9leA : 9 ≤ A := by dsimp only [A]; linarith
    have hmul_le : 9 * A ^ (k - 1) ≤ A * A ^ (k - 1) :=
      mul_le_mul_of_nonneg_right h9leA ht'_pos.le
    have hAk_eq : A * A ^ (k - 1) = A ^ k := by
      nth_rw 1 [← zpow_one A]
      rw [← zpow_add₀ hA_pos.ne']
      congr 1; ring
    linarith
  obtain ⟨w, hw_mem, hwi⟩ :=
    calderon_zygmund_weak_cov_real hα hα1 hp hαp ha ht'_pos i hcov_hyp
  let S : Finset (ℕ × ℤ) :=
    (czDyadicFinset α a (A ^ (k - 1))).filter fun v ↦ i ∈ discreteDyadicDouble v.1 v.2
  have hwS : w ∈ S := Finset.mem_filter.mpr ⟨hw_mem, hwi⟩
  obtain ⟨u₁, hu₁S, hmin₁⟩ := Finset.exists_min_image S Prod.fst ⟨w, hwS⟩
  let S' : Finset (ℕ × ℤ) := S.filter fun v ↦ v.1 = u₁.1
  obtain ⟨u, huS', hmin₂⟩ :=
    Finset.exists_min_image S' Prod.snd ⟨u₁, Finset.mem_filter.mpr ⟨hu₁S, rfl⟩⟩
  have huS : u ∈ S := (Finset.mem_filter.mp huS').1
  have hu_eq : u.1 = u₁.1 := (Finset.mem_filter.mp huS').2
  have hu_cz : u ∈ czDyadicFinset α a (A ^ (k - 1)) := (Finset.mem_filter.mp huS).1
  have hu_i : i ∈ discreteDyadicDouble u.1 u.2 := (Finset.mem_filter.mp huS).2
  refine ⟨k, u, hu_cz, mem_czPartitionSet_iff.mpr ⟨hu_cz, hu_i, hAk_lt, hM_le, ?_⟩⟩
  intro v hv hlt hvi
  have hvS : v ∈ S := Finset.mem_filter.mpr ⟨hv, hvi⟩
  have hle1 : u.1 ≤ v.1 := hu_eq ▸ hmin₁ v hvS
  rcases hlt with hlt1 | ⟨heq1, hlt2⟩
  · omega
  · have hle2 : u.2 ≤ v.2 := hmin₂ v (Finset.mem_filter.mpr ⟨hvS, heq1.trans hu_eq⟩)
    omega

private lemma dyadicDouble_frac_avg_ge (α : ℝ) (a : ℤ → ℝ) (u : ℕ × ℤ) :
    ((discreteDyadicInterval u.1 u.2).card : ℝ) ^ (α - 1) *
        ∑ r ∈ discreteDyadicInterval u.1 u.2, |a r| ≤
      (2 : ℝ) ^ (1 - α) *
        (((discreteDyadicDouble u.1 u.2).card : ℝ) ^ (α - 1) *
          ∑ r ∈ discreteDyadicDouble u.1 u.2, |a r|) := by
  have hsum_sub :
      ∑ r ∈ discreteDyadicInterval u.1 u.2, |a r| ≤
        ∑ r ∈ discreteDyadicDouble u.1 u.2, |a r| :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (discreteDyadicInterval_subset_discreteDyadicDouble u.1 u.2)
      fun _ _ _ ↦ abs_nonneg _
  have hcard_pos : (0 : ℝ) < ((discreteDyadicInterval u.1 u.2).card : ℝ) :=
    Nat.cast_pos.mpr (isDiscreteInterval_discreteDyadicInterval u.1 u.2).card_pos
  have hcard_double :
      ((discreteDyadicDouble u.1 u.2).card : ℝ) =
        2 * ((discreteDyadicInterval u.1 u.2).card : ℝ) := by
    exact_mod_cast card_discreteDyadicDouble u.1 u.2
  have hpow_double :
      ((discreteDyadicDouble u.1 u.2).card : ℝ) ^ (α - 1) =
        (2 : ℝ) ^ (α - 1) * ((discreteDyadicInterval u.1 u.2).card : ℝ) ^ (α - 1) := by
    rw [hcard_double, Real.mul_rpow zero_le_two hcard_pos.le]
  have hinv2 : (2 : ℝ) ^ (1 - α) * (2 : ℝ) ^ (α - 1) = 1 := by
    rw [← Real.rpow_add zero_lt_two, show (1 - α) + (α - 1) = 0 by ring, Real.rpow_zero]
  calc
    ((discreteDyadicInterval u.1 u.2).card : ℝ) ^ (α - 1) *
        ∑ r ∈ discreteDyadicInterval u.1 u.2, |a r|
      ≤ ((discreteDyadicInterval u.1 u.2).card : ℝ) ^ (α - 1) *
          ∑ r ∈ discreteDyadicDouble u.1 u.2, |a r| :=
        mul_le_mul_of_nonneg_left hsum_sub (Real.rpow_nonneg hcard_pos.le _)
    _ = (2 : ℝ) ^ (1 - α) *
          (((discreteDyadicDouble u.1 u.2).card : ℝ) ^ (α - 1) *
            ∑ r ∈ discreteDyadicDouble u.1 u.2, |a r|) := by
        rw [hpow_double, ← mul_assoc, ← mul_assoc, hinv2, one_mul]

private lemma tsum_biUnion_finset {ι κ : Type*} (s : Finset ι) (t : ι → Finset κ)
    (h : (s : Set ι).PairwiseDisjoint (fun i ↦ (t i : Set κ))) (f : κ → ℝ≥0∞) :
    ∑' x : ⋃ i ∈ (s : Set ι), (t i : Set κ), f x = ∑ i ∈ s, ∑ x ∈ t i, f x := by
  rw [tsum_biUnion h, Finset.tsum_subtype' s fun i ↦ ∑' x : ↥(t i : Set κ), f x]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.tsum_subtype' (t i) f

private lemma tsum_eq_tsum_partition {ι κ : Type*} (s : ℤ → Finset ι) (P : ℤ → ι → Finset κ)
    (hdisj : (Set.univ : Set (ℤ × ι)).PairwiseDisjoint (fun p ↦ P p.1 p.2))
    (S : Set κ) (hS : S = ⋃ k : ℤ, ⋃ u ∈ (s k : Set ι), (P k u : Set κ))
    (f : κ → ℝ≥0∞) (hf0 : ∀ x : κ, x ∉ S → f x = 0) :
    ∑' x : κ, f x = ∑' k : ℤ, ∑ u ∈ s k, ∑ x ∈ P k u, f x := by
  let T : ℤ → Set κ := fun k ↦ ⋃ u ∈ (s k : Set ι), (P k u : Set κ)
  have hS_eq : S = ⋃ k : ℤ, T k := hS
  have hT_disj : Set.univ.PairwiseDisjoint T := by
    intro k₁ _ k₂ _ hk
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    simp only [T, Set.mem_iUnion, Finset.mem_coe] at hx₁ hx₂
    obtain ⟨u₁, -, hxu₁⟩ := hx₁
    obtain ⟨u₂, -, hxu₂⟩ := hx₂
    have hd := hdisj (Set.mem_univ (k₁, u₁)) (Set.mem_univ (k₂, u₂))
      (fun h ↦ hk (congrArg Prod.fst h))
    exact Finset.disjoint_left.mp hd hxu₁ hxu₂
  have hS_split : ∑' x : κ, f x = ∑' x : S, f x := by
    have huniv : (Set.univ : Set κ) = S ∪ Sᶜ := (Set.union_compl_self S).symm
    have hcompl : ∑' x : ↥(Sᶜ), f x = 0 := by
      rw [tsum_eq_zero_iff]
      rintro ⟨x, hx⟩
      exact hf0 x hx
    rw [← tsum_univ, huniv, tsum_union_of_disjoint disjoint_compl_right, hcompl, add_zero]
  rw [hS_split, hS_eq, tsum_iUnion hT_disj]
  refine tsum_congr fun k ↦ ?_
  have hdisj_k : (s k : Set ι).PairwiseDisjoint (fun u ↦ (P k u : Set κ)) := by
    intro u₁ _ u₂ _ hu
    exact Finset.disjoint_coe.mpr
      (hdisj (Set.mem_univ (k, u₁)) (Set.mem_univ (k, u₂)) (fun h ↦ hu (congrArg Prod.snd h)))
  exact tsum_biUnion_finset (s k) (P k) hdisj_k f

/-- Variable-exponent Calderón–Zygmund template inequality (`1 ≤ t`, `A = 9 * t`): for `0 ≤ α < 1`,
`1 ≤ p`, `α * p ≤ 1`, `a ∈ ℓ^p(ℤ)`, and `q ∈ 𝒮` (`IsBoundedExponent q`),
`∑_{i ∈ ℤ} (M_α a(i))^{q(i)} ≤ (A ^ 2 * 2 ^ (1 - α))^{q_+} ∑_k ∑_{u} ∑_{i ∈ czPartitionSet}
(|2 I_u|^{α - 1} ∑_{r ∈ 2 I_u} |a(r)|)^{q(i)}`. -/
theorem calderon_zygmund_template {α p : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) (hp : 1 ≤ p)
    (hαp : α * p ≤ 1) {a : ℤ → ℝ} (ha : Summable (fun k : ℤ ↦ |a k| ^ p)) {q : ℤ → ℝ}
    (hq : IsBoundedExponent q) {t : ℝ} (ht : 1 ≤ t) :
    let A : ℝ := 9 * t
    ∑' i : ℤ, discreteFracMaximalENorm α a i ^ (q i) ≤
      ENNReal.ofReal ((A ^ 2 * 2 ^ (1 - α)) ^ varExpSup q) *
        ∑' k : ℤ, ∑ u ∈ czDyadicFinset α a (A ^ (k - 1)),
          ∑ i ∈ czPartitionSet α a A k u,
            ENNReal.ofReal (((discreteDyadicDouble u.1 u.2).card : ℝ) ^ (α - 1) *
              ∑ r ∈ discreteDyadicDouble u.1 u.2, |a r|) ^ (q i) := by
  intro A
  have hA : 1 < A := by dsimp only [A]; linarith
  have hA_pos : 0 < A := zero_lt_one.trans hA
  let f : ℤ → ℝ≥0∞ := fun i ↦ discreteFracMaximalENorm α a i ^ (q i)
  have hfin : ∀ i : ℤ, discreteFracMaximalENorm α a i < ⊤ :=
    discreteFracMaximalENorm_lt_top_of_summable_rpow hp hαp ha
  have hzero : ∀ i : ℤ, ¬ (0 < discreteFracMaximal α a i) → f i = 0 := by
    intro i hi
    have hi0 : discreteFracMaximal α a i = 0 :=
      le_antisymm (not_lt.mp hi) (discreteFracMaximal_nonneg α a i)
    have henorm0 : discreteFracMaximalENorm α a i = 0 := by
      rw [← ENNReal.ofReal_toReal (hfin i).ne, ← discreteFracMaximal_def, hi0, ENNReal.ofReal_zero]
    dsimp only [f]
    rw [henorm0,
      ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le (one_le_p_of_isBoundedExponent hq i))]
  have hS_eq :
      {i : ℤ | 0 < discreteFracMaximal α a i} =
        ⋃ k : ℤ, ⋃ u ∈ (czDyadicFinset α a (A ^ (k - 1)) : Set (ℕ × ℤ)),
          (czPartitionSet α a A k u : Set ℤ) := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_coe]
    exact ⟨fun hi ↦ by
        obtain ⟨k, u, hu, hiu⟩ := exists_mem_czPartitionSet hα hα1 hp hαp ha ht hi
        exact ⟨k, u, hu, hiu⟩,
      fun ⟨k, _, _, hiu⟩ ↦ (zpow_pos hA_pos k).trans (mem_czPartitionSet_bounds hiu).1⟩
  have htsum_eq := tsum_eq_tsum_partition
    (fun k ↦ czDyadicFinset α a (A ^ (k - 1))) (czPartitionSet α a A)
    (czPartitionSet_pairwiseDisjoint hA) {i : ℤ | 0 < discreteFracMaximal α a i}
    hS_eq f hzero
  have hpt : ∀ (k : ℤ) (u : ℕ × ℤ) (i : ℤ),
      u ∈ czDyadicFinset α a (A ^ (k - 1)) → i ∈ czPartitionSet α a A k u →
      f i ≤ ENNReal.ofReal ((A ^ 2 * 2 ^ (1 - α)) ^ varExpSup q) *
        ENNReal.ofReal (((discreteDyadicDouble u.1 u.2).card : ℝ) ^ (α - 1) *
          ∑ r ∈ discreteDyadicDouble u.1 u.2, |a r|) ^ (q i) := by
    intro k u i hu hi
    have hqi_pos : 0 < q i := zero_lt_one.trans_le (one_le_p_of_isBoundedExponent hq i)
    have hu_cz :=
      (mem_czDyadicFinset_iff_of_summable hp hαp ha (zpow_pos hA_pos (k - 1))).mp hu
    set B : ℝ :=
      ((discreteDyadicDouble u.1 u.2).card : ℝ) ^ (α - 1) *
        ∑ r ∈ discreteDyadicDouble u.1 u.2, |a r|
    have hB_nonneg : 0 ≤ B :=
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have hA_km1_le : A ^ (k - 1) ≤ (2 : ℝ) ^ (1 - α) * B :=
      (isCZDyadicPair_iff.mp hu_cz).1.le.trans (dyadicDouble_frac_avg_ge α a u)
    have hAk1_eq : A ^ (k + 1) = A ^ 2 * A ^ (k - 1) := by
      rw [← zpow_natCast A 2, ← zpow_add₀ hA_pos.ne']
      congr 1; omega
    have hM_le : discreteFracMaximal α a i ≤ (A ^ 2 * (2 : ℝ) ^ (1 - α)) * B := by
      calc
        discreteFracMaximal α a i ≤ A ^ (k + 1) := (mem_czPartitionSet_bounds hi).2
        _ = A ^ 2 * A ^ (k - 1) := hAk1_eq
        _ ≤ A ^ 2 * ((2 : ℝ) ^ (1 - α) * B) := mul_le_mul_of_nonneg_left hA_km1_le (sq_nonneg A)
        _ = (A ^ 2 * (2 : ℝ) ^ (1 - α)) * B := by ring
    have hC_ge1 : 1 ≤ A ^ 2 * (2 : ℝ) ^ (1 - α) :=
      one_le_mul_of_one_le_of_one_le (by nlinarith) (Real.one_le_rpow one_le_two (by linarith))
    have hC_nonneg : 0 ≤ A ^ 2 * (2 : ℝ) ^ (1 - α) := zero_le_one.trans hC_ge1
    have hrpow_M :
        discreteFracMaximal α a i ^ (q i) ≤
          (A ^ 2 * (2 : ℝ) ^ (1 - α)) ^ varExpSup q * B ^ (q i) := by
      calc
        discreteFracMaximal α a i ^ (q i)
          ≤ ((A ^ 2 * (2 : ℝ) ^ (1 - α)) * B) ^ (q i) :=
            Real.rpow_le_rpow (discreteFracMaximal_nonneg α a i) hM_le hqi_pos.le
        _ = (A ^ 2 * (2 : ℝ) ^ (1 - α)) ^ (q i) * B ^ (q i) :=
            Real.mul_rpow hC_nonneg hB_nonneg
        _ ≤ (A ^ 2 * (2 : ℝ) ^ (1 - α)) ^ varExpSup q * B ^ (q i) :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le hC_ge1 (le_varExpSup hq i))
              (Real.rpow_nonneg hB_nonneg _)
    have hf_eq : f i = ENNReal.ofReal (discreteFracMaximal α a i ^ (q i)) := by
      dsimp only [f]
      rw [← ENNReal.ofReal_toReal (hfin i).ne, ← discreteFracMaximal_def,
        ENNReal.ofReal_rpow_of_nonneg (discreteFracMaximal_nonneg α a i) hqi_pos.le]
    rw [hf_eq]
    calc
      ENNReal.ofReal (discreteFracMaximal α a i ^ (q i))
        ≤ ENNReal.ofReal ((A ^ 2 * (2 : ℝ) ^ (1 - α)) ^ varExpSup q * B ^ (q i)) :=
          ENNReal.ofReal_le_ofReal hrpow_M
      _ = ENNReal.ofReal ((A ^ 2 * (2 : ℝ) ^ (1 - α)) ^ varExpSup q) *
            ENNReal.ofReal B ^ (q i) := by
          rw [ENNReal.ofReal_mul (Real.rpow_nonneg hC_nonneg _),
            ENNReal.ofReal_rpow_of_nonneg hB_nonneg hqi_pos.le]
  calc
    ∑' i : ℤ, discreteFracMaximalENorm α a i ^ (q i)
      = ∑' k : ℤ, ∑ u ∈ czDyadicFinset α a (A ^ (k - 1)),
          ∑ i ∈ czPartitionSet α a A k u, f i := htsum_eq
    _ ≤ ∑' k : ℤ, ∑ u ∈ czDyadicFinset α a (A ^ (k - 1)),
          ∑ i ∈ czPartitionSet α a A k u,
            ENNReal.ofReal ((A ^ 2 * 2 ^ (1 - α)) ^ varExpSup q) *
              ENNReal.ofReal (((discreteDyadicDouble u.1 u.2).card : ℝ) ^ (α - 1) *
                ∑ r ∈ discreteDyadicDouble u.1 u.2, |a r|) ^ (q i) :=
        tsum_le_tsum fun k ↦ Finset.sum_le_sum fun u hu ↦
          Finset.sum_le_sum fun i hi ↦ hpt k u i hu hi
    _ = ENNReal.ofReal ((A ^ 2 * 2 ^ (1 - α)) ^ varExpSup q) *
          ∑' k : ℤ, ∑ u ∈ czDyadicFinset α a (A ^ (k - 1)),
            ∑ i ∈ czPartitionSet α a A k u,
              ENNReal.ofReal (((discreteDyadicDouble u.1 u.2).card : ℝ) ^ (α - 1) *
                ∑ r ∈ discreteDyadicDouble u.1 u.2, |a r|) ^ (q i) := by
        conv_rhs => rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun k ↦ Eq.symm ?_
        conv_lhs => rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        conv_lhs => rw [Finset.mul_sum]

/-! ### 6. Sharpness Counterexamples and Endpoint Witness for `CD_General` and `CD_Template` -/

/-- Counterexample showing that `α * p ≤ 1` cannot be omitted from the discrete fractional
Calderón–Zygmund decomposition: for `α = 1 / 2`, `p = 3` (`α * p = 3 / 2 > 1`), `t = 1`, and
`a n = 10 * (1 + |n|)^{-1/2}`, `a ∈ ℓ^3(ℤ)` yet no collection of disjoint discrete intervals
satisfies both the two-sided fractional average bounds `(1, 2]` and the complement bound
`|a n| ≤ 1`. -/
theorem cd_general_counterexample_alpha_p :
    let a : ℤ → ℝ := fun n ↦ 10 * (1 + |(n : ℝ)|) ^ (-(1 / 2 : ℝ))
    Summable (fun n : ℤ ↦ |a n| ^ (3 : ℝ)) ∧
      ¬ ∃ J : Set (Finset ℤ), J.PairwiseDisjoint id ∧
        (∀ I ∈ J, IsDiscreteInterval I) ∧
        (∀ I ∈ J,
          1 < (I.card : ℝ) ^ (1 / 2 - 1 : ℝ) * ∑ k ∈ I, |a k| ∧
          (I.card : ℝ) ^ (1 / 2 - 1 : ℝ) * ∑ k ∈ I, |a k| ≤ 2) ∧
        (∀ n : ℤ, (∀ I ∈ J, n ∉ I) → |a n| ≤ 1) := by
  intro a
  refine ⟨?_, ?_⟩
  · have hcomp : Summable (fun n : ℤ ↦ (1 + |(n : ℝ)|) ^ (-(3 / 2 : ℝ))) := by
      refine Summable.of_norm_bounded_eventually
        (Real.summable_abs_int_rpow (b := (3 / 2 : ℝ)) (by norm_num)) ?_
      filter_upwards [Filter.eventually_cofinite_ne 0] with n hn
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      exact Real.rpow_le_rpow_of_nonpos (abs_pos.mpr (Int.cast_ne_zero.mpr hn))
        (le_add_of_nonneg_left zero_le_one) (by norm_num)
    have heq : (fun n : ℤ ↦ |a n| ^ (3 : ℝ)) =
        fun n : ℤ ↦ (10 : ℝ) ^ (3 : ℝ) * (1 + |(n : ℝ)|) ^ (-(3 / 2 : ℝ)) := by
      ext n
      have hpos : 0 < 1 + |(n : ℝ)| := by positivity
      rw [abs_of_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hpos.le _))]
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hpos.le _), ← Real.rpow_mul hpos.le]
      norm_num
    rw [heq]
    exact hcomp.mul_left _
  · rintro ⟨J, -, hJ_int, hJ_avg, hJ_compl⟩
    have ha0 : 1 < |a 0| := by
      dsimp only [a]
      simp only [Int.cast_zero, abs_zero, add_zero, Real.one_rpow, mul_one]
      norm_num
    have h0_mem : ∃ I ∈ J, (0 : ℤ) ∈ I := by
      by_contra hnot
      push Not at hnot
      exact absurd (hJ_compl 0 hnot) (not_le_of_gt ha0)
    obtain ⟨I, hI_mem, h0I⟩ := h0_mem
    have hI := hJ_int I hI_mem
    rcases isDiscreteInterval_iff.mp hI with ⟨u, v, huv, rfl⟩
    rw [Finset.mem_Icc] at h0I
    have hcard_eq : ((Finset.Icc u v).card : ℝ) = (v - u + 1 : ℝ) := by
      rw [Int.card_Icc]
      have hcast : (((v + 1 - u).toNat : ℤ) : ℝ) = ((v + 1 - u : ℤ) : ℝ) := by
        rw [Int.toNat_of_nonneg (by omega)]
      push_cast at hcast
      linarith
    have hcard_pos : (0 : ℝ) < ((Finset.Icc u v).card : ℝ) := Nat.cast_pos.mpr hI.card_pos
    have hk_le : ∀ k ∈ Finset.Icc u v, 1 + |(k : ℝ)| ≤ ((Finset.Icc u v).card : ℝ) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hk_abs : |k| ≤ v - u := by rw [abs_le]; constructor <;> omega
      have hk_absR : |(k : ℝ)| ≤ (v - u : ℝ) := by exact_mod_cast hk_abs
      linarith [hcard_eq]
    have ha_lb : ∀ k ∈ Finset.Icc u v,
        10 * ((Finset.Icc u v).card : ℝ) ^ (-(1 / 2 : ℝ)) ≤ |a k| := by
      intro k hk
      have hpos : 0 < 1 + |(k : ℝ)| := by positivity
      rw [abs_of_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hpos.le _))]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hpos (hk_le k hk) (by norm_num)) (by norm_num)
    have hsum_lb :
        ((Finset.Icc u v).card : ℝ) * (10 * ((Finset.Icc u v).card : ℝ) ^ (-(1 / 2 : ℝ))) ≤
          ∑ k ∈ Finset.Icc u v, |a k| := by
      calc
        ((Finset.Icc u v).card : ℝ) * (10 * ((Finset.Icc u v).card : ℝ) ^ (-(1 / 2 : ℝ)))
          = ∑ _k ∈ Finset.Icc u v, 10 * ((Finset.Icc u v).card : ℝ) ^ (-(1 / 2 : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.Icc u v, |a k| := Finset.sum_le_sum ha_lb
    have hpow_mul :
        ((Finset.Icc u v).card : ℝ) ^ (-(1 / 2 : ℝ)) *
            (((Finset.Icc u v).card : ℝ) *
              (10 * ((Finset.Icc u v).card : ℝ) ^ (-(1 / 2 : ℝ)))) = 10 := by
      calc
        ((Finset.Icc u v).card : ℝ) ^ (-(1 / 2 : ℝ)) *
            (((Finset.Icc u v).card : ℝ) *
              (10 * ((Finset.Icc u v).card : ℝ) ^ (-(1 / 2 : ℝ))))
          = 10 * (((Finset.Icc u v).card : ℝ) *
              (((Finset.Icc u v).card : ℝ) ^ (-(1 / 2 : ℝ)) *
                ((Finset.Icc u v).card : ℝ) ^ (-(1 / 2 : ℝ)))) := by ring
        _ = 10 * (((Finset.Icc u v).card : ℝ) * ((Finset.Icc u v).card : ℝ) ^ (-1 : ℝ)) := by
            rw [← Real.rpow_add hcard_pos]; norm_num
        _ = 10 := by rw [Real.rpow_neg_one, mul_inv_cancel₀ hcard_pos.ne', mul_one]
    have havg_lb :
        10 ≤ ((Finset.Icc u v).card : ℝ) ^ (1 / 2 - 1 : ℝ) * ∑ k ∈ Finset.Icc u v, |a k| := by
      rw [show (1 / 2 - 1 : ℝ) = -(1 / 2 : ℝ) by norm_num]
      exact hpow_mul.symm.trans_le
        (mul_le_mul_of_nonneg_left hsum_lb (Real.rpow_nonneg hcard_pos.le _))
    linarith [(hJ_avg (Finset.Icc u v) hI_mem).2]

/-- Critical endpoint witness (`α * p = 1`) for `calderon_zygmund_seq`: for `α = 1 / 2`, `p = 2`,
`a n = (1 + |n|)⁻¹`, and `t = 1 / 2`, `a ∈ ℓ^2(ℤ)` and the Calderón–Zygmund decomposition
`czDyadicFinset (1 / 2) a (1 / 2)` is nonempty and satisfies all conclusions of
`calderon_zygmund_seq`. -/
theorem calderon_zygmund_seq_endpoint_half_two :
    let a : ℤ → ℝ := fun n ↦ (1 + |(n : ℝ)|)⁻¹
    Summable (fun n : ℤ ↦ |a n| ^ (2 : ℝ)) ∧
      (czDyadicFinset (1 / 2) a (1 / 2)).Nonempty ∧
      ((czDyadicFinset (1 / 2) a (1 / 2) : Set (ℕ × ℤ)).PairwiseDisjoint
          (fun u ↦ discreteDyadicInterval u.1 u.2) ∧
        (∀ u ∈ czDyadicFinset (1 / 2) a (1 / 2),
          (1 / 2 : ℝ) < ((discreteDyadicInterval u.1 u.2).card : ℝ) ^ (1 / 2 - 1 : ℝ) *
              ∑ k ∈ discreteDyadicInterval u.1 u.2, |a k| ∧
            ((discreteDyadicInterval u.1 u.2).card : ℝ) ^ (1 / 2 - 1 : ℝ) *
              ∑ k ∈ discreteDyadicInterval u.1 u.2, |a k| ≤ 2 ^ (1 - (1 / 2 : ℝ)) * (1 / 2) ∧
            ((discreteDyadicInterval u.1 u.2).card : ℝ) ^ (1 / 2 - 1 : ℝ) *
              ∑ k ∈ discreteDyadicInterval u.1 u.2, |a k| ≤ 2 * (1 / 2)) ∧
        (∀ n : ℤ,
          (∀ u ∈ czDyadicFinset (1 / 2) a (1 / 2), n ∉ discreteDyadicInterval u.1 u.2) →
          |a n| ≤ 1 / 2) ∧
        (∀ t₁ t₂ : ℝ, 0 < t₂ → t₂ < t₁ → ∀ u ∈ czDyadicFinset (1 / 2) a t₁,
          ∃ v ∈ czDyadicFinset (1 / 2) a t₂,
            discreteDyadicInterval u.1 u.2 ⊆ discreteDyadicInterval v.1 v.2)) := by
  intro a
  have ha_sum : Summable (fun n : ℤ ↦ |a n| ^ (2 : ℝ)) := by
    refine Summable.of_norm_bounded_eventually
      (Real.summable_abs_int_rpow (b := (2 : ℝ)) one_lt_two) ?_
    filter_upwards [Filter.eventually_cofinite_ne 0] with n hn
    have hpos : 0 < 1 + |(n : ℝ)| := by positivity
    have hnpos : 0 < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      abs_of_pos (inv_pos.mpr hpos), Real.inv_rpow hpos.le, Real.rpow_neg hnpos.le,
      inv_le_inv₀ (Real.rpow_pos_of_pos hpos _) (Real.rpow_pos_of_pos hnpos _)]
    exact Real.rpow_le_rpow hnpos.le (by linarith) zero_le_two
  have hcz := calderon_zygmund_seq (α := 1 / 2) (p := 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ha_sum (by norm_num : (0 : ℝ) < 1 / 2)
  have h0_avg : (1 / 2 : ℝ) < ((discreteDyadicInterval 0 0).card : ℝ) ^ (1 / 2 - 1 : ℝ) *
      ∑ k ∈ discreteDyadicInterval 0 0, |a k| := by
    simp [a, discreteDyadicInterval_zero]
    norm_num
  obtain ⟨u, hu, -, -⟩ := exists_isCZDyadicPair_superset (α := 1 / 2) (p := 2)
    (by norm_num) (by norm_num) (by norm_num) ha_sum (by norm_num : (0 : ℝ) < 1 / 2) h0_avg
  exact ⟨ha_sum, ⟨u, hu⟩, hcz⟩

/-- Counterexample showing that `0 < t < 1 / 9` fails the Calderón–Zygmund template level-set
covering step: for `α = 0`, `t = 1 / 18`, `A = 9 * t = 1 / 2`, `a = Pi.single 0 1`, and
`q ≡ 2`, every doubled stopping-time interval `2 I_u` at height `A ^ (k - 1)` satisfies
`M a(i) > A ^ k` everywhere, so every shell intersection `2 I_u ∩ {A ^ (k + 1) < M a ≤ A ^ k}` is
empty while `∑' i, M a(i) ^ (q i) ≥ 1`. -/
theorem cd_template_counterexample_small_t :
    let t : ℝ := 1 / 18
    let A : ℝ := 9 * t
    let a : ℤ → ℝ := Pi.single 0 1
    let q : ℤ → ℝ := fun _ ↦ 2
    Summable (fun k : ℤ ↦ |a k| ^ (2 : ℝ)) ∧ IsBoundedExponent q ∧
      (∀ k : ℤ, ∀ u ∈ czDyadicFinset 0 a (A ^ (k - 1)),
        ∀ i ∈ discreteDyadicDouble u.1 u.2,
          ¬ (A ^ (k + 1) < discreteHLMaximal a i ∧ discreteHLMaximal a i ≤ A ^ k)) ∧
      1 ≤ ∑' i : ℤ, discreteHLMaximalENorm a i ^ (q i) := by
  intro t A a q
  have hA_eq : A = 1 / 2 := by dsimp only [A, t]; norm_num
  have hA_pos : 0 < A := by rw [hA_eq]; norm_num
  have ha_sum : Summable (fun k : ℤ ↦ |a k| ^ (2 : ℝ)) := by
    refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    have hk0 : k ≠ 0 := by simpa using hk
    dsimp only [a]
    simp [hk0]
  refine ⟨ha_sum, isBoundedExponent_const (by norm_num), ?_, ?_⟩
  · intro k u hu i hi
    have hu_pair :=
      (mem_czDyadicFinset_iff_of_summable (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (0 : ℝ) * 2 ≤ 1) ha_sum (zpow_pos hA_pos (k - 1))).mp hu
    have hgt := (isCZDyadicPair_iff.mp hu_pair).1
    have hAk_eq : A ^ k = (1 / 2 : ℝ) * A ^ (k - 1) := by
      calc
        A ^ k = A ^ (1 + (k - 1)) := by congr 1; ring
        _ = A * A ^ (k - 1) := by rw [zpow_add₀ hA_pos.ne', zpow_one]
        _ = (1 / 2 : ℝ) * A ^ (k - 1) := by rw [hA_eq]
    have havg_ge := dyadicDouble_frac_avg_ge 0 a u
    rw [sub_zero, Real.rpow_one] at havg_ge
    have hdouble_gt :
        A ^ k < ((discreteDyadicDouble u.1 u.2).card : ℝ) ^ (0 - 1 : ℝ) *
          ∑ r ∈ discreteDyadicDouble u.1 u.2, |a r| := by
      calc
        A ^ k = (1 / 2 : ℝ) * A ^ (k - 1) := hAk_eq
        _ < (1 / 2 : ℝ) * (((discreteDyadicInterval u.1 u.2).card : ℝ) ^ (0 - 1 : ℝ) *
              ∑ r ∈ discreteDyadicInterval u.1 u.2, |a r|) :=
            mul_lt_mul_of_pos_left hgt (by norm_num)
        _ ≤ (1 / 2 : ℝ) * (2 * (((discreteDyadicDouble u.1 u.2).card : ℝ) ^ (0 - 1 : ℝ) *
              ∑ r ∈ discreteDyadicDouble u.1 u.2, |a r|)) :=
            mul_le_mul_of_nonneg_left havg_ge (by norm_num)
        _ = ((discreteDyadicDouble u.1 u.2).card : ℝ) ^ (0 - 1 : ℝ) *
              ∑ r ∈ discreteDyadicDouble u.1 u.2, |a r| := by ring
    have hfin : discreteHLMaximalENorm a i < ⊤ := by
      rw [discreteHLMaximalENorm_def]
      exact discreteFracMaximalENorm_lt_top_of_summable_rpow (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (0 : ℝ) * 2 ≤ 1) ha_sum i
    have hle_M :
        ((discreteDyadicDouble u.1 u.2).card : ℝ) ^ (0 - 1 : ℝ) *
            ∑ r ∈ discreteDyadicDouble u.1 u.2, |a r| ≤
          discreteHLMaximal a i := by
      rw [discreteHLMaximal_def]
      rw [discreteHLMaximalENorm_def] at hfin
      exact mul_sum_abs_le_discreteFracMaximal hfin
        (isDiscreteInterval_discreteDyadicDouble u.1 u.2) hi
    rintro ⟨-, hM_le⟩
    linarith
  · have h0 : (1 : ℝ≥0∞) ≤ discreteHLMaximalENorm a 0 ^ (q 0) := by
      have ha0 : (1 : ℝ≥0∞) ≤ discreteHLMaximalENorm a 0 := by
        simpa [a] using ofReal_abs_le_discreteHLMaximalENorm a 0
      calc
        (1 : ℝ≥0∞) = (1 : ℝ≥0∞) ^ (q 0) := by dsimp only [q]; norm_num
        _ ≤ discreteHLMaximalENorm a 0 ^ (q 0) :=
          ENNReal.rpow_le_rpow ha0 (by dsimp only [q]; norm_num)
    exact h0.trans (le_tsum (fun i ↦ discreteHLMaximalENorm a i ^ (q i)) 0)

end Papers.arxiv_2204_04331
