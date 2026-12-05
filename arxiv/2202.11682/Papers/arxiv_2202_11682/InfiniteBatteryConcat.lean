module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Omur Ozel, Aylin Yener, Sennur Ulukus,
"State Amplification and Masking While Timely Updating", arXiv:2202.11682 (v1),
https://arxiv.org/abs/2202.11682. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2202_11682.InfiniteBatteryCoding

/-!
# Sub-Block Concatenation, Causal Energy Feasibility, and AoI Bounds

Definition and algebraic properties of `concatBlocks`, prefix energy-feasibility transfer
(`concatBlocks_energy_feasible`), and peak/average AoI bounds (`blockAoI_concatBlocks_le`) for
concatenating `B` sub-blocks in the state-amplification construction. All theorems are proved under
standard Lean axioms only.
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2202_11682

section BlockConcatenation

/-- Concatenate `B` sub-blocks `sub : Fin B → Fin m → Bool` into a length-`N` binary block
(`B * m ≤ N`), padding the trailing `N - B * m` slots with `false`. -/
def concatBlocks {B m N : ℕ} (sub : Fin B → Fin m → Bool) : Fin N → Bool :=
  fun t ↦
    if h : t.1 < B * m then
      have hm : 0 < m := by
        by_contra h0; push Not at h0; have : m = 0 := by omega
        rw [this, mul_zero] at h; omega
      sub ⟨t.1 / m, (Nat.div_lt_iff_lt_mul hm).mpr h⟩ ⟨t.1 % m, Nat.mod_lt t.1 hm⟩
    else
      false

/-- Pointwise evaluation of `concatBlocks`. -/
lemma concatBlocks_apply {B m N : ℕ} (sub : Fin B → Fin m → Bool) (t : Fin N) :
    concatBlocks (N := N) sub t =
      if h : t.1 < B * m then
        have hm : 0 < m := by
          by_contra h0; push Not at h0; have : m = 0 := by omega
          rw [this, mul_zero] at h; omega
        sub ⟨t.1 / m, (Nat.div_lt_iff_lt_mul hm).mpr h⟩ ⟨t.1 % m, Nat.mod_lt t.1 hm⟩
      else false := by rfl

/-- Evaluating `concatBlocks` at sub-block `b` and offset `j` recovers `sub b j`. -/
lemma concatBlocks_sub {B m N : ℕ} (hm : 0 < m) (hBm : B * m ≤ N)
    (sub : Fin B → Fin m → Bool) (b : Fin B) (j : Fin m) :
    concatBlocks (N := N) sub ⟨b.1 * m + j.1, by
      have h1 : (b.1 + 1) * m ≤ B * m := Nat.mul_le_mul_right m b.2
      have h2 : (b.1 + 1) * m = b.1 * m + m := by ring
      have := j.2; omega⟩ = sub b j := by
  have hlt : b.1 * m + j.1 < B * m := by
    have h1 : (b.1 + 1) * m ≤ B * m := Nat.mul_le_mul_right m b.2
    have h2 : (b.1 + 1) * m = b.1 * m + m := by ring
    have := j.2; omega
  unfold concatBlocks; dsimp only
  simp only [hlt, ↓reduceDIte]
  have hdiv : (b.1 * m + j.1) / m = b.1 := by
    rw [mul_comm b.1 m, Nat.mul_add_div hm, Nat.div_eq_of_lt j.2, add_zero]
  have hmod : (b.1 * m + j.1) % m = j.1 := by
    rw [mul_comm b.1 m, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
  congr 1 <;> exact Fin.ext (by assumption)

/-- If every sub-block `b < B` is prefix-energy-feasible for the corresponding slice of `e`, then
`concatBlocks sub` is prefix-energy-feasible for `e` across all `t : Fin N`. -/
lemma concatBlocks_energy_feasible {B m N : ℕ} (hm : 0 < m) (hBm : B * m ≤ N)
    (sub : Fin B → Fin m → Bool) (e : Fin N → Bool)
    (hfeas : ∀ b : Fin B, ∀ j : Fin m,
      (∑ i : Fin m with i.1 ≤ j.1, if sub b i then 1 else 0) ≤
        ∑ i : Fin m with i.1 ≤ j.1,
          if e ⟨b.1 * m + i.1, by
            have h1 : (b.1 + 1) * m ≤ B * m := Nat.mul_le_mul_right m b.2
            have h2 : (b.1 + 1) * m = b.1 * m + m := by ring
            have := i.2; omega⟩ then 1 else 0) :
    ∀ t : Fin N,
      (∑ i : Fin N with i.1 ≤ t.1, if concatBlocks sub i then 1 else 0) ≤
        ∑ i : Fin N with i.1 ≤ t.1, if e i then 1 else 0 := by
  -- Full-sub-block feasibility for each `b : Fin B`.
  have hfull : ∀ b : Fin B,
      (∑ i : Fin N with b.1 * m ≤ i.1 ∧ i.1 < (b.1 + 1) * m, if concatBlocks sub i then 1 else 0) ≤
        ∑ i : Fin N with b.1 * m ≤ i.1 ∧ i.1 < (b.1 + 1) * m, if e i then 1 else 0 := by
    intro b
    have h1 : (b.1 + 1) * m ≤ B * m := Nat.mul_le_mul_right m b.2
    have h2 : (b.1 + 1) * m = b.1 * m + m := by ring
    have hL : (∑ i : Fin N with b.1 * m ≤ i.1 ∧ i.1 < (b.1 + 1) * m,
          if concatBlocks sub i then 1 else 0) =
        ∑ i : Fin m with i.1 ≤ m - 1, if sub b i then 1 else 0 := by
      symm
      refine Finset.sum_bij (fun i _ ↦ ⟨b.1 * m + i.1, by have := i.2; omega⟩) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega,
          by dsimp only; have := i.2; omega⟩
      · intro i₁ _ i₂ _ h; have hval : b.1 * m + i₁.1 = b.1 * m + i₂.1 := congrArg Fin.val h
        exact Fin.ext (by omega)
      · intro i hi; rcases (Finset.mem_filter.mp hi).2 with ⟨hlo, hhi⟩
        refine ⟨⟨i.1 -
          b.1 * m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
          Fin.ext (by dsimp only; omega)⟩
      · intro i _; rw [concatBlocks_sub hm hBm sub b i]
    have hR : (∑ i : Fin N with b.1 * m ≤ i.1 ∧ i.1 < (b.1 + 1) * m, if e i then 1 else 0) =
        ∑ i : Fin m with i.1 ≤ m - 1,
          if e ⟨b.1 * m + i.1, by have := i.2; omega⟩ then 1 else 0 := by
      symm
      refine Finset.sum_bij (fun i _ ↦ ⟨b.1 * m + i.1, by have := i.2; omega⟩) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega,
          by dsimp only; have := i.2; omega⟩
      · intro i₁ _ i₂ _ h; have hval : b.1 * m + i₁.1 = b.1 * m + i₂.1 := congrArg Fin.val h
        exact Fin.ext (by omega)
      · intro i hi; rcases (Finset.mem_filter.mp hi).2 with ⟨hlo, hhi⟩
        refine ⟨⟨i.1 -
          b.1 * m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
          Fin.ext (by dsimp only; omega)⟩
      · intro _ _; rfl
    rw [hL, hR]; exact hfeas b ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
  intro t
  by_cases ht : t.1 < B * m
  · let b0 : ℕ := t.1 / m
    have hb0 : b0 < B := (Nat.div_lt_iff_lt_mul hm).mpr ht
    let j0 : ℕ := t.1 % m
    have hj0 : j0 < m := Nat.mod_lt t.1 hm
    have hdiv_eq : b0 * m + j0 = t.1 := by
      have := Nat.div_add_mod t.1 m; rw [mul_comm] at this; exact this
    have hsplit : ∀ f : Fin N → ℕ,
        (∑ i : Fin N with i.1 ≤ t.1, f i) =
        (∑ b ∈ Finset.range b0, ∑ i : Fin N with b * m ≤ i.1 ∧ i.1 < (b + 1) * m, f i) +
        (∑ i : Fin N with b0 * m ≤ i.1 ∧ i.1 ≤ t.1, f i) := fun f ↦ by
      rw [← Finset.sum_biUnion]
      · have hu : ((Finset.range b0).biUnion fun b ↦
            Finset.univ.filter fun i : Fin N ↦ b * m ≤ i.1 ∧ i.1 < (b + 1) * m) ∪
            (Finset.univ.filter fun i : Fin N ↦ b0 * m ≤ i.1 ∧ i.1 ≤ t.1) =
            Finset.univ.filter fun i : Fin N ↦ i.1 ≤ t.1 := by
          ext i; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range,
            Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (⟨b, hb, _, hi2⟩ | ⟨_, hi2⟩)
            · have : (b + 1) * m ≤ b0 * m := Nat.mul_le_mul_right m hb; omega
            · exact hi2
          · intro hit
            by_cases hlt : i.1 < b0 * m
            · left
              refine ⟨i.1 / m, (Nat.div_lt_iff_lt_mul hm).mpr hlt, ?_, ?_⟩
              · exact Nat.div_mul_le_self i.1 m
              · have := Nat.div_add_mod i.1 m; have := Nat.mod_lt i.1 hm
                have hmul : (i.1 / m + 1) * m = m * (i.1 / m) + m := by ring
                omega
            · right; exact ⟨by omega, hit⟩
        have hdisj : Disjoint ((Finset.range b0).biUnion fun b ↦
              Finset.univ.filter fun i : Fin N ↦ b * m ≤ i.1 ∧ i.1 < (b + 1) * m)
            (Finset.univ.filter fun i : Fin N ↦ b0 * m ≤ i.1 ∧ i.1 ≤ t.1) := by
          rw [Finset.disjoint_left]; intro i h1 h2
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter] at h1 h2
          rcases h1 with ⟨b, hb, _, hi2⟩
          have : (b + 1) * m ≤ b0 * m := Nat.mul_le_mul_right m hb; omega
        rw [← Finset.sum_union hdisj, hu]
      · intro b₁ _ b₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]; intro i h1 h2
        simp only [Finset.mem_filter] at h1 h2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (b₁ + 1) * m ≤ b₂ * m := Nat.mul_le_mul_right m hlt; omega
        · have : (b₂ + 1) * m ≤ b₁ * m := Nat.mul_le_mul_right m hgt; omega
    rw [hsplit, hsplit]
    refine add_le_add (Finset.sum_le_sum fun b hb ↦
      hfull ⟨b, (Finset.mem_range.mp hb).trans hb0⟩) ?_
    have h1 : (b0 + 1) * m ≤ B * m := Nat.mul_le_mul_right m hb0
    have h2 : (b0 + 1) * m = b0 * m + m := by ring
    have hL : (∑ i : Fin N with b0 * m ≤ i.1 ∧ i.1 ≤ t.1, if concatBlocks sub i then 1 else 0) =
        ∑ i : Fin m with i.1 ≤ j0, if sub ⟨b0, hb0⟩ i then 1 else 0 := by
      symm
      refine Finset.sum_bij (fun i _ ↦ ⟨b0 * m + i.1, by have := i.2; omega⟩) ?_ ?_ ?_ ?_
      · intro i hi; have := (Finset.mem_filter.mp hi).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩
      · intro i₁ _ i₂ _ h; have hval : b0 * m + i₁.1 = b0 * m + i₂.1 := congrArg Fin.val h
        exact Fin.ext (by omega)
      · intro i hi; rcases (Finset.mem_filter.mp hi).2 with ⟨hlo, hhi⟩
        refine ⟨⟨i.1 -
          b0 * m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
          Fin.ext (by dsimp only; omega)⟩
      · intro i _; rw [concatBlocks_sub hm hBm sub ⟨b0, hb0⟩ i]
    have hR : (∑ i : Fin N with b0 * m ≤ i.1 ∧ i.1 ≤ t.1, if e i then 1 else 0) =
        ∑ i : Fin m with i.1 ≤ j0,
          if e ⟨b0 * m + i.1, by have := i.2; omega⟩ then 1 else 0 := by
      symm
      refine Finset.sum_bij (fun i _ ↦ ⟨b0 * m + i.1, by have := i.2; omega⟩) ?_ ?_ ?_ ?_
      · intro i hi; have := (Finset.mem_filter.mp hi).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩
      · intro i₁ _ i₂ _ h; have hval : b0 * m + i₁.1 = b0 * m + i₂.1 := congrArg Fin.val h
        exact Fin.ext (by omega)
      · intro i hi; rcases (Finset.mem_filter.mp hi).2 with ⟨hlo, hhi⟩
        refine ⟨⟨i.1 -
          b0 * m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
          Fin.ext (by dsimp only; omega)⟩
      · intro _ _; rfl
    rw [hL, hR]; exact hfeas ⟨b0, hb0⟩ ⟨j0, hj0⟩
  · -- Tail `B * m ≤ t.1`: `concatBlocks sub` is `false` on `[B * m, t.1]`.
    have hzero : (∑ i : Fin N with i.1 ≤ t.1, if concatBlocks sub i then 1 else 0) =
        ∑ i : Fin N with i.1 < B * m, if concatBlocks sub i then 1 else 0 := by
      have hsub : (Finset.univ.filter fun i : Fin N ↦ i.1 < B * m) ⊆
          Finset.univ.filter fun i : Fin N ↦ i.1 ≤ t.1 := fun i hi ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hi).2; omega⟩
      symm
      refine Finset.sum_subset hsub fun i hi hni ↦ ?_
      have hge : ¬(i.1 < B * m) := fun h ↦ hni (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp [concatBlocks, hge]
    have hpart : ∀ f : Fin N → ℕ,
        (∑ i : Fin N with i.1 < B * m, f i) =
        ∑ b ∈ Finset.range B, ∑ i : Fin N with b * m ≤ i.1 ∧ i.1 < (b + 1) * m, f i := fun f ↦ by
      rw [← Finset.sum_biUnion]
      · congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_biUnion, Finset.mem_range]
        constructor
        · intro hlt
          refine ⟨i.1 / m, (Nat.div_lt_iff_lt_mul hm).mpr hlt, Nat.div_mul_le_self i.1 m, ?_⟩
          have := Nat.div_add_mod i.1 m; have := Nat.mod_lt i.1 hm
          have hmul : (i.1 / m + 1) * m = m * (i.1 / m) + m := by ring
          omega
        · rintro ⟨b, hb, _, hi2⟩
          have : (b + 1) * m ≤ B * m := Nat.mul_le_mul_right m hb; omega
      · intro b₁ _ b₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]; intro i h1 h2
        simp only [Finset.mem_filter] at h1 h2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (b₁ + 1) * m ≤ b₂ * m := Nat.mul_le_mul_right m hlt; omega
        · have : (b₂ + 1) * m ≤ b₁ * m := Nat.mul_le_mul_right m hgt; omega
    have he_mono : (∑ i : Fin N with i.1 < B * m, if e i then 1 else 0) ≤
        ∑ i : Fin N with i.1 ≤ t.1, if e i then 1 else 0 :=
      Finset.sum_le_sum_of_subset fun i hi ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hi).2; omega⟩
    rw [hzero, hpart]
    calc ∑ b ∈ Finset.range B,
          (∑ i : Fin N with b * m ≤ i.1 ∧ i.1 < (b + 1) * m, if concatBlocks sub i then 1 else 0)
        ≤ ∑ b ∈ Finset.range B,
            (∑ i : Fin N with b * m ≤ i.1 ∧ i.1 < (b + 1) * m, if e i then 1 else 0) :=
          Finset.sum_le_sum fun b hb ↦ hfull ⟨b, Finset.mem_range.mp hb⟩
      _ = ∑ i : Fin N with i.1 < B * m, if e i then 1 else 0 := (hpart _).symm
      _ ≤ _ := he_mono

/-- Peak and average AoI bounds for `concatBlocks sub` when every sub-block `sub b` ends with
`true` at slot `m - 1`. -/
lemma blockAoI_concatBlocks_le {B m N : ℕ} (hB : 0 < B) (hm : 0 < m)
    (hBm : B * m ≤ N) {sub : Fin B → Fin m → Bool}
    (hlast : ∀ b : Fin B, sub b ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ = true)
    {P_bd A_bd : ℝ} (hP : ∀ b : Fin B, blockPeakAoI (sub b) ≤ P_bd)
    (hA : ∀ b : Fin B, blockAvgAoI (sub b) ≤ A_bd) :
    blockPeakAoI (concatBlocks (N := N) sub) ≤ P_bd * ((N : ℝ) / ((B * m : ℕ) : ℝ)) ∧
    blockAvgAoI (concatBlocks (N := N) sub) ≤
      A_bd + ((N - B * m : ℕ) : ℝ) ^ 2 / (N : ℝ) + 1 / 2 * ((N - B * m : ℕ) : ℝ) / (N : ℝ) := by
  have hNpos : 0 < N := lt_of_lt_of_le (Nat.mul_pos hB hm) hBm
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have hmp : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hBmp : (0 : ℝ) < ((B * m : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hB hm
  let x := concatBlocks (N := N) sub
  -- First prove `blockUpdateCount x ≥ ∑ b, blockUpdateCount (sub b)`.
  have hcnt : ∑ b : Fin B, blockUpdateCount (sub b) ≤ blockUpdateCount x := by
    have hsub_cnt : ∀ b : Fin B, blockUpdateCount (sub b) =
        ∑ i : Fin m, if sub b i then 1 else 0 := fun b ↦
      blockUpdateCount_eq_sum_of_last_true hm (hlast b)
    simp_rw [hsub_cnt]
    have h1 : (∑ b : Fin B, ∑ i : Fin m, if sub b i then 1 else 0) =
        ∑ i : Fin N with i.1 < B * m, if x i then 1 else 0 := by
      have hpart : (∑ i : Fin N with i.1 < B * m, if x i then 1 else 0) =
          ∑ b : Fin B, ∑ i : Fin N with b.1 * m ≤ i.1 ∧
            i.1 < (b.1 + 1) * m, if x i then 1 else 0 := by
        rw [← Finset.sum_biUnion]
        · congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_biUnion]
          constructor
          · intro hlt
            refine ⟨⟨i.1 / m, (Nat.div_lt_iff_lt_mul hm).mpr hlt⟩, Nat.div_mul_le_self i.1 m, ?_⟩
            have := Nat.div_add_mod i.1 m; have := Nat.mod_lt i.1 hm
            have hmul : (i.1 / m + 1) * m = m * (i.1 / m) + m := by ring
            dsimp only; omega
          · rintro ⟨b, _, hi2⟩
            have : (b.1 + 1) * m ≤ B * m := Nat.mul_le_mul_right m b.2; omega
        · intro b₁ _ b₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]; intro i h1 h2
          simp only [Finset.mem_filter] at h1 h2
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · have : (b₁.1 + 1) * m ≤ b₂.1 * m := Nat.mul_le_mul_right m hlt; omega
          · have : (b₂.1 + 1) * m ≤ b₁.1 * m := Nat.mul_le_mul_right m hgt; omega
      rw [hpart]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have h1 : (b.1 + 1) * m ≤ B * m := Nat.mul_le_mul_right m b.2
      have h2 : (b.1 + 1) * m = b.1 * m + m := by ring
      refine Finset.sum_bij (fun i _ ↦ ⟨b.1 * m + i.1, by have := i.2; omega⟩) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega,
          by dsimp only; have := i.2; omega⟩
      · intro i₁ _ i₂ _ h; have hval : b.1 * m + i₁.1 = b.1 * m + i₂.1 := congrArg Fin.val h
        exact Fin.ext (by omega)
      · intro i hi; rcases (Finset.mem_filter.mp hi).2 with ⟨hlo, hhi⟩
        exact ⟨⟨i.1 - b.1 * m, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
      · intro i _; simp only [x, concatBlocks_sub hm hBm sub b i]
    rw [h1, blockUpdateCount_def]
    by_cases heq : B * m = N
    · -- `x ⟨N - 1, _⟩ = true`, so `blockUpdateCount x = ∑ i : Fin N, if x i then 1 else 0`.
      have hlastN : x ⟨N - 1, Nat.sub_lt hNpos Nat.one_pos⟩ = true := by
        have hidx : (⟨N - 1, Nat.sub_lt hNpos Nat.one_pos⟩ : Fin N) =
            ⟨(B - 1) * m + (m - 1), by
              have : (B - 1) * m + m = B * m := by
                have := Nat.sub_add_cancel hB; calc (B - 1) * m + m = (B - 1 + 1) * m := by ring
                  _ = B * m := by rw [this]
              omega⟩ := Fin.ext (by
                have : (B - 1) * m + m = B * m := by
                  have := Nat.sub_add_cancel hB; calc (B - 1) * m + m = (B - 1 + 1) * m := by ring
                    _ = B * m := by rw [this]
                dsimp only; omega)
        rw [hidx]; simpa [x] using (concatBlocks_sub hm hBm sub ⟨B - 1, Nat.sub_lt hB Nat.one_pos⟩
          ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).trans (hlast ⟨B - 1, Nat.sub_lt hB Nat.one_pos⟩)
      rw [← blockUpdateCount_def, blockUpdateCount_eq_sum_of_last_true hNpos hlastN]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    · -- `B * m ≤ N - 1`, so all `i < B * m` already lie in `Finset.range (N - 1)`.
      have hle : (∑ i : Fin N with i.1 < B * m, if x i then 1 else 0) ≤
          ∑ t ∈ Finset.range (N - 1), extBoolBlock x t := by
        have hrew : (∑ i : Fin N with i.1 < B * m, if x i then 1 else 0) =
            ∑ t ∈ Finset.range (B * m), extBoolBlock x t := by
          refine Finset.sum_bij (fun i _ ↦ i.1) ?_ ?_ ?_ ?_
          · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
          · intro _ _ _ _ h; exact Fin.ext h
          · intro k hk; exact ⟨⟨k, (Finset.mem_range.mp hk).trans_le hBm⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩
          · intro i _; simp [extBoolBlock_apply, i.2]
        rw [hrew]
        exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      omega
  -- Peak AoI bound.
  have hpeak_bd : blockPeakAoI x ≤ P_bd * ((N : ℝ) / ((B * m : ℕ) : ℝ)) := by
    have hPpos : 0 < P_bd := by
      have h0 := hP ⟨0, hB⟩
      have hpos : 0 < blockPeakAoI (sub ⟨0, hB⟩) := by
        rw [blockPeakAoI_def]; exact div_pos hmp (by exact_mod_cast one_le_blockUpdateCount _)
      linarith
    have hcnt_lb : ((B * m : ℕ) : ℝ) / P_bd ≤ (blockUpdateCount x : ℝ) := by
      have hsum_lb : ((B * m : ℕ) : ℝ) / P_bd ≤ ∑ b : Fin B, (blockUpdateCount (sub b) : ℝ) := by
        have hterm : ∀ b : Fin B, (m : ℝ) / P_bd ≤ (blockUpdateCount (sub b) : ℝ) := fun b ↦ by
          have hb := hP b; rw [blockPeakAoI_def] at hb
          have hcp : (0 : ℝ) < blockUpdateCount (sub b) := by
            exact_mod_cast one_le_blockUpdateCount (sub b)
          rw [div_le_iff₀ hPpos]
          have h1 := (div_le_iff₀ hcp).mp hb
          linarith
        calc ((B * m : ℕ) : ℝ) / P_bd = (B : ℝ) * ((m : ℝ) / P_bd) := by push_cast; ring
          _ = ∑ _b : Fin B, ((m : ℝ) / P_bd) := by simp [Finset.sum_const]
          _ ≤ ∑ b : Fin B, (blockUpdateCount (sub b) : ℝ) := Finset.sum_le_sum fun b _ ↦ hterm b
      have hcnt_r : ∑ b : Fin B, (blockUpdateCount (sub b) : ℝ) ≤ (blockUpdateCount x : ℝ) := by
        rw [← Nat.cast_sum]; exact_mod_cast hcnt
      exact hsum_lb.trans hcnt_r
    rw [blockPeakAoI_def]
    have hden_pos : 0 < ((B * m : ℕ) : ℝ) / P_bd := div_pos hBmp hPpos
    have hdiv := div_le_div_of_nonneg_left hNp.le hden_pos hcnt_lb
    calc (N : ℝ) / (blockUpdateCount x : ℝ) ≤ (N : ℝ) / (((B * m : ℕ) : ℝ) / P_bd) := hdiv
      _ = P_bd * ((N : ℝ) / ((B * m : ℕ) : ℝ)) := by field_simp [hBmp.ne', hPpos.ne']
  -- Average AoI bound: `blockPrevAge x` matches `blockPrevAge (sub b)` inside each sub-block `b`!
  have hprev_sub : ∀ (b : Fin B) (j : Fin m),
      blockPrevAge x ⟨b.1 * m + j.1, by
        have h1 : (b.1 + 1) * m ≤ B * m := Nat.mul_le_mul_right m b.2
        have h2 : (b.1 + 1) * m = b.1 * m + m := by ring
        have := j.2; omega⟩ = blockPrevAge (sub b) j := by
    intro b j
    rcases j with ⟨j, hjm⟩
    induction j with
    | zero =>
      rw [blockPrevAge_zero]
      rcases Nat.eq_zero_or_pos b.1 with hb0 | hbpos
      · have h0 : (⟨b.1 * m + 0, by
          have h1 : (b.1 + 1) * m ≤ B * m := Nat.mul_le_mul_right m b.2
          have h2 : (b.1 + 1) * m = b.1 * m + m := by ring
          omega⟩ : Fin N) = ⟨0, hNpos⟩ :=
          Fin.ext (by dsimp only; rw [hb0]; simp)
        rw [h0, blockPrevAge_zero]
      · have hprev_pos : 0 < b.1 * m := Nat.mul_pos hbpos hm
        have hlt1 : (b.1 * m - 1) + 1 < N := by
          have h1 : (b.1 + 1) * m ≤ B * m := Nat.mul_le_mul_right m b.2
          have h2 : (b.1 + 1) * m = b.1 * m + m := by ring
          omega
        have heq : (⟨b.1 * m + 0, by
            have h1 : (b.1 + 1) * m ≤ B * m := Nat.mul_le_mul_right m b.2
            have h2 : (b.1 + 1) * m = b.1 * m + m := by ring
            omega⟩ : Fin N) =
            ⟨(b.1 * m - 1) + 1, hlt1⟩ := Fin.ext (by dsimp only; omega)
        rw [heq, blockPrevAge_succ]
        have hlast_prev : x ⟨b.1 * m - 1, Nat.lt_of_succ_lt hlt1⟩ = true := by
          have hbm : (b.1 - 1) * m + (m - 1) = b.1 * m - 1 := by
            have : (b.1 - 1) * m + m = b.1 * m := by
              have := Nat.sub_add_cancel hbpos
              calc (b.1 - 1) * m + m = (b.1 - 1 + 1) * m := by ring
                _ = b.1 * m := by rw [this]
            omega
          have hidx : (⟨b.1 * m - 1, Nat.lt_of_succ_lt hlt1⟩ : Fin N) =
              ⟨(b.1 - 1) * m + (m - 1), by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hidx]
          exact (concatBlocks_sub hm hBm sub ⟨b.1 - 1, by omega⟩
            ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).trans (hlast ⟨b.1 - 1, by omega⟩)
        simp [hlast_prev]
    | succ k ih =>
      have h1 : (b.1 + 1) * m ≤ B * m := Nat.mul_le_mul_right m b.2
      have h2 : (b.1 + 1) * m = b.1 * m + m := by ring
      have hlt_s : (b.1 * m + k) + 1 < N := by omega
      have heq : (⟨b.1 * m + (k + 1), by omega⟩ : Fin N) = ⟨(b.1 * m + k) + 1, hlt_s⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [heq, blockPrevAge_succ, blockPrevAge_succ]
      have hx_eq : x ⟨b.1 * m + k, Nat.lt_of_succ_lt hlt_s⟩ = sub b ⟨k, Nat.lt_of_succ_lt hjm⟩ :=
        concatBlocks_sub hm hBm sub b ⟨k, Nat.lt_of_succ_lt hjm⟩
      rw [hx_eq, ih (Nat.lt_of_succ_lt hjm)]
  have hprev_tail : ∀ t : Fin N, B * m ≤ t.1 → blockPrevAge x t ≤ t.1 - B * m := by
    intro t ht
    let r := t.1 - B * m
    have htr : t.1 = B * m + r := by omega
    have hmain : ∀ k : ℕ, ∀ (hk : B * m + k < N), blockPrevAge x ⟨B * m + k, hk⟩ ≤ k := by
      intro k
      induction k with
      | zero =>
        intro hk
        have hBm_pos : 0 < B * m := Nat.mul_pos hB hm
        have hlt1 : (B * m - 1) + 1 < N := by omega
        have heq : (⟨B * m + 0, hk⟩ : Fin N) = ⟨(B * m - 1) + 1, hlt1⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [heq, blockPrevAge_succ]
        have hlast_b : x ⟨B * m - 1, Nat.lt_of_succ_lt hlt1⟩ = true := by
          have hbm : (B - 1) * m + (m - 1) = B * m - 1 := by
            have : (B - 1) * m + m = B * m := by
              have := Nat.sub_add_cancel hB
              calc (B - 1) * m + m = (B - 1 + 1) * m := by ring
                _ = B * m := by rw [this]
            omega
          have hidx : (⟨B * m - 1, Nat.lt_of_succ_lt hlt1⟩ : Fin N) =
              ⟨(B - 1) * m + (m - 1), by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hidx]
          exact (concatBlocks_sub hm hBm sub ⟨B - 1, Nat.sub_lt hB Nat.one_pos⟩
            ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).trans (hlast ⟨B - 1, Nat.sub_lt hB Nat.one_pos⟩)
        simp [hlast_b]
      | succ k ih =>
        intro hk
        have hlt_s : (B * m + k) + 1 < N := by omega
        have heq : (⟨B * m + (k + 1), hk⟩ : Fin N) = ⟨(B * m + k) + 1, hlt_s⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [heq, blockPrevAge_succ]
        have hprev := ih (by omega)
        split_ifs <;> omega
    have hteq : t = ⟨B * m + r, by omega⟩ := Fin.ext htr
    rw [hteq]; simpa [Nat.add_sub_cancel_left] using hmain r (by omega)
  have havg_bd : blockAvgAoI x ≤
      A_bd + ((N - B * m : ℕ) : ℝ) ^ 2 / (N : ℝ) + 1 / 2 * ((N - B * m : ℕ) : ℝ) / (N : ℝ) := by
    rw [blockAvgAoI_def]
    have hsplit : ∑ t : Fin N, (blockPrevAge x t : ℝ) =
        (∑ t : Fin N with t.1 < B * m, (blockPrevAge x t : ℝ)) +
        (∑ t : Fin N with B * m ≤ t.1, (blockPrevAge x t : ℝ)) := by
      have hu : (Finset.univ : Finset (Fin N)) =
          (Finset.univ.filter fun t : Fin N ↦ t.1 < B * m) ∪
          (Finset.univ.filter fun t : Fin N ↦ B * m ≤ t.1) := by
        ext t; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and]
        exact ⟨fun _ ↦ by omega, fun _ ↦ trivial⟩
      have hd : Disjoint (Finset.univ.filter fun t : Fin N ↦ t.1 < B * m)
          (Finset.univ.filter fun t : Fin N ↦ B * m ≤ t.1) := by
        rw [Finset.disjoint_left]; intro t h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
      rw [← Finset.sum_union hd, ← hu]
    have hpart1 : (∑ t : Fin N with t.1 < B * m, (blockPrevAge x t : ℝ)) =
        ∑ b : Fin B, ∑ j : Fin m, (blockPrevAge (sub b) j : ℝ) := by
      have hbi : (∑ t : Fin N with t.1 < B * m, (blockPrevAge x t : ℝ)) =
          ∑ b : Fin B, ∑ t : Fin N with b.1 * m ≤ t.1 ∧ t.1 < (b.1 + 1) * m,
            (blockPrevAge x t : ℝ) := by
        rw [← Finset.sum_biUnion]
        · congr 1; ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_biUnion]
          constructor
          · intro hlt
            refine ⟨⟨t.1 / m, (Nat.div_lt_iff_lt_mul hm).mpr hlt⟩, Nat.div_mul_le_self t.1 m, ?_⟩
            have := Nat.div_add_mod t.1 m; have := Nat.mod_lt t.1 hm
            have hmul : (t.1 / m + 1) * m = m * (t.1 / m) + m := by ring
            dsimp only; omega
          · rintro ⟨b, _, hi2⟩
            have : (b.1 + 1) * m ≤ B * m := Nat.mul_le_mul_right m b.2; omega
        · intro b₁ _ b₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]; intro t h1 h2
          simp only [Finset.mem_filter] at h1 h2
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · have : (b₁.1 + 1) * m ≤ b₂.1 * m := Nat.mul_le_mul_right m hlt; omega
          · have : (b₂.1 + 1) * m ≤ b₁.1 * m := Nat.mul_le_mul_right m hgt; omega
      rw [hbi]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have h1 : (b.1 + 1) * m ≤ B * m := Nat.mul_le_mul_right m b.2
      have h2 : (b.1 + 1) * m = b.1 * m + m := by ring
      symm
      refine Finset.sum_bij (fun j _ ↦ ⟨b.1 * m + j.1, by have := j.2; omega⟩) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega,
          by dsimp only; have := j.2; omega⟩
      · intro j₁ _ j₂ _ h; have hval : b.1 * m + j₁.1 = b.1 * m + j₂.1 := congrArg Fin.val h
        exact Fin.ext (by omega)
      · intro t ht; rcases (Finset.mem_filter.mp ht).2 with ⟨hlo, hhi⟩
        exact ⟨⟨t.1 - b.1 * m, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
      · intro j _; rw [hprev_sub b j]
    have hpart1_bd : (∑ b : Fin B, ∑ j : Fin m, (blockPrevAge (sub b) j : ℝ)) ≤
        ((B * m : ℕ) : ℝ) * (A_bd - 1 / 2) := by
      have hterm : ∀ b : Fin B, ∑ j : Fin m, (blockPrevAge (sub b) j : ℝ) ≤
          (m : ℝ) * (A_bd - 1 / 2) := fun b ↦ by
        have hb := hA b; rw [blockAvgAoI_def] at hb
        have h1 : (∑ j : Fin m, (blockPrevAge (sub b) j : ℝ)) / (m : ℝ) ≤ A_bd - 1 / 2 := by
          linarith
        have h2 := (div_le_iff₀ hmp).mp h1
        linarith
      calc ∑ b : Fin B, ∑ j : Fin m, (blockPrevAge (sub b) j : ℝ)
          ≤ ∑ _b : Fin B, ((m : ℝ) * (A_bd - 1 / 2)) := Finset.sum_le_sum fun b _ ↦ hterm b
        _ = ((B * m : ℕ) : ℝ) * (A_bd - 1 / 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    have hpart2_bd : (∑ t : Fin N with B * m ≤ t.1, (blockPrevAge x t : ℝ)) ≤
        ((N - B * m : ℕ) : ℝ) ^ 2 := by
      have hcard : (Finset.univ.filter fun t : Fin N ↦ B * m ≤ t.1).card = N - B * m := by
        have hbij : (Finset.univ.filter fun t : Fin N ↦ B * m ≤ t.1).card =
            (Finset.range (N - B * m)).card :=
          Finset.card_bij (fun t _ ↦ t.1 - B * m)
            (fun t ht ↦ Finset.mem_range.mpr (by
              have := (Finset.mem_filter.mp ht).2; have ht2 := t.2; omega))
            (fun t₁ ht₁ t₂ ht₂ h ↦ by
              have := (Finset.mem_filter.mp ht₁).2; have := (Finset.mem_filter.mp ht₂).2
              exact Fin.ext (by omega))
            (fun k hk ↦ ⟨⟨B * m + k, by have := Finset.mem_range.mp hk; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _⟩, by simp⟩)
        rw [hbij, Finset.card_range]
      calc ∑ t : Fin N with B * m ≤ t.1, (blockPrevAge x t : ℝ)
          ≤ ∑ _t : Fin N with B * m ≤ _t.1, ((N - B * m : ℕ) : ℝ) :=
            Finset.sum_le_sum fun t ht ↦ by
              have hle := hprev_tail t (Finset.mem_filter.mp ht).2
              have hle2 : t.1 - B * m ≤ N - B * m := Nat.sub_le_sub_right t.2.le _
              exact_mod_cast hle.trans hle2
        _ = ((N - B * m : ℕ) : ℝ) ^ 2 := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul, sq]
    have hA_nn : 0 ≤ A_bd := by
      have h0 := hA ⟨0, hB⟩; rw [blockAvgAoI_def] at h0
      have hnn : 0 ≤ (∑ j : Fin m, (blockPrevAge (sub ⟨0, hB⟩) j : ℝ)) / (m : ℝ) :=
        div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) hmp.le
      linarith
    have hN_eq : ((B * m : ℕ) : ℝ) + ((N - B * m : ℕ) : ℝ) = (N : ℝ) := by
      exact_mod_cast Nat.add_sub_of_le hBm
    have htot : (∑ t : Fin N, (blockPrevAge x t : ℝ)) + (N : ℝ) / 2 ≤
        (N : ℝ) * A_bd + ((N - B * m : ℕ) : ℝ) ^ 2 + 1 / 2 * ((N - B * m : ℕ) : ℝ) := by
      rw [hsplit, hpart1]
      have hBm_le : ((B * m : ℕ) : ℝ) * A_bd ≤ (N : ℝ) * A_bd :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hBm) hA_nn
      linarith [hpart1_bd, hpart2_bd, hN_eq, hBm_le]
    have hdiv := div_le_div_of_nonneg_right htot hNp.le
    calc (∑ t : Fin N, (blockPrevAge x t : ℝ)) / (N : ℝ) + 1 / 2
        = ((∑ t : Fin N, (blockPrevAge x t : ℝ)) + (N : ℝ) / 2) / (N : ℝ) := by
            field_simp [hNp.ne']
      _ ≤ ((N : ℝ) * A_bd + ((N - B * m : ℕ) : ℝ) ^ 2 + 1 / 2 * ((N - B * m : ℕ) : ℝ)) /
            (N : ℝ) := hdiv
      _ = A_bd + ((N - B * m : ℕ) : ℝ) ^ 2 / (N : ℝ) + 1 / 2 * ((N - B * m : ℕ) : ℝ) / (N : ℝ) := by
            field_simp [hNp.ne']
  exact ⟨hpeak_bd, havg_bd⟩

end BlockConcatenation

end Papers.arxiv_2202_11682

end
