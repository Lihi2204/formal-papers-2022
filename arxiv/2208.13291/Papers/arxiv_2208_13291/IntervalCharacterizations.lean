module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hung Viet Chu, "Larger Greedy Sums for
   Reverse Partially Greedy Bases", arXiv:2208.13291, https://arxiv.org/abs/2208.13291. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_13291.Defs

/-!
# Interval Characterizations of Reverse Partially Greedy and Partially Greedy Bases

Formalizes Theorems `\ref{m2}` and `\ref{ma1}` of Hung Viet Chu, *Larger greedy sums for reverse
partially greedy bases* (`arXiv:2208.13291`, Sections 1–2):
1. Theorem `\ref{m2}` (`isReversePartiallyGreedy_iff_revIntervalError`): a semi-normalized
   biorthogonal basis is reverse partially greedy if and only if there exists `C ≥ 1` such that
   `‖x - P_Λ x‖ ≤ C * ˇσ^Λ_m(x)` for all `x ∈ X`, `m ∈ ℕ`, and `Λ ∈ G(x, m)`.
2. Theorem `\ref{ma1}` (`isPartiallyGreedy_iff_fwdIntervalError`): a semi-normalized biorthogonal
   basis is partially greedy if and only if there exists `C ≥ 1` such that
   `‖x - P_Λ x‖ ≤ C * ˆσ^Λ_m(x)` for all `x ∈ X`, `m ∈ ℕ`, and `Λ ∈ G(x, m)`.

## Main declarations

- `Papers.arxiv_2208_13291.revIntervalError_bound_of_isReversePartiallyGreedy`
- `Papers.arxiv_2208_13291.isReversePartiallyGreedy_of_revIntervalError_bound`
- `Papers.arxiv_2208_13291.isReversePartiallyGreedy_iff_revIntervalError`
- `Papers.arxiv_2208_13291.fwdIntervalError_bound_of_isPartiallyGreedy`
- `Papers.arxiv_2208_13291.isPartiallyGreedy_of_fwdIntervalError_bound`
- `Papers.arxiv_2208_13291.isPartiallyGreedy_iff_fwdIntervalError`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2208.13291`):
Theorem `\ref{m2}` (`\eqref{e1}`) and Theorem `\ref{ma1}`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function Set GreedyBasis
open scoped Topology

namespace Papers.arxiv_2208_13291

section IntervalCharacterizations

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma isGreedySet_unsignedIndicatorSum_of_subset {b : BiorthogonalBasis 𝕜 X}
    {Λ S : Finset ℕ} (hΛS : Λ ⊆ S) :
    b.IsGreedySet (b.unsignedIndicatorSum S) Λ :=
  (b.isGreedySet_iff _ _).mpr fun n hn _ _ ↦ by
    classical
    rw [b.coord_unsignedIndicatorSum, b.coord_unsignedIndicatorSum, ite_eq_left (hΛS hn)]
    split_ifs <;> simp

private lemma proj_unsignedIndicatorSum_subset {b : BiorthogonalBasis 𝕜 X} {A S : Finset ℕ}
    (hAS : A ⊆ S) : b.proj A (b.unsignedIndicatorSum S) = b.unsignedIndicatorSum A := by
  rw [← b.indicatorSum_const_one, b.proj_indicatorSum, Finset.inter_eq_left.mpr hAS,
    b.indicatorSum_const_one]

private lemma proj_sdiff_bound_of_greedy {b : BiorthogonalBasis 𝕜 X} {C_q C_ℓ Δ : ℝ}
    (hq : b.IsQuasiGreedyProjWith C_q) (hℓ : b.IsSuppressionQuasiGreedyWith C_ℓ)
    (hΔ : 0 ≤ Δ) {x : X} {Λ I : Finset ℕ} (hΛ : b.IsGreedySet x Λ) (hcard : I.card ≤ Λ.card)
    (hdom : ‖b.unsignedIndicatorSum (I \ Λ)‖ ≤ Δ * ‖b.unsignedIndicatorSum (Λ \ I)‖) :
    ‖x - b.proj Λ x‖ ≤ (1 + C_q + 16 * C_q ^ 3 * C_ℓ * Δ) * ‖x - b.proj I x‖ := by
  classical
  have hCq : 0 < C_q := ((b.isQuasiGreedyProjWith_iff C_q).mp hq).1
  have hCℓ : 0 < C_ℓ := ((b.isSuppressionQuasiGreedyWith_iff C_ℓ).mp hℓ).1
  have hsplit : x - b.proj Λ x = (x - b.proj I x) + b.proj (I \ Λ) x - b.proj (Λ \ I) x := by
    have h1 : b.proj I x = b.proj (I \ Λ) x + b.proj (I ∩ Λ) x := by
      rw [b.proj_def, b.proj_def, b.proj_def,
        ← Finset.sum_union (Finset.disjoint_sdiff_inter I Λ), Finset.sdiff_union_inter]
    have h2 : b.proj Λ x = b.proj (Λ \ I) x + b.proj (I ∩ Λ) x := by
      rw [b.proj_def, b.proj_def, b.proj_def, Finset.inter_comm I Λ,
        ← Finset.sum_union (Finset.disjoint_sdiff_inter Λ I), Finset.sdiff_union_inter]
    rw [h1, h2]; abel
  have hΛI_greedy : b.IsGreedySet (x - b.proj I x) (Λ \ I) :=
    b.isGreedySet_sub_proj_sdiff hΛ I
  have hproj_ΛI : ‖b.proj (Λ \ I) x‖ ≤ C_q * ‖x - b.proj I x‖ := by
    have heq : (Λ \ I) \ I = Λ \ I := by ext n; simp
    have h1 := ((b.isQuasiGreedyProjWith_iff C_q).mp hq).2 (x - b.proj I x) (Λ \ I) hΛI_greedy
    rwa [b.proj_sub_proj_apply, heq] at h1
  have hcard_diff : (I \ Λ).card ≤ (Λ \ I).card := by
    have h1 : (I \ Λ).card + (I ∩ Λ).card = I.card := Finset.card_sdiff_add_card_inter I Λ
    have h2 : (Λ \ I).card + (Λ ∩ I).card = Λ.card := Finset.card_sdiff_add_card_inter Λ I
    rw [Finset.inter_comm Λ I] at h2; omega
  have hproj_IΛ : ‖b.proj (I \ Λ) x‖ ≤ 16 * C_q ^ 3 * C_ℓ * Δ * ‖x - b.proj I x‖ := by
    by_cases hAne : (I \ Λ).Nonempty
    · have hBne : (Λ \ I).Nonempty :=
        Finset.card_pos.mp ((Finset.card_pos.mpr hAne).trans_le hcard_diff)
      obtain ⟨a₀, ha₀, hamax⟩ := Finset.exists_max_image (I \ Λ) (fun n ↦ ‖b.coord n x‖) hAne
      obtain ⟨b₀, hb₀, hbmin⟩ := Finset.exists_min_image (Λ \ I) (fun n ↦ ‖b.coord n x‖) hBne
      have ha₀_not_Λ : a₀ ∉ Λ := (Finset.mem_sdiff.mp ha₀).2
      have hb₀_in_Λ : b₀ ∈ Λ := (Finset.mem_sdiff.mp hb₀).1
      have ha₀_le_b₀ : ‖b.coord a₀ x‖ ≤ ‖b.coord b₀ x‖ :=
        (b.isGreedySet_iff x Λ).mp hΛ b₀ hb₀_in_Λ a₀ ha₀_not_Λ
      have hupper : ‖b.proj (I \ Λ) x‖ ≤
          4 * C_q * ‖b.coord a₀ x‖ * ‖b.unsignedIndicatorSum (I \ Λ)‖ :=
        b.proj_def (I \ Λ) x ▸ hq.norm_sum_le_four_mul hamax
      have hlower : ‖b.coord b₀ x‖ * ‖b.unsignedIndicatorSum (Λ \ I)‖ ≤
          4 * C_q * C_ℓ * ‖b.proj (Λ \ I) x‖ :=
        b.proj_def (Λ \ I) x ▸ hq.mul_norm_unsigned_le_of_isSuppression hℓ hbmin
      have h1 : ‖b.coord a₀ x‖ * ‖b.unsignedIndicatorSum (I \ Λ)‖ ≤
          ‖b.coord b₀ x‖ * (Δ * ‖b.unsignedIndicatorSum (Λ \ I)‖) :=
        mul_le_mul ha₀_le_b₀ hdom (norm_nonneg _) (norm_nonneg _)
      calc ‖b.proj (I \ Λ) x‖
          ≤ 4 * C_q * (‖b.coord a₀ x‖ * ‖b.unsignedIndicatorSum (I \ Λ)‖) := by linarith
        _ ≤ 4 * C_q * (‖b.coord b₀ x‖ * (Δ * ‖b.unsignedIndicatorSum (Λ \ I)‖)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 4 * C_q * Δ * (‖b.coord b₀ x‖ * ‖b.unsignedIndicatorSum (Λ \ I)‖) := by ring
        _ ≤ 4 * C_q * Δ * (4 * C_q * C_ℓ * ‖b.proj (Λ \ I) x‖) :=
            mul_le_mul_of_nonneg_left hlower (by positivity)
        _ ≤ 4 * C_q * Δ * (4 * C_q * C_ℓ * (C_q * ‖x - b.proj I x‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hproj_ΛI (by positivity))
              (by positivity)
        _ = 16 * C_q ^ 3 * C_ℓ * Δ * ‖x - b.proj I x‖ := by ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hAne, b.proj_empty, norm_zero]
      exact mul_nonneg (by positivity) (norm_nonneg _)
  rw [hsplit]
  calc ‖(x - b.proj I x) + b.proj (I \ Λ) x - b.proj (Λ \ I) x‖
      ≤ ‖(x - b.proj I x) + b.proj (I \ Λ) x‖ + ‖b.proj (Λ \ I) x‖ := norm_sub_le _ _
    _ ≤ ‖x - b.proj I x‖ + ‖b.proj (I \ Λ) x‖ + ‖b.proj (Λ \ I) x‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ‖x - b.proj I x‖ + 16 * C_q ^ 3 * C_ℓ * Δ * ‖x - b.proj I x‖ +
          C_q * ‖x - b.proj I x‖ :=
        add_le_add (add_le_add le_rfl hproj_IΛ) hproj_ΛI
    _ = (1 + C_q + 16 * C_q ^ 3 * C_ℓ * Δ) * ‖x - b.proj I x‖ := by ring

/-- **Theorem `\ref{m2}` (forward direction)**: every reverse partially greedy biorthogonal
basis satisfies `‖x - P_Λ x‖ ≤ C * ˇσ^Λ_m(x)` for some `C ≥ 1`. -/
theorem revIntervalError_bound_of_isReversePartiallyGreedy {b : BiorthogonalBasis 𝕜 X}
    (hrpg : b.IsReversePartiallyGreedy) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (x : X) (m : ℕ) (Λ : Finset ℕ),
      Λ.card = m → b.IsGreedySet x Λ → ‖x - b.proj Λ x‖ ≤ C * revIntervalError b Λ m x := by
  obtain ⟨hqex, hrcex⟩ :=
    (b.isReversePartiallyGreedy_iff_isQuasiGreedyProj_and_isReverseConservative).mp hrpg
  obtain ⟨C_q, hq⟩ := (b.isQuasiGreedyProj_iff).mp hqex
  obtain ⟨Δ_rc, hrc⟩ := (b.isReverseConservative_iff).mp hrcex
  have hℓ := hq.isSuppressionQuasiGreedyWith
  have hCq : 0 < C_q := ((b.isQuasiGreedyProjWith_iff C_q).mp hq).1
  have hCℓ : 0 < 1 + C_q := by linarith
  have hΔ : 0 < Δ_rc := ((b.isReverseConservativeWith_iff Δ_rc).mp hrc).1
  let C : ℝ := 1 + C_q + 16 * C_q ^ 3 * (1 + C_q) * Δ_rc
  have hC1 : 1 ≤ C := by
    dsimp only [C]; linarith [show 0 < 16 * C_q ^ 3 * (1 + C_q) * Δ_rc by positivity]
  refine ⟨C, hC1, fun x m Λ hΛcard hΛ ↦ ?_⟩
  rw [← div_le_iff₀' (lt_of_lt_of_le zero_lt_one hC1)]
  refine le_revIntervalError_of_forall b fun I hadm hIcard ↦ ?_
  rw [div_le_iff₀' (lt_of_lt_of_le zero_lt_one hC1)]
  rcases hadm with rfl | ⟨hIint, hImax⟩
  · rw [b.proj_empty, sub_zero]
    calc ‖x - b.proj Λ x‖ ≤ (1 + C_q) * ‖x‖ :=
          ((b.isSuppressionQuasiGreedyWith_iff (1 + C_q)).mp hℓ).2 x Λ hΛ
      _ ≤ C * ‖x‖ := mul_le_mul_of_nonneg_right
          (by dsimp only [C]; linarith [show 0 ≤ 16 * C_q ^ 3 * (1 + C_q) * Δ_rc by positivity])
          (norm_nonneg x)
  · by_cases hIne : I.Nonempty
    · have hcard : I.card ≤ Λ.card := hΛcard ▸ hIcard
      have hcard_diff : (I \ Λ).card ≤ (Λ \ I).card := by
        have h1 : (I \ Λ).card + (I ∩ Λ).card = I.card := Finset.card_sdiff_add_card_inter I Λ
        have h2 : (Λ \ I).card + (Λ ∩ I).card = Λ.card := Finset.card_sdiff_add_card_inter Λ I
        rw [Finset.inter_comm Λ I] at h2; omega
      have hlt : FinsetLt (Λ \ I) (I \ Λ) := (finsetLt_iff _ _).mpr fun a ha b' hb' ↦ by
        have haΛ : a ∈ Λ := (Finset.mem_sdiff.mp ha).1
        have ha_not_I : a ∉ I := (Finset.mem_sdiff.mp ha).2
        have hbI : b' ∈ I := (Finset.mem_sdiff.mp hb').1
        by_contra hge; push Not at hge
        have hmin_le : I.min' hIne ≤ a := (Finset.min'_le I b' hbI).trans hge
        have hle_max : a ≤ I.max' hIne := (finsetLeMax_iff Λ I).mp hImax hIne a haΛ
        exact ha_not_I ((isNatInterval_iff I).mp hIint (I.min' hIne) (Finset.min'_mem I hIne)
          (I.max' hIne) (Finset.max'_mem I hIne) a hmin_le hle_max)
      exact proj_sdiff_bound_of_greedy hq hℓ hΔ.le hΛ hcard
        (((b.isReverseConservativeWith_iff Δ_rc).mp hrc).2 (I \ Λ) (Λ \ I) hcard_diff hlt)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hIne, b.proj_empty, sub_zero]
      calc ‖x - b.proj Λ x‖ ≤ (1 + C_q) * ‖x‖ :=
            ((b.isSuppressionQuasiGreedyWith_iff (1 + C_q)).mp hℓ).2 x Λ hΛ
        _ ≤ C * ‖x‖ := mul_le_mul_of_nonneg_right
            (by dsimp only [C]; linarith [show 0 ≤ 16 * C_q ^ 3 * (1 + C_q) * Δ_rc by positivity])
            (norm_nonneg x)

/-- **Theorem `\ref{m2}` (converse direction)**: if `‖x - P_Λ x‖ ≤ C * ˇσ^Λ_m(x)` for all
`x ∈ X`, `m ∈ ℕ`, and `Λ ∈ G(x, m)` with `C ≥ 1`, then `b` is reverse partially greedy. -/
theorem isReversePartiallyGreedy_of_revIntervalError_bound {b : BiorthogonalBasis 𝕜 X} {C : ℝ}
    (hC1 : 1 ≤ C)
    (h : ∀ (x : X) (m : ℕ) (Λ : Finset ℕ),
      Λ.card = m → b.IsGreedySet x Λ → ‖x - b.proj Λ x‖ ≤ C * revIntervalError b Λ m x) :
    b.IsReversePartiallyGreedy := by
  classical
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  have hℓ : b.IsSuppressionQuasiGreedyWith C :=
    (b.isSuppressionQuasiGreedyWith_iff C).mpr ⟨hCpos, fun x Λ hΛ ↦
      (h x Λ.card Λ rfl hΛ).trans
        (mul_le_mul_of_nonneg_left (revIntervalError_le_norm b Λ Λ.card x) hCpos.le)⟩
  have hrc : b.IsReverseConservativeWith C :=
    (b.isReverseConservativeWith_iff C).mpr ⟨hCpos, fun A B hcard hBA ↦ ?_⟩
  · exact (b.isReversePartiallyGreedy_iff_isQuasiGreedyProj_and_isReverseConservative).mpr
      ⟨(b.isQuasiGreedyProj_iff).mpr ⟨1 + C, hℓ.isQuasiGreedyProjWith⟩,
       (b.isReverseConservative_iff).mpr ⟨C, hrc⟩⟩
  · by_cases hAne : A.Nonempty
    · let I : Finset ℕ := Finset.Icc (A.min' hAne) (A.max' hAne)
      let D : Finset ℕ := I \ A
      have hAI : A ⊆ I := fun a ha ↦
        Finset.mem_Icc.mpr ⟨Finset.min'_le A a ha, Finset.le_max' A a ha⟩
      have hBI : Disjoint B I := Finset.disjoint_left.mpr fun n hnB hnI ↦ by
        have hlt : n < A.min' hAne :=
          (finsetLt_iff B A).mp hBA n hnB (A.min' hAne) (Finset.min'_mem A hAne)
        have hge : A.min' hAne ≤ n := (Finset.mem_Icc.mp hnI).1
        omega
      have hBD : Disjoint B D := hBI.mono_right Finset.sdiff_subset
      have hAD : Disjoint A D := Finset.disjoint_sdiff
      have hBA_disj : Disjoint B A := hBI.mono_right hAI
      let Λ : Finset ℕ := B ∪ D
      let S : Finset ℕ := B ∪ I
      have hI_eq : I = A ∪ D := (Finset.union_sdiff_of_subset hAI).symm
      have hS_eq : S = A ∪ Λ := by
        ext n; simp only [S, Λ, D, Finset.mem_union, Finset.mem_sdiff]; tauto
      have hIcard : I.card ≤ Λ.card := by
        have h1 : I.card = A.card + D.card := by
          rw [hI_eq, Finset.card_union_of_disjoint hAD]
        have h2 : Λ.card = B.card + D.card := Finset.card_union_of_disjoint hBD
        omega
      have hIne : I.Nonempty := ⟨A.min' hAne, hAI (Finset.min'_mem A hAne)⟩
      have hImax_eq : I.max' hIne = A.max' hAne :=
        le_antisymm (Finset.max'_le I hIne _ fun n hn ↦ (Finset.mem_Icc.mp hn).2)
          (Finset.le_max' I _ (hAI (Finset.max'_mem A hAne)))
      have hΛmax : FinsetLeMax Λ I := (finsetLeMax_iff Λ I).mpr fun hIne' n hn ↦ by
        have heq : I.max' hIne' = I.max' hIne := rfl
        rw [heq, hImax_eq]
        rcases Finset.mem_union.mp hn with hnB | hnD
        · exact ((finsetLt_iff B A).mp hBA n hnB (A.max' hAne) (Finset.max'_mem A hAne)).le
        · exact (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hnD).1).2
      let x : X := b.unsignedIndicatorSum S
      have hΛS : Λ ⊆ S := hS_eq ▸ Finset.subset_union_right
      have hx_sub_Λ : x - b.proj Λ x = b.unsignedIndicatorSum A := by
        dsimp only [x]
        rw [proj_unsignedIndicatorSum_subset hΛS, hS_eq, b.unsignedIndicatorSum_def,
          b.unsignedIndicatorSum_def, b.unsignedIndicatorSum_def,
          Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hBA_disj.symm, hAD⟩),
          add_sub_cancel_right]
      have hx_sub_I : x - b.proj I x = b.unsignedIndicatorSum B := by
        have hIS : I ⊆ S := Finset.subset_union_right
        dsimp only [x]
        rw [proj_unsignedIndicatorSum_subset hIS, b.unsignedIndicatorSum_def,
          b.unsignedIndicatorSum_def, b.unsignedIndicatorSum_def,
          Finset.sum_union hBI, add_sub_cancel_right]
      have h1 := h x Λ.card Λ rfl (isGreedySet_unsignedIndicatorSum_of_subset hΛS)
      have h2 := revIntervalError_le_of_admissible b (A := Λ) (m := Λ.card) x
        (Or.inr ⟨isNatInterval_Icc _ _, hΛmax⟩) hIcard
      rw [hx_sub_Λ] at h1; rw [hx_sub_I] at h2
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hCpos.le)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hAne, b.unsignedIndicatorSum_empty, norm_zero]
      exact mul_nonneg hCpos.le (norm_nonneg _)

/-- **Theorem `\ref{m2}`**: a semi-normalized biorthogonal basis is reverse partially greedy if and
only if there exists `C ≥ 1` such that `‖x - P_Λ x‖ ≤ C * ˇσ^Λ_m(x)` for all `x ∈ X`, `m ∈ ℕ`,
and `Λ ∈ G(x, m)`. -/
theorem isReversePartiallyGreedy_iff_revIntervalError (b : BiorthogonalBasis 𝕜 X) :
    b.IsReversePartiallyGreedy ↔
      ∃ C : ℝ, 1 ≤ C ∧ ∀ (x : X) (m : ℕ) (Λ : Finset ℕ),
        Λ.card = m → b.IsGreedySet x Λ → ‖x - b.proj Λ x‖ ≤ C * revIntervalError b Λ m x :=
  ⟨revIntervalError_bound_of_isReversePartiallyGreedy,
   fun ⟨_, hC1, h⟩ ↦ isReversePartiallyGreedy_of_revIntervalError_bound hC1 h⟩

/-- **Theorem `\ref{ma1}` (forward direction)**: every partially greedy biorthogonal basis
satisfies `‖x - P_Λ x‖ ≤ C * ˆσ^Λ_m(x)` for some `C ≥ 1`. -/
theorem fwdIntervalError_bound_of_isPartiallyGreedy {b : BiorthogonalBasis 𝕜 X}
    (hpg : b.IsPartiallyGreedy) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (x : X) (m : ℕ) (Λ : Finset ℕ),
      Λ.card = m → b.IsGreedySet x Λ → ‖x - b.proj Λ x‖ ≤ C * fwdIntervalError b Λ m x := by
  obtain ⟨hqex, hcex⟩ := (b.isPartiallyGreedy_iff_isQuasiGreedyProj_and_isConservative).mp hpg
  obtain ⟨C_q, hq⟩ := (b.isQuasiGreedyProj_iff).mp hqex
  obtain ⟨Δ_c, hc⟩ := (b.isConservative_iff).mp hcex
  have hℓ := hq.isSuppressionQuasiGreedyWith
  have hCq : 0 < C_q := ((b.isQuasiGreedyProjWith_iff C_q).mp hq).1
  have hCℓ : 0 < 1 + C_q := by linarith
  have hΔ : 0 < Δ_c := ((b.isConservativeWith_iff Δ_c).mp hc).1
  let C : ℝ := 1 + C_q + 16 * C_q ^ 3 * (1 + C_q) * Δ_c
  have hC1 : 1 ≤ C := by
    dsimp only [C]; linarith [show 0 < 16 * C_q ^ 3 * (1 + C_q) * Δ_c by positivity]
  refine ⟨C, hC1, fun x m Λ hΛcard hΛ ↦ ?_⟩
  rw [← div_le_iff₀' (lt_of_lt_of_le zero_lt_one hC1)]
  refine le_fwdIntervalError_of_forall b fun I hadm hIcard ↦ ?_
  rw [div_le_iff₀' (lt_of_lt_of_le zero_lt_one hC1)]
  rcases hadm with rfl | ⟨hIint, hImin⟩
  · rw [b.proj_empty, sub_zero]
    calc ‖x - b.proj Λ x‖ ≤ (1 + C_q) * ‖x‖ :=
          ((b.isSuppressionQuasiGreedyWith_iff (1 + C_q)).mp hℓ).2 x Λ hΛ
      _ ≤ C * ‖x‖ := mul_le_mul_of_nonneg_right
          (by dsimp only [C]; linarith [show 0 ≤ 16 * C_q ^ 3 * (1 + C_q) * Δ_c by positivity])
          (norm_nonneg x)
  · by_cases hIne : I.Nonempty
    · have hcard : I.card ≤ Λ.card := hΛcard ▸ hIcard
      have hcard_diff : (I \ Λ).card ≤ (Λ \ I).card := by
        have h1 : (I \ Λ).card + (I ∩ Λ).card = I.card := Finset.card_sdiff_add_card_inter I Λ
        have h2 : (Λ \ I).card + (Λ ∩ I).card = Λ.card := Finset.card_sdiff_add_card_inter Λ I
        rw [Finset.inter_comm Λ I] at h2; omega
      have hlt : FinsetLt (I \ Λ) (Λ \ I) := (finsetLt_iff _ _).mpr fun b' hb' a ha ↦ by
        have haΛ : a ∈ Λ := (Finset.mem_sdiff.mp ha).1
        have ha_not_I : a ∉ I := (Finset.mem_sdiff.mp ha).2
        have hbI : b' ∈ I := (Finset.mem_sdiff.mp hb').1
        by_contra hge; push Not at hge
        have hmin_le : I.min' hIne ≤ a := (minLeFinset_iff I Λ).mp hImin hIne a haΛ
        have hle_max : a ≤ I.max' hIne := hge.trans (Finset.le_max' I b' hbI)
        exact ha_not_I ((isNatInterval_iff I).mp hIint (I.min' hIne) (Finset.min'_mem I hIne)
          (I.max' hIne) (Finset.max'_mem I hIne) a hmin_le hle_max)
      exact proj_sdiff_bound_of_greedy hq hℓ hΔ.le hΛ hcard
        (((b.isConservativeWith_iff Δ_c).mp hc).2 (I \ Λ) (Λ \ I) hcard_diff hlt)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hIne, b.proj_empty, sub_zero]
      calc ‖x - b.proj Λ x‖ ≤ (1 + C_q) * ‖x‖ :=
            ((b.isSuppressionQuasiGreedyWith_iff (1 + C_q)).mp hℓ).2 x Λ hΛ
        _ ≤ C * ‖x‖ := mul_le_mul_of_nonneg_right
            (by dsimp only [C]; linarith [show 0 ≤ 16 * C_q ^ 3 * (1 + C_q) * Δ_c by positivity])
            (norm_nonneg x)

/-- **Theorem `\ref{ma1}` (converse direction)**: if `‖x - P_Λ x‖ ≤ C * ˆσ^Λ_m(x)` for all
`x ∈ X`, `m ∈ ℕ`, and `Λ ∈ G(x, m)` with `C ≥ 1`, then `b` is partially greedy. -/
theorem isPartiallyGreedy_of_fwdIntervalError_bound {b : BiorthogonalBasis 𝕜 X} {C : ℝ}
    (hC1 : 1 ≤ C)
    (h : ∀ (x : X) (m : ℕ) (Λ : Finset ℕ),
      Λ.card = m → b.IsGreedySet x Λ → ‖x - b.proj Λ x‖ ≤ C * fwdIntervalError b Λ m x) :
    b.IsPartiallyGreedy := by
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  refine (b.isPartiallyGreedy_iff).mpr ⟨C, (b.isPartiallyGreedyWith_iff C).mpr
    ⟨hCpos, fun x m Λ hΛcard hΛ k hkm ↦ ?_⟩⟩
  have h1 := h x m Λ hΛcard hΛ
  have h2 : fwdIntervalError b Λ m x ≤ ‖x - b.partialSum k x‖ := by
    rw [b.partialSum_eq_proj]
    rcases k with _ | r
    · exact fwdIntervalError_le_of_admissible b x (Or.inl rfl) (by simp)
    · have hne : (Finset.range (r + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos r)⟩
      have hmin : MinLeFinset (Finset.range (r + 1)) Λ :=
        (minLeFinset_iff _ _).mpr fun _ a _ ↦
          (Finset.min'_le _ 0 (Finset.mem_range.mpr (Nat.succ_pos r))).trans (Nat.zero_le a)
      exact fwdIntervalError_le_of_admissible b x
        (Or.inr ⟨isNatInterval_range (r + 1), hmin⟩) (by simpa using hkm)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hCpos.le)

/-- **Theorem `\ref{ma1}`**: a semi-normalized biorthogonal basis is partially greedy if and only
if there exists `C ≥ 1` such that `‖x - P_Λ x‖ ≤ C * ˆσ^Λ_m(x)` for all `x ∈ X`, `m ∈ ℕ`, and
`Λ ∈ G(x, m)`. -/
theorem isPartiallyGreedy_iff_fwdIntervalError (b : BiorthogonalBasis 𝕜 X) :
    b.IsPartiallyGreedy ↔
      ∃ C : ℝ, 1 ≤ C ∧ ∀ (x : X) (m : ℕ) (Λ : Finset ℕ),
        Λ.card = m → b.IsGreedySet x Λ → ‖x - b.proj Λ x‖ ≤ C * fwdIntervalError b Λ m x :=
  ⟨fwdIntervalError_bound_of_isPartiallyGreedy,
   fun ⟨_, hC1, h⟩ ↦ isPartiallyGreedy_of_fwdIntervalError_bound hC1 h⟩

end IntervalCharacterizations

end Papers.arxiv_2208_13291
