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
# Characterizations of Enlarged Reverse Partially Greedy Bases of Type II

Formalizes the Section 3 characterizations of `(\lambda, RPGII)` bases from Hung Viet Chu,
*Larger greedy sums for reverse partially greedy bases* (`arXiv:2208.13291`) for `1 ≤ λ` on
canonical `GreedyBasis.BiorthogonalBasis` carriers over `𝕜 ∈ {ℝ, ℂ}`:
1. Constant attainment for `enlargedRPGIIConst` and `rpslcConst`, and Proposition `\ref{p1}`
   (`isRPSLCWith_iff_sub_proj_bound`) reformulating `(\lambda, RPSLC)` via `\eqref{e6}`.
2. Quantitative equivalence Theorem `\ref{m4}` relating `(\lambda, RPGII)` and `(\lambda, RPSLC)`
   (`isRPSLCWith_one_of_isEnlargedRPGIIWith_one`, `isRPSLCWith_of_isEnlargedRPGIIWith`,
   `isEnlargedRPGIIWith_of_isRPSLCWith`, and their optimal-constant corollaries).
3. Theorem `\ref{m3}` (`isEnlargedRPGII_iff_isQuasiGreedyProj_and_isRPSLC`), Proposition
   `\ref{p2}` (`isEnlargedReverseConservative_iff_isRPSLC_of_isQuasiGreedyProj`), and
   Theorem `\ref{m9}` (`isEnlargedRPGII_tfae`).

## Main declarations

- `Papers.arxiv_2208_13291.isEnlargedRPGIIWith_enlargedRPGIIConst`
- `Papers.arxiv_2208_13291.isRPSLCWith_rpslcConst`
- `Papers.arxiv_2208_13291.isRPSLCWith_iff_sub_proj_bound`
- `Papers.arxiv_2208_13291.isRPSLCWith_one_of_isEnlargedRPGIIWith_one`
- `Papers.arxiv_2208_13291.isRPSLCWith_of_isEnlargedRPGIIWith`
- `Papers.arxiv_2208_13291.isEnlargedRPGIIWith_of_isRPSLCWith`
- `Papers.arxiv_2208_13291.rpslcConst_one_le_enlargedRPGIIConst_one`
- `Papers.arxiv_2208_13291.rpslcConst_le_suppressionQuasiGreedyConst_mul_enlargedRPGIIConst`
- `Papers.arxiv_2208_13291.enlargedRPGIIConst_le_suppressionQuasiGreedyConst_mul_rpslcConst`
- `Papers.arxiv_2208_13291.isEnlargedRPGII_iff_isQuasiGreedyProj_and_isRPSLC`
- `Papers.arxiv_2208_13291.isEnlargedReverseConservative_iff_isRPSLC_of_isQuasiGreedyProj`
- `Papers.arxiv_2208_13291.isEnlargedRPGII_tfae`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2208.13291`):
Proposition `\ref{p1}` (`\eqref{e6}`), Theorem `\ref{m3}`, Theorem `\ref{m4}`,
Proposition `\ref{p2}`, and Theorem `\ref{m9}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_13291

open Filter Finset Function Set GreedyBasis
open scoped Topology

section Helpers

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma le_sInf_mul_of_mem {S : Set ℝ} (hne : S.Nonempty)
    {a u : ℝ} (hu : 0 ≤ u) (hle : ∀ C ∈ S, a ≤ C * u) : a ≤ sInf S * u := by
  rcases eq_or_lt_of_le hu with rfl | hupos
  · have ha : a ≤ 0 := by obtain ⟨C, hC⟩ := hne; simpa using hle C hC
    simpa using ha
  · exact (div_le_iff₀ hupos).mp (le_csInf hne fun C hC ↦ (div_le_iff₀ hupos).mpr (hle C hC))

private lemma indicatorSum_eq_on {b : BiorthogonalBasis 𝕜 X} {ε ε' : ℕ → 𝕜} {A : Finset ℕ}
    (h : ∀ n ∈ A, ε n = ε' n) : b.indicatorSum ε A = b.indicatorSum ε' A := by
  rw [b.indicatorSum_def, b.indicatorSum_def]
  exact Finset.sum_congr rfl fun n hn ↦ by rw [h n hn]

/-- Applying `IsRPSLCWith` with signs `IsUnitSignOn` restricted to `A` and `B`. -/
theorem IsRPSLCWith.indicatorSum_le_of_unitSignOn {b : BiorthogonalBasis 𝕜 X} {lam C : ℝ}
    (h : IsRPSLCWith b lam C) {x : X} {ε δ : ℕ → 𝕜} {A B : Finset ℕ}
    (hx : b.coordSupNorm x ≤ 1) (hε : IsUnitSignOn ε A) (hδ : IsUnitSignOn δ B)
    (hcard : (lam - 1) * (natIntervalSpan A : ℝ) + (A.card : ℝ) ≤ (B.card : ℝ))
    (hBsupp : Disjoint (B : Set ℕ) (b.support x)) (hBA : FinsetLt B A)
    (hsur : Surrounds b x A) :
    ‖x + b.indicatorSum ε A‖ ≤ C * ‖x + b.indicatorSum δ B‖ := by
  classical
  let ε' : ℕ → 𝕜 := fun n ↦ if n ∈ A then ε n else 1
  let δ' : ℕ → 𝕜 := fun n ↦ if n ∈ B then δ n else 1
  have hε' : IsUnitSign ε' := (isUnitSign_iff ε').mpr fun n ↦ by
    dsimp [ε']; split_ifs with hn; exacts [(isUnitSignOn_iff ε A).mp hε n hn, norm_one]
  have hδ' : IsUnitSign δ' := (isUnitSign_iff δ').mpr fun n ↦ by
    dsimp [δ']; split_ifs with hn; exacts [(isUnitSignOn_iff δ B).mp hδ n hn, norm_one]
  have h1 := ((isRPSLCWith_iff b lam C).mp h).2 x ε' δ' A B hx hε' hδ' hcard hBsupp hBA hsur
  rwa [indicatorSum_eq_on (ε := ε') (ε' := ε) fun n hn ↦ by simp [ε', hn],
    indicatorSum_eq_on (ε := δ') (ε' := δ) fun n hn ↦ by simp [δ', hn]] at h1

/-- Optimal constant attainment for `enlargedRPGIIConst`. -/
theorem isEnlargedRPGIIWith_enlargedRPGIIConst {b : BiorthogonalBasis 𝕜 X} {lam : ℝ}
    (h : IsEnlargedRPGII b lam) : IsEnlargedRPGIIWith b lam (enlargedRPGIIConst b lam) := by
  rw [isEnlargedRPGIIWith_iff, enlargedRPGIIConst_def]
  have hne : {C | IsEnlargedRPGIIWith b lam C}.Nonempty := (isEnlargedRPGII_iff b lam).mp h
  have h1 : ∀ C ∈ {C | IsEnlargedRPGIIWith b lam C}, 1 ≤ C :=
    fun C hC ↦ ((isEnlargedRPGIIWith_iff b lam C).mp hC).1
  refine ⟨le_csInf hne h1, fun x m Λ hΛcard hΛ ↦ ?_⟩
  exact le_sInf_mul_of_mem hne (revIntervalError_nonneg b Λ m x) fun C hC ↦
    ((isEnlargedRPGIIWith_iff b lam C).mp hC).2 x m Λ hΛcard hΛ

/-- Optimal constant attainment for `rpslcConst`. -/
theorem isRPSLCWith_rpslcConst {b : BiorthogonalBasis 𝕜 X} {lam : ℝ}
    (h : IsRPSLC b lam) : IsRPSLCWith b lam (rpslcConst b lam) := by
  rw [isRPSLCWith_iff, rpslcConst_def]
  have hne : {C | IsRPSLCWith b lam C}.Nonempty := (isRPSLC_iff b lam).mp h
  have h1 : ∀ C ∈ {C | IsRPSLCWith b lam C}, 1 ≤ C :=
    fun C hC ↦ ((isRPSLCWith_iff b lam C).mp hC).1
  refine ⟨le_csInf hne h1, fun x ε δ A B hx hε hδ hcard hBsupp hBA hsur ↦ ?_⟩
  exact le_sInf_mul_of_mem hne (norm_nonneg _) fun C hC ↦
    ((isRPSLCWith_iff b lam C).mp hC).2 x ε δ A B hx hε hδ hcard hBsupp hBA hsur

end Helpers

/-! ### Proposition `\ref{p1}`: Reformulation of `(\lambda, RPSLC)` via `\eqref{e6}` -/

section Prop1

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- **Proposition `\ref{p1}`**: a basis `b` is `C`-`(λ, RPSLC)` if and only if
`‖x‖ ≤ C * ‖x - P_A x + 1_{ε B}‖` for all `x, ε, A, B` satisfying `\eqref{e6}`. -/
theorem isRPSLCWith_iff_sub_proj_bound (b : BiorthogonalBasis 𝕜 X) (lam C : ℝ) :
    IsRPSLCWith b lam C ↔
      ∀ (x : X) (ε : ℕ → 𝕜) (A B : Finset ℕ),
        b.coordSupNorm x ≤ 1 → IsUnitSign ε →
        (lam - 1) * (natIntervalSpan A : ℝ) + (A.card : ℝ) ≤ (B.card : ℝ) →
        Disjoint (B : Set ℕ) (b.support (x - b.proj A x)) →
        FinsetLt B A → Surrounds b (x - b.proj A x) A →
        ‖x‖ ≤ C * ‖x - b.proj A x + b.indicatorSum ε B‖ := by
  classical
  constructor
  · intro hrps x ε A B hx hε hcard hBsupp hBA hsur
    have hsplit : x = (x - b.proj A x) + ∑ n ∈ A, b.coord n x • b n := by
      rw [← b.proj_def A x]; abel
    have hc : ∀ n ∈ A, ‖b.coord n x‖ ≤ 1 := fun n _ ↦
      (b.norm_coord_le_coordSupNorm x n).trans hx
    obtain ⟨δ, hδ, hconv⟩ := b.norm_add_sum_le_exists_unitSign (x - b.proj A x)
      zero_le_one A (fun n ↦ b.coord n x) hc
    rw [RCLike.ofReal_one, one_smul] at hconv
    have hsup : b.coordSupNorm (x - b.proj A x) ≤ 1 :=
      (b.coordSupNorm_sub_proj_le A x).trans hx
    have hstep := hrps.indicatorSum_le_of_unitSignOn hsup hδ (hε.isUnitSignOn B) hcard
      hBsupp hBA hsur
    exact (congrArg norm hsplit).trans_le (hconv.trans hstep)
  · intro h
    have hC1 : 1 ≤ C := by
      have h0sup : b.coordSupNorm (b 0) ≤ 1 := b.coordSupNorm_le_iff.mpr fun n ↦ by
        have hbn : b 0 = b.unsignedIndicatorSum {0} := by simp [b.unsignedIndicatorSum_def]
        rw [hbn, b.coord_unsignedIndicatorSum]; split_ifs <;> simp
      have h0le := h (b 0) (fun _ ↦ 1) ∅ ∅ h0sup isUnitSign_const_one (by simp)
        (by simp) ((finsetLt_iff ∅ ∅).mpr fun _ h' ↦ by simp at h') (surrounds_empty b _)
      rw [b.proj_empty, sub_zero, b.indicatorSum_empty, add_zero] at h0le
      have hpos : 0 < ‖b 0‖ := b.norm_basis_pos 0
      nlinarith
    refine (isRPSLCWith_iff b lam C).mpr ⟨hC1, fun x ε δ A B hx hε hδ hcard hBsupp hBA hsur ↦ ?_⟩
    let y : X := x + b.indicatorSum ε A
    have hAsupp : Disjoint (A : Set ℕ) (b.support x) := hsur.disjoint_support
    have hprojAx : b.proj A x = 0 := b.proj_eq_zero_of_disjoint_support hAsupp
    have hy_sub : y - b.proj A y = x := by
      dsimp only [y]
      rw [b.proj_add, hprojAx, zero_add, b.proj_indicatorSum, Finset.inter_self]; abel
    have hysup : b.coordSupNorm y ≤ 1 := b.coordSupNorm_le_iff.mpr fun n ↦ by
      dsimp only [y]; rw [map_add, b.coord_indicatorSum]
      split_ifs with hn
      · rw [b.disjoint_coe_support_iff.mp hAsupp n hn, zero_add]
        exact ((isUnitSign_iff ε).mp hε n).le
      · rw [add_zero]; exact (b.norm_coord_le_coordSupNorm x n).trans hx
    have hbound := h y δ A B hysup hδ hcard (hy_sub ▸ hBsupp) hBA (hy_sub ▸ hsur)
    rwa [hy_sub] at hbound

/-- **Proposition `\ref{p1}`** specialized to the optimal `(λ, RPSLC)` constant `Δ_{λ, rpl}`. -/
theorem isRPSLCWith_rpslcConst_iff_sub_proj_bound (b : BiorthogonalBasis 𝕜 X) (lam : ℝ) :
    IsRPSLCWith b lam (rpslcConst b lam) ↔
      ∀ (x : X) (ε : ℕ → 𝕜) (A B : Finset ℕ),
        b.coordSupNorm x ≤ 1 → IsUnitSign ε →
        (lam - 1) * (natIntervalSpan A : ℝ) + (A.card : ℝ) ≤ (B.card : ℝ) →
        Disjoint (B : Set ℕ) (b.support (x - b.proj A x)) →
        FinsetLt B A → Surrounds b (x - b.proj A x) A →
        ‖x‖ ≤ rpslcConst b lam * ‖x - b.proj A x + b.indicatorSum ε B‖ :=
  isRPSLCWith_iff_sub_proj_bound b lam (rpslcConst b lam)

end Prop1

/-! ### Theorem `\ref{m4}`: Quantitative equivalence between `(λ, RPGII)` and `(λ, RPSLC)` -/

section TheoremM4

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma isGreedySet_add_disjoint_unitSigns {b : BiorthogonalBasis 𝕜 X} {x : X}
    {ε δ : ℕ → 𝕜} {A B D : Finset ℕ} (hx : b.coordSupNorm x ≤ 1)
    (hε : IsUnitSign ε) (hδ : IsUnitSign δ)
    (hdisjAB : Disjoint A B) (hdisjAD : Disjoint A D) (hdisjBD : Disjoint B D)
    (hAx : Disjoint (A : Set ℕ) (b.support x))
    (hBx : Disjoint (B : Set ℕ) (b.support x))
    (hDx : Disjoint (D : Set ℕ) (b.support x)) :
    let y : X := x + b.indicatorSum ε A + b.indicatorSum δ B + b.unsignedIndicatorSum D
    ∀ {Λ : Finset ℕ}, Λ ⊆ B ∪ D → b.IsGreedySet y Λ := by
  classical
  intro y Λ hΛ
  have hcoord : ∀ n : ℕ, ‖b.coord n y‖ =
      if n ∈ A ∨ n ∈ B ∨ n ∈ D then 1 else ‖b.coord n x‖ := fun n ↦ by
    dsimp only [y]
    rw [map_add, map_add, map_add, b.coord_indicatorSum, b.coord_indicatorSum,
      b.coord_unsignedIndicatorSum]
    by_cases hnA : n ∈ A
    · have hnB : n ∉ B := Finset.disjoint_left.mp hdisjAB hnA
      have hnD : n ∉ D := Finset.disjoint_left.mp hdisjAD hnA
      have hnx : b.coord n x = 0 := b.disjoint_coe_support_iff.mp hAx n hnA
      simp [hnA, hnB, hnD, hnx, (isUnitSign_iff ε).mp hε n]
    · by_cases hnB : n ∈ B
      · have hnD : n ∉ D := Finset.disjoint_left.mp hdisjBD hnB
        have hnx : b.coord n x = 0 := b.disjoint_coe_support_iff.mp hBx n hnB
        simp [hnA, hnB, hnD, hnx, (isUnitSign_iff δ).mp hδ n]
      · by_cases hnD : n ∈ D
        · have hnx : b.coord n x = 0 := b.disjoint_coe_support_iff.mp hDx n hnD
          simp [hnA, hnB, hnD, hnx]
        · simp [hnA, hnB, hnD]
  refine (b.isGreedySet_iff y Λ).mpr fun n hn k hk ↦ ?_
  have hnBD : n ∈ B ∪ D := hΛ hn
  have hn_norm : ‖b.coord n y‖ = 1 := by
    rw [hcoord n]
    rcases Finset.mem_union.mp hnBD with hnB | hnD
    · simp [hnB]
    · simp [hnD]
  rw [hn_norm, hcoord k]
  split_ifs
  · exact le_rfl
  · exact (b.norm_coord_le_coordSupNorm x k).trans hx

/-- **Theorem `\ref{m4}` (item i)**: every `C`-`(1, RPGII)` basis is `C`-`(1, RPSLC)`. -/
theorem isRPSLCWith_one_of_isEnlargedRPGIIWith_one {b : BiorthogonalBasis 𝕜 X} {C : ℝ}
    (h : IsEnlargedRPGIIWith b 1 C) : IsRPSLCWith b 1 C := by
  classical
  have hC1 : 1 ≤ C := ((isEnlargedRPGIIWith_iff b 1 C).mp h).1
  refine (isRPSLCWith_iff b 1 C).mpr ⟨hC1, fun x ε δ A B hx hε hδ hcard hBx hBA hsur ↦ ?_⟩
  by_cases hAne : A.Nonempty
  · let I : Finset ℕ := Finset.Icc (A.min' hAne) (A.max' hAne)
    let D : Finset ℕ := I \ A
    have hAI : A ⊆ I := fun a ha ↦ Finset.mem_Icc.mpr ⟨Finset.min'_le A a ha, Finset.le_max' A a ha⟩
    have hBI : Disjoint B I := Finset.disjoint_left.mpr fun n hnB hnI ↦ by
      have hlt : n < A.min' hAne :=
        (finsetLt_iff B A).mp hBA n hnB (A.min' hAne) (Finset.min'_mem A hAne)
      have hge : A.min' hAne ≤ n := (Finset.mem_Icc.mp hnI).1
      omega
    have hdisjAB : Disjoint A B := (hBI.mono_right hAI).symm
    have hdisjAD : Disjoint A D := Finset.disjoint_sdiff
    have hdisjBD : Disjoint B D := hBI.mono_right Finset.sdiff_subset
    have hIx : Disjoint (I : Set ℕ) (b.support x) := b.disjoint_coe_support_iff.mpr fun n hn ↦
      (surrounds_iff b x A).mp hsur hAne n (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2
    have hAx : Disjoint (A : Set ℕ) (b.support x) := hIx.mono_left (Finset.coe_subset.mpr hAI)
    have hDx : Disjoint (D : Set ℕ) (b.support x) :=
      hIx.mono_left (Finset.coe_subset.mpr Finset.sdiff_subset)
    let y : X := x + b.indicatorSum ε A + b.indicatorSum δ B + b.unsignedIndicatorSum D
    have hBD_greedy : b.IsGreedySet y (B ∪ D) :=
      isGreedySet_add_disjoint_unitSigns hx hε hδ hdisjAB hdisjAD hdisjBD hAx hBx hDx
        Finset.Subset.rfl
    have hI_eq : I = A ∪ D := (Finset.union_sdiff_of_subset hAI).symm
    have hcard_le : I.card ≤ (B ∪ D).card := by
      have hAcard : (A.card : ℝ) ≤ (B.card : ℝ) := by simpa using hcard
      have hAcard' : A.card ≤ B.card := Nat.cast_le.mp hAcard
      rw [hI_eq, Finset.card_union_of_disjoint hdisjAD, Finset.card_union_of_disjoint hdisjBD]
      omega
    have hIne : I.Nonempty := ⟨A.min' hAne, hAI (Finset.min'_mem A hAne)⟩
    have hImax : I.max' hIne = A.max' hAne :=
      le_antisymm (Finset.max'_le I hIne _ fun n hn ↦ (Finset.mem_Icc.mp hn).2)
        (Finset.le_max' I _ (hAI (Finset.max'_mem A hAne)))
    have hBD_max : FinsetLeMax (B ∪ D) I := (finsetLeMax_iff (B ∪ D) I).mpr fun hIne' n hn ↦ by
      have heq : I.max' hIne' = I.max' hIne := rfl
      rw [heq, hImax]
      rcases Finset.mem_union.mp hn with hnB | hnD
      · exact ((finsetLt_iff B A).mp hBA n hnB (A.max' hAne) (Finset.max'_mem A hAne)).le
      · exact (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hnD).1).2
    have hproj_BD : b.proj (B ∪ D) y = b.indicatorSum δ B + b.unsignedIndicatorSum D := by
      have hp1 : b.proj (B ∪ D) x = 0 := b.proj_eq_zero_of_disjoint_support
        (by rw [Finset.coe_union, Set.disjoint_union_left]; exact ⟨hBx, hDx⟩)
      have hp2 : b.proj (B ∪ D) (b.indicatorSum ε A) = 0 := by
        rw [b.proj_indicatorSum, Finset.disjoint_iff_inter_eq_empty.mp
            (Finset.disjoint_union_left.mpr ⟨hdisjAB.symm, hdisjAD.symm⟩),
          b.indicatorSum_empty]
      have hp3 : b.proj (B ∪ D) (b.indicatorSum δ B) = b.indicatorSum δ B := by
        rw [b.proj_indicatorSum, Finset.inter_eq_right.mpr Finset.subset_union_left]
      have hp4 : b.proj (B ∪ D) (b.unsignedIndicatorSum D) = b.unsignedIndicatorSum D := by
        rw [← b.indicatorSum_const_one, b.proj_indicatorSum,
          Finset.inter_eq_right.mpr Finset.subset_union_right, b.indicatorSum_const_one]
      dsimp only [y]
      rw [b.proj_add, b.proj_add, b.proj_add, hp1, hp2, hp3, hp4, zero_add, zero_add]
    have hproj_I : b.proj I y = b.indicatorSum ε A + b.unsignedIndicatorSum D := by
      have hp1 : b.proj I x = 0 := b.proj_eq_zero_of_disjoint_support hIx
      have hp2 : b.proj I (b.indicatorSum ε A) = b.indicatorSum ε A := by
        rw [b.proj_indicatorSum, Finset.inter_eq_right.mpr hAI]
      have hp3 : b.proj I (b.indicatorSum δ B) = 0 := by
        rw [b.proj_indicatorSum, Finset.disjoint_iff_inter_eq_empty.mp hBI.symm,
          b.indicatorSum_empty]
      have hp4 : b.proj I (b.unsignedIndicatorSum D) = b.unsignedIndicatorSum D := by
        rw [← b.indicatorSum_const_one, b.proj_indicatorSum,
          Finset.inter_eq_right.mpr Finset.sdiff_subset, b.indicatorSum_const_one]
      dsimp only [y]
      rw [b.proj_add, b.proj_add, b.proj_add, hp1, hp2, hp3, hp4, zero_add, add_zero]
    have hy_sub_BD : y - b.proj (B ∪ D) y = x + b.indicatorSum ε A := by
      rw [hproj_BD]; dsimp only [y]; abel
    have hy_sub_I : y - b.proj I y = x + b.indicatorSum δ B := by
      rw [hproj_I]; dsimp only [y]; abel
    have hceil : (B ∪ D).card = Nat.ceil ((1 : ℝ) * ((B ∪ D).card : ℕ)) := by simp
    have h1 := ((isEnlargedRPGIIWith_iff b 1 C).mp h).2 y (B ∪ D).card (B ∪ D) hceil hBD_greedy
    have h2 := revIntervalError_le_of_admissible b (A := B ∪ D) (m := (B ∪ D).card) y
      (Or.inr ⟨isNatInterval_Icc _ _, hBD_max⟩) hcard_le
    rw [hy_sub_BD] at h1; rw [hy_sub_I] at h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (zero_le_one.trans hC1))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hAne, b.indicatorSum_empty, add_zero]
    let y : X := x + b.indicatorSum δ B
    have hBg : b.IsGreedySet y B := by
      have hD : Disjoint ((∅ : Finset ℕ) : Set ℕ) (b.support x) := by simp
      simpa [y] using isGreedySet_add_disjoint_unitSigns (A := ∅) (B := B) (D := ∅)
        hx hε hδ (by simp) (by simp) (by simp) hD hBx hD (Λ := B) Finset.subset_union_left
    have hy_sub_B : y - b.proj B y = x := by
      have hprojBx : b.proj B x = 0 := b.proj_eq_zero_of_disjoint_support hBx
      dsimp only [y]; rw [b.proj_add, hprojBx, zero_add, b.proj_indicatorSum, Finset.inter_self]
      abel
    have hceil : B.card = Nat.ceil ((1 : ℝ) * (B.card : ℕ)) := by simp
    have h1 := ((isEnlargedRPGIIWith_iff b 1 C).mp h).2 y B.card B hceil hBg
    have h2 := revIntervalError_le_norm b B B.card y
    rw [hy_sub_B] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (zero_le_one.trans hC1))

/-- **Theorem `\ref{m4}` (item ii)**: if `b` is `C_ℓ`-suppression quasi-greedy and
`C`-`(λ, RPGII)`, then `b` is `(C_ℓ * C)`-`(λ, RPSLC)` (holds for all `λ : ℝ`). -/
theorem isRPSLCWith_of_isEnlargedRPGIIWith {b : BiorthogonalBasis 𝕜 X} {lam C_ℓ C : ℝ}
    (hℓ : b.IsSuppressionQuasiGreedyWith C_ℓ) (h : IsEnlargedRPGIIWith b lam C) :
    IsRPSLCWith b lam (C_ℓ * C) := by
  classical
  have hCℓ1 : 1 ≤ C_ℓ := hℓ.one_le
  have hC1 : 1 ≤ C := ((isEnlargedRPGIIWith_iff b lam C).mp h).1
  refine (isRPSLCWith_iff b lam (C_ℓ * C)).mpr ⟨by nlinarith,
    fun x ε δ A B hx hε hδ hcard hBx hBA hsur ↦ ?_⟩
  by_cases hAne : A.Nonempty
  · let I : Finset ℕ := Finset.Icc (A.min' hAne) (A.max' hAne)
    let D : Finset ℕ := I \ A
    have hAI : A ⊆ I := fun a ha ↦ Finset.mem_Icc.mpr ⟨Finset.min'_le A a ha, Finset.le_max' A a ha⟩
    have hBI : Disjoint B I := Finset.disjoint_left.mpr fun n hnB hnI ↦ by
      have hlt : n < A.min' hAne :=
        (finsetLt_iff B A).mp hBA n hnB (A.min' hAne) (Finset.min'_mem A hAne)
      have hge : A.min' hAne ≤ n := (Finset.mem_Icc.mp hnI).1
      omega
    have hdisjAB : Disjoint A B := (hBI.mono_right hAI).symm
    have hdisjAD : Disjoint A D := Finset.disjoint_sdiff
    have hdisjBD : Disjoint B D := hBI.mono_right Finset.sdiff_subset
    have hIx : Disjoint (I : Set ℕ) (b.support x) := b.disjoint_coe_support_iff.mpr fun n hn ↦
      (surrounds_iff b x A).mp hsur hAne n (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2
    have hAx : Disjoint (A : Set ℕ) (b.support x) := hIx.mono_left (Finset.coe_subset.mpr hAI)
    have hDx : Disjoint (D : Set ℕ) (b.support x) :=
      hIx.mono_left (Finset.coe_subset.mpr Finset.sdiff_subset)
    let y : X := x + b.indicatorSum ε A + b.indicatorSum δ B + b.unsignedIndicatorSum D
    have hI_eq : I = A ∪ D := (Finset.union_sdiff_of_subset hAI).symm
    have hIcard : I.card = natIntervalSpan A := by
      rw [natIntervalSpan_of_nonempty hAne, Nat.card_Icc]
      have hle : A.min' hAne ≤ A.max' hAne := Finset.min'_le A _ (Finset.max'_mem A hAne)
      omega
    have hDcard : (D.card : ℝ) = (natIntervalSpan A : ℝ) - (A.card : ℝ) := by
      have hsum : A.card + D.card = I.card := by rw [hI_eq, Finset.card_union_of_disjoint hdisjAD]
      have hle : A.card ≤ I.card := Finset.card_le_card hAI
      rw [← hIcard]; have : D.card = I.card - A.card := by omega
      rw [this, Nat.cast_sub hle]
    have hceil_le : Nat.ceil (lam * (natIntervalSpan A : ℝ)) ≤ (B ∪ D).card := by
      rw [Finset.card_union_of_disjoint hdisjBD]
      apply Nat.ceil_le.mpr
      push_cast; rw [hDcard]; linarith
    obtain ⟨Λ, hΛBD, hΛcard⟩ := Finset.exists_subset_card_eq hceil_le
    have hΛ_greedy : b.IsGreedySet y Λ :=
      isGreedySet_add_disjoint_unitSigns hx hε hδ hdisjAB hdisjAD hdisjBD hAx hBx hDx hΛBD
    have hBD_sdiff_greedy : b.IsGreedySet (y - b.proj Λ y) ((B ∪ D) \ Λ) :=
      b.isGreedySet_sub_proj_sdiff
        (isGreedySet_add_disjoint_unitSigns hx hε hδ hdisjAB hdisjAD hdisjBD hAx hBx hDx
          Finset.Subset.rfl) Λ
    have hproj_BD : b.proj (B ∪ D) y = b.indicatorSum δ B + b.unsignedIndicatorSum D := by
      have hp1 : b.proj (B ∪ D) x = 0 := b.proj_eq_zero_of_disjoint_support
        (by rw [Finset.coe_union, Set.disjoint_union_left]; exact ⟨hBx, hDx⟩)
      have hp2 : b.proj (B ∪ D) (b.indicatorSum ε A) = 0 := by
        rw [b.proj_indicatorSum, Finset.disjoint_iff_inter_eq_empty.mp
            (Finset.disjoint_union_left.mpr ⟨hdisjAB.symm, hdisjAD.symm⟩),
          b.indicatorSum_empty]
      have hp3 : b.proj (B ∪ D) (b.indicatorSum δ B) = b.indicatorSum δ B := by
        rw [b.proj_indicatorSum, Finset.inter_eq_right.mpr Finset.subset_union_left]
      have hp4 : b.proj (B ∪ D) (b.unsignedIndicatorSum D) = b.unsignedIndicatorSum D := by
        rw [← b.indicatorSum_const_one, b.proj_indicatorSum,
          Finset.inter_eq_right.mpr Finset.subset_union_right, b.indicatorSum_const_one]
      dsimp only [y]
      rw [b.proj_add, b.proj_add, b.proj_add, hp1, hp2, hp3, hp4, zero_add, zero_add]
    have hproj_I : b.proj I y = b.indicatorSum ε A + b.unsignedIndicatorSum D := by
      have hp1 : b.proj I x = 0 := b.proj_eq_zero_of_disjoint_support hIx
      have hp2 : b.proj I (b.indicatorSum ε A) = b.indicatorSum ε A := by
        rw [b.proj_indicatorSum, Finset.inter_eq_right.mpr hAI]
      have hp3 : b.proj I (b.indicatorSum δ B) = 0 := by
        rw [b.proj_indicatorSum, Finset.disjoint_iff_inter_eq_empty.mp hBI.symm,
          b.indicatorSum_empty]
      have hp4 : b.proj I (b.unsignedIndicatorSum D) = b.unsignedIndicatorSum D := by
        rw [← b.indicatorSum_const_one, b.proj_indicatorSum,
          Finset.inter_eq_right.mpr Finset.sdiff_subset, b.indicatorSum_const_one]
      dsimp only [y]
      rw [b.proj_add, b.proj_add, b.proj_add, hp1, hp2, hp3, hp4, zero_add, add_zero]
    have hy_sub_BD : y - b.proj (B ∪ D) y = x + b.indicatorSum ε A := by
      rw [hproj_BD]; dsimp only [y]; abel
    have hy_sub_I : y - b.proj I y = x + b.indicatorSum δ B := by
      rw [hproj_I]; dsimp only [y]; abel
    have hdiff_eq :
        (y - b.proj Λ y) - b.proj ((B ∪ D) \ Λ) (y - b.proj Λ y) = y - b.proj (B ∪ D) y := by
      rw [b.proj_sub_proj_apply]
      have hsdiff : ((B ∪ D) \ Λ) \ Λ = (B ∪ D) \ Λ := by ext n; simp
      rw [hsdiff, ← b.proj_sub_proj hΛBD y]; abel
    have hstep1 : ‖x + b.indicatorSum ε A‖ ≤ C_ℓ * ‖y - b.proj Λ y‖ := by
      rw [← hy_sub_BD, ← hdiff_eq]
      exact ((b.isSuppressionQuasiGreedyWith_iff C_ℓ).mp hℓ).2 _ _ hBD_sdiff_greedy
    have hstep2 : ‖y - b.proj Λ y‖ ≤ C * revIntervalError b Λ (natIntervalSpan A) y :=
      ((isEnlargedRPGIIWith_iff b lam C).mp h).2 y (natIntervalSpan A) Λ hΛcard hΛ_greedy
    have hIne : I.Nonempty := ⟨A.min' hAne, hAI (Finset.min'_mem A hAne)⟩
    have hImax : I.max' hIne = A.max' hAne :=
      le_antisymm (Finset.max'_le I hIne _ fun n hn ↦ (Finset.mem_Icc.mp hn).2)
        (Finset.le_max' I _ (hAI (Finset.max'_mem A hAne)))
    have hΛmax : FinsetLeMax Λ I := (finsetLeMax_iff Λ I).mpr fun hIne' n hn ↦ by
      have heq : I.max' hIne' = I.max' hIne := rfl
      rw [heq, hImax]
      rcases Finset.mem_union.mp (hΛBD hn) with hnB | hnD
      · exact ((finsetLt_iff B A).mp hBA n hnB (A.max' hAne) (Finset.max'_mem A hAne)).le
      · exact (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hnD).1).2
    have hstep3 : revIntervalError b Λ (natIntervalSpan A) y ≤ ‖x + b.indicatorSum δ B‖ := by
      rw [← hy_sub_I]
      exact revIntervalError_le_of_admissible b y (Or.inr ⟨isNatInterval_Icc _ _, hΛmax⟩) hIcard.le
    calc ‖x + b.indicatorSum ε A‖ ≤ C_ℓ * ‖y - b.proj Λ y‖ := hstep1
      _ ≤ C_ℓ * (C * revIntervalError b Λ (natIntervalSpan A) y) :=
          mul_le_mul_of_nonneg_left hstep2 (zero_le_one.trans hCℓ1)
      _ ≤ C_ℓ * (C * ‖x + b.indicatorSum δ B‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep3 (zero_le_one.trans hC1))
            (zero_le_one.trans hCℓ1)
      _ = (C_ℓ * C) * ‖x + b.indicatorSum δ B‖ := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hAne, b.indicatorSum_empty, add_zero]
    let y : X := x + b.indicatorSum δ B
    have hBg : b.IsGreedySet y B := by
      have hD : Disjoint ((∅ : Finset ℕ) : Set ℕ) (b.support x) := by simp
      simpa [y] using isGreedySet_add_disjoint_unitSigns (A := ∅) (B := B) (D := ∅)
        hx hε hδ (by simp) (by simp) (by simp) hD hBx hD (Λ := B) Finset.subset_union_left
    have hy_sub_B : y - b.proj B y = x := by
      have hprojBx : b.proj B x = 0 := b.proj_eq_zero_of_disjoint_support hBx
      dsimp only [y]; rw [b.proj_add, hprojBx, zero_add, b.proj_indicatorSum, Finset.inter_self]
      abel
    have h1 := ((b.isSuppressionQuasiGreedyWith_iff C_ℓ).mp hℓ).2 y B hBg
    rw [hy_sub_B] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (zero_le_one.trans hCℓ1) hC1)
      (norm_nonneg _))

/-- **Theorem `\ref{m4}` (item iii)**: if `b` is `C_ℓ`-suppression quasi-greedy and
`Δ`-`(λ, RPSLC)` (`1 ≤ λ`), then `b` is `(C_ℓ * Δ)`-`(λ, RPGII)`. -/
theorem isEnlargedRPGIIWith_of_isRPSLCWith {b : BiorthogonalBasis 𝕜 X} {lam C_ℓ Δ : ℝ}
    (hlam : 1 ≤ lam) (hℓ : b.IsSuppressionQuasiGreedyWith C_ℓ) (h : IsRPSLCWith b lam Δ) :
    IsEnlargedRPGIIWith b lam (C_ℓ * Δ) := by
  classical
  have hCℓ1 : 1 ≤ C_ℓ := hℓ.one_le
  have hΔ1 : 1 ≤ Δ := ((isRPSLCWith_iff b lam Δ).mp h).1
  have hCℓΔ1 : 1 ≤ C_ℓ * Δ := by nlinarith
  refine (isEnlargedRPGIIWith_iff b lam (C_ℓ * Δ)).mpr ⟨hCℓΔ1,
    fun x m Λ hΛcard hΛ ↦ ?_⟩
  rw [← div_le_iff₀' (lt_of_lt_of_le zero_lt_one hCℓΔ1)]
  refine le_revIntervalError_of_forall b fun I hadm hIcard ↦ ?_
  rw [div_le_iff₀' (lt_of_lt_of_le zero_lt_one hCℓΔ1)]
  rcases hadm with rfl | ⟨hIint, hImax⟩
  · rw [b.proj_empty, sub_zero]
    exact (((b.isSuppressionQuasiGreedyWith_iff C_ℓ).mp hℓ).2 x Λ hΛ).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (zero_le_one.trans hCℓ1) hΔ1)
        (norm_nonneg x))
  · by_cases hIne : I.Nonempty
    · have hmpos : 1 ≤ m := (Nat.succ_le_of_lt (Finset.card_pos.mpr hIne)).trans hIcard
      have hΛpos : 1 ≤ Λ.card := by
        rw [hΛcard]
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hmpos
        exact Nat.ceil_pos.mpr (by nlinarith)
      have hΛne : Λ.Nonempty := Finset.card_pos.mp hΛpos
      obtain ⟨n₀, hn₀, hmin⟩ := Finset.exists_min_image Λ (fun n ↦ ‖b.coord n x‖) hΛne
      let α : ℝ := ‖b.coord n₀ x‖
      have hα_nn : 0 ≤ α := norm_nonneg _
      have hα_le_Λ : ∀ n ∈ Λ, α ≤ ‖b.coord n x‖ := hmin
      have hsup_le_α : b.coordSupNorm (x - b.proj Λ x) ≤ α := b.coordSupNorm_le_iff.mpr fun k ↦ by
        rw [b.coord_sub_proj]; split_ifs with hkΛ
        · rw [norm_zero]; exact hα_nn
        · exact (b.isGreedySet_iff x Λ).mp hΛ n₀ hn₀ k hkΛ
      rcases eq_or_lt_of_le hα_nn with hα0 | hαpos
      · have hIΛ_zero : b.proj (I \ Λ) x = 0 := b.proj_def (I \ Λ) x ▸
          Finset.sum_eq_zero fun n hn ↦ by
            have hn_not_Λ : n ∉ Λ := (Finset.mem_sdiff.mp hn).2
            have hle : ‖b.coord n x‖ ≤ 0 := hα0 ▸ (b.isGreedySet_iff x Λ).mp hΛ n₀ hn₀ n hn_not_Λ
            rw [norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)), zero_smul]
        have hsplit : x - b.proj Λ x = (x - b.proj I x) - b.proj (Λ \ I) (x - b.proj I x) := by
          have hsdiff : (Λ \ I) \ I = Λ \ I := by ext n; simp
          rw [b.proj_sub_proj_apply, hsdiff]
          have h1 : b.proj I x = b.proj (I \ Λ) x + b.proj (I ∩ Λ) x := by
            rw [b.proj_def, b.proj_def, b.proj_def,
              ← Finset.sum_union (Finset.disjoint_sdiff_inter I Λ), Finset.sdiff_union_inter]
          have h2 : b.proj Λ x = b.proj (Λ \ I) x + b.proj (I ∩ Λ) x := by
            rw [b.proj_def, b.proj_def, b.proj_def, Finset.inter_comm I Λ,
              ← Finset.sum_union (Finset.disjoint_sdiff_inter Λ I), Finset.sdiff_union_inter]
          rw [h1, h2, hIΛ_zero, zero_add]; abel
        have hΛI_greedy : b.IsGreedySet (x - b.proj I x) (Λ \ I) :=
          b.isGreedySet_sub_proj_sdiff hΛ I
        have h1 := ((b.isSuppressionQuasiGreedyWith_iff C_ℓ).mp hℓ).2 _ _ hΛI_greedy
        rw [← hsplit] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right (zero_le_one.trans hCℓ1) hΔ1) (norm_nonneg _))
      · let A : Finset ℕ := I \ Λ
        let B : Finset ℕ := Λ \ I
        let w : X := ((α⁻¹ : ℝ) : 𝕜) • (x - b.proj Λ x)
        have hwsup : b.coordSupNorm w ≤ 1 := by
          dsimp only [w]
          rw [b.coordSupNorm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hαpos)]
          exact (inv_mul_le_iff₀ hαpos).mpr (by simpa only [mul_one] using hsup_le_α)
        have hBA : FinsetLt B A := (finsetLt_iff B A).mpr fun a ha b' hb' ↦ by
          have haΛ : a ∈ Λ := (Finset.mem_sdiff.mp ha).1
          have haI : a ∉ I := (Finset.mem_sdiff.mp ha).2
          have hbI : b' ∈ I := (Finset.mem_sdiff.mp hb').1
          by_contra hge; push Not at hge
          have hmin_le : I.min' hIne ≤ a := (Finset.min'_le I b' hbI).trans hge
          have hmax_le : a ≤ I.max' hIne := (finsetLeMax_iff Λ I).mp hImax hIne a haΛ
          exact haI ((isNatInterval_iff I).mp hIint (I.min' hIne) (Finset.min'_mem I hIne)
            (I.max' hIne) (Finset.max'_mem I hIne) a hmin_le hmax_le)
        have hspan : natIntervalSpan A ≤ m := by
          by_cases hAne : A.Nonempty
          · rw [natIntervalSpan_of_nonempty hAne]
            have hsub : Finset.Icc (A.min' hAne) (A.max' hAne) ⊆ I := fun n hn ↦
              (isNatInterval_iff I).mp hIint (A.min' hAne)
                (Finset.sdiff_subset (Finset.min'_mem A hAne))
                (A.max' hAne) (Finset.sdiff_subset (Finset.max'_mem A hAne))
                n (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2
            have hle := Finset.card_le_card hsub
            rw [Nat.card_Icc] at hle
            have hminA : A.min' hAne ≤ A.max' hAne := Finset.min'_le A _ (Finset.max'_mem A hAne)
            omega
          · rw [Finset.not_nonempty_iff_eq_empty.mp hAne, natIntervalSpan_empty]
            exact Nat.zero_le m
        have hcard : (lam - 1) * (natIntervalSpan A : ℝ) + (A.card : ℝ) ≤ (B.card : ℝ) := by
          have h1 : (A.card : ℝ) + ((I ∩ Λ).card : ℝ) = (I.card : ℝ) := by
            exact_mod_cast Finset.card_sdiff_add_card_inter I Λ
          have h2 : (B.card : ℝ) + ((Λ ∩ I).card : ℝ) = (Λ.card : ℝ) := by
            exact_mod_cast Finset.card_sdiff_add_card_inter Λ I
          rw [Finset.inter_comm Λ I] at h2
          have hΛ_ge : lam * (m : ℝ) ≤ (Λ.card : ℝ) := hΛcard ▸ Nat.le_ceil _
          have hI_le : (I.card : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hIcard
          have hspan_le : (natIntervalSpan A : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hspan
          have hmul : (lam - 1) * (natIntervalSpan A : ℝ) ≤ (lam - 1) * (m : ℝ) :=
            mul_le_mul_of_nonneg_left hspan_le (sub_nonneg.mpr hlam)
          linarith
        have hw_sub_A : w - b.proj A w =
            ((α⁻¹ : ℝ) : 𝕜) • (x - b.proj Λ x - b.proj A x) := by
          dsimp only [w]
          have hp : b.proj A (x - b.proj Λ x) = b.proj A x := by
            rw [b.proj_sub_proj_apply]
            have : A \ Λ = A := Finset.sdiff_eq_self_iff_disjoint.mpr Finset.disjoint_sdiff.symm
            rw [this]
          rw [b.proj_smul, hp, ← smul_sub]
        have hzero_on_union : ∀ n ∈ Λ ∪ I, b.coord n (w - b.proj A w) = 0 := fun n hn ↦ by
          rw [hw_sub_A, map_smul, smul_eq_mul]
          have hinner : b.coord n (x - b.proj Λ x - b.proj A x) = 0 := by
            rw [map_sub, b.coord_sub_proj, b.coord_proj]
            rcases Finset.mem_union.mp hn with hnΛ | hnI
            · have hnA : n ∉ A := fun h' ↦ (Finset.mem_sdiff.mp h').2 hnΛ
              simp [hnΛ, hnA]
            · by_cases hnΛ : n ∈ Λ
              · have hnA : n ∉ A := fun h' ↦ (Finset.mem_sdiff.mp h').2 hnΛ
                simp [hnΛ, hnA]
              · have hnA : n ∈ A := Finset.mem_sdiff.mpr ⟨hnI, hnΛ⟩
                simp [hnΛ, hnA]
          rw [hinner, mul_zero]
        have hBsupp : Disjoint (B : Set ℕ) (b.support (w - b.proj A w)) :=
          b.disjoint_coe_support_iff.mpr fun n hn ↦
            hzero_on_union n (Finset.mem_union_left I (Finset.sdiff_subset hn))
        have hsur : Surrounds b (w - b.proj A w) A := (surrounds_iff b _ A).mpr
          fun hAne n hmin hnmax ↦ by
            have hnI : n ∈ I := (isNatInterval_iff I).mp hIint
              (A.min' hAne) (Finset.sdiff_subset (Finset.min'_mem A hAne))
              (A.max' hAne) (Finset.sdiff_subset (Finset.max'_mem A hAne)) n hmin hnmax
            exact hzero_on_union n (Finset.mem_union_right Λ hnI)
        let ε : ℕ → 𝕜 := fun n ↦ unitSign (b.coord n x)
        have hε : IsUnitSign ε := (isUnitSign_iff ε).mpr fun n ↦ norm_unitSign _
        have hP1 := (isRPSLCWith_iff_sub_proj_bound b lam Δ).mp h w ε A B
          hwsup hε hcard hBsupp hBA hsur
        have hmul_P1 : ‖x - b.proj Λ x‖ ≤
            Δ * ‖x - b.proj Λ x - b.proj A x + (α : 𝕜) • b.indicatorSum ε B‖ := by
          have hw_norm : ‖w‖ = α⁻¹ * ‖x - b.proj Λ x‖ := by
            dsimp only [w]
            rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hαpos)]
          have hrhs_norm : ‖w - b.proj A w + b.indicatorSum ε B‖ =
              α⁻¹ * ‖x - b.proj Λ x - b.proj A x + (α : 𝕜) • b.indicatorSum ε B‖ := by
            have heq : w - b.proj A w + b.indicatorSum ε B =
                ((α⁻¹ : ℝ) : 𝕜) •
                  (x - b.proj Λ x - b.proj A x + (α : 𝕜) • b.indicatorSum ε B) := by
              rw [hw_sub_A, smul_add, smul_smul, ← RCLike.ofReal_mul, inv_mul_cancel₀ hαpos.ne',
                RCLike.ofReal_one, one_smul]
            rw [heq, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hαpos)]
          rw [hw_norm, hrhs_norm] at hP1
          calc ‖x - b.proj Λ x‖ = α * (α⁻¹ * ‖x - b.proj Λ x‖) := by
                rw [← mul_assoc, mul_inv_cancel₀ hαpos.ne', one_mul]
            _ ≤ α * (Δ * (α⁻¹ *
                  ‖x - b.proj Λ x - b.proj A x + (α : 𝕜) • b.indicatorSum ε B‖)) :=
                mul_le_mul_of_nonneg_left hP1 hαpos.le
            _ = Δ * ‖x - b.proj Λ x - b.proj A x + (α : 𝕜) • b.indicatorSum ε B‖ := by
                rw [mul_left_comm α Δ (α⁻¹ * _), ← mul_assoc α α⁻¹,
                  mul_inv_cancel₀ hαpos.ne', one_mul]
        have htrunc_eq : x - b.proj Λ x - b.proj A x + (α : 𝕜) • b.indicatorSum ε B =
            b.levelTruncation α (x - b.proj I x) B := by
          have h1 : b.proj I x = b.proj A x + b.proj (I ∩ Λ) x := by
            rw [b.proj_def, b.proj_def, b.proj_def,
              ← Finset.sum_union (Finset.disjoint_sdiff_inter I Λ), Finset.sdiff_union_inter]
          have h2 : b.proj Λ x = b.proj B x + b.proj (I ∩ Λ) x := by
            rw [b.proj_def, b.proj_def, b.proj_def, Finset.inter_comm I Λ,
              ← Finset.sum_union (Finset.disjoint_sdiff_inter Λ I), Finset.sdiff_union_inter]
          have hsub_eq : (x - b.proj I x) - b.proj B (x - b.proj I x) =
              x - b.proj Λ x - b.proj A x := by
            rw [b.proj_sub_proj_apply]
            have : B \ I = B := Finset.sdiff_eq_self_iff_disjoint.mpr Finset.disjoint_sdiff.symm
            rw [this, h1, h2]; abel
          have hind_eq : b.indicatorSum (fun n ↦ unitSign (b.coord n (x - b.proj I x))) B =
              b.indicatorSum ε B := indicatorSum_eq_on fun n hn ↦ by
            rw [b.coord_sub_proj, ite_eq_right (Finset.mem_sdiff.mp hn).2]
          rw [b.levelTruncation_def, hind_eq, hsub_eq, add_comm]
        have hB_greedy : b.IsGreedySet (x - b.proj I x) B :=
          b.isGreedySet_sub_proj_sdiff hΛ I
        have hB_ge : ∀ n ∈ B, α ≤ ‖b.coord n (x - b.proj I x)‖ := fun n hn ↦ by
          rw [b.coord_sub_proj, ite_eq_right (Finset.mem_sdiff.mp hn).2]
          exact hα_le_Λ n (Finset.mem_sdiff.mp hn).1
        have htrunc_le := hℓ.norm_levelTruncation_le_of_isGreedySet hαpos.le (x - b.proj I x)
          hB_greedy hB_ge
        rw [htrunc_eq] at hmul_P1
        calc ‖x - b.proj Λ x‖ ≤ Δ * ‖b.levelTruncation α (x - b.proj I x) B‖ := hmul_P1
          _ ≤ Δ * (C_ℓ * ‖x - b.proj I x‖) :=
              mul_le_mul_of_nonneg_left htrunc_le (zero_le_one.trans hΔ1)
          _ = (C_ℓ * Δ) * ‖x - b.proj I x‖ := by ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hIne, b.proj_empty, sub_zero]
      exact (((b.isSuppressionQuasiGreedyWith_iff C_ℓ).mp hℓ).2 x Λ hΛ).trans
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (zero_le_one.trans hCℓ1) hΔ1)
          (norm_nonneg x))

/-- Optimal-constant corollary of **Theorem `\ref{m4}` (item i)**: `Δ_{1, rpl} ≤ C_{1, rp}`. -/
theorem rpslcConst_one_le_enlargedRPGIIConst_one {b : BiorthogonalBasis 𝕜 X}
    (h : IsEnlargedRPGII b 1) : rpslcConst b 1 ≤ enlargedRPGIIConst b 1 := by
  rw [rpslcConst_def]
  exact csInf_le ⟨1, fun _ hC ↦ ((isRPSLCWith_iff b 1 _).mp hC).1⟩
    (isRPSLCWith_one_of_isEnlargedRPGIIWith_one (isEnlargedRPGIIWith_enlargedRPGIIConst h))

/-- Optimal-constant corollary of **Theorem `\ref{m4}` (item ii)**:
`Δ_{λ, rpl} ≤ C_ℓ * C_{λ, rp}`. -/
theorem rpslcConst_le_suppressionQuasiGreedyConst_mul_enlargedRPGIIConst
    {b : BiorthogonalBasis 𝕜 X} {lam : ℝ} (hℓ : b.IsSuppressionQuasiGreedy)
    (h : IsEnlargedRPGII b lam) :
    rpslcConst b lam ≤ b.suppressionQuasiGreedyConst * enlargedRPGIIConst b lam := by
  rw [rpslcConst_def]
  exact csInf_le ⟨1, fun _ hC ↦ ((isRPSLCWith_iff b lam _).mp hC).1⟩
    (isRPSLCWith_of_isEnlargedRPGIIWith
      (b.isSuppressionQuasiGreedyWith_suppressionQuasiGreedyConst hℓ)
      (isEnlargedRPGIIWith_enlargedRPGIIConst h))

/-- Optimal-constant corollary of **Theorem `\ref{m4}` (item iii)**:
`C_{λ, rp} ≤ C_ℓ * Δ_{λ, rpl}` for `1 ≤ λ`. -/
theorem enlargedRPGIIConst_le_suppressionQuasiGreedyConst_mul_rpslcConst
    {b : BiorthogonalBasis 𝕜 X} {lam : ℝ} (hlam : 1 ≤ lam) (hℓ : b.IsSuppressionQuasiGreedy)
    (h : IsRPSLC b lam) :
    enlargedRPGIIConst b lam ≤ b.suppressionQuasiGreedyConst * rpslcConst b lam := by
  rw [enlargedRPGIIConst_def]
  exact csInf_le ⟨1, fun _ hC ↦ ((isEnlargedRPGIIWith_iff b lam _).mp hC).1⟩
    (isEnlargedRPGIIWith_of_isRPSLCWith hlam
      (b.isSuppressionQuasiGreedyWith_suppressionQuasiGreedyConst hℓ) (isRPSLCWith_rpslcConst h))

end TheoremM4

/-! ### Theorems `\ref{m3}`, `\ref{m9}`, and Proposition `\ref{p2}` -/

section Characterizations

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- **Theorem `\ref{m3}`**: for `1 ≤ λ`, a basis `b` is `(λ, RPGII)` if and only if it is
quasi-greedy and `(λ, RPSLC)`. -/
theorem isEnlargedRPGII_iff_isQuasiGreedyProj_and_isRPSLC {b : BiorthogonalBasis 𝕜 X} {lam : ℝ}
    (hlam : 1 ≤ lam) :
    IsEnlargedRPGII b lam ↔ b.IsQuasiGreedyProj ∧ IsRPSLC b lam := by
  constructor
  · intro h
    obtain ⟨C, hC⟩ := (isEnlargedRPGII_iff b lam).mp h
    have hC1 : 1 ≤ C := ((isEnlargedRPGIIWith_iff b lam C).mp hC).1
    have hsqg : b.IsSuppressionQuasiGreedy :=
      b.isSuppressionQuasiGreedy_of_enlarged_ceilMul hlam (zero_lt_one.trans_le hC1)
        fun x m Λ hΛcard hΛ ↦ (((isEnlargedRPGIIWith_iff b lam C).mp hC).2 x m Λ hΛcard hΛ).trans
          (mul_le_mul_of_nonneg_left (revIntervalError_le_norm b Λ m x) (zero_le_one.trans hC1))
    obtain ⟨C_ℓ, hℓ⟩ := (b.isSuppressionQuasiGreedy_iff).mp hsqg
    exact ⟨(b.isQuasiGreedyProj_iff_isSuppressionQuasiGreedy).mpr hsqg,
      (isRPSLC_iff b lam).mpr ⟨C_ℓ * C, isRPSLCWith_of_isEnlargedRPGIIWith hℓ hC⟩⟩
  · rintro ⟨hq, hrps⟩
    obtain ⟨Δ, hΔ⟩ := (isRPSLC_iff b lam).mp hrps
    obtain ⟨C_ℓ, hℓ⟩ := (b.isSuppressionQuasiGreedy_iff).mp
      ((b.isQuasiGreedyProj_iff_isSuppressionQuasiGreedy).mp hq)
    exact (isEnlargedRPGII_iff b lam).mpr ⟨C_ℓ * Δ, isEnlargedRPGIIWith_of_isRPSLCWith hlam hℓ hΔ⟩

/-- **Proposition `\ref{p2}`**: if `b` is quasi-greedy, then `b` is
`(λ, reverse conservative of type II)` if and only if `b` is `(λ, RPSLC)`. -/
theorem isEnlargedReverseConservative_iff_isRPSLC_of_isQuasiGreedyProj
    {b : BiorthogonalBasis 𝕜 X} (hq : b.IsQuasiGreedyProj) (lam : ℝ) :
    IsEnlargedReverseConservative b lam ↔ IsRPSLC b lam := by
  constructor
  · intro hrc
    obtain ⟨Δ, hΔ⟩ := (isEnlargedReverseConservative_iff b lam).mp hrc
    obtain ⟨C_q, hCq⟩ := (b.isQuasiGreedyProj_iff).mp hq
    obtain ⟨C_ℓ, hℓ⟩ := (b.isSuppressionQuasiGreedy_iff).mp
      ((b.isQuasiGreedyProj_iff_isSuppressionQuasiGreedy).mp hq)
    have hΔpos : 0 < Δ := ((isEnlargedReverseConservativeWith_iff b lam Δ).mp hΔ).1
    have hCqpos : 0 < C_q := ((b.isQuasiGreedyProjWith_iff C_q).mp hCq).1
    have hCℓpos : 0 < C_ℓ := ((b.isSuppressionQuasiGreedyWith_iff C_ℓ).mp hℓ).1
    let C : ℝ := max 1 (16 * C_q ^ 3 * Δ + C_ℓ)
    have hC1 : 1 ≤ C := le_max_left _ _
    refine (isRPSLC_iff b lam).mpr ⟨C, (isRPSLCWith_iff b lam C).mpr ⟨hC1,
      fun x ε δ A B hx hε hδ hcard hBsupp hBA _ ↦ ?_⟩⟩
    have h1 : ‖b.indicatorSum ε A‖ ≤ 4 * C_q * ‖b.unsignedIndicatorSum A‖ := by
      rw [← b.indicatorSum_const_one A]
      exact hCq.norm_indicatorSum_le_four_mul
        (hε.isUnitSignOn A)
        (isUnitSign_const_one.isUnitSignOn A)
    have h2 : ‖b.unsignedIndicatorSum A‖ ≤ Δ * ‖b.unsignedIndicatorSum B‖ :=
      ((isEnlargedReverseConservativeWith_iff b lam Δ).mp hΔ).2 A B hcard hBA
    have h3 : ‖b.unsignedIndicatorSum B‖ ≤ 4 * C_q * ‖b.indicatorSum δ B‖ :=
      hCq.norm_unsigned_le_four_mul_indicatorSum (hδ.isUnitSignOn B)
    have hBg : b.IsGreedySet (x + b.indicatorSum δ B) B := (b.isGreedySet_iff _ _).mpr
      fun n hn k hk ↦ by
        classical
        rw [map_add, map_add, b.coord_indicatorSum, b.coord_indicatorSum,
          b.disjoint_coe_support_iff.mp hBsupp n hn, zero_add, ite_eq_left hn,
          ((isUnitSign_iff δ).mp hδ n), ite_eq_right hk, add_zero]
        exact (b.norm_coord_le_coordSupNorm x k).trans hx
    have h4 : ‖b.indicatorSum δ B‖ ≤ C_q * ‖x + b.indicatorSum δ B‖ := by
      have hp : b.proj B (x + b.indicatorSum δ B) = b.indicatorSum δ B := by
        rw [b.proj_add, b.proj_eq_zero_of_disjoint_support hBsupp, zero_add,
          b.proj_indicatorSum, Finset.inter_self]
      nth_rw 1 [← hp]
      exact ((b.isQuasiGreedyProjWith_iff C_q).mp hCq).2 _ _ hBg
    have h5 : ‖x‖ ≤ C_ℓ * ‖x + b.indicatorSum δ B‖ := by
      have hp : (x + b.indicatorSum δ B) - b.proj B (x + b.indicatorSum δ B) = x := by
        rw [b.proj_add, b.proj_eq_zero_of_disjoint_support hBsupp, zero_add,
          b.proj_indicatorSum, Finset.inter_self]; abel
      nth_rw 1 [← hp]
      exact ((b.isSuppressionQuasiGreedyWith_iff C_ℓ).mp hℓ).2 _ _ hBg
    have hA_bound : ‖b.indicatorSum ε A‖ ≤ 16 * C_q ^ 3 * Δ * ‖x + b.indicatorSum δ B‖ := by
      calc ‖b.indicatorSum ε A‖ ≤ 4 * C_q * ‖b.unsignedIndicatorSum A‖ := h1
        _ ≤ 4 * C_q * (Δ * ‖b.unsignedIndicatorSum B‖) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ 4 * C_q * (Δ * (4 * C_q * ‖b.indicatorSum δ B‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hΔpos.le) (by positivity)
        _ ≤ 4 * C_q * (Δ * (4 * C_q * (C_q * ‖x + b.indicatorSum δ B‖))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h4 (by positivity)) hΔpos.le) (by positivity)
        _ = 16 * C_q ^ 3 * Δ * ‖x + b.indicatorSum δ B‖ := by ring
    calc ‖x + b.indicatorSum ε A‖ ≤ ‖x‖ + ‖b.indicatorSum ε A‖ := norm_add_le _ _
      _ ≤ C_ℓ * ‖x + b.indicatorSum δ B‖ + 16 * C_q ^ 3 * Δ * ‖x + b.indicatorSum δ B‖ :=
          add_le_add h5 hA_bound
      _ = (16 * C_q ^ 3 * Δ + C_ℓ) * ‖x + b.indicatorSum δ B‖ := by ring
      _ ≤ C * ‖x + b.indicatorSum δ B‖ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  · intro hrps
    obtain ⟨C, hC⟩ := (isRPSLC_iff b lam).mp hrps
    have hC1 : 1 ≤ C := ((isRPSLCWith_iff b lam C).mp hC).1
    refine (isEnlargedReverseConservative_iff b lam).mpr
      ⟨C, (isEnlargedReverseConservativeWith_iff b lam C).mpr
        ⟨zero_lt_one.trans_le hC1, fun A B hcard hBA ↦ ?_⟩⟩
    have h0 := ((isRPSLCWith_iff b lam C).mp hC).2 0 (fun _ ↦ 1) (fun _ ↦ 1) A B
      (by simp) isUnitSign_const_one isUnitSign_const_one hcard
      (by simp [b.support_def]) hBA ((surrounds_iff b _ _).mpr fun _ _ _ _ ↦ by simp)
    simpa only [zero_add, b.indicatorSum_const_one] using h0

/-- **Theorem `\ref{m9}`**: three-way equivalence for `(λ, RPGII)` bases (`1 ≤ λ`). -/
theorem isEnlargedRPGII_tfae {b : BiorthogonalBasis 𝕜 X} {lam : ℝ} (hlam : 1 ≤ lam) :
    List.TFAE
      [IsEnlargedRPGII b lam,
       b.IsQuasiGreedyProj ∧ IsRPSLC b lam,
       b.IsQuasiGreedyProj ∧ IsEnlargedReverseConservative b lam] := by
  tfae_have 1 ↔ 2 := isEnlargedRPGII_iff_isQuasiGreedyProj_and_isRPSLC hlam
  tfae_have 2 ↔ 3 := and_congr_right fun hq ↦
    (isEnlargedReverseConservative_iff_isRPSLC_of_isQuasiGreedyProj hq lam).symm
  tfae_finish

/-- Equivalence between `(λ, RPGII)` and quasi-greedy + `(λ, reverse conservative of type II)`
for `1 ≤ λ`. -/
theorem isEnlargedRPGII_iff_isQuasiGreedyProj_and_isEnlargedReverseConservative
    {b : BiorthogonalBasis 𝕜 X} {lam : ℝ} (hlam : 1 ≤ lam) :
    IsEnlargedRPGII b lam ↔ b.IsQuasiGreedyProj ∧ IsEnlargedReverseConservative b lam :=
  (isEnlargedRPGII_tfae hlam).out 1 3

end Characterizations

end Papers.arxiv_2208_13291
