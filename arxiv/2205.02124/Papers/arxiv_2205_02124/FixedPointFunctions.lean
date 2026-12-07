module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moumanti Podder, Dhruv Bhasin,
   "Combinatorial games on Galton-Watson trees involving several-generation-jump moves",
   arXiv:2205.02124 (v3), https://arxiv.org/abs/2205.02124, DOI:
   https://doi.org/10.2140/cnt.2024.13.1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02124.SurvivalDifferenceMaps
public import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Fixed-Point Combinators and Maps for $k$-Jump Normal and Mis\`{e}re Games

Recursive combinators $g_j$ (`jumpNormalComb`) and $\gamma_j$ (`jumpMisereComb`), their natural
domains $\mathcal{D}_j$ (`memJumpNormalDomain`) and $\mathcal{D}'_j$ (`memJumpMisereDomain`),
the fixed-point maps $H_k$ (`jumpNormalMap`) and $J_k$ (`jumpMisereMap`), the mis\`{e}re
intersection point $\hat{c}_k$ (`jumpMisereFixedPt`), and intended-domain non-vacuity sanity
witnesses on rooted Galton–Watson trees, proved under standard Lean axioms.

## Main declarations

- **Shared combinator vectors**: `jumpFVec`, `jumpFVec_zero`, `jumpFVec_one_apply`,
  `jumpFVec_comp_succAbove_zero`, `jumpFVec_comp_succAbove_one`.
- **Normal & mis\`{e}re systems**: `jumpNormalComb`, `memJumpNormalDomain`, `jumpNormalMap`,
  `jumpNormalComb_jumpFVec_antitone`, `jumpNormalComb_jumpFVec_mem_Icc`,
  `jumpFVec_mem_jumpNormalDomain`, `deriv_jumpNormalComb_jumpFVec_nonneg`,
  `deriv_jumpNormalComb_jumpFVec_le`, `jumpNormalMap_monotoneOn`,
  `jumpNormalComb_jumpFVec_jumpFixedPt`, `jumpNormalMap_jumpFixedPt_eq`, `jumpMisereComb`,
  `memJumpMisereDomain`, `jumpMisereMap`, `jumpMisereFixedPt`, `jumpMisereComb_jumpFVec_antitone`,
  `jumpMisereComb_jumpFVec_mem_Icc`, `jumpFVec_mem_jumpMisereDomain`,
  `deriv_jumpMisereComb_jumpFVec_nonneg`, `jumpMisereMap_monotoneOn`,
  `existsUnique_jumpMisereFixedPt_inter`, `jumpMisereComb_jumpFVec_sub_eq`,
  `jumpMisereMap_jumpMisereFixedPt_eq`.
- **Non-vacuity sanity witnesses**: `jumpFixedPt_systems_nonvacuous_binary`,
  `jumpFixedPt_systems_nonvacuous_poisson`.

## Source correspondence

- `Paper_draft_after_RSA_review.tex` (`arXiv:2205.02124v3`):
  `\S 1.4` (L216–283), `\S 2.2` (L446–506), `\S 3` (L512–562), `\S 4` (L565–590),
  Appendix A (L1218–1298).

## Formalization Notes

- None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2205_02124

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

/-! ### 4. Shared combinator infrastructure -/
section CombinatorCore

/-- Helper vector $(F_i(x), F_{k-j+1}(x), \dots, F_k(x)) \in \mathbb{R}^{j+1}$ for $j \le k$. -/
def jumpFVec (μ : Measure ℕ) (k j i : ℕ) (x : ℝ) : Fin (j + 1) → ℝ :=
  Fin.cases (jumpF μ i x) (fun m : Fin j ↦ jumpF μ (k - j + 1 + m) x)

/-- Definitional unfolding of `jumpFVec`. -/
theorem jumpFVec_def (μ : Measure ℕ) (k j i : ℕ) (x : ℝ) : jumpFVec μ k j i x =
    Fin.cases (jumpF μ i x) (fun m : Fin j ↦ jumpF μ (k - j + 1 + m) x) := rfl

@[simp, grind =] theorem jumpFVec_zero (μ : Measure ℕ) (k j i : ℕ) (x : ℝ) :
    jumpFVec μ k j i x 0 = jumpF μ i x := rfl
@[simp, grind =] theorem jumpFVec_succ (μ : Measure ℕ) (k j i : ℕ) (x : ℝ) (m : Fin j) :
    jumpFVec μ k j i x m.succ = jumpF μ (k - j + 1 + m) x := rfl
@[simp] theorem jumpFVec_one_apply (μ : Measure ℕ) {k : ℕ} (hk : 1 ≤ k) (i : ℕ) (x : ℝ) :
    jumpFVec μ k 1 i x 1 = jumpF μ k x := by
  change jumpFVec μ k 1 i x (0 : Fin 1).succ = jumpF μ k x
  rw [jumpFVec_succ, Fin.val_zero, add_zero, Nat.sub_add_cancel hk]

@[simp, grind =]
theorem jumpFVec_comp_succAbove_one (μ : Measure ℕ) {k j : ℕ} (hj : j < k) (i : ℕ) (x : ℝ) :
    jumpFVec μ k (j + 1) i x ∘ Fin.succAbove 1 = jumpFVec μ k j i x := by
  ext m; refine Fin.cases ?_ (fun m' : Fin j ↦ ?_) m
  · have h0 : Fin.succAbove (1 : Fin (j + 2)) (0 : Fin (j + 1)) = 0 := by
      rw [Fin.succAbove_of_castSucc_lt _ _ (by simp), Fin.castSucc_zero]
    simp [Function.comp_apply, h0]
  · have hm : Fin.succAbove (1 : Fin (j + 2)) m'.succ = m'.succ.succ :=
      Fin.succAbove_of_le_castSucc _ _ (by change (1 : ℕ) ≤ m'.val + 1; omega)
    simp only [Function.comp_apply, hm, jumpFVec_succ, Fin.val_succ]
    exact congrArg (fun n ↦ jumpF μ n x) (by omega)

@[grind =]
theorem jumpFVec_comp_succAbove_zero (μ : Measure ℕ) {k j : ℕ} (hj : j < k) (i : ℕ) (x : ℝ) :
    jumpFVec μ k (j + 1) i x ∘ Fin.succAbove 0 = jumpFVec μ k j (k - j) x := by
  ext m; rw [Function.comp_apply, Fin.succAbove_zero]; refine Fin.cases ?_ (fun m' : Fin j ↦ ?_) m
  · simp only [jumpFVec_succ, Fin.val_zero, add_zero, jumpFVec_zero]
    exact congrArg (fun n ↦ jumpF μ n x) (by omega)
  · simp only [jumpFVec_succ, Fin.val_succ]; exact congrArg (fun n ↦ jumpF μ n x) (by omega)

/-- Identification of `jumpFVec μ k k 0 x` with $(F_0(x), \dots, F_k(x))$. -/
theorem jumpFVec_self_zero (μ : Measure ℕ) (k : ℕ) (x : ℝ) :
    jumpFVec μ k k 0 x = fun m : Fin (k + 1) ↦ jumpF μ m x := by
  ext m; refine Fin.cases (by simp) (fun m' : Fin k ↦ ?_) m
  simp only [jumpFVec_succ, Nat.sub_self, zero_add, Fin.val_succ]; rw [add_comm]

private def jumpCombAux (μ : Measure ℕ) (α : ℝ) : (j : ℕ) → (Fin (j + 1) → ℝ) → ℝ
  | 0, _ => 0
  | 1, v => v 0 - v 1
  | n + 2, v =>
      TauCeti.Probability.pgf id μ (α + jumpCombAux μ α (n + 1) (v ∘ Fin.succAbove 1)) -
        TauCeti.Probability.pgf id μ (α + jumpCombAux μ α (n + 1) (v ∘ Fin.succAbove 0))

private def jumpMapAux (μ : Measure ℕ) (α : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  TauCeti.Probability.pgf id μ (α + jumpCombAux μ α k (jumpFVec μ k k 0 x)) - α

private lemma jumpCombAux_jumpFVec_one_fun (μ : Measure ℕ) (α : ℝ) {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    (fun t ↦ jumpCombAux μ α 1 (jumpFVec μ k 1 i t)) = fun t ↦ jumpF μ i t - jumpF μ k t := by
  ext t; simp only [jumpCombAux, jumpFVec_zero, jumpFVec_one_apply μ hk]

private lemma jumpCombAux_jumpFVec_succ (μ : Measure ℕ) (α : ℝ) {k j : ℕ} (hj1 : 1 ≤ j)
    (hjk : j < k) (i : ℕ) (x : ℝ) :
    jumpCombAux μ α (j + 1) (jumpFVec μ k (j + 1) i x) =
      TauCeti.Probability.pgf id μ (α + jumpCombAux μ α j (jumpFVec μ k j i x)) -
        TauCeti.Probability.pgf id μ (α + jumpCombAux μ α j (jumpFVec μ k j (k - j) x)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj1
  rw [jumpCombAux, jumpFVec_comp_succAbove_one μ hjk, jumpFVec_comp_succAbove_zero μ hjk]

private lemma jumpCombAux_jumpFVec_succ_fun (μ : Measure ℕ) (α : ℝ) {k j : ℕ} (hj1 : 1 ≤ j)
    (hjk : j < k) (i : ℕ) :
    (fun t ↦ jumpCombAux μ α (j + 1) (jumpFVec μ k (j + 1) i t)) =
      fun t ↦ TauCeti.Probability.pgf id μ (α + jumpCombAux μ α j (jumpFVec μ k j i t)) -
        TauCeti.Probability.pgf id μ (α + jumpCombAux μ α j (jumpFVec μ k j (k - j) t)) :=
  funext fun t ↦ jumpCombAux_jumpFVec_succ μ α hj1 hjk i t

private lemma jumpCombAux_jumpFVec_of_sub_root (μ : Measure ℕ) (α : ℝ) {k j : ℕ} (hk : 1 ≤ k)
    (hj1 : 1 ≤ j) (hjk : j ≤ k) {c : ℝ} (hc_root : jumpF μ k c - α = c) :
    ∀ i : ℕ, i ≤ k - j →
      jumpCombAux μ α j (jumpFVec μ k j i c) = jumpF μ (j + i - 1) c - c - α := by
  induction j, hj1 using Nat.le_induction with
  | base =>
    intro i _; simp only [jumpCombAux, jumpFVec_zero, jumpFVec_one_apply μ hk]
    rw [Nat.add_comm 1 i, Nat.add_sub_cancel]; linarith
  | succ j hj1 ih =>
    intro i hi; have hjk_lt : j < k := Nat.lt_of_succ_le hjk
    rw [jumpCombAux_jumpFVec_succ μ α hj1 hjk_lt, ih hjk_lt.le i (by omega),
      ih hjk_lt.le (k - j) le_rfl]
    have h1 : α + (jumpF μ (j + i - 1) c - c - α) = jumpF μ (j + i - 1) c - c := by ring
    have h2 : α + (jumpF μ (j + (k - j) - 1) c - c - α) = jumpF μ (k - 1) c - c := by
      rw [show j + (k - j) - 1 = k - 1 from by omega]; ring
    rw [h1, h2, ← jumpF_succ, ← jumpF_succ, Nat.sub_add_cancel hk,
      show j + i - 1 + 1 = j + 1 + i - 1 from by omega]; linarith

section UnifiedAuxLemmas

variable (μ : Measure ℕ) [IsProbabilityMeasure μ] (hμ0 : 0 < μ.real {0}) (hμ0_lt : μ.real {0} < 1)
include hμ0 hμ0_lt

private lemma jumpCombAux_jumpFVec_bundle {α : ℝ} (hα0 : 0 ≤ α) (hα_le : α ≤ μ.real {0})
    {k j : ℕ} (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    (∀ i₁ i₂ : ℕ, i₁ ≤ i₂ → i₂ ≤ k - j → ∀ x ∈ Icc 0 (jumpFixedPt μ (k - 1)),
      jumpCombAux μ α j (jumpFVec μ k j i₂ x) ≤ jumpCombAux μ α j (jumpFVec μ k j i₁ x)) ∧
    (∀ i : ℕ, i ≤ k - j → ∀ x ∈ Icc 0 (jumpFixedPt μ (k - 1)),
      jumpCombAux μ α j (jumpFVec μ k j i x) ∈ Icc 0 (1 - μ.real {0})) ∧
    (∀ i : ℕ, i ≤ k - j → ∀ x ∈ Icc 0 (jumpFixedPt μ (k - 1)),
      x < jumpFixedPt μ (k - 1) ∨ α < μ.real {0} →
        α + jumpCombAux μ α j (jumpFVec μ k j i x) < 1) := by
  induction j, hj1 using Nat.le_induction with
  | base =>
    refine ⟨?_, ?_, ?_⟩
    · intro i₁ i₂ hi₁₂ hi₂ x hx; simp only [jumpCombAux, jumpFVec_zero, jumpFVec_one_apply μ hk]
      exact sub_le_sub_right (jumpF_antitone_in_index μ hμ0 hμ0_lt hi₁₂
        ⟨hx.1, hx.2.trans (jumpFixedPt_antitone μ hμ0 hμ0_lt (by omega))⟩) _
    · intro i hi x hx; simp only [jumpCombAux, jumpFVec_zero, jumpFVec_one_apply μ hk]
      have hfk_le : jumpF μ k x ≤ jumpF μ i x := jumpF_antitone_in_index μ hμ0 hμ0_lt (by omega) hx
      have hfi_le := (jumpF_mapsTo_Icc μ hμ0 hμ0_lt i
        ⟨hx.1, hx.2.trans (jumpFixedPt_antitone μ hμ0 hμ0_lt (by omega))⟩).2
      have hfk_ge := measureReal_zero_le_jumpF μ hμ0 hμ0_lt hk hx
      exact ⟨sub_nonneg.mpr hfk_le, by linarith⟩
    · intro i hi x hx hstrict; simp only [jumpCombAux, jumpFVec_zero, jumpFVec_one_apply μ hk]
      have hfi_le := (jumpF_mapsTo_Icc μ hμ0 hμ0_lt i
        ⟨hx.1, hx.2.trans (jumpFixedPt_antitone μ hμ0 hμ0_lt (by omega))⟩).2
      rcases hstrict with hx_lt | hα_lt
      · have := measureReal_zero_lt_jumpF μ hμ0 hμ0_lt hk ⟨hx.1, hx_lt⟩; linarith
      · have := measureReal_zero_le_jumpF μ hμ0 hμ0_lt hk hx; linarith
  | succ j hj1 ih =>
    have hjk_lt : j < k := Nat.lt_of_succ_le hjk
    obtain ⟨ih_anti, ih_mem, _⟩ := ih hjk_lt.le
    have hmem01 : ∀ {y : ℝ}, y ∈ Icc 0 (1 - μ.real {0}) → α + y ∈ Icc 0 1 := fun hy ↦
      ⟨by linarith [hy.1], by linarith [hy.2]⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i₁ i₂ hi₁₂ hi₂ x hx
      rw [jumpCombAux_jumpFVec_succ μ α hj1 hjk_lt, jumpCombAux_jumpFVec_succ μ α hj1 hjk_lt]
      exact sub_le_sub_right (pgf_monotoneOn μ (hmem01 (ih_mem i₂ (by omega) x hx))
        (hmem01 (ih_mem i₁ (by omega) x hx))
        (add_le_add le_rfl (ih_anti i₁ i₂ hi₁₂ (by omega) x hx))) _
    · intro i hi x hx; rw [jumpCombAux_jumpFVec_succ μ α hj1 hjk_lt]
      have hi_01 := hmem01 (ih_mem i (by omega) x hx)
      have hkj_01 := hmem01 (ih_mem (k - j) le_rfl x hx)
      have hnn := sub_nonneg.mpr (pgf_monotoneOn μ hkj_01 hi_01
        (add_le_add le_rfl (ih_anti i (k - j) (by omega) le_rfl x hx)))
      have hle1 := (pgf_mapsTo_Icc μ hi_01).2
      have hge0 := pgf_monotoneOn μ ⟨le_rfl, zero_le_one⟩ hkj_01 hkj_01.1
      rw [TauCeti.Probability.pgf_zero] at hge0; exact ⟨hnn, by linarith⟩
    · intro i hi x hx hstrict; rw [jumpCombAux_jumpFVec_succ μ α hj1 hjk_lt]
      have hle1 := (pgf_mapsTo_Icc μ (hmem01 (ih_mem i (by omega) x hx))).2
      have hkj_mem := ih_mem (k - j) le_rfl x hx
      rcases eq_or_lt_of_le hα0 with rfl | hα_pos
      · have hge0 := pgf_monotoneOn μ ⟨le_rfl, zero_le_one⟩ (hmem01 hkj_mem) (hmem01 hkj_mem).1
        rw [TauCeti.Probability.pgf_zero] at hge0; linarith
      · have hgt0 := pgf_strictMonoOn μ hμ0_lt ⟨le_rfl, zero_le_one⟩ (hmem01 hkj_mem)
          (by linarith [hkj_mem.1])
        rw [TauCeti.Probability.pgf_zero] at hgt0; linarith

private lemma continuousOn_jumpCombAux_jumpFVec {α : ℝ} (hα0 : 0 ≤ α) (hα_le : α ≤ μ.real {0})
    {k j : ℕ} (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hjk : j ≤ k) : ∀ i : ℕ, i ≤ k - j →
      ContinuousOn (fun x ↦ jumpCombAux μ α j (jumpFVec μ k j i x))
        (Icc 0 (jumpFixedPt μ (k - 1))) := by
  induction j, hj1 using Nat.le_induction with
  | base =>
    intro i _; rw [jumpCombAux_jumpFVec_one_fun μ α hk]
    exact ((jumpF_continuousOn μ hμ0 hμ0_lt i).mono
      (Icc_subset_Icc_right (jumpFixedPt_antitone μ hμ0 hμ0_lt (by omega)))).sub
      (jumpF_continuousOn μ hμ0 hμ0_lt k)
  | succ j hj1 ih =>
    have hjk_lt : j < k := Nat.lt_of_succ_le hjk; intro i hi
    rw [jumpCombAux_jumpFVec_succ_fun μ α hj1 hjk_lt]
    have hmem := (jumpCombAux_jumpFVec_bundle μ hμ0 hμ0_lt hα0 hα_le hk hj1 hjk_lt.le).2.1
    exact ((pgf_continuousOn μ).comp (continuousOn_const.add (ih hjk_lt.le i (by omega)))
      fun x hx ↦ show α + jumpCombAux μ α j (jumpFVec μ k j i x) ∈ Icc 0 1 from
        ⟨by linarith [(hmem i (by omega) x hx).1],
         by linarith [(hmem i (by omega) x hx).2]⟩).sub
      ((pgf_continuousOn μ).comp (continuousOn_const.add (ih hjk_lt.le (k - j) le_rfl))
        fun x hx ↦ show α + jumpCombAux μ α j (jumpFVec μ k j (k - j) x) ∈ Icc 0 1 from
          ⟨by linarith [(hmem (k - j) le_rfl x hx).1],
           by linarith [(hmem (k - j) le_rfl x hx).2]⟩)

private lemma differentiableAt_jumpCombAux_jumpFVec {α : ℝ} (hα0 : 0 ≤ α) (hα_le : α ≤ μ.real {0})
    {k j : ℕ} (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    ∀ i : ℕ, i ≤ k - j → ∀ x ∈ Ioc 0 (jumpFixedPt μ (k - 1)),
      (x < jumpFixedPt μ (k - 1) ∨ α < μ.real {0}) →
        DifferentiableAt ℝ (fun t ↦ jumpCombAux μ α j (jumpFVec μ k j i t)) x := by
  induction j, hj1 using Nat.le_induction with
  | base =>
    intro i hi x hx _; rw [jumpCombAux_jumpFVec_one_fun μ α hk]
    exact (jumpF_differentiableAt_of_le μ hμ0 hμ0_lt (by omega) hx).sub
      (jumpF_differentiableAt_of_le μ hμ0 hμ0_lt le_rfl hx)
  | succ j hj1 ih =>
    have hjk_lt : j < k := Nat.lt_of_succ_le hjk; intro i hi x hx hstrict
    rw [jumpCombAux_jumpFVec_succ_fun μ α hj1 hjk_lt]; have hi_le : i ≤ k - j := by omega
    have hbun := jumpCombAux_jumpFVec_bundle μ hμ0 hμ0_lt hα0 hα_le hk hj1 hjk_lt.le
    have hg1 := pgf_differentiableAt_of_mem_Ioo μ (x := α + jumpCombAux μ α j (jumpFVec μ k j i x))
      ⟨by linarith [(hbun.2.1 i hi_le x ⟨hx.1.le, hx.2⟩).1],
       hbun.2.2 i hi_le x ⟨hx.1.le, hx.2⟩ hstrict⟩
    have hg2 := pgf_differentiableAt_of_mem_Ioo μ
      (x := α + jumpCombAux μ α j (jumpFVec μ k j (k - j) x))
      ⟨by linarith [(hbun.2.1 (k - j) le_rfl x ⟨hx.1.le, hx.2⟩).1],
       hbun.2.2 (k - j) le_rfl x ⟨hx.1.le, hx.2⟩ hstrict⟩
    exact (hg1.comp x ((ih hjk_lt.le i hi_le x hx hstrict).const_add α)).sub
      (hg2.comp x ((ih hjk_lt.le (k - j) le_rfl x hx hstrict).const_add α))

private lemma deriv_jumpCombAux_jumpFVec_bundle {α : ℝ} (hα0 : 0 ≤ α) (hα_le : α ≤ μ.real {0})
    {k j : ℕ} (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hjk : j ≤ k) {x : ℝ}
    (hx : x ∈ Ioc 0 (jumpFixedPt μ (k - 1)))
    (hstrict : x < jumpFixedPt μ (k - 1) ∨ α < μ.real {0}) :
    0 ≤ deriv (fun t ↦ jumpCombAux μ α j (jumpFVec μ k j 0 t)) x ∧
      ∀ i : ℕ, i ≤ k - j → deriv (fun t ↦ jumpCombAux μ α j (jumpFVec μ k j i t)) x ≤
        deriv (fun t ↦ jumpCombAux μ α j (jumpFVec μ k j 0 t)) x := by
  induction j, hj1 using Nat.le_induction with
  | base =>
    have hfk_diff := jumpF_differentiableAt_of_le μ hμ0 hμ0_lt (i := k) le_rfl hx
    have hfk_nonpos := deriv_jumpF_nonpos μ hμ0 hμ0_lt k (by simpa using hx)
    have hsub_d : ∀ i : ℕ, i ≤ k - 1 →
        deriv (fun t ↦ jumpCombAux μ α 1 (jumpFVec μ k 1 i t)) x =
          deriv (jumpF μ i) x - deriv (jumpF μ k) x := fun i hi ↦ by
      rw [jumpCombAux_jumpFVec_one_fun μ α hk]
      exact ((jumpF_differentiableAt_of_le μ hμ0 hμ0_lt (by omega) hx).hasDerivAt.sub
        hfk_diff.hasDerivAt : HasDerivAt (fun t ↦ jumpF μ i t - jumpF μ k t) _ x).deriv
    have hd0 : deriv (jumpF μ 0) x = 0 := by change deriv (fun _ : ℝ ↦ (1 : ℝ)) x = 0; simp
    refine ⟨by rw [hsub_d 0 (Nat.zero_le _), hd0]; linarith, fun i hi ↦ ?_⟩
    rw [hsub_d i hi, hsub_d 0 (Nat.zero_le _), hd0]
    have := deriv_jumpF_nonpos μ hμ0 hμ0_lt i
      ⟨hx.1, hx.2.trans (jumpFixedPt_antitone μ hμ0 hμ0_lt (by omega))⟩
    linarith
  | succ j hj1 ih =>
    have hjk_lt : j < k := Nat.lt_of_succ_le hjk; obtain ⟨_, ih_le⟩ := ih hjk_lt.le
    have hbun := jumpCombAux_jumpFVec_bundle μ hμ0 hμ0_lt hα0 hα_le hk hj1 hjk_lt.le
    have hderiv_step : ∀ i : ℕ, i ≤ k - (j + 1) →
        deriv (fun t ↦ jumpCombAux μ α (j + 1) (jumpFVec μ k (j + 1) i t)) x =
          deriv (TauCeti.Probability.pgf id μ) (α + jumpCombAux μ α j (jumpFVec μ k j i x)) *
            deriv (fun t ↦ jumpCombAux μ α j (jumpFVec μ k j i t)) x -
          deriv (TauCeti.Probability.pgf id μ)
              (α + jumpCombAux μ α j (jumpFVec μ k j (k - j) x)) *
            deriv (fun t ↦ jumpCombAux μ α j (jumpFVec μ k j (k - j) t)) x := fun i hi ↦ by
      rw [jumpCombAux_jumpFVec_succ_fun μ α hj1 hjk_lt]; have hi_le : i ≤ k - j := by omega
      have hd1 := differentiableAt_jumpCombAux_jumpFVec μ hμ0 hμ0_lt hα0 hα_le hk hj1 hjk_lt.le
        i hi_le x hx hstrict
      have hd2 := differentiableAt_jumpCombAux_jumpFVec μ hμ0 hμ0_lt hα0 hα_le hk hj1 hjk_lt.le
        (k - j) le_rfl x hx hstrict
      have hg1 := pgf_differentiableAt_of_mem_Ioo μ
        (x := α + jumpCombAux μ α j (jumpFVec μ k j i x))
        ⟨by linarith [(hbun.2.1 i hi_le x ⟨hx.1.le, hx.2⟩).1],
         hbun.2.2 i hi_le x ⟨hx.1.le, hx.2⟩ hstrict⟩
      have hg2 := pgf_differentiableAt_of_mem_Ioo μ
        (x := α + jumpCombAux μ α j (jumpFVec μ k j (k - j) x))
        ⟨by linarith [(hbun.2.1 (k - j) le_rfl x ⟨hx.1.le, hx.2⟩).1],
         hbun.2.2 (k - j) le_rfl x ⟨hx.1.le, hx.2⟩ hstrict⟩
      exact ((hg1.hasDerivAt.comp x (hd1.hasDerivAt.const_add α)).sub
        (hg2.hasDerivAt.comp x (hd2.hasDerivAt.const_add α)) :
        HasDerivAt (fun t ↦ TauCeti.Probability.pgf id μ
            (α + jumpCombAux μ α j (jumpFVec μ k j i t)) -
          TauCeti.Probability.pgf id μ
            (α + jumpCombAux μ α j (jumpFVec μ k j (k - j) t))) _ x).deriv
    have hprod_le : ∀ i : ℕ, i ≤ k - j →
        deriv (TauCeti.Probability.pgf id μ) (α + jumpCombAux μ α j (jumpFVec μ k j i x)) *
          deriv (fun t ↦ jumpCombAux μ α j (jumpFVec μ k j i t)) x ≤
        deriv (TauCeti.Probability.pgf id μ) (α + jumpCombAux μ α j (jumpFVec μ k j 0 x)) *
          deriv (fun t ↦ jumpCombAux μ α j (jumpFVec μ k j 0 t)) x := fun i hi ↦ by
      have hmi := hbun.2.1 i hi x ⟨hx.1.le, hx.2⟩
      have hmi_lt := hbun.2.2 i hi x ⟨hx.1.le, hx.2⟩ hstrict
      have hm0 := hbun.2.1 0 (Nat.zero_le _) x ⟨hx.1.le, hx.2⟩
      have hm0_lt := hbun.2.2 0 (Nat.zero_le _) x ⟨hx.1.le, hx.2⟩ hstrict
      have hdg_nn := pgf_deriv_nonneg μ ⟨by linarith [hmi.1], hmi_lt⟩
      have hdg_le := pgf_deriv_monotoneOn μ ⟨by linarith [hmi.1], hmi_lt⟩
        ⟨by linarith [hm0.1], hm0_lt⟩
        (add_le_add le_rfl (hbun.1 0 i (Nat.zero_le i) hi x ⟨hx.1.le, hx.2⟩))
      have hdf_le := ih_le i hi; nlinarith
    refine ⟨by rw [hderiv_step 0 (Nat.zero_le _)]; linarith [hprod_le (k - j) le_rfl],
      fun i hi ↦ ?_⟩
    rw [hderiv_step i hi, hderiv_step 0 (Nat.zero_le _)]; linarith [hprod_le i (by omega)]

private lemma continuousOn_jumpMapAux {α : ℝ} (hα0 : 0 ≤ α) (hα_le : α ≤ μ.real {0})
    {k : ℕ} (hk : 1 ≤ k) : ContinuousOn (jumpMapAux μ α k) (Icc 0 (jumpFixedPt μ (k - 1))) := by
  have hmem := (jumpCombAux_jumpFVec_bundle μ hμ0 hμ0_lt hα0 hα_le hk hk le_rfl).2.1 0
    (Nat.zero_le _)
  exact ((pgf_continuousOn μ).comp (continuousOn_const.add
    (continuousOn_jumpCombAux_jumpFVec μ hμ0 hμ0_lt hα0 hα_le hk hk le_rfl 0 (Nat.zero_le _)))
    fun x hx ↦ show α + jumpCombAux μ α k (jumpFVec μ k k 0 x) ∈ Icc 0 1 from
      ⟨by linarith [(hmem x hx).1], by linarith [(hmem x hx).2]⟩).sub continuousOn_const

private lemma differentiableAt_jumpMapAux {α : ℝ} (hα0 : 0 ≤ α) (hα_le : α ≤ μ.real {0})
    {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : x ∈ Ioc 0 (jumpFixedPt μ (k - 1)))
    (hstrict : x < jumpFixedPt μ (k - 1) ∨ α < μ.real {0}) :
    DifferentiableAt ℝ (jumpMapAux μ α k) x := by
  have hbun := jumpCombAux_jumpFVec_bundle μ hμ0 hμ0_lt hα0 hα_le hk hk le_rfl
  have hg := pgf_differentiableAt_of_mem_Ioo μ (x := α + jumpCombAux μ α k (jumpFVec μ k k 0 x))
    ⟨by linarith [(hbun.2.1 0 (Nat.zero_le _) x ⟨hx.1.le, hx.2⟩).1],
     hbun.2.2 0 (Nat.zero_le _) x ⟨hx.1.le, hx.2⟩ hstrict⟩
  exact (hg.comp x ((differentiableAt_jumpCombAux_jumpFVec μ hμ0 hμ0_lt hα0 hα_le hk hk le_rfl 0
    (Nat.zero_le _) x hx hstrict).const_add α)).sub_const α

private lemma deriv_jumpMapAux_nonneg {α : ℝ} (hα0 : 0 ≤ α) (hα_le : α ≤ μ.real {0})
    {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : x ∈ Ioc 0 (jumpFixedPt μ (k - 1)))
    (hstrict : x < jumpFixedPt μ (k - 1) ∨ α < μ.real {0}) :
    0 ≤ deriv (jumpMapAux μ α k) x := by
  have hbun := jumpCombAux_jumpFVec_bundle μ hμ0 hμ0_lt hα0 hα_le hk hk le_rfl
  have hm := hbun.2.1 0 (Nat.zero_le _) x ⟨hx.1.le, hx.2⟩
  have hm_lt := hbun.2.2 0 (Nat.zero_le _) x ⟨hx.1.le, hx.2⟩ hstrict
  have hg := pgf_differentiableAt_of_mem_Ioo μ (x := α + jumpCombAux μ α k (jumpFVec μ k k 0 x))
    ⟨by linarith [hm.1], hm_lt⟩
  have hd := differentiableAt_jumpCombAux_jumpFVec μ hμ0 hμ0_lt hα0 hα_le hk hk le_rfl 0
    (Nat.zero_le _) x hx hstrict
  have hcomp : HasDerivAt (jumpMapAux μ α k)
      (deriv (TauCeti.Probability.pgf id μ) (α + jumpCombAux μ α k (jumpFVec μ k k 0 x)) *
        deriv (fun t ↦ jumpCombAux μ α k (jumpFVec μ k k 0 t)) x) x :=
    (hg.hasDerivAt.comp x (hd.hasDerivAt.const_add α)).sub_const α
  rw [hcomp.deriv]
  exact mul_nonneg (pgf_deriv_nonneg μ ⟨by linarith [hm.1], hm_lt⟩)
    (deriv_jumpCombAux_jumpFVec_bundle μ hμ0 hμ0_lt hα0 hα_le hk hk le_rfl hx hstrict).1

private lemma jumpMapAux_monotoneOn {α : ℝ} (hα0 : 0 ≤ α) (hα_le : α ≤ μ.real {0})
    {k : ℕ} (hk : 1 ≤ k) : MonotoneOn (jumpMapAux μ α k) (Icc 0 (jumpFixedPt μ (k - 1))) :=
  monotoneOn_of_deriv_nonneg (convex_Icc 0 _) (continuousOn_jumpMapAux μ hμ0 hμ0_lt hα0 hα_le hk)
    (fun x hx ↦ by
      rw [interior_Icc] at hx; exact (differentiableAt_jumpMapAux μ hμ0 hμ0_lt hα0 hα_le hk
        ⟨hx.1, hx.2.le⟩ (Or.inl hx.2)).differentiableWithinAt)
    fun x hx ↦ by
      rw [interior_Icc] at hx; exact deriv_jumpMapAux_nonneg μ hμ0 hμ0_lt hα0 hα_le hk
        ⟨hx.1, hx.2.le⟩ (Or.inl hx.2)

end UnifiedAuxLemmas
end CombinatorCore

/-! ### 5. Normal game combinators `gⱼ`, domain `𝒟ⱼ`, and fixed-point map `Hₖ` -/
section NormalGameFunctions

/-- Normal-game recursive combinators $g_j : \mathbb{R}^{j+1} \to \mathbb{R}$. -/
def jumpNormalComb (μ : Measure ℕ) : (j : ℕ) → (Fin (j + 1) → ℝ) → ℝ
  | 0, _ => 0
  | 1, v => v 0 - v 1
  | n + 2, v => TauCeti.Probability.pgf id μ (jumpNormalComb μ (n + 1) (v ∘ Fin.succAbove 1)) -
      TauCeti.Probability.pgf id μ (jumpNormalComb μ (n + 1) (v ∘ Fin.succAbove 0))

/-- Definitional unfolding of `jumpNormalComb`. -/
theorem jumpNormalComb_def (μ : Measure ℕ) (j : ℕ) (v : Fin (j + 1) → ℝ) :
    jumpNormalComb μ j v = match j, v with
      | 0, _ => 0 | 1, w => w 0 - w 1
      | n + 2, w => TauCeti.Probability.pgf id μ (jumpNormalComb μ (n + 1) (w ∘ Fin.succAbove 1)) -
          TauCeti.Probability.pgf id μ (jumpNormalComb μ (n + 1) (w ∘ Fin.succAbove 0)) := by
  cases j with | zero => rfl | succ j' => cases j' <;> rfl

@[simp, grind =] theorem jumpNormalComb_zero (μ : Measure ℕ) (v : Fin 1 → ℝ) :
    jumpNormalComb μ 0 v = 0 := rfl
@[simp, grind =] theorem jumpNormalComb_one (μ : Measure ℕ) (v : Fin 2 → ℝ) :
    jumpNormalComb μ 1 v = v 0 - v 1 := rfl
@[simp, grind =] theorem jumpNormalComb_succ_succ (μ : Measure ℕ) (n : ℕ)
    (v : Fin (n + 3) → ℝ) : jumpNormalComb μ (n + 2) v =
      TauCeti.Probability.pgf id μ (jumpNormalComb μ (n + 1) (v ∘ Fin.succAbove 1)) -
        TauCeti.Probability.pgf id μ (jumpNormalComb μ (n + 1) (v ∘ Fin.succAbove 0)) := rfl
@[simp] theorem jumpNormalComb_const (μ : Measure ℕ) (j : ℕ) (c : ℝ) :
    jumpNormalComb μ j (fun _ ↦ c) = 0 := by
  cases j with | zero => rfl | succ j' =>
    cases j' with | zero => simp | succ _ => simp [Function.comp_def]

private lemma jumpNormalComb_eq_aux (μ : Measure ℕ) :
    ∀ (j : ℕ) (v : Fin (j + 1) → ℝ), jumpNormalComb μ j v = jumpCombAux μ 0 j v := by
  intro j; induction j with | zero => intro _; rfl | succ j' ih =>
    cases j' with | zero => intro _; rfl | succ _ => intro _; simp [jumpCombAux, ih]

/-- Admissible domain $\mathcal{D}_j \subseteq \mathbb{R}^{j+1}$ for $g_j$. -/
def memJumpNormalDomain (μ : Measure ℕ) : (j : ℕ) → (Fin (j + 1) → ℝ) → Prop
  | 0, _ => True
  | 1, _ => True
  | n + 2, v => jumpNormalComb μ (n + 1) (v ∘ Fin.succAbove 1) ∈ Icc (0 : ℝ) 1 ∧
      jumpNormalComb μ (n + 1) (v ∘ Fin.succAbove 0) ∈ Icc (0 : ℝ) 1

/-- Definitional unfolding of `memJumpNormalDomain`. -/
theorem memJumpNormalDomain_def (μ : Measure ℕ) (j : ℕ) (v : Fin (j + 1) → ℝ) :
    memJumpNormalDomain μ j v ↔ match j, v with
      | 0, _ => True | 1, _ => True
      | n + 2, w => jumpNormalComb μ (n + 1) (w ∘ Fin.succAbove 1) ∈ Icc (0 : ℝ) 1 ∧
          jumpNormalComb μ (n + 1) (w ∘ Fin.succAbove 0) ∈ Icc (0 : ℝ) 1 := by
  cases j with | zero => rfl | succ j' => cases j' <;> rfl

@[simp, grind =] theorem memJumpNormalDomain_zero (μ : Measure ℕ) (v : Fin 1 → ℝ) :
    memJumpNormalDomain μ 0 v ↔ True := Iff.rfl
@[simp, grind =] theorem memJumpNormalDomain_one (μ : Measure ℕ) (v : Fin 2 → ℝ) :
    memJumpNormalDomain μ 1 v ↔ True := Iff.rfl
@[simp, grind =] theorem memJumpNormalDomain_succ_succ (μ : Measure ℕ) (n : ℕ)
    (v : Fin (n + 3) → ℝ) : memJumpNormalDomain μ (n + 2) v ↔
      jumpNormalComb μ (n + 1) (v ∘ Fin.succAbove 1) ∈ Icc (0 : ℝ) 1 ∧
        jumpNormalComb μ (n + 1) (v ∘ Fin.succAbove 0) ∈ Icc (0 : ℝ) 1 := Iff.rfl

/-- Recursive step for $g_{j+1}$ evaluated along `jumpFVec`. -/
theorem jumpNormalComb_jumpFVec_succ (μ : Measure ℕ) {k j : ℕ} (hj1 : 1 ≤ j) (hjk : j < k)
    (i : ℕ) (x : ℝ) :
    jumpNormalComb μ (j + 1) (jumpFVec μ k (j + 1) i x) =
      TauCeti.Probability.pgf id μ (jumpNormalComb μ j (jumpFVec μ k j i x)) -
        TauCeti.Probability.pgf id μ (jumpNormalComb μ j (jumpFVec μ k j (k - j) x)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj1
  rw [jumpNormalComb_succ_succ, jumpFVec_comp_succAbove_one μ hjk,
    jumpFVec_comp_succAbove_zero μ hjk]

/-- The $k$-jump normal-game fixed-point operator $H_k(x) = G_\mu(g_k(F_0(x), \dots, F_k(x)))$. -/
def jumpNormalMap (μ : Measure ℕ) (k : ℕ) (x : ℝ) : ℝ :=
  TauCeti.Probability.pgf id μ (jumpNormalComb μ k fun m : Fin (k + 1) ↦ jumpF μ m x)

/-- Definitional unfolding of `jumpNormalMap`. -/
theorem jumpNormalMap_def (μ : Measure ℕ) (k : ℕ) (x : ℝ) : jumpNormalMap μ k x =
    TauCeti.Probability.pgf id μ (jumpNormalComb μ k fun m : Fin (k + 1) ↦ jumpF μ m x) := rfl

/-- Representation of $H_k(x)$ in terms of `jumpFVec`. -/
theorem jumpNormalMap_eq_jumpFVec (μ : Measure ℕ) (k : ℕ) (x : ℝ) : jumpNormalMap μ k x =
    TauCeti.Probability.pgf id μ (jumpNormalComb μ k (jumpFVec μ k k 0 x)) := by
  rw [jumpNormalMap_def, jumpFVec_self_zero]

private lemma jumpNormalMap_eq_aux (μ : Measure ℕ) (k : ℕ) :
    jumpNormalMap μ k = jumpMapAux μ 0 k := by
  ext x; rw [jumpNormalMap_eq_jumpFVec, jumpMapAux, jumpNormalComb_eq_aux, zero_add, sub_zero]

@[simp, grind =] theorem jumpNormalMap_zero_arg (μ : Measure ℕ) [IsProbabilityMeasure μ] (k : ℕ) :
    jumpNormalMap μ k 0 = μ.real {0} := by
  rw [jumpNormalMap_def, show (fun m : Fin (k + 1) ↦ jumpF μ m 0) = fun _ ↦ (1 : ℝ) from
    funext fun m ↦ jumpF_eval_zero μ m, jumpNormalComb_const, TauCeti.Probability.pgf_zero]

/-- Explicit $1$-jump formula $H_1(x) = G_\mu(1 - G_\mu(1 - x))$. -/
theorem jumpNormalMap_one_eq (μ : Measure ℕ) (x : ℝ) : jumpNormalMap μ 1 x =
    TauCeti.Probability.pgf id μ (1 - TauCeti.Probability.pgf id μ (1 - x)) := by
  rw [jumpNormalMap_def, jumpNormalComb_one]; rfl

section NormalProperties

variable (μ : Measure ℕ) [IsProbabilityMeasure μ] (hμ0 : 0 < μ.real {0}) (hμ0_lt : μ.real {0} < 1)
include hμ0 hμ0_lt

/-- Antitonicity of $g_j(F_i(x), F_{k-j+1}(x), \dots, F_k(x))$ in $i$ on $[0, c_{k-1}]$. -/
theorem jumpNormalComb_jumpFVec_antitone {k j i₁ i₂ : ℕ} (hk : 1 ≤ k) (hj1 : 1 ≤ j)
    (hjk : j ≤ k) (hi₁₂ : i₁ ≤ i₂) (hi₂ : i₂ ≤ k - j) {x : ℝ}
    (hx : x ∈ Icc 0 (jumpFixedPt μ (k - 1))) :
    jumpNormalComb μ j (jumpFVec μ k j i₂ x) ≤ jumpNormalComb μ j (jumpFVec μ k j i₁ x) := by
  simpa only [jumpNormalComb_eq_aux] using
    (jumpCombAux_jumpFVec_bundle μ hμ0 hμ0_lt le_rfl hμ0.le hk hj1 hjk).1 i₁ i₂ hi₁₂ hi₂ x hx
/-- Enclosure $g_j(F_i(x), F_{k-j+1}(x), \dots, F_k(x)) \in [0, 1]$ on $[0, c_{k-1}]$. -/
theorem jumpNormalComb_jumpFVec_mem_Icc {k j i : ℕ} (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hjk : j ≤ k)
    (hi : i ≤ k - j) {x : ℝ} (hx : x ∈ Icc 0 (jumpFixedPt μ (k - 1))) :
    jumpNormalComb μ j (jumpFVec μ k j i x) ∈ Icc (0 : ℝ) 1 := by
  simp only [jumpNormalComb_eq_aux]
  have h := (jumpCombAux_jumpFVec_bundle μ hμ0 hμ0_lt le_rfl hμ0.le hk hj1 hjk).2.1 i hi x hx
  exact ⟨h.1, h.2.trans (by linarith [hμ0])⟩
/-- Strict upper bound $g_j(F_i(x), F_{k-j+1}(x), \dots, F_k(x)) < 1$ on $[0, c_{k-1}]$. -/
theorem jumpNormalComb_jumpFVec_lt_one {k j i : ℕ} (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hjk : j ≤ k)
    (hi : i ≤ k - j) {x : ℝ} (hx : x ∈ Icc 0 (jumpFixedPt μ (k - 1))) :
    jumpNormalComb μ j (jumpFVec μ k j i x) < 1 := by
  simp only [jumpNormalComb_eq_aux]
  linarith [(jumpCombAux_jumpFVec_bundle μ hμ0 hμ0_lt le_rfl hμ0.le hk hj1 hjk).2.1 i hi x hx |>.2]
/-- Membership of $(F_i(x), F_{k-j+1}(x), \dots, F_k(x))$ in $\mathcal{D}_j$ on $[0, c_{k-1}]$. -/
theorem jumpFVec_mem_jumpNormalDomain {k j i : ℕ} (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hjk : j ≤ k)
    (hi : i ≤ k - j) {x : ℝ} (hx : x ∈ Icc 0 (jumpFixedPt μ (k - 1))) :
    memJumpNormalDomain μ j (jumpFVec μ k j i x) := by
  cases j with | zero => exact absurd hj1 (by omega) | succ j' => cases j' with
  | zero => simp | succ n =>
    rw [memJumpNormalDomain_succ_succ, jumpFVec_comp_succAbove_one μ (by omega),
      jumpFVec_comp_succAbove_zero μ (by omega)]
    exact ⟨jumpNormalComb_jumpFVec_mem_Icc μ hμ0 hμ0_lt hk (by omega) (by omega) (by omega) hx,
      jumpNormalComb_jumpFVec_mem_Icc μ hμ0 hμ0_lt hk (by omega) (by omega) le_rfl hx⟩
/-- Continuity of $x \mapsto g_j(F_i(x), F_{k-j+1}(x), \dots, F_k(x))$ on $[0, c_{k-1}]$. -/
theorem continuousOn_jumpNormalComb_jumpFVec {k j : ℕ} (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hjk : j ≤ k)
    {i : ℕ} (hi : i ≤ k - j) : ContinuousOn (fun x ↦ jumpNormalComb μ j (jumpFVec μ k j i x))
      (Icc 0 (jumpFixedPt μ (k - 1))) := by
  simpa only [jumpNormalComb_eq_aux] using
    continuousOn_jumpCombAux_jumpFVec μ hμ0 hμ0_lt le_rfl hμ0.le hk hj1 hjk i hi
/-- Differentiability of $t \mapsto g_j(F_i(t), F_{k-j+1}(t), \dots, F_k(t))$ on $(0, c_{k-1}]$. -/
theorem differentiableAt_jumpNormalComb_jumpFVec {k j : ℕ} (hk : 1 ≤ k) (hj1 : 1 ≤ j)
    (hjk : j ≤ k) {i : ℕ} (hi : i ≤ k - j) {x : ℝ} (hx : x ∈ Ioc 0 (jumpFixedPt μ (k - 1))) :
    DifferentiableAt ℝ (fun t ↦ jumpNormalComb μ j (jumpFVec μ k j i t)) x := by
  simpa only [jumpNormalComb_eq_aux] using
    differentiableAt_jumpCombAux_jumpFVec μ hμ0 hμ0_lt le_rfl hμ0.le hk hj1 hjk i hi x hx
      (Or.inr hμ0)
/-- Nonnegativity of $\frac{\mathrm{d}}{\mathrm{d}t} g_j(1, F_{k-j+1}(t), \dots, F_k(t))$ on
$(0, c_{k-1}]$. -/
theorem deriv_jumpNormalComb_jumpFVec_nonneg {k j : ℕ} (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hjk : j ≤ k)
    {x : ℝ} (hx : x ∈ Ioc 0 (jumpFixedPt μ (k - 1))) :
    0 ≤ deriv (fun t ↦ jumpNormalComb μ j (jumpFVec μ k j 0 t)) x := by
  simpa only [jumpNormalComb_eq_aux] using
    (deriv_jumpCombAux_jumpFVec_bundle μ hμ0 hμ0_lt le_rfl hμ0.le hk hj1 hjk hx (Or.inr hμ0)).1
/-- Derivative comparison for $g_j$ on $(0, c_{k-1}]$: for $i \le k - j$, the derivative at $F_i$
is bounded above by the derivative at $F_0 = 1$. -/
theorem deriv_jumpNormalComb_jumpFVec_le {k j i : ℕ} (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hjk : j ≤ k)
    (hi : i ≤ k - j) {x : ℝ} (hx : x ∈ Ioc 0 (jumpFixedPt μ (k - 1))) :
    deriv (fun t ↦ jumpNormalComb μ j (jumpFVec μ k j i t)) x ≤
      deriv (fun t ↦ jumpNormalComb μ j (jumpFVec μ k j 0 t)) x := by
  simpa only [jumpNormalComb_eq_aux] using
    (deriv_jumpCombAux_jumpFVec_bundle μ hμ0 hμ0_lt le_rfl hμ0.le hk hj1 hjk hx
      (Or.inr hμ0)).2 i hi
/-- Continuity of $H_k$ on $[0, c_{k-1}]$ for $k \ge 1$. -/
theorem continuousOn_jumpNormalMap {k : ℕ} (hk : 1 ≤ k) :
    ContinuousOn (jumpNormalMap μ k) (Icc 0 (jumpFixedPt μ (k - 1))) :=
  jumpNormalMap_eq_aux μ k ▸ continuousOn_jumpMapAux μ hμ0 hμ0_lt le_rfl hμ0.le hk
/-- Differentiability of $H_k$ on $(0, c_{k-1}]$ for $k \ge 1$. -/
theorem differentiableOn_jumpNormalMap {k : ℕ} (hk : 1 ≤ k) :
    DifferentiableOn ℝ (jumpNormalMap μ k) (Ioc 0 (jumpFixedPt μ (k - 1))) := fun _ hx ↦
  (jumpNormalMap_eq_aux μ k ▸ differentiableAt_jumpMapAux μ hμ0 hμ0_lt le_rfl hμ0.le hk hx
    (Or.inr hμ0)).differentiableWithinAt
/-- Nonnegativity of $H_k'$ on $(0, c_{k-1}]$ for $k \ge 1$. -/
theorem deriv_jumpNormalMap_nonneg {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : x ∈ Ioc 0 (jumpFixedPt μ (k - 1))) : 0 ≤ deriv (jumpNormalMap μ k) x :=
  jumpNormalMap_eq_aux μ k ▸ deriv_jumpMapAux_nonneg μ hμ0 hμ0_lt le_rfl hμ0.le hk hx (Or.inr hμ0)
/-- Monotonicity of $H_k$ on $[0, c_{k-1}]$ for $k \ge 1$. -/
theorem jumpNormalMap_monotoneOn {k : ℕ} (hk : 1 ≤ k) :
    MonotoneOn (jumpNormalMap μ k) (Icc 0 (jumpFixedPt μ (k - 1))) :=
  jumpNormalMap_eq_aux μ k ▸ jumpMapAux_monotoneOn μ hμ0 hμ0_lt le_rfl hμ0.le hk
/-- Mapping property $H_k([0, c_{k-1}]) \subseteq [0, 1]$ for $k \ge 1$. -/
theorem jumpNormalMap_mapsTo_Icc {k : ℕ} (hk : 1 ≤ k) :
    MapsTo (jumpNormalMap μ k) (Icc 0 (jumpFixedPt μ (k - 1))) (Icc 0 1) := fun x hx ↦ by
  rw [jumpNormalMap_eq_jumpFVec]
  exact pgf_mapsTo_Icc μ
    (jumpNormalComb_jumpFVec_mem_Icc μ hμ0 hμ0_lt hk hk le_rfl (Nat.zero_le _) hx)

/-- Pattern identity at $c_k$: $g_j(F_i(c_k), F_{k-j+1}(c_k), \dots, F_k(c_k)) =
F_{j+i-1}(c_k) - c_k$. -/
theorem jumpNormalComb_jumpFVec_jumpFixedPt {k j : ℕ} (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    ∀ i : ℕ, i ≤ k - j → jumpNormalComb μ j (jumpFVec μ k j i (jumpFixedPt μ k)) =
      jumpF μ (j + i - 1) (jumpFixedPt μ k) - jumpFixedPt μ k := fun i hi ↦ by
  have h := jumpCombAux_jumpFVec_of_sub_root μ 0 hk hj1 hjk (c := jumpFixedPt μ k)
    (by rw [jumpF_jumpFixedPt_eq μ hμ0 hμ0_lt k, sub_zero]) i hi
  simpa [jumpNormalComb_eq_aux] using h

/-- $c_k$ is a fixed point of $H_k$ for every $k \ge 1$. -/
theorem jumpNormalMap_jumpFixedPt_eq {k : ℕ} (hk : 1 ≤ k) :
    jumpNormalMap μ k (jumpFixedPt μ k) = jumpFixedPt μ k := by
  rw [jumpNormalMap_eq_jumpFVec,
    jumpNormalComb_jumpFVec_jumpFixedPt μ hμ0 hμ0_lt hk hk le_rfl 0 (Nat.zero_le _),
    ← jumpF_succ, show k + 0 - 1 + 1 = k from by omega, jumpF_jumpFixedPt_eq μ hμ0 hμ0_lt k]

end NormalProperties
end NormalGameFunctions

/-! ### 6. Mis\`{e}re combinators `γⱼ`, domain `𝒟'ⱼ`, map `Jₖ`, and intersection `ĉₖ` -/
section MisereGameFunctions

/-- Mis\`{e}re-game recursive combinators $\gamma_j : \mathbb{R}^{j+1} \to \mathbb{R}$. -/
def jumpMisereComb (μ : Measure ℕ) : (j : ℕ) → (Fin (j + 1) → ℝ) → ℝ
  | 0, _ => 0
  | 1, v => v 0 - v 1
  | n + 2, v =>
      TauCeti.Probability.pgf id μ (μ.real {0} + jumpMisereComb μ (n + 1) (v ∘ Fin.succAbove 1)) -
        TauCeti.Probability.pgf id μ
          (μ.real {0} + jumpMisereComb μ (n + 1) (v ∘ Fin.succAbove 0))

/-- Definitional unfolding of `jumpMisereComb`. -/
theorem jumpMisereComb_def (μ : Measure ℕ) (j : ℕ) (v : Fin (j + 1) → ℝ) :
    jumpMisereComb μ j v = match j, v with
      | 0, _ => 0 | 1, w => w 0 - w 1
      | n + 2, w => TauCeti.Probability.pgf id μ
            (μ.real {0} + jumpMisereComb μ (n + 1) (w ∘ Fin.succAbove 1)) -
          TauCeti.Probability.pgf id μ
            (μ.real {0} + jumpMisereComb μ (n + 1) (w ∘ Fin.succAbove 0)) := by
  cases j with | zero => rfl | succ j' => cases j' <;> rfl

@[simp, grind =] theorem jumpMisereComb_zero (μ : Measure ℕ) (v : Fin 1 → ℝ) :
    jumpMisereComb μ 0 v = 0 := rfl
@[simp, grind =] theorem jumpMisereComb_one (μ : Measure ℕ) (v : Fin 2 → ℝ) :
    jumpMisereComb μ 1 v = v 0 - v 1 := rfl
@[simp, grind =] theorem jumpMisereComb_succ_succ (μ : Measure ℕ) (n : ℕ)
    (v : Fin (n + 3) → ℝ) : jumpMisereComb μ (n + 2) v =
      TauCeti.Probability.pgf id μ (μ.real {0} + jumpMisereComb μ (n + 1) (v ∘ Fin.succAbove 1)) -
        TauCeti.Probability.pgf id μ
          (μ.real {0} + jumpMisereComb μ (n + 1) (v ∘ Fin.succAbove 0)) := rfl
@[simp] theorem jumpMisereComb_const (μ : Measure ℕ) (j : ℕ) (c : ℝ) :
    jumpMisereComb μ j (fun _ ↦ c) = 0 := by
  cases j with | zero => rfl | succ j' =>
    cases j' with | zero => simp | succ _ => simp [Function.comp_def]

private lemma jumpMisereComb_eq_aux (μ : Measure ℕ) :
    ∀ (j : ℕ) (v : Fin (j + 1) → ℝ), jumpMisereComb μ j v = jumpCombAux μ (μ.real {0}) j v := by
  intro j; induction j with | zero => intro _; rfl | succ j' ih =>
    cases j' with | zero => intro _; rfl | succ _ => intro _; simp [jumpCombAux, ih]

/-- Admissible domain $\mathcal{D}'_j \subseteq \mathbb{R}^{j+1}$ for $\gamma_j$. -/
def memJumpMisereDomain (μ : Measure ℕ) : (j : ℕ) → (Fin (j + 1) → ℝ) → Prop
  | 0, _ => True
  | 1, _ => True
  | n + 2, v => μ.real {0} + jumpMisereComb μ (n + 1) (v ∘ Fin.succAbove 1) ∈ Icc (0 : ℝ) 1 ∧
      μ.real {0} + jumpMisereComb μ (n + 1) (v ∘ Fin.succAbove 0) ∈ Icc (0 : ℝ) 1

/-- Definitional unfolding of `memJumpMisereDomain`. -/
theorem memJumpMisereDomain_def (μ : Measure ℕ) (j : ℕ) (v : Fin (j + 1) → ℝ) :
    memJumpMisereDomain μ j v ↔ match j, v with
      | 0, _ => True | 1, _ => True
      | n + 2, w => μ.real {0} + jumpMisereComb μ (n + 1) (w ∘ Fin.succAbove 1) ∈ Icc (0 : ℝ) 1 ∧
          μ.real {0} + jumpMisereComb μ (n + 1) (w ∘ Fin.succAbove 0) ∈ Icc (0 : ℝ) 1 := by
  cases j with | zero => rfl | succ j' => cases j' <;> rfl

@[simp, grind =] theorem memJumpMisereDomain_zero (μ : Measure ℕ) (v : Fin 1 → ℝ) :
    memJumpMisereDomain μ 0 v ↔ True := Iff.rfl
@[simp, grind =] theorem memJumpMisereDomain_one (μ : Measure ℕ) (v : Fin 2 → ℝ) :
    memJumpMisereDomain μ 1 v ↔ True := Iff.rfl
@[simp, grind =] theorem memJumpMisereDomain_succ_succ (μ : Measure ℕ) (n : ℕ)
    (v : Fin (n + 3) → ℝ) : memJumpMisereDomain μ (n + 2) v ↔
      μ.real {0} + jumpMisereComb μ (n + 1) (v ∘ Fin.succAbove 1) ∈ Icc (0 : ℝ) 1 ∧
        μ.real {0} + jumpMisereComb μ (n + 1) (v ∘ Fin.succAbove 0) ∈ Icc (0 : ℝ) 1 := Iff.rfl

/-- Recursive step for $\gamma_{j+1}$ evaluated along `jumpFVec`. -/
theorem jumpMisereComb_jumpFVec_succ (μ : Measure ℕ) {k j : ℕ} (hj1 : 1 ≤ j) (hjk : j < k)
    (i : ℕ) (x : ℝ) :
    jumpMisereComb μ (j + 1) (jumpFVec μ k (j + 1) i x) =
      TauCeti.Probability.pgf id μ (μ.real {0} + jumpMisereComb μ j (jumpFVec μ k j i x)) -
        TauCeti.Probability.pgf id μ
          (μ.real {0} + jumpMisereComb μ j (jumpFVec μ k j (k - j) x)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj1
  rw [jumpMisereComb_succ_succ, jumpFVec_comp_succAbove_one μ hjk,
    jumpFVec_comp_succAbove_zero μ hjk]

/-- The $k$-jump mis\`{e}re-game fixed-point operator
$J_k(x) = G_\mu(\mu(\{0\}) + \gamma_k(F_0(x), \dots, F_k(x))) - \mu(\{0\})$. -/
def jumpMisereMap (μ : Measure ℕ) (k : ℕ) (x : ℝ) : ℝ :=
  TauCeti.Probability.pgf id μ
      (μ.real {0} + jumpMisereComb μ k fun m : Fin (k + 1) ↦ jumpF μ m x) - μ.real {0}

/-- Definitional unfolding of `jumpMisereMap`. -/
theorem jumpMisereMap_def (μ : Measure ℕ) (k : ℕ) (x : ℝ) : jumpMisereMap μ k x =
    TauCeti.Probability.pgf id μ
      (μ.real {0} + jumpMisereComb μ k fun m : Fin (k + 1) ↦ jumpF μ m x) - μ.real {0} := rfl

/-- Representation of $J_k(x)$ in terms of `jumpFVec`. -/
theorem jumpMisereMap_eq_jumpFVec (μ : Measure ℕ) (k : ℕ) (x : ℝ) : jumpMisereMap μ k x =
    TauCeti.Probability.pgf id μ (μ.real {0} + jumpMisereComb μ k (jumpFVec μ k k 0 x)) -
      μ.real {0} := by rw [jumpMisereMap_def, jumpFVec_self_zero]

private lemma jumpMisereMap_eq_aux (μ : Measure ℕ) (k : ℕ) :
    jumpMisereMap μ k = jumpMapAux μ (μ.real {0}) k := by
  ext x; rw [jumpMisereMap_eq_jumpFVec, jumpMapAux, jumpMisereComb_eq_aux]

@[simp, grind =] theorem jumpMisereMap_zero_arg (μ : Measure ℕ) [IsProbabilityMeasure μ] (k : ℕ) :
    jumpMisereMap μ k 0 = TauCeti.Probability.pgf id μ (μ.real {0}) - μ.real {0} := by
  rw [jumpMisereMap_def, show (fun m : Fin (k + 1) ↦ jumpF μ m 0) = fun _ ↦ (1 : ℝ) from
    funext fun m ↦ jumpF_eval_zero μ m, jumpMisereComb_const, add_zero]

/-- Explicit $1$-jump mis\`{e}re formula. -/
theorem jumpMisereMap_one_eq (μ : Measure ℕ) (x : ℝ) : jumpMisereMap μ 1 x =
    TauCeti.Probability.pgf id μ (μ.real {0} + (1 - TauCeti.Probability.pgf id μ (1 - x))) -
      μ.real {0} := by rw [jumpMisereMap_def, jumpMisereComb_one]; rfl

/-- The intersection $\hat{c}_k \in (0, c_{k-1})$ of $F_k$ and $J_k + \mu(\{0\})$. -/
def jumpMisereFixedPt (μ : Measure ℕ) (k : ℕ) : ℝ :=
  Classical.epsilon fun c ↦
    c ∈ Ioo 0 (jumpFixedPt μ (k - 1)) ∧ jumpF μ k c = jumpMisereMap μ k c + μ.real {0}

/-- Definitional unfolding of `jumpMisereFixedPt`. -/
theorem jumpMisereFixedPt_def (μ : Measure ℕ) (k : ℕ) : jumpMisereFixedPt μ k =
    Classical.epsilon fun c ↦
      c ∈ Ioo 0 (jumpFixedPt μ (k - 1)) ∧ jumpF μ k c = jumpMisereMap μ k c + μ.real {0} := rfl

section MisereProperties

variable (μ : Measure ℕ) [IsProbabilityMeasure μ] (hμ0 : 0 < μ.real {0}) (hμ0_lt : μ.real {0} < 1)
include hμ0 hμ0_lt

/-- Positivity $J_k(0) > 0$ when $0 < \mu(\{0\}) < 1$. -/
theorem jumpMisereMap_zero_pos (k : ℕ) : 0 < jumpMisereMap μ k 0 := by
  rw [jumpMisereMap_zero_arg]
  have hlt := pgf_strictMonoOn μ hμ0_lt ⟨le_rfl, zero_le_one⟩ ⟨hμ0.le, hμ0_lt.le⟩ hμ0
  rw [TauCeti.Probability.pgf_zero] at hlt; linarith

/-- Antitonicity of $\gamma_j(F_i(x), F_{k-j+1}(x), \dots, F_k(x))$ in $i$ on $[0, c_{k-1}]$. -/
theorem jumpMisereComb_jumpFVec_antitone {k j i₁ i₂ : ℕ} (hk : 1 ≤ k) (hj1 : 1 ≤ j)
    (hjk : j ≤ k) (hi₁₂ : i₁ ≤ i₂) (hi₂ : i₂ ≤ k - j) {x : ℝ}
    (hx : x ∈ Icc 0 (jumpFixedPt μ (k - 1))) :
    jumpMisereComb μ j (jumpFVec μ k j i₂ x) ≤ jumpMisereComb μ j (jumpFVec μ k j i₁ x) := by
  simpa only [jumpMisereComb_eq_aux] using
    (jumpCombAux_jumpFVec_bundle μ hμ0 hμ0_lt hμ0.le le_rfl hk hj1 hjk).1 i₁ i₂ hi₁₂ hi₂ x hx
/-- Enclosure $\gamma_j(F_i(x), F_{k-j+1}(x), \dots, F_k(x)) \in [0, 1 - \mu(\{0\})]$ on
$[0, c_{k-1}]$. -/
theorem jumpMisereComb_jumpFVec_mem_Icc {k j i : ℕ} (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hjk : j ≤ k)
    (hi : i ≤ k - j) {x : ℝ} (hx : x ∈ Icc 0 (jumpFixedPt μ (k - 1))) :
    jumpMisereComb μ j (jumpFVec μ k j i x) ∈ Icc 0 (1 - μ.real {0}) := by
  simpa only [jumpMisereComb_eq_aux] using
    (jumpCombAux_jumpFVec_bundle μ hμ0 hμ0_lt hμ0.le le_rfl hk hj1 hjk).2.1 i hi x hx
/-- Shifted unit-interval enclosure $\mu(\{0\}) + \gamma_j(F_i(x), \dots, F_k(x)) \in [0, 1]$ on
$[0, c_{k-1}]$. -/
theorem add_jumpMisereComb_jumpFVec_mem_Icc {k j i : ℕ} (hk : 1 ≤ k) (hj1 : 1 ≤ j)
    (hjk : j ≤ k) (hi : i ≤ k - j) {x : ℝ} (hx : x ∈ Icc 0 (jumpFixedPt μ (k - 1))) :
    μ.real {0} + jumpMisereComb μ j (jumpFVec μ k j i x) ∈ Icc 0 1 := by
  have h := jumpMisereComb_jumpFVec_mem_Icc μ hμ0 hμ0_lt hk hj1 hjk hi hx
  exact ⟨by linarith [hμ0, h.1], by linarith [h.2]⟩
/-- Strict upper bound $\gamma_j(F_i(x), \dots, F_k(x)) < 1 - \mu(\{0\})$ on $[0, c_{k-1})$. -/
theorem jumpMisereComb_jumpFVec_lt_one_sub {k j i : ℕ} (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hjk : j ≤ k)
    (hi : i ≤ k - j) {x : ℝ} (hx : x ∈ Ico 0 (jumpFixedPt μ (k - 1))) :
    jumpMisereComb μ j (jumpFVec μ k j i x) < 1 - μ.real {0} := by
  simp only [jumpMisereComb_eq_aux]
  linarith [(jumpCombAux_jumpFVec_bundle μ hμ0 hμ0_lt hμ0.le le_rfl hk hj1 hjk).2.2
    i hi x ⟨hx.1, hx.2.le⟩ (Or.inl hx.2)]
/-- Membership of $(F_i(x), F_{k-j+1}(x), \dots, F_k(x))$ in $\mathcal{D}'_j$ on $[0, c_{k-1}]$. -/
theorem jumpFVec_mem_jumpMisereDomain {k j i : ℕ} (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hjk : j ≤ k)
    (hi : i ≤ k - j) {x : ℝ} (hx : x ∈ Icc 0 (jumpFixedPt μ (k - 1))) :
    memJumpMisereDomain μ j (jumpFVec μ k j i x) := by
  cases j with | zero => exact absurd hj1 (by omega) | succ j' => cases j' with
  | zero => simp | succ n =>
    rw [memJumpMisereDomain_succ_succ, jumpFVec_comp_succAbove_one μ (by omega),
      jumpFVec_comp_succAbove_zero μ (by omega)]
    exact ⟨add_jumpMisereComb_jumpFVec_mem_Icc μ hμ0 hμ0_lt hk (by omega) (by omega)
        (by omega) hx,
      add_jumpMisereComb_jumpFVec_mem_Icc μ hμ0 hμ0_lt hk (by omega) (by omega) le_rfl hx⟩
/-- Continuity of $x \mapsto \gamma_j(F_i(x), F_{k-j+1}(x), \dots, F_k(x))$ on $[0, c_{k-1}]$. -/
theorem continuousOn_jumpMisereComb_jumpFVec {k j : ℕ} (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hjk : j ≤ k)
    {i : ℕ} (hi : i ≤ k - j) : ContinuousOn (fun x ↦ jumpMisereComb μ j (jumpFVec μ k j i x))
      (Icc 0 (jumpFixedPt μ (k - 1))) := by
  simpa only [jumpMisereComb_eq_aux] using
    continuousOn_jumpCombAux_jumpFVec μ hμ0 hμ0_lt hμ0.le le_rfl hk hj1 hjk i hi
/-- Differentiability of $t \mapsto \gamma_j(F_i(t), F_{k-j+1}(t), \dots, F_k(t))$ on
$(0, c_{k-1})$. -/
theorem differentiableAt_jumpMisereComb_jumpFVec {k j : ℕ} (hk : 1 ≤ k) (hj1 : 1 ≤ j)
    (hjk : j ≤ k) {i : ℕ} (hi : i ≤ k - j) {x : ℝ} (hx : x ∈ Ioo 0 (jumpFixedPt μ (k - 1))) :
    DifferentiableAt ℝ (fun t ↦ jumpMisereComb μ j (jumpFVec μ k j i t)) x := by
  simpa only [jumpMisereComb_eq_aux] using
    differentiableAt_jumpCombAux_jumpFVec μ hμ0 hμ0_lt hμ0.le le_rfl hk hj1 hjk i hi x
      ⟨hx.1, hx.2.le⟩ (Or.inl hx.2)
/-- Nonnegativity of $\frac{\mathrm{d}}{\mathrm{d}t} \gamma_j(1, F_{k-j+1}(t), \dots, F_k(t))$ on
$(0, c_{k-1})$. -/
theorem deriv_jumpMisereComb_jumpFVec_nonneg {k j : ℕ} (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hjk : j ≤ k)
    {x : ℝ} (hx : x ∈ Ioo 0 (jumpFixedPt μ (k - 1))) :
    0 ≤ deriv (fun t ↦ jumpMisereComb μ j (jumpFVec μ k j 0 t)) x := by
  simpa only [jumpMisereComb_eq_aux] using
    (deriv_jumpCombAux_jumpFVec_bundle μ hμ0 hμ0_lt hμ0.le le_rfl hk hj1 hjk
      ⟨hx.1, hx.2.le⟩ (Or.inl hx.2)).1
/-- Derivative comparison for $\gamma_j$ on $(0, c_{k-1})$: for $i \le k - j$, the derivative at
$F_i$ is bounded above by the derivative at $F_0 = 1$. -/
theorem deriv_jumpMisereComb_jumpFVec_le {k j i : ℕ} (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hjk : j ≤ k)
    (hi : i ≤ k - j) {x : ℝ} (hx : x ∈ Ioo 0 (jumpFixedPt μ (k - 1))) :
    deriv (fun t ↦ jumpMisereComb μ j (jumpFVec μ k j i t)) x ≤
      deriv (fun t ↦ jumpMisereComb μ j (jumpFVec μ k j 0 t)) x := by
  simpa only [jumpMisereComb_eq_aux] using
    (deriv_jumpCombAux_jumpFVec_bundle μ hμ0 hμ0_lt hμ0.le le_rfl hk hj1 hjk
      ⟨hx.1, hx.2.le⟩ (Or.inl hx.2)).2 i hi
/-- Continuity of $J_k$ on $[0, c_{k-1}]$ for $k \ge 1$. -/
theorem continuousOn_jumpMisereMap {k : ℕ} (hk : 1 ≤ k) :
    ContinuousOn (jumpMisereMap μ k) (Icc 0 (jumpFixedPt μ (k - 1))) :=
  jumpMisereMap_eq_aux μ k ▸ continuousOn_jumpMapAux μ hμ0 hμ0_lt hμ0.le le_rfl hk
/-- Differentiability of $J_k$ on $(0, c_{k-1})$ for $k \ge 1$. -/
theorem differentiableOn_jumpMisereMap {k : ℕ} (hk : 1 ≤ k) :
    DifferentiableOn ℝ (jumpMisereMap μ k) (Ioo 0 (jumpFixedPt μ (k - 1))) := fun _ hx ↦
  (jumpMisereMap_eq_aux μ k ▸ differentiableAt_jumpMapAux μ hμ0 hμ0_lt hμ0.le le_rfl hk
    ⟨hx.1, hx.2.le⟩ (Or.inl hx.2)).differentiableWithinAt
/-- Nonnegativity of $J_k'$ on $(0, c_{k-1})$ for $k \ge 1$. -/
theorem deriv_jumpMisereMap_nonneg {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : x ∈ Ioo 0 (jumpFixedPt μ (k - 1))) : 0 ≤ deriv (jumpMisereMap μ k) x :=
  jumpMisereMap_eq_aux μ k ▸
    deriv_jumpMapAux_nonneg μ hμ0 hμ0_lt hμ0.le le_rfl hk ⟨hx.1, hx.2.le⟩ (Or.inl hx.2)
/-- Monotonicity of $J_k$ on $[0, c_{k-1}]$ for $k \ge 1$. -/
theorem jumpMisereMap_monotoneOn {k : ℕ} (hk : 1 ≤ k) :
    MonotoneOn (jumpMisereMap μ k) (Icc 0 (jumpFixedPt μ (k - 1))) :=
  jumpMisereMap_eq_aux μ k ▸ jumpMapAux_monotoneOn μ hμ0 hμ0_lt hμ0.le le_rfl hk

/-- Mapping property $J_k([0, c_{k-1}]) \subseteq [0, 1]$ for $k \ge 1$. -/
theorem jumpMisereMap_mapsTo_Icc {k : ℕ} (hk : 1 ≤ k) :
    MapsTo (jumpMisereMap μ k) (Icc 0 (jumpFixedPt μ (k - 1))) (Icc 0 1) := fun x hx ↦ by
  rw [jumpMisereMap_eq_jumpFVec]
  have hm := add_jumpMisereComb_jumpFVec_mem_Icc μ hμ0 hμ0_lt hk hk le_rfl (Nat.zero_le _) hx
  have hge := pgf_monotoneOn μ ⟨le_rfl, zero_le_one⟩ hm hm.1
  rw [TauCeti.Probability.pgf_zero] at hge
  exact ⟨sub_nonneg.mpr hge, by linarith [(pgf_mapsTo_Icc μ hm).2, hμ0]⟩

private lemma exists_sub_root_and_misere_fix {k : ℕ} (hk : 1 ≤ k) :
    ∃ c ∈ Ioo 0 (jumpFixedPt μ (k - 1)),
      jumpF μ k c - μ.real {0} = c ∧ jumpMisereMap μ k c = c := by
  have hc_pos := jumpFixedPt_pos μ hμ0 hμ0_lt (k - 1)
  have h0_pos : 0 < jumpF μ k 0 - μ.real {0} - 0 := by rw [jumpF_eval_zero]; linarith [hμ0_lt]
  have hc_neg : jumpF μ k (jumpFixedPt μ (k - 1)) - μ.real {0} - jumpFixedPt μ (k - 1) < 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Nat.add_sub_cancel, jumpF_succ, jumpF_jumpFixedPt_eq μ hμ0 hμ0_lt m, sub_self,
      TauCeti.Probability.pgf_zero]
    linarith [jumpFixedPt_pos μ hμ0 hμ0_lt m]
  obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc' hc_pos.le
    (((jumpF_continuousOn μ hμ0 hμ0_lt k).sub continuousOn_const).sub continuousOn_id)
    ⟨hc_neg.le, h0_pos.le⟩
  have hc_root : jumpF μ k c - μ.real {0} = c := by simpa [sub_eq_zero] using hc_eq
  refine ⟨c, ⟨lt_of_le_of_ne hc_mem.1 (by rintro rfl; linarith),
    lt_of_le_of_ne hc_mem.2 (by rintro rfl; linarith)⟩, hc_root, ?_⟩
  rw [jumpMisereMap_eq_jumpFVec]
  have hcomb := jumpCombAux_jumpFVec_of_sub_root μ (μ.real {0}) hk hk le_rfl hc_root 0
    (Nat.zero_le _)
  rw [← jumpMisereComb_eq_aux] at hcomb
  rw [hcomb, show μ.real {0} + (jumpF μ (k + 0 - 1) c - c - μ.real {0}) =
    jumpF μ (k - 1) c - c from by simp only [add_zero]; ring,
    ← jumpF_succ, Nat.sub_add_cancel hk]; linarith

/-- Uniqueness of the intersection $\hat{c}_k \in (0, c_{k-1})$ solving
$F_k(c) = J_k(c) + \mu(\{0\})$ for $k \ge 1$. -/
theorem existsUnique_jumpMisereFixedPt_inter {k : ℕ} (hk : 1 ≤ k) :
    ∃! c ∈ Ioo 0 (jumpFixedPt μ (k - 1)), jumpF μ k c = jumpMisereMap μ k c + μ.real {0} := by
  obtain ⟨c, hc_mem, hc_root, hj_eq⟩ := exists_sub_root_and_misere_fix μ hμ0 hμ0_lt hk
  refine ⟨c, ⟨hc_mem, by linarith⟩, fun y hy ↦ ?_⟩
  rcases lt_trichotomy y c with hlt | rfl | hgt
  · have := jumpF_strictAntiOn μ hμ0 hμ0_lt hk ⟨hy.1.1.le, hy.1.2.le⟩
      ⟨hc_mem.1.le, hc_mem.2.le⟩ hlt
    have := jumpMisereMap_monotoneOn μ hμ0 hμ0_lt hk ⟨hy.1.1.le, hy.1.2.le⟩
      ⟨hc_mem.1.le, hc_mem.2.le⟩ hlt.le
    linarith [hy.2]
  · rfl
  · have := jumpF_strictAntiOn μ hμ0 hμ0_lt hk ⟨hc_mem.1.le, hc_mem.2.le⟩
      ⟨hy.1.1.le, hy.1.2.le⟩ hgt
    have := jumpMisereMap_monotoneOn μ hμ0 hμ0_lt hk ⟨hc_mem.1.le, hc_mem.2.le⟩
      ⟨hy.1.1.le, hy.1.2.le⟩ hgt.le
    linarith [hy.2]
/-- Intersection equation $F_k(\hat{c}_k) = J_k(\hat{c}_k) + \mu(\{0\})$ for $k \ge 1$. -/
theorem jumpF_jumpMisereFixedPt_eq {k : ℕ} (hk : 1 ≤ k) :
    jumpF μ k (jumpMisereFixedPt μ k) = jumpMisereMap μ k (jumpMisereFixedPt μ k) + μ.real {0} :=
  (Classical.epsilon_spec (existsUnique_jumpMisereFixedPt_inter μ hμ0 hμ0_lt hk).exists).2
/-- Positivity $0 < \hat{c}_k$ for $k \ge 1$. -/
theorem jumpMisereFixedPt_pos {k : ℕ} (hk : 1 ≤ k) : 0 < jumpMisereFixedPt μ k :=
  (Classical.epsilon_spec (existsUnique_jumpMisereFixedPt_inter μ hμ0 hμ0_lt hk).exists).1.1
/-- Upper bound $\hat{c}_k < c_{k-1}$ for $k \ge 1$. -/
theorem jumpMisereFixedPt_lt {k : ℕ} (hk : 1 ≤ k) :
    jumpMisereFixedPt μ k < jumpFixedPt μ (k - 1) :=
  (Classical.epsilon_spec (existsUnique_jumpMisereFixedPt_inter μ hμ0 hμ0_lt hk).exists).1.2
/-- Any solution $c \in [0, c_{k-1}]$ to $F_k(c) = J_k(c) + \mu(\{0\})$ equals $\hat{c}_k$. -/
theorem jumpMisereFixedPt_eq_of_inter {k : ℕ} (hk : 1 ≤ k) {c : ℝ}
    (hc_mem : c ∈ Icc 0 (jumpFixedPt μ (k - 1)))
    (hc_eq : jumpF μ k c = jumpMisereMap μ k c + μ.real {0}) : jumpMisereFixedPt μ k = c := by
  have hc_Ioo : c ∈ Ioo 0 (jumpFixedPt μ (k - 1)) := by
    refine ⟨lt_of_le_of_ne hc_mem.1 ?_, lt_of_le_of_ne hc_mem.2 ?_⟩
    · rintro rfl; rw [jumpF_eval_zero, jumpMisereMap_zero_arg] at hc_eq
      have hpg_lt := pgf_strictMonoOn μ hμ0_lt ⟨hμ0.le, hμ0_lt.le⟩ ⟨zero_le_one, le_rfl⟩ hμ0_lt
      simp only [TauCeti.Probability.pgf_one, probReal_univ] at hpg_lt; linarith
    · rintro rfl; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      rw [Nat.add_sub_cancel, jumpF_succ, jumpF_jumpFixedPt_eq μ hμ0 hμ0_lt m, sub_self,
        TauCeti.Probability.pgf_zero] at hc_eq
      have hm_pos := (jumpFixedPt_pos μ hμ0 hμ0_lt m).le
      have hmono := jumpMisereMap_monotoneOn μ hμ0 hμ0_lt hk
        ⟨le_rfl, by simpa using hm_pos⟩ ⟨hm_pos, by simp⟩ hm_pos
      linarith [jumpMisereMap_zero_pos μ hμ0 hμ0_lt (m + 1)]
  exact (existsUnique_jumpMisereFixedPt_inter μ hμ0 hμ0_lt hk).unique
    ⟨⟨jumpMisereFixedPt_pos μ hμ0 hμ0_lt hk, jumpMisereFixedPt_lt μ hμ0 hμ0_lt hk⟩,
      jumpF_jumpMisereFixedPt_eq μ hμ0 hμ0_lt hk⟩ ⟨hc_Ioo, hc_eq⟩
/-- For $x \in [0, \hat{c}_k)$, $J_k(x) + \mu(\{0\}) < F_k(x)$. -/
theorem jumpF_gt_jumpMisereMap_of_lt {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : x ∈ Ico 0 (jumpMisereFixedPt μ k)) :
    jumpMisereMap μ k x + μ.real {0} < jumpF μ k x := by
  have hc := jumpMisereFixedPt_lt μ hμ0 hμ0_lt hk
  have hc0 := (jumpMisereFixedPt_pos μ hμ0 hμ0_lt hk).le
  have := jumpF_strictAntiOn μ hμ0 hμ0_lt hk ⟨hx.1, (hx.2.trans hc).le⟩ ⟨hc0, hc.le⟩ hx.2
  have := jumpMisereMap_monotoneOn μ hμ0 hμ0_lt hk ⟨hx.1, (hx.2.trans hc).le⟩ ⟨hc0, hc.le⟩ hx.2.le
  linarith [jumpF_jumpMisereFixedPt_eq μ hμ0 hμ0_lt hk]
/-- For $x \in (\hat{c}_k, c_{k-1}]$, $F_k(x) < J_k(x) + \mu(\{0\})$. -/
theorem jumpF_lt_jumpMisereMap_of_gt {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : x ∈ Ioc (jumpMisereFixedPt μ k) (jumpFixedPt μ (k - 1))) :
    jumpF μ k x < jumpMisereMap μ k x + μ.real {0} := by
  have hgt := ((jumpMisereFixedPt_pos μ hμ0 hμ0_lt hk).trans hx.1).le
  have hc := jumpMisereFixedPt_lt μ hμ0 hμ0_lt hk
  have hc0 := (jumpMisereFixedPt_pos μ hμ0 hμ0_lt hk).le
  have := jumpF_strictAntiOn μ hμ0 hμ0_lt hk ⟨hc0, hc.le⟩ ⟨hgt, hx.2⟩ hx.1
  have := jumpMisereMap_monotoneOn μ hμ0 hμ0_lt hk ⟨hc0, hc.le⟩ ⟨hgt, hx.2⟩ hx.1.le
  linarith [jumpF_jumpMisereFixedPt_eq μ hμ0 hμ0_lt hk]
/-- $F_k(\hat{c}_k) - \mu(\{0\}) = \hat{c}_k$ for $k \ge 1$. -/
theorem jumpF_jumpMisereFixedPt_sub_eq {k : ℕ} (hk : 1 ≤ k) :
    jumpF μ k (jumpMisereFixedPt μ k) - μ.real {0} = jumpMisereFixedPt μ k := by
  obtain ⟨c, hc_mem, hc_root, hj_eq⟩ := exists_sub_root_and_misere_fix μ hμ0 hμ0_lt hk
  rw [jumpMisereFixedPt_eq_of_inter μ hμ0 hμ0_lt hk ⟨hc_mem.1.le, hc_mem.2.le⟩ (by linarith)]
  exact hc_root
/-- $\hat{c}_k < c_k$ for every $k \ge 1$. -/
theorem jumpMisereFixedPt_lt_jumpFixedPt {k : ℕ} (hk : 1 ≤ k) :
    jumpMisereFixedPt μ k < jumpFixedPt μ k := by
  have hsub := jumpF_jumpMisereFixedPt_sub_eq μ hμ0 hμ0_lt hk
  have hlt_pred := jumpMisereFixedPt_lt μ hμ0 hμ0_lt hk
  by_contra hle; push Not at hle
  have hge := jumpF_antitoneOn μ hμ0 hμ0_lt k
    ⟨(jumpFixedPt_pos μ hμ0 hμ0_lt k).le, jumpFixedPt_antitone μ hμ0 hμ0_lt (Nat.sub_le k 1)⟩
    ⟨(jumpMisereFixedPt_pos μ hμ0 hμ0_lt hk).le, hlt_pred.le⟩ hle
  rw [jumpF_jumpFixedPt_eq μ hμ0 hμ0_lt k] at hge; linarith
/-- Pattern identity at $\hat{c}_k$: $\gamma_j(F_i(\hat{c}_k), F_{k-j+1}(\hat{c}_k), \dots,
F_k(\hat{c}_k)) = F_{j+i-1}(\hat{c}_k) - \hat{c}_k - \mu(\{0\})$. -/
theorem jumpMisereComb_jumpFVec_sub_eq {k j : ℕ} (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    ∀ i : ℕ, i ≤ k - j →
      jumpMisereComb μ j (jumpFVec μ k j i (jumpMisereFixedPt μ k)) =
        jumpF μ (j + i - 1) (jumpMisereFixedPt μ k) - jumpMisereFixedPt μ k - μ.real {0} :=
  fun i hi ↦ by
    have h := jumpCombAux_jumpFVec_of_sub_root μ (μ.real {0}) hk hj1 hjk
      (jumpF_jumpMisereFixedPt_sub_eq μ hμ0 hμ0_lt hk) i hi
    simpa [jumpMisereComb_eq_aux] using h
/-- $\hat{c}_k$ is a fixed point of $J_k$ for every $k \ge 1$. -/
theorem jumpMisereMap_jumpMisereFixedPt_eq {k : ℕ} (hk : 1 ≤ k) :
    jumpMisereMap μ k (jumpMisereFixedPt μ k) = jumpMisereFixedPt μ k := by
  linarith [jumpF_jumpMisereFixedPt_eq μ hμ0 hμ0_lt hk,
    jumpF_jumpMisereFixedPt_sub_eq μ hμ0 hμ0_lt hk]

end MisereProperties
end MisereGameFunctions

/-! ### 7. Joint intended-domain non-vacuity sanity witnesses -/
section NonVacuityWitnesses

private lemma jumpFixedPt_system_package (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : 0 < μ.real {0}) (hμ0_lt : μ.real {0} < 1) {k : ℕ} (hk : 1 ≤ k) :
    0 < jumpFixedPt μ k ∧ jumpFixedPt μ k < jumpFixedPt μ (k - 1) ∧
      jumpNormalMap μ k (jumpFixedPt μ k) = jumpFixedPt μ k ∧
      MonotoneOn (jumpNormalMap μ k) (Icc 0 (jumpFixedPt μ (k - 1))) ∧
      0 < jumpMisereFixedPt μ k ∧ jumpMisereFixedPt μ k < jumpFixedPt μ k ∧
      jumpMisereMap μ k (jumpMisereFixedPt μ k) = jumpMisereFixedPt μ k ∧
      jumpF μ k (jumpMisereFixedPt μ k) = jumpMisereMap μ k (jumpMisereFixedPt μ k) + μ.real {0} ∧
      MonotoneOn (jumpMisereMap μ k) (Icc 0 (jumpFixedPt μ (k - 1))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact ⟨jumpFixedPt_pos μ hμ0 hμ0_lt _,
    by simpa only [Nat.add_sub_cancel] using jumpFixedPt_lt_pred μ hμ0 hμ0_lt m,
    jumpNormalMap_jumpFixedPt_eq μ hμ0 hμ0_lt hk, jumpNormalMap_monotoneOn μ hμ0 hμ0_lt hk,
    jumpMisereFixedPt_pos μ hμ0 hμ0_lt hk, jumpMisereFixedPt_lt_jumpFixedPt μ hμ0 hμ0_lt hk,
    jumpMisereMap_jumpMisereFixedPt_eq μ hμ0 hμ0_lt hk,
    jumpF_jumpMisereFixedPt_eq μ hμ0 hμ0_lt hk, jumpMisereMap_monotoneOn μ hμ0 hμ0_lt hk⟩

/-- Non-vacuity and zero-linear-term boundary sanity witness for
$\mu = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_2$. -/
theorem jumpFixedPt_systems_nonvacuous_binary (k : ℕ) (hk : 1 ≤ k) :
    let μ := binaryOffspringMeasure (1 / 2) 0 (1 / 2)
    IsProbabilityMeasure μ ∧ μ.real {0} = 1 / 2 ∧ μ.real {1} = 0 ∧
      0 < jumpFixedPt μ k ∧ jumpFixedPt μ k < jumpFixedPt μ (k - 1) ∧
      jumpNormalMap μ k (jumpFixedPt μ k) = jumpFixedPt μ k ∧
      MonotoneOn (jumpNormalMap μ k) (Icc 0 (jumpFixedPt μ (k - 1))) ∧
      0 < jumpMisereFixedPt μ k ∧ jumpMisereFixedPt μ k < jumpFixedPt μ k ∧
      jumpMisereMap μ k (jumpMisereFixedPt μ k) = jumpMisereFixedPt μ k ∧
      jumpF μ k (jumpMisereFixedPt μ k) = jumpMisereMap μ k (jumpMisereFixedPt μ k) + μ.real {0} ∧
      MonotoneOn (jumpMisereMap μ k) (Icc 0 (jumpFixedPt μ (k - 1))) := by
  set μ := binaryOffspringMeasure (1 / 2) 0 (1 / 2)
  have hprob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num) (by norm_num)
  have h0_eq : μ.real {0} = 1 / 2 := by rw [measureReal_def, binaryOffspringMeasure_apply]; norm_num
  have h1_eq : μ.real {1} = 0 := by rw [measureReal_def, binaryOffspringMeasure_apply]; norm_num
  exact ⟨hprob, h0_eq, h1_eq, jumpFixedPt_system_package μ (by linarith) (by linarith) hk⟩

/-- Non-vacuity sanity witness for $\mathrm{Po}(2)$. -/
theorem jumpFixedPt_systems_nonvacuous_poisson (k : ℕ) (hk : 1 ≤ k) :
    let μ := poissonMeasure 2
    0 < μ.real {0} ∧ μ.real {0} < 1 ∧
      0 < jumpFixedPt μ k ∧ jumpFixedPt μ k < jumpFixedPt μ (k - 1) ∧
      jumpNormalMap μ k (jumpFixedPt μ k) = jumpFixedPt μ k ∧
      MonotoneOn (jumpNormalMap μ k) (Icc 0 (jumpFixedPt μ (k - 1))) ∧
      0 < jumpMisereFixedPt μ k ∧ jumpMisereFixedPt μ k < jumpFixedPt μ k ∧
      jumpMisereMap μ k (jumpMisereFixedPt μ k) = jumpMisereFixedPt μ k ∧
      jumpF μ k (jumpMisereFixedPt μ k) = jumpMisereMap μ k (jumpMisereFixedPt μ k) + μ.real {0} ∧
      MonotoneOn (jumpMisereMap μ k) (Icc 0 (jumpFixedPt μ (k - 1))) := by
  set μ := poissonMeasure 2
  have h0_eq : μ.real {0} = Real.exp (-2) := by rw [poissonMeasure_real_singleton]; simp
  have hμ0 : 0 < μ.real {0} := by rw [h0_eq]; exact Real.exp_pos _
  have hμ0_lt : μ.real {0} < 1 := by rw [h0_eq, Real.exp_lt_one_iff]; norm_num
  exact ⟨hμ0, hμ0_lt, jumpFixedPt_system_package μ hμ0 hμ0_lt hk⟩

end NonVacuityWitnesses
end Papers.arxiv_2205_02124
