module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinrui Jia, Ola Svensson, Weiqiang Yuan,
   "The Exact Bipartite Matching Polytope Has Exponential Extension Complexity",
   arXiv:2211.09106, https://arxiv.org/abs/2211.09106. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09106.BadTriples
public import Papers.arxiv_2211_09106.Defs
public import Papers.arxiv_2211_09106.GoodTriples
public import Papers.arxiv_2211_09106.PolytopeFeasibility
public import Papers.arxiv_2211_09106.Tools
import CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation.Reduction
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Exponential Extension Complexity Lower Bounds (Sections 1, 3, and 4.1)

This module assembles the main theorems and remarks of `arXiv:2211.09106` unconditionally under
standard Lean axioms:

* **Lemma `lem:over_cover`** (`parts/proof.tex:47-49`): any rectangle disjoint from `1`-violation
  entries satisfies `μ₃(R) ≤ (40 / k^2) * μ_{4k+3}(R) + 2^(-γ m)` for sufficiently large `m`.
* **Weight function `hardWeight`** (`parts/proof.tex:22-28`), **Equation `equ:wt_func`**
  (`⟨W, S(P_G, C_G)⟩ = 1`), and **Lemma `lem:rec`** (`parts/proof.tex:37-39`):
  `⟨W, R⟩ ≤ 2^(-γ m + 1)` for every Boolean rectangle `R`.
* **Theorem `thm:nr_relax`** (`parts/relaxation.tex:95-97`): exponential lower bound on the
  nonnegative rank of `S(P_{G_n}, C_{G_n})` for all sufficiently large `n`.
* **Theorem `thm:xc_odd`** (`parts/introduction.tex:37-39`): exponential lower bound on the
  extension complexity of the odd-parity bipartite perfect matching polytope `P_{G_n}`.
* **Theorem `thm:xc_exact`** (`parts/introduction.tex:27-29`): exponential lower bound on the
  extension complexity of the exact bipartite matching polytope `P_{I_{n, k}}` for some `k(n)`,
  derived via Balas's union bound (`Tools.balas_union_bound_general`).
* **Remark 1** (`parts/introduction.tex:30-32`): face monotonicity
  `xc(P_{I_{n, k}}) ≤ xc(P_{I_{n', k'}})` for `k ≤ k'`, `n - k ≤ n' - k'`, and the strengthened
  exponential lower bound for every `k` with `ε n ≤ k ≤ (1 - ε) n`.
* **Remark 2** (`parts/introduction.tex:46-57`): equality of extension complexity for the
  even-parity bipartite matching polytope and for the simple-graph 3-edge subdivision gadget.

## Main definitions

* `Papers.arxiv_2211_09106.hardWeight`: real-valued weight matrix `W` on
  `OddRedMatching (nParam k m) × ValidLabeling (nParam k m)`.
* `Papers.arxiv_2211_09106.SimpleGadgetEdge`, `simpleGadgetOddPolytope`: the simple bipartite
  graph obtained by subdividing every parallel edge of `G_n` into a length-3 path.

## Main results

* `Papers.arxiv_2211_09106.lemma_over_cover`: Lemma `lem:over_cover`.
* `Papers.arxiv_2211_09106.frobInner_hardWeight_slack`: Equation `equ:wt_func` (`= 1`).
* `Papers.arxiv_2211_09106.lemma_rec`: Lemma `lem:rec`.
* `Papers.arxiv_2211_09106.theorem_nr_relax`: Theorem `thm:nr_relax`.
* `Papers.arxiv_2211_09106.theorem_xc_odd`: Theorem `thm:xc_odd`.
* `Papers.arxiv_2211_09106.theorem_xc_exact`: Theorem `thm:xc_exact`.
* `Papers.arxiv_2211_09106.extensionComplexity_exactMatchingPolytope_mono` and
  `remark_xc_exact_balanced`: Remark 1.
* `Papers.arxiv_2211_09106.extensionComplexity_evenParityMatchingPolytope_eq`,
  `theorem_xc_even`, and `extensionComplexity_simpleGadget_eq`: Remark 2.
-/

public section

namespace Papers.arxiv_2211_09106

open Finset Matrix

/-! ### Section 4.1: Over-Covering Lemma, Weight Matrix `W`, and Rectangle Bound -/

/-- **Lemma `lem:over_cover` (`parts/proof.tex:47-49`)**:
for any `k ≥ goodPermK0`, there exist `γ > 0` and `m₁ : ℕ` such that for all `m ≥ m₁` and every
Boolean rectangle `(uM, vL)` disjoint from `1`-violation entries,
`μ₃(R) ≤ (40 / k ^ 2) * μ_{4k+3}(R) + 2 ^ (-γ * m)`. -/
theorem lemma_over_cover {k : ℕ} (hk : goodPermK0 ≤ k) :
    have hk0 : 0 < k := Nat.lt_of_lt_of_le goodPermK0_pos hk
    ∃ γ : ℝ, 0 < γ ∧ ∃ m₁ : ℕ,
      ∀ {m : ℕ}, m₁ ≤ m →
        ∀ (uM : OddRedMatching (nParam k m) → Bool) (vL : ValidLabeling (nParam k m) → Bool),
          (∀ M L, uM M = true → vL L = true → violationCount M.1 L.1 ≠ 1) →
          rectProb (mu3 hk0 m) uM vL ≤
            (40 / ((k : ℝ) ^ 2)) * rectProb (mu4k3 hk0 m) uM vL + (2 : ℝ) ^ (-γ * (m : ℝ)) := by
  classical
  dsimp only
  have hk0 : 0 < k := Nat.lt_of_lt_of_le goodPermK0_pos hk
  rcases bad_triples_bound hk0 (ε := 1 / 4) (by norm_num) (by norm_num) with
    ⟨δ, hδ_pos, η, hη_pos, m₀, hbad_all⟩
  let γ : ℝ := min δ η / 2
  have hγ_pos : 0 < γ := by positivity
  have h2γ_δ : 2 * γ ≤ δ := by dsimp only [γ]; linarith [min_le_left δ η]
  have h2γ_η : 2 * γ ≤ η := by dsimp only [γ]; linarith [min_le_right δ η]
  obtain ⟨m_cut, hm_cut⟩ := exists_nat_gt (2 / γ)
  let m₁ : ℕ := max m₀ m_cut
  refine ⟨γ, hγ_pos, m₁, fun {m} hm uM vL hNo1 ↦ ?_⟩
  have hm₀ : m₀ ≤ m := (le_max_left _ _).trans hm
  have hm_γ : 2 ≤ γ * (m : ℝ) := by
    have hgt : 2 / γ < (m : ℝ) :=
      lt_of_lt_of_le hm_cut (by exact_mod_cast (le_max_right _ _).trans hm)
    linarith [(div_lt_iff₀ hγ_pos).mp hgt]
  have hgood := good_triples_bound hk m hNo1 (ε := 1 / 4) (by norm_num) (by norm_num)
  have hsmall := small_triples_bound hk0 m uM vL δ
  have hbad := hbad_all hm₀ uM vL
  have hfac_pos : (0 : ℝ) < (Nat.factorial (nParam k m) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (nParam k m)
  -- Decompose `μ₃(R)` into good + small + bad triples
  have hdecomp : rectProb (mu3 hk0 m) uM vL ≤
      (∑ τ : Equiv.Perm (Fin (nParam k m)),
        if IsGood hk0 uM vL (1 / 4) τ then
          pM hk0 uM τ (m3Local k) (m3Local_isOddRed k) *
          pL hk0 vL τ (l3Local k) (l3Local_isOddParityValid k)
        else 0) / (Nat.factorial (nParam k m) : ℝ) +
      (∑ τ : Equiv.Perm (Fin (nParam k m)),
        if IsSmall hk0 uM vL δ τ then
          pM hk0 uM τ (m3Local k) (m3Local_isOddRed k) *
          pL hk0 vL τ (l3Local k) (l3Local_isOddParityValid k)
        else 0) / (Nat.factorial (nParam k m) : ℝ) +
      (∑ τ : Equiv.Perm (Fin (nParam k m)),
        if IsBad hk0 uM vL (1 / 4) δ τ then
          pM hk0 uM τ (m3Local k) (m3Local_isOddRed k) *
          pL hk0 vL τ (l3Local k) (l3Local_isOddParityValid k)
        else 0) / (Nat.factorial (nParam k m) : ℝ) := by
    rw [rectProb_mu3_eq, ← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hfac_pos.le
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun τ _ ↦ ?_
    have hnn : 0 ≤ pM hk0 uM τ (m3Local k) (m3Local_isOddRed k) *
        pL hk0 vL τ (l3Local k) (l3Local_isOddParityValid k) :=
      mul_nonneg (pM_bounds hk0 uM τ _ _).1 (pL_bounds hk0 vL τ _ _).1
    by_cases hg : IsGood hk0 uM vL (1 / 4) τ
    · simp only [hg, ↓reduceIte]; split_ifs <;> linarith
    · by_cases hs : IsSmall hk0 uM vL δ τ
      · simp only [hg, hs, ↓reduceIte]; split_ifs <;> linarith
      · have hb : IsBad hk0 uM vL (1 / 4) δ τ := (isBad_iff hk0 uM vL (1 / 4) δ τ).mpr ⟨hg, hs⟩
        simp only [hg, hs, hb, ↓reduceIte]; linarith
  -- Bound `2^(-δ m) + 2^(-η m) ≤ (1 / 2) * 2^(-γ m)`
  have htail : (2 : ℝ) ^ (-δ * (m : ℝ)) + (2 : ℝ) ^ (-η * (m : ℝ)) ≤
      (1 / 2 : ℝ) * (2 : ℝ) ^ (-γ * (m : ℝ)) := by
    have h1 : (2 : ℝ) ^ (-δ * (m : ℝ)) ≤ (2 : ℝ) ^ (-(2 * γ) * (m : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    have h2 : (2 : ℝ) ^ (-η * (m : ℝ)) ≤ (2 : ℝ) ^ (-(2 * γ) * (m : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    have h3 : 2 * (2 : ℝ) ^ (-(2 * γ) * (m : ℝ)) =
        (2 : ℝ) ^ (1 - γ * (m : ℝ)) * (2 : ℝ) ^ (-γ * (m : ℝ)) := by
      calc 2 * (2 : ℝ) ^ (-(2 * γ) * (m : ℝ))
          = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(2 * γ) * (m : ℝ)) := by rw [Real.rpow_one]
        _ = (2 : ℝ) ^ ((1 : ℝ) + -(2 * γ) * (m : ℝ)) :=
            (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
        _ = (2 : ℝ) ^ ((1 - γ * (m : ℝ)) + (-γ * (m : ℝ))) := by congr 1; ring
        _ = (2 : ℝ) ^ (1 - γ * (m : ℝ)) * (2 : ℝ) ^ (-γ * (m : ℝ)) :=
            Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _
    have h4 : (2 : ℝ) ^ (1 - γ * (m : ℝ)) ≤ (1 / 2 : ℝ) := by
      have hinv : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one]; norm_num
      rw [hinv]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    calc (2 : ℝ) ^ (-δ * (m : ℝ)) + (2 : ℝ) ^ (-η * (m : ℝ))
        ≤ 2 * (2 : ℝ) ^ (-(2 * γ) * (m : ℝ)) := by linarith
      _ = (2 : ℝ) ^ (1 - γ * (m : ℝ)) * (2 : ℝ) ^ (-γ * (m : ℝ)) := h3
      _ ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-γ * (m : ℝ)) :=
          mul_le_mul_of_nonneg_right h4 (Real.rpow_pos_of_pos (by norm_num) _).le
  have hmu4_nonneg : 0 ≤ rectProb (mu4k3 hk0 m) uM vL := by
    rw [rectProb_eq_sum]
    refine Finset.sum_nonneg fun M _ ↦ Finset.sum_nonneg fun L _ ↦ ?_
    split_ifs
    · exact mu4k3_nonneg hk0 m M L
    · exact le_rfl
  have h80_le : (20 / ((k : ℝ) ^ 2)) * (4 / 3 : ℝ) ≤ 40 / ((k : ℝ) ^ 2) := by
    have h1 : (20 / ((k : ℝ) ^ 2)) * (4 / 3 : ℝ) = (80 / 3 : ℝ) / ((k : ℝ) ^ 2) := by ring
    rw [h1]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have hmu4_mul := mul_le_mul_of_nonneg_right h80_le hmu4_nonneg
  have hpow_pos : (0 : ℝ) ≤ (2 : ℝ) ^ (-γ * (m : ℝ)) := (Real.rpow_pos_of_pos (by norm_num) _).le
  linarith

/-- Real-valued weight matrix `W` (`parts/proof.tex:22-28`) with `-2` on `1`-violation entries
(serving the role of `-∞` since `∑ mu3 = 1 < 2`), `mu3` on `3`-violation entries,
`-(1 / (4 * k + 2)) * mu4k3` on `(4 * k + 3)`-violation entries, and `0` elsewhere. -/
noncomputable def hardWeight {k : ℕ} (hk : 0 < k) (m : ℕ) :
    Matrix (OddRedMatching (nParam k m)) (ValidLabeling (nParam k m)) ℝ :=
  Matrix.of fun M L ↦
    if violationCount M.1 L.1 = 1 then -2
    else if violationCount M.1 L.1 = 3 then mu3 hk m M L
    else if violationCount M.1 L.1 = 4 * k + 3 then
      -(1 / (4 * (k : ℝ) + 2)) * mu4k3 hk m M L
    else 0

/-- **Equation `equ:wt_func` (`parts/proof.tex:33`)**:
`⟨hardWeight hk m, labelingSlackMatrix (nParam k m)⟩ = 1`. -/
theorem frobInner_hardWeight_slack {k : ℕ} (hk : 0 < k) (m : ℕ) :
    frobInner (hardWeight hk m) (labelingSlackMatrix (nParam k m)) = 1 := by
  rw [frobInner_eq]
  have hterm : ∀ (M : OddRedMatching (nParam k m)) (L : ValidLabeling (nParam k m)),
      hardWeight hk m M L * labelingSlackMatrix (nParam k m) M L =
        2 * mu3 hk m M L - mu4k3 hk m M L := by
    intro M L
    simp only [hardWeight, Matrix.of_apply, labelingSlackMatrix_apply]
    have h4k_ne1 : 4 * k + 3 ≠ 1 := by omega
    have h4k_ne3 : 4 * k + 3 ≠ 3 := by omega
    have h4k2_ne : (4 * (k : ℝ) + 2) ≠ 0 := by positivity
    by_cases h1 : violationCount M.1 L.1 = 1
    · have hmu3 : mu3 hk m M L = 0 := by
        by_contra hne; have := mu3_support hk m hne; omega
      have hmu4 : mu4k3 hk m M L = 0 := by
        by_contra hne; have := mu4k3_support hk m hne; omega
      simp [h1, hmu3, hmu4]
    · by_cases h3 : violationCount M.1 L.1 = 3
      · have hmu4 : mu4k3 hk m M L = 0 := by
          by_contra hne; have := mu4k3_support hk m hne; omega
        simp only [h3, ↓reduceIte, hmu4, sub_zero]
        norm_num; ring
      · by_cases h4 : violationCount M.1 L.1 = 4 * k + 3
        · have hmu3 : mu3 hk m M L = 0 := by
            by_contra hne; have := mu3_support hk m hne; omega
          simp only [h4, h4k_ne1, h4k_ne3, ↓reduceIte, hmu3, mul_zero, zero_sub]
          push_cast
          field_simp [h4k2_ne]
          ring
        · have hmu3 : mu3 hk m M L = 0 := by
            by_contra hne; exact h3 (mu3_support hk m hne)
          have hmu4 : mu4k3 hk m M L = 0 := by
            by_contra hne; exact h4 (mu4k3_support hk m hne)
          simp [h1, h3, h4, hmu3, hmu4]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [mu3_sum_eq_one, mu4k3_sum_eq_one]
  norm_num

/-- `hardWeight hk m` has at least one strictly positive entry. -/
theorem exists_pos_hardWeight {k : ℕ} (hk : 0 < k) (m : ℕ) :
    ∃ (M : OddRedMatching (nParam k m)) (L : ValidLabeling (nParam k m)),
      0 < hardWeight hk m M L := by
  have hsum := mu3_sum_eq_one hk m
  have hex : ∃ (M : OddRedMatching (nParam k m)) (L : ValidLabeling (nParam k m)),
      0 < mu3 hk m M L := by
    by_contra hall
    push Not at hall
    have hle : ∑ M : OddRedMatching (nParam k m), ∑ L : ValidLabeling (nParam k m),
        mu3 hk m M L ≤ 0 :=
      Finset.sum_nonpos fun M _ ↦ Finset.sum_nonpos fun L _ ↦ hall M L
    linarith
  rcases hex with ⟨M, L, hpos⟩
  have h3 : violationCount M.1 L.1 = 3 := mu3_support hk m hpos.ne'
  refine ⟨M, L, ?_⟩
  simp [hardWeight, h3, hpos]

/-- **Lemma `lem:rec` (`parts/proof.tex:37-39`)**:
for any `k ≥ goodPermK0`, there exist `γ > 0` and `m₁ : ℕ` such that for all `m ≥ m₁` and every
Boolean rectangle `(uM, vL)`, `⟨hardWeight hk0 m, uM vLᵀ⟩ ≤ 2 ^ (-γ * m + 1)`. -/
theorem lemma_rec {k : ℕ} (hk : goodPermK0 ≤ k) :
    have hk0 : 0 < k := Nat.lt_of_lt_of_le goodPermK0_pos hk
    ∃ γ : ℝ, 0 < γ ∧ ∃ m₁ : ℕ,
      ∀ {m : ℕ}, m₁ ≤ m →
        ∀ (uM : OddRedMatching (nParam k m) → Bool) (vL : ValidLabeling (nParam k m) → Bool),
          rectInner (hardWeight hk0 m) uM vL ≤ (2 : ℝ) ^ (-γ * (m : ℝ) + 1) := by
  dsimp only
  have hk0 : 0 < k := Nat.lt_of_lt_of_le goodPermK0_pos hk
  rcases lemma_over_cover hk with ⟨γ, hγ_pos, m₁, hover⟩
  refine ⟨γ, hγ_pos, m₁, fun {m} hm uM vL ↦ ?_⟩
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-γ * (m : ℝ) + 1) := Real.rpow_pos_of_pos (by norm_num) _
  by_cases h1 : ∃ M L, uM M = true ∧ vL L = true ∧ violationCount M.1 L.1 = 1
  · -- Rectangle contains a `1`-violation entry: `rectInner ≤ -2 + ∑ mu3 = -1 ≤ 2^(-γ m + 1)`
    rcases h1 with ⟨M₀, L₀, hu₀, hv₀, hviol₀⟩
    rw [rectInner_eq]
    have hle_entry : ∀ M L, (if uM M = true ∧ vL L = true then hardWeight hk0 m M L else 0) ≤
        mu3 hk0 m M L + (if M = M₀ ∧ L = L₀ then (-2 : ℝ) else 0) := by
      intro M L
      by_cases h0 : M = M₀ ∧ L = L₀
      · rcases h0 with ⟨rfl, rfl⟩
        have hmu3_0 : mu3 hk0 m M L = 0 := by
          by_contra hne; have := mu3_support hk0 m hne; omega
        simp [hu₀, hv₀, hardWeight, hviol₀, hmu3_0]
      · simp only [h0, ↓reduceIte, add_zero]
        split_ifs
        · simp only [hardWeight, Matrix.of_apply]
          have hm3 := mu3_nonneg hk0 m M L
          have hm4 := mu4k3_nonneg hk0 m M L
          have h4k_pos : (0 : ℝ) < 4 * (k : ℝ) + 2 := by positivity
          split_ifs
          · linarith
          · exact le_rfl
          · nlinarith [div_nonneg one_pos.le h4k_pos.le]
          · exact hm3
        · exact mu3_nonneg hk0 m M L
    have hsum_le : ∑ M : OddRedMatching (nParam k m), ∑ L : ValidLabeling (nParam k m),
        (if uM M = true ∧ vL L = true then hardWeight hk0 m M L else 0) ≤
        (∑ M, ∑ L, mu3 hk0 m M L) +
        ∑ M : OddRedMatching (nParam k m), ∑ L : ValidLabeling (nParam k m),
          if M = M₀ ∧ L = L₀ then (-2 : ℝ) else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun M _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun L _ ↦ hle_entry M L
    have hdelta : (∑ M : OddRedMatching (nParam k m), ∑ L : ValidLabeling (nParam k m),
        if M = M₀ ∧ L = L₀ then (-2 : ℝ) else 0) = -2 := by
      rw [Finset.sum_eq_single M₀]
      · simp
      · intro M _ hM; exact Finset.sum_eq_zero fun L _ ↦ by simp [hM]
      · intro h; exact absurd (Finset.mem_univ M₀) h
    rw [mu3_sum_eq_one, hdelta] at hsum_le
    linarith
  · -- Rectangle has no `1`-violation entries: apply `lemma_over_cover`
    push Not at h1
    have hrect_eq : rectInner (hardWeight hk0 m) uM vL =
        rectProb (mu3 hk0 m) uM vL -
          (1 / (4 * (k : ℝ) + 2)) * rectProb (mu4k3 hk0 m) uM vL := by
      rw [rectInner_eq, rectProb_eq_sum, rectProb_eq_sum, Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun M _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun L _ ↦ ?_
      by_cases hML : uM M = true ∧ vL L = true
      · simp only [hML, and_self, ↓reduceIte, hardWeight, Matrix.of_apply]
        have hne1 : violationCount M.1 L.1 ≠ 1 := h1 M L hML.1 hML.2
        simp only [hne1, ↓reduceIte]
        by_cases h3 : violationCount M.1 L.1 = 3
        · have hmu4 : mu4k3 hk0 m M L = 0 := by
            by_contra hne; have := mu4k3_support hk0 m hne; omega
          simp [h3, hmu4]
        · by_cases h4 : violationCount M.1 L.1 = 4 * k + 3
          · have hmu3 : mu3 hk0 m M L = 0 := by
              by_contra hne; have := mu3_support hk0 m hne; omega
            have h4k_ne3 : 4 * k + 3 ≠ 3 := by omega
            simp only [h4, h4k_ne3, ↓reduceIte, hmu3]
            ring
          · have hmu3 : mu3 hk0 m M L = 0 := by
              by_contra hne; exact h3 (mu3_support hk0 m hne)
            have hmu4 : mu4k3 hk0 m M L = 0 := by
              by_contra hne; exact h4 (mu4k3_support hk0 m hne)
            simp [h3, h4, hmu3, hmu4]
      · simp [hML]
    rw [hrect_eq]
    have hoc := hover hm uM vL h1
    have hk_ge400 : (400 : ℝ) ≤ (k : ℝ) := by
      have : 400 ≤ k := goodPermK0_ge_400.trans hk
      exact_mod_cast this
    have hcoeff : 40 / ((k : ℝ) ^ 2) ≤ 1 / (4 * (k : ℝ) + 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hmu4_nn : 0 ≤ rectProb (mu4k3 hk0 m) uM vL := by
      rw [rectProb_eq_sum]
      refine Finset.sum_nonneg fun M _ ↦ Finset.sum_nonneg fun L _ ↦ ?_
      split_ifs
      · exact mu4k3_nonneg hk0 m M L
      · exact le_rfl
    have hpow_le : (2 : ℝ) ^ (-γ * (m : ℝ)) ≤ (2 : ℝ) ^ (-γ * (m : ℝ) + 1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    nlinarith

/-! ### Monotonicity of `labelingSlackMatrix` and Main Theorems -/

/-- Pad an odd-red perfect matching of `G_{n₁}` to `G_{n₂}` (`n₁ ≤ n₂`) by adding blue self-edges
`(i, i, blue)` for `n₁ ≤ i < n₂`. -/
private def padMatching {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) (M : OddRedMatching n₁) :
    OddRedMatching n₂ :=
  let M' : PerfectMatching n₂ :=
    { perm :=
        { toFun := fun i ↦ if h : i.val < n₁ then ⟨(M.1.perm ⟨i.val, h⟩).val, by omega⟩ else i
          invFun := fun i ↦ if h : i.val < n₁ then ⟨(M.1.perm.symm ⟨i.val, h⟩).val, by omega⟩ else i
          left_inv := fun i ↦ by
            by_cases h : i.val < n₁
            · simp only [h, (M.1.perm ⟨i.val, h⟩).isLt, ↓reduceDIte]
              ext; simp
            · simp [h]
          right_inv := fun i ↦ by
            by_cases h : i.val < n₁
            · simp only [h, (M.1.perm.symm ⟨i.val, h⟩).isLt, ↓reduceDIte]
              ext; simp
            · simp [h] }
      color := fun i ↦ if h : i.val < n₁ then M.1.color ⟨i.val, h⟩ else .blue }
  have hred : M'.redCount = M.1.redCount := by
    rw [PerfectMatching.redCount_eq_card, PerfectMatching.redCount_eq_card]
    refine Finset.card_bij (fun i hi ↦ ⟨i.val, by
        by_contra h
        have hc := (Finset.mem_filter.mp hi).2
        simp [M', h] at hc⟩) ?_ ?_ ?_
    · intro i hi
      have hc := (Finset.mem_filter.mp hi).2
      have hlt : i.val < n₁ := by
        by_contra h; simp [M', h] at hc
      simp only [M', hlt, ↓reduceDIte] at hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
    · intro a _ b _ h
      have hval := congrArg Fin.val h
      exact Fin.ext hval
    · intro a ha
      refine ⟨⟨a.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by ext; rfl⟩
      simp only [M', a.isLt, ↓reduceDIte]
      exact (Finset.mem_filter.mp ha).2
  ⟨M', by rw [PerfectMatching.isOddRed_iff, hred]; exact (PerfectMatching.isOddRed_iff M.1).mp M.2⟩

/-- Pad a valid labeling of `G_{n₁}` to `G_{n₂}` (`n₁ ≤ n₂`) by assigning `(u i, v i) = (1, 0)` on
each padded index `n₁ ≤ i < n₂`. -/
private def padLabeling {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) (L : ValidLabeling n₁) :
    ValidLabeling n₂ :=
  let L' : Labeling n₂ :=
    { u := fun i ↦ if h : i.val < n₁ then L.1.u ⟨i.val, h⟩ else true
      v := fun i ↦ if h : i.val < n₁ then L.1.v ⟨i.val, h⟩ else false }
  have hu : (Finset.univ.filter fun i : Fin n₂ ↦ L'.u i = true).card =
      (Finset.univ.filter fun i : Fin n₁ ↦ L.1.u i = true).card + (n₂ - n₁) := by
    have hsplit : (Finset.univ.filter fun i : Fin n₂ ↦ L'.u i = true) =
        (Finset.univ.filter fun i : Fin n₂ ↦ i.val < n₁ ∧ L'.u i = true) ∪
        (Finset.univ.filter fun i : Fin n₂ ↦ ¬ i.val < n₁) := by
      ext i
      by_cases h : i.val < n₁
      · simp [h]
      · simp [L', h]; omega
    have hdisj : Disjoint
        (Finset.univ.filter fun i : Fin n₂ ↦ i.val < n₁ ∧ L'.u i = true)
        (Finset.univ.filter fun i : Fin n₂ ↦ ¬ i.val < n₁) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1.1
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
    have hc1 : (Finset.univ.filter fun i : Fin n₂ ↦ i.val < n₁ ∧ L'.u i = true).card =
        (Finset.univ.filter fun i : Fin n₁ ↦ L.1.u i = true).card := by
      refine Finset.card_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2.1⟩) ?_ ?_ ?_
      · intro i hi
        have h := (Finset.mem_filter.mp hi).2
        simp only [L', h.1, ↓reduceDIte] at h
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩
      · intro _ _ _ _ h
        have hval := congrArg Fin.val h
        exact Fin.ext hval
      · intro a ha
        refine ⟨⟨a.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt, ?_⟩,
          by ext; rfl⟩
        simp only [L', a.isLt, ↓reduceDIte]
        exact (Finset.mem_filter.mp ha).2
    have hc2 : (Finset.univ.filter fun i : Fin n₂ ↦ ¬ i.val < n₁).card = n₂ - n₁ := by
      refine Eq.trans ?_ (Finset.card_range (n₂ - n₁))
      refine Finset.card_bij (fun i _ ↦ i.val - n₁) ?_ ?_ ?_
      · intro i hi
        have := (Finset.mem_filter.mp hi).2
        exact Finset.mem_range.mpr (by omega)
      · intro a ha b hb h
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        exact Fin.ext (by omega)
      · intro a ha
        have ha' : a < n₂ - n₁ := Finset.mem_range.mp ha
        exact ⟨⟨n₁ + a, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩
    rw [hc1, hc2]
  have hv : (Finset.univ.filter fun i : Fin n₂ ↦ L'.v i = true).card =
      (Finset.univ.filter fun i : Fin n₁ ↦ L.1.v i = true).card := by
    refine Finset.card_bij (fun i hi ↦ ⟨i.val, by
        by_contra h
        have hc := (Finset.mem_filter.mp hi).2
        simp [L', h] at hc⟩) ?_ ?_ ?_
    · intro i hi
      have hc := (Finset.mem_filter.mp hi).2
      have hlt : i.val < n₁ := by
        by_contra h; simp [L', h] at hc
      simp only [L', hlt, ↓reduceDIte] at hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
    · intro _ _ _ _ h
      have hval := congrArg Fin.val h
      exact Fin.ext hval
    · intro a ha
      refine ⟨⟨a.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by ext; rfl⟩
      simp only [L', a.isLt, ↓reduceDIte]
      exact (Finset.mem_filter.mp ha).2
  have hval : L'.IsOddParityValid := by
    rw [Labeling.isOddParityValid_iff, Labeling.onesCount_eq, hu, hv]
    have hL := L.1.isOddParityValid_iff.mp L.2
    rw [Labeling.onesCount_eq] at hL
    omega
  ⟨L', hval⟩

/-- Monotonicity of nonnegative rank of `labelingSlackMatrix n` in `n`. -/
theorem nonnegRank_labelingSlackMatrix_mono {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) :
    (labelingSlackMatrix n₁).nonnegRank ≤ (labelingSlackMatrix n₂).nonnegRank := by
  have hsub : labelingSlackMatrix n₁ =
      (labelingSlackMatrix n₂).submatrix (padMatching hle) (padLabeling hle) := by
    ext M L
    simp only [Matrix.submatrix_apply, labelingSlackMatrix_apply]
    congr 1
    norm_cast
    rw [violationCount_eq_card, violationCount_eq_card]
    symm
    refine Finset.card_bij (fun i hi ↦ ⟨i.val, by
        by_contra h
        have hv := (Finset.mem_filter.mp hi).2
        simp [Labeling.violates_iff, padMatching, padLabeling, h] at hv⟩) ?_ ?_ ?_
    · intro i hi
      have hv := (Finset.mem_filter.mp hi).2
      have hlt : i.val < n₁ := by
        by_contra h; simp [Labeling.violates_iff, padMatching, padLabeling, h] at hv
      simp only [Labeling.violates_iff, PerfectMatching.edge_u, PerfectMatching.edge_v,
        PerfectMatching.edge_c, padMatching, padLabeling, Equiv.coe_fn_mk, hlt,
        (M.1.perm ⟨i.val, hlt⟩).isLt, ↓reduceDIte, Fin.eta] at hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [Labeling.violates_iff, PerfectMatching.edge_u, PerfectMatching.edge_v,
        PerfectMatching.edge_c]
      exact hv
    · intro _ _ _ _ h
      have hval := congrArg Fin.val h
      exact Fin.ext hval
    · intro a ha
      refine ⟨⟨a.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by ext; rfl⟩
      have hv := (Finset.mem_filter.mp ha).2
      simp only [Labeling.violates_iff, PerfectMatching.edge_u, PerfectMatching.edge_v,
        PerfectMatching.edge_c] at hv
      simp only [Labeling.violates_iff, PerfectMatching.edge_u, PerfectMatching.edge_v,
        PerfectMatching.edge_c, padMatching, padLabeling, Equiv.coe_fn_mk, a.isLt,
        (M.1.perm a).isLt, ↓reduceDIte, Fin.eta]
      exact hv
  rw [hsub]
  exact Matrix.nonnegRank_submatrix_le _ _ _

/-- Elementary exponential-beats-linear helper: for any `c > 0`, `(n : ℝ) ≤ 2 ^ (c * n)` holds for
all sufficiently large `n`. -/
private theorem nat_le_two_rpow_mul {c : ℝ} (hc : 0 < c) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (n : ℝ) ≤ (2 : ℝ) ^ (c * (n : ℝ)) := by
  have hlog2 : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  obtain ⟨N, hN⟩ := exists_nat_gt (8 / (c ^ 2))
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right N 1).trans hn
  have hn_gt : 8 / (c ^ 2) < (n : ℝ) :=
    lt_of_lt_of_le hN (by exact_mod_cast (le_max_left N 1).trans hn)
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hquad := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ Real.log 2 * (c * (n : ℝ))) 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_ofNat] at hquad
  have hcn2 : 8 < c ^ 2 * (n : ℝ) := by
    linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < c ^ 2)).mp hn_gt]
  have hsq : (n : ℝ) ≤ (Real.log 2 * (c * (n : ℝ))) ^ 2 / 2 := by
    have h1 : (1 / 4 : ℝ) * (c ^ 2 * (n : ℝ)) * (n : ℝ) ≤
        (Real.log 2 * (c * (n : ℝ))) ^ 2 := by
      have : (1 / 2 : ℝ) * (c * (n : ℝ)) ≤ Real.log 2 * (c * (n : ℝ)) := by nlinarith
      nlinarith
    nlinarith
  nlinarith

/-- **Theorem `thm:nr_relax` (`parts/relaxation.tex:95-97`)**:
there exist constants `c > 0` and `N₀ : ℕ` such that for all `n ≥ N₀`, every nonnegative
factorization of `S(P_{G_n}, C_{G_n})` has inner dimension at least `2 ^ (c * n)`. -/
theorem theorem_nr_relax :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∀ r : ℕ, (relaxationSlackMatrix n).HasNonnegFactorization (Fin r) →
        (2 : ℝ) ^ (c * (n : ℝ)) ≤ (r : ℝ) := by
  let k : ℕ := goodPermK0
  have hk : goodPermK0 ≤ k := le_rfl
  have hk0 : 0 < k := goodPermK0_pos
  rcases lemma_rec hk with ⟨γ, hγ_pos, m₁, hrec⟩
  let c : ℝ := γ / (32 * (k : ℝ))
  have hc_pos : 0 < c := by positivity
  rcases nat_le_two_rpow_mul hc_pos with ⟨N_exp, hN_exp⟩
  obtain ⟨N_shift, hN_shift⟩ :=
    exists_nat_gt ((1 + γ * (12 * (k : ℝ) + 3) / (8 * (k : ℝ))) / (2 * c))
  let N₀ : ℕ := max (max N_exp N_shift) (8 * k * m₁ + 4 * k + 3)
  refine ⟨c, hc_pos, N₀, fun n hn r hfac ↦ ?_⟩
  have hn_base : 8 * k * m₁ + 4 * k + 3 ≤ n := (le_max_right _ _).trans hn
  let m : ℕ := (n - (4 * k + 3)) / (8 * k)
  have hm_ge : m₁ ≤ m := by
    dsimp only [m]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; omega)
  have hn'_le : nParam k m ≤ n := by
    rw [nParam_eq]; dsimp only [m]
    have hdiv := Nat.mul_div_le (n - (4 * k + 3)) (8 * k)
    omega
  have hn_lt : n < nParam k m + 8 * k := by
    rw [nParam_eq]; dsimp only [m]
    have hrem : (n - (4 * k + 3)) % (8 * k) < 8 * k := Nat.mod_lt _ (by omega)
    have hdiv := Nat.div_add_mod (n - (4 * k + 3)) (8 * k)
    omega
  -- Transfer nonnegative factorization of `relaxationSlackMatrix n` to `labelingSlackMatrix`
  have hfac' : (labelingSlackMatrix (nParam k m)).HasNonnegFactorization (Fin r) := by
    rw [← Matrix.nonnegRank_le_iff]
    calc (labelingSlackMatrix (nParam k m)).nonnegRank
        ≤ (labelingSlackMatrix n).nonnegRank := nonnegRank_labelingSlackMatrix_mono hn'_le
      _ ≤ (relaxationSlackMatrix n).nonnegRank := nonnegRank_labelingSlackMatrix_le n
      _ ≤ r := by simpa only [Fintype.card_fin] using hfac.nonnegRank_le
  -- Apply hyperplane separation (`lemma_hyperplane`) with `hardWeight hk0 m`
  have hW_pos := exists_pos_hardWeight hk0 m
  have hS_pos : 0 < matrixLInfNorm (labelingSlackMatrix (nParam k m)) := by
    rcases hW_pos with ⟨M, L, hpos⟩
    have hmu3_pos : 0 < mu3 hk0 m M L := by
      simp only [hardWeight, Matrix.of_apply] at hpos
      split_ifs at hpos
      · linarith
      · exact hpos
      · have h4 := mu4k3_nonneg hk0 m M L
        have hden : (0 : ℝ) < 4 * (k : ℝ) + 2 := by positivity
        nlinarith [div_nonneg one_pos.le hden.le]
      · linarith
    have h3 := mu3_support hk0 m hmu3_pos.ne'
    have hle := abs_entry_le_matrixLInfNorm (labelingSlackMatrix (nParam k m)) M L
    simp only [labelingSlackMatrix_apply, h3] at hle
    norm_num at hle
    linarith
  have hhyp := lemma_hyperplane (labelingSlackMatrix (nParam k m)) (hardWeight hk0 m)
    hS_pos hW_pos hfac'
  rw [frobInner_hardWeight_slack] at hhyp
  have hS_le : matrixLInfNorm (labelingSlackMatrix (nParam k m)) ≤ (n : ℝ) := by
    refine matrixLInfNorm_le (Nat.cast_nonneg n) fun M L ↦ ?_
    have hb := labelingSlackMatrix_bounds M L
    rw [abs_of_nonneg hb.1]
    have hn'_r : (nParam k m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn'_le
    linarith
  have hrect_le : maxRectInner (hardWeight hk0 m) ≤ (2 : ℝ) ^ (-γ * (m : ℝ) + 1) :=
    maxRectInner_le (hrec hm_ge)
  have hrect_pos : 0 < maxRectInner (hardWeight hk0 m) := maxRectInner_pos_of_exists_pos hW_pos
  have hden_le : matrixLInfNorm (labelingSlackMatrix (nParam k m)) *
      maxRectInner (hardWeight hk0 m) ≤ (n : ℝ) * (2 : ℝ) ^ (-γ * (m : ℝ) + 1) :=
    mul_le_mul hS_le hrect_le hrect_pos.le (Nat.cast_nonneg n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hdiv_ge : 1 / ((n : ℝ) * (2 : ℝ) ^ (-γ * (m : ℝ) + 1)) ≤ (r : ℝ) :=
    (one_div_le_one_div_of_le (mul_pos hS_pos hrect_pos) hden_le).trans hhyp
  -- Compare `2 ^ (c * n)` with `1 / (n * 2 ^ (-γ * m + 1))`
  have hn_le_pow : (n : ℝ) ≤ (2 : ℝ) ^ (c * (n : ℝ)) :=
    hN_exp n (((le_max_left _ _).trans (le_max_left _ _)).trans hn)
  have hshift_gt : (1 + γ * (12 * (k : ℝ) + 3) / (8 * (k : ℝ))) / (2 * c) < (n : ℝ) :=
    lt_of_lt_of_le hN_shift
      (by exact_mod_cast ((le_max_right _ _).trans (le_max_left _ _)).trans hn)
  have hexp_ge : 2 * c * (n : ℝ) ≤ γ * (m : ℝ) - 1 := by
    have hm_r : ((n : ℝ) - (12 * (k : ℝ) + 3)) / (8 * (k : ℝ)) ≤ (m : ℝ) := by
      have h1 : (n : ℝ) < 8 * (k : ℝ) * (m : ℝ) + (12 * (k : ℝ) + 3) := by
        have : n < 8 * k * m + (12 * k + 3) := by rw [nParam_eq] at hn_lt; omega
        exact_mod_cast this
      rw [div_le_iff₀ (by positivity)]
      linarith
    have h2cn : 1 + γ * (12 * (k : ℝ) + 3) / (8 * (k : ℝ)) < 2 * c * (n : ℝ) := by
      linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * c)).mp hshift_gt]
    have h4c : 4 * c = γ / (8 * (k : ℝ)) := by dsimp only [c]; ring
    have hgm : (4 * c) * (n : ℝ) - γ * (12 * (k : ℝ) + 3) / (8 * (k : ℝ)) ≤ γ * (m : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hm_r hγ_pos.le
      have heq : γ * (((n : ℝ) - (12 * (k : ℝ) + 3)) / (8 * (k : ℝ))) =
          (4 * c) * (n : ℝ) - γ * (12 * (k : ℝ) + 3) / (8 * (k : ℝ)) := by
        rw [h4c]; ring
      linarith
    linarith
  have hprod_le : (n : ℝ) * (2 : ℝ) ^ (-γ * (m : ℝ) + 1) ≤ (2 : ℝ) ^ (-c * (n : ℝ)) := by
    calc (n : ℝ) * (2 : ℝ) ^ (-γ * (m : ℝ) + 1)
        ≤ (2 : ℝ) ^ (c * (n : ℝ)) * (2 : ℝ) ^ (-2 * c * (n : ℝ)) :=
          mul_le_mul hn_le_pow
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
            (Real.rpow_pos_of_pos (by norm_num) _).le
            (Real.rpow_pos_of_pos (by norm_num) _).le
      _ = (2 : ℝ) ^ (-c * (n : ℝ)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1; ring
  have hrec_ge : (2 : ℝ) ^ (c * (n : ℝ)) ≤ 1 / ((n : ℝ) * (2 : ℝ) ^ (-γ * (m : ℝ) + 1)) := by
    have hinv : (2 : ℝ) ^ (c * (n : ℝ)) = 1 / (2 : ℝ) ^ (-c * (n : ℝ)) := by
      rw [one_div, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ring
    rw [hinv]
    exact one_div_le_one_div_of_le (mul_pos hn_pos (Real.rpow_pos_of_pos (by norm_num) _)) hprod_le
  exact hrec_ge.trans hdiv_ge

/-- **Theorem `thm:xc_odd` (`parts/introduction.tex:37-39`)**:
the odd-parity bipartite perfect matching polytope `P_{G_n}` has exponential extension complexity:
there exist `c > 0` and `N₀ : ℕ` such that for all `n ≥ N₀`, every extended formulation of
`oddParityMatchingPolytope n` uses at least `2 ^ (c * n)` inequalities. -/
theorem theorem_xc_odd :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∀ r : ℕ, HasExtendedFormulation (oddParityMatchingPolytope n) r →
        (2 : ℝ) ^ (c * (n : ℝ)) ≤ (r : ℝ) := by
  rcases theorem_nr_relax with ⟨c, hc, N₀, hnr⟩
  refine ⟨c, hc, max N₀ 2, fun n hn r hEF ↦ ?_⟩
  have hfac : (relaxationSlackMatrix n).HasNonnegFactorization (Fin r) := by
    rw [← Matrix.nonnegRank_le_iff]
    refine (nonnegRank_relaxationSlackMatrix_le_xc ((le_max_right N₀ 2).trans hn)).trans ?_
    rcases hEF with ⟨_, _, _, _, _, _, _, _, hsys⟩
    simpa only [Fintype.card_fin] using hsys.extensionComplexity_le
  exact hnr n ((le_max_left N₀ 2).trans hn) r hfac

/-! ### Theorem `thm:xc_exact` via Balas's Union Bound -/

/-- `oddParityMatchingPolytope n` is the convex hull of the union of `exactMatchingPolytope n k`
over all odd `k ≤ n` (`parts/introduction.tex:41`). -/
theorem oddParityMatchingPolytope_eq_convexHull_iUnion_exact (n : ℕ) :
    oddParityMatchingPolytope n =
      convexHull ℝ (⋃ k : { k : Fin (n + 1) // Odd k.val }, exactMatchingPolytope n k.1.val) := by
  rw [oddParityMatchingPolytope_eq_convexHull]
  simp_rw [exactMatchingPolytope_eq_convexHull]
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro x ⟨M, rfl⟩
    have hlt : M.1.redCount < n + 1 := by
      have hle : M.1.redCount ≤ n := by
        rw [PerfectMatching.redCount_eq_card]
        exact (Finset.card_le_univ _).trans (by simp)
      omega
    have hodd : Odd M.1.redCount := (PerfectMatching.isOddRed_iff M.1).mp M.2
    refine subset_convexHull ℝ _ ?_
    refine Set.mem_iUnion.mpr ⟨⟨⟨M.1.redCount, hlt⟩, hodd⟩, ?_⟩
    exact subset_convexHull ℝ _ ⟨⟨M.1, rfl⟩, rfl⟩
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    refine Set.iUnion_subset fun k ↦ convexHull_min ?_ (convex_convexHull ℝ _)
    rintro x ⟨M, rfl⟩
    refine subset_convexHull ℝ _ ⟨⟨M.1, ?_⟩, rfl⟩
    rw [PerfectMatching.isOddRed_iff, M.2]
    exact k.2

/-- Every `exactMatchingPolytope n k` with `k ≤ n` is nonempty. -/
theorem exactMatchingPolytope_nonempty {n k : ℕ} (hk : k ≤ n) :
    (exactMatchingPolytope n k).Nonempty := by
  let M : PerfectMatching n :=
    ⟨Equiv.refl (Fin n), fun u ↦ if u.val < k then .red else .blue⟩
  have hred : M.redCount = k := by
    rw [PerfectMatching.redCount_eq_card]
    refine Eq.trans ?_ (Finset.card_range k)
    refine Finset.card_bij (fun u _ ↦ u.val) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
    · intro u hu
      have hc := (Finset.mem_filter.mp hu).2
      have hlt : u.val < k := by by_contra h; simp [M, h] at hc
      exact Finset.mem_range.mpr hlt
    · intro a ha
      have ha' : a < k := Finset.mem_range.mp ha
      exact ⟨⟨a, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [M, ha']⟩, rfl⟩
  rw [exactMatchingPolytope_eq_convexHull]
  exact ⟨M.charVec, subset_convexHull ℝ _ ⟨⟨M, hred⟩, rfl⟩⟩

/-- Every `exactMatchingPolytope n k` is coordinatewise bounded in `[-1, 1]`. -/
theorem exactMatchingPolytope_bounded (n k : ℕ) :
    ∃ B : ℝ, ∀ x ∈ exactMatchingPolytope n k, ∀ e : Edge n, |x e| ≤ B := by
  refine ⟨1, fun x hx e ↦ ?_⟩
  rw [exactMatchingPolytope_eq_convexHull, mem_convexHull_iff_exists_fintype] at hx
  rcases hx with ⟨ι, _, w, z, hw0, hw1, hz, rfl⟩
  have hcoord : ∀ i : ι, |z i e| ≤ 1 := by
    intro i
    rcases hz i with ⟨M, hM⟩
    rw [← hM]
    dsimp only
    rw [PerfectMatching.charVec_eq_ite]
    split_ifs <;> norm_num
  have hsum : (∑ i : ι, w i • z i) e = ∑ i : ι, w i * z i e := by
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hsum]
  calc |∑ i : ι, w i * z i e|
      ≤ ∑ i : ι, |w i * z i e| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : ι, w i * |z i e| :=
        Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, abs_of_nonneg (hw0 i)]
    _ ≤ ∑ i : ι, w i * 1 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hcoord i) (hw0 i)
    _ = 1 := by simp [hw1]

/-- **Theorem `thm:xc_exact` (`parts/introduction.tex:27-29`)**:
there exist constants `c > 0` and `N₀ : ℕ` such that for all `n ≥ N₀`, there exists `k ≤ n` for
which every extended formulation of `exactMatchingPolytope n k` uses at least `2 ^ (c * n)`
inequalities. -/
theorem theorem_xc_exact :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ k : ℕ, k ≤ n ∧ ∀ r : ℕ, HasExtendedFormulation (exactMatchingPolytope n k) r →
        (2 : ℝ) ^ (c * (n : ℝ)) ≤ (r : ℝ) := by
  rcases theorem_xc_odd with ⟨c₀, hc₀, N₁, hodd⟩
  let c : ℝ := c₀ / 2
  have hc : 0 < c := by positivity
  rcases nat_le_two_rpow_mul (c := c / 2) (by positivity) with ⟨N₂, hN₂⟩
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt (4 / c)
  let N₀ : ℕ := max (max N₁ N₂) (max N₃ 2)
  refine ⟨c, hc, N₀, fun n hn ↦ ?_⟩
  have hn1 : N₁ ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hn2 : N₂ ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hn3 : (4 / c : ℝ) < (n : ℝ) :=
    lt_of_lt_of_le hN₃ (by exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans hn)
  have hn_ge2 : 2 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  -- Apply Balas's union bound (`balas_union_bound_general`)
  have hbalas := balas_union_bound_general
    (P := fun k : { k : Fin (n + 1) // Odd k.val } ↦ exactMatchingPolytope n k.1.val)
    (fun k ↦ exactMatchingPolytope_nonempty (by omega))
    (fun k ↦ exactMatchingPolytope_bounded n k.1.val)
  rw [← oddParityMatchingPolytope_eq_convexHull_iUnion_exact n] at hbalas
  by_contra hno
  push Not at hno
  -- Every odd `k ≤ n` has some extended formulation of size `< 2 ^ (c * n)`
  have hbound_k : ∀ k : { k : Fin (n + 1) // Odd k.val },
      max (extensionComplexity (exactMatchingPolytope n k.1.val)) 1 ≤
        (Nat.ceil ((2 : ℝ) ^ (c * (n : ℝ))) : ℕ∞) := by
    intro k
    rcases hno k.1.val (by omega) with ⟨r, hEF, hr_lt⟩
    have hr_le : extensionComplexity (exactMatchingPolytope n k.1.val) ≤ r := by
      rcases hEF with ⟨_, _, _, _, _, _, _, _, hsys⟩
      simpa only [Fintype.card_fin] using hsys.extensionComplexity_le
    have hceil_ge1 : 1 ≤ Nat.ceil ((2 : ℝ) ^ (c * (n : ℝ))) := by
      refine Nat.one_le_iff_ne_zero.mpr ?_
      intro h0
      have hle0 : (2 : ℝ) ^ (c * (n : ℝ)) ≤ 0 := Nat.ceil_eq_zero.mp h0
      linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (c * (n : ℝ))]
    have hr_ceil : r ≤ Nat.ceil ((2 : ℝ) ^ (c * (n : ℝ))) := by
      exact_mod_cast hr_lt.le.trans (Nat.le_ceil _)
    exact max_le (hr_le.trans (by exact_mod_cast hr_ceil)) (by exact_mod_cast hceil_ge1)
  have hcard_idx : Fintype.card { k : Fin (n + 1) // Odd k.val } ≤ n + 1 := by
    have := Fintype.card_subtype_le (fun k : Fin (n + 1) ↦ Odd k.val)
    simpa using this
  have hxc_le : extensionComplexity (oddParityMatchingPolytope n) ≤
      (((n + 1) * Nat.ceil ((2 : ℝ) ^ (c * (n : ℝ))) : ℕ) : ℕ∞) := by
    calc extensionComplexity (oddParityMatchingPolytope n)
        ≤ ∑ k : { k : Fin (n + 1) // Odd k.val },
            max (extensionComplexity (exactMatchingPolytope n k.1.val)) 1 := hbalas
      _ ≤ ∑ _k : { k : Fin (n + 1) // Odd k.val },
            (Nat.ceil ((2 : ℝ) ^ (c * (n : ℝ))) : ℕ∞) :=
          Finset.sum_le_sum fun k _ ↦ hbound_k k
      _ = ((Fintype.card { k : Fin (n + 1) // Odd k.val } *
            Nat.ceil ((2 : ℝ) ^ (c * (n : ℝ))) : ℕ) : ℕ∞) := by
          simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]
      _ ≤ (((n + 1) * Nat.ceil ((2 : ℝ) ^ (c * (n : ℝ))) : ℕ) : ℕ∞) := by
          exact_mod_cast Nat.mul_le_mul_right _ hcard_idx
  -- Convert `extensionComplexity ≤ M` into `HasExtendedFormulation` at some `r ≤ M`
  have hne_top : extensionComplexity (oddParityMatchingPolytope n) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) hxc_le
  obtain ⟨r, hr_eq⟩ := ENat.ne_top_iff_exists.mp hne_top
  have hEF_r : HasExtendedFormulation (oddParityMatchingPolytope n) r := by
    by_contra hno_r
    have hge : ((r + 1 : ℕ) : ℕ∞) ≤ extensionComplexity (oddParityMatchingPolytope n) := by
      rw [le_extensionComplexity_iff]
      intro s hs
      have hle_s : extensionComplexity (oddParityMatchingPolytope n) ≤ s := by
        rcases hs with ⟨_, _, _, _, _, _, _, _, hsys⟩
        simpa only [Fintype.card_fin] using hsys.extensionComplexity_le
      rw [← hr_eq] at hle_s
      have hrs : r ≤ s := by exact_mod_cast hle_s
      have hne_rs : r ≠ s := fun h ↦ hno_r (h ▸ hs)
      exact_mod_cast Nat.succ_le_of_lt (lt_of_le_of_ne hrs hne_rs)
    rw [← hr_eq] at hge
    have hnat : r + 1 ≤ r := by exact_mod_cast hge
    omega
  have hr_ge := hodd n hn1 r hEF_r
  have hr_le_nat : r ≤ (n + 1) * Nat.ceil ((2 : ℝ) ^ (c * (n : ℝ))) := by
    rw [← hr_eq] at hxc_le
    exact_mod_cast hxc_le
  have hceil_lt : (Nat.ceil ((2 : ℝ) ^ (c * (n : ℝ))) : ℝ) < (2 : ℝ) ^ (c * (n : ℝ)) + 1 :=
    Nat.ceil_lt_add_one (Real.rpow_pos_of_pos (by norm_num) _).le
  have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (c * (n : ℝ)) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hceil_le2 : (Nat.ceil ((2 : ℝ) ^ (c * (n : ℝ))) : ℝ) ≤ 2 * (2 : ℝ) ^ (c * (n : ℝ)) := by
    linarith
  have hn1_le : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge2
    push_cast; linarith
  have h4_lt_pow : (4 : ℝ) < (2 : ℝ) ^ ((c / 2) * (n : ℝ)) := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4]
    refine Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ?_
    have hcn : 4 < c * (n : ℝ) := by linarith [(div_lt_iff₀ hc).mp hn3]
    linarith
  have hn_le_pow : (n : ℝ) ≤ (2 : ℝ) ^ ((c / 2) * (n : ℝ)) := hN₂ n hn2
  have h4n_lt : 4 * (n : ℝ) < (2 : ℝ) ^ (c * (n : ℝ)) := by
    have hprod : 4 * (n : ℝ) < (2 : ℝ) ^ ((c / 2) * (n : ℝ)) * (2 : ℝ) ^ ((c / 2) * (n : ℝ)) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      calc 4 * (n : ℝ) < (2 : ℝ) ^ ((c / 2) * (n : ℝ)) * (n : ℝ) :=
            mul_lt_mul_of_pos_right h4_lt_pow hn_pos
        _ ≤ (2 : ℝ) ^ ((c / 2) * (n : ℝ)) * (2 : ℝ) ^ ((c / 2) * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hn_le_pow (Real.rpow_pos_of_pos (by norm_num) _).le
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at hprod
    convert hprod using 2
    ring
  have hr_r : (r : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (Nat.ceil ((2 : ℝ) ^ (c * (n : ℝ))) : ℝ) := by
    exact_mod_cast hr_le_nat
  have hr_lt_c0 : (r : ℝ) < (2 : ℝ) ^ (c₀ * (n : ℝ)) := by
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (c * (n : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    calc (r : ℝ)
        ≤ ((n + 1 : ℕ) : ℝ) * (Nat.ceil ((2 : ℝ) ^ (c * (n : ℝ))) : ℝ) := hr_r
      _ ≤ (2 * (n : ℝ)) * (2 * (2 : ℝ) ^ (c * (n : ℝ))) :=
          mul_le_mul hn1_le hceil_le2 (Nat.cast_nonneg _) (by positivity)
      _ = (4 * (n : ℝ)) * (2 : ℝ) ^ (c * (n : ℝ)) := by ring
      _ < (2 : ℝ) ^ (c * (n : ℝ)) * (2 : ℝ) ^ (c * (n : ℝ)) :=
          mul_lt_mul_of_pos_right h4n_lt hpow_pos
      _ = (2 : ℝ) ^ (c₀ * (n : ℝ)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1; dsimp only [c]; ring
  linarith

/-! ### Remark 1: Face Monotonicity and Balanced Exact Matching Polytopes -/

/-- **Remark 1 (face monotonicity, `parts/introduction.tex:30-32`)**:
for any `k ≤ k'` and `n - k ≤ n' - k'` (with `k ≤ n`, `k' ≤ n'`), `P_{I_{n, k}}` is isomorphic to
a face of `P_{I_{n', k'}}`, and consequently
`extensionComplexity (exactMatchingPolytope n k) ≤`
`extensionComplexity (exactMatchingPolytope n' k')`.
-/
theorem extensionComplexity_exactMatchingPolytope_mono {n k n' k' : ℕ}
    (hkn : k ≤ n) (hk'n' : k' ≤ n') (hkk' : k ≤ k') (hblue : n - k ≤ n' - k') :
    extensionComplexity (exactMatchingPolytope n k) ≤
      extensionComplexity (exactMatchingPolytope n' k') := by
  let dR : ℕ := k' - k
  let dB : ℕ := (n' - k') - (n - k)
  have hn'eq : n' = n + (dR + dB) := by omega
  let fixedEdge (t : Fin (dR + dB)) : Edge n' :=
    ⟨⟨n + t.val, by omega⟩, ⟨n + t.val, by omega⟩, if t.val < dR then .red else .blue⟩
  let C : Matrix (Fin (dR + dB)) (Edge n') ℝ :=
    Matrix.of fun t e ↦ if e = fixedEdge t then 1 else 0
  let d : Fin (dR + dB) → ℝ := fun _ ↦ 1
  have hC_mulVec : ∀ (x : Edge n' → ℝ) (t : Fin (dR + dB)), (C *ᵥ x) t = x (fixedEdge t) := by
    intro x t
    simp [C, mulVec, dotProduct]
  -- Every vertex of `exactMatchingPolytope n' k'` satisfies `C *ᵥ V M ≤ d`
  have hV_le : ∀ M : { M : PerfectMatching n' // M.redCount = k' }, C *ᵥ M.1.charVec ≤ d := by
    intro M t
    rw [hC_mulVec, PerfectMatching.charVec_eq_ite]
    dsimp only [d]
    split_ifs <;> norm_num
  have hface : exactMatchingPolytope n' k' ∩ { x | C *ᵥ x = d } =
      convexHull ℝ ((fun M : { M : PerfectMatching n' // M.redCount = k' } ↦ M.1.charVec) ''
        { M | C *ᵥ M.1.charVec = d }) := by
    rw [exactMatchingPolytope_eq_convexHull]
    exact convexHull_inter_mulVec_eq hV_le
  -- Linear projection restricting `Edge n' → ℝ` to `Edge n → ℝ`
  let proj : (Edge n' → ℝ) →ₗ[ℝ] (Edge n → ℝ) :=
    { toFun := fun x e ↦ x ⟨⟨e.u.val, by omega⟩, ⟨e.v.val, by omega⟩, e.c⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  -- Show `proj '' (exactMatchingPolytope n' k' ∩ {x | C *ᵥ x = d}) = exactMatchingPolytope n k`
  have himage : proj '' (exactMatchingPolytope n' k' ∩ { x | C *ᵥ x = d }) =
      exactMatchingPolytope n k := by
    rw [hface, exactMatchingPolytope_eq_convexHull, LinearMap.image_convexHull]
    congr 1
    ext y
    constructor
    · rintro ⟨_, ⟨M, hMd, rfl⟩, rfl⟩
      have hfix : ∀ t : Fin (dR + dB), M.1.memEdge (fixedEdge t) := fun t ↦ by
        have ht := congrFun hMd t
        rw [hC_mulVec, PerfectMatching.charVec_eq_ite] at ht
        by_contra hnot
        simp [hnot, d] at ht
      have hperm_lt : ∀ i : Fin n, (M.1.perm ⟨i.val, by omega⟩).val < n := by
        intro i
        by_contra hge
        let t : Fin (dR + dB) := ⟨(M.1.perm ⟨i.val, by omega⟩).val - n, by omega⟩
        have hft := (M.1.memEdge_iff _).mp (hfix t)
        have hv : (fixedEdge t).v = M.1.perm ⟨i.val, by omega⟩ := by
          ext; dsimp [fixedEdge, t]; omega
        have hu := M.1.perm.injective (hft.1.trans hv)
        have hval := congrArg Fin.val hu
        dsimp [fixedEdge, t] at hval
        omega
      have hsymm_lt : ∀ j : Fin n, (M.1.perm.symm ⟨j.val, by omega⟩).val < n := by
        intro j
        by_contra hge
        let t : Fin (dR + dB) := ⟨(M.1.perm.symm ⟨j.val, by omega⟩).val - n, by omega⟩
        have hft := (M.1.memEdge_iff _).mp (hfix t)
        have hu : (fixedEdge t).u = M.1.perm.symm ⟨j.val, by omega⟩ := by
          ext; dsimp [fixedEdge, t]; omega
        rw [hu, Equiv.apply_symm_apply] at hft
        have hval := congrArg Fin.val hft.1
        dsimp [fixedEdge, t] at hval
        omega
      let M₀ : PerfectMatching n :=
        { perm :=
            { toFun := fun i ↦ ⟨(M.1.perm ⟨i.val, by omega⟩).val, hperm_lt i⟩
              invFun := fun j ↦ ⟨(M.1.perm.symm ⟨j.val, by omega⟩).val, hsymm_lt j⟩
              left_inv := fun i ↦ by ext; simp
              right_inv := fun j ↦ by ext; simp }
          color := fun i ↦ M.1.color ⟨i.val, by omega⟩ }
      have hred₀ : M₀.redCount = k := by
        have hsplit : M.1.redCount = M₀.redCount + dR := by
          rw [PerfectMatching.redCount_eq_card, PerfectMatching.redCount_eq_card]
          have hpart : (Finset.univ.filter fun u : Fin n' ↦ M.1.color u = .red) =
              (Finset.univ.filter fun u : Fin n' ↦ u.val < n ∧ M.1.color u = .red) ∪
              (Finset.univ.filter fun u : Fin n' ↦ ¬ u.val < n ∧ M.1.color u = .red) := by
            ext u
            by_cases h : u.val < n
            · simp [h]
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, h,
                false_and, not_false_eq_true, true_and, false_or]
          have hdisj : Disjoint
              (Finset.univ.filter fun u : Fin n' ↦ u.val < n ∧ M.1.color u = .red)
              (Finset.univ.filter fun u : Fin n' ↦ ¬ u.val < n ∧ M.1.color u = .red) :=
            Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.1 h1.1
          rw [hpart, Finset.card_union_of_disjoint hdisj]
          have hc1 : (Finset.univ.filter fun u : Fin n' ↦ u.val < n ∧ M.1.color u = .red).card =
              (Finset.univ.filter fun i : Fin n ↦ M₀.color i = .red).card := by
            refine Finset.card_bij (fun u hu ↦ ⟨u.val, (Finset.mem_filter.mp hu).2.1⟩) ?_ ?_ ?_
            · intro u hu
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.2⟩
            · intro _ _ _ _ h
              have hval := congrArg Fin.val h
              exact Fin.ext hval
            · intro i hi
              exact ⟨⟨i.val, by omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt, (Finset.mem_filter.mp hi).2⟩,
                by ext; rfl⟩
          have hc2 : (Finset.univ.filter fun u : Fin n' ↦ ¬ u.val < n ∧ M.1.color u = .red).card =
              dR := by
            refine Eq.trans ?_ (Finset.card_range dR)
            refine Finset.card_bij (fun u _ ↦ u.val - n) ?_ ?_ ?_
            · intro u hu
              have hu' := (Finset.mem_filter.mp hu).2
              let t : Fin (dR + dB) := ⟨u.val - n, by omega⟩
              have hft := (M.1.memEdge_iff _).mp (hfix t)
              have heq : (fixedEdge t).u = u := Fin.ext (by dsimp [fixedEdge, t]; omega)
              rw [heq, hu'.2] at hft
              by_contra hge
              have hnot : ¬ t.val < dR := by
                intro hlt; exact hge (Finset.mem_range.mpr hlt)
              simp [fixedEdge, hnot] at hft
            · intro a ha b hb h
              have ha' := (Finset.mem_filter.mp ha).2.1
              have hb' := (Finset.mem_filter.mp hb).2.1
              exact Fin.ext (by omega)
            · intro a ha
              have ha' : a < dR := Finset.mem_range.mp ha
              let t : Fin (dR + dB) := ⟨a, by omega⟩
              have hft := (M.1.memEdge_iff _).mp (hfix t)
              refine ⟨⟨n + a, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega,
                ?_⟩, by dsimp; omega⟩
              have hc := hft.2
              simp only [fixedEdge, t, ha', ↓reduceIte] at hc
              exact hc
          rw [hc1, hc2]
        have := M.2
        omega
      refine ⟨⟨M₀, hred₀⟩, ?_⟩
      ext e
      simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, PerfectMatching.charVec_eq_ite,
        PerfectMatching.memEdge_iff]
      have hiff : M₀.perm e.u = e.v ∧ M₀.color e.u = e.c ↔
          M.1.perm ⟨e.u.val, by omega⟩ = ⟨e.v.val, by omega⟩ ∧
            M.1.color ⟨e.u.val, by omega⟩ = e.c := by
        simp [M₀, Fin.ext_iff]
      simp [hiff]
    · rintro ⟨M₀, rfl⟩
      let M' : PerfectMatching n' :=
        { perm :=
            { toFun := fun i ↦ if h : i.val < n then ⟨(M₀.1.perm ⟨i.val, h⟩).val, by omega⟩ else i
              invFun := fun i ↦
                if h : i.val < n then ⟨(M₀.1.perm.symm ⟨i.val, h⟩).val, by omega⟩ else i
              left_inv := fun i ↦ by
                by_cases h : i.val < n
                · simp only [h, (M₀.1.perm ⟨i.val, h⟩).isLt, ↓reduceDIte]; ext; simp
                · simp [h]
              right_inv := fun i ↦ by
                by_cases h : i.val < n
                · simp only [h, (M₀.1.perm.symm ⟨i.val, h⟩).isLt, ↓reduceDIte]; ext; simp
                · simp [h] }
          color := fun i ↦
            if h : i.val < n then M₀.1.color ⟨i.val, h⟩
            else if i.val - n < dR then .red else .blue }
      have hred' : M'.redCount = k' := by
        rw [PerfectMatching.redCount_eq_card]
        have hpart : (Finset.univ.filter fun i : Fin n' ↦ M'.color i = .red) =
            (Finset.univ.filter fun i : Fin n' ↦ i.val < n ∧ M'.color i = .red) ∪
            (Finset.univ.filter fun i : Fin n' ↦ ¬ i.val < n ∧ M'.color i = .red) := by
          ext i
          by_cases h : i.val < n
          · simp [h]
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, h,
              false_and, not_false_eq_true, true_and, false_or]
        have hdisj : Disjoint
            (Finset.univ.filter fun i : Fin n' ↦ i.val < n ∧ M'.color i = .red)
            (Finset.univ.filter fun i : Fin n' ↦ ¬ i.val < n ∧ M'.color i = .red) :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.1 h1.1
        rw [hpart, Finset.card_union_of_disjoint hdisj]
        have hc1 :
            (Finset.univ.filter fun i : Fin n' ↦ i.val < n ∧ M'.color i = .red).card = k := by
          rw [← M₀.2, PerfectMatching.redCount_eq_card]
          refine Finset.card_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2.1⟩) ?_ ?_ ?_
          · intro i hi
            have h := (Finset.mem_filter.mp hi).2
            simp only [M', h.1, ↓reduceDIte] at h
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩
          · intro _ _ _ _ h
            have hval := congrArg Fin.val h
            exact Fin.ext hval
          · intro a ha
            refine ⟨⟨a.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt, ?_⟩,
              by ext; rfl⟩
            simp only [M', a.isLt, ↓reduceDIte]
            exact (Finset.mem_filter.mp ha).2
        have hc2 : (Finset.univ.filter fun i : Fin n' ↦ ¬ i.val < n ∧ M'.color i = .red).card =
            dR := by
          refine Eq.trans ?_ (Finset.card_range dR)
          refine Finset.card_bij (fun i _ ↦ i.val - n) ?_ ?_ ?_
          · intro i hi
            have h := (Finset.mem_filter.mp hi).2
            simp only [M', h.1, ↓reduceDIte] at h
            by_contra hge
            have hnot : ¬ i.val - n < dR := fun hlt ↦ hge (Finset.mem_range.mpr hlt)
            simp [hnot] at h
          · intro a ha b hb h
            have ha' := (Finset.mem_filter.mp ha).2.1
            have hb' := (Finset.mem_filter.mp hb).2.1
            exact Fin.ext (by omega)
          · intro a ha
            have ha' : a < dR := Finset.mem_range.mp ha
            refine ⟨⟨n + a, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega,
              ?_⟩, by dsimp; omega⟩
            simp only [M', show ¬ (n + a < n) by omega, ↓reduceDIte,
              show n + a - n < dR by omega, ↓reduceIte]
        rw [hc1, hc2]; omega
      refine ⟨M'.charVec, ⟨⟨M', hred'⟩, ?_, rfl⟩, ?_⟩
      · ext t
        rw [hC_mulVec, PerfectMatching.charVec_eq_ite]
        have hmem : M'.memEdge (fixedEdge t) := by
          rw [PerfectMatching.memEdge_iff]
          have hnot : ¬ ((fixedEdge t).u.val < n) := by dsimp [fixedEdge]; omega
          refine ⟨?_, ?_⟩
          · simp [M', fixedEdge, hnot]
          · simp only [M', fixedEdge, hnot, ↓reduceDIte]
            have hsub : n + t.val - n = t.val := by omega
            simp [hsub]
        simp [hmem, d]
      · ext e
        simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, PerfectMatching.charVec_eq_ite,
          PerfectMatching.memEdge_iff]
        have hiff : M'.perm ⟨e.u.val, by omega⟩ = ⟨e.v.val, by omega⟩ ∧
            M'.color ⟨e.u.val, by omega⟩ = e.c ↔
            M₀.1.perm e.u = e.v ∧ M₀.1.color e.u = e.c := by
          simp [M', e.u.isLt, Fin.ext_iff]
        simp [hiff]
  rw [← himage]
  exact (extensionComplexity_image_linearMap_le _ proj).trans
    (extensionComplexity_inter_mulVec_eq_le _ C d)

/-- **Remark 1 (balanced exact matching lower bound, `parts/introduction.tex:30-32`)**:
for any constant `ε ∈ (0, 1 / 2)`, there exist `c > 0` and `N₀ : ℕ` such that for all `n ≥ N₀`
and every `k` with `ε * n ≤ k ≤ (1 - ε) * n`, every extended formulation of
`exactMatchingPolytope n k` has size at least `2 ^ (c * n)`. -/
theorem remark_xc_exact_balanced {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∀ k : ℕ, ε * (n : ℝ) ≤ (k : ℝ) → (k : ℝ) ≤ (1 - ε) * (n : ℝ) →
        ∀ r : ℕ, HasExtendedFormulation (exactMatchingPolytope n k) r →
          (2 : ℝ) ^ (c * (n : ℝ)) ≤ (r : ℝ) := by
  rcases theorem_xc_exact with ⟨c₁, hc₁, N₁, hexact⟩
  let c : ℝ := c₁ * ε / 2
  have hc : 0 < c := by positivity
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((N₁ + 2 : ℝ) / ε)
  refine ⟨c, hc, max N₂ 1, fun n hn k hk_lo hk_hi r hEF ↦ ?_⟩
  let m : ℕ := Nat.floor (ε * (n : ℝ))
  have hN2_le : (N₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_left N₂ 1).trans hn
  have hgt : (N₁ + 2 : ℝ) < ε * (n : ℝ) := by
    linarith [(div_lt_iff₀ hε0).mp (lt_of_lt_of_le hN₂ hN2_le)]
  have hm_ge : N₁ ≤ m := Nat.le_floor (by linarith)
  have hm_le_k : m ≤ k := Nat.floor_le_of_le hk_lo
  have hkn : k ≤ n := by
    have : (k : ℝ) ≤ (n : ℝ) := by nlinarith
    exact_mod_cast this
  have hm_le_nk : m ≤ n - k := by
    have hle : (m : ℝ) ≤ (n - k : ℕ) := by
      rw [Nat.cast_sub hkn]
      have h1 : (m : ℝ) ≤ ε * (n : ℝ) := Nat.floor_le (by positivity)
      linarith
    exact_mod_cast hle
  rcases hexact m hm_ge with ⟨k₀, hk₀_le, hk₀_lb⟩
  have hmono : extensionComplexity (exactMatchingPolytope m k₀) ≤
      extensionComplexity (exactMatchingPolytope n k) :=
    extensionComplexity_exactMatchingPolytope_mono hk₀_le hkn
      (hk₀_le.trans hm_le_k) (by omega)
  have hEF_le : extensionComplexity (exactMatchingPolytope m k₀) ≤ r := by
    refine hmono.trans ?_
    rcases hEF with ⟨_, _, _, _, _, _, _, _, hsys⟩
    simpa only [Fintype.card_fin] using hsys.extensionComplexity_le
  -- Extract a witness `s ≤ r` with `HasExtendedFormulation (exactMatchingPolytope m k₀) s`
  have hne_top : extensionComplexity (exactMatchingPolytope m k₀) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top r) hEF_le
  obtain ⟨s, hs_eq⟩ := ENat.ne_top_iff_exists.mp hne_top
  have hEF_s : HasExtendedFormulation (exactMatchingPolytope m k₀) s := by
    by_contra hno_s
    have hge : ((s + 1 : ℕ) : ℕ∞) ≤ extensionComplexity (exactMatchingPolytope m k₀) := by
      rw [le_extensionComplexity_iff]
      intro t ht
      have hle_t : extensionComplexity (exactMatchingPolytope m k₀) ≤ t := by
        rcases ht with ⟨_, _, _, _, _, _, _, _, hsys⟩
        simpa only [Fintype.card_fin] using hsys.extensionComplexity_le
      rw [← hs_eq] at hle_t
      have hst : s ≤ t := by exact_mod_cast hle_t
      exact_mod_cast Nat.succ_le_of_lt (lt_of_le_of_ne hst (fun h ↦ hno_s (h ▸ ht)))
    rw [← hs_eq] at hge
    have hnat : s + 1 ≤ s := by exact_mod_cast hge
    omega
  have hs_le_r : (s : ℝ) ≤ (r : ℝ) := by
    rw [← hs_eq] at hEF_le
    exact_mod_cast hEF_le
  have hs_ge := hk₀_lb s hEF_s
  have hm_half : (ε / 2) * (n : ℝ) ≤ (m : ℝ) := by
    have hfl : ε * (n : ℝ) - 1 < (m : ℝ) := Nat.sub_one_lt_floor (ε * (n : ℝ))
    have hN1_nn : (0 : ℝ) ≤ (N₁ : ℝ) := Nat.cast_nonneg N₁
    linarith
  have hpow_le : (2 : ℝ) ^ (c * (n : ℝ)) ≤ (2 : ℝ) ^ (c₁ * (m : ℝ)) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    dsimp only [c]
    nlinarith
  exact (hpow_le.trans hs_ge).trans hs_le_r

/-! ### Remark 2: Even-Parity Polytope and Simple-Graph 3-Path Subdivision Gadget -/

/-- Toggle edge color `red ↔ blue`. -/
private def Color.flip : Color → Color
  | .red => .blue
  | .blue => .red

private theorem Color.flip_flip (c : Color) : c.flip.flip = c := by cases c <;> rfl

/-- **Remark 2 (even-parity extension complexity, `parts/introduction.tex:47`)**:
for every `n > 0`, the even-parity and odd-parity bipartite perfect matching polytopes are linearly
isomorphic (by flipping the color of all edges incident to vertex `0 ∈ U`), so they have equal
extension complexity. -/
theorem extensionComplexity_evenParityMatchingPolytope_eq {n : ℕ} (hn : 0 < n) :
    extensionComplexity (evenParityMatchingPolytope n) =
      extensionComplexity (oddParityMatchingPolytope n) := by
  let u₀ : Fin n := ⟨0, hn⟩
  let flipEdge : Edge n ≃ Edge n :=
    { toFun := fun e ↦ if e.u = u₀ then ⟨e.u, e.v, e.c.flip⟩ else e
      invFun := fun e ↦ if e.u = u₀ then ⟨e.u, e.v, e.c.flip⟩ else e
      left_inv := fun e ↦ by
        by_cases h : e.u = u₀
        · simp only [h, ↓reduceIte, Color.flip_flip]; exact Edge.ext h.symm rfl rfl
        · simp [h]
      right_inv := fun e ↦ by
        by_cases h : e.u = u₀
        · simp only [h, ↓reduceIte, Color.flip_flip]; exact Edge.ext h.symm rfl rfl
        · simp [h] }
  let L : (Edge n → ℝ) →ₗ[ℝ] (Edge n → ℝ) :=
    { toFun := fun x e ↦ x (flipEdge e)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let flipM (M : PerfectMatching n) : PerfectMatching n :=
    ⟨M.perm, fun u ↦ if u = u₀ then (M.color u).flip else M.color u⟩
  have hflipM_inv : ∀ M, flipM (flipM M) = M := fun M ↦ by
    refine PerfectMatching.ext rfl (funext fun u ↦ ?_)
    by_cases h : u = u₀ <;> simp [flipM, h, Color.flip_flip]
  have hL_char : ∀ M : PerfectMatching n, L M.charVec = (flipM M).charVec := fun M ↦ by
    ext e
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, PerfectMatching.charVec_eq_ite,
      PerfectMatching.memEdge_iff, flipEdge, Equiv.coe_fn_mk, flipM]
    by_cases h : e.u = u₀
    · simp only [h, ↓reduceIte]
      have hcol : M.color u₀ = e.c.flip ↔ (M.color u₀).flip = e.c := by
        cases M.color u₀ <;> cases e.c <;> decide
      simp [hcol]
    · simp [h]
  have hflipM_par : ∀ M : PerfectMatching n, (flipM M).redCount % 2 ≠ M.redCount % 2 := by
    intro M
    have hdiff : ∀ u : Fin n,
        (if (flipM M).color u = .red then (1 : ZMod 2) else 0) =
          (if M.color u = .red then (1 : ZMod 2) else 0) + (if u = u₀ then 1 else 0) := fun u ↦ by
      by_cases h : u = u₀
      · subst h
        cases hc : M.color u₀ <;> (simp only [flipM, ↓reduceIte, hc, Color.flip]; decide)
      · simp [flipM, h]
    have hz : ((flipM M).redCount : ZMod 2) = (M.redCount : ZMod 2) + 1 := by
      rw [PerfectMatching.redCount_eq_card, PerfectMatching.redCount_eq_card]
      simp_rw [← Finset.sum_boole (R := ZMod 2)]
      simp_rw [hdiff, Finset.sum_add_distrib]
      simp
    intro heq
    have hz' : ((flipM M).redCount : ZMod 2) = (M.redCount : ZMod 2) :=
      (ZMod.natCast_eq_natCast_iff' _ _ 2).mpr heq
    rw [hz] at hz'
    have h10 : (1 : ZMod 2) = 0 := by linear_combination hz'
    exact absurd h10 (by decide)
  have hodd_even : L '' oddParityMatchingPolytope n = evenParityMatchingPolytope n := by
    rw [oddParityMatchingPolytope_eq_convexHull, evenParityMatchingPolytope_eq_convexHull,
      LinearMap.image_convexHull]
    congr 1
    ext y
    constructor
    · rintro ⟨_, ⟨M, rfl⟩, rfl⟩
      rw [hL_char]
      refine ⟨⟨flipM M.1, ?_⟩, rfl⟩
      rw [PerfectMatching.isEvenRed_iff, Nat.even_iff]
      have ho := Nat.odd_iff.mp ((PerfectMatching.isOddRed_iff M.1).mp M.2)
      have hne := hflipM_par M.1
      omega
    · rintro ⟨M, rfl⟩
      have hodd : (flipM M.1).IsOddRed := by
        rw [PerfectMatching.isOddRed_iff, Nat.odd_iff]
        have he := Nat.even_iff.mp ((PerfectMatching.isEvenRed_iff M.1).mp M.2)
        have hne := hflipM_par M.1
        omega
      refine ⟨(flipM M.1).charVec, ⟨⟨flipM M.1, hodd⟩, rfl⟩, ?_⟩
      rw [hL_char, hflipM_inv]
  have heven_odd : L '' evenParityMatchingPolytope n = oddParityMatchingPolytope n := by
    rw [← hodd_even, Set.image_image]
    have hLL : ∀ x, L (L x) = x := fun x ↦ by
      ext e
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk]
      exact congrArg x (flipEdge.left_inv e)
    simp [hLL]
  exact extensionComplexity_eq_of_linearMaps L L hodd_even heven_odd

/-- Exponential extension complexity of the even-parity bipartite perfect matching polytope
(`parts/introduction.tex:47`, Remark 2). -/
theorem theorem_xc_even :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∀ r : ℕ, HasExtendedFormulation (evenParityMatchingPolytope n) r →
        (2 : ℝ) ^ (c * (n : ℝ)) ≤ (r : ℝ) := by
  rcases theorem_xc_odd with ⟨c, hc, N₀, hodd⟩
  refine ⟨c, hc, max N₀ 1, fun n hn r hEF ↦ ?_⟩
  have heq := extensionComplexity_evenParityMatchingPolytope_eq
    (Nat.lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N₀ 1).trans hn))
  have hle : extensionComplexity (oddParityMatchingPolytope n) ≤ r := by
    rw [← heq]
    rcases hEF with ⟨_, _, _, _, _, _, _, _, hsys⟩
    simpa only [Fintype.card_fin] using hsys.extensionComplexity_le
  have hne_top : extensionComplexity (oddParityMatchingPolytope n) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top r) hle
  obtain ⟨s, hs_eq⟩ := ENat.ne_top_iff_exists.mp hne_top
  have hEF_s : HasExtendedFormulation (oddParityMatchingPolytope n) s := by
    by_contra hno_s
    have hge : ((s + 1 : ℕ) : ℕ∞) ≤ extensionComplexity (oddParityMatchingPolytope n) := by
      rw [le_extensionComplexity_iff]
      intro t ht
      have hle_t : extensionComplexity (oddParityMatchingPolytope n) ≤ t := by
        rcases ht with ⟨_, _, _, _, _, _, _, _, hsys⟩
        simpa only [Fintype.card_fin] using hsys.extensionComplexity_le
      rw [← hs_eq] at hle_t
      have hst : s ≤ t := by exact_mod_cast hle_t
      exact_mod_cast Nat.succ_le_of_lt (lt_of_le_of_ne hst (fun h ↦ hno_s (h ▸ ht)))
    rw [← hs_eq] at hge
    have hnat : s + 1 ≤ s := by exact_mod_cast hge
    omega
  have hs_le_r : (s : ℝ) ≤ (r : ℝ) := by rw [← hs_eq] at hle; exact_mod_cast hle
  exact (hodd n ((le_max_left N₀ 1).trans hn) s hEF_s).trans hs_le_r

/-- Edges of the simple bipartite 3-path subdivision gadget (`parts/introduction.tex:48-55`):
each colored edge `e = (u, v, c)` of `G_n` is replaced by the 3-edge path
`(u, x_e)` (`slot = 0`), `(y_e, x_e)` (`slot = 1`), `(y_e, v)` (`slot = 2`). -/
abbrev SimpleGadgetEdge (n : ℕ) : Type := Edge n × Fin 3

/-- Bipartite endpoints `(left ∈ U ⊕ Edge n, right ∈ V ⊕ Edge n)` of each edge in the simple
3-path gadget (`parts/introduction.tex:48-50`). -/
def SimpleGadgetEdge.endpoints {n : ℕ} (ge : SimpleGadgetEdge n) :
    (Fin n ⊕ Edge n) × (Fin n ⊕ Edge n) :=
  match ge.2 with
  | ⟨0, _⟩ => (.inl ge.1.u, .inr ge.1)
  | ⟨1, _⟩ => (.inr ge.1, .inr ge.1)
  | ⟨2, _⟩ => (.inr ge.1, .inl ge.1.v)

/-- The 3-path subdivision graph is a simple bipartite graph (no parallel edges). -/
theorem SimpleGadgetEdge.endpoints_injective (n : ℕ) :
    Function.Injective (SimpleGadgetEdge.endpoints (n := n)) := by
  rintro ⟨e₁, s₁⟩ ⟨e₂, s₂⟩ h
  fin_cases s₁ <;> fin_cases s₂
  · simp only [SimpleGadgetEdge.endpoints, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at h
    exact Prod.ext h.2 rfl
  · simp [SimpleGadgetEdge.endpoints] at h
  · simp [SimpleGadgetEdge.endpoints] at h
  · simp [SimpleGadgetEdge.endpoints] at h
  · simp only [SimpleGadgetEdge.endpoints, Prod.mk.injEq, Sum.inr.injEq, and_self] at h
    exact Prod.ext h rfl
  · simp [SimpleGadgetEdge.endpoints] at h
  · simp [SimpleGadgetEdge.endpoints] at h
  · simp [SimpleGadgetEdge.endpoints] at h
  · simp only [SimpleGadgetEdge.endpoints, Prod.mk.injEq, Sum.inr.injEq, Sum.inl.injEq] at h
    exact Prod.ext h.1 rfl

/-- Edge color in the simple 3-path gadget (`parts/introduction.tex:49`):
only `(u, x_e)` for a red edge `e` is red; all other edges are blue. -/
def SimpleGadgetEdge.color {n : ℕ} (ge : SimpleGadgetEdge n) : Color :=
  if ge.2 = 0 ∧ ge.1.c = .red then .red else .blue

/-- Characteristic vector of the simple-graph perfect matching corresponding to `M`
(`parts/introduction.tex:50-54`): `(e, 0)` and `(e, 2)` take `χ^M_e`, and `(e, 1)` takes
`1 - χ^M_e`. -/
def gadgetCharVec {n : ℕ} (M : PerfectMatching n) : SimpleGadgetEdge n → ℝ :=
  fun ge ↦
    match ge.2 with
    | ⟨0, _⟩ => M.charVec ge.1
    | ⟨1, _⟩ => 1 - M.charVec ge.1
    | ⟨2, _⟩ => M.charVec ge.1

/-- Odd-parity matching polytope of the simple 3-path subdivision graph
(`parts/introduction.tex:48-56`). -/
def simpleGadgetOddPolytope (n : ℕ) : Set (SimpleGadgetEdge n → ℝ) :=
  convexHull ℝ (Set.range fun M : OddRedMatching n ↦ gadgetCharVec M.1)

/-- **Remark 2 (simple-graph gadget reduction, `parts/introduction.tex:48-56`)**:
the odd-parity matching polytope of the simple bipartite 3-path subdivision graph has the exact
same extension complexity as `oddParityMatchingPolytope n`. -/
theorem extensionComplexity_simpleGadget_eq (n : ℕ) :
    extensionComplexity (simpleGadgetOddPolytope n) =
      extensionComplexity (oddParityMatchingPolytope n) := by
  -- Affine embedding `T *ᵥ x + t` from `Edge n → ℝ` into `SimpleGadgetEdge n → ℝ`
  let T : Matrix (SimpleGadgetEdge n) (Edge n) ℝ :=
    Matrix.of fun ge e ↦
      if ge.1 = e then
        match ge.2 with
        | ⟨0, _⟩ => 1
        | ⟨1, _⟩ => -1
        | ⟨2, _⟩ => 1
      else 0
  let t : SimpleGadgetEdge n → ℝ := fun ge ↦
    match ge.2 with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => 0
  have haff_apply : ∀ (x : Edge n → ℝ) (ge : SimpleGadgetEdge n),
      (T *ᵥ x + t) ge =
        match ge.2 with
        | ⟨0, _⟩ => x ge.1
        | ⟨1, _⟩ => 1 - x ge.1
        | ⟨2, _⟩ => x ge.1 := by
    intro x ⟨e, s⟩
    simp only [Pi.add_apply, mulVec, dotProduct, T, t, Matrix.of_apply]
    fin_cases s
    · simp
    · simp; ring
    · simp
  have hfwd : (fun x ↦ T *ᵥ x + t) '' oddParityMatchingPolytope n =
      simpleGadgetOddPolytope n := by
    rw [oddParityMatchingPolytope_eq_convexHull, simpleGadgetOddPolytope, image_affine_convexHull]
    congr 1
    ext y
    constructor
    · rintro ⟨_, ⟨M, rfl⟩, rfl⟩
      refine ⟨M, ?_⟩
      ext ⟨e, s⟩
      dsimp only
      rw [haff_apply]
      fin_cases s <;> rfl
    · rintro ⟨M, rfl⟩
      refine ⟨M.1.charVec, ⟨M, rfl⟩, ?_⟩
      ext ⟨e, s⟩
      dsimp only
      rw [haff_apply]
      fin_cases s <;> rfl
  -- Linear projection `proj y e = y (e, 0)` from `SimpleGadgetEdge n → ℝ` back to `Edge n → ℝ`
  let proj : (SimpleGadgetEdge n → ℝ) →ₗ[ℝ] (Edge n → ℝ) :=
    { toFun := fun y e ↦ y (e, 0)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hbwd : proj '' simpleGadgetOddPolytope n = oddParityMatchingPolytope n := by
    rw [simpleGadgetOddPolytope, oddParityMatchingPolytope_eq_convexHull,
      LinearMap.image_convexHull]
    congr 1
    ext y
    constructor
    · rintro ⟨_, ⟨M, rfl⟩, rfl⟩
      exact ⟨M, rfl⟩
    · rintro ⟨M, rfl⟩
      exact ⟨gadgetCharVec M.1, ⟨M, rfl⟩, rfl⟩
  apply le_antisymm
  · rw [← hfwd]
    exact extensionComplexity_image_affine_le _ T t
  · rw [← hbwd]
    exact extensionComplexity_image_linearMap_le _ proj

/-! ### Non-Vacuity Witnesses -/

/-- Joint non-vacuity witness for `theorem_feasible_poly` (`G` feasible with an odd-red perfect
matching on `n = 2`). -/
theorem witness_feasible_graph :
    ∃ G : ColoredBipartiteGraph 2, G.IsFeasibleLP ∧ G.HasOddRedPM := by
  let M : PerfectMatching 2 :=
    ⟨Equiv.refl (Fin 2), fun u ↦ if u = 0 then .red else .blue⟩
  let G : ColoredBipartiteGraph 2 := ⟨Finset.univ⟩
  have hM : G.HasMatching M := (G.hasMatching_iff M).mpr fun _ ↦ Finset.mem_univ _
  have hodd : M.IsOddRed := by
    rw [PerfectMatching.isOddRed_iff, PerfectMatching.redCount_eq_card]
    have hf : (Finset.univ.filter fun u : Fin 2 ↦ M.color u = .red) = {0} := by
      ext u; fin_cases u <;> simp [M]
    rw [hf, Finset.card_singleton]
    exact odd_one
  have hhas : G.HasOddRedPM := G.hasOddRedPM_iff.mpr ⟨M, hM, hodd⟩
  exact ⟨G, (theorem_feasible_poly G).mpr hhas, hhas⟩

/-- Joint non-vacuity witness for the infeasible direction of `theorem_feasible_poly` (a graph on
`n = 2` with only blue edges has no odd-red matching and an infeasible LP). -/
theorem witness_infeasible_graph :
    ∃ G : ColoredBipartiteGraph 2, ¬ G.IsFeasibleLP ∧ ¬ G.HasOddRedPM := by
  let G : ColoredBipartiteGraph 2 := ⟨Finset.univ.filter fun e : Edge 2 ↦ e.c = .blue⟩
  have hno : ¬ G.HasOddRedPM := by
    intro h
    rcases G.hasOddRedPM_iff.mp h with ⟨M, hM, hodd⟩
    have h0 : M.redCount = 0 := by
      rw [PerfectMatching.redCount_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u _ hc
      have hmem := (Finset.mem_filter.mp ((G.hasMatching_iff M).mp hM u)).2
      simp only [PerfectMatching.edge_c] at hmem
      rw [hc] at hmem
      exact absurd hmem (by decide)
    rw [PerfectMatching.isOddRed_iff, h0] at hodd
    exact absurd hodd (by decide)
  exact ⟨G, fun hf ↦ hno ((theorem_feasible_poly G).mp hf), hno⟩

end Papers.arxiv_2211_09106
