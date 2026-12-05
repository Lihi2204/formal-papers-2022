module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Gamal, Fu-Gui Shi, "Existence and
   uniqueness of fixed point on closed ball in multiplicative $\mathbf{G}_\mathcal{M}-$metric
   space", arXiv:2206.06345 (v1), https://arxiv.org/abs/2206.06345. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_06345.DeltaImplicitContraction

import Mathlib.Tactic

/-!
# Closed-Ball Root and Power Contraction Fixed-Point Theorems

This module formalizes Theorem 3.1 and Corollaries 3.2, 3.4, and 3.5 of Section 3 ("Main Results")
of Mohamed Gamal and Fu-Gui Shi, *"Existence and uniqueness of fixed point on closed ball in
multiplicative $\mathbf{G}_{\mathcal{M}}$-metric space"*, `arXiv:2206.06345v1`, under standard
Lean axioms. Generalized $\Delta$-implicit contractions (Theorem 3.6) reside in
`Papers.arxiv_2206_06345.DeltaImplicitContraction`.

## Main declarations

- **$m$-th root and power contractions on closed $G_{\mathcal{M}}$-balls (Theorem 3.1,
  Corollary 3.2)**:
  - `Papers.arxiv_2206_06345.existsUnique_fixedPt_closedGBall_of_rootContraction`,
    `Papers.arxiv_2206_06345.exists_fixedPt_closedGBall_of_ordered_rootContraction`,
    `Papers.arxiv_2206_06345.existsUnique_fixedPt_closedGBall_of_ordered_rootContraction`.
  - `Papers.arxiv_2206_06345.existsUnique_fixedPt_closedGBall_of_contraction`,
    `Papers.arxiv_2206_06345.exists_fixedPt_closedGBall_of_ordered_contraction`,
    `Papers.arxiv_2206_06345.existsUnique_fixedPt_closedGBall_of_ordered_contraction`.
- **$m$-th root and power contractions on closed multiplicative metric balls (Corollaries 3.4,
  3.5)**:
  - `Papers.arxiv_2206_06345.existsUnique_fixedPt_closedMulBall_of_rootContraction`,
    `Papers.arxiv_2206_06345.exists_fixedPt_closedMulBall_of_ordered_rootContraction`,
    `Papers.arxiv_2206_06345.existsUnique_fixedPt_closedMulBall_of_ordered_rootContraction`.
  - `Papers.arxiv_2206_06345.existsUnique_fixedPt_closedMulBall_of_contraction`,
    `Papers.arxiv_2206_06345.exists_fixedPt_closedMulBall_of_ordered_contraction`,
    `Papers.arxiv_2206_06345.existsUnique_fixedPt_closedMulBall_of_ordered_contraction`.

## Formalization notes

See `## Formalization Notes` in `Papers/arxiv_2206_06345/README.md` for details and counterexamples
regarding the multiplicative center-displacement condition $1 \le \gamma$ and
$G(\nu_0, F\nu_0, F\nu_0) \le \gamma^{1 - \eta}$ (respectively
$d(\nu_0, F\nu_0) \le \gamma^{1 - \eta}$), closed-ball scoping of fixed-point uniqueness, and the
explicit monotone-Picard hypotheses in the ordered proofs.
-/

public section

namespace Papers.arxiv_2206_06345

open Filter Set Metric GMetric
open scoped Topology

/-! ### Unordered and Ordered Closed-Ball $m$-th Root Contractions (Theorem 3.1) -/

section RootContractions

/-- Unordered closed-ball $m$-th root contraction fixed-point theorem on a complete multiplicative
$G_{\mathcal{M}}$-metric space, deduced directly from Theorem 3.6. -/
theorem existsUnique_fixedPt_closedGBall_of_rootContraction {L : Type*}
    {G : L → L → L → ℝ} (hG : IsMultiplicativeGMetric G) (hc : IsGComplete G)
    {F : L → L} {ν₀ : L} {m : ℕ} (hm : 0 < m) {η γ : ℝ}
    (hη₀ : 0 ≤ η) (hη₁ : η < 1) (hγ : 1 ≤ γ)
    (hcontr : ∀ ν ∈ closedGBall G ν₀ γ, ∀ ϖ ∈ closedGBall G ν₀ γ,
      ∀ ϑ ∈ closedGBall G ν₀ γ,
      mthRoot m (G (F ν) (F ϖ) (F ϑ)) ≤ (mthRoot m (G ν ϖ ϑ)) ^ η)
    (hball : G ν₀ (F ν₀) (F ν₀) ≤ γ ^ (1 - η)) :
    ∃ νStar ∈ closedGBall G ν₀ γ,
      Function.IsFixedPt F νStar ∧ G νStar νStar νStar = 1 ∧
      (∀ ϖ ∈ closedGBall G ν₀ γ, Function.IsFixedPt F ϖ → ϖ = νStar) :=
  existsUnique_fixedPt_closedGBall_of_deltaImplicit hG hc hm hη₀ hη₁ hγ
    (fun ν hν ϖ hϖ ϑ hϑ ↦
      (hcontr ν hν ϖ hϖ ϑ hϑ).trans (rpow_mthRoot_le_deltaImplicitBound hG F m hη₀ ν ϖ ϑ))
    hball

private theorem ordered_picard_package_of_rootContraction {L : Type*} [PartialOrder L]
    {G : L → L → L → ℝ} (hG : IsMultiplicativeGMetric G) (hc : IsGComplete G)
    {F : L → L} {ν₀ : L} {m : ℕ} (hm : 0 < m) {η γ : ℝ}
    (hη₀ : 0 ≤ η) (hη₁ : η < 1) (hγ : 1 ≤ γ)
    (hmono : MonotoneOn F (closedGBall G ν₀ γ)) (hF₀ : F ν₀ ≤ ν₀)
    (hcontr : ∀ ν ∈ closedGBall G ν₀ γ, ∀ ϖ ∈ closedGBall G ν₀ γ,
      ∀ ϑ ∈ closedGBall G ν₀ γ, PairwiseComparableTriple ν ϖ ϑ →
      mthRoot m (G (F ν) (F ϖ) (F ϑ)) ≤ (mthRoot m (G ν ϖ ϑ)) ^ η)
    (hball : G ν₀ (F ν₀) (F ν₀) ≤ γ ^ (1 - η))
    (hnoninc : ∀ (xseq : ℕ → L) (s : L), (∀ n, xseq n ∈ closedGBall G ν₀ γ) →
      Antitone xseq → GConvergesTo G xseq s → ∀ n, s ≤ xseq n) :
    (∀ j : ℕ, F^[j] ν₀ ∈ closedGBall G ν₀ γ) ∧
      (∀ n : ℕ, G ν₀ (F^[n] ν₀) (F^[n] ν₀) ≤ γ ^ (1 - η ^ n)) ∧
      ∃ νStar ∈ closedGBall G ν₀ γ,
        Function.IsFixedPt F νStar ∧ G νStar νStar νStar = 1 ∧
        GConvergesTo G (fun j ↦ F^[j] ν₀) νStar ∧ (∀ j : ℕ, νStar ≤ F^[j] ν₀) := by
  let ν : ℕ → L := fun j ↦ F^[j] ν₀
  have hν_succ : ∀ j, F (ν j) = ν (j + 1) := fun j ↦
    (Function.iterate_succ_apply' F j ν₀).symm
  let b : ℝ := G ν₀ (F ν₀) (F ν₀)
  have hb1 : 1 ≤ b := hG.one_le ν₀ (F ν₀) (F ν₀)
  have hb_pos : 0 < b := zero_lt_one.trans_le hb1
  have hind : ∀ n : ℕ, (∀ j ≤ n, ν j ∈ closedGBall G ν₀ γ) ∧
      (∀ j < n, ν (j + 1) ≤ ν j ∧ G (ν j) (ν (j + 1)) (ν (j + 1)) ≤ b ^ (η ^ j)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun j hj ↦ ?_, fun j hj ↦ (Nat.not_lt_zero j hj).elim⟩
      rw [Nat.le_zero.mp hj]; exact center_mem_closedMulGBall hG hγ
    | succ n ih =>
      rcases ih with ⟨hmem, hstep⟩
      have hstep_succ :
          ∀ j < n + 1, ν (j + 1) ≤ ν j ∧ G (ν j) (ν (j + 1)) (ν (j + 1)) ≤ b ^ (η ^ j) := by
        intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | hj_eq
        · exact hstep j hlt
        · subst hj_eq
          cases j with
          | zero =>
            refine ⟨hF₀, ?_⟩
            change G ν₀ (F ν₀) (F ν₀) ≤ b ^ (η ^ 0)
            rw [pow_zero, Real.rpow_one]
          | succ k =>
            have hk_mem : ν k ∈ closedGBall G ν₀ γ := hmem k (Nat.le_succ k)
            have hk1_mem : ν (k + 1) ∈ closedGBall G ν₀ γ := hmem (k + 1) le_rfl
            rcases hstep k (Nat.lt_succ_self k) with ⟨hk_le, hk_dist⟩
            have hk_le_next : ν (k + 2) ≤ ν (k + 1) := by
              simpa only [hν_succ] using hmono hk1_mem hk_mem hk_le
            have hcomp : PairwiseComparableTriple (ν k) (ν (k + 1)) (ν (k + 1)) :=
              .pair_right_of_ge hk_le
            have hroot := hcontr (ν k) hk_mem (ν (k + 1)) hk1_mem (ν (k + 1)) hk1_mem hcomp
            rw [hν_succ k, hν_succ (k + 1)] at hroot
            have hraw : G (ν (k + 1)) (ν (k + 2)) (ν (k + 2)) ≤
                (G (ν k) (ν (k + 1)) (ν (k + 1))) ^ η :=
              (mthRoot_le_rpow_iff hm (hG.nonneg _ _ _) (hG.nonneg _ _ _)).mp hroot
            refine ⟨hk_le_next,
              rpow_step_pow_succ (hG.nonneg _ _ _) hb_pos.le hη₀ hraw hk_dist⟩
      have hrad_top : G ν₀ (ν (n + 1)) (ν (n + 1)) ≤ γ ^ (1 - η ^ (n + 1)) :=
        chain_le_gamma_sub hG ν hb1 hη₀ hη₁ hγ hball (n + 1) fun j hj ↦ (hstep_succ j hj).2
      have hmem_top : ν (n + 1) ∈ closedGBall G ν₀ γ :=
        mem_closedMulGBall_iff.mpr (hrad_top.trans (gamma_rpow_one_sub_pow_le hη₀ hγ (n + 1)))
      refine ⟨fun j hj ↦ ?_, hstep_succ⟩
      rcases Nat.le_iff_lt_or_eq.mp hj with hlt | rfl
      · exact hmem j (Nat.lt_succ_iff.mp hlt)
      · exact hmem_top
  have hmem_all : ∀ j, ν j ∈ closedGBall G ν₀ γ := fun j ↦ (hind j).1 j le_rfl
  have hstep_all : ∀ j, G (ν j) (ν (j + 1)) (ν (j + 1)) ≤ b ^ (η ^ j) := fun j ↦
    ((hind (j + 1)).2 j (Nat.lt_succ_self j)).2
  have hanti : Antitone ν := antitone_nat_of_succ_le fun j ↦
    ((hind (j + 1)).2 j (Nat.lt_succ_self j)).1
  have hrad_all : ∀ n, G ν₀ (ν n) (ν n) ≤ γ ^ (1 - η ^ n) := fun n ↦
    chain_le_gamma_sub hG ν hb1 hη₀ hη₁ hγ hball n fun j _ ↦ hstep_all j
  have hcauchy : IsGCauchySeq G ν :=
    isGCauchySeq_of_step_rpow hG hb1 hη₀ hη₁ hγ hball hstep_all
  rcases isMulGComplete_iff.mp hc ν hcauchy with ⟨νStar, hconv⟩
  have hStar_mem : νStar ∈ closedGBall G ν₀ γ :=
    hG.mem_closedMulGBall_of_mulGConvergesTo hmem_all hconv
  have hStar_le : ∀ j, νStar ≤ ν j := hnoninc ν νStar hmem_all hanti hconv
  have hlim1 : Tendsto (fun j ↦ G νStar (ν (j + 1)) (ν (j + 1))) atTop (𝓝 1) :=
    (hG.mulGConvergesTo_iff_tendsto_right.mp hconv).comp (tendsto_add_atTop_nat 1)
  have hlim2 : Tendsto (fun j ↦ (G (ν j) νStar νStar) ^ η) atTop (𝓝 1) := by
    simpa only [Real.one_rpow] using tendsto_rpow_const_of_pos zero_lt_one
      (fun j ↦ hG.pos _ _ _) (hG.mulGConvergesTo_iff_tendsto.mp hconv) η
  have hprod_lim :
      Tendsto (fun j ↦ G νStar (ν (j + 1)) (ν (j + 1)) * (G (ν j) νStar νStar) ^ η)
        atTop (𝓝 1) := by simpa using hlim1.mul hlim2
  have hfix_le_one : G νStar (F νStar) (F νStar) ≤ 1 := by
    refine ge_of_tendsto' hprod_lim fun j ↦ ?_
    have hroot := hcontr (ν j) (hmem_all j) νStar hStar_mem νStar hStar_mem
      (.pair_right_of_ge (hStar_le j))
    rw [hν_succ j] at hroot
    have hstep_star : G (ν (j + 1)) (F νStar) (F νStar) ≤ (G (ν j) νStar νStar) ^ η :=
      (mthRoot_le_rpow_iff hm (hG.nonneg _ _ _) (hG.nonneg _ _ _)).mp hroot
    exact (hG.rect_ineq νStar (F νStar) (F νStar) (ν (j + 1))).trans
      (mul_le_mul_of_nonneg_left hstep_star (hG.nonneg _ _ _))
  have hG_fix : G νStar (F νStar) (F νStar) = 1 :=
    le_antisymm hfix_le_one (hG.one_le νStar (F νStar) (F νStar))
  exact ⟨hmem_all, hrad_all, νStar, hStar_mem, (hG.eq_one_iff.mp hG_fix).1.symm,
    hG.self νStar, hconv, hStar_le⟩

/-- Ordered closed-ball fixed-point existence theorem for comparable-triple $m$-th root
contractions on an ordered complete multiplicative $G_{\mathcal{M}}$-metric space. -/
theorem exists_fixedPt_closedGBall_of_ordered_rootContraction {L : Type*} [PartialOrder L]
    {G : L → L → L → ℝ} (hG : IsMultiplicativeGMetric G) (hc : IsGComplete G)
    {F : L → L} {ν₀ : L} {m : ℕ} (hm : 0 < m) {η γ : ℝ}
    (hη₀ : 0 ≤ η) (hη₁ : η < 1) (hγ : 1 ≤ γ)
    (hmono : MonotoneOn F (closedGBall G ν₀ γ)) (hF₀ : F ν₀ ≤ ν₀)
    (hcontr : ∀ ν ∈ closedGBall G ν₀ γ, ∀ ϖ ∈ closedGBall G ν₀ γ,
      ∀ ϑ ∈ closedGBall G ν₀ γ, PairwiseComparableTriple ν ϖ ϑ →
      mthRoot m (G (F ν) (F ϖ) (F ϑ)) ≤ (mthRoot m (G ν ϖ ϑ)) ^ η)
    (hball : G ν₀ (F ν₀) (F ν₀) ≤ γ ^ (1 - η))
    (hnoninc : ∀ (xseq : ℕ → L) (s : L), (∀ n, xseq n ∈ closedGBall G ν₀ γ) →
      Antitone xseq → GConvergesTo G xseq s → ∀ n, s ≤ xseq n) :
    ∃ νStar ∈ closedGBall G ν₀ γ,
      Function.IsFixedPt F νStar ∧ G νStar νStar νStar = 1 ∧
      GConvergesTo G (fun j ↦ F^[j] ν₀) νStar := by
  rcases ordered_picard_package_of_rootContraction hG hc hm hη₀ hη₁ hγ hmono hF₀ hcontr
    hball hnoninc with ⟨_, _, νStar, hStar_mem, hfix, hself, hconv, _⟩
  exact ⟨νStar, hStar_mem, hfix, hself, hconv⟩

/-- Ordered closed-ball fixed-point existence and uniqueness theorem for comparable-triple $m$-th
root contractions when every pair in `closedGBall G ν₀ γ` admits a common lower bound in
`closedGBall G ν₀ γ`. -/
theorem existsUnique_fixedPt_closedGBall_of_ordered_rootContraction {L : Type*} [PartialOrder L]
    {G : L → L → L → ℝ} (hG : IsMultiplicativeGMetric G) (hc : IsGComplete G)
    {F : L → L} {ν₀ : L} {m : ℕ} (hm : 0 < m) {η γ : ℝ}
    (hη₀ : 0 ≤ η) (hη₁ : η < 1) (hγ : 1 ≤ γ)
    (hmono : MonotoneOn F (closedGBall G ν₀ γ)) (hF₀ : F ν₀ ≤ ν₀)
    (hcontr : ∀ ν ∈ closedGBall G ν₀ γ, ∀ ϖ ∈ closedGBall G ν₀ γ,
      ∀ ϑ ∈ closedGBall G ν₀ γ, PairwiseComparableTriple ν ϖ ϑ →
      mthRoot m (G (F ν) (F ϖ) (F ϑ)) ≤ (mthRoot m (G ν ϖ ϑ)) ^ η)
    (hball : G ν₀ (F ν₀) (F ν₀) ≤ γ ^ (1 - η))
    (hnoninc : ∀ (xseq : ℕ → L) (s : L), (∀ n, xseq n ∈ closedGBall G ν₀ γ) →
      Antitone xseq → GConvergesTo G xseq s → ∀ n, s ≤ xseq n)
    (hlb : ∀ ν ∈ closedGBall G ν₀ γ, ∀ ϖ ∈ closedGBall G ν₀ γ,
      ∃ t ∈ closedGBall G ν₀ γ, t ≤ ν ∧ t ≤ ϖ) :
    ∃ νStar ∈ closedGBall G ν₀ γ,
      Function.IsFixedPt F νStar ∧ G νStar νStar νStar = 1 ∧
      (∀ ϖ ∈ closedGBall G ν₀ γ, Function.IsFixedPt F ϖ → ϖ = νStar) := by
  rcases ordered_picard_package_of_rootContraction hG hc hm hη₀ hη₁ hγ hmono hF₀ hcontr
    hball hnoninc with ⟨hmem_all, hrad_all, νStar, hStar_mem, hfix, hself, _, hStar_le⟩
  refine ⟨νStar, hStar_mem, hfix, hself, fun ϖ hϖ_mem hϖ_fix ↦ ?_⟩
  rcases hlb νStar hStar_mem ϖ hϖ_mem with ⟨t, ht_mem, ht_star, ht_ϖ⟩
  let ν : ℕ → L := fun j ↦ F^[j] ν₀
  have hν_succ : ∀ j, F (ν j) = ν (j + 1) := fun j ↦
    (Function.iterate_succ_apply' F j ν₀).symm
  have ht_succ : ∀ j, F (F^[j] t) = F^[j + 1] t := fun j ↦
    (Function.iterate_succ_apply' F j t).symm
  have hγ_pos : 0 < γ := zero_lt_one.trans_le hγ
  have ht_orb : ∀ q : ℕ, F^[q] t ∈ closedGBall G ν₀ γ ∧ F^[q] t ≤ ν q ∧
      G (ν q) (F^[q] t) (F^[q] t) ≤ (G ν₀ t t) ^ (η ^ q) := by
    intro q
    induction q with
    | zero =>
      refine ⟨ht_mem, ht_star.trans (hStar_le 0), ?_⟩
      change G ν₀ t t ≤ (G ν₀ t t) ^ (η ^ 0); rw [pow_zero, Real.rpow_one]
    | succ q ih =>
      rcases ih with ⟨hq_mem, hq_le, hq_dist⟩
      have hq1_le : F^[q + 1] t ≤ ν (q + 1) := by
        rw [← ht_succ q, ← hν_succ q]; exact hmono hq_mem (hmem_all q) hq_le
      have hroot := hcontr (ν q) (hmem_all q) (F^[q] t) hq_mem (F^[q] t) hq_mem
        (.pair_right_of_ge hq_le)
      rw [hν_succ q, ht_succ q] at hroot
      have hstep_t : G (ν (q + 1)) (F^[q + 1] t) (F^[q + 1] t) ≤
          (G (ν q) (F^[q] t) (F^[q] t)) ^ η :=
        (mthRoot_le_rpow_iff hm (hG.nonneg _ _ _) (hG.nonneg _ _ _)).mp hroot
      have hq1_dist : G (ν (q + 1)) (F^[q + 1] t) (F^[q + 1] t) ≤
          (G ν₀ t t) ^ (η ^ (q + 1)) :=
        rpow_step_pow_succ (hG.nonneg _ _ _) (hG.nonneg _ _ _) hη₀ hstep_t hq_dist
      have hq1_mem : F^[q + 1] t ∈ closedGBall G ν₀ γ := by
        rw [mem_closedMulGBall_iff]
        have ht_rad : (G ν₀ t t) ^ (η ^ (q + 1)) ≤ γ ^ (η ^ (q + 1)) :=
          Real.rpow_le_rpow (hG.nonneg _ _ _) (mem_closedMulGBall_iff.mp ht_mem)
            (pow_nonneg hη₀ (q + 1))
        calc
          G ν₀ (F^[q + 1] t) (F^[q + 1] t)
            ≤ G ν₀ (ν (q + 1)) (ν (q + 1)) * G (ν (q + 1)) (F^[q + 1] t) (F^[q + 1] t) :=
              hG.rect_ineq ν₀ (F^[q + 1] t) (F^[q + 1] t) (ν (q + 1))
          _ ≤ γ ^ (1 - η ^ (q + 1)) * γ ^ (η ^ (q + 1)) :=
              mul_le_mul (hrad_all (q + 1)) (hq1_dist.trans ht_rad) (hG.nonneg _ _ _)
                (Real.rpow_nonneg hγ_pos.le _)
          _ = γ ^ ((1 - η ^ (q + 1)) + η ^ (q + 1)) := (Real.rpow_add hγ_pos _ _).symm
          _ = γ := by rw [sub_add_cancel, Real.rpow_one]
      exact ⟨hq1_mem, hq1_le, hq1_dist⟩
  have hboth : ∀ j : ℕ, F^[j] t ≤ νStar ∧ F^[j] t ≤ ϖ ∧
      G νStar (F^[j] t) (F^[j] t) ≤ (G νStar t t) ^ (η ^ j) ∧
      G (F^[j] t) ϖ ϖ ≤ (G t ϖ ϖ) ^ (η ^ j) := by
    intro j
    induction j with
    | zero =>
      refine ⟨ht_star, ht_ϖ, ?_, ?_⟩
      · change G νStar t t ≤ (G νStar t t) ^ (η ^ 0); rw [pow_zero, Real.rpow_one]
      · change G t ϖ ϖ ≤ (G t ϖ ϖ) ^ (η ^ 0); rw [pow_zero, Real.rpow_one]
    | succ j ih =>
      rcases ih with ⟨hj_star, hj_ϖ, hdist_star, hdist_ϖ⟩
      have hj_mem : F^[j] t ∈ closedGBall G ν₀ γ := (ht_orb j).1
      have hj1_star : F^[j + 1] t ≤ νStar := by
        rw [← ht_succ j, ← hfix.eq]; exact hmono hj_mem hStar_mem hj_star
      have hj1_ϖ : F^[j + 1] t ≤ ϖ := by
        rw [← ht_succ j, ← hϖ_fix.eq]; exact hmono hj_mem hϖ_mem hj_ϖ
      have hroot_star :=
        hcontr νStar hStar_mem (F^[j] t) hj_mem (F^[j] t) hj_mem (.pair_right_of_ge hj_star)
      rw [hfix.eq, ht_succ j] at hroot_star
      have hstep_star := (mthRoot_le_rpow_iff hm (hG.nonneg _ _ _) (hG.nonneg _ _ _)).mp hroot_star
      have hroot_ϖ :=
        hcontr (F^[j] t) hj_mem ϖ hϖ_mem ϖ hϖ_mem (.pair_right_of_le hj_ϖ)
      rw [ht_succ j, hϖ_fix.eq] at hroot_ϖ
      have hstep_ϖ := (mthRoot_le_rpow_iff hm (hG.nonneg _ _ _) (hG.nonneg _ _ _)).mp hroot_ϖ
      exact ⟨hj1_star, hj1_ϖ,
        rpow_step_pow_succ (hG.nonneg _ _ _) (hG.nonneg _ _ _) hη₀ hstep_star hdist_star,
        rpow_step_pow_succ (hG.nonneg _ _ _) (hG.nonneg _ _ _) hη₀ hstep_ϖ hdist_ϖ⟩
  have hlim_prod :
      Tendsto (fun j ↦ (G νStar t t) ^ (η ^ j) * (G t ϖ ϖ) ^ (η ^ j)) atTop (𝓝 1) := by
    simpa using (tendsto_rpow_pow_one (hG.pos νStar t t) hη₀ hη₁).mul
      (tendsto_rpow_pow_one (hG.pos t ϖ ϖ) hη₀ hη₁)
  have hle_one : G νStar ϖ ϖ ≤ 1 := ge_of_tendsto' hlim_prod fun j ↦
    (hG.rect_ineq νStar ϖ ϖ (F^[j] t)).trans
      (mul_le_mul (hboth j).2.2.1 (hboth j).2.2.2 (hG.nonneg _ _ _)
        (Real.rpow_nonneg (hG.nonneg _ _ _) _))
  exact (hG.eq_one_iff.mp (le_antisymm hle_one (hG.one_le νStar ϖ ϖ))).1.symm

end RootContractions

/-! ### Power Contractions ($m = 1$) on Closed $G_{\mathcal{M}}$-Balls (Corollary 3.2) -/

section PowerContractionsGBall

/-- Unordered closed-ball power contraction ($m = 1$) fixed-point theorem on a complete
multiplicative $G_{\mathcal{M}}$-metric space. -/
theorem existsUnique_fixedPt_closedGBall_of_contraction {L : Type*}
    {G : L → L → L → ℝ} (hG : IsMultiplicativeGMetric G) (hc : IsGComplete G)
    {F : L → L} {ν₀ : L} {η γ : ℝ}
    (hη₀ : 0 ≤ η) (hη₁ : η < 1) (hγ : 1 ≤ γ)
    (hcontr : ∀ ν ∈ closedGBall G ν₀ γ, ∀ ϖ ∈ closedGBall G ν₀ γ,
      ∀ ϑ ∈ closedGBall G ν₀ γ, G (F ν) (F ϖ) (F ϑ) ≤ (G ν ϖ ϑ) ^ η)
    (hball : G ν₀ (F ν₀) (F ν₀) ≤ γ ^ (1 - η)) :
    ∃ νStar ∈ closedGBall G ν₀ γ,
      Function.IsFixedPt F νStar ∧ G νStar νStar νStar = 1 ∧
      (∀ ϖ ∈ closedGBall G ν₀ γ, Function.IsFixedPt F ϖ → ϖ = νStar) :=
  existsUnique_fixedPt_closedGBall_of_rootContraction hG hc Nat.one_pos hη₀ hη₁ hγ
    (fun ν hν ϖ hϖ ϑ hϑ ↦ by simpa only [mthRoot_first] using hcontr ν hν ϖ hϖ ϑ hϑ) hball

/-- Ordered closed-ball fixed-point existence theorem for comparable-triple power contractions
($m = 1$) on an ordered complete multiplicative $G_{\mathcal{M}}$-metric space. -/
theorem exists_fixedPt_closedGBall_of_ordered_contraction {L : Type*} [PartialOrder L]
    {G : L → L → L → ℝ} (hG : IsMultiplicativeGMetric G) (hc : IsGComplete G)
    {F : L → L} {ν₀ : L} {η γ : ℝ}
    (hη₀ : 0 ≤ η) (hη₁ : η < 1) (hγ : 1 ≤ γ)
    (hmono : MonotoneOn F (closedGBall G ν₀ γ)) (hF₀ : F ν₀ ≤ ν₀)
    (hcontr : ∀ ν ∈ closedGBall G ν₀ γ, ∀ ϖ ∈ closedGBall G ν₀ γ,
      ∀ ϑ ∈ closedGBall G ν₀ γ, PairwiseComparableTriple ν ϖ ϑ →
      G (F ν) (F ϖ) (F ϑ) ≤ (G ν ϖ ϑ) ^ η)
    (hball : G ν₀ (F ν₀) (F ν₀) ≤ γ ^ (1 - η))
    (hnoninc : ∀ (xseq : ℕ → L) (s : L), (∀ n, xseq n ∈ closedGBall G ν₀ γ) →
      Antitone xseq → GConvergesTo G xseq s → ∀ n, s ≤ xseq n) :
    ∃ νStar ∈ closedGBall G ν₀ γ,
      Function.IsFixedPt F νStar ∧ G νStar νStar νStar = 1 ∧
      GConvergesTo G (fun j ↦ F^[j] ν₀) νStar :=
  exists_fixedPt_closedGBall_of_ordered_rootContraction hG hc Nat.one_pos hη₀ hη₁ hγ
    hmono hF₀
    (fun ν hν ϖ hϖ ϑ hϑ hcomp ↦ by
      simpa only [mthRoot_first] using hcontr ν hν ϖ hϖ ϑ hϑ hcomp)
    hball hnoninc

/-- Ordered closed-ball fixed-point existence and uniqueness theorem for comparable-triple power
contractions ($m = 1$) on an ordered complete multiplicative $G_{\mathcal{M}}$-metric space. -/
theorem existsUnique_fixedPt_closedGBall_of_ordered_contraction {L : Type*} [PartialOrder L]
    {G : L → L → L → ℝ} (hG : IsMultiplicativeGMetric G) (hc : IsGComplete G)
    {F : L → L} {ν₀ : L} {η γ : ℝ}
    (hη₀ : 0 ≤ η) (hη₁ : η < 1) (hγ : 1 ≤ γ)
    (hmono : MonotoneOn F (closedGBall G ν₀ γ)) (hF₀ : F ν₀ ≤ ν₀)
    (hcontr : ∀ ν ∈ closedGBall G ν₀ γ, ∀ ϖ ∈ closedGBall G ν₀ γ,
      ∀ ϑ ∈ closedGBall G ν₀ γ, PairwiseComparableTriple ν ϖ ϑ →
      G (F ν) (F ϖ) (F ϑ) ≤ (G ν ϖ ϑ) ^ η)
    (hball : G ν₀ (F ν₀) (F ν₀) ≤ γ ^ (1 - η))
    (hnoninc : ∀ (xseq : ℕ → L) (s : L), (∀ n, xseq n ∈ closedGBall G ν₀ γ) →
      Antitone xseq → GConvergesTo G xseq s → ∀ n, s ≤ xseq n)
    (hlb : ∀ ν ∈ closedGBall G ν₀ γ, ∀ ϖ ∈ closedGBall G ν₀ γ,
      ∃ t ∈ closedGBall G ν₀ γ, t ≤ ν ∧ t ≤ ϖ) :
    ∃ νStar ∈ closedGBall G ν₀ γ,
      Function.IsFixedPt F νStar ∧ G νStar νStar νStar = 1 ∧
      (∀ ϖ ∈ closedGBall G ν₀ γ, Function.IsFixedPt F ϖ → ϖ = νStar) :=
  existsUnique_fixedPt_closedGBall_of_ordered_rootContraction hG hc Nat.one_pos hη₀ hη₁ hγ
    hmono hF₀
    (fun ν hν ϖ hϖ ϑ hϑ hcomp ↦ by
      simpa only [mthRoot_first] using hcontr ν hν ϖ hϖ ϑ hϑ hcomp)
    hball hnoninc hlb

end PowerContractionsGBall

/-! ### Closed-Ball Contractions on Multiplicative Metric Spaces (Corollaries 3.4, 3.5) -/

section MultiplicativeMetricContractions

private lemma maxMulGMetric_root_le_of_pairs {L : Type*} {d : L → L → ℝ}
    (hd : IsMultiplicativeMetric d) {F : L → L} {m : ℕ} {η : ℝ} (hη₀ : 0 ≤ η)
    {ν ϖ ϑ : L}
    (h12 : mthRoot m (d (F ν) (F ϖ)) ≤ (mthRoot m (d ν ϖ)) ^ η)
    (h23 : mthRoot m (d (F ϖ) (F ϑ)) ≤ (mthRoot m (d ϖ ϑ)) ^ η)
    (h31 : mthRoot m (d (F ϑ) (F ν)) ≤ (mthRoot m (d ϑ ν)) ^ η) :
    mthRoot m (maxMulGMetric d (F ν) (F ϖ) (F ϑ)) ≤
      (mthRoot m (maxMulGMetric d ν ϖ ϑ)) ^ η := by
  let B : ℝ := (mthRoot m (maxMulGMetric d ν ϖ ϑ)) ^ η
  have hbound : ∀ {x y : L}, mthRoot m (d (F x) (F y)) ≤ (mthRoot m (d x y)) ^ η →
      d x y ≤ maxMulGMetric d ν ϖ ϑ → mthRoot m (d (F x) (F y)) ≤ B := fun {x y} hxy hle ↦ by
    refine hxy.trans (Real.rpow_le_rpow (mthRoot_nonneg (hd.nonneg x y)) ?_ hη₀)
    rw [mthRoot_apply, mthRoot_apply]
    exact Real.rpow_le_rpow (hd.nonneg x y) hle (by positivity)
  have hb12 := hbound h12
    (by simp only [maxMulGMetric,
      GMetric.maxMulGMetric_apply]; exact (le_max_left _ _).trans (le_max_left _ _))
  have hb23 := hbound h23
    (by simp only [maxMulGMetric,
      GMetric.maxMulGMetric_apply]; exact (le_max_right _ _).trans (le_max_left _ _))
  have hb31 := hbound h31 (by simp only [maxMulGMetric,
    GMetric.maxMulGMetric_apply]; exact le_max_right _ _)
  conv_lhs => simp only [maxMulGMetric, GMetric.maxMulGMetric_apply]
  rcases max_choice (max (d (F ν) (F ϖ)) (d (F ϖ) (F ϑ))) (d (F ϑ) (F ν)) with htop | htop
  · rw [htop]
    rcases max_choice (d (F ν) (F ϖ)) (d (F ϖ) (F ϑ)) with hmid | hmid <;> rw [hmid]
    · exact hb12
    · exact hb23
  · rw [htop]; exact hb31

/-- Unordered closed-ball $m$-th root contraction fixed-point theorem on a complete multiplicative
metric space $(L, d)$. -/
theorem existsUnique_fixedPt_closedMulBall_of_rootContraction {L : Type*}
    {d : L → L → ℝ} (hd : IsMultiplicativeMetric d) (hc : IsMulComplete d)
    {F : L → L} {ν₀ : L} {m : ℕ} (hm : 0 < m) {η γ : ℝ}
    (hη₀ : 0 ≤ η) (hη₁ : η < 1) (hγ : 1 ≤ γ)
    (hcontr : ∀ ν ∈ closedMulBall d ν₀ γ, ∀ ϖ ∈ closedMulBall d ν₀ γ,
      mthRoot m (d (F ν) (F ϖ)) ≤ (mthRoot m (d ν ϖ)) ^ η)
    (hball : d ν₀ (F ν₀) ≤ γ ^ (1 - η)) :
    ∃ νStar ∈ closedMulBall d ν₀ γ,
      Function.IsFixedPt F νStar ∧ d νStar νStar = 1 ∧
      (∀ ϖ ∈ closedMulBall d ν₀ γ, Function.IsFixedPt F ϖ → ϖ = νStar) := by
  have h := existsUnique_fixedPt_closedGBall_of_rootContraction
    (GMetric.isMultiplicativeGMetric_maxMulGMetric hd)
    (GMetric.isMulGComplete_maxMulGMetric hd hc)
    (F := F) (ν₀ := ν₀) hm hη₀ hη₁ hγ
  simp only [GMetric.closedMulGBall_maxMulGMetric hd, GMetric.maxMulGMetric_pair_right hd] at h
  rcases h (fun ν hν ϖ hϖ ϑ hϑ ↦ maxMulGMetric_root_le_of_pairs hd hη₀
    (hcontr ν hν ϖ hϖ) (hcontr ϖ hϖ ϑ hϑ) (hcontr ϑ hϑ ν hν)) hball with
    ⟨νStar, hStar_mem, hfix, _, huniq⟩
  exact ⟨νStar, hStar_mem, hfix, hd.self νStar, huniq⟩

/-- Ordered closed-ball fixed-point existence theorem for comparable-pair $m$-th root contractions
on an ordered complete multiplicative metric space $(L, \le, d)$. -/
theorem exists_fixedPt_closedMulBall_of_ordered_rootContraction {L : Type*} [PartialOrder L]
    {d : L → L → ℝ} (hd : IsMultiplicativeMetric d) (hc : IsMulComplete d)
    {F : L → L} {ν₀ : L} {m : ℕ} (hm : 0 < m) {η γ : ℝ}
    (hη₀ : 0 ≤ η) (hη₁ : η < 1) (hγ : 1 ≤ γ)
    (hmono : MonotoneOn F (closedMulBall d ν₀ γ)) (hF₀ : F ν₀ ≤ ν₀)
    (hcontr : ∀ ν ∈ closedMulBall d ν₀ γ, ∀ ϖ ∈ closedMulBall d ν₀ γ,
      AreComparable ν ϖ → mthRoot m (d (F ν) (F ϖ)) ≤ (mthRoot m (d ν ϖ)) ^ η)
    (hball : d ν₀ (F ν₀) ≤ γ ^ (1 - η))
    (hnoninc : ∀ (xseq : ℕ → L) (s : L), (∀ n, xseq n ∈ closedMulBall d ν₀ γ) →
      Antitone xseq → MulConvergesTo d xseq s → ∀ n, s ≤ xseq n) :
    ∃ νStar ∈ closedMulBall d ν₀ γ,
      Function.IsFixedPt F νStar ∧ d νStar νStar = 1 ∧
      MulConvergesTo d (fun j ↦ F^[j] ν₀) νStar := by
  have h := exists_fixedPt_closedGBall_of_ordered_rootContraction
    (GMetric.isMultiplicativeGMetric_maxMulGMetric hd)
    (GMetric.isMulGComplete_maxMulGMetric hd hc)
    (F := F) (ν₀ := ν₀) hm hη₀ hη₁ hγ
  simp only [GMetric.closedMulGBall_maxMulGMetric hd, GMetric.maxMulGMetric_pair_right hd,
    GMetric.mulGConvergesTo_maxMulGMetric_iff hd] at h
  rcases h hmono hF₀ (fun ν hν ϖ hϖ ϑ hϑ hcomp ↦ by
      rcases pairwiseComparableTriple_iff.mp hcomp with ⟨hc12, hc23, hc13⟩
      exact maxMulGMetric_root_le_of_pairs hd hη₀
        (hcontr ν hν ϖ hϖ hc12) (hcontr ϖ hϖ ϑ hϑ hc23) (hcontr ϑ hϑ ν hν hc13.symm))
    hball hnoninc with ⟨νStar, hStar_mem, hfix, _, hconv⟩
  exact ⟨νStar, hStar_mem, hfix, hd.self νStar, hconv⟩

/-- Ordered closed-ball fixed-point existence and uniqueness theorem for comparable-pair $m$-th
root contractions on an ordered complete multiplicative metric space $(L, \le, d)$. -/
theorem existsUnique_fixedPt_closedMulBall_of_ordered_rootContraction {L : Type*} [PartialOrder L]
    {d : L → L → ℝ} (hd : IsMultiplicativeMetric d) (hc : IsMulComplete d)
    {F : L → L} {ν₀ : L} {m : ℕ} (hm : 0 < m) {η γ : ℝ}
    (hη₀ : 0 ≤ η) (hη₁ : η < 1) (hγ : 1 ≤ γ)
    (hmono : MonotoneOn F (closedMulBall d ν₀ γ)) (hF₀ : F ν₀ ≤ ν₀)
    (hcontr : ∀ ν ∈ closedMulBall d ν₀ γ, ∀ ϖ ∈ closedMulBall d ν₀ γ,
      AreComparable ν ϖ → mthRoot m (d (F ν) (F ϖ)) ≤ (mthRoot m (d ν ϖ)) ^ η)
    (hball : d ν₀ (F ν₀) ≤ γ ^ (1 - η))
    (hnoninc : ∀ (xseq : ℕ → L) (s : L), (∀ n, xseq n ∈ closedMulBall d ν₀ γ) →
      Antitone xseq → MulConvergesTo d xseq s → ∀ n, s ≤ xseq n)
    (hlb : ∀ ν ∈ closedMulBall d ν₀ γ, ∀ ϖ ∈ closedMulBall d ν₀ γ,
      ∃ t ∈ closedMulBall d ν₀ γ, t ≤ ν ∧ t ≤ ϖ) :
    ∃ νStar ∈ closedMulBall d ν₀ γ,
      Function.IsFixedPt F νStar ∧ d νStar νStar = 1 ∧
      (∀ ϖ ∈ closedMulBall d ν₀ γ, Function.IsFixedPt F ϖ → ϖ = νStar) := by
  have h := existsUnique_fixedPt_closedGBall_of_ordered_rootContraction
    (GMetric.isMultiplicativeGMetric_maxMulGMetric hd)
    (GMetric.isMulGComplete_maxMulGMetric hd hc)
    (F := F) (ν₀ := ν₀) hm hη₀ hη₁ hγ
  simp only [GMetric.closedMulGBall_maxMulGMetric hd, GMetric.maxMulGMetric_pair_right hd,
    GMetric.mulGConvergesTo_maxMulGMetric_iff hd] at h
  rcases h hmono hF₀ (fun ν hν ϖ hϖ ϑ hϑ hcomp ↦ by
      rcases pairwiseComparableTriple_iff.mp hcomp with ⟨hc12, hc23, hc13⟩
      exact maxMulGMetric_root_le_of_pairs hd hη₀
        (hcontr ν hν ϖ hϖ hc12) (hcontr ϖ hϖ ϑ hϑ hc23) (hcontr ϑ hϑ ν hν hc13.symm))
    hball hnoninc hlb with ⟨νStar, hStar_mem, hfix, _, huniq⟩
  exact ⟨νStar, hStar_mem, hfix, hd.self νStar, huniq⟩

/-- Unordered closed-ball power contraction ($m = 1$) fixed-point theorem on a complete
multiplicative metric space $(L, d)$. -/
theorem existsUnique_fixedPt_closedMulBall_of_contraction {L : Type*}
    {d : L → L → ℝ} (hd : IsMultiplicativeMetric d) (hc : IsMulComplete d)
    {F : L → L} {ν₀ : L} {η γ : ℝ}
    (hη₀ : 0 ≤ η) (hη₁ : η < 1) (hγ : 1 ≤ γ)
    (hcontr : ∀ ν ∈ closedMulBall d ν₀ γ, ∀ ϖ ∈ closedMulBall d ν₀ γ,
      d (F ν) (F ϖ) ≤ (d ν ϖ) ^ η)
    (hball : d ν₀ (F ν₀) ≤ γ ^ (1 - η)) :
    ∃ νStar ∈ closedMulBall d ν₀ γ,
      Function.IsFixedPt F νStar ∧ d νStar νStar = 1 ∧
      (∀ ϖ ∈ closedMulBall d ν₀ γ, Function.IsFixedPt F ϖ → ϖ = νStar) :=
  existsUnique_fixedPt_closedMulBall_of_rootContraction hd hc Nat.one_pos hη₀ hη₁ hγ
    (fun ν hν ϖ hϖ ↦ by simpa only [mthRoot_first] using hcontr ν hν ϖ hϖ) hball

/-- Ordered closed-ball fixed-point existence theorem for comparable-pair power contractions
($m = 1$) on an ordered complete multiplicative metric space $(L, \le, d)$. -/
theorem exists_fixedPt_closedMulBall_of_ordered_contraction {L : Type*} [PartialOrder L]
    {d : L → L → ℝ} (hd : IsMultiplicativeMetric d) (hc : IsMulComplete d)
    {F : L → L} {ν₀ : L} {η γ : ℝ}
    (hη₀ : 0 ≤ η) (hη₁ : η < 1) (hγ : 1 ≤ γ)
    (hmono : MonotoneOn F (closedMulBall d ν₀ γ)) (hF₀ : F ν₀ ≤ ν₀)
    (hcontr : ∀ ν ∈ closedMulBall d ν₀ γ, ∀ ϖ ∈ closedMulBall d ν₀ γ,
      AreComparable ν ϖ → d (F ν) (F ϖ) ≤ (d ν ϖ) ^ η)
    (hball : d ν₀ (F ν₀) ≤ γ ^ (1 - η))
    (hnoninc : ∀ (xseq : ℕ → L) (s : L), (∀ n, xseq n ∈ closedMulBall d ν₀ γ) →
      Antitone xseq → MulConvergesTo d xseq s → ∀ n, s ≤ xseq n) :
    ∃ νStar ∈ closedMulBall d ν₀ γ,
      Function.IsFixedPt F νStar ∧ d νStar νStar = 1 ∧
      MulConvergesTo d (fun j ↦ F^[j] ν₀) νStar :=
  exists_fixedPt_closedMulBall_of_ordered_rootContraction hd hc Nat.one_pos hη₀ hη₁ hγ
    hmono hF₀
    (fun ν hν ϖ hϖ hcomp ↦ by simpa only [mthRoot_first] using hcontr ν hν ϖ hϖ hcomp)
    hball hnoninc

/-- Ordered closed-ball fixed-point existence and uniqueness theorem for comparable-pair power
contractions ($m = 1$) on an ordered complete multiplicative metric space $(L, \le, d)$. -/
theorem existsUnique_fixedPt_closedMulBall_of_ordered_contraction {L : Type*} [PartialOrder L]
    {d : L → L → ℝ} (hd : IsMultiplicativeMetric d) (hc : IsMulComplete d)
    {F : L → L} {ν₀ : L} {η γ : ℝ}
    (hη₀ : 0 ≤ η) (hη₁ : η < 1) (hγ : 1 ≤ γ)
    (hmono : MonotoneOn F (closedMulBall d ν₀ γ)) (hF₀ : F ν₀ ≤ ν₀)
    (hcontr : ∀ ν ∈ closedMulBall d ν₀ γ, ∀ ϖ ∈ closedMulBall d ν₀ γ,
      AreComparable ν ϖ → d (F ν) (F ϖ) ≤ (d ν ϖ) ^ η)
    (hball : d ν₀ (F ν₀) ≤ γ ^ (1 - η))
    (hnoninc : ∀ (xseq : ℕ → L) (s : L), (∀ n, xseq n ∈ closedMulBall d ν₀ γ) →
      Antitone xseq → MulConvergesTo d xseq s → ∀ n, s ≤ xseq n)
    (hlb : ∀ ν ∈ closedMulBall d ν₀ γ, ∀ ϖ ∈ closedMulBall d ν₀ γ,
      ∃ t ∈ closedMulBall d ν₀ γ, t ≤ ν ∧ t ≤ ϖ) :
    ∃ νStar ∈ closedMulBall d ν₀ γ,
      Function.IsFixedPt F νStar ∧ d νStar νStar = 1 ∧
      (∀ ϖ ∈ closedMulBall d ν₀ γ, Function.IsFixedPt F ϖ → ϖ = νStar) :=
  existsUnique_fixedPt_closedMulBall_of_ordered_rootContraction hd hc Nat.one_pos hη₀ hη₁ hγ
    hmono hF₀
    (fun ν hν ϖ hϖ hcomp ↦ by simpa only [mthRoot_first] using hcontr ν hν ϖ hϖ hcomp)
    hball hnoninc hlb

end MultiplicativeMetricContractions

end Papers.arxiv_2206_06345
