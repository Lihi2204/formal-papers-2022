module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Lämmel, Vladimir Shikhman,
   "Global aspects of the continuous reformulation for cardinality-constrained optimization
   problems", arXiv:2212.13422, https://arxiv.org/abs/2212.13422. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13422.Regularized

import Mathlib.Data.Nat.Choose.Basic

/-!
# Stationarity and Index Correspondence between CCOP and $\mathcal{R}(c,\varepsilon)$

Formalization of the unified Lemma 1, Theorem 2 (stationarity and index correspondence from CCOP
to $\mathcal{R}(c, \varepsilon)$, including the exact binomial count
$\binom{n - \|\bar x\|_0 - 1}{n - s - 1}$ and condition NDT5), and Theorem 3 (reverse
stationarity and index correspondence from $\mathcal{R}(c, \varepsilon)$ to CCOP under NDT5) from
Section 3 of Lämmel and Shikhman ("Global aspects of the continuous reformulation for
cardinality-constrained optimization problems", arXiv:2212.13422), all proved in Lean with standard
axioms.

## Main declarations

- **Lemma 1 unified characterization**: `CCOP.IsMStationary.isFeasible`,
  `CCOP.IsTStationaryAt.lemma1_auxiliary_y_variables`,
  `CCOP.IsTStationaryAt.a01_sdiff_upperSet_eq_singleton`.
- **Regularized lift construction and Theorem 2**: `argmaxCoord`, `regLiftY`,
  `regLiftMultipliers`, `CCOP.IsMStationaryAt.isTStationaryAt_regLift`,
  `CCOP.IsMStationary.card_tStationary_lifts_ge`,
  `CCOP.IsNondegenerateMStat.existsUnique_powersetCard_of_isTStationary`,
  `CCOP.IsNondegenerateMStat.isNondegenerateTStat_and_tIndex_eq`,
  `CCOP.IsNondegenerateMStat.ncard_tStationary_lifts`,
  `CCOP.IsNondegenerateMStat.ncard_nondegenerateTStat_lifts`.
- **Theorem 3 (reverse correspondence)**: `CCOP.IsTStationary.isMStationary_toCCOP`,
  `CCOP.IsNondegenerateTStat.isNondegenerateMStat_and_mIndex_eq`.

## Source correspondence

- Section 3 (Lemma 1, ): `CCOP.IsTStationaryAt.lemma1_auxiliary_y_variables`.
- Section 3 (Theorem 2, ): `argmaxCoord`, `regLiftY`, `regLiftMultipliers`,
  `CCOP.IsMStationaryAt.isTStationaryAt_regLift`, `CCOP.IsMStationary.card_tStationary_lifts_ge`,
  `CCOP.IsNondegenerateMStat.existsUnique_powersetCard_of_isTStationary`,
  `CCOP.IsNondegenerateMStat.isNondegenerateTStat_and_tIndex_eq`,
  `CCOP.IsNondegenerateMStat.ncard_tStationary_lifts`,
  `CCOP.IsNondegenerateMStat.ncard_nondegenerateTStat_lifts`.
- Section 3 (Theorem 3, ): `CCOP.IsTStationary.isMStationary_toCCOP`,
  `CCOP.IsNondegenerateTStat.isNondegenerateMStat_and_mIndex_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Matrix
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

namespace Papers.arxiv_2212_13422

/-! ### 1. Unified Lemma 1: Auxiliary $y$-Variables at T-Stationary Points -/

namespace CCOP
section LemmaOneUnified
variable {n : ℕ} {P Q : Type*} [Fintype P] [Fintype Q]

/-- Feasibility of any M-stationary point. -/
theorem IsMStationary.isFeasible {C : CCOP n P Q} {x : EuclideanSpace ℝ (Fin n)}
    (h : C.IsMStationary x) : C.IsFeasible x :=
  let ⟨_, hm⟩ := h; hm.isFeasible

/-- **Lemma 1 (unified structure of auxiliary $y$-variables)**: under Assumption 1 with
$\varepsilon > 0$ and $s < n$, any T-stationary point $(\bar x, \bar y)$ satisfies
$\sum_{i=1}^n \bar y_i = n - s$, $|a_{01}(\bar x, \bar y)| = n - s$,
$|\mathcal{E}(\bar y)| = n - s - 1$, a unique $i^* \in a_{01}(\bar x, \bar y) \setminus
\mathcal{E}(\bar y)$ with $\bar y_{i^*} = 1 - (n - s - 1)\varepsilon$, and $s$ zero coordinates. -/
theorem IsTStationaryAt.lemma1_auxiliary_y_variables {C : CCOP n P Q}
    {c : EuclideanSpace ℝ (Fin n)} {eps : ℝ} {xBar yBar : EuclideanSpace ℝ (Fin n)}
    {rm : RegMultipliers n P Q} (hs : C.s < n) (heps0 : 0 < eps) (ha : C.IsAssump1 c eps)
    (hm : C.IsTStationaryAt c eps xBar yBar rm) :
    (∑ i : Fin n, yBar i = (n : ℝ) - (C.s : ℝ)) ∧
      (a01 xBar yBar).card = n - C.s ∧
      (upperSet eps yBar).card = n - C.s - 1 ∧
      (∃! iStar : Fin n, iStar ∈ a01 xBar yBar ∧ iStar ∉ upperSet eps yBar ∧
        yBar iStar = 1 - ((n - C.s - 1 : ℕ) : ℝ) * eps) ∧
      (Finset.univ.filter fun i : Fin n ↦ yBar i = 0).card = C.s := by
  classical
  have hsum := hm.sum_y_eq_of_isAssump1 hs heps0.le ha
  have ha01 := hm.card_a01_eq_of_isAssump1 hs heps0 ha
  obtain ⟨hE, huniq⟩ := hm.card_upperSet_and_unique_middle_of_isAssump1 hs heps0 ha
  have hzero_eq : (Finset.univ.filter fun i : Fin n ↦ yBar i = 0) = (a01 xBar yBar)ᶜ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, mem_a01_iff]
    refine ⟨fun hy h ↦ absurd (hy ▸ h.2) (lt_irrefl 0), fun hnot ↦ ?_⟩
    rcases (hm.isRegFeasible.y_nonneg i).lt_or_eq with hpos | heq
    · exact absurd ⟨hm.isRegFeasible.x_eq_zero_of_y_pos hpos, hpos⟩ hnot
    · exact heq.symm
  have hzero_card : (Finset.univ.filter fun i : Fin n ↦ yBar i = 0).card = C.s := by
    rw [hzero_eq, Finset.card_compl, Fintype.card_fin, ha01]; omega
  exact ⟨hsum, ha01, hE, huniq, hzero_card⟩

/-- Under Assumption 1 with $\varepsilon > 0$ and $s < n$, $a_{01}(\bar x, \bar y) \setminus
\mathcal{E}(\bar y)$ is a singleton at any T-stationary point. -/
theorem IsTStationaryAt.a01_sdiff_upperSet_eq_singleton {C : CCOP n P Q}
    {c : EuclideanSpace ℝ (Fin n)} {eps : ℝ} {xBar yBar : EuclideanSpace ℝ (Fin n)}
    {rm : RegMultipliers n P Q} (hs : C.s < n) (heps0 : 0 < eps) (ha : C.IsAssump1 c eps)
    (hm : C.IsTStationaryAt c eps xBar yBar rm) :
    ∃ iStar : Fin n, a01 xBar yBar \ upperSet eps yBar = {iStar} := by
  obtain ⟨_, ha01, hE, _, _⟩ := hm.lemma1_auxiliary_y_variables hs heps0 ha
  have hsub := hm.isRegFeasible.upperSet_subset_a01 (by linarith)
  have hsplit := Finset.card_sdiff_add_card_eq_card hsub
  exact Finset.card_eq_one.1 (by omega)

end LemmaOneUnified
end CCOP

/-! ### 2. Lift Construction and Theorem 2 (CCOP to $\mathcal{R}(c, \varepsilon)$) -/

section LiftConstruction

/-- Select an index in a nonempty finite subset `S ⊆ Fin n` maximizing `c i`. -/
noncomputable def argmaxCoord {n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (S : Finset (Fin n)) (hS : S.Nonempty) : Fin n :=
  Classical.choose (Finset.exists_max_image S (fun i ↦ c i) hS)

theorem argmaxCoord_mem {n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (S : Finset (Fin n)) (hS : S.Nonempty) : argmaxCoord c S hS ∈ S :=
  (Classical.choose_spec (Finset.exists_max_image S (fun i ↦ c i) hS)).1

theorem le_argmaxCoord {n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (S : Finset (Fin n)) (hS : S.Nonempty) {i : Fin n} (hi : i ∈ S) :
    c i ≤ c (argmaxCoord c S hS) :=
  (Classical.choose_spec (Finset.exists_max_image S (fun i ↦ c i) hS)).2 i hi

theorem lt_argmaxCoord_of_ne {n : ℕ} {c : EuclideanSpace ℝ (Fin n)}
    (hc : Function.Injective (fun i ↦ c i)) (S : Finset (Fin n)) (hS : S.Nonempty)
    {i : Fin n} (hi : i ∈ S) (hne : i ≠ argmaxCoord c S hS) :
    c i < c (argmaxCoord c S hS) :=
  lt_of_le_of_ne (le_argmaxCoord c S hS hi) fun h ↦ hne (hc h)

theorem argmaxCoord_eq_of_forall_le {n : ℕ} {c : EuclideanSpace ℝ (Fin n)}
    (hc : Function.Injective (fun i ↦ c i)) (S : Finset (Fin n)) (hS : S.Nonempty)
    {i : Fin n} (hi : i ∈ S) (hle : ∀ j ∈ S, c j ≤ c i) : argmaxCoord c S hS = i :=
  hc (le_antisymm (hle _ (argmaxCoord_mem c S hS)) (le_argmaxCoord c S hS hi))

/-- Auxiliary vector $\bar y$ lifted from $(\bar i, \bar{\mathcal{E}})$:
$\bar y_i = 1 + \varepsilon$ for $i \in \bar{\mathcal{E}}$,
$\bar y_{\bar i} = 1 - (n - s - 1)\varepsilon$, and $0$ elsewhere. -/
noncomputable def regLiftY {n : ℕ} (s : ℕ) (eps : ℝ) (iBar : Fin n)
    (EBar : Finset (Fin n)) : EuclideanSpace ℝ (Fin n) := by
  classical
  exact WithLp.toLp 2 (fun i : Fin n ↦
    if i ∈ EBar then 1 + eps else if i = iBar then 1 - ((n - s - 1 : ℕ) : ℝ) * eps else 0)

@[simp] theorem regLiftY_apply_of_mem {n : ℕ} (s : ℕ) (eps : ℝ) (iBar : Fin n)
    {EBar : Finset (Fin n)} {i : Fin n} (hi : i ∈ EBar) :
    regLiftY s eps iBar EBar i = 1 + eps := by classical simp [regLiftY, hi]

@[simp] theorem regLiftY_apply_self {n : ℕ} (s : ℕ) (eps : ℝ) {iBar : Fin n}
    {EBar : Finset (Fin n)} (hnot : iBar ∉ EBar) :
    regLiftY s eps iBar EBar iBar = 1 - ((n - s - 1 : ℕ) : ℝ) * eps := by
  classical simp [regLiftY, hnot]

@[simp] theorem regLiftY_apply_of_not_mem {n : ℕ} (s : ℕ) (eps : ℝ) {iBar : Fin n}
    {EBar : Finset (Fin n)} {i : Fin n} (hnotE : i ∉ EBar) (hne : i ≠ iBar) :
    regLiftY s eps iBar EBar i = 0 := by classical simp [regLiftY, hnotE, hne]

/-- The active upper-bound set $\mathcal{E}(\bar y)$ of `regLiftY s eps iBar EBar` coincides with
`EBar` whenever $\varepsilon > 0$ and $\bar i \notin \bar{\mathcal{E}}$. -/
theorem upperSet_regLiftY_eq {n : ℕ} (s : ℕ) {eps : ℝ} (heps0 : 0 < eps)
    {iBar : Fin n} {EBar : Finset (Fin n)} (hnot : iBar ∉ EBar) :
    upperSet eps (regLiftY s eps iBar EBar) = EBar := by
  ext i; rw [mem_upperSet_iff]
  by_cases hiE : i ∈ EBar
  · simp [hiE]
  · simp only [hiE, iff_false]
    by_cases hi : i = iBar
    · subst hi; rw [regLiftY_apply_self s eps hnot]
      have : (0 : ℝ) ≤ ((n - s - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    · rw [regLiftY_apply_of_not_mem s eps hiE hi]; linarith

/-- `regLiftY s eps iBar` is injective on `(S \ {iBar}).powersetCard k` when $\varepsilon > 0$. -/
theorem regLiftY_injective_on_powersetCard {n : ℕ} (s : ℕ) {eps : ℝ} (heps0 : 0 < eps)
    (iBar : Fin n) (S : Finset (Fin n)) (k : ℕ) :
    Set.InjOn (regLiftY s eps iBar) ((S \ {iBar}).powersetCard k) := by
  intro E₁ hE₁ E₂ hE₂ heq
  rw [Finset.mem_coe, Finset.mem_powersetCard] at hE₁ hE₂
  have hnot₁ : iBar ∉ E₁ := fun h ↦ (Finset.mem_sdiff.1 (hE₁.1 h)).2 (Finset.mem_singleton_self _)
  have hnot₂ : iBar ∉ E₂ := fun h ↦ (Finset.mem_sdiff.1 (hE₂.1 h)).2 (Finset.mem_singleton_self _)
  rw [← upperSet_regLiftY_eq s heps0 hnot₁, heq, upperSet_regLiftY_eq s heps0 hnot₂]

/-- Lift CCOP multipliers $(\bar\lambda, \bar\mu, \bar\gamma)$ to `RegMultipliers` at
$(\bar x, \bar y(\bar i, \bar{\mathcal{E}}))$. -/
noncomputable def regLiftMultipliers {n : ℕ} {P Q : Type*} (m : CCOPMultipliers n P Q)
    (c : EuclideanSpace ℝ (Fin n)) (iBar : Fin n) (EBar : Finset (Fin n))
    (xBar : EuclideanSpace ℝ (Fin n)) : RegMultipliers n P Q where
  lam := m.lam
  mu1 := m.mu
  mu2 := by classical exact fun i ↦ if i ∈ EBar then c iBar - c i else 0
  mu3 := c iBar
  sigma1 := by classical exact fun i ↦ if i ∈ insert iBar EBar then m.gamma i else 0
  sigma2 := by classical exact fun i ↦ if i ∉ vanishingSet xBar then c i - c iBar else 0
  rho1 := by
    classical exact fun i ↦ if i ∈ vanishingSet xBar \ insert iBar EBar then m.gamma i else 0
  rho2 := by
    classical exact fun i ↦ if i ∈ vanishingSet xBar \ insert iBar EBar then c i - c iBar else 0

@[simp] theorem regLiftMultipliers_lam {n : ℕ} {P Q : Type*} (m : CCOPMultipliers n P Q)
    (c : EuclideanSpace ℝ (Fin n)) (iBar : Fin n) (EBar : Finset (Fin n))
    (xBar : EuclideanSpace ℝ (Fin n)) :
    (regLiftMultipliers m c iBar EBar xBar).lam = m.lam := rfl

@[simp] theorem regLiftMultipliers_mu1 {n : ℕ} {P Q : Type*} (m : CCOPMultipliers n P Q)
    (c : EuclideanSpace ℝ (Fin n)) (iBar : Fin n) (EBar : Finset (Fin n))
    (xBar : EuclideanSpace ℝ (Fin n)) :
    (regLiftMultipliers m c iBar EBar xBar).mu1 = m.mu := rfl

@[simp] theorem regLiftMultipliers_mu3 {n : ℕ} {P Q : Type*} (m : CCOPMultipliers n P Q)
    (c : EuclideanSpace ℝ (Fin n)) (iBar : Fin n) (EBar : Finset (Fin n))
    (xBar : EuclideanSpace ℝ (Fin n)) :
    (regLiftMultipliers m c iBar EBar xBar).mu3 = c iBar := rfl

private lemma regLiftY_feas_and_sets {n : ℕ} {P Q : Type*} (C : CCOP n P Q) {eps : ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)} (hs : C.s < n) (heps0 : 0 < eps)
    (heps : eps ≤ 1 / ((n : ℝ) - (C.s : ℝ))) (hx : C.IsFeasible xBar)
    {iBar : Fin n} (hiBar : iBar ∈ vanishingSet xBar)
    {EBar : Finset (Fin n)}
    (hEBar : EBar ∈ (vanishingSet xBar \ {iBar}).powersetCard (n - C.s - 1)) :
    let yBar := regLiftY C.s eps iBar EBar
    C.IsRegFeasible eps xBar yBar ∧ ∑ i : Fin n, yBar i = (n : ℝ) - (C.s : ℝ) ∧
      upperSet eps yBar = EBar ∧ a01 xBar yBar = insert iBar EBar ∧
      a00 xBar yBar = vanishingSet xBar \ insert iBar EBar ∧
      a01 xBar yBar \ upperSet eps yBar = {iBar} := by
  classical
  intro yBar
  rw [Finset.mem_powersetCard] at hEBar
  have hnot : iBar ∉ EBar :=
    fun h ↦ (Finset.mem_sdiff.1 (hEBar.1 h)).2 (Finset.mem_singleton_self _)
  have hE_sub : EBar ⊆ vanishingSet xBar := hEBar.1.trans Finset.sdiff_subset
  have hins_sub : insert iBar EBar ⊆ vanishingSet xBar := Finset.insert_subset hiBar hE_sub
  have hns : (0 : ℝ) < (n : ℝ) - (C.s : ℝ) := by
    have : (C.s : ℝ) < (n : ℝ) := Nat.cast_lt.2 hs; linarith
  have hcast_k : ((n - C.s - 1 : ℕ) : ℝ) = (n : ℝ) - (C.s : ℝ) - 1 := by
    have h1 : 1 ≤ n - C.s := by omega
    rw [Nat.cast_sub h1, Nat.cast_sub hs.le, Nat.cast_one]
  have hyStar_pos : 0 < yBar iBar := by
    rw [regLiftY_apply_self C.s eps hnot, hcast_k]
    have h1 : (1 : ℝ) ≤ (n : ℝ) - (C.s : ℝ) := by
      have hc : ((1 : ℕ) : ℝ) ≤ ((n - C.s : ℕ) : ℝ) := Nat.cast_le.2 (by omega)
      rwa [Nat.cast_one, Nat.cast_sub hs.le] at hc
    have hmul := mul_le_mul_of_nonneg_left heps (by linarith : 0 ≤ (n : ℝ) - (C.s : ℝ) - 1)
    have hid : ((n : ℝ) - (C.s : ℝ) - 1) * (1 / ((n : ℝ) - (C.s : ℝ))) =
        1 - 1 / ((n : ℝ) - (C.s : ℝ)) := by field_simp [hns.ne']
    have hinv : 0 < 1 / ((n : ℝ) - (C.s : ℝ)) := one_div_pos.2 hns
    linarith
  have hyStar_le : yBar iBar ≤ 1 + eps := by
    rw [regLiftY_apply_self C.s eps hnot]
    have : 0 ≤ ((n - C.s - 1 : ℕ) : ℝ) * eps := mul_nonneg (Nat.cast_nonneg _) heps0.le
    linarith
  have hsum : ∑ i : Fin n, yBar i = (n : ℝ) - (C.s : ℝ) := by
    have hsub : ∑ i : Fin n, yBar i = ∑ i ∈ insert iBar EBar, yBar i := by
      rw [← Finset.sum_subset (Finset.subset_univ _)]
      intro i _ hi; rw [Finset.mem_insert, not_or] at hi
      exact regLiftY_apply_of_not_mem C.s eps hi.2 hi.1
    rw [hsub, Finset.sum_insert hnot, regLiftY_apply_self C.s eps hnot]
    have hEsum : ∑ i ∈ EBar, yBar i = ((n - C.s - 1 : ℕ) : ℝ) * (1 + eps) := by
      calc ∑ i ∈ EBar, yBar i = ∑ _i ∈ EBar, (1 + eps) :=
            Finset.sum_congr rfl fun i hi ↦ regLiftY_apply_of_mem C.s eps iBar hi
        _ = ((n - C.s - 1 : ℕ) : ℝ) * (1 + eps) := by rw [Finset.sum_const, nsmul_eq_mul, hEBar.2]
    rw [hEsum, hcast_k]; ring
  have hfeas : C.IsRegFeasible eps xBar yBar := by
    refine ⟨hx.h_eq, hx.g_nonneg, hsum.ge, fun i ↦ ?_, fun i ↦ ?_⟩
    · by_cases hi : i ∈ insert iBar EBar
      · simp [(mem_vanishingSet_iff).1 (hins_sub hi)]
      · rw [Finset.mem_insert, not_or] at hi
        rw [regLiftY_apply_of_not_mem C.s eps hi.2 hi.1, mul_zero]
    · by_cases hiE : i ∈ EBar
      · rw [regLiftY_apply_of_mem C.s eps iBar hiE]; constructor <;> linarith
      · by_cases hi : i = iBar
        · subst hi; exact ⟨hyStar_pos.le, hyStar_le⟩
        · rw [regLiftY_apply_of_not_mem C.s eps hiE hi]; constructor <;> linarith
  have hup : upperSet eps yBar = EBar := upperSet_regLiftY_eq C.s heps0 hnot
  have ha01 : a01 xBar yBar = insert iBar EBar := by
    ext i; rw [mem_a01_iff, Finset.mem_insert]
    refine ⟨fun ⟨_, hpos⟩ ↦ ?_, ?_⟩
    · by_cases hiE : i ∈ EBar
      · exact Or.inr hiE
      · by_cases hi : i = iBar
        · exact Or.inl hi
        · rw [regLiftY_apply_of_not_mem C.s eps hiE hi] at hpos; linarith
    · rintro (rfl | hiE)
      · exact ⟨(mem_vanishingSet_iff).1 hiBar, hyStar_pos⟩
      · exact ⟨(mem_vanishingSet_iff).1 (hE_sub hiE), by
          rw [regLiftY_apply_of_mem C.s eps iBar hiE]; linarith⟩
  have ha00 : a00 xBar yBar = vanishingSet xBar \ insert iBar EBar := by
    have hunion := a01_union_a00_eq_vanishingSet (x := xBar) hfeas.y_nonneg
    have hdisj := disjoint_a01_a00 xBar yBar
    rw [← hunion, ha01, Finset.union_sdiff_cancel_left (by rwa [← ha01])]
  exact ⟨hfeas, hsum, hup, ha01, ha00, by rw [ha01, hup, Finset.insert_sdiff_cancel hnot]⟩

end LiftConstruction

namespace CCOP
section TheoremTwo
variable {n : ℕ} {P Q : Type*} [Fintype P] [Fintype Q]

/-- **Theorem 2 (multiplier lift from CCOP to $\mathcal{R}(c, \varepsilon)$)**: for any
M-stationary point $\bar x$ with $s < n$, $\varepsilon > 0$, Assumption 1,
$\bar i = \mathrm{argmax}\{c_i \mid i \in I_0(\bar x)\}$, and
$\bar{\mathcal{E}} \subseteq I_0(\bar x) \setminus \{\bar i\}$ with
$|\bar{\mathcal{E}}| = n - s - 1$,
the lifted pair $(\bar x, \bar y(\bar i, \bar{\mathcal{E}}))$ is T-stationary with
`regLiftMultipliers`. -/
theorem IsMStationaryAt.isTStationaryAt_regLift {C : CCOP n P Q}
    {c : EuclideanSpace ℝ (Fin n)} {eps : ℝ} {xBar : EuclideanSpace ℝ (Fin n)}
    {m : CCOPMultipliers n P Q} (hs : C.s < n) (heps0 : 0 < eps) (ha : C.IsAssump1 c eps)
    (hm : C.IsMStationaryAt xBar m) {EBar : Finset (Fin n)}
    (hEBar : EBar ∈ (vanishingSet xBar \
      {argmaxCoord c (vanishingSet xBar)
        (nonempty_vanishingSet_of_l0Norm_le hs hm.isFeasible.l0Norm_le)}).powersetCard
      (n - C.s - 1)) :
    let hvan := nonempty_vanishingSet_of_l0Norm_le hs hm.isFeasible.l0Norm_le
    let iBar := argmaxCoord c (vanishingSet xBar) hvan
    C.IsTStationaryAt c eps xBar (regLiftY C.s eps iBar EBar)
      (regLiftMultipliers m c iBar EBar xBar) := by
  classical
  intro hvan iBar
  set rm := regLiftMultipliers m c iBar EBar xBar
  have hiBar : iBar ∈ vanishingSet xBar := argmaxCoord_mem c (vanishingSet xBar) hvan
  obtain ⟨hfeas, hsum, hup, ha01, ha00, _⟩ :=
    regLiftY_feas_and_sets C hs heps0 ha.eps_le hm.isFeasible hiBar hEBar
  have hE_sub : EBar ⊆ vanishingSet xBar :=
    (Finset.mem_powersetCard.1 hEBar).1.trans Finset.sdiff_subset
  have hins_sub : insert iBar EBar ⊆ vanishingSet xBar := Finset.insert_subset hiBar hE_sub
  refine ⟨hfeas, fun q hq ↦ hm.mu_eq_zero_of_not_mem hq,
    fun i hi ↦ ite_eq_right_iff.2 fun hm' ↦ absurd hm' (by rwa [← hup]),
    fun i hi ↦ ite_eq_right_iff.2 fun hm' ↦ absurd hm' (by rwa [← ha01]),
    fun i hi ↦ ite_eq_right_iff.2 fun hm' ↦
      absurd hm' (by rwa [← Finset.mem_compl, ← hfeas.a10_eq_compl_vanishingSet]),
    fun i hi ↦ ite_eq_right_iff.2 fun hm' ↦ absurd hm' (by rwa [← ha00]),
    fun i hi ↦ ite_eq_right_iff.2 fun hm' ↦ absurd hm' (by rwa [← ha00]), ?_,
    ⟨fun q hq ↦ hm.mu_nonneg_of_mem hq,
      fun i hi ↦ by
        rw [hup] at hi; simp only [rm, regLiftMultipliers, hi, ↓reduceIte, sub_nonneg]
        exact le_argmaxCoord c (vanishingSet xBar) hvan (hE_sub hi),
      (ha.c_pos iBar).le, by simp [rm, hsum]⟩,
    fun i hi ↦ Or.inr (by
      rw [ha00] at hi; simp only [rm, regLiftMultipliers, hi, ↓reduceIte, sub_nonpos]
      exact le_argmaxCoord c (vanishingSet xBar) hvan (Finset.mem_sdiff.1 hi).1)⟩
  have hfst : fstVec (pairVec (∇ C.f xBar) c) =
      fstVec ((∑ p : P, rm.lam p • pairVec (∇ (C.h p) xBar) 0) +
        (∑ q ∈ C.activeIneq xBar, rm.mu1 q • pairVec (∇ (C.g q) xBar) 0) -
        (∑ i ∈ upperSet eps (regLiftY C.s eps iBar EBar), rm.mu2 i • pairInrVec i) +
        rm.mu3 • pairVec 0 (onesVec n) +
        (∑ i ∈ a01 xBar (regLiftY C.s eps iBar EBar), rm.sigma1 i • pairInlVec i) +
        (∑ i ∈ a10 xBar (regLiftY C.s eps iBar EBar), rm.sigma2 i • pairInrVec i) +
        (∑ i ∈ a00 xBar (regLiftY C.s eps iBar EBar),
          (rm.rho1 i • pairInlVec i + rm.rho2 i • pairInrVec i))) := by
    ext k
    have hgrad_k := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v k) hm.grad_eq
    simp only [fstVec_apply, PiLp.add_apply, PiLp.sub_apply, WithLp.ofLp_sum, Finset.sum_apply,
      PiLp.smul_apply, smul_eq_mul, pairVec_inl, pairInlVec_inl, pairInrVec_inl,
      PiLp.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero, add_zero] at hgrad_k ⊢
    simp only [eVec_apply] at hgrad_k
    rw [hgrad_k, ha01, ha00, ← Finset.union_sdiff_of_subset hins_sub,
      Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_cancel_left Finset.disjoint_sdiff]
    simp only [rm, regLiftMultipliers, ← add_assoc]
    have hsum1 : ∑ x ∈ insert iBar EBar, m.gamma x * (if k = x then 1 else 0) =
        ∑ x ∈ insert iBar EBar,
          (if x ∈ insert iBar EBar then m.gamma x else 0) * (if k = x then 1 else 0) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [ite_eq_left_iff.2 fun h ↦ absurd hi h]
    have hsum2 : ∑ x ∈ vanishingSet xBar \ insert iBar EBar, m.gamma x * (if k = x then 1 else 0) =
        ∑ x ∈ vanishingSet xBar \ insert iBar EBar,
          (if x ∈ vanishingSet xBar \ insert iBar EBar then m.gamma x else 0) *
            (if k = x then 1 else 0) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [ite_eq_left_iff.2 fun h ↦ absurd hi h]
    rw [hsum1, hsum2]
  have hsnd : sndVec (pairVec (∇ C.f xBar) c) =
      sndVec ((∑ p : P, rm.lam p • pairVec (∇ (C.h p) xBar) 0) +
        (∑ q ∈ C.activeIneq xBar, rm.mu1 q • pairVec (∇ (C.g q) xBar) 0) -
        (∑ i ∈ upperSet eps (regLiftY C.s eps iBar EBar), rm.mu2 i • pairInrVec i) +
        rm.mu3 • pairVec 0 (onesVec n) +
        (∑ i ∈ a01 xBar (regLiftY C.s eps iBar EBar), rm.sigma1 i • pairInlVec i) +
        (∑ i ∈ a10 xBar (regLiftY C.s eps iBar EBar), rm.sigma2 i • pairInrVec i) +
        (∑ i ∈ a00 xBar (regLiftY C.s eps iBar EBar),
          (rm.rho1 i • pairInlVec i + rm.rho2 i • pairInrVec i))) := by
    ext k
    simp only [sndVec_apply, PiLp.add_apply, PiLp.sub_apply, WithLp.ofLp_sum, Finset.sum_apply,
      PiLp.smul_apply, smul_eq_mul, pairVec_inr, pairInlVec_inr, pairInrVec_inr,
      PiLp.zero_apply, onesVec_apply, mul_zero, mul_one, mul_ite,
      Finset.sum_const_zero, add_zero, zero_add]
    rw [hup, hfeas.a10_eq_compl_vanishingSet, ha00]
    have hk_van : k ∈ EBar → k ∈ vanishingSet xBar := fun h ↦ hE_sub h
    simp only [Finset.sum_ite_eq, Finset.mem_compl, rm, regLiftMultipliers]
    split_ifs <;> simp_all
  ext t; rcases t with k | k
  · exact congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v k) hfst
  · exact congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v k) hsnd

/-- **Theorem 2 (lower bound on number of T-stationary lifts)**: every M-stationary point $\bar x$
generates at least $\binom{n - \|\bar x\|_0 - 1}{n - s - 1}$ T-stationary points $(\bar x, \bar y)$
of $\mathcal{R}(c, \varepsilon)$. -/
theorem IsMStationary.card_tStationary_lifts_ge {C : CCOP n P Q}
    {c : EuclideanSpace ℝ (Fin n)} {eps : ℝ} {xBar : EuclideanSpace ℝ (Fin n)}
    (hs : C.s < n) (heps0 : 0 < eps) (ha : C.IsAssump1 c eps) (hstat : C.IsMStationary xBar) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin n)),
      S.card = Nat.choose (n - xBar.l0Norm - 1) (n - C.s - 1) ∧
      ∀ yBar ∈ S, C.IsTStationary c eps xBar yBar := by
  obtain ⟨m, hm⟩ := hstat
  let hvan := nonempty_vanishingSet_of_l0Norm_le hs hm.isFeasible.l0Norm_le
  let iBar := argmaxCoord c (vanishingSet xBar) hvan
  refine ⟨((vanishingSet xBar \ {iBar}).powersetCard (n - C.s - 1)).image (regLiftY C.s eps iBar),
    ?_, fun yBar hyBar ↦ ?_⟩
  · rw [Finset.card_image_of_injOn
        (regLiftY_injective_on_powersetCard C.s heps0 iBar (vanishingSet xBar) (n - C.s - 1)),
      Finset.card_powersetCard, Finset.card_sdiff_of_subset
        (Finset.singleton_subset_iff.2 (argmaxCoord_mem c (vanishingSet xBar) hvan)),
      Finset.card_singleton, card_vanishingSet_eq_sub_l0Norm]
  · obtain ⟨EBar, hEBar, rfl⟩ := Finset.mem_image.1 hyBar
    exact ⟨_, hm.isTStationaryAt_regLift hs heps0 ha hEBar⟩

/-- **Theorem 2 (uniqueness of lift representation for nondegenerate M-stationary points)**:
if $\bar x$ is nondegenerate M-stationary, every T-stationary lift $(\bar x, \bar y)$ equals
`regLiftY C.s eps iBar EBar` for a unique
$\bar{\mathcal{E}} \in \binom{I_0(\bar x) \setminus \{\bar i\}}{n - s - 1}$. -/
theorem IsNondegenerateMStat.existsUnique_powersetCard_of_isTStationary {C : CCOP n P Q}
    {c : EuclideanSpace ℝ (Fin n)} {eps : ℝ} {xBar yBar : EuclideanSpace ℝ (Fin n)}
    (hs : C.s < n) (heps0 : 0 < eps) (ha : C.IsAssump1 c eps)
    (hndm : C.IsNondegenerateMStat xBar) (ht : C.IsTStationary c eps xBar yBar) :
    let hvan := nonempty_vanishingSet_of_l0Norm_le hs hndm.isMStationary.isFeasible.l0Norm_le
    let iBar := argmaxCoord c (vanishingSet xBar) hvan
    ∃! EBar : Finset (Fin n),
      EBar ∈ (vanishingSet xBar \ {iBar}).powersetCard (n - C.s - 1) ∧
        yBar = regLiftY C.s eps iBar EBar := by
  intro hvan iBar
  obtain ⟨m, hm⟩ := hndm
  obtain ⟨rm, hrm⟩ := ht
  obtain ⟨_, ha01_card, hE_card, ⟨iStar, ⟨hiStar_a01, hiStar_notE, hyStar⟩, _⟩, _⟩ :=
    hrm.lemma1_auxiliary_y_variables hs heps0 ha
  have hsub_E := hrm.isRegFeasible.upperSet_subset_a01 (by linarith)
  have ha01_sub_van : a01 xBar yBar ⊆ vanishingSet xBar := fun i hi ↦
    (mem_vanishingSet_iff).2 (mem_a01_iff.1 hi).1
  have hciStar_eq : c iStar = rm.mu3 := by
    have hck := hrm.snd_coord_eq iStar
    have hnot10 : iStar ∉ a10 xBar yBar :=
      Finset.disjoint_left.1 (disjoint_a01_a10 xBar yBar) hiStar_a01
    have hnot00 : iStar ∉ a00 xBar yBar :=
      Finset.disjoint_left.1 (disjoint_a01_a00 xBar yBar) hiStar_a01
    simpa only [hiStar_notE, hnot10, hnot00, ↓reduceIte, neg_zero, zero_add, add_zero] using hck
  have hiStar_eq_iBar : iStar = iBar := by
    refine (argmaxCoord_eq_of_forall_le ha.c_injective (vanishingSet xBar) hvan
      (ha01_sub_van hiStar_a01) fun i hi ↦ ?_).symm
    rw [hciStar_eq]
    have hunion := a01_union_a00_eq_vanishingSet (x := xBar) hrm.isRegFeasible.y_nonneg
    rw [← hunion, Finset.mem_union] at hi
    rcases hi with hi01 | hi00
    · have hck := hrm.snd_coord_eq i
      have hnot10 : i ∉ a10 xBar yBar := Finset.disjoint_left.1 (disjoint_a01_a10 xBar yBar) hi01
      have hnot00 : i ∉ a00 xBar yBar := Finset.disjoint_left.1 (disjoint_a01_a00 xBar yBar) hi01
      by_cases hiE : i ∈ upperSet eps yBar
      · simp only [hiE, hnot10, hnot00, ↓reduceIte, add_zero] at hck; linarith [hrm.mu2_nonneg hiE]
      · simp only [hiE, hnot10, hnot00, ↓reduceIte, neg_zero, zero_add, add_zero] at hck
        exact hck.le
    · have hm_eq := (hrm.isMStationaryAt_toCCOP hs heps0.le ha.eps_le).unique_of_hasCCLICQ
        hm.hasCCLICQ hm.isMStationaryAt
      have hnot01 : i ∉ a01 xBar yBar := Finset.disjoint_right.1 (disjoint_a01_a00 xBar yBar) hi00
      have hrho1 : rm.rho1 i = m.gamma i := by
        simpa [hnot01, hi00] using congr_fun (congr_arg CCOPMultipliers.gamma hm_eq) i
      have hlt_s : xBar.l0Norm < C.s := by
        have hcard_van : (vanishingSet xBar).card = n - xBar.l0Norm :=
          card_vanishingSet_eq_sub_l0Norm xBar
        rw [← hunion, Finset.card_union_of_disjoint (disjoint_a01_a00 xBar yBar),
          ha01_card] at hcard_van
        have : 0 < (a00 xBar yBar).card := Finset.card_pos.2 ⟨i, hi00⟩; omega
      have hvan_i : i ∈ vanishingSet xBar := by rw [← hunion]; exact Finset.mem_union_right _ hi00
      have hrho2_le : rm.rho2 i ≤ 0 :=
        (hrm.biactive_compl hi00).resolve_left (hrho1 ▸ hm.gamma_ne_zero hlt_s hvan_i)
      have hck := hrm.snd_coord_eq i
      have hnotE : i ∉ upperSet eps yBar := fun h ↦ hnot01 (hsub_E h)
      have hnot10 : i ∉ a10 xBar yBar := Finset.disjoint_left.1 (disjoint_a00_a10 xBar yBar) hi00
      simp only [hnotE, hnot10, hi00, ↓reduceIte, neg_zero, zero_add] at hck; linarith
  have hiBar_notE : iBar ∉ upperSet eps yBar := hiStar_eq_iBar ▸ hiStar_notE
  have hE_pow : upperSet eps yBar ∈ (vanishingSet xBar \ {iBar}).powersetCard (n - C.s - 1) := by
    rw [Finset.mem_powersetCard]
    refine ⟨fun i hi ↦ Finset.mem_sdiff.2 ⟨ha01_sub_van (hsub_E hi), ?_⟩, hE_card⟩
    rw [Finset.mem_singleton]; rintro rfl; exact hiBar_notE hi
  have ha01_eq : a01 xBar yBar = insert iBar (upperSet eps yBar) := by
    refine (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset (hiStar_eq_iBar ▸ hiStar_a01) hsub_E) ?_).symm
    rw [Finset.card_insert_of_notMem hiBar_notE, hE_card, ha01_card]; omega
  have hy_eq : yBar = regLiftY C.s eps iBar (upperSet eps yBar) := by
    ext i
    by_cases hiE : i ∈ upperSet eps yBar
    · rw [regLiftY_apply_of_mem C.s eps iBar hiE, (mem_upperSet_iff).1 hiE]
    · by_cases hi : i = iBar
      · subst hi; rw [regLiftY_apply_self C.s eps hiBar_notE, ← hiStar_eq_iBar, hyStar]
      · rw [regLiftY_apply_of_not_mem C.s eps hiE hi]
        have hnot01 : i ∉ a01 xBar yBar := by simp [ha01_eq, hiE, hi]
        rcases (hrm.isRegFeasible.y_nonneg i).lt_or_eq with hpos | heq
        · exact absurd (mem_a01_iff.2 ⟨hrm.isRegFeasible.x_eq_zero_of_y_pos hpos, hpos⟩) hnot01
        · exact heq.symm
  refine ⟨upperSet eps yBar, ⟨hE_pow, hy_eq⟩, fun EBar' ⟨hEBar', hy'⟩ ↦ ?_⟩
  have hnot' : iBar ∉ EBar' := fun h ↦
    (Finset.mem_sdiff.1 ((Finset.mem_powersetCard.1 hEBar').1 h)).2 (Finset.mem_singleton_self _)
  rw [hy', upperSet_regLiftY_eq C.s heps0 hnot']

/-- **Theorem 2 (nondegeneracy, NDT5, and index equality)**: if $\bar x$ is nondegenerate
M-stationary, every T-stationary lift $(\bar x, \bar y)$ is nondegenerate T-stationary, satisfies
NDT5, and has $TI(\bar x, \bar y) = MI(\bar x)$. -/
theorem IsNondegenerateMStat.isNondegenerateTStat_and_tIndex_eq {C : CCOP n P Q}
    {c : EuclideanSpace ℝ (Fin n)} {eps : ℝ} {xBar yBar : EuclideanSpace ℝ (Fin n)}
    (hs : C.s < n) (heps0 : 0 < eps) (ha : C.IsAssump1 c eps) (hSmooth : C.IsSmoothAt xBar)
    (hndm : C.IsNondegenerateMStat xBar) (ht : C.IsTStationary c eps xBar yBar) :
    C.IsNondegenerateTStat c eps xBar yBar ∧ C.SatisfiesNDT5 c eps xBar yBar ∧
      ∀ {m : CCOPMultipliers n P Q} {rm : RegMultipliers n P Q},
        C.IsMStationaryAt xBar m → C.IsTStationaryAt c eps xBar yBar rm →
        C.tIndex c eps xBar yBar rm = C.mIndex xBar m := by
  let hvan := nonempty_vanishingSet_of_l0Norm_le hs hndm.isMStationary.isFeasible.l0Norm_le
  let iBar := argmaxCoord c (vanishingSet xBar) hvan
  obtain ⟨EBar, ⟨hEBar, hyBar⟩, _⟩ :=
    hndm.existsUnique_powersetCard_of_isTStationary hs heps0 ha ht
  obtain ⟨m₀, hm₀⟩ := hndm
  let rm₀ := regLiftMultipliers m₀ c iBar EBar xBar
  have hrm₀_stat : C.IsTStationaryAt c eps xBar yBar rm₀ := by
    rw [hyBar]; exact hm₀.isMStationaryAt.isTStationaryAt_regLift hs heps0 ha hEBar
  obtain ⟨hfeas, hsum, hup, ha01, ha00, hdiff⟩ :=
    regLiftY_feas_and_sets C hs heps0 ha.eps_le hm₀.isMStationaryAt.isFeasible
      (argmaxCoord_mem c (vanishingSet xBar) hvan) hEBar
  rw [← hyBar] at hfeas hsum hup ha01 ha00 hdiff
  have hE_sub : EBar ⊆ vanishingSet xBar :=
    (Finset.mem_powersetCard.1 hEBar).1.trans Finset.sdiff_subset
  have hnot_iBar : iBar ∉ EBar := fun h ↦
    (Finset.mem_sdiff.1 ((Finset.mem_powersetCard.1 hEBar).1 h)).2 (Finset.mem_singleton_self _)
  have hmpoc : C.HasMPOCLICQ eps xBar yBar :=
    hm₀.hasCCLICQ.hasMPOCLICQ_of_isRegFeasible hs heps0 ha.eps_le hfeas
  have hm₀_eq : rm₀.toCCOPMultipliers xBar yBar = m₀ :=
    (hrm₀_stat.isMStationaryAt_toCCOP hs heps0.le ha.eps_le).unique_of_hasCCLICQ
      hm₀.hasCCLICQ hm₀.isMStationaryAt
  have ha00_card : (a00 xBar yBar).card = C.s - xBar.l0Norm := by
    have hcard := hfeas.card_a00_add_a01_add_a10_eq
    have ha01c : (a01 xBar yBar).card = n - C.s := by
      rw [ha01, Finset.card_insert_of_notMem hnot_iBar, (Finset.mem_powersetCard.1 hEBar).2]; omega
    have ha10c := hfeas.card_a10_eq_l0Norm
    omega
  have hlt_of_a00 : ∀ i ∈ a00 xBar yBar, xBar.l0Norm < C.s := fun i hi ↦ by
    have : 0 < (a00 xBar yBar).card := Finset.card_pos.2 ⟨i, hi⟩; omega
  have hndt_at : C.IsNondegenerateTStatAt c eps xBar yBar rm₀ := by
    refine ⟨hrm₀_stat, hmpoc,
      ⟨fun q hq ↦ hm₀.mu_pos hq,
        fun i hi ↦ by
          rw [hup] at hi
          simp only [rm₀, regLiftMultipliers, hi, ↓reduceIte, sub_pos]
          exact lt_argmaxCoord_of_ne ha.c_injective (vanishingSet xBar) hvan (hE_sub hi)
            fun h ↦ hnot_iBar (by
              change argmaxCoord c (vanishingSet xBar) hvan ∈ EBar
              rw [← h]; exact hi),
        fun _ ↦ ha.c_pos iBar⟩,
      fun i hi ↦ ?_, ?_⟩
    · have hlt := hlt_of_a00 i hi
      have hi' : i ∈ vanishingSet xBar \ insert iBar EBar := by rwa [← ha00]
      have hvan_i := (Finset.mem_sdiff.1 hi').1
      have hne_i : i ≠ iBar := fun h ↦
        (Finset.mem_sdiff.1 hi').2 (by rw [h]; exact Finset.mem_insert_self _ _)
      refine ⟨?_, ?_⟩
      · simp only [rm₀, regLiftMultipliers, hi', ↓reduceIte]; exact hm₀.gamma_ne_zero hlt hvan_i
      · simp only [rm₀, regLiftMultipliers, hi', ↓reduceIte, sub_neg]
        exact lt_argmaxCoord_of_ne ha.c_injective (vanishingSet xBar) hvan hvan_i hne_i
    · have hhess := (C.regHessian_nondegenerate_and_quadraticIndex_eq c eps xBar yBar rm₀
        hfeas hSmooth hsum hdiff).1
      rw [hm₀_eq] at hhess; exact hhess.2 hm₀.hessian_nondegenerate
  have hqi_eq : C.regQuadraticIndex c eps xBar yBar rm₀ = C.quadraticIndex xBar m₀ := by
    have hq := (C.regHessian_nondegenerate_and_quadraticIndex_eq c eps xBar yBar rm₀
      hfeas hSmooth hsum hdiff).2
    rwa [hm₀_eq] at hq
  refine ⟨⟨rm₀, hndt_at⟩, fun rm hrm ⟨i₀, hi₀⟩ i hi ↦ ?_, fun {m rm} hm hrm ↦ ?_⟩
  · rw [hrm.unique_of_hasMPOCLICQ hmpoc hrm₀_stat]
    have hlt := hlt_of_a00 i₀ hi₀
    have hi' : i ∈ insert iBar EBar := by rwa [← ha01]
    simp only [rm₀, regLiftMultipliers, hi', ↓reduceIte]
    exact hm₀.gamma_ne_zero hlt
      (Finset.insert_subset (argmaxCoord_mem c (vanishingSet xBar) hvan) hE_sub hi')
  · rw [hm.unique_of_hasCCLICQ hm₀.hasCCLICQ hm₀.isMStationaryAt,
      hrm.unique_of_hasMPOCLICQ hmpoc hrm₀_stat, tIndex_def, mIndex_def, hqi_eq,
      biactiveIndex_def, sparsityIndex_def, ha00_card, add_comm]

/-- **Theorem 2 (exact count of T-stationary lifts)**: at a nondegenerate M-stationary point
$\bar x$, the set of $\bar y$ such that $(\bar x, \bar y)$ is T-stationary is finite of
cardinality $\binom{n - \|\bar x\|_0 - 1}{n - s - 1}$. -/
theorem IsNondegenerateMStat.ncard_tStationary_lifts {C : CCOP n P Q}
    {c : EuclideanSpace ℝ (Fin n)} {eps : ℝ} {xBar : EuclideanSpace ℝ (Fin n)}
    (hs : C.s < n) (heps0 : 0 < eps) (ha : C.IsAssump1 c eps)
    (hndm : C.IsNondegenerateMStat xBar) :
    {yBar : EuclideanSpace ℝ (Fin n) | C.IsTStationary c eps xBar yBar}.Finite ∧
      {yBar : EuclideanSpace ℝ (Fin n) | C.IsTStationary c eps xBar yBar}.ncard =
        Nat.choose (n - xBar.l0Norm - 1) (n - C.s - 1) := by
  let hvan := nonempty_vanishingSet_of_l0Norm_le hs hndm.isMStationary.isFeasible.l0Norm_le
  let iBar := argmaxCoord c (vanishingSet xBar) hvan
  have heq : {yBar : EuclideanSpace ℝ (Fin n) | C.IsTStationary c eps xBar yBar} =
      ↑(((vanishingSet xBar \ {iBar}).powersetCard (n - C.s - 1)).image
        (regLiftY C.s eps iBar)) := by
    ext yBar; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image]
    refine ⟨fun ht ↦ ?_, fun ⟨EBar, hEBar, hy⟩ ↦ ?_⟩
    · obtain ⟨EBar, ⟨hEBar, hy⟩, _⟩ :=
        hndm.existsUnique_powersetCard_of_isTStationary hs heps0 ha ht
      exact ⟨EBar, hEBar, hy.symm⟩
    · obtain ⟨m, hm⟩ := hndm; rw [← hy]
      exact ⟨_, hm.isMStationaryAt.isTStationaryAt_regLift hs heps0 ha hEBar⟩
  rw [heq]
  refine ⟨Finset.finite_toSet _, ?_⟩
  rw [Set.ncard_coe_finset,
    Finset.card_image_of_injOn
      (regLiftY_injective_on_powersetCard C.s heps0 iBar (vanishingSet xBar) (n - C.s - 1)),
    Finset.card_powersetCard, Finset.card_sdiff_of_subset
      (Finset.singleton_subset_iff.2 (argmaxCoord_mem c (vanishingSet xBar) hvan)),
    Finset.card_singleton, card_vanishingSet_eq_sub_l0Norm]

/-- **Theorem 2 (exact count of nondegenerate T-stationary lifts)**: at a nondegenerate M-stationary
point $\bar x$ where $C$ is $C^2$, the set of $\bar y$ such that $(\bar x, \bar y)$ is
nondegenerate T-stationary is finite of cardinality $\binom{n - \|\bar x\|_0 - 1}{n - s - 1}$. -/
theorem IsNondegenerateMStat.ncard_nondegenerateTStat_lifts {C : CCOP n P Q}
    {c : EuclideanSpace ℝ (Fin n)} {eps : ℝ} {xBar : EuclideanSpace ℝ (Fin n)}
    (hs : C.s < n) (heps0 : 0 < eps) (ha : C.IsAssump1 c eps) (hSmooth : C.IsSmoothAt xBar)
    (hndm : C.IsNondegenerateMStat xBar) :
    {yBar : EuclideanSpace ℝ (Fin n) | C.IsNondegenerateTStat c eps xBar yBar}.Finite ∧
      {yBar : EuclideanSpace ℝ (Fin n) | C.IsNondegenerateTStat c eps xBar yBar}.ncard =
        Nat.choose (n - xBar.l0Norm - 1) (n - C.s - 1) := by
  have heq : {yBar : EuclideanSpace ℝ (Fin n) | C.IsNondegenerateTStat c eps xBar yBar} =
      {yBar : EuclideanSpace ℝ (Fin n) | C.IsTStationary c eps xBar yBar} := by
    ext yBar
    exact ⟨fun hndt ↦ hndt.isTStationary,
      fun ht ↦ (hndm.isNondegenerateTStat_and_tIndex_eq hs heps0 ha hSmooth ht).1⟩
  rw [heq]
  exact hndm.ncard_tStationary_lifts hs heps0 ha

end TheoremTwo
end CCOP

/-! ### 3. Theorem 3 ($\mathcal{R}(c, \varepsilon)$ to CCOP) -/

namespace CCOP
section TheoremThree
variable {n : ℕ} {P Q : Type*} [Fintype P] [Fintype Q]

/-- **Theorem 3 (first part)**: if $(\bar x, \bar y)$ is T-stationary for
$\mathcal{R}(c, \varepsilon)$ with $s < n$ and $0 \le \varepsilon \le \frac{1}{n-s}$, then
$\bar x$ is M-stationary for CCOP. -/
theorem IsTStationary.isMStationary_toCCOP {C : CCOP n P Q}
    {c : EuclideanSpace ℝ (Fin n)} {eps : ℝ} {xBar yBar : EuclideanSpace ℝ (Fin n)}
    (hs : C.s < n) (heps0 : 0 ≤ eps) (heps : eps ≤ 1 / ((n : ℝ) - (C.s : ℝ)))
    (ht : C.IsTStationary c eps xBar yBar) : C.IsMStationary xBar :=
  let ⟨rm, hrm⟩ := ht; ⟨rm.toCCOPMultipliers xBar yBar, hrm.isMStationaryAt_toCCOP hs heps0 heps⟩

/-- **Theorem 3 (second part)**: under Assumption 1 with $\varepsilon > 0$ and $s < n$, if
$(\bar x, \bar y)$ is nondegenerate T-stationary and satisfies NDT5, then $\bar x$ is nondegenerate
M-stationary and $MI(\bar x) = TI(\bar x, \bar y)$. -/
theorem IsNondegenerateTStat.isNondegenerateMStat_and_mIndex_eq {C : CCOP n P Q}
    {c : EuclideanSpace ℝ (Fin n)} {eps : ℝ} {xBar yBar : EuclideanSpace ℝ (Fin n)}
    (hs : C.s < n) (heps0 : 0 < eps) (ha : C.IsAssump1 c eps) (hSmooth : C.IsSmoothAt xBar)
    (hndt : C.IsNondegenerateTStat c eps xBar yBar) (hndt5 : C.SatisfiesNDT5 c eps xBar yBar) :
    C.IsNondegenerateMStat xBar ∧
      ∀ {m : CCOPMultipliers n P Q} {rm : RegMultipliers n P Q},
        C.IsMStationaryAt xBar m → C.IsTStationaryAt c eps xBar yBar rm →
        C.mIndex xBar m = C.tIndex c eps xBar yBar rm := by
  obtain ⟨rm₀, hrm₀⟩ := hndt
  let m₀ := rm₀.toCCOPMultipliers xBar yBar
  have hm₀ := hrm₀.isTStationaryAt.isMStationaryAt_toCCOP hs heps0.le ha.eps_le
  have hcclicq := hrm₀.hasMPOCLICQ.hasCCLICQ_of_isRegFeasible hrm₀.isTStationaryAt.isRegFeasible
  obtain ⟨hsum, ha01_card, _, _, _⟩ :=
    hrm₀.isTStationaryAt.lemma1_auxiliary_y_variables hs heps0 ha
  obtain ⟨iStar, hdiff⟩ := hrm₀.isTStationaryAt.a01_sdiff_upperSet_eq_singleton hs heps0 ha
  have hunion :=
    a01_union_a00_eq_vanishingSet (x := xBar) hrm₀.isTStationaryAt.isRegFeasible.y_nonneg
  have hdisj := disjoint_a01_a00 xBar yBar
  have ha00_card : (a00 xBar yBar).card = C.s - xBar.l0Norm := by
    have hvan_c : (vanishingSet xBar).card = n - xBar.l0Norm := card_vanishingSet_eq_sub_l0Norm xBar
    rw [← hunion, Finset.card_union_of_disjoint hdisj, ha01_card] at hvan_c; omega
  have hndm_at : C.IsNondegenerateMStatAt xBar m₀ := by
    refine ⟨hm₀, hcclicq, fun q hq ↦ hrm₀.mu1_pos ((C.mem_activeIneq_iff).2 hq),
      fun hlt i hxi ↦ ?_,
      (C.regHessian_nondegenerate_and_quadraticIndex_eq c eps xBar yBar rm₀
        hrm₀.isTStationaryAt.isRegFeasible hSmooth hsum hdiff).1.1 hrm₀.hessian_nondegenerate⟩
    have ha00_ne : (a00 xBar yBar).Nonempty := Finset.card_pos.1 (by omega)
    have hvan_i : i ∈ a01 xBar yBar ∪ a00 xBar yBar := by
      rw [hunion]; exact (mem_vanishingSet_iff).2 hxi
    rcases Finset.mem_union.1 hvan_i with hi01 | hi00
    · simp only [m₀, RegMultipliers.toCCOPMultipliers_gamma, hi01, ↓reduceIte]
      exact hndt5 rm₀ hrm₀.isTStationaryAt ha00_ne i hi01
    · have hnot01 : i ∉ a01 xBar yBar := Finset.disjoint_right.1 hdisj hi00
      simp only [m₀, RegMultipliers.toCCOPMultipliers_gamma, hnot01, hi00, ↓reduceIte]
      exact (hrm₀.rho_nonzero hi00).1
  have hqi_eq := (C.regHessian_nondegenerate_and_quadraticIndex_eq c eps xBar yBar rm₀
    hrm₀.isTStationaryAt.isRegFeasible hSmooth hsum hdiff).2.symm
  refine ⟨⟨m₀, hndm_at⟩, fun {m rm} hm hrm ↦ ?_⟩
  rw [hm.unique_of_hasCCLICQ hcclicq hm₀,
    hrm.unique_of_hasMPOCLICQ hrm₀.hasMPOCLICQ hrm₀.isTStationaryAt,
    mIndex_def, tIndex_def, hqi_eq, sparsityIndex_def, biactiveIndex_def, ha00_card, add_comm]

end TheoremThree
end CCOP

end Papers.arxiv_2212_13422
