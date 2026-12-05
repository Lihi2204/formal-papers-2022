module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linde Frölke, Eléa Prat, Pierre Pinson,
   Richard M. Lusby, Jalal Kazempour, "On the Efficiency of Energy Markets with Non-Merchant
   Storage", arXiv:2210.05305, https://arxiv.org/abs/2210.05305, DOI:
   https://doi.org/10.1007/s12667-024-00660-0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_05305.SplitHorizon
public import Papers.arxiv_2210_05305.TimeZones

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Existence of Weak Dual Solutions and Market Inefficiency under Split-Horizon Clearing

Sufficient conditions for the existence of weak (non-dispatch-supporting) optimal dual solutions
in the split-horizon market-clearing problem with perfect foresight (`Theorem 1`), failure of
storage dispatch support and market efficiency, joint non-vacuity on a three-period market, and
sharpness witnesses for each hypothesis from `arXiv:2210.05305`, verified in Lean with standard
axioms.

## Main declarations

- **Bid uniqueness**: `AreBidsUnique`, `areBidsUnique_def`, `areBidsUnique_iff`,
  `AreBidsUnique.loadUtil_inj`, `AreBidsUnique.genCost_inj`, `AreBidsUnique.loadUtil_ne_genCost`.
- **Theorem 1**: `theorem1_exists_weakDual`,
  `theorem1_not_dispatch_supporting`, `theorem1_of_optimal`.
- **Non-vacuity and sharpness**: `theorem1_joint_witness`, `theorem1_not_necessary`,
  `exists_no_weakDual_of_not_areBidsUnique`, `exists_no_weakDual_of_same_timeZone_to_end`,
  `exists_no_weakDual_of_rho_ne`.

## Source correspondence

Corresponds to `sections/04_general_case.tex`:
- `\label{sec:illex}`, `\label{fig:illex}`: `theorem1_not_necessary`.
- `\label{sec:wrongduals}`, `\label{condition_thrm}`: `AreBidsUnique`,
  `theorem1_exists_weakDual`, `theorem1_not_dispatch_supporting`, `theorem1_of_optimal`,
  `theorem1_joint_witness`, `exists_no_weakDual_of_not_areBidsUnique`,
  `exists_no_weakDual_of_same_timeZone_to_end`, `exists_no_weakDual_of_rho_ne`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_05305

/-! ### Uniqueness of cost and utility bids -/

section BidUniqueness
variable {G L : Type*} {H : ℕ}

/-- Uniqueness of all generator cost bids and load utility bids across participants and time
periods (`\label{thrm:main}`, footnote 2). -/
def AreBidsUnique (M : EnergyMarket G L H) : Prop :=
  (∀ l₁ t₁ l₂ t₂, M.loadUtil l₁ t₁ = M.loadUtil l₂ t₂ → l₁ = l₂ ∧ t₁ = t₂) ∧
    (∀ g₁ t₁ g₂ t₂, M.genCost g₁ t₁ = M.genCost g₂ t₂ → g₁ = g₂ ∧ t₁ = t₂) ∧
    (∀ l t₁ g t₂, M.loadUtil l t₁ ≠ M.genCost g t₂)

lemma areBidsUnique_def (M : EnergyMarket G L H) :
    AreBidsUnique M =
      ((∀ l₁ t₁ l₂ t₂, M.loadUtil l₁ t₁ = M.loadUtil l₂ t₂ → l₁ = l₂ ∧ t₁ = t₂) ∧
        (∀ g₁ t₁ g₂ t₂, M.genCost g₁ t₁ = M.genCost g₂ t₂ → g₁ = g₂ ∧ t₁ = t₂) ∧
        (∀ l t₁ g t₂, M.loadUtil l t₁ ≠ M.genCost g t₂)) := by rfl

section
variable {M : EnergyMarket G L H}

@[simp, grind =] lemma areBidsUnique_iff :
    AreBidsUnique M ↔
      (∀ l₁ t₁ l₂ t₂, M.loadUtil l₁ t₁ = M.loadUtil l₂ t₂ → l₁ = l₂ ∧ t₁ = t₂) ∧
        (∀ g₁ t₁ g₂ t₂, M.genCost g₁ t₁ = M.genCost g₂ t₂ → g₁ = g₂ ∧ t₁ = t₂) ∧
        (∀ l t₁ g t₂, M.loadUtil l t₁ ≠ M.genCost g t₂) := by rw [areBidsUnique_def]

lemma AreBidsUnique.loadUtil_inj (h : AreBidsUnique M) {l₁ l₂ : L} {t₁ t₂ : Fin H}
    (heq : M.loadUtil l₁ t₁ = M.loadUtil l₂ t₂) : l₁ = l₂ ∧ t₁ = t₂ := by
  exact h.1 l₁ t₁ l₂ t₂ heq

lemma AreBidsUnique.genCost_inj (h : AreBidsUnique M) {g₁ g₂ : G} {t₁ t₂ : Fin H}
    (heq : M.genCost g₁ t₁ = M.genCost g₂ t₂) : g₁ = g₂ ∧ t₁ = t₂ := by
  exact h.2.1 g₁ t₁ g₂ t₂ heq

lemma AreBidsUnique.loadUtil_ne_genCost (h : AreBidsUnique M) (l : L) (t₁ : Fin H)
    (g : G) (t₂ : Fin H) : M.loadUtil l t₁ ≠ M.genCost g t₂ := by
  exact h.2.2 l t₁ g t₂

end

end BidUniqueness

/-! ### Dual multiplier perturbation lemmas on bid-free half-intervals -/

section MultiplierShifts

private lemma exists_load_shift_of_ne {loadCap loadUtil demand price chiLo chiHi : ℝ}
    (hdem_lo : 0 ≤ demand) (hdem_hi : demand ≤ loadCap)
    (hstat : -loadUtil - chiLo + chiHi + price = 0)
    (hlo : 0 ≤ chiLo) (hhi : 0 ≤ chiHi)
    (hcsLo : demand * chiLo = 0) (hcsHi : (loadCap - demand) * chiHi = 0)
    (hne : loadUtil ≠ price) :
    ∃ ε > 0, ∀ δ : ℝ, |δ| ≤ ε →
      ∃ chiLo' chiHi' : ℝ,
        0 ≤ chiLo' ∧ 0 ≤ chiHi' ∧
        -loadUtil - chiLo' + chiHi' + (price + δ) = 0 ∧
        demand * chiLo' = 0 ∧
        (loadCap - demand) * chiHi' = 0 := by
  rcases eq_or_lt_of_le hdem_lo with hd0 | hd_pos
  · rcases eq_or_lt_of_le hdem_hi with hdc | hdc_lt
    · refine ⟨1, zero_lt_one, fun δ _ ↦ ?_⟩
      by_cases hsign : 0 ≤ chiLo + δ
      · refine ⟨chiLo + δ, chiHi, hsign, hhi, by linarith, ?_, ?_⟩
        · rw [← hd0, zero_mul]
        · rw [← hdc, sub_self, zero_mul]
      · refine ⟨chiLo, chiHi - δ, hlo, by linarith, by linarith, ?_, ?_⟩
        · rw [← hd0, zero_mul]
        · rw [← hdc, sub_self, zero_mul]
    · have hchiHi0 : chiHi = 0 :=
        (mul_eq_zero.mp hcsHi).resolve_left (by linarith : loadCap - demand ≠ 0)
      have hchiLo_pos : 0 < chiLo :=
        lt_of_le_of_ne hlo fun h0 ↦ hne (by linarith)
      refine ⟨chiLo, hchiLo_pos, fun δ hδ ↦ ?_⟩
      have habs := abs_le.mp hδ
      refine ⟨chiLo + δ, 0, by linarith, le_rfl, by linarith, ?_, mul_zero _⟩
      rw [← hd0, zero_mul]
  · rcases eq_or_lt_of_le hdem_hi with hdc | hdc_lt
    · have hchiLo0 : chiLo = 0 := (mul_eq_zero.mp hcsLo).resolve_left hd_pos.ne'
      have hchiHi_pos : 0 < chiHi :=
        lt_of_le_of_ne hhi fun h0 ↦ hne (by linarith)
      refine ⟨chiHi, hchiHi_pos, fun δ hδ ↦ ?_⟩
      have habs := abs_le.mp hδ
      refine ⟨0, chiHi - δ, le_rfl, by linarith, by linarith, mul_zero _, ?_⟩
      rw [hdc, sub_self, zero_mul]
    · have hchiLo0 : chiLo = 0 := (mul_eq_zero.mp hcsLo).resolve_left hd_pos.ne'
      have hchiHi0 : chiHi = 0 :=
        (mul_eq_zero.mp hcsHi).resolve_left (by linarith : loadCap - demand ≠ 0)
      exact False.elim (hne (by linarith))

private lemma exists_gen_shift_of_ne {genCap genCost prod price muLo muHi : ℝ}
    (hprod_lo : 0 ≤ prod) (hprod_hi : prod ≤ genCap)
    (hstat : genCost - muLo + muHi - price = 0)
    (hlo : 0 ≤ muLo) (hhi : 0 ≤ muHi)
    (hcsLo : prod * muLo = 0) (hcsHi : (genCap - prod) * muHi = 0)
    (hne : genCost ≠ price) :
    ∃ ε > 0, ∀ δ : ℝ, |δ| ≤ ε →
      ∃ muLo' muHi' : ℝ,
        0 ≤ muLo' ∧ 0 ≤ muHi' ∧
        genCost - muLo' + muHi' - (price + δ) = 0 ∧
        prod * muLo' = 0 ∧
        (genCap - prod) * muHi' = 0 := by
  rcases eq_or_lt_of_le hprod_lo with hp0 | hp_pos
  · rcases eq_or_lt_of_le hprod_hi with hpc | hpc_lt
    · refine ⟨1, zero_lt_one, fun δ _ ↦ ?_⟩
      by_cases hsign : 0 ≤ muLo - δ
      · refine ⟨muLo - δ, muHi, hsign, hhi, by linarith, ?_, ?_⟩
        · rw [← hp0, zero_mul]
        · rw [← hpc, sub_self, zero_mul]
      · refine ⟨muLo, muHi + δ, hlo, by linarith, by linarith, ?_, ?_⟩
        · rw [← hp0, zero_mul]
        · rw [← hpc, sub_self, zero_mul]
    · have hmuHi0 : muHi = 0 :=
        (mul_eq_zero.mp hcsHi).resolve_left (by linarith : genCap - prod ≠ 0)
      have hmuLo_pos : 0 < muLo :=
        lt_of_le_of_ne hlo fun h0 ↦ hne (by linarith)
      refine ⟨muLo, hmuLo_pos, fun δ hδ ↦ ?_⟩
      have habs := abs_le.mp hδ
      refine ⟨muLo - δ, 0, by linarith, le_rfl, by linarith, ?_, mul_zero _⟩
      rw [← hp0, zero_mul]
  · rcases eq_or_lt_of_le hprod_hi with hpc | hpc_lt
    · have hmuLo0 : muLo = 0 := (mul_eq_zero.mp hcsLo).resolve_left hp_pos.ne'
      have hmuHi_pos : 0 < muHi :=
        lt_of_le_of_ne hhi fun h0 ↦ hne (by linarith)
      refine ⟨muHi, hmuHi_pos, fun δ hδ ↦ ?_⟩
      have habs := abs_le.mp hδ
      refine ⟨0, muHi + δ, le_rfl, by linarith, by linarith, mul_zero _, ?_⟩
      rw [hpc, sub_self, zero_mul]
    · have hmuLo0 : muLo = 0 := (mul_eq_zero.mp hcsLo).resolve_left hp_pos.ne'
      have hmuHi0 : muHi = 0 :=
        (mul_eq_zero.mp hcsHi).resolve_left (by linarith : genCap - prod ≠ 0)
      exact False.elim (hne (by linarith))

private lemma exists_pos_forall_of_finset {ι : Type*} (s : Finset ι)
    {P : ι → ℝ → Prop} (hP : ∀ i ∈ s, ∃ ε > 0, ∀ δ : ℝ, |δ| ≤ ε → P i δ) :
    ∃ ε > 0, ∀ δ : ℝ, |δ| ≤ ε → ∀ i ∈ s, P i δ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, fun _ _ _ hi ↦ False.elim (Finset.notMem_empty _ hi)⟩
  | @insert a s' _ ih =>
    obtain ⟨ε₁, hε₁, h1⟩ := hP a (Finset.mem_insert_self a s')
    obtain ⟨ε₂, hε₂, h2⟩ := ih fun i hi ↦ hP i (Finset.mem_insert_of_mem hi)
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun δ hδ i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact h1 δ (hδ.trans (min_le_left _ _))
    · exact h2 δ (hδ.trans (min_le_right _ _)) i hi'

private lemma exists_unit_multipliers_shift {G L : Type*} [Finite G] [Finite L] {K : ℕ}
    (M : EnergyMarket G L K) (x : MarketDispatch G L K)
    (hp_bounds : IsUnitBounded M x)
    (price : Fin K → ℝ) (muLo muHi : G → Fin K → ℝ) (chiLo chiHi : L → Fin K → ℝ)
    (hgenStat : ∀ g t, M.genCost g t - muLo g t + muHi g t - price t = 0)
    (hloadStat : ∀ l t, -M.loadUtil l t - chiLo l t + chiHi l t + price t = 0)
    (hmu_nn : ∀ g t, 0 ≤ muLo g t ∧ 0 ≤ muHi g t)
    (hchi_nn : ∀ l t, 0 ≤ chiLo l t ∧ 0 ≤ chiHi l t)
    (hcs_pLo : ∀ g t, x.prod g t * muLo g t = 0)
    (hcs_pHi : ∀ g t, (M.genCap g t - x.prod g t) * muHi g t = 0)
    (hcs_dLo : ∀ l t, x.demand l t * chiLo l t = 0)
    (hcs_dHi : ∀ l t, (M.loadCap l t - x.demand l t) * chiHi l t = 0)
    (S : Fin K → Prop) [DecidablePred S]
    (hno_bid : ∀ t, S t → (∀ l, M.loadUtil l t ≠ price t) ∧ (∀ g, M.genCost g t ≠ price t)) :
    ∃ ε > 0, ∀ δ : ℝ, |δ| ≤ ε →
      ∃ (muLo' muHi' : G → Fin K → ℝ) (chiLo' chiHi' : L → Fin K → ℝ),
        (∀ g t, M.genCost g t - muLo' g t + muHi' g t -
          (price t + if S t then δ else 0) = 0) ∧
        (∀ l t, -M.loadUtil l t - chiLo' l t + chiHi' l t +
          (price t + if S t then δ else 0) = 0) ∧
        (∀ g t, 0 ≤ muLo' g t ∧ 0 ≤ muHi' g t) ∧
        (∀ l t, 0 ≤ chiLo' l t ∧ 0 ≤ chiHi' l t) ∧
        (∀ g t, x.prod g t * muLo' g t = 0) ∧
        (∀ g t, (M.genCap g t - x.prod g t) * muHi' g t = 0) ∧
        (∀ l t, x.demand l t * chiLo' l t = 0) ∧
        (∀ l t, (M.loadCap l t - x.demand l t) * chiHi' l t = 0) := by
  classical
  rcases nonempty_fintype G with ⟨_⟩
  rcases nonempty_fintype L with ⟨_⟩
  let Pg : G × Fin K → ℝ → Prop := fun gt δ ↦
    ∃ mLo mHi : ℝ,
      0 ≤ mLo ∧ 0 ≤ mHi ∧
      M.genCost gt.1 gt.2 - mLo + mHi -
        (price gt.2 + if S gt.2 then δ else 0) = 0 ∧
      x.prod gt.1 gt.2 * mLo = 0 ∧
      (M.genCap gt.1 gt.2 - x.prod gt.1 gt.2) * mHi = 0
  have hg_all : ∃ εg > 0, ∀ δ : ℝ, |δ| ≤ εg → ∀ gt : G × Fin K, Pg gt δ := by
    obtain ⟨εg, hεg, h⟩ := exists_pos_forall_of_finset (P := Pg)
      (Finset.univ : Finset (G × Fin K))
      (fun gt _ ↦ by
        by_cases htS : S gt.2
        · obtain ⟨ε, hε, hshift⟩ := exists_gen_shift_of_ne
            (hp_bounds.prod_nonneg gt.1 gt.2) (hp_bounds.prod_le gt.1 gt.2)
            (hgenStat gt.1 gt.2) (hmu_nn gt.1 gt.2).1 (hmu_nn gt.1 gt.2).2
            (hcs_pLo gt.1 gt.2) (hcs_pHi gt.1 gt.2) ((hno_bid gt.2 htS).2 gt.1)
          refine ⟨ε, hε, fun δ hδ ↦ ?_⟩
          dsimp only [Pg]; simp only [htS, ↓reduceIte]
          exact hshift δ hδ
        · refine ⟨1, zero_lt_one, fun _ _ ↦ ?_⟩
          dsimp only [Pg]; simp only [htS, ↓reduceIte, add_zero]
          exact ⟨muLo gt.1 gt.2, muHi gt.1 gt.2,
            (hmu_nn gt.1 gt.2).1, (hmu_nn gt.1 gt.2).2,
            hgenStat gt.1 gt.2, hcs_pLo gt.1 gt.2, hcs_pHi gt.1 gt.2⟩)
    exact ⟨εg, hεg, fun δ hδ gt ↦ h δ hδ gt (Finset.mem_univ gt)⟩
  let Pl : L × Fin K → ℝ → Prop := fun lt δ ↦
    ∃ cLo cHi : ℝ,
      0 ≤ cLo ∧ 0 ≤ cHi ∧
      -M.loadUtil lt.1 lt.2 - cLo + cHi +
        (price lt.2 + if S lt.2 then δ else 0) = 0 ∧
      x.demand lt.1 lt.2 * cLo = 0 ∧
      (M.loadCap lt.1 lt.2 - x.demand lt.1 lt.2) * cHi = 0
  have hl_all : ∃ εl > 0, ∀ δ : ℝ, |δ| ≤ εl → ∀ lt : L × Fin K, Pl lt δ := by
    obtain ⟨εl, hεl, h⟩ := exists_pos_forall_of_finset (P := Pl)
      (Finset.univ : Finset (L × Fin K))
      (fun lt _ ↦ by
        by_cases htS : S lt.2
        · obtain ⟨ε, hε, hshift⟩ := exists_load_shift_of_ne
            (hp_bounds.demand_nonneg lt.1 lt.2) (hp_bounds.demand_le lt.1 lt.2)
            (hloadStat lt.1 lt.2) (hchi_nn lt.1 lt.2).1 (hchi_nn lt.1 lt.2).2
            (hcs_dLo lt.1 lt.2) (hcs_dHi lt.1 lt.2) ((hno_bid lt.2 htS).1 lt.1)
          refine ⟨ε, hε, fun δ hδ ↦ ?_⟩
          dsimp only [Pl]; simp only [htS, ↓reduceIte]
          exact hshift δ hδ
        · refine ⟨1, zero_lt_one, fun _ _ ↦ ?_⟩
          dsimp only [Pl]; simp only [htS, ↓reduceIte, add_zero]
          exact ⟨chiLo lt.1 lt.2, chiHi lt.1 lt.2,
            (hchi_nn lt.1 lt.2).1, (hchi_nn lt.1 lt.2).2,
            hloadStat lt.1 lt.2, hcs_dLo lt.1 lt.2, hcs_dHi lt.1 lt.2⟩)
    exact ⟨εl, hεl, fun δ hδ lt ↦ h δ hδ lt (Finset.mem_univ lt)⟩
  obtain ⟨εg, hεg, hg⟩ := hg_all
  obtain ⟨εl, hεl, hl⟩ := hl_all
  refine ⟨min εg εl, lt_min hεg hεl, fun δ hδ ↦ ?_⟩
  have hgδ := hg δ (hδ.trans (min_le_left _ _))
  have hlδ := hl δ (hδ.trans (min_le_right _ _))
  refine ⟨fun g t ↦ (hgδ (g, t)).choose,
    fun g t ↦ (hgδ (g, t)).choose_spec.choose,
    fun l t ↦ (hlδ (l, t)).choose,
    fun l t ↦ (hlδ (l, t)).choose_spec.choose,
    fun g t ↦ ?_, fun l t ↦ ?_,
    fun g t ↦ ⟨(hgδ (g, t)).choose_spec.choose_spec.1,
      (hgδ (g, t)).choose_spec.choose_spec.2.1⟩,
    fun l t ↦ ⟨(hlδ (l, t)).choose_spec.choose_spec.1,
      (hlδ (l, t)).choose_spec.choose_spec.2.1⟩,
    fun g t ↦ (hgδ (g, t)).choose_spec.choose_spec.2.2.2.1,
    fun g t ↦ (hgδ (g, t)).choose_spec.choose_spec.2.2.2.2,
    fun l t ↦ (hlδ (l, t)).choose_spec.choose_spec.2.2.2.1,
    fun l t ↦ (hlδ (l, t)).choose_spec.choose_spec.2.2.2.2⟩
  · convert (hgδ (g, t)).choose_spec.choose_spec.2.2.1
  · convert (hlδ (l, t)).choose_spec.choose_spec.2.2.1

private lemma exists_freeKKT_shift_Iic {G L : Type*} [Fintype G] [Fintype L] {K : ℕ}
    {M : EnergyMarket G L K} {x : MarketDispatch G L K} {ζ : FreeMarketDual G L K}
    (hkkt : IsFreeKKT M x ζ) {kmax : Fin K} (hkmax : (kmax : ℕ) + 1 < K)
    (hne_next : ζ.price kmax ≠ ζ.price ⟨kmax.1 + 1, hkmax⟩)
    (hno_bid : ∀ k : Fin K, k ≤ kmax →
      (∀ l, M.loadUtil l k ≠ ζ.price k) ∧ (∀ g, M.genCost g k ≠ ζ.price k)) :
    ∃ ε > 0, ∀ δ : ℝ, |δ| ≤ ε →
      ∃ ζ' : FreeMarketDual G L K,
        IsFreeKKT M x ζ' ∧
        ∀ k : Fin K, ζ'.rho k = ζ.rho k + if k ≤ kmax then δ else 0 := by
  have hd := hkkt.to_isFreeDualFeasible
  have hcs := hkkt.to_isFreeCompSlack
  let knext : Fin K := ⟨kmax.1 + 1, hkmax⟩
  obtain ⟨εu, hεu, hu⟩ := exists_unit_multipliers_shift M x
    hkkt.to_isFreePrimalFeasible.to_isUnitBounded ζ.price ζ.muLo ζ.muHi ζ.chiLo ζ.chiHi
    hd.genStat hd.loadStat
    (fun g t ↦ ⟨hd.muLo_nonneg g t, hd.muHi_nonneg g t⟩)
    (fun l t ↦ ⟨hd.chiLo_nonneg l t, hd.chiHi_nonneg l t⟩)
    hcs.prod_muLo hcs.genCap_sub_prod_muHi hcs.demand_chiLo hcs.loadCap_sub_demand_chiHi
    (fun k ↦ k ≤ kmax) hno_bid
  have hlink_kmax := hd.timelink (t := kmax) (t' := knext) rfl
  rw [hd.rho_eq_price kmax, hd.rho_eq_price knext] at hlink_kmax
  rcases lt_or_gt_of_ne hne_next with hlt | hgt
  · have hnuHi_pos : 0 < ζ.nuHi kmax := by linarith [hd.nuLo_nonneg kmax]
    have he_cap : x.energy kmax = M.storageCap :=
      (hkkt.energy_eq_of_price_ne (t' := knext) rfl).2 hlt
    refine ⟨min εu (ζ.nuHi kmax), lt_min hεu hnuHi_pos, fun δ hδ ↦ ?_⟩
    obtain ⟨muLo', muHi', chiLo', chiHi', hgs, hls, hmu_nn, hchi_nn, hpLo, hpHi, hdLo, hdHi⟩ :=
      hu δ (hδ.trans (min_le_left _ _))
    have hδ_nu := abs_le.mp (hδ.trans (min_le_right _ _))
    let ζ' : FreeMarketDual G L K :=
      { price := fun k ↦ ζ.price k + if k ≤ kmax then δ else 0
        muLo := muLo', muHi := muHi', chiLo := chiLo', chiHi := chiHi'
        rho := fun k ↦ ζ.rho k + if k ≤ kmax then δ else 0
        nuLo := ζ.nuLo
        nuHi := fun k ↦ if k = kmax then ζ.nuHi k - δ else ζ.nuHi k }
    refine ⟨ζ', isFreeKKT_iff.mpr ⟨hkkt.to_isFreePrimalFeasible,
      isFreeDualFeasible_iff.mpr ⟨fun g t ↦ by simpa [ζ'] using hgs g t,
        fun l t ↦ by simpa [ζ'] using hls l t,
        fun k ↦ by dsimp [ζ']; have := hd.rho_eq_price k; linarith,
        fun k k' hkk' ↦ ?_, fun k hlast ↦ ?_, hmu_nn, hchi_nn, fun k ↦ ?_⟩,
      isFreeCompSlack_iff.mpr ⟨hpLo, hpHi, hdLo, hdHi, hcs.energy_nuLo, fun k ↦ ?_⟩⟩,
      fun _ ↦ rfl⟩
    · dsimp [ζ']
      by_cases hk : k = kmax
      · have hk'_eq : k' = knext := Fin.ext (by rw [hkk', hk])
        have hnot : ¬(knext ≤ kmax) := not_le.mpr (Fin.lt_def.mpr (by dsimp [knext]; omega))
        rw [hk, hk'_eq]
        simp only [le_rfl, ↓reduceIte, hnot]
        linarith [hd.timelink (t := kmax) (t' := knext) rfl]
      · have hk_val : (k : ℕ) ≠ (kmax : ℕ) := fun hv ↦ hk (Fin.ext hv)
        have hiff : k ≤ kmax ↔ k' ≤ kmax := by simp only [Fin.le_def]; omega
        simp only [hk, ↓reduceIte, hiff]
        linarith [hd.timelink hkk']
    · dsimp [ζ']
      have hne_k : k ≠ kmax := fun hk ↦ by rw [hk] at hlast; omega
      have hnot : ¬(k ≤ kmax) := not_le.mpr (Fin.lt_def.mpr (by omega))
      simp only [hne_k, hnot, ↓reduceIte, add_zero]
      exact hd.timelinkLast hlast
    · dsimp [ζ']; split_ifs with hk
      · rw [hk]; exact ⟨hd.nuLo_nonneg kmax, by linarith⟩
      · exact ⟨hd.nuLo_nonneg k, hd.nuHi_nonneg k⟩
    · dsimp [ζ']; split_ifs with hk
      · rw [hk, he_cap, sub_self, zero_mul]
      · exact hcs.storageCap_sub_energy_nuHi k
  · have hnuLo_pos : 0 < ζ.nuLo kmax := by linarith [hd.nuHi_nonneg kmax]
    have he_zero : x.energy kmax = 0 :=
      (hkkt.energy_eq_of_price_ne (t' := knext) rfl).1 hgt
    refine ⟨min εu (ζ.nuLo kmax), lt_min hεu hnuLo_pos, fun δ hδ ↦ ?_⟩
    obtain ⟨muLo', muHi', chiLo', chiHi', hgs, hls, hmu_nn, hchi_nn, hpLo, hpHi, hdLo, hdHi⟩ :=
      hu δ (hδ.trans (min_le_left _ _))
    have hδ_nu := abs_le.mp (hδ.trans (min_le_right _ _))
    let ζ' : FreeMarketDual G L K :=
      { price := fun k ↦ ζ.price k + if k ≤ kmax then δ else 0
        muLo := muLo', muHi := muHi', chiLo := chiLo', chiHi := chiHi'
        rho := fun k ↦ ζ.rho k + if k ≤ kmax then δ else 0
        nuLo := fun k ↦ if k = kmax then ζ.nuLo k + δ else ζ.nuLo k
        nuHi := ζ.nuHi }
    refine ⟨ζ', isFreeKKT_iff.mpr ⟨hkkt.to_isFreePrimalFeasible,
      isFreeDualFeasible_iff.mpr ⟨fun g t ↦ by simpa [ζ'] using hgs g t,
        fun l t ↦ by simpa [ζ'] using hls l t,
        fun k ↦ by dsimp [ζ']; have := hd.rho_eq_price k; linarith,
        fun k k' hkk' ↦ ?_, fun k hlast ↦ ?_, hmu_nn, hchi_nn, fun k ↦ ?_⟩,
      isFreeCompSlack_iff.mpr ⟨hpLo, hpHi, hdLo, hdHi, fun k ↦ ?_,
        hcs.storageCap_sub_energy_nuHi⟩⟩,
      fun _ ↦ rfl⟩
    · dsimp [ζ']
      by_cases hk : k = kmax
      · have hk'_eq : k' = knext := Fin.ext (by rw [hkk', hk])
        have hnot : ¬(knext ≤ kmax) := not_le.mpr (Fin.lt_def.mpr (by dsimp [knext]; omega))
        rw [hk, hk'_eq]
        simp only [le_rfl, ↓reduceIte, hnot]
        linarith [hd.timelink (t := kmax) (t' := knext) rfl]
      · have hk_val : (k : ℕ) ≠ (kmax : ℕ) := fun hv ↦ hk (Fin.ext hv)
        have hiff : k ≤ kmax ↔ k' ≤ kmax := by simp only [Fin.le_def]; omega
        simp only [hk, ↓reduceIte, hiff]
        linarith [hd.timelink hkk']
    · dsimp [ζ']
      have hne_k : k ≠ kmax := fun hk ↦ by rw [hk] at hlast; omega
      have hnot : ¬(k ≤ kmax) := not_le.mpr (Fin.lt_def.mpr (by omega))
      simp only [hne_k, hnot, ↓reduceIte, add_zero]
      exact hd.timelinkLast hlast
    · dsimp [ζ']; split_ifs with hk
      · rw [hk]; exact ⟨by linarith, hd.nuHi_nonneg kmax⟩
      · exact ⟨hd.nuLo_nonneg k, hd.nuHi_nonneg k⟩
    · dsimp [ζ']; split_ifs with hk
      · rw [hk, he_zero, zero_mul]
      · exact hcs.energy_nuLo k

private lemma exists_constrainedKKT_shift_Ici {G L : Type*} [Fintype G] [Fintype L] {H : ℕ}
    {M : EnergyMarket G L H} {endEnergy : ℝ} {x : MarketDispatch G L H}
    {ζ : ConstrainedMarketDual G L H} (hkkt : IsConstrainedKKT M endEnergy x ζ)
    {kmin : Fin H}
    (hne_prev : ∀ prev : Fin H, (prev : ℕ) + 1 = (kmin : ℕ) → ζ.price prev ≠ ζ.price kmin)
    (hno_bid : ∀ k : Fin H, kmin ≤ k →
      (∀ l, M.loadUtil l k ≠ ζ.price k) ∧ (∀ g, M.genCost g k ≠ ζ.price k)) :
    ∃ ε > 0, ∀ δ : ℝ, |δ| ≤ ε →
      ∃ ζ' : ConstrainedMarketDual G L H,
        IsConstrainedKKT M endEnergy x ζ' ∧
        ∀ k : Fin H, ζ'.rho k = ζ.rho k + if kmin ≤ k then δ else 0 := by
  have hd := hkkt.to_isConstrainedDualFeasible
  have hcs := hkkt.to_isConstrainedCompSlack
  obtain ⟨εu, hεu, hu⟩ := exists_unit_multipliers_shift M x
    hkkt.to_isConstrainedPrimalFeasible.to_isUnitBounded ζ.price ζ.muLo ζ.muHi ζ.chiLo ζ.chiHi
    hd.genStat hd.loadStat
    (fun g t ↦ ⟨hd.muLo_nonneg g t, hd.muHi_nonneg g t⟩)
    (fun l t ↦ ⟨hd.chiLo_nonneg l t, hd.chiHi_nonneg l t⟩)
    hcs.prod_muLo hcs.genCap_sub_prod_muHi hcs.demand_chiLo hcs.loadCap_sub_demand_chiHi
    (fun k ↦ kmin ≤ k) hno_bid
  rcases Nat.eq_zero_or_pos (kmin : ℕ) with hk0 | hk_pos
  · refine ⟨εu, hεu, fun δ hδ ↦ ?_⟩
    obtain ⟨muLo', muHi', chiLo', chiHi', hgs, hls, hmu_nn, hchi_nn, hpLo, hpHi, hdLo, hdHi⟩ :=
      hu δ hδ
    have hle_all : ∀ k : Fin H, kmin ≤ k := fun k ↦ Fin.le_def.mpr (by omega)
    let ζ' : ConstrainedMarketDual G L H :=
      { price := fun k ↦ ζ.price k + if kmin ≤ k then δ else 0
        muLo := muLo', muHi := muHi', chiLo := chiLo', chiHi := chiHi'
        rho := fun k ↦ ζ.rho k + if kmin ≤ k then δ else 0
        nuLo := ζ.nuLo, nuHi := ζ.nuHi, xi := ζ.xi + δ }
    refine ⟨ζ', isConstrainedKKT_iff.mpr ⟨hkkt.to_isConstrainedPrimalFeasible,
      isConstrainedDualFeasible_iff.mpr ⟨fun g t ↦ by simpa [ζ'] using hgs g t,
        fun l t ↦ by simpa [ζ'] using hls l t,
        fun k ↦ by dsimp [ζ']; have := hd.rho_eq_price k; linarith,
        fun k k' hkk' ↦ by
          dsimp [ζ']; simp only [hle_all k, hle_all k', ↓reduceIte]
          linarith [hd.timelink hkk'],
        fun k hlast ↦ by
          dsimp [ζ']; simp only [hle_all k, ↓reduceIte]
          linarith [hd.timelinkLast hlast],
        hmu_nn, hchi_nn, fun k ↦ ⟨hd.nuLo_nonneg k, hd.nuHi_nonneg k⟩⟩,
      isConstrainedCompSlack_iff.mpr (isFreeCompSlack_iff.mpr ?_)⟩, fun _ ↦ rfl⟩
    simp only [ConstrainedMarketDual.toFreeDual_muLo, ConstrainedMarketDual.toFreeDual_muHi,
      ConstrainedMarketDual.toFreeDual_chiLo, ConstrainedMarketDual.toFreeDual_chiHi,
      ConstrainedMarketDual.toFreeDual_nuLo, ConstrainedMarketDual.toFreeDual_nuHi]
    exact ⟨hpLo, hpHi, hdLo, hdHi, hcs.energy_nuLo, hcs.storageCap_sub_energy_nuHi⟩
  · let kprev : Fin H := ⟨kmin.1 - 1, by omega⟩
    have hprev_succ : (kmin : ℕ) = (kprev : ℕ) + 1 := by dsimp [kprev]; omega
    have hlink_prev := hd.timelink (t := kprev) (t' := kmin) hprev_succ
    rw [hd.rho_eq_price kprev, hd.rho_eq_price kmin] at hlink_prev
    rcases lt_or_gt_of_ne (hne_prev kprev hprev_succ.symm) with hlt | hgt
    · have hnuHi_pos : 0 < ζ.nuHi kprev := by linarith [hd.nuLo_nonneg kprev]
      have he_cap : x.energy kprev = M.storageCap :=
        (hkkt.energy_eq_of_price_ne (t' := kmin) hprev_succ).2 hlt
      refine ⟨min εu (ζ.nuHi kprev), lt_min hεu hnuHi_pos, fun δ hδ ↦ ?_⟩
      obtain ⟨muLo', muHi', chiLo', chiHi', hgs, hls, hmu_nn, hchi_nn, hpLo, hpHi, hdLo, hdHi⟩ :=
        hu δ (hδ.trans (min_le_left _ _))
      have hδ_nu := abs_le.mp (hδ.trans (min_le_right _ _))
      let ζ' : ConstrainedMarketDual G L H :=
        { price := fun k ↦ ζ.price k + if kmin ≤ k then δ else 0
          muLo := muLo', muHi := muHi', chiLo := chiLo', chiHi := chiHi'
          rho := fun k ↦ ζ.rho k + if kmin ≤ k then δ else 0
          nuLo := ζ.nuLo
          nuHi := fun k ↦ if k = kprev then ζ.nuHi k + δ else ζ.nuHi k
          xi := ζ.xi + δ }
      refine ⟨ζ', isConstrainedKKT_iff.mpr ⟨hkkt.to_isConstrainedPrimalFeasible,
        isConstrainedDualFeasible_iff.mpr ⟨fun g t ↦ by simpa [ζ'] using hgs g t,
          fun l t ↦ by simpa [ζ'] using hls l t,
          fun k ↦ by dsimp [ζ']; have := hd.rho_eq_price k; linarith,
          fun k k' hkk' ↦ ?_, fun k hlast ↦ ?_, hmu_nn, hchi_nn, fun k ↦ ?_⟩,
        isConstrainedCompSlack_iff.mpr (isFreeCompSlack_iff.mpr ?_)⟩, fun _ ↦ rfl⟩
      · dsimp [ζ']
        by_cases hk : k = kprev
        · have hk'_eq : k' = kmin := Fin.ext (by rw [hkk', hk]; exact hprev_succ.symm)
          have hnot : ¬(kmin ≤ kprev) := not_le.mpr (Fin.lt_def.mpr (by dsimp [kprev]; omega))
          rw [hk, hk'_eq]
          simp only [le_rfl, ↓reduceIte, hnot]
          linarith [hd.timelink (t := kprev) (t' := kmin) hprev_succ]
        · have hk_val : (k : ℕ) ≠ (kprev : ℕ) := fun hv ↦ hk (Fin.ext hv)
          have hiff : kmin ≤ k ↔ kmin ≤ k' := by
            simp only [Fin.le_def]; dsimp [kprev] at hk_val; omega
          simp only [hk, ↓reduceIte, hiff]
          linarith [hd.timelink hkk']
      · dsimp [ζ']
        have hne_k : k ≠ kprev := fun hk ↦ by rw [hk] at hlast; dsimp [kprev] at hlast; omega
        have hle_k : kmin ≤ k := Fin.le_def.mpr (by omega)
        simp only [hne_k, hle_k, ↓reduceIte]
        linarith [hd.timelinkLast hlast]
      · dsimp [ζ']; split_ifs with hk
        · rw [hk]; exact ⟨hd.nuLo_nonneg kprev, by linarith⟩
        · exact ⟨hd.nuLo_nonneg k, hd.nuHi_nonneg k⟩
      · simp only [ConstrainedMarketDual.toFreeDual_muLo, ConstrainedMarketDual.toFreeDual_muHi,
          ConstrainedMarketDual.toFreeDual_chiLo, ConstrainedMarketDual.toFreeDual_chiHi,
          ConstrainedMarketDual.toFreeDual_nuLo, ConstrainedMarketDual.toFreeDual_nuHi]
        refine ⟨hpLo, hpHi, hdLo, hdHi, hcs.energy_nuLo, fun k ↦ ?_⟩
        dsimp [ζ']; split_ifs with hk
        · rw [hk, he_cap, sub_self, zero_mul]
        · exact hcs.storageCap_sub_energy_nuHi k
    · have hnuLo_pos : 0 < ζ.nuLo kprev := by linarith [hd.nuHi_nonneg kprev]
      have he_zero : x.energy kprev = 0 :=
        (hkkt.energy_eq_of_price_ne (t' := kmin) hprev_succ).1 hgt
      refine ⟨min εu (ζ.nuLo kprev), lt_min hεu hnuLo_pos, fun δ hδ ↦ ?_⟩
      obtain ⟨muLo', muHi', chiLo', chiHi', hgs, hls, hmu_nn, hchi_nn, hpLo, hpHi, hdLo, hdHi⟩ :=
        hu δ (hδ.trans (min_le_left _ _))
      have hδ_nu := abs_le.mp (hδ.trans (min_le_right _ _))
      let ζ' : ConstrainedMarketDual G L H :=
        { price := fun k ↦ ζ.price k + if kmin ≤ k then δ else 0
          muLo := muLo', muHi := muHi', chiLo := chiLo', chiHi := chiHi'
          rho := fun k ↦ ζ.rho k + if kmin ≤ k then δ else 0
          nuLo := fun k ↦ if k = kprev then ζ.nuLo k - δ else ζ.nuLo k
          nuHi := ζ.nuHi
          xi := ζ.xi + δ }
      refine ⟨ζ', isConstrainedKKT_iff.mpr ⟨hkkt.to_isConstrainedPrimalFeasible,
        isConstrainedDualFeasible_iff.mpr ⟨fun g t ↦ by simpa [ζ'] using hgs g t,
          fun l t ↦ by simpa [ζ'] using hls l t,
          fun k ↦ by dsimp [ζ']; have := hd.rho_eq_price k; linarith,
          fun k k' hkk' ↦ ?_, fun k hlast ↦ ?_, hmu_nn, hchi_nn, fun k ↦ ?_⟩,
        isConstrainedCompSlack_iff.mpr (isFreeCompSlack_iff.mpr ?_)⟩, fun _ ↦ rfl⟩
      · dsimp [ζ']
        by_cases hk : k = kprev
        · have hk'_eq : k' = kmin := Fin.ext (by rw [hkk', hk]; exact hprev_succ.symm)
          have hnot : ¬(kmin ≤ kprev) := not_le.mpr (Fin.lt_def.mpr (by dsimp [kprev]; omega))
          rw [hk, hk'_eq]
          simp only [le_rfl, ↓reduceIte, hnot]
          linarith [hd.timelink (t := kprev) (t' := kmin) hprev_succ]
        · have hk_val : (k : ℕ) ≠ (kprev : ℕ) := fun hv ↦ hk (Fin.ext hv)
          have hiff : kmin ≤ k ↔ kmin ≤ k' := by
            simp only [Fin.le_def]; dsimp [kprev] at hk_val; omega
          simp only [hk, ↓reduceIte, hiff]
          linarith [hd.timelink hkk']
      · dsimp [ζ']
        have hne_k : k ≠ kprev := fun hk ↦ by rw [hk] at hlast; dsimp [kprev] at hlast; omega
        have hle_k : kmin ≤ k := Fin.le_def.mpr (by omega)
        simp only [hne_k, hle_k, ↓reduceIte]
        linarith [hd.timelinkLast hlast]
      · dsimp [ζ']; split_ifs with hk
        · rw [hk]; exact ⟨by linarith, hd.nuHi_nonneg kprev⟩
        · exact ⟨hd.nuLo_nonneg k, hd.nuHi_nonneg k⟩
      · simp only [ConstrainedMarketDual.toFreeDual_muLo, ConstrainedMarketDual.toFreeDual_muHi,
          ConstrainedMarketDual.toFreeDual_chiLo, ConstrainedMarketDual.toFreeDual_chiHi,
          ConstrainedMarketDual.toFreeDual_nuLo, ConstrainedMarketDual.toFreeDual_nuHi]
        refine ⟨hpLo, hpHi, hdLo, hdHi, fun k ↦ ?_, hcs.storageCap_sub_energy_nuHi⟩
        dsimp [ζ']; split_ifs with hk
        · rw [hk, he_zero, zero_mul]
        · exact hcs.energy_nuLo k

end MultiplierShifts

/-! ### Theorem 1: Existence of weak duals and loss of dispatch support -/

section Theorem1
variable {G L : Type*} {T : ℕ}

private lemma exists_half_without_bid
    {M : EnergyMarket G L T} {H : ℕ} (_hH : 0 < H) (_hHT : H < T)
    (huniq : AreBidsUnique M) (c : ℝ) :
    (∀ t : Fin T, H ≤ (t : ℕ) →
      (∀ l, M.loadUtil l t ≠ c) ∧ (∀ g, M.genCost g t ≠ c)) ∨
    (∀ t : Fin T, (t : ℕ) < H →
      (∀ l, M.loadUtil l t ≠ c) ∧ (∀ g, M.genCost g t ≠ c)) := by
  by_cases h2 : ∀ t : Fin T, H ≤ (t : ℕ) →
      (∀ l, M.loadUtil l t ≠ c) ∧ (∀ g, M.genCost g t ≠ c)
  · exact Or.inl h2
  · right
    push Not at h2
    obtain ⟨t₂, ht₂_ge, hbad₂⟩ := h2
    intro t₁ ht₁_lt
    have ht_ne : t₁ ≠ t₂ := fun heq ↦ by subst heq; omega
    by_cases hl : ∃ l₂, M.loadUtil l₂ t₂ = c
    · obtain ⟨l₂, hl₂⟩ := hl
      exact ⟨fun l₁ h₁ ↦ ht_ne (huniq.loadUtil_inj (h₁.trans hl₂.symm)).2,
        fun g₁ h₁ ↦ huniq.loadUtil_ne_genCost l₂ t₂ g₁ t₁ (hl₂.trans h₁.symm)⟩
    · obtain ⟨g₂, hg₂⟩ := hbad₂ (fun l₂ h ↦ hl ⟨l₂, h⟩)
      exact ⟨fun l₁ h₁ ↦ huniq.loadUtil_ne_genCost l₁ t₁ g₂ t₂ (h₁.trans hg₂.symm),
        fun g₁ h₁ ↦ ht_ne (huniq.genCost_inj (h₁.trans hg₂.symm)).2⟩

/-- **Theorem 1**: Under bid uniqueness, if a full-horizon KKT solution
`(xStar, ζStar)` satisfies `ρ_H^* = ρ_{H+1}^*` (`0 < H < T`) and `H + 1` and `T` lie in different
time zones, then the split-horizon problem with perfect foresight `endEnergy = xStar.energy (H - 1)`
admits a weak dual solution `ζ'`. -/
theorem theorem1_exists_weakDual [Fintype G] [Fintype L]
    {M : EnergyMarket G L T} {H : ℕ} (hH : 0 < H) (hHT : H < T)
    (huniq : AreBidsUnique M) {xStar : MarketDispatch G L T} {ζStar : FreeMarketDual G L T}
    (hkkt : IsFreeKKT M xStar ζStar)
    (hdiff : (⟨T - 1, Nat.sub_lt (Nat.lt_trans hH hHT) Nat.one_pos⟩ : Fin T) ∉
      timeZoneOf ζStar.price ⟨H, hHT⟩)
    (hrho : ζStar.rho ⟨H - 1, lt_trans (Nat.sub_lt hH Nat.one_pos) hHT⟩ =
      ζStar.rho ⟨H, hHT⟩) :
    ∃ ζ' : SplitMarketDual G L H T,
      IsSplitKKT M H (le_of_lt hHT)
        (xStar.energy ⟨H - 1, lt_trans (Nat.sub_lt hH Nat.one_pos) hHT⟩) xStar ζ' ∧
        IsWeakDual M H hH hHT xStar ζ' := by
  let tH : Fin T := ⟨H - 1, lt_trans (Nat.sub_lt hH Nat.one_pos) hHT⟩
  let tH1 : Fin T := ⟨H, hHT⟩
  let tLast : Fin T := ⟨T - 1, Nat.sub_lt (Nat.lt_trans hH hHT) Nat.one_pos⟩
  have hd := hkkt.to_isFreeDualFeasible
  have hp_eq : ζStar.price tH = ζStar.price tH1 := by
    rw [← hd.rho_eq_price tH, ← hd.rho_eq_price tH1]; exact hrho
  have htH_mem : tH ∈ timeZoneOf ζStar.price tH1 := by
    rw [mem_timeZoneOf_iff]
    intro u hu₁ hu₂
    have hmin : min tH1 tH = tH := min_eq_right (Fin.le_def.mpr (by dsimp [tH, tH1]; omega))
    have hmax : max tH1 tH = tH1 := max_eq_left (Fin.le_def.mpr (by dsimp [tH, tH1]; omega))
    rw [hmin] at hu₁; rw [hmax] at hu₂
    have hu₁' : (tH : ℕ) ≤ (u : ℕ) := Fin.le_def.mp hu₁
    have hu₂' : (u : ℕ) ≤ (tH1 : ℕ) := Fin.le_def.mp hu₂
    have hu_cases : u = tH ∨ u = tH1 := by
      rcases eq_or_lt_of_le hu₁' with h0 | hlt
      · exact Or.inl (Fin.ext h0.symm)
      · exact Or.inr (Fin.ext (by dsimp [tH, tH1] at hlt hu₂' ⊢; omega))
    rcases hu_cases with rfl | rfl
    · exact hp_eq
    · rfl
  rcases isTimeZone_iff_exists_Icc.mp (isTimeZone_timeZoneOf ζStar.price tH1) with
    ⟨z₀, z₁, c, hle_z, hIcc, hc, hprev, hnext⟩
  have htH_Icc : tH ∈ Set.Icc z₀ z₁ := hIcc ▸ htH_mem
  have htH1_Icc : tH1 ∈ Set.Icc z₀ z₁ := hIcc ▸ mem_timeZoneOf_self ζStar.price tH1
  have htLast_nIcc : tLast ∉ Set.Icc z₀ z₁ := hIcc ▸ hdiff
  have hz₁_lt_last : z₁ < tLast := by
    by_contra hge
    exact htLast_nIcc ⟨htH1_Icc.1.trans (Fin.le_def.mpr (by dsimp [tH1, tLast]; omega)),
      not_lt.mp hge⟩
  have hz₁_lt : (z₁ : ℕ) < T - 1 := Fin.lt_def.mp hz₁_lt_last
  have htH1_le : H ≤ (z₁ : ℕ) := Fin.le_def.mp htH1_Icc.2
  have hsplit_kkt0 := lemma2_admit_dual hH hHT hkkt
  have he_bounds : 0 ≤ xStar.energy tH ∧ xStar.energy tH ≤ M.storageCap := by
    simpa using (isFreeStorageFeasible_iff.mp
      hkkt.to_isFreePrimalFeasible.to_isFreeStorageFeasible).1 tH
  rcases exists_half_without_bid hH hHT huniq c with hno2 | hno1
  · let kmax : Fin (T - H) := ⟨(z₁ : ℕ) - H, by omega⟩
    have hkmax_lt : (kmax : ℕ) + 1 < T - H := by dsimp [kmax]; omega
    have hprice_kmax : (day2DualOfFull ζStar H).price kmax = c := by
      rw [day2DualOfFull_price]
      have hmem : (⟨H + (kmax : ℕ), by omega⟩ : Fin T) ∈ Set.Icc z₀ z₁ := by
        have heq : (⟨H + (kmax : ℕ), by omega⟩ : Fin T) = z₁ := by
          ext; dsimp [kmax]; omega
        rw [heq]; exact ⟨hle_z, le_rfl⟩
      exact hc _ (hIcc ▸ hmem)
    have hprice_knext : (day2DualOfFull ζStar H).price ⟨kmax.1 + 1, hkmax_lt⟩ ≠ c := by
      rw [day2DualOfFull_price]
      exact hnext ⟨H + (kmax.1 + 1), by omega⟩ (by dsimp [kmax]; omega)
    obtain ⟨ε, hε, hshift⟩ := exists_freeKKT_shift_Iic hsplit_kkt0.day2 hkmax_lt
      (by rw [hprice_kmax]; exact hprice_knext.symm)
      (fun k hk ↦ by
        have hkle : (k : ℕ) ≤ (z₁ : ℕ) - H := Fin.le_def.mp hk
        have hmem : (⟨H + (k : ℕ), by omega⟩ : Fin T) ∈ Set.Icc z₀ z₁ :=
          ⟨htH1_Icc.1.trans (Fin.le_def.mpr (by dsimp [tH1]; omega)),
            Fin.le_def.mpr (by dsimp; omega)⟩
        have hpk : (day2DualOfFull ζStar H).price k = c := by
          rw [day2DualOfFull_price]; exact hc _ (hIcc ▸ hmem)
        rw [hpk]
        simpa only [day2Market_loadUtil, day2Market_genCost] using
          hno2 ⟨H + (k : ℕ), by omega⟩ (by dsimp; omega))
    have hchoose : ∃ δ : ℝ, |δ| ≤ ε ∧
        let ρH := ζStar.rho tH
        let ρH1 := ζStar.rho tH1 + δ
        (0 < xStar.energy tH ∧ xStar.energy tH < M.storageCap ∧ ρH ≠ ρH1) ∨
          (xStar.energy tH = 0 ∧ ρH < ρH1) ∨
          (xStar.energy tH = M.storageCap ∧ ρH > ρH1) := by
      rcases eq_or_lt_of_le he_bounds.1 with he0 | he0_pos
      · refine ⟨ε, by rw [abs_of_pos hε], Or.inr (Or.inl ⟨he0.symm, by linarith [hrho]⟩)⟩
      · rcases eq_or_lt_of_le he_bounds.2 with heS | heS_lt
        · refine ⟨-ε, by rw [abs_neg, abs_of_pos hε], Or.inr (Or.inr ⟨heS, by linarith [hrho]⟩)⟩
        · refine ⟨ε, by rw [abs_of_pos hε], Or.inl ⟨he0_pos, heS_lt, by linarith [hrho]⟩⟩
    obtain ⟨δ, hδ, hweak_δ⟩ := hchoose
    obtain ⟨ζ₂', hkkt₂', hrho₂'⟩ := hshift δ hδ
    let ζ' : SplitMarketDual G L H T :=
      { day1 := day1DualOfFull ζStar H (le_of_lt hHT) (ζStar.rho tH1)
        day2 := ζ₂' }
    refine ⟨ζ', isSplitKKT_iff.mpr ⟨hsplit_kkt0.day1, hkkt₂'⟩, ?_⟩
    rw [isWeakDual_iff]
    have h0_le : (⟨0, Nat.sub_pos_of_lt hHT⟩ : Fin (T - H)) ≤ kmax :=
      Fin.le_def.mpr (Nat.zero_le _)
    have h_idx : (⟨H + 0, by omega⟩ : Fin T) = tH1 := Fin.ext rfl
    have hρ₂_0 : ζ'.day2.rho ⟨0, Nat.sub_pos_of_lt hHT⟩ = ζStar.rho tH1 + δ := by
      dsimp [ζ']
      rw [hrho₂' ⟨0, Nat.sub_pos_of_lt hHT⟩]
      simp only [h0_le, ↓reduceIte, day2DualOfFull_rho, h_idx]
    have hρ₁_last : ζ'.day1.rho ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩ = ζStar.rho tH := by
      dsimp [ζ']
      rw [day1DualOfFull_rho]
    simpa only [hρ₁_last, hρ₂_0] using hweak_δ
  · let kmin : Fin H := ⟨(z₀ : ℕ), by
      have : (z₀ : ℕ) ≤ H - 1 := Fin.le_def.mp htH_Icc.1; omega⟩
    have hprice_kmin : (day1DualOfFull ζStar H (le_of_lt hHT) (ζStar.rho tH1)).price kmin = c := by
      rw [day1DualOfFull_price]
      have hmem : (⟨(kmin : ℕ), lt_of_lt_of_le kmin.2 (le_of_lt hHT)⟩ : Fin T) ∈
          Set.Icc z₀ z₁ := ⟨le_rfl, hle_z⟩
      exact hc _ (hIcc ▸ hmem)
    obtain ⟨ε, hε, hshift⟩ := exists_constrainedKKT_shift_Ici hsplit_kkt0.day1
      (fun prev hp ↦ by
        rw [day1DualOfFull_price, hprice_kmin]
        exact hprev ⟨(prev : ℕ), lt_of_lt_of_le prev.2 (le_of_lt hHT)⟩ hp)
      (fun k hk ↦ by
        have hmem : (⟨(k : ℕ), lt_of_lt_of_le k.2 (le_of_lt hHT)⟩ : Fin T) ∈
            Set.Icc z₀ z₁ := ⟨hk, (Fin.le_def.mpr (by dsimp [tH]; omega)).trans htH_Icc.2⟩
        have hpk : (day1DualOfFull ζStar H (le_of_lt hHT) (ζStar.rho tH1)).price k = c := by
          rw [day1DualOfFull_price]; exact hc _ (hIcc ▸ hmem)
        rw [hpk]
        simpa only [day1Market_loadUtil, day1Market_genCost] using
          hno1 ⟨(k : ℕ), lt_of_lt_of_le k.2 (le_of_lt hHT)⟩ k.2)
    have hchoose : ∃ δ : ℝ, |δ| ≤ ε ∧
        let ρH := ζStar.rho tH + δ
        let ρH1 := ζStar.rho tH1
        (0 < xStar.energy tH ∧ xStar.energy tH < M.storageCap ∧ ρH ≠ ρH1) ∨
          (xStar.energy tH = 0 ∧ ρH < ρH1) ∨
          (xStar.energy tH = M.storageCap ∧ ρH > ρH1) := by
      rcases eq_or_lt_of_le he_bounds.1 with he0 | he0_pos
      · refine ⟨-ε, by rw [abs_neg, abs_of_pos hε], Or.inr (Or.inl ⟨he0.symm, by linarith [hrho]⟩)⟩
      · rcases eq_or_lt_of_le he_bounds.2 with heS | heS_lt
        · refine ⟨ε, by rw [abs_of_pos hε], Or.inr (Or.inr ⟨heS, by linarith [hrho]⟩)⟩
        · refine ⟨ε, by rw [abs_of_pos hε], Or.inl ⟨he0_pos, heS_lt, by linarith [hrho]⟩⟩
    obtain ⟨δ, hδ, hweak_δ⟩ := hchoose
    obtain ⟨ζ₁', hkkt₁', hrho₁'⟩ := hshift δ hδ
    let ζ' : SplitMarketDual G L H T :=
      { day1 := ζ₁'
        day2 := day2DualOfFull ζStar H }
    refine ⟨ζ', isSplitKKT_iff.mpr ⟨hkkt₁', hsplit_kkt0.day2⟩, ?_⟩
    rw [isWeakDual_iff]
    have hle_last : kmin ≤ ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩ := htH_Icc.1
    have hρ₁_last : ζ'.day1.rho ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩ = ζStar.rho tH + δ := by
      dsimp [ζ']
      rw [hrho₁' ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩]
      simp only [hle_last, ↓reduceIte, day1DualOfFull_rho]
      rfl
    have h_idx : (⟨H + 0, by omega⟩ : Fin T) = tH1 := Fin.ext rfl
    have hρ₂_0 : ζ'.day2.rho ⟨0, Nat.sub_pos_of_lt hHT⟩ = ζStar.rho tH1 := by
      dsimp [ζ']; rw [day2DualOfFull_rho, h_idx]
    simpa only [hρ₁_last, hρ₂_0] using hweak_δ

/-- Under positive storage capacity `0 < M.storageCap`, the weak dual `ζ'` produced by Theorem 1
induces prices `splitPrice ζ'` that fail to support the storage dispatch and fail market
efficiency. -/
theorem theorem1_not_dispatch_supporting [Fintype G] [Fintype L]
    {M : EnergyMarket G L T} {H : ℕ} (hH : 0 < H) (hHT : H < T)
    (hS : 0 < M.storageCap) (huniq : AreBidsUnique M)
    {xStar : MarketDispatch G L T} {ζStar : FreeMarketDual G L T}
    (hkkt : IsFreeKKT M xStar ζStar)
    (hdiff : (⟨T - 1, Nat.sub_lt (Nat.lt_trans hH hHT) Nat.one_pos⟩ : Fin T) ∉
      timeZoneOf ζStar.price ⟨H, hHT⟩)
    (hrho : ζStar.rho ⟨H - 1, lt_trans (Nat.sub_lt hH Nat.one_pos) hHT⟩ =
      ζStar.rho ⟨H, hHT⟩) :
    ∃ ζ' : SplitMarketDual G L H T,
      IsSplitKKT M H (le_of_lt hHT)
        (xStar.energy ⟨H - 1, lt_trans (Nat.sub_lt hH Nat.one_pos) hHT⟩) xStar ζ' ∧
        IsWeakDual M H hH hHT xStar ζ' ∧
        ¬ IsStorageDispatchSupporting M (splitPrice ζ') xStar ∧
        ¬ IsMarketEfficient M (splitPrice ζ') xStar := by
  obtain ⟨ζ', hskkt, hweak⟩ := theorem1_exists_weakDual hH hHT huniq hkkt hdiff hrho
  have hnot_stor : ¬ IsStorageDispatchSupporting M (splitPrice ζ') xStar :=
    (isWeakDual_iff_not_isStorageDispatchSupporting hH hHT hS hskkt).mp hweak
  have hnot_eff : ¬ IsMarketEfficient M (splitPrice ζ') xStar := fun heff ↦
    hnot_stor heff.to_isDispatchSupporting.to_isStorageDispatchSupporting
  exact ⟨ζ', hskkt, hweak, hnot_stor, hnot_eff⟩

/-- **Theorem 1 from primal and dual optimality**: restatement of `theorem1_not_dispatch_supporting`
starting from `IsFreePrimalOptimal M xStar` and `IsFreeDualOptimal M ζStar`. -/
theorem theorem1_of_optimal [Fintype G] [Fintype L]
    {M : EnergyMarket G L T} {H : ℕ} (hH : 0 < H) (hHT : H < T)
    (hS : 0 < M.storageCap) (huniq : AreBidsUnique M)
    {xStar : MarketDispatch G L T} {ζStar : FreeMarketDual G L T}
    (hx : IsFreePrimalOptimal M xStar) (hζ : IsFreeDualOptimal M ζStar)
    (hdiff : (⟨T - 1, Nat.sub_lt (Nat.lt_trans hH hHT) Nat.one_pos⟩ : Fin T) ∉
      timeZoneOf ζStar.price ⟨H, hHT⟩)
    (hrho : ζStar.rho ⟨H - 1, lt_trans (Nat.sub_lt hH Nat.one_pos) hHT⟩ =
      ζStar.rho ⟨H, hHT⟩) :
    ∃ ζ' : SplitMarketDual G L H T,
      IsSplitKKT M H (le_of_lt hHT)
        (xStar.energy ⟨H - 1, lt_trans (Nat.sub_lt hH Nat.one_pos) hHT⟩) xStar ζ' ∧
        IsWeakDual M H hH hHT xStar ζ' ∧
        ¬ IsStorageDispatchSupporting M (splitPrice ζ') xStar ∧
        ¬ IsMarketEfficient M (splitPrice ζ') xStar :=
  theorem1_not_dispatch_supporting hH hHT hS huniq
    (isFreeKKT_iff_optimal.mpr ⟨hx, hζ⟩) hdiff hrho

end Theorem1

/-! ### Joint non-vacuity and hypothesis-sharpness witnesses -/

section NonVacuityAndSharpness

private lemma forall_fin1 {P : Fin 1 → Prop} (h0 : P ⟨0, by decide⟩) : ∀ t, P t := by
  rintro ⟨_ | _, ht⟩
  · exact h0
  · omega

private lemma forall_fin2 {P : Fin 2 → Prop} (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) :
    ∀ t, P t := by
  rintro ⟨_ | _ | _, ht⟩
  · exact h0
  · exact h1
  · omega

private lemma forall_fin3 {P : Fin 3 → Prop} (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩)
    (h2 : P ⟨2, by decide⟩) : ∀ t, P t := by
  rintro ⟨_ | _ | _ | _, ht⟩
  · exact h0
  · exact h1
  · exact h2
  · omega

private lemma isFreeKKT_fin3 {G L : Type*} [Fintype G] [Fintype L]
    {M : EnergyMarket G L 3} {x : MarketDispatch G L 3} {ζ : FreeMarketDual G L 3}
    (hbal : ∀ t : Fin 3, (∑ l : L, x.demand l t) + x.charge t - ∑ g : G, x.prod g t = 0)
    (hp : ∀ g (t : Fin 3), 0 ≤ x.prod g t ∧ x.prod g t ≤ M.genCap g t)
    (hd : ∀ l (t : Fin 3), 0 ≤ x.demand l t ∧ x.demand l t ≤ M.loadCap l t)
    (he : ∀ t : Fin 3, 0 ≤ x.energy t ∧ x.energy t ≤ M.storageCap)
    (he0 : x.energy 0 = M.initEnergy + x.charge 0)
    (he1 : x.energy 1 = x.energy 0 + x.charge 1)
    (he2 : x.energy 2 = x.energy 1 + x.charge 2)
    (hg : ∀ g (t : Fin 3), M.genCost g t - ζ.muLo g t + ζ.muHi g t - ζ.price t = 0)
    (hl : ∀ l (t : Fin 3), -M.loadUtil l t - ζ.chiLo l t + ζ.chiHi l t + ζ.price t = 0)
    (hr : ∀ t : Fin 3, -ζ.rho t + ζ.price t = 0)
    (htl01 : -ζ.nuLo 0 + ζ.nuHi 0 + ζ.rho 0 - ζ.rho 1 = 0)
    (htl12 : -ζ.nuLo 1 + ζ.nuHi 1 + ζ.rho 1 - ζ.rho 2 = 0)
    (htl2 : -ζ.nuLo 2 + ζ.nuHi 2 + ζ.rho 2 = 0)
    (hmu : ∀ g (t : Fin 3), 0 ≤ ζ.muLo g t ∧ 0 ≤ ζ.muHi g t)
    (hchi : ∀ l (t : Fin 3), 0 ≤ ζ.chiLo l t ∧ 0 ≤ ζ.chiHi l t)
    (hnu : ∀ t : Fin 3, 0 ≤ ζ.nuLo t ∧ 0 ≤ ζ.nuHi t)
    (hcs_g : ∀ g (t : Fin 3),
      x.prod g t * ζ.muLo g t = 0 ∧ (M.genCap g t - x.prod g t) * ζ.muHi g t = 0)
    (hcs_l : ∀ l (t : Fin 3),
      x.demand l t * ζ.chiLo l t = 0 ∧ (M.loadCap l t - x.demand l t) * ζ.chiHi l t = 0)
    (hcs_e : ∀ t : Fin 3,
      x.energy t * ζ.nuLo t = 0 ∧ (M.storageCap - x.energy t) * ζ.nuHi t = 0) :
    IsFreeKKT M x ζ := by
  rw [isFreeKKT_iff, isFreePrimalFeasible_iff, isFreeDualFeasible_iff, isFreeCompSlack_iff,
    isEnergyBalanced_iff, isUnitBounded_iff, isFreeStorageFeasible_iff]
  refine ⟨⟨hbal, ⟨hp, hd⟩, ?_, ?_, ?_⟩, ⟨hg, hl, hr, ?_, ?_, hmu, hchi, hnu⟩,
    ⟨fun g t ↦ (hcs_g g t).1, fun g t ↦ (hcs_g g t).2,
     fun l t ↦ (hcs_l l t).1, fun l t ↦ (hcs_l l t).2,
     fun t ↦ (hcs_e t).1, fun t ↦ (hcs_e t).2⟩⟩
  · simpa [MarketDispatch.toStorageDispatch_energy] using he
  · intro t ht; fin_cases t
    · simpa [MarketDispatch.toStorageDispatch_energy, MarketDispatch.toStorageDispatch_charge]
        using he0
    · simp at ht
    · simp at ht
  · intro t t' htt'; fin_cases t <;> fin_cases t' <;> simp at htt'
    · simpa [MarketDispatch.toStorageDispatch_energy, MarketDispatch.toStorageDispatch_charge]
        using he1
    · simpa [MarketDispatch.toStorageDispatch_energy, MarketDispatch.toStorageDispatch_charge]
        using he2
  · intro t t' htt'; fin_cases t <;> fin_cases t' <;> simp at htt'
    · exact htl01
    · exact htl12
  · intro t ht; fin_cases t <;> simp at ht
    exact htl2

private lemma isFreeKKT_unit_fin3_interiorGen {M : EnergyMarket Unit Unit 3}
    {x : MarketDispatch Unit Unit 3} {ζ : FreeMarketDual Unit Unit 3}
    (hmuLo : ∀ t, ζ.muLo () t = 0) (hmuHi : ∀ t, ζ.muHi () t = 0)
    (hchiLo : ∀ t, ζ.chiLo () t = 0) (hnuHi : ∀ t, ζ.nuHi t = 0)
    (hdem_eq : ∀ t, x.demand () t = M.loadCap () t)
    (hbal : ∀ t : Fin 3, x.demand () t + x.charge t - x.prod () t = 0)
    (hp : ∀ t : Fin 3, 0 ≤ x.prod () t ∧ x.prod () t ≤ M.genCap () t)
    (hdem_nn : ∀ t : Fin 3, 0 ≤ M.loadCap () t)
    (he : ∀ t : Fin 3, 0 ≤ x.energy t ∧ x.energy t ≤ M.storageCap)
    (he0 : x.energy 0 = M.initEnergy + x.charge 0)
    (he1 : x.energy 1 = x.energy 0 + x.charge 1)
    (he2 : x.energy 2 = x.energy 1 + x.charge 2)
    (hg : ∀ t : Fin 3, M.genCost () t - ζ.price t = 0)
    (hl : ∀ t : Fin 3, -M.loadUtil () t + ζ.chiHi () t + ζ.price t = 0)
    (hr : ∀ t : Fin 3, ζ.rho t = ζ.price t)
    (htl01 : ζ.nuLo 0 = ζ.rho 0 - ζ.rho 1)
    (htl12 : ζ.nuLo 1 = ζ.rho 1 - ζ.rho 2)
    (htl2 : ζ.nuLo 2 = ζ.rho 2)
    (hchi_nn : ∀ t : Fin 3, 0 ≤ ζ.chiHi () t)
    (hnu_nn : ∀ t : Fin 3, 0 ≤ ζ.nuLo t)
    (hcs_e : ∀ t : Fin 3, x.energy t * ζ.nuLo t = 0) :
    IsFreeKKT M x ζ := by
  refine isFreeKKT_fin3 (fun t ↦ by simpa using hbal t) (fun _ ↦ hp)
    (fun _ t ↦ by rw [hdem_eq t]; exact ⟨hdem_nn t, le_rfl⟩) he he0 he1 he2
    (fun _ t ↦ by rw [hmuLo t, hmuHi t]; linarith [hg t])
    (fun _ t ↦ by rw [hchiLo t]; linarith [hl t])
    (fun t ↦ by linarith [hr t])
    (by rw [hnuHi]; linarith) (by rw [hnuHi]; linarith) (by rw [hnuHi]; linarith)
    (fun _ t ↦ by rw [hmuLo t, hmuHi t]; exact ⟨le_rfl, le_rfl⟩)
    (fun _ t ↦ by rw [hchiLo t]; exact ⟨le_rfl, hchi_nn t⟩)
    (fun t ↦ by rw [hnuHi t]; exact ⟨hnu_nn t, le_rfl⟩)
    (fun _ t ↦ by simp [hmuLo t, hmuHi t])
    (fun _ t ↦ by simp [hchiLo t, hdem_eq t])
    (fun t ↦ by simp [hnuHi t, hcs_e t])

private lemma not_mem_timeZoneOf_2_1 {price : Fin 3 → ℝ}
    (hne : price ⟨2, by decide⟩ ≠ price ⟨1, by decide⟩) :
    (⟨2, by decide⟩ : Fin 3) ∉ timeZoneOf price ⟨1, by decide⟩ := by
  intro hmem
  exact hne (price_eq_of_mem_timeZoneOf hmem)

/-- **Joint non-vacuity witness for Theorem 1**: a concrete three-period
market (`T = 3`, `H = 1`) with two generators, one load, positive storage capacity `2.5`,
nonnegative parameter bounds, unique bids, a full-horizon KKT pair `(xStar, ζStar)` with
`ρ₀^* = ρ₁^* = 5` and `t = 2` outside `timeZoneOf ζStar.price 1` (`ρ₂^* = 1`), and an explicit
split-horizon weak dual failing storage dispatch support and market efficiency. -/
theorem theorem1_joint_witness :
    ∃ (M : EnergyMarket (Fin 2) Unit 3) (xStar : MarketDispatch (Fin 2) Unit 3)
      (ζStar : FreeMarketDual (Fin 2) Unit 3),
      0 < M.storageCap ∧
      IsNonnegBounds M ∧
      AreBidsUnique M ∧
      IsFreeKKT M xStar ζStar ∧
      (⟨2, by decide⟩ : Fin 3) ∉ timeZoneOf ζStar.price ⟨1, by decide⟩ ∧
      ζStar.rho ⟨0, by decide⟩ = ζStar.rho ⟨1, by decide⟩ ∧
      ∃ ζ' : SplitMarketDual (Fin 2) Unit 1 3,
        IsSplitKKT M 1 (by decide) (xStar.energy ⟨0, by decide⟩) xStar ζ' ∧
        IsWeakDual M 1 (by decide) (by decide) xStar ζ' ∧
        ¬ IsStorageDispatchSupporting M (splitPrice ζ') xStar ∧
        ¬ IsMarketEfficient M (splitPrice ζ') xStar := by
  let M : EnergyMarket (Fin 2) Unit 3 :=
    { storageCap := 5 / 2
      initEnergy := 0
      genCap := fun _ _ ↦ 2
      loadCap := fun _ t ↦ if (t : ℕ) = 0 then 0 else if (t : ℕ) = 1 then 3 else 1
      genCost := fun g t ↦
        if (g : ℕ) = 0 then
          if (t : ℕ) = 0 then 5 else if (t : ℕ) = 1 then 2 else 1
        else
          if (t : ℕ) = 0 then 10 else if (t : ℕ) = 1 then 9 else 8
      loadUtil := fun _ t ↦ if (t : ℕ) = 0 then 12 else if (t : ℕ) = 1 then 13 else 14 }
  let xStar : MarketDispatch (Fin 2) Unit 3 :=
    { prod := fun g t ↦
        if (g : ℕ) = 0 then if (t : ℕ) = 1 then 2 else 1 else 0
      demand := fun _ t ↦ if (t : ℕ) = 0 then 0 else if (t : ℕ) = 1 then 3 else 1
      charge := fun t ↦ if (t : ℕ) = 0 then 1 else if (t : ℕ) = 1 then -1 else 0
      energy := fun t ↦ if (t : ℕ) = 0 then 1 else 0 }
  let ζStar : FreeMarketDual (Fin 2) Unit 3 :=
    { price := fun t ↦ if (t : ℕ) = 2 then 1 else 5
      muLo := fun g t ↦
        if (g : ℕ) = 0 then 0
        else if (t : ℕ) = 0 then 5 else if (t : ℕ) = 1 then 4 else 7
      muHi := fun g t ↦
        if (g : ℕ) = 0 ∧ (t : ℕ) = 1 then 3 else 0
      chiLo := fun _ _ ↦ 0
      chiHi := fun _ t ↦ if (t : ℕ) = 0 then 7 else if (t : ℕ) = 1 then 8 else 13
      rho := fun t ↦ if (t : ℕ) = 2 then 1 else 5
      nuLo := fun t ↦ if (t : ℕ) = 0 then 0 else if (t : ℕ) = 1 then 4 else 1
      nuHi := fun _ ↦ 0 }
  have hS : 0 < M.storageCap := by dsimp [M]; norm_num
  have hbounds : IsNonnegBounds M := by
    rw [isNonnegBounds_iff]
    refine ⟨by dsimp [M]; norm_num, by dsimp [M]; norm_num, by dsimp [M]; norm_num,
      fun _ _ ↦ by dsimp [M]; norm_num,
      fun _ t ↦ by fin_cases t <;> dsimp [M] <;> norm_num⟩
  have huniq : AreBidsUnique M := by
    rw [areBidsUnique_iff]
    refine ⟨fun _ t₁ _ t₂ h ↦ ⟨rfl, ?_⟩, fun g₁ t₁ g₂ t₂ h ↦ ?_, fun _ t₁ g t₂ h ↦ ?_⟩
    · fin_cases t₁ <;> fin_cases t₂ <;> simp [M] at h ⊢
    · fin_cases g₁ <;> fin_cases g₂ <;> fin_cases t₁ <;> fin_cases t₂ <;> simp [M] at h ⊢
    · fin_cases g <;> fin_cases t₁ <;> fin_cases t₂ <;> simp [M] at h
  have hkkt : IsFreeKKT M xStar ζStar := by
    refine isFreeKKT_fin3
      (fun t ↦ by fin_cases t <;> simp [xStar]; norm_num)
      (fun g t ↦ by fin_cases g <;> fin_cases t <;> simp [M, xStar])
      (fun _ t ↦ by fin_cases t <;> simp [M, xStar])
      (fun t ↦ by fin_cases t <;> simp [M, xStar] <;> norm_num)
      (by simp [M, xStar]) (by simp [xStar]) (by simp [xStar])
      (fun g t ↦ by fin_cases g <;> fin_cases t <;> simp [M, ζStar] <;> norm_num)
      (fun _ t ↦ by fin_cases t <;> simp [M, ζStar] <;> norm_num)
      (fun t ↦ by fin_cases t <;> simp [ζStar])
      (by simp [ζStar]) (by simp [ζStar]; norm_num) (by simp [ζStar])
      (fun g t ↦ by fin_cases g <;> fin_cases t <;> simp [ζStar])
      (fun _ t ↦ by fin_cases t <;> simp [ζStar])
      (fun t ↦ by fin_cases t <;> simp [ζStar])
      (fun g t ↦ by fin_cases g <;> fin_cases t <;> simp [M, xStar, ζStar])
      (fun _ t ↦ by fin_cases t <;> simp [M, xStar, ζStar])
      (fun t ↦ by fin_cases t <;> simp [M, xStar, ζStar])
  have hdiff : (⟨2, by decide⟩ : Fin 3) ∉ timeZoneOf ζStar.price ⟨1, by decide⟩ := by
    intro hmem
    have hp := price_eq_of_mem_timeZoneOf hmem
    simp [ζStar] at hp
  have hrho : ζStar.rho ⟨0, by decide⟩ = ζStar.rho ⟨1, by decide⟩ := by simp [ζStar]
  exact ⟨M, xStar, ζStar, hS, hbounds, huniq, hkkt, hdiff, hrho,
    theorem1_not_dispatch_supporting (by decide) (by decide) hS huniq hkkt hdiff hrho⟩

/-- **Sufficiency vs. necessity**: in Illustrative
Example II (`T = 2`, `H = 1`), `H + 1` and `T` lie in the same time zone (`t = 1`), so the
distinct-time-zone hypothesis of Theorem 1 fails, yet a weak split-horizon dual still exists. -/
theorem theorem1_not_necessary :
    ∃ (M : EnergyMarket (Fin 2) Unit 2) (xStar : MarketDispatch (Fin 2) Unit 2)
      (ζStar : FreeMarketDual (Fin 2) Unit 2),
      0 < M.storageCap ∧
      AreBidsUnique M ∧
      IsFreeKKT M xStar ζStar ∧
      (⟨1, by decide⟩ : Fin 2) ∈ timeZoneOf ζStar.price ⟨1, by decide⟩ ∧
      ∃ ζ' : SplitMarketDual (Fin 2) Unit 1 2,
        IsSplitKKT M 1 (by decide) (xStar.energy ⟨0, by decide⟩) xStar ζ' ∧
        IsWeakDual M 1 (by decide) (by decide) xStar ζ' := by
  let M : EnergyMarket (Fin 2) Unit 2 :=
    { storageCap := 5 / 2
      initEnergy := 0
      genCap := fun _ _ ↦ 2
      loadCap := fun _ t ↦ if (t : ℕ) = 0 then 0 else 3
      genCost := fun g t ↦
        if (g : ℕ) = 0 then if (t : ℕ) = 0 then 5 else 2
        else if (t : ℕ) = 0 then 10 else 9
      loadUtil := fun _ t ↦ if (t : ℕ) = 0 then 11 else 12 }
  let xStar : MarketDispatch (Fin 2) Unit 2 :=
    { prod := fun g t ↦ if (g : ℕ) = 0 then if (t : ℕ) = 0 then 1 else 2 else 0
      demand := fun _ t ↦ if (t : ℕ) = 0 then 0 else 3
      charge := fun t ↦ if (t : ℕ) = 0 then 1 else -1
      energy := fun t ↦ if (t : ℕ) = 0 then 1 else 0 }
  let ζStar : FreeMarketDual (Fin 2) Unit 2 :=
    { price := fun _ ↦ 5
      muLo := fun g t ↦ if (g : ℕ) = 0 then 0 else if (t : ℕ) = 0 then 5 else 4
      muHi := fun g t ↦ if (g : ℕ) = 0 ∧ (t : ℕ) = 1 then 3 else 0
      chiLo := fun _ _ ↦ 0
      chiHi := fun _ t ↦ if (t : ℕ) = 0 then 6 else 7
      rho := fun _ ↦ 5
      nuLo := fun t ↦ if (t : ℕ) = 0 then 0 else 5
      nuHi := fun _ ↦ 0 }
  let ζ' : SplitMarketDual (Fin 2) Unit 1 2 :=
    { day1 :=
        { price := fun _ ↦ 5
          muLo := fun g _ ↦ if (g : ℕ) = 0 then 0 else 5
          muHi := fun _ _ ↦ 0
          chiLo := fun _ _ ↦ 0
          chiHi := fun _ _ ↦ 6
          rho := fun _ ↦ 5
          nuLo := fun _ ↦ 0
          nuHi := fun _ ↦ 0
          xi := 5 }
      day2 :=
        { price := fun _ ↦ 3
          muLo := fun g _ ↦ if (g : ℕ) = 0 then 0 else 6
          muHi := fun g _ ↦ if (g : ℕ) = 0 then 1 else 0
          chiLo := fun _ _ ↦ 0
          chiHi := fun _ _ ↦ 9
          rho := fun _ ↦ 3
          nuLo := fun _ ↦ 3
          nuHi := fun _ ↦ 0 } }
  have huniq : AreBidsUnique M := by
    rw [areBidsUnique_iff]
    refine ⟨fun _ t₁ _ t₂ h ↦ ⟨rfl, ?_⟩, fun g₁ t₁ g₂ t₂ h ↦ ?_, fun _ t₁ g t₂ h ↦ ?_⟩
    · fin_cases t₁ <;> fin_cases t₂ <;> simp [M] at h ⊢
    · fin_cases g₁ <;> fin_cases g₂ <;> fin_cases t₁ <;> fin_cases t₂ <;> simp [M] at h ⊢
    · fin_cases g <;> fin_cases t₁ <;> fin_cases t₂ <;> simp [M] at h
  have hkkt : IsFreeKKT M xStar ζStar := by
    rw [isFreeKKT_iff, isFreePrimalFeasible_iff, isFreeDualFeasible_iff, isFreeCompSlack_iff,
      isEnergyBalanced_iff, isUnitBounded_iff, isFreeStorageFeasible_iff]
    refine ⟨⟨forall_fin2 ?_ ?_, ⟨fun g ↦ forall_fin2 ?_ ?_, fun _ ↦ forall_fin2 ?_ ?_⟩,
        forall_fin2 ?_ ?_, forall_fin2 ?_ ?_, forall_fin2 ?_ ?_⟩,
      ⟨fun g ↦ forall_fin2 ?_ ?_, fun _ ↦ forall_fin2 ?_ ?_, forall_fin2 ?_ ?_,
        forall_fin2 ?_ ?_, forall_fin2 ?_ ?_, fun g ↦ forall_fin2 ?_ ?_,
        fun _ ↦ forall_fin2 ?_ ?_, forall_fin2 ?_ ?_⟩,
      ⟨fun g ↦ forall_fin2 ?_ ?_, fun g ↦ forall_fin2 ?_ ?_, fun _ ↦ forall_fin2 ?_ ?_,
        fun _ ↦ forall_fin2 ?_ ?_, forall_fin2 ?_ ?_, forall_fin2 ?_ ?_⟩⟩
    all_goals try (fin_cases g)
    all_goals simp [M, xStar, ζStar,
      MarketDispatch.toStorageDispatch_energy, MarketDispatch.toStorageDispatch_charge]
    all_goals norm_num
  have hskkt : IsSplitKKT M 1 (by decide) (xStar.energy ⟨0, by decide⟩) xStar ζ' := by
    rw [isSplitKKT_iff, isConstrainedKKT_iff, isFreeKKT_iff,
      isConstrainedPrimalFeasible_iff, isFreePrimalFeasible_iff,
      isConstrainedDualFeasible_iff, isFreeDualFeasible_iff,
      isConstrainedCompSlack_iff, isFreeCompSlack_iff, isFreeCompSlack_iff,
      isConstrainedStorageFeasible_iff, isFreeStorageFeasible_iff, isFreeStorageFeasible_iff,
      isEnergyBalanced_iff, isEnergyBalanced_iff, isUnitBounded_iff, isUnitBounded_iff]
    simp only [ConstrainedMarketDual.toFreeDual_muLo, ConstrainedMarketDual.toFreeDual_muHi,
      ConstrainedMarketDual.toFreeDual_chiLo, ConstrainedMarketDual.toFreeDual_chiHi,
      ConstrainedMarketDual.toFreeDual_nuLo, ConstrainedMarketDual.toFreeDual_nuHi]
    refine ⟨⟨⟨forall_fin1 ?_, ⟨fun g ↦ forall_fin1 ?_, fun _ ↦ forall_fin1 ?_⟩,
        ⟨forall_fin1 ?_, forall_fin1 ?_, forall_fin1 ?_⟩, forall_fin1 ?_⟩,
        ⟨fun g ↦ forall_fin1 ?_, fun _ ↦ forall_fin1 ?_, forall_fin1 ?_, forall_fin1 ?_,
          forall_fin1 ?_, fun g ↦ forall_fin1 ?_, fun _ ↦ forall_fin1 ?_, forall_fin1 ?_⟩,
        ⟨fun g ↦ forall_fin1 ?_, fun g ↦ forall_fin1 ?_, fun _ ↦ forall_fin1 ?_,
          fun _ ↦ forall_fin1 ?_, forall_fin1 ?_, forall_fin1 ?_⟩⟩,
      ⟨⟨forall_fin1 ?_, ⟨fun g ↦ forall_fin1 ?_, fun _ ↦ forall_fin1 ?_⟩,
        forall_fin1 ?_, forall_fin1 ?_, forall_fin1 ?_⟩,
        ⟨fun g ↦ forall_fin1 ?_, fun _ ↦ forall_fin1 ?_, forall_fin1 ?_, forall_fin1 ?_,
          forall_fin1 ?_, fun g ↦ forall_fin1 ?_, fun _ ↦ forall_fin1 ?_, forall_fin1 ?_⟩,
        ⟨fun g ↦ forall_fin1 ?_, fun g ↦ forall_fin1 ?_, fun _ ↦ forall_fin1 ?_,
          fun _ ↦ forall_fin1 ?_, forall_fin1 ?_, forall_fin1 ?_⟩⟩⟩
    all_goals try (fin_cases g)
    all_goals simp [M, xStar, ζ',
      MarketDispatch.toStorageDispatch_energy, MarketDispatch.toStorageDispatch_charge]
    all_goals norm_num
  refine ⟨M, xStar, ζStar, by dsimp [M]; norm_num, huniq, hkkt,
    mem_timeZoneOf_self _ _, ζ', hskkt, ?_⟩
  rw [isWeakDual_iff]; left
  simp [M, xStar, ζ']; norm_num

private lemma split_day1_rho_eq_genCost {G L : Type*} [Fintype G] [Fintype L] {H T : ℕ}
    {hHT : H ≤ T} {M : EnergyMarket G L T} {endEnergy : ℝ} {x : MarketDispatch G L T}
    {ζ' : SplitMarketDual G L H T} (hskkt : IsSplitKKT M H hHT endEnergy x ζ')
    (g : G) (t : Fin H) (hp_pos : 0 < x.prod g ⟨t.1, lt_of_lt_of_le t.2 hHT⟩)
    (hp_lt :
      x.prod g ⟨t.1, lt_of_lt_of_le t.2 hHT⟩ < M.genCap g ⟨t.1, lt_of_lt_of_le t.2 hHT⟩) :
    ζ'.day1.rho t = M.genCost g ⟨t.1, lt_of_lt_of_le t.2 hHT⟩ := by
  have hmuLo : ζ'.day1.muLo g t = 0 :=
    (mul_eq_zero.mp (hskkt.day1.to_isConstrainedCompSlack.prod_muLo g t)).resolve_left
      (by simpa [day1Dispatch_prod] using hp_pos.ne')
  have hmuHi : ζ'.day1.muHi g t = 0 :=
    (mul_eq_zero.mp
      (hskkt.day1.to_isConstrainedCompSlack.genCap_sub_prod_muHi g t)).resolve_left
      (by simpa [day1Market_genCap, day1Dispatch_prod] using sub_ne_zero.mpr hp_lt.ne')
  have h1 := hskkt.day1.to_isConstrainedDualFeasible.genStat g t
  have h2 := hskkt.day1.to_isConstrainedDualFeasible.rho_eq_price t
  simp only [day1Market_genCost] at h1
  linarith

private lemma split_day2_rho_eq_genCost {G L : Type*} [Fintype G] [Fintype L] {H T : ℕ}
    {hHT : H ≤ T} {M : EnergyMarket G L T} {endEnergy : ℝ} {x : MarketDispatch G L T}
    {ζ' : SplitMarketDual G L H T} (hskkt : IsSplitKKT M H hHT endEnergy x ζ')
    (g : G) (t : Fin (T - H)) (hp_pos : 0 < x.prod g ⟨H + t.1, by omega⟩)
    (hp_lt : x.prod g ⟨H + t.1, by omega⟩ < M.genCap g ⟨H + t.1, by omega⟩) :
    ζ'.day2.rho t = M.genCost g ⟨H + t.1, by omega⟩ := by
  have hmuLo : ζ'.day2.muLo g t = 0 :=
    (mul_eq_zero.mp (hskkt.day2.to_isFreeCompSlack.prod_muLo g t)).resolve_left
      (by simpa [day2Dispatch_prod] using hp_pos.ne')
  have hmuHi : ζ'.day2.muHi g t = 0 :=
    (mul_eq_zero.mp
      (hskkt.day2.to_isFreeCompSlack.genCap_sub_prod_muHi g t)).resolve_left
      (by simpa [day2Market_genCap, day2Dispatch_prod] using sub_ne_zero.mpr hp_lt.ne')
  have h1 := hskkt.day2.to_isFreeDualFeasible.genStat g t
  have h2 := hskkt.day2.to_isFreeDualFeasible.rho_eq_price t
  simp only [day2Market_genCost] at h1
  linarith

/-- **Sharpness of bid uniqueness**: when `AreBidsUnique` fails (a
generator has identical marginal cost `5` in both `t = 0` and `t = 1` while being strictly
interior on both days), all other hypotheses of Theorem 1 hold yet no weak dual exists. -/
theorem exists_no_weakDual_of_not_areBidsUnique :
    ∃ (M : EnergyMarket Unit Unit 3) (xStar : MarketDispatch Unit Unit 3)
      (ζStar : FreeMarketDual Unit Unit 3),
      0 < M.storageCap ∧
      ¬ AreBidsUnique M ∧
      IsFreeKKT M xStar ζStar ∧
      (⟨2, by decide⟩ : Fin 3) ∉ timeZoneOf ζStar.price ⟨1, by decide⟩ ∧
      ζStar.rho ⟨0, by decide⟩ = ζStar.rho ⟨1, by decide⟩ ∧
      ∀ ζ' : SplitMarketDual Unit Unit 1 3,
        IsSplitKKT M 1 (by decide) (xStar.energy ⟨0, by decide⟩) xStar ζ' →
        ¬ IsWeakDual M 1 (by decide) (by decide) xStar ζ' := by
  let M : EnergyMarket Unit Unit 3 :=
    { storageCap := 2
      initEnergy := 0
      genCap := fun _ t ↦ if (t : ℕ) = 2 then 1 else 2
      loadCap := fun _ t ↦ if (t : ℕ) = 0 then 0 else if (t : ℕ) = 1 then 2 else 1
      genCost := fun _ t ↦ if (t : ℕ) = 2 then 1 else 5
      loadUtil := fun _ _ ↦ 12 }
  let xStar : MarketDispatch Unit Unit 3 :=
    { prod := fun _ _ ↦ 1
      demand := fun _ t ↦ if (t : ℕ) = 0 then 0 else if (t : ℕ) = 1 then 2 else 1
      charge := fun t ↦ if (t : ℕ) = 0 then 1 else if (t : ℕ) = 1 then -1 else 0
      energy := fun t ↦ if (t : ℕ) = 0 then 1 else 0 }
  let ζStar : FreeMarketDual Unit Unit 3 :=
    { price := fun t ↦ if (t : ℕ) = 2 then 1 else 5
      muLo := fun _ _ ↦ 0
      muHi := fun _ _ ↦ 0
      chiLo := fun _ _ ↦ 0
      chiHi := fun _ t ↦ if (t : ℕ) = 2 then 11 else 7
      rho := fun t ↦ if (t : ℕ) = 2 then 1 else 5
      nuLo := fun t ↦ if (t : ℕ) = 0 then 0 else if (t : ℕ) = 1 then 4 else 1
      nuHi := fun _ ↦ 0 }
  have hnot_uniq : ¬ AreBidsUnique M := by
    intro hu
    have heq := (hu.genCost_inj (g₁ := ()) (t₁ := ⟨0, by decide⟩) (g₂ := ())
      (t₂ := ⟨1, by decide⟩) (by simp [M])).2
    exact absurd (congrArg Fin.val heq) (by decide)
  have hkkt : IsFreeKKT M xStar ζStar :=
    isFreeKKT_unit_fin3_interiorGen
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun t ↦ by fin_cases t <;> simp [M, xStar])
      (fun t ↦ by fin_cases t <;> simp [xStar]; norm_num)
      (fun t ↦ by fin_cases t <;> simp [M, xStar])
      (fun t ↦ by fin_cases t <;> simp [M])
      (fun t ↦ by fin_cases t <;> simp [M, xStar])
      (by simp [M, xStar]) (by simp [xStar]) (by simp [xStar])
      (fun t ↦ by fin_cases t <;> simp [M, ζStar])
      (fun t ↦ by fin_cases t <;> simp [M, ζStar] <;> norm_num)
      (fun t ↦ by fin_cases t <;> simp [ζStar])
      (by simp [ζStar]) (by simp [ζStar]; norm_num) (by simp [ζStar])
      (fun t ↦ by fin_cases t <;> simp [ζStar])
      (fun t ↦ by fin_cases t <;> simp [ζStar])
      (fun t ↦ by fin_cases t <;> simp [xStar, ζStar])
  have hdiff : (⟨2, by decide⟩ : Fin 3) ∉ timeZoneOf ζStar.price ⟨1, by decide⟩ :=
    not_mem_timeZoneOf_2_1 (by simp [ζStar])
  refine ⟨M, xStar, ζStar, by simp [M], hnot_uniq, hkkt, hdiff, by simp [ζStar], ?_⟩
  intro ζ' hskkt hweak
  have hρ1 : ζ'.day1.rho ⟨0, by decide⟩ = 5 := by
    simpa [M] using split_day1_rho_eq_genCost hskkt () ⟨0, by decide⟩
      (by simp [xStar]) (by simp [M, xStar])
  have hρ2 : ζ'.day2.rho ⟨0, by decide⟩ = 5 := by
    simpa [M] using split_day2_rho_eq_genCost hskkt () ⟨0, by decide⟩
      (by simp [xStar]) (by simp [M, xStar])
  rw [isWeakDual_iff] at hweak
  rcases hweak with ⟨_, _, hne⟩ | ⟨_, hlt⟩ | ⟨_, hgt⟩
  · exact hne (hρ1.trans hρ2.symm)
  · linarith
  · linarith

/-- **Sharpness of the terminal time-zone exclusion (`\label{sec:wrongduals}`, Remark)**: when
`T` lies in the spanning time zone `X` with interior terminal energy `e_T ∈ (0, S)` and a
`0`-cost marginal generator on Day 1, both `ρ_H' = 0` and `ρ_{H+1}' = 0` are forced, so no weak
dual exists despite unique bids and `ρ_H^* = ρ_{H+1}^*`. -/
theorem exists_no_weakDual_of_same_timeZone_to_end :
    ∃ (M : EnergyMarket Unit Unit 2) (xStar : MarketDispatch Unit Unit 2)
      (ζStar : FreeMarketDual Unit Unit 2),
      0 < M.storageCap ∧
      AreBidsUnique M ∧
      IsFreeKKT M xStar ζStar ∧
      (⟨1, by decide⟩ : Fin 2) ∈ timeZoneOf ζStar.price ⟨1, by decide⟩ ∧
      ζStar.rho ⟨0, by decide⟩ = ζStar.rho ⟨1, by decide⟩ ∧
      ∀ ζ' : SplitMarketDual Unit Unit 1 2,
        IsSplitKKT M 1 (by decide) (xStar.energy ⟨0, by decide⟩) xStar ζ' →
        ¬ IsWeakDual M 1 (by decide) (by decide) xStar ζ' := by
  let M : EnergyMarket Unit Unit 2 :=
    { storageCap := 2
      initEnergy := 0
      genCap := fun _ _ ↦ 2
      loadCap := fun _ _ ↦ 0
      genCost := fun _ t ↦ if (t : ℕ) = 0 then 0 else 1
      loadUtil := fun _ t ↦ if (t : ℕ) = 0 then 10 else 12 }
  let xStar : MarketDispatch Unit Unit 2 :=
    { prod := fun _ t ↦ if (t : ℕ) = 0 then 1 else 0
      demand := fun _ _ ↦ 0
      charge := fun t ↦ if (t : ℕ) = 0 then 1 else 0
      energy := fun _ ↦ 1 }
  let ζStar : FreeMarketDual Unit Unit 2 :=
    { price := fun _ ↦ 0
      muLo := fun _ t ↦ if (t : ℕ) = 0 then 0 else 1
      muHi := fun _ _ ↦ 0
      chiLo := fun _ _ ↦ 0
      chiHi := fun _ t ↦ if (t : ℕ) = 0 then 10 else 12
      rho := fun _ ↦ 0
      nuLo := fun _ ↦ 0
      nuHi := fun _ ↦ 0 }
  have huniq : AreBidsUnique M := by
    rw [areBidsUnique_iff]
    refine ⟨fun _ t₁ _ t₂ h ↦ ⟨rfl, ?_⟩, fun _ t₁ _ t₂ h ↦ ⟨rfl, ?_⟩, fun _ t₁ _ t₂ h ↦ ?_⟩
    · fin_cases t₁ <;> fin_cases t₂ <;> simp [M] at h ⊢
    · fin_cases t₁ <;> fin_cases t₂ <;> simp [M] at h ⊢
    · fin_cases t₁ <;> fin_cases t₂ <;> simp [M] at h
  have hkkt : IsFreeKKT M xStar ζStar := by
    rw [isFreeKKT_iff, isFreePrimalFeasible_iff, isFreeDualFeasible_iff, isFreeCompSlack_iff,
      isEnergyBalanced_iff, isUnitBounded_iff, isFreeStorageFeasible_iff]
    refine ⟨⟨forall_fin2 ?_ ?_, ⟨fun _ ↦ forall_fin2 ?_ ?_, fun _ ↦ forall_fin2 ?_ ?_⟩,
        forall_fin2 ?_ ?_, forall_fin2 ?_ ?_, forall_fin2 (forall_fin2 ?_ ?_) (forall_fin2 ?_ ?_)⟩,
      ⟨fun _ ↦ forall_fin2 ?_ ?_, fun _ ↦ forall_fin2 ?_ ?_, forall_fin2 ?_ ?_,
        forall_fin2 (forall_fin2 ?_ ?_) (forall_fin2 ?_ ?_), forall_fin2 ?_ ?_,
        fun _ ↦ forall_fin2 ?_ ?_, fun _ ↦ forall_fin2 ?_ ?_, forall_fin2 ?_ ?_⟩,
      ⟨fun _ ↦ forall_fin2 ?_ ?_, fun _ ↦ forall_fin2 ?_ ?_, fun _ ↦ forall_fin2 ?_ ?_,
        fun _ ↦ forall_fin2 ?_ ?_, forall_fin2 ?_ ?_, forall_fin2 ?_ ?_⟩⟩
    all_goals dsimp [M, xStar, ζStar,
      MarketDispatch.toStorageDispatch_energy, MarketDispatch.toStorageDispatch_charge]
    all_goals simp
  refine ⟨M, xStar, ζStar, by simp [M], huniq, hkkt, mem_timeZoneOf_self _ _, rfl, ?_⟩
  intro ζ' hskkt hweak
  have hρ1 : ζ'.day1.rho ⟨0, by decide⟩ = 0 := by
    simpa [M] using split_day1_rho_eq_genCost hskkt () ⟨0, by decide⟩
      (by simp [xStar]) (by simp [M, xStar])
  have hnuLo2 : ζ'.day2.nuLo ⟨0, by decide⟩ = 0 :=
    (mul_eq_zero.mp (hskkt.day2.to_isFreeCompSlack.energy_nuLo ⟨0, by decide⟩)).resolve_left
      (by simp [xStar])
  have hnuHi2 : ζ'.day2.nuHi ⟨0, by decide⟩ = 0 :=
    (mul_eq_zero.mp
      (hskkt.day2.to_isFreeCompSlack.storageCap_sub_energy_nuHi ⟨0, by decide⟩)).resolve_left
      (by simp [M, xStar]; norm_num)
  have hρ2 : ζ'.day2.rho ⟨0, by decide⟩ = 0 := by
    have hlink := hskkt.day2.to_isFreeDualFeasible.timelinkLast (t := ⟨0, by decide⟩) rfl
    linarith
  rw [isWeakDual_iff] at hweak
  rcases hweak with ⟨_, _, hne⟩ | ⟨_, hlt⟩ | ⟨_, hgt⟩
  · exact hne (hρ1.trans hρ2.symm)
  · linarith
  · linarith

/-- **Sharpness of `ρ_H^* = ρ_{H+1}^*`**: when `ρ_H^* ≠ ρ_{H+1}^*`
(`e_H = 0` with `ρ_0^* = 5 > 2 = ρ_1^*`) and interior marginal generators fix both prices, all
other hypotheses of Theorem 1 hold yet no weak split-horizon dual exists. -/
theorem exists_no_weakDual_of_rho_ne :
    ∃ (M : EnergyMarket Unit Unit 3) (xStar : MarketDispatch Unit Unit 3)
      (ζStar : FreeMarketDual Unit Unit 3),
      0 < M.storageCap ∧
      AreBidsUnique M ∧
      IsFreeKKT M xStar ζStar ∧
      (⟨2, by decide⟩ : Fin 3) ∉ timeZoneOf ζStar.price ⟨1, by decide⟩ ∧
      ζStar.rho ⟨0, by decide⟩ ≠ ζStar.rho ⟨1, by decide⟩ ∧
      ∀ ζ' : SplitMarketDual Unit Unit 1 3,
        IsSplitKKT M 1 (by decide) (xStar.energy ⟨0, by decide⟩) xStar ζ' →
        ¬ IsWeakDual M 1 (by decide) (by decide) xStar ζ' := by
  let M : EnergyMarket Unit Unit 3 :=
    { storageCap := 2
      initEnergy := 0
      genCap := fun _ _ ↦ 2
      loadCap := fun _ t ↦ if (t : ℕ) = 2 then 2 else 1
      genCost := fun _ t ↦ if (t : ℕ) = 0 then 5 else if (t : ℕ) = 1 then 2 else 1
      loadUtil := fun _ t ↦ if (t : ℕ) = 0 then 10 else if (t : ℕ) = 1 then 11 else 12 }
  let xStar : MarketDispatch Unit Unit 3 :=
    { prod := fun _ t ↦ if (t : ℕ) = 2 then 2 else 1
      demand := fun _ t ↦ if (t : ℕ) = 2 then 2 else 1
      charge := fun _ ↦ 0
      energy := fun _ ↦ 0 }
  let ζStar : FreeMarketDual Unit Unit 3 :=
    { price := fun t ↦ if (t : ℕ) = 0 then 5 else if (t : ℕ) = 1 then 2 else 1
      muLo := fun _ _ ↦ 0
      muHi := fun _ _ ↦ 0
      chiLo := fun _ _ ↦ 0
      chiHi := fun _ t ↦ if (t : ℕ) = 0 then 5 else if (t : ℕ) = 1 then 9 else 11
      rho := fun t ↦ if (t : ℕ) = 0 then 5 else if (t : ℕ) = 1 then 2 else 1
      nuLo := fun t ↦ if (t : ℕ) = 0 then 3 else 1
      nuHi := fun _ ↦ 0 }
  have huniq : AreBidsUnique M := by
    rw [areBidsUnique_iff]
    refine ⟨fun _ t₁ _ t₂ h ↦ ⟨rfl, ?_⟩, fun _ t₁ _ t₂ h ↦ ⟨rfl, ?_⟩, fun _ t₁ _ t₂ h ↦ ?_⟩
    · fin_cases t₁ <;> fin_cases t₂ <;> simp [M] at h ⊢
    · fin_cases t₁ <;> fin_cases t₂ <;> simp [M] at h ⊢
    · fin_cases t₁ <;> fin_cases t₂ <;> simp [M] at h
  have hkkt : IsFreeKKT M xStar ζStar :=
    isFreeKKT_unit_fin3_interiorGen
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun t ↦ by fin_cases t <;> simp [M, xStar])
      (fun t ↦ by fin_cases t <;> simp [xStar])
      (fun t ↦ by fin_cases t <;> simp [M, xStar])
      (fun t ↦ by fin_cases t <;> simp [M])
      (fun t ↦ by fin_cases t <;> simp [M, xStar])
      (by simp [M, xStar]) (by simp [xStar]) (by simp [xStar])
      (fun t ↦ by fin_cases t <;> simp [M, ζStar])
      (fun t ↦ by fin_cases t <;> simp [M, ζStar] <;> norm_num)
      (fun t ↦ by fin_cases t <;> simp [ζStar])
      (by simp [ζStar]; norm_num) (by simp [ζStar]; norm_num) (by simp [ζStar])
      (fun t ↦ by fin_cases t <;> simp [ζStar])
      (fun t ↦ by fin_cases t <;> simp [ζStar])
      (fun t ↦ by fin_cases t <;> simp [xStar])
  have hdiff : (⟨2, by decide⟩ : Fin 3) ∉ timeZoneOf ζStar.price ⟨1, by decide⟩ :=
    not_mem_timeZoneOf_2_1 (by simp [ζStar])
  refine ⟨M, xStar, ζStar, by simp [M], huniq, hkkt, hdiff, by simp [ζStar], ?_⟩
  intro ζ' hskkt hweak
  have hρ1 : ζ'.day1.rho ⟨0, by decide⟩ = 5 := by
    simpa [M] using split_day1_rho_eq_genCost hskkt () ⟨0, by decide⟩
      (by simp [xStar]) (by simp [M, xStar])
  have hρ2 : ζ'.day2.rho ⟨0, by decide⟩ = 2 := by
    simpa [M] using split_day2_rho_eq_genCost hskkt () ⟨0, by decide⟩
      (by simp [xStar]) (by simp [M, xStar])
  rw [isWeakDual_iff] at hweak
  rcases hweak with ⟨he0, _, _⟩ | ⟨_, hlt⟩ | ⟨heS, _⟩
  · simp [xStar] at he0
  · linarith
  · simp [M, xStar] at heS

end NonVacuityAndSharpness

end Papers.arxiv_2210_05305
