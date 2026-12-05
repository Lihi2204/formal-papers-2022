module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustavo O. de Carvalho, Fábio P. Machado,
   "The coverage ratio of the frog model on complete graphs", arXiv:2210.04968v1,
   https://arxiv.org/abs/2210.04968. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2210_04968.AuxProcess
public import Papers.arxiv_2210_04968.Supercritical
public import Papers.arxiv_2210_04968.SupercriticalCoupling

import Papers.arxiv_2210_04968.EquivalenceAndChernoff
import Papers.arxiv_2210_04968.LukasiewiczHitting
import Papers.arxiv_2210_04968.Subcritical

/-!
# Supercritical Coverage Limits and Main Theorem (`p > 1 / 2`)

This module completes Section 3.2 and Theorem
 of de Carvalho and Machado (`arXiv:2210.04968v1`), deriving the upper
extinction tail $P(R > k_+) \to (2p - 1)/p$, the conditional linear coverage bound
$P(V_\infty \ge c_{\mathrm{lin}}(p) n \mid R > k_+) \to 1$, the unconditional limits for
`auxVisitedInfty` and `frogVisitedInfty` for all $p \in (1/2, 1]$, and the full two-phase theorem
`teorema_principal` on complete graphs $K_n$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2210_04968.tendsto_auxExtinctionTime_gt_kPlus`:
  $\lim_{n \to \infty} P(R > k_+(p, n)) = \frac{2p - 1}{p}$.
- `Papers.arxiv_2210_04968.tendsto_cond_auxVisitedInfty_ge_linear_of_gt_half`:
  $\lim_{n \to \infty} P(V_\infty \ge c_{\mathrm{lin}}(p) n \mid R > k_+(p, n)) = 1$.
- `Papers.arxiv_2210_04968.tendsto_auxVisitedInfty_le_kMinus_of_gt_half`,
  `Papers.arxiv_2210_04968.tendsto_auxVisitedInfty_ge_linear_of_gt_half`:
  unconditional supercritical limits for the auxiliary process on $K_{n+1}$.
- `Papers.arxiv_2210_04968.tendsto_frogVisitedInfty_le_mul_log_of_gt_half`,
  `Papers.arxiv_2210_04968.tendsto_frogVisitedInfty_ge_mul_card_of_gt_half`,
  `Papers.arxiv_2210_04968.teorema_principal_part_ii`,
  `Papers.arxiv_2210_04968.teorema_principal`:
  Theorem  part (ii) and the full two-phase theorem on $K_n$.

## Source correspondence

- `CovRatio-Out10.tex`:
  - Section 3.2 ( items (b) and (c)):
    `tendsto_auxExtinctionTime_gt_kPlus`, `tendsto_cond_auxVisitedInfty_ge_linear_of_gt_half`.
  - Section 1:
    `tendsto_frogVisitedInfty_le_mul_log_of_gt_half`,
    `tendsto_frogVisitedInfty_ge_mul_card_of_gt_half`, `teorema_principal_part_ii`,
    `teorema_principal`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory SimpleGraph Set
open scoped ENNReal Topology

namespace Papers.arxiv_2210_04968

/-! ### 4. Supercritical conditional and unconditional limits and Theorem 1.2(ii) -/

section MainSupercriticalLimits

private lemma floor_kPlus_lt_auxExtinctionTime_iff {V : Type*} [DecidableEq V] (v₀ : V)
    {ξ : ℕ → Bool × (V → V)} {p : unitInterval} (hp : 1 / 2 < (p : ℝ)) (n : ℕ) :
    (Nat.floor (supercritKPlus p n) : ℕ∞) < auxExtinctionTime v₀ ξ ↔
      ∀ r : ℕ, auxExtinctionTime v₀ ξ = (r : ℕ∞) → supercritKPlus p n < (r : ℝ) := by
  have hk_nn := supercritKPlus_nonneg hp n
  constructor
  · intro hlt r hr
    rw [hr, Nat.cast_lt] at hlt
    exact (Nat.floor_lt hk_nn).mp hlt
  · intro h
    cases hR : auxExtinctionTime v₀ ξ with
    | top => exact ENat.natCast_lt_top _
    | coe r =>
        rw [Nat.cast_lt]
        exact (Nat.floor_lt hk_nn).mpr (h r hR)

private lemma measureReal_gt_kPlus_le_linear_add_floor {p : unitInterval} (hp : 1 / 2 < (p : ℝ))
    (n : ℕ) :
    (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real
        {ξ | ∀ r : ℕ, auxExtinctionTime (0 : Fin (n + 1)) ξ = (r : ℕ∞) →
          supercritKPlus p n < (r : ℝ)} ≤
      (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real
        {ξ | supercritLinearVisitedCoeff p * (n : ℝ) ≤ (auxVisitedInfty (0 : Fin (n + 1)) ξ : ℝ)} +
      (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real
        {ξ | (auxPotVisited (0 : Fin (n + 1)) ξ (Nat.floor (supercritKPlus p n)) : ℝ) ≤
          supercritLinearVisitedCoeff p * (n : ℝ)} := by
  let P := frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p
  let B : Set (ℕ → Bool × (Fin (n + 1) → Fin (n + 1))) :=
    {ξ | supercritLinearVisitedCoeff p * (n : ℝ) ≤ (auxVisitedInfty (0 : Fin (n + 1)) ξ : ℝ)}
  let F : Set (ℕ → Bool × (Fin (n + 1) → Fin (n + 1))) :=
    {ξ | ∀ r : ℕ, auxExtinctionTime (0 : Fin (n + 1)) ξ = (r : ℕ∞) →
      supercritKPlus p n < (r : ℝ)}
  let L : Set (ℕ → Bool × (Fin (n + 1) → Fin (n + 1))) :=
    {ξ | (auxPotVisited (0 : Fin (n + 1)) ξ (Nat.floor (supercritKPlus p n)) : ℝ) ≤
      supercritLinearVisitedCoeff p * (n : ℝ)}
  have hFL_sub : F ⊆ B ∪ L := fun ξ hF ↦ by
    by_cases hBξ : ξ ∈ B
    · exact Or.inl hBξ
    · refine Or.inr ?_
      have hlt : (Nat.floor (supercritKPlus p n) : ℕ∞) < auxExtinctionTime 0 ξ :=
        (floor_kPlus_lt_auxExtinctionTime_iff 0 hp n).mpr hF
      have hV_le : (auxPotVisited 0 ξ (Nat.floor (supercritKPlus p n)) : ℝ) ≤
          (auxVisitedInfty 0 ξ : ℝ) := by
        exact_mod_cast auxPotVisited_le_auxVisitedInfty_of_le hlt.le
      have hBξ' : (auxVisitedInfty 0 ξ : ℝ) < supercritLinearVisitedCoeff p * (n : ℝ) :=
        not_le.mp hBξ
      exact hV_le.trans hBξ'.le
  exact (measureReal_mono hFL_sub (measure_ne_top P _)).trans (measureReal_union_le B L)

private lemma measureReal_auxVisitedInfty_le_add_ge_le_one {p : unitInterval} (n : ℕ)
    (hsep : supercritKMinus p n < supercritLinearVisitedCoeff p * (n : ℝ)) :
    (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real
        {ξ | (auxVisitedInfty (0 : Fin (n + 1)) ξ : ℝ) ≤ supercritKMinus p n} +
      (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real
        {ξ | supercritLinearVisitedCoeff p * (n : ℝ) ≤
          (auxVisitedInfty (0 : Fin (n + 1)) ξ : ℝ)} ≤ 1 := by
  let P := frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p
  let A : Set (ℕ → Bool × (Fin (n + 1) → Fin (n + 1))) :=
    {ξ | (auxVisitedInfty (0 : Fin (n + 1)) ξ : ℝ) ≤ supercritKMinus p n}
  let B : Set (ℕ → Bool × (Fin (n + 1) → Fin (n + 1))) :=
    {ξ | supercritLinearVisitedCoeff p * (n : ℝ) ≤ (auxVisitedInfty (0 : Fin (n + 1)) ξ : ℝ)}
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun ξ hA hB ↦ by
    simp only [Set.mem_ofPred_eq, A, B] at hA hB; linarith
  have hB_meas : MeasurableSet B := by
    change MeasurableSet ((auxVisitedInfty 0) ⁻¹'
      {k : ℕ | supercritLinearVisitedCoeff p * (n : ℝ) ≤ (k : ℝ)})
    exact (measurable_auxVisitedInfty 0) MeasurableSet.of_discrete
  rw [← measureReal_union hdisj hB_meas]
  exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

private lemma measureReal_frog_disj_le_one {p : unitInterval} (m : ℕ) {a b : ℝ} (hsep : a < b) :
    (frogWalkMeasure (⊤ : SimpleGraph (Fin (m + 1))) p).real
        {ω : Fin (m + 1) → ℕ → Bool × (Fin (m + 1) → Fin (m + 1)) |
          (frogVisitedInfty (0 : Fin (m + 1)) ω : ℝ) ≤ a} +
      (frogWalkMeasure (⊤ : SimpleGraph (Fin (m + 1))) p).real
        {ω : Fin (m + 1) → ℕ → Bool × (Fin (m + 1) → Fin (m + 1)) |
          b ≤ (frogVisitedInfty (0 : Fin (m + 1)) ω : ℝ)} ≤ 1 := by
  let P := frogWalkMeasure (⊤ : SimpleGraph (Fin (m + 1))) p
  let A : Set (Fin (m + 1) → ℕ → Bool × (Fin (m + 1) → Fin (m + 1))) :=
    {ω | (frogVisitedInfty (0 : Fin (m + 1)) ω : ℝ) ≤ a}
  let B : Set (Fin (m + 1) → ℕ → Bool × (Fin (m + 1) → Fin (m + 1))) :=
    {ω | b ≤ (frogVisitedInfty (0 : Fin (m + 1)) ω : ℝ)}
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun ω hA hB ↦ by
    simp only [Set.mem_ofPred_eq, A, B] at hA hB; linarith
  have hB_meas : MeasurableSet B := by
    change MeasurableSet ((frogVisitedInfty 0) ⁻¹' {k : ℕ | b ≤ (k : ℝ)})
    exact (measurable_frogVisitedInfty 0) MeasurableSet.of_discrete
  rw [← measureReal_union hdisj hB_meas]
  exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- Upper extinction-tail limit on `K_{n+1}`: for `1 / 2 < p`,
`lim_{n → ∞} P(R > k_+(p, n)) = (2p - 1) / p`. -/
theorem tendsto_auxExtinctionTime_gt_kPlus {p : unitInterval} (hp : 1 / 2 < (p : ℝ)) :
    Tendsto (fun n : ℕ ↦
        (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real
          {ξ : ℕ → Bool × (Fin (n + 1) → Fin (n + 1)) |
            ∀ r : ℕ, auxExtinctionTime (0 : Fin (n + 1)) ξ = (r : ℕ∞) →
              supercritKPlus p n < (r : ℝ)})
      atTop (𝓝 ((2 * (p : ℝ) - 1) / (p : ℝ))) := by
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hlim_eq : 1 - (1 - (p : ℝ)) / (p : ℝ) - 0 = (2 * (p : ℝ) - 1) / (p : ℝ) := by
    field_simp [hp0]; ring
  have hsub1 := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_auxExtinctionTime_lt_kMinus hp)
  have ht := hsub1.sub (tendsto_auxExtinctionTime_mem_Icc_zero hp)
  rw [hlim_eq] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_supercritKMinus_le_kPlus hp] with n hmp
  let P := frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p
  let E_gt : Set (ℕ → Bool × (Fin (n + 1) → Fin (n + 1))) :=
    {ξ | ∀ r : ℕ, auxExtinctionTime (0 : Fin (n + 1)) ξ = (r : ℕ∞) →
      supercritKPlus p n < (r : ℝ)}
  let E_lt : Set (ℕ → Bool × (Fin (n + 1) → Fin (n + 1))) :=
    {ξ | ∃ r : ℕ, auxExtinctionTime (0 : Fin (n + 1)) ξ = (r : ℕ∞) ∧
      (r : ℝ) < supercritKMinus p n}
  let E_win : Set (ℕ → Bool × (Fin (n + 1) → Fin (n + 1))) :=
    {ξ | ∃ r : ℕ, auxExtinctionTime (0 : Fin (n + 1)) ξ = (r : ℕ∞) ∧
      supercritKMinus p n ≤ (r : ℝ) ∧ (r : ℝ) ≤ supercritKPlus p n}
  have hgt_eq : E_gt =
      {ξ | (Nat.floor (supercritKPlus p n) : ℕ∞) < auxExtinctionTime (0 : Fin (n + 1)) ξ} := by
    ext ξ; exact (floor_kPlus_lt_auxExtinctionTime_iff 0 hp n).symm
  have hgt_meas : MeasurableSet E_gt := by
    rw [hgt_eq]
    change MeasurableSet ((auxExtinctionTime 0) ⁻¹'
      {a : ℕ∞ | (Nat.floor (supercritKPlus p n) : ℕ∞) < a})
    exact (measurable_auxExtinctionTime 0) MeasurableSet.of_discrete
  have hcompl : E_gtᶜ = E_lt ∪ E_win := by
    ext ξ
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, E_gt, E_lt, E_win]
    push Not
    constructor
    · rintro ⟨r, hr, hle⟩
      rcases lt_or_ge (r : ℝ) (supercritKMinus p n) with hlt | hge
      · exact Or.inl ⟨r, hr, hlt⟩
      · exact Or.inr ⟨r, hr, hge, hle⟩
    · rintro (⟨r, hr, hlt⟩ | ⟨r, hr, _, hle⟩)
      · exact ⟨r, hr, hlt.le.trans hmp⟩
      · exact ⟨r, hr, hle⟩
  have hdisj : Disjoint E_lt E_win :=
    Set.disjoint_left.mpr fun ξ ⟨r₁, hr₁, hlt⟩ ⟨r₂, hr₂, hge, _⟩ ↦ by
      have heq : r₁ = r₂ := Nat.cast_injective (hr₁.symm.trans hr₂)
      subst heq; linarith
  have hwin_meas : MeasurableSet E_win := by
    have hEq : E_win = (auxExtinctionTime (0 : Fin (n + 1))) ⁻¹'
        ((Nat.cast : ℕ → ℕ∞) '' {r : ℕ | supercritKMinus p n ≤ (r : ℝ) ∧
          (r : ℝ) ≤ supercritKPlus p n}) := by
      ext ξ
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_ofPred_eq, E_win]
      exact ⟨fun ⟨r, hR, hlo, hhi⟩ ↦ ⟨r, ⟨hlo, hhi⟩, hR.symm⟩,
        fun ⟨r, ⟨hlo, hhi⟩, hR⟩ ↦ ⟨r, hR.symm, hlo, hhi⟩⟩
    rw [hEq]
    exact (measurable_auxExtinctionTime 0) MeasurableSet.of_discrete
  have hPcompl : P.real E_gtᶜ = 1 - P.real E_gt := probReal_compl_eq_one_sub hgt_meas
  rw [hcompl, measureReal_union hdisj hwin_meas] at hPcompl
  linarith

/-- Conditional linear coverage limit above `k_+(p, n)`: for `1 / 2 < p`,
`lim_{n → ∞} P(V_\infty ≥ c_{lin}(p) * n | R > k_+(p, n)) = 1`. -/
theorem tendsto_cond_auxVisitedInfty_ge_linear_of_gt_half {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) :
    Tendsto (fun n : ℕ ↦
        ((frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p)[|
          {ξ : ℕ → Bool × (Fin (n + 1) → Fin (n + 1)) |
            ∀ r : ℕ, auxExtinctionTime (0 : Fin (n + 1)) ξ = (r : ℕ∞) →
              supercritKPlus p n < (r : ℝ)}]).real
          {ξ | supercritLinearVisitedCoeff p * (n : ℝ) ≤
            (auxVisitedInfty (0 : Fin (n + 1)) ξ : ℝ)})
      atTop (𝓝 1) := by
  have hp0 : 0 < (p : ℝ) := by linarith
  have hlim_pos : 0 < (2 * (p : ℝ) - 1) / (p : ℝ) := div_pos (by linarith) hp0
  have hgt_tend := tendsto_auxExtinctionTime_gt_kPlus hp
  have hlow_tend :
      Tendsto (fun n : ℕ ↦
          1 - (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real
            {ξ | (auxPotVisited (0 : Fin (n + 1)) ξ (Nat.floor (supercritKPlus p n)) : ℝ) ≤
              supercritLinearVisitedCoeff p * (n : ℝ)} /
            (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real
              {ξ | ∀ r : ℕ, auxExtinctionTime (0 : Fin (n + 1)) ξ = (r : ℕ∞) →
                supercritKPlus p n < (r : ℝ)})
        atTop (𝓝 1) := by
    have hdiv := (tendsto_auxPotVisited_floor_kPlus_le_zero hp).div hgt_tend hlim_pos.ne'
    rw [zero_div] at hdiv
    simpa only [sub_zero, Pi.div_apply] using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
  have hev_pos : ∀ᶠ n : ℕ in atTop,
      0 < (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real
        {ξ | ∀ r : ℕ, auxExtinctionTime (0 : Fin (n + 1)) ξ = (r : ℕ∞) →
          supercritKPlus p n < (r : ℝ)} :=
    hgt_tend.eventually (lt_mem_nhds hlim_pos)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tend tendsto_const_nhds ?_ ?_
  · filter_upwards [hev_pos] with n hn_pos
    let P := frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p
    let F : Set (ℕ → Bool × (Fin (n + 1) → Fin (n + 1))) :=
      {ξ | ∀ r : ℕ, auxExtinctionTime (0 : Fin (n + 1)) ξ = (r : ℕ∞) →
        supercritKPlus p n < (r : ℝ)}
    let B : Set (ℕ → Bool × (Fin (n + 1) → Fin (n + 1))) :=
      {ξ | supercritLinearVisitedCoeff p * (n : ℝ) ≤
        (auxVisitedInfty (0 : Fin (n + 1)) ξ : ℝ)}
    let L : Set (ℕ → Bool × (Fin (n + 1) → Fin (n + 1))) :=
      {ξ | (auxPotVisited (0 : Fin (n + 1)) ξ (Nat.floor (supercritKPlus p n)) : ℝ) ≤
        supercritLinearVisitedCoeff p * (n : ℝ)}
    have hF_ne0 : P F ≠ 0 := fun h0 ↦ by
      have hn_pos' : 0 < P.real F := hn_pos
      rw [measureReal_def, h0, ENNReal.toReal_zero] at hn_pos'
      exact lt_irrefl 0 hn_pos'
    have _ : IsProbabilityMeasure (P[|F]) := cond_isProbabilityMeasure hF_ne0
    have hB_meas : MeasurableSet B := by
      change MeasurableSet ((auxVisitedInfty 0) ⁻¹'
        {k : ℕ | supercritLinearVisitedCoeff p * (n : ℝ) ≤ (k : ℝ)})
      exact (measurable_auxVisitedInfty 0) MeasurableSet.of_discrete
    have hcond_eq : 1 - (P[|F]).real B = P.real (F ∩ Bᶜ) / P.real F := by
      rw [← probReal_compl_eq_one_sub hB_meas, measureReal_def, cond_apply' hB_meas.compl,
        ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def,
        div_eq_inv_mul]
    have hsub : F ∩ Bᶜ ⊆ L := by
      rintro ξ ⟨hF, hBc⟩
      have hlt : (Nat.floor (supercritKPlus p n) : ℕ∞) < auxExtinctionTime 0 ξ :=
        (floor_kPlus_lt_auxExtinctionTime_iff 0 hp n).mpr hF
      have hV_le : auxPotVisited 0 ξ (Nat.floor (supercritKPlus p n)) ≤ auxVisitedInfty 0 ξ :=
        auxPotVisited_le_auxVisitedInfty_of_le hlt.le
      have hBc' : (auxVisitedInfty 0 ξ : ℝ) < supercritLinearVisitedCoeff p * (n : ℝ) :=
        not_le.mp hBc
      have hcast : (auxPotVisited 0 ξ (Nat.floor (supercritKPlus p n)) : ℝ) ≤
          (auxVisitedInfty 0 ξ : ℝ) := by exact_mod_cast hV_le
      exact hcast.trans hBc'.le
    have hdiv_le : P.real (F ∩ Bᶜ) / P.real F ≤ P.real L / P.real F :=
      div_le_div_of_nonneg_right (measureReal_mono hsub (measure_ne_top P _)) hn_pos.le
    linarith
  · filter_upwards [hev_pos] with n hn_pos
    have hne0 : frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p
        {ξ | ∀ r : ℕ, auxExtinctionTime (0 : Fin (n + 1)) ξ = (r : ℕ∞) →
          supercritKPlus p n < (r : ℝ)} ≠ 0 := fun h0 ↦ by
      have hn' := hn_pos
      rw [measureReal_def, h0, ENNReal.toReal_zero] at hn'
      exact lt_irrefl 0 hn'
    have _ := cond_isProbabilityMeasure hne0
    exact measureReal_le_one

/-- Unconditional supercritical lower-tail limit for the auxiliary process on `K_{n+1}`:
for all `1 / 2 < p ≤ 1`, `lim_{n → ∞} P(V_\infty(aux) ≤ k_-(p, n)) = (1 - p) / p`. -/
theorem tendsto_auxVisitedInfty_le_kMinus_of_gt_half {p : unitInterval} (hp : 1 / 2 < (p : ℝ)) :
    Tendsto (fun n : ℕ ↦
        (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real
          {ξ : ℕ → Bool × (Fin (n + 1) → Fin (n + 1)) |
            (auxVisitedInfty (0 : Fin (n + 1)) ξ : ℝ) ≤ supercritKMinus p n})
      atTop (𝓝 ((1 - (p : ℝ)) / (p : ℝ))) := by
  have hp_ne : (p : ℝ) ≠ 0 := by linarith
  have h1_sub : 1 - (2 * (p : ℝ) - 1) / (p : ℝ) = (1 - (p : ℝ)) / (p : ℝ) := by
    field_simp [hp_ne]; ring
  have hlow_tend := tendsto_auxExtinctionTime_lt_kMinus hp
  have hgt_L_tend :
      Tendsto (fun n : ℕ ↦
          1 - ((frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real
              {ξ | ∀ r : ℕ, auxExtinctionTime (0 : Fin (n + 1)) ξ = (r : ℕ∞) →
                supercritKPlus p n < (r : ℝ)} -
            (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real
              {ξ | (auxPotVisited (0 : Fin (n + 1)) ξ (Nat.floor (supercritKPlus p n)) : ℝ) ≤
                supercritLinearVisitedCoeff p * (n : ℝ)}))
        atTop (𝓝 ((1 - (p : ℝ)) / (p : ℝ))) := by
    have hsub := (tendsto_auxExtinctionTime_gt_kPlus hp).sub
      (tendsto_auxPotVisited_floor_kPlus_le_zero hp)
    rw [sub_zero] at hsub
    have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub hsub
    rwa [h1_sub] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tend hgt_L_tend ?_ ?_
  · filter_upwards with n
    have hsub :
        {ξ : ℕ → Bool × (Fin (n + 1) → Fin (n + 1)) |
          ∃ r : ℕ, auxExtinctionTime (0 : Fin (n + 1)) ξ = (r : ℕ∞) ∧
            (r : ℝ) < supercritKMinus p n} ⊆
          {ξ | (auxVisitedInfty (0 : Fin (n + 1)) ξ : ℝ) ≤ supercritKMinus p n} :=
      fun _ ⟨_, hR, hr⟩ ↦ auxVisitedInfty_le_kMinus_of_lt 0 hR hr
    exact measureReal_mono hsub (measure_ne_top _ _)
  · filter_upwards [eventually_supercritKMinus_lt_linear hp] with n hsep
    have hAB := measureReal_auxVisitedInfty_le_add_ge_le_one n hsep
    have hFL := measureReal_gt_kPlus_le_linear_add_floor hp n
    linarith

/-- Unconditional supercritical linear-coverage limit for the auxiliary process on `K_{n+1}`:
for all `1 / 2 < p ≤ 1`,
`lim_{n → ∞} P(V_\infty(aux) ≥ supercritLinearVisitedCoeff p * n) = (2p - 1) / p`. -/
theorem tendsto_auxVisitedInfty_ge_linear_of_gt_half {p : unitInterval} (hp : 1 / 2 < (p : ℝ)) :
    Tendsto (fun n : ℕ ↦
        (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real
          {ξ : ℕ → Bool × (Fin (n + 1) → Fin (n + 1)) |
            supercritLinearVisitedCoeff p * (n : ℝ) ≤
              (auxVisitedInfty (0 : Fin (n + 1)) ξ : ℝ)})
      atTop (𝓝 ((2 * (p : ℝ) - 1) / (p : ℝ))) := by
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have h1_sub : 1 - (1 - (p : ℝ)) / (p : ℝ) = (2 * (p : ℝ) - 1) / (p : ℝ) := by
    field_simp [hp0]; ring
  have hlow_tend :
      Tendsto (fun n : ℕ ↦
          (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real
            {ξ | ∀ r : ℕ, auxExtinctionTime (0 : Fin (n + 1)) ξ = (r : ℕ∞) →
              supercritKPlus p n < (r : ℝ)} -
          (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real
            {ξ | (auxPotVisited (0 : Fin (n + 1)) ξ (Nat.floor (supercritKPlus p n)) : ℝ) ≤
              supercritLinearVisitedCoeff p * (n : ℝ)})
        atTop (𝓝 ((2 * (p : ℝ) - 1) / (p : ℝ))) := by
    simpa only [sub_zero] using
      (tendsto_auxExtinctionTime_gt_kPlus hp).sub (tendsto_auxPotVisited_floor_kPlus_le_zero hp)
  have hhigh_tend :
      Tendsto (fun n : ℕ ↦
          1 - (frogAuxMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real
            {ξ | (auxVisitedInfty (0 : Fin (n + 1)) ξ : ℝ) ≤ supercritKMinus p n})
        atTop (𝓝 ((2 * (p : ℝ) - 1) / (p : ℝ))) := by
    have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_auxVisitedInfty_le_kMinus_of_gt_half hp)
    rwa [h1_sub] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tend hhigh_tend ?_ ?_
  · filter_upwards with n
    have hFL := measureReal_gt_kPlus_le_linear_add_floor hp n
    linarith
  · filter_upwards [eventually_supercritKMinus_lt_linear hp] with n hsep
    have hAB := measureReal_auxVisitedInfty_le_add_ge_le_one n hsep
    linarith

/-- Supercritical lower-tail logarithmic limit for the synchronous frog model on $K_{n+1}$
(`Fin (n + 1)` with root `0`) for all `1 / 2 < p ≤ 1`:
`lim_{n → ∞} P(V_\infty(K_{n+1}) ≤ k_-(p, n)) = (1 - p) / p`. -/
theorem tendsto_frogVisitedInfty_le_mul_log_of_gt_half {p : unitInterval} (hp : 1 / 2 < (p : ℝ)) :
    Tendsto (fun n : ℕ ↦
        (frogWalkMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real
          {ω : Fin (n + 1) → ℕ → Bool × (Fin (n + 1) → Fin (n + 1)) |
            (frogVisitedInfty (0 : Fin (n + 1)) ω : ℝ) ≤ supercritKMinus p n})
      atTop (𝓝 ((1 - (p : ℝ)) / (p : ℝ))) := by
  rcases eq_or_lt_of_le p.2.2 with hp1_eq | hp1_lt
  · have hp1 : p = 1 := Subtype.ext hp1_eq
    rw [hp1]
    have hval : ((1 - ((1 : unitInterval) : ℝ)) / ((1 : unitInterval) : ℝ)) = 0 := by norm_num
    rw [hval]
    have hev_lt : ∀ᶠ n : ℕ in atTop, supercritKMinus (1 : unitInterval) n < (n + 1 : ℝ) := by
      have hratio : ∀ᶠ n : ℕ in atTop,
          supercritKMinus (1 : unitInterval) n / (n : ℝ) < 1 :=
        (tendsto_supercritKMinus_div_atTop 1).eventually (gt_mem_nhds one_pos)
      filter_upwards [hratio, eventually_ge_atTop 1] with n hn _
      have hn_pos : (0 : ℝ) < n := by positivity
      linarith [(div_lt_iff₀ hn_pos).mp hn]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev_lt] with n hlt
    have hae := frogVisitedInfty_eq_card_ae_of_eq_one
      (⊤ : SimpleGraph (Fin (n + 1))) (SimpleGraph.connected_top) (0 : Fin (n + 1))
    have hnull :
        frogWalkMeasure (⊤ : SimpleGraph (Fin (n + 1))) 1
          {ω | (frogVisitedInfty (0 : Fin (n + 1)) ω : ℝ) ≤ supercritKMinus 1 n} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae)
      simp only [Set.mem_ofPred_eq, Fintype.card_fin] at hω ⊢
      intro heq
      rw [heq, Nat.cast_add, Nat.cast_one] at hω
      linarith
    simp [measureReal_def, hnull]
  · have ht := tendsto_auxVisitedInfty_le_kMinus_of_gt_half hp
    refine ht.congr fun n ↦ ?_
    exact (measureReal_frogVisitedInfty_le_eq (⊤ : SimpleGraph (Fin (n + 1))) 0 hp1_lt
      (supercritKMinus p n)).symm

/-- Supercritical linear-coverage limit for the synchronous frog model on $K_{n+1}$
(`Fin (n + 1)` with root `0`) for all `1 / 2 < p ≤ 1`:
`lim_{n → ∞} P(V_\infty(K_{n+1}) ≥ supercritLinearVisitedCoeff p * n) = (2p - 1) / p`. -/
theorem tendsto_frogVisitedInfty_ge_mul_card_of_gt_half {p : unitInterval} (hp : 1 / 2 < (p : ℝ)) :
    Tendsto (fun n : ℕ ↦
        (frogWalkMeasure (⊤ : SimpleGraph (Fin (n + 1))) p).real
          {ω : Fin (n + 1) → ℕ → Bool × (Fin (n + 1) → Fin (n + 1)) |
            supercritLinearVisitedCoeff p * (n : ℝ) ≤
              (frogVisitedInfty (0 : Fin (n + 1)) ω : ℝ)})
      atTop (𝓝 ((2 * (p : ℝ) - 1) / (p : ℝ))) := by
  rcases eq_or_lt_of_le p.2.2 with hp1_eq | hp1_lt
  · have hp1 : p = 1 := Subtype.ext hp1_eq
    rw [hp1]
    have hval : ((2 * ((1 : unitInterval) : ℝ) - 1) / ((1 : unitInterval) : ℝ)) = 1 := by
      norm_num
    rw [hval]
    refine tendsto_const_nhds.congr fun n ↦ ?_
    have hae := frogVisitedInfty_eq_card_ae_of_eq_one
      (⊤ : SimpleGraph (Fin (n + 1))) (SimpleGraph.connected_top) (0 : Fin (n + 1))
    have hhalf : (1 / 2 : ℝ) < ((1 : unitInterval) : ℝ) := by norm_num
    have hcoo := (supercritLinearVisitedCoeff_mem_Ioo hhalf).2
    have hsub :
        {ω : Fin (n + 1) → ℕ → Bool × (Fin (n + 1) → Fin (n + 1)) |
          frogVisitedInfty (0 : Fin (n + 1)) ω = Fintype.card (Fin (n + 1))} ⊆
          {ω | supercritLinearVisitedCoeff (1 : unitInterval) * (n : ℝ) ≤
            (frogVisitedInfty (0 : Fin (n + 1)) ω : ℝ)} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Fintype.card_fin] at hω ⊢
      rw [hω, Nat.cast_add, Nat.cast_one]
      have hle : supercritLinearVisitedCoeff (1 : unitInterval) * (n : ℝ) ≤ (n : ℝ) :=
        mul_le_of_le_one_left (Nat.cast_nonneg n) hcoo.le
      linarith
    have hle1 :
        (frogWalkMeasure (⊤ : SimpleGraph (Fin (n + 1))) 1).real
          {ω | supercritLinearVisitedCoeff 1 * (n : ℝ) ≤
            (frogVisitedInfty (0 : Fin (n + 1)) ω : ℝ)} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    have hge1 :
        1 ≤ (frogWalkMeasure (⊤ : SimpleGraph (Fin (n + 1))) 1).real
          {ω | supercritLinearVisitedCoeff 1 * (n : ℝ) ≤
            (frogVisitedInfty (0 : Fin (n + 1)) ω : ℝ)} := by
      have hprob1 :
          (frogWalkMeasure (⊤ : SimpleGraph (Fin (n + 1))) 1).real
            {ω | frogVisitedInfty (0 : Fin (n + 1)) ω = Fintype.card (Fin (n + 1))} = 1 := by
        have hmeas : MeasurableSet
            {ω : Fin (n + 1) → ℕ → Bool × (Fin (n + 1) → Fin (n + 1)) |
              frogVisitedInfty (0 : Fin (n + 1)) ω ≠ Fintype.card (Fin (n + 1))} := by
          change MeasurableSet ((frogVisitedInfty 0) ⁻¹' {k : ℕ | k ≠ Fintype.card (Fin (n + 1))})
          exact (measurable_frogVisitedInfty 0) MeasurableSet.of_discrete
        have hc :
            {ω : Fin (n + 1) → ℕ → Bool × (Fin (n + 1) → Fin (n + 1)) |
              frogVisitedInfty (0 : Fin (n + 1)) ω = Fintype.card (Fin (n + 1))} =
              ({ω | frogVisitedInfty (0 : Fin (n + 1)) ω ≠ Fintype.card (Fin (n + 1))})ᶜ := by
          ext ω; simp
        rw [measureReal_def, hc, prob_compl_eq_one_sub hmeas, ae_iff.mp hae, tsub_zero,
          ENNReal.toReal_one]
      exact hprob1.symm.trans_le (measureReal_mono hsub (measure_ne_top _ _))
    exact (le_antisymm hle1 hge1).symm
  · have ht := tendsto_auxVisitedInfty_ge_linear_of_gt_half hp
    refine ht.congr fun n ↦ ?_
    exact (measureReal_frogVisitedInfty_ge_eq (⊤ : SimpleGraph (Fin (n + 1))) 0 hp1_lt
      (supercritLinearVisitedCoeff p * (n : ℝ))).symm

/-- Supercritical phase transition on $n$-vertex complete graphs $K_n$ (`Fin n` for `n ≥ 1`, with
root `0`): for `1 / 2 < p`, there exist constants `c > 0` and `c' ∈ (0, 1)` such that
`lim_{n → ∞} P(V_\infty(K_n) ≤ c log n) = (1 - p) / p` and
`lim_{n → ∞} P(V_\infty(K_n) ≥ c' n) = (2p - 1) / p`. -/
theorem teorema_principal_part_ii {p : unitInterval} (hp : 1 / 2 < (p : ℝ)) :
    ∃ c > (0 : ℝ), ∃ c' ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun n : ℕ ↦
          if hn : 0 < n then
            (frogWalkMeasure (⊤ : SimpleGraph (Fin n)) p).real
              {ω : Fin n → ℕ → Bool × (Fin n → Fin n) |
                (frogVisitedInfty ⟨0, hn⟩ ω : ℝ) ≤ c * Real.log (n : ℝ)}
          else 0)
        atTop (𝓝 ((1 - (p : ℝ)) / (p : ℝ))) ∧
      Tendsto (fun n : ℕ ↦
          if hn : 0 < n then
            (frogWalkMeasure (⊤ : SimpleGraph (Fin n)) p).real
              {ω : Fin n → ℕ → Bool × (Fin n → Fin n) |
                c' * (n : ℝ) ≤ (frogVisitedInfty ⟨0, hn⟩ ω : ℝ)}
          else 0)
        atTop (𝓝 ((2 * (p : ℝ) - 1) / (p : ℝ))) := by
  let c : ℝ := supercritKMinusCoeff p
  let c' : ℝ := supercritLinearVisitedCoeff p / 2
  have hc_pos : 0 < c := supercritKMinusCoeff_pos hp
  have hcoo := supercritLinearVisitedCoeff_mem_Ioo hp
  have hc'_lt1 : c' < 1 := by dsimp only [c']; linarith [hcoo.2]
  have hc'_mem : c' ∈ Set.Ioo (0 : ℝ) 1 := ⟨half_pos hcoo.1, hc'_lt1⟩
  refine ⟨c, hc_pos, c', hc'_mem, ?_, ?_⟩
  · have hp0 : (p : ℝ) ≠ 0 := by linarith
    have h1_sub : 1 - (2 * (p : ℝ) - 1) / (p : ℝ) = (1 - (p : ℝ)) / (p : ℝ) := by
      field_simp [hp0]; ring
    have hlog_div :
        Tendsto (fun m : ℕ ↦ Real.log ((m + 1 : ℕ) : ℝ) / (m : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ ↦ Real.log ((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ))
          atTop (𝓝 0) :=
        ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).congr fun m ↦ by
            simp
      have h2 : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) / (m : ℝ)) atTop (𝓝 1) := by
        have hinv : Tendsto (fun m : ℕ ↦ (1 : ℝ) + (m : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
        rw [add_zero] at hinv
        refine hinv.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with m hm1
        have hm0 : (m : ℝ) ≠ 0 := by positivity
        push_cast; field_simp [hm0]
      simpa only [zero_mul] using (h1.mul h2).congr' (by
        filter_upwards [eventually_ge_atTop 1] with m hm1
        have hm1' : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hm1'])
    have hev_sep : ∀ᶠ m : ℕ in atTop,
        c * Real.log ((m + 1 : ℕ) : ℝ) < supercritLinearVisitedCoeff p * (m : ℝ) := by
      have hc0 : c * 0 = 0 := mul_zero c
      have hmul : Tendsto (fun m : ℕ ↦ c * (Real.log ((m + 1 : ℕ) : ℝ) / (m : ℝ))) atTop (𝓝 0) :=
        hc0 ▸ hlog_div.const_mul c
      have hratio : ∀ᶠ m : ℕ in atTop,
          c * (Real.log ((m + 1 : ℕ) : ℝ) / (m : ℝ)) < supercritLinearVisitedCoeff p :=
        hmul.eventually (gt_mem_nhds hcoo.1)
      filter_upwards [hratio, eventually_ge_atTop 1] with m hm _
      have hm_pos : (0 : ℝ) < m := by positivity
      rw [← mul_div_assoc] at hm
      exact (div_lt_iff₀ hm_pos).mp hm
    have hlow := tendsto_frogVisitedInfty_le_mul_log_of_gt_half hp
    have hhigh :
        Tendsto (fun m : ℕ ↦
            1 - (frogWalkMeasure (⊤ : SimpleGraph (Fin (m + 1))) p).real
              {ω : Fin (m + 1) → ℕ → Bool × (Fin (m + 1) → Fin (m + 1)) |
                supercritLinearVisitedCoeff p * (m : ℝ) ≤
                  (frogVisitedInfty (0 : Fin (m + 1)) ω : ℝ)})
          atTop (𝓝 ((1 - (p : ℝ)) / (p : ℝ))) := by
      have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_frogVisitedInfty_ge_mul_card_of_gt_half hp)
      rwa [h1_sub] at ht
    rw [← tendsto_add_atTop_iff_nat 1]
    have hmid :
        Tendsto (fun m : ℕ ↦
            (frogWalkMeasure (⊤ : SimpleGraph (Fin (m + 1))) p).real
              {ω : Fin (m + 1) → ℕ → Bool × (Fin (m + 1) → Fin (m + 1)) |
                (frogVisitedInfty (0 : Fin (m + 1)) ω : ℝ) ≤
                  c * Real.log ((m + 1 : ℕ) : ℝ)})
          atTop (𝓝 ((1 - (p : ℝ)) / (p : ℝ))) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with m hm1
        have hlog_le : supercritKMinus p m ≤ c * Real.log ((m + 1 : ℕ) : ℝ) := by
          rw [supercritKMinus_def]
          refine mul_le_mul_of_nonneg_left ?_ hc_pos.le
          exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ m)
        have hsub :
            {ω : Fin (m + 1) → ℕ → Bool × (Fin (m + 1) → Fin (m + 1)) |
              (frogVisitedInfty (0 : Fin (m + 1)) ω : ℝ) ≤ supercritKMinus p m} ⊆
              {ω | (frogVisitedInfty (0 : Fin (m + 1)) ω : ℝ) ≤
                c * Real.log ((m + 1 : ℕ) : ℝ)} :=
          fun _ hω ↦ hω.trans hlog_le
        exact measureReal_mono hsub (measure_ne_top _ _)
      · filter_upwards [hev_sep] with m hsep
        have hAB := measureReal_frog_disj_le_one (p := p) m hsep
        linarith
    refine hmid.congr fun m ↦ ?_
    have hm : 0 < m + 1 := Nat.succ_pos m
    simp only [hm, ↓reduceDIte]
    rfl
  · have hp0 : (p : ℝ) ≠ 0 := by linarith
    have h1_sub : 1 - (1 - (p : ℝ)) / (p : ℝ) = (2 * (p : ℝ) - 1) / (p : ℝ) := by
      field_simp [hp0]; ring
    have hk_div_succ :
        Tendsto (fun m : ℕ ↦ supercritKMinus p m / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      have hratio : Tendsto (fun m : ℕ ↦ (m : ℝ) / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
        have hinv : Tendsto (fun m : ℕ ↦ (1 : ℝ) - ((m + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub
            (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
              (tendsto_add_atTop_nat 1)))
        rw [sub_zero] at hinv
        refine hinv.congr fun m ↦ ?_
        have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast; field_simp [hm1]; ring
      simpa only [zero_mul] using ((tendsto_supercritKMinus_div_atTop p).mul hratio).congr' (by
        filter_upwards [eventually_ge_atTop 1] with m hm1
        have hm0 : (m : ℝ) ≠ 0 := by positivity
        field_simp [hm0])
    have hev_sep : ∀ᶠ m : ℕ in atTop, supercritKMinus p m < c' * ((m + 1 : ℕ) : ℝ) := by
      have hratio : ∀ᶠ m : ℕ in atTop, supercritKMinus p m / ((m + 1 : ℕ) : ℝ) < c' :=
        hk_div_succ.eventually (gt_mem_nhds hc'_mem.1)
      filter_upwards [hratio] with m hm
      have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      exact (div_lt_iff₀ hm1).mp hm
    have hlow := tendsto_frogVisitedInfty_ge_mul_card_of_gt_half hp
    have hhigh :
        Tendsto (fun m : ℕ ↦
            1 - (frogWalkMeasure (⊤ : SimpleGraph (Fin (m + 1))) p).real
              {ω : Fin (m + 1) → ℕ → Bool × (Fin (m + 1) → Fin (m + 1)) |
                (frogVisitedInfty (0 : Fin (m + 1)) ω : ℝ) ≤ supercritKMinus p m})
          atTop (𝓝 ((2 * (p : ℝ) - 1) / (p : ℝ))) := by
      have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_frogVisitedInfty_le_mul_log_of_gt_half hp)
      rwa [h1_sub] at ht
    rw [← tendsto_add_atTop_iff_nat 1]
    have hmid :
        Tendsto (fun m : ℕ ↦
            (frogWalkMeasure (⊤ : SimpleGraph (Fin (m + 1))) p).real
              {ω : Fin (m + 1) → ℕ → Bool × (Fin (m + 1) → Fin (m + 1)) |
                c' * ((m + 1 : ℕ) : ℝ) ≤ (frogVisitedInfty (0 : Fin (m + 1)) ω : ℝ)})
          atTop (𝓝 ((2 * (p : ℝ) - 1) / (p : ℝ))) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with m hm1
        have hmul : c' * ((m + 1 : ℕ) : ℝ) ≤ supercritLinearVisitedCoeff p * (m : ℝ) := by
          dsimp only [c']
          have hm_le : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
            have : m + 1 ≤ 2 * m := by omega
            exact_mod_cast this
          calc
            supercritLinearVisitedCoeff p / 2 * ((m + 1 : ℕ) : ℝ)
                ≤ supercritLinearVisitedCoeff p / 2 * (2 * (m : ℝ)) :=
              mul_le_mul_of_nonneg_left hm_le (half_pos hcoo.1).le
            _ = supercritLinearVisitedCoeff p * (m : ℝ) := by ring
        have hsub :
            {ω : Fin (m + 1) → ℕ → Bool × (Fin (m + 1) → Fin (m + 1)) |
              supercritLinearVisitedCoeff p * (m : ℝ) ≤
                (frogVisitedInfty (0 : Fin (m + 1)) ω : ℝ)} ⊆
              {ω | c' * ((m + 1 : ℕ) : ℝ) ≤ (frogVisitedInfty (0 : Fin (m + 1)) ω : ℝ)} :=
          fun _ hω ↦ hmul.trans hω
        exact measureReal_mono hsub (measure_ne_top _ _)
      · filter_upwards [hev_sep] with m hsep
        have hAB := measureReal_frog_disj_le_one (p := p) m hsep
        linarith
    refine hmid.congr fun m ↦ ?_
    have hm : 0 < m + 1 := Nat.succ_pos m
    simp only [hm, ↓reduceDIte]
    rfl

/-- Complete-graph coverage dichotomy on $n$-vertex complete graphs $K_n$:
(i) for `p ≤ 1 / 2`, every divergent function `f n → +∞` gives `P(V_\infty(K_n) ≤ f n) → 1`;
(ii) for `1 / 2 < p`, there exist `c > 0` and `c' ∈ (0, 1)` with
`P(V_\infty(K_n) ≤ c log n) → (1 - p) / p` and `P(V_\infty(K_n) ≥ c' n) → (2p - 1) / p`. -/
theorem teorema_principal (p : unitInterval) :
    ((p : ℝ) ≤ 1 / 2 → ∀ f : ℕ → ℝ, Tendsto f atTop atTop →
      Tendsto (fun n : ℕ ↦
          if hn : 0 < n then
            (frogWalkMeasure (⊤ : SimpleGraph (Fin n)) p).real
              {ω : Fin n → ℕ → Bool × (Fin n → Fin n) |
                (frogVisitedInfty ⟨0, hn⟩ ω : ℝ) ≤ f n}
          else 1)
        atTop (𝓝 1)) ∧
    (1 / 2 < (p : ℝ) → ∃ c > (0 : ℝ), ∃ c' ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun n : ℕ ↦
          if hn : 0 < n then
            (frogWalkMeasure (⊤ : SimpleGraph (Fin n)) p).real
              {ω : Fin n → ℕ → Bool × (Fin n → Fin n) |
                (frogVisitedInfty ⟨0, hn⟩ ω : ℝ) ≤ c * Real.log (n : ℝ)}
          else 0)
        atTop (𝓝 ((1 - (p : ℝ)) / (p : ℝ))) ∧
      Tendsto (fun n : ℕ ↦
          if hn : 0 < n then
            (frogWalkMeasure (⊤ : SimpleGraph (Fin n)) p).real
              {ω : Fin n → ℕ → Bool × (Fin n → Fin n) |
                c' * (n : ℝ) ≤ (frogVisitedInfty ⟨0, hn⟩ ω : ℝ)}
          else 0)
        atTop (𝓝 ((2 * (p : ℝ) - 1) / (p : ℝ)))) :=
  ⟨fun hp f hf ↦ teorema_principal_part_i (f := f) hp hf, fun hp ↦ teorema_principal_part_ii hp⟩

end MainSupercriticalLimits

end Papers.arxiv_2210_04968
