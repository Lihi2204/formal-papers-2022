module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Kravitz, M. Brio, J. -G. Caputo,
   "Localized eigenvectors on metric graphs", arXiv:2203.09635 (v1),
   https://arxiv.org/abs/2203.09635. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2203_09635.ExactConfigurations
public import Mathlib.Analysis.Complex.Basic

/-!
# Localization Criterion $\mathcal{L}_q$, Inverse Participation Ratio, and Boundary Preservation

This module formalizes Section 2 (`\eqref{ej}`), Section 4 (`\eqref{loc}`–`\eqref{ipr}`,
Table 6 `\label{tabloc}`), and Section 4.1 (`\eqref{radcon}`) of `arXiv:2203.09635v1`:
1. **$L^2$ norm ratio $e_q(j)$, energy density $E^q_j$, and localization criterion
   $\mathcal{L}_q$**: `edgeNormRatio`, `edgeEnergyDensity`, `localizationCriterion`, exact
   active-arc formula `localizationCriterion_eq_inv_card_of_equal_amplitude`
   ($1/\mathcal{L}_q = |S|$), and upper bound `localizationCriterion_le_half_of_two_equal_arcs`
   ($\mathcal{L}_q \le 1/2$).
2. **Inverse Participation Ratio $\mathrm{IPR}_q$ and Table 6 (`\label{tabloc}`)**:
   `inverseParticipationRatio`, `inverseParticipationRatio_eq_of_equal_amplitude`, and exact
   closed-form evaluations `table6_two_leaves`, `table6_triangle`, and `table6_quadrilateral`.
3. **Sommerfeld transparent radiation condition and Neumann boundary preservation (Section 4.1,
   `\eqref{radcon}`)**: `SatisfiesSommerfeldAtEndpoint`, `SatisfiesSommerfeldAtVertex`,
   `SatisfiesNeumannAtVertex`, and `localized_satisfies_sommerfeld_and_neumann`.

## Main declarations

- `Papers.«arxiv-2203.09635».edgeNormRatio`
- `Papers.«arxiv-2203.09635».edgeEnergyDensity`
- `Papers.«arxiv-2203.09635».localizationCriterion`
- `Papers.«arxiv-2203.09635».localizationCriterion_eq_inv_card_of_equal_amplitude`
- `Papers.«arxiv-2203.09635».localizationCriterion_le_half_of_two_equal_arcs`
- `Papers.«arxiv-2203.09635».inverseParticipationRatio`
- `Papers.«arxiv-2203.09635».table6_two_leaves`
- `Papers.«arxiv-2203.09635».table6_triangle`
- `Papers.«arxiv-2203.09635».table6_quadrilateral`
- `Papers.«arxiv-2203.09635».SatisfiesSommerfeldAtEndpoint`
- `Papers.«arxiv-2203.09635».SatisfiesSommerfeldAtVertex`
- `Papers.«arxiv-2203.09635».SatisfiesNeumannAtVertex`
- `Papers.«arxiv-2203.09635».localized_satisfies_sommerfeld_and_neumann`

## Source correspondence

Corresponds to Eq. `\eqref{ej}` and Section 4 of `loca.tex`
(`arXiv:2203.09635v1`):
- Eq. `\eqref{ej}`: `edgeNormRatio`, `edgeNormRatio_nonneg`, `sum_edgeNormRatio_eq_one`.
- Eqs. `\eqref{loc}` and `\eqref{eqj}`: `edgeEnergyDensity`, `localizationCriterion`,
  `localizationCriterion_eq_inv_card_of_equal_amplitude`,
  `localizationCriterion_le_half_of_two_equal_arcs`.
- Eq. `\eqref{ipr}` and Table `\label{tabloc}`: `inverseParticipationRatio`, `table6_two_leaves`,
  `table6_triangle`, `table6_quadrilateral`.
- Section 4.1 (`\label{radcon}`): `SatisfiesSommerfeldAtEndpoint`,
  `SatisfiesSommerfeldAtVertex`, `SatisfiesNeumannAtVertex`,
  `localized_satisfies_sommerfeld_and_neumann`.
-/

@[expose] public section

namespace Papers.arxiv_2203_09635

noncomputable section

open Set

/-! ### 1. $L^2$ Norm Ratio, Edge Energy Density, and Localization Criterion $\mathcal{L}_q$ -/

section LocalizationCriterion

variable {V BEdge : Type*} (G : MetricGraph V BEdge Empty)

/-- Edge $L^2$ norm ratio `e_q(j) = \langle V^q_j, V^q_j \rangle / \langle V^q, V^q \rangle`
(Eq. `\eqref{ej}`). -/
def edgeNormRatio [Fintype BEdge] (k : ℝ) (X : HarmonicState BEdge) (j : BEdge) : ℝ :=
  edgeNormSq G k X j / graphNormSq G k X

lemma edgeNormRatio_nonneg [Fintype BEdge] (k : ℝ) (X : HarmonicState BEdge) (j : BEdge) :
    0 ≤ edgeNormRatio G k X j :=
  div_nonneg (edgeNormSq_nonneg G k X j) (graphNormSq_nonneg G k X)

theorem sum_edgeNormRatio_eq_one [Fintype BEdge] {k : ℝ} {X : HarmonicState BEdge}
    (hnorm : graphNormSq G k X ≠ 0) :
    ∑ j : BEdge, edgeNormRatio G k X j = 1 := by
  simp only [edgeNormRatio, ← Finset.sum_div, graphNormSq]
  exact div_self hnorm

/-- Length-normalized edge energy density
`E^q_j = (\langle V^q_j, V^q_j \rangle / l_j) / \sum_m (\langle V^q_m, V^q_m \rangle / l_m)`
(Eq. `\eqref{eqj}`). -/
def edgeEnergyDensity [Fintype BEdge] (k : ℝ) (X : HarmonicState BEdge) (j : BEdge) : ℝ :=
  (edgeNormSq G k X j / G.edgeLen j) /
    (∑ m : BEdge, edgeNormSq G k X m / G.edgeLen m)

lemma edgeEnergyDensity_nonneg [Fintype BEdge] (k : ℝ) (X : HarmonicState BEdge) (j : BEdge) :
    0 ≤ edgeEnergyDensity G k X j := by
  refine div_nonneg (div_nonneg (edgeNormSq_nonneg G k X j) (G.edgeLen_pos j).le) ?_
  exact Finset.sum_nonneg fun m _ ↦ div_nonneg (edgeNormSq_nonneg G k X m) (G.edgeLen_pos m).le

theorem sum_edgeEnergyDensity_eq_one [Fintype BEdge] {k : ℝ} {X : HarmonicState BEdge}
    (hden : ∑ m : BEdge, edgeNormSq G k X m / G.edgeLen m ≠ 0) :
    ∑ j : BEdge, edgeEnergyDensity G k X j = 1 := by
  simp only [edgeEnergyDensity, ← Finset.sum_div]
  exact div_self hden

/-- Localization criterion `\mathcal{L}_q = \max_j E^q_j` (Eq. `\eqref{loc}`). -/
def localizationCriterion [Fintype BEdge] [Nonempty BEdge]
    (k : ℝ) (X : HarmonicState BEdge) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (edgeEnergyDensity G k X)

/-- On any equal-amplitude standing-wave state (`B = 0`, `2 k l_e ∈ π ℤ` for `e ∈ S`,
`A_e^2 = c^2 > 0` for `e ∈ S` and `A_e = 0` for `e ∉ S`), the edge energy density is
`E^q_j = 1 / |S|` on `S` and `0` outside `S`. -/
theorem edgeEnergyDensity_eq_of_equal_amplitude [Fintype BEdge] [DecidableEq BEdge]
    {k c : ℝ} (hk : k ≠ 0) (hc : c ≠ 0)
    (X : HarmonicState BEdge) (hB : ∀ e : BEdge, X.B e = 0)
    {S : Finset BEdge} (hS : S.Nonempty)
    (hquant : ∀ e ∈ S, ∃ m : ℤ, 2 * k * G.edgeLen e = m * Real.pi)
    (hA_in : ∀ e ∈ S, X.A e ^ 2 = c ^ 2)
    (hA_out : ∀ e ∉ S, X.A e = 0) :
    ∀ j : BEdge, edgeEnergyDensity G k X j = if j ∈ S then (S.card : ℝ)⁻¹ else 0 := by
  have hterm : ∀ e : BEdge,
      edgeNormSq G k X e / G.edgeLen e = if e ∈ S then (1 / 2 : ℝ) * c ^ 2 else 0 := by
    intro e
    by_cases he : e ∈ S
    · obtain ⟨m, hm⟩ := hquant e he
      rw [edgeNormSq_sin_eq_half_len G hk X e (hB e) hm, hA_in e he]
      have hl : G.edgeLen e ≠ 0 := G.edgeLen_ne_zero e
      simp only [he, ↓reduceIte]
      field_simp
    · rw [edgeNormSq_eq_trig G hk X e, hA_out e he, hB e]
      simp [he]
  have hsum : (∑ m : BEdge, edgeNormSq G k X m / G.edgeLen m) =
      (S.card : ℝ) * ((1 / 2 : ℝ) * c ^ 2) := by
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hc2_pos : (0 : ℝ) < (1 / 2 : ℝ) * c ^ 2 := by positivity
  intro j
  simp only [edgeEnergyDensity, hterm j, hsum]
  by_cases hj : j ∈ S
  · simp only [hj, ↓reduceIte]
    field_simp
  · simp [hj]

/-- **Section 4 active-arc count formula (line 871)**: for an equal-amplitude standing-wave
mode supported on `S` (`S.Nonempty`), `\mathcal{L}_q = 1 / |S|`, so `1 / \mathcal{L}_q = |S|`
equals the number of active arcs. -/
theorem localizationCriterion_eq_inv_card_of_equal_amplitude
    [Fintype BEdge] [Nonempty BEdge]
    {k c : ℝ} (hk : k ≠ 0) (hc : c ≠ 0)
    (X : HarmonicState BEdge) (hB : ∀ e : BEdge, X.B e = 0)
    {S : Finset BEdge} (hS : S.Nonempty)
    (hquant : ∀ e ∈ S, ∃ m : ℤ, 2 * k * G.edgeLen e = m * Real.pi)
    (hA_in : ∀ e ∈ S, X.A e ^ 2 = c ^ 2)
    (hA_out : ∀ e ∉ S, X.A e = 0) :
    localizationCriterion G k X = (S.card : ℝ)⁻¹ ∧
      1 / localizationCriterion G k X = (S.card : ℝ) := by
  let _ : DecidableEq BEdge := Classical.decEq BEdge
  have hE := edgeEnergyDensity_eq_of_equal_amplitude G hk hc X hB hS hquant hA_in hA_out
  have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hL : localizationCriterion G k X = (S.card : ℝ)⁻¹ := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun j _ ↦ ?_
      rw [hE j]
      by_cases hj : j ∈ S
      · simp [hj]
      · simp only [hj, ↓reduceIte]
        positivity
    · obtain ⟨j₀, hj₀⟩ := hS
      have hle : edgeEnergyDensity G k X j₀ ≤ localizationCriterion G k X :=
        Finset.le_sup' (edgeEnergyDensity G k X) (Finset.mem_univ j₀)
      simpa [hE j₀, hj₀] using hle
  refine ⟨hL, ?_⟩
  rw [hL, one_div, inv_inv]

/-- **Section 4 upper bound (lines 872–875)**: whenever a standing-wave mode (`B = 0`,
`2 k l_m ∈ π ℤ`) achieves its maximum amplitude squared simultaneously on at least two distinct
arcs `e₁ ≠ e₂` (`A_{e₁}^2 = A_{e₂}^2 > 0` and `A_j^2 ≤ A_{e₁}^2` for all `j`), the localization
criterion satisfies `\mathcal{L}_q ≤ 1 / 2`. -/
theorem localizationCriterion_le_half_of_two_equal_arcs [Fintype BEdge] [Nonempty BEdge]
    {k : ℝ} (hk : k ≠ 0)
    (X : HarmonicState BEdge) (hB : ∀ e : BEdge, X.B e = 0)
    (hquant : ∀ e : BEdge, ∃ m : ℤ, 2 * k * G.edgeLen e = m * Real.pi)
    {e₁ e₂ : BEdge} (he₁₂ : e₁ ≠ e₂) (hA₁ : X.A e₁ ≠ 0)
    (heq : X.A e₂ ^ 2 = X.A e₁ ^ 2)
    (hmax : ∀ j : BEdge, X.A j ^ 2 ≤ X.A e₁ ^ 2) :
    localizationCriterion G k X ≤ 1 / 2 := by
  let _ : DecidableEq BEdge := Classical.decEq BEdge
  have hterm : ∀ e : BEdge, edgeNormSq G k X e / G.edgeLen e = (1 / 2 : ℝ) * X.A e ^ 2 := by
    intro e
    obtain ⟨m, hm⟩ := hquant e
    rw [edgeNormSq_sin_eq_half_len G hk X e (hB e) hm]
    have hl : G.edgeLen e ≠ 0 := G.edgeLen_ne_zero e
    field_simp
  have hnonneg : ∀ e : BEdge, 0 ≤ edgeNormSq G k X e / G.edgeLen e := fun e ↦
    div_nonneg (edgeNormSq_nonneg G k X e) (G.edgeLen_pos e).le
  have hsum_ge : X.A e₁ ^ 2 ≤ ∑ m : BEdge, edgeNormSq G k X m / G.edgeLen m := by
    have hpair : (∑ m ∈ ({e₁, e₂} : Finset BEdge), edgeNormSq G k X m / G.edgeLen m) ≤
        ∑ m : BEdge, edgeNormSq G k X m / G.edgeLen m :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun m _ _ ↦ hnonneg m
    rw [Finset.sum_pair he₁₂, hterm e₁, hterm e₂, heq] at hpair
    linarith
  have hA₁_pos : 0 < X.A e₁ ^ 2 := sq_pos_of_ne_zero hA₁
  refine Finset.sup'_le _ _ fun j _ ↦ ?_
  rw [edgeEnergyDensity,
    div_le_div_iff₀ (lt_of_lt_of_le hA₁_pos hsum_ge) (by norm_num : (0 : ℝ) < 2)]
  have hj_le : edgeNormSq G k X j / G.edgeLen j ≤ (1 / 2 : ℝ) * X.A e₁ ^ 2 := by
    rw [hterm j]
    linarith [hmax j]
  linarith

end LocalizationCriterion

/-! ### 2. Inverse Participation Ratio $\mathrm{IPR}_q$ and Table 6 (`\label{tabloc}`) -/

section InverseParticipationRatio

variable {V BEdge : Type*} (G : MetricGraph V BEdge Empty)

/-- Inverse Participation Ratio
`IPR_q = (\sum_j \int_0^{l_j} |V^q_j|^4 dx) / (\sum_j \int_0^{l_j} |V^q_j|^2 dx)^2`
(Eq. `\eqref{ipr}`). -/
def inverseParticipationRatio [Fintype BEdge] (k : ℝ) (X : HarmonicState BEdge) : ℝ :=
  (∑ j : BEdge, ∫ x in (0 : ℝ)..G.edgeLen j, |edgeWave k X j x| ^ 4) /
    (graphNormSq G k X) ^ 2

/-- Closed-form IPR for any equal-amplitude standing-wave state supported on `S` (`S.Nonempty`):
`IPR_q = 3 / (2 \sum_{j ∈ S} l_j)`. -/
theorem inverseParticipationRatio_eq_of_equal_amplitude [Fintype BEdge]
    {k c : ℝ} (hk : k ≠ 0) (hc : c ≠ 0)
    (X : HarmonicState BEdge) (hB : ∀ e : BEdge, X.B e = 0)
    {S : Finset BEdge} (hS : S.Nonempty)
    (hquant : ∀ e ∈ S, ∃ m : ℤ, 2 * k * G.edgeLen e = m * Real.pi)
    (hA_in : ∀ e ∈ S, X.A e ^ 2 = c ^ 2)
    (hA_out : ∀ e ∉ S, X.A e = 0) :
    inverseParticipationRatio G k X = 3 / (2 * ∑ j ∈ S, G.edgeLen j) := by
  let _ : DecidableEq BEdge := Classical.decEq BEdge
  have h2 : ∀ e : BEdge,
      edgeNormSq G k X e = if e ∈ S then ((1 / 2 : ℝ) * c ^ 2) * G.edgeLen e else 0 := by
    intro e
    by_cases he : e ∈ S
    · obtain ⟨m, hm⟩ := hquant e he
      rw [edgeNormSq_sin_eq_half_len G hk X e (hB e) hm, hA_in e he]
      simp only [he, ↓reduceIte]
    · rw [edgeNormSq_eq_trig G hk X e, hA_out e he, hB e]
      simp [he]
  have h4 : ∀ e : BEdge,
      (∫ x in (0 : ℝ)..G.edgeLen e, |edgeWave k X e x| ^ 4) =
        if e ∈ S then ((3 / 8 : ℝ) * c ^ 4) * G.edgeLen e else 0 := by
    intro e
    by_cases he : e ∈ S
    · obtain ⟨m, hm⟩ := hquant e he
      rw [edgeFourthIntegral_sin_eq G hk X e (hB e) hm]
      have hA4 : X.A e ^ 4 = c ^ 4 := by
        calc X.A e ^ 4 = (X.A e ^ 2) ^ 2 := by ring
          _ = (c ^ 2) ^ 2 := by rw [hA_in e he]
          _ = c ^ 4 := by ring
      simp only [he, ↓reduceIte, hA4]
    · simp [edgeWave_def, hA_out e he, hB e, he]
  have hnum : (∑ j : BEdge, ∫ x in (0 : ℝ)..G.edgeLen j, |edgeWave k X j x| ^ 4) =
      ((3 / 8 : ℝ) * c ^ 4) * ∑ j ∈ S, G.edgeLen j := by
    simp_rw [h4, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
  have hden : graphNormSq G k X = ((1 / 2 : ℝ) * c ^ 2) * ∑ j ∈ S, G.edgeLen j := by
    simp only [graphNormSq]
    simp_rw [h2, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
  have hL_pos : 0 < ∑ j ∈ S, G.edgeLen j :=
    Finset.sum_pos (fun j _ ↦ G.edgeLen_pos j) hS
  have hL_ne : (∑ j ∈ S, G.edgeLen j) ≠ 0 := hL_pos.ne'
  simp only [inverseParticipationRatio, hnum, hden]
  field_simp
  ring

private lemma wavenumber_div_ne_zero {l : ℝ} (hl : l ≠ 0) {n : ℤ} (hn : n ≠ 0) :
    (n : ℝ) * Real.pi / l ≠ 0 :=
  div_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hn) Real.pi_ne_zero) hl

private lemma mul_wavenumber_len_eq {l₁ l₂ : ℝ} (hl₁ : l₁ ≠ 0) {n₁ n₂ : ℤ} (hn₁ : n₁ ≠ 0)
    (h12 : l₁ / (n₁ : ℝ) = l₂ / (n₂ : ℝ)) :
    ((n₁ : ℝ) * Real.pi / l₁) * l₂ = (n₂ : ℝ) * Real.pi := by
  have hn₁R : (n₁ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn₁
  have hn₂R : (n₂ : ℝ) ≠ 0 := by
    intro h0; rw [h0, div_zero] at h12; exact div_ne_zero hl₁ hn₁R h12
  have heq : l₂ * (n₁ : ℝ) = l₁ * (n₂ : ℝ) := by
    have := (div_eq_div_iff hn₁R hn₂R).mp h12; linarith
  calc ((n₁ : ℝ) * Real.pi / l₁) * l₂
      = (l₂ * (n₁ : ℝ)) * Real.pi / l₁ := by ring
    _ = (l₁ * (n₂ : ℝ)) * Real.pi / l₁ := by rw [heq]
    _ = (n₂ : ℝ) * Real.pi := by field_simp

private lemma table6_of_unit_sin [Fintype BEdge] [Nonempty BEdge]
    {k : ℝ} (hk : k ≠ 0) (X : HarmonicState BEdge) (hB : ∀ e : BEdge, X.B e = 0)
    {S : Finset BEdge} (hS : S.Nonempty)
    (hquant : ∀ e ∈ S, ∃ m : ℤ, 2 * k * G.edgeLen e = m * Real.pi)
    (hA_in : ∀ e ∈ S, X.A e ^ 2 = (1 : ℝ) ^ 2)
    (hA_out : ∀ e ∉ S, X.A e = 0) :
    localizationCriterion G k X = (S.card : ℝ)⁻¹ ∧
      inverseParticipationRatio G k X = 3 / (2 * ∑ j ∈ S, G.edgeLen j) :=
  ⟨(localizationCriterion_eq_inv_card_of_equal_amplitude G hk one_ne_zero X
      hB hS hquant hA_in hA_out).1,
   inverseParticipationRatio_eq_of_equal_amplitude G hk one_ne_zero X
      hB hS hquant hA_in hA_out⟩

/-- **Table 6 (`\label{tabloc}`), Two connected leaves**: `\mathcal{L}_q = 1 / 2` and
`IPR_q = 3 / (2 (l_1 + l_2))`. -/
theorem table6_two_leaves [Fintype BEdge] [DecidableEq BEdge] [Nonempty BEdge]
    {e₁ e₂ : BEdge} {v₀ v₁ v₂ : V} (hL : IsTwoConnectedLeaves G e₁ e₂ v₀ v₁ v₂)
    {p q : ℤ} (hpq : (2 * (p : ℝ) + 1) * G.edgeLen e₁ - (2 * (q : ℝ) + 1) * G.edgeLen e₂ = 0) :
    let k := (2 * (q : ℝ) + 1) * Real.pi / (2 * G.edgeLen e₁)
    let X := pumpkin2State e₁ e₂
    localizationCriterion G k X = 1 / 2 ∧
      inverseParticipationRatio G k X = 3 / (2 * (G.edgeLen e₁ + G.edgeLen e₂)) := by
  intro k X
  have hl₁ : G.edgeLen e₁ ≠ 0 := G.edgeLen_ne_zero e₁
  have hk : k ≠ 0 := by
    have hq : (2 * (q : ℝ) + 1) ≠ 0 := by
      exact_mod_cast (show (2 * q + 1 : ℤ) ≠ 0 by omega)
    exact div_ne_zero (mul_ne_zero hq Real.pi_ne_zero) (mul_ne_zero two_ne_zero hl₁)
  let S : Finset BEdge := {e₁, e₂}
  have hS_card : S.card = 2 := Finset.card_pair hL.e₁_ne_e₂
  have hquant : ∀ e ∈ S, ∃ m : ℤ, 2 * k * G.edgeLen e = m * Real.pi := by
    intro e he
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · refine ⟨2 * q + 1, ?_⟩
      dsimp only [k]; push_cast; field_simp
    · refine ⟨2 * p + 1, ?_⟩
      have heq : (2 * (q : ℝ) + 1) * G.edgeLen e = (2 * (p : ℝ) + 1) * G.edgeLen e₁ := by
        linarith
      dsimp only [k]; push_cast
      calc 2 * ((2 * (q : ℝ) + 1) * Real.pi / (2 * G.edgeLen e₁)) * G.edgeLen e
          = ((2 * (q : ℝ) + 1) * G.edgeLen e) * Real.pi / G.edgeLen e₁ := by ring
        _ = ((2 * (p : ℝ) + 1) * G.edgeLen e₁) * Real.pi / G.edgeLen e₁ := by rw [heq]
        _ = (2 * (p : ℝ) + 1) * Real.pi := by field_simp
  have hA_in : ∀ e ∈ S, X.A e ^ 2 = (1 : ℝ) ^ 2 := by
    intro e he
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · simp [X, pumpkin2State]
    · simp [X, pumpkin2State, hL.e₁_ne_e₂.symm]
  have hA_out : ∀ e ∉ S, X.A e = 0 := by
    intro e he
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at he
    simp [X, pumpkin2State, he.1, he.2]
  obtain ⟨hloc, hipr⟩ := table6_of_unit_sin G hk X (fun _ ↦ rfl) ⟨e₁, by simp [S]⟩
    hquant hA_in hA_out
  rw [hS_card] at hloc
  rw [Finset.sum_pair hL.e₁_ne_e₂] at hipr
  norm_num at hloc
  exact ⟨hloc, hipr⟩

/-- **Table 6 (`\label{tabloc}`), Triangle 1-2-3**: `\mathcal{L}_q = 1 / 3` and
`IPR_q = 3 / (2 (l_1 + l_2 + l_3))`. -/
theorem table6_triangle [Fintype BEdge] [DecidableEq BEdge] [Nonempty BEdge]
    {e₁ e₂ e₃ : BEdge} {v₁ v₂ v₃ : V} (hTri : IsEmbeddedTriangle G e₁ e₂ e₃ v₁ v₂ v₃)
    {n₁ n₂ n₃ : ℤ} (hn₁ : n₁ ≠ 0)
    (h12 : G.edgeLen e₁ / (n₁ : ℝ) = G.edgeLen e₂ / (n₂ : ℝ))
    (h13 : G.edgeLen e₁ / (n₁ : ℝ) = G.edgeLen e₃ / (n₃ : ℝ)) :
    let k := (n₁ : ℝ) * Real.pi / G.edgeLen e₁
    let X := triangleState e₁ e₂ e₃ n₁
    localizationCriterion G k X = 1 / 3 ∧
      inverseParticipationRatio G k X = 3 / (2 * (G.edgeLen e₁ + G.edgeLen e₂ + G.edgeLen e₃)) := by
  intro k X
  have hl₁ : G.edgeLen e₁ ≠ 0 := G.edgeLen_ne_zero e₁
  have hk : k ≠ 0 := wavenumber_div_ne_zero hl₁ hn₁
  let S : Finset BEdge := {e₁, e₂, e₃}
  have hS_card : S.card = 3 := by
    simp [S, hTri.e₁_ne_e₂, hTri.e₁_ne_e₃, hTri.e₂_ne_e₃]
  have hquant : ∀ e ∈ S, ∃ m : ℤ, 2 * k * G.edgeLen e = m * Real.pi := by
    intro e he
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · refine ⟨2 * n₁, ?_⟩
      dsimp only [k]; push_cast; field_simp
    · refine ⟨2 * n₂, ?_⟩
      have h2 := mul_wavenumber_len_eq hl₁ hn₁ h12
      dsimp only [k] at h2 ⊢; push_cast; linarith
    · refine ⟨2 * n₃, ?_⟩
      have h3 := mul_wavenumber_len_eq hl₁ hn₁ h13
      dsimp only [k] at h3 ⊢; push_cast; linarith
  have hA_in : ∀ e ∈ S, X.A e ^ 2 = (1 : ℝ) ^ 2 := by
    intro e he
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · simp [X, triangleState]
    · simp only [X, triangleState, hTri.e₁_ne_e₂.symm, ↓reduceIte, one_pow]
      rw [← zpow_natCast, ← zpow_mul, mul_comm n₁, zpow_mul]
      norm_num
    · simp [X, triangleState, hTri.e₁_ne_e₃.symm, hTri.e₂_ne_e₃.symm]
  have hA_out : ∀ e ∉ S, X.A e = 0 := by
    intro e he
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at he
    simp [X, triangleState, he.1, he.2.1, he.2.2]
  obtain ⟨hloc, hipr⟩ := table6_of_unit_sin G hk X (fun _ ↦ rfl) ⟨e₁, by simp [S]⟩
    hquant hA_in hA_out
  rw [hS_card] at hloc
  have hsum_len : ∑ j ∈ S, G.edgeLen j = G.edgeLen e₁ + G.edgeLen e₂ + G.edgeLen e₃ := by
    simp [S, hTri.e₁_ne_e₂, hTri.e₁_ne_e₃, hTri.e₂_ne_e₃, add_assoc]
  rw [hsum_len] at hipr
  norm_num at hloc
  exact ⟨hloc, hipr⟩

/-- **Table 6 (`\label{tabloc}`), Quadrilateral 1-2-3-4**: `\mathcal{L}_q = 1 / 4` and
`IPR_q = 3 / (2 (l_1 + l_2 + l_3 + l_4))`. -/
theorem table6_quadrilateral [Fintype BEdge] [DecidableEq BEdge] [Nonempty BEdge]
    {e₁ e₂ e₃ e₄ : BEdge} {v₁ v₂ v₃ v₄ : V}
    (hQ : IsEmbeddedQuadrilateral G e₁ e₂ e₃ e₄ v₁ v₂ v₃ v₄)
    {n₁ n₂ n₃ n₄ : ℤ} (hn₁ : n₁ ≠ 0)
    (h12 : G.edgeLen e₁ / (n₁ : ℝ) = G.edgeLen e₂ / (n₂ : ℝ))
    (h13 : G.edgeLen e₁ / (n₁ : ℝ) = G.edgeLen e₃ / (n₃ : ℝ))
    (h14 : G.edgeLen e₁ / (n₁ : ℝ) = G.edgeLen e₄ / (n₄ : ℝ)) :
    let k := (n₁ : ℝ) * Real.pi / G.edgeLen e₁
    let X := quadrilateralState e₁ e₂ e₃ e₄ n₁ n₂ n₃
    localizationCriterion G k X = 1 / 4 ∧
      inverseParticipationRatio G k X =
        3 / (2 * (G.edgeLen e₁ + G.edgeLen e₂ + G.edgeLen e₃ + G.edgeLen e₄)) := by
  intro k X
  have hl₁ : G.edgeLen e₁ ≠ 0 := G.edgeLen_ne_zero e₁
  have hk : k ≠ 0 := wavenumber_div_ne_zero hl₁ hn₁
  let S : Finset BEdge := {e₁, e₂, e₃, e₄}
  have hS_card : S.card = 4 := by
    simp [S, hQ.e₁_ne_e₂, hQ.e₁_ne_e₃, hQ.e₁_ne_e₄, hQ.e₂_ne_e₃, hQ.e₂_ne_e₄, hQ.e₃_ne_e₄]
  have hquant : ∀ e ∈ S, ∃ m : ℤ, 2 * k * G.edgeLen e = m * Real.pi := by
    intro e he
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · refine ⟨2 * n₁, ?_⟩
      dsimp only [k]; push_cast; field_simp
    · refine ⟨2 * n₂, ?_⟩
      have h2 := mul_wavenumber_len_eq hl₁ hn₁ h12
      dsimp only [k] at h2 ⊢; push_cast; linarith
    · refine ⟨2 * n₃, ?_⟩
      have h3 := mul_wavenumber_len_eq hl₁ hn₁ h13
      dsimp only [k] at h3 ⊢; push_cast; linarith
    · refine ⟨2 * n₄, ?_⟩
      have h4 := mul_wavenumber_len_eq hl₁ hn₁ h14
      dsimp only [k] at h4 ⊢; push_cast; linarith
  have hA_in : ∀ e ∈ S, X.A e ^ 2 = (1 : ℝ) ^ 2 := by
    intro e he
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · simp [X, quadrilateralState]
    · simp only [X, quadrilateralState, hQ.e₁_ne_e₂.symm, ↓reduceIte, one_pow]
      rw [← zpow_natCast, ← zpow_mul, mul_comm n₁, zpow_mul]; norm_num
    · simp only [X, quadrilateralState, hQ.e₁_ne_e₃.symm, hQ.e₂_ne_e₃.symm, ↓reduceIte, one_pow]
      rw [← zpow_natCast, ← zpow_mul, mul_comm (n₁ + n₂), zpow_mul]; norm_num
    · simp only [X, quadrilateralState, hQ.e₁_ne_e₄.symm, hQ.e₂_ne_e₄.symm,
        hQ.e₃_ne_e₄.symm, ↓reduceIte, one_pow]
      rw [← zpow_natCast, ← zpow_mul, mul_comm (n₁ + n₂ + n₃), zpow_mul]; norm_num
  have hA_out : ∀ e ∉ S, X.A e = 0 := by
    intro e he
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at he
    simp [X, quadrilateralState, he.1, he.2.1, he.2.2.1, he.2.2.2]
  obtain ⟨hloc, hipr⟩ := table6_of_unit_sin G hk X (fun _ ↦ rfl) ⟨e₁, by simp [S]⟩
    hquant hA_in hA_out
  rw [hS_card] at hloc
  have hsum_len :
      ∑ j ∈ S, G.edgeLen j = G.edgeLen e₁ + G.edgeLen e₂ + G.edgeLen e₃ + G.edgeLen e₄ := by
    simp [S, hQ.e₁_ne_e₂, hQ.e₁_ne_e₃, hQ.e₁_ne_e₄, hQ.e₂_ne_e₃, hQ.e₂_ne_e₄, hQ.e₃_ne_e₄,
      add_assoc]
  rw [hsum_len] at hipr
  norm_num at hloc
  exact ⟨hloc, hipr⟩

end InverseParticipationRatio

/-! ### 3. Sommerfeld Transparent Radiation Condition and Neumann Preservation (Section 4.1) -/

section BoundaryExcitation

variable {V BEdge : Type*} (G : MetricGraph V BEdge Empty)

/-- Frequency-domain Sommerfeld transparent radiation condition
`\epsilon V_{e,x}(x) + i k V_e(x) = 0` (Section 4.1, `\eqref{radcon}`). -/
def SatisfiesSommerfeldAtEndpoint (ε k : ℝ) (X : HarmonicState BEdge) (e : BEdge) (x : ℝ) : Prop :=
  (ε : ℂ) * (edgeWaveDeriv k X e x : ℂ) + Complex.I * (k : ℂ) * (edgeWave k X e x : ℂ) = 0

/-- Separation of the complex Sommerfeld condition `\epsilon V_{e,x}(x) + i k V_e(x) = 0` into
real and imaginary parts `\epsilon V_{e,x}(x) = 0` and `k V_e(x) = 0`. -/
theorem satisfiesSommerfeldAtEndpoint_iff (ε k : ℝ) (X : HarmonicState BEdge) (e : BEdge) (x : ℝ) :
    SatisfiesSommerfeldAtEndpoint ε k X e x ↔
      ε * edgeWaveDeriv k X e x = 0 ∧ k * edgeWave k X e x = 0 := by
  simp only [SatisfiesSommerfeldAtEndpoint, Complex.ext_iff, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.zero_re, Complex.zero_im]
  constructor
  · rintro ⟨hre, him⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- Sommerfeld transparent boundary condition at vertex `v` for all incident arcs. -/
def SatisfiesSommerfeldAtVertex (ε k : ℝ) (X : HarmonicState BEdge) (v : V) : Prop :=
  (∀ e : BEdge, G.src e = v → SatisfiesSommerfeldAtEndpoint ε k X e 0) ∧
    (∀ e : BEdge, G.tgt e = v → SatisfiesSommerfeldAtEndpoint ε k X e (G.edgeLen e))

/-- Homogeneous Neumann boundary condition `V_{e,x} = 0` at vertex `v` for all incident arcs. -/
def SatisfiesNeumannAtVertex (k : ℝ) (X : HarmonicState BEdge) (v : V) : Prop :=
  (∀ e : BEdge, G.src e = v → edgeWaveDeriv k X e 0 = 0) ∧
    (∀ e : BEdge, G.tgt e = v → edgeWaveDeriv k X e (G.edgeLen e) = 0)

/-- **Section 4.1 preservation theorem (lines 920–933)**: any harmonic state `X` supported on a
subgraph `S` disjoint from all arcs incident to a boundary vertex `v₀` vanishes together with its
derivative at `v₀`, and therefore automatically satisfies both the Sommerfeld transparent
radiation condition (`\epsilon V_{e,x} + i k V_e = 0`) and the Neumann boundary condition
(`V_{e,x} = 0`) at `v₀`. -/
theorem localized_satisfies_sommerfeld_and_neumann
    {S : Set BEdge} {X : HarmonicState BEdge}
    (hsupp : ∀ e ∉ S, X.A e = 0 ∧ X.B e = 0)
    {v₀ : V} (hdisj : ∀ e ∈ S, G.src e ≠ v₀ ∧ G.tgt e ≠ v₀)
    (ε k : ℝ) :
    SatisfiesSommerfeldAtVertex G ε k X v₀ ∧ SatisfiesNeumannAtVertex G k X v₀ := by
  have hsrc0 : ∀ e : BEdge, G.src e = v₀ →
      edgeWave k X e 0 = 0 ∧ edgeWaveDeriv k X e 0 = 0 := by
    intro e hs
    have he : e ∉ S := fun hm ↦ (hdisj e hm).1 hs
    obtain ⟨hA0, hB0⟩ := hsupp e he
    simp [edgeWave, edgeWaveDeriv, hA0, hB0]
  have htgt0 : ∀ e : BEdge, G.tgt e = v₀ →
      edgeWave k X e (G.edgeLen e) = 0 ∧ edgeWaveDeriv k X e (G.edgeLen e) = 0 := by
    intro e ht
    have he : e ∉ S := fun hm ↦ (hdisj e hm).2 ht
    obtain ⟨hA0, hB0⟩ := hsupp e he
    simp [edgeWave, edgeWaveDeriv, hA0, hB0]
  refine ⟨⟨fun e hs ↦ ?_, fun e ht ↦ ?_⟩, ⟨fun e hs ↦ (hsrc0 e hs).2, fun e ht ↦ (htgt0 e ht).2⟩⟩
  · rw [satisfiesSommerfeldAtEndpoint_iff]
    obtain ⟨hw, hd⟩ := hsrc0 e hs
    simp [hw, hd]
  · rw [satisfiesSommerfeldAtEndpoint_iff]
    obtain ⟨hw, hd⟩ := htgt0 e ht
    simp [hw, hd]

end BoundaryExcitation

end

end Papers.arxiv_2203_09635
