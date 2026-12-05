module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Son T. Duong, Ha H. Nguyen, Ebrahim Bedeer,
   "Multi-level Design for Multiple-Symbol Non-Coherent Unitary Constellations for Massive SIMO
   Systems", arXiv:2211.09395 (v1), https://arxiv.org/abs/2211.09395. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09395.MultiLevelDesign
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Multi-Level Constellation Optimization Under Fixed Bit Allocation

Formalizes Section IV (`section:optimization`) and Appendix A (`appendix_A`) of Son T. Duong,
Ha H. Nguyen, and Ebrahim Bedeer, *Multi-level Design for Multiple-Symbol Non-Coherent Unitary
Constellations for Massive SIMO Systems* (`arXiv:2211.09395v1`).

## Main declarations

- `Papers.arxiv_2211_09395.unitaryMinDist`: Minimum unitary distance `T_v` over distinct pairs in
  a unitary constellation `Ω_v`.
- `Papers.arxiv_2211_09395.dIntra`, `Papers.arxiv_2211_09395.dInter`, and
  `Papers.arxiv_2211_09395.dInterOfRatio`: Intra-level and inter-level minimum KL distances.
- `Papers.arxiv_2211_09395.min_levelSubset_eq_dIntra`,
  `Papers.arxiv_2211_09395.dInter_le_gaussianKLPerAntenna_levelSubset`,
  `Papers.arxiv_2211_09395.exists_eq_dInter_levelSubset`, and
  `Papers.arxiv_2211_09395.minKL_multiLevelConstellation_eq`: Exact reduction of `minKL` on a
  multi-level product constellation to `D_intra` and `D_inter`.
- `Papers.arxiv_2211_09395.strictMonoOn_dIntra`,
  `Papers.arxiv_2211_09395.dInterOfRatio_lt_self_inv`,
  `Papers.arxiv_2211_09395.strictMonoOn_dInterOfRatio`,
  `Papers.arxiv_2211_09395.dInter_consec_le`, `Papers.arxiv_2211_09395.multiLevelObj`, and
  `Papers.arxiv_2211_09395.minKL_multiLevelConstellation_eq_multiLevelObj`: Monotonicity and
  asymmetry reduction to `min(D_intra(W_0), min_n D_inter(W_n, W_{n+1}))`.
- `Papers.arxiv_2211_09395.existsUnique_rMax`, `Papers.arxiv_2211_09395.rMaxRatio`,
  `Papers.arxiv_2211_09395.existsUnique_optimalRatio`,
  `Papers.arxiv_2211_09395.optimalRatio`, and `Papers.arxiv_2211_09395.optimalAmplitudes`:
  Existence, uniqueness, geometric progression, balance condition, and average power constraint
  for the optimal amplitude levels.
- `Papers.arxiv_2211_09395.multiLevelObj_le_optimalAmplitudes`,
  `Papers.arxiv_2211_09395.eq_optimalAmplitudes_of_multiLevelObj_eq`,
  `Papers.arxiv_2211_09395.minKL_multiLevelConstellation_le_optimal`, and
  `Papers.arxiv_2211_09395.unitary_single_level_eq`: Global max-min KL optimality and uniqueness
  of the geometric multi-level design (Appendix A) and the single-level unitary reduction.

## Source correspondence

- `main-Final.tex` (`section:optimization`, lines 207–265, and
  `appendix_A`, lines 351–368):
  - `unitaryMinDist`, `dIntra`, `dInter`, `dInterOfRatio`: eqs. (214)–(215), line 243, eq. (248).
  - `minKL_multiLevelConstellation_eq`: `eqn:optProb_optProb_multilevel` (eq. (222)).
  - `strictMonoOn_dIntra`, `dInterOfRatio_lt_self_inv`, `strictMonoOn_dInterOfRatio`,
    `dInter_consec_le`, `minKL_multiLevelConstellation_eq_multiLevelObj`: line 227, eq. (231).
  - `existsUnique_rMax`, `existsUnique_optimalRatio`, `optimalAmplitudes_ratio_eq`,
    `optimalAmplitudes_balance_eq`, `optimalAmplitudes_geom_sum`:
    `eq:optimalSolutionOfMagnitude` (eqs. (255)–(256)),
    `eqn:optimalSolutionOfMagnitude_condition1_transformed` (eqs. (260)–(262)), and Algorithm 1.
  - `multiLevelObj_le_optimalAmplitudes`, `eq_optimalAmplitudes_of_multiLevelObj_eq`,
    `minKL_multiLevelConstellation_le_optimal`: Appendix A (lines 354–367).
  - `unitary_single_level_eq`: Section V-A (line 325).
-/

namespace Papers.arxiv_2211_09395

public section

/-! ### Unitary Minimum Distance, `D_intra`, and `D_inter` (`lines 213–216`, `243`) -/

/-- Minimum unitary distance `min_{v_k ≠ v_i} (1 - |v_kᵀ v_i*|²)` over distinct pairs in a
unitary constellation `Ω_v`. Defaults to `0` when `Ω_v` has fewer than two distinct elements. -/
noncomputable def unitaryMinDist {K : ℕ} (Ω_v : Finset (Fin K → ℂ)) : ℝ :=
  if h : Ω_v.offDiag.Nonempty then
    (@Finset.image _ _ (Classical.decEq ℝ)
      (fun p ↦ 1 - Complex.normSq (hermitianInner p.1 p.2)) Ω_v.offDiag).min'
      (Finset.image_nonempty.mpr h)
  else 0

theorem unitaryMinDist_def {K : ℕ} (Ω_v : Finset (Fin K → ℂ)) :
    unitaryMinDist Ω_v =
      if h : Ω_v.offDiag.Nonempty then
        (@Finset.image _ _ (Classical.decEq ℝ)
          (fun p ↦ 1 - Complex.normSq (hermitianInner p.1 p.2)) Ω_v.offDiag).min'
          (Finset.image_nonempty.mpr h)
      else 0 := by
  simp only [unitaryMinDist]

theorem unitaryMinDist_eq_min' {K : ℕ} {Ω_v : Finset (Fin K → ℂ)} (hΩ : 2 ≤ Ω_v.card) :
    unitaryMinDist Ω_v =
      (@Finset.image _ _ (Classical.decEq ℝ)
        (fun p ↦ 1 - Complex.normSq (hermitianInner p.1 p.2)) Ω_v.offDiag).min'
        (Finset.image_nonempty.mpr (offDiag_nonempty_of_two_le_card hΩ)) := by
  rw [unitaryMinDist_def]
  split_ifs with h
  · rfl
  · exact absurd (offDiag_nonempty_of_two_le_card hΩ) h

theorem unitaryMinDist_le {K : ℕ} {Ω_v : Finset (Fin K → ℂ)}
    {v₁ v₂ : Fin K → ℂ} (hv₁ : v₁ ∈ Ω_v) (hv₂ : v₂ ∈ Ω_v) (hne : v₁ ≠ v₂) :
    unitaryMinDist Ω_v ≤ 1 - Complex.normSq (hermitianInner v₁ v₂) := by
  classical
  have hmem : (v₁, v₂) ∈ Ω_v.offDiag := Finset.mem_offDiag.mpr ⟨hv₁, hv₂, hne⟩
  have hne_off : Ω_v.offDiag.Nonempty := ⟨(v₁, v₂), hmem⟩
  rw [unitaryMinDist_def]
  split_ifs
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(v₁, v₂), hmem, rfl⟩)

theorem le_unitaryMinDist_iff {K : ℕ} {Ω_v : Finset (Fin K → ℂ)} (hΩ : 2 ≤ Ω_v.card) {c : ℝ} :
    c ≤ unitaryMinDist Ω_v ↔
      ∀ v₁ ∈ Ω_v, ∀ v₂ ∈ Ω_v, v₁ ≠ v₂ → c ≤ 1 - Complex.normSq (hermitianInner v₁ v₂) := by
  classical
  rw [unitaryMinDist_eq_min' hΩ, Finset.le_min'_iff]
  constructor
  · intro h v₁ hv₁ v₂ hv₂ hne
    exact h (1 - Complex.normSq (hermitianInner v₁ v₂))
      (Finset.mem_image.mpr ⟨(v₁, v₂), Finset.mem_offDiag.mpr ⟨hv₁, hv₂, hne⟩, rfl⟩)
  · intro h y hy
    rcases Finset.mem_image.mp hy with ⟨⟨v₁, v₂⟩, hp, rfl⟩
    rcases Finset.mem_offDiag.mp hp with ⟨hv₁, hv₂, hne⟩
    exact h v₁ hv₁ v₂ hv₂ hne

theorem exists_eq_unitaryMinDist {K : ℕ} {Ω_v : Finset (Fin K → ℂ)} (hΩ : 2 ≤ Ω_v.card) :
    ∃ v₁ ∈ Ω_v, ∃ v₂ ∈ Ω_v, v₁ ≠ v₂ ∧
      unitaryMinDist Ω_v = 1 - Complex.normSq (hermitianInner v₁ v₂) := by
  classical
  rw [unitaryMinDist_eq_min' hΩ]
  have hmem := Finset.min'_mem
    (Ω_v.offDiag.image (fun p ↦ 1 - Complex.normSq (hermitianInner p.1 p.2)))
    (Finset.image_nonempty.mpr (offDiag_nonempty_of_two_le_card hΩ))
  rcases Finset.mem_image.mp hmem with ⟨⟨v₁, v₂⟩, hp, hval⟩
  rcases Finset.mem_offDiag.mp hp with ⟨hv₁, hv₂, hne⟩
  exact ⟨v₁, hv₁, v₂, hv₂, hne, hval.symm⟩

theorem unitaryMinDist_nonneg {K : ℕ} {Ω_v : Finset (Fin K → ℂ)}
    (hunit : ∀ v ∈ Ω_v, sqNorm v = 1) :
    0 ≤ unitaryMinDist Ω_v := by
  classical
  rw [unitaryMinDist_def]
  split_ifs with h
  · rw [Finset.le_min'_iff]
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨⟨v₁, v₂⟩, hp, rfl⟩
    rcases Finset.mem_offDiag.mp hp with ⟨hv₁, hv₂, _⟩
    have hcs : Complex.normSq (hermitianInner v₁ v₂) ≤ 1 := by
      calc Complex.normSq (hermitianInner v₁ v₂)
        _ ≤ sqNorm v₁ * sqNorm v₂ := normSq_hermitianInner_le v₁ v₂
        _ = 1 := by rw [hunit v₁ hv₁, hunit v₂ hv₂, mul_one]
    linarith
  · exact le_rfl

theorem unitaryMinDist_le_one {K : ℕ} {Ω_v : Finset (Fin K → ℂ)} (hΩ : 2 ≤ Ω_v.card) :
    unitaryMinDist Ω_v ≤ 1 := by
  obtain ⟨⟨v₁, v₂⟩, hp⟩ := offDiag_nonempty_of_two_le_card hΩ
  rcases Finset.mem_offDiag.mp hp with ⟨hv₁, hv₂, hne⟩
  have hle := unitaryMinDist_le hv₁ hv₂ hne
  have hns : 0 ≤ Complex.normSq (hermitianInner v₁ v₂) := Complex.normSq_nonneg _
  linarith

private lemma normSq_hermitianInner_symm {K : ℕ} (v₁ v₂ : Fin K → ℂ) :
    Complex.normSq (hermitianInner v₂ v₁) = Complex.normSq (hermitianInner v₁ v₂) := by
  have hstar : hermitianInner v₂ v₁ = star (hermitianInner v₁ v₂) := by
    simp only [hermitianInner_def, star_sum, star_mul', star_star]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hstar, Complex.star_def, Complex.normSq_conj]

/-- Intra-level minimum KL distance `D_intra = α_n⁴ T_v / (σ² (σ² + α_n²))` inside energy level
`α_n` with unitary minimum distance `T_v`. -/
noncomputable def dIntra (σSq α_n T_v : ℝ) : ℝ :=
  α_n ^ 4 * T_v / (σSq * (σSq + α_n ^ 2))

theorem dIntra_def (σSq α_n T_v : ℝ) :
    dIntra σSq α_n T_v = α_n ^ 4 * T_v / (σSq * (σSq + α_n ^ 2)) := by
  simp only [dIntra]

theorem dIntra_nonneg {σSq : ℝ} (hσ : 0 < σSq) (α_n : ℝ) {T_v : ℝ} (hT : 0 ≤ T_v) :
    0 ≤ dIntra σSq α_n T_v := by
  rw [dIntra_def]
  exact div_nonneg (mul_nonneg (by positivity) hT)
    (mul_nonneg hσ.le (add_nonneg hσ.le (sq_nonneg α_n)))

theorem dIntra_pos {σSq α_n T_v : ℝ} (hσ : 0 < σSq) (hα : 0 < α_n) (hT : 0 < T_v) :
    0 < dIntra σSq α_n T_v := by
  rw [dIntra_def]
  exact div_pos (mul_pos (pow_pos hα 4) hT)
    (mul_pos hσ (add_pos_of_pos_of_nonneg hσ (sq_nonneg α_n)))

/-- Inter-level KL distance `D_inter(W_{n₁}, W_{n₂})` between energy levels `α₁` and `α₂`. -/
noncomputable def dInter (σSq α₁ α₂ : ℝ) : ℝ :=
  (σSq + α₁ ^ 2) / (σSq + α₂ ^ 2) - Real.log ((σSq + α₁ ^ 2) / (σSq + α₂ ^ 2)) - 1

theorem dInter_def (σSq α₁ α₂ : ℝ) :
    dInter σSq α₁ α₂ =
      (σSq + α₁ ^ 2) / (σSq + α₂ ^ 2) - Real.log ((σSq + α₁ ^ 2) / (σSq + α₂ ^ 2)) - 1 := by
  simp only [dInter]

/-- Inter-level KL distance parameterized by consecutive energy ratio
`r = (σ² + α_{n+1}²) / (σ² + α_n²)`: `r⁻¹ - ln(r⁻¹) - 1`. -/
noncomputable def dInterOfRatio (r : ℝ) : ℝ :=
  r⁻¹ - Real.log r⁻¹ - 1

theorem dInterOfRatio_def (r : ℝ) :
    dInterOfRatio r = r⁻¹ - Real.log r⁻¹ - 1 := by
  simp only [dInterOfRatio]

@[simp]
theorem dInterOfRatio_one :
    dInterOfRatio 1 = 0 := by
  rw [dInterOfRatio_def, inv_one, Real.log_one]
  ring

theorem dInter_eq_klD2 (σSq α₁ α₂ : ℝ) :
    dInter σSq α₁ α₂ = klD2 σSq α₂ α₁ := by
  rw [dInter_def, klD2_def]

theorem dInter_eq_dInterOfRatio {σSq : ℝ} (hσ : 0 < σSq) (α₁ α₂ : ℝ) :
    dInter σSq α₁ α₂ = dInterOfRatio ((σSq + α₂ ^ 2) / (σSq + α₁ ^ 2)) := by
  have h1 : σSq + α₁ ^ 2 ≠ 0 := (add_pos_of_pos_of_nonneg hσ (sq_nonneg α₁)).ne'
  have h2 : σSq + α₂ ^ 2 ≠ 0 := (add_pos_of_pos_of_nonneg hσ (sq_nonneg α₂)).ne'
  rw [dInter_def, dInterOfRatio_def, inv_div]

theorem dInterOfRatio_nonneg {r : ℝ} (hr : 0 < r) :
    0 ≤ dInterOfRatio r := by
  rw [dInterOfRatio_def]
  have hlog : Real.log r⁻¹ ≤ r⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
  linarith

/-- Minimum pairwise KL divergence inside a single energy level `levelSubset α_n Ω_v` equals
`dIntra σSq α_n (unitaryMinDist Ω_v)`. -/
theorem min_levelSubset_eq_dIntra {K : ℕ} (hK : 1 ≤ K) {σSq : ℝ} (hσ : 0 < σSq)
    {Ω_v : Finset (Fin K → ℂ)} (hΩ : 2 ≤ Ω_v.card) (hunit : ∀ v ∈ Ω_v, sqNorm v = 1)
    {α_n : ℝ} (hα : 0 < α_n) :
    minKL σSq (levelSubset α_n Ω_v) = dIntra σSq α_n (unitaryMinDist Ω_v) := by
  have hcard : 2 ≤ (levelSubset α_n Ω_v).card := by
    rw [card_levelSubset_of_ne_zero hα.ne' Ω_v]
    exact hΩ
  have hkl_point : ∀ {v₁ v₂ : Fin K → ℂ}, v₁ ∈ Ω_v → v₂ ∈ Ω_v →
      gaussianKLPerAntenna σSq ((α_n : ℂ) • v₁) ((α_n : ℂ) • v₂) =
        dIntra σSq α_n (1 - Complex.normSq (hermitianInner v₁ v₂)) := by
    intro v₁ v₂ hv₁ hv₂
    rw [gaussianKLPerAntenna_polar_of_sq_eq hK hσ rfl (hunit v₂ hv₂) (hunit v₁ hv₁),
      klD1_def, dIntra_def, normSq_hermitianInner_symm]
    ring
  apply le_antisymm
  · obtain ⟨v₁, hv₁, v₂, hv₂, hne, hmin⟩ := exists_eq_unitaryMinDist hΩ
    have hs₁ : (α_n : ℂ) • v₁ ∈ levelSubset α_n Ω_v :=
      (mem_levelSubset_iff α_n Ω_v _).mpr ⟨v₁, hv₁, rfl⟩
    have hs₂ : (α_n : ℂ) • v₂ ∈ levelSubset α_n Ω_v :=
      (mem_levelSubset_iff α_n Ω_v _).mpr ⟨v₂, hv₂, rfl⟩
    have hsne : (α_n : ℂ) • v₁ ≠ (α_n : ℂ) • v₂ := fun heq ↦
      hne (smul_right_injective (Fin K → ℂ) (Complex.ofReal_ne_zero.mpr hα.ne') heq)
    calc minKL σSq (levelSubset α_n Ω_v)
      _ ≤ gaussianKLPerAntenna σSq ((α_n : ℂ) • v₁) ((α_n : ℂ) • v₂) :=
          minKL_le_gaussianKLPerAntenna σSq hs₁ hs₂ hsne
      _ = dIntra σSq α_n (1 - Complex.normSq (hermitianInner v₁ v₂)) := hkl_point hv₁ hv₂
      _ = dIntra σSq α_n (unitaryMinDist Ω_v) := by rw [← hmin]
  · rw [le_minKL_iff σSq hcard]
    intro s₁ hs₁ s₂ hs₂ hsne
    rcases (mem_levelSubset_iff α_n Ω_v s₁).mp hs₁ with ⟨v₁, hv₁, rfl⟩
    rcases (mem_levelSubset_iff α_n Ω_v s₂).mp hs₂ with ⟨v₂, hv₂, rfl⟩
    have hvne : v₁ ≠ v₂ := fun heq ↦ hsne (by rw [heq])
    rw [hkl_point hv₁ hv₂, dIntra_def, dIntra_def]
    have hcoeff : 0 ≤ α_n ^ 4 / (σSq * (σSq + α_n ^ 2)) := by positivity
    have hdiv : ∀ x : ℝ, α_n ^ 4 * x / (σSq * (σSq + α_n ^ 2)) =
        (α_n ^ 4 / (σSq * (σSq + α_n ^ 2))) * x := fun x ↦ by ring
    rw [hdiv, hdiv]
    exact mul_le_mul_of_nonneg_left (unitaryMinDist_le hv₁ hv₂ hvne) hcoeff

/-- `dInter σSq α₁ α₂` lower-bounds the pairwise KL divergence between any point in
`levelSubset α₁ Ω_v` and any point in `levelSubset α₂ Ω_v`. -/
theorem dInter_le_gaussianKLPerAntenna_levelSubset {K : ℕ} (hK : 1 ≤ K) {σSq : ℝ} (hσ : 0 < σSq)
    {Ω_v : Finset (Fin K → ℂ)} (hunit : ∀ v ∈ Ω_v, sqNorm v = 1) (α₁ α₂ : ℝ)
    {s₁ s₂ : Fin K → ℂ} (hs₁ : s₁ ∈ levelSubset α₁ Ω_v) (hs₂ : s₂ ∈ levelSubset α₂ Ω_v) :
    dInter σSq α₁ α₂ ≤ gaussianKLPerAntenna σSq s₁ s₂ := by
  rcases (mem_levelSubset_iff α₁ Ω_v s₁).mp hs₁ with ⟨v₁, hv₁, rfl⟩
  rcases (mem_levelSubset_iff α₂ Ω_v s₂).mp hs₂ with ⟨v₂, hv₂, rfl⟩
  rw [gaussianKLPerAntenna_polar_eq hK hσ α₂ α₁ (hunit v₂ hv₂) (hunit v₁ hv₁),
    dInter_eq_klD2]
  linarith [klD1_nonneg hσ α₂ α₁ (hunit v₂ hv₂).le (hunit v₁ hv₁).le]

/-- Aligned directions `s₁ = α₁ • v` and `s₂ = α₂ • v` attain the inter-level lower bound
`dInter σSq α₁ α₂`. -/
theorem exists_eq_dInter_levelSubset {K : ℕ} (hK : 1 ≤ K) {σSq : ℝ} (hσ : 0 < σSq)
    {Ω_v : Finset (Fin K → ℂ)} (hΩ : Ω_v.Nonempty) (hunit : ∀ v ∈ Ω_v, sqNorm v = 1)
    (α₁ α₂ : ℝ) :
    ∃ s₁ ∈ levelSubset α₁ Ω_v, ∃ s₂ ∈ levelSubset α₂ Ω_v,
      gaussianKLPerAntenna σSq s₁ s₂ = dInter σSq α₁ α₂ := by
  obtain ⟨v, hv⟩ := hΩ
  refine ⟨(α₁ : ℂ) • v, (mem_levelSubset_iff α₁ Ω_v _).mpr ⟨v, hv, rfl⟩,
    (α₂ : ℂ) • v, (mem_levelSubset_iff α₂ Ω_v _).mpr ⟨v, hv, rfl⟩, ?_⟩
  rw [gaussianKLPerAntenna_polar_of_same_dir hK hσ α₂ α₁ rfl (hunit v hv), dInter_eq_klD2]

/-- Characterization of lower bounds on `minKL σSq (multiLevelConstellation α Ω_v)` in terms of
intra-level and inter-level distances. -/
theorem le_minKL_multiLevelConstellation_iff {K N : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N)
    {σSq : ℝ} (hσ : 0 < σSq) {Ω_v : Finset (Fin K → ℂ)} (hΩ : 2 ≤ Ω_v.card)
    (hunit : ∀ v ∈ Ω_v, sqNorm v = 1) {α : Fin N → ℝ} (hα₀ : 0 < α ⟨0, by omega⟩)
    (hmono : StrictMono α) (c : ℝ) :
    c ≤ minKL σSq (multiLevelConstellation α Ω_v) ↔
      (∀ n : Fin N, c ≤ dIntra σSq (α n) (unitaryMinDist Ω_v)) ∧
        (∀ n₁ n₂ : Fin N, n₁ ≠ n₂ → c ≤ dInter σSq (α n₁) (α n₂)) := by
  have hα_pos : ∀ n : Fin N, 0 < α n := fun n ↦
    lt_of_lt_of_le hα₀ (hmono.monotone (Nat.zero_le n.1))
  have hΩ_ne : Ω_v.Nonempty := Finset.card_pos.mp (by omega)
  have hcard_ml : 2 ≤ (multiLevelConstellation α Ω_v).card := by
    rw [card_multiLevelConstellation hunit hα_pos hmono.injective]
    nlinarith
  have hdisj := pairwiseDisjoint_levelSubset hunit (fun n ↦ (hα_pos n).le) hmono.injective
  constructor
  · intro hc
    refine ⟨fun n ↦ ?_, fun n₁ n₂ hne ↦ ?_⟩
    · rw [← min_levelSubset_eq_dIntra hK hσ hΩ hunit (hα_pos n)]
      have hcard_n : 2 ≤ (levelSubset (α n) Ω_v).card := by
        rw [card_levelSubset_of_ne_zero (hα_pos n).ne' Ω_v]
        exact hΩ
      rw [le_minKL_iff σSq hcard_n]
      intro s₁ hs₁ s₂ hs₂ hsne
      have hm₁ : s₁ ∈ multiLevelConstellation α Ω_v := by
        rcases (mem_levelSubset_iff (α n) Ω_v s₁).mp hs₁ with ⟨v, hv, rfl⟩
        exact (mem_multiLevelConstellation_iff α Ω_v _).mpr ⟨n, v, hv, rfl⟩
      have hm₂ : s₂ ∈ multiLevelConstellation α Ω_v := by
        rcases (mem_levelSubset_iff (α n) Ω_v s₂).mp hs₂ with ⟨v, hv, rfl⟩
        exact (mem_multiLevelConstellation_iff α Ω_v _).mpr ⟨n, v, hv, rfl⟩
      exact hc.trans (minKL_le_gaussianKLPerAntenna σSq hm₁ hm₂ hsne)
    · obtain ⟨s₁, hs₁, s₂, hs₂, hkl⟩ :=
        exists_eq_dInter_levelSubset hK hσ hΩ_ne hunit (α n₁) (α n₂)
      have hsne : s₁ ≠ s₂ := fun heq ↦
        Finset.disjoint_left.mp (hdisj (Set.mem_univ n₁) (Set.mem_univ n₂) hne)
          hs₁ (heq ▸ hs₂)
      have hm₁ : s₁ ∈ multiLevelConstellation α Ω_v := by
        rcases (mem_levelSubset_iff (α n₁) Ω_v s₁).mp hs₁ with ⟨v, hv, rfl⟩
        exact (mem_multiLevelConstellation_iff α Ω_v _).mpr ⟨n₁, v, hv, rfl⟩
      have hm₂ : s₂ ∈ multiLevelConstellation α Ω_v := by
        rcases (mem_levelSubset_iff (α n₂) Ω_v s₂).mp hs₂ with ⟨v, hv, rfl⟩
        exact (mem_multiLevelConstellation_iff α Ω_v _).mpr ⟨n₂, v, hv, rfl⟩
      rw [← hkl]
      exact hc.trans (minKL_le_gaussianKLPerAntenna σSq hm₁ hm₂ hsne)
  · rintro ⟨hintra, hinter⟩
    rw [le_minKL_iff σSq hcard_ml]
    intro s₁ hs₁ s₂ hs₂ hsne
    rcases (mem_multiLevelConstellation_iff α Ω_v s₁).mp hs₁ with ⟨n₁, v₁, hv₁, rfl⟩
    rcases (mem_multiLevelConstellation_iff α Ω_v s₂).mp hs₂ with ⟨n₂, v₂, hv₂, rfl⟩
    have hl₁ : (α n₁ : ℂ) • v₁ ∈ levelSubset (α n₁) Ω_v :=
      (mem_levelSubset_iff (α n₁) Ω_v _).mpr ⟨v₁, hv₁, rfl⟩
    have hl₂ : (α n₂ : ℂ) • v₂ ∈ levelSubset (α n₂) Ω_v :=
      (mem_levelSubset_iff (α n₂) Ω_v _).mpr ⟨v₂, hv₂, rfl⟩
    by_cases hn : n₁ = n₂
    · subst hn
      calc c
        _ ≤ dIntra σSq (α n₁) (unitaryMinDist Ω_v) := hintra n₁
        _ = minKL σSq (levelSubset (α n₁) Ω_v) :=
            (min_levelSubset_eq_dIntra hK hσ hΩ hunit (hα_pos n₁)).symm
        _ ≤ gaussianKLPerAntenna σSq ((α n₁ : ℂ) • v₁) ((α n₁ : ℂ) • v₂) :=
            minKL_le_gaussianKLPerAntenna σSq hl₁ hl₂ hsne
    · exact (hinter n₁ n₂ hn).trans
        (dInter_le_gaussianKLPerAntenna_levelSubset hK hσ hunit (α n₁) (α n₂) hl₁ hl₂)

/-- Exact decomposition of `minKL` over `multiLevelConstellation` into intra-level and
inter-level minimum KL distances for `N ≥ 2`. -/
theorem minKL_multiLevelConstellation_eq {K N : ℕ} (hK : 1 ≤ K) (hN : 2 ≤ N)
    {σSq : ℝ} (hσ : 0 < σSq) {Ω_v : Finset (Fin K → ℂ)} (hΩ : 2 ≤ Ω_v.card)
    (hunit : ∀ v ∈ Ω_v, sqNorm v = 1) {α : Fin N → ℝ} (hα₀ : 0 < α ⟨0, by omega⟩)
    (hmono : StrictMono α) :
    minKL σSq (multiLevelConstellation α Ω_v) =
      min
        ((@Finset.image _ _ (Classical.decEq ℝ)
          (fun n : Fin N ↦ dIntra σSq (α n) (unitaryMinDist Ω_v)) Finset.univ).min'
          (Finset.image_nonempty.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _⟩))
        ((@Finset.image _ _ (Classical.decEq ℝ)
          (fun p : Fin N × Fin N ↦ dInter σSq (α p.1) (α p.2)) Finset.univ.offDiag).min'
          (Finset.image_nonempty.mpr
            ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
              Finset.mem_offDiag.mpr
                ⟨Finset.mem_univ _, Finset.mem_univ _, by simp [Fin.ext_iff]⟩⟩)) := by
  classical
  apply le_antisymm
  · refine le_min ?_ ?_
    · rw [Finset.le_min'_iff]
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨n, _, rfl⟩
      exact ((le_minKL_multiLevelConstellation_iff hK (by omega) hσ hΩ hunit hα₀ hmono _).mp
        le_rfl).1 n
    · rw [Finset.le_min'_iff]
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨⟨n₁, n₂⟩, hp, rfl⟩
      rcases Finset.mem_offDiag.mp hp with ⟨_, _, hne⟩
      exact ((le_minKL_multiLevelConstellation_iff hK (by omega) hσ hΩ hunit hα₀ hmono _).mp
        le_rfl).2 n₁ n₂ hne
  · rw [le_minKL_multiLevelConstellation_iff hK (by omega) hσ hΩ hunit hα₀ hmono]
    refine ⟨fun n ↦ ?_, fun n₁ n₂ hne ↦ ?_⟩
    · exact (min_le_left _ _).trans
        (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨n, Finset.mem_univ n, rfl⟩))
    · exact (min_le_right _ _).trans
        (Finset.min'_le _ _ (Finset.mem_image.mpr
          ⟨(n₁, n₂), Finset.mem_offDiag.mpr ⟨Finset.mem_univ n₁, Finset.mem_univ n₂, hne⟩, rfl⟩))

/-! ### Monotonicity & Asymmetry Reductions (`line 227` → `eq. (231)`) -/

private lemma strictMonoOn_energyIntra {σSq T_v : ℝ} (hσ : 0 < σSq) (hT : 0 < T_v) :
    StrictMonoOn (fun u : ℝ ↦ u ^ 2 * T_v / (σSq * (σSq + u))) (Set.Ici 0) := by
  intro u hu v hv huv
  have hu0 : 0 ≤ u := hu
  have hdu : 0 < σSq * (σSq + u) := mul_pos hσ (by linarith)
  have hdv : 0 < σSq * (σSq + v) := mul_pos hσ (by linarith)
  rw [div_lt_div_iff₀ hdu hdv]
  have hdiff :
      v ^ 2 * T_v * (σSq * (σSq + u)) - u ^ 2 * T_v * (σSq * (σSq + v)) =
        T_v * σSq * (v - u) * (σSq * (v + u) + u * v) := by
    ring
  have hpos : 0 < T_v * σSq * (v - u) * (σSq * (v + u) + u * v) := by
    have h1 : 0 < v - u := sub_pos.mpr huv
    have h2 : 0 < σSq * (v + u) + u * v := by nlinarith
    positivity
  linarith

/-- `dIntra σSq a T_v` is strictly increasing in `a ≥ 0` when `0 < σSq` and `0 < T_v`. -/
theorem strictMonoOn_dIntra {σSq T_v : ℝ} (hσ : 0 < σSq) (hT : 0 < T_v) :
    StrictMonoOn (fun a ↦ dIntra σSq a T_v) (Set.Ici 0) := by
  intro a ha b hb hab
  have hsq : a ^ 2 < b ^ 2 := by nlinarith [show 0 ≤ a from ha]
  have hlt := strictMonoOn_energyIntra hσ hT (sq_nonneg a) (sq_nonneg b) hsq
  simpa only [dIntra_def, show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 from fun x ↦ by ring] using hlt

/-- `dIntra σSq a T_v` is monotone increasing in `a ≥ 0` when `0 < σSq` and `0 ≤ T_v`. -/
theorem monotoneOn_dIntra {σSq T_v : ℝ} (hσ : 0 < σSq) (hT : 0 ≤ T_v) :
    MonotoneOn (fun a ↦ dIntra σSq a T_v) (Set.Ici 0) := by
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · intro a _ b _ _
    simp [dIntra_def]
  · exact (strictMonoOn_dIntra hσ hTpos).monotoneOn

/-- Asymmetry inequality `x⁻¹ - ln(x⁻¹) - 1 < x - ln(x) - 1` for `1 < x`. -/
theorem dInterOfRatio_lt_self_inv {x : ℝ} (hx : 1 < x) :
    x⁻¹ - Real.log x⁻¹ - 1 < x - Real.log x - 1 := by
  let g : ℝ → ℝ := fun t ↦ t - t⁻¹ - 2 * Real.log t
  have hg_cont : ContinuousOn g (Set.Ici 1) := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [show (1 : ℝ) ≤ t from ht]
    exact ((continuousAt_id.sub (continuousAt_inv₀ ht0)).sub
      ((Real.continuousAt_log ht0).const_mul 2)).continuousWithinAt
  have hg_pos : ∀ t ∈ interior (Set.Ici (1 : ℝ)), 0 < deriv g t := by
    rw [interior_Ici]
    intro t ht
    have ht0 : t ≠ 0 := by linarith [show (1 : ℝ) < t from ht]
    have hd : HasDerivAt g (1 - -(t ^ 2)⁻¹ - 2 * t⁻¹) t :=
      ((hasDerivAt_id t).sub (hasDerivAt_inv ht0)).sub
        ((Real.hasDerivAt_log ht0).const_mul 2)
    rw [hd.deriv]
    have hrew : 1 - -(t ^ 2)⁻¹ - 2 * t⁻¹ = (t - 1) ^ 2 / t ^ 2 := by
      field_simp [ht0]
      ring
    rw [hrew]
    have ht1 : 0 < t - 1 := sub_pos.mpr ht
    positivity
  have hg_mono : StrictMonoOn g (Set.Ici 1) :=
    strictMonoOn_of_deriv_pos (convex_Ici 1) hg_cont hg_pos
  have hgx : g 1 < g x := hg_mono (Set.mem_Ici.mpr le_rfl) hx.le hx
  have hg1 : g 1 = 0 := by
    simp [g]
  rw [hg1] at hgx
  dsimp only [g] at hgx
  rw [Real.log_inv]
  linarith

/-- Asymmetric inter-level KL ordering `dInter σSq α₁ α₂ < dInter σSq α₂ α₁` when `0 ≤ α₁ < α₂`. -/
theorem dInter_lt_swap {σSq α₁ α₂ : ℝ} (hσ : 0 < σSq) (hα₁ : 0 ≤ α₁) (hα : α₁ < α₂) :
    dInter σSq α₁ α₂ < dInter σSq α₂ α₁ := by
  have h1 : 0 < σSq + α₁ ^ 2 := add_pos_of_pos_of_nonneg hσ (sq_nonneg α₁)
  have h2 : 0 < σSq + α₂ ^ 2 := add_pos_of_pos_of_nonneg hσ (sq_nonneg α₂)
  have hsq : α₁ ^ 2 < α₂ ^ 2 := by nlinarith
  set x := (σSq + α₂ ^ 2) / (σSq + α₁ ^ 2)
  have hx : 1 < x := (one_lt_div h1).mpr (by linarith)
  have hinv : x⁻¹ = (σSq + α₁ ^ 2) / (σSq + α₂ ^ 2) := inv_div _ _
  rw [dInter_def, dInter_def, ← hinv]
  exact dInterOfRatio_lt_self_inv hx

/-- `dInterOfRatio r = r⁻¹ - ln(r⁻¹) - 1` is strictly increasing on `[1, ∞)`. -/
theorem strictMonoOn_dInterOfRatio :
    StrictMonoOn dInterOfRatio (Set.Ici 1) := by
  have hcont : ContinuousOn dInterOfRatio (Set.Ici 1) := by
    intro r hr
    have hr0 : r ≠ 0 := by linarith [show (1 : ℝ) ≤ r from hr]
    have hinv0 : r⁻¹ ≠ 0 := inv_ne_zero hr0
    exact (((continuousAt_inv₀ hr0).sub
      ((Real.continuousAt_log hinv0).comp (continuousAt_inv₀ hr0))).sub
      continuousAt_const).continuousWithinAt
  have hpos : ∀ r ∈ interior (Set.Ici (1 : ℝ)), 0 < deriv dInterOfRatio r := by
    rw [interior_Ici]
    intro r hr
    have hr0 : r ≠ 0 := by linarith [show (1 : ℝ) < r from hr]
    have hinv0 : r⁻¹ ≠ 0 := inv_ne_zero hr0
    have hd : HasDerivAt dInterOfRatio (-(r ^ 2)⁻¹ - (r⁻¹)⁻¹ * -(r ^ 2)⁻¹ - 0) r :=
      ((hasDerivAt_inv hr0).sub
        ((Real.hasDerivAt_log hinv0).comp r (hasDerivAt_inv hr0))).sub (hasDerivAt_const r 1)
    rw [hd.deriv]
    have hrew : -(r ^ 2)⁻¹ - (r⁻¹)⁻¹ * -(r ^ 2)⁻¹ - 0 = (r - 1) / r ^ 2 := by
      field_simp [hr0]
      ring
    rw [hrew]
    have hr1 : 0 < r - 1 := sub_pos.mpr hr
    positivity
  exact strictMonoOn_of_deriv_pos (convex_Ici 1) hcont hpos

/-- Monotonicity of `dInter σSq α₁ ·` with respect to the upper level `α₂ ≤ α₃`. -/
theorem dInter_consec_le {σSq α₁ α₂ α₃ : ℝ} (hσ : 0 < σSq) (hα₁ : 0 ≤ α₁)
    (h₁₂ : α₁ ≤ α₂) (h₂₃ : α₂ ≤ α₃) :
    dInter σSq α₁ α₂ ≤ dInter σSq α₁ α₃ := by
  have hd1 : 0 < σSq + α₁ ^ 2 := add_pos_of_pos_of_nonneg hσ (sq_nonneg α₁)
  have hsq12 : α₁ ^ 2 ≤ α₂ ^ 2 := by nlinarith
  have hsq23 : α₂ ^ 2 ≤ α₃ ^ 2 := by nlinarith
  set r₁₂ := (σSq + α₂ ^ 2) / (σSq + α₁ ^ 2)
  set r₁₃ := (σSq + α₃ ^ 2) / (σSq + α₁ ^ 2)
  have hr₁₂ : 1 ≤ r₁₂ := (one_le_div hd1).mpr (by linarith)
  have hr₁₃ : 1 ≤ r₁₃ := (one_le_div hd1).mpr (by linarith)
  have hle : r₁₂ ≤ r₁₃ := div_le_div_of_nonneg_right (by linarith) hd1.le
  rw [dInter_eq_dInterOfRatio hσ α₁ α₂, dInter_eq_dInterOfRatio hσ α₁ α₃]
  exact strictMonoOn_dInterOfRatio.monotoneOn hr₁₂ hr₁₃ hle

/-- Strict monotonicity of `dInter σSq α₁ ·` with respect to the upper level `α₂ < α₃`. -/
theorem dInter_consec_lt {σSq α₁ α₂ α₃ : ℝ} (hσ : 0 < σSq) (hα₁ : 0 ≤ α₁)
    (h₁₂ : α₁ ≤ α₂) (h₂₃ : α₂ < α₃) :
    dInter σSq α₁ α₂ < dInter σSq α₁ α₃ := by
  have hd1 : 0 < σSq + α₁ ^ 2 := add_pos_of_pos_of_nonneg hσ (sq_nonneg α₁)
  have hsq12 : α₁ ^ 2 ≤ α₂ ^ 2 := by nlinarith
  have hsq23 : α₂ ^ 2 < α₃ ^ 2 := by nlinarith
  set r₁₂ := (σSq + α₂ ^ 2) / (σSq + α₁ ^ 2)
  set r₁₃ := (σSq + α₃ ^ 2) / (σSq + α₁ ^ 2)
  have hr₁₂ : 1 ≤ r₁₂ := (one_le_div hd1).mpr (by linarith)
  have hr₁₃ : 1 ≤ r₁₃ := (one_le_div hd1).mpr (by linarith)
  have hlt : r₁₂ < r₁₃ := div_lt_div_of_pos_right (by linarith) hd1
  rw [dInter_eq_dInterOfRatio hσ α₁ α₂, dInter_eq_dInterOfRatio hσ α₁ α₃]
  exact strictMonoOn_dInterOfRatio hr₁₂ hr₁₃ hlt

/-- Reduced multi-level max-min objective `min(D_intra(W_0), min_{n} D_inter(W_n, W_{n+1}))`
for `N ≥ 2`. -/
noncomputable def multiLevelObj {N : ℕ} (hN : 2 ≤ N) (σSq T_v : ℝ) (α : Fin N → ℝ) : ℝ :=
  min (dIntra σSq (α ⟨0, by omega⟩) T_v)
    ((@Finset.image _ _ (Classical.decEq ℝ)
      (fun n : Fin (N - 1) ↦ dInter σSq (α ⟨n.1, by omega⟩) (α ⟨n.1 + 1, by omega⟩))
      Finset.univ).min'
      (Finset.image_nonempty.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _⟩))

theorem multiLevelObj_def {N : ℕ} (hN : 2 ≤ N) (σSq T_v : ℝ) (α : Fin N → ℝ) :
    multiLevelObj hN σSq T_v α =
      min (dIntra σSq (α ⟨0, by omega⟩) T_v)
        ((@Finset.image _ _ (Classical.decEq ℝ)
          (fun n : Fin (N - 1) ↦ dInter σSq (α ⟨n.1, by omega⟩) (α ⟨n.1 + 1, by omega⟩))
          Finset.univ).min'
          (Finset.image_nonempty.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _⟩)) := by
  simp only [multiLevelObj]

theorem multiLevelObj_le_dIntra_zero {N : ℕ} (hN : 2 ≤ N) (σSq T_v : ℝ) (α : Fin N → ℝ) :
    multiLevelObj hN σSq T_v α ≤ dIntra σSq (α ⟨0, by omega⟩) T_v := by
  rw [multiLevelObj_def]
  exact min_le_left _ _

theorem multiLevelObj_le_dInter_succ {N : ℕ} (hN : 2 ≤ N) (σSq T_v : ℝ) (α : Fin N → ℝ)
    (n : Fin (N - 1)) :
    multiLevelObj hN σSq T_v α ≤ dInter σSq (α ⟨n.1, by omega⟩) (α ⟨n.1 + 1, by omega⟩) := by
  classical
  rw [multiLevelObj_def]
  exact (min_le_right _ _).trans
    (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨n, Finset.mem_univ n, rfl⟩))

theorem le_multiLevelObj_iff {N : ℕ} (hN : 2 ≤ N) (σSq T_v : ℝ) (α : Fin N → ℝ) (c : ℝ) :
    c ≤ multiLevelObj hN σSq T_v α ↔
      c ≤ dIntra σSq (α ⟨0, by omega⟩) T_v ∧
        ∀ n : Fin (N - 1),
          c ≤ dInter σSq (α ⟨n.1, by omega⟩) (α ⟨n.1 + 1, by omega⟩) := by
  classical
  rw [multiLevelObj_def, le_min_iff, Finset.le_min'_iff]
  constructor
  · rintro ⟨h0, hstep⟩
    exact ⟨h0, fun n ↦ hstep _ (Finset.mem_image.mpr ⟨n, Finset.mem_univ n, rfl⟩)⟩
  · rintro ⟨h0, hstep⟩
    refine ⟨h0, fun y hy ↦ ?_⟩
    rcases Finset.mem_image.mp hy with ⟨n, _, rfl⟩
    exact hstep n

/-- Reduction of `minKL` on a strictly increasing multi-level constellation to `multiLevelObj`
(lowest-level `D_intra` and consecutive forward `D_inter` terms). -/
theorem minKL_multiLevelConstellation_eq_multiLevelObj {K N : ℕ} (hK : 1 ≤ K) (hN : 2 ≤ N)
    {σSq : ℝ} (hσ : 0 < σSq) {Ω_v : Finset (Fin K → ℂ)} (hΩ : 2 ≤ Ω_v.card)
    (hunit : ∀ v ∈ Ω_v, sqNorm v = 1) {α : Fin N → ℝ} (hα₀ : 0 < α ⟨0, by omega⟩)
    (hmono : StrictMono α) :
    minKL σSq (multiLevelConstellation α Ω_v) =
      multiLevelObj hN σSq (unitaryMinDist Ω_v) α := by
  have hα_pos : ∀ n : Fin N, 0 < α n := fun n ↦
    lt_of_lt_of_le hα₀ (hmono.monotone (Nat.zero_le n.1))
  apply le_antisymm
  · rw [le_multiLevelObj_iff]
    have hmp := (le_minKL_multiLevelConstellation_iff hK (by omega) hσ hΩ hunit hα₀ hmono _).mp
      le_rfl
    exact ⟨hmp.1 ⟨0, by omega⟩, fun n ↦ hmp.2 ⟨n.1, by omega⟩ ⟨n.1 + 1, by omega⟩
      (by simp [Fin.ext_iff])⟩
  · rw [le_minKL_multiLevelConstellation_iff hK (by omega) hσ hΩ hunit hα₀ hmono]
    refine ⟨fun n ↦ ?_, fun n₁ n₂ hne ↦ ?_⟩
    · exact (multiLevelObj_le_dIntra_zero hN σSq (unitaryMinDist Ω_v) α).trans
        (monotoneOn_dIntra hσ (unitaryMinDist_nonneg hunit) hα₀.le (hα_pos n).le
          (hmono.monotone (Nat.zero_le n.1)))
    · have hn₁ : n₁.1 < N := n₁.isLt
      have hn₂ : n₂.1 < N := n₂.isLt
      have hne_val : n₁.1 ≠ n₂.1 := fun heq ↦ hne (Fin.ext heq)
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · have hstep := multiLevelObj_le_dInter_succ hN σSq (unitaryMinDist Ω_v) α
          ⟨n₁.1, by omega⟩
        have hle2 : α ⟨n₁.1 + 1, by omega⟩ ≤ α n₂ :=
          hmono.monotone (show n₁.1 + 1 ≤ n₂.1 by omega)
        exact hstep.trans
          (dInter_consec_le hσ (hα_pos n₁).le
            (hmono.monotone (show n₁.1 ≤ n₁.1 + 1 by omega)) hle2)
      · have hstep := multiLevelObj_le_dInter_succ hN σSq (unitaryMinDist Ω_v) α
          ⟨n₂.1, by omega⟩
        have hle2 : α ⟨n₂.1 + 1, by omega⟩ ≤ α n₁ :=
          hmono.monotone (show n₂.1 + 1 ≤ n₁.1 by omega)
        have hconsec := dInter_consec_le hσ (hα_pos n₂).le
          (hmono.monotone (show n₂.1 ≤ n₂.1 + 1 by omega)) hle2
        have hswap := dInter_lt_swap hσ (hα_pos n₂).le (hmono hgt)
        exact hstep.trans (hconsec.trans hswap.le)

/-! ### Geometric Ratio, Existence & Uniqueness of `(r_star, α_star)` (`(12a)–(13)`) -/

/-- Geometric partial sum `∑_{i=0}^{N-1} r^i`. -/
def geomSum (N : ℕ) (r : ℝ) : ℝ :=
  ∑ i : Fin N, r ^ (i : ℕ)

theorem geomSum_def (N : ℕ) (r : ℝ) :
    geomSum N r = ∑ i : Fin N, r ^ (i : ℕ) := by
  simp only [geomSum]

@[simp]
theorem geomSum_zero (r : ℝ) :
    geomSum 0 r = 0 := by
  simp [geomSum_def]

theorem geomSum_succ (N : ℕ) (r : ℝ) :
    geomSum (N + 1) r = geomSum N r + r ^ N := by
  simp [geomSum_def, Fin.sum_univ_castSucc]

@[simp]
theorem geomSum_one (N : ℕ) :
    geomSum N 1 = (N : ℝ) := by
  simp [geomSum_def]

theorem geomSum_mul_sub_one (N : ℕ) (r : ℝ) :
    geomSum N r * (r - 1) = r ^ N - 1 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [geomSum_succ, add_mul, ih, pow_succ]
    ring

theorem geomSum_eq_div {N : ℕ} {r : ℝ} (hr : r ≠ 1) :
    geomSum N r = (r ^ N - 1) / (r - 1) := by
  rw [eq_div_iff (sub_ne_zero.mpr hr)]
  exact geomSum_mul_sub_one N r

theorem geomSum_pos {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr : 0 ≤ r) :
    0 < geomSum N r := by
  rw [geomSum_def]
  have hle : r ^ ((⟨0, hN⟩ : Fin N) : ℕ) ≤ ∑ i : Fin N, r ^ (i : ℕ) :=
    Finset.single_le_sum (f := fun i : Fin N ↦ r ^ (i : ℕ))
      (fun i _ ↦ pow_nonneg hr (i : ℕ)) (Finset.mem_univ _)
  have hterm : (0 : ℝ) < r ^ ((⟨0, hN⟩ : Fin N) : ℕ) := by simp
  exact lt_of_lt_of_le hterm hle

theorem two_le_geomSum_of_one_le {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr : 1 ≤ r) :
    1 + r ≤ geomSum N r := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp [geomSum_def, Fin.sum_univ_two]
  | succ k hk ih =>
    rw [geomSum_succ]
    have hpow : 0 ≤ r ^ k := pow_nonneg (zero_le_one.trans hr) k
    linarith

theorem strictMonoOn_geomSum {N : ℕ} (hN : 2 ≤ N) :
    StrictMonoOn (geomSum N) (Set.Ici 0) := by
  intro r₁ hr₁ r₂ _ hlt
  rw [geomSum_def, geomSum_def]
  refine Finset.sum_lt_sum (fun i _ ↦ pow_le_pow_left₀ hr₁ hlt.le (i : ℕ)) ?_
  refine ⟨⟨1, by omega⟩, Finset.mem_univ _, ?_⟩
  simpa using hlt

theorem continuous_geomSum (N : ℕ) :
    Continuous (geomSum N) := by
  induction N with
  | zero =>
    have h0 : geomSum 0 = fun _ ↦ 0 := funext geomSum_zero
    rw [h0]
    exact continuous_const
  | succ n ih =>
    have hs : geomSum (n + 1) = fun r ↦ geomSum n r + r ^ n := funext (geomSum_succ n)
    rw [hs]
    exact ih.add (continuous_pow n)

/-- Base squared amplitude `α_0²(r) = N (σ² + 1) / (∑_{i=0}^{N-1} r^i) - σ²` determined by the
average unit power constraint under geometric energy spacing. -/
noncomputable def alphaZeroSq (N : ℕ) (σSq r : ℝ) : ℝ :=
  (N : ℝ) * (σSq + 1) / geomSum N r - σSq

theorem alphaZeroSq_def (N : ℕ) (σSq r : ℝ) :
    alphaZeroSq N σSq r = (N : ℝ) * (σSq + 1) / geomSum N r - σSq := by
  simp only [alphaZeroSq]

@[simp]
theorem alphaZeroSq_one {N : ℕ} (hN : 1 ≤ N) (σSq : ℝ) :
    alphaZeroSq N σSq 1 = 1 := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [alphaZeroSq_def, geomSum_one]
  field_simp [hNne]
  ring

theorem strictAntiOn_alphaZeroSq {N : ℕ} (hN : 2 ≤ N) {σSq : ℝ} (hσ : 0 < σSq) :
    StrictAntiOn (alphaZeroSq N σSq) (Set.Ici 1) := by
  intro r₁ hr₁ r₂ _ hlt
  have hg1 : 0 < geomSum N r₁ := geomSum_pos (by omega) (zero_le_one.trans hr₁)
  have hglt : geomSum N r₁ < geomSum N r₂ :=
    strictMonoOn_geomSum hN (zero_le_one.trans hr₁) (zero_le_one.trans (hr₁.trans hlt.le)) hlt
  have hnum : 0 < (N : ℝ) * (σSq + 1) := by
    have : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    positivity
  rw [alphaZeroSq_def, alphaZeroSq_def]
  linarith [div_lt_div_of_pos_left hnum hg1 hglt]

private lemma continuousOn_alphaZeroSq {N : ℕ} (hN : 1 ≤ N) (σSq : ℝ) :
    ContinuousOn (alphaZeroSq N σSq) (Set.Ici 0) := by
  have heq : alphaZeroSq N σSq = fun r ↦ (N : ℝ) * (σSq + 1) / geomSum N r - σSq :=
    funext (alphaZeroSq_def N σSq)
  rw [heq]
  exact (continuousOn_const.div (continuous_geomSum N).continuousOn
    (fun x hx ↦ (geomSum_pos hN hx).ne')).sub continuousOn_const

/-- Existence and uniqueness of the upper ratio threshold `r_max > 1` where `α_0²(r_max) = 0`. -/
theorem existsUnique_rMax {N : ℕ} (hN : 2 ≤ N) {σSq : ℝ} (hσ : 0 < σSq) :
    ∃! r_max : ℝ, 1 < r_max ∧ alphaZeroSq N σSq r_max = 0 := by
  set r_hi : ℝ := (N : ℝ) * (σSq + 1) / σSq
  have hN2 : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  have hr_hi_gt1 : 1 < r_hi := by
    rw [one_lt_div hσ]
    nlinarith
  have hcont : ContinuousOn (fun r ↦ -alphaZeroSq N σSq r) (Set.Icc 1 r_hi) :=
    (continuousOn_alphaZeroSq (by omega) σSq).neg.mono
      (fun r hr ↦ zero_le_one.trans hr.1)
  have hval1 : -alphaZeroSq N σSq 1 = -1 := by
    rw [alphaZeroSq_one (by omega)]
  have hval_hi : 0 < -alphaZeroSq N σSq r_hi := by
    have hg_ge : 1 + r_hi ≤ geomSum N r_hi := two_le_geomSum_of_one_le hN hr_hi_gt1.le
    have hr_hi_pos : 0 < r_hi := zero_lt_one.trans hr_hi_gt1
    have hnum : 0 < (N : ℝ) * (σSq + 1) := by positivity
    have hdiv_lt : (N : ℝ) * (σSq + 1) / geomSum N r_hi < σSq := by
      calc (N : ℝ) * (σSq + 1) / geomSum N r_hi
        _ < (N : ℝ) * (σSq + 1) / r_hi :=
            div_lt_div_of_pos_left hnum hr_hi_pos (by linarith)
        _ = σSq := by
            dsimp only [r_hi]
            field_simp [hσ.ne']
    rw [alphaZeroSq_def]
    linarith
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-alphaZeroSq N σSq 1) (-alphaZeroSq N σSq r_hi) := by
    rw [hval1]
    exact ⟨by norm_num, hval_hi.le⟩
  obtain ⟨r_max, hrmem, hrzero⟩ := intermediate_value_Icc hr_hi_gt1.le hcont h0_mem
  have hraz : alphaZeroSq N σSq r_max = 0 := neg_eq_zero.mp hrzero
  have hr_gt1 : 1 < r_max := by
    rcases eq_or_lt_of_le hrmem.1 with rfl | hlt
    · rw [alphaZeroSq_one (by omega)] at hraz
      norm_num at hraz
    · exact hlt
  refine ⟨r_max, ⟨hr_gt1, hraz⟩, ?_⟩
  rintro r' ⟨hr'_gt1, hr'_az⟩
  rcases lt_trichotomy r' r_max with hlt | rfl | hgt
  · have hstrict := strictAntiOn_alphaZeroSq hN hσ hr'_gt1.le hr_gt1.le hlt
    linarith
  · rfl
  · have hstrict := strictAntiOn_alphaZeroSq hN hσ hr_gt1.le hr'_gt1.le hgt
    linarith

/-- Upper ratio threshold `r_max > 1` where `α_0²(r_max) = 0`. -/
noncomputable def rMaxRatio {N : ℕ} (hN : 2 ≤ N) {σSq : ℝ} (hσ : 0 < σSq) : ℝ :=
  Classical.choose (existsUnique_rMax hN hσ).exists

theorem one_lt_rMaxRatio {N : ℕ} (hN : 2 ≤ N) {σSq : ℝ} (hσ : 0 < σSq) :
    1 < rMaxRatio hN hσ :=
  (Classical.choose_spec (existsUnique_rMax hN hσ).exists).1

theorem alphaZeroSq_rMaxRatio {N : ℕ} (hN : 2 ≤ N) {σSq : ℝ} (hσ : 0 < σSq) :
    alphaZeroSq N σSq (rMaxRatio hN hσ) = 0 :=
  (Classical.choose_spec (existsUnique_rMax hN hσ).exists).2

theorem alphaZeroSq_pos_of_lt_rMaxRatio {N : ℕ} (hN : 2 ≤ N) {σSq : ℝ} (hσ : 0 < σSq)
    {r : ℝ} (hr1 : 1 ≤ r) (hrmax : r < rMaxRatio hN hσ) :
    0 < alphaZeroSq N σSq r := by
  have hlt := strictAntiOn_alphaZeroSq hN hσ hr1 (one_lt_rMaxRatio hN hσ).le hrmax
  rw [alphaZeroSq_rMaxRatio] at hlt
  exact hlt

/-- Balance function `α_0²(r)² T_v / (σ² (σ² + α_0²(r))) - (r⁻¹ - ln(r⁻¹) - 1)` whose unique root
`r_star ∈ (1, r_max)` determines the optimal geometric energy ratio. -/
noncomputable def optimalRatioFun (N : ℕ) (σSq T_v r : ℝ) : ℝ :=
  (alphaZeroSq N σSq r) ^ 2 * T_v / (σSq * (σSq + alphaZeroSq N σSq r)) - dInterOfRatio r

theorem optimalRatioFun_def (N : ℕ) (σSq T_v r : ℝ) :
    optimalRatioFun N σSq T_v r =
      (alphaZeroSq N σSq r) ^ 2 * T_v / (σSq * (σSq + alphaZeroSq N σSq r)) -
        dInterOfRatio r := by
  simp only [optimalRatioFun]

theorem strictAntiOn_optimalRatioFun {N : ℕ} (hN : 2 ≤ N) {σSq : ℝ} (hσ : 0 < σSq)
    {T_v : ℝ} (hT : 0 < T_v) :
    StrictAntiOn (optimalRatioFun N σSq T_v) (Set.Icc 1 (rMaxRatio hN hσ)) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have ha₂_nonneg : 0 ≤ alphaZeroSq N σSq r₂ := by
    rcases eq_or_lt_of_le hr₂.2 with rfl | hr₂_lt
    · rw [alphaZeroSq_rMaxRatio]
    · exact (alphaZeroSq_pos_of_lt_rMaxRatio hN hσ hr₂.1 hr₂_lt).le
  have ha_lt : alphaZeroSq N σSq r₂ < alphaZeroSq N σSq r₁ :=
    strictAntiOn_alphaZeroSq hN hσ hr₁.1 hr₂.1 hlt
  have h1 : (alphaZeroSq N σSq r₂) ^ 2 * T_v / (σSq * (σSq + alphaZeroSq N σSq r₂)) <
      (alphaZeroSq N σSq r₁) ^ 2 * T_v / (σSq * (σSq + alphaZeroSq N σSq r₁)) :=
    strictMonoOn_energyIntra hσ hT ha₂_nonneg (ha₂_nonneg.trans ha_lt.le) ha_lt
  have h2 : dInterOfRatio r₁ < dInterOfRatio r₂ :=
    strictMonoOn_dInterOfRatio hr₁.1 hr₂.1 hlt
  rw [optimalRatioFun_def, optimalRatioFun_def]
  linarith

/-- Existence and uniqueness of the optimal geometric ratio `r_star ∈ (1, r_max)` balancing
intra-level and consecutive inter-level KL distances. -/
theorem existsUnique_optimalRatio {N : ℕ} (hN : 2 ≤ N) {σSq : ℝ} (hσ : 0 < σSq)
    {T_v : ℝ} (hT : 0 < T_v) :
    ∃! r_star : ℝ, 1 < r_star ∧ r_star < rMaxRatio hN hσ ∧
      optimalRatioFun N σSq T_v r_star = 0 := by
  have hN1 : 1 ≤ N := by omega
  set rmax := rMaxRatio hN hσ
  have hrmax_gt1 : 1 < rmax := one_lt_rMaxRatio hN hσ
  have hcont : ContinuousOn (fun r ↦ -optimalRatioFun N σSq T_v r) (Set.Icc 1 rmax) := by
    refine ContinuousOn.neg ?_
    intro r hr
    have ha_nonneg : 0 ≤ alphaZeroSq N σSq r := by
      rcases eq_or_lt_of_le hr.2 with rfl | hr_lt
      · rw [alphaZeroSq_rMaxRatio]
      · exact (alphaZeroSq_pos_of_lt_rMaxRatio hN hσ hr.1 hr_lt).le
    have hden_ne : σSq * (σSq + alphaZeroSq N σSq r) ≠ 0 :=
      (mul_pos hσ (add_pos_of_pos_of_nonneg hσ ha_nonneg)).ne'
    have ha_cont : ContinuousWithinAt (alphaZeroSq N σSq) (Set.Icc 1 rmax) r :=
      ((continuousOn_alphaZeroSq hN1 σSq).mono
        (fun (x : ℝ) (hx : x ∈ Set.Icc 1 rmax) ↦ zero_le_one.trans hx.1)) r hr
    have hr0 : r ≠ 0 := by linarith [hr.1]
    have hd_cont : ContinuousWithinAt dInterOfRatio (Set.Icc 1 rmax) r := by
      have hinv0 : r⁻¹ ≠ 0 := inv_ne_zero hr0
      exact (((continuousAt_inv₀ hr0).sub
        ((Real.continuousAt_log hinv0).comp (continuousAt_inv₀ hr0))).sub
        continuousAt_const).continuousWithinAt
    have hnum_cont : ContinuousWithinAt
        (fun x ↦ (alphaZeroSq N σSq x) ^ 2 * T_v) (Set.Icc 1 rmax) r :=
      (ha_cont.pow 2).mul continuousWithinAt_const
    have hden_cont : ContinuousWithinAt
        (fun x ↦ σSq * (σSq + alphaZeroSq N σSq x)) (Set.Icc 1 rmax) r :=
      continuousWithinAt_const.mul (continuousWithinAt_const.add ha_cont)
    exact (hnum_cont.div hden_cont hden_ne).sub hd_cont
  have hval1 : optimalRatioFun N σSq T_v 1 = T_v / (σSq * (σSq + 1)) := by
    rw [optimalRatioFun_def, alphaZeroSq_one hN1, dInterOfRatio_one]
    ring
  have hval1_pos : 0 < optimalRatioFun N σSq T_v 1 := by
    rw [hval1]
    positivity
  have hval_max : optimalRatioFun N σSq T_v rmax = -dInterOfRatio rmax := by
    rw [optimalRatioFun_def, alphaZeroSq_rMaxRatio]
    ring
  have hval_max_neg : optimalRatioFun N σSq T_v rmax < 0 := by
    rw [hval_max]
    have hpos : 0 < dInterOfRatio rmax := by
      rw [← dInterOfRatio_one]
      exact strictMonoOn_dInterOfRatio (Set.mem_Ici.mpr le_rfl) hrmax_gt1.le hrmax_gt1
    linarith
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-optimalRatioFun N σSq T_v 1)
      (-optimalRatioFun N σSq T_v rmax) :=
    ⟨by linarith, by linarith⟩
  obtain ⟨r_star, hrmem, hrzero⟩ := intermediate_value_Icc hrmax_gt1.le hcont h0_mem
  have hrfun : optimalRatioFun N σSq T_v r_star = 0 := neg_eq_zero.mp hrzero
  have hr_gt1 : 1 < r_star := by
    rcases eq_or_lt_of_le hrmem.1 with rfl | hlt
    · linarith
    · exact hlt
  have hr_lt_max : r_star < rmax := by
    rcases eq_or_lt_of_le hrmem.2 with heq | hlt
    · rw [heq] at hrfun
      linarith
    · exact hlt
  refine ⟨r_star, ⟨hr_gt1, hr_lt_max, hrfun⟩, ?_⟩
  rintro r' ⟨hr'_gt1, hr'_lt_max, hr'_fun⟩
  have hanti := strictAntiOn_optimalRatioFun hN hσ hT
  rcases lt_trichotomy r' r_star with hlt | rfl | hgt
  · have hstrict := hanti ⟨hr'_gt1.le, hr'_lt_max.le⟩ ⟨hr_gt1.le, hr_lt_max.le⟩ hlt
    linarith
  · rfl
  · have hstrict := hanti ⟨hr_gt1.le, hr_lt_max.le⟩ ⟨hr'_gt1.le, hr'_lt_max.le⟩ hgt
    linarith

/-- Unique optimal consecutive energy ratio `r_star ∈ (1, r_max)`. -/
noncomputable def optimalRatio {N : ℕ} (hN : 2 ≤ N) {σSq : ℝ} (hσ : 0 < σSq)
    {T_v : ℝ} (hT : 0 < T_v) : ℝ :=
  Classical.choose (existsUnique_optimalRatio hN hσ hT).exists

theorem one_lt_optimalRatio {N : ℕ} (hN : 2 ≤ N) {σSq : ℝ} (hσ : 0 < σSq)
    {T_v : ℝ} (hT : 0 < T_v) :
    1 < optimalRatio hN hσ hT :=
  (Classical.choose_spec (existsUnique_optimalRatio hN hσ hT).exists).1

theorem optimalRatio_lt_rMaxRatio {N : ℕ} (hN : 2 ≤ N) {σSq : ℝ} (hσ : 0 < σSq)
    {T_v : ℝ} (hT : 0 < T_v) :
    optimalRatio hN hσ hT < rMaxRatio hN hσ :=
  (Classical.choose_spec (existsUnique_optimalRatio hN hσ hT).exists).2.1

theorem optimalRatioFun_optimalRatio {N : ℕ} (hN : 2 ≤ N) {σSq : ℝ} (hσ : 0 < σSq)
    {T_v : ℝ} (hT : 0 < T_v) :
    optimalRatioFun N σSq T_v (optimalRatio hN hσ hT) = 0 :=
  (Classical.choose_spec (existsUnique_optimalRatio hN hσ hT).exists).2.2

/-- Optimal multi-level amplitude profile `α_star n` (`n : Fin N`) under fixed bit allocation. -/
noncomputable def optimalAmplitudes {N : ℕ} (hN : 2 ≤ N) {σSq : ℝ} (hσ : 0 < σSq)
    {T_v : ℝ} (hT : 0 < T_v) (n : Fin N) : ℝ :=
  Real.sqrt ((σSq + alphaZeroSq N σSq (optimalRatio hN hσ hT)) *
    (optimalRatio hN hσ hT) ^ (n : ℕ) - σSq)

theorem optimalAmplitudes_def {N : ℕ} (hN : 2 ≤ N) {σSq : ℝ} (hσ : 0 < σSq)
    {T_v : ℝ} (hT : 0 < T_v) (n : Fin N) :
    optimalAmplitudes hN hσ hT n =
      Real.sqrt ((σSq + alphaZeroSq N σSq (optimalRatio hN hσ hT)) *
        (optimalRatio hN hσ hT) ^ (n : ℕ) - σSq) := by
  simp only [optimalAmplitudes]

private lemma optimalAmplitudes_radicand_pos {N : ℕ} (hN : 2 ≤ N) {σSq : ℝ} (hσ : 0 < σSq)
    {T_v : ℝ} (hT : 0 < T_v) (n : Fin N) :
    0 < (σSq + alphaZeroSq N σSq (optimalRatio hN hσ hT)) *
      (optimalRatio hN hσ hT) ^ (n : ℕ) - σSq := by
  have hr1 : 1 < optimalRatio hN hσ hT := one_lt_optimalRatio hN hσ hT
  have ha0 : 0 < alphaZeroSq N σSq (optimalRatio hN hσ hT) :=
    alphaZeroSq_pos_of_lt_rMaxRatio hN hσ hr1.le (optimalRatio_lt_rMaxRatio hN hσ hT)
  have hpow : 1 ≤ (optimalRatio hN hσ hT) ^ (n : ℕ) := one_le_pow₀ hr1.le
  have hbase : 0 < σSq + alphaZeroSq N σSq (optimalRatio hN hσ hT) := by linarith
  nlinarith

theorem optimalAmplitudes_pos {N : ℕ} (hN : 2 ≤ N) {σSq : ℝ} (hσ : 0 < σSq)
    {T_v : ℝ} (hT : 0 < T_v) (n : Fin N) :
    0 < optimalAmplitudes hN hσ hT n := by
  rw [optimalAmplitudes_def]
  exact Real.sqrt_pos.mpr (optimalAmplitudes_radicand_pos hN hσ hT n)

theorem optimalAmplitudes_sq {N : ℕ} (hN : 2 ≤ N) {σSq : ℝ} (hσ : 0 < σSq)
    {T_v : ℝ} (hT : 0 < T_v) (n : Fin N) :
    (optimalAmplitudes hN hσ hT n) ^ 2 =
      (σSq + alphaZeroSq N σSq (optimalRatio hN hσ hT)) *
        (optimalRatio hN hσ hT) ^ (n : ℕ) - σSq := by
  rw [optimalAmplitudes_def]
  exact Real.sq_sqrt (optimalAmplitudes_radicand_pos hN hσ hT n).le

theorem optimalAmplitudes_zero_sq {N : ℕ} (hN : 2 ≤ N) {σSq : ℝ} (hσ : 0 < σSq)
    {T_v : ℝ} (hT : 0 < T_v) :
    (optimalAmplitudes hN hσ hT ⟨0, by omega⟩) ^ 2 =
      alphaZeroSq N σSq (optimalRatio hN hσ hT) := by
  rw [optimalAmplitudes_sq]
  simp

theorem optimalAmplitudes_strictMono {N : ℕ} (hN : 2 ≤ N) {σSq : ℝ} (hσ : 0 < σSq)
    {T_v : ℝ} (hT : 0 < T_v) :
    StrictMono (optimalAmplitudes hN hσ hT) := by
  intro i j hij
  have hr1 : 1 < optimalRatio hN hσ hT := one_lt_optimalRatio hN hσ hT
  have ha0 : 0 < alphaZeroSq N σSq (optimalRatio hN hσ hT) :=
    alphaZeroSq_pos_of_lt_rMaxRatio hN hσ hr1.le (optimalRatio_lt_rMaxRatio hN hσ hT)
  have hpow : (optimalRatio hN hσ hT) ^ (i : ℕ) < (optimalRatio hN hσ hT) ^ (j : ℕ) :=
    pow_lt_pow_right₀ hr1 hij
  have hsq_lt : (optimalAmplitudes hN hσ hT i) ^ 2 < (optimalAmplitudes hN hσ hT j) ^ 2 := by
    rw [optimalAmplitudes_sq, optimalAmplitudes_sq]
    nlinarith
  nlinarith [optimalAmplitudes_pos hN hσ hT i, optimalAmplitudes_pos hN hσ hT j]

/-- Geometric consecutive energy ratio identity `(σ² + α_{n+1}²) / (σ² + α_n²) = r_star`. -/
theorem optimalAmplitudes_ratio_eq {N : ℕ} (hN : 2 ≤ N) {σSq : ℝ} (hσ : 0 < σSq)
    {T_v : ℝ} (hT : 0 < T_v) (n : Fin (N - 1)) :
    (σSq + (optimalAmplitudes hN hσ hT ⟨n.1 + 1, by omega⟩) ^ 2) /
      (σSq + (optimalAmplitudes hN hσ hT ⟨n.1, by omega⟩) ^ 2) =
      optimalRatio hN hσ hT := by
  have hden : σSq + (optimalAmplitudes hN hσ hT ⟨n.1, by omega⟩) ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg hσ (sq_nonneg _)).ne'
  rw [div_eq_iff (b := σSq + (optimalAmplitudes hN hσ hT ⟨n.1, by omega⟩) ^ 2) hden,
    optimalAmplitudes_sq, optimalAmplitudes_sq, pow_succ]
  ring

/-- Equal-distance balance `D_intra(W_0) = D_inter(W_n, W_{n+1})` at the optimal amplitudes. -/
theorem optimalAmplitudes_balance_eq {N : ℕ} (hN : 2 ≤ N) {σSq : ℝ} (hσ : 0 < σSq)
    {T_v : ℝ} (hT : 0 < T_v) :
    dIntra σSq (optimalAmplitudes hN hσ hT ⟨0, by omega⟩) T_v =
      dInterOfRatio (optimalRatio hN hσ hT) := by
  have h4 : (optimalAmplitudes hN hσ hT ⟨0, by omega⟩) ^ 4 =
      (alphaZeroSq N σSq (optimalRatio hN hσ hT)) ^ 2 := by
    calc (optimalAmplitudes hN hσ hT ⟨0, by omega⟩) ^ 4
      _ = ((optimalAmplitudes hN hσ hT ⟨0, by omega⟩) ^ 2) ^ 2 := by ring
      _ = (alphaZeroSq N σSq (optimalRatio hN hσ hT)) ^ 2 := by
          rw [optimalAmplitudes_zero_sq]
  have hfun := optimalRatioFun_optimalRatio hN hσ hT
  rw [dIntra_def, h4, optimalAmplitudes_zero_sq]
  rw [optimalRatioFun_def] at hfun
  linarith

/-- Average unit power constraint `(1 / N) ∑_{n=0}^{N-1} (α_star n)² = 1`. -/
theorem optimalAmplitudes_power_constraint {N : ℕ} (hN : 2 ≤ N) {σSq : ℝ} (hσ : 0 < σSq)
    {T_v : ℝ} (hT : 0 < T_v) :
    (N : ℝ)⁻¹ * ∑ n : Fin N, (optimalAmplitudes hN hσ hT n) ^ 2 = 1 := by
  set r := optimalRatio hN hσ hT with hr_def
  have hr1 : 1 < r := one_lt_optimalRatio hN hσ hT
  have hg_ne : geomSum N r ≠ 0 := (geomSum_pos (by omega) (zero_le_one.trans hr1.le)).ne'
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : ∑ n : Fin N, (σSq + (optimalAmplitudes hN hσ hT n) ^ 2) =
      (N : ℝ) * (σSq + 1) := by
    have hterm : ∀ n : Fin N, σSq + (optimalAmplitudes hN hσ hT n) ^ 2 =
        (σSq + alphaZeroSq N σSq r) * r ^ (n : ℕ) := by
      intro n
      rw [optimalAmplitudes_sq, ← hr_def]
      ring
    simp_rw [hterm, ← Finset.mul_sum, ← geomSum_def, alphaZeroSq_def]
    field_simp [hg_ne]
    ring
  have hsum_split : ∑ n : Fin N, (σSq + (optimalAmplitudes hN hσ hT n) ^ 2) =
      (N : ℝ) * σSq + ∑ n : Fin N, (optimalAmplitudes hN hσ hT n) ^ 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hsq_sum : ∑ n : Fin N, (optimalAmplitudes hN hσ hT n) ^ 2 = (N : ℝ) := by
    linarith
  rw [hsq_sum, inv_mul_cancel₀ hN_ne]

/-- Closed-form geometric sum normalization `(σ² + α_0²) (r^N - 1) / (r - 1) = N (σ² + 1)`. -/
theorem optimalAmplitudes_geom_sum {N : ℕ} (hN : 2 ≤ N) {σSq : ℝ} (hσ : 0 < σSq)
    {T_v : ℝ} (hT : 0 < T_v) :
    (σSq + (optimalAmplitudes hN hσ hT ⟨0, by omega⟩) ^ 2) *
      ((optimalRatio hN hσ hT) ^ N - 1) / (optimalRatio hN hσ hT - 1) =
      (N : ℝ) * (σSq + 1) := by
  set r := optimalRatio hN hσ hT with hr_def
  have hr1 : 1 < r := one_lt_optimalRatio hN hσ hT
  have hr_ne : r ≠ 1 := hr1.ne'
  have hg_ne : geomSum N r ≠ 0 := (geomSum_pos (by omega) (zero_le_one.trans hr1.le)).ne'
  rw [optimalAmplitudes_zero_sq, ← hr_def, mul_div_assoc, ← geomSum_eq_div hr_ne,
    alphaZeroSq_def]
  field_simp [hg_ne]
  ring

/-- Value of `multiLevelObj` at `optimalAmplitudes` equals
`dInterOfRatio (optimalRatio hN hσ hT)`. -/
theorem multiLevelObj_optimalAmplitudes_eq {N : ℕ} (hN : 2 ≤ N) {σSq : ℝ} (hσ : 0 < σSq)
    {T_v : ℝ} (hT : 0 < T_v) :
    multiLevelObj hN σSq T_v (optimalAmplitudes hN hσ hT) =
      dInterOfRatio (optimalRatio hN hσ hT) := by
  apply le_antisymm
  · rw [← optimalAmplitudes_balance_eq hN hσ hT]
    exact multiLevelObj_le_dIntra_zero hN σSq T_v (optimalAmplitudes hN hσ hT)
  · rw [le_multiLevelObj_iff]
    refine ⟨(optimalAmplitudes_balance_eq hN hσ hT).ge, fun n ↦ ?_⟩
    rw [dInter_eq_dInterOfRatio hσ, optimalAmplitudes_ratio_eq hN hσ hT n]

/-! ### Appendix A Global Optimality & Uniqueness (`lines 351–368`) + `N = 1` Case -/

/-- Global optimality of `optimalAmplitudes` over all nondecreasing amplitude profiles satisfying
the average unit power constraint `(1 / N) ∑_{n=0}^{N-1} (α n)² = 1` (Appendix A). -/
theorem multiLevelObj_le_optimalAmplitudes {N : ℕ} (hN : 2 ≤ N) {σSq : ℝ} (hσ : 0 < σSq)
    {T_v : ℝ} (hT : 0 < T_v) {α : Fin N → ℝ} (hnonneg : ∀ n : Fin N, 0 ≤ α n)
    (hmono : ∀ n : Fin (N - 1), α ⟨n.1, by omega⟩ ≤ α ⟨n.1 + 1, by omega⟩)
    (hpow : (N : ℝ)⁻¹ * ∑ n : Fin N, (α n) ^ 2 = 1) :
    multiLevelObj hN σSq T_v α ≤
      multiLevelObj hN σSq T_v (optimalAmplitudes hN hσ hT) := by
  by_contra! hgt
  set α_star := optimalAmplitudes hN hσ hT
  set r_star := optimalRatio hN hσ hT
  have hobj_star := multiLevelObj_optimalAmplitudes_eq hN hσ hT
  have hbal := optimalAmplitudes_balance_eq hN hσ hT
  have h0_lt : α_star ⟨0, by omega⟩ < α ⟨0, by omega⟩ := by
    have hd_lt : dIntra σSq (α_star ⟨0, by omega⟩) T_v <
        dIntra σSq (α ⟨0, by omega⟩) T_v := by
      have h1 : dIntra σSq (α_star ⟨0, by omega⟩) T_v = multiLevelObj hN σSq T_v α_star := by
        rw [hbal, hobj_star]
      have h2 : multiLevelObj hN σSq T_v α ≤ dIntra σSq (α ⟨0, by omega⟩) T_v :=
        multiLevelObj_le_dIntra_zero hN σSq T_v α
      linarith
    by_contra! hle
    exact (strictMonoOn_dIntra hσ hT).monotoneOn (hnonneg ⟨0, by omega⟩)
      (optimalAmplitudes_pos hN hσ hT ⟨0, by omega⟩).le hle |>.not_gt hd_lt
  have hr_lt : ∀ n : Fin (N - 1),
      r_star < (σSq + (α ⟨n.1 + 1, by omega⟩) ^ 2) / (σSq + (α ⟨n.1, by omega⟩) ^ 2) := by
    intro n
    set r_hat := (σSq + (α ⟨n.1 + 1, by omega⟩) ^ 2) / (σSq + (α ⟨n.1, by omega⟩) ^ 2)
    have hden : 0 < σSq + (α ⟨n.1, by omega⟩) ^ 2 :=
      add_pos_of_pos_of_nonneg hσ (sq_nonneg _)
    have hsq_le : (α ⟨n.1, by omega⟩) ^ 2 ≤ (α ⟨n.1 + 1, by omega⟩) ^ 2 := by
      nlinarith [hnonneg ⟨n.1, by omega⟩, hmono n]
    have hr_hat_ge1 : 1 ≤ r_hat := (one_le_div hden).mpr (by linarith)
    have hd_lt : dInterOfRatio r_star < dInterOfRatio r_hat := by
      rw [← hobj_star, ← dInter_eq_dInterOfRatio hσ]
      exact hgt.trans_le (multiLevelObj_le_dInter_succ hN σSq T_v α n)
    by_contra! hle
    exact (strictMonoOn_dInterOfRatio.monotoneOn hr_hat_ge1 (one_lt_optimalRatio hN hσ hT).le
      hle).not_gt hd_lt
  have hstep_lt : ∀ (k : ℕ) (hk : k < N),
      σSq + (α_star ⟨k, hk⟩) ^ 2 < σSq + (α ⟨k, hk⟩) ^ 2 := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0_pos : 0 ≤ α_star ⟨0, by omega⟩ :=
        (optimalAmplitudes_pos hN hσ hT ⟨0, by omega⟩).le
      have hsq : (α_star ⟨0, hk⟩) ^ 2 < (α ⟨0, hk⟩) ^ 2 := by nlinarith
      linarith
    | succ k ih =>
      intro hk
      have hk' : k < N := by omega
      have hprev := ih hk'
      have hprev_pos : 0 < σSq + (α_star ⟨k, hk'⟩) ^ 2 :=
        add_pos_of_pos_of_nonneg hσ (sq_nonneg _)
      have hr_pos : 0 < r_star := zero_lt_one.trans (one_lt_optimalRatio hN hσ hT)
      have hrk := hr_lt ⟨k, by omega⟩
      have hden_ne : σSq + (α ⟨k, hk'⟩) ^ 2 ≠ 0 :=
        (add_pos_of_pos_of_nonneg hσ (sq_nonneg _)).ne'
      have hmul := mul_lt_mul'' hprev hrk hprev_pos.le hr_pos.le
      have hlhs : (σSq + (α_star ⟨k, hk'⟩) ^ 2) * r_star =
          σSq + (α_star ⟨k + 1, hk⟩) ^ 2 := by
        have hrat := optimalAmplitudes_ratio_eq hN hσ hT ⟨k, by omega⟩
        rw [div_eq_iff (b := σSq + (optimalAmplitudes hN hσ hT ⟨k, by omega⟩) ^ 2)
          (add_pos_of_pos_of_nonneg hσ (sq_nonneg _)).ne'] at hrat
        linarith
      have hrhs : (σSq + (α ⟨k, hk'⟩) ^ 2) *
          ((σSq + (α ⟨k + 1, hk⟩) ^ 2) / (σSq + (α ⟨k, hk'⟩) ^ 2)) =
          σSq + (α ⟨k + 1, hk⟩) ^ 2 :=
        mul_div_cancel₀ _ hden_ne
      linarith
  have hsum_lt : ∑ n : Fin N, (α_star n) ^ 2 < ∑ n : Fin N, (α n) ^ 2 := by
    refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun n _ ↦ ?_
    linarith [hstep_lt n.1 n.2]
  have hpow_star := optimalAmplitudes_power_constraint hN hσ hT
  have hN_inv_pos : 0 < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hmul_lt := mul_lt_mul_of_pos_left hsum_lt hN_inv_pos
  linarith

/-- Uniqueness of `optimalAmplitudes`: equality in the multi-level max-min objective under the
power and monotonicity constraints holds if and only if `α = optimalAmplitudes hN hσ hT`
(Appendix A). -/
theorem eq_optimalAmplitudes_of_multiLevelObj_eq {N : ℕ} (hN : 2 ≤ N) {σSq : ℝ} (hσ : 0 < σSq)
    {T_v : ℝ} (hT : 0 < T_v) {α : Fin N → ℝ} (hnonneg : ∀ n : Fin N, 0 ≤ α n)
    (hmono : ∀ n : Fin (N - 1), α ⟨n.1, by omega⟩ ≤ α ⟨n.1 + 1, by omega⟩)
    (hpow : (N : ℝ)⁻¹ * ∑ n : Fin N, (α n) ^ 2 = 1) :
    multiLevelObj hN σSq T_v α =
      multiLevelObj hN σSq T_v (optimalAmplitudes hN hσ hT) ↔
      α = optimalAmplitudes hN hσ hT := by
  constructor
  · intro heq
    set α_star := optimalAmplitudes hN hσ hT
    set r_star := optimalRatio hN hσ hT
    have hobj_star := multiLevelObj_optimalAmplitudes_eq hN hσ hT
    have hbal := optimalAmplitudes_balance_eq hN hσ hT
    have h0_le : α_star ⟨0, by omega⟩ ≤ α ⟨0, by omega⟩ := by
      have hd_le : dIntra σSq (α_star ⟨0, by omega⟩) T_v ≤
          dIntra σSq (α ⟨0, by omega⟩) T_v := by
        rw [hbal, ← hobj_star, ← heq]
        exact multiLevelObj_le_dIntra_zero hN σSq T_v α
      by_contra! hlt
      exact ((strictMonoOn_dIntra hσ hT) (hnonneg ⟨0, by omega⟩)
        (optimalAmplitudes_pos hN hσ hT ⟨0, by omega⟩).le hlt).not_ge hd_le
    have hr_le : ∀ n : Fin (N - 1),
        r_star ≤ (σSq + (α ⟨n.1 + 1, by omega⟩) ^ 2) / (σSq + (α ⟨n.1, by omega⟩) ^ 2) := by
      intro n
      set r_hat := (σSq + (α ⟨n.1 + 1, by omega⟩) ^ 2) / (σSq + (α ⟨n.1, by omega⟩) ^ 2)
      have hden : 0 < σSq + (α ⟨n.1, by omega⟩) ^ 2 :=
        add_pos_of_pos_of_nonneg hσ (sq_nonneg _)
      have hsq_le : (α ⟨n.1, by omega⟩) ^ 2 ≤ (α ⟨n.1 + 1, by omega⟩) ^ 2 := by
        nlinarith [hnonneg ⟨n.1, by omega⟩, hmono n]
      have hr_hat_ge1 : 1 ≤ r_hat := (one_le_div hden).mpr (by linarith)
      have hd_le : dInterOfRatio r_star ≤ dInterOfRatio r_hat := by
        rw [← hobj_star, ← heq, ← dInter_eq_dInterOfRatio hσ]
        exact multiLevelObj_le_dInter_succ hN σSq T_v α n
      by_contra! hlt
      exact (strictMonoOn_dInterOfRatio hr_hat_ge1 (one_lt_optimalRatio hN hσ hT).le hlt).not_ge
        hd_le
    have hstep_le : ∀ (k : ℕ) (hk : k < N),
        σSq + (α_star ⟨k, hk⟩) ^ 2 ≤ σSq + (α ⟨k, hk⟩) ^ 2 := by
      intro k
      induction k with
      | zero =>
        intro hk
        have h0_pos : 0 ≤ α_star ⟨0, by omega⟩ :=
          (optimalAmplitudes_pos hN hσ hT ⟨0, by omega⟩).le
        have hsq : (α_star ⟨0, hk⟩) ^ 2 ≤ (α ⟨0, hk⟩) ^ 2 := by nlinarith
        linarith
      | succ k ih =>
        intro hk
        have hk' : k < N := by omega
        have hprev := ih hk'
        have hprev_pos : 0 ≤ σSq + (α_star ⟨k, hk'⟩) ^ 2 :=
          (add_pos_of_pos_of_nonneg hσ (sq_nonneg _)).le
        have hr_pos : 0 ≤ r_star := (zero_lt_one.trans (one_lt_optimalRatio hN hσ hT)).le
        have hrk := hr_le ⟨k, by omega⟩
        have hden_ne : σSq + (α ⟨k, hk'⟩) ^ 2 ≠ 0 :=
          (add_pos_of_pos_of_nonneg hσ (sq_nonneg _)).ne'
        have hmul := mul_le_mul hprev hrk hr_pos (hprev_pos.trans hprev)
        have hlhs : (σSq + (α_star ⟨k, hk'⟩) ^ 2) * r_star =
            σSq + (α_star ⟨k + 1, hk⟩) ^ 2 := by
          have hrat := optimalAmplitudes_ratio_eq hN hσ hT ⟨k, by omega⟩
          rw [div_eq_iff (b := σSq + (optimalAmplitudes hN hσ hT ⟨k, by omega⟩) ^ 2)
            (add_pos_of_pos_of_nonneg hσ (sq_nonneg _)).ne'] at hrat
          linarith
        have hrhs : (σSq + (α ⟨k, hk'⟩) ^ 2) *
            ((σSq + (α ⟨k + 1, hk⟩) ^ 2) / (σSq + (α ⟨k, hk'⟩) ^ 2)) =
            σSq + (α ⟨k + 1, hk⟩) ^ 2 :=
          mul_div_cancel₀ _ hden_ne
        linarith
    have hpow_star := optimalAmplitudes_power_constraint hN hσ hT
    have hN_cast_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum_eq : ∑ n : Fin N, ((α n) ^ 2 - (α_star n) ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib]
      have h1 : ∑ n : Fin N, (α n) ^ 2 = (N : ℝ) := by
        rw [inv_mul_eq_iff_eq_mul₀ hN_cast_ne] at hpow
        linarith
      have h2 : ∑ n : Fin N, (α_star n) ^ 2 = (N : ℝ) := by
        rw [inv_mul_eq_iff_eq_mul₀ hN_cast_ne] at hpow_star
        linarith
      linarith
    have hdiff_nonneg : ∀ n ∈ (Finset.univ : Finset (Fin N)),
        0 ≤ (α n) ^ 2 - (α_star n) ^ 2 := fun n _ ↦ by
      linarith [hstep_le n.1 n.2]
    have hall_sq := (Finset.sum_eq_zero_iff_of_nonneg hdiff_nonneg).mp hsum_eq
    ext n
    have hsq_eq : (α n) ^ 2 = (α_star n) ^ 2 := sub_eq_zero.mp (hall_sq n (Finset.mem_univ n))
    have hpos_star : 0 ≤ α_star n := (optimalAmplitudes_pos hN hσ hT n).le
    have hpos_a : 0 ≤ α n := hnonneg n
    nlinarith
  · rintro rfl
    rfl

/-- Combined constellation-level optimality and uniqueness theorem directly in terms of `minKL`
over `multiLevelConstellation α Ω_v` for strictly increasing positive amplitude levels. -/
theorem minKL_multiLevelConstellation_le_optimal {K N : ℕ} (hK : 1 ≤ K) (hN : 2 ≤ N)
    {σSq : ℝ} (hσ : 0 < σSq) {Ω_v : Finset (Fin K → ℂ)} (hΩ : 2 ≤ Ω_v.card)
    (hunit : ∀ v ∈ Ω_v, sqNorm v = 1) (hT : 0 < unitaryMinDist Ω_v)
    {α : Fin N → ℝ} (hα₀ : 0 < α ⟨0, by omega⟩) (hmono : StrictMono α)
    (hpow : (N : ℝ)⁻¹ * ∑ n : Fin N, (α n) ^ 2 = 1) :
    minKL σSq (multiLevelConstellation α Ω_v) ≤
      minKL σSq (multiLevelConstellation (optimalAmplitudes hN hσ hT) Ω_v) ∧
      (minKL σSq (multiLevelConstellation α Ω_v) =
        minKL σSq (multiLevelConstellation (optimalAmplitudes hN hσ hT) Ω_v) ↔
        α = optimalAmplitudes hN hσ hT) := by
  have hnonneg : ∀ n : Fin N, 0 ≤ α n := fun n ↦
    (lt_of_lt_of_le hα₀ (hmono.monotone (Nat.zero_le n.1))).le
  have hstep_mono : ∀ n : Fin (N - 1), α ⟨n.1, by omega⟩ ≤ α ⟨n.1 + 1, by omega⟩ := fun n ↦
    hmono.monotone (Nat.le_succ n.1)
  have heq_a := minKL_multiLevelConstellation_eq_multiLevelObj hK hN hσ hΩ hunit hα₀ hmono
  have heq_opt := minKL_multiLevelConstellation_eq_multiLevelObj hK hN hσ hΩ hunit
    (optimalAmplitudes_pos hN hσ hT ⟨0, by omega⟩) (optimalAmplitudes_strictMono hN hσ hT)
  rw [heq_a, heq_opt]
  exact ⟨multiLevelObj_le_optimalAmplitudes hN hσ hT hnonneg hstep_mono hpow,
    eq_optimalAmplitudes_of_multiLevelObj_eq hN hσ hT hnonneg hstep_mono hpow⟩

/-- Single-level (`N = 1`, `l_α = 0`) reduction: under nonnegativity and unit average power,
`α 0 = 1`, the multi-level constellation equals the unitary constellation `Ω_v`, and its minimum
KL distance reduces to `dIntra σSq 1 (unitaryMinDist Ω_v)`. -/
theorem unitary_single_level_eq {K : ℕ} (hK : 1 ≤ K) {σSq : ℝ} (hσ : 0 < σSq)
    {Ω_v : Finset (Fin K → ℂ)} (hΩ : 2 ≤ Ω_v.card) (hunit : ∀ v ∈ Ω_v, sqNorm v = 1)
    {α : Fin 1 → ℝ} (hnonneg : ∀ n : Fin 1, 0 ≤ α n)
    (hpow : (1 : ℝ)⁻¹ * ∑ n : Fin 1, (α n) ^ 2 = 1) :
    α 0 = 1 ∧
      multiLevelConstellation α Ω_v = Ω_v ∧
      minKL σSq (multiLevelConstellation α Ω_v) = dIntra σSq 1 (unitaryMinDist Ω_v) := by
  have hα0 : α 0 = 1 := by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, inv_one,
      one_mul] at hpow
    have h0 := hnonneg 0
    nlinarith
  have hconst : multiLevelConstellation α Ω_v = Ω_v := by
    ext s
    rw [mem_multiLevelConstellation_iff]
    constructor
    · rintro ⟨n, v, hv, rfl⟩
      have hn0 : n = 0 := Fin.ext (by omega)
      rw [hn0, hα0, Complex.ofReal_one, one_smul]
      exact hv
    · intro hs
      exact ⟨0, s, hs, by rw [hα0, Complex.ofReal_one, one_smul]⟩
  have hsub1 : levelSubset 1 Ω_v = Ω_v := by
    ext s
    rw [mem_levelSubset_iff]
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [Complex.ofReal_one, one_smul]
      exact hv
    · intro hs
      exact ⟨s, hs, by rw [Complex.ofReal_one, one_smul]⟩
  have hmin : minKL σSq (multiLevelConstellation α Ω_v) =
      dIntra σSq 1 (unitaryMinDist Ω_v) := by
    calc minKL σSq (multiLevelConstellation α Ω_v)
      _ = minKL σSq (levelSubset 1 Ω_v) := by rw [hconst, hsub1]
      _ = dIntra σSq 1 (unitaryMinDist Ω_v) :=
          min_levelSubset_eq_dIntra hK hσ hΩ hunit zero_lt_one
  exact ⟨hα0, hconst, hmin⟩

end

end Papers.arxiv_2211_09395
