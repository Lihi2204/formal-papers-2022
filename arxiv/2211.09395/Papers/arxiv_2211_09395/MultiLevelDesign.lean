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

public import Papers.arxiv_2211_09395.SystemModel
import Mathlib.Analysis.Real.Sqrt
import Mathlib.InformationTheory.KullbackLeibler.KLFun

/-!
# KL-Based Multi-Level Constellation Design

Formalizes Section III (`section:KL-based_design`) of Son T. Duong, Ha H. Nguyen, and
Ebrahim Bedeer, *Multi-level Design for Multiple-Symbol Non-Coherent Unitary Constellations for
Massive SIMO Systems* (`arXiv:2211.09395v1`).

## Main declarations

- `Papers.arxiv_2211_09395.minKL`: Minimum pairwise KL divergence over distinct pairs in a
  constellation (`eq:main`).
- `Papers.arxiv_2211_09395.polarMagnitude` and
  `Papers.arxiv_2211_09395.polarDirection`: Polar decomposition `s = α v` into Euclidean
  magnitude and unit direction vector.
- `Papers.arxiv_2211_09395.paperMLScore_polar` and
  `Papers.arxiv_2211_09395.exactLogLikelihoodScore_polar`: ML detection metrics expressed in
  polar coordinates (`eqn:ML_detector_splitted`).
- `Papers.arxiv_2211_09395.klD1`, `Papers.arxiv_2211_09395.klD2`, and
  `Papers.arxiv_2211_09395.gaussianKLPerAntenna_polar_eq`: Decomposition `D_KL = D₁ + D₂`
  into directional and energy terms (`eq:KL_divergence_after_transformation`).
- `Papers.arxiv_2211_09395.levelSubset` and
  `Papers.arxiv_2211_09395.multiLevelConstellation`: Multi-level product constellation
  `Ω_s = ⋃ n, α_n Ω_v` (`eqn:multi-level_structure`), disjointness across levels, cardinality
  `2^(l_α + l_v)`, and the `l_s + 1` bit-allocation count (Section III-A).
- `Papers.arxiv_2211_09395.ml_decoupling_paperMLScore`,
  `Papers.arxiv_2211_09395.ml_decoupling_exactLogLikelihoodScore`, and
  `Papers.arxiv_2211_09395.ml_decoupling_condPdf`: Equivalence of sequential `(v_ML, α_ML)`
  detection with joint ML detection over the product constellation (Section III-B,
  `eqn:ML_detector_splitted2`).

## Source correspondence

- `main-Final.tex` (`section:KL-based_design`, lines 157–206):
  - `minKL`: `eq:main` (line 161).
  - `polarMagnitude`, `polarDirection`: eq. (166) (lines 164–168).
  - `paperMLScore_polar`, `exactLogLikelihoodScore_polar`: `eqn:ML_detector_splitted` (line 172).
  - `klD1`, `klD2`, `gaussianKLPerAntenna_polar_eq`: `eq:KL_divergence_after_transformation`
    (lines 177–184).
  - `levelSubset`, `multiLevelConstellation`, `card_multiLevelConstellation_pow_two`:
    `eqn:multi-level_structure` (lines 188–194).
  - `card_bitAllocations`, `card_bitAllocations_filter`: Section III-A (line 197).
  - `ml_decoupling_paperMLScore`, `ml_decoupling_exactLogLikelihoodScore`,
    `ml_decoupling_condPdf`: Section III-B, `eqn:ML_detector_splitted2` (lines 199–205).
-/

namespace Papers.arxiv_2211_09395

public section

/-! ### Minimum KL Distance Criterion (`eq:main`) -/

theorem offDiag_nonempty_of_two_le_card {K : ℕ} {Ω : Finset (Fin K → ℂ)}
    (hΩ : 2 ≤ Ω.card) : Ω.offDiag.Nonempty := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le Nat.one_lt_two hΩ)
  exact ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩⟩

/-- Minimum pairwise KL divergence per antenna between distinct points of a constellation `Ω`
(`eq:main`). Defaults to `0` when `Ω` has fewer than two distinct elements. -/
noncomputable def minKL {K : ℕ} (σSq : ℝ) (Ω : Finset (Fin K → ℂ)) : ℝ :=
  if h : Ω.offDiag.Nonempty then
    (@Finset.image _ _ (Classical.decEq ℝ)
      (fun p ↦ gaussianKLPerAntenna σSq p.1 p.2) Ω.offDiag).min'
      (Finset.image_nonempty.mpr h)
  else 0

theorem minKL_def {K : ℕ} (σSq : ℝ) (Ω : Finset (Fin K → ℂ)) :
    minKL σSq Ω =
      if h : Ω.offDiag.Nonempty then
        (@Finset.image _ _ (Classical.decEq ℝ)
          (fun p ↦ gaussianKLPerAntenna σSq p.1 p.2) Ω.offDiag).min'
          (Finset.image_nonempty.mpr h)
      else 0 := by
  simp only [minKL]

theorem minKL_eq_min' {K : ℕ} (σSq : ℝ) {Ω : Finset (Fin K → ℂ)} (hΩ : 2 ≤ Ω.card) :
    minKL σSq Ω =
      (@Finset.image _ _ (Classical.decEq ℝ)
        (fun p ↦ gaussianKLPerAntenna σSq p.1 p.2) Ω.offDiag).min'
        (Finset.image_nonempty.mpr (offDiag_nonempty_of_two_le_card hΩ)) := by
  rw [minKL_def]
  split_ifs with h
  · rfl
  · exact absurd (offDiag_nonempty_of_two_le_card hΩ) h

theorem minKL_le_gaussianKLPerAntenna {K : ℕ} (σSq : ℝ) {Ω : Finset (Fin K → ℂ)}
    {s₁ s₂ : Fin K → ℂ} (hs₁ : s₁ ∈ Ω) (hs₂ : s₂ ∈ Ω) (hne : s₁ ≠ s₂) :
    minKL σSq Ω ≤ gaussianKLPerAntenna σSq s₁ s₂ := by
  classical
  have hmem : (s₁, s₂) ∈ Ω.offDiag := Finset.mem_offDiag.mpr ⟨hs₁, hs₂, hne⟩
  have hne_off : Ω.offDiag.Nonempty := ⟨(s₁, s₂), hmem⟩
  rw [minKL_def]
  split_ifs
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(s₁, s₂), hmem, rfl⟩)

theorem le_minKL_iff {K : ℕ} (σSq : ℝ) {Ω : Finset (Fin K → ℂ)} (hΩ : 2 ≤ Ω.card) {c : ℝ} :
    c ≤ minKL σSq Ω ↔
      ∀ s₁ ∈ Ω, ∀ s₂ ∈ Ω, s₁ ≠ s₂ → c ≤ gaussianKLPerAntenna σSq s₁ s₂ := by
  classical
  rw [minKL_eq_min' σSq hΩ, Finset.le_min'_iff]
  constructor
  · intro h s₁ hs₁ s₂ hs₂ hne
    exact h (gaussianKLPerAntenna σSq s₁ s₂)
      (Finset.mem_image.mpr ⟨(s₁, s₂), Finset.mem_offDiag.mpr ⟨hs₁, hs₂, hne⟩, rfl⟩)
  · intro h y hy
    rcases Finset.mem_image.mp hy with ⟨⟨s₁, s₂⟩, hp, rfl⟩
    rcases Finset.mem_offDiag.mp hp with ⟨hs₁, hs₂, hne⟩
    exact h s₁ hs₁ s₂ hs₂ hne

theorem exists_eq_minKL {K : ℕ} (σSq : ℝ) {Ω : Finset (Fin K → ℂ)} (hΩ : 2 ≤ Ω.card) :
    ∃ s₁ ∈ Ω, ∃ s₂ ∈ Ω, s₁ ≠ s₂ ∧ minKL σSq Ω = gaussianKLPerAntenna σSq s₁ s₂ := by
  classical
  rw [minKL_eq_min' σSq hΩ]
  have hmem := Finset.min'_mem
    (Ω.offDiag.image (fun p ↦ gaussianKLPerAntenna σSq p.1 p.2))
    (Finset.image_nonempty.mpr (offDiag_nonempty_of_two_le_card hΩ))
  rcases Finset.mem_image.mp hmem with ⟨⟨s₁, s₂⟩, hp, hval⟩
  rcases Finset.mem_offDiag.mp hp with ⟨hs₁, hs₂, hne⟩
  exact ⟨s₁, hs₁, s₂, hs₂, hne, hval.symm⟩

theorem minKL_nonneg {K : ℕ} (hK : 1 ≤ K) {σSq : ℝ} (hσ : 0 < σSq)
    (Ω : Finset (Fin K → ℂ)) :
    0 ≤ minKL σSq Ω := by
  classical
  rw [minKL_def]
  split_ifs with h
  · rw [Finset.le_min'_iff]
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨p, _, rfl⟩
    exact gaussianKLPerAntenna_nonneg hK hσ p.1 p.2
  · exact le_rfl

/-! ### Polar Decomposition (`s = α v`) -/

/-- Euclidean magnitude `α = ‖s‖ = √(sqNorm s)` of a complex transmit sequence `s ∈ ℂ^K`. -/
noncomputable def polarMagnitude {K : ℕ} (s : Fin K → ℂ) : ℝ :=
  Real.sqrt (sqNorm s)

theorem polarMagnitude_def {K : ℕ} (s : Fin K → ℂ) :
    polarMagnitude s = Real.sqrt (sqNorm s) := by
  simp only [polarMagnitude]

@[simp]
theorem polarMagnitude_zero (K : ℕ) :
    polarMagnitude (0 : Fin K → ℂ) = 0 := by
  simp [polarMagnitude_def]

theorem polarMagnitude_nonneg {K : ℕ} (s : Fin K → ℂ) :
    0 ≤ polarMagnitude s := by
  rw [polarMagnitude_def]
  exact Real.sqrt_nonneg _

theorem sq_polarMagnitude {K : ℕ} (s : Fin K → ℂ) :
    polarMagnitude s ^ 2 = sqNorm s := by
  rw [polarMagnitude_def]
  exact Real.sq_sqrt (sqNorm_nonneg s)

theorem polarMagnitude_eq_zero_iff {K : ℕ} (s : Fin K → ℂ) :
    polarMagnitude s = 0 ↔ s = 0 := by
  rw [polarMagnitude_def, Real.sqrt_eq_zero (sqNorm_nonneg s), sqNorm_eq_zero_iff]

theorem polarMagnitude_real_smul {K : ℕ} (a : ℝ) (s : Fin K → ℂ) :
    polarMagnitude ((a : ℂ) • s) = |a| * polarMagnitude s := by
  rw [polarMagnitude_def, sqNorm_real_smul, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs,
    ← polarMagnitude_def]

/-- Unit direction vector `v = s / ‖s‖` of a complex transmit sequence `s ∈ ℂ^K`, defaulting to
`0` when `s = 0`. -/
noncomputable def polarDirection {K : ℕ} (s : Fin K → ℂ) : Fin K → ℂ :=
  if sqNorm s = 0 then 0 else ((polarMagnitude s)⁻¹ : ℂ) • s

theorem polarDirection_def {K : ℕ} (s : Fin K → ℂ) :
    polarDirection s = if sqNorm s = 0 then 0 else ((polarMagnitude s)⁻¹ : ℂ) • s := by
  simp only [polarDirection]

@[simp]
theorem polarDirection_zero (K : ℕ) :
    polarDirection (0 : Fin K → ℂ) = 0 := by
  simp [polarDirection_def]

theorem sqNorm_polarDirection_of_ne_zero {K : ℕ} {s : Fin K → ℂ} (hs : s ≠ 0) :
    sqNorm (polarDirection s) = 1 := by
  have hsq : sqNorm s ≠ 0 := (not_iff_not.mpr (sqNorm_eq_zero_iff s)).mpr hs
  rw [polarDirection_def, ite_eq_right_iff.mpr fun h ↦ absurd h hsq,
    ← Complex.ofReal_inv, sqNorm_real_smul, inv_pow, sq_polarMagnitude]
  exact inv_mul_cancel₀ hsq

theorem polarMagnitude_smul_polarDirection {K : ℕ} (s : Fin K → ℂ) :
    (polarMagnitude s : ℂ) • polarDirection s = s := by
  rw [polarDirection_def]
  split_ifs with hsq
  · rw [smul_zero, (sqNorm_eq_zero_iff s).mp hsq]
  · have hm : (polarMagnitude s : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr <| (not_iff_not.mpr (polarMagnitude_eq_zero_iff s)).mpr <|
        (not_iff_not.mpr (sqNorm_eq_zero_iff s)).mp hsq
    rw [smul_smul, mul_inv_cancel₀ hm, one_smul]

theorem polar_unique {K : ℕ} {α : ℝ} {v s : Fin K → ℂ} (hα : 0 ≤ α)
    (hv : sqNorm v = 1) (hs : (α : ℂ) • v = s) :
    α = polarMagnitude s ∧ (0 < α → v = polarDirection s) := by
  have hmag : α = polarMagnitude s := by
    rw [← hs, polarMagnitude_real_smul, polarMagnitude_def, hv, Real.sqrt_one, mul_one,
      abs_of_nonneg hα]
  refine ⟨hmag, fun hα_pos ↦ ?_⟩
  have hsq_s : sqNorm s = α ^ 2 := by
    rw [← hs, sqNorm_real_smul, hv, mul_one]
  have hsq_ne : sqNorm s ≠ 0 := by
    rw [hsq_s]
    exact pow_ne_zero 2 hα_pos.ne'
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
  rw [polarDirection_def, ite_eq_right_iff.mpr fun h ↦ absurd h hsq_ne, ← hmag, ← hs,
    smul_smul, inv_mul_cancel₀ hαc, one_smul]

theorem polarDirection_real_smul {K : ℕ} {a : ℝ} (ha : 0 < a) (s : Fin K → ℂ) :
    polarDirection ((a : ℂ) • s) = polarDirection s := by
  by_cases hs : s = 0
  · subst hs
    simp [smul_zero]
  · have hsq_s : sqNorm s ≠ 0 := (not_iff_not.mpr (sqNorm_eq_zero_iff s)).mpr hs
    have hsq_as : sqNorm ((a : ℂ) • s) ≠ 0 := by
      rw [sqNorm_real_smul]
      exact mul_ne_zero (pow_ne_zero 2 ha.ne') hsq_s
    have hac : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    rw [polarDirection_def, ite_eq_right_iff.mpr fun h ↦ absurd h hsq_as,
      polarDirection_def, ite_eq_right_iff.mpr fun h ↦ absurd h hsq_s,
      polarMagnitude_real_smul, abs_of_pos ha, Complex.ofReal_mul, mul_inv, smul_smul,
      mul_right_comm, inv_mul_cancel₀ hac, one_mul]

/-! ### Polar ML Score Formulas (`eqn:ML_detector_splitted`) -/

theorem signalQuadForm_real_smul {M K : ℕ} (Y : Matrix (Fin M) (Fin K) ℂ)
    (a : ℝ) (s : Fin K → ℂ) :
    signalQuadForm Y ((a : ℂ) • s) = a ^ 2 * signalQuadForm Y s := by
  rw [signalQuadForm_smul, Complex.normSq_ofReal, sq]

/-- Polar-coordinate expression for `paperMLScore` (`eqn:ML_detector_splitted`). -/
theorem paperMLScore_polar {M K : ℕ} (σSq : ℝ) (Y : Matrix (Fin M) (Fin K) ℂ)
    (α : ℝ) {v : Fin K → ℂ} (hv : sqNorm v = 1) :
    paperMLScore σSq Y ((α : ℂ) • v) =
      α ^ 2 * signalQuadForm Y v / (σSq * (σSq + α ^ 2)) - (M : ℝ) * (σSq + α ^ 2) := by
  rw [paperMLScore_def, signalQuadForm_real_smul, sqNorm_real_smul, hv, mul_one]

/-- Polar-coordinate expression for `exactLogLikelihoodScore`. -/
theorem exactLogLikelihoodScore_polar {M K : ℕ} (σSq : ℝ) (Y : Matrix (Fin M) (Fin K) ℂ)
    (α : ℝ) {v : Fin K → ℂ} (hv : sqNorm v = 1) :
    exactLogLikelihoodScore σSq Y ((α : ℂ) • v) =
      α ^ 2 * signalQuadForm Y v / (σSq * (σSq + α ^ 2)) -
        (M : ℝ) * Real.log (σSq + α ^ 2) := by
  rw [exactLogLikelihoodScore_def, signalQuadForm_real_smul, sqNorm_real_smul, hv, mul_one]

/-! ### KL Divergence Decomposition `D_KL = D₁ + D₂` (`eq:KL_divergence_after_transformation`) -/

/-- Directional component `D₁(α_k, v_k, α_i, v_i)` of the KL divergence between polar points
(`eq:KL_divergence_after_transformation`). -/
noncomputable def klD1 {K : ℕ} (σSq α_k α_i : ℝ) (v_k v_i : Fin K → ℂ) : ℝ :=
  α_k ^ 2 * α_i ^ 2 * (1 - Complex.normSq (hermitianInner v_k v_i)) / (σSq * (σSq + α_k ^ 2))

theorem klD1_def {K : ℕ} (σSq α_k α_i : ℝ) (v_k v_i : Fin K → ℂ) :
    klD1 σSq α_k α_i v_k v_i =
      α_k ^ 2 * α_i ^ 2 * (1 - Complex.normSq (hermitianInner v_k v_i)) /
        (σSq * (σSq + α_k ^ 2)) := by
  simp only [klD1]

/-- Energy-level component `D₂(α_k, α_i)` of the KL divergence between polar points
(`eq:KL_divergence_after_transformation`). -/
noncomputable def klD2 (σSq α_k α_i : ℝ) : ℝ :=
  (σSq + α_i ^ 2) / (σSq + α_k ^ 2) - Real.log ((σSq + α_i ^ 2) / (σSq + α_k ^ 2)) - 1

theorem klD2_def (σSq α_k α_i : ℝ) :
    klD2 σSq α_k α_i =
      (σSq + α_i ^ 2) / (σSq + α_k ^ 2) - Real.log ((σSq + α_i ^ 2) / (σSq + α_k ^ 2)) - 1 := by
  simp only [klD2]

/-- Polar decomposition of `gaussianKLPerAntenna` into directional (`klD1`) and energy-level
(`klD2`) components (`eq:KL_divergence_after_transformation`). -/
theorem gaussianKLPerAntenna_polar_eq {K : ℕ} (hK : 1 ≤ K) {σSq : ℝ} (hσ : 0 < σSq)
    (α_k α_i : ℝ) {v_k v_i : Fin K → ℂ} (hvk : sqNorm v_k = 1) (hvi : sqNorm v_i = 1) :
    gaussianKLPerAntenna σSq ((α_i : ℂ) • v_i) ((α_k : ℂ) • v_k) =
      klD1 σSq α_k α_i v_k v_i + klD2 σSq α_k α_i := by
  rw [gaussianKLPerAntenna_eq_closedForm hK hσ, klD1_def, klD2_def,
    sqNorm_real_smul, sqNorm_real_smul, hvk, hvi, mul_one, mul_one,
    hermitianInner_smul_left, hermitianInner_smul_right, Complex.star_def, Complex.conj_ofReal,
    Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_ofReal,
    ← sq, ← sq]
  ring

theorem klD1_nonneg {K : ℕ} {σSq : ℝ} (hσ : 0 < σSq) (α_k α_i : ℝ)
    {v_k v_i : Fin K → ℂ} (hvk : sqNorm v_k ≤ 1) (hvi : sqNorm v_i ≤ 1) :
    0 ≤ klD1 σSq α_k α_i v_k v_i := by
  rw [klD1_def]
  have hcs : Complex.normSq (hermitianInner v_k v_i) ≤ 1 := by
    calc Complex.normSq (hermitianInner v_k v_i)
      _ ≤ sqNorm v_k * sqNorm v_i := normSq_hermitianInner_le v_k v_i
      _ ≤ 1 * 1 := mul_le_mul hvk hvi (sqNorm_nonneg v_i) zero_le_one
      _ = 1 := one_mul 1
  have hnum : 0 ≤ α_k ^ 2 * α_i ^ 2 * (1 - Complex.normSq (hermitianInner v_k v_i)) :=
    mul_nonneg (mul_nonneg (sq_nonneg α_k) (sq_nonneg α_i)) (sub_nonneg.mpr hcs)
  have hden : 0 ≤ σSq * (σSq + α_k ^ 2) :=
    mul_nonneg hσ.le (add_nonneg hσ.le (sq_nonneg α_k))
  exact div_nonneg hnum hden

theorem klD2_nonneg {σSq : ℝ} (hσ : 0 < σSq) (α_k α_i : ℝ) :
    0 ≤ klD2 σSq α_k α_i := by
  rw [klD2_def]
  set r := (σSq + α_i ^ 2) / (σSq + α_k ^ 2)
  have hr_pos : 0 < r :=
    div_pos (add_pos_of_pos_of_nonneg hσ (sq_nonneg α_i))
      (add_pos_of_pos_of_nonneg hσ (sq_nonneg α_k))
  have hkl : 0 ≤ r * InformationTheory.klFun r⁻¹ :=
    mul_nonneg hr_pos.le (InformationTheory.klFun_nonneg (inv_nonneg.mpr hr_pos.le))
  have hkl_eq : r * InformationTheory.klFun r⁻¹ = r - Real.log r - 1 := by
    rw [InformationTheory.klFun_apply, Real.log_inv]
    field_simp [hr_pos.ne']
    ring
  linarith

theorem klD1_eq_zero_of_same_dir {K : ℕ} (σSq α_k α_i : ℝ)
    {v_k v_i : Fin K → ℂ} (hdir : v_i = v_k) (hvk : sqNorm v_k = 1) :
    klD1 σSq α_k α_i v_k v_i = 0 := by
  subst hdir
  rw [klD1_def, hermitianInner_self, hvk, Complex.ofReal_one, Complex.normSq_one, sub_self,
    mul_zero, zero_div]

theorem gaussianKLPerAntenna_polar_of_same_dir {K : ℕ} (hK : 1 ≤ K) {σSq : ℝ} (hσ : 0 < σSq)
    (α_k α_i : ℝ) {v_k v_i : Fin K → ℂ} (hdir : v_i = v_k) (hvk : sqNorm v_k = 1) :
    gaussianKLPerAntenna σSq ((α_i : ℂ) • v_i) ((α_k : ℂ) • v_k) = klD2 σSq α_k α_i := by
  have hvi : sqNorm v_i = 1 := hdir ▸ hvk
  rw [gaussianKLPerAntenna_polar_eq hK hσ α_k α_i hvk hvi,
    klD1_eq_zero_of_same_dir σSq α_k α_i hdir hvk, zero_add]

theorem klD2_eq_zero_of_sq_eq {σSq : ℝ} (hσ : 0 < σSq) {α_k α_i : ℝ}
    (hsq : α_i ^ 2 = α_k ^ 2) :
    klD2 σSq α_k α_i = 0 := by
  have hden : σSq + α_k ^ 2 ≠ 0 := (add_pos_of_pos_of_nonneg hσ (sq_nonneg α_k)).ne'
  rw [klD2_def, hsq, div_self hden, Real.log_one]
  ring

theorem gaussianKLPerAntenna_polar_of_sq_eq {K : ℕ} (hK : 1 ≤ K) {σSq : ℝ} (hσ : 0 < σSq)
    {α_k α_i : ℝ} (hsq : α_i ^ 2 = α_k ^ 2) {v_k v_i : Fin K → ℂ}
    (hvk : sqNorm v_k = 1) (hvi : sqNorm v_i = 1) :
    gaussianKLPerAntenna σSq ((α_i : ℂ) • v_i) ((α_k : ℂ) • v_k) =
      klD1 σSq α_k α_i v_k v_i := by
  rw [gaussianKLPerAntenna_polar_eq hK hσ α_k α_i hvk hvi,
    klD2_eq_zero_of_sq_eq hσ hsq, add_zero]

/-! ### Multi-Level Product Constellation Structure (`eqn:multi-level_structure`) -/

/-- Energy-level subset `W_n = α_n · Ω_v = { α_n v | v ∈ Ω_v }` (`eqn:multi-level_structure`). -/
noncomputable def levelSubset {K : ℕ} (α_n : ℝ) (Ω_v : Finset (Fin K → ℂ)) :
    Finset (Fin K → ℂ) :=
  @Finset.image _ _ (Classical.decEq (Fin K → ℂ)) (fun v ↦ (α_n : ℂ) • v) Ω_v

theorem levelSubset_def {K : ℕ} (α_n : ℝ) (Ω_v : Finset (Fin K → ℂ)) :
    levelSubset α_n Ω_v =
      @Finset.image _ _ (Classical.decEq (Fin K → ℂ)) (fun v ↦ (α_n : ℂ) • v) Ω_v := by
  simp only [levelSubset]

@[simp]
theorem mem_levelSubset_iff {K : ℕ} (α_n : ℝ) (Ω_v : Finset (Fin K → ℂ)) (s : Fin K → ℂ) :
    s ∈ levelSubset α_n Ω_v ↔ ∃ v ∈ Ω_v, (α_n : ℂ) • v = s := by
  let _ := Classical.decEq (Fin K → ℂ)
  rw [levelSubset_def, Finset.mem_image]

theorem card_levelSubset_of_ne_zero {K : ℕ} {α_n : ℝ} (hα : α_n ≠ 0)
    (Ω_v : Finset (Fin K → ℂ)) :
    (levelSubset α_n Ω_v).card = Ω_v.card := by
  let _ := Classical.decEq (Fin K → ℂ)
  rw [levelSubset_def]
  exact Finset.card_image_of_injective Ω_v
    (smul_right_injective (Fin K → ℂ) (Complex.ofReal_ne_zero.mpr hα))

/-- Multi-level product constellation `Ω_s = ⋃ n, W_n` built from magnitude levels `α : Fin N → ℝ`
and unitary direction set `Ω_v` (`eqn:multi-level_structure`). -/
noncomputable def multiLevelConstellation {K N : ℕ} (α : Fin N → ℝ)
    (Ω_v : Finset (Fin K → ℂ)) : Finset (Fin K → ℂ) :=
  @Finset.biUnion _ _ (Classical.decEq (Fin K → ℂ)) Finset.univ
    (fun n ↦ levelSubset (α n) Ω_v)

theorem multiLevelConstellation_def {K N : ℕ} (α : Fin N → ℝ)
    (Ω_v : Finset (Fin K → ℂ)) :
    multiLevelConstellation α Ω_v =
      @Finset.biUnion _ _ (Classical.decEq (Fin K → ℂ)) Finset.univ
        (fun n ↦ levelSubset (α n) Ω_v) := by
  simp only [multiLevelConstellation]

@[simp]
theorem mem_multiLevelConstellation_iff {K N : ℕ} (α : Fin N → ℝ)
    (Ω_v : Finset (Fin K → ℂ)) (s : Fin K → ℂ) :
    s ∈ multiLevelConstellation α Ω_v ↔ ∃ n : Fin N, ∃ v ∈ Ω_v, (α n : ℂ) • v = s := by
  let _ := Classical.decEq (Fin K → ℂ)
  rw [multiLevelConstellation_def, Finset.mem_biUnion]
  simp only [Finset.mem_univ, true_and, mem_levelSubset_iff]

theorem pairwiseDisjoint_levelSubset {K N : ℕ} {α : Fin N → ℝ}
    {Ω_v : Finset (Fin K → ℂ)} (hunit : ∀ v ∈ Ω_v, sqNorm v = 1)
    (hnonneg : ∀ n, 0 ≤ α n) (hinj : Function.Injective α) :
    (Set.univ : Set (Fin N)).PairwiseDisjoint (fun n ↦ levelSubset (α n) Ω_v) := by
  intro i _ j _ hij
  change Disjoint (levelSubset (α i) Ω_v) (levelSubset (α j) Ω_v)
  rw [Finset.disjoint_left]
  intro s hsi hsj
  rcases (mem_levelSubset_iff (α i) Ω_v s).mp hsi with ⟨v₁, hv₁, rfl⟩
  rcases (mem_levelSubset_iff (α j) Ω_v ((α i : ℂ) • v₁)).mp hsj with ⟨v₂, hv₂, hEq⟩
  have hsq : α i ^ 2 = α j ^ 2 := by
    calc α i ^ 2
      _ = α i ^ 2 * sqNorm v₁ := by rw [hunit v₁ hv₁, mul_one]
      _ = sqNorm ((α i : ℂ) • v₁) := (sqNorm_real_smul (α i) v₁).symm
      _ = sqNorm ((α j : ℂ) • v₂) := by rw [hEq]
      _ = α j ^ 2 * sqNorm v₂ := sqNorm_real_smul (α j) v₂
      _ = α j ^ 2 := by rw [hunit v₂ hv₂, mul_one]
  have hα : α i = α j := by
    nlinarith [hnonneg i, hnonneg j]
  exact hij (hinj hα)

theorem card_multiLevelConstellation {K N : ℕ} {α : Fin N → ℝ}
    {Ω_v : Finset (Fin K → ℂ)} (hunit : ∀ v ∈ Ω_v, sqNorm v = 1)
    (hpos : ∀ n, 0 < α n) (hinj : Function.Injective α) :
    (multiLevelConstellation α Ω_v).card = N * Ω_v.card := by
  let _ := Classical.decEq (Fin K → ℂ)
  have hpd : ((Finset.univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint
      (fun n ↦ levelSubset (α n) Ω_v) := by
    simpa [Finset.coe_univ] using
      pairwiseDisjoint_levelSubset hunit (fun n ↦ (hpos n).le) hinj
  rw [multiLevelConstellation_def, Finset.card_biUnion hpd]
  have hcard : ∀ n : Fin N, (levelSubset (α n) Ω_v).card = Ω_v.card :=
    fun n ↦ card_levelSubset_of_ne_zero (hpos n).ne' Ω_v
  simp_rw [hcard]
  rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]

theorem card_multiLevelConstellation_pow_two {K N l_α l_v : ℕ} {α : Fin N → ℝ}
    {Ω_v : Finset (Fin K → ℂ)} (hN : N = 2 ^ l_α) (hΩ : Ω_v.card = 2 ^ l_v)
    (hunit : ∀ v ∈ Ω_v, sqNorm v = 1) (hpos : ∀ n, 0 < α n) (hinj : Function.Injective α) :
    (multiLevelConstellation α Ω_v).card = 2 ^ (l_α + l_v) := by
  rw [card_multiLevelConstellation hunit hpos hinj, hN, hΩ, pow_add]

/-! ### Bit-Allocation Choice Count (Section III-A) -/

theorem card_bitAllocations (l_s : ℕ) :
    ((Finset.range (l_s + 1)).image (fun l_α ↦ (l_α, l_s - l_α))).card = l_s + 1 := by
  rw [Finset.card_image_of_injective]
  · exact Finset.card_range (l_s + 1)
  · intro a b hab
    exact (Prod.ext_iff.mp hab).1

theorem card_bitAllocations_filter (l_s : ℕ) :
    ((Finset.range (l_s + 1) ×ˢ Finset.range (l_s + 1)).filter
      (fun p : ℕ × ℕ ↦ p.1 + p.2 = l_s)).card = l_s + 1 := by
  have heq : (Finset.range (l_s + 1) ×ˢ Finset.range (l_s + 1)).filter
      (fun p : ℕ × ℕ ↦ p.1 + p.2 = l_s) =
        (Finset.range (l_s + 1)).image (fun l_α ↦ (l_α, l_s - l_α)) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨⟨ha, _⟩, hab⟩
      exact ⟨a, ha, Prod.ext rfl (by omega)⟩
    · rintro ⟨l_α, hl, hEq⟩
      rcases Prod.ext_iff.mp hEq with ⟨rfl, rfl⟩
      refine ⟨⟨hl, ?_⟩, by omega⟩
      omega
  rw [heq, card_bitAllocations]

theorem card_levelCounts (l_s : ℕ) :
    ((Finset.range (l_s + 1)).image (fun l_α ↦ (2 : ℕ) ^ l_α)).card = l_s + 1 := by
  rw [Finset.card_image_of_injective _ (Nat.pow_right_injective (by decide : 1 < 2)),
    Finset.card_range]

theorem mem_levelCounts_of_bitAllocation {l_s : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ (Finset.range (l_s + 1) ×ˢ Finset.range (l_s + 1)).filter
      (fun p : ℕ × ℕ ↦ p.1 + p.2 = l_s)) :
    2 ^ p.1 ∈ (Finset.range (l_s + 1)).image (fun l_α ↦ (2 : ℕ) ^ l_α) ∧
      2 ^ p.1 * 2 ^ p.2 = 2 ^ l_s := by
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image] at hp ⊢
  exact ⟨⟨p.1, hp.1.1, rfl⟩, by rw [← pow_add, hp.2]⟩

/-! ### Low-Complexity ML Detection Decoupling (Section III-B, `eqn:ML_detector_splitted2`) -/

theorem paperMLScore_mono_signalQuadForm {M K : ℕ} {σSq : ℝ} (hσ : 0 < σSq)
    (Y : Matrix (Fin M) (Fin K) ℂ) (a : ℝ) {v₁ v₂ : Fin K → ℂ}
    (hv₁ : sqNorm v₁ = 1) (hv₂ : sqNorm v₂ = 1)
    (hle : signalQuadForm Y v₁ ≤ signalQuadForm Y v₂) :
    paperMLScore σSq Y ((a : ℂ) • v₁) ≤ paperMLScore σSq Y ((a : ℂ) • v₂) := by
  rw [paperMLScore_polar σSq Y a hv₁, paperMLScore_polar σSq Y a hv₂]
  have hden : 0 ≤ σSq * (σSq + a ^ 2) :=
    mul_nonneg hσ.le (add_nonneg hσ.le (sq_nonneg a))
  exact sub_le_sub_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (sq_nonneg a)) hden) _

theorem exactLogLikelihoodScore_mono_signalQuadForm {M K : ℕ} {σSq : ℝ} (hσ : 0 < σSq)
    (Y : Matrix (Fin M) (Fin K) ℂ) (a : ℝ) {v₁ v₂ : Fin K → ℂ}
    (hv₁ : sqNorm v₁ = 1) (hv₂ : sqNorm v₂ = 1)
    (hle : signalQuadForm Y v₁ ≤ signalQuadForm Y v₂) :
    exactLogLikelihoodScore σSq Y ((a : ℂ) • v₁) ≤
      exactLogLikelihoodScore σSq Y ((a : ℂ) • v₂) := by
  rw [exactLogLikelihoodScore_polar σSq Y a hv₁, exactLogLikelihoodScore_polar σSq Y a hv₂]
  have hden : 0 ≤ σSq * (σSq + a ^ 2) :=
    mul_nonneg hσ.le (add_nonneg hσ.le (sq_nonneg a))
  exact sub_le_sub_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (sq_nonneg a)) hden) _

/-- Sequential ML decoupling for `paperMLScore` (`eqn:ML_detector_splitted2`): first choosing
`v_ML ∈ Ω_v` maximizing `signalQuadForm Y v` and then `n_ML : Fin N` maximizing
`paperMLScore σSq Y ((α n : ℂ) • v_ML)` yields a global maximizer over the full product
constellation `multiLevelConstellation α Ω_v`. -/
theorem ml_decoupling_paperMLScore {M K N : ℕ} {σSq : ℝ} (hσ : 0 < σSq)
    (Y : Matrix (Fin M) (Fin K) ℂ) (α : Fin N → ℝ) {Ω_v : Finset (Fin K → ℂ)}
    (hunit : ∀ v ∈ Ω_v, sqNorm v = 1)
    {v_ML : Fin K → ℂ} (hv_mem : v_ML ∈ Ω_v)
    (hv_max : ∀ v ∈ Ω_v, signalQuadForm Y v ≤ signalQuadForm Y v_ML)
    {n_ML : Fin N}
    (hn_max : ∀ n : Fin N,
      paperMLScore σSq Y ((α n : ℂ) • v_ML) ≤ paperMLScore σSq Y ((α n_ML : ℂ) • v_ML)) :
    ∀ s ∈ multiLevelConstellation α Ω_v,
      paperMLScore σSq Y s ≤ paperMLScore σSq Y ((α n_ML : ℂ) • v_ML) := by
  intro s hs
  rcases (mem_multiLevelConstellation_iff α Ω_v s).mp hs with ⟨n, v, hv, rfl⟩
  exact (paperMLScore_mono_signalQuadForm hσ Y (α n) (hunit v hv) (hunit v_ML hv_mem)
    (hv_max v hv)).trans (hn_max n)

/-- Sequential ML decoupling for `exactLogLikelihoodScore`. -/
theorem ml_decoupling_exactLogLikelihoodScore {M K N : ℕ} {σSq : ℝ} (hσ : 0 < σSq)
    (Y : Matrix (Fin M) (Fin K) ℂ) (α : Fin N → ℝ) {Ω_v : Finset (Fin K → ℂ)}
    (hunit : ∀ v ∈ Ω_v, sqNorm v = 1)
    {v_ML : Fin K → ℂ} (hv_mem : v_ML ∈ Ω_v)
    (hv_max : ∀ v ∈ Ω_v, signalQuadForm Y v ≤ signalQuadForm Y v_ML)
    {n_ML : Fin N}
    (hn_max : ∀ n : Fin N,
      exactLogLikelihoodScore σSq Y ((α n : ℂ) • v_ML) ≤
        exactLogLikelihoodScore σSq Y ((α n_ML : ℂ) • v_ML)) :
    ∀ s ∈ multiLevelConstellation α Ω_v,
      exactLogLikelihoodScore σSq Y s ≤ exactLogLikelihoodScore σSq Y ((α n_ML : ℂ) • v_ML) := by
  intro s hs
  rcases (mem_multiLevelConstellation_iff α Ω_v s).mp hs with ⟨n, v, hv, rfl⟩
  exact (exactLogLikelihoodScore_mono_signalQuadForm hσ Y (α n) (hunit v hv) (hunit v_ML hv_mem)
    (hv_max v hv)).trans (hn_max n)

/-- Sequential ML decoupling for the conditional density `condPdf`: the decoupled two-stage search
globally maximizes `condPdf M K σSq s Y` over `multiLevelConstellation α Ω_v`. -/
theorem ml_decoupling_condPdf {M K N : ℕ} (hK : 1 ≤ K) {σSq : ℝ} (hσ : 0 < σSq)
    (Y : Matrix (Fin M) (Fin K) ℂ) (α : Fin N → ℝ) {Ω_v : Finset (Fin K → ℂ)}
    (hunit : ∀ v ∈ Ω_v, sqNorm v = 1)
    {v_ML : Fin K → ℂ} (hv_mem : v_ML ∈ Ω_v)
    (hv_max : ∀ v ∈ Ω_v, signalQuadForm Y v ≤ signalQuadForm Y v_ML)
    {n_ML : Fin N}
    (hn_max : ∀ n : Fin N,
      exactLogLikelihoodScore σSq Y ((α n : ℂ) • v_ML) ≤
        exactLogLikelihoodScore σSq Y ((α n_ML : ℂ) • v_ML)) :
    ∀ s ∈ multiLevelConstellation α Ω_v,
      condPdf M K σSq s Y ≤ condPdf M K σSq ((α n_ML : ℂ) • v_ML) Y := by
  intro s hs
  rw [condPdf_le_iff_exactLogLikelihoodScore_le hK hσ]
  exact ml_decoupling_exactLogLikelihoodScore hσ Y α hunit hv_mem hv_max hn_max s hs

theorem exists_ml_decoupling_condPdf {M K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N)
    {σSq : ℝ} (hσ : 0 < σSq) (Y : Matrix (Fin M) (Fin K) ℂ) (α : Fin N → ℝ)
    {Ω_v : Finset (Fin K → ℂ)} (hΩ : Ω_v.Nonempty) (hunit : ∀ v ∈ Ω_v, sqNorm v = 1) :
    ∃ v_ML ∈ Ω_v, ∃ n_ML : Fin N,
      (α n_ML : ℂ) • v_ML ∈ multiLevelConstellation α Ω_v ∧
        (∀ v ∈ Ω_v, signalQuadForm Y v ≤ signalQuadForm Y v_ML) ∧
        (∀ s ∈ multiLevelConstellation α Ω_v,
          condPdf M K σSq s Y ≤ condPdf M K σSq ((α n_ML : ℂ) • v_ML) Y) := by
  obtain ⟨v_ML, hv_mem, hv_max⟩ := Finset.exists_max_image Ω_v (signalQuadForm Y) hΩ
  have huniv : (Finset.univ : Finset (Fin N)).Nonempty :=
    ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  obtain ⟨n_ML, _, hn_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin N))
    (fun n ↦ exactLogLikelihoodScore σSq Y ((α n : ℂ) • v_ML)) huniv
  refine ⟨v_ML, hv_mem, n_ML,
    (mem_multiLevelConstellation_iff α Ω_v _).mpr ⟨n_ML, v_ML, hv_mem, rfl⟩,
    hv_max, ?_⟩
  exact ml_decoupling_condPdf hK hσ Y α hunit hv_mem hv_max (fun n ↦ hn_max n (Finset.mem_univ n))

end

end Papers.arxiv_2211_09395
