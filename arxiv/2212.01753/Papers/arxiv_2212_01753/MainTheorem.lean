module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Bhasin, Sayar Karmakar, Moumanti
   Podder, Souvik Roy, "Ergodicity of a generalized probabilistic cellular automaton with
   parity-based neighbourhoods", arXiv:2212.01753, https://arxiv.org/abs/2212.01753. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01753.Basic
public import Papers.arxiv_2212_01753.EnvelopeReduction
public import Papers.arxiv_2212_01753.GameErgodicity
public import Papers.arxiv_2212_01753.PolynomialRegions
public import Papers.arxiv_2212_01753.WeightPositiveQ
public import Papers.arxiv_2212_01753.WeightZeroQ

/-!
# Main Ergodicity and Zero-Draw Theorems for `E_{p,q}` and `Ê_{p,q}`

Assembly of the paper's main theorems, equivalence between ergodicity of `E_{p,q}` and absence of
`?`-charging stationary distributions of `Ê_{p,q}`, zero probability of draw in the percolation
game on `ℤ²`, the `p = 0` specialization, and concrete intended-domain witnesses across every
parameter sub-regime.

## Main declarations

- `Papers.arxiv_2212_01753.InMainRegion`: union of the two parameter regimes `(q = 0 ∧ p₀ < p)`
  and `(0 ≤ p ∧ part2Bound p < q)`.
- `Papers.arxiv_2212_01753.qmarkOccurrenceSet`: event `{η : ℤ → EnvSymbol | ∃ x, η x = ?}` that
  at least one lattice site carries `?`.
- `Papers.arxiv_2212_01753.isErgodic_gpcaKernel_iff_no_stationary_qmark`: across `𝒮`, `E_{p,q}`
  is ergodic if and only if `Ê_{p,q}` admits no stationary distribution assigning positive
  probability to `qmarkOccurrenceSet`.
- `Papers.arxiv_2212_01753.thm_main_theorem`,
  `Papers.arxiv_2212_01753.thm_main_theorem_qmark_zero`,
  `Papers.arxiv_2212_01753.thm_main_theorem_part1`,
  `Papers.arxiv_2212_01753.thm_main_theorem_part2`: absence of stationary distributions of
  `Ê_{p,q}` assigning positive probability to `?` across both parameter regimes.
- `Papers.arxiv_2212_01753.thm_main_theorem_ergodic_gpca`,
  `Papers.arxiv_2212_01753.thm_main_theorem_ergodic_gpca_part1`,
  `Papers.arxiv_2212_01753.thm_main_theorem_ergodic_gpca_part2`,
  `Papers.arxiv_2212_01753.thm_main_theorem_ergodic_env`: ergodicity of `E_{p,q}` and `Ê_{p,q}`
  across both parameter regimes.
- `Papers.arxiv_2212_01753.thm_main_theorem_game_draw_zero`: zero draw probability in the
  percolation game from any initial vertex `(x, y) ∈ ℤ²`.
- `Papers.arxiv_2212_01753.remark_zero_p_no_stationary_qmark`,
  `Papers.arxiv_2212_01753.remark_zero_p_ergodic_gpca`,
  `Papers.arxiv_2212_01753.remark_zero_p_game_draw_zero`: specialization to `p = 0` and
  `(2 - √2) / 2 < q ≤ 1`.

## Source correspondence

- `mainTCS.tex` (`arXiv:2212.01753`, Abstract, Section 1.1,
  Section 2.4, Section 4):
  -  (`mainTCS.tex:103–109`):
    `thm_main_theorem_ergodic_gpca`, `thm_main_theorem_ergodic_gpca_part1`,
    `thm_main_theorem_ergodic_gpca_part2`.
  -  (`mainTCS.tex:299–309`): `thm_main_theorem`,
    `thm_main_theorem_qmark_zero`, `thm_main_theorem_part1`, `thm_main_theorem_part2`.
  - Equivalence discussion (`mainTCS.tex:296`) and Abstract zero-draw corollary (`mainTCS.tex:75`):
    `isErgodic_gpcaKernel_iff_no_stationary_qmark`, `thm_main_theorem_game_draw_zero`.
  - Remark on `p = 0` (`mainTCS.tex:311–321`): `remark_zero_p_no_stationary_qmark`,
    `remark_zero_p_ergodic_gpca`, `remark_zero_p_game_draw_zero`.

## Formalization Notes

None at the main-theorem statement level; see `README.md#formalization-notes` for intermediate
calculation notes in Sections 3 and 4.1.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2212_01753

/-! ### Parameter Region and Occurrence of `?` -/

section RegionAndQmarkEvent

/-- Parameter region covered by the main ergodicity theorems: either `(1)` `q = 0` and `p₀ < p`,
or `(2)` `0 ≤ p` and `part2Bound p < q`. -/
def InMainRegion (p q : ℝ) : Prop :=
  (q = 0 ∧ p0 < p) ∨ (0 ≤ p ∧ part2Bound p < q)

theorem inMainRegion_def (p q : ℝ) :
    InMainRegion p q = ((q = 0 ∧ p0 < p) ∨ (0 ≤ p ∧ part2Bound p < q)) := by rfl

@[simp]
theorem inMainRegion_iff {p q : ℝ} :
    InMainRegion p q ↔ (q = 0 ∧ p0 < p) ∨ (0 ≤ p ∧ part2Bound p < q) := by rfl

/-- Membership in the parameter space `𝒮` for regime `(1)`: `q = 0` and `p₀ < p ≤ 1`. -/
theorem inParamSpace_of_part1 {p : ℝ} (hp0 : p0 < p) (hp1 : p ≤ 1) : InParamSpace p 0 := by
  have hp_pos : 0 < p := lt_trans p0_pos hp0
  rw [inParamSpace_iff]
  exact ⟨hp_pos.le, hp1, le_rfl, zero_le_one, by linarith, by linarith⟩

/-- Membership in the parameter space `𝒮` for regime `(2)`: `0 ≤ p`, `part2Bound p < q`, and
`p + q ≤ 1`. -/
theorem inParamSpace_of_part2 {p q : ℝ} (hp : 0 ≤ p) (hpq : p + q ≤ 1) (hq : part2Bound p < q) :
    InParamSpace p q := by
  have hq_pos : 0 < q := pos_of_part2Bound_lt hq
  rw [inParamSpace_iff]
  exact ⟨hp, by linarith, hq_pos.le, by linarith, by linarith, hpq⟩

/-- Event in `{0, ?, 1}^ℤ` that at least one lattice site carries the symbol `?`. -/
def qmarkOccurrenceSet : Set (ℤ → EnvSymbol) :=
  {η | ∃ x : ℤ, η x = EnvSymbol.qmark}

theorem qmarkOccurrenceSet_def :
    qmarkOccurrenceSet = {η : ℤ → EnvSymbol | ∃ x : ℤ, η x = EnvSymbol.qmark} := by rfl

@[simp]
theorem mem_qmarkOccurrenceSet_iff {η : ℤ → EnvSymbol} :
    η ∈ qmarkOccurrenceSet ↔ ∃ x : ℤ, η x = EnvSymbol.qmark := by rfl

/-- `qmarkOccurrenceSet` is the countable union over `x : ℤ` of the single-site `?`-cylinders. -/
theorem qmarkOccurrenceSet_eq_iUnion_cyl :
    qmarkOccurrenceSet = ⋃ x : ℤ, cyl x (fun _ : Fin 1 ↦ EnvSymbol.qmark) := by
  ext η
  simp only [mem_qmarkOccurrenceSet_iff, Set.mem_iUnion, mem_cyl_iff]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, fun j ↦ by fin_cases j; simpa using hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, by simpa using hx 0⟩

/-- `qmarkOccurrenceSet` is measurable in `{0, ?, 1}^ℤ`. -/
theorem measurableSet_qmarkOccurrenceSet : MeasurableSet qmarkOccurrenceSet := by
  rw [qmarkOccurrenceSet_eq_iUnion_cyl]
  exact MeasurableSet.iUnion fun x ↦ measurableSet_cyl x _

/-- A measure on `{0, ?, 1}^ℤ` assigns measure zero to `qmarkOccurrenceSet` if and only if it
assigns measure zero to every single-site `?`-cylinder. -/
theorem measure_qmarkOccurrenceSet_eq_zero_iff (μ : Measure (ℤ → EnvSymbol)) :
    μ qmarkOccurrenceSet = 0 ↔ ∀ x : ℤ, μ (cyl x (fun _ : Fin 1 ↦ EnvSymbol.qmark)) = 0 := by
  rw [qmarkOccurrenceSet_eq_iUnion_cyl, measure_iUnion_null_iff]

end RegionAndQmarkEvent

/-! ### Equivalence of Ergodicity and Absence of Stationary `?` -/

section ErgodicEquivalence

/-- Across the parameter space `𝒮`, the binary GPCA `E_{p,q}` is ergodic if and only if its
envelope GPCA `Ê_{p,q}` admits no stationary distribution assigning positive probability to the
occurrence of `?`. -/
theorem isErgodic_gpcaKernel_iff_no_stationary_qmark {p q : ℝ} (h : InParamSpace p q) :
    IsErgodic (gpcaKernel p q h.p_nonneg h.p_le_one h.q_nonneg h.q_le_one) ↔
      ¬ ∃ μ : ProbabilityMeasure (ℤ → EnvSymbol),
        IsStationary (envKernel p q h.p_nonneg h.q_nonneg h.add_le_one) μ ∧
        0 < (μ : Measure (ℤ → EnvSymbol)) qmarkOccurrenceSet := by
  constructor
  · intro hgpca ⟨μ, hμ_stat, hμ_pos⟩
    have henv : IsErgodic (envKernel p q h.p_nonneg h.q_nonneg h.add_le_one) :=
      (prop_ergodic_env h).1 hgpca
    obtain ⟨⟨μ₀, hμ₀_stat, hμ₀_uniq⟩, hμ₀_tend⟩ := henv
    have hμ_eq : μ = μ₀ := hμ₀_uniq μ hμ_stat
    let δ₀ : ProbabilityMeasure (ℤ → Fin 2) := diracPM (fun _ ↦ 0)
    have hcyl0 : ∀ x : ℤ,
        (μ₀ : Measure (ℤ → EnvSymbol)) (cyl x (fun _ : Fin 1 ↦ EnvSymbol.qmark)) = 0 := fun x ↦ by
      have ht := (tendsto_envPM_iff_forall_cyl _ μ₀).1
        (hμ₀_tend μ₀ (embedPM δ₀) hμ₀_stat) x 1 (fun _ : Fin 1 ↦ EnvSymbol.qmark)
      have hzero : ∀ t : ℕ,
          (kernelIter (envKernel p q h.p_nonneg h.q_nonneg h.add_le_one) t (embedPM δ₀) :
            Measure (ℤ → EnvSymbol)) (cyl x (fun _ : Fin 1 ↦ EnvSymbol.qmark)) = 0 := fun t ↦ by
        rw [← embedPM_kernelIter h.p_nonneg h.p_le_one h.q_nonneg h.q_le_one h.add_le_one]
        exact embedPM_cyl_eq_zero_of_qmark _ x (j₀ := 0) rfl
      simp_rw [hzero] at ht
      exact tendsto_nhds_unique ht tendsto_const_nhds
    have hzero_occ : (μ : Measure (ℤ → EnvSymbol)) qmarkOccurrenceSet = 0 := by
      rw [hμ_eq, measure_qmarkOccurrenceSet_eq_zero_iff]
      exact hcyl0
    exact lt_irrefl _ (hzero_occ ▸ hμ_pos)
  · intro hno
    refine isErgodic_of_forall_stationary_qmark_zero h fun μ hμ_stat ↦ ?_
    rw [← measure_qmarkOccurrenceSet_eq_zero_iff]
    by_contra hne
    exact hno ⟨μ, hμ_stat, pos_iff_ne_zero.2 hne⟩

end ErgodicEquivalence

/-! ### Main Theorems and Zero-Draw Corollary -/

section MainResults

private lemma symmetric_stationary_qmark_zero_of_inMainRegion {p q : ℝ} (h : InParamSpace p q)
    (hreg : InMainRegion p q) (μ : ProbabilityMeasure (ℤ → EnvSymbol))
    (hstat : IsStationary (envKernel p q h.p_nonneg h.q_nonneg h.add_le_one) μ)
    (hsym : IsSymmetricEnvMeasure μ) :
    ∀ x : ℤ, (μ : Measure (ℤ → EnvSymbol)) (cyl x (fun _ : Fin 1 ↦ EnvSymbol.qmark)) = 0 := by
  rcases hreg with ⟨rfl, hp0⟩ | ⟨hp_nonneg, hq_bound⟩
  · exact no_stationary_qmark_of_q_eq_zero hp0 h.p_le_one hstat hsym
  · exact no_stationary_qmark_of_part2 hp_nonneg h.add_le_one hq_bound hstat hsym

/-- Every stationary distribution `μ` of the envelope GPCA `Ê_{p,q}` assigns measure zero to
`qmarkOccurrenceSet` whenever `(p, q) ∈ 𝒮` lies in `InMainRegion p q`. -/
theorem thm_main_theorem_qmark_zero {p q : ℝ} (h : InParamSpace p q) (hreg : InMainRegion p q)
    (μ : ProbabilityMeasure (ℤ → EnvSymbol))
    (hstat : IsStationary (envKernel p q h.p_nonneg h.q_nonneg h.add_le_one) μ) :
    (μ : Measure (ℤ → EnvSymbol)) qmarkOccurrenceSet = 0 := by
  rw [measure_qmarkOccurrenceSet_eq_zero_iff]
  exact no_stationary_qmark_of_forall_symmetric_stationary_qmark_zero
    h.p_nonneg h.q_nonneg h.add_le_one
    (symmetric_stationary_qmark_zero_of_inMainRegion h hreg) μ hstat

/-- Main theorem on the envelope GPCA `Ê_{p,q}`: for `(p, q) ∈ 𝒮` satisfying `InMainRegion p q`,
`Ê_{p,q}` admits no stationary distribution assigning positive probability to the occurrence of
`?`. -/
theorem thm_main_theorem {p q : ℝ} (h : InParamSpace p q) (hreg : InMainRegion p q) :
    ¬ ∃ μ : ProbabilityMeasure (ℤ → EnvSymbol),
      IsStationary (envKernel p q h.p_nonneg h.q_nonneg h.add_le_one) μ ∧
      0 < (μ : Measure (ℤ → EnvSymbol)) qmarkOccurrenceSet := by
  rintro ⟨μ, hstat, hpos⟩
  exact lt_irrefl _ (thm_main_theorem_qmark_zero h hreg μ hstat ▸ hpos)

/-- Part `(1)` of the envelope main theorem: for `q = 0` and `p₀ < p ≤ 1`, `Ê_{p,0}` admits no
stationary distribution assigning positive probability to the occurrence of `?`. -/
theorem thm_main_theorem_part1 {p : ℝ} (hp0 : p0 < p) (hp1 : p ≤ 1) :
    ¬ ∃ μ : ProbabilityMeasure (ℤ → EnvSymbol),
      IsStationary (envKernel p 0 (lt_trans p0_pos hp0).le le_rfl (by linarith)) μ ∧
      0 < (μ : Measure (ℤ → EnvSymbol)) qmarkOccurrenceSet :=
  thm_main_theorem (inParamSpace_of_part1 hp0 hp1) (Or.inl ⟨rfl, hp0⟩)

/-- Part `(2)` of the envelope main theorem: for `0 ≤ p`, `part2Bound p < q`, and `p + q ≤ 1`,
`Ê_{p,q}` admits no stationary distribution assigning positive probability to the occurrence of
`?`. -/
theorem thm_main_theorem_part2 {p q : ℝ} (hp : 0 ≤ p) (hpq : p + q ≤ 1) (hq : part2Bound p < q) :
    ¬ ∃ μ : ProbabilityMeasure (ℤ → EnvSymbol),
      IsStationary (envKernel p q hp (pos_of_part2Bound_lt hq).le hpq) μ ∧
      0 < (μ : Measure (ℤ → EnvSymbol)) qmarkOccurrenceSet :=
  thm_main_theorem (inParamSpace_of_part2 hp hpq hq) (Or.inr ⟨hp, hq⟩)

/-- Main ergodicity theorem for the binary GPCA `E_{p,q}`: for `(p, q) ∈ 𝒮` satisfying
`InMainRegion p q`, `E_{p,q}` is ergodic. -/
theorem thm_main_theorem_ergodic_gpca {p q : ℝ} (h : InParamSpace p q) (hreg : InMainRegion p q) :
    IsErgodic (gpcaKernel p q h.p_nonneg h.p_le_one h.q_nonneg h.q_le_one) :=
  (isErgodic_gpcaKernel_iff_no_stationary_qmark h).2 (thm_main_theorem h hreg)

/-- Part `(1)` of the main ergodicity theorem: for `q = 0` and `p₀ < p ≤ 1`, `E_{p,0}` is
ergodic. -/
theorem thm_main_theorem_ergodic_gpca_part1 {p : ℝ} (hp0 : p0 < p) (hp1 : p ≤ 1) :
    IsErgodic (gpcaKernel p 0 (lt_trans p0_pos hp0).le hp1 le_rfl zero_le_one) :=
  thm_main_theorem_ergodic_gpca (inParamSpace_of_part1 hp0 hp1) (Or.inl ⟨rfl, hp0⟩)

/-- Part `(2)` of the main ergodicity theorem: for `0 ≤ p`, `part2Bound p < q`, and `p + q ≤ 1`,
`E_{p,q}` is ergodic. -/
theorem thm_main_theorem_ergodic_gpca_part2 {p q : ℝ} (hp : 0 ≤ p) (hpq : p + q ≤ 1)
    (hq : part2Bound p < q) :
    IsErgodic (gpcaKernel p q hp (by linarith [pos_of_part2Bound_lt hq])
      (pos_of_part2Bound_lt hq).le (by linarith)) :=
  thm_main_theorem_ergodic_gpca (inParamSpace_of_part2 hp hpq hq) (Or.inr ⟨hp, hq⟩)

/-- Ergodicity of the envelope GPCA `Ê_{p,q}` across `InMainRegion p q`. -/
theorem thm_main_theorem_ergodic_env {p q : ℝ} (h : InParamSpace p q) (hreg : InMainRegion p q) :
    IsErgodic (envKernel p q h.p_nonneg h.q_nonneg h.add_le_one) :=
  (prop_ergodic_env h).1 (thm_main_theorem_ergodic_gpca h hreg)

/-- Zero-draw theorem for the percolation game on `ℤ²`: for `(p, q) ∈ 𝒮` satisfying
`InMainRegion p q` and every initial vertex `(x, y) ∈ ℤ²`, the game ends in a draw with
probability `0`. -/
theorem thm_main_theorem_game_draw_zero {p q : ℝ} (h : InParamSpace p q) (hreg : InMainRegion p q)
    (x y : ℤ) :
    boardMeasure p q h.p_nonneg h.q_nonneg h.add_le_one {ω | GameIsDraw ω x y} = 0 := by
  rw [boardMeasure_gameIsDraw_eq]
  have hzero := thm_main_theorem_qmark_zero h hreg
    (envTopLimit p q h.p_nonneg h.q_nonneg h.add_le_one)
    (isStationary_envTopLimit h.p_nonneg h.q_nonneg h.add_le_one)
  exact (measure_qmarkOccurrenceSet_eq_zero_iff _).1 hzero x

end MainResults

/-! ### Specialization to `p = 0` and Intended-Domain Non-Vacuity Witnesses -/

section ZeroPRemarkAndWitnesses

/-- Specialization of the envelope main theorem to `p = 0`: whenever `(2 - √2) / 2 < q ≤ 1`,
`Ê_{0,q}` admits no stationary distribution assigning positive probability to the occurrence of
`?`. -/
theorem remark_zero_p_no_stationary_qmark {q : ℝ} (hq : (2 - Real.sqrt 2) / 2 < q)
    (hq1 : q ≤ 1) :
    ¬ ∃ μ : ProbabilityMeasure (ℤ → EnvSymbol),
      IsStationary (envKernel 0 q le_rfl (pos_of_part2Bound_lt (part2Bound_zero.symm ▸ hq)).le
        (by linarith)) μ ∧
      0 < (μ : Measure (ℤ → EnvSymbol)) qmarkOccurrenceSet := by
  have hqb : part2Bound 0 < q := by rwa [part2Bound_zero]
  exact thm_main_theorem_part2 le_rfl (by linarith) hqb

/-- Specialization of the main ergodicity theorem to `p = 0`: whenever `(2 - √2) / 2 < q ≤ 1`,
`E_{0,q}` is ergodic. -/
theorem remark_zero_p_ergodic_gpca {q : ℝ} (hq : (2 - Real.sqrt 2) / 2 < q) (hq1 : q ≤ 1) :
    IsErgodic (gpcaKernel 0 q le_rfl zero_le_one
      (pos_of_part2Bound_lt (part2Bound_zero.symm ▸ hq)).le hq1) := by
  have hqb : part2Bound 0 < q := by rwa [part2Bound_zero]
  exact thm_main_theorem_ergodic_gpca_part2 le_rfl (by linarith) hqb

/-- Specialization of the zero-draw theorem to `p = 0`: whenever `(2 - √2) / 2 < q ≤ 1`, the
percolation game starting from `(x, y)` has draw probability `0`. -/
theorem remark_zero_p_game_draw_zero {q : ℝ} (hq : (2 - Real.sqrt 2) / 2 < q) (hq1 : q ≤ 1)
    (x y : ℤ) :
    boardMeasure 0 q le_rfl (pos_of_part2Bound_lt (part2Bound_zero.symm ▸ hq)).le (by linarith)
      {ω | GameIsDraw ω x y} = 0 := by
  have hqb : part2Bound 0 < q := by rwa [part2Bound_zero]
  exact thm_main_theorem_game_draw_zero (inParamSpace_of_part2 le_rfl (by linarith) hqb)
    (Or.inr ⟨le_rfl, hqb⟩) x y

/-- Concrete intended-domain witness `(p, q) = (1/3, 0)` in the six-weight sub-interval
`p₀ < p < p₁` with `q = 0`. -/
theorem witness_part1_low :
    ∃ (h : InParamSpace (1 / 3) 0),
      InMainRegion (1 / 3) 0 ∧ p0 < 1 / 3 ∧ (1 / 3 : ℝ) < p1 ∧
      IsErgodic (gpcaKernel (1 / 3) 0 h.p_nonneg h.p_le_one h.q_nonneg h.q_le_one) ∧
      boardMeasure (1 / 3) 0 h.p_nonneg h.q_nonneg h.add_le_one {ω | GameIsDraw ω 0 0} = 0 := by
  have hp0 : p0 < 1 / 3 := lt_trans p0_approx.2 (by norm_num)
  have hp1_gt : (1 / 3 : ℝ) < p1 := lt_trans (by norm_num) p1_approx.1
  have h : InParamSpace (1 / 3) 0 := inParamSpace_of_part1 hp0 (by norm_num)
  have hreg : InMainRegion (1 / 3) 0 := Or.inl ⟨rfl, hp0⟩
  exact ⟨h, hreg, hp0, hp1_gt, thm_main_theorem_ergodic_gpca h hreg,
    thm_main_theorem_game_draw_zero h hreg 0 0⟩

/-- Concrete intended-domain witness `(p, q) = (3/4, 0)` in the upper sub-interval `p > 1/2`
with `q = 0`. -/
theorem witness_part1_high :
    ∃ (h : InParamSpace (3 / 4) 0),
      InMainRegion (3 / 4) 0 ∧ p1 < 3 / 4 ∧
      IsErgodic (gpcaKernel (3 / 4) 0 h.p_nonneg h.p_le_one h.q_nonneg h.q_le_one) ∧
      boardMeasure (3 / 4) 0 h.p_nonneg h.q_nonneg h.add_le_one {ω | GameIsDraw ω 0 0} = 0 := by
  have hp1_lt : p1 < 3 / 4 := lt_trans p1_approx.2 (by norm_num)
  have hp0 : p0 < 3 / 4 := lt_trans p0_lt_p1 hp1_lt
  have h : InParamSpace (3 / 4) 0 := inParamSpace_of_part1 hp0 (by norm_num)
  have hreg : InMainRegion (3 / 4) 0 := Or.inl ⟨rfl, hp0⟩
  exact ⟨h, hreg, hp1_lt, thm_main_theorem_ergodic_gpca h hreg,
    thm_main_theorem_game_draw_zero h hreg 0 0⟩

/-- Concrete intended-domain witness `(p, q) = (1/4, 1/2)` in the interior positive-`q` curved
sub-regime `0 < p < 1/2` with `part2Bound p < q` and `p + q < 1`. -/
theorem witness_part2_interior_low_p :
    ∃ (h : InParamSpace (1 / 4) (1 / 2)),
      InMainRegion (1 / 4) (1 / 2) ∧ part2Bound (1 / 4) < 1 / 2 ∧
      IsErgodic (gpcaKernel (1 / 4) (1 / 2) h.p_nonneg h.p_le_one h.q_nonneg h.q_le_one) ∧
      boardMeasure (1 / 4) (1 / 2) h.p_nonneg h.q_nonneg h.add_le_one
        {ω | GameIsDraw ω 0 0} = 0 := by
  have hsqrt : (11 / 8 : ℝ) < Real.sqrt ((1 / 4 : ℝ) ^ 2 + 2) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hqb : part2Bound (1 / 4) < 1 / 2 := by
    rw [part2Bound_eq_of_le_half (by norm_num)]
    linarith
  have h : InParamSpace (1 / 4) (1 / 2) := inParamSpace_of_part2 (by norm_num) (by norm_num) hqb
  have hreg : InMainRegion (1 / 4) (1 / 2) := Or.inr ⟨by norm_num, hqb⟩
  exact ⟨h, hreg, hqb, thm_main_theorem_ergodic_gpca h hreg,
    thm_main_theorem_game_draw_zero h hreg 0 0⟩

/-- Concrete intended-domain witness `(p, q) = (1/2, 1/4)` in the positive-`q` regime `p ≥ 1/2`
where `part2Bound p = 0`. -/
theorem witness_part2_half_le_p :
    ∃ (h : InParamSpace (1 / 2) (1 / 4)),
      InMainRegion (1 / 2) (1 / 4) ∧ part2Bound (1 / 2) = 0 ∧
      IsErgodic (gpcaKernel (1 / 2) (1 / 4) h.p_nonneg h.p_le_one h.q_nonneg h.q_le_one) ∧
      boardMeasure (1 / 2) (1 / 4) h.p_nonneg h.q_nonneg h.add_le_one
        {ω | GameIsDraw ω 0 0} = 0 := by
  have hqb0 : part2Bound (1 / 2) = 0 := part2Bound_eq_zero_of_half_le le_rfl
  have hqb : part2Bound (1 / 2) < 1 / 4 := by rw [hqb0]; norm_num
  have h : InParamSpace (1 / 2) (1 / 4) := inParamSpace_of_part2 (by norm_num) (by norm_num) hqb
  have hreg : InMainRegion (1 / 2) (1 / 4) := Or.inr ⟨by norm_num, hqb⟩
  exact ⟨h, hreg, hqb0, thm_main_theorem_ergodic_gpca h hreg,
    thm_main_theorem_game_draw_zero h hreg 0 0⟩

/-- Concrete intended-domain witness `(p, q) = (0, 1/2)` on the boundary `p = 0` with
`(2 - √2) / 2 < q < 1`. -/
theorem witness_remark_zero_p :
    ∃ (h : InParamSpace 0 (1 / 2)),
      InMainRegion 0 (1 / 2) ∧ (2 - Real.sqrt 2) / 2 < 1 / 2 ∧
      IsErgodic (gpcaKernel 0 (1 / 2) h.p_nonneg h.p_le_one h.q_nonneg h.q_le_one) ∧
      boardMeasure 0 (1 / 2) h.p_nonneg h.q_nonneg h.add_le_one
        {ω | GameIsDraw ω 0 0} = 0 := by
  have hq : (2 - Real.sqrt 2) / 2 < 1 / 2 := lt_trans part2Bound_zero_approx.2 (by norm_num)
  have hqb : part2Bound 0 < 1 / 2 := by rwa [part2Bound_zero]
  have h : InParamSpace 0 (1 / 2) := inParamSpace_of_part2 le_rfl (by norm_num) hqb
  have hreg : InMainRegion 0 (1 / 2) := Or.inr ⟨le_rfl, hqb⟩
  exact ⟨h, hreg, hq, thm_main_theorem_ergodic_gpca h hreg,
    thm_main_theorem_game_draw_zero h hreg 0 0⟩

end ZeroPRemarkAndWitnesses

end Papers.arxiv_2212_01753
