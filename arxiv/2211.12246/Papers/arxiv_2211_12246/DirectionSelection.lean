module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Wachsmuth, "A topological
   derivative-based algorithm to solve optimal control problems with $L^0(\Omega)$ control
   cost", arXiv:2211.12246 (v7), https://arxiv.org/abs/2211.12246, DOI:
   https://doi.org/10.46298/jnsao-2024-12366. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12246.Defs

import PaperLib.MeasureTheory.Integral.BathtubPrinciple

/-!
# Direction Selection and Descent Estimate (`arXiv:2211.12246v7`, Section 6.1–6.2)

Direction-selection predicates, bathtub existence and equivalence for maximal-mass descent subsets,
canonical choice `maxDescentSet`, descent integral identity and upper bound, and the
constant-residual level-set obstruction.

## Main declarations

- `Papers.arxiv_2211_12246.descentSupport`,
  `Papers.arxiv_2211_12246.IsDescentDirection` (Eq. (6.2)),
  `Papers.arxiv_2211_12246.IsMaxDescentDirection` (Eq. (6.3)): support of the residual
  and feasible / maximal-mass direction-selection predicates.
- `Papers.arxiv_2211_12246.exists_isMaxDescentDirection_eq_measure`,
  `Papers.arxiv_2211_12246.isDescentDirection_of_isMaxDescentDirection`,
  `Papers.arxiv_2211_12246.exists_isDescentDirection`,
  `Papers.arxiv_2211_12246.exists_isMaxDescentDirection_domain`,
  `Papers.arxiv_2211_12246.isDescentDirection_of_isMaxDescentDirection_domain`
  (Lemma 6.2): existence of prescribed-measure maximal descent sets on finite atomless
  measure spaces and Lebesgue domains, and equivalence showing every maximizer is a valid descent
  direction.
- `Papers.arxiv_2211_12246.maxDescentSet`: canonical choice of a measurable maximal descent
  set.
- `Papers.arxiv_2211_12246.lem_diffchi_rho` (Lemma 6.3): exact descent integral identity
  and upper bound for symmetric-difference updates.
- `Papers.arxiv_2211_12246.thresholdSet_const_obstruction` (Remark 6.1):
  constant-residual obstruction showing threshold sets $\{x \in \Omega \mid t \le |\rho(x)|\}$
  collapse to $\Omega$ or $\emptyset$.

## Source correspondence

Corresponds to `top.tex` (`arXiv:2211.12246v7`), Section 6.1–6.2:
- Eq. (6.2) (`top.tex:1128–1134`): `IsDescentDirection`
- Eq. (6.3) (`top.tex:1137–1139`): `IsMaxDescentDirection`
- Remark 6.1 (`top.tex:1148–1183`): `thresholdSet_const_obstruction`
- Lemma 6.2 (`top.tex:1187–1202`): `exists_isMaxDescentDirection_eq_measure`,
  `isDescentDirection_of_isMaxDescentDirection`, `exists_isDescentDirection`,
  `exists_isMaxDescentDirection_domain`, `isDescentDirection_of_isMaxDescentDirection_domain`
- Lemma 6.3 (`top.tex:1260–1266`): `lem_diffchi_rho`

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal symmDiff

namespace Papers.arxiv_2211_12246

section Predicates

/-- Support $\{x \mid \rho(x) \ne 0\}$ of a residual function $\rho : E \to \mathbb{R}$. -/
def descentSupport {E : Type*} (ρ : E → ℝ) : Set E :=
  {x | ρ x ≠ 0}

/-- Definitional unfolding of `descentSupport`. -/
theorem descentSupport_def {E : Type*} (ρ : E → ℝ) :
    descentSupport ρ = {x | ρ x ≠ 0} := by rfl

/-- Membership characterization of `descentSupport`. -/
@[simp, grind =]
theorem mem_descentSupport_iff {E : Type*} {ρ : E → ℝ} {x : E} :
    x ∈ descentSupport ρ ↔ ρ x ≠ 0 := Iff.rfl

/-- If $\rho : E \to \mathbb{R}$ is a.e. measurable, then `descentSupport ρ` is null-measurable. -/
theorem nullMeasurableSet_descentSupport {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {ρ : E → ℝ} (hρ : AEMeasurable ρ μ) : NullMeasurableSet (descentSupport ρ) μ :=
  hρ.nullMeasurableSet_preimage (measurableSet_singleton (0 : ℝ)).compl

/-- The integral of $|\rho|$ over `descentSupport ρ` equals the full integral of $|\rho|$. -/
theorem setIntegral_abs_descentSupport {E : Type*} [MeasurableSpace E] {μ : Measure E}
    (ρ : E → ℝ) : ∫ x in descentSupport ρ, |ρ x| ∂μ = ∫ x, |ρ x| ∂μ :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    rw [mem_descentSupport_iff, not_not] at hx
    rw [hx, abs_zero]

/-- Feasible descent-direction condition (6.2) (`top.tex:1128–1134`): $D \subseteq
\{x \mid \rho(x) \ne 0\}$ is null-measurable, captures at least a $t$-fraction of $\|\rho\|_{L^1}$,
and satisfies $\mu(D) \le t \mu(\{x \mid \rho(x) \ne 0\})$. -/
def IsDescentDirection {E : Type*} [MeasurableSpace E] (μ : Measure E) (ρ : E → ℝ) (t : ℝ)
    (D : Set E) : Prop :=
  D ⊆ descentSupport ρ ∧ NullMeasurableSet D μ ∧
    t * (∫ x, |ρ x| ∂μ) ≤ (∫ x in D, |ρ x| ∂μ) ∧
    μ.real D ≤ t * μ.real (descentSupport ρ)

/-- Definitional unfolding of `IsDescentDirection`. -/
theorem isDescentDirection_def {E : Type*} [MeasurableSpace E] (μ : Measure E) (ρ : E → ℝ)
    (t : ℝ) (D : Set E) :
    IsDescentDirection μ ρ t D =
      (D ⊆ descentSupport ρ ∧ NullMeasurableSet D μ ∧
        t * (∫ x, |ρ x| ∂μ) ≤ (∫ x in D, |ρ x| ∂μ) ∧
        μ.real D ≤ t * μ.real (descentSupport ρ)) := by rfl

/-- Defining characterization of `IsDescentDirection`. -/
@[simp, grind =]
theorem isDescentDirection_iff {E : Type*} [MeasurableSpace E] {μ : Measure E} {ρ : E → ℝ}
    {t : ℝ} {D : Set E} :
    IsDescentDirection μ ρ t D ↔
      D ⊆ descentSupport ρ ∧ NullMeasurableSet D μ ∧
        t * (∫ x, |ρ x| ∂μ) ≤ (∫ x in D, |ρ x| ∂μ) ∧
        μ.real D ≤ t * μ.real (descentSupport ρ) := Iff.rfl

/-- Maximal-mass direction-selection problem (6.3) (`top.tex:1137–1139`): $D \subseteq
\{x \mid \rho(x) \ne 0\}$ is null-measurable, satisfies $\mu(D) \le t \mu(\{x \mid \rho(x) \ne
0\})$, and maximizes $\int_{D'} |\rho|\,d\mu$ among all such null-measurable subsets $D'$. -/
def IsMaxDescentDirection {E : Type*} [MeasurableSpace E] (μ : Measure E) (ρ : E → ℝ) (t : ℝ)
    (D : Set E) : Prop :=
  D ⊆ descentSupport ρ ∧ NullMeasurableSet D μ ∧
    μ.real D ≤ t * μ.real (descentSupport ρ) ∧
    ∀ D', D' ⊆ descentSupport ρ → NullMeasurableSet D' μ →
      μ.real D' ≤ t * μ.real (descentSupport ρ) →
      (∫ x in D', |ρ x| ∂μ) ≤ (∫ x in D, |ρ x| ∂μ)

/-- Definitional unfolding of `IsMaxDescentDirection`. -/
theorem isMaxDescentDirection_def {E : Type*} [MeasurableSpace E] (μ : Measure E) (ρ : E → ℝ)
    (t : ℝ) (D : Set E) :
    IsMaxDescentDirection μ ρ t D =
      (D ⊆ descentSupport ρ ∧ NullMeasurableSet D μ ∧
        μ.real D ≤ t * μ.real (descentSupport ρ) ∧
        ∀ D', D' ⊆ descentSupport ρ → NullMeasurableSet D' μ →
          μ.real D' ≤ t * μ.real (descentSupport ρ) →
          (∫ x in D', |ρ x| ∂μ) ≤ (∫ x in D, |ρ x| ∂μ)) := by rfl

/-- Defining characterization of `IsMaxDescentDirection`. -/
@[simp, grind =]
theorem isMaxDescentDirection_iff {E : Type*} [MeasurableSpace E] {μ : Measure E} {ρ : E → ℝ}
    {t : ℝ} {D : Set E} :
    IsMaxDescentDirection μ ρ t D ↔
      D ⊆ descentSupport ρ ∧ NullMeasurableSet D μ ∧
        μ.real D ≤ t * μ.real (descentSupport ρ) ∧
        ∀ D', D' ⊆ descentSupport ρ → NullMeasurableSet D' μ →
          μ.real D' ≤ t * μ.real (descentSupport ρ) →
          (∫ x in D', |ρ x| ∂μ) ≤ (∫ x in D, |ρ x| ∂μ) := Iff.rfl

end Predicates

section BathtubExistence

private lemma nullMeasurableSet_support_inter_Ioi {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {ρ : E → ℝ} (hρ : AEMeasurable ρ μ) (s : ℝ) :
    NullMeasurableSet {x ∈ descentSupport ρ | s < |ρ x|} μ :=
  (nullMeasurableSet_descentSupport hρ).inter
    ((continuous_abs.measurable.comp_aemeasurable hρ).nullMeasurableSet_preimage measurableSet_Ioi)

private lemma nullMeasurableSet_support_inter_Ici {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {ρ : E → ℝ} (hρ : AEMeasurable ρ μ) (s : ℝ) :
    NullMeasurableSet {x ∈ descentSupport ρ | s ≤ |ρ x|} μ :=
  (nullMeasurableSet_descentSupport hρ).inter
    ((continuous_abs.measurable.comp_aemeasurable hρ).nullMeasurableSet_preimage measurableSet_Ici)

private lemma ae_eq_union_of_subset {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {A B C : Set E} (hA : A ⊆ C) (hB : B ⊆ C) (hB_ae : B =ᵐ[μ] C) :
    A ∪ B =ᵐ[μ] C :=
  ae_eq_set.mpr
    ⟨by rw [sdiff_eq_empty.mpr (union_subset hA hB), measure_empty],
      measure_mono_null (sdiff_subset_sdiff_right subset_union_right) (ae_eq_set.mp hB_ae).2⟩

private lemma ae_eq_sdiff_of_null {E : Type*} [MeasurableSpace E] {μ : Measure E}
    (D : Set E) {N : Set E} (hN : μ N = 0) : D \ N =ᵐ[μ] D :=
  ae_eq_set.mpr
    ⟨by rw [sdiff_eq_empty.mpr sdiff_subset, measure_empty],
      measure_mono_null (fun _ hx ↦ by by_contra hxN; exact hx.2 ⟨hx.1, hxN⟩) hN⟩

private lemma exists_pos_threshold_measure_le {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [IsFiniteMeasure μ] {ρ : E → ℝ} (hR_pos : 0 < μ (descentSupport ρ)) {t : ℝ} (ht_lt : t < 1) :
    ∃ s : ℝ, 0 < s ∧
      ENNReal.ofReal (t * μ.real (descentSupport ρ)) ≤
        μ {x ∈ descentSupport ρ | s ≤ |ρ x|} := by
  let R := descentSupport ρ
  let U : ℕ → Set E := fun n ↦ {x ∈ R | 1 / ((n : ℝ) + 1) ≤ |ρ x|}
  have hU_mono : Monotone U := fun n k hnk x hx ↦
    ⟨hx.1, le_trans (one_div_le_one_div_of_le (by positivity) (by gcongr)) hx.2⟩
  have hU_eq : (⋃ n, U n) = R := by
    refine Subset.antisymm (iUnion_subset fun n _ hx ↦ hx.1) fun x hx ↦ ?_
    have hpos : 0 < |ρ x| := abs_pos.mpr (mem_descentSupport_iff.mp hx)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    exact mem_iUnion.mpr ⟨n, hx, hn.le⟩
  have htend : Tendsto (fun n ↦ μ (U n)) atTop (𝓝 (μ R)) := by
    rw [← hU_eq]
    exact tendsto_measure_iUnion_atTop hU_mono
  have hR_real_pos : 0 < μ.real R := ENNReal.toReal_pos hR_pos.ne' (measure_ne_top μ R)
  have hm_lt : ENNReal.ofReal (t * μ.real R) < μ R := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ R), ← measureReal_def,
      ENNReal.ofReal_lt_ofReal_iff hR_real_pos]
    exact mul_lt_of_lt_one_left hR_real_pos ht_lt
  obtain ⟨n, hn⟩ := (htend.eventually (Ioi_mem_nhds hm_lt)).exists
  exact ⟨1 / ((n : ℝ) + 1), by positivity, hn.le⟩

private lemma threshold_set_bddAbove {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [IsFiniteMeasure μ] {ρ : E → ℝ} (hρ : Integrable ρ μ)
    (hR_pos : 0 < μ.real (descentSupport ρ)) {t : ℝ} (ht_pos : 0 < t) :
    BddAbove {s : ℝ | ENNReal.ofReal (t * μ.real (descentSupport ρ)) ≤
      μ {x ∈ descentSupport ρ | s ≤ |ρ x|}} := by
  let R := descentSupport ρ
  refine ⟨(∫ x, |ρ x| ∂μ) / (t * μ.real R), fun s hs ↦ ?_⟩
  have hm_pos : 0 < t * μ.real R := mul_pos ht_pos hR_pos
  rcases le_or_gt s 0 with hs0 | hs_pos
  · exact hs0.trans (div_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) hm_pos.le)
  · have hnm := nullMeasurableSet_support_inter_Ici hρ.aestronglyMeasurable.aemeasurable s
    obtain ⟨U, hU_sub, hU_meas, hU_ae⟩ := hnm.exists_measurable_subset_ae_eq
    have hm_le_U : t * μ.real R ≤ μ.real U := by
      have hμ_eq : μ U = μ {x ∈ R | s ≤ |ρ x|} := measure_congr hU_ae
      have hs' : ENNReal.ofReal (t * μ.real R) ≤ μ U := hμ_eq ▸ hs
      have htoReal := ENNReal.toReal_mono (measure_ne_top μ U) hs'
      rwa [ENNReal.toReal_ofReal hm_pos.le, ← measureReal_def] at htoReal
    have hmarkov : s * μ.real U ≤ ∫ x, |ρ x| ∂μ := by
      calc s * μ.real U
          ≤ ∫ x in U, |ρ x| ∂μ :=
            setIntegral_ge_of_const_le_real hU_meas (measure_ne_top μ U)
              (fun x hx ↦ (hU_sub hx).2) hρ.abs.integrableOn
        _ ≤ ∫ x, |ρ x| ∂μ :=
            setIntegral_le_integral hρ.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)
    have hprod : s * (t * μ.real R) ≤ ∫ x, |ρ x| ∂μ :=
      (mul_le_mul_of_nonneg_left hm_le_U hs_pos.le).trans hmarkov
    exact (le_div_iff₀ hm_pos).mpr hprod

private lemma measure_support_inter_bounds_at_sSup {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [IsFiniteMeasure μ] {ρ : E → ℝ} (hρ : AEMeasurable ρ μ) {m : ℝ≥0∞}
    (hS_ne : {s : ℝ | m ≤ μ {x ∈ descentSupport ρ | s ≤ |ρ x|}}.Nonempty)
    (hS_bdd : BddAbove {s : ℝ | m ≤ μ {x ∈ descentSupport ρ | s ≤ |ρ x|}}) :
    let s₀ := sSup {s : ℝ | m ≤ μ {x ∈ descentSupport ρ | s ≤ |ρ x|}}
    μ {x ∈ descentSupport ρ | s₀ < |ρ x|} ≤ m ∧
      m ≤ μ {x ∈ descentSupport ρ | s₀ ≤ |ρ x|} := by
  let R := descentSupport ρ
  let S : Set ℝ := {s : ℝ | m ≤ μ {x ∈ R | s ≤ |ρ x|}}
  let s₀ := sSup S
  refine ⟨?_, ?_⟩
  · let B : ℕ → Set E := fun n ↦ {x ∈ R | s₀ + 1 / ((n : ℝ) + 1) < |ρ x|}
    have hB_mono : Monotone B := fun n k hnk x hx ↦ by
      refine ⟨hx.1, lt_of_le_of_lt ?_ hx.2⟩
      gcongr
    have hB_eq : (⋃ n, B n) = {x ∈ R | s₀ < |ρ x|} := by
      refine Subset.antisymm (iUnion_subset fun n x hx ↦ ⟨hx.1, lt_trans ?_ hx.2⟩) fun x hx ↦ ?_
      · exact lt_add_of_pos_right s₀ (by positivity)
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx.2)
        exact mem_iUnion.mpr ⟨n, hx.1, by linarith⟩
    have hB_le : ∀ n, μ (B n) ≤ m := fun n ↦ by
      have hnot : s₀ + 1 / ((n : ℝ) + 1) ∉ S := fun hmem ↦ by
        have hle := le_csSup hS_bdd hmem
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      have hlt : μ {x ∈ R | s₀ + 1 / ((n : ℝ) + 1) ≤ |ρ x|} < m := lt_of_not_ge hnot
      exact (measure_mono (s := B n) (t := {x ∈ R | s₀ + 1 / ((n : ℝ) + 1) ≤ |ρ x|})
        fun _ hx ↦ ⟨hx.1, hx.2.le⟩).trans hlt.le
    have htend : Tendsto (fun n ↦ μ (B n)) atTop (𝓝 (μ {x ∈ R | s₀ < |ρ x|})) := by
      rw [← hB_eq]
      exact tendsto_measure_iUnion_atTop hB_mono
    exact le_of_tendsto' htend hB_le
  · let A : ℕ → Set E := fun n ↦ {x ∈ R | s₀ - 1 / ((n : ℝ) + 1) ≤ |ρ x|}
    have hA_anti : Antitone A := fun n k hnk x hx ↦ by
      refine ⟨hx.1, le_trans ?_ hx.2⟩
      have hle : 1 / ((k : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by gcongr)
      linarith
    have hA_eq : (⋂ n, A n) = {x ∈ R | s₀ ≤ |ρ x|} := by
      refine Subset.antisymm (fun x hx ↦ ?_) (subset_iInter fun n x hx ↦ ⟨hx.1, ?_⟩)
      · rw [mem_iInter] at hx
        refine ⟨(hx 0).1, ?_⟩
        have hlim : Tendsto (fun n : ℕ ↦ s₀ - 1 / ((n : ℝ) + 1)) atTop (𝓝 s₀) := by
          simpa only [sub_zero] using
            (tendsto_const_nhds (x := s₀)).sub tendsto_one_div_add_atTop_nhds_zero_nat
        exact le_of_tendsto hlim (Eventually.of_forall fun n ↦ (hx n).2)
      · have hpos : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
        linarith [hx.2]
    have hA_ge : ∀ n, m ≤ μ (A n) := fun n ↦ by
      have hlt : s₀ - 1 / ((n : ℝ) + 1) < s₀ := sub_lt_self s₀ (by positivity)
      obtain ⟨s, hs, hlt_s⟩ := (lt_csSup_iff hS_bdd hS_ne).mp hlt
      exact hs.trans (measure_mono (s := {x ∈ R | s ≤ |ρ x|}) (t := A n)
        fun _ hx ↦ ⟨hx.1, hlt_s.le.trans hx.2⟩)
    have htend : Tendsto (fun n ↦ μ (A n)) atTop (𝓝 (μ {x ∈ R | s₀ ≤ |ρ x|})) := by
      have hfin : ∃ i : ℕ, μ (A i) ≠ ⊤ := ⟨0, measure_ne_top μ _⟩
      rw [← hA_eq]
      exact tendsto_measure_iInter_atTop (fun n ↦ nullMeasurableSet_support_inter_Ici hρ _)
        hA_anti hfin
    exact ge_of_tendsto' htend hA_ge

private lemma exists_measurable_between_threshold {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [IsFiniteMeasure μ] [IsAtomless μ] {ρ : E → ℝ} (hρ : AEMeasurable ρ μ) {s₀ : ℝ}
    {m : ℝ≥0∞} (hle : μ {x ∈ descentSupport ρ | s₀ < |ρ x|} ≤ m)
    (hge : m ≤ μ {x ∈ descentSupport ρ | s₀ ≤ |ρ x|}) :
    ∃ B U_gt : Set E, MeasurableSet B ∧ MeasurableSet U_gt ∧
      U_gt ⊆ {x ∈ descentSupport ρ | s₀ < |ρ x|} ∧
      U_gt =ᵐ[μ] {x ∈ descentSupport ρ | s₀ < |ρ x|} ∧
      U_gt ⊆ B ∧ B ⊆ {x ∈ descentSupport ρ | s₀ ≤ |ρ x|} ∧ μ B = m := by
  let R := descentSupport ρ
  have hBgt_nm := nullMeasurableSet_support_inter_Ioi hρ s₀
  have hBge_nm := nullMeasurableSet_support_inter_Ici hρ s₀
  obtain ⟨U_gt, hUgt_sub, hUgt_meas, hUgt_ae⟩ := hBgt_nm.exists_measurable_subset_ae_eq
  obtain ⟨U_ge0, hUge0_sub, hUge0_meas, hUge0_ae⟩ := hBge_nm.exists_measurable_subset_ae_eq
  let U_ge := U_gt ∪ U_ge0
  have hUge_meas : MeasurableSet U_ge := hUgt_meas.union hUge0_meas
  have hUgt_le_ge : U_gt ⊆ {x ∈ R | s₀ ≤ |ρ x|} := hUgt_sub.trans fun _ hx ↦ ⟨hx.1, hx.2.le⟩
  have hUge_sub : U_ge ⊆ {x ∈ R | s₀ ≤ |ρ x|} := union_subset hUgt_le_ge hUge0_sub
  have hUge_ae : U_ge =ᵐ[μ] {x ∈ R | s₀ ≤ |ρ x|} :=
    ae_eq_union_of_subset hUgt_le_ge hUge0_sub hUge0_ae
  have hUgt_le_m : μ U_gt ≤ m := (measure_congr hUgt_ae).symm ▸ hle
  have hm_le_Uge : m ≤ μ U_ge := (measure_congr hUge_ae).symm ▸ hge
  have hgap : m - μ U_gt ≤ μ (U_ge \ U_gt) := by
    rw [measure_sdiff subset_union_left hUgt_meas.nullMeasurableSet (measure_ne_top μ U_gt)]
    exact tsub_le_tsub_right hm_le_Uge (μ U_gt)
  obtain ⟨C, hC_meas, hC_sub, hC_eq⟩ :=
    IsAtomless.exists_subset_measure_eq (hUge_meas.diff hUgt_meas) hgap
  refine ⟨U_gt ∪ C, U_gt, hUgt_meas.union hC_meas, hUgt_meas, hUgt_sub, hUgt_ae,
    subset_union_left, union_subset hUgt_le_ge (hC_sub.trans (sdiff_subset.trans hUge_sub)), ?_⟩
  have hdisj : Disjoint U_gt C := disjoint_sdiff_self_right.mono_right hC_sub
  rw [measure_union hdisj hC_meas, hC_eq, add_tsub_cancel_of_le hUgt_le_m]

private lemma isMaxDescentDirection_of_between {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [IsFiniteMeasure μ] {ρ : E → ℝ} (hρ : Integrable ρ μ) {t s₀ : ℝ} {B U_gt : Set E}
    (hB_meas : MeasurableSet B)
    (hUgt_ae : U_gt =ᵐ[μ] {x ∈ descentSupport ρ | s₀ < |ρ x|})
    (hUgt_sub_B : U_gt ⊆ B) (hB_sub : B ⊆ {x ∈ descentSupport ρ | s₀ ≤ |ρ x|})
    (hB_real : μ.real B = t * μ.real (descentSupport ρ)) :
    IsMaxDescentDirection μ ρ t B := by
  let R := descentSupport ρ
  refine ⟨hB_sub.trans fun _ hx ↦ hx.1, hB_meas.nullMeasurableSet, hB_real.le, ?_⟩
  intro D' hD'_sub hD'_nm hD'_meas
  obtain ⟨D₀, hD₀_sub, hD₀_meas, hD₀_ae⟩ := hD'_nm.exists_measurable_subset_ae_eq
  have hnull_sdiff : μ ({x ∈ R | s₀ < |ρ x|} \ U_gt) = 0 := (ae_eq_set.mp hUgt_ae).2
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hnull_sdiff
  let D := D₀ \ N
  have hD_meas : MeasurableSet D := hD₀_meas.diff hN_meas
  have hD_ae : D =ᵐ[μ] D' := (ae_eq_sdiff_of_null D₀ hN_zero).trans hD₀_ae
  have hD_real : μ.real D = μ.real D' := by simp only [measureReal_def, measure_congr hD_ae]
  have hsdiff_meas : μ.real (D \ B) ≤ μ.real (B \ D) :=
    measureReal_sdiff_le_of_measureReal_le hB_meas hD_meas (measure_ne_top μ B)
      (measure_ne_top μ D) (hD_real.trans_le (hD'_meas.trans_eq hB_real.symm))
  have hle_on : ∀ x ∈ D \ B, |ρ x| ≤ s₀ := fun x hx ↦ by
    by_contra hlt
    push Not at hlt
    have hxR : x ∈ R := hD'_sub (hD₀_sub hx.1.1)
    exact hx.1.2 (hN_sub ⟨⟨hxR, hlt⟩, fun hxU ↦ hx.2 (hUgt_sub_B hxU)⟩)
  have hge_on : ∀ x ∈ B \ D, s₀ ≤ |ρ x| := fun x hx ↦ (hB_sub hx.1).2
  have hrearr := setIntegral_rearrangement_le_of_nonneg hB_meas hD_meas
    (measure_ne_top μ B) (measure_ne_top μ D) hρ.abs.integrableOn hρ.abs.integrableOn
    (fun x _ ↦ abs_nonneg _) hsdiff_meas hle_on hge_on
  rw [setIntegral_congr_set hD_ae] at hrearr
  exact hrearr

private lemma isDescentDirection_of_between {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [IsFiniteMeasure μ] {ρ : E → ℝ} (hρ : Integrable ρ μ) {t s₀ : ℝ}
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) {B U_gt : Set E} (hB_meas : MeasurableSet B)
    (hUgt_ae : U_gt =ᵐ[μ] {x ∈ descentSupport ρ | s₀ < |ρ x|})
    (hUgt_sub_B : U_gt ⊆ B) (hB_sub : B ⊆ {x ∈ descentSupport ρ | s₀ ≤ |ρ x|})
    (hB_real : μ.real B = t * μ.real (descentSupport ρ)) :
    IsDescentDirection μ ρ t B := by
  let R := descentSupport ρ
  have hR_nm := nullMeasurableSet_descentSupport hρ.aestronglyMeasurable.aemeasurable
  obtain ⟨R₀', hR₀'_sub, hR₀'_meas, hR₀'_ae⟩ := hR_nm.exists_measurable_subset_ae_eq
  let R₀ := B ∪ R₀'
  have hR₀_meas : MeasurableSet R₀ := hB_meas.union hR₀'_meas
  have hB_sub_R : B ⊆ R := hB_sub.trans fun _ hx ↦ hx.1
  have hR₀_sub : R₀ ⊆ R := union_subset hB_sub_R hR₀'_sub
  have hR₀_ae : R₀ =ᵐ[μ] R := ae_eq_union_of_subset hB_sub_R hR₀'_sub hR₀'_ae
  have hR₀_real : μ.real R₀ = μ.real R := by simp only [measureReal_def, measure_congr hR₀_ae]
  have hnull_sdiff : μ ({x ∈ R | s₀ < |ρ x|} \ U_gt) = 0 := (ae_eq_set.mp hUgt_ae).2
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hnull_sdiff
  let E_rem := (R₀ \ B) \ N
  have hErem_meas : MeasurableSet E_rem := (hR₀_meas.diff hB_meas).diff hN_meas
  have hErem_ae : E_rem =ᵐ[μ] R₀ \ B := ae_eq_sdiff_of_null (R₀ \ B) hN_zero
  have hErem_real : μ.real E_rem = (1 - t) * μ.real R := by
    simp only [measureReal_def, measure_congr hErem_ae]
    rw [← measureReal_def, measureReal_sdiff subset_union_left hB_meas (measure_ne_top μ R₀),
      hR₀_real, hB_real]
    dsimp only [R]
    rw [measureReal_def]
    ring
  have hB_int : s₀ * (t * μ.real R) ≤ ∫ x in B, |ρ x| ∂μ := by
    rw [← hB_real]
    exact setIntegral_ge_of_const_le_real hB_meas (measure_ne_top μ B)
      (fun x hx ↦ (hB_sub hx).2) hρ.abs.integrableOn
  have hErem_int : ∫ x in E_rem, |ρ x| ∂μ ≤ s₀ * ((1 - t) * μ.real R) := by
    have hle : ∀ x ∈ E_rem, |ρ x| ≤ s₀ := fun x hx ↦ by
      by_contra hlt
      push Not at hlt
      exact hx.2 (hN_sub ⟨⟨hR₀_sub hx.1.1, hlt⟩, fun hxU ↦ hx.1.2 (hUgt_sub_B hxU)⟩)
    calc ∫ x in E_rem, |ρ x| ∂μ
        ≤ ∫ _ in E_rem, s₀ ∂μ :=
          setIntegral_mono_on hρ.abs.integrableOn (integrableOn_const (measure_ne_top μ E_rem))
            hErem_meas hle
      _ = s₀ * ((1 - t) * μ.real R) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm, hErem_real]
  have hsplit : ∫ x in B, |ρ x| ∂μ + ∫ x in E_rem, |ρ x| ∂μ = ∫ x, |ρ x| ∂μ := by
    rw [setIntegral_congr_set hErem_ae]
    have h1 := integral_inter_add_sdiff₀ hB_meas.nullMeasurableSet
      (hρ.abs.integrableOn (s := R₀))
    rw [inter_eq_self_of_subset_right subset_union_left] at h1
    rw [h1, setIntegral_congr_set hR₀_ae, setIntegral_abs_descentSupport]
  have hcomb : t * ∫ x in E_rem, |ρ x| ∂μ ≤ (1 - t) * ∫ x in B, |ρ x| ∂μ := by
    have h1 : (1 - t) * (s₀ * (t * μ.real R)) ≤ (1 - t) * ∫ x in B, |ρ x| ∂μ :=
      mul_le_mul_of_nonneg_left hB_int (sub_nonneg.mpr ht.2)
    have h2 : t * ∫ x in E_rem, |ρ x| ∂μ ≤ t * (s₀ * ((1 - t) * μ.real R)) :=
      mul_le_mul_of_nonneg_left hErem_int ht.1.le
    exact h2.trans ((by ring : t * (s₀ * ((1 - t) * μ.real R)) =
      (1 - t) * (s₀ * (t * μ.real R))).le.trans h1)
  refine ⟨hB_sub_R, hB_meas.nullMeasurableSet, ?_, hB_real.le⟩
  calc t * ∫ x, |ρ x| ∂μ
      = t * (∫ x in B, |ρ x| ∂μ + ∫ x in E_rem, |ρ x| ∂μ) := by rw [hsplit]
    _ = t * ∫ x in B, |ρ x| ∂μ + t * ∫ x in E_rem, |ρ x| ∂μ := mul_add _ _ _
    _ ≤ t * ∫ x in B, |ρ x| ∂μ + (1 - t) * ∫ x in B, |ρ x| ∂μ := add_le_add le_rfl hcomb
    _ = ∫ x in B, |ρ x| ∂μ := by ring

/-- **Bathtub existence** (Lemma 6.2, `top.tex:1187–1202`): for any integrable $\rho$ on a finite
atomless measure space $(E, \mu)$ and $t \in (0, 1]$, there exists a measurable subset $B
\subseteq \{x \mid \rho(x) \ne 0\}$ with $\mu(B) = t \mu(\{x \mid \rho(x) \ne 0\})$ solving
both `(6.3)` and `(6.2)`. -/
theorem exists_isMaxDescentDirection_eq_measure {E : Type*} [MeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] [IsAtomless μ]
    {ρ : E → ℝ} (hρ : Integrable ρ μ) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ B : Set E, MeasurableSet B ∧ B ⊆ descentSupport ρ ∧
      μ.real B = t * μ.real (descentSupport ρ) ∧
      IsMaxDescentDirection μ ρ t B ∧ IsDescentDirection μ ρ t B := by
  let R := descentSupport ρ
  have hρ_aem : AEMeasurable ρ μ := hρ.aestronglyMeasurable.aemeasurable
  have hR_nm := nullMeasurableSet_descentSupport hρ_aem
  by_cases hR0 : μ R = 0
  · refine ⟨∅, MeasurableSet.empty, empty_subset R, ?_, ?_, ?_⟩
    · simp [R, measureReal_def, hR0]
    · refine ⟨empty_subset R, nullMeasurableSet_empty, by simp [R, measureReal_def, hR0], ?_⟩
      intro D' hD'_sub _ _
      rw [setIntegral_measure_zero _ (measure_mono_null hD'_sub hR0),
        setIntegral_measure_zero _ measure_empty]
    · have hae_zero : ∀ᵐ x ∂μ, ρ x = 0 := ae_iff.mpr (by simpa [R, descentSupport] using hR0)
      have hint_zero : ∫ x, |ρ x| ∂μ = 0 :=
        integral_eq_zero_of_ae (hae_zero.mono fun x hx ↦ by simp [hx])
      refine ⟨empty_subset R, nullMeasurableSet_empty, ?_, by simp [R, measureReal_def, hR0]⟩
      simp [hint_zero]
  · have hR_pos : 0 < μ R := pos_iff_ne_zero.mpr hR0
    have hR_real_pos : 0 < μ.real R := ENNReal.toReal_pos hR0 (measure_ne_top μ R)
    rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · obtain ⟨B, hB_sub, hB_meas, hB_ae⟩ := hR_nm.exists_measurable_subset_ae_eq
      have hB_real : μ.real B = 1 * μ.real R := by
        simpa [measureReal_def] using congrArg ENNReal.toReal (measure_congr hB_ae)
      refine ⟨B, hB_meas, hB_sub, hB_real, ?_, ?_⟩
      · refine ⟨hB_sub, hB_meas.nullMeasurableSet, hB_real.le, fun D' hD'_sub _ _ ↦ ?_⟩
        rw [setIntegral_congr_set hB_ae]
        exact setIntegral_mono_set hρ.abs.integrableOn (Eventually.of_forall fun _ ↦ abs_nonneg _)
          (ae_subset.mpr (by rw [sdiff_eq_empty.mpr hD'_sub, measure_empty]))
      · refine ⟨hB_sub, hB_meas.nullMeasurableSet, ?_, hB_real.le⟩
        rw [one_mul, setIntegral_congr_set hB_ae, setIntegral_abs_descentSupport]
    · let m : ℝ≥0∞ := ENNReal.ofReal (t * μ.real R)
      let S : Set ℝ := {s : ℝ | m ≤ μ {x ∈ R | s ≤ |ρ x|}}
      obtain ⟨s₁, _, hs₁⟩ := exists_pos_threshold_measure_le hR_pos ht_lt
      have hS_ne : S.Nonempty := ⟨s₁, hs₁⟩
      have hS_bdd : BddAbove S := threshold_set_bddAbove hρ hR_real_pos ht.1
      have hbounds := measure_support_inter_bounds_at_sSup hρ_aem hS_ne hS_bdd
      obtain ⟨B, U_gt, hB_meas, _, _, hUgt_ae, hUgt_sub_B, hB_sub, hB_eq⟩ :=
        exists_measurable_between_threshold hρ_aem hbounds.1 hbounds.2
      have hB_real : μ.real B = t * μ.real R := by
        rw [measureReal_def, hB_eq, ENNReal.toReal_ofReal (mul_nonneg ht.1.le measureReal_nonneg)]
      exact ⟨B, hB_meas, hB_sub.trans fun _ hx ↦ hx.1, hB_real,
        isMaxDescentDirection_of_between hρ hB_meas hUgt_ae hUgt_sub_B hB_sub hB_real,
        isDescentDirection_of_between hρ ht hB_meas hUgt_ae hUgt_sub_B hB_sub hB_real⟩

/-- Every solution of the maximal-mass direction-selection problem `(6.3)` satisfies the
descent-direction condition `(6.2)` (Lemma 6.2, `top.tex:1187–1202`). -/
theorem isDescentDirection_of_isMaxDescentDirection {E : Type*} [MeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] [IsAtomless μ]
    {ρ : E → ℝ} (hρ : Integrable ρ μ) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    {D : Set E} (hD : IsMaxDescentDirection μ ρ t D) :
    IsDescentDirection μ ρ t D := by
  obtain ⟨B, hB_meas, hB_sub, hB_real, _, hB_desc⟩ :=
    exists_isMaxDescentDirection_eq_measure hρ ht
  have hle_B : ∫ x in B, |ρ x| ∂μ ≤ ∫ x in D, |ρ x| ∂μ :=
    hD.2.2.2 B hB_sub hB_meas.nullMeasurableSet hB_real.le
  exact ⟨hD.1, hD.2.1, hB_desc.2.2.1.trans hle_B, hD.2.2.1⟩

/-- Direct existence of a set satisfying the descent-direction condition `(6.2)`
(Lemma 6.2, `top.tex:1187–1202`). -/
theorem exists_isDescentDirection {E : Type*} [MeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] [IsAtomless μ]
    {ρ : E → ℝ} (hρ : Integrable ρ μ) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ D : Set E, IsDescentDirection μ ρ t D := by
  obtain ⟨B, _, _, _, _, hB⟩ := exists_isMaxDescentDirection_eq_measure hρ ht
  exact ⟨B, hB⟩

/-- Canonical measurable choice solving `(6.3)` and `(6.2)` with exact measure
$t \mu(\{x \mid \rho(x) \ne 0\})$. -/
def maxDescentSet {E : Type*} [MeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] [IsAtomless μ]
    {ρ : E → ℝ} (hρ : Integrable ρ μ) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) : Set E :=
  Classical.choose (exists_isMaxDescentDirection_eq_measure hρ ht)

/-- Measurability of `maxDescentSet`. -/
theorem maxDescentSet_measurable {E : Type*} [MeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] [IsAtomless μ]
    {ρ : E → ℝ} (hρ : Integrable ρ μ) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    MeasurableSet (maxDescentSet hρ ht) :=
  (Classical.choose_spec (exists_isMaxDescentDirection_eq_measure hρ ht)).1

/-- Inclusion `maxDescentSet hρ ht ⊆ descentSupport ρ`. -/
theorem maxDescentSet_subset {E : Type*} [MeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] [IsAtomless μ]
    {ρ : E → ℝ} (hρ : Integrable ρ μ) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    maxDescentSet hρ ht ⊆ descentSupport ρ :=
  (Classical.choose_spec (exists_isMaxDescentDirection_eq_measure hρ ht)).2.1

/-- Exact measure identity `μ.real (maxDescentSet hρ ht) = t * μ.real (descentSupport ρ)`. -/
theorem maxDescentSet_measureReal {E : Type*} [MeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] [IsAtomless μ]
    {ρ : E → ℝ} (hρ : Integrable ρ μ) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    μ.real (maxDescentSet hρ ht) = t * μ.real (descentSupport ρ) :=
  (Classical.choose_spec (exists_isMaxDescentDirection_eq_measure hρ ht)).2.2.1

/-- Optimality of `maxDescentSet` for `(6.3)`. -/
theorem maxDescentSet_isMax {E : Type*} [MeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] [IsAtomless μ]
    {ρ : E → ℝ} (hρ : Integrable ρ μ) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    IsMaxDescentDirection μ ρ t (maxDescentSet hρ ht) :=
  (Classical.choose_spec (exists_isMaxDescentDirection_eq_measure hρ ht)).2.2.2.1

/-- Feasibility of `maxDescentSet` for `(6.2)`. -/
theorem maxDescentSet_isDescent {E : Type*} [MeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] [IsAtomless μ]
    {ρ : E → ℝ} (hρ : Integrable ρ μ) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    IsDescentDirection μ ρ t (maxDescentSet hρ ht) :=
  (Classical.choose_spec (exists_isMaxDescentDirection_eq_measure hρ ht)).2.2.2.2

/-- Domain specialization of `exists_isMaxDescentDirection_eq_measure` for a finite-measure
Lebesgue set $\Omega \subset \mathbb{R}^d$ ($d \ge 1$). -/
theorem exists_isMaxDescentDirection_domain {d : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsFiniteLebesgueSet Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : Integrable ρ (volume.restrict Ω))
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ B : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet B ∧ B ⊆ descentSupport ρ ∧
      (volume.restrict Ω).real B = t * (volume.restrict Ω).real (descentSupport ρ) ∧
      IsMaxDescentDirection (volume.restrict Ω) ρ t B ∧
      IsDescentDirection (volume.restrict Ω) ρ t B := by
  have : IsFiniteMeasure (volume.restrict Ω) := hΩ.isFiniteMeasure_restrict
  have : IsAtomless (volume.restrict Ω) := isAtomless_volume_restrict hΩ.nullMeasurable
  exact exists_isMaxDescentDirection_eq_measure hρ ht

/-- Domain specialization of `isDescentDirection_of_isMaxDescentDirection` for a finite-measure
Lebesgue set $\Omega \subset \mathbb{R}^d$ ($d \ge 1$). -/
theorem isDescentDirection_of_isMaxDescentDirection_domain {d : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsFiniteLebesgueSet Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : Integrable ρ (volume.restrict Ω))
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsMaxDescentDirection (volume.restrict Ω) ρ t D) :
    IsDescentDirection (volume.restrict Ω) ρ t D := by
  have : IsFiniteMeasure (volume.restrict Ω) := hΩ.isFiniteMeasure_restrict
  have : IsAtomless (volume.restrict Ω) := isAtomless_volume_restrict hΩ.nullMeasurable
  exact isDescentDirection_of_isMaxDescentDirection hρ ht hD

end BathtubExistence

section DescentAndObstruction

/-- Descent integral identity and bound (Lemma 6.3, `top.tex:1260–1266`): when $\rho \le 0$ a.e.
and $D$ satisfies `(6.2)`, $\int |\chi_{A \triangle D} - \chi_A| \rho\,d\mu =
-\int_D |\rho|\,d\mu \le -t \int |\rho|\,d\mu$ (stated without unused finiteness, integrability,
$A$-measurability, or $t$-interval hypotheses). -/
theorem lem_diffchi_rho {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {ρ : E → ℝ} (hρ_nonpos : ∀ᵐ x ∂μ, ρ x ≤ 0) (A : Set E) {t : ℝ} {D : Set E}
    (hD : IsDescentDirection μ ρ t D) :
    (∫ x, |charFun (A ∆ D) x - charFun A x| * ρ x ∂μ = - ∫ x in D, |ρ x| ∂μ) ∧
    (∫ x, |charFun (A ∆ D) x - charFun A x| * ρ x ∂μ ≤ - t * ∫ x, |ρ x| ∂μ) := by
  have h1 : ∫ x, |charFun (A ∆ D) x - charFun A x| * ρ x ∂μ = - ∫ x in D, |ρ x| ∂μ := by
    have hchar : ∀ x, |charFun (A ∆ D) x - charFun A x| = charFun D x := fun x ↦ by
      rw [abs_charFun_sub, show (A ∆ D) ∆ A = D by ext y; simp only [mem_symmDiff]; tauto]
    simp_rw [hchar]
    rw [← setIntegral_eq_integral_charFun_mul hD.2.1 ρ, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hρ_nonpos] with x hx
    rw [abs_of_nonpos hx, neg_neg]
  exact ⟨h1, h1.le.trans (by linarith [hD.2.2.1])⟩

/-- Constant-residual threshold obstruction (Remark 6.1, `top.tex:1148–1183`): if $\rho$ equals
a constant $c$ on $\Omega$, then every threshold set $\{x \in \Omega \mid t \le |\rho(x)|\}$
collapses to $\Omega$ when $t \le |c|$ and to $\emptyset$ when $|c| < t$. -/
theorem thresholdSet_const_obstruction {E : Type*} {Ω : Set E} {ρ : E → ℝ} {c : ℝ}
    (hconst : ∀ x ∈ Ω, ρ x = c) (t : ℝ) :
    (t ≤ |c| → {x ∈ Ω | t ≤ |ρ x|} = Ω) ∧ (|c| < t → {x ∈ Ω | t ≤ |ρ x|} = ∅) := by
  refine ⟨fun htc ↦ ?_, fun hct ↦ ?_⟩
  · ext x
    simp only [mem_ofPred_eq]
    exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, by simpa [hconst x hx] using htc⟩⟩
  · ext x
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
    intro hx
    simpa [hconst x hx] using hct

end DescentAndObstruction

end Papers.arxiv_2211_12246

end

end
