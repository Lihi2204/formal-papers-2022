module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daisuke Takeuchi, Shun Watanabe, "Tight
   Exponential Strong Converse for Source Coding Problem With Encoded Side Information",
   arXiv:2209.10275, https://arxiv.org/abs/2209.10275, DOI:
   https://doi.org/10.1109/tit.2025.3529612. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_10275.Defs

/-!
# WAK Network Strong Converse: Change-of-Measure Identity and Single-Letterization

Gu–Effros / Tyagi–Watanabe change-of-measure KL identity and single-letterization bounds
for block distributions under a side-information encoder $g : Y^n \to \mathrm{Fin}\,M_2$.

## Main declarations

- `Papers.arxiv_2209_10275.condEventPMF`,
  `Papers.arxiv_2209_10275.condEventPMF_apply_toReal`,
  `Papers.arxiv_2209_10275.condEventPMF_support`,
  `Papers.arxiv_2209_10275.klDivBase2_condEventPMF_eq`: change-of-measure identity
  $D(P_{\tilde{X}^n \tilde{Y}^n} \Vert P_{X^n Y^n}) = -\log_2 P_0(E)$.
- `Papers.arxiv_2209_10275.shannonEntropyRVReal_comp_inj`,
  `Papers.arxiv_2209_10275.condEntropyRVReal_comp_right_inj`: invariance of discrete
  Shannon and conditional entropy under injective relabeling.
- `Papers.arxiv_2209_10275.exists_singleLetter_of_joint_sideInfo`: Tyagi–Watanabe
  single-letterization under a side-information encoder $g : Y^n \to \mathrm{Fin}\,M_2$.

## Source correspondence

- `main.tex` (`arXiv:2209.10275`, Section V-B and Section VI):
  - Eq. (42) (`main.tex:831–832`): `condEventPMF`, `klDivBase2_condEventPMF_eq`.
  - Eqs. (43), (44), (48), (53) (`main.tex:837–903`):
    `exists_singleLetter_of_joint_sideInfo`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal PMF Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2209_10275

/-! ### Change-of-measure conditioned distribution and KL identity -/

section ChangeOfMeasure

/-- Conditioned probability mass function $P_{\tilde{\Omega}}(\omega) =
\frac{P_0(\omega)}{P_0(E)} \mathbf{1}[\omega \in E]$ on a finite event `E` with `0 < P₀(E)`. -/
def condEventPMF {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P₀ : PMF Ω) (E : Finset Ω) (hE : 0 < ∑ ω ∈ E, (P₀ ω).toReal) : PMF Ω :=
  PMF.ofFintype
    (fun ω ↦ ENNReal.ofReal (if ω ∈ E then (P₀ ω).toReal / (∑ z ∈ E, (P₀ z).toReal) else 0))
    (by
      have hnonneg : ∀ ω : Ω,
          0 ≤ if ω ∈ E then (P₀ ω).toReal / (∑ z ∈ E, (P₀ z).toReal) else 0 := fun ω ↦ by
        split_ifs <;> positivity
      rw [← ENNReal.ofReal_sum_of_nonneg fun ω _ ↦ hnonneg ω]
      have hsum : (∑ ω : Ω, if ω ∈ E then (P₀ ω).toReal / (∑ z ∈ E, (P₀ z).toReal) else 0) = 1 := by
        rw [← Finset.sum_filter]
        have hfilt : (Finset.univ.filter fun ω : Ω ↦ ω ∈ E) = E := by ext ω; simp
        rw [hfilt, ← Finset.sum_div, div_self hE.ne']
      rw [hsum, ENNReal.ofReal_one])

/-- Real-valued probability masses of `condEventPMF`. -/
lemma condEventPMF_apply_toReal {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P₀ : PMF Ω) (E : Finset Ω) (hE : 0 < ∑ ω ∈ E, (P₀ ω).toReal) (ω : Ω) :
    (condEventPMF P₀ E hE ω).toReal =
      if ω ∈ E then (P₀ ω).toReal / (∑ z ∈ E, (P₀ z).toReal) else 0 := by
  rw [condEventPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal]
  split_ifs <;> positivity

/-- Every outcome in the support of `condEventPMF P₀ E hE` belongs to `E` and has `P₀ ω ≠ 0`. -/
lemma condEventPMF_support {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P₀ : PMF Ω) (E : Finset Ω) (hE : 0 < ∑ ω ∈ E, (P₀ ω).toReal) {ω : Ω}
    (hω : condEventPMF P₀ E hE ω ≠ 0) :
    ω ∈ E ∧ P₀ ω ≠ 0 := by
  have hpos : 0 < (condEventPMF P₀ E hE ω).toReal :=
    ENNReal.toReal_pos hω (PMF.apply_ne_top _ _)
  rw [condEventPMF_apply_toReal] at hpos
  split_ifs at hpos with hmem
  · refine ⟨hmem, fun hp0 ↦ ?_⟩
    simp [hp0] at hpos
  · simp at hpos

/-- Change-of-measure KL identity (Eq. (42), `main.tex:831–832`):
$D(P_{\tilde{\Omega}} \Vert P_0) = -\log_2 P_0(E)$. -/
theorem klDivBase2_condEventPMF_eq {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P₀ : PMF Ω) (E : Finset Ω) (hE : 0 < ∑ ω ∈ E, (P₀ ω).toReal) :
    klDivBase2 (condEventPMF P₀ E hE) P₀ = -Real.logb 2 (∑ z ∈ E, (P₀ z).toReal) := by
  rw [klDivBase2_eq_sum]
  have hterm : ∀ ω : Ω,
      (condEventPMF P₀ E hE ω).toReal *
        Real.logb 2 ((condEventPMF P₀ E hE ω).toReal / (P₀ ω).toReal) =
      if ω ∈ E then
        ((P₀ ω).toReal / (∑ z ∈ E, (P₀ z).toReal)) * (-Real.logb 2 (∑ z ∈ E, (P₀ z).toReal))
      else 0 := fun ω ↦ by
    rw [condEventPMF_apply_toReal]
    split_ifs with hmem
    · rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := P₀ ω)) with hp0 | hp_pos
      · simp [← hp0]
      · have hdiv : ((P₀ ω).toReal / (∑ z ∈ E, (P₀ z).toReal)) / (P₀ ω).toReal =
            (∑ z ∈ E, (P₀ z).toReal)⁻¹ := by
          field_simp [hp_pos.ne', hE.ne']
        rw [hdiv, Real.logb_inv]
    · simp
  simp_rw [hterm, ← Finset.sum_filter]
  have hfilt : (Finset.univ.filter fun ω : Ω ↦ ω ∈ E) = E := by ext ω; simp
  rw [hfilt, ← Finset.sum_mul, ← Finset.sum_div, div_self hE.ne', one_mul]

end ChangeOfMeasure

/-! ### Convexity of KL divergence and chain-rule helpers -/

section SingleLetterHelpers

private lemma discreteKLDiv_convex_avg {ι Ω : Type*} [Fintype ι] [Fintype Ω]
    {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card ι = n) (Q : ι → PMF Ω) (P : PMF Ω)
    (hsupp : ∀ (j : ι) (ω : Ω), Q j ω ≠ 0 → P ω ≠ 0) :
    discreteKLDiv (fun ω ↦ (∑ j : ι, (Q j ω).toReal) / (n : ℝ)) (fun ω ↦ (P ω).toReal) ≤
      (∑ j : ι, discreteKLDiv (fun ω ↦ (Q j ω).toReal) (fun ω ↦ (P ω).toReal)) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  simp_rw [discreteKLDiv_eq_sum]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := P ω)) with hp0 | hp_pos
  · have hq0 : ∀ j : ι, (Q j ω).toReal = 0 := fun j ↦ by
      by_contra hq
      have hqne : Q j ω ≠ 0 := fun h ↦ hq (by simp [h])
      have hpne : P ω ≠ 0 := hsupp j ω hqne
      exact hpne
        ((ENNReal.toReal_eq_zero_iff _).mp hp0.symm |>.resolve_right (PMF.apply_ne_top P ω))
    simp [← hp0, hq0]
  · have hconv := Real.convexOn_mul_log.map_sum_le
      (t := Finset.univ) (w := fun _ : ι ↦ (n : ℝ)⁻¹)
      (p := fun j : ι ↦ (Q j ω).toReal / (P ω).toReal)
      (fun _ _ ↦ inv_nonneg.mpr hn_pos.le)
      (by simp [hcard, mul_inv_cancel₀ hn_pos.ne'])
      (fun _ _ ↦ Set.mem_Ici.mpr (div_nonneg ENNReal.toReal_nonneg hp_pos.le))
    simp only [smul_eq_mul] at hconv
    have hmul := mul_le_mul_of_nonneg_left hconv hp_pos.le
    have h_lhs : (P ω).toReal * ((∑ j : ι, (n : ℝ)⁻¹ * ((Q j ω).toReal / (P ω).toReal)) *
        Real.log (∑ j : ι, (n : ℝ)⁻¹ * ((Q j ω).toReal / (P ω).toReal))) =
        ((∑ j : ι, (Q j ω).toReal) / (n : ℝ)) *
          Real.log (((∑ j : ι, (Q j ω).toReal) / (n : ℝ)) / (P ω).toReal) := by
      have harg : (∑ j : ι, (n : ℝ)⁻¹ * ((Q j ω).toReal / (P ω).toReal)) =
          ((∑ j : ι, (Q j ω).toReal) / (n : ℝ)) / (P ω).toReal := by
        simp only [div_eq_mul_inv, ← Finset.mul_sum, ← Finset.sum_mul]
        ring
      rw [harg]
      field_simp [hp_pos.ne', hn_pos.ne']
    have h_rhs : (P ω).toReal *
        (∑ j : ι, (n : ℝ)⁻¹ * (((Q j ω).toReal / (P ω).toReal) *
          Real.log ((Q j ω).toReal / (P ω).toReal))) =
        (∑ j : ι, (Q j ω).toReal * Real.log ((Q j ω).toReal / (P ω).toReal)) / (n : ℝ) := by
      rw [Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      field_simp [hp_pos.ne', hn_pos.ne']
    linarith

/-- Discrete Shannon entropy of a random variable is invariant under injective post-composition. -/
lemma shannonEntropyRVReal_comp_inj {Ω α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {μ : Measure Ω} {Y : Ω → α}
    (hY : AEMeasurable Y μ) {f : α → β} (hf : Function.Injective f) :
    shannonEntropyRVReal (f ∘ Y) μ = shannonEntropyRVReal Y μ := by
  classical
  rw [shannonEntropyRVReal_def, shannonEntropyRVReal_def, shannonEntropyReal_def,
    shannonEntropyReal_def]
  have hzero : ∀ b ∈ (Finset.univ : Finset β), b ∉ Finset.univ.image f →
      Real.negMulLog ((μ.map (f ∘ Y)).real {b}) = 0 := by
    intro b _ hb
    have hemp : (f ∘ Y) ⁻¹' {b} = ∅ := by
      ext ω
      simp only [Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false]
      intro hfb
      exact hb (Finset.mem_image.mpr ⟨Y ω, Finset.mem_univ _, hfb⟩)
    rw [Measure.real,
      Measure.map_apply_of_aemeasurable ((measurable_of_countable f).comp_aemeasurable hY)
        (measurableSet_singleton b), hemp, measure_empty, ENNReal.toReal_zero, Real.negMulLog_zero]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) hzero,
    Finset.sum_image (fun a₁ _ a₂ _ h ↦ hf h)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  have hpre : (f ∘ Y) ⁻¹' {f a} = Y ⁻¹' {a} := by
    ext ω; simp [hf.eq_iff]
  rw [Measure.real, Measure.real,
    Measure.map_apply_of_aemeasurable ((measurable_of_countable f).comp_aemeasurable hY)
      (measurableSet_singleton (f a)),
    Measure.map_apply_of_aemeasurable hY (measurableSet_singleton a), hpre]

/-- Conditional discrete Shannon entropy is invariant under injective relabeling of the
conditioning variable. -/
lemma condEntropyRVReal_comp_right_inj {Ω α β γ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → α} {Y : Ω → β}
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) {f : β → γ} (hf : Function.Injective f) :
    condEntropyRVReal X (f ∘ Y) μ = condEntropyRVReal X Y μ := by
  have hf' : Function.Injective (fun p : α × β ↦ (p.1, f p.2)) :=
    fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (hf h.2)
  have h1 : shannonEntropyRVReal (fun ω ↦ (X ω, (f ∘ Y) ω)) μ =
      shannonEntropyRVReal (fun ω ↦ (X ω, Y ω)) μ :=
    shannonEntropyRVReal_comp_inj (hX.prodMk hY) hf'
  have h2 : shannonEntropyRVReal (f ∘ Y) μ = shannonEntropyRVReal Y μ :=
    shannonEntropyRVReal_comp_inj hY hf
  have hprod1 := shannonEntropyRVReal_prod_eq_right hX
    ((measurable_of_countable f).comp_aemeasurable hY)
  have hprod2 := shannonEntropyRVReal_prod_eq_right hX hY
  linarith

private lemma condEntropyRVReal_swap_right {Ω α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) (hZ : AEMeasurable Z μ) :
    condEntropyRVReal X (fun ω ↦ (Z ω, Y ω)) μ = condEntropyRVReal X (fun ω ↦ (Y ω, Z ω)) μ :=
  condEntropyRVReal_comp_right_inj (f := Prod.swap) hX (hY.prodMk hZ) Prod.swap_injective

private lemma condEntropyRVReal_fst_pair_sub {Ω α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) (hZ : AEMeasurable Z μ) :
    condEntropyRVReal X (fun ω ↦ (Z ω, Y ω)) μ =
      condEntropyRVReal (fun ω ↦ (X ω, Y ω)) Z μ - condEntropyRVReal Y Z μ := by
  have hswap := condEntropyRVReal_swap_right hX hZ hY
  have hprod := condEntropyRVReal_prod_left hX hY hZ
  linarith

private lemma condEntropyRVReal_pi_fin {Ω W : Type*} [Fintype W] {n : ℕ} {α : Fin n → Type*}
    [∀ k, Fintype (α k)] [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSingletonClass (α k)]
    [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSingletonClass W]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : ∀ k : Fin n, Ω → α k}
    (hU : ∀ k, AEMeasurable (U k) P) {Z : Ω → W} (hZ : AEMeasurable Z P) :
    condEntropyRVReal (fun ω (k : Fin n) ↦ U k ω) Z P = ∑ k : Fin n,
      condEntropyRVReal (U k)
        (fun ω ↦ (Z ω, fun j : Fin k.val ↦ U ⟨j.val, j.isLt.trans k.isLt⟩ ω)) P := by
  induction n with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    have hconst : (fun ω (_ : Fin 0) ↦ U ‹_› ω) = fun _ ↦ default := by
      ext ω k; exact Fin.elim0 k
    rw [hconst, condEntropyRVReal_const_left _ hZ]
  | succ m ih =>
    let e : (∀ k : Fin (m + 1), α k) ≃ᵐ α (Fin.last m) × (∀ j : Fin m, α j.castSucc) :=
      ⟨(Fin.snocEquiv α).symm, Measurable.of_discrete, Measurable.of_discrete⟩
    obtain ⟨V, hV_eq⟩ : ∃ V : Ω → ∀ j : Fin m, α j.castSucc,
        V = fun ω (j : Fin m) ↦ U j.castSucc ω := ⟨_, rfl⟩
    have hV : AEMeasurable V P := by
      rw [hV_eq]; exact AEMeasurable.of_eval fun j : Fin m ↦ hU j.castSucc
    have hcomp : condEntropyRVReal (fun ω (k : Fin (m + 1)) ↦ U k ω) Z P =
        condEntropyRVReal (fun ω ↦ (U (Fin.last m) ω, V ω)) Z P := by
      have hfn : (fun ω ↦ (U (Fin.last m) ω, V ω)) =
          e ∘ fun ω (k : Fin (m + 1)) ↦ U k ω := by
        funext ω; rw [hV_eq]; ext1 <;> [rfl; (funext j; rfl)]
      rw [hfn, condEntropyRVReal_comp_equiv_left e (AEMeasurable.of_eval hU) hZ]
    have hih : condEntropyRVReal V Z P = ∑ j : Fin m,
        condEntropyRVReal (U j.castSucc)
          (fun ω ↦ (Z ω,
            fun i : Fin j.val ↦ U ⟨i.val, i.isLt.trans (Nat.lt_succ_of_lt j.isLt)⟩ ω)) P := by
      rw [hV_eq]; exact ih (fun j ↦ hU j.castSucc)
    rw [hcomp, condEntropyRVReal_prod_left (hU (Fin.last m)) hV hZ,
      hih, Fin.sum_univ_castSucc,
      ← (condEntropyRVReal_swap_right (hU (Fin.last m)) hV hZ), hV_eq]
    rfl

private def unifJointPMF {Z : Type*} {n : ℕ} (hn : 1 ≤ n) (Q : PMF Z) :
    PMF (Fin n × Z) :=
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  (PMF.uniformFintype (Fin n)).bind fun j ↦ Q.map fun z ↦ (j, z)

private lemma unif_bind_condEntropyRVReal {Z α : Type*} [Countable Z] [Fintype α]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] [MeasurableSpace α]
    [MeasurableSingletonClass α] {n : ℕ} (hn : 1 ≤ n) (Q : PMF Z) (f : Fin n → Z → α) :
    let _ : MeasurableSpace (Fin n) := ⊤
    have _ : MeasurableSingletonClass (Fin n) := ⟨fun _ ↦ trivial⟩
    condEntropyRVReal (fun ω : Fin n × Z ↦ f ω.1 ω.2) (fun ω ↦ ω.1)
      (unifJointPMF hn Q).toMeasure =
      (∑ j : Fin n, shannonEntropyRVReal (f j) Q.toMeasure) / (n : ℝ) := by
  classical
  let _ : MeasurableSpace (Fin n) := ⊤
  have _ : MeasurableSingletonClass (Fin n) := ⟨fun _ ↦ trivial⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let μ : Measure (Fin n × Z) := (unifJointPMF hn Q).toMeasure
  have hμ_prob : IsProbabilityMeasure μ := PMF.toMeasure.isProbabilityMeasure _
  have h_fst : shannonEntropyRVReal (fun ω : Fin n × Z ↦ ω.1) μ = Real.log n := by
    rw [shannonEntropyRVReal_def, shannonEntropyReal_def]
    have hfst_pmf : (unifJointPMF hn Q).map Prod.fst = PMF.uniformFintype (Fin n) := by
      dsimp only [unifJointPMF]
      rw [PMF.map_bind]
      simp_rw [PMF.map_comp]
      have hpure : ∀ j : Fin n, (Q.map (Prod.fst ∘ fun z ↦ (j, z))) = PMF.pure j := fun j ↦ by
        ext j'; simp [PMF.pure_apply, eq_comm]
      simp_rw [hpure]
      exact PMF.bind_pure (PMF.uniformFintype (Fin n))
    have hmap : ∀ j : Fin n, (μ.map Prod.fst).real {j} = (n : ℝ)⁻¹ := fun j ↦ by
      dsimp only [μ]
      rw [(unifJointPMF hn Q).toMeasure_map Prod.fst measurable_fst, hfst_pmf,
        Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton j),
        PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_fin]
    simp_rw [hmap, Real.negMulLog, Real.log_inv, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  have h_joint : shannonEntropyRVReal (fun ω : Fin n × Z ↦ (f ω.1 ω.2, ω.1)) μ =
      Real.log n + (∑ j : Fin n, shannonEntropyRVReal (f j) Q.toMeasure) / (n : ℝ) := by
    rw [shannonEntropyRVReal_def, shannonEntropyReal_def, Fintype.sum_prod_type_right]
    have hmap : ∀ (a : α) (j : Fin n),
        (μ.map fun ω : Fin n × Z ↦ (f ω.1 ω.2, ω.1)).real {(a, j)} =
          ((Q.map (f j)) a).toReal / (n : ℝ) := fun a j ↦ by
      dsimp only [μ]
      rw [(unifJointPMF hn Q).toMeasure_map _ (measurable_of_countable _),
        Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      dsimp only [unifJointPMF]
      rw [PMF.map_bind, PMF.bind_apply, tsum_eq_single j]
      · have hmap_j :
            (PMF.map (fun ω : Fin n × Z ↦ (f ω.1 ω.2, ω.1)) (Q.map fun z ↦ (j, z))) (a, j) =
              (Q.map (f j)) a := by
          rw [PMF.map_comp, PMF.map_apply, PMF.map_apply]
          simp
        rw [hmap_j, PMF.uniformFintype_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
          ENNReal.toReal_natCast, Fintype.card_fin, div_eq_mul_inv, mul_comm]
      · intro j' hj'
        have hzero :
            (PMF.map (fun ω : Fin n × Z ↦ (f ω.1 ω.2, ω.1)) (Q.map fun z ↦ (j', z))) (a, j) =
              0 := by
          rw [PMF.map_comp, PMF.map_apply, tsum_eq_zero_iff]
          intro z
          simp [Prod.mk.injEq, hj'.symm]
        simp only [hzero, mul_zero]
    simp_rw [hmap]
    have hsum_j : ∀ j : Fin n, (∑ a : α, Real.negMulLog (((Q.map (f j)) a).toReal / (n : ℝ))) =
        (Real.log n + shannonEntropyRVReal (f j) Q.toMeasure) / (n : ℝ) := fun j ↦ by
      rw [shannonEntropyRVReal_def, Q.toMeasure_map (f j) (measurable_of_countable _),
        shannonEntropyReal_toMeasure, pmfShannonEntropyReal_def]
      have hterm : ∀ a : α, Real.negMulLog (((Q.map (f j)) a).toReal / (n : ℝ)) =
          (((Q.map (f j)) a).toReal * Real.log n + Real.negMulLog ((Q.map (f j)) a).toReal) /
            (n : ℝ) := fun a ↦ by
        rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := (Q.map (f j)) a)) with hp0 | hp_pos
        · rw [← hp0]; simp
        · simp only [Real.negMulLog]
          rw [Real.log_div hp_pos.ne' hn_pos.ne']
          ring
      have hsum_one : ∑ a : α, ((Q.map (f j)) a).toReal = 1 := by
        rw [← ENNReal.toReal_sum (fun a _ ↦ PMF.apply_ne_top _ a),
          (tsum_eq_sum (L := SummationFilter.unconditional _) (f := fun a ↦ (Q.map (f j)) a)
            (fun a ha ↦ absurd (Finset.mem_univ a) ha)).symm,
          PMF.tsum_coe, ENNReal.toReal_one]
      simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul,
        hsum_one, one_mul]
    simp_rw [hsum_j, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  linarith [shannonEntropyRVReal_prod_eq_right (P := μ)
    (measurable_of_countable fun ω : Fin n × Z ↦ f ω.1 ω.2).aemeasurable
    (measurable_of_countable fun ω : Fin n × Z ↦ ω.1).aemeasurable]

private lemma jointEntropyBase2_map_eq_shannonEntropyRVReal {α β : Type*} [Countable α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    [MeasurableSingletonClass β] (P : PMF α) (f : α → β) :
    jointEntropyBase2 (P.map f) = shannonEntropyRVReal f P.toMeasure / Real.log 2 := by
  rw [jointEntropyBase2_def, pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def,
    ← shannonEntropyReal_toMeasure, (P.toMeasure_map f (measurable_of_countable f)).symm,
    shannonEntropyRVReal_def]

private lemma condEntropyBase2_map_eq_condEntropyRVReal {α β γ : Type*} [Countable α] [Fintype β]
    [Fintype γ] [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    [MeasurableSingletonClass β] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (P : PMF α) (f : α → β × γ) :
    condEntropyBase2 (P.map f) =
      condEntropyRVReal (fun a ↦ (f a).1) (fun a ↦ (f a).2) P.toMeasure / Real.log 2 := by
  rw [condEntropyBase2_eq_condEntropyReal_div_log_two,
    (P.toMeasure_map f (measurable_of_countable f)).symm, condEntropyRVReal_def]

end SingleLetterHelpers

/-! ### Tyagi–Watanabe single-letterization (`main.tex` Section V-B) -/

section SingleLetterization

/-- Tyagi–Watanabe single-letterization (Eqs. (44), (48), (53), Section V-B and Section VI):
given any `n ≥ 1`, any joint block distribution $Q \ll P_{XY}^{\otimes n}$ on $X^n \times Y^n$,
and any side-information encoder $g : Y^n \to \mathrm{Fin}\,M_2$ ($M_2 \ge 1$), there exists a
single-letter triple distribution $P_{\tilde{U}\tilde{X}\tilde{Y}}$ on
$\mathrm{Fin}\,m \times X \times Y$ satisfying $P_{\tilde{X}\tilde{Y}} \ll P_{XY}$ and the three
single-letter bounds. -/
theorem exists_singleLetter_of_joint_sideInfo {X Y : Type*} [Fintype X] [Fintype Y]
    {n M₂ : ℕ} (hn : 1 ≤ n) (hM₂ : 1 ≤ M₂) (P : PMF (X × Y))
    (Q : PMF ((Fin n → X) × (Fin n → Y)))
    (hsupp : ∀ z : (Fin n → X) × (Fin n → Y),
      Q z ≠ 0 → PMF.pi (fun _ : Fin n ↦ P) (fun i ↦ (z.1 i, z.2 i)) ≠ 0)
    (g : (Fin n → Y) → Fin M₂) :
    ∃ (m : ℕ) (PUXY : PMF (Fin m × X × Y)),
      0 < m ∧
      (∀ (x : X) (y : Y), (PUXY.map Prod.snd) (x, y) ≠ 0 → P (x, y) ≠ 0) ∧
      condEntropyBase2 (PUXY.map fun w ↦ (w.2.1, w.1)) ≤
        condEntropyBase2 (Q.map fun z ↦ (z.1, g z.2)) / (n : ℝ) ∧
      klDivBase2 (PUXY.map Prod.snd) P + condMutualInfoBase2 PUXY ≤
        klDivBase2 (Q.map fun z i ↦ (z.1 i, z.2 i)) (PMF.pi (fun _ : Fin n ↦ P)) / (n : ℝ) ∧
      klDivBase2 (PUXY.map Prod.snd) P + condMutualInfoBase2 PUXY +
        (jointMutualInfoBase2 (PUXY.map fun w ↦ (w.1, w.2.2)) - Real.logb 2 M₂ / (n : ℝ)) ≤
        klDivBase2 (Q.map fun z i ↦ (z.1 i, z.2 i)) (PMF.pi (fun _ : Fin n ↦ P)) / (n : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨z₀, hz₀⟩ := Q.support_nonempty
  have _ : Nonempty X := ⟨z₀.1 ⟨0, by omega⟩⟩
  have _ : Nonempty Y := ⟨z₀.2 ⟨0, by omega⟩⟩
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have _ : Nonempty (Fin M₂) := ⟨⟨0, by omega⟩⟩
  let Aux := Fin n × Fin M₂ × (Fin n → X) × (Fin n → Y)
  let m := Fintype.card Aux
  have hm_pos : 0 < m := Fintype.card_pos
  let e : Aux ≃ Fin m := Fintype.equivFin Aux
  let embed : Fin n → (Fin n → X) × (Fin n → Y) → Aux := fun j z ↦
    (j, g z.2,
      fun k ↦ if k < j then z.1 k else z₀.1 ⟨0, by omega⟩,
      fun k ↦ if k < j then z.2 k else z₀.2 ⟨0, by omega⟩)
  let PUXY : PMF (Fin m × X × Y) :=
    (unifJointPMF hn Q).map fun ω ↦ (e (embed ω.1 ω.2), ω.2.1 ω.1, ω.2.2 ω.1)
  let Qj : Fin n → PMF (X × Y) := fun j ↦ Q.map fun z ↦ (z.1 j, z.2 j)
  have hQj_supp : ∀ (j : Fin n) (a : X × Y), Qj j a ≠ 0 → P a ≠ 0 := by
    intro j a hqa
    dsimp only [Qj] at hqa
    rw [ne_eq, PMF.map_apply, tsum_eq_zero_iff] at hqa
    push Not at hqa
    obtain ⟨z, hz⟩ := hqa
    split_ifs at hz with ha
    · have hpi := hsupp z hz
      rw [ne_eq, PMF.pi_apply, Finset.prod_eq_zero_iff] at hpi
      push Not at hpi
      rw [ha]
      exact hpi j (Finset.mem_univ j)
    · exact absurd rfl hz
  have hPUXY_xy : ∀ a : X × Y, ((PUXY.map Prod.snd) a).toReal =
      (∑ j : Fin n, (Qj j a).toReal) / (n : ℝ) := fun a ↦ by
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun p _ ↦ by
        split_ifs <;> [exact PUXY.apply_ne_top p; exact ENNReal.zero_ne_top])]
    simp_rw [apply_ite ENNReal.toReal, ENNReal.toReal_zero]
    have hbind : ∀ w : Fin m × X × Y, (PUXY w).toReal =
        (∑ j : Fin n, (Q.map (fun z ↦ (e (embed j z), z.1 j, z.2 j)) w).toReal) / (n : ℝ) := by
      intro w
      dsimp only [PUXY, unifJointPMF]
      rw [PMF.map_bind, PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum fun _ _ ↦
          ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
      simp_rw [ENNReal.toReal_mul, PMF.uniformFintype_apply, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, Fintype.card_fin, ← Finset.mul_sum, inv_mul_eq_div, PMF.map_comp]
      rfl
    simp_rw [hbind]
    have hsplit : (∑ x : Fin m × X × Y,
        if a = x.2 then
          (∑ j : Fin n, (Q.map (fun z ↦ (e (embed j z), z.1 j, z.2 j)) x).toReal) / (n : ℝ)
        else 0) =
        (∑ j : Fin n, ∑ x : Fin m × X × Y,
          if a = x.2 then
            (Q.map (fun z ↦ (e (embed j z), z.1 j, z.2 j)) x).toReal
          else 0) / (n : ℝ) := by
      trans (∑ x : Fin m × X × Y,
        ∑ j : Fin n,
          if a = x.2 then
            (Q.map (fun z ↦ (e (embed j z), z.1 j, z.2 j)) x).toReal
          else 0) / (n : ℝ)
      · rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        split_ifs <;> simp
      · rw [Finset.sum_comm]
    rw [hsplit]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [Qj]
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun z _ ↦ by
        split_ifs <;> [exact Q.apply_ne_top z; exact ENNReal.zero_ne_top])]
    simp_rw [apply_ite ENNReal.toReal, ENNReal.toReal_zero]
    have hmap_x : ∀ x : Fin m × X × Y,
        (Q.map (fun z ↦ (e (embed j z), z.1 j, z.2 j)) x).toReal =
          ∑ z : (Fin n → X) × (Fin n → Y),
            if x = (e (embed j z), z.1 j, z.2 j) then (Q z).toReal else 0 := fun x ↦ by
      rw [PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum (fun z _ ↦ by
          split_ifs <;> [exact Q.apply_ne_top z; exact ENNReal.zero_ne_top])]
      simp_rw [apply_ite ENNReal.toReal, ENNReal.toReal_zero]
      congr 1
      funext z; split_ifs <;> rfl
    simp only [hmap_x]
    trans (∑ x : Fin m × X × Y, ∑ z : (Fin n → X) × (Fin n → Y),
        if a = x.2 ∧ x = (e (embed j z), z.1 j, z.2 j) then (Q z).toReal else 0)
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs with ha
      · refine Finset.sum_congr rfl fun z _ ↦ ?_
        split_ifs with hx <;> simp_all
      · simp [ha]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [Finset.sum_eq_single (e (embed j z), z.1 j, z.2 j)]
      · split_ifs with h1 <;> simp_all
      · intro x _ hx
        split_ifs with h1
        · exact absurd h1.2 hx
        · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
  have hPUXY_supp : ∀ (x : X) (y : Y), (PUXY.map Prod.snd) (x, y) ≠ 0 → P (x, y) ≠ 0 := by
    intro x y hxy
    have hpos : 0 < ((PUXY.map Prod.snd) (x, y)).toReal :=
      ENNReal.toReal_pos hxy (PMF.apply_ne_top _ _)
    rw [hPUXY_xy] at hpos
    have hsum_pos : 0 < ∑ j : Fin n, (Qj j (x, y)).toReal := by
      by_contra hle
      push Not at hle
      linarith [div_nonpos_of_nonpos_of_nonneg hle hn_pos.le]
    have hex : ∃ j : Fin n, 0 < (Qj j (x, y)).toReal := by
      by_contra hall
      push Not at hall
      have hnonpos : ∑ j : Fin n, (Qj j (x, y)).toReal ≤ 0 :=
        Finset.sum_nonpos fun j _ ↦ hall j
      linarith
    obtain ⟨j, hj_pos⟩ := hex
    exact hQj_supp j (x, y) (fun h0 ↦ hj_pos.ne' (by simp [h0]))
  have hkl_avg :
      klDivBase2 (PUXY.map Prod.snd) P ≤ (∑ j : Fin n, klDivBase2 (Qj j) P) / (n : ℝ) := by
    rw [klDivBase2_def]
    simp_rw [klDivBase2_def, ← Finset.sum_div, div_div, mul_comm (Real.log 2) (n : ℝ), ← div_div]
    refine div_le_div_of_nonneg_right ?_ hlog2_pos.le
    have hconv := discreteKLDiv_convex_avg hn (Fintype.card_fin n) Qj P hQj_supp
    convert hconv using 3 with a
    exact hPUXY_xy a
  have hkl_prod : klDivBase2 (Q.map fun z i ↦ (z.1 i, z.2 i)) (PMF.pi (fun _ : Fin n ↦ P)) +
      jointEntropyBase2 Q =
      ∑ j : Fin n, (klDivBase2 (Qj j) P + jointEntropyBase2 (Qj j)) := by
    let Q' : PMF (Fin n → X × Y) := Q.map fun z i ↦ (z.1 i, z.2 i)
    let eQ : ((Fin n → X) × (Fin n → Y)) ≃ (Fin n → X × Y) :=
      { toFun := fun z i ↦ (z.1 i, z.2 i)
        invFun := fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hQ'_apply : ∀ z : (Fin n → X) × (Fin n → Y), Q' (eQ z) = Q z := fun z ↦ by
      dsimp only [Q']
      rw [PMF.map_apply, tsum_eq_single z]
      · simp [eQ]
      · intro z' hz'
        simp only [ite_eq_right_iff]
        intro h
        exact absurd (eQ.injective h.symm) hz'
    have h_lhs : klDivBase2 Q' (PMF.pi (fun _ : Fin n ↦ P)) + jointEntropyBase2 Q =
        ∑ z : (Fin n → X) × (Fin n → Y),
          (Q z).toReal * (-Real.logb 2 (PMF.pi (fun _ : Fin n ↦ P) (eQ z)).toReal) := by
      rw [klDivBase2_eq_sum, jointEntropyBase2_def, pmfEntropyBase_def, Nat.cast_ofNat,
        ← pmfShannonEntropyReal_def, pmfShannonEntropyReal_def,
        ← eQ.sum_comp fun w ↦ (Q' w).toReal * Real.logb 2 ((Q' w).toReal /
          (PMF.pi (fun _ : Fin n ↦ P) w).toReal), Finset.sum_div,
        ← Finset.sum_add_distrib (s := Finset.univ)]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [hQ'_apply]
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := Q z)) with hq0 | hq_pos
      · simp [← hq0]
      · have hq_ne : Q z ≠ 0 := fun h ↦ hq_pos.ne' (by simp [h])
        have hpi_pos : 0 < (PMF.pi (fun _ : Fin n ↦ P) (eQ z)).toReal :=
          ENNReal.toReal_pos (hsupp z hq_ne) (PMF.apply_ne_top _ _)
        simp only [Real.negMulLog, Real.logb]
        rw [Real.log_div hq_pos.ne' hpi_pos.ne']
        ring
    have h_rhs : (∑ j : Fin n, (klDivBase2 (Qj j) P + jointEntropyBase2 (Qj j))) =
        ∑ j : Fin n, ∑ a : X × Y, (Qj j a).toReal * (-Real.logb 2 (P a).toReal) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [klDivBase2_eq_sum, jointEntropyBase2_def, pmfEntropyBase_def, Nat.cast_ofNat,
        ← pmfShannonEntropyReal_def, pmfShannonEntropyReal_def, Finset.sum_div,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := Qj j a)) with hq0 | hq_pos
      · simp [← hq0]
      · have hq_ne : Qj j a ≠ 0 := fun h ↦ hq_pos.ne' (by simp [h])
        have hp_pos : 0 < (P a).toReal :=
          ENNReal.toReal_pos (hQj_supp j a hq_ne) (PMF.apply_ne_top _ _)
        simp only [Real.negMulLog, Real.logb]
        rw [Real.log_div hq_pos.ne' hp_pos.ne']
        ring
    rw [h_lhs, h_rhs]
    have hlog_prod : ∀ z : (Fin n → X) × (Fin n → Y), Q z ≠ 0 →
        (-Real.logb 2 (PMF.pi (fun _ : Fin n ↦ P) (eQ z)).toReal) =
          ∑ j : Fin n, (-Real.logb 2 (P (z.1 j, z.2 j)).toReal) := fun z hz ↦ by
      rw [PMF.pi_apply, ENNReal.toReal_prod]
      have hne : ∀ j ∈ (Finset.univ : Finset (Fin n)), (P (z.1 j, z.2 j)).toReal ≠ 0 := by
        intro j _
        have hpi := hsupp z hz
        rw [ne_eq, PMF.pi_apply, Finset.prod_eq_zero_iff] at hpi
        push Not at hpi
        exact (ENNReal.toReal_pos (hpi j (Finset.mem_univ j)) (PMF.apply_ne_top _ _)).ne'
      simp only [Real.logb, Real.log_prod hne, eQ, Equiv.coe_fn_mk, ← Finset.sum_div,
        Finset.sum_neg_distrib]
    trans (∑ z : (Fin n → X) × (Fin n → Y),
        ∑ j : Fin n, (Q z).toReal * (-Real.logb 2 (P (z.1 j, z.2 j)).toReal))
    · refine Finset.sum_congr rfl fun z _ ↦ ?_
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := Q z)) with hq0 | hq_pos
      · simp [← hq0]
      · rw [hlog_prod z (fun h ↦ hq_pos.ne' (by simp [h])), Finset.mul_sum]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hQj_apply : ∀ a : X × Y, (Qj j a).toReal =
          ∑ z : (Fin n → X) × (Fin n → Y), if a = (z.1 j, z.2 j) then (Q z).toReal else 0 := by
        intro a
        dsimp only [Qj]
        rw [PMF.map_apply, tsum_eq_sum (fun z hz ↦ absurd (Finset.mem_univ z) hz),
          ENNReal.toReal_sum (fun z _ ↦ by
            split_ifs <;> [exact Q.apply_ne_top z; exact ENNReal.zero_ne_top])]
        simp_rw [apply_ite ENNReal.toReal, ENNReal.toReal_zero]
        congr 1
        funext z; split_ifs <;> rfl
      simp only [hQj_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [Finset.sum_eq_single (z.1 j, z.2 j)]
      · simp
      · intro a _ ha; simp [ha]
      · intro h; exact absurd (Finset.mem_univ _) h
  -- Express conditional entropies via time-sharing measure μ
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace Y := ⊤
  let _ : MeasurableSpace (Fin m) := ⊤
  let _ : MeasurableSpace (Fin n) := ⊤
  let _ : MeasurableSpace (Fin M₂) := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass (Fin m) := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass (Fin n) := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass (Fin M₂) := ⟨fun _ ↦ trivial⟩
  obtain ⟨μ, hμ_eq⟩ : ∃ μ : Measure (Fin n × ((Fin n → X) × (Fin n → Y))),
      μ = (unifJointPMF hn Q).toMeasure := ⟨_, rfl⟩
  have hμ_prob : IsProbabilityMeasure μ := by
    rw [hμ_eq]; exact PMF.toMeasure.isProbabilityMeasure _
  have hPUXY_meas : PUXY.toMeasure =
      μ.map (fun ω : Fin n × ((Fin n → X) × (Fin n → Y)) ↦
        (e (embed ω.1 ω.2), ω.2.1 ω.1, ω.2.2 ω.1)) := by
    rw [hμ_eq]; exact ((unifJointPMF hn Q).toMeasure_map _ (measurable_of_countable _)).symm
  have h_joint_avg : (∑ j : Fin n, jointEntropyBase2 (Qj j)) / (n : ℝ) ≤
      jointEntropyBase2 (PUXY.map Prod.snd) := by
    have h1 : jointEntropyBase2 (PUXY.map Prod.snd) =
        shannonEntropyRVReal (fun ω : Fin n × ((Fin n → X) × (Fin n → Y)) ↦
          (ω.2.1 ω.1, ω.2.2 ω.1)) μ / Real.log 2 := by
      rw [jointEntropyBase2_def, pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def,
        ← shannonEntropyReal_toMeasure,
        (PUXY.toMeasure_map Prod.snd (measurable_of_countable _)).symm,
        hPUXY_meas, Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
        shannonEntropyRVReal_def]
      rfl
    have h2 : (∑ j : Fin n, jointEntropyBase2 (Qj j)) / (n : ℝ) =
        condEntropyRVReal (fun ω : Fin n × ((Fin n → X) × (Fin n → Y)) ↦ (ω.2.1 ω.1, ω.2.2 ω.1))
          (fun ω ↦ ω.1) μ / Real.log 2 := by
      rw [hμ_eq, unif_bind_condEntropyRVReal hn Q (fun j z ↦ (z.1 j, z.2 j)), div_div,
        mul_comm (n : ℝ) (Real.log 2), ← div_div]
      congr 1
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [Qj]
      rw [jointEntropyBase2_def, pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def,
        ← shannonEntropyReal_toMeasure, (Q.toMeasure_map _ (measurable_of_countable _)).symm,
        shannonEntropyRVReal_def]
    rw [h1, h2]
    exact div_le_div_of_nonneg_right
      (condEntropyRVReal_le_shannonEntropyRVReal
        (measurable_of_countable fun ω : Fin n × ((Fin n → X) × (Fin n → Y)) ↦
          (ω.2.1 ω.1, ω.2.2 ω.1)).aemeasurable
        (measurable_of_countable fun ω : Fin n × ((Fin n → X) × (Fin n → Y)) ↦ ω.1).aemeasurable)
      hlog2_pos.le
  have h_cond_avg : (∑ j : Fin n, condEntropyBase2 (Qj j)) / (n : ℝ) ≤
      condEntropyBase2 (PUXY.map Prod.snd) := by
    have h1 : condEntropyBase2 (PUXY.map Prod.snd) =
        condEntropyRVReal (fun ω : Fin n × ((Fin n → X) × (Fin n → Y)) ↦ ω.2.1 ω.1)
          (fun ω ↦ ω.2.2 ω.1) μ / Real.log 2 := by
      rw [condEntropyBase2_map_eq_condEntropyRVReal, condEntropyRVReal_def, hPUXY_meas,
        Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
      rfl
    have h2 : (∑ j : Fin n, condEntropyBase2 (Qj j)) / (n : ℝ) =
        condEntropyRVReal (fun ω : Fin n × ((Fin n → X) × (Fin n → Y)) ↦ ω.2.1 ω.1)
          (fun ω ↦ (ω.1, ω.2.2 ω.1)) μ / Real.log 2 := by
      have hdiff : condEntropyRVReal (fun ω : Fin n × ((Fin n → X) × (Fin n → Y)) ↦ ω.2.1 ω.1)
          (fun ω ↦ (ω.1, ω.2.2 ω.1)) μ =
          condEntropyRVReal (fun ω : Fin n × ((Fin n → X) × (Fin n → Y)) ↦ (ω.2.1 ω.1, ω.2.2 ω.1))
            (fun ω ↦ ω.1) μ -
          condEntropyRVReal (fun ω : Fin n × ((Fin n → X) × (Fin n → Y)) ↦ ω.2.2 ω.1)
            (fun ω ↦ ω.1) μ :=
        condEntropyRVReal_fst_pair_sub
          (measurable_of_countable
            fun ω : Fin n × ((Fin n → X) × (Fin n → Y)) ↦ ω.2.1 ω.1).aemeasurable
          (measurable_of_countable
            fun ω : Fin n × ((Fin n → X) × (Fin n → Y)) ↦ ω.2.2 ω.1).aemeasurable
          (measurable_of_countable
            fun ω : Fin n × ((Fin n → X) × (Fin n → Y)) ↦ ω.1).aemeasurable
      rw [hdiff, hμ_eq, unif_bind_condEntropyRVReal hn Q (fun j z ↦ (z.1 j, z.2 j)),
        unif_bind_condEntropyRVReal hn Q (fun j z ↦ z.2 j), ← sub_div, ← Finset.sum_sub_distrib,
        div_div, mul_comm (n : ℝ) (Real.log 2), ← div_div]
      congr 1
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [Qj]
      rw [condEntropyBase2_def, jointEntropyBase2_def, jointEntropyBase2_def,
        pmfEntropyBase_def, pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def,
        ← pmfShannonEntropyReal_def, ← shannonEntropyReal_toMeasure, ← shannonEntropyReal_toMeasure,
        ((Q.map fun z ↦ (z.1 j, z.2 j)).toMeasure_map Prod.snd measurable_snd).symm,
        (Q.toMeasure_map _ (measurable_of_countable _)).symm,
        Measure.map_map measurable_snd (measurable_of_countable _),
        shannonEntropyRVReal_def, shannonEntropyRVReal_def, sub_div]
      rfl
    rw [h1, h2]
    refine div_le_div_of_nonneg_right ?_ hlog2_pos.le
    obtain ⟨fy, hfy⟩ : ∃ fy : Fin n × ((Fin n → X) × (Fin n → Y)) → Y,
        fy = fun ω ↦ ω.2.2 ω.1 := ⟨_, rfl⟩
    have hfx : AEMeasurable
        (fun ω : Fin n × ((Fin n → X) × (Fin n → Y)) ↦ ω.2.1 ω.1) μ :=
      (measurable_of_countable _).aemeasurable
    have hzy : AEMeasurable
        (fun ω : Fin n × ((Fin n → X) × (Fin n → Y)) ↦ (ω.1, ω.2.2 ω.1)) μ :=
      (measurable_of_countable _).aemeasurable
    have hcomp_eq : condEntropyRVReal (fun ω : Fin n × ((Fin n → X) × (Fin n → Y)) ↦ ω.2.1 ω.1)
        (Prod.snd ∘ fun ω : Fin n × ((Fin n → X) × (Fin n → Y)) ↦ (ω.1, ω.2.2 ω.1)) μ =
        condEntropyRVReal (fun ω ↦ ω.2.1 ω.1) (fun ω ↦ ω.2.2 ω.1) μ := by
      congr 1
    rw [← hcomp_eq]
    exact condEntropyRVReal_le_comp_right hfx hzy measurable_snd
  -- Chain-rule bounds for H(X̃|Ũ), H(X̃|Ỹ,Ũ), H(X̃,Ỹ|Ũ)
  have h_HXU : condEntropyBase2 (PUXY.map fun w ↦ (w.2.1, w.1)) ≤
      condEntropyBase2 (Q.map fun z ↦ (z.1, g z.2)) / (n : ℝ) := by
    have h_lhs : condEntropyBase2 (PUXY.map fun w ↦ (w.2.1, w.1)) =
        (∑ j : Fin n, condEntropyRVReal (fun z : (Fin n → X) × (Fin n → Y) ↦ z.1 j)
          (fun z ↦ (g z.2, fun k : Fin j.val ↦
            (z.1 ⟨k.val, k.isLt.trans j.isLt⟩, z.2 ⟨k.val, k.isLt.trans j.isLt⟩))) Q.toMeasure) /
          ((n : ℝ) * Real.log 2) := by
      rw [condEntropyBase2_map_eq_condEntropyRVReal, condEntropyRVReal_def, hPUXY_meas,
        Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
      simp only [Function.comp_def]
      have h_eq1 : condEntropyReal
          (μ.map fun ω : Fin n × ((Fin n → X) × (Fin n → Y)) ↦ (ω.2.1 ω.1, e (embed ω.1 ω.2))) =
          condEntropyRVReal (fun ω : Fin n × ((Fin n → X) × (Fin n → Y)) ↦ ω.2.1 ω.1)
            (fun ω ↦ (ω.1, e (embed ω.1 ω.2))) μ := by
        have hcomp_s : (fun ω : Fin n × ((Fin n → X) × (Fin n → Y)) ↦ (ω.1, e (embed ω.1 ω.2))) =
            (fun u : Fin m ↦ ((e.symm u).1, u)) ∘
              (fun ω : Fin n × ((Fin n → X) × (Fin n → Y)) ↦ e (embed ω.1 ω.2)) := by
          funext ω; simp [embed]
        rw [hcomp_s, condEntropyRVReal_comp_right_inj
          (measurable_of_countable _).aemeasurable
          (measurable_of_countable _).aemeasurable
          (fun _ _ h ↦ (Prod.mk.inj h).2), condEntropyRVReal_def]
      rw [h_eq1]
      have hdiff : condEntropyRVReal (fun ω : Fin n × ((Fin n → X) × (Fin n → Y)) ↦ ω.2.1 ω.1)
          (fun ω ↦ (ω.1, e (embed ω.1 ω.2))) μ =
          condEntropyRVReal (fun ω : Fin n × ((Fin n → X) × (Fin n → Y)) ↦
            (ω.2.1 ω.1, e (embed ω.1 ω.2))) (fun ω ↦ ω.1) μ -
          condEntropyRVReal (fun ω : Fin n × ((Fin n → X) × (Fin n → Y)) ↦ e (embed ω.1 ω.2))
            (fun ω ↦ ω.1) μ :=
        condEntropyRVReal_fst_pair_sub
          (measurable_of_countable
            fun ω : Fin n × ((Fin n → X) × (Fin n → Y)) ↦ ω.2.1 ω.1).aemeasurable
          (measurable_of_countable
            fun ω : Fin n × ((Fin n → X) × (Fin n → Y)) ↦ e (embed ω.1 ω.2)).aemeasurable
          (measurable_of_countable
            fun ω : Fin n × ((Fin n → X) × (Fin n → Y)) ↦ ω.1).aemeasurable
      rw [hdiff, hμ_eq, unif_bind_condEntropyRVReal hn Q (fun j z ↦ (z.1 j, e (embed j z))),
        unif_bind_condEntropyRVReal hn Q (fun j z ↦ e (embed j z)), ← sub_div,
        ← Finset.sum_sub_distrib, div_div]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsub : shannonEntropyRVReal (fun z ↦ (z.1 j, e (embed j z))) Q.toMeasure -
          shannonEntropyRVReal (fun z ↦ e (embed j z)) Q.toMeasure =
          condEntropyRVReal (fun z ↦ z.1 j) (fun z ↦ e (embed j z)) Q.toMeasure := by
        linarith [shannonEntropyRVReal_prod_eq_right (P := Q.toMeasure)
          (measurable_of_countable fun z : (Fin n → X) × (Fin n → Y) ↦ z.1 j).aemeasurable
          (measurable_of_countable fun z : (Fin n → X) × (Fin n → Y) ↦ e (embed j z)).aemeasurable]
      rw [hsub]
      let φ : (Fin M₂ × (Fin j.val → X × Y)) → Aux := fun p ↦
        (j, p.1,
          fun k ↦ if hk : k < j then (p.2 ⟨k.val, hk⟩).1 else z₀.1 ⟨0, by omega⟩,
          fun k ↦ if hk : k < j then (p.2 ⟨k.val, hk⟩).2 else z₀.2 ⟨0, by omega⟩)
      have hφ_inj : Function.Injective (e ∘ φ) := e.injective.comp fun p₁ p₂ h ↦ by
        dsimp only [φ, Aux] at h
        have h1 := (Prod.mk.inj h).2
        refine Prod.ext (Prod.mk.inj h1).1 (funext fun ⟨k, hk⟩ ↦ ?_)
        have hx := congrFun (Prod.mk.inj (Prod.mk.inj h1).2).1 ⟨k, hk.trans j.isLt⟩
        have hy := congrFun (Prod.mk.inj (Prod.mk.inj h1).2).2 ⟨k, hk.trans j.isLt⟩
        simp only [Fin.lt_def, hk, ↓reduceDIte] at hx hy
        exact Prod.ext hx hy
      have hcomp_eq : (fun z : (Fin n → X) × (Fin n → Y) ↦ e (embed j z)) =
          (e ∘ φ) ∘ (fun z ↦ (g z.2, fun k : Fin j.val ↦
            (z.1 ⟨k.val, k.isLt.trans j.isLt⟩, z.2 ⟨k.val, k.isLt.trans j.isLt⟩))) := by
        funext z
        simp only [Function.comp_apply, φ, embed]
        congr 1
      rw [hcomp_eq]
      exact condEntropyRVReal_comp_right_inj
        (measurable_of_countable fun z : (Fin n → X) × (Fin n → Y) ↦ z.1 j).aemeasurable
        (measurable_of_countable _).aemeasurable hφ_inj
    have h_rhs : condEntropyBase2 (Q.map fun z ↦ (z.1, g z.2)) / (n : ℝ) =
        (∑ j : Fin n, condEntropyRVReal (fun z : (Fin n → X) × (Fin n → Y) ↦ z.1 j)
          (fun z ↦ (g z.2, fun k : Fin j.val ↦ z.1 ⟨k.val, k.isLt.trans j.isLt⟩)) Q.toMeasure) /
          ((n : ℝ) * Real.log 2) := by
      rw [condEntropyBase2_map_eq_condEntropyRVReal, div_div, mul_comm (Real.log 2) (n : ℝ)]
      congr 1
      exact condEntropyRVReal_pi_fin
        (fun k ↦ (measurable_of_countable fun z : (Fin n → X) × (Fin n → Y) ↦ z.1 k).aemeasurable)
        (measurable_of_countable fun z : (Fin n → X) × (Fin n → Y) ↦ g z.2).aemeasurable
    rw [h_lhs, h_rhs]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ ↦ ?_)
      (mul_pos hn_pos hlog2_pos).le
    have hproj : (fun z : (Fin n → X) × (Fin n → Y) ↦
          (g z.2, fun k : Fin j.val ↦ z.1 ⟨k.val, k.isLt.trans j.isLt⟩)) =
        (fun p : Fin M₂ × (Fin j.val → X × Y) ↦ (p.1, fun k ↦ (p.2 k).1)) ∘
          (fun z ↦ (g z.2, fun k : Fin j.val ↦
            (z.1 ⟨k.val, k.isLt.trans j.isLt⟩, z.2 ⟨k.val, k.isLt.trans j.isLt⟩))) := rfl
    rw [hproj]
    exact condEntropyRVReal_le_comp_right
      (measurable_of_countable fun z : (Fin n → X) × (Fin n → Y) ↦ z.1 j).aemeasurable
      (measurable_of_countable _).aemeasurable (measurable_of_countable _)
  have h_HXUY : condEntropyBase2 Q / (n : ℝ) ≤
      condEntropyBase2 (PUXY.map fun w ↦ (w.2.1, (w.1, w.2.2))) := by
    have h_rhs : condEntropyBase2 (PUXY.map fun w ↦ (w.2.1, (w.1, w.2.2))) =
        (∑ j : Fin n, condEntropyRVReal (fun z : (Fin n → X) × (Fin n → Y) ↦ z.1 j)
          (fun z ↦ (z.2 j, g z.2, fun k : Fin j.val ↦
            (z.1 ⟨k.val, k.isLt.trans j.isLt⟩, z.2 ⟨k.val, k.isLt.trans j.isLt⟩))) Q.toMeasure) /
          ((n : ℝ) * Real.log 2) := by
      rw [condEntropyBase2_map_eq_condEntropyRVReal, condEntropyRVReal_def, hPUXY_meas,
        Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
      simp only [Function.comp_def]
      have h_eq1 : condEntropyReal
          (μ.map fun ω : Fin n × ((Fin n → X) × (Fin n → Y)) ↦
            (ω.2.1 ω.1, (e (embed ω.1 ω.2), ω.2.2 ω.1))) =
          condEntropyRVReal (fun ω : Fin n × ((Fin n → X) × (Fin n → Y)) ↦ ω.2.1 ω.1)
            (fun ω ↦ (ω.1, (e (embed ω.1 ω.2), ω.2.2 ω.1))) μ := by
        have hcomp_s : (fun ω : Fin n × ((Fin n → X) × (Fin n → Y)) ↦
              (ω.1, (e (embed ω.1 ω.2), ω.2.2 ω.1))) =
            (fun p : Fin m × Y ↦ ((e.symm p.1).1, p)) ∘
              (fun ω : Fin n × ((Fin n → X) × (Fin n → Y)) ↦
                (e (embed ω.1 ω.2), ω.2.2 ω.1)) := by
          funext ω; simp [embed]
        rw [hcomp_s, condEntropyRVReal_comp_right_inj
          (measurable_of_countable _).aemeasurable
          (measurable_of_countable _).aemeasurable
          (fun _ _ h ↦ (Prod.mk.inj h).2), condEntropyRVReal_def]
      rw [h_eq1]
      have hdiff : condEntropyRVReal (fun ω : Fin n × ((Fin n → X) × (Fin n → Y)) ↦ ω.2.1 ω.1)
          (fun ω ↦ (ω.1, (e (embed ω.1 ω.2), ω.2.2 ω.1))) μ =
          condEntropyRVReal (fun ω : Fin n × ((Fin n → X) × (Fin n → Y)) ↦
            (ω.2.1 ω.1, (e (embed ω.1 ω.2), ω.2.2 ω.1))) (fun ω ↦ ω.1) μ -
          condEntropyRVReal (fun ω : Fin n × ((Fin n → X) × (Fin n → Y)) ↦
            (e (embed ω.1 ω.2), ω.2.2 ω.1)) (fun ω ↦ ω.1) μ :=
        condEntropyRVReal_fst_pair_sub
          (measurable_of_countable
            fun ω : Fin n × ((Fin n → X) × (Fin n → Y)) ↦ ω.2.1 ω.1).aemeasurable
          (measurable_of_countable
            fun ω : Fin n × ((Fin n → X) × (Fin n → Y)) ↦
              (e (embed ω.1 ω.2), ω.2.2 ω.1)).aemeasurable
          (measurable_of_countable
            fun ω : Fin n × ((Fin n → X) × (Fin n → Y)) ↦ ω.1).aemeasurable
      rw [hdiff, hμ_eq,
        unif_bind_condEntropyRVReal hn Q (fun j z ↦ (z.1 j, (e (embed j z), z.2 j))),
        unif_bind_condEntropyRVReal hn Q (fun j z ↦ (e (embed j z), z.2 j)), ← sub_div,
        ← Finset.sum_sub_distrib, div_div]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsub : shannonEntropyRVReal (fun z ↦ (z.1 j, (e (embed j z), z.2 j))) Q.toMeasure -
          shannonEntropyRVReal (fun z ↦ (e (embed j z), z.2 j)) Q.toMeasure =
          condEntropyRVReal (fun z ↦ z.1 j) (fun z ↦ (e (embed j z), z.2 j)) Q.toMeasure := by
        linarith [shannonEntropyRVReal_prod_eq_right (P := Q.toMeasure)
          (measurable_of_countable fun z : (Fin n → X) × (Fin n → Y) ↦ z.1 j).aemeasurable
          (measurable_of_countable fun z : (Fin n → X) × (Fin n → Y) ↦
            (e (embed j z), z.2 j)).aemeasurable]
      rw [hsub]
      let φ : (Y × Fin M₂ × (Fin j.val → X × Y)) → Fin m × Y := fun p ↦
        (e (j, p.2.1,
          fun k ↦ if hk : k < j then (p.2.2 ⟨k.val, hk⟩).1 else z₀.1 ⟨0, by omega⟩,
          fun k ↦ if hk : k < j then (p.2.2 ⟨k.val, hk⟩).2 else z₀.2 ⟨0, by omega⟩), p.1)
      have hφ_inj : Function.Injective φ := fun p₁ p₂ h ↦ by
        dsimp only [φ] at h
        have hinj := e.injective (Prod.mk.inj h).1
        dsimp only [Aux] at hinj
        have h1 := (Prod.mk.inj hinj).2
        refine Prod.ext (Prod.mk.inj h).2 (Prod.ext (Prod.mk.inj h1).1 (funext fun ⟨k, hk⟩ ↦ ?_))
        have hx := congrFun (Prod.mk.inj (Prod.mk.inj h1).2).1 ⟨k, hk.trans j.isLt⟩
        have hy := congrFun (Prod.mk.inj (Prod.mk.inj h1).2).2 ⟨k, hk.trans j.isLt⟩
        simp only [Fin.lt_def, hk, ↓reduceDIte] at hx hy
        exact Prod.ext hx hy
      have hcomp_eq : (fun z : (Fin n → X) × (Fin n → Y) ↦ (e (embed j z), z.2 j)) =
          φ ∘ (fun z ↦ (z.2 j, g z.2, fun k : Fin j.val ↦
            (z.1 ⟨k.val, k.isLt.trans j.isLt⟩, z.2 ⟨k.val, k.isLt.trans j.isLt⟩))) := by
        funext z
        simp only [Function.comp_apply, φ, embed]
        refine Prod.ext (congrArg e (Prod.ext rfl (Prod.ext rfl
          (Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_))))) rfl
        · by_cases hk : k < j <;> simp [hk]
        · by_cases hk : k < j <;> simp [hk]
      rw [hcomp_eq]
      exact condEntropyRVReal_comp_right_inj
        (measurable_of_countable fun z : (Fin n → X) × (Fin n → Y) ↦ z.1 j).aemeasurable
        (measurable_of_countable _).aemeasurable hφ_inj
    have h_lhs : condEntropyBase2 Q / (n : ℝ) =
        (∑ j : Fin n, condEntropyRVReal (fun z : (Fin n → X) × (Fin n → Y) ↦ z.1 j)
          (fun z ↦ (z.2, fun k : Fin j.val ↦ z.1 ⟨k.val, k.isLt.trans j.isLt⟩)) Q.toMeasure) /
          ((n : ℝ) * Real.log 2) := by
      have hQ_rv : condEntropyReal Q.toMeasure =
          condEntropyRVReal
            (fun z : (Fin n → X) × (Fin n → Y) ↦ z.1) (fun z ↦ z.2) Q.toMeasure := by
        rw [condEntropyRVReal_def]
        have hid : (fun z : (Fin n → X) × (Fin n → Y) ↦ (z.1, z.2)) = id := funext fun ⟨_, _⟩ ↦ rfl
        rw [hid, Measure.map_id]
      rw [condEntropyBase2_eq_condEntropyReal_div_log_two, hQ_rv, div_div,
        mul_comm (Real.log 2) (n : ℝ)]
      congr 1
      exact condEntropyRVReal_pi_fin
        (fun k ↦ (measurable_of_countable fun z : (Fin n → X) × (Fin n → Y) ↦ z.1 k).aemeasurable)
        (measurable_of_countable fun z : (Fin n → X) × (Fin n → Y) ↦ z.2).aemeasurable
    rw [h_lhs, h_rhs]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ ↦ ?_)
      (mul_pos hn_pos hlog2_pos).le
    have hproj : (fun z : (Fin n → X) × (Fin n → Y) ↦
          (z.2 j, g z.2, fun k : Fin j.val ↦
            (z.1 ⟨k.val, k.isLt.trans j.isLt⟩, z.2 ⟨k.val, k.isLt.trans j.isLt⟩))) =
        (fun p : (Fin n → Y) × (Fin j.val → X) ↦
          (p.1 j, g p.1, fun k : Fin j.val ↦ (p.2 k, p.1 ⟨k.val, k.isLt.trans j.isLt⟩))) ∘
          (fun z ↦ (z.2, fun k : Fin j.val ↦ z.1 ⟨k.val, k.isLt.trans j.isLt⟩)) := rfl
    rw [hproj]
    exact condEntropyRVReal_le_comp_right
      (measurable_of_countable fun z : (Fin n → X) × (Fin n → Y) ↦ z.1 j).aemeasurable
      (measurable_of_countable _).aemeasurable (measurable_of_countable _)
  have h_HXYU : (jointEntropyBase2 Q - Real.logb 2 M₂) / (n : ℝ) ≤
      condEntropyBase2 (PUXY.map fun w ↦ (w.2, w.1)) := by
    have h_rhs : condEntropyBase2 (PUXY.map fun w ↦ (w.2, w.1)) =
        condEntropyBase2 (Q.map fun z ↦ (z, g z.2)) / (n : ℝ) := by
      have h1 : condEntropyBase2 (PUXY.map fun w ↦ (w.2, w.1)) =
          (∑ j : Fin n, condEntropyRVReal (fun z : (Fin n → X) × (Fin n → Y) ↦ (z.1 j, z.2 j))
            (fun z ↦ (g z.2, fun k : Fin j.val ↦
              (z.1 ⟨k.val, k.isLt.trans j.isLt⟩, z.2 ⟨k.val, k.isLt.trans j.isLt⟩))) Q.toMeasure) /
            ((n : ℝ) * Real.log 2) := by
        rw [condEntropyBase2_map_eq_condEntropyRVReal, condEntropyRVReal_def, hPUXY_meas,
          Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
        simp only [Function.comp_def]
        have h_eq1 : condEntropyReal
            (μ.map fun ω : Fin n × ((Fin n → X) × (Fin n → Y)) ↦
              ((ω.2.1 ω.1, ω.2.2 ω.1), e (embed ω.1 ω.2))) =
            condEntropyRVReal (fun ω : Fin n × ((Fin n → X) × (Fin n → Y)) ↦
              (ω.2.1 ω.1, ω.2.2 ω.1))
              (fun ω ↦ (ω.1, e (embed ω.1 ω.2))) μ := by
          have hcomp_s : (fun ω : Fin n × ((Fin n → X) × (Fin n → Y)) ↦ (ω.1, e (embed ω.1 ω.2))) =
              (fun u : Fin m ↦ ((e.symm u).1, u)) ∘
                (fun ω : Fin n × ((Fin n → X) × (Fin n → Y)) ↦ e (embed ω.1 ω.2)) := by
            funext ω; simp [embed]
          rw [hcomp_s, condEntropyRVReal_comp_right_inj
            (measurable_of_countable _).aemeasurable
            (measurable_of_countable _).aemeasurable
            (fun _ _ h ↦ (Prod.mk.inj h).2), condEntropyRVReal_def]
        rw [h_eq1]
        have hdiff : condEntropyRVReal (fun ω : Fin n × ((Fin n → X) × (Fin n → Y)) ↦
              (ω.2.1 ω.1, ω.2.2 ω.1))
            (fun ω ↦ (ω.1, e (embed ω.1 ω.2))) μ =
            condEntropyRVReal (fun ω : Fin n × ((Fin n → X) × (Fin n → Y)) ↦
              ((ω.2.1 ω.1, ω.2.2 ω.1), e (embed ω.1 ω.2))) (fun ω ↦ ω.1) μ -
            condEntropyRVReal (fun ω : Fin n × ((Fin n → X) × (Fin n → Y)) ↦ e (embed ω.1 ω.2))
              (fun ω ↦ ω.1) μ :=
          condEntropyRVReal_fst_pair_sub
            (measurable_of_countable
              fun ω : Fin n × ((Fin n → X) × (Fin n → Y)) ↦ (ω.2.1 ω.1, ω.2.2 ω.1)).aemeasurable
            (measurable_of_countable
              fun ω : Fin n × ((Fin n → X) × (Fin n → Y)) ↦ e (embed ω.1 ω.2)).aemeasurable
            (measurable_of_countable
              fun ω : Fin n × ((Fin n → X) × (Fin n → Y)) ↦ ω.1).aemeasurable
        rw [hdiff, hμ_eq,
          unif_bind_condEntropyRVReal hn Q (fun j z ↦ ((z.1 j, z.2 j), e (embed j z))),
          unif_bind_condEntropyRVReal hn Q (fun j z ↦ e (embed j z)), ← sub_div,
          ← Finset.sum_sub_distrib, div_div]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hsub : shannonEntropyRVReal (fun z ↦ ((z.1 j, z.2 j), e (embed j z))) Q.toMeasure -
            shannonEntropyRVReal (fun z ↦ e (embed j z)) Q.toMeasure =
            condEntropyRVReal (fun z ↦ (z.1 j, z.2 j)) (fun z ↦ e (embed j z)) Q.toMeasure := by
          linarith [shannonEntropyRVReal_prod_eq_right (P := Q.toMeasure)
            (measurable_of_countable fun z : (Fin n → X) × (Fin n → Y) ↦
              (z.1 j, z.2 j)).aemeasurable
            (measurable_of_countable fun z : (Fin n → X) × (Fin n → Y) ↦
              e (embed j z)).aemeasurable]
        rw [hsub]
        let φ : (Fin M₂ × (Fin j.val → X × Y)) → Aux := fun p ↦
          (j, p.1,
            fun k ↦ if hk : k < j then (p.2 ⟨k.val, hk⟩).1 else z₀.1 ⟨0, by omega⟩,
            fun k ↦ if hk : k < j then (p.2 ⟨k.val, hk⟩).2 else z₀.2 ⟨0, by omega⟩)
        have hφ_inj : Function.Injective (e ∘ φ) := e.injective.comp fun p₁ p₂ h ↦ by
          dsimp only [φ, Aux] at h
          have h1 := (Prod.mk.inj h).2
          refine Prod.ext (Prod.mk.inj h1).1 (funext fun ⟨k, hk⟩ ↦ ?_)
          have hx := congrFun (Prod.mk.inj (Prod.mk.inj h1).2).1 ⟨k, hk.trans j.isLt⟩
          have hy := congrFun (Prod.mk.inj (Prod.mk.inj h1).2).2 ⟨k, hk.trans j.isLt⟩
          simp only [Fin.lt_def, hk, ↓reduceDIte] at hx hy
          exact Prod.ext hx hy
        have hcomp_eq : (fun z : (Fin n → X) × (Fin n → Y) ↦ e (embed j z)) =
            (e ∘ φ) ∘ (fun z ↦ (g z.2, fun k : Fin j.val ↦
              (z.1 ⟨k.val, k.isLt.trans j.isLt⟩, z.2 ⟨k.val, k.isLt.trans j.isLt⟩))) := by
          funext z
          simp only [Function.comp_apply, φ, embed]
          congr 1
        rw [hcomp_eq]
        exact condEntropyRVReal_comp_right_inj
          (measurable_of_countable fun z : (Fin n → X) × (Fin n → Y) ↦
            (z.1 j, z.2 j)).aemeasurable
          (measurable_of_countable _).aemeasurable hφ_inj
      have h2 : condEntropyBase2 (Q.map fun z ↦ (z, g z.2)) / (n : ℝ) =
          (∑ j : Fin n, condEntropyRVReal (fun z : (Fin n → X) × (Fin n → Y) ↦ (z.1 j, z.2 j))
            (fun z ↦ (g z.2, fun k : Fin j.val ↦
              (z.1 ⟨k.val, k.isLt.trans j.isLt⟩, z.2 ⟨k.val, k.isLt.trans j.isLt⟩))) Q.toMeasure) /
            ((n : ℝ) * Real.log 2) := by
        rw [condEntropyBase2_map_eq_condEntropyRVReal, div_div, mul_comm (Real.log 2) (n : ℝ)]
        congr 1
        dsimp only
        let eZ : ((Fin n → X) × (Fin n → Y)) ≃ (Fin n → X × Y) :=
          { toFun := fun z k ↦ (z.1 k, z.2 k)
            invFun := fun w ↦ (fun k ↦ (w k).1, fun k ↦ (w k).2)
            left_inv := fun ⟨_, _⟩ ↦ rfl
            right_inv := fun _ ↦ rfl }
        rw [← condEntropyRVReal_comp_equiv_left ⟨eZ, Measurable.of_discrete, Measurable.of_discrete⟩
          (measurable_of_countable fun z : (Fin n → X) × (Fin n → Y) ↦ z).aemeasurable
          (measurable_of_countable fun z : (Fin n → X) × (Fin n → Y) ↦ g z.2).aemeasurable]
        exact condEntropyRVReal_pi_fin
          (fun k ↦ (measurable_of_countable fun z : (Fin n → X) × (Fin n → Y) ↦
            (z.1 k, z.2 k)).aemeasurable)
          (measurable_of_countable fun z : (Fin n → X) × (Fin n → Y) ↦ g z.2).aemeasurable
      rw [h1, h2]
    rw [h_rhs]
    refine div_le_div_of_nonneg_right ?_ hn_pos.le
    have h_jg : jointEntropyBase2 (Q.map fun z ↦ (z, g z.2)) = jointEntropyBase2 Q := by
      rw [jointEntropyBase2_def, jointEntropyBase2_def, pmfEntropyBase_def, pmfEntropyBase_def,
        Nat.cast_ofNat, ← pmfShannonEntropyReal_def, ← pmfShannonEntropyReal_def,
        pmfShannonEntropyReal_def, pmfShannonEntropyReal_def]
      congr 1
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [Finset.sum_eq_single (g z.2)]
      · congr 2
        rw [PMF.map_apply, tsum_eq_single z]
        · simp
        · intro z' hz'
          simp [show (z, g z.2) ≠ (z', g z'.2) by intro h; exact hz' (Prod.mk.inj h).1.symm]
      · intro k _ hk
        have hzero : (Q.map fun z' ↦ (z', g z'.2)) (z, k) = 0 := by
          rw [PMF.map_apply, tsum_eq_zero_iff]
          intro z'
          simp [show (z, k) ≠ (z', g z'.2) by rintro ⟨rfl, rfl⟩; exact hk rfl]
        simp [hzero]
      · intro h; exact absurd (Finset.mem_univ (g z.2)) h
    have h_gm : jointEntropyBase2 ((Q.map fun z ↦ (z, g z.2)).map Prod.snd) ≤ Real.logb 2 M₂ := by
      have hle := jointEntropyBase2_le_logb_card ((Q.map fun z ↦ (z, g z.2)).map Prod.snd)
      simpa [Fintype.card_fin] using hle
    rw [condEntropyBase2_def, h_jg]
    linarith
  have hcmi_decomp : condMutualInfoBase2 PUXY =
      condEntropyBase2 (PUXY.map Prod.snd) -
        condEntropyBase2 (PUXY.map fun w ↦ (w.2.1, (w.1, w.2.2))) := rfl
  have h_cross_eq : klDivBase2 (PUXY.map Prod.snd) P + jointEntropyBase2 (PUXY.map Prod.snd) =
      (∑ j : Fin n, klDivBase2 (Qj j) P) / (n : ℝ) +
        (∑ j : Fin n, jointEntropyBase2 (Qj j)) / (n : ℝ) := by
    have h_lin : ∀ (R : PMF (X × Y)),
        (∀ a : X × Y, R a ≠ 0 → P a ≠ 0) →
        klDivBase2 R P + jointEntropyBase2 R =
          ∑ a : X × Y, (R a).toReal * (-Real.logb 2 (P a).toReal) := by
      intro R hR
      rw [klDivBase2_eq_sum, jointEntropyBase2_def, pmfEntropyBase_def, Nat.cast_ofNat,
        ← pmfShannonEntropyReal_def, pmfShannonEntropyReal_def, Finset.sum_div,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := R a)) with hr0 | hr_pos
      · simp [← hr0]
      · have hr_ne : R a ≠ 0 := fun h ↦ hr_pos.ne' (by simp [h])
        have hp_pos : 0 < (P a).toReal :=
          ENNReal.toReal_pos (hR a hr_ne) (PMF.apply_ne_top P a)
        rw [Real.logb_div hr_pos.ne' hp_pos.ne', Real.negMulLog, Real.logb]
        ring
    rw [h_lin (PUXY.map Prod.snd) (fun a ha ↦ hPUXY_supp a.1 a.2 ha), ← add_div,
      ← Finset.sum_add_distrib]
    simp_rw [h_lin (Qj _) (fun a ha ↦ hQj_supp _ a ha), hPUXY_xy, div_mul_eq_mul_div,
      ← Finset.sum_div]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [Finset.sum_mul]
  have h_ineq1 : klDivBase2 (PUXY.map Prod.snd) P + condMutualInfoBase2 PUXY ≤
      klDivBase2 (Q.map fun z i ↦ (z.1 i, z.2 i)) (PMF.pi (fun _ : Fin n ↦ P)) / (n : ℝ) := by
    have h_yn : (∑ j : Fin n, jointEntropyBase2 ((Qj j).map Prod.snd)) ≥
        jointEntropyBase2 (Q.map Prod.snd) := by
      have h1 : jointEntropyBase2 (Q.map Prod.snd) =
          shannonEntropyRVReal
            (fun z : (Fin n → X) × (Fin n → Y) ↦ z.2) Q.toMeasure / Real.log 2 :=
        jointEntropyBase2_map_eq_shannonEntropyRVReal Q Prod.snd
      have h2 : (∑ j : Fin n, jointEntropyBase2 ((Qj j).map Prod.snd)) =
          (∑ j : Fin n,
            shannonEntropyRVReal (fun z : (Fin n → X) × (Fin n → Y) ↦ z.2 j) Q.toMeasure) /
            Real.log 2 := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [Qj]
        rw [PMF.map_comp, jointEntropyBase2_map_eq_shannonEntropyRVReal]
        rfl
      rw [h1, h2, shannonEntropyRVReal_pi_fin
        (fun k ↦ (measurable_of_countable fun z : (Fin n → X) × (Fin n → Y) ↦ z.2 k).aemeasurable)]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ ↦ ?_) hlog2_pos.le
      exact condEntropyRVReal_le_shannonEntropyRVReal
        (measurable_of_countable fun z : (Fin n → X) × (Fin n → Y) ↦ z.2 j).aemeasurable
        (measurable_of_countable _).aemeasurable
    have h_yj_ge : (∑ j : Fin n, jointEntropyBase2 ((Qj j).map Prod.snd)) / (n : ℝ) ≤
        jointEntropyBase2 ((PUXY.map Prod.snd).map Prod.snd) := by
      have h1 : jointEntropyBase2 ((PUXY.map Prod.snd).map Prod.snd) =
          shannonEntropyRVReal (fun ω : Fin n × ((Fin n → X) × (Fin n → Y)) ↦ ω.2.2 ω.1) μ /
            Real.log 2 := by
        rw [PMF.map_comp, jointEntropyBase2_map_eq_shannonEntropyRVReal,
          shannonEntropyRVReal_def, hPUXY_meas,
          Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
          shannonEntropyRVReal_def]
        rfl
      have h2 : (∑ j : Fin n, jointEntropyBase2 ((Qj j).map Prod.snd)) / (n : ℝ) =
          condEntropyRVReal (fun ω : Fin n × ((Fin n → X) × (Fin n → Y)) ↦ ω.2.2 ω.1)
            (fun ω ↦ ω.1) μ / Real.log 2 := by
        rw [hμ_eq, unif_bind_condEntropyRVReal hn Q (fun j z ↦ z.2 j), div_div,
          mul_comm (n : ℝ) (Real.log 2), ← div_div]
        congr 1
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [Qj]
        rw [PMF.map_comp, jointEntropyBase2_map_eq_shannonEntropyRVReal]
        rfl
      rw [h1, h2]
      refine div_le_div_of_nonneg_right ?_ hlog2_pos.le
      exact condEntropyRVReal_le_shannonEntropyRVReal
        (measurable_of_countable
          fun ω : Fin n × ((Fin n → X) × (Fin n → Y)) ↦ ω.2.2 ω.1).aemeasurable
        (measurable_of_countable fun ω : Fin n × ((Fin n → X) × (Fin n → Y)) ↦ ω.1).aemeasurable
    have hQ_cond : condEntropyBase2 Q / (n : ℝ) =
        jointEntropyBase2 Q / (n : ℝ) - jointEntropyBase2 (Q.map Prod.snd) / (n : ℝ) := by
      change (jointEntropyBase2 Q - jointEntropyBase2 (Q.map Prod.snd)) / (n : ℝ) = _
      rw [sub_div]
    have hPUXY_cond : condEntropyBase2 (PUXY.map Prod.snd) =
        jointEntropyBase2 (PUXY.map Prod.snd) -
          jointEntropyBase2 ((PUXY.map Prod.snd).map Prod.snd) := rfl
    rw [hcmi_decomp, hPUXY_cond]
    have hdiv_prod :
        klDivBase2 (Q.map fun z i ↦ (z.1 i, z.2 i)) (PMF.pi (fun _ : Fin n ↦ P)) / (n : ℝ) =
        (∑ j : Fin n, klDivBase2 (Qj j) P) / (n : ℝ) +
          (∑ j : Fin n, jointEntropyBase2 (Qj j)) / (n : ℝ) -
          jointEntropyBase2 Q / (n : ℝ) := by
      have hsum_split : ∑ j : Fin n, (klDivBase2 (Qj j) P + jointEntropyBase2 (Qj j)) =
          (∑ j : Fin n, klDivBase2 (Qj j) P) + (∑ j : Fin n, jointEntropyBase2 (Qj j)) :=
        Finset.sum_add_distrib
      rw [← add_div, ← sub_div, ← hsum_split, ← hkl_prod]; ring
    rw [hdiv_prod]
    have h_yn_div := div_le_div_of_nonneg_right h_yn hn_pos.le
    linarith [h_cross_eq, h_yj_ge, h_yn_div, h_HXUY, hQ_cond]
  have h_ineq2 : klDivBase2 (PUXY.map Prod.snd) P + condMutualInfoBase2 PUXY +
      (jointMutualInfoBase2 (PUXY.map fun w ↦ (w.1, w.2.2)) - Real.logb 2 M₂ / (n : ℝ)) ≤
      klDivBase2 (Q.map fun z i ↦ (z.1 i, z.2 i)) (PMF.pi (fun _ : Fin n ↦ P)) / (n : ℝ) := by
    have h_mi_ident : condMutualInfoBase2 PUXY +
        jointMutualInfoBase2 (PUXY.map fun w ↦ (w.1, w.2.2)) =
        jointEntropyBase2 (PUXY.map Prod.snd) -
          condEntropyBase2 (PUXY.map fun w ↦ (w.2, w.1)) := by
      have h_chain : jointEntropyBase2 (PUXY.map fun w ↦ (w.2, w.1)) =
          jointEntropyBase2 (PUXY.map fun w ↦ (w.1, w.2.2)) +
            condEntropyBase2 (PUXY.map fun w ↦ (w.2.1, (w.1, w.2.2))) := by
        rw [jointEntropyBase2_map_eq_shannonEntropyRVReal,
          jointEntropyBase2_map_eq_shannonEntropyRVReal,
          condEntropyBase2_map_eq_condEntropyRVReal, ← add_div]
        congr 1
        have hcomp : shannonEntropyRVReal (fun w : Fin m × X × Y ↦ (w.2, w.1)) PUXY.toMeasure =
            shannonEntropyRVReal
              (fun w : Fin m × X × Y ↦ (w.2.1, (w.1, w.2.2))) PUXY.toMeasure := by
          let e' : ((X × Y) × Fin m) ≃ (X × (Fin m × Y)) :=
            { toFun := fun p ↦ (p.1.1, (p.2, p.1.2))
              invFun := fun q ↦ ((q.1, q.2.2), q.2.1)
              left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
              right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
          exact (shannonEntropyRVReal_comp_inj
            (measurable_of_countable
              fun w : Fin m × X × Y ↦ (w.2, w.1)).aemeasurable e'.injective).symm
        rw [hcomp, shannonEntropyRVReal_prod_eq_right
          (measurable_of_countable fun w : Fin m × X × Y ↦ w.2.1).aemeasurable
          (measurable_of_countable fun w : Fin m × X × Y ↦ (w.1, w.2.2)).aemeasurable]
      have h_uy_swap : jointEntropyBase2 ((PUXY.map fun w ↦ (w.1, w.2.2)).map Prod.snd) =
          jointEntropyBase2 ((PUXY.map Prod.snd).map Prod.snd) := by
        have h1 : (PUXY.map fun w ↦ (w.1, w.2.2)).map Prod.snd = PUXY.map fun w ↦ w.2.2 := by
          rw [PMF.map_comp]; rfl
        have h2 : (PUXY.map Prod.snd).map Prod.snd = PUXY.map fun w ↦ w.2.2 := by
          rw [PMF.map_comp]; rfl
        rw [h1, h2]
      have h_uy_fst : jointEntropyBase2 ((PUXY.map fun w ↦ (w.1, w.2.2)).map Prod.fst) =
          jointEntropyBase2 ((PUXY.map fun w ↦ (w.2, w.1)).map Prod.snd) := by
        have h1 : (PUXY.map fun w ↦ (w.1, w.2.2)).map Prod.fst = PUXY.map Prod.fst := by
          rw [PMF.map_comp]; rfl
        have h2 : (PUXY.map fun w ↦ (w.2, w.1)).map Prod.snd = PUXY.map Prod.fst := by
          rw [PMF.map_comp]; rfl
        rw [h1, h2]
      have h_uy_marg : (PUXY.map fun w ↦ (w.2.1, (w.1, w.2.2))).map Prod.snd =
          PUXY.map fun w ↦ (w.1, w.2.2) := by
        rw [PMF.map_comp]; rfl
      rw [condEntropyBase2_def] at h_chain
      simp only [hcmi_decomp, condEntropyBase2_def, jointMutualInfoBase2_def, h_uy_swap,
        h_uy_fst, h_uy_marg] at h_chain ⊢
      linarith
    have hdiv_prod :
        klDivBase2 (Q.map fun z i ↦ (z.1 i, z.2 i)) (PMF.pi (fun _ : Fin n ↦ P)) / (n : ℝ) =
        (∑ j : Fin n, klDivBase2 (Qj j) P) / (n : ℝ) +
          (∑ j : Fin n, jointEntropyBase2 (Qj j)) / (n : ℝ) -
          jointEntropyBase2 Q / (n : ℝ) := by
      have hsum_split : ∑ j : Fin n, (klDivBase2 (Qj j) P + jointEntropyBase2 (Qj j)) =
          (∑ j : Fin n, klDivBase2 (Qj j) P) + (∑ j : Fin n, jointEntropyBase2 (Qj j)) :=
        Finset.sum_add_distrib
      rw [← add_div, ← sub_div, ← hsum_split, ← hkl_prod]; ring
    have h_HXYU' : jointEntropyBase2 Q / (n : ℝ) - Real.logb 2 M₂ / (n : ℝ) ≤
        condEntropyBase2 (PUXY.map fun w ↦ (w.2, w.1)) := by
      rw [← sub_div]; exact h_HXYU
    have hassoc : klDivBase2 (PUXY.map Prod.snd) P + condMutualInfoBase2 PUXY +
        (jointMutualInfoBase2 (PUXY.map fun w ↦ (w.1, w.2.2)) - Real.logb 2 M₂ / (n : ℝ)) =
        (klDivBase2 (PUXY.map Prod.snd) P +
          (condMutualInfoBase2 PUXY + jointMutualInfoBase2 (PUXY.map fun w ↦ (w.1, w.2.2)))) -
          Real.logb 2 M₂ / (n : ℝ) := by ring
    rw [hassoc, h_mi_ident, hdiv_prod]
    linarith [h_cross_eq, h_HXYU']
  exact ⟨m, PUXY, hm_pos, hPUXY_supp, h_HXU, h_ineq1, h_ineq2⟩

end SingleLetterization

end Papers.arxiv_2209_10275
