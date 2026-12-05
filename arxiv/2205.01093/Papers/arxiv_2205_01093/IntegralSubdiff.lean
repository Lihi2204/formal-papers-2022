module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Fominyh, "The Subdifferential
   Descent Method in a Nonsmooth Variational Problem", arXiv:2205.01093,
   https://arxiv.org/abs/2205.01093. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01093.Subdifferential
public import PaperLib.MeasureTheory.Constructions.UscMaximumSelection
public import TauCeti.Analysis.Convex.Uniform.Basic

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Subdifferential of the Integral Functional (`Theorem 2`)

Formalization of Section 4 (`Theorem 2`, eqs. `\label{10}`) of A. V. Fominyh, *The
Subdifferential Descent Method in a Nonsmooth Variational
Problem* (`arXiv:2205.01093`):

1. **Integral functional and pointwise subdifferential set**: `integralFunctional` ($J(\xi)$),
   `integralSubdiffFuncs` ($v \in L_\infty^{2n}[0, T]$ with
   $v(t) \in \underline{\partial} f(\xi(t), t)$ for all $t \in [0, T]$, eq. `\label{12}`),
   and `integralSubdiff` in $L_2^{2n}[0, T]$.
2. **Uniform boundedness via Heine–Borel** (line 388): `uniform_bound_of_upperHemicontinuous`.
3. **Measurable maximum selector and interchange of integral and maximum** (eq. `\label{14}`,
   lines 356–375): `exists_measurable_max_selector` and `integral_pointwiseSupport_eq_sSup`.
4. **Convexity, $L_2$-closedness, and weak compactness in $L_2^{2n}[0, T]$** (lines 386–392):
   `convex_integralSubdiff`, `isBounded_integralSubdiff`, `isClosed_integralSubdiff`, and
   `isCompact_toWeakSpace_integralSubdiff`.
5. **`Theorem 2` (`theorem_two_integral_subdiff` &
   `theorem_two_integral_subdiff_of_locallyLipschitz`)**: full subdifferentiability of $J(\xi)$ on
   $C_n[0, T] \times P_n[0, T]$ with directional derivative formula `\label{10}` and subdifferential
   `\label{12}`.

## Main declarations

* `Papers.arxiv_2205_01093.integralFunctional`.
* `Papers.arxiv_2205_01093.integralSubdiffFuncs`, `Papers.arxiv_2205_01093.integralSubdiff`.
* `Papers.arxiv_2205_01093.uniform_bound_of_upperHemicontinuous`.
* `Papers.arxiv_2205_01093.pointwiseSupport`,
  `Papers.arxiv_2205_01093.exists_measurable_max_selector`,
  `Papers.arxiv_2205_01093.intervalIntegrable_pointwiseSupport`,
  `Papers.arxiv_2205_01093.integral_pointwiseSupport_eq_sSup`.
* `Papers.arxiv_2205_01093.convex_integralSubdiff`,
  `Papers.arxiv_2205_01093.isBounded_integralSubdiff`,
  `Papers.arxiv_2205_01093.isClosed_integralSubdiff`,
  `Papers.arxiv_2205_01093.isCompact_toWeakSpace_integralSubdiff`.
* `Papers.arxiv_2205_01093.theorem_two_integral_subdiff`,
  `Papers.arxiv_2205_01093.theorem_two_integral_subdiff_of_locallyLipschitz`.

## Source correspondence

* `nonsmooth_variational_problem.tex` (`arXiv:2205.01093`):
  - Section 4, `Theorem 2`, eqs. `\label{10}`, `\label{16}`
    (lines 310–392): `integralFunctional`, `integralSubdiffFuncs`, `integralSubdiff`,
    `uniform_bound_of_upperHemicontinuous`, `exists_measurable_max_selector`,
    `integral_pointwiseSupport_eq_sSup`, `convex_integralSubdiff`, `isBounded_integralSubdiff`,
    `isClosed_integralSubdiff`, `isCompact_toWeakSpace_integralSubdiff`,
    `hasDirDerivRight_integralFunctional`, `theorem_two_integral_subdiff`,
    `theorem_two_integral_subdiff_of_locallyLipschitz`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2205_01093

/-! ### Integral functional and subdifferential set (eqs. `\label{10}`) -/

/-- The integral functional $J(\xi) = \int_0^T f(\xi(t), t)\,dt$ on trajectories
$\xi : [0, T] \to \mathbb{R}^{2n}$ (`Theorem 2`, eq. `\label{10}`). -/
noncomputable def integralFunctional {n : ℕ} (T : ℝ) (f : StateDeriv n → ℝ → ℝ)
    (ξ : ℝ → StateDeriv n) : ℝ :=
  ∫ t in (0 : ℝ)..T, f (ξ t) t

/-- Definitional characterization of `integralFunctional`. -/
lemma integralFunctional_def {n : ℕ} (T : ℝ) (f : StateDeriv n → ℝ → ℝ)
    (ξ : ℝ → StateDeriv n) :
    integralFunctional T f ξ = ∫ t in (0 : ℝ)..T, f (ξ t) t :=
  rfl

/-- The set of measurable, uniformly bounded selections
$\{ v \in L_\infty^{2n}[0, T] \mid v(t) \in \underline{\partial} f(\xi(t), t)\
\forall t \in [0, T] \}$ defining $\underline{\partial} J(\xi)$ in eq. `\label{12}`. -/
def integralSubdiffFuncs {n : ℕ} (T : ℝ)
    (subdiffF : StateDeriv n → ℝ → Set (StateDeriv n)) (ξ : ℝ → StateDeriv n) :
    Set (ℝ → StateDeriv n) :=
  {v : ℝ → StateDeriv n |
    AEStronglyMeasurable v (intervalMeasure T) ∧
    (∃ M : ℝ, ∀ t ∈ Set.Icc 0 T, ‖v t‖ ≤ M) ∧
    ∀ t ∈ Set.Icc 0 T, v t ∈ subdiffF (ξ t) t}

/-- Definitional characterization of `integralSubdiffFuncs`. -/
lemma integralSubdiffFuncs_def {n : ℕ} (T : ℝ)
    (subdiffF : StateDeriv n → ℝ → Set (StateDeriv n)) (ξ : ℝ → StateDeriv n) :
    integralSubdiffFuncs T subdiffF ξ =
      {v : ℝ → StateDeriv n |
        AEStronglyMeasurable v (intervalMeasure T) ∧
        (∃ M : ℝ, ∀ t ∈ Set.Icc 0 T, ‖v t‖ ≤ M) ∧
        ∀ t ∈ Set.Icc 0 T, v t ∈ subdiffF (ξ t) t} :=
  rfl

/-- Every measurable, uniformly bounded selector in `integralSubdiffFuncs T subdiffF ξ` belongs
to $L_2([0, T], \mathbb{R}^{2n})$. -/
lemma memLp_of_integralSubdiffFuncs {n : ℕ} {T : ℝ}
    {subdiffF : StateDeriv n → ℝ → Set (StateDeriv n)} {ξ v : ℝ → StateDeriv n}
    (hv : v ∈ integralSubdiffFuncs T subdiffF ξ) :
    MemLp v 2 (intervalMeasure T) := by
  have : IsFiniteMeasure (intervalMeasure T) := isFiniteMeasure_intervalMeasure T
  obtain ⟨hv_meas, ⟨M, hv_bound⟩, _⟩ := hv
  refine MemLp.of_bound hv_meas (max M 0) ?_
  rw [intervalMeasure_def, ae_restrict_iff' measurableSet_Icc]
  exact Eventually.of_forall fun t ht ↦ (hv_bound t ht).trans (le_max_left M 0)

/-- The integral subdifferential $\underline{\partial} J(\xi)$ embedded in $L_2^{2n}[0, T]$ via
`toLpProd` (eq. `\label{12}`). -/
noncomputable def integralSubdiff {n : ℕ} (T : ℝ)
    (subdiffF : StateDeriv n → ℝ → Set (StateDeriv n)) (ξ : ℝ → StateDeriv n) :
    Set (L2Space n T) :=
  {V : L2Space n T |
    ∃ (v : ℝ → StateDeriv n) (hv : v ∈ integralSubdiffFuncs T subdiffF ξ),
      V = toLpProd (memLp_of_integralSubdiffFuncs hv)}

/-- Definitional characterization of `integralSubdiff`. -/
lemma integralSubdiff_def {n : ℕ} (T : ℝ)
    (subdiffF : StateDeriv n → ℝ → Set (StateDeriv n)) (ξ : ℝ → StateDeriv n) :
    integralSubdiff T subdiffF ξ =
      {V : L2Space n T |
        ∃ (v : ℝ → StateDeriv n) (hv : v ∈ integralSubdiffFuncs T subdiffF ξ),
          V = toLpProd (memLp_of_integralSubdiffFuncs hv)} :=
  rfl

/-- Pointwise support function
$t \mapsto \max_{v \in \underline{\partial} f(\xi(t), t)} \langle v, g(t) \rangle$
appearing in eq. `\label{14}` and eq. `\label{16}`. -/
noncomputable def pointwiseSupport {n : ℕ}
    (subdiffF : StateDeriv n → ℝ → Set (StateDeriv n)) (ξ g : ℝ → StateDeriv n) (t : ℝ) : ℝ :=
  sSup ((fun v : StateDeriv n ↦ ⟪v, g t⟫_ℝ) '' subdiffF (ξ t) t)

/-- Definitional characterization of `pointwiseSupport`. -/
lemma pointwiseSupport_def {n : ℕ}
    (subdiffF : StateDeriv n → ℝ → Set (StateDeriv n)) (ξ g : ℝ → StateDeriv n) (t : ℝ) :
    pointwiseSupport subdiffF ξ g t =
      sSup ((fun v : StateDeriv n ↦ ⟪v, g t⟫_ℝ) '' subdiffF (ξ t) t) :=
  rfl

/-! ### Uniform boundedness of $t \mapsto \underline{\partial} f(\xi(t), t)$ on $[0, T]$ -/

/-- **Uniform boundedness (line 388)**: if $t \mapsto \underline{\partial} f(\xi(t), t)$ is upper
hemicontinuous on $[0, T]$ with nonempty compact values, then there exists a uniform bound
$R \ge 0$ such that $\|v\| \le R$ for every $t \in [0, T]$ and
$v \in \underline{\partial} f(\xi(t), t)$. -/
theorem uniform_bound_of_upperHemicontinuous {n : ℕ} {T : ℝ}
    {f : StateDeriv n → ℝ → ℝ} {subdiffF : StateDeriv n → ℝ → Set (StateDeriv n)}
    {ξ : ℝ → StateDeriv n}
    (hf_sub : ∀ t ∈ Set.Icc 0 T, IsSubdiffAt (fun w ↦ f w t) (ξ t) (subdiffF (ξ t) t))
    (hΓ_uhc : UpperHemicontinuous (fun t : Set.Icc 0 T ↦ subdiffF (ξ t.1) t.1)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ t ∈ Set.Icc 0 T, ∀ v ∈ subdiffF (ξ t) t, ‖v‖ ≤ R := by
  let Γ : Set.Icc 0 T → Set (StateDeriv n) := fun t ↦ subdiffF (ξ t.1) t.1
  have h_ball_each : ∀ t : Set.Icc 0 T, ∃ R_t : ℝ, 0 < R_t ∧ Γ t ⊆ Metric.ball 0 R_t := by
    intro t
    obtain ⟨R₀, hR₀⟩ := (hf_sub t.1 t.2).2.1.isBounded.subset_closedBall 0
    refine ⟨max R₀ 0 + 1, by linarith [le_max_right R₀ 0], fun v hv ↦ ?_⟩
    have hv_le : dist v 0 ≤ R₀ := Metric.mem_closedBall.mp (hR₀ hv)
    rw [Metric.mem_ball]
    linarith [le_max_left R₀ 0]
  choose R_fn hR_pos hR_sub using h_ball_each
  let U : Set.Icc 0 T → Set (Set.Icc 0 T) :=
    fun t ↦ {s : Set.Icc 0 T | Γ s ⊆ Metric.ball 0 (R_fn t)}
  have hU_nhds : ∀ t : Set.Icc 0 T, U t ∈ 𝓝 t := fun t ↦
    (hΓ_uhc.isOpen_subset_of_isOpen Metric.isOpen_ball).mem_nhds (hR_sub t)
  have : CompactSpace (Set.Icc 0 T) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨F, hF_cover⟩ := CompactSpace.elim_nhds_subcover U hU_nhds
  let R : ℝ := if hF : F.Nonempty then F.sup' hF R_fn else 1
  have hR_nonneg : 0 ≤ R := by
    dsimp only [R]
    split_ifs with hF
    · obtain ⟨t₀, ht₀⟩ := hF
      exact (hR_pos t₀).le.trans (Finset.le_sup' R_fn ht₀)
    · exact zero_le_one
  refine ⟨R, hR_nonneg, fun t ht v hv ↦ ?_⟩
  have ht_mem : (⟨t, ht⟩ : Set.Icc 0 T) ∈ ⋃ i ∈ F, U i := by
    rw [hF_cover]
    exact Set.mem_univ _
  rw [Set.mem_iUnion₂] at ht_mem
  obtain ⟨t₀, ht₀_F, ht_U⟩ := ht_mem
  have hv_ball : v ∈ Metric.ball (0 : StateDeriv n) (R_fn t₀) := ht_U hv
  rw [Metric.mem_ball, dist_zero_right] at hv_ball
  have hF_ne : F.Nonempty := ⟨t₀, ht₀_F⟩
  have hR_eq : R = F.sup' hF_ne R_fn := dite_eq_left_of_eq_true (eq_true hF_ne)
  have hle_R : R_fn t₀ ≤ R := by
    rw [hR_eq]
    exact Finset.le_sup' R_fn ht₀_F
  exact hv_ball.le.trans hle_R

/-! ### Measurable maximum selector and integral-maximum interchange (eq. `\label{14}`) -/

/-- **Measurable maximum selector (`\label{14}`, lines 364–375)**: given an upper hemicontinuous
subdifferential map $t \mapsto \underline{\partial} f(\xi(t), t)$ on $[0, T]$ and a piecewise
continuous direction $g \in C_n[0, T] \times P_n[0, T]$, there exists a Borel measurable,
uniformly bounded selector $\overline{v} \in \underline{\partial} J(\xi)$ attaining the pointwise
maximum
$\langle \overline{v}(t), g(t) \rangle =
\max_{v \in \underline{\partial} f(\xi(t), t)} \langle v, g(t) \rangle$
for every $t \in [0, T]$. -/
theorem exists_measurable_max_selector {n : ℕ} {T : ℝ}
    {f : StateDeriv n → ℝ → ℝ} {subdiffF : StateDeriv n → ℝ → Set (StateDeriv n)}
    {ξ g : ℝ → StateDeriv n}
    (hf_sub : ∀ t ∈ Set.Icc 0 T, IsSubdiffAt (fun w ↦ f w t) (ξ t) (subdiffF (ξ t) t))
    (hΓ_uhc : UpperHemicontinuous (fun t : Set.Icc 0 T ↦ subdiffF (ξ t.1) t.1))
    (hg_pc : IsPiecewiseContinuousOn T g) :
    ∃ v_bar : ℝ → StateDeriv n,
      AEStronglyMeasurable v_bar (intervalMeasure T) ∧
      v_bar ∈ integralSubdiffFuncs T subdiffF ξ ∧
      ∀ t ∈ Set.Icc 0 T, ⟪v_bar t, g t⟫_ℝ = pointwiseSupport subdiffF ξ g t := by
  let _ : MeasurableSpace (StateDeriv n) := borel (StateDeriv n)
  have : BorelSpace (StateDeriv n) := ⟨rfl⟩
  obtain ⟨R, _, hR_bound⟩ := uniform_bound_of_upperHemicontinuous hf_sub hΓ_uhc
  obtain ⟨⟨S, hg_cont⟩, _⟩ := hg_pc
  let D : Set (Set.Icc 0 T) := {t : Set.Icc 0 T | t.1 ∉ (S : Set ℝ)}
  have hD_open : IsOpen D :=
    (S.finite_toSet.isClosed.preimage continuous_subtype_val).isOpen_compl
  have : OpensMeasurableSpace D := Subtype.opensMeasurableSpace _
  let Γ_D : D → Set (StateDeriv n) := fun t ↦ subdiffF (ξ t.1.1) t.1.1
  let F_D : D → StateDeriv n → ℝ := fun t v ↦ ⟪v, g t.1.1⟫_ℝ
  have hΓ_D_ne : ∀ t : D, (Γ_D t).Nonempty := fun t ↦ (hf_sub t.1.1 t.1.2).1
  have hΓ_D_comp : ∀ t : D, IsCompact (Γ_D t) := fun t ↦ (hf_sub t.1.1 t.1.2).2.1
  have hΓ_D_uhc : UpperHemicontinuous Γ_D := hΓ_uhc.comp continuous_subtype_val
  have hg_D_cont : Continuous (fun t : D ↦ g t.1.1) := by
    have hmap : Continuous (fun s : D ↦
        (⟨s.1.1, ⟨s.1.2, s.2⟩⟩ : ↑(Set.Icc (0 : ℝ) T \ (S : Set ℝ)))) :=
      Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
    exact (continuousOn_iff_continuous_domRestrict.mp hg_cont).comp hmap
  have hF_D_usc : UpperSemicontinuous (Function.uncurry F_D) := by
    have hcont : Continuous (Function.uncurry F_D) :=
      continuous_snd.inner (hg_D_cont.comp continuous_fst)
    exact hcont.upperSemicontinuous
  obtain ⟨σ_D, hσ_D_meas, _, hσ_D_mem, hσ_D_val⟩ :=
    MeasureTheory.exists_measurable_mem_argmaxCorrespondence_of_upperSemicontinuous
      hΓ_D_ne hΓ_D_comp hΓ_D_uhc hF_D_usc
  have hfin_each : ∀ t : Set.Icc 0 T, ∃ v_t ∈ subdiffF (ξ t.1) t.1,
      ⟪v_t, g t.1⟫_ℝ = pointwiseSupport subdiffF ξ g t.1 := by
    intro t
    obtain ⟨v_t, hv_mem, hv_max⟩ :=
      exists_isMaxOn_inner (hf_sub t.1 t.2).1 (hf_sub t.1 t.2).2.1 (g t.1)
    exact ⟨v_t, hv_mem, (sSup_image_inner_eq_of_isMaxOn hv_mem hv_max).symm⟩
  choose v_fin hv_fin_mem hv_fin_val using hfin_each
  let v_bar : ℝ → StateDeriv n := fun t ↦
    if ht : t ∈ Set.Icc 0 T then
      if htS : t ∈ (S : Set ℝ) then v_fin ⟨t, ht⟩
      else σ_D ⟨⟨t, ht⟩, htS⟩
    else 0
  let ED : Set ℝ := Set.Icc 0 T \ (S : Set ℝ)
  have hED_meas : MeasurableSet ED := measurableSet_Icc.diff S.measurableSet
  let embD : ED → D := fun t ↦ ⟨⟨t.1, t.2.1⟩, t.2.2⟩
  have hembD_meas : Measurable embD :=
    (Continuous.subtype_mk
      (Continuous.subtype_mk continuous_subtype_val fun t : ED ↦ t.2.1)
      fun t : ED ↦ t.2.2).measurable
  let v_fin_ext : ℝ → StateDeriv n := fun t ↦
    if ht : t ∈ Set.Icc 0 T then
      if t ∈ (S : Set ℝ) then v_fin ⟨t, ht⟩ else 0
    else 0
  have hv_fin_ext_meas : Measurable v_fin_ext := by
    intro U hU
    by_cases h0 : (0 : StateDeriv n) ∈ U
    · have hcompl : (v_fin_ext ⁻¹' U)ᶜ ⊆ (S : Set ℝ) := by
        intro t ht
        simp only [Set.mem_compl_iff, Set.mem_preimage, v_fin_ext] at ht
        by_contra htS
        apply ht
        split_ifs <;> simp [h0]
      have hcompl_fin : (v_fin_ext ⁻¹' U)ᶜ.Finite := S.finite_toSet.subset hcompl
      exact hcompl_fin.measurableSet.of_compl
    · have hsub : v_fin_ext ⁻¹' U ⊆ (S : Set ℝ) := by
        intro t ht
        simp only [Set.mem_preimage, v_fin_ext] at ht
        by_contra htS
        have hv0 : (0 : StateDeriv n) ∈ U := by
          split_ifs at ht <;> simp_all
        exact h0 hv0
      exact (S.finite_toSet.subset hsub).measurableSet
  have hv_bar_eq_dite :
      v_bar = fun t ↦ if htED : t ∈ ED then σ_D (embD ⟨t, htED⟩) else v_fin_ext t := by
    funext t
    dsimp only [v_bar, v_fin_ext, embD]
    by_cases htED : t ∈ ED
    · have ht : t ∈ Set.Icc 0 T := htED.1
      have htS : t ∉ (S : Set ℝ) := htED.2
      rw [dite_eq_left htED, dite_eq_left ht, dite_eq_right htS]
    · rw [dite_eq_right htED]
      by_cases ht : t ∈ Set.Icc 0 T
      · have htS : t ∈ (S : Set ℝ) := by
          by_contra hnot
          exact htED ⟨ht, hnot⟩
        rw [dite_eq_left ht, dite_eq_left ht, dite_eq_left htS, ite_eq_left htS]
      · rw [dite_eq_right ht, dite_eq_right ht]
  have hv_bar_meas : Measurable v_bar := by
    rw [hv_bar_eq_dite]
    exact Measurable.dite (hσ_D_meas.comp hembD_meas)
      (hv_fin_ext_meas.comp continuous_subtype_val.measurable) hED_meas
  refine ⟨v_bar, hv_bar_meas.aestronglyMeasurable, ?_, ?_⟩
  · refine ⟨hv_bar_meas.aestronglyMeasurable, ⟨R, fun t ht ↦ ?_⟩, fun t ht ↦ ?_⟩
    · have hv_mem : v_bar t ∈ subdiffF (ξ t) t := by
        dsimp only [v_bar]
        rw [dite_eq_left_of_eq_true (eq_true ht)]
        split_ifs with htS
        · exact hv_fin_mem ⟨t, ht⟩
        · exact hσ_D_mem ⟨⟨t, ht⟩, htS⟩
      exact hR_bound t ht (v_bar t) hv_mem
    · dsimp only [v_bar]
      rw [dite_eq_left_of_eq_true (eq_true ht)]
      split_ifs with htS
      · exact hv_fin_mem ⟨t, ht⟩
      · exact hσ_D_mem ⟨⟨t, ht⟩, htS⟩
  · intro t ht
    dsimp only [v_bar]
    rw [dite_eq_left_of_eq_true (eq_true ht)]
    split_ifs with htS
    · exact hv_fin_val ⟨t, ht⟩
    · have hval := hσ_D_val ⟨⟨t, ht⟩, htS⟩
      simpa [F_D, Γ_D, pointwiseSupport, MeasureTheory.correspondenceSup_apply] using hval

/-- **Integrability of the pointwise support function (line 350)**: for $0 \le T$ and any
piecewise continuous direction $g$, `pointwiseSupport subdiffF ξ g` is interval integrable on
$[0, T]$. -/
theorem intervalIntegrable_pointwiseSupport {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {f : StateDeriv n → ℝ → ℝ} {subdiffF : StateDeriv n → ℝ → Set (StateDeriv n)}
    {ξ g : ℝ → StateDeriv n}
    (hf_sub : ∀ t ∈ Set.Icc 0 T, IsSubdiffAt (fun w ↦ f w t) (ξ t) (subdiffF (ξ t) t))
    (hΓ_uhc : UpperHemicontinuous (fun t : Set.Icc 0 T ↦ subdiffF (ξ t.1) t.1))
    (hg_pc : IsPiecewiseContinuousOn T g) :
    IntervalIntegrable (pointwiseSupport subdiffF ξ g) volume 0 T := by
  obtain ⟨v_bar, hv_aemeas, ⟨_, ⟨M_v, hv_bound⟩, _⟩, hv_eq⟩ :=
    exists_measurable_max_selector hf_sub hΓ_uhc hg_pc
  have hg_aemeas : AEStronglyMeasurable g (intervalMeasure T) :=
    IsPiecewiseContinuousOn.aestronglyMeasurable hg_pc
  obtain ⟨_, ⟨M_g, hg_bound⟩⟩ := hg_pc
  have hpair_aemeas : AEStronglyMeasurable (fun t ↦ ⟪v_bar t, g t⟫_ℝ) (intervalMeasure T) :=
    hv_aemeas.inner hg_aemeas
  have h_ae_eq :
      (fun t ↦ ⟪v_bar t, g t⟫_ℝ) =ᵐ[intervalMeasure T] pointwiseSupport subdiffF ξ g := by
    rw [Filter.EventuallyEq, intervalMeasure_def, ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall hv_eq
  have hsupp_aemeas : AEStronglyMeasurable (pointwiseSupport subdiffF ξ g) (intervalMeasure T) :=
    hpair_aemeas.congr h_ae_eq
  have hbound : ∀ᵐ t ∂(intervalMeasure T),
      ‖pointwiseSupport subdiffF ξ g t‖ ≤ max M_v 0 * max M_g 0 := by
    rw [intervalMeasure_def, ae_restrict_iff' measurableSet_Icc]
    refine Eventually.of_forall fun t ht ↦ ?_
    rw [← hv_eq t ht, Real.norm_eq_abs]
    calc
      |⟪v_bar t, g t⟫_ℝ| ≤ ‖v_bar t‖ * ‖g t‖ := abs_real_inner_le_norm _ _
      _ ≤ max M_v 0 * max M_g 0 :=
        mul_le_mul ((hv_bound t ht).trans (le_max_left _ _))
          ((hg_bound t ht).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
  have : IsFiniteMeasure (intervalMeasure T) := isFiniteMeasure_intervalMeasure T
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  have hint_Icc : IntegrableOn (pointwiseSupport subdiffF ξ g) (Set.Icc 0 T) volume :=
    Integrable.of_bound hsupp_aemeas (max M_v 0 * max M_g 0) hbound
  exact hint_Icc.mono_set Set.Ioc_subset_Icc_self

/-- **Interchange of integration and subdifferential maximum (eq. `\label{14}`, lines 356–375)**:
$$\int_0^T \max_{v \in \underline{\partial} f(\xi(t), t)} \langle v, g(t) \rangle\,dt =
  \sup_{v \in \underline{\partial} J(\xi)} \int_0^T \langle v(t), g(t) \rangle\,dt.$$ -/
theorem integral_pointwiseSupport_eq_sSup {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {f : StateDeriv n → ℝ → ℝ} {subdiffF : StateDeriv n → ℝ → Set (StateDeriv n)}
    {ξ g : ℝ → StateDeriv n}
    (hf_sub : ∀ t ∈ Set.Icc 0 T, IsSubdiffAt (fun w ↦ f w t) (ξ t) (subdiffF (ξ t) t))
    (hΓ_uhc : UpperHemicontinuous (fun t : Set.Icc 0 T ↦ subdiffF (ξ t.1) t.1))
    (hg_pc : IsPiecewiseContinuousOn T g) :
    (∫ t in (0 : ℝ)..T, pointwiseSupport subdiffF ξ g t) =
      sSup ((fun v : ℝ → StateDeriv n ↦ ∫ t in (0 : ℝ)..T, ⟪v t, g t⟫_ℝ) ''
        integralSubdiffFuncs T subdiffF ξ) := by
  obtain ⟨v_bar, _, hv_bar_mem, hv_bar_eq⟩ :=
    exists_measurable_max_selector hf_sub hΓ_uhc hg_pc
  have hint_supp : IntervalIntegrable (pointwiseSupport subdiffF ξ g) volume 0 T :=
    intervalIntegrable_pointwiseSupport hT hf_sub hΓ_uhc hg_pc
  have h_eq_vbar : (∫ t in (0 : ℝ)..T, pointwiseSupport subdiffF ξ g t) =
      ∫ t in (0 : ℝ)..T, ⟪v_bar t, g t⟫_ℝ := by
    refine intervalIntegral.integral_congr_ae ?_
    have hIoc : Set.uIoc 0 T = Set.Ioc 0 T := Set.uIoc_of_le hT
    rw [ae_iff, hIoc]
    refine measure_mono_null (fun t ht ↦ ?_) measure_empty
    simp only [Set.mem_ofPred_eq, Classical.not_imp] at ht
    exfalso
    exact ht.2 (hv_bar_eq t (Set.Ioc_subset_Icc_self ht.1)).symm
  have h_le_each : ∀ v ∈ integralSubdiffFuncs T subdiffF ξ,
      (∫ t in (0 : ℝ)..T, ⟪v t, g t⟫_ℝ) ≤ ∫ t in (0 : ℝ)..T, pointwiseSupport subdiffF ξ g t := by
    intro v hv
    obtain ⟨hv_aemeas, ⟨M_v, hv_bound⟩, hv_sub⟩ := hv
    have hg_aemeas : AEStronglyMeasurable g (intervalMeasure T) :=
      IsPiecewiseContinuousOn.aestronglyMeasurable hg_pc
    obtain ⟨_, ⟨M_g, hg_bound⟩⟩ := hg_pc
    have hint_v : IntervalIntegrable (fun t ↦ ⟪v t, g t⟫_ℝ) volume 0 T := by
      have : IsFiniteMeasure (intervalMeasure T) := isFiniteMeasure_intervalMeasure T
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
      have hint_Icc : IntegrableOn (fun t ↦ ⟪v t, g t⟫_ℝ) (Set.Icc 0 T) volume := by
        refine Integrable.of_bound
          (hv_aemeas.inner hg_aemeas)
          (max M_v 0 * max M_g 0) ?_
        rw [ae_restrict_iff' measurableSet_Icc]
        refine Eventually.of_forall fun t ht ↦ ?_
        rw [Real.norm_eq_abs]
        calc
          |⟪v t, g t⟫_ℝ| ≤ ‖v t‖ * ‖g t‖ := abs_real_inner_le_norm _ _
          _ ≤ max M_v 0 * max M_g 0 :=
            mul_le_mul ((hv_bound t ht).trans (le_max_left _ _))
              ((hg_bound t ht).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
      exact hint_Icc.mono_set Set.Ioc_subset_Icc_self
    refine intervalIntegral.integral_mono_on hT hint_v hint_supp fun t ht ↦ ?_
    have hb : BddAbove ((fun w : StateDeriv n ↦ ⟪w, g t⟫_ℝ) '' subdiffF (ξ t) t) :=
      ((hf_sub t ht).2.1.image (continuous_id.inner continuous_const)).bddAbove
    exact le_csSup hb ⟨v t, hv_sub t ht, rfl⟩
  apply le_antisymm
  · rw [h_eq_vbar]
    refine le_csSup ⟨∫ t in (0 : ℝ)..T, pointwiseSupport subdiffF ξ g t, ?_⟩
      ⟨v_bar, hv_bar_mem, rfl⟩
    rintro _ ⟨v, hv, rfl⟩
    exact h_le_each v hv
  · refine csSup_le ⟨∫ t in (0 : ℝ)..T, ⟪v_bar t, g t⟫_ℝ, v_bar, hv_bar_mem, rfl⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    exact h_le_each v hv

/-! ### Convexity, $L_2$-closedness, and weak compactness of $\underline{\partial} J(\xi)$ -/

/-- **Convexity of $\underline{\partial} J(\xi)$ (line 386)**: if
$\underline{\partial} f(\xi(t), t)$ is convex for every $t \in [0, T]$, then
`integralSubdiff T subdiffF ξ` is convex in $L_2^{2n}[0, T]$. -/
theorem convex_integralSubdiff {n : ℕ} {T : ℝ}
    {f : StateDeriv n → ℝ → ℝ} {subdiffF : StateDeriv n → ℝ → Set (StateDeriv n)}
    {ξ : ℝ → StateDeriv n}
    (hf_sub : ∀ t ∈ Set.Icc 0 T, IsSubdiffAt (fun w ↦ f w t) (ξ t) (subdiffF (ξ t) t)) :
    Convex ℝ (integralSubdiff T subdiffF ξ) := by
  rintro _ ⟨v₁, hv₁, rfl⟩ _ ⟨v₂, hv₂, rfl⟩ a b ha hb hab
  obtain ⟨hv₁_meas, ⟨M₁, hv₁_bound⟩, hv₁_mem⟩ := hv₁
  obtain ⟨hv₂_meas, ⟨M₂, hv₂_bound⟩, hv₂_mem⟩ := hv₂
  let v : ℝ → StateDeriv n := fun t ↦ a • v₁ t + b • v₂ t
  have hv_props : v ∈ integralSubdiffFuncs T subdiffF ξ := by
    refine ⟨(hv₁_meas.const_smul a).add (hv₂_meas.const_smul b),
      ⟨a * max M₁ 0 + b * max M₂ 0, fun t ht ↦ ?_⟩,
      fun t ht ↦ (hf_sub t ht).2.2.1 (hv₁_mem t ht) (hv₂_mem t ht) ha hb hab⟩
    calc
      ‖a • v₁ t + b • v₂ t‖ ≤ ‖a • v₁ t‖ + ‖b • v₂ t‖ := norm_add_le _ _
      _ = a * ‖v₁ t‖ + b * ‖v₂ t‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * max M₁ 0 + b * max M₂ 0 :=
        add_le_add (mul_le_mul_of_nonneg_left ((hv₁_bound t ht).trans (le_max_left _ _)) ha)
          (mul_le_mul_of_nonneg_left ((hv₂_bound t ht).trans (le_max_left _ _)) hb)
  refine ⟨v, hv_props, ?_⟩
  ext
  have hv₁_pack : v₁ ∈ integralSubdiffFuncs T subdiffF ξ :=
    ⟨hv₁_meas, ⟨M₁, hv₁_bound⟩, hv₁_mem⟩
  have hv₂_pack : v₂ ∈ integralSubdiffFuncs T subdiffF ξ :=
    ⟨hv₂_meas, ⟨M₂, hv₂_bound⟩, hv₂_mem⟩
  have h1 := MemLp.coeFn_toLp (memLp_of_integralSubdiffFuncs hv₁_pack)
  have h2 := MemLp.coeFn_toLp (memLp_of_integralSubdiffFuncs hv₂_pack)
  have hv_coe := MemLp.coeFn_toLp (memLp_of_integralSubdiffFuncs hv_props)
  have h_add := Lp.coeFn_add
    (a • toLpProd (memLp_of_integralSubdiffFuncs hv₁_pack))
    (b • toLpProd (memLp_of_integralSubdiffFuncs hv₂_pack))
  have h_smul1 := Lp.coeFn_smul a (toLpProd (memLp_of_integralSubdiffFuncs hv₁_pack))
  have h_smul2 := Lp.coeFn_smul b (toLpProd (memLp_of_integralSubdiffFuncs hv₂_pack))
  filter_upwards [h1, h2, h_add, h_smul1, h_smul2, hv_coe] with s hs1 hs2 hadd hsm1 hsm2 hvc
  rw [hadd, Pi.add_apply, hsm1, Pi.smul_apply, hsm2, Pi.smul_apply,
    toLpProd_def, toLpProd_def, toLpProd_def, hs1, hs2, hvc]

/-- **Norm-boundedness of $\underline{\partial} J(\xi)$ in $L_2^{2n}[0, T]$ (line 388)**:
`integralSubdiff T subdiffF ξ` is bounded in `L2Space n T`. -/
theorem isBounded_integralSubdiff {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {f : StateDeriv n → ℝ → ℝ} {subdiffF : StateDeriv n → ℝ → Set (StateDeriv n)}
    {ξ : ℝ → StateDeriv n}
    (hf_sub : ∀ t ∈ Set.Icc 0 T, IsSubdiffAt (fun w ↦ f w t) (ξ t) (subdiffF (ξ t) t))
    (hΓ_uhc : UpperHemicontinuous (fun t : Set.Icc 0 T ↦ subdiffF (ξ t.1) t.1)) :
    Bornology.IsBounded (integralSubdiff T subdiffF ξ) := by
  obtain ⟨R, hR0, hR_bound⟩ := uniform_bound_of_upperHemicontinuous hf_sub hΓ_uhc
  rw [Metric.isBounded_iff_subset_closedBall (0 : L2Space n T)]
  refine ⟨R * Real.sqrt T, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  have hv_lp := memLp_of_integralSubdiffFuncs hv
  obtain ⟨hv_meas, ⟨M, hv_bound⟩, hv_mem⟩ := hv
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖toLpProd hv_lp‖ ^ 2 ≤ (R * Real.sqrt T) ^ 2 := by
    rw [norm_sq_toLpProd_eq_l2NormSq hT hv_lp, l2NormSq_def]
    calc
      ∫ t in (0 : ℝ)..T, ‖v t‖ ^ 2 ≤ ∫ _ in (0 : ℝ)..T, R ^ 2 := by
        refine intervalIntegral.integral_mono_on hT ?_ intervalIntegrable_const fun t ht ↦ ?_
        · have : IsFiniteMeasure (intervalMeasure T) := isFiniteMeasure_intervalMeasure T
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
          have hint_Icc : IntegrableOn (fun s ↦ ‖v s‖ ^ 2) (Set.Icc 0 T) volume := by
            refine Integrable.of_bound (hv_meas.norm.pow 2) (max M 0 ^ 2) ?_
            rw [ae_restrict_iff' measurableSet_Icc]
            refine Eventually.of_forall fun s hs ↦ ?_
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (norm_nonneg _) ((hv_bound s hs).trans (le_max_left _ _)) 2
          exact hint_Icc.mono_set Set.Ioc_subset_Icc_self
        · exact pow_le_pow_left₀ (norm_nonneg _) (hR_bound t ht (v t) (hv_mem t ht)) 2
      _ = T * R ^ 2 := by simp [intervalIntegral.integral_const]
      _ = (R * Real.sqrt T) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hT]
        ring
  nlinarith [norm_nonneg (toLpProd hv_lp), mul_nonneg hR0 (Real.sqrt_nonneg T)]

/-- **$L_2$-closedness of $\underline{\partial} J(\xi)$ (line 390)**: every $L_2$-limit of
elements of `integralSubdiff T subdiffF ξ` belongs to `integralSubdiff T subdiffF ξ` (passing to an
almost everywhere convergent subsequence and modifying on the remaining null set via a measurable
selector). -/
theorem isClosed_integralSubdiff {n : ℕ} {T : ℝ}
    {f : StateDeriv n → ℝ → ℝ} {subdiffF : StateDeriv n → ℝ → Set (StateDeriv n)}
    {ξ : ℝ → StateDeriv n}
    (hf_sub : ∀ t ∈ Set.Icc 0 T, IsSubdiffAt (fun w ↦ f w t) (ξ t) (subdiffF (ξ t) t))
    (hΓ_uhc : UpperHemicontinuous (fun t : Set.Icc 0 T ↦ subdiffF (ξ t.1) t.1)) :
    IsClosed (integralSubdiff T subdiffF ξ) := by
  obtain ⟨R, _, hR_bound⟩ := uniform_bound_of_upperHemicontinuous hf_sub hΓ_uhc
  obtain ⟨v₀, _, hv₀_mem, _⟩ := exists_measurable_max_selector hf_sub hΓ_uhc
    (isPiecewiseContinuousOn_zero T)
  rw [← isSeqClosed_iff_isClosed]
  intro u V_lim hu_mem hu_tendsto
  choose v_seq hv_seq_props hv_seq_eq using hu_mem
  obtain ⟨φ, _, hφ_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hu_tendsto).exists_seq_tendsto_ae
  have h_each_ae : ∀ k : ℕ, ∀ᵐ t ∂(intervalMeasure T),
      (u (φ k) : ℝ → StateDeriv n) t = v_seq (φ k) t := by
    intro k
    have h_coe := MemLp.coeFn_toLp (memLp_of_integralSubdiffFuncs (hv_seq_props (φ k)))
    filter_upwards [h_coe] with t ht
    rw [hv_seq_eq (φ k), toLpProd_def]
    exact ht
  have h_lim_ae : ∀ᵐ t ∂(intervalMeasure T),
      t ∈ Set.Icc 0 T → (V_lim : ℝ → StateDeriv n) t ∈ subdiffF (ξ t) t := by
    filter_upwards [hφ_ae, ae_all_iff.mpr h_each_ae] with t ht_lim ht_eq ht_Icc
    have ht_seq : Tendsto (fun k ↦ v_seq (φ k) t) atTop (𝓝 ((V_lim : ℝ → StateDeriv n) t)) := by
      have hcongr : (fun k ↦ (u (φ k) : ℝ → StateDeriv n) t) = (fun k ↦ v_seq (φ k) t) :=
        funext fun k ↦ ht_eq k
      rwa [hcongr] at ht_lim
    exact (hf_sub t ht_Icc).2.1.isClosed.mem_of_tendsto ht_seq
      (Eventually.of_forall fun k ↦ (hv_seq_props (φ k)).2.2 t ht_Icc)
  classical
  let v_star : ℝ → StateDeriv n := fun t ↦
    if ht : t ∈ Set.Icc 0 T then
      if (V_lim : ℝ → StateDeriv n) t ∈ subdiffF (ξ t) t then (V_lim : ℝ → StateDeriv n) t
      else v₀ t
    else 0
  have hv_star_ae : v_star =ᵐ[intervalMeasure T] (V_lim : ℝ → StateDeriv n) := by
    have h_Icc_ae : ∀ᵐ t ∂(intervalMeasure T), t ∈ Set.Icc 0 T := by
      rw [intervalMeasure_def, ae_restrict_iff' measurableSet_Icc]
      exact Eventually.of_forall fun _ ht ↦ ht
    filter_upwards [h_Icc_ae, h_lim_ae] with t ht_Icc ht_mem
    dsimp only [v_star]
    rw [dite_eq_left_of_eq_true (eq_true ht_Icc), ite_eq_left_iff]
    intro hnot
    exact absurd (ht_mem ht_Icc) hnot
  have hv_star_meas : AEStronglyMeasurable v_star (intervalMeasure T) :=
    (Lp.aestronglyMeasurable V_lim).congr hv_star_ae.symm
  have hv_star_sub : ∀ t ∈ Set.Icc 0 T, v_star t ∈ subdiffF (ξ t) t := by
    intro t ht
    dsimp only [v_star]
    rw [dite_eq_left_of_eq_true (eq_true ht)]
    split_ifs with hmem
    · exact hmem
    · exact hv₀_mem.2.2 t ht
  have hv_star_props : v_star ∈ integralSubdiffFuncs T subdiffF ξ :=
    ⟨hv_star_meas, ⟨R, fun t ht ↦ hR_bound t ht (v_star t) (hv_star_sub t ht)⟩, hv_star_sub⟩
  refine ⟨v_star, hv_star_props, ?_⟩
  ext
  have h_coe := MemLp.coeFn_toLp (memLp_of_integralSubdiffFuncs hv_star_props)
  rw [toLpProd_def]
  filter_upwards [h_coe, hv_star_ae] with s hs1 hs2
  exact (hs1.trans hs2).symm

/-- **Weak compactness of $\underline{\partial} J(\xi)$ in $L_2^{2n}[0, T]$ (line 392)**:
since $L_2^{2n}[0, T]$ is a reflexive Hilbert space, the norm-closed, bounded, convex set
`integralSubdiff T subdiffF ξ` is compact in the weak topology of $L_2^{2n}[0, T]$. -/
theorem isCompact_toWeakSpace_integralSubdiff {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {f : StateDeriv n → ℝ → ℝ} {subdiffF : StateDeriv n → ℝ → Set (StateDeriv n)}
    {ξ : ℝ → StateDeriv n}
    (hf_sub : ∀ t ∈ Set.Icc 0 T, IsSubdiffAt (fun w ↦ f w t) (ξ t) (subdiffF (ξ t) t))
    (hΓ_uhc : UpperHemicontinuous (fun t : Set.Icc 0 T ↦ subdiffF (ξ t.1) t.1)) :
    IsCompact (toWeakSpace ℝ (L2Space n T) '' integralSubdiff T subdiffF ξ) :=
  TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded
    (TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace (𝕜 := ℝ) (E := L2Space n T))
    (isClosed_integralSubdiff hf_sub hΓ_uhc)
    (convex_integralSubdiff hf_sub)
    (isBounded_integralSubdiff hT hf_sub hΓ_uhc)

/-! ### `Theorem 2`: Subdifferential of the integral functional (eqs. `\label{10}`) -/

/-- **Directional derivative of the integral functional (`Theorem 2`, statement 1,
eq. `\label{10}`)**: for $T > 0$, $\xi \in C_n[0, T] \times P_n[0, T]$, and
$g \in C_n[0, T] \times P_n[0, T]$, if $f$ is continuous, subdifferentiable, and absolutely
uniformly subdifferentiable along $\xi$, and $t \mapsto \underline{\partial} f(\xi(t), t)$ is upper
hemicontinuous on $[0, T]$, then
$$\lim_{\alpha \downarrow 0} \frac{J(\xi + \alpha g) - J(\xi)}{\alpha} =
  \sup_{v \in \underline{\partial} J(\xi)} \int_0^T \langle v(t), g(t) \rangle\,dt.$$ -/
theorem hasDirDerivRight_integralFunctional {n : ℕ} {T : ℝ} (hT : 0 < T)
    {f : StateDeriv n → ℝ → ℝ} {subdiffF : StateDeriv n → ℝ → Set (StateDeriv n)}
    {ξ g : ℝ → StateDeriv n}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_sub : ∀ t ∈ Set.Icc 0 T, IsSubdiffAt (fun w ↦ f w t) (ξ t) (subdiffF (ξ t) t))
    (hf_abs : IsAbsUniformlySubdiffAlong T f (fun t ↦ subdiffF (ξ t) t) ξ)
    (hΓ_uhc : UpperHemicontinuous (fun t : Set.Icc 0 T ↦ subdiffF (ξ t.1) t.1))
    (hξ_pc : IsPiecewiseContinuousOn T ξ)
    (hg_pc : IsPiecewiseContinuousOn T g) :
    HasDirDerivRight (integralFunctional T f) ξ g
      (sSup ((fun v : ℝ → StateDeriv n ↦ ∫ t in (0 : ℝ)..T, ⟪v t, g t⟫_ℝ) ''
        integralSubdiffFuncs T subdiffF ξ)) := by
  rw [← integral_pointwiseSupport_eq_sSup hT.le hf_sub hΓ_uhc hg_pc]
  rw [hasDirDerivRight_def, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ_spec⟩ := hf_abs.2 g hg_pc (ε / (2 * T)) (div_pos hε (by positivity))
  refine ⟨δ, hδ_pos, fun α hα_pos hdist ↦ ?_⟩
  have hα0 : 0 < α := hα_pos
  rw [Real.dist_eq, sub_zero, abs_of_pos hα0] at hdist
  have hint_supp : IntervalIntegrable (pointwiseSupport subdiffF ξ g) volume 0 T :=
    intervalIntegrable_pointwiseSupport hT.le hf_sub hΓ_uhc hg_pc
  have hint_f0 : IntervalIntegrable (fun t ↦ f (ξ t) t) volume 0 T := by
    have hξ_aemeas : AEStronglyMeasurable ξ (intervalMeasure T) :=
      IsPiecewiseContinuousOn.aestronglyMeasurable hξ_pc
    obtain ⟨_, ⟨M_ξ, hξ_b⟩⟩ := hξ_pc
    have : IsFiniteMeasure (intervalMeasure T) := isFiniteMeasure_intervalMeasure T
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    have hcomp_K :
        IsCompact (Metric.closedBall (0 : StateDeriv n) (max M_ξ 0) ×ˢ Set.Icc (0 : ℝ) T) :=
      (isCompact_closedBall 0 (max M_ξ 0)).prod isCompact_Icc
    obtain ⟨B_f, hB_f⟩ := hcomp_K.exists_bound_of_continuousOn hf_cont.continuousOn
    have hint_Icc : IntegrableOn (fun t ↦ f (ξ t) t) (Set.Icc 0 T) volume := by
      refine Integrable.of_bound
        (hf_cont.comp_aestronglyMeasurable (hξ_aemeas.prodMk aestronglyMeasurable_id))
        (max B_f 0) ?_
      rw [ae_restrict_iff' measurableSet_Icc]
      refine Eventually.of_forall fun t ht ↦ ?_
      have hmem_K :
          (ξ t, t) ∈ Metric.closedBall (0 : StateDeriv n) (max M_ξ 0) ×ˢ Set.Icc (0 : ℝ) T :=
        ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact (hξ_b t ht).trans (le_max_left _ _),
          ht⟩
      exact (hB_f (ξ t, t) hmem_K).trans (le_max_left _ _)
    exact hint_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint_fα : IntervalIntegrable (fun t ↦ f (ξ t + α • g t) t) volume 0 T := by
    have hξα_pc : IsPiecewiseContinuousOn T (fun t ↦ ξ t + α • g t) :=
      hξ_pc.add (hg_pc.smul α)
    have hξα_aemeas : AEStronglyMeasurable (fun t ↦ ξ t + α • g t) (intervalMeasure T) :=
      IsPiecewiseContinuousOn.aestronglyMeasurable hξα_pc
    obtain ⟨_, ⟨M_ξα, hξα_b⟩⟩ := hξα_pc
    have : IsFiniteMeasure (intervalMeasure T) := isFiniteMeasure_intervalMeasure T
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    have hcomp_K :
        IsCompact (Metric.closedBall (0 : StateDeriv n) (max M_ξα 0) ×ˢ Set.Icc (0 : ℝ) T) :=
      (isCompact_closedBall 0 (max M_ξα 0)).prod isCompact_Icc
    obtain ⟨B_f, hB_f⟩ := hcomp_K.exists_bound_of_continuousOn hf_cont.continuousOn
    have hint_Icc : IntegrableOn (fun t ↦ f (ξ t + α • g t) t) (Set.Icc 0 T) volume := by
      refine Integrable.of_bound
        (hf_cont.comp_aestronglyMeasurable (hξα_aemeas.prodMk aestronglyMeasurable_id))
        (max B_f 0) ?_
      rw [ae_restrict_iff' measurableSet_Icc]
      refine Eventually.of_forall fun t ht ↦ ?_
      have hmem_K : (ξ t + α • g t, t) ∈
          Metric.closedBall (0 : StateDeriv n) (max M_ξα 0) ×ˢ Set.Icc (0 : ℝ) T :=
        ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact (hξα_b t ht).trans (le_max_left _ _),
          ht⟩
      exact (hB_f (ξ t + α • g t, t) hmem_K).trans (le_max_left _ _)
    exact hint_Icc.mono_set Set.Ioc_subset_Icc_self
  have h_rem_bound : ∀ t ∈ Set.Icc 0 T,
      |f (ξ t + α • g t) t - f (ξ t) t - α * pointwiseSupport subdiffF ξ g t| ≤
        α * (ε / (2 * T)) := by
    intro t ht
    have hrem := hδ_spec α ⟨hα0, hdist⟩ t ht
    dsimp only at hrem
    rw [subdiffRemainder_def, ← pointwiseSupport_def] at hrem
    exact hrem
  have h_int_eq : (integralFunctional T f (ξ + α • g) - integralFunctional T f ξ) / α -
      (∫ t in (0 : ℝ)..T, pointwiseSupport subdiffF ξ g t) =
      (∫ t in (0 : ℝ)..T,
        (f (ξ t + α • g t) t - f (ξ t) t - α * pointwiseSupport subdiffF ξ g t)) / α := by
    simp only [integralFunctional_def, Pi.add_apply, Pi.smul_apply]
    rw [← intervalIntegral.integral_sub hint_fα hint_f0]
    have hcm : α * ∫ t in (0 : ℝ)..T, pointwiseSupport subdiffF ξ g t =
        ∫ t in (0 : ℝ)..T, α * pointwiseSupport subdiffF ξ g t :=
      (intervalIntegral.integral_const_mul α _).symm
    calc
      (∫ x in (0 : ℝ)..T, f (ξ x + α • g x) x - f (ξ x) x) / α -
          ∫ t in (0 : ℝ)..T, pointwiseSupport subdiffF ξ g t =
        ((∫ x in (0 : ℝ)..T, f (ξ x + α • g x) x - f (ξ x) x) -
          α * ∫ t in (0 : ℝ)..T, pointwiseSupport subdiffF ξ g t) / α := by
        field_simp [hα0.ne']
      _ = ((∫ x in (0 : ℝ)..T, f (ξ x + α • g x) x - f (ξ x) x) -
          ∫ t in (0 : ℝ)..T, α * pointwiseSupport subdiffF ξ g t) / α := by rw [hcm]
      _ = (∫ t in (0 : ℝ)..T,
          (f (ξ t + α • g t) t - f (ξ t) t - α * pointwiseSupport subdiffF ξ g t)) / α := by
        rw [← intervalIntegral.integral_sub (hint_fα.sub hint_f0) (hint_supp.const_mul α)]
  rw [Real.dist_eq, h_int_eq, abs_div, abs_of_pos hα0, div_lt_iff₀ hα0]
  have h_norm_int : ‖∫ t in (0 : ℝ)..T,
      (f (ξ t + α • g t) t - f (ξ t) t - α * pointwiseSupport subdiffF ξ g t)‖ ≤
      (α * (ε / (2 * T))) * |T - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
      rw [Set.uIoc_of_le hT.le] at ht
      rw [Real.norm_eq_abs]
      exact h_rem_bound t (Set.Ioc_subset_Icc_self ht)
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hT] at h_norm_int
  have h_calc : (α * (ε / (2 * T))) * T = (ε / 2) * α := by
    field_simp [hT.ne']
  nlinarith [half_lt_self hε]

/-- **`Theorem 2` (`\label{10}`, lines 310–392)**: for $T > 0$ and
$\xi(t) = (x(t), z(t)) \in C_n[0, T] \times P_n[0, T]$, if $f$ is continuous, subdifferentiable,
and absolutely uniformly subdifferentiable with upper hemicontinuous subdifferential map
$t \mapsto \underline{\partial} f(\xi(t), t)$ on $[0, T]$, then
$J(x, z) = \int_0^T f(x(t), z(t), t)\,dt$ is subdifferentiable on $C_n[0, T] \times P_n[0, T]$ with
subdifferential
$\underline{\partial} J(\xi) = \{ v \in L_\infty^{2n}[0, T] \mid
v(t) \in \underline{\partial} f(\xi(t), t)\ \forall t \in [0, T] \}$
embedded in $L_2^{2n}[0, T]$. -/
theorem theorem_two_integral_subdiff {n : ℕ} {T : ℝ} (hT : 0 < T)
    {f : StateDeriv n → ℝ → ℝ} {subdiffF : StateDeriv n → ℝ → Set (StateDeriv n)}
    {x z : ℝ → Eucl n}
    (hx : TauCeti.IsPiecewiseC1On x 0 T) (hz : IsPiecewiseContinuousOn T z)
    (hf_cont : Continuous (Function.uncurry f))
    (hf_sub : ∀ t ∈ Set.Icc 0 T,
      IsSubdiffAt (fun w ↦ f w t) (pairStateDeriv (x t) (z t))
        (subdiffF (pairStateDeriv (x t) (z t)) t))
    (hf_abs : IsAbsUniformlySubdiffAlong T f
      (fun t ↦ subdiffF (pairStateDeriv (x t) (z t)) t)
      (fun t ↦ pairStateDeriv (x t) (z t)))
    (hΓ_uhc : UpperHemicontinuous
      (fun t : Set.Icc 0 T ↦ subdiffF (pairStateDeriv (x t.1) (z t.1)) t.1)) :
    IsFuncSubdiffAt T (integralFunctional T f)
      (fun t ↦ pairStateDeriv (x t) (z t))
      (integralSubdiff T subdiffF (fun t ↦ pairStateDeriv (x t) (z t))) := by
  let ξ : ℝ → StateDeriv n := fun t ↦ pairStateDeriv (x t) (z t)
  have hξ_pc : IsPiecewiseContinuousOn T ξ :=
    (isPiecewiseContinuousOn_of_isPiecewiseC1On hx).pair hz
  refine ⟨?_, convex_integralSubdiff hf_sub,
    isCompact_toWeakSpace_integralSubdiff hT.le hf_sub hΓ_uhc,
    fun g hgx hgz ↦ ?_⟩
  · obtain ⟨v₀, _, hv₀_mem, _⟩ :=
      exists_measurable_max_selector hf_sub hΓ_uhc (isPiecewiseContinuousOn_zero T)
    exact ⟨toLpProd (memLp_of_integralSubdiffFuncs hv₀_mem), v₀, hv₀_mem, rfl⟩
  · have hg_pc : IsPiecewiseContinuousOn T g := by
      have hg_eq : g = fun t ↦ pairStateDeriv (statePart (g t)) (derivPart (g t)) :=
        funext fun t ↦ (pairStateDeriv_statePart_derivPart (g t)).symm
      rw [hg_eq]
      exact (isPiecewiseContinuousOn_of_isPiecewiseC1On hgx).pair hgz
    have h_dir := hasDirDerivRight_integralFunctional hT hf_cont hf_sub hf_abs hΓ_uhc hξ_pc hg_pc
    have h_sup_eq :
        sSup ((fun v : ℝ → StateDeriv n ↦ ∫ t in (0 : ℝ)..T, ⟪v t, g t⟫_ℝ) ''
          integralSubdiffFuncs T subdiffF ξ) =
        sSup ((fun V : L2Space n T ↦ l2InnerProd T V g) '' integralSubdiff T subdiffF ξ) := by
      congr 1
      ext r
      simp only [Set.mem_image, integralSubdiff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨v, hv, rfl⟩
        refine ⟨toLpProd (memLp_of_integralSubdiffFuncs hv), ⟨v, hv, rfl⟩, ?_⟩
        rw [l2InnerProd_def]
        refine intervalIntegral.integral_congr_ae ?_
        have h_coe := (ae_restrict_iff' measurableSet_Icc).mp
          (MemLp.coeFn_toLp (memLp_of_integralSubdiffFuncs hv))
        filter_upwards [h_coe] with t ht ht_Ioc
        rw [Set.uIoc_of_le hT.le] at ht_Ioc
        rw [toLpProd_def, ht (Set.Ioc_subset_Icc_self ht_Ioc)]
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        refine ⟨v, hv, ?_⟩
        rw [l2InnerProd_def]
        refine intervalIntegral.integral_congr_ae ?_
        have h_coe := (ae_restrict_iff' measurableSet_Icc).mp
          (MemLp.coeFn_toLp (memLp_of_integralSubdiffFuncs hv))
        filter_upwards [h_coe] with t ht ht_Ioc
        rw [Set.uIoc_of_le hT.le] at ht_Ioc
        rw [toLpProd_def, ht (Set.Ioc_subset_Icc_self ht_Ioc)]
    change HasDirDerivRight (integralFunctional T f) ξ g
      (sSup ((fun V : L2Space n T ↦ l2InnerProd T V g) '' integralSubdiff T subdiffF ξ))
    rw [← h_sup_eq]
    exact h_dir

private lemma integralSubdiffFuncs_sSup_eq_integralSubdiff {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (subdiffF : StateDeriv n → ℝ → Set (StateDeriv n)) (ξ g : ℝ → StateDeriv n) :
    sSup ((fun v : ℝ → StateDeriv n ↦ ∫ t in (0 : ℝ)..T, ⟪v t, g t⟫_ℝ) ''
        integralSubdiffFuncs T subdiffF ξ) =
      sSup ((fun V : L2Space n T ↦ l2InnerProd T V g) '' integralSubdiff T subdiffF ξ) := by
  congr 1
  ext r
  simp only [Set.mem_image, integralSubdiff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨toLpProd (memLp_of_integralSubdiffFuncs hv), ⟨v, hv, rfl⟩, ?_⟩
    rw [l2InnerProd_def]
    refine intervalIntegral.integral_congr_ae ?_
    have h_coe := (ae_restrict_iff' measurableSet_Icc).mp
      (MemLp.coeFn_toLp (memLp_of_integralSubdiffFuncs hv))
    filter_upwards [h_coe] with t ht ht_Ioc
    rw [Set.uIoc_of_le hT] at ht_Ioc
    rw [toLpProd_def, ht (Set.Ioc_subset_Icc_self ht_Ioc)]
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨v, hv, ?_⟩
    rw [l2InnerProd_def]
    refine intervalIntegral.integral_congr_ae ?_
    have h_coe := (ae_restrict_iff' measurableSet_Icc).mp
      (MemLp.coeFn_toLp (memLp_of_integralSubdiffFuncs hv))
    filter_upwards [h_coe] with t ht ht_Ioc
    rw [Set.uIoc_of_le hT] at ht_Ioc
    rw [toLpProd_def, ht (Set.Ioc_subset_Icc_self ht_Ioc)]

private lemma intervalIntegrable_comp_of_pc {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {f : StateDeriv n → ℝ → ℝ} (hf_cont : Continuous (Function.uncurry f))
    {η : ℝ → StateDeriv n} (hη : IsPiecewiseContinuousOn T η) :
    IntervalIntegrable (fun t ↦ f (η t) t) volume 0 T := by
  have hη_aemeas : AEStronglyMeasurable η (intervalMeasure T) := hη.aestronglyMeasurable
  obtain ⟨_, ⟨M_η, hη_b⟩⟩ := hη
  have : IsFiniteMeasure (intervalMeasure T) := isFiniteMeasure_intervalMeasure T
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  have hcomp_K :
      IsCompact (Metric.closedBall (0 : StateDeriv n) (max M_η 0) ×ˢ Set.Icc (0 : ℝ) T) :=
    (isCompact_closedBall 0 (max M_η 0)).prod isCompact_Icc
  obtain ⟨B_f, hB_f⟩ := hcomp_K.exists_bound_of_continuousOn hf_cont.continuousOn
  have hint_Icc : IntegrableOn (fun t ↦ f (η t) t) (Set.Icc 0 T) volume := by
    refine Integrable.of_bound
      (hf_cont.comp_aestronglyMeasurable (hη_aemeas.prodMk aestronglyMeasurable_id))
      (max B_f 0) ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    refine Eventually.of_forall fun t ht ↦ ?_
    have hmem_K : (η t, t) ∈
        Metric.closedBall (0 : StateDeriv n) (max M_η 0) ×ˢ Set.Icc (0 : ℝ) T :=
      ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact (hη_b t ht).trans (le_max_left _ _),
        ht⟩
    exact (hB_f (η t, t) hmem_K).trans (le_max_left _ _)
  exact hint_Icc.mono_set Set.Ioc_subset_Icc_self

/-- **`Theorem 2` (Lebesgue Dominated Convergence variant)**: when $f(\cdot, t)$ is locally
Lipschitz with uniform constant $L$ along $\xi([0, T])$ (covering standard nonsmooth integrands such
as $|x(t)|$ on crossing trajectories), subdifferentiability of $J(\xi)$ follows directly via
Lebesgue's dominated convergence theorem without requiring uniform-in-$t$ remainder decay on
kinks. -/
theorem theorem_two_integral_subdiff_of_locallyLipschitz {n : ℕ} {T : ℝ} (hT : 0 < T)
    {f : StateDeriv n → ℝ → ℝ} {subdiffF : StateDeriv n → ℝ → Set (StateDeriv n)}
    {x z : ℝ → Eucl n} {L : ℝ≥0} {r : ℝ} (hr : 0 < r)
    (hx : TauCeti.IsPiecewiseC1On x 0 T) (hz : IsPiecewiseContinuousOn T z)
    (hf_cont : Continuous (Function.uncurry f))
    (hf_sub : ∀ t ∈ Set.Icc 0 T,
      IsSubdiffAt (fun w ↦ f w t) (pairStateDeriv (x t) (z t))
        (subdiffF (pairStateDeriv (x t) (z t)) t))
    (hf_lip : ∀ t ∈ Set.Icc 0 T,
      LipschitzOnWith L (fun w ↦ f w t) (Metric.ball (pairStateDeriv (x t) (z t)) r))
    (hΓ_uhc : UpperHemicontinuous
      (fun t : Set.Icc 0 T ↦ subdiffF (pairStateDeriv (x t.1) (z t.1)) t.1)) :
    IsFuncSubdiffAt T (integralFunctional T f)
      (fun t ↦ pairStateDeriv (x t) (z t))
      (integralSubdiff T subdiffF (fun t ↦ pairStateDeriv (x t) (z t))) := by
  let ξ : ℝ → StateDeriv n := fun t ↦ pairStateDeriv (x t) (z t)
  have hξ_pc : IsPiecewiseContinuousOn T ξ :=
    (isPiecewiseContinuousOn_of_isPiecewiseC1On hx).pair hz
  refine ⟨?_, convex_integralSubdiff hf_sub,
    isCompact_toWeakSpace_integralSubdiff hT.le hf_sub hΓ_uhc, fun g hgx hgz ↦ ?_⟩
  · obtain ⟨v₀, _, hv₀_mem, _⟩ :=
      exists_measurable_max_selector hf_sub hΓ_uhc (isPiecewiseContinuousOn_zero T)
    exact ⟨toLpProd (memLp_of_integralSubdiffFuncs hv₀_mem), v₀, hv₀_mem, rfl⟩
  · have hg_pc : IsPiecewiseContinuousOn T g := by
      have hg_eq : g = fun t ↦ pairStateDeriv (statePart (g t)) (derivPart (g t)) :=
        funext fun t ↦ (pairStateDeriv_statePart_derivPart (g t)).symm
      rw [hg_eq]
      exact (isPiecewiseContinuousOn_of_isPiecewiseC1On hgx).pair hgz
    rw [← integralSubdiffFuncs_sSup_eq_integralSubdiff hT.le subdiffF ξ g]
    rw [← integral_pointwiseSupport_eq_sSup hT.le hf_sub hΓ_uhc hg_pc]
    rw [hasDirDerivRight_def, intervalIntegral.integral_of_le hT.le]
    have ⟨_, ⟨M_g, hg_bound⟩⟩ := hg_pc
    let M₀ : ℝ := max M_g 0 + 1
    have hM₀_pos : 0 < M₀ := by positivity
    let α₀ : ℝ := r / M₀
    have hα₀_pos : 0 < α₀ := div_pos hr hM₀_pos
    let F_diff : ℝ → ℝ → ℝ := fun α t ↦ (f (ξ t + α • g t) t - f (ξ t) t) / α
    let bound : ℝ → ℝ := fun _ ↦ (L : ℝ) * M₀
    have hint_supp : IntervalIntegrable (pointwiseSupport subdiffF ξ g) volume 0 T :=
      intervalIntegrable_pointwiseSupport hT.le hf_sub hΓ_uhc hg_pc
    have hF_meas : ∀ᶠ α in 𝓝[>] (0 : ℝ),
        AEStronglyMeasurable (F_diff α) (volume.restrict (Set.Ioc 0 T)) := by
      filter_upwards [Ioo_mem_nhdsGT hα₀_pos] with α hα
      have hint_fα : IntervalIntegrable (fun t ↦ f (ξ t + α • g t) t) volume 0 T :=
        intervalIntegrable_comp_of_pc hT.le hf_cont (hξ_pc.add (hg_pc.smul α))
      have hint_f0 : IntervalIntegrable (fun t ↦ f (ξ t) t) volume 0 T :=
        intervalIntegrable_comp_of_pc hT.le hf_cont hξ_pc
      have hsub : AEStronglyMeasurable (fun t ↦ f (ξ t + α • g t) t - f (ξ t) t)
          (volume.restrict (Set.Ioc 0 T)) :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp (hint_fα.sub hint_f0)).1
      simpa [F_diff, div_eq_mul_inv] using hsub.mul_const α⁻¹
    have h_bound : ∀ᶠ α in 𝓝[>] (0 : ℝ),
        ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)), ‖F_diff α t‖ ≤ bound t := by
      filter_upwards [Ioo_mem_nhdsGT hα₀_pos] with α hα
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine Eventually.of_forall fun t ht ↦ ?_
      have ht_Icc : t ∈ Set.Icc 0 T := Set.Ioc_subset_Icc_self ht
      have hξ_mem : ξ t ∈ Metric.ball (ξ t) r := Metric.mem_ball_self hr
      have hξα_mem : ξ t + α • g t ∈ Metric.ball (ξ t) r := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos hα.1]
        have hg_lt : ‖g t‖ < M₀ :=
          lt_of_le_of_lt ((hg_bound t ht_Icc).trans (le_max_left M_g 0)) (lt_add_one _)
        calc
          α * ‖g t‖ ≤ α * M₀ := mul_le_mul_of_nonneg_left hg_lt.le hα.1.le
          _ < α₀ * M₀ := mul_lt_mul_of_pos_right hα.2 hM₀_pos
          _ = r := div_mul_cancel₀ r hM₀_pos.ne'
      have hlip_t := (hf_lip t ht_Icc).dist_le_mul (ξ t + α • g t) hξα_mem (ξ t) hξ_mem
      rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_pos hα.1] at hlip_t
      dsimp only [F_diff, bound]
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hα.1, div_le_iff₀ hα.1]
      calc
        |f (ξ t + α • g t) t - f (ξ t) t| ≤ (L : ℝ) * (α * ‖g t‖) := hlip_t
        _ ≤ (L : ℝ) * (α * M₀) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left ((hg_bound t ht_Icc).trans (le_max_left M_g 0) |>.trans
            (le_add_of_nonneg_right zero_le_one)) hα.1.le) L.coe_nonneg
        _ = (L : ℝ) * M₀ * α := by ring
    have bound_int : Integrable bound (volume.restrict (Set.Ioc 0 T)) :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have h_lim : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)),
        Tendsto (fun α ↦ F_diff α t) (𝓝[>] (0 : ℝ)) (𝓝 (pointwiseSupport subdiffF ξ g t)) := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine Eventually.of_forall fun t ht ↦ ?_
      have h_sub_t := (hf_sub t (Set.Ioc_subset_Icc_self ht)).2.2.2 (g t)
      simpa [F_diff, hasDirDerivRight_def, pointwiseSupport] using h_sub_t
    have h_dct :=
      tendsto_integral_filter_of_dominated_convergence bound hF_meas h_bound bound_int h_lim
    refine h_dct.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α hα
    have hint_fα : IntervalIntegrable (fun t ↦ f (ξ t + α • g t) t) volume 0 T :=
      intervalIntegrable_comp_of_pc hT.le hf_cont (hξ_pc.add (hg_pc.smul α))
    have hint_f0 : IntervalIntegrable (fun t ↦ f (ξ t) t) volume 0 T :=
      intervalIntegrable_comp_of_pc hT.le hf_cont hξ_pc
    simp only [integralFunctional_def, Pi.add_apply, Pi.smul_apply, F_diff]
    have h_int_sub :
        (∫ t in (0 : ℝ)..T, f (ξ t + α • g t) t) - ∫ t in (0 : ℝ)..T, f (ξ t) t =
          ∫ t in (0 : ℝ)..T, (f (ξ t + α • g t) t - f (ξ t) t) :=
      (intervalIntegral.integral_sub hint_fα hint_f0).symm
    rw [h_int_sub, intervalIntegral.integral_of_le hT.le, integral_div]

end Papers.arxiv_2205_01093
