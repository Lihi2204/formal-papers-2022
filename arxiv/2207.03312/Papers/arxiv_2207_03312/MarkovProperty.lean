module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julio Backhoff-Veraguas, Clara Unterberger,
   "On the specific relative entropy between martingale diffusions on the line",
   arXiv:2207.03312v2, https://arxiv.org/abs/2207.03312, DOI: https://doi.org/10.1214/23-ecp548.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.StrongMarkov
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Composition.Prod
public import Papers.arxiv_2207_03312.MarkovSDE

import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Process.Stopping

/-!
# Time-Homogeneous Markov Property on Uniform Grids for Martingale Diffusions

This module establishes the time-homogeneous Markov transition kernel and uniform-grid
factorizations for canonical martingale diffusions $dM_t = \sigma(M_t)\,\mathrm{d}B_t$ on $[0, 1]$
under `Papers.«arxiv-2207.03312».IsBoundedC2Coeff`:

1. **Time-homogeneous Markov transition kernel (`Papers.«arxiv-2207.03312».diffKernel`)**:
   - `diffKernel σ Δu : Kernel ℝ ℝ` pushes forward `Measure.dirac x × stdWienerMeasure` along
     `p ↦ lampertiPathFlow σ p.1 p.2 Δu`, proving `IsMarkovKernel` unconditionally and
     `diffKernel σ Δu x = (canonicalDiffLaw σ x).map (coordProc Δu)` under `IsBoundedC2Coeff`.
2. **Shifted Brownian driver and path-flow cocycle**:
   - `Papers.«arxiv-2207.03312».shiftedWienerRestrict t₀` has law `stdWienerMeasure` on
     `stdWienerInfinitePi` and is independent of `ℱ t₀` for the natural filtration of
     `gluedWienerProcess`.
   - `Papers.«arxiv-2207.03312».canonicalDiffProcess_add_unitInterval`:
     `canonicalDiffProcess σ x (t₀ + unitInterval.toNNReal Δu) ω = lampertiPathFlow σ
     (canonicalDiffProcess σ x t₀ ω) (shiftedWienerRestrict t₀ ω) Δu`.
3. **Composition-product (`compProd`) Markov factorizations on uniform grids**:
   - `Papers.«arxiv-2207.03312».map_pair_lampertiPathFlow_eq_compProd`: general
     independence-to-`compProd` bridge for `lampertiPathFlow`.
   - `Papers.«arxiv-2207.03312».canonicalDiffLaw_map_gridPair_eq_compProd`: consecutive grid pair
     laws `(X_{k/n}, X_{(k+1)/n})` factor as `(marginal k) ⊗ₘ diffKernel σ (gridTime n 1)`.
   - `Papers.«arxiv-2207.03312».canonicalDiffLaw_map_gridPrefix_snoc` and
     `Papers.«arxiv-2207.03312».canonicalDiffLaw_map_droppedPrefix_snoc`: recursive Markov chain
     factorizations for both full prefixes `(X_0, …, X_{m/n})` and dropped-initial prefixes
     `(X_{1/n}, …, X_{m/n})`.

## Main declarations

* `Papers.«arxiv-2207.03312».diffKernel`, `Papers.«arxiv-2207.03312».diffKernel_def`,
  `Papers.«arxiv-2207.03312».diffKernel_apply`, `Papers.«arxiv-2207.03312».diffKernel_zero`,
  `Papers.«arxiv-2207.03312».lintegral_diffKernel`.
* `Papers.«arxiv-2207.03312».shiftedWienerRestrict`,
  `Papers.«arxiv-2207.03312».hasLaw_shiftedWienerRestrict`,
  `Papers.«arxiv-2207.03312».indepFun_shiftedWienerRestrict`,
  `Papers.«arxiv-2207.03312».canonicalDiffProcess_add_unitInterval`.
* `Papers.«arxiv-2207.03312».map_pair_lampertiPathFlow_eq_compProd`,
  `Papers.«arxiv-2207.03312».canonicalDiffLaw_map_gridPair_eq_compProd`.
* `Papers.«arxiv-2207.03312».finSnocMeasEquiv`,
  `Papers.«arxiv-2207.03312».measurePreserving_finSnocMeasEquiv`,
  `Papers.«arxiv-2207.03312».gridPrefixEval`,
  `Papers.«arxiv-2207.03312».canonicalDiffLaw_map_gridPrefix_zero`,
  `Papers.«arxiv-2207.03312».canonicalDiffLaw_map_gridPrefix_snoc`,
  `Papers.«arxiv-2207.03312».droppedPrefixEval`,
  `Papers.«arxiv-2207.03312».canonicalDiffLaw_map_droppedPrefix_one`,
  `Papers.«arxiv-2207.03312».canonicalDiffLaw_map_droppedPrefix_snoc`.

## Source correspondence

* `arXiv:2207.03312v2` (`Preprint.tex`):
  * Section 2 Markov and time-homogeneity properties (ll. 274–281):
    `diffKernel`, `canonicalDiffLaw_map_gridPair_eq_compProd`,
    `canonicalDiffLaw_map_gridPrefix_snoc`.
  * Section 3 dropped-initial joint law factorization (Footnote 1 & l. 434):
    `droppedPrefixEval`, `canonicalDiffLaw_map_droppedPrefix_one`,
    `canonicalDiffLaw_map_droppedPrefix_snoc`.
-/

public section

namespace Papers.arxiv_2207_03312

open ProbabilityTheory Filter MeasureTheory Set Real TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

noncomputable section

/-! ### 1. Time-homogeneous Markov transition kernel -/

section DiffKernel

/-- Time-homogeneous Markov transition kernel for the martingale diffusion
$dM_t = \sigma(M_t)\,\mathrm{d}B_t$ over time increment `Δu : unitInterval` (defaulting to
`Kernel.id` outside the `IsBoundedC2Coeff` domain so `IsMarkovKernel` holds unconditionally). -/
noncomputable def diffKernel (σ : ℝ → ℝ) (Δu : unitInterval) : Kernel ℝ ℝ := by
  classical
  exact if ∃ δ L, IsBoundedC2Coeff δ L σ then
    (Kernel.id ×ₖ Kernel.const ℝ (stdWienerMeasure : Measure C(unitInterval, ℝ))).map
      (fun p : ℝ × C(unitInterval, ℝ) ↦ lampertiPathFlow σ p.1 p.2 Δu)
  else Kernel.id

/-- Definitional expansion of `diffKernel`. -/
theorem diffKernel_def (σ : ℝ → ℝ) (Δu : unitInterval) :
    diffKernel σ Δu = by
      classical
      exact if ∃ δ L, IsBoundedC2Coeff δ L σ then
        (Kernel.id ×ₖ Kernel.const ℝ (stdWienerMeasure : Measure C(unitInterval, ℝ))).map
          (fun p : ℝ × C(unitInterval, ℝ) ↦ lampertiPathFlow σ p.1 p.2 Δu)
      else Kernel.id := by
  rfl

/-- Explicit `Kernel.map` form of `diffKernel σ Δu` under `IsBoundedC2Coeff δ L σ`. -/
theorem diffKernel_eq_map_of_isBoundedC2Coeff {δ L : ℝ} {σ : ℝ → ℝ} (hσ : IsBoundedC2Coeff δ L σ)
    (Δu : unitInterval) :
    diffKernel σ Δu =
      (Kernel.id ×ₖ Kernel.const ℝ (stdWienerMeasure : Measure C(unitInterval, ℝ))).map
        (fun p : ℝ × C(unitInterval, ℝ) ↦ lampertiPathFlow σ p.1 p.2 Δu) := by
  classical
  rw [diffKernel_def]
  split_ifs with h'
  · rfl
  · exact False.elim (h' ⟨δ, L, hσ⟩)

/-- `diffKernel σ Δu` is always a Markov kernel. -/
instance instIsMarkovKernelDiffKernel (σ : ℝ → ℝ) (Δu : unitInterval) :
    IsMarkovKernel (diffKernel σ Δu) := by
  classical
  by_cases h : ∃ δ L, IsBoundedC2Coeff δ L σ
  · obtain ⟨δ, L, hσ⟩ := h
    rw [diffKernel_eq_map_of_isBoundedC2Coeff hσ]
    exact Kernel.IsMarkovKernel.map _ (measurable_lampertiPathFlow_eval hσ Δu)
  · rw [diffKernel_def]
    split_ifs
    infer_instance

/-- Pointwise evaluation of `diffKernel σ Δu x`: it coincides with the time-`Δu` marginal of
`canonicalDiffLaw σ x` under `IsBoundedC2Coeff`. -/
theorem diffKernel_apply {δ L : ℝ} {σ : ℝ → ℝ} (hσ : IsBoundedC2Coeff δ L σ)
    (Δu : unitInterval) (x : ℝ) :
    diffKernel σ Δu x = (canonicalDiffLaw σ x).map (coordProc Δu) := by
  have hm_ev := measurable_lampertiPathFlow_eval hσ Δu
  have hm_flow : Measurable (lampertiPathFlow σ x) := (continuous_lampertiPathFlow hσ x).measurable
  rw [diffKernel_eq_map_of_isBoundedC2Coeff hσ,
    Kernel.map_apply _ hm_ev x, canonicalDiffLaw_def,
    Measure.map_map (measurable_coordProc Δu) hm_flow]
  ext s hs
  rw [Measure.map_apply hm_ev hs, Measure.map_apply ((measurable_coordProc Δu).comp hm_flow) hs,
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.prod_apply (hm_ev hs),
    lintegral_dirac]
  rfl

/-- At increment `Δu = 0`, `diffKernel σ 0 x = Measure.dirac x` under `IsBoundedC2Coeff`. -/
theorem diffKernel_zero {δ L : ℝ} {σ : ℝ → ℝ} (hσ : IsBoundedC2Coeff δ L σ) (x : ℝ) :
    diffKernel σ 0 x = Measure.dirac x := by
  rw [diffKernel_apply hσ, canonicalDiffLaw_map_coordProc_zero hσ]

/-- Lebesgue integral against `diffKernel σ Δu x` expressed via `canonicalDiffLaw σ x`. -/
theorem lintegral_diffKernel {δ L : ℝ} {σ : ℝ → ℝ} (hσ : IsBoundedC2Coeff δ L σ)
    (Δu : unitInterval) (x : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂(diffKernel σ Δu x) = ∫⁻ γ, f (γ Δu) ∂(canonicalDiffLaw σ x) := by
  rw [diffKernel_apply hσ, lintegral_map hf (measurable_coordProc Δu)]
  rfl

end DiffKernel

/-! ### 2. Shifted Brownian driver and path-flow cocycle -/

section ShiftedCocycle

/-- Pathwise continuity of `t ↦ shiftedBrownian gluedWienerProcess (fun _ ↦ t₀) t ω`. -/
theorem continuous_shiftedBrownian_const (t₀ : ℝ≥0) (ω : ℕ → C(unitInterval, ℝ)) :
    Continuous (fun t : ℝ≥0 ↦
      shiftedBrownian gluedWienerProcess (fun _ ↦ (t₀ : WithTop ℝ≥0)) t ω) :=
  ((continuous_gluedWienerProcess ω).comp (continuous_id.add continuous_const)).sub continuous_const

/-- Post-`t₀` Brownian increment path on `[0, 1]` for `gluedWienerProcess`:
$u \mapsto W_{t_0 + u} - W_{t_0}$. -/
def shiftedWienerRestrict (t₀ : ℝ≥0) : (ℕ → C(unitInterval, ℝ)) → C(unitInterval, ℝ) :=
  unitIntervalRestrict
    (shiftedBrownian gluedWienerProcess (fun _ ↦ (t₀ : WithTop ℝ≥0)))
    (continuous_shiftedBrownian_const t₀)

/-- Definitional expansion of `shiftedWienerRestrict`. -/
theorem shiftedWienerRestrict_def (t₀ : ℝ≥0) :
    shiftedWienerRestrict t₀ =
      unitIntervalRestrict
        (shiftedBrownian gluedWienerProcess (fun _ ↦ (t₀ : WithTop ℝ≥0)))
        (continuous_shiftedBrownian_const t₀) := by
  rfl

/-- Pointwise evaluation of `shiftedWienerRestrict`. -/
@[simp, grind =]
theorem shiftedWienerRestrict_apply (t₀ : ℝ≥0) (ω : ℕ → C(unitInterval, ℝ)) (u : unitInterval) :
    shiftedWienerRestrict t₀ ω u =
      gluedWienerProcess (unitInterval.toNNReal u + t₀) ω - gluedWienerProcess t₀ ω := by
  rw [shiftedWienerRestrict_def, unitIntervalRestrict_apply]
  rfl

/-- `shiftedWienerRestrict t₀` is measurable with respect to the σ-algebra generated by the
post-`t₀` shifted Brownian process. -/
theorem measurable_shiftedWienerRestrict_comap (t₀ : ℝ≥0) :
    @Measurable (ℕ → C(unitInterval, ℝ)) C(unitInterval, ℝ)
      (MeasurableSpace.comap
        (fun ω s ↦ shiftedBrownian gluedWienerProcess (fun _ ↦ (t₀ : WithTop ℝ≥0)) s ω)
        inferInstance)
      _ (shiftedWienerRestrict t₀) := by
  have hmsp : (ContinuousMap.measurableSpace : MeasurableSpace C(unitInterval, ℝ)) =
      ⨆ t : unitInterval, (inferInstance : MeasurableSpace ℝ).comap (coordProc t) :=
    measurableSpace_continuousMap_eq_iSup_comap_coordProc
  rw [measurable_iff_comap_le, hmsp, MeasurableSpace.comap_iSup, iSup_le_iff]
  intro t
  rw [MeasurableSpace.comap_comp]
  have hcomp : coordProc t ∘ shiftedWienerRestrict t₀ =
      Function.eval (unitInterval.toNNReal t) ∘
        (fun ω s ↦ shiftedBrownian gluedWienerProcess (fun _ ↦ (t₀ : WithTop ℝ≥0)) s ω) := by
    ext ω
    change shiftedWienerRestrict t₀ ω t =
      shiftedBrownian gluedWienerProcess (fun _ ↦ (t₀ : WithTop ℝ≥0)) (unitInterval.toNNReal t) ω
    rw [shiftedWienerRestrict_apply, shiftedBrownian_const]
  rw [hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_pi_apply (unitInterval.toNNReal t)).comap_le

/-- Borel measurability of `shiftedWienerRestrict t₀` on `ℕ → C(unitInterval, ℝ)`. -/
@[fun_prop]
theorem measurable_shiftedWienerRestrict (t₀ : ℝ≥0) : Measurable (shiftedWienerRestrict t₀) := by
  have hle :
      MeasurableSpace.comap
          (fun ω s ↦ shiftedBrownian gluedWienerProcess (fun _ ↦ (t₀ : WithTop ℝ≥0)) s ω)
          inferInstance ≤
        (inferInstance : MeasurableSpace (ℕ → C(unitInterval, ℝ))) :=
    (measurable_pi_iff.mpr fun s ↦
      (measurable_gluedWienerProcess (s + t₀)).sub (measurable_gluedWienerProcess t₀)).comap_le
  exact (measurable_shiftedWienerRestrict_comap t₀).mono hle le_rfl

/-- Under `stdWienerInfinitePi`, `shiftedWienerRestrict t₀` has law `stdWienerMeasure`. -/
theorem hasLaw_shiftedWienerRestrict (t₀ : ℝ≥0) :
    HasLaw (shiftedWienerRestrict t₀) stdWienerMeasure stdWienerInfinitePi := by
  let hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ := Filtration.natural gluedWienerProcess hm
  let hW := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  have hpre := hW.isPreBrownianReal_shiftedBrownian (.of_forall continuous_gluedWienerProcess)
    (isStoppingTime_const ℱ t₀) (.of_forall fun _ ↦ WithTop.coe_ne_top)
  rw [shiftedWienerRestrict_def]
  exact hasLaw_unitIntervalRestrict_stdWienerMeasure hpre (continuous_shiftedBrownian_const t₀)

/-- Any random variable measurable with respect to `ℱ t₀` is independent of
`shiftedWienerRestrict t₀` under `stdWienerInfinitePi`. -/
theorem indepFun_shiftedWienerRestrict (t₀ : ℝ≥0) {E : Type*} [MeasurableSpace E]
    {X : (ℕ → C(unitInterval, ℝ)) → E}
    (hX : @Measurable (ℕ → C(unitInterval, ℝ)) E
      (Filtration.natural gluedWienerProcess
        (fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable) t₀) _ X) :
    IndepFun X (shiftedWienerRestrict t₀) stdWienerInfinitePi := by
  let hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ := Filtration.natural gluedWienerProcess hm
  let hW := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  have hτ : IsStoppingTime ℱ (fun _ ↦ (t₀ : WithTop ℝ≥0)) := isStoppingTime_const ℱ t₀
  have hind := hW.indep_shiftedBrownian_stoppedMeasurableSpace continuous_gluedWienerProcess hτ
    (.of_forall fun _ ↦ WithTop.coe_ne_top)
  rw [IsStoppingTime.measurableSpace_const] at hind
  exact indep_of_indep_of_le hind.symm hX.comap_le
    (measurable_shiftedWienerRestrict_comap t₀).comap_le

/-- Path-flow cocycle identity: for every `t₀ : ℝ≥0` and `Δu : unitInterval`,
`canonicalDiffProcess σ x (t₀ + unitInterval.toNNReal Δu) ω = lampertiPathFlow σ
(canonicalDiffProcess σ x t₀ ω) (shiftedWienerRestrict t₀ ω) Δu`. -/
theorem canonicalDiffProcess_add_unitInterval {δ L : ℝ} {σ : ℝ → ℝ} (hσ : IsBoundedC2Coeff δ L σ)
    (x : ℝ) (t₀ : ℝ≥0) (Δu : unitInterval) (ω : ℕ → C(unitInterval, ℝ)) :
    canonicalDiffProcess σ x (t₀ + unitInterval.toNNReal Δu) ω =
      lampertiPathFlow σ (canonicalDiffProcess σ x t₀ ω) (shiftedWienerRestrict t₀ ω) Δu := by
  let b := lampertiReducedDrift 0 σ 0
  let y₀ := lampertiTransform σ 0 x
  let Yt := pathwiseAdditiveSDESolution b y₀ (fun s ↦ gluedWienerProcess s ω) t₀
  have hlip := lipschitzWith_lampertiReducedDrift_zero hσ 0
  have hK : 0 ≤ (L / (2 * δ)) := div_nonneg hσ.L_pos.le (mul_pos two_pos hσ.delta_pos).le
  have hb : ∀ y₁ y₂, |b y₁ - b y₂| ≤ (L / (2 * δ)) * |y₁ - y₂| := fun y₁ y₂ ↦ by
    have h := hlip.dist_le_mul y₁ y₂
    simpa only [Real.dist_eq, NNReal.coe_mk] using h
  have hadd := hlip.pathwiseAdditiveSDESolution_add y₀ (continuous_gluedWienerProcess ω) t₀
    (unitInterval.toNNReal Δu)
  have hw1_cont : Continuous (fun u : ℝ≥0 ↦ gluedWienerProcess (t₀ + u) ω) :=
    (continuous_gluedWienerProcess ω).comp (continuous_const.add continuous_id)
  have hw2_cont : Continuous (unitPathExtend (shiftedWienerRestrict t₀ ω)) :=
    continuous_unitPathExtend (shiftedWienerRestrict t₀ ω)
  have hsol1 := hlip.solvesPathwiseAdditiveSDE_pathwiseAdditiveSDESolution Yt hw1_cont
  have hsol2 := hlip.solvesPathwiseAdditiveSDE_pathwiseAdditiveSDESolution Yt hw2_cont
  have hΔ : ∀ s ≤ (1 : ℝ≥0),
      |(gluedWienerProcess (t₀ + s) ω - gluedWienerProcess (t₀ + 0) ω) -
          (unitPathExtend (shiftedWienerRestrict t₀ ω) s -
            unitPathExtend (shiftedWienerRestrict t₀ ω) 0)| ≤ 0 := fun s hs ↦ by
    have hs1 : unitPathExtend (shiftedWienerRestrict t₀ ω) s =
        gluedWienerProcess (s + t₀) ω - gluedWienerProcess t₀ ω := by
      rw [unitPathExtend_of_le_one (shiftedWienerRestrict t₀ ω) hs, shiftedWienerRestrict_apply]
      rfl
    have hs0 : unitPathExtend (shiftedWienerRestrict t₀ ω) 0 = 0 := by
      rw [unitPathExtend_zero, shiftedWienerRestrict_apply, unitInterval.toNNReal_zero, zero_add,
        sub_self]
    rw [hs1, hs0, add_zero, sub_zero, add_comm s t₀, sub_self, abs_zero]
  have hΔu_le : unitInterval.toNNReal Δu ≤ 1 := NNReal.coe_le_coe.mp (unitInterval.le_one Δu)
  have hgron := abs_sub_le_of_solvesPathwiseAdditiveSDE_of_bound hK hb hsol1 hsol2
    (T := 1) (Δ := 0) hΔ hΔu_le
  rw [sub_self, abs_zero, add_zero, mul_zero] at hgron
  have heq : pathwiseAdditiveSDESolution b Yt (fun u ↦ gluedWienerProcess (t₀ + u) ω)
        (unitInterval.toNNReal Δu) =
      pathwiseAdditiveSDESolution b Yt (unitPathExtend (shiftedWienerRestrict t₀ ω))
        (unitInterval.toNNReal Δu) :=
    sub_eq_zero.mp (abs_nonpos_iff.mp hgron)
  have hΛΨ : lampertiTransform σ 0 (canonicalDiffProcess σ x t₀ ω) = Yt := by
    rw [canonicalDiffProcess_apply]
    exact lampertiTransform_lampertiInv hσ 0 Yt
  rw [canonicalDiffProcess_apply, hadd, heq, lampertiPathFlow_apply hσ, hΛΨ]

end ShiftedCocycle

/-! ### 3. General independence-to-`compProd` bridge and Markov grid factorizations -/

section MarkovFactorization

private lemma diffKernel_apply_set {δ L : ℝ} {σ : ℝ → ℝ} (hσ : IsBoundedC2Coeff δ L σ)
    (Δu : unitInterval) (x : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    diffKernel σ Δu x s =
      (stdWienerMeasure : Measure C(unitInterval, ℝ))
        ((fun w ↦ lampertiPathFlow σ x w Δu) ⁻¹' s) := by
  have hflow_ev := measurable_lampertiPathFlow_eval hσ Δu
  rw [diffKernel_eq_map_of_isBoundedC2Coeff hσ, Kernel.map_apply' _ hflow_ev _ hs,
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.prod_apply (hflow_ev hs),
    lintegral_dirac']
  · congr 1
  · exact measurable_measure_prodMk_left (hflow_ev hs)

private lemma map_pair_comp_eq_compProd {Ω E β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [MeasurableSpace β] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → E} (hX : Measurable X) {Y : Ω → β} (hY_meas : Measurable Y)
    {ν : Measure β} [IsProbabilityMeasure ν] (hY : P.map Y = ν)
    (hind : IndepFun X Y P)
    {g : E → β → γ} (hg : Measurable (Function.uncurry g))
    {κ : Kernel E γ} [IsSFiniteKernel κ]
    (hκ : ∀ (e : E) {t : Set γ}, MeasurableSet t → κ e t = ν (g e ⁻¹' t)) :
    P.map (fun ω ↦ (X ω, g (X ω) (Y ω))) = (P.map X) ⊗ₘ κ := by
  have hF : Measurable (fun p : E × β ↦ (p.1, g p.1 p.2)) := measurable_fst.prodMk hg
  have hcomp : P.map (fun ω ↦ (X ω, g (X ω) (Y ω))) =
      (P.map (fun ω ↦ (X ω, Y ω))).map (fun p : E × β ↦ (p.1, g p.1 p.2)) :=
    (Measure.map_map hF (hX.prodMk hY_meas)).symm
  have hprod : P.map (fun ω ↦ (X ω, Y ω)) = (P.map X).prod ν := by
    rw [hind.map_prod_eq_prod_map_map hX.aemeasurable hY_meas.aemeasurable, hY]
  rw [hcomp, hprod]
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hF hs, Measure.prod_apply (hF hs), Measure.compProd_apply hs]
  refine lintegral_congr_ae (.of_forall fun e ↦ ?_)
  dsimp only
  rw [hκ e (measurable_prodMk_left hs)]
  rfl

/-- General Markov transition `compProd` identity for independent past `X` and future Wiener driver
`Y`: pushing forward along `(X, lampertiPathFlow σ (last ∘ X) Y Δu)` produces
`(P.map X) ⊗ₘ ((diffKernel σ Δu).comap last hlast)`. -/
theorem map_pair_lampertiPathFlow_eq_compProd {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {δ L : ℝ} {σ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ) {X : Ω → E} (hX : Measurable X) {last : E → ℝ}
    (hlast : Measurable last) {Y : Ω → C(unitInterval, ℝ)} (hY_meas : Measurable Y)
    (hY : HasLaw Y stdWienerMeasure P) (hind : IndepFun X Y P) (Δu : unitInterval) :
    P.map (fun ω ↦ (X ω, lampertiPathFlow σ (last (X ω)) (Y ω) Δu)) =
      (P.map X) ⊗ₘ ((diffKernel σ Δu).comap last hlast) := by
  have hY_eq : P.map Y = (stdWienerMeasure : Measure C(unitInterval, ℝ)) := hY.map_eq
  have hflow_ev : Measurable (fun p : ℝ × C(unitInterval, ℝ) ↦ lampertiPathFlow σ p.1 p.2 Δu) :=
    measurable_lampertiPathFlow_eval hσ Δu
  have hg : Measurable (Function.uncurry fun e w ↦ lampertiPathFlow σ (last e) w Δu) := by
    change Measurable ((fun p : ℝ × C(unitInterval, ℝ) ↦ lampertiPathFlow σ p.1 p.2 Δu) ∘
      fun p : E × C(unitInterval, ℝ) ↦ (last p.1, p.2))
    exact hflow_ev.comp ((hlast.comp measurable_fst).prodMk measurable_snd)
  have hκ : ∀ (e : E) {t : Set ℝ}, MeasurableSet t →
      ((diffKernel σ Δu).comap last hlast) e t =
        (stdWienerMeasure : Measure C(unitInterval, ℝ))
          ((fun w ↦ lampertiPathFlow σ (last e) w Δu) ⁻¹' t) := by
    intro e t ht
    rw [Kernel.comap_apply, diffKernel_apply_set hσ Δu (last e) ht]
  exact map_pair_comp_eq_compProd (g := fun e w ↦ lampertiPathFlow σ (last e) w Δu)
    (κ := (diffKernel σ Δu).comap last hlast) hX hY_meas hY_eq hind hg hκ

private lemma stronglyAdapted_canonicalDiffProcess {δ L : ℝ} {σ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ) (x : ℝ) :
    StronglyAdapted
      (Filtration.natural gluedWienerProcess
        (fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable))
      (canonicalDiffProcess σ x) :=
  (solvesMartingaleDiffSDE_canonicalDiffProcess hσ x).stronglyAdapted

private lemma gridTime_one_val {n : ℕ} (hn : 0 < n) :
    ((1 : Fin (n + 1)) : ℕ) = 1 :=
  Nat.mod_eq_of_lt (Nat.succ_lt_succ hn)

private lemma toNNReal_gridTime_add_one {n m : ℕ} (hm : m + 1 ≤ n) :
    unitInterval.toNNReal (gridTime n ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩) +
        unitInterval.toNNReal (gridTime n 1) =
      unitInterval.toNNReal (gridTime n ⟨m + 1, Nat.lt_succ_of_le hm⟩) := by
  have hn : 0 < n := Nat.lt_of_lt_of_le (Nat.succ_pos m) hm
  ext
  simp only [NNReal.coe_add, unitInterval.coe_toNNReal,
    gridTime_coe_of_ne_zero hn.ne', gridTime_one_val hn]
  push_cast
  ring

private lemma toNNReal_gridTime_castSucc_add_one {n : ℕ} (k : Fin n) :
    unitInterval.toNNReal (gridTime n k.castSucc) + unitInterval.toNNReal (gridTime n 1) =
      unitInterval.toNNReal (gridTime n k.succ) := by
  have hk : k.castSucc = ⟨k.1, Nat.lt_succ_of_le (Nat.le_of_lt k.isLt)⟩ := rfl
  have hks : k.succ = ⟨k.1 + 1, Nat.lt_succ_of_le k.isLt⟩ := rfl
  rw [hk, hks]
  exact toNNReal_gridTime_add_one k.isLt

private lemma coordProc_gridTime_canonicalDiffProcess {δ L : ℝ} {σ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ) (x : ℝ) {n : ℕ} (k : Fin (n + 1)) :
    (fun ω ↦ aeUnitIntervalRestrict (canonicalDiffProcess σ x) ω (gridTime n k)) =
      canonicalDiffProcess σ x (unitInterval.toNNReal (gridTime n k)) := by
  ext ω
  exact aeUnitIntervalRestrict_apply_toNNReal (continuous_canonicalDiffProcess hσ x ω) _

/-- Consecutive grid pair Markov factorization: for `k : Fin n` (hence `n ≥ 1`), the joint law
of `(X_{k/n}, X_{(k+1)/n})` under `canonicalDiffLaw σ x` equals
`((canonicalDiffLaw σ x).map (coordProc (gridTime n k.castSucc))) ⊗ₘ diffKernel σ (gridTime n 1)`.
-/
theorem canonicalDiffLaw_map_gridPair_eq_compProd {δ L : ℝ} {σ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ) (x : ℝ) {n : ℕ} (k : Fin n) :
    (canonicalDiffLaw σ x).map (fun γ ↦ (γ (gridTime n k.castSucc), γ (gridTime n k.succ))) =
      ((canonicalDiffLaw σ x).map (coordProc (gridTime n k.castSucc))) ⊗ₘ
        diffKernel σ (gridTime n 1) := by
  let t₀ := unitInterval.toNNReal (gridTime n k.castSucc)
  let X := canonicalDiffProcess σ x t₀
  let Y := shiftedWienerRestrict t₀
  have hX_filt :
      @Measurable _ ℝ
        (Filtration.natural gluedWienerProcess
          (fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable) t₀)
        _ X :=
    ((stronglyAdapted_canonicalDiffProcess hσ x t₀).measurable : _)
  have hX_meas : Measurable X :=
    hX_filt.mono ((Filtration.natural _ _).le t₀) le_rfl
  have hpair :
      (canonicalDiffLaw σ x).map (fun γ ↦ (γ (gridTime n k.castSucc), γ (gridTime n k.succ))) =
        stdWienerInfinitePi.map
          (fun ω ↦ (X ω, lampertiPathFlow σ (id (X ω)) (Y ω) (gridTime n 1))) := by
    have hmap := canonicalDiffLaw_map_grid_eq_process hσ x
      (g := fun γ ↦ (γ (gridTime n k.castSucc), γ (gridTime n k.succ)))
      ((continuous_coordProc _).prodMk (continuous_coordProc _)).measurable
    rw [hmap]
    congr 1
    ext ω
    · simp only [Function.comp_apply]
      exact aeUnitIntervalRestrict_apply_toNNReal (continuous_canonicalDiffProcess hσ x ω) _
    · simp only [Function.comp_apply]
      rw [aeUnitIntervalRestrict_apply_toNNReal (continuous_canonicalDiffProcess hσ x ω),
        ← toNNReal_gridTime_castSucc_add_one k, canonicalDiffProcess_add_unitInterval hσ]
      rfl
  have hX_law :
      (canonicalDiffLaw σ x).map (coordProc (gridTime n k.castSucc)) =
        stdWienerInfinitePi.map X := by
    rw [canonicalDiffLaw_map_grid_eq_process hσ x (measurable_coordProc (gridTime n k.castSucc))]
    congr 1
    exact coordProc_gridTime_canonicalDiffProcess hσ x k.castSucc
  rw [hpair, map_pair_lampertiPathFlow_eq_compProd hσ hX_meas measurable_id
      (measurable_shiftedWienerRestrict t₀) (hasLaw_shiftedWienerRestrict t₀)
      (indepFun_shiftedWienerRestrict t₀ hX_filt),
    Kernel.comap_id, hX_law]

/-- Measurable equivalence splitting off the last coordinate of `Fin (m + 1) → ℝ`:
`v ↦ (fun j : Fin m ↦ v j.castSucc, v (Fin.last m))`. -/
def finSnocMeasEquiv (m : ℕ) : (Fin (m + 1) → ℝ) ≃ᵐ (Fin m → ℝ) × ℝ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)).trans
    MeasurableEquiv.prodComm

/-- Definitional expansion of `finSnocMeasEquiv`. -/
theorem finSnocMeasEquiv_def (m : ℕ) :
    finSnocMeasEquiv m =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)).trans
        MeasurableEquiv.prodComm := by
  rfl

/-- Explicit evaluation of `finSnocMeasEquiv`. -/
@[simp]
theorem finSnocMeasEquiv_apply (m : ℕ) (v : Fin (m + 1) → ℝ) :
    finSnocMeasEquiv m v = (fun j : Fin m ↦ v j.castSucc, v (Fin.last m)) := by
  refine Prod.ext (funext fun j ↦ ?_) rfl
  change v ((Fin.last m).succAbove j) = v j.castSucc
  rw [Fin.succAbove_last]

/-- `finSnocMeasEquiv m` preserves Lebesgue volume `(Fin (m + 1) → ℝ) → (Fin m → ℝ) × ℝ`. -/
theorem measurePreserving_finSnocMeasEquiv (m : ℕ) :
    MeasurePreserving (finSnocMeasEquiv m) volume volume :=
  Measure.measurePreserving_swap.comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m))

/-- Prefix grid evaluation `(X_{0/n}(γ), …, X_{m/n}(γ)) ∈ ℝ^{m+1}` for `m ≤ n`. -/
@[expose] def gridPrefixEval (n m : ℕ) (hm : m ≤ n) (γ : C(unitInterval, ℝ)) (k : Fin (m + 1)) :
    ℝ :=
  γ (gridTime n (Fin.castLE (Nat.succ_le_succ hm) k))

/-- Definitional expansion of `gridPrefixEval`. -/
theorem gridPrefixEval_def (n m : ℕ) (hm : m ≤ n) (γ : C(unitInterval, ℝ)) :
    gridPrefixEval n m hm γ = fun k : Fin (m + 1) ↦
      γ (gridTime n (Fin.castLE (Nat.succ_le_succ hm) k)) := rfl

/-- Pointwise evaluation of `gridPrefixEval`. -/
@[simp, grind =]
theorem gridPrefixEval_apply (n m : ℕ) (hm : m ≤ n) (γ : C(unitInterval, ℝ))
    (k : Fin (m + 1)) :
    gridPrefixEval n m hm γ k = γ (gridTime n (Fin.castLE (Nat.succ_le_succ hm) k)) := rfl

/-- At `m = n`, `gridPrefixEval n n le_rfl` coincides with `gridEval n`. -/
@[simp]
theorem gridPrefixEval_self (n : ℕ) : gridPrefixEval n n le_rfl = gridEval n := by
  ext γ k
  rfl

/-- Continuity of `gridPrefixEval n m hm`. -/
@[fun_prop]
theorem continuous_gridPrefixEval (n m : ℕ) (hm : m ≤ n) : Continuous (gridPrefixEval n m hm) :=
  continuous_pi fun _ ↦ continuous_eval_const _

/-- Borel measurability of `gridPrefixEval n m hm`. -/
@[fun_prop]
theorem measurable_gridPrefixEval (n m : ℕ) (hm : m ≤ n) : Measurable (gridPrefixEval n m hm) :=
  (continuous_gridPrefixEval n m hm).measurable

/-- At `m = 0`, `gridPrefixEval n 0 _` concentrates on the constant vector `fun _ ↦ x`. -/
theorem canonicalDiffLaw_map_gridPrefix_zero {δ L : ℝ} {σ : ℝ → ℝ} (hσ : IsBoundedC2Coeff δ L σ)
    (x : ℝ) (n : ℕ) :
    (canonicalDiffLaw σ x).map (gridPrefixEval n 0 (Nat.zero_le n)) =
      Measure.dirac (fun _ : Fin 1 ↦ x) := by
  let proj : ℝ → (Fin 1 → ℝ) := fun r _ ↦ r
  have hproj : Measurable proj := measurable_pi_iff.mpr fun _ ↦ measurable_id
  have hcomp : gridPrefixEval n 0 (Nat.zero_le n) = proj ∘ coordProc 0 := by
    ext γ k
    rw [Fin.eq_zero k, Function.comp_apply, gridPrefixEval_apply]
    simp [proj]
  rw [hcomp, ← Measure.map_map hproj (measurable_coordProc 0),
    canonicalDiffLaw_map_coordProc_zero hσ, Measure.map_dirac' hproj]

/-- Recursive Markov chain factorization for full prefixes: for `m + 1 ≤ n`, pushing forward
`(canonicalDiffLaw σ x).map (gridPrefixEval n (m + 1) hm)` along `finSnocMeasEquiv (m + 1)`
equals `((canonicalDiffLaw σ x).map (gridPrefixEval n m _)) ⊗ₘ ((diffKernel σ (gridTime n 1)).comap
(fun v ↦ v (Fin.last m)) ...)`. -/
theorem canonicalDiffLaw_map_gridPrefix_snoc {δ L : ℝ} {σ : ℝ → ℝ} (hσ : IsBoundedC2Coeff δ L σ)
    (x : ℝ) {n m : ℕ} (hm : m + 1 ≤ n) :
    ((canonicalDiffLaw σ x).map (gridPrefixEval n (m + 1) hm)).map (finSnocMeasEquiv (m + 1)) =
      ((canonicalDiffLaw σ x).map (gridPrefixEval n m (Nat.le_of_succ_le hm))) ⊗ₘ
        ((diffKernel σ (gridTime n 1)).comap (fun v : Fin (m + 1) → ℝ ↦ v (Fin.last m))
          (measurable_pi_apply (Fin.last m))) := by
  let hm₀ : m ≤ n := Nat.le_of_succ_le hm
  let t₀ := unitInterval.toNNReal (gridTime n ⟨m, Nat.lt_succ_of_le hm₀⟩)
  let X : (ℕ → C(unitInterval, ℝ)) → (Fin (m + 1) → ℝ) := fun ω k ↦
    canonicalDiffProcess σ x
      (unitInterval.toNNReal (gridTime n (Fin.castLE (Nat.succ_le_succ hm₀) k))) ω
  let Y := shiftedWienerRestrict t₀
  let ℱ := Filtration.natural gluedWienerProcess
    (fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable)
  have hX_filt : @Measurable (ℕ → C(unitInterval, ℝ)) (Fin (m + 1) → ℝ) (ℱ t₀) _ X := by
    rw [measurable_iff_comap_le, MeasurableSpace.pi, MeasurableSpace.comap_iSup, iSup_le_iff]
    intro k
    rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
    let uk := unitInterval.toNNReal (gridTime n (Fin.castLE (Nat.succ_le_succ hm₀) k))
    have hk_le : uk ≤ t₀ := by
      rw [← NNReal.coe_le_coe, unitInterval.coe_toNNReal, unitInterval.coe_toNNReal]
      exact Subtype.coe_le_coe.mpr (monotone_gridTime n (Nat.le_of_lt_succ k.isLt))
    have hmk : @Measurable _ ℝ (ℱ uk) _ (canonicalDiffProcess σ x uk) :=
      (stronglyAdapted_canonicalDiffProcess hσ x _).measurable
    exact hmk.mono (ℱ.mono hk_le) le_rfl
  have hX_meas : Measurable X := hX_filt.mono (ℱ.le t₀) le_rfl
  have hlast_eval : ∀ ω, X ω (Fin.last m) = canonicalDiffProcess σ x t₀ ω := fun ω ↦ by
    dsimp only [X, t₀]
    congr 2
  have hLHS :
      ((canonicalDiffLaw σ x).map (gridPrefixEval n (m + 1) hm)).map (finSnocMeasEquiv (m + 1)) =
        stdWienerInfinitePi.map
          (fun ω ↦
            (X ω,
              lampertiPathFlow σ ((fun v ↦ v (Fin.last m)) (X ω)) (Y ω) (gridTime n 1))) := by
    rw [Measure.map_map (finSnocMeasEquiv (m + 1)).measurable
        (measurable_gridPrefixEval n (m + 1) hm),
      canonicalDiffLaw_map_grid_eq_process hσ x
        ((finSnocMeasEquiv (m + 1)).measurable.comp (measurable_gridPrefixEval n (m + 1) hm))]
    congr 1
    refine funext fun ω ↦ Prod.ext (funext fun k ↦ ?_) ?_
    · simp only [Function.comp_apply, finSnocMeasEquiv_apply, gridPrefixEval_apply, X]
      rw [aeUnitIntervalRestrict_apply_toNNReal (continuous_canonicalDiffProcess hσ x ω)]
      rfl
    · simp only [Function.comp_apply, finSnocMeasEquiv_apply, gridPrefixEval_apply]
      rw [aeUnitIntervalRestrict_apply_toNNReal (continuous_canonicalDiffProcess hσ x ω),
        hlast_eval]
      have hidx : Fin.castLE (Nat.succ_le_succ hm) (Fin.last (m + 1)) =
          ⟨m + 1, Nat.lt_succ_of_le hm⟩ := rfl
      rw [hidx, ← toNNReal_gridTime_add_one hm, canonicalDiffProcess_add_unitInterval hσ]
  have hX_law :
      (canonicalDiffLaw σ x).map (gridPrefixEval n m hm₀) = stdWienerInfinitePi.map X := by
    rw [canonicalDiffLaw_map_grid_eq_process hσ x (measurable_gridPrefixEval n m hm₀)]
    congr 1
    ext ω k
    exact aeUnitIntervalRestrict_apply_toNNReal (continuous_canonicalDiffProcess hσ x ω) _
  rw [hLHS, map_pair_lampertiPathFlow_eq_compProd hσ hX_meas (measurable_pi_apply (Fin.last m))
      (measurable_shiftedWienerRestrict t₀) (hasLaw_shiftedWienerRestrict t₀)
      (indepFun_shiftedWienerRestrict t₀ hX_filt),
    hX_law]

/-- Dropped-initial prefix evaluation `(X_{1/n}(γ), …, X_{m/n}(γ)) ∈ ℝ^m` for `m ≤ n`. -/
@[expose] def droppedPrefixEval (n m : ℕ) (hm : m ≤ n) (γ : C(unitInterval, ℝ)) (k : Fin m) : ℝ :=
  γ (gridTime n (Fin.castLE hm k).succ)

/-- Definitional expansion of `droppedPrefixEval`. -/
theorem droppedPrefixEval_def (n m : ℕ) (hm : m ≤ n) (γ : C(unitInterval, ℝ)) :
    droppedPrefixEval n m hm γ = fun k : Fin m ↦ γ (gridTime n (Fin.castLE hm k).succ) := rfl

/-- Pointwise evaluation of `droppedPrefixEval`. -/
@[simp, grind =]
theorem droppedPrefixEval_apply (n m : ℕ) (hm : m ≤ n) (γ : C(unitInterval, ℝ)) (k : Fin m) :
    droppedPrefixEval n m hm γ k = γ (gridTime n (Fin.castLE hm k).succ) := rfl

/-- At `m = n`, `droppedPrefixEval n n le_rfl` coincides with `droppedGridEval n`. -/
@[simp]
theorem droppedPrefixEval_self (n : ℕ) : droppedPrefixEval n n le_rfl = droppedGridEval n := by
  ext γ k
  rfl

/-- Continuity of `droppedPrefixEval n m hm`. -/
@[fun_prop]
theorem continuous_droppedPrefixEval (n m : ℕ) (hm : m ≤ n) :
    Continuous (droppedPrefixEval n m hm) :=
  continuous_pi fun _ ↦ continuous_eval_const _

/-- Borel measurability of `droppedPrefixEval n m hm`. -/
@[fun_prop]
theorem measurable_droppedPrefixEval (n m : ℕ) (hm : m ≤ n) :
    Measurable (droppedPrefixEval n m hm) :=
  (continuous_droppedPrefixEval n m hm).measurable

/-- Base case `m = 1`: `(canonicalDiffLaw σ x).map (droppedPrefixEval n 1 h1)` equals
`(diffKernel σ (gridTime n 1) x).map (fun r _ ↦ r)`. -/
theorem canonicalDiffLaw_map_droppedPrefix_one {δ L : ℝ} {σ : ℝ → ℝ} (hσ : IsBoundedC2Coeff δ L σ)
    (x : ℝ) {n : ℕ} (h1 : 1 ≤ n) :
    (canonicalDiffLaw σ x).map (droppedPrefixEval n 1 h1) =
      (diffKernel σ (gridTime n 1) x).map (fun r (_ : Fin 1) ↦ r) := by
  let proj : ℝ → (Fin 1 → ℝ) := fun r _ ↦ r
  have hproj : Measurable proj := measurable_pi_iff.mpr fun _ ↦ measurable_id
  have hcomp : droppedPrefixEval n 1 h1 = proj ∘ coordProc (gridTime n 1) := by
    ext γ k
    rw [Fin.eq_zero k, Function.comp_apply, droppedPrefixEval_apply]
    have hidx : (Fin.castLE h1 (0 : Fin 1)).succ = (1 : Fin (n + 1)) := by
      ext
      rw [gridTime_one_val h1]
      rfl
    rw [hidx]
    rfl
  rw [hcomp, ← Measure.map_map hproj (measurable_coordProc (gridTime n 1)),
    diffKernel_apply hσ]

/-- Recursive Markov chain factorization for dropped-initial prefixes: for `1 ≤ m` and
`m + 1 ≤ n`, pushing forward `(canonicalDiffLaw σ x).map (droppedPrefixEval n (m + 1) hm)` along
`finSnocMeasEquiv m` equals `((canonicalDiffLaw σ x).map (droppedPrefixEval n m _)) ⊗ₘ
((diffKernel σ (gridTime n 1)).comap (fun v ↦ v ⟨m - 1, ...⟩) ...)`. -/
theorem canonicalDiffLaw_map_droppedPrefix_snoc {δ L : ℝ} {σ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ) (x : ℝ) {n m : ℕ} (hm1 : 1 ≤ m) (hm : m + 1 ≤ n) :
    ((canonicalDiffLaw σ x).map (droppedPrefixEval n (m + 1) hm)).map (finSnocMeasEquiv m) =
      ((canonicalDiffLaw σ x).map (droppedPrefixEval n m (Nat.le_of_succ_le hm))) ⊗ₘ
        ((diffKernel σ (gridTime n 1)).comap
          (fun v : Fin m → ℝ ↦ v ⟨m - 1, Nat.sub_lt hm1 zero_lt_one⟩)
          (measurable_pi_apply (a := (⟨m - 1, Nat.sub_lt hm1 zero_lt_one⟩ : Fin m)))) := by
  let hm₀ : m ≤ n := Nat.le_of_succ_le hm
  let t₀ := unitInterval.toNNReal (gridTime n ⟨m, Nat.lt_succ_of_le hm₀⟩)
  let X : (ℕ → C(unitInterval, ℝ)) → (Fin m → ℝ) := fun ω k ↦
    canonicalDiffProcess σ x (unitInterval.toNNReal (gridTime n (Fin.castLE hm₀ k).succ)) ω
  let Y := shiftedWienerRestrict t₀
  let ℱ := Filtration.natural gluedWienerProcess
    (fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable)
  have hX_filt : @Measurable (ℕ → C(unitInterval, ℝ)) (Fin m → ℝ) (ℱ t₀) _ X := by
    rw [measurable_iff_comap_le, MeasurableSpace.pi, MeasurableSpace.comap_iSup, iSup_le_iff]
    intro k
    rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
    have hk_le : unitInterval.toNNReal (gridTime n (Fin.castLE hm₀ k).succ) ≤ t₀ := by
      rw [← NNReal.coe_le_coe, unitInterval.coe_toNNReal, unitInterval.coe_toNNReal]
      exact Subtype.coe_le_coe.mpr (monotone_gridTime n k.isLt)
    have hmk :
        @Measurable _ ℝ (ℱ (unitInterval.toNNReal (gridTime n (Fin.castLE hm₀ k).succ))) _
          (canonicalDiffProcess σ x (unitInterval.toNNReal (gridTime n (Fin.castLE hm₀ k).succ))) :=
      (stronglyAdapted_canonicalDiffProcess hσ x _).measurable
    exact hmk.mono (ℱ.mono hk_le) le_rfl
  have hX_meas : Measurable X := hX_filt.mono (ℱ.le t₀) le_rfl
  have hlast_eval : ∀ ω, X ω ⟨m - 1, Nat.sub_lt hm1 zero_lt_one⟩ =
      canonicalDiffProcess σ x t₀ ω := fun ω ↦ by
    have hidx : (Fin.castLE hm₀ ⟨m - 1, Nat.sub_lt hm1 zero_lt_one⟩).succ =
        ⟨m, Nat.lt_succ_of_le hm₀⟩ := by
      ext
      simp
      omega
    dsimp only [X, t₀]
    rw [hidx]
  have hLHS :
      ((canonicalDiffLaw σ x).map (droppedPrefixEval n (m + 1) hm)).map (finSnocMeasEquiv m) =
        stdWienerInfinitePi.map
          (fun ω ↦ (X ω,
            lampertiPathFlow σ ((fun v : Fin m → ℝ ↦ v ⟨m - 1, Nat.sub_lt hm1 zero_lt_one⟩) (X ω))
              (Y ω) (gridTime n 1))) := by
    rw [Measure.map_map (finSnocMeasEquiv m).measurable (measurable_droppedPrefixEval n (m + 1) hm),
      canonicalDiffLaw_map_grid_eq_process hσ x
        ((finSnocMeasEquiv m).measurable.comp (measurable_droppedPrefixEval n (m + 1) hm))]
    congr 1
    refine funext fun ω ↦ Prod.ext (funext fun k ↦ ?_) ?_
    · simp only [Function.comp_apply, finSnocMeasEquiv_apply, droppedPrefixEval_apply, X]
      rw [aeUnitIntervalRestrict_apply_toNNReal (continuous_canonicalDiffProcess hσ x ω)]
      rfl
    · simp only [Function.comp_apply, finSnocMeasEquiv_apply, droppedPrefixEval_apply]
      rw [aeUnitIntervalRestrict_apply_toNNReal (continuous_canonicalDiffProcess hσ x ω),
        hlast_eval]
      have hidx : (Fin.castLE hm (Fin.last m)).succ = ⟨m + 1, Nat.lt_succ_of_le hm⟩ := rfl
      rw [hidx, ← toNNReal_gridTime_add_one hm, canonicalDiffProcess_add_unitInterval hσ]
  have hX_law :
      (canonicalDiffLaw σ x).map (droppedPrefixEval n m hm₀) = stdWienerInfinitePi.map X := by
    rw [canonicalDiffLaw_map_grid_eq_process hσ x (measurable_droppedPrefixEval n m hm₀)]
    congr 1
    ext ω k
    exact aeUnitIntervalRestrict_apply_toNNReal (continuous_canonicalDiffProcess hσ x ω) _
  rw [hLHS, map_pair_lampertiPathFlow_eq_compProd hσ hX_meas
      (measurable_pi_apply (a := (⟨m - 1, Nat.sub_lt hm1 zero_lt_one⟩ : Fin m)))
      (measurable_shiftedWienerRestrict t₀) (hasLaw_shiftedWienerRestrict t₀)
      (indepFun_shiftedWienerRestrict t₀ hX_filt),
    hX_law]

end MarkovFactorization

end

end Papers.arxiv_2207_03312

end
