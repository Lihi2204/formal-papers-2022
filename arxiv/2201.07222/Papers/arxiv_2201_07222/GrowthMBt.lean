module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlo Mariconda, "Avoidance of the
   Lavrentiev gap for one-dimensional non autonomous functionals with state constraints",
   arXiv:2201.07222 (v1), https://arxiv.org/abs/2201.07222. Original paper copyright (c) 2022
   Carlo Mariconda, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2201_07222.LavrentievPhenomenon

import Mathlib.Analysis.Convex.Continuous

/-!
# Energy Convergence and Growth Condition `(M_B^t)`

This module formalizes Section 2.4 Remark 2.2 (Bullet 2: energy convergence and Lipschitz
near-minimizers under non-occurrence of the Lavrentiev phenomenon/gap) and Section 6
Remark 6.1(1) (Growth Condition `(M_B^t)` along a trajectory and its derivation from Hypotheses
`(B^w_{y,Λ})` and `(B'_{y,Λ})`) of Carlo Mariconda, *Avoidance of the Lavrentiev gap for
one-dimensional non autonomous functionals with state constraints* (`arXiv:2201.07222v1`), proved
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2201.07222».lowerSemicontinuous_mul_of_lowerSemicontinuous`,
  `Papers.«arxiv-2201.07222».factoredEnergy_le_liminf_of_tendstoInW1pInterval`,
  `Papers.«arxiv-2201.07222».factoredEnergy_le_liminf_of_lsc_factors`,
  `Papers.«arxiv-2201.07222».tendsto_factoredEnergy_of_tendstoInW1pInterval_of_limsup_le`,
  `Papers.«arxiv-2201.07222».exists_tendsto_factoredEnergy_of_noLavrentievGapAt`,
  `Papers.«arxiv-2201.07222».exists_lipschitz_energy_le_of_noLavrentievPhenomenon`:
  sequential lower semicontinuity of `factoredEnergy` under strong `W^{1,p}` convergence, energy
  convergence `F(y_h) → F(y)` from `NoLavrentievGapAt`, and Lipschitz `ε`-near-minimizers from
  `NoLavrentievPhenomenon` (Section 2.4, Remark 2.2 Bullet 2).
* `Papers.«arxiv-2201.07222».HasGrowthConditionMBt`,
  `Papers.«arxiv-2201.07222».hasGrowthConditionMBt_def`,
  `Papers.«arxiv-2201.07222».hasGrowthConditionMBt_iff`,
  `Papers.«arxiv-2201.07222».exists_perspectiveSubdiff_hasGrowthConditionMBt`,
  `Papers.«arxiv-2201.07222».exists_perspectiveSubdiff_hasGrowthConditionMBt_realValued`:
  Growth Condition `(M_B^t)` along `y` (`\eqref{tag:MMinfREM}`–`\eqref{tag:MMsupREM}`) and its
  derivation from `(B^w_{y,Λ})` and `(B'_{y,Λ})` (Section 6, Remark 6.1(1)).

## Source correspondence

* Section 2.4 (Remark 2.2, Bullet 2, `Lavrentiev_1DIM_CONVEX2.tex:430–431`):
  `factoredEnergy_le_liminf_of_tendstoInW1pInterval`,
  `tendsto_factoredEnergy_of_tendstoInW1pInterval_of_limsup_le`,
  `exists_tendsto_factoredEnergy_of_noLavrentievGapAt`,
  `exists_lipschitz_energy_le_of_noLavrentievPhenomenon`.
  Because `TendstoInW1pInterval` enforces strong `W^{1,p}` convergence rather than weak
  convergence, strong sequential lower semicontinuity holds from pointwise lower semicontinuity
  alone without assuming velocity convexity.
* Section 6 (Remark 6.1(1), `\eqref{tag:MMinfREM}`–`\eqref{tag:MMsupREM}`,
  `Lavrentiev_1DIM_CONVEX2.tex:1573–1586`):
  `HasGrowthConditionMBt`, `exists_perspectiveSubdiff_hasGrowthConditionMBt`,
  `exists_perspectiveSubdiff_hasGrowthConditionMBt_realValued`.

## Formalization notes

In Remark 6.1(1) (`Lavrentiev_1DIM_CONVEX2.tex:1573`), the printed condition writes `‖y‖₁` for
`‖y'‖₁`, prints `∂_r Λ(s, z, r v)_{r=1}` (`radialSubdiff`) for `perspectiveSubdiff`
`∂_μ [μ Λ(s, z, v / μ)]_{μ=1}`, and writes "for some ... `ρ > 0`" instead of `∀ ρ > 0`
(which is vacuously satisfied whenever `Dom(Λ)` has finite `d`-radius, whereas Lemma 4.1(ii) and
Step (ii) of Theorem 3.2 require `∀ ρ > 0`; `exists_counterexample_weak_MBt` in
`GrowthMBtWitnesses.lean` exhibits a lower semicontinuous, radially convex, boundary-divergent
Lagrangian on `[0, 1] × {‖z‖ < 1} × ℝ²` with a genuine perspective subgradient selection
`P ∈ perspectiveSubdiff Λ` satisfying `\eqref{tag:MMsupREM}` and vacuously satisfying the
existential-`ρ` bound at `ρ = 3`, yet failing `HasGrowthConditionMBt` at `ρ = 1 / 2`). Moreover,
when `ambientDomCompl` is nonempty for an arbitrary distance-like function `d`,
`HasVelTriangleOn t T d` is required as in Lemma 4.1.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_07222

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### 1. Energy Convergence Under Strong `W^{1,p}` Convergence (Remark 2.2, Bullet 2) -/

section EnergyConvergence

/-- Pointwise product of two `ℝ≥0∞`-valued lower semicontinuous functions is lower
semicontinuous. -/
theorem lowerSemicontinuous_mul_of_lowerSemicontinuous {α : Type*} [TopologicalSpace α]
    {f g : α → ℝ≥0∞} (hf : LowerSemicontinuous f) (hg : LowerSemicontinuous g) :
    LowerSemicontinuous (fun x ↦ f x * g x) := by
  refine lowerSemicontinuous_iff_isOpen_preimage.mpr fun r ↦ isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_
  have hr_ne : r ≠ ⊤ := hx.ne_top
  have hfx_ne : f x ≠ 0 := fun h0 ↦ by simp [h0] at hx
  have hgx_ne : g x ≠ 0 := fun h0 ↦ by simp [h0] at hx
  let r₀ : ℝ≥0 := r.toNNReal
  have hr₀_eq : (r₀ : ℝ≥0∞) = r := ENNReal.coe_toNNReal hr_ne
  have hex : ∃ a b : ℝ≥0, (a : ℝ≥0∞) < f x ∧ (b : ℝ≥0∞) < g x ∧ r < (a : ℝ≥0∞) * (b : ℝ≥0∞) := by
    rcases eq_top_or_lt_top (f x) with hft | hff <;>
      rcases eq_top_or_lt_top (g x) with hgt | hgf
    · exact ⟨r₀ + 1, 1, hft ▸ ENNReal.coe_lt_top, hgt ▸ ENNReal.coe_lt_top, by
        rw [← hr₀_eq, ENNReal.coe_one, mul_one, ENNReal.coe_lt_coe]; simp⟩
    · have hB_eq : ((g x).toNNReal : ℝ≥0∞) = g x := ENNReal.coe_toNNReal hgf.ne
      have hB_pos : 0 < (g x).toNNReal := by
        rw [← ENNReal.coe_pos, hB_eq]; exact pos_iff_ne_zero.mpr hgx_ne
      let b : ℝ≥0 := (g x).toNNReal / 2
      have hb_pos : 0 < b := div_pos hB_pos zero_lt_two
      refine ⟨r₀ / b + 1, b, hft ▸ ENNReal.coe_lt_top,
        by rw [← hB_eq, ENNReal.coe_lt_coe]; exact half_lt_self hB_pos, ?_⟩
      rw [← hr₀_eq, ← ENNReal.coe_mul, ENNReal.coe_lt_coe]
      calc r₀ = (r₀ / b) * b := (div_mul_cancel₀ r₀ hb_pos.ne').symm
        _ < (r₀ / b + 1) * b := mul_lt_mul_of_pos_right (lt_add_one _) hb_pos
    · have hA_eq : ((f x).toNNReal : ℝ≥0∞) = f x := ENNReal.coe_toNNReal hff.ne
      have hA_pos : 0 < (f x).toNNReal := by
        rw [← ENNReal.coe_pos, hA_eq]; exact pos_iff_ne_zero.mpr hfx_ne
      let a : ℝ≥0 := (f x).toNNReal / 2
      have ha_pos : 0 < a := div_pos hA_pos zero_lt_two
      refine ⟨a, r₀ / a + 1, by rw [← hA_eq, ENNReal.coe_lt_coe]; exact half_lt_self hA_pos,
        hgt ▸ ENNReal.coe_lt_top, ?_⟩
      rw [← hr₀_eq, ← ENNReal.coe_mul, ENNReal.coe_lt_coe]
      calc r₀ = a * (r₀ / a) := (mul_div_cancel₀ r₀ ha_pos.ne').symm
        _ < a * (r₀ / a + 1) := mul_lt_mul_of_pos_left (lt_add_one _) ha_pos
    · let A : ℝ≥0 := (f x).toNNReal
      let B : ℝ≥0 := (g x).toNNReal
      have hA_eq : (A : ℝ≥0∞) = f x := ENNReal.coe_toNNReal hff.ne
      have hB_eq : (B : ℝ≥0∞) = g x := ENNReal.coe_toNNReal hgf.ne
      have hA_pos : 0 < (A : ℝ) := by
        rw [NNReal.coe_pos, ← ENNReal.coe_pos, hA_eq]; exact pos_iff_ne_zero.mpr hfx_ne
      have hB_pos : 0 < (B : ℝ) := by
        rw [NNReal.coe_pos, ← ENNReal.coe_pos, hB_eq]; exact pos_iff_ne_zero.mpr hgx_ne
      have hr_lt_AB : (r₀ : ℝ) < (A : ℝ) * (B : ℝ) := by
        have h1 : (r₀ : ℝ≥0∞) < (A : ℝ≥0∞) * (B : ℝ≥0∞) := by rwa [hr₀_eq, hA_eq, hB_eq]
        rw [← ENNReal.coe_mul, ENNReal.coe_lt_coe] at h1; exact_mod_cast h1
      let s : ℝ := (r₀ : ℝ) / ((A : ℝ) * (B : ℝ))
      let c : ℝ := (1 + s) / 2
      have hc_pos : 0 < c := by
        have : 0 ≤ s := div_nonneg r₀.coe_nonneg (mul_pos hA_pos hB_pos).le; dsimp [c]; linarith
      have hc_lt : c < 1 := by
        have : s < 1 := (div_lt_one (mul_pos hA_pos hB_pos)).mpr hr_lt_AB; dsimp [c]; linarith
      have hs_lt_sq : s < c ^ 2 := by
        have hpos : 0 < (1 - s) ^ 2 / 4 := by
          have : s < 1 := (div_lt_one (mul_pos hA_pos hB_pos)).mpr hr_lt_AB; positivity
        have hid : c ^ 2 - s = (1 - s) ^ 2 / 4 := by dsimp [c]; ring
        linarith
      let c_nn : ℝ≥0 := Real.toNNReal c
      have hc_coe : (c_nn : ℝ) = c := Real.coe_toNNReal c hc_pos.le
      refine ⟨c_nn * A, c_nn * B, ?_, ?_, ?_⟩
      · rw [← hA_eq, ENNReal.coe_lt_coe]
        exact_mod_cast (show (c_nn : ℝ) * (A : ℝ) < (A : ℝ) by rw [hc_coe]; nlinarith)
      · rw [← hB_eq, ENNReal.coe_lt_coe]
        exact_mod_cast (show (c_nn : ℝ) * (B : ℝ) < (B : ℝ) by rw [hc_coe]; nlinarith)
      · rw [← hr₀_eq, ← ENNReal.coe_mul, ENNReal.coe_lt_coe]
        have hr_real : (r₀ : ℝ) < ((c_nn : ℝ) * (A : ℝ)) * ((c_nn : ℝ) * (B : ℝ)) := by
          rw [hc_coe]
          have hmul := mul_lt_mul_of_pos_right hs_lt_sq (mul_pos hA_pos hB_pos)
          have hs_mul : s * ((A : ℝ) * (B : ℝ)) = (r₀ : ℝ) :=
            div_mul_cancel₀ _ (mul_pos hA_pos hB_pos).ne'
          linarith [show c ^ 2 * ((A : ℝ) * (B : ℝ)) = (c * (A : ℝ)) * (c * (B : ℝ)) by ring]
        exact_mod_cast hr_real
  obtain ⟨a, b, ha, hb, hr_lt⟩ := hex
  filter_upwards [inter_mem ((hf.isOpen_preimage (a : ℝ≥0∞)).mem_nhds ha)
    ((hg.isOpen_preimage (b : ℝ≥0∞)).mem_nhds hb)] with y ⟨hya, hyb⟩
  exact hr_lt.trans_le (mul_le_mul' (le_of_lt hya) (le_of_lt hyb))

/-- Strong sequential lower semicontinuity of `factoredEnergy` under strong `W^{1,p}`
convergence: if `ySeq → y` in `W^{1,p}([t, T]; ℝⁿ)` and `(z, v) ↦ Λ(s, z, v) Ψ(s, z)` is
lower semicontinuous for a.e. `s ∈ [t, T]`, then
`factoredEnergy t T Λ Ψ y ≤ Filter.liminf (fun h ↦ factoredEnergy t T Λ Ψ (ySeq h)) atTop`. -/
theorem factoredEnergy_le_liminf_of_tendstoInW1pInterval {p t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {ySeq : ℕ → ℝ → EuclideanSpace ℝ (Fin n)} {y : ℝ → EuclideanSpace ℝ (Fin n)}
    (htT : t ≤ T) (hp : 1 ≤ p) (hBasic : IsFactoredLagrangianOn t T Λ Ψ)
    (hLsc : ∀ᵐ s ∂volume.restrict (Icc t T),
      LowerSemicontinuous
        (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          Λ (s, q.1, q.2) * Ψ (s, q.1)))
    (hySeq : ∀ h, MemW1pInterval p t T (ySeq h))
    (htend : TendstoInW1pInterval p t T ySeq y) :
    factoredEnergy t T Λ Ψ y ≤
      Filter.liminf (fun h ↦ factoredEnergy t T Λ Ψ (ySeq h)) atTop := by
  let μ : Measure ℝ := volume.restrict (Icc t T)
  obtain ⟨hΛ_meas, hΨ_meas, -⟩ := isFactoredLagrangianOn_iff.mp hBasic
  obtain ⟨hLpY, hLpDeriv⟩ := tendstoInW1pInterval_iff.mp htend
  obtain ⟨φ, hφ_lim, hφ_top⟩ :=
    exists_seq_tendsto_liminf (f := atTop) (u := fun h ↦ factoredEnergy t T Λ Ψ (ySeq h))
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hp)).ne'
  obtain ⟨ψ₁, hψ₁_mono, hy_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm hp_ne (hLpY.comp hφ_top)).exists_seq_tendsto_ae
  obtain ⟨ψ₂, hψ₂_mono, hderiv_ae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm hp_ne
    (hLpDeriv.comp (hφ_top.comp hψ₁_mono.tendsto_atTop))).exists_seq_tendsto_ae
  let seq : ℕ → ℝ → EuclideanSpace ℝ (Fin n) := fun m ↦ ySeq (φ (ψ₁ (ψ₂ m)))
  have hy_ae₂ : ∀ᵐ s ∂μ, Tendsto (fun m ↦ seq m s) atTop (𝓝 (y s)) := by
    filter_upwards [hy_ae] with s hs using hs.comp hψ₂_mono.tendsto_atTop
  have hintegrand_aem : ∀ m,
      AEMeasurable (fun s ↦ Λ (s, seq m s, deriv (seq m) s) * Ψ (s, seq m s)) μ := fun m ↦ by
    have hy_m := hySeq (φ (ψ₁ (ψ₂ m)))
    have hcont_m : AEMeasurable (seq m) μ :=
      ((hy_m.continuousOn htT).aestronglyMeasurable (μ := volume) measurableSet_Icc).aemeasurable
    exact (hΛ_meas.comp_aemeasurable (aemeasurable_id.prodMk
      (hcont_m.prodMk (hy_m.integrableOn_deriv hp htT).aestronglyMeasurable.aemeasurable))).mul
      (hΨ_meas.comp_aemeasurable (aemeasurable_id.prodMk hcont_m))
  have hae_le : ∀ᵐ s ∂μ,
      Λ (s, y s, deriv y s) * Ψ (s, y s) ≤
        Filter.liminf (fun m ↦ Λ (s, seq m s, deriv (seq m) s) * Ψ (s, seq m s)) atTop := by
    filter_upwards [hLsc, hy_ae₂, hderiv_ae] with s hLsc_s hy_s hder_s
    exact (hLsc_s.le_liminf (y s, deriv y s)).trans
      (Filter.liminf_le_liminf_of_le (le_trans (hy_s.prodMk_nhds hder_s) le_rfl))
  have hfatou : factoredEnergy t T Λ Ψ y ≤
      Filter.liminf (fun m ↦ factoredEnergy t T Λ Ψ (seq m)) atTop := by
    simpa only [factoredEnergy_apply] using
      (lintegral_mono_ae hae_le).trans (lintegral_liminf_le' (u := atTop) hintegrand_aem)
  exact hfatou.trans_eq
    (hφ_lim.comp (hψ₁_mono.tendsto_atTop.comp hψ₂_mono.tendsto_atTop)).liminf_eq

/-- Strong sequential lower semicontinuity of `factoredEnergy` from lower semicontinuous
factors `Λ(s, ·, ·)` and `Ψ(s, ·)`. -/
theorem factoredEnergy_le_liminf_of_lsc_factors {p t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {ySeq : ℕ → ℝ → EuclideanSpace ℝ (Fin n)} {y : ℝ → EuclideanSpace ℝ (Fin n)}
    (htT : t ≤ T) (hp : 1 ≤ p) (hBasic : IsFactoredLagrangianOn t T Λ Ψ)
    (hLscΛ : ∀ᵐ s ∂volume.restrict (Icc t T),
      LowerSemicontinuous
        (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ Λ (s, q.1, q.2)))
    (hLscΨ : ∀ᵐ s ∂volume.restrict (Icc t T),
      LowerSemicontinuous (fun z : EuclideanSpace ℝ (Fin n) ↦ Ψ (s, z)))
    (hySeq : ∀ h, MemW1pInterval p t T (ySeq h))
    (htend : TendstoInW1pInterval p t T ySeq y) :
    factoredEnergy t T Λ Ψ y ≤
      Filter.liminf (fun h ↦ factoredEnergy t T Λ Ψ (ySeq h)) atTop := by
  refine factoredEnergy_le_liminf_of_tendstoInW1pInterval htT hp hBasic ?_ hySeq htend
  filter_upwards [hLscΛ, hLscΨ] with s hΛs hΨs
  exact lowerSemicontinuous_mul_of_lowerSemicontinuous hΛs (hΨs.comp continuous_fst)

/-- Energy convergence `F(y_h) → F(y)` from strong `W^{1,p}` convergence, lower
semicontinuity, and the gap-avoidance bound `limsup F(y_h) ≤ F(y)` (Section 2.4, Remark 2.2
Bullet 2). -/
theorem tendsto_factoredEnergy_of_tendstoInW1pInterval_of_limsup_le {p t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {ySeq : ℕ → ℝ → EuclideanSpace ℝ (Fin n)} {y : ℝ → EuclideanSpace ℝ (Fin n)}
    (htT : t ≤ T) (hp : 1 ≤ p) (hBasic : IsFactoredLagrangianOn t T Λ Ψ)
    (hLsc : ∀ᵐ s ∂volume.restrict (Icc t T),
      LowerSemicontinuous
        (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          Λ (s, q.1, q.2) * Ψ (s, q.1)))
    (hySeq : ∀ h, MemW1pInterval p t T (ySeq h))
    (htend : TendstoInW1pInterval p t T ySeq y)
    (hlimsup : Filter.limsup (fun h ↦ factoredEnergy t T Λ Ψ (ySeq h)) atTop ≤
      factoredEnergy t T Λ Ψ y) :
    Tendsto (fun h ↦ factoredEnergy t T Λ Ψ (ySeq h)) atTop (𝓝 (factoredEnergy t T Λ Ψ y)) :=
  tendsto_of_le_liminf_of_limsup_le
    (factoredEnergy_le_liminf_of_tendstoInW1pInterval htT hp hBasic hLsc hySeq htend) hlimsup

/-- Section 2.4 Remark 2.2, Bullet 2: under lower semicontinuity of `(z, v) ↦ Λ(s, z, v) Ψ(s, z)`,
non-occurrence of the Lavrentiev gap at `y ∈ W^{1,p}([t, T]; ℝⁿ)` yields a Lipschitz approximating
sequence converging to `y` both in `W^{1,p}` and in energy `F(y_h) → F(y)`. -/
theorem exists_tendsto_factoredEnergy_of_noLavrentievGapAt {p t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Γ : Set (ℝ → EuclideanSpace ℝ (Fin n))} {y : ℝ → EuclideanSpace ℝ (Fin n)}
    (htT : t ≤ T) (hp : 1 ≤ p) (hBasic : IsFactoredLagrangianOn t T Λ Ψ)
    (hLsc : ∀ᵐ s ∂volume.restrict (Icc t T),
      LowerSemicontinuous
        (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          Λ (s, q.1, q.2) * Ψ (s, q.1)))
    (hgap : NoLavrentievGapAt p t T Λ Ψ Γ y) :
    ∃ ySeq : ℕ → ℝ → EuclideanSpace ℝ (Fin n),
      (∀ h, IsLipschitzCurveOn t T (ySeq h) ∧ ySeq h ∈ Γ) ∧
      Tendsto (fun h ↦ factoredEnergy t T Λ Ψ (ySeq h)) atTop (𝓝 (factoredEnergy t T Λ Ψ y)) ∧
      TendstoInW1pInterval p t T ySeq y := by
  obtain ⟨ySeq, hseq, hlimsup, htend⟩ := noLavrentievGapAt_iff.mp hgap
  exact ⟨ySeq, hseq, tendsto_factoredEnergy_of_tendstoInW1pInterval_of_limsup_le htT hp hBasic hLsc
    (fun h ↦ (hseq h).1.memW1pInterval htT) htend hlimsup, htend⟩

/-- If the Lavrentiev phenomenon does not occur for `Γ`, then for every finite-energy `W^{1,p}`
trajectory `y ∈ Γ` and every `ε > 0` there exists a Lipschitz trajectory `yLip ∈ Γ` with
`factoredEnergy t T Λ Ψ yLip ≤ factoredEnergy t T Λ Ψ y + ε`. -/
theorem exists_lipschitz_energy_le_of_noLavrentievPhenomenon {p t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Γ : Set (ℝ → EuclideanSpace ℝ (Fin n))} {y : ℝ → EuclideanSpace ℝ (Fin n)}
    (hphen : NoLavrentievPhenomenon p t T Λ Ψ Γ)
    (hyΓ : y ∈ Γ) (hyW : MemW1pInterval p t T y)
    (hFy : factoredEnergy t T Λ Ψ y < ⊤) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ yLip, IsLipschitzCurveOn t T yLip ∧ yLip ∈ Γ ∧
      factoredEnergy t T Λ Ψ yLip ≤ factoredEnergy t T Λ Ψ y + ε := by
  let infW : ℝ≥0∞ := sInf (factoredEnergy t T Λ Ψ '' {u | MemW1pInterval p t T u ∧ u ∈ Γ})
  let infLip : ℝ≥0∞ := sInf (factoredEnergy t T Λ Ψ '' {u | IsLipschitzCurveOn t T u ∧ u ∈ Γ})
  have hinf_eq : infW = infLip := noLavrentievPhenomenon_iff.mp hphen
  have hinfW_le : infW ≤ factoredEnergy t T Λ Ψ y := sInf_le (mem_image_of_mem _ ⟨hyW, hyΓ⟩)
  have hlt_add : infLip < infLip + (ε : ℝ≥0∞) :=
    ENNReal.lt_add_right (hinf_eq ▸ hinfW_le.trans_lt hFy).ne (ENNReal.coe_pos.mpr hε).ne'
  obtain ⟨_, ⟨yLip, ⟨hyLip, hyLipΓ⟩, rfl⟩, hyLip_lt⟩ := sInf_lt_iff.mp hlt_add
  exact ⟨yLip, hyLip, hyLipΓ, hyLip_lt.le.trans (add_le_add (hinf_eq ▸ hinfW_le) le_rfl)⟩

end EnergyConvergence

/-! ### 2. Growth Condition `(M_B^t)` (Section 6, Remark 6.1(1)) -/

section GrowthConditionMBt

/-- Growth Condition `(M_B^t)` along `y` for a perspective function/selection `P`:
there exist `λ > ‖y'‖₁ / (T - t)` and `ν₀ > 0` such that `P(s, z, v)` is uniformly bounded below
on every `ρ`-well-inside slice (`ρ > 0`) of `[t, T] × y([t, T]) × B_λ ∩ Dom(Λ)` and uniformly
bounded above on `{(s, z, v) ∈ Dom(Λ) | s ∈ [t, T], z ∈ y([t, T]), ν₀ ≤ ‖v‖}`. -/
def HasGrowthConditionMBt (t T : ℝ) {n : ℕ}
    (Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (d : (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞)
    (y : ℝ → EuclideanSpace ℝ (Fin n))
    (P : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ lam : ℝ, (∫ s in Icc t T, ‖deriv y s‖) / (T - t) < lam ∧
    (∀ ρ : ℝ, 0 < ρ → ∃ m_inf : ℝ,
      ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, ∀ v : EuclideanSpace ℝ (Fin n),
        ‖v‖ < lam → (s, z, v) ∈ effectiveDom t T Λ →
        ENNReal.ofReal ρ ≤ setDistLike d (s, z, v) (ambientDomCompl t T Λ) →
        m_inf ≤ P (s, z, v)) ∧
    ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∃ M_sup : ℝ,
      ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, ∀ v : EuclideanSpace ℝ (Fin n),
        ν₀ ≤ ‖v‖ → (s, z, v) ∈ effectiveDom t T Λ → P (s, z, v) ≤ M_sup

theorem hasGrowthConditionMBt_def (t T : ℝ) {n : ℕ}
    (Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (d : (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞)
    (y : ℝ → EuclideanSpace ℝ (Fin n))
    (P : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ) :
    HasGrowthConditionMBt t T Λ d y P =
      (∃ lam : ℝ, (∫ s in Icc t T, ‖deriv y s‖) / (T - t) < lam ∧
        (∀ ρ : ℝ, 0 < ρ → ∃ m_inf : ℝ,
          ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, ∀ v : EuclideanSpace ℝ (Fin n),
            ‖v‖ < lam → (s, z, v) ∈ effectiveDom t T Λ →
            ENNReal.ofReal ρ ≤ setDistLike d (s, z, v) (ambientDomCompl t T Λ) →
            m_inf ≤ P (s, z, v)) ∧
        ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∃ M_sup : ℝ,
          ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, ∀ v : EuclideanSpace ℝ (Fin n),
            ν₀ ≤ ‖v‖ → (s, z, v) ∈ effectiveDom t T Λ → P (s, z, v) ≤ M_sup) := by
  unfold HasGrowthConditionMBt; rfl

@[simp, grind =]
theorem hasGrowthConditionMBt_iff {t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {d : (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞}
    {y : ℝ → EuclideanSpace ℝ (Fin n)}
    {P : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ} :
    HasGrowthConditionMBt t T Λ d y P ↔
      ∃ lam : ℝ, (∫ s in Icc t T, ‖deriv y s‖) / (T - t) < lam ∧
        (∀ ρ : ℝ, 0 < ρ → ∃ m_inf : ℝ,
          ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, ∀ v : EuclideanSpace ℝ (Fin n),
            ‖v‖ < lam → (s, z, v) ∈ effectiveDom t T Λ →
            ENNReal.ofReal ρ ≤ setDistLike d (s, z, v) (ambientDomCompl t T Λ) →
            m_inf ≤ P (s, z, v)) ∧
        ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∃ M_sup : ℝ,
          ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, ∀ v : EuclideanSpace ℝ (Fin n),
            ν₀ ≤ ‖v‖ → (s, z, v) ∈ effectiveDom t T Λ → P (s, z, v) ≤ M_sup :=
  (hasGrowthConditionMBt_def t T Λ d y P).to_iff

private lemma nonempty_perspectiveSubdiff_of_pos_setDistLike {t T s : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {d : (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞}
    {z v : EuclideanSpace ℝ (Fin n)} (hstar : HasStarShapedVelDom t T Λ)
    (hd : IsDistanceLikeOn t T d) (hconv : IsRadiallyConvexAtTime Λ s)
    (hv : (s, z, v) ∈ effectiveDom t T Λ)
    (hpos : 0 < setDistLike d (s, z, v) (ambientDomCompl t T Λ)) :
    (perspectiveSubdiff Λ s z v).Nonempty := by
  obtain ⟨hs, hv_fin⟩ := mem_effectiveDom_iff.mp hv
  refine nonempty_perspectiveSubdiff_of_lt_top hs hstar hconv hv_fin ?_
  by_cases hv0 : v = 0
  · exact Or.inl hv0
  · refine Or.inr ?_
    have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    obtain ⟨ρ, hρ, hρ_le⟩ : ∃ ρ : ℝ, 0 < ρ ∧
        ENNReal.ofReal ρ ≤ setDistLike d (s, z, v) (ambientDomCompl t T Λ) := by
      rcases eq_top_or_lt_top (setDistLike d (s, z, v) (ambientDomCompl t T Λ)) with htop | hlt
      · exact ⟨1, zero_lt_one, htop ▸ le_top⟩
      · exact ⟨_, ENNReal.toReal_pos hpos.ne' hlt.ne, (ENNReal.ofReal_toReal hlt.ne).le⟩
    refine ⟨ρ / (2 * ‖v‖), div_pos hρ (by positivity), ?_⟩
    by_contra! htop_eq
    have hcompl : (s, z, (1 + ρ / (2 * ‖v‖)) • v) ∈ ambientDomCompl t T Λ :=
      mem_ambientDomCompl_iff.mpr ⟨hs, top_le_iff.mp htop_eq⟩
    have hd_eq : d (s, z, v) (s, z, (1 + ρ / (2 * ‖v‖)) • v) = ENNReal.ofReal (ρ / 2) := by
      rw [(isDistanceLikeOn_iff.mp hd).2 s hs z v,
        show (1 + ρ / (2 * ‖v‖)) • v - v = (ρ / (2 * ‖v‖)) • v by
          rw [add_smul, one_smul, add_sub_cancel_left],
        norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hρ (by positivity)),
        show ρ / (2 * ‖v‖) * ‖v‖ = ρ / 2 by field_simp [hv_norm.ne']]
    have hle_inf : setDistLike d (s, z, v) (ambientDomCompl t T Λ) ≤ ENNReal.ofReal (ρ / 2) :=
      setDistLike_apply _ _ _ ▸
        (sInf_le (mem_image_of_mem (d (s, z, v)) hcompl)).trans_eq hd_eq
    linarith [(ENNReal.ofReal_le_ofReal_iff (half_pos hρ).le).mp (hρ_le.trans hle_inf)]

/-- Section 6, Remark 6.1(1): under Structure Assumptions `(S_0)` and `(A_c)`, `IsDistanceLikeOn`,
`HasVelTriangleOn`, `(B^w_{y,Λ})`, and `(B'_{y,Λ})`, there exists a perspective subgradient
selection `P` satisfying Growth Condition `(M_B^t)` along `y` (`HasGrowthConditionMBt t T Λ d y P`).
At a.e. `s ∈ [t, T]` and every ray-interior point (including all well-inside points),
`P(s, z, v) ∈ perspectiveSubdiff Λ s z v`. -/
theorem exists_perspectiveSubdiff_hasGrowthConditionMBt {t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {d : (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞}
    {y : ℝ → EuclideanSpace ℝ (Fin n)}
    (htT : t ≤ T) (hStruct : HasStructurePropsOn t T Λ)
    (hd : IsDistanceLikeOn t T d) (htri : HasVelTriangleOn t T d)
    (hBw : ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, ∀ v,
      ‖v‖ ≤ ν₀ → (s, z, v) ∈ effectiveDom t T Λ → (Λ (s, z, v)).toReal ≤ M₀)
    (hB' : ∃ lam : ℝ, (∫ s in Icc t T, ‖deriv y s‖) / (T - t) < lam ∧
      ∀ B, B ⊆ Icc t T ×ˢ ((y '' Icc t T) ×ˢ Metric.closedBall 0 lam) →
        IsWellInsideDom t T Λ d B → ∃ M : ℝ, ∀ ω ∈ B, (Λ ω).toReal ≤ M) :
    ∃ P : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ,
      HasGrowthConditionMBt t T Λ d y P ∧
      (∀ ω, (perspectiveSubdiff Λ ω.1 ω.2.1 ω.2.2).Nonempty →
        P ω ∈ perspectiveSubdiff Λ ω.1 ω.2.1 ω.2.2) ∧
      (∀ᵐ s ∂volume.restrict (Icc t T), ∀ z v, (s, z, v) ∈ effectiveDom t T Λ →
        (0 < setDistLike d (s, z, v) (ambientDomCompl t T Λ) ∨
          v = 0 ∨ ∃ δ : ℝ, 0 < δ ∧ (s, z, (1 + δ) • v) ∈ effectiveDom t T Λ) →
        P (s, z, v) ∈ perspectiveSubdiff Λ s z v) := by
  classical
  let P : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ := fun ω ↦
    if h : (perspectiveSubdiff Λ ω.1 ω.2.1 ω.2.2).Nonempty then h.some else 0
  obtain ⟨hstar, hrad⟩ := hasStructurePropsOn_iff.mp hStruct
  have hconv_ae := isRadiallyConvexVelOn_iff_ae_isRadiallyConvexAtTime.mp hrad
  obtain ⟨ν₀, hν₀, M₀, _, hBw'⟩ := hBw
  obtain ⟨lam, hlam_gt, hB'_bdd⟩ := hB'
  have havg_nn : 0 ≤ (∫ s in Icc t T, ‖deriv y s‖) / (T - t) :=
    div_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) (sub_nonneg.mpr htT)
  let lam₁ : ℝ := ((∫ s in Icc t T, ‖deriv y s‖) / (T - t) + lam) / 2
  have hlam₁_gt : (∫ s in Icc t T, ‖deriv y s‖) / (T - t) < lam₁ := by dsimp [lam₁]; linarith
  have hlam₁_lt : lam₁ < lam := by dsimp [lam₁]; linarith
  have hlam₁_pos : 0 < lam₁ := havg_nn.trans_lt hlam₁_gt
  refine ⟨P, hasGrowthConditionMBt_iff.mpr ⟨lam₁, hlam₁_gt, fun ρ hρ ↦ ?_, ν₀, hν₀, 3 * M₀, ?_⟩,
    fun ω hne ↦ by dsimp [P]; rw [dite_eq_left hne]; exact hne.some_mem, ?_⟩
  · let B := {ω : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
      ω ∈ effectiveDom t T Λ ∧ ω.2.1 ∈ y '' Icc t T ∧ ‖ω.2.2‖ ≤ lam ∧
      ENNReal.ofReal (ρ / 2) ≤ setDistLike d ω (ambientDomCompl t T Λ)}
    obtain ⟨M, hM⟩ := hB'_bdd B (fun _ hω ↦
      ⟨(mem_effectiveDom_iff.mp hω.1).1, hω.2.1, mem_closedBall_zero_iff.mpr hω.2.2.1⟩)
      (isWellInsideDom_iff.mpr ⟨fun _ hω ↦ hω.1, ρ / 2, half_pos hρ, fun _ hω ↦ hω.2.2.2⟩)
    let δ : ℝ := min (1 / 2) (min ((lam - lam₁) / lam₁) (ρ / (2 * lam₁)))
    have hδ_pos : 0 < δ := lt_min (by norm_num)
      (lt_min (div_pos (sub_pos.mpr hlam₁_lt) hlam₁_pos) (div_pos hρ (by positivity)))
    refine ⟨-max (M / δ) 0, fun s _ z hz v hv_lt hdom hdist ↦ ?_⟩
    dsimp [P]; split_ifs with hne
    · have habs := abs_mem_perspectiveSubdiff_le_of_wellInside hd htri hlam₁_pos hlam₁_lt hρ
        (fun ω h1 h2 h3 h4 ↦ hM ω ⟨h1, h2, h3, h4⟩) hdom hz hv_lt.le hdist hne.some_mem
      linarith [(abs_le.mp habs).1, le_max_left (M / δ) 0]
    · linarith [le_max_right (M / δ) 0]
  · intro s _ z hz v hv_ge hdom
    dsimp [P]; split_ifs with hne
    · exact le_three_mul_of_mem_perspectiveSubdiff hstar hν₀ hBw' hdom hz hv_ge hne.some_mem
    · positivity
  · filter_upwards [hconv_ae] with s hconv_s z v hdom hcond
    have hne : (perspectiveSubdiff Λ s z v).Nonempty := by
      rcases hcond with hpos | h0 | ⟨δ, hδ, hfinδ⟩
      · exact nonempty_perspectiveSubdiff_of_pos_setDistLike hstar hd hconv_s hdom hpos
      · exact nonempty_perspectiveSubdiff_of_lt_top (mem_effectiveDom_iff.mp hdom).1 hstar
          hconv_s (mem_effectiveDom_iff.mp hdom).2 (Or.inl h0)
      · exact nonempty_perspectiveSubdiff_of_lt_top (mem_effectiveDom_iff.mp hdom).1 hstar
          hconv_s (mem_effectiveDom_iff.mp hdom).2
          (Or.inr ⟨δ, hδ, (mem_effectiveDom_iff.mp hfinδ).2⟩)
    dsimp [P]; rw [dite_eq_left hne]; exact hne.some_mem

/-- Real-valued variant of `exists_perspectiveSubdiff_hasGrowthConditionMBt`: when `Λ` is finite
everywhere on `[t, T] × ℝⁿ × ℝⁿ`, `HasVelTriangleOn t T d` is unnecessary because
`ambientDomCompl t T Λ = ∅`. -/
theorem exists_perspectiveSubdiff_hasGrowthConditionMBt_realValued {t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {d : (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞}
    {y : ℝ → EuclideanSpace ℝ (Fin n)}
    (htT : t ≤ T) (hrad : IsRadiallyConvexVelOn t T Λ)
    (hΛ_real : ∀ s ∈ Icc t T, ∀ z v, Λ (s, z, v) < ⊤)
    (hBw : ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, ∀ v,
      ‖v‖ ≤ ν₀ → (s, z, v) ∈ effectiveDom t T Λ → (Λ (s, z, v)).toReal ≤ M₀)
    (hB' : ∃ lam : ℝ, (∫ s in Icc t T, ‖deriv y s‖) / (T - t) < lam ∧
      ∀ B, B ⊆ Icc t T ×ˢ ((y '' Icc t T) ×ˢ Metric.closedBall 0 lam) →
        IsWellInsideDom t T Λ d B → ∃ M : ℝ, ∀ ω ∈ B, (Λ ω).toReal ≤ M) :
    ∃ P : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ,
      HasGrowthConditionMBt t T Λ d y P ∧
      (∀ ω, (perspectiveSubdiff Λ ω.1 ω.2.1 ω.2.2).Nonempty →
        P ω ∈ perspectiveSubdiff Λ ω.1 ω.2.1 ω.2.2) ∧
      (∀ᵐ s ∂volume.restrict (Icc t T), ∀ z v, s ∈ Icc t T →
        P (s, z, v) ∈ perspectiveSubdiff Λ s z v) := by
  classical
  have hstar : HasStarShapedVelDom t T Λ :=
    hasStarShapedVelDom_iff.mpr fun s hs z v r _ _ _ ↦ hΛ_real s hs z (r • v)
  have hemp : ambientDomCompl t T Λ = ∅ := by
    ext ω; simp only [mem_ambientDomCompl_iff, mem_empty_iff_false, iff_false, not_and]
    exact fun hs htop ↦ (hΛ_real ω.1 hs ω.2.1 ω.2.2).ne htop
  obtain ⟨ν₀, hν₀, M₀, _, hBw'⟩ := hBw
  obtain ⟨lam, hlam_gt, hB'_bdd⟩ := hB'
  have havg_nn : 0 ≤ (∫ s in Icc t T, ‖deriv y s‖) / (T - t) :=
    div_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) (sub_nonneg.mpr htT)
  let lam₁ : ℝ := ((∫ s in Icc t T, ‖deriv y s‖) / (T - t) + lam) / 2
  have hlam₁_gt : (∫ s in Icc t T, ‖deriv y s‖) / (T - t) < lam₁ := by dsimp [lam₁]; linarith
  have hlam₁_lt : lam₁ < lam := by dsimp [lam₁]; linarith
  have hlam₁_pos : 0 < lam₁ := havg_nn.trans_lt hlam₁_gt
  let P : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ := fun ω ↦
    if h : (perspectiveSubdiff Λ ω.1 ω.2.1 ω.2.2).Nonempty then h.some else 0
  obtain ⟨M, hM⟩ := hB'_bdd (Icc t T ×ˢ ((y '' Icc t T) ×ˢ Metric.closedBall 0 lam)) Subset.rfl
    (isWellInsideDom_iff.mpr ⟨fun ω hω ↦ mem_effectiveDom_iff.mpr ⟨hω.1, hΛ_real ω.1 hω.1 _ _⟩,
      1, zero_lt_one, fun ω _ ↦ by simp [setDistLike_apply, hemp]⟩)
  let δ : ℝ := min (1 / 2) ((lam - lam₁) / lam₁)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos (sub_pos.mpr hlam₁_lt) hlam₁_pos)
  refine ⟨P, hasGrowthConditionMBt_iff.mpr ⟨lam₁, hlam₁_gt, fun ρ _ ↦ ?_, ν₀, hν₀, 3 * M₀, ?_⟩,
    fun ω hne ↦ by dsimp [P]; rw [dite_eq_left hne]; exact hne.some_mem, ?_⟩
  · refine ⟨-max (M / δ) 0, fun s hs z hz v hv_lt _ _ ↦ ?_⟩
    dsimp [P]; split_ifs with hne
    · have hM_plus : (Λ (s, z, (1 + δ) • v)).toReal ≤ M := by
        refine hM (s, z, (1 + δ) • v) ⟨hs, hz, mem_closedBall_zero_iff.mpr ?_⟩
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
        have h1 : δ * lam₁ ≤ lam - lam₁ := (le_div_iff₀ hlam₁_pos).mp (min_le_right _ _)
        nlinarith [mul_le_mul_of_nonneg_left hv_lt.le (by linarith : 0 ≤ 1 + δ)]
      have hsub := (mem_radialSubdiff_iff.mp
        (mem_perspectiveSubdiff_iff_sub_mem_radialSubdiff.mp hne.some_mem)).2
        (1 + δ) (by linarith) (hΛ_real s hs z _)
      have h_neg : -hne.some ≤ M / δ := by
        rw [le_div_iff₀ hδ_pos]
        nlinarith [mul_nonneg (ENNReal.toReal_nonneg : 0 ≤ (Λ (s, z, v)).toReal)
          (by linarith : 0 ≤ 1 + δ)]
      linarith [le_max_left (M / δ) 0]
    · linarith [le_max_right (M / δ) 0]
  · intro s _ z hz v hv_ge hdom
    dsimp [P]; split_ifs with hne
    · exact le_three_mul_of_mem_perspectiveSubdiff hstar hν₀ hBw' hdom hz hv_ge hne.some_mem
    · positivity
  · filter_upwards [isRadiallyConvexVelOn_iff_ae_isRadiallyConvexAtTime.mp hrad] with
      s hconv_s z v hs
    have hne : (perspectiveSubdiff Λ s z v).Nonempty :=
      nonempty_perspectiveSubdiff_of_lt_top hs hstar hconv_s (hΛ_real s hs z v)
        (Or.inr ⟨1, zero_lt_one, hΛ_real s hs z _⟩)
    dsimp [P]; rw [dite_eq_left hne]; exact hne.some_mem

end GrowthConditionMBt

end Papers.arxiv_2201_07222
