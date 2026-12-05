module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shanfa Lai, Guolin Qin, and Weicheng Zhan, "Existence and Stability of the Lamb Dipoles for the
Quasi-Geostrophic Shallow-Water Equations", arXiv:2206.02174 (v1),
https://arxiv.org/abs/2206.02174. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2206_02174.Multiplier

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Section 6: Half-Plane Conservation Laws, Perturbation Invariants, and `L¹(Π)` Upgrade

Develops the orbital-distance calculus, half-plane conservation laws for `L²`-regular QGSW
solutions, initial-perturbation invariant convergence, and compact-support `L¹(Π)` norm upgrade
for Section 6 (`\label{sect5}`) and Section 1.3 (`\label{thm1.4}`) of Shanfa Lai, Guolin Qin, and
Weicheng Zhan, *Existence and Stability of the Lamb Dipoles for the Quasi-Geostrophic
Shallow-Water Equations* (`main.tex`, `arXiv:2206.02174v1`), proved
under standard Lean axioms:

1. **Orbital norm, totalization finiteness guards, and orbital distances** (`orbitalNorm_congr_ae`,
   `orbitalNorm_horizTranslate`, `orbitalNorm_sub_comm`, `orbitalNorm_add_le`,
   `orbitalNorm_triangle`, `eLpNorm_impulse_sub_lt_top`, `horizTranslate_mem_maximizerSet`,
   `orbitalDistMaximizers_eq_orbitalDistDipole`): invariance of `orbitalNorm` under almost-
   everywhere equality on `Π` and horizontal shifts, triangle inequality under `L¹(Π) ∩ L²(Π)` and
   `x₂`-impulse integrability guards, finiteness of all three `eLpNorm` terms in
   `orbitalNorm (ζ₀ - ω₀)` when `x ↦ x₂ ζ₀(x)` is integrable on `Π` (preventing `(∞ : ℝ≥0∞).toReal`
   from evaluating to `0`), and identification of `orbitalDistMaximizers μ ν lam` with
   `orbitalDistDipole lam (lambDipoleSpeed lam μ)` for `ν ≥ thresholdNu lam μ`.
2. **Half-plane conservation laws for `L²`-regular QGSW solutions**
   (`isLpRegularSolution_two_halfPlane_conservation`): transfers whole-plane conservation of
   nonnegativity, odd `x₂`-symmetry, `L¹`/`L²` norms, fluid impulse, and kinetic energy from
   `IsLpRegularSolution 2 (oddExtendSecond ζ₀) ζ` to the upper half-plane `Π`.
3. **Perturbation invariant convergence** (`maximizer_invariants_eq`,
   `tendsto_invariants_of_orbitalNorm_tendsto_zero`): along any perturbation sequence `ζ₀ n`
   approaching `ω_seq n ∈ maximizerSet μ ν lam` in `orbitalNorm`, proves convergence of `∫_Π ζ₀ n`
   to `μ * lambVarRho lam < ν`, uniform `L²(Π)` boundedness, `impulseHalfPlane (ζ₀ n) → μ`, and
   `qgswEnergy lam (ζ₀ n) → supEnergy μ ν lam`.
4. **Scheffé / compact-support `L¹(Π)` upgrade**
   (`tendsto_orbitalNorm_zero_of_lp2_impulse_and_mass`): upgrades `L²(Π)` convergence, `x₂`-weighted
   `L¹(Π)` convergence, and half-plane mass convergence `∫_Π f k → μ * lambVarRho lam` of
   nonnegative functions `f k` to full `orbitalNorm (f k - ωLim) → 0` via compact support of `ωLim`.

## Main declarations

* `Papers.«arxiv-2206.02174».orbitalNorm_congr_ae`,
  `Papers.«arxiv-2206.02174».orbitalNorm_horizTranslate`,
  `Papers.«arxiv-2206.02174».orbitalNorm_sub_comm`,
  `Papers.«arxiv-2206.02174».orbitalNorm_triangle`,
  `Papers.«arxiv-2206.02174».eLpNorm_impulse_sub_lt_top`,
  `Papers.«arxiv-2206.02174».horizTranslate_mem_maximizerSet`,
  `Papers.«arxiv-2206.02174».orbitalDistMaximizers_eq_orbitalDistDipole`.
* `Papers.«arxiv-2206.02174».isLpRegularSolution_two_halfPlane_conservation`.
* `Papers.«arxiv-2206.02174».maximizer_invariants_eq`,
  `Papers.«arxiv-2206.02174».tendsto_invariants_of_orbitalNorm_tendsto_zero`.
* `Papers.«arxiv-2206.02174».tendsto_orbitalNorm_zero_of_lp2_impulse_and_mass`.

## Source correspondence

* `main.tex` (`arXiv:2206.02174v1`):
  - Section 1.3, Definition `1.1` (`\label{def:1.3}`) and Theorem `1.2` (`\label{thm1.4}`, lines
    478–498): `isLpRegularSolution_two_halfPlane_conservation`,
    `orbitalDistMaximizers_eq_orbitalDistDipole`.
  - Section 6 (`\label{sect5}`), Theorem `6.1` (`\label{lm5.1}`, lines 1344–1388):
    `tendsto_invariants_of_orbitalNorm_tendsto_zero`,
    `tendsto_orbitalNorm_zero_of_lp2_impulse_and_mass`.

## Formalization notes

None (note on Lean `.toReal` totalization guarding: because `orbitalNorm` converts extended-real
`eLpNorm` quantities via `ENNReal.toReal` and `(∞ : ℝ≥0∞).toReal = 0`, theorems bounding initial
perturbations in `orbitalNorm` include explicit `IntegrableOn (fun x ↦ x 1 * ζ₀ x)
PDE.upperHalfPlane volume` hypotheses alongside `MemLp ζ₀ 1` and `MemLp ζ₀ 2` so that
`eLpNorm (fun x ↦ x 1 * (ζ₀ x - ω₀ x)) 1 < ∞`; see `eLpNorm_impulse_sub_lt_top`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric PDE Set
open scoped ENNReal Real Topology

namespace Papers.arxiv_2206_02174

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Orbital-norm properties, totalization finiteness guard, and orbital distances -/

/-- Almost-everywhere equality on `PDE.upperHalfPlane` preserves `orbitalNorm`. -/
theorem orbitalNorm_congr_ae {f g : E2 → ℝ}
    (h : f =ᵐ[volume.restrict PDE.upperHalfPlane] g) :
    orbitalNorm f = orbitalNorm g := by
  have himp : (fun x : E2 ↦ x 1 * f x) =ᵐ[volume.restrict PDE.upperHalfPlane]
      fun x : E2 ↦ x 1 * g x :=
    h.mono fun x hx ↦ by dsimp only; rw [hx]
  rw [orbitalNorm_def, orbitalNorm_def, eLpNorm_congr_ae h, eLpNorm_congr_ae h,
    eLpNorm_congr_ae himp]

/-- Horizontal translation `horizTranslate c` preserves `orbitalNorm`. -/
theorem orbitalNorm_horizTranslate (c : ℝ) (f : E2 → ℝ) :
    orbitalNorm (horizTranslate c f) = orbitalNorm f := by
  let μU : Measure E2 := volume.restrict PDE.upperHalfPlane
  let τ : E2 ≃ₜ E2 := Homeomorph.addRight (c • horizUnit)
  have hmp : MeasurePreserving τ μU μU := measurePreserving_add_horizUnit_upperHalfPlane c
  have hcomp : horizTranslate c f = f ∘ τ := by ext x; simp [τ]
  have himp_comp : (fun x : E2 ↦ x 1 * horizTranslate c f x) =
      (fun y : E2 ↦ y 1 * f y) ∘ τ := by ext x; simp [τ, horizTranslate_apply]
  rw [orbitalNorm_def, orbitalNorm_def, himp_comp, hcomp,
    ← τ.measurableEmbedding.eLpNorm_map_measure,
    ← τ.measurableEmbedding.eLpNorm_map_measure,
    ← τ.measurableEmbedding.eLpNorm_map_measure, hmp.map_eq]

/-- Symmetry `orbitalNorm (f - g) = orbitalNorm (g - f)` of the orbital distance norm. -/
theorem orbitalNorm_sub_comm (f g : E2 → ℝ) :
    orbitalNorm (f - g) = orbitalNorm (g - f) := by
  have hfg : f - g = -(g - f) := (neg_sub g f).symm
  have himp : (fun x : E2 ↦ x 1 * (f - g) x) = -(fun x : E2 ↦ x 1 * (g - f) x) := by
    ext x; simp [Pi.sub_apply]; ring
  rw [orbitalNorm_def, orbitalNorm_def, himp, hfg, eLpNorm_neg, eLpNorm_neg, eLpNorm_neg]

private lemma eLpNorm_add_toReal_le {u v : E2 → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hu : MemLp u p (volume.restrict PDE.upperHalfPlane))
    (hv : MemLp v p (volume.restrict PDE.upperHalfPlane)) :
    (eLpNorm (u + v) p (volume.restrict PDE.upperHalfPlane)).toReal ≤
      (eLpNorm u p (volume.restrict PDE.upperHalfPlane)).toReal +
        (eLpNorm v p (volume.restrict PDE.upperHalfPlane)).toReal :=
  (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hu.eLpNorm_ne_top, hv.eLpNorm_ne_top⟩)
    (eLpNorm_add_le hp)).trans_eq (ENNReal.toReal_add hu.eLpNorm_ne_top hv.eLpNorm_ne_top)

/-- Subadditivity of `orbitalNorm` on functions in `L¹(Π) ∩ L²(Π)` with integrable `x₂`-impulse
density on `PDE.upperHalfPlane`. -/
theorem orbitalNorm_add_le {f g : E2 → ℝ}
    (hf1 : MemLp f 1 (volume.restrict PDE.upperHalfPlane))
    (hf2 : MemLp f 2 (volume.restrict PDE.upperHalfPlane))
    (hf_imp : IntegrableOn (fun x ↦ x 1 * f x) PDE.upperHalfPlane volume)
    (hg1 : MemLp g 1 (volume.restrict PDE.upperHalfPlane))
    (hg2 : MemLp g 2 (volume.restrict PDE.upperHalfPlane))
    (hg_imp : IntegrableOn (fun x ↦ x 1 * g x) PDE.upperHalfPlane volume) :
    orbitalNorm (f + g) ≤ orbitalNorm f + orbitalNorm g := by
  have h1 := eLpNorm_add_toReal_le le_rfl hf1 hg1
  have h2 := eLpNorm_add_toReal_le one_le_two hf2 hg2
  have huf : MemLp (fun x : E2 ↦ x 1 * f x) 1 (volume.restrict PDE.upperHalfPlane) :=
    memLp_one_iff_integrable.mpr hf_imp
  have hug : MemLp (fun x : E2 ↦ x 1 * g x) 1 (volume.restrict PDE.upperHalfPlane) :=
    memLp_one_iff_integrable.mpr hg_imp
  have hfun : (fun x : E2 ↦ x 1 * (f + g) x) =
      (fun x : E2 ↦ x 1 * f x) + fun x : E2 ↦ x 1 * g x := by ext x; simp [mul_add]
  have h3 := hfun ▸ eLpNorm_add_toReal_le le_rfl huf hug
  rw [orbitalNorm_def, orbitalNorm_def, orbitalNorm_def]
  linarith

/-- Triangle inequality for `orbitalNorm` guarded by `L¹(Π) ∩ L²(Π)` and `x₂`-impulse
integrability on `PDE.upperHalfPlane` so that `ENNReal.toReal` never evaluates `∞` to `0`. -/
theorem orbitalNorm_triangle {f g h : E2 → ℝ}
    (hfg1 : MemLp (f - g) 1 (volume.restrict PDE.upperHalfPlane))
    (hfg2 : MemLp (f - g) 2 (volume.restrict PDE.upperHalfPlane))
    (hfg_imp : IntegrableOn (fun x ↦ x 1 * (f - g) x) PDE.upperHalfPlane volume)
    (hgh1 : MemLp (g - h) 1 (volume.restrict PDE.upperHalfPlane))
    (hgh2 : MemLp (g - h) 2 (volume.restrict PDE.upperHalfPlane))
    (hgh_imp : IntegrableOn (fun x ↦ x 1 * (g - h) x) PDE.upperHalfPlane volume) :
    orbitalNorm (f - h) ≤ orbitalNorm (f - g) + orbitalNorm (g - h) := by
  rw [← sub_add_sub_cancel f g h]
  exact orbitalNorm_add_le hfg1 hfg2 hfg_imp hgh1 hgh2 hgh_imp

/-- Totalization finiteness guard: when `ζ₀` and `ω₀` have integrable `x₂`-impulse densities on
`PDE.upperHalfPlane` (in particular whenever `ω₀ ∈ admissibleSet μ ν` or
`ω₀ ∈ maximizerSet μ ν lam`), `x ↦ x 1 * (ζ₀ x - ω₀ x)` is integrable on `PDE.upperHalfPlane` and
has finite `L¹(Π)` extended seminorm `< ∞`, ensuring that the impulse term in
`orbitalNorm (ζ₀ - ω₀)` never degenerates via `(∞ : ℝ≥0∞).toReal = 0`. -/
theorem eLpNorm_impulse_sub_lt_top {ζ₀ ω₀ : E2 → ℝ}
    (hζ₀_imp : IntegrableOn (fun x ↦ x 1 * ζ₀ x) PDE.upperHalfPlane volume)
    (hω₀_imp : IntegrableOn (fun x ↦ x 1 * ω₀ x) PDE.upperHalfPlane volume) :
    IntegrableOn (fun x ↦ x 1 * (ζ₀ x - ω₀ x)) PDE.upperHalfPlane volume ∧
      eLpNorm (fun x ↦ x 1 * (ζ₀ x - ω₀ x)) 1 (volume.restrict PDE.upperHalfPlane) <
        (∞ : ℝ≥0∞) := by
  have hint : IntegrableOn (fun x ↦ x 1 * (ζ₀ x - ω₀ x)) PDE.upperHalfPlane volume :=
    (hζ₀_imp.sub hω₀_imp).congr_fun (fun x _ ↦ (mul_sub (x 1) (ζ₀ x) (ω₀ x)).symm)
      PDE.measurableSet_upperHalfPlane
  exact ⟨hint, (memLp_one_iff_integrable.mpr hint).eLpNorm_lt_top⟩

/-- Horizontal translation preserves `maximizerSet μ ν lam` for `1 < lam`, `0 < μ`, and
`thresholdNu lam μ ≤ ν`. -/
theorem horizTranslate_mem_maximizerSet {lam μ ν : ℝ} (hlam : 1 < lam) (hμ : 0 < μ)
    (hν : thresholdNu lam μ ≤ ν) (c : ℝ) {ω : E2 → ℝ} (hω : ω ∈ maximizerSet μ ν lam) :
    horizTranslate c ω ∈ maximizerSet μ ν lam := by
  obtain ⟨c₀, hc₀⟩ := (corollary_4_6_maximizerSet_eq hlam hμ hν ω).mp hω
  refine (corollary_4_6_maximizerSet_eq hlam hμ hν _).mpr ⟨c + c₀, ?_⟩
  rw [← horizTranslate_horizTranslate]
  exact ((measurePreserving_add_horizUnit_upperHalfPlane c).quasiMeasurePreserving.ae hc₀).mono
    fun _ hx ↦ by simpa only [horizTranslate_apply] using hx

/-- `orbitalDistMaximizers μ ν lam f` is nonnegative for every `f`. -/
theorem orbitalDistMaximizers_nonneg (μ ν lam : ℝ) (f : E2 → ℝ) :
    0 ≤ orbitalDistMaximizers μ ν lam f := by
  rw [orbitalDistMaximizers_def]
  exact Real.sInf_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ orbitalNorm_nonneg _

/-- Upper bound `orbitalDistMaximizers μ ν lam f ≤ orbitalNorm (f - ω)` for any maximizer
`ω ∈ maximizerSet μ ν lam`. -/
theorem orbitalDistMaximizers_le_of_mem {μ ν lam : ℝ} {ω : E2 → ℝ}
    (hω : ω ∈ maximizerSet μ ν lam) (f : E2 → ℝ) :
    orbitalDistMaximizers μ ν lam f ≤ orbitalNorm (f - ω) := by
  rw [orbitalDistMaximizers_def]
  exact csInf_le ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ orbitalNorm_nonneg _⟩ ⟨ω, hω, rfl⟩

/-- `orbitalDistDipole lam W f` is nonnegative for every `f`. -/
theorem orbitalDistDipole_nonneg (lam W : ℝ) (f : E2 → ℝ) :
    0 ≤ orbitalDistDipole lam W f := by
  rw [orbitalDistDipole_def]
  exact Real.sInf_nonneg fun _ ⟨_, h⟩ ↦ h ▸ orbitalNorm_nonneg _

/-- Upper bound on `orbitalDistDipole lam W f` at any horizontal shift `c : ℝ`. -/
theorem orbitalDistDipole_le (lam W c : ℝ) (f : E2 → ℝ) :
    orbitalDistDipole lam W f ≤ orbitalNorm (f - horizTranslate c (lambVorticity lam W)) := by
  rw [orbitalDistDipole_def]
  exact csInf_le ⟨0, fun _ ⟨_, h⟩ ↦ h ▸ orbitalNorm_nonneg _⟩ ⟨c, rfl⟩

/-- For `1 < lam`, `0 < μ`, and `thresholdNu lam μ ≤ ν`, the orbital distance to
`maximizerSet μ ν lam` coincides with the orbital distance to the translating QGSW Lamb dipole
family of speed `lambDipoleSpeed lam μ`. -/
theorem orbitalDistMaximizers_eq_orbitalDistDipole {lam μ ν : ℝ}
    (hlam : 1 < lam) (hμ : 0 < μ) (hν : thresholdNu lam μ ≤ ν) (f : E2 → ℝ) :
    orbitalDistMaximizers μ ν lam f =
      orbitalDistDipole lam (lambDipoleSpeed lam μ) f := by
  set W : ℝ := lambDipoleSpeed lam μ
  rw [orbitalDistMaximizers_def, orbitalDistDipole_def]
  congr 1
  ext r
  simp only [mem_image, mem_range]
  constructor
  · rintro ⟨ω, hω, rfl⟩
    obtain ⟨c, hc⟩ := (corollary_4_6_maximizerSet_eq hlam hμ hν ω).mp hω
    exact ⟨c, (orbitalNorm_congr_ae (hc.mono fun x hx ↦ by dsimp only [W]; simp [hx])).symm⟩
  · rintro ⟨c, rfl⟩
    exact ⟨horizTranslate c (lambVorticity lam W),
      (corollary_4_6_maximizerSet_eq hlam hμ hν _).mpr ⟨c, EventuallyEq.rfl⟩, rfl⟩

/-- If `orbitalDistMaximizers μ ν lam f ≤ δ` and `0 < η`, there exists a maximizer
`ω ∈ maximizerSet μ ν lam` (`1 < lam`, `0 < μ`, `0 < ν`) with `orbitalNorm (f - ω) < δ + η`. -/
theorem exists_maximizer_orbitalNorm_lt_of_orbitalDistMaximizers_le {lam μ ν δ η : ℝ}
    (hlam : 1 < lam) (hμ : 0 < μ) (hν : 0 < ν) {f : E2 → ℝ}
    (hdist : orbitalDistMaximizers μ ν lam f ≤ δ) (hη : 0 < η) :
    ∃ ω ∈ maximizerSet μ ν lam, orbitalNorm (f - ω) < δ + η := by
  have hne : ((fun ω ↦ orbitalNorm (f - ω)) '' maximizerSet μ ν lam).Nonempty :=
    (maximizerSet_nonempty hlam hμ hν).1.image _
  rw [orbitalDistMaximizers_def] at hdist
  obtain ⟨_, ⟨ω, hω, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_le_of_pos hdist hη)
  exact ⟨ω, hω, hlt⟩

/-! ### 2. Half-plane conservation laws for `L²`-regular QGSW solutions -/

private lemma volume_second_zero_conservation : volume {x : E2 | x 1 = 0} = 0 := by
  let e : ℝ × ℝ ≃ᵐ E2 :=
    (MeasurableEquiv.finTwoArrow).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have hmp : MeasurePreserving e (volume.prod volume) volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp
      (Measure.volume_eq_prod (α := ℝ) (β := ℝ) ▸ (volume_preserving_finTwoArrow ℝ).symm)
  have hpre : e ⁻¹' {x : E2 | x 1 = 0} = univ ×ˢ ({0} : Set ℝ) := by ext ⟨a, b⟩; simp [e]
  have hm : MeasurableSet {x : E2 | x 1 = 0} :=
    measurableSet_eq_fun (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable
      measurable_const
  rw [← hmp.map_eq, Measure.map_apply e.measurable hm, hpre, Measure.prod_prod,
    measure_singleton, mul_zero]

private lemma ae_eq_oddExtendSecond_of_ae_odd {q : E2 → ℝ}
    (hodd : ∀ᵐ x ∂volume, q (PDE.reflectSecond x) = -q x) :
    q =ᵐ[volume] oddExtendSecond q := by
  filter_upwards [hodd, compl_mem_ae_iff.mpr volume_second_zero_conservation] with x hx_odd hx_ne0
  rcases lt_trichotomy 0 (x 1) with hpos | heq | hneg
  · exact (oddExtendSecond_of_pos q hpos).symm
  · exact absurd heq.symm hx_ne0
  · rw [oddExtendSecond_of_neg q hneg, hx_odd, neg_neg]

private lemma eLpNorm_oddExtendSecond {f : E2 → ℝ} {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hptop : p ≠ (∞ : ℝ≥0∞))
    (hf : MemLp f p (volume.restrict PDE.upperHalfPlane)) :
    eLpNorm (oddExtendSecond f) p volume =
      (2 : ℝ≥0∞) ^ (1 / p.toReal) * eLpNorm f p (volume.restrict PDE.upperHalfPlane) := by
  let μU : Measure E2 := volume.restrict PDE.upperHalfPlane
  let L : Set E2 := {x | x 1 < 0}
  let Z : Set E2 := {x | x 1 = 0}
  have hmL : MeasurableSet L :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous continuous_const).measurableSet
  have hmZ : MeasurableSet Z :=
    measurableSet_eq_fun (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable
      measurable_const
  have hdisj_UL : Disjoint PDE.upperHalfPlane L := Set.disjoint_left.mpr fun x hx1 (hx2 : x 1 < 0) ↦
    by linarith [PDE.mem_upperHalfPlane_iff.mp hx1]
  have hdisj_Z : Disjoint (PDE.upperHalfPlane ∪ L) Z :=
    Set.disjoint_left.mpr fun x hx (hz : x 1 = 0) ↦ by
      rcases hx with hx1 | (hx2 : x 1 < 0)
      · linarith [PDE.mem_upperHalfPlane_iff.mp hx1]
      · linarith
  have huniv_set : (PDE.upperHalfPlane ∪ L) ∪ Z = univ := by
    ext x
    simp only [mem_union, PDE.mem_upperHalfPlane_iff, L, Z, Set.mem_ofPred_eq, mem_univ, iff_true]
    rcases lt_trichotomy 0 (x 1) with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h.symm
    · exact Or.inl (Or.inr h)
  have hvol_decomp : (volume : Measure E2) = μU + volume.restrict L := by
    conv_lhs => rw [← Measure.restrict_univ (μ := volume), ← huniv_set,
      Measure.restrict_union hdisj_Z hmZ,
      Measure.restrict_eq_zero.mpr volume_second_zero_conservation, add_zero,
      Measure.restrict_union hdisj_UL hmL]
  have hq_lp : MemLp (oddExtendSecond f) p volume := memLp_oddExtendSecond hf
  set q : ℝ := p.toReal
  have hq_pos : 0 < q := ENNReal.toReal_pos hp0 hptop
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hq_lp.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hf.aestronglyMeasurable]
  have hU_eq : (∫⁻ x, ‖oddExtendSecond f x‖ₑ ^ q ∂μU) = ∫⁻ x, ‖f x‖ₑ ^ q ∂μU :=
    setLIntegral_congr_fun PDE.measurableSet_upperHalfPlane fun x hx ↦ by
      rw [oddExtendSecond_of_pos f (PDE.mem_upperHalfPlane_iff.mp hx)]
  have hL_eq : (∫⁻ x, ‖oddExtendSecond f x‖ₑ ^ q ∂volume.restrict L) =
      ∫⁻ x, ‖f x‖ₑ ^ q ∂μU := by
    have hemb : MeasurableEmbedding PDE.reflectSecond :=
      PDE.reflectSecond.toHomeomorph.measurableEmbedding
    have hpre : L = PDE.reflectSecond ⁻¹' PDE.upperHalfPlane := by ext x; simp [L]
    have hmap : Measure.map PDE.reflectSecond (volume.restrict L) = μU := by
      rw [hpre, ← hemb.restrict_map, PDE.measurePreserving_reflectSecond.map_eq]
    have htr := hemb.lintegral_map (μ := volume.restrict L)
      (f := fun y : E2 ↦ ‖oddExtendSecond f (PDE.reflectSecond y)‖ₑ ^ q)
    have hcongr_L : (∫⁻ x, ‖oddExtendSecond f (PDE.reflectSecond (PDE.reflectSecond x))‖ₑ ^ q
        ∂volume.restrict L) = ∫⁻ x, ‖oddExtendSecond f x‖ₑ ^ q ∂volume.restrict L :=
      lintegral_congr fun x ↦ by rw [PDE.reflectSecond_reflectSecond]
    rw [hmap] at htr
    rw [← hcongr_L, ← htr]
    exact setLIntegral_congr_fun PDE.measurableSet_upperHalfPlane fun y hy ↦ by
      rw [oddExtendSecond_reflectSecond,
        oddExtendSecond_of_pos f (PDE.mem_upperHalfPlane_iff.mp hy), eNorm_neg]
  conv_lhs => rw [hvol_decomp]
  rw [lintegral_add_measure, hU_eq, hL_eq, ← two_mul,
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq_pos.le)]

private lemma kineticEnergyWhole_congr_ae {q₁ q₂ : E2 → ℝ} (h : q₁ =ᵐ[volume] q₂) :
    kineticEnergyWhole q₁ = kineticEnergyWhole q₂ := by
  have hstream : ∀ x : E2, besselStreamWhole q₁ x = besselStreamWhole q₂ x := fun x ↦ by
    rw [besselStreamWhole_apply, besselStreamWhole_apply]
    exact integral_congr_ae (h.mono fun y hy ↦ by dsimp only; rw [hy])
  rw [kineticEnergyWhole_def, kineticEnergyWhole_def]
  congr 1
  exact integral_congr_ae (h.mono fun x hx ↦ by dsimp only; rw [hx, hstream x])

/-- Half-plane conservation laws for an `L²`-regular QGSW solution `ζ` with initial data
`oddExtendSecond ζ₀` generated from a nonnegative vorticity `ζ₀ ∈ L¹(Π) ∩ L²(Π)` with integrable
`x₂`-impulse density on `PDE.upperHalfPlane`. -/
theorem isLpRegularSolution_two_halfPlane_conservation {ζ₀ : E2 → ℝ} {ζ : ℝ → E2 → ℝ}
    (hζ₀_nn : ∀ᵐ x ∂volume.restrict PDE.upperHalfPlane, 0 ≤ ζ₀ x)
    (hζ₀1 : MemLp ζ₀ 1 (volume.restrict PDE.upperHalfPlane))
    (hζ₀2 : MemLp ζ₀ 2 (volume.restrict PDE.upperHalfPlane))
    (hζ₀_imp : IntegrableOn (fun x ↦ x 1 * ζ₀ x) PDE.upperHalfPlane volume)
    (hsol : IsLpRegularSolution 2 (oddExtendSecond ζ₀) ζ) {t : ℝ} (ht : 0 ≤ t) :
    (∀ᵐ x ∂volume.restrict PDE.upperHalfPlane, 0 ≤ ζ t x) ∧
      (ζ t =ᵐ[volume] oddExtendSecond (ζ t)) ∧
      (MemLp (ζ t) 1 (volume.restrict PDE.upperHalfPlane) ∧
        MemLp (ζ t) 2 (volume.restrict PDE.upperHalfPlane)) ∧
      IntegrableOn (fun x ↦ x 1 * ζ t x) PDE.upperHalfPlane volume ∧
      ((∫ x in PDE.upperHalfPlane, ζ t x) = ∫ x in PDE.upperHalfPlane, ζ₀ x) ∧
      (eLpNorm (ζ t) 1 (volume.restrict PDE.upperHalfPlane) =
        eLpNorm ζ₀ 1 (volume.restrict PDE.upperHalfPlane)) ∧
      (eLpNorm (ζ t) 2 (volume.restrict PDE.upperHalfPlane) =
        eLpNorm ζ₀ 2 (volume.restrict PDE.upperHalfPlane)) ∧
      (impulseHalfPlane (ζ t) = impulseHalfPlane ζ₀) ∧
      ∀ lam : ℝ, qgswEnergy lam (ζ t) = qgswEnergy lam ζ₀ := by
  let μU : Measure E2 := volume.restrict PDE.upperHalfPlane
  rw [isLpRegularSolution_iff] at hsol
  obtain ⟨-, -, -, hlp_whole, -, -, hkin_whole, himp_whole, hnorm_whole, hsymm⟩ := hsol
  have hq₀_nn : ∀ᵐ x ∂μU, 0 ≤ oddExtendSecond ζ₀ x := by
    filter_upwards [ae_restrict_mem PDE.measurableSet_upperHalfPlane, hζ₀_nn] with x hxU hx_nn
    rwa [oddExtendSecond_of_pos ζ₀ (PDE.mem_upperHalfPlane_iff.mp hxU)]
  have hq₀_odd : ∀ᵐ x ∂volume, oddExtendSecond ζ₀ (PDE.reflectSecond x) = -oddExtendSecond ζ₀ x :=
    Eventually.of_forall (oddExtendSecond_reflectSecond ζ₀)
  obtain ⟨hζt_nn, hζt_odd⟩ := hsymm ⟨hq₀_nn, hq₀_odd⟩ t ht
  have hζt_ae_odd : ζ t =ᵐ[volume] oddExtendSecond (ζ t) :=
    ae_eq_oddExtendSecond_of_ae_odd hζt_odd
  obtain ⟨hζt1_w, hζt2_w⟩ := hlp_whole t ht
  have hof2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  rw [hof2] at hζt2_w
  have hζt1 : MemLp (ζ t) 1 μU := hζt1_w.mono_measure Measure.restrict_le_self
  have hζt2 : MemLp (ζ t) 2 μU := hζt2_w.mono_measure Measure.restrict_le_self
  obtain ⟨hq₀_imp_int, hq₀_imp_eq⟩ := impulseWhole_oddExtendSecond hζ₀_imp
  obtain ⟨hζt_imp_w, hζt_imp_eq_w⟩ := himp_whole hq₀_imp_int t ht
  have hζt_imp : IntegrableOn (fun x ↦ x 1 * ζ t x) PDE.upperHalfPlane volume :=
    hζt_imp_w.integrableOn
  have he1 : eLpNorm (ζ t) 1 μU = eLpNorm ζ₀ 1 μU := by
    have hw := hnorm_whole 1 ⟨le_rfl, one_le_two⟩ t ht
    rw [ENNReal.ofReal_one, eLpNorm_congr_ae hζt_ae_odd,
      eLpNorm_oddExtendSecond one_ne_zero ENNReal.one_ne_top hζt1,
      eLpNorm_oddExtendSecond one_ne_zero ENNReal.one_ne_top hζ₀1] at hw
    have hc0 : (2 : ℝ≥0∞) ^ (1 / (1 : ℝ≥0∞).toReal) ≠ 0 := by norm_num
    have hctop : (2 : ℝ≥0∞) ^ (1 / (1 : ℝ≥0∞).toReal) ≠ (∞ : ℝ≥0∞) := by norm_num
    exact (ENNReal.mul_right_inj hc0 hctop).mp hw
  have he2 : eLpNorm (ζ t) 2 μU = eLpNorm ζ₀ 2 μU := by
    have hw := hnorm_whole 2 ⟨one_le_two, le_rfl⟩ t ht
    rw [hof2, eLpNorm_congr_ae hζt_ae_odd,
      eLpNorm_oddExtendSecond two_ne_zero ENNReal.ofNat_ne_top hζt2,
      eLpNorm_oddExtendSecond two_ne_zero ENNReal.ofNat_ne_top hζ₀2] at hw
    have hc0 : (2 : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞).toReal) ≠ 0 :=
      (ENNReal.rpow_pos two_pos ENNReal.ofNat_ne_top).ne'
    have hctop : (2 : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞).toReal) ≠ (∞ : ℝ≥0∞) :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofNat_ne_top
    exact (ENNReal.mul_right_inj hc0 hctop).mp hw
  have hmass_eq : (∫ x in PDE.upperHalfPlane, ζ t x) = ∫ x in PDE.upperHalfPlane, ζ₀ x := by
    rw [← eLpNorm_one_toReal_eq_integral hζt1 hζt_nn,
      ← eLpNorm_one_toReal_eq_integral hζ₀1 hζ₀_nn, he1]
  have himp_eq : impulseHalfPlane (ζ t) = impulseHalfPlane ζ₀ := by
    have hwhole_t : impulseWhole (ζ t) = 2 * impulseHalfPlane (ζ t) := by
      have hcongr : impulseWhole (ζ t) = impulseWhole (oddExtendSecond (ζ t)) := by
        rw [impulseWhole_def, impulseWhole_def]
        exact integral_congr_ae (hζt_ae_odd.mono fun x hx ↦ by dsimp only; rw [hx])
      exact hcongr.trans (impulseWhole_oddExtendSecond hζt_imp).2
    linarith [hζt_imp_eq_w, hwhole_t, hq₀_imp_eq]
  have hkin_eq : PDE.besselKineticEnergy (ζ t) = PDE.besselKineticEnergy ζ₀ := by
    calc PDE.besselKineticEnergy (ζ t)
        = kineticEnergyWhole (oddExtendSecond (ζ t)) :=
          (kineticEnergyWhole_oddExtendSecond hζt1 hζt2).symm
      _ = kineticEnergyWhole (ζ t) := (kineticEnergyWhole_congr_ae hζt_ae_odd).symm
      _ = kineticEnergyWhole (oddExtendSecond ζ₀) := hkin_whole t ht
      _ = PDE.besselKineticEnergy ζ₀ := kineticEnergyWhole_oddExtendSecond hζ₀1 hζ₀2
  have hsq_eq : (∫ x in PDE.upperHalfPlane, (ζ t x) ^ 2) =
      ∫ x in PDE.upperHalfPlane, (ζ₀ x) ^ 2 := by
    rw [← eLpNorm_two_toReal_sq_eq_integral_sq hζt2,
      ← eLpNorm_two_toReal_sq_eq_integral_sq hζ₀2, he2]
  refine ⟨hζt_nn, hζt_ae_odd, ⟨hζt1, hζt2⟩, hζt_imp, hmass_eq, he1, he2, himp_eq, fun lam ↦ ?_⟩
  rw [qgswEnergy_apply, qgswEnergy_apply, hkin_eq, hsq_eq]

/-! ### 3. Maximizer invariants and initial-perturbation invariant convergence -/

/-- Every maximizer `ω ∈ maximizerSet μ ν lam` (`1 < lam`, `0 < μ`, `thresholdNu lam μ ≤ ν`) has
half-plane mass `μ * lambVarRho lam`, `L¹(Π)` norm `μ * lambVarRho lam`, `L²(Π)` norm equal to
`eLpNorm (lambVorticity lam (lambDipoleSpeed lam μ)) 2 (volume.restrict PDE.upperHalfPlane)`,
impulse `μ`, and QGSW energy `supEnergy μ ν lam`. -/
theorem maximizer_invariants_eq {lam μ ν : ℝ} (hlam : 1 < lam) (hμ : 0 < μ)
    (hν : thresholdNu lam μ ≤ ν) {ω : E2 → ℝ} (hω : ω ∈ maximizerSet μ ν lam) :
    (∫ x in PDE.upperHalfPlane, ω x) = μ * lambVarRho lam ∧
      (eLpNorm ω 1 (volume.restrict PDE.upperHalfPlane)).toReal = μ * lambVarRho lam ∧
      eLpNorm ω 2 (volume.restrict PDE.upperHalfPlane) =
        eLpNorm (lambVorticity lam (lambDipoleSpeed lam μ)) 2
          (volume.restrict PDE.upperHalfPlane) ∧
      impulseHalfPlane ω = μ ∧
      qgswEnergy lam ω = supEnergy μ ν lam := by
  let μU : Measure E2 := volume.restrict PDE.upperHalfPlane
  set W : ℝ := lambDipoleSpeed lam μ
  have hW : 0 < W := lambDipoleSpeed_pos hlam hμ
  obtain ⟨c, hc⟩ := (corollary_4_6_maximizerSet_eq hlam hμ hν ω).mp hω
  obtain ⟨hadm, hE_eq⟩ := mem_maximizerSet_iff.mp hω
  obtain ⟨-, hω1, -, hω_nn, himp_eq, -⟩ := mem_admissibleSet_iff.mp hadm
  let τ : E2 ≃ₜ E2 := Homeomorph.addRight (c • horizUnit)
  have hmp : MeasurePreserving τ μU μU := measurePreserving_add_horizUnit_upperHalfPlane c
  have hmass : (∫ x in PDE.upperHalfPlane, ω x) = μ * lambVarRho lam := by
    have htr : (∫ x, horizTranslate c (lambVorticity lam W) x ∂μU) =
        ∫ x, lambVorticity lam W x ∂μU := by
      simpa only [horizTranslate_apply, Homeomorph.coe_addRight, τ] using
        hmp.integral_comp τ.measurableEmbedding (lambVorticity lam W)
    have hscale : (∫ x in PDE.upperHalfPlane, lambVorticity lam W x) =
        W * ∫ x in PDE.upperHalfPlane, lambVorticity lam 1 x := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun PDE.measurableSet_upperHalfPlane fun x _ ↦
        lambVorticity_eq_mul_one lam hW.le x
    rw [integral_congr_ae hc, htr, hscale]
    dsimp only [W]
    rw [lambDipoleSpeed_def, lambVarRho_def, impulseHalfPlane_def, PDE.upperHalfPlane_def]
    ring
  have he1 : (eLpNorm ω 1 μU).toReal = μ * lambVarRho lam :=
    (eLpNorm_one_toReal_eq_integral hω1 hω_nn).trans hmass
  have he2 : eLpNorm ω 2 μU = eLpNorm (lambVorticity lam W) 2 μU := by
    have hcomp : horizTranslate c (lambVorticity lam (lambDipoleSpeed lam μ)) =
        lambVorticity lam W ∘ τ := by ext x; dsimp only [W]; simp [τ]
    rw [eLpNorm_congr_ae hc, hcomp, ← τ.measurableEmbedding.eLpNorm_map_measure, hmp.map_eq]
  exact ⟨hmass, he1, he2, himp_eq, hE_eq⟩

/-- Along any sequence `ζ₀ : ℕ → E2 → ℝ` in `L¹(Π) ∩ L²(Π)` with integrable `x₂`-impulse density
approaching a sequence `ω_seq n ∈ maximizerSet μ ν lam` in `orbitalNorm` (`1 < lam`, `0 < μ`,
`thresholdNu lam μ ≤ ν`), the half-plane mass converges to `μ * lambVarRho lam` (eventually `≤ ν`),
the `L²(Π)` norm is uniformly bounded, the half-plane impulse converges to `μ`, and `qgswEnergy lam`
converges to `supEnergy μ ν lam`. -/
theorem tendsto_invariants_of_orbitalNorm_tendsto_zero {lam μ ν : ℝ}
    (hlam : 1 < lam) (hμ : 0 < μ) (hν : thresholdNu lam μ ≤ ν)
    {ζ₀ ω_seq : ℕ → E2 → ℝ}
    (hζ₀1 : ∀ n, MemLp (ζ₀ n) 1 (volume.restrict PDE.upperHalfPlane))
    (hζ₀2 : ∀ n, MemLp (ζ₀ n) 2 (volume.restrict PDE.upperHalfPlane))
    (hζ₀_imp : ∀ n, IntegrableOn (fun x ↦ x 1 * ζ₀ n x) PDE.upperHalfPlane volume)
    (hω : ∀ n, ω_seq n ∈ maximizerSet μ ν lam)
    (htend : Tendsto (fun n ↦ orbitalNorm (ζ₀ n - ω_seq n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x in PDE.upperHalfPlane, ζ₀ n x) atTop (𝓝 (μ * lambVarRho lam)) ∧
      (∀ᶠ n in atTop, (∫ x in PDE.upperHalfPlane, ζ₀ n x) ≤ ν) ∧
      (∃ C > 0, ∀ n, (eLpNorm (ζ₀ n) 2 (volume.restrict PDE.upperHalfPlane)).toReal ≤ C) ∧
      Tendsto (fun n ↦ impulseHalfPlane (ζ₀ n)) atTop (𝓝 μ) ∧
      Tendsto (fun n ↦ qgswEnergy lam (ζ₀ n)) atTop (𝓝 (supEnergy μ ν lam)) := by
  let μU : Measure E2 := volume.restrict PDE.upperHalfPlane
  let d : ℕ → E2 → ℝ := fun n ↦ ζ₀ n - ω_seq n
  let A₁ : ℕ → ℝ := fun n ↦ (eLpNorm (d n) 1 μU).toReal
  let A₂ : ℕ → ℝ := fun n ↦ (eLpNorm (d n) 2 μU).toReal
  let A₃ : ℕ → ℝ := fun n ↦ (eLpNorm (fun x ↦ x 1 * d n x) 1 μU).toReal
  have hA₁_tend : Tendsto A₁ atTop (𝓝 0) := squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg)
    (fun n ↦ by rw [orbitalNorm_def]; linarith [ENNReal.toReal_nonneg (a := eLpNorm (d n) 2 μU),
      ENNReal.toReal_nonneg (a := eLpNorm (fun x ↦ x 1 * d n x) 1 μU)]) htend
  have hA₂_tend : Tendsto A₂ atTop (𝓝 0) := squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg)
    (fun n ↦ by rw [orbitalNorm_def]; linarith [ENNReal.toReal_nonneg (a := eLpNorm (d n) 1 μU),
      ENNReal.toReal_nonneg (a := eLpNorm (fun x ↦ x 1 * d n x) 1 μU)]) htend
  have hA₃_tend : Tendsto A₃ atTop (𝓝 0) := squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg)
    (fun n ↦ by rw [orbitalNorm_def]; linarith [ENNReal.toReal_nonneg (a := eLpNorm (d n) 1 μU),
      ENNReal.toReal_nonneg (a := eLpNorm (d n) 2 μU)]) htend
  have hω_adm : ∀ n, ω_seq n ∈ admissibleSet μ ν := fun n ↦ (mem_maximizerSet_iff.mp (hω n)).1
  have hω1 : ∀ n, MemLp (ω_seq n) 1 μU := fun n ↦ (mem_admissibleSet_iff.mp (hω_adm n)).2.1
  have hω2 : ∀ n, MemLp (ω_seq n) 2 μU := fun n ↦ (mem_admissibleSet_iff.mp (hω_adm n)).1
  have hω_imp : ∀ n, IntegrableOn (fun x ↦ x 1 * ω_seq n x) PDE.upperHalfPlane volume :=
    fun n ↦ (mem_admissibleSet_iff.mp (hω_adm n)).2.2.1
  have hinv := fun n ↦ maximizer_invariants_eq hlam hμ hν (hω n)
  have hd1 : ∀ n, MemLp (d n) 1 μU := fun n ↦ (hζ₀1 n).sub (hω1 n)
  have hd2 : ∀ n, MemLp (d n) 2 μU := fun n ↦ (hζ₀2 n).sub (hω2 n)
  -- 1. Mass convergence and eventual bound `≤ ν`
  have hmass_tend : Tendsto (fun n ↦ ∫ x in PDE.upperHalfPlane, ζ₀ n x) atTop
      (𝓝 (μ * lambVarRho lam)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hA₁_tend
    rw [← (hinv n).1, ← integral_sub (memLp_one_iff_integrable.mp (hζ₀1 n))
      (memLp_one_iff_integrable.mp (hω1 n))]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    dsimp only [A₁, d]
    rw [eLpNorm_one_eq_lintegral_eNorm (hd1 n).aestronglyMeasurable,
      ← integral_norm_eq_lintegral_eNorm (hd1 n).aestronglyMeasurable]
    rfl
  have hmass_ev : ∀ᶠ n in atTop, (∫ x in PDE.upperHalfPlane, ζ₀ n x) ≤ ν :=
    (hmass_tend.eventually
      (Iio_mem_nhds ((mul_lambVarRho_lt_thresholdNu lam μ).trans_le hν))).mono fun _ hn ↦ hn.le
  -- 2. L² norm convergence and uniform bound
  set M₂ : ℝ := (eLpNorm (lambVorticity lam (lambDipoleSpeed lam μ)) 2 μU).toReal
  have hl2_tend : Tendsto (fun n ↦ (eLpNorm (ζ₀ n) 2 μU).toReal) atTop (𝓝 M₂) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hA₂_tend
    rw [Real.norm_eq_abs, abs_sub_le_iff]
    have hM₂_n : (eLpNorm (ω_seq n) 2 μU).toReal = M₂ := by rw [(hinv n).2.2.1]
    have htr1 : (eLpNorm (ζ₀ n) 2 μU).toReal ≤ A₂ n + (eLpNorm (ω_seq n) 2 μU).toReal :=
      sub_add_cancel (ζ₀ n) (ω_seq n) ▸ eLpNorm_add_toReal_le one_le_two (hd2 n) (hω2 n)
    have htr2 : (eLpNorm (ω_seq n) 2 μU).toReal ≤ (eLpNorm (ζ₀ n) 2 μU).toReal + A₂ n := by
      have hadd : ω_seq n = ζ₀ n + (-d n) := by ext x; simp [d]
      simpa only [← hadd, eLpNorm_neg] using
        eLpNorm_add_toReal_le one_le_two (hζ₀2 n) (hd2 n).neg
    exact ⟨by linarith, by linarith⟩
  obtain ⟨B₂, hB₂⟩ := hl2_tend.bddAbove_range
  have hl2_bdd : ∃ C > 0, ∀ n, (eLpNorm (ζ₀ n) 2 μU).toReal ≤ C :=
    ⟨max B₂ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun n ↦
      (hB₂ ⟨n, rfl⟩).trans (le_max_left _ _)⟩
  -- 3. Impulse convergence
  have himp_tend : Tendsto (fun n ↦ impulseHalfPlane (ζ₀ n)) atTop (𝓝 μ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hA₃_tend
    have hcongr : (∫ x in PDE.upperHalfPlane, (x 1 * ζ₀ n x - x 1 * ω_seq n x)) =
        ∫ x in PDE.upperHalfPlane, x 1 * d n x :=
      setIntegral_congr_fun PDE.measurableSet_upperHalfPlane fun x _ ↦ by
        dsimp only [d, Pi.sub_apply]; ring
    rw [← (hinv n).2.2.2.1, impulseHalfPlane_def, impulseHalfPlane_def,
      ← integral_sub (hζ₀_imp n) (hω_imp n), hcongr]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    have hd_m : MemLp (fun x ↦ x 1 * d n x) 1 μU :=
      memLp_one_iff_integrable.mpr (eLpNorm_impulse_sub_lt_top (hζ₀_imp n) (hω_imp n)).1
    dsimp only [A₃]
    rw [eLpNorm_one_eq_lintegral_eNorm hd_m.aestronglyMeasurable,
      ← integral_norm_eq_lintegral_eNorm hd_m.aestronglyMeasurable]
  -- 4. Energy convergence
  have hE_tend : Tendsto (fun n ↦ qgswEnergy lam (ζ₀ n)) atTop (𝓝 (supEnergy μ ν lam)) := by
    set C₀ : ℝ := (eLpNorm PDE.besselFundamental2D 4 volume).toReal
    set M₁ : ℝ := μ * lambVarRho lam
    have hrpow_tend : ∀ {r : ℝ} {g : ℕ → ℝ}, 0 < r → Tendsto g atTop (𝓝 0) →
        Tendsto (fun n ↦ (g n) ^ r) atTop (𝓝 0) := fun hr hg ↦ by
      simpa [Function.comp_def, Real.zero_rpow hr.ne'] using
        ((Real.continuous_rpow_const hr.le).tendsto 0).comp hg
    have hA₁_half := hrpow_tend (by positivity : (0 : ℝ) < 1 / 2) hA₁_tend
    have hA₂_half := hrpow_tend (by positivity : (0 : ℝ) < 1 / 2) hA₂_tend
    have hrpow_32 := hrpow_tend (by positivity : (0 : ℝ) < 3 / 2) hA₁_tend
    have hkin_err_tend : Tendsto (fun n ↦
        (C₀ / 2) * (A₁ n) ^ (3 / 2 : ℝ) * (A₂ n) ^ (1 / 2 : ℝ) +
          M₁ * (C₀ * (A₁ n) ^ (1 / 2 : ℝ) * (A₂ n) ^ (1 / 2 : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ (C₀ / 2) * (A₁ n) ^ (3 / 2 : ℝ) * (A₂ n) ^ (1 / 2 : ℝ))
          atTop (𝓝 0) := by simpa using (hrpow_32.const_mul (C₀ / 2)).mul hA₂_half
      have h2 : Tendsto (fun n ↦ M₁ * (C₀ * (A₁ n) ^ (1 / 2 : ℝ) * (A₂ n) ^ (1 / 2 : ℝ)))
          atTop (𝓝 0) := by simpa using ((hA₁_half.const_mul C₀).mul hA₂_half).const_mul M₁
      simpa using h1.add h2
    have hkin_diff : Tendsto
        (fun n ↦ PDE.besselKineticEnergy (ζ₀ n) - PDE.besselKineticEnergy (ω_seq n))
        atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hkin_err_tend
      rw [sub_zero, Real.norm_eq_abs]
      have hpol : PDE.besselKineticEnergy (ζ₀ n) - PDE.besselKineticEnergy (ω_seq n) =
          PDE.besselKineticEnergy (d n) +
            ∫ x in PDE.upperHalfPlane, ω_seq n x * PDE.besselPotentialHalfPlane (d n) x := by
        conv_lhs => rw [(add_sub_cancel (ω_seq n) (ζ₀ n)).symm]
        rw [PDE.besselKineticEnergy_add (hω1 n) (hω2 n) (hd1 n) (hd2 n)]
        ring
      rw [hpol]
      have hb1 := PDE.abs_besselKineticEnergy_le (hd1 n) (hd2 n)
      have hb2 : |∫ x in PDE.upperHalfPlane, ω_seq n x * PDE.besselPotentialHalfPlane (d n) x| ≤
          M₁ * (C₀ * (A₁ n) ^ (1 / 2 : ℝ) * (A₂ n) ^ (1 / 2 : ℝ)) := by
        rw [← Real.norm_eq_abs]
        set B_pot : ℝ := C₀ * (A₁ n) ^ (1 / 2 : ℝ) * (A₂ n) ^ (1 / 2 : ℝ)
        have hω_int : Integrable (ω_seq n) μU := memLp_one_iff_integrable.mp (hω1 n)
        calc ‖∫ x, ω_seq n x * PDE.besselPotentialHalfPlane (d n) x ∂μU‖
            ≤ ∫ x, ‖ω_seq n x * PDE.besselPotentialHalfPlane (d n) x‖ ∂μU :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ x, ‖ω_seq n x‖ * B_pot ∂μU := by
              refine integral_mono_ae
                (PDE.integrableOn_mul_besselPotentialHalfPlane (hω1 n) (hd1 n) (hd2 n)).norm
                (hω_int.norm.mul_const B_pot) ?_
              filter_upwards [ae_restrict_mem PDE.measurableSet_upperHalfPlane] with x hx
              rw [norm_mul, Real.norm_eq_abs (PDE.besselPotentialHalfPlane (d n) x)]
              exact mul_le_mul_of_nonneg_left
                (PDE.abs_besselPotentialHalfPlane_le (hd1 n) (hd2 n)
                  (PDE.mem_upperHalfPlane_iff.mp hx).le) (norm_nonneg _)
          _ = M₁ * B_pot := by
              rw [integral_mul_const, ← (hinv n).2.1,
                eLpNorm_one_eq_lintegral_eNorm (hω1 n).aestronglyMeasurable,
                ← integral_norm_eq_lintegral_eNorm (hω1 n).aestronglyMeasurable]
      exact (abs_add_le _ _).trans (add_le_add hb1 hb2)
    have hsq_diff : Tendsto
        (fun n ↦ (∫ x in PDE.upperHalfPlane, (ζ₀ n x) ^ 2) -
          ∫ x in PDE.upperHalfPlane, (ω_seq n x) ^ 2) atTop (𝓝 0) := by
      have hrew : (fun n ↦ (∫ x in PDE.upperHalfPlane, (ζ₀ n x) ^ 2) -
            ∫ x in PDE.upperHalfPlane, (ω_seq n x) ^ 2) =
          fun n ↦ (eLpNorm (ζ₀ n) 2 μU).toReal ^ 2 - M₂ ^ 2 := by
        ext n
        rw [← eLpNorm_two_toReal_sq_eq_integral_sq (hζ₀2 n),
          ← eLpNorm_two_toReal_sq_eq_integral_sq (hω2 n), (hinv n).2.2.1]
      rw [hrew, show (0 : ℝ) = M₂ ^ 2 - M₂ ^ 2 by ring]
      exact (hl2_tend.pow 2).sub tendsto_const_nhds
    have htot_diff : Tendsto (fun n ↦ qgswEnergy lam (ζ₀ n) - supEnergy μ ν lam) atTop (𝓝 0) := by
      have hrew : (fun n ↦ qgswEnergy lam (ζ₀ n) - supEnergy μ ν lam) =
          fun n ↦ (PDE.besselKineticEnergy (ζ₀ n) - PDE.besselKineticEnergy (ω_seq n)) -
            (1 / (2 * lam)) * ((∫ x in PDE.upperHalfPlane, (ζ₀ n x) ^ 2) -
              ∫ x in PDE.upperHalfPlane, (ω_seq n x) ^ 2) := by
        ext n; rw [← (hinv n).2.2.2.2, qgswEnergy_apply, qgswEnergy_apply]; ring
      rw [hrew]
      simpa using hkin_diff.sub (hsq_diff.const_mul (1 / (2 * lam)))
    simpa using htot_diff.add (tendsto_const_nhds (x := supEnergy μ ν lam))
  exact ⟨hmass_tend, hmass_ev, hl2_bdd, himp_tend, hE_tend⟩

/-! ### 4. Scheffé / compact-support `L¹(Π)` upgrade to `orbitalNorm` convergence -/

/-- Scheffé / compact-support `L¹(Π)` upgrade: if `ωLim ∈ maximizerSet μ ν lam` (`1 < lam`,
`0 < μ`, `thresholdNu lam μ ≤ ν`) and `f : ℕ → E2 → ℝ` is a sequence of almost-everywhere
nonnegative functions in `L¹(Π)` whose half-plane mass converges to `μ * lambVarRho lam`, while
`f k - ωLim → 0` in `L²(Π)` and `x ↦ x 1 * (f k x - ωLim x) → 0` in `L¹(Π)`, then
`orbitalNorm (f k - ωLim) → 0`. -/
theorem tendsto_orbitalNorm_zero_of_lp2_impulse_and_mass {lam μ ν : ℝ}
    (hlam : 1 < lam) (hμ : 0 < μ) (hν : thresholdNu lam μ ≤ ν)
    {ωLim : E2 → ℝ} (hωLim : ωLim ∈ maximizerSet μ ν lam)
    {f : ℕ → E2 → ℝ}
    (hf_nn : ∀ k, ∀ᵐ x ∂volume.restrict PDE.upperHalfPlane, 0 ≤ f k x)
    (hf1 : ∀ k, MemLp (f k) 1 (volume.restrict PDE.upperHalfPlane))
    (hmass : Tendsto (fun k ↦ ∫ x in PDE.upperHalfPlane, f k x) atTop (𝓝 (μ * lambVarRho lam)))
    (hlp2 : Tendsto (fun k ↦ eLpNorm (f k - ωLim) 2 (volume.restrict PDE.upperHalfPlane))
      atTop (𝓝 0))
    (himp : Tendsto (fun k ↦
      eLpNorm (fun x ↦ x 1 * (f k x - ωLim x)) 1 (volume.restrict PDE.upperHalfPlane))
      atTop (𝓝 0)) :
    Tendsto (fun k ↦ orbitalNorm (f k - ωLim)) atTop (𝓝 0) := by
  let μU : Measure E2 := volume.restrict PDE.upperHalfPlane
  set W : ℝ := lambDipoleSpeed lam μ
  have hW : 0 < W := lambDipoleSpeed_pos hlam hμ
  obtain ⟨c₀, hc₀⟩ := (corollary_4_6_maximizerSet_eq hlam hμ hν ωLim).mp hωLim
  have hωLim1 : MemLp ωLim 1 μU :=
    (mem_admissibleSet_iff.mp (mem_maximizerSet_iff.mp hωLim).1).2.1
  have hωLim_int : IntegrableOn ωLim PDE.upperHalfPlane volume :=
    memLp_one_iff_integrable.mp hωLim1
  have hωLim_mass : (∫ x in PDE.upperHalfPlane, ωLim x) = μ * lambVarRho lam :=
    (maximizer_invariants_eq hlam hμ hν hωLim).1
  set R : ℝ := |c₀| + lambRadius lam + 1
  let B : Set E2 := PDE.upperHalfPlane ∩ Metric.ball (0 : E2) R
  let E : Set E2 := PDE.upperHalfPlane \ Metric.ball (0 : E2) R
  have hmE : MeasurableSet E := PDE.measurableSet_upperHalfPlane.diff measurableSet_ball
  have hdisj_BE : Disjoint B E := Set.disjoint_left.mpr fun _ hxB hxE ↦ hxE.2 hxB.2
  have hunion_BE : B ∪ E = PDE.upperHalfPlane := inter_union_sdiff _ _
  have hsplit_BE : ∀ {g : E2 → ℝ}, IntegrableOn g PDE.upperHalfPlane volume →
      (∫ x in PDE.upperHalfPlane, g x) = (∫ x in B, g x) + ∫ x in E, g x := fun hg ↦ by
    rw [← hunion_BE]
    exact setIntegral_union hdisj_BE hmE (hg.mono_set inter_subset_left) (hg.mono_set sdiff_subset)
  -- `ωLim` vanishes a.e. on `E = Π \ ball 0 R`
  have hωLim_zero_E : ωLim =ᵐ[volume.restrict E] 0 := by
    have hc₀_E : ωLim =ᵐ[volume.restrict E] horizTranslate c₀ (lambVorticity lam W) :=
      ae_mono (Measure.restrict_mono sdiff_subset le_rfl) hc₀
    filter_upwards [ae_restrict_mem hmE, hc₀_E] with x ⟨hxU, hx_notB⟩ hx_eq
    have hx_norm : R ≤ ‖x‖ := by simpa [mem_ball_zero_iff] using hx_notB
    have hshift_norm : lambRadius lam ≤ ‖x + c₀ • horizUnit‖ := by
      have htri := norm_sub_le (x + c₀ • horizUnit) (c₀ • horizUnit)
      rw [add_sub_cancel_right, norm_smul, norm_horizUnit, mul_one, Real.norm_eq_abs] at htri
      dsimp only [R] at hx_norm
      linarith
    have hshift_x1 : 0 ≤ (x + c₀ • horizUnit) 1 := by
      simp [(PDE.mem_upperHalfPlane_iff.mp hxU).le]
    rw [hx_eq, horizTranslate_apply, lambVorticity_eq_zero_of_le hlam hW hshift_x1 hshift_norm]
    rfl
  -- Strong `L¹` convergence on `B` from `L²(Π)` convergence and finite measure of `B`
  have hl1_B_tend : Tendsto (fun k ↦ ∫ x in B, ‖f k x - ωLim x‖) atTop (𝓝 0) := by
    let p_exp : ℝ := 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal
    set K : ℝ≥0∞ := (volume.restrict B univ) ^ p_exp
    have hvolB_ne : volume.restrict B univ ≠ (∞ : ℝ≥0∞) := by
      rw [Measure.restrict_apply_univ]
      exact ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
    have hK_ne : K ≠ (∞ : ℝ≥0∞) :=
      ENNReal.rpow_ne_top_of_nonneg (by dsimp [p_exp]; norm_num) hvolB_ne
    have hmul_tend : Tendsto (fun k ↦ eLpNorm (f k - ωLim) 2 μU * K) atTop (𝓝 0) := by
      simpa only [zero_mul] using ENNReal.Tendsto.mul_const hlp2 (Or.inr hK_ne)
    have he_B_tend : Tendsto (fun k ↦ eLpNorm (f k - ωLim) 1 (volume.restrict B))
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul_tend
        (fun _ ↦ bot_le) fun k ↦ ?_
      have hcs := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos
        (μ := volume.restrict B) (f := f k - ωLim) (p := 1) (q := 2) one_le_two zero_lt_one
      have hmono : eLpNorm (f k - ωLim) 2 (volume.restrict B) ≤ eLpNorm (f k - ωLim) 2 μU :=
        eLpNorm_mono_measure (f k - ωLim) (Measure.restrict_mono inter_subset_left le_rfl)
      exact hcs.trans (mul_le_mul_of_nonneg_right hmono bot_le)
    refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp he_B_tend).congr fun k ↦ ?_
    have hd1_B : MemLp (f k - ωLim) 1 (volume.restrict B) :=
      ((hf1 k).sub hωLim1).mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
    dsimp only [Function.comp_apply]
    rw [eLpNorm_one_eq_lintegral_eNorm hd1_B.aestronglyMeasurable,
      ← integral_norm_eq_lintegral_eNorm hd1_B.aestronglyMeasurable]
    rfl
  -- Deduce `∫_B f k → ∫_B ωLim = μ * lambVarRho lam`
  have hωLim_mass_B : (∫ x in B, ωLim x) = μ * lambVarRho lam := by
    have hE0 : (∫ x in E, ωLim x) = 0 := by simpa using integral_congr_ae hωLim_zero_E
    linarith [hωLim_mass, hsplit_BE hωLim_int, hE0]
  have hf_int : ∀ k, IntegrableOn (f k) PDE.upperHalfPlane volume :=
    fun k ↦ memLp_one_iff_integrable.mp (hf1 k)
  have hf_mass_B_tend : Tendsto (fun k ↦ ∫ x in B, f k x) atTop (𝓝 (μ * lambVarRho lam)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hl1_B_tend
    rw [← hωLim_mass_B,
      ← integral_sub ((hf_int k).mono_set inter_subset_left) (hωLim_int.mono_set inter_subset_left)]
    exact norm_integral_le_integral_norm _
  -- Deduce `∫_E ‖f k - ωLim‖ = ∫_E f k = ∫_Π f k - ∫_B f k → 0`
  have hl1_E_tend : Tendsto (fun k ↦ ∫ x in E, ‖f k x - ωLim x‖) atTop (𝓝 0) := by
    have hdiff_tend : Tendsto
        (fun k ↦ (∫ x in PDE.upperHalfPlane, f k x) - ∫ x in B, f k x) atTop (𝓝 0) := by
      simpa using hmass.sub hf_mass_B_tend
    refine hdiff_tend.congr fun k ↦ ?_
    have hf_nn_E : ∀ᵐ x ∂volume.restrict E, 0 ≤ f k x :=
      ae_mono (Measure.restrict_mono sdiff_subset le_rfl) (hf_nn k)
    have hcongr_E : (∫ x in E, ‖f k x - ωLim x‖) = ∫ x in E, f k x := by
      refine integral_congr_ae ?_
      filter_upwards [hf_nn_E, hωLim_zero_E] with x hfx hωx
      dsimp only [Pi.zero_apply] at hωx ⊢
      rw [hωx, sub_zero, Real.norm_of_nonneg hfx]
    linarith [hsplit_BE (hf_int k), hcongr_E]
  -- Combine `B` and `E` to obtain `(eLpNorm (f k - ωLim) 1 μU).toReal → 0`
  have hl1_U_tend : Tendsto (fun k ↦ (eLpNorm (f k - ωLim) 1 μU).toReal) atTop (𝓝 0) := by
    have hsum_tend : Tendsto
        (fun k ↦ (∫ x in B, ‖f k x - ωLim x‖) + ∫ x in E, ‖f k x - ωLim x‖) atTop (𝓝 0) := by
      simpa using hl1_B_tend.add hl1_E_tend
    refine hsum_tend.congr fun k ↦ ?_
    have hd1 : MemLp (f k - ωLim) 1 μU := (hf1 k).sub hωLim1
    have hd_norm_int : IntegrableOn (fun x ↦ ‖f k x - ωLim x‖) PDE.upperHalfPlane volume :=
      (memLp_one_iff_integrable.mp hd1).norm
    rw [eLpNorm_one_eq_lintegral_eNorm hd1.aestronglyMeasurable,
      ← integral_norm_eq_lintegral_eNorm hd1.aestronglyMeasurable]
    exact (hsplit_BE hd_norm_int).symm
  have hl2_toReal_tend : Tendsto (fun k ↦ (eLpNorm (f k - ωLim) 2 μU).toReal) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlp2
  have himp_toReal_tend : Tendsto
      (fun k ↦ (eLpNorm (fun x ↦ x 1 * (f k x - ωLim x)) 1 μU).toReal) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp himp
  have horb_tend : Tendsto (fun k ↦
      (eLpNorm (f k - ωLim) 1 μU).toReal + (eLpNorm (f k - ωLim) 2 μU).toReal +
        (eLpNorm (fun x ↦ x 1 * (f k x - ωLim x)) 1 μU).toReal) atTop (𝓝 0) := by
    simpa using (hl1_U_tend.add hl2_toReal_tend).add himp_toReal_tend
  exact horb_tend.congr fun k ↦ (orbitalNorm_def (f k - ωLim)).symm

end Papers.arxiv_2206_02174

end
