module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuusuke Sugiyama, "Global existence and
   Blow-up for the 1D damped compressible Euler equations with time and space dependent
   perturbation", arXiv:2212.11072v2, https://arxiv.org/abs/2212.11072, DOI:
   https://doi.org/10.1016/j.na.2024.113658. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.PDE.DiagonalHyperbolic.Continuation
public import Papers.arxiv_2212_11072.EulerSystem

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Cauchy Problem, Maximal Lifespan, and Blow-Up Alternative (`arXiv:2212.11072v2`)

Local-in-time existence, uniqueness, maximal forward continuation, exact `\eqref{t*}` lifespan
characterization, and finite-lifespan blow-up alternative for the 1D Lagrangian damped compressible
Euler Cauchy problem (`arXiv:2212.11072v2`, Section 1.1) via the $2 \times 2$ diagonal
Riemann-invariant continuation theory under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2212_11072.hasLocallyUniformDiagC1Bounds_euler`,
  `Papers.arxiv_2212_11072.isAdmissibleDiagInit_riemannMap`: locally uniform $C^1$
  coefficient bounds on `riemannAdmissibleSet γ` and admissibility of `C^1_b` initial data with
  $u_0 \ge \delta_0$.
- `Papers.arxiv_2212_11072.eulerMaxLifespan`,
  `Papers.arxiv_2212_11072.eulerMaxSolU`, `Papers.arxiv_2212_11072.eulerMaxSolV`,
  `Papers.arxiv_2212_11072.eulerMaxLifespan_pos`,
  `Papers.arxiv_2212_11072.isSeparatedVacuumEulerSolOn_eulerMaxSol`,
  `Papers.arxiv_2212_11072.exists_isSeparatedVacuumEulerSolOn_local`,
  `Papers.arxiv_2212_11072.eq_eulerMaxSol_of_isSeparatedVacuumEulerSolOn`,
  `Papers.arxiv_2212_11072.eq_on_min_of_isClassicalEulerDampedSolOn`: canonical maximal
  solution, local existence, and global uniqueness.
- `Papers.arxiv_2212_11072.eulerMaxLifespan_lt_top_blowup_alternative`,
  `Papers.arxiv_2212_11072.eulerMaxLifespan_eq_sSup_lifespan`,
  `Papers.arxiv_2212_11072.limsup_totalNorm_eq_top_of_lt_top`: finite-lifespan blow-up
  alternative and exact identification with `\eqref{t*}`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2212.11072v2`):
- Lines 112–116 (`\eqref{nosin}`, local existence and uniqueness):
  `hasLocallyUniformDiagC1Bounds_euler`, `isAdmissibleDiagInit_riemannMap`,
  `exists_isSeparatedVacuumEulerSolOn_local`, `eq_on_min_of_isClassicalEulerDampedSolOn`.
- Lines 141–145 (`\eqref{t*}`): `eulerMaxLifespan`, `eulerMaxSolU`, `eulerMaxSolV`,
  `eulerMaxLifespan_lt_top_blowup_alternative`, `eulerMaxLifespan_eq_sSup_lifespan`,
  `limsup_totalNorm_eq_top_of_lt_top`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_11072

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology

/-! ### 1. Locally Uniform $C^1$ Bounds and Admissible Cauchy Data -/

section EulerDiagonalBounds

private lemma continuousOn_deriv_halfSpace_space {a : ℝ → ℝ → ℝ}
    (ha : ContDiffOn ℝ 1 (Function.uncurry a) (Ici 0 ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ a p.1 y) p.2) (Ici 0 ×ˢ univ) := by
  have huniq : UniqueDiffOn ℝ (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
    (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  refine ((ha.continuousOn_fderivWithin huniq le_rfl).clm_apply
    (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))).congr fun p hp ↦ ?_
  have hmap : MapsTo (fun y : ℝ ↦ (p.1, y)) univ (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
    fun _ _ ↦ ⟨hp.1, trivial⟩
  have hslice := (ha.differentiableOn one_ne_zero p hp).hasFDerivWithinAt.comp_hasDerivWithinAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)).hasDerivWithinAt hmap
  change HasDerivWithinAt (fun y ↦ a p.1 y) _ univ p.2 at hslice
  exact (hasDerivWithinAt_univ.mp hslice).deriv

private lemma hasDerivAt_halfSpace_space {a : ℝ → ℝ → ℝ}
    (ha : ContDiffOn ℝ 1 (Function.uncurry a) (Ici 0 ×ˢ univ)) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    HasDerivAt (fun y ↦ a t y) (deriv (fun y ↦ a t y) x) x := by
  have hdf := (ha.differentiableOn one_ne_zero (t, x) ⟨ht, mem_univ x⟩).hasFDerivWithinAt
  have hmap : MapsTo (fun y : ℝ ↦ (t, y)) univ (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
    fun _ _ ↦ ⟨ht, mem_univ _⟩
  have hslice := hdf.comp_hasDerivWithinAt x
    ((hasDerivAt_const x t).prodMk (hasDerivAt_id x)).hasDerivWithinAt hmap
  change HasDerivWithinAt (fun y ↦ a t y) _ univ x at hslice
  have hd := hasDerivWithinAt_univ.mp hslice
  rwa [← hd.deriv] at hd

private lemma soundSpeed_specificVolume_eq_rpow {γ : ℝ} (hγ : 1 < γ) {w : Fin 2 → ℝ}
    (hw : w ∈ riemannAdmissibleSet γ) :
    lagrangianSoundSpeed γ (specificVolumeOfRiemann γ (w 0) (w 1)) =
      (1 + (γ - 1) / 4 * (w 1 - w 0)) ^ ((γ + 1) / (γ - 1)) := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ.ne'
  have hz : 0 < 1 + (γ - 1) / 4 * (w 1 - w 0) := mem_riemannAdmissibleSet_iff.mp hw
  rw [lagrangianSoundSpeed_def, specificVolumeOfRiemann_def, ← Real.rpow_mul hz.le]
  congr 1; field_simp [hγ1]

private lemma hasFDerivAt_soundSpeed_specificVolume {γ : ℝ} (hγ : 1 < γ) {w : Fin 2 → ℝ}
    (hw : w ∈ riemannAdmissibleSet γ) :
    HasFDerivAt (fun z : Fin 2 → ℝ ↦
        lagrangianSoundSpeed γ (specificVolumeOfRiemann γ (z 0) (z 1)))
      (((γ + 1) / 4 * (specificVolumeOfRiemann γ (w 0) (w 1))⁻¹) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2) -
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2))) w := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ.ne'
  let L0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  let L1 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  let ζ : (Fin 2 → ℝ) → ℝ := fun z ↦ 1 + (γ - 1) / 4 * (z 1 - z 0)
  have hζ_pos : 0 < ζ w := mem_riemannAdmissibleSet_iff.mp hw
  have hζ_fderiv : HasFDerivAt ζ (((γ - 1) / 4) • (L1 - L0)) w := by
    simpa [ζ, L0, L1] using
      ((L1.hasFDerivAt.sub L0.hasFDerivAt).const_smul ((γ - 1) / 4)).const_add 1
  have hrpow : HasDerivAt (fun ξ : ℝ ↦ ξ ^ ((γ + 1) / (γ - 1)))
      (((γ + 1) / (γ - 1)) * (ζ w) ^ ((γ + 1) / (γ - 1) - 1)) (ζ w) :=
    Real.hasDerivAt_rpow_const (Or.inl hζ_pos.ne')
  have hcomp := (hrpow.comp_hasFDerivAt w hζ_fderiv).congr_of_eventuallyEq
    (Filter.eventually_of_mem ((isOpen_riemannAdmissibleSet γ).mem_nhds hw)
      fun z hz ↦ soundSpeed_specificVolume_eq_rpow hγ hz)
  have hu_inv : (ζ w) ^ ((γ + 1) / (γ - 1) - 1) = (specificVolumeOfRiemann γ (w 0) (w 1))⁻¹ := by
    rw [specificVolumeOfRiemann_def, ← Real.rpow_neg hζ_pos.le]
    congr 1; field_simp [hγ1]; ring
  refine hcomp.congr_fderiv ?_
  rw [smul_smul, hu_inv]
  congr 1; field_simp [hγ1]

/-- Locally uniform $C^1$ bounds (`DiagonalHyperbolic.HasLocallyUniformDiagC1Bounds`) for the
$2 \times 2$ diagonal Riemann-invariant Euler system (`eulerDiagSpeed γ`, `eulerDiagSource a`)
on the open admissible set `riemannAdmissibleSet γ` whenever $\gamma > 1$ and
`IsBoundedC1HalfSpace a`. -/
theorem hasLocallyUniformDiagC1Bounds_euler {γ : ℝ} (hγ : 1 < γ) {a : ℝ → ℝ → ℝ}
    (ha : IsBoundedC1HalfSpace a) :
    DiagonalHyperbolic.HasLocallyUniformDiagC1Bounds (riemannAdmissibleSet γ) 0
      (eulerDiagSpeed γ) (eulerDiagSource a) := by
  rw [DiagonalHyperbolic.hasLocallyUniformDiagC1Bounds_iff]
  intro Tmax hTmax K hK hKU
  have hU : IsOpen (riemannAdmissibleSet γ) := isOpen_riemannAdmissibleSet γ
  obtain ⟨δ₁, M₁, hδ₁, hδ₁M₁, hK_box⟩ :=
    exists_Icc_abs_mapsTo_of_isCompact_riemannAdmissibleSet hK hKU
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.exists_norm_le
  let R : ℝ := max R₀ 0
  have hR0 : 0 ≤ R := le_max_right R₀ 0
  have ha_iff := isBoundedC1HalfSpace_iff.mp ha
  obtain ⟨ha_c1, Ma, hMa0, hMa⟩ := ha_iff
  let L0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
  let L1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
  let Mlam : ℝ := lagrangianSoundSpeed γ δ₁
  let Llam_w : ℝ := (γ + 1) / 4 * δ₁⁻¹ * ‖L1 - L0‖
  let Mg : ℝ := Ma * R
  let Lg_x : ℝ := Ma * R
  let Lg_w : ℝ := (Ma / 2) * ‖L0 + L1‖
  have hMlam0 : 0 ≤ Mlam := (lagrangianSoundSpeed_pos hδ₁).le
  have hLlam_w0 : 0 ≤ Llam_w := by positivity
  have hMg0 : 0 ≤ Mg := mul_nonneg hMa0 hR0
  have hLg_x0 : 0 ≤ Lg_x := mul_nonneg hMa0 hR0
  have hLg_w0 : 0 ≤ Lg_w := by positivity
  let U : Set (Fin 2 → ℝ) := riemannAdmissibleSet γ
  let dom3 : Set (ℝ × ℝ × (Fin 2 → ℝ)) := Icc 0 Tmax ×ˢ univ ×ˢ U
  have hu_cont3 : ContinuousOn (fun p : ℝ × ℝ × (Fin 2 → ℝ) ↦
      specificVolumeOfRiemann γ (p.2.2 0) (p.2.2 1)) dom3 :=
    ((continuous_fst.comp_continuousOn (contDiffOn_ofRiemannMap γ).continuousOn).comp
      ((continuous_snd.comp continuous_snd).continuousOn (s := dom3)) fun _ hp ↦ hp.2.2).congr
      fun p _ ↦ (ofRiemannMap_fst γ p.2.2).symm
  have hc_cont3 : ContinuousOn (fun p : ℝ × ℝ × (Fin 2 → ℝ) ↦
      lagrangianSoundSpeed γ (specificVolumeOfRiemann γ (p.2.2 0) (p.2.2 1))) dom3 :=
    (contDiffOn_lagrangianSoundSpeed γ).continuousOn.comp hu_cont3
      fun _ hp ↦ specificVolumeOfRiemann_pos hp.2.2
  have ha_cont3 : ContinuousOn (fun p : ℝ × ℝ × (Fin 2 → ℝ) ↦ a p.1 p.2.1) dom3 :=
    ha_c1.continuousOn.comp
      ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn (s := dom3))
      fun _ hp ↦ ⟨hp.1.1, mem_univ _⟩
  have hax_cont3 : ContinuousOn (fun p : ℝ × ℝ × (Fin 2 → ℝ) ↦
      deriv (fun y ↦ a p.1 y) p.2.1) dom3 :=
    (continuousOn_deriv_halfSpace_space ha_c1).comp
      ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn (s := dom3))
      fun _ hp ↦ ⟨hp.1.1, mem_univ _⟩
  have hsum_cont3 : ContinuousOn (fun p : ℝ × ℝ × (Fin 2 → ℝ) ↦ p.2.2 0 + p.2.2 1) dom3 :=
    ((continuous_apply 0).comp (continuous_snd.comp continuous_snd) |>.add
      ((continuous_apply 1).comp (continuous_snd.comp continuous_snd))).continuousOn
  have hlam_cont3 : ContinuousOn (fun p : ℝ × ℝ × (Fin 2 → ℝ) ↦
      eulerDiagSpeed γ p.1 p.2.1 p.2.2) dom3 := by
    rw [continuousOn_pi]; intro i; fin_cases i
    · exact hc_cont3.neg.congr fun p _ ↦ eulerDiagSpeed_zero γ p.1 p.2.1 p.2.2
    · exact hc_cont3.congr fun p _ ↦ eulerDiagSpeed_one γ p.1 p.2.1 p.2.2
  have hg_cont3 : ContinuousOn (fun p : ℝ × ℝ × (Fin 2 → ℝ) ↦
      eulerDiagSource a p.1 p.2.1 p.2.2) dom3 := by
    rw [continuousOn_pi]; intro i
    exact ((ha_cont3.div_const 2).neg.mul hsum_cont3).congr fun p _ ↦
      eulerDiagSource_apply a p.1 p.2.1 p.2.2 i
  have ha_slice_cd (t : ℝ) (ht : t ∈ Icc 0 Tmax) : ContDiff ℝ 1 (a t) :=
    (ha_c1.comp_contDiff (contDiff_const.prodMk contDiff_id) fun _ ↦ ⟨ht.1, mem_univ _⟩)
  have hu_cd2 : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) ↦
      specificVolumeOfRiemann γ (p.2 0) (p.2 1)) (univ ×ˢ U) :=
    (contDiff_fst.comp_contDiffOn (((contDiffOn_ofRiemannMap γ).of_le (by simp)).comp
      (contDiffOn_snd (s := univ ×ˢ U)) fun p hp ↦ hp.2)).congr fun p _ ↦
        (ofRiemannMap_fst γ p.2).symm
  have hc_cd2 : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) ↦
      lagrangianSoundSpeed γ (specificVolumeOfRiemann γ (p.2 0) (p.2 1))) (univ ×ˢ U) :=
    ((contDiffOn_lagrangianSoundSpeed γ).of_le (by simp)).comp hu_cd2
      fun _ hp ↦ specificVolumeOfRiemann_pos hp.2
  have hc_fd_eq {t x : ℝ} {w : Fin 2 → ℝ} (hw : w ∈ U) (i : Fin 2) :
      fderiv ℝ (fun z ↦ eulerDiagSpeed γ t x z i) w =
        if i = 0 then
          -(((γ + 1) / 4 * (specificVolumeOfRiemann γ (w 0) (w 1))⁻¹) • (L1 - L0))
        else (((γ + 1) / 4 * (specificVolumeOfRiemann γ (w 0) (w 1))⁻¹) • (L1 - L0)) := by
    fin_cases i
    · have h0 : (fun z ↦ eulerDiagSpeed γ t x z 0) =
          -fun z ↦ lagrangianSoundSpeed γ (specificVolumeOfRiemann γ (z 0) (z 1)) :=
        funext fun z ↦ eulerDiagSpeed_zero γ t x z
      dsimp only; rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, h0]
      simpa [L0, L1] using (hasFDerivAt_soundSpeed_specificVolume hγ hw).neg.fderiv
    · have h1 : (fun z ↦ eulerDiagSpeed γ t x z 1) =
          fun z ↦ lagrangianSoundSpeed γ (specificVolumeOfRiemann γ (z 0) (z 1)) :=
        funext fun z ↦ eulerDiagSpeed_one γ t x z
      dsimp only; rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, h1]
      simpa [L0, L1] using (hasFDerivAt_soundSpeed_specificVolume hγ hw).fderiv
  have hg_dx_eq {t x : ℝ} {w : Fin 2 → ℝ} (ht : 0 ≤ t) (i : Fin 2) :
      deriv (fun y ↦ eulerDiagSource a t y w i) x =
        -(deriv (fun y ↦ a t y) x / 2) * (w 0 + w 1) := by
    have heq : (fun y ↦ eulerDiagSource a t y w i) = fun y ↦ (-(w 0 + w 1) / 2) * a t y :=
      funext fun y ↦ by rw [eulerDiagSource_apply]; ring
    rw [heq]
    exact (((hasDerivAt_halfSpace_space ha_c1 ht x).const_mul
      (-(w 0 + w 1) / 2)).congr_deriv (by ring)).deriv
  have hg_fd_eq (t x : ℝ) (w : Fin 2 → ℝ) (i : Fin 2) :
      fderiv ℝ (fun z ↦ eulerDiagSource a t x z i) w = -(a t x / 2) • (L0 + L1) := by
    have heq : (fun z : Fin 2 → ℝ ↦ eulerDiagSource a t x z i) =
        fun z ↦ (-(a t x / 2) • (L0 + L1)) z := by
      ext z; simp [eulerDiagSource_apply, L0, L1]; ring
    rw [heq]; exact ContinuousLinearMap.fderiv _
  refine ⟨Mlam, 0, Llam_w, Mg, Lg_x, Lg_w, DiagonalHyperbolic.hasUniformDiagC1Bounds_iff.mpr
    ⟨⟨hTmax, hMlam0, le_rfl, hLlam_w0, hMg0, hLg_x0, hLg_w0⟩, hlam_cont3, hg_cont3,
      fun t ht i ↦ ⟨?_, ?_⟩, fun i ↦ ⟨?_, ?_, ?_, ?_⟩, fun t ht x w hw i ↦ ?_⟩⟩
  · fin_cases i
    · exact hc_cd2.neg.congr fun p _ ↦ eulerDiagSpeed_zero γ t p.1 p.2
    · exact hc_cd2.congr fun p _ ↦ eulerDiagSpeed_one γ t p.1 p.2
  · have ha1 : ContDiff ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) ↦ -(a t p.1 / 2)) :=
      (((ha_slice_cd t ht).comp contDiff_fst).div_const 2).neg
    have hs1 : ContDiff ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) ↦ p.2 0 + p.2 1) :=
      (L0.contDiff.comp contDiff_snd).add (L1.contDiff.comp contDiff_snd)
    exact (ha1.mul hs1).contDiffOn.congr fun p _ ↦ eulerDiagSource_apply a t p.1 p.2 i
  · have h0 : (fun p : ℝ × ℝ × (Fin 2 → ℝ) ↦
        deriv (fun y ↦ eulerDiagSpeed γ p.1 y p.2.2 i) p.2.1) = 0 := by
      ext p; simp [eulerDiagSpeed_def]
    rw [h0]; exact continuousOn_const
  · have hinv_cont3 : ContinuousOn (fun p : ℝ × ℝ × (Fin 2 → ℝ) ↦
        (specificVolumeOfRiemann γ (p.2.2 0) (p.2.2 1))⁻¹) dom3 :=
      hu_cont3.inv₀ fun _ hp ↦ (specificVolumeOfRiemann_pos hp.2.2).ne'
    have hbase := ((continuousOn_const (c := (γ + 1) / 4)).mul hinv_cont3).smul
      (continuousOn_const (c := L1 - L0))
    fin_cases i
    · exact hbase.neg.congr fun p hp ↦ by
        dsimp only [Pi.neg_apply, Pi.smul_apply, Pi.mul_apply]
        rw [show ((⟨0, by decide⟩ : Fin 2) = 0) from rfl,
          hc_fd_eq (t := p.1) (x := p.2.1) hp.2.2 0]
        simp
    · exact hbase.congr fun p hp ↦ by
        dsimp only [Pi.smul_apply, Pi.mul_apply]
        rw [show ((⟨1, by decide⟩ : Fin 2) = 1) from rfl,
          hc_fd_eq (t := p.1) (x := p.2.1) hp.2.2 1]
        simp
  · exact ((hax_cont3.div_const 2).neg.mul hsum_cont3).congr fun p hp ↦ by
      dsimp only [Pi.mul_apply, Pi.neg_apply, Pi.div_apply]; rw [hg_dx_eq hp.1.1 i]
  · exact ((ha_cont3.div_const 2).neg.smul (continuousOn_const (c := L0 + L1))).congr
      fun p _ ↦ by
        change fderiv ℝ (fun z ↦ eulerDiagSource a p.1 p.2.1 z i) p.2.2 =
          -(a p.1 p.2.1 / 2) • (L0 + L1)
        exact hg_fd_eq p.1 p.2.1 p.2.2 i
  · have hbox := hK_box hw
    simp only [mem_ofPred_eq, ofRiemannMap_fst, ofRiemannMap_snd] at hbox
    have hu_pos : 0 < specificVolumeOfRiemann γ (w 0) (w 1) := specificVolumeOfRiemann_pos (hKU hw)
    have hc_le : lagrangianSoundSpeed γ (specificVolumeOfRiemann γ (w 0) (w 1)) ≤ Mlam := by
      rcases eq_or_lt_of_le hbox.1.1 with h_eq | h_lt
      · dsimp only [Mlam]; rw [← h_eq]
      · exact (strictAntiOn_lagrangianSoundSpeed hγ hδ₁ hu_pos h_lt).le
    have huinv_le : (specificVolumeOfRiemann γ (w 0) (w 1))⁻¹ ≤ δ₁⁻¹ := inv_anti₀ hδ₁ hbox.1.1
    have hw_norm : ‖w‖ ≤ R := (hR₀ w hw).trans (le_max_left R₀ 0)
    have hsum_abs : |w 0 + w 1| ≤ 2 * R := by
      have hw0 : |w 0| ≤ R := (Real.norm_eq_abs _ ▸ norm_le_pi_norm w 0).trans hw_norm
      have hw1 : |w 1| ≤ R := (Real.norm_eq_abs _ ▸ norm_le_pi_norm w 1).trans hw_norm
      exact (abs_add_le _ _).trans (by linarith)
    obtain ⟨ha_b, _, hax_b⟩ := hMa t ht.1 x
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · fin_cases i
      · simp only [Fin.zero_eta, eulerDiagSpeed_zero, abs_neg,
          abs_of_pos (lagrangianSoundSpeed_pos hu_pos), hc_le]
      · simp only [Fin.mk_one, eulerDiagSpeed_one,
          abs_of_pos (lagrangianSoundSpeed_pos hu_pos), hc_le]
    · fin_cases i
      · have h0 : (fun y ↦ eulerDiagSpeed γ t y w 0) = fun _ ↦
            -lagrangianSoundSpeed γ (specificVolumeOfRiemann γ (w 0) (w 1)) := by
          ext y; exact eulerDiagSpeed_zero γ t y w
        dsimp only; rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, h0, deriv_const, abs_zero]
      · have h0 : (fun y ↦ eulerDiagSpeed γ t y w 1) = fun _ ↦
            lagrangianSoundSpeed γ (specificVolumeOfRiemann γ (w 0) (w 1)) := by
          ext y; exact eulerDiagSpeed_one γ t y w
        dsimp only; rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, h0, deriv_const, abs_zero]
    · rw [hc_fd_eq (hKU hw) i]
      have hsub_le : ‖((γ + 1) / 4 * (specificVolumeOfRiemann γ (w 0) (w 1))⁻¹) •
          (L1 - L0)‖ ≤ Llam_w := by
        rw [norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (div_nonneg (by linarith) (by norm_num))
            (inv_nonneg.mpr hu_pos.le))]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left huinv_le (by linarith)) (norm_nonneg _)
      fin_cases i <;> simpa [norm_neg] using hsub_le
    · rw [eulerDiagSource_apply, abs_mul, abs_neg, abs_div, show |(2 : ℝ)| = 2 by norm_num]
      calc |a t x| / 2 * |w 0 + w 1|
        _ ≤ (Ma / 2) * (2 * R) := mul_le_mul (div_le_div_of_nonneg_right ha_b zero_le_two)
            hsum_abs (abs_nonneg _) (by positivity)
        _ = Mg := by dsimp only [Mg]; ring
    · rw [hg_dx_eq ht.1 i, abs_mul, abs_neg, abs_div, show |(2 : ℝ)| = 2 by norm_num]
      calc |deriv (fun y ↦ a t y) x| / 2 * |w 0 + w 1|
        _ ≤ (Ma / 2) * (2 * R) := mul_le_mul (div_le_div_of_nonneg_right hax_b zero_le_two)
            hsum_abs (abs_nonneg _) (by positivity)
        _ = Lg_x := by dsimp only [Lg_x]; ring
    · rw [hg_fd_eq t x w i, norm_smul, Real.norm_eq_abs, abs_neg, abs_div,
        show |(2 : ℝ)| = 2 by norm_num]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ha_b zero_le_two)
        (norm_nonneg _)

/-- Admissibility (`DiagonalHyperbolic.IsAdmissibleDiagInit`) of the Riemann-invariant initial
datum `fun x ↦ riemannMap γ (u₀ x, v₀ x)` for any $\gamma > 1$, $u_0, v_0 \in C^1_b(\mathbb{R})$
with uniform vacuum separation $\exists \delta_0 > 0, \forall x, \delta_0 \le u_0(x)$. -/
theorem isAdmissibleDiagInit_riemannMap {γ : ℝ} (hγ : 1 < γ) {u₀ v₀ : ℝ → ℝ}
    (hu₀ : IsBoundedC1Real u₀) (hv₀ : IsBoundedC1Real v₀)
    (hsep : ∃ δ₀ > 0, ∀ x : ℝ, δ₀ ≤ u₀ x) :
    DiagonalHyperbolic.IsAdmissibleDiagInit (riemannAdmissibleSet γ)
      (fun x ↦ riemannMap γ (u₀ x, v₀ x)) := by
  obtain ⟨δ₀, hδ₀, hlo⟩ := hsep
  have hpos : ∀ x : ℝ, 0 < u₀ x := fun x ↦ hδ₀.trans_le (hlo x)
  let M : ℝ := max δ₀ (max (linfRealNorm u₀) (linfRealNorm v₀))
  have hδ₀M : δ₀ ≤ M := le_max_left _ _
  obtain ⟨K₀, hK₀, _, hK₀U, hK₀_maps⟩ := exists_compact_riemannAdmissibleSet_mapsTo hγ hδ₀ hδ₀M
  have hc1 : ContDiff ℝ 1 (fun x : ℝ ↦ riemannMap γ (u₀ x, v₀ x)) :=
    ((contDiffOn_riemannMap γ).of_le (by simp)).comp_contDiff
      (hu₀.contDiff.prodMk hv₀.contDiff) fun x ↦ hpos x
  have hmemK₀ : ∀ x : ℝ, riemannMap γ (u₀ x, v₀ x) ∈ K₀ := fun x ↦ hK₀_maps ⟨⟨hlo x,
    (le_abs_self _).trans ((hu₀.abs_le_linfRealNorm x).trans
      ((le_max_left _ _).trans (le_max_right _ _)))⟩,
    (hv₀.abs_le_linfRealNorm x).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  let B₀ : ℝ := linfRealNorm (deriv v₀) + lagrangianSoundSpeed γ δ₀ * linfRealNorm (deriv u₀)
  have hB₀ : 0 ≤ B₀ := by
    have := linfRealNorm_nonneg (deriv v₀); have := linfRealNorm_nonneg (deriv u₀)
    have := (lagrangianSoundSpeed_pos (γ := γ) hδ₀).le; positivity
  refine DiagonalHyperbolic.isAdmissibleDiagInit_iff.mpr
    ⟨hc1, ⟨K₀, hK₀, hK₀U, hmemK₀⟩, B₀, hB₀, fun x i ↦ ?_⟩
  have hdu := hu₀.differentiable x |>.hasDerivAt
  have hdv := hv₀.differentiable x |>.hasDerivAt
  have hdη := (hasDerivAt_lagrangianEnthalpyAux hγ (hpos x)).comp x hdu
  have hc_le : lagrangianSoundSpeed γ (u₀ x) ≤ lagrangianSoundSpeed γ δ₀ := by
    rcases eq_or_lt_of_le (hlo x) with h_eq | h_lt
    · rw [h_eq]
    · exact (strictAntiOn_lagrangianSoundSpeed hγ hδ₀ (hpos x) h_lt).le
  have hcmul : |lagrangianSoundSpeed γ (u₀ x) * deriv u₀ x| ≤
      lagrangianSoundSpeed γ δ₀ * linfRealNorm (deriv u₀) := by
    rw [abs_mul, abs_of_pos (lagrangianSoundSpeed_pos (hpos x))]
    exact mul_le_mul hc_le (hu₀.abs_deriv_le_linfRealNorm x) (abs_nonneg _)
      (lagrangianSoundSpeed_pos hδ₀).le
  have hvb := hv₀.abs_deriv_le_linfRealNorm x
  fin_cases i
  · simp only [Fin.zero_eta]
    have hdr : HasDerivAt (fun y ↦ riemannMap γ (u₀ y, v₀ y) 0)
        (deriv v₀ x + lagrangianSoundSpeed γ (u₀ x) * deriv u₀ x) x := by
      refine (((hdv.sub hdη).add_const (2 / (γ - 1))).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by
          rw [riemannMap_zero_apply, riemannR_def]; rfl)).congr_deriv (by ring)
    rw [hdr.deriv]; exact (abs_add_le _ _).trans (add_le_add hvb hcmul)
  · simp only [Fin.mk_one]
    have hds : HasDerivAt (fun y ↦ riemannMap γ (u₀ y, v₀ y) 1)
        (deriv v₀ x - lagrangianSoundSpeed γ (u₀ x) * deriv u₀ x) x := by
      refine (((hdv.add hdη).sub_const (2 / (γ - 1))).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by
          rw [riemannMap_one_apply, riemannS_def]; rfl)).congr_deriv (by ring)
    rw [hds.deriv]; exact (abs_sub _ _).trans (add_le_add hvb hcmul)

end EulerDiagonalBounds

/-! ### 2. Canonical Maximal Solution, Local Existence, and Uniqueness -/

section MaximalEulerSolution

/-- Canonical maximal forward lifespan $T^* \in [0, \infty]$ of the damped compressible Euler
Cauchy problem with initial data $(u_0, v_0)$ via diagonal Riemann-invariant continuation. -/
def eulerMaxLifespan (γ : ℝ) (a : ℝ → ℝ → ℝ) (u₀ v₀ : ℝ → ℝ) : ℝ≥0∞ :=
  DiagonalHyperbolic.diagMaxLifespan (riemannAdmissibleSet γ) (eulerDiagSpeed γ)
    (eulerDiagSource a) (fun x ↦ riemannMap γ (u₀ x, v₀ x)) 0

/-- Canonical maximal forward specific volume $u(t, x)$ defined on `[0, T*) × ℝ` via
`ofRiemannMap γ`. -/
def eulerMaxSolU (γ : ℝ) (a : ℝ → ℝ → ℝ) (u₀ v₀ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  (ofRiemannMap γ (DiagonalHyperbolic.diagMaxSol (riemannAdmissibleSet γ) (eulerDiagSpeed γ)
    (eulerDiagSource a) (fun x ↦ riemannMap γ (u₀ x, v₀ x)) 0 t x)).1

/-- Canonical maximal forward fluid velocity $v(t, x)$ defined on `[0, T*) × ℝ` via
`ofRiemannMap γ`. -/
def eulerMaxSolV (γ : ℝ) (a : ℝ → ℝ → ℝ) (u₀ v₀ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  (ofRiemannMap γ (DiagonalHyperbolic.diagMaxSol (riemannAdmissibleSet γ) (eulerDiagSpeed γ)
    (eulerDiagSource a) (fun x ↦ riemannMap γ (u₀ x, v₀ x)) 0 t x)).2

/-- Defining equation for `eulerMaxLifespan`. -/
theorem eulerMaxLifespan_def (γ : ℝ) (a : ℝ → ℝ → ℝ) (u₀ v₀ : ℝ → ℝ) :
    eulerMaxLifespan γ a u₀ v₀ = DiagonalHyperbolic.diagMaxLifespan (riemannAdmissibleSet γ)
      (eulerDiagSpeed γ) (eulerDiagSource a) (fun x ↦ riemannMap γ (u₀ x, v₀ x)) 0 := by rfl

/-- Defining equation for `eulerMaxSolU`. -/
theorem eulerMaxSolU_def (γ : ℝ) (a : ℝ → ℝ → ℝ) (u₀ v₀ : ℝ → ℝ) (t x : ℝ) :
    eulerMaxSolU γ a u₀ v₀ t x = (ofRiemannMap γ (DiagonalHyperbolic.diagMaxSol
      (riemannAdmissibleSet γ) (eulerDiagSpeed γ) (eulerDiagSource a)
      (fun x ↦ riemannMap γ (u₀ x, v₀ x)) 0 t x)).1 := by rfl

/-- Defining equation for `eulerMaxSolV`. -/
theorem eulerMaxSolV_def (γ : ℝ) (a : ℝ → ℝ → ℝ) (u₀ v₀ : ℝ → ℝ) (t x : ℝ) :
    eulerMaxSolV γ a u₀ v₀ t x = (ofRiemannMap γ (DiagonalHyperbolic.diagMaxSol
      (riemannAdmissibleSet γ) (eulerDiagSpeed γ) (eulerDiagSource a)
      (fun x ↦ riemannMap γ (u₀ x, v₀ x)) 0 t x)).2 := by rfl

/-- Initial value identity `eulerMaxSolU γ a u₀ v₀ 0 x = u₀ x` when $\gamma > 1$ and
$u_0(x) > 0$. -/
@[simp, grind =] theorem eulerMaxSolU_init {γ : ℝ} (hγ : 1 < γ) (a : ℝ → ℝ → ℝ) {u₀ v₀ : ℝ → ℝ}
    {x : ℝ} (hu₀ : 0 < u₀ x) : eulerMaxSolU γ a u₀ v₀ 0 x = u₀ x := by
  rw [eulerMaxSolU_def, DiagonalHyperbolic.diagMaxSol_init,
    ofRiemannMap_riemannMap hγ (p := (u₀ x, v₀ x)) hu₀]

/-- Initial value identity `eulerMaxSolV γ a u₀ v₀ 0 x = v₀ x` when $\gamma > 1$ and
$u_0(x) > 0$. -/
@[simp, grind =] theorem eulerMaxSolV_init {γ : ℝ} (hγ : 1 < γ) (a : ℝ → ℝ → ℝ) {u₀ v₀ : ℝ → ℝ}
    {x : ℝ} (hu₀ : 0 < u₀ x) : eulerMaxSolV γ a u₀ v₀ 0 x = v₀ x := by
  rw [eulerMaxSolV_def, DiagonalHyperbolic.diagMaxSol_init,
    ofRiemannMap_riemannMap hγ (p := (u₀ x, v₀ x)) hu₀]

/-- Strict positivity $T^* > 0$ of the maximal lifespan for $C^1_b$ data satisfying `\eqref{nosin}`
and `IsBoundedC1HalfSpace a`. -/
theorem eulerMaxLifespan_pos {γ : ℝ} (hγ : 1 < γ) {a : ℝ → ℝ → ℝ} (ha : IsBoundedC1HalfSpace a)
    {u₀ v₀ : ℝ → ℝ} (hu₀ : IsBoundedC1Real u₀) (hv₀ : IsBoundedC1Real v₀)
    (hsep : ∃ δ₀ > 0, ∀ x : ℝ, δ₀ ≤ u₀ x) : 0 < eulerMaxLifespan γ a u₀ v₀ :=
  DiagonalHyperbolic.diagMaxLifespan_pos (isOpen_riemannAdmissibleSet γ)
    (hasLocallyUniformDiagC1Bounds_euler hγ ha) (isAdmissibleDiagInit_riemannMap hγ hu₀ hv₀ hsep)

/-- On every closed horizon $[0, T]$ strictly before `eulerMaxLifespan`, the canonical maximal pair
`(eulerMaxSolU, eulerMaxSolV)` is a vacuum-separated classical Euler solution whose `riemannField`
coincides with `diagMaxSol`. -/
theorem isSeparatedVacuumEulerSolOn_eulerMaxSol {γ : ℝ} (hγ : 1 < γ) {a : ℝ → ℝ → ℝ}
    (ha : IsBoundedC1HalfSpace a) {u₀ v₀ : ℝ → ℝ} (hu₀ : ∀ x : ℝ, 0 < u₀ x) {T : ℝ} (hT : 0 ≤ T)
    (hlt : ENNReal.ofReal T < eulerMaxLifespan γ a u₀ v₀) :
    IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T (eulerMaxSolU γ a u₀ v₀) (eulerMaxSolV γ a u₀ v₀) ∧
      ∀ t ∈ Icc 0 T, ∀ x : ℝ,
        riemannField γ (eulerMaxSolU γ a u₀ v₀) (eulerMaxSolV γ a u₀ v₀) t x =
          DiagonalHyperbolic.diagMaxSol (riemannAdmissibleSet γ) (eulerDiagSpeed γ)
            (eulerDiagSource a) (fun x ↦ riemannMap γ (u₀ x, v₀ x)) 0 t x :=
  isSeparatedVacuumEulerSolOn_of_isCompactlyEnclosedDiagSolOn hγ hu₀
    (DiagonalHyperbolic.isCompactlyEnclosedDiagSolOn_diagMaxSol (isOpen_riemannAdmissibleSet γ)
      (hasLocallyUniformDiagC1Bounds_euler hγ ha) hT (by simpa [eulerMaxLifespan_def] using hlt))

/-- **Local existence** (`main.tex` lines 115–116, `\eqref{nosin}`): for $\gamma > 1$,
$a \in C^1_b([0, \infty) \times \mathbb{R})$, and $u_0, v_0 \in C^1_b(\mathbb{R})$ with
$u_0 \ge \delta_0 > 0$, there exists $T > 0$ and a vacuum-separated classical $C^1_b$ solution
$(u, v)$ on $[0, T] \times \mathbb{R}$. -/
theorem exists_isSeparatedVacuumEulerSolOn_local {γ : ℝ} (hγ : 1 < γ) {a : ℝ → ℝ → ℝ}
    (ha : IsBoundedC1HalfSpace a) {u₀ v₀ : ℝ → ℝ} (hu₀ : IsBoundedC1Real u₀)
    (hv₀ : IsBoundedC1Real v₀) (hsep : ∃ δ₀ > 0, ∀ x : ℝ, δ₀ ≤ u₀ x) :
    ∃ T > 0, ∃ u v : ℝ → ℝ → ℝ, IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v := by
  have hpos := eulerMaxLifespan_pos hγ ha hu₀ hv₀ hsep
  obtain ⟨T, hT0, hT_lt⟩ : ∃ T : ℝ, 0 < T ∧ ENNReal.ofReal T < eulerMaxLifespan γ a u₀ v₀ := by
    by_cases htop : eulerMaxLifespan γ a u₀ v₀ = ⊤
    · exact ⟨1, one_pos, htop ▸ ENNReal.ofReal_lt_top⟩
    · refine ⟨(eulerMaxLifespan γ a u₀ v₀).toReal / 2,
        half_pos (ENNReal.toReal_pos hpos.ne' htop), ?_⟩
      conv_rhs => rw [← ENNReal.ofReal_toReal htop]
      exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hpos.ne' htop)).mpr
        (by linarith [ENNReal.toReal_pos hpos.ne' htop])
  obtain ⟨δ₀, hδ₀, hlo⟩ := hsep
  exact ⟨T, hT0, eulerMaxSolU γ a u₀ v₀, eulerMaxSolV γ a u₀ v₀,
    (isSeparatedVacuumEulerSolOn_eulerMaxSol hγ ha (fun x ↦ hδ₀.trans_le (hlo x)) hT0.le
      hT_lt).1⟩

/-- Every vacuum-separated classical Euler solution on $[0, T]$ satisfies
`ENNReal.ofReal T < eulerMaxLifespan` and coincides on $[0, T] \times \mathbb{R}$ with
`(eulerMaxSolU, eulerMaxSolV)`. -/
theorem eq_eulerMaxSol_of_isSeparatedVacuumEulerSolOn {γ : ℝ} (hγ : 1 < γ) {a : ℝ → ℝ → ℝ}
    (ha : IsBoundedC1HalfSpace a) {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) :
    ENNReal.ofReal T < eulerMaxLifespan γ a u₀ v₀ ∧
      ∀ t ∈ Icc 0 T, ∀ x : ℝ,
        u t x = eulerMaxSolU γ a u₀ v₀ t x ∧ v t x = eulerMaxSolV γ a u₀ v₀ t x := by
  have hw := isCompactlyEnclosedDiagSolOn_riemannField hγ hsol
  have hU := isOpen_riemannAdmissibleSet γ
  have hloc := hasLocallyUniformDiagC1Bounds_euler (γ := γ) hγ ha
  have hlt := DiagonalHyperbolic.ofReal_sub_lt_diagMaxLifespan_of_sol hU hloc hw
  rw [sub_zero] at hlt
  refine ⟨hlt, fun t ht x ↦ ?_⟩
  have heq := DiagonalHyperbolic.eq_diagMaxSol_of_isCompactlyEnclosedDiagSolOn hU hloc hw t ht x
  have hu_pos := hsol.isClassicalEulerDampedSolOn.u_pos ht x
  have hp := ofRiemannMap_riemannMap hγ (p := (u t x, v t x)) hu_pos
  have heq' : ofRiemannMap γ (riemannField γ u v t x) =
      ofRiemannMap γ (DiagonalHyperbolic.diagMaxSol (riemannAdmissibleSet γ) (eulerDiagSpeed γ)
        (eulerDiagSource a) (fun x ↦ riemannMap γ (u₀ x, v₀ x)) 0 t x) := congrArg _ heq
  rw [riemannField_def, hp] at heq'
  exact ⟨congrArg Prod.fst heq', congrArg Prod.snd heq'⟩

/-- Any classical non-vacuum Euler solution (`IsClassicalEulerDampedSolOn`, even without a priori
uniform vacuum separation) on $[0, T]$ with `ENNReal.ofReal T < eulerMaxLifespan` coincides with
`(eulerMaxSolU, eulerMaxSolV)` on $[0, T] \times \mathbb{R}$. -/
theorem eq_eulerMaxSol_of_isClassicalEulerDampedSolOn {γ : ℝ} (hγ : 1 < γ) {a : ℝ → ℝ → ℝ}
    (ha : IsBoundedC1HalfSpace a) {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsClassicalEulerDampedSolOn γ a u₀ v₀ T u v)
    (hlt : ENNReal.ofReal T < eulerMaxLifespan γ a u₀ v₀) :
    ∀ t ∈ Icc 0 T, ∀ x : ℝ,
      u t x = eulerMaxSolU γ a u₀ v₀ t x ∧ v t x = eulerMaxSolV γ a u₀ v₀ t x := by
  have heq := DiagonalHyperbolic.eq_diagMaxSol_of_isClassicalDiagSolOn
    (isOpen_riemannAdmissibleSet γ) (hasLocallyUniformDiagC1Bounds_euler hγ ha)
    (isClassicalDiagSolOn_riemannField hγ hsol) (by simpa [eulerMaxLifespan_def] using hlt)
  intro t ht x
  have heq' := congrArg (ofRiemannMap γ) (heq t ht x)
  rw [riemannField_def, ofRiemannMap_riemannMap hγ (p := (u t x, v t x)) (hsol.u_pos ht x)] at heq'
  exact ⟨congrArg Prod.fst heq', congrArg Prod.snd heq'⟩

/-- **Slab uniqueness coherence**: a vacuum-separated classical solution `(u₁, v₁)` on `[0, T₁]`
coincides on `[0, min T₁ T₂] × ℝ` with any classical non-vacuum solution `(u₂, v₂)` on `[0, T₂]`
sharing initial data `(u₀, v₀)`. -/
theorem eq_on_min_of_isSeparated_and_classical {γ : ℝ} (hγ : 1 < γ) {a : ℝ → ℝ → ℝ}
    (ha : IsBoundedC1HalfSpace a) {u₀ v₀ : ℝ → ℝ} {T₁ T₂ : ℝ} {u₁ v₁ u₂ v₂ : ℝ → ℝ → ℝ}
    (hsol₁ : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T₁ u₁ v₁)
    (hsol₂ : IsClassicalEulerDampedSolOn γ a u₀ v₀ T₂ u₂ v₂) :
    ∀ t ∈ Icc 0 (min T₁ T₂), ∀ x : ℝ, u₁ t x = u₂ t x ∧ v₁ t x = v₂ t x := fun t ht x ↦ by
  have heq := DiagonalHyperbolic.eq_of_isCompactlyEnclosedDiagSolOn_and_isClassicalDiagSolOn
    (isOpen_riemannAdmissibleSet γ) (hasLocallyUniformDiagC1Bounds_euler hγ ha)
    (isCompactlyEnclosedDiagSolOn_riemannField hγ hsol₁)
    (isClassicalDiagSolOn_riemannField hγ hsol₂) t ht x
  have h1 := ofRiemannMap_riemannMap hγ (p := (u₁ t x, v₁ t x))
    (hsol₁.isClassicalEulerDampedSolOn.u_pos ⟨ht.1, ht.2.trans (min_le_left _ _)⟩ x)
  have h2 := ofRiemannMap_riemannMap hγ (p := (u₂ t x, v₂ t x))
    (hsol₂.u_pos ⟨ht.1, ht.2.trans (min_le_right _ _)⟩ x)
  have heq' := congrArg (ofRiemannMap γ) heq
  rw [riemannField_def, riemannField_def, h1, h2] at heq'
  exact ⟨congrArg Prod.fst heq', congrArg Prod.snd heq'⟩

/-- **Uniqueness on `Icc 0 (min T₁ T₂)`** for any two classical solutions sharing `(u₀, v₀)`
strictly before `eulerMaxLifespan`. -/
theorem eq_on_min_of_isClassicalEulerDampedSolOn {γ : ℝ} (hγ : 1 < γ) {a : ℝ → ℝ → ℝ}
    (ha : IsBoundedC1HalfSpace a) {u₀ v₀ : ℝ → ℝ} {T₁ T₂ : ℝ} {u₁ v₁ u₂ v₂ : ℝ → ℝ → ℝ}
    (hsol₁ : IsClassicalEulerDampedSolOn γ a u₀ v₀ T₁ u₁ v₁)
    (hsol₂ : IsClassicalEulerDampedSolOn γ a u₀ v₀ T₂ u₂ v₂)
    (hlt₁ : ENNReal.ofReal T₁ < eulerMaxLifespan γ a u₀ v₀)
    (hlt₂ : ENNReal.ofReal T₂ < eulerMaxLifespan γ a u₀ v₀) :
    ∀ t ∈ Icc 0 (min T₁ T₂), ∀ x : ℝ, u₁ t x = u₂ t x ∧ v₁ t x = v₂ t x := by
  intro t ht x
  have h1 := eq_eulerMaxSol_of_isClassicalEulerDampedSolOn hγ ha hsol₁ hlt₁
    t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩ x
  have h2 := eq_eulerMaxSol_of_isClassicalEulerDampedSolOn hγ ha hsol₂ hlt₂
    t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩ x
  exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩

end MaximalEulerSolution

/-! ### 3. Derivative Coherence, Blow-Up Alternative, and Exact `\eqref{t*}` Characterization -/

section LifespanCharacterization

private lemma derivWithin_Ici_eq_Icc_of_lt {F : ℝ → ℝ} {t T : ℝ} (htT : t < T) :
    derivWithin F (Ici 0) t = derivWithin F (Icc 0 T) t := by
  rw [← derivWithin_inter (Iio_mem_nhds htT),
    ← derivWithin_inter (s := Icc 0 T) (Iio_mem_nhds htT),
    show Ici (0 : ℝ) ∩ Iio T = Icc 0 T ∩ Iio T from by
      ext x; simp only [mem_inter_iff, mem_Ici, mem_Iio, mem_Icc]
      exact ⟨fun ⟨hx0, hxT⟩ ↦ ⟨⟨hx0, hxT.le⟩, hxT⟩, fun ⟨⟨hx0, _⟩, hxT⟩ ↦ ⟨hx0, hxT⟩⟩]

/-- Agreement of the half-line time derivatives of `(eulerMaxSolU, eulerMaxSolV)` with the slab
time derivatives on `[0, T]` at any time `t < T`. -/
theorem eulerMaxSol_derivWithin_Ici_eq_Icc_of_lt (γ : ℝ) (a : ℝ → ℝ → ℝ) (u₀ v₀ : ℝ → ℝ)
    {t T : ℝ} (htT : t < T) (x : ℝ) :
    derivWithin (fun τ ↦ eulerMaxSolU γ a u₀ v₀ τ x) (Ici 0) t =
        derivWithin (fun τ ↦ eulerMaxSolU γ a u₀ v₀ τ x) (Icc 0 T) t ∧
      derivWithin (fun τ ↦ eulerMaxSolV γ a u₀ v₀ τ x) (Ici 0) t =
        derivWithin (fun τ ↦ eulerMaxSolV γ a u₀ v₀ τ x) (Icc 0 T) t :=
  ⟨derivWithin_Ici_eq_Icc_of_lt htT, derivWithin_Ici_eq_Icc_of_lt htT⟩

/-- Equivalence `T < (eulerMaxLifespan γ a u₀ v₀).toReal ↔ ENNReal.ofReal T < eulerMaxLifespan`
when `0 < eulerMaxLifespan < ⊤`. -/
theorem lt_toReal_eulerMaxLifespan_iff {γ : ℝ} {a : ℝ → ℝ → ℝ} {u₀ v₀ : ℝ → ℝ}
    (hpos : 0 < eulerMaxLifespan γ a u₀ v₀) (hfin : eulerMaxLifespan γ a u₀ v₀ < ⊤) (T : ℝ) :
    T < (eulerMaxLifespan γ a u₀ v₀).toReal ↔
      ENNReal.ofReal T < eulerMaxLifespan γ a u₀ v₀ := by
  conv_rhs => rw [← ENNReal.ofReal_toReal hfin.ne]
  exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hpos.ne' hfin.ne)).symm

/-- If no vacuum-separated classical Euler solution exists on `[0, T]` (`0 ≤ T`), then
`eulerMaxLifespan γ a u₀ v₀ ≤ ENNReal.ofReal T`. -/
theorem eulerMaxLifespan_le_of_not_isSeparated {γ : ℝ} (hγ : 1 < γ) {a : ℝ → ℝ → ℝ}
    (ha : IsBoundedC1HalfSpace a) {u₀ v₀ : ℝ → ℝ} (hu₀ : ∀ x : ℝ, 0 < u₀ x) {T : ℝ} (hT : 0 ≤ T)
    (hno : ¬ ∃ u v : ℝ → ℝ → ℝ, IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) :
    eulerMaxLifespan γ a u₀ v₀ ≤ ENNReal.ofReal T := by
  by_contra hlt
  have hsol := (isSeparatedVacuumEulerSolOn_eulerMaxSol hγ ha hu₀ hT (not_le.mp hlt)).1
  exact hno ⟨eulerMaxSolU γ a u₀ v₀, eulerMaxSolV γ a u₀ v₀, hsol⟩

/-- Finiteness `eulerMaxLifespan < ⊤` and `.toReal ≤ T` when no vacuum-separated classical
solution exists on `[0, T]` (`0 ≤ T`). -/
theorem eulerMaxLifespan_lt_top_and_toReal_le_of_not_isSeparated {γ : ℝ} (hγ : 1 < γ)
    {a : ℝ → ℝ → ℝ} (ha : IsBoundedC1HalfSpace a) {u₀ v₀ : ℝ → ℝ} (hu₀ : ∀ x : ℝ, 0 < u₀ x)
    {T : ℝ} (hT : 0 ≤ T)
    (hno : ¬ ∃ u v : ℝ → ℝ → ℝ, IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) :
    eulerMaxLifespan γ a u₀ v₀ < ⊤ ∧ (eulerMaxLifespan γ a u₀ v₀).toReal ≤ T := by
  have hle := eulerMaxLifespan_le_of_not_isSeparated hγ ha hu₀ hT hno
  exact ⟨hle.trans_lt ENNReal.ofReal_lt_top, ENNReal.toReal_le_of_le_ofReal hT hle⟩

/-- Guarded extended-nonnegative $L^\infty(S)$ norm `⨆ x ∈ S, ENNReal.ofReal |f x|` in `ℝ≥0∞`
(evaluating to `⊤` whenever `f` is unbounded on `S`). -/
def linfENNNormOn (S : Set ℝ) (f : ℝ → ℝ) : ℝ≥0∞ := ⨆ x ∈ S, ENNReal.ofReal |f x|

/-- Guarded extended-nonnegative pair $L^\infty(S)$ norm
`⨆ x ∈ S, ENNReal.ofReal (max |f x| |g x|)` in `ℝ≥0∞` matching `‖(f, g)‖_{L^\infty(S)}`. -/
def pairLinfENNNormOn (S : Set ℝ) (f g : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ x ∈ S, ENNReal.ofReal (max |f x| |g x|)

/-- Combined $C^1$ derivative $L^\infty(S)$ norm
$\|(u_t, v_t)(t)\|_{L^\infty(S)} + \|(u_x, v_x)(t)\|_{L^\infty(S)}$ in `ℝ≥0∞`. -/
def eulerDerivNormAt (S : Set ℝ) (u v : ℝ → ℝ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  pairLinfENNNormOn S (fun x ↦ derivWithin (fun τ ↦ u τ x) (Ici 0) t)
      (fun x ↦ derivWithin (fun τ ↦ v τ x) (Ici 0) t) +
    pairLinfENNNormOn S (fun x ↦ deriv (fun y ↦ u t y) x) (fun x ↦ deriv (fun y ↦ v t y) x)

/-- Total lifespan norm
$\|(u_t, v_t)(t)\|_{L^\infty(\mathbb{R})} + \|(u_x, v_x)(t)\|_{L^\infty(\mathbb{R})} +
\|p'(u(t))\|_{L^\infty(\mathbb{R})}$ appearing in `\eqref{t*}`, valued in `ℝ≥0∞`. -/
def eulerTotalNormAt (γ : ℝ) (u v : ℝ → ℝ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  eulerDerivNormAt univ u v t + linfENNNormOn univ (fun x ↦ deriv (lagrangianPressure γ) (u t x))

/-- Defining equation for `linfENNNormOn`. -/
theorem linfENNNormOn_def (S : Set ℝ) (f : ℝ → ℝ) :
    linfENNNormOn S f = ⨆ x ∈ S, ENNReal.ofReal |f x| := by rfl

/-- Defining equation for `pairLinfENNNormOn`. -/
theorem pairLinfENNNormOn_def (S : Set ℝ) (f g : ℝ → ℝ) :
    pairLinfENNNormOn S f g = ⨆ x ∈ S, ENNReal.ofReal (max |f x| |g x|) := by rfl

/-- Exact product-norm formula `pairLinfENNNormOn S f g = ⨆ x ∈ S, ENNReal.ofReal ‖(f x, g x)‖`. -/
theorem pairLinfENNNormOn_eq_iSup_norm (S : Set ℝ) (f g : ℝ → ℝ) :
    pairLinfENNNormOn S f g = ⨆ x ∈ S, ENNReal.ofReal ‖(f x, g x)‖ := by
  simp only [pairLinfENNNormOn_def, Prod.norm_def, Real.norm_eq_abs]

/-- Defining equation for `eulerDerivNormAt`. -/
theorem eulerDerivNormAt_def (S : Set ℝ) (u v : ℝ → ℝ → ℝ) (t : ℝ) :
    eulerDerivNormAt S u v t =
      pairLinfENNNormOn S (fun x ↦ derivWithin (fun τ ↦ u τ x) (Ici 0) t)
          (fun x ↦ derivWithin (fun τ ↦ v τ x) (Ici 0) t) +
        pairLinfENNNormOn S (fun x ↦ deriv (fun y ↦ u t y) x) (fun x ↦ deriv (fun y ↦ v t y) x) :=
  by rfl

/-- Defining equation for `eulerTotalNormAt`. -/
theorem eulerTotalNormAt_def (γ : ℝ) (u v : ℝ → ℝ → ℝ) (t : ℝ) :
    eulerTotalNormAt γ u v t =
      eulerDerivNormAt univ u v t +
        linfENNNormOn univ (fun x ↦ deriv (lagrangianPressure γ) (u t x)) := by rfl

@[simp, grind =] theorem linfENNNormOn_le_iff {S : Set ℝ} {f : ℝ → ℝ} {C : ℝ≥0∞} :
    linfENNNormOn S f ≤ C ↔ ∀ x ∈ S, ENNReal.ofReal |f x| ≤ C := by
  simp only [linfENNNormOn_def, iSup_le_iff]

@[simp, grind =] theorem pairLinfENNNormOn_le_iff {S : Set ℝ} {f g : ℝ → ℝ} {C : ℝ≥0∞} :
    pairLinfENNNormOn S f g ≤ C ↔ ∀ x ∈ S, ENNReal.ofReal (max |f x| |g x|) ≤ C := by
  simp only [pairLinfENNNormOn_def, iSup_le_iff]

/-- Pointwise lower bound `ENNReal.ofReal |f x| ≤ linfENNNormOn S f` for `x ∈ S`. -/
theorem le_linfENNNormOn {S : Set ℝ} (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ S) :
    ENNReal.ofReal |f x| ≤ linfENNNormOn S f :=
  le_iSup₂ (f := fun y _ ↦ ENNReal.ofReal |f y|) x hx

/-- Pointwise lower bound `ENNReal.ofReal (max |f x| |g x|) ≤ pairLinfENNNormOn S f g` for
`x ∈ S`. -/
theorem le_pairLinfENNNormOn {S : Set ℝ} (f g : ℝ → ℝ) {x : ℝ} (hx : x ∈ S) :
    ENNReal.ofReal (max |f x| |g x|) ≤ pairLinfENNNormOn S f g :=
  le_iSup₂ (f := fun y _ ↦ ENNReal.ofReal (max |f y| |g y|)) x hx

/-- Monotonicity of `pairLinfENNNormOn` under set inclusion `S₁ ⊆ S₂`. -/
theorem pairLinfENNNormOn_mono {S₁ S₂ : Set ℝ} (hS : S₁ ⊆ S₂) (f g : ℝ → ℝ) :
    pairLinfENNNormOn S₁ f g ≤ pairLinfENNNormOn S₂ f g :=
  pairLinfENNNormOn_le_iff.mpr fun _ hx ↦ le_pairLinfENNNormOn f g (hS hx)

/-- Monotonicity of `eulerDerivNormAt` under spatial domain inclusion `S₁ ⊆ S₂`. -/
theorem eulerDerivNormAt_mono {S₁ S₂ : Set ℝ} (hS : S₁ ⊆ S₂) (u v : ℝ → ℝ → ℝ) (t : ℝ) :
    eulerDerivNormAt S₁ u v t ≤ eulerDerivNormAt S₂ u v t :=
  add_le_add (pairLinfENNNormOn_mono hS _ _) (pairLinfENNNormOn_mono hS _ _)

/-- Finite upper bound on `eulerDerivNormAt S u v t` from pointwise derivative bounds on `S`. -/
theorem eulerDerivNormAt_le_of_bounds {S : Set ℝ} {u v : ℝ → ℝ → ℝ} {t M : ℝ}
    (hbd : ∀ x ∈ S,
      |derivWithin (fun τ ↦ u τ x) (Ici 0) t| ≤ M ∧
        |derivWithin (fun τ ↦ v τ x) (Ici 0) t| ≤ M ∧
        |deriv (fun y ↦ u t y) x| ≤ M ∧
        |deriv (fun y ↦ v t y) x| ≤ M) :
    eulerDerivNormAt S u v t ≤ ENNReal.ofReal M + ENNReal.ofReal M := by
  rw [eulerDerivNormAt_def]
  exact add_le_add
    (pairLinfENNNormOn_le_iff.mpr fun x hx ↦
      ENNReal.ofReal_le_ofReal (max_le (hbd x hx).1 (hbd x hx).2.1))
    (pairLinfENNNormOn_le_iff.mpr fun x hx ↦
      ENNReal.ofReal_le_ofReal (max_le (hbd x hx).2.2.1 (hbd x hx).2.2.2))

/-- Uniform finiteness of `eulerTotalNormAt` for `(eulerMaxSolU, eulerMaxSolV)` on any closed slab
`[0, S]` with `ENNReal.ofReal S < eulerMaxLifespan`. -/
theorem eulerTotalNormAt_bdd_on_slab {γ : ℝ} (hγ : 1 < γ) {a : ℝ → ℝ → ℝ}
    (ha : IsBoundedC1HalfSpace a) {u₀ v₀ : ℝ → ℝ} (hu₀ : ∀ x : ℝ, 0 < u₀ x) {S : ℝ} (hS : 0 ≤ S)
    (hlt : ENNReal.ofReal S < eulerMaxLifespan γ a u₀ v₀) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ t ∈ Icc 0 S,
      eulerTotalNormAt γ (eulerMaxSolU γ a u₀ v₀) (eulerMaxSolV γ a u₀ v₀) t ≤ B := by
  obtain ⟨S', hSS', hS'_lt⟩ :
      ∃ S' : ℝ, S < S' ∧ ENNReal.ofReal S' < eulerMaxLifespan γ a u₀ v₀ := by
    by_cases htop : eulerMaxLifespan γ a u₀ v₀ = ⊤
    · exact ⟨S + 1, by linarith, htop ▸ ENNReal.ofReal_lt_top⟩
    · have hpos : 0 < eulerMaxLifespan γ a u₀ v₀ :=
        (zero_le : 0 ≤ ENNReal.ofReal S).trans_lt hlt
      have hS_lt := (lt_toReal_eulerMaxLifespan_iff hpos (lt_top_iff_ne_top.mpr htop) S).mpr hlt
      refine ⟨(S + (eulerMaxLifespan γ a u₀ v₀).toReal) / 2, by linarith, ?_⟩
      exact (lt_toReal_eulerMaxLifespan_iff hpos (lt_top_iff_ne_top.mpr htop) _).mp (by linarith)
  have hsol := (isSeparatedVacuumEulerSolOn_eulerMaxSol hγ ha hu₀ (hS.trans hSS'.le) hS'_lt).1
  obtain ⟨M, _, hM⟩ := hsol.isClassicalEulerDampedSolOn.exists_bound
  obtain ⟨δ₁, hδ₁, hlo⟩ := hsol.exists_lower_bound
  let P : ℝ := δ₁ ^ (-(γ + 1))
  let B : ℝ≥0∞ := ENNReal.ofReal M + ENNReal.ofReal M + ENNReal.ofReal P
  refine ⟨B, ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
    ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩, ENNReal.ofReal_lt_top⟩, fun t ht ↦ ?_⟩
  have htS' : t ∈ Icc 0 S' := ⟨ht.1, ht.2.trans hSS'.le⟩
  have ht_lt : t < S' := ht.2.trans_lt hSS'
  have hderiv := eulerDerivNormAt_le_of_bounds (S := univ) (u := eulerMaxSolU γ a u₀ v₀)
    (v := eulerMaxSolV γ a u₀ v₀) (t := t) fun x _ ↦ by
      obtain ⟨_, _, hut, hux, hvt, hvx⟩ := hM t htS' x
      rw [derivWithin_Ici_eq_Icc_of_lt ht_lt, derivWithin_Ici_eq_Icc_of_lt ht_lt]
      exact ⟨hut, hvt, hux, hvx⟩
  have hpres : linfENNNormOn univ (fun x ↦ deriv (lagrangianPressure γ)
      (eulerMaxSolU γ a u₀ v₀ t x)) ≤ ENNReal.ofReal P := by
    refine linfENNNormOn_le_iff.mpr fun x _ ↦ ENNReal.ofReal_le_ofReal ?_
    have hu_pos : 0 < eulerMaxSolU γ a u₀ v₀ t x := hδ₁.trans_le (hlo t htS' x)
    rw [deriv_lagrangianPressure (by positivity) hu_pos, abs_neg,
      abs_of_pos (Real.rpow_pos_of_pos hu_pos _)]
    exact Real.rpow_le_rpow_of_nonpos hδ₁ (hlo t htS' x) (by linarith)
  exact add_le_add hderiv hpres

private lemma not_exists_bound_eulerTotalNormAt_of_lt_top {γ : ℝ} (hγ : 1 < γ) {a : ℝ → ℝ → ℝ}
    (ha : IsBoundedC1HalfSpace a) {u₀ v₀ : ℝ → ℝ} (hu₀ : IsBoundedC1Real u₀)
    (hv₀ : IsBoundedC1Real v₀) (hsep : ∃ δ₀ > 0, ∀ x : ℝ, δ₀ ≤ u₀ x)
    (hfin : eulerMaxLifespan γ a u₀ v₀ < ⊤) :
    ¬ ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ t ∈ Ico 0 (eulerMaxLifespan γ a u₀ v₀).toReal,
      eulerTotalNormAt γ (eulerMaxSolU γ a u₀ v₀) (eulerMaxSolV γ a u₀ v₀) t ≤ B := by
  rintro ⟨B, hB_top, hB⟩
  have ⟨δ₀, hδ₀, hlo⟩ := hsep
  have hu₀_pos : ∀ x : ℝ, 0 < u₀ x := fun x ↦ hδ₀.trans_le (hlo x)
  have hpos := eulerMaxLifespan_pos hγ ha hu₀ hv₀ hsep
  set Tstar : ℝ := (eulerMaxLifespan γ a u₀ v₀).toReal
  have hTstar_pos : 0 < Tstar := ENNReal.toReal_pos hpos.ne' hfin.ne
  let u := eulerMaxSolU γ a u₀ v₀
  let v := eulerMaxSolV γ a u₀ v₀
  set b : ℝ := B.toReal
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  have hB_eq : B = ENNReal.ofReal b := (ENNReal.ofReal_toReal hB_top.ne).symm
  have hpt : ∀ t ∈ Ico 0 Tstar, ∀ x : ℝ,
      |derivWithin (fun τ ↦ u τ x) (Ici 0) t| ≤ b ∧
        |derivWithin (fun τ ↦ v τ x) (Ici 0) t| ≤ b ∧
        |deriv (fun y ↦ u t y) x| ≤ b ∧
        |deriv (fun y ↦ v t y) x| ≤ b ∧
        |deriv (lagrangianPressure γ) (u t x)| ≤ b := by
    intro t ht x
    have hle := (hB t ht).trans_eq hB_eq
    have h1 : pairLinfENNNormOn univ (fun y ↦ derivWithin (fun τ ↦ u τ y) (Ici 0) t)
        (fun y ↦ derivWithin (fun τ ↦ v τ y) (Ici 0) t) ≤ ENNReal.ofReal b :=
      (le_self_add.trans le_self_add).trans hle
    have h2 : pairLinfENNNormOn univ (fun y ↦ deriv (fun z ↦ u t z) y)
        (fun y ↦ deriv (fun z ↦ v t z) y) ≤ ENNReal.ofReal b :=
      (le_add_self.trans le_self_add).trans hle
    have h3 : linfENNNormOn univ (fun y ↦ deriv (lagrangianPressure γ) (u t y)) ≤
        ENNReal.ofReal b := le_add_self.trans hle
    have h1' := (ENNReal.ofReal_le_ofReal_iff hb0).mp
      ((le_pairLinfENNNormOn _ _ (mem_univ x)).trans h1)
    have h2' := (ENNReal.ofReal_le_ofReal_iff hb0).mp
      ((le_pairLinfENNNormOn _ _ (mem_univ x)).trans h2)
    have h3' := (ENNReal.ofReal_le_ofReal_iff hb0).mp ((le_linfENNNormOn _ (mem_univ x)).trans h3)
    exact ⟨(le_max_left _ _).trans h1', (le_max_right _ _).trans h1',
      (le_max_left _ _).trans h2', (le_max_right _ _).trans h2', h3'⟩
  let δ₁ : ℝ := (max b 1) ^ (-1 / (γ + 1))
  have hb1_pos : 0 < max b 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hδ₁ : 0 < δ₁ := Real.rpow_pos_of_pos hb1_pos _
  let M : ℝ := max δ₁ (max (linfRealNorm u₀ + b * Tstar) (linfRealNorm v₀ + b * Tstar))
  obtain ⟨K, hK, _, hKU, hK_maps⟩ :=
    exists_compact_riemannAdmissibleSet_mapsTo hγ hδ₁ (le_max_left _ _)
  have hslab_t : ∀ t ∈ Ico 0 Tstar, ∃ S : ℝ, t < S ∧ 0 ≤ S ∧
      ENNReal.ofReal S < eulerMaxLifespan γ a u₀ v₀ ∧
      IsSeparatedVacuumEulerSolOn γ a u₀ v₀ S u v ∧
      ∀ τ ∈ Icc 0 S, ∀ y : ℝ, riemannField γ u v τ y =
        DiagonalHyperbolic.diagMaxSol (riemannAdmissibleSet γ) (eulerDiagSpeed γ)
          (eulerDiagSource a) (fun z ↦ riemannMap γ (u₀ z, v₀ z)) 0 τ y := by
    intro t ht
    refine ⟨(t + Tstar) / 2, by linarith [ht.2], by linarith [ht.1, hTstar_pos],
      (lt_toReal_eulerMaxLifespan_iff hpos hfin _).mp (by linarith [ht.2]), ?_⟩
    exact isSeparatedVacuumEulerSolOn_eulerMaxSol hγ ha hu₀_pos (by linarith [ht.1, hTstar_pos])
      ((lt_toReal_eulerMaxLifespan_iff hpos hfin _).mp (by linarith [ht.2]))
  have hcomp_mem : ∀ t ∈ Ico 0 Tstar, ∀ x : ℝ,
      DiagonalHyperbolic.diagMaxSol (riemannAdmissibleSet γ) (eulerDiagSpeed γ)
        (eulerDiagSource a) (fun z ↦ riemannMap γ (u₀ z, v₀ z)) 0 t x ∈ K := by
    intro t ht x
    obtain ⟨S, htS, _, _, hsolS, heqS⟩ := hslab_t t ht
    have htS_mem : t ∈ Icc 0 S := ⟨ht.1, htS.le⟩
    have hu_pos : 0 < u t x := hsolS.isClassicalEulerDampedSolOn.u_pos htS_mem x
    have hpu := (hpt t ht x).2.2.2.2
    rw [deriv_lagrangianPressure (by positivity) hu_pos, abs_neg,
      abs_of_pos (Real.rpow_pos_of_pos hu_pos _)] at hpu
    have hpow_le : (u t x) ^ (-(γ + 1)) ≤ max b 1 := hpu.trans (le_max_left _ _)
    have hγp : γ + 1 ≠ 0 := by linarith
    have hu_ge : δ₁ ≤ u t x := by
      have hexp : -1 / (γ + 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith)
      calc δ₁ = (max b 1) ^ (-1 / (γ + 1)) := rfl
        _ ≤ ((u t x) ^ (-(γ + 1))) ^ (-1 / (γ + 1)) :=
            Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hu_pos _) hpow_le hexp
        _ = u t x := by
            rw [← Real.rpow_mul hu_pos.le,
              show -(γ + 1) * (-1 / (γ + 1)) = 1 by field_simp [hγp], Real.rpow_one]
    have hdiff_uv : |u t x - u₀ x| ≤ b * Tstar ∧ |v t x - v₀ x| ≤ b * Tstar := by
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simp [u, v, eulerMaxSolU_init hγ a (hu₀_pos x), eulerMaxSolV_init hγ a (hu₀_pos x),
          mul_nonneg hb0 hTstar_pos.le]
      · have hS_pos : 0 < S := ht_pos.trans htS
        have hdu_mvt := (convex_Icc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun τ ↦ u τ x) (f' := fun τ ↦ derivWithin (fun σ ↦ u σ x) (Ici 0) τ)
          (fun τ hτ ↦ by
            have hτS : τ ∈ Icc 0 S := ⟨hτ.1, hτ.2.trans htS.le⟩
            have hd := (hsolS.isClassicalEulerDampedSolOn.hasDerivWithinAt_u_time hS_pos hτS x).mono
              (Icc_subset_Icc_right htS.le)
            rwa [← derivWithin_Ici_eq_Icc_of_lt (hτ.2.trans_lt htS)] at hd)
          (fun τ hτ ↦ by
            simpa only [Real.norm_eq_abs] using (hpt τ ⟨hτ.1, hτ.2.trans_lt ht.2⟩ x).1)
          ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩
        have hdv_mvt := (convex_Icc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun τ ↦ v τ x) (f' := fun τ ↦ derivWithin (fun σ ↦ v σ x) (Ici 0) τ)
          (fun τ hτ ↦ by
            have hτS : τ ∈ Icc 0 S := ⟨hτ.1, hτ.2.trans htS.le⟩
            have hd := (hsolS.isClassicalEulerDampedSolOn.hasDerivWithinAt_v_time hS_pos hτS x).mono
              (Icc_subset_Icc_right htS.le)
            rwa [← derivWithin_Ici_eq_Icc_of_lt (hτ.2.trans_lt htS)] at hd)
          (fun τ hτ ↦ by
            simpa only [Real.norm_eq_abs] using (hpt τ ⟨hτ.1, hτ.2.trans_lt ht.2⟩ x).2.1)
          ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩
        simp only [Real.norm_eq_abs, sub_zero, abs_of_pos ht_pos] at hdu_mvt hdv_mvt
        rw [hsolS.isClassicalEulerDampedSolOn.init_u x] at hdu_mvt
        rw [hsolS.isClassicalEulerDampedSolOn.init_v x] at hdv_mvt
        exact ⟨hdu_mvt.trans (mul_le_mul_of_nonneg_left ht.2.le hb0),
          hdv_mvt.trans (mul_le_mul_of_nonneg_left ht.2.le hb0)⟩
    have hu_hi : u t x ≤ M := by
      have h1 : u t x ≤ |u₀ x| + |u t x - u₀ x| := by
        linarith [abs_sub_abs_le_abs_sub (u t x) (u₀ x), le_abs_self (u t x)]
      exact (h1.trans (add_le_add (hu₀.abs_le_linfRealNorm x) hdiff_uv.1)).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    have hv_hi : |v t x| ≤ M := by
      have h1 : |v t x| ≤ |v₀ x| + |v t x - v₀ x| := by
        linarith [abs_sub_abs_le_abs_sub (v t x) (v₀ x)]
      exact (h1.trans (add_le_add (hv₀.abs_le_linfRealNorm x) hdiff_uv.2)).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    rw [← heqS t htS_mem x, riemannField_def]
    exact hK_maps ⟨⟨hu_ge, hu_hi⟩, hv_hi⟩
  let Mw : ℝ := b + lagrangianSoundSpeed γ δ₁ * b
  have hMw0 : 0 ≤ Mw := by have := (lagrangianSoundSpeed_pos (γ := γ) hδ₁).le; positivity
  have hderiv_b : ∀ t ∈ Ico 0 Tstar, ∀ x : ℝ, ∀ i : Fin 2,
      |deriv (fun y ↦ DiagonalHyperbolic.diagMaxSol (riemannAdmissibleSet γ) (eulerDiagSpeed γ)
        (eulerDiagSource a) (fun z ↦ riemannMap γ (u₀ z, v₀ z)) 0 t y i) x| ≤ Mw := by
    intro t ht x i
    obtain ⟨S, htS, _, _, hsolS, heqS⟩ := hslab_t t ht
    have htS_mem : t ∈ Icc 0 S := ⟨ht.1, htS.le⟩
    have hfun_eq : (fun y ↦ DiagonalHyperbolic.diagMaxSol (riemannAdmissibleSet γ)
        (eulerDiagSpeed γ) (eulerDiagSource a) (fun z ↦ riemannMap γ (u₀ z, v₀ z)) 0 t y i) =
        fun y ↦ riemannField γ u v t y i :=
      funext fun y ↦ congrFun (heqS t htS_mem y).symm i
    rw [hfun_eq]
    have hu_pos : 0 < u t x := hsolS.isClassicalEulerDampedSolOn.u_pos htS_mem x
    have hpu := (hpt t ht x).2.2.2.2
    rw [deriv_lagrangianPressure (by positivity) hu_pos, abs_neg,
      abs_of_pos (Real.rpow_pos_of_pos hu_pos _)] at hpu
    have hγp : γ + 1 ≠ 0 := by linarith
    have hu_ge : δ₁ ≤ u t x := by
      have hexp : -1 / (γ + 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith)
      calc δ₁ = (max b 1) ^ (-1 / (γ + 1)) := rfl
        _ ≤ ((u t x) ^ (-(γ + 1))) ^ (-1 / (γ + 1)) :=
            Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hu_pos _)
              (hpu.trans (le_max_left _ _)) hexp
        _ = u t x := by
            rw [← Real.rpow_mul hu_pos.le,
              show -(γ + 1) * (-1 / (γ + 1)) = 1 by field_simp [hγp], Real.rpow_one]
    have hc_le : lagrangianSoundSpeed γ (u t x) ≤ lagrangianSoundSpeed γ δ₁ := by
      rcases eq_or_lt_of_le hu_ge with h_eq | h_lt
      · rw [h_eq]
      · exact (strictAntiOn_lagrangianSoundSpeed hγ hδ₁ hu_pos h_lt).le
    have hdu := hsolS.isClassicalEulerDampedSolOn.hasDerivAt_u_space htS_mem x
    have hdv := hsolS.isClassicalEulerDampedSolOn.hasDerivAt_v_space htS_mem x
    have hdη := (hasDerivAt_lagrangianEnthalpyAux hγ hu_pos).comp x hdu
    have hux := (hpt t ht x).2.2.1
    have hvx := (hpt t ht x).2.2.2.1
    have hmul : |lagrangianSoundSpeed γ (u t x) * deriv (fun y ↦ u t y) x| ≤
        lagrangianSoundSpeed γ δ₁ * b := by
      rw [abs_mul, abs_of_pos (lagrangianSoundSpeed_pos hu_pos)]
      exact mul_le_mul hc_le hux (abs_nonneg _) (lagrangianSoundSpeed_pos hδ₁).le
    fin_cases i
    · have hdr : HasDerivAt (fun y ↦ riemannField γ u v t y 0)
          (deriv (fun y ↦ v t y) x + lagrangianSoundSpeed γ (u t x) * deriv (fun y ↦ u t y) x)
          x := by
        refine (((hdv.sub hdη).add_const (2 / (γ - 1))).congr_of_eventuallyEq
          (Eventually.of_forall fun y ↦ by rw [riemannField_zero, riemannR_def]; rfl)).congr_deriv
          (by ring)
      dsimp only; rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, hdr.deriv]
      exact (abs_add_le _ _).trans (add_le_add hvx hmul)
    · have hds : HasDerivAt (fun y ↦ riemannField γ u v t y 1)
          (deriv (fun y ↦ v t y) x - lagrangianSoundSpeed γ (u t x) * deriv (fun y ↦ u t y) x)
          x := by
        refine (((hdv.add hdη).sub_const (2 / (γ - 1))).congr_of_eventuallyEq
          (Eventually.of_forall fun y ↦ by rw [riemannField_one, riemannS_def]; rfl)).congr_deriv
          (by ring)
      dsimp only; rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, hds.deriv]
      exact (abs_sub _ _).trans (add_le_add hvx hmul)
  exact DiagonalHyperbolic.not_compactlyEnclosed_and_deriv_bounded_of_lt_top
    (isOpen_riemannAdmissibleSet γ) (hasLocallyUniformDiagC1Bounds_euler hγ ha)
    (isAdmissibleDiagInit_riemannMap hγ hu₀ hv₀ hsep)
    (by simpa [eulerMaxLifespan_def] using hfin)
    ⟨⟨K, hK, hKU, by simpa [Tstar, eulerMaxLifespan_def] using hcomp_mem⟩, Mw, hMw0,
      by simpa [Tstar, eulerMaxLifespan_def] using hderiv_b⟩

/-- **Finite-lifespan `limsup = ⊤` blow-up**: whenever `eulerMaxLifespan γ a u₀ v₀ < ⊤`, the
total norm `eulerTotalNormAt` satisfies `limsup_{t → T*^-} = ⊤` in `ℝ≥0∞`. -/
theorem limsup_totalNorm_eq_top_of_lt_top {γ : ℝ} (hγ : 1 < γ) {a : ℝ → ℝ → ℝ}
    (ha : IsBoundedC1HalfSpace a) {u₀ v₀ : ℝ → ℝ} (hu₀ : IsBoundedC1Real u₀)
    (hv₀ : IsBoundedC1Real v₀) (hsep : ∃ δ₀ > 0, ∀ x : ℝ, δ₀ ≤ u₀ x)
    (hfin : eulerMaxLifespan γ a u₀ v₀ < ⊤) :
    Filter.limsup (eulerTotalNormAt γ (eulerMaxSolU γ a u₀ v₀) (eulerMaxSolV γ a u₀ v₀))
      (𝓝[<] (eulerMaxLifespan γ a u₀ v₀).toReal) = ⊤ := by
  by_contra hne
  have hlt : Filter.limsup (eulerTotalNormAt γ (eulerMaxSolU γ a u₀ v₀)
      (eulerMaxSolV γ a u₀ v₀)) (𝓝[<] (eulerMaxLifespan γ a u₀ v₀).toReal) < ⊤ :=
    lt_top_iff_ne_top.mpr hne
  obtain ⟨B, hB_top, hB_ev⟩ : ∃ B : ℝ≥0∞, B < ⊤ ∧
      ∀ᶠ t in 𝓝[<] (eulerMaxLifespan γ a u₀ v₀).toReal,
        eulerTotalNormAt γ (eulerMaxSolU γ a u₀ v₀) (eulerMaxSolV γ a u₀ v₀) t ≤ B := by
    by_contra hno
    have hsub : {b : ℝ≥0∞ | ∀ᶠ t in 𝓝[<] (eulerMaxLifespan γ a u₀ v₀).toReal,
        eulerTotalNormAt γ (eulerMaxSolU γ a u₀ v₀) (eulerMaxSolV γ a u₀ v₀) t ≤ b} ⊆ {⊤} :=
      fun b hb ↦ by_contra fun hb_ne ↦ hno ⟨b, lt_top_iff_ne_top.mpr hb_ne, hb⟩
    have htop : ⊤ ≤ Filter.limsup (eulerTotalNormAt γ (eulerMaxSolU γ a u₀ v₀)
        (eulerMaxSolV γ a u₀ v₀)) (𝓝[<] (eulerMaxLifespan γ a u₀ v₀).toReal) := by
      rw [Filter.limsup_eq]; exact le_sInf fun b hb ↦ by rw [hsub hb]
    exact (hlt.trans_le htop).false
  obtain ⟨t₀, ht₀_lt, ht₀_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hB_ev
  have hpos := eulerMaxLifespan_pos hγ ha hu₀ hv₀ hsep
  set Tstar := (eulerMaxLifespan γ a u₀ v₀).toReal
  have hTstar_pos : 0 < Tstar := ENNReal.toReal_pos hpos.ne' hfin.ne
  set S : ℝ := max 0 t₀
  have hS0 : 0 ≤ S := le_max_left 0 t₀
  have hS_lt : S < Tstar := max_lt hTstar_pos ht₀_lt
  have hS_enn : ENNReal.ofReal S < eulerMaxLifespan γ a u₀ v₀ :=
    (lt_toReal_eulerMaxLifespan_iff hpos hfin S).mp hS_lt
  have ⟨δ₀, hδ₀, hlo⟩ := hsep
  obtain ⟨B₀, hB₀_top, hB₀⟩ :=
    eulerTotalNormAt_bdd_on_slab hγ ha (fun x ↦ hδ₀.trans_le (hlo x)) hS0 hS_enn
  refine not_exists_bound_eulerTotalNormAt_of_lt_top hγ ha hu₀ hv₀ hsep hfin
    ⟨max B₀ B, max_lt hB₀_top hB_top, fun t ht ↦ ?_⟩
  rcases le_or_gt t S with hle | hgt
  · exact (hB₀ t ⟨ht.1, hle⟩).trans (le_max_left _ _)
  · exact (ht₀_sub ⟨(le_max_right 0 t₀).trans_lt hgt, ht.2⟩).trans (le_max_right _ _)

/-- **Blow-up alternative** (`main.tex`, `\eqref{t*}`): whenever `eulerMaxLifespan < ⊤`, both
`Filter.limsup (eulerTotalNormAt ...) (𝓝[<] T*) = ⊤` and unboundedness of `eulerTotalNormAt` on
`[0, T*)` hold. -/
theorem eulerMaxLifespan_lt_top_blowup_alternative {γ : ℝ} (hγ : 1 < γ) {a : ℝ → ℝ → ℝ}
    (ha : IsBoundedC1HalfSpace a) {u₀ v₀ : ℝ → ℝ} (hu₀ : IsBoundedC1Real u₀)
    (hv₀ : IsBoundedC1Real v₀) (hsep : ∃ δ₀ > 0, ∀ x : ℝ, δ₀ ≤ u₀ x)
    (hfin : eulerMaxLifespan γ a u₀ v₀ < ⊤) :
    Filter.limsup (eulerTotalNormAt γ (eulerMaxSolU γ a u₀ v₀) (eulerMaxSolV γ a u₀ v₀))
        (𝓝[<] (eulerMaxLifespan γ a u₀ v₀).toReal) = ⊤ ∧
      ∀ B : ℝ≥0∞, B < ⊤ → ∃ t ∈ Ico 0 (eulerMaxLifespan γ a u₀ v₀).toReal,
        B < eulerTotalNormAt γ (eulerMaxSolU γ a u₀ v₀) (eulerMaxSolV γ a u₀ v₀) t := by
  refine ⟨limsup_totalNorm_eq_top_of_lt_top hγ ha hu₀ hv₀ hsep hfin, fun B hB ↦ ?_⟩
  by_contra hno; push Not at hno
  exact not_exists_bound_eulerTotalNormAt_of_lt_top hγ ha hu₀ hv₀ hsep hfin ⟨B, hB, hno⟩

/-- **Exact identification with `\eqref{t*}`** (`main.tex` lines 141–144): `eulerMaxLifespan`
equals the supremum of all horizons `T > 0` on which a classical Euler solution exists on every
`[0, S]` (`0 ≤ S`, `ENNReal.ofReal S < T`) with bounded total $C^1 + p'(u)$ norm on `[0, T)`. -/
theorem eulerMaxLifespan_eq_sSup_lifespan {γ : ℝ} (hγ : 1 < γ) {a : ℝ → ℝ → ℝ}
    (ha : IsBoundedC1HalfSpace a) {u₀ v₀ : ℝ → ℝ} (hu₀ : IsBoundedC1Real u₀)
    (hv₀ : IsBoundedC1Real v₀) (hsep : ∃ δ₀ > 0, ∀ x : ℝ, δ₀ ≤ u₀ x) :
    eulerMaxLifespan γ a u₀ v₀ =
      sSup {T : ℝ≥0∞ | 0 < T ∧ ∃ u v : ℝ → ℝ → ℝ,
        (∀ S : ℝ, 0 ≤ S → ENNReal.ofReal S < T → IsClassicalEulerDampedSolOn γ a u₀ v₀ S u v) ∧
        (⨆ (t : ℝ) (_ : 0 ≤ t) (_ : ENNReal.ofReal t < T), eulerTotalNormAt γ u v t) < ⊤} := by
  have ⟨δ₀, hδ₀, hlo⟩ := hsep
  have hu₀_pos : ∀ x : ℝ, 0 < u₀ x := fun x ↦ hδ₀.trans_le (hlo x)
  have hpos := eulerMaxLifespan_pos hγ ha hu₀ hv₀ hsep
  refine le_antisymm (le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_) (sSup_le ?_)
  · have hr_top : r ≠ ⊤ := hr.ne_top
    obtain ⟨S, hS_pos, hS_r, hS_lt⟩ :
        ∃ S : ℝ, 0 < S ∧ r ≤ ENNReal.ofReal S ∧ ENNReal.ofReal S < eulerMaxLifespan γ a u₀ v₀ := by
      by_cases htop : eulerMaxLifespan γ a u₀ v₀ = ⊤
      · refine ⟨max 1 (r.toReal + 1), by positivity, ?_, htop ▸ ENNReal.ofReal_lt_top⟩
        conv_lhs => rw [← ENNReal.ofReal_toReal hr_top]
        exact ENNReal.ofReal_le_ofReal (by linarith [le_max_right (1 : ℝ) (r.toReal + 1)])
      · have hfin := lt_top_iff_ne_top.mpr htop
        have hL_pos := ENNReal.toReal_pos hpos.ne' hfin.ne
        have hr_lt := (lt_toReal_eulerMaxLifespan_iff hpos hfin r.toReal).mpr
          (by rwa [ENNReal.ofReal_toReal hr_top])
        refine ⟨max ((eulerMaxLifespan γ a u₀ v₀).toReal / 2)
            ((r.toReal + (eulerMaxLifespan γ a u₀ v₀).toReal) / 2),
          lt_of_lt_of_le (half_pos hL_pos) (le_max_left _ _), ?_, ?_⟩
        · conv_lhs => rw [← ENNReal.ofReal_toReal hr_top]
          exact ENNReal.ofReal_le_ofReal
            ((by linarith : r.toReal ≤ (r.toReal + (eulerMaxLifespan γ a u₀ v₀).toReal) / 2).trans
              (le_max_right _ _))
        · exact (lt_toReal_eulerMaxLifespan_iff hpos hfin _).mp
            (max_lt (half_lt_self hL_pos) (by linarith))
    obtain ⟨B, hB_top, hB⟩ := eulerTotalNormAt_bdd_on_slab hγ ha hu₀_pos hS_pos.le hS_lt
    have hsolS := (isSeparatedVacuumEulerSolOn_eulerMaxSol hγ ha hu₀_pos hS_pos.le hS_lt).1
    refine hS_r.trans (le_sSup ⟨ENNReal.ofReal_pos.mpr hS_pos,
      eulerMaxSolU γ a u₀ v₀, eulerMaxSolV γ a u₀ v₀, fun S' hS'0 hS'_lt ↦ ?_, ?_⟩)
    · have hS'S : S' < S := (ENNReal.ofReal_lt_ofReal_iff hS_pos).mp hS'_lt
      exact hsolS.isClassicalEulerDampedSolOn.mono hS'0 hS'S.le
    · refine lt_of_le_of_lt (iSup₂_le fun t ht0 ↦ iSup_le fun ht_lt ↦ ?_) hB_top
      have htS : t < S := (ENNReal.ofReal_lt_ofReal_iff hS_pos).mp ht_lt
      exact hB t ⟨ht0, htS.le⟩
  · rintro T ⟨hT_pos, u, v, hcl, hsup⟩
    by_contra hlt; push Not at hlt
    have hfin : eulerMaxLifespan γ a u₀ v₀ < ⊤ := hlt.trans_le le_top
    set L : ℝ := (eulerMaxLifespan γ a u₀ v₀).toReal
    have hL_pos : 0 < L := ENNReal.toReal_pos hpos.ne' hfin.ne
    have hL_eq : ENNReal.ofReal L = eulerMaxLifespan γ a u₀ v₀ := ENNReal.ofReal_toReal hfin.ne
    obtain ⟨S, hLS, hS_ltT⟩ : ∃ S : ℝ, L < S ∧ ENNReal.ofReal S < T := by
      by_cases hT_top : T = ⊤
      · exact ⟨L + 1, by linarith, hT_top ▸ ENNReal.ofReal_lt_top⟩
      · have hT_pos' : 0 < T.toReal := ENNReal.toReal_pos hT_pos.ne' hT_top
        have hLT : L < T.toReal := by
          rw [← ENNReal.ofReal_toReal hT_top, ← hL_eq] at hlt
          exact (ENNReal.ofReal_lt_ofReal_iff hT_pos').mp hlt
        refine ⟨(L + T.toReal) / 2, by linarith, ?_⟩
        conv_rhs => rw [← ENNReal.ofReal_toReal hT_top]
        exact (ENNReal.ofReal_lt_ofReal_iff hT_pos').mpr (by linarith)
    have hS_pos : 0 < S := hL_pos.trans hLS
    have hsol_cl := hcl S hS_pos.le hS_ltT
    set B := ⨆ (t : ℝ) (_ : 0 ≤ t) (_ : ENNReal.ofReal t < T), eulerTotalNormAt γ u v t
    set b : ℝ := B.toReal
    have hB_eq : B = ENNReal.ofReal b := (ENNReal.ofReal_toReal hsup.ne).symm
    let δ₁ : ℝ := (max b 1) ^ (-1 / (γ + 1))
    have hb1_pos : 0 < max b 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hδ₁ : 0 < δ₁ := Real.rpow_pos_of_pos hb1_pos _
    have hsep_S : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ S u v := by
      refine isSeparatedVacuumEulerSolOn_iff.mpr ⟨hsol_cl, δ₁, hδ₁, fun t ht x ↦ ?_⟩
      have ht_lt : ENNReal.ofReal t < T := (ENNReal.ofReal_le_ofReal ht.2).trans_lt hS_ltT
      have htot_le : eulerTotalNormAt γ u v t ≤ ENNReal.ofReal b := by
        rw [← hB_eq]
        exact le_iSup₂ (f := fun τ _ ↦ ⨆ (_ : ENNReal.ofReal τ < T), eulerTotalNormAt γ u v τ)
          t ht.1 |>.trans' (le_iSup (f := fun _ : ENNReal.ofReal t < T ↦ eulerTotalNormAt γ u v t)
          ht_lt)
      have hpres_le : linfENNNormOn univ (fun y ↦ deriv (lagrangianPressure γ) (u t y)) ≤
          ENNReal.ofReal b := (le_add_self).trans htot_le
      have hpu := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
        ((le_linfENNNormOn _ (mem_univ x)).trans hpres_le)
      have hu_pos : 0 < u t x := hsol_cl.u_pos ht x
      rw [deriv_lagrangianPressure (by positivity) hu_pos, abs_neg,
        abs_of_pos (Real.rpow_pos_of_pos hu_pos _)] at hpu
      have hγp : γ + 1 ≠ 0 := by linarith
      calc δ₁ = (max b 1) ^ (-1 / (γ + 1)) := rfl
        _ ≤ ((u t x) ^ (-(γ + 1))) ^ (-1 / (γ + 1)) :=
            Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hu_pos _)
              (hpu.trans (le_max_left _ _))
              (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith))
        _ = u t x := by
            rw [← Real.rpow_mul hu_pos.le,
              show -(γ + 1) * (-1 / (γ + 1)) = 1 by field_simp [hγp], Real.rpow_one]
    have hlt_max := (eq_eulerMaxSol_of_isSeparatedVacuumEulerSolOn hγ ha hsep_S).1
    rw [← hL_eq] at hlt_max
    linarith [(ENNReal.ofReal_lt_ofReal_iff hL_pos).mp hlt_max]

end LifespanCharacterization
end Papers.arxiv_2212_11072
