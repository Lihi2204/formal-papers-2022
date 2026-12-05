module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lina Zhao, Eric Chung, "Constraint energy
   minimizing generalized multiscale finite element method for convection diffusion equation",
   arXiv:2203.16035, https://arxiv.org/abs/2203.16035. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16035.Defs

import TauCeti.Analysis.Sobolev.Poincare.W1p0

/-!
# Spectral Norm Estimates, Multiscale Basis Construction, and Energy Projection

This module formalizes Section 3 and the spectral norm bounds of Section 4 of Lina Zhao and
Eric Chung, "Constraint energy minimizing generalized multiscale finite element method for
convection diffusion equation" (`arXiv:2203.16035`).

## Main declarations

* `Papers.arxiv_2203_16035.LocalSpectralSystem.globalSBilin_eq_integral`,
  `Papers.arxiv_2203_16035.LocalSpectralSystem.sNorm_sq_le_inv_spectralGap_mul_energyNorm_sq`:
  global weighted `s`-inner product representation and the spectral inequality
  `‖w‖_s² ≤ Λ⁻¹ ‖w‖_a²` for `w ∈ Ṽ`.
* `Papers.arxiv_2203_16035.LocalSpectralSystem.IsLocalMultiscaleBasis`:
  constrained energy minimization predicate (3.4).
* `Papers.arxiv_2203_16035.LocalSpectralSystem.IsGlobalMultiscaleBasis`:
  global multiscale basis minimization predicate (3.6).
* `Papers.arxiv_2203_16035.LocalSpectralSystem.multiscaleSubmodule`,
  `Papers.arxiv_2203_16035.LocalSpectralSystem.globalMultiscaleSubmodule`,
  `Papers.arxiv_2203_16035.LocalSpectralSystem.multiscaleSolution`,
  `Papers.arxiv_2203_16035.LocalSpectralSystem.energyProjection`,
  `Papers.arxiv_2203_16035.LocalSpectralSystem.sub_energyProjection_mem_auxKernel`:
  multiscale spaces `V_ms` and `V_glo`, multiscale Galerkin solution `u_ms` (3.5), global energy
  projection `ũ` (3.7),
  and `u - ũ ∈ Ṽ`.

## Source correspondence

* `paper2.tex`:
  * Section 3:
    `LocalSpectralSystem.IsLocalMultiscaleBasis`,
    `LocalSpectralSystem.IsGlobalMultiscaleBasis`,
    `LocalSpectralSystem.multiscaleSolution`, `LocalSpectralSystem.energyProjection`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2203_16035

open MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace Matrix

namespace LocalSpectralSystem

variable {P : ConvectionDiffusionPDE} {G : CoarseMeshHierarchy P} (S : LocalSpectralSystem P G)

/-- Symmetry of the local weighted bilinear form `s_i(u, v)`. -/
theorem localSBilin_comm (i : Fin G.numCoarse)
    (u v : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.localSBilin i u v = S.localSBilin i v u := by
  simp only [S.localSBilin_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  ring

/-- Symmetry of the global weighted bilinear form `s(u, v)`. -/
theorem globalSBilin_comm (u v : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.globalSBilin u v = S.globalSBilin v u := by
  simp only [S.globalSBilin_def, S.localSBilin_comm]

/-- Left additivity of `s(u, v)`. -/
theorem globalSBilin_add_left (u v w : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.globalSBilin (u + v) w = S.globalSBilin u w + S.globalSBilin v w := by
  simp only [S.globalSBilin_def, S.localSBilin_add_left, Finset.sum_add_distrib]

/-- Left subtraction of `s(u, v)`. -/
theorem globalSBilin_sub_left (u v w : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.globalSBilin (u - v) w = S.globalSBilin u w - S.globalSBilin v w := by
  simp only [S.globalSBilin_def, S.localSBilin_sub_left, Finset.sum_sub_distrib]

/-- Left scalar multiplication of `s(u, v)`. -/
theorem globalSBilin_smul_left (c : ℝ)
    (u w : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.globalSBilin (c • u) w = c * S.globalSBilin u w := by
  simp only [S.globalSBilin_def, S.localSBilin_smul_left, Finset.mul_sum]

/-- Right additivity of `s(u, v)`. -/
theorem globalSBilin_add_right (u v w : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.globalSBilin u (v + w) = S.globalSBilin u v + S.globalSBilin u w := by
  rw [S.globalSBilin_comm, S.globalSBilin_add_left, S.globalSBilin_comm v u,
    S.globalSBilin_comm w u]

/-- Right subtraction of `s(u, v)`. -/
theorem globalSBilin_sub_right (u v w : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.globalSBilin u (v - w) = S.globalSBilin u v - S.globalSBilin u w := by
  rw [S.globalSBilin_comm, S.globalSBilin_sub_left, S.globalSBilin_comm v u,
    S.globalSBilin_comm w u]

/-- Right scalar multiplication of `s(u, v)`. -/
theorem globalSBilin_smul_right (c : ℝ)
    (u w : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.globalSBilin u (c • w) = c * S.globalSBilin u w := by
  rw [S.globalSBilin_comm, S.globalSBilin_smul_left, S.globalSBilin_comm w u]

/-- Nonnegativity of `s_i(u, u)`. -/
theorem localSBilin_self_nonneg (i : Fin G.numCoarse)
    (u : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    0 ≤ S.localSBilin i u u := by
  rw [S.localSBilin_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_restrict_mem (G.cell i).isOpen.measurableSet] with x hxi
  have hkx := P.hkappa_bounds x (G.hcell_le i hxi)
  have hk_nonneg : 0 ≤ P.kappa x := le_trans P.kappa0_pos.le hkx.1
  have hH_nonneg : 0 ≤ G.meshSize ^ (-2 : ℝ) := Real.rpow_nonneg G.hmeshSize.le _
  have hsq : u x * u x = u x ^ 2 := (sq _).symm
  calc
    0 ≤ G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 * u x ^ 2 := by positivity
    _ = G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 * u x * u x := by
      rw [← hsq]
      ring

/-- Nonnegativity of `s(u, u)`. -/
theorem globalSBilin_self_nonneg (u : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    0 ≤ S.globalSBilin u u := by
  rw [S.globalSBilin_def]
  exact Finset.sum_nonneg fun i _ ↦ S.localSBilin_self_nonneg i u

theorem sNorm_nonneg (u : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) : 0 ≤ S.sNorm u := by
  rw [S.sNorm_def]
  exact Real.sqrt_nonneg _

theorem sNorm_sq (u : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.sNorm u ^ 2 = S.globalSBilin u u := by
  rw [S.sNorm_def]
  exact Real.sq_sqrt (S.globalSBilin_self_nonneg u)

/-- Cauchy-Schwarz inequality `|s(u, v)| ≤ ‖u‖_s ‖v‖_s`. -/
theorem abs_globalSBilin_le_sNorm (u v : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    |S.globalSBilin u v| ≤ S.sNorm u * S.sNorm v := by
  have h1 : ∀ t : ℝ, 0 ≤ S.globalSBilin (u + t • v) (u + t • v) :=
    fun t ↦ S.globalSBilin_self_nonneg (u + t • v)
  have hexp : ∀ t : ℝ,
      S.globalSBilin (u + t • v) (u + t • v) =
        S.globalSBilin u u + 2 * t * S.globalSBilin u v + t ^ 2 * S.globalSBilin v v := by
    intro t
    rw [S.globalSBilin_add_left, S.globalSBilin_add_right, S.globalSBilin_add_right,
      S.globalSBilin_smul_left, S.globalSBilin_smul_right, S.globalSBilin_smul_left,
      S.globalSBilin_smul_right, S.globalSBilin_comm v u]
    ring
  have hdisc : S.globalSBilin u v ^ 2 ≤ S.globalSBilin u u * S.globalSBilin v v := by
    by_cases hv : S.globalSBilin v v = 0
    · by_contra hne
      push Not at hne
      have hne0 : S.globalSBilin u v ≠ 0 := by
        intro h0
        rw [h0, sq, zero_mul, hv, mul_zero] at hne
        exact lt_irrefl 0 hne
      have hneg := h1 (-(S.globalSBilin u u + 1) / (2 * S.globalSBilin u v))
      rw [hexp, hv, mul_zero, add_zero] at hneg
      have halg : S.globalSBilin u u +
          2 * (-(S.globalSBilin u u + 1) / (2 * S.globalSBilin u v)) * S.globalSBilin u v = -1 := by
        field_simp [hne0]
        ring
      linarith
    · have hv_pos : 0 < S.globalSBilin v v :=
        lt_of_le_of_ne (S.globalSBilin_self_nonneg v) (Ne.symm hv)
      have hmin := h1 (-S.globalSBilin u v / S.globalSBilin v v)
      rw [hexp] at hmin
      have halg : S.globalSBilin v v * (S.globalSBilin u u +
          2 * (-S.globalSBilin u v / S.globalSBilin v v) * S.globalSBilin u v +
          (-S.globalSBilin u v / S.globalSBilin v v) ^ 2 * S.globalSBilin v v) =
          S.globalSBilin u u * S.globalSBilin v v - S.globalSBilin u v ^ 2 := by
        field_simp [hv_pos.ne']
        ring
      nlinarith
  have hsq : |S.globalSBilin u v| ^ 2 ≤ (S.sNorm u * S.sNorm v) ^ 2 := by
    rw [sq_abs, mul_pow, S.sNorm_sq, S.sNorm_sq]
    exact hdisc
  exact (abs_le_of_sq_le_sq' (by nlinarith [hsq])
    (mul_nonneg (S.sNorm_nonneg u) (S.sNorm_nonneg v))).2

/-- Triangle inequality `‖u + v‖_s ≤ ‖u‖_s + ‖v‖_s`. -/
theorem sNorm_add_le (u v : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.sNorm (u + v) ≤ S.sNorm u + S.sNorm v := by
  have hsq : S.sNorm (u + v) ^ 2 ≤ (S.sNorm u + S.sNorm v) ^ 2 := by
    rw [S.sNorm_sq, S.globalSBilin_add_left, S.globalSBilin_add_right, S.globalSBilin_add_right,
      S.globalSBilin_comm v u, add_sq, S.sNorm_sq, S.sNorm_sq]
    linarith [le_abs_self (S.globalSBilin u v), S.abs_globalSBilin_le_sNorm u v]
  nlinarith [S.sNorm_nonneg (u + v), S.sNorm_nonneg u, S.sNorm_nonneg v]

/-- Additivity of set integrals over the coarse mesh partition `𝒯_H`. -/
theorem integral_eq_sum_cell {f : Domain2D → ℝ}
    (hf : Integrable f (volume.restrict (P.Omega : Set Domain2D))) :
    (∫ x in P.Omega, f x) = ∑ i : Fin G.numCoarse, ∫ x in G.cell i, f x := by
  have hU_sub : (⋃ i : Fin G.numCoarse, (G.cell i : Set Domain2D)) ⊆ (P.Omega : Set Domain2D) :=
    iUnion_subset fun i ↦ G.hcell_le i
  have hrest_eq : volume.restrict (P.Omega : Set Domain2D) =
      volume.restrict (⋃ i : Fin G.numCoarse, (G.cell i : Set Domain2D)) := by
    refine Measure.restrict_congr_set ?_
    refine ae_eq_set.mpr ⟨G.hcell_cover, ?_⟩
    rw [Set.sdiff_eq_empty.mpr hU_sub, measure_empty]
  have hunion : (⋃ i : Fin G.numCoarse, (G.cell i : Set Domain2D)) =
      ⋃ i ∈ (Finset.univ : Finset (Fin G.numCoarse)), (G.cell i : Set Domain2D) := by
    simp only [Finset.mem_univ, iUnion_true]
  rw [hrest_eq, hunion]
  exact integral_biUnion_finset Finset.univ
    (fun i _ ↦ (G.cell i).isOpen.measurableSet)
    (fun i _ j _ hij ↦ G.hcell_disjoint hij)
    (fun i _ ↦ hf.mono_measure (Measure.restrict_mono_set volume (G.hcell_le i)))

/-- Global weighted inner product `s(u, v) = ∫_Ω H⁻² κ |β|² u v`. -/
theorem globalSBilin_eq_integral (u v : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.globalSBilin u v =
      ∫ x in P.Omega, G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 * u x * v x := by
  have hint : Integrable
      (fun x ↦ G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 * u x * v x)
      (volume.restrict (P.Omega : Set Domain2D)) := by
    have hprod := (Lp.memLp u).integrable_mul (Lp.memLp v)
    have hcoeff_meas : AEStronglyMeasurable
        (fun x ↦ G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2)
        (volume.restrict (P.Omega : Set Domain2D)) :=
      (aestronglyMeasurable_const.mul P.hkappa_meas).mul (P.hbeta_meas.norm.pow 2)
    have hcoeff_bdd : ∀ᵐ x ∂volume.restrict (P.Omega : Set Domain2D),
        ‖G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2‖ ≤
          G.meshSize ^ (-2 : ℝ) * max P.kappa1 0 * max P.beta1 0 ^ 2 := by
      filter_upwards [ae_restrict_mem P.Omega.isOpen.measurableSet] with x hxO
      have hkx := P.hkappa_bounds x hxO
      have hbx := P.hbeta_bounds x hxO
      have hk_nonneg : 0 ≤ P.kappa x := le_trans P.kappa0_pos.le hkx.1
      have hH_nonneg : 0 ≤ G.meshSize ^ (-2 : ℝ) := Real.rpow_nonneg G.hmeshSize.le _
      rw [Real.norm_of_nonneg (by positivity)]
      gcongr
      · exact le_trans hkx.2 (le_max_left _ _)
      · exact le_trans hbx.2 (le_max_left _ _)
    exact (hprod.bdd_mul hcoeff_meas hcoeff_bdd).congr
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only; rw [Pi.mul_apply]; ring)
  rw [integral_eq_sum_cell (G := G) hint, S.globalSBilin_def]
  simp only [S.localSBilin_def]

/-- Characterization of `w ∈ Ṽ`: `s_i(w, φ_j^{(i)}) = 0` for all `i, j`. -/
theorem localSBilin_eigenfun_eq_zero_of_mem_auxKernel {w : H10 P.Omega} (hw : w ∈ S.auxKernel)
    (i : Fin G.numCoarse) (j : Fin (S.numModes i)) :
    S.localSBilin i (TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2))
      (S.eigenfunL2 i j) = 0 := by
  let wval : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D)) :=
    TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2)
  change S.localSBilin i wval (S.eigenfunL2 i j) = 0
  have hker : S.globalProj wval = 0 := S.mem_auxKernel_iff.mp hw
  have h0 : S.localSBilin i (S.globalProj wval) (S.eigenfunL2 i j) = 0 := by
    rw [hker, S.localSBilin_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (G.hcell_le i)
      (Lp.coeFn_zero ℝ 2 (volume.restrict (P.Omega : Set Domain2D)))] with x hx
    rw [hx, Pi.zero_apply, mul_zero, zero_mul]
  have hproj : S.localSBilin i (S.globalProj wval) (S.eigenfunL2 i j) =
      S.localSBilin i wval (S.eigenfunL2 i j) := by
    simp only [S.globalProj_def, S.localProj_def]
    have hsum_out : ∀ x : Fin G.numCoarse,
        S.localSBilin i
          (∑ y : Fin (S.numModes x),
            (S.localSBilin x wval (S.eigenfunL2 x y) /
              S.localSBilin x (S.eigenfunL2 x y) (S.eigenfunL2 x y)) • S.eigenfunL2 x y)
          (S.eigenfunL2 i j) =
        ∑ y : Fin (S.numModes x),
          (S.localSBilin x wval (S.eigenfunL2 x y) /
            S.localSBilin x (S.eigenfunL2 x y) (S.eigenfunL2 x y)) *
            S.localSBilin i (S.eigenfunL2 x y) (S.eigenfunL2 i j) := by
      intro x
      induction (Finset.univ : Finset (Fin (S.numModes x))) using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        rw [S.localSBilin_def]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (G.hcell_le i)
          (Lp.coeFn_zero ℝ 2 (volume.restrict (P.Omega : Set Domain2D)))] with z hz
        rw [hz, Pi.zero_apply, mul_zero, zero_mul]
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha, S.localSBilin_add_left, S.localSBilin_smul_left, ih]
    have houter : S.localSBilin i
        (∑ x : Fin G.numCoarse,
          ∑ y : Fin (S.numModes x),
            (S.localSBilin x wval (S.eigenfunL2 x y) /
              S.localSBilin x (S.eigenfunL2 x y) (S.eigenfunL2 x y)) • S.eigenfunL2 x y)
        (S.eigenfunL2 i j) =
        ∑ x : Fin G.numCoarse,
          S.localSBilin i
            (∑ y : Fin (S.numModes x),
              (S.localSBilin x wval (S.eigenfunL2 x y) /
                S.localSBilin x (S.eigenfunL2 x y) (S.eigenfunL2 x y)) • S.eigenfunL2 x y)
            (S.eigenfunL2 i j) := by
      induction (Finset.univ : Finset (Fin G.numCoarse)) using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        rw [S.localSBilin_def]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (G.hcell_le i)
          (Lp.coeFn_zero ℝ 2 (volume.restrict (P.Omega : Set Domain2D)))] with z hz
        rw [hz, Pi.zero_apply, mul_zero, zero_mul]
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha, S.localSBilin_add_left, ih]
    rw [houter, Finset.sum_eq_single i]
    · rw [hsum_out i, Finset.sum_eq_single j]
      · have hpos : 0 < S.localSBilin i (S.eigenfunL2 i j) (S.eigenfunL2 i j) := by
          rw [S.localSBilin_eigenfunL2_eigenfunL2]
          simpa only [sq, mul_assoc] using S.heigenfun_norm_pos i j
        rw [div_mul_cancel₀ _ (ne_of_gt hpos)]
      · intro j' _ hj'j
        have horth : S.localSBilin i (S.eigenfunL2 i j') (S.eigenfunL2 i j) = 0 := by
          rw [S.localSBilin_eigenfunL2_eigenfunL2]
          simpa only [mul_assoc] using S.heigenfun_orth i hj'j
        rw [horth, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ j) hmem
    · intro k _ hki
      rw [hsum_out k]
      refine Finset.sum_eq_zero fun j' _ ↦ ?_
      have hdisj_zero : S.localSBilin i (S.eigenfunL2 k j') (S.eigenfunL2 i j) = 0 := by
        rw [S.localSBilin_def]
        refine integral_eq_zero_of_ae ?_
        have hdisj : Disjoint (G.cell i : Set Domain2D) (G.cell k : Set Domain2D) :=
          G.hcell_disjoint hki.symm
        have hsupp := ae_restrict_of_ae_restrict_of_subset (G.hcell_le i)
          (S.eigenfunL2_ae_eq_zero_of_notMem k j')
        filter_upwards [ae_restrict_mem (G.cell i).isOpen.measurableSet, hsupp] with x hxi hx0
        have hxnot : x ∉ (G.cell k : Set Domain2D) := Set.disjoint_left.mp hdisj hxi
        simp [hx0 hxnot]
      rw [hdisj_zero, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ i) hmem
  linarith

/-- Spectral inequality `‖w‖_s² ≤ Λ⁻¹ ‖w‖_a²` for all `w ∈ Ṽ` (Section 4, eqs. (4.1), (4.11)). -/
theorem sNorm_sq_le_inv_spectralGap_mul_energyNorm_sq {w : H10 P.Omega} (hw : w ∈ S.auxKernel) :
    S.sNorm (TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2)) ^ 2 ≤
      S.spectralGap⁻¹ * P.energyNorm w ^ 2 := by
  let w' : TauCeti.W1p volume P.Omega 2 := (w : TauCeti.W1p volume P.Omega 2)
  change S.sNorm (TauCeti.W1p.value w') ^ 2 ≤ S.spectralGap⁻¹ * P.energyNorm w ^ 2
  rw [S.sNorm_sq, P.energyNorm_sq, P.diffBilin_eq_integral]
  have hint_a : Integrable (fun x ↦ P.kappa x *
      (TauCeti.W1p.gradient w' x ⬝ᵥ TauCeti.W1p.gradient w' x))
      (volume.restrict (P.Omega : Set Domain2D)) := by
    have h1 := TauCeti.PDE.integrable_energyIntegrand_jetField P.memLp_diffIntegrand w' w'
    refine h1.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [TauCeti.PDE.energyIntegrand_apply, TauCeti.PDE.jetField_apply,
      ConvectionDiffusionPDE.diffMatrix_apply, TauCeti.PDE.matrixBilinearForm_apply,
      TauCeti.PDE.driftForm_apply, TauCeti.PDE.massForm_apply, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
      inner_zero_left, zero_mul, add_zero]
    ring
  rw [integral_eq_sum_cell (G := G) hint_a, S.globalSBilin_def]
  have hcell_le : ∀ i : Fin G.numCoarse,
      S.spectralGap * S.localSBilin i (TauCeti.W1p.value w') (TauCeti.W1p.value w') ≤
      ∫ x in G.cell i, P.kappa x *
        (TauCeti.W1p.gradient w' x ⬝ᵥ TauCeti.W1p.gradient w' x) := by
    intro i
    let wi : TauCeti.W1p volume (G.cell i) 2 :=
      TauCeti.W1p.restrictL (mu := volume) (p := 2) (G.hcell_le i) w'
    have hwi_mem : wi ∈ G.localSpace i := G.restrictL_mem_localSpace i w
    have hval_i : TauCeti.W1p.value wi =ᵐ[volume.restrict (G.cell i)] TauCeti.W1p.value w' :=
      TauCeti.W1p.value_restrictL_ae (G.hcell_le i) w'
    have hgrad_i :
        TauCeti.W1p.gradient wi =ᵐ[volume.restrict (G.cell i)] TauCeti.W1p.gradient w' :=
      TauCeti.W1p.gradient_restrictL_ae (G.hcell_le i) w'
    have horth_i : ∀ j : Fin (S.numModes i),
        (∫ x in G.cell i, G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 *
          TauCeti.W1p.value wi x * TauCeti.W1p.value (S.eigenfun i j) x) = 0 := by
      intro j
      have heq :
          (∫ x in G.cell i, G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 *
            TauCeti.W1p.value wi x * TauCeti.W1p.value (S.eigenfun i j) x) =
          S.localSBilin i (TauCeti.W1p.value w') (S.eigenfunL2 i j) := by
        rw [S.localSBilin_eigenfunL2_eq_right]
        refine integral_congr_ae ?_
        filter_upwards [hval_i] with x hx
        rw [hx]
      exact heq.trans (S.localSBilin_eigenfun_eq_zero_of_mem_auxKernel hw i j)
    have hsb := S.hspectral_bound i wi hwi_mem horth_i
    have h1 : S.localSBilin i (TauCeti.W1p.value w') (TauCeti.W1p.value w') =
        ∫ x in G.cell i, G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 *
          TauCeti.W1p.value wi x ^ 2 := by
      rw [S.localSBilin_def]
      refine integral_congr_ae ?_
      filter_upwards [hval_i] with x hx
      rw [hx]
      ring
    have h2 : (∫ x in G.cell i, P.kappa x * ‖TauCeti.W1p.gradient wi x‖ ^ 2) =
        ∫ x in G.cell i, P.kappa x *
          (TauCeti.W1p.gradient w' x ⬝ᵥ TauCeti.W1p.gradient w' x) := by
      refine integral_congr_ae ?_
      filter_upwards [hgrad_i] with x hx
      have hdot : TauCeti.W1p.gradient w' x ⬝ᵥ TauCeti.W1p.gradient w' x =
          ‖TauCeti.W1p.gradient w' x‖ ^ 2 := by
        simp only [← real_inner_self_eq_norm_sq, PiLp.inner_apply, RCLike.inner_apply,
          conj_trivial, dotProduct, Fin.sum_univ_two]
      rw [hx, hdot]
    rw [h1, ← h2]
    exact hsb
  have hsum : ∑ i : Fin G.numCoarse,
      S.spectralGap * S.localSBilin i (TauCeti.W1p.value w') (TauCeti.W1p.value w') ≤
      ∑ i : Fin G.numCoarse, ∫ x in G.cell i, P.kappa x *
        (TauCeti.W1p.gradient w' x ⬝ᵥ TauCeti.W1p.gradient w' x) :=
    Finset.sum_le_sum fun i _ ↦ hcell_le i
  rw [← Finset.mul_sum] at hsum
  have hgap := S.hspectralGap_pos
  rw [inv_mul_eq_div, le_div_iff₀ hgap, mul_comm]
  exact hsum

/-- Local spectral bound on a subset of coarse cells `I ⊆ Fin N` for `w ∈ Ṽ`. -/
theorem sum_cell_sNorm_sq_le_inv_spectralGap {w : H10 P.Omega} (hw : w ∈ S.auxKernel)
    (I : Finset (Fin G.numCoarse)) :
    (∑ m ∈ I, S.localSBilin m (TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2))
      (TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2))) ≤
      S.spectralGap⁻¹ * ∑ m ∈ I, P.localEnergyNorm (G.cell m) w ^ 2 := by
  let w' : TauCeti.W1p volume P.Omega 2 := (w : TauCeti.W1p volume P.Omega 2)
  have hcell_le : ∀ m : Fin G.numCoarse,
      S.spectralGap * S.localSBilin m (TauCeti.W1p.value w') (TauCeti.W1p.value w') ≤
        P.localEnergyNorm (G.cell m) w ^ 2 := by
    intro m
    rw [P.localEnergyNorm_sq (G.hcell_le m)]
    let wm : TauCeti.W1p volume (G.cell m) 2 :=
      TauCeti.W1p.restrictL (mu := volume) (p := 2) (G.hcell_le m) w'
    have hwm_mem : wm ∈ G.localSpace m := G.restrictL_mem_localSpace m w
    have hval_m : TauCeti.W1p.value wm =ᵐ[volume.restrict (G.cell m)] TauCeti.W1p.value w' :=
      TauCeti.W1p.value_restrictL_ae (G.hcell_le m) w'
    have hgrad_m :
        TauCeti.W1p.gradient wm =ᵐ[volume.restrict (G.cell m)] TauCeti.W1p.gradient w' :=
      TauCeti.W1p.gradient_restrictL_ae (G.hcell_le m) w'
    have horth_m : ∀ j : Fin (S.numModes m),
        (∫ x in G.cell m, G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 *
          TauCeti.W1p.value wm x * TauCeti.W1p.value (S.eigenfun m j) x) = 0 := by
      intro j
      have heq :
          (∫ x in G.cell m, G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 *
            TauCeti.W1p.value wm x * TauCeti.W1p.value (S.eigenfun m j) x) =
          S.localSBilin m (TauCeti.W1p.value w') (S.eigenfunL2 m j) := by
        rw [S.localSBilin_eigenfunL2_eq_right]
        refine integral_congr_ae ?_
        filter_upwards [hval_m] with x hx
        rw [hx]
      exact heq.trans (S.localSBilin_eigenfun_eq_zero_of_mem_auxKernel hw m j)
    have hsb := S.hspectral_bound m wm hwm_mem horth_m
    have h1 : S.localSBilin m (TauCeti.W1p.value w') (TauCeti.W1p.value w') =
        ∫ x in G.cell m, G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 *
          TauCeti.W1p.value wm x ^ 2 := by
      rw [S.localSBilin_def]
      refine integral_congr_ae ?_
      filter_upwards [hval_m] with x hx
      rw [hx]
      ring
    have h2 : (∫ x in G.cell m, P.kappa x * ‖TauCeti.W1p.gradient wm x‖ ^ 2) =
        ∫ x in G.cell m, P.kappa x * ‖TauCeti.W1p.gradient w' x‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [hgrad_m] with x hx
      rw [hx]
    rw [h1, ← h2]
    exact hsb
  have hsum := Finset.sum_le_sum fun m (_ : m ∈ I) ↦ hcell_le m
  rw [← Finset.mul_sum] at hsum
  have hgap := S.hspectralGap_pos
  rw [inv_mul_eq_div, le_div_iff₀ hgap, mul_comm]
  exact hsum

/-- **Local multiscale basis function characterization** (Section 3, eq. (3.4),
):
`ψ_{j,ms}^{(i)} ∈ V_0(K_{i,m})` minimizes `a(ψ, ψ)` over all `φ_j^{(i)}`-orthogonal functions
in `V_0(K_{i,m})`. -/
def IsLocalMultiscaleBasis (i : Fin G.numCoarse) (j : Fin (S.numModes i)) (m : ℕ)
    (ψ : H10 P.Omega) : Prop :=
  ψ ∈ P.zeroTraceSubmodule (G.oversample i m) ∧
    S.IsPhiOrthogonal i j ψ ∧
    ∀ φ ∈ P.zeroTraceSubmodule (G.oversample i m), S.IsPhiOrthogonal i j φ →
      P.diffBilin ψ ψ ≤ P.diffBilin φ φ

/-- **Global multiscale basis function characterization** (Section 3, eq. (3.6),
):
`ψ_j^{(i)} ∈ H¹₀(Ω)` minimizes `a(ψ, ψ)` over all `φ_j^{(i)}`-orthogonal functions
in `H¹₀(Ω)`. -/
def IsGlobalMultiscaleBasis (i : Fin G.numCoarse) (j : Fin (S.numModes i))
    (ψ : H10 P.Omega) : Prop :=
  S.IsPhiOrthogonal i j ψ ∧
    ∀ φ : H10 P.Omega, S.IsPhiOrthogonal i j φ → P.diffBilin ψ ψ ≤ P.diffBilin φ φ

theorem isLocalMultiscaleBasis_iff {i : Fin G.numCoarse} {j : Fin (S.numModes i)} {m : ℕ}
    {ψ : H10 P.Omega} :
    S.IsLocalMultiscaleBasis i j m ψ ↔
      ψ ∈ P.zeroTraceSubmodule (G.oversample i m) ∧
        S.IsPhiOrthogonal i j ψ ∧
        ∀ φ ∈ P.zeroTraceSubmodule (G.oversample i m), S.IsPhiOrthogonal i j φ →
          P.diffBilin ψ ψ ≤ P.diffBilin φ φ := Iff.rfl

theorem isGlobalMultiscaleBasis_iff {i : Fin G.numCoarse} {j : Fin (S.numModes i)}
    {ψ : H10 P.Omega} :
    S.IsGlobalMultiscaleBasis i j ψ ↔
      S.IsPhiOrthogonal i j ψ ∧
        ∀ φ : H10 P.Omega, S.IsPhiOrthogonal i j φ → P.diffBilin ψ ψ ≤ P.diffBilin φ φ :=
  Iff.rfl

private theorem value_h10_zero_mb :
    TauCeti.W1p.value ((0 : H10 P.Omega) : TauCeti.W1p volume P.Omega 2) = 0 := by
  rw [ZeroMemClass.coe_zero]
  simpa only [← TauCeti.W1p.valueL_apply] using
    map_zero (TauCeti.W1p.valueL (mu := volume) (Omega := P.Omega) (p := 2))

private theorem value_h10_add_mb (u v : H10 P.Omega) :
    TauCeti.W1p.value ((u + v : H10 P.Omega) : TauCeti.W1p volume P.Omega 2) =
      TauCeti.W1p.value (u : TauCeti.W1p volume P.Omega 2) +
        TauCeti.W1p.value (v : TauCeti.W1p volume P.Omega 2) := by
  rw [AddMemClass.coe_add]
  simpa only [← TauCeti.W1p.valueL_apply] using
    map_add (TauCeti.W1p.valueL (mu := volume) (Omega := P.Omega) (p := 2))
      (u : TauCeti.W1p volume P.Omega 2) (v : TauCeti.W1p volume P.Omega 2)

private theorem value_h10_sub_mb (u v : H10 P.Omega) :
    TauCeti.W1p.value ((u - v : H10 P.Omega) : TauCeti.W1p volume P.Omega 2) =
      TauCeti.W1p.value (u : TauCeti.W1p volume P.Omega 2) -
        TauCeti.W1p.value (v : TauCeti.W1p volume P.Omega 2) := by
  rw [Submodule.coe_sub]
  simpa only [← TauCeti.W1p.valueL_apply] using
    map_sub (TauCeti.W1p.valueL (mu := volume) (Omega := P.Omega) (p := 2))
      (u : TauCeti.W1p volume P.Omega 2) (v : TauCeti.W1p volume P.Omega 2)

private theorem value_h10_smul_mb (c : ℝ) (u : H10 P.Omega) :
    TauCeti.W1p.value ((c • u : H10 P.Omega) : TauCeti.W1p volume P.Omega 2) =
      c • TauCeti.W1p.value (u : TauCeti.W1p volume P.Omega 2) := by
  rw [SetLike.val_smul]
  simpa only [← TauCeti.W1p.valueL_apply] using
    map_smul (TauCeti.W1p.valueL (mu := volume) (Omega := P.Omega) (p := 2))
      c (u : TauCeti.W1p volume P.Omega 2)

private theorem value_h10_sum_mb {ι : Type*} (s : Finset ι) (f : ι → H10 P.Omega) :
    TauCeti.W1p.value ((∑ x ∈ s, f x : H10 P.Omega) : TauCeti.W1p volume P.Omega 2) =
      ∑ x ∈ s, TauCeti.W1p.value (f x : TauCeti.W1p volume P.Omega 2) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact value_h10_zero_mb
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, value_h10_add_mb, ih, Finset.sum_insert ha]

/-- Variational orthogonality of `ψ_{j,ms}^{(i)}`: `a(ψ_{j,ms}^{(i)}, v) = 0` for all
`v ∈ V_0(K_{i,m}) ∩ Ṽ` (Section 4, eq. (4.9)). -/
theorem diffBilin_eq_zero_of_isLocalMultiscaleBasis {i : Fin G.numCoarse} {j : Fin (S.numModes i)}
    {m : ℕ} {ψ : H10 P.Omega} (hψ : S.IsLocalMultiscaleBasis i j m ψ)
    {v : H10 P.Omega} (hv0 : v ∈ P.zeroTraceSubmodule (G.oversample i m))
    (hv_ker : v ∈ S.auxKernel) :
    P.diffBilin ψ v = 0 := by
  have horth_ψ := (S.isPhiOrthogonal_iff (i := i) (j := j) (ψ := ψ)).mp hψ.2.1
  have horth_t : ∀ t : ℝ, S.IsPhiOrthogonal i j (ψ + t • v) := by
    intro t
    refine (S.isPhiOrthogonal_iff (i := i) (j := j) (ψ := ψ + t • v)).mpr ⟨?_, ?_⟩
    · rw [value_h10_add_mb, value_h10_smul_mb, S.globalSBilin_add_left,
        S.globalSBilin_smul_left, horth_ψ.1, S.globalSBilin_eigenfunL2_eq_localSBilin,
        S.localSBilin_eigenfun_eq_zero_of_mem_auxKernel hv_ker i j, mul_zero, add_zero]
    · intro i' j' hij'
      rw [value_h10_add_mb, value_h10_smul_mb, S.globalSBilin_add_left,
        S.globalSBilin_smul_left, horth_ψ.2 i' j' hij', S.globalSBilin_eigenfunL2_eq_localSBilin,
        S.localSBilin_eigenfun_eq_zero_of_mem_auxKernel hv_ker i' j', mul_zero, add_zero]
  have hmin : ∀ t : ℝ, P.diffBilin ψ ψ ≤ P.diffBilin (ψ + t • v) (ψ + t • v) := fun t ↦
    hψ.2.2 (ψ + t • v) (add_mem hψ.1 (Submodule.smul_mem _ t hv0)) (horth_t t)
  by_contra hne
  have h1 := hmin (-P.diffBilin ψ v / (P.diffBilin v v + 1))
  rw [P.diffBilin_add_smul_self] at h1
  have hv_nonneg : 0 ≤ P.diffBilin v v := P.diffBilin_self_nonneg v
  have hden : 0 < P.diffBilin v v + 1 := by linarith
  have hsq_pos : 0 < P.diffBilin ψ v ^ 2 := sq_pos_of_ne_zero hne
  have halg : (P.diffBilin v v + 1) ^ 2 *
      (2 * (-P.diffBilin ψ v / (P.diffBilin v v + 1)) * P.diffBilin ψ v +
        (-P.diffBilin ψ v / (P.diffBilin v v + 1)) ^ 2 * P.diffBilin v v) =
      -(P.diffBilin ψ v ^ 2 * (P.diffBilin v v + 2)) := by
    field_simp [hden.ne']
    ring
  nlinarith [sq_pos_of_pos hden]

/-- Variational orthogonality of `ψ_j^{(i)}`: `a(ψ_j^{(i)}, v) = 0` for all `v ∈ Ṽ`
(Section 4, eq. (4.8)). -/
theorem diffBilin_eq_zero_of_isGlobalMultiscaleBasis {i : Fin G.numCoarse}
    {j : Fin (S.numModes i)} {ψ : H10 P.Omega} (hψ : S.IsGlobalMultiscaleBasis i j ψ)
    {v : H10 P.Omega} (hv_ker : v ∈ S.auxKernel) :
    P.diffBilin ψ v = 0 := by
  have horth_ψ := (S.isPhiOrthogonal_iff (i := i) (j := j) (ψ := ψ)).mp hψ.1
  have horth_t : ∀ t : ℝ, S.IsPhiOrthogonal i j (ψ + t • v) := by
    intro t
    refine (S.isPhiOrthogonal_iff (i := i) (j := j) (ψ := ψ + t • v)).mpr ⟨?_, ?_⟩
    · rw [value_h10_add_mb, value_h10_smul_mb, S.globalSBilin_add_left,
        S.globalSBilin_smul_left, horth_ψ.1, S.globalSBilin_eigenfunL2_eq_localSBilin,
        S.localSBilin_eigenfun_eq_zero_of_mem_auxKernel hv_ker i j, mul_zero, add_zero]
    · intro i' j' hij'
      rw [value_h10_add_mb, value_h10_smul_mb, S.globalSBilin_add_left,
        S.globalSBilin_smul_left, horth_ψ.2 i' j' hij', S.globalSBilin_eigenfunL2_eq_localSBilin,
        S.localSBilin_eigenfun_eq_zero_of_mem_auxKernel hv_ker i' j', mul_zero, add_zero]
  have hmin : ∀ t : ℝ, P.diffBilin ψ ψ ≤ P.diffBilin (ψ + t • v) (ψ + t • v) :=
    fun t ↦ hψ.2 (ψ + t • v) (horth_t t)
  by_contra hne
  have h1 := hmin (-P.diffBilin ψ v / (P.diffBilin v v + 1))
  rw [P.diffBilin_add_smul_self] at h1
  have hv_nonneg : 0 ≤ P.diffBilin v v := P.diffBilin_self_nonneg v
  have hden : 0 < P.diffBilin v v + 1 := by linarith
  have hsq_pos : 0 < P.diffBilin ψ v ^ 2 := sq_pos_of_ne_zero hne
  have halg : (P.diffBilin v v + 1) ^ 2 *
      (2 * (-P.diffBilin ψ v / (P.diffBilin v v + 1)) * P.diffBilin ψ v +
        (-P.diffBilin ψ v / (P.diffBilin v v + 1)) ^ 2 * P.diffBilin v v) =
      -(P.diffBilin ψ v ^ 2 * (P.diffBilin v v + 2)) := by
    field_simp [hden.ne']
    ring
  nlinarith [sq_pos_of_pos hden]

/-- Uniqueness of the local multiscale basis function `ψ_{j,ms}^{(i)}`. -/
theorem eq_of_isLocalMultiscaleBasis {i : Fin G.numCoarse} {j : Fin (S.numModes i)} {m : ℕ}
    {ψ₁ ψ₂ : H10 P.Omega} (h₁ : S.IsLocalMultiscaleBasis i j m ψ₁)
    (h₂ : S.IsLocalMultiscaleBasis i j m ψ₂) : ψ₁ = ψ₂ := by
  set d : H10 P.Omega := ψ₁ - ψ₂
  have hdiff_ker : d ∈ S.auxKernel := S.sub_mem_auxKernel_of_isPhiOrthogonal h₁.2.1 h₂.2.1
  have horth : P.diffBilin ψ₁ d = 0 :=
    S.diffBilin_eq_zero_of_isLocalMultiscaleBasis h₁ (sub_mem h₁.1 h₂.1) hdiff_ker
  have hmin : P.diffBilin ψ₂ ψ₂ ≤ P.diffBilin ψ₁ ψ₁ := h₂.2.2 ψ₁ h₁.1 h₁.2.1
  have hexp : P.diffBilin ψ₂ ψ₂ =
      P.diffBilin ψ₁ ψ₁ - 2 * P.diffBilin ψ₁ d + P.diffBilin d d := by
    have hψ2 : ψ₂ = ψ₁ - d := by simp only [d]; abel
    conv_lhs => rw [hψ2]
    exact P.diffBilin_sub_self ψ₁ d
  rw [hexp, horth] at hmin
  simp only [mul_zero, sub_zero] at hmin
  have hdiff_le : P.diffBilin d d ≤ 0 := by linarith
  have hcoer := P.coercive_const_mul_norm_sq_le_diffBilin d
  have hc : 0 < P.kappa0 / (1 + P.poincareConst ^ 2) := div_pos P.kappa0_pos (by positivity)
  have hmul_le : P.kappa0 / (1 + P.poincareConst ^ 2) * ‖d‖ ^ 2 ≤ 0 := le_trans hcoer hdiff_le
  have hsq0 : ‖d‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hmul_le hc
  have hnorm0 : ‖d‖ = 0 := sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg ‖d‖))
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- Uniqueness of the global multiscale basis function `ψ_j^{(i)}`. -/
theorem eq_of_isGlobalMultiscaleBasis {i : Fin G.numCoarse} {j : Fin (S.numModes i)}
    {ψ₁ ψ₂ : H10 P.Omega} (h₁ : S.IsGlobalMultiscaleBasis i j ψ₁)
    (h₂ : S.IsGlobalMultiscaleBasis i j ψ₂) : ψ₁ = ψ₂ := by
  set d : H10 P.Omega := ψ₁ - ψ₂
  have hdiff_ker : d ∈ S.auxKernel := S.sub_mem_auxKernel_of_isPhiOrthogonal h₁.1 h₂.1
  have horth : P.diffBilin ψ₁ d = 0 :=
    S.diffBilin_eq_zero_of_isGlobalMultiscaleBasis h₁ hdiff_ker
  have hmin : P.diffBilin ψ₂ ψ₂ ≤ P.diffBilin ψ₁ ψ₁ := h₂.2 ψ₁ h₁.1
  have hexp : P.diffBilin ψ₂ ψ₂ =
      P.diffBilin ψ₁ ψ₁ - 2 * P.diffBilin ψ₁ d + P.diffBilin d d := by
    have hψ2 : ψ₂ = ψ₁ - d := by simp only [d]; abel
    conv_lhs => rw [hψ2]
    exact P.diffBilin_sub_self ψ₁ d
  rw [hexp, horth] at hmin
  simp only [mul_zero, sub_zero] at hmin
  have hdiff_le : P.diffBilin d d ≤ 0 := by linarith
  have hcoer := P.coercive_const_mul_norm_sq_le_diffBilin d
  have hc : 0 < P.kappa0 / (1 + P.poincareConst ^ 2) := div_pos P.kappa0_pos (by positivity)
  have hmul_le : P.kappa0 / (1 + P.poincareConst ^ 2) * ‖d‖ ^ 2 ≤ 0 := le_trans hcoer hdiff_le
  have hsq0 : ‖d‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hmul_le hc
  have hnorm0 : ‖d‖ = 0 := sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg ‖d‖))
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- Closedness of the auxiliary kernel `Ṽ = {v ∈ H¹₀(Ω) | π(v) = 0}` in `H¹₀(Ω)`. -/
theorem isClosed_auxKernel : IsClosed (S.auxKernel : Set (H10 P.Omega)) := by
  have hmemLp : ∀ (k : Fin G.numCoarse) (r : Fin (S.numModes k)),
      MemLp (Set.indicator (G.cell k : Set Domain2D)
        (fun x ↦ G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 * S.eigenfunL2 k r x))
        2 (volume.restrict (P.Omega : Set Domain2D)) := by
    intro k r
    have hcoeff_meas : AEStronglyMeasurable
        (fun x ↦ G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2)
        (volume.restrict (P.Omega : Set Domain2D)) :=
      (aestronglyMeasurable_const.mul P.hkappa_meas).mul (P.hbeta_meas.norm.pow 2)
    let C0 : ℝ := G.meshSize ^ (-2 : ℝ) * max P.kappa1 0 * max P.beta1 0 ^ 2
    have hH_nonneg : 0 ≤ G.meshSize ^ (-2 : ℝ) := Real.rpow_nonneg G.hmeshSize.le _
    have hC0_nonneg : 0 ≤ C0 := by dsimp only [C0]; positivity
    have hbase : MemLp (fun x ↦ C0 * |S.eigenfunL2 k r x|) 2
        (volume.restrict (P.Omega : Set Domain2D)) :=
      (Lp.memLp (S.eigenfunL2 k r)).norm.const_mul C0
    have hmul : MemLp (fun x ↦ (G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2) *
        S.eigenfunL2 k r x) 2 (volume.restrict (P.Omega : Set Domain2D)) := by
      refine hbase.mono' (hcoeff_meas.mul (Lp.aestronglyMeasurable _)) ?_
      filter_upwards [ae_restrict_mem P.Omega.isOpen.measurableSet] with x hxO
      have hkx := P.hkappa_bounds x hxO
      have hbx := P.hbeta_bounds x hxO
      have hk_nonneg : 0 ≤ P.kappa x := le_trans P.kappa0_pos.le hkx.1
      rw [Real.norm_eq_abs, abs_mul]
      have hcb : |G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2| ≤ C0 := by
        rw [abs_of_nonneg (by positivity)]
        dsimp only [C0]
        gcongr
        · exact le_trans hkx.2 (le_max_left _ _)
        · exact le_trans hbx.2 (le_max_left _ _)
      exact mul_le_mul_of_nonneg_right hcb (abs_nonneg (S.eigenfunL2 k r x))
    exact hmul.indicator (G.cell k).isOpen.measurableSet.nullMeasurableSet
  let testFn (k : Fin G.numCoarse) (r : Fin (S.numModes k)) :
      Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D)) :=
    (hmemLp k r).toLp _
  have hinner_eq : ∀ (k : Fin G.numCoarse) (r : Fin (S.numModes k)) (v : H10 P.Omega),
      ⟪TauCeti.W1p.valueL (v : TauCeti.W1p volume P.Omega 2), testFn k r⟫_ℝ =
        S.localSBilin k (TauCeti.W1p.value (v : TauCeti.W1p volume P.Omega 2))
          (S.eigenfunL2 k r) := by
    intro k r v
    rw [L2.inner_def, S.localSBilin_def]
    simp only [RCLike.inner_apply, conj_trivial]
    have hs : MeasurableSet (G.cell k : Set Domain2D) := (G.cell k).isOpen.measurableSet
    have hae :
        (fun x ↦ testFn k r x * TauCeti.W1p.valueL (v : TauCeti.W1p volume P.Omega 2) x) =ᵐ[
          volume.restrict (P.Omega : Set Domain2D)]
        (G.cell k : Set Domain2D).indicator
          (fun x ↦ G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 *
            TauCeti.W1p.value (v : TauCeti.W1p volume P.Omega 2) x *
            S.eigenfunL2 k r x) := by
      filter_upwards [(hmemLp k r).coeFn_toLp] with x hx
      rw [hx]
      by_cases hxk : x ∈ (G.cell k : Set Domain2D)
      · simp only [Set.indicator_of_mem hxk, TauCeti.W1p.valueL_apply]
        ring
      · simp only [Set.indicator_of_notMem hxk, TauCeti.W1p.valueL_apply, zero_mul]
    rw [integral_congr_ae hae, MeasureTheory.integral_indicator hs,
      Measure.restrict_restrict hs, Set.inter_eq_left.mpr (G.hcell_le k)]
  have heq : (S.auxKernel : Set (H10 P.Omega)) =
      ⋂ (k : Fin G.numCoarse) (r : Fin (S.numModes k)),
        (fun v : H10 P.Omega ↦
          ⟪TauCeti.W1p.valueL (v : TauCeti.W1p volume P.Omega 2), testFn k r⟫_ℝ) ⁻¹' {0} := by
    ext v
    simp only [SetLike.mem_coe, S.mem_auxKernel_iff, mem_iInter, mem_preimage, mem_singleton_iff]
    simp_rw [hinner_eq]
    constructor
    · intro hv k r
      exact S.localSBilin_eigenfun_eq_zero_of_mem_auxKernel (S.mem_auxKernel_iff.mpr hv) k r
    · intro hall
      rw [S.globalProj_def]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [S.localProj_def]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [hall k r, zero_div, zero_smul]
  rw [heq]
  refine isClosed_iInter fun k ↦ isClosed_iInter fun r ↦ isClosed_singleton.preimage ?_
  exact (continuous_id.inner continuous_const).comp
    (TauCeti.W1p.valueL.continuous.comp continuous_subtype_val)

scoped instance completeSpace_auxKernel : CompleteSpace S.auxKernel :=
  S.isClosed_auxKernel.completeSpace_coe

section Galerkin

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-- Existence and uniqueness of the local multiscale basis function `ψ_{j,ms}^{(i)}` (3.4)
 via symmetric Galerkin projection onto `V_0(K_{i,m}) ∩ Ṽ`. -/
theorem existsUnique_isLocalMultiscaleBasis {i : Fin G.numCoarse} {j : Fin (S.numModes i)} {m : ℕ}
    (hfeas : ∃ ψ₀ ∈ P.zeroTraceSubmodule (G.oversample i m), S.IsPhiOrthogonal i j ψ₀) :
    ∃! ψ : H10 P.Omega, S.IsLocalMultiscaleBasis i j m ψ := by
  obtain ⟨ψ₀, hψ₀_mem, hψ₀_orth⟩ := hfeas
  have horth_0 := (S.isPhiOrthogonal_iff (i := i) (j := j) (ψ := ψ₀)).mp hψ₀_orth
  let W : Submodule ℝ (H10 P.Omega) := P.zeroTraceSubmodule (G.oversample i m) ⊓ S.auxKernel
  have hW_closed : IsClosed (W : Set (H10 P.Omega)) :=
    (P.isClosed_zeroTraceSubmodule (G.oversample i m)).inter S.isClosed_auxKernel
  have inst : CompleteSpace W := hW_closed.completeSpace_coe
  let p : H10 P.Omega := P.isCoercive_diffBilinL.galerkinProjector W ψ₀
  have hp_mem : p ∈ W := P.isCoercive_diffBilinL.galerkinProjector_mem W ψ₀
  let ψ : H10 P.Omega := ψ₀ - p
  have hψ_spec : S.IsLocalMultiscaleBasis i j m ψ := by
    refine ⟨sub_mem hψ₀_mem hp_mem.1,
      (S.isPhiOrthogonal_iff (i := i) (j := j) (ψ := ψ)).mpr ⟨?_, ?_⟩, ?_⟩
    · rw [value_h10_sub_mb, S.globalSBilin_sub_left, horth_0.1,
        S.globalSBilin_eigenfunL2_eq_localSBilin,
        S.localSBilin_eigenfun_eq_zero_of_mem_auxKernel hp_mem.2 i j, sub_zero]
    · intro i' j' hij'
      rw [value_h10_sub_mb, S.globalSBilin_sub_left, horth_0.2 i' j' hij',
        S.globalSBilin_eigenfunL2_eq_localSBilin,
        S.localSBilin_eigenfun_eq_zero_of_mem_auxKernel hp_mem.2 i' j', sub_zero]
    · intro φ hφ_mem hφ_orth
      let w : H10 P.Omega := ψ₀ - φ
      have hw_mem : w ∈ W :=
        ⟨sub_mem hψ₀_mem hφ_mem, S.sub_mem_auxKernel_of_isPhiOrthogonal hψ₀_orth hφ_orth⟩
      have hφ_eq : φ = ψ₀ - w := by
        simp only [w]
        abel
      have hbest := P.isCoercive_diffBilinL.apply_sub_galerkinProjector_self_le W
        (fun x y ↦ by
          simp only [P.diffBilinL_apply]
          exact P.diffBilin_comm x y) ψ₀ hw_mem
      simpa only [P.diffBilinL_apply, ψ, p, hφ_eq] using hbest
  exact ⟨ψ, hψ_spec, fun ψ' hψ' ↦ S.eq_of_isLocalMultiscaleBasis hψ' hψ_spec⟩

/-- Existence and uniqueness of the global multiscale basis function `ψ_j^{(i)}` (3.6)
 via symmetric Galerkin projection onto `Ṽ`. -/
theorem existsUnique_isGlobalMultiscaleBasis {i : Fin G.numCoarse} {j : Fin (S.numModes i)}
    (hfeas : ∃ ψ₀ : H10 P.Omega, S.IsPhiOrthogonal i j ψ₀) :
    ∃! ψ : H10 P.Omega, S.IsGlobalMultiscaleBasis i j ψ := by
  obtain ⟨ψ₀, hψ₀_orth⟩ := hfeas
  have horth_0 := (S.isPhiOrthogonal_iff (i := i) (j := j) (ψ := ψ₀)).mp hψ₀_orth
  let p : H10 P.Omega := P.isCoercive_diffBilinL.galerkinProjector S.auxKernel ψ₀
  have hp_mem : p ∈ S.auxKernel := P.isCoercive_diffBilinL.galerkinProjector_mem S.auxKernel ψ₀
  let ψ : H10 P.Omega := ψ₀ - p
  have hψ_spec : S.IsGlobalMultiscaleBasis i j ψ := by
    refine ⟨(S.isPhiOrthogonal_iff (i := i) (j := j) (ψ := ψ)).mpr ⟨?_, ?_⟩, ?_⟩
    · rw [value_h10_sub_mb, S.globalSBilin_sub_left, horth_0.1,
        S.globalSBilin_eigenfunL2_eq_localSBilin,
        S.localSBilin_eigenfun_eq_zero_of_mem_auxKernel hp_mem i j, sub_zero]
    · intro i' j' hij'
      rw [value_h10_sub_mb, S.globalSBilin_sub_left, horth_0.2 i' j' hij',
        S.globalSBilin_eigenfunL2_eq_localSBilin,
        S.localSBilin_eigenfun_eq_zero_of_mem_auxKernel hp_mem i' j', sub_zero]
    · intro φ hφ_orth
      let w : H10 P.Omega := ψ₀ - φ
      have hw_mem : w ∈ S.auxKernel := S.sub_mem_auxKernel_of_isPhiOrthogonal hψ₀_orth hφ_orth
      have hφ_eq : φ = ψ₀ - w := by
        simp only [w]
        abel
      have hbest := P.isCoercive_diffBilinL.apply_sub_galerkinProjector_self_le S.auxKernel
        (fun x y ↦ by
          simp only [P.diffBilinL_apply]
          exact P.diffBilin_comm x y) ψ₀ hw_mem
      simpa only [P.diffBilinL_apply, ψ, p, hφ_eq] using hbest
  exact ⟨ψ, hψ_spec, fun ψ' hψ' ↦ S.eq_of_isGlobalMultiscaleBasis hψ' hψ_spec⟩

/-- Multiscale finite element space `V_ms = span{ψ_{j,ms}^{(i)} | 1 ≤ j ≤ l_i, 1 ≤ i ≤ N}`
(Section 3). -/
def multiscaleSubmodule (ψ_ms : (i : Fin G.numCoarse) → Fin (S.numModes i) → H10 P.Omega) :
    Submodule ℝ (H10 P.Omega) :=
  Submodule.span ℝ (Set.range fun ij : Σ i : Fin G.numCoarse, Fin (S.numModes i) ↦ ψ_ms ij.1 ij.2)

/-- Global multiscale finite element space `V_glo = span{ψ_j^{(i)} | 1 ≤ j ≤ l_i, 1 ≤ i ≤ N}`
(Section 3). -/
def globalMultiscaleSubmodule (ψ_glo : (i : Fin G.numCoarse) → Fin (S.numModes i) → H10 P.Omega) :
    Submodule ℝ (H10 P.Omega) :=
  Submodule.span ℝ (Set.range fun ij : Σ i : Fin G.numCoarse, Fin (S.numModes i) ↦ ψ_glo ij.1 ij.2)

theorem multiscaleSubmodule_def
    (ψ_ms : (i : Fin G.numCoarse) → Fin (S.numModes i) → H10 P.Omega) :
    S.multiscaleSubmodule ψ_ms =
      Submodule.span ℝ
        (Set.range fun ij : Σ i : Fin G.numCoarse, Fin (S.numModes i) ↦ ψ_ms ij.1 ij.2) := by
  rfl

theorem globalMultiscaleSubmodule_def
    (ψ_glo : (i : Fin G.numCoarse) → Fin (S.numModes i) → H10 P.Omega) :
    S.globalMultiscaleSubmodule ψ_glo =
      Submodule.span ℝ
        (Set.range fun ij : Σ i : Fin G.numCoarse, Fin (S.numModes i) ↦ ψ_glo ij.1 ij.2) := by
  rfl

scoped instance finiteDimensional_multiscaleSubmodule
    (ψ_ms : (i : Fin G.numCoarse) → Fin (S.numModes i) → H10 P.Omega) :
    FiniteDimensional ℝ (S.multiscaleSubmodule ψ_ms) :=
  FiniteDimensional.span_of_finite ℝ (Set.toFinite _)

scoped instance completeSpace_multiscaleSubmodule
    (ψ_ms : (i : Fin G.numCoarse) → Fin (S.numModes i) → H10 P.Omega) :
    CompleteSpace (S.multiscaleSubmodule ψ_ms) := by
  have : IsUniformAddGroup (S.multiscaleSubmodule ψ_ms) :=
    (S.multiscaleSubmodule ψ_ms).toAddSubgroup.isUniformAddGroup
  exact FiniteDimensional.completeSpace ℝ (S.multiscaleSubmodule ψ_ms)

scoped instance finiteDimensional_globalMultiscaleSubmodule
    (ψ_glo : (i : Fin G.numCoarse) → Fin (S.numModes i) → H10 P.Omega) :
    FiniteDimensional ℝ (S.globalMultiscaleSubmodule ψ_glo) :=
  FiniteDimensional.span_of_finite ℝ (Set.toFinite _)

scoped instance completeSpace_globalMultiscaleSubmodule
    (ψ_glo : (i : Fin G.numCoarse) → Fin (S.numModes i) → H10 P.Omega) :
    CompleteSpace (S.globalMultiscaleSubmodule ψ_glo) := by
  have : IsUniformAddGroup (S.globalMultiscaleSubmodule ψ_glo) :=
    (S.globalMultiscaleSubmodule ψ_glo).toAddSubgroup.isUniformAddGroup
  exact FiniteDimensional.completeSpace ℝ (S.globalMultiscaleSubmodule ψ_glo)

/-- Multiscale Galerkin solution `u_ms ∈ V_ms` solving `A(u_ms, v) = (f, v)` for all `v ∈ V_ms`
(Section 3, eq. (3.5), ). -/
def multiscaleSolution (ψ_ms : (i : Fin G.numCoarse) → Fin (S.numModes i) → H10 P.Omega)
    (f : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.multiscaleSubmodule ψ_ms :=
  P.isCoercive_convDiffBilinL.galerkinSolution (S.multiscaleSubmodule ψ_ms) (P.rhsFunctional f)

/-- Variational identity `A(u_ms, v) = (f, v)` for all `v ∈ V_ms`. -/
theorem multiscaleSolution_spec (ψ_ms : (i : Fin G.numCoarse) → Fin (S.numModes i) → H10 P.Omega)
    (f : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D)))
    {v : H10 P.Omega} (hv : v ∈ S.multiscaleSubmodule ψ_ms) :
    P.convDiffBilin (S.multiscaleSolution ψ_ms f) v =
      ∫ x in P.Omega, f x * TauCeti.W1p.value (v : TauCeti.W1p volume P.Omega 2) x := by
  have h1 := P.convDiffBilinL_apply (S.multiscaleSolution ψ_ms f : H10 P.Omega) v
  have h2 := P.rhsFunctional_apply f v
  have h3 := P.isCoercive_convDiffBilinL.apply_galerkinSolution_eq
    (S.multiscaleSubmodule ψ_ms) (P.rhsFunctional f) hv
  exact h1.symm.trans (h3.trans h2)

/-- Galerkin orthogonality `A(u - u_ms, v) = 0` for all `v ∈ V_ms`. -/
theorem convDiffBilin_sub_multiscaleSolution_eq_zero
    (ψ_ms : (i : Fin G.numCoarse) → Fin (S.numModes i) → H10 P.Omega)
    (f : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D)))
    {v : H10 P.Omega} (hv : v ∈ S.multiscaleSubmodule ψ_ms) :
    P.convDiffBilin (P.weakSolution f - S.multiscaleSolution ψ_ms f) v = 0 := by
  let u : H10 P.Omega := P.weakSolution f
  let ums : H10 P.Omega := (S.multiscaleSolution ψ_ms f : H10 P.Omega)
  change P.convDiffBilin (u - ums) v = 0
  rw [P.convDiffBilin_sub_left u ums v, P.weakSolution_spec f v,
    S.multiscaleSolution_spec ψ_ms f hv, sub_self]

/-- Global multiscale energy projection `ũ ∈ V_glo` solving `a(ũ, v) = a(u, v)` for all `v ∈ V_glo`
(Section 3, eq. (3.7), ). -/
def energyProjection (ψ_glo : (i : Fin G.numCoarse) → Fin (S.numModes i) → H10 P.Omega)
    (u : H10 P.Omega) : H10 P.Omega :=
  P.isCoercive_diffBilinL.galerkinProjector (S.globalMultiscaleSubmodule ψ_glo) u

theorem energyProjection_mem (ψ_glo : (i : Fin G.numCoarse) → Fin (S.numModes i) → H10 P.Omega)
    (u : H10 P.Omega) :
    S.energyProjection ψ_glo u ∈ S.globalMultiscaleSubmodule ψ_glo :=
  P.isCoercive_diffBilinL.galerkinProjector_mem (S.globalMultiscaleSubmodule ψ_glo) u

/-- Variational identity `a(ũ, v) = a(u, v)` for all `v ∈ V_glo`. -/
theorem energyProjection_spec (ψ_glo : (i : Fin G.numCoarse) → Fin (S.numModes i) → H10 P.Omega)
    (u : H10 P.Omega) {v : H10 P.Omega} (hv : v ∈ S.globalMultiscaleSubmodule ψ_glo) :
    P.diffBilin (S.energyProjection ψ_glo u) v = P.diffBilin u v :=
  (P.diffBilinL_apply (S.energyProjection ψ_glo u) v).symm.trans
    ((P.isCoercive_diffBilinL.apply_galerkinProjector_eq
      (S.globalMultiscaleSubmodule ψ_glo) u hv).trans
      (P.diffBilinL_apply u v))

theorem eq_energyProjection (ψ_glo : (i : Fin G.numCoarse) → Fin (S.numModes i) → H10 P.Omega)
    (u : H10 P.Omega) {v₀ : H10 P.Omega} (hv₀ : v₀ ∈ S.globalMultiscaleSubmodule ψ_glo)
    (horth : ∀ w ∈ S.globalMultiscaleSubmodule ψ_glo, P.diffBilin v₀ w = P.diffBilin u w) :
    S.energyProjection ψ_glo u = v₀ :=
  (P.isCoercive_diffBilinL.eq_galerkinProjector
    (S.globalMultiscaleSubmodule ψ_glo) hv₀ fun w hw ↦
      (P.diffBilinL_apply v₀ w).trans ((horth w hw).trans (P.diffBilinL_apply u w).symm)).symm

end Galerkin

/-- Orthogonality `a(u - ũ, v) = 0` for all `v ∈ V_glo`. -/
theorem diffBilin_sub_energyProjection_eq_zero
    (ψ_glo : (i : Fin G.numCoarse) → Fin (S.numModes i) → H10 P.Omega)
    (u : H10 P.Omega) {v : H10 P.Omega} (hv : v ∈ S.globalMultiscaleSubmodule ψ_glo) :
    P.diffBilin (u - S.energyProjection ψ_glo u) v = 0 := by
  let ut : H10 P.Omega := S.energyProjection ψ_glo u
  change P.diffBilin (u - ut) v = 0
  rw [P.diffBilin_sub_left u ut v, S.energyProjection_spec ψ_glo u hv, sub_self]

/-- `a`-orthogonality `V_glo ⊥_a Ṽ`: `a(v, w) = 0` for all `v ∈ V_glo` and `w ∈ Ṽ`. -/
theorem diffBilin_eq_zero_of_mem_globalMultiscaleSubmodule
    {ψ_glo : (i : Fin G.numCoarse) → Fin (S.numModes i) → H10 P.Omega}
    (hψ_glo : ∀ i j, S.IsGlobalMultiscaleBasis i j (ψ_glo i j))
    {v : H10 P.Omega} (hv : v ∈ S.globalMultiscaleSubmodule ψ_glo)
    {w : H10 P.Omega} (hw : w ∈ S.auxKernel) :
    P.diffBilin v w = 0 := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨⟨i, j⟩, rfl⟩
    exact S.diffBilin_eq_zero_of_isGlobalMultiscaleBasis (hψ_glo i j) hw
  | zero =>
    exact P.diffBilin_zero_left w
  | add x y _ _ ihx ihy =>
    rw [P.diffBilin_add_left x y w, ihx, ihy, add_zero]
  | smul c x _ ihx =>
    rw [P.diffBilin_smul_left c x w, ihx, mul_zero]

private theorem globalSBilin_zero_left
    (w : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.globalSBilin 0 w = 0 := by
  rw [S.globalSBilin_def]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [S.localSBilin_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (G.hcell_le m)
    (Lp.coeFn_zero ℝ 2 (volume.restrict (P.Omega : Set Domain2D)))] with z hz
  rw [hz, Pi.zero_apply, mul_zero, zero_mul]

private theorem globalSBilin_double_sum_eigenfun
    {ψ_glo : (i : Fin G.numCoarse) → Fin (S.numModes i) → H10 P.Omega}
    (hψ_glo : ∀ i j, S.IsGlobalMultiscaleBasis i j (ψ_glo i j))
    (c : (i : Fin G.numCoarse) → Fin (S.numModes i) → ℝ)
    (k : Fin G.numCoarse) (r : Fin (S.numModes k)) :
    S.globalSBilin
      (TauCeti.W1p.value
        ((∑ i : Fin G.numCoarse, ∑ j : Fin (S.numModes i), c i j • ψ_glo i j : H10 P.Omega) :
          TauCeti.W1p volume P.Omega 2))
      (S.eigenfunL2 k r) = c k r := by
  let e (i : Fin G.numCoarse) (j : Fin (S.numModes i)) :
      Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D)) :=
    TauCeti.W1p.value (ψ_glo i j : TauCeti.W1p volume P.Omega 2)
  have hcoe :
      TauCeti.W1p.value
        ((∑ i : Fin G.numCoarse, ∑ j : Fin (S.numModes i), c i j • ψ_glo i j : H10 P.Omega) :
          TauCeti.W1p volume P.Omega 2) =
      ∑ i : Fin G.numCoarse, ∑ j : Fin (S.numModes i), c i j • e i j := by
    rw [value_h10_sum_mb]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [value_h10_sum_mb]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [value_h10_smul_mb]
  rw [hcoe]
  have hsum1 : ∀ x : Fin G.numCoarse,
      S.globalSBilin (∑ y : Fin (S.numModes x), c x y • e x y) (S.eigenfunL2 k r) =
      ∑ y : Fin (S.numModes x), c x y * S.globalSBilin (e x y) (S.eigenfunL2 k r) := by
    intro x
    induction (Finset.univ : Finset (Fin (S.numModes x))) using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact S.globalSBilin_zero_left _
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, S.globalSBilin_add_left, S.globalSBilin_smul_left, ih,
        Finset.sum_insert ha]
  have hadd_outer : S.globalSBilin
      (∑ x : Fin G.numCoarse, ∑ y : Fin (S.numModes x), c x y • e x y)
      (S.eigenfunL2 k r) =
      ∑ x : Fin G.numCoarse,
        S.globalSBilin (∑ y : Fin (S.numModes x), c x y • e x y) (S.eigenfunL2 k r) := by
    induction (Finset.univ : Finset (Fin G.numCoarse)) using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact S.globalSBilin_zero_left _
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, S.globalSBilin_add_left, ih, Finset.sum_insert ha]
  rw [hadd_outer, Finset.sum_eq_single k]
  · rw [hsum1 k, Finset.sum_eq_single r]
    · have h1 : S.globalSBilin (e k r) (S.eigenfunL2 k r) = 1 :=
        ((S.isPhiOrthogonal_iff (i := k) (j := r) (ψ := ψ_glo k r)).mp (hψ_glo k r).1).1
      rw [h1, mul_one]
    · intro y _ hyr
      have hne : (⟨k, r⟩ : Σ i, Fin (S.numModes i)) ≠ ⟨k, y⟩ := by
        intro h
        exact hyr (eq_of_heq (Sigma.mk.inj_iff.mp h).2).symm
      have h2 : S.globalSBilin (e k y) (S.eigenfunL2 k r) = 0 :=
        ((S.isPhiOrthogonal_iff (i := k) (j := y) (ψ := ψ_glo k y)).mp
          (hψ_glo k y).1).2 k r hne
      rw [h2, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ r) hmem
  · intro x _ hxk
    rw [hsum1 x]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    have hne : (⟨k, r⟩ : Σ i, Fin (S.numModes i)) ≠ ⟨x, y⟩ := by
      intro h
      exact hxk (congrArg Sigma.fst h).symm
    have h2 : S.globalSBilin (e x y) (S.eigenfunL2 k r) = 0 :=
      ((S.isPhiOrthogonal_iff (i := x) (j := y) (ψ := ψ_glo x y)).mp
        (hψ_glo x y).1).2 k r hne
    rw [h2, mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ k) hmem

/-- Explicit global multiscale basis expansion `∑_{i,j} s_i(u, φ_j^{(i)}) ψ_j^{(i)}`
(Section 3, eq. (3.7)). -/
def globalBasisExpansion
    (ψ_glo : (i : Fin G.numCoarse) → Fin (S.numModes i) → H10 P.Omega)
    (u : H10 P.Omega) : H10 P.Omega :=
  ∑ i : Fin G.numCoarse, ∑ j : Fin (S.numModes i),
    S.localSBilin i (TauCeti.W1p.value (u : TauCeti.W1p volume P.Omega 2))
      (S.eigenfunL2 i j) • ψ_glo i j

theorem globalBasisExpansion_def
    (ψ_glo : (i : Fin G.numCoarse) → Fin (S.numModes i) → H10 P.Omega)
    (u : H10 P.Omega) :
    S.globalBasisExpansion ψ_glo u =
      ∑ i : Fin G.numCoarse, ∑ j : Fin (S.numModes i),
        S.localSBilin i (TauCeti.W1p.value (u : TauCeti.W1p volume P.Omega 2))
          (S.eigenfunL2 i j) • ψ_glo i j := by
  rw [globalBasisExpansion]

theorem globalBasisExpansion_mem
    (ψ_glo : (i : Fin G.numCoarse) → Fin (S.numModes i) → H10 P.Omega)
    (u : H10 P.Omega) :
    S.globalBasisExpansion ψ_glo u ∈ S.globalMultiscaleSubmodule ψ_glo := by
  rw [S.globalBasisExpansion_def]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨⟨i, j⟩, rfl⟩

/-- Residual `u - ∑_{i,j} s_i(u, φ_j^{(i)}) ψ_j^{(i)}` lies in `Ṽ` (Section 3, eq. (3.7)). -/
theorem sub_globalBasisExpansion_mem_auxKernel
    {ψ_glo : (i : Fin G.numCoarse) → Fin (S.numModes i) → H10 P.Omega}
    (hψ_glo : ∀ i j, S.IsGlobalMultiscaleBasis i j (ψ_glo i j))
    (u : H10 P.Omega) :
    u - S.globalBasisExpansion ψ_glo u ∈ S.auxKernel := by
  have horth : ∀ (k : Fin G.numCoarse) (r : Fin (S.numModes k)),
      S.localSBilin k
        (TauCeti.W1p.value
          ((u - S.globalBasisExpansion ψ_glo u : H10 P.Omega) : TauCeti.W1p volume P.Omega 2))
        (S.eigenfunL2 k r) = 0 := by
    intro k r
    rw [value_h10_sub_mb, S.localSBilin_sub_left,
      ← S.globalSBilin_eigenfunL2_eq_localSBilin k r
        (TauCeti.W1p.value
          ((S.globalBasisExpansion ψ_glo u : H10 P.Omega) : TauCeti.W1p volume P.Omega 2)),
      S.globalBasisExpansion_def, S.globalSBilin_double_sum_eigenfun hψ_glo _ k r, sub_self]
  rw [S.mem_auxKernel_iff, S.globalProj_def]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [S.localProj_def]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [horth k r, zero_div, zero_smul]

/-- Explicit global basis expansion of `ũ` (Section 3, eq. (3.7)). -/
theorem energyProjection_eq_globalBasisExpansion
    {ψ_glo : (i : Fin G.numCoarse) → Fin (S.numModes i) → H10 P.Omega}
    (hψ_glo : ∀ i j, S.IsGlobalMultiscaleBasis i j (ψ_glo i j))
    (u : H10 P.Omega) :
    S.energyProjection ψ_glo u = S.globalBasisExpansion ψ_glo u := by
  refine S.eq_energyProjection ψ_glo u (S.globalBasisExpansion_mem ψ_glo u) fun w hw ↦ ?_
  have horth : P.diffBilin w (u - S.globalBasisExpansion ψ_glo u) = 0 :=
    S.diffBilin_eq_zero_of_mem_globalMultiscaleSubmodule hψ_glo hw
      (S.sub_globalBasisExpansion_mem_auxKernel hψ_glo u)
  rw [P.diffBilin_sub_right w u (S.globalBasisExpansion ψ_glo u)] at horth
  have hcomm1 := P.diffBilin_comm (S.globalBasisExpansion ψ_glo u) w
  have hcomm2 := P.diffBilin_comm u w
  linarith

/-- Corollary: `u - ũ ∈ Ṽ` (Section 3, eq. (3.7) and Section 4, Lemma 4.1). -/
theorem sub_energyProjection_mem_auxKernel
    {ψ_glo : (i : Fin G.numCoarse) → Fin (S.numModes i) → H10 P.Omega}
    (hψ_glo : ∀ i j, S.IsGlobalMultiscaleBasis i j (ψ_glo i j))
    (u : H10 P.Omega) :
    u - S.energyProjection ψ_glo u ∈ S.auxKernel := by
  rw [S.energyProjection_eq_globalBasisExpansion hψ_glo u]
  exact S.sub_globalBasisExpansion_mem_auxKernel hψ_glo u

end LocalSpectralSystem

end Papers.arxiv_2203_16035
