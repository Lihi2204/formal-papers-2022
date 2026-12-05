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

public import Papers.arxiv_2203_16035.DecaySteps

/-!
# Decay Factor, Localized Lifting Witness, and Local Energy Cauchy–Schwarz

This module defines the exponential decay factor `E(k)` and establishes the localized cell lifting
witness `φ̃` and cell-wise energy Cauchy–Schwarz estimates used in the Caccioppoli iteration of
Lemma 4.3 in Lina Zhao and Eric Chung, "Constraint energy minimizing
generalized multiscale finite element method for convection diffusion equation"
(`arXiv:2203.16035`).

## Main declarations

* `Papers.arxiv_2203_16035.LocalSpectralSystem.decayFactor`: exponential decay factor
  `E(k) = 12 D² (1 + Λ⁻¹) (1 + Λ^{1/2} / (2 D^{1/2}))^{1 - k}`.
* `Papers.arxiv_2203_16035.LocalSpectralSystem.exists_phiTilde_witness`: localized lifting
  `φ̃ ∈ V_0(K_i)` orthogonal to `Φ_off` with `‖φ̃‖_a² ≤ D ‖φ_j^{(i)}‖_{s(K_i)}²`.
* `Papers.arxiv_2203_16035.LocalSpectralSystem.abs_localABilin_le_sqrt_mul_sqrt`: local cell
  Cauchy–Schwarz inequality `|a_m(u, v)| ≤ a_m(u, u)^{1/2} a_m(v, v)^{1/2}`.

## Source correspondence

* `paper2.tex`:
  * Section 4, Lemma 4.3: `LocalSpectralSystem.decayFactor`,
    `LocalSpectralSystem.exists_phiTilde_witness`,
    `LocalSpectralSystem.abs_localABilin_le_sqrt_mul_sqrt`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2203_16035

open MeasureTheory Set TopologicalSpace
open scoped Distributions Gradient InnerProductSpace Matrix

namespace LocalSpectralSystem

variable {P : ConvectionDiffusionPDE} {G : CoarseMeshHierarchy P} (S : LocalSpectralSystem P G)

/-- Exponential decay factor `E(k) = 12 D² (1 + Λ⁻¹) (1 + Λ^{1/2} / (2 D^{1/2}))^{1 - k}`
governing the oversampling error `‖ψ_j^{(i)} - ψ_{j,ms}^{(i)}‖_a²` for `k ≥ 2` (Lemma 4.3). -/
def decayFactor (k : ℕ) : ℝ :=
  12 * S.rightInverseConst ^ 2 * (1 + S.spectralGap⁻¹) *
    (1 + Real.sqrt S.spectralGap / (2 * Real.sqrt S.rightInverseConst)) ^ (1 - (k : ℤ))

theorem decayFactor_def (k : ℕ) :
    S.decayFactor k =
      12 * S.rightInverseConst ^ 2 * (1 + S.spectralGap⁻¹) *
        (1 + Real.sqrt S.spectralGap / (2 * Real.sqrt S.rightInverseConst)) ^
          (1 - (k : ℤ)) := by rfl

theorem decayFactor_nonneg (k : ℕ) : 0 ≤ S.decayFactor k := by
  dsimp only [decayFactor]
  have hD := S.rightInverseConst_pos
  have hL := S.hspectralGap_pos
  have hbase : 0 ≤ 1 + Real.sqrt S.spectralGap / (2 * Real.sqrt S.rightInverseConst) := by
    positivity
  have hpow : 0 ≤
      (1 + Real.sqrt S.spectralGap / (2 * Real.sqrt S.rightInverseConst)) ^ (1 - (k : ℤ)) :=
    zpow_nonneg hbase _
  positivity

private theorem value_h10_smul_step (c : ℝ) (u : H10 P.Omega) :
    TauCeti.W1p.value ((c • u : H10 P.Omega) : TauCeti.W1p volume P.Omega 2) =
      c • TauCeti.W1p.value (u : TauCeti.W1p volume P.Omega 2) := by
  rw [SetLike.val_smul]
  simpa only [← TauCeti.W1p.valueL_apply] using
    map_smul (TauCeti.W1p.valueL (mu := volume) (Omega := P.Omega) (p := 2))
      c (u : TauCeti.W1p volume P.Omega 2)

private theorem localSBilin_sum_left {ι : Type*} (s : Finset ι)
    (a : Fin G.numCoarse) (f : ι → Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D)))
    (w : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.localSBilin a (∑ r ∈ s, f r) w = ∑ r ∈ s, S.localSBilin a (f r) w := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, S.localSBilin_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (G.hcell_le a)
      (Lp.coeFn_zero ℝ 2 (volume.restrict (P.Omega : Set Domain2D)))] with z hz
    rw [hz, Pi.zero_apply, mul_zero, zero_mul]
  | @insert x u ha ih =>
    rw [Finset.sum_insert ha, S.localSBilin_add_left, ih, Finset.sum_insert ha]

theorem localSBilin_localProj_eq
    (a : Fin G.numCoarse) (w : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D)))
    (s : Fin (S.numModes a)) :
    S.localSBilin a (S.localProj a w) (S.eigenfunL2 a s) =
      S.localSBilin a w (S.eigenfunL2 a s) := by
  rw [S.localProj_def, localSBilin_sum_left]
  rw [Finset.sum_eq_single s]
  · rw [S.localSBilin_smul_left]
    have hpos : 0 < S.localSBilin a (S.eigenfunL2 a s) (S.eigenfunL2 a s) := by
      rw [S.localSBilin_eigenfunL2_eigenfunL2]
      simpa only [sq, mul_assoc] using S.heigenfun_norm_pos a s
    exact div_mul_cancel₀ _ hpos.ne'
  · intro r _ hrs
    rw [S.localSBilin_smul_left]
    have horth : S.localSBilin a (S.eigenfunL2 a r) (S.eigenfunL2 a s) = 0 := by
      rw [S.localSBilin_eigenfunL2_eigenfunL2]
      simpa only [mul_assoc] using S.heigenfun_orth a hrs
    rw [horth, mul_zero]
  · intro hm
    exact absurd (Finset.mem_univ s) hm

theorem localProj_globalProj
    (i : Fin G.numCoarse) (w : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.localProj i (S.globalProj w) = S.localProj i w := by
  rw [S.localProj_def i (S.globalProj w), S.localProj_def i w]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 2
  rw [S.globalProj_def, localSBilin_sum_left, Finset.sum_eq_single i]
  · exact localSBilin_localProj_eq S i w s
  · intro r _ hri
    rw [S.localProj_def, localSBilin_sum_left]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [S.localSBilin_smul_left]
    have horth : S.localSBilin i (S.eigenfunL2 r t) (S.eigenfunL2 i s) = 0 := by
      rw [S.localSBilin_def]
      refine integral_eq_zero_of_ae ?_
      have hdisj := G.hcell_disjoint hri.symm
      filter_upwards [ae_restrict_mem (G.cell i).isOpen.measurableSet,
        ae_restrict_of_ae_restrict_of_subset (G.hcell_le i)
          (S.eigenfunL2_ae_eq_zero_of_notMem r t)] with z hzi hz0
      rw [hz0 (Set.disjoint_left.mp hdisj hzi), mul_zero, zero_mul, Pi.zero_apply]
    rw [horth, mul_zero]
  · intro hm; exact absurd (Finset.mem_univ i) hm

private theorem localProj_eigenfun_self
    (i : Fin G.numCoarse) (j : Fin (S.numModes i)) :
    S.localProj i (S.eigenfunL2 i j) = S.eigenfunL2 i j := by
  rw [S.localProj_def, Finset.sum_eq_single j]
  · have hpos : 0 < S.localSBilin i (S.eigenfunL2 i j) (S.eigenfunL2 i j) := by
      rw [S.localSBilin_eigenfunL2_eigenfunL2]
      simpa only [sq, mul_assoc] using S.heigenfun_norm_pos i j
    rw [div_self hpos.ne', one_smul]
  · intro j' _ hj'j
    have horth : S.localSBilin i (S.eigenfunL2 i j) (S.eigenfunL2 i j') = 0 := by
      rw [S.localSBilin_eigenfunL2_eigenfunL2]
      simpa only [mul_assoc] using S.heigenfun_orth i hj'j.symm
    rw [horth, zero_div, zero_smul]
  · intro hm
    exact absurd (Finset.mem_univ j) hm

private theorem localProj_eigenfun_of_ne
    (i r : Fin G.numCoarse) (j : Fin (S.numModes i)) (hri : r ≠ i) :
    S.localProj r (S.eigenfunL2 i j) = 0 := by
  rw [S.localProj_def]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  have horth : S.localSBilin r (S.eigenfunL2 i j) (S.eigenfunL2 r s) = 0 := by
    rw [S.localSBilin_def]
    refine integral_eq_zero_of_ae ?_
    have hdisj := G.hcell_disjoint hri
    filter_upwards [ae_restrict_mem (G.cell r).isOpen.measurableSet,
      ae_restrict_of_ae_restrict_of_subset (G.hcell_le r)
        (S.eigenfunL2_ae_eq_zero_of_notMem i j)] with x hxr hx0
    rw [hx0 (Set.disjoint_left.mp hdisj hxr), mul_zero, zero_mul, Pi.zero_apply]
  rw [horth, zero_div, zero_smul]

private theorem rightInverse_eigenfun_mem_zeroTraceSubmodule
    (i : Fin G.numCoarse) (j : Fin (S.numModes i)) {v : H10 P.Omega}
    (hv_zero : ∀ r : Fin G.numCoarse,
      S.localProj r (S.eigenfunL2 i j) = 0 →
        ∀ᵐ x ∂volume.restrict (G.cell r),
          TauCeti.W1p.value (v : TauCeti.W1p volume P.Omega 2) x = 0) :
    v ∈ P.zeroTraceSubmodule (G.cell i) := by
  rw [P.mem_zeroTraceSubmodule_iff]
  have hall_other : ∀ᵐ x ∂volume.restrict (P.Omega : Set Domain2D),
      ∀ r ∈ (Finset.univ.erase i : Finset (Fin G.numCoarse)),
        x ∈ (G.cell r : Set Domain2D) →
          TauCeti.W1p.value (v : TauCeti.W1p volume P.Omega 2) x = 0 := by
    rw [Filter.eventually_all_finset]
    intro r hr
    have hzr := hv_zero r (localProj_eigenfun_of_ne S i r j (Finset.ne_of_mem_erase hr))
    rw [ae_restrict_iff' (G.cell r).isOpen.measurableSet] at hzr
    exact ae_restrict_of_ae hzr
  have hnot_null : ∀ᵐ x ∂volume.restrict (P.Omega : Set Domain2D),
      x ∉ (P.Omega : Set Domain2D) \ ⋃ r : Fin G.numCoarse, (G.cell r : Set Domain2D) := by
    rw [ae_restrict_iff' P.Omega.isOpen.measurableSet, ae_iff]
    simp only [Classical.not_imp, not_not]
    exact measure_mono_null (fun x hx ↦ hx.2) G.hcell_cover
  filter_upwards [ae_restrict_mem P.Omega.isOpen.measurableSet, hall_other, hnot_null] with
    x hxO hoth hnn hxi
  by_cases hex : ∃ r : Fin G.numCoarse, x ∈ (G.cell r : Set Domain2D)
  · rcases hex with ⟨r, hxr⟩
    have hri : r ≠ i := fun h ↦ hxi (h ▸ hxr)
    exact hoth r (Finset.mem_erase.mpr ⟨hri, Finset.mem_univ r⟩) hxr
  · exact absurd ⟨hxO, by simpa only [Set.mem_iUnion, not_exists] using hex⟩ hnn

theorem exists_phiTilde_witness (i : Fin G.numCoarse) (j : Fin (S.numModes i)) :
    ∃ φ_tilde : H10 P.Omega,
      φ_tilde ∈ P.zeroTraceSubmodule (G.cell i) ∧
      S.IsPhiOrthogonal i j φ_tilde ∧
      P.energyNorm φ_tilde ^ 2 ≤
        S.rightInverseConst * (S.localSBilin i (S.eigenfunL2 i j) (S.eigenfunL2 i j))⁻¹ := by
  obtain ⟨v, hv_proj, hv_energy, hv_zero⟩ :=
    S.exists_rightInverse_globalProj (S.eigenfunL2 i j)
  have hpi_i := localProj_eigenfun_self S i j
  have hv_cell := rightInverse_eigenfun_mem_zeroTraceSubmodule S i j hv_zero
  have hgp_eig : S.globalProj (S.eigenfunL2 i j) = S.eigenfunL2 i j := by
    rw [S.globalProj_def, Finset.sum_eq_single i]
    · exact hpi_i
    · intro r _ hri; exact localProj_eigenfun_of_ne S i r j hri
    · intro hm; exact absurd (Finset.mem_univ i) hm
  have hproj_i :
      S.localProj i (TauCeti.W1p.value (v : TauCeti.W1p volume P.Omega 2)) =
        S.eigenfunL2 i j := by
    have hloc := congrArg (S.localProj i) (hv_proj.trans hgp_eig)
    exact (localProj_globalProj S i _).symm.trans (hloc.trans hpi_i)
  have horth_i : ∀ s : Fin (S.numModes i),
      S.localSBilin i (TauCeti.W1p.value (v : TauCeti.W1p volume P.Omega 2)) (S.eigenfunL2 i s) =
        S.localSBilin i (S.eigenfunL2 i j) (S.eigenfunL2 i s) := by
    intro s
    have h0 := congrArg (fun z ↦ S.localSBilin i z (S.eigenfunL2 i s)) hproj_i
    exact (localSBilin_localProj_eq S i _ s).symm.trans h0
  let normSq : ℝ := S.localSBilin i (S.eigenfunL2 i j) (S.eigenfunL2 i j)
  have hnorm_pos : 0 < normSq := by
    dsimp only [normSq]
    rw [S.localSBilin_eigenfunL2_eigenfunL2]
    simpa only [sq, mul_assoc] using S.heigenfun_norm_pos i j
  have hv_orth : S.IsPhiOrthogonal i j (normSq⁻¹ • v) := by
    refine (S.isPhiOrthogonal_iff (i := i) (j := j) (ψ := normSq⁻¹ • v)).mpr ⟨?_, ?_⟩
    · rw [value_h10_smul_step, S.globalSBilin_smul_left,
        S.globalSBilin_eigenfunL2_eq_localSBilin, horth_i j]
      exact inv_mul_cancel₀ hnorm_pos.ne'
    · intro r s hrs
      rw [value_h10_smul_step, S.globalSBilin_smul_left]
      by_cases hri : r = i
      · subst hri
        have hsj : s ≠ j := fun h ↦ hrs (congrArg (Sigma.mk r) h)
        rw [S.globalSBilin_eigenfunL2_eq_localSBilin, horth_i s,
          S.localSBilin_eigenfunL2_eigenfunL2]
        have horth : (∫ x in G.cell r, G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 *
            TauCeti.W1p.value (S.eigenfun r j) x *
            TauCeti.W1p.value (S.eigenfun r s) x) = 0 := by
          simpa only [mul_assoc] using S.heigenfun_orth r hsj.symm
        rw [horth, mul_zero]
      · rw [S.globalSBilin_eigenfunL2_eq_localSBilin, S.localSBilin_eigenfunL2_eq_right]
        have hzero_int : (∫ x in G.cell r, G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 *
            TauCeti.W1p.value (v : TauCeti.W1p volume P.Omega 2) x *
            TauCeti.W1p.value (S.eigenfun r s) x) = 0 := by
          refine integral_eq_zero_of_ae ?_
          have hdisj := G.hcell_disjoint (Ne.symm hri)
          rw [P.mem_zeroTraceSubmodule_iff] at hv_cell
          filter_upwards [ae_restrict_mem (G.cell r).isOpen.measurableSet,
            ae_restrict_of_ae_restrict_of_subset (G.hcell_le r) hv_cell] with x hxr hvx
          rw [hvx (Set.disjoint_right.mp hdisj hxr), mul_zero, zero_mul, Pi.zero_apply]
        rw [hzero_int, mul_zero]
  have hs_eig : S.sNorm (S.globalProj (S.eigenfunL2 i j)) ^ 2 = normSq := by
    dsimp only [normSq]
    rw [hgp_eig, S.sNorm_sq, S.globalSBilin_def, Finset.sum_eq_single i]
    · intro r _ hri
      rw [S.localSBilin_def]
      refine integral_eq_zero_of_ae ?_
      have hdisj := G.hcell_disjoint hri
      filter_upwards [ae_restrict_mem (G.cell r).isOpen.measurableSet,
        ae_restrict_of_ae_restrict_of_subset (G.hcell_le r)
          (S.eigenfunL2_ae_eq_zero_of_notMem i j)] with x hxr hx0
      rw [hx0 (Set.disjoint_left.mp hdisj hxr), mul_zero, Pi.zero_apply]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  refine ⟨normSq⁻¹ • v, Submodule.smul_mem _ _ hv_cell, hv_orth, ?_⟩
  rw [P.energyNorm_smul, mul_pow, sq_abs]
  calc
    (normSq⁻¹) ^ 2 * P.energyNorm v ^ 2 ≤
        (normSq⁻¹) ^ 2 * (S.rightInverseConst * normSq) := by
      rw [← hs_eig]
      exact mul_le_mul_of_nonneg_left hv_energy (sq_nonneg _)
    _ = S.rightInverseConst * (normSq⁻¹ * normSq) * normSq⁻¹ := by ring
    _ = S.rightInverseConst * normSq⁻¹ := by rw [inv_mul_cancel₀ hnorm_pos.ne', mul_one]

theorem diffBilin_eq_zero_of_cell_disjoint
    (S : LocalSpectralSystem P G)
    {i : Fin G.numCoarse} {u v : H10 P.Omega}
    (hu : u ∈ P.zeroTraceSubmodule (G.cell i))
    (hv : ∀ᵐ x ∂volume.restrict (G.cell i),
      TauCeti.W1p.value (v : TauCeti.W1p volume P.Omega 2) x = 0) :
    P.diffBilin u v = 0 := by
  have hgv0 := TauCeti.W1p.gradient_ae_eq_zero_of_value_ae_eq_zero (G.hcell_le i) hv
  rw [P.mem_zeroTraceSubmodule_iff] at hu
  rw [diffBilin_eq_sum_localABilin (G := G), Finset.sum_eq_single i]
  · rw [S.localABilin_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hgv0] with x hx
    simp [hx]
  · intro m _ hmi
    have hdisj := G.hcell_disjoint hmi
    have hu_m : ∀ᵐ x ∂volume.restrict (G.cell m),
        TauCeti.W1p.value (u : TauCeti.W1p volume P.Omega 2) x = 0 := by
      filter_upwards [ae_restrict_mem (G.cell m).isOpen.measurableSet,
        ae_restrict_of_ae_restrict_of_subset (G.hcell_le m) hu] with x hxm hx0
      exact hx0 (Set.disjoint_left.mp hdisj hxm)
    have hgu0 := TauCeti.W1p.gradient_ae_eq_zero_of_value_ae_eq_zero (G.hcell_le m) hu_m
    rw [S.localABilin_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hgu0] with x hx
    simp [hx]
  · intro hm; exact absurd (Finset.mem_univ i) hm

theorem sq_integral_mul_le_cell {m : Fin G.numCoarse} {A B : Domain2D → ℝ}
    (hA : Integrable (fun x ↦ A x ^ 2) (volume.restrict (G.cell m)))
    (hB : Integrable (fun x ↦ B x ^ 2) (volume.restrict (G.cell m)))
    (hAB : Integrable (fun x ↦ A x * B x) (volume.restrict (G.cell m))) :
    (∫ x in G.cell m, A x * B x) ^ 2 ≤
      (∫ x in G.cell m, A x ^ 2) * (∫ x in G.cell m, B x ^ 2) := by
  have hquad : ∀ t : ℝ,
      0 ≤ (∫ x in G.cell m, A x ^ 2) +
        2 * t * (∫ x in G.cell m, A x * B x) +
        t ^ 2 * (∫ x in G.cell m, B x ^ 2) := by
    intro t
    have hint : (∫ x in G.cell m, (A x + t * B x) ^ 2) =
        (∫ x in G.cell m, A x ^ 2) +
          2 * t * (∫ x in G.cell m, A x * B x) +
          t ^ 2 * (∫ x in G.cell m, B x ^ 2) := by
      calc
        (∫ x in G.cell m, (A x + t * B x) ^ 2) =
            ∫ x in G.cell m, (A x ^ 2 + 2 * t * (A x * B x)) + t ^ 2 * B x ^ 2 := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          ring
        _ = (∫ x in G.cell m, (A x ^ 2 + 2 * t * (A x * B x))) +
              (∫ x in G.cell m, t ^ 2 * B x ^ 2) :=
          integral_add (hA.add (hAB.const_mul (2 * t))) (hB.const_mul (t ^ 2))
        _ = (∫ x in G.cell m, A x ^ 2) + 2 * t * (∫ x in G.cell m, A x * B x) +
              t ^ 2 * (∫ x in G.cell m, B x ^ 2) := by
          rw [integral_add hA (hAB.const_mul (2 * t)), integral_const_mul, integral_const_mul]
    rw [← hint]
    exact integral_nonneg fun x ↦ sq_nonneg _
  by_cases hB0 : (∫ x in G.cell m, B x ^ 2) = 0
  · by_contra hne
    push Not at hne
    have hAB0 : (∫ x in G.cell m, A x * B x) ≠ 0 := by
      intro h0
      rw [h0, sq, zero_mul, hB0, mul_zero] at hne
      exact lt_irrefl 0 hne
    have hneg := hquad (-((∫ x in G.cell m, A x ^ 2) + 1) / (2 * (∫ x in G.cell m, A x * B x)))
    rw [hB0, mul_zero, add_zero] at hneg
    have halg : (∫ x in G.cell m, A x ^ 2) +
        2 * (-((∫ x in G.cell m, A x ^ 2) + 1) / (2 * (∫ x in G.cell m, A x * B x))) *
          (∫ x in G.cell m, A x * B x) = -1 := by
      field_simp [hAB0]
      ring
    linarith
  · have hB_pos : 0 < ∫ x in G.cell m, B x ^ 2 :=
      lt_of_le_of_ne (integral_nonneg fun x ↦ sq_nonneg _) (Ne.symm hB0)
    have hmin := hquad (-(∫ x in G.cell m, A x * B x) / (∫ x in G.cell m, B x ^ 2))
    have halg : (∫ x in G.cell m, B x ^ 2) * ((∫ x in G.cell m, A x ^ 2) +
        2 * (-(∫ x in G.cell m, A x * B x) / (∫ x in G.cell m, B x ^ 2)) *
          (∫ x in G.cell m, A x * B x) +
        (-(∫ x in G.cell m, A x * B x) / (∫ x in G.cell m, B x ^ 2)) ^ 2 *
          (∫ x in G.cell m, B x ^ 2)) =
        (∫ x in G.cell m, A x ^ 2) * (∫ x in G.cell m, B x ^ 2) -
          (∫ x in G.cell m, A x * B x) ^ 2 := by
      field_simp [hB_pos.ne']
      ring
    nlinarith

private theorem integrable_kappa_norm_grad_sq_cell
    (m : Fin G.numCoarse) (u : H10 P.Omega) :
    Integrable (fun x ↦ P.kappa x *
        ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x‖ ^ 2)
      (volume.restrict (G.cell m)) := by
  have hsub := Measure.restrict_mono_set volume (G.hcell_le m :
    (G.cell m : Set Domain2D) ⊆ (P.Omega : Set Domain2D))
  have hgrad_sq :=
    ((Lp.memLp (TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2))).mono_measure
      hsub).norm.integrable_sq
  refine (hgrad_sq.bdd_mul (c := max P.kappa1 0) (P.hkappa_meas.mono_measure hsub) ?_).congr ?_
  · filter_upwards [ae_restrict_mem (G.cell m).isOpen.measurableSet] with x hxm
    have hk := P.hkappa_bounds x (G.hcell_le m hxm)
    rw [Real.norm_of_nonneg (le_trans P.kappa0_pos.le hk.1)]
    exact le_trans hk.2 (le_max_left _ _)
  · filter_upwards [ae_restrict_mem (G.cell m).isOpen.measurableSet] with x _
    dsimp only [Pi.mul_apply]

private theorem dotProduct_self_eq_norm_sq (v : Domain2D) : v ⬝ᵥ v = ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  rfl

private theorem abs_le_sqrt_mul_sqrt_of_sq_le {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a ^ 2 ≤ b * c) : |a| ≤ Real.sqrt b * Real.sqrt c := by
  have hsq : |a| ^ 2 ≤ (Real.sqrt b * Real.sqrt c) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt hb, Real.sq_sqrt hc]
    exact h
  rw [← Real.sqrt_sq (abs_nonneg a),
    ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg b) (Real.sqrt_nonneg c))]
  exact Real.sqrt_le_sqrt hsq

theorem abs_localABilin_le_sqrt_mul_sqrt (m : Fin G.numCoarse) (u v : H10 P.Omega) :
    |S.localABilin m (u : TauCeti.W1p volume P.Omega 2) (v : TauCeti.W1p volume P.Omega 2)| ≤
      Real.sqrt (S.localABilin m (u : TauCeti.W1p volume P.Omega 2)
        (u : TauCeti.W1p volume P.Omega 2)) *
      Real.sqrt (S.localABilin m (v : TauCeti.W1p volume P.Omega 2)
        (v : TauCeti.W1p volume P.Omega 2)) := by
  let gu : Domain2D → Domain2D := TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2)
  let gv : Domain2D → Domain2D := TauCeti.W1p.gradient (v : TauCeti.W1p volume P.Omega 2)
  let A : Domain2D → ℝ := fun x ↦ Real.sqrt (P.kappa x) * ‖gu x‖
  let B : Domain2D → ℝ := fun x ↦ Real.sqrt (P.kappa x) * ‖gv x‖
  have hsub := Measure.restrict_mono_set volume (G.hcell_le m :
    (G.cell m : Set Domain2D) ⊆ (P.Omega : Set Domain2D))
  have hA_sq_ae : (fun x ↦ A x ^ 2) =ᵐ[volume.restrict (G.cell m)]
      fun x ↦ P.kappa x * ‖gu x‖ ^ 2 := by
    filter_upwards [ae_restrict_mem (G.cell m).isOpen.measurableSet] with x hxm
    have hk := le_trans P.kappa0_pos.le (P.hkappa_bounds x (G.hcell_le m hxm)).1
    dsimp only [A]
    rw [mul_pow, Real.sq_sqrt hk]
  have hB_sq_ae : (fun x ↦ B x ^ 2) =ᵐ[volume.restrict (G.cell m)]
      fun x ↦ P.kappa x * ‖gv x‖ ^ 2 := by
    filter_upwards [ae_restrict_mem (G.cell m).isOpen.measurableSet] with x hxm
    have hk := le_trans P.kappa0_pos.le (P.hkappa_bounds x (G.hcell_le m hxm)).1
    dsimp only [B]
    rw [mul_pow, Real.sq_sqrt hk]
  have hA_int : Integrable (fun x ↦ A x ^ 2) (volume.restrict (G.cell m)) :=
    (integrable_kappa_norm_grad_sq_cell m u).congr hA_sq_ae.symm
  have hB_int : Integrable (fun x ↦ B x ^ 2) (volume.restrict (G.cell m)) :=
    (integrable_kappa_norm_grad_sq_cell m v).congr hB_sq_ae.symm
  have hAB_int : Integrable (fun x ↦ A x * B x) (volume.restrict (G.cell m)) := by
    have hprod :=
      ((Lp.memLp (TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2))).mono_measure
        hsub).norm.integrable_mul
      ((Lp.memLp (TauCeti.W1p.gradient (v : TauCeti.W1p volume P.Omega 2))).mono_measure hsub).norm
    refine (hprod.bdd_mul (c := max P.kappa1 0) (P.hkappa_meas.mono_measure hsub) ?_).congr ?_
    · filter_upwards [ae_restrict_mem (G.cell m).isOpen.measurableSet] with x hxm
      have hk := P.hkappa_bounds x (G.hcell_le m hxm)
      rw [Real.norm_of_nonneg (le_trans P.kappa0_pos.le hk.1)]
      exact le_trans hk.2 (le_max_left _ _)
    · filter_upwards [ae_restrict_mem (G.cell m).isOpen.measurableSet] with x hxm
      have hk := le_trans P.kappa0_pos.le (P.hkappa_bounds x (G.hcell_le m hxm)).1
      dsimp only [A, B, gu, gv, Pi.mul_apply]
      calc
        P.kappa x * (‖TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x‖ *
            ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume P.Omega 2) x‖) =
            (Real.sqrt (P.kappa x) * Real.sqrt (P.kappa x)) *
              (‖TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x‖ *
                ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume P.Omega 2) x‖) := by
          rw [Real.mul_self_sqrt hk]
        _ = (Real.sqrt (P.kappa x) *
              ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x‖) *
            (Real.sqrt (P.kappa x) *
              ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume P.Omega 2) x‖) := by
          ring
  have hsub_int : Integrable (fun x ↦ P.kappa x * (gu x ⬝ᵥ gv x))
      (volume.restrict (G.cell m)) := by
    have h1 := (TauCeti.PDE.integrable_energyIntegrand_jetField P.memLp_diffIntegrand
      (u : TauCeti.W1p volume P.Omega 2) (v : TauCeti.W1p volume P.Omega 2)).mono_measure hsub
    refine h1.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [gu, gv]
    simp only [TauCeti.PDE.energyIntegrand_apply, TauCeti.PDE.jetField_apply,
      ConvectionDiffusionPDE.diffMatrix_apply, TauCeti.PDE.matrixBilinearForm_apply,
      TauCeti.PDE.driftForm_apply, TauCeti.PDE.massForm_apply, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
      inner_zero_left, zero_mul, add_zero]
    ring
  have habs_le : |S.localABilin m (u : TauCeti.W1p volume P.Omega 2)
      (v : TauCeti.W1p volume P.Omega 2)| ≤ ∫ x in G.cell m, A x * B x := by
    rw [S.localABilin_def]
    refine le_trans abs_integral_le_integral_abs (integral_mono_ae hsub_int.norm hAB_int ?_)
    filter_upwards [ae_restrict_mem (G.cell m).isOpen.measurableSet] with x hxm
    have hk := le_trans P.kappa0_pos.le (P.hkappa_bounds x (G.hcell_le m hxm)).1
    have hdot : |gu x ⬝ᵥ gv x| ≤ ‖gu x‖ * ‖gv x‖ := by
      have h := abs_real_inner_le_norm (gu x) (gv x)
      simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct,
        Fin.sum_univ_two, mul_comm] using h
    change |P.kappa x * (gu x ⬝ᵥ gv x)| ≤ A x * B x
    rw [abs_mul, abs_of_nonneg hk]
    dsimp only [A, B]
    calc
      P.kappa x * |gu x ⬝ᵥ gv x| ≤ P.kappa x * (‖gu x‖ * ‖gv x‖) :=
        mul_le_mul_of_nonneg_left hdot hk
      _ = (Real.sqrt (P.kappa x) * Real.sqrt (P.kappa x)) * (‖gu x‖ * ‖gv x‖) := by
        rw [Real.mul_self_sqrt hk]
      _ = (Real.sqrt (P.kappa x) * ‖gu x‖) * (Real.sqrt (P.kappa x) * ‖gv x‖) := by ring
  have hcs := sq_integral_mul_le_cell (G := G) hA_int hB_int hAB_int
  have ha_eq : (∫ x in G.cell m, A x ^ 2) =
      S.localABilin m (u : TauCeti.W1p volume P.Omega 2) (u : TauCeti.W1p volume P.Omega 2) := by
    rw [S.localABilin_def]
    refine integral_congr_ae ?_
    filter_upwards [hA_sq_ae] with x hx
    change A x ^ 2 = P.kappa x * (gu x ⬝ᵥ gu x)
    rw [hx, ← dotProduct_self_eq_norm_sq (gu x)]
  have hb_eq : (∫ x in G.cell m, B x ^ 2) =
      S.localABilin m (v : TauCeti.W1p volume P.Omega 2) (v : TauCeti.W1p volume P.Omega 2) := by
    rw [S.localABilin_def]
    refine integral_congr_ae ?_
    filter_upwards [hB_sq_ae] with x hx
    change B x ^ 2 = P.kappa x * (gv x ⬝ᵥ gv x)
    rw [hx, ← dotProduct_self_eq_norm_sq (gv x)]
  rw [ha_eq, hb_eq] at hcs
  have hsq : S.localABilin m (u : TauCeti.W1p volume P.Omega 2)
      (v : TauCeti.W1p volume P.Omega 2) ^ 2 ≤
      S.localABilin m (u : TauCeti.W1p volume P.Omega 2) (u : TauCeti.W1p volume P.Omega 2) *
        S.localABilin m (v : TauCeti.W1p volume P.Omega 2) (v : TauCeti.W1p volume P.Omega 2) := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) habs_le 2).trans hcs
  exact abs_le_sqrt_mul_sqrt_of_sq_le
    (S.localABilin_self_nonneg m u) (S.localABilin_self_nonneg m v) hsq

end LocalSpectralSystem

end Papers.arxiv_2203_16035
