/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Colonius, Alexandre Santana, Juliana
   Setti, "Controllability of periodic linear systems, the Poincare sphere, and quasi-affine
   systems", arXiv:2212.05308, https://arxiv.org/abs/2212.05308, DOI:
   https://doi.org/10.1007/s00498-023-00369-y. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_05308.ControlSet
public import Papers.arxiv_2212_05308.PoincareFlow
public import Papers.arxiv_2212_05308.QuasiAffineFlows

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.MetricSpace.Basic

/-!
# Control Sets of Quasi-Affine Control Systems and Poincaré Projection

Formalizes Section 7 (`Theorem 7.1`, `Theorem 7.2` with its `Claim`, and `Corollary 7.3`) of
Colonius, Santana, and Setti (`arXiv:2212.05308v1`) under standard Lean axioms, together with a
one-dimensional hyperbolic non-vacuity witness verifying joint satisfiability of all hypotheses.

## Main declarations

- `Papers.arxiv_2212_05308.exists_quasiAffine_controlSet_superset_periodic`: Theorem 7.1
  establishing a control set `D` with `0 ∈ interior D` containing `Prod.snd '' D_v^a` for all
  periodic admissible controls `v`.
- `Papers.arxiv_2212_05308.exists_periodic_hyperbolic_near_interior`: the Claim in Theorem 7.2
  producing a `T`-periodic control pair `(u, v)` with `u ∈ interior (admissibleControlsLp U)` and a
  `d * T`-periodic trajectory fixed point `y` arbitrarily close to any `x₀ ∈ interior E`.
- `Papers.arxiv_2212_05308.mem_interior_autonomizedReachableFrom_of_periodic_interior`,
  `Papers.arxiv_2212_05308.mem_interior_autonomizedControlSet_of_periodic_interior`: openness of
  neighborhoods around `(0, y)` in `autonomizedReachableFrom` and `autonomizedControlSet` under
  an `L^∞`-interior periodic fixed-point control.
- `Papers.arxiv_2212_05308.existsUnique_quasiAffine_controlSet_closure_eq`: Theorem 7.2
  establishing uniqueness of the control set `D` with nonempty interior and its closure formula
  `closure D = closure (⋃_v Prod.snd '' interior D_v^a)`.
- `Papers.arxiv_2212_05308.quasiAffineUpperSysPhi`,
  `Papers.arxiv_2212_05308.quasiAffineUpperSysPhi_eq_poincareUpperTrajectory`,
  `Papers.arxiv_2212_05308.quasiAffine_poincare_unique_controlSet`: Corollary 7.3 projecting `D`
  to the unique control set `poincarePointHomeomorph d '' D` with nonempty interior on
  `poincareUpperHemisphere d`.
- `Papers.arxiv_2212_05308.hyperbolic_quasiAffine_1d_witness`: explicit one-dimensional
  hyperbolic witness satisfying all standing hypotheses of Theorems 7.1–7.2 and Corollary 7.3.

## Source correspondence

- `main.tex` (`arXiv:2212.05308v1`):
  - Section 7, Theorem 7.1 (, `lines 2069–2127`):
    `exists_quasiAffine_controlSet_superset_periodic`.
  - Section 7, Theorem 7.2 and Claim (, `lines 2135–2225`):
    `exists_periodic_hyperbolic_near_interior`,
    `mem_interior_autonomizedReachableFrom_of_periodic_interior`,
    `mem_interior_autonomizedControlSet_of_periodic_interior`,
    `existsUnique_quasiAffine_controlSet_closure_eq`.
  - Section 7, Corollary 7.3 (`lines 2227–2237`):
    `quasiAffineUpperSysPhi`, `quasiAffineUpperSysPhi_eq_poincareUpperTrajectory`,
    `quasiAffine_poincare_unique_controlSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_05308

open Filter Function MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Topology

local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)

/-! ### 1. Internal `L^∞`-interior, time-reversal, and neighborhood steering helpers -/

section Helpers

private lemma memLp_finset_sum_top_qa {ι G : Type*} [NormedAddCommGroup G] (s : Finset ι)
    {f : ι → ℝ → G} (hf : ∀ i ∈ s, MemLp (f i) ⊤ volume) :
    MemLp (fun t ↦ ∑ i ∈ s, f i t) ⊤ volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hjs ih =>
    simpa only [Finset.sum_insert hjs, Pi.add_def] using
      (hf j (Finset.mem_insert_self j s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma reflect_zero_mem_interior_admissibleControlsLp {F : Type*} [NormedAddCommGroup F]
    {U : Set F} {u : ℝ → F} (hu : u ∈ admissibleControls U)
    (hu_int : (mem_admissibleControls_iff.mp hu).1.toLp u ∈ interior (admissibleControlsLp U)) :
    ((mem_admissibleControls_iff.mp hu).1.comp_measurePreserving
      (Measure.measurePreserving_neg (volume : Measure ℝ))).toLp (fun s ↦ u (-s)) ∈
      interior (admissibleControlsLp U) := by
  have hu_lp := (mem_admissibleControls_iff.mp hu).1
  let hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
  let u_rev : ℝ → F := fun s ↦ u (-s)
  have hu_rev_lp : MemLp u_rev ⊤ volume := hu_lp.comp_measurePreserving hmp
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hu_int
  refine mem_interior.mpr ⟨Metric.ball (hu_rev_lp.toLp u_rev) r, fun w hw ↦ ?_,
    Metric.isOpen_ball, Metric.mem_ball_self hr⟩
  rw [Metric.mem_ball, dist_eq_norm] at hw
  let g_orig : ℝ → F := fun s ↦ (w : ℝ → F) (-s)
  have hg_lp : MemLp g_orig ⊤ volume := (Lp.memLp w).comp_measurePreserving hmp
  let gLp : Lp F ⊤ (volume : Measure ℝ) := hg_lp.toLp g_orig
  have hdiff_ae : ∀ᵐ s ∂volume,
      ((gLp - hu_lp.toLp u : Lp F ⊤ (volume : Measure ℝ)) : ℝ → F) s =
        ((w - hu_rev_lp.toLp u_rev : Lp F ⊤ (volume : Measure ℝ)) : ℝ → F) (-s) := by
    filter_upwards [Lp.coeFn_sub gLp (hu_lp.toLp u), hg_lp.coeFn_toLp, hu_lp.coeFn_toLp,
      hmp.quasiMeasurePreserving.ae hu_rev_lp.coeFn_toLp,
      hmp.quasiMeasurePreserving.ae (Lp.coeFn_sub w (hu_rev_lp.toLp u_rev))] with s hs h1 h2 h3 h4
    rw [hs, Pi.sub_apply, h1, h2, h4, Pi.sub_apply, h3]; simp [g_orig, u_rev]
  have hnorm_le : ‖gLp - hu_lp.toLp u‖ ≤ ‖w - hu_rev_lp.toLp u_rev‖ := by
    let δ : Lp F ⊤ (volume : Measure ℝ) := w - hu_rev_lp.toLp u_rev
    have hδ_bd : ∀ᵐ s ∂volume, ‖(δ : ℝ → F) s‖ ≤ ‖δ‖ := by
      filter_upwards [ae_le_eLpNormEssSup (f := (δ : ℝ → F)) (μ := volume)] with s hs
      rw [Lp.norm_def, ← ENNReal.toReal_ofReal (norm_nonneg ((δ : ℝ → F) s)), ofReal_norm]
      exact ENNReal.toReal_mono (Lp.memLp δ).eLpNorm_ne_top
        (eLpNorm_exponent_top (Lp.memLp δ).aestronglyMeasurable ▸ hs)
    have hbd : ∀ᵐ s ∂volume,
        ‖((gLp - hu_lp.toLp u : Lp F ⊤ (volume : Measure ℝ)) : ℝ → F) s‖ ≤ ‖δ‖ := by
      filter_upwards [hdiff_ae, hmp.quasiMeasurePreserving.ae hδ_bd] with s h1s h2s; rwa [h1s]
    rw [Lp.norm_def]; refine ENNReal.toReal_le_of_le_ofReal (norm_nonneg δ) ?_
    rw [eLpNorm_exponent_top (Lp.memLp _).aestronglyMeasurable]
    exact essSup_le_of_ae_le (ENNReal.ofReal ‖δ‖) (hbd.mono fun _ hs ↦ by
      change ‖((gLp - hu_lp.toLp u : Lp F ⊤ volume) : ℝ → F) _‖ₑ ≤ ENNReal.ofReal ‖δ‖
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hs)
  have hg_mem : gLp ∈ admissibleControlsLp U :=
    interior_subset (hball (by
      simpa only [Metric.mem_ball, dist_eq_norm] using hnorm_le.trans_lt hw))
  rw [mem_admissibleControlsLp_iff] at hg_mem ⊢
  filter_upwards [hmp.quasiMeasurePreserving.ae hg_lp.coeFn_toLp,
    hmp.quasiMeasurePreserving.ae hg_mem] with s hs hmem
  rwa [show (w : ℝ → F) s = (gLp : ℝ → F) (-s) by simpa [g_orig] using hs.symm]

private lemma controlTrajectory_sub_mem_reach_ball_aux {d m : ℕ}
    {A : ℝ → Euc d →L[ℝ] Euc d} {B : ℝ → Euc m →L[ℝ] Euc d} {U : Set (Euc m)}
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume)
    {T : ℝ} (hT : 0 < T) (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (hctrl : IsUnconstrainedControllable A B) {y : Euc d} {u : ℝ → Euc m}
    (hu : u ∈ admissibleControls U)
    (hu_int : (mem_admissibleControls_iff.mp hu).1.toLp u ∈ interior (admissibleControlsLp U)) :
    ∃ r₀ > 0, ∀ c ∈ Metric.ball (0 : Euc d) r₀,
      ∃ δ : ℝ → Euc m, δ ∈ admissibleControls U ∧
        (∀ s, s ∉ Icc (0 : ℝ) ((d : ℝ) * T) → δ s = u s) ∧
        controlTrajectory A B 0 y δ ((d : ℝ) * T) =
          controlTrajectory A B 0 y u ((d : ℝ) * T) + c := by
  have hu_lp := (mem_admissibleControls_iff.mp hu).1
  let T_d : ℝ := (d : ℝ) * T
  have hTd : 0 ≤ T_d := mul_nonneg (Nat.cast_nonneg d) hT.le
  have hsurj := (isUnconstrainedControllable_iff_forall_Icc hA hB hAper hBper hT).mp hctrl
  choose v hv_lp hv_eq using fun i : Fin d ↦ hsurj 0 (EuclideanSpace.single i 1) 0 ⟨le_rfl, hT.le⟩
  let I : Set ℝ := Icc 0 T_d
  let wv (i : Fin d) : ℝ → Euc m := I.indicator (v i)
  have hwv_lp (i : Fin d) : MemLp (wv i) ⊤ volume :=
    (hv_lp i).indicator measurableSet_Icc.nullMeasurableSet
  have hwv_traj (i : Fin d) :
      controlTrajectory A B 0 0 (wv i) T_d = EuclideanSpace.single i 1 := by
    have hcongr : controlTrajectory A B 0 0 (wv i) T_d = controlTrajectory A B 0 0 (v i) T_d := by
      refine controlTrajectory_congr_ae 0 ?_
      rw [ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hTd]
      exact Filter.Eventually.of_forall fun s hs ↦
        Set.indicator_of_mem (Ioc_subset_Icc_self hs) (v i)
    rw [hcongr]; simpa only [add_zero] using hv_eq i
  let R (c : Euc d) (t : ℝ) : Euc m := ∑ i : Fin d, c.ofLp i • wv i t
  have hR_lp (c : Euc d) : MemLp (R c) ⊤ volume :=
    memLp_finset_sum_top_qa Finset.univ fun i _ ↦ (hwv_lp i).const_smul (c.ofLp i)
  have hR_traj (c : Euc d) : controlTrajectory A B 0 0 (R c) T_d = c := by
    classical
    have hsum : ∀ s : Finset (Fin d),
        controlTrajectory A B 0 (0 : Euc d) (fun t ↦ ∑ i ∈ s, c.ofLp i • wv i t) T_d =
          ∑ i ∈ s, c.ofLp i • controlTrajectory A B 0 0 (wv i) T_d := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => change controlTrajectory A B 0 0 (0 : ℝ → Euc m) T_d = 0; simp
      | insert j s hjs ih =>
        have hj_lp := (hwv_lp j).const_smul (c.ofLp j)
        have hs_lp : MemLp (fun t ↦ ∑ i ∈ s, c.ofLp i • wv i t) ⊤ volume :=
          memLp_finset_sum_top_qa s fun i _ ↦ (hwv_lp i).const_smul (c.ofLp i)
        have hadd := controlTrajectory_add hA (locallyIntegrable_clm_apply hB hj_lp)
          (locallyIntegrable_clm_apply hB hs_lp) 0 0 0 T_d
        have hsm := controlTrajectory_smul A B (c.ofLp j) 0 (0 : Euc d) (wv j) T_d
        rw [add_zero] at hadd; rw [smul_zero] at hsm
        rw [show (fun t ↦ ∑ i ∈ insert j s, c.ofLp i • wv i t) =
            (c.ofLp j • wv j) + fun t ↦ ∑ i ∈ s, c.ofLp i • wv i t by
          ext1 t; simp [Finset.sum_insert hjs], hadd, hsm, ih, Finset.sum_insert hjs]
    rw [hsum Finset.univ]; simp only [hwv_traj]
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr c
  let M : ℝ := 1 + ∑ i : Fin d, ‖(hwv_lp i).toLp (wv i)‖
  have hM_pos : 0 < M := by
    dsimp only [M]; linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
      norm_nonneg ((hwv_lp i).toLp (wv i))]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hu_int
  refine ⟨ε / M, div_pos hε hM_pos, fun c hc ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hc
  let δ : ℝ → Euc m := u + R c
  have hδ_lp : MemLp δ ⊤ volume := hu_lp.add (hR_lp c)
  have hR_norm : ‖(hR_lp c).toLp (R c)‖ ≤ M * ‖c‖ := by
    have heq : (hR_lp c).toLp (R c) = ∑ i : Fin d, c.ofLp i • (hwv_lp i).toLp (wv i) := by
      rw [Lp.ext_iff]
      have hsum_ae : ∀ s : Finset (Fin d), ∀ᵐ t ∂volume,
          ((∑ i ∈ s, c.ofLp i • (hwv_lp i).toLp (wv i) : Lp (Euc m) ⊤ volume) : ℝ → Euc m) t =
            ∑ i ∈ s, c.ofLp i • wv i t := fun s ↦ by
        classical
        induction s using Finset.induction_on with
        | empty =>
          filter_upwards [Lp.coeFn_zero (Euc m) ⊤ volume] with _ h0
          simp only [Finset.sum_empty] at h0 ⊢; exact h0
        | insert j s hjs ih =>
          filter_upwards [Lp.coeFn_add (c.ofLp j • (hwv_lp j).toLp (wv j))
              (∑ i ∈ s, c.ofLp i • (hwv_lp i).toLp (wv i)),
            Lp.coeFn_smul (c.ofLp j) ((hwv_lp j).toLp (wv j)),
            (hwv_lp j).coeFn_toLp, ih] with t hadd hsm hj_ae hs_ae
          rw [Finset.sum_insert hjs, Finset.sum_insert hjs, hadd, Pi.add_apply, hsm,
            Pi.smul_apply, hj_ae, hs_ae]
      filter_upwards [(hR_lp c).coeFn_toLp, hsum_ae Finset.univ] with t h1 h2; rw [h1, h2]
    rw [heq]
    calc ‖∑ i : Fin d, c.ofLp i • (hwv_lp i).toLp (wv i)‖
        ≤ ∑ i : Fin d, ‖c.ofLp i • (hwv_lp i).toLp (wv i)‖ := norm_sum_le _ _
      _ = ∑ i : Fin d, |c.ofLp i| * ‖(hwv_lp i).toLp (wv i)‖ :=
          Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ i : Fin d, ‖c‖ * ‖(hwv_lp i).toLp (wv i)‖ := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right
            (Real.norm_eq_abs (c.ofLp i) ▸ PiLp.norm_apply_le c i) (norm_nonneg _)
      _ = (∑ i : Fin d, ‖(hwv_lp i).toLp (wv i)‖) * ‖c‖ := by rw [← Finset.mul_sum, mul_comm]
      _ ≤ M * ‖c‖ := mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) (norm_nonneg c)
  have hδ_mem : hδ_lp.toLp δ ∈ admissibleControlsLp U := by
    refine interior_subset (hball ?_)
    rw [Metric.mem_ball, dist_eq_norm, show hδ_lp.toLp δ - hu_lp.toLp u = (hR_lp c).toLp (R c) by
      rw [Lp.ext_iff]
      filter_upwards [Lp.coeFn_sub (hδ_lp.toLp δ) (hu_lp.toLp u), hδ_lp.coeFn_toLp,
        hu_lp.coeFn_toLp, (hR_lp c).coeFn_toLp] with t hsub h1 h2 h3
      rw [hsub, Pi.sub_apply, h1, h2, h3]; simp [δ]]
    exact hR_norm.trans_lt (mul_comm M ‖c‖ ▸ (lt_div_iff₀ hM_pos).mp hc)
  refine ⟨δ, (toLp_mem_admissibleControlsLp_iff hδ_lp).mp hδ_mem, fun s hs ↦ ?_, ?_⟩
  · have hR0 : R c s = 0 := Finset.sum_eq_zero fun i _ ↦ by
      simp [wv, Set.indicator_of_notMem (show s ∉ I from hs)]
    simp [δ, hR0]
  · have hadd := controlTrajectory_add hA (locallyIntegrable_clm_apply hB hu_lp)
      (locallyIntegrable_clm_apply hB (hR_lp c)) 0 y 0 T_d
    rw [add_zero] at hadd; exact hadd.trans (by rw [hR_traj c])

/-- Given a `T`-periodic control `u` in `interior (admissibleControlsLp U)` with a `d * T` fixed
point `y`, `(0, y)` belongs to `interior (autonomizedReachableFrom A B U T (0, y))`. -/
theorem mem_interior_autonomizedReachableFrom_of_periodic_interior {d m : ℕ}
    {A : ℝ → Euc d →L[ℝ] Euc d} {B : ℝ → Euc m →L[ℝ] Euc d} {U : Set (Euc m)}
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume)
    {T : ℝ} [Fact (0 < T)] (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (hU_0 : (0 : Euc m) ∈ interior U) (hctrl : IsUnconstrainedControllable A B)
    {y : Euc d} {u : ℝ → Euc m} (hu : u ∈ admissibleControls U) (hu_per : Function.Periodic u T)
    (hu_int : (mem_admissibleControls_iff.mp hu).1.toLp u ∈ interior (admissibleControlsLp U))
    (hfix : controlTrajectory A B 0 y u ((d : ℝ) * T) = y) :
    ((0 : AddCircle T), y) ∈ interior (autonomizedReachableFrom A B U T (0, y)) := by
  have hT : 0 < T := Fact.out
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have huniv : autonomizedReachableFrom A B U T (0, y) = Set.univ := by
      ext ⟨τ, z⟩; simp only [mem_univ, iff_true, mem_autonomizedReachableFrom_iff,
        mem_autonomizedReachableSet_iff]
      refine ⟨phaseRep T τ, (phaseRep_mem_Ico T τ).1, 0,
        zero_mem_admissibleControls (interior_subset hU_0),
        Prod.ext (by simp [autonomizedTrajectory_fst, phaseShift_def]) (Subsingleton.elim _ _)⟩
    rw [huniv, interior_univ]; exact mem_univ _
  have hu_lp := (mem_admissibleControls_iff.mp hu).1
  obtain ⟨r₀, hr₀, hsteer⟩ :=
    controlTrajectory_sub_mem_reach_ball_aux hA hB hT hAper hBper hctrl hu hu_int
  let T_d : ℝ := (d : ℝ) * T
  let t₁ : ℝ := 2 * T_d
  let Φ (s : ℝ) : Euc d ≃L[ℝ] Euc d := ODE.l1LinearPropagatorEquiv A hA (t₁ + s) T_d
  let g (s : ℝ) : Euc d := controlTrajectory A B 0 y u (t₁ + s)
  have hg_zero : g 0 = y := by
    dsimp only [g, t₁]; rw [add_zero, two_mul,
      ← controlTrajectory_comp hA (locallyIntegrable_clm_apply hB hu_lp) 0 T_d y (T_d + T_d),
      hfix, show T_d = 0 + (d : ℝ) * T by ring,
      show 0 + (d : ℝ) * T + (0 + (d : ℝ) * T) = (d : ℝ) * T + (d : ℝ) * T by ring,
      controlTrajectory_add_nat_mul_period hA hAper hBper d 0 y u ((d : ℝ) * T),
      show (fun r ↦ u (r + (d : ℝ) * T)) = u from funext fun r ↦ hu_per.nat_mul d r, hfix]
  let Ψ : ℝ × Euc d → Euc d := fun p ↦ (Φ p.1).symm (p.2 - g p.1)
  have hΦ_symm_cont : Continuous (fun s : ℝ ↦ ((Φ s).symm : Euc d →L[ℝ] Euc d)) :=
    (ODE.continuous_l1LinearPropagator_right hA T_d).comp (continuous_const.add continuous_id)
  have hg_cont : Continuous g := by
    let g_base : ℝ → Euc d := fun s ↦ ODE.l1VariationOfConstants A (fun r ↦ B r (u r)) 0 y s
    have hg_base_cont : Continuous g_base := continuous_iff_continuousAt.mpr fun t ↦ by
      have hac := (ODE.absolutelyContinuousOnInterval_l1VariationOfConstants hA
        (locallyIntegrable_clm_apply hB hu_lp) 0 y (t - 1) (t + 1)).continuousOn
      rw [uIcc_of_le (by linarith)] at hac
      exact hac.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
    rw [show g = fun s ↦ g_base (t₁ + s) from funext fun s ↦ controlTrajectory_def A B 0 y u _]
    exact hg_base_cont.comp (continuous_const.add continuous_id)
  have hΨ_cont : Continuous Ψ :=
    (hΦ_symm_cont.comp continuous_fst).clm_apply (continuous_snd.sub (hg_cont.comp continuous_fst))
  have hΨ_zero : Ψ (0, y) = 0 := by simp [Ψ, hg_zero]
  have hpre : Ψ ⁻¹' Metric.ball 0 r₀ ∈ 𝓝 ((0 : ℝ), y) :=
    hΨ_cont.continuousAt.preimage_mem_nhds (hΨ_zero.symm ▸ Metric.ball_mem_nhds 0 hr₀)
  obtain ⟨W₁, hW₁_nhds, W₂, hW₂_nhds, hW_sub⟩ := mem_nhds_prod_iff.mp hpre
  obtain ⟨η₁, hη₁, hη₁_sub⟩ := Metric.mem_nhds_iff.mp hW₁_nhds
  obtain ⟨η₂, hη₂, hη₂_sub⟩ := Metric.mem_nhds_iff.mp hW₂_nhds
  let η : ℝ := min η₁ (T / 2)
  have hη : 0 < η := lt_min hη₁ (half_pos hT)
  let V_ph : Set (AddCircle T) := ((↑) : ℝ → AddCircle T) '' Metric.ball 0 η
  have hV_open : IsOpen V_ph :=
    QuotientAddGroup.isOpenQuotientMap_mk.isOpenMap _ Metric.isOpen_ball
  have h0_V : (0 : AddCircle T) ∈ V_ph := ⟨0, Metric.mem_ball_self hη, AddCircle.coe_zero T⟩
  rw [mem_interior]
  refine ⟨V_ph ×ˢ Metric.ball y η₂, ?_, hV_open.prod Metric.isOpen_ball,
    ⟨h0_V, Metric.mem_ball_self hη₂⟩⟩
  rintro ⟨_, z⟩ ⟨⟨s, hs, rfl⟩, hz⟩
  have hs_abs : |s| < T / 2 := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs; exact hs.trans_le (min_le_right _ _)
  obtain ⟨δ, hδ_adm, hδ_out, hδ_end⟩ := hsteer (Ψ (s, z))
    (hW_sub ⟨hη₁_sub (Metric.ball_subset_ball (min_le_left _ _) hs), hη₂_sub hz⟩)
  have ht_pos : 0 ≤ t₁ + s := by
    dsimp only [t₁, T_d]; have := (abs_lt.mp hs_abs).1
    nlinarith [show (1 : ℝ) ≤ d by exact_mod_cast hd]
  refine mem_autonomizedReachableFrom_iff.mpr ⟨t₁ + s, ht_pos, mem_autonomizedReachableSet_iff.mpr
    ⟨δ, hδ_adm, ?_⟩⟩
  rw [autonomizedTrajectory_def, phaseRep_zero, zero_add]
  refine Prod.ext ?_ ?_
  · rw [phaseShift_def, zero_add]
    change ((t₁ + s : ℝ) : AddCircle T) = (s : AddCircle T)
    rw [AddCircle.coe_add, show t₁ = ((2 * d : ℕ) : ℝ) * T by dsimp [t₁, T_d]; push_cast; ring,
      ← nsmul_eq_mul, AddCircle.coe_nsmul, AddCircle.coe_period, smul_zero, zero_add]
  · have hδ_lp := (mem_admissibleControls_iff.mp hδ_adm).1
    rw [← controlTrajectory_comp hA (locallyIntegrable_clm_apply hB hδ_lp) 0 T_d y (t₁ + s),
      hδ_end, hfix, controlTrajectory_eq_propagator_add_zero]
    have hcongr_tail : controlTrajectory A B T_d 0 δ (t₁ + s) =
        controlTrajectory A B T_d 0 u (t₁ + s) := by
      refine controlTrajectory_congr_ae 0 ?_
      have hTd_le : T_d ≤ t₁ + s := by
        dsimp only [t₁, T_d]; have := (abs_lt.mp hs_abs).1
        nlinarith [show (1 : ℝ) ≤ d by exact_mod_cast hd]
      rw [ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hTd_le]
      exact Filter.Eventually.of_forall fun r hr ↦ hδ_out r fun hrIcc ↦ by linarith [hr.1, hrIcc.2]
    have hsplit_g : g s = ODE.l1LinearPropagator A (t₁ + s) T_d y +
        controlTrajectory A B T_d 0 u (t₁ + s) := by
      dsimp only [g]
      rw [← controlTrajectory_comp hA (locallyIntegrable_clm_apply hB hu_lp) 0 T_d y (t₁ + s),
        hfix, controlTrajectory_eq_propagator_add_zero]
    have hΦ_cancel : ODE.l1LinearPropagator A (t₁ + s) T_d (Ψ (s, z)) = z - g s :=
      (Φ s).apply_symm_apply (z - g s)
    rw [map_add, hcongr_tail, hΦ_cancel, add_right_comm, ← hsplit_g, add_sub_cancel]

/-- Under the hypotheses of `mem_interior_autonomizedReachableFrom_of_periodic_interior` together
with convexity of `U`, `(0, y)` lies in `interior (autonomizedControlSet A B U T)`. -/
theorem mem_interior_autonomizedControlSet_of_periodic_interior {d m : ℕ}
    {A : ℝ → Euc d →L[ℝ] Euc d} {B : ℝ → Euc m →L[ℝ] Euc d} {U : Set (Euc m)}
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume)
    {T : ℝ} [Fact (0 < T)] (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (hU_conv : Convex ℝ U) (hU_0 : (0 : Euc m) ∈ interior U)
    (hctrl : IsUnconstrainedControllable A B)
    {y : Euc d} {u : ℝ → Euc m} (hu : u ∈ admissibleControls U) (hu_per : Function.Periodic u T)
    (hu_int : (mem_admissibleControls_iff.mp hu).1.toLp u ∈ interior (admissibleControlsLp U))
    (hfix : controlTrajectory A B 0 y u ((d : ℝ) * T) = y) :
    ((0 : AddCircle T), y) ∈ interior (autonomizedControlSet A B U T) := by
  have hT : 0 < T := Fact.out
  have hu_lp := (mem_admissibleControls_iff.mp hu).1
  have hy_reach : ((0 : AddCircle T), y) ∈
      interior (autonomizedReachableFrom A B U T (0, y)) :=
    mem_interior_autonomizedReachableFrom_of_periodic_interior
      hA hB hAper hBper hU_0 hctrl hu hu_per hu_int hfix
  let u_rev : ℝ → Euc m := fun s ↦ u (-s)
  have hu_rev : u_rev ∈ admissibleControls U := by
    simpa only [u_rev, zero_sub] using reflect_mem_admissibleControls hu 0
  have hu_rev_per : Function.Periodic u_rev T := fun s ↦ by
    dsimp only [u_rev]; rw [show -(s + T) = -s - T by ring]; exact hu_per.sub_eq (-s)
  have hfix_rev :
      controlTrajectory (reversedA 0 A) (reversedB 0 B) 0 y u_rev ((d : ℝ) * T) = y := by
    rw [show u_rev = fun s ↦ u (0 - s) by ext1 s; simp [u_rev],
      controlTrajectory_reversed hA B 0 0 y u ((d : ℝ) * T), sub_zero]
    have hsh := controlTrajectory_add_nat_mul_period hA hAper hBper d (-((d : ℝ) * T)) y u 0
    rw [neg_add_cancel, zero_add, show (fun s ↦ u (s + (d : ℝ) * T)) = u from
      funext fun s ↦ hu_per.nat_mul d s, hfix] at hsh
    have hstep := controlTrajectory_comp hA (locallyIntegrable_clm_apply hB hu_lp)
      (-((d : ℝ) * T)) 0 y (-((d : ℝ) * T))
    rw [controlTrajectory_self, hsh.symm] at hstep
    change controlTrajectory A B 0 y u (0 - (d : ℝ) * T) = y; rw [zero_sub]; exact hstep
  have hy_ctrl :
      ((0 : AddCircle T), y) ∈ interior (autonomizedControllableTo A B U T (0, y)) := by
    rw [mem_interior_autonomizedControllableTo_iff_reversed hA hB hAper hBper U (0, y) (0, y),
      neg_zero]
    exact mem_interior_autonomizedReachableFrom_of_periodic_interior
      (locallyIntegrable_reversedA hA 0) (memLp_reversedB hB 0) (periodic_reversedA hAper 0)
      (periodic_reversedB hBper 0) hU_0
      ((isUnconstrainedControllable_reversed_iff hA hB hAper hBper hT 0).mpr hctrl)
      hu_rev hu_rev_per (reflect_zero_mem_interior_admissibleControlsLp hu hu_int) hfix_rev
  let φ := fun t (p : AddCircle T × Euc d) (w : ℝ → Euc m) ↦ autonomizedTrajectory A B T p w t
  let D_y := closure (sysReachableFrom φ (admissibleControls U) ((0 : AddCircle T), y)) ∩
    sysControllableTo φ (admissibleControls U) ((0 : AddCircle T), y)
  have hy_reach' : ((0 : AddCircle T), y) ∈
      closure (sysReachableFrom φ (admissibleControls U) ((0 : AddCircle T), y)) := by
    rw [sysReachableFrom_autonomizedTrajectory_eq]; exact subset_closure (interior_subset hy_reach)
  have hy_ctrl_mem : ((0 : AddCircle T), y) ∈
      interior (sysControllableTo φ (admissibleControls U) ((0 : AddCircle T), y)) := by
    rwa [sysControllableTo_autonomizedTrajectory_eq]
  have hy_int_Dy : ((0 : AddCircle T), y) ∈ interior D_y := singleton_subset_iff.mp
    (subset_interior_closure_reachable_inter_controllable
      (by rw [sysReachableFrom_autonomizedTrajectory_eq]; exact singleton_subset_iff.mpr hy_reach)
      (singleton_subset_iff.mpr hy_ctrl_mem))
  have hiter_fix : ∀ k : ℕ, autonomizedTrajectory A B T (0, y) u ((k : ℝ) * ((d : ℝ) * T)) =
      (0, y) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show ((k + 1 : ℕ) : ℝ) * ((d : ℝ) * T) = (d : ℝ) * T + (k : ℝ) * ((d : ℝ) * T) by
        push_cast; ring, autonomizedTrajectory_def, phaseRep_zero, zero_add]
      refine Prod.ext ?_ ?_
      · rw [phaseShift_def, zero_add]
        change ((d : ℝ) * T + (k : ℝ) * ((d : ℝ) * T) : AddCircle T) = 0
        rw [show (d : ℝ) * T + (k : ℝ) * ((d : ℝ) * T) = (((d + k * d : ℕ) : ℝ) * T) by
          push_cast; ring, ← nsmul_eq_mul, AddCircle.coe_nsmul, AddCircle.coe_period, smul_zero]
      · have hih_snd := congrArg Prod.snd ih
        rw [autonomizedTrajectory_snd, phaseRep_zero, zero_add] at hih_snd
        rw [← controlTrajectory_comp hA (locallyIntegrable_clm_apply hB hu_lp) 0
            ((k : ℝ) * ((d : ℝ) * T)) y ((d : ℝ) * T + (k : ℝ) * ((d : ℝ) * T)),
          hih_snd, add_comm ((d : ℝ) * T), show (k : ℝ) * ((d : ℝ) * T) =
            0 + ((k * d : ℕ) : ℝ) * T by push_cast; ring,
          show (0 + ((k * d : ℕ) : ℝ) * T + (d : ℝ) * T) =
            (d : ℝ) * T + ((k * d : ℕ) : ℝ) * T by ring,
          controlTrajectory_add_nat_mul_period hA hAper hBper (k * d) 0 y u ((d : ℝ) * T),
          show (fun r ↦ u (r + ((k * d : ℕ) : ℝ) * T)) = u from
            funext fun r ↦ hu_per.nat_mul (k * d) r, hfix]
  have hviab_u : ∀ t ≥ (0 : ℝ), φ t ((0 : AddCircle T), y) u ∈ D_y := fun t ht ↦ by
    refine ⟨subset_closure ?_, ?_⟩
    · rw [sysReachableFrom_autonomizedTrajectory_eq]
      exact mem_autonomizedReachableFrom_iff.mpr
        ⟨t, ht, mem_autonomizedReachableSet_iff.mpr ⟨u, hu, rfl⟩⟩
    · rw [sysControllableTo_autonomizedTrajectory_eq]
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · let s := phaseRep T (autonomizedTrajectory A B T (0, y) u t).1
        refine mem_autonomizedControllableTo_iff.mpr
          ⟨T - s, sub_nonneg.mpr (phaseRep_mem_Ico T _).2.le,
            mem_autonomizedControllableSet_iff.mpr ⟨0, zero_mem_admissibleControls
              (interior_subset hU_0), Prod.ext ?_ (Subsingleton.elim _ _)⟩⟩
        rw [autonomizedTrajectory_fst, phaseShift_def, ← coe_phaseRep T
            (autonomizedTrajectory A B T (0, y) u t).1, ← AddCircle.coe_add, add_sub_cancel,
          AddCircle.coe_period]
      · obtain ⟨k, hk⟩ := exists_nat_gt (t / ((d : ℝ) * T))
        obtain ⟨u', hu', hstep⟩ := exists_step_autonomizedTrajectory hA hB hAper hBper (0, y)
          ((k : ℝ) * ((d : ℝ) * T)) t hu
        refine mem_autonomizedControllableTo_iff.mpr
          ⟨(k : ℝ) * ((d : ℝ) * T) - t,
            sub_nonneg.mpr ((div_lt_iff₀ (mul_pos (Nat.cast_pos.mpr hd) hT)).mp hk).le,
            mem_autonomizedControllableSet_iff.mpr ⟨u', hu', hstep.trans (hiter_fix k)⟩⟩
  have hDy_cs : IsAutonomizedControlSet A B U T D_y := by
    rw [isAutonomizedControlSet_def]
    exact isControlSet_closure_reachable_inter_controllable_of_nhds
      (fun p _ ht₁ _ _ hu₁ hu₂ ↦
        exists_concat_autonomizedTrajectory hA hB hAper hBper p ht₁ hu₁ hu₂)
      (fun p t₁ t _ _ _ hu' ↦
        exists_step_autonomizedTrajectory hA hB hAper hBper p t₁ t hu')
      (fun p t _ _ hu' _ hV ↦
        eventually_nhds_autonomizedTrajectory hA hB hAper hBper p t hu' hV)
      hy_reach' hy_ctrl_mem ⟨u, hu, hviab_u⟩
  exact (eq_autonomizedControlSet_of_interior_nonempty hA hB hAper hBper hU_conv hU_0 hctrl
    hDy_cs ⟨_, hy_int_Dy⟩) ▸ hy_int_Dy

private lemma quasiAffine_concat_spec {d m p : ℕ}
    (A₀ : Euc d →L[ℝ] Euc d) (A_mul : Fin p → Euc d →L[ℝ] Euc d)
    {B : Euc p → Euc m →L[ℝ] Euc d} (U : Set (Euc m)) {V : Set (Euc p)}
    (hV : IsCompact V) (hB : ContinuousOn B V) :
    ∀ (x : Euc d) {t₁ : ℝ}, 0 ≤ t₁ →
      ∀ {uv₁ uv₂ : (ℝ → Euc m) × (ℝ → Euc p)},
        uv₁ ∈ admissiblePairControls U V → uv₂ ∈ admissiblePairControls U V →
        ∃ w ∈ admissiblePairControls U V,
          (∀ t ∈ Icc 0 t₁, quasiAffineSysPhi A₀ A_mul B t x w =
            quasiAffineSysPhi A₀ A_mul B t x uv₁) ∧
          (∀ t ≥ 0, quasiAffineSysPhi A₀ A_mul B (t₁ + t) x w =
            quasiAffineSysPhi A₀ A_mul B t (quasiAffineSysPhi A₀ A_mul B t₁ x uv₁) uv₂) :=
  fun x _ ht₁ _ _ huv₁ huv₂ ↦ quasiAffine_concat A₀ A_mul hV hB x ht₁ huv₁ huv₂

end Helpers

/-! ### 2. Theorem 7.1: control set containing all periodic linear control-set projections -/

section Theorem71

/-- **Theorem 7.1**: Under unconstrained controllability for all periodic
controls `v ∈ admissibleControls V` and local accessibility of the quasi-affine system, there
exists a control set `D` of `(quasiAffineSysPhi A₀ A_mul B, admissiblePairControls U V)` with
`0 ∈ interior D` (hence `(interior D).Nonempty`) containing `Prod.snd '' D_v^a` for every
`T_v`-periodic `v ∈ admissibleControls V` (`T_v > 0`). -/
theorem exists_quasiAffine_controlSet_superset_periodic {d m p : ℕ}
    (A₀ : Euc d →L[ℝ] Euc d) (A_mul : Fin p → Euc d →L[ℝ] Euc d)
    (B : Euc p → Euc m →L[ℝ] Euc d) {U : Set (Euc m)} {V : Set (Euc p)}
    (hU : IsCompact U) (hV : IsCompact V) (hU_0 : (0 : Euc m) ∈ interior U)
    (hV_0 : (0 : Euc p) ∈ V) (hB : ContinuousOn B V)
    (h_ctrl : ∀ (T_v : ℝ) [Fact (0 < T_v)] (v : ℝ → Euc p),
      v ∈ admissibleControls V → Function.Periodic v T_v →
        IsUnconstrainedControllable (fun s ↦ quasiAffineA A₀ A_mul (v s)) (fun s ↦ B (v s)))
    (h_acc : IsLocallyAccessible (quasiAffineSysPhi A₀ A_mul B) (admissiblePairControls U V)) :
    ∃ D : Set (Euc d),
      IsControlSet (quasiAffineSysPhi A₀ A_mul B) (admissiblePairControls U V) D ∧
      (interior D).Nonempty ∧ (0 : Euc d) ∈ interior D ∧
      ∀ (T_v : ℝ) [Fact (0 < T_v)] (v : ℝ → Euc p),
        v ∈ admissibleControls V → Function.Periodic v T_v →
          Prod.snd '' autonomizedControlSet
            (fun s ↦ quasiAffineA A₀ A_mul (v s)) (fun s ↦ B (v s)) U T_v ⊆ D := by
  let φ := quasiAffineSysPhi A₀ A_mul B
  let 𝒲 := admissiblePairControls U V
  let hconcat := quasiAffine_concat_spec A₀ A_mul U hV hB
  have hper_props : ∀ (T_v : ℝ) [Fact (0 < T_v)] (v : ℝ → Euc p),
      v ∈ admissibleControls V → Function.Periodic v T_v →
      let S_v := Prod.snd '' autonomizedControlSet
        (fun s ↦ quasiAffineA A₀ A_mul (v s)) (fun s ↦ B (v s)) U T_v
      (0 : Euc d) ∈ interior S_v ∧ S_v.Nonempty ∧ IsControlViable φ 𝒲 S_v ∧
        IsApproxControllableSet φ 𝒲 S_v := by
    intro T_v _ v hv hv_per S_v
    let A_v := fun s ↦ quasiAffineA A₀ A_mul (v s)
    let B_v := fun s ↦ B (v s)
    let D_v := autonomizedControlSet A_v B_v U T_v
    have hAv : LocallyIntegrable A_v volume :=
      locallyIntegrable_quasiAffineA_of_memLp A₀ A_mul (mem_admissibleControls_iff.mp hv).1
    have hBv : MemLp B_v ⊤ volume := memLp_quasiAffineB_comp hV hB hv
    have hAper : Function.Periodic A_v T_v := periodic_quasiAffineA_comp A₀ A_mul hv_per
    have hBper : Function.Periodic B_v T_v := periodic_quasiAffineB_comp B hv_per
    have hDv_auto := isAutonomizedControlSet_autonomizedControlSet hAv hBv hAper hBper hU_0
      (h_ctrl T_v v hv hv_per)
    have hDv_cs : IsControlSet (quasiAffinePeriodicTraj A₀ A_mul B v T_v)
        (admissibleControls U) D_v := by
      rw [isControlSet_quasiAffinePeriodicTraj_iff A₀ A_mul B U
        ((mem_admissibleControls_iff.mp hv).1.locallyIntegrable le_top) T_v D_v]
      simpa only [isAutonomizedControlSet_def] using hDv_auto
    have h0_int_Sv : (0 : Euc d) ∈ interior S_v := isOpenMap_snd.image_interior_subset D_v
      ⟨((0 : AddCircle T_v), (0 : Euc d)),
        zero_section_mem_interior_autonomizedControlSet hAv hBv hAper hBper hU_0
          (h_ctrl T_v v hv hv_per) 0, rfl⟩
    exact ⟨h0_int_Sv, ⟨0, interior_subset h0_int_Sv⟩,
      isControlViable_snd_image_of_periodic A₀ A_mul B hv T_v hDv_cs.viable,
      isApproxControllableSet_snd_image_of_periodic A₀ A_mul B hv T_v hDv_cs.approxControllable⟩
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  obtain ⟨h0_int_S₀, hS₀_ne, hS₀_viab, hS₀_approx⟩ :=
    hper_props 1 0 (zero_mem_admissibleControls hV_0) (fun _ ↦ rfl)
  obtain ⟨D, hS₀_sub, hD⟩ := exists_isControlSet_superset hS₀_ne hS₀_viab hS₀_approx
  have h0_int_D : (0 : Euc d) ∈ interior D := interior_mono hS₀_sub h0_int_S₀
  refine ⟨D, hD, ⟨0, h0_int_D⟩, h0_int_D, fun T_v _ v hv hv_per ↦ ?_⟩
  let S_v := Prod.snd '' autonomizedControlSet
    (fun s ↦ quasiAffineA A₀ A_mul (v s)) (fun s ↦ B (v s)) U T_v
  obtain ⟨h0_int_Sv, _, hSv_viab, hSv_approx⟩ := hper_props T_v v hv hv_per
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_interior.inter isOpen_interior) 0
    ⟨h0_int_D, h0_int_Sv⟩
  obtain ⟨S, hS, -, hC_sub⟩ := quasiAffine_small_time_shrinking A₀ A_mul hU hV hB 0 δ hδ
  obtain ⟨z, hz⟩ := ((isLocallyAccessible_def φ 𝒲).mp h_acc 0 S hS).2
  have hz_mem : z ∈ interior D ∩ interior S_v := hball (hC_sub (interior_subset hz))
  have hzero_from (x : Euc d) (hx_cl : z ∈ closure (sysReachableFrom φ 𝒲 x)) :
      (0 : Euc d) ∈ sysReachableFrom φ 𝒲 x := by
    obtain ⟨w, hw_int, hw_reach⟩ :=
      mem_closure_iff.mp hx_cl (interior (sysControllableUpTo φ 𝒲 S 0)) isOpen_interior hz
    exact sysReachableFrom_trans hconcat hw_reach
      (mem_sysControllableTo_iff_mem_sysReachableFrom.mp
        (sysControllableUpTo_subset_sysControllableTo φ 𝒲 S 0 (interior_subset hw_int)))
  have happrox_union : IsApproxControllableSet φ 𝒲 (D ∪ S_v) := by
    rw [isApproxControllableSet_def]
    rintro x (hxD | hxS)
    · have h0_x := hzero_from x ((isApproxControllableSet_def _ _ _).mp
        hD.approxControllable x hxD (interior_subset hz_mem.1))
      exact union_subset ((isApproxControllableSet_def _ _ _).mp hD.approxControllable x hxD)
        (((isApproxControllableSet_def _ _ _).mp hSv_approx 0 (interior_subset h0_int_Sv)).trans
          (closure_mono (sysReachableFrom_subset_of_mem hconcat h0_x)))
    · have h0_x := hzero_from x ((isApproxControllableSet_def _ _ _).mp
        hSv_approx x hxS (interior_subset hz_mem.2))
      exact union_subset
        (((isApproxControllableSet_def _ _ _).mp hD.approxControllable 0
          (interior_subset h0_int_D)).trans
          (closure_mono (sysReachableFrom_subset_of_mem hconcat h0_x)))
        ((isApproxControllableSet_def _ _ _).mp hSv_approx x hxS)
  exact subset_union_right.trans (hD.eq_of_subset subset_union_left
    (isControlViable_union hD.viable hSv_viab) happrox_union).subset

end Theorem71

/-! ### 3. Theorem 7.2: Claim, uniqueness, and closure union formula -/

section Theorem72

/-- **Claim inside Theorem 7.2** (`lines 2168–2191`): given any control set `E` with
`x₀ ∈ interior E` and any `ε > 0`, there exist `T > 0`, a `T`-periodic control pair
`(u, v) ∈ admissiblePairControls U V` with `u ∈ interior (admissibleControlsLp U)`, and a
`d * T`-periodic trajectory fixed point `y` within `ε` of `x₀`. -/
theorem exists_periodic_hyperbolic_near_interior {d m p : ℕ}
    (A₀ : Euc d →L[ℝ] Euc d) (A_mul : Fin p → Euc d →L[ℝ] Euc d)
    (B : Euc p → Euc m →L[ℝ] Euc d) {U : Set (Euc m)} {V : Set (Euc p)}
    (hU : IsCompact U) (hV : IsCompact V) (hU_conv : Convex ℝ U)
    (hU_0 : (0 : Euc m) ∈ interior U) (hV_0 : (0 : Euc p) ∈ V) (hB : ContinuousOn B V)
    (h_acc : IsLocallyAccessible (quasiAffineSysPhi A₀ A_mul B) (admissiblePairControls U V))
    (h_hyp : ∀ (T_v : ℝ) [Fact (0 < T_v)] (v : ℝ → Euc p) (hv : v ∈ admissibleControls V)
      (hv_per : Function.Periodic v T_v),
        (0 : ℝ) ∉ floquetExponents (fun s ↦ quasiAffineA A₀ A_mul (v s))
          (locallyIntegrable_quasiAffineA_of_memLp A₀ A_mul (mem_admissibleControls_iff.mp hv).1)
          T_v (periodic_quasiAffineA_comp A₀ A_mul hv_per))
    {E : Set (Euc d)}
    (hE : IsControlSet (quasiAffineSysPhi A₀ A_mul B) (admissiblePairControls U V) E)
    {x₀ : Euc d} (hx₀ : x₀ ∈ interior E) {ε : ℝ} (hε : 0 < ε) :
    ∃ (T : ℝ) (_ : 0 < T) (y : Euc d) (u : ℝ → Euc m) (v : ℝ → Euc p)
      (hu : u ∈ admissibleControls U), v ∈ admissibleControls V ∧
      Function.Periodic u T ∧ Function.Periodic v T ∧
      (mem_admissibleControls_iff.mp hu).1.toLp u ∈ interior (admissibleControlsLp U) ∧
      ‖y - x₀‖ < ε ∧ quasiAffineTrajectory A₀ A_mul B y u v ((d : ℝ) * T) = y := by
  let φ := quasiAffineSysPhi A₀ A_mul B
  let 𝒲 := admissiblePairControls U V
  let hconcat := quasiAffine_concat_spec A₀ A_mul U hV hB
  have hsmall : ∀ (x : Euc d) (r : ℝ), 0 < r → ∃ S > 0,
      sysReachableUpTo φ 𝒲 S x ⊆ Metric.ball x r ∧
        sysControllableUpTo φ 𝒲 S x ⊆ Metric.ball x r :=
    fun x r hr ↦ quasiAffine_small_time_shrinking A₀ A_mul hU hV hB x r hr
  have h0_cont : Continuous (fun t : ℝ ↦ φ t x₀ (0, 0)) := by
    rw [show (fun t : ℝ ↦ φ t x₀ (0, 0)) = fun t : ℝ ↦ bilinearTrajectory A₀ A_mul x₀ 0 t from
      funext fun t ↦ by dsimp only [φ]; rw [quasiAffineSysPhi_def,
        quasiAffineTrajectory_zero_control],
      funext fun t ↦ bilinearTrajectory_def A₀ A_mul x₀ 0 t]
    exact (ContinuousLinearMap.apply ℝ (Euc d) x₀).continuous.comp
      (ODE.continuous_l1LinearPropagator_left
        (locallyIntegrable_quasiAffineA_of_memLp A₀ A_mul (memLp_top_const (0 : Euc p))) 0)
  have hx₀_tend : Tendsto (fun t : ℝ ↦ φ t x₀ (0, 0)) (𝓝 0) (𝓝 x₀) := by
    have h0 := h0_cont.tendsto 0; dsimp only [φ] at h0 ⊢; rwa [quasiAffineSysPhi_zero] at h0
  obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.mem_nhds_iff.mp
    (hx₀_tend.eventually (isOpen_interior.mem_nhds hx₀))
  let t₁ : ℝ := δ₁ / 2
  have ht₁ : 0 < t₁ := half_pos hδ₁
  have hz₁_int : φ t₁ x₀ (0, 0) ∈ interior E := hδ₁_sub
    (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₁]; exact half_lt_self hδ₁)
  rcases mem_sysReachableFrom_iff.mp (interior_subset_sysReachableFrom_of_isControlSet
      hconcat h_acc hsmall hE (interior_subset hz₁_int) hx₀) with ⟨t₂, ht₂, uv₂, huv₂, htraj₂⟩
  obtain ⟨uv₀, huv₀, _, huv₀_ge⟩ := hconcat x₀ ht₁.le
    (zero_mem_admissiblePairControls (interior_subset hU_0) hV_0) huv₂
  let T : ℝ := t₁ + t₂
  have hT : 0 < T := add_pos_of_pos_of_nonneg ht₁ ht₂
  have hfix₀ : quasiAffineTrajectory A₀ A_mul B x₀ uv₀.1 uv₀.2 T = x₀ := by
    rw [← quasiAffineSysPhi_def A₀ A_mul B T x₀ uv₀]
    change quasiAffineSysPhi A₀ A_mul B (t₁ + t₂) x₀ uv₀ = x₀
    rw [huv₀_ge t₂ ht₂]; exact htraj₂
  obtain ⟨u_per, v_per, huv_per, hu_p, hv_p, -, hfix_per⟩ :=
    exists_periodic_admissiblePairControls_fixedPoint A₀ A_mul hU hV (interior_subset hU_0) hV_0
      hB hT huv₀ hfix₀
  obtain ⟨hu_per, hv_per⟩ := (mem_admissiblePairControls_iff.mp huv_per)
  let _ : Fact (0 < T) := ⟨hT⟩
  let A_v := fun s ↦ quasiAffineA A₀ A_mul (v_per s)
  let B_v := fun s ↦ B (v_per s)
  have hAv : LocallyIntegrable A_v volume :=
    locallyIntegrable_quasiAffineA_of_memLp A₀ A_mul (mem_admissibleControls_iff.mp hv_per).1
  have hAper : Function.Periodic A_v T := periodic_quasiAffineA_comp A₀ A_mul hv_p
  have h_hyp_v := h_hyp T v_per hv_per hv_p
  let h_unit := isUnit_one_sub_propagator_d_period hAv hAper h_hyp_v
  have hx₀_fp : x₀ = hyperbolicFixedPoint A_v B_v T h_unit u_per :=
    (quasiAffineTrajectory_d_period_eq_self_iff A₀ A_mul B v_per T h_unit x₀ u_per).mp (hfix_per d)
  obtain ⟨C, hC0, hLip⟩ := exists_lipschitz_quasiAffine_hyperbolicFixedPoint
    A₀ A_mul hV hB hv_per hv_p h_hyp_v
  let hu_per_lp := (mem_admissibleControls_iff.mp hu_per).1
  let M : ℝ := C * ‖hu_per_lp.toLp u_per‖ + 1
  have hM : 0 < M := by positivity
  let α : ℝ := max 0 (1 - ε / (2 * M))
  have hα0 : 0 ≤ α := le_max_left _ _
  have hα1 : α < 1 := max_lt zero_lt_one (sub_lt_self _ (div_pos hε (by positivity)))
  have h1_sub_α : 1 - α ≤ ε / (2 * M) := by
    dsimp only [α]; linarith [le_max_right 0 (1 - ε / (2 * M))]
  let u : ℝ → Euc m := α • u_per
  have hu : u ∈ admissibleControls U :=
    smul_mem_admissibleControls hU_conv (interior_subset hU_0) hu_per ⟨hα0, hα1.le⟩
  have hu_lp := (mem_admissibleControls_iff.mp hu).1
  have hu_p' : Function.Periodic u T := fun s ↦ by
    simp only [u, Pi.smul_apply]; rw [hu_p s]
  have hu_lp_eq : hu_lp.toLp u = α • hu_per_lp.toLp u_per := by
    rw [Lp.ext_iff]
    filter_upwards [hu_lp.coeFn_toLp, Lp.coeFn_smul α (hu_per_lp.toLp u_per),
      hu_per_lp.coeFn_toLp] with s h1 h2 h3
    rw [h1, h2, Pi.smul_apply, h3]; rfl
  have hu_int : hu_lp.toLp u ∈ interior (admissibleControlsLp U) := by
    rw [hu_lp_eq]; exact smul_mem_interior_admissibleControlsLp hU_conv hU_0
      (toLp_mem_admissibleControlsLp hu_per) hα0 hα1
  let y : Euc d := hyperbolicFixedPoint A_v B_v T h_unit u
  have hy_fix : quasiAffineTrajectory A₀ A_mul B y u v_per ((d : ℝ) * T) = y :=
    (quasiAffineTrajectory_d_period_eq_self_iff A₀ A_mul B v_per T h_unit y u).mpr rfl
  have hdiff_lp : ‖hu_lp.toLp u - hu_per_lp.toLp u_per‖ = (1 - α) * ‖hu_per_lp.toLp u_per‖ := by
    rw [hu_lp_eq, show α • hu_per_lp.toLp u_per - hu_per_lp.toLp u_per =
      (-(1 - α)) • hu_per_lp.toLp u_per by rw [neg_sub, sub_smul, one_smul],
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (sub_nonneg.mpr hα1.le)]
  have hy_close : ‖y - x₀‖ < ε := by
    rw [hx₀_fp]
    calc ‖hyperbolicFixedPoint A_v B_v T h_unit u -
            hyperbolicFixedPoint A_v B_v T h_unit u_per‖
        ≤ C * ‖hu_lp.toLp u - hu_per_lp.toLp u_per‖ := hLip u u_per hu_lp hu_per_lp
      _ = (1 - α) * (C * ‖hu_per_lp.toLp u_per‖) := by rw [hdiff_lp]; ring
      _ ≤ (ε / (2 * M)) * M := mul_le_mul h1_sub_α (by dsimp only [M]; linarith) (by positivity)
          (div_pos hε (by positivity)).le
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε
  exact ⟨T, hT, y, u, v_per, hu, hv_per, hu_p', hv_p, hu_int, hy_close, hy_fix⟩

/-- **Theorem 7.2**: Under assumptions (i), (ii), and (iii) (no `0` Floquet
exponent for any periodic `v ∈ admissibleControls V`), the quasi-affine system has a unique control
set `D` with nonempty interior, and its closure equals the closure of the union of
`Prod.snd '' interior D_v^a` over all periodic `v ∈ admissibleControls V`. -/
theorem existsUnique_quasiAffine_controlSet_closure_eq {d m p : ℕ}
    (A₀ : Euc d →L[ℝ] Euc d) (A_mul : Fin p → Euc d →L[ℝ] Euc d)
    (B : Euc p → Euc m →L[ℝ] Euc d) {U : Set (Euc m)} {V : Set (Euc p)}
    (hU : IsCompact U) (hV : IsCompact V) (hU_conv : Convex ℝ U)
    (hU_0 : (0 : Euc m) ∈ interior U) (hV_0 : (0 : Euc p) ∈ V) (hB : ContinuousOn B V)
    (h_ctrl : ∀ (T_v : ℝ) [Fact (0 < T_v)] (v : ℝ → Euc p),
      v ∈ admissibleControls V → Function.Periodic v T_v →
        IsUnconstrainedControllable (fun s ↦ quasiAffineA A₀ A_mul (v s)) (fun s ↦ B (v s)))
    (h_acc : IsLocallyAccessible (quasiAffineSysPhi A₀ A_mul B) (admissiblePairControls U V))
    (h_hyp : ∀ (T_v : ℝ) [Fact (0 < T_v)] (v : ℝ → Euc p) (hv : v ∈ admissibleControls V)
      (hv_per : Function.Periodic v T_v),
        (0 : ℝ) ∉ floquetExponents (fun s ↦ quasiAffineA A₀ A_mul (v s))
          (locallyIntegrable_quasiAffineA_of_memLp A₀ A_mul (mem_admissibleControls_iff.mp hv).1)
          T_v (periodic_quasiAffineA_comp A₀ A_mul hv_per)) :
    (∃! D : Set (Euc d),
      IsControlSet (quasiAffineSysPhi A₀ A_mul B) (admissiblePairControls U V) D ∧
        (interior D).Nonempty) ∧
    ∀ D : Set (Euc d),
      IsControlSet (quasiAffineSysPhi A₀ A_mul B) (admissiblePairControls U V) D →
      (interior D).Nonempty →
      closure D = closure (⋃ (T_v : ℝ) (hT : 0 < T_v) (v : ℝ → Euc p)
        (_ : v ∈ admissibleControls V) (_ : Function.Periodic v T_v),
          let _ : Fact (0 < T_v) := ⟨hT⟩
          Prod.snd '' interior (autonomizedControlSet
            (fun s ↦ quasiAffineA A₀ A_mul (v s)) (fun s ↦ B (v s)) U T_v)) := by
  let φ := quasiAffineSysPhi A₀ A_mul B
  let 𝒲 := admissiblePairControls U V
  let hconcat := quasiAffine_concat_spec A₀ A_mul U hV hB
  let U_proj : Set (Euc d) := ⋃ (T_v : ℝ) (hT : 0 < T_v) (v : ℝ → Euc p)
    (_ : v ∈ admissibleControls V) (_ : Function.Periodic v T_v),
      let _ : Fact (0 < T_v) := ⟨hT⟩
      Prod.snd '' interior (autonomizedControlSet
        (fun s ↦ quasiAffineA A₀ A_mul (v s)) (fun s ↦ B (v s)) U T_v)
  obtain ⟨D₀, hD₀, hD₀_int, _, hD₀_sup⟩ := exists_quasiAffine_controlSet_superset_periodic
    A₀ A_mul B hU hV hU_0 hV_0 hB h_ctrl h_acc
  have hU_sub_int : U_proj ⊆ interior D₀ := by
    rintro y hy
    simp only [U_proj, mem_iUnion] at hy
    rcases hy with ⟨T_v, hT, v, hv, hv_per, hy_img⟩
    let _ : Fact (0 < T_v) := ⟨hT⟩
    exact interior_mono (hD₀_sup T_v v hv hv_per) (isOpenMap_snd.image_interior_subset _ hy_img)
  have hint_sub_cl : ∀ E : Set (Euc d), IsControlSet φ 𝒲 E → (interior E).Nonempty →
      interior E ⊆ closure U_proj := fun E hE _ x₀ hx₀ ↦ by
    rw [Metric.mem_closure_iff]; intro ε hε
    obtain ⟨T, hT, y, u, v, hu, hv, hu_per, hv_per, hu_int, hy_close, hy_fix⟩ :=
      exists_periodic_hyperbolic_near_interior A₀ A_mul B hU hV hU_conv hU_0 hV_0 hB h_acc h_hyp
        hE hx₀ hε
    let _ : Fact (0 < T) := ⟨hT⟩
    let A_v := fun s ↦ quasiAffineA A₀ A_mul (v s)
    let B_v := fun s ↦ B (v s)
    have hAv : LocallyIntegrable A_v volume :=
      locallyIntegrable_quasiAffineA_of_memLp A₀ A_mul (mem_admissibleControls_iff.mp hv).1
    have hBv : MemLp B_v ⊤ volume := memLp_quasiAffineB_comp hV hB hv
    have hy_fix' : controlTrajectory A_v B_v 0 y u ((d : ℝ) * T) = y := by
      simpa only [quasiAffineTrajectory_def] using hy_fix
    have hy_int_Dv : ((0 : AddCircle T), y) ∈ interior (autonomizedControlSet A_v B_v U T) :=
      mem_interior_autonomizedControlSet_of_periodic_interior hAv hBv
        (periodic_quasiAffineA_comp A₀ A_mul hv_per) (periodic_quasiAffineB_comp B hv_per)
        hU_conv hU_0 (h_ctrl T v hv hv_per) hu hu_per hu_int hy_fix'
    have hy_U : y ∈ U_proj := by
      simp only [U_proj, mem_iUnion]
      exact ⟨T, hT, v, hv, hv_per, ⟨(0, y), hy_int_Dv, rfl⟩⟩
    exact ⟨y, hy_U, by simpa only [dist_comm, dist_eq_norm, norm_sub_rev] using hy_close⟩
  have huniq : ∀ E : Set (Euc d), IsControlSet φ 𝒲 E → (interior E).Nonempty → E = D₀ :=
    fun E hE ⟨x₀, hx₀⟩ ↦ by
      obtain ⟨y, hy_E, hy_U⟩ := mem_closure_iff.mp (hint_sub_cl E hE ⟨x₀, hx₀⟩ hx₀)
        (interior E) isOpen_interior hx₀
      exact hE.eq_of_interior_inter_nonempty hD₀ ⟨y, hy_E, hU_sub_int hy_U⟩
        fun a b hab ↦ sysReachableFrom_subset_of_mem hconcat hab
  refine ⟨⟨D₀, ⟨hD₀, hD₀_int⟩, fun E ⟨hE, hneE⟩ ↦ huniq E hE hneE⟩, fun D hD hneD ↦ ?_⟩
  rw [huniq D hD hneD]
  have hcl_eq : closure D₀ = closure (interior D₀) :=
    closure_eq_closure_interior_of_isControlSet hconcat
      (fun t ht uv _ ↦ continuous_quasiAffineSysPhi A₀ A_mul B t ht uv)
      (fun x t₁ t ht ht_le uv huv ↦ quasiAffine_step A₀ A_mul hV hB x ht ht_le uv huv)
      h_acc (fun x r hr ↦ quasiAffine_small_time_shrinking A₀ A_mul hU hV hB x r hr) hD₀ hD₀_int
  refine Subset.antisymm ?_ (closure_mono (hU_sub_int.trans interior_subset))
  rw [hcl_eq]
  exact closure_minimal (hint_sub_cl D₀ hD₀ hD₀_int) isClosed_closure

end Theorem72

/-! ### 4. Corollary 7.3: projection to the Poincaré upper hemisphere -/

section Corollary73

/-- Induced quasi-affine control trajectory on the open upper hemisphere `poincareUpperHemisphere d`
via `poincareUpperTrajectory`, coinciding with gnomonic projection on admissible control pairs. -/
noncomputable def quasiAffineUpperSysPhi {d m p : ℕ}
    (A₀ : Euc d →L[ℝ] Euc d) (A_mul : Fin p → Euc d →L[ℝ] Euc d)
    (B : Euc p → Euc m →L[ℝ] Euc d) (t : ℝ) (s : poincareUpperHemisphere d)
    (uv : (ℝ → Euc m) × (ℝ → Euc p)) : poincareUpperHemisphere d := by
  classical
  let A_v := fun r ↦ quasiAffineA A₀ A_mul (uv.2 r)
  let B_v := fun r ↦ B (uv.2 r)
  exact if h : LocallyIntegrable A_v volume ∧ MemLp B_v ⊤ volume ∧ MemLp uv.1 ⊤ volume then
    poincareUpperTrajectory A_v B_v h.1 h.2.1 0 s uv.1 h.2.2 t
  else s

/-- On admissible control pairs `(u, v) ∈ admissiblePairControls U V`, `quasiAffineUpperSysPhi`
evolves by `poincareUpperTrajectory` of `(quasiAffineA A₀ A_mul ∘ v, B ∘ v)`. -/
theorem quasiAffineUpperSysPhi_eq_poincareUpperTrajectory {d m p : ℕ}
    (A₀ : Euc d →L[ℝ] Euc d) (A_mul : Fin p → Euc d →L[ℝ] Euc d)
    (B : Euc p → Euc m →L[ℝ] Euc d) {U : Set (Euc m)} {V : Set (Euc p)}
    (hV : IsCompact V) (hB : ContinuousOn B V) (t : ℝ) (s : poincareUpperHemisphere d)
    {uv : (ℝ → Euc m) × (ℝ → Euc p)} (huv : uv ∈ admissiblePairControls U V) :
    quasiAffineUpperSysPhi A₀ A_mul B t s uv =
      poincareUpperTrajectory (fun r ↦ quasiAffineA A₀ A_mul (uv.2 r)) (fun r ↦ B (uv.2 r))
        (locallyIntegrable_quasiAffineA_of_memLp A₀ A_mul
          (mem_admissibleControls_iff.mp (mem_admissiblePairControls_iff.mp huv).2).1)
        (memLp_quasiAffineB_comp hV hB (mem_admissiblePairControls_iff.mp huv).2) 0 s uv.1
        (mem_admissibleControls_iff.mp (mem_admissiblePairControls_iff.mp huv).1).1 t := by
  classical
  obtain ⟨hu_adm, hv_adm⟩ := mem_admissiblePairControls_iff.mp huv
  have hA : LocallyIntegrable (fun r ↦ quasiAffineA A₀ A_mul (uv.2 r)) volume :=
    locallyIntegrable_quasiAffineA_of_memLp A₀ A_mul (mem_admissibleControls_iff.mp hv_adm).1
  have hBv : MemLp (fun r ↦ B (uv.2 r)) ⊤ volume := memLp_quasiAffineB_comp hV hB hv_adm
  have hu : MemLp uv.1 ⊤ volume := (mem_admissibleControls_iff.mp hu_adm).1
  exact dite_eq_left_of_eq_true (eq_true ⟨hA, hBv, hu⟩)

/-- Topological conjugacy intertwining `poincarePointHomeomorph d` between `quasiAffineSysPhi`
and `quasiAffineUpperSysPhi` on `admissiblePairControls U V`. -/
theorem poincarePointHomeomorph_quasiAffineSysPhi {d m p : ℕ}
    (A₀ : Euc d →L[ℝ] Euc d) (A_mul : Fin p → Euc d →L[ℝ] Euc d)
    (B : Euc p → Euc m →L[ℝ] Euc d) {U : Set (Euc m)} {V : Set (Euc p)}
    (hV : IsCompact V) (hB : ContinuousOn B V) (t : ℝ) (x : Euc d)
    {uv : (ℝ → Euc m) × (ℝ → Euc p)} (huv : uv ∈ admissiblePairControls U V) :
    poincarePointHomeomorph d (quasiAffineSysPhi A₀ A_mul B t x uv) =
      quasiAffineUpperSysPhi A₀ A_mul B t (poincarePointHomeomorph d x) uv := by
  rw [quasiAffineUpperSysPhi_eq_poincareUpperTrajectory A₀ A_mul B hV hB t _ huv,
    poincareUpperTrajectory_poincarePointHomeomorph, quasiAffineSysPhi_def,
    quasiAffineTrajectory_def]

/-- **Corollary 7.3** (`lines 2232–2237`): Under the hypotheses of Theorem 7.2, the unique
control set `D` with nonempty interior on `Euc d` projects under `poincarePointHomeomorph d` to the
unique control set `poincarePointHomeomorph d '' D` with nonempty interior of
`(quasiAffineUpperSysPhi A₀ A_mul B, admissiblePairControls U V)` on `poincareUpperHemisphere d`.
-/
theorem quasiAffine_poincare_unique_controlSet {d m p : ℕ}
    (A₀ : Euc d →L[ℝ] Euc d) (A_mul : Fin p → Euc d →L[ℝ] Euc d)
    (B : Euc p → Euc m →L[ℝ] Euc d) {U : Set (Euc m)} {V : Set (Euc p)}
    (hU : IsCompact U) (hV : IsCompact V) (hU_conv : Convex ℝ U)
    (hU_0 : (0 : Euc m) ∈ interior U) (hV_0 : (0 : Euc p) ∈ V) (hB : ContinuousOn B V)
    (h_ctrl : ∀ (T_v : ℝ) [Fact (0 < T_v)] (v : ℝ → Euc p),
      v ∈ admissibleControls V → Function.Periodic v T_v →
        IsUnconstrainedControllable (fun s ↦ quasiAffineA A₀ A_mul (v s)) (fun s ↦ B (v s)))
    (h_acc : IsLocallyAccessible (quasiAffineSysPhi A₀ A_mul B) (admissiblePairControls U V))
    (h_hyp : ∀ (T_v : ℝ) [Fact (0 < T_v)] (v : ℝ → Euc p) (hv : v ∈ admissibleControls V)
      (hv_per : Function.Periodic v T_v),
        (0 : ℝ) ∉ floquetExponents (fun s ↦ quasiAffineA A₀ A_mul (v s))
          (locallyIntegrable_quasiAffineA_of_memLp A₀ A_mul (mem_admissibleControls_iff.mp hv).1)
          T_v (periodic_quasiAffineA_comp A₀ A_mul hv_per)) :
    ∃ D : Set (Euc d),
      IsControlSet (quasiAffineSysPhi A₀ A_mul B) (admissiblePairControls U V) D ∧
      (interior D).Nonempty ∧
      (∀ E : Set (Euc d),
        IsControlSet (quasiAffineSysPhi A₀ A_mul B) (admissiblePairControls U V) E →
          (interior E).Nonempty → E = D) ∧
      IsControlSet (quasiAffineUpperSysPhi A₀ A_mul B) (admissiblePairControls U V)
        (poincarePointHomeomorph d '' D) ∧
      interior (poincarePointHomeomorph d '' D) = poincarePointHomeomorph d '' interior D ∧
      (interior (poincarePointHomeomorph d '' D)).Nonempty ∧
      ∀ E' : Set (poincareUpperHemisphere d),
        IsControlSet (quasiAffineUpperSysPhi A₀ A_mul B) (admissiblePairControls U V) E' →
          (interior E').Nonempty → E' = poincarePointHomeomorph d '' D := by
  obtain ⟨⟨D, ⟨hD, hD_int⟩, hD_uniq⟩, _⟩ := existsUnique_quasiAffine_controlSet_closure_eq
    A₀ A_mul B hU hV hU_conv hU_0 hV_0 hB h_ctrl h_acc h_hyp
  have hconj : ∀ t ≥ (0 : ℝ), ∀ x : Euc d, ∀ uv ∈ admissiblePairControls U V,
      poincarePointHomeomorph d (quasiAffineSysPhi A₀ A_mul B t x uv) =
        quasiAffineUpperSysPhi A₀ A_mul B t (poincarePointHomeomorph d x) uv :=
    fun t _ x uv huv ↦ poincarePointHomeomorph_quasiAffineSysPhi A₀ A_mul B hV hB t x huv
  obtain ⟨h1, h2, h3, h4⟩ := isControlSet_image_homeomorph_unique (poincarePointHomeomorph d) hconj
    hD hD_int (fun E hE hne ↦ hD_uniq E ⟨hE, hne⟩)
  exact ⟨D, hD, hD_int, fun E hE hne ↦ hD_uniq E ⟨hE, hne⟩, h1, h2, h3, h4⟩

end Corollary73

/-! ### 5. Joint one-dimensional hyperbolic non-vacuity witness -/

section NonVacuityWitness

/-- Joint one-dimensional non-vacuity witness (`d = 1, m = 1, p = 1`) with `A₀ = I`,
`A₁ = (1/2) I`, `B(v) = I`, `U = closedBall 0 1`, `V = closedBall 0 (1/2)`: every standing
assumption of Theorems 7.1–7.2 and Corollary 7.3 holds simultaneously, yielding a unique control
set `D` with `0 ∈ interior D`, its periodic closure union formula, and its Poincaré hemisphere
image `poincarePointHomeomorph 1 '' D`. -/
theorem hyperbolic_quasiAffine_1d_witness :
    let A₀ : Euc 1 →L[ℝ] Euc 1 := ContinuousLinearMap.id ℝ (Euc 1)
    let A_mul : Fin 1 → Euc 1 →L[ℝ] Euc 1 :=
      fun _ ↦ (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (Euc 1)
    let B : Euc 1 → Euc 1 →L[ℝ] Euc 1 := fun _ ↦ ContinuousLinearMap.id ℝ (Euc 1)
    let U : Set (Euc 1) := Metric.closedBall 0 1
    let V : Set (Euc 1) := Metric.closedBall 0 (1 / 2)
    IsCompact U ∧ IsCompact V ∧ Convex ℝ U ∧ (0 : Euc 1) ∈ interior U ∧ (0 : Euc 1) ∈ V ∧
      ContinuousOn B V ∧
      (∀ (T_v : ℝ) [Fact (0 < T_v)] (v : ℝ → Euc 1),
        v ∈ admissibleControls V → Function.Periodic v T_v →
          IsUnconstrainedControllable (fun s ↦ quasiAffineA A₀ A_mul (v s)) (fun s ↦ B (v s))) ∧
      IsLocallyAccessible (quasiAffineSysPhi A₀ A_mul B) (admissiblePairControls U V) ∧
      (∀ (T_v : ℝ) [Fact (0 < T_v)] (v : ℝ → Euc 1) (hv : v ∈ admissibleControls V)
        (hv_per : Function.Periodic v T_v),
          (0 : ℝ) ∉ floquetExponents (fun s ↦ quasiAffineA A₀ A_mul (v s))
            (locallyIntegrable_quasiAffineA_of_memLp A₀ A_mul (mem_admissibleControls_iff.mp hv).1)
            T_v (periodic_quasiAffineA_comp A₀ A_mul hv_per)) ∧
      ∃ D : Set (Euc 1),
        IsControlSet (quasiAffineSysPhi A₀ A_mul B) (admissiblePairControls U V) D ∧
        (0 : Euc 1) ∈ interior D ∧
        (∀ E : Set (Euc 1),
          IsControlSet (quasiAffineSysPhi A₀ A_mul B) (admissiblePairControls U V) E →
            (interior E).Nonempty → E = D) ∧
        IsControlSet (quasiAffineUpperSysPhi A₀ A_mul B) (admissiblePairControls U V)
          (poincarePointHomeomorph 1 '' D) := by
  intro A₀ A_mul B U V
  have hU : IsCompact U := isCompact_closedBall 0 1
  have hV : IsCompact V := isCompact_closedBall 0 (1 / 2)
  have hU_conv : Convex ℝ U := convex_closedBall 0 1
  have hU_0 : (0 : Euc 1) ∈ interior U :=
    Metric.ball_subset_interior_closedBall (Metric.mem_ball_self zero_lt_one)
  have hV_0 : (0 : Euc 1) ∈ V := Metric.mem_closedBall_self (by norm_num)
  have hB : ContinuousOn B V := continuous_const.continuousOn
  have hA_eq (v : ℝ → Euc 1) (s : ℝ) :
      quasiAffineA A₀ A_mul (v s) =
        (1 + (1 / 2 : ℝ) * (v s).ofLp 0) • ContinuousLinearMap.id ℝ (Euc 1) := by
    rw [quasiAffineA_def, Fin.sum_univ_one]
    ext1 z; simp [A₀, A_mul, add_smul, smul_smul, mul_comm]
  have h_ctrl : ∀ (T_v : ℝ) [Fact (0 < T_v)] (v : ℝ → Euc 1),
      v ∈ admissibleControls V → Function.Periodic v T_v →
        IsUnconstrainedControllable (fun s ↦ quasiAffineA A₀ A_mul (v s)) (fun s ↦ B (v s)) := by
    intro T_v _ v hv _
    rw [isUnconstrainedControllable_def]
    intro x₁ x₂ t₀
    have hv_lp := (mem_admissibleControls_iff.mp hv).1
    have hAv : LocallyIntegrable (fun s ↦ quasiAffineA A₀ A_mul (v s)) volume :=
      locallyIntegrable_quasiAffineA_of_memLp A₀ A_mul hv_lp
    let t₁ : ℝ := t₀ + 1
    let y : ℝ → Euc 1 := fun s ↦ x₁ + (s - t₀) • (x₂ - x₁)
    let u_raw : ℝ → Euc 1 := fun s ↦ (x₂ - x₁) - quasiAffineA A₀ A_mul (v s) (y s)
    let u : ℝ → Euc 1 := (Icc t₀ t₁).indicator u_raw
    have hu_lp : MemLp u ⊤ volume := by
      have hAv_bd : ∀ᵐ s ∂volume, ‖quasiAffineA A₀ A_mul (v s)‖ ≤ 3 / 2 := by
        filter_upwards [(mem_admissibleControls_iff.mp hv).2] with s hs
        have hv_norm : ‖v s‖ ≤ 1 / 2 := by
          simpa [V, Metric.mem_closedBall, dist_zero_right] using hs
        have hA₀ : ‖A₀‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by simp [A₀]
        have hA₁ : ‖A_mul 0‖ ≤ 1 / 2 := by
          dsimp only [A_mul]; rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
          exact mul_le_of_le_one_right (by norm_num)
            (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by simp)
        calc ‖quasiAffineA A₀ A_mul (v s)‖
            ≤ ‖A₀‖ + ‖A_mul 0‖ * ‖v s‖ := by simpa using norm_quasiAffineA_le A₀ A_mul (v s)
          _ ≤ 1 + (1 / 2) * (1 / 2) :=
              add_le_add hA₀ (mul_le_mul hA₁ hv_norm (norm_nonneg _) (by norm_num))
          _ ≤ 3 / 2 := by norm_num
      have hy_cont : Continuous y :=
        continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
      obtain ⟨M_y, hMy⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hy_cont.continuousOn (s := Icc t₀ t₁))
      have h_raw_meas : AEStronglyMeasurable u_raw volume := by
        have hAv_meas := (memLp_quasiAffineA_comp A₀ A_mul hv_lp).aestronglyMeasurable
        exact aestronglyMeasurable_const.sub
          ((ContinuousLinearMap.id ℝ (Euc 1 →L[ℝ] Euc 1)).isBoundedBilinearMap.continuous
            |>.comp_aestronglyMeasurable (hAv_meas.prodMk hy_cont.aestronglyMeasurable))
      refine (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr
        (memLp_top_of_bound h_raw_meas.restrict (‖x₂ - x₁‖ + (3 / 2) * max M_y 0) ?_)
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hAv_bd] with s hs_bd hs_icc
      refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
      exact ((quasiAffineA A₀ A_mul (v s)).le_opNorm _).trans
        (mul_le_mul hs_bd ((hMy s hs_icc).trans (le_max_left _ _)) (norm_nonneg _) (by norm_num))
    refine ⟨t₁, by dsimp [t₁]; linarith, u, hu_lp, ?_⟩
    have hBu : LocallyIntegrable (fun s ↦ B (v s) (u s)) volume :=
      locallyIntegrable_clm_apply (memLp_top_const (ContinuousLinearMap.id ℝ (Euc 1))) hu_lp
    have hy_lip : LipschitzWith ‖x₂ - x₁‖₊ y := by
      rw [lipschitzWith_iff_dist_le_mul]; intro a b
      rw [dist_eq_norm, dist_eq_norm, show y a - y b = (a - b) • (x₂ - x₁) by
        dsimp only [y]; rw [add_sub_add_left_eq_sub, ← sub_smul]; congr 1; ring,
        norm_smul, Real.norm_eq_abs, ← Real.dist_eq, mul_comm]; rfl
    have hy_deriv : ∀ᵐ s ∂volume.restrict (Icc t₀ t₁),
        HasDerivAt y (quasiAffineA A₀ A_mul (v s) (y s) + B (v s) (u s)) s := by
      rw [ae_restrict_iff' measurableSet_Icc]
      refine Filter.Eventually.of_forall fun s hs ↦ ?_
      have hlin : HasDerivAt y (x₂ - x₁) s := by
        simpa [y] using (((hasDerivAt_id s).sub_const t₀).smul_const (x₂ - x₁)).const_add x₁
      have hu_s : B (v s) (u s) = (x₂ - x₁) - quasiAffineA A₀ A_mul (v s) (y s) := by
        dsimp only [B, u, u_raw]; rw [ContinuousLinearMap.id_apply, Set.indicator_of_mem hs]
      rwa [hu_s, add_sub_cancel]
    have hsol := (ODE.l1VariationOfConstants_eq_iff_ae_hasDerivAt
      (show t₀ ≤ t₁ by dsimp [t₁]; linarith)
      (left_mem_Icc.mpr (by dsimp [t₁]; linarith)) hAv hBu x₁).mp
      ⟨hy_lip.lipschitzOnWith.absolutelyContinuousOnInterval, by simp [y], hy_deriv⟩
    rw [controlTrajectory_def, ← hsol t₁ (right_mem_Icc.mpr (by dsimp [t₁]; linarith))]
    dsimp [y, t₁]; simp
  have h_acc : IsLocallyAccessible (quasiAffineSysPhi A₀ A_mul B)
      (admissiblePairControls U V) := by
    rw [isLocallyAccessible_def]; intro x S hS
    let t : ℝ := min S 1
    have ht_pos : 0 < t := lt_min hS zero_lt_one
    have ht_le : t ≤ S := min_le_left S 1
    let φ := quasiAffineSysPhi A₀ A_mul B
    let 𝒲 := admissiblePairControls U V
    let A₀_id : Euc 1 →L[ℝ] Euc 1 := ContinuousLinearMap.id ℝ (Euc 1)
    have hA_zero : (fun s : ℝ ↦ quasiAffineA A₀ A_mul ((0 : ℝ → Euc 1) s)) = fun _ ↦ A₀_id := by
      ext1 s; exact (hA_eq 0 s).trans (by simp [A₀_id])
    have hprop_zero (a b : ℝ) :
        ODE.l1LinearPropagator (fun s ↦ quasiAffineA A₀ A_mul ((0 : ℝ → Euc 1) s)) a b =
          Real.exp (a - b) • A₀_id := by
      rw [hA_zero]; ext1 z
      let w : ℝ → Euc 1 := fun r ↦ Real.exp (r - b) • z
      have hw_cont : ContinuousOn w (uIcc b a) :=
        (Real.continuous_exp.comp (continuous_id.sub continuous_const)).smul
          continuous_const |>.continuousOn
      have hw_int : ∀ r ∈ uIcc b a, w r = w b + ∫ τ in b..r, A₀_id (w τ) := fun r _ ↦ by
        have hder : ∀ τ ∈ uIcc b r, HasDerivAt w (A₀_id (w τ)) τ := fun τ _ ↦ by
          simpa [w, A₀_id] using (show HasDerivAt (fun ξ : ℝ ↦ Real.exp (ξ - b))
            (Real.exp (τ - b)) τ by simpa using ((hasDerivAt_id τ).sub_const b).exp).smul_const z
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
          ((A₀_id.continuous.comp ((Real.continuous_exp.comp
            (continuous_id.sub continuous_const)).smul continuous_const)).intervalIntegrable b r)
        rw [hftc]; abel
      have hsol := (ODE.eq_l1LinearPropagator_apply (A := fun _ ↦ A₀_id)
        aestronglyMeasurable_const
        (integrableOn_const (hs := isCompact_uIcc.measure_lt_top.ne)) hw_cont hw_int).symm
      simpa [w, sub_self, Real.exp_zero, one_smul, A₀_id] using hsol
    have hconst_traj (c z : Euc 1) (τ : ℝ) :
        φ τ z (fun _ ↦ c, (0 : ℝ → Euc 1)) = Real.exp τ • z + (Real.exp τ - 1) • c := by
      dsimp only [φ]
      rw [quasiAffineSysPhi_def, quasiAffineTrajectory_eq_propagator_add_integral, hprop_zero,
        sub_zero, smul_apply]
      have hB_c (s : ℝ) : B ((0 : ℝ → Euc 1) s) c = c := by simp [B]
      simp only [hprop_zero, hB_c, smul_apply]
      have hint : ∫ s in (0 : ℝ)..τ, Real.exp (τ - s) • A₀_id c =
          (∫ s in (0 : ℝ)..τ, Real.exp (τ - s)) • c := by
        simp only [A₀_id, ContinuousLinearMap.id_apply]
        exact intervalIntegral.integral_smul_const _ _
      have hcalc : ∫ s in (0 : ℝ)..τ, Real.exp (τ - s) = Real.exp τ - 1 := by
        have hd : ∀ s ∈ uIcc (0 : ℝ) τ,
            HasDerivAt (fun r ↦ -Real.exp (τ - r)) (Real.exp (τ - s)) s := fun s _ ↦ by
          have hd0 : HasDerivAt (fun r : ℝ ↦ Real.exp (τ - r)) (-Real.exp (τ - s)) s := by
            simpa using ((hasDerivAt_const s τ).sub (hasDerivAt_id s)).exp
          simpa using hd0.fun_neg
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((Real.continuous_exp.comp
          (continuous_const.sub continuous_id)).intervalIntegrable 0 τ)]
        ring_nf; simp [Real.exp_zero]
      rw [hint, hcalc]; simp [A₀_id]
    have hreach_ball : Metric.ball (Real.exp t • x) (Real.exp t - 1) ⊆
        sysReachableUpTo φ 𝒲 t x := by
      intro z hz
      have hexp_pos : 0 < Real.exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht_pos)
      rw [Metric.mem_ball, dist_eq_norm] at hz
      let c : Euc 1 := (Real.exp t - 1)⁻¹ • (z - Real.exp t • x)
      have hc_mem : c ∈ U := by
        rw [Metric.mem_closedBall, dist_zero_right]
        dsimp only [c]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hexp_pos.le)]
        exact (inv_mul_le_iff₀ hexp_pos).mpr (by simpa [mul_one] using hz.le)
      refine mem_sysReachableUpTo_iff.mpr ⟨t, ⟨ht_pos.le, le_rfl⟩,
        ((fun _ : ℝ ↦ c), (0 : ℝ → Euc 1)), (mem_admissiblePairControls_iff).mpr
          ⟨const_mem_admissibleControls hc_mem, zero_mem_admissibleControls hV_0⟩, ?_⟩
      rw [hconst_traj, smul_smul, mul_inv_cancel₀ hexp_pos.ne', one_smul, add_sub_cancel]
    have hctrl_ball : Metric.ball (Real.exp (-t) • x) (1 - Real.exp (-t)) ⊆
        sysControllableUpTo φ 𝒲 t x := by
      intro z hz
      have hden_pos : 0 < 1 - Real.exp (-t) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht_pos))
      have hexp_sub_pos : 0 < Real.exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht_pos)
      rw [Metric.mem_ball, dist_eq_norm] at hz
      let c : Euc 1 := (Real.exp t - 1)⁻¹ • (x - Real.exp t • z)
      have hc_mem : c ∈ U := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hrel : x - Real.exp t • z = Real.exp t • (Real.exp (-t) • x - z) := by
          rw [smul_sub, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
        have hfac : (Real.exp t - 1)⁻¹ * Real.exp t = (1 - Real.exp (-t))⁻¹ := by
          have h1 : Real.exp t - 1 = Real.exp t * (1 - Real.exp (-t)) := by
            rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
          rw [h1, mul_inv, mul_right_comm, inv_mul_cancel₀ (Real.exp_pos t).ne', one_mul]
        dsimp only [c]; rw [hrel, smul_smul, hfac, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hden_pos.le)]
        exact (inv_mul_le_iff₀ hden_pos).mpr (by rw [norm_sub_rev]; simpa [mul_one] using hz.le)
      refine mem_sysControllableUpTo_iff.mpr ⟨t, ⟨ht_pos.le, le_rfl⟩,
        ((fun _ : ℝ ↦ c), (0 : ℝ → Euc 1)), (mem_admissiblePairControls_iff).mpr
          ⟨const_mem_admissibleControls hc_mem, zero_mem_admissibleControls hV_0⟩, ?_⟩
      rw [hconst_traj, smul_smul, mul_inv_cancel₀ hexp_sub_pos.ne', one_smul, add_sub_cancel]
    have hreach_up : sysReachableUpTo φ 𝒲 t x ⊆ sysReachableUpTo φ 𝒲 S x := fun y hy ↦ by
      obtain ⟨τ, hτ, w, hw, rfl⟩ := mem_sysReachableUpTo_iff.mp hy
      exact mem_sysReachableUpTo_iff.mpr ⟨τ, ⟨hτ.1, hτ.2.trans ht_le⟩, w, hw, rfl⟩
    have hctrl_up : sysControllableUpTo φ 𝒲 t x ⊆ sysControllableUpTo φ 𝒲 S x := fun y hy ↦ by
      obtain ⟨τ, hτ, w, hw, rfl⟩ := mem_sysControllableUpTo_iff.mp hy
      exact mem_sysControllableUpTo_iff.mpr ⟨τ, ⟨hτ.1, hτ.2.trans ht_le⟩, w, hw, rfl⟩
    refine ⟨⟨Real.exp t • x, interior_mono (hreach_ball.trans hreach_up) ?_⟩,
        ⟨Real.exp (-t) • x, interior_mono (hctrl_ball.trans hctrl_up) ?_⟩⟩
    · rw [Metric.isOpen_ball.interior_eq]
      exact Metric.mem_ball_self (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht_pos))
    · rw [Metric.isOpen_ball.interior_eq]
      exact Metric.mem_ball_self (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht_pos)))
  have h_hyp : ∀ (T_v : ℝ) [Fact (0 < T_v)] (v : ℝ → Euc 1) (hv : v ∈ admissibleControls V)
      (hv_per : Function.Periodic v T_v),
        (0 : ℝ) ∉ floquetExponents (fun s ↦ quasiAffineA A₀ A_mul (v s))
          (locallyIntegrable_quasiAffineA_of_memLp A₀ A_mul (mem_admissibleControls_iff.mp hv).1)
          T_v (periodic_quasiAffineA_comp A₀ A_mul hv_per) := by
    intro T_v _ v hv hv_per h0
    have hTv : 0 < T_v := Fact.out
    let A_v := fun s ↦ quasiAffineA A₀ A_mul (v s)
    have hAv : LocallyIntegrable A_v volume :=
      locallyIntegrable_quasiAffineA_of_memLp A₀ A_mul (mem_admissibleControls_iff.mp hv).1
    have hAper : Function.Periodic A_v T_v := periodic_quasiAffineA_comp A₀ A_mul hv_per
    obtain ⟨μ, hμ_root, hμ_norm⟩ := (zero_mem_floquetExponents_iff).mp h0
    let M₀ : Euc 1 →L[ℝ] Euc 1 := (monodromyAt A_v hAv T_v hAper 0 : Euc 1 →L[ℝ] Euc 1)
    let e₀ : Euc 1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    have he₀_norm : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e₀]
    have he₀_apply : e₀.ofLp 0 = 1 := rfl
    have hM₀_eq : M₀ = (M₀ e₀).ofLp 0 • ContinuousLinearMap.id ℝ (Euc 1) := by
      ext1 z
      have hz : z = z.ofLp 0 • e₀ := by ext i; rw [Fin.eq_zero i]; simp [he₀_apply]
      conv_lhs => rw [hz, map_smul]
      ext i; rw [Fin.eq_zero i]; simp [smul_eq_mul, mul_comm]
    have hM₀_eig : |((M₀ e₀).ofLp 0)| = 1 := by
      let c : ℝ := (M₀ e₀).ofLp 0
      have hc_lin : (M₀ : Module.End ℝ (Euc 1)) = c • LinearMap.id := by
        ext1 z; rw [hM₀_eq]; simp [c]
      have hchar : ((monodromyAt A_v hAv T_v hAper 0 : Euc 1 →L[ℝ] Euc 1) :
          Module.End ℝ (Euc 1)).charpoly = Polynomial.X - Polynomial.C c := by
        change (M₀ : Module.End ℝ (Euc 1)).charpoly = Polynomial.X - Polynomial.C c
        rw [hc_lin, show (c • (LinearMap.id : Module.End ℝ (Euc 1))) =
            (0 : Module.End ℝ (Euc 1)) - (-c) • (1 : Module.End ℝ (Euc 1)) by
          rw [zero_sub, neg_smul, neg_neg]; rfl,
          LinearMap.charpoly_sub_smul (0 : Module.End ℝ (Euc 1)) (-c),
          LinearMap.charpoly_zero]
        have hfint : Module.finrank ℝ (Euc 1) = 1 := finrank_euclideanSpace_fin
        rw [hfint, pow_one, Polynomial.X_comp, Polynomial.C_neg]; ring
      have hμ_root' : Polynomial.aeval μ ((monodromyAt A_v hAv T_v hAper 0 :
          Euc 1 →L[ℝ] Euc 1) : Module.End ℝ (Euc 1)).charpoly = 0 := hμ_root
      rw [hchar, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at hμ_root'
      have hnorm_c : ‖(c : ℂ)‖ = 1 := by simpa [hμ_root'] using hμ_norm
      simpa [Complex.norm_real, Real.norm_eq_abs] using hnorm_c
    have hM₀_norm : ‖M₀ e₀‖ = 1 := by
      have heq : M₀ e₀ = (M₀ e₀).ofLp 0 • e₀ := by
        ext i; rw [Fin.eq_zero i]; simp [he₀_apply]
      rw [heq, norm_smul, Real.norm_eq_abs, hM₀_eig, he₀_norm, mul_one]
    have hM₀_prop : M₀ = ODE.l1LinearPropagator A_v T_v 0 := by
      dsimp only [M₀]; rw [monodromyAt_zero]; rfl
    let z : ℝ → Euc 1 := fun s ↦ ODE.l1LinearPropagator A_v s 0 e₀
    have hAv_icc : IntegrableOn A_v (Icc 0 T_v) volume :=
      hAv.integrableOn_isCompact isCompact_Icc
    have hz_ac : AbsolutelyContinuousOnInterval z 0 T_v :=
      (ContinuousLinearMap.apply ℝ (Euc 1) e₀).lipschitzWith.comp_absolutelyContinuousOnInterval
        (ODE.absolutelyContinuousOnInterval_l1LinearPropagator hTv.le
          hAv_icc.aestronglyMeasurable hAv_icc.norm (left_mem_Icc.mpr hTv.le))
    have hz_deriv : ∀ᵐ s ∂volume.restrict (Icc 0 T_v), HasDerivAt z (A_v s (z s)) s := by
      filter_upwards [ODE.ae_hasDerivAt_l1LinearPropagator hTv.le hAv_icc.aestronglyMeasurable
        hAv_icc.norm (left_mem_Icc.mpr hTv.le)] with s hs
      simpa [z] using hs.clm_apply (hasDerivAt_const s e₀)
    have hloz := ODE.mul_exp_neg_integral_logNorm_le_norm hTv.le hAv_icc.aestronglyMeasurable
      hAv_icc.norm hz_ac hz_deriv T_v (right_mem_Icc.mpr hTv.le)
    have hneg_log_ae : ∀ᵐ s ∂volume, (-A_v s).logNorm ≤ -(3 / 4 : ℝ) := by
      filter_upwards [(mem_admissibleControls_iff.mp hv).2] with s hs
      have hv_norm : ‖v s‖ ≤ 1 / 2 := by
        simpa [V, Metric.mem_closedBall, dist_zero_right] using hs
      have hv0_abs : |(v s).ofLp 0| ≤ 1 / 2 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (v s) 0).trans hv_norm
      have hc_ge : (3 / 4 : ℝ) ≤ 1 + (1 / 2 : ℝ) * (v s).ofLp 0 := by
        linarith [(abs_le.mp hv0_abs).1]
      have hneg_eq :
          -A_v s = (-(1 + (1 / 2 : ℝ) * (v s).ofLp 0)) • (1 : Euc 1 →L[ℝ] Euc 1) := by
        dsimp only [A_v]; rw [hA_eq v s, neg_smul]; rfl
      rw [hneg_eq, ContinuousLinearMap.logNorm_smul_one]; linarith
    have hint_le : ∫ s in (0 : ℝ)..T_v, (-A_v s).logNorm ≤ -((3 / 4 : ℝ) * T_v) := by
      have hint_l : IntervalIntegrable (fun s ↦ (-A_v s).logNorm) volume 0 T_v :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hTv.le).mpr
          (ODE.integrableOn_neg_logNorm hAv_icc.aestronglyMeasurable hAv_icc.norm)
      calc ∫ s in (0 : ℝ)..T_v, (-A_v s).logNorm
          ≤ ∫ _ in (0 : ℝ)..T_v, (-(3 / 4 : ℝ)) := intervalIntegral.integral_mono_ae_restrict
            hTv.le hint_l intervalIntegrable_const (ae_restrict_of_ae hneg_log_ae)
        _ = -((3 / 4 : ℝ) * T_v) := by simp [smul_eq_mul]; ring
    have hgt1 : (1 : ℝ) < ‖M₀ e₀‖ := by
      have hza : ‖z 0‖ = 1 := by simp [z, he₀_norm]
      have hzb : z T_v = M₀ e₀ := by rw [hM₀_prop]
      rw [hza, one_mul, hzb] at hloz
      exact (Real.one_lt_exp_iff.mpr
        (by linarith [mul_pos (show (0 : ℝ) < 3 / 4 by norm_num) hTv])).trans_le hloz
    linarith [hM₀_norm, hgt1]
  obtain ⟨D₀, hD₀_cs, -, h0_int_D₀, _⟩ :=
    exists_quasiAffine_controlSet_superset_periodic A₀ A_mul B hU hV hU_0 hV_0 hB h_ctrl h_acc
  obtain ⟨D, hD_cs, _, hD_uniq, hD_up, _, _, _⟩ :=
    quasiAffine_poincare_unique_controlSet A₀ A_mul B hU hV hU_conv hU_0 hV_0 hB h_ctrl h_acc h_hyp
  exact ⟨hU, hV, hU_conv, hU_0, hV_0, hB, h_ctrl, h_acc, h_hyp, D, hD_cs,
    (hD_uniq D₀ hD₀_cs ⟨0, h0_int_D₀⟩) ▸ h0_int_D₀, hD_uniq, hD_up⟩

end NonVacuityWitness

end Papers.arxiv_2212_05308
