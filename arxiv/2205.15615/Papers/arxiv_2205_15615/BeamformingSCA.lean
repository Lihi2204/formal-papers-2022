module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zixiang Ren, Xianxin Song, Yuan Fang, Ling
   Qiu, Jie Xu, "Fundamental CRB-Rate Tradeoff in Multi-antenna Multicast Channel with ISAC",
   arXiv:2205.15615 (v1), https://arxiv.org/abs/2205.15615. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2205_15615.JointBeamforming
public import Papers.arxiv_2205_15615.TradeoffRegion

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Successive Convex Approximation and Bisection Algorithm for Joint ISAC Beamforming

This module formalizes the linearized convex subproblems, bisection threshold search, and
successive convex approximation (SCA) iteration and convergence analysis for joint communication
and sensing beamforming in multi-antenna multicast ISAC channels under standard Lean axioms.

## Main declarations

* `MulticastISACChannel.IsP22Feasible`, `MulticastISACChannel.p23FeasibleSet`,
  `MulticastISACChannel.convex_p23FeasibleSet`, `MulticastISACChannel.p23FeasibleSet_anti`,
  `MulticastISACChannel.isCompact_p23FeasibleSet`, `MulticastISACChannel.exists_p22Optimal`,
  `MulticastISACChannel.mem_p23FeasibleSet_iff_le_p22OptT`: linearized inner subproblem
  feasibility, convexity and compactness of the fixed-threshold feasibility set, attainment of the
  supremum SINR threshold, and exact sublevel threshold characterization.
* `bisectionStep`, `bisectionInterval`, `bisectionInterval_width`,
  `bisection_interval_width_tendsto`, `bisectionInterval_tendsto_tOpt`,
  `MulticastISACChannel.bisection_p22_tendsto`: bisection search interval sequence, geometric width
  contraction, and endpoint convergence to the optimal linearized-subproblem threshold.
* `MulticastISACChannel.scaStep`, `MulticastISACChannel.scaIterate`,
  `MulticastISACChannel.scaIterate_feasible_p21`, `MulticastISACChannel.scaIterate_t_monotone`,
  `MulticastISACChannel.scaIterate_t_tendsto`,
  `MulticastISACChannel.scaIterate_exists_subseq_limit`,
  `MulticastISACChannel.scaIterate_converges`,
  `MulticastISACChannel.bisection_scaIterate_tendsto`: SCA outer iteration from any feasible
  initial point `init`, feasibility preservation, monotone objective improvement above `init.2.2`,
  subsequential convergence to a feasible joint beamforming solution under `ch.crbMin ≤ Γbar`, and
  unconditional inner bisection convergence at every outer SCA step.

## Source correspondence

Corresponds to the second half of Section IV (Joint Communication and Sensing Beamforming) of
Zixiang Ren, Xianxin Song, Yuan Fang, Ling Qiu, and Jie Xu, *Fundamental CRB-Rate Tradeoff in
Multi-antenna Multicast Channel with ISAC* (`arXiv:2205.15615v1`):
* Approximate subproblem `(P2.2.i)` and convex feasibility subproblem `(P2.3.i)`:
  `MulticastISACChannel.IsP22Feasible`, `MulticastISACChannel.p23FeasibleSet`,
  `MulticastISACChannel.convex_p23FeasibleSet`, `MulticastISACChannel.isCompact_p23FeasibleSet`,
  `MulticastISACChannel.exists_p22Optimal`, and
  `MulticastISACChannel.mem_p23FeasibleSet_iff_le_p22OptT`.
* Bisection search over `t` for solving `(P2.2.i)` via `(P2.3.i)`: `bisectionStep`,
  `bisectionInterval`, `bisectionInterval_tendsto_tOpt`,
  `MulticastISACChannel.bisection_p22_tendsto`, and
  `MulticastISACChannel.bisection_scaIterate_tendsto`.
* Iterative SCA algorithm from an initial feasible point and monotone convergence:
  `MulticastISACChannel.scaStep`, `MulticastISACChannel.scaIterate`,
  `MulticastISACChannel.scaIterate_feasible_p21`, `MulticastISACChannel.scaIterate_t_monotone`,
  `MulticastISACChannel.scaIterate_t_tendsto`,
  `MulticastISACChannel.scaIterate_exists_subseq_limit`, and
  `MulticastISACChannel.scaIterate_converges`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_15615

open Matrix
open scoped ComplexOrder MatrixOrder

namespace MulticastISACChannel

/-! ### 1. Linearized Subproblem and Convex Feasibility Set -/

/-- Feasibility predicate for the linearized successive convex approximation subproblem around
local reference beamformer `wRef`. -/
def IsP22Feasible (ch : MulticastISACChannel) (wRef : Fin ch.nt → ℂ) (Γbar : ℝ)
    (w : Fin ch.nt → ℂ) (Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) (t : ℝ) : Prop :=
  (∀ k : Fin ch.numUsers,
    t ≤ ch.taylorPsi wRef w k /
      (ch.channelQuad Sx k - ch.taylorPsi wRef w k + ch.sigmaSq)) ∧
    ch.crb Sx ≤ ↑Γbar ∧ ch.powerTrace Sx ≤ ch.power ∧
    (Sx - Matrix.vecMulVec w (star w)).PosSemidef

theorem isP22Feasible_def (ch : MulticastISACChannel) (wRef : Fin ch.nt → ℂ) (Γbar : ℝ)
    (w : Fin ch.nt → ℂ) (Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) (t : ℝ) :
    ch.IsP22Feasible wRef Γbar w Sx t =
      ((∀ k : Fin ch.numUsers,
        t ≤ ch.taylorPsi wRef w k /
          (ch.channelQuad Sx k - ch.taylorPsi wRef w k + ch.sigmaSq)) ∧
        ch.crb Sx ≤ ↑Γbar ∧ ch.powerTrace Sx ≤ ch.power ∧
        (Sx - Matrix.vecMulVec w (star w)).PosSemidef) :=
  rfl

@[simp, grind =]
theorem isP22Feasible_iff (ch : MulticastISACChannel) (wRef : Fin ch.nt → ℂ) (Γbar : ℝ)
    (w : Fin ch.nt → ℂ) (Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) (t : ℝ) :
    ch.IsP22Feasible wRef Γbar w Sx t ↔
      (∀ k : Fin ch.numUsers,
        t ≤ ch.taylorPsi wRef w k /
          (ch.channelQuad Sx k - ch.taylorPsi wRef w k + ch.sigmaSq)) ∧
        ch.crb Sx ≤ ↑Γbar ∧ ch.powerTrace Sx ≤ ch.power ∧
        (Sx - Matrix.vecMulVec w (star w)).PosSemidef :=
  Iff.rfl

theorem isP22Feasible_iff_linear (ch : MulticastISACChannel) (wRef : Fin ch.nt → ℂ)
    (Γbar : ℝ) (w : Fin ch.nt → ℂ) (Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) (t : ℝ)
    (hσ : 0 < ch.sigmaSq) :
    ch.IsP22Feasible wRef Γbar w Sx t ↔
      (∀ k : Fin ch.numUsers,
        0 ≤ (1 + t) * ch.taylorPsi wRef w k - t * ch.channelQuad Sx k - t * ch.sigmaSq) ∧
        ch.crb Sx ≤ ↑Γbar ∧ ch.powerTrace Sx ≤ ch.power ∧
        (Sx - Matrix.vecMulVec w (star w)).PosSemidef := by
  rw [isP22Feasible_iff]
  constructor
  · rintro ⟨hsinr, hcrb, hpow, hSs⟩
    refine ⟨fun k ↦ ?_, hcrb, hpow, hSs⟩
    have hD : 0 < ch.channelQuad Sx k - ch.taylorPsi wRef w k + ch.sigmaSq := by
      have h := ch.sca_denom_pos (wRef := wRef) hSs k
      linarith
    have hmul : t * (ch.channelQuad Sx k - ch.taylorPsi wRef w k + ch.sigmaSq) ≤
        ch.taylorPsi wRef w k :=
      (le_div_iff₀ hD).mp (hsinr k)
    linarith
  · rintro ⟨hlin, hcrb, hpow, hSs⟩
    refine ⟨fun k ↦ ?_, hcrb, hpow, hSs⟩
    have hD : 0 < ch.channelQuad Sx k - ch.taylorPsi wRef w k + ch.sigmaSq := by
      have h := ch.sca_denom_pos (wRef := wRef) hSs k
      linarith
    rw [le_div_iff₀ hD]
    linarith [hlin k]

theorem isP22Feasible_to_isP21Feasible (ch : MulticastISACChannel)
    {wRef : Fin ch.nt → ℂ} {Γbar : ℝ} {w : Fin ch.nt → ℂ}
    {Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ} {t : ℝ} (hσ : 0 < ch.sigmaSq)
    (h : ch.IsP22Feasible wRef Γbar w Sx t) :
    ch.IsP21Feasible Γbar w Sx t :=
  ⟨fun k ↦ le_trans (h.1 k) (ch.scaSinr_le_beamformingSinr h.2.2.2 hσ k), h.2⟩

/-- Convex feasibility set of pairs `(w, Sx)` satisfying `IsP22Feasible` for fixed reference
beamformer `wRef`, CRB threshold `Γbar`, and target SINR level `t`. -/
def p23FeasibleSet (ch : MulticastISACChannel) (wRef : Fin ch.nt → ℂ)
    (Γbar t : ℝ) : Set ((Fin ch.nt → ℂ) × Matrix (Fin ch.nt) (Fin ch.nt) ℂ) :=
  {p | ch.IsP22Feasible wRef Γbar p.1 p.2 t}

theorem p23FeasibleSet_def (ch : MulticastISACChannel) (wRef : Fin ch.nt → ℂ)
    (Γbar t : ℝ) :
    ch.p23FeasibleSet wRef Γbar t = {p | ch.IsP22Feasible wRef Γbar p.1 p.2 t} :=
  rfl

@[simp, grind =]
theorem mem_p23FeasibleSet_iff (ch : MulticastISACChannel) (wRef : Fin ch.nt → ℂ)
    (Γbar t : ℝ) (p : (Fin ch.nt → ℂ) × Matrix (Fin ch.nt) (Fin ch.nt) ℂ) :
    p ∈ ch.p23FeasibleSet wRef Γbar t ↔ ch.IsP22Feasible wRef Γbar p.1 p.2 t :=
  Iff.rfl

private theorem posDef_of_posSemidef_sub_vecMulVec_of_crb_le (ch : MulticastISACChannel)
    {w : Fin ch.nt → ℂ} {Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ} {Γbar : ℝ}
    (hSs : (Sx - Matrix.vecMulVec w (star w)).PosSemidef)
    (hcrb : ch.crb Sx ≤ ↑Γbar) :
    Sx.PosDef ∧ IsUnit Sx ∧ ch.crbReal Sx ≤ Γbar := by
  have hSx_psd : Sx.PosSemidef := by
    have heq : Sx = (Sx - Matrix.vecMulVec w (star w)) + Matrix.vecMulVec w (star w) := by simp
    rw [heq]
    exact hSs.add (Matrix.posSemidef_vecMulVec_self_star w)
  obtain ⟨hSx_pd, hcrb_real⟩ := (ch.crb_le_coe_iff_of_posSemidef hSx_psd Γbar).mp hcrb
  exact ⟨hSx_pd, hSx_pd.isUnit, hcrb_real⟩

private theorem convex_comb_sub_vecMulVec_posSemidef {n : ℕ}
    {w₁ w₂ : Fin n → ℂ} {Sx₁ Sx₂ : Matrix (Fin n) (Fin n) ℂ}
    (h1 : (Sx₁ - Matrix.vecMulVec w₁ (star w₁)).PosSemidef)
    (h2 : (Sx₂ - Matrix.vecMulVec w₂ (star w₂)).PosSemidef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ((a • Sx₁ + b • Sx₂) -
      Matrix.vecMulVec (a • w₁ + b • w₂) (star (a • w₁ + b • w₂))).PosSemidef := by
  have hid :
      (a • Sx₁ + b • Sx₂) -
          Matrix.vecMulVec (a • w₁ + b • w₂) (star (a • w₁ + b • w₂)) =
        a • (Sx₁ - Matrix.vecMulVec w₁ (star w₁)) +
          b • (Sx₂ - Matrix.vecMulVec w₂ (star w₂)) +
          (a * b) • Matrix.vecMulVec (w₁ - w₂) (star (w₁ - w₂)) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.star_apply, Complex.real_smul,
      star_add, star_sub, star_smul, star_trivial, Complex.ofReal_mul]
    have habc : (b : ℂ) = 1 - (a : ℂ) := by exact_mod_cast eq_sub_iff_add_eq'.mpr hab
    rw [habc]
    ring
  rw [hid]
  exact ((h1.smul ha).add (h2.smul hb)).add
    ((Matrix.posSemidef_vecMulVec_self_star (w₁ - w₂)).smul (mul_nonneg ha hb))

/-- Convexity of `p23FeasibleSet wRef Γbar t` for all target SINR thresholds `t : ℝ`. -/
theorem convex_p23FeasibleSet (ch : MulticastISACChannel) (hσ : 0 < ch.sigmaSq)
    (hσr : 0 ≤ ch.sigmaRSq) (wRef : Fin ch.nt → ℂ) (Γbar t : ℝ) :
    Convex ℝ (ch.p23FeasibleSet wRef Γbar t) := by
  rw [convex_iff_forall_pos]
  rintro ⟨w₁, Sx₁⟩ h1 ⟨w₂, Sx₂⟩ h2 a b ha hb hab
  rw [mem_p23FeasibleSet_iff] at h1 h2 ⊢
  dsimp only at h1 h2 ⊢
  have h1_lin := (ch.isP22Feasible_iff_linear wRef Γbar w₁ Sx₁ t hσ).mp h1
  have h2_lin := (ch.isP22Feasible_iff_linear wRef Γbar w₂ Sx₂ t hσ).mp h2
  have hSs_comb := convex_comb_sub_vecMulVec_posSemidef h1.2.2.2 h2.2.2.2 ha.le hb.le hab
  have hpow_comb : ch.powerTrace (a • Sx₁ + b • Sx₂) ≤ ch.power := by
    rw [powerTrace_add, powerTrace_smul, powerTrace_smul]
    have h12 : a * ch.powerTrace Sx₁ + b * ch.powerTrace Sx₂ ≤ a * ch.power + b * ch.power :=
      add_le_add (mul_le_mul_of_nonneg_left h1.2.2.1 ha.le)
        (mul_le_mul_of_nonneg_left h2.2.2.1 hb.le)
    rw [← add_mul, hab, one_mul] at h12
    exact h12
  obtain ⟨hSx1_pd, _, hcrb1_real⟩ :=
    ch.posDef_of_posSemidef_sub_vecMulVec_of_crb_le h1.2.2.2 h1.2.1
  obtain ⟨hSx2_pd, _, hcrb2_real⟩ :=
    ch.posDef_of_posSemidef_sub_vecMulVec_of_crb_le h2.2.2.2 h2.2.1
  have hSx_comb_pd : (a • Sx₁ + b • Sx₂).PosDef := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact (hSx1_pd.smul (RCLike.ofReal_pos.mpr ha)).add (hSx2_pd.smul (RCLike.ofReal_pos.mpr hb))
  have hcrb_comb : ch.crb (a • Sx₁ + b • Sx₂) ≤ ↑Γbar := by
    rw [ch.crb_eq_coe_of_posDef hSx_comb_pd, WithTop.coe_le_coe, crbReal_def]
    have hcoeff_nn : 0 ≤ (ch.nr : ℝ) * ch.sigmaRSq / ch.radarSamples := by positivity
    have hmul_le :
        (ch.nr : ℝ) * ch.sigmaRSq / ch.radarSamples * ((a • Sx₁ + b • Sx₂)⁻¹).trace.re ≤
          (ch.nr : ℝ) * ch.sigmaRSq / ch.radarSamples *
            (a * (Sx₁⁻¹).trace.re + b * (Sx₂⁻¹).trace.re) :=
      mul_le_mul_of_nonneg_left
        (hSx1_pd.trace_inv_convex_comb_le hSx2_pd ha.le hb.le hab) hcoeff_nn
    rw [crbReal_def] at hcrb1_real hcrb2_real
    have h12 : a * ch.crbReal Sx₁ + b * ch.crbReal Sx₂ ≤ a * Γbar + b * Γbar :=
      add_le_add (mul_le_mul_of_nonneg_left hcrb1_real ha.le)
        (mul_le_mul_of_nonneg_left hcrb2_real hb.le)
    rw [← add_mul, hab, one_mul, crbReal_def, crbReal_def] at h12
    linarith
  change ch.IsP22Feasible wRef Γbar (a • w₁ + b • w₂) (a • Sx₁ + b • Sx₂) t
  rw [ch.isP22Feasible_iff_linear wRef Γbar (a • w₁ + b • w₂) (a • Sx₁ + b • Sx₂) t hσ]
  refine ⟨fun k ↦ ?_, hcrb_comb, hpow_comb, hSs_comb⟩
  rw [ch.taylorPsi_convex_comb wRef w₁ w₂ hab k, channelQuad_add, channelQuad_smul,
    channelQuad_smul]
  have hk1 := h1_lin.1 k
  have hk2 := h2_lin.1 k
  have hlin_comb :
      (1 + t) * (a * ch.taylorPsi wRef w₁ k + b * ch.taylorPsi wRef w₂ k) -
          t * (a * ch.channelQuad Sx₁ k + b * ch.channelQuad Sx₂ k) - t * ch.sigmaSq =
        a * ((1 + t) * ch.taylorPsi wRef w₁ k - t * ch.channelQuad Sx₁ k - t * ch.sigmaSq) +
          b * ((1 + t) * ch.taylorPsi wRef w₂ k - t * ch.channelQuad Sx₂ k - t * ch.sigmaSq) := by
    have hb_eq : b = 1 - a := eq_sub_iff_add_eq'.mpr hab
    rw [hb_eq]
    ring
  rw [hlin_comb]
  exact add_nonneg (mul_nonneg ha.le hk1) (mul_nonneg hb.le hk2)

theorem p23FeasibleSet_anti (ch : MulticastISACChannel) (wRef : Fin ch.nt → ℂ)
    (Γbar : ℝ) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    ch.p23FeasibleSet wRef Γbar t₂ ⊆ ch.p23FeasibleSet wRef Γbar t₁ := by
  intro p hp
  rw [mem_p23FeasibleSet_iff] at hp ⊢
  exact ⟨fun k ↦ le_trans ht (hp.1 k), hp.2⟩

private lemma single_dotProduct_mulVec_single {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (a b : Fin n) (c d : ℂ) :
    Pi.single a c ⬝ᵥ (M *ᵥ Pi.single b d) = c * M a b * d := by
  simp only [dotProduct, mulVec, Pi.single_apply, ite_mul, zero_mul, Finset.mem_univ,
    ↓reduceIte, mul_ite, mul_zero, Finset.sum_ite_eq']
  ring

private lemma posSemidef_entry_norm_le_trace {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.PosSemidef) {B : ℝ} (hB : M.trace.re ≤ B) (i j : Fin n) :
    ‖M i j‖ ≤ B := by
  have hdiag_nn : ∀ k : Fin n, 0 ≤ (M k k).re := by
    intro k
    let e : Fin n → ℂ := Pi.single k 1
    have h := hM.re_dotProduct_nonneg e
    have h1 : star e = e := by
      ext a
      simp only [e, Pi.star_apply, Pi.single_apply]
      split_ifs <;> simp
    rw [h1] at h
    dsimp only [e] at h
    rw [single_dotProduct_mulVec_single, one_mul, mul_one] at h
    exact h
  have htr_eq : M.trace.re = ∑ k : Fin n, (M k k).re := by
    simp [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  have hdiag_le : ∀ k : Fin n, (M k k).re ≤ B := fun k ↦
    le_trans (Finset.single_le_sum (fun a _ ↦ hdiag_nn a) (Finset.mem_univ k)) (by linarith)
  by_cases hij : i = j
  · subst hij
    have him : (M i i).im = 0 := by
      have hconj := congrArg Complex.im (hM.1.apply i i)
      simp only [Complex.star_def, Complex.conj_im] at hconj
      linarith
    have hnorm := Complex.norm_le_abs_re_add_abs_im (M i i)
    rw [him, abs_zero, add_zero, abs_of_nonneg (hdiag_nn i)] at hnorm
    exact le_trans hnorm (hdiag_le i)
  · have hquad_re : ∀ z : ℂ, star z * z = 1 →
        0 ≤ (M i i).re + 2 * (z * M i j).re + (M j j).re := by
      intro z hz
      let x : Fin n → ℂ := Pi.single i 1 + Pi.single j z
      have hnonneg : 0 ≤ (star x ⬝ᵥ (M *ᵥ x)).re := hM.re_dotProduct_nonneg x
      have hstar : star x = Pi.single i (1 : ℂ) + Pi.single j (star z) := by
        ext a
        simp only [x, Pi.add_apply, Pi.star_apply, Pi.single_apply, star_add]
        split_ifs <;> simp
      have hquad :
          star x ⬝ᵥ (M *ᵥ x) = M i i + z * M i j + star z * M j i + star z * z * M j j := by
        rw [hstar, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
          single_dotProduct_mulVec_single, single_dotProduct_mulVec_single,
          single_dotProduct_mulVec_single, single_dotProduct_mulVec_single]
        ring
      have hji : star z * M j i = star (z * M i j) := by
        rw [(hM.1.apply j i).symm, ← star_mul, mul_comm]
      rw [hquad, hji, hz, one_mul] at hnonneg
      simp only [Complex.add_re, Complex.star_def, Complex.conj_re] at hnonneg
      linarith
    have hsum2 : (M i i).re + (M j j).re ≤ B := by
      have hle : (M i i).re + (M j j).re ≤ ∑ k : Fin n, (M k k).re :=
        Finset.add_le_sum (fun k _ ↦ hdiag_nn k) (Finset.mem_univ i) (Finset.mem_univ j) hij
      linarith
    have hz1 := hquad_re 1 (by simp)
    have hzm1 := hquad_re (-1) (by simp)
    have hzI := hquad_re Complex.I (by simp)
    have hzmI := hquad_re (-Complex.I) (by simp)
    rw [one_mul] at hz1
    rw [neg_mul, one_mul, Complex.neg_re] at hzm1
    rw [Complex.I_mul_re] at hzI
    rw [neg_mul, Complex.neg_re, Complex.I_mul_re] at hzmI
    have hre_abs : |(M i j).re| ≤ B / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have him_abs : |(M i j).im| ≤ B / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hnorm := Complex.norm_le_abs_re_add_abs_im (M i j)
    linarith

private lemma posSemidef_of_tendsto {n : ℕ} {M : ℕ → Matrix (Fin n) (Fin n) ℂ}
    {L : Matrix (Fin n) (Fin n) ℂ} (hM : ∀ m, (M m).PosSemidef)
    (hLim : Filter.Tendsto M Filter.atTop (nhds L)) :
    L.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun y ↦ ?_⟩
  · ext i j
    have hij : Filter.Tendsto (fun m ↦ M m i j) Filter.atTop (nhds (L i j)) :=
      tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hLim i) j
    have hji : Filter.Tendsto (fun m ↦ star (M m j i)) Filter.atTop (nhds (star (L j i))) :=
      continuous_star.continuousAt.tendsto.comp
        (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hLim j) i)
    have heq : (fun m ↦ star (M m j i)) = fun m ↦ M m i j := funext fun m ↦ (hM m).1.apply i j
    rw [heq] at hji
    exact tendsto_nhds_unique hji hij
  · let f : Matrix (Fin n) (Fin n) ℂ → ℂ := fun A ↦ star y ⬝ᵥ (A *ᵥ y)
    have hf_cont : Continuous f := by
      simp only [f, dotProduct, mulVec, Finset.mul_sum]
      refine continuous_finsetSum Finset.univ fun i _ ↦
        continuous_finsetSum Finset.univ fun j _ ↦ ?_
      have hij : Continuous fun A : Matrix (Fin n) (Fin n) ℂ ↦ A i j :=
        (continuous_apply j).comp (continuous_apply i)
      exact continuous_const.mul (hij.mul continuous_const)
    have hf_lim := hf_cont.continuousAt.tendsto.comp hLim
    have hre : 0 ≤ (f L).re :=
      ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hf_lim)
        (Filter.Eventually.of_forall fun m ↦
          (Complex.nonneg_iff.mp ((hM m).dotProduct_mulVec_nonneg y)).1)
    have him : 0 = (f L).im := by
      have h0 : Filter.Tendsto (fun m ↦ (f (M m)).im) Filter.atTop (nhds 0) := by
        have heq : (fun m ↦ (f (M m)).im) = fun _ ↦ 0 :=
          funext fun m ↦ (Complex.nonneg_iff.mp ((hM m).dotProduct_mulVec_nonneg y)).2.symm
        rw [heq]
        exact tendsto_const_nhds
      exact (tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hf_lim) h0).symm
    exact Complex.nonneg_iff.mpr ⟨hre, him⟩

private lemma p21Feasible_entry_bounds (ch : MulticastISACChannel) (hWP : ch.IsWellPosed)
    {Γbar : ℝ} {w : Fin ch.nt → ℂ} {Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ} {t : ℝ}
    (hP21 : ch.IsP21Feasible Γbar w Sx t) :
    let c : ℝ := (ch.nr : ℝ) * ch.sigmaRSq / ch.radarSamples
    (∀ i, ‖w i‖ ≤ Real.sqrt ch.power) ∧
      (∀ i j, ‖Sx i j‖ ≤ ch.power) ∧
      (∀ i j, ‖Sx⁻¹ i j‖ ≤ Γbar / c) ∧
      IsUnit Sx := by
  intro c
  have hc_pos : 0 < c :=
    div_pos (mul_pos (Nat.cast_pos.mpr hWP.nr_pos) hWP.sigmaRSq_pos)
      (Nat.cast_pos.mpr hWP.radarSamples_pos)
  have hSs : (Sx - Matrix.vecMulVec w (star w)).PosSemidef := hP21.2.2.2
  have hSx_psd : Sx.PosSemidef := by
    have heq : Sx = (Sx - Matrix.vecMulVec w (star w)) + Matrix.vecMulVec w (star w) := by simp
    rw [heq]
    exact hSs.add (Matrix.posSemidef_vecMulVec_self_star w)
  obtain ⟨hSx_pd, hSx_unit, hcrb_real⟩ :=
    ch.posDef_of_posSemidef_sub_vecMulVec_of_crb_le hSs hP21.2.1
  have hw_sum : ∑ i, Complex.normSq (w i) ≤ ch.power := by
    have hss_tr := ch.powerTrace_nonneg hSs
    have hjc : ch.jointCov w (Sx - Matrix.vecMulVec w (star w)) = Sx := by
      rw [jointCov_def, sub_add_cancel]
    have hpow := ch.powerTrace_jointCov w (Sx - Matrix.vecMulVec w (star w))
    rw [hjc] at hpow
    linarith [hP21.2.2.1]
  have hw_norm : ∀ i, ‖w i‖ ≤ Real.sqrt ch.power := fun i ↦ by
    have hle := le_trans (Finset.single_le_sum (fun j _ ↦ Complex.normSq_nonneg (w j))
      (Finset.mem_univ i)) hw_sum
    rw [← Complex.sq_norm] at hle
    exact Real.le_sqrt_of_sq_le hle
  have hinv_psd : Sx⁻¹.PosSemidef := hSx_pd.inv.posSemidef
  have hinv_tr_le : Sx⁻¹.trace.re ≤ Γbar / c := by
    rw [crbReal_def] at hcrb_real
    exact (le_div_iff₀ hc_pos).mpr (by simpa [c, mul_comm] using hcrb_real)
  exact ⟨hw_norm, posSemidef_entry_norm_le_trace hSx_psd hP21.2.2.1,
    posSemidef_entry_norm_le_trace hinv_psd hinv_tr_le, hSx_unit⟩

private noncomputable def closedBallVec (n : ℕ) (R : ℝ) : Set (Fin n → ℂ) :=
  Set.pi Set.univ fun _ ↦ Metric.closedBall 0 R

private noncomputable def closedBallMat (n : ℕ) (R : ℝ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Metric.closedBall 0 R

private lemma isCompact_closedBallVec (n : ℕ) (R : ℝ) : IsCompact (closedBallVec n R) :=
  isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 R

private lemma isCompact_closedBallMat (n : ℕ) (R : ℝ) : IsCompact (closedBallMat n R) :=
  isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 R

private lemma exists_subseq_of_p21Feasible (ch : MulticastISACChannel)
    (hWP : ch.IsWellPosed) (Γbar : ℝ) (w : ℕ → Fin ch.nt → ℂ)
    (Sx : ℕ → Matrix (Fin ch.nt) (Fin ch.nt) ℂ) (t : ℕ → ℝ)
    (hP21 : ∀ m, ch.IsP21Feasible Γbar (w m) (Sx m) (t m)) :
    ∃ (wLim : Fin ch.nt → ℂ) (SxLim : Matrix (Fin ch.nt) (Fin ch.nt) ℂ)
      (φ : ℕ → ℕ), StrictMono φ ∧
        Filter.Tendsto (fun m ↦ (w (φ m), Sx (φ m))) Filter.atTop (nhds (wLim, SxLim)) ∧
        ch.crb SxLim ≤ ↑Γbar ∧ ch.powerTrace SxLim ≤ ch.power ∧
        (SxLim - Matrix.vecMulVec wLim (star wLim)).PosSemidef ∧
        (∀ tLim : ℝ, Filter.Tendsto t Filter.atTop (nhds tLim) →
          ch.IsP21Feasible Γbar wLim SxLim tLim) := by
  let : FirstCountableTopology (Matrix (Fin ch.nt) (Fin ch.nt) ℂ) :=
    inferInstanceAs (FirstCountableTopology (Fin ch.nt → Fin ch.nt → ℂ))
  let c : ℝ := (ch.nr : ℝ) * ch.sigmaRSq / ch.radarSamples
  let Rinv : ℝ := Γbar / c
  have h_bounds := fun m ↦ ch.p21Feasible_entry_bounds hWP (hP21 m)
  have hK_compact :
      IsCompact (closedBallVec ch.nt (Real.sqrt ch.power) ×ˢ
        (closedBallMat ch.nt ch.power ×ˢ closedBallMat ch.nt Rinv)) :=
    (isCompact_closedBallVec ch.nt _).prod
      ((isCompact_closedBallMat ch.nt _).prod (isCompact_closedBallMat ch.nt _))
  have hseq_mem :
      ∀ m, (w m, Sx m, (Sx m)⁻¹) ∈
        closedBallVec ch.nt (Real.sqrt ch.power) ×ˢ
          (closedBallMat ch.nt ch.power ×ˢ closedBallMat ch.nt Rinv) := by
    intro m
    refine ⟨fun i _ ↦ ?_, ⟨fun i _ j _ ↦ ?_, fun i _ j _ ↦ ?_⟩⟩
    · simpa [Metric.mem_closedBall, dist_zero_right] using (h_bounds m).1 i
    · simpa [Metric.mem_closedBall, dist_zero_right] using (h_bounds m).2.1 i j
    · simpa [Metric.mem_closedBall, dist_zero_right] using (h_bounds m).2.2.1 i j
  obtain ⟨⟨wLim, SxLim, Y⟩, _, φ, hφ_mono, hLim⟩ := hK_compact.isSeqCompact hseq_mem
  have hw_lim : Filter.Tendsto (fun m ↦ w (φ m)) Filter.atTop (nhds wLim) :=
    continuous_fst.continuousAt.tendsto.comp hLim
  have hSx_lim : Filter.Tendsto (fun m ↦ Sx (φ m)) Filter.atTop (nhds SxLim) :=
    continuous_fst.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp hLim)
  have hY_lim : Filter.Tendsto (fun m ↦ (Sx (φ m))⁻¹) Filter.atTop (nhds Y) :=
    continuous_snd.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp hLim)
  have hmul_one : SxLim * Y = 1 := by
    ext i j
    have hprod_lim :
        Filter.Tendsto (fun m ↦ ∑ k : Fin ch.nt, Sx (φ m) i k * (Sx (φ m))⁻¹ k j)
          Filter.atTop (nhds (∑ k : Fin ch.nt, SxLim i k * Y k j)) :=
      tendsto_finsetSum Finset.univ fun k _ ↦
        (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hSx_lim i) k).mul
          (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hY_lim k) j)
    have hconst :
        (fun m ↦ ∑ k : Fin ch.nt, Sx (φ m) i k * (Sx (φ m))⁻¹ k j) =
          fun _ ↦ (1 : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) i j := by
      ext m
      have hmul_m : Sx (φ m) * (Sx (φ m))⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (h_bounds (φ m)).2.2.2)
      simpa [Matrix.mul_apply] using congrFun (congrFun hmul_m i) j
    rw [hconst] at hprod_lim
    simpa [Matrix.mul_apply] using tendsto_nhds_unique hprod_lim tendsto_const_nhds
  have hSxLim_unit : IsUnit SxLim := by
    have hdet : SxLim.det * Y.det = 1 := by rw [← det_mul, hmul_one, det_one]
    exact (isUnit_iff_isUnit_det SxLim).mpr (IsUnit.of_mul_eq_one Y.det hdet)
  have hY_eq : Y = SxLim⁻¹ := (Matrix.inv_eq_right_inv hmul_one).symm
  have hcrb_lim : ch.crb SxLim ≤ ↑Γbar := by
    rw [ch.crb_eq_coe_of_isUnit hSxLim_unit, WithTop.coe_le_coe, crbReal_def, ← hY_eq]
    refine le_of_tendsto
      (tendsto_const_nhds.mul (ch.continuous_powerTrace.continuousAt.tendsto.comp hY_lim))
      (Filter.Eventually.of_forall fun m ↦ ?_)
    have hcrb_m := (hP21 (φ m)).2.1
    rw [ch.crb_eq_coe_of_isUnit (h_bounds (φ m)).2.2.2, WithTop.coe_le_coe, crbReal_def] at hcrb_m
    exact hcrb_m
  have hpow_lim : ch.powerTrace SxLim ≤ ch.power :=
    le_of_tendsto (ch.continuous_powerTrace.continuousAt.tendsto.comp hSx_lim)
      (Filter.Eventually.of_forall fun m ↦ (hP21 (φ m)).2.2.1)
  have hSs_lim : (SxLim - Matrix.vecMulVec wLim (star wLim)).PosSemidef := by
    refine posSemidef_of_tendsto (fun m ↦ (hP21 (φ m)).2.2.2) ?_
    change Filter.Tendsto
      (fun m i j ↦ (Sx (φ m) - Matrix.vecMulVec (w (φ m)) (star (w (φ m)))) i j)
      Filter.atTop (nhds fun i j ↦ (SxLim - Matrix.vecMulVec wLim (star wLim)) i j)
    rw [tendsto_pi_nhds]
    refine fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    exact (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hSx_lim i) j).sub
      ((tendsto_pi_nhds.mp hw_lim i).mul
        (continuous_star.continuousAt.tendsto.comp (tendsto_pi_nhds.mp hw_lim j)))
  have hp21_lim :
      ∀ tLim : ℝ, Filter.Tendsto t Filter.atTop (nhds tLim) →
        ch.IsP21Feasible Γbar wLim SxLim tLim := by
    intro tLim htLim
    refine ⟨fun k ↦ ?_, hcrb_lim, hpow_lim, hSs_lim⟩
    have hD_pos : ∀ {A : Matrix (Fin ch.nt) (Fin ch.nt) ℂ} {v : Fin ch.nt → ℂ},
        (A - Matrix.vecMulVec v (star v)).PosSemidef →
        0 < ch.channelQuad A k - Complex.normSq (star (ch.h k) ⬝ᵥ v) + ch.sigmaSq := by
      intro A v hAv
      have hq := ch.channelQuad_nonneg hAv k
      rw [channelQuad_sub, ch.channelQuad_vecMulVec_self v k] at hq
      linarith [hWP.sigmaSq_pos]
    rw [le_div_iff₀ (hD_pos hSs_lim)]
    have hnorm_cont : Continuous fun v : Fin ch.nt → ℂ ↦ Complex.normSq (star (ch.h k) ⬝ᵥ v) :=
      Complex.continuous_normSq.comp
        (continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul (continuous_apply i))
    have hnorm_lim := hnorm_cont.continuousAt.tendsto.comp hw_lim
    have hD_lim :=
      (((ch.continuous_channelQuad k).continuousAt.tendsto.comp hSx_lim).sub hnorm_lim).add
        (tendsto_const_nhds (x := ch.sigmaSq))
    refine le_of_tendsto_of_tendsto ((htLim.comp hφ_mono.tendsto_atTop).mul hD_lim) hnorm_lim
      (Filter.Eventually.of_forall fun m ↦ ?_)
    exact (le_div_iff₀ (hD_pos (hP21 (φ m)).2.2.2)).mp ((hP21 (φ m)).1 k)
  exact ⟨wLim, SxLim, φ, hφ_mono, hw_lim.prodMk_nhds hSx_lim, hcrb_lim, hpow_lim,
    hSs_lim, hp21_lim⟩

private lemma exists_subseq_of_p22Feasible (ch : MulticastISACChannel)
    (hWP : ch.IsWellPosed) (wRef : Fin ch.nt → ℂ) (Γbar : ℝ)
    (tSeq : ℕ → ℝ) (tLim : ℝ) (htLim : Filter.Tendsto tSeq Filter.atTop (nhds tLim))
    (w : ℕ → Fin ch.nt → ℂ) (Sx : ℕ → Matrix (Fin ch.nt) (Fin ch.nt) ℂ)
    (hP22 : ∀ m, ch.IsP22Feasible wRef Γbar (w m) (Sx m) (tSeq m)) :
    ∃ (wLim : Fin ch.nt → ℂ) (SxLim : Matrix (Fin ch.nt) (Fin ch.nt) ℂ)
      (φ : ℕ → ℕ), StrictMono φ ∧
        Filter.Tendsto (fun m ↦ (w (φ m), Sx (φ m))) Filter.atTop (nhds (wLim, SxLim)) ∧
        ch.IsP22Feasible wRef Γbar wLim SxLim tLim := by
  have hP21 : ∀ m, ch.IsP21Feasible Γbar (w m) (Sx m) (tSeq m) :=
    fun m ↦ ch.isP22Feasible_to_isP21Feasible hWP.sigmaSq_pos (hP22 m)
  obtain ⟨wLim, SxLim, φ, hφ_mono, hLim, hcrb, hpow, hSs, _⟩ :=
    ch.exists_subseq_of_p21Feasible hWP Γbar w Sx tSeq hP21
  have hw_lim := continuous_fst.continuousAt.tendsto.comp hLim
  have hSx_lim := continuous_snd.continuousAt.tendsto.comp hLim
  have ht_lim := htLim.comp hφ_mono.tendsto_atTop
  refine ⟨wLim, SxLim, φ, hφ_mono, hLim, ?_⟩
  rw [ch.isP22Feasible_iff_linear wRef Γbar wLim SxLim tLim hWP.sigmaSq_pos]
  refine ⟨fun k ↦ ?_, hcrb, hpow, hSs⟩
  have hlin_lim :
      Filter.Tendsto
        (fun m ↦ (1 + tSeq (φ m)) * ch.taylorPsi wRef (w (φ m)) k -
          tSeq (φ m) * ch.channelQuad (Sx (φ m)) k - tSeq (φ m) * ch.sigmaSq)
        Filter.atTop
        (nhds ((1 + tLim) * ch.taylorPsi wRef wLim k -
          tLim * ch.channelQuad SxLim k - tLim * ch.sigmaSq)) :=
    (((tendsto_const_nhds.add ht_lim).mul
        ((ch.continuous_taylorPsi wRef k).continuousAt.tendsto.comp hw_lim)).sub
      (ht_lim.mul ((ch.continuous_channelQuad k).continuousAt.tendsto.comp hSx_lim))).sub
      (ht_lim.mul tendsto_const_nhds)
  refine ge_of_tendsto hlin_lim (Filter.Eventually.of_forall fun m ↦ ?_)
  exact ((ch.isP22Feasible_iff_linear wRef Γbar (w (φ m)) (Sx (φ m)) (tSeq (φ m))
    hWP.sigmaSq_pos).mp (hP22 (φ m))).1 k

/-- Compactness of the convex feasibility set `p23FeasibleSet wRef Γbar t` on any well-posed
channel. -/
theorem isCompact_p23FeasibleSet (ch : MulticastISACChannel) (hWP : ch.IsWellPosed)
    (wRef : Fin ch.nt → ℂ) (Γbar t : ℝ) :
    IsCompact (ch.p23FeasibleSet wRef Γbar t) := by
  let : FirstCountableTopology (Matrix (Fin ch.nt) (Fin ch.nt) ℂ) :=
    inferInstanceAs (FirstCountableTopology (Fin ch.nt → Fin ch.nt → ℂ))
  have hK_compact := (isCompact_closedBallVec ch.nt (Real.sqrt ch.power)).prod
    (isCompact_closedBallMat ch.nt ch.power)
  have h_sub :
      ch.p23FeasibleSet wRef Γbar t ⊆
        closedBallVec ch.nt (Real.sqrt ch.power) ×ˢ closedBallMat ch.nt ch.power := by
    rintro ⟨w, Sx⟩ hp
    have hb := ch.p21Feasible_entry_bounds hWP
      (ch.isP22Feasible_to_isP21Feasible hWP.sigmaSq_pos hp)
    refine ⟨fun i _ ↦ ?_, fun i _ j _ ↦ ?_⟩
    · simpa [Metric.mem_closedBall, dist_zero_right] using hb.1 i
    · simpa [Metric.mem_closedBall, dist_zero_right] using hb.2.1 i j
  have h_seqClosed : IsSeqClosed (ch.p23FeasibleSet wRef Γbar t) := by
    intro u pLim hu hpLim
    obtain ⟨wLim, SxLim, φ, hφ_mono, hSubLim, hP22Lim⟩ :=
      ch.exists_subseq_of_p22Feasible hWP wRef Γbar (fun _ ↦ t) t tendsto_const_nhds
        (fun m ↦ (u m).1) (fun m ↦ (u m).2) hu
    rwa [tendsto_nhds_unique (hpLim.comp hφ_mono.tendsto_atTop) hSubLim]
  exact hK_compact.of_isClosed_subset h_seqClosed.isClosed h_sub

private lemma p23_set_nonempty_and_bddAbove (ch : MulticastISACChannel)
    (hWP : ch.IsWellPosed) (wRef : Fin ch.nt → ℂ) (Γbar : ℝ)
    (hΓ : ch.nr * (ch.nt : ℝ) ^ 2 * ch.sigmaRSq / (ch.radarSamples * ch.power) ≤ Γbar) :
    let S := {t : ℝ | (ch.p23FeasibleSet wRef Γbar t).Nonempty}
    S.Nonempty ∧ BddAbove S := by
  intro S
  let tMin : ℝ :=
    Finset.inf' Finset.univ ⟨⟨0, hWP.numUsers_pos⟩, Finset.mem_univ _⟩ fun k ↦
      ch.taylorPsi wRef 0 k /
        (ch.channelQuad ch.sensingCov k - ch.taylorPsi wRef 0 k + ch.sigmaSq)
  have hS_ne : S.Nonempty := by
    refine ⟨tMin, ⟨0, ch.sensingCov⟩, ?_⟩
    rw [mem_p23FeasibleSet_iff, isP22Feasible_iff]
    refine ⟨fun k ↦ Finset.inf'_le _ (Finset.mem_univ k), ?_,
      (ch.sensingCov_mem_feasibleCovs hWP.power_pos.le).2, ?_⟩
    · rw [ch.crb_sensingCov_eq_crbMin hWP.nt_pos hWP.power_pos, WithTop.coe_le_coe, crbMin_def]
      exact hΓ
    · simp only [star_zero, Matrix.vecMulVec_zero, sub_zero]
      exact (ch.sensingCov_posDef hWP.nt_pos hWP.power_pos).posSemidef
  have hS_bdd : BddAbove S := by
    refine ⟨ch.power *
      (Finset.inf' Finset.univ ⟨⟨0, hWP.numUsers_pos⟩, Finset.mem_univ _⟩ fun k ↦
        ∑ i, Complex.normSq (ch.h k i)) / ch.sigmaSq, ?_⟩
    rintro t ⟨⟨w, Sx⟩, ht⟩
    exact ch.p21_t_le_bound hWP.numUsers_pos hWP.sigmaSq_pos
      (ch.isP22Feasible_to_isP21Feasible hWP.sigmaSq_pos ht)
  exact ⟨hS_ne, hS_bdd⟩

/-- Attainment of an optimal pair `(wOpt, SxOpt)` at the supremum SINR threshold of the linearized
subproblem around `wRef`. -/
theorem exists_p22Optimal (ch : MulticastISACChannel) (hWP : ch.IsWellPosed)
    (wRef : Fin ch.nt → ℂ) (Γbar : ℝ)
    (hΓ : ch.nr * (ch.nt : ℝ) ^ 2 * ch.sigmaRSq / (ch.radarSamples * ch.power) ≤ Γbar) :
    ∃ wOpt SxOpt,
      (wOpt, SxOpt) ∈
        ch.p23FeasibleSet wRef Γbar
          (sSup {t : ℝ | (ch.p23FeasibleSet wRef Γbar t).Nonempty}) := by
  let S := {t : ℝ | (ch.p23FeasibleSet wRef Γbar t).Nonempty}
  obtain ⟨hS_ne, hS_bdd⟩ := ch.p23_set_nonempty_and_bddAbove hWP wRef Γbar hΓ
  obtain ⟨tSeq, _, htSeq_lim, htSeq_mem⟩ := exists_seq_tendsto_sSup hS_ne hS_bdd
  have htSeq_ne : ∀ m, (ch.p23FeasibleSet wRef Γbar (tSeq m)).Nonempty := htSeq_mem
  choose p hp using htSeq_ne
  obtain ⟨wOpt, SxOpt, _, _, _, hOpt⟩ :=
    ch.exists_subseq_of_p22Feasible hWP wRef Γbar tSeq (sSup S) htSeq_lim
      (fun m ↦ (p m).1) (fun m ↦ (p m).2) hp
  exact ⟨wOpt, SxOpt, hOpt⟩

theorem p22OptT_nonneg (ch : MulticastISACChannel) (hWP : ch.IsWellPosed)
    (wRef : Fin ch.nt → ℂ) (Γbar : ℝ)
    (hΓ : ch.nr * (ch.nt : ℝ) ^ 2 * ch.sigmaRSq / (ch.radarSamples * ch.power) ≤ Γbar)
    (hRef : ∃ SxRef, ch.IsP21Feasible Γbar wRef SxRef 0) :
    0 ≤ sSup {t : ℝ | (ch.p23FeasibleSet wRef Γbar t).Nonempty} := by
  obtain ⟨_, hS_bdd⟩ := ch.p23_set_nonempty_and_bddAbove hWP wRef Γbar hΓ
  obtain ⟨SxRef, hSxRef⟩ := hRef
  refine le_csSup hS_bdd ⟨(wRef, SxRef), ?_⟩
  rw [mem_p23FeasibleSet_iff, isP22Feasible_iff]
  refine ⟨fun k ↦ ?_, hSxRef.2⟩
  rw [ch.taylorPsi_self wRef k]
  exact hSxRef.1 k

/-- Interval characterization of feasible SINR levels: `p23FeasibleSet wRef Γbar t` is nonempty if
and only if `t` does not exceed the supremum threshold. -/
theorem mem_p23FeasibleSet_iff_le_p22OptT (ch : MulticastISACChannel)
    (hWP : ch.IsWellPosed) (wRef : Fin ch.nt → ℂ) (Γbar : ℝ)
    (hΓ : ch.nr * (ch.nt : ℝ) ^ 2 * ch.sigmaRSq / (ch.radarSamples * ch.power) ≤ Γbar)
    (t : ℝ) :
    (ch.p23FeasibleSet wRef Γbar t).Nonempty ↔
      t ≤ sSup {s : ℝ | (ch.p23FeasibleSet wRef Γbar s).Nonempty} := by
  obtain ⟨_, hS_bdd⟩ := ch.p23_set_nonempty_and_bddAbove hWP wRef Γbar hΓ
  constructor
  · intro hne
    exact le_csSup hS_bdd hne
  · intro ht
    obtain ⟨wOpt, SxOpt, hOpt⟩ := ch.exists_p22Optimal hWP wRef Γbar hΓ
    exact ⟨(wOpt, SxOpt), ch.p23FeasibleSet_anti wRef Γbar ht hOpt⟩

end MulticastISACChannel

/-- One step of bisection search on `[lo, hi]` for a feasibility predicate `P`. -/
noncomputable def bisectionStep (P : ℝ → Prop) (lo hi : ℝ) : ℝ × ℝ := by
  classical
  exact if P ((lo + hi) / 2) then ((lo + hi) / 2, hi) else (lo, (lo + hi) / 2)

/-- Sequence of bisection search intervals `[lo_n, hi_n]` starting from `[0, B]`. -/
noncomputable def bisectionInterval (P : ℝ → Prop) (B : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, B)
  | n + 1 =>
    let iv := bisectionInterval P B n
    bisectionStep P iv.1 iv.2

theorem bisectionInterval_width (P : ℝ → Prop) (B : ℝ) (n : ℕ) :
    (bisectionInterval P B n).2 - (bisectionInterval P B n).1 = B / 2 ^ n := by
  induction n with
  | zero => simp [bisectionInterval]
  | succ n ih =>
    dsimp only [bisectionInterval, bisectionStep]
    split_ifs <;> linarith [show B / 2 ^ (n + 1) = (B / 2 ^ n) / 2 by rw [pow_succ]; ring]

theorem bisection_interval_width_tendsto (P : ℝ → Prop) (B : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ (bisectionInterval P B n).2 - (bisectionInterval P B n).1)
      Filter.atTop (nhds 0) := by
  simp_rw [bisectionInterval_width, div_eq_mul_inv]
  simpa using tendsto_const_nhds.mul
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))

private lemma bisectionInterval_bounds {P : ℝ → Prop} {tOpt B : ℝ}
    (h0 : 0 ≤ tOpt) (hB : tOpt ≤ B) (hP : ∀ t, P t ↔ t ≤ tOpt) (n : ℕ) :
    (bisectionInterval P B n).1 ≤ tOpt ∧ tOpt ≤ (bisectionInterval P B n).2 := by
  induction n with
  | zero => exact ⟨h0, hB⟩
  | succ n ih =>
    dsimp only [bisectionInterval, bisectionStep]
    split_ifs with hmid
    · exact ⟨(hP _).mp hmid, ih.2⟩
    · have hgt : tOpt < ((bisectionInterval P B n).1 + (bisectionInterval P B n).2) / 2 := by
        by_contra! hle
        exact hmid ((hP _).mpr hle)
      exact ⟨ih.1, hgt.le⟩

/-- Bisection search endpoints converge to `tOpt` when `0 ≤ tOpt ≤ B` and `P t ↔ t ≤ tOpt`. -/
theorem bisectionInterval_tendsto_tOpt {P : ℝ → Prop} {tOpt B : ℝ}
    (h0 : 0 ≤ tOpt) (hB : tOpt ≤ B) (hP : ∀ t, P t ↔ t ≤ tOpt) :
    Filter.Tendsto (fun n : ℕ ↦ (bisectionInterval P B n).1) Filter.atTop (nhds tOpt) ∧
      Filter.Tendsto (fun n : ℕ ↦ (bisectionInterval P B n).2) Filter.atTop (nhds tOpt) := by
  have hw := bisection_interval_width_tendsto P B
  have hlo : ∀ n, 0 ≤ tOpt - (bisectionInterval P B n).1 := fun n ↦
    sub_nonneg.mpr (bisectionInterval_bounds h0 hB hP n).1
  have hlo_le : ∀ n, tOpt - (bisectionInterval P B n).1 ≤
      (bisectionInterval P B n).2 - (bisectionInterval P B n).1 := fun n ↦
    sub_le_sub_right (bisectionInterval_bounds h0 hB hP n).2 _
  have hsub_lo : Filter.Tendsto (fun n ↦ tOpt - (bisectionInterval P B n).1)
      Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hw hlo hlo_le
  have hhi : ∀ n, 0 ≤ (bisectionInterval P B n).2 - tOpt := fun n ↦
    sub_nonneg.mpr (bisectionInterval_bounds h0 hB hP n).2
  have hhi_le : ∀ n, (bisectionInterval P B n).2 - tOpt ≤
      (bisectionInterval P B n).2 - (bisectionInterval P B n).1 := fun n ↦
    sub_le_sub_left (bisectionInterval_bounds h0 hB hP n).1 _
  have hsub_hi : Filter.Tendsto (fun n ↦ (bisectionInterval P B n).2 - tOpt)
      Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hw hhi hhi_le
  refine ⟨?_, ?_⟩
  · simpa using (tendsto_const_nhds (x := tOpt)).sub hsub_lo
  · simpa using hsub_hi.add (tendsto_const_nhds (x := tOpt))

namespace MulticastISACChannel

/-! ### 2. Successive Convex Approximation Algorithm and Convergence -/

/-- One iteration step of the successive convex approximation algorithm around reference
beamforming vector `wRef`, returning an optimal linearized-subproblem triple `(wOpt, SxOpt, tOpt)`.
-/
noncomputable def scaStep (ch : MulticastISACChannel) (hWP : ch.IsWellPosed)
    (Γbar : ℝ)
    (hΓ : ch.nr * (ch.nt : ℝ) ^ 2 * ch.sigmaRSq / (ch.radarSamples * ch.power) ≤ Γbar)
    (wRef : Fin ch.nt → ℂ) :
    (Fin ch.nt → ℂ) × Matrix (Fin ch.nt) (Fin ch.nt) ℂ × ℝ :=
  let hEx := ch.exists_p22Optimal hWP wRef Γbar hΓ
  (Classical.choose hEx, Classical.choose (Classical.choose_spec hEx),
    sSup {t : ℝ | (ch.p23FeasibleSet wRef Γbar t).Nonempty})

theorem scaStep_mem_p23FeasibleSet (ch : MulticastISACChannel) (hWP : ch.IsWellPosed)
    (Γbar : ℝ)
    (hΓ : ch.nr * (ch.nt : ℝ) ^ 2 * ch.sigmaRSq / (ch.radarSamples * ch.power) ≤ Γbar)
    (wRef : Fin ch.nt → ℂ) :
    let res := ch.scaStep hWP Γbar hΓ wRef
    (res.1, res.2.1) ∈ ch.p23FeasibleSet wRef Γbar res.2.2 :=
  Classical.choose_spec (Classical.choose_spec (ch.exists_p22Optimal hWP wRef Γbar hΓ))

/-- Sequence of successive convex approximation iterates `(w^(i), Sx^(i), t^(i))` starting from an
initial triple `init = (w^(0), Sx^(0), t^(0))`. -/
noncomputable def scaIterate (ch : MulticastISACChannel) (hWP : ch.IsWellPosed)
    (Γbar : ℝ)
    (hΓ : ch.nr * (ch.nt : ℝ) ^ 2 * ch.sigmaRSq / (ch.radarSamples * ch.power) ≤ Γbar)
    (init : (Fin ch.nt → ℂ) × Matrix (Fin ch.nt) (Fin ch.nt) ℂ × ℝ) :
    ℕ → (Fin ch.nt → ℂ) × Matrix (Fin ch.nt) (Fin ch.nt) ℂ × ℝ
  | 0 => init
  | i + 1 => ch.scaStep hWP Γbar hΓ (ch.scaIterate hWP Γbar hΓ init i).1

@[simp]
theorem scaIterate_zero (ch : MulticastISACChannel) (hWP : ch.IsWellPosed) (Γbar : ℝ)
    (hΓ : ch.nr * (ch.nt : ℝ) ^ 2 * ch.sigmaRSq / (ch.radarSamples * ch.power) ≤ Γbar)
    (init : (Fin ch.nt → ℂ) × Matrix (Fin ch.nt) (Fin ch.nt) ℂ × ℝ) :
    ch.scaIterate hWP Γbar hΓ init 0 = init :=
  rfl

@[simp]
theorem scaIterate_succ (ch : MulticastISACChannel) (hWP : ch.IsWellPosed) (Γbar : ℝ)
    (hΓ : ch.nr * (ch.nt : ℝ) ^ 2 * ch.sigmaRSq / (ch.radarSamples * ch.power) ≤ Γbar)
    (init : (Fin ch.nt → ℂ) × Matrix (Fin ch.nt) (Fin ch.nt) ℂ × ℝ) (i : ℕ) :
    ch.scaIterate hWP Γbar hΓ init (i + 1) =
      ch.scaStep hWP Γbar hΓ (ch.scaIterate hWP Γbar hΓ init i).1 :=
  rfl

private lemma scaIterate_step_le (ch : MulticastISACChannel) (hWP : ch.IsWellPosed)
    (Γbar : ℝ)
    (hΓ : ch.nr * (ch.nt : ℝ) ^ 2 * ch.sigmaRSq / (ch.radarSamples * ch.power) ≤ Γbar)
    {w : Fin ch.nt → ℂ} {Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ} {t : ℝ}
    (hP21 : ch.IsP21Feasible Γbar w Sx t) :
    t ≤ (ch.scaStep hWP Γbar hΓ w).2.2 := by
  refine (ch.mem_p23FeasibleSet_iff_le_p22OptT hWP w Γbar hΓ t).mp ⟨(w, Sx), ?_⟩
  rw [mem_p23FeasibleSet_iff, isP22Feasible_iff]
  refine ⟨fun k ↦ ?_, hP21.2⟩
  rw [ch.taylorPsi_self w k]
  exact hP21.1 k

/-- Every SCA iterate starting from an epigraph-feasible `init` remains epigraph-feasible with
SINR threshold at least `init.2.2`. -/
theorem scaIterate_feasible_p21 (ch : MulticastISACChannel) (hWP : ch.IsWellPosed) (Γbar : ℝ)
    (hΓ : ch.nr * (ch.nt : ℝ) ^ 2 * ch.sigmaRSq / (ch.radarSamples * ch.power) ≤ Γbar)
    {init : (Fin ch.nt → ℂ) × Matrix (Fin ch.nt) (Fin ch.nt) ℂ × ℝ}
    (hInit : ch.IsP21Feasible Γbar init.1 init.2.1 init.2.2) (i : ℕ) :
    let it := ch.scaIterate hWP Γbar hΓ init i
    ch.IsP21Feasible Γbar it.1 it.2.1 it.2.2 ∧ init.2.2 ≤ it.2.2 := by
  induction i with
  | zero => exact ⟨hInit, le_rfl⟩
  | succ i ih =>
    rw [scaIterate_succ]
    refine ⟨ch.isP22Feasible_to_isP21Feasible hWP.sigmaSq_pos
      (ch.scaStep_mem_p23FeasibleSet hWP Γbar hΓ _), ?_⟩
    exact le_trans ih.2 (ch.scaIterate_step_le hWP Γbar hΓ ih.1)

/-- Monotonicity of the SINR thresholds `(scaIterate ... init i).2.2` across SCA outer iterations.
-/
theorem scaIterate_t_monotone (ch : MulticastISACChannel) (hWP : ch.IsWellPosed)
    (Γbar : ℝ)
    (hΓ : ch.nr * (ch.nt : ℝ) ^ 2 * ch.sigmaRSq / (ch.radarSamples * ch.power) ≤ Γbar)
    {init : (Fin ch.nt → ℂ) × Matrix (Fin ch.nt) (Fin ch.nt) ℂ × ℝ}
    (hInit : ch.IsP21Feasible Γbar init.1 init.2.1 init.2.2) :
    Monotone fun i ↦ (ch.scaIterate hWP Γbar hΓ init i).2.2 :=
  monotone_nat_of_le_succ fun i ↦
    ch.scaIterate_step_le hWP Γbar hΓ (ch.scaIterate_feasible_p21 hWP Γbar hΓ hInit i).1

theorem scaIterate_t_bddAbove (ch : MulticastISACChannel) (hWP : ch.IsWellPosed)
    (Γbar : ℝ)
    (hΓ : ch.nr * (ch.nt : ℝ) ^ 2 * ch.sigmaRSq / (ch.radarSamples * ch.power) ≤ Γbar)
    {init : (Fin ch.nt → ℂ) × Matrix (Fin ch.nt) (Fin ch.nt) ℂ × ℝ}
    (hInit : ch.IsP21Feasible Γbar init.1 init.2.1 init.2.2) :
    BddAbove (Set.range fun i ↦ (ch.scaIterate hWP Γbar hΓ init i).2.2) := by
  refine ⟨ch.power *
    (Finset.inf' Finset.univ ⟨⟨0, hWP.numUsers_pos⟩, Finset.mem_univ _⟩ fun k ↦
      ∑ j, Complex.normSq (ch.h k j)) / ch.sigmaSq, ?_⟩
  rintro t ⟨i, rfl⟩
  exact ch.p21_t_le_bound hWP.numUsers_pos hWP.sigmaSq_pos
    (ch.scaIterate_feasible_p21 hWP Γbar hΓ hInit i).1

/-- Convergence of the nondecreasing SCA threshold sequence `(scaIterate ... init i).2.2` to a
finite limit `tLim ≥ init.2.2`. -/
theorem scaIterate_t_tendsto (ch : MulticastISACChannel) (hWP : ch.IsWellPosed)
    (Γbar : ℝ)
    (hΓ : ch.nr * (ch.nt : ℝ) ^ 2 * ch.sigmaRSq / (ch.radarSamples * ch.power) ≤ Γbar)
    {init : (Fin ch.nt → ℂ) × Matrix (Fin ch.nt) (Fin ch.nt) ℂ × ℝ}
    (hInit : ch.IsP21Feasible Γbar init.1 init.2.1 init.2.2) :
    ∃ tLim : ℝ, init.2.2 ≤ tLim ∧
      Filter.Tendsto (fun i ↦ (ch.scaIterate hWP Γbar hΓ init i).2.2)
        Filter.atTop (nhds tLim) := by
  have hmono := ch.scaIterate_t_monotone hWP Γbar hΓ hInit
  have hbdd := ch.scaIterate_t_bddAbove hWP Γbar hΓ hInit
  refine ⟨⨆ i, (ch.scaIterate hWP Γbar hΓ init i).2.2, ?_, tendsto_atTop_ciSup hmono hbdd⟩
  exact le_trans (ch.scaIterate_feasible_p21 hWP Γbar hΓ hInit 0).2 (le_ciSup hbdd 0)

/-- Existence of a convergent subsequence of SCA iterates whose limit `(wLim, SxLim)` is
epigraph-feasible at `tLim`. -/
theorem scaIterate_exists_subseq_limit (ch : MulticastISACChannel) (hWP : ch.IsWellPosed)
    (Γbar : ℝ)
    (hΓ : ch.nr * (ch.nt : ℝ) ^ 2 * ch.sigmaRSq / (ch.radarSamples * ch.power) ≤ Γbar)
    {init : (Fin ch.nt → ℂ) × Matrix (Fin ch.nt) (Fin ch.nt) ℂ × ℝ}
    (hInit : ch.IsP21Feasible Γbar init.1 init.2.1 init.2.2)
    {tLim : ℝ}
    (htLim : Filter.Tendsto (fun i ↦ (ch.scaIterate hWP Γbar hΓ init i).2.2)
      Filter.atTop (nhds tLim)) :
    ∃ (wLim : Fin ch.nt → ℂ) (SxLim : Matrix (Fin ch.nt) (Fin ch.nt) ℂ)
      (φ : ℕ → ℕ), StrictMono φ ∧
        Filter.Tendsto
          (fun m ↦ ((ch.scaIterate hWP Γbar hΓ init (φ m)).1,
            (ch.scaIterate hWP Γbar hΓ init (φ m)).2.1))
          Filter.atTop (nhds (wLim, SxLim)) ∧
        ch.IsP21Feasible Γbar wLim SxLim tLim := by
  obtain ⟨wLim, SxLim, φ, hφ_mono, hLim, _, _, _, hp21⟩ :=
    ch.exists_subseq_of_p21Feasible hWP Γbar
      (fun i ↦ (ch.scaIterate hWP Γbar hΓ init i).1)
      (fun i ↦ (ch.scaIterate hWP Γbar hΓ init i).2.1)
      (fun i ↦ (ch.scaIterate hWP Γbar hΓ init i).2.2)
      (fun i ↦ (ch.scaIterate_feasible_p21 hWP Γbar hΓ hInit i).1)
  exact ⟨wLim, SxLim, φ, hφ_mono, hLim, hp21 tLim htLim⟩

/-- Bisection search over `p23FeasibleSet` nonemptiness converges to the exact supremum SINR
threshold `tOpt` of the linearized subproblem around `wRef`. -/
theorem bisection_p22_tendsto (ch : MulticastISACChannel) (hWP : ch.IsWellPosed)
    (wRef : Fin ch.nt → ℂ) (Γbar : ℝ)
    (hΓ : ch.nr * (ch.nt : ℝ) ^ 2 * ch.sigmaRSq / (ch.radarSamples * ch.power) ≤ Γbar)
    (hRef : ∃ SxRef, ch.IsP21Feasible Γbar wRef SxRef 0) :
    let B : ℝ := ch.power *
      (Finset.inf' Finset.univ ⟨⟨0, hWP.numUsers_pos⟩, Finset.mem_univ _⟩ fun k ↦
        ∑ i, Complex.normSq (ch.h k i)) / ch.sigmaSq
    let P : ℝ → Prop := fun t ↦ (ch.p23FeasibleSet wRef Γbar t).Nonempty
    let tOpt : ℝ := sSup {t : ℝ | P t}
    Filter.Tendsto (fun n : ℕ ↦ (bisectionInterval P B n).1) Filter.atTop (nhds tOpt) ∧
      Filter.Tendsto (fun n : ℕ ↦ (bisectionInterval P B n).2) Filter.atTop (nhds tOpt) := by
  intro B P tOpt
  have ht0 : 0 ≤ tOpt := ch.p22OptT_nonneg hWP wRef Γbar hΓ hRef
  obtain ⟨wOpt, SxOpt, hOpt⟩ := ch.exists_p22Optimal hWP wRef Γbar hΓ
  have htB : tOpt ≤ B := ch.p21_t_le_bound hWP.numUsers_pos hWP.sigmaSq_pos
    (ch.isP22Feasible_to_isP21Feasible hWP.sigmaSq_pos hOpt)
  exact bisectionInterval_tendsto_tOpt ht0 htB
    (ch.mem_p23FeasibleSet_iff_le_p22OptT hWP wRef Γbar hΓ)

/-- Starting from any epigraph-feasible `init` with `0 ≤ init.2.2` under `ch.crbMin ≤ Γbar`, the
SCA iterates remain feasible with nondecreasing SINR thresholds converging to `tLim ≥ init.2.2`,
and admit a convergent subsequence whose limit induces a feasible beamforming design achieving
multicast rate at least `log₂(1 + tLim)` (strictly positive whenever `0 < init.2.2`). -/
theorem scaIterate_converges (ch : MulticastISACChannel) (hWP : ch.IsWellPosed)
    {Γbar : ℝ} (hΓ : ch.crbMin ≤ Γbar)
    {init : (Fin ch.nt → ℂ) × Matrix (Fin ch.nt) (Fin ch.nt) ℂ × ℝ}
    (hInit : ch.IsP21Feasible Γbar init.1 init.2.1 init.2.2) (ht0 : 0 ≤ init.2.2) :
    let it := ch.scaIterate hWP Γbar (by rwa [← ch.crbMin_def]) init
    (∀ i, ch.IsP21Feasible Γbar (it i).1 (it i).2.1 (it i).2.2 ∧ init.2.2 ≤ (it i).2.2) ∧
      Monotone (fun i ↦ (it i).2.2) ∧
      ∃ (tLim : ℝ) (wLim : Fin ch.nt → ℂ) (SxLim : Matrix (Fin ch.nt) (Fin ch.nt) ℂ)
        (φ : ℕ → ℕ),
        init.2.2 ≤ tLim ∧
          Filter.Tendsto (fun i ↦ (it i).2.2) Filter.atTop (nhds tLim) ∧
          StrictMono φ ∧
          Filter.Tendsto (fun m ↦ ((it (φ m)).1, (it (φ m)).2.1))
            Filter.atTop (nhds (wLim, SxLim)) ∧
          ch.IsP21Feasible Γbar wLim SxLim tLim ∧
          ch.IsP2Feasible Γbar wLim (SxLim - Matrix.vecMulVec wLim (star wLim)) ∧
          Real.logb 2 (1 + tLim) ≤
            ch.beamformingRate hWP.numUsers_pos wLim
              (SxLim - Matrix.vecMulVec wLim (star wLim)) ∧
          (0 < init.2.2 →
            0 < tLim ∧
              0 < ch.beamformingRate hWP.numUsers_pos wLim
                (SxLim - Matrix.vecMulVec wLim (star wLim))) := by
  intro it
  have hΓ' : ch.nr * (ch.nt : ℝ) ^ 2 * ch.sigmaRSq / (ch.radarSamples * ch.power) ≤ Γbar := by
    rwa [← ch.crbMin_def]
  obtain ⟨tLim, htLim_ge, htLim⟩ := ch.scaIterate_t_tendsto hWP Γbar hΓ' hInit
  have htLim_nn : 0 ≤ tLim := le_trans ht0 htLim_ge
  obtain ⟨wLim, SxLim, φ, hφ, hSubLim, hP21Lim⟩ :=
    ch.scaIterate_exists_subseq_limit hWP Γbar hΓ' hInit htLim
  have hP2 := ch.p21_to_p2_feasible hWP.numUsers_pos hWP.sigmaSq_pos hP21Lim
  have hrate_ge := hP2.2.2.2.2 htLim_nn
  refine ⟨ch.scaIterate_feasible_p21 hWP Γbar hΓ' hInit,
    ch.scaIterate_t_monotone hWP Γbar hΓ' hInit,
    tLim, wLim, SxLim, φ, htLim_ge, htLim, hφ, hSubLim, hP21Lim, hP2.1, hrate_ge,
    fun hpos ↦ ?_⟩
  have htLim_pos : 0 < tLim := lt_of_lt_of_le hpos htLim_ge
  have hlog_pos : 0 < Real.logb 2 (1 + tLim) := Real.logb_pos one_lt_two (by linarith)
  exact ⟨htLim_pos, lt_of_lt_of_le hlog_pos hrate_ge⟩

/-- At any outer SCA iteration `i` from a feasible `init` with `0 ≤ init.2.2` under
`ch.crbMin ≤ Γbar`, bisection search over `p23FeasibleSet` nonemptiness around `(it i).1`
converges unconditionally to the next iterate threshold `(it (i + 1)).2.2`. -/
theorem bisection_scaIterate_tendsto (ch : MulticastISACChannel) (hWP : ch.IsWellPosed)
    {Γbar : ℝ} (hΓ : ch.crbMin ≤ Γbar)
    {init : (Fin ch.nt → ℂ) × Matrix (Fin ch.nt) (Fin ch.nt) ℂ × ℝ}
    (hInit : ch.IsP21Feasible Γbar init.1 init.2.1 init.2.2) (ht0 : 0 ≤ init.2.2) (i : ℕ) :
    let it := ch.scaIterate hWP Γbar (by rwa [← ch.crbMin_def]) init
    let wRef : Fin ch.nt → ℂ := (it i).1
    let B : ℝ := ch.power *
      (Finset.inf' Finset.univ ⟨⟨0, hWP.numUsers_pos⟩, Finset.mem_univ _⟩ fun k ↦
        ∑ j, Complex.normSq (ch.h k j)) / ch.sigmaSq
    let P : ℝ → Prop := fun t ↦ (ch.p23FeasibleSet wRef Γbar t).Nonempty
    let tNext : ℝ := (it (i + 1)).2.2
    Filter.Tendsto (fun n : ℕ ↦ (bisectionInterval P B n).1) Filter.atTop (nhds tNext) ∧
      Filter.Tendsto (fun n : ℕ ↦ (bisectionInterval P B n).2) Filter.atTop (nhds tNext) := by
  intro it wRef B P tNext
  have hΓ' : ch.nr * (ch.nt : ℝ) ^ 2 * ch.sigmaRSq / (ch.radarSamples * ch.power) ≤ Γbar := by
    rwa [← ch.crbMin_def]
  obtain ⟨hFeas_i, ht_i⟩ := ch.scaIterate_feasible_p21 hWP Γbar hΓ' hInit i
  have ht_i_nn : 0 ≤ (it i).2.2 := le_trans ht0 ht_i
  have hRef : ∃ SxRef, ch.IsP21Feasible Γbar wRef SxRef 0 :=
    ⟨(it i).2.1, fun k ↦ le_trans ht_i_nn (hFeas_i.1 k), hFeas_i.2⟩
  exact ch.bisection_p22_tendsto hWP wRef Γbar hΓ' hRef

end MulticastISACChannel

end Papers.arxiv_2205_15615
